module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Achigar, "Abstract entropy and
   expansiveness", arXiv:2203.10394, https://arxiv.org/abs/2203.10394, DOI:
   https://doi.org/10.1016/j.bulsci.2026.103933. Original paper copyright (c) 2027 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10394.TopologicalEntropy
public import Papers.arxiv_2203_10394.AbstractExpansiveness
public import PaperLib.Dynamics.Topological.Expansivity
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.ENNReal
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Forward Topological Entropy

Formalization of Mauricio Achigar's *Abstract entropy and expansiveness* (`arXiv:2203.10394`),
Section 4.4: open-cover pushforwards, forward topological entropy
$h^*_{\mathrm{top}}$, abstract lower-map characterization, equivalence with topological entropy
for homeomorphisms, monotonicity, cofinality, subadditivity, Fekete convergence, finiteness on
compact spaces, power/product/quotient/union laws, shift and circle winding examples, and systems
distinguished by $h^*_{\mathrm{top}}$. All results are proved under standard Lean axioms.

## Main declarations (`namespace Papers.arxiv_2203_10394`)

- Pushforward and basic properties:
  `isOpenMap_iterate`, `topPushforward`, `isLowerMap_topPushforward`, `fwdTopRelEntropy`,
  `fwdTopEntropy`, `abstractEntropy_topPushforward_eq`, `fwdTopEntropy_eq_topEntropy_of_homeomorph`,
  `fwdTopRelEntropy_anti`, `fwdTopEntropy_eq_iSup_cofinal`, `tendsto_fwdTopRelEntropy_cofinal`,
  `topCoverH_dynCover_topPushforward_subadditive`, `tendsto_fwdTopRelEntropy`,
  `fwdTopRelEntropy_eq_iInf`, `fwdTopRelEntropy_lt_top_of_compact`.
- Main laws: `fwdTopEntropy_iterate_of_pos`,
  `fwdTopEntropy_iterate_of_compact`, `fwdTopEntropy_iterate_eq_extMul_of_not_compact`,
  `fwdTopEntropy_prodMap_le`, `fwdTopEntropy_le_of_semiconj`,
  `fwdTopEntropy_eq_of_semiconj_homeomorph`, `fwdTopEntropy_union_eq`,
  `fwdTopEntropy_union_eq_of_isClosed`, `exists_open_surjective_preimage_subset_not_mapsTo`,
  `topEntropy_sumMap_eq`, `fwdTopEntropy_sumMap_eq`.
- Examples:
  `isOpenMap_oneSidedShift`, `surjective_oneSidedShift`, `topEntropy_oneSidedShift_eq`,
  `topEntropy_twoSidedShift_eq`, `fwdTopEntropy_twoSidedShift_eq`,
  `fwdTopEntropy_oneSidedShift_eq_zero`, `topEntropy_oneSidedShift_ne_fwdTopEntropy`,
  `exists_compact_homeomorph_iterate_zero_extMul_ne`, `circleWinding`,
  `fwdTopEntropy_circleWinding_eq_zero`, `topEntropy_circleWinding_eq`,
  `fwdTopEntropy_sumMap_shift_eq`, `topEntropy_sumMap_shift_eq_top`, `fhtop_distinguish`,
  `exists_fhtop_distinguish_concrete`.

## Formalization Notes

1. (4): $T^{-1}(X_i) \subseteq X_i$ alone does not ensure $T(X_i) \subseteq X_i$
   (`exists_open_surjective_preimage_subset_not_mapsTo`); assuming $T^{-1}(X_i) = X_i$ makes
   $T|_{X_i}$ an open surjection onto $X_i$ and yields `fwdTopEntropy_union_eq`.
2. (1) at $m = 0$: under $0 \cdot \infty = \infty$ (`extMul`), the two-sided
   shift on $\mathbb{Z} \to [0, 1]$ is a compact Hausdorff homeomorphism of entropy $\infty$ whose
   $0$-th iterate has entropy $0$ (`exists_compact_homeomorph_iterate_zero_extMul_ne`).
-/

public section

open Filter Function Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2203_10394

/-! ### Open-Cover Pushforwards and Forward Topological Entropy -/

section PushforwardAndDefs
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Every iterate of an open map is an open map. -/
theorem isOpenMap_iterate {T : X → X} (hTo : IsOpenMap T) : ∀ m : ℕ, IsOpenMap (T^[m])
  | 0 => IsOpenMap.id
  | m + 1 => by rw [Function.iterate_succ']; exact hTo.comp (isOpenMap_iterate hTo m)

/-- Open-cover pushforward $\lambda_f(\alpha) = f(\alpha)$ induced by an open surjective map
$f : X \to Y$. -/
def topPushforward (f : X → Y) (hfo : IsOpenMap f) (hfs : Function.Surjective f)
    (α : OpenCoverSpace X) : OpenCoverSpace Y :=
  ⟨(fun U ↦ f '' U) '' α.sets, Dynamics.isOpenCover_iff.mpr
    ⟨fun _ ⟨U, hU, hV⟩ ↦ hV ▸ hfo U (α.isOpen hU), fun y _ ↦
      let ⟨x, hfx⟩ := hfs y; let ⟨U, hU, hxU⟩ := α.mem_sets_exists x
      Set.mem_sUnion.mpr ⟨f '' U, ⟨U, hU, rfl⟩, ⟨x, hxU, hfx⟩⟩⟩⟩

theorem topPushforward_def (f : X → Y) (hfo : IsOpenMap f) (hfs : Function.Surjective f)
    (α : OpenCoverSpace X) :
    topPushforward f hfo hfs α =
      ⟨(fun U ↦ f '' U) '' α.sets, Dynamics.isOpenCover_iff.mpr
        ⟨fun _ ⟨U, hU, hV⟩ ↦ hV ▸ hfo U (α.isOpen hU), fun y _ ↦
          let ⟨x, hfx⟩ := hfs y; let ⟨U, hU, hxU⟩ := α.mem_sets_exists x
          Set.mem_sUnion.mpr ⟨f '' U, ⟨U, hU, rfl⟩, ⟨x, hxU, hfx⟩⟩⟩⟩ := by rfl
@[simp, grind =] theorem topPushforward_sets (f : X → Y) (hfo : IsOpenMap f)
    (hfs : Function.Surjective f) (α : OpenCoverSpace X) :
    (topPushforward f hfo hfs α).sets = (fun U ↦ f '' U) '' α.sets := by rfl
theorem mem_topPushforward_iff {f : X → Y} {hfo : IsOpenMap f} {hfs : Function.Surjective f}
    {α : OpenCoverSpace X} {V : Set Y} :
    V ∈ (topPushforward f hfo hfs α).sets ↔ ∃ U ∈ α.sets, f '' U = V := Iff.rfl
@[simp] theorem topPushforward_id_apply (α : OpenCoverSpace X) :
    topPushforward (id : X → X) IsOpenMap.id Function.surjective_id α = α := by ext U; simp
@[simp] theorem topPushforward_id :
    topPushforward (id : X → X) IsOpenMap.id Function.surjective_id = id :=
  funext topPushforward_id_apply
theorem topPushforward_comp (g : Y → Z) (hgo : IsOpenMap g) (hgs : Function.Surjective g)
    (f : X → Y) (hfo : IsOpenMap f) (hfs : Function.Surjective f) (α : OpenCoverSpace X) :
    topPushforward (g ∘ f) (hgo.comp hfo) (hgs.comp hfs) α =
      topPushforward g hgo hgs (topPushforward f hfo hfs α) := by
  ext W; simp only [topPushforward_sets, Set.mem_image]
  exact ⟨fun ⟨U, hU, h⟩ ↦ ⟨f '' U, ⟨U, hU, rfl⟩, h ▸ (Set.image_comp g f U).symm⟩,
    fun ⟨_, ⟨U, hU, rfl⟩, h⟩ ↦ ⟨U, hU, h ▸ Set.image_comp g f U⟩⟩
theorem topPushforward_congr {f g : X → Y} (hfo : IsOpenMap f) (hfs : Function.Surjective f)
    (hgo : IsOpenMap g) (hgs : Function.Surjective g) (hfg : f = g) (α : OpenCoverSpace X) :
    topPushforward f hfo hfs α = topPushforward g hgo hgs α := by subst hfg; rfl
theorem topPushforward_iterate (T : X → X) (hTo : IsOpenMap T) (hTs : Function.Surjective T)
    (k : ℕ) (α : OpenCoverSpace X) :
    (topPushforward T hTo hTs)^[k] α =
      topPushforward (T^[k]) (isOpenMap_iterate hTo k) (hTs.iterate k) α := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← topPushforward_comp]
    exact topPushforward_congr _ _ _ _ (Function.iterate_succ' T k).symm α
@[simp] theorem topPushforward_one (f : X → Y) (hfo : IsOpenMap f) (hfs : Function.Surjective f) :
    topPushforward f hfo hfs 𝟙ᶜ = 𝟙ᶜ := by
  ext V; simp only [topPushforward_sets, openCoverSpace_one_sets, Set.image_singleton,
    Set.image_univ, hfs.range_eq]
theorem isUnitalCoverMap_topPushforward (f : X → Y) (hfo : IsOpenMap f)
    (hfs : Function.Surjective f) : IsUnitalCoverMap (topPushforward f hfo hfs) :=
  topPushforward_one f hfo hfs
theorem monotone_topPushforward (f : X → Y) (hfo : IsOpenMap f) (hfs : Function.Surjective f) :
    Monotone (topPushforward f hfo hfs) := by
  rintro _ _ hαβ _ ⟨U, hU, rfl⟩
  obtain ⟨V, hV, hUV⟩ := hαβ U hU; exact ⟨f '' V, ⟨V, hV, rfl⟩, Set.image_mono hUV⟩
theorem topPushforward_meet_le (f : X → Y) (hfo : IsOpenMap f) (hfs : Function.Surjective f)
    (α β : OpenCoverSpace X) :
    topPushforward f hfo hfs (α ⊓ᶜ β) ≤
      topPushforward f hfo hfs α ⊓ᶜ topPushforward f hfo hfs β := by
  rintro _ ⟨_, ⟨U, hU, V, hV, rfl⟩, rfl⟩
  exact ⟨(f '' U) ∩ (f '' V), ⟨f '' U, ⟨U, hU, rfl⟩, f '' V, ⟨V, hV, rfl⟩, rfl⟩,
    Set.image_inter_subset f U V⟩
theorem topCoverCard_topPushforward_le (f : X → Y) (hfo : IsOpenMap f)
    (hfs : Function.Surjective f) (α : OpenCoverSpace X) :
    topCoverCard (topPushforward f hfo hfs α) ≤ topCoverCard α := by
  classical
  rw [topCoverCard_def, topCoverCard_def, Dynamics.subcoverMincard_def Set.univ α.sets]
  refine le_iInf fun G ↦ le_iInf fun hGsub ↦ le_iInf fun hGcov ↦ ?_
  have himg_sub : ((G.image (Set.image f) : Finset (Set Y)) : Set (Set Y)) ⊆
      (topPushforward f hfo hfs α).sets := by
    rintro _ hV; obtain ⟨U, hUG, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hV)
    exact ⟨U, hGsub (Finset.mem_coe.mpr hUG), rfl⟩
  have himg_cov : Set.univ ⊆ ⋃ V ∈ G.image (Set.image f), V := fun y _ ↦ by
    obtain ⟨x, rfl⟩ := hfs y
    obtain ⟨U, hUG, hxU⟩ := Set.mem_iUnion₂.mp (hGcov (Set.mem_univ x))
    exact Set.mem_iUnion₂.mpr ⟨f '' U, Finset.mem_image_of_mem _ hUG, ⟨x, hxU, rfl⟩⟩
  exact (Dynamics.subcoverMincard_le_card himg_sub himg_cov).trans
    (WithTop.coe_le_coe.mpr Finset.card_image_le)
theorem topCoverH_topPushforward_le (f : X → Y) (hfo : IsOpenMap f) (hfs : Function.Surjective f)
    (α : OpenCoverSpace X) : topCoverH (topPushforward f hfo hfs α) ≤ topCoverH α := by
  rw [topCoverH_def, topCoverH_def]
  exact extLog_monotone (topCoverCard_topPushforward_le f hfo hfs α)
/-- Pushforward along an open surjective map is a lower map. -/
theorem isLowerMap_topPushforward (f : X → Y) (hfo : IsOpenMap f) (hfs : Function.Surjective f) :
    IsLowerMap topCoverH topCoverH (topPushforward f hfo hfs) :=
  ⟨monotone_topPushforward f hfo hfs, topPushforward_meet_le f hfo hfs,
    topCoverH_topPushforward_le f hfo hfs⟩
/-- Pushforward along a homeomorphism coincides with pullback along its inverse. -/
theorem topPushforward_homeomorph_eq_topPullback_symm (e : X ≃ₜ Y) (α : OpenCoverSpace X) :
    topPushforward e e.isOpenMap e.surjective α = topPullback e.symm e.symm.continuous α := by
  ext V; simp only [topPushforward_sets, topPullback_sets, Dynamics.mem_coverPreimage_iff,
    Set.mem_image]
  exact exists_congr fun U ↦ and_congr_right fun _ ↦ by rw [e.image_eq_preimage_symm]
theorem topPushforward_topPullback_eq {f : X → Y} (hfc : Continuous f) (hfo : IsOpenMap f)
    (hfs : Function.Surjective f) (β : OpenCoverSpace Y) :
    topPushforward f hfo hfs (topPullback f hfc β) = β := by
  ext V; simp only [topPushforward_sets, topPullback_sets, Set.mem_image,
    Dynamics.mem_coverPreimage_iff]
  exact ⟨fun ⟨_, ⟨B, hB, h1⟩, h2⟩ ↦ by rw [← h2, ← h1, Set.image_preimage_eq B hfs]; exact hB,
    fun hV ↦ ⟨f ⁻¹' V, ⟨V, hV, rfl⟩, Set.image_preimage_eq V hfs⟩⟩
theorem surjective_topPushforward {f : X → Y} (hfc : Continuous f) (hfo : IsOpenMap f)
    (hfs : Function.Surjective f) : Function.Surjective (topPushforward f hfo hfs) := fun β ↦
  ⟨topPullback f hfc β, topPushforward_topPullback_eq hfc hfo hfs β⟩
theorem isCofinalMap_topPushforward {f : X → Y} (hfc : Continuous f) (hfo : IsOpenMap f)
    (hfs : Function.Surjective f) : IsCofinalMap (topPushforward f hfo hfs) :=
  isCofinalMap_of_surjective (surjective_topPushforward hfc hfo hfs)

/-- Forward topological entropy of $T$ relative to $\alpha$, $h^*_{\mathrm{top}}(T, \alpha)$. -/
noncomputable def fwdTopRelEntropy {T : X → X} (hTo : IsOpenMap T) (hTs : Function.Surjective T)
    (α : OpenCoverSpace X) : ℝ≥0∞ :=
  relEntropy topCoverH (topPushforward T hTo hTs) α
theorem fwdTopRelEntropy_def {T : X → X} (hTo : IsOpenMap T) (hTs : Function.Surjective T)
    (α : OpenCoverSpace X) :
    fwdTopRelEntropy hTo hTs α = relEntropy topCoverH (topPushforward T hTo hTs) α := by rfl
/-- Forward topological entropy $h^*_{\mathrm{top}}(T) = \sup_\alpha h^*_{\mathrm{top}}(T,
\alpha)$. -/
noncomputable def fwdTopEntropy {T : X → X} (hTo : IsOpenMap T) (hTs : Function.Surjective T) :
    ℝ≥0∞ :=
  ⨆ α : OpenCoverSpace X, fwdTopRelEntropy hTo hTs α
theorem fwdTopEntropy_def {T : X → X} (hTo : IsOpenMap T) (hTs : Function.Surjective T) :
    fwdTopEntropy hTo hTs = ⨆ α : OpenCoverSpace X, fwdTopRelEntropy hTo hTs α := by rfl
/-- Abstract entropy of `topPushforward T hTo hTs` equals `fwdTopEntropy hTo hTs`. -/
theorem abstractEntropy_topPushforward_eq {T : X → X} (hTo : IsOpenMap T)
    (hTs : Function.Surjective T) :
    abstractEntropy topCoverH (topPushforward T hTo hTs) = fwdTopEntropy hTo hTs := by
  rw [abstractEntropy_def, fwdTopEntropy_def]; rfl
/-- For a homeomorphism, forward and ordinary topological entropy coincide. -/
theorem fwdTopEntropy_eq_topEntropy_of_homeomorph (e : X ≃ₜ X) :
    fwdTopEntropy e.isOpenMap e.surjective = topEntropy e.continuous := by
  have hfun : topPushforward e e.isOpenMap e.surjective = topPullback e.symm e.symm.continuous :=
    funext (topPushforward_homeomorph_eq_topPullback_symm e)
  rw [← abstractEntropy_topPushforward_eq, hfun, abstractEntropy_topPullback_eq,
    topEntropy_homeomorph_symm]
theorem fwdTopEntropy_empty [IsEmpty X] {T : X → X} (hTo : IsOpenMap T)
    (hTs : Function.Surjective T) : fwdTopEntropy hTo hTs = 0 := by
  rw [fwdTopEntropy_def]; refine le_antisymm (iSup_le fun α ↦ ?_) bot_le
  rw [fwdTopRelEntropy_def, relEntropy_def, show (fun n : ℕ ↦
      topCoverH (dynCover (topPushforward T hTo hTs) α 0 (n - 1)) / (n : ℝ≥0∞)) = fun _ ↦ 0 from
    funext fun _ ↦ by simp, Filter.limsup_const]
theorem fwdTopEntropy_id_of_compact [CompactSpace X] :
    fwdTopEntropy (IsOpenMap.id (X := X)) Function.surjective_id = 0 := by
  rw [← abstractEntropy_topPushforward_eq, topPushforward_id]
  exact abstractEntropy_id_eq_zero_of_isMeet (isFiniteEntropy_topCoverH_iff.mpr inferInstance)
theorem fwdTopEntropy_eq_top_of_not_compact (hX : ¬ CompactSpace X) {T : X → X}
    (hTo : IsOpenMap T) (hTs : Function.Surjective T) : fwdTopEntropy hTo hTs = ⊤ := by
  rw [← abstractEntropy_topPushforward_eq]
  exact abstractEntropy_eq_top_of_not_isFiniteEntropy (topPushforward T hTo hTs)
    fun hfin ↦ hX (isFiniteEntropy_topCoverH_iff.mp hfin)

/-- Monotonicity of forward relative entropy under cover refinement ((1)). -/
theorem fwdTopRelEntropy_anti {T : X → X} (hTo : IsOpenMap T) (hTs : Function.Surjective T)
    {α β : OpenCoverSpace X} (hαβ : α ≤ β) :
    fwdTopRelEntropy hTo hTs β ≤ fwdTopRelEntropy hTo hTs α :=
  relEntropy_anti (monotone_topPushforward T hTo hTs) hαβ
/-- Supremum characterization along a cofinal cover family ((2)). -/
theorem fwdTopEntropy_eq_iSup_cofinal {T : X → X} (hTo : IsOpenMap T)
    (hTs : Function.Surjective T) {S : Set (OpenCoverSpace X)} (hS : IsCofinalSet S) :
    fwdTopEntropy hTo hTs = ⨆ α ∈ S, fwdTopRelEntropy hTo hTs α := by
  rw [← abstractEntropy_topPushforward_eq]
  exact abstractEntropy_eq_iSup_cofinal (monotone_topPushforward T hTo hTs) hS
/-- Directed-limit characterization along a cofinal cover family ((2)). -/
theorem tendsto_fwdTopRelEntropy_cofinal {T : X → X} (hTo : IsOpenMap T)
    (hTs : Function.Surjective T) {S : Set (OpenCoverSpace X)} (hS : IsCofinalSet S) :
    Filter.Tendsto (fun α : S ↦ fwdTopRelEntropy hTo hTs α.1) Filter.atBot
      (𝓝 (fwdTopEntropy hTo hTs)) := by
  rw [← abstractEntropy_topPushforward_eq]
  exact tendsto_relEntropy_cofinal (monotone_topPushforward T hTo hTs) hS
/-- Subadditivity of forward dynamical cover entropy ((3)). -/
theorem topCoverH_dynCover_topPushforward_subadditive {T : X → X} (hTo : IsOpenMap T)
    (hTs : Function.Surjective T) (α : OpenCoverSpace X) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    topCoverH (dynCover (topPushforward T hTo hTs) α 0 (m + n - 1)) ≤
      topCoverH (dynCover (topPushforward T hTo hTs) α 0 (m - 1)) +
        topCoverH (dynCover (topPushforward T hTo hTs) α 0 (n - 1)) :=
  entropy_dynCover_subadditive (isLowerMap_topPushforward T hTo hTs) α hm hn
/-- Fekete convergence of forward relative entropy ((4)). -/
theorem tendsto_fwdTopRelEntropy {T : X → X} (hTo : IsOpenMap T) (hTs : Function.Surjective T)
    (α : OpenCoverSpace X) :
    Filter.Tendsto
      (fun n : ℕ ↦ topCoverH (dynCover (topPushforward T hTo hTs) α 0 (n - 1)) / (n : ℝ≥0∞))
      Filter.atTop (𝓝 (fwdTopRelEntropy hTo hTs α)) :=
  tendsto_relEntropy_of_isLowerMap (isLowerMap_topPushforward T hTo hTs) α
/-- Infimum formula for forward relative entropy ((4)). -/
theorem fwdTopRelEntropy_eq_iInf {T : X → X} (hTo : IsOpenMap T) (hTs : Function.Surjective T)
    (α : OpenCoverSpace X) :
    fwdTopRelEntropy hTo hTs α =
      ⨅ n : {n : ℕ // 1 ≤ n},
        topCoverH (dynCover (topPushforward T hTo hTs) α 0 (n.1 - 1)) / (n.1 : ℝ≥0∞) :=
  relEntropy_eq_iInf_of_isLowerMap (isLowerMap_topPushforward T hTo hTs) α
/-- Finiteness of forward relative entropy on compact spaces ((5)). -/
theorem fwdTopRelEntropy_lt_top_of_compact [CompactSpace X] {T : X → X} (hTo : IsOpenMap T)
    (hTs : Function.Surjective T) (α : OpenCoverSpace X) : fwdTopRelEntropy hTo hTs α < ⊤ :=
  relEntropy_lt_top_of_isFiniteEntropy (isLowerMap_topPushforward T hTo hTs)
    (isFiniteEntropy_topCoverH_iff.mpr inferInstance) α

end PushforwardAndDefs

/-! ### Main Properties of Forward Topological Entropy -/

section MainTheorem
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private lemma topPushforward_iterate_eq_fun {T : X → X} (hTo : IsOpenMap T)
    (hTs : Function.Surjective T) (m : ℕ) :
    topPushforward (T^[m]) (isOpenMap_iterate hTo m) (hTs.iterate m) =
      (topPushforward T hTo hTs)^[m] :=
  funext fun α ↦ (topPushforward_iterate T hTo hTs m α).symm

private lemma fwdTopEntropy_congr {T S : X → X} (hTo : IsOpenMap T) (hTs : Function.Surjective T)
    (hSo : IsOpenMap S) (hSs : Function.Surjective S) (h : T = S) :
    fwdTopEntropy hTo hTs = fwdTopEntropy hSo hSs := by subst h; rfl

private lemma topEntropy_congr {T S : X → X} (hT : Continuous T) (hS : Continuous S) (h : T = S) :
    topEntropy hT = topEntropy hS := by subst h; rfl

/-- Logarithmic law for positive iterates ((1)). -/
theorem fwdTopEntropy_iterate_of_pos {T : X → X} (hTo : IsOpenMap T)
    (hTs : Function.Surjective T) {m : ℕ} (hm : 1 ≤ m) :
    fwdTopEntropy (isOpenMap_iterate hTo m) (hTs.iterate m) =
      (m : ℝ≥0∞) * fwdTopEntropy hTo hTs := by
  rw [← abstractEntropy_topPushforward_eq (isOpenMap_iterate hTo m) (hTs.iterate m),
    ← abstractEntropy_topPushforward_eq hTo hTs, topPushforward_iterate_eq_fun]
  exact abstractEntropy_iterate_of_pos (isLowerMap_topPushforward T hTo hTs) hm

/-- Logarithmic law for all iterates on a compact space under standard `ℝ≥0∞` multiplication
((1)). -/
theorem fwdTopEntropy_iterate_of_compact [CompactSpace X] {T : X → X} (hTo : IsOpenMap T)
    (hTs : Function.Surjective T) (m : ℕ) :
    fwdTopEntropy (isOpenMap_iterate hTo m) (hTs.iterate m) =
      (m : ℝ≥0∞) * fwdTopEntropy hTo hTs := by
  rw [← abstractEntropy_topPushforward_eq (isOpenMap_iterate hTo m) (hTs.iterate m),
    ← abstractEntropy_topPushforward_eq hTo hTs, topPushforward_iterate_eq_fun]
  exact abstractEntropy_iterate_of_isMeet_of_isFinite
    (isFiniteEntropy_topCoverH_iff.mpr inferInstance) (isLowerMap_topPushforward T hTo hTs) m

/-- Logarithmic law for all iterates on a non-compact space under `extMul` (`0 · ∞ = ∞`). -/
theorem fwdTopEntropy_iterate_eq_extMul_of_not_compact (hX : ¬ CompactSpace X) {T : X → X}
    (hTo : IsOpenMap T) (hTs : Function.Surjective T) (m : ℕ) :
    fwdTopEntropy (isOpenMap_iterate hTo m) (hTs.iterate m) =
      extMul (m : ℝ≥0∞) (fwdTopEntropy hTo hTs) := by
  rw [← abstractEntropy_topPushforward_eq (isOpenMap_iterate hTo m) (hTs.iterate m),
    ← abstractEntropy_topPushforward_eq hTo hTs, topPushforward_iterate_eq_fun hTo hTs m]
  rcases eq_or_ne m 0 with rfl | hm
  · rw [Nat.cast_zero]
    exact abstractEntropy_iterate_zero_of_not_isFinite _
      fun hfin ↦ hX (isFiniteEntropy_topCoverH_iff.mp hfin)
  · exact abstractEntropy_iterate_eq_extMul_of_pos (isLowerMap_topPushforward T hTo hTs)
      (Nat.pos_of_ne_zero hm)

/-- Logarithmic law for all iterates under `extMul` when `fwdTopEntropy hTo hTs < ⊤`. -/
theorem fwdTopEntropy_iterate_eq_extMul_of_lt_top {T : X → X} (hTo : IsOpenMap T)
    (hTs : Function.Surjective T) (hlt : fwdTopEntropy hTo hTs < ⊤) (m : ℕ) :
    fwdTopEntropy (isOpenMap_iterate hTo m) (hTs.iterate m) =
      extMul (m : ℝ≥0∞) (fwdTopEntropy hTo hTs) := by
  rw [← abstractEntropy_topPushforward_eq (isOpenMap_iterate hTo m) (hTs.iterate m),
    ← abstractEntropy_topPushforward_eq hTo hTs, topPushforward_iterate_eq_fun]
  exact abstractEntropy_iterate_of_isLowerMap_of_finite_entropy
    (isLowerMap_topPushforward T hTo hTs) (by rwa [abstractEntropy_topPushforward_eq]) m

theorem topPushforward_prodMap_openCoverProd {T : X → X} (hTo : IsOpenMap T)
    (hTs : Function.Surjective T) {S : Y → Y} (hSo : IsOpenMap S) (hSs : Function.Surjective S)
    (α : OpenCoverSpace X) (β : OpenCoverSpace Y) :
    topPushforward (Prod.map T S) (hTo.prodMap hSo) (hTs.prodMap hSs) (openCoverProd α β) =
      openCoverProd (topPushforward T hTo hTs α) (topPushforward S hSo hSs β) := by
  ext W; simp only [topPushforward_sets, openCoverProd_sets, Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, ⟨U, hU, V, hV, h1⟩, h2⟩ ↦ ⟨T '' U, ⟨U, hU, rfl⟩, S '' V, ⟨V, hV, rfl⟩,
      by rw [← h2, h1, Set.prodMap_image_prod]⟩,
    fun ⟨_, ⟨U, hU, rfl⟩, _, ⟨V, hV, rfl⟩, h⟩ ↦
      ⟨U ×ˢ V, ⟨U, hU, V, hV, rfl⟩, by rw [h, Set.prodMap_image_prod]⟩⟩

/-- Product inequality for forward topological entropy on compact spaces
((2)). -/
theorem fwdTopEntropy_prodMap_le [CompactSpace X] [CompactSpace Y] {T : X → X}
    (hTo : IsOpenMap T) (hTs : Function.Surjective T) {S : Y → Y} (hSo : IsOpenMap S)
    (hSs : Function.Surjective S) :
    fwdTopEntropy (hTo.prodMap hSo) (hTs.prodMap hSs) ≤
      fwdTopEntropy hTo hTs + fwdTopEntropy hSo hSs := by
  have hconn : IsLowerConnection (fProdEntropy (· + ·) (topCoverH (X := X)) (topCoverH (X := Y)))
      topCoverH (BinProdCover.map (topPushforward T hTo hTs) (topPushforward S hSo hSs))
      (topPushforward (Prod.map T S) (hTo.prodMap hSo) (hTs.prodMap hSs))
      (fun p : BinProdCover (OpenCoverSpace X) (OpenCoverSpace Y) ↦ openCoverProd p.fst p.snd) :=
    ⟨isLowerMorphism_openCoverProd.toIsLowerMap, fun p ↦ by
      dsimp only; rw [BinProdCover.map_fst, BinProdCover.map_snd]
      exact (topPushforward_prodMap_openCoverProd hTo hTs hSo hSs p.fst p.snd).ge⟩
  rw [← abstractEntropy_topPushforward_eq, ← abstractEntropy_topPushforward_eq hTo hTs,
    ← abstractEntropy_topPushforward_eq hSo hSs]
  exact (abstractEntropy_le_of_isLowerConnection isCofinalMap_openCoverProd hconn
    (monotone_topPushforward _ _ _)).trans_eq
    (abstractEntropy_binProdCover_add_map_eq (isLowerMap_topPushforward T hTo hTs)
      (isLowerMap_topPushforward S hSo hSs))

/-- Forward topological entropy cannot increase under continuous open surjective semiconjugacies
((3)). -/
theorem fwdTopEntropy_le_of_semiconj {π : X → Y} (hπc : Continuous π) (hπo : IsOpenMap π)
    (hπs : Function.Surjective π) {T : X → X} (hTo : IsOpenMap T) (hTs : Function.Surjective T)
    {S : Y → Y} (hSo : IsOpenMap S) (hSs : Function.Surjective S)
    (hconj : Function.Semiconj π T S) : fwdTopEntropy hSo hSs ≤ fwdTopEntropy hTo hTs := by
  have hconn : IsLowerConnection topCoverH topCoverH (topPushforward T hTo hTs)
      (topPushforward S hSo hSs) (topPushforward π hπo hπs) := by
    refine ⟨isLowerMap_topPushforward π hπo hπs, fun α ↦ ?_⟩
    rw [← topPushforward_comp, ← topPushforward_comp]
    exact (topPushforward_congr _ _ _ _ (funext hconj) α).le
  rw [← abstractEntropy_topPushforward_eq hSo hSs, ← abstractEntropy_topPushforward_eq hTo hTs]
  exact abstractEntropy_le_of_isLowerConnection (isCofinalMap_topPushforward hπc hπo hπs) hconn
    (monotone_topPushforward S hSo hSs)

/-- Topologically conjugate open surjections have equal forward topological entropy. -/
theorem fwdTopEntropy_eq_of_semiconj_homeomorph (e : X ≃ₜ Y) {T : X → X} (hTo : IsOpenMap T)
    (hTs : Function.Surjective T) {S : Y → Y} (hSo : IsOpenMap S) (hSs : Function.Surjective S)
    (hconj : Function.Semiconj e T S) : fwdTopEntropy hSo hSs = fwdTopEntropy hTo hTs :=
  le_antisymm (fwdTopEntropy_le_of_semiconj e.continuous e.isOpenMap e.surjective hTo hTs hSo hSs
      hconj)
    (fwdTopEntropy_le_of_semiconj e.symm.continuous e.symm.isOpenMap e.symm.surjective hSo hSs
      hTo hTs fun y ↦ e.injective (by rw [e.apply_symm_apply, hconj, e.apply_symm_apply]))

omit [TopologicalSpace X] in
/-- Complete invariance `T ⁻¹' S = S` yields forward invariance `MapsTo T S S`. -/
theorem mapsTo_of_preimage_eq {T : X → X} {S : Set X} (hpre : T ⁻¹' S = S) : Set.MapsTo T S S :=
  fun _ hx ↦ by rw [← hpre] at hx; exact hx

omit [TopologicalSpace X] in
/-- Restriction of a surjection to a completely invariant set `T ⁻¹' S = S` is surjective. -/
theorem surjective_restrict_of_preimage_eq {T : X → X} (hTs : Function.Surjective T) {S : Set X}
    (hpre : T ⁻¹' S = S) : Function.Surjective ((mapsTo_of_preimage_eq hpre).restrict T S S) := by
  rintro ⟨y, hy⟩; obtain ⟨x, rfl⟩ := hTs y; exact ⟨⟨x, hpre ▸ hy⟩, rfl⟩

omit [TopologicalSpace X] in
private lemma image_restrict_preimage_val {T : X → X} {S : Set X} (hpre : T ⁻¹' S = S)
    (U : Set X) :
    (mapsTo_of_preimage_eq hpre).restrict T S S '' ((Subtype.val : S → X) ⁻¹' U) =
      (Subtype.val : S → X) ⁻¹' (T '' U) := by
  ext ⟨y, hy⟩; simp only [Set.mem_image, Set.mem_preimage]
  exact ⟨fun ⟨⟨x, _⟩, hxU, hxy⟩ ↦ ⟨x, hxU, congrArg Subtype.val hxy⟩,
    fun ⟨x, hxU, hxy⟩ ↦ ⟨⟨x, by rw [← hpre]; change T x ∈ S; rwa [hxy]⟩, hxU, Subtype.ext hxy⟩⟩

/-- Restriction of an open map to a completely invariant set `T ⁻¹' S = S` is an open map. -/
theorem isOpenMap_restrict_of_preimage_eq {T : X → X} (hTo : IsOpenMap T) {S : Set X}
    (hpre : T ⁻¹' S = S) : IsOpenMap ((mapsTo_of_preimage_eq hpre).restrict T S S) := by
  intro V hV; obtain ⟨U, hUo, rfl⟩ := isOpen_induced_iff.mp hV
  rw [image_restrict_preimage_val hpre U]; exact (hTo U hUo).preimage continuous_subtype_val

/-- Cover trace commutes with pushforward on completely invariant subspaces. -/
theorem openCoverTrace_topPushforward_eq {T : X → X} (hTo : IsOpenMap T)
    (hTs : Function.Surjective T) {S : Set X} (hpre : T ⁻¹' S = S) (α : OpenCoverSpace X) :
    openCoverTrace S (topPushforward T hTo hTs α) =
      topPushforward ((mapsTo_of_preimage_eq hpre).restrict T S S)
        (isOpenMap_restrict_of_preimage_eq hTo hpre)
        (surjective_restrict_of_preimage_eq hTs hpre) (openCoverTrace S α) := by
  ext V; simp only [openCoverTrace_sets, topPushforward_sets, Dynamics.mem_coverPreimage_iff,
    Set.mem_image]
  exact ⟨fun ⟨_, ⟨U, hU, rfl⟩, h⟩ ↦ ⟨(Subtype.val : S → X) ⁻¹' U, ⟨U, hU, rfl⟩,
      (image_restrict_preimage_val hpre U).trans h⟩,
    fun ⟨_, ⟨U, hU, rfl⟩, h⟩ ↦ ⟨T '' U, ⟨U, hU, rfl⟩,
      (image_restrict_preimage_val hpre U).symm.trans h⟩⟩

/-- Restriction to a completely invariant extension closed subspace cannot increase forward
topological entropy. -/
theorem fwdTopEntropy_restrict_le_of_isExtensionClosed {T : X → X} (hTo : IsOpenMap T)
    (hTs : Function.Surjective T) {S : Set X} (hS : IsExtensionClosed S) (hpre : T ⁻¹' S = S) :
    fwdTopEntropy (isOpenMap_restrict_of_preimage_eq hTo hpre)
      (surjective_restrict_of_preimage_eq hTs hpre) ≤ fwdTopEntropy hTo hTs := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · have _ : IsEmpty (∅ : Set X) := Set.isEmpty_coe_sort.mpr rfl
    rw [fwdTopEntropy_empty]; exact bot_le
  · have hconn : IsLowerConnection topCoverH topCoverH (topPushforward T hTo hTs)
        (topPushforward ((mapsTo_of_preimage_eq hpre).restrict T S S)
          (isOpenMap_restrict_of_preimage_eq hTo hpre)
          (surjective_restrict_of_preimage_eq hTs hpre)) (openCoverTrace S) :=
      ⟨(isLowerMorphism_openCoverTrace S).toIsLowerMap,
       fun α ↦ (openCoverTrace_topPushforward_eq hTo hTs hpre α).le⟩
    rw [← abstractEntropy_topPushforward_eq, ← abstractEntropy_topPushforward_eq hTo hTs]
    exact abstractEntropy_le_of_isLowerConnection (hS.isCofinalMap_openCoverTrace hSne) hconn
      (monotone_topPushforward _ _ _)

omit [TopologicalSpace X] in
private lemma subcoverMincard_univ_le_add {X₁ X₂ : Set X} (hcov : X₁ ∪ X₂ = Set.univ)
    (C : Set (Set X)) :
    Dynamics.subcoverMincard Set.univ C ≤
      Dynamics.subcoverMincard X₁ C + Dynamics.subcoverMincard X₂ C := by
  classical
  rcases eq_top_or_lt_top (Dynamics.subcoverMincard X₁ C) with h1 | h1; · simp [h1]
  rcases eq_top_or_lt_top (Dynamics.subcoverMincard X₂ C) with h2 | h2; · simp [h2]
  obtain ⟨G₁, hG₁s, hG₁c, hG₁k⟩ := (Dynamics.subcoverMincard_finite_iff X₁ C).mp h1
  obtain ⟨G₂, hG₂s, hG₂c, hG₂k⟩ := (Dynamics.subcoverMincard_finite_iff X₂ C).mp h2
  have hGcov : Set.univ ⊆ ⋃ A ∈ G₁ ∪ G₂, A := by
    rw [← hcov]; rintro x (hx₁ | hx₂)
    · obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (hG₁c hx₁)
      exact Set.mem_iUnion₂.mpr ⟨A, Finset.mem_union_left _ hA, hxA⟩
    · obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (hG₂c hx₂)
      exact Set.mem_iUnion₂.mpr ⟨A, Finset.mem_union_right _ hA, hxA⟩
  calc Dynamics.subcoverMincard Set.univ C
      ≤ ((G₁ ∪ G₂).card : ℕ∞) :=
        Dynamics.subcoverMincard_le_card (Finset.coe_union G₁ G₂ ▸ Set.union_subset hG₁s hG₂s) hGcov
    _ ≤ ((G₁.card + G₂.card : ℕ) : ℕ∞) := WithTop.coe_le_coe.mpr (Finset.card_union_le G₁ G₂)
    _ = Dynamics.subcoverMincard X₁ C + Dynamics.subcoverMincard X₂ C := by
        rw [Nat.cast_add, hG₁k, hG₂k]

/-- Finite union formula for forward topological entropy on completely invariant extension closed
subspaces (repaired (4)). -/
theorem fwdTopEntropy_union_eq {T : X → X} (hTo : IsOpenMap T) (hTs : Function.Surjective T)
    {X₁ X₂ : Set X} (h₁ : IsExtensionClosed X₁) (h₂ : IsExtensionClosed X₂)
    (hcov : X₁ ∪ X₂ = Set.univ) (hpre₁ : T ⁻¹' X₁ = X₁) (hpre₂ : T ⁻¹' X₂ = X₂) :
    fwdTopEntropy hTo hTs =
      max (fwdTopEntropy (isOpenMap_restrict_of_preimage_eq hTo hpre₁)
            (surjective_restrict_of_preimage_eq hTs hpre₁))
          (fwdTopEntropy (isOpenMap_restrict_of_preimage_eq hTo hpre₂)
            (surjective_restrict_of_preimage_eq hTs hpre₂)) := by
  refine le_antisymm ?_
    (max_le (fwdTopEntropy_restrict_le_of_isExtensionClosed hTo hTs h₁ hpre₁)
      (fwdTopEntropy_restrict_le_of_isExtensionClosed hTo hTs h₂ hpre₂))
  let l₁ := topPushforward ((mapsTo_of_preimage_eq hpre₁).restrict T X₁ X₁)
    (isOpenMap_restrict_of_preimage_eq hTo hpre₁) (surjective_restrict_of_preimage_eq hTs hpre₁)
  let l₂ := topPushforward ((mapsTo_of_preimage_eq hpre₂).restrict T X₂ X₂)
    (isOpenMap_restrict_of_preimage_eq hTo hpre₂) (surjective_restrict_of_preimage_eq hTs hpre₂)
  let μ : OpenCoverSpace X → BinProdCover (OpenCoverSpace X₁) (OpenCoverSpace X₂) :=
    fun α ↦ ⟨openCoverTrace X₁ α, openCoverTrace X₂ α⟩
  have hμ_upper : IsUpperConnection topCoverH
      (fProdEntropy extLogSumExp (topCoverH (X := X₁)) (topCoverH (X := X₂)))
      (topPushforward T hTo hTs) (BinProdCover.map l₁ l₂) μ :=
    ⟨⟨fun _ _ hαβ ↦ ⟨monotone_openCoverTrace X₁ hαβ, monotone_openCoverTrace X₂ hαβ⟩,
      fun α β ↦ (BinProdCover.ext (openCoverTrace_meet X₁ α β) (openCoverTrace_meet X₂ α β)).ge,
      fun α ↦ by
        rw [fProdEntropy_apply, topCoverH_def, topCoverH_def, topCoverH_def, topCoverCard_def,
          topCoverCard_openCoverTrace, topCoverCard_openCoverTrace]
        exact (extLog_monotone (subcoverMincard_univ_le_add hcov α.sets)).trans
          (extLog_add_le_extLogSumExp _ _)⟩,
     fun α ↦ (BinProdCover.ext
       (by simp only [μ, BinProdCover.map_fst]
           exact openCoverTrace_topPushforward_eq hTo hTs hpre₁ α)
       (by simp only [μ, BinProdCover.map_snd]
           exact openCoverTrace_topPushforward_eq hTo hTs hpre₂ α)).ge⟩
  have _ : IsEntropyFn (fProdEntropy extLogSumExp (topCoverH (X := X₁)) (topCoverH (X := X₂))) :=
    isEntropyFn_fProdEntropy isEntropyCoupling_extLogSumExp
  rw [← abstractEntropy_topPushforward_eq hTo hTs, ← abstractEntropy_topPushforward_eq,
    ← abstractEntropy_topPushforward_eq]
  exact (abstractEntropy_le_of_isUpperConnection hμ_upper
    (BinProdCover.monotone_map (monotone_topPushforward _ _ _)
      (monotone_topPushforward _ _ _))).trans_eq
    (abstractEntropy_extLogSumExp_map (isLowerMap_topPushforward _ _ _)
      (isLowerMap_topPushforward _ _ _))

/-- Closed-union specialization of `fwdTopEntropy_union_eq`. -/
theorem fwdTopEntropy_union_eq_of_isClosed {T : X → X} (hTo : IsOpenMap T)
    (hTs : Function.Surjective T) {X₁ X₂ : Set X} (h₁ : IsClosed X₁) (h₂ : IsClosed X₂)
    (hcov : X₁ ∪ X₂ = Set.univ) (hpre₁ : T ⁻¹' X₁ = X₁) (hpre₂ : T ⁻¹' X₂ = X₂) :
    fwdTopEntropy hTo hTs =
      max (fwdTopEntropy (isOpenMap_restrict_of_preimage_eq hTo hpre₁)
            (surjective_restrict_of_preimage_eq hTs hpre₁))
          (fwdTopEntropy (isOpenMap_restrict_of_preimage_eq hTo hpre₂)
            (surjective_restrict_of_preimage_eq hTs hpre₂)) :=
  fwdTopEntropy_union_eq hTo hTs (IsClosed.isExtensionClosed h₁) (IsClosed.isExtensionClosed h₂)
    hcov hpre₁ hpre₂

/-- Erratum witness for omitted `MapsTo T X_i X_i` in (4): on discrete `ℤ` with
`T n = n + 1` (open surjection), `X₁ = {n : ℤ | n ≤ 0}` and `X₂ = Set.univ` are closed (hence
extension closed), cover `ℤ`, and satisfy `T ⁻¹' X_i ⊆ X_i`, yet `¬ MapsTo T X₁ X₁`. -/
theorem exists_open_surjective_preimage_subset_not_mapsTo :
    ∃ (T : ℤ → ℤ) (X₁ X₂ : Set ℤ),
      IsOpenMap T ∧ Function.Surjective T ∧
      IsExtensionClosed X₁ ∧ IsExtensionClosed X₂ ∧
      X₁ ∪ X₂ = Set.univ ∧ T ⁻¹' X₁ ⊆ X₁ ∧ T ⁻¹' X₂ ⊆ X₂ ∧
      ¬ Set.MapsTo T X₁ X₁ :=
  ⟨fun n ↦ n + 1, {n : ℤ | n ≤ 0}, Set.univ,
    fun _ _ ↦ isOpen_discrete _, fun m ↦ ⟨m - 1, sub_add_cancel m 1⟩,
    IsClosed.isExtensionClosed (isClosed_discrete _), IsClosed.isExtensionClosed isClosed_univ,
    Set.union_univ _, fun n hn ↦ by change n ≤ 0; change n + 1 ≤ 0 at hn; omega,
    fun _ _ ↦ trivial, fun h ↦ by have : (0 : ℤ) + 1 ≤ 0 := h (le_refl (0 : ℤ)); omega⟩

/-- Topological entropy of a disjoint union `Sum.map f g` is the maximum of the two summands. -/
theorem topEntropy_sumMap_eq {f : X → X} (hf : Continuous f) {g : Y → Y} (hg : Continuous g) :
    topEntropy (hf.sumMap hg) = max (topEntropy hf) (topEntropy hg) := by
  let X₁ : Set (X ⊕ Y) := Set.range Sum.inl; let X₂ : Set (X ⊕ Y) := Set.range Sum.inr
  have hcov : X₁ ∪ X₂ = Set.univ := by ext p; cases p <;> simp [X₁, X₂]
  have hT₁ : Set.MapsTo (Sum.map f g) X₁ X₁ := by rintro _ ⟨x, rfl⟩; exact ⟨f x, rfl⟩
  have hT₂ : Set.MapsTo (Sum.map f g) X₂ X₂ := by rintro _ ⟨y, rfl⟩; exact ⟨g y, rfl⟩
  rw [topEntropy_union_eq_of_isClosed (hf.sumMap hg) isClosed_range_inl isClosed_range_inr hcov
    hT₁ hT₂]
  exact congrArg₂ max
    (topEntropy_eq_of_semiconj_homeomorph (Topology.IsEmbedding.inl (X := X) (Y := Y)).toHomeomorph
      hf ((hf.sumMap hg).restrict hT₁) fun _ ↦ Subtype.ext rfl)
    (topEntropy_eq_of_semiconj_homeomorph (Topology.IsEmbedding.inr (X := X) (Y := Y)).toHomeomorph
      hg ((hf.sumMap hg).restrict hT₂) fun _ ↦ Subtype.ext rfl)

/-- Forward topological entropy of a disjoint union `Sum.map f g` is the maximum of the two
summands. -/
theorem fwdTopEntropy_sumMap_eq {f : X → X} (hfo : IsOpenMap f) (hfs : Function.Surjective f)
    {g : Y → Y} (hgo : IsOpenMap g) (hgs : Function.Surjective g) :
    fwdTopEntropy (hfo.sumMap hgo) (hfs.sumMap hgs) =
      max (fwdTopEntropy hfo hfs) (fwdTopEntropy hgo hgs) := by
  let X₁ : Set (X ⊕ Y) := Set.range Sum.inl; let X₂ : Set (X ⊕ Y) := Set.range Sum.inr
  have hcov : X₁ ∪ X₂ = Set.univ := by ext p; cases p <;> simp [X₁, X₂]
  have hpre₁ : Sum.map f g ⁻¹' X₁ = X₁ := by ext p; cases p <;> simp [X₁]
  have hpre₂ : Sum.map f g ⁻¹' X₂ = X₂ := by ext p; cases p <;> simp [X₂]
  rw [fwdTopEntropy_union_eq_of_isClosed (hfo.sumMap hgo) (hfs.sumMap hgs) isClosed_range_inl
    isClosed_range_inr hcov hpre₁ hpre₂]
  exact congrArg₂ max
    (fwdTopEntropy_eq_of_semiconj_homeomorph
      (Topology.IsEmbedding.inl (X := X) (Y := Y)).toHomeomorph hfo hfs
      (isOpenMap_restrict_of_preimage_eq (hfo.sumMap hgo) hpre₁)
      (surjective_restrict_of_preimage_eq (hfs.sumMap hgs) hpre₁) fun _ ↦ Subtype.ext rfl)
    (fwdTopEntropy_eq_of_semiconj_homeomorph
      (Topology.IsEmbedding.inr (X := X) (Y := Y)).toHomeomorph hgo hgs
      (isOpenMap_restrict_of_preimage_eq (hfo.sumMap hgo) hpre₂)
      (surjective_restrict_of_preimage_eq (hfs.sumMap hgs) hpre₂) fun _ ↦ Subtype.ext rfl)

end MainTheorem

/-! ### Shift Maps -/

section ShiftExamples

private lemma card_le_subcoverMincard_of_sep {X ι : Type*} [Fintype ι] {C : Set (Set X)}
    (p : ι → X) (hsep : ∀ i j, i ≠ j → ∀ E ∈ C, p i ∈ E → p j ∈ E → False) :
    (Fintype.card ι : ℕ∞) ≤ Dynamics.subcoverMincard Set.univ C := by
  classical
  rw [Dynamics.subcoverMincard_def]
  refine le_iInf fun G ↦ le_iInf fun hGsub ↦ le_iInf fun hGcov ↦ ?_
  choose pick hpm hpi using fun i : ι ↦ Set.mem_iUnion₂.mp (hGcov (Set.mem_univ (p i)))
  have hpinj : Function.Injective pick := fun i j hij ↦ by_contra fun hne ↦
    hsep i j hne (pick i) (hGsub (hpm i)) (hpi i) (hij ▸ hpi j)
  exact WithTop.coe_le_coe.mpr <|
    (Finset.card_image_of_injective Finset.univ hpinj).symm.trans_le
      (Finset.card_le_card fun _ hE ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp hE; hi ▸ hpm i)

private lemma extLog_le_topEntropy_of_card_ge {X : Type*} [TopologicalSpace X] {T : X → X}
    (hT : Continuous T) (α : OpenCoverSpace X) {b : ℕ}
    (hcard : ∀ n : ℕ, 1 ≤ n →
      ((b : ℕ∞) ^ n) ≤ Dynamics.subcoverMincard Set.univ (Dynamics.dynSetCover T α.sets n)) :
    extLog (b : ℕ∞) ≤ topEntropy hT := by
  rw [topEntropy_def]
  refine le_trans ?_ (le_iSup (topRelEntropy hT) α)
  rw [topRelEntropy_def]
  refine le_trans (by rw [Filter.limsup_const]) (Filter.limsup_le_limsup
    (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩))
  have hlog : (n : ℝ≥0∞) * extLog (b : ℕ∞) ≤
      topCoverH (dynCover (topPullback T hT) α 0 (n - 1)) := by
    rw [← extLog_pow, topCoverH_def, topCoverCard_dynCover_eq_subcoverMincard hT α hn]
    exact extLog_monotone (hcard n hn)
  calc extLog (b : ℕ∞) = (n : ℝ≥0∞) * extLog (b : ℕ∞) / (n : ℝ≥0∞) := by
        rw [mul_comm, ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.mpr (by omega))
          (ENNReal.natCast_ne_top n)]
    _ ≤ _ := ENNReal.div_le_div_right hlog _

private lemma relEntropy_eq_zero_of_eventually_one_le {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (lam : OpenCoverSpace X → OpenCoverSpace X) (α : OpenCoverSpace X)
    {m : ℕ} (h1 : ∀ k ≥ m, (𝟙ᶜ : OpenCoverSpace X) ≤ lam^[k] α) :
    relEntropy topCoverH lam α = 0 := by
  have hdyn_eq : ∀ n ≥ m, dynCover lam α 0 n ≈ᶜ dynCover lam α 0 m := fun n hn ↦ by
    refine ⟨dynCover_le_dynCover lam α le_rfl hn (Nat.zero_le m), ?_⟩
    rw [dynCover_def lam α 0 n]
    refine (IsMeetCoverSpace.le_iterMeet_iff (C := OpenCoverSpace X) (Nat.zero_le n)).mpr
      fun k _ _ ↦ ?_
    by_cases hkm : k ≤ m
    · exact dynCover_le_of_mem lam α (Nat.zero_le k) hkm
    · exact (show dynCover lam α 0 m ≤ 𝟙ᶜ from fun A _ ↦ ⟨Set.univ, rfl, Set.subset_univ A⟩).trans
        (h1 k (by omega))
  have htend : Filter.Tendsto (fun n : ℕ ↦ topCoverH (dynCover lam α 0 m) / (n : ℝ≥0∞))
      Filter.atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
      (Or.inr (isFiniteEntropy_topCoverH_iff.mpr inferInstance _).ne)
  have hev : (fun n : ℕ ↦ topCoverH (dynCover lam α 0 (n - 1)) / (n : ℝ≥0∞)) =ᶠ[Filter.atTop]
      fun n : ℕ ↦ topCoverH (dynCover lam α 0 m) / (n : ℝ≥0∞) :=
    Filter.eventually_atTop.mpr ⟨m + 1, fun n hn ↦ by
      dsimp only; rw [IsEntropyFn.eq_of_coverEquiv (h := topCoverH) (hdyn_eq (n - 1) (by omega))]⟩
  rw [relEntropy_def, Filter.limsup_congr hev, htend.limsup_eq]

private lemma fwdTopEntropy_eq_zero_of_eventually_image_univ {X : Type*} [TopologicalSpace X]
    [CompactSpace X] {T : X → X} (hTo : IsOpenMap T) (hTs : Function.Surjective T)
    (h : ∀ U : Set X, IsOpen U → U.Nonempty → ∃ m : ℕ, ∀ k ≥ m, T^[k] '' U = Set.univ) :
    fwdTopEntropy hTo hTs = 0 := by
  by_cases hX : IsEmpty X
  · exact fwdTopEntropy_empty hTo hTs
  obtain ⟨x₀⟩ := not_isEmpty_iff.mp hX
  rw [fwdTopEntropy_def]; refine le_antisymm (iSup_le fun α ↦ ?_) bot_le
  obtain ⟨U, hUα, hx₀U⟩ := α.mem_sets_exists x₀
  obtain ⟨m, hm⟩ := h U (α.isOpen hUα) ⟨x₀, hx₀U⟩
  rw [fwdTopRelEntropy_def, relEntropy_eq_zero_of_eventually_one_le _ α (m := m) fun k hk _ hE ↦ by
    rw [openCoverSpace_one_sets, Set.mem_singleton_iff] at hE; subst hE
    exact ⟨Set.univ, (topPushforward_iterate T hTo hTs k α).symm ▸ ⟨U, hUα, hm k hk⟩, subset_rfl⟩]

/-- The one-sided shift `Dynamics.oneSidedShift` is an open map. -/
theorem isOpenMap_oneSidedShift {X : Type*} [TopologicalSpace X] :
    IsOpenMap (Dynamics.oneSidedShift (A := X)) := by
  classical
  intro U hU; rw [isOpen_iff_forall_mem_open]; rintro y ⟨x, hxU, rfl⟩
  obtain ⟨I, u, hu, hIsub⟩ := isOpen_pi_iff.mp hU x hxU
  let J : Finset ℕ := (I.erase 0).image (· - 1)
  refine ⟨(J : Set ℕ).pi fun k ↦ u (k + 1), fun z hz ↦ ?_,
    isOpen_set_pi J.finite_toSet fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · refine ⟨fun n ↦ match n with | 0 => x 0 | k + 1 => z k, hIsub fun i hi ↦ ?_, funext fun _ ↦ rfl⟩
    cases i with
    | zero => exact (hu 0 hi).2
    | succ k => exact hz k (Finset.mem_image.mpr ⟨k + 1, Finset.mem_erase.mpr ⟨by omega, hi⟩, rfl⟩)
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hj)
    obtain ⟨hi0, hiI⟩ := Finset.mem_erase.mp hi
    rw [show i - 1 + 1 = i by omega]; exact (hu i hiI).1
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hj)
    obtain ⟨hi0, hiI⟩ := Finset.mem_erase.mp hi
    change x (i - 1 + 1) ∈ u (i - 1 + 1); rw [show i - 1 + 1 = i by omega]; exact (hu i hiI).2

/-- The one-sided shift `Dynamics.oneSidedShift` is surjective. -/
theorem surjective_oneSidedShift {X : Type*} :
    Function.Surjective (Dynamics.oneSidedShift (A := X)) := fun y ↦
  ⟨fun n ↦ match n with | 0 => y 0 | k + 1 => y k, funext fun _ ↦ rfl⟩

/-- Forward topological entropy of the one-sided shift on a compact alphabet vanishes. -/
theorem fwdTopEntropy_oneSidedShift_eq_zero {X : Type*} [TopologicalSpace X] [CompactSpace X] :
    fwdTopEntropy (isOpenMap_oneSidedShift (X := X)) surjective_oneSidedShift = 0 := by
  refine fwdTopEntropy_eq_zero_of_eventually_image_univ _ _ fun U hU ⟨x₀, hx₀U⟩ ↦ ?_
  obtain ⟨I, u, hu, hIsub⟩ := isOpen_pi_iff.mp hU x₀ hx₀U
  refine ⟨I.sup id + 1, fun k hk ↦ Set.eq_univ_iff_forall.mpr fun z ↦ ?_⟩
  refine ⟨fun n ↦ if n < k then x₀ n else z (n - k), hIsub fun i hi ↦ ?_, funext fun j ↦ ?_⟩
  · have hik : i < k := Nat.lt_of_le_of_lt (Finset.le_sup (f := id) hi) (by omega)
    simpa [hik] using (hu i hi).2
  · rw [Dynamics.oneSidedShift_iterate_apply]; simp [show ¬ j + k < k by omega]

private lemma extLog_le_topEntropy_oneSidedShift_of_embedding {X : Type*} [TopologicalSpace X]
    [T1Space X] {k : ℕ} (hk : 2 ≤ k) (f : Fin k ↪ X) :
    extLog (k : ℕ∞) ≤ topEntropy (Dynamics.continuous_oneSidedShift (A := X)) := by
  classical
  let V : Fin k → Set X := fun i ↦ (f '' {j : Fin k | j ≠ i})ᶜ
  have hfV : ∀ i j : Fin k, f j ∈ V i ↔ j = i := fun i j ↦ by
    simp only [V, Set.mem_compl_iff, Set.mem_image, Set.mem_ofPred_eq, not_exists, not_and]
    exact ⟨fun h ↦ by_contra fun hne ↦ h j hne rfl, fun h r hr hfr ↦ hr (f.injective hfr ▸ h)⟩
  let α : OpenCoverSpace (ℕ → X) :=
    ⟨Set.range (fun i : Fin k ↦ (fun w : ℕ → X ↦ w 0) ⁻¹' V i), Dynamics.isOpenCover_iff.mpr
      ⟨fun _ ⟨i, hi⟩ ↦ hi ▸ (Set.toFinite _).isClosed.isOpen_compl.preimage (continuous_apply 0),
       fun w _ ↦ by
        by_cases hw : ∃ i : Fin k, w 0 = f i
        · obtain ⟨i, hi⟩ := hw
          exact Set.mem_sUnion.mpr ⟨_, ⟨i, rfl⟩, by simpa [hi] using (hfV i i).mpr rfl⟩
        · exact Set.mem_sUnion.mpr ⟨_, ⟨⟨0, by omega⟩, rfl⟩, fun ⟨j, _, hj⟩ ↦ hw ⟨j, hj.symm⟩⟩⟩⟩
  refine extLog_le_topEntropy_of_card_ge _ α fun n hn ↦ ?_
  let wSeq : (Fin n → Fin k) → (ℕ → X) := fun v r ↦
    if hr : r < n then f (v ⟨r, hr⟩) else f ⟨0, by omega⟩
  have hle := card_le_subcoverMincard_of_sep (C := Dynamics.dynSetCover _ α.sets n) wSeq
    fun v₁ v₂ hne E hE h1 h2 ↦ hne <| by
      obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      obtain ⟨A, hA, rfl⟩ := Dynamics.mem_dynSetCover_succ_iff.mp hE
      ext r; obtain ⟨i, hi⟩ := hA r
      have heval : ∀ v : Fin (n' + 1) → Fin k, wSeq v ∈ ⋂ s : Fin (n' + 1),
          (Dynamics.oneSidedShift (A := X))^[(s : ℕ)] ⁻¹' A s → v r = i := fun v hv ↦ by
        have hm := Set.mem_iInter.mp hv r
        rw [Set.mem_preimage, ← hi, Set.mem_preimage, Dynamics.oneSidedShift_iterate_apply,
          zero_add] at hm; dsimp only [wSeq] at hm; rw [dite_eq_left r.2] at hm
        exact (hfV i (v r)).mp hm
      rw [heval v₁ h1, heval v₂ h2]
  simpa using hle

private def evalZeroCover {I X : Type*} [TopologicalSpace X] [DiscreteTopology X] (i₀ : I) :
    OpenCoverSpace (I → X) :=
  ⟨Set.range (fun a : X ↦ (fun w : I → X ↦ w i₀) ⁻¹' {a}), Dynamics.isOpenCover_iff.mpr
    ⟨fun _ ⟨a, ha⟩ ↦ ha ▸ (isOpen_discrete {a}).preimage (continuous_apply i₀), fun w _ ↦
      Set.mem_sUnion.mpr ⟨_, ⟨w i₀, rfl⟩, rfl⟩⟩⟩

private lemma topCoverCard_evalZero_le {I X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    [Finite X] (i₀ : I) : topCoverCard (evalZeroCover (X := X) i₀) ≤ ENat.card X := by
  classical
  have _ : Fintype X := Fintype.ofFinite X
  let G : Finset (Set (I → X)) := Finset.univ.image fun a : X ↦ (fun w : I → X ↦ w i₀) ⁻¹' {a}
  have hGsub : (G : Set (Set (I → X))) ⊆ (evalZeroCover (X := X) i₀).sets := by
    rintro _ hE; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hE); exact ⟨a, rfl⟩
  rw [topCoverCard_def]
  calc Dynamics.subcoverMincard Set.univ _
      ≤ (G.card : ℕ∞) := Dynamics.subcoverMincard_le_card hGsub fun w _ ↦
        Set.mem_iUnion₂.mpr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (w i₀)), rfl⟩
    _ ≤ (Fintype.card X : ℕ∞) := WithTop.coe_le_coe.mpr Finset.card_image_le
    _ = ENat.card X := by rw [ENat.card_eq_coe_fintype_card]

private lemma topEntropy_oneSidedShift_le_of_finite {X : Type*} [TopologicalSpace X] [T1Space X]
    [Finite X] :
    topEntropy (Dynamics.continuous_oneSidedShift (A := X)) ≤ extLog (ENat.card X) := by
  classical
  have _ : DiscreteTopology X := Finite.instDiscreteTopology
  have _ : CompactSpace X := Finite.compactSpace
  by_cases hX : IsEmpty X
  · rw [topEntropy_empty]; exact bot_le
  have _ : Nonempty X := not_isEmpty_iff.mp hX
  let α : OpenCoverSpace (ℕ → X) := evalZeroCover 0
  have hgen : IsPosGenerator (topPullback (Dynamics.oneSidedShift (A := X))
      Dynamics.continuous_oneSidedShift) α := isPosGenerator_iff.mpr fun β ↦ by
    choose B hB m hm using fun w : ℕ → X ↦ show ∃ B ∈ β.sets, ∃ m : ℕ,
        {z : ℕ → X | ∀ j ≤ m, z j = w j} ⊆ B from by
      obtain ⟨B, hB, hwB⟩ := β.mem_sets_exists w
      obtain ⟨I, u, hu, hIsub⟩ := isOpen_pi_iff.mp (β.isOpen hB) w hwB
      exact ⟨B, hB, I.sup id, fun z hz ↦ hIsub fun i hi ↦ by
        rw [hz i (Finset.le_sup (f := id) hi)]; exact (hu i hi).2⟩
    let C : (ℕ → X) → Set (ℕ → X) := fun w ↦ {z : ℕ → X | ∀ j ≤ m w, z j = w j}
    have hCopen : ∀ w, IsOpen (C w) := fun w ↦ by
      rw [show C w = ⋂ j : Fin (m w + 1), (fun z : ℕ → X ↦ z j) ⁻¹' {w j} by
        ext z; simp only [C, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
          Set.mem_singleton_iff]
        exact ⟨fun h j ↦ h j.1 (by omega), fun h j hj ↦ h ⟨j, by omega⟩⟩]
      exact isOpen_iInter_of_finite fun j ↦ (isOpen_discrete _).preimage (continuous_apply j.1)
    obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover C hCopen
      (fun w _ ↦ Set.mem_iUnion.mpr ⟨w, fun _ _ ↦ rfl⟩)
    let M : ℕ := F.sup m; refine ⟨M, fun E hE ↦ ?_⟩
    rw [dynCover_topPullback_sets_eq, Dynamics.mem_dynSetCover_succ_iff] at hE
    obtain ⟨A, hA, rfl⟩ := hE
    set S := ⋂ k : Fin (M + 1), (Dynamics.oneSidedShift (A := X))^[(k : ℕ)] ⁻¹' A k
    rcases S.eq_empty_or_nonempty with hemp | ⟨z₀, hz₀⟩
    · obtain ⟨B₀, hB₀, _⟩ := β.mem_sets_exists (fun _ ↦ Classical.arbitrary X)
      exact ⟨B₀, hB₀, hemp ▸ Set.empty_subset _⟩
    · obtain ⟨w, hwF, hz₀w⟩ := Set.mem_iUnion₂.mp (hFcov (Set.mem_univ z₀))
      refine ⟨B w, hB w, fun z hz ↦ hm w fun j hj ↦ ?_⟩
      have hjM : j < M + 1 := Nat.lt_succ_of_le (hj.trans (Finset.le_sup hwF))
      obtain ⟨a, ha⟩ := hA ⟨j, hjM⟩
      have heval : ∀ u ∈ S, u j = a := fun u hu ↦ by
        have h := Set.mem_iInter.mp hu ⟨j, hjM⟩
        rwa [Set.mem_preimage, ← ha, Set.mem_preimage, Dynamics.oneSidedShift_iterate_apply,
          zero_add] at h
      rw [heval z hz, ← heval z₀ hz₀, hz₀w j hj]
  rw [← abstractEntropy_topPullback_eq,
    abstractEntropy_eq_relEntropy_of_isPosGenerator (isCoverMorphism_topPullback _ _) hgen]
  refine (relEntropy_le_entropy_of_isLowerMap
    (isLowerMorphism_topPullback _ _).toIsLowerMap α).trans ?_
  rw [topCoverH_def]; exact extLog_monotone (topCoverCard_evalZero_le 0)

private lemma topEntropy_twoSidedShift_le_of_finite {X : Type*} [TopologicalSpace X] [T1Space X]
    [Finite X] :
    topEntropy (Dynamics.twoSidedShift X).continuous ≤ extLog (ENat.card X) := by
  classical
  have _ : DiscreteTopology X := Finite.instDiscreteTopology
  have _ : CompactSpace X := Finite.compactSpace
  by_cases hX : IsEmpty X
  · rw [topEntropy_empty]; exact bot_le
  have _ : Nonempty X := not_isEmpty_iff.mp hX
  let σ := Dynamics.twoSidedShift X; let α : OpenCoverSpace (ℤ → X) := evalZeroCover 0
  have hgen : IsGenerator (topPullbackHomeo σ) α := isGenerator_iff.mpr fun β ↦ by
    choose B hB m hm using fun w : ℤ → X ↦ show ∃ B ∈ β.sets, ∃ m : ℕ,
        {z : ℤ → X | ∀ j : ℤ, j.natAbs ≤ m → z j = w j} ⊆ B from by
      obtain ⟨B, hB, hwB⟩ := β.mem_sets_exists w
      obtain ⟨I, u, hu, hIsub⟩ := isOpen_pi_iff.mp (β.isOpen hB) w hwB
      exact ⟨B, hB, I.sup Int.natAbs, fun z hz ↦ hIsub fun i hi ↦ by
        rw [hz i (Finset.le_sup (f := Int.natAbs) hi)]; exact (hu i hi).2⟩
    let C : (ℤ → X) → Set (ℤ → X) := fun w ↦ {z : ℤ → X | ∀ j : ℤ, j.natAbs ≤ m w → z j = w j}
    have hCopen : ∀ w, IsOpen (C w) := fun w ↦ by
      have _ : Finite {j : ℤ // j.natAbs ≤ m w} :=
        ((Set.finite_Icc (-(m w : ℤ)) (m w : ℤ)).subset
          (show {j : ℤ | j.natAbs ≤ m w} ⊆ Set.Icc (-(m w : ℤ)) (m w : ℤ) from fun j hj ↦ by
            simp only [Set.mem_Icc]; change j.natAbs ≤ m w at hj; omega)).to_subtype
      rw [show C w = ⋂ j : {j : ℤ // j.natAbs ≤ m w}, (fun z : ℤ → X ↦ z j.1) ⁻¹' {w j.1} by
        ext z; simp [C]]
      exact isOpen_iInter_of_finite fun j ↦ (isOpen_discrete _).preimage (continuous_apply j.1)
    obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover C hCopen
      (fun w _ ↦ Set.mem_iUnion.mpr ⟨w, fun _ _ ↦ rfl⟩)
    let M : ℕ := F.sup m; refine ⟨M, fun E hE ↦ ?_⟩
    have hmem_z : ∀ k : ℤ, -(M : ℤ) ≤ k → k ≤ (M : ℤ) →
        ∃ a : X, ∀ z ∈ E, z k = a := fun k hk1 hk2 ↦ by
      obtain ⟨A, hA, hEA⟩ := zDynCover_le_of_mem (topPullbackHomeo σ) α hk1 hk2 E hE
      rw [topPullbackHomeo_zpow, topPullback_sets, Dynamics.mem_coverPreimage_iff] at hA
      obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := hA
      exact ⟨a, fun z hz ↦ by simpa [σ, Dynamics.twoSidedShift_zpow_apply] using hEA hz⟩
    rcases E.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
    · obtain ⟨B₀, hB₀, _⟩ := β.mem_sets_exists (fun _ ↦ Classical.arbitrary X)
      exact ⟨B₀, hB₀, Set.empty_subset _⟩
    · obtain ⟨w, hwF, hz₀w⟩ := Set.mem_iUnion₂.mp (hFcov (Set.mem_univ z₀))
      refine ⟨B w, hB w, fun z hz ↦ hm w fun j hj ↦ ?_⟩
      have hjM : j.natAbs ≤ M := hj.trans (Finset.le_sup hwF)
      obtain ⟨a, ha⟩ := hmem_z j (by omega) (by omega)
      rw [ha z hz, ← ha z₀ hz₀, hz₀w j hj]
  have hfun : (⇑(topPullbackHomeo σ) : OpenCoverSpace (ℤ → X) → OpenCoverSpace (ℤ → X)) =
      topPullback σ σ.continuous := funext (topPullbackHomeo_apply σ)
  rw [← abstractEntropy_topPullback_eq, ← hfun,
    abstractEntropy_eq_relEntropy_of_isGenerator (isEntropyIso_topPullbackHomeo σ) hgen, hfun]
  refine (relEntropy_le_entropy_of_isLowerMap
    (isLowerMorphism_topPullback _ _).toIsLowerMap α).trans ?_
  rw [topCoverH_def]; exact extLog_monotone (topCoverCard_evalZero_le 0)

/-- Topological entropy of the one-sided shift equals $\log |X|$. -/
theorem topEntropy_oneSidedShift_eq {X : Type*} [TopologicalSpace X] [T1Space X] :
    topEntropy (Dynamics.continuous_oneSidedShift (A := X)) = extLog (ENat.card X) := by
  by_cases hfin : Finite X
  · refine le_antisymm topEntropy_oneSidedShift_le_of_finite ?_
    have _ : Fintype X := Fintype.ofFinite X
    by_cases hnt : Nontrivial X
    · rw [ENat.card_eq_coe_fintype_card]
      exact extLog_le_topEntropy_oneSidedShift_of_embedding Fintype.one_lt_card
        (Fintype.equivFin X).symm.toEmbedding
    · rw [not_nontrivial_iff_subsingleton] at hnt
      rw [extLog_eq_zero_iff.mpr (by
        rw [ENat.card_eq_coe_fintype_card]
        exact WithTop.coe_le_coe.mpr (Fintype.card_le_one_iff_subsingleton.mpr hnt))]
      exact bot_le
  · have _ : Infinite X := not_finite_iff_infinite.mp hfin
    rw [ENat.card_eq_top_of_infinite, extLog_top]
    refine ENNReal.eq_top_of_forall_nnreal_le fun c ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (Real.exp (c : ℝ))
    let m : ℕ := max k 2
    have hcm : (c : ℝ) < Real.log (m : ℝ) := by
      have hexp : Real.exp (c : ℝ) < (m : ℝ) := hk.trans_le (Nat.cast_le.mpr (le_max_left k 2))
      rwa [← Real.log_exp (c : ℝ), Real.log_lt_log_iff (Real.exp_pos _) (by positivity)]
    have hle : (c : ℝ≥0∞) ≤ extLog (m : ℕ∞) := by
      rw [extLog_coe_nat, ENNReal.ofReal_eq_coe_nnreal
        (Real.log_nonneg (by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (le_max_right k 2)))),
        ENNReal.coe_le_coe]
      exact hcm.le
    exact hle.trans (extLog_le_topEntropy_oneSidedShift_of_embedding (le_max_right k 2)
      ((Fin.valEmbedding (n := m)).trans (Infinite.natEmbedding X)))

/-- Topological entropy of the two-sided shift equals $\log |X|$. -/
theorem topEntropy_twoSidedShift_eq {X : Type*} [TopologicalSpace X] [T1Space X] :
    topEntropy (Dynamics.twoSidedShift X).continuous = extLog (ENat.card X) := by
  by_cases hX : IsEmpty X
  · rw [topEntropy_empty, (ENat.card_eq_zero_iff_empty X).mpr hX, extLog_zero]
  obtain ⟨x₀⟩ := not_isEmpty_iff.mp hX
  have hge : topEntropy (Dynamics.continuous_oneSidedShift (A := X)) ≤
      topEntropy (Dynamics.twoSidedShift X).continuous :=
    topEntropy_le_of_semiconj_surjective (π := fun w : ℤ → X ↦ fun n : ℕ ↦ w (n : ℤ))
      (continuous_pi fun n ↦ continuous_apply (n : ℤ))
      (fun y ↦ ⟨fun z ↦ if 0 ≤ z then y z.toNat else x₀, funext fun n ↦ by simp⟩)
      (Dynamics.twoSidedShift X).continuous Dynamics.continuous_oneSidedShift
      fun w ↦ funext fun n ↦ by simp [Dynamics.twoSidedShift_apply, Dynamics.oneSidedShift_apply]
  rw [topEntropy_oneSidedShift_eq] at hge
  by_cases hfin : Finite X
  · exact le_antisymm topEntropy_twoSidedShift_le_of_finite hge
  · have _ : Infinite X := not_finite_iff_infinite.mp hfin
    rw [ENat.card_eq_top_of_infinite, extLog_top] at hge ⊢; exact top_unique hge

/-- Forward topological entropy of the two-sided shift equals $\log |X|$. -/
theorem fwdTopEntropy_twoSidedShift_eq {X : Type*} [TopologicalSpace X] [T1Space X] :
    fwdTopEntropy (Dynamics.twoSidedShift X).isOpenMap (Dynamics.twoSidedShift X).surjective =
      extLog (ENat.card X) :=
  (fwdTopEntropy_eq_topEntropy_of_homeomorph (Dynamics.twoSidedShift X)).trans
    topEntropy_twoSidedShift_eq

/-- For any compact $T_1$ nontrivial alphabet, topological and forward topological entropy of the
one-sided shift disagree. -/
theorem topEntropy_oneSidedShift_ne_fwdTopEntropy {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T1Space X] [Nontrivial X] :
    topEntropy (Dynamics.continuous_oneSidedShift (A := X)) ≠
      fwdTopEntropy (isOpenMap_oneSidedShift (X := X)) surjective_oneSidedShift := by
  rw [topEntropy_oneSidedShift_eq, fwdTopEntropy_oneSidedShift_eq_zero]
  refine (extLog_pos_iff.mpr ?_).ne'
  by_cases hfin : Finite X
  · have _ : Fintype X := Fintype.ofFinite X
    rw [ENat.card_eq_coe_fintype_card]; exact WithTop.coe_le_coe.mpr Fintype.one_lt_card
  · have _ : Infinite X := not_finite_iff_infinite.mp hfin
    rw [ENat.card_eq_top_of_infinite]; exact le_top

/-- Concrete topological counterexample to  and (1) at
$m = 0$ under `extMul` ($0 \cdot \infty = \infty$): the two-sided shift on
$\mathbb{Z} \to [0, 1]$ is a compact Hausdorff homeomorphism of infinite entropy whose $0$-th
iterate has entropy $0$. -/
theorem exists_compact_homeomorph_iterate_zero_extMul_ne :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X) (e : X ≃ₜ X),
      topEntropy e.continuous = ⊤ ∧ fwdTopEntropy e.isOpenMap e.surjective = ⊤ ∧
      topEntropy (e.continuous.iterate 0) = 0 ∧
      fwdTopEntropy (isOpenMap_iterate e.isOpenMap 0) (e.surjective.iterate 0) = 0 ∧
      topEntropy (e.continuous.iterate 0) ≠ extMul 0 (topEntropy e.continuous) ∧
      fwdTopEntropy (isOpenMap_iterate e.isOpenMap 0) (e.surjective.iterate 0) ≠
        extMul 0 (fwdTopEntropy e.isOpenMap e.surjective) := by
  let I := Set.Icc (0 : ℝ) 1; let e : (ℤ → I) ≃ₜ (ℤ → I) := Dynamics.twoSidedShift I
  have _ : Infinite I := Set.infinite_coe_iff.mpr (Set.Icc_infinite zero_lt_one)
  have htop : topEntropy e.continuous = ⊤ := by
    rw [topEntropy_twoSidedShift_eq, ENat.card_eq_top_of_infinite, extLog_top]
  have hftop : fwdTopEntropy e.isOpenMap e.surjective = ⊤ := by
    rw [fwdTopEntropy_twoSidedShift_eq, ENat.card_eq_top_of_infinite, extLog_top]
  have htop0 : topEntropy (e.continuous.iterate 0) = 0 := topEntropy_id_of_compact
  have hftop0 : fwdTopEntropy (isOpenMap_iterate e.isOpenMap 0) (e.surjective.iterate 0) = 0 :=
    fwdTopEntropy_id_of_compact
  exact ⟨ℤ → I, inferInstance, inferInstance, inferInstance, e, htop, hftop, htop0, hftop0,
    by rw [htop0, htop, zero_extMul_top]; exact ENNReal.zero_ne_top,
    by rw [hftop0, hftop, zero_extMul_top]; exact ENNReal.zero_ne_top⟩

end ShiftExamples

/-! ### Circle Winding Maps -/

section CircleWindingExample

/-- The $n$-winding map $z \mapsto z^n$ on the unit circle. -/
noncomputable def circleWinding (n : ℤ) (z : Circle) : Circle := z ^ n
theorem circleWinding_def (n : ℤ) : circleWinding n = fun z : Circle ↦ z ^ n := by rfl
@[simp, grind =] theorem circleWinding_apply (n : ℤ) (z : Circle) :
    circleWinding n z = z ^ n := by rfl
theorem circleWinding_zero (z : Circle) : circleWinding 0 z = 1 := zpow_zero z
@[simp] theorem circleWinding_one : circleWinding 1 = id := funext fun z ↦ zpow_one z
theorem circleWinding_comp (m n : ℤ) :
    circleWinding m ∘ circleWinding n = circleWinding (n * m) :=
  funext fun z ↦ (zpow_mul z n m).symm
theorem circleWinding_iterate (n : ℤ) (k : ℕ) (z : Circle) :
    (circleWinding n)^[k] z = z ^ (n ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, circleWinding_apply, ← zpow_mul, pow_succ]
theorem circleWinding_exp (n : ℤ) (t : ℝ) :
    circleWinding n (Circle.exp t) = Circle.exp ((n : ℝ) * t) := by
  rw [circleWinding_apply, ← Circle.exp_intCast_mul]
theorem continuous_circleWinding (n : ℤ) : Continuous (circleWinding n) := continuous_zpow n
theorem surjective_circleWinding {n : ℤ} (hn : n ≠ 0) : Function.Surjective (circleWinding n) := by
  intro z; obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  exact ⟨Circle.exp (t / (n : ℝ)), by
    rw [circleWinding_exp, mul_div_cancel₀ t (Int.cast_ne_zero.mpr hn)]⟩
theorem isOpenMap_circleWinding {n : ℤ} (hn : n ≠ 0) : IsOpenMap (circleWinding n) := by
  intro U hU
  have himg : circleWinding n '' U = Circle.exp '' (((n : ℝ) * ·) '' (Circle.exp ⁻¹' U)) := by
    ext w; simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨z, hzU, hz⟩ ↦ let ⟨t, ht⟩ := Circle.exp_surjective z
        ⟨(n : ℝ) * t, ⟨t, ht.symm ▸ hzU, rfl⟩, by rw [← hz, ← ht, circleWinding_exp]⟩,
      fun ⟨_, ⟨t, htU, rfl⟩, hw⟩ ↦ ⟨Circle.exp t, htU, (circleWinding_exp n t).trans hw⟩⟩
  rw [himg]
  exact isLocalHomeomorph_circleExp.isOpenMap _
    ((Homeomorph.mulLeft₀ (n : ℝ) (Int.cast_ne_zero.mpr hn)).isOpenMap _
      (hU.preimage Circle.exp.continuous))

private lemma exists_Ico_two_pi (z : Circle) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 2 * Real.pi ∧ Circle.exp θ = z := by
  by_cases h : 0 ≤ Complex.arg (z : ℂ)
  · exact ⟨Complex.arg (z : ℂ), h, by linarith [Complex.arg_le_pi (z : ℂ), Real.pi_pos],
      Circle.exp_arg z⟩
  · push Not at h
    exact ⟨Complex.arg (z : ℂ) + 2 * Real.pi,
      by linarith [Complex.neg_pi_lt_arg (z : ℂ), Real.pi_pos], by linarith,
      by rw [Circle.exp_add_two_pi]; exact Circle.exp_arg z⟩

/-- Forward topological entropy of every nonzero winding map $z \mapsto z^n$ vanishes. -/
theorem fwdTopEntropy_circleWinding_eq_zero {n : ℤ} (hn : n ≠ 0) :
    fwdTopEntropy (isOpenMap_circleWinding hn) (surjective_circleWinding hn) = 0 := by
  by_cases h1 : n.natAbs = 1
  · have h2 : fwdTopEntropy (isOpenMap_iterate (isOpenMap_circleWinding hn) 2)
        ((surjective_circleWinding hn).iterate 2) = 0 :=
      (fwdTopEntropy_congr _ _ IsOpenMap.id Function.surjective_id (funext fun z ↦ by
        rw [circleWinding_iterate]; rcases Int.natAbs_eq_iff.mp h1 with rfl | rfl <;> simp)).trans
        fwdTopEntropy_id_of_compact
    rw [fwdTopEntropy_iterate_of_pos _ _ (by omega : 1 ≤ 2)] at h2
    exact (mul_eq_zero.mp h2).resolve_left (by simp)
  have h1lt : (1 : ℝ) < (n.natAbs : ℝ) := by exact_mod_cast (by omega : 1 < n.natAbs)
  refine fwdTopEntropy_eq_zero_of_eventually_image_univ _ _ fun U hU ⟨z₀, hz₀U⟩ ↦ ?_
  obtain ⟨a, rfl⟩ := Circle.exp_surjective z₀
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hU.preimage Circle.exp.continuous) a hz₀U
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt h1lt).eventually_gt_atTop (Real.pi / δ))
  refine ⟨m, fun k hk ↦ Set.eq_univ_iff_forall.mpr fun w ↦ ?_⟩
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
  let c : ℝ := ((n ^ k : ℤ) : ℝ); have hc0 : c ≠ 0 := Int.cast_ne_zero.mpr (pow_ne_zero k hn)
  have hwidth : Real.pi < |c| * δ := by
    have habs : |c| = (n.natAbs : ℝ) ^ k := by
      dsimp [c]; rw [Int.cast_pow, abs_pow, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact (div_lt_iff₀ hδ).mp (habs ▸ hm k hk)
  let L : ℝ := c * a - |c| * δ; let R : ℝ := c * a + |c| * δ
  let q : ℤ := ⌊(L - θ) / (2 * Real.pi)⌋ + 1; have h2π : 0 < 2 * Real.pi := by positivity
  let t' : ℝ := θ + (q : ℝ) * (2 * Real.pi)
  have ht'L : L < t' := by
    have hqL : (L - θ) / (2 * Real.pi) < (q : ℝ) := by
      dsimp [q]; push_cast; exact Int.lt_floor_add_one _
    have := (div_lt_iff₀ h2π).mp hqL; dsimp [t']; linarith
  have ht'R : t' < R := by
    have hqR : (q : ℝ) < (R - θ) / (2 * Real.pi) := by
      dsimp [q]; push_cast
      have hfl := Int.floor_le ((L - θ) / (2 * Real.pi))
      have hRL : 1 < (R - L) / (2 * Real.pi) := (one_lt_div h2π).mpr (by dsimp [L, R]; linarith)
      linarith [show (R - θ) / (2 * Real.pi) - (L - θ) / (2 * Real.pi) =
        (R - L) / (2 * Real.pi) by ring]
    have := (lt_div_iff₀ h2π).mp hqR; dsimp [t']; linarith
  refine ⟨Circle.exp (t' / c), hball ?_, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, show t' / c - a = (t' - c * a) / c by field_simp,
      abs_div, div_lt_iff₀ (abs_pos.mpr hc0), abs_lt]
    exact ⟨by dsimp [L] at ht'L; linarith, by dsimp [R] at ht'R; linarith⟩
  · rw [circleWinding_iterate, ← Circle.exp_intCast_mul]
    change Circle.exp (c * (t' / c)) = Circle.exp θ
    rw [mul_div_cancel₀ t' hc0]; dsimp [t']; rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]

private noncomputable def circleBaseCoding (d : ℕ) (w : ℕ → Fin d) : Circle :=
  Circle.exp (2 * Real.pi * ∑' k : ℕ, ((w k : ℕ) : ℝ) / (d : ℝ) ^ (k + 1))

private lemma circleBaseCoding_term_le {d : ℕ} (hd : 2 ≤ d) (a : Fin d) (k : ℕ) :
    ((a : ℕ) : ℝ) / (d : ℝ) ^ (k + 1) ≤ ((d : ℝ)⁻¹) ^ k := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  calc ((a : ℕ) : ℝ) / (d : ℝ) ^ (k + 1) ≤ (d : ℝ) / (d : ℝ) ^ (k + 1) :=
        div_le_div_of_nonneg_right (by exact_mod_cast a.isLt.le) (by positivity)
    _ = ((d : ℝ)⁻¹) ^ k := by
        rw [pow_succ', div_mul_eq_div_div, div_self hd_pos.ne', one_div, inv_pow]

private lemma summable_inv_pow_nat {d : ℕ} (hd : 2 ≤ d) :
    Summable fun k : ℕ ↦ ((d : ℝ)⁻¹) ^ k :=
  summable_geometric_of_lt_one (by positivity)
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < d)))

private lemma summable_circleBaseCoding_term {d : ℕ} (hd : 2 ≤ d) (w : ℕ → Fin d) :
    Summable fun k : ℕ ↦ ((w k : ℕ) : ℝ) / (d : ℝ) ^ (k + 1) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ circleBaseCoding_term_le hd (w k) k)
    (summable_inv_pow_nat hd)

private lemma continuous_circleBaseCoding {d : ℕ} (hd : 2 ≤ d) :
    Continuous (circleBaseCoding d) :=
  Circle.exp.continuous.comp <| continuous_const.mul <|
    continuous_tsum (u := fun k ↦ ((d : ℝ)⁻¹) ^ k)
      (fun k ↦ ((continuous_of_discreteTopology (f := fun a : Fin d ↦ ((a : ℕ) : ℝ))).comp
        (continuous_apply k)).div_const _)
      (summable_inv_pow_nat hd)
      (fun k w ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
                    exact circleBaseCoding_term_le hd (w k) k)

private lemma semiconj_circleBaseCoding {d : ℕ} (hd : 2 ≤ d) :
    Function.Semiconj (circleBaseCoding d) (Dynamics.oneSidedShift (A := Fin d))
      (circleWinding (d : ℤ)) := fun w ↦ by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hsplit : ∑' k : ℕ, ((w k : ℕ) : ℝ) / (d : ℝ) ^ (k + 1) =
      ((w 0 : ℕ) : ℝ) / (d : ℝ) +
        (d : ℝ)⁻¹ * ∑' k : ℕ,
          ((Dynamics.oneSidedShift (A := Fin d) w k : ℕ) : ℝ) / (d : ℝ) ^ (k + 1) := by
    rw [(summable_circleBaseCoding_term hd w).tsum_eq_zero_add, pow_one, ← tsum_mul_left]
    exact congrArg (((w 0 : ℕ) : ℝ) / (d : ℝ) + ·) <| tsum_congr fun k ↦ by
      rw [Dynamics.oneSidedShift_apply, pow_succ, inv_mul_eq_div, div_div]
  dsimp only [circleBaseCoding]; rw [circleWinding_exp, Int.cast_natCast]
  rw [show (d : ℝ) * (2 * Real.pi * ∑' k : ℕ, ((w k : ℕ) : ℝ) / (d : ℝ) ^ (k + 1)) =
      2 * Real.pi * (((w 0 : ℕ) : ℤ) : ℝ) +
        2 * Real.pi * ∑' k : ℕ,
          ((Dynamics.oneSidedShift (A := Fin d) w k : ℕ) : ℝ) / (d : ℝ) ^ (k + 1) by
      rw [hsplit]; push_cast; field_simp,
    Circle.exp_add, Circle.exp_two_pi_mul_int, one_mul]

private lemma surjective_circleBaseCoding {d : ℕ} (hd : 2 ≤ d) :
    Function.Surjective (circleBaseCoding d) := fun z ↦ by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨θ, hθ0, hθ2π, hexpθ⟩ := exists_Ico_two_pi z
  let x : ℝ := θ / (2 * Real.pi)
  have hx0 : 0 ≤ x := div_nonneg hθ0 h2π.le
  have hx1 : x < 1 := (div_lt_one h2π).mpr hθ2π
  let a : ℕ → ℕ := fun k ↦ ⌊(d : ℝ) ^ k * x⌋₊
  have ha0 : a 0 = 0 := by dsimp [a]; rw [pow_zero, one_mul]; exact Nat.floor_eq_zero.mpr hx1
  have ha_le : ∀ k : ℕ, d * a k ≤ a (k + 1) := fun k ↦ Nat.le_floor <| by
    rw [Nat.cast_mul, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hd_pos.le
  have ha_lt : ∀ k : ℕ, a (k + 1) < d * a k + d := fun k ↦ (Nat.floor_lt (by positivity)).mpr <| by
    have hmul : (d : ℝ) ^ (k + 1) * x < (d : ℝ) * ((a k : ℝ) + 1) := by
      rw [pow_succ', mul_assoc]; exact mul_lt_mul_of_pos_left (Nat.lt_floor_add_one _) hd_pos
    push_cast; linarith
  let w : ℕ → Fin d := fun k ↦ ⟨a (k + 1) - d * a k, by have := ha_lt k; omega⟩
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, ((w k : ℕ) : ℝ) / (d : ℝ) ^ (k + 1) =
      (a N : ℝ) / (d : ℝ) ^ N := fun N ↦ by
    have htel := Finset.sum_range_sub (fun k ↦ (a k : ℝ) / (d : ℝ) ^ k) N
    rw [ha0, Nat.cast_zero, zero_div, sub_zero] at htel
    rw [← htel]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ((a (k + 1) - d * a k : ℕ) : ℝ) / (d : ℝ) ^ (k + 1) = _
    rw [Nat.cast_sub (ha_le k), Nat.cast_mul, sub_div, pow_succ', mul_div_mul_left _ _ hd_pos.ne']
  have htend_lo : Filter.Tendsto (fun N : ℕ ↦ x - ((d : ℝ)⁻¹) ^ N) Filter.atTop (𝓝 x) := by
    simpa [sub_zero] using (tendsto_const_nhds (x := x)).sub (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < d))))
  have htend_a : Filter.Tendsto (fun N : ℕ ↦ (a N : ℝ) / (d : ℝ) ^ N) Filter.atTop (𝓝 x) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le htend_lo tendsto_const_nhds
      (fun N ↦ by
        have hdN : (0 : ℝ) < (d : ℝ) ^ N := by positivity
        have hdiv : ((d : ℝ) ^ N * x - 1) / (d : ℝ) ^ N ≤ (a N : ℝ) / (d : ℝ) ^ N :=
          div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one ((d : ℝ) ^ N * x)]) hdN.le
        rwa [sub_div, mul_div_cancel_left₀ _ hdN.ne', one_div, ← inv_pow] at hdiv)
      (fun N ↦ (div_le_iff₀ (by positivity)).mpr
        (by rw [mul_comm]; exact Nat.floor_le (by positivity)))
  exact ⟨w, by
    dsimp only [circleBaseCoding]
    rw [tendsto_nhds_unique (summable_circleBaseCoding_term hd w).hasSum.tendsto_sum_nat
      (by simpa only [hpart] using htend_a),
      show 2 * Real.pi * x = θ from mul_div_cancel₀ θ h2π.ne', hexpθ]⟩

private lemma exists_iterate_angle_sep {d k : ℕ} (hd : 2 ≤ d) {Δ : ℕ}
    (hΔ1 : 1 ≤ Δ) (hΔ2 : Δ < d ^ k) :
    ∃ r < k, ∀ m : ℤ,
      Real.pi / (d : ℝ) ≤
        |2 * Real.pi * ((d ^ r * Δ : ℕ) : ℝ) / (d : ℝ) ^ k - (m : ℝ) * (2 * Real.pi)| := by
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by subst hk0; rw [pow_zero] at hΔ2; omega
  let N : ℕ := d ^ k; have hNpos : 0 < N := pow_pos (by omega) k
  let q : ℕ → ℕ := fun r ↦ (d ^ r * Δ) % N; let dm : ℕ → ℕ := fun x ↦ min x (N - x)
  have hdm_ex : ∃ r < k, N ≤ 2 * d * dm (q r) := by
    by_contra hno; push Not at hno
    have hpow : ∀ r < k, dm (q r) = d ^ r * dm Δ := fun r ↦ by
      induction r with
      | zero => intro _; dsimp [q]; rw [one_mul, Nat.mod_eq_of_lt hΔ2, one_mul]
      | succ r ih =>
        intro hr; have ihr := ih (by omega); have hlt := hno r (by omega)
        have hqr_lt : q r < N := Nat.mod_lt _ hNpos
        rw [show q (r + 1) = (d * q r) % N by dsimp [q]; rw [pow_succ', mul_assoc, Nat.mul_mod_mod]]
        by_cases hle : q r ≤ N - q r
        · rw [show dm (q r) = q r from min_eq_left hle] at hlt ihr
          have h2dq : 2 * (d * q r) < N := by linarith
          rw [Nat.mod_eq_of_lt (by omega : d * q r < N),
            show dm (d * q r) = d * q r from min_eq_left (by omega), ihr, pow_succ', mul_assoc]
        · let s : ℕ := N - q r
          rw [show dm (q r) = s from min_eq_right (by omega)] at hlt ihr
          have hs1 : 1 ≤ s := by omega
          have hds1 : 1 ≤ d * s := by nlinarith
          have hds_lt : d * s < N := by nlinarith
          have h2ds : 2 * (d * s) < N := by linarith
          have hdecomp : d * q r = (d - 1) * N + (N - d * s) := by
            have h1 : d * q r + d * s = d * N := by rw [← mul_add, show q r + s = N by omega]
            have h2 : (d - 1) * N + (N - d * s) + d * s = d * N := by
              rw [add_assoc, Nat.sub_add_cancel hds_lt.le, ← Nat.succ_mul, Nat.succ_eq_add_one,
                Nat.sub_add_cancel (by omega : 1 ≤ d)]
            omega
          rw [hdecomp, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : N - d * s < N),
            show dm (N - d * s) = d * s by
              dsimp [dm]; rw [show N - (N - d * s) = d * s by omega]; exact min_eq_right (by omega),
            ihr, pow_succ', mul_assoc]
    have hge : d ^ (k - 1) ≤ dm (q (k - 1)) := by
      rw [hpow (k - 1) (by omega)]; exact Nat.le_mul_of_pos_right _ (by dsimp [dm]; omega)
    have hbad : N ≤ 2 * d * dm (q (k - 1)) := by
      have : d * d ^ (k - 1) = N := by dsimp [N]; rw [← pow_succ', Nat.sub_add_cancel hk1]
      nlinarith
    exact absurd (hno (k - 1) (by omega)) (not_lt.mpr hbad)
  obtain ⟨r, hrk, hdm_ge⟩ := hdm_ex
  refine ⟨r, hrk, fun m ↦ ?_⟩
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  let t : ℕ := (d ^ r * Δ) / N; let s : ℤ := (t : ℤ) - m
  have hfrac : ((d ^ r * Δ : ℕ) : ℝ) / (N : ℝ) - (m : ℝ) = (q r : ℝ) / (N : ℝ) + (s : ℝ) := by
    have hcast : ((d ^ r * Δ : ℕ) : ℝ) = (N : ℝ) * (t : ℝ) + (q r : ℝ) := by
      exact_mod_cast (Nat.div_add_mod (d ^ r * Δ) N).symm
    have hs : (s : ℝ) = (t : ℝ) - (m : ℝ) := by dsimp [s]; push_cast; rfl
    rw [hcast, hs]; field_simp; ring
  have hdm_le_abs : (dm (q r) : ℝ) / (N : ℝ) ≤ |(q r : ℝ) / (N : ℝ) + (s : ℝ)| := by
    have hq_div_lt : (q r : ℝ) / (N : ℝ) < 1 :=
      (div_lt_one hN_posR).mpr (Nat.cast_lt.mpr (Nat.mod_lt _ hNpos))
    have hdm_div_le : (dm (q r) : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_posR).mpr <| by
      exact_mod_cast (min_le_left (q r) (N - q r)).trans (Nat.mod_lt _ hNpos).le
    by_cases hs0 : s = 0
    · rw [hs0, Int.cast_zero, add_zero, abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) hN_posR.le
    by_cases hsm1 : s = -1
    · rw [hsm1, Int.cast_neg, Int.cast_one, abs_of_nonpos (by linarith),
        show -((q r : ℝ) / (N : ℝ) + -1) = ((N - q r : ℕ) : ℝ) / (N : ℝ) by
          rw [Nat.cast_sub (Nat.mod_lt _ hNpos).le, sub_div, div_self hN_posR.ne']; ring]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) hN_posR.le
    · rcases (by omega : 1 ≤ s ∨ s ≤ -2) with hs1 | hs2
      · have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
        have : (0 : ℝ) ≤ (q r : ℝ) / (N : ℝ) := by positivity
        exact hdm_div_le.trans ((by linarith : (1 : ℝ) ≤ _).trans (le_abs_self _))
      · have : (s : ℝ) ≤ -2 := by exact_mod_cast hs2
        exact hdm_div_le.trans (by rw [abs_of_nonpos (by linarith)]; linarith)
  have hdm_bound : (1 : ℝ) / (2 * (d : ℝ)) ≤ (dm (q r) : ℝ) / (N : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hN_posR, one_mul, mul_comm]; exact_mod_cast hdm_ge
  rw [show 2 * Real.pi * ((d ^ r * Δ : ℕ) : ℝ) / (d : ℝ) ^ k - (m : ℝ) * (2 * Real.pi) =
      2 * Real.pi * (((d ^ r * Δ : ℕ) : ℝ) / (N : ℝ) - (m : ℝ)) by dsimp [N]; push_cast; ring,
    abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), hfrac]
  calc Real.pi / (d : ℝ) = 2 * Real.pi * (1 / (2 * (d : ℝ))) := by field_simp
    _ ≤ 2 * Real.pi * |(q r : ℝ) / (N : ℝ) + (s : ℝ)| :=
        mul_le_mul_of_nonneg_left (hdm_bound.trans hdm_le_abs) (by positivity)

private lemma extLog_le_topEntropy_circleWinding_nat {d : ℕ} (hd : 2 ≤ d) :
    extLog (d : ℕ∞) ≤ topEntropy (continuous_circleWinding (d : ℤ)) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  let step : ℝ := Real.pi / (4 * (d : ℝ)); let rad : ℝ := Real.pi / (3 * (d : ℝ))
  have hstep_pos : 0 < step := by dsimp [step]; positivity
  let arc : Fin (8 * d) → Set Circle := fun i ↦
    Circle.exp '' Set.Ioo ((i : ℝ) * step - rad) ((i : ℝ) * step + rad)
  let α : OpenCoverSpace Circle :=
    ⟨Set.range arc, Dynamics.isOpenCover_iff.mpr
      ⟨fun _ ⟨i, hi⟩ ↦ hi ▸ isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo, fun z _ ↦ by
        obtain ⟨θ, hθ0, hθ2π, hexpθ⟩ := exists_Ico_two_pi z
        let idx : ℕ := ⌊θ / step⌋₊
        have hidx_lt : idx < 8 * d := (Nat.floor_lt (div_nonneg hθ0 hstep_pos.le)).mpr <| by
          rw [div_lt_iff₀ hstep_pos]; dsimp [step]; push_cast
          have : (8 * (d : ℝ)) * (Real.pi / (4 * (d : ℝ))) = 2 * Real.pi := by field_simp; ring
          linarith
        have hmem : θ ∈ Set.Ioo ((idx : ℝ) * step - rad) ((idx : ℝ) * step + rad) := by
          have h1 : (idx : ℝ) * step ≤ θ :=
            (le_div_iff₀ hstep_pos).mp (Nat.floor_le (div_nonneg hθ0 hstep_pos.le))
          have h2 : θ < ((idx : ℝ) + 1) * step :=
            (div_lt_iff₀ hstep_pos).mp (Nat.lt_floor_add_one _)
          have hsr : step < rad :=
            div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
          exact ⟨by linarith, by linarith⟩
        exact Set.mem_sUnion.mpr ⟨arc ⟨idx, hidx_lt⟩, ⟨⟨idx, hidx_lt⟩, rfl⟩, ⟨θ, hmem, hexpθ⟩⟩⟩⟩
  have harc_sep : ∀ (i : Fin (8 * d)) {θ₁ θ₂ : ℝ},
      Circle.exp θ₁ ∈ arc i → Circle.exp θ₂ ∈ arc i →
      ∃ m : ℤ, |θ₂ - θ₁ - (m : ℝ) * (2 * Real.pi)| < Real.pi / (d : ℝ) := by
    rintro i θ₁ θ₂ ⟨t₁, ht₁, he₁⟩ ⟨t₂, ht₂, he₂⟩
    obtain ⟨m₁, hm₁⟩ := Circle.exp_eq_exp.mp he₁.symm
    obtain ⟨m₂, hm₂⟩ := Circle.exp_eq_exp.mp he₂.symm
    refine ⟨m₂ - m₁, ?_⟩
    rw [show θ₂ - θ₁ - ((m₂ - m₁ : ℤ) : ℝ) * (2 * Real.pi) = t₂ - t₁ by
      rw [hm₁, hm₂]; push_cast; ring, abs_lt]
    have hrad : 2 * rad < Real.pi / (d : ℝ) := by
      dsimp [rad]; rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) hd_pos]
      nlinarith [Real.pi_pos]
    exact ⟨by linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2], by linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]⟩
  refine extLog_le_topEntropy_of_card_ge _ α fun k hk ↦ ?_
  let pts : Fin (d ^ k) → Circle := fun j ↦ Circle.exp (2 * Real.pi * (j : ℝ) / (d : ℝ) ^ k)
  have hle := card_le_subcoverMincard_of_sep (C := Dynamics.dynSetCover _ α.sets k) pts
    fun j₁ j₂ hne E hE h1 h2 ↦ by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      obtain ⟨A, hA, rfl⟩ := Dynamics.mem_dynSetCover_succ_iff.mp hE
      have hcontra : ∀ (a b : Fin (d ^ (k' + 1))), a.1 < b.1 →
          pts a ∈ ⋂ r : Fin (k' + 1), (circleWinding (d : ℤ))^[(r : ℕ)] ⁻¹' A r →
          pts b ∈ ⋂ r : Fin (k' + 1), (circleWinding (d : ℤ))^[(r : ℕ)] ⁻¹' A r → False := by
        intro a b hab ha hb
        obtain ⟨r, hrk, hsep⟩ :=
          exists_iterate_angle_sep (k := k' + 1) hd (Δ := b.1 - a.1) (by omega) (by omega)
        obtain ⟨i, hi⟩ := hA ⟨r, hrk⟩
        have hiter : ∀ j : Fin (d ^ (k' + 1)), (circleWinding (d : ℤ))^[r] (pts j) =
            Circle.exp (2 * Real.pi * ((d ^ r * j.1 : ℕ) : ℝ) / (d : ℝ) ^ (k' + 1)) := fun j ↦ by
          dsimp [pts]; rw [circleWinding_iterate, ← Circle.exp_intCast_mul]
          congr 1; push_cast; ring
        have hra := Set.mem_iInter.mp ha ⟨r, hrk⟩; rw [Set.mem_preimage, ← hi, hiter a] at hra
        have hrb := Set.mem_iInter.mp hb ⟨r, hrk⟩; rw [Set.mem_preimage, ← hi, hiter b] at hrb
        obtain ⟨m, hm⟩ := harc_sep i hra hrb
        rw [show 2 * Real.pi * ((d ^ r * b.1 : ℕ) : ℝ) / (d : ℝ) ^ (k' + 1) -
            2 * Real.pi * ((d ^ r * a.1 : ℕ) : ℝ) / (d : ℝ) ^ (k' + 1) =
            2 * Real.pi * ((d ^ r * (b.1 - a.1) : ℕ) : ℝ) / (d : ℝ) ^ (k' + 1) by
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hab.le]; ring] at hm
        exact not_lt.mpr (hsep m) hm
      rcases Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact hcontra j₁ j₂ hlt h1 h2
      · exact hcontra j₂ j₁ hlt h2 h1
  simpa using hle

private lemma topEntropy_circleWinding_nat {d : ℕ} (hd : 2 ≤ d) :
    topEntropy (continuous_circleWinding (d : ℤ)) = extLog (d : ℕ∞) := by
  refine le_antisymm ?_ (extLog_le_topEntropy_circleWinding_nat hd)
  calc topEntropy (continuous_circleWinding (d : ℤ))
      ≤ topEntropy (Dynamics.continuous_oneSidedShift (A := Fin d)) :=
        topEntropy_le_of_semiconj_surjective (continuous_circleBaseCoding hd)
          (surjective_circleBaseCoding hd) Dynamics.continuous_oneSidedShift
          (continuous_circleWinding (d : ℤ)) (semiconj_circleBaseCoding hd)
    _ = extLog (d : ℕ∞) := by
        rw [topEntropy_oneSidedShift_eq, ENat.card_eq_coe_fintype_card, Fintype.card_fin]

/-- Topological entropy of the $n$-winding map $z \mapsto z^n$ on the circle equals $\log |n|$. -/
theorem topEntropy_circleWinding_eq (n : ℤ) :
    topEntropy (continuous_circleWinding n) = extLog (n.natAbs : ℕ∞) := by
  by_cases h0 : n = 0
  · subst h0; simp only [Int.natAbs_zero, Nat.cast_zero, extLog_zero]
    rw [topEntropy_def]; refine le_antisymm (iSup_le fun α ↦ ?_) bot_le
    obtain ⟨U, hUα, h1U⟩ := α.mem_sets_exists (1 : Circle)
    rw [topRelEntropy_def, ← relEntropy_def,
      relEntropy_eq_zero_of_eventually_one_le _ α (m := 1) fun k hk _ hE ↦ by
        rw [openCoverSpace_one_sets, Set.mem_singleton_iff] at hE; subst hE
        refine ⟨Set.univ, ?_, subset_rfl⟩
        rw [topPullback_iterate, topPullback_sets, Dynamics.mem_coverPreimage_iff]
        exact ⟨U, hUα, Set.eq_univ_iff_forall.mpr fun z ↦ by
          rw [Set.mem_preimage, circleWinding_iterate, zero_pow (by omega : k ≠ 0), zpow_zero]
          exact h1U⟩]
  by_cases h1 : n.natAbs = 1
  · rw [h1, Nat.cast_one, extLog_one]
    have h2 : topEntropy ((continuous_circleWinding n).iterate 2) = 0 :=
      (topEntropy_congr _ continuous_id (funext fun z ↦ by
        rw [circleWinding_iterate]; rcases Int.natAbs_eq_iff.mp h1 with rfl | rfl <;> simp)).trans
        topEntropy_id_of_compact
    rw [topEntropy_iterate_of_pos (continuous_circleWinding n) (by omega : 1 ≤ 2)] at h2
    exact (mul_eq_zero.mp h2).resolve_left (by simp)
  have hge2 : 2 ≤ n.natAbs := by omega
  by_cases hpos : 0 ≤ n
  · rw [← Int.natAbs_of_nonneg hpos]; exact topEntropy_circleWinding_nat hge2
  · have h2eq : topEntropy ((continuous_circleWinding n).iterate 2) =
        topEntropy (continuous_circleWinding ((n.natAbs ^ 2 : ℕ) : ℤ)) :=
      topEntropy_congr _ _ (funext fun z ↦ by
        rw [circleWinding_iterate, circleWinding_apply]; congr 1; push_cast; exact (sq_abs n).symm)
    rw [topEntropy_iterate_of_pos (continuous_circleWinding n) (by omega : 1 ≤ 2),
      topEntropy_circleWinding_nat (by nlinarith : 2 ≤ n.natAbs ^ 2), Nat.cast_pow,
      extLog_pow] at h2eq
    exact (ENNReal.mul_right_inj (by simp : (2 : ℝ≥0∞) ≠ 0) (by simp)).mp h2eq

end CircleWindingExample

/-! ### Distinguishing Systems by Forward Topological Entropy -/

section DistinguishingExample

/-- Forward topological entropy of $\sigma_{\mathbb{N}, X} \sqcup \sigma_{\mathbb{Z}, Y}$ equals
$\log |Y|$ when $X$ is compact and $Y$ is $T_1$. -/
theorem fwdTopEntropy_sumMap_shift_eq {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T1Space Y] :
    fwdTopEntropy ((isOpenMap_oneSidedShift (X := X)).sumMap (Dynamics.twoSidedShift Y).isOpenMap)
      (surjective_oneSidedShift.sumMap (Dynamics.twoSidedShift Y).surjective) =
      extLog (ENat.card Y) := by
  rw [fwdTopEntropy_sumMap_eq (isOpenMap_oneSidedShift (X := X)) surjective_oneSidedShift
      (Dynamics.twoSidedShift Y).isOpenMap (Dynamics.twoSidedShift Y).surjective,
    fwdTopEntropy_oneSidedShift_eq_zero, fwdTopEntropy_twoSidedShift_eq]
  exact max_eq_right zero_le

/-- Topological entropy of $\sigma_{\mathbb{N}, X} \sqcup \sigma_{\mathbb{Z}, Y}$ is $\infty$
when $X$ is an infinite $T_1$ space. -/
theorem topEntropy_sumMap_shift_eq_top {X Y : Type*} [TopologicalSpace X] [T1Space X] [Infinite X]
    [TopologicalSpace Y] :
    topEntropy ((Dynamics.continuous_oneSidedShift (A := X)).sumMap
      (Dynamics.twoSidedShift Y).continuous) = ⊤ := by
  rw [topEntropy_sumMap_eq (Dynamics.continuous_oneSidedShift (A := X))
      (Dynamics.twoSidedShift Y).continuous,
    topEntropy_oneSidedShift_eq, ENat.card_eq_top_of_infinite, extLog_top, max_eq_left le_top]

private lemma extLog_ne_of_ne_of_one_le {a b : ℕ∞} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) :
    extLog a ≠ extLog b := by
  intro heq
  rcases eq_or_ne a ⊤ with rfl | ha_top
  · rw [extLog_top] at heq; exact hab (extLog_eq_top_iff.mp heq.symm).symm
  rcases eq_or_ne b ⊤ with rfl | hb_top
  · rw [extLog_top] at heq; exact hab (extLog_eq_top_iff.mp heq)
  lift a to ℕ using ha_top; lift b to ℕ using hb_top
  have ha1 : 1 ≤ a := WithTop.coe_le_coe.mp ha; have hb1 : 1 ≤ b := WithTop.coe_le_coe.mp hb
  rw [extLog_coe_nat, extLog_coe_nat,
    ENNReal.ofReal_eq_ofReal_iff (Real.log_nonneg (by exact_mod_cast ha1))
      (Real.log_nonneg (by exact_mod_cast hb1))] at heq
  exact hab (congrArg Nat.cast (Nat.cast_injective <|
    Real.log_injOn_pos (show (0 : ℝ) < a by positivity) (show (0 : ℝ) < b by positivity) heq))

/-- Two continuous open surjective systems with equal topological entropy ($\infty$) and distinct
forward topological entropies. -/
theorem fhtop_distinguish {X Y Z : Type*} [TopologicalSpace X] [CompactSpace X] [T1Space X]
    [Infinite X] [TopologicalSpace Y] [T1Space Y] [Nontrivial Y] [TopologicalSpace Z] [T1Space Z]
    [Nontrivial Z] (hYZ : ENat.card Y ≠ ENat.card Z) :
    let hTo := (isOpenMap_oneSidedShift (X := X)).sumMap (Dynamics.twoSidedShift Y).isOpenMap
    let hTs := surjective_oneSidedShift.sumMap (Dynamics.twoSidedShift Y).surjective
    let hSo := (isOpenMap_oneSidedShift (X := X)).sumMap (Dynamics.twoSidedShift Z).isOpenMap
    let hSs := surjective_oneSidedShift.sumMap (Dynamics.twoSidedShift Z).surjective
    let hTc := (Dynamics.continuous_oneSidedShift (A := X)).sumMap
      (Dynamics.twoSidedShift Y).continuous
    let hSc := (Dynamics.continuous_oneSidedShift (A := X)).sumMap
      (Dynamics.twoSidedShift Z).continuous
    fwdTopEntropy hTo hTs = extLog (ENat.card Y) ∧
    fwdTopEntropy hSo hSs = extLog (ENat.card Z) ∧
    fwdTopEntropy hTo hTs ≠ fwdTopEntropy hSo hSs ∧
    topEntropy hTc = ⊤ ∧ topEntropy hSc = ⊤ ∧ topEntropy hTc = topEntropy hSc := by
  have hfT := fwdTopEntropy_sumMap_shift_eq (X := X) (Y := Y)
  have hfS := fwdTopEntropy_sumMap_shift_eq (X := X) (Y := Z)
  have htT := topEntropy_sumMap_shift_eq_top (X := X) (Y := Y)
  have htS := topEntropy_sumMap_shift_eq_top (X := X) (Y := Z)
  exact ⟨hfT, hfS, by
      rw [hfT, hfS]
      exact extLog_ne_of_ne_of_one_le (Order.one_le_iff_pos.mpr ENat.card_pos)
        (Order.one_le_iff_pos.mpr ENat.card_pos) hYZ,
    htT, htS, htT.trans htS.symm⟩

/-- Concrete compact Hausdorff witness for  using $X = [0, 1]$,
$Y = \mathrm{Fin}\,2$, and $Z = \mathrm{Fin}\,3$. -/
theorem exists_fhtop_distinguish_concrete :
    ∃ (A B : Type) (_ : TopologicalSpace A) (_ : CompactSpace A) (_ : T2Space A)
      (_ : TopologicalSpace B) (_ : CompactSpace B) (_ : T2Space B)
      (T : A → A) (hTc : Continuous T) (hTo : IsOpenMap T) (hTs : Function.Surjective T)
      (S : B → B) (hSc : Continuous S) (hSo : IsOpenMap S) (hSs : Function.Surjective S),
      fwdTopEntropy hTo hTs = extLog 2 ∧ fwdTopEntropy hSo hSs = extLog 3 ∧
      fwdTopEntropy hTo hTs ≠ fwdTopEntropy hSo hSs ∧
      topEntropy hTc = ⊤ ∧ topEntropy hSc = ⊤ ∧ topEntropy hTc = topEntropy hSc := by
  let I := Set.Icc (0 : ℝ) 1
  have _ : Infinite I := Set.infinite_coe_iff.mpr (Set.Icc_infinite zero_lt_one)
  have hYZ : ENat.card (Fin 2) ≠ ENat.card (Fin 3) := by
    rw [ENat.card_eq_coe_fintype_card, ENat.card_eq_coe_fintype_card, Fintype.card_fin,
      Fintype.card_fin]; decide
  obtain ⟨hfT, hfS, hne, htT, htS, hteq⟩ := fhtop_distinguish (X := I) (Y := Fin 2) (Z := Fin 3) hYZ
  rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hfT hfS
  exact ⟨(ℕ → I) ⊕ (ℤ → Fin 2), (ℕ → I) ⊕ (ℤ → Fin 3),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    _, Dynamics.continuous_oneSidedShift.sumMap (Dynamics.twoSidedShift (Fin 2)).continuous,
    isOpenMap_oneSidedShift.sumMap (Dynamics.twoSidedShift (Fin 2)).isOpenMap,
    surjective_oneSidedShift.sumMap (Dynamics.twoSidedShift (Fin 2)).surjective,
    _, Dynamics.continuous_oneSidedShift.sumMap (Dynamics.twoSidedShift (Fin 3)).continuous,
    isOpenMap_oneSidedShift.sumMap (Dynamics.twoSidedShift (Fin 3)).isOpenMap,
    surjective_oneSidedShift.sumMap (Dynamics.twoSidedShift (Fin 3)).surjective,
    hfT, hfS, hne, htT, htS, hteq⟩

end DistinguishingExample

end Papers.arxiv_2203_10394
