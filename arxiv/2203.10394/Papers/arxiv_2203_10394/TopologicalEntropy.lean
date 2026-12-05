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

public import PaperLib.Dynamics.TopologicalEntropy.OpenCover
public import PaperLib.Topology.Category.InverseLimitCover
public import Papers.arxiv_2203_10394.Constructions
public import Papers.arxiv_2203_10394.AbstractExpansiveness

import PaperLib.Dynamics.Topological.Expansivity
import Mathlib.Order.Filter.ENNReal
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Topological Entropy via Abstract Cover Spaces

Formalization of Mauricio Achigar's *Abstract entropy and expansiveness* (`arXiv:2203.10394`),
Section 4.1: open cover spaces, topological entropy and its bridge to
`Dynamics.akmEntropy` and `Dynamics.coverEntropy`, abstract entropy space characterization and
logarithmic laws, binary and arbitrary product inequalities, quotient monotonicity, extension
closed subspaces and finite unions, directed inverse limits of compact Hausdorff systems, and
sharpness counterexamples. All results are proved under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2203_10394`:

- Open cover spaces and pullbacks: `OpenCoverSpace`, `topPullback`, `topPullbackHomeo`,
  `topCoverCard`, `topCoverH`, `topRelEntropy`, `topEntropy`, `isUnitalEntropyFn_topCoverH`,
  `isLowerMorphism_topPullback`, `isEntropyHom_topPullback_of_surjective`,
  `isEntropyIso_topPullbackHomeo`, `isFiniteEntropy_topCoverH_iff`.
- Bridge to canonical open-cover entropy: `dynCover_topPullback_sets_eq`,
  `topCoverCard_dynCover_eq_subcoverMincard`, `topCoverH_dynCover_eq_subcoverMincard`,
  `coe_topRelEntropy_eq_akmCoverEntropy`, `topEntropy_eq_akmEntropy`, `topEntropy_eq_coverEntropy`.
- Subadditivity and logarithmic laws: `topCoverH_dynCover_subadditive`, `tendsto_topRelEntropy`,
  `topRelEntropy_eq_iInf`, `topEntropy_iterate_of_pos`, `topEntropy_iterate_of_compact`,
  `topEntropy_homeomorph_symm`, `topEntropy_homeomorph_zpow_of_ne_zero`,
  `topEntropy_homeomorph_zpow`, `topEntropy_empty`, `topEntropy_id_of_compact`,
  `topEntropy_eq_top_of_not_compact`.
- Products: `openCoverProd`, `isCofinalMap_openCoverProd`, `topEntropy_prodMap_le`,
  `piMap`, `openCoverPi`, `isCofinalMap_openCoverPi`, `topEntropy_piMap_le`.
- Quotients, extension closed subspaces, and finite unions: `topEntropy_le_of_semiconj_surjective`,
  `topEntropy_eq_of_semiconj_homeomorph`, `openCoverTrace`, `IsExtensionClosed`,
  `IsClosed.isExtensionClosed`, `isExtensionClosed_iff_isClosed`, `topEntropy_union_eq`,
  `topEntropy_union_eq_of_isClosed`.
- Directed inverse limits and sharpness counterexamples: `invLimMap`, `continuous_invLimMap`,
  `topEntropy_invLim_eq`, `tendsto_topEntropy_invLim`, `exists_compact_non_t2_invLim_topEntropy_ne`,
  `topEntropy_id_nat_discrete_eq_top`.

## Source correspondence

Corresponds to `main.tex`:
, , ,
 and Remark on arbitrary products, ,
extension closed subspaces, , and .

## Formalization Notes

1. : the inverse-limit entropy theorem omits the Hausdorff ($T_2$)
   assumption on the stage spaces $X_i$ (and nonemptiness of the directed index set $I$). Without
   $T_2$, crossing Waterhouse's indiscrete compact system with the full two-sided Bernoulli shift
   yields surjective continuous bonding maps between compact spaces with empty inverse limit
   ($h_{\mathrm{top}} = 0$) while every stage has entropy at least $\log 2 > 0$
   (`exists_compact_non_t2_invLim_topEntropy_ne`).
-/

public section

open Filter Function Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2203_10394

/-! ### Open Cover Spaces and Pullbacks -/

section OpenCoverSpaceCarrier

/-- Space of open covers $\mathscr{C}_X$ of a topological space $X$. -/
@[ext] structure OpenCoverSpace (X : Type*) [TopologicalSpace X] where
  /-- Underlying family of open subsets of $X$. -/
  sets : Set (Set X)
  /-- Openness of every member and covering of `Set.univ`. -/
  isOpenCover : Dynamics.IsOpenCover (Set.univ : Set X) sets

section OpenCoverSpaceAPI
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem OpenCoverSpace.isOpen (α : OpenCoverSpace X) {U : Set X} (hU : U ∈ α.sets) : IsOpen U :=
  α.isOpenCover.isOpen hU
theorem OpenCoverSpace.isSetCover (α : OpenCoverSpace X) : Dynamics.IsSetCover Set.univ α.sets :=
  α.isOpenCover.isSetCover
@[simp] theorem OpenCoverSpace.sUnion_eq_univ (α : OpenCoverSpace X) : ⋃₀ α.sets = Set.univ :=
  Set.univ_subset_iff.mp (Dynamics.isSetCover_iff.mp α.isOpenCover.isSetCover)
theorem OpenCoverSpace.mem_sets_exists (α : OpenCoverSpace X) (x : X) : ∃ U ∈ α.sets, x ∈ U :=
  Set.mem_sUnion.mp (by rw [α.sUnion_eq_univ]; trivial)
theorem OpenCoverSpace.sets_nonempty [Nonempty X] (α : OpenCoverSpace X) : α.sets.Nonempty :=
  let ⟨x⟩ := ‹Nonempty X›; let ⟨U, hU, _⟩ := α.mem_sets_exists x; ⟨U, hU⟩

instance : LE (OpenCoverSpace X) where le α β := Dynamics.IsCoverRefinement α.sets β.sets
theorem openCoverSpace_le_iff_isCoverRefinement {α β : OpenCoverSpace X} :
    α ≤ β ↔ Dynamics.IsCoverRefinement α.sets β.sets := by rfl
@[simp, grind =] theorem openCoverSpace_le_iff {α β : OpenCoverSpace X} :
    α ≤ β ↔ ∀ A ∈ α.sets, ∃ B ∈ β.sets, A ⊆ B := by rfl
instance : Preorder (OpenCoverSpace X) where
  le := (· ≤ ·)
  le_refl α := Dynamics.IsCoverRefinement.refl α.sets
  le_trans _ _ _ h₁ h₂ := Dynamics.IsCoverRefinement.trans h₁ h₂
theorem openCoverSpace_coverEquiv_iff {α β : OpenCoverSpace X} :
    α ≈ᶜ β ↔ Dynamics.IsCoverRefinement α.sets β.sets ∧ Dynamics.IsCoverRefinement β.sets α.sets :=
  by rfl

instance : CoverMeet (OpenCoverSpace X) where
  coverMeet α β :=
    ⟨Dynamics.coverJoin α.sets β.sets, Dynamics.isOpenCover_iff.mpr
      ⟨fun _ ⟨_, hA, _, hB, hE⟩ ↦ hE ▸ (α.isOpen hA).inter (β.isOpen hB),
       α.isSetCover.coverJoin β.isSetCover⟩⟩
@[simp, grind =] theorem openCoverSpace_meet_sets (α β : OpenCoverSpace X) :
    (α ⊓ᶜ β).sets = Dynamics.coverJoin α.sets β.sets := by rfl
instance : CoverOne (OpenCoverSpace X) where
  coverOne := ⟨{Set.univ}, Dynamics.isOpenCover_singleton_univ Set.univ⟩
@[simp, grind =] theorem openCoverSpace_one_sets : (𝟙ᶜ : OpenCoverSpace X).sets = {Set.univ} := by
  rfl
@[simp] theorem openCoverSpace_one_meet (α : OpenCoverSpace X) : 𝟙ᶜ ⊓ᶜ α = α := by
  ext E; simp only [openCoverSpace_meet_sets, openCoverSpace_one_sets, Dynamics.mem_coverJoin_iff,
    Set.mem_singleton_iff]
  exact ⟨fun ⟨_, h1, B, hB, hE⟩ ↦ by simpa [h1, hE] using hB,
    fun hE ↦ ⟨Set.univ, rfl, E, hE, (Set.univ_inter E).symm⟩⟩
@[simp] theorem openCoverSpace_meet_one (α : OpenCoverSpace X) : α ⊓ᶜ 𝟙ᶜ = α := by
  ext E; simp only [openCoverSpace_meet_sets, openCoverSpace_one_sets, Dynamics.mem_coverJoin_iff,
    Set.mem_singleton_iff]
  exact ⟨fun ⟨A, hA, _, h1, hE⟩ ↦ by simpa [h1, hE] using hA,
    fun hE ↦ ⟨E, hE, Set.univ, rfl, (Set.inter_univ E).symm⟩⟩

instance : IsCoverSpace (OpenCoverSpace X) where
  nonempty := ⟨𝟙ᶜ⟩
  meet_assoc α β γ := by
    ext E; simp only [openCoverSpace_meet_sets, Dynamics.mem_coverJoin_iff]
    constructor
    · rintro ⟨_, ⟨A, hA, B, hB, rfl⟩, C, hC, rfl⟩
      exact ⟨A, hA, B ∩ C, ⟨B, hB, C, hC, rfl⟩, Set.inter_assoc A B C⟩
    · rintro ⟨A, hA, _, ⟨B, hB, C, hC, rfl⟩, rfl⟩
      exact ⟨A ∩ B, ⟨A, hA, B, hB, rfl⟩, C, hC, (Set.inter_assoc A B C).symm⟩
  meet_le_left α β := Dynamics.isCoverRefinement_coverJoin_left α.sets β.sets
  meet_le_right α β := Dynamics.isCoverRefinement_coverJoin_right α.sets β.sets
  meet_mono {α α' β β'} hα hβ := by
    rintro _ ⟨A, hA, B, hB, rfl⟩
    obtain ⟨A', hA', hAA'⟩ := hα A hA; obtain ⟨B', hB', hBB'⟩ := hβ B hB
    exact ⟨A' ∩ B', ⟨A', hA', B', hB', rfl⟩, Set.inter_subset_inter hAA' hBB'⟩
instance : IsMeetCoverSpace (OpenCoverSpace X) where
  le_meet {_ _ _} hγα hγβ G hG :=
    let ⟨A, hA, hGA⟩ := hγα G hG; let ⟨B, hB, hGB⟩ := hγβ G hG
    ⟨A ∩ B, ⟨A, hA, B, hB, rfl⟩, Set.subset_inter hGA hGB⟩
instance : IsUnitalCoverSpace (OpenCoverSpace X) where
  one_meet α := by rw [openCoverSpace_one_meet]
  meet_one α := by rw [openCoverSpace_meet_one]
instance : HasIdemCoverOne (OpenCoverSpace X) where
  one_meet_one := openCoverSpace_one_meet 𝟙ᶜ

/-- Pullback map $\lambda_f(\alpha) = f^{-1}\alpha$ on open cover spaces induced by a continuous
map $f : X \to Y$. -/
def topPullback (f : X → Y) (hf : Continuous f) (α : OpenCoverSpace Y) : OpenCoverSpace X :=
  ⟨Dynamics.coverPreimage f α.sets,
    (α.isOpenCover.mono_left (Set.subset_univ (f '' Set.univ))).coverPreimage hf⟩
theorem topPullback_def (f : X → Y) (hf : Continuous f) (α : OpenCoverSpace Y) :
    topPullback f hf α =
      ⟨Dynamics.coverPreimage f α.sets,
        (α.isOpenCover.mono_left (Set.subset_univ (f '' Set.univ))).coverPreimage hf⟩ := by rfl
@[simp, grind =] theorem topPullback_sets (f : X → Y) (hf : Continuous f) (α : OpenCoverSpace Y) :
    (topPullback f hf α).sets = Dynamics.coverPreimage f α.sets := by rfl
@[simp] theorem topPullback_id_apply (α : OpenCoverSpace X) :
    topPullback (id : X → X) continuous_id α = α := by ext U; simp [Dynamics.coverPreimage_id]
@[simp] theorem topPullback_id : topPullback (id : X → X) continuous_id = id :=
  funext topPullback_id_apply
theorem topPullback_comp (g : Y → Z) (hg : Continuous g) (f : X → Y) (hf : Continuous f)
    (α : OpenCoverSpace Z) :
    topPullback (g ∘ f) (hg.comp hf) α = topPullback f hf (topPullback g hg α) := by
  ext U; simp [Dynamics.coverPreimage_comp]
theorem topPullback_congr {f g : X → Y} (hf : Continuous f) (hg : Continuous g) (hfg : f = g)
    (α : OpenCoverSpace Y) : topPullback f hf α = topPullback g hg α := by subst hfg; rfl
theorem topPullback_iterate (T : X → X) (hT : Continuous T) (k : ℕ) (α : OpenCoverSpace X) :
    (topPullback T hT)^[k] α = topPullback (T^[k]) (hT.iterate k) α := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← topPullback_comp]
    exact topPullback_congr _ _ (Function.iterate_succ T k).symm α
@[simp] theorem topPullback_one (f : X → Y) (hf : Continuous f) : topPullback f hf 𝟙ᶜ = 𝟙ᶜ := by
  ext U; simp [Dynamics.mem_coverPreimage_iff, eq_comm]
theorem isUnitalCoverMap_topPullback (f : X → Y) (hf : Continuous f) :
    IsUnitalCoverMap (topPullback f hf) := topPullback_one f hf
@[simp] theorem topPullback_meet (f : X → Y) (hf : Continuous f) (α β : OpenCoverSpace Y) :
    topPullback f hf (α ⊓ᶜ β) = topPullback f hf α ⊓ᶜ topPullback f hf β := by
  ext E
  simp only [topPullback_sets, openCoverSpace_meet_sets, Dynamics.mem_coverPreimage_iff,
    Dynamics.mem_coverJoin_iff]
  constructor
  · rintro ⟨_, ⟨A, hA, B, hB, rfl⟩, rfl⟩
    exact ⟨f ⁻¹' A, ⟨A, hA, rfl⟩, f ⁻¹' B, ⟨B, hB, rfl⟩, Set.preimage_inter⟩
  · rintro ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, rfl⟩
    exact ⟨A ∩ B, ⟨A, hA, B, hB, rfl⟩, Set.preimage_inter⟩
theorem monotone_topPullback (f : X → Y) (hf : Continuous f) : Monotone (topPullback f hf) := by
  rintro _ _ hαβ _ ⟨A, hA, rfl⟩
  obtain ⟨B, hB, hAB⟩ := hαβ A hA; exact ⟨f ⁻¹' B, ⟨B, hB, rfl⟩, Set.preimage_mono hAB⟩
theorem isCoverMorphism_topPullback (f : X → Y) (hf : Continuous f) :
    IsCoverMorphism (topPullback f hf) :=
  ⟨monotone_topPullback f hf, fun α β ↦ (topPullback_meet f hf α β) ▸ coverEquiv_rfl⟩

/-- Pullback permutation $\lambda_e$ on `OpenCoverSpace X` induced by `e : X ≃ₜ X`. -/
def topPullbackHomeo (e : X ≃ₜ X) : Equiv.Perm (OpenCoverSpace X) where
  toFun := topPullback e e.continuous
  invFun := topPullback e.symm e.symm.continuous
  left_inv α := by
    rw [← topPullback_comp]
    exact (topPullback_congr _ continuous_id (funext e.apply_symm_apply) α).trans
      (topPullback_id_apply α)
  right_inv α := by
    rw [← topPullback_comp]
    exact (topPullback_congr _ continuous_id (funext e.symm_apply_apply) α).trans
      (topPullback_id_apply α)
@[simp] theorem topPullbackHomeo_apply (e : X ≃ₜ X) (α : OpenCoverSpace X) :
    topPullbackHomeo e α = topPullback e e.continuous α := by rfl
@[simp] theorem topPullbackHomeo_symm_apply (e : X ≃ₜ X) (α : OpenCoverSpace X) :
    (topPullbackHomeo e).symm α = topPullback e.symm e.symm.continuous α := by rfl
theorem topPullbackHomeo_zpow (e : X ≃ₜ X) (m : ℤ) (α : OpenCoverSpace X) :
    ((topPullbackHomeo e) ^ m) α = topPullback ⇑(e ^ m) (e ^ m).continuous α := by
  cases m with
  | ofNat k =>
    change ((topPullbackHomeo e) ^ k) α = topPullback ⇑(e ^ (k : ℤ)) _ α
    rw [Equiv.Perm.coe_pow]
    exact (topPullback_iterate e e.continuous k α).trans (topPullback_congr _ _
      (funext fun x ↦ (Dynamics.homeomorph_zpow_natCast_eq_iterate e k x).symm) α)
  | negSucc k =>
    have hcoe : (⇑((topPullbackHomeo e) ^ Int.negSucc k)) =
        (⇑(topPullbackHomeo e).symm)^[k + 1] := by
      rw [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]; rfl
    rw [hcoe]
    exact (topPullback_iterate e.symm e.symm.continuous (k + 1) α).trans
      (topPullback_congr _ _ (funext fun x ↦ by
        rw [← Dynamics.homeomorph_zpow_natCast_eq_iterate e.symm (k + 1) x,
          Dynamics.homeomorph_symm_zpow_apply]; rfl) α)

end OpenCoverSpaceAPI
end OpenCoverSpaceCarrier

/-! ### Topological Entropy, Abstract Characterization, and AKM Bridge -/

section TopologicalEntropyDefsAndBridge
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Minimal subcover cardinality $N(\alpha) \in \mathbb{N}_\infty$. -/
noncomputable def topCoverCard (α : OpenCoverSpace X) : ℕ∞ :=
  Dynamics.subcoverMincard Set.univ α.sets
theorem topCoverCard_def (α : OpenCoverSpace X) :
    topCoverCard α = Dynamics.subcoverMincard Set.univ α.sets := by rfl
/-- Open cover entropy $H(\alpha) = \log N(\alpha)$. -/
noncomputable def topCoverH (α : OpenCoverSpace X) : ℝ≥0∞ := extLog (topCoverCard α)
theorem topCoverH_def (α : OpenCoverSpace X) : topCoverH α = extLog (topCoverCard α) := by rfl
/-- Topological entropy of $T$ of size $\alpha$, $h_{\mathrm{top}}(T, \alpha)$. -/
noncomputable def topRelEntropy {T : X → X} (hT : Continuous T) (α : OpenCoverSpace X) : ℝ≥0∞ :=
  Filter.limsup
    (fun n : ℕ ↦ topCoverH (dynCover (topPullback T hT) α 0 (n - 1)) / (n : ℝ≥0∞)) Filter.atTop
theorem topRelEntropy_def {T : X → X} (hT : Continuous T) (α : OpenCoverSpace X) :
    topRelEntropy hT α = Filter.limsup
      (fun n : ℕ ↦ topCoverH (dynCover (topPullback T hT) α 0 (n - 1)) / (n : ℝ≥0∞)) Filter.atTop :=
  by rfl
theorem topRelEntropy_eq_relEntropy {T : X → X} (hT : Continuous T) (α : OpenCoverSpace X) :
    topRelEntropy hT α = relEntropy topCoverH (topPullback T hT) α := by
  rw [topRelEntropy_def, relEntropy_def]
/-- Topological entropy $h_{\mathrm{top}}(T) = \sup_\alpha h_{\mathrm{top}}(T, \alpha)$. -/
noncomputable def topEntropy {T : X → X} (hT : Continuous T) : ℝ≥0∞ :=
  ⨆ α : OpenCoverSpace X, topRelEntropy hT α
theorem topEntropy_def {T : X → X} (hT : Continuous T) :
    topEntropy hT = ⨆ α : OpenCoverSpace X, topRelEntropy hT α := by rfl
/-- Abstract entropy of `topPullback T hT` equals `topEntropy hT`. -/
theorem abstractEntropy_topPullback_eq {T : X → X} (hT : Continuous T) :
    abstractEntropy topCoverH (topPullback T hT) = topEntropy hT := by
  rw [abstractEntropy_def, topEntropy_def]
  exact iSup_congr fun α ↦ (topRelEntropy_eq_relEntropy hT α).symm

@[simp] theorem topCoverCard_empty [IsEmpty X] (α : OpenCoverSpace X) : topCoverCard α = 0 := by
  rw [topCoverCard_def, Set.univ_eq_empty_iff.mpr inferInstance, Dynamics.subcoverMincard_empty]
@[simp] theorem topCoverH_empty [IsEmpty X] (α : OpenCoverSpace X) : topCoverH α = 0 := by
  rw [topCoverH_def, topCoverCard_empty, extLog_zero]
theorem topCoverCard_one_le : topCoverCard (𝟙ᶜ : OpenCoverSpace X) ≤ 1 := by
  rw [topCoverCard_def, openCoverSpace_one_sets]
  exact (Dynamics.subcoverMincard_le_card (G := {Set.univ}) (by simp) (by simp)).trans (by simp)
@[simp] theorem topCoverH_one : topCoverH (𝟙ᶜ : OpenCoverSpace X) = 0 :=
  extLog_eq_zero_iff.mpr topCoverCard_one_le
theorem topCoverCard_topPullback_le (f : X → Y) (hf : Continuous f) (α : OpenCoverSpace Y) :
    topCoverCard (topPullback f hf α) ≤ topCoverCard α := by
  rw [topCoverCard_def, topCoverCard_def, topPullback_sets, Dynamics.subcoverMincard_coverPreimage]
  exact Dynamics.subcoverMincard_mono_subset (Set.subset_univ _) _
theorem topCoverCard_topPullback_of_surjective {f : X → Y} (hf : Continuous f)
    (hsurj : Function.Surjective f) (α : OpenCoverSpace Y) :
    topCoverCard (topPullback f hf α) = topCoverCard α := by
  rw [topCoverCard_def, topCoverCard_def, topPullback_sets, Dynamics.subcoverMincard_coverPreimage,
    Set.image_univ, hsurj.range_eq]

/-- `topCoverH` is a unital entropy function on `OpenCoverSpace X`. -/
theorem isUnitalEntropyFn_topCoverH : IsUnitalEntropyFn (topCoverH (X := X)) :=
  ⟨⟨fun hαβ ↦ extLog_monotone (Dynamics.IsCoverRefinement.subcoverMincard_le hαβ Set.univ),
    fun α β ↦ (extLog_monotone (Dynamics.subcoverMincard_coverJoin_le Set.univ α.sets β.sets)).trans
      (extLog_mul_le (topCoverCard α) (topCoverCard β))⟩, topCoverH_one⟩
instance isEntropyFn_topCoverH : IsEntropyFn (topCoverH (X := X)) :=
  isUnitalEntropyFn_topCoverH.1
/-- Pullback along any continuous map is a lower morphism. -/
theorem isLowerMorphism_topPullback (f : X → Y) (hf : Continuous f) :
    IsLowerMorphism topCoverH topCoverH (topPullback f hf) :=
  let hc := isCoverMorphism_topPullback f hf
  ⟨hc.1, hc.2, fun α ↦ extLog_monotone (topCoverCard_topPullback_le f hf α)⟩
/-- Pullback along a continuous surjection is an entropy homomorphism. -/
theorem isEntropyHom_topPullback_of_surjective {f : X → Y} (hf : Continuous f)
    (hsurj : Function.Surjective f) : IsEntropyHom topCoverH topCoverH (topPullback f hf) :=
  let hc := isCoverMorphism_topPullback f hf
  ⟨hc.1, hc.2, fun α ↦ congrArg extLog (topCoverCard_topPullback_of_surjective hf hsurj α)⟩
/-- Pullback along a homeomorphism is an entropy isomorphism. -/
theorem isEntropyIso_topPullbackHomeo (e : X ≃ₜ X) :
    IsEntropyIso topCoverH topCoverH (topPullbackHomeo e) :=
  ⟨isEntropyHom_topPullback_of_surjective e.continuous e.surjective,
   isEntropyHom_topPullback_of_surjective e.symm.continuous e.symm.surjective⟩

/-- `topCoverH` is finite if and only if $X$ is compact. -/
theorem isFiniteEntropy_topCoverH_iff : IsFiniteEntropy (topCoverH (X := X)) ↔ CompactSpace X := by
  classical
  refine ⟨fun hfin ↦ ⟨isCompact_iff_finite_subcover.mpr fun {ι} U hUo hUcov ↦ ?_⟩, fun _ α ↦
    extLog_lt_top_iff.mpr
      (Dynamics.subcoverMincard_lt_top_of_isCompact isCompact_univ α.isOpenCover)⟩
  by_cases hX : IsEmpty X
  · exact ⟨∅, fun x _ ↦ (hX.false x).elim⟩
  obtain ⟨x₀⟩ := not_isEmpty_iff.mp hX
  obtain ⟨i₀, _⟩ := Set.mem_iUnion.mp (hUcov (Set.mem_univ x₀))
  have _ : Nonempty ι := ⟨i₀⟩
  let α : OpenCoverSpace X :=
    ⟨Set.range U, Dynamics.isOpenCover_iff.mpr
      ⟨fun _ ⟨i, hi⟩ ↦ hi ▸ hUo i, by rw [Dynamics.isSetCover_iff, Set.sUnion_range]; exact hUcov⟩⟩
  obtain ⟨G, hGsub, hGcov, _⟩ :=
    (Dynamics.subcoverMincard_finite_iff Set.univ α.sets).mp (extLog_lt_top_iff.mp (hfin α))
  choose! g hg using fun A (hA : A ∈ G) ↦ hGsub hA
  refine ⟨G.image g, fun x hx ↦ ?_⟩
  obtain ⟨A, hAG, hxA⟩ := Set.mem_iUnion₂.mp (hGcov hx)
  exact Set.mem_iUnion₂.mpr ⟨g A, Finset.mem_image_of_mem g hAG, (hg A hAG).symm ▸ hxA⟩

/-! #### Bridge to `Dynamics.akmEntropy` and `Dynamics.coverEntropy` -/

/-- `(dynCover (topPullback T hT) α 0 n).sets = Dynamics.dynSetCover T α.sets (n + 1)`. -/
theorem dynCover_topPullback_sets_eq {T : X → X} (hT : Continuous T) (α : OpenCoverSpace X)
    (n : ℕ) : (dynCover (topPullback T hT) α 0 n).sets = Dynamics.dynSetCover T α.sets (n + 1) := by
  induction n with
  | zero => rw [dynCover_zero_zero, Dynamics.dynSetCover_one]
  | succ n ih =>
    rw [dynCover_succ_right (topPullback T hT) α (Nat.zero_le n), openCoverSpace_meet_sets, ih,
      topPullback_iterate, topPullback_sets]
    ext E
    simp only [Dynamics.mem_coverJoin_iff, Dynamics.mem_dynSetCover_succ_iff,
      Dynamics.mem_coverPreimage_iff]
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, rfl⟩
      refine ⟨Fin.snoc A B,
        fun k ↦ Fin.lastCases (by simpa using hB) (fun i ↦ by simpa using hA i) k, ?_⟩
      ext x; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
      exact ⟨fun ⟨h1, h2⟩ k ↦ Fin.lastCases (by simpa using h2) (fun i ↦ by simpa using h1 i) k,
        fun h ↦ ⟨fun i ↦ by simpa using h i.castSucc, by simpa using h (Fin.last (n + 1))⟩⟩
    · rintro ⟨A, hA, rfl⟩
      refine ⟨⋂ k : Fin (n + 1), T^[(k : ℕ)] ⁻¹' A k.castSucc,
        ⟨fun k ↦ A k.castSucc, fun k ↦ hA _, rfl⟩,
        T^[n + 1] ⁻¹' A (Fin.last (n + 1)), ⟨A (Fin.last (n + 1)), hA _, rfl⟩, ?_⟩
      ext x; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
      exact ⟨fun h ↦ ⟨fun k ↦ h k.castSucc, h (Fin.last (n + 1))⟩,
        fun ⟨h1, h2⟩ k ↦ Fin.lastCases (by simpa using h2) (fun i ↦ by simpa using h1 i) k⟩

theorem topCoverCard_dynCover_eq_subcoverMincard {T : X → X} (hT : Continuous T)
    (α : OpenCoverSpace X) {n : ℕ} (hn : 1 ≤ n) :
    topCoverCard (dynCover (topPullback T hT) α 0 (n - 1)) =
      Dynamics.subcoverMincard Set.univ (Dynamics.dynSetCover T α.sets n) := by
  rw [topCoverCard_def, dynCover_topPullback_sets_eq, Nat.sub_add_cancel hn]

theorem topCoverH_dynCover_eq_subcoverMincard {T : X → X} (hT : Continuous T)
    (α : OpenCoverSpace X) {n : ℕ} (hn : 1 ≤ n) :
    topCoverH (dynCover (topPullback T hT) α 0 (n - 1)) =
      extLog (Dynamics.subcoverMincard Set.univ (Dynamics.dynSetCover T α.sets n)) := by
  rw [topCoverH_def, topCoverCard_dynCover_eq_subcoverMincard hT α hn]

private lemma coe_ennreal_div_nat_eq_ereal (a : ℝ≥0∞) {n : ℕ} (hn : 1 ≤ n) :
    ((a / (n : ℝ≥0∞) : ℝ≥0∞) : EReal) = (a : EReal) / (n : EReal) := by
  have hn0 : n ≠ 0 := by omega
  rcases eq_or_ne a ⊤ with rfl | ha
  · rw [ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top n), EReal.coe_ennreal_top, div_eq_mul_inv,
      show ((n : EReal)⁻¹) = (((n : ℝ)⁻¹ : ℝ) : EReal) by rw [← EReal.coe_natCast, EReal.coe_inv]]
    exact (EReal.top_mul_of_pos (EReal.coe_pos.mpr (inv_pos.mpr (Nat.cast_pos.mpr hn)))).symm
  · lift a to ℝ≥0 using ha
    rw [← ENNReal.coe_natCast n, ← ENNReal.coe_div (Nat.cast_ne_zero.mpr hn0)]
    change ((↑(a / (n : ℝ≥0)) : ℝ) : EReal) = ((a : ℝ) : EReal) / ((n : ℝ) : EReal)
    rw [NNReal.coe_div, NNReal.coe_natCast, EReal.coe_div]

/-- On any nonempty topological space, `(topRelEntropy hT α : EReal)` equals
`Dynamics.akmCoverEntropy T Set.univ α.sets`. -/
theorem coe_topRelEntropy_eq_akmCoverEntropy [Nonempty X] {T : X → X} (hT : Continuous T)
    (α : OpenCoverSpace X) :
    (topRelEntropy hT α : EReal) = Dynamics.akmCoverEntropy T Set.univ α.sets := by
  have ht_enn : Filter.Tendsto
      (fun n : ℕ ↦ topCoverH (dynCover (topPullback T hT) α 0 (n - 1)) / (n : ℝ≥0∞))
      Filter.atTop (𝓝 (topRelEntropy hT α)) := by
    rw [topRelEntropy_eq_relEntropy]
    exact tendsto_relEntropy_of_isLowerMap (isLowerMorphism_topPullback T hT).toIsLowerMap α
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      ((topCoverH (dynCover (topPullback T hT) α 0 (n - 1)) / (n : ℝ≥0∞) : ℝ≥0∞) : EReal) =
        ENNReal.log (Dynamics.subcoverMincard Set.univ (Dynamics.dynSetCover T α.sets n)).toENNReal
          / (n : EReal) :=
    Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
      rw [coe_ennreal_div_nat_eq_ereal _ hn, topCoverH_dynCover_eq_subcoverMincard hT α hn,
        coe_extLog_of_one_le (Dynamics.one_le_subcoverMincard_iff.mpr Set.univ_nonempty)]⟩
  rw [Dynamics.akmCoverEntropy_def, ExpGrowth.expGrowthSup_def]
  exact ((EReal.tendsto_coe_ennreal.mpr ht_enn).congr' hev).limsup_eq.symm

/-- On any nonempty topological space, `(topEntropy hT : EReal)` equals the canonical
Adler–Konheim–McAndrew open-cover entropy `Dynamics.akmEntropy T Set.univ`. -/
theorem topEntropy_eq_akmEntropy [Nonempty X] {T : X → X} (hT : Continuous T) :
    (topEntropy hT : EReal) = Dynamics.akmEntropy T Set.univ := by
  rw [Dynamics.akmEntropy_def]
  let F : ∀ (U : Set (Set X)), Dynamics.IsOpenCover Set.univ U → EReal :=
    fun U _ ↦ Dynamics.akmCoverEntropy T Set.univ U
  refine le_antisymm ?_ (iSup₂_le fun U hU ↦ by
    let α : OpenCoverSpace X := ⟨U, hU⟩
    rw [← coe_topRelEntropy_eq_akmCoverEntropy hT α, EReal.coe_ennreal_le_coe_ennreal_iff,
      topEntropy_def]
    exact le_iSup (topRelEntropy hT) α)
  rw [topEntropy_def]
  have hge0 : (0 : EReal) ≤ ⨆ U, ⨆ hU, F U hU :=
    (EReal.coe_ennreal_nonneg _).trans
      ((coe_topRelEntropy_eq_akmCoverEntropy hT (𝟙ᶜ : OpenCoverSpace X)).trans_le
        (le_iSup₂ (f := F) (𝟙ᶜ : OpenCoverSpace X).sets (𝟙ᶜ : OpenCoverSpace X).isOpenCover))
  set R : EReal := ⨆ U, ⨆ hU, F U hU
  rw [← EReal.coe_toENNReal hge0, EReal.coe_ennreal_le_coe_ennreal_iff]
  refine iSup_le fun α ↦ ?_
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_toENNReal hge0,
    coe_topRelEntropy_eq_akmCoverEntropy hT α]
  exact le_iSup₂ (f := F) α.sets α.isOpenCover

/-- On a compact nonempty uniform space, `(topEntropy hT : EReal)` equals Mathlib's
Bowen–Dinaburg uniform-cover entropy `Dynamics.coverEntropy T Set.univ`. -/
theorem topEntropy_eq_coverEntropy {U : Type*} [UniformSpace U] [CompactSpace U] [Nonempty U]
    {T : U → U} (hT : Continuous T) : (topEntropy hT : EReal) = Dynamics.coverEntropy T Set.univ :=
  (topEntropy_eq_akmEntropy hT).trans
    (Dynamics.akmEntropy_eq_coverEntropy isCompact_univ (Set.mapsTo_univ T Set.univ))

/-! #### Direct Consequences of `prop:htop_abstract` -/

theorem topCoverH_dynCover_subadditive {T : X → X} (hT : Continuous T) (α : OpenCoverSpace X)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    topCoverH (dynCover (topPullback T hT) α 0 (m + n - 1)) ≤
      topCoverH (dynCover (topPullback T hT) α 0 (m - 1)) +
        topCoverH (dynCover (topPullback T hT) α 0 (n - 1)) :=
  entropy_dynCover_subadditive (isLowerMorphism_topPullback T hT).toIsLowerMap α hm hn
theorem tendsto_topRelEntropy {T : X → X} (hT : Continuous T) (α : OpenCoverSpace X) :
    Filter.Tendsto
      (fun n : ℕ ↦ topCoverH (dynCover (topPullback T hT) α 0 (n - 1)) / (n : ℝ≥0∞))
      Filter.atTop (𝓝 (topRelEntropy hT α)) := by
  rw [topRelEntropy_eq_relEntropy]
  exact tendsto_relEntropy_of_isLowerMap (isLowerMorphism_topPullback T hT).toIsLowerMap α
theorem topRelEntropy_eq_iInf {T : X → X} (hT : Continuous T) (α : OpenCoverSpace X) :
    topRelEntropy hT α = ⨅ n : {n : ℕ // 1 ≤ n},
      topCoverH (dynCover (topPullback T hT) α 0 (n.1 - 1)) / (n.1 : ℝ≥0∞) := by
  rw [topRelEntropy_eq_relEntropy]
  exact relEntropy_eq_iInf_of_isLowerMap (isLowerMorphism_topPullback T hT).toIsLowerMap α
/-- Logarithmic law for positive iterates $h_{\mathrm{top}}(T^m) = m \, h_{\mathrm{top}}(T)$
(`AKM65`, Theorem 2). -/
theorem topEntropy_iterate_of_pos {T : X → X} (hT : Continuous T) {m : ℕ} (hm : 1 ≤ m) :
    topEntropy (hT.iterate m) = (m : ℝ≥0∞) * topEntropy hT := by
  have hfun : topPullback (T^[m]) (hT.iterate m) = (topPullback T hT)^[m] :=
    funext fun α ↦ (topPullback_iterate T hT m α).symm
  rw [← abstractEntropy_topPullback_eq (hT.iterate m), ← abstractEntropy_topPullback_eq hT, hfun]
  exact abstractEntropy_iterate_of_pos (isLowerMorphism_topPullback T hT).toIsLowerMap hm
/-- Logarithmic law for all iterates on a compact space. -/
theorem topEntropy_iterate_of_compact [CompactSpace X] {T : X → X} (hT : Continuous T) (m : ℕ) :
    topEntropy (hT.iterate m) = (m : ℝ≥0∞) * topEntropy hT := by
  have hfun : topPullback (T^[m]) (hT.iterate m) = (topPullback T hT)^[m] :=
    funext fun α ↦ (topPullback_iterate T hT m α).symm
  rw [← abstractEntropy_topPullback_eq (hT.iterate m), ← abstractEntropy_topPullback_eq hT, hfun]
  exact abstractEntropy_iterate_of_isMeet_of_isFinite
    (isFiniteEntropy_topCoverH_iff.mpr inferInstance)
    (isLowerMorphism_topPullback T hT).toIsLowerMap m
theorem topEntropy_homeomorph_symm (e : X ≃ₜ X) :
    topEntropy e.symm.continuous = topEntropy e.continuous := by
  rw [← abstractEntropy_topPullback_eq e.symm.continuous,
    ← abstractEntropy_topPullback_eq e.continuous]
  exact (abstractEntropy_symm_eq (isEntropyIso_topPullbackHomeo e)).symm
/-- Logarithmic law for nonzero integer powers of a homeomorphism (`AKM65`, Corollary, p. 312). -/
theorem topEntropy_homeomorph_zpow_of_ne_zero (e : X ≃ₜ X) {m : ℤ} (hm : m ≠ 0) :
    topEntropy (e ^ m).continuous = (m.natAbs : ℝ≥0∞) * topEntropy e.continuous := by
  have hfun : topPullback ⇑(e ^ m) (e ^ m).continuous = ⇑((topPullbackHomeo e) ^ m) :=
    funext fun α ↦ (topPullbackHomeo_zpow e m α).symm
  rw [← abstractEntropy_topPullback_eq (e ^ m).continuous,
    ← abstractEntropy_topPullback_eq e.continuous, hfun]
  exact abstractEntropy_zpow_of_ne_zero (isEntropyIso_topPullbackHomeo e) hm
/-- Logarithmic law for all integer powers of a homeomorphism on a compact space. -/
theorem topEntropy_homeomorph_zpow [CompactSpace X] (e : X ≃ₜ X) (m : ℤ) :
    topEntropy (e ^ m).continuous = (m.natAbs : ℝ≥0∞) * topEntropy e.continuous := by
  have hfun : topPullback ⇑(e ^ m) (e ^ m).continuous = ⇑((topPullbackHomeo e) ^ m) :=
    funext fun α ↦ (topPullbackHomeo_zpow e m α).symm
  rw [← abstractEntropy_topPullback_eq (e ^ m).continuous,
    ← abstractEntropy_topPullback_eq e.continuous, hfun]
  exact abstractEntropy_zpow_of_isMeet_of_isFinite
    (isFiniteEntropy_topCoverH_iff.mpr inferInstance) (isEntropyIso_topPullbackHomeo e) m
theorem topEntropy_empty [IsEmpty X] {T : X → X} (hT : Continuous T) : topEntropy hT = 0 := by
  rw [topEntropy_def]; refine le_antisymm (iSup_le fun α ↦ ?_) bot_le
  rw [topRelEntropy_def, show (fun n : ℕ ↦ topCoverH (dynCover (topPullback T hT) α 0 (n - 1)) /
    (n : ℝ≥0∞)) = fun _ ↦ 0 from funext fun _ ↦ by simp, Filter.limsup_const]
theorem topEntropy_id_of_compact [CompactSpace X] : topEntropy (continuous_id (X := X)) = 0 := by
  rw [← abstractEntropy_topPullback_eq, topPullback_id]
  exact abstractEntropy_id_eq_zero_of_isMeet (isFiniteEntropy_topCoverH_iff.mpr inferInstance)
theorem topEntropy_eq_top_of_not_compact (hX : ¬ CompactSpace X) {T : X → X} (hT : Continuous T) :
    topEntropy hT = ⊤ := by
  rw [← abstractEntropy_topPullback_eq]
  exact abstractEntropy_eq_top_of_not_isFiniteEntropy (topPullback T hT)
    fun hfin ↦ hX (isFiniteEntropy_topCoverH_iff.mp hfin)

end TopologicalEntropyDefsAndBridge

/-! ### Products of Dynamical Systems -/

section ProductEntropy

section BinaryProducts
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Product open cover $\alpha \otimes \beta = \{U \times V \mid U \in \alpha,\, V \in \beta\}$. -/
def openCoverProd (α : OpenCoverSpace X) (β : OpenCoverSpace Y) : OpenCoverSpace (X × Y) :=
  ⟨{W | ∃ U ∈ α.sets, ∃ V ∈ β.sets, W = U ×ˢ V}, Dynamics.isOpenCover_iff.mpr
    ⟨fun _ ⟨_, hU, _, hV, hW⟩ ↦ hW ▸ (α.isOpen hU).prod (β.isOpen hV), fun p _ ↦
      let ⟨U, hU, hp1⟩ := α.mem_sets_exists p.1; let ⟨V, hV, hp2⟩ := β.mem_sets_exists p.2
      Set.mem_sUnion.mpr ⟨U ×ˢ V, ⟨U, hU, V, hV, rfl⟩, hp1, hp2⟩⟩⟩
@[simp, grind =] theorem openCoverProd_sets (α : OpenCoverSpace X) (β : OpenCoverSpace Y) :
    (openCoverProd α β).sets = {W | ∃ U ∈ α.sets, ∃ V ∈ β.sets, W = U ×ˢ V} := by rfl
theorem mem_openCoverProd_iff {α : OpenCoverSpace X} {β : OpenCoverSpace Y} {W : Set (X × Y)} :
    W ∈ (openCoverProd α β).sets ↔ ∃ U ∈ α.sets, ∃ V ∈ β.sets, W = U ×ˢ V := by rfl
theorem openCoverProd_eq_meet (α : OpenCoverSpace X) (β : OpenCoverSpace Y) :
    openCoverProd α β =
      topPullback Prod.fst continuous_fst α ⊓ᶜ topPullback Prod.snd continuous_snd β := by
  ext W; simp only [openCoverProd_sets, openCoverSpace_meet_sets, topPullback_sets,
    Dynamics.mem_coverJoin_iff, Dynamics.mem_coverPreimage_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨U, hU, V, hV, hW⟩ ↦ ⟨Prod.fst ⁻¹' U, ⟨U, hU, rfl⟩, Prod.snd ⁻¹' V, ⟨V, hV, rfl⟩, hW⟩,
    fun ⟨_, ⟨U, hU, h1⟩, _, ⟨V, hV, h2⟩, hW⟩ ↦ ⟨U, hU, V, hV, hW.trans (by rw [← h1, ← h2]; rfl)⟩⟩
theorem openCoverProd_mono {α₁ α₂ : OpenCoverSpace X} {β₁ β₂ : OpenCoverSpace Y}
    (hα : α₁ ≤ α₂) (hβ : β₁ ≤ β₂) : openCoverProd α₁ β₁ ≤ openCoverProd α₂ β₂ := by
  rw [openCoverProd_eq_meet, openCoverProd_eq_meet]
  exact IsCoverSpace.meet_mono (monotone_topPullback _ _ hα) (monotone_topPullback _ _ hβ)
theorem openCoverProd_meet (α₁ α₂ : OpenCoverSpace X) (β₁ β₂ : OpenCoverSpace Y) :
    openCoverProd (α₁ ⊓ᶜ α₂) (β₁ ⊓ᶜ β₂) = openCoverProd α₁ β₁ ⊓ᶜ openCoverProd α₂ β₂ := by
  ext W; simp only [openCoverProd_sets, openCoverSpace_meet_sets, Dynamics.mem_coverJoin_iff,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, ⟨U₁, hU₁, U₂, hU₂, hU⟩, _, ⟨V₁, hV₁, V₂, hV₂, hV⟩, hW⟩ ↦
      ⟨U₁ ×ˢ V₁, ⟨U₁, hU₁, V₁, hV₁, rfl⟩, U₂ ×ˢ V₂, ⟨U₂, hU₂, V₂, hV₂, rfl⟩,
        by rw [hW, hU, hV, Set.prod_inter_prod]⟩,
    fun ⟨_, ⟨U₁, hU₁, V₁, hV₁, h1⟩, _, ⟨U₂, hU₂, V₂, hV₂, h2⟩, hW⟩ ↦
      ⟨U₁ ∩ U₂, ⟨U₁, hU₁, U₂, hU₂, rfl⟩, V₁ ∩ V₂, ⟨V₁, hV₁, V₂, hV₂, rfl⟩,
        by rw [hW, h1, h2, Set.prod_inter_prod]⟩⟩
theorem topPullback_prodMap_openCoverProd {T : X → X} (hT : Continuous T) {S : Y → Y}
    (hS : Continuous S) (α : OpenCoverSpace X) (β : OpenCoverSpace Y) :
    topPullback (Prod.map T S) (hT.prodMap hS) (openCoverProd α β) =
      openCoverProd (topPullback T hT α) (topPullback S hS β) := by
  rw [openCoverProd_eq_meet, topPullback_meet, ← topPullback_comp, ← topPullback_comp,
    openCoverProd_eq_meet, ← topPullback_comp, ← topPullback_comp]; rfl
theorem topCoverCard_openCoverProd_le (α : OpenCoverSpace X) (β : OpenCoverSpace Y) :
    topCoverCard (openCoverProd α β) ≤ topCoverCard α * topCoverCard β := by
  rw [openCoverProd_eq_meet, topCoverCard_def, openCoverSpace_meet_sets]
  exact (Dynamics.subcoverMincard_coverJoin_le Set.univ _ _).trans
    (mul_le_mul' (topCoverCard_topPullback_le Prod.fst continuous_fst α)
      (topCoverCard_topPullback_le Prod.snd continuous_snd β))
theorem topCoverH_openCoverProd_le (α : OpenCoverSpace X) (β : OpenCoverSpace Y) :
    topCoverH (openCoverProd α β) ≤ topCoverH α + topCoverH β :=
  (extLog_monotone (topCoverCard_openCoverProd_le α β)).trans
    (extLog_mul_le (topCoverCard α) (topCoverCard β))
theorem isLowerMorphism_openCoverProd :
    IsLowerMorphism (fProdEntropy (· + ·) (topCoverH (X := X)) (topCoverH (X := Y)))
      topCoverH (fun p : BinProdCover (OpenCoverSpace X) (OpenCoverSpace Y) ↦
        openCoverProd p.fst p.snd) :=
  ⟨fun _ _ hpq ↦ openCoverProd_mono hpq.1 hpq.2,
   fun p q ↦ (openCoverProd_meet p.fst q.fst p.snd q.snd) ▸ coverEquiv_rfl,
   fun p ↦ by rw [fProdEntropy_apply]; exact topCoverH_openCoverProd_le p.fst p.snd⟩
theorem isLowerConnection_openCoverProd {T : X → X} (hT : Continuous T) {S : Y → Y}
    (hS : Continuous S) :
    IsLowerConnection (fProdEntropy (· + ·) (topCoverH (X := X)) (topCoverH (X := Y)))
      topCoverH (BinProdCover.map (topPullback T hT) (topPullback S hS))
      (topPullback (Prod.map T S) (hT.prodMap hS))
      (fun p : BinProdCover (OpenCoverSpace X) (OpenCoverSpace Y) ↦ openCoverProd p.fst p.snd) :=
  ⟨isLowerMorphism_openCoverProd.toIsLowerMap, fun p ↦ by
    dsimp only; rw [BinProdCover.map_fst, BinProdCover.map_snd]
    exact (topPullback_prodMap_openCoverProd hT hS p.fst p.snd).ge⟩

private lemma exists_common_refinement_finset {ι C : Type*} [Preorder C] [CoverMeet C]
    [CoverOne C] [IsCoverSpace C] (s : Finset ι) (f : ι → C) : ∃ γ : C, ∀ i ∈ s, γ ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨𝟙ᶜ, fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩
  | insert i s _ ih =>
    obtain ⟨γ, hγ⟩ := ih
    refine ⟨f i ⊓ᶜ γ, fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · exact IsCoverSpace.meet_le_left _ _
    · exact (IsCoverSpace.meet_le_right _ _).trans (hγ j hjs)

/-- Tube-lemma cofinality: on compact spaces `X` and `Y`, every open cover of `X × Y` is refined
by a product cover `α ⊗ β` (, `AKM65` Theorem 3). -/
theorem isCofinalMap_openCoverProd [CompactSpace X] [CompactSpace Y] :
    IsCofinalMap (fun p : BinProdCover (OpenCoverSpace X) (OpenCoverSpace Y) ↦
      openCoverProd p.fst p.snd) := by
  classical
  intro γ
  by_cases hX : IsEmpty X
  · let α : OpenCoverSpace X :=
      ⟨∅, Dynamics.isOpenCover_iff.mpr ⟨fun _ h ↦ False.elim h, fun x _ ↦ (hX.false x).elim⟩⟩
    exact ⟨⟨α, 𝟙ᶜ⟩, fun _ ⟨_, hU, _, _, _⟩ ↦ False.elim hU⟩
  by_cases hY : IsEmpty Y
  · let β : OpenCoverSpace Y :=
      ⟨∅, Dynamics.isOpenCover_iff.mpr ⟨fun _ h ↦ False.elim h, fun y _ ↦ (hY.false y).elim⟩⟩
    exact ⟨⟨𝟙ᶜ, β⟩, fun _ ⟨_, _, _, hV, _⟩ ↦ False.elim hV⟩
  have hpoint : ∀ x : X, ∀ y : Y,
      ∃ (W : Set (X × Y)) (U : Set X) (V : Set Y),
        W ∈ γ.sets ∧ IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ U ×ˢ V ⊆ W := fun x y ↦
    let ⟨W, hW, hxy⟩ := γ.mem_sets_exists (x, y)
    let ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := isOpen_prod_iff.mp (γ.isOpen hW) x y hxy
    ⟨W, U, V, hW, hUo, hVo, hxU, hyV, hUV⟩
  choose W U V hW_mem hU_open hV_open hxU hyV hUV_sub using hpoint
  choose Fy hFy_cov using fun x : X ↦ isCompact_univ.elim_finite_subcover (fun y ↦ V x y)
    (fun y ↦ hV_open x y) (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hyV x y⟩)
  let Ux : X → Set X := fun x ↦ ⋂ y ∈ Fy x, U x y
  have hUx_open : ∀ x : X, IsOpen (Ux x) := fun x ↦ isOpen_biInter_finset fun y _ ↦ hU_open x y
  obtain ⟨Fx, hFx_cov⟩ := isCompact_univ.elim_finite_subcover Ux hUx_open
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Set.mem_iInter₂.mpr fun y _ ↦ hxU x y⟩)
  let α : OpenCoverSpace X :=
    ⟨{A | ∃ x ∈ Fx, A = Ux x}, Dynamics.isOpenCover_iff.mpr
      ⟨fun _ ⟨x, _, hA⟩ ↦ hA ▸ hUx_open x, fun x _ ↦
        let ⟨x₀, hx₀, hxx₀⟩ := Set.mem_iUnion₂.mp (hFx_cov (Set.mem_univ x))
        Set.mem_sUnion.mpr ⟨Ux x₀, ⟨x₀, hx₀, rfl⟩, hxx₀⟩⟩⟩
  let βSlice : X → OpenCoverSpace Y := fun x ↦
    ⟨{B | ∃ y ∈ Fy x, B = V x y}, Dynamics.isOpenCover_iff.mpr
      ⟨fun _ ⟨y, _, hB⟩ ↦ hB ▸ hV_open x y, fun y _ ↦
        let ⟨y₀, hy₀, hyy₀⟩ := Set.mem_iUnion₂.mp (hFy_cov x (Set.mem_univ y))
        Set.mem_sUnion.mpr ⟨V x y₀, ⟨y₀, hy₀, rfl⟩, hyy₀⟩⟩⟩
  obtain ⟨β, hβ_ref⟩ := exists_common_refinement_finset Fx βSlice
  refine ⟨⟨α, β⟩, ?_⟩
  rintro _ ⟨_, ⟨x, hxFx, rfl⟩, B, hB, rfl⟩
  obtain ⟨_, ⟨y, hyFy, rfl⟩, hBV⟩ := hβ_ref x hxFx B hB
  exact ⟨W x y, hW_mem x y,
    (Set.prod_mono (Set.biInter_subset_of_mem hyFy) hBV).trans (hUV_sub x y)⟩

/-- Product inequality for topological entropy on compact spaces (,
`AKM65` Theorem 3). -/
theorem topEntropy_prodMap_le [CompactSpace X] [CompactSpace Y] {T : X → X} (hT : Continuous T)
    {S : Y → Y} (hS : Continuous S) :
    topEntropy (hT.prodMap hS) ≤ topEntropy hT + topEntropy hS := by
  rw [← abstractEntropy_topPullback_eq (hT.prodMap hS), ← abstractEntropy_topPullback_eq hT,
    ← abstractEntropy_topPullback_eq hS]
  exact (abstractEntropy_le_of_isLowerConnection isCofinalMap_openCoverProd
    (isLowerConnection_openCoverProd hT hS) (monotone_topPullback _ _)).trans_eq
    (abstractEntropy_binProdCover_add_map_eq
      (isLowerMorphism_topPullback T hT).toIsLowerMap
      (isLowerMorphism_topPullback S hS).toIsLowerMap)

end BinaryProducts

section ArbitraryProducts
variable {ι : Type*} {X : ι → Type*}

/-- Coordinatewise product map `(x_i) ↦ (T_i x_i)` on `∀ i, X i`. -/
def piMap (T : ∀ i : ι, X i → X i) (x : ∀ i : ι, X i) (i : ι) : X i := T i (x i)
@[simp, grind =] theorem piMap_apply (T : ∀ i : ι, X i → X i) (x : ∀ i : ι, X i) (i : ι) :
    piMap T x i = T i (x i) := by rfl

variable [∀ i, TopologicalSpace (X i)]

theorem continuous_piMap {T : ∀ i : ι, X i → X i} (hT : ∀ i, Continuous (T i)) :
    Continuous (piMap T) := continuous_pi fun i ↦ (hT i).comp (continuous_apply i)

/-- Cylinder product open cover $\bigotimes_{i \in \iota} \alpha_i$ on `∀ i, X i`
(Remark following ). -/
def openCoverPi (α : CoprodCover (fun i : ι ↦ OpenCoverSpace (X i))) :
    OpenCoverSpace (∀ i : ι, X i) :=
  ⟨{W | ∃ U : ∀ i : ι, Set (X i), (∀ i, U i ∈ (α.val i).sets) ∧ W = Set.univ.pi U},
    Dynamics.isOpenCover_iff.mpr
      ⟨fun _ ⟨U, hU, hW⟩ ↦ by
         have hpi : Set.univ.pi U = ({i : ι | α.val i ≠ 𝟙ᶜ}).pi U := by
           ext x; simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_ofPred_eq]
           refine ⟨fun hx i _ ↦ hx i, fun hx i ↦ ?_⟩
           by_cases hi : α.val i = 𝟙ᶜ
           · have hUi : U i = Set.univ := by simpa [hi] using hU i
             rw [hUi]; trivial
           · exact hx i hi
         rw [hW, hpi]
         exact isOpen_set_pi α.finite_support fun i _ ↦ (α.val i).isOpen (hU i),
       fun x _ ↦ by
         choose U hU hxU using fun i ↦ (α.val i).mem_sets_exists (x i)
         exact Set.mem_sUnion.mpr ⟨Set.univ.pi U, ⟨U, hU, rfl⟩, fun i _ ↦ hxU i⟩⟩⟩
@[simp, grind =] theorem openCoverPi_sets (α : CoprodCover (fun i : ι ↦ OpenCoverSpace (X i))) :
    (openCoverPi α).sets =
      {W | ∃ U : ∀ i : ι, Set (X i), (∀ i, U i ∈ (α.val i).sets) ∧ W = Set.univ.pi U} := by rfl
theorem mem_openCoverPi_iff {α : CoprodCover (fun i : ι ↦ OpenCoverSpace (X i))}
    {W : Set (∀ i : ι, X i)} :
    W ∈ (openCoverPi α).sets ↔
      ∃ U : ∀ i : ι, Set (X i), (∀ i, U i ∈ (α.val i).sets) ∧ W = Set.univ.pi U := by rfl
@[simp] theorem openCoverPi_one :
    openCoverPi (𝟙ᶜ : CoprodCover (fun i : ι ↦ OpenCoverSpace (X i))) = 𝟙ᶜ := by
  ext W; simp only [openCoverPi_sets, openCoverSpace_one_sets, CoprodCover.one_val,
    Set.mem_singleton_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨U, hU, hW⟩ ↦ by rw [hW]; ext x; simp [hU],
    fun hW ↦ ⟨fun _ ↦ Set.univ, fun _ ↦ rfl, by rw [hW]; ext x; simp⟩⟩
theorem openCoverPi_single (i : ι) (β : OpenCoverSpace (X i)) :
    openCoverPi (CoprodCover.single (C := fun j ↦ OpenCoverSpace (X j)) i β) =
      topPullback (Function.eval i) (continuous_apply i) β := by
  classical
  ext W; simp only [openCoverPi_sets, topPullback_sets, Dynamics.mem_coverPreimage_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨U, hU, rfl⟩
    refine ⟨U i, by simpa using hU i, ?_⟩
    ext x; simp only [Set.mem_preimage, Function.eval, Set.mem_univ_pi]
    refine ⟨fun hx j ↦ ?_, fun hx ↦ hx i⟩
    by_cases hj : j = i
    · subst hj; exact hx
    · have hUj : U j = Set.univ := by simpa [CoprodCover.single_val_ne hj] using hU j
      rw [hUj]; trivial
  · rintro ⟨A, hA, rfl⟩
    refine ⟨fun j ↦ if hj : j = i then hj ▸ A else Set.univ, fun j ↦ ?_, ?_⟩
    · by_cases hj : j = i; · subst hj; simpa using hA
      · simp [hj, CoprodCover.single_val_ne hj]
    · ext x; simp only [Set.mem_preimage, Function.eval, Set.mem_univ_pi]
      refine ⟨fun hx j ↦ ?_, fun hx ↦ by simpa using hx i⟩
      by_cases hj : j = i; · subst hj; simpa using hx
      · simp [hj]
theorem openCoverPi_meet (α β : CoprodCover (fun i : ι ↦ OpenCoverSpace (X i))) :
    openCoverPi (α ⊓ᶜ β) = openCoverPi α ⊓ᶜ openCoverPi β := by
  ext W; simp only [openCoverPi_sets, openCoverSpace_meet_sets, CoprodCover.meet_val,
    Dynamics.mem_coverJoin_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨U, hU, rfl⟩; choose A hA B hB hAB using hU
    refine ⟨Set.univ.pi A, ⟨A, hA, rfl⟩, Set.univ.pi B, ⟨B, hB, rfl⟩, ?_⟩
    ext x; simp only [Set.mem_univ_pi, Set.mem_inter_iff, hAB]; exact forall_and
  · rintro ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, rfl⟩
    refine ⟨fun i ↦ A i ∩ B i, fun i ↦ ⟨A i, hA i, B i, hB i, rfl⟩, ?_⟩
    ext x; simp only [Set.mem_univ_pi, Set.mem_inter_iff]; exact forall_and.symm
theorem openCoverPi_mono : Monotone (openCoverPi (X := X)) := by
  rintro α β hαβ _ ⟨U, hU, rfl⟩
  choose V hV hUV using fun i ↦ hαβ i (U i) (hU i)
  exact ⟨Set.univ.pi V, ⟨V, hV, rfl⟩, fun x hx i _ ↦ hUV i (hx i trivial)⟩
theorem topPullback_piMap_openCoverPi {T : ∀ i : ι, X i → X i} (hT : ∀ i, Continuous (T i))
    (α : CoprodCover (fun i : ι ↦ OpenCoverSpace (X i))) :
    topPullback (piMap T) (continuous_piMap hT) (openCoverPi α) =
      openCoverPi (CoprodCover.map (fun i ↦ topPullback (T i) (hT i))
        (fun i ↦ isUnitalCoverMap_topPullback (T i) (hT i)) α) := by
  ext W; simp only [topPullback_sets, openCoverPi_sets, CoprodCover.map_val,
    Dynamics.mem_coverPreimage_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨U, hU, rfl⟩, rfl⟩
    exact ⟨fun i ↦ T i ⁻¹' U i, fun i ↦ ⟨U i, hU i, rfl⟩, by ext x; simp⟩
  · rintro ⟨V, hV, rfl⟩; choose U hU hUV using hV
    exact ⟨Set.univ.pi U, ⟨U, hU, rfl⟩, by ext x; simp [← hUV]⟩
theorem topCoverH_openCoverPi_le (α : CoprodCover (fun i : ι ↦ OpenCoverSpace (X i))) :
    topCoverH (openCoverPi α) ≤ coprodEntropy (fun i ↦ topCoverH (X := X i)) α := by
  classical
  have haux : ∀ (s : Finset ι) (γ : CoprodCover (fun i : ι ↦ OpenCoverSpace (X i))),
      (∀ i, γ.val i ≠ 𝟙ᶜ → i ∈ s) →
      topCoverH (openCoverPi γ) ≤ ∑ i ∈ s, topCoverH (γ.val i) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      intro γ hγ
      have h1 : γ = 𝟙ᶜ := CoprodCover.ext (funext fun i ↦ by_contra fun hne ↦
        Finset.notMem_empty i (hγ i hne))
      rw [h1, openCoverPi_one, topCoverH_one, Finset.sum_empty]
    | insert j s hjs ih =>
      intro γ hγ
      let γ' : CoprodCover (fun i : ι ↦ OpenCoverSpace (X i)) :=
        ⟨fun i ↦ if i = j then 𝟙ᶜ else γ.val i,
          γ.finite_support.subset fun i hi h1 ↦ hi (by simp [h1])⟩
      have hsplit : γ =
          CoprodCover.single (C := fun i ↦ OpenCoverSpace (X i)) j (γ.val j) ⊓ᶜ γ' :=
        CoprodCover.ext (funext fun i ↦ by
          rw [CoprodCover.meet_val]
          by_cases hij : i = j
          · subst hij; simp [γ', openCoverSpace_meet_one]
          · simp [γ', hij, CoprodCover.single_val_ne hij, openCoverSpace_one_meet])
      have hγ'_supp : ∀ i, γ'.val i ≠ 𝟙ᶜ → i ∈ s := fun i hi ↦ by
        have hij : i ≠ j := fun h ↦ hi (by simp [γ', h])
        exact (Finset.mem_insert.mp (hγ i (by simpa [γ', hij] using hi))).resolve_left hij
      have hsum : ∑ i ∈ s, topCoverH (γ'.val i) = ∑ i ∈ s, topCoverH (γ.val i) :=
        Finset.sum_congr rfl fun i hi ↦ by simp [γ', show i ≠ j from fun h ↦ hjs (h ▸ hi)]
      rw [Finset.sum_insert hjs, ← hsum]
      calc topCoverH (openCoverPi γ)
          = topCoverH (openCoverPi (CoprodCover.single j (γ.val j)) ⊓ᶜ openCoverPi γ') := by
            nth_rw 1 [hsplit]; rw [openCoverPi_meet]
        _ ≤ topCoverH (openCoverPi (CoprodCover.single j (γ.val j))) +
              topCoverH (openCoverPi γ') := IsEntropyFn.meet_add_le _ _
        _ = topCoverH (topPullback (Function.eval j) (continuous_apply j) (γ.val j)) +
              topCoverH (openCoverPi γ') := by rw [openCoverPi_single]
        _ ≤ topCoverH (γ.val j) + ∑ i ∈ s, topCoverH (γ'.val i) :=
            add_le_add ((isLowerMorphism_topPullback _ _).2.2 (γ.val j)) (ih γ' hγ'_supp)
  rw [coprodEntropy_eq_finset_sum (fun _ ↦ topCoverH_one) α
    (F := α.finite_support.toFinset) fun i hi ↦ α.finite_support.mem_toFinset.mpr hi]
  exact haux α.finite_support.toFinset α fun i hi ↦ α.finite_support.mem_toFinset.mpr hi
theorem isLowerMorphism_openCoverPi :
    IsLowerMorphism (coprodEntropy fun i ↦ topCoverH (X := X i)) topCoverH
      (openCoverPi (X := X)) :=
  ⟨openCoverPi_mono, fun α β ↦ (openCoverPi_meet α β) ▸ coverEquiv_rfl, topCoverH_openCoverPi_le⟩
theorem isLowerConnection_openCoverPi {T : ∀ i : ι, X i → X i} (hT : ∀ i, Continuous (T i)) :
    IsLowerConnection (coprodEntropy fun i ↦ topCoverH (X := X i)) topCoverH
      (CoprodCover.map (fun i ↦ topPullback (T i) (hT i))
        (fun i ↦ isUnitalCoverMap_topPullback (T i) (hT i)))
      (topPullback (piMap T) (continuous_piMap hT)) (openCoverPi (X := X)) :=
  ⟨isLowerMorphism_openCoverPi.toIsLowerMap, fun α ↦ (topPullback_piMap_openCoverPi hT α).ge⟩

private lemma exists_finset_pi_openCover_refinement [∀ i, CompactSpace (X i)] (F : Finset ι)
    (δ : OpenCoverSpace (∀ i : F, X i)) :
    ∃ αF : ∀ i : F, OpenCoverSpace (X i),
      Dynamics.IsCoverRefinement
        {W | ∃ U : ∀ i : F, Set (X i), (∀ i, U i ∈ (αF i).sets) ∧ W = Set.univ.pi U} δ.sets := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨fun i ↦ False.elim (Finset.notMem_empty i.1 i.2), fun _ _ ↦ ?_⟩
    let x₀ : ∀ i : (∅ : Finset ι), X i := fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)
    obtain ⟨V, hV, hx₀V⟩ := δ.mem_sets_exists x₀
    exact ⟨V, hV, fun x _ ↦
      (funext fun i ↦ False.elim (Finset.notMem_empty i.1 i.2) : x = x₀) ▸ hx₀V⟩
  | insert j s hjs ih =>
    let t : Finset ι := insert j s
    let e : (∀ i : t, X i) ≃ₜ X j × (∀ i : s, X i) :=
      { toFun := fun x ↦ (x ⟨j, Finset.mem_insert_self j s⟩,
          fun i ↦ x ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        invFun := fun p i ↦ if hi : i.1 = j then hi ▸ p.1
          else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hi⟩
        left_inv := fun x ↦ by
          ext ⟨i, hi⟩; by_cases hij : i = j; · subst hij; simp
          · simp [hij]
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (by
          ext ⟨i, hi⟩; simp [show i ≠ j from fun h ↦ hjs (h ▸ hi)])
        continuous_toFun :=
          (continuous_apply _).prodMk (continuous_pi fun _ ↦ continuous_apply _)
        continuous_invFun := continuous_pi fun ⟨i, hi⟩ ↦ by
          by_cases hij : i = j
          · subst hij; simpa using continuous_fst
          · have hc : Continuous (fun p : X j × (∀ k : s, X k) ↦
                p.2 ⟨i, (Finset.mem_insert.mp hi).resolve_left hij⟩) :=
              (continuous_apply _).comp continuous_snd
            simpa [hij] using hc }
    obtain ⟨⟨αj, δs⟩, hprod⟩ := isCofinalMap_openCoverProd (topPullback e.symm e.symm.continuous δ)
    obtain ⟨αs, hαs⟩ := ih δs
    let αF : ∀ i : t, OpenCoverSpace (X i) := fun i ↦
      if hi : i.1 = j then hi ▸ αj else αs ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hi⟩
    refine ⟨αF, ?_⟩
    rintro _ ⟨U, hU, rfl⟩
    let Us : ∀ i : s, Set (X i) := fun i ↦ U ⟨i.1, Finset.mem_insert_of_mem i.2⟩
    have hUs : ∀ i : s, Us i ∈ (αs i).sets := fun i ↦ by
      simpa [αF, Us, show i.1 ≠ j from fun h ↦ hjs (h ▸ i.2)] using
        hU ⟨i.1, Finset.mem_insert_of_mem i.2⟩
    obtain ⟨B, hBδs, hUsB⟩ := hαs (Set.univ.pi Us) ⟨Us, hUs, rfl⟩
    obtain ⟨_, ⟨D, hDδ, rfl⟩, hsub⟩ := hprod (U ⟨j, Finset.mem_insert_self j s⟩ ×ˢ B)
      ⟨U ⟨j, Finset.mem_insert_self j s⟩, by simpa [αF] using hU ⟨j, Finset.mem_insert_self j s⟩,
        B, hBδs, rfl⟩
    refine ⟨D, hDδ, fun x hx ↦ ?_⟩
    have hmem : e.symm (e x) ∈ D := hsub ⟨hx ⟨j, Finset.mem_insert_self j s⟩ trivial,
      hUsB fun i _ ↦ hx ⟨i.1, Finset.mem_insert_of_mem i.2⟩ trivial⟩
    rwa [e.symm_apply_apply] at hmem

/-- Tychonoff cofinality: on any product of compact spaces, cylinder product open covers are
cofinal (Remark following ). -/
theorem isCofinalMap_openCoverPi [∀ i, CompactSpace (X i)] :
    IsCofinalMap (openCoverPi (X := X)) := by
  classical
  intro γ
  by_cases hempty : ∃ i₀ : ι, IsEmpty (X i₀)
  · obtain ⟨i₀, hi₀⟩ := hempty
    let α₀ : OpenCoverSpace (X i₀) :=
      ⟨∅, Dynamics.isOpenCover_iff.mpr ⟨fun _ h ↦ False.elim h, fun x _ ↦ (hi₀.false x).elim⟩⟩
    exact ⟨CoprodCover.single (C := fun i ↦ OpenCoverSpace (X i)) i₀ α₀, fun _ ⟨U, hU, _⟩ ↦
      False.elim (by simpa [α₀] using hU i₀)⟩
  have hne : ∀ i : ι, Nonempty (X i) := fun i ↦ not_isEmpty_iff.mp fun hi ↦ hempty ⟨i, hi⟩
  have hcyl : ∀ x : ∀ i, X i,
      ∃ (W : Set (∀ i, X i)) (I : Finset ι) (u : ∀ i, Set (X i)),
        W ∈ γ.sets ∧ (∀ i ∈ I, IsOpen (u i) ∧ x i ∈ u i) ∧ (I : Set ι).pi u ⊆ W := fun x ↦ by
    obtain ⟨W, hW, hxW⟩ := γ.mem_sets_exists x
    obtain ⟨I, u, hu, hs⟩ := isOpen_pi_iff.mp (γ.isOpen hW) x hxW
    exact ⟨W, I, u, hW, hu, hs⟩
  choose W I u hW_mem hu_prop hsub using hcyl
  let B : (∀ i, X i) → Set (∀ i, X i) := fun x ↦ (I x : Set ι).pi (u x)
  obtain ⟨S, hS_cov⟩ := isCompact_univ.elim_finite_subcover B
    (fun x ↦ isOpen_set_pi (I x).finite_toSet fun i hi ↦ (hu_prop x i hi).1)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, fun i hi ↦ (hu_prop x i hi).2⟩)
  let F : Finset ι := S.biUnion I
  let projF : (∀ i, X i) → (∀ i : F, X i) := fun x i ↦ x i.1
  let B' : (∀ i, X i) → Set (∀ i : F, X i) := fun x ↦ {y | ∀ i : F, i.1 ∈ I x → y i ∈ u x i.1}
  have hB'_open : ∀ x ∈ S, IsOpen (B' x) := fun x _ ↦ by
    have heq : B' x = ⋂ i : {i : F // i.1 ∈ I x}, Function.eval i.1 ⁻¹' u x i.1.1 := by
      ext y; simp [B']
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦ (hu_prop x i.1.1 i.2).1.preimage (continuous_apply i.1)
  have hB'_pre : ∀ x ∈ S, projF ⁻¹' B' x = B x := fun x hxS ↦ by
    ext z; simp only [Set.mem_preimage, B', B, projF, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe]
    exact ⟨fun hz i hi ↦ hz ⟨i, Finset.mem_biUnion.mpr ⟨x, hxS, hi⟩⟩ hi, fun hz i hi ↦ hz i.1 hi⟩
  let δ : OpenCoverSpace (∀ i : F, X i) :=
    ⟨{D | ∃ x ∈ S, D = B' x}, Dynamics.isOpenCover_iff.mpr
      ⟨fun _ ⟨x, hxS, hD⟩ ↦ hD ▸ hB'_open x hxS, fun y _ ↦ by
        let z : ∀ i, X i := fun i ↦ if hi : i ∈ F then y ⟨i, hi⟩ else Classical.choice (hne i)
        obtain ⟨x, hxS, hzB⟩ := Set.mem_iUnion₂.mp (hS_cov (Set.mem_univ z))
        refine Set.mem_sUnion.mpr ⟨B' x, ⟨x, hxS, rfl⟩, fun i hi ↦ ?_⟩
        have hzi : z i.1 = y i := by simp [z, i.2]
        rw [← hzi]; exact hzB i.1 hi⟩⟩
  obtain ⟨αF, hαF⟩ := exists_finset_pi_openCover_refinement F δ
  let α : CoprodCover (fun i : ι ↦ OpenCoverSpace (X i)) :=
    ⟨fun i ↦ if hi : i ∈ F then αF ⟨i, hi⟩ else 𝟙ᶜ,
      F.finite_toSet.subset fun i hi ↦ by
        by_contra hni; exact hi (by simp [Finset.mem_coe.not.mp hni])⟩
  refine ⟨α, ?_⟩
  rintro _ ⟨U, hU, rfl⟩
  let UF : ∀ i : F, Set (X i) := fun i ↦ U i.1
  obtain ⟨_, ⟨x, hxS, rfl⟩, hUF_sub⟩ := hαF (Set.univ.pi UF)
    ⟨UF, fun i ↦ by simpa [α, UF, i.2] using hU i.1, rfl⟩
  refine ⟨W x, hW_mem x, fun z hz ↦ ?_⟩
  have hz' : z ∈ projF ⁻¹' B' x := hUF_sub fun i _ ↦ hz i.1 trivial
  rw [hB'_pre x hxS] at hz'
  exact hsub x hz'

/-- Product inequality for arbitrary products of compact dynamical systems
(Remark following ). -/
theorem topEntropy_piMap_le [∀ i, CompactSpace (X i)] {T : ∀ i : ι, X i → X i}
    (hT : ∀ i, Continuous (T i)) :
    topEntropy (continuous_piMap hT) ≤ ∑' i : ι, topEntropy (hT i) := by
  rw [← abstractEntropy_topPullback_eq]
  refine (abstractEntropy_le_of_isLowerConnection isCofinalMap_openCoverPi
    (isLowerConnection_openCoverPi hT) (monotone_topPullback _ _)).trans_eq ?_
  rw [abstractEntropy_coprodCover_map_eq (fun _ ↦ isUnitalEntropyFn_topCoverH)
    (fun i ↦ isUnitalCoverMap_topPullback (T i) (hT i))
    (fun i ↦ (isLowerMorphism_topPullback (T i) (hT i)).toIsLowerMap)]
  exact tsum_congr fun i ↦ abstractEntropy_topPullback_eq (hT i)

end ArbitraryProducts
end ProductEntropy

/-! ### Quotients, Extension Closed Subspaces, and Finite Unions -/

section QuotientsExtensionClosedAndUnions
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Entropy of a continuous factor is bounded above by that of the extension
(, `AKM65` Theorem 5). -/
theorem topEntropy_le_of_semiconj_surjective {π : X → Y} (hπ : Continuous π)
    (hsurj : Function.Surjective π) {T : X → X} (hT : Continuous T) {S : Y → Y} (hS : Continuous S)
    (hconj : Function.Semiconj π T S) : topEntropy hS ≤ topEntropy hT := by
  have hconn : IsConnection topCoverH topCoverH (topPullback S hS) (topPullback T hT)
      (topPullback π hπ) := by
    refine ⟨isEntropyHom_topPullback_of_surjective hπ hsurj, fun α ↦ ?_⟩
    have hfun : S ∘ π = π ∘ T := funext fun x ↦ (hconj x).symm
    rw [← topPullback_comp _ _ _ _ α, ← topPullback_comp _ _ _ _ α,
      topPullback_congr (hS.comp hπ) (hπ.comp hT) hfun α]
  rw [← abstractEntropy_topPullback_eq hS, ← abstractEntropy_topPullback_eq hT]
  exact abstractEntropy_le_of_isUpperConnection
    (isConnection_iff_lower_and_upper.mp hconn).2 (monotone_topPullback T hT)

/-- Topologically conjugate systems have equal topological entropy. -/
theorem topEntropy_eq_of_semiconj_homeomorph (e : X ≃ₜ Y) {T : X → X} (hT : Continuous T)
    {S : Y → Y} (hS : Continuous S) (hconj : Function.Semiconj e T S) :
    topEntropy hS = topEntropy hT :=
  le_antisymm (topEntropy_le_of_semiconj_surjective e.continuous e.surjective hT hS hconj)
    (topEntropy_le_of_semiconj_surjective e.symm.continuous e.symm.surjective hS hT fun y ↦
      e.injective (by rw [e.apply_symm_apply, hconj, e.apply_symm_apply]))

/-- Trace $Y \wedge \alpha$ of an open cover $\alpha$ on a subspace $Y \subseteq X$
(, L1256). -/
def openCoverTrace (Y : Set X) (α : OpenCoverSpace X) : OpenCoverSpace Y :=
  topPullback (Subtype.val : Y → X) continuous_subtype_val α
theorem openCoverTrace_def (Y : Set X) (α : OpenCoverSpace X) :
    openCoverTrace Y α = topPullback (Subtype.val : Y → X) continuous_subtype_val α := by rfl
@[simp, grind =] theorem openCoverTrace_sets (Y : Set X) (α : OpenCoverSpace X) :
    (openCoverTrace Y α).sets = Dynamics.coverPreimage (Subtype.val : Y → X) α.sets := by rfl
@[simp] theorem openCoverTrace_one (Y : Set X) : openCoverTrace Y 𝟙ᶜ = 𝟙ᶜ := topPullback_one _ _
@[simp] theorem openCoverTrace_meet (Y : Set X) (α β : OpenCoverSpace X) :
    openCoverTrace Y (α ⊓ᶜ β) = openCoverTrace Y α ⊓ᶜ openCoverTrace Y β :=
  topPullback_meet _ _ α β
theorem monotone_openCoverTrace (Y : Set X) : Monotone (openCoverTrace Y) :=
  monotone_topPullback (Subtype.val : Y → X) continuous_subtype_val
theorem isLowerMorphism_openCoverTrace (Y : Set X) :
    IsLowerMorphism topCoverH topCoverH (openCoverTrace Y) :=
  isLowerMorphism_topPullback (Subtype.val : Y → X) continuous_subtype_val
theorem topCoverCard_openCoverTrace (Y : Set X) (α : OpenCoverSpace X) :
    topCoverCard (openCoverTrace Y α) = Dynamics.subcoverMincard Y α.sets := by
  rw [topCoverCard_def, openCoverTrace_sets, Dynamics.subcoverMincard_coverPreimage,
    Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq]

/-- A subspace $Y \subseteq X$ is extension closed (Harris 1972, §1) iff every nonempty open cover
$\beta$ of $Y$ is the trace $Y \wedge \alpha$ of some open cover $\alpha$ of $X$. -/
def IsExtensionClosed (Y : Set X) : Prop :=
  ∀ β : OpenCoverSpace Y, β.sets.Nonempty → ∃ α : OpenCoverSpace X, openCoverTrace Y α = β
theorem isExtensionClosed_def (Y : Set X) :
    IsExtensionClosed Y =
      ∀ β : OpenCoverSpace Y, β.sets.Nonempty → ∃ α : OpenCoverSpace X, openCoverTrace Y α = β :=
  by rfl
theorem isExtensionClosed_iff {Y : Set X} :
    IsExtensionClosed Y ↔
      ∀ β : OpenCoverSpace Y, β.sets.Nonempty → ∃ α : OpenCoverSpace X, openCoverTrace Y α = β :=
  by rfl

/-- Every closed subspace is extension closed (Harris 1972, §1). -/
theorem IsClosed.isExtensionClosed {Y : Set X} (hY : IsClosed Y) : IsExtensionClosed Y := by
  classical
  intro β hβne
  choose! u hu_open hu_eq using fun V (hV : V ∈ β.sets) ↦ isOpen_induced_iff.mp (β.isOpen hV)
  let α : OpenCoverSpace X :=
    ⟨{W | ∃ V ∈ β.sets, W = u V ∪ Yᶜ}, Dynamics.isOpenCover_iff.mpr
      ⟨fun _ ⟨V, hV, hW⟩ ↦ hW ▸ (hu_open V hV).union hY.isOpen_compl, fun x _ ↦ by
        by_cases hx : x ∈ Y
        · obtain ⟨V, hV, hxV⟩ := β.mem_sets_exists ⟨x, hx⟩
          have hxu : x ∈ u V := by
            change (⟨x, hx⟩ : Y) ∈ (Subtype.val : Y → X) ⁻¹' u V; rwa [hu_eq V hV]
          exact Set.mem_sUnion.mpr ⟨u V ∪ Yᶜ, ⟨V, hV, rfl⟩, Or.inl hxu⟩
        · obtain ⟨V₀, hV₀⟩ := hβne
          exact Set.mem_sUnion.mpr ⟨u V₀ ∪ Yᶜ, ⟨V₀, hV₀, rfl⟩, Or.inr hx⟩⟩⟩
  refine ⟨α, ?_⟩
  ext V; simp only [openCoverTrace_sets, Dynamics.mem_coverPreimage_iff, α, Set.mem_ofPred_eq]
  have hpre : ∀ V' ∈ β.sets, (Subtype.val : Y → X) ⁻¹' (u V' ∪ Yᶜ) = V' := fun V' hV' ↦ by
    ext ⟨y, hy⟩
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_compl_iff, hy, not_true_eq_false, or_false]
    exact Set.ext_iff.mp (hu_eq V' hV') ⟨y, hy⟩
  exact ⟨fun ⟨_, ⟨V', hV', hW⟩, hEq⟩ ↦ hEq ▸ hW ▸ (hpre V' hV').symm ▸ hV',
    fun hV ↦ ⟨u V ∪ Yᶜ, ⟨V, hV, rfl⟩, hpre V hV⟩⟩

/-- In a Hausdorff space, every extension closed subspace is closed (Harris 1972, §1). -/
theorem IsExtensionClosed.isClosed [T2Space X] {Y : Set X} (hY : IsExtensionClosed Y) :
    IsClosed Y := by
  rw [← closure_subset_iff_isClosed]
  intro x hx_cl; by_contra hxY
  have hYne : Y.Nonempty := by_contra fun h ↦ by
    rw [Set.not_nonempty_iff_eq_empty.mp h, closure_empty] at hx_cl; exact hx_cl
  choose U V hUo hVo hyU hxV hdisj using
    fun y : Y ↦ t2_separation (show y.1 ≠ x from fun hxy ↦ hxY (hxy ▸ y.2))
  let β : OpenCoverSpace Y :=
    ⟨Set.range (fun y : Y ↦ (Subtype.val : Y → X) ⁻¹' U y), Dynamics.isOpenCover_iff.mpr
      ⟨fun _ ⟨y, hy⟩ ↦ hy ▸ (hUo y).preimage continuous_subtype_val, fun y _ ↦
        Set.mem_sUnion.mpr ⟨(Subtype.val : Y → X) ⁻¹' U y, ⟨y, rfl⟩, hyU y⟩⟩⟩
  obtain ⟨y₀, hy₀⟩ := hYne
  obtain ⟨α, hα⟩ := hY β ⟨(Subtype.val : Y → X) ⁻¹' U ⟨y₀, hy₀⟩, ⟨⟨y₀, hy₀⟩, rfl⟩⟩
  obtain ⟨W, hW, hxW⟩ := α.mem_sets_exists x
  have hWtrace : (Subtype.val : Y → X) ⁻¹' W ∈ β.sets := by
    rw [← hα, openCoverTrace_sets]; exact ⟨W, hW, rfl⟩
  obtain ⟨y, hy_eq⟩ := hWtrace
  obtain ⟨z, ⟨hzW, hzV⟩, hzY⟩ :=
    mem_closure_iff.mp hx_cl (W ∩ V y) ((α.isOpen hW).inter (hVo y)) ⟨hxW, hxV y⟩
  have hzU : z ∈ U y := by
    have : (⟨z, hzY⟩ : Y) ∈ (Subtype.val : Y → X) ⁻¹' W := hzW
    rwa [← hy_eq] at this
  exact Set.disjoint_left.mp (hdisj y) hzU hzV

/-- In a Hausdorff space, extension closedness coincides with closedness (Harris 1972, §1). -/
theorem isExtensionClosed_iff_isClosed [T2Space X] {Y : Set X} :
    IsExtensionClosed Y ↔ IsClosed Y :=
  ⟨IsExtensionClosed.isClosed, IsClosed.isExtensionClosed⟩
theorem IsExtensionClosed.surjective_openCoverTrace {Y : Set X} (hY : IsExtensionClosed Y)
    (hYne : Y.Nonempty) : Function.Surjective (openCoverTrace Y) := fun β ↦
  let _ : Nonempty Y := hYne.to_subtype; hY β β.sets_nonempty
theorem IsExtensionClosed.isCofinalMap_openCoverTrace {Y : Set X} (hY : IsExtensionClosed Y)
    (hYne : Y.Nonempty) : IsCofinalMap (openCoverTrace Y) :=
  isCofinalMap_of_surjective (hY.surjective_openCoverTrace hYne)

/-- Restriction to an invariant extension closed subspace cannot increase topological entropy. -/
theorem topEntropy_restrict_le_of_isExtensionClosed {T : X → X} (hT : Continuous T) {Y : Set X}
    (hY : IsExtensionClosed Y) (hTY : Set.MapsTo T Y Y) :
    topEntropy (hT.restrict hTY) ≤ topEntropy hT := by
  rcases Y.eq_empty_or_nonempty with rfl | hYne
  · have _ : IsEmpty (∅ : Set X) := Set.isEmpty_coe_sort.mpr rfl
    rw [topEntropy_empty]; exact bot_le
  · have hconn : IsLowerConnection topCoverH topCoverH (topPullback T hT)
        (topPullback (hTY.restrict T Y Y) (hT.restrict hTY)) (openCoverTrace Y) :=
      ⟨(isLowerMorphism_openCoverTrace Y).toIsLowerMap, fun α ↦ by
        rw [openCoverTrace_def, openCoverTrace_def, ← topPullback_comp, ← topPullback_comp]
        exact (topPullback_congr _ _ rfl α).le⟩
    rw [← abstractEntropy_topPullback_eq (hT.restrict hTY), ← abstractEntropy_topPullback_eq hT]
    exact abstractEntropy_le_of_isLowerConnection (hY.isCofinalMap_openCoverTrace hYne) hconn
      (monotone_topPullback _ _)

omit [TopologicalSpace X] in
private lemma subcoverMincard_univ_le_add_of_union {X₁ X₂ : Set X} (hcov : X₁ ∪ X₂ = Set.univ)
    (C : Set (Set X)) :
    Dynamics.subcoverMincard Set.univ C ≤
      Dynamics.subcoverMincard X₁ C + Dynamics.subcoverMincard X₂ C := by
  classical
  rcases eq_top_or_lt_top (Dynamics.subcoverMincard X₁ C) with h1 | h1; · simp [h1]
  rcases eq_top_or_lt_top (Dynamics.subcoverMincard X₂ C) with h2 | h2; · simp [h2]
  obtain ⟨G₁, hG₁_sub, hG₁_cov, hG₁_card⟩ := (Dynamics.subcoverMincard_finite_iff X₁ C).mp h1
  obtain ⟨G₂, hG₂_sub, hG₂_cov, hG₂_card⟩ := (Dynamics.subcoverMincard_finite_iff X₂ C).mp h2
  have hsub : ((G₁ ∪ G₂ : Finset (Set X)) : Set (Set X)) ⊆ C := by
    rw [Finset.coe_union]; exact Set.union_subset hG₁_sub hG₂_sub
  have hGcov : Set.univ ⊆ ⋃ A ∈ G₁ ∪ G₂, A := by
    rw [← hcov]; rintro x (hx₁ | hx₂)
    · obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (hG₁_cov hx₁)
      exact Set.mem_iUnion₂.mpr ⟨A, Finset.mem_union_left _ hA, hxA⟩
    · obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (hG₂_cov hx₂)
      exact Set.mem_iUnion₂.mpr ⟨A, Finset.mem_union_right _ hA, hxA⟩
  calc Dynamics.subcoverMincard Set.univ C
      ≤ ((G₁ ∪ G₂).card : ℕ∞) := Dynamics.subcoverMincard_le_card hsub hGcov
    _ ≤ ((G₁.card + G₂.card : ℕ) : ℕ∞) := WithTop.coe_le_coe.mpr (Finset.card_union_le G₁ G₂)
    _ = Dynamics.subcoverMincard X₁ C + Dynamics.subcoverMincard X₂ C := by
        rw [Nat.cast_add, hG₁_card, hG₂_card]

/-- Finite union formula for topological entropy on invariant extension closed subspaces
(, extending `AKM65` Theorem 4). -/
theorem topEntropy_union_eq {T : X → X} (hT : Continuous T) {X₁ X₂ : Set X}
    (h₁ : IsExtensionClosed X₁) (h₂ : IsExtensionClosed X₂) (hcov : X₁ ∪ X₂ = Set.univ)
    (hT₁ : Set.MapsTo T X₁ X₁) (hT₂ : Set.MapsTo T X₂ X₂) :
    topEntropy hT = max (topEntropy (hT.restrict hT₁)) (topEntropy (hT.restrict hT₂)) := by
  refine le_antisymm ?_
    (max_le (topEntropy_restrict_le_of_isExtensionClosed hT h₁ hT₁)
      (topEntropy_restrict_le_of_isExtensionClosed hT h₂ hT₂))
  let μ : OpenCoverSpace X → BinProdCover (OpenCoverSpace X₁) (OpenCoverSpace X₂) :=
    fun α ↦ ⟨openCoverTrace X₁ α, openCoverTrace X₂ α⟩
  have hμ_upper : IsUpperConnection topCoverH
      (fProdEntropy extLogSumExp (topCoverH (X := X₁)) (topCoverH (X := X₂)))
      (topPullback T hT)
      (BinProdCover.map (topPullback (hT₁.restrict T X₁ X₁) (hT.restrict hT₁))
        (topPullback (hT₂.restrict T X₂ X₂) (hT.restrict hT₂))) μ := by
    refine ⟨⟨fun _ _ hαβ ↦ ⟨monotone_openCoverTrace X₁ hαβ, monotone_openCoverTrace X₂ hαβ⟩,
      fun α β ↦ (BinProdCover.ext (openCoverTrace_meet X₁ α β) (openCoverTrace_meet X₂ α β)).ge,
      fun α ↦ ?_⟩, fun α ↦ ?_⟩
    · rw [fProdEntropy_apply, topCoverH_def, topCoverH_def, topCoverH_def,
        topCoverCard_openCoverTrace, topCoverCard_openCoverTrace]
      exact (extLog_monotone (subcoverMincard_univ_le_add_of_union hcov α.sets)).trans
        (extLog_add_le_extLogSumExp _ _)
    · refine (BinProdCover.ext ?_ ?_).ge
      · simp only [μ, BinProdCover.map_fst]
        rw [openCoverTrace_def, openCoverTrace_def, ← topPullback_comp, ← topPullback_comp]
        exact topPullback_congr _ _ rfl α
      · simp only [μ, BinProdCover.map_snd]
        rw [openCoverTrace_def, openCoverTrace_def, ← topPullback_comp, ← topPullback_comp]
        exact topPullback_congr _ _ rfl α
  have _ : IsEntropyFn (fProdEntropy extLogSumExp (topCoverH (X := X₁)) (topCoverH (X := X₂))) :=
    isEntropyFn_fProdEntropy isEntropyCoupling_extLogSumExp
  rw [← abstractEntropy_topPullback_eq hT, ← abstractEntropy_topPullback_eq (hT.restrict hT₁),
    ← abstractEntropy_topPullback_eq (hT.restrict hT₂)]
  exact (abstractEntropy_le_of_isUpperConnection hμ_upper
    (BinProdCover.monotone_map (monotone_topPullback _ _) (monotone_topPullback _ _))).trans_eq
    (abstractEntropy_extLogSumExp_map (isLowerMorphism_topPullback _ _).toIsLowerMap
      (isLowerMorphism_topPullback _ _).toIsLowerMap)

/-- Classical closed-union specialization of `topEntropy_union_eq` (`AKM65` Theorem 4). -/
theorem topEntropy_union_eq_of_isClosed {T : X → X} (hT : Continuous T) {X₁ X₂ : Set X}
    (h₁ : IsClosed X₁) (h₂ : IsClosed X₂) (hcov : X₁ ∪ X₂ = Set.univ)
    (hT₁ : Set.MapsTo T X₁ X₁) (hT₂ : Set.MapsTo T X₂ X₂) :
    topEntropy hT = max (topEntropy (hT.restrict hT₁)) (topEntropy (hT.restrict hT₂)) :=
  topEntropy_union_eq hT (IsClosed.isExtensionClosed h₁) (IsClosed.isExtensionClosed h₂)
    hcov hT₁ hT₂

end QuotientsExtensionClosedAndUnions

/-! ### Directed Inverse Limits and Sharpness Counterexamples -/

section InverseLimitsAndCounterexamples

/-- Induced self-map on `Topology.DirectedInverseLimit P f` from a compatible family `T`. -/
def invLimMap {I : Type*} [Preorder I] {P : I → Type*}
    {f : ∀ ⦃i j : I⦄, i ≤ j → P j → P i} (T : ∀ i : I, P i → P i)
    (hT_compat : ∀ ⦃i j : I⦄ (hij : i ≤ j), Function.Semiconj (f hij) (T j) (T i))
    (x : Topology.DirectedInverseLimit P f) : Topology.DirectedInverseLimit P f :=
  ⟨fun i ↦ T i (x.1 i), fun ⦃_ _⦄ hij ↦ by rw [hT_compat hij (x.1 _), x.bond hij]⟩
theorem invLimMap_def {I : Type*} [Preorder I] {P : I → Type*}
    {f : ∀ ⦃i j : I⦄, i ≤ j → P j → P i} (T : ∀ i : I, P i → P i)
    (hT_compat : ∀ ⦃i j : I⦄ (hij : i ≤ j), Function.Semiconj (f hij) (T j) (T i)) :
    invLimMap T hT_compat = fun x ↦ ⟨fun i ↦ T i (x.1 i), fun ⦃_ _⦄ hij ↦ by
      rw [hT_compat hij (x.1 _), x.bond hij]⟩ := by rfl
@[simp, grind =] theorem invLimMap_apply {I : Type*} [Preorder I] {P : I → Type*}
    {f : ∀ ⦃i j : I⦄, i ≤ j → P j → P i} (T : ∀ i : I, P i → P i)
    (hT_compat : ∀ ⦃i j : I⦄ (hij : i ≤ j), Function.Semiconj (f hij) (T j) (T i))
    (x : Topology.DirectedInverseLimit P f) (i : I) :
    (invLimMap T hT_compat x : ∀ j, P j) i = T i (x.1 i) := by rfl
theorem invLimMap_proj {I : Type*} [Preorder I] {P : I → Type*}
    {f : ∀ ⦃i j : I⦄, i ≤ j → P j → P i} (T : ∀ i : I, P i → P i)
    (hT_compat : ∀ ⦃i j : I⦄ (hij : i ≤ j), Function.Semiconj (f hij) (T j) (T i))
    (i : I) (x : Topology.DirectedInverseLimit P f) :
    Topology.DirectedInverseLimit.proj i (invLimMap T hT_compat x) =
      T i (Topology.DirectedInverseLimit.proj i x) := by rfl
theorem semiconj_proj_invLimMap {I : Type*} [Preorder I] {P : I → Type*}
    {f : ∀ ⦃i j : I⦄, i ≤ j → P j → P i} (T : ∀ i : I, P i → P i)
    (hT_compat : ∀ ⦃i j : I⦄ (hij : i ≤ j), Function.Semiconj (f hij) (T j) (T i)) (i : I) :
    Function.Semiconj (Topology.DirectedInverseLimit.proj (P := P) (f := f) i)
      (invLimMap T hT_compat) (T i) := fun _ ↦ invLimMap_proj T hT_compat i _
theorem continuous_invLimMap {I : Type*} [Preorder I] {P : I → Type*}
    [∀ i, TopologicalSpace (P i)] {f : ∀ ⦃i j : I⦄, i ≤ j → P j → P i} {T : ∀ i : I, P i → P i}
    (hT_compat : ∀ ⦃i j : I⦄ (hij : i ≤ j), Function.Semiconj (f hij) (T j) (T i))
    (hT_cont : ∀ i : I, Continuous (T i)) : Continuous (invLimMap T hT_compat) :=
  Topology.DirectedInverseLimit.isInducing_val.continuous_iff.mpr
    (continuous_pi fun i ↦ (hT_cont i).comp (Topology.DirectedInverseLimit.continuous_proj i))

/-- Supremum formula for the topological entropy of a directed inverse limit of compact Hausdorff
dynamical systems with surjective bonding maps (repaired ,
`Goo71` Theorem 1). -/
theorem topEntropy_invLim_eq {I : Type*} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    {P : I → Type*} [∀ i, TopologicalSpace (P i)] [∀ i, CompactSpace (P i)] [∀ i, T2Space (P i)]
    {f : ∀ ⦃i j : I⦄, i ≤ j → P j → P i}
    (hf_comp : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : P k),
      f (hij.trans hjk) x = f hij (f hjk x))
    (hf_cont : ∀ ⦃i j : I⦄ (hij : i ≤ j), Continuous (f hij))
    (hf_surj : ∀ ⦃i j : I⦄ (hij : i ≤ j), Function.Surjective (f hij))
    {T : ∀ i : I, P i → P i}
    (hT_compat : ∀ ⦃i j : I⦄ (hij : i ≤ j), Function.Semiconj (f hij) (T j) (T i))
    (hT_cont : ∀ i : I, Continuous (T i)) :
    topEntropy (continuous_invLimMap hT_compat hT_cont) = ⨆ i : I, topEntropy (hT_cont i) := by
  let X := Topology.DirectedInverseLimit P f
  let φ : ∀ ⦃i j : I⦄, i ≤ j → OpenCoverSpace (P i) → OpenCoverSpace (P j) :=
    fun _ _ hij ↦ topPullback (f hij) (hf_cont hij)
  have hcoh : IsCoherentFamily φ := fun _ _ _ hij hjk α ↦ by
    dsimp only [φ]; rw [← topPullback_comp]
    exact topPullback_congr _ _ (funext fun x ↦ (hf_comp hij hjk x).symm) α
  have hstrict : IsStrictMeetFamily φ :=
    ⟨fun _ _ hij ↦ monotone_topPullback (f hij) (hf_cont hij),
     fun _ _ hij α β ↦ topPullback_meet (f hij) (hf_cont hij) α β⟩
  let D : StrictDirectedCoverFamily I (fun i ↦ OpenCoverSpace (P i)) := ⟨φ, hcoh, hstrict⟩
  have hh : ∀ ⦃i j : I⦄ (hij : i ≤ j) (α : OpenCoverSpace (P i)),
      topCoverH (D.map hij α) = topCoverH α := fun _ _ hij α ↦
    (isEntropyHom_topPullback_of_surjective (hf_cont hij) (hf_surj hij)).2.2 α
  let lam : ∀ i : I, OpenCoverSpace (P i) → OpenCoverSpace (P i) :=
    fun i ↦ topPullback (T i) (hT_cont i)
  have hcomp : IsCompatibleFamily D.map lam := isCompatibleFamily_iff.mpr fun _ _ hij α ↦ by
    dsimp only [D, φ, lam]; rw [← topPullback_comp, ← topPullback_comp]
    exact topPullback_congr _ _ (funext fun x ↦ (hT_compat hij x).symm) α
  let μStage : ∀ i : I, OpenCoverSpace (P i) → OpenCoverSpace X :=
    fun i ↦ topPullback (Topology.DirectedInverseLimit.proj i)
      (Topology.DirectedInverseLimit.continuous_proj i)
  have hμStage_compat : ∀ ⦃i j : I⦄ (hij : i ≤ j) (α : OpenCoverSpace (P i)),
      μStage j (D.map hij α) = μStage i α := fun _ _ hij α ↦ by
    dsimp only [μStage, D, φ]; rw [← topPullback_comp]
    exact topPullback_congr _ _ (funext fun x ↦ x.bond hij) α
  have hμStage_hom : ∀ i : I, IsEntropyHom topCoverH topCoverH (μStage i) := fun i ↦
    isEntropyHom_topPullback_of_surjective (Topology.DirectedInverseLimit.continuous_proj i)
      (Topology.DirectedInverseLimit.surjective_proj hf_comp hf_cont hf_surj i)
  let μ : StrictDirectLimit D → OpenCoverSpace X := fun x ↦
    Quot.lift (fun p : Σ i : I, OpenCoverSpace (P i) ↦ μStage p.1 p.2)
      (fun _ _ hrel ↦ by
        obtain ⟨_, hik, hjk, h⟩ := strictDirectLimitRel_iff.mp hrel
        rw [← hμStage_compat hik, ← hμStage_compat hjk, h]) x.toQuot
  have hμ_of (i : I) (α : OpenCoverSpace (P i)) :
      μ (StrictDirectLimit.of D i α) = μStage i α := by rw [StrictDirectLimit.of_def]
  have hμ_conn :
      IsConnection (strictDirectLimitEntropy D fun i ↦ topCoverH (X := P i)) topCoverH
        (StrictDirectLimit.map D lam)
        (topPullback (invLimMap T hT_compat) (continuous_invLimMap hT_compat hT_cont)) μ := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro x y hxy
      induction x using StrictDirectLimit.ind with | _ i α =>
      induction y using StrictDirectLimit.ind with | _ j β =>
      obtain ⟨k, hik, hjk, hle⟩ := StrictDirectLimit.of_le_of_iff.mp hxy
      rw [hμ_of, hμ_of, ← hμStage_compat hik, ← hμStage_compat hjk]
      exact (hμStage_hom k).1 hle
    · intro x y
      induction x using StrictDirectLimit.ind with | _ i α =>
      induction y using StrictDirectLimit.ind with | _ j β =>
      obtain ⟨k, hik, hjk⟩ := IsDirected.directed (r := (· ≤ ·)) i j
      rw [StrictDirectLimit.of_meet_of hik hjk, hμ_of, hμ_of, hμ_of,
        ← hμStage_compat hik, ← hμStage_compat hjk]
      exact (hμStage_hom k).2.1 _ _
    · exact StrictDirectLimit.ind fun i α ↦ by
        rw [hμ_of, strictDirectLimitEntropy_of hh, (hμStage_hom i).2.2 α]
    · exact StrictDirectLimit.ind fun i α ↦ by
        rw [StrictDirectLimit.map_of hcomp, hμ_of, hμ_of]
        have heq : μStage i (lam i α) =
            topPullback (invLimMap T hT_compat) (continuous_invLimMap hT_compat hT_cont)
              (μStage i α) := by
          dsimp only [μStage, lam]; rw [← topPullback_comp, ← topPullback_comp]
          have hfun : T i ∘ Topology.DirectedInverseLimit.proj (P := P) (f := f) i =
              Topology.DirectedInverseLimit.proj (P := P) (f := f) i ∘ invLimMap T hT_compat :=
            funext fun x ↦ (semiconj_proj_invLimMap T hT_compat i x).symm
          exact topPullback_congr _ _ hfun α
        rw [heq]
  have hμ_cof : IsCofinalMap μ := fun γ ↦ by
    obtain ⟨i, α_fin, hopen, hcov, href⟩ :=
      Topology.DirectedInverseLimit.exists_openCover_preimage_refinement_of_surjective
        hf_comp hf_cont hf_surj (fun U hU ↦ γ.isOpen hU) γ.sUnion_eq_univ
    let α : OpenCoverSpace (P i) :=
      ⟨(α_fin : Set (Set (P i))), Dynamics.isOpenCover_iff.mpr
        ⟨fun V hV ↦ hopen V (Finset.mem_coe.mp hV), by
          rw [Dynamics.isSetCover_iff, Set.sUnion_eq_biUnion]
          simpa only [Finset.mem_coe] using hcov.symm.subset⟩⟩
    refine ⟨StrictDirectLimit.of D i α, ?_⟩
    rw [hμ_of]; rintro _ ⟨V, hV, rfl⟩; exact href V (Finset.mem_coe.mp hV)
  rw [← abstractEntropy_topPullback_eq (continuous_invLimMap hT_compat hT_cont),
    (abstractEntropy_eq_of_isConnection hμ_cof hμ_conn (monotone_topPullback _ _)).symm,
    abstractEntropy_strictDirectLimit_map hh (fun i ↦ monotone_topPullback _ _) hcomp]
  exact iSup_congr fun i ↦ abstractEntropy_topPullback_eq (hT_cont i)

/-- Directed-limit convergence for topological entropy of a directed inverse limit of compact
Hausdorff dynamical systems with surjective bonding maps (repaired ). -/
theorem tendsto_topEntropy_invLim {I : Type*} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    {P : I → Type*} [∀ i, TopologicalSpace (P i)] [∀ i, CompactSpace (P i)] [∀ i, T2Space (P i)]
    {f : ∀ ⦃i j : I⦄, i ≤ j → P j → P i}
    (hf_comp : ∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : P k),
      f (hij.trans hjk) x = f hij (f hjk x))
    (hf_cont : ∀ ⦃i j : I⦄ (hij : i ≤ j), Continuous (f hij))
    (hf_surj : ∀ ⦃i j : I⦄ (hij : i ≤ j), Function.Surjective (f hij))
    {T : ∀ i : I, P i → P i}
    (hT_compat : ∀ ⦃i j : I⦄ (hij : i ≤ j), Function.Semiconj (f hij) (T j) (T i))
    (hT_cont : ∀ i : I, Continuous (T i)) :
    Filter.Tendsto (fun i : I ↦ topEntropy (hT_cont i)) Filter.atTop
      (𝓝 (topEntropy (continuous_invLimMap hT_compat hT_cont))) := by
  rw [topEntropy_invLim_eq hf_comp hf_cont hf_surj hT_compat hT_cont, tendsto_order]
  have hmono : Monotone fun i : I ↦ topEntropy (hT_cont i) := fun _ _ hij ↦
    topEntropy_le_of_semiconj_surjective (hf_cont hij) (hf_surj hij) (hT_cont _) (hT_cont _)
      (hT_compat hij)
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ Filter.Eventually.of_forall fun i ↦
    (le_iSup (fun j : I ↦ topEntropy (hT_cont j)) i).trans_lt hb⟩
  obtain ⟨j₀, hj₀⟩ := lt_iSup_iff.mp ha
  filter_upwards [Filter.eventually_ge_atTop j₀] with j hj using hj₀.trans_le (hmono hj)

private lemma extLog_two_le_topEntropy_twoSidedShift_bool :
    extLog 2 ≤ topEntropy (Dynamics.twoSidedShift Bool).continuous := by
  classical
  let σ := Dynamics.twoSidedShift Bool
  let Cfalse : Set (ℤ → Bool) := (fun w : ℤ → Bool ↦ w 0) ⁻¹' {false}
  let Ctrue : Set (ℤ → Bool) := (fun w : ℤ → Bool ↦ w 0) ⁻¹' {true}
  let α : OpenCoverSpace (ℤ → Bool) :=
    ⟨{Cfalse, Ctrue}, Dynamics.isOpenCover_iff.mpr
      ⟨fun _ hA ↦ by
         rcases hA with rfl | rfl
         · exact (isOpen_discrete _).preimage (continuous_apply (0 : ℤ))
         · exact (isOpen_discrete _).preimage (continuous_apply (0 : ℤ)),
       fun w _ ↦ by
         cases hw : w 0
         · exact Set.mem_sUnion.mpr ⟨Cfalse, Or.inl rfl, hw⟩
         · exact Set.mem_sUnion.mpr ⟨Ctrue, Or.inr rfl, hw⟩⟩⟩
  have hcard_ge : ∀ n : ℕ, 1 ≤ n →
      ((2 : ℕ∞) ^ n) ≤ topCoverCard (dynCover (topPullback σ σ.continuous) α 0 (n - 1)) := by
    intro n hn
    rw [topCoverCard_dynCover_eq_subcoverMincard σ.continuous α hn, Dynamics.subcoverMincard_def]
    refine le_iInf fun G ↦ le_iInf fun hGsub ↦ le_iInf fun hGcov ↦ ?_
    let wordToSeq : (Fin n → Bool) → (ℤ → Bool) := fun v z ↦
      if hz : 0 ≤ z ∧ z < n then v ⟨z.toNat, by omega⟩ else false
    have hword_eval (v : Fin n → Bool) (k : Fin n) : wordToSeq v (k : ℤ) = v k := by
      have hk : 0 ≤ (k : ℤ) ∧ (k : ℤ) < n := ⟨Int.natCast_nonneg k.1, Int.ofNat_lt.mpr k.2⟩
      simp [wordToSeq, hk]
    choose pick hpick_mem hpick_in using
      fun v : Fin n → Bool ↦ Set.mem_iUnion₂.mp (hGcov (Set.mem_univ (wordToSeq v)))
    have hpick_inj : Function.Injective pick := fun v₁ v₂ hEq ↦ by
      obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      obtain ⟨A, hA, hE⟩ := Dynamics.mem_dynSetCover_succ_iff.mp (hGsub (hpick_mem v₁))
      have h1 : wordToSeq v₁ ∈ ⋂ k : Fin (n' + 1), (⇑σ)^[(k : ℕ)] ⁻¹' A k := hE ▸ hpick_in v₁
      have h2 : wordToSeq v₂ ∈ ⋂ k : Fin (n' + 1), (⇑σ)^[(k : ℕ)] ⁻¹' A k :=
        hE ▸ (hEq ▸ hpick_in v₂)
      ext k
      have hk1 : (⇑σ)^[(k : ℕ)] (wordToSeq v₁) ∈ A k := Set.mem_iInter.mp h1 k
      have hk2 : (⇑σ)^[(k : ℕ)] (wordToSeq v₂) ∈ A k := Set.mem_iInter.mp h2 k
      have hsh1 : (⇑σ)^[(k : ℕ)] (wordToSeq v₁) 0 = v₁ k := by
        rw [Dynamics.twoSidedShift_iterate_apply, zero_add, hword_eval]
      have hsh2 : (⇑σ)^[(k : ℕ)] (wordToSeq v₂) 0 = v₂ k := by
        rw [Dynamics.twoSidedShift_iterate_apply, zero_add, hword_eval]
      rcases hA k with hAk | hAk <;> rw [hAk] at hk1 hk2
      · have e1 : (⇑σ)^[(k : ℕ)] (wordToSeq v₁) 0 = false := hk1
        have e2 : (⇑σ)^[(k : ℕ)] (wordToSeq v₂) 0 = false := hk2
        rw [← hsh1, ← hsh2, e1, e2]
      · have e1 : (⇑σ)^[(k : ℕ)] (wordToSeq v₁) 0 = true := hk1
        have e2 : (⇑σ)^[(k : ℕ)] (wordToSeq v₂) 0 = true := hk2
        rw [← hsh1, ← hsh2, e1, e2]
    have hcard_le : Fintype.card (Fin n → Bool) ≤ G.card :=
      (Finset.card_image_of_injective Finset.univ hpick_inj).symm.trans_le
        (Finset.card_le_card fun _ hE ↦ let ⟨v, _, hv⟩ := Finset.mem_image.mp hE; hv ▸ hpick_mem v)
    have hpow : 2 ^ n ≤ G.card := by simpa using hcard_le
    exact_mod_cast hpow
  refine le_trans ?_ (le_iSup (topRelEntropy σ.continuous) α)
  rw [topRelEntropy_def]
  refine le_trans (by rw [Filter.limsup_const]) (Filter.limsup_le_limsup
    (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩))
  have hlog : (n : ℝ≥0∞) * extLog 2 ≤
      topCoverH (dynCover (topPullback σ σ.continuous) α 0 (n - 1)) := by
    rw [← extLog_pow, topCoverH_def]; exact extLog_monotone (hcard_ge n hn)
  calc extLog 2 = (n : ℝ≥0∞) * extLog 2 / (n : ℝ≥0∞) := by
        rw [mul_comm, ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.mpr (by omega))
          (ENNReal.natCast_ne_top n)]
    _ ≤ topCoverH (dynCover (topPullback σ σ.continuous) α 0 (n - 1)) / (n : ℝ≥0∞) :=
        ENNReal.div_le_div_right hlog _

/-- Erratum counterexample for : without the Hausdorff ($T_2$)
assumption on the stage spaces, a directed inverse system of compact spaces with surjective
continuous functorial bonding maps and compatible continuous dynamics can have empty inverse limit
(topological entropy `0`) while every stage has entropy at least `extLog 2 > 0`. -/
theorem exists_compact_non_t2_invLim_topEntropy_ne :
    ∃ (I : Type) (_ : Preorder I) (_ : Nonempty I) (_ : IsDirected I (· ≤ ·))
      (P : I → Type) (_ : ∀ i, TopologicalSpace (P i)) (_ : ∀ i, CompactSpace (P i))
      (f : ∀ ⦃i j : I⦄, i ≤ j → P j → P i) (T : ∀ i : I, P i → P i)
      (hT_compat : ∀ ⦃i j : I⦄ (hij : i ≤ j), Function.Semiconj (f hij) (T j) (T i))
      (hT_cont : ∀ i : I, Continuous (T i)),
      (∀ (i : I) (x : P i), f le_rfl x = x) ∧
      (∀ ⦃i j k : I⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : P k),
        f (hij.trans hjk) x = f hij (f hjk x)) ∧
      (∀ ⦃i j : I⦄ (hij : i ≤ j), Continuous (f hij)) ∧
      (∀ ⦃i j : I⦄ (hij : i ≤ j), Function.Surjective (f hij)) ∧
      topEntropy (continuous_invLimMap hT_compat hT_cont) = 0 ∧
      (∀ i : I, 0 < topEntropy (hT_cont i)) ∧
      topEntropy (continuous_invLimMap hT_compat hT_cont) ≠ ⨆ i : I, topEntropy (hT_cont i) := by
  obtain ⟨hdir, hneI, f₀, hcomp₀, hne₀, hf₀_id, hf₀_comp, hf₀_cont, hf₀_surj, hempty₀, _⟩ :=
    Topology.DirectedInverseLimit.exists_not_surjective_proj_non_t2
  let P : Finset ℝ → Type := fun F ↦ (F ↪ ℕ) × (ℤ → Bool)
  let _instTop : ∀ F : Finset ℝ, TopologicalSpace (P F) :=
    fun _ ↦ @instTopologicalSpaceProd _ _ ⊤ inferInstance
  let _instComp : ∀ F : Finset ℝ, CompactSpace (P F) :=
    fun F ↦ @instCompactSpaceProd _ _ ⊤ inferInstance (hcomp₀ F) inferInstance
  let f : ∀ ⦃F₁ F₂ : Finset ℝ⦄, F₁ ≤ F₂ → P F₂ → P F₁ := fun _ _ h ↦ Prod.map (f₀ h) id
  let T : ∀ F : Finset ℝ, P F → P F := fun _ ↦ Prod.map id (Dynamics.twoSidedShift Bool)
  have hT_compat : ∀ ⦃F₁ F₂ : Finset ℝ⦄ (h : F₁ ≤ F₂), Function.Semiconj (f h) (T F₂) (T F₁) :=
    fun _ _ _ ⟨_, _⟩ ↦ rfl
  have hT_cont : ∀ F : Finset ℝ, Continuous (T F) := fun _ ↦
    @Continuous.prodMap _ _ _ _ ⊤ inferInstance ⊤ inferInstance _ _
      (@continuous_id _ ⊤) (Dynamics.twoSidedShift Bool).continuous
  have hempty : IsEmpty (Topology.DirectedInverseLimit P f) := ⟨fun x ↦
    hempty₀.false ⟨fun F ↦ (x.1 F).1, fun _ _ h ↦ congrArg Prod.fst (x.bond h)⟩⟩
  have hzero : topEntropy (continuous_invLimMap hT_compat hT_cont) = 0 :=
    topEntropy_empty (continuous_invLimMap hT_compat hT_cont)
  have hpos : ∀ F : Finset ℝ, 0 < topEntropy (hT_cont F) := fun F ↦
    (extLog_pos_iff.mpr le_rfl).trans_le (extLog_two_le_topEntropy_twoSidedShift_bool.trans
      (topEntropy_le_of_semiconj_surjective (@continuous_snd _ _ ⊤ inferInstance)
        (fun w ↦ let ⟨e⟩ := hne₀ F; ⟨(e, w), rfl⟩) (hT_cont F)
        (Dynamics.twoSidedShift Bool).continuous fun _ ↦ rfl))
  exact ⟨Finset ℝ, inferInstance, hneI, hdir, P, _instTop, _instComp, f, T, hT_compat, hT_cont,
    fun F ⟨e, _⟩ ↦ Prod.ext (hf₀_id F e) rfl,
    fun _ _ _ h₁₂ h₂₃ ⟨e, _⟩ ↦ Prod.ext (hf₀_comp h₁₂ h₂₃ e) rfl,
    fun _ _ h ↦ @Continuous.prodMap _ _ _ _ ⊤ inferInstance ⊤ inferInstance _ _
      (hf₀_cont h) continuous_id,
    fun _ _ h ↦ (hf₀_surj h).prodMap Function.surjective_id, hzero, hpos, by
      rw [hzero]
      exact ne_of_lt ((hpos ∅).trans_le (le_iSup (fun F : Finset ℝ ↦ topEntropy (hT_cont F)) ∅))⟩

/-- Topological non-finite counterexample to the Corollary after :
on discrete `ℕ`, `T = id` induces a positively expansive cofinal lower morphism on
`OpenCoverSpace ℕ`, yet `topEntropy continuous_id = ⊤ ≠ 0`. -/
theorem topEntropy_id_nat_discrete_eq_top :
    IsLowerMorphism (topCoverH (X := ℕ)) topCoverH (topPullback id continuous_id) ∧
    IsPosExpansive (topPullback (id : ℕ → ℕ) continuous_id) ∧
    IsCofinalMap (topPullback (id : ℕ → ℕ) continuous_id) ∧
    topEntropy (continuous_id (X := ℕ)) = ⊤ := by
  let α : OpenCoverSpace ℕ :=
    ⟨Set.range (fun n : ℕ ↦ ({n} : Set ℕ)), Dynamics.isOpenCover_iff.mpr
      ⟨fun _ ⟨n, hn⟩ ↦ hn ▸ isOpen_discrete {n}, fun n _ ↦
        Set.mem_sUnion.mpr ⟨{n}, ⟨n, rfl⟩, Set.mem_singleton n⟩⟩⟩
  have hexp : IsPosExpansive (topPullback (id : ℕ → ℕ) continuous_id) :=
    isPosExpansive_iff.mpr ⟨α, isPosGenerator_iff.mpr fun β ↦ ⟨0, by
      rw [dynCover_zero_zero]; rintro _ ⟨n, rfl⟩
      obtain ⟨B, hB, hnB⟩ := β.mem_sets_exists n
      exact ⟨B, hB, Set.singleton_subset_iff.mpr hnB⟩⟩⟩
  have hnot_comp : ¬ CompactSpace ℕ := fun hc ↦ by
    obtain ⟨G, hGsub, hGcov, _⟩ := (Dynamics.subcoverMincard_finite_iff Set.univ α.sets).mp
      (extLog_lt_top_iff.mp (isFiniteEntropy_topCoverH_iff.mpr hc α))
    exact Set.infinite_univ ((G.finite_toSet.biUnion fun A hA ↦
      let ⟨n, hn⟩ := hGsub hA; hn ▸ Set.finite_singleton n).subset hGcov)
  refine ⟨isLowerMorphism_topPullback id continuous_id, hexp, ?_,
    topEntropy_eq_top_of_not_compact hnot_comp continuous_id⟩
  rw [topPullback_id]; exact isCofinalMap_id

end InverseLimitsAndCounterexamples

end Papers.arxiv_2203_10394
