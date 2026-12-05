module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sibel Ersan,
"A variation of continuity in $n$-normed spaces", arXiv:2211.16026 (v1),
https://arxiv.org/abs/2211.16026. Original paper copyright (c) 2022 Sibel Ersan,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
public import Papers.arxiv_2211_16026.Defs
import PaperLib.Analysis.Normed.NNormedSpace.Topology

/-!
# `s`-Ward Continuity, Uniform Limits, and Function-Space Closedness in `n`-Normed Spaces

This module formalizes the positive theory of `s`-ward continuous maps in Section 2 of Sibel
Ersan, *A variation of continuity in $n$-normed spaces*, `arXiv:2211.16026v1`, on real Gähler
`n`-normed spaces (`NNormedSpace n X`), including both ambient-map (`IsSWardContinuousOn`) and
domain-intrinsic subtype (`IsSWardContinuousSub`) formulations, continuity, vector-subspace
structure, step invariance, compactness preservation, uniform continuity, uniform-limit and
function-space closedness (both under uniform convergence and under the compact-open topology on
compact domains), and the linear-span equivalence with the auxiliary-image formulation. Concrete
planar/Hilbert strictness and rank-deficient counterexamples live in
`Papers.arxiv_2211_16026.Counterexamples`.

## Main declarations

- Core & continuity (`Papers.arxiv_2211_16026.*`): `isSWardContinuousOn_iff_tendsto_fwdDiff`,
  `IsSWardContinuousOn.congr`, `IsSWardContinuousOn.comp`, `IsSWardContinuousOn.continuousOn`,
  `IsSWardContinuousSub.continuous`.
- Vector subspaces: `sWardContinuousOnSubmodule`, `sWardContinuousOn_subset_continuousOn`,
  `sWardContinuousSubSubmodule`, `continuousMapModule`, `sWardContinuousMapSubmodule`.
- Step invariance & compactness: `isSWardContinuousOn_iff_isWardContinuousOn`,
  `isSWardContinuousSub_iff_isWardContinuousSub`, `IsSWardCompact.image_of_isSWardContinuousOn`,
  `IsCompact.image_of_isSWardContinuousOn`, `IsSWardCompact.range_of_isSWardContinuousSub`,
  `IsCompact.range_of_isSWardContinuousSub`.
- Uniformity & closedness: `UniformContinuousOn.isSWardContinuousOn`,
  `uniformContinuous_isSWardContinuousSub`, `TendstoUniformlyOn.isSWardContinuousOn`,
  `tendstoUniformly_isSWardContinuousSub`, `isClosed_sWardContinuousOn_uniformOnFun`,
  `isClosed_sWardContinuousOn_continuousOn_uniformOn`, `continuousMapUniformTopology`,
  `isClosed_sWardContinuousSub_continuousMap`,
  `isClosed_sWardContinuousSub_compactOpen_of_isCompact`,
  `isSWardContinuousOn_iff_isImageAuxSWardContinuousOn_of_surjective`.

## Source correspondence
Section 2 (`\label{Sec:2}`, lines 147–276) of `main.tex`:
- Def. 2.3: `isSWardContinuousOn_iff_tendsto_fwdDiff`,
  `isSWardContinuousOn_iff_isImageAuxSWardContinuousOn_of_span_range_eq_top`.
- Thm. 2.3 & remark: `IsSWardContinuousOn.continuousOn`, `IsSWardContinuousSub.continuous`,
  `sWardContinuousOnSubmodule`, `sWardContinuousSubSubmodule`, `sWardContinuousMapSubmodule`.
- Thms. 2.4–2.5: `isSWardContinuousOn_iff_isWardContinuousOn`,
  `isSWardContinuousSub_iff_isWardContinuousSub`, `IsSWardCompact.image_of_isSWardContinuousOn`,
  `IsCompact.image_of_isSWardContinuousOn`, `IsSWardCompact.range_of_isSWardContinuousSub`,
  `IsCompact.range_of_isSWardContinuousSub`.
- Thms. 2.6–2.8: `UniformContinuousOn.isSWardContinuousOn`,
  `TendstoUniformlyOn.isSWardContinuousOn`, `isClosed_sWardContinuousOn_uniformOnFun`,
  `isClosed_sWardContinuousOn_continuousOn_uniformOn`, `isClosed_sWardContinuousSub_continuousMap`,
  `isClosed_sWardContinuousSub_compactOpen_of_isCompact`.

## Formalization notes

See `Papers/arxiv_2211_16026/README.md` (`## Formalization Notes`) for Definition 2.3
Equation (11): replacing codomain auxiliary vectors `ν₁, …, ν_{n-1} ∈ X` by
`f(μ₁), …, f(μ_{n-1})` (`Papers.arxiv_2211_16026.IsImageAuxSWardContinuousOn`) agrees with
preservation of `s`-quasi-Cauchy sequences (`Papers.arxiv_2211_16026.IsSWardContinuousOn`)
whenever `Submodule.span ℝ (Set.range f) = ⊤`, whereas rank-deficient counterexamples live in
`Papers.arxiv_2211_16026.Counterexamples`.
-/

public section

namespace Papers.arxiv_2211_16026

open scoped BigOperators Topology Uniformity UniformConvergence
open PaperLib
open NNorm NNormedSpace

/-! ### Core characterizations, continuity, and vector subspaces -/

private noncomputable def extendSub {X : Type*} [Zero X] {A : Set X} (g : ↥A → X) (y : X) : X :=
  by classical exact if hy : y ∈ A then g ⟨y, hy⟩ else 0

private lemma domRestrict_extendSub {X : Type*} [Zero X] {A : Set X} (g : ↥A → X) :
    A.domRestrict (extendSub g) = g := by
  classical
  ext ⟨y, hy⟩
  simp [Set.domRestrict, extendSub, hy]

section CoreWardContinuity

variable {n : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]
  [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X]

private lemma isSQuasiCauchy_iff_tendsto_fwdDiff {s : ℕ} {x : ℕ → X} :
    IsSQuasiCauchy n s x ↔ Filter.Tendsto (fwdDiff s x) Filter.atTop (𝓝 0) := by
  rw [isSQuasiCauchy_def, NNormedSpace.tendsto_nhds_iff (n := n)]; simp only [sub_zero]

private lemma isSQuasiCauchy_of_tendsto (s : ℕ) {x : ℕ → X} {ζ : X}
    (hx : Filter.Tendsto x Filter.atTop (𝓝 ζ)) : IsSQuasiCauchy n s x := by
  rw [isSQuasiCauchy_iff_tendsto_fwdDiff]
  have hsub := ((Filter.tendsto_add_atTop_iff_nat s).mpr hx).sub hx
  rwa [sub_self] at hsub

private lemma isSWardContinuousSub_iff_tendsto_fwdDiff {s : ℕ} {A : Set X} {g : ↥A → X} :
    IsSWardContinuousSub n s g ↔ ∀ x : ℕ → ↥A,
      Filter.Tendsto (fwdDiff s (fun k ↦ (x k : X))) Filter.atTop (𝓝 0) →
      Filter.Tendsto (fwdDiff s (fun k ↦ g (x k))) Filter.atTop (𝓝 0) := by
  simp_rw [isSWardContinuousSub_def, isSQuasiCauchy_iff_tendsto_fwdDiff]

private lemma isSWardContinuousSub_iff_extendSub {s : ℕ} {A : Set X} (g : ↥A → X) :
    IsSWardContinuousSub n s g ↔ IsSWardContinuousOn n s (extendSub g) A := by
  rw [← isSWardContinuousSub_restrict (n := n), domRestrict_extendSub]

/-- Filter-limit characterization of `IsSWardContinuousOn` via `fwdDiff s x → 0`. -/
theorem isSWardContinuousOn_iff_tendsto_fwdDiff {s : ℕ} {f : X → X} {A : Set X} :
    IsSWardContinuousOn n s f A ↔ ∀ x : ℕ → X, (∀ k, x k ∈ A) →
      Filter.Tendsto (fwdDiff s x) Filter.atTop (𝓝 0) →
      Filter.Tendsto (fwdDiff s (f ∘ x)) Filter.atTop (𝓝 0) := by
  simp_rw [isSWardContinuousOn_def, isSQuasiCauchy_iff_tendsto_fwdDiff]

/-- Congruence of `IsSWardContinuousOn` for two maps agreeing on `A`. -/
theorem IsSWardContinuousOn.congr {s : ℕ} {f g : X → X} {A : Set X}
    (hf : IsSWardContinuousOn n s f A) (hfg : Set.EqOn f g A) :
    IsSWardContinuousOn n s g A := by
  rw [isSWardContinuousOn_def] at hf ⊢
  intro x hxA hqc
  rw [show g ∘ x = f ∘ x from funext fun k ↦ (hfg (hxA k)).symm]
  exact hf x hxA hqc

/-- Composition closure for `s`-ward continuous maps when `f` maps `A` into `B`. -/
theorem IsSWardContinuousOn.comp {s : ℕ} {f g : X → X} {A B : Set X}
    (hg : IsSWardContinuousOn n s g B) (hf : IsSWardContinuousOn n s f A)
    (hAB : Set.MapsTo f A B) : IsSWardContinuousOn n s (g ∘ f) A := by
  rw [isSWardContinuousOn_def] at hf hg ⊢
  exact fun x hxA hqc ↦ hg (f ∘ x) (fun k ↦ hAB (hxA k)) (hf x hxA hqc)

/-- Every `s`-ward continuous map (`0 < s`) on `A` in a first-countable `n`-normed space is
continuous on `A`. -/
theorem IsSWardContinuousOn.continuousOn [FirstCountableTopology X] {s : ℕ} (hs : 0 < s)
    {f : X → X} {A : Set X} (hf : IsSWardContinuousOn n s f A) : ContinuousOn f A := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine SeqContinuous.continuous fun u a hua ↦ ?_
  let x : ℕ → X := fun k ↦ (u k : X)
  let ζ : X := (a : X)
  have hx_lim : Filter.Tendsto x Filter.atTop (𝓝 ζ) := (continuous_subtype_val.tendsto a).comp hua
  let t : ℕ → X := fun m ↦ if (m / s) % 2 = 0 then x ((m / s) / 2) else ζ
  have htA : ∀ m, t m ∈ A := fun m ↦ by dsimp only [t]; split_ifs <;> [exact (u _).2; exact a.2]
  have ht_lim : Filter.Tendsto t Filter.atTop (𝓝 ζ) := fun U hU ↦ by
    obtain ⟨K, hK⟩ := Filter.mem_atTop_sets.mp (hx_lim hU)
    refine Filter.mem_atTop_sets.mpr ⟨2 * K * s, fun m hm ↦ ?_⟩
    change t m ∈ U; dsimp only [t]; split_ifs
    · have hdiv : 2 * K ≤ m / s := (Nat.le_div_iff_mul_le hs).mpr hm
      exact hK ((m / s) / 2) (by omega)
    · exact mem_of_mem_nhds hU
  have hft : Filter.Tendsto (fwdDiff s (f ∘ t)) Filter.atTop (𝓝 0) :=
    (isSWardContinuousOn_iff_tendsto_fwdDiff (n := n)).mp hf t htA
      ((isSQuasiCauchy_iff_tendsto_fwdDiff (n := n)).mp
        (isSQuasiCauchy_of_tendsto (n := n) s ht_lim))
  have hmono : StrictMono (fun k : ℕ ↦ 2 * k * s) := fun i j hij ↦
    Nat.mul_lt_mul_of_pos_right (by omega) hs
  have hsub : Filter.Tendsto (fun k ↦ fwdDiff s (f ∘ t) (2 * k * s)) Filter.atTop (𝓝 0) :=
    hft.comp hmono.tendsto_atTop
  have heval : (fun k ↦ fwdDiff s (f ∘ t) (2 * k * s)) = fun k ↦ f ζ - f (x k) := by
    ext k
    have hd0 : (2 * k * s) / s = 2 * k := Nat.mul_div_cancel (2 * k) hs
    have hd1 : (2 * k * s + s) / s = 2 * k + 1 := by
      rw [show 2 * k * s + s = (2 * k + 1) * s by ring, Nat.mul_div_cancel _ hs]
    simp [t, hd0, hd1, (by omega : (2 * k) % 2 = 0), (by omega : (2 * k) / 2 = k)]
  rw [heval] at hsub
  have hlim := (tendsto_const_nhds (x := f ζ)).sub hsub
  have hfun : (fun k ↦ f ζ - (f ζ - f (x k))) = A.domRestrict f ∘ u := by
    ext k; simp [Set.domRestrict_apply, x]
  rwa [hfun, sub_zero] at hlim

/-- Every `g : ↥A → X` satisfying `IsSWardContinuousSub n s g` is continuous when `X` is
first-countable and `0 < s`. -/
theorem IsSWardContinuousSub.continuous [FirstCountableTopology X] {s : ℕ} (hs : 0 < s)
    {A : Set X} {g : ↥A → X} (hg : IsSWardContinuousSub n s g) : Continuous g := by
  rw [← domRestrict_extendSub g, ← continuousOn_iff_continuous_domRestrict]
  exact ((isSWardContinuousSub_iff_extendSub (n := n) g).mp hg).continuousOn hs

/-- The sum of two `s`-ward continuous maps on `A` is `s`-ward continuous on `A`. -/
theorem IsSWardContinuousOn.add {s : ℕ} {f g : X → X} {A : Set X}
    (hf : IsSWardContinuousOn n s f A) (hg : IsSWardContinuousOn n s g A) :
    IsSWardContinuousOn n s (f + g) A := by
  rw [isSWardContinuousOn_iff_tendsto_fwdDiff (n := n)] at hf hg ⊢
  intro x hxA hqc
  rw [show fwdDiff s ((f + g) ∘ x) = fun k ↦ fwdDiff s (f ∘ x) k + fwdDiff s (g ∘ x) k from
    funext fun k ↦ fwdDiff_add s (f ∘ x) (g ∘ x) k]
  simpa using (hf x hxA hqc).add (hg x hxA hqc)

/-- The negation of an `s`-ward continuous map on `A` is `s`-ward continuous on `A`. -/
theorem IsSWardContinuousOn.neg {s : ℕ} {f : X → X} {A : Set X}
    (hf : IsSWardContinuousOn n s f A) : IsSWardContinuousOn n s (-f) A := by
  rw [isSWardContinuousOn_iff_tendsto_fwdDiff (n := n)] at hf ⊢
  intro x hxA hqc
  rw [show fwdDiff s ((-f) ∘ x) = fun k ↦ -fwdDiff s (f ∘ x) k from
    funext fun k ↦ fwdDiff_neg s (f ∘ x) k]
  simpa using (hf x hxA hqc).neg

/-- The difference of two `s`-ward continuous maps on `A` is `s`-ward continuous on `A`. -/
theorem IsSWardContinuousOn.sub {s : ℕ} {f g : X → X} {A : Set X}
    (hf : IsSWardContinuousOn n s f A) (hg : IsSWardContinuousOn n s g A) :
    IsSWardContinuousOn n s (f - g) A := sub_eq_add_neg f g ▸ hf.add hg.neg

/-- Real scalar multiples of an `s`-ward continuous map on `A` are `s`-ward continuous on `A`. -/
theorem IsSWardContinuousOn.smul {s : ℕ} (c : ℝ) {f : X → X} {A : Set X}
    (hf : IsSWardContinuousOn n s f A) : IsSWardContinuousOn n s (c • f) A := by
  rw [isSWardContinuousOn_iff_tendsto_fwdDiff (n := n)] at hf ⊢
  intro x hxA hqc
  have _ : ContinuousSMul ℝ X := NNormedSpace.continuousSMul (n := n) (X := X)
  rw [show fwdDiff s ((c • f) ∘ x) = fun k ↦ c • fwdDiff s (f ∘ x) k from
    funext fun k ↦ fwdDiff_smul s c (f ∘ x) k]
  simpa using (hf x hxA hqc).const_smul c

/-- The sum of two domain-intrinsic `s`-ward continuous maps `↥A → X` is `s`-ward continuous. -/
theorem IsSWardContinuousSub.add {s : ℕ} {A : Set X} {f g : ↥A → X}
    (hf : IsSWardContinuousSub n s f) (hg : IsSWardContinuousSub n s g) :
    IsSWardContinuousSub n s (f + g) := by
  rw [isSWardContinuousSub_iff_tendsto_fwdDiff (n := n)] at hf hg ⊢
  intro x hx
  rw [show fwdDiff s (fun k ↦ (f + g) (x k)) =
      fun k ↦ fwdDiff s (fun m ↦ f (x m)) k + fwdDiff s (fun m ↦ g (x m)) k from
    funext fun k ↦ fwdDiff_add s (fun m ↦ f (x m)) (fun m ↦ g (x m)) k]
  simpa using (hf x hx).add (hg x hx)

/-- The negation of a domain-intrinsic `s`-ward continuous map `↥A → X` is `s`-ward continuous. -/
theorem IsSWardContinuousSub.neg {s : ℕ} {A : Set X} {f : ↥A → X}
    (hf : IsSWardContinuousSub n s f) : IsSWardContinuousSub n s (-f) := by
  rw [isSWardContinuousSub_iff_tendsto_fwdDiff (n := n)] at hf ⊢
  intro x hx
  rw [show fwdDiff s (fun k ↦ (-f) (x k)) = fun k ↦ -fwdDiff s (fun m ↦ f (x m)) k from
    funext fun k ↦ fwdDiff_neg s (fun m ↦ f (x m)) k]
  simpa using (hf x hx).neg

/-- The difference of two domain-intrinsic `s`-ward continuous maps `↥A → X`. -/
theorem IsSWardContinuousSub.sub {s : ℕ} {A : Set X} {f g : ↥A → X}
    (hf : IsSWardContinuousSub n s f) (hg : IsSWardContinuousSub n s g) :
    IsSWardContinuousSub n s (f - g) := sub_eq_add_neg f g ▸ hf.add hg.neg

/-- Real scalar multiples of a domain-intrinsic `s`-ward continuous map `↥A → X`. -/
theorem IsSWardContinuousSub.smul {s : ℕ} {A : Set X} (c : ℝ) {f : ↥A → X}
    (hf : IsSWardContinuousSub n s f) : IsSWardContinuousSub n s (c • f) := by
  rw [isSWardContinuousSub_iff_tendsto_fwdDiff (n := n)] at hf ⊢
  intro x hx
  have _ : ContinuousSMul ℝ X := NNormedSpace.continuousSMul (n := n) (X := X)
  rw [show fwdDiff s (fun k ↦ (c • f) (x k)) = fun k ↦ c • fwdDiff s (fun m ↦ f (x m)) k from
    funext fun k ↦ fwdDiff_smul s c (fun m ↦ f (x m)) k]
  simpa using (hf x hx).const_smul c

end CoreWardContinuity

/-- The `ℝ`-submodule of `X → X` consisting of all maps `f` that are `s`-ward continuous on `A`. -/
@[expose]
def sWardContinuousOnSubmodule (n : ℕ) (X : Type*) [AddCommGroup X] [Module ℝ X]
    [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X] (s : ℕ) (A : Set X) :
    Submodule ℝ (X → X) where
  carrier := {f : X → X | IsSWardContinuousOn n s f A}
  zero_mem' := isSWardContinuousOn_const s 0 A
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c

/-- The `ℝ`-submodule of `↥A → X` consisting of all domain-intrinsic `s`-ward continuous maps. -/
@[expose]
def sWardContinuousSubSubmodule (n : ℕ) (X : Type*) [AddCommGroup X] [Module ℝ X]
    [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X] (s : ℕ) (A : Set X) :
    Submodule ℝ (↥A → X) where
  carrier := {g : ↥A → X | IsSWardContinuousSub n s g}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, isSWardContinuousSub_def]; exact fun _ _ ↦ isSQuasiCauchy_const s 0
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c

section SubmoduleAndSubtypeAPI
variable {n : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]
  [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X]
/-- Definitional carrier characterization for `sWardContinuousOnSubmodule`. -/
theorem sWardContinuousOnSubmodule_def (s : ℕ) (A : Set X) :
    (sWardContinuousOnSubmodule n X s A : Set (X → X)) =
      {f : X → X | IsSWardContinuousOn n s f A} := rfl
@[simp, grind =]
theorem mem_sWardContinuousOnSubmodule {s : ℕ} {A : Set X} {f : X → X} :
    f ∈ sWardContinuousOnSubmodule n X s A ↔ IsSWardContinuousOn n s f A := Iff.rfl
/-- Every element of `sWardContinuousOnSubmodule n X s A` (`0 < s`) is continuous on `A`. -/
theorem sWardContinuousOn_subset_continuousOn [FirstCountableTopology X] {s : ℕ} (hs : 0 < s)
    (A : Set X) :
    (sWardContinuousOnSubmodule n X s A : Set (X → X)) ⊆ {f : X → X | ContinuousOn f A} :=
  fun _ hf ↦ hf.continuousOn hs
/-- Definitional carrier characterization for `sWardContinuousSubSubmodule`. -/
theorem sWardContinuousSubSubmodule_def (s : ℕ) (A : Set X) :
    (sWardContinuousSubSubmodule n X s A : Set (↥A → X)) =
      {g : ↥A → X | IsSWardContinuousSub n s g} := rfl
@[simp, grind =]
theorem mem_sWardContinuousSubSubmodule {s : ℕ} {A : Set X} {g : ↥A → X} :
    g ∈ sWardContinuousSubSubmodule n X s A ↔ IsSWardContinuousSub n s g := Iff.rfl
end SubmoduleAndSubtypeAPI

/-- Real-module structure on `C(Y, X)` inherited from the `n`-normed space `X`. -/
@[instance_reducible]
noncomputable def continuousMapModule (n : ℕ) (X Y : Type*) [AddCommGroup X] [Module ℝ X]
    [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X] [TopologicalSpace Y] :
    Module ℝ C(Y, X) :=
  let _ : ContinuousSMul ℝ X := NNormedSpace.continuousSMul (n := n) (X := X)
  (ContinuousMap.module : Module ℝ C(Y, X))

/-- The `ℝ`-submodule of `C(↥A, X)` of maps `s`-ward continuous on `A`. -/
noncomputable def sWardContinuousMapSubmodule (n : ℕ) (X : Type*) [AddCommGroup X] [Module ℝ X]
    [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X] (s : ℕ) (A : Set X) :
    @Submodule ℝ C(↥A, X) _ _ (continuousMapModule n X ↥A) :=
  let _ : ContinuousSMul ℝ X := NNormedSpace.continuousSMul (n := n) (X := X)
  { carrier := {f : C(↥A, X) | IsSWardContinuousSub n s ⇑f}
    zero_mem' := by
      rw [Set.mem_ofPred_eq, isSWardContinuousSub_def]; exact fun _ _ ↦ isSQuasiCauchy_const s 0
    add_mem' := fun {f g} hf hg ↦ hf.add hg
    smul_mem' := fun c {f} hf ↦ hf.smul c }

/-- Membership characterization for `sWardContinuousMapSubmodule`. -/
theorem mem_sWardContinuousMapSubmodule {n : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]
    [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X] {s : ℕ} {A : Set X} {f : C(↥A, X)} :
    @Membership.mem C(↥A, X) (@Submodule ℝ C(↥A, X) _ _ (continuousMapModule n X ↥A))
      (@SetLike.instMembership _ _ (@Submodule.setLike ℝ C(↥A, X) _ _ (continuousMapModule n X ↥A)))
      (sWardContinuousMapSubmodule n X s A) f ↔ IsSWardContinuousSub n s ⇑f := Iff.rfl

/-! ### Step invariance, compactness, uniform continuity, uniform limits, and closedness -/

section MainTheorems

variable {n : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]
  [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X]

/-- Every `s`-ward continuous map (`0 < s`) on `A ⊆ X` is ward continuous (`1`-ward continuous) on
`A`. -/
theorem IsSWardContinuousOn.isWardContinuousOn {s : ℕ} (hs : 0 < s) {f : X → X} {A : Set X}
    (hf : IsSWardContinuousOn n s f A) : IsWardContinuousOn n f A := by
  change IsSWardContinuousOn n 1 f A
  rw [isSWardContinuousOn_iff_tendsto_fwdDiff (n := n)]
  intro x hxA hqc
  let t : ℕ → X := fun m ↦ x (m / s)
  have ht_diff : fwdDiff s t = fun m ↦ fwdDiff 1 x (m / s) := by
    ext m; simp [t, Nat.add_div_right m hs]
  have hdiv_top : Filter.Tendsto (fun m : ℕ ↦ m / s) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b * s, fun m hm ↦ (Nat.le_div_iff_mul_le hs).mpr hm⟩
  have hft : Filter.Tendsto (fwdDiff s (f ∘ t)) Filter.atTop (𝓝 0) :=
    (isSWardContinuousOn_iff_tendsto_fwdDiff (n := n)).mp hf t (fun m ↦ hxA (m / s))
      (ht_diff ▸ hqc.comp hdiv_top)
  have hmono : StrictMono (fun k : ℕ ↦ k * s) := fun i j hij ↦ Nat.mul_lt_mul_of_pos_right hij hs
  have hsub : Filter.Tendsto (fun k ↦ fwdDiff s (f ∘ t) (k * s)) Filter.atTop (𝓝 0) :=
    hft.comp hmono.tendsto_atTop
  have heval : (fun k ↦ fwdDiff s (f ∘ t) (k * s)) = fwdDiff 1 (f ∘ x) := by
    ext k
    have hd0 : (k * s) / s = k := Nat.mul_div_cancel k hs
    have hd1 : (k * s + s) / s = k + 1 := by rw [Nat.add_div_right _ hs, hd0]
    simp [t, hd0, hd1]
  rwa [heval] at hsub

/-- Converse step-invariance: every ward continuous (`1`-ward continuous) map on `A ⊆ X` is `s`-ward
continuous on `A` for any positive step `0 < s`. -/
theorem IsWardContinuousOn.isSWardContinuousOn {s : ℕ} (hs : 0 < s) {f : X → X} {A : Set X}
    (hf : IsWardContinuousOn n f A) : IsSWardContinuousOn n s f A := by
  rw [isSWardContinuousOn_iff_tendsto_fwdDiff (n := n)]
  intro x hxA hqc
  have hres : ∀ r : Fin s,
      Filter.Tendsto (fun m ↦ fwdDiff s (f ∘ x) (m * s + r.val)) Filter.atTop (𝓝 0) := fun r ↦ by
    let y : ℕ → X := fun m ↦ x (m * s + r.val)
    have hmono : StrictMono (fun m : ℕ ↦ m * s + r.val) := fun i j hij ↦
      Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hij hs) r.val
    have hidx : ∀ m : ℕ, (m + 1) * s + r.val = (m * s + r.val) + s := fun m ↦ by ring
    have hy_diff : fwdDiff 1 y = fun m ↦ fwdDiff s x (m * s + r.val) := by ext m; simp [y, hidx m]
    have hfy := (isSWardContinuousOn_iff_tendsto_fwdDiff (n := n)).mp hf y (fun _ ↦ hxA _)
      (hy_diff ▸ hqc.comp hmono.tendsto_atTop)
    rwa [show fwdDiff 1 (f ∘ y) = fun m ↦ fwdDiff s (f ∘ x) (m * s + r.val) by
      ext m; simp [y, hidx m]] at hfy
  intro U hU
  choose M hM using fun r : Fin s ↦ Filter.mem_atTop_sets.mp (hres r hU)
  refine Filter.mem_atTop_sets.mpr ⟨Finset.univ.sup M * s, fun k hk ↦ ?_⟩
  let r : Fin s := ⟨k % s, Nat.mod_lt k hs⟩
  have hr_le : M r ≤ k / s :=
    (Finset.le_sup (Finset.mem_univ r)).trans ((Nat.le_div_iff_mul_le hs).mpr hk)
  have hk_decomp : (k / s) * s + r.val = k := by simpa [r, Nat.mul_comm] using Nat.div_add_mod k s
  simpa [hk_decomp] using hM r (k / s) hr_le

/-- Equivalence of `s`-ward continuity and `1`-ward continuity for every `0 < s`. -/
theorem isSWardContinuousOn_iff_isWardContinuousOn {s : ℕ} (hs : 0 < s) {f : X → X} {A : Set X} :
    IsSWardContinuousOn n s f A ↔ IsWardContinuousOn n f A :=
  ⟨fun h ↦ h.isWardContinuousOn hs, fun h ↦ h.isSWardContinuousOn hs⟩

/-- Every domain-intrinsic `s`-ward continuous map (`0 < s`) `g : ↥A → X` is ward continuous
(`1`-ward continuous). -/
theorem IsSWardContinuousSub.isWardContinuousSub {s : ℕ} (hs : 0 < s) {A : Set X} {g : ↥A → X}
    (hg : IsSWardContinuousSub n s g) : IsWardContinuousSub n g :=
  (isSWardContinuousSub_iff_extendSub (n := n) g).mpr
    (((isSWardContinuousSub_iff_extendSub (n := n) g).mp hg).isWardContinuousOn hs)

/-- Converse step-invariance for domain-intrinsic maps: every ward continuous map `g : ↥A → X` is
`s`-ward continuous for every `0 < s`. -/
theorem IsWardContinuousSub.isSWardContinuousSub {s : ℕ} (hs : 0 < s) {A : Set X} {g : ↥A → X}
    (hg : IsWardContinuousSub n g) : IsSWardContinuousSub n s g :=
  (isSWardContinuousSub_iff_extendSub (n := n) g).mpr
    (IsWardContinuousOn.isSWardContinuousOn hs
      ((isSWardContinuousSub_iff_extendSub (n := n) g).mp hg))

/-- Equivalence of `s`-ward continuity and `1`-ward continuity for domain-intrinsic maps
`g : ↥A → X` when `0 < s`. -/
theorem isSWardContinuousSub_iff_isWardContinuousSub {s : ℕ} (hs : 0 < s) {A : Set X}
    {g : ↥A → X} : IsSWardContinuousSub n s g ↔ IsWardContinuousSub n g :=
  ⟨fun h ↦ h.isWardContinuousSub hs, fun h ↦ h.isSWardContinuousSub hs⟩

/-- The image of an `s`-ward compact subset `A ⊆ X` under an `s`-ward continuous map `f` on `A` is
`s`-ward compact. -/
theorem IsSWardCompact.image_of_isSWardContinuousOn {s : ℕ} {f : X → X} {A : Set X}
    (hA : IsSWardCompact n s A) (hf : IsSWardContinuousOn n s f A) :
    IsSWardCompact n s (f '' A) := by
  rw [isSWardCompact_def] at hA ⊢
  rw [isSWardContinuousOn_def] at hf
  intro t ht
  choose x hxA hfx using ht
  obtain ⟨φ, hφ_mono, hφ_qc⟩ := hA x hxA
  exact ⟨φ, hφ_mono, (funext fun k ↦ (hfx (φ k)).symm : t ∘ φ = f ∘ (x ∘ φ)) ▸
    hf (x ∘ φ) (fun k ↦ hxA (φ k)) hφ_qc⟩

/-- In a first-countable `n`-normed space, the image of a compact subset `K ⊆ X` under an `s`-ward
continuous map (`0 < s`) on `K` is compact. -/
theorem IsCompact.image_of_isSWardContinuousOn [FirstCountableTopology X] {s : ℕ} (hs : 0 < s)
    {f : X → X} {K : Set X} (hK : IsCompact K) (hf : IsSWardContinuousOn n s f K) :
    IsCompact (f '' K) := hK.image_of_continuousOn (hf.continuousOn hs)

/-- The range of a domain-intrinsic `s`-ward continuous map `g : ↥A → X` on an `s`-ward compact
subset `A ⊆ X` is `s`-ward compact. -/
theorem IsSWardCompact.range_of_isSWardContinuousSub {s : ℕ} {A : Set X} {g : ↥A → X}
    (hA : IsSWardCompact n s A) (hg : IsSWardContinuousSub n s g) :
    IsSWardCompact n s (Set.range g) := by
  rw [isSWardCompact_def] at hA ⊢
  rw [isSWardContinuousSub_def] at hg
  intro t ht
  choose x hx using ht
  obtain ⟨φ, hφ_mono, hφ_qc⟩ := hA (fun k ↦ (x k : X)) (fun k ↦ (x k).2)
  exact ⟨φ, hφ_mono, (funext fun k ↦ (hx (φ k)).symm : t ∘ φ = fun k ↦ g (x (φ k))) ▸
    hg (x ∘ φ) hφ_qc⟩

/-- In a first-countable `n`-normed space, the range of a domain-intrinsic `s`-ward continuous map
(`0 < s`) on a compact subset `A ⊆ X` is compact. -/
theorem IsCompact.range_of_isSWardContinuousSub [FirstCountableTopology X] {s : ℕ} (hs : 0 < s)
    {A : Set X} {g : ↥A → X} (hA : IsCompact A) (hg : IsSWardContinuousSub n s g) :
    IsCompact (Set.range g) := by
  have : CompactSpace ↥A := isCompact_iff_compactSpace.mp hA
  exact isCompact_range (hg.continuous hs)

/-- Every map `f : X → X` that is uniformly continuous on `A ⊆ X` is `s`-ward continuous on `A`. -/
theorem UniformContinuousOn.isSWardContinuousOn (s : ℕ) {f : X → X} {A : Set X}
    (hf : UniformContinuousOn f A) : IsSWardContinuousOn n s f A := by
  rw [isSWardContinuousOn_def]
  intro x hxA hqc
  rw [isSQuasiCauchy_iff_eps] at hqc ⊢
  intro ν ε hε
  obtain ⟨F, δ, hδ, hF⟩ := (NNormedSpace.uniformContinuousOn_iff (n := n)).mp hf ν ε hε
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp
    (F.eventually_all.mpr fun μ _ ↦ Filter.eventually_atTop.mpr (hqc μ δ hδ))
  exact ⟨k₀, fun k hk ↦ hF (x (k + s)) (hxA (k + s)) (x k) (hxA k) (hk₀ k hk)⟩

/-- Every uniformly continuous map `g : ↥A → X` is `s`-ward continuous. -/
theorem uniformContinuous_isSWardContinuousSub {s : ℕ} {A : Set X} {g : ↥A → X}
    (hg : UniformContinuous g) : IsSWardContinuousSub n s g := by
  rw [isSWardContinuousSub_iff_extendSub (n := n) g]
  exact UniformContinuousOn.isSWardContinuousOn s
    (uniformContinuousOn_iff_restrict.mpr (by rwa [domRestrict_extendSub]))

private lemma isSWardContinuousOn_of_tendstoUniformlyOn_frequently {ι : Type*} {l : Filter ι}
    {s : ℕ} {F : ι → X → X} {f : X → X} {A : Set X}
    (hF : ∃ᶠ t in l, IsSWardContinuousOn n s (F t) A)
    (hunif : TendstoUniformlyOn F f l A) : IsSWardContinuousOn n s f A := by
  rw [isSWardContinuousOn_def]
  intro x hxA hqc
  rw [isSQuasiCauchy_iff_eps]
  intro ν ε hε
  have hε3 : 0 < ε / 3 := by positivity
  have hev := (NNormedSpace.tendstoUniformlyOn_iff (m := n)).mp hunif ν (ε / 3) hε3
  obtain ⟨N, hFN, hN_unif⟩ := (hF.and_eventually hev).exists
  obtain ⟨k₀, hk₀⟩ := (isSQuasiCauchy_iff_eps (n := n)).mp
    ((isSWardContinuousOn_def s (F N) A).mp hFN x hxA hqc) ν (ε / 3) hε3
  refine ⟨k₀, fun k hk ↦ ?_⟩
  let d₁ := f (x (k + s)) - F N (x (k + s))
  let d₂ := fwdDiff s (F N ∘ x) k
  let d₃ := F N (x k) - f (x k)
  have h1 : nnorm (n := n) (nnormCons d₁ ν) < ε / 3 := by
    rw [nnorm_nnormCons_sub_comm]; exact hN_unif (x (k + s)) (hxA (k + s))
  rw [show fwdDiff s (f ∘ x) k = d₁ + d₂ + d₃ by
    simp only [fwdDiff_def, Function.comp_apply, d₁, d₂, d₃]; abel]
  linarith [nnorm_nnormCons_add_le (n := n) (d₁ + d₂) d₃ ν,
    nnorm_nnormCons_add_le (n := n) d₁ d₂ ν, hk₀ k hk, hN_unif (x k) (hxA k)]

private lemma isSWardContinuousSub_of_tendstoUniformly_frequently {ι : Type*} {l : Filter ι}
    {s : ℕ} {A : Set X} {F : ι → ↥A → X} {g : ↥A → X}
    (hF : ∃ᶠ t in l, IsSWardContinuousSub n s (F t))
    (hunif : TendstoUniformly F g l) : IsSWardContinuousSub n s g := by
  rw [isSWardContinuousSub_iff_extendSub (n := n) g]
  have hunifOn : TendstoUniformlyOn (fun t ↦ extendSub (F t)) (extendSub g) l A := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    have hcomp1 : (fun t (x : ↥A) ↦ extendSub (F t) ↑x) = F := by
      ext t ⟨y, hy⟩; simp [extendSub, hy]
    have hcomp2 : extendSub g ∘ ((↑) : ↥A → X) = g := by
      ext ⟨y, hy⟩; simp [extendSub, hy]
    rwa [hcomp1, hcomp2]
  exact isSWardContinuousOn_of_tendstoUniformlyOn_frequently
    (hF.mono fun _ ht ↦ (isSWardContinuousSub_iff_extendSub (n := n) _).mp ht) hunifOn

/-- The uniform limit on `A` of `s`-ward continuous maps on `A` is `s`-ward continuous on `A`. -/
theorem TendstoUniformlyOn.isSWardContinuousOn {s : ℕ} {F : ℕ → X → X} {f : X → X} {A : Set X}
    (hF : ∀ t, IsSWardContinuousOn n s (F t) A)
    (hunif : TendstoUniformlyOn F f Filter.atTop A) : IsSWardContinuousOn n s f A :=
  isSWardContinuousOn_of_tendstoUniformlyOn_frequently
    (Filter.Eventually.of_forall hF).frequently hunif

/-- The uniform limit of `s`-ward continuous maps `↥A → X` is `s`-ward continuous. -/
theorem tendstoUniformly_isSWardContinuousSub {s : ℕ} {A : Set X} {F : ℕ → ↥A → X}
    {g : ↥A → X} (hF : ∀ t, IsSWardContinuousSub n s (F t))
    (hunif : TendstoUniformly F g Filter.atTop) : IsSWardContinuousSub n s g :=
  isSWardContinuousSub_of_tendstoUniformly_frequently
    (Filter.Eventually.of_forall hF).frequently hunif

/-- In `X →ᵤ[{A}] X`, the set of `s`-ward continuous maps on `A` is closed. -/
theorem isClosed_sWardContinuousOn_uniformOnFun (s : ℕ) (A : Set X) :
    IsClosed {f : X →ᵤ[{A}] X | IsSWardContinuousOn n s (UniformOnFun.toFun {A} f) A} := by
  refine isClosed_iff_forall_filter.2 fun f l _ hl hfl ↦ ?_
  rw [← Filter.tendsto_id', UniformOnFun.tendsto_iff_tendstoUniformlyOn] at hfl
  exact isSWardContinuousOn_of_tendstoUniformlyOn_frequently
    (Filter.Eventually.frequently (Filter.le_principal_iff.mp hl)) (hfl A (Set.mem_singleton A))

/-- For first-countable `X` (`0 < s`), `s`-ward continuous maps in `X →ᵤ[{A}] X` are continuous. -/
theorem sWardContinuousOn_uniformOnFun_subset_continuousOn [FirstCountableTopology X] {s : ℕ}
    (hs : 0 < s) (A : Set X) :
    {f : X →ᵤ[{A}] X | IsSWardContinuousOn n s (UniformOnFun.toFun {A} f) A} ⊆
      {f : X →ᵤ[{A}] X | ContinuousOn (UniformOnFun.toFun {A} f) A} :=
  fun _ hf ↦ hf.continuousOn hs

/-- In `{f : X →ᵤ[{A}] X // ContinuousOn ...}`, the `s`-ward continuous maps form a closed set. -/
theorem isClosed_sWardContinuousOn_continuousOn_uniformOn (s : ℕ) (A : Set X) :
    IsClosed {f : {f : X →ᵤ[{A}] X // ContinuousOn (UniformOnFun.toFun {A} f) A} |
      IsSWardContinuousOn n s (UniformOnFun.toFun {A} f.1) A} :=
  (isClosed_sWardContinuousOn_uniformOnFun (n := n) s A).preimage continuous_subtype_val

/-- When `Set.range f` spans `X`, `IsSWardContinuousOn` matches `IsImageAuxSWardContinuousOn`. -/
theorem isSWardContinuousOn_iff_isImageAuxSWardContinuousOn_of_span_range_eq_top {s : ℕ}
    {f : X → X} {A : Set X} (hspan : Submodule.span ℝ (Set.range f) = ⊤) :
    IsSWardContinuousOn n s f A ↔ IsImageAuxSWardContinuousOn n s f A := by
  refine ⟨IsSWardContinuousOn.isImageAuxSWardContinuousOn, fun h ↦ ?_⟩
  rw [isSWardContinuousOn_def]
  intro x hxA hqc
  rw [isSQuasiCauchy_def, NNormedSpace.forall_tendsto_nnormCons_iff_of_span_eq_top (n := n) hspan]
  intro w
  choose μ hμ using fun i : Fin (n - 1) ↦ (w i).2
  rw [show (fun i : Fin (n - 1) ↦ (w i : X)) = fun i ↦ f (μ i) from funext fun i ↦ (hμ i).symm]
  exact (isImageAuxSWardContinuousOn_def s f A).mp h x hxA hqc μ

/-- For surjective `f : X → X`, `IsSWardContinuousOn` matches `IsImageAuxSWardContinuousOn`. -/
theorem isSWardContinuousOn_iff_isImageAuxSWardContinuousOn_of_surjective {s : ℕ}
    {f : X → X} {A : Set X} (hf : Function.Surjective f) :
    IsSWardContinuousOn n s f A ↔ IsImageAuxSWardContinuousOn n s f A :=
  isSWardContinuousOn_iff_isImageAuxSWardContinuousOn_of_span_range_eq_top
    (by rw [hf.range_eq, Submodule.span_univ])

end MainTheorems

/-- The topology of uniform convergence on `A` induced on `C(↥A, X)` via `UniformFun.ofFun`. -/
@[expose, instance_reducible]
def continuousMapUniformTopology {X : Type*} [UniformSpace X] (A : Set X) :
    TopologicalSpace C(↥A, X) :=
  TopologicalSpace.induced (fun f : C(↥A, X) ↦ UniformFun.ofFun ⇑f) inferInstance
/-- Definitional unfolding of `continuousMapUniformTopology`. -/
theorem continuousMapUniformTopology_def {X : Type*} [UniformSpace X] (A : Set X) :
    continuousMapUniformTopology A =
      TopologicalSpace.induced (fun f : C(↥A, X) ↦ UniformFun.ofFun ⇑f) inferInstance := rfl

/-- `{f : C(↥A, X) | IsSWardContinuousSub n s ⇑f}` is closed for `continuousMapUniformTopology`. -/
theorem isClosed_sWardContinuousSub_continuousMap {n : ℕ} {X : Type*} [AddCommGroup X]
    [Module ℝ X] [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X] (s : ℕ) (A : Set X) :
    @IsClosed C(↥A, X) (continuousMapUniformTopology A)
      {f : C(↥A, X) | IsSWardContinuousSub n s ⇑f} := by
  rw [continuousMapUniformTopology_def, isClosed_induced_iff]
  refine ⟨{g : ↥A →ᵤ X | IsSWardContinuousSub n s (UniformFun.toFun g)},
    isClosed_iff_forall_filter.2 fun g l _ hl hgl ↦ ?_, rfl⟩
  rw [← Filter.tendsto_id', UniformFun.tendsto_iff_tendstoUniformly] at hgl
  exact isSWardContinuousSub_of_tendstoUniformly_frequently
    (Filter.Eventually.frequently (Filter.le_principal_iff.mp hl)) hgl

/-- For compact `A`, `{f : C(↥A, X) | IsSWardContinuousSub n s ⇑f}` is closed in `C(↥A, X)`. -/
theorem isClosed_sWardContinuousSub_compactOpen_of_isCompact {n : ℕ} {X : Type*}
    [AddCommGroup X] [Module ℝ X] [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X]
    (s : ℕ) {A : Set X} (hA : IsCompact A) :
    IsClosed {f : C(↥A, X) | IsSWardContinuousSub n s ⇑f} := by
  have : CompactSpace ↥A := isCompact_iff_compactSpace.mp hA
  refine isClosed_iff_forall_filter.2 fun f l _ hl hfl ↦ ?_
  rw [← Filter.tendsto_id', ContinuousMap.tendsto_iff_tendstoUniformly] at hfl
  exact isSWardContinuousSub_of_tendstoUniformly_frequently
    (Filter.Eventually.frequently (Filter.le_principal_iff.mp hl)) hfl

end Papers.arxiv_2211_16026
