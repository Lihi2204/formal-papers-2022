module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Keurti, Hsiao-Ru Pan, Michel
   Besserve, Benjamin F. Grewe, Bernhard Schölkopf, "Homomorphism Autoencoder -- Learning Group
   Structured Representations from Observed Transitions", arXiv:2207.12067 (v3),
   https://arxiv.org/abs/2207.12067v3. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Papers.arxiv_2207_12067.GroupRepresentations
public import Papers.arxiv_2207_12067.Losses

import Mathlib.Analysis.Complex.Tietze
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Bases
import Mathlib.Topology.TietzeExtension

/-!
# Theoretical Foundations of the Homomorphism Autoencoder (`arXiv:2207.12067v3`)

This module formalizes Assumption 1 and the core analytic foundations of Section 4 and Appendix B.1
of Hamza Keurti, Hsiao-Ru Pan, Michel Besserve, Benjamin F. Grewe, and Bernhard Schölkopf,
*"Homomorphism Autoencoder -- Learning Group Structured Representations from Observed Transitions"*
(`arXiv:2207.12067v3`):

1. **Generative rollouts (`rolloutStates`, `rolloutObs`, `stepTriple`)**: deterministic
   world-state trajectories `w_{i+1} = g_i • w_i`, induced observation trajectories `o_i = b(w_i)`,
   and step projections `(w_t, g_t, g_{t+1})`.
2. **Assumption 1 (`IsLinearWorldAction`)**: `m : W → Wstar` is a smooth embedding into a
   finite-dimensional real vector space intertwining the world-state `G`-action with a continuous
   injective linear representation `ρstar : G →ₜ* (Wstar →L[ℝ] Wstar)ˣ`, from which continuity of
   the group action (`continuousSMul_of_isLinearWorldAction`) and the inverse action law
   `g • w = m⁻¹(ρstar g (m w))` follow automatically.
3. **Zero-loss continuous competitor via Tietze extension (`exists_zero_loss_competitor`)**:
   whenever `Module.finrank ℝ Wstar ≤ Module.finrank ℝ Z` (in particular for `Z = Wstar`),
   extending `ι ∘ m ∘ b⁻¹` and `b ∘ m⁻¹ ∘ π` via Tietze extension produces continuous `(ρ₀, h₀, d₀)`
   achieving exact zero multi-step prediction and reconstruction loss on every rollout.
4. **Support-vanishing theorem (`eq_zero_on_support_of_integral_eq_zero`)**: if a continuous
   nonnegative function of `(w_t, g_t, g_{t+1})` is bounded by a loss with zero expectation under a
   trajectory distribution whose step-`t` pushforward has a continuous density `p` with respect to
   `μ × μ_G × μ_G` supported on `S_i × G × G`, then it vanishes identically on `S_i × G × G`.
5. **Proposition 4 (`prop:inject`)**: `prop_inject_general`, `prop_inject`, `prop_inject_univ` —
   continuous minimizers of the expected 0-step reconstruction loss satisfy `d (h (b w)) = b w`
   for all `w ∈ S_i` and hence `h` is injective on `b '' S_i`.
6. **Proposition 2 (`prop:gmap`)**: `prop_gmap`, `prop_gmap_univ` — given the ground-truth
   representation `ρstar`, continuous minimizers of the expected 1-step prediction loss are
   group-structured (equivariant on `S_i`).

The main two-step representation theorem (Proposition 1, `prop:twosteps`) builds on this module in
`Papers.arxiv_2207_12067.TwoStepRepresentation`.

## Main declarations

* `rolloutStates`, `rolloutStates_zero`, `rolloutStates_succ`, `continuous_rolloutStates`,
  `rolloutObs`, `rolloutObs_apply`, `continuous_rolloutObs`, `stepTriple`, `continuous_stepTriple`.
* `IsLinearWorldAction`, `isLinearWorldAction_iff`, `continuousSMul_of_isLinearWorldAction`,
  `smul_eq_invFun_of_isLinearWorldAction`.
* `exists_continuous_linear_retraction_of_finrank_le`, `exists_zero_loss_competitor`.
* `eq_zero_on_support_of_integral_eq_zero`.
* `prop_inject_general`, `prop_inject`, `prop_inject_univ`.
* `prop_gmap`, `prop_gmap_univ`.

## Source correspondence

* Section 4 (`assum:linearworld`, `main.tex` lines 500–502): `IsLinearWorldAction`,
  `continuousSMul_of_isLinearWorldAction`, `smul_eq_invFun_of_isLinearWorldAction`.
* Appendix B.1 (`prop:inject`, `supplement.tex` lines 390–418): `prop_inject_general`,
  `prop_inject`, `prop_inject_univ`.
* Appendix B.1 (`prop:gmap`, `supplement.tex` lines 341–375): `prop_gmap`, `prop_gmap_univ`.
-/

@[expose] public section

namespace Papers.arxiv_2207_12067

open MeasureTheory Manifold
open scoped ContDiff Manifold ENNReal

/-! ### Generative Rollout Trajectories -/

section GenerativeRollouts

/-- World-state trajectory `(w₀, g₀ • w₀, g₁ • g₀ • w₀, ...)` generated deterministically from an
initial state `w₀ : W` and an action sequence `g : Fin n → G` (Section 2.1, Section 4). -/
def rolloutStates {G W : Type*} [SMul G W] {n : ℕ}
    (w₀ : W) (g : Fin n → G) : Fin (n + 1) → W :=
  Fin.induction w₀ (fun i w ↦ g i • w)

/-- At step `0`, the world-state rollout starts at `w₀`. -/
@[simp, grind =]
theorem rolloutStates_zero {G W : Type*} [SMul G W] {n : ℕ}
    (w₀ : W) (g : Fin n → G) :
    rolloutStates w₀ g 0 = w₀ := by
  simp [rolloutStates]

/-- At successor step `i.succ`, the world-state rollout applies `g i` to `rolloutStates w₀ g i`. -/
@[simp, grind =]
theorem rolloutStates_succ {G W : Type*} [SMul G W] {n : ℕ}
    (w₀ : W) (g : Fin n → G) (i : Fin n) :
    rolloutStates w₀ g i.succ = g i • rolloutStates w₀ g i.castSucc := by
  simp [rolloutStates]

/-- One-step transition identity at any valid index `t` with `t + 1 ≤ n`. -/
theorem rolloutStates_add_one {G W : Type*} [SMul G W] {n : ℕ}
    (w₀ : W) (g : Fin n → G) {t : ℕ} (ht : t + 1 ≤ n) :
    rolloutStates w₀ g ⟨t + 1, by omega⟩ =
      g ⟨t, by omega⟩ • rolloutStates w₀ g ⟨t, by omega⟩ :=
  rolloutStates_succ w₀ g ⟨t, by omega⟩

/-- Two-step transition identity at any valid index `t` with `t + 2 ≤ n`. -/
theorem rolloutStates_add_two {G W : Type*} [SMul G W] {n : ℕ}
    (w₀ : W) (g : Fin n → G) {t : ℕ} (ht : t + 2 ≤ n) :
    rolloutStates w₀ g ⟨t + 2, by omega⟩ =
      g ⟨t + 1, by omega⟩ • (g ⟨t, by omega⟩ • rolloutStates w₀ g ⟨t, by omega⟩) := by
  rw [rolloutStates_add_one w₀ g (t := t + 1) (by omega),
    rolloutStates_add_one w₀ g (t := t) (by omega)]

/-- Each coordinate of `rolloutStates` depends continuously on `(w₀, g)` under a continuous group
action. -/
theorem continuous_rolloutStates_eval {G W : Type*} [TopologicalSpace G] [TopologicalSpace W]
    [SMul G W] [ContinuousSMul G W] (n : ℕ) (j : Fin (n + 1)) :
    Continuous (fun p : W × (Fin n → G) ↦ rolloutStates p.1 p.2 j) := by
  induction j using Fin.induction with
  | zero =>
    simpa only [rolloutStates_zero] using continuous_fst
  | succ i ih =>
    convert ((continuous_apply i).comp continuous_snd).smul ih using 1
    funext p
    exact rolloutStates_succ p.1 p.2 i

/-- The world-state rollout map `(w₀, g) ↦ rolloutStates w₀ g` is continuous. -/
theorem continuous_rolloutStates {G W : Type*} [TopologicalSpace G] [TopologicalSpace W]
    [SMul G W] [ContinuousSMul G W] (n : ℕ) :
    Continuous (fun p : W × (Fin n → G) ↦ rolloutStates p.1 p.2) :=
  continuous_pi (continuous_rolloutStates_eval n)

/-- Observation trajectory `o_j = b (w_j)` generated from `(w₀, g)` by the generative map
`b : W → O`. -/
def rolloutObs {G W O : Type*} [SMul G W] {n : ℕ}
    (b : W → O) (w₀ : W) (g : Fin n → G) : Fin (n + 1) → O :=
  b ∘ rolloutStates w₀ g

/-- Definitional unfolding of `rolloutObs`. -/
theorem rolloutObs_def {G W O : Type*} [SMul G W] {n : ℕ}
    (b : W → O) (w₀ : W) (g : Fin n → G) :
    rolloutObs b w₀ g = b ∘ rolloutStates w₀ g :=
  rfl

/-- Evaluation of `rolloutObs b w₀ g` at step `j`. -/
@[simp, grind =]
theorem rolloutObs_apply {G W O : Type*} [SMul G W] {n : ℕ}
    (b : W → O) (w₀ : W) (g : Fin n → G) (j : Fin (n + 1)) :
    rolloutObs b w₀ g j = b (rolloutStates w₀ g j) :=
  rfl

/-- The observation rollout map `(w₀, g) ↦ rolloutObs b w₀ g` is continuous whenever `b` is
continuous and the group action is continuous. -/
theorem continuous_rolloutObs {G W O : Type*} [TopologicalSpace G] [TopologicalSpace W]
    [TopologicalSpace O] [SMul G W] [ContinuousSMul G W]
    {b : W → O} (hb : Continuous b) (n : ℕ) :
    Continuous (fun p : W × (Fin n → G) ↦ rolloutObs b p.1 p.2) :=
  continuous_pi fun j ↦ hb.comp (continuous_rolloutStates_eval n j)

/-- Projection of a generative rollout `(w₀, g)` onto the step-`t` state-action triple
`(w_t, g_t, g_{t+1})` (Appendix B.1, `prop:twosteps`). -/
def stepTriple {G W : Type*} [SMul G W] {n : ℕ}
    (t : ℕ) (ht : t + 2 ≤ n) (p : W × (Fin n → G)) : W × G × G :=
  (rolloutStates p.1 p.2 ⟨t, by omega⟩, p.2 ⟨t, by omega⟩, p.2 ⟨t + 1, by omega⟩)

/-- Definitional unfolding of `stepTriple`. -/
theorem stepTriple_def {G W : Type*} [SMul G W] {n : ℕ}
    (t : ℕ) (ht : t + 2 ≤ n) (p : W × (Fin n → G)) :
    stepTriple t ht p =
      (rolloutStates p.1 p.2 ⟨t, by omega⟩, p.2 ⟨t, by omega⟩, p.2 ⟨t + 1, by omega⟩) :=
  rfl

/-- The step-`t` triple projection `stepTriple t ht` is continuous under a continuous group action.
-/
theorem continuous_stepTriple {G W : Type*} [TopologicalSpace G] [TopologicalSpace W]
    [SMul G W] [ContinuousSMul G W] {n : ℕ} (t : ℕ) (ht : t + 2 ≤ n) :
    Continuous (stepTriple (G := G) (W := W) t ht) :=
  (continuous_rolloutStates_eval n ⟨t, by omega⟩).prodMk <|
    ((continuous_apply (⟨t, by omega⟩ : Fin n)).comp continuous_snd).prodMk
      ((continuous_apply (⟨t + 1, by omega⟩ : Fin n)).comp continuous_snd)

/-- The all-subsequence `N`-step latent prediction loss along generative rollouts depends
continuously on `(w₀, g)`. -/
theorem continuous_subseqPredLoss_rollout {G W O Z : Type*} [TopologicalSpace G]
    [TopologicalSpace W] [TopologicalSpace O] [SMul G W] [ContinuousSMul G W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {b : W → O} (hb : Continuous b) {ρ : G → Z →L[ℝ] Z} (hρ : Continuous ρ)
    {h : O → Z} (hh : Continuous h) (n N : ℕ) :
    Continuous (fun q : W × (Fin n → G) ↦ subseqPredLoss N ρ h (rolloutObs b q.1 q.2) q.2) := by
  refine continuous_finsetSum Finset.univ fun t _ ↦ continuous_finsetSum Finset.univ fun j _ ↦ ?_
  have hnext : Continuous (fun q : W × (Fin n → G) ↦
      h (b (rolloutStates q.1 q.2 ⟨t.val + j.succ.val, by omega⟩))) :=
    hh.comp (hb.comp (continuous_rolloutStates_eval n ⟨t.val + j.succ.val, by omega⟩))
  have hinit : Continuous (fun q : W × (Fin n → G) ↦
      h (b (rolloutStates q.1 q.2 ⟨t.val, by omega⟩))) :=
    hh.comp (hb.comp (continuous_rolloutStates_eval n ⟨t.val, by omega⟩))
  have hact : Continuous (fun q : W × (Fin n → G) ↦ sliceAct N q.2 t) :=
    continuous_pi fun i ↦
      (continuous_apply (⟨t.val + i.val, by omega⟩ : Fin n)).comp continuous_snd
  have hop : Continuous (fun q : W × (Fin n → G) ↦ prefixProd ρ (sliceAct N q.2 t) j.succ) :=
    ((continuous_apply j.succ).comp (continuous_prefixProd hρ N)).comp hact
  have hpred : Continuous (fun q : W × (Fin n → G) ↦
      prefixProd ρ (sliceAct N q.2 t) j.succ
        (h (b (rolloutStates q.1 q.2 ⟨t.val, by omega⟩)))) := by
    convert (ContinuousLinearMap.apply ℝ Z).continuous₂.comp (hinit.prodMk hop) using 1
    rfl
  exact ((hnext.sub hpred).norm).pow 2

/-- The all-subsequence `N`-step reconstruction loss along generative rollouts depends
continuously on `(w₀, g)`. -/
theorem continuous_subseqReconLoss_rollout {G W O Z : Type*} [TopologicalSpace G]
    [TopologicalSpace W] [NormedAddCommGroup O] [SMul G W] [ContinuousSMul G W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {b : W → O} (hb : Continuous b) {ρ : G → Z →L[ℝ] Z} (hρ : Continuous ρ)
    {h : O → Z} (hh : Continuous h) {d : Z → O} (hd : Continuous d) (n N : ℕ) :
    Continuous (fun q : W × (Fin n → G) ↦ subseqReconLoss N ρ h d (rolloutObs b q.1 q.2) q.2) := by
  refine continuous_finsetSum Finset.univ fun t _ ↦ continuous_finsetSum Finset.univ fun j _ ↦ ?_
  have hobs : Continuous (fun q : W × (Fin n → G) ↦
      b (rolloutStates q.1 q.2 ⟨t.val + j.val, by omega⟩)) :=
    hb.comp (continuous_rolloutStates_eval n ⟨t.val + j.val, by omega⟩)
  have hinit : Continuous (fun q : W × (Fin n → G) ↦
      h (b (rolloutStates q.1 q.2 ⟨t.val, by omega⟩))) :=
    hh.comp (hb.comp (continuous_rolloutStates_eval n ⟨t.val, by omega⟩))
  have hact : Continuous (fun q : W × (Fin n → G) ↦ sliceAct N q.2 t) :=
    continuous_pi fun i ↦
      (continuous_apply (⟨t.val + i.val, by omega⟩ : Fin n)).comp continuous_snd
  have hop : Continuous (fun q : W × (Fin n → G) ↦ prefixProd ρ (sliceAct N q.2 t) j) :=
    ((continuous_apply j).comp (continuous_prefixProd hρ N)).comp hact
  have hpred : Continuous (fun q : W × (Fin n → G) ↦
      d (prefixProd ρ (sliceAct N q.2 t) j (h (b (rolloutStates q.1 q.2 ⟨t.val, by omega⟩))))) := by
    refine hd.comp ?_
    convert (ContinuousLinearMap.apply ℝ Z).continuous₂.comp (hinit.prodMk hop) using 1
    rfl
  exact ((hobs.sub hpred).norm).pow 2

end GenerativeRollouts

/-! ### Assumption 1: Standard Linearizable Action on World States -/

section AssumptionOne

/-- Assumption 1 ("Standard action on world states", Section 4): the map `m : W → Wstar` is a
smooth embedding (diffeomorphic onto its image) into a real normed space `Wstar`, `ρstar : G →ₜ*
(Wstar →L[ℝ] Wstar)ˣ` is a continuous injective linear representation, and the action of `G` on `W`
corresponds to linear action by `ρstar` on `Wstar`: `m (g • w) = ρstar g (m w)`. -/
def IsLinearWorldAction {EW HW : Type*} [NormedAddCommGroup EW] [NormedSpace ℝ EW]
    [TopologicalSpace HW] (IW : ModelWithCorners ℝ EW HW)
    {G W Wstar : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace W] [ChartedSpace HW W] [MulAction G W]
    [NormedAddCommGroup Wstar] [NormedSpace ℝ Wstar]
    (m : W → Wstar) (ρstar : G →ₜ* (Wstar →L[ℝ] Wstar)ˣ) : Prop :=
  Manifold.IsSmoothEmbedding IW 𝓘(ℝ, Wstar) ∞ m ∧
    Function.Injective ρstar ∧
    ∀ (g : G) (w : W), m (g • w) = (ρstar g : Wstar →L[ℝ] Wstar) (m w)

@[simp, grind =]
theorem isLinearWorldAction_iff {EW HW : Type*} [NormedAddCommGroup EW] [NormedSpace ℝ EW]
    [TopologicalSpace HW] {IW : ModelWithCorners ℝ EW HW}
    {G W Wstar : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace W] [ChartedSpace HW W] [MulAction G W]
    [NormedAddCommGroup Wstar] [NormedSpace ℝ Wstar]
    {m : W → Wstar} {ρstar : G →ₜ* (Wstar →L[ℝ] Wstar)ˣ} :
    IsLinearWorldAction IW m ρstar ↔
      Manifold.IsSmoothEmbedding IW 𝓘(ℝ, Wstar) ∞ m ∧
        Function.Injective ρstar ∧
        ∀ (g : G) (w : W), m (g • w) = (ρstar g : Wstar →L[ℝ] Wstar) (m w) :=
  Iff.rfl

/-- Under Assumption 1 (`IsLinearWorldAction`), the `G`-action on `W` is automatically jointly
continuous (`ContinuousSMul G W`). -/
theorem continuousSMul_of_isLinearWorldAction {EW HW : Type*} [NormedAddCommGroup EW]
    [NormedSpace ℝ EW] [TopologicalSpace HW] {IW : ModelWithCorners ℝ EW HW}
    {G W Wstar : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace W] [ChartedSpace HW W] [MulAction G W]
    [NormedAddCommGroup Wstar] [NormedSpace ℝ Wstar]
    {m : W → Wstar} {ρstar : G →ₜ* (Wstar →L[ℝ] Wstar)ˣ}
    (hact : IsLinearWorldAction IW m ρstar) :
    ContinuousSMul G W := by
  refine ⟨?_⟩
  rw [hact.1.isEmbedding.continuous_iff]
  have hcomp : m ∘ (fun p : G × W ↦ p.1 • p.2) =
      fun p : G × W ↦ (ρstar p.1 : Wstar →L[ℝ] Wstar) (m p.2) := by
    funext ⟨g, w⟩
    exact hact.2.2 g w
  rw [hcomp]
  have hρ : Continuous (fun p : G × W ↦ (ρstar p.1 : Wstar →L[ℝ] Wstar)) :=
    (Units.continuous_val.comp ρstar.continuous).comp continuous_fst
  have hm : Continuous (fun p : G × W ↦ m p.2) :=
    hact.1.contMDiff.continuous.comp continuous_snd
  convert (ContinuousLinearMap.apply ℝ Wstar).continuous₂.comp (hm.prodMk hρ) using 1
  rfl

/-- Under Assumption 1 (`IsLinearWorldAction`), the action satisfies the explicit inverse formula
`g • w = m⁻¹ (ρstar g (m w))` via `Function.invFun m`. -/
theorem smul_eq_invFun_of_isLinearWorldAction {EW HW : Type*} [NormedAddCommGroup EW]
    [NormedSpace ℝ EW] [TopologicalSpace HW] {IW : ModelWithCorners ℝ EW HW}
    {G W Wstar : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace W] [ChartedSpace HW W] [MulAction G W] [Nonempty W]
    [NormedAddCommGroup Wstar] [NormedSpace ℝ Wstar]
    {m : W → Wstar} {ρstar : G →ₜ* (Wstar →L[ℝ] Wstar)ˣ}
    (hact : IsLinearWorldAction IW m ρstar) (g : G) (w : W) :
    g • w = Function.invFun m ((ρstar g : Wstar →L[ℝ] Wstar) (m w)) := by
  rw [← hact.2.2 g w, Function.leftInverse_invFun hact.1.isEmbedding.injective]

end AssumptionOne

/-! ### Continuous Zero-Loss Competitor via Tietze Extension -/

section ZeroLossCompetitor

/-- Whenever `Module.finrank ℝ Wstar ≤ Module.finrank ℝ Z` for finite-dimensional real normed
spaces, there exist continuous linear maps `ι : Wstar →L[ℝ] Z` and `π : Z →L[ℝ] Wstar` satisfying
`π ∘L ι = id`. -/
theorem exists_continuous_linear_retraction_of_finrank_le
    {Wstar Z : Type*} [NormedAddCommGroup Wstar] [NormedSpace ℝ Wstar] [FiniteDimensional ℝ Wstar]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (hdim : Module.finrank ℝ Wstar ≤ Module.finrank ℝ Z) :
    ∃ (ι : Wstar →L[ℝ] Z) (π : Z →L[ℝ] Wstar),
      π.comp ι = ContinuousLinearMap.id ℝ Wstar := by
  classical
  let eW : Wstar ≃ₗ[ℝ] (Fin (Module.finrank ℝ Wstar) → ℝ) :=
    (Module.finBasis ℝ Wstar).equivFun
  let eZ : Z ≃ₗ[ℝ] (Fin (Module.finrank ℝ Z) → ℝ) :=
    (Module.finBasis ℝ Z).equivFun
  let emb : (Fin (Module.finrank ℝ Wstar) → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ Z) → ℝ) :=
    { toFun v j := if hj : j.val < Module.finrank ℝ Wstar then v ⟨j.val, hj⟩ else 0
      map_add' u v := by
        ext j
        dsimp only [Pi.add_apply]
        split_ifs <;> simp
      map_smul' r v := by
        ext j
        dsimp only [Pi.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }
  let proj : (Fin (Module.finrank ℝ Z) → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ Wstar) → ℝ) :=
    { toFun u i := u ⟨i.val, lt_of_lt_of_le i.isLt hdim⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let ι : Wstar →L[ℝ] Z :=
    (eZ.symm.toLinearMap.comp (emb.comp eW.toLinearMap)).toContinuousLinearMap
  let π : Z →L[ℝ] Wstar :=
    (eW.symm.toLinearMap.comp (proj.comp eZ.toLinearMap)).toContinuousLinearMap
  refine ⟨ι, π, ?_⟩
  ext x
  have hpe : proj (emb (eW x)) = eW x := by
    ext i
    simp [proj, emb, i.isLt]
  change eW.symm (proj (eZ (eZ.symm (emb (eW x))))) = x
  rw [eZ.apply_symm_apply, hpe, eW.symm_apply_apply]

/-- Under Assumption 1 and a smooth embedding `b : W → O` on compact `W`, if
`Module.finrank ℝ Wstar ≤ Module.finrank ℝ Z`, then there exist continuous maps
`(ρ₀, h₀, d₀)` on `(O, G, Z)` that are `G`-equivariant on `W`, satisfy `d₀ (h₀ (b w)) = b w`,
and achieve exact zero multi-step prediction and reconstruction loss on every rollout. -/
theorem exists_zero_loss_competitor
    {EW HW : Type*} [NormedAddCommGroup EW] [NormedSpace ℝ EW]
    [TopologicalSpace HW] {IW : ModelWithCorners ℝ EW HW}
    {G W O Wstar Z : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace W] [ChartedSpace HW W] [CompactSpace W] [MulAction G W]
    [NormedAddCommGroup O] [NormedSpace ℝ O] [FiniteDimensional ℝ O]
    [NormedAddCommGroup Wstar] [NormedSpace ℝ Wstar] [FiniteDimensional ℝ Wstar]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {b : W → O} {m : W → Wstar} {ρstar : G →ₜ* (Wstar →L[ℝ] Wstar)ˣ}
    (hb : Manifold.IsSmoothEmbedding IW 𝓘(ℝ, O) ∞ b)
    (hact : IsLinearWorldAction IW m ρstar)
    (hdim : Module.finrank ℝ Wstar ≤ Module.finrank ℝ Z) :
    ∃ (ρ₀ : G → Z →L[ℝ] Z) (h₀ : O → Z) (d₀ : Z → O),
      Continuous ρ₀ ∧ Continuous h₀ ∧ Continuous d₀ ∧
      (∀ (g : G) (w : W), h₀ (b (g • w)) = ρ₀ g (h₀ (b w))) ∧
      (∀ (w : W), d₀ (h₀ (b w)) = b w) ∧
      (∀ (N n : ℕ) (w₀ : W) (g : Fin n → G),
        subseqPredLoss N ρ₀ h₀ (rolloutObs b w₀ g) g = 0) ∧
      (∀ (k n : ℕ) (w₀ : W) (g : Fin n → G),
        subseqReconLoss k ρ₀ h₀ d₀ (rolloutObs b w₀ g) g = 0) := by
  obtain ⟨ι, π, hπι⟩ := exists_continuous_linear_retraction_of_finrank_le hdim
  have hι_inj : Function.Injective ι := by
    intro x y hxy
    have := congrArg π hxy
    simpa only [← ContinuousLinearMap.comp_apply, hπι, ContinuousLinearMap.id_apply] using this
  have hb_closed : Topology.IsClosedEmbedding b :=
    hb.contMDiff.continuous.isClosedEmbedding hb.isEmbedding.injective
  have hιm_closed : Topology.IsClosedEmbedding (ι ∘ m) :=
    (ι.continuous.comp hact.1.contMDiff.continuous).isClosedEmbedding
      (hι_inj.comp hact.1.isEmbedding.injective)
  obtain ⟨h₀, hh₀_eq⟩ := ContinuousMap.exists_extension' hb_closed
    ⟨ι ∘ m, ι.continuous.comp hact.1.contMDiff.continuous⟩
  obtain ⟨d₀, hd₀_eq⟩ := ContinuousMap.exists_extension' hιm_closed
    ⟨b, hb.contMDiff.continuous⟩
  let Q : Z →L[ℝ] Z := ContinuousLinearMap.id ℝ Z - ι.comp π
  let ρ₀ : G → Z →L[ℝ] Z := fun g ↦ (ι.comp ((ρstar g : Wstar →L[ℝ] Wstar).comp π)) + Q
  have hρ₀_cont : Continuous ρ₀ := by
    have hcomp1 : Continuous (fun g : G ↦ (ρstar g : Wstar →L[ℝ] Wstar).comp π) :=
      (ContinuousLinearMap.precomp Wstar π).continuous.comp
        (Units.continuous_val.comp ρstar.continuous)
    have hcomp2 : Continuous (fun g : G ↦ ι.comp ((ρstar g : Wstar →L[ℝ] Wstar).comp π)) :=
      (ContinuousLinearMap.postcomp Z ι).continuous.comp hcomp1
    exact hcomp2.add continuous_const
  have hh₀_on : ∀ w : W, h₀ (b w) = ι (m w) := fun w ↦ congrFun hh₀_eq w
  have hd₀_on : ∀ w : W, d₀ (h₀ (b w)) = b w := fun w ↦ by
    rw [hh₀_on w]
    exact congrFun hd₀_eq w
  have heq : ∀ (g : G) (w : W), h₀ (b (g • w)) = ρ₀ g (h₀ (b w)) := by
    intro g w
    have hπ_ι : π (ι (m w)) = m w := by
      rw [← ContinuousLinearMap.comp_apply, hπι, ContinuousLinearMap.id_apply]
    have hQ : Q (ι (m w)) = 0 := by
      simp [Q, hπ_ι]
    rw [hh₀_on (g • w), hact.2.2 g w, hh₀_on w]
    simp [ρ₀, hπ_ι, hQ]
  refine ⟨ρ₀, h₀, d₀, hρ₀_cont, h₀.continuous, d₀.continuous, heq, hd₀_on, ?_, ?_⟩
  · intro N n w₀ g
    exact subseqPredLoss_eq_zero_of_equivariant N (fun i ↦ rolloutStates_succ w₀ g i) heq
  · intro k n w₀ g
    exact subseqReconLoss_eq_zero_of_equivariant k (fun i ↦ rolloutStates_succ w₀ g i) heq hd₀_on

end ZeroLossCompetitor

/-! ### Support-Vanishing Lemma under Manifold Density and Haar Measure -/

section SupportVanishing

/-- If `F : W × (Fin n → G) → ℝ` is continuous, nonnegative, dominates `ψ ∘ stepTriple t ht` for a
continuous nonnegative `ψ : W × G × G → ℝ`, and has zero integral under a finite Borel measure `ν`
whose `stepTriple t ht`-pushforward has continuous nonnegative density `p` with respect to
`μ × μ_G × μ_G` (with `μ.IsOpenPosMeasure` and `μ_G.IsHaarMeasure`) and support
`tsupport p = S_i ×ˢ Set.univ ×ˢ Set.univ`, then `ψ` vanishes identically on `S_i × G × G`. -/
theorem eq_zero_on_support_of_integral_eq_zero
    {EW HW : Type*} [NormedAddCommGroup EW] [NormedSpace ℝ EW]
    [TopologicalSpace HW] {IW : ModelWithCorners ℝ EW HW}
    {G W Wstar : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace W] [ChartedSpace HW W] [CompactSpace W]
    [MeasurableSpace W] [BorelSpace W] [MulAction G W]
    [NormedAddCommGroup Wstar] [NormedSpace ℝ Wstar] [FiniteDimensional ℝ Wstar]
    {m : W → Wstar} {ρstar : G →ₜ* (Wstar →L[ℝ] Wstar)ˣ}
    (hact : IsLinearWorldAction IW m ρstar)
    {n t : ℕ} (ht : t + 2 ≤ n)
    (ν : Measure (W × (Fin n → G))) [IsFiniteMeasure ν]
    (μ : Measure W) [μ.IsOpenPosMeasure]
    (μ_G : Measure G) [μ_G.IsHaarMeasure]
    {p : W × G × G → ℝ} (hp_cont : Continuous p) (hp_nonneg : ∀ x, 0 ≤ p x)
    {S_i : Set W}
    (hdist : ν.map (stepTriple t ht) =
      (μ.prod (μ_G.prod μ_G)).withDensity (fun x ↦ ENNReal.ofReal (p x)))
    (hsupp : tsupport p = S_i ×ˢ Set.univ ×ˢ Set.univ)
    {F : W × (Fin n → G) → ℝ} (hF_cont : Continuous F) (hF_nonneg : ∀ q, 0 ≤ F q)
    (hF_int : ∫ q, F q ∂ν = 0)
    {ψ : W × G × G → ℝ} (hψ_cont : Continuous ψ) (hψ_nonneg : ∀ x, 0 ≤ ψ x)
    (hψ_le : ∀ q, ψ (stepTriple t ht q) ≤ F q) :
    ∀ w ∈ S_i, ∀ g₁ g₂ : G, ψ (w, g₁, g₂) = 0 := by
  have : ContinuousSMul G W := continuousSMul_of_isLinearWorldAction hact
  have hρ_closed : Topology.IsClosedEmbedding (fun g : G ↦ (ρstar g : Wstar →L[ℝ] Wstar)) :=
    (Units.continuous_val.comp ρstar.continuous).isClosedEmbedding
      (Units.val_injective.comp hact.2.1)
  have : SecondCountableTopology G := hρ_closed.isInducing.secondCountableTopology
  have : SecondCountableTopology W := hact.1.isEmbedding.isInducing.secondCountableTopology
  have hF_integrable : Integrable F ν := hF_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace F)
  have hF_ae : F =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg hF_nonneg hF_integrable).mp hF_int
  have hψ_comp_ae : ∀ᵐ q ∂ν, ψ (stepTriple t ht q) = 0 := by
    filter_upwards [hF_ae] with q hq
    rw [Pi.zero_apply] at hq
    exact le_antisymm (hq ▸ hψ_le q) (hψ_nonneg (stepTriple t ht q))
  have hstep_meas : Measurable (stepTriple (G := G) (W := W) t ht) :=
    (continuous_stepTriple t ht).measurable
  have hψ_map_ae : ∀ᵐ x ∂(ν.map (stepTriple t ht)), ψ x = 0 := by
    rw [ae_map_iff hstep_meas.aemeasurable
      (measurableSet_eq_fun hψ_cont.measurable measurable_const)]
    exact hψ_comp_ae
  rw [hdist] at hψ_map_ae
  have hdens_meas : Measurable (fun x : W × G × G ↦ ENNReal.ofReal (p x)) :=
    ENNReal.measurable_ofReal.comp hp_cont.measurable
  rw [ae_withDensity_iff hdens_meas] at hψ_map_ae
  let U : Set (W × G × G) := Function.support p
  have hU_open : IsOpen U := by
    have hU_eq : U = {x : W × G × G | 0 < p x} := by
      ext x
      simp only [U, Function.mem_support, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ lt_of_le_of_ne (hp_nonneg x) (Ne.symm h), ne_of_gt⟩
    rw [hU_eq]
    exact isOpen_lt continuous_const hp_cont
  have hψ_ae_U : ψ =ᵐ[(μ.prod (μ_G.prod μ_G)).restrict U] 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hU_open.measurableSet]
    filter_upwards [hψ_map_ae] with x hx hxU
    have hpos : 0 < p x := lt_of_le_of_ne (hp_nonneg x) (Ne.symm hxU)
    exact hx (ENNReal.ofReal_pos.mpr hpos).ne'
  have hψ_on_U : Set.EqOn ψ 0 U :=
    Measure.eqOn_open_of_ae_eq hψ_ae_U hU_open hψ_cont.continuousOn continuous_const.continuousOn
  have hclosed : IsClosed {x : W × G × G | ψ x = 0} := isClosed_eq hψ_cont continuous_const
  have hsub_tsupp : tsupport p ⊆ {x : W × G × G | ψ x = 0} :=
    closure_minimal hψ_on_U hclosed
  intro w hw g₁ g₂
  have hmem : (w, g₁, g₂) ∈ tsupport p := by
    rw [hsupp]
    exact ⟨hw, trivial, trivial⟩
  exact hsub_tsupp hmem

end SupportVanishing

/-! ### Proposition 4 (`prop:inject`): Zero-Step Reconstruction Enforces Injectivity -/

section PropositionInject

private lemma continuous_subseqReconLoss_zero_rollout
    {G W O Z : Type*} [TopologicalSpace G] [TopologicalSpace W] [NormedAddCommGroup O]
    [SMul G W] [ContinuousSMul G W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {b : W → O} (hb : Continuous b) (ρ : G → Z →L[ℝ] Z)
    {h : O → Z} (hh : Continuous h) {d : Z → O} (hd : Continuous d) (n : ℕ) :
    Continuous (fun q : W × (Fin n → G) ↦ subseqReconLoss 0 ρ h d (rolloutObs b q.1 q.2) q.2) := by
  have heq : (fun q : W × (Fin n → G) ↦ subseqReconLoss 0 ρ h d (rolloutObs b q.1 q.2) q.2) =
      fun q ↦ ∑ s : Fin (n + 1 - 0),
        ‖b (rolloutStates q.1 q.2 ⟨s.val, by omega⟩) -
          d (h (b (rolloutStates q.1 q.2 ⟨s.val, by omega⟩)))‖ ^ 2 := by
    funext q
    simp [subseqReconLoss_def, reconLoss_def]
  rw [heq]
  refine continuous_finsetSum Finset.univ fun s _ ↦ ?_
  have ho : Continuous (fun q : W × (Fin n → G) ↦ b (rolloutStates q.1 q.2 ⟨s.val, by omega⟩)) :=
    hb.comp (continuous_rolloutStates_eval n ⟨s.val, by omega⟩)
  exact ((ho.sub (hd.comp (hh.comp ho))).norm).pow 2

/-- Generalized Proposition 4 (`prop:inject`): under Assumption 1, a smooth embedding `b : W → O`,
and a trajectory distribution whose step-`t` pushforward has continuous density supported on
`S_i × G × G`, if `Module.finrank ℝ Wstar ≤ Module.finrank ℝ Z`, then any continuous `(h, d)`
minimizing the expected 0-step reconstruction loss satisfies `d (h (b w)) = b w` for all `w ∈ S_i`
and hence `h` is injective on `b '' S_i`. -/
theorem prop_inject_general
    {EW HW : Type*} [NormedAddCommGroup EW] [NormedSpace ℝ EW]
    [TopologicalSpace HW] {IW : ModelWithCorners ℝ EW HW}
    {G W O Wstar Z : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace W] [ChartedSpace HW W] [CompactSpace W]
    [MeasurableSpace W] [BorelSpace W] [MulAction G W]
    [NormedAddCommGroup O] [NormedSpace ℝ O] [FiniteDimensional ℝ O]
    [NormedAddCommGroup Wstar] [NormedSpace ℝ Wstar] [FiniteDimensional ℝ Wstar]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {b : W → O} {m : W → Wstar} {ρstar : G →ₜ* (Wstar →L[ℝ] Wstar)ˣ}
    (hb : Manifold.IsSmoothEmbedding IW 𝓘(ℝ, O) ∞ b)
    (hact : IsLinearWorldAction IW m ρstar)
    (hdim : Module.finrank ℝ Wstar ≤ Module.finrank ℝ Z)
    {n t : ℕ} (ht : t + 2 ≤ n)
    (ν : Measure (W × (Fin n → G))) [IsFiniteMeasure ν]
    (μ : Measure W) [μ.IsOpenPosMeasure]
    (μ_G : Measure G) [μ_G.IsHaarMeasure]
    {p : W × G × G → ℝ} (hp_cont : Continuous p) (hp_nonneg : ∀ x, 0 ≤ p x)
    {S_i : Set W}
    (hdist : ν.map (stepTriple t ht) =
      (μ.prod (μ_G.prod μ_G)).withDensity (fun x ↦ ENNReal.ofReal (p x)))
    (hsupp : tsupport p = S_i ×ˢ Set.univ ×ˢ Set.univ)
    (ρ : G → Z →L[ℝ] Z)
    {h : O → Z} {d : Z → O} (hh : Continuous h) (hd : Continuous d)
    (hmin : ∀ (h' : O → Z) (d' : Z → O), Continuous h' → Continuous d' →
      ∫ q, subseqReconLoss 0 ρ h d (rolloutObs b q.1 q.2) q.2 ∂ν ≤
        ∫ q, subseqReconLoss 0 ρ h' d' (rolloutObs b q.1 q.2) q.2 ∂ν) :
    (∀ w ∈ S_i, d (h (b w)) = b w) ∧ Set.InjOn h (b '' S_i) := by
  have : ContinuousSMul G W := continuousSMul_of_isLinearWorldAction hact
  obtain ⟨_, h₀, d₀, _, hh₀, hd₀, _, hd₀_on, _, _⟩ :=
    exists_zero_loss_competitor hb hact hdim
  have hcomp_zero : ∀ q : W × (Fin n → G),
      subseqReconLoss 0 ρ h₀ d₀ (rolloutObs b q.1 q.2) q.2 = 0 := by
    intro q
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [reconLoss_eq_zero_iff]
    intro j
    fin_cases j
    simp [hd₀_on]
  have hle0 : ∫ q, subseqReconLoss 0 ρ h d (rolloutObs b q.1 q.2) q.2 ∂ν ≤ 0 := by
    have hle := hmin h₀ d₀ hh₀ hd₀
    simp only [hcomp_zero, integral_zero] at hle
    exact hle
  have hge0 : 0 ≤ ∫ q, subseqReconLoss 0 ρ h d (rolloutObs b q.1 q.2) q.2 ∂ν :=
    integral_nonneg fun q ↦ subseqReconLoss_nonneg 0 ρ h d (rolloutObs b q.1 q.2) q.2
  have hint_zero : ∫ q, subseqReconLoss 0 ρ h d (rolloutObs b q.1 q.2) q.2 ∂ν = 0 :=
    le_antisymm hle0 hge0
  let F : W × (Fin n → G) → ℝ := fun q ↦ subseqReconLoss 0 ρ h d (rolloutObs b q.1 q.2) q.2
  have hb_cont : Continuous b := hb.contMDiff.continuous
  have hF_cont : Continuous F := continuous_subseqReconLoss_zero_rollout hb_cont ρ hh hd n
  let ψ : W × G × G → ℝ := fun x ↦ ‖b x.1 - d (h (b x.1))‖ ^ 2
  have hψ_cont : Continuous ψ :=
    (((hb_cont.comp continuous_fst).sub
      (hd.comp (hh.comp (hb_cont.comp continuous_fst)))).norm).pow 2
  have hψ_le : ∀ q : W × (Fin n → G), ψ (stepTriple t ht q) ≤ F q := by
    intro q
    let s : Fin (n + 1 - 0) := ⟨t, by omega⟩
    have hterm : reconLoss ρ h d (sliceObs 0 (rolloutObs b q.1 q.2) s)
        (sliceAct 0 q.2 s) ≤ F q :=
      Finset.single_le_sum (f := fun u : Fin (n + 1 - 0) ↦
        reconLoss ρ h d (sliceObs 0 (rolloutObs b q.1 q.2) u) (sliceAct 0 q.2 u))
        (fun u _ ↦ reconLoss_nonneg ρ h d _ _) (Finset.mem_univ s)
    have hj0 : ‖sliceObs 0 (rolloutObs b q.1 q.2) s 0 -
        d (prefixProd ρ (sliceAct 0 q.2 s) 0 (h (sliceObs 0 (rolloutObs b q.1 q.2) s 0)))‖ ^ 2 ≤
        reconLoss ρ h d (sliceObs 0 (rolloutObs b q.1 q.2) s) (sliceAct 0 q.2 s) :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin 1))
    have hEq : ψ (stepTriple t ht q) = ‖sliceObs 0 (rolloutObs b q.1 q.2) s 0 -
        d (prefixProd ρ (sliceAct 0 q.2 s) 0 (h (sliceObs 0 (rolloutObs b q.1 q.2) s 0)))‖ ^ 2 := by
      simp [ψ, stepTriple_def, s]
    rw [hEq]
    exact hj0.trans hterm
  have hvanish := eq_zero_on_support_of_integral_eq_zero hact ht ν μ μ_G
    hp_cont hp_nonneg hdist hsupp hF_cont
    (fun q ↦ subseqReconLoss_nonneg 0 ρ h d _ _) hint_zero
    hψ_cont (fun _ ↦ sq_nonneg _) hψ_le
  have hleft_inv : ∀ w ∈ S_i, d (h (b w)) = b w := by
    intro w hw
    have h0 := hvanish w hw 1 1
    simp only [ψ, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h0
    exact h0.symm
  refine ⟨hleft_inv, ?_⟩
  rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ heq
  rw [← hleft_inv w₁ hw₁, ← hleft_inv w₂ hw₂, heq]

/-- Proposition 4 (`prop:inject`) on latent space `Z = Wstar`: continuous minimizers `(h, d)` of
the expected 0-step reconstruction loss satisfy `d (h (b w)) = b w` for all `w ∈ S_i` and `h` is
injective on `b '' S_i`. -/
theorem prop_inject
    {EW HW : Type*} [NormedAddCommGroup EW] [NormedSpace ℝ EW]
    [TopologicalSpace HW] {IW : ModelWithCorners ℝ EW HW}
    {G W O Wstar : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace W] [ChartedSpace HW W] [CompactSpace W]
    [MeasurableSpace W] [BorelSpace W] [MulAction G W]
    [NormedAddCommGroup O] [NormedSpace ℝ O] [FiniteDimensional ℝ O]
    [NormedAddCommGroup Wstar] [NormedSpace ℝ Wstar] [FiniteDimensional ℝ Wstar]
    {b : W → O} {m : W → Wstar} {ρstar : G →ₜ* (Wstar →L[ℝ] Wstar)ˣ}
    (hb : Manifold.IsSmoothEmbedding IW 𝓘(ℝ, O) ∞ b)
    (hact : IsLinearWorldAction IW m ρstar)
    {n t : ℕ} (ht : t + 2 ≤ n)
    (ν : Measure (W × (Fin n → G))) [IsFiniteMeasure ν]
    (μ : Measure W) [μ.IsOpenPosMeasure]
    (μ_G : Measure G) [μ_G.IsHaarMeasure]
    {p : W × G × G → ℝ} (hp_cont : Continuous p) (hp_nonneg : ∀ x, 0 ≤ p x)
    {S_i : Set W}
    (hdist : ν.map (stepTriple t ht) =
      (μ.prod (μ_G.prod μ_G)).withDensity (fun x ↦ ENNReal.ofReal (p x)))
    (hsupp : tsupport p = S_i ×ˢ Set.univ ×ˢ Set.univ)
    (ρ : G → Wstar →L[ℝ] Wstar)
    {h : O → Wstar} {d : Wstar → O} (hh : Continuous h) (hd : Continuous d)
    (hmin : ∀ (h' : O → Wstar) (d' : Wstar → O), Continuous h' → Continuous d' →
      ∫ q, subseqReconLoss 0 ρ h d (rolloutObs b q.1 q.2) q.2 ∂ν ≤
        ∫ q, subseqReconLoss 0 ρ h' d' (rolloutObs b q.1 q.2) q.2 ∂ν) :
    (∀ w ∈ S_i, d (h (b w)) = b w) ∧ Set.InjOn h (b '' S_i) :=
  prop_inject_general hb hact le_rfl ht ν μ μ_G hp_cont hp_nonneg hdist hsupp ρ hh hd hmin

/-- Specialization of Proposition 4 (`prop:inject`) to full support `S_i = Set.univ`: `h` is
injective on the entire observation manifold `Set.range b`. -/
theorem prop_inject_univ
    {EW HW : Type*} [NormedAddCommGroup EW] [NormedSpace ℝ EW]
    [TopologicalSpace HW] {IW : ModelWithCorners ℝ EW HW}
    {G W O Wstar : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace W] [ChartedSpace HW W] [CompactSpace W]
    [MeasurableSpace W] [BorelSpace W] [MulAction G W]
    [NormedAddCommGroup O] [NormedSpace ℝ O] [FiniteDimensional ℝ O]
    [NormedAddCommGroup Wstar] [NormedSpace ℝ Wstar] [FiniteDimensional ℝ Wstar]
    {b : W → O} {m : W → Wstar} {ρstar : G →ₜ* (Wstar →L[ℝ] Wstar)ˣ}
    (hb : Manifold.IsSmoothEmbedding IW 𝓘(ℝ, O) ∞ b)
    (hact : IsLinearWorldAction IW m ρstar)
    {n t : ℕ} (ht : t + 2 ≤ n)
    (ν : Measure (W × (Fin n → G))) [IsFiniteMeasure ν]
    (μ : Measure W) [μ.IsOpenPosMeasure]
    (μ_G : Measure G) [μ_G.IsHaarMeasure]
    {p : W × G × G → ℝ} (hp_cont : Continuous p) (hp_nonneg : ∀ x, 0 ≤ p x)
    (hdist : ν.map (stepTriple t ht) =
      (μ.prod (μ_G.prod μ_G)).withDensity (fun x ↦ ENNReal.ofReal (p x)))
    (hsupp : tsupport p = Set.univ ×ˢ Set.univ ×ˢ Set.univ)
    (ρ : G → Wstar →L[ℝ] Wstar)
    {h : O → Wstar} {d : Wstar → O} (hh : Continuous h) (hd : Continuous d)
    (hmin : ∀ (h' : O → Wstar) (d' : Wstar → O), Continuous h' → Continuous d' →
      ∫ q, subseqReconLoss 0 ρ h d (rolloutObs b q.1 q.2) q.2 ∂ν ≤
        ∫ q, subseqReconLoss 0 ρ h' d' (rolloutObs b q.1 q.2) q.2 ∂ν) :
    Set.InjOn h (Set.range b) := by
  have hres := (prop_inject hb hact ht ν μ μ_G hp_cont hp_nonneg hdist hsupp ρ hh hd hmin).2
  simpa only [Set.image_univ] using hres

end PropositionInject

/-! ### Proposition 2 (`prop:gmap`): Ground-Truth Representation Gives Equivariance -/

section PropositionGMap

/-- Proposition 2 (`prop:gmap`, Appendix B.1): under Assumption 1, a smooth embedding `b : W → O`,
and a trajectory distribution whose step-`t` pushforward has continuous density supported on
`S_i × G × G`, if the ground-truth representation `ρstar` is known and a continuous encoder
`h : O → Wstar` minimizes the expected 1-step prediction loss `E[L_pred^1(ρstar, h)]`, then
`h ∘ b` is `ρstar`-equivariant on `S_i`. -/
theorem prop_gmap
    {EW HW : Type*} [NormedAddCommGroup EW] [NormedSpace ℝ EW]
    [TopologicalSpace HW] {IW : ModelWithCorners ℝ EW HW}
    {G W O Wstar : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace W] [ChartedSpace HW W] [CompactSpace W]
    [MeasurableSpace W] [BorelSpace W] [MulAction G W]
    [NormedAddCommGroup O] [NormedSpace ℝ O]
    [NormedAddCommGroup Wstar] [NormedSpace ℝ Wstar] [FiniteDimensional ℝ Wstar]
    {b : W → O} {m : W → Wstar} {ρstar : G →ₜ* (Wstar →L[ℝ] Wstar)ˣ}
    (hb : Manifold.IsSmoothEmbedding IW 𝓘(ℝ, O) ∞ b)
    (hact : IsLinearWorldAction IW m ρstar)
    {n t : ℕ} (ht : t + 2 ≤ n)
    (ν : Measure (W × (Fin n → G))) [IsFiniteMeasure ν]
    (μ : Measure W) [μ.IsOpenPosMeasure]
    (μ_G : Measure G) [μ_G.IsHaarMeasure]
    {p : W × G × G → ℝ} (hp_cont : Continuous p) (hp_nonneg : ∀ x, 0 ≤ p x)
    {S_i : Set W}
    (hdist : ν.map (stepTriple t ht) =
      (μ.prod (μ_G.prod μ_G)).withDensity (fun x ↦ ENNReal.ofReal (p x)))
    (hsupp : tsupport p = S_i ×ˢ Set.univ ×ˢ Set.univ)
    {h : O → Wstar} (hh : Continuous h)
    (hmin : ∀ h' : O → Wstar, Continuous h' →
      ∫ q, subseqPredLoss 1 (fun g ↦ (ρstar g : Wstar →L[ℝ] Wstar)) h
          (rolloutObs b q.1 q.2) q.2 ∂ν ≤
        ∫ q, subseqPredLoss 1 (fun g ↦ (ρstar g : Wstar →L[ℝ] Wstar)) h'
          (rolloutObs b q.1 q.2) q.2 ∂ν) :
    ∀ (g : G), ∀ w ∈ S_i, h (b (g • w)) = (ρstar g : Wstar →L[ℝ] Wstar) (h (b w)) := by
  have : ContinuousSMul G W := continuousSMul_of_isLinearWorldAction hact
  have hb_closed : Topology.IsClosedEmbedding b :=
    hb.contMDiff.continuous.isClosedEmbedding hb.isEmbedding.injective
  obtain ⟨h₀, hh₀_eq⟩ := ContinuousMap.exists_extension' hb_closed
    ⟨m, hact.1.contMDiff.continuous⟩
  have hh₀_on : ∀ w : W, h₀ (b w) = m w := fun w ↦ congrFun hh₀_eq w
  have hcomp_zero : ∀ q : W × (Fin n → G),
      subseqPredLoss 1 (fun g ↦ (ρstar g : Wstar →L[ℝ] Wstar)) h₀
        (rolloutObs b q.1 q.2) q.2 = 0 := fun q ↦
    subseqPredLoss_eq_zero_of_equivariant 1 (fun i ↦ rolloutStates_succ q.1 q.2 i) fun g w ↦ by
      rw [hh₀_on (g • w), hh₀_on w, hact.2.2 g w]
  have hle0 : ∫ q, subseqPredLoss 1 (fun g ↦ (ρstar g : Wstar →L[ℝ] Wstar)) h
      (rolloutObs b q.1 q.2) q.2 ∂ν ≤ 0 := by
    have hle := hmin h₀ h₀.continuous
    simp only [hcomp_zero, integral_zero] at hle
    exact hle
  have hge0 : 0 ≤ ∫ q, subseqPredLoss 1 (fun g ↦ (ρstar g : Wstar →L[ℝ] Wstar)) h
      (rolloutObs b q.1 q.2) q.2 ∂ν :=
    integral_nonneg fun q ↦ subseqPredLoss_nonneg 1 _ h (rolloutObs b q.1 q.2) q.2
  have hint_zero : ∫ q, subseqPredLoss 1 (fun g ↦ (ρstar g : Wstar →L[ℝ] Wstar)) h
      (rolloutObs b q.1 q.2) q.2 ∂ν = 0 :=
    le_antisymm hle0 hge0
  let ρop : G → Wstar →L[ℝ] Wstar := fun g ↦ (ρstar g : Wstar →L[ℝ] Wstar)
  have hρop : Continuous ρop := Units.continuous_val.comp ρstar.continuous
  let F : W × (Fin n → G) → ℝ := fun q ↦ subseqPredLoss 1 ρop h (rolloutObs b q.1 q.2) q.2
  have hb_cont : Continuous b := hb.contMDiff.continuous
  have hF_cont : Continuous F := continuous_subseqPredLoss_rollout hb_cont hρop hh n 1
  let ψ : W × G × G → ℝ := fun x ↦ ‖h (b (x.2.1 • x.1)) - ρop x.2.1 (h (b x.1))‖ ^ 2
  have hψ_cont : Continuous ψ := by
    have h1 : Continuous (fun x : W × G × G ↦ h (b (x.2.1 • x.1))) :=
      hh.comp (hb_cont.comp
        ((continuous_fst.comp continuous_snd).smul continuous_fst))
    have h2a : Continuous (fun x : W × G × G ↦ h (b x.1)) :=
      hh.comp (hb_cont.comp continuous_fst)
    have h2b : Continuous (fun x : W × G × G ↦ ρop x.2.1) :=
      hρop.comp (continuous_fst.comp continuous_snd)
    have h2 : Continuous (fun x : W × G × G ↦ ρop x.2.1 (h (b x.1))) := by
      convert (ContinuousLinearMap.apply ℝ Wstar).continuous₂.comp (h2a.prodMk h2b) using 1
      rfl
    exact ((h1.sub h2).norm).pow 2
  have hψ_le : ∀ q : W × (Fin n → G), ψ (stepTriple t ht q) ≤ F q := by
    intro q
    let s : Fin (n + 1 - 1) := ⟨t, by omega⟩
    have hterm : latentPredLoss ρop h (sliceObs 1 (rolloutObs b q.1 q.2) s)
        (sliceAct 1 q.2 s) ≤ F q :=
      Finset.single_le_sum (f := fun u : Fin (n + 1 - 1) ↦
        latentPredLoss ρop h (sliceObs 1 (rolloutObs b q.1 q.2) u) (sliceAct 1 q.2 u))
        (fun u _ ↦ latentPredLoss_nonneg ρop h _ _) (Finset.mem_univ s)
    have hj0 : ‖h (sliceObs 1 (rolloutObs b q.1 q.2) s (0 : Fin 1).succ) -
        prefixProd ρop (sliceAct 1 q.2 s) (0 : Fin 1).succ
          (h (sliceObs 1 (rolloutObs b q.1 q.2) s 0))‖ ^ 2 ≤
        latentPredLoss ρop h (sliceObs 1 (rolloutObs b q.1 q.2) s) (sliceAct 1 q.2 s) :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin 1))
    have hEq : ψ (stepTriple t ht q) =
        ‖h (sliceObs 1 (rolloutObs b q.1 q.2) s (0 : Fin 1).succ) -
          prefixProd ρop (sliceAct 1 q.2 s) (0 : Fin 1).succ
            (h (sliceObs 1 (rolloutObs b q.1 q.2) s 0))‖ ^ 2 := by
      have h1 : prefixProd ρop (sliceAct 1 q.2 s) (0 : Fin 1).succ = ρop (q.2 ⟨t, by omega⟩) :=
        prefixProd_one ρop (sliceAct 1 q.2 s)
      rw [h1]
      simp only [ψ, stepTriple_def, sliceObs_apply, rolloutObs_apply, s]
      have hsucc : rolloutStates q.1 q.2 ⟨t + 1, by omega⟩ =
          q.2 ⟨t, by omega⟩ • rolloutStates q.1 q.2 ⟨t, by omega⟩ :=
        rolloutStates_add_one q.1 q.2 (by omega)
      simp only [Fin.val_succ, Fin.val_zero, add_zero, hsucc]
    rw [hEq]
    exact hj0.trans hterm
  have hvanish := eq_zero_on_support_of_integral_eq_zero hact ht ν μ μ_G
    hp_cont hp_nonneg hdist hsupp hF_cont
    (fun q ↦ subseqPredLoss_nonneg 1 ρop h _ _) hint_zero
    hψ_cont (fun _ ↦ sq_nonneg _) hψ_le
  intro g w hw
  have h0 := hvanish w hw g 1
  simp only [ψ, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h0
  exact h0

/-- Specialization of Proposition 2 (`prop:gmap`) to full support `S_i = Set.univ`: `(ρstar, h)`
is a group-structured representation `IsGroupStructured b h ρstar.toMonoidHom` on all of `W`. -/
theorem prop_gmap_univ
    {EW HW : Type*} [NormedAddCommGroup EW] [NormedSpace ℝ EW]
    [TopologicalSpace HW] {IW : ModelWithCorners ℝ EW HW}
    {G W O Wstar : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace W] [ChartedSpace HW W] [CompactSpace W]
    [MeasurableSpace W] [BorelSpace W] [MulAction G W]
    [NormedAddCommGroup O] [NormedSpace ℝ O]
    [NormedAddCommGroup Wstar] [NormedSpace ℝ Wstar] [FiniteDimensional ℝ Wstar]
    {b : W → O} {m : W → Wstar} {ρstar : G →ₜ* (Wstar →L[ℝ] Wstar)ˣ}
    (hb : Manifold.IsSmoothEmbedding IW 𝓘(ℝ, O) ∞ b)
    (hact : IsLinearWorldAction IW m ρstar)
    {n t : ℕ} (ht : t + 2 ≤ n)
    (ν : Measure (W × (Fin n → G))) [IsFiniteMeasure ν]
    (μ : Measure W) [μ.IsOpenPosMeasure]
    (μ_G : Measure G) [μ_G.IsHaarMeasure]
    {p : W × G × G → ℝ} (hp_cont : Continuous p) (hp_nonneg : ∀ x, 0 ≤ p x)
    (hdist : ν.map (stepTriple t ht) =
      (μ.prod (μ_G.prod μ_G)).withDensity (fun x ↦ ENNReal.ofReal (p x)))
    (hsupp : tsupport p = Set.univ ×ˢ Set.univ ×ˢ Set.univ)
    {h : O → Wstar} (hh : Continuous h)
    (hmin : ∀ h' : O → Wstar, Continuous h' →
      ∫ q, subseqPredLoss 1 (fun g ↦ (ρstar g : Wstar →L[ℝ] Wstar)) h
          (rolloutObs b q.1 q.2) q.2 ∂ν ≤
        ∫ q, subseqPredLoss 1 (fun g ↦ (ρstar g : Wstar →L[ℝ] Wstar)) h'
          (rolloutObs b q.1 q.2) q.2 ∂ν) :
    IsGroupStructured b h ρstar.toMonoidHom :=
  fun g w ↦ prop_gmap hb hact ht ν μ μ_G hp_cont hp_nonneg hdist hsupp hh hmin g w (Set.mem_univ w)

end PropositionGMap

end Papers.arxiv_2207_12067
