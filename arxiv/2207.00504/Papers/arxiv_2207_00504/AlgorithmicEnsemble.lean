module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Braunstein, Louise Budzynski,
   Stefano Crotti, Federico Ricci-Tersenghi, "The closest vector problem and the
   zero-temperature p-spin landscape for lossy compression", arXiv:2207.00504 (v1),
   https://arxiv.org/abs/2207.00504, DOI: https://doi.org/10.1103/PhysRevE.106.054101. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.TannerGraph
public import PaperLib.InformationTheory.Coding.TannerGraph.Basic
public import PaperLib.Probability.ConfigurationModel.Basic
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2207_00504.BeliefPropagation
public import Papers.arxiv_2207_00504.Deg2MaxSum
public import Papers.arxiv_2207_00504.Model
public import Papers.arxiv_2207_00504.SparseBasisLR

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Instance Ensembles, Decimation, Reinforcement, and Survey Propagation

This module formalizes the random graph/source ensemble `G_n(Λ, P)` and algorithmic procedures
of Braunstein–Budzynski–Crotti–Ricci-Tersenghi (`arXiv:2207.00504v1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Uniform source fields**: i.i.d. uniform binary source vector `uniformSourcePMF` /
   `uniformSourceProb`, vanishing first moment (`uniformSpin_expectation_zero`), and Kronecker
   delta pairwise correlation (`uniformSpin_pairwise_corr`).
2. **Degree profiles and bipartite configuration model**: `HasDegreeProfile`, constraint density
   `designAlpha`, `hasDegreeProfile_card_ratio`, `BipartitePairing`, `BipartitePairing.IsSimple`,
   `bipartiteConfigProb`, factorial counting (`card_bipartitePairing_eq_factorial`), and a simple
   `(2, 2)`-regular bipartite witness.
3. **Locally tree-like neighborhoods**: `ballNodes`, `IsLocallyTreeLikeAt`, monotonicity, global
   acyclicity implication, and a `K_{2,2}` separation witness (`r = 1` vs `r = 4`).
4. **Leaf-removal systematic completion**: `LeafRemovalOrder.completeFromIndep`, codeword
   membership, uniqueness from independent variables, and expansion in `L.basisVector`.
5. **BP decimation and Max-Sum rounding**: `bpBias`, `bpDecimateSelect`, `bpDecimateFieldUpdate`,
   and unconditional codeword rounding `msIndepRounding`.
6. **Max-Sum reinforcement**: `reinforceFieldsStep`, `reinforceSchedule`, `reinforceFieldsOrbit`,
   sign-preserving polarization (`reinforceFieldsStep_spin_agree`), and belief-zero fixed points.
7. **Survey Propagation (zero-`T` 1RSB)**: finite-`J` domains `spDomain` and sharp `spVarDomain`,
   integer soft-`J` Max-Sum operators `fVarMSInt` and `fFactorMSInt`, SP updates (`spVarStep`,
   `spFactorStep`), normalization, and trivial RS Dirac embedding `isSPFixedPoint_dirac_of_softMS`.

## Source correspondence

* `sections/definitions.tex:52-74`: uniform source, `HasDegreeProfile`, `designAlpha`,
  bipartite configuration model, and `IsLocallyTreeLikeAt`.
* `sections/definitions.tex:169-184`: `LeafRemovalOrder.completeFromIndep`, `bpBias`,
  `bpDecimateSelect`, `bpDecimateFieldUpdate`.
* `sections/deg2_results.tex:34-35`: `msIndepRounding`.
* `sections/definitions.tex:185-196`: `reinforceFieldsStep`, `reinforceSchedule`,
  `reinforceFieldsOrbit`.
* `sections/definitions.tex:198-200`, `sections/cavity_method_equations.tex:285-292`:
  `spDomain`, `spVarDomain`, `spVarStep`, `spFactorStep`, `IsSPFixedPoint`,
  `isSPFixedPoint_dirac_of_softMS`.
-/

public section

namespace Papers.arxiv_2207_00504

open CodingTheory Finset Matrix ProbabilityTheory

/-! ### 1. Uniform Source Fields and Spin Correlations -/

section UniformSource

private lemma uniformSourcePMF_sum (V : Type*) [Fintype V] [DecidableEq V] :
    ∑ _ : V → ZMod 2, ((2 : ENNReal) ^ Fintype.card V)⁻¹ = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul]
  have hne0 : (2 : ENNReal) ^ Fintype.card V ≠ 0 := by simp
  have hneTop : (2 : ENNReal) ^ Fintype.card V ≠ ⊤ := by simp
  exact_mod_cast ENNReal.mul_inv_cancel hne0 hneTop

/-- Uniform `PMF` over binary source vectors `y : V → ZMod 2`. -/
noncomputable def uniformSourcePMF (V : Type*) [Fintype V] : PMF (V → ZMod 2) := by
  classical
  exact PMF.ofFintype (fun _ : V → ZMod 2 ↦ ((2 : ENNReal) ^ Fintype.card V)⁻¹)
    (uniformSourcePMF_sum V)

/-- Definitional unfolding of `uniformSourcePMF`. -/
theorem uniformSourcePMF_def (V : Type*) [Fintype V] :
    ⇑(uniformSourcePMF V) = fun _ : V → ZMod 2 ↦ ((2 : ENNReal) ^ Fintype.card V)⁻¹ := by
  ext y
  classical
  simp [uniformSourcePMF]

/-- Pointwise evaluation of `uniformSourcePMF`. -/
@[simp, grind =]
theorem uniformSourcePMF_apply (V : Type*) [Fintype V] (y : V → ZMod 2) :
    uniformSourcePMF V y = ((2 : ENNReal) ^ Fintype.card V)⁻¹ := by
  rw [uniformSourcePMF_def]

/-- Real-valued probability `2^{-|V|}` of a binary source vector `y : V → ZMod 2`. -/
noncomputable def uniformSourceProb (V : Type*) [Fintype V] (y : V → ZMod 2) : ℝ :=
  (uniformSourcePMF V).toProbDist y

/-- Definitional unfolding of `uniformSourceProb`. -/
theorem uniformSourceProb_def (V : Type*) [Fintype V] :
    uniformSourceProb V = fun y ↦ (uniformSourcePMF V).toProbDist y := by rfl

/-- Exact uniform probability `2^{-|V|}` on `V → ZMod 2`. -/
theorem uniformSourceProb_eq (V : Type*) [Fintype V] (y : V → ZMod 2) :
    uniformSourceProb V y = ((2 : ℝ) ^ Fintype.card V)⁻¹ := by
  rw [uniformSourceProb_def]
  dsimp only
  rw [PMF.toProbDist_apply, uniformSourcePMF_apply, ENNReal.toReal_inv]
  have hcast : ((2 : ENNReal) ^ Fintype.card V).toReal = (2 : ℝ) ^ Fintype.card V := by
    rw [ENNReal.toReal_pow]; simp
  rw [hcast]

/-- Pointwise evaluation of `uniformSourceProb`. -/
@[simp, grind =]
theorem uniformSourceProb_apply (V : Type*) [Fintype V] (y : V → ZMod 2) :
    uniformSourceProb V y = ((2 : ℝ) ^ Fintype.card V)⁻¹ :=
  uniformSourceProb_eq V y

/-- `uniformSourceProb V` is a finite probability distribution on `V → ZMod 2`. -/
theorem isProbDist_uniformSourceProb (V : Type*) [Fintype V] [DecidableEq V] :
    IsProbDist (uniformSourceProb V) :=
  (uniformSourcePMF V).isProbDist_toProbDist

private noncomputable def flipBitEquiv {V : Type*} [DecidableEq V] (i : V) :
    (V → ZMod 2) ≃ (V → ZMod 2) where
  toFun y := Function.update y i (y i + 1)
  invFun y := Function.update y i (y i + 1)
  left_inv y := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [add_assoc, show (1 + 1 : ZMod 2) = 0 by decide]
    · simp [hj]
  right_inv y := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [add_assoc, show (1 + 1 : ZMod 2) = 0 by decide]
    · simp [hj]

private lemma spinOfBit_flipBitEquiv {V : Type*} [DecidableEq V] (i : V) (y : V → ZMod 2) :
    spinOfBit (flipBitEquiv i y i) = -spinOfBit (y i) := by
  change spinOfBit (Function.update y i (y i + 1) i) = -spinOfBit (y i)
  rw [Function.update_self, spinOfBit_add, spinOfBit_one, mul_neg_one]

/-- Every uniform source spin `s_i = (-1)^{y_i}` has expectation `0`. -/
theorem uniformSpin_expectation_zero (V : Type*) [Fintype V] [DecidableEq V] (i : V) :
    ∑ y : V → ZMod 2, uniformSourceProb V y * spinOfBit (y i) = 0 := by
  simp_rw [uniformSourceProb_apply, ← Finset.mul_sum]
  have hsum : ∑ y : V → ZMod 2, spinOfBit (y i) = 0 := by
    have heq : ∑ y : V → ZMod 2, spinOfBit (y i) =
        ∑ y : V → ZMod 2, spinOfBit (flipBitEquiv i y i) :=
      (Fintype.sum_equiv (flipBitEquiv i) _ _ fun _ ↦ rfl).symm
    simp_rw [spinOfBit_flipBitEquiv, Finset.sum_neg_distrib] at heq
    linarith
  rw [hsum, mul_zero]

/-- Uniform source spins `s_i = (-1)^{y_i}` are uncorrelated: `E[s_i s_j] = δ_{i, j}`. -/
theorem uniformSpin_pairwise_corr (V : Type*) [Fintype V] [DecidableEq V] (i j : V) :
    ∑ y : V → ZMod 2, uniformSourceProb V y * (spinOfBit (y i) * spinOfBit (y j)) =
      if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp_rw [spinOfBit_mul_self, mul_one, uniformSourceProb_apply, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul]
    rw [ite_true]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card V := by positivity
    push_cast
    exact mul_inv_cancel₀ hpos.ne'
  · simp_rw [uniformSourceProb_apply, ← Finset.mul_sum]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    have hsum : ∑ y : V → ZMod 2, spinOfBit (y i) * spinOfBit (y j) = 0 := by
      have heq : ∑ y : V → ZMod 2, spinOfBit (y i) * spinOfBit (y j) =
          ∑ y : V → ZMod 2, spinOfBit (flipBitEquiv i y i) * spinOfBit (flipBitEquiv i y j) :=
        (Fintype.sum_equiv (flipBitEquiv i) _ _ fun _ ↦ rfl).symm
      have hother : ∀ y : V → ZMod 2, flipBitEquiv i y j = y j := fun y ↦
        Function.update_of_ne (Ne.symm hij) _ y
      simp_rw [spinOfBit_flipBitEquiv, hother, neg_mul, Finset.sum_neg_distrib] at heq
      linarith
    rw [hsum, mul_zero]

end UniformSource

/-! ### 2. Degree Profiles, Constraint Density, and Bipartite Configuration Model -/

section DegreeProfileAndConfig

open ConfigurationModel

/-- Predicate stating that Tanner graph `G` has variable degree profile `λ` supported on
`1..dMax` and factor degree profile `p` supported on `1..kMax`. -/
def HasDegreeProfile {V F : Type*} [Fintype V] [Fintype F] (G : TannerGraph V F)
    (lam p : ℕ → ℝ) (dMax kMax : ℕ) : Prop :=
  (∀ v : V, G.vnDegree v ∈ Finset.Icc 1 dMax) ∧
  (∀ a : F, G.checkDegree a ∈ Finset.Icc 1 kMax) ∧
  (∀ d ∈ Finset.Icc 1 dMax, vnDegreeFraction G d = lam d) ∧
  (∀ k ∈ Finset.Icc 1 kMax, checkDegreeFraction G k = p k)

/-- Definitional unfolding of `HasDegreeProfile`. -/
theorem hasDegreeProfile_def {V F : Type*} [Fintype V] [Fintype F] (G : TannerGraph V F)
    (lam p : ℕ → ℝ) (dMax kMax : ℕ) :
    HasDegreeProfile G lam p dMax kMax =
      ((∀ v : V, G.vnDegree v ∈ Finset.Icc 1 dMax) ∧
       (∀ a : F, G.checkDegree a ∈ Finset.Icc 1 kMax) ∧
       (∀ d ∈ Finset.Icc 1 dMax, vnDegreeFraction G d = lam d) ∧
       (∀ k ∈ Finset.Icc 1 kMax, checkDegreeFraction G k = p k)) := by rfl

/-- Characterization of `HasDegreeProfile`. -/
@[simp, grind =]
theorem hasDegreeProfile_iff {V F : Type*} [Fintype V] [Fintype F] (G : TannerGraph V F)
    (lam p : ℕ → ℝ) (dMax kMax : ℕ) :
    HasDegreeProfile G lam p dMax kMax ↔
      (∀ v : V, 1 ≤ G.vnDegree v ∧ G.vnDegree v ≤ dMax) ∧
      (∀ a : F, 1 ≤ G.checkDegree a ∧ G.checkDegree a ≤ kMax) ∧
      (∀ d, 1 ≤ d → d ≤ dMax → vnDegreeFraction G d = lam d) ∧
      (∀ k, 1 ≤ k → k ≤ kMax → checkDegreeFraction G k = p k) := by
  simp [HasDegreeProfile]

/-- Constraint density `α = (∑ i λ_i) / (∑ i p_i)` determined by degree profiles `(λ, p)`. -/
noncomputable def designAlpha (lam p : ℕ → ℝ) (dMax kMax : ℕ) : ℝ :=
  profileAvgDeg lam dMax / profileAvgDeg p kMax

/-- Definitional unfolding of `designAlpha`. -/
theorem designAlpha_def :
    designAlpha = fun (lam p : ℕ → ℝ) (dMax kMax : ℕ) ↦
      profileAvgDeg lam dMax / profileAvgDeg p kMax := by rfl

/-- Pointwise evaluation of `designAlpha`. -/
@[simp, grind =]
theorem designAlpha_apply (lam p : ℕ → ℝ) (dMax kMax : ℕ) :
    designAlpha lam p dMax kMax = profileAvgDeg lam dMax / profileAvgDeg p kMax := by rfl

/-- Design rate `profileRate` equals `1 - designAlpha`. -/
theorem profileRate_eq_one_sub_designAlpha (lam p : ℕ → ℝ) (dMax kMax : ℕ) :
    profileRate lam p dMax kMax = 1 - designAlpha lam p dMax kMax := by
  rw [profileRate_apply, designAlpha_apply]

/-- For any Tanner graph realizing `(λ, p)` with nonempty `V, F` and positive average check
degree, the constraint-to-variable ratio `m / n` equals `designAlpha`. -/
theorem hasDegreeProfile_card_ratio {V F : Type*} [Fintype V] [Fintype F]
    [Nonempty V] [Nonempty F] {G : TannerGraph V F} {lam p : ℕ → ℝ} {dMax kMax : ℕ}
    (hprof : HasDegreeProfile G lam p dMax kMax) (hp : 0 < profileAvgDeg p kMax) :
    (Fintype.card F : ℝ) / Fintype.card V = designAlpha lam p dMax kMax := by
  obtain ⟨hd, hk, hlam, hpFrac⟩ := hprof
  have havgLam : profileAvgDeg (vnDegreeFraction G) dMax = profileAvgDeg lam dMax := by
    rw [profileAvgDeg_apply, profileAvgDeg_apply]
    exact Finset.sum_congr rfl fun d hmem ↦ by rw [hlam d hmem]
  have havgP : profileAvgDeg (checkDegreeFraction G) kMax = profileAvgDeg p kMax := by
    rw [profileAvgDeg_apply, profileAvgDeg_apply]
    exact Finset.sum_congr rfl fun k hmem ↦ by rw [hpFrac k hmem]
  have hmul := card_check_mul_profileAvgDeg_eq G hd hk
  rw [havgLam, havgP] at hmul
  have hV : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [designAlpha_apply, div_eq_div_iff hV hp.ne']
  linarith

/-- Non-degenerate `(2, 2)`-regular bipartite witness realizing `HasDegreeProfile` and
`0 < profileAvgDeg p 2`, instantiating `hasDegreeProfile_card_ratio`. -/
theorem exists_hasDegreeProfile_card_ratio :
    ∃ (G : TannerGraph (Fin 2) (Fin 2)) (lam p : ℕ → ℝ),
      HasDegreeProfile G lam p 2 2 ∧ 0 < profileAvgDeg p 2 ∧
      (Fintype.card (Fin 2) : ℝ) / Fintype.card (Fin 2) = designAlpha lam p 2 2 := by
  let G : TannerGraph (Fin 2) (Fin 2) := ⟨fun _ _ ↦ True⟩
  let w : ℕ → ℝ := fun d ↦ if d = 2 then 1 else 0
  have hvn : ∀ v : Fin 2, G.vnDegree v = 2 := fun v ↦ by
    have h : G.checkNeighbors v = Finset.univ := by ext a; simp [G, TannerGraph.mem_checkNeighbors]
    rw [TannerGraph.vnDegree_def, h]; simp
  have hck : ∀ a : Fin 2, G.checkDegree a = 2 := fun a ↦ by
    have h : G.vnNeighbors a = Finset.univ := by ext v; simp [G, TannerGraph.mem_vnNeighbors]
    rw [TannerGraph.checkDegree_def, h]; simp
  have hprof : HasDegreeProfile G w w 2 2 := by
    rw [hasDegreeProfile_iff]
    refine ⟨fun v ↦ by rw [hvn v]; omega, fun a ↦ by rw [hck a]; omega, fun d h1 h2 ↦ ?_,
      fun k h1 h2 ↦ ?_⟩
    · have : d = 1 ∨ d = 2 := by omega
      rcases this with rfl | rfl <;> simp [vnDegreeFraction_apply, hvn, w]
    · have : k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl <;> simp [checkDegreeFraction_apply, hck, w]
  have hp : 0 < profileAvgDeg w 2 := by
    rw [profileAvgDeg_apply, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
    norm_num [w]
  exact ⟨G, w, w, hprof, hp, hasDegreeProfile_card_ratio hprof hp⟩

/-- A pairing in the bipartite configuration model with variable degrees `dV` and check degrees
`dF` is a bijection `Stub dV ≃ Stub dF` between variable half-edges and check half-edges. -/
abbrev BipartitePairing {V F : Type*} (dV : V → ℕ) (dF : F → ℕ) : Type _ :=
  Stub dV ≃ Stub dF

namespace BipartitePairing

/-- The Tanner graph induced by a bipartite stub pairing `π : BipartitePairing dV dF`. -/
def toTannerGraph {V F : Type*} [Fintype V] [Fintype F] [DecidableEq F]
    {dV : V → ℕ} {dF : F → ℕ} (π : BipartitePairing dV dF) : TannerGraph V F where
  adj v a := ∃ (s : Fin (dV v)) (t : Fin (dF a)), π ⟨v, s⟩ = ⟨a, t⟩

/-- Definitional unfolding of `BipartitePairing.toTannerGraph`. -/
theorem toTannerGraph_def {V F : Type*} [Fintype V] [Fintype F] [DecidableEq F]
    {dV : V → ℕ} {dF : F → ℕ} (π : BipartitePairing dV dF) :
    π.toTannerGraph.adj =
      fun v a ↦ ∃ (s : Fin (dV v)) (t : Fin (dF a)), π ⟨v, s⟩ = ⟨a, t⟩ := by rfl

/-- Adjacency characterization for `BipartitePairing.toTannerGraph`. -/
@[simp, grind =]
theorem toTannerGraph_adj {V F : Type*} [Fintype V] [Fintype F] [DecidableEq F]
    {dV : V → ℕ} {dF : F → ℕ} (π : BipartitePairing dV dF) (v : V) (a : F) :
    π.toTannerGraph.adj v a ↔ ∃ (s : Fin (dV v)) (t : Fin (dF a)), π ⟨v, s⟩ = ⟨a, t⟩ := by rfl

/-- A bipartite pairing is simple when no two edges connect the same `(v, a)` pair. -/
def IsSimple {V F : Type*} {dV : V → ℕ} {dF : F → ℕ} (π : BipartitePairing dV dF) : Prop :=
  ∀ v a s₁ s₂ t₁ t₂, π ⟨v, s₁⟩ = ⟨a, t₁⟩ → π ⟨v, s₂⟩ = ⟨a, t₂⟩ → s₁ = s₂ ∧ t₁ = t₂

/-- Definitional unfolding of `BipartitePairing.IsSimple`. -/
theorem isSimple_def {V F : Type*} {dV : V → ℕ} {dF : F → ℕ} (π : BipartitePairing dV dF) :
    π.IsSimple = (∀ v a s₁ s₂ t₁ t₂,
      π ⟨v, s₁⟩ = ⟨a, t₁⟩ → π ⟨v, s₂⟩ = ⟨a, t₂⟩ → s₁ = s₂ ∧ t₁ = t₂) := by rfl

/-- Characterization of `BipartitePairing.IsSimple`. -/
@[simp, grind =]
theorem isSimple_iff {V F : Type*} {dV : V → ℕ} {dF : F → ℕ} (π : BipartitePairing dV dF) :
    π.IsSimple ↔ ∀ v a s₁ s₂ t₁ t₂,
      π ⟨v, s₁⟩ = ⟨a, t₁⟩ → π ⟨v, s₂⟩ = ⟨a, t₂⟩ → s₁ = s₂ ∧ t₁ = t₂ := by rfl

/-- In a simple bipartite pairing, every variable node `v` has degree `dV v`. -/
theorem IsSimple.vnDegree_eq {V F : Type*} [Fintype V] [Fintype F] [DecidableEq F]
    {dV : V → ℕ} {dF : F → ℕ} {π : BipartitePairing dV dF} (h : π.IsSimple) (v : V) :
    π.toTannerGraph.vnDegree v = dV v := by
  rw [TannerGraph.vnDegree_def]
  refine (Finset.card_bij (s := (Finset.univ : Finset (Fin (dV v))))
      (t := π.toTannerGraph.checkNeighbors v) (fun s _ ↦ (π ⟨v, s⟩).1) ?_ ?_ ?_).symm.trans
      (by simp)
  · intro s _
    rw [TannerGraph.mem_checkNeighbors, toTannerGraph_adj]
    exact ⟨s, (π ⟨v, s⟩).2, Sigma.eta _⟩
  · intro s₁ _ s₂ _ heq
    rcases h1 : π ⟨v, s₁⟩ with ⟨a₁, t₁⟩
    rcases h2 : π ⟨v, s₂⟩ with ⟨a₂, t₂⟩
    have ha : a₁ = a₂ := by simpa [h1, h2] using heq
    subst ha
    exact (h v a₁ s₁ s₂ t₁ t₂ h1 h2).1
  · intro a ha
    rw [TannerGraph.mem_checkNeighbors, toTannerGraph_adj] at ha
    obtain ⟨s, t, hst⟩ := ha
    exact ⟨s, Finset.mem_univ s, by simp [hst]⟩

/-- In a simple bipartite pairing, every check node `a` has degree `dF a`. -/
theorem IsSimple.checkDegree_eq {V F : Type*} [Fintype V] [Fintype F] [DecidableEq F]
    {dV : V → ℕ} {dF : F → ℕ} {π : BipartitePairing dV dF} (h : π.IsSimple) (a : F) :
    π.toTannerGraph.checkDegree a = dF a := by
  rw [TannerGraph.checkDegree_def]
  refine (Finset.card_bij (s := (Finset.univ : Finset (Fin (dF a))))
      (t := π.toTannerGraph.vnNeighbors a) (fun t _ ↦ (π.symm ⟨a, t⟩).1) ?_ ?_ ?_).symm.trans
      (by simp)
  · intro t _
    rw [TannerGraph.mem_vnNeighbors, toTannerGraph_adj]
    refine ⟨(π.symm ⟨a, t⟩).2, t, ?_⟩
    simp
  · intro t₁ _ t₂ _ heq
    rcases h1 : π.symm ⟨a, t₁⟩ with ⟨v₁, s₁⟩
    rcases h2 : π.symm ⟨a, t₂⟩ with ⟨v₂, s₂⟩
    have hv : v₁ = v₂ := by simpa [h1, h2] using heq
    subst hv
    have hp1 : π ⟨v₁, s₁⟩ = ⟨a, t₁⟩ := by rw [← h1]; exact π.apply_symm_apply _
    have hp2 : π ⟨v₁, s₂⟩ = ⟨a, t₂⟩ := by rw [← h2]; exact π.apply_symm_apply _
    exact (h v₁ a s₁ s₂ t₁ t₂ hp1 hp2).2
  · intro v hv
    rw [TannerGraph.mem_vnNeighbors, toTannerGraph_adj] at hv
    obtain ⟨s, t, hst⟩ := hv
    refine ⟨t, Finset.mem_univ t, ?_⟩
    have hsymm : π.symm ⟨a, t⟩ = ⟨v, s⟩ := π.symm_apply_eq.mpr hst.symm
    simp [hsymm]

end BipartitePairing

/-- Uniform probability of event `P` in the bipartite configuration model `(dV, dF)`. -/
noncomputable def bipartiteConfigProb {V F : Type*} [Fintype V] [Fintype F]
    [DecidableEq V] [DecidableEq F] (dV : V → ℕ) (dF : F → ℕ)
    (P : BipartitePairing dV dF → Prop) [DecidablePred P] : ℝ :=
  (#(Finset.univ.filter P) : ℝ) / (Fintype.card (BipartitePairing dV dF) : ℝ)

/-- Definitional unfolding of `bipartiteConfigProb`. -/
theorem bipartiteConfigProb_def {V F : Type*} [Fintype V] [Fintype F]
    [DecidableEq V] [DecidableEq F] (dV : V → ℕ) (dF : F → ℕ)
    (P : BipartitePairing dV dF → Prop) [DecidablePred P] :
    bipartiteConfigProb dV dF P =
      (#(Finset.univ.filter P) : ℝ) / (Fintype.card (BipartitePairing dV dF) : ℝ) := by rfl

/-- Pointwise evaluation of `bipartiteConfigProb`. -/
@[simp, grind =]
theorem bipartiteConfigProb_apply {V F : Type*} [Fintype V] [Fintype F]
    [DecidableEq V] [DecidableEq F] (dV : V → ℕ) (dF : F → ℕ)
    (P : BipartitePairing dV dF → Prop) [DecidablePred P] :
    bipartiteConfigProb dV dF P =
      (#(Finset.univ.filter P) : ℝ) / (Fintype.card (BipartitePairing dV dF) : ℝ) := by rfl

/-- `bipartiteConfigProb` is nonnegative. -/
theorem bipartiteConfigProb_nonneg {V F : Type*} [Fintype V] [Fintype F]
    [DecidableEq V] [DecidableEq F] (dV : V → ℕ) (dF : F → ℕ)
    (P : BipartitePairing dV dF → Prop) [DecidablePred P] :
    0 ≤ bipartiteConfigProb dV dF P := by
  rw [bipartiteConfigProb_apply]; positivity

/-- `bipartiteConfigProb` is at most `1`. -/
theorem bipartiteConfigProb_le_one {V F : Type*} [Fintype V] [Fintype F]
    [DecidableEq V] [DecidableEq F] (dV : V → ℕ) (dF : F → ℕ)
    (P : BipartitePairing dV dF → Prop) [DecidablePred P] :
    bipartiteConfigProb dV dF P ≤ 1 := by
  rw [bipartiteConfigProb_apply]
  rcases Nat.eq_zero_or_pos (Fintype.card (BipartitePairing dV dF)) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    exact Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans_eq Finset.card_univ)

/-- Complement rule for `bipartiteConfigProb` when `BipartitePairing dV dF` is nonempty. -/
theorem bipartiteConfigProb_compl {V F : Type*} [Fintype V] [Fintype F]
    [DecidableEq V] [DecidableEq F] (dV : V → ℕ) (dF : F → ℕ)
    (P : BipartitePairing dV dF → Prop) [DecidablePred P]
    (hne : Nonempty (BipartitePairing dV dF)) :
    bipartiteConfigProb dV dF (fun π ↦ ¬ P π) = 1 - bipartiteConfigProb dV dF P := by
  rw [bipartiteConfigProb_apply, bipartiteConfigProb_apply, eq_sub_iff_add_eq, ← add_div,
    div_eq_one_iff_eq (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hne).ne')]
  norm_cast
  rw [add_comm, Finset.card_filter_add_card_filter_not (s := Finset.univ) P, Finset.card_univ]

/-- Monotonicity of `bipartiteConfigProb`. -/
theorem bipartiteConfigProb_mono {V F : Type*} [Fintype V] [Fintype F]
    [DecidableEq V] [DecidableEq F] {dV : V → ℕ} {dF : F → ℕ}
    {P Q : BipartitePairing dV dF → Prop}
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ π, P π → Q π) :
    bipartiteConfigProb dV dF P ≤ bipartiteConfigProb dV dF Q := by
  rw [bipartiteConfigProb_apply, bipartiteConfigProb_apply]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun π hπ ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ π, hPQ π (Finset.mem_filter.mp hπ).2⟩))
    (Nat.cast_nonneg _)

/-- Total number of bipartite pairings `Stub dV ≃ Stub dF` equals `(degreeSequenceSum dV)!`
whenever `degreeSequenceSum dV = degreeSequenceSum dF`. -/
theorem card_bipartitePairing_eq_factorial {V F : Type*} [Fintype V] [Fintype F]
    [DecidableEq V] [DecidableEq F] (dV : V → ℕ) (dF : F → ℕ)
    (hsum : degreeSequenceSum dV = degreeSequenceSum dF) :
    Fintype.card (BipartitePairing dV dF) = (degreeSequenceSum dV).factorial := by
  have hcard : Fintype.card (Stub dV) = Fintype.card (Stub dF) := by
    rw [card_stub, card_stub, hsum]
  obtain ⟨e⟩ := Fintype.card_eq.mp hcard
  change Fintype.card (Stub dV ≃ Stub dF) = (degreeSequenceSum dV).factorial
  rw [Fintype.card_equiv e, card_stub]

/-- Non-vacuity witness: a simple `(2, 2)`-regular bipartite pairing on `Fin 2 × Fin 2` realizing
degrees `dV ≡ 2` and `dF ≡ 2`. -/
theorem exists_simple_bipartitePairing_fin2 :
    ∃ π : BipartitePairing (fun _ : Fin 2 ↦ 2) (fun _ : Fin 2 ↦ 2),
      π.IsSimple ∧ (∀ v : Fin 2, π.toTannerGraph.vnDegree v = 2) ∧
        (∀ a : Fin 2, π.toTannerGraph.checkDegree a = 2) := by
  let π : BipartitePairing (fun _ : Fin 2 ↦ 2) (fun _ : Fin 2 ↦ 2) :=
    { toFun := fun ⟨v, s⟩ ↦ ⟨s, v⟩
      invFun := fun ⟨a, t⟩ ↦ ⟨t, a⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hsimple : π.IsSimple := by
    intro v a s₁ s₂ t₁ t₂ h1 h2
    have h1' : s₁ = a ∧ v = t₁ := by simpa [π] using h1
    have h2' : s₂ = a ∧ v = t₂ := by simpa [π] using h2
    exact ⟨h1'.1.trans h2'.1.symm, h1'.2.symm.trans h2'.2⟩
  exact ⟨π, hsimple, hsimple.vnDegree_eq, hsimple.checkDegree_eq⟩

end DegreeProfileAndConfig

/-! ### 3. Locally Tree-Like Neighborhoods -/

section LocallyTreeLike

/-- Closed radius-`r` neighborhood of variable node `i₀` in `tannerGraph G.toBinaryMatrix`. -/
def ballNodes {V F : Type*} [Fintype V] [Fintype F] (G : TannerGraph V F)
    (i₀ : V) (r : ℕ) : Set (V ⊕ F) :=
  {w | (InformationTheory.tannerGraph G.toBinaryMatrix).Reachable (.inl i₀) w ∧
    (InformationTheory.tannerGraph G.toBinaryMatrix).dist (.inl i₀) w ≤ r}

/-- Definitional unfolding of `ballNodes`. -/
theorem ballNodes_def {V F : Type*} [Fintype V] [Fintype F] (G : TannerGraph V F)
    (i₀ : V) (r : ℕ) :
    ballNodes G i₀ r =
      {w | (InformationTheory.tannerGraph G.toBinaryMatrix).Reachable (.inl i₀) w ∧
        (InformationTheory.tannerGraph G.toBinaryMatrix).dist (.inl i₀) w ≤ r} := by rfl

/-- Membership characterization for `ballNodes`. -/
@[simp, grind =]
theorem mem_ballNodes_iff {V F : Type*} [Fintype V] [Fintype F] (G : TannerGraph V F)
    (i₀ : V) (r : ℕ) (w : V ⊕ F) :
    w ∈ ballNodes G i₀ r ↔
      (InformationTheory.tannerGraph G.toBinaryMatrix).Reachable (.inl i₀) w ∧
        (InformationTheory.tannerGraph G.toBinaryMatrix).dist (.inl i₀) w ≤ r := by rfl

/-- Predicate stating that the radius-`r` ball around `i₀` in `G` is acyclic (a tree). -/
def IsLocallyTreeLikeAt {V F : Type*} [Fintype V] [Fintype F] (G : TannerGraph V F)
    (i₀ : V) (r : ℕ) : Prop :=
  ((InformationTheory.tannerGraph G.toBinaryMatrix).induce (ballNodes G i₀ r)).IsAcyclic

/-- Definitional unfolding of `IsLocallyTreeLikeAt`. -/
theorem isLocallyTreeLikeAt_def {V F : Type*} [Fintype V] [Fintype F] (G : TannerGraph V F)
    (i₀ : V) (r : ℕ) :
    IsLocallyTreeLikeAt G i₀ r =
      ((InformationTheory.tannerGraph G.toBinaryMatrix).induce (ballNodes G i₀ r)).IsAcyclic := by
  rfl

/-- Characterization of `IsLocallyTreeLikeAt`. -/
@[simp, grind =]
theorem isLocallyTreeLikeAt_iff {V F : Type*} [Fintype V] [Fintype F] (G : TannerGraph V F)
    (i₀ : V) (r : ℕ) :
    IsLocallyTreeLikeAt G i₀ r ↔
      ((InformationTheory.tannerGraph G.toBinaryMatrix).induce (ballNodes G i₀ r)).IsAcyclic := by
  rfl

/-- Locally tree-like property is monotone under shrinking the radius `r`. -/
theorem isLocallyTreeLikeAt_mono {V F : Type*} [Fintype V] [Fintype F]
    (G : TannerGraph V F) (i₀ : V) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (h : IsLocallyTreeLikeAt G i₀ r₂) : IsLocallyTreeLikeAt G i₀ r₁ := by
  have hsub : ballNodes G i₀ r₁ ≤ ballNodes G i₀ r₂ := fun _ hw ↦ ⟨hw.1, hw.2.trans hr⟩
  exact h.embedding (SimpleGraph.induceHomOfLE _ hsub)

/-- Every globally acyclic Tanner graph is locally tree-like at all vertices and all radii. -/
theorem isLocallyTreeLikeAt_of_isAcyclic {V F : Type*} [Fintype V] [Fintype F]
    {G : TannerGraph V F}
    (hacyc : (InformationTheory.tannerGraph G.toBinaryMatrix).IsAcyclic)
    (i₀ : V) (r : ℕ) : IsLocallyTreeLikeAt G i₀ r :=
  hacyc.induce (ballNodes G i₀ r)

/-- Concrete separation witness: the complete bipartite `K_{2,2}` Tanner graph on `Fin 2 × Fin 2`
is cyclic globally, locally tree-like at radius `r = 1`, and fails to be locally tree-like at
radius `r = 4`. -/
theorem exists_cyclic_locallyTreeLikeAt_one_not_four :
    ∃ G : TannerGraph (Fin 2) (Fin 2),
      ¬ (InformationTheory.tannerGraph G.toBinaryMatrix).IsAcyclic ∧
      IsLocallyTreeLikeAt G 0 1 ∧ ¬ IsLocallyTreeLikeAt G 0 4 := by
  let G : TannerGraph (Fin 2) (Fin 2) := ⟨fun _ _ ↦ True⟩
  let H := InformationTheory.tannerGraph G.toBinaryMatrix
  have hadj_lr : ∀ v a : Fin 2, H.Adj (.inl v) (.inr a) := fun v a ↦ by
    change G.toBinaryMatrix a v ≠ 0
    simp [G]
  have hadj_rl : ∀ a v : Fin 2, H.Adj (.inr a) (.inl v) := fun a v ↦ (hadj_lr v a).symm
  let w : H.Walk (.inl 0) (.inl 0) :=
    .cons (hadj_lr 0 0) (.cons (hadj_rl 0 1) (.cons (hadj_lr 1 1) (.cons (hadj_rl 1 0) .nil)))
  have hw_cycle : w.IsCycle := by
    refine ⟨⟨⟨?_⟩, by simp [w]⟩, ?_⟩
    · simp only [w, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil]
      decide
    · simp only [w, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons]
      decide
  have hnot_acyc : ¬ H.IsAcyclic := fun h ↦ h w hw_cycle
  have htree1 : IsLocallyTreeLikeAt G 0 1 := by
    rw [isLocallyTreeLikeAt_iff]
    intro v c hc
    let c' := c.map (SimpleGraph.Embedding.induce (ballNodes G 0 1)).toHom
    have hc' : c'.IsCycle :=
      (SimpleGraph.Walk.isCycle_map_iff_of_injective Subtype.val_injective).mpr hc
    have hfour : 4 ≤ c.length := by
      have hlen := (InformationTheory.tannerGraph_isCycle_four_le_length G.toBinaryMatrix hc').2
      dsimp only [c'] at hlen
      rw [SimpleGraph.Walk.length_map] at hlen
      exact hlen
    have hnot1 : (Sum.inl (1 : Fin 2) : Fin 2 ⊕ Fin 2) ∉ ballNodes G 0 1 := by
      intro hmem
      obtain ⟨p, hp⟩ := hmem.1.exists_walk_length_eq_dist
      have hple : p.length ≤ 1 := hp ▸ hmem.2
      cases p with
      | cons hadj q =>
        simp only [SimpleGraph.Walk.length_cons] at hple
        have hq0 : q.length = 0 := by omega
        cases q with
        | nil => exact InformationTheory.not_tannerGraph_adj_inl_inl G.toBinaryMatrix 0 1 hadj
        | cons _ _ => simp at hq0
    let S : Finset (Fin 2 ⊕ Fin 2) := {.inl 0, .inr 0, .inr 1}
    let L : List (Fin 2 ⊕ Fin 2) := c.support.dropLast.map Subtype.val
    have hnodup : L.Nodup := hc.nodup_dropLast_support.map Subtype.val_injective
    have hsub : L.toFinset ⊆ S := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      rcases hy : y.1 with a | b
      · fin_cases a
        · simp [S]
        · exact absurd (hy ▸ y.2) hnot1
      · fin_cases b <;> simp [S]
    have hlen : L.length = c.length := by
      rw [List.length_map, List.length_dropLast, c.length_support, Nat.add_sub_cancel]
    have hcardS : S.card ≤ 3 := Finset.card_le_three
    have hle3 : c.length ≤ 3 := by
      calc c.length = L.length := hlen.symm
        _ = L.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
        _ ≤ S.card := Finset.card_le_card hsub
        _ ≤ 3 := hcardS
    omega
  have hall4 : ∀ x : Fin 2 ⊕ Fin 2, x ∈ ballNodes G 0 4 := fun x ↦ by
    rcases x with a | b
    · fin_cases a
      · exact ⟨SimpleGraph.Reachable.refl _, by simp⟩
      · let p2 : H.Walk (.inl 0) (.inl 1) := .cons (hadj_lr 0 0) (.cons (hadj_rl 0 1) .nil)
        exact ⟨p2.reachable, (SimpleGraph.dist_le p2).trans (by simp [p2])⟩
    · let p1 : H.Walk (.inl 0) (.inr b) := .cons (hadj_lr 0 b) .nil
      exact ⟨p1.reachable, (SimpleGraph.dist_le p1).trans (by simp [p1])⟩
  have hnot4 : ¬ IsLocallyTreeLikeAt G 0 4 := by
    rw [isLocallyTreeLikeAt_iff]
    intro hacyc
    let w4 := w.induce (ballNodes G 0 4) fun z _ ↦ hall4 z
    have hw4_cycle : w4.IsCycle := by
      rw [← SimpleGraph.Walk.isCycle_map_iff_of_injective
        (f := (SimpleGraph.Embedding.induce (ballNodes G 0 4)).toHom) Subtype.val_injective]
      simpa [w4] using hw_cycle
    exact hacyc w4 hw4_cycle
  exact ⟨G, hnot_acyc, htree1, hnot4⟩

end LocallyTreeLike

/-! ### 4. Leaf-Removal Systematic Completion -/

section LeafRemovalCompletion

namespace LeafRemovalOrder

variable {V F : Type*} [Fintype V] [Fintype F] {G : TannerGraph V F} {m k : ℕ}
  (L : LeafRemovalOrder G m k)

/-- Systematic completion of an assignment `xIndep : Fin k → ZMod 2` on the independent variables
of `L` to a full vector in `V → ZMod 2` via `x_dep = U' x_indep`. -/
noncomputable def completeFromIndep (xIndep : Fin k → ZMod 2) : V → ZMod 2 :=
  Sum.elim (L.elimMatrix *ᵥ xIndep) xIndep ∘ L.varEquiv.symm

/-- Definitional unfolding of `completeFromIndep`. -/
theorem completeFromIndep_def (xIndep : Fin k → ZMod 2) :
    L.completeFromIndep xIndep = Sum.elim (L.elimMatrix *ᵥ xIndep) xIndep ∘ L.varEquiv.symm := by
  rfl

/-- Pointwise evaluation of `completeFromIndep`. -/
@[simp, grind =]
theorem completeFromIndep_apply (xIndep : Fin k → ZMod 2) (v : V) :
    L.completeFromIndep xIndep v =
      Sum.elim (L.elimMatrix *ᵥ xIndep) xIndep (L.varEquiv.symm v) := by rfl

/-- Value of `L.completeFromIndep xIndep` on dependent variable `L.depVar t`. -/
theorem completeFromIndep_depVar (xIndep : Fin k → ZMod 2) (t : Fin m) :
    L.completeFromIndep xIndep (L.depVar t) = (L.elimMatrix *ᵥ xIndep) t := by
  rw [completeFromIndep_apply, depVar_def, L.varEquiv.symm_apply_apply, Sum.elim_inl]

/-- Value of `L.completeFromIndep xIndep` on independent variable `L.indepVar i`. -/
theorem completeFromIndep_indepVar (xIndep : Fin k → ZMod 2) (i : Fin k) :
    L.completeFromIndep xIndep (L.indepVar i) = xIndep i := by
  rw [completeFromIndep_apply, indepVar_def, L.varEquiv.symm_apply_apply, Sum.elim_inr]

/-- `L.completeFromIndep xIndep` equals the linear combination `∑ i, xIndep i • L.basisVector i`. -/
theorem completeFromIndep_eq_linearComb_basisVector (xIndep : Fin k → ZMod 2) :
    L.completeFromIndep xIndep = ∑ i : Fin k, xIndep i • L.basisVector i := by
  ext v
  obtain ⟨z, rfl⟩ := L.varEquiv.surjective v
  rw [Finset.sum_apply]
  rcases z with t | j
  · rw [← L.depVar_def t, L.completeFromIndep_depVar, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, L.basisVector_depVar, mul_comm]
  · rw [← L.indepVar_def j, L.completeFromIndep_indepVar]
    simp_rw [Pi.smul_apply, smul_eq_mul, L.basisVector_indepVar]
    simp

/-- Every systematic completion `L.completeFromIndep xIndep` is a valid codeword in
`G.toBinaryMatrix.checkedBy`. -/
theorem completeFromIndep_mem_checkedBy (xIndep : Fin k → ZMod 2) :
    L.completeFromIndep xIndep ∈ G.toBinaryMatrix.checkedBy := by
  rw [L.completeFromIndep_eq_linearComb_basisVector]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (L.basisVector_mem_checkedBy i)

/-- Uniqueness of systematic completion: any codeword `x ∈ G.toBinaryMatrix.checkedBy` agreeing
with `xIndep` on all independent variables `L.indepVar i` equals `L.completeFromIndep xIndep`. -/
theorem completeFromIndep_unique (x : V → ZMod 2) {xIndep : Fin k → ZMod 2}
    (hx : x ∈ G.toBinaryMatrix.checkedBy) (hindep : ∀ i : Fin k, x (L.indepVar i) = xIndep i) :
    x = L.completeFromIndep xIndep := by
  let c : Fin k → ZMod 2 := L.basis.repr ⟨x, hx⟩
  have hrep : (∑ i : Fin k, c i • L.basis i : G.toBinaryMatrix.checkedBy) = ⟨x, hx⟩ :=
    L.basis.sum_repr ⟨x, hx⟩
  have hx_sum : x = ∑ i : Fin k, c i • L.basisVector i := by
    have hcoe := congrArg (fun u : G.toBinaryMatrix.checkedBy ↦ (u : V → ZMod 2)) hrep.symm
    simpa [Submodule.coe_sum, Submodule.coe_smul] using hcoe
  have hc : ∀ j : Fin k, c j = xIndep j := fun j ↦ by
    have hj := congrFun hx_sum (L.indepVar j)
    rw [Finset.sum_apply] at hj
    simp only [Pi.smul_apply, smul_eq_mul, L.basisVector_indepVar, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hj
    rw [← hj, hindep j]
  rw [hx_sum, L.completeFromIndep_eq_linearComb_basisVector]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hc i]

end LeafRemovalOrder

end LeafRemovalCompletion

/-! ### 5. Belief Propagation Decimation and Max-Sum Independent-Variable Rounding -/

section DecimationAndRounding

/-- Single-site BP bias `|μ_i(0) - μ_i(1)|` (corresponding to `|μ_i(+) - μ_i(-)|`). -/
noncomputable def bpBias {V F : Type*} [Fintype V] [Fintype F] (G : TannerGraph V F)
    (β : ℝ) (s : V → ℝ) (mHat : BPFactorMsg V F) (i : V) : ℝ :=
  |bpMarginal G β s mHat i 0 - bpMarginal G β s mHat i 1|

/-- Definitional unfolding of `bpBias`. -/
theorem bpBias_def {V F : Type*} [Fintype V] [Fintype F] (G : TannerGraph V F)
    (β : ℝ) (s : V → ℝ) (mHat : BPFactorMsg V F) :
    bpBias G β s mHat = fun i ↦ |bpMarginal G β s mHat i 0 - bpMarginal G β s mHat i 1| := by
  rfl

/-- Pointwise evaluation of `bpBias`. -/
@[simp, grind =]
theorem bpBias_apply {V F : Type*} [Fintype V] [Fintype F] (G : TannerGraph V F)
    (β : ℝ) (s : V → ℝ) (mHat : BPFactorMsg V F) (i : V) :
    bpBias G β s mHat i = |bpMarginal G β s mHat i 0 - bpMarginal G β s mHat i 1| := by rfl

/-- `bpBias` is always nonnegative. -/
theorem bpBias_nonneg {V F : Type*} [Fintype V] [Fintype F] (G : TannerGraph V F)
    (β : ℝ) (s : V → ℝ) (mHat : BPFactorMsg V F) (i : V) :
    0 ≤ bpBias G β s mHat i :=
  abs_nonneg _

/-- When the BP marginal at `i` is nonnegative and sums to `1`, `bpBias` is at most `1`. -/
theorem bpBias_le_one_of_nonneg {V F : Type*} [Fintype V] [Fintype F] (G : TannerGraph V F)
    (β : ℝ) (s : V → ℝ) (mHat : BPFactorMsg V F) (i : V)
    (h0 : 0 ≤ bpMarginal G β s mHat i 0) (h1 : 0 ≤ bpMarginal G β s mHat i 1)
    (hsum : bpMarginal G β s mHat i 0 + bpMarginal G β s mHat i 1 = 1) :
    bpBias G β s mHat i ≤ 1 := by
  rw [bpBias_apply, abs_le]
  constructor <;> linarith

/-- Select an undecimated independent variable index `i* ∈ remain` maximizing `bpBias`. -/
noncomputable def bpDecimateSelect {V F : Type*} [Fintype V] [Fintype F]
    {G : TannerGraph V F} {m k : ℕ} (L : LeafRemovalOrder G m k) (β : ℝ)
    (s : V → ℝ) (mHat : BPFactorMsg V F) (remain : Finset (Fin k))
    (hne : remain.Nonempty) : Fin k :=
  Classical.choose (Finset.exists_max_image remain
    (fun i ↦ bpBias G β s mHat (L.indepVar i)) hne)

/-- Definitional unfolding of `bpDecimateSelect`. -/
theorem bpDecimateSelect_def {V F : Type*} [Fintype V] [Fintype F]
    {G : TannerGraph V F} {m k : ℕ} (L : LeafRemovalOrder G m k) (β : ℝ)
    (s : V → ℝ) (mHat : BPFactorMsg V F) (remain : Finset (Fin k))
    (hne : remain.Nonempty) :
    bpDecimateSelect L β s mHat remain hne =
      Classical.choose (Finset.exists_max_image remain
        (fun i ↦ bpBias G β s mHat (L.indepVar i)) hne) := by rfl

/-- `bpDecimateSelect` always returns an index in `remain`. -/
theorem bpDecimateSelect_mem {V F : Type*} [Fintype V] [Fintype F]
    {G : TannerGraph V F} {m k : ℕ} (L : LeafRemovalOrder G m k) (β : ℝ)
    (s : V → ℝ) (mHat : BPFactorMsg V F) (remain : Finset (Fin k))
    (hne : remain.Nonempty) :
    bpDecimateSelect L β s mHat remain hne ∈ remain :=
  (Classical.choose_spec (Finset.exists_max_image remain
    (fun i ↦ bpBias G β s mHat (L.indepVar i)) hne)).1

/-- `bpDecimateSelect` maximizes `bpBias` among all `i ∈ remain`. -/
theorem le_bpBias_bpDecimateSelect {V F : Type*} [Fintype V] [Fintype F]
    {G : TannerGraph V F} {m k : ℕ} (L : LeafRemovalOrder G m k) (β : ℝ)
    (s : V → ℝ) (mHat : BPFactorMsg V F) (remain : Finset (Fin k))
    (hne : remain.Nonempty) {i : Fin k} (hi : i ∈ remain) :
    bpBias G β s mHat (L.indepVar i) ≤
      bpBias G β s mHat (L.indepVar (bpDecimateSelect L β s mHat remain hne)) :=
  (Classical.choose_spec (Finset.exists_max_image remain
    (fun j ↦ bpBias G β s mHat (L.indepVar j)) hne)).2 i hi

/-- Strong external-field update pinning independent variable `L.indepVar iStar` to spin
`spinOfBit bit` with magnitude `sFix`. -/
def bpDecimateFieldUpdate {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V]
    {G : TannerGraph V F} {m k : ℕ} (L : LeafRemovalOrder G m k)
    (s : V → ℝ) (iStar : Fin k) (sFix : ℝ) (bit : ZMod 2) : V → ℝ :=
  Function.update s (L.indepVar iStar) (sFix * spinOfBit bit)

/-- Definitional unfolding of `bpDecimateFieldUpdate`. -/
theorem bpDecimateFieldUpdate_def {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V]
    {G : TannerGraph V F} {m k : ℕ} (L : LeafRemovalOrder G m k)
    (s : V → ℝ) (iStar : Fin k) (sFix : ℝ) (bit : ZMod 2) :
    bpDecimateFieldUpdate L s iStar sFix bit =
      Function.update s (L.indepVar iStar) (sFix * spinOfBit bit) := by rfl

/-- Pointwise evaluation of `bpDecimateFieldUpdate`. -/
@[simp, grind =]
theorem bpDecimateFieldUpdate_apply {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V]
    {G : TannerGraph V F} {m k : ℕ} (L : LeafRemovalOrder G m k)
    (s : V → ℝ) (iStar : Fin k) (sFix : ℝ) (bit : ZMod 2) (v : V) :
    bpDecimateFieldUpdate L s iStar sFix bit v =
      if v = L.indepVar iStar then sFix * spinOfBit bit else s v := by
  simp [bpDecimateFieldUpdate, Function.update]

/-- At the decimated independent variable `L.indepVar iStar`, `bpDecimateFieldUpdate` equals
`sFix * spinOfBit bit`. -/
theorem bpDecimateFieldUpdate_self {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V]
    {G : TannerGraph V F} {m k : ℕ} (L : LeafRemovalOrder G m k)
    (s : V → ℝ) (iStar : Fin k) (sFix : ℝ) (bit : ZMod 2) :
    bpDecimateFieldUpdate L s iStar sFix bit (L.indepVar iStar) = sFix * spinOfBit bit := by
  simp

/-- Outside `L.indepVar iStar`, `bpDecimateFieldUpdate` leaves external fields unchanged. -/
theorem bpDecimateFieldUpdate_of_ne {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V]
    {G : TannerGraph V F} {m k : ℕ} (L : LeafRemovalOrder G m k)
    (s : V → ℝ) (iStar : Fin k) (sFix : ℝ) (bit : ZMod 2) {v : V}
    (hv : v ≠ L.indepVar iStar) :
    bpDecimateFieldUpdate L s iStar sFix bit v = s v := by
  simp [hv]

/-- Other independent variables `i ≠ iStar` retain their fields under `bpDecimateFieldUpdate`. -/
theorem bpDecimateFieldUpdate_indepVar_of_ne {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V]
    {G : TannerGraph V F} {m k : ℕ} (L : LeafRemovalOrder G m k)
    (s : V → ℝ) (iStar : Fin k) (sFix : ℝ) (bit : ZMod 2) {i : Fin k} (hi : i ≠ iStar) :
    bpDecimateFieldUpdate L s iStar sFix bit (L.indepVar i) = s (L.indepVar i) :=
  bpDecimateFieldUpdate_of_ne L s iStar sFix bit (L.indepVar_injective.ne hi)

/-- Dependent variables retain their fields under `bpDecimateFieldUpdate`. -/
theorem bpDecimateFieldUpdate_depVar {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V]
    {G : TannerGraph V F} {m k : ℕ} (L : LeafRemovalOrder G m k)
    (s : V → ℝ) (iStar : Fin k) (sFix : ℝ) (bit : ZMod 2) (t : Fin m) :
    bpDecimateFieldUpdate L s iStar sFix bit (L.depVar t) = s (L.depVar t) :=
  bpDecimateFieldUpdate_of_ne L s iStar sFix bit (L.depVar_ne_indepVar t iStar)

/-- For `0 < sFix`, the updated field on `L.indepVar iStar` strictly aligns with `spinOfBit bit`. -/
theorem bpDecimateFieldUpdate_mul_spinOfBit_pos {V F : Type*} [Fintype V] [Fintype F]
    [DecidableEq V] {G : TannerGraph V F} {m k : ℕ} (L : LeafRemovalOrder G m k)
    (s : V → ℝ) (iStar : Fin k) {sFix : ℝ} (hsFix : 0 < sFix) (bit : ZMod 2) :
    0 < bpDecimateFieldUpdate L s iStar sFix bit (L.indepVar iStar) * spinOfBit bit := by
  rw [bpDecimateFieldUpdate_self, mul_assoc, spinOfBit_mul_self, mul_one]
  exact hsFix

/-- Once decimation fixes all `Fin k` independent variables to `xIndep`, systematic completion
produces a codeword in `G.toBinaryMatrix.checkedBy`. -/
theorem bpDecimate_complete_mem_checkedBy {V F : Type*} [Fintype V] [Fintype F]
    {G : TannerGraph V F} {m k : ℕ} (L : LeafRemovalOrder G m k) (xIndep : Fin k → ZMod 2) :
    L.completeFromIndep xIndep ∈ G.toBinaryMatrix.checkedBy :=
  L.completeFromIndep_mem_checkedBy xIndep

/-- Unconditional Max-Sum independent-variable rounding (`sections/deg2_results.tex:34-35`):
fix independent variables via `msDecision` and solve dependent variables via
`L.completeFromIndep`. -/
noncomputable def msIndepRounding {V F : Type*} [Fintype V] [Fintype F]
    (G : TannerGraph V F) (s : V → ℝ) (u : F → V → ℝ) {m k : ℕ}
    (L : LeafRemovalOrder G m k) : V → ZMod 2 :=
  L.completeFromIndep fun i ↦ msDecision G s u (L.indepVar i)

/-- Definitional unfolding of `msIndepRounding`. -/
theorem msIndepRounding_def {V F : Type*} [Fintype V] [Fintype F]
    (G : TannerGraph V F) (s : V → ℝ) (u : F → V → ℝ) {m k : ℕ} (L : LeafRemovalOrder G m k) :
    msIndepRounding G s u L = L.completeFromIndep fun i ↦ msDecision G s u (L.indepVar i) := by
  rfl

/-- Pointwise evaluation of `msIndepRounding`. -/
@[simp, grind =]
theorem msIndepRounding_apply {V F : Type*} [Fintype V] [Fintype F]
    (G : TannerGraph V F) (s : V → ℝ) (u : F → V → ℝ) {m k : ℕ}
    (L : LeafRemovalOrder G m k) (v : V) :
    msIndepRounding G s u L v =
      L.completeFromIndep (fun i ↦ msDecision G s u (L.indepVar i)) v := by rfl

/-- On independent variables, `msIndepRounding` agrees with `msDecision`. -/
theorem msIndepRounding_indepVar {V F : Type*} [Fintype V] [Fintype F]
    (G : TannerGraph V F) (s : V → ℝ) (u : F → V → ℝ) {m k : ℕ}
    (L : LeafRemovalOrder G m k) (i : Fin k) :
    msIndepRounding G s u L (L.indepVar i) = msDecision G s u (L.indepVar i) :=
  L.completeFromIndep_indepVar _ i

/-- On dependent variables, `msIndepRounding` is given by `L.elimMatrix` times the independent
Max-Sum decisions. -/
theorem msIndepRounding_depVar {V F : Type*} [Fintype V] [Fintype F]
    (G : TannerGraph V F) (s : V → ℝ) (u : F → V → ℝ) {m k : ℕ}
    (L : LeafRemovalOrder G m k) (t : Fin m) :
    msIndepRounding G s u L (L.depVar t) =
      (L.elimMatrix *ᵥ (fun i ↦ msDecision G s u (L.indepVar i))) t :=
  L.completeFromIndep_depVar _ t

/-- `msIndepRounding G s u L` is unconditionally a codeword in `G.toBinaryMatrix.checkedBy` (even
when Max-Sum has not converged or beliefs vanish). -/
theorem msIndepRounding_mem_checkedBy {V F : Type*} [Fintype V] [Fintype F]
    (G : TannerGraph V F) (s : V → ℝ) (u : F → V → ℝ) {m k : ℕ}
    (L : LeafRemovalOrder G m k) :
    msIndepRounding G s u L ∈ G.toBinaryMatrix.checkedBy :=
  L.completeFromIndep_mem_checkedBy _

/-- Whenever `msDecision G s u` is already a valid codeword, `msIndepRounding` recovers
`msDecision G s u` identically. -/
theorem msIndepRounding_eq_msDecision_of_mem_checkedBy {V F : Type*} [Fintype V] [Fintype F]
    (G : TannerGraph V F) (s : V → ℝ) (u : F → V → ℝ) {m k : ℕ}
    (L : LeafRemovalOrder G m k) (hmem : msDecision G s u ∈ G.toBinaryMatrix.checkedBy) :
    msIndepRounding G s u L = msDecision G s u :=
  (L.completeFromIndep_unique (msDecision G s u) hmem fun _ ↦ rfl).symm

/-- At any non-vanishing Max-Sum fixed point on a graph with check degrees `≥ 2`,
`msIndepRounding` equals `msDecision`. -/
theorem msIndepRounding_eq_msDecision_of_isMSFixedPoint {V F : Type*} [Fintype V] [Fintype F]
    [DecidableEq V] [DecidableEq F] {G : TannerGraph V F}
    (hcheck : ∀ a : F, 2 ≤ G.checkDegree a) {s : V → ℝ} {h : V → F → ℝ} {u : F → V → ℝ}
    (hfp : IsMSFixedPoint G s h u) (hbel : ∀ i : V, msBelief G s u i ≠ 0)
    {m k : ℕ} (L : LeafRemovalOrder G m k) :
    msIndepRounding G s u L = msDecision G s u :=
  msIndepRounding_eq_msDecision_of_mem_checkedBy G s u L
    (msDecision_mem_checkedBy hcheck hfp hbel)

end DecimationAndRounding

/-! ### 6. Max-Sum Reinforcement -/

section Reinforcement

/-- Single-step Max-Sum reinforcement field update `s'_i = s_i + γ * h_i` (`(194)`). -/
def reinforceFieldsStep {V F : Type*} [Fintype V] [Fintype F] (G : TannerGraph V F)
    (γ : ℝ) (s : V → ℝ) (u : F → V → ℝ) : V → ℝ :=
  fun i ↦ s i + γ * msBelief G s u i

/-- Definitional unfolding of `reinforceFieldsStep`. -/
theorem reinforceFieldsStep_def {V F : Type*} [Fintype V] [Fintype F] (G : TannerGraph V F)
    (γ : ℝ) (s : V → ℝ) (u : F → V → ℝ) :
    reinforceFieldsStep G γ s u = fun i ↦ s i + γ * msBelief G s u i := by rfl

/-- Pointwise evaluation of `reinforceFieldsStep`. -/
@[simp, grind =]
theorem reinforceFieldsStep_apply {V F : Type*} [Fintype V] [Fintype F] (G : TannerGraph V F)
    (γ : ℝ) (s : V → ℝ) (u : F → V → ℝ) (i : V) :
    reinforceFieldsStep G γ s u i = s i + γ * msBelief G s u i := by rfl

/-- Constant reinforcement schedule `γ(t) ≡ γ` (`§2.6`). -/
def reinforceSchedule (γ : ℝ) (_t : ℕ) : ℝ := γ

/-- Definitional unfolding of `reinforceSchedule`. -/
theorem reinforceSchedule_def (γ : ℝ) : reinforceSchedule γ = fun _ : ℕ ↦ γ := by rfl

/-- Pointwise evaluation of `reinforceSchedule`. -/
@[simp, grind =]
theorem reinforceSchedule_apply (γ : ℝ) (t : ℕ) : reinforceSchedule γ t = γ := by rfl

/-- Orbit of reinforced external fields `s^{(t+1)} = s^{(t)} + γ(t) h^{(t)}` (`(194)`). -/
def reinforceFieldsOrbit {V F : Type*} [Fintype V] [Fintype F] (G : TannerGraph V F)
    (γ : ℕ → ℝ) (s₀ : V → ℝ) (u : ℕ → F → V → ℝ) : ℕ → V → ℝ
  | 0 => s₀
  | t + 1 => reinforceFieldsStep G (γ t) (reinforceFieldsOrbit G γ s₀ u t) (u t)

/-- Definitional unfolding of `reinforceFieldsOrbit`. -/
theorem reinforceFieldsOrbit_def {V F : Type*} [Fintype V] [Fintype F] (G : TannerGraph V F)
    (γ : ℕ → ℝ) (s₀ : V → ℝ) (u : ℕ → F → V → ℝ) :
    reinforceFieldsOrbit G γ s₀ u =
      Nat.rec s₀ (fun t prev ↦ reinforceFieldsStep G (γ t) prev (u t)) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp only [reinforceFieldsOrbit, ih]

/-- Initial external field vector at `t = 0`. -/
@[simp, grind =]
theorem reinforceFieldsOrbit_zero {V F : Type*} [Fintype V] [Fintype F] (G : TannerGraph V F)
    (γ : ℕ → ℝ) (s₀ : V → ℝ) (u : ℕ → F → V → ℝ) :
    reinforceFieldsOrbit G γ s₀ u 0 = s₀ := by rfl

/-- Recursive step of `reinforceFieldsOrbit` at `t + 1`. -/
@[simp, grind =]
theorem reinforceFieldsOrbit_succ {V F : Type*} [Fintype V] [Fintype F] (G : TannerGraph V F)
    (γ : ℕ → ℝ) (s₀ : V → ℝ) (u : ℕ → F → V → ℝ) (t : ℕ) :
    reinforceFieldsOrbit G γ s₀ u (t + 1) =
      reinforceFieldsStep G (γ t) (reinforceFieldsOrbit G γ s₀ u t) (u t) := by rfl

/-- Coordinatewise recurrence `(194)` for `reinforceFieldsOrbit`. -/
theorem reinforceFieldsOrbit_apply_succ {V F : Type*} [Fintype V] [Fintype F] (G : TannerGraph V F)
    (γ : ℕ → ℝ) (s₀ : V → ℝ) (u : ℕ → F → V → ℝ) (t : ℕ) (i : V) :
    reinforceFieldsOrbit G γ s₀ u (t + 1) i =
      reinforceFieldsOrbit G γ s₀ u t i +
        γ t * msBelief G (reinforceFieldsOrbit G γ s₀ u t) (u t) i := by
  rw [reinforceFieldsOrbit_succ, reinforceFieldsStep_apply]

/-- When `0 ≤ γ` and `msBelief G s u i` agrees in sign with `s i` (`0 ≤ s i * msBelief G s u i`),
the field magnitude increases additively: `|s' i| = |s i| + γ * |msBelief G s u i|`. -/
theorem reinforceFieldsStep_abs_eq {V F : Type*} [Fintype V] [Fintype F]
    (G : TannerGraph V F) {γ : ℝ} (hγ : 0 ≤ γ) (s : V → ℝ) (u : F → V → ℝ) (i : V)
    (hagree : 0 ≤ s i * msBelief G s u i) :
    |reinforceFieldsStep G γ s u i| = |s i| + γ * |msBelief G s u i| := by
  rw [reinforceFieldsStep_apply]
  rcases lt_trichotomy (s i) 0 with hsneg | hs0 | hspos
  · have hb : msBelief G s u i ≤ 0 := by
      by_contra hlt
      exact absurd hagree (not_le_of_gt (mul_neg_of_neg_of_pos hsneg (lt_of_not_ge hlt)))
    have hsum : s i + γ * msBelief G s u i ≤ 0 := by nlinarith
    rw [abs_of_neg hsneg, abs_of_nonpos hb, abs_of_nonpos hsum]
    ring
  · rw [hs0, zero_add, abs_zero, zero_add, abs_mul, abs_of_nonneg hγ]
  · have hb : 0 ≤ msBelief G s u i := nonneg_of_mul_nonneg_right hagree hspos
    rw [abs_of_pos hspos, abs_of_nonneg hb, abs_of_nonneg (by positivity)]

/-- Polarization and sign preservation under reinforcement: for `0 < γ`, `s i ≠ 0`, and
`0 ≤ s i * msBelief G s u i`, magnitude increases by `γ * |msBelief G s u i|` and the sign of
`s i` is strictly preserved. -/
theorem reinforceFieldsStep_spin_agree {V F : Type*} [Fintype V] [Fintype F]
    (G : TannerGraph V F) {γ : ℝ} (hγ : 0 < γ) {s : V → ℝ} {u : F → V → ℝ} {i : V}
    (hsne : s i ≠ 0) (hagree : 0 ≤ s i * msBelief G s u i) :
    |reinforceFieldsStep G γ s u i| = |s i| + γ * |msBelief G s u i| ∧
      Real.sign (reinforceFieldsStep G γ s u i) = Real.sign (s i) ∧
      0 < s i * reinforceFieldsStep G γ s u i := by
  refine ⟨reinforceFieldsStep_abs_eq G hγ.le s u i hagree, ?_, ?_⟩
  · rw [reinforceFieldsStep_apply]
    rcases lt_or_gt_of_ne hsne with hsneg | hspos
    · have hb : msBelief G s u i ≤ 0 := by
        by_contra hlt
        exact absurd hagree (not_le_of_gt (mul_neg_of_neg_of_pos hsneg (lt_of_not_ge hlt)))
      have hsum : s i + γ * msBelief G s u i < 0 := by nlinarith
      rw [Real.sign_of_neg hsum, Real.sign_of_neg hsneg]
    · have hb : 0 ≤ msBelief G s u i := nonneg_of_mul_nonneg_right hagree hspos
      have hsum : 0 < s i + γ * msBelief G s u i := by nlinarith
      rw [Real.sign_of_pos hsum, Real.sign_of_pos hspos]
  · rw [reinforceFieldsStep_apply, mul_add]
    have hpos : 0 < s i * s i := mul_self_pos.mpr hsne
    have hterm : 0 ≤ s i * (γ * msBelief G s u i) := by
      rw [← mul_assoc, mul_comm (s i) γ, mul_assoc]
      exact mul_nonneg hγ.le hagree
    linarith

/-- Whenever all Max-Sum beliefs vanish, `reinforceFieldsStep` fixes the external field `s`. -/
theorem reinforceFieldsStep_fixed_of_belief_zero {V F : Type*} [Fintype V] [Fintype F]
    (G : TannerGraph V F) (γ : ℝ) {s : V → ℝ} {u : F → V → ℝ}
    (hzero : ∀ i : V, msBelief G s u i = 0) :
    reinforceFieldsStep G γ s u = s := by
  ext i
  rw [reinforceFieldsStep_apply, hzero i, mul_zero, add_zero]

end Reinforcement

/-! ### 7. Survey Propagation (Zero-Temperature 1RSB) -/

section SurveyPropagation

/-- Integer message domain `[-J, J]` for finite-`J` Survey Propagation factor-to-variable
messages. -/
def spDomain (J : ℕ) : Finset ℤ :=
  Finset.Icc (-(J : ℤ)) (J : ℤ)

/-- Definitional unfolding of `spDomain`. -/
theorem spDomain_def (J : ℕ) : spDomain J = Finset.Icc (-(J : ℤ)) (J : ℤ) := by rfl

/-- Membership characterization for `spDomain`. -/
@[simp, grind =]
theorem mem_spDomain_iff (J : ℕ) (u : ℤ) :
    u ∈ spDomain J ↔ -(J : ℤ) ≤ u ∧ u ≤ (J : ℤ) := by
  simp [spDomain_def]

/-- `spDomain J` is always nonempty (`0 ∈ spDomain J`). -/
theorem spDomain_nonempty (J : ℕ) : (spDomain J).Nonempty :=
  ⟨0, by simp⟩

/-- Sharp integer message domain `[-1 - J * (dMax - 1), 1 + J * (dMax - 1)]` for finite-`J`
Survey Propagation variable-to-factor messages. -/
def spVarDomain (dMax J : ℕ) : Finset ℤ :=
  Finset.Icc (-1 - (J : ℤ) * ((dMax - 1 : ℕ) : ℤ)) (1 + (J : ℤ) * ((dMax - 1 : ℕ) : ℤ))

/-- Definitional unfolding of `spVarDomain`. -/
theorem spVarDomain_def (dMax J : ℕ) :
    spVarDomain dMax J =
      Finset.Icc (-1 - (J : ℤ) * ((dMax - 1 : ℕ) : ℤ))
        (1 + (J : ℤ) * ((dMax - 1 : ℕ) : ℤ)) := by rfl

/-- Membership characterization for `spVarDomain`. -/
@[simp, grind =]
theorem mem_spVarDomain_iff (dMax J : ℕ) (h : ℤ) :
    h ∈ spVarDomain dMax J ↔
      -1 - (J : ℤ) * ((dMax - 1 : ℕ) : ℤ) ≤ h ∧
        h ≤ 1 + (J : ℤ) * ((dMax - 1 : ℕ) : ℤ) := by
  simp [spVarDomain_def]

/-- When `1 ≤ dMax`, `((dMax - 1 : ℕ) : ℤ) = (dMax : ℤ) - 1`. -/
theorem spVarDomain_eq_of_one_le {dMax : ℕ} (hd : 1 ≤ dMax) (J : ℕ) :
    spVarDomain dMax J =
      Finset.Icc (-1 - (J : ℤ) * ((dMax : ℤ) - 1)) (1 + (J : ℤ) * ((dMax : ℤ) - 1)) := by
  rw [spVarDomain_def, Nat.cast_sub hd, Nat.cast_one]

/-- `spVarDomain dMax J` is always nonempty (`0 ∈ spVarDomain dMax J`). -/
theorem spVarDomain_nonempty (dMax J : ℕ) : (spVarDomain dMax J).Nonempty := by
  refine ⟨0, (mem_spVarDomain_iff dMax J 0).mpr ?_⟩
  have hnonneg : (0 : ℤ) ≤ (J : ℤ) * ((dMax - 1 : ℕ) : ℤ) := by positivity
  omega

/-- Integer soft-`J` variable-to-factor Max-Sum update `f^{ms}(u; s) = s + ∑ b, u b`. -/
def fVarMSInt {ι : Type*} [Fintype ι] (s : ℤ) (u : ι → ℤ) : ℤ :=
  s + ∑ b : ι, u b

/-- Definitional unfolding of `fVarMSInt`. -/
theorem fVarMSInt_def {ι : Type*} [Fintype ι] :
    (fVarMSInt (ι := ι)) = fun s u ↦ s + ∑ b : ι, u b := by rfl

/-- Pointwise evaluation of `fVarMSInt`. -/
@[simp, grind =]
theorem fVarMSInt_apply {ι : Type*} [Fintype ι] (s : ℤ) (u : ι → ℤ) :
    fVarMSInt s u = s + ∑ b : ι, u b := by rfl

/-- Sharp variable-message range bound: if `|s| ≤ 1`, every `u b ∈ spDomain J`, and
`Fintype.card ι ≤ dMax - 1`, then `fVarMSInt s u ∈ spVarDomain dMax J`. -/
theorem fVarMSInt_mem_spVarDomain {ι : Type*} [Fintype ι] {dMax J : ℕ}
    {s : ℤ} (hs : |s| ≤ 1) {u : ι → ℤ} (hu : ∀ b : ι, u b ∈ spDomain J)
    (hcard : Fintype.card ι ≤ dMax - 1) :
    fVarMSInt s u ∈ spVarDomain dMax J := by
  rw [mem_spVarDomain_iff, fVarMSInt_apply]
  have hs' : -1 ≤ s ∧ s ≤ 1 := abs_le.mp hs
  have hu' : ∀ b : ι, -(J : ℤ) ≤ u b ∧ u b ≤ (J : ℤ) := fun b ↦ (mem_spDomain_iff J _).mp (hu b)
  have hsum_ge : -((J : ℤ) * (Fintype.card ι : ℤ)) ≤ ∑ b : ι, u b :=
    (by simp [mul_comm] : -((J : ℤ) * (Fintype.card ι : ℤ)) = ∑ _b : ι, -(J : ℤ)).trans_le
      (Finset.sum_le_sum fun b _ ↦ (hu' b).1)
  have hsum_le : ∑ b : ι, u b ≤ (J : ℤ) * (Fintype.card ι : ℤ) :=
    (Finset.sum_le_sum fun b _ ↦ (hu' b).2).trans_eq (by simp [mul_comm])
  have hmul : (J : ℤ) * (Fintype.card ι : ℤ) ≤ (J : ℤ) * ((dMax - 1 : ℕ) : ℤ) :=
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hcard) (Nat.cast_nonneg J)
  constructor <;> linarith

/-- Integer soft-`J` factor-to-variable Max-Sum update `(146)`:
`sgn(∏ j, h j) * min(min_j |h j|, J)` (returning `J` when `κ` is empty). -/
def fFactorMSInt {κ : Type*} [Fintype κ] (J : ℕ) (h : κ → ℤ) : ℤ :=
  if hne : (Finset.univ : Finset κ).Nonempty then
    Int.sign (∏ j : κ, h j) * min ((Finset.univ : Finset κ).inf' hne fun j ↦ |h j|) (J : ℤ)
  else (J : ℤ)

/-- Definitional unfolding of `fFactorMSInt`. -/
theorem fFactorMSInt_def {κ : Type*} [Fintype κ] (J : ℕ) :
    (fFactorMSInt (κ := κ) J) = fun h ↦
      if hne : (Finset.univ : Finset κ).Nonempty then
        Int.sign (∏ j : κ, h j) * min ((Finset.univ : Finset κ).inf' hne fun j ↦ |h j|) (J : ℤ)
      else (J : ℤ) := by rfl

/-- Pointwise evaluation of `fFactorMSInt`. -/
@[simp, grind =]
theorem fFactorMSInt_apply {κ : Type*} [Fintype κ] (J : ℕ) (h : κ → ℤ) :
    fFactorMSInt J h =
      if hne : (Finset.univ : Finset κ).Nonempty then
        Int.sign (∏ j : κ, h j) * min ((Finset.univ : Finset κ).inf' hne fun j ↦ |h j|) (J : ℤ)
      else (J : ℤ) := by rfl

/-- `fFactorMSInt J h` always lies in `spDomain J = [-J, J]`. -/
theorem fFactorMSInt_mem_spDomain {κ : Type*} [Fintype κ] (J : ℕ) (h : κ → ℤ) :
    fFactorMSInt J h ∈ spDomain J := by
  rw [mem_spDomain_iff, fFactorMSInt_apply]
  split_ifs with hne
  · set m := min ((Finset.univ : Finset κ).inf' hne fun j ↦ |h j|) (J : ℤ)
    have hm0 : 0 ≤ m := le_min (Finset.le_inf' hne _ fun j _ ↦ abs_nonneg _) (Nat.cast_nonneg J)
    have hmJ : m ≤ (J : ℤ) := min_le_right _ _
    rcases lt_trichotomy (∏ j : κ, h j) 0 with hneg | h0 | hpos
    · rw [Int.sign_eq_neg_one_of_neg hneg]; omega
    · rw [h0, Int.sign_zero, zero_mul]; omega
    · rw [Int.sign_eq_one_of_pos hpos]; omega
  · omega

/-- Unnormalized single-instance Survey Propagation variable-to-factor update `(287)`. -/
noncomputable def unnormSPVar {V F : Type*} [Fintype V] [Fintype F] [DecidableEq F]
    (G : TannerGraph V F) (J : ℕ) (y : ℝ) (s : V → ℤ)
    (q : F → V → ℤ → ℝ) (i : V) (a : F) (h : ℤ) : ℝ :=
  Real.exp (y * |(h : ℝ)|) *
    ∑ u : ↥((G.checkNeighbors i).erase a) → ↥(spDomain J),
      (∏ b : ↥((G.checkNeighbors i).erase a),
        q b.1 i (u b).1 * Real.exp (-y * |((u b).1 : ℝ)|)) *
      if h = fVarMSInt (s i) (fun b ↦ (u b).1) then 1 else 0

/-- Definitional unfolding of `unnormSPVar`. -/
theorem unnormSPVar_def {V F : Type*} [Fintype V] [Fintype F] [DecidableEq F]
    (G : TannerGraph V F) (J : ℕ) (y : ℝ) (s : V → ℤ) (q : F → V → ℤ → ℝ) :
    unnormSPVar G J y s q = fun i a (h : ℤ) ↦
      Real.exp (y * |(h : ℝ)|) *
        ∑ u : ↥((G.checkNeighbors i).erase a) → ↥(spDomain J),
          (∏ b : ↥((G.checkNeighbors i).erase a),
            q b.1 i (u b).1 * Real.exp (-y * |((u b).1 : ℝ)|)) *
          if h = fVarMSInt (s i) (fun b ↦ (u b).1) then 1 else 0 := by rfl

/-- Pointwise evaluation of `unnormSPVar`. -/
@[simp, grind =]
theorem unnormSPVar_apply {V F : Type*} [Fintype V] [Fintype F] [DecidableEq F]
    (G : TannerGraph V F) (J : ℕ) (y : ℝ) (s : V → ℤ)
    (q : F → V → ℤ → ℝ) (i : V) (a : F) (h : ℤ) :
    unnormSPVar G J y s q i a h =
      Real.exp (y * |(h : ℝ)|) *
        ∑ u : ↥((G.checkNeighbors i).erase a) → ↥(spDomain J),
          (∏ b : ↥((G.checkNeighbors i).erase a),
            q b.1 i (u b).1 * Real.exp (-y * |((u b).1 : ℝ)|)) *
          if h = fVarMSInt (s i) (fun b ↦ (u b).1) then 1 else 0 := by rfl

/-- Normalization partition function `z^{1rsb}_{i → a}` for the SP variable update `(287)`. -/
noncomputable def zSPVar {V F : Type*} [Fintype V] [Fintype F] [DecidableEq F]
    (G : TannerGraph V F) (dMax J : ℕ) (y : ℝ) (s : V → ℤ)
    (q : F → V → ℤ → ℝ) (i : V) (a : F) : ℝ :=
  ∑ h ∈ spVarDomain dMax J, unnormSPVar G J y s q i a h

/-- Definitional unfolding of `zSPVar`. -/
theorem zSPVar_def {V F : Type*} [Fintype V] [Fintype F] [DecidableEq F]
    (G : TannerGraph V F) (dMax J : ℕ) (y : ℝ) (s : V → ℤ) (q : F → V → ℤ → ℝ) :
    zSPVar G dMax J y s q = fun i a ↦
      ∑ h ∈ spVarDomain dMax J, unnormSPVar G J y s q i a h := by rfl

/-- Pointwise evaluation of `zSPVar`. -/
@[simp, grind =]
theorem zSPVar_apply {V F : Type*} [Fintype V] [Fintype F] [DecidableEq F]
    (G : TannerGraph V F) (dMax J : ℕ) (y : ℝ) (s : V → ℤ)
    (q : F → V → ℤ → ℝ) (i : V) (a : F) :
    zSPVar G dMax J y s q i a = ∑ h ∈ spVarDomain dMax J, unnormSPVar G J y s q i a h := by rfl

/-- Normalized Survey Propagation variable-to-factor update `p_{i → a}(h)` `(287)`. -/
noncomputable def spVarStep {V F : Type*} [Fintype V] [Fintype F] [DecidableEq F]
    (G : TannerGraph V F) (dMax J : ℕ) (y : ℝ) (s : V → ℤ)
    (q : F → V → ℤ → ℝ) (i : V) (a : F) (h : ℤ) : ℝ :=
  unnormSPVar G J y s q i a h / zSPVar G dMax J y s q i a

/-- Definitional unfolding of `spVarStep`. -/
theorem spVarStep_def {V F : Type*} [Fintype V] [Fintype F] [DecidableEq F]
    (G : TannerGraph V F) (dMax J : ℕ) (y : ℝ) (s : V → ℤ) (q : F → V → ℤ → ℝ) :
    spVarStep G dMax J y s q = fun i a h ↦
      unnormSPVar G J y s q i a h / zSPVar G dMax J y s q i a := by rfl

/-- Pointwise evaluation of `spVarStep`. -/
@[simp, grind =]
theorem spVarStep_apply {V F : Type*} [Fintype V] [Fintype F] [DecidableEq F]
    (G : TannerGraph V F) (dMax J : ℕ) (y : ℝ) (s : V → ℤ)
    (q : F → V → ℤ → ℝ) (i : V) (a : F) (h : ℤ) :
    spVarStep G dMax J y s q i a h =
      unnormSPVar G J y s q i a h / zSPVar G dMax J y s q i a := by rfl

/-- Normalization of `spVarStep` over `spVarDomain dMax J` when `zSPVar ≠ 0`. -/
theorem sum_spVarStep_eq_one {V F : Type*} [Fintype V] [Fintype F] [DecidableEq F]
    (G : TannerGraph V F) (dMax J : ℕ) (y : ℝ) (s : V → ℤ) (q : F → V → ℤ → ℝ)
    (i : V) (a : F) (hz : zSPVar G dMax J y s q i a ≠ 0) :
    ∑ h ∈ spVarDomain dMax J, spVarStep G dMax J y s q i a h = 1 := by
  simp_rw [spVarStep_apply, ← Finset.sum_div, ← zSPVar_apply]
  exact div_self hz

/-- Unnormalized single-instance Survey Propagation factor-to-variable update `(290)`. -/
noncomputable def unnormSPFactor {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V]
    (G : TannerGraph V F) (dMax J : ℕ) (p : V → F → ℤ → ℝ) (a : F) (i : V) (u : ℤ) : ℝ :=
  ∑ h : ↥((G.vnNeighbors a).erase i) → ↥(spVarDomain dMax J),
    (∏ j : ↥((G.vnNeighbors a).erase i), p j.1 a (h j).1) *
      if u = fFactorMSInt J (fun j ↦ (h j).1) then 1 else 0

/-- Definitional unfolding of `unnormSPFactor`. -/
theorem unnormSPFactor_def {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V]
    (G : TannerGraph V F) (dMax J : ℕ) (p : V → F → ℤ → ℝ) :
    unnormSPFactor G dMax J p = fun a i u ↦
      ∑ h : ↥((G.vnNeighbors a).erase i) → ↥(spVarDomain dMax J),
        (∏ j : ↥((G.vnNeighbors a).erase i), p j.1 a (h j).1) *
          if u = fFactorMSInt J (fun j ↦ (h j).1) then 1 else 0 := by rfl

/-- Pointwise evaluation of `unnormSPFactor`. -/
@[simp, grind =]
theorem unnormSPFactor_apply {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V]
    (G : TannerGraph V F) (dMax J : ℕ) (p : V → F → ℤ → ℝ) (a : F) (i : V) (u : ℤ) :
    unnormSPFactor G dMax J p a i u =
      ∑ h : ↥((G.vnNeighbors a).erase i) → ↥(spVarDomain dMax J),
        (∏ j : ↥((G.vnNeighbors a).erase i), p j.1 a (h j).1) *
          if u = fFactorMSInt J (fun j ↦ (h j).1) then 1 else 0 := by rfl

/-- Normalization partition function `\hat{z}^{1rsb}_{a → i}` for the SP factor update `(290)`. -/
noncomputable def zSPFactor {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V]
    (G : TannerGraph V F) (dMax J : ℕ) (p : V → F → ℤ → ℝ) (a : F) (i : V) : ℝ :=
  ∑ u ∈ spDomain J, unnormSPFactor G dMax J p a i u

/-- Definitional unfolding of `zSPFactor`. -/
theorem zSPFactor_def {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V]
    (G : TannerGraph V F) (dMax J : ℕ) (p : V → F → ℤ → ℝ) :
    zSPFactor G dMax J p = fun a i ↦ ∑ u ∈ spDomain J, unnormSPFactor G dMax J p a i u := by rfl

/-- Pointwise evaluation of `zSPFactor`. -/
@[simp, grind =]
theorem zSPFactor_apply {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V]
    (G : TannerGraph V F) (dMax J : ℕ) (p : V → F → ℤ → ℝ) (a : F) (i : V) :
    zSPFactor G dMax J p a i = ∑ u ∈ spDomain J, unnormSPFactor G dMax J p a i u := by rfl

/-- Normalized Survey Propagation factor-to-variable update `q_{a → i}(u)` `(290)`. -/
noncomputable def spFactorStep {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V]
    (G : TannerGraph V F) (dMax J : ℕ) (p : V → F → ℤ → ℝ) (a : F) (i : V) (u : ℤ) : ℝ :=
  unnormSPFactor G dMax J p a i u / zSPFactor G dMax J p a i

/-- Definitional unfolding of `spFactorStep`. -/
theorem spFactorStep_def {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V]
    (G : TannerGraph V F) (dMax J : ℕ) (p : V → F → ℤ → ℝ) :
    spFactorStep G dMax J p = fun a i u ↦
      unnormSPFactor G dMax J p a i u / zSPFactor G dMax J p a i := by rfl

/-- Pointwise evaluation of `spFactorStep`. -/
@[simp, grind =]
theorem spFactorStep_apply {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V]
    (G : TannerGraph V F) (dMax J : ℕ) (p : V → F → ℤ → ℝ) (a : F) (i : V) (u : ℤ) :
    spFactorStep G dMax J p a i u =
      unnormSPFactor G dMax J p a i u / zSPFactor G dMax J p a i := by rfl

/-- Normalization of `spFactorStep` over `spDomain J` when `zSPFactor ≠ 0`. -/
theorem sum_spFactorStep_eq_one {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V]
    (G : TannerGraph V F) (dMax J : ℕ) (p : V → F → ℤ → ℝ)
    (a : F) (i : V) (hz : zSPFactor G dMax J p a i ≠ 0) :
    ∑ u ∈ spDomain J, spFactorStep G dMax J p a i u = 1 := by
  simp_rw [spFactorStep_apply, ← Finset.sum_div, ← zSPFactor_apply]
  exact div_self hz

/-- Single-instance Survey Propagation (zero-temperature 1RSB) fixed-point equations
`(287)-(291)`. -/
def IsSPFixedPoint {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
    (G : TannerGraph V F) (dMax J : ℕ) (y : ℝ) (s : V → ℤ)
    (p : V → F → ℤ → ℝ) (q : F → V → ℤ → ℝ) : Prop :=
  (∀ i a, G.adj i a → p i a = spVarStep G dMax J y s q i a) ∧
  (∀ a i, G.adj i a → q a i = spFactorStep G dMax J p a i)

/-- Definitional unfolding of `IsSPFixedPoint`. -/
theorem isSPFixedPoint_def {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
    (G : TannerGraph V F) (dMax J : ℕ) (y : ℝ) (s : V → ℤ)
    (p : V → F → ℤ → ℝ) (q : F → V → ℤ → ℝ) :
    IsSPFixedPoint G dMax J y s p q =
      ((∀ i a, G.adj i a → p i a = spVarStep G dMax J y s q i a) ∧
       (∀ a i, G.adj i a → q a i = spFactorStep G dMax J p a i)) := by rfl

/-- Characterization of `IsSPFixedPoint`. -/
@[simp, grind =]
theorem isSPFixedPoint_iff {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
    (G : TannerGraph V F) (dMax J : ℕ) (y : ℝ) (s : V → ℤ)
    (p : V → F → ℤ → ℝ) (q : F → V → ℤ → ℝ) :
    IsSPFixedPoint G dMax J y s p q ↔
      (∀ i a, G.adj i a → p i a = spVarStep G dMax J y s q i a) ∧
      (∀ a i, G.adj i a → q a i = spFactorStep G dMax J p a i) := by rfl

/-- Integer soft-`J` Max-Sum fixed-point equations `(127)` and `(146)`. -/
def IsSoftMSIntFixedPoint {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
    (G : TannerGraph V F) (J : ℕ) (s : V → ℤ) (h : V → F → ℤ) (u : F → V → ℤ) : Prop :=
  (∀ i a, G.adj i a →
    h i a = fVarMSInt (s i) fun b : ↥((G.checkNeighbors i).erase a) ↦ u b.1 i) ∧
  (∀ a i, G.adj i a →
    u a i = fFactorMSInt J fun j : ↥((G.vnNeighbors a).erase i) ↦ h j.1 a)

/-- Definitional unfolding of `IsSoftMSIntFixedPoint`. -/
theorem isSoftMSIntFixedPoint_def {V F : Type*} [Fintype V] [Fintype F]
    [DecidableEq V] [DecidableEq F] (G : TannerGraph V F) (J : ℕ)
    (s : V → ℤ) (h : V → F → ℤ) (u : F → V → ℤ) :
    IsSoftMSIntFixedPoint G J s h u =
      ((∀ i a, G.adj i a →
          h i a = fVarMSInt (s i) fun b : ↥((G.checkNeighbors i).erase a) ↦ u b.1 i) ∧
       (∀ a i, G.adj i a →
          u a i = fFactorMSInt J fun j : ↥((G.vnNeighbors a).erase i) ↦ h j.1 a)) := by rfl

/-- Characterization of `IsSoftMSIntFixedPoint`. -/
@[simp, grind =]
theorem isSoftMSIntFixedPoint_iff {V F : Type*} [Fintype V] [Fintype F]
    [DecidableEq V] [DecidableEq F] (G : TannerGraph V F) (J : ℕ)
    (s : V → ℤ) (h : V → F → ℤ) (u : F → V → ℤ) :
    IsSoftMSIntFixedPoint G J s h u ↔
      (∀ i a, G.adj i a →
        h i a = fVarMSInt (s i) fun b : ↥((G.checkNeighbors i).erase a) ↦ u b.1 i) ∧
      (∀ a i, G.adj i a →
        u a i = fFactorMSInt J fun j : ↥((G.vnNeighbors a).erase i) ↦ h j.1 a) := by rfl

/-- Trivial RS embedding `(307)-(308)`: any bounded integer soft-`J` Max-Sum fixed point
`(hStar, uStar)` embeds as Dirac message distributions `p_{i → a}(h) = δ_{h, h*_{i → a}}` and
`q_{a → i}(u) = δ_{u, u*_{a → i}}` solving the single-instance Survey Propagation equations
`IsSPFixedPoint` for every Parisi weight `y : ℝ`. -/
theorem isSPFixedPoint_dirac_of_softMS {V F : Type*} [Fintype V] [Fintype F]
    [DecidableEq V] [DecidableEq F] {G : TannerGraph V F} {dMax J : ℕ}
    (hdeg : ∀ i : V, G.vnDegree i ≤ dMax) {s : V → ℤ} (hs : ∀ i : V, |s i| ≤ 1)
    {hStar : V → F → ℤ} {uStar : F → V → ℤ} (hfp : IsSoftMSIntFixedPoint G J s hStar uStar)
    (y : ℝ) :
    IsSPFixedPoint G dMax J y s
      (fun i a h ↦ if h = hStar i a then 1 else 0)
      (fun a i u ↦ if u = uStar a i then 1 else 0) := by
  let p : V → F → ℤ → ℝ := fun i a h ↦ if h = hStar i a then 1 else 0
  let q : F → V → ℤ → ℝ := fun a i u ↦ if u = uStar a i then 1 else 0
  change IsSPFixedPoint G dMax J y s p q
  have hu_mem : ∀ (a : F) (i : V), G.adj i a → uStar a i ∈ spDomain J := fun a i hadj ↦ by
    rw [hfp.2 a i hadj]; exact fFactorMSInt_mem_spDomain J _
  have hh_mem : ∀ (i : V) (a : F), G.adj i a → hStar i a ∈ spVarDomain dMax J := fun i a hadj ↦ by
    rw [hfp.1 i a hadj]
    refine fVarMSInt_mem_spVarDomain (hs i) (fun b ↦ hu_mem b.1 i
      ((G.mem_checkNeighbors i b.1).mp (Finset.mem_of_mem_erase b.2))) ?_
    have hcard : ((G.checkNeighbors i).erase a).card + 1 = G.vnDegree i := by
      rw [TannerGraph.vnDegree_def, Finset.card_erase_add_one ((G.mem_checkNeighbors i a).mpr hadj)]
    have hdi := hdeg i; rw [Fintype.card_coe]; omega
  rw [isSPFixedPoint_iff]
  refine ⟨fun i a hadj ↦ ?_, fun a i hadj ↦ ?_⟩
  · ext h
    let u₀ : ↥((G.checkNeighbors i).erase a) → ↥(spDomain J) := fun b ↦
      ⟨uStar b.1 i, hu_mem b.1 i ((G.mem_checkNeighbors i b.1).mp (Finset.mem_of_mem_erase b.2))⟩
    have hunnorm : ∀ w : ℤ, unnormSPVar G J y s q i a w =
        Real.exp (y * |(w : ℝ)|) *
          (∏ b : ↥((G.checkNeighbors i).erase a), Real.exp (-y * |(uStar b.1 i : ℝ)|)) *
          if w = hStar i a then 1 else 0 := fun w ↦ by
      rw [unnormSPVar_apply, mul_assoc]; congr 1
      rw [Finset.sum_eq_single u₀]
      · have hprod1 : (∏ b : ↥((G.checkNeighbors i).erase a),
            q b.1 i (u₀ b).1 * Real.exp (-y * |((u₀ b).1 : ℝ)|)) =
            ∏ b : ↥((G.checkNeighbors i).erase a), Real.exp (-y * |(uStar b.1 i : ℝ)|) :=
          Finset.prod_congr rfl fun b _ ↦ by simp [q, u₀]
        rw [hprod1, (hfp.1 i a hadj).symm]
      · intro u _ hne
        obtain ⟨b, hb⟩ := Function.ne_iff.mp hne
        have hval : (u b).1 ≠ uStar b.1 i := fun heq ↦ hb (Subtype.ext heq)
        rw [Finset.prod_eq_zero (Finset.mem_univ b) (by simp [q, hval]), zero_mul]
      · exact fun hmem ↦ absurd (Finset.mem_univ u₀) hmem
    have hz_eq : zSPVar G dMax J y s q i a =
        Real.exp (y * |(hStar i a : ℝ)|) *
          ∏ b : ↥((G.checkNeighbors i).erase a), Real.exp (-y * |(uStar b.1 i : ℝ)|) := by
      rw [zSPVar_apply, Finset.sum_eq_single (hStar i a)]
      · rw [hunnorm, ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne, mul_one]
      · exact fun w _ hw ↦ by rw [hunnorm w, ite_eq_right_iff.mpr fun h ↦ absurd h hw, mul_zero]
      · exact fun hmem ↦ absurd (hh_mem i a hadj) hmem
    have hz_pos : 0 < zSPVar G dMax J y s q i a := by
      rw [hz_eq]; exact mul_pos (Real.exp_pos _) (Finset.prod_pos fun _ _ ↦ Real.exp_pos _)
    rw [spVarStep_apply, hunnorm h]; dsimp only [p]
    by_cases hw : h = hStar i a
    · subst hw; rw [ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne, mul_one, ← hz_eq]
      exact (div_self hz_pos.ne').symm
    · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hw, mul_zero, zero_div]
  · ext u
    let h₀ : ↥((G.vnNeighbors a).erase i) → ↥(spVarDomain dMax J) := fun j ↦
      ⟨hStar j.1 a, hh_mem j.1 a ((G.mem_vnNeighbors a j.1).mp (Finset.mem_of_mem_erase j.2))⟩
    have hunnorm : ∀ w : ℤ, unnormSPFactor G dMax J p a i w =
        if w = uStar a i then 1 else 0 := fun w ↦ by
      rw [unnormSPFactor_apply, Finset.sum_eq_single h₀]
      · have hprod1 : (∏ j : ↥((G.vnNeighbors a).erase i), p j.1 a (h₀ j).1) = 1 :=
          Finset.prod_eq_one fun j _ ↦ by simp [p, h₀]
        rw [hprod1, one_mul, (hfp.2 a i hadj).symm]
      · intro hVec _ hne
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
        have hval : (hVec j).1 ≠ hStar j.1 a := fun heq ↦ hj (Subtype.ext heq)
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [p, hval]), zero_mul]
      · exact fun hmem ↦ absurd (Finset.mem_univ h₀) hmem
    have hz_eq : zSPFactor G dMax J p a i = 1 := by
      rw [zSPFactor_apply, Finset.sum_eq_single (uStar a i)]
      · rw [hunnorm, ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne]
      · exact fun w _ hw ↦ by rw [hunnorm w, ite_eq_right_iff.mpr fun h ↦ absurd h hw]
      · exact fun hmem ↦ absurd (hu_mem a i hadj) hmem
    rw [spFactorStep_apply, hunnorm u, hz_eq, div_one]

/-- Non-degenerate 3-variable, 2-factor tree witness (`vnDegree 1 = 2 = dMax`, `J = 1`) jointly
inhabiting `IsSoftMSIntFixedPoint` and `IsSPFixedPoint` via `isSPFixedPoint_dirac_of_softMS`
for every Parisi parameter `y : ℝ`. -/
theorem exists_isSoftMSIntFixedPoint_and_isSPFixedPoint (y : ℝ) :
    ∃ (G : TannerGraph (Fin 3) (Fin 2)) (s : Fin 3 → ℤ)
      (hStar : Fin 3 → Fin 2 → ℤ) (uStar : Fin 2 → Fin 3 → ℤ),
      (∀ i : Fin 3, G.vnDegree i ≤ 2) ∧ (∀ i : Fin 3, |s i| ≤ 1) ∧
      IsSoftMSIntFixedPoint G 1 s hStar uStar ∧
      IsSPFixedPoint G 2 1 y s
        (fun i a h ↦ if h = hStar i a then 1 else 0)
        (fun a i u ↦ if u = uStar a i then 1 else 0) := by
  let G : TannerGraph (Fin 3) (Fin 2) := ⟨fun i a ↦ i.1 = a.1 ∨ i.1 = a.1 + 1⟩
  let s : Fin 3 → ℤ := fun _ ↦ 1
  let hStar : Fin 3 → Fin 2 → ℤ := fun i _ ↦ if i = 1 then 2 else 1
  let uStar : Fin 2 → Fin 3 → ℤ := fun _ _ ↦ 1
  have hc0 : G.checkNeighbors 0 = {0} := by
    ext ⟨a, ha⟩; simp [G, TannerGraph.mem_checkNeighbors]; omega
  have hc1 : G.checkNeighbors 1 = {0, 1} := by
    ext ⟨a, ha⟩; simp [G, TannerGraph.mem_checkNeighbors]; omega
  have hc2 : G.checkNeighbors 2 = {1} := by
    ext ⟨a, ha⟩; simp [G, TannerGraph.mem_checkNeighbors]; omega
  have hvn : ∀ i : Fin 3, G.vnDegree i = if i = 1 then 2 else 1 := fun i ↦ by
    match i with
    | 0 => simp [TannerGraph.vnDegree_def, hc0]
    | 1 => simp [TannerGraph.vnDegree_def, hc1]
    | 2 => simp [TannerGraph.vnDegree_def, hc2]
  have hdeg : ∀ i : Fin 3, G.vnDegree i ≤ 2 := fun i ↦ by rw [hvn i]; split_ifs <;> omega
  have hs : ∀ i : Fin 3, |s i| ≤ 1 := fun _ ↦ by norm_num [s]
  have hfp : IsSoftMSIntFixedPoint G 1 s hStar uStar := by
    rw [isSoftMSIntFixedPoint_iff]
    refine ⟨fun i a hadj ↦ ?_, fun a i _ ↦ ?_⟩
    · have hcard : ((G.checkNeighbors i).erase a).card + 1 = G.vnDegree i := by
        rw [TannerGraph.vnDegree_def,
          Finset.card_erase_add_one ((G.mem_checkNeighbors i a).mpr hadj)]
      simp only [fVarMSInt_apply, s, uStar, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        nsmul_eq_mul, mul_one, hStar]
      have hd := hvn i; split_ifs at hd ⊢ <;> omega
    · simp only [uStar, fFactorMSInt_apply, Nat.cast_one]; split_ifs with hne
      · have hpos : ∀ j : ↥((G.vnNeighbors a).erase i), 0 < hStar j.1 a := fun j ↦ by
          dsimp [hStar]; split_ifs <;> omega
        have hge : ∀ j : ↥((G.vnNeighbors a).erase i), 1 ≤ |hStar j.1 a| := fun j ↦ by
          dsimp [hStar]; split_ifs <;> norm_num
        rw [Int.sign_eq_one_of_pos (Finset.prod_pos fun j _ ↦ hpos j), one_mul,
          min_eq_right (Finset.le_inf' hne _ fun j _ ↦ hge j)]
      · rfl
  exact ⟨G, s, hStar, uStar, hdeg, hs, hfp, isSPFixedPoint_dirac_of_softMS hdeg hs hfp y⟩

end SurveyPropagation

end Papers.arxiv_2207_00504
