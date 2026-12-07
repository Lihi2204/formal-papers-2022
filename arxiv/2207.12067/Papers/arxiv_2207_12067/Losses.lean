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

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Homomorphism Autoencoder Loss Functions

This module formalizes the objective functions and basic analytic properties for the Homomorphism
Autoencoder (HAE), including prefix operator products along action sequences, multi-step latent
prediction and reconstruction losses, the two-step HAE objective, all-subsequence multi-step
losses, non-negativity, continuity, vanishing characterizations, and the trivial constant-encoder
solution to the prediction objective.

## Main declarations

* `prefixProd`: Left-composed prefix products of linear operators along an action sequence.
* `latentPredLoss`, `reconLoss`, `haeLoss`: Multi-step latent prediction loss, multi-step
  reconstruction loss, and the two-step HAE objective, with non-negativity, continuity, and
  zero-locus characterizations.
* `sliceAct`, `sliceObs`, `subseqPredLoss`, `subseqReconLoss`, `theoryLoss`: All-subsequence
  prediction, reconstruction, and composite theoretical objectives, with continuity, vanishing
  step equations, and vanishing on equivariant trajectories.
* `prop_trivial_pointwise`, `prop_trivial_expectation`: Pointwise and expected vanishing of the
  one-step prediction loss under the trivial identity representation and a constant encoder.

## Source correspondence

* Section 3.2 and Section 4: `prefixProd`, `latentPredLoss`, `reconLoss`, `haeLoss`.
* Appendix B.1: `sliceAct`, `subseqPredLoss`, `subseqReconLoss`, `theoryLoss`, and vanishing
  characterizations used in the theoretical guarantees.
* Appendix B.1 (`prop:trivial`): `prop_trivial_pointwise`, `prop_trivial_expectation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_12067

section PrefixProduct

/-- Left-composed prefix product of linear operators along an action sequence `g : Fin N → G`,
mapping step `0` to the identity operator and step `i + 1` to `ρ (g i) ∘L prefixProd ρ g i`. -/
def prefixProd {G Z : Type*} [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    (ρ : G → Z →L[ℝ] Z) {N : ℕ} (g : Fin N → G) : Fin (N + 1) → (Z →L[ℝ] Z) :=
  Fin.induction (ContinuousLinearMap.id ℝ Z) (fun i acc ↦ ρ (g i) ∘L acc)

/-- At step zero, the prefix product of operators is the identity map. -/
@[simp]
theorem prefixProd_zero {G Z : Type*} [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    (ρ : G → Z →L[ℝ] Z) {N : ℕ} (g : Fin N → G) :
    prefixProd ρ g 0 = ContinuousLinearMap.id ℝ Z := by
  simp [prefixProd]

/-- At successor step `i.succ`, the prefix product composes `ρ (g i)` on the left with the
prefix product at `i.castSucc`. -/
@[simp]
theorem prefixProd_succ {G Z : Type*} [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    (ρ : G → Z →L[ℝ] Z) {N : ℕ} (g : Fin N → G) (i : Fin N) :
    prefixProd ρ g i.succ = ρ (g i) ∘L prefixProd ρ g i.castSucc := by
  simp [prefixProd]

/-- At step one, the prefix product evaluates to `ρ (g 0)`. -/
theorem prefixProd_one {G Z : Type*} [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    (ρ : G → Z →L[ℝ] Z) {N : ℕ} (g : Fin (N + 1) → G) :
    prefixProd ρ g 1 = ρ (g 0) := by
  change prefixProd ρ g (0 : Fin (N + 1)).succ = ρ (g 0)
  rw [prefixProd_succ, show (0 : Fin (N + 1)).castSucc = 0 from rfl, prefixProd_zero,
    ContinuousLinearMap.comp_id]

/-- At step two, the prefix product evaluates to `ρ (g 1) ∘L ρ (g 0)`. -/
theorem prefixProd_two {G Z : Type*} [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    (ρ : G → Z →L[ℝ] Z) {N : ℕ} (g : Fin (N + 2) → G) :
    prefixProd ρ g 2 = ρ (g 1) ∘L ρ (g 0) := by
  change prefixProd ρ g (1 : Fin (N + 2)).succ = ρ (g 1) ∘L ρ (g 0)
  rw [prefixProd_succ, show (1 : Fin (N + 2)).castSucc = 1 from rfl, prefixProd_one]

/-- For each fixed step index `j`, the prefix product depends continuously on the action
sequence `g` whenever `ρ` is continuous. -/
theorem continuous_prefixProd_eval {G Z : Type*} [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {ρ : G → Z →L[ℝ] Z} (hρ : Continuous ρ) (N : ℕ) (j : Fin (N + 1)) :
    Continuous (fun g : Fin N → G ↦ prefixProd ρ g j) := by
  induction j using Fin.induction with
  | zero =>
    simpa only [prefixProd_zero] using continuous_const
  | succ i ih =>
    convert (ContinuousLinearMap.compL ℝ Z Z Z).continuous₂.comp
      ((hρ.comp (continuous_apply i)).prodMk ih) using 1
    ext g
    simp

/-- The prefix product map `g ↦ prefixProd ρ g` is continuous whenever `ρ` is continuous. -/
theorem continuous_prefixProd {G Z : Type*} [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {ρ : G → Z →L[ℝ] Z} (hρ : Continuous ρ) (N : ℕ) :
    Continuous (fun g : Fin N → G ↦ prefixProd ρ g) :=
  continuous_pi (continuous_prefixProd_eval hρ N)

end PrefixProduct

section SingleTrajectoryLosses

/-- Multi-step latent prediction loss along an observation-action rollout `(o, g)`: sums the
squared norm discrepancies between encoded future observations `h (o (j + 1))` and latent
predictions obtained by applying `prefixProd ρ g (j + 1)` to the initial encoding `h (o 0)`. -/
def latentPredLoss {O G Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {N : ℕ} (ρ : G → Z →L[ℝ] Z) (h : O → Z)
    (o : Fin (N + 1) → O) (g : Fin N → G) : ℝ :=
  ∑ j : Fin N, ‖h (o j.succ) - prefixProd ρ g j.succ (h (o 0))‖ ^ 2

/-- Multi-step reconstruction loss along an observation-action rollout `(o, g)`: sums the
squared norm discrepancies between observed states `o j` and decoded latent rollout predictions
`d (prefixProd ρ g j (h (o 0)))` for `j` from `0` to `N`. -/
def reconLoss {O G Z : Type*} [NormedAddCommGroup O]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {N : ℕ} (ρ : G → Z →L[ℝ] Z) (h : O → Z) (d : Z → O)
    (o : Fin (N + 1) → O) (g : Fin N → G) : ℝ :=
  ∑ j : Fin (N + 1), ‖o j - d (prefixProd ρ g j (h (o 0)))‖ ^ 2

/-- Definitional unfolding of `reconLoss`. -/
theorem reconLoss_def {O G Z : Type*} [NormedAddCommGroup O]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {N : ℕ} (ρ : G → Z →L[ℝ] Z) (h : O → Z) (d : Z → O)
    (o : Fin (N + 1) → O) (g : Fin N → G) :
    reconLoss ρ h d o g = ∑ j : Fin (N + 1), ‖o j - d (prefixProd ρ g j (h (o 0)))‖ ^ 2 :=
  rfl

/-- Two-step Homomorphism Autoencoder training objective combining the two-step reconstruction
loss and the `γ`-weighted two-step latent prediction loss. -/
def haeLoss {O G Z : Type*} [NormedAddCommGroup O]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (γ : ℝ) (ρ : G → Z →L[ℝ] Z) (h : O → Z) (d : Z → O)
    (o : Fin 3 → O) (g : Fin 2 → G) : ℝ :=
  reconLoss ρ h d o g + γ * latentPredLoss ρ h o g

/-- The multi-step latent prediction loss is non-negative. -/
theorem latentPredLoss_nonneg {O G Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {N : ℕ} (ρ : G → Z →L[ℝ] Z) (h : O → Z)
    (o : Fin (N + 1) → O) (g : Fin N → G) :
    0 ≤ latentPredLoss ρ h o g :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The multi-step reconstruction loss is non-negative. -/
theorem reconLoss_nonneg {O G Z : Type*} [NormedAddCommGroup O]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {N : ℕ} (ρ : G → Z →L[ℝ] Z) (h : O → Z) (d : Z → O)
    (o : Fin (N + 1) → O) (g : Fin N → G) :
    0 ≤ reconLoss ρ h d o g :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The two-step HAE objective is non-negative when `γ ≥ 0`. -/
theorem haeLoss_nonneg {O G Z : Type*} [NormedAddCommGroup O]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {γ : ℝ} (hγ : 0 ≤ γ) (ρ : G → Z →L[ℝ] Z) (h : O → Z) (d : Z → O)
    (o : Fin 3 → O) (g : Fin 2 → G) :
    0 ≤ haeLoss γ ρ h d o g :=
  add_nonneg (reconLoss_nonneg ρ h d o g) (mul_nonneg hγ (latentPredLoss_nonneg ρ h o g))

/-- The multi-step latent prediction loss is jointly continuous in `(o, g)` when `ρ` and `h`
are continuous. -/
theorem continuous_latentPredLoss {O G Z : Type*} [TopologicalSpace O] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {ρ : G → Z →L[ℝ] Z} (hρ : Continuous ρ) {h : O → Z} (hh : Continuous h) (N : ℕ) :
    Continuous (fun p : (Fin (N + 1) → O) × (Fin N → G) ↦ latentPredLoss ρ h p.1 p.2) := by
  refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
  have hobs : Continuous (fun p : (Fin (N + 1) → O) × (Fin N → G) ↦ h (p.1 j.succ)) :=
    hh.comp ((continuous_apply j.succ).comp continuous_fst)
  have hinit : Continuous (fun p : (Fin (N + 1) → O) × (Fin N → G) ↦ h (p.1 0)) :=
    hh.comp ((continuous_apply 0).comp continuous_fst)
  have hop : Continuous (fun p : (Fin (N + 1) → O) × (Fin N → G) ↦
      prefixProd ρ p.2 j.succ) :=
    (continuous_prefixProd_eval hρ N j.succ).comp continuous_snd
  have hpred : Continuous (fun p : (Fin (N + 1) → O) × (Fin N → G) ↦
      prefixProd ρ p.2 j.succ (h (p.1 0))) := by
    convert (ContinuousLinearMap.apply ℝ Z).continuous₂.comp (hinit.prodMk hop) using 1; rfl
  exact ((hobs.sub hpred).norm).pow 2

/-- The multi-step reconstruction loss is jointly continuous in `(o, g)` when `ρ`, `h`, and `d`
are continuous. -/
theorem continuous_reconLoss {O G Z : Type*} [NormedAddCommGroup O] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {ρ : G → Z →L[ℝ] Z} (hρ : Continuous ρ) {h : O → Z} (hh : Continuous h)
    {d : Z → O} (hd : Continuous d) (N : ℕ) :
    Continuous (fun p : (Fin (N + 1) → O) × (Fin N → G) ↦ reconLoss ρ h d p.1 p.2) := by
  refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
  have hobs : Continuous (fun p : (Fin (N + 1) → O) × (Fin N → G) ↦ p.1 j) :=
    (continuous_apply j).comp continuous_fst
  have hinit : Continuous (fun p : (Fin (N + 1) → O) × (Fin N → G) ↦ h (p.1 0)) :=
    hh.comp ((continuous_apply 0).comp continuous_fst)
  have hop : Continuous (fun p : (Fin (N + 1) → O) × (Fin N → G) ↦ prefixProd ρ p.2 j) :=
    (continuous_prefixProd_eval hρ N j).comp continuous_snd
  have hpred : Continuous (fun p : (Fin (N + 1) → O) × (Fin N → G) ↦
      d (prefixProd ρ p.2 j (h (p.1 0)))) := by
    refine hd.comp ?_
    convert (ContinuousLinearMap.apply ℝ Z).continuous₂.comp (hinit.prodMk hop) using 1; rfl
  exact ((hobs.sub hpred).norm).pow 2

/-- The two-step HAE objective is jointly continuous in `(o, g)` when `ρ`, `h`, and `d` are
continuous. -/
theorem continuous_haeLoss {O G Z : Type*} [NormedAddCommGroup O] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (γ : ℝ) {ρ : G → Z →L[ℝ] Z} (hρ : Continuous ρ)
    {h : O → Z} (hh : Continuous h) {d : Z → O} (hd : Continuous d) :
    Continuous (fun p : (Fin 3 → O) × (Fin 2 → G) ↦ haeLoss γ ρ h d p.1 p.2) :=
  (continuous_reconLoss hρ hh hd 2).add (continuous_const.mul (continuous_latentPredLoss hρ hh 2))

/-- The multi-step latent prediction loss vanishes if and only if every latent rollout
prediction matches the encoded future observation. -/
theorem latentPredLoss_eq_zero_iff {O G Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {N : ℕ} (ρ : G → Z →L[ℝ] Z) (h : O → Z)
    (o : Fin (N + 1) → O) (g : Fin N → G) :
    latentPredLoss ρ h o g = 0 ↔
      ∀ j : Fin N, h (o j.succ) = prefixProd ρ g j.succ (h (o 0)) := by
  rw [latentPredLoss, Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- The multi-step reconstruction loss vanishes if and only if every decoded latent rollout
prediction matches the corresponding observation. -/
theorem reconLoss_eq_zero_iff {O G Z : Type*} [NormedAddCommGroup O]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {N : ℕ} (ρ : G → Z →L[ℝ] Z) (h : O → Z) (d : Z → O)
    (o : Fin (N + 1) → O) (g : Fin N → G) :
    reconLoss ρ h d o g = 0 ↔
      ∀ j : Fin (N + 1), o j = d (prefixProd ρ g j (h (o 0))) := by
  rw [reconLoss, Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- For `γ > 0`, the two-step HAE objective vanishes if and only if both the two-step
reconstruction loss and the two-step latent prediction loss vanish. -/
theorem haeLoss_eq_zero_iff {O G Z : Type*} [NormedAddCommGroup O]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {γ : ℝ} (hγ : 0 < γ) (ρ : G → Z →L[ℝ] Z) (h : O → Z) (d : Z → O)
    (o : Fin 3 → O) (g : Fin 2 → G) :
    haeLoss γ ρ h d o g = 0 ↔ reconLoss ρ h d o g = 0 ∧ latentPredLoss ρ h o g = 0 := by
  rw [haeLoss, add_eq_zero_iff_of_nonneg (reconLoss_nonneg ρ h d o g)
    (mul_nonneg hγ.le (latentPredLoss_nonneg ρ h o g))]
  simp [hγ.ne']

end SingleTrajectoryLosses

section SubsequenceLosses

/-- Slice of `N` consecutive actions `(g t, ..., g (t + N - 1))` starting at index `t` from a
trajectory of `n` actions. -/
def sliceAct {G : Type*} {n : ℕ} (N : ℕ) (g : Fin n → G) (t : Fin (n + 1 - N)) :
    Fin N → G :=
  fun i ↦ g ⟨t.val + i.val, by omega⟩

/-- Slice of `N + 1` consecutive observations `(o t, ..., o (t + N))` starting at index `t`
from a trajectory of `n + 1` observations. -/
def sliceObs {O : Type*} {n : ℕ} (N : ℕ) (o : Fin (n + 1) → O) (t : Fin (n + 1 - N)) :
    Fin (N + 1) → O :=
  fun j ↦ o ⟨t.val + j.val, by omega⟩

/-- Evaluation of `sliceObs N o t` at offset `j`. -/
@[simp, grind =]
theorem sliceObs_apply {O : Type*} {n : ℕ} (N : ℕ) (o : Fin (n + 1) → O) (t : Fin (n + 1 - N))
    (j : Fin (N + 1)) :
    sliceObs N o t j = o ⟨t.val + j.val, by omega⟩ :=
  rfl

/-- All-subsequence `N`-step latent prediction loss summed over every contiguous `N`-step
window in a trajectory `(o, g)` of `n` actions. -/
def subseqPredLoss {O G Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (N : ℕ) (ρ : G → Z →L[ℝ] Z) (h : O → Z)
    {n : ℕ} (o : Fin (n + 1) → O) (g : Fin n → G) : ℝ :=
  ∑ t : Fin (n + 1 - N), latentPredLoss ρ h (sliceObs N o t) (sliceAct N g t)

/-- All-subsequence `N`-step reconstruction loss summed over every contiguous `N`-step window
in a trajectory `(o, g)` of `n` actions. -/
def subseqReconLoss {O G Z : Type*} [NormedAddCommGroup O]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (N : ℕ) (ρ : G → Z →L[ℝ] Z) (h : O → Z) (d : Z → O)
    {n : ℕ} (o : Fin (n + 1) → O) (g : Fin n → G) : ℝ :=
  ∑ t : Fin (n + 1 - N), reconLoss ρ h d (sliceObs N o t) (sliceAct N g t)

/-- Definitional unfolding of `subseqReconLoss`. -/
theorem subseqReconLoss_def {O G Z : Type*} [NormedAddCommGroup O]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (N : ℕ) (ρ : G → Z →L[ℝ] Z) (h : O → Z) (d : Z → O)
    {n : ℕ} (o : Fin (n + 1) → O) (g : Fin n → G) :
    subseqReconLoss N ρ h d o g =
      ∑ t : Fin (n + 1 - N), reconLoss ρ h d (sliceObs N o t) (sliceAct N g t) :=
  rfl

/-- Composite theoretical objective combining the all-subsequence two-step latent prediction
loss and the `γ`-weighted all-subsequence `k`-step reconstruction loss. -/
def theoryLoss {O G Z : Type*} [NormedAddCommGroup O]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (k : ℕ) (γ : ℝ) (ρ : G → Z →L[ℝ] Z) (h : O → Z) (d : Z → O)
    {n : ℕ} (o : Fin (n + 1) → O) (g : Fin n → G) : ℝ :=
  subseqPredLoss 2 ρ h o g + γ * subseqReconLoss k ρ h d o g

/-- Definitional unfolding of `theoryLoss`. -/
theorem theoryLoss_def {O G Z : Type*} [NormedAddCommGroup O]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (k : ℕ) (γ : ℝ) (ρ : G → Z →L[ℝ] Z) (h : O → Z) (d : Z → O)
    {n : ℕ} (o : Fin (n + 1) → O) (g : Fin n → G) :
    theoryLoss k γ ρ h d o g = subseqPredLoss 2 ρ h o g + γ * subseqReconLoss k ρ h d o g :=
  rfl

/-- The all-subsequence latent prediction loss is non-negative. -/
theorem subseqPredLoss_nonneg {O G Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (N : ℕ) (ρ : G → Z →L[ℝ] Z) (h : O → Z)
    {n : ℕ} (o : Fin (n + 1) → O) (g : Fin n → G) :
    0 ≤ subseqPredLoss N ρ h o g :=
  Finset.sum_nonneg fun t _ ↦ latentPredLoss_nonneg ρ h (sliceObs N o t) (sliceAct N g t)

/-- The all-subsequence reconstruction loss is non-negative. -/
theorem subseqReconLoss_nonneg {O G Z : Type*} [NormedAddCommGroup O]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (N : ℕ) (ρ : G → Z →L[ℝ] Z) (h : O → Z) (d : Z → O)
    {n : ℕ} (o : Fin (n + 1) → O) (g : Fin n → G) :
    0 ≤ subseqReconLoss N ρ h d o g :=
  Finset.sum_nonneg fun t _ ↦ reconLoss_nonneg ρ h d (sliceObs N o t) (sliceAct N g t)

/-- The composite theoretical objective is non-negative when `γ ≥ 0`. -/
theorem theoryLoss_nonneg {O G Z : Type*} [NormedAddCommGroup O]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {γ : ℝ} (hγ : 0 ≤ γ) (k : ℕ) (ρ : G → Z →L[ℝ] Z) (h : O → Z) (d : Z → O)
    {n : ℕ} (o : Fin (n + 1) → O) (g : Fin n → G) :
    0 ≤ theoryLoss k γ ρ h d o g :=
  add_nonneg (subseqPredLoss_nonneg 2 ρ h o g)
    (mul_nonneg hγ (subseqReconLoss_nonneg k ρ h d o g))

/-- The all-subsequence latent prediction loss is jointly continuous in `(o, g)` when `ρ` and
`h` are continuous. -/
theorem continuous_subseqPredLoss {O G Z : Type*} [TopologicalSpace O] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {ρ : G → Z →L[ℝ] Z} (hρ : Continuous ρ) {h : O → Z} (hh : Continuous h) (n N : ℕ) :
    Continuous (fun p : (Fin (n + 1) → O) × (Fin n → G) ↦ subseqPredLoss N ρ h p.1 p.2) := by
  refine continuous_finsetSum Finset.univ fun t _ ↦ ?_
  have hobs : Continuous (fun p : (Fin (n + 1) → O) × (Fin n → G) ↦ sliceObs N p.1 t) :=
    continuous_pi fun j ↦
      (continuous_apply (⟨t.val + j.val, by omega⟩ : Fin (n + 1))).comp continuous_fst
  have hact : Continuous (fun p : (Fin (n + 1) → O) × (Fin n → G) ↦ sliceAct N p.2 t) :=
    continuous_pi fun i ↦
      (continuous_apply (⟨t.val + i.val, by omega⟩ : Fin n)).comp continuous_snd
  exact (continuous_latentPredLoss hρ hh N).comp (hobs.prodMk hact)

/-- The all-subsequence reconstruction loss is jointly continuous in `(o, g)` when `ρ`, `h`,
and `d` are continuous. -/
theorem continuous_subseqReconLoss {O G Z : Type*} [NormedAddCommGroup O] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {ρ : G → Z →L[ℝ] Z} (hρ : Continuous ρ) {h : O → Z} (hh : Continuous h)
    {d : Z → O} (hd : Continuous d) (n N : ℕ) :
    Continuous (fun p : (Fin (n + 1) → O) × (Fin n → G) ↦ subseqReconLoss N ρ h d p.1 p.2) := by
  refine continuous_finsetSum Finset.univ fun t _ ↦ ?_
  have hobs : Continuous (fun p : (Fin (n + 1) → O) × (Fin n → G) ↦ sliceObs N p.1 t) :=
    continuous_pi fun j ↦
      (continuous_apply (⟨t.val + j.val, by omega⟩ : Fin (n + 1))).comp continuous_fst
  have hact : Continuous (fun p : (Fin (n + 1) → O) × (Fin n → G) ↦ sliceAct N p.2 t) :=
    continuous_pi fun i ↦
      (continuous_apply (⟨t.val + i.val, by omega⟩ : Fin n)).comp continuous_snd
  exact (continuous_reconLoss hρ hh hd N).comp (hobs.prodMk hact)

/-- The composite theoretical objective is jointly continuous in `(o, g)` when `ρ`, `h`, and
`d` are continuous. -/
theorem continuous_theoryLoss {O G Z : Type*} [NormedAddCommGroup O] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (k : ℕ) (γ : ℝ) {ρ : G → Z →L[ℝ] Z} (hρ : Continuous ρ)
    {h : O → Z} (hh : Continuous h) {d : Z → O} (hd : Continuous d) (n : ℕ) :
    Continuous (fun p : (Fin (n + 1) → O) × (Fin n → G) ↦ theoryLoss k γ ρ h d p.1 p.2) :=
  (continuous_subseqPredLoss hρ hh n 2).add
    (continuous_const.mul (continuous_subseqReconLoss hρ hh hd n k))

/-- For `γ > 0`, the composite theoretical objective vanishes if and only if both the
all-subsequence two-step prediction loss and `k`-step reconstruction loss vanish. -/
theorem theoryLoss_eq_zero_iff {O G Z : Type*} [NormedAddCommGroup O]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {γ : ℝ} (hγ : 0 < γ) (k : ℕ) (ρ : G → Z →L[ℝ] Z) (h : O → Z) (d : Z → O)
    {n : ℕ} (o : Fin (n + 1) → O) (g : Fin n → G) :
    theoryLoss k γ ρ h d o g = 0 ↔
      subseqPredLoss 2 ρ h o g = 0 ∧ subseqReconLoss k ρ h d o g = 0 := by
  rw [theoryLoss, add_eq_zero_iff_of_nonneg (subseqPredLoss_nonneg 2 ρ h o g)
    (mul_nonneg hγ.le (subseqReconLoss_nonneg k ρ h d o g))]
  simp [hγ.ne']

/-- Vanishing of the all-subsequence two-step latent prediction loss implies the one-step
latent prediction identity `ρ (g t) (h (o t)) = h (o (t + 1))` at every valid two-step
starting index `t`. -/
theorem subseqPredLoss_two_step_one_eq_zero
    {O G Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {n : ℕ} {ρ : G → Z →L[ℝ] Z} {h : O → Z}
    {o : Fin (n + 1) → O} {g : Fin n → G}
    (hloss : subseqPredLoss 2 ρ h o g = 0)
    {t : ℕ} (ht : t + 2 ≤ n) :
    ρ (g ⟨t, by omega⟩) (h (o ⟨t, by omega⟩)) = h (o ⟨t + 1, by omega⟩) := by
  rw [subseqPredLoss, Finset.sum_eq_zero_iff_of_nonneg
    fun s _ ↦ latentPredLoss_nonneg ρ h (sliceObs 2 o s) (sliceAct 2 g s)] at hloss
  have hs := (latentPredLoss_eq_zero_iff ρ h
    (sliceObs 2 o ⟨t, by omega⟩) (sliceAct 2 g ⟨t, by omega⟩)).mp
    (hloss ⟨t, by omega⟩ (Finset.mem_univ _)) 0
  have h1 : prefixProd ρ (sliceAct 2 g ⟨t, by omega⟩) (0 : Fin 2).succ =
      ρ (g ⟨t, by omega⟩) :=
    prefixProd_one ρ (sliceAct 2 g ⟨t, by omega⟩)
  rw [h1] at hs
  exact hs.symm

/-- Vanishing of the all-subsequence two-step latent prediction loss implies the two-step
latent prediction identity `ρ (g (t + 1)) (ρ (g t) (h (o t))) = h (o (t + 2))` at every valid
two-step starting index `t`. -/
theorem subseqPredLoss_two_step_two_eq_zero
    {O G Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {n : ℕ} {ρ : G → Z →L[ℝ] Z} {h : O → Z}
    {o : Fin (n + 1) → O} {g : Fin n → G}
    (hloss : subseqPredLoss 2 ρ h o g = 0)
    {t : ℕ} (ht : t + 2 ≤ n) :
    ρ (g ⟨t + 1, by omega⟩) (ρ (g ⟨t, by omega⟩) (h (o ⟨t, by omega⟩))) =
      h (o ⟨t + 2, by omega⟩) := by
  rw [subseqPredLoss, Finset.sum_eq_zero_iff_of_nonneg
    fun s _ ↦ latentPredLoss_nonneg ρ h (sliceObs 2 o s) (sliceAct 2 g s)] at hloss
  have hs := (latentPredLoss_eq_zero_iff ρ h
    (sliceObs 2 o ⟨t, by omega⟩) (sliceAct 2 g ⟨t, by omega⟩)).mp
    (hloss ⟨t, by omega⟩ (Finset.mem_univ _)) 1
  have h2 : prefixProd ρ (sliceAct 2 g ⟨t, by omega⟩) (1 : Fin 2).succ =
      ρ (g ⟨t + 1, by omega⟩) ∘L ρ (g ⟨t, by omega⟩) :=
    prefixProd_two ρ (sliceAct 2 g ⟨t, by omega⟩)
  rw [h2] at hs
  exact hs.symm

/-- Vanishing of the all-subsequence one-step latent prediction loss implies the one-step
latent prediction identity `ρ (g t) (h (o t)) = h (o (t + 1))` at every valid one-step
starting index `t`. -/
theorem subseqPredLoss_one_step_eq_zero
    {O G Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {n : ℕ} {ρ : G → Z →L[ℝ] Z} {h : O → Z}
    {o : Fin (n + 1) → O} {g : Fin n → G}
    (hloss : subseqPredLoss 1 ρ h o g = 0)
    {t : ℕ} (ht : t + 1 ≤ n) :
    ρ (g ⟨t, by omega⟩) (h (o ⟨t, by omega⟩)) = h (o ⟨t + 1, by omega⟩) := by
  rw [subseqPredLoss, Finset.sum_eq_zero_iff_of_nonneg
    fun s _ ↦ latentPredLoss_nonneg ρ h (sliceObs 1 o s) (sliceAct 1 g s)] at hloss
  have hs := (latentPredLoss_eq_zero_iff ρ h
    (sliceObs 1 o ⟨t, by omega⟩) (sliceAct 1 g ⟨t, by omega⟩)).mp
    (hloss ⟨t, by omega⟩ (Finset.mem_univ _)) 0
  have h1 : prefixProd ρ (sliceAct 1 g ⟨t, by omega⟩) (0 : Fin 1).succ =
      ρ (g ⟨t, by omega⟩) :=
    prefixProd_one ρ (sliceAct 1 g ⟨t, by omega⟩)
  rw [h1] at hs
  exact hs.symm

/-- Vanishing of the all-subsequence `k`-step reconstruction loss implies the zero-step
autoencoder identity `d (h (o t)) = o t` at every valid starting index `t`. -/
theorem subseqReconLoss_step_zero_eq_zero
    {O G Z : Type*} [NormedAddCommGroup O]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {n k : ℕ} {ρ : G → Z →L[ℝ] Z} {h : O → Z} {d : Z → O}
    {o : Fin (n + 1) → O} {g : Fin n → G}
    (hloss : subseqReconLoss k ρ h d o g = 0)
    {t : ℕ} (ht : t + k ≤ n) :
    d (h (o ⟨t, by omega⟩)) = o ⟨t, by omega⟩ := by
  rw [subseqReconLoss, Finset.sum_eq_zero_iff_of_nonneg
    fun s _ ↦ reconLoss_nonneg ρ h d (sliceObs k o s) (sliceAct k g s)] at hloss
  have hs := (reconLoss_eq_zero_iff ρ h d
    (sliceObs k o ⟨t, by omega⟩) (sliceAct k g ⟨t, by omega⟩)).mp
    (hloss ⟨t, by omega⟩ (Finset.mem_univ _)) 0
  rw [prefixProd_zero, ContinuousLinearMap.id_apply] at hs
  exact hs.symm

private theorem prefixProd_sliceAct_eq_of_step
    {O G Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {n : ℕ} (N : ℕ) {ρ : G → Z →L[ℝ] Z} {h : O → Z}
    {o : Fin (n + 1) → O} {g : Fin n → G}
    (hstep : ∀ i : Fin n, h (o i.succ) = ρ (g i) (h (o i.castSucc)))
    (t : Fin (n + 1 - N)) (j : Fin (N + 1)) :
    prefixProd ρ (sliceAct N g t) j (h (sliceObs N o t 0)) = h (sliceObs N o t j) := by
  induction j using Fin.induction with
  | zero =>
    simp [sliceObs]
  | succ i ih =>
    rw [prefixProd_succ, ContinuousLinearMap.comp_apply, ih]
    let k : Fin n := ⟨t.val + i.val, by omega⟩
    have hact : sliceAct N g t i = g k := rfl
    have hobs0 : sliceObs N o t i.castSucc = o k.castSucc :=
      congrArg o (Fin.ext rfl)
    have hobs1 : sliceObs N o t i.succ = o k.succ :=
      congrArg o (Fin.ext (by simp [k]; omega))
    rw [hact, hobs0, hobs1, ← hstep k]

/-- If every transition along `(o, g)` satisfies the one-step equivariance relation
`h (o (i + 1)) = ρ (g i) (h (o i))`, then the all-subsequence `N`-step latent prediction
loss vanishes. -/
theorem subseqPredLoss_eq_zero_of_step
    {O G Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {n : ℕ} (N : ℕ) {ρ : G → Z →L[ℝ] Z} {h : O → Z}
    {o : Fin (n + 1) → O} {g : Fin n → G}
    (hstep : ∀ i : Fin n, h (o i.succ) = ρ (g i) (h (o i.castSucc))) :
    subseqPredLoss N ρ h o g = 0 := by
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [latentPredLoss_eq_zero_iff]
  intro j
  exact (prefixProd_sliceAct_eq_of_step N hstep t j.succ).symm

/-- If `h ∘ b` is `ρ`-equivariant with respect to a `G`-action on `W`, then for any action
sequence `g` and induced world-state trajectory `w`, the all-subsequence `N`-step latent
prediction loss on `b ∘ w` vanishes. -/
theorem subseqPredLoss_eq_zero_of_equivariant
    {W O G Z : Type*} [SMul G W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {n : ℕ} (N : ℕ) {ρ : G → Z →L[ℝ] Z} {h : O → Z} {b : W → O}
    {w : Fin (n + 1) → W} {g : Fin n → G}
    (hw : ∀ i : Fin n, w i.succ = g i • w i.castSucc)
    (heq : ∀ (g' : G) (w' : W), h (b (g' • w')) = ρ g' (h (b w'))) :
    subseqPredLoss N ρ h (b ∘ w) g = 0 := by
  refine subseqPredLoss_eq_zero_of_step N fun i ↦ ?_
  simp only [Function.comp_apply, hw i, heq]

/-- If `(o, g)` satisfies the one-step equivariance relation and `d` inverts `h` at every
observation along `o`, then the all-subsequence `N`-step reconstruction loss vanishes. -/
theorem subseqReconLoss_eq_zero_of_step
    {O G Z : Type*} [NormedAddCommGroup O]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {n : ℕ} (N : ℕ) {ρ : G → Z →L[ℝ] Z} {h : O → Z} {d : Z → O}
    {o : Fin (n + 1) → O} {g : Fin n → G}
    (hstep : ∀ i : Fin n, h (o i.succ) = ρ (g i) (h (o i.castSucc)))
    (hinv : ∀ j : Fin (n + 1), d (h (o j)) = o j) :
    subseqReconLoss N ρ h d o g = 0 := by
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [reconLoss_eq_zero_iff]
  intro j
  rw [prefixProd_sliceAct_eq_of_step N hstep t j]
  exact (hinv ⟨t.val + j.val, by omega⟩).symm

/-- If `h ∘ b` is `ρ`-equivariant with respect to a `G`-action on `W` and `d` is a left inverse
of `h` on the image of `b`, then for any action sequence `g` and induced world-state trajectory
`w`, the all-subsequence `N`-step reconstruction loss on `b ∘ w` vanishes. -/
theorem subseqReconLoss_eq_zero_of_equivariant
    {W O G Z : Type*} [SMul G W] [NormedAddCommGroup O]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {n : ℕ} (N : ℕ) {ρ : G → Z →L[ℝ] Z} {h : O → Z} {d : Z → O} {b : W → O}
    {w : Fin (n + 1) → W} {g : Fin n → G}
    (hw : ∀ i : Fin n, w i.succ = g i • w i.castSucc)
    (heq : ∀ (g' : G) (w' : W), h (b (g' • w')) = ρ g' (h (b w')))
    (hinv : ∀ w' : W, d (h (b w')) = b w') :
    subseqReconLoss N ρ h d (b ∘ w) g = 0 := by
  refine subseqReconLoss_eq_zero_of_step N (fun i ↦ ?_) (fun j ↦ ?_)
  · simp only [Function.comp_apply, hw i, heq]
  · exact hinv (w j)

end SubsequenceLosses

section TrivialRepresentation

/-- Any prefix product of the trivial representation `fun _ ↦ ContinuousLinearMap.id ℝ Z`
equals the identity operator. -/
@[simp]
theorem prefixProd_trivial {G Z : Type*} [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z]
    {N : ℕ} (g : Fin N → G) (j : Fin (N + 1)) :
    prefixProd (fun _ : G ↦ ContinuousLinearMap.id ℝ Z) g j = ContinuousLinearMap.id ℝ Z := by
  induction j using Fin.induction with
  | zero =>
    exact prefixProd_zero _ g
  | succ i ih =>
    rw [prefixProd_succ, ih, ContinuousLinearMap.id_comp]

/-- The single-trajectory `N`-step latent prediction loss vanishes identically for the trivial
identity representation combined with any constant encoder `fun _ ↦ z₀`. -/
theorem latentPredLoss_trivial {O G Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {N : ℕ} (z₀ : Z) (o : Fin (N + 1) → O) (g : Fin N → G) :
    latentPredLoss (fun _ : G ↦ ContinuousLinearMap.id ℝ Z) (fun _ : O ↦ z₀) o g = 0 := by
  simp [latentPredLoss]

/-- The all-subsequence `N`-step latent prediction loss vanishes identically for the trivial
identity representation combined with any constant encoder `fun _ ↦ z₀`. -/
theorem subseqPredLoss_trivial {O G Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (N : ℕ) (z₀ : Z) {n : ℕ} (o : Fin (n + 1) → O) (g : Fin n → G) :
    subseqPredLoss N (fun _ : G ↦ ContinuousLinearMap.id ℝ Z) (fun _ : O ↦ z₀) o g = 0 := by
  simp [subseqPredLoss, latentPredLoss_trivial]

/-- Pointwise vanishing of the one-step latent prediction loss for the trivial identity
representation combined with any constant encoder `fun _ ↦ z₀`. -/
theorem prop_trivial_pointwise {O G Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (z₀ : Z) {n : ℕ} (o : Fin (n + 1) → O) (g : Fin n → G) :
    subseqPredLoss 1 (fun _ : G ↦ ContinuousLinearMap.id ℝ Z) (fun _ : O ↦ z₀) o g = 0 :=
  subseqPredLoss_trivial 1 z₀ o g

/-- Expected vanishing of the one-step latent prediction loss for the trivial identity
representation combined with any constant encoder `fun _ ↦ z₀` under any trajectory measure. -/
theorem prop_trivial_expectation {O G Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [MeasurableSpace O] [MeasurableSpace G]
    {n : ℕ} (μ : MeasureTheory.Measure ((Fin (n + 1) → O) × (Fin n → G)))
    (z₀ : Z) :
    ∫ p, subseqPredLoss 1 (fun _ : G ↦ ContinuousLinearMap.id ℝ Z)
      (fun _ : O ↦ z₀) p.1 p.2 ∂μ = 0 := by
  simp [prop_trivial_pointwise]

end TrivialRepresentation

end Papers.arxiv_2207_12067
