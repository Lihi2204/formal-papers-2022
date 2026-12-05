module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenbin Li, Kangzhi Wang, Tingting Fan, "A
   stochastic gradient descent approach with partitioned-truncated singular value decomposition
   for large-scale inverse problems of magnetic modulus data", arXiv:2201.03964,
   https://arxiv.org/abs/2201.03964, DOI: https://doi.org/10.1088/1361-6420/ac6a03. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Papers.arxiv_2201_03964.PartitionedSVD

/-!
# Deep Operator Composition, ANN Bridge, and TSVD Inverse-Problem Generalization

This module formalizes Section 6 (*Conclusion and discussion*) of
`paper.tex`:

1. **Generalization from magnetic modulus inversion to deep operator chains (`\label{general1}`,
   `\label{general2}`)**:
   - Continuous and discrete magnetic modulus inverse-problem forward factorization
     `d = σ₂ ∘ L ∘ σ₁(φ)`, formalized continuously (`magneticForwardOperator`) and discretely
     (`discreteMagneticForwardOp`), matching `magneticModulus ∘ magneticField` on `ℝ³` and its
     three-component discrete grid realization `Fin N → Fin 3 → ℝ`.
   - Outer-activated bridge (`annRealizeWithOuter`) to `PaperLib`'s canonical feedforward
     network type `NeuralNetwork.ANN`, together with composition, single-layer affine evaluation,
     and continuity theorems (`annRealizeWithOuter_single`, `annRealizeWithOuter_affineANN`,
     `annRealizeWithOuter_comp`, `continuous_annRealizeWithOuter`).
   - Heterogeneous multi-layer operator architecture `DeepOperatorNet m n` with per-layer affine
     operator `x ↦ W *ᵥ x + B` followed by vector nonlinear activation `σ_i : EuclideanSpace ℝ
     (Fin outDim) → EuclideanSpace ℝ (Fin outDim)`, realizing `σ_N ∘ L_N ∘ ⋯ ∘ σ_1 ∘ L_1`,
     alongside depth (`length`), composition (`DeepOperatorNet.comp`), evaluation (`realize`), and
     continuity (`continuous_realize`).
2. **Low-rank TSVD approximation and inductive Lipschitz stability for deep inverse problems**:
   - Replacing every linear operator matrix `W_i` by its tolerance-truncated SVD factor product
     `truncLeftFactors W_i εSvd * truncQMatrix W_i εSvd = W_i.truncSvdTol εSvd`
     (`DeepOperatorNet.truncSvd`), proved exact for zero threshold on zero matrices and agreeing
     layerwise with `Matrix.truncSvdTol`.
   - Quantitative inductive output stability bound (`norm_realize_sub_truncSvd_le`): if each
     layer activation `σ_i` is `K_i`-Lipschitz, and the remaining tail network has uniform input
     Lipschitz constant and bounded layer norms, then the TSVD approximation error of the full
     `N`-layer network obeys an explicit cumulative `max εSvd 0` perturbation recurrence.
   - Direct two-layer specialization to the discrete magnetic modulus network `σ₂ ∘ L ∘ σ₁`
     and a concrete nontrivial two-layer shallow-survey witness verifying low-rank truncation error,
     exact non-zero sensitivity response, and continuity simultaneously.

## Main declarations

* `magneticForwardOperator`, `discreteMagneticForwardOp`, `discreteMagneticForwardOp_eq`.
* `annRealizeWithOuter`, `annRealizeWithOuter_single`, `annRealizeWithOuter_affineANN`,
  `annRealizeWithOuter_comp`, `continuous_annRealizeWithOuter`.
* `DeepOperatorNet`, `DeepOperatorNet.length`, `DeepOperatorNet.realize`,
  `DeepOperatorNet.realize_single`, `DeepOperatorNet.realize_cons`, `DeepOperatorNet.comp`,
  `DeepOperatorNet.realize_comp`, `DeepOperatorNet.continuous_realize`.
* `DeepOperatorNet.truncSvd`, `DeepOperatorNet.realize_truncSvd_single`,
  `DeepOperatorNet.norm_realize_sub_truncSvd_le`, `shallowTwoLayer_deepOperator_witness`.

## Source correspondence

* Magnetic forward operator factorization `\label{general1}` (`paper.tex`, lines 543–547):
  `magneticForwardOperator`, `magneticForwardOperator_eq`,
  `discreteMagneticForwardOp`, `discreteMagneticForwardOp_eq`.
* Deep neural network generalization `\label{general2}` (`paper.tex`, lines 548–551):
  `annRealizeWithOuter`, `annRealizeWithOuter_single`, `annRealizeWithOuter_affineANN`,
  `annRealizeWithOuter_comp`, `continuous_annRealizeWithOuter`, `DeepOperatorNet`,
  `DeepOperatorNet.length`, `DeepOperatorNet.realize`, `DeepOperatorNet.comp`,
  `DeepOperatorNet.realize_comp`, `DeepOperatorNet.continuous_realize`,
  `DeepOperatorNet.truncSvd`, `DeepOperatorNet.norm_realize_sub_truncSvd_le`,
  `shallowTwoLayer_deepOperator_witness`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2201_03964

/-! ### 1. Operator-composition factorization of magnetic modulus inversion -/

section MagneticOperatorFormulation

/-- Continuous operator composition `(σ₂ ∘ L ∘ σ₁)(φ) := fun r ↦ σ₂ (L (σ₁ φ) r)`. -/
noncomputable def magneticForwardOperator
    (σ₁ : (EuclideanSpace ℝ (Fin 3) → ℝ) → (EuclideanSpace ℝ (Fin 3) → ℝ))
    (L : (EuclideanSpace ℝ (Fin 3) → ℝ) →
      (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)))
    (σ₂ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  σ₂ (L (σ₁ φ) r)

lemma magneticForwardOperator_def
    (σ₁ : (EuclideanSpace ℝ (Fin 3) → ℝ) → (EuclideanSpace ℝ (Fin 3) → ℝ))
    (L : (EuclideanSpace ℝ (Fin 3) → ℝ) →
      (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)))
    (σ₂ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    magneticForwardOperator σ₁ L σ₂ φ r = σ₂ (L (σ₁ φ) r) := rfl

/-- Specializing `magneticForwardOperator` to level-set susceptibility `fun f r' ↦ κ₀ * H (f r')`,
continuous dipolar field `magneticField B0 b0Hat Ω`, and `magneticModulus` yields
`magneticModulus (magneticField B0 b0Hat Ω (fun r' ↦ κ₀ * H (φ r')) r)`. -/
theorem magneticForwardOperator_eq (B0 : ℝ) (b0Hat : EuclideanSpace ℝ (Fin 3))
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (κ₀ : ℝ) (H : ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    magneticForwardOperator (fun f r' ↦ κ₀ * H (f r')) (magneticField B0 b0Hat Ω)
        magneticModulus φ r =
      magneticModulus (magneticField B0 b0Hat Ω (fun r' ↦ κ₀ * H (φ r')) r) := rfl

/-- Discrete `3`-component magnetic modulus forward evaluation `(σ₂ ∘ L ∘ σ₁)(φVec)` stacking the
three kernel matrices `K 0, K 1, K 2 : Matrix (Fin M) (Fin N) ℝ` at sensor index `i : Fin M`. -/
noncomputable def discreteMagneticForwardOp {M N : ℕ}
    (σ₁ : (Fin N → ℝ) → (Fin N → ℝ))
    (K : Fin 3 → Matrix (Fin M) (Fin N) ℝ)
    (σ₂ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (φVec : Fin N → ℝ) (i : Fin M) : ℝ :=
  σ₂ (WithLp.toLp 2 fun s ↦ discreteForward (K s) (σ₁ φVec) i)

lemma discreteMagneticForwardOp_def {M N : ℕ}
    (σ₁ : (Fin N → ℝ) → (Fin N → ℝ)) (K : Fin 3 → Matrix (Fin M) (Fin N) ℝ)
    (σ₂ : EuclideanSpace ℝ (Fin 3) → ℝ) (φVec : Fin N → ℝ) (i : Fin M) :
    discreteMagneticForwardOp σ₁ K σ₂ φVec i =
      σ₂ (WithLp.toLp 2 fun s ↦ discreteForward (K s) (σ₁ φVec) i) := rfl

/-- Evaluating `discreteMagneticForwardOp` with `σ₁ = fun v j ↦ κ₀ * H (v j)` and
`σ₂ = magneticModulus` computes `√(∑ s, (∑ j, K s i j * (κ₀ * H (φVec j))) ^ 2)`. -/
theorem discreteMagneticForwardOp_eq {M N : ℕ} (κ₀ : ℝ) (H : ℝ → ℝ)
    (K : Fin 3 → Matrix (Fin M) (Fin N) ℝ) (φVec : Fin N → ℝ) (i : Fin M) :
    discreteMagneticForwardOp (fun v j ↦ κ₀ * H (v j)) K magneticModulus φVec i =
      √(∑ s : Fin 3, (discreteForward (K s) (fun j ↦ κ₀ * H (φVec j)) i) ^ 2) := by
  rw [discreteMagneticForwardOp_def, magneticModulus_eq_sqrt_sum]

end MagneticOperatorFormulation

/-! ### 2. Layer-3 `NeuralNetwork.ANN` outer-activation bridge -/

section ANNOuterBridge

/-- Euclidean realization of a feedforward `NeuralNetwork.ANN` with inner coordinate activation `a`
and outer vector activation `σOut : (Fin n → ℝ) → (Fin n → ℝ)`. -/
def annRealizeWithOuter (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) {m n : ℕ}
    (σOut : (Fin n → ℝ) → (Fin n → ℝ)) (hin : Φ.inDim = m) (hout : Φ.outDim = n)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (σOut (Φ.realizeAt a hin hout x.ofLp))

lemma annRealizeWithOuter_def (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) {m n : ℕ}
    (σOut : (Fin n → ℝ) → (Fin n → ℝ)) (hin : Φ.inDim = m) (hout : Φ.outDim = n)
    (x : EuclideanSpace ℝ (Fin m)) :
    annRealizeWithOuter Φ a σOut hin hout x =
      WithLp.toLp 2 (σOut (Φ.realizeAt a hin hout x.ofLp)) := rfl

/-- Evaluation of `annRealizeWithOuter` on a single affine layer `NeuralNetwork.ANN.single L`. -/
@[simp, grind =] lemma annRealizeWithOuter_single {m n : ℕ}
    (L : NeuralNetwork.AffineLayer m n) (a : ℝ → ℝ) (σOut : (Fin n → ℝ) → (Fin n → ℝ))
    (x : EuclideanSpace ℝ (Fin m)) :
    annRealizeWithOuter (NeuralNetwork.ANN.single L) a σOut rfl rfl x =
      WithLp.toLp 2 (σOut (L.eval x.ofLp)) := rfl

/-- Evaluation of `annRealizeWithOuter` on `NeuralNetwork.ANN.affineANN W B` computes
`σOut (W *ᵥ x.ofLp + B)` in `EuclideanSpace ℝ (Fin n)`. -/
@[simp, grind =] lemma annRealizeWithOuter_affineANN {m n : ℕ}
    (W : Matrix (Fin n) (Fin m) ℝ) (B : Fin n → ℝ) (a : ℝ → ℝ)
    (σOut : (Fin n → ℝ) → (Fin n → ℝ)) (x : EuclideanSpace ℝ (Fin m)) :
    annRealizeWithOuter (NeuralNetwork.ANN.affineANN W B) a σOut rfl rfl x =
      WithLp.toLp 2 (σOut (W *ᵥ x.ofLp + B)) := by
  simp [annRealizeWithOuter_def, NeuralNetwork.ANN.affineANN_def]
  rfl

/-- Composition compatibility with `NeuralNetwork.ANN.comp` (`(Φ₁ • Φ₂)`). -/
theorem annRealizeWithOuter_comp (Φ₁ Φ₂ : NeuralNetwork.ANN) (h : Φ₁.inDim = Φ₂.outDim)
    (a : ℝ → ℝ) (σOut : (Fin Φ₁.outDim → ℝ) → (Fin Φ₁.outDim → ℝ))
    (x : EuclideanSpace ℝ (Fin Φ₂.inDim)) :
    annRealizeWithOuter (Φ₁.comp Φ₂ h) a σOut
        (NeuralNetwork.ANN.inDim_comp Φ₁ Φ₂ h) (NeuralNetwork.ANN.outDim_comp Φ₁ Φ₂ h) x =
      WithLp.toLp 2 (σOut (Φ₁.realize a (NeuralNetwork.castVec h (Φ₂.realize a x.ofLp)))) := by
  rw [annRealizeWithOuter_def, NeuralNetwork.ANN.realizeAt_def]
  simp [NeuralNetwork.ANN.realize_comp]

/-- Continuity of `annRealizeWithOuter` for continuous inner activation `a` and outer activation
`σOut`. -/
theorem continuous_annRealizeWithOuter (Φ : NeuralNetwork.ANN) {a : ℝ → ℝ} (ha : Continuous a)
    {m n : ℕ} {σOut : (Fin n → ℝ) → (Fin n → ℝ)} (hσ : Continuous σOut)
    (hin : Φ.inDim = m) (hout : Φ.outDim = n) :
    Continuous (annRealizeWithOuter Φ a σOut hin hout) :=
  (PiLp.continuous_toLp 2 _).comp
    (hσ.comp ((Φ.continuous_realizeAt ha hin hout).comp (PiLp.continuous_ofLp 2 _)))

end ANNOuterBridge

/-! ### 3. Heterogeneous deep operator networks and TSVD stability bounds -/

section DeepOperatorNetwork

/-- Nonempty chain of heterogeneous affine-then-nonlinear operator layers on `EuclideanSpace ℝ`,
realizing `σ_N ∘ L_N ∘ ⋯ ∘ σ_1 ∘ L_1` with arbitrary per-layer vector nonlinearities `σ_i`. -/
inductive DeepOperatorNet : ℕ → ℕ → Type
  /-- Single operator block `x ↦ σ (WithLp.toLp 2 (W *ᵥ x.ofLp + B))`. -/
  | single {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (B : Fin n → ℝ)
      (σ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : DeepOperatorNet m n
  /-- Serial prepend of inner layer `(W, B, σ)` before outer tail network `tail`. -/
  | cons {m k n : ℕ} (W : Matrix (Fin k) (Fin m) ℝ) (B : Fin k → ℝ)
      (σ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
      (tail : DeepOperatorNet k n) : DeepOperatorNet m n

namespace DeepOperatorNet

/-- Number of affine-nonlinear blocks in a `DeepOperatorNet`. -/
def length : {m n : ℕ} → DeepOperatorNet m n → ℕ
  | _, _, single _ _ _ => 1
  | _, _, cons _ _ _ tail => tail.length + 1

@[simp, grind =] lemma length_single {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (B : Fin n → ℝ)
    (σ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    (single W B σ).length = 1 := rfl

@[simp, grind =] lemma length_cons {m k n : ℕ} (W : Matrix (Fin k) (Fin m) ℝ) (B : Fin k → ℝ)
    (σ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) (tail : DeepOperatorNet k n) :
    (cons W B σ tail).length = tail.length + 1 := rfl

/-- Every `DeepOperatorNet` has depth `1 ≤ net.length`. -/
lemma one_le_length : {m n : ℕ} → (net : DeepOperatorNet m n) → 1 ≤ net.length
  | _, _, single _ _ _ => le_rfl
  | _, _, cons _ _ _ tail => Nat.le_add_left 1 tail.length

/-- Nonzero depth instance `NeZero net.length` for any `DeepOperatorNet`. -/
instance instNeZeroLength {m n : ℕ} (net : DeepOperatorNet m n) : NeZero net.length :=
  ⟨Nat.pos_iff_ne_zero.mp net.one_le_length⟩

/-- Euclidean forward realization `Ψ(x) = (σ_N ∘ L_N ∘ ⋯ ∘ σ_1 ∘ L_1)(x)`. -/
noncomputable def realize :
    {m n : ℕ} → DeepOperatorNet m n → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
  | _, _, single W B σ, x => σ (WithLp.toLp 2 (W *ᵥ x.ofLp + B))
  | _, _, cons W B σ tail, x => tail.realize (σ (WithLp.toLp 2 (W *ᵥ x.ofLp + B)))

/-- Forward evaluation of a single-block operator network `single W B σ` at `x`. -/
@[simp, grind =] lemma realize_single {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (B : Fin n → ℝ)
    (σ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin m)) :
    (single W B σ).realize x = σ (WithLp.toLp 2 (W *ᵥ x.ofLp + B)) := rfl

/-- Forward evaluation of `cons W B σ tail` applies `tail.realize` to
`σ (WithLp.toLp 2 (W *ᵥ x.ofLp + B))`. -/
@[simp, grind =] lemma realize_cons {m k n : ℕ} (W : Matrix (Fin k) (Fin m) ℝ) (B : Fin k → ℝ)
    (σ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) (tail : DeepOperatorNet k n)
    (x : EuclideanSpace ℝ (Fin m)) :
    (cons W B σ tail).realize x = tail.realize (σ (WithLp.toLp 2 (W *ᵥ x.ofLp + B))) := rfl

/-- Serial composition `outer.comp inner` realizing `outer.realize ∘ inner.realize`. -/
def comp : {m k n : ℕ} → DeepOperatorNet k n → DeepOperatorNet m k → DeepOperatorNet m n
  | _, _, _, outer, single W B σ => cons W B σ outer
  | _, _, _, outer, cons W B σ tail => cons W B σ (outer.comp tail)

@[simp, grind =] lemma length_comp :
    {m k n : ℕ} → (outer : DeepOperatorNet k n) → (inner : DeepOperatorNet m k) →
      (outer.comp inner).length = outer.length + inner.length
  | _, _, _, _, single _ _ _ => rfl
  | _, _, _, outer, cons _ _ _ tail => by simp [comp, length_comp, add_assoc]

/-- Exact composition functoriality
`(outer.comp inner).realize x = outer.realize (inner.realize x)`. -/
@[simp, grind =] theorem realize_comp :
    {m k n : ℕ} → (outer : DeepOperatorNet k n) → (inner : DeepOperatorNet m k) →
      (x : EuclideanSpace ℝ (Fin m)) →
      (outer.comp inner).realize x = outer.realize (inner.realize x)
  | _, _, _, _, single _ _ _, _ => rfl
  | _, _, _, outer, cons W B σ tail, x => by
      simp [comp, realize_comp]

/-- Recursive predicate expressing continuity of all layer activations `σ_i`. -/
def AllActContinuous : {m n : ℕ} → DeepOperatorNet m n → Prop
  | _, _, single _ _ σ => Continuous σ
  | _, _, cons _ _ σ tail => Continuous σ ∧ tail.AllActContinuous

@[simp, grind =] lemma allActContinuous_single {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (B : Fin n → ℝ) (σ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    (single W B σ).AllActContinuous ↔ Continuous σ := Iff.rfl

@[simp, grind =] lemma allActContinuous_cons {m k n : ℕ} (W : Matrix (Fin k) (Fin m) ℝ)
    (B : Fin k → ℝ) (σ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (tail : DeepOperatorNet k n) :
    (cons W B σ tail).AllActContinuous ↔ Continuous σ ∧ tail.AllActContinuous := Iff.rfl

private lemma continuous_finset_sum' {ι X M : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_affineMap {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (B : Fin n → ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin m) ↦ WithLp.toLp 2 (W *ᵥ x.ofLp + B)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  have hlin : Continuous (fun x : EuclideanSpace ℝ (Fin m) ↦ ∑ j : Fin m, W i j * x j + B i) :=
    (continuous_finset_sum' Finset.univ fun j _ ↦
      continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j)).add continuous_const
  simpa [mulVec, dotProduct] using hlin

/-- If every layer activation is continuous (`net.AllActContinuous`), then `net.realize` is
continuous. -/
theorem continuous_realize :
    {m n : ℕ} → (net : DeepOperatorNet m n) → net.AllActContinuous → Continuous net.realize
  | _, _, single W B _, hσ => hσ.comp (continuous_affineMap W B)
  | _, _, cons W B _ tail, h =>
      (tail.continuous_realize h.2).comp (h.1.comp (continuous_affineMap W B))

/-- Low-rank TSVD replacement of every linear layer weight `W` by
`truncLeftFactors W εSvd * truncQMatrix W εSvd` (equal to `W.truncSvdTol εSvd`). -/
noncomputable def truncSvd (εSvd : ℝ) : {m n : ℕ} → DeepOperatorNet m n → DeepOperatorNet m n
  | _, _, single W B σ => single (truncLeftFactors W εSvd * truncQMatrix W εSvd) B σ
  | _, _, cons W B σ tail =>
      cons (truncLeftFactors W εSvd * truncQMatrix W εSvd) B σ (tail.truncSvd εSvd)

@[simp, grind =] lemma length_truncSvd (εSvd : ℝ) :
    {m n : ℕ} → (net : DeepOperatorNet m n) → (net.truncSvd εSvd).length = net.length
  | _, _, single _ _ _ => rfl
  | _, _, cons _ _ _ tail => by simp [truncSvd, length_truncSvd]

/-- Layerwise agreement between `truncLeftFactors W εSvd * truncQMatrix W εSvd` and PaperLib's
intrinsic `Matrix.truncSvdTol W εSvd`. -/
theorem realize_truncSvd_single {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (B : Fin n → ℝ)
    (σ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (εSvd : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    ((single W B σ).truncSvd εSvd).realize x =
      σ (WithLp.toLp 2 (W.truncSvdTol εSvd *ᵥ x.ofLp + B)) := by
  rw [truncSvd, realize_single, truncLeftFactors_mul_truncQMatrix_eq_truncSvdTol]

/-- Layerwise activation Lipschitz specification for `DeepOperatorNet`: assigns each block index
in `Fin net.length` an `NNReal` Lipschitz constant `L i` and asserts `LipschitzWith (L i) σ_i`. -/
def LayerLipschitzSpec :
    {m n : ℕ} → (net : DeepOperatorNet m n) → (Fin net.length → NNReal) → Prop
  | _, _, single _ _ σ, L => LipschitzWith (L 0) σ
  | _, _, cons _ _ σ tail, L =>
      LipschitzWith (L 0) σ ∧ tail.LayerLipschitzSpec (fun i ↦ L i.succ)

@[simp, grind =] lemma layerLipschitzSpec_single {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (B : Fin n → ℝ) (σ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (L : Fin (single W B σ).length → NNReal) :
    (single W B σ).LayerLipschitzSpec L ↔ LipschitzWith (L 0) σ := Iff.rfl

@[simp, grind =] lemma layerLipschitzSpec_cons {m k n : ℕ} (W : Matrix (Fin k) (Fin m) ℝ)
    (B : Fin k → ℝ) (σ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (tail : DeepOperatorNet k n) (L : Fin (cons W B σ tail).length → NNReal) :
    (cons W B σ tail).LayerLipschitzSpec L ↔
      LipschitzWith (L 0) σ ∧ tail.LayerLipschitzSpec (fun i ↦ L i.succ) := Iff.rfl

/-- Exact matrix-vector difference bound for `W` vs `truncLeftFactors W εSvd * truncQMatrix W εSvd`
on `EuclideanSpace ℝ (Fin m)`. -/
theorem norm_affine_sub_truncSvd_le {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (B : Fin n → ℝ)
    (εSvd : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    ‖WithLp.toLp 2 (W *ᵥ x.ofLp + B) -
        WithLp.toLp 2 ((truncLeftFactors W εSvd * truncQMatrix W εSvd) *ᵥ x.ofLp + B)‖ ≤
      max εSvd 0 * ‖x‖ := by
  have hdiff : WithLp.toLp 2 (W *ᵥ x.ofLp + B) -
        WithLp.toLp 2 ((truncLeftFactors W εSvd * truncQMatrix W εSvd) *ᵥ x.ofLp + B) =
      WithLp.toLp 2 ((W - truncLeftFactors W εSvd * truncQMatrix W εSvd) *ᵥ x.ofLp) := by
    ext i; simp [sub_mulVec]
  rw [hdiff]
  exact ((W - truncLeftFactors W εSvd * truncQMatrix W εSvd).l2_opNorm_mulVec x).trans
    (mul_le_mul_of_nonneg_right (l2_opNorm_sub_truncLeftFactors_mul_truncQMatrix_le W εSvd)
      (norm_nonneg x))

/-- Global Lipschitz constant product bound for `DeepOperatorNet.realize` under
`LayerLipschitzSpec`. -/
noncomputable def exactLipConst :
    {m n : ℕ} → (net : DeepOperatorNet m n) → (Fin net.length → NNReal) → ℝ
  | _, _, single W _ _, L => (L 0 : ℝ) * ‖W‖
  | _, _, cons W _ _ tail, L =>
      tail.exactLipConst (fun i ↦ L i.succ) * ((L 0 : ℝ) * ‖W‖)

@[simp, grind =] lemma exactLipConst_single {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (B : Fin n → ℝ) (σ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (L : Fin (single W B σ).length → NNReal) :
    (single W B σ).exactLipConst L = (L 0 : ℝ) * ‖W‖ := rfl

@[simp, grind =] lemma exactLipConst_cons {m k n : ℕ} (W : Matrix (Fin k) (Fin m) ℝ)
    (B : Fin k → ℝ) (σ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (tail : DeepOperatorNet k n) (L : Fin (cons W B σ tail).length → NNReal) :
    (cons W B σ tail).exactLipConst L =
      tail.exactLipConst (fun i ↦ L i.succ) * ((L 0 : ℝ) * ‖W‖) := rfl

/-- The layerwise Lipschitz constant product `net.exactLipConst L` is nonnegative. -/
lemma exactLipConst_nonneg :
    {m n : ℕ} → (net : DeepOperatorNet m n) → (L : Fin net.length → NNReal) →
      0 ≤ net.exactLipConst L
  | _, _, single _ _ _, _ => mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _)
  | _, _, cons _ _ _ tail, _ =>
      mul_nonneg (tail.exactLipConst_nonneg _) (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))

/-- Exact global Lipschitz inequality for `DeepOperatorNet.realize`: under `LayerLipschitzSpec`,
`‖net.realize x - net.realize y‖ ≤ net.exactLipConst L * ‖x - y‖`. -/
theorem norm_realize_sub_le :
    {m n : ℕ} → (net : DeepOperatorNet m n) → {L : Fin net.length → NNReal} →
      net.LayerLipschitzSpec L → ∀ x y : EuclideanSpace ℝ (Fin m),
      ‖net.realize x - net.realize y‖ ≤ net.exactLipConst L * ‖x - y‖
  | _, _, single W B σ, L, hL, x, y => by
      have haff : WithLp.toLp 2 (W *ᵥ x.ofLp + B) - WithLp.toLp 2 (W *ᵥ y.ofLp + B) =
          WithLp.toLp 2 (W *ᵥ (x - y).ofLp) := by
        ext i; simp [mulVec_sub]
      calc ‖σ (WithLp.toLp 2 (W *ᵥ x.ofLp + B)) - σ (WithLp.toLp 2 (W *ᵥ y.ofLp + B))‖
          = dist (σ (WithLp.toLp 2 (W *ᵥ x.ofLp + B)))
              (σ (WithLp.toLp 2 (W *ᵥ y.ofLp + B))) := (dist_eq_norm _ _).symm
        _ ≤ (L 0 : ℝ) * dist (WithLp.toLp 2 (W *ᵥ x.ofLp + B))
              (WithLp.toLp 2 (W *ᵥ y.ofLp + B)) := hL.dist_le_mul _ _
        _ = (L 0 : ℝ) * ‖WithLp.toLp 2 (W *ᵥ (x - y).ofLp)‖ := by rw [dist_eq_norm, haff]
        _ ≤ (L 0 : ℝ) * (‖W‖ * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left (W.l2_opNorm_mulVec (x - y)) (NNReal.coe_nonneg _)
        _ = exactLipConst (single W B σ) L * ‖x - y‖ := by
            rw [exactLipConst_single, mul_assoc]
  | _, _, cons W B σ tail, L, hL, x, y => by
      have hσ : LipschitzWith (L 0) σ := hL.1
      have htail : tail.LayerLipschitzSpec (fun i ↦ L i.succ) := hL.2
      let fx := σ (WithLp.toLp 2 (W *ᵥ x.ofLp + B))
      let fy := σ (WithLp.toLp 2 (W *ᵥ y.ofLp + B))
      have haff : WithLp.toLp 2 (W *ᵥ x.ofLp + B) - WithLp.toLp 2 (W *ᵥ y.ofLp + B) =
          WithLp.toLp 2 (W *ᵥ (x - y).ofLp) := by
        ext i; simp [mulVec_sub]
      have hstep : ‖fx - fy‖ ≤ (L 0 : ℝ) * ‖W‖ * ‖x - y‖ := by
        calc ‖fx - fy‖
            = dist fx fy := (dist_eq_norm _ _).symm
          _ ≤ (L 0 : ℝ) * dist (WithLp.toLp 2 (W *ᵥ x.ofLp + B))
                (WithLp.toLp 2 (W *ᵥ y.ofLp + B)) := hσ.dist_le_mul _ _
          _ = (L 0 : ℝ) * ‖WithLp.toLp 2 (W *ᵥ (x - y).ofLp)‖ := by rw [dist_eq_norm, haff]
          _ ≤ (L 0 : ℝ) * (‖W‖ * ‖x - y‖) :=
              mul_le_mul_of_nonneg_left (W.l2_opNorm_mulVec (x - y)) (NNReal.coe_nonneg _)
          _ = (L 0 : ℝ) * ‖W‖ * ‖x - y‖ := by ring
      calc ‖(cons W B σ tail).realize x - (cons W B σ tail).realize y‖
          = ‖tail.realize fx - tail.realize fy‖ := rfl
        _ ≤ tail.exactLipConst (fun i ↦ L i.succ) * ‖fx - fy‖ :=
            tail.norm_realize_sub_le htail fx fy
        _ ≤ tail.exactLipConst (fun i ↦ L i.succ) * ((L 0 : ℝ) * ‖W‖ * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left hstep (tail.exactLipConst_nonneg _)
        _ = (cons W B σ tail).exactLipConst L * ‖x - y‖ := by
            rw [exactLipConst_cons]; ring

/-- Cumulative `max εSvd 0` stability bound for `‖net.realize x - (net.truncSvd εSvd).realize x‖`
across all layers of a `DeepOperatorNet`. -/
noncomputable def truncSvdStabilityBound (εSvd : ℝ) :
    {m n : ℕ} → (net : DeepOperatorNet m n) → (Fin net.length → NNReal) →
      EuclideanSpace ℝ (Fin m) → ℝ
  | _, _, single _ _ _, L, x => (L 0 : ℝ) * (max εSvd 0 * ‖x‖)
  | _, _, cons W B σ tail, L, x =>
      let fxTilde :=
        σ (WithLp.toLp 2 ((truncLeftFactors W εSvd * truncQMatrix W εSvd) *ᵥ x.ofLp + B))
      tail.exactLipConst (fun i ↦ L i.succ) * ((L 0 : ℝ) * (max εSvd 0 * ‖x‖)) +
        tail.truncSvdStabilityBound εSvd (fun i ↦ L i.succ) fxTilde

@[simp, grind =] lemma truncSvdStabilityBound_single (εSvd : ℝ) {m n : ℕ}
    (W : Matrix (Fin n) (Fin m) ℝ) (B : Fin n → ℝ)
    (σ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (L : Fin (single W B σ).length → NNReal) (x : EuclideanSpace ℝ (Fin m)) :
    (single W B σ).truncSvdStabilityBound εSvd L x = (L 0 : ℝ) * (max εSvd 0 * ‖x‖) := rfl

@[simp, grind =] lemma truncSvdStabilityBound_cons (εSvd : ℝ) {m k n : ℕ}
    (W : Matrix (Fin k) (Fin m) ℝ) (B : Fin k → ℝ)
    (σ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k))
    (tail : DeepOperatorNet k n) (L : Fin (cons W B σ tail).length → NNReal)
    (x : EuclideanSpace ℝ (Fin m)) :
    (cons W B σ tail).truncSvdStabilityBound εSvd L x =
      tail.exactLipConst (fun i ↦ L i.succ) * ((L 0 : ℝ) * (max εSvd 0 * ‖x‖)) +
        tail.truncSvdStabilityBound εSvd (fun i ↦ L i.succ)
          (σ (WithLp.toLp 2 ((truncLeftFactors W εSvd * truncQMatrix W εSvd) *ᵥ x.ofLp + B))) :=
  rfl

/-- **Inductive TSVD forward stability bound for deep operator networks:** replacing every weight
matrix `W_i` by `truncLeftFactors W_i εSvd * truncQMatrix W_i εSvd` incurs Euclidean output error
at most `net.truncSvdStabilityBound εSvd L x` under `net.LayerLipschitzSpec L`. -/
theorem norm_realize_sub_truncSvd_le (εSvd : ℝ) :
    {m n : ℕ} → (net : DeepOperatorNet m n) → {L : Fin net.length → NNReal} →
      net.LayerLipschitzSpec L → ∀ x : EuclideanSpace ℝ (Fin m),
      ‖net.realize x - (net.truncSvd εSvd).realize x‖ ≤
        net.truncSvdStabilityBound εSvd L x
  | _, _, single W B σ, L, hL, x => by
      rw [realize_single, truncSvd, realize_single, truncSvdStabilityBound_single]
      calc ‖σ (WithLp.toLp 2 (W *ᵥ x.ofLp + B)) -
              σ (WithLp.toLp 2 ((truncLeftFactors W εSvd * truncQMatrix W εSvd) *ᵥ x.ofLp + B))‖
          = dist (σ (WithLp.toLp 2 (W *ᵥ x.ofLp + B)))
              (σ (WithLp.toLp 2
                ((truncLeftFactors W εSvd * truncQMatrix W εSvd) *ᵥ x.ofLp + B))) :=
            (dist_eq_norm _ _).symm
        _ ≤ (L 0 : ℝ) * dist (WithLp.toLp 2 (W *ᵥ x.ofLp + B))
              (WithLp.toLp 2
                ((truncLeftFactors W εSvd * truncQMatrix W εSvd) *ᵥ x.ofLp + B)) :=
            hL.dist_le_mul _ _
        _ ≤ (L 0 : ℝ) * (max εSvd 0 * ‖x‖) := by
            rw [dist_eq_norm]
            exact mul_le_mul_of_nonneg_left (norm_affine_sub_truncSvd_le W B εSvd x)
              (NNReal.coe_nonneg _)
  | _, _, cons W B σ tail, L, hL, x => by
      have hσ : LipschitzWith (L 0) σ := hL.1
      have htail : tail.LayerLipschitzSpec (fun i ↦ L i.succ) := hL.2
      let fx := σ (WithLp.toLp 2 (W *ᵥ x.ofLp + B))
      let fxTilde :=
        σ (WithLp.toLp 2 ((truncLeftFactors W εSvd * truncQMatrix W εSvd) *ᵥ x.ofLp + B))
      have hlayer : ‖fx - fxTilde‖ ≤ (L 0 : ℝ) * (max εSvd 0 * ‖x‖) := by
        calc ‖fx - fxTilde‖
            = dist fx fxTilde := (dist_eq_norm _ _).symm
          _ ≤ (L 0 : ℝ) * dist (WithLp.toLp 2 (W *ᵥ x.ofLp + B))
                (WithLp.toLp 2
                  ((truncLeftFactors W εSvd * truncQMatrix W εSvd) *ᵥ x.ofLp + B)) :=
              hσ.dist_le_mul _ _
          _ ≤ (L 0 : ℝ) * (max εSvd 0 * ‖x‖) := by
              rw [dist_eq_norm]
              exact mul_le_mul_of_nonneg_left (norm_affine_sub_truncSvd_le W B εSvd x)
                (NNReal.coe_nonneg _)
      have htri : ‖tail.realize fx - (tail.truncSvd εSvd).realize fxTilde‖ ≤
          ‖tail.realize fx - tail.realize fxTilde‖ +
            ‖tail.realize fxTilde - (tail.truncSvd εSvd).realize fxTilde‖ := by
        simpa using norm_sub_le_norm_sub_add_norm_sub (tail.realize fx) (tail.realize fxTilde)
          ((tail.truncSvd εSvd).realize fxTilde)
      have hterm1 : ‖tail.realize fx - tail.realize fxTilde‖ ≤
          tail.exactLipConst (fun i ↦ L i.succ) * ((L 0 : ℝ) * (max εSvd 0 * ‖x‖)) :=
        (tail.norm_realize_sub_le htail fx fxTilde).trans
          (mul_le_mul_of_nonneg_left hlayer (tail.exactLipConst_nonneg _))
      have hterm2 := tail.norm_realize_sub_truncSvd_le εSvd htail fxTilde
      rw [truncSvdStabilityBound_cons]
      exact htri.trans (add_le_add hterm1 hterm2)

/-- Specialization of `norm_realize_sub_truncSvd_le` showing exact lossless recovery
`‖net.realize x - (net.truncSvd εSvd).realize x‖ = 0` when `εSvd ≤ 0`. -/
theorem norm_realize_sub_truncSvd_eq_zero_of_nonpos {m n : ℕ} (net : DeepOperatorNet m n)
    {L : Fin net.length → NNReal} (hL : net.LayerLipschitzSpec L) {εSvd : ℝ} (hε : εSvd ≤ 0)
    (x : EuclideanSpace ℝ (Fin m)) :
    (net.truncSvd εSvd).realize x = net.realize x := by
  have hle := net.norm_realize_sub_truncSvd_le εSvd hL x
  have hzero : ∀ {k l : ℕ} (net' : DeepOperatorNet k l) (L' : Fin net'.length → NNReal)
      (y : EuclideanSpace ℝ (Fin k)), net'.truncSvdStabilityBound εSvd L' y = 0 := by
    intro k l net' L' y
    induction net' with
    | single W B σ => simp [max_eq_right hε]
    | cons W B σ tail ih =>
        simp [max_eq_right hε, ih]
  rw [hzero net L x] at hle
  have hnorm0 : ‖net.realize x - (net.truncSvd εSvd).realize x‖ = 0 :=
    le_antisymm hle (norm_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm

end DeepOperatorNet

end DeepOperatorNetwork

/-! ### 4. Two-layer shallow-survey deep-operator witness (`\label{general1}` & `\label{general2}`)
-/

section ShallowWitness

/-- Concrete two-layer shallow-survey `DeepOperatorNet` witness: an identity inner layer on `ℝ²`
composed with the nonzero `1 × 2` vertical dipolar kernel `K` and `1`-Lipschitz magnetic modulus
activation, verifying depth `2`, continuity, `K ≠ 0`, and explicit TSVD error control. -/
theorem shallowTwoLayer_deepOperator_witness (εSvd : ℝ) (hε : 0 ≤ εSvd)
    (κVec : EuclideanSpace ℝ (Fin 2)) :
    let K := fullKernelMatrix (inducingDir (Real.pi / 2) 0)
      (fun _ : Fin 1 ↦ shallowSensorPoint) shallowTwoLayerGrid 2
    let modAct : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun v ↦ WithLp.toLp 2 ![magneticModulus (WithLp.toLp 2 ![0, 0, v 0])]
    let innerNet : DeepOperatorNet 2 2 :=
      DeepOperatorNet.single (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 id
    let outerNet : DeepOperatorNet 2 1 := DeepOperatorNet.single K 0 modAct
    let net : DeepOperatorNet 2 1 := outerNet.comp innerNet
    net.length = 2 ∧
      net.AllActContinuous ∧
      K ≠ 0 ∧
      ‖net.realize κVec - (net.truncSvd εSvd).realize κVec‖ ≤
        ‖K‖ * (εSvd * ‖κVec‖) +
          εSvd *
            ‖WithLp.toLp 2
              ((truncLeftFactors (1 : Matrix (Fin 2) (Fin 2) ℝ) εSvd *
                truncQMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) εSvd) *ᵥ κVec.ofLp)‖ := by
  intro K modAct innerNet outerNet net
  have hmod_lip : LipschitzWith 1 modAct := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hdu : (modAct u - modAct v) =
        WithLp.toLp 2 ![‖WithLp.toLp 2 ![0, 0, u 0]‖ - ‖WithLp.toLp 2 ![0, 0, v 0]‖] := by
      ext i; fin_cases i; simp [modAct, magneticModulus_def]
    have hnorm1 : ∀ t : ℝ, ‖WithLp.toLp 2 ![t]‖ = |t| := fun t ↦ by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    have hsub3 : ‖WithLp.toLp 2 ![0, 0, u 0] - WithLp.toLp 2 ![0, 0, v 0]‖ = |u 0 - v 0| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    have hsub1 : |u 0 - v 0| = ‖u - v‖ := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    rw [hdu, hnorm1, ← hsub1, ← hsub3]
    exact abs_norm_sub_norm_le _ _
  have hid_lip : LipschitzWith 1 (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
    LipschitzWith.id
  have hspec : net.LayerLipschitzSpec (fun _ ↦ 1) := by
    change (DeepOperatorNet.cons (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 id outerNet).LayerLipschitzSpec
      (fun _ ↦ 1)
    rw [DeepOperatorNet.layerLipschitzSpec_cons, DeepOperatorNet.layerLipschitzSpec_single]
    exact ⟨hid_lip, hmod_lip⟩
  have hcont : net.AllActContinuous := by
    change (DeepOperatorNet.cons (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 id outerNet).AllActContinuous
    rw [DeepOperatorNet.allActContinuous_cons, DeepOperatorNet.allActContinuous_single]
    exact ⟨continuous_id, hmod_lip.continuous⟩
  have hKne : K ≠ 0 := by
    intro hzero
    have he := congr_fun₂ hzero 0 ⟨1, by omega⟩
    have hgrid : shallowTwoLayerGrid ⟨1, by omega⟩ = shallowAnomalyCenter := by
      change (if (⟨1, by omega⟩ : Fin 2).1 = 0 then _ else shallowAnomalyCenter) = _
      norm_num
    change fullKernelMatrix (inducingDir (Real.pi / 2) 0)
        (fun _ : Fin 1 ↦ shallowSensorPoint) shallowTwoLayerGrid 2 0 ⟨1, by omega⟩ = 0 at he
    rw [fullKernelMatrix_apply, hgrid] at he
    exact (magneticKernel_shallowAnomalyBall_two_neg shallowAnomalyCenter
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 10))).ne he
  have hstab := net.norm_realize_sub_truncSvd_le εSvd hspec κVec
  change ‖(DeepOperatorNet.cons (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 id outerNet).realize κVec -
      ((DeepOperatorNet.cons (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 id outerNet).truncSvd εSvd).realize
        κVec‖ ≤
      (DeepOperatorNet.cons (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 id outerNet).truncSvdStabilityBound
        εSvd (fun _ ↦ 1) κVec at hstab
  rw [DeepOperatorNet.truncSvdStabilityBound_cons, DeepOperatorNet.exactLipConst_single,
    DeepOperatorNet.truncSvdStabilityBound_single, max_eq_left hε] at hstab
  simp only [NNReal.coe_one, one_mul, add_zero, id_eq] at hstab
  exact ⟨rfl, hcont, hKne, hstab⟩

end ShallowWitness

end Papers.arxiv_2201_03964

