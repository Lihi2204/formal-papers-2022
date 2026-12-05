module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuo Matsubara, Jeremias Knoblauch,
   François-Xavier Briol, Chris. J. Oates, "Generalised Bayesian Inference for Discrete
   Intractable Likelihood", arXiv:2206.08420 (v2), https://arxiv.org/abs/2206.08420. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08420.DFDBayesAsymptotics

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Exponential Family Models and Derivative Assumption (`ex:exp_asmp`, `apx:example`)

Formalizes general discrete exponential families (`expFamilyUnnorm`, `expFamilyPartition`,
`expFamilyPMF`), forward/backward statistic differences (`TPlus`, `bPlus`, `TMinus`, `bMinusExp`),
the repaired Cauchy–Schwarz + summation-by-parts integrability theorem
(`supplement_text.tex:895-905`), the literal counterexample to `eq: CS appendix`
(`supplement_text.tex:902`, `## Formalization Notes` Item 3), and verification of
`HasDerivativeAssumption` for general and finite-domain exponential families
(`main_text.tex:280-285`) under standard Lean axioms for `arXiv:2206.08420v2`.
-/

public section

namespace Papers.arxiv_2206_08420

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology

universe u

/-! ### Exponential Family Definitions (`ex:exp_asmp`, `apx:example`) -/

section ExpFamilyDefs

variable {d k : ℕ} {S : Fin d → Type u}

/-- Unnormalized exponential family density $\exp(\langle \eta(\theta), T(\bm{x}) \rangle +
b(\bm{x}))$ (`ex:exp_asmp`, `main_text.tex:281`). -/
noncomputable def expFamilyUnnorm {E : Type*} (η : E → EuclideanSpace ℝ (Fin k))
    (T : X S → EuclideanSpace ℝ (Fin k)) (b : X S → ℝ) (θ : E) (x : X S) : ℝ :=
  Real.exp (⟪η θ, T x⟫_ℝ + b x)

/-- Unfolding equation for `expFamilyUnnorm`. -/
theorem expFamilyUnnorm_def {E : Type*} (η : E → EuclideanSpace ℝ (Fin k))
    (T : X S → EuclideanSpace ℝ (Fin k)) (b : X S → ℝ) :
    expFamilyUnnorm η T b = fun θ x ↦ Real.exp (⟪η θ, T x⟫_ℝ + b x) := by rfl

/-- Pointwise evaluation of `expFamilyUnnorm`. -/
@[simp] theorem expFamilyUnnorm_apply {E : Type*} (η : E → EuclideanSpace ℝ (Fin k))
    (T : X S → EuclideanSpace ℝ (Fin k)) (b : X S → ℝ) (θ : E) (x : X S) :
    expFamilyUnnorm η T b θ x = Real.exp (⟪η θ, T x⟫_ℝ + b x) := by rfl

/-- Normalizing constant $Z_\theta = \sum_{\bm{x}} \exp(\langle \eta(\theta), T(\bm{x}) \rangle +
b(\bm{x}))$ of `expFamilyUnnorm`. -/
noncomputable def expFamilyPartition {E : Type*} (η : E → EuclideanSpace ℝ (Fin k))
    (T : X S → EuclideanSpace ℝ (Fin k)) (b : X S → ℝ) (θ : E) : ℝ :=
  ∑' x : X S, expFamilyUnnorm η T b θ x

/-- Unfolding equation for `expFamilyPartition`. -/
theorem expFamilyPartition_def {E : Type*} (η : E → EuclideanSpace ℝ (Fin k))
    (T : X S → EuclideanSpace ℝ (Fin k)) (b : X S → ℝ) :
    expFamilyPartition η T b = fun θ ↦ ∑' x : X S, expFamilyUnnorm η T b θ x := by rfl

/-- Normalized exponential family probability mass function (`ex:exp_asmp`). -/
noncomputable def expFamilyPMF {E : Type*} (η : E → EuclideanSpace ℝ (Fin k))
    (T : X S → EuclideanSpace ℝ (Fin k)) (b : X S → ℝ) (θ : E) (x : X S) : ℝ :=
  expFamilyUnnorm η T b θ x / expFamilyPartition η T b θ

/-- Unfolding equation for `expFamilyPMF`. -/
theorem expFamilyPMF_def {E : Type*} (η : E → EuclideanSpace ℝ (Fin k))
    (T : X S → EuclideanSpace ℝ (Fin k)) (b : X S → ℝ) :
    expFamilyPMF η T b = fun θ x ↦ expFamilyUnnorm η T b θ x / expFamilyPartition η T b θ := by
  rfl

/-- Pointwise evaluation of `expFamilyPMF`. -/
@[simp] theorem expFamilyPMF_apply {E : Type*} (η : E → EuclideanSpace ℝ (Fin k))
    (T : X S → EuclideanSpace ℝ (Fin k)) (b : X S → ℝ) (θ : E) (x : X S) :
    expFamilyPMF η T b θ x = expFamilyUnnorm η T b θ x / expFamilyPartition η T b θ := by rfl

/-- Strict positivity of `expFamilyPartition` whenever `expFamilyUnnorm θ` is summable on
nonempty `X S`. -/
theorem expFamilyPartition_pos [Nonempty (X S)] {E : Type*}
    {η : E → EuclideanSpace ℝ (Fin k)} {T : X S → EuclideanSpace ℝ (Fin k)} {b : X S → ℝ} {θ : E}
    (hsum : Summable (expFamilyUnnorm η T b θ)) : 0 < expFamilyPartition η T b θ :=
  hsum.tsum_pos (fun _ ↦ (Real.exp_pos _).le) (Classical.arbitrary _) (Real.exp_pos _)

/-- `expFamilyPMF` is a positive probability distribution when `expFamilyUnnorm θ` is summable on
nonempty `X S`. -/
theorem expFamilyPMF_isPosProbDist [Nonempty (X S)] {E : Type*}
    {η : E → EuclideanSpace ℝ (Fin k)} {T : X S → EuclideanSpace ℝ (Fin k)} {b : X S → ℝ} {θ : E}
    (hsum : Summable (expFamilyUnnorm η T b θ)) : IsPosProbDist (expFamilyPMF η T b θ) := by
  have hZ := expFamilyPartition_pos hsum
  refine (isPosProbDist_iff _).mpr ⟨fun x ↦ div_pos (Real.exp_pos _) hZ, hsum.div_const _, ?_⟩
  simp only [expFamilyPMF_apply, tsum_div_const]
  rw [show ∑' x : X S, expFamilyUnnorm η T b θ x = expFamilyPartition η T b θ from rfl,
    div_self hZ.ne']

variable [∀ i, LinearOrder (S i)] [∀ i, LocallyFiniteOrder (S i)]

/-- Forward statistic difference $T_{j+}(\bm{x}) = T(\bm{x}) - T(\bm{x}^{j+})$
(`supplement_text.tex:873`). -/
noncomputable def TPlus (T : X S → EuclideanSpace ℝ (Fin k)) (j : Fin d) (x : X S) :
    EuclideanSpace ℝ (Fin k) := T x - T (coordPlusX j x)

/-- Forward base-measure difference $b_{j+}(\bm{x}) = b(\bm{x}) - b(\bm{x}^{j+})$
(`supplement_text.tex:873`). -/
noncomputable def bPlus (b : X S → ℝ) (j : Fin d) (x : X S) : ℝ := b x - b (coordPlusX j x)

/-- Backward statistic difference $T_{j-}(\bm{x}) = T(\bm{x}^{j-}) - T(\bm{x})$ on interior
points (`supplement_text.tex:872`), set to `0` on boundary points $\bm{x}^{j-} = \star$. -/
noncomputable def TMinus (T : X S → EuclideanSpace ℝ (Fin k)) (j : Fin d) (x : X S) :
    EuclideanSpace ℝ (Fin k) :=
  if h : ∀ i, (coordMinus j (embedX x) i).isSome then
    T (fun i ↦ (coordMinus j (embedX x) i).get (h i)) - T x
  else 0

/-- Exponential backward base-measure ratio $\exp(b(\bm{x}^{j-}) - b(\bm{x}))$ on interior
points (`supplement_text.tex:872`), equal to `0` on boundary points $\bm{x}^{j-} = \star$. -/
noncomputable def bMinusExp (b : X S → ℝ) (j : Fin d) (x : X S) : ℝ :=
  if h : ∀ i, (coordMinus j (embedX x) i).isSome then
    Real.exp (b (fun i ↦ (coordMinus j (embedX x) i).get (h i)) - b x)
  else 0

/-- Unfolding equation for `TPlus`. -/
@[simp] theorem TPlus_apply (T : X S → EuclideanSpace ℝ (Fin k)) (j : Fin d) (x : X S) :
    TPlus T j x = T x - T (coordPlusX j x) := by rfl

/-- Unfolding equation for `bPlus`. -/
@[simp] theorem bPlus_apply (b : X S → ℝ) (j : Fin d) (x : X S) :
    bPlus b j x = b x - b (coordPlusX j x) := by rfl

/-- Nonnegativity of `bMinusExp`. -/
theorem bMinusExp_nonneg (b : X S → ℝ) (j : Fin d) (x : X S) : 0 ≤ bMinusExp b j x := by
  dsimp only [bMinusExp]; split_ifs <;> positivity

/-- Evaluation of `TMinus` on an interior point. -/
theorem TMinus_eq_of_isSome (T : X S → EuclideanSpace ℝ (Fin k)) {j : Fin d} {x : X S}
    (h : ∀ i, (coordMinus j (embedX x) i).isSome) :
    TMinus T j x = T (fun i ↦ (coordMinus j (embedX x) i).get (h i)) - T x := by
  dsimp only [TMinus]; split_ifs; rfl

/-- Evaluation of `TMinus` on a boundary point $\bm{x}^{j-} = \star$. -/
theorem TMinus_eq_zero_of_not_isSome (T : X S → EuclideanSpace ℝ (Fin k)) {j : Fin d} {x : X S}
    (h : ¬ ∀ i, (coordMinus j (embedX x) i).isSome) : TMinus T j x = 0 := by
  dsimp only [TMinus]; split_ifs; rfl

/-- Evaluation of `TMinus` when `coordMinus j (embedX x) = embedX y`. -/
theorem TMinus_eq_of_coordMinus_eq (T : X S → EuclideanSpace ℝ (Fin k)) {j : Fin d} {x y : X S}
    (h : coordMinus j (embedX x) = embedX y) : TMinus T j x = T y - T x := by
  have hall : ∀ i, (coordMinus j (embedX x) i).isSome := fun i ↦ by simp [h]
  rw [TMinus_eq_of_isSome T hall]
  have hy : (fun i ↦ (coordMinus j (embedX x) i).get (hall i)) = y :=
    funext fun i ↦ by simp [h, embedX_apply]
  rw [hy]

/-- Evaluation of `bMinusExp` on an interior point. -/
theorem bMinusExp_eq_exp_of_isSome (b : X S → ℝ) {j : Fin d} {x : X S}
    (h : ∀ i, (coordMinus j (embedX x) i).isSome) :
    bMinusExp b j x = Real.exp (b (fun i ↦ (coordMinus j (embedX x) i).get (h i)) - b x) := by
  dsimp only [bMinusExp]; split_ifs; rfl

/-- Evaluation of `bMinusExp` on a boundary point $\bm{x}^{j-} = \star$. -/
theorem bMinusExp_eq_zero_of_not_isSome (b : X S → ℝ) {j : Fin d} {x : X S}
    (h : ¬ ∀ i, (coordMinus j (embedX x) i).isSome) : bMinusExp b j x = 0 := by
  dsimp only [bMinusExp]; split_ifs; rfl

/-- Evaluation of `bMinusExp` when `coordMinus j (embedX x) = embedX y`. -/
theorem bMinusExp_eq_of_coordMinus_eq (b : X S → ℝ) {j : Fin d} {x y : X S}
    (h : coordMinus j (embedX x) = embedX y) : bMinusExp b j x = Real.exp (b y - b x) := by
  have hall : ∀ i, (coordMinus j (embedX x) i).isSome := fun i ↦ by simp [h]
  rw [bMinusExp_eq_exp_of_isSome b hall]
  have hy : (fun i ↦ (coordMinus j (embedX x) i).get (hall i)) = y :=
    funext fun i ↦ by simp [h, embedX_apply]
  rw [hy]

/-- Forward ratio of `expFamilyUnnorm` (`supplement_text.tex:873`). -/
theorem rPlus_expFamilyUnnorm {E : Type*} (η : E → EuclideanSpace ℝ (Fin k))
    (T : X S → EuclideanSpace ℝ (Fin k)) (b : X S → ℝ) (j : Fin d) (x : X S) (θ : E) :
    rPlus (expFamilyUnnorm η T b) j x θ =
      Real.exp (⟪η θ, TPlus T j x⟫_ℝ + bPlus b j x) := by
  rw [rPlus_apply, expFamilyUnnorm_apply, expFamilyUnnorm_apply, ← Real.exp_sub,
    TPlus_apply, bPlus_apply, inner_sub_right]
  ring_nf

/-- Backward ratio of `expFamilyUnnorm` with boundary zero-extension
(`supplement_text.tex:872`). -/
theorem rMinus_expFamilyUnnorm {E : Type*} (η : E → EuclideanSpace ℝ (Fin k))
    (T : X S → EuclideanSpace ℝ (Fin k)) (b : X S → ℝ) (j : Fin d) (x : X S) (θ : E) :
    rMinus (expFamilyUnnorm η T b) j x θ =
      Real.exp (⟪η θ, TMinus T j x⟫_ℝ) * bMinusExp b j x := by
  rw [rMinus_apply, extZero_def]
  dsimp only [TMinus, bMinusExp]
  split_ifs with h
  · rw [expFamilyUnnorm_apply, expFamilyUnnorm_apply, ← Real.exp_sub, ← Real.exp_add,
      inner_sub_right]; ring_nf
  · simp

/-- Forward ratio of `expFamilyPMF` when `expFamilyPartition` is nonzero. -/
theorem rPlus_expFamilyPMF {E : Type*} {η : E → EuclideanSpace ℝ (Fin k)}
    {T : X S → EuclideanSpace ℝ (Fin k)} {b : X S → ℝ} (j : Fin d) (x : X S) {θ : E}
    (hZ : expFamilyPartition η T b θ ≠ 0) :
    rPlus (expFamilyPMF η T b) j x θ = Real.exp (⟪η θ, TPlus T j x⟫_ℝ + bPlus b j x) := by
  rw [expFamilyPMF_def, rPlus_div (expFamilyUnnorm η T b) _ j x hZ, rPlus_expFamilyUnnorm]

/-- Backward ratio of `expFamilyPMF` when `expFamilyPartition` is nonzero. -/
theorem rMinus_expFamilyPMF {E : Type*} {η : E → EuclideanSpace ℝ (Fin k)}
    {T : X S → EuclideanSpace ℝ (Fin k)} {b : X S → ℝ} (j : Fin d) (x : X S) {θ : E}
    (hZ : expFamilyPartition η T b θ ≠ 0) :
    rMinus (expFamilyPMF η T b) j x θ =
      Real.exp (⟪η θ, TMinus T j x⟫_ℝ) * bMinusExp b j x := by
  rw [expFamilyPMF_def, rMinus_div (expFamilyUnnorm η T b) _ j x hZ, rMinus_expFamilyUnnorm]

end ExpFamilyDefs

/-! ### Appendix E.1 (`apx:example`): Cauchy–Schwarz Repair & `HasDerivativeAssumption` -/

section ExpFamilyAppendixE1

variable {d k : ℕ} {S : Fin d → Type u}
variable [∀ i, LinearOrder (S i)] [∀ i, LocallyFiniteOrder (S i)]
variable [MeasurableSpace (X S)] [Countable (X S)] [MeasurableSingletonClass (X S)]

/-- **Repaired Cauchy–Schwarz & summation-by-parts bound (`supplement_text.tex:895-905`)**: under
Standing Assumption `InL2Vec p (scoreRatio p)` and `Integrable (fun x ↦ bMinusExp b j x ^ 2)
(posProbMeasure p)`, `exp(b_{j+}(X))` is integrable under `posProbMeasure p` and satisfies the
exact square-rooted Cauchy–Schwarz inequality. -/
theorem expFamily_exp_bPlus_integrable {p : X S → ℝ} (hp : IsPosProbDist p)
    (hpL2 : InL2Vec p (scoreRatio p)) (b : X S → ℝ) (j : Fin d)
    (hb : Integrable (fun x : X S ↦ bMinusExp b j x ^ 2) (posProbMeasure p)) :
    Integrable (fun x : X S ↦ Real.exp (bPlus b j x)) (posProbMeasure p) ∧
    (∫ x : X S, Real.exp (bPlus b j x) ∂posProbMeasure p) ^ 2 ≤
      (∫ x : X S, (extZero p (coordMinus j (embedX x)) / p x) ^ 2 ∂posProbMeasure p) *
        (∫ x : X S, bMinusExp b j x ^ 2 ∂posProbMeasure p) := by
  let f : X S → ℝ := fun y ↦ Real.exp (-b y)
  let g : X S → ℝ := fun y ↦ p y * Real.exp (b y)
  let r : X S → ℝ := fun x ↦ extZero p (coordMinus j (embedX x)) / p x
  have hb_sum : Summable (fun x : X S ↦ p x * bMinusExp b j x ^ 2) := by
    refine ((integrable_posProbMeasure_iff hp.nonneg).mp hb).congr fun x ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hr_sum : Summable (fun x : X S ↦ p x * r x ^ 2) := by
    refine Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hp.nonneg x) (sq_nonneg _))
      (fun x ↦ ?_) ((hp.summable.mul_left 2).add ((((inL2Vec_iff _ _).mp hpL2) j).mul_left 2))
    have heq : r x = 1 - scoreRatio p x j := (one_sub_scoreRatio (hp.ne_zero x) j).symm
    have hle : (1 - scoreRatio p x j) ^ 2 ≤ 2 + 2 * scoreRatio p x j ^ 2 := by
      nlinarith [sq_nonneg (1 + scoreRatio p x j)]
    rw [heq]; linarith [mul_le_mul_of_nonneg_left hle (hp.nonneg x)]
  have hcross_pt (x : X S) :
      f x * extZero g (coordMinus j (embedX x)) = p x * (r x * bMinusExp b j x) := by
    have hxp : p x ≠ 0 := hp.ne_zero x
    by_cases h : ∀ i, (coordMinus j (embedX x) i).isSome
    · let y : X S := fun i ↦ (coordMinus j (embedX x) i).get (h i)
      have hcm : coordMinus j (embedX x) = embedX y := funext fun i ↦ by simp [y, embedX_apply]
      dsimp only [f, g, r, bMinusExp]
      rw [hcm, extZero_embedX, extZero_embedX]
      split_ifs with h'
      · have hy : (fun i ↦ (embedX y i).get (h' i)) = y := funext fun i ↦ by simp [embedX_apply]
        rw [hy, Real.exp_neg, Real.exp_sub]; field_simp [hxp]
      · exfalso; apply h'; intro i; simp [embedX_apply]
    · obtain ⟨i, hi⟩ : ∃ i, coordMinus j (embedX x) i = none := by
        simpa [Option.isSome_iff_ne_none] using h
      dsimp only [f, g, r, bMinusExp]
      rw [extZero_eq_zero_of_eq_none g hi, extZero_eq_zero_of_eq_none p hi]
      simp
  have hcross_abs : Summable (fun x : X S ↦ |f x * extZero g (coordMinus j (embedX x))|) := by
    have hpt : (fun x : X S ↦ |f x * extZero g (coordMinus j (embedX x))|) =
        fun x ↦ p x * |r x * bMinusExp b j x| := funext fun x ↦ by
      rw [hcross_pt x, abs_mul, abs_of_pos (hp.pos x)]
    rw [hpt]
    refine Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hp.nonneg x) (abs_nonneg _))
      (fun x ↦ ?_) ((hr_sum.mul_left (1 / 2 : ℝ)).add (hb_sum.mul_left (1 / 2 : ℝ)))
    have hle : |r x * bMinusExp b j x| ≤ (r x ^ 2 + bMinusExp b j x ^ 2) / 2 := by
      rw [abs_le]; constructor <;>
        nlinarith [sq_nonneg (r x - bMinusExp b j x), sq_nonneg (r x + bMinusExp b j x)]
    linarith [mul_le_mul_of_nonneg_left hle (hp.nonneg x)]
  have hshift := summable_abs_coordPlusX_mul f g j hcross_abs
  have hfg_plus (x : X S) : f (coordPlusX j x) * g x = p x * Real.exp (bPlus b j x) := by
    dsimp only [f, g, bPlus]; rw [Real.exp_neg, Real.exp_sub]; ring
  have hint_plus : Integrable (fun x : X S ↦ Real.exp (bPlus b j x)) (posProbMeasure p) := by
    rw [integrable_posProbMeasure_iff hp.nonneg]
    refine hshift.congr fun x ↦ ?_
    rw [hfg_plus x, abs_of_nonneg (mul_nonneg (hp.nonneg x) (Real.exp_pos _).le),
      Real.norm_of_nonneg (Real.exp_pos _).le]
  refine ⟨hint_plus, ?_⟩
  have htsum_eq : (∑' x : X S, p x * Real.exp (bPlus b j x)) =
      ∑' x : X S, p x * (r x * bMinusExp b j x) := by
    calc (∑' x : X S, p x * Real.exp (bPlus b j x))
      _ = ∑' x : X S, f (coordPlusX j x) * g x := tsum_congr fun x ↦ (hfg_plus x).symm
      _ = ∑' x : X S, f x * extZero g (coordMinus j (embedX x)) :=
          (tsum_mul_extZero_coordMinus f g j).symm
      _ = ∑' x : X S, p x * (r x * bMinusExp b j x) := tsum_congr hcross_pt
  have hr_mem : MemLp r 2 (posProbMeasure p) := by
    rw [memLp_two_iff_integrable_sq_norm .of_discrete, integrable_posProbMeasure_iff hp.nonneg]
    exact hr_sum.congr fun x ↦ by simp [Real.norm_eq_abs]
  have hb_mem : MemLp (bMinusExp b j) 2 (posProbMeasure p) := by
    rw [memLp_two_iff_integrable_sq_norm .of_discrete, integrable_posProbMeasure_iff hp.nonneg]
    exact hb_sum.congr fun x ↦ by simp [Real.norm_eq_abs]
  have hint_cross : Integrable (fun x : X S ↦ r x * bMinusExp b j x) (posProbMeasure p) := by
    rw [integrable_posProbMeasure_iff hp.nonneg]
    refine hcross_abs.congr fun x ↦ ?_
    rw [hcross_pt x, abs_mul, abs_of_pos (hp.pos x), Real.norm_eq_abs]
  have hint_eq : (∫ x : X S, Real.exp (bPlus b j x) ∂posProbMeasure p) =
      ∫ x : X S, r x * bMinusExp b j x ∂posProbMeasure p := by
    rw [integral_posProbMeasure_eq_tsum hp.nonneg hint_plus,
      integral_posProbMeasure_eq_tsum hp.nonneg hint_cross]
    simpa [smul_eq_mul] using htsum_eq
  rw [hint_eq]
  exact TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hr_mem hb_mem

private abbrev S1Nat : Fin 1 → Type := fun _ ↦ ℕ

private lemma ceGeom_hasSum_of {p : X S1Nat → ℝ} (hp : ∀ x, p x = (1 / 2 : ℝ) ^ (x 0 + 1)) :
    HasSum p 1 := by
  let e : X S1Nat ≃ ℕ := ⟨fun x ↦ x 0, fun n _ ↦ n,
    fun x ↦ funext fun i ↦ by rw [Fin.eq_zero i], fun _ ↦ rfl⟩
  have hgeom : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) 1 := by
    have h := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
      (1 / 2 : ℝ)
    rwa [show (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))⁻¹ = 1 by norm_num] at h
  refine ((e.hasSum_iff (f := fun n ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n)).mpr hgeom).congr_fun
    fun x ↦ ?_
  rw [hp x]; change (1 / 2 : ℝ) ^ (x 0 + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ x 0; ring

private lemma ceGeom_coordMinus_zero :
    coordMinus (0 : Fin 1) (embedX (fun _ : Fin 1 ↦ (0 : ℕ))) 0 = none := by
  rw [coordMinus_apply_self, embedX_apply]
  exact axisMinus_some_of_isMin_noMax (isMin_bot : IsMin (0 : ℕ))

private lemma ceGeom_coordMinus_succ (n : ℕ) :
    coordMinus (0 : Fin 1) (embedX (fun _ : Fin 1 ↦ n + 1)) = embedX (fun _ : Fin 1 ↦ n) := by
  rw [← show coordPlusX (0 : Fin 1) (fun _ : Fin 1 ↦ n) = fun _ ↦ n + 1 from funext fun i ↦ by
    rw [Fin.eq_zero i, coordPlusX_apply_self, axisPlusX_of_noMax, Order.succ_eq_add_one],
    coordMinus_embedX_coordPlusX]

private lemma ceGeom_counterexample {p b : X S1Nat → ℝ}
    (hp_eq : ∀ x, p x = (1 / 2 : ℝ) ^ (x 0 + 1))
    (hb_eq : ∀ x, b x = Real.log 10 * (x 0 : ℝ)) :
    IsPosProbDist p ∧ InL2Vec p (scoreRatio p) ∧
    Integrable (fun x : X S1Nat ↦ bMinusExp b 0 x ^ 2) (posProbMeasure p) ∧
    (∫ x : X S1Nat, (extZero p (coordMinus 0 (embedX x)) / p x) ^ 2 ∂posProbMeasure p) *
      (∫ x : X S1Nat, bMinusExp b 0 x ^ 2 ∂posProbMeasure p) <
      ∫ x : X S1Nat, Real.exp (bPlus b 0 x) ∂posProbMeasure p := by
  have hp_sum := ceGeom_hasSum_of hp_eq
  have hp : IsPosProbDist p :=
    (isPosProbDist_iff _).mpr ⟨fun x ↦ by rw [hp_eq]; positivity,
      hp_sum.summable, hp_sum.tsum_eq⟩
  have hr_val (x : X S1Nat) : extZero p (coordMinus 0 (embedX x)) / p x =
      if x 0 = 0 then 0 else 2 := by
    by_cases hx0 : x 0 = 0
    · have hxeq : x = fun _ ↦ 0 := funext fun i ↦ by rw [Fin.eq_zero i, hx0]
      simp only [hx0, ↓reduceIte]
      rw [hxeq, extZero_eq_zero_of_eq_none p (i := 0) ceGeom_coordMinus_zero, zero_div]
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hx0
      have hxeq : x = fun _ ↦ n + 1 := funext fun i ↦ by rw [Fin.eq_zero i, hn]
      simp only [hx0, ↓reduceIte]
      rw [hxeq, ceGeom_coordMinus_succ n, extZero_embedX, hp_eq, hp_eq]
      rw [pow_succ (1 / 2 : ℝ) (n + 1), pow_succ (1 / 2 : ℝ) n]
      field_simp
  have hb_minus (x : X S1Nat) : bMinusExp b 0 x = if x 0 = 0 then 0 else (1 / 10 : ℝ) := by
    by_cases hx0 : x 0 = 0
    · have hxeq : x = fun _ ↦ 0 := funext fun i ↦ by rw [Fin.eq_zero i, hx0]
      have hnot : ¬ ∀ i, (coordMinus (0 : Fin 1) (embedX (fun _ : Fin 1 ↦ (0 : ℕ))) i).isSome :=
        fun hall ↦ by have hs := hall 0; rw [ceGeom_coordMinus_zero] at hs; cases hs
      simp only [hx0, ↓reduceIte]; rw [hxeq]; simp [bMinusExp, hnot]
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hx0
      have hxeq : x = fun _ ↦ n + 1 := funext fun i ↦ by rw [Fin.eq_zero i, hn]
      have hall : ∀ i : Fin 1,
          (coordMinus (0 : Fin 1) (embedX (fun _ : Fin 1 ↦ n + 1)) i).isSome := by
        simp [ceGeom_coordMinus_succ n]
      simp only [hx0, ↓reduceIte]; rw [hxeq]; dsimp only [bMinusExp]; split_ifs with h'
      · have hget : (fun i : Fin 1 ↦
            (coordMinus (0 : Fin 1) (embedX (fun _ : Fin 1 ↦ n + 1)) i).get (h' i)) =
            fun _ ↦ n := funext fun i ↦ by simp [ceGeom_coordMinus_succ n]
        rw [hget, hb_eq, hb_eq]; push_cast
        rw [show Real.log 10 * (n : ℝ) - Real.log 10 * ((n : ℝ) + 1) = -Real.log 10 by ring,
          Real.exp_neg, Real.exp_log (by norm_num), one_div]
      · exact absurd hall h'
  have hb_plus (x : X S1Nat) : Real.exp (bPlus b 0 x) = (1 / 10 : ℝ) := by
    have hcp : coordPlusX (0 : Fin 1) x 0 = x 0 + 1 := by
      rw [coordPlusX_apply_self, axisPlusX_of_noMax, Order.succ_eq_add_one]
    rw [bPlus_apply, hb_eq, hb_eq, hcp]; push_cast
    rw [show Real.log 10 * (x 0 : ℝ) - Real.log 10 * ((x 0 : ℝ) + 1) = -Real.log 10 by ring,
      Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hle_two (x : X S1Nat) : (extZero p (coordMinus 0 (embedX x)) / p x) ^ 2 ≤ 4 := by
    rw [hr_val]; split_ifs <;> norm_num
  have hr_sum :
      Summable (fun x : X S1Nat ↦ p x * (extZero p (coordMinus 0 (embedX x)) / p x) ^ 2) :=
    Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hp.nonneg x) (sq_nonneg _))
      (fun x ↦ mul_le_mul_of_nonneg_left (hle_two x) (hp.nonneg x)) (hp.summable.mul_right 4)
  have hL2 : InL2Vec p (scoreRatio p) := (inL2Vec_iff _ _).mpr fun i ↦ by
    rw [Fin.eq_zero i]
    refine Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hp.nonneg x) (sq_nonneg _))
      (fun x ↦ ?_) ((hp.summable.mul_left 2).add (hr_sum.mul_left 2))
    rw [scoreRatio_eq_one_sub (hp.ne_zero x) 0]
    have hle : (1 - extZero p (coordMinus 0 (embedX x)) / p x) ^ 2 ≤
        2 + 2 * (extZero p (coordMinus 0 (embedX x)) / p x) ^ 2 := by
      nlinarith [sq_nonneg (1 + extZero p (coordMinus 0 (embedX x)) / p x)]
    linarith [mul_le_mul_of_nonneg_left hle (hp.nonneg x)]
  have hb_le (x : X S1Nat) : bMinusExp b 0 x ^ 2 ≤ (1 / 100 : ℝ) := by
    rw [hb_minus]; split_ifs <;> norm_num
  have hb_int : Integrable (fun x : X S1Nat ↦ bMinusExp b 0 x ^ 2) (posProbMeasure p) :=
    (integrable_posProbMeasure_iff hp.nonneg).mpr <|
      Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hp.nonneg x) (norm_nonneg _))
        (fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hb_le x) (hp.nonneg x))
        (hp.summable.mul_right (1 / 100 : ℝ))
  have hr_int :
      Integrable (fun x : X S1Nat ↦ (extZero p (coordMinus 0 (embedX x)) / p x) ^ 2)
        (posProbMeasure p) :=
    (integrable_posProbMeasure_iff hp.nonneg).mpr <| hr_sum.congr fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hr_int_le :
      (∫ x : X S1Nat, (extZero p (coordMinus 0 (embedX x)) / p x) ^ 2 ∂posProbMeasure p) ≤ 4 := by
    rw [integral_posProbMeasure_eq_tsum hp.nonneg hr_int]
    have h1 : Summable
        (fun x : X S1Nat ↦ p x • (extZero p (coordMinus 0 (embedX x)) / p x) ^ 2) := by
      simpa [smul_eq_mul] using hr_sum
    calc (∑' x : X S1Nat, p x • (extZero p (coordMinus 0 (embedX x)) / p x) ^ 2)
      _ ≤ ∑' x : X S1Nat, p x * 4 :=
          h1.tsum_le_tsum (fun x ↦ by
            rw [smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hle_two x) (hp.nonneg x))
            (hp.summable.mul_right 4)
      _ = 4 := by rw [tsum_mul_right, hp.tsum_eq_one, one_mul]
  have hb_int_le :
      (∫ x : X S1Nat, bMinusExp b 0 x ^ 2 ∂posProbMeasure p) ≤ 1 / 100 := by
    rw [integral_posProbMeasure_eq_tsum hp.nonneg hb_int]
    have hb_sum : Summable (fun x : X S1Nat ↦ p x • bMinusExp b 0 x ^ 2) := by
      simpa [smul_eq_mul, Real.norm_of_nonneg (sq_nonneg _)] using
        (integrable_posProbMeasure_iff hp.nonneg).mp hb_int
    calc (∑' x : X S1Nat, p x • bMinusExp b 0 x ^ 2)
      _ ≤ ∑' x : X S1Nat, p x * (1 / 100 : ℝ) :=
          hb_sum.tsum_le_tsum (fun x ↦ by
            rw [smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hb_le x) (hp.nonneg x))
            (hp.summable.mul_right (1 / 100 : ℝ))
      _ = 1 / 100 := by rw [tsum_mul_right, hp.tsum_eq_one, one_mul]
  have hplus_int : Integrable (fun x : X S1Nat ↦ Real.exp (bPlus b 0 x)) (posProbMeasure p) :=
    (expFamily_exp_bPlus_integrable hp hL2 b 0 hb_int).1
  have hplus_val : (∫ x : X S1Nat, Real.exp (bPlus b 0 x) ∂posProbMeasure p) = 1 / 10 := by
    rw [integral_posProbMeasure_eq_tsum hp.nonneg hplus_int]
    simp only [hb_plus, smul_eq_mul, tsum_mul_right, hp.tsum_eq_one, one_mul]
  have hb_nn : 0 ≤ ∫ x : X S1Nat, bMinusExp b 0 x ^ 2 ∂posProbMeasure p :=
    integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨hp, hL2, hb_int, ?_⟩
  rw [hplus_val]
  have hprod : (∫ x : X S1Nat, (extZero p (coordMinus 0 (embedX x)) / p x) ^ 2
        ∂posProbMeasure p) *
      (∫ x : X S1Nat, bMinusExp b 0 x ^ 2 ∂posProbMeasure p) ≤ 4 * (1 / 100 : ℝ) :=
    mul_le_mul hr_int_le hb_int_le hb_nn (by norm_num)
  linarith

/-- **Formalization note (`## Formalization Notes` Item 3, `supplement_text.tex:902`
`eq: CS appendix`)**: the literal inequality without square roots fails under all standing
assumptions, witnessed by geometric $p(x) = (1/2)^{x+1}$ on `ℕ` and $b(x) = x \log 10$. -/
theorem expFamily_cauchySchwarz_literal_false :
    let S : Fin 1 → Type := fun _ ↦ ℕ
    let p : X S → ℝ := fun x ↦ (1 / 2 : ℝ) ^ (x 0 + 1)
    let b : X S → ℝ := fun x ↦ Real.log 10 * (x 0 : ℝ)
    IsPosProbDist p ∧ InL2Vec p (scoreRatio p) ∧
    Integrable (fun x : X S ↦ bMinusExp b 0 x ^ 2) (posProbMeasure p) ∧
    (∫ x : X S, (extZero p (coordMinus 0 (embedX x)) / p x) ^ 2 ∂posProbMeasure p) *
      (∫ x : X S, bMinusExp b 0 x ^ 2 ∂posProbMeasure p) <
      ∫ x : X S, Real.exp (bPlus b 0 x) ∂posProbMeasure p := by
  intro S p b
  exact ceGeom_counterexample (fun _ ↦ rfl) (fun _ ↦ rfl)

private noncomputable def expCompDerivConst (Mη MT α : ℝ) : ℝ :=
  max 1 (|α| * MT * Mη) ^ 3 *
    (∑ m ∈ Finset.range 4, (Fintype.card (OrderedFinpartition m) : ℝ)) *
    Real.exp (|α| * Mη * MT)

private lemma norm_iteratedFDeriv_exp_comp_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {η : E → EuclideanSpace ℝ (Fin k)} {U : Set E} (hU : IsOpen U)
    (hη_cd : ContDiffOn ℝ 3 η U) {Mη : ℝ} (hη_bd : ∀ θ ∈ U, ‖η θ‖ ≤ Mη)
    (hη_deriv : ∀ θ ∈ U, ∀ s : Fin 3, ‖iteratedFDeriv ℝ (s.val + 1) η θ‖ ≤ Mη)
    {v : EuclideanSpace ℝ (Fin k)} {MT α c : ℝ} (hv : ‖v‖ ≤ MT) (hc : 0 ≤ c)
    (s : Fin 3) {θ : E} (hθ : θ ∈ U) :
    ‖iteratedFDeriv ℝ (s.val + 1) (fun ϑ ↦ c * Real.exp (α * ⟪η ϑ, v⟫_ℝ)) θ‖ ≤
      c * expCompDerivConst Mη MT α := by
  have hMη_nn : 0 ≤ Mη := (norm_nonneg _).trans (hη_bd θ hθ)
  have hMT_nn : 0 ≤ MT := (norm_nonneg _).trans hv
  let L : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ := α • (innerSL ℝ v)
  let f : E → ℝ := fun ϑ ↦ L (η ϑ)
  have hf_eq : (fun ϑ ↦ α * ⟪η ϑ, v⟫_ℝ) = f := funext fun ϑ ↦ by
    simp [f, L, smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_comm]
  have h_const : (fun ϑ ↦ c * Real.exp (α * ⟪η ϑ, v⟫_ℝ)) =
      fun ϑ ↦ c • (Real.exp ∘ f) ϑ := funext fun ϑ ↦ by
    rw [congr_fun hf_eq ϑ]; simp [smul_eq_mul]
  have hη_at : ContDiffAt ℝ 3 η θ := hη_cd.contDiffAt (hU.mem_nhds hθ)
  have hf_at : ContDiffAt ℝ 3 f θ := (L.contDiff (n := 3)).contDiffAt.comp θ hη_at
  have hs_le : ((s.val + 1 : ℕ) : WithTop ℕ∞) ≤ 3 := by exact_mod_cast (by omega : s.val + 1 ≤ 3)
  have hcomp_at : ContDiffAt ℝ (s.val + 1) (Real.exp ∘ f) θ :=
    Real.contDiff_exp.contDiffAt.comp θ (hf_at.of_le hs_le)
  rw [h_const, iteratedFDeriv_const_smul_apply' hcomp_at, norm_smul, Real.norm_of_nonneg hc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  have hL_norm : ‖L‖ ≤ |α| * MT := by
    refine (norm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs, innerSL_apply_norm]
    exact mul_le_mul_of_nonneg_left hv (abs_nonneg α)
  have hf_bd : ∀ j, 1 ≤ j → j ≤ s.val + 1 →
      ‖iteratedFDeriv ℝ j f θ‖ ≤ |α| * MT * Mη := fun j hj₁ hj₂ ↦ by
    have hj3 : (j : WithTop ℕ∞) ≤ 3 := by exact_mod_cast (by omega : j ≤ 3)
    have hj_fin : (⟨j - 1, by omega⟩ : Fin 3).val + 1 = j := by simp; omega
    have hηj := hη_deriv θ hθ ⟨j - 1, by omega⟩
    rw [hj_fin] at hηj
    exact (L.norm_iteratedFDeriv_comp_left hη_at hj3).trans
      (mul_le_mul hL_norm hηj (norm_nonneg _) (by positivity))
  have hexp_le : Real.exp (f θ) ≤ Real.exp (|α| * Mη * MT) := Real.exp_le_exp.mpr <| by
    dsimp only [f, L]; rw [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_comm]
    calc α * ⟪η θ, v⟫_ℝ ≤ |α * ⟪η θ, v⟫_ℝ| := le_abs_self _
      _ = |α| * |⟪η θ, v⟫_ℝ| := abs_mul _ _
      _ ≤ |α| * (‖η θ‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      _ ≤ |α| * (Mη * MT) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hη_bd θ hθ) hv (norm_nonneg _) hMη_nn)
            (abs_nonneg _)
      _ = |α| * Mη * MT := by ring
  have hexp_deriv (m : ℕ) : ‖iteratedFDeriv ℝ m Real.exp (f θ)‖ = Real.exp (f θ) := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have h1 := congr_fun (iteratedDeriv_exp_const_mul m 1) (f θ)
    simp only [one_mul, one_pow] at h1
    rw [h1, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (ContDiffAt.norm_iteratedFDeriv_comp_le_sum
    (Real.contDiff_exp.contDiffAt (x := f θ)) (hf_at.of_le hs_le) hf_bd).trans ?_
  have hpow : max 1 (|α| * MT * Mη) ^ (s.val + 1) ≤ max 1 (|α| * MT * Mη) ^ 3 :=
    pow_le_pow_right₀ (le_max_left _ _) (by omega)
  have hcard : (Fintype.card (OrderedFinpartition (s.val + 1)) : ℝ) ≤
      ∑ m ∈ Finset.range 4, (Fintype.card (OrderedFinpartition m) : ℝ) :=
    Finset.single_le_sum (f := fun m ↦ (Fintype.card (OrderedFinpartition m) : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_range.mpr (by omega))
  have hsum : (∑ c : OrderedFinpartition (s.val + 1),
        ‖iteratedFDeriv ℝ c.length Real.exp (f θ)‖) ≤
      (∑ m ∈ Finset.range 4, (Fintype.card (OrderedFinpartition m) : ℝ)) *
        Real.exp (|α| * Mη * MT) := by
    simp_rw [hexp_deriv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul hcard hexp_le (Real.exp_pos _).le (by positivity)
  exact (mul_le_mul hpow hsum (by positivity) (by positivity)).trans_eq
    (by dsimp [expCompDerivConst]; ring)

/-- **Example 1 (`ex:exp_asmp`) on unnormalized exponential families**: under boundedness of
$\eta$ and its derivatives up to order 3 on open `U`, boundedness of `‖T(x) - T(x^{j+})‖`, and
`Integrable (fun x ↦ bMinusExp b j x ^ 2) (posProbMeasure p)`, `expFamilyUnnorm η T b` satisfies
`HasDerivativeAssumption`. -/
theorem expFamilyUnnorm_hasDerivativeAssumption {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : X S → ℝ} (hp : IsPosProbDist p) (hpL2 : InL2Vec p (scoreRatio p))
    (η : E → EuclideanSpace ℝ (Fin k)) (T : X S → EuclideanSpace ℝ (Fin k)) (b : X S → ℝ)
    {U : Set E} (hU : IsOpen U) (hη_cd : ContDiffOn ℝ 3 η U)
    {Mη : ℝ} (hη_bd : ∀ θ ∈ U, ‖η θ‖ ≤ Mη)
    (hη_deriv : ∀ θ ∈ U, ∀ s : Fin 3, ‖iteratedFDeriv ℝ (s.val + 1) η θ‖ ≤ Mη)
    {MT : ℝ} (hT_bd : ∀ j : Fin d, ∀ x : X S, ‖T x - T (coordPlusX j x)‖ ≤ MT)
    (hb_int : ∀ j : Fin d, Integrable (fun x : X S ↦ bMinusExp b j x ^ 2) (posProbMeasure p)) :
    HasDerivativeAssumption p (expFamilyUnnorm η T b) U := by
  have hcd : ∀ x : X S, ContDiffOn ℝ 3 (fun θ ↦ expFamilyUnnorm η T b θ x) U := fun x ↦
    (((((innerSL ℝ (T x)).contDiff (n := 3)).comp_contDiffOn hη_cd).add
      (contDiffOn_const (c := b x))).exp).congr fun θ _ ↦ by
        dsimp only [Function.comp_apply]
        rw [expFamilyUnnorm_apply, innerSL_apply_apply, real_inner_comm]
  have hpos : ∀ x : X S, ∀ θ ∈ U, 0 < expFamilyUnnorm η T b θ x := fun x θ _ ↦ Real.exp_pos _
  refine (hasDerivativeAssumption_iff _ _ _).mpr ⟨hcd, hpos, fun j s ↦ ⟨?_, ?_⟩⟩
  · have hexp_b := (expFamily_exp_bPlus_integrable hp hpL2 b j (hb_int j)).1
    refine ⟨fun x ↦ Real.exp (bPlus b j x) * expCompDerivConst Mη MT 1, hexp_b.mul_const _,
      fun x θ hθ ↦ ?_⟩
    rw [show (fun ϑ ↦ rPlus (expFamilyUnnorm η T b) j x ϑ) =
        fun ϑ ↦ Real.exp (bPlus b j x) * Real.exp (1 * ⟪η ϑ, TPlus T j x⟫_ℝ) from
      funext fun ϑ ↦ by rw [rPlus_expFamilyUnnorm, Real.exp_add, mul_comm, one_mul]]
    exact norm_iteratedFDeriv_exp_comp_le hU hη_cd hη_bd hη_deriv (hT_bd j x)
      (Real.exp_pos _).le s hθ
  · refine ⟨fun x ↦ bMinusExp b j x ^ 2 * expCompDerivConst Mη MT 2,
      (hb_int j).mul_const _, fun x θ hθ ↦ ?_⟩
    by_cases hall : ∀ i, (coordMinus j (embedX x) i).isSome
    · have hTminus_bd : ‖TMinus T j x‖ ≤ MT := by
        let y : X S := fun i ↦ (coordMinus j (embedX x) i).get (hall i)
        have hxy : coordPlusX j y = x := by
          rw [eq_comm, eq_coordPlusX_iff_coordMinus_embedX_eq]; funext i; simp [y, embedX_apply]
        have hTm : TMinus T j x = T y - T (coordPlusX j y) := by simp [TMinus, hall, y, hxy]
        rw [hTm]; exact hT_bd j y
      rw [show (fun ϑ ↦ rMinus (expFamilyUnnorm η T b) j x ϑ ^ 2) =
          fun ϑ ↦ bMinusExp b j x ^ 2 * Real.exp (2 * ⟪η ϑ, TMinus T j x⟫_ℝ) from
        funext fun ϑ ↦ by
          rw [rMinus_expFamilyUnnorm, mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf]
      exact norm_iteratedFDeriv_exp_comp_le hU hη_cd hη_bd hη_deriv hTminus_bd (sq_nonneg _) s hθ
    · have hzero : (fun ϑ ↦ rMinus (expFamilyUnnorm η T b) j x ϑ ^ 2) = fun _ ↦ 0 :=
        funext fun ϑ ↦ by rw [rMinus_expFamilyUnnorm]; simp [bMinusExp, hall]
      rw [hzero, show (iteratedFDeriv ℝ (s.val + 1) (fun _ : E ↦ (0 : ℝ)) θ) = 0 from by
        simp [iteratedFDeriv_const_of_ne (by omega : s.val + 1 ≠ 0) (0 : ℝ)], norm_zero]
      have hb0 : bMinusExp b j x = 0 := by simp [bMinusExp, hall]
      change 0 ≤ bMinusExp b j x ^ 2 * expCompDerivConst Mη MT 2
      rw [hb0]; simp

/-- **Example 1 (`ex:exp_asmp`) on normalized exponential families**: adds only summability and
`ContDiffOn ℝ 3` of `expFamilyPartition` on `U` to obtain `HasDerivativeAssumption` for
`expFamilyPMF η T b`. -/
theorem expFamilyPMF_hasDerivativeAssumption {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : X S → ℝ} (hp : IsPosProbDist p) (hpL2 : InL2Vec p (scoreRatio p))
    (η : E → EuclideanSpace ℝ (Fin k)) (T : X S → EuclideanSpace ℝ (Fin k)) (b : X S → ℝ)
    {U : Set E} (hU : IsOpen U) (hη_cd : ContDiffOn ℝ 3 η U)
    {Mη : ℝ} (hη_bd : ∀ θ ∈ U, ‖η θ‖ ≤ Mη)
    (hη_deriv : ∀ θ ∈ U, ∀ s : Fin 3, ‖iteratedFDeriv ℝ (s.val + 1) η θ‖ ≤ Mη)
    {MT : ℝ} (hT_bd : ∀ j : Fin d, ∀ x : X S, ‖T x - T (coordPlusX j x)‖ ≤ MT)
    (hb_int : ∀ j : Fin d, Integrable (fun x : X S ↦ bMinusExp b j x ^ 2) (posProbMeasure p))
    (hZ_sum : ∀ θ ∈ U, Summable (expFamilyUnnorm η T b θ))
    (hZ_cd : ContDiffOn ℝ 3 (expFamilyPartition η T b) U) :
    HasDerivativeAssumption p (expFamilyPMF η T b) U := by
  have : Nonempty (X S) := hp.nonempty
  obtain ⟨hUn_cd, hUn_pos, hUn_bd⟩ := (hasDerivativeAssumption_iff _ _ _).mp
    (expFamilyUnnorm_hasDerivativeAssumption hp hpL2 η T b hU hη_cd hη_bd hη_deriv hT_bd hb_int)
  have hZ_pos : ∀ θ ∈ U, 0 < expFamilyPartition η T b θ :=
    fun θ hθ ↦ expFamilyPartition_pos (hZ_sum θ hθ)
  refine (hasDerivativeAssumption_iff _ _ _).mpr ⟨fun x ↦
    (hUn_cd x).div hZ_cd (fun θ hθ ↦ (hZ_pos θ hθ).ne'),
    fun x θ hθ ↦ div_pos (hUn_pos x θ hθ) (hZ_pos θ hθ), fun j s ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨M1, hM1_int, hM1_bd⟩ := (hUn_bd j s).1
    refine ⟨M1, hM1_int, fun x θ hθ ↦ ?_⟩
    have hev : (fun ϑ ↦ rPlus (expFamilyPMF η T b) j x ϑ) =ᶠ[𝓝 θ]
        fun ϑ ↦ rPlus (expFamilyUnnorm η T b) j x ϑ :=
      Filter.eventually_of_mem (hU.mem_nhds hθ) fun ϑ hϑ ↦
        rPlus_div (expFamilyUnnorm η T b) (expFamilyPartition η T b) j x (hZ_pos ϑ hϑ).ne'
    rw [(hev.iteratedFDeriv ℝ (s.val + 1)).eq_of_nhds]
    exact hM1_bd x θ hθ
  · obtain ⟨M2, hM2_int, hM2_bd⟩ := (hUn_bd j s).2
    refine ⟨M2, hM2_int, fun x θ hθ ↦ ?_⟩
    have hev : (fun ϑ ↦ rMinus (expFamilyPMF η T b) j x ϑ ^ 2) =ᶠ[𝓝 θ]
        fun ϑ ↦ rMinus (expFamilyUnnorm η T b) j x ϑ ^ 2 :=
      Filter.eventually_of_mem (hU.mem_nhds hθ) fun ϑ hϑ ↦ by
        rw [expFamilyPMF_def]
        exact congrArg (· ^ 2)
          (rMinus_div (expFamilyUnnorm η T b) (expFamilyPartition η T b) j x (hZ_pos ϑ hϑ).ne')
    rw [(hev.iteratedFDeriv ℝ (s.val + 1)).eq_of_nhds]
    exact hM2_bd x θ hθ

omit [Countable (X S)] in
/-- **Finite-domain specialization of `ex:exp_asmp` (`main_text.tex:284`)**: when `X S` is
finite, hypotheses (ii) and (iii) as well as partition smoothness hold automatically, leaving only
bounds on $\eta$ and its derivatives on open `U`. -/
theorem expFamilyPMF_hasDerivativeAssumption_of_finite [Finite (X S)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : X S → ℝ} (hp : IsPosProbDist p)
    (η : E → EuclideanSpace ℝ (Fin k)) (T : X S → EuclideanSpace ℝ (Fin k)) (b : X S → ℝ)
    {U : Set E} (hU : IsOpen U) (hη_cd : ContDiffOn ℝ 3 η U)
    {Mη : ℝ} (hη_bd : ∀ θ ∈ U, ‖η θ‖ ≤ Mη)
    (hη_deriv : ∀ θ ∈ U, ∀ s : Fin 3, ‖iteratedFDeriv ℝ (s.val + 1) η θ‖ ≤ Mη) :
    HasDerivativeAssumption p (expFamilyPMF η T b) U := by
  let _ := Fintype.ofFinite (X S)
  have hpL2 : InL2Vec p (scoreRatio p) := (inL2Vec_iff _ _).mpr fun _ ↦ (hasSum_fintype _).summable
  let MT : ℝ := 2 * Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr hp.nonempty) fun x : X S ↦ ‖T x‖
  have hT_bd : ∀ j : Fin d, ∀ x : X S, ‖T x - T (coordPlusX j x)‖ ≤ MT := fun j x ↦ by
    have hx : ‖T x‖ ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hp.nonempty)
        fun y : X S ↦ ‖T y‖ := Finset.le_sup' (f := fun y : X S ↦ ‖T y‖) (Finset.mem_univ x)
    have hxp : ‖T (coordPlusX j x)‖ ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hp.nonempty)
        fun y : X S ↦ ‖T y‖ :=
      Finset.le_sup' (f := fun y : X S ↦ ‖T y‖) (Finset.mem_univ (coordPlusX j x))
    calc ‖T x - T (coordPlusX j x)‖ ≤ ‖T x‖ + ‖T (coordPlusX j x)‖ := norm_sub_le _ _
      _ ≤ MT := by dsimp only [MT]; linarith
  have hb_int : ∀ j : Fin d, Integrable (fun x : X S ↦ bMinusExp b j x ^ 2) (posProbMeasure p) :=
    fun j ↦ (integrable_posProbMeasure_iff hp.nonneg).mpr (hasSum_fintype _).summable
  have hZ_cd : ContDiffOn ℝ 3 (expFamilyPartition η T b) U := by
    have hsum_eq : expFamilyPartition η T b = fun θ ↦ ∑ x : X S, expFamilyUnnorm η T b θ x :=
      funext fun θ ↦ tsum_fintype _
    rw [hsum_eq]
    exact ContDiffOn.sum fun x _ ↦
      (((((innerSL ℝ (T x)).contDiff (n := 3)).comp_contDiffOn hη_cd).add
        (contDiffOn_const (c := b x))).exp).congr fun θ _ ↦ by
          dsimp only [Function.comp_apply]
          rw [expFamilyUnnorm_apply, innerSL_apply_apply, real_inner_comm]
  exact expFamilyPMF_hasDerivativeAssumption hp hpL2 η T b hU hη_cd hη_bd hη_deriv hT_bd hb_int
    (fun _ _ ↦ (hasSum_fintype _).summable) hZ_cd

end ExpFamilyAppendixE1

end Papers.arxiv_2206_08420
