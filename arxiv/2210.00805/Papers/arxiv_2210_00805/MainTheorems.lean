module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Karner, Vladimir Kazeev, Philipp
   Christian Petersen, "Limitations of neural network training due to numerical instability of
   backpropagation", arXiv:2210.00805 (v4), https://arxiv.org/abs/2210.00805. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.AffinePieces
public import Papers.arxiv_2210_00805.GradientDescent
public import Papers.arxiv_2210_00805.PieceMeasurability
public import Papers.arxiv_2210_00805.FullNetwork
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import all Papers.arxiv_2210_00805.GradientDescent
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full-Iteration Affine-Piece Bounds and Assumption A Justification

Formalization under standard Lean axioms (`arXiv:2210.00805v4`) of:
1. Euclidean domain and line-segment transport (`transportEuclid`, `transportDom`,
   `transportLineSegment`) along propositional dimension equalities `d₁ = d₂`.
2. Repaired Theorem 3.6 (`thm_numberofpiecesinfulliteration_repaired`, `theory.tex:107–122`) for
the `(n + 1)`-th iterate
   `gdTrainSeq ... (n + 1)` (`n ≥ 1`) of perturbed gradient descent, together with
   differentiability and square-loss specializations
   (`thm_numberofpiecesinfulliteration_of_differentiable`,
   `thm_numberofpiecesinfulliteration_squareLoss`).
3. Section 4 theoretical justification of Assumption A (`numExps.tex:70–80`): the `1 / q`-power
   sum inequality (`rpow_sum_div_le_sum_rpow`) and Lebesgue integrability and exact integral
   evaluation of `x ^ (-1 / q + α - 1)` on `(0, c)` (`integrableOn_rpow_assumptionA`).

## Formalization notes

- In Theorem 3.6 (`\label{thm:numberofpiecesinfulliteration}`, `theory.tex:107–122`), the literal
  statement for the `n`-th iterate `Φ̂^{ε, n}` fails at the deterministic initialization `n = 1`
  (counterexample in `Errata.lean` via `erratum_thm_full_iteration_index_false`); the sharp
  repair established here holds for the updated iterate `Φ̂^{ε, n + 1}` (`gdTrainSeq ... (n + 1)`)
  for every `n ≥ 1`.
-/

public section

namespace Papers.arxiv_2210_00805

open NeuralNetwork MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

/-! ### 1. Domain and Line-Segment Transport Along Dimension Equalities -/

section DimensionTransport

/-- Transport a point in `EuclideanSpace ℝ (Fin d₁)` along a dimension equality `h : d₁ = d₂`. -/
def transportEuclid {d₁ d₂ : ℕ} (h : d₁ = d₂) (x : EuclideanSpace ℝ (Fin d₁)) :
    EuclideanSpace ℝ (Fin d₂) :=
  WithLp.toLp 2 (castVec h.symm x.ofLp)

lemma transportEuclid_def {d₁ d₂ : ℕ} (h : d₁ = d₂) (x : EuclideanSpace ℝ (Fin d₁)) :
    transportEuclid h x = WithLp.toLp 2 (castVec h.symm x.ofLp) := by
  unfold transportEuclid; rfl

@[simp]
lemma transportEuclid_rfl {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    transportEuclid rfl x = x := by
  rw [transportEuclid_def, castVec_rfl, WithLp.toLp_ofLp]

@[simp]
lemma ofLp_transportEuclid {d₁ d₂ : ℕ} (h : d₁ = d₂) (x : EuclideanSpace ℝ (Fin d₁)) :
    (transportEuclid h x).ofLp = castVec h.symm x.ofLp := by
  rw [transportEuclid_def]

@[simp]
lemma norm_transportEuclid {d₁ d₂ : ℕ} (h : d₁ = d₂) (x : EuclideanSpace ℝ (Fin d₁)) :
    ‖transportEuclid h x‖ = ‖x‖ := by
  subst h
  rw [transportEuclid_rfl]

@[simp]
lemma dist_transportEuclid {d₁ d₂ : ℕ} (h : d₁ = d₂) (x y : EuclideanSpace ℝ (Fin d₁)) :
    dist (transportEuclid h x) (transportEuclid h y) = dist x y := by
  subst h
  rw [transportEuclid_rfl, transportEuclid_rfl]

@[simp]
lemma transportEuclid_symm_apply {d₁ d₂ : ℕ} (h : d₁ = d₂) (x : EuclideanSpace ℝ (Fin d₁)) :
    transportEuclid h.symm (transportEuclid h x) = x := by
  subst h
  rw [transportEuclid_rfl, transportEuclid_rfl]

/-- Transport a domain `Dom ⊆ EuclideanSpace ℝ (Fin d₁)` along `h : d₁ = d₂`. -/
def transportDom {d₁ d₂ : ℕ} (h : d₁ = d₂) (Dom : Set (EuclideanSpace ℝ (Fin d₁))) :
    Set (EuclideanSpace ℝ (Fin d₂)) :=
  transportEuclid h.symm ⁻¹' Dom

lemma transportDom_def {d₁ d₂ : ℕ} (h : d₁ = d₂) (Dom : Set (EuclideanSpace ℝ (Fin d₁))) :
    transportDom h Dom = transportEuclid h.symm ⁻¹' Dom := by
  unfold transportDom; rfl

@[simp]
lemma mem_transportDom_iff {d₁ d₂ : ℕ} (h : d₁ = d₂)
    (Dom : Set (EuclideanSpace ℝ (Fin d₁))) (x : EuclideanSpace ℝ (Fin d₂)) :
    x ∈ transportDom h Dom ↔ transportEuclid h.symm x ∈ Dom := by
  rw [transportDom_def, Set.mem_preimage]

/-- Transport a `LineSegment d₁` along a dimension equality `h : d₁ = d₂`. -/
def transportLineSegment {d₁ d₂ : ℕ} (h : d₁ = d₂) (γ : LineSegment d₁) : LineSegment d₂ where
  base := transportEuclid h γ.base
  dir := transportEuclid h γ.dir
  len := γ.len
  dir_norm := by rw [norm_transportEuclid, γ.dir_norm]
  len_pos := γ.len_pos

lemma transportLineSegment_def {d₁ d₂ : ℕ} (h : d₁ = d₂) (γ : LineSegment d₁) :
    transportLineSegment h γ =
      { base := transportEuclid h γ.base
        dir := transportEuclid h γ.dir
        len := γ.len
        dir_norm := by rw [norm_transportEuclid, γ.dir_norm]
        len_pos := γ.len_pos } := by
  unfold transportLineSegment; rfl

@[simp]
lemma len_transportLineSegment {d₁ d₂ : ℕ} (h : d₁ = d₂) (γ : LineSegment d₁) :
    (transportLineSegment h γ).len = γ.len := by
  rw [transportLineSegment_def]

@[simp]
lemma eval_transportLineSegment {d₁ d₂ : ℕ} (h : d₁ = d₂) (γ : LineSegment d₁) (t : ℝ) :
    (transportLineSegment h γ).eval t = transportEuclid h (γ.eval t) := by
  subst h
  ext i
  simp [transportLineSegment_def, LineSegment.eval_def]

/-- Transporting a line segment contained in `Dom` yields a segment contained in
`transportDom h Dom`. -/
theorem set_transportLineSegment_subset {d₁ d₂ : ℕ} (h : d₁ = d₂)
    {γ : LineSegment d₁} {Dom : Set (EuclideanSpace ℝ (Fin d₁))} (hγ : γ.set ⊆ Dom) :
    (transportLineSegment h γ).set ⊆ transportDom h Dom := by
  rintro y ⟨t, ht, rfl⟩
  rw [mem_transportDom_iff, eval_transportLineSegment, transportEuclid_symm_apply]
  exact hγ ⟨t, ht, rfl⟩

/-- Coordinate-space affine parametrization of `transportLineSegment h γ` equals `castVec h.symm`
composed with `γ.coordAffineMap`. -/
theorem coordAffineMap_transportLineSegment {d₁ d₂ : ℕ} (h : d₁ = d₂)
    (γ : LineSegment d₁) (t : ℝ) :
    (transportLineSegment h γ).coordAffineMap t = castVec h.symm (γ.coordAffineMap t) := by
  rw [LineSegment.coordAffineMap_apply, eval_transportLineSegment, ofLp_transportEuclid,
    LineSegment.coordAffineMap_apply]

end DimensionTransport

/-! ### 2. Repaired Theorem 3.6 -/

section FullIterationTheorem

private def splitFullAtInv (Φ : ANN) (n : ℕ)
    (p : ((k : {k : ℕ // k ≠ n}) → StepSampleSpace Φ) × StepSampleSpace Φ) (k : ℕ) :
    StepSampleSpace Φ :=
  if hk : k = n then p.2 else p.1 ⟨k, hk⟩

private def splitFullAt (Φ : ANN) (n : ℕ) :
    FullSampleSpace Φ ≃ᵐ ((k : {k : ℕ // k ≠ n}) → StepSampleSpace Φ) × StepSampleSpace Φ where
  toFun ω := (({k : ℕ | k ≠ n}).domRestrict ω, ω n)
  invFun := splitFullAtInv Φ n
  left_inv ω := by
    refine funext fun k ↦ ?_
    dsimp only [splitFullAtInv]
    split_ifs with hk
    · subst hk; rfl
    · rfl
  right_inv p := by
    refine Prod.ext (funext fun k ↦ ?_) ?_
    · change splitFullAtInv Φ n p k.1 = p.1 k
      exact dite_eq_right fun hk ↦ False.elim (k.2 hk)
    · change splitFullAtInv Φ n p n = p.2
      exact dite_eq_left rfl
  measurable_toFun :=
    (Measurable.of_eval fun k ↦ measurable_pi_apply k.1).prodMk (measurable_pi_apply n)
  measurable_invFun :=
    Measurable.of_eval fun k ↦ by
      by_cases hk : k = n
      · have heq : (fun p : ({k : ℕ // k ≠ n} → StepSampleSpace Φ) × StepSampleSpace Φ ↦
            splitFullAtInv Φ n p k) = Prod.snd :=
          funext fun p ↦ dite_eq_left hk
        change Measurable (fun p ↦ splitFullAtInv Φ n p k)
        rw [heq]
        exact measurable_snd
      · have heq : (fun p : ({k : ℕ // k ≠ n} → StepSampleSpace Φ) × StepSampleSpace Φ ↦
            splitFullAtInv Φ n p k) =
            (fun f : {k : ℕ // k ≠ n} → StepSampleSpace Φ ↦ f ⟨k, hk⟩) ∘ Prod.fst :=
          funext fun p ↦ dite_eq_right fun h ↦ False.elim (hk h)
        change Measurable (fun p ↦ splitFullAtInv Φ n p k)
        rw [heq]
        exact (measurable_pi_apply (⟨k, hk⟩ : {k : ℕ // k ≠ n})).comp measurable_fst

private lemma splitFullAt_symm_self (Φ : ANN) (n : ℕ)
    (r : (k : {k : ℕ // k ≠ n}) → StepSampleSpace Φ) (θ : StepSampleSpace Φ) :
    ((splitFullAt Φ n).symm (r, θ)) n = θ :=
  dite_eq_left rfl

private lemma splitFullAt_symm_of_ne (Φ : ANN) (n : ℕ)
    (r : (k : {k : ℕ // k ≠ n}) → StepSampleSpace Φ) (θ : StepSampleSpace Φ)
    {m : ℕ} (hm : m ≠ n) :
    ((splitFullAt Φ n).symm (r, θ)) m = r ⟨m, hm⟩ :=
  dite_eq_right fun h ↦ False.elim (hm h)

private lemma measurePreserving_splitFullAt (Φ : ANN) (n : ℕ) :
    MeasurePreserving (splitFullAt Φ n) (fullMeasure Φ)
      (((fullMeasure Φ).map ({k : ℕ | k ≠ n}).domRestrict).prod (stepMeasure Φ)) := by
  let I : Set ℕ := {k : ℕ | k ≠ n}
  let J : Set ℕ := {n}
  have hdisj : Disjoint I J := Set.disjoint_iff.mpr fun k ⟨hkI, hkJ⟩ ↦ hkI hkJ
  have hindep1 := (iIndepFun_fullMeasure Φ).indepFun_set I J hdisj fun _ ↦ measurable_pi_apply _
  have hindep2 : IndepFun I.domRestrict (fun ω : FullSampleSpace Φ ↦ ω n) (fullMeasure Φ) :=
    hindep1.comp measurable_id (measurable_pi_apply (⟨n, rfl⟩ : J))
  have hf_meas : Measurable (I.domRestrict : FullSampleSpace Φ → (k : I) → StepSampleSpace Φ) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply k.1
  have hg_meas : Measurable (fun ω : FullSampleSpace Φ ↦ ω n) := measurable_pi_apply n
  have hmap :=
    (indepFun_iff_map_prod_eq_prod_map_map hf_meas.aemeasurable hg_meas.aemeasurable).mp hindep2
  have heval : (fullMeasure Φ).map (fun ω : FullSampleSpace Φ ↦ ω n) = stepMeasure Φ :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ stepMeasure Φ) n
  rw [heval] at hmap
  exact ⟨(splitFullAt Φ n).measurable, hmap⟩

private lemma gdUpdateStep_congr_prev {Ψ₁ Ψ₂ : ANN} (hΨ : Ψ₁ = Ψ₂)
    (ell : ℝ → ℝ → ℝ) {M d L : ℕ} (X : Fin M → Fin d → ℝ) (Y : Fin M → ℝ) (lam : ℝ)
    (eps : Fin L → ℝ) {dims : ℕ → ℕ}
    (θb₁ θw₁ θb₂ θw₂ : ∀ l : Fin L, Fin (dims (l + 1)) → ℝ)
    (hb : θb₁ = θb₂) (hw : θw₁ = θw₂)
    (hin₁ : Ψ₁.inDim = d) (hlen₁ : Ψ₁.length = L) (hdim₁ : ∀ k, Ψ₁.dimAt k = dims k)
    (hin₂ : Ψ₂.inDim = d) (hlen₂ : Ψ₂.length = L) (hdim₂ : ∀ k, Ψ₂.dimAt k = dims k) :
    gdUpdateStep Ψ₁ ell (fun i ↦ castVec hin₁ (X i)) Y lam
      (fun l ↦ eps ⟨l.1, hlen₁ ▸ l.2⟩)
      (fun l k ↦ θb₁ ⟨l.1, hlen₁ ▸ l.2⟩ (k.cast (hdim₁ (l.1 + 1))))
      (fun l k ↦ θw₁ ⟨l.1, hlen₁ ▸ l.2⟩ (k.cast (hdim₁ (l.1 + 1)))) =
    gdUpdateStep Ψ₂ ell (fun i ↦ castVec hin₂ (X i)) Y lam
      (fun l ↦ eps ⟨l.1, hlen₂ ▸ l.2⟩)
      (fun l k ↦ θb₂ ⟨l.1, hlen₂ ▸ l.2⟩ (k.cast (hdim₂ (l.1 + 1))))
      (fun l k ↦ θw₂ ⟨l.1, hlen₂ ▸ l.2⟩ (k.cast (hdim₂ (l.1 + 1)))) := by
  subst hΨ
  subst hb
  subst hw
  rfl

private lemma gdTrainSeq_prefix_eq (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lamSeq : ℕ → ℝ)
    (eps : Fin Φ.length → ℝ)
    (θb₁ θw₁ θb₂ θw₂ : ℕ → ∀ l : Fin Φ.length, Fin (Φ.dimAt (l + 1)) → ℝ) :
    ∀ n : ℕ,
      (∀ m : ℕ, 1 ≤ m → m < n → θb₁ m = θb₂ m ∧ θw₁ m = θw₂ m) →
      gdTrainSeq Φ ell X Y lamSeq eps θb₁ θw₁ n =
        gdTrainSeq Φ ell X Y lamSeq eps θb₂ θw₂ n
  | 0, _ => by rw [gdTrainSeq_zero, gdTrainSeq_zero]
  | 1, _ => by rw [gdTrainSeq_one, gdTrainSeq_one]
  | m + 2, h => by
    have hprev := gdTrainSeq_prefix_eq Φ ell X Y lamSeq eps θb₁ θw₁ θb₂ θw₂ (m + 1)
      fun k hk1 hk2 ↦ h k hk1 (by omega)
    obtain ⟨hb, hw⟩ := h (m + 1) (by omega) (by omega)
    rw [gdTrainSeq_succ_of_one_le Φ ell X Y lamSeq eps θb₁ θw₁ (by omega),
      gdTrainSeq_succ_of_one_le Φ ell X Y lamSeq eps θb₂ θw₂ (by omega)]
    exact gdUpdateStep_congr_prev hprev ell X Y (lamSeq (m + 1)) eps
      (θb₁ (m + 1)) (θw₁ (m + 1)) (θb₂ (m + 1)) (θw₂ (m + 1)) hb hw
      (inDim_gdTrainSeq Φ ell X Y lamSeq eps θb₁ θw₁ (m + 1))
      (length_gdTrainSeq Φ ell X Y lamSeq eps θb₁ θw₁ (m + 1))
      (dimAt_gdTrainSeq Φ ell X Y lamSeq eps θb₁ θw₁ (m + 1))
      (inDim_gdTrainSeq Φ ell X Y lamSeq eps θb₂ θw₂ (m + 1))
      (length_gdTrainSeq Φ ell X Y lamSeq eps θb₂ θw₂ (m + 1))
      (dimAt_gdTrainSeq Φ ell X Y lamSeq eps θb₂ θw₂ (m + 1))

private def stepNoiseIdxEquiv {Ψ Φ : ANN} (h : Ψ.dims = Φ.dims) :
    StepNoiseIdx Ψ ≃ StepNoiseIdx Φ :=
  Equiv.sigmaCongr (finCongr (ANN.length_eq_of_dims_eq h)) fun l ↦
    Equiv.prodCongr (Equiv.refl Bool) (finCongr (ANN.dimAt_eq_of_dims_eq h (l.1 + 1)))

private def stepSpaceEquiv {Ψ Φ : ANN} (h : Ψ.dims = Φ.dims) :
    StepSampleSpace Ψ ≃ᵐ StepSampleSpace Φ :=
  MeasurableEquiv.piCongrLeft (fun _ : StepNoiseIdx Φ ↦ ℝ) (stepNoiseIdxEquiv h)

private lemma measurePreserving_stepSpaceEquiv {Ψ Φ : ANN} (h : Ψ.dims = Φ.dims) :
    MeasurePreserving (stepSpaceEquiv h) (stepMeasure Ψ) (stepMeasure Φ) := by
  have hprob : IsProbabilityMeasure (uniformMeasure (-1 / 2) (1 / 2)) :=
    isProbabilityMeasure_uniformMeasure (by norm_num)
  exact ⟨(stepSpaceEquiv h).measurable, Measure.pi_map_piCongrLeft (stepNoiseIdxEquiv h)
    (fun _ : StepNoiseIdx Φ ↦ uniformMeasure (-1 / 2) (1 / 2))⟩

private lemma stepBiasNoise_stepSpaceEquiv {Ψ Φ : ANN} (h : Ψ.dims = Φ.dims)
    (ω : StepSampleSpace Ψ) (l : Fin Ψ.length) (k : Fin (Ψ.dimAt (l + 1))) :
    stepBiasNoise (stepSpaceEquiv h ω)
      ⟨l.1, (ANN.length_eq_of_dims_eq h) ▸ l.2⟩
      (k.cast (ANN.dimAt_eq_of_dims_eq h (l.1 + 1))) =
      stepBiasNoise ω l k := by
  rw [stepBiasNoise_def, stepBiasNoise_def]
  change (MeasurableEquiv.piCongrLeft (fun _ : StepNoiseIdx Φ ↦ ℝ) (stepNoiseIdxEquiv h) ω)
    ((stepNoiseIdxEquiv h) ⟨l, (false, k)⟩) = ω ⟨l, (false, k)⟩
  exact Equiv.piCongrLeft_apply_apply (fun _ : StepNoiseIdx Φ ↦ ℝ) (stepNoiseIdxEquiv h) ω
    ⟨l, (false, k)⟩

private lemma stepWeightNoise_stepSpaceEquiv {Ψ Φ : ANN} (h : Ψ.dims = Φ.dims)
    (ω : StepSampleSpace Ψ) (l : Fin Ψ.length) (k : Fin (Ψ.dimAt (l + 1))) :
    stepWeightNoise (stepSpaceEquiv h ω)
      ⟨l.1, (ANN.length_eq_of_dims_eq h) ▸ l.2⟩
      (k.cast (ANN.dimAt_eq_of_dims_eq h (l.1 + 1))) =
      stepWeightNoise ω l k := by
  rw [stepWeightNoise_def, stepWeightNoise_def]
  change (MeasurableEquiv.piCongrLeft (fun _ : StepNoiseIdx Φ ↦ ℝ) (stepNoiseIdxEquiv h) ω)
    ((stepNoiseIdxEquiv h) ⟨l, (true, k)⟩) = ω ⟨l, (true, k)⟩
  exact Equiv.piCongrLeft_apply_apply (fun _ : StepNoiseIdx Φ ↦ ℝ) (stepNoiseIdxEquiv h) ω
    ⟨l, (true, k)⟩

private lemma assumptionA_of_ann_eq {Φ Ψ₀ Ψ : ANN} (hΨ : Ψ = Ψ₀)
    (ell : ℝ → ℝ → ℝ) {M : ℕ} (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ)
    (lam : ℝ) (eps : Fin Φ.length → ℝ) (Dom : Set (EuclideanSpace ℝ (Fin Φ.inDim)))
    (ν c₀ : ℝ) (ωStep : StepSampleSpace Φ)
    (hin : Ψ.inDim = Φ.inDim) (hlen : Ψ.length = Φ.length) (hdim : ∀ k, Ψ.dimAt k = Φ.dimAt k)
    (hin₀ : Ψ₀.inDim = Φ.inDim) (hlen₀ : Ψ₀.length = Φ.length)
    (hdim₀ : ∀ k, Ψ₀.dimAt k = Φ.dimAt k)
    (h : AssumptionA Ψ ell (fun i ↦ castVec hin (X i)) Y lam
      (fun l ↦ eps ⟨l.1, hlen ▸ l.2⟩) (transportDom hin.symm Dom) ν c₀
      (fun l k ↦ stepBiasNoise ωStep ⟨l.1, hlen ▸ l.2⟩ (k.cast (hdim (l.1 + 1))))
      (fun l k ↦ stepWeightNoise ωStep ⟨l.1, hlen ▸ l.2⟩ (k.cast (hdim (l.1 + 1))))) :
    AssumptionA Ψ₀ ell (fun i ↦ castVec hin₀ (X i)) Y lam
      (fun l ↦ eps ⟨l.1, hlen₀ ▸ l.2⟩) (transportDom hin₀.symm Dom) ν c₀
      (fun l k ↦ stepBiasNoise ωStep ⟨l.1, hlen₀ ▸ l.2⟩ (k.cast (hdim₀ (l.1 + 1))))
      (fun l k ↦ stepWeightNoise ωStep ⟨l.1, hlen₀ ▸ l.2⟩ (k.cast (hdim₀ (l.1 + 1)))) := by
  subst hΨ
  exact h

private lemma assumptionB_of_ann_eq {Φ Ψ₀ Ψ : ANN} (hΨ : Ψ = Ψ₀)
    (ell : ℝ → ℝ → ℝ) {M : ℕ} (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ)
    (lam : ℝ) (eps : Fin Φ.length → ℝ) (Dom : Set (EuclideanSpace ℝ (Fin Φ.inDim)))
    (ωStep : StepSampleSpace Φ)
    (hin : Ψ.inDim = Φ.inDim) (hlen : Ψ.length = Φ.length) (hdim : ∀ k, Ψ.dimAt k = Φ.dimAt k)
    (hin₀ : Ψ₀.inDim = Φ.inDim) (hlen₀ : Ψ₀.length = Φ.length)
    (hdim₀ : ∀ k, Ψ₀.dimAt k = Φ.dimAt k)
    (h : AssumptionB Ψ ell (fun i ↦ castVec hin (X i)) Y lam
      (fun l ↦ eps ⟨l.1, hlen ▸ l.2⟩) (transportDom hin.symm Dom)
      (fun l k ↦ stepBiasNoise ωStep ⟨l.1, hlen ▸ l.2⟩ (k.cast (hdim (l.1 + 1))))
      (fun l k ↦ stepWeightNoise ωStep ⟨l.1, hlen ▸ l.2⟩ (k.cast (hdim (l.1 + 1))))) :
    AssumptionB Ψ₀ ell (fun i ↦ castVec hin₀ (X i)) Y lam
      (fun l ↦ eps ⟨l.1, hlen₀ ▸ l.2⟩) (transportDom hin₀.symm Dom)
      (fun l k ↦ stepBiasNoise ωStep ⟨l.1, hlen₀ ▸ l.2⟩ (k.cast (hdim₀ (l.1 + 1))))
      (fun l k ↦ stepWeightNoise ωStep ⟨l.1, hlen₀ ▸ l.2⟩ (k.cast (hdim₀ (l.1 + 1)))) := by
  subst hΨ
  exact h

private lemma minPrefixEpsInv_congr_length {L₁ L₂ : ℕ} (hL : L₁ = L₂)
    (eps : Fin L₂ → ℝ) (j' : ℕ) :
    minPrefixEpsInv (fun l : Fin L₁ ↦ eps ⟨l.1, hL ▸ l.2⟩) j' = minPrefixEpsInv eps j' := by
  subst hL
  rfl

private lemma goldenBound_congr {Φ Ψ : ANN} (hdims : Ψ.dims = Φ.dims)
    (γ : LineSegment Φ.inDim) (lam : ℝ) (eps : Fin Φ.length → ℝ) (ν c₀ : ℝ) :
    goldenBound Ψ (transportLineSegment (ANN.inDim_eq_of_dims_eq hdims).symm γ) lam
      (fun l ↦ eps ⟨l.1, (ANN.length_eq_of_dims_eq hdims) ▸ l.2⟩) ν c₀ =
      goldenBound Φ γ lam eps ν c₀ := by
  rw [goldenBound_def, goldenBound_def]
  have hlen : Ψ.length = Φ.length := ANN.length_eq_of_dims_eq hdims
  have hin : Ψ.inDim = Φ.inDim := ANN.inDim_eq_of_dims_eq hdims
  have hmin : ∀ j' : ℕ,
      minPrefixEpsInv (fun l : Fin Ψ.length ↦ eps ⟨l.1, hlen ▸ l.2⟩) j' =
        minPrefixEpsInv eps j' :=
    minPrefixEpsInv_congr_length hlen eps
  have hs : Finset.Icc 1 Ψ.length = Finset.Icc 1 Φ.length := by rw [hlen]
  have hf : (fun j' : ℕ ↦
      (1 + (2 * c₀ / lam) * (transportLineSegment hin.symm γ).len * (j' : ℝ) *
        minPrefixEpsInv (fun l : Fin Ψ.length ↦ eps ⟨l.1, hlen ▸ l.2⟩) j' *
        (Ψ.dims.sum : ℝ) ^ ν * Real.log (Ψ.dims.sum : ℝ)) *
      (2 * (Ψ.dims.sum : ℝ)) ^ (Ψ.length - j')) =
      (fun j' : ℕ ↦
        (1 + (2 * c₀ / lam) * γ.len * (j' : ℝ) * minPrefixEpsInv eps j' *
          (Φ.dims.sum : ℝ) ^ ν * Real.log (Φ.dims.sum : ℝ)) *
        (2 * (Φ.dims.sum : ℝ)) ^ (Φ.length - j')) := by
    ext j'
    rw [len_transportLineSegment, hmin j', hdims, hlen]
  change (Finset.Icc 1 Ψ.length).inf' _ _ = (Finset.Icc 1 Φ.length).inf' _ _
  rw [hf]
  generalize_proofs hp1 hp2
  revert hp1 hp2
  rw [hs]
  intro _ _
  rfl

private lemma affinePieceCount_gdUpdateStep_transport {Φ Ψ₀ Ψ₁ Ψ₂ : ANN}
    (hΨ : Ψ₁ = Ψ₂) (hin₀ : Ψ₀.inDim = Φ.inDim)
    (hin₁ : Ψ₁.inDim = Φ.inDim) (hin₂ : Ψ₂.inDim = Ψ₀.inDim)
    (γ : LineSegment Φ.inDim) :
    affinePieceCount
      (Ψ₁.realize relu ∘ castVec hin₁ ∘ γ.coordAffineMap) (Set.Icc 0 γ.len) =
    affinePieceCount
      (Ψ₂.realize relu ∘ castVec hin₂ ∘ (transportLineSegment hin₀.symm γ).coordAffineMap)
      (Set.Icc 0 (transportLineSegment hin₀.symm γ).len) := by
  subst hΨ
  rw [len_transportLineSegment]
  have hfn : (Ψ₁.realize relu ∘ castVec hin₁ ∘ γ.coordAffineMap) =
      (Ψ₁.realize relu ∘ castVec hin₂ ∘ (transportLineSegment hin₀.symm γ).coordAffineMap) := by
    ext t i
    change Ψ₁.realize relu (castVec hin₁ (γ.coordAffineMap t)) i =
      Ψ₁.realize relu (castVec hin₂ ((transportLineSegment hin₀.symm γ).coordAffineMap t)) i
    rw [coordAffineMap_transportLineSegment, castVec_castVec]
  rw [hfn]

/-- Repaired Theorem 3.6 (`\label{thm:numberofpiecesinfulliteration}`, `theory.tex:107–122`):
for every `n ≥ 1`, if the `n`-th iterate `Ψ = gdTrainSeq ... n` satisfies Assumptions A and B
almost surely under `fullMeasure Φ` at step `n`, then the updated network `gdTrainSeq ... (n + 1)`
exceeds `2 * goldenBound Φ γ (lamSeq n) eps ν (c₀Seq n)` affine pieces along `γ` with probability
at most `1 / 2`. -/
theorem thm_numberofpiecesinfulliteration_repaired
    (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lamSeq : ℕ → ℝ)
    (eps : Fin Φ.length → ℝ) (Dom : Set (EuclideanSpace ℝ (Fin Φ.inDim)))
    (ν : ℝ) (c₀Seq : ℕ → ℝ) (γ : LineSegment Φ.inDim)
    (hpos : Φ.HasPosDims) (hout : Φ.outDim = 1)
    (hEll : ∀ i : Fin M, Measurable (deriv (ell (Y i))))
    (hν : 0 < ν) (heps : ∀ l : Fin Φ.length, 0 < eps l) (hγ : γ.set ⊆ Dom)
    (n : ℕ) (hn : 1 ≤ n) (hlam : 0 < lamSeq n) (hc₀ : 0 < c₀Seq n)
    (hA : ∀ᵐ ω : FullSampleSpace Φ ∂(fullMeasure Φ),
      let Ψ := gdTrainSeq Φ ell X Y lamSeq eps
        (fun m ↦ stepBiasNoise (ω m)) (fun m ↦ stepWeightNoise (ω m)) n
      AssumptionA Ψ ell
        (fun i ↦ castVec (inDim_gdTrainSeq Φ ell X Y lamSeq eps _ _ n) (X i)) Y
        (lamSeq n)
        (fun l ↦ eps ⟨l.1, (length_gdTrainSeq Φ ell X Y lamSeq eps _ _ n) ▸ l.2⟩)
        (transportDom (inDim_gdTrainSeq Φ ell X Y lamSeq eps _ _ n).symm Dom)
        ν (c₀Seq n)
        (fun l k ↦ stepBiasNoise (ω n) ⟨l.1, (length_gdTrainSeq Φ ell X Y lamSeq eps _ _ n) ▸ l.2⟩
          (k.cast (dimAt_gdTrainSeq Φ ell X Y lamSeq eps _ _ n (l.1 + 1))))
        (fun l k ↦ stepWeightNoise (ω n) ⟨l.1, (length_gdTrainSeq Φ ell X Y lamSeq eps _ _ n) ▸ l.2⟩
          (k.cast (dimAt_gdTrainSeq Φ ell X Y lamSeq eps _ _ n (l.1 + 1)))))
    (hB : ∀ᵐ ω : FullSampleSpace Φ ∂(fullMeasure Φ),
      let Ψ := gdTrainSeq Φ ell X Y lamSeq eps
        (fun m ↦ stepBiasNoise (ω m)) (fun m ↦ stepWeightNoise (ω m)) n
      AssumptionB Ψ ell
        (fun i ↦ castVec (inDim_gdTrainSeq Φ ell X Y lamSeq eps _ _ n) (X i)) Y
        (lamSeq n)
        (fun l ↦ eps ⟨l.1, (length_gdTrainSeq Φ ell X Y lamSeq eps _ _ n) ▸ l.2⟩)
        (transportDom (inDim_gdTrainSeq Φ ell X Y lamSeq eps _ _ n).symm Dom)
        (fun l k ↦ stepBiasNoise (ω n) ⟨l.1, (length_gdTrainSeq Φ ell X Y lamSeq eps _ _ n) ▸ l.2⟩
          (k.cast (dimAt_gdTrainSeq Φ ell X Y lamSeq eps _ _ n (l.1 + 1))))
        (fun l k ↦ stepWeightNoise (ω n) ⟨l.1, (length_gdTrainSeq Φ ell X Y lamSeq eps _ _ n) ▸ l.2⟩
          (k.cast (dimAt_gdTrainSeq Φ ell X Y lamSeq eps _ _ n (l.1 + 1))))) :
    fullMeasure Φ {ω : FullSampleSpace Φ |
      2 * goldenBound Φ γ (lamSeq n) eps ν (c₀Seq n) ≤
        (affinePieceCount
          ((gdTrainSeq Φ ell X Y lamSeq eps
            (fun m ↦ stepBiasNoise (ω m)) (fun m ↦ stepWeightNoise (ω m)) (n + 1)).realize relu ∘
            castVec (inDim_gdTrainSeq Φ ell X Y lamSeq eps _ _ (n + 1)) ∘
            γ.coordAffineMap) (Set.Icc 0 γ.len) : ℝ)} ≤ (1 / 2 : ENNReal) := by
  let E : Set (FullSampleSpace Φ) := {ω : FullSampleSpace Φ |
    2 * goldenBound Φ γ (lamSeq n) eps ν (c₀Seq n) ≤
      (affinePieceCount
        ((gdTrainSeq Φ ell X Y lamSeq eps
          (fun m ↦ stepBiasNoise (ω m)) (fun m ↦ stepWeightNoise (ω m)) (n + 1)).realize relu ∘
          castVec (inDim_gdTrainSeq Φ ell X Y lamSeq eps
            (fun m ↦ stepBiasNoise (ω m)) (fun m ↦ stepWeightNoise (ω m)) (n + 1)) ∘
          γ.coordAffineMap) (Set.Icc 0 γ.len) : ℝ)}
  have hmeas_pc :=
    measurable_affinePieceCount_gdTrainSeq Φ ell X Y lamSeq eps γ hpos hout hEll (n + 1)
  have hE_meas : MeasurableSet E := hmeas_pc measurableSet_Ici
  let I : Set ℕ := {k : ℕ | k ≠ n}
  let ΩRest := (k : I) → StepSampleSpace Φ
  let μRest : Measure ΩRest := (fullMeasure Φ).map I.domRestrict
  have : IsProbabilityMeasure μRest :=
    (Measure.isProbabilityMeasure_map_iff
      (Measurable.of_eval fun k ↦ measurable_pi_apply k.1).aemeasurable).mpr inferInstance
  let eSplit := splitFullAt Φ n
  have hmpSplit : MeasurePreserving eSplit (fullMeasure Φ) (μRest.prod (stepMeasure Φ)) :=
    measurePreserving_splitFullAt Φ n
  have hmpSplit_symm :
      MeasurePreserving eSplit.symm (μRest.prod (stepMeasure Φ)) (fullMeasure Φ) :=
    MeasurePreserving.symm eSplit hmpSplit
  let assemble : ΩRest → StepSampleSpace Φ → FullSampleSpace Φ :=
    fun r θ ↦ eSplit.symm (r, θ)
  let defaultStep : StepSampleSpace Φ := fun _ ↦ 0
  let Ψ₀ : ΩRest → ANN := fun r ↦
    gdTrainSeq Φ ell X Y lamSeq eps
      (fun m ↦ stepBiasNoise (assemble r defaultStep m))
      (fun m ↦ stepWeightNoise (assemble r defaultStep m)) n
  have hΨ_eq : ∀ (r : ΩRest) (θ : StepSampleSpace Φ),
      gdTrainSeq Φ ell X Y lamSeq eps
        (fun m ↦ stepBiasNoise (assemble r θ m))
        (fun m ↦ stepWeightNoise (assemble r θ m)) n = Ψ₀ r := fun r θ ↦ by
    refine gdTrainSeq_prefix_eq Φ ell X Y lamSeq eps _ _ _ _ n fun m _ hm ↦ ?_
    have hne : m ≠ n := Nat.ne_of_lt hm
    have h1 : assemble r θ m = r ⟨m, hne⟩ := splitFullAt_symm_of_ne Φ n r θ hne
    have h2 : assemble r defaultStep m = r ⟨m, hne⟩ :=
      splitFullAt_symm_of_ne Φ n r defaultStep hne
    rw [h1, h2]
    exact ⟨rfl, rfl⟩
  have hA_ae : ∀ᵐ r : ΩRest ∂μRest, ∀ᵐ θ : StepSampleSpace Φ ∂(stepMeasure Φ),
      let Ψ := gdTrainSeq Φ ell X Y lamSeq eps
        (fun m ↦ stepBiasNoise (assemble r θ m))
        (fun m ↦ stepWeightNoise (assemble r θ m)) n
      AssumptionA Ψ ell
        (fun i ↦ castVec (inDim_gdTrainSeq Φ ell X Y lamSeq eps _ _ n) (X i)) Y
        (lamSeq n)
        (fun l ↦ eps ⟨l.1, (length_gdTrainSeq Φ ell X Y lamSeq eps _ _ n) ▸ l.2⟩)
        (transportDom (inDim_gdTrainSeq Φ ell X Y lamSeq eps _ _ n).symm Dom)
        ν (c₀Seq n)
        (fun l k ↦ stepBiasNoise (assemble r θ n)
          ⟨l.1, (length_gdTrainSeq Φ ell X Y lamSeq eps _ _ n) ▸ l.2⟩
          (k.cast (dimAt_gdTrainSeq Φ ell X Y lamSeq eps _ _ n (l.1 + 1))))
        (fun l k ↦ stepWeightNoise (assemble r θ n)
          ⟨l.1, (length_gdTrainSeq Φ ell X Y lamSeq eps _ _ n) ▸ l.2⟩
          (k.cast (dimAt_gdTrainSeq Φ ell X Y lamSeq eps _ _ n (l.1 + 1)))) :=
    Measure.ae_ae_of_ae_prod (hmpSplit_symm.quasiMeasurePreserving.ae hA)
  have hB_ae : ∀ᵐ r : ΩRest ∂μRest, ∀ᵐ θ : StepSampleSpace Φ ∂(stepMeasure Φ),
      let Ψ := gdTrainSeq Φ ell X Y lamSeq eps
        (fun m ↦ stepBiasNoise (assemble r θ m))
        (fun m ↦ stepWeightNoise (assemble r θ m)) n
      AssumptionB Ψ ell
        (fun i ↦ castVec (inDim_gdTrainSeq Φ ell X Y lamSeq eps _ _ n) (X i)) Y
        (lamSeq n)
        (fun l ↦ eps ⟨l.1, (length_gdTrainSeq Φ ell X Y lamSeq eps _ _ n) ▸ l.2⟩)
        (transportDom (inDim_gdTrainSeq Φ ell X Y lamSeq eps _ _ n).symm Dom)
        (fun l k ↦ stepBiasNoise (assemble r θ n)
          ⟨l.1, (length_gdTrainSeq Φ ell X Y lamSeq eps _ _ n) ▸ l.2⟩
          (k.cast (dimAt_gdTrainSeq Φ ell X Y lamSeq eps _ _ n (l.1 + 1))))
        (fun l k ↦ stepWeightNoise (assemble r θ n)
          ⟨l.1, (length_gdTrainSeq Φ ell X Y lamSeq eps _ _ n) ▸ l.2⟩
          (k.cast (dimAt_gdTrainSeq Φ ell X Y lamSeq eps _ _ n (l.1 + 1)))) :=
    Measure.ae_ae_of_ae_prod (hmpSplit_symm.quasiMeasurePreserving.ae hB)
  let E' : Set (ΩRest × StepSampleSpace Φ) := eSplit.symm ⁻¹' E
  have hE'_meas : MeasurableSet E' := hE_meas.preimage eSplit.symm.measurable
  have hslice_le : ∀ᵐ r : ΩRest ∂μRest,
      stepMeasure Φ {θ : StepSampleSpace Φ | (r, θ) ∈ E'} ≤ (1 / 2 : ENNReal) := by
    filter_upwards [hA_ae, hB_ae] with r hA_r hB_r
    have hdims_r : (Ψ₀ r).dims = Φ.dims := dims_gdTrainSeq Φ ell X Y lamSeq eps _ _ n
    have hin_r : (Ψ₀ r).inDim = Φ.inDim := ANN.inDim_eq_of_dims_eq hdims_r
    have hlen_r : (Ψ₀ r).length = Φ.length := ANN.length_eq_of_dims_eq hdims_r
    have hdim_r : ∀ k, (Ψ₀ r).dimAt k = Φ.dimAt k := ANN.dimAt_eq_of_dims_eq hdims_r
    let e_r := stepSpaceEquiv hdims_r
    have hmp_r : MeasurePreserving e_r (stepMeasure (Ψ₀ r)) (stepMeasure Φ) :=
      measurePreserving_stepSpaceEquiv hdims_r
    let X_r : Fin M → Fin (Ψ₀ r).inDim → ℝ := fun i ↦ castVec hin_r (X i)
    let eps_r : Fin (Ψ₀ r).length → ℝ := fun l ↦ eps ⟨l.1, hlen_r ▸ l.2⟩
    let Dom_r : Set (EuclideanSpace ℝ (Fin (Ψ₀ r).inDim)) := transportDom hin_r.symm Dom
    let γ_r : LineSegment (Ψ₀ r).inDim := transportLineSegment hin_r.symm γ
    have hA_step : ∀ᵐ ωΨ : StepSampleSpace (Ψ₀ r) ∂(stepMeasure (Ψ₀ r)),
        AssumptionA (Ψ₀ r) ell X_r Y (lamSeq n) eps_r Dom_r ν (c₀Seq n)
          (stepBiasNoise ωΨ) (stepWeightNoise ωΨ) := by
      filter_upwards [hmp_r.quasiMeasurePreserving.ae hA_r] with ωΨ hωΨ
      have hself : assemble r (e_r ωΨ) n = e_r ωΨ := splitFullAt_symm_self Φ n r (e_r ωΨ)
      have h1 := assumptionA_of_ann_eq (hΨ_eq r (e_r ωΨ)) ell X Y (lamSeq n) eps Dom ν (c₀Seq n)
        (assemble r (e_r ωΨ) n)
        (inDim_gdTrainSeq Φ ell X Y lamSeq eps _ _ n)
        (length_gdTrainSeq Φ ell X Y lamSeq eps _ _ n)
        (dimAt_gdTrainSeq Φ ell X Y lamSeq eps _ _ n)
        hin_r hlen_r hdim_r hωΨ
      have hb_eq : (fun l k ↦ stepBiasNoise (assemble r (e_r ωΨ) n) ⟨l.1, hlen_r ▸ l.2⟩
          (k.cast (hdim_r (l.1 + 1)))) = stepBiasNoise ωΨ := by
        ext l k
        rw [hself]
        exact stepBiasNoise_stepSpaceEquiv hdims_r ωΨ l k
      have hw_eq : (fun l k ↦ stepWeightNoise (assemble r (e_r ωΨ) n) ⟨l.1, hlen_r ▸ l.2⟩
          (k.cast (hdim_r (l.1 + 1)))) = stepWeightNoise ωΨ := by
        ext l k
        rw [hself]
        exact stepWeightNoise_stepSpaceEquiv hdims_r ωΨ l k
      change AssumptionA (Ψ₀ r) ell X_r Y (lamSeq n) eps_r Dom_r ν (c₀Seq n)
        (fun l k ↦ stepBiasNoise (assemble r (e_r ωΨ) n) ⟨l.1, hlen_r ▸ l.2⟩
          (k.cast (hdim_r (l.1 + 1))))
        (fun l k ↦ stepWeightNoise (assemble r (e_r ωΨ) n) ⟨l.1, hlen_r ▸ l.2⟩
          (k.cast (hdim_r (l.1 + 1)))) at h1
      rwa [hb_eq, hw_eq] at h1
    have hB_step : ∀ᵐ ωΨ : StepSampleSpace (Ψ₀ r) ∂(stepMeasure (Ψ₀ r)),
        AssumptionB (Ψ₀ r) ell X_r Y (lamSeq n) eps_r Dom_r
          (stepBiasNoise ωΨ) (stepWeightNoise ωΨ) := by
      filter_upwards [hmp_r.quasiMeasurePreserving.ae hB_r] with ωΨ hωΨ
      have hself : assemble r (e_r ωΨ) n = e_r ωΨ := splitFullAt_symm_self Φ n r (e_r ωΨ)
      have h1 := assumptionB_of_ann_eq (hΨ_eq r (e_r ωΨ)) ell X Y (lamSeq n) eps Dom
        (assemble r (e_r ωΨ) n)
        (inDim_gdTrainSeq Φ ell X Y lamSeq eps _ _ n)
        (length_gdTrainSeq Φ ell X Y lamSeq eps _ _ n)
        (dimAt_gdTrainSeq Φ ell X Y lamSeq eps _ _ n)
        hin_r hlen_r hdim_r hωΨ
      have hb_eq : (fun l k ↦ stepBiasNoise (assemble r (e_r ωΨ) n) ⟨l.1, hlen_r ▸ l.2⟩
          (k.cast (hdim_r (l.1 + 1)))) = stepBiasNoise ωΨ := by
        ext l k
        rw [hself]
        exact stepBiasNoise_stepSpaceEquiv hdims_r ωΨ l k
      have hw_eq : (fun l k ↦ stepWeightNoise (assemble r (e_r ωΨ) n) ⟨l.1, hlen_r ▸ l.2⟩
          (k.cast (hdim_r (l.1 + 1)))) = stepWeightNoise ωΨ := by
        ext l k
        rw [hself]
        exact stepWeightNoise_stepSpaceEquiv hdims_r ωΨ l k
      change AssumptionB (Ψ₀ r) ell X_r Y (lamSeq n) eps_r Dom_r
        (fun l k ↦ stepBiasNoise (assemble r (e_r ωΨ) n) ⟨l.1, hlen_r ▸ l.2⟩
          (k.cast (hdim_r (l.1 + 1))))
        (fun l k ↦ stepWeightNoise (assemble r (e_r ωΨ) n) ⟨l.1, hlen_r ▸ l.2⟩
          (k.cast (hdim_r (l.1 + 1)))) at h1
      rwa [hb_eq, hw_eq] at h1
    have hpos_r : (Ψ₀ r).HasPosDims := (hasPosDims_gdTrainSeq Φ ell X Y lamSeq eps _ _ n).mpr hpos
    have hout_r : (Ψ₀ r).outDim = 1 := (outDim_gdTrainSeq Φ ell X Y lamSeq eps _ _ n).trans hout
    have heps_r : ∀ l : Fin (Ψ₀ r).length, 0 < eps_r l := fun l ↦ heps ⟨l.1, hlen_r ▸ l.2⟩
    have hγ_r : γ_r.set ⊆ Dom_r := set_transportLineSegment_subset hin_r.symm hγ
    have hgold := goldenEquation (Ψ₀ r) ell X_r Y (lamSeq n) eps_r Dom_r ν (c₀Seq n) γ_r
      hpos_r hout_r hlam heps_r hν hc₀ hγ_r hA_step hB_step
    let S_Φ : Set (StepSampleSpace Φ) := {θ : StepSampleSpace Φ | (r, θ) ∈ E'}
    have hS_Φ_meas : MeasurableSet S_Φ := hE'_meas.preimage measurable_prodMk_left
    have hpre_eq : e_r ⁻¹' S_Φ = {ωΨ : StepSampleSpace (Ψ₀ r) |
        2 * goldenBound (Ψ₀ r) γ_r (lamSeq n) eps_r ν (c₀Seq n) ≤
          (affinePieceCount
            ((gdUpdateStep (Ψ₀ r) ell X_r Y (lamSeq n) eps_r
              (stepBiasNoise ωΨ) (stepWeightNoise ωΨ)).realize relu ∘
              castVec (inDim_gdUpdateStep (Ψ₀ r) ell X_r Y (lamSeq n) eps_r
                (stepBiasNoise ωΨ) (stepWeightNoise ωΨ)) ∘
              γ_r.coordAffineMap) (Set.Icc 0 γ_r.len) : ℝ)} := by
      ext ωΨ
      change (assemble r (e_r ωΨ) ∈ E) ↔ _
      have hnext_eq :
          gdTrainSeq Φ ell X Y lamSeq eps
            (fun m ↦ stepBiasNoise (assemble r (e_r ωΨ) m))
            (fun m ↦ stepWeightNoise (assemble r (e_r ωΨ) m)) (n + 1) =
          gdUpdateStep (Ψ₀ r) ell X_r Y (lamSeq n) eps_r
            (stepBiasNoise ωΨ) (stepWeightNoise ωΨ) := by
        rw [gdTrainSeq_succ_of_one_le Φ ell X Y lamSeq eps _ _ hn]
        have hself : assemble r (e_r ωΨ) n = e_r ωΨ := splitFullAt_symm_self Φ n r (e_r ωΨ)
        have hb_eq : (fun l k ↦ stepBiasNoise (assemble r (e_r ωΨ) n)
            ⟨l.1, (length_gdTrainSeq Φ ell X Y lamSeq eps _ _ n) ▸ l.2⟩
            (k.cast (dimAt_gdTrainSeq Φ ell X Y lamSeq eps _ _ n (l.1 + 1)))) =
            stepBiasNoise ωΨ := by
          ext l k
          change stepBiasNoise (assemble r (e_r ωΨ) n) ⟨l.1, _⟩ (k.cast _) = stepBiasNoise ωΨ l k
          rw [hself]
          exact stepBiasNoise_stepSpaceEquiv hdims_r ωΨ l k
        have hw_eq : (fun l k ↦ stepWeightNoise (assemble r (e_r ωΨ) n)
            ⟨l.1, (length_gdTrainSeq Φ ell X Y lamSeq eps _ _ n) ▸ l.2⟩
            (k.cast (dimAt_gdTrainSeq Φ ell X Y lamSeq eps _ _ n (l.1 + 1)))) =
            stepWeightNoise ωΨ := by
          ext l k
          change stepWeightNoise (assemble r (e_r ωΨ) n) ⟨l.1, _⟩ (k.cast _) =
            stepWeightNoise ωΨ l k
          rw [hself]
          exact stepWeightNoise_stepSpaceEquiv hdims_r ωΨ l k
        have hstep1 := gdUpdateStep_congr_prev (hΨ_eq r (e_r ωΨ)) ell X Y (lamSeq n) eps
          (stepBiasNoise (assemble r (e_r ωΨ) n))
          (stepWeightNoise (assemble r (e_r ωΨ) n))
          (stepBiasNoise (assemble r (e_r ωΨ) n))
          (stepWeightNoise (assemble r (e_r ωΨ) n))
          rfl rfl
          (inDim_gdTrainSeq Φ ell X Y lamSeq eps _ _ n)
          (length_gdTrainSeq Φ ell X Y lamSeq eps _ _ n)
          (dimAt_gdTrainSeq Φ ell X Y lamSeq eps _ _ n)
          hin_r hlen_r hdim_r
        refine hstep1.trans ?_
        have hstep2 := gdUpdateStep_congr_prev (rfl : Ψ₀ r = Ψ₀ r) ell X Y (lamSeq n) eps
          (stepBiasNoise (assemble r (e_r ωΨ) n))
          (stepWeightNoise (assemble r (e_r ωΨ) n))
          (stepBiasNoise (assemble r (e_r ωΨ) n))
          (stepWeightNoise (assemble r (e_r ωΨ) n))
          rfl rfl hin_r hlen_r hdim_r hin_r hlen_r hdim_r
        change gdUpdateStep (Ψ₀ r) ell X_r Y (lamSeq n) eps_r
          (fun l k ↦ stepBiasNoise (assemble r (e_r ωΨ) n) ⟨l.1, _⟩ (k.cast _))
          (fun l k ↦ stepWeightNoise (assemble r (e_r ωΨ) n) ⟨l.1, _⟩ (k.cast _)) =
          gdUpdateStep (Ψ₀ r) ell X_r Y (lamSeq n) eps_r
            (stepBiasNoise ωΨ) (stepWeightNoise ωΨ)
        rw [hb_eq, hw_eq]
      have hgb_eq : goldenBound (Ψ₀ r) γ_r (lamSeq n) eps_r ν (c₀Seq n) =
          goldenBound Φ γ (lamSeq n) eps ν (c₀Seq n) :=
        goldenBound_congr hdims_r γ (lamSeq n) eps ν (c₀Seq n)
      have hpc_eq := affinePieceCount_gdUpdateStep_transport hnext_eq hin_r
        (inDim_gdTrainSeq Φ ell X Y lamSeq eps _ _ (n + 1))
        (inDim_gdUpdateStep (Ψ₀ r) ell X_r Y (lamSeq n) eps_r
          (stepBiasNoise ωΨ) (stepWeightNoise ωΨ)) γ
      change (2 * goldenBound Φ γ (lamSeq n) eps ν (c₀Seq n) ≤
          (affinePieceCount
            ((gdTrainSeq Φ ell X Y lamSeq eps
              (fun m ↦ stepBiasNoise (assemble r (e_r ωΨ) m))
              (fun m ↦ stepWeightNoise (assemble r (e_r ωΨ) m)) (n + 1)).realize relu ∘
              castVec (inDim_gdTrainSeq Φ ell X Y lamSeq eps _ _ (n + 1)) ∘
              γ.coordAffineMap) (Set.Icc 0 γ.len) : ℝ)) ↔
        (2 * goldenBound (Ψ₀ r) γ_r (lamSeq n) eps_r ν (c₀Seq n) ≤
          (affinePieceCount
            ((gdUpdateStep (Ψ₀ r) ell X_r Y (lamSeq n) eps_r
              (stepBiasNoise ωΨ) (stepWeightNoise ωΨ)).realize relu ∘
              castVec (inDim_gdUpdateStep (Ψ₀ r) ell X_r Y (lamSeq n) eps_r
                (stepBiasNoise ωΨ) (stepWeightNoise ωΨ)) ∘
              γ_r.coordAffineMap) (Set.Icc 0 γ_r.len) : ℝ))
      rw [hgb_eq, hpc_eq]
    change stepMeasure Φ S_Φ ≤ (1 / 2 : ENNReal)
    rw [← hmp_r.measure_preimage hS_Φ_meas.nullMeasurableSet, hpre_eq]
    exact hgold
  calc fullMeasure Φ E
      = (μRest.prod (stepMeasure Φ)) E' :=
        (hmpSplit_symm.measure_preimage hE_meas.nullMeasurableSet).symm
    _ = ∫⁻ z, E'.indicator 1 z ∂(μRest.prod (stepMeasure Φ)) :=
        (lintegral_indicator_one hE'_meas).symm
    _ = ∫⁻ r, ∫⁻ θ, E'.indicator 1 (r, θ) ∂(stepMeasure Φ) ∂μRest :=
        lintegral_prod _ (measurable_const.indicator hE'_meas).aemeasurable
    _ = ∫⁻ r, stepMeasure Φ {θ : StepSampleSpace Φ | (r, θ) ∈ E'} ∂μRest := by
        refine lintegral_congr fun r ↦ ?_
        change ∫⁻ θ, (Prod.mk r ⁻¹' E').indicator 1 θ ∂(stepMeasure Φ) =
          stepMeasure Φ (Prod.mk r ⁻¹' E')
        rw [lintegral_indicator_one (hE'_meas.preimage measurable_prodMk_left)]
    _ ≤ ∫⁻ _ : ΩRest, (1 / 2 : ENNReal) ∂μRest :=
        lintegral_mono_ae hslice_le
    _ = (1 / 2 : ENNReal) := by
        rw [lintegral_const, measure_univ, mul_one]

/-- Specialization of `thm_numberofpiecesinfulliteration_repaired` for everywhere differentiable
sample loss functions `y' ↦ ell (Y i) y'`. -/
theorem thm_numberofpiecesinfulliteration_of_differentiable
    (Φ : ANN) (ell : ℝ → ℝ → ℝ) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lamSeq : ℕ → ℝ)
    (eps : Fin Φ.length → ℝ) (Dom : Set (EuclideanSpace ℝ (Fin Φ.inDim)))
    (ν : ℝ) (c₀Seq : ℕ → ℝ) (γ : LineSegment Φ.inDim)
    (hpos : Φ.HasPosDims) (hout : Φ.outDim = 1)
    (hEll : ∀ i : Fin M, Differentiable ℝ (ell (Y i)))
    (hν : 0 < ν) (heps : ∀ l : Fin Φ.length, 0 < eps l) (hγ : γ.set ⊆ Dom)
    (n : ℕ) (hn : 1 ≤ n) (hlam : 0 < lamSeq n) (hc₀ : 0 < c₀Seq n)
    (hA : ∀ᵐ ω : FullSampleSpace Φ ∂(fullMeasure Φ),
      let Ψ := gdTrainSeq Φ ell X Y lamSeq eps
        (fun m ↦ stepBiasNoise (ω m)) (fun m ↦ stepWeightNoise (ω m)) n
      AssumptionA Ψ ell
        (fun i ↦ castVec (inDim_gdTrainSeq Φ ell X Y lamSeq eps _ _ n) (X i)) Y
        (lamSeq n)
        (fun l ↦ eps ⟨l.1, (length_gdTrainSeq Φ ell X Y lamSeq eps _ _ n) ▸ l.2⟩)
        (transportDom (inDim_gdTrainSeq Φ ell X Y lamSeq eps _ _ n).symm Dom)
        ν (c₀Seq n)
        (fun l k ↦ stepBiasNoise (ω n) ⟨l.1, (length_gdTrainSeq Φ ell X Y lamSeq eps _ _ n) ▸ l.2⟩
          (k.cast (dimAt_gdTrainSeq Φ ell X Y lamSeq eps _ _ n (l.1 + 1))))
        (fun l k ↦ stepWeightNoise (ω n) ⟨l.1, (length_gdTrainSeq Φ ell X Y lamSeq eps _ _ n) ▸ l.2⟩
          (k.cast (dimAt_gdTrainSeq Φ ell X Y lamSeq eps _ _ n (l.1 + 1)))))
    (hB : ∀ᵐ ω : FullSampleSpace Φ ∂(fullMeasure Φ),
      let Ψ := gdTrainSeq Φ ell X Y lamSeq eps
        (fun m ↦ stepBiasNoise (ω m)) (fun m ↦ stepWeightNoise (ω m)) n
      AssumptionB Ψ ell
        (fun i ↦ castVec (inDim_gdTrainSeq Φ ell X Y lamSeq eps _ _ n) (X i)) Y
        (lamSeq n)
        (fun l ↦ eps ⟨l.1, (length_gdTrainSeq Φ ell X Y lamSeq eps _ _ n) ▸ l.2⟩)
        (transportDom (inDim_gdTrainSeq Φ ell X Y lamSeq eps _ _ n).symm Dom)
        (fun l k ↦ stepBiasNoise (ω n) ⟨l.1, (length_gdTrainSeq Φ ell X Y lamSeq eps _ _ n) ▸ l.2⟩
          (k.cast (dimAt_gdTrainSeq Φ ell X Y lamSeq eps _ _ n (l.1 + 1))))
        (fun l k ↦ stepWeightNoise (ω n) ⟨l.1, (length_gdTrainSeq Φ ell X Y lamSeq eps _ _ n) ▸ l.2⟩
          (k.cast (dimAt_gdTrainSeq Φ ell X Y lamSeq eps _ _ n (l.1 + 1))))) :
    fullMeasure Φ {ω : FullSampleSpace Φ |
      2 * goldenBound Φ γ (lamSeq n) eps ν (c₀Seq n) ≤
        (affinePieceCount
          ((gdTrainSeq Φ ell X Y lamSeq eps
            (fun m ↦ stepBiasNoise (ω m)) (fun m ↦ stepWeightNoise (ω m)) (n + 1)).realize relu ∘
            castVec (inDim_gdTrainSeq Φ ell X Y lamSeq eps _ _ (n + 1)) ∘
            γ.coordAffineMap) (Set.Icc 0 γ.len) : ℝ)} ≤ (1 / 2 : ENNReal) :=
  thm_numberofpiecesinfulliteration_repaired Φ ell X Y lamSeq eps Dom ν c₀Seq γ hpos hout
    (fun i ↦ measurable_deriv_of_differentiable (hEll i)) hν heps hγ n hn hlam hc₀ hA hB

/-- Square-loss specialization of `thm_numberofpiecesinfulliteration_repaired`. -/
theorem thm_numberofpiecesinfulliteration_squareLoss
    (Φ : ANN) {M : ℕ}
    (X : Fin M → Fin Φ.inDim → ℝ) (Y : Fin M → ℝ) (lamSeq : ℕ → ℝ)
    (eps : Fin Φ.length → ℝ) (Dom : Set (EuclideanSpace ℝ (Fin Φ.inDim)))
    (ν : ℝ) (c₀Seq : ℕ → ℝ) (γ : LineSegment Φ.inDim)
    (hpos : Φ.HasPosDims) (hout : Φ.outDim = 1)
    (hν : 0 < ν) (heps : ∀ l : Fin Φ.length, 0 < eps l) (hγ : γ.set ⊆ Dom)
    (n : ℕ) (hn : 1 ≤ n) (hlam : 0 < lamSeq n) (hc₀ : 0 < c₀Seq n)
    (hA : ∀ᵐ ω : FullSampleSpace Φ ∂(fullMeasure Φ),
      let Ψ := gdTrainSeq Φ squareLoss X Y lamSeq eps
        (fun m ↦ stepBiasNoise (ω m)) (fun m ↦ stepWeightNoise (ω m)) n
      AssumptionA Ψ squareLoss
        (fun i ↦ castVec (inDim_gdTrainSeq Φ squareLoss X Y lamSeq eps _ _ n) (X i)) Y
        (lamSeq n)
        (fun l ↦ eps ⟨l.1, (length_gdTrainSeq Φ squareLoss X Y lamSeq eps _ _ n) ▸ l.2⟩)
        (transportDom (inDim_gdTrainSeq Φ squareLoss X Y lamSeq eps _ _ n).symm Dom)
        ν (c₀Seq n)
        (fun l k ↦ stepBiasNoise (ω n)
          ⟨l.1, (length_gdTrainSeq Φ squareLoss X Y lamSeq eps _ _ n) ▸ l.2⟩
          (k.cast (dimAt_gdTrainSeq Φ squareLoss X Y lamSeq eps _ _ n (l.1 + 1))))
        (fun l k ↦ stepWeightNoise (ω n)
          ⟨l.1, (length_gdTrainSeq Φ squareLoss X Y lamSeq eps _ _ n) ▸ l.2⟩
          (k.cast (dimAt_gdTrainSeq Φ squareLoss X Y lamSeq eps _ _ n (l.1 + 1)))))
    (hB : ∀ᵐ ω : FullSampleSpace Φ ∂(fullMeasure Φ),
      let Ψ := gdTrainSeq Φ squareLoss X Y lamSeq eps
        (fun m ↦ stepBiasNoise (ω m)) (fun m ↦ stepWeightNoise (ω m)) n
      AssumptionB Ψ squareLoss
        (fun i ↦ castVec (inDim_gdTrainSeq Φ squareLoss X Y lamSeq eps _ _ n) (X i)) Y
        (lamSeq n)
        (fun l ↦ eps ⟨l.1, (length_gdTrainSeq Φ squareLoss X Y lamSeq eps _ _ n) ▸ l.2⟩)
        (transportDom (inDim_gdTrainSeq Φ squareLoss X Y lamSeq eps _ _ n).symm Dom)
        (fun l k ↦ stepBiasNoise (ω n)
          ⟨l.1, (length_gdTrainSeq Φ squareLoss X Y lamSeq eps _ _ n) ▸ l.2⟩
          (k.cast (dimAt_gdTrainSeq Φ squareLoss X Y lamSeq eps _ _ n (l.1 + 1))))
        (fun l k ↦ stepWeightNoise (ω n)
          ⟨l.1, (length_gdTrainSeq Φ squareLoss X Y lamSeq eps _ _ n) ▸ l.2⟩
          (k.cast (dimAt_gdTrainSeq Φ squareLoss X Y lamSeq eps _ _ n (l.1 + 1))))) :
    fullMeasure Φ {ω : FullSampleSpace Φ |
      2 * goldenBound Φ γ (lamSeq n) eps ν (c₀Seq n) ≤
        (affinePieceCount
          ((gdTrainSeq Φ squareLoss X Y lamSeq eps
            (fun m ↦ stepBiasNoise (ω m)) (fun m ↦ stepWeightNoise (ω m)) (n + 1)).realize relu ∘
            castVec (inDim_gdTrainSeq Φ squareLoss X Y lamSeq eps _ _ (n + 1)) ∘
            γ.coordAffineMap) (Set.Icc 0 γ.len) : ℝ)} ≤ (1 / 2 : ENNReal) :=
  thm_numberofpiecesinfulliteration_repaired Φ squareLoss X Y lamSeq eps Dom ν c₀Seq γ hpos hout
    (fun i ↦ squareLoss_deriv_measurable (Y i)) hν heps hγ n hn hlam hc₀ hA hB

end FullIterationTheorem

/-! ### 3. Section 4 Theoretical Justification of Assumption A (`numExps.tex:38–48`) -/

section AssumptionAJustification

private lemma rpow_sum_le_sum_rpow_of_pos_le_one {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑ i ∈ s, a i) ^ p ≤ ∑ i ∈ s, (a i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Real.zero_rpow hp0.ne', le_rfl]
  | @insert x s hx ih =>
    have hx0 : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
    have hs0 : ∀ i ∈ s, 0 ≤ a i := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hsum0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg hs0
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (Real.rpow_add_le_add_rpow hx0 hsum0 hp0.le hp1).trans
      (add_le_add_right (ih hs0) (a x ^ p))

/-- Subadditivity inequality (`numExps.tex:42`) for `q : ℕ` (`1 ≤ q`), `N > 0`, and nonnegative
terms `a i`: `((N ^ q)⁻¹ * ∑ i ∈ s, a i) ^ (1 / q) ≤ N⁻¹ * ∑ i ∈ s, (a i) ^ (1 / q)`. -/
theorem rpow_sum_div_le_sum_rpow {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) {N : ℝ} (hN : 0 < N) {q : ℕ} (hq : 1 ≤ q) :
    ((N ^ q)⁻¹ * ∑ i ∈ s, a i) ^ ((q : ℝ)⁻¹) ≤ N⁻¹ * ∑ i ∈ s, (a i) ^ ((q : ℝ)⁻¹) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_ge : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hp0 : (0 : ℝ) < (q : ℝ)⁻¹ := inv_pos.mpr hq_pos
  have hp1 : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq_ge
  have hNq_nonneg : 0 ≤ (N ^ q)⁻¹ := inv_nonneg.mpr (pow_nonneg hN.le q)
  have hsum_nonneg : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg ha
  have hscale : ((N ^ q)⁻¹ : ℝ) ^ ((q : ℝ)⁻¹) = N⁻¹ := by
    rw [Real.inv_rpow (pow_nonneg hN.le q), ← Real.rpow_natCast_mul hN.le q ((q : ℝ)⁻¹),
      mul_inv_cancel₀ hq_pos.ne', Real.rpow_one]
  rw [Real.mul_rpow hNq_nonneg hsum_nonneg, hscale]
  exact mul_le_mul_of_nonneg_left
    (rpow_sum_le_sum_rpow_of_pos_le_one s a ha hp0 hp1) (inv_nonneg.mpr hN.le)

/-- Lebesgue integrability and exact integral evaluation (`numExps.tex:46–48`) of
`x ↦ x ^ (-1 / q + α - 1)` on `(0, c)` for `0 < c`, `0 < α`, `1 ≤ q`, and `1 / q < α`. -/
theorem integrableOn_rpow_assumptionA {c α : ℝ} (hc : 0 < c) (_hα : 0 < α)
    {q : ℕ} (_hq : 1 ≤ q) (hqα : (q : ℝ)⁻¹ < α) :
    MeasureTheory.IntegrableOn (fun x : ℝ ↦ x ^ (-(q : ℝ)⁻¹ + α - 1)) (Set.Ioo 0 c) volume ∧
      ∫ x in Set.Ioo 0 c, x ^ (-(q : ℝ)⁻¹ + α - 1) =
        c ^ (α - (q : ℝ)⁻¹) / (α - (q : ℝ)⁻¹) := by
  have hr_gt : -1 < -(q : ℝ)⁻¹ + α - 1 := by linarith
  have hint : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ x ^ (-(q : ℝ)⁻¹ + α - 1)) (Set.Ioo 0 c) volume := by
    have hii := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := c) hr_gt
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hc.le).mp hii).mono_set
      Set.Ioo_subset_Ioc_self
  refine ⟨hint, ?_⟩
  have hzero : (0 : ℝ) ^ (-(q : ℝ)⁻¹ + α - 1 + 1) = 0 :=
    Real.zero_rpow (by linarith)
  have hexp : -(q : ℝ)⁻¹ + α - 1 + 1 = α - (q : ℝ)⁻¹ := by ring
  calc ∫ x in Set.Ioo 0 c, x ^ (-(q : ℝ)⁻¹ + α - 1)
      = ∫ x in Set.Ioc 0 c, x ^ (-(q : ℝ)⁻¹ + α - 1) :=
        MeasureTheory.integral_Ioc_eq_integral_Ioo.symm
    _ = ∫ x in (0 : ℝ)..c, x ^ (-(q : ℝ)⁻¹ + α - 1) :=
        (intervalIntegral.integral_of_le hc.le).symm
    _ = (c ^ (-(q : ℝ)⁻¹ + α - 1 + 1) - (0 : ℝ) ^ (-(q : ℝ)⁻¹ + α - 1 + 1)) /
          (-(q : ℝ)⁻¹ + α - 1 + 1) :=
        integral_rpow (Or.inl hr_gt)
    _ = c ^ (α - (q : ℝ)⁻¹) / (α - (q : ℝ)⁻¹) := by
        rw [hzero, sub_zero, hexp]

end AssumptionAJustification

end Papers.arxiv_2210_00805
