module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyang Xiong, Fangshuo Liao, Anastasios
   Kyrillidis, "Strong Lottery Ticket Hypothesis with $\varepsilon$--perturbation",
   arXiv:2210.16589 (v1), https://arxiv.org/abs/2210.16589. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2210_16589.MLPSetup
public import Papers.arxiv_2210_16589.StrongLTHApprox
public import Papers.arxiv_2210_16589.SubsetSumBounds
public import Papers.arxiv_2210_16589.SubsetSumConcentration
public import Papers.arxiv_2210_16589.SubsetSumExtension
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Probabilistic Single-Weight and Single-Layer Strong LTH with $\varepsilon$-Perturbation

Formalizes the product $\mathrm{Unif}[-1, 1]$ matrix and candidate-network probability spaces,
the probabilistic single-weight approximation lemma (Section 5 Lemma 1 / Appendix B Lemma 8), and
the repaired probabilistic single-layer approximation lemma (Appendix B Lemma 9, in $\ell_1$,
$\ell_\infty$, and $\ell_2$ norms) from Section 5 and Appendix B of Xiong, Liao, and Kyrillidis
(`arXiv:2210.16589v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_16589.matrixUnifMeasure`, `Papers.arxiv_2210_16589.candWidths`,
  `Papers.arxiv_2210_16589.candInitFromEven`, `Papers.arxiv_2210_16589.evenLayerUnifMeasure`:
  i.i.d. $\mathrm{Unif}[-1, 1]$ matrix and even-layer candidate MLP probability spaces.
- `Papers.arxiv_2210_16589.single_weight_prob_bound`,
  `Papers.arxiv_2210_16589.single_weight_prob_bound_paper`: probabilistic single-weight
  approximation matching Lemma 1 / Appendix B Lemma 8.
- `Papers.arxiv_2210_16589.single_layer_prob_bound`,
  `Papers.arxiv_2210_16589.single_layer_vecInfNorm_prob_bound`,
  `Papers.arxiv_2210_16589.single_layer_vecTwoNorm_prob_bound`: repaired probabilistic
  single-layer approximation matching Appendix B Lemma 9.

## Source correspondence

- `sample_paper.tex`, Section 5 Lemma 1 & Appendix B Lemma 8
  (restating Lemma 1, L330–346, L900–987):
  `single_weight_prob_bound`, `single_weight_prob_bound_paper`.
- `sample_paper.tex`, Appendix B Lemma 9
  (`\label{lem:single_layer}`, L989–1079): `single_layer_prob_bound`,
  `single_layer_vecInfNorm_prob_bound`, `single_layer_vecTwoNorm_prob_bound`.
- `sample_paper.tex`, Assumption 1(b):
  `candInitFromEven`, `evenLayerUnifMeasure`, `ae_candInitAssump_evenLayerUnifMeasure`.

## Formalization Notes

See `README.md#formalization-notes` Items 3–4 and
`Papers/arxiv_2210_16589/ErrataStrongLTH.lean` for the repaired union-bound sign and
missing input-dimension divisor $d_1$ in Appendix B Lemma 9.
-/

open Finset Matrix MeasureTheory Set

public section

namespace Papers.arxiv_2210_16589

/-! ### Product uniform measures, coordinate pushforwards, and compact-ball suprema -/

section MeasureAndSupHelpers

private theorem measurePreserving_comp_injective {ι : Type*} [Fintype ι]
    {m : ℕ} (f : Fin m → ι) (hf : Function.Injective f) :
    MeasurePreserving (fun (x : ι → ℝ) (k : Fin m) ↦ x (f k))
      (Measure.pi fun _ : ι ↦ TauCeti.Probability.uniformMeasure (-1) 1) (rsspMeasure m) := by
  have hprob : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hmeas : Measurable (fun (x : ι → ℝ) (k : Fin m) ↦ x (f k)) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (f k)
  refine ⟨hmeas, ?_⟩
  rw [rsspMeasure_def]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  classical
  let t : ι → Set ℝ := fun i ↦ if h : ∃ k : Fin m, f k = i then s h.choose else Set.univ
  have hpre : (fun (x : ι → ℝ) (k : Fin m) ↦ x (f k)) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, t]
    constructor
    · intro hx i
      split_ifs with h
      · have hi : f h.choose = i := h.choose_spec
        have hxi := hx h.choose
        rwa [hi] at hxi
      · trivial
    · intro hx k
      have hk : ∃ k' : Fin m, f k' = f k := ⟨k, rfl⟩
      have hspec := hx (f k)
      simp only [hk, ↓reduceDIte] at hspec
      have hch : hk.choose = k := hf hk.choose_spec
      rwa [hch] at hspec
  rw [hpre, Measure.pi_pi]
  have hprod : (∏ i : ι, TauCeti.Probability.uniformMeasure (-1) 1 (t i)) =
      ∏ i ∈ Finset.univ.image f, TauCeti.Probability.uniformMeasure (-1) 1 (t i) := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    have hnot : ¬∃ k : Fin m, f k = i := by
      rintro ⟨k, rfl⟩; exact hi (Finset.mem_image_of_mem f (Finset.mem_univ k))
    simp only [t, hnot, ↓reduceDIte, measure_univ]
  rw [hprod, Finset.prod_image (fun a _ b _ hab ↦ hf hab)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : ∃ k' : Fin m, f k' = f k := ⟨k, rfl⟩
  have hch : hk.choose = k := hf hk.choose_spec
  simp only [t, hk, ↓reduceDIte, hch]

private theorem measureReal_iInter_ge_of_compl_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι]
    {E : ι → Set Ω} (hE : ∀ i, MeasurableSet (E i)) {p : ι → ℝ}
    (hp : ∀ i, μ.real (E i)ᶜ ≤ p i) :
    1 - ∑ i : ι, p i ≤ μ.real (⋂ i : ι, E i) := by
  have hcompl_eq : (⋂ i : ι, E i) = (⋃ i ∈ (Finset.univ : Finset ι), (E i)ᶜ)ᶜ := by
    ext x; simp
  have hmeas_union : MeasurableSet (⋃ i ∈ (Finset.univ : Finset ι), (E i)ᶜ) :=
    Finset.measurableSet_biUnion Finset.univ fun i _ ↦ (hE i).compl
  have hunion : μ.real (⋃ i ∈ (Finset.univ : Finset ι), (E i)ᶜ) ≤ ∑ i : ι, p i :=
    (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hp i)
  rw [hcompl_eq, probReal_compl_eq_one_sub hmeas_union]
  linarith

private theorem sSup_image_lt_of_continuous_of_forall_lt {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty) {φ : X → ℝ} (hφ : ContinuousOn φ K)
    {η : ℝ} (h : ∀ x ∈ K, φ x < η) :
    sSup (φ '' K) < η := by
  obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hKne hφ
  have hle : sSup (φ '' K) ≤ φ x₀ :=
    csSup_le (hKne.image φ) (by rintro _ ⟨x, hx, rfl⟩; exact hmax hx)
  exact hle.trans_lt (h x₀ hx₀)

private theorem continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : α ↦ (0 : ℝ))
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_relu : Continuous relu := by
  have h : relu = fun a : ℝ ↦ max 0 a := funext relu_def
  rw [h]
  exact continuous_const.max continuous_id

private theorem continuous_reluVec {d : ℕ} : Continuous (reluVec (d := d)) := by
  have h : reluVec (d := d) = fun v i ↦ relu (v i) := funext reluVec_def
  rw [h]
  exact continuous_pi fun i ↦ continuous_relu.comp (continuous_apply i)

private theorem continuous_mulVec_const {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Continuous (fun v : Fin n → ℝ ↦ A *ᵥ v) :=
  continuous_pi fun _i ↦ continuous_finset_sum_real Finset.univ fun j _ ↦
    continuous_const.mul (continuous_apply j)

private theorem continuous_prunedTwoLayerLayer {d₁ k d₂ : ℕ}
    (U : Matrix (Fin k) (Fin d₁) ℝ) (V : Matrix (Fin d₂) (Fin k) ℝ)
    (S : Matrix (Fin d₂) (Fin k) Bool) (B : Matrix (Fin k) (Fin d₁) Bool)
    (Y : Matrix (Fin d₂) (Fin k) ℝ) :
    Continuous (prunedTwoLayerLayer U V S B Y) := by
  have h : prunedTwoLayerLayer U V S B Y = fun x ↦
      (applyMaskPerturb S V Y) *ᵥ reluVec ((applyMaskPerturb B U 0) *ᵥ x) :=
    funext fun x ↦ prunedTwoLayerLayer_def U V S B Y x
  rw [h]
  exact (continuous_mulVec_const _).comp (continuous_reluVec.comp (continuous_mulVec_const _))

private theorem continuous_vecInfNorm {d : ℕ} : Continuous (vecInfNorm (d := d)) := by
  have h : vecInfNorm (d := d) = fun v ↦ ‖v‖ := funext vecInfNorm_eq_norm
  rw [h]; exact continuous_norm

private theorem continuous_vecTwoNorm {d : ℕ} : Continuous (vecTwoNorm (d := d)) := by
  have h : vecTwoNorm (d := d) = fun v ↦ ‖WithLp.toLp (2 : ENNReal) v‖ :=
    funext vecTwoNorm_eq_euclideanSpace_norm
  rw [h]
  exact continuous_norm.comp (PiLp.continuous_toLp (2 : ENNReal) (fun _ : Fin d ↦ ℝ))

private theorem vecInfNorm_unitBall_eq {d : ℕ} :
    {x : Fin d → ℝ | vecInfNorm x ≤ 1} = Metric.closedBall (0 : Fin d → ℝ) 1 := by
  ext x
  simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right, vecInfNorm_eq_norm]

private theorem isCompact_vecInfNorm_unitBall {d : ℕ} :
    IsCompact {x : Fin d → ℝ | vecInfNorm x ≤ 1} := by
  rw [vecInfNorm_unitBall_eq]; exact isCompact_closedBall 0 1

private theorem nonempty_vecInfNorm_unitBall {d : ℕ} :
    {x : Fin d → ℝ | vecInfNorm x ≤ 1}.Nonempty :=
  ⟨0, by simp [vecInfNorm_zero]⟩

end MeasureAndSupHelpers

/-! ### Product uniform measures for matrix layers and candidate MLPs -/

section MatrixAndNetworkMeasures

/-- Product probability measure of an `r × c` array of i.i.d. $\mathrm{Unif}[-1, 1]$ weights. -/
noncomputable def matrixUnifMeasure (r c : ℕ) : Measure (Fin r → Fin c → ℝ) :=
  Measure.pi fun _ : Fin r ↦ rsspMeasure c

theorem matrixUnifMeasure_def (r c : ℕ) :
    matrixUnifMeasure r c = Measure.pi (fun _ : Fin r ↦ rsspMeasure c) := by rfl

/-- `matrixUnifMeasure r c` is a probability measure. -/
instance instIsProbabilityMeasureMatrixUnifMeasure (r c : ℕ) :
    IsProbabilityMeasure (matrixUnifMeasure r c) := by
  rw [matrixUnifMeasure_def]
  infer_instance

/-- Extracting the positive-branch block `blockPos (Matrix.of V) i j` from an i.i.d.
$\mathrm{Unif}[-1, 1]$ weight array preserves measure onto `rsspMeasure m`. -/
theorem measurePreserving_blockPos {d₂ d₁ m : ℕ} (i : Fin d₂) (j : Fin d₁) :
    MeasurePreserving (fun V : Fin d₂ → Fin (2 * (d₁ * m)) → ℝ ↦ blockPos (Matrix.of V) i j)
      (matrixUnifMeasure d₂ (2 * (d₁ * m))) (rsspMeasure m) := by
  let f : Fin m → Fin (2 * (d₁ * m)) := fun k ↦
    ⟨(finProdFinEquiv (j, k)).1,
      Nat.lt_of_lt_of_le (finProdFinEquiv (j, k)).isLt (Nat.le_mul_of_pos_left _ zero_lt_two)⟩
  have hf : Function.Injective f := fun k₁ k₂ h ↦ by
    have hval : (f k₁).1 = (f k₂).1 := congrArg Fin.val h
    dsimp only [f] at hval
    have hpair : (j, k₁) = (j, k₂) := finProdFinEquiv.injective (Fin.ext hval)
    exact congrArg Prod.snd hpair
  have hcomp : (fun V : Fin d₂ → Fin (2 * (d₁ * m)) → ℝ ↦ blockPos (Matrix.of V) i j) =
      (fun (x : Fin (2 * (d₁ * m)) → ℝ) (k : Fin m) ↦ x (f k)) ∘
        (Function.eval i : (Fin d₂ → Fin (2 * (d₁ * m)) → ℝ) → Fin (2 * (d₁ * m)) → ℝ) := by
    ext V k
    rw [blockPos_apply, Matrix.of_apply]
    rfl
  rw [hcomp]
  have h1 : MeasurePreserving (fun (x : Fin (2 * (d₁ * m)) → ℝ) (k : Fin m) ↦ x (f k))
      (rsspMeasure (2 * (d₁ * m))) (rsspMeasure m) := by
    rw [rsspMeasure_def]
    exact measurePreserving_comp_injective f hf
  have h2 : MeasurePreserving
      (Function.eval i : (Fin d₂ → Fin (2 * (d₁ * m)) → ℝ) → Fin (2 * (d₁ * m)) → ℝ)
      (matrixUnifMeasure d₂ (2 * (d₁ * m))) (rsspMeasure (2 * (d₁ * m))) := by
    rw [matrixUnifMeasure_def]
    exact MeasureTheory.measurePreserving_eval (fun _ : Fin d₂ ↦ rsspMeasure (2 * (d₁ * m))) i
  exact h1.comp h2

/-- Extracting the negative-branch block `blockNeg (Matrix.of V) i j` from an i.i.d.
$\mathrm{Unif}[-1, 1]$ weight array preserves measure onto `rsspMeasure m`. -/
theorem measurePreserving_blockNeg {d₂ d₁ m : ℕ} (i : Fin d₂) (j : Fin d₁) :
    MeasurePreserving (fun V : Fin d₂ → Fin (2 * (d₁ * m)) → ℝ ↦ blockNeg (Matrix.of V) i j)
      (matrixUnifMeasure d₂ (2 * (d₁ * m))) (rsspMeasure m) := by
  let f : Fin m → Fin (2 * (d₁ * m)) := fun k ↦
    ⟨d₁ * m + (finProdFinEquiv (j, k)).1, by have hlt := (finProdFinEquiv (j, k)).isLt; omega⟩
  have hf : Function.Injective f := fun k₁ k₂ h ↦ by
    have hval : (f k₁).1 = (f k₂).1 := congrArg Fin.val h
    dsimp only [f] at hval
    have hpair : (j, k₁) = (j, k₂) :=
      finProdFinEquiv.injective (Fin.ext (Nat.add_left_cancel hval))
    exact congrArg Prod.snd hpair
  have hcomp : (fun V : Fin d₂ → Fin (2 * (d₁ * m)) → ℝ ↦ blockNeg (Matrix.of V) i j) =
      (fun (x : Fin (2 * (d₁ * m)) → ℝ) (k : Fin m) ↦ x (f k)) ∘
        (Function.eval i : (Fin d₂ → Fin (2 * (d₁ * m)) → ℝ) → Fin (2 * (d₁ * m)) → ℝ) := by
    ext V k
    rw [blockNeg_apply, Matrix.of_apply]
    rfl
  rw [hcomp]
  have h1 : MeasurePreserving (fun (x : Fin (2 * (d₁ * m)) → ℝ) (k : Fin m) ↦ x (f k))
      (rsspMeasure (2 * (d₁ * m))) (rsspMeasure m) := by
    rw [rsspMeasure_def]
    exact measurePreserving_comp_injective f hf
  have h2 : MeasurePreserving
      (Function.eval i : (Fin d₂ → Fin (2 * (d₁ * m)) → ℝ) → Fin (2 * (d₁ * m)) → ℝ)
      (matrixUnifMeasure d₂ (2 * (d₁ * m))) (rsspMeasure (2 * (d₁ * m))) := by
    rw [matrixUnifMeasure_def]
    exact MeasureTheory.measurePreserving_eval (fun _ : Fin d₂ ↦ rsspMeasure (2 * (d₁ * m))) i
  exact h1.comp h2

/-- Layer widths of the $2L$-layer candidate MLP for target widths `d` and per-block counts `m`:
even layers have width `d ℓ` and odd hidden layers have width `2 * (d ℓ.castSucc * m ℓ)`. -/
def candWidths {L : ℕ} (d : Fin (L + 1) → ℕ) (m : Fin L → ℕ) (p : Fin (2 * L + 1)) : ℕ :=
  if h : p.1 % 2 = 0 then d ⟨p.1 / 2, by omega⟩
  else 2 * (d ⟨p.1 / 2, by omega⟩ * m ⟨p.1 / 2, by omega⟩)

theorem candWidths_even {L : ℕ} (d : Fin (L + 1) → ℕ) (m : Fin L → ℕ) (ℓ : Fin (L + 1)) :
    candWidths d m ⟨2 * ℓ.1, by omega⟩ = d ℓ := by
  have hmod : (2 * ℓ.1) % 2 = 0 := by omega
  have hdiv : (⟨(2 * ℓ.1) / 2, by omega⟩ : Fin (L + 1)) = ℓ := by
    ext; dsimp only; omega
  simp only [candWidths, hmod, ↓reduceDIte, hdiv]

theorem candWidths_odd {L : ℕ} (d : Fin (L + 1) → ℕ) (m : Fin L → ℕ) (ℓ : Fin L) :
    candWidths d m ⟨2 * ℓ.1 + 1, by omega⟩ = 2 * (d ℓ.castSucc * m ℓ) := by
  have hmod : ¬((2 * ℓ.1 + 1) % 2 = 0) := by omega
  have hdiv1 : (⟨(2 * ℓ.1 + 1) / 2, by omega⟩ : Fin (L + 1)) = ℓ.castSucc := by
    ext; simp only [Fin.val_castSucc]; omega
  have hdiv2 : (⟨(2 * ℓ.1 + 1) / 2, by omega⟩ : Fin L) = ℓ := by
    ext; dsimp only; omega
  simp only [candWidths, hmod, ↓reduceDIte, hdiv1, hdiv2]

private theorem candWidths_odd_succ_eq {L : ℕ} (d : Fin (L + 1) → ℕ) (m : Fin L → ℕ)
    (p : Fin (2 * L)) (hp : ¬p.1 % 2 = 0) :
    candWidths d m p.succ = d (⟨p.1 / 2, by omega⟩ : Fin L).succ := by
  have hsucc : p.succ = ⟨2 * (⟨p.1 / 2, by omega⟩ : Fin L).succ.1, by
      simp only [Fin.val_succ]; omega⟩ := by
    ext; simp only [Fin.val_succ]; omega
  rw [hsucc, candWidths_even]

private theorem candWidths_odd_castSucc_eq {L : ℕ} (d : Fin (L + 1) → ℕ) (m : Fin L → ℕ)
    (p : Fin (2 * L)) (hp : ¬p.1 % 2 = 0) :
    candWidths d m p.castSucc =
      2 * (d (⟨p.1 / 2, by omega⟩ : Fin L).castSucc * m ⟨p.1 / 2, by omega⟩) := by
  have hcast : p.castSucc = ⟨2 * (⟨p.1 / 2, by omega⟩ : Fin L).1 + 1, by omega⟩ := by
    ext; simp only [Fin.val_castSucc]; omega
  rw [hcast, candWidths_odd]

private theorem dep_array_cast_eq {L : ℕ} {d : Fin (L + 1) → ℕ} {m : Fin L → ℕ}
    (V : ∀ ℓ : Fin L, Fin (d ℓ.succ) → Fin (2 * (d ℓ.castSucc * m ℓ)) → ℝ)
    {ℓ₁ ℓ₂ : Fin L} (h : ℓ₁ = ℓ₂) {r c : ℕ}
    (hr₁ : r = d ℓ₁.succ) (hc₁ : c = 2 * (d ℓ₁.castSucc * m ℓ₁))
    (hr₂ : r = d ℓ₂.succ) (hc₂ : c = 2 * (d ℓ₂.castSucc * m ℓ₂))
    (i : Fin r) (j : Fin c) :
    V ℓ₁ (i.cast hr₁) (j.cast hc₁) = V ℓ₂ (i.cast hr₂) (j.cast hc₂) := by
  subst h; rfl

/-- Assemble the $2L$-layer candidate weight matrices from deterministic $\pm 1$ first-of-pair
layers and even-layer weight arrays `V`. -/
def candInitFromEven {L : ℕ} (d : Fin (L + 1) → ℕ) (m : Fin L → ℕ)
    (V : ∀ ℓ : Fin L, Fin (d ℓ.succ) → Fin (2 * (d ℓ.castSucc * m ℓ)) → ℝ)
    (p : Fin (2 * L)) :
    Matrix (Fin (candWidths d m p.succ)) (Fin (candWidths d m p.castSucc)) ℝ :=
  if h : p.1 % 2 = 0 then
    Matrix.of fun i _ ↦ if 2 * i.1 < candWidths d m p.succ then 1 else -1
  else
    Matrix.of fun i j ↦
      V ⟨p.1 / 2, by omega⟩ (i.cast (candWidths_odd_succ_eq d m p h))
        (j.cast (candWidths_odd_castSucc_eq d m p h))

theorem candInitFromEven_odd_apply {L : ℕ} (d : Fin (L + 1) → ℕ) (m : Fin L → ℕ)
    (V : ∀ ℓ : Fin L, Fin (d ℓ.succ) → Fin (2 * (d ℓ.castSucc * m ℓ)) → ℝ)
    (ℓ : Fin L) (i : Fin (candWidths d m ⟨2 * ℓ.1 + 1, by omega⟩))
    (j : Fin (candWidths d m ⟨2 * ℓ.1, by omega⟩)) :
    candInitFromEven d m V ⟨2 * ℓ.1, by omega⟩ i j =
      if 2 * i.1 < candWidths d m ⟨2 * ℓ.1 + 1, by omega⟩ then 1 else -1 := by
  have hmod : (2 * ℓ.1) % 2 = 0 := by omega
  simp only [candInitFromEven, hmod, ↓reduceDIte, Matrix.of_apply]
  rfl

theorem candInitFromEven_even_apply {L : ℕ} (d : Fin (L + 1) → ℕ) (m : Fin L → ℕ)
    (V : ∀ ℓ : Fin L, Fin (d ℓ.succ) → Fin (2 * (d ℓ.castSucc * m ℓ)) → ℝ)
    (ℓ : Fin L) (i : Fin (candWidths d m ⟨2 * ℓ.1 + 2, by omega⟩))
    (j : Fin (candWidths d m ⟨2 * ℓ.1 + 1, by omega⟩)) :
    candInitFromEven d m V ⟨2 * ℓ.1 + 1, by omega⟩ i j =
      V ℓ (i.cast (candWidths_even d m ℓ.succ)) (j.cast (candWidths_odd d m ℓ)) := by
  have hmod : ¬((2 * ℓ.1 + 1) % 2 = 0) := by omega
  have hℓ : (⟨(2 * ℓ.1 + 1) / 2, by omega⟩ : Fin L) = ℓ := by
    ext; dsimp only; omega
  simp only [candInitFromEven, hmod, ↓reduceDIte, Matrix.of_apply]
  exact dep_array_cast_eq V hℓ _ _ _ _ i j

/-- Product probability measure on the $L$ independent even-layer weight arrays with i.i.d.
$\mathrm{Unif}[-1, 1]$ entries. -/
noncomputable def evenLayerUnifMeasure {L : ℕ} (d : Fin (L + 1) → ℕ) (m : Fin L → ℕ) :
    Measure (∀ ℓ : Fin L, Fin (d ℓ.succ) → Fin (2 * (d ℓ.castSucc * m ℓ)) → ℝ) :=
  Measure.pi fun ℓ ↦ matrixUnifMeasure (d ℓ.succ) (2 * (d ℓ.castSucc * m ℓ))

theorem evenLayerUnifMeasure_def {L : ℕ} (d : Fin (L + 1) → ℕ) (m : Fin L → ℕ) :
    evenLayerUnifMeasure d m =
      Measure.pi (fun ℓ ↦ matrixUnifMeasure (d ℓ.succ) (2 * (d ℓ.castSucc * m ℓ))) := by rfl

/-- `evenLayerUnifMeasure d m` is a probability measure. -/
instance instIsProbabilityMeasureEvenLayerUnifMeasure {L : ℕ} (d : Fin (L + 1) → ℕ)
    (m : Fin L → ℕ) : IsProbabilityMeasure (evenLayerUnifMeasure d m) := by
  rw [evenLayerUnifMeasure_def]
  infer_instance

/-- Almost surely under `evenLayerUnifMeasure d m`, the assembled $2L$-layer candidate network
satisfies `CandInitAssump`. -/
theorem ae_candInitAssump_evenLayerUnifMeasure {L : ℕ} (d : Fin (L + 1) → ℕ) (m : Fin L → ℕ) :
    ∀ᵐ V ∂(evenLayerUnifMeasure d m), CandInitAssump (candInitFromEven d m V) := by
  have hentry : ∀ (ℓ : Fin L) (i : Fin (d ℓ.succ)) (j : Fin (2 * (d ℓ.castSucc * m ℓ))),
      ∀ᵐ V ∂(evenLayerUnifMeasure d m), |V ℓ i j| ≤ 1 := by
    intro ℓ i j
    have h1 : MeasurePreserving
        (Function.eval ℓ :
          (∀ ℓ' : Fin L, Fin (d ℓ'.succ) → Fin (2 * (d ℓ'.castSucc * m ℓ')) → ℝ) →
            Fin (d ℓ.succ) → Fin (2 * (d ℓ.castSucc * m ℓ)) → ℝ)
        (evenLayerUnifMeasure d m) (matrixUnifMeasure (d ℓ.succ) (2 * (d ℓ.castSucc * m ℓ))) := by
      rw [evenLayerUnifMeasure_def]
      exact MeasureTheory.measurePreserving_eval _ ℓ
    have h2 : MeasurePreserving
        (Function.eval i : (Fin (d ℓ.succ) → Fin (2 * (d ℓ.castSucc * m ℓ)) → ℝ) →
          Fin (2 * (d ℓ.castSucc * m ℓ)) → ℝ)
        (matrixUnifMeasure (d ℓ.succ) (2 * (d ℓ.castSucc * m ℓ)))
        (rsspMeasure (2 * (d ℓ.castSucc * m ℓ))) := by
      rw [matrixUnifMeasure_def]
      exact MeasureTheory.measurePreserving_eval _ i
    have hcoord := (h2.comp h1).quasiMeasurePreserving.ae (ae_coord_mem_Icc_rsspMeasure j.isLt)
    filter_upwards [hcoord] with V hV
    exact abs_le.mpr hV
  have hall : ∀ᵐ V ∂(evenLayerUnifMeasure d m),
      ∀ (ℓ : Fin L) (i : Fin (d ℓ.succ)) (j : Fin (2 * (d ℓ.castSucc * m ℓ))), |V ℓ i j| ≤ 1 := by
    simp_rw [ae_all_iff]
    exact hentry
  filter_upwards [hall] with V hV
  rw [candInitAssump_iff]
  intro ℓ
  refine ⟨fun i j ↦ candInitFromEven_odd_apply d m V ℓ i j,
    (matMaxNorm_le_iff zero_le_one).mpr fun i j ↦ ?_⟩
  rw [candInitFromEven_even_apply]
  exact hV ℓ _ _

end MatrixAndNetworkMeasures

/-! ### Probabilistic single-weight approximation -/

section SingleWeightProb

private theorem log_four_mul_le_three_mul_log {x : ℝ} (hx : 2 ≤ x) :
    Real.log (4 * x) ≤ 3 * Real.log x := by
  have hx0 : 0 < x := by linarith
  have hsq : (4 : ℝ) ≤ x ^ 2 := by nlinarith
  have h4x : 4 * x ≤ x ^ (3 : ℕ) := by
    calc 4 * x ≤ x ^ 2 * x := by nlinarith
      _ = x ^ (3 : ℕ) := by ring
  have hlog := Real.log_le_log (by positivity) h4x
  simpa [Real.log_pow] using hlog

private theorem one_le_two_mul_log {x : ℝ} (hx : 2 ≤ x) :
    1 ≤ 2 * Real.log x := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hle : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  linarith

private theorem absorb_log_four_k1 {x ε K : ℝ} (hx : 2 ≤ x) (hε0 : 0 ≤ ε)
    (hK : 216 * (Real.log x / Real.log (5 / 4 + ε / 2)) ≤ K) :
    72 * (Real.log (4 * x) / Real.log (5 / 4 + ε / 2)) ≤ K := by
  have hden : 0 < Real.log (5 / 4 + ε / 2) := by
    rw [← growthRate_def]; exact log_growthRate_pos hε0
  have hnum := log_four_mul_le_three_mul_log hx
  have hdiv : Real.log (4 * x) / Real.log (5 / 4 + ε / 2) ≤
      3 * (Real.log x / Real.log (5 / 4 + ε / 2)) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hnum hden.le
  linarith

private theorem absorb_log_four_k2 {x ε K : ℝ} (hx : 2 ≤ x) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hK : 240 * (Real.log x / (1 + ε)) ≤ K) :
    16 * Real.log (4 * x) / (1 + ε) + 48 ≤ K := by
  have h1e : 0 < 1 + ε := by linarith
  have hlog_ge : 1 ≤ 2 * Real.log x := one_le_two_mul_log hx
  have hnum := log_four_mul_le_three_mul_log hx
  have h1 : 16 * Real.log (4 * x) / (1 + ε) ≤ 48 * (Real.log x / (1 + ε)) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) h1e.le
  have h48 : (48 : ℝ) ≤ 192 * (Real.log x / (1 + ε)) := by
    rw [← mul_div_assoc, le_div_iff₀ h1e]
    nlinarith
  linarith

private theorem appendVec_halves {n : ℕ} (v : Fin (2 * n) → ℝ) :
    appendVec (fun k : Fin n ↦ v ⟨k.1, by omega⟩) (fun k : Fin n ↦ v ⟨n + k.1, by omega⟩) = v := by
  ext i
  by_cases hi : i.1 < n
  · rw [appendVec_apply_lt _ _ i hi]
  · rw [appendVec_apply_ge _ _ i (by omega)]
    exact congrArg v (by ext; dsimp only; omega)

/-- Probabilistic single-weight approximation bound: for $n = K_1 + K_2$ with
$K_1 \ge 216 \log(\eta^{-1}) / \log(5/4 + \varepsilon/2)$,
$K_2 \ge 240 \log(\eta^{-1}) / (1 + \varepsilon)$, and $v \sim \mathrm{Unif}[-1, 1]^{2n}$, with
probability at least $1 - (\exp(-K_2 (1 + \varepsilon)^2 / (8 (3 - \varepsilon)^2)) +
\exp(-K_1 / 18))$, every weight $w \in [-1/2, 1/2]$ admits a pruning mask $s \in \{0, 1\}^{2n}$
and perturbation $y \in [-\varepsilon, \varepsilon]^{2n}$ achieving uniform approximation error
$< \eta$ on $|x| \le 1$. -/
theorem single_weight_prob_bound {K₁ K₂ : ℕ} {ε η : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη0 : 0 < η)
    (hK₁_ge : 216 * (Real.log (1 / η) / Real.log (5 / 4 + ε / 2)) ≤ (K₁ : ℝ))
    (hK₂_ge : 240 * (Real.log (1 / η) / (1 + ε)) ≤ (K₂ : ℝ)) :
    1 - (Real.exp (-(K₂ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) +
          Real.exp (-(K₁ : ℝ) / 18)) ≤
      (rsspMeasure (2 * (K₁ + K₂))).real
        {v | ∀ w ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
          ∃ s : Fin (2 * (K₁ + K₂)) → Bool, ∃ y : Fin (2 * (K₁ + K₂)) → ℝ,
            (∀ i : Fin (2 * (K₁ + K₂)), y i ∈ Set.Icc (-ε) ε) ∧
            (∀ x : ℝ, |x| ≤ 1 →
              |w * x - ∑ i : Fin (2 * (K₁ + K₂)),
                (v i + y i) *
                  relu ((if i.1 < K₁ + K₂ then (1 : ℝ) else -1) * maskVal (s i) * x)| < η) ∧
            sSup ((fun x : ℝ ↦
              |w * x - ∑ i : Fin (2 * (K₁ + K₂)),
                (v i + y i) *
                  relu ((if i.1 < K₁ + K₂ then (1 : ℝ) else -1) * maskVal (s i) * x)|) ''
              {x : ℝ | |x| ≤ 1}) < η} := by
  let n : ℕ := K₁ + K₂
  by_cases hη_half : 1 / 2 < η
  · have huniv : {v : Fin (2 * n) → ℝ | ∀ w ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
        ∃ s : Fin (2 * n) → Bool, ∃ y : Fin (2 * n) → ℝ,
          (∀ i : Fin (2 * n), y i ∈ Set.Icc (-ε) ε) ∧
          (∀ x : ℝ, |x| ≤ 1 →
            |w * x - ∑ i : Fin (2 * n),
              (v i + y i) *
                relu ((if i.1 < n then (1 : ℝ) else -1) * maskVal (s i) * x)| < η) ∧
          sSup ((fun x : ℝ ↦
            |w * x - ∑ i : Fin (2 * n),
              (v i + y i) *
                relu ((if i.1 < n then (1 : ℝ) else -1) * maskVal (s i) * x)|) ''
            {x : ℝ | |x| ≤ 1}) < η} = Set.univ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro w hw
      refine ⟨fun _ ↦ false, fun _ ↦ 0, fun _ ↦ ⟨by linarith, hε0⟩, ?_, ?_⟩
      · intro x hx
        have hzero : (∑ i : Fin (2 * n), (v i + 0) *
            relu ((if i.1 < n then (1 : ℝ) else -1) * maskVal false * x)) = 0 := by
          simp [maskVal_false, relu_zero]
        rw [hzero, sub_zero, abs_mul]
        have hw_abs : |w| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hw.1], hw.2⟩
        have hmul : |w| * |x| ≤ 1 / 2 := by nlinarith [abs_nonneg w, abs_nonneg x]
        linarith
      · have hne : ((fun x : ℝ ↦
            |w * x - ∑ i : Fin (2 * n), (v i + 0) *
              relu ((if i.1 < n then (1 : ℝ) else -1) * maskVal false * x)|) ''
            {x : ℝ | |x| ≤ 1}).Nonempty := ⟨_, ⟨0, by norm_num, rfl⟩⟩
        have hle : sSup ((fun x : ℝ ↦
            |w * x - ∑ i : Fin (2 * n), (v i + 0) *
              relu ((if i.1 < n then (1 : ℝ) else -1) * maskVal false * x)|) ''
            {x : ℝ | |x| ≤ 1}) ≤ 1 / 2 := by
          refine csSup_le hne ?_
          rintro _ ⟨x, hx, rfl⟩
          dsimp only
          have hzero : (∑ i : Fin (2 * n), (v i + 0) *
              relu ((if i.1 < n then (1 : ℝ) else -1) * maskVal false * x)) = 0 := by
            simp [maskVal_false, relu_zero]
          rw [hzero, sub_zero, abs_mul]
          have hw_abs : |w| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hw.1], hw.2⟩
          have hx' : |x| ≤ 1 := hx
          nlinarith [abs_nonneg w, abs_nonneg x]
        linarith
    change _ ≤ (rsspMeasure (2 * n)).real _
    rw [huniv, probReal_univ]
    have h1 := (Real.exp_pos (-(K₂ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2))).le
    have h2 := (Real.exp_pos (-(K₁ : ℝ) / 18)).le
    linarith
  · push Not at hη_half
    have h2le : (2 : ℝ) ≤ 1 / η := by rw [le_div_iff₀ hη0]; linarith
    let η' : ℝ := η / 4
    have hη'0 : 0 < η' := by dsimp only [η']; linarith
    have hη'1 : η' < 1 := by dsimp only [η']; linarith
    have hdiv_eq : 1 / η' = 4 * (1 / η) := by dsimp only [η']; field_simp
    have hK₁' : 72 * (Real.log (1 / η') / Real.log (5 / 4 + ε / 2)) ≤ (K₁ : ℝ) := by
      rw [hdiv_eq]
      exact absorb_log_four_k1 h2le hε0 hK₁_ge
    have hK₂' : 16 * Real.log (1 / η') / (1 + ε) + 48 ≤ (K₂ : ℝ) := by
      rw [hdiv_eq]
      exact absorb_log_four_k2 h2le hε0 hε1 hK₂_ge
    let f₁ : Fin n → Fin (2 * n) := fun k ↦ ⟨k.1, by omega⟩
    let f₂ : Fin n → Fin (2 * n) := fun k ↦ ⟨n + k.1, by omega⟩
    let p₁ : (Fin (2 * n) → ℝ) → (Fin n → ℝ) := fun v k ↦ v (f₁ k)
    let p₂ : (Fin (2 * n) → ℝ) → (Fin n → ℝ) := fun v k ↦ v (f₂ k)
    have hmp₁ : MeasurePreserving p₁ (rsspMeasure (2 * n)) (rsspMeasure n) := by
      rw [rsspMeasure_def]
      exact measurePreserving_comp_injective f₁ fun k₁ k₂ h ↦ by
        have hval : (f₁ k₁).1 = (f₁ k₂).1 := congrArg Fin.val h
        exact Fin.ext hval
    have hmp₂ : MeasurePreserving p₂ (rsspMeasure (2 * n)) (rsspMeasure n) := by
      rw [rsspMeasure_def]
      exact measurePreserving_comp_injective f₂ fun k₁ k₂ h ↦ by
        have hval : (f₂ k₁).1 = (f₂ k₂).1 := congrArg Fin.val h
        exact Fin.ext (Nat.add_left_cancel hval)
    let A : Set (Fin n → ℝ) := {x | 1 - η' ≤ coveredFraction x ε η'}
    have hA_meas : MeasurableSet A :=
      measurableSet_le measurable_const (measurable_coveredFraction hε0 η')
    have hA_prob := perturbed_rssp_bound_coveredFraction_half hε0 hε1 hη'0 hη'1 hK₁' hK₂'
    have hA_compl : (rsspMeasure n).real Aᶜ ≤
        (1 / 2) * (Real.exp (-(K₂ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) +
          Real.exp (-(K₁ : ℝ) / 18)) := by
      rw [probReal_compl_eq_one_sub hA_meas]; linarith
    let E : Fin 2 → Set (Fin (2 * n) → ℝ) := fun b ↦ if b.1 = 0 then p₁ ⁻¹' A else p₂ ⁻¹' A
    have hE_meas : ∀ b : Fin 2, MeasurableSet (E b) := fun b ↦ by
      fin_cases b
      · exact hA_meas.preimage hmp₁.measurable
      · exact hA_meas.preimage hmp₂.measurable
    have hE_compl : ∀ b : Fin 2, (rsspMeasure (2 * n)).real (E b)ᶜ ≤
        (1 / 2) * (Real.exp (-(K₂ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) +
          Real.exp (-(K₁ : ℝ) / 18)) := fun b ↦ by
      fin_cases b
      · simpa only [E, Fin.isValue, Fin.val_zero, ↓reduceIte, ← Set.preimage_compl,
          hmp₁.measureReal_preimage hA_meas.compl.nullMeasurableSet] using hA_compl
      · simpa only [E, Fin.isValue, Fin.val_one, one_ne_zero, ↓reduceIte, ← Set.preimage_compl,
          hmp₂.measureReal_preimage hA_meas.compl.nullMeasurableSet] using hA_compl
    have hinter_prob := measureReal_iInter_ge_of_compl_le hE_meas hE_compl
    have hsum2 : (∑ _b : Fin 2,
        (1 / 2 : ℝ) * (Real.exp (-(K₂ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) +
          Real.exp (-(K₁ : ℝ) / 18))) =
        Real.exp (-(K₂ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) + Real.exp (-(K₁ : ℝ) / 18) := by
      rw [Fin.sum_univ_two]; ring
    rw [hsum2] at hinter_prob
    refine hinter_prob.trans (measureReal_mono fun v hv w hw ↦ ?_)
    have hv₁_cf : 1 - η' ≤ coveredFraction (p₁ v) ε η' := by
      have h0 := Set.mem_iInter.mp hv 0; simpa [E, A] using h0
    have hv₂_cf : 1 - η' ≤ coveredFraction (p₂ v) ε η' := by
      have h1 := Set.mem_iInter.mp hv 1; simpa [E, A] using h1
    have h2η' : 2 * η' = η / 2 := by dsimp only [η']; ring
    have hv₁ : ∀ z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
        HasPerturbedSubsetApprox (p₁ v) ε (η / 2) z := by
      rw [← h2η']
      exact forall_hasPerturbedSubsetApprox_two_mul_of_coveredFraction
        (p₁ v) hε0 hη'0.le hη'1 hv₁_cf
    have hv₂ : ∀ z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
        HasPerturbedSubsetApprox (p₂ v) ε (η / 2) z := by
      rw [← h2η']
      exact forall_hasPerturbedSubsetApprox_two_mul_of_coveredFraction
        (p₂ v) hε0 hη'0.le hη'1 hv₂_cf
    obtain ⟨s, y, hy, hbound⟩ := single_weight_of_subset_approx (p₁ v) (p₂ v) hη0 hv₁ hv₂ w hw
    have happ : appendVec (p₁ v) (p₂ v) = v := appendVec_halves v
    simp only [happ] at hbound
    refine ⟨s, y, hy, fun x hx ↦ (hbound x hx).trans_lt (half_lt_self hη0), ?_⟩
    have hne : ((fun x : ℝ ↦
        |w * x - ∑ i : Fin (2 * n),
          (v i + y i) * relu ((if i.1 < n then (1 : ℝ) else -1) * maskVal (s i) * x)|) ''
        {x : ℝ | |x| ≤ 1}).Nonempty :=
      ⟨_, ⟨0, by norm_num, rfl⟩⟩
    have hsSup_le : sSup ((fun x : ℝ ↦
        |w * x - ∑ i : Fin (2 * n),
          (v i + y i) * relu ((if i.1 < n then (1 : ℝ) else -1) * maskVal (s i) * x)|) ''
        {x : ℝ | |x| ≤ 1}) ≤ η / 2 :=
      csSup_le hne (by rintro _ ⟨x, hx, rfl⟩; exact hbound x hx)
    exact hsSup_le.trans_lt (half_lt_self hη0)

/-- Three-term failure probability corollary of `single_weight_prob_bound`. -/
theorem single_weight_prob_bound_paper {K₁ K₂ : ℕ} {ε η : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη0 : 0 < η)
    (hK₁_ge : 216 * (Real.log (1 / η) / Real.log (5 / 4 + ε / 2)) ≤ (K₁ : ℝ))
    (hK₂_ge : 240 * (Real.log (1 / η) / (1 + ε)) ≤ (K₂ : ℝ)) :
    1 - (Real.exp (-(K₂ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) +
          Real.exp (-(K₁ : ℝ) / 18) + Real.exp (-max ε η * (K₁ : ℝ))) ≤
      (rsspMeasure (2 * (K₁ + K₂))).real
        {v | ∀ w ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
          ∃ s : Fin (2 * (K₁ + K₂)) → Bool, ∃ y : Fin (2 * (K₁ + K₂)) → ℝ,
            (∀ i : Fin (2 * (K₁ + K₂)), y i ∈ Set.Icc (-ε) ε) ∧
            (∀ x : ℝ, |x| ≤ 1 →
              |w * x - ∑ i : Fin (2 * (K₁ + K₂)),
                (v i + y i) *
                  relu ((if i.1 < K₁ + K₂ then (1 : ℝ) else -1) * maskVal (s i) * x)| < η) ∧
            sSup ((fun x : ℝ ↦
              |w * x - ∑ i : Fin (2 * (K₁ + K₂)),
                (v i + y i) *
                  relu ((if i.1 < K₁ + K₂ then (1 : ℝ) else -1) * maskVal (s i) * x)|) ''
              {x : ℝ | |x| ≤ 1}) < η} := by
  have h := single_weight_prob_bound hε0 hε1 hη0 hK₁_ge hK₂_ge
  have hpos := (Real.exp_pos (-max ε η * (K₁ : ℝ))).le
  linarith

end SingleWeightProb

/-! ### Probabilistic single-layer approximation (repaired) -/

section SingleLayerProb

private theorem single_layer_block_event_prob {d₁ d₂ k₁ k₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) {ε η : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (h2le : (2 : ℝ) ≤ (d₁ : ℝ) * (d₂ : ℝ) / η)
    (hk₁_ge : 216 * (Real.log ((d₁ : ℝ) * (d₂ : ℝ) / η) / Real.log (5 / 4 + ε / 2)) ≤ (k₁ : ℝ))
    (hk₂_ge : 240 * (Real.log ((d₁ : ℝ) * (d₂ : ℝ) / η) / (1 + ε)) ≤ (k₂ : ℝ)) :
    1 - (d₁ : ℝ) * (d₂ : ℝ) *
        (Real.exp (-(k₂ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) +
          Real.exp (-(k₁ : ℝ) / 18)) ≤
      (matrixUnifMeasure d₂ (2 * (d₁ * (k₁ + k₂)))).real
        {V | ∀ (i : Fin d₂) (j : Fin d₁) (z : ℝ), z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) →
          HasPerturbedSubsetApprox (blockPos (Matrix.of V) i j) ε (η / (2 * d₁ * d₂)) z ∧
          HasPerturbedSubsetApprox (blockNeg (Matrix.of V) i j) ε (η / (2 * d₁ * d₂)) z} := by
  let m : ℕ := k₁ + k₂
  let η' : ℝ := η / (4 * d₁ * d₂)
  have hd₁_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hd₂_pos : (0 : ℝ) < d₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hd₁_ge1 : (1 : ℝ) ≤ d₁ := by exact_mod_cast hd₁
  have hd₂_ge1 : (1 : ℝ) ≤ d₂ := by exact_mod_cast hd₂
  have hη'0 : 0 < η' := by dsimp only [η']; positivity
  have hη'1 : η' < 1 := by
    dsimp only [η']
    rw [div_lt_one (by positivity)]
    nlinarith
  have hdiv_eq : 1 / η' = 4 * ((d₁ : ℝ) * (d₂ : ℝ) / η) := by dsimp only [η']; field_simp
  have hk₁' : 72 * (Real.log (1 / η') / Real.log (5 / 4 + ε / 2)) ≤ (k₁ : ℝ) := by
    rw [hdiv_eq]
    exact absorb_log_four_k1 h2le hε0 hk₁_ge
  have hk₂' : 16 * Real.log (1 / η') / (1 + ε) + 48 ≤ (k₂ : ℝ) := by
    rw [hdiv_eq]
    exact absorb_log_four_k2 h2le hε0 hε1 hk₂_ge
  let A : Set (Fin m → ℝ) := {x | 1 - η' ≤ coveredFraction x ε η'}
  have hA_meas : MeasurableSet A :=
    measurableSet_le measurable_const (measurable_coveredFraction hε0 η')
  have hA_prob := perturbed_rssp_bound_coveredFraction_half hε0 hε1 hη'0 hη'1 hk₁' hk₂'
  have hA_compl : (rsspMeasure m).real Aᶜ ≤
      (1 / 2) * (Real.exp (-(k₂ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) +
        Real.exp (-(k₁ : ℝ) / 18)) := by
    rw [probReal_compl_eq_one_sub hA_meas]; linarith
  let E : (Fin d₂ × Fin d₁ × Bool) → Set (Fin d₂ → Fin (2 * (d₁ * m)) → ℝ) :=
    fun q ↦ if q.2.2 then (fun V ↦ blockPos (Matrix.of V) q.1 q.2.1) ⁻¹' A
      else (fun V ↦ blockNeg (Matrix.of V) q.1 q.2.1) ⁻¹' A
  have hE_meas : ∀ q, MeasurableSet (E q) := fun ⟨i, j, b⟩ ↦ by
    cases b
    · exact hA_meas.preimage (measurePreserving_blockNeg i j).measurable
    · exact hA_meas.preimage (measurePreserving_blockPos i j).measurable
  have hE_compl : ∀ q, (matrixUnifMeasure d₂ (2 * (d₁ * m))).real (E q)ᶜ ≤
      (1 / 2) * (Real.exp (-(k₂ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) +
        Real.exp (-(k₁ : ℝ) / 18)) := fun ⟨i, j, b⟩ ↦ by
    cases b
    · simpa only [E, Bool.false_eq_true, ↓reduceIte, ← Set.preimage_compl,
        (measurePreserving_blockNeg i j).measureReal_preimage hA_meas.compl.nullMeasurableSet]
        using hA_compl
    · simpa only [E, ↓reduceIte, ← Set.preimage_compl,
        (measurePreserving_blockPos i j).measureReal_preimage hA_meas.compl.nullMeasurableSet]
        using hA_compl
  have hinter := measureReal_iInter_ge_of_compl_le hE_meas hE_compl
  have hsum_eq : (∑ _q : Fin d₂ × Fin d₁ × Bool,
      (1 / 2 : ℝ) * (Real.exp (-(k₂ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) +
        Real.exp (-(k₁ : ℝ) / 18))) =
      (d₁ : ℝ) * (d₂ : ℝ) * (Real.exp (-(k₂ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) +
        Real.exp (-(k₁ : ℝ) / 18)) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [hsum_eq] at hinter
  refine hinter.trans (measureReal_mono fun V hV i j z hz ↦ ?_)
  have h2η' : 2 * η' = η / (2 * d₁ * d₂) := by dsimp only [η']; field_simp; ring
  have hpos : 1 - η' ≤ coveredFraction (blockPos (Matrix.of V) i j) ε η' := by
    have hq := Set.mem_iInter.mp hV (i, j, true); simpa [E, A] using hq
  have hneg : 1 - η' ≤ coveredFraction (blockNeg (Matrix.of V) i j) ε η' := by
    have hq := Set.mem_iInter.mp hV (i, j, false); simpa [E, A] using hq
  rw [← h2η']
  exact ⟨forall_hasPerturbedSubsetApprox_two_mul_of_coveredFraction _ hε0 hη'0.le hη'1 hpos z hz,
    forall_hasPerturbedSubsetApprox_two_mul_of_coveredFraction _ hε0 hη'0.le hη'1 hneg z hz⟩

/-- Probabilistic single-layer $\ell_1$ approximation bound with exact hidden width
$2 d_1 (k_1 + k_2)$ (i.e. $K_1 = d_1 k_1$, $K_2 = d_1 k_2$) and per-block counts
$k_1 \ge 216 \log(d_1 d_2 / \eta) / \log(5/4 + \varepsilon/2)$,
$k_2 \ge 240 \log(d_1 d_2 / \eta) / (1 + \varepsilon)$: with probability at least
$1 - d_1 d_2 (\exp(-k_2 (1 + \varepsilon)^2 / (8 (3 - \varepsilon)^2)) + \exp(-k_1 / 18))$,
every target matrix $W \in \mathbb{R}^{d_2 \times d_1}$ with $\|W\|_{\max} \le 1/2$ is
approximated to within $\eta$ in $\ell_1$ norm uniformly on $\|x\|_\infty \le 1$. -/
theorem single_layer_prob_bound {d₁ d₂ k₁ k₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (U : Matrix (Fin (2 * (d₁ * (k₁ + k₂)))) (Fin d₁) ℝ) {ε η : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hU : ∀ (h : Fin (2 * (d₁ * (k₁ + k₂)))) (j : Fin d₁),
      U h j = if h.1 < d₁ * (k₁ + k₂) then 1 else -1)
    (hk₁_ge : 216 * (Real.log ((d₁ : ℝ) * (d₂ : ℝ) / η) / Real.log (5 / 4 + ε / 2)) ≤ (k₁ : ℝ))
    (hk₂_ge : 240 * (Real.log ((d₁ : ℝ) * (d₂ : ℝ) / η) / (1 + ε)) ≤ (k₂ : ℝ)) :
    1 - (d₁ : ℝ) * (d₂ : ℝ) *
        (Real.exp (-(k₂ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) +
          Real.exp (-(k₁ : ℝ) / 18)) ≤
      (matrixUnifMeasure d₂ (2 * (d₁ * (k₁ + k₂)))).real
        {V | ∀ W : Matrix (Fin d₂) (Fin d₁) ℝ, matMaxNorm W ≤ 1 / 2 →
          ∃ (S : Matrix (Fin d₂) (Fin (2 * (d₁ * (k₁ + k₂)))) Bool)
            (B : Matrix (Fin (2 * (d₁ * (k₁ + k₂)))) (Fin d₁) Bool)
            (Y : Matrix (Fin d₂) (Fin (2 * (d₁ * (k₁ + k₂)))) ℝ),
            matMaxNorm Y ≤ ε ∧
            (∀ x : Fin d₁ → ℝ, vecInfNorm x ≤ 1 →
              ∑ i : Fin d₂, |(W *ᵥ x) i - prunedTwoLayerLayer U (Matrix.of V) S B Y x i| < η) ∧
            sSup ((fun x : Fin d₁ → ℝ ↦
              ∑ i : Fin d₂, |(W *ᵥ x) i - prunedTwoLayerLayer U (Matrix.of V) S B Y x i|) ''
              {x : Fin d₁ → ℝ | vecInfNorm x ≤ 1}) < η} := by
  by_cases h2le : (2 : ℝ) ≤ (d₁ : ℝ) * (d₂ : ℝ) / η
  · refine (single_layer_block_event_prob hd₁ hd₂ hε0 hε1 hη0 hη1 h2le hk₁_ge hk₂_ge).trans
      (measureReal_mono fun V hV W hW ↦ ?_)
    obtain ⟨S, B, Y, hY, herr⟩ := single_layer_of_block_approx U (Matrix.of V) W hε0 hη0 hU hW hV
    refine ⟨S, B, Y, hY, herr, ?_⟩
    have hcont : Continuous (fun x : Fin d₁ → ℝ ↦
        ∑ i : Fin d₂, |(W *ᵥ x) i - prunedTwoLayerLayer U (Matrix.of V) S B Y x i|) :=
      continuous_finset_sum_real Finset.univ fun i _ ↦ continuous_abs.comp
        (((continuous_apply i).comp (continuous_mulVec_const W)).sub
          ((continuous_apply i).comp (continuous_prunedTwoLayerLayer U (Matrix.of V) S B Y)))
    exact sSup_image_lt_of_continuous_of_forall_lt isCompact_vecInfNorm_unitBall
      nonempty_vecInfNorm_unitBall hcont.continuousOn herr
  · push Not at h2le
    have hd12_lt : (d₁ : ℝ) * (d₂ : ℝ) < 2 * η := (div_lt_iff₀ hη0).mp h2le
    have huniv : {V : Fin d₂ → Fin (2 * (d₁ * (k₁ + k₂))) → ℝ |
        ∀ W : Matrix (Fin d₂) (Fin d₁) ℝ, matMaxNorm W ≤ 1 / 2 →
          ∃ (S : Matrix (Fin d₂) (Fin (2 * (d₁ * (k₁ + k₂)))) Bool)
            (B : Matrix (Fin (2 * (d₁ * (k₁ + k₂)))) (Fin d₁) Bool)
            (Y : Matrix (Fin d₂) (Fin (2 * (d₁ * (k₁ + k₂)))) ℝ),
            matMaxNorm Y ≤ ε ∧
            (∀ x : Fin d₁ → ℝ, vecInfNorm x ≤ 1 →
              ∑ i : Fin d₂, |(W *ᵥ x) i - prunedTwoLayerLayer U (Matrix.of V) S B Y x i| < η) ∧
            sSup ((fun x : Fin d₁ → ℝ ↦
              ∑ i : Fin d₂, |(W *ᵥ x) i - prunedTwoLayerLayer U (Matrix.of V) S B Y x i|) ''
              {x : Fin d₁ → ℝ | vecInfNorm x ≤ 1}) < η} = Set.univ := by
      ext V
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro W hW
      let S₀ : Matrix (Fin d₂) (Fin (2 * (d₁ * (k₁ + k₂)))) Bool := Matrix.of fun _ _ ↦ false
      let B₀ : Matrix (Fin (2 * (d₁ * (k₁ + k₂)))) (Fin d₁) Bool := Matrix.of fun _ _ ↦ false
      have hzero_net : ∀ x : Fin d₁ → ℝ, prunedTwoLayerLayer U (Matrix.of V) S₀ B₀ 0 x = 0 := by
        intro x; ext i
        rw [prunedTwoLayerLayer_def]
        simp [S₀, mulVec, dotProduct, applyMaskPerturb_apply, maskVal_false]
      have herr : ∀ x : Fin d₁ → ℝ, vecInfNorm x ≤ 1 →
          ∑ i : Fin d₂, |(W *ᵥ x) i - prunedTwoLayerLayer U (Matrix.of V) S₀ B₀ 0 x i| < η := by
        intro x hx
        have hle : ∑ i : Fin d₂,
            |(W *ᵥ x) i - prunedTwoLayerLayer U (Matrix.of V) S₀ B₀ 0 x i| ≤
              (d₁ : ℝ) * (d₂ : ℝ) / 2 := by
          simp_rw [hzero_net x, Pi.zero_apply, sub_zero]
          have hrow : ∀ i : Fin d₂, |(W *ᵥ x) i| ≤ (d₁ : ℝ) / 2 := fun i ↦ by
            calc |(W *ᵥ x) i| = |∑ j : Fin d₁, W i j * x j| := rfl
              _ ≤ ∑ j : Fin d₁, |W i j * x j| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _j : Fin d₁, (1 / 2 : ℝ) := by
                refine Finset.sum_le_sum fun j _ ↦ ?_
                rw [abs_mul]
                have hWij : |W i j| ≤ 1 / 2 := (abs_entry_le_matMaxNorm W i j).trans hW
                have hxj : |x j| ≤ 1 := (abs_apply_le_vecInfNorm x j).trans hx
                nlinarith [abs_nonneg (W i j), abs_nonneg (x j)]
              _ = (d₁ : ℝ) / 2 := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                ring
          calc ∑ i : Fin d₂, |(W *ᵥ x) i| ≤ ∑ _i : Fin d₂, ((d₁ : ℝ) / 2) :=
                Finset.sum_le_sum fun i _ ↦ hrow i
            _ = (d₁ : ℝ) * (d₂ : ℝ) / 2 := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                ring
        linarith
      refine ⟨S₀, B₀, 0, by rw [matMaxNorm_zero]; exact hε0, herr, ?_⟩
      have hcont : Continuous (fun x : Fin d₁ → ℝ ↦
          ∑ i : Fin d₂, |(W *ᵥ x) i - prunedTwoLayerLayer U (Matrix.of V) S₀ B₀ 0 x i|) :=
        continuous_finset_sum_real Finset.univ fun i _ ↦ continuous_abs.comp
          (((continuous_apply i).comp (continuous_mulVec_const W)).sub
            ((continuous_apply i).comp (continuous_prunedTwoLayerLayer U (Matrix.of V) S₀ B₀ 0)))
      exact sSup_image_lt_of_continuous_of_forall_lt isCompact_vecInfNorm_unitBall
        nonempty_vecInfNorm_unitBall hcont.continuousOn herr
    rw [huniv, probReal_univ]
    have hnn : 0 ≤ (d₁ : ℝ) * (d₂ : ℝ) *
        (Real.exp (-(k₂ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) +
          Real.exp (-(k₁ : ℝ) / 18)) := by positivity
    linarith

/-- Corollary of `single_layer_prob_bound` in $\ell_\infty$ norm. -/
theorem single_layer_vecInfNorm_prob_bound {d₁ d₂ k₁ k₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (U : Matrix (Fin (2 * (d₁ * (k₁ + k₂)))) (Fin d₁) ℝ) {ε η : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hU : ∀ (h : Fin (2 * (d₁ * (k₁ + k₂)))) (j : Fin d₁),
      U h j = if h.1 < d₁ * (k₁ + k₂) then 1 else -1)
    (hk₁_ge : 216 * (Real.log ((d₁ : ℝ) * (d₂ : ℝ) / η) / Real.log (5 / 4 + ε / 2)) ≤ (k₁ : ℝ))
    (hk₂_ge : 240 * (Real.log ((d₁ : ℝ) * (d₂ : ℝ) / η) / (1 + ε)) ≤ (k₂ : ℝ)) :
    1 - (d₁ : ℝ) * (d₂ : ℝ) *
        (Real.exp (-(k₂ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) +
          Real.exp (-(k₁ : ℝ) / 18)) ≤
      (matrixUnifMeasure d₂ (2 * (d₁ * (k₁ + k₂)))).real
        {V | ∀ W : Matrix (Fin d₂) (Fin d₁) ℝ, matMaxNorm W ≤ 1 / 2 →
          ∃ (S : Matrix (Fin d₂) (Fin (2 * (d₁ * (k₁ + k₂)))) Bool)
            (B : Matrix (Fin (2 * (d₁ * (k₁ + k₂)))) (Fin d₁) Bool)
            (Y : Matrix (Fin d₂) (Fin (2 * (d₁ * (k₁ + k₂)))) ℝ),
            matMaxNorm Y ≤ ε ∧
            (∀ x : Fin d₁ → ℝ, vecInfNorm x ≤ 1 →
              vecInfNorm (W *ᵥ x - prunedTwoLayerLayer U (Matrix.of V) S B Y x) < η) ∧
            sSup ((fun x : Fin d₁ → ℝ ↦
              vecInfNorm (W *ᵥ x - prunedTwoLayerLayer U (Matrix.of V) S B Y x)) ''
              {x : Fin d₁ → ℝ | vecInfNorm x ≤ 1}) < η} := by
  refine (single_layer_prob_bound hd₁ hd₂ U hε0 hε1 hη0 hη1 hU hk₁_ge hk₂_ge).trans
    (measureReal_mono fun V hV W hW ↦ ?_)
  obtain ⟨S, B, Y, hY, herr, _⟩ := hV W hW
  have hinf : ∀ x : Fin d₁ → ℝ, vecInfNorm x ≤ 1 →
      vecInfNorm (W *ᵥ x - prunedTwoLayerLayer U (Matrix.of V) S B Y x) < η := fun x hx ↦
    (vecInfNorm_le_sum_abs _).trans_lt (herr x hx)
  refine ⟨S, B, Y, hY, hinf, ?_⟩
  have hcont : Continuous (fun x : Fin d₁ → ℝ ↦
      vecInfNorm (W *ᵥ x - prunedTwoLayerLayer U (Matrix.of V) S B Y x)) :=
    continuous_vecInfNorm.comp
      ((continuous_mulVec_const W).sub (continuous_prunedTwoLayerLayer U (Matrix.of V) S B Y))
  exact sSup_image_lt_of_continuous_of_forall_lt isCompact_vecInfNorm_unitBall
    nonempty_vecInfNorm_unitBall hcont.continuousOn hinf

/-- Corollary of `single_layer_prob_bound` in Euclidean ($\ell_2$) norm. -/
theorem single_layer_vecTwoNorm_prob_bound {d₁ d₂ k₁ k₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (U : Matrix (Fin (2 * (d₁ * (k₁ + k₂)))) (Fin d₁) ℝ) {ε η : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hU : ∀ (h : Fin (2 * (d₁ * (k₁ + k₂)))) (j : Fin d₁),
      U h j = if h.1 < d₁ * (k₁ + k₂) then 1 else -1)
    (hk₁_ge : 216 * (Real.log ((d₁ : ℝ) * (d₂ : ℝ) / η) / Real.log (5 / 4 + ε / 2)) ≤ (k₁ : ℝ))
    (hk₂_ge : 240 * (Real.log ((d₁ : ℝ) * (d₂ : ℝ) / η) / (1 + ε)) ≤ (k₂ : ℝ)) :
    1 - (d₁ : ℝ) * (d₂ : ℝ) *
        (Real.exp (-(k₂ : ℝ) * (1 + ε) ^ 2 / (8 * (3 - ε) ^ 2)) +
          Real.exp (-(k₁ : ℝ) / 18)) ≤
      (matrixUnifMeasure d₂ (2 * (d₁ * (k₁ + k₂)))).real
        {V | ∀ W : Matrix (Fin d₂) (Fin d₁) ℝ, matMaxNorm W ≤ 1 / 2 →
          ∃ (S : Matrix (Fin d₂) (Fin (2 * (d₁ * (k₁ + k₂)))) Bool)
            (B : Matrix (Fin (2 * (d₁ * (k₁ + k₂)))) (Fin d₁) Bool)
            (Y : Matrix (Fin d₂) (Fin (2 * (d₁ * (k₁ + k₂)))) ℝ),
            matMaxNorm Y ≤ ε ∧
            (∀ x : Fin d₁ → ℝ, vecInfNorm x ≤ 1 →
              vecTwoNorm (W *ᵥ x - prunedTwoLayerLayer U (Matrix.of V) S B Y x) < η) ∧
            sSup ((fun x : Fin d₁ → ℝ ↦
              vecTwoNorm (W *ᵥ x - prunedTwoLayerLayer U (Matrix.of V) S B Y x)) ''
              {x : Fin d₁ → ℝ | vecInfNorm x ≤ 1}) < η} := by
  refine (single_layer_prob_bound hd₁ hd₂ U hε0 hε1 hη0 hη1 hU hk₁_ge hk₂_ge).trans
    (measureReal_mono fun V hV W hW ↦ ?_)
  obtain ⟨S, B, Y, hY, herr, _⟩ := hV W hW
  have htwo : ∀ x : Fin d₁ → ℝ, vecInfNorm x ≤ 1 →
      vecTwoNorm (W *ᵥ x - prunedTwoLayerLayer U (Matrix.of V) S B Y x) < η := fun x hx ↦
    (vecTwoNorm_le_sum_abs _).trans_lt (herr x hx)
  refine ⟨S, B, Y, hY, htwo, ?_⟩
  have hcont : Continuous (fun x : Fin d₁ → ℝ ↦
      vecTwoNorm (W *ᵥ x - prunedTwoLayerLayer U (Matrix.of V) S B Y x)) :=
    continuous_vecTwoNorm.comp
      ((continuous_mulVec_const W).sub (continuous_prunedTwoLayerLayer U (Matrix.of V) S B Y))
  exact sSup_image_lt_of_continuous_of_forall_lt isCompact_vecInfNorm_unitBall
    nonempty_vecInfNorm_unitBall hcont.continuousOn htwo

end SingleLayerProb

end Papers.arxiv_2210_16589

end
