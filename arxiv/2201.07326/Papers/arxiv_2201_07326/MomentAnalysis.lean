module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Automated Counting and Statistical Analysis of Labeled Trees with Degree Restrictions",
   arXiv:2201.07326, https://arxiv.org/abs/2201.07326. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.PruferCode
public import PaperLib.Combinatorics.LabeledTree.Cayley
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.UniformOn

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Statistical Moment Analysis of Vertex Degrees in Random Labeled Trees

This module formalizes the finite-`n` moment identities and asymptotic expansions for the
degree-count random variables $X_d(T)$ on uniformly random labeled trees on $n$ vertices, under
standard Lean axioms:

1. **Sample space and degree-count random variables**: `LabeledTree n` carries
   `uniformTreeMeasure n` over all $n^{n - 2}$ labeled trees on `Fin n` (`1 ≤ n`), together with
   `degreeCountNat n d`, `degreeCountRV n d`, leaf specialization (`d = 1`), and vertex partition
   over `Finset.Icc 1 n`.
2. **Prüfer multiplicity bridge and exact finite-`n` moments**: via `pruferTreeEquiv`, vertex
   degrees equal Prüfer multiplicities plus `1`, yielding exact closed-form formulas for the mean,
   second factorial moment, `variance`, and `covariance` of `(degreeCountRV n d₁)` and
   `(degreeCountRV n d₂)`.
3. **Asymptotic expectation, variance, and covariance**: `O(1)` asymptotic expansions for the mean
   (`degreeMeanCoeff`), variance (`degreeVarCoeff`, strictly positive for every `1 ≤ d`), and
   covariance (`degreeCovCoeff`, for all `d₁ ≠ d₂` and specialized to `1 < d₁ < d₂`).
4. **Limiting Pearson correlation and erratum counterexample**: convergence of `degreeCorr n d₁ d₂`
   to `degreeLimitingCorr d₁ d₂`, strict bound `|degreeLimitingCorr d₁ d₂| < 1` (`d₁ ≠ d₂`), and a
   counterexample at `(d₁, d₂) = (2, 3)` (`1 < d₁ < d₂`) refuting the unsimplified denominator
   printed in the source preprint.

## Main declarations

* `Papers.«arxiv-2201.07326».LabeledTree`, `Papers.«arxiv-2201.07326».uniformTreeMeasure`,
  `Papers.«arxiv-2201.07326».degreeCountNat`, `Papers.«arxiv-2201.07326».degreeCountRV`
* `Papers.«arxiv-2201.07326».pruferTreeEquiv`, `Papers.«arxiv-2201.07326».vertexDegreeProb`,
  `Papers.«arxiv-2201.07326».pairDegreeProb`, `Papers.«arxiv-2201.07326».integral_degreeCountRV`,
  `Papers.«arxiv-2201.07326».variance_degreeCountRV`,
  `Papers.«arxiv-2201.07326».covariance_degreeCountRV`
* `Papers.«arxiv-2201.07326».degreeMeanCoeff`, `Papers.«arxiv-2201.07326».degreeVarCoeff`,
  `Papers.«arxiv-2201.07326».degreeCovCoeff`, `Papers.«arxiv-2201.07326».degreeVarCoeff_pos`,
  `Papers.«arxiv-2201.07326».isBigO_integral_degreeCountRV_sub`,
  `Papers.«arxiv-2201.07326».isBigO_variance_degreeCountRV_sub`,
  `Papers.«arxiv-2201.07326».isBigO_covariance_degreeCountRV_sub`
* `Papers.«arxiv-2201.07326».degreeCorr`, `Papers.«arxiv-2201.07326».degreeLimitingCorr`,
  `Papers.«arxiv-2201.07326».degreeLimitingCorr_eq`, `Papers.«arxiv-2201.07326».tendsto_degreeCorr`,
  `Papers.«arxiv-2201.07326».abs_degreeLimitingCorr_lt_one`,
  `Papers.«arxiv-2201.07326».paperDisplayedCorr_lt_neg_one_two_three`,
  `Papers.«arxiv-2201.07326».tendsto_corr_ne_paperDisplayedCorr_two_three`

## Source correspondence

Source file: `main.tex` (`arXiv:2201.07326v2`, Part III):

* `main.tex:147-150`: `LabeledTree`, `uniformTreeMeasure`, `degreeCountNat`, `degreeCountRV`,
  `degreeCountNat_one_eq_ncard_leaves`, `sum_degreeCountNat_Icc`.
* `main.tex:160-169`: `degreeMeanCoeff`, `degreeVarCoeff`, `degreeVarCoeff_pos`,
  `isBigO_integral_degreeCountRV_sub`, `isBigO_variance_degreeCountRV_sub`.
* `main.tex:174-192`: `degreeCovCoeff`, `isBigO_covariance_degreeCountRV_sub`,
  `isBigO_covariance_degreeCountRV_sub_of_one_lt_lt`, `degreeCorr`, `degreeLimitingCorr`,
  `degreeLimitingCorr_eq`, `degreeLimitingCorr_eq_exp_neg_one`, `tendsto_degreeCorr`.

## Formalization notes

* `main.tex:181-191` (`arXiv:2201.07326v2`): in the displayed limiting correlation formula, pushing
  $(d_1 - 1)! (d_2 - 1)! e^2$ into the denominator square root wrote $\sqrt{(d_i - 1)!}$ instead of
  $(d_i - 1)!$ and omitted a factor of $e$ (compare `degreeLimitingCorr_eq` and
  `degreeLimitingCorr_eq_exp_neg_one`). At $(d_1, d_2) = (2, 3)$ ($1 < d_1 < d_2$), both radicand
  factors are strictly positive (`paperDisplayedCorr_radicand_pos_two_three`), yet the printed ratio
  evaluates below $-1$ (`paperDisplayedCorr_lt_neg_one_two_three`), violating Cauchy--Schwarz and
  differing from the true correlation limit (`tendsto_corr_ne_paperDisplayedCorr_two_three`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped ENNReal Topology

namespace Papers.arxiv_2201_07326

/-! ### 1. Sample Space, Uniform Tree Measure, and Degree-Count Random Variables -/

/-- The finite sample space of labeled trees on `Fin n`. -/
abbrev LabeledTree (n : ℕ) : Type := {T : SimpleGraph (Fin n) // T.IsTree}

noncomputable instance instFintypeLabeledTree (n : ℕ) : Fintype (LabeledTree n) :=
  @Subtype.fintype (SimpleGraph (Fin n)) SimpleGraph.IsTree
    (fun _ ↦ Classical.propDecidable _) inferInstance

instance instMeasurableSpaceLabeledTree (n : ℕ) : MeasurableSpace (LabeledTree n) := ⊤

instance instDiscreteMeasurableSpaceLabeledTree (n : ℕ) :
    DiscreteMeasurableSpace (LabeledTree n) := ⟨fun _ ↦ trivial⟩

/-- For `1 ≤ n`, the type `LabeledTree n` of labeled trees on `Fin n` is nonempty. -/
theorem nonempty_labeledTree_of_one_le {n : ℕ} (hn : 1 ≤ n) : Nonempty (LabeledTree n) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hpos : 0 < Nat.card (LabeledTree n) := by
    rw [SimpleGraph.natCard_isTree (Fin n), Nat.card_fin]
    exact Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
  exact (Nat.card_pos_iff.mp hpos).1

instance instNonemptyLabeledTree (n : ℕ) [NeZero n] : Nonempty (LabeledTree n) :=
  nonempty_labeledTree_of_one_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))

/-- Cayley's formula for `LabeledTree n`: for `1 ≤ n`, there are `n ^ (n - 2)` labeled trees on
`Fin n`. -/
theorem card_labeledTree {n : ℕ} (hn : 1 ≤ n) : Fintype.card (LabeledTree n) = n ^ (n - 2) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [SimpleGraph.fintypeCard_isTree (Fin n), Fintype.card_fin]

/-- Cayley's formula for `LabeledTree n` under `[NeZero n]`. -/
@[simp, grind =]
theorem card_labeledTree_of_neZero (n : ℕ) [NeZero n] :
    Fintype.card (LabeledTree n) = n ^ (n - 2) :=
  card_labeledTree (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))

/-- The uniform probability measure on all labeled trees on `Fin n`. -/
noncomputable def uniformTreeMeasure (n : ℕ) : Measure (LabeledTree n) :=
  ProbabilityTheory.uniformOn Set.univ

/-- Definitional unfolding of `uniformTreeMeasure`. -/
theorem uniformTreeMeasure_def (n : ℕ) :
    uniformTreeMeasure n = ProbabilityTheory.uniformOn Set.univ := by rfl

instance instIsProbabilityMeasureUniformTreeMeasure (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (uniformTreeMeasure n) :=
  ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ

instance instIsFiniteMeasureUniformTreeMeasure (n : ℕ) :
    IsFiniteMeasure (uniformTreeMeasure n) := by unfold uniformTreeMeasure; infer_instance

/-- For `1 ≤ n`, `uniformTreeMeasure n` is a probability measure. -/
theorem isProbabilityMeasure_uniformTreeMeasure {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (uniformTreeMeasure n) := by
  have : NeZero n := ⟨by omega⟩
  infer_instance

/-- Under `uniformTreeMeasure n` (`1 ≤ n`), every singleton `{T}` has mass `(n ^ (n - 2))⁻¹`. -/
@[simp, grind =]
theorem uniformTreeMeasure_real_singleton {n : ℕ} (hn : 1 ≤ n) (T : LabeledTree n) :
    (uniformTreeMeasure n).real {T} = ((n : ℝ) ^ (n - 2))⁻¹ := by
  rw [MeasureTheory.measureReal_def, uniformTreeMeasure_def, ProbabilityTheory.uniformOn_univ,
    Measure.count_singleton, card_labeledTree hn, ENNReal.toReal_div, ENNReal.toReal_one,
    ENNReal.toReal_natCast, Nat.cast_pow, one_div]

/-- Integration against `uniformTreeMeasure n` (`1 ≤ n`) averages over all `n ^ (n - 2)` labeled
trees on `Fin n`. -/
theorem integral_uniformTreeMeasure {n : ℕ} (hn : 1 ≤ n) (f : LabeledTree n → ℝ) :
    ∫ T, f T ∂uniformTreeMeasure n = ((n : ℝ) ^ (n - 2))⁻¹ * ∑ T : LabeledTree n, f T := by
  rw [MeasureTheory.integral_fintype Integrable.of_finite, Finset.mul_sum]
  exact Finset.sum_congr rfl fun T _ ↦ by rw [smul_eq_mul, uniformTreeMeasure_real_singleton hn T]

/-- Number of vertices of degree `d` in a labeled tree `T` on `Fin n`. -/
noncomputable def degreeCountNat (n d : ℕ) (T : LabeledTree n) : ℕ :=
  {v : Fin n | (T.1.neighborSet v).ncard = d}.ncard

/-- Definitional unfolding of `degreeCountNat`. -/
theorem degreeCountNat_def (n d : ℕ) (T : LabeledTree n) :
    degreeCountNat n d T = {v : Fin n | (T.1.neighborSet v).ncard = d}.ncard := by rfl

/-- Real-valued random variable $X_d(T)$ counting vertices of degree `d` in `T : LabeledTree n`. -/
noncomputable def degreeCountRV (n d : ℕ) (T : LabeledTree n) : ℝ := (degreeCountNat n d T : ℝ)

/-- Definitional unfolding of `degreeCountRV`. -/
theorem degreeCountRV_def (n d : ℕ) :
    degreeCountRV n d = fun T ↦ (degreeCountNat n d T : ℝ) := by rfl

/-- Pointwise evaluation of `degreeCountRV`. -/
@[simp, grind =]
theorem degreeCountRV_apply (n d : ℕ) (T : LabeledTree n) :
    degreeCountRV n d T = (degreeCountNat n d T : ℝ) := by rfl

/-- Every `degreeCountRV n d` belongs to `MemLp` for every exponent `p`. -/
theorem memLp_degreeCountRV (n d : ℕ) (p : ℝ≥0∞) :
    MemLp (degreeCountRV n d) p (uniformTreeMeasure n) := MemLp.of_discrete

private lemma degreeCountNat_eq_card_filter (n d : ℕ) (T : LabeledTree n) :
    degreeCountNat n d T =
      (Finset.univ.filter fun v : Fin n ↦ (T.1.neighborSet v).ncard = d).card := by
  classical
  rw [degreeCountNat_def, ← Set.ncard_coe_finset]; congr 1; ext v; simp

/-- Vertex-indicator decomposition of `degreeCountRV n d T`. -/
theorem degreeCountRV_eq_sum_ite (n d : ℕ) (T : LabeledTree n) :
    degreeCountRV n d T =
      ∑ v : Fin n, if (T.1.neighborSet v).ncard = d then (1 : ℝ) else 0 := by
  classical
  rw [degreeCountRV_apply, degreeCountNat_eq_card_filter, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp

/-- Leaf specialization (`d = 1`): `degreeCountNat n 1 T` counts the leaves of `T`, i.e., vertices
having a unique neighbor in `T`. -/
theorem degreeCountNat_one_eq_ncard_leaves (n : ℕ) (T : LabeledTree n) :
    degreeCountNat n 1 T = {v : Fin n | ∃! w : Fin n, T.1.Adj v w}.ncard := by
  rw [degreeCountNat_def]; congr 1; ext v
  simp only [Set.mem_ofPred_eq, Set.ncard_eq_one]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨w, ?_, fun u hu ↦ ?_⟩,
    fun ⟨w, hvw, huniq⟩ ↦ ⟨w, Set.ext fun u ↦ ⟨fun hu ↦ huniq u hu, fun hu ↦ hu ▸ hvw⟩⟩⟩
  · have hmem : w ∈ T.1.neighborSet v := hw.symm ▸ Set.mem_singleton w
    exact hmem
  · have hmem : u ∈ T.1.neighborSet v := hu
    rwa [hw, Set.mem_singleton_iff] at hmem

/-- For `2 ≤ n`, summing `degreeCountNat n d T` over `d ∈ Finset.Icc 1 n` recovers `n`. -/
theorem sum_degreeCountNat_Icc {n : ℕ} (hn : 2 ≤ n) (T : LabeledTree n) :
    ∑ d ∈ Finset.Icc 1 n, degreeCountNat n d T = n := by
  classical
  have : Nontrivial (Fin n) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne (by simp)⟩
  simp_rw [degreeCountNat_eq_card_filter]
  have hmem : ∀ v : Fin n, (T.1.neighborSet v).ncard ∈ Finset.Icc 1 n := fun v ↦
    Finset.mem_Icc.mpr ⟨T.2.pos_ncard_neighborSet v,
      (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp)⟩
  have hfib := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Fin n)) (Finset.Icc 1 n) (fun v : Fin n ↦ (T.1.neighborSet v).ncard)
  rwa [Finset.filter_true_of_mem (fun v _ ↦ hmem v), Finset.card_univ, Fintype.card_fin] at hfib

/-! ### 2. Prüfer Multiplicity Bridge and Exact Finite-`n` Moments -/

/-- Bijection between `LabeledTree n` (`2 ≤ n`) and Prüfer sequences `Fin (n - 2) → Fin n`. -/
noncomputable def pruferTreeEquiv {n : ℕ} (hn : 2 ≤ n) :
    LabeledTree n ≃ (Fin (n - 2) → Fin n) :=
  let h : (n - 2) + 2 = n := Nat.sub_add_cancel hn
  (Equiv.cast (congrArg LabeledTree h.symm)).trans
    ((SimpleGraph.pruferEquiv (n - 2)).trans (Equiv.arrowCongr (Equiv.refl _) (finCongr h)))

/-- Definitional unfolding of `pruferTreeEquiv`. -/
theorem pruferTreeEquiv_def {n : ℕ} (hn : 2 ≤ n) :
    pruferTreeEquiv hn =
      (Equiv.cast (congrArg LabeledTree (Nat.sub_add_cancel hn).symm)).trans
        ((SimpleGraph.pruferEquiv (n - 2)).trans
          (Equiv.arrowCongr (Equiv.refl _) (finCongr (Nat.sub_add_cancel hn)))) := by rfl

/-- For `2 ≤ n`, the neighborhood cardinality of `v : Fin n` in `T : LabeledTree n` equals one plus
the multiplicity of `v` in `pruferTreeEquiv hn T`. -/
theorem ncard_neighborSet_eq_card_pruferTreeEquiv_add_one {n : ℕ} (hn : 2 ≤ n)
    (T : LabeledTree n) (v : Fin n) :
    (T.1.neighborSet v).ncard =
      (Finset.univ.filter fun i : Fin (n - 2) ↦ pruferTreeEquiv hn T i = v).card + 1 := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
  have heq : pruferTreeEquiv hn T = SimpleGraph.pruferCode T.1 T.2 := by
    unfold pruferTreeEquiv; simp
  rw [T.1.ncard_neighborSet v, heq]
  exact SimpleGraph.degree_eq_card_pruferCode_add_one T.1 T.2 v

/-- For `2 ≤ n` and `1 ≤ d`, a vertex `v` has degree `d` in `T` if and only if `v` appears `d - 1`
times in `pruferTreeEquiv hn T`. -/
theorem ncard_neighborSet_eq_iff_card_pruferTreeEquiv {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (T : LabeledTree n) (v : Fin n) :
    (T.1.neighborSet v).ncard = d ↔
      (Finset.univ.filter fun i : Fin (n - 2) ↦ pruferTreeEquiv hn T i = v).card = d - 1 := by
  rw [ncard_neighborSet_eq_card_pruferTreeEquiv_add_one hn T v]; omega

/-- The Prüfer bijection `pruferTreeEquiv hn` is measure-preserving between `uniformTreeMeasure n`
and the product uniform probability measure on `Fin (n - 2) → Fin n`. -/
theorem measurePreserving_pruferTreeEquiv {n : ℕ} (hn : 2 ≤ n) :
    MeasurePreserving (pruferTreeEquiv hn) (uniformTreeMeasure n)
      (Measure.pi fun _ : Fin (n - 2) ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin n))) := by
  have hpi : ProbabilityTheory.uniformOn (Set.univ : Set (Fin (n - 2) → Fin n)) =
      Measure.pi fun _ : Fin (n - 2) ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin n)) := by
    rw [← ProbabilityTheory.uniformOn_pi]; simp
  rw [← hpi]
  refine ⟨Measurable.of_discrete, Measure.ext fun s _ ↦ ?_⟩
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    uniformTreeMeasure_def, ProbabilityTheory.uniformOn_univ, ProbabilityTheory.uniformOn_univ,
    Fintype.card_congr (pruferTreeEquiv hn)]
  congr 1
  rw [Measure.count_apply_finite _ (Set.toFinite _), Measure.count_apply_finite _ (Set.toFinite _)]
  congr 1
  rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset,
    Set.Finite.coe_toFinset]
  have hpre : pruferTreeEquiv hn ⁻¹' s = (pruferTreeEquiv hn).symm '' s := by ext x; simp
  rw [hpre, Set.ncard_image_of_injective s (pruferTreeEquiv hn).symm.injective]

private def consSeq {m n : ℕ} (x : Fin n) (g : Fin m → Fin n) : Fin (m + 1) → Fin n :=
  Fin.cons x g

private lemma card_filter_consSeq {m n : ℕ} (x : Fin n) (g : Fin m → Fin n) (w : Fin n) :
    (Finset.univ.filter fun i : Fin (m + 1) ↦ consSeq x g i = w).card =
      (if x = w then 1 else 0) + (Finset.univ.filter fun i : Fin m ↦ g i = w).card := by
  unfold consSeq
  rw [Fin.univ_succ, Finset.filter_cons]
  simp only [Fin.cons_zero]
  split_ifs with h
  · rw [Finset.card_cons, Finset.filter_map, Finset.card_map, add_comm]
    rfl
  · rw [zero_add, Finset.filter_map, Finset.card_map]
    rfl

private lemma card_filter_fun_succ {m n : ℕ} (P : (Fin (m + 1) → Fin n) → Prop)
    [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ x : Fin n, (Finset.univ.filter fun g : Fin m → Fin n ↦ P (consSeq x g)).card := by
  have heq : (Finset.univ.filter P).card =
      Fintype.card {p : Fin n × (Fin m → Fin n) // P (consSeq p.1 p.2)} := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      (Equiv.subtypeEquiv (Fin.consEquiv fun _ : Fin (m + 1) ↦ Fin n).symm fun f ↦ by
        simp [consSeq, Fin.cons_self_tail])
  rw [heq, Fintype.card_subtype, ← Finset.univ_product_univ, Finset.card_eq_sum_ones,
    Finset.sum_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]

private lemma card_fun_filter_eq (m n k : ℕ) (v : Fin n) :
    (Finset.univ.filter fun f : Fin m → Fin n ↦
        (Finset.univ.filter fun i : Fin m ↦ f i = v).card = k).card =
      m.choose k * (n - 1) ^ (m - k) := by
  induction m generalizing k with
  | zero => cases k <;> simp [Finset.filter_true_of_mem]
  | succ m ih =>
    rw [card_filter_fun_succ]
    simp_rw [card_filter_consSeq]
    have herase : (Finset.univ.erase v).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    simp only [↓reduceIte]
    have hfg : ∀ x ∈ Finset.univ.erase v,
        (Finset.univ.filter fun g : Fin m → Fin n ↦
          (if x = v then 1 else 0) + (Finset.univ.filter fun i ↦ g i = v).card = k).card =
        m.choose k * (n - 1) ^ (m - k) := fun x hx ↦ by
      simp only [Finset.ne_of_mem_erase hx, ↓reduceIte, zero_add, ih k]
    rw [Finset.sum_congr rfl hfg, Finset.sum_const, herase, smul_eq_mul]
    cases k with
    | zero => simp [pow_succ']
    | succ k =>
      have h1 : (Finset.univ.filter fun g : Fin m → Fin n ↦
            1 + (Finset.univ.filter fun i ↦ g i = v).card = k + 1).card =
          m.choose k * (n - 1) ^ (m - k) := by
        rw [← ih k]; congr 1; ext g; simp [add_comm 1]
      rw [h1, Nat.succ_sub_succ_eq_sub]
      by_cases hkm : k + 1 ≤ m
      · rw [Nat.choose_succ_succ, add_mul,
          show (n - 1) ^ (m - k) = (n - 1) * (n - 1) ^ (m - (k + 1)) by
            rw [← pow_succ', show m - (k + 1) + 1 = m - k by omega]]; ring
      · rw [Nat.choose_eq_zero_of_lt (by omega : m < k + 1), zero_mul, mul_zero, add_zero]
        by_cases hmk : m = k
        · subst hmk; simp
        · simp [Nat.choose_eq_zero_of_lt (by omega : m < k),
            Nat.choose_eq_zero_of_lt (by omega : m + 1 < k + 1)]

private lemma card_fun_filter_eq_pair (m n k₁ k₂ : ℕ) {u v : Fin n} (huv : u ≠ v) :
    (Finset.univ.filter fun f : Fin m → Fin n ↦
        (Finset.univ.filter fun i : Fin m ↦ f i = u).card = k₁ ∧
          (Finset.univ.filter fun i : Fin m ↦ f i = v).card = k₂).card =
      m.choose k₁ * (m - k₁).choose k₂ * (n - 2) ^ (m - k₁ - k₂) := by
  have hn2 : 2 ≤ n := by
    have := Finset.card_le_univ ({u, v} : Finset (Fin n))
    rwa [Finset.card_pair huv, Fintype.card_fin] at this
  induction m generalizing k₁ k₂ with
  | zero => cases k₁ <;> cases k₂ <;> simp [Finset.filter_true_of_mem]
  | succ m ih =>
    rw [card_filter_fun_succ]
    simp_rw [card_filter_consSeq]
    have huv_er : v ∈ (Finset.univ : Finset (Fin n)).erase u :=
      Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), ← Finset.add_sum_erase _ _ huv_er]
    have herase2 : ((Finset.univ.erase u).erase v).card = n - 2 := by
      rw [Finset.card_erase_of_mem huv_er, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, Fintype.card_fin]; omega
    simp only [↓reduceIte, huv, huv.symm, zero_add]
    have hfg : ∀ x ∈ (Finset.univ.erase u).erase v,
        (Finset.univ.filter fun g : Fin m → Fin n ↦
          (if x = u then 1 else 0) + (Finset.univ.filter fun i ↦ g i = u).card = k₁ ∧
            (if x = v then 1 else 0) + (Finset.univ.filter fun i ↦ g i = v).card = k₂).card =
        m.choose k₁ * (m - k₁).choose k₂ * (n - 2) ^ (m - k₁ - k₂) := fun x hx ↦ by
      have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
      have hxu : x ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp only [hxu, hxv, ↓reduceIte, zero_add, ih k₁ k₂]
    have hu_t : (Finset.univ.filter fun g : Fin m → Fin n ↦
          1 + (Finset.univ.filter fun i ↦ g i = u).card = k₁ ∧
            (Finset.univ.filter fun i ↦ g i = v).card = k₂).card =
        if k₁ = 0 then 0 else m.choose (k₁ - 1) * (m - (k₁ - 1)).choose k₂ *
          (n - 2) ^ (m - (k₁ - 1) - k₂) := by
      cases k₁ with
      | zero => simp
      | succ k₁ =>
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ← ih k₁ k₂]
        congr 1; ext g; simp [add_comm 1]
    have hv_t : (Finset.univ.filter fun g : Fin m → Fin n ↦
          (Finset.univ.filter fun i ↦ g i = u).card = k₁ ∧
            1 + (Finset.univ.filter fun i ↦ g i = v).card = k₂).card =
        if k₂ = 0 then 0 else m.choose k₁ * (m - k₁).choose (k₂ - 1) *
          (n - 2) ^ (m - k₁ - (k₂ - 1)) := by
      cases k₂ with
      | zero => simp
      | succ k₂ =>
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ← ih k₁ k₂]
        congr 1; ext g; simp [add_comm 1]
    rw [Finset.sum_congr rfl hfg, Finset.sum_const, herase2, smul_eq_mul, hu_t, hv_t]
    by_cases hle : k₁ + k₂ ≤ m + 1
    · rcases k₁ with _ | k₁ <;> rcases k₂ with _ | k₂
      · simp [pow_succ']
      · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.sub_zero,
          Nat.choose_zero_right, one_mul, zero_add, Nat.succ_sub_succ_eq_sub]
        by_cases hk2m : k₂ + 1 ≤ m
        · rw [show m - k₂ = (m - (k₂ + 1)) + 1 by omega, pow_succ', Nat.choose_succ_succ]; ring
        · obtain rfl : k₂ = m := by omega
          simp
      · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.sub_zero,
          Nat.choose_zero_right, mul_one, Nat.succ_sub_succ_eq_sub]
        by_cases hk1m : k₁ + 1 ≤ m
        · rw [show m - k₁ = (m - (k₁ + 1)) + 1 by omega, pow_succ', Nat.choose_succ_succ]; ring
        · obtain rfl : k₁ = m := by omega
          simp
      · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [show m + 1 - (k₁ + 1) = m - k₁ by omega]
        by_cases hstrict : (k₁ + 1) + (k₂ + 1) ≤ m
        · have hpow : (n - 2) ^ (m - (k₁ + 1) - k₂) =
              (n - 2) * (n - 2) ^ (m - (k₁ + 1) - (k₂ + 1)) := by
            rw [← pow_succ', show m - (k₁ + 1) - (k₂ + 1) + 1 = m - (k₁ + 1) - k₂ by omega]
          rw [show m - k₁ - (k₂ + 1) = m - (k₁ + 1) - k₂ by omega, hpow,
            show m - k₁ = (m - (k₁ + 1)) + 1 by omega,
            Nat.choose_succ_succ (m - (k₁ + 1)) k₂, Nat.choose_succ_succ m k₁]; ring
        · have h0 : (m - (k₁ + 1)).choose (k₂ + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          have h1 : (m - k₁).choose (k₂ + 1) = 1 := by
            rw [show m - k₁ = k₂ + 1 by omega, Nat.choose_self]
          have h2 : (m - (k₁ + 1)).choose k₂ = 1 := by
            rw [show m - (k₁ + 1) = k₂ by omega, Nat.choose_self]
          rw [h0, mul_zero, zero_mul, mul_zero, add_zero, show m - k₁ - (k₂ + 1) = 0 by omega,
            show m - (k₁ + 1) - k₂ = 0 by omega, pow_zero, mul_one, mul_one, h1, h2, mul_one,
            mul_one, Nat.choose_succ_succ m k₁]; ring
    · have kill : ∀ a b : ℕ, a + b > m → m.choose a * (m - a).choose b = 0 := fun a b _ ↦ by
        by_cases ha : a ≤ m
        · rw [Nat.choose_eq_zero_of_lt (by omega : m - a < b), mul_zero]
        · rw [Nat.choose_eq_zero_of_lt (by omega : m < a), zero_mul]
      have h_rhs : (m + 1).choose k₁ * (m + 1 - k₁).choose k₂ = 0 := by
        by_cases hk1 : k₁ ≤ m + 1
        · rw [Nat.choose_eq_zero_of_lt (by omega : m + 1 - k₁ < k₂), mul_zero]
        · rw [Nat.choose_eq_zero_of_lt (by omega : m + 1 < k₁), zero_mul]
      rw [kill k₁ k₂ (by omega), h_rhs, zero_mul, mul_zero, zero_mul]
      split_ifs with hk10 hk20 <;>
        simp [kill (k₁ - 1) k₂ (by omega), kill k₁ (k₂ - 1) (by omega)]

/-- Probability that a given vertex has degree `d` in a uniformly random labeled tree on `Fin n`
(`2 ≤ n`, `1 ≤ d`), expressed as a `Binomial(n - 2, 1 / n)` point mass at `d - 1`. -/
noncomputable def vertexDegreeProb (n d : ℕ) : ℝ :=
  ((n - 2).choose (d - 1) : ℝ) * (1 / (n : ℝ)) ^ (d - 1) * (1 - 1 / (n : ℝ)) ^ (n - 2 - (d - 1))

/-- Definitional unfolding of `vertexDegreeProb`. -/
theorem vertexDegreeProb_def (n d : ℕ) :
    vertexDegreeProb n d =
      ((n - 2).choose (d - 1) : ℝ) * (1 / (n : ℝ)) ^ (d - 1) *
        (1 - 1 / (n : ℝ)) ^ (n - 2 - (d - 1)) := by rfl

/-- Joint probability that two distinct vertices `u ≠ v` have degrees `d₁` and `d₂` in a uniformly
random labeled tree on `Fin n` (`2 ≤ n`, `1 ≤ d₁`, `1 ≤ d₂`). -/
noncomputable def pairDegreeProb (n d₁ d₂ : ℕ) : ℝ :=
  if (d₁ - 1) + (d₂ - 1) ≤ n - 2 then
    (((n - 2).factorial : ℝ) / (((d₁ - 1).factorial : ℝ) * ((d₂ - 1).factorial : ℝ) *
        ((n - 2 - (d₁ - 1) - (d₂ - 1)).factorial : ℝ))) *
      (1 / (n : ℝ)) ^ ((d₁ - 1) + (d₂ - 1)) * (1 - 2 / (n : ℝ)) ^ (n - 2 - (d₁ - 1) - (d₂ - 1))
  else 0

/-- Definitional unfolding of `pairDegreeProb`. -/
theorem pairDegreeProb_def (n d₁ d₂ : ℕ) :
    pairDegreeProb n d₁ d₂ =
      if (d₁ - 1) + (d₂ - 1) ≤ n - 2 then
        (((n - 2).factorial : ℝ) / (((d₁ - 1).factorial : ℝ) * ((d₂ - 1).factorial : ℝ) *
            ((n - 2 - (d₁ - 1) - (d₂ - 1)).factorial : ℝ))) *
          (1 / (n : ℝ)) ^ ((d₁ - 1) + (d₂ - 1)) *
          (1 - 2 / (n : ℝ)) ^ (n - 2 - (d₁ - 1) - (d₂ - 1))
      else 0 := by rfl

private lemma integral_vertex_indicator {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (v : Fin n) :
    (∫ T : LabeledTree n,
        (if (T.1.neighborSet v).ncard = d then (1 : ℝ) else 0) ∂uniformTreeMeasure n) =
      vertexDegreeProb n d := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [integral_uniformTreeMeasure hn1]
  have hbij : (∑ T : LabeledTree n, if (T.1.neighborSet v).ncard = d then (1 : ℝ) else 0) =
      ∑ f : Fin (n - 2) → Fin n,
        if (Finset.univ.filter fun i : Fin (n - 2) ↦ f i = v).card = d - 1 then (1 : ℝ) else 0 :=
    Fintype.sum_equiv (pruferTreeEquiv hn) _ _ fun T ↦ by
      simp only [ncard_neighborSet_eq_iff_card_pruferTreeEquiv hn hd T v]
  rw [hbij, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_fun_filter_eq (n - 2) n (d - 1) v, vertexDegreeProb_def]
  by_cases hkm : d - 1 ≤ n - 2
  · have hsub : ((n - 1 : ℕ) : ℝ) / (n : ℝ) = 1 - 1 / (n : ℝ) := by
      rw [Nat.cast_sub hn1, Nat.cast_one, sub_div, div_self hn0]
    have hsplit : (n : ℝ) ^ (n - 2) = (n : ℝ) ^ (d - 1) * (n : ℝ) ^ (n - 2 - (d - 1)) := by
      rw [← pow_add, Nat.add_sub_of_le hkm]
    rw [Nat.cast_mul, Nat.cast_pow, inv_mul_eq_div, hsplit, ← hsub, div_pow, div_pow, one_pow]
    field_simp
  · rw [Nat.choose_eq_zero_of_lt (by omega : n - 2 < d - 1)]; simp

private lemma choose_mul_choose_eq_div_factorial {m k₁ k₂ : ℕ} (h : k₁ + k₂ ≤ m) :
    ((m.choose k₁ * (m - k₁).choose k₂ : ℕ) : ℝ) =
      (m.factorial : ℝ) /
        ((k₁.factorial : ℝ) * (k₂.factorial : ℝ) * ((m - k₁ - k₂).factorial : ℝ)) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : k₁ ≤ m)
  have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : k₂ ≤ m - k₁)
  have hprod : (m.choose k₁ * (m - k₁).choose k₂) *
      (k₁.factorial * k₂.factorial * (m - k₁ - k₂).factorial) = m.factorial := by
    calc (m.choose k₁ * (m - k₁).choose k₂) *
          (k₁.factorial * k₂.factorial * (m - k₁ - k₂).factorial)
      _ = m.choose k₁ * ((m - k₁).choose k₂ * k₂.factorial * (m - k₁ - k₂).factorial) *
            k₁.factorial := by ring
      _ = m.choose k₁ * k₁.factorial * (m - k₁).factorial := by rw [h2]; ring
      _ = m.factorial := h1
  rw [eq_div_iff (by positivity), ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, hprod]

private lemma integral_pair_indicator {n d₁ d₂ : ℕ} (hn : 2 ≤ n) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    {u v : Fin n} (huv : u ≠ v) :
    (∫ T : LabeledTree n,
        (if (T.1.neighborSet u).ncard = d₁ then (1 : ℝ) else 0) *
          (if (T.1.neighborSet v).ncard = d₂ then (1 : ℝ) else 0) ∂uniformTreeMeasure n) =
      pairDegreeProb n d₁ d₂ := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [integral_uniformTreeMeasure hn1]
  have hbij : (∑ T : LabeledTree n,
        (if (T.1.neighborSet u).ncard = d₁ then (1 : ℝ) else 0) *
          (if (T.1.neighborSet v).ncard = d₂ then (1 : ℝ) else 0)) =
      ∑ f : Fin (n - 2) → Fin n,
        if (Finset.univ.filter fun i : Fin (n - 2) ↦ f i = u).card = d₁ - 1 ∧
            (Finset.univ.filter fun i : Fin (n - 2) ↦ f i = v).card = d₂ - 1
        then (1 : ℝ) else 0 :=
    Fintype.sum_equiv (pruferTreeEquiv hn) _ _ fun T ↦ by
      simp only [ncard_neighborSet_eq_iff_card_pruferTreeEquiv hn hd₁ T u,
        ncard_neighborSet_eq_iff_card_pruferTreeEquiv hn hd₂ T v]
      by_cases h1 : (Finset.univ.filter fun i ↦ pruferTreeEquiv hn T i = u).card = d₁ - 1 <;>
        by_cases h2 : (Finset.univ.filter fun i ↦ pruferTreeEquiv hn T i = v).card = d₂ - 1 <;>
        simp [h1, h2]
  rw [hbij, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_fun_filter_eq_pair (n - 2) n (d₁ - 1) (d₂ - 1) huv, pairDegreeProb_def]
  split_ifs with hle
  · rw [Nat.cast_mul, choose_mul_choose_eq_div_factorial hle, Nat.cast_pow]
    have hsub : ((n - 2 : ℕ) : ℝ) / (n : ℝ) = 1 - 2 / (n : ℝ) := by
      rw [Nat.cast_sub hn, Nat.cast_ofNat, sub_div, div_self hn0]
    have hsplit : (n : ℝ) ^ (n - 2) =
        (n : ℝ) ^ ((d₁ - 1) + (d₂ - 1)) * (n : ℝ) ^ (n - 2 - (d₁ - 1) - (d₂ - 1)) := by
      rw [← pow_add, show (d₁ - 1) + (d₂ - 1) + (n - 2 - (d₁ - 1) - (d₂ - 1)) = n - 2 by omega]
    rw [inv_mul_eq_div, hsplit, ← hsub, div_pow, div_pow, one_pow]; field_simp
  · have hzero : (n - 2).choose (d₁ - 1) * (n - 2 - (d₁ - 1)).choose (d₂ - 1) = 0 := by
      by_cases hk1 : d₁ - 1 ≤ n - 2
      · rw [Nat.choose_eq_zero_of_lt (by omega : n - 2 - (d₁ - 1) < d₂ - 1), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt (by omega : n - 2 < d₁ - 1), zero_mul]
    rw [hzero]; simp

/-- **Exact finite-`n` expectation of $X_d$**: for `2 ≤ n` and `1 ≤ d`,
$\mathbb{E}[X_d] = n \binom{n - 2}{d - 1} (1 / n)^{d - 1} (1 - 1 / n)^{n - 2 - (d - 1)}$. -/
theorem integral_degreeCountRV {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    (∫ T, degreeCountRV n d T ∂uniformTreeMeasure n) =
      (n : ℝ) * (((n - 2).choose (d - 1) : ℝ) * (1 / (n : ℝ)) ^ (d - 1) *
        (1 - 1 / (n : ℝ)) ^ (n - 2 - (d - 1))) := by
  simp_rw [degreeCountRV_eq_sum_ite]
  rw [MeasureTheory.integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  simp_rw [integral_vertex_indicator hn hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, vertexDegreeProb_def]

/-- Exact expectation of `degreeCountRV n d` written in terms of `vertexDegreeProb`. -/
theorem integral_degreeCountRV_eq_mul_vertexDegreeProb {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    (∫ T, degreeCountRV n d T ∂uniformTreeMeasure n) = (n : ℝ) * vertexDegreeProb n d :=
  integral_degreeCountRV hn hd

private lemma sum_offDiag_pair_indicator {n d₁ d₂ : ℕ} (hn : 2 ≤ n) (hd₁ : 1 ≤ d₁)
    (hd₂ : 1 ≤ d₂) :
    (∫ T : LabeledTree n,
        (∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
          (if (T.1.neighborSet u).ncard = d₁ then (1 : ℝ) else 0) *
            (if (T.1.neighborSet v).ncard = d₂ then (1 : ℝ) else 0)) ∂uniformTreeMeasure n) =
      (n : ℝ) * ((n : ℝ) - 1) * pairDegreeProb n d₁ d₂ := by
  rw [MeasureTheory.integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have hinner : ∀ u : Fin n,
      (∫ T : LabeledTree n,
          (∑ v ∈ Finset.univ.erase u,
            (if (T.1.neighborSet u).ncard = d₁ then (1 : ℝ) else 0) *
              (if (T.1.neighborSet v).ncard = d₂ then (1 : ℝ) else 0)) ∂uniformTreeMeasure n) =
        ((n : ℝ) - 1) * pairDegreeProb n d₁ d₂ := fun u ↦ by
    rw [MeasureTheory.integral_finsetSum _ fun _ _ ↦ Integrable.of_finite,
      Finset.sum_congr rfl fun v hv ↦
        integral_pair_indicator hn hd₁ hd₂ (Finset.ne_of_mem_erase hv).symm,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- **Exact second factorial moment of $X_d$**: for `2 ≤ n` and `1 ≤ d`,
$\mathbb{E}[X_d (X_d - 1)] = n (n - 1) \cdot \mathrm{pairDegreeProb}(n, d, d)$. -/
theorem integral_degreeCountRV_mul_sub_one {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    (∫ T, degreeCountRV n d T * (degreeCountRV n d T - 1) ∂uniformTreeMeasure n) =
      (n : ℝ) * ((n : ℝ) - 1) * pairDegreeProb n d d := by
  rw [← sum_offDiag_pair_indicator hn hd hd]
  refine integral_congr_ae (.of_forall fun T ↦ ?_)
  classical
  dsimp only
  rw [degreeCountRV_eq_sum_ite, mul_sub, mul_one, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
  split_ifs <;> simp

/-- **Exact cross moment of $(X_{d_1}, X_{d_2})$ for distinct degrees**: for `2 ≤ n`, `1 ≤ d₁`,
`1 ≤ d₂`, and `d₁ ≠ d₂` (including `3 ≤ n` in particular),
$\mathbb{E}[X_{d_1} X_{d_2}] = n (n - 1) \cdot \mathrm{pairDegreeProb}(n, d_1, d_2)$. -/
theorem integral_degreeCountRV_mul_of_ne {n d₁ d₂ : ℕ} (hn : 2 ≤ n) (hd₁ : 1 ≤ d₁)
    (hd₂ : 1 ≤ d₂) (hne : d₁ ≠ d₂) :
    (∫ T, degreeCountRV n d₁ T * degreeCountRV n d₂ T ∂uniformTreeMeasure n) =
      (n : ℝ) * ((n : ℝ) - 1) * pairDegreeProb n d₁ d₂ := by
  rw [← sum_offDiag_pair_indicator hn hd₁ hd₂]
  refine integral_congr_ae (.of_forall fun T ↦ ?_)
  classical
  dsimp only
  rw [degreeCountRV_eq_sum_ite n d₁ T, degreeCountRV_eq_sum_ite n d₂ T, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
  have hdiag : (if (T.1.neighborSet u).ncard = d₁ then (1 : ℝ) else 0) *
      (if (T.1.neighborSet u).ncard = d₂ then (1 : ℝ) else 0) = 0 := by
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hne
    all_goals simp
  rw [hdiag, zero_add]

/-- **Exact finite-`n` variance of $X_d$**: for `2 ≤ n` and `1 ≤ d`,
$\mathrm{Var}(X_d) = n(n - 1)\,\mathrm{pairDegreeProb}(n, d, d) + n\,\mathrm{vertexDegreeProb}(n, d)
- (n\,\mathrm{vertexDegreeProb}(n, d))^2$. -/
theorem variance_degreeCountRV {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    ProbabilityTheory.variance (degreeCountRV n d) (uniformTreeMeasure n) =
      (n : ℝ) * ((n : ℝ) - 1) * pairDegreeProb n d d + (n : ℝ) * vertexDegreeProb n d -
        ((n : ℝ) * vertexDegreeProb n d) ^ 2 := by
  have : IsProbabilityMeasure (uniformTreeMeasure n) :=
    isProbabilityMeasure_uniformTreeMeasure (by omega)
  rw [ProbabilityTheory.variance_eq_sub (memLp_degreeCountRV n d 2),
    integral_degreeCountRV_eq_mul_vertexDegreeProb hn hd,
    ← integral_degreeCountRV_mul_sub_one hn hd,
    ← integral_degreeCountRV_eq_mul_vertexDegreeProb hn hd,
    ← integral_add (μ := uniformTreeMeasure n)
      (f := fun T ↦ degreeCountRV n d T * (degreeCountRV n d T - 1))
      (g := degreeCountRV n d) Integrable.of_finite Integrable.of_finite]
  congr 1; refine integral_congr_ae (.of_forall fun T ↦ ?_)
  dsimp only [Pi.pow_apply, Pi.add_apply]; ring

/-- **Exact finite-`n` covariance of $(X_{d_1}, X_{d_2})$** for `2 ≤ n`, `1 ≤ d₁`, `1 ≤ d₂`, and
`d₁ ≠ d₂` (including `3 ≤ n` in particular). -/
theorem covariance_degreeCountRV {n d₁ d₂ : ℕ} (hn : 2 ≤ n) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hne : d₁ ≠ d₂) :
    ProbabilityTheory.covariance (degreeCountRV n d₁) (degreeCountRV n d₂) (uniformTreeMeasure n) =
      (n : ℝ) * ((n : ℝ) - 1) * pairDegreeProb n d₁ d₂ -
        ((n : ℝ) * vertexDegreeProb n d₁) * ((n : ℝ) * vertexDegreeProb n d₂) := by
  have : IsProbabilityMeasure (uniformTreeMeasure n) :=
    isProbabilityMeasure_uniformTreeMeasure (by omega)
  rw [ProbabilityTheory.covariance_eq_sub (memLp_degreeCountRV n d₁ 2)
      (memLp_degreeCountRV n d₂ 2),
    integral_degreeCountRV_eq_mul_vertexDegreeProb hn hd₁,
    integral_degreeCountRV_eq_mul_vertexDegreeProb hn hd₂]
  change (∫ T, degreeCountRV n d₁ T * degreeCountRV n d₂ T ∂uniformTreeMeasure n) - _ = _
  rw [integral_degreeCountRV_mul_of_ne hn hd₁ hd₂ hne]

/-- Non-degenerate benchmark on `Fin 4` (`16` trees): $\mathbb{E}[X_1] = 9 / 4$. -/
theorem integral_degreeCountRV_four_one :
    (∫ T, degreeCountRV 4 1 T ∂uniformTreeMeasure 4) = 9 / 4 := by
  rw [integral_degreeCountRV (by decide) (by decide)]; norm_num

/-- Non-degenerate benchmark on `Fin 4`: $\mathrm{Var}(X_1) = 3 / 16 > 0$. -/
theorem variance_degreeCountRV_four_one :
    ProbabilityTheory.variance (degreeCountRV 4 1) (uniformTreeMeasure 4) = 3 / 16 := by
  rw [variance_degreeCountRV (by decide) (by decide), pairDegreeProb_def, vertexDegreeProb_def]
  norm_num [Nat.factorial]

/-! ### 3. Asymptotic Expansions of Expectation, Variance, and Covariance -/

/-- Leading linear coefficient $e^{-1} / (d - 1)!$ of $\mathbb{E}[X_d]$. -/
noncomputable def degreeMeanCoeff (d : ℕ) : ℝ := Real.exp (-1) / ((d - 1).factorial : ℝ)

/-- Definitional unfolding of `degreeMeanCoeff`. -/
theorem degreeMeanCoeff_def (d : ℕ) :
    degreeMeanCoeff d = Real.exp (-1) / ((d - 1).factorial : ℝ) := by rfl

/-- Leading linear coefficient $e^{-1} / (d - 1)! - (d^2 - 4d + 5) e^{-2} / ((d - 1)!)^2$ of
$\mathrm{Var}(X_d)$. -/
noncomputable def degreeVarCoeff (d : ℕ) : ℝ :=
  Real.exp (-1) / ((d - 1).factorial : ℝ) -
    (((d : ℝ) ^ 2 - 4 * (d : ℝ) + 5) * Real.exp (-2)) / (((d - 1).factorial : ℝ) ^ 2)

/-- Definitional unfolding of `degreeVarCoeff`. -/
theorem degreeVarCoeff_def (d : ℕ) :
    degreeVarCoeff d =
      Real.exp (-1) / ((d - 1).factorial : ℝ) -
        (((d : ℝ) ^ 2 - 4 * (d : ℝ) + 5) * Real.exp (-2)) / (((d - 1).factorial : ℝ) ^ 2) := by
  rfl

/-- Leading linear coefficient $(2 d_1 + 2 d_2 - d_1 d_2 - 5) / ((d_1 - 1)! (d_2 - 1)! e^2)$ of
$\mathrm{Cov}(X_{d_1}, X_{d_2})$ for $d_1 \ne d_2$. -/
noncomputable def degreeCovCoeff (d₁ d₂ : ℕ) : ℝ :=
  (2 * (d₁ : ℝ) + 2 * (d₂ : ℝ) - (d₁ : ℝ) * (d₂ : ℝ) - 5) /
    (((d₁ - 1).factorial : ℝ) * ((d₂ - 1).factorial : ℝ) * Real.exp 2)

/-- Definitional unfolding of `degreeCovCoeff`. -/
theorem degreeCovCoeff_def (d₁ d₂ : ℕ) :
    degreeCovCoeff d₁ d₂ =
      (2 * (d₁ : ℝ) + 2 * (d₂ : ℝ) - (d₁ : ℝ) * (d₂ : ℝ) - 5) /
        (((d₁ - 1).factorial : ℝ) * ((d₂ - 1).factorial : ℝ) * Real.exp 2) := by rfl

/-- `degreeMeanCoeff d` is strictly positive for all `d : ℕ`. -/
theorem degreeMeanCoeff_pos (d : ℕ) : 0 < degreeMeanCoeff d := by
  rw [degreeMeanCoeff_def]; positivity

private lemma sq_sub_four_mul_add_five_le_factorial {d : ℕ} (hd : 5 ≤ d) :
    (d : ℝ) ^ 2 - 4 * (d : ℝ) + 5 ≤ ((d - 1).factorial : ℝ) := by
  refine Nat.le_induction (by norm_num [Nat.factorial]) (fun m hm ih ↦ ?_) d hd
  rw [Nat.add_sub_cancel, show m = (m - 1) + 1 by omega, Nat.factorial_succ,
    show m - 1 + 1 = m by omega, Nat.cast_mul]; push_cast
  have hm5 : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  linarith [mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ m),
    mul_nonneg (by linarith : (0 : ℝ) ≤ (m : ℝ) - 5) (sq_nonneg (m : ℝ))]

/-- For every `d ≥ 1`, `(d : ℝ) ^ 2 - 4 * d + 5 < ((d - 1).factorial : ℝ) * Real.exp 1`. -/
theorem sq_sub_four_mul_add_five_lt_factorial_mul_exp {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) ^ 2 - 4 * (d : ℝ) + 5 < ((d - 1).factorial : ℝ) * Real.exp 1 := by
  have he := Real.exp_one_gt_d9
  by_cases hd5 : d < 5
  · interval_cases d <;> norm_num [Nat.factorial] <;> linarith
  · have hle := sq_sub_four_mul_add_five_le_factorial (by omega : 5 ≤ d)
    have hfac_pos : (0 : ℝ) < ((d - 1).factorial : ℝ) := by positivity
    nlinarith

/-- Factored form of `degreeVarCoeff d` isolating `((d - 1)!) * exp 1 - (d^2 - 4d + 5)`. -/
theorem degreeVarCoeff_eq_div (d : ℕ) :
    degreeVarCoeff d =
      (((d - 1).factorial : ℝ) * Real.exp 1 - ((d : ℝ) ^ 2 - 4 * (d : ℝ) + 5)) /
        ((((d - 1).factorial : ℝ) * Real.exp 1) ^ 2) := by
  rw [degreeVarCoeff_def, Real.exp_neg, Real.exp_neg,
    show Real.exp 2 = Real.exp (1 + 1) by norm_num, Real.exp_add]
  have hf : ((d - 1).factorial : ℝ) ≠ 0 := by positivity
  have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  field_simp

/-- **Strict positivity of the asymptotic variance constant**: for every `d ≥ 1`,
`0 < degreeVarCoeff d`. -/
theorem degreeVarCoeff_pos {d : ℕ} (hd : 1 ≤ d) : 0 < degreeVarCoeff d := by
  rw [degreeVarCoeff_eq_div]
  exact div_pos (sub_pos.mpr (sq_sub_four_mul_add_five_lt_factorial_mul_exp hd)) (by positivity)

section SecondOrderExpansion

private def HasInvExpansion2 (f : ℕ → ℝ) (c₀ c₁ : ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∃ N : ℕ, 1 ≤ N ∧
    ∀ n : ℕ, N ≤ n → |f n - (c₀ + c₁ / (n : ℝ))| ≤ M / (n : ℝ) ^ 2

private lemma hasInvExpansion2_const (c : ℝ) : HasInvExpansion2 (fun _ ↦ c) c 0 :=
  ⟨0, le_rfl, 1, le_rfl, fun _ _ ↦ by simp⟩

private lemma hasInvExpansion2_one_sub_div (α : ℝ) :
    HasInvExpansion2 (fun n : ℕ ↦ 1 - α / (n : ℝ)) 1 (-α) :=
  ⟨0, le_rfl, 1, le_rfl, fun _ _ ↦ by simp [sub_eq_add_neg, neg_div]⟩

private lemma hasInvExpansion2_congr_eventually {f g : ℕ → ℝ} {c₀ c₁ : ℝ}
    (hf : HasInvExpansion2 f c₀ c₁) {N₀ : ℕ} (hfg : ∀ n : ℕ, N₀ ≤ n → f n = g n) :
    HasInvExpansion2 g c₀ c₁ := by
  obtain ⟨M, hM, N, hN, hb⟩ := hf
  refine ⟨M, hM, max N N₀, le_trans hN (le_max_left _ _), fun n hn ↦ ?_⟩
  rw [← hfg n (le_trans (le_max_right _ _) hn)]; exact hb n (le_trans (le_max_left _ _) hn)

private lemma hasInvExpansion2_const_mul {f : ℕ → ℝ} {c₀ c₁ : ℝ} (a : ℝ)
    (hf : HasInvExpansion2 f c₀ c₁) :
    HasInvExpansion2 (fun n ↦ a * f n) (a * c₀) (a * c₁) := by
  obtain ⟨M, hM, N, hN, hb⟩ := hf
  refine ⟨|a| * M, mul_nonneg (abs_nonneg a) hM, N, hN, fun n hn ↦ ?_⟩
  rw [show a * f n - (a * c₀ + a * c₁ / (n : ℝ)) = a * (f n - (c₀ + c₁ / (n : ℝ))) by ring,
    abs_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hb n hn) (abs_nonneg a)

private lemma hasInvExpansion2_mul {f g : ℕ → ℝ} {a₀ a₁ b₀ b₁ : ℝ}
    (hf : HasInvExpansion2 f a₀ a₁) (hg : HasInvExpansion2 g b₀ b₁) :
    HasInvExpansion2 (fun n ↦ f n * g n) (a₀ * b₀) (a₀ * b₁ + a₁ * b₀) := by
  obtain ⟨Mf, hMf, Nf, hNf, hbf⟩ := hf
  obtain ⟨Mg, hMg, Ng, _, hbg⟩ := hg
  let M := |a₁ * b₁| + (|a₀| + |a₁|) * Mg + (|b₀| + |b₁|) * Mf + Mf * Mg
  refine ⟨M, by positivity, max Nf Ng, le_trans hNf (le_max_left _ _), fun n hn ↦ ?_⟩
  have hnf : Nf ≤ n := le_trans (le_max_left _ _) hn
  have hng : Ng ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (le_trans hNf hnf)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hinv2_le : 1 / (n : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (sq_nonneg _)
  let rf := f n - (a₀ + a₁ / (n : ℝ))
  let rg := g n - (b₀ + b₁ / (n : ℝ))
  have hrf : |rf| ≤ Mf / (n : ℝ) ^ 2 := hbf n hnf
  have hrg : |rg| ≤ Mg / (n : ℝ) ^ 2 := hbg n hng
  have hident : f n * g n - (a₀ * b₀ + (a₀ * b₁ + a₁ * b₀) / (n : ℝ)) =
      (a₁ * b₁) / (n : ℝ) ^ 2 + (a₀ + a₁ / (n : ℝ)) * rg +
        (b₀ + b₁ / (n : ℝ)) * rf + rf * rg := by
    have hf_eq : f n = a₀ + a₁ / (n : ℝ) + rf := by simp [rf]
    have hg_eq : g n = b₀ + b₁ / (n : ℝ) + rg := by simp [rg]
    rw [hf_eq, hg_eq]; field_simp; ring
  have ha_le : |a₀ + a₁ / (n : ℝ)| ≤ |a₀| + |a₁| := (abs_add_le _ _).trans <| by
    rw [abs_div, abs_of_pos hn_pos]; linarith [div_le_self (abs_nonneg a₁) hn1]
  have hb_le : |b₀ + b₁ / (n : ℝ)| ≤ |b₀| + |b₁| := (abs_add_le _ _).trans <| by
    rw [abs_div, abs_of_pos hn_pos]; linarith [div_le_self (abs_nonneg b₁) hn1]
  have hterm1 : |(a₀ + a₁ / (n : ℝ)) * rg| ≤ (|a₀| + |a₁|) * (Mg / (n : ℝ) ^ 2) := by
    rw [abs_mul]; exact mul_le_mul ha_le hrg (abs_nonneg _) (by positivity)
  have hterm2 : |(b₀ + b₁ / (n : ℝ)) * rf| ≤ (|b₀| + |b₁|) * (Mf / (n : ℝ) ^ 2) := by
    rw [abs_mul]; exact mul_le_mul hb_le hrf (abs_nonneg _) (by positivity)
  have hrfg : |rf * rg| ≤ (Mf * Mg) / (n : ℝ) ^ 2 := by
    rw [abs_mul]
    calc |rf| * |rg| ≤ (Mf / (n : ℝ) ^ 2) * (Mg / (n : ℝ) ^ 2) :=
          mul_le_mul hrf hrg (abs_nonneg _) (by positivity)
      _ = ((Mf * Mg) / (n : ℝ) ^ 2) * (1 / (n : ℝ) ^ 2) := by ring
      _ ≤ ((Mf * Mg) / (n : ℝ) ^ 2) * 1 := mul_le_mul_of_nonneg_left hinv2_le (by positivity)
      _ = (Mf * Mg) / (n : ℝ) ^ 2 := mul_one _
  rw [hident]
  have htri1 := abs_add_le ((a₁ * b₁) / (n : ℝ) ^ 2 + (a₀ + a₁ / (n : ℝ)) * rg +
    (b₀ + b₁ / (n : ℝ)) * rf) (rf * rg)
  have htri2 := abs_add_le ((a₁ * b₁) / (n : ℝ) ^ 2 + (a₀ + a₁ / (n : ℝ)) * rg)
    ((b₀ + b₁ / (n : ℝ)) * rf)
  have htri3 := abs_add_le ((a₁ * b₁) / (n : ℝ) ^ 2) ((a₀ + a₁ / (n : ℝ)) * rg)
  have habs0 : |(a₁ * b₁) / (n : ℝ) ^ 2| = |a₁ * b₁| / (n : ℝ) ^ 2 := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hn_pos)]
  have hM_eq : |a₁ * b₁| / (n : ℝ) ^ 2 + (|a₀| + |a₁|) * (Mg / (n : ℝ) ^ 2) +
      (|b₀| + |b₁|) * (Mf / (n : ℝ) ^ 2) + (Mf * Mg) / (n : ℝ) ^ 2 = M / (n : ℝ) ^ 2 := by
    dsimp only [M]; ring
  linarith

private lemma hasInvExpansion2_descFactorial_div_pow (k : ℕ) :
    HasInvExpansion2 (fun n : ℕ ↦ ((n - 2).descFactorial k : ℝ) / (n : ℝ) ^ k)
      1 (-((k : ℝ) * ((k : ℝ) + 3) / 2)) := by
  have hprod : HasInvExpansion2
      (fun n : ℕ ↦ ∏ j ∈ Finset.range k, (1 - ((j : ℝ) + 2) / (n : ℝ)))
      1 (-((k : ℝ) * ((k : ℝ) + 3) / 2)) := by
    induction k with
    | zero => simpa using hasInvExpansion2_const 1
    | succ k ih =>
      simp_rw [Finset.prod_range_succ]
      convert hasInvExpansion2_mul ih (hasInvExpansion2_one_sub_div ((k : ℝ) + 2)) using 1 <;>
        push_cast <;> ring
  refine hasInvExpansion2_congr_eventually hprod (N₀ := k + 2) fun n hn ↦ ?_
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : (n : ℝ) ^ k = ∏ _j ∈ Finset.range k, (n : ℝ) := by simp
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, eq_div_iff (pow_ne_zero k hn0), hpow,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [Nat.sub_sub, Nat.cast_sub (by omega : 2 + j ≤ n)]; push_cast; field_simp; ring

private lemma hasInvExpansion2_one_sub_div_pow (c : ℝ) (hc : 0 ≤ c) (a : ℕ) :
    HasInvExpansion2 (fun n : ℕ ↦ (1 - c / (n : ℝ)) ^ (n - a))
      (Real.exp (-c)) (Real.exp (-c) * ((a : ℝ) * c - c ^ 2 / 2)) := by
  let β : ℝ := (a : ℝ) * c - c ^ 2 / 2
  let Cρ : ℝ := (a : ℝ) * c ^ 2 / 2 + 2 * c ^ 3
  have hCρ_nn : 0 ≤ Cρ := add_nonneg
    (div_nonneg (mul_nonneg (Nat.cast_nonneg a) (sq_nonneg c)) zero_le_two)
    (mul_nonneg zero_le_two (pow_nonneg hc 3))
  let M₀ : ℝ := (|β| + Cρ) ^ 2 + Cρ
  let N : ℕ := max (max (Nat.ceil (2 * c) + 1) (a + 1)) (Nat.ceil (|β| + Cρ) + 1)
  refine ⟨Real.exp (-c) * M₀, by positivity, N, by omega, fun n hn ↦ ?_⟩
  have hn_2c : Nat.ceil (2 * c) + 1 ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_a : a + 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_b : Nat.ceil (|β| + Cρ) + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h2c_lt : 2 * c < (n : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hn_2c)
  let x : ℝ := c / (n : ℝ)
  have hx_nonneg : 0 ≤ x := div_nonneg hc hn_pos.le
  have hx_le_half : x ≤ 1 / 2 := (div_le_iff₀ hn_pos).mpr (by linarith)
  have h1mx_pos : 0 < 1 - x := by linarith
  have hlog_raw := Real.abs_log_sub_add_sum_range_le
    (show |x| < 1 by rw [abs_of_nonneg hx_nonneg]; linarith) 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hlog_raw
  simp only [zero_add, pow_one, Nat.cast_zero, div_one, Nat.cast_one] at hlog_raw
  rw [abs_of_nonneg hx_nonneg] at hlog_raw
  let δ : ℝ := (x + x ^ 2 / (1 + 1)) + Real.log (1 - x)
  have hδ : |δ| ≤ 2 * c ^ 3 / (n : ℝ) ^ 3 := by
    have h3 : x ^ 3 / (1 - x) ≤ x ^ 3 / (1 / 2) :=
      div_le_div_of_nonneg_left (pow_nonneg hx_nonneg 3) (by norm_num) (by linarith)
    have h4 : x ^ 3 / (1 / 2) = 2 * c ^ 3 / (n : ℝ) ^ 3 := by dsimp only [x]; ring
    have h1 : |δ| ≤ x ^ 3 / (1 - x) := by dsimp only [δ]; norm_num at hlog_raw ⊢; exact hlog_raw
    linarith
  let ρ : ℝ := (a : ℝ) * c ^ 2 / (2 * (n : ℝ) ^ 2) + ((n : ℝ) - (a : ℝ)) * δ
  have hna_nonneg : 0 ≤ (n : ℝ) - (a : ℝ) := by
    have : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_succ_le hn_a
    linarith
  have hna_le : (n : ℝ) - (a : ℝ) ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) a]
  have hρ : |ρ| ≤ Cρ / (n : ℝ) ^ 2 := by
    have ht1 : 0 ≤ (a : ℝ) * c ^ 2 / (2 * (n : ℝ) ^ 2) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg a) (sq_nonneg c)) (by positivity)
    have htri : |ρ| ≤ (a : ℝ) * c ^ 2 / (2 * (n : ℝ) ^ 2) + ((n : ℝ) - (a : ℝ)) * |δ| := by
      dsimp only [ρ]
      exact (abs_add_le _ _).trans (by rw [abs_of_nonneg ht1, abs_mul, abs_of_nonneg hna_nonneg])
    have hmul_δ : ((n : ℝ) - (a : ℝ)) * |δ| ≤ (n : ℝ) * (2 * c ^ 3 / (n : ℝ) ^ 3) :=
      mul_le_mul hna_le hδ (abs_nonneg _) hn_pos.le
    have hCρ_eq : (a : ℝ) * c ^ 2 / (2 * (n : ℝ) ^ 2) + (n : ℝ) * (2 * c ^ 3 / (n : ℝ) ^ 3) =
        Cρ / (n : ℝ) ^ 2 := by dsimp only [Cρ]; field_simp
    linarith
  let u : ℝ := β / (n : ℝ) + ρ
  have hlog_eq : ((n : ℝ) - (a : ℝ)) * Real.log (1 - x) = -c + u := by
    have hlog_x : Real.log (1 - x) = -x - x ^ 2 / 2 + δ := by dsimp only [δ]; ring
    rw [hlog_x]; dsimp only [u, ρ, β, x]; field_simp; ring
  have hu_le_div : |u| ≤ (|β| + Cρ) / (n : ℝ) := by
    have htri : |u| ≤ |β| / (n : ℝ) + |ρ| := by
      dsimp only [u]; exact (abs_add_le _ _).trans (by rw [abs_div, abs_of_pos hn_pos])
    have hCρ_div : Cρ / (n : ℝ) ^ 2 ≤ Cρ / (n : ℝ) :=
      div_le_div_of_nonneg_left hCρ_nn hn_pos (by nlinarith)
    linarith [show |β| / (n : ℝ) + Cρ / (n : ℝ) = (|β| + Cρ) / (n : ℝ) by ring]
  have hu_le_one : |u| ≤ 1 := hu_le_div.trans <| div_le_one_of_le₀
    (le_of_lt (lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hn_b))) hn_pos.le
  have hpow_eq : (1 - x) ^ (n - a) = Real.exp (-c) * Real.exp u := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1mx_pos,
      Nat.cast_sub (Nat.le_of_succ_le hn_a), mul_comm, hlog_eq, Real.exp_add]
  have hexp_u := Real.abs_exp_sub_one_sub_id_le hu_le_one
  have hu_sq : u ^ 2 ≤ (|β| + Cρ) ^ 2 / (n : ℝ) ^ 2 := by
    rw [← sq_abs u, ← div_pow]; exact pow_le_pow_left₀ (abs_nonneg u) hu_le_div 2
  have hexp_diff : |Real.exp u - (1 + β / (n : ℝ))| ≤ M₀ / (n : ℝ) ^ 2 := by
    rw [show Real.exp u - (1 + β / (n : ℝ)) = (Real.exp u - 1 - u) + ρ by dsimp only [u]; ring]
    linarith [abs_add_le (Real.exp u - 1 - u) ρ,
      show (|β| + Cρ) ^ 2 / (n : ℝ) ^ 2 + Cρ / (n : ℝ) ^ 2 = M₀ / (n : ℝ) ^ 2 by
        dsimp only [M₀]; ring]
  change |(1 - x) ^ (n - a) - (Real.exp (-c) + Real.exp (-c) * β / (n : ℝ))| ≤
    Real.exp (-c) * M₀ / (n : ℝ) ^ 2
  rw [hpow_eq,
    show Real.exp (-c) * Real.exp u - (Real.exp (-c) + Real.exp (-c) * β / (n : ℝ)) =
      Real.exp (-c) * (Real.exp u - (1 + β / (n : ℝ))) by ring,
    abs_mul, abs_of_pos (Real.exp_pos (-c)), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hexp_diff (Real.exp_pos (-c)).le

private lemma isBigO_mul_n_sub_of_hasInvExpansion2 {f : ℕ → ℝ} {c₀ c₁ : ℝ}
    (hf : HasInvExpansion2 f c₀ c₁) :
    (fun n : ℕ ↦ (n : ℝ) * f n - c₀ * (n : ℝ)) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  obtain ⟨M, hM, N, hN, hb⟩ := hf
  rw [Asymptotics.isBigO_iff]
  refine ⟨|c₁| + M, Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (le_trans hN hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  simp only [Real.norm_eq_abs, abs_one, mul_one]
  rw [show (n : ℝ) * f n - c₀ * (n : ℝ) = c₁ + (n : ℝ) * (f n - (c₀ + c₁ / (n : ℝ))) by
    field_simp; ring]
  have htri := abs_add_le c₁ ((n : ℝ) * (f n - (c₀ + c₁ / (n : ℝ))))
  rw [abs_mul, abs_of_pos hn_pos] at htri
  have hmul := mul_le_mul_of_nonneg_left (hb n hn) hn_pos.le
  have hdiv : (n : ℝ) * (M / (n : ℝ) ^ 2) = M * (1 / (n : ℝ)) := by field_simp
  linarith [mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hn1 hn_pos.le) hM]

private lemma isBigO_mul_sq_n_sub_of_hasInvExpansion2 {F G : ℕ → ℝ} {c₀ α β : ℝ}
    (hF : HasInvExpansion2 F c₀ α) (hG : HasInvExpansion2 G c₀ β) :
    (fun n : ℕ ↦ (n : ℝ) ^ 2 * (F n - G n) - (α - β) * (n : ℝ)) =O[Filter.atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  obtain ⟨MF, _, NF, hNF, hbF⟩ := hF
  obtain ⟨MG, _, NG, _, hbG⟩ := hG
  rw [Asymptotics.isBigO_iff]
  refine ⟨MF + MG, Filter.eventually_atTop.mpr ⟨max NF NG, fun n hn ↦ ?_⟩⟩
  have hnf : NF ≤ n := le_trans (le_max_left _ _) hn
  have hng : NG ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) :=
    lt_of_lt_of_le zero_lt_one (Nat.one_le_cast.mpr (le_trans hNF hnf))
  simp only [Real.norm_eq_abs, abs_one, mul_one]
  rw [show (n : ℝ) ^ 2 * (F n - G n) - (α - β) * (n : ℝ) =
      (n : ℝ) ^ 2 * ((F n - (c₀ + α / (n : ℝ))) - (G n - (c₀ + β / (n : ℝ)))) by field_simp; ring,
    abs_mul, abs_of_pos (sq_pos_of_pos hn_pos)]
  calc (n : ℝ) ^ 2 * |(F n - (c₀ + α / (n : ℝ))) - (G n - (c₀ + β / (n : ℝ)))|
    _ ≤ (n : ℝ) ^ 2 * (|F n - (c₀ + α / (n : ℝ))| + |G n - (c₀ + β / (n : ℝ))|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (sq_nonneg _)
    _ ≤ (n : ℝ) ^ 2 * (MF / (n : ℝ) ^ 2 + MG / (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add (hbF n hnf) (hbG n hng)) (sq_nonneg _)
    _ = MF + MG := by field_simp

private lemma hasInvExpansion2_vertexDegreeProb {d : ℕ} (_hd : 1 ≤ d) :
    HasInvExpansion2 (fun n ↦ vertexDegreeProb n d) (degreeMeanCoeff d)
      (degreeMeanCoeff d * ((3 - (d - 1 : ℕ) - ((d - 1 : ℕ) : ℝ) ^ 2) / 2)) := by
  let k : ℕ := d - 1
  have hmul := hasInvExpansion2_const_mul (1 / (k.factorial : ℝ))
    (hasInvExpansion2_mul (hasInvExpansion2_descFactorial_div_pow k)
      (hasInvExpansion2_one_sub_div_pow 1 zero_le_one (k + 2)))
  have htarget : HasInvExpansion2
      (fun n : ℕ ↦ (1 / (k.factorial : ℝ)) *
        ((((n - 2).descFactorial k : ℝ) / (n : ℝ) ^ k) * (1 - 1 / (n : ℝ)) ^ (n - (k + 2))))
      (degreeMeanCoeff d) (degreeMeanCoeff d * ((3 - (k : ℝ) - (k : ℝ) ^ 2) / 2)) := by
    convert hmul using 1 <;> rw [degreeMeanCoeff_def] <;> dsimp only [k] <;> push_cast <;> ring
  refine hasInvExpansion2_congr_eventually htarget (N₀ := k + 2) fun n hn ↦ ?_
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hchoose : ((n - 2).choose k : ℝ) = ((n - 2).descFactorial k : ℝ) / (k.factorial : ℝ) := by
    rw [eq_div_iff (by positivity), ← Nat.cast_mul, mul_comm,
      Nat.descFactorial_eq_factorial_mul_choose]
  rw [vertexDegreeProb_def]
  change (1 / (k.factorial : ℝ)) *
      ((((n - 2).descFactorial k : ℝ) / (n : ℝ) ^ k) * (1 - 1 / (n : ℝ)) ^ (n - (k + 2))) =
    ((n - 2).choose k : ℝ) * (1 / (n : ℝ)) ^ k * (1 - 1 / (n : ℝ)) ^ (n - 2 - k)
  rw [hchoose, Nat.sub_sub n 2 k, Nat.add_comm 2 k, div_pow, one_pow]; field_simp

private lemma hasInvExpansion2_one_sub_inv_mul_pairDegreeProb {d₁ d₂ : ℕ} :
    let k₁ := d₁ - 1
    let k₂ := d₂ - 1
    let K := k₁ + k₂
    HasInvExpansion2 (fun n : ℕ ↦ (1 - 1 / (n : ℝ)) * pairDegreeProb n d₁ d₂)
      (Real.exp (-2) / ((k₁.factorial : ℝ) * (k₂.factorial : ℝ)))
      ((Real.exp (-2) / ((k₁.factorial : ℝ) * (k₂.factorial : ℝ))) *
        ((2 + (K : ℝ) - (K : ℝ) ^ 2) / 2)) := by
  intro k₁ k₂ K
  have hmul := hasInvExpansion2_const_mul (1 / ((k₁.factorial : ℝ) * (k₂.factorial : ℝ)))
    (hasInvExpansion2_mul
      (hasInvExpansion2_mul (hasInvExpansion2_one_sub_div 1)
        (hasInvExpansion2_descFactorial_div_pow K))
      (hasInvExpansion2_one_sub_div_pow 2 (by norm_num) (K + 2)))
  have htarget : HasInvExpansion2
      (fun n : ℕ ↦ (1 / ((k₁.factorial : ℝ) * (k₂.factorial : ℝ))) *
        (((1 - 1 / (n : ℝ)) * (((n - 2).descFactorial K : ℝ) / (n : ℝ) ^ K)) *
          (1 - 2 / (n : ℝ)) ^ (n - (K + 2))))
      (Real.exp (-2) / ((k₁.factorial : ℝ) * (k₂.factorial : ℝ)))
      ((Real.exp (-2) / ((k₁.factorial : ℝ) * (k₂.factorial : ℝ))) *
        ((2 + (K : ℝ) - (K : ℝ) ^ 2) / 2)) := by
    convert hmul using 1 <;> push_cast <;> ring
  refine hasInvExpansion2_congr_eventually htarget (N₀ := K + 2) fun n hn ↦ ?_
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [pairDegreeProb_def]
  split_ifs with hle; swap; · omega
  have hfac_nat : (n - 2).descFactorial K * (n - 2 - K).factorial = (n - 2).factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm K.factorial,
      Nat.choose_mul_factorial_mul_factorial hle]
  have hfac : ((n - 2).factorial : ℝ) =
      ((n - 2).descFactorial K : ℝ) * ((n - 2 - K).factorial : ℝ) := by
    exact_mod_cast hfac_nat.symm
  have hdesc : (((n - 2).factorial : ℝ) /
      (((k₁.factorial : ℝ) * (k₂.factorial : ℝ) * ((n - 2 - k₁ - k₂).factorial : ℝ)))) =
      (((n - 2).descFactorial K : ℝ) / ((k₁.factorial : ℝ) * (k₂.factorial : ℝ))) := by
    rw [show n - 2 - k₁ - k₂ = n - 2 - K by omega, hfac]
    have : ((n - 2 - K).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  change (1 / ((k₁.factorial : ℝ) * (k₂.factorial : ℝ))) *
      (((1 - 1 / (n : ℝ)) * (((n - 2).descFactorial K : ℝ) / (n : ℝ) ^ K)) *
        (1 - 2 / (n : ℝ)) ^ (n - (K + 2))) =
    (1 - 1 / (n : ℝ)) *
      ((((n - 2).factorial : ℝ) /
          (((k₁.factorial : ℝ) * (k₂.factorial : ℝ) * ((n - 2 - k₁ - k₂).factorial : ℝ)))) *
        (1 / (n : ℝ)) ^ K * (1 - 2 / (n : ℝ)) ^ (n - 2 - k₁ - k₂))
  rw [hdesc, show n - 2 - k₁ - k₂ = n - (K + 2) by omega, div_pow, one_pow]; field_simp

private lemma isBigO_pair_sub_prod_mean {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    (fun n : ℕ ↦
        (n : ℝ) * ((n : ℝ) - 1) * pairDegreeProb n d₁ d₂ -
          ((n : ℝ) * vertexDegreeProb n d₁) * ((n : ℝ) * vertexDegreeProb n d₂) -
          degreeCovCoeff d₁ d₂ * (n : ℝ)) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  let k₁ := d₁ - 1
  let k₂ := d₂ - 1
  let K := k₁ + k₂
  let c₀ : ℝ := Real.exp (-2) / ((k₁.factorial : ℝ) * (k₂.factorial : ℝ))
  let α : ℝ := c₀ * ((2 + (K : ℝ) - (K : ℝ) ^ 2) / 2)
  let β : ℝ := c₀ * (((3 - (k₁ : ℝ) - (k₁ : ℝ) ^ 2) + (3 - (k₂ : ℝ) - (k₂ : ℝ) ^ 2)) / 2)
  have hF : HasInvExpansion2 (fun n : ℕ ↦ (1 - 1 / (n : ℝ)) * pairDegreeProb n d₁ d₂) c₀ α :=
    hasInvExpansion2_one_sub_inv_mul_pairDegreeProb
  have hexp2 : Real.exp (-1) * Real.exp (-1) = Real.exp (-2) := by rw [← Real.exp_add]; norm_num
  have hG : HasInvExpansion2
      (fun n : ℕ ↦ vertexDegreeProb n d₁ * vertexDegreeProb n d₂) c₀ β := by
    convert hasInvExpansion2_mul
      (hasInvExpansion2_vertexDegreeProb hd₁) (hasInvExpansion2_vertexDegreeProb hd₂) using 1
    · dsimp only [c₀, k₁, k₂]
      rw [degreeMeanCoeff_def, degreeMeanCoeff_def, div_mul_div_comm, hexp2]
    · dsimp only [β, c₀, k₁, k₂]; rw [degreeMeanCoeff_def, degreeMeanCoeff_def]
      have hprod_c : Real.exp (-1) / (k₁.factorial : ℝ) * (Real.exp (-1) / (k₂.factorial : ℝ)) =
          Real.exp (-2) / ((k₁.factorial : ℝ) * (k₂.factorial : ℝ)) := by
        rw [div_mul_div_comm, hexp2]
      calc Real.exp (-2) / ((k₁.factorial : ℝ) * (k₂.factorial : ℝ)) *
            ((3 - (k₁ : ℝ) - (k₁ : ℝ) ^ 2 + (3 - (k₂ : ℝ) - (k₂ : ℝ) ^ 2)) / 2)
        _ = (Real.exp (-1) / (k₁.factorial : ℝ) * (Real.exp (-1) / (k₂.factorial : ℝ))) *
              ((3 - (k₁ : ℝ) - (k₁ : ℝ) ^ 2) / 2 + (3 - (k₂ : ℝ) - (k₂ : ℝ) ^ 2) / 2) := by
            rw [hprod_c]; ring
        _ = _ := by ring
  have hcoeff : α - β = degreeCovCoeff d₁ d₂ := by
    dsimp only [α, β, c₀, K]; rw [degreeCovCoeff_def, Real.exp_neg]
    have hd1_eq : (d₁ : ℝ) = (k₁ : ℝ) + 1 := by
      dsimp only [k₁]; rw [Nat.cast_sub hd₁, Nat.cast_one]; ring
    have hd2_eq : (d₂ : ℝ) = (k₂ : ℝ) + 1 := by
      dsimp only [k₂]; rw [Nat.cast_sub hd₂, Nat.cast_one]; ring
    rw [hd1_eq, hd2_eq]; dsimp only [k₁, k₂]; push_cast
    have hf1 : (((d₁ - 1).factorial : ℝ)) ≠ 0 := by positivity
    have hf2 : (((d₂ - 1).factorial : ℝ)) ≠ 0 := by positivity
    have he2 : Real.exp 2 ≠ 0 := (Real.exp_pos 2).ne'
    field_simp; ring
  have hbig := isBigO_mul_sq_n_sub_of_hasInvExpansion2 hF hG
  rw [hcoeff] at hbig
  refine hbig.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) Filter.EventuallyEq.rfl
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only; field_simp

end SecondOrderExpansion

/-- **Asymptotic expectation of $X_d$**: for every `1 ≤ d`,
$\mathbb{E}[X_d] = \frac{e^{-1}}{(d - 1)!}\, n + O(1)$ as $n \to \infty$. -/
theorem isBigO_integral_degreeCountRV_sub {d : ℕ} (hd : 1 ≤ d) :
    (fun n : ℕ ↦
        (∫ T, degreeCountRV n d T ∂uniformTreeMeasure n) - degreeMeanCoeff d * (n : ℝ))
      =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine (isBigO_mul_n_sub_of_hasInvExpansion2 (hasInvExpansion2_vertexDegreeProb hd)).congr'
    (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩) Filter.EventuallyEq.rfl
  dsimp only; rw [integral_degreeCountRV_eq_mul_vertexDegreeProb hn hd]

/-- **Asymptotic variance of $X_d$**: for every `1 ≤ d`,
$\mathrm{Var}(X_d) = \left(\frac{e^{-1}}{(d - 1)!} - \frac{(d^2 - 4d + 5)e^{-2}}{(d - 1)!^2}\right)
n + O(1)$ as $n \to \infty$. -/
theorem isBigO_variance_degreeCountRV_sub {d : ℕ} (hd : 1 ≤ d) :
    (fun n : ℕ ↦
        ProbabilityTheory.variance (degreeCountRV n d) (uniformTreeMeasure n) -
          degreeVarCoeff d * (n : ℝ))
      =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  have hsum := (isBigO_pair_sub_prod_mean hd hd).add
    (isBigO_mul_n_sub_of_hasInvExpansion2 (hasInvExpansion2_vertexDegreeProb hd))
  have hvar_eq : degreeCovCoeff d d + degreeMeanCoeff d = degreeVarCoeff d := by
    rw [degreeCovCoeff_def, degreeMeanCoeff_def, degreeVarCoeff_def, Real.exp_neg 2]
    have hf : ((d - 1).factorial : ℝ) ≠ 0 := by positivity
    have he : Real.exp 2 ≠ 0 := (Real.exp_pos 2).ne'
    field_simp; ring
  refine hsum.congr' (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩) Filter.EventuallyEq.rfl
  dsimp only [Pi.add_apply]; rw [variance_degreeCountRV hn hd, ← hvar_eq]; ring

/-- **Asymptotic covariance of $(X_{d_1}, X_{d_2})$ for distinct degrees**: for all `1 ≤ d₁`,
`1 ≤ d₂` with `d₁ ≠ d₂`,
$\mathrm{Cov}(X_{d_1}, X_{d_2}) = \frac{2 d_1 + 2 d_2 - d_1 d_2 - 5}{(d_1 - 1)!(d_2 - 1)! e^2}\, n
+ O(1)$ as $n \to \infty$. -/
theorem isBigO_covariance_degreeCountRV_sub {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hne : d₁ ≠ d₂) :
    (fun n : ℕ ↦
        ProbabilityTheory.covariance (degreeCountRV n d₁) (degreeCountRV n d₂)
            (uniformTreeMeasure n) - degreeCovCoeff d₁ d₂ * (n : ℝ))
      =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine (isBigO_pair_sub_prod_mean hd₁ hd₂).congr'
    (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩) Filter.EventuallyEq.rfl
  dsimp only; rw [covariance_degreeCountRV hn hd₁ hd₂ hne]

/-- **Asymptotic covariance of $(X_{d_1}, X_{d_2})$ under `1 < d₁ < d₂`**. -/
theorem isBigO_covariance_degreeCountRV_sub_of_one_lt_lt {d₁ d₂ : ℕ} (hd₁ : 1 < d₁)
    (hd₁₂ : d₁ < d₂) :
    (fun n : ℕ ↦
        ProbabilityTheory.covariance (degreeCountRV n d₁) (degreeCountRV n d₂)
            (uniformTreeMeasure n) - degreeCovCoeff d₁ d₂ * (n : ℝ))
      =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
  isBigO_covariance_degreeCountRV_sub (by omega) (by omega) hd₁₂.ne

private lemma tendsto_div_n_of_sub_isBigO_one {f : ℕ → ℝ} {c : ℝ}
    (h : (fun n : ℕ ↦ f n - c * (n : ℝ)) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    Tendsto (fun n : ℕ ↦ f n / (n : ℝ)) atTop (𝓝 c) := by
  obtain ⟨M, hM⟩ := Asymptotics.isBigO_iff.mp h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hM
  have hzero : Tendsto (fun n : ℕ ↦ f n / (n : ℝ) - c) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ ↦ |M| / (n : ℝ))
      (Filter.eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩)
      (by simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (le_trans (le_max_right _ _) hn)
    have hb := hN n (le_trans (le_max_left _ _) hn)
    simp only [Real.norm_eq_abs, abs_one, mul_one] at hb ⊢
    rw [show f n / (n : ℝ) - c = (f n - c * (n : ℝ)) / (n : ℝ) by field_simp,
      abs_div, abs_of_pos hn_pos]
    exact div_le_div_of_nonneg_right (hb.trans (le_abs_self M)) hn_pos.le
  simpa using hzero.add_const c

/-- Scaling limit $\mathbb{E}[X_d] / n \to e^{-1} / (d - 1)!$ for `1 ≤ d`. -/
theorem tendsto_integral_degreeCountRV_div_n {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ ↦ (∫ T, degreeCountRV n d T ∂uniformTreeMeasure n) / (n : ℝ))
      atTop (𝓝 (degreeMeanCoeff d)) :=
  tendsto_div_n_of_sub_isBigO_one (isBigO_integral_degreeCountRV_sub hd)

/-- Scaling limit $\mathrm{Var}(X_d) / n \to \mathrm{degreeVarCoeff}(d)$ for `1 ≤ d`. -/
theorem tendsto_variance_degreeCountRV_div_n {d : ℕ} (hd : 1 ≤ d) :
    Tendsto
      (fun n : ℕ ↦
        ProbabilityTheory.variance (degreeCountRV n d) (uniformTreeMeasure n) / (n : ℝ))
      atTop (𝓝 (degreeVarCoeff d)) :=
  tendsto_div_n_of_sub_isBigO_one (isBigO_variance_degreeCountRV_sub hd)

/-- For every `1 ≤ d`, `Var[degreeCountRV n d; uniformTreeMeasure n]` is eventually strictly
positive as `n → ∞`. -/
theorem eventually_variance_degreeCountRV_pos {d : ℕ} (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop,
      0 < ProbabilityTheory.variance (degreeCountRV n d) (uniformTreeMeasure n) := by
  have ht := (tendsto_variance_degreeCountRV_div_n hd).eventually
    (Ioi_mem_nhds (degreeVarCoeff_pos hd))
  filter_upwards [ht, eventually_gt_atTop 0] with n hn hn0
  exact (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hn0)).mp hn

/-- Scaling limit $\mathrm{Cov}(X_{d_1}, X_{d_2}) / n \to \mathrm{degreeCovCoeff}(d_1, d_2)$ for
`1 ≤ d₁`, `1 ≤ d₂`, `d₁ ≠ d₂`. -/
theorem tendsto_covariance_degreeCountRV_div_n {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hne : d₁ ≠ d₂) :
    Tendsto
      (fun n : ℕ ↦
        ProbabilityTheory.covariance (degreeCountRV n d₁) (degreeCountRV n d₂)
          (uniformTreeMeasure n) / (n : ℝ))
      atTop (𝓝 (degreeCovCoeff d₁ d₂)) :=
  tendsto_div_n_of_sub_isBigO_one (isBigO_covariance_degreeCountRV_sub hd₁ hd₂ hne)

/-! ### 4. Limiting Correlation Coefficient, Positive Definiteness, and Source Erratum -/

/-- Empirical Pearson correlation coefficient of `(degreeCountRV n d₁, degreeCountRV n d₂)` under
`uniformTreeMeasure n`. -/
noncomputable def degreeCorr (n d₁ d₂ : ℕ) : ℝ :=
  ProbabilityTheory.covariance (degreeCountRV n d₁) (degreeCountRV n d₂) (uniformTreeMeasure n) /
    Real.sqrt (ProbabilityTheory.variance (degreeCountRV n d₁) (uniformTreeMeasure n) *
      ProbabilityTheory.variance (degreeCountRV n d₂) (uniformTreeMeasure n))

/-- Definitional unfolding of `degreeCorr`. -/
theorem degreeCorr_def (n d₁ d₂ : ℕ) :
    degreeCorr n d₁ d₂ =
      ProbabilityTheory.covariance (degreeCountRV n d₁) (degreeCountRV n d₂)
          (uniformTreeMeasure n) /
        Real.sqrt (ProbabilityTheory.variance (degreeCountRV n d₁) (uniformTreeMeasure n) *
          ProbabilityTheory.variance (degreeCountRV n d₂) (uniformTreeMeasure n)) := by rfl

private lemma sq_covariance_le_mul_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    ProbabilityTheory.covariance X Y μ ^ 2 ≤
      ProbabilityTheory.variance X μ * ProbabilityTheory.variance Y μ := by
  by_cases hvy : ProbabilityTheory.variance Y μ = 0
  · have hae := ProbabilityTheory.ae_eq_integral_of_variance_eq_zero hY hvy
    have hcov0 : ProbabilityTheory.covariance X Y μ = 0 := by
      rw [ProbabilityTheory.covariance]; refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with ω hω; simp [hω]
    rw [hcov0, hvy]; norm_num
  · have hvy_pos : 0 < ProbabilityTheory.variance Y μ :=
      lt_of_le_of_ne (ProbabilityTheory.variance_nonneg Y μ) (Ne.symm hvy)
    let a := ProbabilityTheory.variance Y μ
    let b := -ProbabilityTheory.covariance X Y μ
    have hnonneg : 0 ≤ ProbabilityTheory.variance (a • X + b • Y) μ :=
      ProbabilityTheory.variance_nonneg _ μ
    rw [ProbabilityTheory.variance_add (hX.const_smul a) (hY.const_smul b),
      ProbabilityTheory.variance_smul, ProbabilityTheory.variance_smul,
      ProbabilityTheory.covariance_smul_left, ProbabilityTheory.covariance_smul_right] at hnonneg
    have hquad : a ^ 2 * ProbabilityTheory.variance X μ +
          2 * (a * (b * ProbabilityTheory.covariance X Y μ)) +
          b ^ 2 * ProbabilityTheory.variance Y μ =
        ProbabilityTheory.variance Y μ *
          (ProbabilityTheory.variance X μ * ProbabilityTheory.variance Y μ -
            ProbabilityTheory.covariance X Y μ ^ 2) := by dsimp only [a, b]; ring
    rw [hquad] at hnonneg; nlinarith

/-- Cauchy--Schwarz bound: `|degreeCorr n d₁ d₂| ≤ 1` for all `n, d₁, d₂ : ℕ`. -/
theorem abs_degreeCorr_le_one (n d₁ d₂ : ℕ) : |degreeCorr n d₁ d₂| ≤ 1 := by
  rw [degreeCorr_def, abs_div]
  set v₁ := ProbabilityTheory.variance (degreeCountRV n d₁) (uniformTreeMeasure n)
  set v₂ := ProbabilityTheory.variance (degreeCountRV n d₂) (uniformTreeMeasure n)
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  by_cases hprod : v₁ * v₂ = 0
  · rw [hprod, Real.sqrt_zero, div_zero]; norm_num
  · have hv_pos : 0 < v₁ * v₂ := lt_of_le_of_ne
      (mul_nonneg (ProbabilityTheory.variance_nonneg _ _) (ProbabilityTheory.variance_nonneg _ _))
      (Ne.symm hprod)
    rw [div_le_one (Real.sqrt_pos.mpr hv_pos), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt
      (sq_covariance_le_mul_variance (memLp_degreeCountRV n d₁ 2) (memLp_degreeCountRV n d₂ 2))

/-- Limiting Pearson correlation coefficient of $(X_{d_1}, X_{d_2})$ as $n \to \infty$. -/
noncomputable def degreeLimitingCorr (d₁ d₂ : ℕ) : ℝ :=
  degreeCovCoeff d₁ d₂ / Real.sqrt (degreeVarCoeff d₁ * degreeVarCoeff d₂)

/-- Definitional unfolding of `degreeLimitingCorr`. -/
theorem degreeLimitingCorr_def (d₁ d₂ : ℕ) :
    degreeLimitingCorr d₁ d₂ =
      degreeCovCoeff d₁ d₂ / Real.sqrt (degreeVarCoeff d₁ * degreeVarCoeff d₂) := by rfl

/-- Simplified factorial-exponential formula for `degreeLimitingCorr d₁ d₂` (`1 ≤ d₁`, `1 ≤ d₂`). -/
theorem degreeLimitingCorr_eq {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    degreeLimitingCorr d₁ d₂ =
      (2 * (d₁ : ℝ) + 2 * (d₂ : ℝ) - (d₁ : ℝ) * (d₂ : ℝ) - 5) /
        Real.sqrt
          ((((d₁ - 1).factorial : ℝ) * Real.exp 1 - ((d₁ : ℝ) ^ 2 - 4 * (d₁ : ℝ) + 5)) *
            (((d₂ - 1).factorial : ℝ) * Real.exp 1 - ((d₂ : ℝ) ^ 2 - 4 * (d₂ : ℝ) + 5))) := by
  rw [degreeLimitingCorr_def, degreeCovCoeff_def, degreeVarCoeff_eq_div d₁,
    degreeVarCoeff_eq_div d₂]
  set A₁ := ((d₁ - 1).factorial : ℝ) * Real.exp 1 - ((d₁ : ℝ) ^ 2 - 4 * (d₁ : ℝ) + 5)
  set A₂ := ((d₂ - 1).factorial : ℝ) * Real.exp 1 - ((d₂ : ℝ) ^ 2 - 4 * (d₂ : ℝ) + 5)
  set D := ((d₁ - 1).factorial : ℝ) * ((d₂ - 1).factorial : ℝ) * Real.exp 2
  have hA₁ : 0 < A₁ := sub_pos.mpr (sq_sub_four_mul_add_five_lt_factorial_mul_exp hd₁)
  have hA₂ : 0 < A₂ := sub_pos.mpr (sq_sub_four_mul_add_five_lt_factorial_mul_exp hd₂)
  have hD : 0 < D := by dsimp only [D]; positivity
  have hden_eq : ((((d₁ - 1).factorial : ℝ) * Real.exp 1) ^ 2) *
      ((((d₂ - 1).factorial : ℝ) * Real.exp 1) ^ 2) = D ^ 2 := by
    dsimp only [D]; rw [show Real.exp 2 = Real.exp (1 + 1) by norm_num, Real.exp_add]; ring
  rw [div_mul_div_comm, hden_eq, Real.sqrt_div (mul_pos hA₁ hA₂).le, Real.sqrt_sq hD.le,
    div_div_div_cancel_right₀ hD.ne']

/-- Equivalent `exp (-1)` form of `degreeLimitingCorr d₁ d₂` (`1 ≤ d₁`, `1 ≤ d₂`), exhibiting the
exact factors `(d_i - 1)!` and `exp 1` relative to the expression printed in the source preprint. -/
theorem degreeLimitingCorr_eq_exp_neg_one {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    degreeLimitingCorr d₁ d₂ =
      (2 * (d₁ : ℝ) + 2 * (d₂ : ℝ) - (d₁ : ℝ) * (d₂ : ℝ) - 5) /
        (Real.exp 1 * Real.sqrt
          ((((d₁ - 1).factorial : ℝ) - ((d₁ : ℝ) ^ 2 - 4 * (d₁ : ℝ) + 5) * Real.exp (-1)) *
            (((d₂ - 1).factorial : ℝ) - ((d₂ : ℝ) ^ 2 - 4 * (d₂ : ℝ) + 5) * Real.exp (-1)))) := by
  rw [degreeLimitingCorr_eq hd₁ hd₂]
  set B₁ := ((d₁ - 1).factorial : ℝ) - ((d₁ : ℝ) ^ 2 - 4 * (d₁ : ℝ) + 5) * Real.exp (-1)
  set B₂ := ((d₂ - 1).factorial : ℝ) - ((d₂ : ℝ) ^ 2 - 4 * (d₂ : ℝ) + 5) * Real.exp (-1)
  have hrad : (((d₁ - 1).factorial : ℝ) * Real.exp 1 - ((d₁ : ℝ) ^ 2 - 4 * (d₁ : ℝ) + 5)) *
      (((d₂ - 1).factorial : ℝ) * Real.exp 1 - ((d₂ : ℝ) ^ 2 - 4 * (d₂ : ℝ) + 5)) =
      (Real.exp 1) ^ 2 * (B₁ * B₂) := by
    dsimp only [B₁, B₂]; rw [Real.exp_neg]
    have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    field_simp
  rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos 1).le]

/-- **Convergence of empirical Pearson correlation**: for all `1 ≤ d₁`, `1 ≤ d₂` with `d₁ ≠ d₂`,
`degreeCorr n d₁ d₂ → degreeLimitingCorr d₁ d₂` as `n → ∞`. -/
theorem tendsto_degreeCorr {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hne : d₁ ≠ d₂) :
    Tendsto (fun n : ℕ ↦ degreeCorr n d₁ d₂) atTop (𝓝 (degreeLimitingCorr d₁ d₂)) := by
  have hcov := tendsto_covariance_degreeCountRV_div_n hd₁ hd₂ hne
  have hden := ((tendsto_variance_degreeCountRV_div_n hd₁).mul
    (tendsto_variance_degreeCountRV_div_n hd₂)).sqrt
  have hden_ne : Real.sqrt (degreeVarCoeff d₁ * degreeVarCoeff d₂) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (degreeVarCoeff_pos hd₁) (degreeVarCoeff_pos hd₂))).ne'
  have hquot := hcov.div hden hden_ne
  rw [← degreeLimitingCorr_def] at hquot
  refine hquot.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  dsimp only [Pi.div_apply]
  rw [degreeCorr_def, div_mul_div_comm, ← sq, Real.sqrt_div (mul_nonneg
      (ProbabilityTheory.variance_nonneg _ _) (ProbabilityTheory.variance_nonneg _ _)),
    Real.sqrt_sq hn_pos.le, div_div_div_cancel_right₀ hn_pos.ne']

/-- **Convergence of empirical Pearson correlation** specialized to `1 < d₁ < d₂`. -/
theorem tendsto_degreeCorr_of_one_lt_lt {d₁ d₂ : ℕ} (hd₁ : 1 < d₁) (hd₁₂ : d₁ < d₂) :
    Tendsto (fun n : ℕ ↦ degreeCorr n d₁ d₂) atTop (𝓝 (degreeLimitingCorr d₁ d₂)) :=
  tendsto_degreeCorr (by omega) (by omega) hd₁₂.ne

private lemma ratio_le_one_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    ((d : ℝ) ^ 2 - 4 * (d : ℝ) + 5) / ((d - 1).factorial : ℝ) ≤ 1 := by
  rw [div_le_one (by positivity)]
  by_cases hd5 : d < 5
  · interval_cases d <;> norm_num [Nat.factorial]
  · exact sq_sub_four_mul_add_five_le_factorial (by omega)

private lemma ratio_le_five_twelfths_of_five_le {d : ℕ} (hd : 5 ≤ d) :
    ((d : ℝ) ^ 2 - 4 * (d : ℝ) + 5) / ((d - 1).factorial : ℝ) ≤ 5 / 12 := by
  rw [div_le_iff₀ (by positivity)]
  refine Nat.le_induction (by norm_num [Nat.factorial]) (fun m hm ih ↦ ?_) d hd
  rw [Nat.add_sub_cancel, show m = (m - 1) + 1 by omega, Nat.factorial_succ,
    show m - 1 + 1 = m by omega, Nat.cast_mul]; push_cast
  have hm5 : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  linarith [mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ m),
    mul_nonneg (by linarith : (0 : ℝ) ≤ (m : ℝ) - 5) (sq_nonneg (m : ℝ))]

private lemma pos_det_one_left {m : ℕ} (hm : 2 ≤ m) :
    0 < (((1 - 1).factorial : ℝ) * Real.exp 1 - (((1 : ℕ) : ℝ) ^ 2 - 4 * ((1 : ℕ) : ℝ) + 5)) *
          (((m - 1).factorial : ℝ) * Real.exp 1 - ((m : ℝ) ^ 2 - 4 * (m : ℝ) + 5)) -
        (2 * ((1 : ℕ) : ℝ) + 2 * (m : ℝ) - ((1 : ℕ) : ℝ) * (m : ℝ) - 5) ^ 2 := by
  have he := Real.exp_one_gt_d9
  by_cases hm5 : 5 ≤ m
  · have hlag :
        (((1 - 1).factorial : ℝ) * Real.exp 1 - (((1 : ℕ) : ℝ) ^ 2 - 4 * ((1 : ℕ) : ℝ) + 5)) *
            (((m - 1).factorial : ℝ) * Real.exp 1 - ((m : ℝ) ^ 2 - 4 * (m : ℝ) + 5)) -
          (2 * ((1 : ℕ) : ℝ) + 2 * (m : ℝ) - ((1 : ℕ) : ℝ) * (m : ℝ) - 5) ^ 2 =
        ((m - 1).factorial : ℝ) * Real.exp 1 *
            (Real.exp 1 - (2 + ((m : ℝ) ^ 2 - 4 * (m : ℝ) + 5) / ((m - 1).factorial : ℝ))) +
          (1 - (m : ℝ)) ^ 2 := by
      have hfm : ((m - 1).factorial : ℝ) ≠ 0 := by positivity
      simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one]; field_simp; ring
    rw [hlag]
    have hrm := ratio_le_five_twelfths_of_five_le hm5
    have hprod_pos : 0 < ((m - 1).factorial : ℝ) * Real.exp 1 := by positivity
    have hdiff_pos : 0 < Real.exp 1 -
        (2 + ((m : ℝ) ^ 2 - 4 * (m : ℝ) + 5) / ((m - 1).factorial : ℝ)) := by linarith
    nlinarith [sq_nonneg (1 - (m : ℝ))]
  · interval_cases m <;> norm_num [Nat.factorial] <;> nlinarith

private lemma pos_det_scaled {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hne : d₁ ≠ d₂) :
    0 < (((d₁ - 1).factorial : ℝ) * Real.exp 1 - ((d₁ : ℝ) ^ 2 - 4 * (d₁ : ℝ) + 5)) *
          (((d₂ - 1).factorial : ℝ) * Real.exp 1 - ((d₂ : ℝ) ^ 2 - 4 * (d₂ : ℝ) + 5)) -
        (2 * (d₁ : ℝ) + 2 * (d₂ : ℝ) - (d₁ : ℝ) * (d₂ : ℝ) - 5) ^ 2 := by
  by_cases hboth : 2 ≤ d₁ ∧ 2 ≤ d₂
  · have he := Real.exp_one_gt_d9
    have hlag : (((d₁ - 1).factorial : ℝ) * Real.exp 1 - ((d₁ : ℝ) ^ 2 - 4 * (d₁ : ℝ) + 5)) *
          (((d₂ - 1).factorial : ℝ) * Real.exp 1 - ((d₂ : ℝ) ^ 2 - 4 * (d₂ : ℝ) + 5)) -
        (2 * (d₁ : ℝ) + 2 * (d₂ : ℝ) - (d₁ : ℝ) * (d₂ : ℝ) - 5) ^ 2 =
      ((d₁ - 1).factorial : ℝ) * ((d₂ - 1).factorial : ℝ) * Real.exp 1 *
          (Real.exp 1 - (((d₁ : ℝ) ^ 2 - 4 * (d₁ : ℝ) + 5) / ((d₁ - 1).factorial : ℝ) +
            ((d₂ : ℝ) ^ 2 - 4 * (d₂ : ℝ) + 5) / ((d₂ - 1).factorial : ℝ))) +
        ((d₁ : ℝ) - (d₂ : ℝ)) ^ 2 := by
      have hf1 : ((d₁ - 1).factorial : ℝ) ≠ 0 := by positivity
      have hf2 : ((d₂ - 1).factorial : ℝ) ≠ 0 := by positivity
      field_simp; ring
    rw [hlag]
    have hr1 := ratio_le_one_of_two_le hboth.1
    have hr2 := ratio_le_one_of_two_le hboth.2
    have hprod_pos :
        0 < ((d₁ - 1).factorial : ℝ) * ((d₂ - 1).factorial : ℝ) * Real.exp 1 := by positivity
    have hdiff_pos : 0 < Real.exp 1 -
        (((d₁ : ℝ) ^ 2 - 4 * (d₁ : ℝ) + 5) / ((d₁ - 1).factorial : ℝ) +
          ((d₂ : ℝ) ^ 2 - 4 * (d₂ : ℝ) + 5) / ((d₂ - 1).factorial : ℝ)) := by linarith
    nlinarith [sq_nonneg ((d₁ : ℝ) - (d₂ : ℝ))]
  · rcases eq_or_lt_of_le hd₁ with rfl | hd1_gt
    · exact pos_det_one_left (by omega)
    · obtain rfl : d₂ = 1 := by omega
      have hsym := pos_det_one_left (m := d₁) (by omega)
      ring_nf at hsym ⊢; exact hsym

/-- **Strict positive-determinant inequality for the limiting covariance matrix**: for all `1 ≤ d₁`,
`1 ≤ d₂` with `d₁ ≠ d₂`, `degreeCovCoeff d₁ d₂ ^ 2 < degreeVarCoeff d₁ * degreeVarCoeff d₂`. -/
theorem sq_degreeCovCoeff_lt_mul_degreeVarCoeff {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hne : d₁ ≠ d₂) :
    degreeCovCoeff d₁ d₂ ^ 2 < degreeVarCoeff d₁ * degreeVarCoeff d₂ := by
  have hdet := pos_det_scaled hd₁ hd₂ hne
  rw [degreeCovCoeff_def, degreeVarCoeff_eq_div d₁, degreeVarCoeff_eq_div d₂]
  set D := ((d₁ - 1).factorial : ℝ) * ((d₂ - 1).factorial : ℝ) * Real.exp 2
  have hD : 0 < D := by dsimp only [D]; positivity
  have hden_eq : ((((d₁ - 1).factorial : ℝ) * Real.exp 1) ^ 2) *
      ((((d₂ - 1).factorial : ℝ) * Real.exp 1) ^ 2) = D ^ 2 := by
    dsimp only [D]; rw [show Real.exp 2 = Real.exp (1 + 1) by norm_num, Real.exp_add]; ring
  rw [div_pow, div_mul_div_comm, hden_eq, div_lt_div_iff_of_pos_right (sq_pos_of_pos hD)]
  linarith

/-- **Strict Cauchy--Schwarz bound on the limiting correlation**: for all `1 ≤ d₁`, `1 ≤ d₂` with
`d₁ ≠ d₂`, `|degreeLimitingCorr d₁ d₂| < 1`. -/
theorem abs_degreeLimitingCorr_lt_one {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (hne : d₁ ≠ d₂) : |degreeLimitingCorr d₁ d₂| < 1 := by
  rw [degreeLimitingCorr_def, abs_div]
  have hsqrt_pos : 0 < Real.sqrt (degreeVarCoeff d₁ * degreeVarCoeff d₂) :=
    Real.sqrt_pos.mpr (mul_pos (degreeVarCoeff_pos hd₁) (degreeVarCoeff_pos hd₂))
  rw [abs_of_pos hsqrt_pos, div_lt_one hsqrt_pos, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (sq_degreeCovCoeff_lt_mul_degreeVarCoeff hd₁ hd₂ hne)

/-- The literal algebraic expression printed for the limiting correlation coefficient of
$(X_{d_1}, X_{d_2})$ in the source preprint (prior to correcting the two factorial/exponential
simplification slips in the denominator; compare `degreeLimitingCorr_eq_exp_neg_one`). -/
noncomputable def paperDisplayedCorr (d₁ d₂ : ℕ) : ℝ :=
  (2 * (d₁ : ℝ) + 2 * (d₂ : ℝ) - (d₁ : ℝ) * (d₂ : ℝ) - 5) /
    Real.sqrt
      ((Real.sqrt ((d₁ - 1).factorial : ℝ) - ((d₁ : ℝ) ^ 2 - 4 * (d₁ : ℝ) + 5) * Real.exp (-1)) *
        (Real.sqrt ((d₂ - 1).factorial : ℝ) - ((d₂ : ℝ) ^ 2 - 4 * (d₂ : ℝ) + 5) * Real.exp (-1)))

/-- Definitional unfolding of `paperDisplayedCorr`. -/
theorem paperDisplayedCorr_def (d₁ d₂ : ℕ) :
    paperDisplayedCorr d₁ d₂ =
      (2 * (d₁ : ℝ) + 2 * (d₂ : ℝ) - (d₁ : ℝ) * (d₂ : ℝ) - 5) /
        Real.sqrt
          ((Real.sqrt ((d₁ - 1).factorial : ℝ) -
              ((d₁ : ℝ) ^ 2 - 4 * (d₁ : ℝ) + 5) * Real.exp (-1)) *
            (Real.sqrt ((d₂ - 1).factorial : ℝ) -
              ((d₂ : ℝ) ^ 2 - 4 * (d₂ : ℝ) + 5) * Real.exp (-1))) := by rfl

/-- At `(d₁, d₂) = (2, 3)` (`1 < d₁ < d₂`), both factors under the square root of
`paperDisplayedCorr 2 3` are strictly positive, confirming that its evaluation involves genuine
real square roots rather than totalization on negative inputs. -/
theorem paperDisplayedCorr_radicand_pos_two_three :
    0 < Real.sqrt ((2 - 1).factorial : ℝ) -
        (((2 : ℕ) : ℝ) ^ 2 - 4 * ((2 : ℕ) : ℝ) + 5) * Real.exp (-1) ∧
      0 < Real.sqrt ((3 - 1).factorial : ℝ) -
        (((3 : ℕ) : ℝ) ^ 2 - 4 * ((3 : ℕ) : ℝ) + 5) * Real.exp (-1) := by
  have he_lt := Real.exp_neg_one_lt_d9
  have hsqrt2_gt : (1.414 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  exact ⟨by norm_num [Nat.factorial], by norm_num [Nat.factorial]; linarith⟩

/-- **Erratum counterexample (`(d₁, d₂) = (2, 3)`)**: although `1 < 2 < 3`, the literal expression
`paperDisplayedCorr 2 3` printed in the source preprint is strictly less than `-1`, violating
Cauchy--Schwarz for any correlation coefficient. -/
theorem paperDisplayedCorr_lt_neg_one_two_three : paperDisplayedCorr 2 3 < -1 := by
  obtain ⟨hpos1, hpos2⟩ := paperDisplayedCorr_radicand_pos_two_three
  have he_gt := Real.exp_neg_one_gt_d9
  have hsqrt2_lt : Real.sqrt 2 < 1.415 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [paperDisplayedCorr_def]
  set f₁ := Real.sqrt ((2 - 1).factorial : ℝ) -
    (((2 : ℕ) : ℝ) ^ 2 - 4 * ((2 : ℕ) : ℝ) + 5) * Real.exp (-1)
  set f₂ := Real.sqrt ((3 - 1).factorial : ℝ) -
    (((3 : ℕ) : ℝ) ^ 2 - 4 * ((3 : ℕ) : ℝ) + 5) * Real.exp (-1)
  have hf1_lt : f₁ < 0.633 := by dsimp only [f₁]; norm_num [Nat.factorial]; linarith
  have hf2_lt : f₂ < 0.681 := by dsimp only [f₂]; norm_num [Nat.factorial]; linarith
  have hsqrt_pos : 0 < Real.sqrt (f₁ * f₂) := Real.sqrt_pos.mpr (mul_pos hpos1 hpos2)
  have hsqrt_lt : Real.sqrt (f₁ * f₂) < 1 := by rw [Real.sqrt_lt' one_pos]; nlinarith
  have hnum : (2 * ((2 : ℕ) : ℝ) + 2 * ((3 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) - 5) = -1 := by
    norm_num
  rw [hnum, div_lt_iff₀ hsqrt_pos]; linarith

/-- **Erratum convergence refutation (`(d₁, d₂) = (2, 3)`)**: the Pearson correlation sequence
`degreeCorr n 2 3` does not converge to `paperDisplayedCorr 2 3` as `n → ∞`. -/
theorem tendsto_corr_ne_paperDisplayedCorr_two_three :
    ¬ Tendsto (fun n : ℕ ↦ degreeCorr n 2 3) atTop (𝓝 (paperDisplayedCorr 2 3)) := by
  intro hbad
  have htrue := tendsto_degreeCorr_of_one_lt_lt (by decide : 1 < 2) (by decide : 2 < 3)
  have heq : paperDisplayedCorr 2 3 = degreeLimitingCorr 2 3 := tendsto_nhds_unique hbad htrue
  have habs := abs_degreeLimitingCorr_lt_one (by decide : 1 ≤ 2) (by decide : 1 ≤ 3)
    (by decide : 2 ≠ 3)
  linarith [paperDisplayedCorr_lt_neg_one_two_three, neg_lt_of_abs_lt habs]

end Papers.arxiv_2201_07326
