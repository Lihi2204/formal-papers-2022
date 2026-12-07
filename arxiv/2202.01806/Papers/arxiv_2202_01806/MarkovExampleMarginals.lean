module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Jiang, Mohamed Seif, Ravi Tandon, Ming
   Li, "Answering Count Queries for Genomic Data with Perfect Privacy", arXiv:2202.01806 (v2),
   https://arxiv.org/abs/2202.01806, DOI: https://doi.org/10.1109/TIFS.2023.3288812. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_01806.LocalIllustrativeExample
public import Papers.arxiv_2202_01806.MarkovPrior

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Block Marginals and Conditional Probabilities for 4-Position Markov Priors

Marginal, joint marginal, and conditional block probability formulas for the 4-position symmetric
first-order Markov genomic prior (`genomicMarkovPrior 3`) in Cases 1 and 2 of the illustrative
example from `arXiv:2202.01806v2` (Section V):

- `fin4TupleEquiv`, `ns1Equiv`, `s1Equiv`, `ns2Equiv`, `s2Equiv`: finite-product equivalences for
  the 4-position sequence space and Case 1/Case 2 block coordinates.
- `blockProb_markov4_pair01`, `blockProb_markov4_singleton1`,
  `toReal_jointMarginalPMF_markov4_case1`, `blockProb_markov4_case1_S_uniform`,
  `toReal_jointMarginalPMF_markov4_case2`, `blockProb_markov4_case2_S`: exact block marginal
  evaluations.
- `case2_condBlockProb_eq`, `case2_denom_pos`, `case2_all_supported`: general Case 2 conditional
  probability formula and positivity/full-support lemmas for $\phi \in (0, 1)$.

## Source correspondence

- `main.tex`: Section V Markov transition model and Section V-B
  mechanism evaluations.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2202_01806

local instance instNonemptyGenomicBaseMarginals : Nonempty GenomicBase := ⟨.A⟩

/-! ### 4-Tuple Equivalences and Block Marginals for Markov Priors -/

section MarkovExampleMarginals

/-- Equivalence between length-4 sequences `Fin 4 → α` and 4-tuples `α × α × α × α`. -/
def fin4TupleEquiv {α : Type*} :
    (Fin 4 → α) ≃ α × α × α × α where
  toFun x := (x 0, x 1, x 2, x 3)
  invFun t i := match i with
    | 0 => t.1
    | 1 => t.2.1
    | 2 => t.2.2.1
    | 3 => t.2.2.2
  left_inv x := funext fun i ↦ by fin_cases i <;> rfl
  right_inv _ := rfl

/-- Expand a sum over `Fin 4 → GenomicBase` into four nested sums over `GenomicBase`. -/
lemma sum_fin4_genomicBase (f : (Fin 4 → GenomicBase) → ℝ) :
    ∑ x : Fin 4 → GenomicBase, f x =
      ∑ a : GenomicBase, ∑ b : GenomicBase, ∑ c : GenomicBase, ∑ d : GenomicBase,
        f (fin4TupleEquiv.symm (a, b, c, d)) := by
  rw [Fintype.sum_equiv fin4TupleEquiv f
    (fun t ↦ f (fin4TupleEquiv.symm t)) (fun x ↦ by simp)]
  simp_rw [Fintype.sum_prod_type]

/-- Real-valued probability of a 4-tuple `(a, b, c, d)` under `genomicMarkovPrior 3 p₀ φ`. -/
lemma toReal_markov4_tuple (p₀ : PMF GenomicBase) (φ : ℝ) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (a b c d : GenomicBase) :
    (genomicMarkovPrior 3 p₀ φ hφ0 hφ1 (fin4TupleEquiv.symm (a, b, c, d))).toReal =
      (p₀ a).toReal * genomicMarkovTransition φ a b *
        genomicMarkovTransition φ b c * genomicMarkovTransition φ c d := by
  rw [toReal_genomicMarkovPrior_apply, Fin.prod_univ_three]
  dsimp [fin4TupleEquiv]
  ring

/-- Equivalence identifying Case 1 non-sensitive queried assignments with `GenomicBase ×
GenomicBase`. -/
def ns1Equiv :
    (nonSensitiveQueryLocs exampleQueryLocs exampleCase1SensitiveLocs → GenomicBase) ≃
      GenomicBase × GenomicBase where
  toFun u := (u ⟨0, mem_ns1_0⟩, u ⟨1, mem_ns1_1⟩)
  invFun p i := if i.1 = 0 then p.1 else p.2
  left_inv u := funext fun ⟨i, hi⟩ ↦ by
    rcases mem_ns1_cases hi with rfl | rfl <;> rfl
  right_inv _ := rfl

/-- Evaluation of `ns1Equiv.symm (a, b)` at coordinate `0`. -/
@[simp] lemma ns1Equiv_symm_zero (a b : GenomicBase) :
    ns1Equiv.symm (a, b) ⟨0, mem_ns1_0⟩ = a := by rfl

/-- Evaluation of `ns1Equiv.symm (a, b)` at coordinate `1`. -/
@[simp] lemma ns1Equiv_symm_one (a b : GenomicBase) :
    ns1Equiv.symm (a, b) ⟨1, mem_ns1_1⟩ = b := by rfl

/-- Equivalence identifying Case 1 sensitive assignments with `GenomicBase × GenomicBase`. -/
def s1Equiv :
    (exampleCase1SensitiveLocs → GenomicBase) ≃ GenomicBase × GenomicBase where
  toFun w := (w ⟨2, mem_s1_2⟩, w ⟨3, mem_s1_3⟩)
  invFun p i := if i.1 = 2 then p.1 else p.2
  left_inv w := funext fun ⟨i, hi⟩ ↦ by
    rcases mem_s1_cases hi with rfl | rfl <;> rfl
  right_inv _ := rfl

/-- Evaluation of `s1Equiv.symm (a, b)` at coordinate `2`. -/
@[simp] lemma s1Equiv_symm_two (a b : GenomicBase) :
    s1Equiv.symm (a, b) ⟨2, mem_s1_2⟩ = a := by rfl

/-- Evaluation of `s1Equiv.symm (a, b)` at coordinate `3`. -/
@[simp] lemma s1Equiv_symm_three (a b : GenomicBase) :
    s1Equiv.symm (a, b) ⟨3, mem_s1_3⟩ = b := by rfl

/-- Equivalence identifying Case 2 non-sensitive queried assignments with `GenomicBase`. -/
def ns2Equiv :
    (nonSensitiveQueryLocs exampleQueryLocs exampleCase2SensitiveLocs → GenomicBase) ≃
      GenomicBase where
  toFun u := u ⟨0, mem_ns2_0⟩
  invFun a _ := a
  left_inv u := funext fun ⟨i, hi⟩ ↦ by
    have hi0 := mem_ns2_eq hi
    subst hi0
    rfl
  right_inv _ := rfl

/-- Pointwise evaluation of `ns2Equiv.symm a`. -/
@[simp] lemma ns2Equiv_symm_apply (a : GenomicBase)
    (i : nonSensitiveQueryLocs exampleQueryLocs exampleCase2SensitiveLocs) :
    ns2Equiv.symm a i = a := by rfl

/-- Equivalence identifying Case 2 sensitive assignments with `GenomicBase × GenomicBase`. -/
def s2Equiv :
    (exampleCase2SensitiveLocs → GenomicBase) ≃ GenomicBase × GenomicBase where
  toFun w := (w ⟨1, mem_s2_1⟩, w ⟨2, mem_s2_2⟩)
  invFun p i := if i.1 = 1 then p.1 else p.2
  left_inv w := funext fun ⟨i, hi⟩ ↦ by
    rcases mem_s2_cases hi with rfl | rfl <;> rfl
  right_inv _ := rfl

/-- Evaluation of `s2Equiv.symm (a, b)` at coordinate `1`. -/
@[simp] lemma s2Equiv_symm_one (a b : GenomicBase) :
    s2Equiv.symm (a, b) ⟨1, mem_s2_1⟩ = a := by rfl

/-- Evaluation of `s2Equiv.symm (a, b)` at coordinate `2`. -/
@[simp] lemma s2Equiv_symm_two (a b : GenomicBase) :
    s2Equiv.symm (a, b) ⟨2, mem_s2_2⟩ = b := by rfl

private lemma blockProb_eq_sum_ite_toReal {N : ℕ} {𝒳 : Type*} [Fintype 𝒳] [DecidableEq 𝒳]
    (P : PMF (Fin N → 𝒳)) (I : Finset (Fin N)) (u : I → 𝒳) :
    blockProb P I u = ∑ x : Fin N → 𝒳, if u = I.restrict x then (P x).toReal else 0 := by
  classical
  rw [blockProb_def, marginalPMF_def, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun x _ ↦ by
      split_ifs <;> [exact P.apply_ne_top x; exact ENNReal.zero_ne_top]]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : u = I.restrict x
  · simp [h]
  · simp [h]

private lemma toReal_jointMarginalPMF_eq_sum_ite_toReal {N : ℕ} {𝒳 : Type*}
    [Fintype 𝒳] [DecidableEq 𝒳] (P : PMF (Fin N → 𝒳)) (I J : Finset (Fin N))
    (u : I → 𝒳) (w : J → 𝒳) :
    (jointMarginalPMF P I J (u, w)).toReal =
      ∑ x : Fin N → 𝒳, if (u, w) = (I.restrict x, J.restrict x) then (P x).toReal else 0 := by
  classical
  rw [jointMarginalPMF_def, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun x _ ↦ by
      split_ifs <;> [exact P.apply_ne_top x; exact ENNReal.zero_ne_top]]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : (u, w) = (I.restrict x, J.restrict x)
  · simp [h]
  · simp [h]

private lemma sum_fin4_markov4_if (p₀ : PMF GenomicBase) (φ : ℝ) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    {q : (Fin 4 → GenomicBase) → Prop} [DecidablePred q]
    {r : GenomicBase → GenomicBase → GenomicBase → GenomicBase → Prop}
    [∀ a b c d, Decidable (r a b c d)]
    (hiff : ∀ a b c d, q (fin4TupleEquiv.symm (a, b, c, d)) ↔ r a b c d) :
    (∑ x : Fin 4 → GenomicBase,
        if q x then (genomicMarkovPrior 3 p₀ φ hφ0 hφ1 x).toReal else 0) =
      ∑ a : GenomicBase, ∑ b : GenomicBase, ∑ c : GenomicBase, ∑ d : GenomicBase,
        if r a b c d then
          (p₀ a).toReal * genomicMarkovTransition φ a b *
            genomicMarkovTransition φ b c * genomicMarkovTransition φ c d
        else 0 := by
  rw [sum_fin4_genomicBase]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  by_cases hr : r a b c d
  · have hq : q (fin4TupleEquiv.symm (a, b, c, d)) := (hiff a b c d).mpr hr
    simp only [hr, hq, ↓reduceIte, toReal_markov4_tuple]
  · have hnq : ¬ q (fin4TupleEquiv.symm (a, b, c, d)) := fun h ↦ hr ((hiff a b c d).mp h)
    simp only [hr, hnq, ↓reduceIte]

/-- Marginal block probability of `v` on `exampleQueryLocs = {0, 1}` under `genomicMarkovPrior 3`.
-/
lemma blockProb_markov4_pair01 (p₀ : PMF GenomicBase) (φ : ℝ) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (v : exampleQueryLocs → GenomicBase) :
    blockProb (genomicMarkovPrior 3 p₀ φ hφ0 hφ1) exampleQueryLocs v =
      (p₀ (v ⟨0, mem_exampleQueryLocs_0⟩)).toReal *
        genomicMarkovTransition φ
          (v ⟨0, mem_exampleQueryLocs_0⟩) (v ⟨1, mem_exampleQueryLocs_1⟩) := by
  classical
  rw [blockProb_eq_sum_ite_toReal]
  have hiff : ∀ a b c d : GenomicBase,
      v = exampleQueryLocs.restrict (fin4TupleEquiv.symm (a, b, c, d)) ↔
        a = v ⟨0, mem_exampleQueryLocs_0⟩ ∧ b = v ⟨1, mem_exampleQueryLocs_1⟩ :=
    fun a b c d ↦ by
    constructor
    · intro h
      exact ⟨by simpa [Finset.restrict_def, fin4TupleEquiv] using
          (congrFun h ⟨0, mem_exampleQueryLocs_0⟩).symm,
        by simpa [Finset.restrict_def, fin4TupleEquiv] using
          (congrFun h ⟨1, mem_exampleQueryLocs_1⟩).symm⟩
    · rintro ⟨h0, h1⟩
      funext ⟨i, hi⟩
      rcases mem_exampleQueryLocs_cases hi with rfl | rfl
      · simpa [Finset.restrict_def, fin4TupleEquiv] using h0.symm
      · simpa [Finset.restrict_def, fin4TupleEquiv] using h1.symm
  rw [sum_fin4_markov4_if p₀ φ hφ0 hφ1 hiff,
    Finset.sum_eq_single (v ⟨0, mem_exampleQueryLocs_0⟩)]
  · rw [Finset.sum_eq_single (v ⟨1, mem_exampleQueryLocs_1⟩)]
    · simp only [true_and, ↓reduceIte]
      have hcd : ∀ c : GenomicBase,
          ∑ d : GenomicBase,
            (p₀ (v ⟨0, mem_exampleQueryLocs_0⟩)).toReal *
              genomicMarkovTransition φ
                (v ⟨0, mem_exampleQueryLocs_0⟩) (v ⟨1, mem_exampleQueryLocs_1⟩) *
              genomicMarkovTransition φ (v ⟨1, mem_exampleQueryLocs_1⟩) c *
              genomicMarkovTransition φ c d =
            (p₀ (v ⟨0, mem_exampleQueryLocs_0⟩)).toReal *
              genomicMarkovTransition φ
                (v ⟨0, mem_exampleQueryLocs_0⟩) (v ⟨1, mem_exampleQueryLocs_1⟩) *
              genomicMarkovTransition φ (v ⟨1, mem_exampleQueryLocs_1⟩) c := fun c ↦ by
        rw [← Finset.mul_sum, sum_genomicMarkovTransition, mul_one]
      simp_rw [hcd, ← Finset.mul_sum, sum_genomicMarkovTransition, mul_one]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha; simp [ha]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Marginal block probability at coordinate `{1}` under `genomicMarkovPrior 3`. -/
lemma blockProb_markov4_singleton1 (p₀ : PMF GenomicBase) (φ : ℝ)
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (t : GenomicBase) :
    blockProb (genomicMarkovPrior 3 p₀ φ hφ0 hφ1) {1} (fun _ ↦ t) =
      ∑ a : GenomicBase, (p₀ a).toReal * genomicMarkovTransition φ a t := by
  classical
  rw [blockProb_eq_sum_ite_toReal]
  have hiff : ∀ a b c d : GenomicBase,
      (fun _ : ({1} : Finset (Fin 4)) ↦ t) =
          ({1} : Finset (Fin 4)).restrict (fin4TupleEquiv.symm (a, b, c, d)) ↔
        b = t := fun a b c d ↦ by
    constructor
    · intro h
      simpa [Finset.restrict_def, fin4TupleEquiv] using (congrFun h ⟨1, by decide⟩).symm
    · intro h1; funext ⟨i, hi⟩
      have : i = 1 := Finset.mem_singleton.mp hi
      subst this
      simpa [Finset.restrict_def, fin4TupleEquiv] using h1.symm
  rw [sum_fin4_markov4_if p₀ φ hφ0 hφ1 hiff]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single t]
  · simp only [↓reduceIte]
    have hcd : ∀ c : GenomicBase,
        ∑ d : GenomicBase,
          (p₀ a).toReal * genomicMarkovTransition φ a t *
            genomicMarkovTransition φ t c * genomicMarkovTransition φ c d =
          (p₀ a).toReal * genomicMarkovTransition φ a t *
            genomicMarkovTransition φ t c := fun c ↦ by
      rw [← Finset.mul_sum, sum_genomicMarkovTransition, mul_one]
    simp_rw [hcd, ← Finset.mul_sum, sum_genomicMarkovTransition, mul_one]
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Real-valued Case 1 joint marginal probability under `genomicMarkovPrior 3`. -/
lemma toReal_jointMarginalPMF_markov4_case1 (p₀ : PMF GenomicBase) (φ : ℝ)
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (u : nonSensitiveQueryLocs exampleQueryLocs exampleCase1SensitiveLocs → GenomicBase)
    (w : exampleCase1SensitiveLocs → GenomicBase) :
    (jointMarginalPMF (genomicMarkovPrior 3 p₀ φ hφ0 hφ1)
        (nonSensitiveQueryLocs exampleQueryLocs exampleCase1SensitiveLocs)
        exampleCase1SensitiveLocs (u, w)).toReal =
      (p₀ (u ⟨0, mem_ns1_0⟩)).toReal *
        genomicMarkovTransition φ (u ⟨0, mem_ns1_0⟩) (u ⟨1, mem_ns1_1⟩) *
        genomicMarkovTransition φ (u ⟨1, mem_ns1_1⟩) (w ⟨2, mem_s1_2⟩) *
        genomicMarkovTransition φ (w ⟨2, mem_s1_2⟩) (w ⟨3, mem_s1_3⟩) := by
  classical
  rw [toReal_jointMarginalPMF_eq_sum_ite_toReal]
  have hiff : ∀ a b c d : GenomicBase,
      (u, w) =
          ((nonSensitiveQueryLocs exampleQueryLocs exampleCase1SensitiveLocs).restrict
              (fin4TupleEquiv.symm (a, b, c, d)),
            exampleCase1SensitiveLocs.restrict (fin4TupleEquiv.symm (a, b, c, d))) ↔
        a = u ⟨0, mem_ns1_0⟩ ∧ b = u ⟨1, mem_ns1_1⟩ ∧
          c = w ⟨2, mem_s1_2⟩ ∧ d = w ⟨3, mem_s1_3⟩ := fun a b c d ↦ by
    constructor
    · intro h
      have hu := (Prod.mk.inj h).1
      have hw := (Prod.mk.inj h).2
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [Finset.restrict_def, fin4TupleEquiv] using (congrFun hu ⟨0, mem_ns1_0⟩).symm
      · simpa [Finset.restrict_def, fin4TupleEquiv] using (congrFun hu ⟨1, mem_ns1_1⟩).symm
      · simpa [Finset.restrict_def, fin4TupleEquiv] using (congrFun hw ⟨2, mem_s1_2⟩).symm
      · simpa [Finset.restrict_def, fin4TupleEquiv] using (congrFun hw ⟨3, mem_s1_3⟩).symm
    · rintro ⟨h0, h1, h2, h3⟩
      refine Prod.ext (funext fun ⟨i, hi⟩ ↦ ?_) (funext fun ⟨i, hi⟩ ↦ ?_)
      · rcases mem_ns1_cases hi with rfl | rfl
        · simpa [Finset.restrict_def, fin4TupleEquiv] using h0.symm
        · simpa [Finset.restrict_def, fin4TupleEquiv] using h1.symm
      · rcases mem_s1_cases hi with rfl | rfl
        · simpa [Finset.restrict_def, fin4TupleEquiv] using h2.symm
        · simpa [Finset.restrict_def, fin4TupleEquiv] using h3.symm
  rw [sum_fin4_markov4_if p₀ φ hφ0 hφ1 hiff, Finset.sum_eq_single (u ⟨0, mem_ns1_0⟩)]
  · rw [Finset.sum_eq_single (u ⟨1, mem_ns1_1⟩)]
    · rw [Finset.sum_eq_single (w ⟨2, mem_s1_2⟩)]
      · rw [Finset.sum_eq_single (w ⟨3, mem_s1_3⟩)]
        · simp
        · intro d _ hd; simp [hd]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha; simp [ha]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_jointMarginal_snd {N : ℕ} (P : PMF (Fin N → GenomicBase))
    (I J : Finset (Fin N)) (w : J → GenomicBase) :
    ∑ u : I → GenomicBase, (jointMarginalPMF P I J (u, w)).toReal = blockProb P J w := by
  have hmap : (jointMarginalPMF P I J).map Prod.snd = marginalPMF P J := by
    rw [jointMarginalPMF_def, marginalPMF_def, PMF.map_comp]; rfl
  rw [blockProb_def, ← hmap, PMF.map_snd_apply_fintype,
    ENNReal.toReal_sum fun u _ ↦ (jointMarginalPMF P I J).apply_ne_top (u, w)]

/-- Case 1 sensitive block marginal probability under a uniform initial distribution. -/
lemma blockProb_markov4_case1_S_uniform (φ : ℝ) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (w : exampleCase1SensitiveLocs → GenomicBase) :
    blockProb (genomicMarkovPrior 3 (PMF.uniformFintype GenomicBase) φ hφ0 hφ1)
        exampleCase1SensitiveLocs w =
      (1 / 4 : ℝ) * genomicMarkovTransition φ (w ⟨2, mem_s1_2⟩) (w ⟨3, mem_s1_3⟩) := by
  let P := genomicMarkovPrior 3 (PMF.uniformFintype GenomicBase) φ hφ0 hφ1
  rw [← sum_jointMarginal_snd P (nonSensitiveQueryLocs exampleQueryLocs exampleCase1SensitiveLocs)
    exampleCase1SensitiveLocs w]
  rw [Fintype.sum_equiv ns1Equiv
    (fun u ↦ (jointMarginalPMF P _ exampleCase1SensitiveLocs (u, w)).toReal)
    (fun p ↦ (jointMarginalPMF P _ exampleCase1SensitiveLocs (ns1Equiv.symm p, w)).toReal)
    (fun u ↦ by simp)]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ a b : GenomicBase,
      (jointMarginalPMF P _ exampleCase1SensitiveLocs (ns1Equiv.symm (a, b), w)).toReal =
        (1 / 4 : ℝ) * genomicMarkovTransition φ a b *
          genomicMarkovTransition φ b (w ⟨2, mem_s1_2⟩) *
          genomicMarkovTransition φ (w ⟨2, mem_s1_2⟩) (w ⟨3, mem_s1_3⟩) := by
    intro a b
    rw [toReal_jointMarginalPMF_markov4_case1]
    simp only [ns1Equiv_symm_zero, ns1Equiv_symm_one, PMF.uniformFintype_apply, card_genomicBase]
    norm_num
  simp_rw [hterm]
  have hsum_a : ∀ b : GenomicBase,
      ∑ a : GenomicBase, (1 / 4 : ℝ) * genomicMarkovTransition φ a b = 1 / 4 := fun b ↦ by
    simp_rw [genomicMarkovTransition_comm φ _ b, ← Finset.mul_sum,
      sum_genomicMarkovTransition, mul_one]
  rw [Finset.sum_comm]
  have hinner : ∀ b : GenomicBase,
      ∑ a : GenomicBase,
          (1 / 4 : ℝ) * genomicMarkovTransition φ a b *
            genomicMarkovTransition φ b (w ⟨2, mem_s1_2⟩) *
            genomicMarkovTransition φ (w ⟨2, mem_s1_2⟩) (w ⟨3, mem_s1_3⟩) =
        (1 / 4 : ℝ) * genomicMarkovTransition φ b (w ⟨2, mem_s1_2⟩) *
          genomicMarkovTransition φ (w ⟨2, mem_s1_2⟩) (w ⟨3, mem_s1_3⟩) := fun b ↦ by
    simp_rw [← Finset.sum_mul, hsum_a b]
  simp_rw [hinner]
  rw [← Finset.sum_mul]
  have hsum_b :
      ∑ b : GenomicBase, (1 / 4 : ℝ) * genomicMarkovTransition φ b (w ⟨2, mem_s1_2⟩) = 1 / 4 := by
    simp_rw [genomicMarkovTransition_comm φ _ (w ⟨2, mem_s1_2⟩), ← Finset.mul_sum,
      sum_genomicMarkovTransition, mul_one]
  rw [hsum_b]

/-- Real-valued Case 2 joint marginal probability under `genomicMarkovPrior 3`. -/
lemma toReal_jointMarginalPMF_markov4_case2 (p₀ : PMF GenomicBase) (φ : ℝ)
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1)
    (u : nonSensitiveQueryLocs exampleQueryLocs exampleCase2SensitiveLocs → GenomicBase)
    (w : exampleCase2SensitiveLocs → GenomicBase) :
    (jointMarginalPMF (genomicMarkovPrior 3 p₀ φ hφ0 hφ1)
        (nonSensitiveQueryLocs exampleQueryLocs exampleCase2SensitiveLocs)
        exampleCase2SensitiveLocs (u, w)).toReal =
      (p₀ (u ⟨0, mem_ns2_0⟩)).toReal *
        genomicMarkovTransition φ (u ⟨0, mem_ns2_0⟩) (w ⟨1, mem_s2_1⟩) *
        genomicMarkovTransition φ (w ⟨1, mem_s2_1⟩) (w ⟨2, mem_s2_2⟩) := by
  classical
  rw [toReal_jointMarginalPMF_eq_sum_ite_toReal]
  have hiff : ∀ a b c d : GenomicBase,
      (u, w) =
          ((nonSensitiveQueryLocs exampleQueryLocs exampleCase2SensitiveLocs).restrict
              (fin4TupleEquiv.symm (a, b, c, d)),
            exampleCase2SensitiveLocs.restrict (fin4TupleEquiv.symm (a, b, c, d))) ↔
        a = u ⟨0, mem_ns2_0⟩ ∧ b = w ⟨1, mem_s2_1⟩ ∧ c = w ⟨2, mem_s2_2⟩ := fun a b c d ↦ by
    constructor
    · intro h
      have hu := (Prod.mk.inj h).1
      have hw := (Prod.mk.inj h).2
      refine ⟨?_, ?_, ?_⟩
      · simpa [Finset.restrict_def, fin4TupleEquiv] using (congrFun hu ⟨0, mem_ns2_0⟩).symm
      · simpa [Finset.restrict_def, fin4TupleEquiv] using (congrFun hw ⟨1, mem_s2_1⟩).symm
      · simpa [Finset.restrict_def, fin4TupleEquiv] using (congrFun hw ⟨2, mem_s2_2⟩).symm
    · rintro ⟨h0, h1, h2⟩
      refine Prod.ext (funext fun ⟨i, hi⟩ ↦ ?_) (funext fun ⟨i, hi⟩ ↦ ?_)
      · have hi0 := mem_ns2_eq hi
        subst hi0
        simpa [Finset.restrict_def, fin4TupleEquiv] using h0.symm
      · rcases mem_s2_cases hi with rfl | rfl
        · simpa [Finset.restrict_def, fin4TupleEquiv] using h1.symm
        · simpa [Finset.restrict_def, fin4TupleEquiv] using h2.symm
  rw [sum_fin4_markov4_if p₀ φ hφ0 hφ1 hiff, Finset.sum_eq_single (u ⟨0, mem_ns2_0⟩)]
  · rw [Finset.sum_eq_single (w ⟨1, mem_s2_1⟩)]
    · rw [Finset.sum_eq_single (w ⟨2, mem_s2_2⟩)]
      · simp only [true_and, ↓reduceIte, ← Finset.mul_sum, sum_genomicMarkovTransition, mul_one]
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha; simp [ha]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Case 2 sensitive block marginal probability under `genomicMarkovPrior 3`. -/
lemma blockProb_markov4_case2_S (p₀ : PMF GenomicBase) (φ : ℝ)
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (w : exampleCase2SensitiveLocs → GenomicBase) :
    blockProb (genomicMarkovPrior 3 p₀ φ hφ0 hφ1) exampleCase2SensitiveLocs w =
      (∑ a : GenomicBase, (p₀ a).toReal * genomicMarkovTransition φ a (w ⟨1, mem_s2_1⟩)) *
        genomicMarkovTransition φ (w ⟨1, mem_s2_1⟩) (w ⟨2, mem_s2_2⟩) := by
  let P := genomicMarkovPrior 3 p₀ φ hφ0 hφ1
  rw [← sum_jointMarginal_snd P (nonSensitiveQueryLocs exampleQueryLocs exampleCase2SensitiveLocs)
    exampleCase2SensitiveLocs w]
  rw [Fintype.sum_equiv ns2Equiv
    (fun u ↦ (jointMarginalPMF P _ exampleCase2SensitiveLocs (u, w)).toReal)
    (fun a ↦ (jointMarginalPMF P _ exampleCase2SensitiveLocs (ns2Equiv.symm a, w)).toReal)
    (fun u ↦ by simp)]
  have hterm : ∀ a : GenomicBase,
      (jointMarginalPMF P _ exampleCase2SensitiveLocs (ns2Equiv.symm a, w)).toReal =
        (p₀ a).toReal * genomicMarkovTransition φ a (w ⟨1, mem_s2_1⟩) *
          genomicMarkovTransition φ (w ⟨1, mem_s2_1⟩) (w ⟨2, mem_s2_2⟩) := by
    intro a
    rw [toReal_jointMarginalPMF_markov4_case2, ns2Equiv_symm_apply]
  simp_rw [hterm, ← Finset.sum_mul]

/-- Positive `blockProb P I w` implies nonzero marginal probability `marginalPMF P I w ≠ 0`. -/
lemma marginalPMF_ne_zero_of_blockProb_pos {N : ℕ} (P : PMF (Fin N → GenomicBase))
    {I : Finset (Fin N)} {w : I → GenomicBase} (hw : 0 < blockProb P I w) :
    marginalPMF P I w ≠ 0 := by
  intro h0
  rw [blockProb_def, h0] at hw
  simp at hw

/-! #### General Case 2 Conditional Formula for 4-Position Markov Priors -/

/-- Conditional block probability formula for Case 2 under `genomicMarkovPrior 3` with
$\phi \in (0, 1)$. -/
lemma case2_condBlockProb_eq (p₀ : PMF GenomicBase) {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1)
    (u : nonSensitiveQueryLocs exampleQueryLocs exampleCase2SensitiveLocs → GenomicBase)
    (w : exampleCase2SensitiveLocs → GenomicBase) :
    condBlockProb (genomicMarkovPrior 3 p₀ φ hφ0.le hφ1.le)
        (nonSensitiveQueryLocs exampleQueryLocs exampleCase2SensitiveLocs)
        exampleCase2SensitiveLocs u w =
      ((p₀ (u ⟨0, mem_ns2_0⟩)).toReal *
          genomicMarkovTransition φ (u ⟨0, mem_ns2_0⟩) (w ⟨1, mem_s2_1⟩)) /
        ∑ a : GenomicBase,
          (p₀ a).toReal * genomicMarkovTransition φ a (w ⟨1, mem_s2_1⟩) := by
  rw [condBlockProb_def, toReal_jointMarginalPMF_markov4_case2, blockProb_markov4_case2_S]
  have hTpos : genomicMarkovTransition φ (w ⟨1, mem_s2_1⟩) (w ⟨2, mem_s2_2⟩) ≠ 0 := by
    rw [genomicMarkovTransition_def]
    split_ifs
    · exact hφ0.ne'
    · exact div_ne_zero (sub_ne_zero.mpr hφ1.ne') (by norm_num)
  exact mul_div_mul_right _ _ hTpos

/-- Strict positivity of the Case 2 conditional denominator when $\phi \in (0, 1)$. -/
lemma case2_denom_pos (p₀ : PMF GenomicBase) {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1)
    (b : GenomicBase) :
    0 < ∑ a : GenomicBase, (p₀ a).toReal * genomicMarkovTransition φ a b := by
  have hmin : ∃ c : ℝ, 0 < c ∧ ∀ a : GenomicBase, c ≤ genomicMarkovTransition φ a b := by
    refine ⟨min φ ((1 - φ) / 3), lt_min hφ0 (div_pos (sub_pos.mpr hφ1) (by norm_num)),
      fun a ↦ ?_⟩
    rw [genomicMarkovTransition_def]
    split_ifs
    · exact min_le_left _ _
    · exact min_le_right _ _
  obtain ⟨c, hc0, hc⟩ := hmin
  calc 0 < c := hc0
    _ = c * ∑ a : GenomicBase, (p₀ a).toReal := by rw [PMF.sum_toReal_eq_one, mul_one]
    _ = ∑ a : GenomicBase, (p₀ a).toReal * c := by rw [Finset.mul_sum]; simp [mul_comm]
    _ ≤ ∑ a : GenomicBase, (p₀ a).toReal * genomicMarkovTransition φ a b :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hc a) ENNReal.toReal_nonneg

/-- Full support of the Case 2 sensitive marginal under `genomicMarkovPrior 3` when
$\phi \in (0, 1)$. -/
lemma case2_all_supported (p₀ : PMF GenomicBase) {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < 1)
    (w : exampleCase2SensitiveLocs → GenomicBase) :
    marginalPMF (genomicMarkovPrior 3 p₀ φ hφ0.le hφ1.le) exampleCase2SensitiveLocs w ≠ 0 := by
  refine marginalPMF_ne_zero_of_blockProb_pos _ ?_
  rw [blockProb_markov4_case2_S]
  have hTpos : 0 < genomicMarkovTransition φ (w ⟨1, mem_s2_1⟩) (w ⟨2, mem_s2_2⟩) := by
    rw [genomicMarkovTransition_def]
    split_ifs
    · exact hφ0
    · exact div_pos (sub_pos.mpr hφ1) (by norm_num)
  exact mul_pos (case2_denom_pos p₀ hφ0 hφ1 _) hTpos

end MarkovExampleMarginals

end Papers.arxiv_2202_01806
end
end
