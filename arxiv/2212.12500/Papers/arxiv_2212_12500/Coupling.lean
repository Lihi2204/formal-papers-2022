module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Better bounds for the
   union-closed sets conjecture using the entropy approach", arXiv:2212.12500v1,
   https://arxiv.org/abs/2212.12500. Copyright © 2022 Stijn Cambie, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.UnionClosed
public import Papers.arxiv_2212_12500.Defs

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon
import Mathlib.Data.Fintype.Pi
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Element-Wise Dependent Coupling for Union-Closed Families (`arxiv-2212.12500`)

Constructs the dependent element-wise coupling `(A, C)` paired with an independent copy `B` on
`((Fin n → Bool) × (Fin n → Bool)) × (Fin n → Bool)` (`sec:proof` of Cambie 2022,
`arXiv:2212.12500v1`), and proves all marginal, chain-rule, data-processing, and step-entropy
identities needed for the improved bound on Frankl's conjecture, under standard Lean axioms.

## Main declarations

* `couplingSpace`, `couplingMeasure`, `couplingA`, `couplingB`, `couplingC`, `couplingUnionAB`,
  `couplingUnionAC`: explicit sample space and random variables `(A, B, C, A ∪ B, A ∪ C)`.
* `shannonEntropyRVReal_couplingA`, `shannonEntropyRVReal_couplingUnionAB_le`,
  `shannonEntropyRVReal_couplingUnionAC_le`: uniform marginal entropy `log |ℱ|` and union-closed
  entropy upper bounds.
* `couplingWeight`, `couplingProb`, `couplingProbR`, `coupling_step_feasible`,
  `coupling_step_gap_le`, `coupling_zero_step_eq`: step-wise discrete Sawin weights, conditional
  probabilities, marginal equality, expectation identity, data-processing lower bound, and `k = 0`
  constant-probability reduction.

## Source correspondence

* `UCconj.tex:427-456`: `couplingMeasure`, `shannonEntropyRVReal_couplingA`,
  `shannonEntropyRVReal_couplingUnionAB_le`, `shannonEntropyRVReal_couplingUnionAC_le`,
  `coupling_step_feasible`, `coupling_step_gap_le`, `coupling_zero_step_eq`.
-/

public section

namespace Papers.arxiv_2212_12500

open MeasureTheory ProbabilityTheory InformationTheory PaperLib.Finset

section BitVectorHelpers

private def snocBool {k : ℕ} (u : Fin k → Bool) (b : Bool) : Fin (k + 1) → Bool :=
  @Fin.snoc _ (fun _ ↦ Bool) u b

private lemma snocBool_castSucc {k : ℕ} (u : Fin k → Bool) (b : Bool) (i : Fin k) :
    snocBool u b i.castSucc = u i := by
  dsimp only [snocBool]
  exact @Fin.snoc_castSucc _ (fun _ ↦ Bool) b u i

private lemma snocBool_last {k : ℕ} (u : Fin k → Bool) (b : Bool) :
    snocBool u b (Fin.last k) = b := by
  dsimp only [snocBool]
  exact @Fin.snoc_last _ (fun _ ↦ Bool) b u

private lemma init_snocBool {k : ℕ} (u : Fin k → Bool) (b : Bool) :
    Fin.init (snocBool u b) = u := by
  dsimp only [snocBool]
  exact @Fin.init_snoc _ (fun _ ↦ Bool) b u

private lemma snocBool_init_self {k : ℕ} (w : Fin (k + 1) → Bool) :
    snocBool (Fin.init w) (w (Fin.last k)) = w := by
  dsimp only [snocBool]
  exact Fin.snoc_init_self w

private lemma snocBool_inj {k : ℕ} {u₁ u₂ : Fin k → Bool} {a₁ a₂ : Bool} :
    snocBool u₁ a₁ = snocBool u₂ a₂ ↔ u₁ = u₂ ∧ a₁ = a₂ := by
  constructor
  · intro h
    refine ⟨by ext i; simpa [snocBool_castSucc] using congrFun h i.castSucc, ?_⟩
    simpa [snocBool_last] using congrFun h (Fin.last k)
  · rintro ⟨rfl, rfl⟩; rfl

private def snocBoolEquiv (k : ℕ) : (Fin k → Bool) × Bool ≃ (Fin (k + 1) → Bool) where
  toFun ub := snocBool ub.1 ub.2
  invFun w := (Fin.init w, w (Fin.last k))
  left_inv ub := Prod.ext (init_snocBool ub.1 ub.2) (snocBool_last ub.1 ub.2)
  right_inv w := snocBool_init_self w

private lemma pmf_map_eq_sum {α β : Type*} [Fintype α] [DecidableEq β]
    (p : PMF α) (f : α → β) (b : β) :
    (p.map f) b = ∑ a : α, if b = f a then p a else 0 := by
  rw [PMF.map_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : b = f a <;> simp [h]

private lemma pmf_map_fst_fintype {α β : Type*} [Finite α] [Fintype β]
    (p : PMF (α × β)) (a : α) :
    (p.map Prod.fst) a = ∑ b : β, p (a, b) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [pmf_map_eq_sum, Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ ha'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm ha']
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma pmf_map_snd_fintype {α β : Type*} [Fintype α] [Finite β]
    (p : PMF (α × β)) (b : β) :
    (p.map Prod.snd) b = ∑ a : α, p (a, b) := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  rw [pmf_map_eq_sum, Fintype.sum_prod_type, Finset.sum_comm]
  dsimp only
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hb']
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private noncomputable def stepWeight (p r : ℝ) : Bool × Bool → ℝ
  | (true, true) => p + r - sawinDepArg p r
  | (true, false) => sawinDepArg p r - r
  | (false, true) => sawinDepArg p r - p
  | (false, false) => 1 - sawinDepArg p r

private lemma sawinDepArg_le_add {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) :
    sawinDepArg p r ≤ p + r := by
  rw [sawinDepArg_def]
  exact max_le (le_add_of_nonneg_right hr) (max_le (le_add_of_nonneg_left hp) (min_le_left _ _))

private lemma stepWeight_nonneg {p r : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (x : Bool × Bool) : 0 ≤ stepWeight p r x := by
  rcases x with ⟨a, b⟩
  cases a <;> cases b <;> simp only [stepWeight]
  · linarith [(sawinDepArg_mem_Icc hp hr).2]
  · rw [sawinDepArg_def]; exact sub_nonneg.2 (le_max_left _ _)
  · rw [sawinDepArg_def]; exact sub_nonneg.2 (le_max_of_le_right (le_max_left _ _))
  · exact sub_nonneg.2 (sawinDepArg_le_add hp.1 hr.1)

private lemma sum_stepWeight (p r : ℝ) : ∑ x : Bool × Bool, stepWeight p r x = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, stepWeight]
  ring

private noncomputable def stepCouplePMF {p r : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) : PMF (Bool × Bool) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (stepWeight p r x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ stepWeight_nonneg hp hr x),
      sum_stepWeight, ENNReal.ofReal_one])

private lemma stepCouplePMF_apply {p r : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (x : Bool × Bool) :
    stepCouplePMF hp hr x = ENNReal.ofReal (stepWeight p r x) := by
  dsimp only [stepCouplePMF]
  rw [PMF.ofFintype_apply]

private lemma stepCouplePMF_fst {p r : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    (stepCouplePMF hp hr).map Prod.fst b = ENNReal.ofReal (if b then p else 1 - p) := by
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  cases b <;> simp only [Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
    zero_add, add_zero, stepCouplePMF_apply]
  · rw [← ENNReal.ofReal_add (stepWeight_nonneg hp hr (false, true))
      (stepWeight_nonneg hp hr (false, false))]
    simp [stepWeight]
  · rw [← ENNReal.ofReal_add (stepWeight_nonneg hp hr (true, true))
      (stepWeight_nonneg hp hr (true, false))]
    simp [stepWeight]

private lemma stepCouplePMF_snd {p r : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    (stepCouplePMF hp hr).map Prod.snd b = ENNReal.ofReal (if b then r else 1 - r) := by
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  cases b <;> simp only [Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
    zero_add, add_zero, stepCouplePMF_apply]
  · rw [← ENNReal.ofReal_add (stepWeight_nonneg hp hr (true, false))
      (stepWeight_nonneg hp hr (false, false))]
    simp [stepWeight]
  · rw [← ENNReal.ofReal_add (stepWeight_nonneg hp hr (true, true))
      (stepWeight_nonneg hp hr (false, true))]
    simp [stepWeight]

private def setOfVec {n : ℕ} (v : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ v i = true

private def prefVec {n k : ℕ} (hk : k ≤ n) (S : Finset (Fin n)) : Fin k → Bool :=
  fun i ↦ decide (Fin.castLE hk i ∈ S)

private def prefFam {n : ℕ} (ℱ : Finset (Finset (Fin n))) (k : ℕ) (hk : k ≤ n)
    (u : Fin k → Bool) : Finset (Finset (Fin n)) :=
  ℱ.filter fun S ↦ prefVec hk S = u

private def prefCount {n : ℕ} (ℱ : Finset (Finset (Fin n))) (k : ℕ) (hk : k ≤ n)
    (u : Fin k → Bool) : ℕ :=
  (prefFam ℱ k hk u).card

private lemma prefVec_setOfVec {n : ℕ} (v : Fin n → Bool) :
    prefVec le_rfl (setOfVec v) = v := by
  ext i
  simp [prefVec, setOfVec]

private lemma setOfVec_prefVec {n : ℕ} (S : Finset (Fin n)) :
    setOfVec (prefVec le_rfl S) = S := by
  ext i
  simp [prefVec, setOfVec]

private lemma setOfVec_or {n : ℕ} (u v : Fin n → Bool) :
    setOfVec (fun i ↦ u i || v i) = setOfVec u ∪ setOfVec v := by
  ext i
  simp [setOfVec, Bool.or_eq_true]

private lemma prefVec_snoc_iff {n k : ℕ} (hk1 : k + 1 ≤ n) (S : Finset (Fin n))
    (u : Fin k → Bool) (b : Bool) :
    prefVec hk1 S = snocBool u b ↔
      prefVec (Nat.le_of_succ_le hk1) S = u ∧ decide ((⟨k, hk1⟩ : Fin n) ∈ S) = b := by
  have hcast : Fin.castLE hk1 (Fin.last k) = ⟨k, hk1⟩ := rfl
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext j
      have hj := congrFun h j.castSucc
      simpa [prefVec, snocBool_castSucc] using hj
    · have hl := congrFun h (Fin.last k)
      rw [snocBool_last, prefVec, hcast] at hl
      exact hl
  · rintro ⟨hu, hb⟩
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [snocBool_last, prefVec, hcast]
      exact hb
    · rw [snocBool_castSucc]
      simpa [prefVec] using congrFun hu i

private lemma prefFam_snoc_disj {n k : ℕ} (ℱ : Finset (Finset (Fin n))) (hk1 : k + 1 ≤ n)
    (u : Fin k → Bool) :
    Disjoint (prefFam ℱ (k + 1) hk1 (snocBool u true))
      (prefFam ℱ (k + 1) hk1 (snocBool u false)) := by
  rw [Finset.disjoint_left]
  intro S h1 h2
  rw [prefFam, Finset.mem_filter] at h1 h2
  have h1s := (prefVec_snoc_iff hk1 S u true).1 h1.2
  have h2s := (prefVec_snoc_iff hk1 S u false).1 h2.2
  exact absurd (h1s.2.symm.trans h2s.2) (by decide)

private lemma prefFam_snoc_union {n k : ℕ} (ℱ : Finset (Finset (Fin n))) (hk1 : k + 1 ≤ n)
    (u : Fin k → Bool) :
    prefFam ℱ (k + 1) hk1 (snocBool u true) ∪ prefFam ℱ (k + 1) hk1 (snocBool u false) =
      prefFam ℱ k (Nat.le_of_succ_le hk1) u := by
  ext S
  simp only [prefFam, Finset.mem_union, Finset.mem_filter, prefVec_snoc_iff]
  constructor
  · rintro (⟨hS, h, _⟩ | ⟨hS, h, _⟩) <;> exact ⟨hS, h⟩
  · rintro ⟨hS, h⟩
    by_cases hkS : (⟨k, hk1⟩ : Fin n) ∈ S
    · exact Or.inl ⟨hS, h, decide_eq_true hkS⟩
    · exact Or.inr ⟨hS, h, decide_eq_false hkS⟩

private lemma prefCount_snoc_add {n k : ℕ} (ℱ : Finset (Finset (Fin n))) (hk1 : k + 1 ≤ n)
    (u : Fin k → Bool) :
    prefCount ℱ (k + 1) hk1 (snocBool u true) +
      prefCount ℱ (k + 1) hk1 (snocBool u false) =
      prefCount ℱ k (Nat.le_of_succ_le hk1) u := by
  dsimp only [prefCount]
  rw [← Finset.card_union_of_disjoint (prefFam_snoc_disj ℱ hk1 u), prefFam_snoc_union]

private lemma prefCount_n_eq {n : ℕ} (ℱ : Finset (Finset (Fin n))) (v : Fin n → Bool) :
    prefCount ℱ n le_rfl v = if setOfVec v ∈ ℱ then 1 else 0 := by
  dsimp only [prefCount, prefFam]
  by_cases hv : setOfVec v ∈ ℱ
  · have hfilt : (ℱ.filter fun S ↦ prefVec le_rfl S = v) = {setOfVec v} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨_, hS⟩ ↦ by rw [← hS, setOfVec_prefVec],
        fun hS ↦ ⟨hS ▸ hv, hS ▸ prefVec_setOfVec v⟩⟩
    simp [hfilt, hv]
  · have hfilt : (ℱ.filter fun S ↦ prefVec le_rfl S = v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro S hS hEq
      have hS' : setOfVec v = S := by rw [← hEq, setOfVec_prefVec]
      exact hv (hS' ▸ hS)
    simp [hfilt, hv]

private lemma prefCount_zero {n : ℕ} (ℱ : Finset (Finset (Fin n))) (u : Fin 0 → Bool) :
    prefCount ℱ 0 (Nat.zero_le n) u = ℱ.card := by
  have hfilt : prefFam ℱ 0 (Nat.zero_le n) u = ℱ := by
    ext S
    simp [prefFam, Subsingleton.elim (prefVec (Nat.zero_le n) S) u]
  rw [prefCount, hfilt]

private lemma sum_prefCount_snoc_true {n k : ℕ} (ℱ : Finset (Finset (Fin n))) (hk1 : k + 1 ≤ n) :
    ∑ u : Fin k → Bool, prefCount ℱ (k + 1) hk1 (snocBool u true) =
      memberFreq ℱ ⟨k, hk1⟩ := by
  rw [memberFreq_def]
  have heq : ℱ.filter (fun S ↦ (⟨k, hk1⟩ : Fin n) ∈ S) =
      Finset.univ.biUnion fun u : Fin k → Bool ↦ prefFam ℱ (k + 1) hk1 (snocBool u true) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, prefFam,
      prefVec_snoc_iff, decide_eq_true_eq]
    exact ⟨fun ⟨hS, hkS⟩ ↦ ⟨_, hS, rfl, hkS⟩, fun ⟨_, hS, _, hkS⟩ ↦ ⟨hS, hkS⟩⟩
  rw [heq, Finset.card_biUnion]
  · simp_rw [prefCount]
  · intro u₁ _ u₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S h1 h2
    rw [prefFam, Finset.mem_filter, prefVec_snoc_iff] at h1 h2
    exact hne (h1.2.1.symm.trans h2.2.1)

private noncomputable def stepProb {n : ℕ} (ℱ : Finset (Finset (Fin n))) (k : ℕ)
    (hk1 : k + 1 ≤ n) (u : Fin k → Bool) : ℝ :=
  if prefCount ℱ k (Nat.le_of_succ_le hk1) u = 0 then 0
  else (prefCount ℱ (k + 1) hk1 (snocBool u true) : ℝ) /
    (prefCount ℱ k (Nat.le_of_succ_le hk1) u : ℝ)

private lemma stepProb_mem_Icc {n : ℕ} (ℱ : Finset (Finset (Fin n))) (k : ℕ)
    (hk1 : k + 1 ≤ n) (u : Fin k → Bool) :
    stepProb ℱ k hk1 u ∈ Set.Icc (0 : ℝ) 1 := by
  rw [stepProb]
  split_ifs with h0
  · exact ⟨le_rfl, zero_le_one⟩
  · have hpos : (0 : ℝ) < (prefCount ℱ k (Nat.le_of_succ_le hk1) u : ℝ) :=
      Nat.cast_pos.2 (Nat.pos_of_ne_zero h0)
    refine ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, ?_⟩
    rw [div_le_one hpos]
    have hadd := prefCount_snoc_add ℱ hk1 u
    exact_mod_cast (by omega : prefCount ℱ (k + 1) hk1 (snocBool u true) ≤
      prefCount ℱ k (Nat.le_of_succ_le hk1) u)

private lemma stepProb_mul_count {n : ℕ} (ℱ : Finset (Finset (Fin n))) (k : ℕ)
    (hk1 : k + 1 ≤ n) (u : Fin k → Bool) (b : Bool) :
    (prefCount ℱ k (Nat.le_of_succ_le hk1) u : ℝ) *
        (if b then stepProb ℱ k hk1 u else 1 - stepProb ℱ k hk1 u) =
      (prefCount ℱ (k + 1) hk1 (snocBool u b) : ℝ) := by
  have hsum : (prefCount ℱ (k + 1) hk1 (snocBool u true) : ℝ) +
      (prefCount ℱ (k + 1) hk1 (snocBool u false) : ℝ) =
      (prefCount ℱ k (Nat.le_of_succ_le hk1) u : ℝ) := by
    exact_mod_cast prefCount_snoc_add ℱ hk1 u
  rw [stepProb]
  by_cases h0 : prefCount ℱ k (Nat.le_of_succ_le hk1) u = 0
  · have ht0 : prefCount ℱ (k + 1) hk1 (snocBool u true) = 0 := by
      have := prefCount_snoc_add ℱ hk1 u; omega
    have hf0 : prefCount ℱ (k + 1) hk1 (snocBool u false) = 0 := by
      have := prefCount_snoc_add ℱ hk1 u; omega
    cases b <;> simp [h0, ht0, hf0]
  · have hpos : (prefCount ℱ k (Nat.le_of_succ_le hk1) u : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 h0
    simp only [h0, ↓reduceIte]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      field_simp [hpos]
      linarith
    · simp only [↓reduceIte]
      field_simp [hpos]

private noncomputable def jointACPMF {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    ∀ k : ℕ, k ≤ n → PMF ((Fin k → Bool) × (Fin k → Bool))
  | 0, _ => PMF.pure (Fin.elim0, Fin.elim0)
  | k + 1, hk1 =>
    (jointACPMF ℱ k (Nat.le_of_succ_le hk1)).bind fun uv ↦
      (stepCouplePMF (stepProb_mem_Icc ℱ k hk1 uv.1)
        (stepProb_mem_Icc ℱ k hk1 uv.2)).map fun ac ↦
          (snocBool uv.1 ac.1, snocBool uv.2 ac.2)

private lemma jointACPMF_apply_snoc {n k : ℕ} (ℱ : Finset (Finset (Fin n))) (hk1 : k + 1 ≤ n)
    (u v : Fin k → Bool) (a c : Bool) :
    jointACPMF ℱ (k + 1) hk1 (snocBool u a, snocBool v c) =
      jointACPMF ℱ k (Nat.le_of_succ_le hk1) (u, v) *
        stepCouplePMF (stepProb_mem_Icc ℱ k hk1 u) (stepProb_mem_Icc ℱ k hk1 v) (a, c) := by
  rw [jointACPMF, PMF.bind_apply, tsum_fintype, Fintype.sum_prod_type]
  have hterm : ∀ u' v' : Fin k → Bool,
      jointACPMF ℱ k (Nat.le_of_succ_le hk1) (u', v') *
        ((stepCouplePMF (stepProb_mem_Icc ℱ k hk1 u') (stepProb_mem_Icc ℱ k hk1 v')).map
          (fun ac ↦ (snocBool u' ac.1, snocBool v' ac.2)) (snocBool u a, snocBool v c)) =
      if (u', v') = (u, v) then
        jointACPMF ℱ k (Nat.le_of_succ_le hk1) (u, v) *
          stepCouplePMF (stepProb_mem_Icc ℱ k hk1 u) (stepProb_mem_Icc ℱ k hk1 v) (a, c)
      else 0 := fun u' v' ↦ by
    by_cases huv : (u', v') = (u, v)
    · obtain ⟨hu, hv⟩ := Prod.mk.inj huv
      rw [hu, hv]
      simp only [↓reduceIte, pmf_map_eq_sum]
      congr 1
      rw [Finset.sum_eq_single (a, c)]
      · simp
      · rintro ⟨a', c'⟩ _ hne
        have hneq : ¬ (snocBool u a, snocBool v c) = (snocBool u a', snocBool v c') := by
          intro hEq
          have h1 := snocBool_inj.1 (Prod.mk.inj hEq).1
          have h2 := snocBool_inj.1 (Prod.mk.inj hEq).2
          exact hne (Prod.ext h1.2.symm h2.2.symm)
        simp [hneq]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · simp only [huv, ↓reduceIte, pmf_map_eq_sum]
      have h0 : (∑ ac : Bool × Bool,
          if (snocBool u a, snocBool v c) = (snocBool u' ac.1, snocBool v' ac.2) then
            stepCouplePMF (stepProb_mem_Icc ℱ k hk1 u') (stepProb_mem_Icc ℱ k hk1 v') ac
          else 0) = 0 := Finset.sum_eq_zero fun ⟨a', c'⟩ _ ↦ by
        have hneq : ¬ (snocBool u a, snocBool v c) = (snocBool u' a', snocBool v' c') := by
          intro hEq
          have h1 := snocBool_inj.1 (Prod.mk.inj hEq).1
          have h2 := snocBool_inj.1 (Prod.mk.inj hEq).2
          exact huv (Prod.ext h1.1.symm h2.1.symm)
        simp [hneq]
      rw [h0, mul_zero]
  simp_rw [hterm]
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · simp
    · intro v' _ hv'; simp [hv']
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · intro u' _ hu'
    exact Finset.sum_eq_zero fun v' _ ↦ by simp [hu']
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma jointACPMF_map_init {n k : ℕ} (ℱ : Finset (Finset (Fin n))) (hk1 : k + 1 ≤ n) :
    (jointACPMF ℱ (k + 1) hk1).map (Prod.map Fin.init Fin.init) =
      jointACPMF ℱ k (Nat.le_of_succ_le hk1) := by
  rw [jointACPMF, PMF.map_bind]
  have hstep : ∀ uv : (Fin k → Bool) × (Fin k → Bool),
      ((stepCouplePMF (stepProb_mem_Icc ℱ k hk1 uv.1)
        (stepProb_mem_Icc ℱ k hk1 uv.2)).map
          (fun ac ↦ (snocBool uv.1 ac.1, snocBool uv.2 ac.2))).map
            (Prod.map Fin.init Fin.init) =
      PMF.pure uv := fun uv ↦ by
    rw [PMF.map_comp]
    have heq : (Prod.map (Fin.init (α := fun _ ↦ Bool)) Fin.init ∘
        fun ac : Bool × Bool ↦ (snocBool uv.1 ac.1, snocBool uv.2 ac.2)) =
        Function.const _ uv := by
      ext1 ac
      exact Prod.ext (init_snocBool uv.1 ac.1) (init_snocBool uv.2 ac.2)
    rw [heq, PMF.map_const]
  simp_rw [hstep, PMF.bind_pure]

private def restrictPref {n k : ℕ} (hk : k ≤ n) (w : Fin n → Bool) : Fin k → Bool :=
  fun i ↦ w (Fin.castLE hk i)

private lemma restrictPref_le_rfl {n : ℕ} (w : Fin n → Bool) :
    restrictPref le_rfl w = w := rfl

private lemma init_restrictPref {n k : ℕ} (hk1 : k + 1 ≤ n) (w : Fin n → Bool) :
    Fin.init (restrictPref hk1 w) = restrictPref (Nat.le_of_succ_le hk1) w := rfl

private lemma jointACPMF_map_restrict {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    ∀ m : ℕ, ∀ k : ℕ, ∀ hkm : k ≤ m, ∀ hm : m ≤ n,
      (jointACPMF ℱ m hm).map (Prod.map (restrictPref hkm) (restrictPref hkm)) =
        jointACPMF ℱ k (hkm.trans hm) := by
  intro m
  induction m with
  | zero =>
    intro k hkm hm
    obtain rfl : k = 0 := Nat.le_zero.1 hkm
    have heq : Prod.map (restrictPref (le_refl 0)) (restrictPref (le_refl 0)) = id := by
      ext1 ⟨u, v⟩; exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    rw [heq, PMF.map_id]
  | succ m ih =>
    intro k hkm hm
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · have heq : Prod.map (restrictPref (le_refl (m + 1))) (restrictPref (le_refl (m + 1))) =
          id := by
        ext1 ⟨u, v⟩; exact Prod.ext (restrictPref_le_rfl u) (restrictPref_le_rfl v)
      rw [heq, PMF.map_id]
    · have hkm' : k ≤ m := Nat.lt_succ_iff.1 hlt
      have hcomp : Prod.map (restrictPref hkm) (restrictPref hkm) =
          Prod.map (restrictPref hkm') (restrictPref hkm') ∘ Prod.map Fin.init Fin.init := by
        ext1 ⟨u, v⟩; rfl
      rw [hcomp, ← PMF.map_comp, jointACPMF_map_init]
      exact ih k hkm' (Nat.le_of_succ_le hm)

private lemma jointACPMF_map_fst {n : ℕ} (ℱ : Finset (Finset (Fin n))) (hℱ : ℱ.Nonempty) :
    ∀ (k : ℕ) (hk : k ≤ n) (u : Fin k → Bool),
      (jointACPMF ℱ k hk).map Prod.fst u =
        ENNReal.ofReal ((prefCount ℱ k hk u : ℝ) / (ℱ.card : ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro hk u
    have hcard : (ℱ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 hℱ).ne'
    change (PMF.pure (Fin.elim0, Fin.elim0)).map Prod.fst u = _
    rw [PMF.pure_map, PMF.pure_apply, prefCount_zero, div_self hcard, ENNReal.ofReal_one]
    simp [Subsingleton.elim u Fin.elim0]
  | succ k ih =>
    intro hk1 w
    let u := Fin.init w
    let b := w (Fin.last k)
    have hw : snocBool u b = w := snocBool_init_self w
    rw [← hw, pmf_map_fst_fintype]
    have hsum2 : (∑ w₂ : Fin (k + 1) → Bool, jointACPMF ℱ (k + 1) hk1 (snocBool u b, w₂)) =
        ∑ vc : (Fin k → Bool) × Bool,
          jointACPMF ℱ (k + 1) hk1 (snocBool u b, snocBool vc.1 vc.2) := by
      refine (Fintype.sum_equiv (snocBoolEquiv k).symm _ _ fun w₂ ↦ ?_)
      simp [snocBoolEquiv, snocBool_init_self]
    rw [hsum2, Fintype.sum_prod_type]
    simp_rw [jointACPMF_apply_snoc, ← Finset.mul_sum]
    have hstep : ∀ v : Fin k → Bool,
        (∑ c : Bool, stepCouplePMF (stepProb_mem_Icc ℱ k hk1 u)
          (stepProb_mem_Icc ℱ k hk1 v) (b, c)) =
          ENNReal.ofReal (if b then stepProb ℱ k hk1 u else 1 - stepProb ℱ k hk1 u) := fun v ↦ by
      rw [← stepCouplePMF_fst (stepProb_mem_Icc ℱ k hk1 u) (stepProb_mem_Icc ℱ k hk1 v) b,
        pmf_map_fst_fintype]
    simp_rw [hstep, ← Finset.sum_mul, ← pmf_map_fst_fintype]
    rw [ih (Nat.le_of_succ_le hk1) u, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [div_mul_eq_mul_div, stepProb_mul_count]

private lemma jointACPMF_map_snd {n : ℕ} (ℱ : Finset (Finset (Fin n))) (hℱ : ℱ.Nonempty) :
    ∀ (k : ℕ) (hk : k ≤ n) (v : Fin k → Bool),
      (jointACPMF ℱ k hk).map Prod.snd v =
        ENNReal.ofReal ((prefCount ℱ k hk v : ℝ) / (ℱ.card : ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro hk v
    have hcard : (ℱ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 hℱ).ne'
    change (PMF.pure (Fin.elim0, Fin.elim0)).map Prod.snd v = _
    rw [PMF.pure_map, PMF.pure_apply, prefCount_zero, div_self hcard, ENNReal.ofReal_one]
    simp [Subsingleton.elim v Fin.elim0]
  | succ k ih =>
    intro hk1 w
    let v := Fin.init w
    let b := w (Fin.last k)
    have hw : snocBool v b = w := snocBool_init_self w
    rw [← hw, pmf_map_snd_fintype]
    have hsum1 : (∑ w₁ : Fin (k + 1) → Bool, jointACPMF ℱ (k + 1) hk1 (w₁, snocBool v b)) =
        ∑ ua : (Fin k → Bool) × Bool,
          jointACPMF ℱ (k + 1) hk1 (snocBool ua.1 ua.2, snocBool v b) := by
      refine (Fintype.sum_equiv (snocBoolEquiv k).symm _ _ fun w₁ ↦ ?_)
      simp [snocBoolEquiv, snocBool_init_self]
    rw [hsum1, Fintype.sum_prod_type]
    simp_rw [jointACPMF_apply_snoc, ← Finset.mul_sum]
    have hstep : ∀ u : Fin k → Bool,
        (∑ a : Bool, stepCouplePMF (stepProb_mem_Icc ℱ k hk1 u)
          (stepProb_mem_Icc ℱ k hk1 v) (a, b)) =
          ENNReal.ofReal (if b then stepProb ℱ k hk1 v else 1 - stepProb ℱ k hk1 v) := fun u ↦ by
      rw [← stepCouplePMF_snd (stepProb_mem_Icc ℱ k hk1 u) (stepProb_mem_Icc ℱ k hk1 v) b,
        pmf_map_snd_fintype]
    simp_rw [hstep, ← Finset.sum_mul, ← pmf_map_snd_fintype]
    rw [ih (Nat.le_of_succ_le hk1) v, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [div_mul_eq_mul_div, stepProb_mul_count]

private lemma condEntropyRVReal_bool_eq {Ω Y : Type*} [MeasurableSpace Ω]
    [Fintype Y] [MeasurableSpace Y]
    (P : Measure Ω) (U : Ω → Bool) (V : Ω → Y) (w q : Y → ℝ)
    (hw : ∀ y, 0 ≤ w y) (hq : ∀ y, q y ∈ Set.Icc (0 : ℝ) 1)
    (hV : ∀ y, (P.map V).real {y} = w y)
    (hT : ∀ y, (P.map fun ω ↦ (U ω, V ω)).real {(true, y)} = w y * q y)
    (hF : ∀ y, (P.map fun ω ↦ (U ω, V ω)).real {(false, y)} = w y * (1 - q y))
    (hU : AEMeasurable U P) (hVm : AEMeasurable V P) :
    condEntropyRVReal U V P = Real.log 2 * ∑ y : Y, w y * binEntropy₂ (q y) := by
  rw [condEntropyRVReal_def, condEntropyReal_def, Measure.snd_map_prodMk₀ hU hVm,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Fintype.sum_bool, hF y, hT y, hV y]
  by_cases hwy : w y = 0
  · simp [hwy]
  · have hwy_pos : 0 < w y := lt_of_le_of_ne (hw y) (Ne.symm hwy)
    have hq01 := hq y
    rcases eq_or_lt_of_le hq01.1 with hq0 | hq0
    · rw [← hq0]
      simp [div_self hwy_pos.ne']
    · rcases eq_or_lt_of_le hq01.2 with hq1 | hq1
      · rw [hq1]
        simp [div_self hwy_pos.ne']
      · have h1q_pos : 0 < 1 - q y := sub_pos.2 hq1
        have hd1 : w y / (w y * q y) = (q y)⁻¹ := by field_simp [hwy_pos.ne', hq0.ne']
        have hd2 : w y / (w y * (1 - q y)) = (1 - q y)⁻¹ := by
          field_simp [hwy_pos.ne', h1q_pos.ne']
        rw [hd1, hd2, Real.log_inv, Real.log_inv, binEntropy₂_def,
          Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
        have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
        field_simp [hlog2]

end BitVectorHelpers

section CouplingAPI

/-- Sample space `((Fin n → Bool) × (Fin n → Bool)) × (Fin n → Bool)` carrying dependent
element-wise samples `(A, C)` and an independent identically distributed copy `B`. -/
abbrev couplingSpace (n : ℕ) : Type :=
  ((Fin n → Bool) × (Fin n → Bool)) × (Fin n → Bool)

/-- Probability measure `(jointACPMF ℱ n le_rfl).toMeasure.prod pB.toMeasure` on
`couplingSpace n`, where `(A, C)` is sampled element-wise via `stepCouplePMF` and `B` is an
independent uniform copy of `A`. -/
noncomputable def couplingMeasure {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    Measure (couplingSpace n) :=
  let pAC := jointACPMF ℱ n le_rfl
  let pB := pAC.map Prod.fst
  pAC.toMeasure.prod pB.toMeasure

instance instIsProbabilityMeasure_couplingMeasure {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    IsProbabilityMeasure (couplingMeasure ℱ) := by
  dsimp only [couplingMeasure]
  infer_instance

/-- First uniform sample `A : couplingSpace n → Fin n → Bool`. -/
def couplingA (n : ℕ) : couplingSpace n → Fin n → Bool := fun ω ↦ ω.1.1

/-- Second independent uniform sample `B : couplingSpace n → Fin n → Bool`. -/
def couplingB (n : ℕ) : couplingSpace n → Fin n → Bool := fun ω ↦ ω.2

/-- Dependent sample `C : couplingSpace n → Fin n → Bool`. -/
def couplingC (n : ℕ) : couplingSpace n → Fin n → Bool := fun ω ↦ ω.1.2

/-- Coordinate-wise union `A ∪ B` on `couplingSpace n`. -/
def couplingUnionAB (n : ℕ) : couplingSpace n → Fin n → Bool :=
  fun ω i ↦ couplingA n ω i || couplingB n ω i

/-- Coordinate-wise union `A ∪ C` on `couplingSpace n`. -/
def couplingUnionAC (n : ℕ) : couplingSpace n → Fin n → Bool :=
  fun ω i ↦ couplingA n ω i || couplingC n ω i

/-- Shannon entropy of `A` equals `Real.log ℱ.card`. -/
theorem shannonEntropyRVReal_couplingA {n : ℕ} {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ.Nonempty) :
    shannonEntropyRVReal (couplingA n) (couplingMeasure ℱ) = Real.log ℱ.card := by
  rw [shannonEntropyRVReal_def]
  dsimp only [couplingMeasure, couplingA]
  set pAC := jointACPMF ℱ n le_rfl
  set pB := pAC.map Prod.fst
  have hcard_pos : (0 : ℝ) < (ℱ.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hℱ)
  have hmapA : (pAC.toMeasure.prod pB.toMeasure).map (couplingA n) = pB.toMeasure := by
    have hcomp : couplingA n = Prod.fst ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul, PMF.toMeasure_map _ _ measurable_fst]
  rw [hmapA, shannonEntropyReal_toMeasure, pmfShannonEntropyReal_def]
  have hterm : ∀ v : Fin n → Bool,
      Real.negMulLog (pB v).toReal =
        if setOfVec v ∈ ℱ then Real.negMulLog ((ℱ.card : ℝ)⁻¹) else 0 := fun v ↦ by
    dsimp only [pB]
    rw [jointACPMF_map_fst ℱ hℱ n le_rfl v, prefCount_n_eq]
    by_cases hv : setOfVec v ∈ ℱ
    · simp [hv, ENNReal.toReal_ofReal (inv_nonneg.2 hcard_pos.le)]
    · simp [hv]
  simp_rw [hterm, ← Finset.sum_filter]
  have hcard_filt : (Finset.univ.filter fun v : Fin n → Bool ↦ setOfVec v ∈ ℱ).card =
      ℱ.card := by
    refine Finset.card_bij (fun v _ ↦ setOfVec v) (fun _ hv ↦ (Finset.mem_filter.1 hv).2)
      (fun v₁ _ v₂ _ hEq ↦ by rw [← prefVec_setOfVec v₁, hEq, prefVec_setOfVec v₂])
      (fun S hS ↦ ⟨prefVec le_rfl S, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        by rw [setOfVec_prefVec]; exact hS⟩, setOfVec_prefVec S⟩)
  rw [Finset.sum_const, hcard_filt, nsmul_eq_mul, Real.negMulLog, Real.log_inv]
  field_simp [hcard_pos.ne']

private lemma couplingMeasure_support {n : ℕ} {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ.Nonempty) :
    ∀ ω : couplingSpace n, couplingMeasure ℱ {ω} ≠ 0 →
      setOfVec (couplingA n ω) ∈ ℱ ∧
      setOfVec (couplingC n ω) ∈ ℱ ∧
      setOfVec (couplingB n ω) ∈ ℱ := fun ω hω ↦ by
  dsimp only [couplingMeasure, couplingA, couplingB, couplingC] at hω ⊢
  set pAC := jointACPMF ℱ n le_rfl
  set pB := pAC.map Prod.fst
  have hprod : (pAC.toMeasure.prod pB.toMeasure) {ω} = pAC ω.1 * pB ω.2 := by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod,
      pAC.toMeasure_apply_singleton _ (measurableSet_singleton _),
      pB.toMeasure_apply_singleton _ (measurableSet_singleton _)]
  rw [hprod, mul_ne_zero_iff] at hω
  have hfst : pAC.map Prod.fst ω.1.1 ≠ 0 := fun h0 ↦ hω.1 <| by
    rw [pmf_map_fst_fintype, Finset.sum_eq_zero_iff] at h0
    exact h0 ω.1.2 (Finset.mem_univ _)
  have hsnd : pAC.map Prod.snd ω.1.2 ≠ 0 := fun h0 ↦ hω.1 <| by
    rw [pmf_map_snd_fintype, Finset.sum_eq_zero_iff] at h0
    exact h0 ω.1.1 (Finset.mem_univ _)
  have hm1 := hfst
  have hm2 := hsnd
  have hm3 := hω.2
  rw [jointACPMF_map_fst ℱ hℱ n le_rfl] at hm1 hm3
  rw [jointACPMF_map_snd ℱ hℱ n le_rfl] at hm2
  refine ⟨?_, ?_, ?_⟩ <;>
    · by_contra hnot
      simp_all [prefCount_n_eq]

private lemma union_entropy_le_log_card {n : ℕ} (ℱ : Finset (Finset (Fin n)))
    (hne : ℱ.Nonempty) (P : Measure (couplingSpace n)) [IsProbabilityMeasure P]
    (U : couplingSpace n → Fin n → Bool) (hsupp : ∀ ω, P {ω} ≠ 0 → setOfVec (U ω) ∈ ℱ) :
    shannonEntropyRVReal U P ≤ Real.log ℱ.card := by
  let S₀ : {S : Finset (Fin n) // S ∈ ℱ} := ⟨hne.choose, hne.choose_spec⟩
  let enc : (Fin n → Bool) → {S : Finset (Fin n) // S ∈ ℱ} :=
    fun v ↦ if hv : setOfVec v ∈ ℱ then ⟨setOfVec v, hv⟩ else S₀
  let dec : {S : Finset (Fin n) // S ∈ ℱ} → (Fin n → Bool) := fun S ↦ prefVec le_rfl S.1
  have hae : U =ᵐ[P] (dec ∘ enc ∘ U) := by
    rw [Filter.EventuallyEq, ae_iff]
    have hset : {ω : couplingSpace n | U ω ≠ (dec ∘ enc ∘ U) ω} ⊆
        {ω : couplingSpace n | P {ω} = 0} := fun ω hω ↦ by
      by_contra hnz
      have hin := hsupp ω hnz
      apply hω
      dsimp only [Function.comp_apply, enc, dec]
      simp only [hin, ↓reduceDIte]
      exact (prefVec_setOfVec (U ω)).symm
    have hnull : P {ω : couplingSpace n | P {ω} = 0} = 0 := by
      rw [← (Set.toFinite ({ω : couplingSpace n | P {ω} = 0} : Set (couplingSpace n))).coe_toFinset,
        ← MeasureTheory.sum_measure_singleton]
      exact Finset.sum_eq_zero fun ω hω ↦ by
        simpa using (Set.toFinite
          ({ω : couplingSpace n | P {ω} = 0} : Set (couplingSpace n))).mem_toFinset.1 hω
    exact le_antisymm ((measure_mono hset).trans hnull.le) bot_le
  have hmap_eq : P.map U = P.map (dec ∘ enc ∘ U) := Measure.map_congr hae
  rw [shannonEntropyRVReal_def, hmap_eq, ← shannonEntropyRVReal_def]
  have hle1 : shannonEntropyRVReal (dec ∘ (enc ∘ U)) P ≤ shannonEntropyRVReal (enc ∘ U) P :=
    shannonEntropyRVReal_comp_le (Measurable.of_discrete.aemeasurable) Measurable.of_discrete
  have hle2 : shannonEntropyRVReal (enc ∘ U) P ≤
      Real.log (Fintype.card {S : Finset (Fin n) // S ∈ ℱ}) :=
    shannonEntropyReal_le_log_card (P.map (enc ∘ U))
  rw [Fintype.card_coe] at hle2
  exact hle1.trans hle2

/-- For a union-closed family `ℱ`, `shannonEntropyRVReal (couplingUnionAB n) (couplingMeasure ℱ)`
is at most `Real.log ℱ.card`. -/
theorem shannonEntropyRVReal_couplingUnionAB_le {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (huc : IsUnionClosed ℱ) (hℱ : ℱ.Nonempty) :
    shannonEntropyRVReal (couplingUnionAB n) (couplingMeasure ℱ) ≤ Real.log ℱ.card :=
  union_entropy_le_log_card ℱ hℱ (couplingMeasure ℱ) (couplingUnionAB n) fun ω hω ↦ by
    have ⟨hA, _, hB⟩ := couplingMeasure_support hℱ ω hω
    rw [show setOfVec (couplingUnionAB n ω) =
      setOfVec (couplingA n ω) ∪ setOfVec (couplingB n ω) from setOfVec_or _ _]
    exact huc.union_mem hA hB

/-- For a union-closed family `ℱ`, `shannonEntropyRVReal (couplingUnionAC n) (couplingMeasure ℱ)`
is at most `Real.log ℱ.card`. -/
theorem shannonEntropyRVReal_couplingUnionAC_le {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (huc : IsUnionClosed ℱ) (hℱ : ℱ.Nonempty) :
    shannonEntropyRVReal (couplingUnionAC n) (couplingMeasure ℱ) ≤ Real.log ℱ.card :=
  union_entropy_le_log_card ℱ hℱ (couplingMeasure ℱ) (couplingUnionAC n) fun ω hω ↦ by
    have ⟨hA, hC, _⟩ := couplingMeasure_support hℱ ω hω
    rw [show setOfVec (couplingUnionAC n ω) =
      setOfVec (couplingA n ω) ∪ setOfVec (couplingC n ω) from setOfVec_or _ _]
    exact huc.union_mem hA hC

/-- Stepwise coupling weights `(jointACPMF ℱ k.val _ uv).toReal` at coordinate `k : Fin n`. -/
noncomputable def couplingWeight {n : ℕ} (ℱ : Finset (Finset (Fin n))) (k : Fin n)
    (uv : (Fin k.val → Bool) × (Fin k.val → Bool)) : ℝ :=
  (jointACPMF ℱ k.val k.isLt.le uv).toReal

/-- Conditional first-coordinate probability `p_k(u)` at coordinate `k : Fin n`. -/
noncomputable def couplingProb {n : ℕ} (ℱ : Finset (Finset (Fin n))) (k : Fin n)
    (uv : (Fin k.val → Bool) × (Fin k.val → Bool)) : ℝ :=
  stepProb ℱ k.val k.isLt uv.1

/-- Conditional second-coordinate probability `r_k(v)` at coordinate `k : Fin n`. -/
noncomputable def couplingProbR {n : ℕ} (ℱ : Finset (Finset (Fin n))) (k : Fin n)
    (uv : (Fin k.val → Bool) × (Fin k.val → Bool)) : ℝ :=
  stepProb ℱ k.val k.isLt uv.2

private lemma couplingWeight_sum_v {n : ℕ} {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ.Nonempty)
    (k : Fin n) (u : Fin k.val → Bool) :
    (∑ v, couplingWeight ℱ k (u, v)) = (prefCount ℱ k.val k.isLt.le u : ℝ) / (ℱ.card : ℝ) := by
  have hk : k.val ≤ n := k.isLt.le
  have hnn : 0 ≤ (prefCount ℱ k.val hk u : ℝ) / (ℱ.card : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hs := congrArg ENNReal.toReal (pmf_map_fst_fintype (jointACPMF ℱ k.val hk) u)
  rw [jointACPMF_map_fst ℱ hℱ k.val hk u, ENNReal.toReal_ofReal hnn,
    ENNReal.toReal_sum (fun v _ ↦ PMF.apply_ne_top _ _)] at hs
  exact hs.symm

private lemma couplingWeight_sum_u {n : ℕ} {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ.Nonempty)
    (k : Fin n) (v : Fin k.val → Bool) :
    (∑ u, couplingWeight ℱ k (u, v)) = (prefCount ℱ k.val k.isLt.le v : ℝ) / (ℱ.card : ℝ) := by
  have hk : k.val ≤ n := k.isLt.le
  have hnn : 0 ≤ (prefCount ℱ k.val hk v : ℝ) / (ℱ.card : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hs := congrArg ENNReal.toReal (pmf_map_snd_fintype (jointACPMF ℱ k.val hk) v)
  rw [jointACPMF_map_snd ℱ hℱ k.val hk v, ENNReal.toReal_ofReal hnn,
    ENNReal.toReal_sum (fun u _ ↦ PMF.apply_ne_top _ _)] at hs
  exact hs.symm

/-- Feasibility of `(couplingWeight ℱ k, couplingProb ℱ k, couplingProbR ℱ k)` for
`DiscreteSawinInequality`, with exact mean `ℱ.memberFreq k / ℱ.card`. -/
theorem coupling_step_feasible {n : ℕ} {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ.Nonempty)
    (k : Fin n) :
    (∀ uv, 0 ≤ couplingWeight ℱ k uv) ∧
      (∑ uv, couplingWeight ℱ k uv = 1) ∧
      (∀ uv, couplingProb ℱ k uv ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ uv, couplingProbR ℱ k uv ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x : ℝ,
        (Finset.univ.filter fun uv ↦ couplingProb ℱ k uv = x).sum (couplingWeight ℱ k) =
        (Finset.univ.filter fun uv ↦ couplingProbR ℱ k uv = x).sum (couplingWeight ℱ k)) ∧
      (∑ uv, couplingWeight ℱ k uv * couplingProb ℱ k uv =
        (memberFreq ℱ k : ℝ) / (ℱ.card : ℝ)) := by
  have hk : k.val ≤ n := k.isLt.le
  have hk1 : k.val + 1 ≤ n := k.isLt
  have hw_sum : ∑ uv, couplingWeight ℱ k uv = 1 := by
    have hsum1 : ∑ uv, jointACPMF ℱ k.val hk uv = 1 := by
      simpa using PMF.tsum_coe (jointACPMF ℱ k.val hk)
    dsimp only [couplingWeight]
    rw [← ENNReal.toReal_sum (fun uv _ ↦ PMF.apply_ne_top _ _), hsum1, ENNReal.toReal_one]
  refine ⟨fun _ ↦ ENNReal.toReal_nonneg, hw_sum,
    fun uv ↦ stepProb_mem_Icc _ _ _ _, fun uv ↦ stepProb_mem_Icc _ _ _ _, ?_, ?_⟩
  · intro x
    let μK : (Fin k.val → Bool) → ℝ := fun u ↦ (prefCount ℱ k.val hk u : ℝ) / (ℱ.card : ℝ)
    have hL : (∑ uv, if couplingProb ℱ k uv = x then couplingWeight ℱ k uv else 0) =
        ∑ u, if stepProb ℱ k.val hk1 u = x then μK u else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hx : stepProb ℱ k.val hk1 u = x <;>
        simp [couplingProb, hx, couplingWeight_sum_v hℱ k u, μK]
    have hR : (∑ uv, if couplingProbR ℱ k uv = x then couplingWeight ℱ k uv else 0) =
        ∑ v, if stepProb ℱ k.val hk1 v = x then μK v else 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hx : stepProb ℱ k.val hk1 v = x <;>
        simp [couplingProbR, hx, couplingWeight_sum_u hℱ k v, μK]
    rw [Finset.sum_filter, Finset.sum_filter, hL, hR]
  · rw [Fintype.sum_prod_type]
    have hrew : (∑ u, ∑ v, couplingWeight ℱ k (u, v) * stepProb ℱ k.val hk1 u) =
        ∑ u, ((prefCount ℱ k.val hk u : ℝ) / (ℱ.card : ℝ)) * stepProb ℱ k.val hk1 u := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_mul, couplingWeight_sum_v hℱ k u]
    change (∑ u, ∑ v, couplingWeight ℱ k (u, v) * stepProb ℱ k.val hk1 u) = _
    rw [hrew]
    have hterm : ∀ u, ((prefCount ℱ k.val hk u : ℝ) / (ℱ.card : ℝ)) * stepProb ℱ k.val hk1 u =
        (prefCount ℱ (k.val + 1) hk1 (snocBool u true) : ℝ) / (ℱ.card : ℝ) := fun u ↦ by
      have hmul := stepProb_mul_count ℱ k.val hk1 u true
      simp only [↓reduceIte] at hmul
      rw [div_mul_eq_mul_div, hmul]
    simp_rw [hterm, ← Finset.sum_div, ← Nat.cast_sum, sum_prefCount_snoc_true ℱ hk1]

private lemma coupling_cond_AC {n : ℕ} {ℱ : Finset (Finset (Fin n))} (k : Fin n) :
    condEntropyRVReal (fun ω ↦ couplingUnionAC n ω k)
      (fun ω ↦ (fun (j : Fin k.val) ↦ couplingA n ω ⟨j.val, j.isLt.trans k.isLt⟩,
        fun (j : Fin k.val) ↦ couplingC n ω ⟨j.val, j.isLt.trans k.isLt⟩))
      (couplingMeasure ℱ) =
      Real.log 2 * ∑ uv, couplingWeight ℱ k uv *
        binEntropy₂ (sawinDepArg (couplingProb ℱ k uv) (couplingProbR ℱ k uv)) := by
  let hk : k.val ≤ n := k.isLt.le
  let hk1 : k.val + 1 ≤ n := k.isLt
  have hpair : (couplingMeasure ℱ).map (fun ω : couplingSpace n ↦
      (fun j : Fin k.val ↦ couplingA n ω ⟨j.val, j.isLt.trans k.isLt⟩,
        fun j : Fin k.val ↦ couplingC n ω ⟨j.val, j.isLt.trans k.isLt⟩)) =
      (jointACPMF ℱ k.val hk).toMeasure := by
    change ((jointACPMF ℱ n le_rfl).toMeasure.prod
        ((jointACPMF ℱ n le_rfl).map Prod.fst).toMeasure).map
        ((Prod.map (restrictPref hk) (restrictPref hk)) ∘ Prod.fst) = _
    rw [← Measure.map_map Measurable.of_discrete measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul, PMF.toMeasure_map _ _ Measurable.of_discrete,
      jointACPMF_map_restrict]
  have hstep : (couplingMeasure ℱ).map (fun ω : couplingSpace n ↦
      (couplingUnionAC n ω k,
        (fun j : Fin k.val ↦ couplingA n ω ⟨j.val, j.isLt.trans k.isLt⟩,
          fun j : Fin k.val ↦ couplingC n ω ⟨j.val, j.isLt.trans k.isLt⟩))) =
      ((jointACPMF ℱ (k.val + 1) hk1).map
        (fun uv ↦ (uv.1 (Fin.last k.val) || uv.2 (Fin.last k.val),
          (Fin.init uv.1, Fin.init uv.2)))).toMeasure := by
    let g : ((Fin n → Bool) × (Fin n → Bool)) →
        Bool × ((Fin k.val → Bool) × (Fin k.val → Bool)) :=
      fun uv ↦ (uv.1 k || uv.2 k, (restrictPref hk uv.1, restrictPref hk uv.2))
    have hg : (fun ω : couplingSpace n ↦
        (couplingUnionAC n ω k,
          (fun j : Fin k.val ↦ couplingA n ω ⟨j.val, j.isLt.trans k.isLt⟩,
            fun j : Fin k.val ↦ couplingC n ω ⟨j.val, j.isLt.trans k.isLt⟩))) =
        g ∘ Prod.fst := rfl
    change ((jointACPMF ℱ n le_rfl).toMeasure.prod
        ((jointACPMF ℱ n le_rfl).map Prod.fst).toMeasure).map _ = _
    rw [hg, ← Measure.map_map Measurable.of_discrete measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul, PMF.toMeasure_map _ _ Measurable.of_discrete]
    congr 1
    let g' : ((Fin (k.val + 1) → Bool) × (Fin (k.val + 1) → Bool)) →
        Bool × ((Fin k.val → Bool) × (Fin k.val → Bool)) :=
      fun uv ↦ (uv.1 (Fin.last k.val) || uv.2 (Fin.last k.val), (Fin.init uv.1, Fin.init uv.2))
    have hfac : g = g' ∘ Prod.map (restrictPref hk1) (restrictPref hk1) := by
      ext1 ⟨u, v⟩; rfl
    rw [hfac, ← PMF.map_comp, jointACPMF_map_restrict]
  refine condEntropyRVReal_bool_eq (couplingMeasure ℱ) _ _ (couplingWeight ℱ k)
    (fun uv ↦ sawinDepArg (couplingProb ℱ k uv) (couplingProbR ℱ k uv))
    (fun _ ↦ ENNReal.toReal_nonneg)
    (fun uv ↦ sawinDepArg_mem_Icc (stepProb_mem_Icc _ _ _ _) (stepProb_mem_Icc _ _ _ _))
    ?_ ?_ ?_ Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  · intro uv
    rw [hpair, Measure.real,
      (jointACPMF ℱ k.val hk).toMeasure_apply_singleton _ (measurableSet_singleton _)]
    rfl
  · intro ⟨u, v⟩
    rw [hstep, Measure.real,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      pmf_map_eq_sum, Fintype.sum_prod_type]
    dsimp only
    have hre : (∑ w₁ : Fin (k.val + 1) → Bool, ∑ w₂ : Fin (k.val + 1) → Bool,
        if (true, (u, v)) =
            (w₁ (Fin.last k.val) || w₂ (Fin.last k.val), (Fin.init w₁, Fin.init w₂)) then
          jointACPMF ℱ (k.val + 1) hk1 (w₁, w₂) else 0) =
        ∑ ua : (Fin k.val → Bool) × Bool, ∑ vc : (Fin k.val → Bool) × Bool,
          if (true, (u, v)) = (ua.2 || vc.2, (ua.1, vc.1)) then
            jointACPMF ℱ (k.val + 1) hk1 (snocBool ua.1 ua.2, snocBool vc.1 vc.2)
          else 0 := by
      refine Fintype.sum_equiv (snocBoolEquiv k.val).symm _ _ fun w₁ ↦
        Fintype.sum_equiv (snocBoolEquiv k.val).symm _ _ fun w₂ ↦ ?_
      simp [snocBoolEquiv, snocBool_init_self]
    rw [hre, Fintype.sum_prod_type]
    have hfilt : (∑ u' : Fin k.val → Bool, ∑ a : Bool, ∑ vc : (Fin k.val → Bool) × Bool,
        if (true, (u, v)) = (a || vc.2, (u', vc.1)) then
          jointACPMF ℱ (k.val + 1) hk1 (snocBool u' a, snocBool vc.1 vc.2)
        else 0) =
        ∑ a : Bool, ∑ c : Bool,
          if true = (a || c) then
            jointACPMF ℱ (k.val + 1) hk1 (snocBool u a, snocBool v c) else 0 := by
      rw [Finset.sum_eq_single u]
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
        · refine Finset.sum_congr rfl fun c _ ↦ by simp
        · intro v' _ hv'; exact Finset.sum_eq_zero fun c _ ↦ by simp [Ne.symm hv']
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · intro u' _ hu'; exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun vc _ ↦ by
          simp [Ne.symm hu']
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    rw [hfilt]
    simp_rw [jointACPMF_apply_snoc, Fintype.sum_bool]
    have hstep_sum :
        ((if true = (true || true) then jointACPMF ℱ k.val hk (u, v) *
            stepCouplePMF (stepProb_mem_Icc ℱ k.val hk1 u)
              (stepProb_mem_Icc ℱ k.val hk1 v) (true, true) else 0) +
          (if true = (true || false) then jointACPMF ℱ k.val hk (u, v) *
            stepCouplePMF (stepProb_mem_Icc ℱ k.val hk1 u)
              (stepProb_mem_Icc ℱ k.val hk1 v) (true, false) else 0)) +
          ((if true = (false || true) then jointACPMF ℱ k.val hk (u, v) *
            stepCouplePMF (stepProb_mem_Icc ℱ k.val hk1 u)
              (stepProb_mem_Icc ℱ k.val hk1 v) (false, true) else 0) +
          (if true = (false || false) then jointACPMF ℱ k.val hk (u, v) *
            stepCouplePMF (stepProb_mem_Icc ℱ k.val hk1 u)
              (stepProb_mem_Icc ℱ k.val hk1 v) (false, false) else 0)) =
        jointACPMF ℱ k.val hk (u, v) *
          ENNReal.ofReal (sawinDepArg (couplingProb ℱ k (u, v)) (couplingProbR ℱ k (u, v))) := by
      have hsw : ∀ x, 0 ≤ stepWeight (stepProb ℱ k.val hk1 u) (stepProb ℱ k.val hk1 v) x :=
        fun x ↦ stepWeight_nonneg (stepProb_mem_Icc ℱ k.val hk1 u)
          (stepProb_mem_Icc ℱ k.val hk1 v) x
      simp only [Bool.or_true, Bool.true_or, Bool.or_self, ↓reduceIte, Bool.true_eq_false,
        add_zero, stepCouplePMF_apply]
      rw [← mul_add, ← mul_add, ← ENNReal.ofReal_add (hsw _) (hsw _),
        ← ENNReal.ofReal_add (add_nonneg (hsw _) (hsw _)) (hsw _)]
      congr 2
      simp [stepWeight, couplingProb, couplingProbR]
    have hdep_nn : 0 ≤ sawinDepArg (couplingProb ℱ k (u, v)) (couplingProbR ℱ k (u, v)) :=
      (sawinDepArg_mem_Icc (stepProb_mem_Icc ℱ k.val hk1 u)
        (stepProb_mem_Icc ℱ k.val hk1 v)).1
    rw [hstep_sum, ENNReal.toReal_mul, ENNReal.toReal_ofReal hdep_nn]
    rfl
  · intro ⟨u, v⟩
    rw [hstep, Measure.real,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      pmf_map_eq_sum, Fintype.sum_prod_type]
    dsimp only
    have hre : (∑ w₁ : Fin (k.val + 1) → Bool, ∑ w₂ : Fin (k.val + 1) → Bool,
        if (false, (u, v)) =
            (w₁ (Fin.last k.val) || w₂ (Fin.last k.val), (Fin.init w₁, Fin.init w₂)) then
          jointACPMF ℱ (k.val + 1) hk1 (w₁, w₂) else 0) =
        ∑ ua : (Fin k.val → Bool) × Bool, ∑ vc : (Fin k.val → Bool) × Bool,
          if (false, (u, v)) = (ua.2 || vc.2, (ua.1, vc.1)) then
            jointACPMF ℱ (k.val + 1) hk1 (snocBool ua.1 ua.2, snocBool vc.1 vc.2)
          else 0 := by
      refine Fintype.sum_equiv (snocBoolEquiv k.val).symm _ _ fun w₁ ↦
        Fintype.sum_equiv (snocBoolEquiv k.val).symm _ _ fun w₂ ↦ ?_
      simp [snocBoolEquiv, snocBool_init_self]
    rw [hre, Fintype.sum_prod_type]
    have hfilt : (∑ u' : Fin k.val → Bool, ∑ a : Bool, ∑ vc : (Fin k.val → Bool) × Bool,
        if (false, (u, v)) = (a || vc.2, (u', vc.1)) then
          jointACPMF ℱ (k.val + 1) hk1 (snocBool u' a, snocBool vc.1 vc.2)
        else 0) =
        jointACPMF ℱ (k.val + 1) hk1 (snocBool u false, snocBool v false) := by
      rw [Finset.sum_eq_single u]
      · rw [Fintype.sum_bool]
        have h1 : (∑ vc : (Fin k.val → Bool) × Bool,
            if (false, (u, v)) = (true || vc.2, (u, vc.1)) then
              jointACPMF ℱ (k.val + 1) hk1 (snocBool u true, snocBool vc.1 vc.2) else 0) = 0 :=
          Finset.sum_eq_zero fun vc _ ↦ by simp
        have h2 : (∑ vc : (Fin k.val → Bool) × Bool,
            if (false, (u, v)) = (false || vc.2, (u, vc.1)) then
              jointACPMF ℱ (k.val + 1) hk1 (snocBool u false, snocBool vc.1 vc.2) else 0) =
            jointACPMF ℱ (k.val + 1) hk1 (snocBool u false, snocBool v false) := by
          rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
          · simp
          · intro y _ hy; exact Finset.sum_eq_zero fun x _ ↦ by simp [Ne.symm hy]
          · exact fun h ↦ absurd (Finset.mem_univ _) h
        rw [h1, h2, zero_add]
      · intro u' _ hu'; exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun vc _ ↦ by
          simp [Ne.symm hu']
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    have hsw_nn : 0 ≤ stepWeight (stepProb ℱ k.val hk1 u)
        (stepProb ℱ k.val hk1 v) (false, false) :=
      stepWeight_nonneg (stepProb_mem_Icc ℱ k.val hk1 u)
        (stepProb_mem_Icc ℱ k.val hk1 v) (false, false)
    rw [hfilt, jointACPMF_apply_snoc, stepCouplePMF_apply, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hsw_nn]
    simp [stepWeight, couplingWeight, couplingProb, couplingProbR]

private lemma coupling_cond_A {n : ℕ} {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ.Nonempty)
    (k : Fin n) :
    condEntropyRVReal (fun ω ↦ couplingA n ω k)
      (fun ω (j : Fin k.val) ↦ couplingA n ω ⟨j.val, j.isLt.trans k.isLt⟩)
      (couplingMeasure ℱ) =
      Real.log 2 * ∑ uv, couplingWeight ℱ k uv * binEntropy₂ (couplingProb ℱ k uv) := by
  let hk : k.val ≤ n := k.isLt.le
  let hk1 : k.val + 1 ≤ n := k.isLt
  let μK : (Fin k.val → Bool) → ℝ := fun u ↦ (prefCount ℱ k.val hk u : ℝ) / (ℱ.card : ℝ)
  have hμK_nn : ∀ u, 0 ≤ μK u := fun u ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hmapA_pref : (couplingMeasure ℱ).map
      (fun ω (j : Fin k.val) ↦ couplingA n ω ⟨j.val, j.isLt.trans k.isLt⟩) =
      ((jointACPMF ℱ k.val hk).map Prod.fst).toMeasure := by
    have hg : (fun ω : couplingSpace n ↦ fun (j : Fin k.val) ↦
          couplingA n ω ⟨j.val, j.isLt.trans k.isLt⟩) =
        restrictPref hk ∘ Prod.fst ∘ Prod.fst := rfl
    change ((jointACPMF ℱ n le_rfl).toMeasure.prod
        ((jointACPMF ℱ n le_rfl).map Prod.fst).toMeasure).map _ = _
    rw [hg, ← Measure.map_map Measurable.of_discrete (measurable_fst.comp measurable_fst),
      ← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul, PMF.toMeasure_map _ _ Measurable.of_discrete,
      PMF.toMeasure_map _ _ Measurable.of_discrete, PMF.map_comp]
    have hc : (restrictPref hk ∘ Prod.fst : (Fin n → Bool) × (Fin n → Bool) → Fin k.val → Bool) =
        Prod.fst ∘ Prod.map (restrictPref hk) (restrictPref hk) := rfl
    rw [hc, ← PMF.map_comp, jointACPMF_map_restrict]
  have hmapA_step : (couplingMeasure ℱ).map (fun ω ↦ (couplingA n ω k,
      fun (j : Fin k.val) ↦ couplingA n ω ⟨j.val, j.isLt.trans k.isLt⟩)) =
      ((jointACPMF ℱ (k.val + 1) hk1).map
        (fun uv ↦ (uv.1 (Fin.last k.val), Fin.init uv.1))).toMeasure := by
    have hg : (fun ω : couplingSpace n ↦ (couplingA n ω k,
          fun (j : Fin k.val) ↦ couplingA n ω ⟨j.val, j.isLt.trans k.isLt⟩)) =
        (fun u : Fin n → Bool ↦ (u k, restrictPref hk u)) ∘ Prod.fst ∘ Prod.fst := rfl
    change ((jointACPMF ℱ n le_rfl).toMeasure.prod
        ((jointACPMF ℱ n le_rfl).map Prod.fst).toMeasure).map _ = _
    rw [hg, ← Measure.map_map Measurable.of_discrete (measurable_fst.comp measurable_fst),
      ← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul, PMF.toMeasure_map _ _ Measurable.of_discrete,
      PMF.toMeasure_map _ _ Measurable.of_discrete]
    congr 1
    rw [PMF.map_comp]
    have hc : ((fun u : Fin n → Bool ↦ (u k, restrictPref hk u)) ∘ Prod.fst :
          (Fin n → Bool) × (Fin n → Bool) → Bool × (Fin k.val → Bool)) =
        (fun uv : (Fin (k.val + 1) → Bool) × (Fin (k.val + 1) → Bool) ↦
          (uv.1 (Fin.last k.val), Fin.init uv.1)) ∘
          Prod.map (restrictPref hk1) (restrictPref hk1) := by
      ext1 ⟨u, v⟩; rfl
    rw [hc, ← PMF.map_comp, jointACPMF_map_restrict]
  have hstep_real : ∀ (a : Bool) (u : Fin k.val → Bool),
      ((jointACPMF ℱ (k.val + 1) hk1).map
          (fun uv ↦ (uv.1 (Fin.last k.val), Fin.init uv.1)) (a, u)).toReal =
        μK u * (if a then stepProb ℱ k.val hk1 u else 1 - stepProb ℱ k.val hk1 u) :=
    fun a u ↦ by
      rw [pmf_map_eq_sum, Fintype.sum_prod_type]
      dsimp only
      have hfst' : (∑ w₁ : Fin (k.val + 1) → Bool, ∑ w₂ : Fin (k.val + 1) → Bool,
          if (a, u) = (w₁ (Fin.last k.val), Fin.init w₁) then
            jointACPMF ℱ (k.val + 1) hk1 (w₁, w₂) else 0) =
          (jointACPMF ℱ (k.val + 1) hk1).map Prod.fst (snocBool u a) := by
        rw [pmf_map_fst_fintype]
        rw [Finset.sum_eq_single (snocBool u a)]
        · simp [init_snocBool, snocBool_last]
        · intro w₁ _ hw₁
          have hne : (a, u) ≠ (w₁ (Fin.last k.val), Fin.init w₁) := fun hEq ↦ by
            obtain ⟨ha, hu⟩ := Prod.mk.inj hEq
            exact hw₁ (by rw [← snocBool_init_self w₁, ha, hu])
          exact Finset.sum_eq_zero fun _ _ ↦ by simp [hne]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      rw [hfst', jointACPMF_map_fst ℱ hℱ (k.val + 1) hk1 (snocBool u a),
        ENNReal.toReal_ofReal (by positivity)]
      dsimp only [μK]; rw [div_mul_eq_mul_div, stepProb_mul_count]
  have h1 : condEntropyRVReal (fun ω ↦ couplingA n ω k)
      (fun ω (j : Fin k.val) ↦ couplingA n ω ⟨j.val, j.isLt.trans k.isLt⟩)
      (couplingMeasure ℱ) =
      Real.log 2 * ∑ u : Fin k.val → Bool, μK u * binEntropy₂ (stepProb ℱ k.val hk1 u) := by
    refine condEntropyRVReal_bool_eq (couplingMeasure ℱ) _ _ μK (stepProb ℱ k.val hk1) hμK_nn
      (fun u ↦ stepProb_mem_Icc _ _ _ _) ?_ ?_ ?_
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    · intro u
      rw [hmapA_pref, Measure.real,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        jointACPMF_map_fst ℱ hℱ k.val hk u, ENNReal.toReal_ofReal (hμK_nn u)]
    · intro u
      rw [hmapA_step, Measure.real,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      simpa using hstep_real true u
    · intro u
      rw [hmapA_step, Measure.real,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      simpa using hstep_real false u
  rw [h1]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  dsimp only [couplingProb]
  rw [← Finset.sum_mul, couplingWeight_sum_v hℱ k u]

private lemma coupling_pAC_step_real {n : ℕ} {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ.Nonempty)
    (k : Fin n) (u : Fin k.val → Bool) (a : Bool) :
    ((jointACPMF ℱ n le_rfl).toMeasure).real {xy | xy.1 k = a ∧ restrictPref k.isLt.le xy.1 = u} =
      ((prefCount ℱ k.val k.isLt.le u : ℝ) / (ℱ.card : ℝ)) *
        (if a then stepProb ℱ k.val k.isLt u else 1 - stepProb ℱ k.val k.isLt u) := by
  let hk : k.val ≤ n := k.isLt.le
  let hk1 : k.val + 1 ≤ n := k.isLt
  have hset : {xy : (Fin n → Bool) × (Fin n → Bool) | xy.1 k = a ∧ restrictPref hk xy.1 = u} =
      (fun xy ↦ (xy.1 k, restrictPref hk xy.1)) ⁻¹' {(a, u)} := by
    ext xy; simp [Prod.ext_iff]
  rw [hset, Measure.real, ← Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  have hmap : (jointACPMF ℱ n le_rfl).toMeasure.map (fun xy ↦ (xy.1 k, restrictPref hk xy.1)) =
      ((jointACPMF ℱ (k.val + 1) hk1).map
        (fun uv ↦ (uv.1 (Fin.last k.val), Fin.init uv.1))).toMeasure := by
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete]
    congr 1
    have hc : (fun xy : (Fin n → Bool) × (Fin n → Bool) ↦ (xy.1 k, restrictPref hk xy.1)) =
        (fun uv : (Fin (k.val + 1) → Bool) × (Fin (k.val + 1) → Bool) ↦
          (uv.1 (Fin.last k.val), Fin.init uv.1)) ∘
          Prod.map (restrictPref hk1) (restrictPref hk1) := rfl
    rw [hc, ← PMF.map_comp, jointACPMF_map_restrict]
  rw [hmap, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    pmf_map_eq_sum, Fintype.sum_prod_type]
  dsimp only
  have hfst' : (∑ w₁ : Fin (k.val + 1) → Bool, ∑ w₂ : Fin (k.val + 1) → Bool,
      if (a, u) = (w₁ (Fin.last k.val), Fin.init w₁) then
        jointACPMF ℱ (k.val + 1) hk1 (w₁, w₂) else 0) =
      (jointACPMF ℱ (k.val + 1) hk1).map Prod.fst (snocBool u a) := by
    rw [pmf_map_fst_fintype, Finset.sum_eq_single (snocBool u a)]
    · simp [init_snocBool, snocBool_last]
    · intro w₁ _ hw₁
      have hne : (a, u) ≠ (w₁ (Fin.last k.val), Fin.init w₁) := fun hEq ↦ by
        obtain ⟨ha, hu⟩ := Prod.mk.inj hEq
        exact hw₁ (by rw [← snocBool_init_self w₁, ha, hu])
      exact Finset.sum_eq_zero fun _ _ ↦ by simp [hne]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [hfst', jointACPMF_map_fst ℱ hℱ (k.val + 1) hk1 (snocBool u a),
    ENNReal.toReal_ofReal (by positivity), div_mul_eq_mul_div, stepProb_mul_count]

private lemma coupling_pB_step_real {n : ℕ} {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ.Nonempty)
    (k : Fin n) (u : Fin k.val → Bool) (b : Bool) :
    (((jointACPMF ℱ n le_rfl).map Prod.fst).toMeasure).real
        {w | w k = b ∧ restrictPref k.isLt.le w = u} =
      ((prefCount ℱ k.val k.isLt.le u : ℝ) / (ℱ.card : ℝ)) *
        (if b then stepProb ℱ k.val k.isLt u else 1 - stepProb ℱ k.val k.isLt u) := by
  rw [← PMF.toMeasure_map _ _ measurable_fst, Measure.real,
    Measure.map_apply measurable_fst MeasurableSet.of_discrete]
  exact coupling_pAC_step_real hℱ k u b

private lemma coupling_cond_AB_pair_map {n : ℕ} (ℱ : Finset (Finset (Fin n))) (k : Fin n) :
    (couplingMeasure ℱ).map (fun ω : couplingSpace n ↦
      (fun j : Fin k.val ↦ couplingA n ω ⟨j.val, j.isLt.trans k.isLt⟩,
        fun j : Fin k.val ↦ couplingB n ω ⟨j.val, j.isLt.trans k.isLt⟩)) =
      ((jointACPMF ℱ k.val k.isLt.le).map Prod.fst).toMeasure.prod
        ((jointACPMF ℱ k.val k.isLt.le).map Prod.fst).toMeasure := by
  let hk : k.val ≤ n := k.isLt.le
  have hcomp : (fun ω : couplingSpace n ↦
        (fun j : Fin k.val ↦ couplingA n ω ⟨j.val, j.isLt.trans k.isLt⟩,
          fun j : Fin k.val ↦ couplingB n ω ⟨j.val, j.isLt.trans k.isLt⟩)) =
      Prod.map (restrictPref hk ∘ Prod.fst) (restrictPref hk) := rfl
  rw [hcomp]
  dsimp only [couplingMeasure]
  rw [← Measure.map_prod_map _ _ Measurable.of_discrete Measurable.of_discrete]
  congr 1
  · rw [PMF.toMeasure_map _ _ Measurable.of_discrete]
    have hc : (restrictPref hk ∘ Prod.fst :
          (Fin n → Bool) × (Fin n → Bool) → Fin k.val → Bool) =
        Prod.fst ∘ Prod.map (restrictPref hk) (restrictPref hk) := rfl
    rw [hc, ← PMF.map_comp, jointACPMF_map_restrict]
  · rw [PMF.toMeasure_map _ _ Measurable.of_discrete, PMF.map_comp]
    have hc : (restrictPref hk ∘ Prod.fst :
          (Fin n → Bool) × (Fin n → Bool) → Fin k.val → Bool) =
        Prod.fst ∘ Prod.map (restrictPref hk) (restrictPref hk) := rfl
    rw [hc, ← PMF.map_comp, jointACPMF_map_restrict]

private lemma coupling_cond_AB_step_true {n : ℕ} {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ.Nonempty)
    (k : Fin n) (u u' : Fin k.val → Bool) :
    ((couplingMeasure ℱ).map (fun ω : couplingSpace n ↦ (couplingUnionAB n ω k,
        (fun j : Fin k.val ↦ couplingA n ω ⟨j.val, j.isLt.trans k.isLt⟩,
          fun j : Fin k.val ↦ couplingB n ω ⟨j.val, j.isLt.trans k.isLt⟩)))).real
        {(true, (u, u'))} =
      (((prefCount ℱ k.val k.isLt.le u : ℝ) / (ℱ.card : ℝ)) *
          ((prefCount ℱ k.val k.isLt.le u' : ℝ) / (ℱ.card : ℝ))) *
        sawinIndepArg (stepProb ℱ k.val k.isLt u) (stepProb ℱ k.val k.isLt u') := by
  let hk : k.val ≤ n := k.isLt.le
  let pAC := jointACPMF ℱ n le_rfl
  let pB := pAC.map Prod.fst
  let A_t : Set ((Fin n → Bool) × (Fin n → Bool)) :=
    {xy | xy.1 k = true ∧ restrictPref hk xy.1 = u}
  let A_f : Set ((Fin n → Bool) × (Fin n → Bool)) :=
    {xy | xy.1 k = false ∧ restrictPref hk xy.1 = u}
  let B_t : Set (Fin n → Bool) := {w | w k = true ∧ restrictPref hk w = u'}
  let B_f : Set (Fin n → Bool) := {w | w k = false ∧ restrictPref hk w = u'}
  have hpre : (fun ω : couplingSpace n ↦ (couplingUnionAB n ω k,
        (fun j : Fin k.val ↦ couplingA n ω ⟨j.val, j.isLt.trans k.isLt⟩,
          fun j : Fin k.val ↦ couplingB n ω ⟨j.val, j.isLt.trans k.isLt⟩))) ⁻¹'
        {(true, (u, u'))} =
      (A_t ×ˢ B_t) ∪ (A_t ×ˢ B_f) ∪ (A_f ×ˢ B_t) := by
    ext ⟨xy, w⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_union,
      Set.mem_prod, Set.mem_ofPred_eq, couplingUnionAB, couplingA, couplingB, A_t, A_f, B_t, B_f]
    cases xy.1 k <;> cases w k <;> simp <;> tauto
  have hd1 : Disjoint (A_t ×ˢ B_t) (A_t ×ˢ B_f) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ absurd (h1.2.1.symm.trans h2.2.1) (by decide)
  have hd2 : Disjoint ((A_t ×ˢ B_t) ∪ (A_t ×ˢ B_f)) (A_f ×ˢ B_t) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ by
      rcases h1 with h1 | h1 <;> exact absurd (h1.1.1.symm.trans h2.1.1) (by decide)
  rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), hpre]
  change (couplingMeasure ℱ ((A_t ×ˢ B_t) ∪ (A_t ×ˢ B_f) ∪ (A_f ×ˢ B_t))).toReal = _
  rw [measure_union hd2 MeasurableSet.of_discrete, measure_union hd1 MeasurableSet.of_discrete]
  dsimp only [couplingMeasure]
  change ((pAC.toMeasure.prod pB.toMeasure) (A_t ×ˢ B_t) +
      (pAC.toMeasure.prod pB.toMeasure) (A_t ×ˢ B_f) +
      (pAC.toMeasure.prod pB.toMeasure) (A_f ×ˢ B_t)).toReal = _
  rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, ENNReal.toReal_add
    (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)⟩)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
    ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul]
  change (pAC.toMeasure.real A_t * pB.toMeasure.real B_t +
      pAC.toMeasure.real A_t * pB.toMeasure.real B_f) +
      pAC.toMeasure.real A_f * pB.toMeasure.real B_t = _
  rw [coupling_pAC_step_real hℱ k u true, coupling_pAC_step_real hℱ k u false,
    coupling_pB_step_real hℱ k u' true, coupling_pB_step_real hℱ k u' false]
  simp only [↓reduceIte, Bool.false_eq_true, sawinIndepArg_def]
  ring

private lemma coupling_cond_AB_step_false {n : ℕ} {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ.Nonempty)
    (k : Fin n) (u u' : Fin k.val → Bool) :
    ((couplingMeasure ℱ).map (fun ω : couplingSpace n ↦ (couplingUnionAB n ω k,
        (fun j : Fin k.val ↦ couplingA n ω ⟨j.val, j.isLt.trans k.isLt⟩,
          fun j : Fin k.val ↦ couplingB n ω ⟨j.val, j.isLt.trans k.isLt⟩)))).real
        {(false, (u, u'))} =
      (((prefCount ℱ k.val k.isLt.le u : ℝ) / (ℱ.card : ℝ)) *
          ((prefCount ℱ k.val k.isLt.le u' : ℝ) / (ℱ.card : ℝ))) *
        (1 - sawinIndepArg (stepProb ℱ k.val k.isLt u) (stepProb ℱ k.val k.isLt u')) := by
  let hk : k.val ≤ n := k.isLt.le
  let pAC := jointACPMF ℱ n le_rfl
  let pB := pAC.map Prod.fst
  let A_f : Set ((Fin n → Bool) × (Fin n → Bool)) :=
    {xy | xy.1 k = false ∧ restrictPref hk xy.1 = u}
  let B_f : Set (Fin n → Bool) := {w | w k = false ∧ restrictPref hk w = u'}
  have hpre : (fun ω : couplingSpace n ↦ (couplingUnionAB n ω k,
        (fun j : Fin k.val ↦ couplingA n ω ⟨j.val, j.isLt.trans k.isLt⟩,
          fun j : Fin k.val ↦ couplingB n ω ⟨j.val, j.isLt.trans k.isLt⟩))) ⁻¹'
        {(false, (u, u'))} = A_f ×ˢ B_f := by
    ext ⟨xy, w⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_prod,
      Set.mem_ofPred_eq, couplingUnionAB, couplingA, couplingB, A_f, B_f]
    cases xy.1 k <;> cases w k <;> simp; tauto
  rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), hpre]
  dsimp only [couplingMeasure]
  change ((pAC.toMeasure.prod pB.toMeasure) (A_f ×ˢ B_f)).toReal = _
  rw [Measure.prod_prod, ENNReal.toReal_mul]
  change pAC.toMeasure.real A_f * pB.toMeasure.real B_f = _
  rw [coupling_pAC_step_real hℱ k u false, coupling_pB_step_real hℱ k u' false]
  simp only [Bool.false_eq_true, ↓reduceIte, sawinIndepArg_def]
  ring

private lemma coupling_cond_AB_aux {n : ℕ} {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ.Nonempty)
    (k : Fin n) :
    condEntropyRVReal (fun ω ↦ couplingUnionAB n ω k)
      (fun ω : couplingSpace n ↦
        (fun j : Fin k.val ↦ couplingA n ω ⟨j.val, j.isLt.trans k.isLt⟩,
          fun j : Fin k.val ↦ couplingB n ω ⟨j.val, j.isLt.trans k.isLt⟩))
      (couplingMeasure ℱ) =
      Real.log 2 * ∑ uu : (Fin k.val → Bool) × (Fin k.val → Bool),
        (((prefCount ℱ k.val k.isLt.le uu.1 : ℝ) / (ℱ.card : ℝ)) *
            ((prefCount ℱ k.val k.isLt.le uu.2 : ℝ) / (ℱ.card : ℝ))) *
          binEntropy₂ (sawinIndepArg (stepProb ℱ k.val k.isLt uu.1)
            (stepProb ℱ k.val k.isLt uu.2)) := by
  refine condEntropyRVReal_bool_eq (couplingMeasure ℱ)
    (fun ω ↦ couplingUnionAB n ω k)
    (fun ω : couplingSpace n ↦
      (fun j : Fin k.val ↦ couplingA n ω ⟨j.val, j.isLt.trans k.isLt⟩,
        fun j : Fin k.val ↦ couplingB n ω ⟨j.val, j.isLt.trans k.isLt⟩))
    (fun uu ↦ ((prefCount ℱ k.val k.isLt.le uu.1 : ℝ) / (ℱ.card : ℝ)) *
      ((prefCount ℱ k.val k.isLt.le uu.2 : ℝ) / (ℱ.card : ℝ)))
    (fun uu ↦ sawinIndepArg (stepProb ℱ k.val k.isLt uu.1) (stepProb ℱ k.val k.isLt uu.2))
    (fun _ ↦ mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    (fun uu ↦ sawinIndepArg_mem_Icc (stepProb_mem_Icc _ _ _ uu.1) (stepProb_mem_Icc _ _ _ uu.2))
    ?_ ?_ ?_ Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  · rintro ⟨u, u'⟩
    have hnn1 : 0 ≤ (prefCount ℱ k.val k.isLt.le u : ℝ) / (ℱ.card : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hnn2 : 0 ≤ (prefCount ℱ k.val k.isLt.le u' : ℝ) / (ℱ.card : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [coupling_cond_AB_pair_map ℱ k, ← Set.singleton_prod_singleton, Measure.real,
      Measure.prod_prod, ENNReal.toReal_mul,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      jointACPMF_map_fst ℱ hℱ k.val k.isLt.le u, ENNReal.toReal_ofReal hnn1,
      jointACPMF_map_fst ℱ hℱ k.val k.isLt.le u', ENNReal.toReal_ofReal hnn2]
  · rintro ⟨u, u'⟩; exact coupling_cond_AB_step_true hℱ k u u'
  · rintro ⟨u, u'⟩; exact coupling_cond_AB_step_false hℱ k u u'

private lemma coupling_cond_AB {n : ℕ} {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ.Nonempty)
    (k : Fin n) :
    condEntropyRVReal (fun ω ↦ couplingUnionAB n ω k)
      (fun ω ↦ (fun (j : Fin k.val) ↦ couplingA n ω ⟨j.val, j.isLt.trans k.isLt⟩,
        fun (j : Fin k.val) ↦ couplingB n ω ⟨j.val, j.isLt.trans k.isLt⟩))
      (couplingMeasure ℱ) =
      Real.log 2 * ∑ i, ∑ j, couplingWeight ℱ k i * couplingWeight ℱ k j *
        binEntropy₂ (sawinIndepArg (couplingProb ℱ k i) (couplingProb ℱ k j)) := by
  rw [coupling_cond_AB_aux hℱ k]
  congr 1
  rw [Fintype.sum_prod_type]
  have hfactor : (∑ i : (Fin k.val → Bool) × (Fin k.val → Bool),
      ∑ j : (Fin k.val → Bool) × (Fin k.val → Bool),
        couplingWeight ℱ k i * couplingWeight ℱ k j *
          binEntropy₂ (sawinIndepArg (couplingProb ℱ k i) (couplingProb ℱ k j))) =
      ∑ u : Fin k.val → Bool, ∑ u' : Fin k.val → Bool,
        (∑ v : Fin k.val → Bool, couplingWeight ℱ k (u, v)) *
          (∑ v' : Fin k.val → Bool, couplingWeight ℱ k (u', v')) *
          binEntropy₂ (sawinIndepArg (stepProb ℱ k.val k.isLt u)
            (stepProb ℱ k.val k.isLt u')) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, couplingProb]
  rw [hfactor]
  simp_rw [couplingWeight_sum_v hℱ k]

private lemma coupling_step_cond_gap_eq {n : ℕ} {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ.Nonempty)
    (α : ℝ) (k : Fin n) :
    discreteSawinGap α (couplingWeight ℱ k) (couplingProb ℱ k) (couplingProbR ℱ k) * Real.log 2 =
      (1 - α) * condEntropyRVReal (fun ω ↦ couplingUnionAB n ω k)
        (fun ω ↦ (fun (j : Fin k.val) ↦ couplingA n ω ⟨j.val, j.isLt.trans k.isLt⟩,
          fun (j : Fin k.val) ↦ couplingB n ω ⟨j.val, j.isLt.trans k.isLt⟩))
        (couplingMeasure ℱ) +
      α * condEntropyRVReal (fun ω ↦ couplingUnionAC n ω k)
        (fun ω ↦ (fun (j : Fin k.val) ↦ couplingA n ω ⟨j.val, j.isLt.trans k.isLt⟩,
          fun (j : Fin k.val) ↦ couplingC n ω ⟨j.val, j.isLt.trans k.isLt⟩))
        (couplingMeasure ℱ) -
      condEntropyRVReal (fun ω ↦ couplingA n ω k)
        (fun ω (j : Fin k.val) ↦ couplingA n ω ⟨j.val, j.isLt.trans k.isLt⟩)
        (couplingMeasure ℱ) := by
  rw [discreteSawinGap_def, coupling_cond_AB hℱ k, coupling_cond_AC k, coupling_cond_A hℱ k]
  ring

/-- Conditional entropy lower bound at coordinate `k : Fin n` via data processing
(`condEntropyRVReal_le_comp_right`) and `discreteSawinGap` (`UCconj.tex:448-456`). -/
theorem coupling_step_gap_le {n : ℕ} {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ.Nonempty)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (k : Fin n) :
    discreteSawinGap α (couplingWeight ℱ k) (couplingProb ℱ k) (couplingProbR ℱ k) * Real.log 2 ≤
      (1 - α) * condEntropyRVReal (fun ω ↦ couplingUnionAB n ω k)
        (fun ω (j : Fin k.val) ↦ couplingUnionAB n ω ⟨j.val, j.isLt.trans k.isLt⟩)
        (couplingMeasure ℱ) +
      α * condEntropyRVReal (fun ω ↦ couplingUnionAC n ω k)
        (fun ω (j : Fin k.val) ↦ couplingUnionAC n ω ⟨j.val, j.isLt.trans k.isLt⟩)
        (couplingMeasure ℱ) -
      condEntropyRVReal (fun ω ↦ couplingA n ω k)
        (fun ω (j : Fin k.val) ↦ couplingA n ω ⟨j.val, j.isLt.trans k.isLt⟩)
        (couplingMeasure ℱ) := by
  have hAB_comp : (fun ω (j : Fin k.val) ↦ couplingUnionAB n ω ⟨j.val, j.isLt.trans k.isLt⟩) =
      (fun ab : (Fin k.val → Bool) × (Fin k.val → Bool) ↦ fun j ↦ ab.1 j || ab.2 j) ∘
        (fun ω ↦ (fun (j : Fin k.val) ↦ couplingA n ω ⟨j.val, j.isLt.trans k.isLt⟩,
          fun (j : Fin k.val) ↦ couplingB n ω ⟨j.val, j.isLt.trans k.isLt⟩)) := by
    funext ω j; rfl
  have hAC_comp : (fun ω (j : Fin k.val) ↦ couplingUnionAC n ω ⟨j.val, j.isLt.trans k.isLt⟩) =
      (fun ac : (Fin k.val → Bool) × (Fin k.val → Bool) ↦ fun j ↦ ac.1 j || ac.2 j) ∘
        (fun ω ↦ (fun (j : Fin k.val) ↦ couplingA n ω ⟨j.val, j.isLt.trans k.isLt⟩,
          fun (j : Fin k.val) ↦ couplingC n ω ⟨j.val, j.isLt.trans k.isLt⟩)) := by
    funext ω j; rfl
  have hdp_AB : condEntropyRVReal (fun ω ↦ couplingUnionAB n ω k)
      (fun ω ↦ (fun (j : Fin k.val) ↦ couplingA n ω ⟨j.val, j.isLt.trans k.isLt⟩,
        fun (j : Fin k.val) ↦ couplingB n ω ⟨j.val, j.isLt.trans k.isLt⟩))
      (couplingMeasure ℱ) ≤
      condEntropyRVReal (fun ω ↦ couplingUnionAB n ω k)
        (fun ω (j : Fin k.val) ↦ couplingUnionAB n ω ⟨j.val, j.isLt.trans k.isLt⟩)
        (couplingMeasure ℱ) := by
    rw [hAB_comp]
    exact condEntropyRVReal_le_comp_right Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete
  have hdp_AC : condEntropyRVReal (fun ω ↦ couplingUnionAC n ω k)
      (fun ω ↦ (fun (j : Fin k.val) ↦ couplingA n ω ⟨j.val, j.isLt.trans k.isLt⟩,
        fun (j : Fin k.val) ↦ couplingC n ω ⟨j.val, j.isLt.trans k.isLt⟩))
      (couplingMeasure ℱ) ≤
      condEntropyRVReal (fun ω ↦ couplingUnionAC n ω k)
        (fun ω (j : Fin k.val) ↦ couplingUnionAC n ω ⟨j.val, j.isLt.trans k.isLt⟩)
        (couplingMeasure ℱ) := by
    rw [hAC_comp]
    exact condEntropyRVReal_le_comp_right Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete
  have h1 := mul_le_mul_of_nonneg_left hdp_AB (sub_nonneg.2 hα₁)
  have h2 := mul_le_mul_of_nonneg_left hdp_AC hα₀
  rw [coupling_step_cond_gap_eq hℱ α k]
  linarith

/-- At coordinate `k = 0` (`hn : 0 < n`), the conditional entropy combination equals
`sawinGap α (couplingMeasure ℱ) (fun _ ↦ p₀) (fun _ ↦ p₀) (fun _ ↦ p₀) * Real.log 2` with
constant parameter `p₀ = ℱ.memberFreq ⟨0, hn⟩ / ℱ.card`. -/
theorem coupling_zero_step_eq {n : ℕ} (hn : 0 < n) {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ.Nonempty)
    (α : ℝ) :
    let k : Fin n := ⟨0, hn⟩
    let p₀ : ℝ := (memberFreq ℱ k : ℝ) / (ℱ.card : ℝ)
    sawinGap α (couplingMeasure ℱ) (fun _ ↦ p₀) (fun _ ↦ p₀) (fun _ ↦ p₀) * Real.log 2 =
      (1 - α) * condEntropyRVReal (fun ω ↦ couplingUnionAB n ω k)
        (fun ω (j : Fin k.val) ↦ couplingUnionAB n ω ⟨j.val, j.isLt.trans k.isLt⟩)
        (couplingMeasure ℱ) +
      α * condEntropyRVReal (fun ω ↦ couplingUnionAC n ω k)
        (fun ω (j : Fin k.val) ↦ couplingUnionAC n ω ⟨j.val, j.isLt.trans k.isLt⟩)
        (couplingMeasure ℱ) -
      condEntropyRVReal (fun ω ↦ couplingA n ω k)
        (fun ω (j : Fin k.val) ↦ couplingA n ω ⟨j.val, j.isLt.trans k.isLt⟩)
        (couplingMeasure ℱ) := by
  intro k p₀
  let P := couplingMeasure ℱ
  have hp_const : ∀ uv : (Fin k.val → Bool) × (Fin k.val → Bool), couplingProb ℱ k uv = p₀ := by
    rintro ⟨u, _⟩
    dsimp only [couplingProb, stepProb, p₀]
    have hcnt0 : prefCount ℱ k.val k.isLt.le u = ℱ.card := prefCount_zero ℱ u
    have hcnt1 : prefCount ℱ (k.val + 1) k.isLt (snocBool u true) = memberFreq ℱ k := by
      have hsum := sum_prefCount_snoc_true ℱ k.isLt
      have huniq : ∀ u' : Fin k.val → Bool, u' = u := fun u' ↦ by
        ext j; exact absurd j.isLt (Nat.not_lt_zero _)
      rw [Finset.sum_eq_single u (fun u' _ hne ↦ absurd (huniq u') hne)
        (fun h ↦ absurd (Finset.mem_univ _) h)] at hsum
      exact hsum
    simp [hcnt0, (Finset.card_pos.2 hℱ).ne', hcnt1]
  have hr_const : ∀ uv : (Fin k.val → Bool) × (Fin k.val → Bool), couplingProbR ℱ k uv = p₀ :=
    fun ⟨_, v⟩ ↦ hp_const (v, v)
  have hfeas := coupling_step_feasible hℱ k
  have hgap_const :
      sawinGap α P (fun _ ↦ p₀) (fun _ ↦ p₀) (fun _ ↦ p₀) =
        discreteSawinGap α (couplingWeight ℱ k) (couplingProb ℱ k) (couplingProbR ℱ k) := by
    rw [sawinGap_def, discreteSawinGap_def]
    simp_rw [hp_const, hr_const, ← Finset.sum_mul, ← Finset.mul_sum, hfeas.2.1, mul_one, one_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [hfeas.2.1, one_mul]
  have hsub_AB : (fun ω (j : Fin k.val) ↦
        couplingUnionAB n ω ⟨j.val, j.isLt.trans k.isLt⟩) = fun _ _ ↦ false := by
    ext ω j; exact absurd j.isLt (Nat.not_lt_zero _)
  have hsub_pairAB : (fun ω ↦
        (fun (j : Fin k.val) ↦ couplingA n ω ⟨j.val, j.isLt.trans k.isLt⟩,
          fun (j : Fin k.val) ↦ couplingB n ω ⟨j.val, j.isLt.trans k.isLt⟩)) =
      fun _ ↦ (fun _ ↦ false, fun _ ↦ false) := by
    funext ω
    exact Prod.ext (funext fun j ↦ absurd j.isLt (Nat.not_lt_zero _))
      (funext fun j ↦ absurd j.isLt (Nat.not_lt_zero _))
  have hsub_AC : (fun ω (j : Fin k.val) ↦
        couplingUnionAC n ω ⟨j.val, j.isLt.trans k.isLt⟩) = fun _ _ ↦ false := by
    ext ω j; exact absurd j.isLt (Nat.not_lt_zero _)
  have hsub_pairAC : (fun ω ↦
        (fun (j : Fin k.val) ↦ couplingA n ω ⟨j.val, j.isLt.trans k.isLt⟩,
          fun (j : Fin k.val) ↦ couplingC n ω ⟨j.val, j.isLt.trans k.isLt⟩)) =
      fun _ ↦ (fun _ ↦ false, fun _ ↦ false) := by
    funext ω
    exact Prod.ext (funext fun j ↦ absurd j.isLt (Nat.not_lt_zero _))
      (funext fun j ↦ absurd j.isLt (Nat.not_lt_zero _))
  have hEqAB : condEntropyRVReal (fun ω ↦ couplingUnionAB n ω k)
      (fun ω (j : Fin k.val) ↦ couplingUnionAB n ω ⟨j.val, j.isLt.trans k.isLt⟩) P =
      condEntropyRVReal (fun ω ↦ couplingUnionAB n ω k)
        (fun ω ↦ (fun (j : Fin k.val) ↦ couplingA n ω ⟨j.val, j.isLt.trans k.isLt⟩,
          fun (j : Fin k.val) ↦ couplingB n ω ⟨j.val, j.isLt.trans k.isLt⟩)) P := by
    rw [hsub_AB, hsub_pairAB, condEntropyRVReal_const_right _ Measurable.of_discrete.aemeasurable,
      condEntropyRVReal_const_right _ Measurable.of_discrete.aemeasurable]
  have hEqAC : condEntropyRVReal (fun ω ↦ couplingUnionAC n ω k)
      (fun ω (j : Fin k.val) ↦ couplingUnionAC n ω ⟨j.val, j.isLt.trans k.isLt⟩) P =
      condEntropyRVReal (fun ω ↦ couplingUnionAC n ω k)
        (fun ω ↦ (fun (j : Fin k.val) ↦ couplingA n ω ⟨j.val, j.isLt.trans k.isLt⟩,
          fun (j : Fin k.val) ↦ couplingC n ω ⟨j.val, j.isLt.trans k.isLt⟩)) P := by
    rw [hsub_AC, hsub_pairAC, condEntropyRVReal_const_right _ Measurable.of_discrete.aemeasurable,
      condEntropyRVReal_const_right _ Measurable.of_discrete.aemeasurable]
  rw [hgap_const, coupling_step_cond_gap_eq hℱ α k, hEqAB, hEqAC]

end CouplingAPI

end Papers.arxiv_2212_12500
