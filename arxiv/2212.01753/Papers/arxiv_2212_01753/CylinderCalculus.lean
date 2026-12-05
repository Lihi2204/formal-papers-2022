module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Bhasin, Sayar Karmakar, Moumanti
   Podder, Souvik Roy, "Ergodicity of a generalized probabilistic cellular automaton with
   parity-based neighbourhoods", arXiv:2212.01753, https://arxiv.org/abs/2212.01753. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01753.Basic
public import Papers.arxiv_2212_01753.Cylinders

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

/-!
# Cylinder Calculus and Pair-Block Transition Identities

Real-valued cylinder probabilities `cylProb`, marginal extension identities on `ℤ → EnvSymbol`,
the three-class pair partition `PairClass` (`00`, `⋆⋆`, `1⋆`) on `{0, ?, 1}²`, pair-block
cylinder probabilities `pairCylProb`, and a unified one-step transition formula expressing
`(Ê_{p,q} μ)(cyl i b)` as a finite sum over `PairClass` blocks.

## Main declarations

- `Papers.arxiv_2212_01753.cylProb`: real-valued cylinder probability `μ(cyl i b).toReal`.
- `Papers.arxiv_2212_01753.cylProb_extend_right`,
  `Papers.arxiv_2212_01753.cylProb_extend_left`: one-coordinate marginal decompositions on the
  right and left.
- `Papers.arxiv_2212_01753.PairClass`, `Papers.arxiv_2212_01753.PairClass.ofPair`,
  `Papers.arxiv_2212_01753.PairClass.rule`: partition of `{0, ?, 1}²` into `{(0,0)}`,
  `{0,?}² \ {(0,0)}`, and `{0,?,1}² \ {0,?}²` together with the constant local transition weights.
- `Papers.arxiv_2212_01753.pairCyl`, `Papers.arxiv_2212_01753.pairCylProb`: pair-block
  cylinder sets and probabilities.
- `Papers.arxiv_2212_01753.envPush_cylProb_eq_sum_pairClass`: unified transition formula for
  `cylProb (Ê_{p,q} μ) i b` over `PairClass` blocks.

## Source correspondence

- `mainTCS.tex` (`arXiv:2212.01753`, Section 4 and Section 4.1):
  - Block classes `\widehat{**}` and `\widehat{1*}`: `PairClass`, `pairCyl`, `pairCylProb`.
  - Repeated applications of Lemma 4.1 (`lemma:e_pq`) to pair blocks:
    `envPush_cylProb_eq_sum_pairClass`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2212_01753

/-! ### Real-Valued Cylinder Probabilities and Marginal Decompositions -/

section CylinderProbabilities

/-- Real-valued probability `((μ : Measure (ℤ → EnvSymbol)) (cyl i b)).toReal`. -/
noncomputable def cylProb (μ : ProbabilityMeasure (ℤ → EnvSymbol)) (i : ℤ) {k : ℕ}
    (b : Fin k → EnvSymbol) : ℝ :=
  ((μ : Measure (ℤ → EnvSymbol)) (cyl i b)).toReal

theorem cylProb_def (μ : ProbabilityMeasure (ℤ → EnvSymbol)) (i : ℤ) {k : ℕ}
    (b : Fin k → EnvSymbol) :
    cylProb μ i b = ((μ : Measure (ℤ → EnvSymbol)) (cyl i b)).toReal := by
  rfl

theorem cylProb_nonneg (μ : ProbabilityMeasure (ℤ → EnvSymbol)) (i : ℤ) {k : ℕ}
    (b : Fin k → EnvSymbol) : 0 ≤ cylProb μ i b :=
  ENNReal.toReal_nonneg

theorem cylProb_le_one (μ : ProbabilityMeasure (ℤ → EnvSymbol)) (i : ℤ) {k : ℕ}
    (b : Fin k → EnvSymbol) : cylProb μ i b ≤ 1 := by
  rw [cylProb_def]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top
    ((measure_mono (Set.subset_univ _)).trans_eq
      (measure_univ : (μ : Measure (ℤ → EnvSymbol)) Set.univ = 1))).trans_eq ENNReal.toReal_one

theorem cylProb_mono (μ : ProbabilityMeasure (ℤ → EnvSymbol)) {i₁ i₂ : ℤ} {k₁ k₂ : ℕ}
    {b₁ : Fin k₁ → EnvSymbol} {b₂ : Fin k₂ → EnvSymbol} (h : cyl i₁ b₁ ⊆ cyl i₂ b₂) :
    cylProb μ i₁ b₁ ≤ cylProb μ i₂ b₂ :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono h)

theorem cylProb_eq_zero_iff (μ : ProbabilityMeasure (ℤ → EnvSymbol)) (i : ℤ) {k : ℕ}
    (b : Fin k → EnvSymbol) :
    cylProb μ i b = 0 ↔ (μ : Measure (ℤ → EnvSymbol)) (cyl i b) = 0 := by
  rw [cylProb_def, ENNReal.toReal_eq_zero_iff]
  simp [measure_ne_top]

/-- Sum over `EnvSymbol` decomposes into the three constructors `.zero`, `.qmark`, `.one`. -/
theorem sum_envSymbol {M : Type*} [AddCommMonoid M] (f : EnvSymbol → M) :
    ∑ c : EnvSymbol, f c = f EnvSymbol.zero + f EnvSymbol.qmark + f EnvSymbol.one := by
  rw [Fintype.sum_equiv EnvSymbol.equivFin3 _ (fun i ↦ f (EnvSymbol.equivFin3.symm i))
    (fun _ ↦ by simp), Fin.sum_univ_three]
  simp only [EnvSymbol.equivFin3_symm_zero, EnvSymbol.equivFin3_symm_qmark,
    EnvSymbol.equivFin3_symm_one]

private lemma cyl_eq_iUnion_snoc (i : ℤ) {k : ℕ} (b : Fin k → EnvSymbol) :
    cyl i b = ⋃ c : EnvSymbol, cyl i (Fin.snoc b c) := by
  ext η
  simp only [Set.mem_iUnion, mem_cyl_iff]
  constructor
  · intro h
    refine ⟨η (i + (k : ℤ)), fun j ↦ ?_⟩
    rcases eq_or_ne j (Fin.last k) with rfl | hj
    · rw [Fin.snoc_last, Fin.val_last]
    · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 hj
      rw [Fin.snoc_castSucc, Fin.val_castSucc]
      exact h j'
  · rintro ⟨c, hc⟩ j
    have h1 := hc j.castSucc
    rw [Fin.snoc_castSucc, Fin.val_castSucc] at h1
    exact h1

private lemma pairwise_disjoint_cyl_snoc (i : ℤ) {k : ℕ} (b : Fin k → EnvSymbol) :
    Pairwise (Function.onFun Disjoint fun c : EnvSymbol ↦ cyl i (Fin.snoc b c)) := by
  intro c₁ c₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro η h1 h2
  have e1 := h1 (Fin.last k)
  have e2 := h2 (Fin.last k)
  rw [Fin.snoc_last] at e1 e2
  exact hne (e1.symm.trans e2)

/-- Right one-coordinate marginalization of `cylProb μ i b`. -/
theorem cylProb_extend_right (μ : ProbabilityMeasure (ℤ → EnvSymbol)) (i : ℤ) {k : ℕ}
    (b : Fin k → EnvSymbol) :
    cylProb μ i b = cylProb μ i (Fin.snoc b EnvSymbol.zero) +
      cylProb μ i (Fin.snoc b EnvSymbol.qmark) +
      cylProb μ i (Fin.snoc b EnvSymbol.one) := by
  rw [cylProb_def, cyl_eq_iUnion_snoc,
    measure_iUnion (pairwise_disjoint_cyl_snoc i b) (fun c ↦ measurableSet_cyl i _),
    tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), sum_envSymbol]
  rfl

private lemma cyl_eq_iUnion_cons (i : ℤ) {k : ℕ} (b : Fin k → EnvSymbol) :
    cyl i b = ⋃ c : EnvSymbol, cyl (i - 1) (Fin.cons c b) := by
  ext η
  simp only [Set.mem_iUnion, mem_cyl_iff]
  constructor
  · intro h
    refine ⟨η (i - 1), fun j ↦ ?_⟩
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · simp [Fin.cons_zero]
    · rw [Fin.cons_succ, Fin.val_succ]
      simpa only [show i - 1 + ((j'.1 + 1 : ℕ) : ℤ) = i + (j'.1 : ℤ) by push_cast; ring]
        using h j'
  · rintro ⟨c, hc⟩ j
    have h1 := hc j.succ
    rw [Fin.cons_succ, Fin.val_succ] at h1
    simpa only [show i - 1 + ((j.1 + 1 : ℕ) : ℤ) = i + (j.1 : ℤ) by push_cast; ring] using h1

private lemma pairwise_disjoint_cyl_cons (i : ℤ) {k : ℕ} (b : Fin k → EnvSymbol) :
    Pairwise (Function.onFun Disjoint fun c : EnvSymbol ↦ cyl (i - 1) (Fin.cons c b)) := by
  intro c₁ c₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro η h1 h2
  have e1 := h1 0
  have e2 := h2 0
  rw [Fin.cons_zero] at e1 e2
  exact hne (e1.symm.trans e2)

/-- Left one-coordinate marginalization of `cylProb μ i b`. -/
theorem cylProb_extend_left (μ : ProbabilityMeasure (ℤ → EnvSymbol)) (i : ℤ) {k : ℕ}
    (b : Fin k → EnvSymbol) :
    cylProb μ i b = cylProb μ (i - 1) (Fin.cons EnvSymbol.zero b) +
      cylProb μ (i - 1) (Fin.cons EnvSymbol.qmark b) +
      cylProb μ (i - 1) (Fin.cons EnvSymbol.one b) := by
  rw [cylProb_def, cyl_eq_iUnion_cons,
    measure_iUnion (pairwise_disjoint_cyl_cons i b) (fun c ↦ measurableSet_cyl _ _),
    tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), sum_envSymbol]
  rfl

theorem IsSymmetricEnvMeasure.cylProb_shift_two {μ : ProbabilityMeasure (ℤ → EnvSymbol)}
    (hμ : IsSymmetricEnvMeasure μ) (i : ℤ) {k : ℕ} (b : Fin k → EnvSymbol) :
    cylProb μ (i + 2) b = cylProb μ i b := by
  simp only [cylProb_def, ← hμ.shift_two i k b]

theorem IsSymmetricEnvMeasure.cylProb_shift_two_neg {μ : ProbabilityMeasure (ℤ → EnvSymbol)}
    (hμ : IsSymmetricEnvMeasure μ) (i : ℤ) {k : ℕ} (b : Fin k → EnvSymbol) :
    cylProb μ (i - 2) b = cylProb μ i b := by
  have h := hμ.cylProb_shift_two (i - 2) b
  rw [show i - 2 + 2 = i by ring] at h
  exact h.symm

theorem IsSymmetricEnvMeasure.cylProb_rev_even {μ : ProbabilityMeasure (ℤ → EnvSymbol)}
    (hμ : IsSymmetricEnvMeasure μ) (i : ℤ) {k : ℕ} (b : Fin (2 * k) → EnvSymbol) :
    cylProb μ i (revEvenBlock b) = cylProb μ i b := by
  simp only [cylProb_def, ← hμ.rev_even i k b]

theorem IsSymmetricEnvMeasure.cylProb_rev_odd {μ : ProbabilityMeasure (ℤ → EnvSymbol)}
    (hμ : IsSymmetricEnvMeasure μ) (i : ℤ) {k : ℕ} (b : Fin (2 * k + 1) → EnvSymbol) :
    cylProb μ (i + 1) (revOddBlock b) = cylProb μ i b := by
  simp only [cylProb_def, ← hμ.rev_odd i k b]

theorem IsSymmetricEnvMeasure.cylProb_swap_adj {μ : ProbabilityMeasure (ℤ → EnvSymbol)}
    (hμ : IsSymmetricEnvMeasure μ) (i : ℤ) {k : ℕ} (j : ℕ) (hj : j + 1 < k)
    (hij : Even (i + (j + 1 : ℤ))) (b : Fin k → EnvSymbol) :
    cylProb μ i (b ∘ Equiv.swap ⟨j, by omega⟩ ⟨j + 1, hj⟩) = cylProb μ i b := by
  simp only [cylProb_def, ← hμ.swap_adj i k j hj hij b]

end CylinderProbabilities

/-! ### Pair-Class Partition `00`, `⋆⋆`, `1⋆` and Block Probabilities -/

section PairClassSection

/-- Three-class partition of `{0, ?, 1}²`:
- `zeroZero`: `{(0, 0)}`
- `starStar`: `{0, ?}² \ {(0, 0)}` (`\widehat{**}`)
- `oneStar`: `{0, ?, 1}² \ {0, ?}²` (`\widehat{1*}`). -/
inductive PairClass : Type
  | zeroZero : PairClass
  | starStar : PairClass
  | oneStar : PairClass
  deriving DecidableEq, Repr

namespace PairClass

/-- Equivalence between `PairClass` and `Fin 3`. -/
def equivFin3 : PairClass ≃ Fin 3 where
  toFun
    | zeroZero => 0
    | starStar => 1
    | oneStar => 2
  invFun
    | ⟨0, _⟩ => zeroZero
    | ⟨1, _⟩ => starStar
    | ⟨2, _⟩ => oneStar
  left_inv c := by cases c <;> rfl
  right_inv i := by fin_cases i <;> rfl

@[simp]
theorem equivFin3_symm_zero : equivFin3.symm 0 = zeroZero := by rfl

@[simp]
theorem equivFin3_symm_one : equivFin3.symm 1 = starStar := by rfl

@[simp]
theorem equivFin3_symm_two : equivFin3.symm 2 = oneStar := by rfl

instance : Fintype PairClass := Fintype.ofEquiv (Fin 3) equivFin3.symm

theorem sum_univ {M : Type*} [AddCommMonoid M] (f : PairClass → M) :
    ∑ c : PairClass, f c = f zeroZero + f starStar + f oneStar := by
  rw [Fintype.sum_equiv equivFin3 _ (fun i ↦ f (equivFin3.symm i)) (fun _ ↦ by simp),
    Fin.sum_univ_three]
  simp only [equivFin3_symm_zero, equivFin3_symm_one, equivFin3_symm_two]

/-- Classify a symbol pair `(x, y) ∈ {0, ?, 1}²` into `00`, `⋆⋆`, or `1⋆`. -/
def ofPair (x y : EnvSymbol) : PairClass :=
  match x, y with
  | EnvSymbol.zero, EnvSymbol.zero => zeroZero
  | EnvSymbol.one, _ => oneStar
  | _, EnvSymbol.one => oneStar
  | _, _ => starStar

theorem ofPair_def (x y : EnvSymbol) :
    ofPair x y = match x, y with
      | EnvSymbol.zero, EnvSymbol.zero => zeroZero
      | EnvSymbol.one, _ => oneStar
      | _, EnvSymbol.one => oneStar
      | _, _ => starStar := by
  rfl

/-- Local transition weight `(w : PairClass).rule p q b` matching `envRule` on every pair in the
class `w`. -/
def rule (p q : ℝ) (c : PairClass) (b : EnvSymbol) : ℝ :=
  match c, b with
  | zeroZero, EnvSymbol.zero => p
  | zeroZero, EnvSymbol.qmark => 0
  | zeroZero, EnvSymbol.one => 1 - p
  | starStar, EnvSymbol.zero => p
  | starStar, EnvSymbol.qmark => 1 - p - q
  | starStar, EnvSymbol.one => q
  | oneStar, EnvSymbol.zero => 1 - q
  | oneStar, EnvSymbol.qmark => 0
  | oneStar, EnvSymbol.one => q

theorem rule_def (p q : ℝ) (c : PairClass) (b : EnvSymbol) :
    rule p q c b = match c, b with
      | zeroZero, EnvSymbol.zero => p
      | zeroZero, EnvSymbol.qmark => 0
      | zeroZero, EnvSymbol.one => 1 - p
      | starStar, EnvSymbol.zero => p
      | starStar, EnvSymbol.qmark => 1 - p - q
      | starStar, EnvSymbol.one => q
      | oneStar, EnvSymbol.zero => 1 - q
      | oneStar, EnvSymbol.qmark => 0
      | oneStar, EnvSymbol.one => q := by
  rfl

@[simp]
theorem rule_zeroZero_zero (p q : ℝ) : rule p q zeroZero EnvSymbol.zero = p := by rfl

@[simp]
theorem rule_zeroZero_qmark (p q : ℝ) : rule p q zeroZero EnvSymbol.qmark = 0 := by rfl

@[simp]
theorem rule_zeroZero_one (p q : ℝ) : rule p q zeroZero EnvSymbol.one = 1 - p := by rfl

@[simp]
theorem rule_starStar_zero (p q : ℝ) : rule p q starStar EnvSymbol.zero = p := by rfl

@[simp]
theorem rule_starStar_qmark (p q : ℝ) : rule p q starStar EnvSymbol.qmark = 1 - p - q := by rfl

@[simp]
theorem rule_starStar_one (p q : ℝ) : rule p q starStar EnvSymbol.one = q := by rfl

@[simp]
theorem rule_oneStar_zero (p q : ℝ) : rule p q oneStar EnvSymbol.zero = 1 - q := by rfl

@[simp]
theorem rule_oneStar_qmark (p q : ℝ) : rule p q oneStar EnvSymbol.qmark = 0 := by rfl

@[simp]
theorem rule_oneStar_one (p q : ℝ) : rule p q oneStar EnvSymbol.one = q := by rfl

theorem envRule_eq_pairClass_rule (p q : ℝ) (a₀ a₁ b : EnvSymbol) :
    envRule p q a₀ a₁ b = (ofPair a₀ a₁).rule p q b := by
  cases a₀ <;> cases a₁ <;> cases b <;> simp [ofPair_def, rule_def, envRule_def]

end PairClass

/-- Cylinder event of `m` consecutive pair classes `w : Fin m → PairClass` starting at `i`. -/
def pairCyl (i : ℤ) {m : ℕ} (w : Fin m → PairClass) : Set (ℤ → EnvSymbol) :=
  {η | ∀ t : Fin m, PairClass.ofPair (η (i + 2 * t.1)) (η (i + 2 * t.1 + 1)) = w t}

theorem mem_pairCyl_iff {i : ℤ} {m : ℕ} {w : Fin m → PairClass} {η : ℤ → EnvSymbol} :
    η ∈ pairCyl i w ↔
      ∀ t : Fin m, PairClass.ofPair (η (i + 2 * t.1)) (η (i + 2 * t.1 + 1)) = w t := by
  rfl

/-- Classifier mapping a length-`2 * m` block of `EnvSymbol`s to its length-`m` `PairClass`
word. -/
def blockPairClass {m : ℕ} (a : Fin (2 * m) → EnvSymbol) : Fin m → PairClass :=
  fun t ↦ PairClass.ofPair (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩)

@[simp]
theorem blockPairClass_apply {m : ℕ} (a : Fin (2 * m) → EnvSymbol) (t : Fin m) :
    blockPairClass a t = PairClass.ofPair (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩) := by
  rfl

theorem pairCyl_eq_biUnion_cyl (i : ℤ) {m : ℕ} (w : Fin m → PairClass) :
    pairCyl i w =
      ⋃ a ∈ (Finset.univ.filter fun a : Fin (2 * m) → EnvSymbol ↦ blockPairClass a = w),
        cyl i a := by
  ext η
  simp only [mem_pairCyl_iff, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_cyl_iff]
  constructor
  · intro h
    refine ⟨fun j ↦ η (i + j.1), funext fun t ↦ ?_, fun _ ↦ rfl⟩
    dsimp [blockPairClass]
    rw [← add_assoc]
    exact h t
  · rintro ⟨a, rfl, ha⟩ t
    have h1 := ha ⟨2 * t.1, by omega⟩
    have h2 := ha ⟨2 * t.1 + 1, by omega⟩
    rw [show i + ((2 * t.1 : ℕ) : ℤ) = i + 2 * (t.1 : ℤ) by push_cast; ring] at h1
    rw [show i + ((2 * t.1 + 1 : ℕ) : ℤ) = i + 2 * (t.1 : ℤ) + 1 by push_cast; ring] at h2
    rw [h1, h2]
    rfl

theorem measurableSet_pairCyl (i : ℤ) {m : ℕ} (w : Fin m → PairClass) :
    MeasurableSet (pairCyl i w) := by
  rw [pairCyl_eq_biUnion_cyl]
  exact Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_cyl i _

/-- Real-valued probability `((μ : Measure (ℤ → EnvSymbol)) (pairCyl i w)).toReal`. -/
noncomputable def pairCylProb (μ : ProbabilityMeasure (ℤ → EnvSymbol)) (i : ℤ) {m : ℕ}
    (w : Fin m → PairClass) : ℝ :=
  ((μ : Measure (ℤ → EnvSymbol)) (pairCyl i w)).toReal

theorem pairCylProb_def (μ : ProbabilityMeasure (ℤ → EnvSymbol)) (i : ℤ) {m : ℕ}
    (w : Fin m → PairClass) :
    pairCylProb μ i w = ((μ : Measure (ℤ → EnvSymbol)) (pairCyl i w)).toReal := by
  rfl

theorem pairCylProb_nonneg (μ : ProbabilityMeasure (ℤ → EnvSymbol)) (i : ℤ) {m : ℕ}
    (w : Fin m → PairClass) : 0 ≤ pairCylProb μ i w :=
  ENNReal.toReal_nonneg

private lemma pairwiseDisjoint_cyl_fixed (i : ℤ) (k : ℕ) :
    ((Finset.univ : Finset (Fin k → EnvSymbol)) : Set (Fin k → EnvSymbol)).PairwiseDisjoint
      (cyl i) := by
  intro a₁ _ a₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro η h1 h2
  exact hne (funext fun j ↦ (h1 j).symm.trans (h2 j))

theorem pairCylProb_eq_sum_cylProb (μ : ProbabilityMeasure (ℤ → EnvSymbol)) (i : ℤ) {m : ℕ}
    (w : Fin m → PairClass) :
    pairCylProb μ i w =
      ∑ a ∈ Finset.univ.filter (fun a : Fin (2 * m) → EnvSymbol ↦ blockPairClass a = w),
        cylProb μ i a := by
  rw [pairCylProb_def, pairCyl_eq_biUnion_cyl,
    measure_biUnion_finset ((pairwiseDisjoint_cyl_fixed i (2 * m)).subset (Finset.subset_univ _))
      (fun _ _ ↦ measurableSet_cyl i _),
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  rfl

theorem IsSymmetricEnvMeasure.pairCylProb_shift_two {μ : ProbabilityMeasure (ℤ → EnvSymbol)}
    (hμ : IsSymmetricEnvMeasure μ) (i : ℤ) {m : ℕ} (w : Fin m → PairClass) :
    pairCylProb μ (i + 2) w = pairCylProb μ i w := by
  simp only [pairCylProb_eq_sum_cylProb]
  exact Finset.sum_congr rfl fun a _ ↦ hμ.cylProb_shift_two i a

theorem IsSymmetricEnvMeasure.pairCylProb_shift_two_nat {μ : ProbabilityMeasure (ℤ → EnvSymbol)}
    (hμ : IsSymmetricEnvMeasure μ) (i : ℤ) (n : ℕ) {m : ℕ} (w : Fin m → PairClass) :
    pairCylProb μ (i + 2 * (n : ℤ)) w = pairCylProb μ i w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show i + 2 * ((n + 1 : ℕ) : ℤ) = (i + 2 * (n : ℤ)) + 2 by push_cast; ring,
      hμ.pairCylProb_shift_two, ih]

private lemma pairCyl_eq_iUnion_snoc (i : ℤ) {m : ℕ} (w : Fin m → PairClass) :
    pairCyl i w = ⋃ c : PairClass, pairCyl i (Fin.snoc w c) := by
  ext η
  simp only [Set.mem_iUnion, mem_pairCyl_iff]
  constructor
  · intro h
    refine ⟨PairClass.ofPair (η (i + 2 * (m : ℤ))) (η (i + 2 * (m : ℤ) + 1)), fun t ↦ ?_⟩
    rcases eq_or_ne t (Fin.last m) with rfl | ht
    · rw [Fin.snoc_last, Fin.val_last]
    · obtain ⟨t', rfl⟩ := Fin.exists_castSucc_eq.2 ht
      rw [Fin.snoc_castSucc, Fin.val_castSucc]
      exact h t'
  · rintro ⟨c, hc⟩ t
    have h1 := hc t.castSucc
    rw [Fin.snoc_castSucc, Fin.val_castSucc] at h1
    exact h1

private lemma pairwise_disjoint_pairCyl_snoc (i : ℤ) {m : ℕ} (w : Fin m → PairClass) :
    Pairwise (Function.onFun Disjoint fun c : PairClass ↦ pairCyl i (Fin.snoc w c)) := by
  intro c₁ c₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro η h1 h2
  have e1 := h1 (Fin.last m)
  have e2 := h2 (Fin.last m)
  rw [Fin.snoc_last] at e1 e2
  exact hne (e1.symm.trans e2)

/-- Right pair-block marginalization of `pairCylProb`. -/
theorem pairCylProb_extend_right (μ : ProbabilityMeasure (ℤ → EnvSymbol)) (i : ℤ) {m : ℕ}
    (w : Fin m → PairClass) :
    pairCylProb μ i w = pairCylProb μ i (Fin.snoc w PairClass.zeroZero) +
      pairCylProb μ i (Fin.snoc w PairClass.starStar) +
      pairCylProb μ i (Fin.snoc w PairClass.oneStar) := by
  rw [pairCylProb_def, pairCyl_eq_iUnion_snoc,
    measure_iUnion (pairwise_disjoint_pairCyl_snoc i w) (fun c ↦ measurableSet_pairCyl i _),
    tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), PairClass.sum_univ]
  rfl

private lemma pairCyl_eq_iUnion_cons (i : ℤ) {m : ℕ} (w : Fin m → PairClass) :
    pairCyl i w = ⋃ c : PairClass, pairCyl (i - 2) (Fin.cons c w) := by
  ext η
  simp only [Set.mem_iUnion, mem_pairCyl_iff]
  constructor
  · intro h
    refine ⟨PairClass.ofPair (η (i - 2)) (η (i - 2 + 1)), fun t ↦ ?_⟩
    rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨t', rfl⟩
    · simp [Fin.cons_zero]
    · rw [Fin.cons_succ, Fin.val_succ]
      have e1 : i - 2 + 2 * ((t'.1 + 1 : ℕ) : ℤ) = i + 2 * (t'.1 : ℤ) := by push_cast; ring
      rw [e1]
      exact h t'
  · rintro ⟨c, hc⟩ t
    have h1 := hc t.succ
    rw [Fin.cons_succ, Fin.val_succ] at h1
    have e1 : i - 2 + 2 * ((t.1 + 1 : ℕ) : ℤ) = i + 2 * (t.1 : ℤ) := by push_cast; ring
    rwa [e1] at h1

private lemma pairwise_disjoint_pairCyl_cons (i : ℤ) {m : ℕ} (w : Fin m → PairClass) :
    Pairwise (Function.onFun Disjoint fun c : PairClass ↦ pairCyl (i - 2) (Fin.cons c w)) := by
  intro c₁ c₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro η h1 h2
  have e1 := h1 0
  have e2 := h2 0
  rw [Fin.cons_zero] at e1 e2
  exact hne (e1.symm.trans e2)

/-- Left pair-block marginalization of `pairCylProb` (at `i - 2`). -/
theorem pairCylProb_extend_left (μ : ProbabilityMeasure (ℤ → EnvSymbol)) (i : ℤ) {m : ℕ}
    (w : Fin m → PairClass) :
    pairCylProb μ i w = pairCylProb μ (i - 2) (Fin.cons PairClass.zeroZero w) +
      pairCylProb μ (i - 2) (Fin.cons PairClass.starStar w) +
      pairCylProb μ (i - 2) (Fin.cons PairClass.oneStar w) := by
  rw [pairCylProb_def, pairCyl_eq_iUnion_cons,
    measure_iUnion (pairwise_disjoint_pairCyl_cons i w) (fun c ↦ measurableSet_pairCyl _ _),
    tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), PairClass.sum_univ]
  rfl

/-- Left pair-block marginalization at the same index `i` for shift-2 invariant measures. -/
theorem IsSymmetricEnvMeasure.pairCylProb_extend_left_self
    {μ : ProbabilityMeasure (ℤ → EnvSymbol)} (hμ : IsSymmetricEnvMeasure μ) (i : ℤ) {m : ℕ}
    (w : Fin m → PairClass) :
    pairCylProb μ i w = pairCylProb μ i (Fin.cons PairClass.zeroZero w) +
      pairCylProb μ i (Fin.cons PairClass.starStar w) +
      pairCylProb μ i (Fin.cons PairClass.oneStar w) := by
  have h := pairCylProb_extend_left μ (i + 2) w
  rw [hμ.pairCylProb_shift_two i w] at h
  simpa only [show i + 2 - 2 = i by ring] using h

/-- Fundamental lower bound on `μ(⋆⋆)_0` in terms of four disjoint `3`-pair cylinder events. -/
theorem IsSymmetricEnvMeasure.pairCylProb_starStar_ge
    {μ : ProbabilityMeasure (ℤ → EnvSymbol)} (hμ : IsSymmetricEnvMeasure μ) :
    pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.starStar] +
      pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.zeroZero] +
      pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.oneStar] +
      pairCylProb μ 0 ![PairClass.zeroZero, PairClass.oneStar, PairClass.starStar] ≤
      pairCylProb μ 0 ![PairClass.starStar] := by
  have h1 : pairCylProb μ 0 ![PairClass.starStar] =
      pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar] +
      pairCylProb μ 0 ![PairClass.starStar, PairClass.starStar] +
      pairCylProb μ 0 ![PairClass.oneStar, PairClass.starStar] := by
    have he := hμ.pairCylProb_extend_left_self 0 ![PairClass.starStar]
    simpa only [show (Fin.cons PairClass.zeroZero ![PairClass.starStar]) =
        ![PairClass.zeroZero, PairClass.starStar] from by ext t; fin_cases t <;> rfl,
      show (Fin.cons PairClass.starStar ![PairClass.starStar]) =
        ![PairClass.starStar, PairClass.starStar] from by ext t; fin_cases t <;> rfl,
      show (Fin.cons PairClass.oneStar ![PairClass.starStar]) =
        ![PairClass.oneStar, PairClass.starStar] from by ext t; fin_cases t <;> rfl] using he
  have h2 : pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar] =
      pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.zeroZero] +
      pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.starStar] +
      pairCylProb μ 0 ![PairClass.zeroZero, PairClass.starStar, PairClass.oneStar] := by
    have he := pairCylProb_extend_right μ 0 ![PairClass.zeroZero, PairClass.starStar]
    simpa only [show (Fin.snoc ![PairClass.zeroZero, PairClass.starStar] PairClass.zeroZero) =
        ![PairClass.zeroZero, PairClass.starStar, PairClass.zeroZero] from by
          ext t; fin_cases t <;> rfl,
      show (Fin.snoc ![PairClass.zeroZero, PairClass.starStar] PairClass.starStar) =
        ![PairClass.zeroZero, PairClass.starStar, PairClass.starStar] from by
          ext t; fin_cases t <;> rfl,
      show (Fin.snoc ![PairClass.zeroZero, PairClass.starStar] PairClass.oneStar) =
        ![PairClass.zeroZero, PairClass.starStar, PairClass.oneStar] from by
          ext t; fin_cases t <;> rfl] using he
  have h3 : pairCylProb μ 0 ![PairClass.oneStar, PairClass.starStar] =
      pairCylProb μ 0 ![PairClass.zeroZero, PairClass.oneStar, PairClass.starStar] +
      pairCylProb μ 0 ![PairClass.starStar, PairClass.oneStar, PairClass.starStar] +
      pairCylProb μ 0 ![PairClass.oneStar, PairClass.oneStar, PairClass.starStar] := by
    have he := hμ.pairCylProb_extend_left_self 0 ![PairClass.oneStar, PairClass.starStar]
    simpa only [show (Fin.cons PairClass.zeroZero ![PairClass.oneStar, PairClass.starStar]) =
        ![PairClass.zeroZero, PairClass.oneStar, PairClass.starStar] from by
          ext t; fin_cases t <;> rfl,
      show (Fin.cons PairClass.starStar ![PairClass.oneStar, PairClass.starStar]) =
        ![PairClass.starStar, PairClass.oneStar, PairClass.starStar] from by
          ext t; fin_cases t <;> rfl,
      show (Fin.cons PairClass.oneStar ![PairClass.oneStar, PairClass.starStar]) =
        ![PairClass.oneStar, PairClass.oneStar, PairClass.starStar] from by
          ext t; fin_cases t <;> rfl] using he
  have hn1 := pairCylProb_nonneg μ 0 ![PairClass.starStar, PairClass.starStar]
  have hn2 := pairCylProb_nonneg μ 0 ![PairClass.starStar, PairClass.oneStar, PairClass.starStar]
  have hn3 := pairCylProb_nonneg μ 0 ![PairClass.oneStar, PairClass.oneStar, PairClass.starStar]
  linarith

end PairClassSection

/-! ### Unified One-Step Cylinder Transition Over `PairClass` -/

section PairClassTransition

private def finPairClassEquiv1 : (Fin 1 → PairClass) ≃ PairClass where
  toFun w := w 0
  invFun c := ![c]
  left_inv w := by ext t; fin_cases t; rfl
  right_inv _ := rfl

private def finPairClassEquiv2 : (Fin 2 → PairClass) ≃ PairClass × PairClass where
  toFun w := (w 0, w 1)
  invFun c := ![c.1, c.2]
  left_inv w := by ext t; fin_cases t <;> rfl
  right_inv _ := rfl

private def finPairClassEquiv3 : (Fin 3 → PairClass) ≃ PairClass × PairClass × PairClass where
  toFun w := (w 0, w 1, w 2)
  invFun c := ![c.1, c.2.1, c.2.2]
  left_inv w := by ext t; fin_cases t <;> rfl
  right_inv _ := rfl

theorem sum_pairClass_fin1 {M : Type*} [AddCommMonoid M] (f : (Fin 1 → PairClass) → M) :
    ∑ w : Fin 1 → PairClass, f w =
      f ![PairClass.zeroZero] + f ![PairClass.starStar] + f ![PairClass.oneStar] := by
  rw [Fintype.sum_equiv finPairClassEquiv1 _ (fun c ↦ f ![c])
    (fun w ↦ congrArg f (by ext t; fin_cases t; rfl)), PairClass.sum_univ]

theorem sum_pairClass_fin2 {M : Type*} [AddCommMonoid M] (f : (Fin 2 → PairClass) → M) :
    ∑ w : Fin 2 → PairClass, f w =
      ∑ c₀ : PairClass, ∑ c₁ : PairClass, f ![c₀, c₁] := by
  rw [Fintype.sum_equiv finPairClassEquiv2 _ (fun p ↦ f ![p.1, p.2])
    (fun w ↦ congrArg f (by ext t; fin_cases t <;> rfl)), Fintype.sum_prod_type]

theorem sum_pairClass_fin3 {M : Type*} [AddCommMonoid M] (f : (Fin 3 → PairClass) → M) :
    ∑ w : Fin 3 → PairClass, f w =
      ∑ c₀ : PairClass, ∑ c₁ : PairClass, ∑ c₂ : PairClass, f ![c₀, c₁, c₂] := by
  rw [Fintype.sum_equiv finPairClassEquiv3 _ (fun p ↦ f ![p.1, p.2.1, p.2.2])
    (fun w ↦ congrArg f (by ext t; fin_cases t <;> rfl)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c₀ _ ↦ Fintype.sum_prod_type _

/-- Unified one-step transition formula expressing `cylProb (Ê_{p,q} μ) i b` as a sum over
`m`-block `PairClass` words starting at `i₀`. -/
theorem envPush_cylProb_eq_sum_pairClass {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (μ : ProbabilityMeasure (ℤ → EnvSymbol)) (i : ℤ) {k : ℕ} (b : Fin k → EnvSymbol)
    (i₀ : ℤ) (m : ℕ) (idx : Fin k → Fin m)
    (hcov : ∀ j : Fin k, nbrPair (i + j.1) = (i₀ + 2 * (idx j).1, i₀ + 2 * (idx j).1 + 1)) :
    cylProb (kernelPush (envKernel p q hp hq hpq) μ) i b =
      ∑ w : Fin m → PairClass,
        (∏ j : Fin k, (w (idx j)).rule p q (b j)) * pairCylProb μ i₀ w := by
  classical
  let idx₁ : Fin k → Fin (2 * m) := fun j ↦ ⟨2 * (idx j).1, by omega⟩
  let idx₂ : Fin k → Fin (2 * m) := fun j ↦ ⟨2 * (idx j).1 + 1, by omega⟩
  have hidx₁ : ∀ j : Fin k, i₀ + (idx₁ j).1 = (nbrPair (i + j.1)).1 := fun j ↦ by
    rw [hcov j]; dsimp [idx₁]
  have hidx₂ : ∀ j : Fin k, i₀ + (idx₂ j).1 = (nbrPair (i + j.1)).2 := fun j ↦ by
    rw [hcov j]; dsimp [idx₂]; ring
  rw [cylProb_def, envPush_cyl_eq_sum_idx hp hq hpq μ i b i₀ (2 * m) idx₁ idx₂ hidx₁ hidx₂]
  have hrewrite : ∀ a : Fin (2 * m) → EnvSymbol,
      (∏ j : Fin k, envRule p q (a (idx₁ j)) (a (idx₂ j)) (b j)) *
          ((μ : Measure (ℤ → EnvSymbol)) (cyl i₀ a)).toReal =
        (∏ j : Fin k, (blockPairClass a (idx j)).rule p q (b j)) * cylProb μ i₀ a := by
    intro a
    rw [cylProb_def]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact PairClass.envRule_eq_pairClass_rule p q (a (idx₁ j)) (a (idx₂ j)) (b j)
  simp_rw [hrewrite]
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin (2 * m) → EnvSymbol)) blockPairClass]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hcongr : ∀ a ∈ Finset.univ.filter (fun a ↦ blockPairClass a = w),
      (∏ j : Fin k, (blockPairClass a (idx j)).rule p q (b j)) * cylProb μ i₀ a =
        (∏ j : Fin k, (w (idx j)).rule p q (b j)) * cylProb μ i₀ a := by
    intro a ha
    rw [(Finset.mem_filter.1 ha).2]
  rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, pairCylProb_eq_sum_cylProb]

private lemma IsSymmetricEnvMeasure.pairCylProb_shift_two_zero
    {μ : ProbabilityMeasure (ℤ → EnvSymbol)} (hμ : IsSymmetricEnvMeasure μ) {m : ℕ}
    (w : Fin m → PairClass) :
    pairCylProb μ 2 w = pairCylProb μ 0 w := by
  simpa using hμ.pairCylProb_shift_two 0 w

private lemma nbrPair_three : nbrPair 3 = (4, 5) := by
  rw [nbrPair_odd (by decide)]; norm_num

private lemma nbrPair_four : nbrPair 4 = (4, 5) := by
  rw [nbrPair_even (by decide)]; norm_num

private lemma nbrPair_five : nbrPair 5 = (6, 7) := by
  rw [nbrPair_odd (by decide)]; norm_num

/-- One-step transition at `i = 0`, length `1`, in terms of `PairClass` blocks at `0`. -/
theorem envPush_cylProb_even1 {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (μ : ProbabilityMeasure (ℤ → EnvSymbol)) (b₀ : EnvSymbol) :
    cylProb (kernelPush (envKernel p q hp hq hpq) μ) 0 ![b₀] =
      PairClass.zeroZero.rule p q b₀ * pairCylProb μ 0 ![PairClass.zeroZero] +
      PairClass.starStar.rule p q b₀ * pairCylProb μ 0 ![PairClass.starStar] +
      PairClass.oneStar.rule p q b₀ * pairCylProb μ 0 ![PairClass.oneStar] := by
  rw [envPush_cylProb_eq_sum_pairClass hp hq hpq μ 0 ![b₀] 0 1 (fun _ ↦ 0)
    (fun j ↦ by fin_cases j; simp), sum_pairClass_fin1]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.prod_singleton,
    Matrix.cons_val_zero]

/-- One-step transition at `i = 1`, length `2`, in terms of `PairClass` blocks at `0` for
shift-2 invariant measures. -/
theorem IsSymmetricEnvMeasure.envPush_cylProb_odd2 {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) {μ : ProbabilityMeasure (ℤ → EnvSymbol)} (hμ : IsSymmetricEnvMeasure μ)
    (b₀ b₁ : EnvSymbol) :
    cylProb (kernelPush (envKernel p q hp hq hpq) μ) 1 ![b₀, b₁] =
      PairClass.zeroZero.rule p q b₀ * PairClass.zeroZero.rule p q b₁ *
        pairCylProb μ 0 ![PairClass.zeroZero] +
      PairClass.starStar.rule p q b₀ * PairClass.starStar.rule p q b₁ *
        pairCylProb μ 0 ![PairClass.starStar] +
      PairClass.oneStar.rule p q b₀ * PairClass.oneStar.rule p q b₁ *
        pairCylProb μ 0 ![PairClass.oneStar] := by
  rw [envPush_cylProb_eq_sum_pairClass hp hq hpq μ 1 ![b₀, b₁] 2 1 (fun _ ↦ 0)
    (fun j ↦ by fin_cases j <;> simp), sum_pairClass_fin1]
  simp only [Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, hμ.pairCylProb_shift_two_zero]

/-- One-step transition at `i = 0`, length `3`, in terms of `PairClass` blocks at `0`. -/
theorem envPush_cylProb_even3 {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (μ : ProbabilityMeasure (ℤ → EnvSymbol)) (b₀ b₁ b₂ : EnvSymbol) :
    cylProb (kernelPush (envKernel p q hp hq hpq) μ) 0 ![b₀, b₁, b₂] =
      ∑ c₀ : PairClass, ∑ c₁ : PairClass,
        c₀.rule p q b₀ * c₁.rule p q b₁ * c₁.rule p q b₂ * pairCylProb μ 0 ![c₀, c₁] := by
  rw [envPush_cylProb_eq_sum_pairClass hp hq hpq μ 0 ![b₀, b₁, b₂] 0 2 ![0, 1, 1]
    (fun j ↦ by fin_cases j <;> simp), sum_pairClass_fin2]
  refine Finset.sum_congr rfl fun c₀ _ ↦ Finset.sum_congr rfl fun c₁ _ ↦ ?_
  rw [Fin.prod_univ_three]
  rfl

/-- One-step transition at `i = 0`, length `4`, in terms of `3`-block `PairClass` words at `0`. -/
theorem envPush_cylProb_even4 {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (μ : ProbabilityMeasure (ℤ → EnvSymbol)) (b₀ b₁ b₂ b₃ : EnvSymbol) :
    cylProb (kernelPush (envKernel p q hp hq hpq) μ) 0 ![b₀, b₁, b₂, b₃] =
      ∑ c₀ : PairClass, ∑ c₁ : PairClass, ∑ c₂ : PairClass,
        c₀.rule p q b₀ * c₁.rule p q b₁ * c₁.rule p q b₂ * c₂.rule p q b₃ *
          pairCylProb μ 0 ![c₀, c₁, c₂] := by
  rw [envPush_cylProb_eq_sum_pairClass hp hq hpq μ 0 ![b₀, b₁, b₂, b₃] 0 3 ![0, 1, 1, 2]
    (fun j ↦ by fin_cases j <;> simp [nbrPair_three]), sum_pairClass_fin3]
  refine Finset.sum_congr rfl fun c₀ _ ↦ Finset.sum_congr rfl fun c₁ _ ↦
    Finset.sum_congr rfl fun c₂ _ ↦ ?_
  rw [Fin.prod_univ_four]
  rfl

/-- One-step transition at `i = 1`, length `3`, in terms of `2`-block `PairClass` words at `0` for
shift-2 invariant measures. -/
theorem IsSymmetricEnvMeasure.envPush_cylProb_odd3 {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) {μ : ProbabilityMeasure (ℤ → EnvSymbol)} (hμ : IsSymmetricEnvMeasure μ)
    (b₀ b₁ b₂ : EnvSymbol) :
    cylProb (kernelPush (envKernel p q hp hq hpq) μ) 1 ![b₀, b₁, b₂] =
      ∑ c₀ : PairClass, ∑ c₁ : PairClass,
        c₀.rule p q b₀ * c₀.rule p q b₁ * c₁.rule p q b₂ * pairCylProb μ 0 ![c₀, c₁] := by
  rw [envPush_cylProb_eq_sum_pairClass hp hq hpq μ 1 ![b₀, b₁, b₂] 2 2 ![0, 0, 1]
    (fun j ↦ by fin_cases j <;> simp [nbrPair_three]), sum_pairClass_fin2]
  refine Finset.sum_congr rfl fun c₀ _ ↦ Finset.sum_congr rfl fun c₁ _ ↦ ?_
  rw [Fin.prod_univ_three, hμ.pairCylProb_shift_two_zero]
  rfl

/-- One-step transition at `i = 1`, length `4`, in terms of `2`-block `PairClass` words at `0` for
shift-2 invariant measures. -/
theorem IsSymmetricEnvMeasure.envPush_cylProb_odd4 {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) {μ : ProbabilityMeasure (ℤ → EnvSymbol)} (hμ : IsSymmetricEnvMeasure μ)
    (b₀ b₁ b₂ b₃ : EnvSymbol) :
    cylProb (kernelPush (envKernel p q hp hq hpq) μ) 1 ![b₀, b₁, b₂, b₃] =
      ∑ c₀ : PairClass, ∑ c₁ : PairClass,
        c₀.rule p q b₀ * c₀.rule p q b₁ * c₁.rule p q b₂ * c₁.rule p q b₃ *
          pairCylProb μ 0 ![c₀, c₁] := by
  rw [envPush_cylProb_eq_sum_pairClass hp hq hpq μ 1 ![b₀, b₁, b₂, b₃] 2 2 ![0, 0, 1, 1]
    (fun j ↦ by fin_cases j <;> simp [nbrPair_three, nbrPair_four]), sum_pairClass_fin2]
  refine Finset.sum_congr rfl fun c₀ _ ↦ Finset.sum_congr rfl fun c₁ _ ↦ ?_
  rw [Fin.prod_univ_four, hμ.pairCylProb_shift_two_zero]
  rfl

/-- One-step transition at `i = 1`, length `5`, in terms of `3`-block `PairClass` words at `0` for
shift-2 invariant measures. -/
theorem IsSymmetricEnvMeasure.envPush_cylProb_odd5 {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) {μ : ProbabilityMeasure (ℤ → EnvSymbol)} (hμ : IsSymmetricEnvMeasure μ)
    (b₀ b₁ b₂ b₃ b₄ : EnvSymbol) :
    cylProb (kernelPush (envKernel p q hp hq hpq) μ) 1 ![b₀, b₁, b₂, b₃, b₄] =
      ∑ c₀ : PairClass, ∑ c₁ : PairClass, ∑ c₂ : PairClass,
        c₀.rule p q b₀ * c₀.rule p q b₁ * c₁.rule p q b₂ * c₁.rule p q b₃ * c₂.rule p q b₄ *
          pairCylProb μ 0 ![c₀, c₁, c₂] := by
  rw [envPush_cylProb_eq_sum_pairClass hp hq hpq μ 1 ![b₀, b₁, b₂, b₃, b₄] 2 3 ![0, 0, 1, 1, 2]
    (fun j ↦ by fin_cases j <;> simp [nbrPair_three, nbrPair_four, nbrPair_five]),
    sum_pairClass_fin3]
  refine Finset.sum_congr rfl fun c₀ _ ↦ Finset.sum_congr rfl fun c₁ _ ↦
    Finset.sum_congr rfl fun c₂ _ ↦ ?_
  rw [Fin.prod_univ_five, hμ.pairCylProb_shift_two_zero]
  rfl

end PairClassTransition

end Papers.arxiv_2212_01753
