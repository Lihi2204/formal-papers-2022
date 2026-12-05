module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebekah Herrman, Stephen G. Z. Smith,
   "Extending Grundy domination to $k$-Grundy domination", arXiv:2212.09861,
   https://arxiv.org/abs/2212.09861. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.KGrundy
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2212_09861.DegreeBounds

/-!
# Subsection 4.4: $d$-Dimensional Discrete Hypercubes

Formalization under standard Lean axioms of Subsection 4.4 (`subsec:cube`, `Main.tex:449–530`)
of Rebekah Herrman and Stephen G. Z. Smith, *Extending Grundy domination to $k$-Grundy domination*
(`arXiv:2212.09861`), studying the $k$-$L$-Grundy domination number
$\gamma_{\mathrm{gr}}^{L, k}(Q_d)$ of the $d$-dimensional hypercube graph $Q_d$.

## Main declarations

- **Standard pattern (`Main.tex:454–462`)**: `bitWeight`, `patternA`, `patternB`, `cubePrefix`,
  `cubeZeroVertex`, `cubeDistance`, `cubeOrigin`, `standardPattern`,
  `mem_standardPattern_iff_even_weight`, `not_adj_of_mem_standardPattern`,
  `lem_standardPattern_isKLGrundySeq`, `card_evenWeight_hypercubeGraph`, and
  `ncard_standardPattern`.
- **Main lower bound (Theorem 4.5)**:
  `hypercubeGraph_two_iso_cycleGraph_four`, `thm_Lcube_k_eq_d`,
  `hypercubeGraph_zero_kLGrundyDominationNumber_zero`, `ceil_hypercube_target_eq`,
  `hypercube_target_eq_natCast_of_lt`, `cubeLowerSeq`, `thm_Lcube_nat`, `thm_Lcube`,
  `kLGrundyDominationNumber_hypercubeGraph_two_one`,
  `kLGrundyDominationNumber_hypercubeGraph_two_two`,
  `kLGrundyDominationNumber_cycleGraph_four_one`, and
  `kLGrundyDominationNumber_cycleGraph_four_two`.
- **Regular-graph last-vertex lemma, $k \in \{d - 1, d - 2\}$, and degree upper bound
  (Lemma 4.6, Proposition 4.7, Theorem 4.8)**: `lem_dregular`, `lem_dregular_of_nonempty`,
  `isKLGrundySeq_zero_eq_nil`, `thm_Lcube_upper`,
  `kLGrundyDominationNumber_hypercubeGraph_sub_one`,
  `kLGrundyDominationNumber_hypercubeGraph_sub_two`, `prop_Lcube_sub_one_sub_two`, and
  `prop_Lcube_sub_one_sub_two_ceil`.

## Source correspondence

Formalizes `Main.tex`, Subsection 4.4: the Pattern A / Pattern B standard pattern construction
and its $1$-$L$-sequence lemma (Lemma 4.4), the general lower bound
$\gamma_{\mathrm{gr}}^{L, k}(Q_d) \ge \lceil 2^d - 2^{d - (k + 1)} \rceil$ for $d \ge 2$ and
$1 \le k \le d$ (Theorem 4.5), the regular-graph last-vertex lemma (Lemma 4.6), exact evaluations
for $k \in \{d - 1, d - 2\}$ ($d > 2$, Proposition 4.7) and $k = d$ ($d \ge 1$), and the degree
upper bound $\gamma_{\mathrm{gr}}^{L, k}(Q_d) \le 2^d - d + k$ (Theorem 4.8). Conjecture 4.9 is
formalized separately in `Conjectures.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2212_09861

open SimpleGraph

/-! ### 1. Bit Weight, Parity, and the Standard Pattern -/

section StandardPattern

/-- The Hamming weight (number of `true` coordinates) of a binary word `x : Fin d → Bool`. -/
def bitWeight {d : ℕ} (x : Fin d → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ x i = true).card

lemma bitWeight_def {d : ℕ} (x : Fin d → Bool) :
    bitWeight x = (Finset.univ.filter fun i ↦ x i = true).card := rfl

lemma bitWeight_update_not_of_false {d : ℕ} (x : Fin d → Bool) (i : Fin d) (hxi : x i = false) :
    bitWeight (Function.update x i (!x i)) = bitWeight x + 1 := by
  have hfilter : (Finset.univ.filter fun j ↦ Function.update x i (!x i) j = true) =
      insert i (Finset.univ.filter fun j ↦ x j = true) := by
    ext j
    by_cases hji : j = i
    · subst hji; simp [hxi]
    · simp [hji]
  have hi_not : i ∉ Finset.univ.filter fun j ↦ x j = true := by simp [hxi]
  rw [bitWeight_def, hfilter, Finset.card_insert_of_notMem hi_not, bitWeight_def]

lemma bitWeight_update_not_of_true {d : ℕ} (x : Fin d → Bool) (i : Fin d) (hxi : x i = true) :
    bitWeight (Function.update x i (!x i)) + 1 = bitWeight x := by
  have hfilter : (Finset.univ.filter fun j ↦ Function.update x i (!x i) j = true) =
      (Finset.univ.filter fun j ↦ x j = true).erase i := by
    ext j
    by_cases hji : j = i
    · subst hji; simp [hxi]
    · simp [hji]
  have hi_mem : i ∈ Finset.univ.filter fun j ↦ x j = true := by simp [hxi]
  rw [bitWeight_def, hfilter, Finset.card_erase_add_one hi_mem, bitWeight_def]

lemma even_bitWeight_update_not_iff {d : ℕ} (x : Fin d → Bool) (i : Fin d) :
    Even (bitWeight (Function.update x i (!x i))) ↔ Odd (bitWeight x) := by
  cases hxi : x i
  · have h := bitWeight_update_not_of_false x i hxi
    rw [hxi] at h
    rw [h, Nat.even_add_one, Nat.not_even_iff_odd]
  · have h := bitWeight_update_not_of_true x i hxi
    rw [hxi] at h
    rw [← h, Nat.odd_add_one, Nat.not_odd_iff_even]

lemma odd_bitWeight_update_not_iff {d : ℕ} (x : Fin d → Bool) (i : Fin d) :
    Odd (bitWeight (Function.update x i (!x i))) ↔ Even (bitWeight x) := by
  rw [← Nat.not_even_iff_odd, even_bitWeight_update_not_iff, Nat.not_odd_iff_even]

/-- Two bitstrings whose weights have the same parity are never adjacent in `hypercubeGraph d`. -/
lemma not_adj_of_same_parity_bitWeight {d : ℕ} {x y : Fin d → Bool}
    (hpar : Even (bitWeight x) ↔ Even (bitWeight y)) :
    ¬ (hypercubeGraph d).Adj x y := by
  intro hadj
  obtain ⟨i, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hadj
  by_cases hx : Even (bitWeight x)
  · have hy := hpar.mp hx
    exact (Nat.not_even_iff_odd.mpr ((even_bitWeight_update_not_iff x i).mp hy)) hx
  · have hy := (even_bitWeight_update_not_iff x i).mpr (Nat.not_even_iff_odd.mp hx)
    exact hx (hpar.mpr hy)

lemma not_adj_of_even_bitWeight {d : ℕ} {x y : Fin d → Bool}
    (hx : Even (bitWeight x)) (hy : Even (bitWeight y)) :
    ¬ (hypercubeGraph d).Adj x y :=
  not_adj_of_same_parity_bitWeight ⟨fun _ ↦ hy, fun _ ↦ hx⟩

private lemma card_filter_even_eq_odd_of_update {d : ℕ} (i : Fin d)
    (P : (Fin d → Bool) → Prop) [DecidablePred P]
    (hP : ∀ x, P (Function.update x i (!x i)) ↔ P x) :
    (Finset.univ.filter fun x : Fin d → Bool ↦ Even (bitWeight x) ∧ P x).card =
      (Finset.univ.filter fun x : Fin d → Bool ↦ Odd (bitWeight x) ∧ P x).card := by
  refine Finset.card_bij (fun x _ ↦ Function.update x i (!x i))
    (fun x hx ↦ ?_) (fun x₁ _ x₂ _ h ↦ ?_) (fun y hy ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨(odd_bitWeight_update_not_iff x i).mpr hx.1, (hP x).mpr hx.2⟩
  · have h' := congrArg (fun f ↦ Function.update f i (!f i)) h
    have hinv : ∀ z : Fin d → Bool,
        Function.update (Function.update z i (!z i)) i (!(Function.update z i (!z i) i)) = z := by
      intro z
      ext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [Function.update_of_ne hji]
    simpa only [hinv] using h'
  · refine ⟨Function.update y i (!y i), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact ⟨(even_bitWeight_update_not_iff y i).mpr hy.1, (hP y).mpr hy.2⟩
    · ext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [Function.update_of_ne hji]

/-- For `1 ≤ d`, exactly `2 ^ (d - 1)` vertices of `hypercubeGraph d` have even Hamming weight. -/
theorem card_evenWeight_hypercubeGraph {d : ℕ} (hd : 1 ≤ d) :
    (Finset.univ.filter fun x : Fin d → Bool ↦ Even (bitWeight x)).card = 2 ^ (d - 1) := by
  have heq : (Finset.univ.filter fun x : Fin d → Bool ↦ Even (bitWeight x)).card =
      (Finset.univ.filter fun x : Fin d → Bool ↦ Odd (bitWeight x)).card := by
    simpa using card_filter_even_eq_odd_of_update ⟨0, hd⟩ (fun _ ↦ True) (fun _ ↦ Iff.rfl)
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d → Bool)))
    (p := fun x ↦ Even (bitWeight x))
  have hnot : (Finset.univ.filter fun x : Fin d → Bool ↦ ¬ Even (bitWeight x)) =
      Finset.univ.filter fun x : Fin d → Bool ↦ Odd (bitWeight x) := by
    ext x; simp [Nat.not_even_iff_odd]
  rw [hnot, ← heq, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at hsum
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
  omega

/-- Pattern A vertices in $Q_d$ ($d \ge 3$): last three coordinates in `{000, 011, 101, 110}`. -/
def patternA (d : ℕ) : Set (Fin d → Bool) :=
  {x | ∃ _ : 3 ≤ d,
    (x ⟨d - 3, by omega⟩, x ⟨d - 2, by omega⟩, x ⟨d - 1, by omega⟩) ∈
      ({(false, false, false), (false, true, true),
        (true, false, true), (true, true, false)} : Set (Bool × Bool × Bool))}

/-- Pattern B vertices in $Q_d$ ($d \ge 3$): last three coordinates in `{001, 010, 100, 111}`. -/
def patternB (d : ℕ) : Set (Fin d → Bool) :=
  {x | ∃ _ : 3 ≤ d,
    (x ⟨d - 3, by omega⟩, x ⟨d - 2, by omega⟩, x ⟨d - 1, by omega⟩) ∈
      ({(false, false, true), (false, true, false),
        (true, false, false), (true, true, true)} : Set (Bool × Bool × Bool))}

lemma patternA_def (d : ℕ) :
    patternA d = {x | ∃ _ : 3 ≤ d,
      (x ⟨d - 3, by omega⟩, x ⟨d - 2, by omega⟩, x ⟨d - 1, by omega⟩) ∈
        ({(false, false, false), (false, true, true),
          (true, false, true), (true, true, false)} : Set (Bool × Bool × Bool))} := rfl

lemma patternB_def (d : ℕ) :
    patternB d = {x | ∃ _ : 3 ≤ d,
      (x ⟨d - 3, by omega⟩, x ⟨d - 2, by omega⟩, x ⟨d - 1, by omega⟩) ∈
        ({(false, false, true), (false, true, false),
          (true, false, false), (true, true, true)} : Set (Bool × Bool × Bool))} := rfl

@[simp, grind =] lemma mem_patternA_iff {d : ℕ} (hd : 3 ≤ d) (x : Fin d → Bool) :
    x ∈ patternA d ↔
      (x ⟨d - 3, by omega⟩, x ⟨d - 2, by omega⟩, x ⟨d - 1, by omega⟩) ∈
        ({(false, false, false), (false, true, true),
          (true, false, true), (true, true, false)} : Set (Bool × Bool × Bool)) :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hd, h⟩⟩

@[simp, grind =] lemma mem_patternB_iff {d : ℕ} (hd : 3 ≤ d) (x : Fin d → Bool) :
    x ∈ patternB d ↔
      (x ⟨d - 3, by omega⟩, x ⟨d - 2, by omega⟩, x ⟨d - 1, by omega⟩) ∈
        ({(false, false, true), (false, true, false),
          (true, false, false), (true, true, true)} : Set (Bool × Bool × Bool)) :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hd, h⟩⟩

/-- Prefix of the first `d - 3` coordinates identifying the $3$-cube $Q_i$ containing `x`. -/
def cubePrefix {d : ℕ} (x : Fin d → Bool) : Fin (d - 3) → Bool :=
  fun i ↦ x ⟨i.1, by omega⟩

/-- The `*000` anchor vertex of the $3$-cube indexed by prefix `p : Fin (d - 3) → Bool`. -/
def cubeZeroVertex {d : ℕ} (p : Fin (d - 3) → Bool) : Fin d → Bool :=
  fun i ↦ if hi : i.1 < d - 3 then p ⟨i.1, hi⟩ else false

/-- The cube distance between two $3$-cubes `p` and `q` is the Hamming distance between their
`*000` vertices. -/
def cubeDistance {d : ℕ} (p q : Fin (d - 3) → Bool) : ℕ :=
  hammingDist (cubeZeroVertex p) (cubeZeroVertex q)

lemma cubeDistance_def {d : ℕ} (p q : Fin (d - 3) → Bool) :
    cubeDistance p q = hammingDist (cubeZeroVertex p) (cubeZeroVertex q) := rfl

/-- The origin $3$-cube $Q_1$ whose first `d - 3` coordinates are all `false`. -/
def cubeOrigin (d : ℕ) : Fin (d - 3) → Bool := fun _ ↦ false

/-- The standard pattern for $Q_d$: Pattern A vertices of $3$-cubes at even cube distance from
$Q_1$, together with Pattern B vertices of $3$-cubes at odd cube distance from $Q_1$. -/
def standardPattern (d : ℕ) : Set (Fin d → Bool) :=
  {x | (Even (cubeDistance (cubePrefix x) (cubeOrigin d)) ∧ x ∈ patternA d) ∨
       (Odd (cubeDistance (cubePrefix x) (cubeOrigin d)) ∧ x ∈ patternB d)}

lemma standardPattern_def (d : ℕ) :
    standardPattern d =
      {x | (Even (cubeDistance (cubePrefix x) (cubeOrigin d)) ∧ x ∈ patternA d) ∨
           (Odd (cubeDistance (cubePrefix x) (cubeOrigin d)) ∧ x ∈ patternB d)} := rfl

@[simp, grind =] lemma mem_standardPattern_iff {d : ℕ} (x : Fin d → Bool) :
    x ∈ standardPattern d ↔
      (Even (cubeDistance (cubePrefix x) (cubeOrigin d)) ∧ x ∈ patternA d) ∨
      (Odd (cubeDistance (cubePrefix x) (cubeOrigin d)) ∧ x ∈ patternB d) := Iff.rfl

private lemma cubeDistance_origin_eq {d : ℕ} (x : Fin d → Bool) :
    cubeDistance (cubePrefix x) (cubeOrigin d) =
      (Finset.univ.filter fun i : Fin d ↦ i.1 < d - 3 ∧ x i = true).card := by
  rw [cubeDistance_def, hammingDist]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, cubeZeroVertex, cubePrefix, cubeOrigin]
  by_cases hi : i.1 < d - 3
  · cases hxi : x i <;> simp [hi, hxi]
  · simp [hi]

private lemma tail_card_eq {d : ℕ} (hd : 3 ≤ d) (x : Fin d → Bool) :
    (Finset.univ.filter fun i : Fin d ↦ d - 3 ≤ i.1 ∧ x i = true).card =
      (if x ⟨d - 3, by omega⟩ then 1 else 0) +
      (if x ⟨d - 2, by omega⟩ then 1 else 0) +
      (if x ⟨d - 1, by omega⟩ then 1 else 0) := by
  let i₃ : Fin d := ⟨d - 3, by omega⟩
  let i₂ : Fin d := ⟨d - 2, by omega⟩
  let i₁ : Fin d := ⟨d - 1, by omega⟩
  have hsub : (Finset.univ.filter fun i : Fin d ↦ d - 3 ≤ i.1 ∧ x i = true) =
      ({i₃, i₂, i₁} : Finset (Fin d)).filter fun i ↦ x i = true := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    have hi_lt : i.1 < d := i.2
    refine ⟨fun ⟨hi, hxi⟩ ↦ ⟨?_, hxi⟩, fun ⟨hi, hxi⟩ ↦ ⟨?_, hxi⟩⟩
    · dsimp [i₃, i₂, i₁]; omega
    · dsimp [i₃, i₂, i₁] at hi; omega
  change _ = (if x i₃ then 1 else 0) + (if x i₂ then 1 else 0) + (if x i₁ then 1 else 0)
  rw [hsub]
  have h21 : i₂ ≠ i₁ := by simp [Fin.ext_iff, i₂, i₁]; omega
  have h31 : i₃ ≠ i₁ := by simp [Fin.ext_iff, i₃, i₁]; omega
  have h32 : i₃ ≠ i₂ := by simp [Fin.ext_iff, i₃, i₂]; omega
  have hc2 : (Finset.filter (fun i ↦ x i = true) {i₂, i₁}).card =
      (if x i₂ then 1 else 0) + (if x i₁ then 1 else 0) := by
    rw [Finset.filter_insert, Finset.filter_singleton]
    cases h2 : x i₂ <;> cases h1 : x i₁
    · simp
    · simp
    · simp
    · simp [Finset.card_insert_of_notMem, h21]
  rw [Finset.filter_insert]
  have hnot : i₃ ∉ Finset.filter (fun i ↦ x i = true) {i₂, i₁} := by
    simp [Finset.mem_filter, h31, h32]
  cases h3 : x i₃
  · simp [hc2]
  · simp [Finset.card_insert_of_notMem hnot, hc2]
    omega

private lemma bitWeight_eq_prefix_add_tail {d : ℕ} (x : Fin d → Bool) :
    (Finset.univ.filter fun i : Fin d ↦ x i = true).card =
      (Finset.univ.filter fun i : Fin d ↦ i.1 < d - 3 ∧ x i = true).card +
      (Finset.univ.filter fun i : Fin d ↦ d - 3 ≤ i.1 ∧ x i = true).card := by
  have hunion : (Finset.univ.filter fun i : Fin d ↦ x i = true) =
      (Finset.univ.filter fun i : Fin d ↦ i.1 < d - 3 ∧ x i = true) ∪
      (Finset.univ.filter fun i : Fin d ↦ d - 3 ≤ i.1 ∧ x i = true) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    refine ⟨fun hx ↦ ?_, fun h ↦ ?_⟩
    · rcases lt_or_ge i.1 (d - 3) with hi | hi
      · exact Or.inl ⟨hi, hx⟩
      · exact Or.inr ⟨hi, hx⟩
    · rcases h with ⟨_, hx⟩ | ⟨_, hx⟩ <;> exact hx
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin d ↦ i.1 < d - 3 ∧ x i = true)
      (Finset.univ.filter fun i : Fin d ↦ d - 3 ≤ i.1 ∧ x i = true) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- For `d ≥ 3`, a vertex lies in `standardPattern d` if and only if its Hamming weight is
even. -/
theorem mem_standardPattern_iff_even_weight {d : ℕ} (hd : 3 ≤ d) (x : Fin d → Bool) :
    x ∈ standardPattern d ↔ Even (Finset.univ.filter fun i ↦ x i = true).card := by
  rw [mem_standardPattern_iff, mem_patternA_iff hd, mem_patternB_iff hd,
    cubeDistance_origin_eq, bitWeight_eq_prefix_add_tail, tail_card_eq hd, Nat.even_add]
  have hA : (x ⟨d - 3, by omega⟩, x ⟨d - 2, by omega⟩, x ⟨d - 1, by omega⟩) ∈
      ({(false, false, false), (false, true, true),
        (true, false, true), (true, true, false)} : Set (Bool × Bool × Bool)) ↔
      Even ((if x ⟨d - 3, by omega⟩ then 1 else 0) +
        (if x ⟨d - 2, by omega⟩ then 1 else 0) +
        (if x ⟨d - 1, by omega⟩ then 1 else 0)) := by
    cases x ⟨d - 3, by omega⟩ <;> cases x ⟨d - 2, by omega⟩ <;>
      cases x ⟨d - 1, by omega⟩ <;> decide
  have hB : (x ⟨d - 3, by omega⟩, x ⟨d - 2, by omega⟩, x ⟨d - 1, by omega⟩) ∈
      ({(false, false, true), (false, true, false),
        (true, false, false), (true, true, true)} : Set (Bool × Bool × Bool)) ↔
      ¬ Even ((if x ⟨d - 3, by omega⟩ then 1 else 0) +
        (if x ⟨d - 2, by omega⟩ then 1 else 0) +
        (if x ⟨d - 1, by omega⟩ then 1 else 0)) := by
    cases x ⟨d - 3, by omega⟩ <;> cases x ⟨d - 2, by omega⟩ <;>
      cases x ⟨d - 1, by omega⟩ <;> decide
  rw [hA, hB, ← Nat.not_even_iff_odd]
  tauto

/-- No two vertices in `standardPattern d` are adjacent in `hypercubeGraph d`. -/
theorem not_adj_of_mem_standardPattern {d : ℕ} {x y : Fin d → Bool}
    (hx : x ∈ standardPattern d) (hy : y ∈ standardPattern d) :
    ¬ (hypercubeGraph d).Adj x y := by
  by_cases hd : 3 ≤ d
  · exact not_adj_of_even_bitWeight
      ((mem_standardPattern_iff_even_weight hd x).mp hx)
      ((mem_standardPattern_iff_even_weight hd y).mp hy)
  · rcases hx with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h.1 hd

/-- Any duplicate-free list of even-weight vertices in `hypercubeGraph d` is a `1-L`-sequence. -/
theorem isKLGrundySeq_one_of_nodup_evenWeight {d : ℕ} {S : List (Fin d → Bool)}
    (hnd : S.Nodup) (heven : ∀ x ∈ S, Even (bitWeight x)) :
    (hypercubeGraph d).IsKLGrundySeq 1 S := by
  refine (isKLGrundySeq_iff (hypercubeGraph d) 1 S).mpr ⟨hnd, fun i ↦ ?_⟩
  refine ⟨S[i], (mem_kLGrundyFootprint_iff ..).mpr
    ⟨(hypercubeGraph d).self_mem_closedNeighborSet S[i], ?_⟩⟩
  have hemp : {j : Fin S.length | j < i ∧ S[i] ∈ (hypercubeGraph d).neighborSet S[j]} = ∅ := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, mem_neighborSet]
    intro _ hadj
    exact not_adj_of_even_bitWeight (heven S[j] (List.getElem_mem _))
      (heven S[i] (List.getElem_mem _)) hadj
  rw [hemp, Set.ncard_empty]
  decide

/-- Any duplicate-free list of even-weight vertices in `hypercubeGraph d` is a `k-L`-sequence for
every `k ≥ 1`. -/
theorem isKLGrundySeq_of_nodup_evenWeight {d k : ℕ} (hk : 1 ≤ k) {S : List (Fin d → Bool)}
    (hnd : S.Nodup) (heven : ∀ x ∈ S, Even (bitWeight x)) :
    (hypercubeGraph d).IsKLGrundySeq k S :=
  (isKLGrundySeq_one_of_nodup_evenWeight hnd heven).mono_k hk

/-- **Standard pattern lemma (`Main.tex:456`)**: any duplicate-free list `S` of vertices in
`standardPattern d` is a `1-L`-sequence (and hence a `k-L`-sequence for every `k ≥ 1`). -/
theorem lem_standardPattern_isKLGrundySeq_one {d : ℕ} {S : List (Fin d → Bool)}
    (hnd : S.Nodup) (hpat : ∀ x ∈ S, x ∈ standardPattern d) :
    (hypercubeGraph d).IsKLGrundySeq 1 S := by
  by_cases hd : 3 ≤ d
  · exact isKLGrundySeq_one_of_nodup_evenWeight hnd fun x hx ↦
      (mem_standardPattern_iff_even_weight hd x).mp (hpat x hx)
  · have hnil : S = [] := by
      cases S with
      | nil => rfl
      | cons x _ =>
        have hx := hpat x (by simp)
        rcases hx with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h.1 hd
    subst hnil
    exact (hypercubeGraph d).isKLGrundySeq_nil 1

/-- Any duplicate-free list of vertices in `standardPattern d` is a `k-L`-sequence for `k ≥ 1`. -/
theorem lem_standardPattern_isKLGrundySeq {d k : ℕ} (hk : 1 ≤ k) {S : List (Fin d → Bool)}
    (hnd : S.Nodup) (hpat : ∀ x ∈ S, x ∈ standardPattern d) :
    (hypercubeGraph d).IsKLGrundySeq k S :=
  (lem_standardPattern_isKLGrundySeq_one hnd hpat).mono_k hk

/-- Cardinality of the standard pattern (`Main.tex:454, 484`): for `3 ≤ d`, `standardPattern d`
contains `2 ^ (d - 1)` vertices. -/
theorem ncard_standardPattern {d : ℕ} (hd : 3 ≤ d) :
    (standardPattern d).ncard = 2 ^ (d - 1) := by
  have heq : standardPattern d =
      ↑(Finset.univ.filter fun x : Fin d → Bool ↦ Even (bitWeight x)) := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mem_standardPattern_iff_even_weight hd x, bitWeight_def]
  rw [heq, Set.ncard_coe_finset]
  exact card_evenWeight_hypercubeGraph (by omega)

end StandardPattern

/-! ### 2. Lower Bound on $Q_d$, Ceiling Identity, and $k = d$ Evaluation -/

section HypercubeLowerBound

/-- Graph isomorphism $Q_2 \simeq_g C_4$. -/
def hypercubeGraph_two_iso_cycleGraph_four : hypercubeGraph 2 ≃g cycleGraph 4 where
  toEquiv :=
    { toFun := fun x ↦ match x 0, x 1 with
        | false, false => 0
        | true, false => 1
        | true, true => 2
        | false, true => 3
      invFun := fun
        | 0 => ![false, false]
        | 1 => ![true, false]
        | 2 => ![true, true]
        | 3 => ![false, true]
      left_inv := fun x ↦ by
        ext i
        fin_cases i <;> cases h0 : x 0 <;> cases h1 : x 1 <;> simp [h0, h1]
      right_inv := fun a ↦ by
        fin_cases a <;> rfl }
  map_rel_iff' {x y} := by
    have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    have hy : y = ![y 0, y 1] := by ext i; fin_cases i <;> rfl
    rw [hx, hy]
    cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;>
      · rw [hypercubeGraph_adj, cycleGraph_adj]
        decide

/-- For `1 ≤ d`, every permutation of all `2 ^ d` vertices of `Q_d` is a `d-L`-sequence, so
$\gamma_{\mathrm{gr}}^{L, d}(Q_d) = 2^d$. -/
theorem thm_Lcube_k_eq_d {d : ℕ} (hd : 1 ≤ d) :
    (hypercubeGraph d).kLGrundyDominationNumber d = 2 ^ d := by
  have hle : (hypercubeGraph d).kLGrundyDominationNumber d ≤ 2 ^ d := by
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
      (hypercubeGraph d).kLGrundyDominationNumber_le_card d
  let S : List (Fin d → Bool) := (Finset.univ : Finset (Fin d → Bool)).toList
  have hnd : S.Nodup := Finset.nodup_toList _
  have hS : (hypercubeGraph d).IsKLGrundySeq d S := by
    refine (isKLGrundySeq_iff (hypercubeGraph d) d S).mpr ⟨hnd, fun i ↦ ?_⟩
    let x := S[i]
    let w : Fin d → Bool := Function.update x ⟨0, hd⟩ (!x ⟨0, hd⟩)
    have hadj : (hypercubeGraph d).Adj x w :=
      hypercubeGraph_adj_iff_exists_update_not.mpr ⟨⟨0, hd⟩, rfl⟩
    refine ⟨w, (mem_kLGrundyFootprint_iff ..).mpr
      ⟨(hypercubeGraph d).neighborSet_subset_closedNeighborSet _ hadj, ?_⟩⟩
    let A : Set (Fin S.length) :=
      {j : Fin S.length | j < i ∧ w ∈ (hypercubeGraph d).neighborSet S[j]}
    let f : Fin S.length → (Fin d → Bool) := fun j ↦ S[j]
    have hfinj : Function.Injective f := List.nodup_iff_injective_getElem.mp hnd
    have himg : f '' A ⊆ (hypercubeGraph d).neighborSet w \ {x} := by
      rintro _ ⟨j, ⟨hji, hjw⟩, rfl⟩
      exact ⟨(mem_neighborSet _ _ _).mpr ((mem_neighborSet _ _ _).mp hjw).symm,
        fun heq ↦ hji.ne (hfinj heq)⟩
    have hx_mem : x ∈ (hypercubeGraph d).neighborSet w := (mem_neighborSet _ _ _).mpr hadj.symm
    have hcard_w : ((hypercubeGraph d).neighborSet w).ncard = d := by
      rw [(hypercubeGraph d).ncard_neighborSet, degree_hypercubeGraph]
    have hcard_sdiff : ((hypercubeGraph d).neighborSet w \ {x}).ncard + 1 = d := by
      rw [← Set.ncard_insert_of_notMem (fun (h : x ∈ (hypercubeGraph d).neighborSet w \ {x}) ↦
          h.2 rfl) (Set.toFinite _), Set.insert_sdiff_singleton,
        Set.insert_eq_of_mem hx_mem, hcard_w]
    calc
      A.ncard = (f '' A).ncard := (Set.ncard_image_of_injective A hfinj).symm
      _ ≤ ((hypercubeGraph d).neighborSet w \ {x}).ncard :=
          Set.ncard_le_ncard himg (Set.toFinite _)
      _ < d := by omega
  have hge : 2 ^ d ≤ (hypercubeGraph d).kLGrundyDominationNumber d := by
    have hlen : S.length = 2 ^ d := by
      simp [S, Finset.length_toList, Fintype.card_bool, Fintype.card_fin]
    exact hlen ▸ hS.length_le_kLGrundyDominationNumber
  exact le_antisymm hle hge

/-- Boundary check for `thm_Lcube_k_eq_d`: at `d = 0`,
$\gamma_{\mathrm{gr}}^{L, 0}(Q_0) = 0 \ne 2^0$. -/
theorem hypercubeGraph_zero_kLGrundyDominationNumber_zero :
    (hypercubeGraph 0).kLGrundyDominationNumber 0 = 0 ∧
      (hypercubeGraph 0).kLGrundyDominationNumber 0 ≠ 2 ^ 0 := by
  simp

/-- Closed-form natural-number evaluation of $\lceil 2^d - 2^{d - (k + 1)} \rceil$ for `k ≤ d`. -/
theorem ceil_hypercube_target_eq {d k : ℕ} (hkd : k ≤ d) :
    Nat.ceil ((2 : ℝ) ^ d - (2 : ℝ) ^ ((d : ℤ) - (k + 1 : ℤ))) =
      if k < d then 2 ^ d - 2 ^ (d - k - 1) else 2 ^ d := by
  by_cases hlt : k < d
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
    have hexp : (d : ℤ) - (k + 1 : ℤ) = ((d - k - 1 : ℕ) : ℤ) := by omega
    have hle : 2 ^ (d - k - 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
    have hcast : ((2 ^ d - 2 ^ (d - k - 1) : ℕ) : ℝ) =
        (2 : ℝ) ^ d - (2 : ℝ) ^ (d - k - 1) := by
      rw [Nat.cast_sub hle]
      push_cast
      rfl
    rw [hexp, zpow_natCast, ← hcast, Nat.ceil_natCast]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)]
    have heq : k = d := by omega
    subst heq
    have hexp : (k : ℤ) - (k + 1 : ℤ) = -1 := by omega
    have hcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
    rw [hexp, zpow_neg_one, ← hcast]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hle : Nat.ceil (((2 ^ k : ℕ) : ℝ) - 2⁻¹) ≤ 2 ^ k :=
      Nat.ceil_le.mpr (sub_le_self _ (by norm_num))
    have hlt : 2 ^ k - 1 < Nat.ceil (((2 ^ k : ℕ) : ℝ) - 2⁻¹) := by
      refine Nat.lt_ceil.mpr ?_
      rw [Nat.cast_sub hpos, Nat.cast_one]
      exact sub_lt_sub_left (by norm_num) _
    omega

/-- Integrality remark (`Main.tex:493`): for `k < d`, $2^d - 2^{d - (k + 1)}$ is already the
natural number `2 ^ d - 2 ^ (d - k - 1)`. -/
theorem hypercube_target_eq_natCast_of_lt {d k : ℕ} (hkd : k < d) :
    (2 : ℝ) ^ d - (2 : ℝ) ^ ((d : ℤ) - (k + 1 : ℤ)) =
      ((2 ^ d - 2 ^ (d - k - 1) : ℕ) : ℝ) := by
  have hexp : (d : ℤ) - (k + 1 : ℤ) = ((d - k - 1 : ℕ) : ℤ) := by omega
  have hle : 2 ^ (d - k - 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
  rw [hexp, zpow_natCast, Nat.cast_sub hle]
  push_cast
  rfl

/-- Enumeration of all even-Hamming-weight binary words in `Fin d → Bool`. -/
noncomputable def evenLayer (d : ℕ) : List (Fin d → Bool) :=
  (Finset.univ.filter fun x : Fin d → Bool ↦ Even (bitWeight x)).toList

/-- Enumeration of odd-Hamming-weight binary words in `Fin d → Bool` whose first `false`
coordinate occurs at index `r`. -/
noncomputable def oddLayer {d : ℕ} (k : ℕ) (hkd : k < d) (r : Fin k) : List (Fin d → Bool) :=
  (Finset.univ.filter fun x : Fin d → Bool ↦
    Odd (bitWeight x) ∧ (∀ j : Fin d, j.1 < r.1 → x j = true) ∧
      x ⟨r.1, lt_trans r.2 hkd⟩ = false).toList

/-- The constructive $k$-$L$-sequence for $Q_d$ ($k < d$) built from the even-weight layer
(the standard pattern when $d \ge 3$) followed by the $k$ odd-weight layers. -/
noncomputable def cubeLowerSeq (d k : ℕ) (hkd : k < d) : List (Fin d → Bool) :=
  evenLayer d ++ (List.finRange k).flatMap (oddLayer k hkd)

lemma cubeLowerSeq_def (d k : ℕ) (hkd : k < d) :
    cubeLowerSeq d k hkd = evenLayer d ++ (List.finRange k).flatMap (oddLayer k hkd) := rfl

private lemma mem_evenLayer_iff {d : ℕ} {x : Fin d → Bool} :
    x ∈ evenLayer d ↔ Even (bitWeight x) := by
  simp [evenLayer]

private lemma mem_oddLayer_iff {d k : ℕ} {hkd : k < d} {r : Fin k} {x : Fin d → Bool} :
    x ∈ oddLayer k hkd r ↔
      Odd (bitWeight x) ∧ (∀ j : Fin d, j.1 < r.1 → x j = true) ∧
        x ⟨r.1, lt_trans r.2 hkd⟩ = false := by
  simp [oddLayer]

private lemma oddLayer_disjoint {d k : ℕ} {hkd : k < d} {r₁ r₂ : Fin k} (hne : r₁ ≠ r₂) :
    List.Disjoint (oddLayer k hkd r₁) (oddLayer k hkd r₂) := by
  intro x hx₁ hx₂
  rw [mem_oddLayer_iff] at hx₁ hx₂
  rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with hlt | hgt
  · have htrue := hx₂.2.1 ⟨r₁.1, lt_trans r₁.2 hkd⟩ hlt
    have hfalse := hx₁.2.2
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse
  · have htrue := hx₁.2.1 ⟨r₂.1, lt_trans r₂.2 hkd⟩ hgt
    have hfalse := hx₂.2.2
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse

lemma cubeLowerSeq_nodup {d k : ℕ} (hkd : k < d) : (cubeLowerSeq d k hkd).Nodup := by
  rw [cubeLowerSeq_def, List.nodup_append]
  refine ⟨Finset.nodup_toList _, ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun r _ ↦ Finset.nodup_toList _, ?_⟩
    exact (List.nodup_finRange k).pairwise_of_forall_ne fun r₁ _ r₂ _ hne ↦
      oddLayer_disjoint hne
  · intro x hx₁ y hy hxy
    subst hxy
    rw [mem_evenLayer_iff] at hx₁
    rw [List.mem_flatMap] at hy
    obtain ⟨r, -, hxr⟩ := hy
    rw [mem_oddLayer_iff] at hxr
    exact (Nat.not_even_iff_odd.mpr hxr.1) hx₁

private lemma mem_cubeLowerSeq_iff {d k : ℕ} (hkd : k < d) (x : Fin d → Bool) :
    x ∈ cubeLowerSeq d k hkd ↔
      Even (bitWeight x) ∨ ∃ j : Fin d, j.1 < k ∧ x j = false := by
  rw [cubeLowerSeq_def, List.mem_append, mem_evenLayer_iff, List.mem_flatMap]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with hev | ⟨r, -, hxr⟩
    · exact Or.inl hev
    · rw [mem_oddLayer_iff] at hxr
      exact Or.inr ⟨⟨r.1, lt_trans r.2 hkd⟩, r.2, hxr.2.2⟩
  · rcases h with hev | ⟨j, hjk, hjf⟩
    · exact Or.inl hev
    · by_cases hev : Even (bitWeight x)
      · exact Or.inl hev
      · refine Or.inr ?_
        have hodd : Odd (bitWeight x) := Nat.not_even_iff_odd.mp hev
        let S : Finset (Fin k) := Finset.univ.filter fun r ↦ x ⟨r.1, lt_trans r.2 hkd⟩ = false
        have hS : S.Nonempty := ⟨⟨j.1, hjk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjf⟩⟩
        let r₀ := S.min' hS
        refine ⟨r₀, List.mem_finRange r₀, (mem_oddLayer_iff).mpr ⟨hodd, fun m hm ↦ ?_, ?_⟩⟩
        · by_contra hm_false
          have hmf : x m = false := Bool.eq_false_iff.mpr hm_false
          have hm_mem : ⟨m.1, lt_trans hm r₀.2⟩ ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmf⟩
          have hle := S.min'_le _ hm_mem
          change r₀.1 ≤ m.1 at hle
          omega
        · exact (Finset.mem_filter.mp (S.min'_mem hS)).2

private lemma flatMap_order_of_pairwise_lt {α β : Type*} [LinearOrder α]
    (xs : List α) (hxs : xs.Pairwise (· < ·)) (f : α → List β)
    {j i : ℕ} (hji : j < i) (hi : i < (xs.flatMap f).length) :
    ∃ a ∈ xs, ∃ b ∈ xs, a ≤ b ∧
      (xs.flatMap f)[j]'(lt_trans hji hi) ∈ f a ∧ (xs.flatMap f)[i]'hi ∈ f b := by
  induction xs generalizing j i with
  | nil => simp at hi
  | cons a xs' ih =>
    simp only [List.flatMap_cons, List.length_append] at hi ⊢
    have hxs' : xs'.Pairwise (· < ·) := (List.pairwise_cons.mp hxs).2
    have hlt_a : ∀ b ∈ xs', a < b := (List.pairwise_cons.mp hxs).1
    by_cases hi_left : i < (f a).length
    · have hj_left : j < (f a).length := lt_trans hji hi_left
      refine ⟨a, by simp, a, by simp, le_rfl, ?_, ?_⟩
      · simp [List.getElem_append_left hj_left]
      · simp [List.getElem_append_left hi_left]
    · have hi_ge : (f a).length ≤ i := Nat.le_of_not_lt hi_left
      have hi' : i - (f a).length < (xs'.flatMap f).length := by omega
      by_cases hj_left : j < (f a).length
      · have hmem_i : (xs'.flatMap f)[i - (f a).length]'hi' ∈ xs'.flatMap f :=
          List.getElem_mem _
        rw [List.mem_flatMap] at hmem_i
        obtain ⟨b, hb, hfb⟩ := hmem_i
        refine ⟨a, by simp, b, by simp [hb], (hlt_a b hb).le, ?_, ?_⟩
        · simp [List.getElem_append_left hj_left]
        · simpa [List.getElem_append_right hi_ge] using hfb
      · have hj_ge : (f a).length ≤ j := Nat.le_of_not_lt hj_left
        obtain ⟨a', ha', b', hb', hab, hfa, hfb⟩ :=
          ih hxs' (j := j - (f a).length) (i := i - (f a).length) (by omega) hi'
        refine ⟨a', by simp [ha'], b', by simp [hb'], hab, ?_, ?_⟩
        · simpa [List.getElem_append_right hj_ge] using hfa
        · simpa [List.getElem_append_right hi_ge] using hfb

/-- For `1 ≤ k < d`, `cubeLowerSeq d k hkd` is a valid `k-L`-sequence in `hypercubeGraph d`. -/
theorem isKLGrundySeq_cubeLowerSeq {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k < d) :
    (hypercubeGraph d).IsKLGrundySeq k (cubeLowerSeq d k hkd) := by
  let S := cubeLowerSeq d k hkd
  have hnd := cubeLowerSeq_nodup hkd
  refine (isKLGrundySeq_iff (hypercubeGraph d) k S).mpr ⟨hnd, fun i ↦ ?_⟩
  let x := S[i]
  by_cases hi_even : i.1 < (evenLayer d).length
  · have hx_even : Even (bitWeight x) := by
      have hget : x = (evenLayer d)[i.1]'hi_even := by
        change (evenLayer d ++ (List.finRange k).flatMap (oddLayer k hkd))[i.1]'_ = _
        exact List.getElem_append_left hi_even
      rw [hget]
      exact mem_evenLayer_iff.mp (List.getElem_mem hi_even)
    refine ⟨x, (mem_kLGrundyFootprint_iff ..).mpr
      ⟨(hypercubeGraph d).self_mem_closedNeighborSet x, ?_⟩⟩
    have hemp : {j : Fin S.length | j < i ∧ x ∈ (hypercubeGraph d).neighborSet S[j]} = ∅ := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, mem_neighborSet]
      intro hji hadj
      have hj_even : Even (bitWeight S[j]) := by
        have hj_len : j.1 < (evenLayer d).length := lt_trans hji hi_even
        have hget : S[j] = (evenLayer d)[j.1]'hj_len := by
          change (evenLayer d ++ (List.finRange k).flatMap (oddLayer k hkd))[j.1]'_ = _
          exact List.getElem_append_left hj_len
        rw [hget]
        exact mem_evenLayer_iff.mp (List.getElem_mem hj_len)
      exact not_adj_of_even_bitWeight hj_even hx_even hadj
    rw [hemp, Set.ncard_empty]
    exact hk1
  · have hi_ge : (evenLayer d).length ≤ i.1 := Nat.le_of_not_lt hi_even
    let T := (List.finRange k).flatMap (oddLayer k hkd)
    have hi_T : i.1 - (evenLayer d).length < T.length := by
      have := i.2
      simp only [S, T, cubeLowerSeq_def, List.length_append] at this ⊢
      omega
    have hx_T : x = T[i.1 - (evenLayer d).length]'hi_T := by
      change (evenLayer d ++ T)[i.1]'_ = _
      exact List.getElem_append_right hi_ge
    have hx_mem_T : x ∈ T := hx_T ▸ List.getElem_mem hi_T
    rw [List.mem_flatMap] at hx_mem_T
    obtain ⟨r, -, hxr⟩ := hx_mem_T
    have hxr_spec := mem_oddLayer_iff.mp hxr
    let r_d : Fin d := ⟨r.1, lt_trans r.2 hkd⟩
    let w : Fin d → Bool := Function.update x r_d true
    have hw_adj : (hypercubeGraph d).Adj x w :=
      adj_hypercubeGraph_update x r_d (by simp [r_d, hxr_spec.2.2])
    have hw_not : w = Function.update x r_d (!x r_d) := by
      simp [w, r_d, hxr_spec.2.2]
    have hw_even : Even (bitWeight w) := by
      rw [hw_not]
      exact (even_bitWeight_update_not_iff x r_d).mpr hxr_spec.1
    refine ⟨w, (mem_kLGrundyFootprint_iff ..).mpr
      ⟨(hypercubeGraph d).neighborSet_subset_closedNeighborSet _ hw_adj, ?_⟩⟩
    let A : Set (Fin S.length) :=
      {j : Fin S.length | j < i ∧ w ∈ (hypercubeGraph d).neighborSet S[j]}
    have hpair_T : (List.finRange k).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      simpa using hab
    have hA_sub : ∀ j ∈ A, ∃ c : Fin r.1, S[j] = Function.update w ⟨c.1, by omega⟩ false := by
      intro j hj
      have hj_lt : j < i := hj.1
      have hjw : (hypercubeGraph d).Adj S[j] w := hj.2
      have hj_odd : Odd (bitWeight S[j]) := by
        obtain ⟨c, hc⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hjw.symm
        rw [hc]
        exact (odd_bitWeight_update_not_iff w c).mpr hw_even
      have hj_ge : (evenLayer d).length ≤ j.1 := by
        by_contra hlt
        have hj_ev := Nat.lt_of_not_le hlt
        have hget : S[j] = (evenLayer d)[j.1]'hj_ev := by
          change (evenLayer d ++ T)[j.1]'_ = _
          exact List.getElem_append_left hj_ev
        rw [hget] at hj_odd
        have hev := mem_evenLayer_iff.mp (List.getElem_mem hj_ev)
        exact (Nat.not_even_iff_odd.mpr hj_odd) hev
      have hj_T : j.1 - (evenLayer d).length < T.length := by
        change j.1 < i.1 at hj_lt
        omega
      have hSj_T : S[j] = T[j.1 - (evenLayer d).length]'hj_T := by
        change (evenLayer d ++ T)[j.1]'_ = _
        exact List.getElem_append_right hj_ge
      have hji_T : j.1 - (evenLayer d).length < i.1 - (evenLayer d).length := by
        change j.1 < i.1 at hj_lt
        omega
      obtain ⟨r₁, -, r₂, -, hr₁₂, hjr₁, hir₂⟩ :=
        flatMap_order_of_pairwise_lt (List.finRange k) hpair_T (oddLayer k hkd) hji_T hi_T
      have hr₂_eq : r₂ = r := by
        by_contra hne
        exact oddLayer_disjoint hne (hx_T ▸ hir₂) hxr
      rw [hr₂_eq] at hr₁₂
      have hj_spec := mem_oddLayer_iff.mp (hSj_T ▸ hjr₁)
      obtain ⟨c, hc⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hjw.symm
      have hc_ne_r : c ≠ r_d := by
        intro hcr
        subst hcr
        have heq_jx : S[j] = x := by
          rw [hc]
          ext m
          by_cases hm : m = r_d
          · subst hm; simp [w, r_d, hxr_spec.2.2]
          · simp [w, Function.update_of_ne hm]
        have hji_eq := (List.nodup_iff_injective_getElem.mp hnd) heq_jx
        exact hj_lt.ne hji_eq
      have hcr_lt : c.1 < r.1 := by
        by_contra hge
        have hr_lt_c : r.1 < c.1 := by
          have hne_val : c.1 ≠ r.1 := fun h ↦ hc_ne_r (Fin.ext h)
          omega
        have hw_true : ∀ m : Fin d, m.1 ≤ r.1 → w m = true := by
          intro m hm
          by_cases hmr : m = r_d
          · subst hmr; simp [w]
          · have hmlt : m.1 < r.1 := by
              have hne_val : m.1 ≠ r.1 := fun h ↦ hmr (Fin.ext h)
              omega
            simp [w, Function.update_of_ne hmr, hxr_spec.2.1 m hmlt]
        have hSj_true : ∀ m : Fin d, m.1 ≤ r.1 → S[j] m = true := by
          intro m hm
          have hmc : m ≠ c := fun h ↦ by subst h; omega
          rw [hc, Function.update_of_ne hmc]
          exact hw_true m hm
        have hfalse := hj_spec.2.2
        have htrue := hSj_true ⟨r₁.1, lt_trans r₁.2 hkd⟩ hr₁₂
        rw [htrue] at hfalse
        exact Bool.noConfusion hfalse
      refine ⟨⟨c.1, hcr_lt⟩, ?_⟩
      have hwc : w c = true := by
        simp [w, Function.update_of_ne hc_ne_r, hxr_spec.2.1 c hcr_lt]
      simpa [hwc] using hc
    let g : Fin r.1 → (Fin d → Bool) := fun c ↦ Function.update w ⟨c.1, by omega⟩ false
    let f : Fin S.length → (Fin d → Bool) := fun j ↦ S[j]
    have hfinj : Function.Injective f := List.nodup_iff_injective_getElem.mp hnd
    have himg : f '' A ⊆ Set.range g := by
      rintro _ ⟨j, hj, rfl⟩
      obtain ⟨c, hc⟩ := hA_sub j hj
      exact ⟨c, hc.symm⟩
    calc
      A.ncard = (f '' A).ncard := (Set.ncard_image_of_injective A hfinj).symm
      _ ≤ (Set.range g).ncard := Set.ncard_le_ncard himg (Set.toFinite _)
      _ ≤ (Set.univ : Set (Fin r.1)).ncard := by
          rw [← Set.image_univ]; exact Set.ncard_image_le (Set.toFinite _)
      _ = r.1 := by rw [Set.ncard_univ, Nat.card_fin]
      _ < k := r.2

/-- Length of `cubeLowerSeq d k hkd`: $2^d - 2^{d - k - 1}$ when `k < d`. -/
theorem cubeLowerSeq_length {d k : ℕ} (hkd : k < d) :
    (cubeLowerSeq d k hkd).length = 2 ^ d - 2 ^ (d - k - 1) := by
  let S := cubeLowerSeq d k hkd
  have hnd := cubeLowerSeq_nodup hkd
  have hlen : S.length = S.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
  let C_odd : Finset (Fin d → Bool) := Finset.univ.filter fun x ↦
    Odd (bitWeight x) ∧ ∀ j : Fin d, j.1 < k → x j = true
  let C_even : Finset (Fin d → Bool) := Finset.univ.filter fun x ↦
    Even (bitWeight x) ∧ ∀ j : Fin d, j.1 < k → x j = true
  let C_all : Finset (Fin d → Bool) := Finset.univ.filter fun x ↦
    ∀ j : Fin d, j.1 < k → x j = true
  have hunion : S.toFinset ∪ C_odd = Finset.univ := by
    ext x
    simp only [Finset.mem_union, List.mem_toFinset, mem_cubeLowerSeq_iff, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true, S, C_odd]
    by_cases hev : Even (bitWeight x)
    · exact Or.inl (Or.inl hev)
    · by_cases hall : ∀ j : Fin d, j.1 < k → x j = true
      · exact Or.inr ⟨Nat.not_even_iff_odd.mp hev, hall⟩
      · push Not at hall
        obtain ⟨j, hjk, hjne⟩ := hall
        exact Or.inl (Or.inr ⟨j, hjk, Bool.eq_false_iff.mpr hjne⟩)
  have hdisj : Disjoint S.toFinset C_odd := by
    rw [Finset.disjoint_left]
    intro x hxS hxC
    simp only [List.mem_toFinset, mem_cubeLowerSeq_iff, S] at hxS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, C_odd] at hxC
    rcases hxS with hev | ⟨j, hjk, hjf⟩
    · exact (Nat.not_even_iff_odd.mpr hxC.1) hev
    · rw [hxC.2 j hjk] at hjf
      exact Bool.noConfusion hjf
  have hcard_split : S.toFinset.card + C_odd.card = 2 ^ d := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have heq_odd_even : C_even.card = C_odd.card := by
    refine card_filter_even_eq_odd_of_update ⟨d - 1, by omega⟩
      (fun x ↦ ∀ j : Fin d, j.1 < k → x j = true) fun x ↦ ?_
    refine ⟨fun h j hjk ↦ ?_, fun h j hjk ↦ ?_⟩
    · have hj_ne : j ≠ ⟨d - 1, by omega⟩ := fun heq ↦ by
        have := congrArg Fin.val heq; dsimp at this; omega
      simpa [Function.update_of_ne hj_ne] using h j hjk
    · have hj_ne : j ≠ ⟨d - 1, by omega⟩ := fun heq ↦ by
        have := congrArg Fin.val heq; dsimp at this; omega
      simpa [Function.update_of_ne hj_ne] using h j hjk
  have hC_union : C_even ∪ C_odd = C_all := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, C_even, C_odd,
      C_all, ← Nat.not_even_iff_odd]
    tauto
  have hC_disj : Disjoint C_even C_odd := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, C_even, C_odd] at hx₁ hx₂
    exact (Nat.not_even_iff_odd.mpr hx₂.1) hx₁.1
  have hC_all_card : C_all.card = 2 ^ (d - k) := by
    have hbij : C_all.card = (Finset.univ : Finset (Fin (d - k) → Bool)).card := by
      refine Finset.card_bij (fun x _ i ↦ x ⟨k + i.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun x₁ hx₁ x₂ hx₂ h ↦ ?_) (fun y _ ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, C_all] at hx₁ hx₂
        ext j
        by_cases hjk : j.1 < k
        · rw [hx₁ j hjk, hx₂ j hjk]
        · have hj_ge : k ≤ j.1 := Nat.le_of_not_lt hjk
          have hj_eq : j = ⟨k + (j.1 - k), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hj_eq]
          exact congrFun h ⟨j.1 - k, by omega⟩
      · let x : Fin d → Bool := fun j ↦ if hj : j.1 < k then true else y ⟨j.1 - k, by omega⟩
        refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hjk ↦ by simp [x, hjk]⟩, ?_⟩
        ext i
        simp [x, show ¬ k + i.1 < k by omega]
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have htwo_C : 2 * C_odd.card = 2 ^ (d - k) := by
    rw [← hC_all_card, ← hC_union, Finset.card_union_of_disjoint hC_disj, heq_odd_even]
    omega
  have hpow : 2 ^ (d - k) = 2 * 2 ^ (d - k - 1) := by
    conv_lhs => rw [show d - k = (d - k - 1) + 1 by omega, pow_succ, mul_comm]
  have hC_odd : C_odd.card = 2 ^ (d - k - 1) := by omega
  change S.length = 2 ^ d - 2 ^ (d - k - 1)
  rw [hlen]
  omega

/-- Closed-form natural-number lower bound for $\gamma_{\mathrm{gr}}^{L, k}(Q_d)$ (`thm:Lcube`,
`Main.tex:466–496`). -/
theorem thm_Lcube_nat {d k : ℕ} (hd : 2 ≤ d) (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    (if k < d then 2 ^ d - 2 ^ (d - k - 1) else 2 ^ d) ≤
      (hypercubeGraph d).kLGrundyDominationNumber k := by
  by_cases hlt : k < d
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
    have hseq := isKLGrundySeq_cubeLowerSeq hk1 hlt
    have hlen := cubeLowerSeq_length hlt
    exact hlen ▸ hseq.length_le_kLGrundyDominationNumber
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)]
    have heq : k = d := by omega
    subst heq
    exact (thm_Lcube_k_eq_d (by omega)).ge

/-- **Theorem (`thm:Lcube`, `Main.tex:467`)**: for `d ≥ 2` and `1 ≤ k ≤ d`,
$\lceil 2^d - 2^{d - (k + 1)} \rceil \le \gamma_{\mathrm{gr}}^{L, k}(Q_d)$. -/
theorem thm_Lcube {d k : ℕ} (hd : 2 ≤ d) (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    Nat.ceil ((2 : ℝ) ^ d - (2 : ℝ) ^ ((d : ℤ) - (k + 1 : ℤ))) ≤
      (hypercubeGraph d).kLGrundyDominationNumber k := by
  rw [ceil_hypercube_target_eq hkd]
  exact thm_Lcube_nat hd hk1 hkd

end HypercubeLowerBound

/-! ### 3. Regular-Graph Last-Vertex Lemma, $k \in \{d-1, d-2\}$, and Upper Bound -/

section RegularAndUpper

/-- **Lemma (`dregular`, `Main.tex:504–511`)**: if `G` is a `d`-regular graph, `k < d`, and `S` is
a nonempty maximal `k-L`-sequence in `G`, then the last vertex `x = S[S.length - 1]` footprints a
neighbor `y ≠ x` for the `k`-th time (`k - 1` strictly earlier open neighborhoods and `k` open
neighborhoods in all of `S`). -/
theorem lem_dregular {V : Type*} {G : SimpleGraph V} [LocallyFinite G] {d k : ℕ}
    (hreg : G.IsRegularOfDegree d) (hkd : k < d) {S : List V} (hS : G.IsKLGrundySeq k S)
    (hmax : ∀ w : V, w ∉ S → ¬ G.IsKLGrundySeq k (S ++ [w])) (hpos : 0 < S.length) :
    ∃ y : V, y ≠ S[S.length - 1] ∧ G.Adj (S[S.length - 1]) y ∧
      ({j : Fin S.length | j.1 < S.length - 1 ∧ y ∈ G.neighborSet S[j]}).ncard = k - 1 ∧
      ({j : Fin S.length | y ∈ G.neighborSet S[j]}).ncard = k := by
  have hdeg : ∀ u : V, k ≤ (G.neighborSet u).ncard := fun u ↦ by
    rw [G.ncard_neighborSet, hreg u]; exact hkd.le
  obtain ⟨y, hadj, hpre, hall⟩ :=
    exists_ncard_lt_adj_last_of_maximal_isKLGrundySeq hdeg hS hmax hpos
  exact ⟨y, (G.ne_of_adj hadj).symm, hadj, hpre, hall⟩

/-- Nonempty-graph version of `lem_dregular` where `1 ≤ k` automatically ensures `0 < S.length`.
-/
theorem lem_dregular_of_nonempty {V : Type*} [Nonempty V] {G : SimpleGraph V} [LocallyFinite G]
    {d k : ℕ} (hreg : G.IsRegularOfDegree d) (hk1 : 1 ≤ k) (hkd : k < d) {S : List V}
    (hS : G.IsKLGrundySeq k S) (hmax : ∀ w : V, w ∉ S → ¬ G.IsKLGrundySeq k (S ++ [w])) :
    0 < S.length ∧ ∃ (hpos : 0 < S.length) (y : V),
      y ≠ S[S.length - 1] ∧ G.Adj (S[S.length - 1]) y ∧
      ({j : Fin S.length | j.1 < S.length - 1 ∧ y ∈ G.neighborSet S[j]}).ncard = k - 1 ∧
      ({j : Fin S.length | y ∈ G.neighborSet S[j]}).ncard = k := by
  have hpos : 0 < S.length := isKLGrundySeq_length_pos_of_maximal hk1 hS hmax
  exact ⟨hpos, hpos, lem_dregular hreg hkd hS hmax hpos⟩

/-- Boundary check for `lem_dregular` at `k = 0`: no nonempty `0-L`-sequence exists. -/
theorem isKLGrundySeq_zero_eq_nil {V : Type*} (G : SimpleGraph V) (S : List V) :
    G.IsKLGrundySeq 0 S ↔ S = [] :=
  G.isKLGrundySeq_zero_iff S

/-- **Theorem (`Main.tex:526–528`)**: degree-based upper bound
$\gamma_{\mathrm{gr}}^{L, k}(Q_d) \le 2^d - d + k$ for all `d, k : ℕ`. -/
theorem thm_Lcube_upper (d k : ℕ) :
    (hypercubeGraph d).kLGrundyDominationNumber k ≤ 2 ^ d - d + k := by
  have hup := isRegularOfDegree_kLGrundyDominationNumber_le (isRegularOfDegree_hypercubeGraph d) k
  simpa [Nat.card_eq_fintype_card, Fintype.card_bool, Fintype.card_fin] using hup

private lemma nat_lt_two_pow (d : ℕ) : d < 2 ^ d := by
  induction d with
  | zero => decide
  | succ n ih =>
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    rw [pow_succ]
    omega

/-- Exact evaluation (`Main.tex:514`): for `d > 2`,
$\gamma_{\mathrm{gr}}^{L, d - 1}(Q_d) = 2^d - 1$. -/
theorem kLGrundyDominationNumber_hypercubeGraph_sub_one {d : ℕ} (hd : 2 < d) :
    (hypercubeGraph d).kLGrundyDominationNumber (d - 1) = 2 ^ d - 1 := by
  have hup := thm_Lcube_upper d (d - 1)
  have hlt := nat_lt_two_pow d
  have hlow := thm_Lcube_nat (by omega : 2 ≤ d) (by omega : 1 ≤ d - 1) (by omega : d - 1 ≤ d)
  rw [ite_eq_left_iff.mpr (fun _ ↦ by omega), show d - (d - 1) - 1 = 0 by omega, pow_zero] at hlow
  omega

/-- Exact evaluation (`Main.tex:514`): for `d > 2`,
$\gamma_{\mathrm{gr}}^{L, d - 2}(Q_d) = 2^d - 2$. -/
theorem kLGrundyDominationNumber_hypercubeGraph_sub_two {d : ℕ} (hd : 2 < d) :
    (hypercubeGraph d).kLGrundyDominationNumber (d - 2) = 2 ^ d - 2 := by
  have hup := thm_Lcube_upper d (d - 2)
  have hlt := nat_lt_two_pow d
  have hlow := thm_Lcube_nat (by omega : 2 ≤ d) (by omega : 1 ≤ d - 2) (by omega : d - 2 ≤ d)
  rw [ite_eq_left_iff.mpr (fun _ ↦ by omega), show d - (d - 2) - 1 = 1 by omega, pow_one] at hlow
  omega

/-- **Proposition (`Main.tex:513–515`)**: for `d > 2`, $\gamma_{\mathrm{gr}}^{L, d - 1}(Q_d) =
2^d - 1$ and $\gamma_{\mathrm{gr}}^{L, d - 2}(Q_d) = 2^d - 2$. -/
theorem prop_Lcube_sub_one_sub_two {d : ℕ} (hd : 2 < d) :
    (hypercubeGraph d).kLGrundyDominationNumber (d - 1) = 2 ^ d - 1 ∧
      (hypercubeGraph d).kLGrundyDominationNumber (d - 2) = 2 ^ d - 2 :=
  ⟨kLGrundyDominationNumber_hypercubeGraph_sub_one hd,
    kLGrundyDominationNumber_hypercubeGraph_sub_two hd⟩

/-- Ceiling-expression form of `prop_Lcube_sub_one_sub_two` (`Main.tex:513–515`): for `d > 2`,
$\gamma_{\mathrm{gr}}^{L, d - 1}(Q_d) = \lceil 2^d - 2^{d - (d - 1 + 1)} \rceil = 2^d - 1$ and
$\gamma_{\mathrm{gr}}^{L, d - 2}(Q_d) = \lceil 2^d - 2^{d - (d - 2 + 1)} \rceil = 2^d - 2$. -/
theorem prop_Lcube_sub_one_sub_two_ceil {d : ℕ} (hd : 2 < d) :
    ((hypercubeGraph d).kLGrundyDominationNumber (d - 1) =
        Nat.ceil ((2 : ℝ) ^ d - (2 : ℝ) ^ ((d : ℤ) - ((d - 1 : ℕ) + 1 : ℤ))) ∧
      Nat.ceil ((2 : ℝ) ^ d - (2 : ℝ) ^ ((d : ℤ) - ((d - 1 : ℕ) + 1 : ℤ))) = 2 ^ d - 1) ∧
    ((hypercubeGraph d).kLGrundyDominationNumber (d - 2) =
        Nat.ceil ((2 : ℝ) ^ d - (2 : ℝ) ^ ((d : ℤ) - ((d - 2 : ℕ) + 1 : ℤ))) ∧
      Nat.ceil ((2 : ℝ) ^ d - (2 : ℝ) ^ ((d : ℤ) - ((d - 2 : ℕ) + 1 : ℤ))) = 2 ^ d - 2) := by
  have h1 := ceil_hypercube_target_eq (d := d) (k := d - 1) (by omega)
  have h2 := ceil_hypercube_target_eq (d := d) (k := d - 2) (by omega)
  rw [ite_eq_left_iff.mpr (fun _ ↦ by omega), show d - (d - 1) - 1 = 0 by omega, pow_zero] at h1
  rw [ite_eq_left_iff.mpr (fun _ ↦ by omega), show d - (d - 2) - 1 = 1 by omega, pow_one] at h2
  refine ⟨⟨?_, h1⟩, ⟨?_, h2⟩⟩
  · rw [h1, kLGrundyDominationNumber_hypercubeGraph_sub_one hd]
  · rw [h2, kLGrundyDominationNumber_hypercubeGraph_sub_two hd]

/-- Exact $Q_2$ evaluation at $k = 1$ (`Main.tex:471`):
$\gamma_{\mathrm{gr}}^{L, 1}(Q_2) = 3 = 2^2 - 2^0$. -/
theorem kLGrundyDominationNumber_hypercubeGraph_two_one :
    (hypercubeGraph 2).kLGrundyDominationNumber 1 = 3 := by
  have hlow := thm_Lcube_nat (d := 2) (k := 1) le_rfl le_rfl (by decide)
  have hup := thm_Lcube_upper 2 1
  norm_num at hlow hup
  omega

/-- Exact $Q_2$ evaluation at $k = 2$ (`Main.tex:471`):
$\gamma_{\mathrm{gr}}^{L, 2}(Q_2) = 4$. -/
theorem kLGrundyDominationNumber_hypercubeGraph_two_two :
    (hypercubeGraph 2).kLGrundyDominationNumber 2 = 4 := by
  simpa using thm_Lcube_k_eq_d (d := 2) (by decide)

/-- Exact $C_4$ evaluation at $k = 1$ (`Main.tex:471`):
$\gamma_{\mathrm{gr}}^{L, 1}(C_4) = 3 = 2^2 - 2^0$. -/
theorem kLGrundyDominationNumber_cycleGraph_four_one :
    (cycleGraph 4).kLGrundyDominationNumber 1 = 3 := by
  rw [← hypercubeGraph_two_iso_cycleGraph_four.kLGrundyDominationNumber_eq 1]
  exact kLGrundyDominationNumber_hypercubeGraph_two_one

/-- Exact $C_4$ evaluation at $k = 2$ (`Main.tex:471`):
$\gamma_{\mathrm{gr}}^{L, 2}(C_4) = 4 = \lceil 2^2 - 2^{2 - 3} \rceil$. -/
theorem kLGrundyDominationNumber_cycleGraph_four_two :
    (cycleGraph 4).kLGrundyDominationNumber 2 = 4 := by
  rw [← hypercubeGraph_two_iso_cycleGraph_four.kLGrundyDominationNumber_eq 2]
  exact kLGrundyDominationNumber_hypercubeGraph_two_two

end RegularAndUpper

end Papers.arxiv_2212_09861
