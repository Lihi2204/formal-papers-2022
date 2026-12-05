module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Berg, Or Ordentlich, Ofer Shayevitz,
   "On The Memory Complexity of Uniformity Testing", arXiv:2206.09395 (v1),
   https://arxiv.org/abs/2206.09395. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.Unichain
public import PaperLib.Probability.ProbabilityMassFunction.Basic

/-!
# Problem Setup, Carriers, and Minimax Memory Complexity for Uniformity Testing

This module formalizes Section 1 and Section 3.1 of `uniformity.tex`
(`arXiv:2206.09395v1`) under standard Lean axioms: discrete distributions over $\mathrm{Fin}\,n$,
the uniform distribution, the composite alternative hypothesis sets, pairwise conditional
probabilities, $\ell^k$ norms, collision probability, deterministic and randomized $S$-state
uniformity testers, induced Markov transition matrices, asymptotic Cesàro error probabilities, and
the minimax memory complexity $S^*(n, \varepsilon)$.

## Main declarations

- `Papers.«arxiv-2206.09395».uniformDist`, `Papers.«arxiv-2206.09395».isProbDist_uniformDist`:
  the uniform distribution $u_i = 1 / n$ on $\mathrm{Fin}\,n$.
- `Papers.«arxiv-2206.09395».altHypothesisSet`, `Papers.«arxiv-2206.09395».altHypothesisSetGe`,
  `Papers.«arxiv-2206.09395».altHypothesisSet_nonempty`:
  composite alternative sets $\Theta = \{q : d_{\mathrm{TV}}(q, u) > \varepsilon\}$ and
  $\{q : d_{\mathrm{TV}}(q, u) \ge \varepsilon\}$, with non-emptiness witness on
  $\varepsilon < 1 - 1 / n$.
- `Papers.«arxiv-2206.09395».condPairProb`, `Papers.«arxiv-2206.09395».lpNormVec`,
  `Papers.«arxiv-2206.09395».collisionProb`: pairwise conditional probability
  $p_i^{(i, j)} = p_i / (p_i + p_j)$, vector $\ell^k$ norm $\|p\|_k$, and collision probability
  $\mathrm{C}_{\mathrm{oll}}(p) = \sum_i p_i^2$.
- `Papers.«arxiv-2206.09395».DetUniformityTester`, `Papers.«arxiv-2206.09395».RandUniformityTester`,
  `Papers.«arxiv-2206.09395».RandUniformityTester.inducedMatrix`,
  `Papers.«arxiv-2206.09395».RandUniformityTester.cesaroDecisionProb`,
  `Papers.«arxiv-2206.09395».RandUniformityTester.asymptoticDecisionProb`,
  `Papers.«arxiv-2206.09395».RandUniformityTester.errorProbH0`,
  `Papers.«arxiv-2206.09395».RandUniformityTester.errorProbH1`:
  deterministic and randomized $S$-state uniformity testers and their asymptotic Type-I/II errors.
- `Papers.«arxiv-2206.09395».detMinimaxMemory`, `Papers.«arxiv-2206.09395».randMinimaxMemory`:
  deterministic and randomized minimax memory complexities $S^*(n, \varepsilon)$.

## Source correspondence

Source file: `uniformity.tex` (`arXiv:2206.09395v1`):
- Section 1 (lines 78–112, eqs. `\label{eq:init}`, `\label{eq:evolution}`, `\label{eq:pefd}`):
  `uniformDist`, `altHypothesisSet`, `DetUniformityTester`, `RandUniformityTester`,
  `errorProbH0`, `errorProbH1`, `detMinimaxMemory`, `randMinimaxMemory`.
- Section 3.1 (lines 127–129): `condPairProb`, `lpNormVec`, `collisionProb`,
  `tvDistVec_eq_half_lpNormVec_one`, `collisionProb_eq_lpNormVec_two_sq`.
-/

public section

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2206_09395

/-! ### 1. Discrete distributions, uniform distribution, norms, and collision probability -/

/-- The discrete uniform distribution $u$ on $\mathrm{Fin}\,n$, assigning mass $1 / n$ to each
element. -/
noncomputable def uniformDist (n : ℕ) : Fin n → ℝ :=
  fun _ ↦ 1 / (n : ℝ)

/-- Unfolding formula for `uniformDist`. -/
theorem uniformDist_def (n : ℕ) :
    uniformDist n = fun _ : Fin n ↦ 1 / (n : ℝ) := by rfl

/-- Pointwise evaluation of `uniformDist`. -/
@[simp, grind =]
theorem uniformDist_apply (n : ℕ) (i : Fin n) :
    uniformDist n i = 1 / (n : ℝ) := by rfl

/-- Every coordinate of `uniformDist n` is nonnegative. -/
theorem uniformDist_nonneg (n : ℕ) (i : Fin n) :
    0 ≤ uniformDist n i := by
  rw [uniformDist_apply]; positivity

/-- For any positive alphabet size $n$, the coordinates of `uniformDist n` sum to $1$. -/
theorem sum_uniformDist (n : ℕ) [NeZero n] :
    ∑ i : Fin n, uniformDist n i = 1 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp [uniformDist_apply, hn]

/-- For any positive alphabet size $n$, `uniformDist n` is a valid probability distribution. -/
theorem isProbDist_uniformDist (n : ℕ) [NeZero n] :
    IsProbDist (uniformDist n) :=
  isProbDist_iff.mpr ⟨uniformDist_nonneg n, sum_uniformDist n⟩

/-- The strict composite alternative hypothesis set
$\Theta = \{q : \mathrm{IsProbDist}(q) \wedge d_{\mathrm{TV}}(q, u) > \varepsilon\}$. -/
def altHypothesisSet (n : ℕ) (ε : ℝ) : Set (Fin n → ℝ) :=
  {q | IsProbDist q ∧ ε < tvDistVec q (uniformDist n)}

/-- Unfolding formula for `altHypothesisSet`. -/
theorem altHypothesisSet_def (n : ℕ) (ε : ℝ) :
    altHypothesisSet n ε = {q | IsProbDist q ∧ ε < tvDistVec q (uniformDist n)} := by rfl

/-- Membership characterization for `altHypothesisSet`. -/
@[simp, grind =]
theorem mem_altHypothesisSet_iff {n : ℕ} {ε : ℝ} {q : Fin n → ℝ} :
    q ∈ altHypothesisSet n ε ↔ IsProbDist q ∧ ε < tvDistVec q (uniformDist n) := by rfl

/-- The non-strict composite alternative hypothesis set
$\{q : \mathrm{IsProbDist}(q) \wedge d_{\mathrm{TV}}(q, u) \ge \varepsilon\}$. -/
def altHypothesisSetGe (n : ℕ) (ε : ℝ) : Set (Fin n → ℝ) :=
  {q | IsProbDist q ∧ ε ≤ tvDistVec q (uniformDist n)}

/-- Unfolding formula for `altHypothesisSetGe`. -/
theorem altHypothesisSetGe_def (n : ℕ) (ε : ℝ) :
    altHypothesisSetGe n ε = {q | IsProbDist q ∧ ε ≤ tvDistVec q (uniformDist n)} := by rfl

/-- Membership characterization for `altHypothesisSetGe`. -/
@[simp, grind =]
theorem mem_altHypothesisSetGe_iff {n : ℕ} {ε : ℝ} {q : Fin n → ℝ} :
    q ∈ altHypothesisSetGe n ε ↔ IsProbDist q ∧ ε ≤ tvDistVec q (uniformDist n) := by rfl

/-- The strict alternative hypothesis set is contained in the non-strict alternative set. -/
theorem altHypothesisSet_subset_altHypothesisSetGe (n : ℕ) (ε : ℝ) :
    altHypothesisSet n ε ⊆ altHypothesisSetGe n ε := by
  intro _ ⟨hq, hε⟩; exact ⟨hq, hε.le⟩

/-- Antitonicity of `altHypothesisSet` in the distance threshold $\varepsilon$. -/
theorem altHypothesisSet_subset_of_le (n : ℕ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    altHypothesisSet n ε₂ ⊆ altHypothesisSet n ε₁ := by
  intro _ ⟨hq, hlt⟩; exact ⟨hq, hε.trans_lt hlt⟩

/-- Total variation distance between a Dirac point mass `Pi.single i₀ 1` and `uniformDist n` equals
$1 - 1 / n$. -/
theorem tvDistVec_pi_single_uniformDist {n : ℕ} [NeZero n] (i₀ : Fin n) :
    tvDistVec (Pi.single i₀ (1 : ℝ)) (uniformDist n) = 1 - 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have h1n_le : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀
    (by exact_mod_cast NeZero.pos n) hn_pos.le
  rw [tvDistVec_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  have h0 : |(Pi.single i₀ (1 : ℝ) : Fin n → ℝ) i₀ - uniformDist n i₀| = 1 - 1 / (n : ℝ) := by
    rw [Pi.single_eq_same, uniformDist_apply, abs_of_nonneg (by linarith)]
  have hrest :
      ∑ i ∈ Finset.univ.erase i₀, |(Pi.single i₀ (1 : ℝ) : Fin n → ℝ) i - uniformDist n i| =
        (((n : ℝ) - 1) * (1 / (n : ℝ))) := by
    have hcongr :
        ∑ i ∈ Finset.univ.erase i₀, |(Pi.single i₀ (1 : ℝ) : Fin n → ℝ) i - uniformDist n i| =
          ∑ _i ∈ Finset.univ.erase i₀, (1 / (n : ℝ)) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), uniformDist_apply, zero_sub, abs_neg,
          abs_of_pos (by positivity)]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (NeZero.pos n), Nat.cast_one]
  rw [h0, hrest]; field_simp [hn_pos.ne']; ring

/-- Whenever $n \ge 1$ and $\varepsilon < 1 - 1 / n$, `altHypothesisSet n ε` is nonempty
(witnessed by the Dirac mass on coordinate $0$). -/
theorem altHypothesisSet_nonempty {n : ℕ} [NeZero n] {ε : ℝ} (hε : ε < 1 - 1 / (n : ℝ)) :
    (altHypothesisSet n ε).Nonempty := by
  refine ⟨Pi.single (0 : Fin n) (1 : ℝ), ?_⟩
  rw [mem_altHypothesisSet_iff]
  exact ⟨isProbDist_pi_single 0, by rwa [tvDistVec_pi_single_uniformDist 0]⟩

/-- The conditional probability $p_i^{(i, j)} = p_i / (p_i + p_j)$ of symbol $i$ restricted to the
pair $\{i, j\}$. -/
noncomputable def condPairProb {n : ℕ} (p : Fin n → ℝ) (i j : Fin n) : ℝ :=
  p i / (p i + p j)

/-- Unfolding formula for `condPairProb`. -/
theorem condPairProb_def {n : ℕ} (p : Fin n → ℝ) (i j : Fin n) :
    condPairProb p i j = p i / (p i + p j) := by rfl

/-- Evaluation of `condPairProb`. -/
@[simp, grind =]
theorem condPairProb_apply {n : ℕ} (p : Fin n → ℝ) (i j : Fin n) :
    condPairProb p i j = p i / (p i + p j) := by rfl

/-- Symmetry of the denominator in `condPairProb`: $p_i / (p_j + p_i) = p_i^{(i, j)}$. -/
theorem condPairProb_comm_denom {n : ℕ} (p : Fin n → ℝ) (i j : Fin n) :
    p i / (p j + p i) = condPairProb p i j := by
  rw [condPairProb_apply, add_comm]

/-- Nonnegativity of `condPairProb` when $p_i \ge 0$ and $p_j \ge 0$. -/
theorem condPairProb_nonneg {n : ℕ} {p : Fin n → ℝ} {i j : Fin n}
    (hi : 0 ≤ p i) (hj : 0 ≤ p j) : 0 ≤ condPairProb p i j := by
  rw [condPairProb_apply]; positivity

/-- Upper bound $p_i^{(i, j)} \le 1$ when $p_i \ge 0$ and $p_j \ge 0$. -/
theorem condPairProb_le_one {n : ℕ} {p : Fin n → ℝ} {i j : Fin n}
    (hi : 0 ≤ p i) (hj : 0 ≤ p j) : condPairProb p i j ≤ 1 := by
  rw [condPairProb_apply]
  rcases eq_or_lt_of_le (add_nonneg hi hj) with hzero | hpos
  · rw [← hzero, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).mpr (le_add_of_nonneg_right hj)

/-- Complementary pairwise conditional probabilities sum to $1$ whenever $p_i + p_j \neq 0$. -/
theorem condPairProb_add_condPairProb_swap {n : ℕ} {p : Fin n → ℝ} {i j : Fin n}
    (h : p i + p j ≠ 0) : condPairProb p i j + condPairProb p j i = 1 := by
  rw [condPairProb_apply, condPairProb_apply, add_comm (p j) (p i), ← add_div, div_self h]

/-- Self-conditional probability $p_i^{(i, i)} = 1 / 2$ whenever $p_i \neq 0$. -/
theorem condPairProb_self {n : ℕ} {p : Fin n → ℝ} {i : Fin n} (h : p i ≠ 0) :
    condPairProb p i i = 1 / 2 := by
  rw [condPairProb_apply, show p i + p i = 2 * p i by ring, div_mul_eq_div_div_swap, div_self h]

/-- Under `uniformDist n` ($n \neq 0$), every pairwise conditional probability equals $1 / 2$. -/
theorem condPairProb_uniformDist (n : ℕ) [NeZero n] (i j : Fin n) :
    condPairProb (uniformDist n) i j = 1 / 2 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hu : uniformDist n i ≠ 0 := by rw [uniformDist_apply]; exact one_div_ne_zero hn
  simpa [condPairProb_apply, uniformDist_apply] using condPairProb_self hu

/-- The $\ell^k$ expression $\|p\|_k = (\sum_{i=1}^n |p_i|^k)^{1/k}$ of $p : \mathrm{Fin}\,n \to
\mathbb{R}$. -/
noncomputable def lpNormVec {n : ℕ} (k : ℝ) (p : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, |p i| ^ k) ^ (1 / k)

/-- Unfolding formula for `lpNormVec`. -/
theorem lpNormVec_def {n : ℕ} (k : ℝ) (p : Fin n → ℝ) :
    lpNormVec k p = (∑ i : Fin n, |p i| ^ k) ^ (1 / k) := by rfl

/-- Evaluation of `lpNormVec`. -/
@[simp, grind =]
theorem lpNormVec_apply {n : ℕ} (k : ℝ) (p : Fin n → ℝ) :
    lpNormVec k p = (∑ i : Fin n, |p i| ^ k) ^ (1 / k) := by rfl

/-- For $k = 1$, `lpNormVec 1 p` is the $\ell^1$ sum $\sum_{i=1}^n |p_i|$. -/
theorem lpNormVec_one_eq_sum_abs {n : ℕ} (p : Fin n → ℝ) :
    lpNormVec 1 p = ∑ i : Fin n, |p i| := by simp [lpNormVec_apply]

/-- Total variation distance is half the $\ell^1$ norm:
$d_{\mathrm{TV}}(p, q) = \frac{1}{2}\|p - q\|_1$. -/
theorem tvDistVec_eq_half_lpNormVec_one {n : ℕ} (p q : Fin n → ℝ) :
    tvDistVec p q = (1 / 2 : ℝ) * lpNormVec 1 (p - q) := by simp [tvDistVec_apply]

/-- The collision probability $\mathrm{C}_{\mathrm{oll}}(p) = \sum_{i=1}^n p_i^2$ of
$p : \mathrm{Fin}\,n \to \mathbb{R}$. -/
def collisionProb {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (p i) ^ 2

/-- Unfolding formula for `collisionProb`. -/
theorem collisionProb_def {n : ℕ} (p : Fin n → ℝ) :
    collisionProb p = ∑ i : Fin n, (p i) ^ 2 := by rfl

/-- Nonnegativity of the collision probability. -/
theorem collisionProb_nonneg {n : ℕ} (p : Fin n → ℝ) :
    0 ≤ collisionProb p := by rw [collisionProb_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Collision probability equals squared $\ell^2$ norm:
$\mathrm{C}_{\mathrm{oll}}(p) = \|p\|_2^2$. -/
theorem collisionProb_eq_lpNormVec_two_sq {n : ℕ} (p : Fin n → ℝ) :
    collisionProb p = (lpNormVec 2 p) ^ 2 := by
  rw [collisionProb_def, lpNormVec_apply]
  have hnonneg : 0 ≤ ∑ i : Fin n, |p i| ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hsum : ∑ i : Fin n, (p i) ^ 2 = ∑ i : Fin n, |p i| ^ (2 : ℝ) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← sq_abs (p i), ← Real.rpow_natCast |p i| 2]; norm_num
  rw [hsum, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hnonneg]; norm_num

/-- Collision probability of `uniformDist n` ($n \neq 0$) is $1 / n$. -/
@[simp, grind =]
theorem collisionProb_uniformDist (n : ℕ) [NeZero n] :
    collisionProb (uniformDist n) = 1 / (n : ℝ) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [collisionProb_def]
  simp only [uniformDist_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-! ### 2. Finite-state uniformity testers, induced Markov chains, and asymptotic error -/

/-- A deterministic $S$-state uniformity tester over alphabet $\mathrm{Fin}\,n$, consisting of an
initial memory state `sInit : Fin S`, a time-invariant state transition function
`step : Fin S → Fin n → Fin S`, and a binary decision rule `decide : Fin S → Bool` (`false` for
$\mathcal{H}_0$, `true` for $\mathcal{H}_1$). -/
@[ext]
structure DetUniformityTester (S n : ℕ) where
  /-- Initial memory state $s_{\mathrm{init}} \in [S]$. -/
  sInit : Fin S
  /-- Deterministic state transition function $f : [S] \times [n] \to [S]$. -/
  step : Fin S → Fin n → Fin S
  /-- Binary decision rule $d : [S] \to \{\mathcal{H}_0, \mathcal{H}_1\}$ (`false` for
  $\mathcal{H}_0$, `true` for $\mathcal{H}_1$). -/
  decide : Fin S → Bool

/-- A randomized $S$-state uniformity tester over alphabet $\mathrm{Fin}\,n$, specified by an
initial memory state `sInit : Fin S`, transition probabilities `transProb (i, j) m`
($A_{(i, j), m} \in [0, 1]$) on input symbol $m \in \mathrm{Fin}\,n$, and a binary decision rule
`decide : Fin S → Bool`. -/
@[ext]
structure RandUniformityTester (S n : ℕ) where
  /-- Initial memory state $s_{\mathrm{init}} \in [S]$. -/
  sInit : Fin S
  /-- Transition probability table $A_{(i, j), m}$ from state $i$ to state $j$ on symbol $m$. -/
  transProb : (Fin S × Fin S) → Fin n → ℝ
  /-- Binary decision rule $d : [S] \to \{\mathcal{H}_0, \mathcal{H}_1\}$ (`false` for
  $\mathcal{H}_0$, `true` for $\mathcal{H}_1$). -/
  decide : Fin S → Bool
  /-- Entrywise nonnegativity of transition probabilities. -/
  transProb_nonneg : ∀ i j m, 0 ≤ transProb (i, j) m
  /-- For each state $i$ and symbol $m$, transition probabilities to next states $j$ sum to $1$. -/
  sum_transProb_eq_one : ∀ i m, ∑ j : Fin S, transProb (i, j) m = 1

/-- Canonical embedding of a deterministic $S$-state tester as a randomized $S$-state tester. -/
def DetUniformityTester.toRandTester {S n : ℕ} (T : DetUniformityTester S n) :
    RandUniformityTester S n where
  sInit := T.sInit
  transProb := fun (i, j) m ↦ if T.step i m = j then 1 else 0
  decide := T.decide
  transProb_nonneg := by intro i j m; dsimp; split_ifs <;> norm_num
  sum_transProb_eq_one := by intro i m; dsimp; simp

/-- `toRandTester` preserves the initial state. -/
@[simp, grind =]
theorem DetUniformityTester.toRandTester_sInit {S n : ℕ} (T : DetUniformityTester S n) :
    T.toRandTester.sInit = T.sInit := by rfl

/-- `toRandTester` preserves the decision function. -/
@[simp, grind =]
theorem DetUniformityTester.toRandTester_decide {S n : ℕ} (T : DetUniformityTester S n) :
    T.toRandTester.decide = T.decide := by rfl

/-- Evaluation of the transition probability table of `T.toRandTester`. -/
@[simp, grind =]
theorem DetUniformityTester.toRandTester_transProb {S n : ℕ} (T : DetUniformityTester S n)
    (i j : Fin S) (m : Fin n) :
    T.toRandTester.transProb (i, j) m = if T.step i m = j then 1 else 0 := by rfl

/-- The Markov transition matrix $\mathbf{P}(p) \in \mathbb{R}^{S \times S}$ induced on a randomized
tester $T$ by $p : \mathrm{Fin}\,n \to \mathbb{R}$, with entry
$\mathbf{P}(p)_{i, j} = \sum_{m=1}^n A_{(i, j), m}\,p_m$. -/
def RandUniformityTester.inducedMatrix {S n : ℕ} (T : RandUniformityTester S n)
    (p : Fin n → ℝ) : Matrix (Fin S) (Fin S) ℝ :=
  Matrix.of fun i j ↦ ∑ m : Fin n, T.transProb (i, j) m * p m

/-- Unfolding formula for `RandUniformityTester.inducedMatrix`. -/
theorem RandUniformityTester.inducedMatrix_def {S n : ℕ} (T : RandUniformityTester S n)
    (p : Fin n → ℝ) :
    T.inducedMatrix p = Matrix.of fun i j ↦ ∑ m : Fin n, T.transProb (i, j) m * p m := by rfl

/-- Entrywise evaluation of `RandUniformityTester.inducedMatrix`. -/
@[simp, grind =]
theorem RandUniformityTester.inducedMatrix_apply {S n : ℕ} (T : RandUniformityTester S n)
    (p : Fin n → ℝ) (i j : Fin S) :
    T.inducedMatrix p i j = ∑ m : Fin n, T.transProb (i, j) m * p m := by rfl

/-- For any probability distribution $p$, `T.inducedMatrix p` is row-stochastic. -/
theorem RandUniformityTester.isStochasticMatrix_inducedMatrix {S n : ℕ}
    (T : RandUniformityTester S n) {p : Fin n → ℝ} (hp : IsProbDist p) :
    IsStochasticMatrix (T.inducedMatrix p) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [inducedMatrix_apply]
    exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (T.transProb_nonneg i j m) (hp.nonneg m)
  · simp only [inducedMatrix_apply]; rw [Finset.sum_comm]
    calc ∑ m : Fin n, ∑ j : Fin S, T.transProb (i, j) m * p m
        = ∑ m : Fin n, (∑ j : Fin S, T.transProb (i, j) m) * p m :=
          Finset.sum_congr rfl fun m _ ↦ (Finset.sum_mul ..).symm
      _ = ∑ m : Fin n, p m :=
          Finset.sum_congr rfl fun m _ ↦ by rw [T.sum_transProb_eq_one i m, one_mul]
      _ = 1 := hp.sum_eq_one

/-- For every step $t \in \mathbb{N}$ and probability distribution $p$, `(T.inducedMatrix p) ^ t` is
row-stochastic. -/
theorem RandUniformityTester.isStochasticMatrix_inducedMatrix_pow {S n : ℕ}
    (T : RandUniformityTester S n) {p : Fin n → ℝ} (hp : IsProbDist p) (t : ℕ) :
    IsStochasticMatrix (T.inducedMatrix p ^ t) := by
  rw [isStochasticMatrix_iff_mem_rowStochastic]
  exact Submonoid.pow_mem (rowStochastic ℝ (Fin S))
    ((isStochasticMatrix_iff_mem_rowStochastic _).mp (T.isStochasticMatrix_inducedMatrix hp)) t

/-- The Markov transition matrix induced on a deterministic tester $T$ by $p$. -/
def DetUniformityTester.inducedMatrix {S n : ℕ} (T : DetUniformityTester S n)
    (p : Fin n → ℝ) : Matrix (Fin S) (Fin S) ℝ :=
  T.toRandTester.inducedMatrix p

/-- Unfolding formula for `DetUniformityTester.inducedMatrix`. -/
theorem DetUniformityTester.inducedMatrix_def {S n : ℕ} (T : DetUniformityTester S n)
    (p : Fin n → ℝ) : T.inducedMatrix p = T.toRandTester.inducedMatrix p := by rfl

/-- Entrywise evaluation of `DetUniformityTester.inducedMatrix`. -/
@[simp, grind =]
theorem DetUniformityTester.inducedMatrix_apply {S n : ℕ} (T : DetUniformityTester S n)
    (p : Fin n → ℝ) (i j : Fin S) :
    T.inducedMatrix p i j =
      ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ T.step i m = j), p m := by
  rw [inducedMatrix_def, RandUniformityTester.inducedMatrix_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [toRandTester_transProb]; split_ifs <;> ring

/-- For any probability distribution $p$, `T.inducedMatrix p` is row-stochastic. -/
theorem DetUniformityTester.isStochasticMatrix_inducedMatrix {S n : ℕ}
    (T : DetUniformityTester S n) {p : Fin n → ℝ} (hp : IsProbDist p) :
    IsStochasticMatrix (T.inducedMatrix p) := by
  rw [inducedMatrix_def]; exact T.toRandTester.isStochasticMatrix_inducedMatrix hp

/-- Probability $\Pr(d(M_t) = b \mid X_1, \ldots \stackrel{\mathrm{i.i.d.}}{\sim} p)$ at step
$t$. -/
def RandUniformityTester.stepDecisionProb {S n : ℕ} (T : RandUniformityTester S n)
    (p : Fin n → ℝ) (b : Bool) (t : ℕ) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin S ↦ T.decide s = b), ((T.inducedMatrix p ^ t) T.sInit s)

/-- Unfolding formula for `RandUniformityTester.stepDecisionProb`. -/
theorem RandUniformityTester.stepDecisionProb_def {S n : ℕ} (T : RandUniformityTester S n)
    (p : Fin n → ℝ) (b : Bool) (t : ℕ) :
    T.stepDecisionProb p b t =
      ∑ s ∈ Finset.univ.filter (fun s : Fin S ↦ T.decide s = b),
        ((T.inducedMatrix p ^ t) T.sInit s) := by rfl

/-- Nonnegativity of `stepDecisionProb` when $p$ is a probability distribution. -/
theorem RandUniformityTester.stepDecisionProb_nonneg {S n : ℕ} (T : RandUniformityTester S n)
    {p : Fin n → ℝ} (hp : IsProbDist p) (b : Bool) (t : ℕ) :
    0 ≤ T.stepDecisionProb p b t := by
  rw [stepDecisionProb_def]
  exact Finset.sum_nonneg fun s _ ↦ (T.isStochasticMatrix_inducedMatrix_pow hp t).nonneg T.sInit s

/-- At any time $t$, decision probabilities for `true` and `false` sum to $1$. -/
theorem RandUniformityTester.stepDecisionProb_true_add_stepDecisionProb_false {S n : ℕ}
    (T : RandUniformityTester S n) {p : Fin n → ℝ} (hp : IsProbDist p) (t : ℕ) :
    T.stepDecisionProb p true t + T.stepDecisionProb p false t = 1 := by
  simp only [stepDecisionProb_def]
  have hcompl : Finset.univ.filter (fun s : Fin S ↦ T.decide s = false) =
      (Finset.univ.filter (fun s : Fin S ↦ T.decide s = true))ᶜ := by ext s; simp
  rw [hcompl, Finset.sum_add_sum_compl]
  exact (T.isStochasticMatrix_inducedMatrix_pow hp t).row_sum T.sInit

/-- Upper bound `stepDecisionProb ≤ 1` when $p$ is a probability distribution. -/
theorem RandUniformityTester.stepDecisionProb_le_one {S n : ℕ} (T : RandUniformityTester S n)
    {p : Fin n → ℝ} (hp : IsProbDist p) (b : Bool) (t : ℕ) :
    T.stepDecisionProb p b t ≤ 1 := by
  have hsum := T.stepDecisionProb_true_add_stepDecisionProb_false hp t
  cases b
  · linarith [T.stepDecisionProb_nonneg hp true t]
  · linarith [T.stepDecisionProb_nonneg hp false t]

/-- The $N$-step Cesàro average decision probability
$\frac{1}{N}\sum_{t=1}^N \Pr(d(M_t) = b \mid X_1, \ldots \sim p)$. -/
noncomputable def RandUniformityTester.cesaroDecisionProb {S n : ℕ}
    (T : RandUniformityTester S n) (p : Fin n → ℝ) (b : Bool) (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ t ∈ Finset.Icc 1 N, T.stepDecisionProb p b t

/-- Unfolding formula for `RandUniformityTester.cesaroDecisionProb`. -/
theorem RandUniformityTester.cesaroDecisionProb_def {S n : ℕ}
    (T : RandUniformityTester S n) (p : Fin n → ℝ) (b : Bool) (N : ℕ) :
    T.cesaroDecisionProb p b N =
      (1 / (N : ℝ)) * ∑ t ∈ Finset.Icc 1 N, T.stepDecisionProb p b t := by rfl

/-- Stationary type-I error probability $\sum_{s : d(s) = \mathcal{H}_1} \pi_s$. -/
def RandUniformityTester.stationaryErrorH0 {S n : ℕ} (T : RandUniformityTester S n)
    (π : Fin S → ℝ) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin S ↦ T.decide s = true), π s

/-- Unfolding formula for `RandUniformityTester.stationaryErrorH0`. -/
theorem RandUniformityTester.stationaryErrorH0_def {S n : ℕ} (T : RandUniformityTester S n)
    (π : Fin S → ℝ) :
    T.stationaryErrorH0 π =
      ∑ s ∈ Finset.univ.filter (fun s : Fin S ↦ T.decide s = true), π s := by rfl

/-- Stationary type-II error probability $\sum_{s : d(s) = \mathcal{H}_0} \pi_s$. -/
def RandUniformityTester.stationaryErrorH1 {S n : ℕ} (T : RandUniformityTester S n)
    (π : Fin S → ℝ) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s : Fin S ↦ T.decide s = false), π s

/-- Unfolding formula for `RandUniformityTester.stationaryErrorH1`. -/
theorem RandUniformityTester.stationaryErrorH1_def {S n : ℕ} (T : RandUniformityTester S n)
    (π : Fin S → ℝ) :
    T.stationaryErrorH1 π =
      ∑ s ∈ Finset.univ.filter (fun s : Fin S ↦ T.decide s = false), π s := by rfl

/-- Complementary error identity: if $\sum_s \pi_s = 1$, type-I and type-II stationary errors under
$\pi$ sum to $1$. -/
theorem RandUniformityTester.stationaryErrorH0_add_stationaryErrorH1 {S n : ℕ}
    (T : RandUniformityTester S n) {π : Fin S → ℝ} (hπ : ∑ s : Fin S, π s = 1) :
    T.stationaryErrorH0 π + T.stationaryErrorH1 π = 1 := by
  rw [stationaryErrorH0_def, stationaryErrorH1_def]
  have hcompl : Finset.univ.filter (fun s : Fin S ↦ T.decide s = false) =
      (Finset.univ.filter (fun s : Fin S ↦ T.decide s = true))ᶜ := by ext s; simp
  rw [hcompl, Finset.sum_add_sum_compl]; exact hπ

/-- Under any distribution $\pi$ with $\sum_s \pi_s = 1$,
$\max(\mathrm{stationaryErrorH0}(\pi), \mathrm{stationaryErrorH1}(\pi)) \ge 1 / 2$. -/
theorem RandUniformityTester.half_le_max_stationaryError {S n : ℕ}
    (T : RandUniformityTester S n) {π : Fin S → ℝ} (hπ : ∑ s : Fin S, π s = 1) :
    (1 / 2 : ℝ) ≤ max (T.stationaryErrorH0 π) (T.stationaryErrorH1 π) := by
  have hsum := T.stationaryErrorH0_add_stationaryErrorH1 hπ
  rcases le_total (T.stationaryErrorH0 π) (T.stationaryErrorH1 π) with hle | hle
  · rw [max_eq_right hle]; linarith
  · rw [max_eq_left hle]; linarith

/-- The asymptotic Cesàro decision probability
$\lim_{N \to \infty} \frac{1}{N}\sum_{t=1}^N \Pr(d(M_t) = b \mid X_1, \ldots \sim p)$. -/
noncomputable def RandUniformityTester.asymptoticDecisionProb {S n : ℕ}
    (T : RandUniformityTester S n) (p : Fin n → ℝ) (b : Bool) : ℝ :=
  limUnder atTop (fun N : ℕ ↦ T.cesaroDecisionProb p b N)

/-- Unfolding formula for `RandUniformityTester.asymptoticDecisionProb`. -/
theorem RandUniformityTester.asymptoticDecisionProb_def {S n : ℕ}
    (T : RandUniformityTester S n) (p : Fin n → ℝ) (b : Bool) :
    T.asymptoticDecisionProb p b = limUnder atTop (fun N : ℕ ↦ T.cesaroDecisionProb p b N) := by rfl

/-- Asymptotic type-I error probability $\mathsf{P_e}(T \mid \mathcal{H}_0)$ under `uniformDist n`.
-/
noncomputable def RandUniformityTester.errorProbH0 {S n : ℕ}
    (T : RandUniformityTester S n) : ℝ :=
  T.asymptoticDecisionProb (uniformDist n) true

/-- Unfolding formula for `RandUniformityTester.errorProbH0`. -/
theorem RandUniformityTester.errorProbH0_def {S n : ℕ} (T : RandUniformityTester S n) :
    T.errorProbH0 = T.asymptoticDecisionProb (uniformDist n) true := by rfl

/-- Worst-case asymptotic type-II error probability
$\mathsf{P_e}(T \mid \mathcal{H}_1) = \sup_{p \in \Theta} \lim_{N \to \infty}
\frac{1}{N}\sum_{t=1}^N \Pr(d(M_t) = \mathcal{H}_0 \mid p)$. -/
noncomputable def RandUniformityTester.errorProbH1 {S n : ℕ}
    (T : RandUniformityTester S n) (ε : ℝ) : ℝ :=
  sSup ((fun p : Fin n → ℝ ↦ T.asymptoticDecisionProb p false) '' altHypothesisSet n ε)

/-- Unfolding formula for `RandUniformityTester.errorProbH1`. -/
theorem RandUniformityTester.errorProbH1_def {S n : ℕ}
    (T : RandUniformityTester S n) (ε : ℝ) :
    T.errorProbH1 ε =
      sSup ((fun p : Fin n → ℝ ↦ T.asymptoticDecisionProb p false) '' altHypothesisSet n ε) := by
  rfl

/-- Rewriting `cesaroDecisionProb` via the $N$-step Cesàro state distribution vector. -/
theorem RandUniformityTester.cesaroDecisionProb_eq_sum_cesaroState {S n : ℕ}
    (T : RandUniformityTester S n) (p : Fin n → ℝ) (b : Bool) (N : ℕ) :
    T.cesaroDecisionProb p b N =
      ∑ s ∈ Finset.univ.filter (fun s : Fin S ↦ T.decide s = b),
        ((1 / (N : ℝ)) • ∑ t ∈ Finset.Icc 1 N, (T.inducedMatrix p ^ t) T.sInit) s := by
  rw [cesaroDecisionProb_def]
  simp only [stepDecisionProb_def, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Convergence of `cesaroDecisionProb` when the $N$-step Cesàro state distribution converges. -/
theorem RandUniformityTester.tendsto_cesaroDecisionProb_of_tendsto_cesaro {S n : ℕ}
    (T : RandUniformityTester S n) (p : Fin n → ℝ) (b : Bool) {π : Fin S → ℝ}
    (hlim : Tendsto
      (fun N : ℕ ↦ (1 / (N : ℝ)) • ∑ t ∈ Finset.Icc 1 N, (T.inducedMatrix p ^ t) T.sInit)
      atTop (𝓝 π)) :
    Tendsto (fun N : ℕ ↦ T.cesaroDecisionProb p b N)
      atTop (𝓝 (∑ s ∈ Finset.univ.filter (fun s : Fin S ↦ T.decide s = b), π s)) := by
  simp_rw [T.cesaroDecisionProb_eq_sum_cesaroState p b]
  exact tendsto_finsetSum _ fun s _ ↦ (tendsto_pi_nhds.mp hlim) s

/-- Convergence of `cesaroDecisionProb p true` to `stationaryErrorH0 π`. -/
theorem RandUniformityTester.tendsto_cesaroDecisionProb_true {S n : ℕ}
    (T : RandUniformityTester S n) (p : Fin n → ℝ) {π : Fin S → ℝ}
    (hlim : Tendsto
      (fun N : ℕ ↦ (1 / (N : ℝ)) • ∑ t ∈ Finset.Icc 1 N, (T.inducedMatrix p ^ t) T.sInit)
      atTop (𝓝 π)) :
    Tendsto (fun N : ℕ ↦ T.cesaroDecisionProb p true N) atTop (𝓝 (T.stationaryErrorH0 π)) := by
  rw [stationaryErrorH0_def]
  exact T.tendsto_cesaroDecisionProb_of_tendsto_cesaro p true hlim

/-- Convergence of `cesaroDecisionProb p false` to `stationaryErrorH1 π`. -/
theorem RandUniformityTester.tendsto_cesaroDecisionProb_false {S n : ℕ}
    (T : RandUniformityTester S n) (p : Fin n → ℝ) {π : Fin S → ℝ}
    (hlim : Tendsto
      (fun N : ℕ ↦ (1 / (N : ℝ)) • ∑ t ∈ Finset.Icc 1 N, (T.inducedMatrix p ^ t) T.sInit)
      atTop (𝓝 π)) :
    Tendsto (fun N : ℕ ↦ T.cesaroDecisionProb p false N) atTop (𝓝 (T.stationaryErrorH1 π)) := by
  rw [stationaryErrorH1_def]
  exact T.tendsto_cesaroDecisionProb_of_tendsto_cesaro p false hlim

/-- Identification `asymptoticDecisionProb p true = stationaryErrorH0 π`. -/
theorem RandUniformityTester.asymptoticDecisionProb_true_eq_stationaryErrorH0 {S n : ℕ}
    (T : RandUniformityTester S n) (p : Fin n → ℝ) {π : Fin S → ℝ}
    (hlim : Tendsto
      (fun N : ℕ ↦ (1 / (N : ℝ)) • ∑ t ∈ Finset.Icc 1 N, (T.inducedMatrix p ^ t) T.sInit)
      atTop (𝓝 π)) :
    T.asymptoticDecisionProb p true = T.stationaryErrorH0 π := by
  rw [asymptoticDecisionProb_def]
  exact (T.tendsto_cesaroDecisionProb_true p hlim).limUnder_eq

/-- Identification `asymptoticDecisionProb p false = stationaryErrorH1 π`. -/
theorem RandUniformityTester.asymptoticDecisionProb_false_eq_stationaryErrorH1 {S n : ℕ}
    (T : RandUniformityTester S n) (p : Fin n → ℝ) {π : Fin S → ℝ}
    (hlim : Tendsto
      (fun N : ℕ ↦ (1 / (N : ℝ)) • ∑ t ∈ Finset.Icc 1 N, (T.inducedMatrix p ^ t) T.sInit)
      atTop (𝓝 π)) :
    T.asymptoticDecisionProb p false = T.stationaryErrorH1 π := by
  rw [asymptoticDecisionProb_def]
  exact (T.tendsto_cesaroDecisionProb_false p hlim).limUnder_eq

/-- Algebraic bridge between $1$-indexed Cesàro sum over `Finset.Icc 1 N` and $0$-indexed sum. -/
theorem sum_Icc_one_pow_apply_eq_sum_range_vecMul {S : ℕ}
    (P : Matrix (Fin S) (Fin S) ℝ) (i : Fin S) (N : ℕ) :
    (∑ t ∈ Finset.Icc 1 N, (P ^ t) i) = ∑ k ∈ Finset.range N, (P i) ᵥ* (P ^ k) := by
  have hIcc : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIcc, Finset.sum_Ico_eq_sum_range]; simp only [Nat.add_sub_cancel]; ext s
  simp only [Finset.sum_apply, Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [pow_add, pow_one, Matrix.mul_apply]

/-- Cesàro convergence for any unichain induced matrix `hU : (T.inducedMatrix p).IsUnichain`. -/
theorem RandUniformityTester.tendsto_cesaro_Icc_of_isUnichain {S n : ℕ}
    (T : RandUniformityTester S n) (p : Fin n → ℝ) (hU : (T.inducedMatrix p).IsUnichain) :
    Tendsto
      (fun N : ℕ ↦ (1 / (N : ℝ)) • ∑ t ∈ Finset.Icc 1 N, (T.inducedMatrix p ^ t) T.sInit)
      atTop (𝓝 hU.stationary) := by
  have hrow : IsProbDist (T.inducedMatrix p T.sInit) :=
    isProbDist_iff.mpr
      ⟨fun s ↦ hU.isStochasticMatrix.nonneg T.sInit s, hU.isStochasticMatrix.row_sum T.sInit⟩
  refine (hU.tendsto_cesaro_vecMul_pow_of_isProbDist hrow).congr fun N ↦ ?_
  rw [sum_Icc_one_pow_apply_eq_sum_range_vecMul]

/-- For unichain `T.inducedMatrix p`, `asymptoticDecisionProb p true = stationaryErrorH0`. -/
theorem RandUniformityTester.asymptoticDecisionProb_true_of_isUnichain {S n : ℕ}
    (T : RandUniformityTester S n) (p : Fin n → ℝ) (hU : (T.inducedMatrix p).IsUnichain) :
    T.asymptoticDecisionProb p true = T.stationaryErrorH0 hU.stationary :=
  T.asymptoticDecisionProb_true_eq_stationaryErrorH0 p (T.tendsto_cesaro_Icc_of_isUnichain p hU)

/-- For unichain `T.inducedMatrix p`, `asymptoticDecisionProb p false = stationaryErrorH1`. -/
theorem RandUniformityTester.asymptoticDecisionProb_false_of_isUnichain {S n : ℕ}
    (T : RandUniformityTester S n) (p : Fin n → ℝ) (hU : (T.inducedMatrix p).IsUnichain) :
    T.asymptoticDecisionProb p false = T.stationaryErrorH1 hU.stationary :=
  T.asymptoticDecisionProb_false_eq_stationaryErrorH1 p (T.tendsto_cesaro_Icc_of_isUnichain p hU)

/-- Deterministic tester wrapper for `stepDecisionProb`. -/
def DetUniformityTester.stepDecisionProb {S n : ℕ} (T : DetUniformityTester S n)
    (p : Fin n → ℝ) (b : Bool) (t : ℕ) : ℝ := T.toRandTester.stepDecisionProb p b t

/-- Unfolding formula for `DetUniformityTester.stepDecisionProb`. -/
theorem DetUniformityTester.stepDecisionProb_def {S n : ℕ} (T : DetUniformityTester S n)
    (p : Fin n → ℝ) (b : Bool) (t : ℕ) :
    T.stepDecisionProb p b t = T.toRandTester.stepDecisionProb p b t := by rfl

/-- Deterministic tester wrapper for `cesaroDecisionProb`. -/
noncomputable def DetUniformityTester.cesaroDecisionProb {S n : ℕ} (T : DetUniformityTester S n)
    (p : Fin n → ℝ) (b : Bool) (N : ℕ) : ℝ := T.toRandTester.cesaroDecisionProb p b N

/-- Unfolding formula for `DetUniformityTester.cesaroDecisionProb`. -/
theorem DetUniformityTester.cesaroDecisionProb_def {S n : ℕ} (T : DetUniformityTester S n)
    (p : Fin n → ℝ) (b : Bool) (N : ℕ) :
    T.cesaroDecisionProb p b N = T.toRandTester.cesaroDecisionProb p b N := by rfl

/-- Deterministic tester wrapper for `stationaryErrorH0`. -/
def DetUniformityTester.stationaryErrorH0 {S n : ℕ} (T : DetUniformityTester S n)
    (π : Fin S → ℝ) : ℝ := T.toRandTester.stationaryErrorH0 π

/-- Unfolding formula for `DetUniformityTester.stationaryErrorH0`. -/
theorem DetUniformityTester.stationaryErrorH0_def {S n : ℕ} (T : DetUniformityTester S n)
    (π : Fin S → ℝ) : T.stationaryErrorH0 π = T.toRandTester.stationaryErrorH0 π := by rfl

/-- Deterministic tester wrapper for `stationaryErrorH1`. -/
def DetUniformityTester.stationaryErrorH1 {S n : ℕ} (T : DetUniformityTester S n)
    (π : Fin S → ℝ) : ℝ := T.toRandTester.stationaryErrorH1 π

/-- Unfolding formula for `DetUniformityTester.stationaryErrorH1`. -/
theorem DetUniformityTester.stationaryErrorH1_def {S n : ℕ} (T : DetUniformityTester S n)
    (π : Fin S → ℝ) : T.stationaryErrorH1 π = T.toRandTester.stationaryErrorH1 π := by rfl

/-- Deterministic tester wrapper for `asymptoticDecisionProb`. -/
noncomputable def DetUniformityTester.asymptoticDecisionProb {S n : ℕ}
    (T : DetUniformityTester S n) (p : Fin n → ℝ) (b : Bool) : ℝ :=
  T.toRandTester.asymptoticDecisionProb p b

/-- Unfolding formula for `DetUniformityTester.asymptoticDecisionProb`. -/
theorem DetUniformityTester.asymptoticDecisionProb_def {S n : ℕ}
    (T : DetUniformityTester S n) (p : Fin n → ℝ) (b : Bool) :
    T.asymptoticDecisionProb p b = T.toRandTester.asymptoticDecisionProb p b := by rfl

/-- Deterministic tester wrapper for `errorProbH0`. -/
noncomputable def DetUniformityTester.errorProbH0 {S n : ℕ} (T : DetUniformityTester S n) : ℝ :=
  T.toRandTester.errorProbH0

/-- Unfolding formula for `DetUniformityTester.errorProbH0`. -/
theorem DetUniformityTester.errorProbH0_def {S n : ℕ} (T : DetUniformityTester S n) :
    T.errorProbH0 = T.toRandTester.errorProbH0 := by rfl

/-- Deterministic tester wrapper for `errorProbH1`. -/
noncomputable def DetUniformityTester.errorProbH1 {S n : ℕ} (T : DetUniformityTester S n)
    (ε : ℝ) : ℝ := T.toRandTester.errorProbH1 ε

/-- Unfolding formula for `DetUniformityTester.errorProbH1`. -/
theorem DetUniformityTester.errorProbH1_def {S n : ℕ} (T : DetUniformityTester S n) (ε : ℝ) :
    T.errorProbH1 ε = T.toRandTester.errorProbH1 ε := by rfl

/-! ### 3. Minimax Memory Complexity $S^*(n, \varepsilon)$ (§1, lines 88–112) -/

/-- The minimax memory complexity $S^*(n, \varepsilon)$ for deterministic uniformity testers: the
smallest state count $S \in \mathbb{N}$ for which there exists an $S$-state deterministic tester $T$
satisfying $P_e(T \mid \mathcal{H}_0) \le \delta$ and $P_e(T \mid \mathcal{H}_1) \le \delta$. -/
noncomputable def detMinimaxMemory (n : ℕ) (ε δ : ℝ) : ℕ :=
  sInf {S : ℕ | ∃ T : DetUniformityTester S n, T.errorProbH0 ≤ δ ∧ T.errorProbH1 ε ≤ δ}

/-- Unfolding formula for `detMinimaxMemory`. -/
theorem detMinimaxMemory_def (n : ℕ) (ε δ : ℝ) :
    detMinimaxMemory n ε δ =
      sInf {S : ℕ | ∃ T : DetUniformityTester S n, T.errorProbH0 ≤ δ ∧ T.errorProbH1 ε ≤ δ} := by
  rfl

/-- The minimax memory complexity $S^*_{\mathrm{rand}}(n, \varepsilon)$ for randomized uniformity
testers: the smallest state count $S \in \mathbb{N}$ for which there exists an $S$-state randomized
tester $T$ satisfying $P_e(T \mid \mathcal{H}_0) \le \delta$ and
$P_e(T \mid \mathcal{H}_1) \le \delta$. -/
noncomputable def randMinimaxMemory (n : ℕ) (ε δ : ℝ) : ℕ :=
  sInf {S : ℕ | ∃ T : RandUniformityTester S n, T.errorProbH0 ≤ δ ∧ T.errorProbH1 ε ≤ δ}

/-- Unfolding formula for `randMinimaxMemory`. -/
theorem randMinimaxMemory_def (n : ℕ) (ε δ : ℝ) :
    randMinimaxMemory n ε δ =
      sInf {S : ℕ | ∃ T : RandUniformityTester S n, T.errorProbH0 ≤ δ ∧ T.errorProbH1 ε ≤ δ} := by
  rfl

/-- Upper bound on `detMinimaxMemory` from any valid deterministic $S$-state tester. -/
theorem detMinimaxMemory_le_of_tester {S n : ℕ} {ε δ : ℝ} (T : DetUniformityTester S n)
    (h0 : T.errorProbH0 ≤ δ) (h1 : T.errorProbH1 ε ≤ δ) :
    detMinimaxMemory n ε δ ≤ S := by
  rw [detMinimaxMemory_def]; exact Nat.sInf_le ⟨T, h0, h1⟩

/-- Upper bound on `randMinimaxMemory` from any valid randomized $S$-state tester. -/
theorem randMinimaxMemory_le_of_tester {S n : ℕ} {ε δ : ℝ} (T : RandUniformityTester S n)
    (h0 : T.errorProbH0 ≤ δ) (h1 : T.errorProbH1 ε ≤ δ) :
    randMinimaxMemory n ε δ ≤ S := by
  rw [randMinimaxMemory_def]; exact Nat.sInf_le ⟨T, h0, h1⟩

/-- Since every deterministic $S$-state tester embeds as a randomized $S$-state tester with the
same error probabilities, `randMinimaxMemory n ε δ ≤ detMinimaxMemory n ε δ` whenever a valid
deterministic tester exists. -/
theorem randMinimaxMemory_le_detMinimaxMemory {n : ℕ} {ε δ : ℝ}
    (hne : ({S : ℕ | ∃ T : DetUniformityTester S n,
      T.errorProbH0 ≤ δ ∧ T.errorProbH1 ε ≤ δ}).Nonempty) :
    randMinimaxMemory n ε δ ≤ detMinimaxMemory n ε δ := by
  rw [detMinimaxMemory_def]
  obtain ⟨T, h0, h1⟩ := Nat.sInf_mem hne
  rw [DetUniformityTester.errorProbH0_def] at h0
  rw [DetUniformityTester.errorProbH1_def] at h1
  exact randMinimaxMemory_le_of_tester T.toRandTester h0 h1

/-- Guarded attainment for `randMinimaxMemory`: whenever a valid randomized tester exists, there
exists a valid randomized tester on `randMinimaxMemory n ε δ` states. -/
theorem exists_randUniformityTester_randMinimaxMemory {n : ℕ} {ε δ : ℝ}
    (hne : ({S : ℕ | ∃ T : RandUniformityTester S n,
      T.errorProbH0 ≤ δ ∧ T.errorProbH1 ε ≤ δ}).Nonempty) :
    ∃ T : RandUniformityTester (randMinimaxMemory n ε δ) n,
      T.errorProbH0 ≤ δ ∧ T.errorProbH1 ε ≤ δ := by
  rw [randMinimaxMemory_def]; exact Nat.sInf_mem hne

/-- Guarded attainment for `detMinimaxMemory`: whenever a valid deterministic tester exists, there
exists a valid deterministic tester on `detMinimaxMemory n ε δ` states. -/
theorem exists_detUniformityTester_detMinimaxMemory {n : ℕ} {ε δ : ℝ}
    (hne : ({S : ℕ | ∃ T : DetUniformityTester S n,
      T.errorProbH0 ≤ δ ∧ T.errorProbH1 ε ≤ δ}).Nonempty) :
    ∃ T : DetUniformityTester (detMinimaxMemory n ε δ) n,
      T.errorProbH0 ≤ δ ∧ T.errorProbH1 ε ≤ δ := by
  rw [detMinimaxMemory_def]; exact Nat.sInf_mem hne

end Papers.arxiv_2206_09395
