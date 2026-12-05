module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianqi Wu, "A sharp leading order
   asymptotic of the diameter of a long range percolation graph", arXiv:2211.16500,
   https://arxiv.org/abs/2211.16500. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16500.Concentration

import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Sharp Diameter Asymptotic and Stopping-Time Estimates for Critical Percolation

This module completes the formalization of Section 1 and
Section 2 of Tianqi Wu's
paper on the diameter of critical ($s = d$) long-range percolation on $[N]^d = \{0, \dots, N\}^d$.

## Main declarations

- `Papers.arxiv_2211_16500.boxLInfBall`, `Papers.arxiv_2211_16500.card_boxL1Ball_ge`,
  `Papers.arxiv_2211_16500.card_boxL1Ball_le`: $\ell_\infty$ and $\ell_1$ box-ball inclusions and
  sharp polynomial cardinality bounds $(R / d + 1)^d \le |B^1_R(x)| \le (2R + 1)^d$.
- `Papers.arxiv_2211_16500.altBallProcess`, `Papers.arxiv_2211_16500.emeetTime`,
  `Papers.arxiv_2211_16500.emeetTime_le_two_mul_succ_iff_adj_of_gt`,
  `Papers.arxiv_2211_16500.dist_le_of_emeetTime_le`: alternating two-ball expansion process,
  hitting time $\tau$, boundary-adjacency meeting characterization, and deterministic
  $D(x, y) \le 2R + \tau$ relation.
- `Papers.arxiv_2211_16500.pairCrossingEdges`,
  `Papers.arxiv_2211_16500.two_balls_meet_cond_eq_one_sub_prod`,
  `Papers.arxiv_2211_16500.two_balls_meet_cond_ge`,
  `Papers.arxiv_2211_16500.uniform_estimate_counterexample`,
  `Papers.arxiv_2211_16500.prob_emeetTime_le_of_boundary_ge`: cross-frontier Bernoulli
  independence, exact meeting probability, uniform exponential lower bound (with counterexample to
  nearest-neighbor equality), and boundary-size stopping-time lower bound.
- `Papers.arxiv_2211_16500.stopping_time_and_diam_upper_rate`,
  `Papers.arxiv_2211_16500.main_theorem_upper`, `Papers.arxiv_2211_16500.main_theorem_lower`,
  `Papers.arxiv_2211_16500.main_theorem`, `Papers.arxiv_2211_16500.prop_1`,
  `Papers.arxiv_2211_16500.prop_1_ball_dichotomy`,
  `Papers.arxiv_2211_16500.prop_1_ball_dichotomy_at`: quantitative high-probability diameter upper
  bound, matching upper and lower asymptotic theorems, convergence in probability
  $D_N (\log \log N / \log N) \to d$, and the equivalent graph-ball covering dichotomy.

## Source correspondence

- `LRP_arxiv_preprint.tex`:
  - Section 1: `Papers.arxiv_2211_16500.prop_1`,
    `Papers.arxiv_2211_16500.prop_1_ball_dichotomy`,
    `Papers.arxiv_2211_16500.prop_1_ball_dichotomy_at`.
  - Section 1: `Papers.arxiv_2211_16500.main_theorem_upper`,
    `Papers.arxiv_2211_16500.main_theorem_lower`, `Papers.arxiv_2211_16500.main_theorem`.
  - Section 2: `Papers.arxiv_2211_16500.altBallProcess`,
    `Papers.arxiv_2211_16500.emeetTime`, `Papers.arxiv_2211_16500.dist_le_of_emeetTime_le`,
    `Papers.arxiv_2211_16500.emeetTime_le_two_mul_succ_iff_adj_of_gt`,
    `Papers.arxiv_2211_16500.two_balls_meet_cond_ge`,
    `Papers.arxiv_2211_16500.uniform_estimate_counterexample`,
    `Papers.arxiv_2211_16500.prob_emeetTime_le_of_boundary_ge`,
    `Papers.arxiv_2211_16500.stopping_time_and_diam_upper_rate`.

## Formalization Notes

- On , `Papers.arxiv_2211_16500.uniform_estimate_counterexample` records
  that for $d = 1, N = 2, \beta = 1$, $U_x = \{0\}, U_y = \{1\}, m = 0$, nearest-neighbor edges
  have probability $1$ rather than $1 - e^{-\beta}$, so exact equality with
  $1 - \exp(-\sum_{z, w} \beta / \|z - w\|_1^d)$ fails; `two_balls_meet_cond_eq_one_sub_prod`
  and `two_balls_meet_cond_ge` establish the exact product identity and the valid exponential lower
  bound.
- On , the exponent $N^{-c_2 R^d}$ in the paper corresponds to
  $N^{-c_2 |U_x|} \le N^{-c_2 (R / d + 1)^d}$ using `card_boxL1Ball_ge` (requiring $R / d \le N$,
  which holds for all $N \ge R / d$).
-/

@[expose] public section

namespace Papers.arxiv_2211_16500

open MeasureTheory Filter
open scoped ProbabilityTheory ENNReal Sym2

private lemma measureReal_mono_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {s t : Set α} (h : s ≤ᵐ[μ] t) : μ.real s ≤ μ.real t :=
  ENNReal.toReal_mono (measure_ne_top μ t) (measure_mono_ae h)

private lemma measureReal_compl_eq_one_sub {d N : ℕ} {β : ℝ} (hβ : 0 < β)
    (s : Set (LRPConfig d N)) :
    (lrpMeasure d N β hβ).real sᶜ = 1 - (lrpMeasure d N β hβ).real s := by
  have h := measureReal_add_measureReal_compl
    (s := s) (Set.to_countable s).measurableSet (μ := lrpMeasure d N β hβ)
  rw [probReal_univ] at h
  linarith

private lemma measureReal_le_one {d N : ℕ} {β : ℝ} (hβ : 0 < β) (s : Set (LRPConfig d N)) :
    (lrpMeasure d N β hβ).real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

private lemma mem_graphExpansion_succ_of_adj {d N : ℕ} {ω : LRPConfig d N} {k : ℕ}
    {U : Finset (BoxVertex d N)} {x y : BoxVertex d N}
    (hx : x ∈ graphExpansion ω k U) (hadj : (lrpGraph ω).Adj x y) :
    y ∈ graphExpansion ω (k + 1) U := by
  obtain ⟨u, hu, hux⟩ := mem_graphExpansion.mp hx
  have hxy : (lrpGraph ω).edist x y = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hadj
  refine mem_graphExpansion.mpr ⟨u, hu, (SimpleGraph.edist_triangle (v := x)).trans ?_⟩
  rw [hxy, Nat.cast_add, Nat.cast_one]
  exact add_le_add hux le_rfl

/-! ### Box $\ell_1$ and $\ell_\infty$ ball cardinality bounds -/

section BoxBallBounds

/-- Closed $\ell_\infty$ ball $\{z \in [N]^d \mid \|z - x\|_\infty \le R\}$ of radius $R$ centered
at $x$ in `BoxVertex d N`. -/
def boxLInfBall {d N : ℕ} (x : BoxVertex d N) (R : ℕ) : Finset (BoxVertex d N) :=
  Finset.univ.filter fun z ↦ boxLInfDist z x ≤ R

/-- Definitional unfolding of `boxLInfBall`. -/
lemma boxLInfBall_def {d N : ℕ} (x : BoxVertex d N) (R : ℕ) :
    boxLInfBall x R = Finset.univ.filter fun z ↦ boxLInfDist z x ≤ R := rfl

@[simp, grind =]
lemma mem_boxLInfBall {d N : ℕ} {x z : BoxVertex d N} {R : ℕ} :
    z ∈ boxLInfBall x R ↔ boxLInfDist z x ≤ R := by
  simp [boxLInfBall_def]

/-- Every vertex belongs to its own $\ell_\infty$ ball `boxLInfBall x R`. -/
lemma self_mem_boxLInfBall {d N : ℕ} (x : BoxVertex d N) (R : ℕ) :
    x ∈ boxLInfBall x R := by simp

/-- Monotonicity of `boxL1Ball` in the radius. -/
lemma boxL1Ball_mono {d N : ℕ} (x : BoxVertex d N) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    boxL1Ball x r₁ ⊆ boxL1Ball x r₂ := fun _ hz ↦
  mem_boxL1Ball.mpr ((mem_boxL1Ball.mp hz).trans h)

/-- Every $\ell_1$ ball in $[N]^d$ is contained in the corresponding $\ell_\infty$ ball of the same
radius. -/
theorem boxL1Ball_subset_boxLInfBall {d N : ℕ} (x : BoxVertex d N) (R : ℕ) :
    boxL1Ball x R ⊆ boxLInfBall x R := fun z hz ↦
  mem_boxLInfBall.mpr ((boxLInfDist_le_boxL1Dist z x).trans (mem_boxL1Ball.mp hz))

/-- Every $\ell_\infty$ ball of radius $r$ in $[N]^d$ is contained in the $\ell_1$ ball of radius
$d \cdot r$. -/
theorem boxLInfBall_subset_boxL1Ball_mul {d N : ℕ} (x : BoxVertex d N) (r : ℕ) :
    boxLInfBall x r ⊆ boxL1Ball x (d * r) := fun z hz ↦
  mem_boxL1Ball.mpr ((boxL1Dist_le_mul_boxLInfDist z x).trans
    (Nat.mul_le_mul_left d (mem_boxLInfBall.mp hz)))

/-- Every $\ell_1$ ball `boxL1Ball x R` is nonempty because it contains its center $x$. -/
lemma boxL1Ball_nonempty {d N : ℕ} (x : BoxVertex d N) (R : ℕ) :
    (boxL1Ball x R).Nonempty := ⟨x, self_mem_boxL1Ball x R⟩

/-- Lower bound on the cardinality of a box $\ell_\infty$ ball of radius $r \le N$:
$(r + 1)^d \le |B^\infty_r(x)|$. -/
theorem card_boxLInfBall_ge {d N r : ℕ} (hrN : r ≤ N) (x : BoxVertex d N) :
    (r + 1) ^ d ≤ (boxLInfBall x r).card := by
  let g : (Fin d → Fin (r + 1)) → BoxVertex d N := fun k i ↦
    if h : (x i : ℕ) + r ≤ N then ⟨(x i : ℕ) + (k i : ℕ), by have := (k i).isLt; omega⟩
    else ⟨N - r + (k i : ℕ), by have := (k i).isLt; omega⟩
  have hinj : Function.Injective g := fun k₁ k₂ hEq ↦ funext fun i ↦ by
    have hi := congr_fun hEq i; dsimp [g] at hi
    split_ifs at hi with h <;> have := Fin.mk.inj hi <;> exact Fin.ext (by omega)
  have hsub : Finset.univ.image g ⊆ boxLInfBall x r := fun y hy ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    rw [mem_boxLInfBall, boxLInfDist_comm]
    refine boxLInfDist_le_iff.mpr fun i ↦ ?_
    have hval : (g k i : ℕ) =
        if (x i : ℕ) + r ≤ N then (x i : ℕ) + (k i : ℕ) else N - r + (k i : ℕ) := by
      dsimp [g]; split_ifs <;> rfl
    rw [boxToInt_apply, boxToInt_apply, hval]
    split_ifs with h <;> have hk := (k i).isLt <;> have hx := (x i).isLt <;> omega
  calc
    (r + 1) ^ d = Fintype.card (Fin d → Fin (r + 1)) := by simp
    _ = (Finset.univ.image g).card := (Finset.card_image_of_injective Finset.univ hinj).symm
    _ ≤ (boxLInfBall x r).card := Finset.card_le_card hsub

/-- Upper bound on the cardinality of a box $\ell_\infty$ ball of radius $r$:
$|B^\infty_r(x)| \le (2r + 1)^d$. -/
theorem card_boxLInfBall_le {d N r : ℕ} (x : BoxVertex d N) :
    (boxLInfBall x r).card ≤ (2 * r + 1) ^ d := by
  have hsub : (boxLInfBall x r).image boxToInt ⊆ Combinatorics.Grid.intLInfBall (boxToInt x) r := by
    intro z hz; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    rw [Combinatorics.Grid.mem_intLInfBall, ← boxLInfDist_def, boxLInfDist_comm]
    exact mem_boxLInfBall.mp hy
  have hcard_int : (Combinatorics.Grid.intLInfBall (boxToInt x) r).card = (2 * r + 1) ^ d := by
    rw [Combinatorics.Grid.intLInfBall_def, Fintype.card_piFinset]
    calc
      ∏ i : Fin d, (Finset.Icc (boxToInt x i - (r : ℤ)) (boxToInt x i + (r : ℤ))).card
        = ∏ _i : Fin d, (2 * r + 1) :=
            Finset.prod_congr rfl fun i _ ↦ by rw [Int.card_Icc]; omega
      _ = (2 * r + 1) ^ d := by simp
  calc
    (boxLInfBall x r).card = ((boxLInfBall x r).image boxToInt).card :=
        (Finset.card_image_of_injective (boxLInfBall x r) boxToInt_injective).symm
    _ ≤ (Combinatorics.Grid.intLInfBall (boxToInt x) r).card := Finset.card_le_card hsub
    _ = (2 * r + 1) ^ d := hcard_int

/-- Lower bound on the cardinality of a box $\ell_1$ ball: for $d \ge 1$ and $R / d \le N$,
$(R / d + 1)^d \le |B^1_R(x)|$. -/
theorem card_boxL1Ball_ge {d N R : ℕ} (hRN : R / d ≤ N) (x : BoxVertex d N) :
    (R / d + 1) ^ d ≤ (boxL1Ball x R).card :=
  (card_boxLInfBall_ge hRN x).trans
    ((Finset.card_le_card (boxLInfBall_subset_boxL1Ball_mul x (R / d))).trans
      (Finset.card_le_card (boxL1Ball_mono x (Nat.mul_div_le R d))))

/-- Universal upper bound on the cardinality of a box $\ell_1$ ball:
$|B^1_R(x)| \le (2R + 1)^d$. -/
theorem card_boxL1Ball_le {d N R : ℕ} (x : BoxVertex d N) :
    (boxL1Ball x R).card ≤ (2 * R + 1) ^ d :=
  (Finset.card_le_card (boxL1Ball_subset_boxLInfBall x R)).trans (card_boxLInfBall_le x)

end BoxBallBounds

/-! ### Alternating ball process and meeting stopping time -/

section AlternatingProcessAndStoppingTime

/-- Alternating two-ball expansion process
$\mathbf{Z}_t = (\mathbf{B}_{\lfloor (t+1)/2 \rfloor}(U_x), \mathbf{B}_{\lfloor t/2 \rfloor}(U_y))$
on `DisjointState d N × DisjointState d N`. -/
noncomputable def altBallProcess {d N : ℕ} (ω : LRPConfig d N) (t : ℕ)
    (U_x U_y : Finset (BoxVertex d N)) : DisjointState d N × DisjointState d N :=
  (ballProcess ω ((t + 1) / 2) U_x, ballProcess ω (t / 2) U_y)

/-- Definitional unfolding of `altBallProcess`. -/
lemma altBallProcess_def {d N : ℕ} (ω : LRPConfig d N) (t : ℕ)
    (U_x U_y : Finset (BoxVertex d N)) :
    altBallProcess ω t U_x U_y =
      (ballProcess ω ((t + 1) / 2) U_x, ballProcess ω (t / 2) U_y) := rfl

@[simp, grind =]
lemma altBallProcess_fst {d N : ℕ} (ω : LRPConfig d N) (t : ℕ)
    (U_x U_y : Finset (BoxVertex d N)) :
    (altBallProcess ω t U_x U_y).1 = ballProcess ω ((t + 1) / 2) U_x := rfl

@[simp, grind =]
lemma altBallProcess_snd {d N : ℕ} (ω : LRPConfig d N) (t : ℕ)
    (U_x U_y : Finset (BoxVertex d N)) :
    (altBallProcess ω t U_x U_y).2 = ballProcess ω (t / 2) U_y := rfl

@[simp]
lemma altBallProcess_two_mul {d N : ℕ} (ω : LRPConfig d N) (m : ℕ)
    (U_x U_y : Finset (BoxVertex d N)) :
    altBallProcess ω (2 * m) U_x U_y = (ballProcess ω m U_x, ballProcess ω m U_y) := by
  simp [altBallProcess_def, show (2 * m + 1) / 2 = m by omega, show (2 * m) / 2 = m by omega]

/-- Extended-natural stopping time $\tau = \inf\{t \ge 0 \mid
B_{\lfloor (t+1)/2 \rfloor}(U_x) \cap B_{\lfloor t/2 \rfloor}(U_y) \ne \emptyset\}$ at which the
alternating expansions meet. -/
noncomputable def emeetTime {d N : ℕ} (ω : LRPConfig d N)
    (U_x U_y : Finset (BoxVertex d N)) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : ¬Disjoint (graphExpansion ω ((t + 1) / 2) U_x) (graphExpansion ω (t / 2) U_y)),
    (t : ℕ∞)

/-- Definitional unfolding of `emeetTime`. -/
lemma emeetTime_def {d N : ℕ} (ω : LRPConfig d N) (U_x U_y : Finset (BoxVertex d N)) :
    emeetTime ω U_x U_y =
      ⨅ (t : ℕ) (_ : ¬Disjoint (graphExpansion ω ((t + 1) / 2) U_x)
        (graphExpansion ω (t / 2) U_y)), (t : ℕ∞) := rfl

/-- Characterization of `emeetTime ω U_x U_y ≤ k`: the two alternating expansions at step `k`
overlap. -/
theorem emeetTime_le_iff {d N : ℕ} {ω : LRPConfig d N} {U_x U_y : Finset (BoxVertex d N)}
    {k : ℕ} :
    emeetTime ω U_x U_y ≤ (k : ℕ∞) ↔
      ¬Disjoint (graphExpansion ω ((k + 1) / 2) U_x) (graphExpansion ω (k / 2) U_y) := by
  constructor
  · intro hle hdisj
    have hge : ((k + 1 : ℕ) : ℕ∞) ≤ emeetTime ω U_x U_y := le_iInf₂ fun t ht ↦ by
      have hkt : k < t := by
        by_contra! htk
        exact ht (hdisj.mono (graphExpansion_mono ω (by omega) U_x)
          (graphExpansion_mono ω (by omega) U_y))
      exact Nat.cast_le.mpr (by omega)
    exact absurd (Nat.cast_le.mp (hge.trans hle)) (by omega)
  · intro hnot; exact iInf₂_le k hnot

/-- Characterization of `k < emeetTime ω U_x U_y`: the two alternating expansions at step `k` are
disjoint. -/
theorem lt_emeetTime_iff {d N : ℕ} {ω : LRPConfig d N} {U_x U_y : Finset (BoxVertex d N)}
    {k : ℕ} :
    (k : ℕ∞) < emeetTime ω U_x U_y ↔
      Disjoint (graphExpansion ω ((k + 1) / 2) U_x) (graphExpansion ω (k / 2) U_y) := by
  rw [← not_le, emeetTime_le_iff, not_not]

/-- Stopping-time boundary-adjacency characterization: on the event $\tau > 2m$,
$\tau \le 2m + 1$ holds if and only if some site of $\partial B_m(U_x)$ is adjacent in
`lrpGraph ω` to some site of $\partial B_m(U_y)$. -/
theorem emeetTime_le_two_mul_succ_iff_adj_of_gt {d N : ℕ} {ω : LRPConfig d N}
    {U_x U_y : Finset (BoxVertex d N)} {m : ℕ}
    (hgt : ((2 * m : ℕ) : ℕ∞) < emeetTime ω U_x U_y) :
    emeetTime ω U_x U_y ≤ ((2 * m + 1 : ℕ) : ℕ∞) ↔
      ∃ z ∈ graphBoundary ω m U_x, ∃ w ∈ graphBoundary ω m U_y, (lrpGraph ω).Adj z w := by
  have hdisj : Disjoint (graphExpansion ω m U_x) (graphExpansion ω m U_y) := by
    have h := lt_emeetTime_iff.mp hgt
    rwa [show (2 * m + 1) / 2 = m by omega, show (2 * m) / 2 = m by omega] at h
  rw [emeetTime_le_iff, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
    show (2 * m + 1) / 2 = m by omega]
  constructor
  · intro hnot
    obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp hnot
    have hw_bdx : w ∈ graphBoundary ω (m + 1) U_x :=
      Finset.mem_sdiff.mpr ⟨hw1, Finset.disjoint_right.mp hdisj hw2⟩
    obtain ⟨_, z, hz_bdx, hadj⟩ := mem_graphBoundary_succ_iff.mp hw_bdx
    have hz_mx := graphBoundary_subset_graphExpansion ω m U_x hz_bdx
    have hw_bdy : w ∈ graphBoundary ω m U_y := by
      cases m with
      | zero => exact hw2
      | succ k =>
        exact Finset.mem_sdiff.mpr ⟨hw2, fun hwk ↦ Finset.disjoint_left.mp hdisj hz_mx
          (mem_graphExpansion_succ_of_adj hwk hadj.symm)⟩
    exact ⟨z, hz_bdx, w, hw_bdy, hadj⟩
  · rintro ⟨z, hz_bdx, w, hw_bdy, hadj⟩
    exact Finset.not_disjoint_iff.mpr ⟨w,
      mem_graphExpansion_succ_of_adj (graphBoundary_subset_graphExpansion ω m U_x hz_bdx) hadj,
      graphBoundary_subset_graphExpansion ω m U_y hw_bdy⟩

/-- Exact equality form of `emeetTime_le_two_mul_succ_iff_adj_of_gt`: on $\tau > 2m$,
$\tau = 2m + 1$ iff $\partial B_m(U_x) \leftrightarrow \partial B_m(U_y)$. -/
theorem emeetTime_eq_two_mul_succ_iff_adj_of_gt {d N : ℕ} {ω : LRPConfig d N}
    {U_x U_y : Finset (BoxVertex d N)} {m : ℕ}
    (hgt : ((2 * m : ℕ) : ℕ∞) < emeetTime ω U_x U_y) :
    emeetTime ω U_x U_y = ((2 * m + 1 : ℕ) : ℕ∞) ↔
      ∃ z ∈ graphBoundary ω m U_x, ∃ w ∈ graphBoundary ω m U_y, (lrpGraph ω).Adj z w := by
  have hge : ((2 * m + 1 : ℕ) : ℕ∞) ≤ emeetTime ω U_x U_y := by
    rw [Nat.cast_add, Nat.cast_one]; exact Order.add_one_le_of_lt hgt
  rw [← emeetTime_le_two_mul_succ_iff_adj_of_gt hgt]
  exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h hge⟩

/-- Deterministic stopping-time distance bound: under `HasAllNearestNeighbors ω`, if
`emeetTime ω (boxL1Ball x R) (boxL1Ball y R) ≤ k`, then `(lrpGraph ω).dist x y ≤ 2 * R + k`. -/
theorem dist_le_of_emeetTime_le {d N : ℕ} {ω : LRPConfig d N}
    (hω : HasAllNearestNeighbors ω) {x y : BoxVertex d N} {R k : ℕ}
    (hle : emeetTime ω (boxL1Ball x R) (boxL1Ball y R) ≤ (k : ℕ∞)) :
    (lrpGraph ω).dist x y ≤ 2 * R + k := by
  obtain ⟨z, hzx, hzy⟩ := Finset.not_disjoint_iff.mp (emeetTime_le_iff.mp hle)
  obtain ⟨u, hu, huz⟩ := mem_graphExpansion.mp hzx
  obtain ⟨v, hv, hvz⟩ := mem_graphExpansion.mp hzy
  have hxu : (lrpGraph ω).edist x u ≤ (R : ℕ∞) :=
    (hω.edist_le_boxL1Dist x u).trans (Nat.cast_le.mpr (boxL1Dist_comm u x ▸ mem_boxL1Ball.mp hu))
  have hvy : (lrpGraph ω).edist v y ≤ (R : ℕ∞) :=
    (hω.edist_le_boxL1Dist v y).trans (Nat.cast_le.mpr (mem_boxL1Ball.mp hv))
  have hzv : (lrpGraph ω).edist z v ≤ ((k / 2 : ℕ) : ℕ∞) := by rwa [SimpleGraph.edist_comm]
  exact ENat.toNat_le_of_le_natCast (calc
    (lrpGraph ω).edist x y
      ≤ (lrpGraph ω).edist x u + (lrpGraph ω).edist u y := SimpleGraph.edist_triangle
    _ ≤ (lrpGraph ω).edist x u + ((lrpGraph ω).edist u z + (lrpGraph ω).edist z y) :=
        add_le_add le_rfl SimpleGraph.edist_triangle
    _ ≤ (lrpGraph ω).edist x u +
          ((lrpGraph ω).edist u z + ((lrpGraph ω).edist z v + (lrpGraph ω).edist v y)) :=
        add_le_add le_rfl (add_le_add le_rfl SimpleGraph.edist_triangle)
    _ ≤ (R : ℕ∞) + ((((k + 1) / 2 : ℕ) : ℕ∞) + (((k / 2 : ℕ) : ℕ∞) + (R : ℕ∞))) := by gcongr
    _ = ((2 * R + k : ℕ) : ℕ∞) := by norm_cast; omega)

/-- Probabilistic stopping-time distance comparison:
$\mathbb{P}(\tau \le 2m + 1) \le \mathbb{P}(D(x, y) \le 2R + 2m + 1)$. -/
theorem prob_dist_le_ge_prob_emeetTime_le {d N : ℕ} {β : ℝ} (hβ : 0 < β)
    (x y : BoxVertex d N) (R m : ℕ) :
    (lrpMeasure d N β hβ).real
        {ω | emeetTime ω (boxL1Ball x R) (boxL1Ball y R) ≤ ((2 * m + 1 : ℕ) : ℕ∞)} ≤
      (lrpMeasure d N β hβ).real {ω | (lrpGraph ω).dist x y ≤ 2 * R + 2 * m + 1} := by
  refine measureReal_mono_ae ?_
  filter_upwards [ae_hasAllNearestNeighbors d N β hβ] with ω hω hle
  have h := dist_le_of_emeetTime_le hω hle
  omega

end AlternatingProcessAndStoppingTime

/-! ### Pair cross-frontier independence and uniform meeting bound -/

section PairCrossingAndUniformEstimate

/-- Cross-frontier edges in `BoxEdge d N` joining a site in `s_x.boundary` to a site in
`s_y.boundary`. -/
def pairCrossingEdges {d N : ℕ} (s_x s_y : DisjointState d N) : Set (BoxEdge d N) :=
  {e : BoxEdge d N | ∃ z ∈ s_x.boundary, ∃ w ∈ s_y.boundary, e.1 = s(z, w)}

/-- Definitional unfolding of `pairCrossingEdges`. -/
lemma pairCrossingEdges_def {d N : ℕ} (s_x s_y : DisjointState d N) :
    pairCrossingEdges s_x s_y =
      {e : BoxEdge d N | ∃ z ∈ s_x.boundary, ∃ w ∈ s_y.boundary, e.1 = s(z, w)} := rfl

@[simp, grind =]
lemma mem_pairCrossingEdges {d N : ℕ} {s_x s_y : DisjointState d N} {e : BoxEdge d N} :
    e ∈ pairCrossingEdges s_x s_y ↔
      ∃ z ∈ s_x.boundary, ∃ w ∈ s_y.boundary, e.1 = s(z, w) := Iff.rfl

/-- Sites on opposite boundaries of disjoint hulls `s_x` and `s_y` are distinct. -/
lemma ne_of_disjoint_union_mem {d N : ℕ} {s_x s_y : DisjointState d N}
    (hdisj : Disjoint (s_x.explored ∪ s_x.boundary) (s_y.explored ∪ s_y.boundary))
    {z w : BoxVertex d N} (hz : z ∈ s_x.boundary) (hw : w ∈ s_y.boundary) :
    z ≠ w := by
  rintro rfl
  exact Finset.disjoint_left.mp hdisj
    (Finset.mem_union_right _ hz) (Finset.mem_union_right _ hw)

/-- Cross-frontier pair `s(z, w)` lies in `(⊤ : SimpleGraph (BoxVertex d N)).edgeSet` when
`s_x` and `s_y` have disjoint hulls. -/
lemma mem_edgeSet_top_of_disjoint_union_mem {d N : ℕ} {s_x s_y : DisjointState d N}
    (hdisj : Disjoint (s_x.explored ∪ s_x.boundary) (s_y.explored ∪ s_y.boundary))
    {z w : BoxVertex d N} (hz : z ∈ s_x.boundary) (hw : w ∈ s_y.boundary) :
    s(z, w) ∈ (⊤ : SimpleGraph (BoxVertex d N)).edgeSet :=
  mem_top_edgeSet_iff.mpr (ne_of_disjoint_union_mem hdisj hz hw)

private lemma mk_mem_pairCrossingEdges {d N : ℕ} {s_x s_y : DisjointState d N}
    (hdisj : Disjoint (s_x.explored ∪ s_x.boundary) (s_y.explored ∪ s_y.boundary))
    {z w : BoxVertex d N} (hz : z ∈ s_x.boundary) (hw : w ∈ s_y.boundary) :
    (⟨s(z, w), mem_edgeSet_top_of_disjoint_union_mem hdisj hz hw⟩ : BoxEdge d N) ∈
      pairCrossingEdges s_x s_y :=
  ⟨z, hz, w, hw, rfl⟩

/-- When the explored-plus-boundary hulls of `s_x` and `s_y` are disjoint,
`pairCrossingEdges s_x s_y` is contained in `crossingEdges s_x`. -/
lemma pairCrossingEdges_subset_crossingEdges_left {d N : ℕ} {s_x s_y : DisjointState d N}
    (hdisj : Disjoint (s_x.explored ∪ s_x.boundary) (s_y.explored ∪ s_y.boundary)) :
    pairCrossingEdges s_x s_y ⊆ crossingEdges s_x := by
  rintro e ⟨z, hz, w, hw, heq⟩
  exact ⟨z, hz, w,
    Finset.mem_compl.mpr (Finset.disjoint_right.mp hdisj (Finset.mem_union_right _ hw)), heq⟩

/-- When the explored-plus-boundary hulls of `s_x` and `s_y` are disjoint,
`pairCrossingEdges s_x s_y` is contained in `crossingEdges s_y`. -/
lemma pairCrossingEdges_subset_crossingEdges_right {d N : ℕ} {s_x s_y : DisjointState d N}
    (hdisj : Disjoint (s_x.explored ∪ s_x.boundary) (s_y.explored ∪ s_y.boundary)) :
    pairCrossingEdges s_x s_y ⊆ crossingEdges s_y := by
  rintro e ⟨z, hz, w, hw, heq⟩
  exact ⟨w, hw, z,
    Finset.mem_compl.mpr (Finset.disjoint_left.mp hdisj (Finset.mem_union_right _ hz)),
    heq.trans Sym2.eq_swap⟩

/-- Fresh-edge locality for a disjoint pair of states: when
`Disjoint (s_x.explored ∪ s_x.boundary) (s_y.explored ∪ s_y.boundary)`, the joint state event
`{ω | ballProcess ω m U_x = s_x ∧ ballProcess ω m U_y = s_y}` depends only on coordinates outside
`pairCrossingEdges s_x s_y`. -/
theorem ballProcess_pair_eq_iff_of_eq_on_compl_pairCrossingEdges {d N : ℕ} (m : ℕ)
    (U_x U_y : Finset (BoxVertex d N)) {s_x s_y : DisjointState d N}
    (hdisj : Disjoint (s_x.explored ∪ s_x.boundary) (s_y.explored ∪ s_y.boundary))
    {ω ω' : LRPConfig d N} (heq : ∀ e ∉ pairCrossingEdges s_x s_y, ω e = ω' e) :
    (ballProcess ω m U_x = s_x ∧ ballProcess ω m U_y = s_y) ↔
      (ballProcess ω' m U_x = s_x ∧ ballProcess ω' m U_y = s_y) :=
  and_congr
    (ballProcess_eq_iff_of_eq_on_compl_crossingEdges m U_x s_x fun e he ↦
      heq e fun hmem ↦ he (pairCrossingEdges_subset_crossingEdges_left hdisj hmem))
    (ballProcess_eq_iff_of_eq_on_compl_crossingEdges m U_y s_y fun e he ↦
      heq e fun hmem ↦ he (pairCrossingEdges_subset_crossingEdges_right hdisj hmem))

private lemma exists_preimage_domRestrict_compl_pairCrossingEdges {d N : ℕ} (m : ℕ)
    (U_x U_y : Finset (BoxVertex d N)) {s_x s_y : DisjointState d N}
    (hdisj : Disjoint (s_x.explored ∪ s_x.boundary) (s_y.explored ∪ s_y.boundary)) :
    ∃ A : Set (((pairCrossingEdges s_x s_y)ᶜ : Set (BoxEdge d N)) → Bool),
      MeasurableSet A ∧
        {ω : LRPConfig d N | ballProcess ω m U_x = s_x ∧ ballProcess ω m U_y = s_y} =
          (pairCrossingEdges s_x s_y)ᶜ.domRestrict ⁻¹' A := by
  let liftCompl : (((pairCrossingEdges s_x s_y)ᶜ : Set (BoxEdge d N)) → Bool) →
      LRPConfig d N :=
    fun z ↦ (ProbabilityTheory.splitSetMeasurableEquiv (pairCrossingEdges s_x s_y)ᶜ).symm
      (z, fun _ ↦ false)
  let A : Set (((pairCrossingEdges s_x s_y)ᶜ : Set (BoxEdge d N)) → Bool) :=
    liftCompl ⁻¹' {ω : LRPConfig d N | ballProcess ω m U_x = s_x ∧ ballProcess ω m U_y = s_y}
  refine ⟨A, (Set.to_countable A).measurableSet, ?_⟩
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, A]
  refine ballProcess_pair_eq_iff_of_eq_on_compl_pairCrossingEdges m U_x U_y hdisj fun e he ↦ ?_
  have he' : e ∈ (pairCrossingEdges s_x s_y)ᶜ := he
  simp [liftCompl, he']

/-- Independence between the joint disjoint-pair state event
`{ω | ballProcess ω m U_x = s_x ∧ ballProcess ω m U_y = s_y}` and the cross-frontier edge block
`pairCrossingEdges s_x s_y`. -/
theorem indep_ballProcess_pair_eq_pairCrossingEdges {d N : ℕ} {β : ℝ} (hβ : 0 < β) (m : ℕ)
    (U_x U_y : Finset (BoxVertex d N)) {s_x s_y : DisjointState d N}
    (hdisj : Disjoint (s_x.explored ∪ s_x.boundary) (s_y.explored ∪ s_y.boundary)) :
    ProbabilityTheory.Indep
      (MeasurableSpace.generateFrom
        {{ω : LRPConfig d N | ballProcess ω m U_x = s_x ∧ ballProcess ω m U_y = s_y}})
      (MeasurableSpace.comap (pairCrossingEdges s_x s_y).domRestrict MeasurableSpace.pi)
      (lrpMeasure d N β hβ) := by
  obtain ⟨A, hA, hEq⟩ := exists_preimage_domRestrict_compl_pairCrossingEdges m U_x U_y hdisj
  have hind := TauCeti.Probability.indep_blockSigma_of_disjoint
    (ProbabilityTheory.iIndepFun_eval_bernoulliProdMeasure (lrpEdgeProb d N β hβ))
    (fun e ↦ measurable_pi_apply e) (disjoint_compl_left (a := pairCrossingEdges s_x s_y))
  rw [TauCeti.Probability.blockSigma_eq_comap_restrict,
    TauCeti.Probability.blockSigma_eq_comap_restrict, ← lrpMeasure_def] at hind
  exact ProbabilityTheory.indep_of_indep_of_le_left hind
    (MeasurableSpace.generateFrom_singleton_le ⟨A, hA, hEq.symm⟩)

private lemma measurable_domRestrict_pairCrossingEdges {d N : ℕ}
    (s_x s_y : DisjointState d N) :
    Measurable ((pairCrossingEdges s_x s_y).domRestrict :
      LRPConfig d N → (pairCrossingEdges s_x s_y → Bool)) :=
  Measurable.of_eval fun e : pairCrossingEdges s_x s_y ↦ measurable_pi_apply e.1

/-- Conditioned on a disjoint-pair state event of nonzero measure, the cross-frontier restriction to
`pairCrossingEdges s_x s_y` retains its independent Bernoulli product law. -/
theorem map_domRestrict_pairCrossingEdges_cond {d N : ℕ} {β : ℝ} (hβ : 0 < β) (m : ℕ)
    (U_x U_y : Finset (BoxVertex d N)) {s_x s_y : DisjointState d N}
    (hdisj : Disjoint (s_x.explored ∪ s_x.boundary) (s_y.explored ∪ s_y.boundary))
    (hs : lrpMeasure d N β hβ {ω | ballProcess ω m U_x = s_x ∧ ballProcess ω m U_y = s_y} ≠ 0) :
    ((lrpMeasure d N β hβ)[|{ω |
        ballProcess ω m U_x = s_x ∧ ballProcess ω m U_y = s_y}]).map
          (pairCrossingEdges s_x s_y).domRestrict =
      ProbabilityTheory.bernoulliProdMeasure
        (fun e : pairCrossingEdges s_x s_y ↦ lrpEdgeProb d N β hβ e) := by
  set P := lrpMeasure d N β hβ
  set E : Set (LRPConfig d N) := {ω | ballProcess ω m U_x = s_x ∧ ballProcess ω m U_y = s_y}
  have hE_meas : MeasurableSet E := (Set.to_countable E).measurableSet
  have hdom_meas := measurable_domRestrict_pairCrossingEdges s_x s_y
  ext B hB
  have hindSet : ProbabilityTheory.IndepSet E ((pairCrossingEdges s_x s_y).domRestrict ⁻¹' B) P :=
    (indep_ballProcess_pair_eq_pairCrossingEdges hβ m U_x U_y hdisj).indepSet_of_measurableSet
      (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _)) ⟨B, hB, rfl⟩
  rw [Measure.map_apply hdom_meas hB, ProbabilityTheory.cond_apply hE_meas,
    hindSet.measure_inter_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel hs (measure_ne_top P E), one_mul,
    ← Measure.map_apply hdom_meas hB, show P = lrpMeasure d N β hβ from rfl, lrpMeasure_def,
    ProbabilityTheory.map_domRestrict_bernoulliProdMeasure]

private noncomputable def pairCrossingEdgesEquiv {d N : ℕ} {s_x s_y : DisjointState d N}
    (hdisj : Disjoint (s_x.explored ∪ s_x.boundary) (s_y.explored ∪ s_y.boundary)) :
    (↥(s_x.boundary ×ˢ s_y.boundary)) ≃ pairCrossingEdges s_x s_y := by
  classical
  refine Equiv.ofBijective
    (fun p ↦ ⟨⟨s(p.1.1, p.1.2),
      mem_edgeSet_top_of_disjoint_union_mem hdisj
        (Finset.mem_product.mp p.2).1 (Finset.mem_product.mp p.2).2⟩,
      mk_mem_pairCrossingEdges hdisj
        (Finset.mem_product.mp p.2).1 (Finset.mem_product.mp p.2).2⟩) ⟨?_, ?_⟩
  · rintro ⟨⟨z₁, w₁⟩, h₁⟩ ⟨⟨z₂, w₂⟩, h₂⟩ hEq
    have hsym : s(z₁, w₁) = s(z₂, w₂) := congr_arg (fun z : pairCrossingEdges s_x s_y ↦ z.1.1) hEq
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact False.elim (Finset.disjoint_left.mp hdisj
        (Finset.mem_union_right _ (Finset.mem_product.mp h₁).1)
        (Finset.mem_union_right _ (Finset.mem_product.mp h₂).2))
  · rintro ⟨⟨e, he⟩, ⟨z, hz, w, hw, heq⟩⟩
    change e = s(z, w) at heq
    subst heq
    exact ⟨⟨(z, w), Finset.mem_product.mpr ⟨hz, hw⟩⟩, rfl⟩

/-- Exact conditional cross-frontier meeting probability given a disjoint pair of states
`(s_x, s_y)`:
$\mathbb{P}(\partial B_m(U_x) \leftrightarrow \partial B_m(U_y) \mid
\mathbf{B}_m(U_x) = s_x, \mathbf{B}_m(U_y) = s_y) = 1 - \prod_{(z, w)} (1 - p_{z, w})$. -/
theorem two_balls_meet_cond_eq_one_sub_prod {d N : ℕ} {β : ℝ} (hβ : 0 < β) (m : ℕ)
    (U_x U_y : Finset (BoxVertex d N)) {s_x s_y : DisjointState d N}
    (hdisj : Disjoint (s_x.explored ∪ s_x.boundary) (s_y.explored ∪ s_y.boundary))
    (hs : lrpMeasure d N β hβ {ω | ballProcess ω m U_x = s_x ∧ ballProcess ω m U_y = s_y} ≠ 0) :
    ((lrpMeasure d N β hβ)[|{ω |
        ballProcess ω m U_x = s_x ∧ ballProcess ω m U_y = s_y}]).real
          {ω | ∃ z ∈ s_x.boundary, ∃ w ∈ s_y.boundary, (lrpGraph ω).Adj z w} =
      1 - ∏ p ∈ (s_x.boundary ×ˢ s_y.boundary).attach,
        (1 - (lrpEdgeProb d N β hβ
          ⟨s(p.1.1, p.1.2), mem_edgeSet_top_of_disjoint_union_mem hdisj
            (Finset.mem_product.mp p.2).1 (Finset.mem_product.mp p.2).2⟩ : ℝ)) := by
  set μ := (lrpMeasure d N β hβ)[|{ω | ballProcess ω m U_x = s_x ∧ ballProcess ω m U_y = s_y}]
  have _ : IsProbabilityMeasure μ := ProbabilityTheory.cond_isProbabilityMeasure hs
  let ev : Set (LRPConfig d N) :=
    {ω | ∃ z ∈ s_x.boundary, ∃ w ∈ s_y.boundary, (lrpGraph ω).Adj z w}
  have hcompl_eq : evᶜ = (pairCrossingEdges s_x s_y).domRestrict ⁻¹'
      ({fun _ ↦ false} : Set (pairCrossingEdges s_x s_y → Bool)) := by
    ext ω
    simp only [ev, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, Set.mem_preimage,
      Set.mem_singleton_iff, funext_iff, lrpGraph_adj]
    constructor
    · rintro hall ⟨⟨e, he⟩, ⟨z, hz, w, hw, heq⟩⟩
      change e = s(z, w) at heq; subst heq
      cases hval : ω ⟨s(z, w), he⟩ with
      | false => exact hval
      | true => exact False.elim (hall z hz w hw (ne_of_disjoint_union_mem hdisj hz hw) hval)
    · intro hall z hz w hw _ htrue
      exact Bool.false_ne_true
        ((hall ⟨⟨s(z, w), mem_edgeSet_top_of_disjoint_union_mem hdisj hz hw⟩,
          mk_mem_pairCrossingEdges hdisj hz hw⟩).symm.trans htrue)
  have hsum : μ.real ev + μ.real evᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right (Set.to_countable ev).measurableSet.compl,
      Set.union_compl_self, probReal_univ]
  have hcompl_val : μ.real evᶜ =
      ∏ p ∈ (s_x.boundary ×ˢ s_y.boundary).attach,
        (1 - (lrpEdgeProb d N β hβ
          ⟨s(p.1.1, p.1.2), mem_edgeSet_top_of_disjoint_union_mem hdisj
            (Finset.mem_product.mp p.2).1 (Finset.mem_product.mp p.2).2⟩ : ℝ)) := by
    classical
    let _ : Fintype (pairCrossingEdges s_x s_y) := Fintype.ofFinite (pairCrossingEdges s_x s_y)
    rw [hcompl_eq,
      ← map_measureReal_apply (measurable_domRestrict_pairCrossingEdges s_x s_y)
        (measurableSet_singleton _),
      map_domRestrict_pairCrossingEdges_cond hβ m U_x U_y hdisj hs,
      ProbabilityTheory.bernoulliProdMeasure_real_singleton]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← (pairCrossingEdgesEquiv hdisj).prod_comp]
    exact Finset.prod_coe_sort_eq_attach (s_x.boundary ×ˢ s_y.boundary) _
  linarith

/-- Explicit exponential-product form of `two_balls_meet_cond_eq_one_sub_prod`. -/
theorem two_balls_meet_cond_eq_one_sub_prod_exp {d N : ℕ} {β : ℝ} (hβ : 0 < β) (m : ℕ)
    (U_x U_y : Finset (BoxVertex d N)) {s_x s_y : DisjointState d N}
    (hdisj : Disjoint (s_x.explored ∪ s_x.boundary) (s_y.explored ∪ s_y.boundary))
    (hs : lrpMeasure d N β hβ {ω | ballProcess ω m U_x = s_x ∧ ballProcess ω m U_y = s_y} ≠ 0) :
    ((lrpMeasure d N β hβ)[|{ω |
        ballProcess ω m U_x = s_x ∧ ballProcess ω m U_y = s_y}]).real
          {ω | ∃ z ∈ s_x.boundary, ∃ w ∈ s_y.boundary, (lrpGraph ω).Adj z w} =
      1 - ∏ p ∈ s_x.boundary ×ˢ s_y.boundary,
        if boxL1Dist p.1 p.2 = 1 then (0 : ℝ) else Real.exp (-β / (boxL1Dist p.1 p.2 : ℝ) ^ d) := by
  rw [two_balls_meet_cond_eq_one_sub_prod hβ m U_x U_y hdisj hs]
  congr 1
  rw [← Finset.prod_attach (s_x.boundary ×ˢ s_y.boundary) (fun p ↦
    if boxL1Dist p.1 p.2 = 1 then (0 : ℝ) else Real.exp (-β / (boxL1Dist p.1 p.2 : ℝ) ^ d))]
  exact Finset.prod_congr rfl fun p _ ↦
    one_sub_coe_lrpEdgeProb_mk hβ (mem_edgeSet_top_of_disjoint_union_mem hdisj
      (Finset.mem_product.mp p.2).1 (Finset.mem_product.mp p.2).2)

/-- Uniform exponential lower bound on the conditional cross-frontier meeting probability: for
$d \ge 1$, $N \ge 1$, and disjoint states $(s_x, s_y)$,
$\mathbb{P}(\partial B_m(U_x) \leftrightarrow \partial B_m(U_y) \mid
\mathbf{B}_m(U_x) = s_x, \mathbf{B}_m(U_y) = s_y) \ge
1 - \exp(-|\partial B_m(U_x)| |\partial B_m(U_y)| \cdot \beta / (d N)^d)$. -/
theorem two_balls_meet_cond_ge {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) {β : ℝ} (hβ : 0 < β)
    (m : ℕ) (U_x U_y : Finset (BoxVertex d N)) {s_x s_y : DisjointState d N}
    (hdisj : Disjoint (s_x.explored ∪ s_x.boundary) (s_y.explored ∪ s_y.boundary))
    (hs : lrpMeasure d N β hβ {ω | ballProcess ω m U_x = s_x ∧ ballProcess ω m U_y = s_y} ≠ 0) :
    1 - Real.exp (-(s_x.boundary.card : ℝ) * (s_y.boundary.card : ℝ) *
        (β / ((d : ℝ) * N) ^ d)) ≤
      ((lrpMeasure d N β hβ)[|{ω |
          ballProcess ω m U_x = s_x ∧ ballProcess ω m U_y = s_y}]).real
            {ω | ∃ z ∈ s_x.boundary, ∃ w ∈ s_y.boundary, (lrpGraph ω).Adj z w} := by
  rw [two_balls_meet_cond_eq_one_sub_prod hβ m U_x U_y hdisj hs]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdN_pos : (0 : ℝ) < ((d : ℝ) * N) ^ d := pow_pos (mul_pos hd_pos hN_pos) d
  have hprod_le :
      ∏ p ∈ (s_x.boundary ×ˢ s_y.boundary).attach,
        (1 - (lrpEdgeProb d N β hβ
          ⟨s(p.1.1, p.1.2), mem_edgeSet_top_of_disjoint_union_mem hdisj
            (Finset.mem_product.mp p.2).1 (Finset.mem_product.mp p.2).2⟩ : ℝ)) ≤
      Real.exp (-(s_x.boundary.card : ℝ) * (s_y.boundary.card : ℝ) *
        (β / ((d : ℝ) * N) ^ d)) := by
    have hterm : ∀ p ∈ (s_x.boundary ×ˢ s_y.boundary).attach,
        1 - (lrpEdgeProb d N β hβ
          ⟨s(p.1.1, p.1.2), mem_edgeSet_top_of_disjoint_union_mem hdisj
            (Finset.mem_product.mp p.2).1 (Finset.mem_product.mp p.2).2⟩ : ℝ) ≤
          Real.exp (-β / ((d : ℝ) * N) ^ d) := by
      intro p _
      have hne : p.1.1 ≠ p.1.2 := ne_of_disjoint_union_mem hdisj
        (Finset.mem_product.mp p.2).1 (Finset.mem_product.mp p.2).2
      have hpow_pos : (0 : ℝ) < (boxL1Dist p.1.1 p.1.2 : ℝ) ^ d :=
        pow_pos (Nat.cast_pos.mpr (boxL1Dist_pos_iff.mpr hne)) d
      have hpow_le : (boxL1Dist p.1.1 p.1.2 : ℝ) ^ d ≤ ((d : ℝ) * N) ^ d := by
        gcongr; exact_mod_cast boxL1Dist_le p.1.1 p.1.2
      refine (one_sub_coe_lrpEdgeProb_le_exp hβ _).trans (Real.exp_le_exp.mpr ?_)
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hβ.le hpow_pos hpow_le
    have h1 := Finset.prod_le_prod₀ (fun p _ ↦ sub_nonneg.mpr (unitInterval.le_one _)) hterm
    refine h1.trans_eq ?_
    rw [Finset.prod_const, Finset.card_attach, Finset.card_product, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  linarith

/-- Counterexample showing that exact equality in the exponential-sum bound fails for
$d = 1, N = 2, \beta = 1, U_x = \{0\}, U_y = \{1\}, m = 0$, because the nearest-neighbor edge
$\{0, 1\}$ has connection probability $1$ rather than $1 - e^{-\beta}$. -/
theorem uniform_estimate_counterexample :
    let v0 : BoxVertex 1 2 := fun _ ↦ 0
    let v1 : BoxVertex 1 2 := fun _ ↦ 1
    let U_x : Finset (BoxVertex 1 2) := {v0}
    let U_y : Finset (BoxVertex 1 2) := {v1}
    let s_x : DisjointState 1 2 := ⟨∅, U_x, Finset.disjoint_empty_left U_x⟩
    let s_y : DisjointState 1 2 := ⟨∅, U_y, Finset.disjoint_empty_left U_y⟩
    ((lrpMeasure 1 2 1 zero_lt_one)[|{ω |
        ballProcess ω 0 U_x = s_x ∧ ballProcess ω 0 U_y = s_y}]).real
          {ω | ∃ z ∈ s_x.boundary, ∃ w ∈ s_y.boundary, (lrpGraph ω).Adj z w} ≠
      1 - Real.exp (-∑ z ∈ s_x.boundary, ∑ w ∈ s_y.boundary,
        (1 : ℝ) / (boxL1Dist z w : ℝ) ^ 1) := by
  intro v0 v1 U_x U_y s_x s_y
  have hv01 : v0 ≠ v1 := fun h ↦ absurd (congr_fun h 0) (by decide)
  have hdisj : Disjoint (s_x.explored ∪ s_x.boundary) (s_y.explored ∪ s_y.boundary) := by
    simp [s_x, s_y, U_x, U_y, hv01]
  have hs : lrpMeasure 1 2 1 zero_lt_one
      {ω | ballProcess ω 0 U_x = s_x ∧ ballProcess ω 0 U_y = s_y} ≠ 0 := by
    rw [show {ω : LRPConfig 1 2 | ballProcess ω 0 U_x = s_x ∧ ballProcess ω 0 U_y = s_y} =
      Set.univ from Set.ext fun _ ↦ by simp [s_x, s_y], measure_univ]
    exact one_ne_zero
  have hd01 : boxL1Dist v0 v1 = 1 := by
    have hcast : (boxL1Dist v0 v1 : ℤ) = 1 := by
      rw [natCast_boxL1Dist]; simp [v0, v1, boxToInt_apply]
    exact_mod_cast hcast
  rw [two_balls_meet_cond_eq_one_sub_prod_exp zero_lt_one 0 U_x U_y hdisj hs]
  have hprod : (s_x.boundary ×ˢ s_y.boundary : Finset (BoxVertex 1 2 × BoxVertex 1 2)) =
      {(v0, v1)} := by
    ext p; simp [s_x, s_y, U_x, U_y, Prod.ext_iff]
  rw [hprod, Finset.prod_singleton]
  simp only [s_x, s_y, U_x, U_y, Finset.sum_singleton, hd01, pow_one, Nat.cast_one, div_one,
    ↓reduceIte, sub_zero, ne_eq]
  intro hEq
  exact (Real.exp_pos (-1 : ℝ)).ne' (by linarith : Real.exp (-1 : ℝ) = 0)

/-- Unconditional stopping-time lower bound over disjoint states: for any $d \ge 1, N \ge 1,
\beta > 0$, step $m$, subsets $U_x, U_y$, and boundary threshold $M_{\mathrm{bd}} \ge 0$,
$(1 - \exp(-M_{\mathrm{bd}}^2 \beta / (d N)^d)) \cdot
\mathbb{P}(|\partial B_m(U_x)| \ge M_{\mathrm{bd}}, |\partial B_m(U_y)| \ge M_{\mathrm{bd}}) \le
\mathbb{P}(\tau \le 2m + 1)$. -/
theorem prob_emeetTime_le_of_boundary_ge {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) {β : ℝ}
    (hβ : 0 < β) (m : ℕ) (U_x U_y : Finset (BoxVertex d N)) {M_bd : ℝ} (hM : 0 ≤ M_bd) :
    (1 - Real.exp (-M_bd ^ 2 * (β / ((d : ℝ) * N) ^ d))) *
        (lrpMeasure d N β hβ).real
          {ω | M_bd ≤ ((graphBoundary ω m U_x).card : ℝ) ∧
            M_bd ≤ ((graphBoundary ω m U_y).card : ℝ)} ≤
      (lrpMeasure d N β hβ).real
        {ω | emeetTime ω U_x U_y ≤ ((2 * m + 1 : ℕ) : ℕ∞)} := by
  set P := lrpMeasure d N β hβ
  set E : Set (LRPConfig d N) :=
    {ω | M_bd ≤ ((graphBoundary ω m U_x).card : ℝ) ∧
      M_bd ≤ ((graphBoundary ω m U_y).card : ℝ)}
  set T : Set (LRPConfig d N) := {ω | emeetTime ω U_x U_y ≤ ((2 * m + 1 : ℕ) : ℕ∞)}
  set E_early : Set (LRPConfig d N) := E ∩ {ω | emeetTime ω U_x U_y ≤ ((2 * m : ℕ) : ℕ∞)}
  set E_late : Set (LRPConfig d N) := E ∩ {ω | ((2 * m : ℕ) : ℕ∞) < emeetTime ω U_x U_y}
  let goodPairs : Finset (DisjointState d N × DisjointState d N) :=
    Finset.univ.filter fun p ↦
      Disjoint (p.1.explored ∪ p.1.boundary) (p.2.explored ∪ p.2.boundary) ∧
      M_bd ≤ (p.1.boundary.card : ℝ) ∧ M_bd ≤ (p.2.boundary.card : ℝ)
  let S_p : DisjointState d N × DisjointState d N → Set (LRPConfig d N) :=
    fun p ↦ {ω | ballProcess ω m U_x = p.1 ∧ ballProcess ω m U_y = p.2}
  have hmeas_all : ∀ A : Set (LRPConfig d N), MeasurableSet A :=
    fun A ↦ (Set.to_countable A).measurableSet
  have hE_split : E = E_early ∪ E_late := Set.ext fun ω ↦ by
    simp only [E_early, E_late, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ (le_or_gt _ _).imp (fun hle ↦ ⟨h, hle⟩) (fun hgt ↦ ⟨h, hgt⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hE_disj : Disjoint E_early E_late := Set.disjoint_iff.mpr fun ω ⟨⟨_, hle⟩, ⟨_, hgt⟩⟩ ↦
    absurd (show emeetTime ω U_x U_y ≤ ((2 * m : ℕ) : ℕ∞) from hle) (not_le_of_gt hgt)
  have hPE_eq : P.real E = P.real E_early + P.real E_late := by
    rw [hE_split, measureReal_union hE_disj (hmeas_all E_late)]
  have hdisj_of_ball : ∀ {ω} {p : DisjointState d N × DisjointState d N},
      Disjoint (p.1.explored ∪ p.1.boundary) (p.2.explored ∪ p.2.boundary) →
      ballProcess ω m U_x = p.1 → ballProcess ω m U_y = p.2 →
      ((2 * m : ℕ) : ℕ∞) < emeetTime ω U_x U_y := fun {ω} {p} hdisj hbx hby ↦
    lt_emeetTime_iff.mpr (by
      rw [show (2 * m + 1) / 2 = m by omega, show (2 * m) / 2 = m by omega,
        ← explored_union_boundary_ballProcess ω m U_x,
        ← explored_union_boundary_ballProcess ω m U_y, hbx, hby]; exact hdisj)
  have hE_late_eq : E_late = ⋃ p ∈ goodPairs, S_p p := by
    ext ω
    simp only [E_late, E, S_p, goodPairs, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hx, hy⟩, hgt⟩
      refine ⟨(ballProcess ω m U_x, ballProcess ω m U_y), ⟨?_, ?_, ?_⟩, rfl, rfl⟩
      · have hdisj_exp := lt_emeetTime_iff.mp hgt
        rw [show (2 * m + 1) / 2 = m by omega, show (2 * m) / 2 = m by omega] at hdisj_exp
        simpa only [explored_union_boundary_ballProcess] using hdisj_exp
      · simpa only [ballProcess_boundary] using hx
      · simpa only [ballProcess_boundary] using hy
    · rintro ⟨p, ⟨hdisj, hx, hy⟩, hbx, hby⟩
      have hbdx : graphBoundary ω m U_x = p.1.boundary := by rw [← hbx, ballProcess_boundary]
      have hbdy : graphBoundary ω m U_y = p.2.boundary := by rw [← hby, ballProcess_boundary]
      exact ⟨⟨hbdx ▸ hx, hbdy ▸ hy⟩, hdisj_of_ball hdisj hbx hby⟩
  have hS_disj : Set.PairwiseDisjoint (↑goodPairs) S_p := fun p₁ _ p₂ _ hne ↦
    Set.disjoint_iff.mpr fun _ ⟨⟨h1x, h1y⟩, ⟨h2x, h2y⟩⟩ ↦
      hne (Prod.ext (h1x.symm.trans h2x) (h1y.symm.trans h2y))
  have hTS_disj : Set.PairwiseDisjoint (↑goodPairs) (fun p ↦ T ∩ S_p p) :=
    fun p₁ hp₁ p₂ hp₂ hne ↦
      (hS_disj hp₁ hp₂ hne).mono Set.inter_subset_right Set.inter_subset_right
  have hPE_late_eq : P.real E_late = ∑ p ∈ goodPairs, P.real (S_p p) :=
    hE_late_eq ▸ measureReal_biUnion_finset hS_disj (fun _ _ ↦ hmeas_all _)
  have hearly_sub_T : E_early ⊆ T := fun _ ⟨_, hle⟩ ↦
    (show emeetTime _ U_x U_y ≤ ((2 * m : ℕ) : ℕ∞) from hle).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have hlate_sub_T : (⋃ p ∈ goodPairs, (T ∩ S_p p)) ⊆ T := fun _ hω ↦ by
    simp only [Set.mem_iUnion, Set.mem_inter_iff] at hω; exact hω.choose_spec.2.1
  have hdisj_T_parts : Disjoint E_early (⋃ p ∈ goodPairs, (T ∩ S_p p)) :=
    hE_disj.mono_right (hE_late_eq ▸ fun _ hω ↦ by
      simp only [Set.mem_iUnion, Set.mem_inter_iff] at hω ⊢
      obtain ⟨p, hp, _, hS⟩ := hω; exact ⟨p, hp, hS⟩)
  have hPT_ge : P.real E_early + ∑ p ∈ goodPairs, P.real (T ∩ S_p p) ≤ P.real T := by
    have hsum_eq : P.real E_early + ∑ p ∈ goodPairs, P.real (T ∩ S_p p) =
        P.real (E_early ∪ ⋃ p ∈ goodPairs, (T ∩ S_p p)) := by
      rw [measureReal_union hdisj_T_parts (hmeas_all _) (measure_ne_top P _) (measure_ne_top P _),
        measureReal_biUnion_finset hTS_disj (fun _ _ ↦ hmeas_all _)]
    exact hsum_eq ▸ measureReal_mono
      (Set.union_subset hearly_sub_T hlate_sub_T) (measure_ne_top P _)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcoeff_nonneg : 0 ≤ β / ((d : ℝ) * N) ^ d := by positivity
  have h1_coeff_le1 : 1 - Real.exp (-M_bd ^ 2 * (β / ((d : ℝ) * N) ^ d)) ≤ 1 := by
    linarith [Real.exp_pos (-M_bd ^ 2 * (β / ((d : ℝ) * N) ^ d))]
  have hterm : ∀ p ∈ goodPairs,
      (1 - Real.exp (-M_bd ^ 2 * (β / ((d : ℝ) * N) ^ d))) * P.real (S_p p) ≤
        P.real (T ∩ S_p p) := by
    intro p hp
    obtain ⟨hdisj, hpx, hpy⟩ := (Finset.mem_filter.mp hp).2
    by_cases hs0 : P (S_p p) = 0
    · rw [measureReal_def, hs0, ENNReal.toReal_zero, mul_zero]; exact measureReal_nonneg
    · have hS_pos : 0 < P.real (S_p p) := by
        rw [measureReal_def]; exact ENNReal.toReal_pos hs0 (measure_ne_top P (S_p p))
      let ev : Set (LRPConfig d N) :=
        {ω | ∃ z ∈ p.1.boundary, ∃ w ∈ p.2.boundary, (lrpGraph ω).Adj z w}
      have hT_inter : T ∩ S_p p = S_p p ∩ ev := Set.ext fun ω ↦ by
        simp only [T, S_p, ev, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun ⟨hT, hbx, hby⟩ ↦ ⟨⟨hbx, hby⟩, by
            simpa only [← hbx, ← hby, ballProcess_boundary] using
              (emeetTime_le_two_mul_succ_iff_adj_of_gt (hdisj_of_ball hdisj hbx hby)).mp hT⟩,
          fun ⟨⟨hbx, hby⟩, hadj⟩ ↦ ⟨(emeetTime_le_two_mul_succ_iff_adj_of_gt
            (hdisj_of_ball hdisj hbx hby)).mpr (by
              simpa only [← hbx, ← hby, ballProcess_boundary] using hadj), hbx, hby⟩⟩
      have hcond_eq : (P[|S_p p]).real ev = P.real (T ∩ S_p p) / P.real (S_p p) := by
        rw [hT_inter, measureReal_def, ProbabilityTheory.cond_apply (hmeas_all (S_p p)),
          ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
          inv_mul_eq_div]
      have hcond_ge := two_balls_meet_cond_ge hd hN hβ m U_x U_y hdisj hs0
      have hM_sq : M_bd ^ 2 ≤ (p.1.boundary.card : ℝ) * (p.2.boundary.card : ℝ) :=
        sq M_bd ▸ mul_le_mul hpx hpy hM (Nat.cast_nonneg _)
      have hexp_le : Real.exp (-(p.1.boundary.card : ℝ) * (p.2.boundary.card : ℝ) *
          (β / ((d : ℝ) * N) ^ d)) ≤ Real.exp (-M_bd ^ 2 * (β / ((d : ℝ) * N) ^ d)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hcoeff_nonneg)
      exact (le_div_iff₀ hS_pos).mp (by rw [← hcond_eq]; linarith)
  calc
    (1 - Real.exp (-M_bd ^ 2 * (β / ((d : ℝ) * N) ^ d))) * P.real E
      = (1 - Real.exp (-M_bd ^ 2 * (β / ((d : ℝ) * N) ^ d))) * P.real E_early +
          ∑ p ∈ goodPairs,
            (1 - Real.exp (-M_bd ^ 2 * (β / ((d : ℝ) * N) ^ d))) * P.real (S_p p) := by
          rw [hPE_eq, hPE_late_eq, mul_add, Finset.mul_sum]
    _ ≤ 1 * P.real E_early + ∑ p ∈ goodPairs, P.real (T ∩ S_p p) :=
          add_le_add (mul_le_mul_of_nonneg_right h1_coeff_le1 measureReal_nonneg)
            (Finset.sum_le_sum hterm)
    _ ≤ P.real T := by simpa only [one_mul] using hPT_ge

end PairCrossingAndUniformEstimate

/-! ### Quantitative stopping-time / diameter upper rate and main theorems -/

section MainTheorems

private lemma measureReal_biUnion_finset_le {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Finset ι) (f : ι → Set α) :
    μ.real (⋃ i ∈ S, f i) ≤ ∑ i ∈ S, μ.real (f i) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have heq : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := Set.ext fun _ ↦ by simp
    rw [heq, Finset.sum_insert ha]
    exact (measureReal_union_le (f a) _).trans (add_le_add le_rfl ih)

private lemma tendsto_log_log_atTop :
    Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma tendsto_one_sub_const_mul_rpow_neg_one (c : ℝ) :
    Tendsto (fun N : ℕ ↦ 1 - c * (N : ℝ) ^ (-1 : ℝ)) atTop (nhds 1) := by
  have hpow : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-1 : ℝ)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp tendsto_natCast_atTop_atTop
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := c)).mul hpow)

/-- Quantitative stopping-time and diameter upper rate: for $d \ge 1$, $\beta > 0$, and
$\varepsilon > 0$, setting $\varepsilon' = \min(\varepsilon, 1/4)$, $\alpha = 1/2 + \varepsilon'/2$,
and $m(N) = \lfloor \alpha d \log N / \log \log N \rfloor$, there exist $R \in \mathbb{N}$ and
$N_* \ge 3$ such that for all $N \ge N_*$, every pair $x, y \in [N]^d$ satisfies
$\mathbb{P}(D(x, y) \le 2R + 2m(N) + 1) \ge 1 - 4 N^{-(2d + 1)}$ and the box diameter satisfies
$\mathbb{P}(D_N \le 2R + 2m(N) + 1) \ge 1 - 4 N^{-1}$. -/
theorem stopping_time_and_diam_upper_rate {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β)
    {ε : ℝ} (hε : 0 < ε) :
    let ε' : ℝ := min ε (1 / 4)
    let α : ℝ := 1 / 2 + ε' / 2
    ∃ R : ℕ, ∃ N_star : ℕ, 3 ≤ N_star ∧
      ∀ N ≥ N_star,
        let m : ℕ := Nat.floor (α * (d : ℝ) * Real.log N / Real.log (Real.log N))
        (∀ x y : BoxVertex d N,
          1 - 4 * (N : ℝ) ^ (-(2 * (d : ℝ) + 1)) ≤
            (lrpMeasure d N β hβ).real
              {ω | (lrpGraph ω).dist x y ≤ 2 * R + 2 * m + 1}) ∧
        1 - 4 * (N : ℝ) ^ (-1 : ℝ) ≤
          (lrpMeasure d N β hβ).real
            {ω | (lrpGraph ω).diam ≤ 2 * R + 2 * m + 1} := by
  intro ε' α
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ 1 / 4 := min_le_right ε (1 / 4)
  obtain ⟨c_up, _, hconc⟩ := concentration_2_mul hd hβ
  obtain ⟨c₁, _, c₂, hc₂_pos, hK⟩ :=
    hconc α (by dsimp only [α]; linarith) (by dsimp only [α]; linarith)
  obtain ⟨R₀, hR₀⟩ := exists_nat_ge ((2 * (d : ℝ) + 3) / c₂)
  let R : ℕ := d * R₀
  obtain ⟨N₁, hN₁, hbound⟩ := hK ((2 * R + 1) ^ d)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hev_all : ∀ᶠ N : ℕ in atTop,
      max N₁ (max R₀ (max 5 (2 ^ (2 * d) * 5))) ≤ N ∧
        1 < Real.log (Real.log (N : ℝ)) ∧
        α * c₁ / Real.log (Real.log (N : ℝ)) ≤ ε' / 4 ∧
        Real.exp (-(β / (d : ℝ) ^ d) * (N : ℝ) ^ (ε' * (d : ℝ) / 2)) ≤
          (N : ℝ) ^ (-(2 * (d : ℝ) + 3)) :=
    (eventually_ge_atTop _).and ((tendsto_log_log_atTop.eventually_gt_atTop 1).and
      (((tendsto_const_nhds (x := α * c₁)).div_atTop
          tendsto_log_log_atTop).eventually_le_const (by positivity) |>.and
        (eventually_exp_neg_mul_rpow_le_rpow (by positivity) (by positivity) (2 * (d : ℝ) + 3))))
  obtain ⟨N_star, hN_star⟩ := eventually_atTop.mp hev_all
  refine ⟨R, N_star,
    hN₁.trans (le_trans (le_max_left _ _) (hN_star N_star le_rfl).1), fun N hN ↦ ?_⟩
  intro m
  obtain ⟨hN_max, _, hc1_err, hexp_err⟩ := hN_star N hN
  have hN1_le : N₁ ≤ N := (le_max_left _ _).trans hN_max
  have hR0_le : R₀ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN_max)
  have h5_le : 5 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hN_max))
  have h2d5_le : 2 ^ (2 * d) * 5 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hN_max))
  have hN_ge1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
  have hN_ge_one_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
  set P := lrpMeasure d N β hβ
  let M_bd : ℝ := (N : ℝ) ^ ((1 / 2 + ε' / 4) * (d : ℝ))
  have hexp_M_eq : M_bd ^ 2 * (β / ((d : ℝ) * N) ^ d) =
      (β / (d : ℝ) ^ d) * (N : ℝ) ^ (ε' * (d : ℝ) / 2) := by
    have hM2 : M_bd ^ 2 = (N : ℝ) ^ (d : ℝ) * (N : ℝ) ^ (ε' * (d : ℝ) / 2) := by
      dsimp only [M_bd]; rw [sq, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; congr 1; ring
    rw [hM2, Real.rpow_natCast, mul_pow]
    field_simp [pow_ne_zero d hN_pos.ne', pow_ne_zero d hd_pos.ne']
  have hp_err_le : Real.exp (-M_bd ^ 2 * (β / ((d : ℝ) * N) ^ d)) ≤
      (N : ℝ) ^ (-(2 * (d : ℝ) + 3)) := by
    rw [show -M_bd ^ 2 * (β / ((d : ℝ) * N) ^ d) =
      -(β / (d : ℝ) ^ d) * (N : ℝ) ^ (ε' * (d : ℝ) / 2) by rw [neg_mul, hexp_M_eq, neg_mul]]
    exact hexp_err
  have hpair_err : ∀ x y : BoxVertex d N,
      1 - 5 * (N : ℝ) ^ (-(2 * (d : ℝ) + 3)) ≤
        P.real {ω | (lrpGraph ω).dist x y ≤ 2 * R + 2 * m + 1} := by
    intro x y
    have hU_bd : ∀ z : BoxVertex d N,
        1 - 2 * (N : ℝ) ^ (-(2 * (d : ℝ) + 3)) ≤
          P.real {ω | M_bd ≤ ((graphBoundary ω m (boxL1Ball z R)).card : ℝ)} := by
      intro z
      have hU_ne : (boxL1Ball z R).Nonempty := boxL1Ball_nonempty z R
      have hU_ge1 : (1 : ℝ) ≤ ((boxL1Ball z R).card : ℝ) :=
        by exact_mod_cast Finset.Nonempty.card_pos hU_ne
      have hU_geR0 : (R₀ : ℝ) ≤ ((boxL1Ball z R).card : ℝ) := by
        have hRdiv : R / d = R₀ := Nat.mul_div_right R₀ hd
        have h1 : (R₀ + 1) ^ d ≤ (boxL1Ball z R).card := by
          have := card_boxL1Ball_ge (hRdiv.symm ▸ hR0_le) z; rwa [hRdiv] at this
        have h2 : (R₀ + 1 : ℝ) ≤ ((R₀ + 1 : ℕ) : ℝ) ^ d := by
          simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ R₀ + 1) hd
        have h1' : ((R₀ + 1 : ℕ) : ℝ) ^ d ≤ ((boxL1Ball z R).card : ℝ) := by exact_mod_cast h1
        linarith
      have h_c2 : 2 * (d : ℝ) + 3 ≤ c₂ * ((boxL1Ball z R).card : ℝ) :=
        ((div_le_iff₀' hc₂_pos).mp hR₀).trans (mul_le_mul_of_nonneg_left hU_geR0 hc₂_pos.le)
      have hpow_c2 : (N : ℝ) ^ (-c₂ * ((boxL1Ball z R).card : ℝ)) ≤
          (N : ℝ) ^ (-(2 * (d : ℝ) + 3)) :=
        Real.rpow_le_rpow_of_exponent_le hN_ge_one_real (by linarith)
      have hexp_le : (1 / 2 + ε' / 4) * (d : ℝ) ≤
          α * (d : ℝ) * (1 - c₁ / Real.log (Real.log (N : ℝ))) := by
        rw [show α * (d : ℝ) * (1 - c₁ / Real.log (Real.log (N : ℝ))) =
          (1 / 2 + ε' / 2 - α * c₁ / Real.log (Real.log (N : ℝ))) * (d : ℝ) by
            dsimp only [α]; ring]
        exact mul_le_mul_of_nonneg_right (by linarith) hd_pos.le
      have hM_le : M_bd ≤
          (N : ℝ) ^ (α * (d : ℝ) * (1 - c₁ / Real.log (Real.log (N : ℝ)))) *
            ((boxL1Ball z R).card : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hN_ge_one_real hexp_le).trans
          (le_mul_of_one_le_right (Real.rpow_pos_of_pos hN_pos _).le hU_ge1)
      have hconc_z := hbound N hN1_le (boxL1Ball z R) hU_ne (card_boxL1Ball_le z)
      have hsub : {ω : LRPConfig d N |
            (N : ℝ) ^ (α * (d : ℝ) * (1 - c₁ / Real.log (Real.log (N : ℝ)))) *
              ((boxL1Ball z R).card : ℝ) ≤ ((graphBoundary ω m (boxL1Ball z R)).card : ℝ) ∧
            ((graphBoundary ω m (boxL1Ball z R)).card : ℝ) ≤
              (N : ℝ) ^ (α * (d : ℝ) * (1 + c_up / Real.log (Real.log (N : ℝ)))) *
                ((boxL1Ball z R).card : ℝ)} ⊆
          {ω : LRPConfig d N | M_bd ≤ ((graphBoundary ω m (boxL1Ball z R)).card : ℝ)} :=
        fun _ hω ↦ hM_le.trans hω.1
      have hmono := hconc_z.trans (measureReal_mono hsub (measure_ne_top P _))
      linarith
    let Ex : Set (LRPConfig d N) := {ω | M_bd ≤ ((graphBoundary ω m (boxL1Ball x R)).card : ℝ)}
    let Ey : Set (LRPConfig d N) := {ω | M_bd ≤ ((graphBoundary ω m (boxL1Ball y R)).card : ℝ)}
    have hExy_ge : 1 - 4 * (N : ℝ) ^ (-(2 * (d : ℝ) + 3)) ≤ P.real (Ex ∩ Ey) := by
      have hEx_compl : P.real Exᶜ ≤ 2 * (N : ℝ) ^ (-(2 * (d : ℝ) + 3)) := by
        rw [measureReal_compl_eq_one_sub]; linarith [hU_bd x]
      have hEy_compl : P.real Eyᶜ ≤ 2 * (N : ℝ) ^ (-(2 * (d : ℝ) + 3)) := by
        rw [measureReal_compl_eq_one_sub]; linarith [hU_bd y]
      have hcompl_sub : (Ex ∩ Ey)ᶜ ⊆ Exᶜ ∪ Eyᶜ := fun _ hω ↦ by
        simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union, not_and_or] at hω ⊢
        exact hω
      have hcompl_le := (measureReal_mono hcompl_sub (measure_ne_top P _)).trans
        (measureReal_union_le Exᶜ Eyᶜ)
      rw [measureReal_compl_eq_one_sub] at hcompl_le; linarith
    have hmeet := prob_emeetTime_le_of_boundary_ge hd hN_ge1 hβ m
      (boxL1Ball x R) (boxL1Ball y R) (M_bd := M_bd) (Real.rpow_pos_of_pos hN_pos _).le
    have ha_le1 : Real.exp (-M_bd ^ 2 * (β / ((d : ℝ) * N) ^ d)) ≤ 1 := Real.exp_le_one_iff.mpr
      (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity))
    have hprod_ge := (mul_le_mul_of_nonneg_left hExy_ge (by linarith)).trans hmeet
    have hmul_expand :
        1 - Real.exp (-M_bd ^ 2 * (β / ((d : ℝ) * N) ^ d)) - 4 * (N : ℝ) ^ (-(2 * (d : ℝ) + 3)) ≤
          (1 - Real.exp (-M_bd ^ 2 * (β / ((d : ℝ) * N) ^ d))) *
            (1 - 4 * (N : ℝ) ^ (-(2 * (d : ℝ) + 3))) := by
      have ha_nn : 0 ≤ Real.exp (-M_bd ^ 2 * (β / ((d : ℝ) * N) ^ d)) := (Real.exp_pos _).le
      have hb_nn : 0 ≤ 4 * (N : ℝ) ^ (-(2 * (d : ℝ) + 3)) := by positivity
      nlinarith
    have hdist_ge := prob_dist_le_ge_prob_emeetTime_le hβ x y R m
    linarith
  refine ⟨fun x y ↦ ?_, ?_⟩
  · have hpair := hpair_err x y
    have hN5 : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h5_le
    have hrpow_step : (N : ℝ) ^ (-(2 * (d : ℝ) + 3)) =
        (N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ (-(2 * (d : ℝ) + 2)) := by
      rw [← Real.rpow_add hN_pos]; congr 1; ring
    have hrpow_inv : (5 : ℝ) * (N : ℝ) ^ (-1 : ℝ) ≤ 1 := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_one hN_pos]; exact hN5
    have hrpow_mono : (N : ℝ) ^ (-(2 * (d : ℝ) + 2)) ≤ (N : ℝ) ^ (-(2 * (d : ℝ) + 1)) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge_one_real (by linarith)
    linarith [show 5 * (N : ℝ) ^ (-(2 * (d : ℝ) + 3)) ≤ 4 * (N : ℝ) ^ (-(2 * (d : ℝ) + 1)) from
      calc
        5 * (N : ℝ) ^ (-(2 * (d : ℝ) + 3))
          = (5 * (N : ℝ) ^ (-1 : ℝ)) * (N : ℝ) ^ (-(2 * (d : ℝ) + 2)) := by
              rw [hrpow_step, mul_assoc]
        _ ≤ 1 * (N : ℝ) ^ (-(2 * (d : ℝ) + 2)) :=
              mul_le_mul_of_nonneg_right hrpow_inv (Real.rpow_pos_of_pos hN_pos _).le
        _ ≤ 4 * (N : ℝ) ^ (-(2 * (d : ℝ) + 1)) := by
              linarith [hrpow_mono, Real.rpow_pos_of_pos hN_pos (-(2 * (d : ℝ) + 1))]]
  · have hd_sub : {ω : LRPConfig d N | (lrpGraph ω).diam ≤ 2 * R + 2 * m + 1}ᶜ ⊆
        ⋃ p ∈ (Finset.univ : Finset (BoxVertex d N × BoxVertex d N)),
          {ω : LRPConfig d N | (lrpGraph ω).dist p.1 p.2 ≤ 2 * R + 2 * m + 1}ᶜ := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ] at hω ⊢
      by_contra! hnot
      have _ : Nonempty (BoxVertex d N) := ⟨fun _ ↦ 0⟩
      obtain ⟨u, v, huv⟩ := (lrpGraph ω).exists_dist_eq_diam
      exact hω (huv ▸ hnot (u, v) trivial)
    have hterm_le : ∀ p : BoxVertex d N × BoxVertex d N,
        P.real {ω : LRPConfig d N | (lrpGraph ω).dist p.1 p.2 ≤ 2 * R + 2 * m + 1}ᶜ ≤
          5 * (N : ℝ) ^ (-(2 * (d : ℝ) + 3)) := fun p ↦ by
      rw [measureReal_compl_eq_one_sub]; linarith [hpair_err p.1 p.2]
    have hcard_eq : Fintype.card (BoxVertex d N × BoxVertex d N) = (N + 1) ^ (2 * d) := by
      rw [Fintype.card_prod, card_boxVertex, ← pow_add, two_mul]
    have hsum_le : P.real {ω : LRPConfig d N | (lrpGraph ω).diam ≤ 2 * R + 2 * m + 1}ᶜ ≤
        ((N + 1 : ℝ) ^ (2 * d)) * (5 * (N : ℝ) ^ (-(2 * (d : ℝ) + 3))) := by
      refine ((measureReal_mono hd_sub (measure_ne_top P _)).trans
        (measureReal_biUnion_finset_le P Finset.univ _)).trans ?_
      calc
        ∑ p : BoxVertex d N × BoxVertex d N,
            P.real {ω : LRPConfig d N | (lrpGraph ω).dist p.1 p.2 ≤ 2 * R + 2 * m + 1}ᶜ
          ≤ ∑ _p : BoxVertex d N × BoxVertex d N, (5 * (N : ℝ) ^ (-(2 * (d : ℝ) + 3))) :=
              Finset.sum_le_sum fun p _ ↦ hterm_le p
        _ = ((N + 1 : ℝ) ^ (2 * d)) * (5 * (N : ℝ) ^ (-(2 * (d : ℝ) + 3))) := by
              rw [Finset.sum_const, Finset.card_univ, hcard_eq, nsmul_eq_mul]; push_cast; rfl
    have hN1_le_2N : (N + 1 : ℝ) ^ (2 * d) ≤ (2 : ℝ) ^ (2 * d) * (N : ℝ) ^ (2 * d) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) (2 * d)
    have hrpow_2d : (N : ℝ) ^ (2 * d) * (N : ℝ) ^ (-(2 * (d : ℝ) + 3)) = (N : ℝ) ^ (-3 : ℝ) := by
      rw [← Real.rpow_natCast (N : ℝ) (2 * d), ← Real.rpow_add hN_pos]; congr 1; push_cast; ring
    have hN_pow_neg2 : (N : ℝ) * (N : ℝ) ^ (-3 : ℝ) = (N : ℝ) ^ (-2 : ℝ) := by
      nth_rw 1 [← Real.rpow_one (N : ℝ)]; rw [← Real.rpow_add hN_pos]; norm_num
    have hneg2_le : (N : ℝ) ^ (-2 : ℝ) ≤ 4 * (N : ℝ) ^ (-1 : ℝ) := by
      have h1 := Real.rpow_le_rpow_of_exponent_le hN_ge_one_real (by norm_num : (-2 : ℝ) ≤ -1)
      linarith [Real.rpow_pos_of_pos hN_pos (-1 : ℝ)]
    have hcompl_diam : P.real {ω | (lrpGraph ω).diam ≤ 2 * R + 2 * m + 1}ᶜ ≤
        4 * (N : ℝ) ^ (-1 : ℝ) := by
      have hreassoc : ((2 : ℝ) ^ (2 * d) * (N : ℝ) ^ (2 * d)) *
          (5 * (N : ℝ) ^ (-(2 * (d : ℝ) + 3))) =
          ((2 : ℝ) ^ (2 * d) * 5) * ((N : ℝ) ^ (2 * d) * (N : ℝ) ^ (-(2 * (d : ℝ) + 3))) := by
        ring
      calc
        P.real {ω | (lrpGraph ω).diam ≤ 2 * R + 2 * m + 1}ᶜ
          ≤ ((N + 1 : ℝ) ^ (2 * d)) * (5 * (N : ℝ) ^ (-(2 * (d : ℝ) + 3))) := hsum_le
        _ ≤ ((2 : ℝ) ^ (2 * d) * (N : ℝ) ^ (2 * d)) * (5 * (N : ℝ) ^ (-(2 * (d : ℝ) + 3))) :=
              mul_le_mul_of_nonneg_right hN1_le_2N (by positivity)
        _ = ((2 : ℝ) ^ (2 * d) * 5) * (N : ℝ) ^ (-3 : ℝ) := by rw [hreassoc, hrpow_2d]
        _ ≤ (N : ℝ) * (N : ℝ) ^ (-3 : ℝ) := mul_le_mul_of_nonneg_right
              (by exact_mod_cast h2d5_le) (Real.rpow_pos_of_pos hN_pos _).le
        _ = (N : ℝ) ^ (-2 : ℝ) := hN_pow_neg2
        _ ≤ 4 * (N : ℝ) ^ (-1 : ℝ) := hneg2_le
    rw [measureReal_compl_eq_one_sub] at hcompl_diam
    linarith

/-- Sharp upper diameter asymptotic (upper bound): for every $d \ge 1$, $\beta > 0$, and
$\varepsilon > 0$,
$\lim_{N \to \infty} \mathbb{P}(D_N \le (1 + \varepsilon) d \log N / \log \log N) = 1$. -/
theorem main_theorem_upper {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun N : ℕ ↦ (lrpMeasure d N β hβ).real
        {ω | ((lrpGraph ω).diam : ℝ) ≤
          (1 + ε) * (d : ℝ) * Real.log N / Real.log (Real.log N)})
      atTop (nhds 1) := by
  let ε' : ℝ := min (ε / 2) (1 / 4)
  have hε'_pos : 0 < ε' := lt_min (by positivity) (by norm_num)
  have hε'_eq : min ε' (1 / 4) = ε' := min_eq_left (min_le_right _ _)
  have hε'_le_half : ε' ≤ ε / 2 := min_le_left _ _
  obtain ⟨R, N₁, _, hrate⟩ := stopping_time_and_diam_upper_rate hd hβ hε'_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hev_const : ∀ᶠ N : ℕ in atTop,
      (2 * (R : ℝ) + 1) ≤ (ε / 2) * (d : ℝ) * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) :=
    (Tendsto.const_mul_atTop (mul_pos (by positivity) hd_pos)
      tendsto_log_div_log_log_atTop).eventually_ge_atTop (2 * (R : ℝ) + 1)
  have hlo : ∀ᶠ N : ℕ in atTop,
      1 - 4 * (N : ℝ) ^ (-1 : ℝ) ≤
        (lrpMeasure d N β hβ).real
          {ω | ((lrpGraph ω).diam : ℝ) ≤
            (1 + ε) * (d : ℝ) * Real.log N / Real.log (Real.log N)} := by
    filter_upwards [eventually_ge_atTop N₁, eventually_ge_atTop 3,
      tendsto_log_log_atTop.eventually_gt_atTop 0, hev_const] with N hN hN3 hloglog_pos hR_bound
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    let α : ℝ := 1 / 2 + ε' / 2
    let m : ℕ := Nat.floor (α * (d : ℝ) * Real.log N / Real.log (Real.log N))
    have hm_le : (m : ℝ) ≤ α * (d : ℝ) * Real.log N / Real.log (Real.log N) :=
      Nat.floor_le (by dsimp only [α]; positivity)
    have hdiam_bound : (2 * (R : ℝ) + 2 * (m : ℝ) + 1) ≤
        (1 + ε) * (d : ℝ) * Real.log N / Real.log (Real.log N) := by
      have h2m' : 2 * (m : ℝ) ≤ (1 + ε / 2) * (d : ℝ) * Real.log N / Real.log (Real.log N) :=
        calc
          2 * (m : ℝ) ≤ 2 * (α * (d : ℝ) * Real.log N / Real.log (Real.log N)) := by gcongr
          _ = (1 + ε') * ((d : ℝ) * (Real.log N / Real.log (Real.log N))) := by
              dsimp only [α]; ring
          _ ≤ (1 + ε / 2) * ((d : ℝ) * (Real.log N / Real.log (Real.log N))) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = (1 + ε / 2) * (d : ℝ) * Real.log N / Real.log (Real.log N) := by ring
      have hR' : (2 * (R : ℝ) + 1) ≤ (ε / 2) * (d : ℝ) * Real.log N / Real.log (Real.log N) :=
        hR_bound.trans_eq (by ring)
      calc
        2 * (R : ℝ) + 2 * (m : ℝ) + 1 = (2 * (R : ℝ) + 1) + 2 * (m : ℝ) := by ring
        _ ≤ (ε / 2) * (d : ℝ) * Real.log N / Real.log (Real.log N) +
              (1 + ε / 2) * (d : ℝ) * Real.log N / Real.log (Real.log N) := add_le_add hR' h2m'
        _ = (1 + ε) * (d : ℝ) * Real.log N / Real.log (Real.log N) := by ring
    have hrate_N' : 1 - 4 * (N : ℝ) ^ (-1 : ℝ) ≤
        (lrpMeasure d N β hβ).real {ω | (lrpGraph ω).diam ≤ 2 * R + 2 * m + 1} := by
      simpa only [hε'_eq] using (hrate N hN).2
    exact hrate_N'.trans (measureReal_mono fun _ hω ↦
      (show ((lrpGraph _).diam : ℝ) ≤ 2 * (R : ℝ) + 2 * (m : ℝ) + 1 from
        by exact_mod_cast hω).trans hdiam_bound)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_one_sub_const_mul_rpow_neg_one 4) tendsto_const_nhds hlo
    (Eventually.of_forall fun _ ↦ measureReal_le_one hβ _)

/-- Matching lower diameter asymptotic (lower bound): for every $d \ge 1$, $\beta > 0$, and
$\varepsilon > 0$,
$\lim_{N \to \infty} \mathbb{P}(D_N \ge (1 - \varepsilon) d \log N / \log \log N) = 1$. -/
theorem main_theorem_lower {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun N : ℕ ↦ (lrpMeasure d N β hβ).real
        {ω | (1 - ε) * (d : ℝ) * Real.log N / Real.log (Real.log N) ≤
          ((lrpGraph ω).diam : ℝ)})
      atTop (nhds 1) := by
  by_cases hε1 : 1 ≤ ε
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 3,
      tendsto_log_log_atTop.eventually_gt_atTop 0] with N hN hloglog_pos
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hle0 : (1 - ε) * (d : ℝ) * Real.log N / Real.log (Real.log N) ≤ 0 := by
      have h1 := mul_nonpos_of_nonpos_of_nonneg (by linarith : 1 - ε ≤ 0)
        (by positivity : 0 ≤ (d : ℝ) * (Real.log N / Real.log (Real.log N)))
      linarith [show (1 - ε) * ((d : ℝ) * (Real.log N / Real.log (Real.log N))) =
        (1 - ε) * (d : ℝ) * Real.log N / Real.log (Real.log N) by ring]
    rw [show {ω : LRPConfig d N |
        (1 - ε) * (d : ℝ) * Real.log N / Real.log (Real.log N) ≤ ((lrpGraph ω).diam : ℝ)} =
        Set.univ from Set.ext fun _ ↦ by simp [hle0.trans (Nat.cast_nonneg _)], probReal_univ]
  · have hε_lt1 : ε < 1 := lt_of_not_ge hε1
    let α : ℝ := 1 - ε / 2
    obtain ⟨C, _, hconc⟩ := concentration_2_expansion_upper hd hβ
    obtain ⟨c₂, hc₂_pos, hK⟩ := hconc α (by dsimp only [α]; linarith) (by dsimp only [α]; linarith)
    obtain ⟨N₁, hN₁, hbound⟩ := hK 1
    have hev_C : ∀ᶠ N : ℕ in atTop, α * (1 + C / Real.log (Real.log (N : ℝ))) ≤ 1 - ε / 4 :=
      (((tendsto_const_nhds (x := α)).mul ((tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := C)).div_atTop tendsto_log_log_atTop)))).eventually_le_const
        (by dsimp only [α]; linarith)
    have hlo : ∀ᶠ N : ℕ in atTop,
        1 - 2 * (N : ℝ) ^ (-c₂) ≤
          (lrpMeasure d N β hβ).real
            {ω | (1 - ε) * (d : ℝ) * Real.log N / Real.log (Real.log N) ≤
              ((lrpGraph ω).diam : ℝ)} := by
      filter_upwards [eventually_ge_atTop N₁, hev_C,
        tendsto_log_log_atTop.eventually_gt_atTop 1] with N hN hαC hloglog_gt1
      have hN3 : 3 ≤ N := hN₁.trans hN
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have hloglog_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
      let U₀ : Finset (BoxVertex d N) := {fun _ ↦ 0}
      let m : ℕ := Nat.floor (α * (d : ℝ) * Real.log N / Real.log (Real.log N))
      have hconc_N := hbound N hN U₀ (Finset.singleton_nonempty _) (by simp [U₀])
      have hU_card_real : (U₀.card : ℝ) = 1 := by simp [U₀]
      rw [hU_card_real, mul_one, mul_one] at hconc_N
      have hrpow_lt_card :
          (N : ℝ) ^ (α * (d : ℝ) * (1 + C / Real.log (Real.log (N : ℝ)))) <
            ((Fintype.card (BoxVertex d N) : ℕ) : ℝ) := by
        have h1 : (N : ℝ) ^ (α * (d : ℝ) * (1 + C / Real.log (Real.log (N : ℝ)))) ≤
            (N : ℝ) ^ ((1 - ε / 4) * (d : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N))
          rw [show α * (d : ℝ) * (1 + C / Real.log (Real.log (N : ℝ))) =
            α * (1 + C / Real.log (Real.log (N : ℝ))) * (d : ℝ) by ring]
          exact mul_le_mul_of_nonneg_right hαC (Nat.cast_nonneg d)
        have h2 : (N : ℝ) ^ ((1 - ε / 4) * (d : ℝ)) < (N : ℝ) ^ (d : ℝ) := by
          apply Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < N))
          have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd; nlinarith
        have h3 : (N : ℝ) ^ (d : ℝ) < ((N + 1 : ℕ) ^ d : ℝ) := by
          rw [Real.rpow_natCast]; push_cast
          exact pow_lt_pow_left₀ (by linarith) hN_pos.le (by omega)
        rw [card_boxVertex]; exact h1.trans_lt (h2.trans (by exact_mod_cast h3))
      have hm_lower :
          (1 - ε) * (d : ℝ) * Real.log N / Real.log (Real.log (N : ℝ)) < (m : ℝ) + 1 :=
        (calc
          (1 - ε) * (d : ℝ) * Real.log N / Real.log (Real.log (N : ℝ))
            = (1 - ε) * ((d : ℝ) * (Real.log N / Real.log (Real.log (N : ℝ)))) := by ring
          _ ≤ α * ((d : ℝ) * (Real.log N / Real.log (Real.log (N : ℝ)))) :=
              mul_le_mul_of_nonneg_right (by dsimp only [α]; linarith) (by positivity)
          _ = α * (d : ℝ) * Real.log N / Real.log (Real.log (N : ℝ)) := by ring).trans_lt
          (Nat.lt_floor_add_one _)
      have hconc_ae :
          (lrpMeasure d N β hβ).real
              {ω | ((graphExpansion ω m U₀).card : ℝ) ≤
                (N : ℝ) ^ (α * (d : ℝ) * (1 + C / Real.log (Real.log (N : ℝ))))} ≤
            (lrpMeasure d N β hβ).real
              {ω | (1 - ε) * (d : ℝ) * Real.log N / Real.log (Real.log N) ≤
                ((lrpGraph ω).diam : ℝ)} := by
        refine measureReal_mono_ae ?_
        filter_upwards [ae_hasAllNearestNeighbors d N β hβ] with ω hnn hcard_le
        have hcard_lt : (graphExpansion ω m U₀).card < Fintype.card (BoxVertex d N) :=
          by exact_mod_cast hcard_le.trans_lt hrpow_lt_card
        have hnot_univ : graphExpansion ω m U₀ ≠ Finset.univ := fun huniv ↦ by
          rw [huniv, Finset.card_univ] at hcard_lt; exact lt_irrefl _ hcard_lt
        obtain ⟨y, hy⟩ : ∃ y : BoxVertex d N, y ∉ graphExpansion ω m U₀ := by
          by_contra! hall; exact hnot_univ (Finset.eq_univ_iff_forall.mpr hall)
        have hed_gt : (m : ℕ∞) < (lrpGraph ω).edist (fun _ ↦ 0) y := by
          by_contra! hle
          exact hy (mem_graphExpansion.mpr ⟨fun _ ↦ 0, Finset.mem_singleton_self _, hle⟩)
        have hed_le_diam : (lrpGraph ω).edist (fun _ ↦ 0) y ≤ ((lrpGraph ω).diam : ℕ∞) := by
          rw [SimpleGraph.natCast_diam_eq_ediam_iff.mpr hnn.ediam_ne_top]
          exact SimpleGraph.edist_le_ediam
        exact hm_lower.le.trans (by exact_mod_cast (Nat.cast_lt.mp (hed_gt.trans_le hed_le_diam)))
      exact hconc_N.trans hconc_ae
    have hlim_lo : Tendsto (fun N : ℕ ↦ 1 - 2 * (N : ℝ) ^ (-c₂)) atTop (nhds 1) := by
      have hr : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-c₂)) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop hc₂_pos).comp tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (2 : ℝ))).mul hr)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds hlo
      (Eventually.of_forall fun _ ↦ measureReal_le_one hβ _)

/-- Main sharp diameter asymptotic: for $d \ge 1$ and $\beta > 0$,
$\mathbb{P}(D_N \le (1 + \varepsilon) d \log N / \log \log N) \to 1$ for every $\varepsilon > 0$,
and $D_N (\log \log N / \log N) \to d$ in probability as $N \to \infty$. -/
theorem main_theorem {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) :
    (∀ ε > 0, Tendsto
      (fun N : ℕ ↦ (lrpMeasure d N β hβ).real
        {ω | ((lrpGraph ω).diam : ℝ) ≤
          (1 + ε) * (d : ℝ) * Real.log N / Real.log (Real.log N)})
      atTop (nhds 1)) ∧
    (∀ ε > 0, Tendsto
      (fun N : ℕ ↦ (lrpMeasure d N β hβ).real
        {ω | ε ≤ |((lrpGraph ω).diam : ℝ) * (Real.log (Real.log N) / Real.log N) - (d : ℝ)|})
      atTop (nhds 0)) := by
  refine ⟨fun ε hε ↦ main_theorem_upper hd hβ hε, fun ε hε ↦ ?_⟩
  let δ : ℝ := ε / (2 * (d : ℝ))
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hδ_pos : 0 < δ := by positivity
  have hup := main_theorem_upper hd hβ hδ_pos
  have hlo := main_theorem_lower hd hβ hδ_pos
  have hhi : ∀ᶠ N : ℕ in atTop,
      (lrpMeasure d N β hβ).real
          {ω | ε ≤ |((lrpGraph ω).diam : ℝ) * (Real.log (Real.log N) / Real.log N) - (d : ℝ)|} ≤
        (1 - (lrpMeasure d N β hβ).real
          {ω | (1 - δ) * (d : ℝ) * Real.log N / Real.log (Real.log N) ≤
            ((lrpGraph ω).diam : ℝ)}) +
        (1 - (lrpMeasure d N β hβ).real
          {ω | ((lrpGraph ω).diam : ℝ) ≤
            (1 + δ) * (d : ℝ) * Real.log N / Real.log (Real.log N)}) := by
    filter_upwards [eventually_ge_atTop 3,
      tendsto_log_log_atTop.eventually_gt_atTop 0] with N hN3 hloglog_pos
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    set P := lrpMeasure d N β hβ
    let A : Set (LRPConfig d N) :=
      {ω | (1 - δ) * (d : ℝ) * Real.log N / Real.log (Real.log N) ≤ ((lrpGraph ω).diam : ℝ)}
    let B : Set (LRPConfig d N) :=
      {ω | ((lrpGraph ω).diam : ℝ) ≤ (1 + δ) * (d : ℝ) * Real.log N / Real.log (Real.log N)}
    have hsub : {ω : LRPConfig d N |
        ε ≤ |((lrpGraph ω).diam : ℝ) * (Real.log (Real.log N) / Real.log N) - (d : ℝ)|} ⊆
        Aᶜ ∪ Bᶜ := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
      obtain ⟨hA, hB⟩ := hnot
      change (1 - δ) * (d : ℝ) * Real.log N / Real.log (Real.log N) ≤ ((lrpGraph ω).diam : ℝ)
        at hA
      change ((lrpGraph ω).diam : ℝ) ≤ (1 + δ) * (d : ℝ) * Real.log N / Real.log (Real.log N)
        at hB
      have hfac_pos : 0 < Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) :=
        div_pos hloglog_pos hlog_pos
      have hm_lo := mul_le_mul_of_nonneg_right hA hfac_pos.le
      have hm_hi := mul_le_mul_of_nonneg_right hB hfac_pos.le
      rw [show ((1 - δ) * (d : ℝ) * Real.log N / Real.log (Real.log N)) *
        (Real.log (Real.log N) / Real.log N) = (d : ℝ) - δ * (d : ℝ) by
          field_simp [hlog_pos.ne', hloglog_pos.ne']] at hm_lo
      rw [show ((1 + δ) * (d : ℝ) * Real.log N / Real.log (Real.log N)) *
        (Real.log (Real.log N) / Real.log N) = (d : ℝ) + δ * (d : ℝ) by
          field_simp [hlog_pos.ne', hloglog_pos.ne']] at hm_hi
      have hδd : δ * (d : ℝ) = ε / 2 := by dsimp only [δ]; field_simp [hd_pos.ne']
      have habs : |((lrpGraph ω).diam : ℝ) * (Real.log (Real.log N) / Real.log N) - (d : ℝ)| ≤
          ε / 2 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      change ε ≤ |((lrpGraph ω).diam : ℝ) * (Real.log (Real.log N) / Real.log N) - (d : ℝ)| at hω
      linarith
    have hmono := (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le Aᶜ Bᶜ)
    rw [measureReal_compl_eq_one_sub, measureReal_compl_eq_one_sub] at hmono
    exact hmono
  have hlim_hi :
      Tendsto (fun N : ℕ ↦
        (1 - (lrpMeasure d N β hβ).real
          {ω | (1 - δ) * (d : ℝ) * Real.log N / Real.log (Real.log N) ≤
            ((lrpGraph ω).diam : ℝ)}) +
        (1 - (lrpMeasure d N β hβ).real
          {ω | ((lrpGraph ω).diam : ℝ) ≤
            (1 + δ) * (d : ℝ) * Real.log N / Real.log (Real.log N)}))
      atTop (nhds 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hlo).add
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hup)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim_hi (Eventually.of_forall fun _ ↦ measureReal_nonneg) hhi

/-- Coppersmith–Gamarnik–Sviridenko box-diameter scaling: there exist constants $C_1, C_2 > 0$
(depending on $d, \beta$) such that
$\mathbb{P}(C_1 \log N / \log \log N \le D_N \le C_2 \log N / \log \log N) \to 1$ as
$N \to \infty$. -/
theorem prop_1 {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      Tendsto
        (fun N : ℕ ↦ (lrpMeasure d N β hβ).real
          {ω | C₁ * Real.log N / Real.log (Real.log N) ≤ ((lrpGraph ω).diam : ℝ) ∧
            ((lrpGraph ω).diam : ℝ) ≤ C₂ * Real.log N / Real.log (Real.log N)})
        atTop (nhds 1) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  refine ⟨(1 / 2 : ℝ) * d, (3 / 2 : ℝ) * d, by positivity, by positivity, ?_⟩
  have hlo' : Tendsto (fun N : ℕ ↦ (lrpMeasure d N β hβ).real
      {ω | ((1 / 2 : ℝ) * d) * Real.log N / Real.log (Real.log N) ≤ ((lrpGraph ω).diam : ℝ)})
      atTop (nhds 1) := by
    simpa only [show (1 - (1 / 2 : ℝ)) * (d : ℝ) = (1 / 2 : ℝ) * d by ring] using
      main_theorem_lower hd hβ (ε := 1 / 2) (by norm_num)
  have hup' : Tendsto (fun N : ℕ ↦ (lrpMeasure d N β hβ).real
      {ω | ((lrpGraph ω).diam : ℝ) ≤ ((3 / 2 : ℝ) * d) * Real.log N / Real.log (Real.log N)})
      atTop (nhds 1) := by
    simpa only [show (1 + (1 / 2 : ℝ)) * (d : ℝ) = (3 / 2 : ℝ) * d by ring] using
      main_theorem_upper hd hβ (ε := 1 / 2) (by norm_num)
  have hbound : ∀ N : ℕ,
      (lrpMeasure d N β hβ).real
          {ω | ((1 / 2 : ℝ) * d) * Real.log N / Real.log (Real.log N) ≤
            ((lrpGraph ω).diam : ℝ)} +
        (lrpMeasure d N β hβ).real
          {ω | ((lrpGraph ω).diam : ℝ) ≤
            ((3 / 2 : ℝ) * d) * Real.log N / Real.log (Real.log N)} - 1 ≤
      (lrpMeasure d N β hβ).real
        {ω | ((1 / 2 : ℝ) * d) * Real.log N / Real.log (Real.log N) ≤ ((lrpGraph ω).diam : ℝ) ∧
          ((lrpGraph ω).diam : ℝ) ≤ ((3 / 2 : ℝ) * d) * Real.log N / Real.log (Real.log N)} := by
    intro N
    set P := lrpMeasure d N β hβ
    let A : Set (LRPConfig d N) :=
      {ω | ((1 / 2 : ℝ) * d) * Real.log N / Real.log (Real.log N) ≤ ((lrpGraph ω).diam : ℝ)}
    let B : Set (LRPConfig d N) :=
      {ω | ((lrpGraph ω).diam : ℝ) ≤ ((3 / 2 : ℝ) * d) * Real.log N / Real.log (Real.log N)}
    have hcompl_sub : (A ∩ B)ᶜ ⊆ Aᶜ ∪ Bᶜ := fun _ hω ↦ by
      simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union, not_and_or] at hω ⊢; exact hω
    have hcompl_le := (measureReal_mono hcompl_sub (measure_ne_top P _)).trans
      (measureReal_union_le Aᶜ Bᶜ)
    rw [measureReal_compl_eq_one_sub, measureReal_compl_eq_one_sub,
      measureReal_compl_eq_one_sub] at hcompl_le
    change P.real A + P.real B - 1 ≤ P.real (A ∩ B); linarith
  have hlim_lo := (hlo'.add hup').sub (tendsto_const_nhds (x := (1 : ℝ)))
  rw [show (1 : ℝ) + 1 - 1 = 1 by norm_num] at hlim_lo
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds
    (Eventually.of_forall hbound) (Eventually.of_forall fun _ ↦ measureReal_le_one hβ _)

/-- Equivalent graph-ball covering dichotomy: there exist constants $C_1, C_2 > 0$ such that for
any radius sequence $m(N) \ge C_2 \log N / \log \log N$, every graph ball $B_{m(N)}(x)$ covers
$[N]^d$ with probability tending to $1$, whereas for any $m(N) \le C_1 \log N / \log \log N$, the
probability that any graph ball $B_{m(N)}(x)$ covers $[N]^d$ tends to $0$. -/
theorem prop_1_ball_dichotomy {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      (∀ m : ℕ → ℕ,
        (∀ᶠ N : ℕ in atTop, C₂ * Real.log N / Real.log (Real.log N) ≤ (m N : ℝ)) →
        Tendsto (fun N : ℕ ↦ (lrpMeasure d N β hβ).real
          {ω | ∀ x : BoxVertex d N, graphExpansion ω (m N) {x} = Finset.univ})
          atTop (nhds 1)) ∧
      (∀ m : ℕ → ℕ,
        (∀ᶠ N : ℕ in atTop, (m N : ℝ) ≤ C₁ * Real.log N / Real.log (Real.log N)) →
        Tendsto (fun N : ℕ ↦ (lrpMeasure d N β hβ).real
          {ω | ∃ x : BoxVertex d N, graphExpansion ω (m N) {x} = Finset.univ})
          atTop (nhds 0)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  refine ⟨(1 / 4 : ℝ) * d, (2 : ℝ) * d, by positivity, by positivity, fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · have hup' : Tendsto (fun N : ℕ ↦ (lrpMeasure d N β hβ).real
        {ω | ((lrpGraph ω).diam : ℝ) ≤ (2 : ℝ) * d * Real.log N / Real.log (Real.log N)})
        atTop (nhds 1) := by
      simpa only [show (1 + (1 : ℝ)) * (d : ℝ) = (2 : ℝ) * d by ring] using
        main_theorem_upper hd hβ (ε := 1) (by norm_num)
    have hlo : ∀ᶠ N : ℕ in atTop,
        (lrpMeasure d N β hβ).real
          {ω | ((lrpGraph ω).diam : ℝ) ≤ (2 : ℝ) * d * Real.log N / Real.log (Real.log N)} ≤
        (lrpMeasure d N β hβ).real
          {ω | ∀ x : BoxVertex d N, graphExpansion ω (m N) {x} = Finset.univ} := by
      filter_upwards [hm] with N hNm
      refine measureReal_mono_ae ?_
      filter_upwards [ae_hasAllNearestNeighbors d N β hβ] with ω hnn hdiam x
      ext y
      simp only [Finset.mem_univ, iff_true, mem_graphExpansion, Finset.mem_singleton,
        exists_eq_left]
      have hed_le : (lrpGraph ω).edist x y ≤ ((lrpGraph ω).diam : ℕ∞) := by
        rw [SimpleGraph.natCast_diam_eq_ediam_iff.mpr hnn.ediam_ne_top]
        exact SimpleGraph.edist_le_ediam
      exact hed_le.trans (Nat.cast_le.mpr (by exact_mod_cast hdiam.trans hNm))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hup' tendsto_const_nhds hlo
      (Eventually.of_forall fun _ ↦ measureReal_le_one hβ _)
  · have hlo' : Tendsto (fun N : ℕ ↦ 1 - (lrpMeasure d N β hβ).real
        {ω | (3 / 4 : ℝ) * d * Real.log N / Real.log (Real.log N) ≤ ((lrpGraph ω).diam : ℝ)})
        atTop (nhds 0) := by
      have h1 : Tendsto (fun N : ℕ ↦ (lrpMeasure d N β hβ).real
          {ω | (3 / 4 : ℝ) * d * Real.log N / Real.log (Real.log N) ≤ ((lrpGraph ω).diam : ℝ)})
          atTop (nhds 1) := by
        simpa only [show (1 - (1 / 4 : ℝ)) * (d : ℝ) = (3 / 4 : ℝ) * d by ring] using
          main_theorem_lower hd hβ (ε := 1 / 4) (by norm_num)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    have hhi : ∀ᶠ N : ℕ in atTop,
        (lrpMeasure d N β hβ).real
          {ω | ∃ x : BoxVertex d N, graphExpansion ω (m N) {x} = Finset.univ} ≤
        1 - (lrpMeasure d N β hβ).real
          {ω | (3 / 4 : ℝ) * d * Real.log N / Real.log (Real.log N) ≤
            ((lrpGraph ω).diam : ℝ)} := by
      filter_upwards [eventually_ge_atTop 3, tendsto_log_log_atTop.eventually_gt_atTop 0, hm]
        with N hN3 hloglog_pos hNm
      have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      let A : Set (LRPConfig d N) :=
        {ω | (3 / 4 : ℝ) * d * Real.log N / Real.log (Real.log N) ≤ ((lrpGraph ω).diam : ℝ)}
      have hsub :
          {ω : LRPConfig d N | ∃ x : BoxVertex d N, graphExpansion ω (m N) {x} = Finset.univ} ⊆
            Aᶜ := by
        rintro ω ⟨x, hx⟩ hA
        have hediam : (lrpGraph ω).ediam ≤ ((2 * m N : ℕ) : ℕ∞) := by
          refine SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_
          obtain ⟨y₁, hy₁, hu⟩ := mem_graphExpansion.mp (hx ▸ Finset.mem_univ u)
          obtain ⟨y₂, hy₂, hv⟩ := mem_graphExpansion.mp (hx ▸ Finset.mem_univ v)
          rw [Finset.mem_singleton.mp hy₁] at hu
          rw [Finset.mem_singleton.mp hy₂] at hv
          calc
            (lrpGraph ω).edist u v
              ≤ (lrpGraph ω).edist u x + (lrpGraph ω).edist x v := SimpleGraph.edist_triangle
            _ ≤ (m N : ℕ∞) + (m N : ℕ∞) := add_le_add (by rwa [SimpleGraph.edist_comm]) hv
            _ = ((2 * m N : ℕ) : ℕ∞) := by push_cast; ring
        have hdiam_real : ((lrpGraph ω).diam : ℝ) ≤
            (1 / 2 : ℝ) * d * Real.log N / Real.log (Real.log N) := by
          calc
            ((lrpGraph ω).diam : ℝ) ≤ 2 * (m N : ℝ) :=
                by exact_mod_cast ENat.toNat_le_of_le_natCast hediam
            _ ≤ 2 * ((1 / 4 : ℝ) * d * Real.log N / Real.log (Real.log N)) := by gcongr
            _ = (1 / 2 : ℝ) * d * Real.log N / Real.log (Real.log N) := by ring
        have hlt_log : 0 < (d : ℝ) * Real.log N / Real.log (Real.log N) := by positivity
        change (3 / 4 : ℝ) * d * Real.log N / Real.log (Real.log N) ≤ ((lrpGraph ω).diam : ℝ)
          at hA
        have hgap : (1 / 4 : ℝ) * ((d : ℝ) * Real.log N / Real.log (Real.log N)) ≤ 0 := by
          linarith [show (3 / 4 : ℝ) * d * Real.log N / Real.log (Real.log N) -
            (1 / 2 : ℝ) * d * Real.log N / Real.log (Real.log N) =
            (1 / 4 : ℝ) * ((d : ℝ) * Real.log N / Real.log (Real.log N)) by ring]
        linarith
      exact (measureReal_mono hsub).trans_eq (measureReal_compl_eq_one_sub hβ A)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hlo' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hhi

/-- Pointwise fixed-center form of the graph-ball covering dichotomy: for any sequence of
basepoints `x N : BoxVertex d N`, $\mathbb{P}(B_{m(N)}(x_N) = [N]^d)$ tends to $1$ when
$m(N) \ge C_2 \log N / \log \log N$ and to $0$ when $m(N) \le C_1 \log N / \log \log N$. -/
theorem prop_1_ball_dichotomy_at {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      (∀ (x : ∀ N, BoxVertex d N) (m : ℕ → ℕ),
        (∀ᶠ N : ℕ in atTop, C₂ * Real.log N / Real.log (Real.log N) ≤ (m N : ℝ)) →
        Tendsto (fun N : ℕ ↦ (lrpMeasure d N β hβ).real
          {ω | graphExpansion ω (m N) {x N} = Finset.univ})
          atTop (nhds 1)) ∧
      (∀ (x : ∀ N, BoxVertex d N) (m : ℕ → ℕ),
        (∀ᶠ N : ℕ in atTop, (m N : ℝ) ≤ C₁ * Real.log N / Real.log (Real.log N)) →
        Tendsto (fun N : ℕ ↦ (lrpMeasure d N β hβ).real
          {ω | graphExpansion ω (m N) {x N} = Finset.univ})
          atTop (nhds 0)) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, h1, h0⟩ := prop_1_ball_dichotomy hd hβ
  refine ⟨C₁, C₂, hC₁, hC₂, fun x m hm ↦ ?_, fun x m hm ↦ ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (h1 m hm) tendsto_const_nhds
      (Eventually.of_forall fun N ↦ measureReal_mono fun _ hω ↦ hω (x N))
      (Eventually.of_forall fun _ ↦ measureReal_le_one hβ _)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h0 m hm)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun N ↦ measureReal_mono fun _ hω ↦ ⟨x N, hω⟩)

end MainTheorems

end Papers.arxiv_2211_16500

