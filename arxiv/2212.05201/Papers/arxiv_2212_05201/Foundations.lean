module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzin Ahmadi, Tinglong Dai, Kimia Ghobadi,
   "You Are What You Eat: A Preference-Aware Inverse Optimization Approach", arXiv:2212.05201,
   https://arxiv.org/abs/2212.05201. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
public import PaperLib.Statistics.Clustering.GeneralizedVoronoi

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact

/-!
# Foundations of Preference-Aware Inverse Optimization (`FO`, `IO`, and `MLIO`)

Formalization under standard Lean axioms of Sections 3.1 and 3.2 of Ahmadi, Dai, and Ghobadi
("You Are What You Eat: A Preference-Aware Inverse Optimization Approach", `arXiv:2212.05201`):
polyhedral forward linear optimization (`FO`), simplex-normalized inverse learning (`IO`),
polyhedral boundary optimality (`\Omega^{opt}`), attainment of `IO` and `MLIO` optima under
continuous nonnegative coercive cluster losses, and the machine learning and inverse optimization
(`MLIO`) model with feasibility and full-partition-coverage theorems.

## Main declarations

- **Forward optimization & boundary (`\label{FO_i}`)**: `polyhedronOmega`,
  `IsForwardMaxOptimal`, `IsForwardMinOptimal`, `omegaOptSet`,
  `omegaOptSet_polyhedronOmega_eq_frontier`.
- **Inverse learning (`\label{IO_i}`)**: `clusterLoss`, `indexedClusterLoss`,
  `IsIndexedIOFeasible`, `IsIndexedIOOptimal`, `IsIOFeasible`, `IsIOOptimal`,
  `exists_isIndexedIOFeasible_of_nonempty_ne_univ`,
  `exists_isIndexedIOOptimal_of_nonempty_ne_univ`, `exists_isIOOptimal_of_nonempty_ne_univ`.
- **MLIO model & feasibility (`\label{MLIO}`)**: `mlioObj`, `indexedMlioObj`,
  `IsIndexedMLIOFeasible`, `IsIndexedMLIOOptimal`, `IsMLIOFeasible`, `IsMLIOOptimal`,
  `IsMLIOMaxFeasible`, `IsMLIOMaxOptimal`, `exists_isMLIOFeasible`,
  `exists_isMLIOFeasible_of_partition`, `mlioProjectedPartitions_eq_allPartitions`,
  `exists_isMLIOOptimal_of_nonempty`.

## Source correspondence

Correspondence with `main.tex`:
- `\label{FO_i}` (lines 391–401): `polyhedronOmega`, `IsForwardMaxOptimal`,
  `IsForwardMinOptimal`, `omegaOptSet`, `omegaOptSet_polyhedronOmega_eq_frontier`.
- `\label{IO_i}` (lines 403–422): `clusterLoss`, `indexedClusterLoss`, `IsIndexedIOFeasible`,
  `IsIndexedIOOptimal`, `IsIOFeasible`, `IsIOOptimal`, `IsIndexedIOFeasible.isForwardMinOptimal`,
  `exists_isIndexedIOFeasible_of_nonempty_ne_univ`,
  `exists_isIndexedIOOptimal_of_nonempty_ne_univ`.
- `\label{MLIO}` (lines 428–442): `mlioObj`, `indexedMlioObj`, `IsIndexedMLIOFeasible`,
  `IsIndexedMLIOOptimal`, `IsMLIOFeasible`, `IsMLIOOptimal`, `IsMLIOMaxFeasible`,
  `IsMLIOMaxOptimal`.
- `\label{Prop:MLIO_feasibility}` (lines 444–446, 932–934): `exists_isIndexedMLIOFeasible`,
  `exists_isMLIOFeasible`, `exists_isMLIOMaxFeasible`.
- `\label{Prop:MLIO_feasibility_all_partitions}` (lines 450–454, 936–939): `allPartitions`,
  `mlioProjectedPartitions`, `exists_isIndexedMLIOFeasible_of_partition`,
  `exists_isMLIOFeasible_of_partition`, `mlioProjectedPartitions_eq_allPartitions`.
- Reductions (`\Omega = \mathbb{R}^n` and `L = 1`, lines 440, 457–458):
  `isMLIOFeasible_univ_iff`, `isMLIOOptimal_univ_iff`, `isMLIOFeasible_fin_one_iff`,
  `isMLIOOptimal_fin_one_iff`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2212_05201

/-! ### Section 1: Forward Linear Optimization and Polyhedral Boundary -/

section ForwardOptimization

variable {m n : Type*} [Fintype n]

/-- Polyhedral feasible set $\Omega = \{x \in \mathbb{R}^n : A x \ge b\}$. -/
def polyhedronOmega (A : Matrix m n ℝ) (b : m → ℝ) : Set (n → ℝ) :=
  {x | ∀ i, b i ≤ (A *ᵥ x) i}

lemma polyhedronOmega_def (A : Matrix m n ℝ) (b : m → ℝ) :
    polyhedronOmega A b = {x | ∀ i, b i ≤ (A *ᵥ x) i} := rfl

@[simp, grind =]
lemma mem_polyhedronOmega_iff (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    x ∈ polyhedronOmega A b ↔ ∀ i, b i ≤ (A *ᵥ x) i := Iff.rfl

/-- Bridge identifying `polyhedronOmega A b` with
`LinearProgramming.IsUnrestrictedIneqPrimalFeasible`. -/
lemma mem_polyhedronOmega_iff_isUnrestrictedIneqPrimalFeasible (A : Matrix m n ℝ) (b : m → ℝ)
    (x : n → ℝ) :
    x ∈ polyhedronOmega A b ↔ LinearProgramming.IsUnrestrictedIneqPrimalFeasible A b x := Iff.rfl

/-- Every polyhedral feasible set `polyhedronOmega A b` is convex. -/
theorem convex_polyhedronOmega (A : Matrix m n ℝ) (b : m → ℝ) :
    Convex ℝ (polyhedronOmega A b) := by
  intro x hx y hy u v hu hv huv i
  have hmul : A *ᵥ (u • x + v • y) = u • (A *ᵥ x) + v • (A *ᵥ y) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  rw [hmul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have hle : u * b i + v * b i ≤ u * (A *ᵥ x) i + v * (A *ᵥ y) i :=
    add_le_add (mul_le_mul_of_nonneg_left (hx i) hu) (mul_le_mul_of_nonneg_left (hy i) hv)
  calc
    b i = (u + v) * b i := by rw [huv, one_mul]
    _ = u * b i + v * b i := add_mul u v (b i)
    _ ≤ u * (A *ᵥ x) i + v * (A *ᵥ y) i := hle

/-- Every polyhedral feasible set `polyhedronOmega A b` is closed in `n → ℝ`. -/
theorem isClosed_polyhedronOmega (A : Matrix m n ℝ) (b : m → ℝ) :
    IsClosed (polyhedronOmega A b) := by
  have hEq : polyhedronOmega A b = ⋂ i : m, {x : n → ℝ | b i ≤ (A *ᵥ x) i} := by
    ext x; simp
  rw [hEq]
  refine isClosed_iInter fun i ↦ isClosed_le continuous_const ?_
  change Continuous fun x : n → ℝ ↦ ∑ j : n, A i j * x j
  fun_prop

lemma polyhedronOmega_eq_univ_of_isEmpty [IsEmpty m] (A : Matrix m n ℝ) (b : m → ℝ) :
    polyhedronOmega A b = Set.univ := by ext x; simp

/-- Literal maximization optimality for `FO(c, \Omega)`: `x \in \Omega` and `c ⬝ᵥ x' \le c ⬝ᵥ x`
for all `x' \in \Omega`. -/
def IsForwardMaxOptimal (Ω : Set (n → ℝ)) (c x : n → ℝ) : Prop :=
  x ∈ Ω ∧ ∀ x' ∈ Ω, c ⬝ᵥ x' ≤ c ⬝ᵥ x

lemma isForwardMaxOptimal_def (Ω : Set (n → ℝ)) (c x : n → ℝ) :
    IsForwardMaxOptimal Ω c x = (x ∈ Ω ∧ ∀ x' ∈ Ω, c ⬝ᵥ x' ≤ c ⬝ᵥ x) := rfl

@[simp, grind =]
lemma isForwardMaxOptimal_iff (Ω : Set (n → ℝ)) (c x : n → ℝ) :
    IsForwardMaxOptimal Ω c x ↔ x ∈ Ω ∧ ∀ x' ∈ Ω, c ⬝ᵥ x' ≤ c ⬝ᵥ x := Iff.rfl

lemma IsForwardMaxOptimal.mem {Ω : Set (n → ℝ)} {c x : n → ℝ}
    (h : IsForwardMaxOptimal Ω c x) : x ∈ Ω := h.1

lemma IsForwardMaxOptimal.dotProduct_le {Ω : Set (n → ℝ)} {c x : n → ℝ}
    (h : IsForwardMaxOptimal Ω c x) {x' : n → ℝ} (hx' : x' ∈ Ω) : c ⬝ᵥ x' ≤ c ⬝ᵥ x := h.2 x' hx'

/-- Dual-consistent minimization optimality for `FO(c, \Omega)`: `x \in \Omega` and
`c ⬝ᵥ x \le c ⬝ᵥ x'` for all `x' \in \Omega`. -/
def IsForwardMinOptimal (Ω : Set (n → ℝ)) (c x : n → ℝ) : Prop :=
  x ∈ Ω ∧ ∀ x' ∈ Ω, c ⬝ᵥ x ≤ c ⬝ᵥ x'

lemma isForwardMinOptimal_def (Ω : Set (n → ℝ)) (c x : n → ℝ) :
    IsForwardMinOptimal Ω c x = (x ∈ Ω ∧ ∀ x' ∈ Ω, c ⬝ᵥ x ≤ c ⬝ᵥ x') := rfl

@[simp, grind =]
lemma isForwardMinOptimal_iff (Ω : Set (n → ℝ)) (c x : n → ℝ) :
    IsForwardMinOptimal Ω c x ↔ x ∈ Ω ∧ ∀ x' ∈ Ω, c ⬝ᵥ x ≤ c ⬝ᵥ x' := Iff.rfl

lemma IsForwardMinOptimal.mem {Ω : Set (n → ℝ)} {c x : n → ℝ}
    (h : IsForwardMinOptimal Ω c x) : x ∈ Ω := h.1

lemma IsForwardMinOptimal.le_dotProduct {Ω : Set (n → ℝ)} {c x : n → ℝ}
    (h : IsForwardMinOptimal Ω c x) {x' : n → ℝ} (hx' : x' ∈ Ω) : c ⬝ᵥ x ≤ c ⬝ᵥ x' := h.2 x' hx'

/-- Optimal solution set `\Omega^{opt}(c)` for minimization-form forward optimization. -/
def forwardMinOptSet (Ω : Set (n → ℝ)) (c : n → ℝ) : Set (n → ℝ) :=
  {x | IsForwardMinOptimal Ω c x}

/-- Optimal solution set `\Omega^{opt}(c)` for maximization-form forward optimization. -/
def forwardMaxOptSet (Ω : Set (n → ℝ)) (c : n → ℝ) : Set (n → ℝ) :=
  {x | IsForwardMaxOptimal Ω c x}

@[simp, grind =]
lemma mem_forwardMinOptSet_iff (Ω : Set (n → ℝ)) (c x : n → ℝ) :
    x ∈ forwardMinOptSet Ω c ↔ IsForwardMinOptimal Ω c x := Iff.rfl

@[simp, grind =]
lemma mem_forwardMaxOptSet_iff (Ω : Set (n → ℝ)) (c x : n → ℝ) :
    x ∈ forwardMaxOptSet Ω c ↔ IsForwardMaxOptimal Ω c x := Iff.rfl

/-- Forward minimization with cost `c` is equivalent to forward maximization with `-c`. -/
theorem isForwardMinOptimal_iff_isForwardMaxOptimal_neg (Ω : Set (n → ℝ)) (c x : n → ℝ) :
    IsForwardMinOptimal Ω c x ↔ IsForwardMaxOptimal Ω (-c) x := by
  simp [isForwardMinOptimal_iff, isForwardMaxOptimal_iff, neg_dotProduct]

/-- Forward maximization with cost `c` is equivalent to forward minimization with `-c`. -/
theorem isForwardMaxOptimal_iff_isForwardMinOptimal_neg (Ω : Set (n → ℝ)) (c x : n → ℝ) :
    IsForwardMaxOptimal Ω c x ↔ IsForwardMinOptimal Ω (-c) x := by
  simp [isForwardMinOptimal_iff, isForwardMaxOptimal_iff, neg_dotProduct]

/-- Bridge identifying `IsForwardMinOptimal (polyhedronOmega A b)` with
`LinearProgramming.IsUnrestrictedIneqPrimalOptimal`. -/
theorem isForwardMinOptimal_polyhedronOmega_iff (A : Matrix m n ℝ) (b : m → ℝ) (c x : n → ℝ) :
    IsForwardMinOptimal (polyhedronOmega A b) c x ↔
      LinearProgramming.IsUnrestrictedIneqPrimalOptimal A b c x := Iff.rfl

/-- Positive scaling `s • c` (`0 < s`) preserves `IsForwardMinOptimal`. -/
theorem isForwardMinOptimal_smul_iff {Ω : Set (n → ℝ)} {c x : n → ℝ} {s : ℝ} (hs : 0 < s) :
    IsForwardMinOptimal Ω (s • c) x ↔ IsForwardMinOptimal Ω c x := by
  simp only [isForwardMinOptimal_iff, smul_dotProduct, smul_eq_mul]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ mul_le_mul_iff_right₀ hs

/-- Positive scaling `s • c` (`0 < s`) preserves `IsForwardMaxOptimal`. -/
theorem isForwardMaxOptimal_smul_iff {Ω : Set (n → ℝ)} {c x : n → ℝ} {s : ℝ} (hs : 0 < s) :
    IsForwardMaxOptimal Ω (s • c) x ↔ IsForwardMaxOptimal Ω c x := by
  simp only [isForwardMaxOptimal_iff, smul_dotProduct, smul_eq_mul]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ mul_le_mul_iff_right₀ hs

/-- Every point of `Ω` is forward minimization-optimal for zero cost `0`. -/
theorem isForwardMinOptimal_zero_iff (Ω : Set (n → ℝ)) (x : n → ℝ) :
    IsForwardMinOptimal Ω 0 x ↔ x ∈ Ω := by simp

/-- Every point of `Ω` is forward maximization-optimal for zero cost `0`. -/
theorem isForwardMaxOptimal_zero_iff (Ω : Set (n → ℝ)) (x : n → ℝ) :
    IsForwardMaxOptimal Ω 0 x ↔ x ∈ Ω := by simp

/-- The boundary/optimal-locus set `\Omega^{opt}` consisting of points in `\Omega` optimal for
some nonzero cost vector `c ≠ 0`. -/
def omegaOptSet (Ω : Set (n → ℝ)) : Set (n → ℝ) :=
  {x ∈ Ω | ∃ c : n → ℝ, c ≠ 0 ∧ IsForwardMinOptimal Ω c x}

lemma omegaOptSet_def (Ω : Set (n → ℝ)) :
    omegaOptSet Ω = {x ∈ Ω | ∃ c : n → ℝ, c ≠ 0 ∧ IsForwardMinOptimal Ω c x} := rfl

@[simp, grind =]
lemma mem_omegaOptSet_iff (Ω : Set (n → ℝ)) (x : n → ℝ) :
    x ∈ omegaOptSet Ω ↔ x ∈ Ω ∧ ∃ c : n → ℝ, c ≠ 0 ∧ IsForwardMinOptimal Ω c x := Iff.rfl

/-- Membership in `omegaOptSet Ω` characterized via `IsForwardMaxOptimal` with `c ≠ 0`. -/
theorem mem_omegaOptSet_iff_exists_max (Ω : Set (n → ℝ)) (x : n → ℝ) :
    x ∈ omegaOptSet Ω ↔ x ∈ Ω ∧ ∃ c : n → ℝ, c ≠ 0 ∧ IsForwardMaxOptimal Ω c x := by
  refine and_congr_right fun _ ↦ ⟨fun ⟨c, hc, hopt⟩ ↦ ?_, fun ⟨c, hc, hopt⟩ ↦ ?_⟩
  · exact ⟨-c, neg_ne_zero.mpr hc, (isForwardMinOptimal_iff_isForwardMaxOptimal_neg Ω c x).mp hopt⟩
  · exact ⟨-c, neg_ne_zero.mpr hc, (isForwardMaxOptimal_iff_isForwardMinOptimal_neg Ω c x).mp hopt⟩

/-- Every point on the frontier of `polyhedronOmega A b` activates a nonzero row of `A`. -/
theorem exists_active_nonzero_row_of_mem_frontier [Finite m] (A : Matrix m n ℝ) (b : m → ℝ)
    {z : n → ℝ} (hz : z ∈ frontier (polyhedronOmega A b)) :
    ∃ i : m, A i ≠ 0 ∧ (A *ᵥ z) i = b i := by
  classical
  let _ := Fintype.ofFinite m
  have hcl : IsClosed (polyhedronOmega A b) := isClosed_polyhedronOmega A b
  rw [hcl.frontier_eq] at hz
  rcases hz with ⟨hz_mem, hz_not_int⟩
  let act : Finset m := Finset.univ.filter fun i : m ↦ A i ≠ 0
  let U : Set (n → ℝ) := ⋂ i ∈ act, {x : n → ℝ | b i < (A *ᵥ x) i}
  have hU_open : IsOpen U := by
    refine isOpen_biInter_finset fun i _ ↦ isOpen_lt continuous_const ?_
    change Continuous fun x : n → ℝ ↦ ∑ j : n, A i j * x j
    fun_prop
  have hU_sub : U ⊆ polyhedronOmega A b := by
    intro x hx i
    by_cases hAi : A i = 0
    · have hAx : (A *ᵥ x) i = 0 := by simp [Matrix.mulVec, dotProduct, hAi]
      have hAz : (A *ᵥ z) i = 0 := by simp [Matrix.mulVec, dotProduct, hAi]
      rw [hAx, ← hAz]; exact hz_mem i
    · exact (Set.mem_iInter₂.mp hx i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hAi⟩)).le
  have hz_not_U : z ∉ U := fun h ↦ hz_not_int (interior_maximal hU_sub hU_open h)
  simp only [U, Set.mem_iInter, Set.mem_ofPred_eq, not_forall, not_lt] at hz_not_U
  obtain ⟨i, hi, hle⟩ := hz_not_U
  exact ⟨i, (Finset.mem_filter.mp hi).2, le_antisymm hle (hz_mem i)⟩

/-- Exact characterization of the optimal boundary locus: `omegaOptSet (polyhedronOmega A b)` equals
the topological frontier of `polyhedronOmega A b`. -/
theorem omegaOptSet_polyhedronOmega_eq_frontier [Finite m] (A : Matrix m n ℝ) (b : m → ℝ) :
    omegaOptSet (polyhedronOmega A b) = frontier (polyhedronOmega A b) := by
  have hcl : IsClosed (polyhedronOmega A b) := isClosed_polyhedronOmega A b
  ext z
  constructor
  · rintro ⟨hz_mem, c, hc_ne, -, hmin⟩
    rw [hcl.frontier_eq]
    refine ⟨hz_mem, fun hz_int ↦ ?_⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz_int)
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc_ne
    have hc_pos : 0 < c ⬝ᵥ c := Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (c j))
      ⟨j₀, Finset.mem_univ j₀, mul_self_pos.mpr hj₀⟩
    let t : ℝ := (r / 2) / (‖c‖ + 1)
    have ht_pos : 0 < t := by positivity
    have hdist : dist (z - t • c) z < r := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hratio : ‖c‖ / (‖c‖ + 1) < 1 := (div_lt_one (by positivity)).mpr (lt_add_one _)
      calc
        t * ‖c‖ = (r / 2) * (‖c‖ / (‖c‖ + 1)) := by ring
        _ ≤ r / 2 * 1 := mul_le_mul_of_nonneg_left hratio.le (by positivity)
        _ < r := by linarith
    have hle := hmin (z - t • c) (hball hdist)
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at hle
    exact (mul_pos ht_pos hc_pos).not_ge (by linarith)
  · intro hz
    have hz_mem : z ∈ polyhedronOmega A b := by rw [hcl.frontier_eq] at hz; exact hz.1
    obtain ⟨i, hAi, hact⟩ := exists_active_nonzero_row_of_mem_frontier A b hz
    refine ⟨hz_mem, A i, hAi, hz_mem, fun x' hx' ↦ ?_⟩
    have hleft : A i ⬝ᵥ z = b i := by simpa [Matrix.mulVec] using hact
    have hright : b i ≤ A i ⬝ᵥ x' := by simpa [Matrix.mulVec] using hx' i
    exact hleft.trans_le hright

/-- Every nonempty proper polyhedron `polyhedronOmega A b ≠ Set.univ` has nonempty frontier. -/
theorem nonempty_frontier_polyhedronOmega_of_nonempty_ne_univ (A : Matrix m n ℝ) (b : m → ℝ)
    (hΩ : (polyhedronOmega A b).Nonempty) (hne : polyhedronOmega A b ≠ Set.univ) :
    (frontier (polyhedronOmega A b)).Nonempty :=
  nonempty_frontier_iff.mpr ⟨hΩ, hne⟩

/-- Nonemptiness of `omegaOptSet (polyhedronOmega A b)` for nonempty polyhedra `≠ Set.univ`. -/
theorem nonempty_omegaOptSet_of_nonempty_ne_univ [Finite m] (A : Matrix m n ℝ) (b : m → ℝ)
    (hΩ : (polyhedronOmega A b).Nonempty) (hne : polyhedronOmega A b ≠ Set.univ) :
    (omegaOptSet (polyhedronOmega A b)).Nonempty := by
  rw [omegaOptSet_polyhedronOmega_eq_frontier]
  exact nonempty_frontier_polyhedronOmega_of_nonempty_ne_univ A b hΩ hne

end ForwardOptimization

/-! ### Section 2: Inverse Learning (`IO`) -/

section InverseLearning

/-- Cluster loss $\mathcal{D}(z, X_0) = \sum_{x \in X_0} d(z, x)$ on a finite observation set. -/
def clusterLoss {n : Type*} (d : (n → ℝ) → (n → ℝ) → ℝ) (z : n → ℝ)
    (X₀ : Finset (n → ℝ)) : ℝ := ∑ x ∈ X₀, d z x

lemma clusterLoss_def {n : Type*} (d : (n → ℝ) → (n → ℝ) → ℝ) (z : n → ℝ)
    (X₀ : Finset (n → ℝ)) : clusterLoss d z X₀ = ∑ x ∈ X₀, d z x := rfl

@[simp, grind =]
lemma clusterLoss_apply {n : Type*} (d : (n → ℝ) → (n → ℝ) → ℝ) (z : n → ℝ)
    (X₀ : Finset (n → ℝ)) : clusterLoss d z X₀ = ∑ x ∈ X₀, d z x := rfl

@[simp]
lemma clusterLoss_empty {n : Type*} (d : (n → ℝ) → (n → ℝ) → ℝ) (z : n → ℝ) :
    clusterLoss d z (∅ : Finset (n → ℝ)) = 0 := by simp

lemma clusterLoss_nonneg {n : Type*} {d : (n → ℝ) → (n → ℝ) → ℝ} {z : n → ℝ}
    {X₀ : Finset (n → ℝ)} (hnn : ∀ x ∈ X₀, 0 ≤ d z x) : 0 ≤ clusterLoss d z X₀ :=
  Finset.sum_nonneg hnn

lemma clusterLoss_eq_genClusterLoss {n : Type*} (d : (n → ℝ) → (n → ℝ) → ℝ) (z : n → ℝ)
    (X₀ : Finset (n → ℝ)) :
    clusterLoss d z X₀ = ProbabilityTheory.genClusterLoss (fun x u ↦ d u x) X₀ z := rfl

/-- Indexed cluster loss $\sum_{k \in s} d(z, x^k)$ over an indexed sample `s : Finset κ`. -/
def indexedClusterLoss {κ n : Type*} (d : (n → ℝ) → (n → ℝ) → ℝ) (z : n → ℝ)
    (s : Finset κ) (xObs : κ → (n → ℝ)) : ℝ := ∑ k ∈ s, d z (xObs k)

lemma indexedClusterLoss_def {κ n : Type*} (d : (n → ℝ) → (n → ℝ) → ℝ) (z : n → ℝ)
    (s : Finset κ) (xObs : κ → (n → ℝ)) :
    indexedClusterLoss d z s xObs = ∑ k ∈ s, d z (xObs k) := rfl

@[simp, grind =]
lemma indexedClusterLoss_apply {κ n : Type*} (d : (n → ℝ) → (n → ℝ) → ℝ) (z : n → ℝ)
    (s : Finset κ) (xObs : κ → (n → ℝ)) :
    indexedClusterLoss d z s xObs = ∑ k ∈ s, d z (xObs k) := rfl

@[simp]
lemma indexedClusterLoss_empty {κ n : Type*} (d : (n → ℝ) → (n → ℝ) → ℝ) (z : n → ℝ)
    (xObs : κ → (n → ℝ)) : indexedClusterLoss d z (∅ : Finset κ) xObs = 0 := by simp

lemma indexedClusterLoss_nonneg {κ n : Type*} {d : (n → ℝ) → (n → ℝ) → ℝ} {z : n → ℝ}
    {s : Finset κ} {xObs : κ → (n → ℝ)} (hnn : ∀ k ∈ s, 0 ≤ d z (xObs k)) :
    0 ≤ indexedClusterLoss d z s xObs := Finset.sum_nonneg hnn

lemma indexedClusterLoss_id {n : Type*} (d : (n → ℝ) → (n → ℝ) → ℝ) (z : n → ℝ)
    (X₀ : Finset (n → ℝ)) : indexedClusterLoss d z X₀ id = clusterLoss d z X₀ := rfl

lemma indexedClusterLoss_eq_indexedGenClusterLoss {κ n : Type*} (d : (n → ℝ) → (n → ℝ) → ℝ)
    (z : n → ℝ) (s : Finset κ) (xObs : κ → (n → ℝ)) :
    indexedClusterLoss d z s xObs =
      ProbabilityTheory.indexedGenClusterLoss (fun x u ↦ d u x) xObs s z := rfl

section IODefs

variable {m n κ : Type*} [Fintype m] [Fintype n]

/-- Feasibility predicate for indexed inverse learning `IO(xObs[s], \Omega)` with simplex-normalized
dual multipliers `y`. -/
def IsIndexedIOFeasible (A : Matrix m n ℝ) (b : m → ℝ) (s : Finset κ) (xObs : κ → (n → ℝ))
    (c : n → ℝ) (y : m → ℝ) (z : n → ℝ) (E : κ → (n → ℝ)) : Prop :=
  (∀ i, b i ≤ (A *ᵥ z) i) ∧ c ⬝ᵥ z = b ⬝ᵥ y ∧ Aᵀ *ᵥ y = c ∧
    (∀ k ∈ s, z = xObs k - E k) ∧ ∑ i : m, y i = 1 ∧ ∀ i : m, 0 ≤ y i

lemma isIndexedIOFeasible_def (A : Matrix m n ℝ) (b : m → ℝ) (s : Finset κ) (xObs : κ → (n → ℝ))
    (c : n → ℝ) (y : m → ℝ) (z : n → ℝ) (E : κ → (n → ℝ)) :
    IsIndexedIOFeasible A b s xObs c y z E =
      ((∀ i, b i ≤ (A *ᵥ z) i) ∧ c ⬝ᵥ z = b ⬝ᵥ y ∧ Aᵀ *ᵥ y = c ∧
        (∀ k ∈ s, z = xObs k - E k) ∧ ∑ i : m, y i = 1 ∧ ∀ i : m, 0 ≤ y i) := rfl

@[simp, grind =]
lemma isIndexedIOFeasible_iff (A : Matrix m n ℝ) (b : m → ℝ) (s : Finset κ) (xObs : κ → (n → ℝ))
    (c : n → ℝ) (y : m → ℝ) (z : n → ℝ) (E : κ → (n → ℝ)) :
    IsIndexedIOFeasible A b s xObs c y z E ↔
      (∀ i, b i ≤ (A *ᵥ z) i) ∧ c ⬝ᵥ z = b ⬝ᵥ y ∧ Aᵀ *ᵥ y = c ∧
        (∀ k ∈ s, z = xObs k - E k) ∧ ∑ i : m, y i = 1 ∧ ∀ i : m, 0 ≤ y i := Iff.rfl

/-- Optimality predicate for indexed inverse learning `IO(xObs[s], \Omega)`. -/
def IsIndexedIOOptimal (d : (n → ℝ) → (n → ℝ) → ℝ) (A : Matrix m n ℝ) (b : m → ℝ)
    (s : Finset κ) (xObs : κ → (n → ℝ)) (c : n → ℝ) (y : m → ℝ) (z : n → ℝ)
    (E : κ → (n → ℝ)) : Prop :=
  IsIndexedIOFeasible A b s xObs c y z E ∧
    ∀ c' y' z' E', IsIndexedIOFeasible A b s xObs c' y' z' E' →
      indexedClusterLoss d z s xObs ≤ indexedClusterLoss d z' s xObs

lemma isIndexedIOOptimal_def (d : (n → ℝ) → (n → ℝ) → ℝ) (A : Matrix m n ℝ) (b : m → ℝ)
    (s : Finset κ) (xObs : κ → (n → ℝ)) (c : n → ℝ) (y : m → ℝ) (z : n → ℝ)
    (E : κ → (n → ℝ)) :
    IsIndexedIOOptimal d A b s xObs c y z E =
      (IsIndexedIOFeasible A b s xObs c y z E ∧
        ∀ c' y' z' E', IsIndexedIOFeasible A b s xObs c' y' z' E' →
          indexedClusterLoss d z s xObs ≤ indexedClusterLoss d z' s xObs) := rfl

@[simp, grind =]
lemma isIndexedIOOptimal_iff (d : (n → ℝ) → (n → ℝ) → ℝ) (A : Matrix m n ℝ) (b : m → ℝ)
    (s : Finset κ) (xObs : κ → (n → ℝ)) (c : n → ℝ) (y : m → ℝ) (z : n → ℝ)
    (E : κ → (n → ℝ)) :
    IsIndexedIOOptimal d A b s xObs c y z E ↔
      IsIndexedIOFeasible A b s xObs c y z E ∧
        ∀ c' y' z' E', IsIndexedIOFeasible A b s xObs c' y' z' E' →
          indexedClusterLoss d z s xObs ≤ indexedClusterLoss d z' s xObs := Iff.rfl

/-- Feasibility predicate for finite-set inverse learning `IO(X_0, \Omega)` with
simplex-normalized dual multipliers `y`. -/
def IsIOFeasible (A : Matrix m n ℝ) (b : m → ℝ) (X₀ : Finset (n → ℝ))
    (c : n → ℝ) (y : m → ℝ) (z : n → ℝ) (E : (n → ℝ) → (n → ℝ)) : Prop :=
  IsIndexedIOFeasible A b X₀ id c y z E

lemma isIOFeasible_def (A : Matrix m n ℝ) (b : m → ℝ) (X₀ : Finset (n → ℝ))
    (c : n → ℝ) (y : m → ℝ) (z : n → ℝ) (E : (n → ℝ) → (n → ℝ)) :
    IsIOFeasible A b X₀ c y z E =
      ((∀ i, b i ≤ (A *ᵥ z) i) ∧ c ⬝ᵥ z = b ⬝ᵥ y ∧ Aᵀ *ᵥ y = c ∧
        (∀ x ∈ X₀, z = x - E x) ∧ ∑ i : m, y i = 1 ∧ ∀ i : m, 0 ≤ y i) := rfl

@[simp, grind =]
lemma isIOFeasible_iff (A : Matrix m n ℝ) (b : m → ℝ) (X₀ : Finset (n → ℝ))
    (c : n → ℝ) (y : m → ℝ) (z : n → ℝ) (E : (n → ℝ) → (n → ℝ)) :
    IsIOFeasible A b X₀ c y z E ↔
      (∀ i, b i ≤ (A *ᵥ z) i) ∧ c ⬝ᵥ z = b ⬝ᵥ y ∧ Aᵀ *ᵥ y = c ∧
        (∀ x ∈ X₀, z = x - E x) ∧ ∑ i : m, y i = 1 ∧ ∀ i : m, 0 ≤ y i := Iff.rfl

/-- Optimality predicate for finite-set inverse learning `IO(X_0, \Omega)`. -/
def IsIOOptimal (d : (n → ℝ) → (n → ℝ) → ℝ) (A : Matrix m n ℝ) (b : m → ℝ)
    (X₀ : Finset (n → ℝ)) (c : n → ℝ) (y : m → ℝ) (z : n → ℝ)
    (E : (n → ℝ) → (n → ℝ)) : Prop :=
  IsIndexedIOOptimal d A b X₀ id c y z E

lemma isIOOptimal_def (d : (n → ℝ) → (n → ℝ) → ℝ) (A : Matrix m n ℝ) (b : m → ℝ)
    (X₀ : Finset (n → ℝ)) (c : n → ℝ) (y : m → ℝ) (z : n → ℝ)
    (E : (n → ℝ) → (n → ℝ)) :
    IsIOOptimal d A b X₀ c y z E =
      (IsIOFeasible A b X₀ c y z E ∧
        ∀ c' y' z' E', IsIOFeasible A b X₀ c' y' z' E' →
          clusterLoss d z X₀ ≤ clusterLoss d z' X₀) := rfl

@[simp, grind =]
lemma isIOOptimal_iff (d : (n → ℝ) → (n → ℝ) → ℝ) (A : Matrix m n ℝ) (b : m → ℝ)
    (X₀ : Finset (n → ℝ)) (c : n → ℝ) (y : m → ℝ) (z : n → ℝ)
    (E : (n → ℝ) → (n → ℝ)) :
    IsIOOptimal d A b X₀ c y z E ↔
      IsIOFeasible A b X₀ c y z E ∧
        ∀ c' y' z' E', IsIOFeasible A b X₀ c' y' z' E' →
          clusterLoss d z X₀ ≤ clusterLoss d z' X₀ := Iff.rfl

section Projections

variable {A : Matrix m n ℝ} {b : m → ℝ} {s : Finset κ} {xObs : κ → (n → ℝ)}
  {c : n → ℝ} {y : m → ℝ} {z : n → ℝ} {E : κ → (n → ℝ)}

lemma IsIndexedIOFeasible.primalFeasible (h : IsIndexedIOFeasible A b s xObs c y z E) :
    LinearProgramming.IsUnrestrictedIneqPrimalFeasible A b z := h.1

lemma IsIndexedIOFeasible.mem_polyhedronOmega (h : IsIndexedIOFeasible A b s xObs c y z E) :
    z ∈ polyhedronOmega A b := h.1

lemma IsIndexedIOFeasible.dotProduct_eq (h : IsIndexedIOFeasible A b s xObs c y z E) :
    c ⬝ᵥ z = b ⬝ᵥ y := h.2.1

lemma IsIndexedIOFeasible.dualFeasible (h : IsIndexedIOFeasible A b s xObs c y z E) :
    LinearProgramming.IsUnrestrictedIneqDualFeasible A c y := ⟨h.2.2.1, h.2.2.2.2.2⟩

lemma IsIndexedIOFeasible.perturbation_eq (h : IsIndexedIOFeasible A b s xObs c y z E)
    {k : κ} (hk : k ∈ s) : z = xObs k - E k := h.2.2.2.1 k hk

lemma IsIndexedIOFeasible.sum_dual_eq_one (h : IsIndexedIOFeasible A b s xObs c y z E) :
    ∑ i : m, y i = 1 := h.2.2.2.2.1

lemma IsIndexedIOFeasible.dual_nonneg (h : IsIndexedIOFeasible A b s xObs c y z E) (i : m) :
    0 ≤ y i := h.2.2.2.2.2 i

/-- Every `IO`-feasible `(c, y, z, E)` satisfies `IsForwardMinOptimal (polyhedronOmega A b) c z`
by weak LP duality. -/
theorem IsIndexedIOFeasible.isForwardMinOptimal (h : IsIndexedIOFeasible A b s xObs c y z E) :
    IsForwardMinOptimal (polyhedronOmega A b) c z :=
  (LinearProgramming.isUnrestrictedIneqPrimalOptimal_iff_exists_isUnrestrictedIneqDualFeasible_eq
    ).mpr ⟨h.primalFeasible, y, h.dualFeasible, h.dotProduct_eq⟩

/-- Every `IO`-feasible `(c, y, z, E)` is forward maximization-optimal for `-c`. -/
theorem IsIndexedIOFeasible.isForwardMaxOptimal_neg (h : IsIndexedIOFeasible A b s xObs c y z E) :
    IsForwardMaxOptimal (polyhedronOmega A b) (-c) z :=
  (isForwardMinOptimal_iff_isForwardMaxOptimal_neg _ _ _).mp h.isForwardMinOptimal

lemma IsIndexedIOOptimal.isIndexedIOFeasible {d : (n → ℝ) → (n → ℝ) → ℝ}
    (h : IsIndexedIOOptimal d A b s xObs c y z E) :
    IsIndexedIOFeasible A b s xObs c y z E := h.1

lemma IsIndexedIOOptimal.le_loss {d : (n → ℝ) → (n → ℝ) → ℝ}
    (h : IsIndexedIOOptimal d A b s xObs c y z E) {c' y' z' E'}
    (h' : IsIndexedIOFeasible A b s xObs c' y' z' E') :
    indexedClusterLoss d z s xObs ≤ indexedClusterLoss d z' s xObs := h.2 c' y' z' E' h'

/-- Every finite-set `IO`-feasible `(c, y, z, E)` is forward minimization-optimal for `c`. -/
theorem IsIOFeasible.isForwardMinOptimal {X₀ : Finset (n → ℝ)} {E : (n → ℝ) → (n → ℝ)}
    (h : IsIOFeasible A b X₀ c y z E) : IsForwardMinOptimal (polyhedronOmega A b) c z :=
  IsIndexedIOFeasible.isForwardMinOptimal h

/-- Every finite-set `IO`-feasible `(c, y, z, E)` is forward maximization-optimal for `-c`. -/
theorem IsIOFeasible.isForwardMaxOptimal_neg {X₀ : Finset (n → ℝ)} {E : (n → ℝ) → (n → ℝ)}
    (h : IsIOFeasible A b X₀ c y z E) : IsForwardMaxOptimal (polyhedronOmega A b) (-c) z :=
  IsIndexedIOFeasible.isForwardMaxOptimal_neg h

end Projections

/-- If every row of `A` is nonzero, every `IO`-feasible `z` lies on the frontier of
`polyhedronOmega A b`. -/
theorem IsIndexedIOFeasible.mem_frontier_of_forall_row_ne_zero {A : Matrix m n ℝ} {b : m → ℝ}
    {s : Finset κ} {xObs : κ → (n → ℝ)} {c : n → ℝ} {y : m → ℝ} {z : n → ℝ} {E : κ → (n → ℝ)}
    (h : IsIndexedIOFeasible A b s xObs c y z E) (hA : ∀ i : m, A i ≠ 0) :
    z ∈ frontier (polyhedronOmega A b) := by
  have hpos : ∃ i₀ : m, 0 < y i₀ := by
    by_contra hnone; push Not at hnone
    have hzero : ∀ i : m, y i = 0 := fun i ↦ le_antisymm (hnone i) (h.dual_nonneg i)
    have hsum := h.sum_dual_eq_one
    simp [hzero] at hsum
  obtain ⟨i₀, hi₀⟩ := hpos
  have hcs := (LinearProgramming.unrestrictedIneq_complementary_slackness_iff
    h.primalFeasible h.dualFeasible).mp h.dotProduct_eq i₀
  have hact : (A *ᵥ z) i₀ = b i₀ := sub_eq_zero.mp ((mul_eq_zero.mp hcs).resolve_right hi₀.ne')
  rw [← omegaOptSet_polyhedronOmega_eq_frontier]
  refine ⟨h.mem_polyhedronOmega, A i₀, hA i₀, h.mem_polyhedronOmega, fun x' hx' ↦ ?_⟩
  have hleft : A i₀ ⬝ᵥ z = b i₀ := by simpa [Matrix.mulVec] using hact
  have hright : b i₀ ≤ A i₀ ⬝ᵥ x' := by simpa [Matrix.mulVec] using hx' i₀
  exact hleft.trans_le hright

/-- If every row of `A` is nonzero, finite-set `IO`-feasible `z` lies on `frontier`. -/
theorem IsIOFeasible.mem_frontier_of_forall_row_ne_zero {A : Matrix m n ℝ} {b : m → ℝ}
    {X₀ : Finset (n → ℝ)} {c : n → ℝ} {y : m → ℝ} {z : n → ℝ} {E : (n → ℝ) → (n → ℝ)}
    (h : IsIOFeasible A b X₀ c y z E) (hA : ∀ i : m, A i ≠ 0) :
    z ∈ frontier (polyhedronOmega A b) :=
  IsIndexedIOFeasible.mem_frontier_of_forall_row_ne_zero h hA

/-- Under Slater's condition `∃ x₀, ∀ i, b i < (A *ᵥ x₀) i`, every `IO`-feasible solution
satisfies `c ≠ 0`. -/
theorem IsIndexedIOFeasible.cost_ne_zero_of_slater {A : Matrix m n ℝ} {b : m → ℝ}
    {s : Finset κ} {xObs : κ → (n → ℝ)} {c : n → ℝ} {y : m → ℝ} {z : n → ℝ} {E : κ → (n → ℝ)}
    (h : IsIndexedIOFeasible A b s xObs c y z E) (hslater : ∃ x₀ : n → ℝ, ∀ i, b i < (A *ᵥ x₀) i) :
    c ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := hslater
  intro hc0
  have hgap : c ⬝ᵥ x₀ - c ⬝ᵥ z = ∑ i : m, ((A *ᵥ x₀) i - b i) * y i := by
    have h1 := h.dualFeasible.primalObj_sub_dualObj_eq b x₀
    rw [← h.dotProduct_eq] at h1
    simpa [dotProduct] using h1
  have hlhs : c ⬝ᵥ x₀ - c ⬝ᵥ z = 0 := by simp [hc0]
  have hpos_i : ∃ i₀ : m, 0 < y i₀ := by
    by_contra hnone; push Not at hnone
    have hzero : ∀ i : m, y i = 0 := fun i ↦ le_antisymm (hnone i) (h.dual_nonneg i)
    have hsum := h.sum_dual_eq_one
    simp [hzero] at hsum
  obtain ⟨i₀, hi₀⟩ := hpos_i
  have hrhs : 0 < ∑ i : m, ((A *ᵥ x₀) i - b i) * y i :=
    Finset.sum_pos' (fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hx₀ i).le) (h.dual_nonneg i))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (sub_pos.mpr (hx₀ i₀)) hi₀⟩
  linarith

/-- Under Slater's condition, every finite-set `IO`-feasible solution satisfies `c ≠ 0`. -/
theorem IsIOFeasible.cost_ne_zero_of_slater {A : Matrix m n ℝ} {b : m → ℝ}
    {X₀ : Finset (n → ℝ)} {c : n → ℝ} {y : m → ℝ} {z : n → ℝ} {E : (n → ℝ) → (n → ℝ)}
    (h : IsIOFeasible A b X₀ c y z E) (hslater : ∃ x₀ : n → ℝ, ∀ i, b i < (A *ᵥ x₀) i) :
    c ≠ 0 :=
  IsIndexedIOFeasible.cost_ne_zero_of_slater h hslater

/-- Strong LP duality + simplex rescaling: any forward-optimal pair `(c, z)` with `c ≠ 0`
rescales positively to an `IO`-feasible tuple `(s • c, y, z, E)` with `0 < s`. -/
theorem exists_smul_isIndexedIOFeasible_of_isForwardMinOptimal {A : Matrix m n ℝ} {b : m → ℝ}
    {c z : n → ℝ} (sIdx : Finset κ) (xObs : κ → (n → ℝ))
    (hc : c ≠ 0) (hopt : IsForwardMinOptimal (polyhedronOmega A b) c z) :
    ∃ s : ℝ, 0 < s ∧ ∃ y E, IsIndexedIOFeasible A b sIdx xObs (s • c) y z E := by
  obtain ⟨y, hy, hEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqDualFeasible_of_isUnrestrictedIneqPrimalOptimal hopt
  have hy_ne : y ≠ 0 := fun hy0 ↦ hc (by simpa [hy0] using hy.transpose_mulVec_eq.symm)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy_ne
  have hsum_pos : 0 < ∑ i : m, y i :=
    Finset.sum_pos' (fun i _ ↦ hy.nonneg i)
      ⟨i₀, Finset.mem_univ i₀, lt_of_le_of_ne (hy.nonneg i₀) hi₀.symm⟩
  let s : ℝ := (∑ i : m, y i)⁻¹
  have hs_pos : 0 < s := inv_pos.mpr hsum_pos
  refine ⟨s, hs_pos, s • y, fun k ↦ xObs k - z, hopt.mem, ?_, ?_, fun k _ ↦ ?_, ?_, ?_⟩
  · rw [smul_dotProduct, smul_eq_mul, dotProduct_smul, smul_eq_mul, hEq]
  · rw [Matrix.mulVec_smul, hy.transpose_mulVec_eq]
  · simp only [sub_sub_cancel]
  · rw [show (∑ i : m, (s • y) i) = s * ∑ i : m, y i by simp [Finset.mul_sum],
      inv_mul_cancel₀ hsum_pos.ne']
  · intro i; exact mul_nonneg hs_pos.le (hy.nonneg i)

/-- Every point on the frontier of `polyhedronOmega A b` extends to an `IO`-feasible solution with
nonzero cost vector `c ≠ 0`. -/
theorem exists_isIndexedIOFeasible_of_mem_frontier (A : Matrix m n ℝ) (b : m → ℝ)
    (s : Finset κ) (xObs : κ → (n → ℝ)) {z : n → ℝ} (hz : z ∈ frontier (polyhedronOmega A b)) :
    ∃ c y E, IsIndexedIOFeasible A b s xObs c y z E ∧ c ≠ 0 := by
  classical
  have hz_mem : z ∈ polyhedronOmega A b := by
    rw [(isClosed_polyhedronOmega A b).frontier_eq] at hz; exact hz.1
  obtain ⟨i₀, hAi₀, hact⟩ := exists_active_nonzero_row_of_mem_frontier A b hz
  let y : m → ℝ := Pi.single i₀ 1
  let c : n → ℝ := Aᵀ *ᵥ y
  have hc_eq : c = A i₀ := by ext j; simp [c, y]
  have hdot : c ⬝ᵥ z = b ⬝ᵥ y := by
    rw [hc_eq]
    have hL : A i₀ ⬝ᵥ z = b i₀ := by simpa [Matrix.mulVec] using hact
    have hR : b ⬝ᵥ y = b i₀ := by
      rw [dotProduct, Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [y, hj]) (by simp)]
      simp [y]
    rw [hL, hR]
  refine ⟨c, y, fun k ↦ xObs k - z,
    ⟨hz_mem, hdot, rfl, fun _ _ ↦ by simp only [sub_sub_cancel], by simp [y], fun i ↦ ?_⟩,
    hc_eq ▸ hAi₀⟩
  by_cases hi : i = i₀ <;> simp [y, hi]

/-- Every point on `frontier (polyhedronOmega A b)` extends to finite-set `IO` with `c ≠ 0`. -/
theorem exists_isIOFeasible_of_mem_frontier (A : Matrix m n ℝ) (b : m → ℝ)
    (X₀ : Finset (n → ℝ)) {z : n → ℝ} (hz : z ∈ frontier (polyhedronOmega A b)) :
    ∃ c y E, IsIOFeasible A b X₀ c y z E ∧ c ≠ 0 :=
  exists_isIndexedIOFeasible_of_mem_frontier A b X₀ id hz

/-- Indexed `IO` is feasible with `c ≠ 0` when `polyhedronOmega A b` is nonempty and proper. -/
theorem exists_isIndexedIOFeasible_of_nonempty_ne_univ (A : Matrix m n ℝ) (b : m → ℝ)
    (s : Finset κ) (xObs : κ → (n → ℝ))
    (hΩ : (polyhedronOmega A b).Nonempty) (hne : polyhedronOmega A b ≠ Set.univ) :
    ∃ c y z E, IsIndexedIOFeasible A b s xObs c y z E ∧ c ≠ 0 := by
  obtain ⟨z, hz⟩ := nonempty_frontier_polyhedronOmega_of_nonempty_ne_univ A b hΩ hne
  obtain ⟨c, y, E, hfeas, hc⟩ := exists_isIndexedIOFeasible_of_mem_frontier A b s xObs hz
  exact ⟨c, y, z, E, hfeas, hc⟩

/-- `IO` is feasible with `c ≠ 0` when `polyhedronOmega A b` is nonempty and proper. -/
theorem exists_isIOFeasible_of_nonempty_ne_univ (A : Matrix m n ℝ) (b : m → ℝ)
    (X₀ : Finset (n → ℝ))
    (hΩ : (polyhedronOmega A b).Nonempty) (hne : polyhedronOmega A b ≠ Set.univ) :
    ∃ c y z E, IsIOFeasible A b X₀ c y z E ∧ c ≠ 0 :=
  exists_isIndexedIOFeasible_of_nonempty_ne_univ A b X₀ id hΩ hne

/-- When `∀ i, A i ≠ 0`, indexed `IO`-feasible points `z` coincide with `omegaOptSet`. -/
theorem z_mem_indexedIOFeasible_iff_mem_omegaOptSet {A : Matrix m n ℝ} {b : m → ℝ}
    (hA : ∀ i : m, A i ≠ 0) (s : Finset κ) (xObs : κ → (n → ℝ)) (z : n → ℝ) :
    (∃ c y E, IsIndexedIOFeasible A b s xObs c y z E) ↔ z ∈ omegaOptSet (polyhedronOmega A b) := by
  rw [omegaOptSet_polyhedronOmega_eq_frontier]
  refine ⟨fun ⟨c, y, E, h⟩ ↦ h.mem_frontier_of_forall_row_ne_zero hA, fun hz ↦ ?_⟩
  obtain ⟨c, y, E, h, _⟩ := exists_isIndexedIOFeasible_of_mem_frontier A b s xObs hz
  exact ⟨c, y, E, h⟩

/-- When `∀ i, A i ≠ 0`, finite-set `IO`-feasible points `z` coincide with `omegaOptSet`. -/
theorem z_mem_ioFeasible_iff_mem_omegaOptSet {A : Matrix m n ℝ} {b : m → ℝ}
    (hA : ∀ i : m, A i ≠ 0) (X₀ : Finset (n → ℝ)) (z : n → ℝ) :
    (∃ c y E, IsIOFeasible A b X₀ c y z E) ↔ z ∈ omegaOptSet (polyhedronOmega A b) :=
  z_mem_indexedIOFeasible_iff_mem_omegaOptSet hA X₀ id z

/-- Existence of a global optimal solution to `IO(xObs[s], \Omega)` whenever `\Omega` is nonempty,
`\Omega \neq \mathbb{R}^n`, and `d` is continuous, nonnegative, and coercive in its first
argument. -/
theorem exists_isIndexedIOOptimal_of_nonempty_ne_univ {d : (n → ℝ) → (n → ℝ) → ℝ}
    (hd_cont : ∀ x, Continuous fun z ↦ d z x) (hd_nonneg : ∀ z x, 0 ≤ d z x)
    (hd_coercive : ∀ x, Filter.Tendsto (fun z ↦ d z x) (Filter.cocompact (n → ℝ)) Filter.atTop)
    (A : Matrix m n ℝ) (b : m → ℝ) (s : Finset κ) (xObs : κ → (n → ℝ))
    (hΩ : (polyhedronOmega A b).Nonempty) (hne : polyhedronOmega A b ≠ Set.univ) :
    ∃ c y z E, IsIndexedIOOptimal d A b s xObs c y z E := by
  obtain ⟨c₀, y₀, z₀, E₀, h₀, _⟩ :=
    exists_isIndexedIOFeasible_of_nonempty_ne_univ A b s xObs hΩ hne
  by_cases hs : s.Nonempty
  · obtain ⟨k₀, hk₀⟩ := hs
    let S : Set ((n → ℝ) × (m → ℝ)) :=
      {p | (∀ i, b i ≤ (A *ᵥ p.1) i) ∧ (∑ i : m, p.2 i = 1) ∧
        (∀ i : m, 0 ≤ p.2 i) ∧ (Aᵀ *ᵥ p.2) ⬝ᵥ p.1 = b ⬝ᵥ p.2}
    have hp₀ : (z₀, y₀) ∈ S :=
      ⟨h₀.primalFeasible, h₀.sum_dual_eq_one, fun i ↦ h₀.dual_nonneg i,
        h₀.dualFeasible.transpose_mulVec_eq.symm ▸ h₀.dotProduct_eq⟩
    have hS_closed : IsClosed S := by
      have h1 : IsClosed {p : (n → ℝ) × (m → ℝ) | ∀ i, b i ≤ (A *ᵥ p.1) i} :=
        (isClosed_polyhedronOmega A b).preimage continuous_fst
      have h2 : IsClosed {p : (n → ℝ) × (m → ℝ) | ∑ i : m, p.2 i = 1} :=
        isClosed_eq (by fun_prop) continuous_const
      have h3 : IsClosed {p : (n → ℝ) × (m → ℝ) | ∀ i : m, 0 ≤ p.2 i} := by
        rw [show {p : (n → ℝ) × (m → ℝ) | ∀ i : m, 0 ≤ p.2 i} =
          ⋂ i : m, {p : (n → ℝ) × (m → ℝ) | 0 ≤ p.2 i} by ext; simp]
        exact isClosed_iInter fun i ↦ isClosed_le continuous_const (by fun_prop)
      have h4 : IsClosed {p : (n → ℝ) × (m → ℝ) | (Aᵀ *ᵥ p.2) ⬝ᵥ p.1 = b ⬝ᵥ p.2} := by
        refine isClosed_eq ?_ ?_
        · change Continuous fun p : (n → ℝ) × (m → ℝ) ↦ ∑ j : n, (∑ i : m, A i j * p.2 i) * p.1 j
          fun_prop
        · change Continuous fun p : (n → ℝ) × (m → ℝ) ↦ ∑ i : m, b i * p.2 i
          fun_prop
      exact h1.inter (h2.inter (h3.inter h4))
    let f : (n → ℝ) × (m → ℝ) → ℝ := fun p ↦ indexedClusterLoss d p.1 s xObs
    have hf_cont : Continuous f := by
      change Continuous fun p : (n → ℝ) × (m → ℝ) ↦ ∑ k ∈ s, d p.1 (xObs k)
      have := hd_cont
      fun_prop
    obtain ⟨Kz, hKz_comp, hKz⟩ := Filter.mem_cocompact.mp
      ((hd_coercive (xObs k₀)).eventually (Filter.eventually_ge_atTop (f (z₀, y₀))))
    have hcoerc : ∀ᶠ p in Filter.cocompact ((n → ℝ) × (m → ℝ)) ⊓ Filter.principal S,
        f (z₀, y₀) ≤ f p := by
      refine Filter.eventually_inf_principal.mpr ?_
      filter_upwards [(hKz_comp.prod isCompact_Icc).compl_mem_cocompact] with p hp_notK hpS
      have hy_Icc : p.2 ∈ Set.Icc (0 : m → ℝ) 1 := ⟨fun i ↦ hpS.2.2.1 i, fun i ↦ by
        rw [Pi.one_apply, ← hpS.2.1]
        exact Finset.single_le_sum (fun j _ ↦ hpS.2.2.1 j) (Finset.mem_univ i)⟩
      have hz_notK : p.1 ∈ Kzᶜ := fun hzK ↦ hp_notK ⟨hzK, hy_Icc⟩
      exact (hKz hz_notK).trans (Finset.single_le_sum (fun k _ ↦ hd_nonneg p.1 (xObs k)) hk₀)
    obtain ⟨p, hpS, hpmin⟩ := hf_cont.continuousOn.exists_isMinOn' hS_closed hp₀ hcoerc
    refine ⟨Aᵀ *ᵥ p.2, p.2, p.1, fun k ↦ xObs k - p.1,
      ⟨hpS.1, hpS.2.2.2, rfl, fun _ _ ↦ by simp only [sub_sub_cancel], hpS.2.1, hpS.2.2.1⟩, ?_⟩
    intro c' y' z' E' h'
    have hp' : (z', y') ∈ S :=
      ⟨h'.primalFeasible, h'.sum_dual_eq_one, fun i ↦ h'.dual_nonneg i,
        h'.dualFeasible.transpose_mulVec_eq.symm ▸ h'.dotProduct_eq⟩
    exact hpmin hp'
  · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
    exact ⟨c₀, y₀, z₀, E₀, h₀, fun c' y' z' E' _ ↦ by simp⟩

/-- Finite-set `IO` attains a global minimum when `polyhedronOmega A b` is nonempty and proper. -/
theorem exists_isIOOptimal_of_nonempty_ne_univ {d : (n → ℝ) → (n → ℝ) → ℝ}
    (hd_cont : ∀ x, Continuous fun z ↦ d z x) (hd_nonneg : ∀ z x, 0 ≤ d z x)
    (hd_coercive : ∀ x, Filter.Tendsto (fun z ↦ d z x) (Filter.cocompact (n → ℝ)) Filter.atTop)
    (A : Matrix m n ℝ) (b : m → ℝ) (X₀ : Finset (n → ℝ))
    (hΩ : (polyhedronOmega A b).Nonempty) (hne : polyhedronOmega A b ≠ Set.univ) :
    ∃ c y z E, IsIOOptimal d A b X₀ c y z E :=
  exists_isIndexedIOOptimal_of_nonempty_ne_univ hd_cont hd_nonneg hd_coercive A b X₀ id hΩ hne

section BenchmarkLosses

private lemma dist_le_euclid_norm (v : n → ℝ) :
    ‖v‖ ≤ Real.sqrt (∑ j : n, (v j) ^ 2) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j ↦ ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun i _ ↦ sq_nonneg (v i)) (Finset.mem_univ j))

private lemma tendsto_cocompact_euclid (x : n → ℝ) :
    Filter.Tendsto (fun z : n → ℝ ↦ Real.sqrt (∑ j : n, (z j - x j) ^ 2))
      (Filter.cocompact (n → ℝ)) Filter.atTop :=
  Filter.tendsto_atTop_mono (fun z ↦ by rw [dist_eq_norm]; exact dist_le_euclid_norm (z - x))
    (tendsto_dist_right_cocompact_atTop x)

private lemma tendsto_cocompact_sq_euclid (x : n → ℝ) :
    Filter.Tendsto (fun z : n → ℝ ↦ ∑ j : n, (z j - x j) ^ 2)
      (Filter.cocompact (n → ℝ)) Filter.atTop := by
  have hsq := (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
    (tendsto_dist_right_cocompact_atTop x)
  refine Filter.tendsto_atTop_mono (fun z ↦ ?_) hsq
  have hle := dist_le_euclid_norm (z - x)
  rw [← dist_eq_norm] at hle
  calc
    (dist z x) ^ 2 ≤ (Real.sqrt (∑ j : n, (z j - x j) ^ 2)) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg hle 2
    _ = ∑ j : n, (z j - x j) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg (z j - x j))

/-- Global attainment of `IO` for the norm loss `fun z x ↦ ‖z - x‖`. -/
theorem exists_isIOOptimal_norm (A : Matrix m n ℝ) (b : m → ℝ) (X₀ : Finset (n → ℝ))
    (hΩ : (polyhedronOmega A b).Nonempty) (hne : polyhedronOmega A b ≠ Set.univ) :
    ∃ c y z E, IsIOOptimal (fun z x ↦ ‖z - x‖) A b X₀ c y z E :=
  exists_isIOOptimal_of_nonempty_ne_univ (fun _ ↦ by fun_prop) (fun z x ↦ norm_nonneg (z - x))
    (fun x ↦ by simpa only [← dist_eq_norm] using tendsto_dist_right_cocompact_atTop x)
    A b X₀ hΩ hne

/-- Global attainment of `IO` for the squared norm loss `fun z x ↦ ‖z - x‖ ^ 2`. -/
theorem exists_isIOOptimal_sq_norm (A : Matrix m n ℝ) (b : m → ℝ) (X₀ : Finset (n → ℝ))
    (hΩ : (polyhedronOmega A b).Nonempty) (hne : polyhedronOmega A b ≠ Set.univ) :
    ∃ c y z E, IsIOOptimal (fun z x ↦ ‖z - x‖ ^ 2) A b X₀ c y z E :=
  exists_isIOOptimal_of_nonempty_ne_univ (fun _ ↦ by fun_prop) (fun z x ↦ sq_nonneg _)
    (fun x ↦ by
      have hsq := (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
        (tendsto_dist_right_cocompact_atTop x)
      simpa only [Function.comp_def, dist_eq_norm] using hsq)
    A b X₀ hΩ hne

/-- Global attainment of `IO` for the Euclidean loss `Real.sqrt (∑ j, (z j - x j) ^ 2)`. -/
theorem exists_isIOOptimal_euclid (A : Matrix m n ℝ) (b : m → ℝ) (X₀ : Finset (n → ℝ))
    (hΩ : (polyhedronOmega A b).Nonempty) (hne : polyhedronOmega A b ≠ Set.univ) :
    ∃ c y z E, IsIOOptimal (fun z x ↦ Real.sqrt (∑ j : n, (z j - x j) ^ 2)) A b X₀ c y z E :=
  exists_isIOOptimal_of_nonempty_ne_univ (fun _ ↦ by fun_prop) (fun _ _ ↦ Real.sqrt_nonneg _)
    tendsto_cocompact_euclid A b X₀ hΩ hne

/-- Global attainment of `IO` for the squared Euclidean loss `∑ j, (z j - x j) ^ 2`. -/
theorem exists_isIOOptimal_sq_euclid (A : Matrix m n ℝ) (b : m → ℝ) (X₀ : Finset (n → ℝ))
    (hΩ : (polyhedronOmega A b).Nonempty) (hne : polyhedronOmega A b ≠ Set.univ) :
    ∃ c y z E, IsIOOptimal (fun z x ↦ ∑ j : n, (z j - x j) ^ 2) A b X₀ c y z E :=
  exists_isIOOptimal_of_nonempty_ne_univ (fun _ ↦ by fun_prop)
    (fun z x ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (z j - x j))
    tendsto_cocompact_sq_euclid A b X₀ hΩ hne

end BenchmarkLosses

section SourceDiscrepancyWitnesses

/-- On `\Omega = [1, 5]` with strict Slater interior point `3` and `X_0 = {![1]}`, the unique
zero-loss optimum of `IO(X_0, \Omega)` satisfies `IsForwardMinOptimal \Omega c^* z^*` and
`IsForwardMaxOptimal \Omega (-c^*) z^*`, while failing literal forward maximization
`IsForwardMaxOptimal \Omega c^* z^*`. -/
theorem exists_isIOOptimal_not_isForwardMaxOptimal :
    ∃ (A : Matrix (Fin 2) (Fin 1) ℝ) (b : Fin 2 → ℝ) (X₀ : Finset (Fin 1 → ℝ))
      (c : Fin 1 → ℝ) (y : Fin 2 → ℝ) (z : Fin 1 → ℝ) (E : (Fin 1 → ℝ) → (Fin 1 → ℝ)),
      (∃ x₀ : Fin 1 → ℝ, ∀ i, b i < (A *ᵥ x₀) i) ∧
      IsIOOptimal (fun u v ↦ ‖u - v‖) A b X₀ c y z E ∧
      IsForwardMinOptimal (polyhedronOmega A b) c z ∧
      IsForwardMaxOptimal (polyhedronOmega A b) (-c) z ∧
      ¬ IsForwardMaxOptimal (polyhedronOmega A b) c z := by
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![-1]]
  let b : Fin 2 → ℝ := ![1, -5]
  let X₀ : Finset (Fin 1 → ℝ) := {![1]}
  let c : Fin 1 → ℝ := ![1]
  let y : Fin 2 → ℝ := ![1, 0]
  let z : Fin 1 → ℝ := ![1]
  let E : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ ↦ 0
  have hslater : ∃ x₀ : Fin 1 → ℝ, ∀ i, b i < (A *ᵥ x₀) i :=
    ⟨![3], fun i ↦ by fin_cases i <;> norm_num [A, b, Matrix.mulVec, dotProduct]⟩
  have hfeas : IsIOFeasible A b X₀ c y z E := by
    refine ⟨fun i ↦ ?_, ?_, ?_, fun x hx ↦ ?_, ?_, fun i ↦ ?_⟩
    · fin_cases i <;> norm_num [A, b, z, Matrix.mulVec, dotProduct]
    · norm_num [b, c, y, z, dotProduct, Fin.sum_univ_two]
    · ext j; fin_cases j
      norm_num [A, c, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rw [Finset.mem_singleton] at hx; subst hx; simp [z, E]
    · norm_num [y, Fin.sum_univ_two]
    · fin_cases i <;> norm_num [y]
  have hopt : IsIOOptimal (fun u v ↦ ‖u - v‖) A b X₀ c y z E := by
    refine ⟨hfeas, fun c' y' z' E' _ ↦ ?_⟩
    rw [indexedClusterLoss_id, indexedClusterLoss_id]
    have hzero : clusterLoss (fun u v ↦ ‖u - v‖) z X₀ = 0 := by simp [X₀, z]
    rw [hzero]
    exact clusterLoss_nonneg fun x _ ↦ norm_nonneg _
  refine ⟨A, b, X₀, c, y, z, E, hslater, hopt, IsIOFeasible.isForwardMinOptimal hfeas,
    IsIOFeasible.isForwardMaxOptimal_neg hfeas, fun hmax ↦ ?_⟩
  have h5 : ![5] ∈ polyhedronOmega A b := fun i ↦ by
    fin_cases i <;> norm_num [A, b, Matrix.mulVec, dotProduct]
  have hle := hmax.dotProduct_le h5
  norm_num [c, z, dotProduct] at hle

/-- Unconstrained `IO` infeasibility under negative RHS: for `A = 0` and `b = ![-1]`,
`polyhedronOmega A b = Set.univ` is nonempty, yet `IO` has no feasible solution. -/
theorem not_exists_isIOFeasible_of_strict_slack_zero_matrix (X₀ : Finset (Fin 1 → ℝ)) :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let b : Fin 1 → ℝ := ![-1]
    polyhedronOmega A b = Set.univ ∧ (polyhedronOmega A b).Nonempty ∧
      ¬ ∃ c y z E, IsIOFeasible A b X₀ c y z E := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let b : Fin 1 → ℝ := ![-1]
  have huniv : polyhedronOmega A b = Set.univ := by ext x; simp [A, b, Matrix.zero_mulVec]
  refine ⟨huniv, huniv ▸ ⟨0, Set.mem_univ _⟩, ?_⟩
  rintro ⟨c, y, z, E, h⟩
  have hy0 : y 0 = 1 := by simpa using h.sum_dual_eq_one
  have hc0 : c = 0 := by simpa [A] using h.dualFeasible.transpose_mulVec_eq.symm
  have hdot := h.dotProduct_eq
  rw [hc0, zero_dotProduct] at hdot
  simp [hy0, dotProduct] at hdot

/-- Zero cost vector witness in `IO` when `\Omega \neq \mathbb{R}^n` fails Slater's condition:
for `\Omega = {![0]}` via `x \ge 0, -x \ge 0`, `IO` admits a feasible solution with `c = 0`. -/
theorem exists_isIOFeasible_cost_zero_of_singleton_zero (X₀ : Finset (Fin 1 → ℝ)) :
    ∃ (A : Matrix (Fin 2) (Fin 1) ℝ) (b : Fin 2 → ℝ) (y : Fin 2 → ℝ) (z : Fin 1 → ℝ)
      (E : (Fin 1 → ℝ) → (Fin 1 → ℝ)),
      (∀ i, A i ≠ 0) ∧ polyhedronOmega A b ≠ Set.univ ∧ IsIOFeasible A b X₀ 0 y z E := by
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![-1]]
  let b : Fin 2 → ℝ := ![0, 0]
  let y : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let E : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x ↦ x
  have hA : ∀ i, A i ≠ 0 := fun i hi ↦ by
    have h0 := congrFun hi 0
    fin_cases i <;> norm_num [A] at h0
  have hne : polyhedronOmega A b ≠ Set.univ := fun huniv ↦ by
    have hmem : ![1] ∈ polyhedronOmega A b := huniv ▸ Set.mem_univ _
    have h1 := hmem 1
    norm_num [A, b, Matrix.mulVec, dotProduct] at h1
  refine ⟨A, b, y, 0, E, hA, hne, fun i ↦ ?_, by simp [b], ?_, fun x _ ↦ by simp [E], ?_,
    fun i ↦ ?_⟩
  · fin_cases i <;> norm_num [A, b, Matrix.mulVec, dotProduct]
  · ext j; fin_cases j; norm_num [A, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · norm_num [y, Fin.sum_univ_two]
  · fin_cases i <;> norm_num [y]

end SourceDiscrepancyWitnesses

end IODefs

end InverseLearning

/-! ### Section 3: The `MLIO` Model, Feasibility, Global Attainment, and Reductions -/

section MLIOModel

section MLIOObj

variable {L : ℕ} {κ n : Type*}

/-- Indexed `MLIO` objective $\sum_{l=1}^L \sum_{k \in X_l} d(x_l, x^k)$. -/
def indexedMlioObj (d : (n → ℝ) → (n → ℝ) → ℝ) (xObs : κ → (n → ℝ))
    (X_part : Fin L → Finset κ) (x : Fin L → (n → ℝ)) : ℝ :=
  ∑ l : Fin L, indexedClusterLoss d (x l) (X_part l) xObs

lemma indexedMlioObj_def (d : (n → ℝ) → (n → ℝ) → ℝ) (xObs : κ → (n → ℝ))
    (X_part : Fin L → Finset κ) (x : Fin L → (n → ℝ)) :
    indexedMlioObj d xObs X_part x = ∑ l : Fin L, indexedClusterLoss d (x l) (X_part l) xObs := rfl

@[simp, grind =]
lemma indexedMlioObj_apply (d : (n → ℝ) → (n → ℝ) → ℝ) (xObs : κ → (n → ℝ))
    (X_part : Fin L → Finset κ) (x : Fin L → (n → ℝ)) :
    indexedMlioObj d xObs X_part x = ∑ l : Fin L, indexedClusterLoss d (x l) (X_part l) xObs := rfl

lemma indexedMlioObj_nonneg {d : (n → ℝ) → (n → ℝ) → ℝ} {xObs : κ → (n → ℝ)}
    {X_part : Fin L → Finset κ} {x : Fin L → (n → ℝ)}
    (hnn : ∀ l : Fin L, ∀ k ∈ X_part l, 0 ≤ d (x l) (xObs k)) :
    0 ≤ indexedMlioObj d xObs X_part x :=
  Finset.sum_nonneg fun l _ ↦ indexedClusterLoss_nonneg (hnn l)

/-- Finite-set `MLIO` objective $\sum_{l=1}^L \mathcal{D}(x_l, X_l)$. -/
def mlioObj (d : (n → ℝ) → (n → ℝ) → ℝ)
    (X_part : Fin L → Finset (n → ℝ)) (x : Fin L → (n → ℝ)) : ℝ :=
  ∑ l : Fin L, clusterLoss d (x l) (X_part l)

lemma mlioObj_def (d : (n → ℝ) → (n → ℝ) → ℝ)
    (X_part : Fin L → Finset (n → ℝ)) (x : Fin L → (n → ℝ)) :
    mlioObj d X_part x = ∑ l : Fin L, clusterLoss d (x l) (X_part l) := rfl

@[simp, grind =]
lemma mlioObj_apply (d : (n → ℝ) → (n → ℝ) → ℝ)
    (X_part : Fin L → Finset (n → ℝ)) (x : Fin L → (n → ℝ)) :
    mlioObj d X_part x = ∑ l : Fin L, clusterLoss d (x l) (X_part l) := rfl

lemma mlioObj_nonneg {d : (n → ℝ) → (n → ℝ) → ℝ}
    {X_part : Fin L → Finset (n → ℝ)} {x : Fin L → (n → ℝ)}
    (hnn : ∀ l : Fin L, ∀ u ∈ X_part l, 0 ≤ d (x l) u) :
    0 ≤ mlioObj d X_part x := Finset.sum_nonneg fun l _ ↦ clusterLoss_nonneg (hnn l)

lemma mlioObj_eq_indexedMlioObj (d : (n → ℝ) → (n → ℝ) → ℝ)
    (X_part : Fin L → Finset (n → ℝ)) (x : Fin L → (n → ℝ)) :
    mlioObj d X_part x = indexedMlioObj d id X_part x := rfl

lemma mlioObj_eq_genCVTEnergy (d : (n → ℝ) → (n → ℝ) → ℝ)
    (X_part : Fin L → Finset (n → ℝ)) (x : Fin L → (n → ℝ)) :
    mlioObj d X_part x =
      ProbabilityTheory.genCVTEnergy (fun u g ↦ d g u) Finset.univ X_part x := rfl

end MLIOObj

section MLIOPreds

variable {L : ℕ} {κ n : Type*} [Fintype n]

/-- Indexed `MLIO` feasibility using dual-consistent forward minimization. -/
def IsIndexedMLIOFeasible [DecidableEq κ] (S : Finset κ) (Ω : Set (n → ℝ))
    (X_part : Fin L → Finset κ) (x c : Fin L → (n → ℝ)) : Prop :=
  (∀ l : Fin L, IsForwardMinOptimal Ω (c l) (x l)) ∧
    ProbabilityTheory.IsClusterPartition S Finset.univ X_part ∧
    (∀ l : Fin L, c l = 0 ↔ Ω = Set.univ)

lemma isIndexedMLIOFeasible_def [DecidableEq κ] (S : Finset κ) (Ω : Set (n → ℝ))
    (X_part : Fin L → Finset κ) (x c : Fin L → (n → ℝ)) :
    IsIndexedMLIOFeasible S Ω X_part x c =
      ((∀ l : Fin L, IsForwardMinOptimal Ω (c l) (x l)) ∧
        ProbabilityTheory.IsClusterPartition S Finset.univ X_part ∧
        (∀ l : Fin L, c l = 0 ↔ Ω = Set.univ)) := rfl

@[simp, grind =]
lemma isIndexedMLIOFeasible_iff [DecidableEq κ] (S : Finset κ) (Ω : Set (n → ℝ))
    (X_part : Fin L → Finset κ) (x c : Fin L → (n → ℝ)) :
    IsIndexedMLIOFeasible S Ω X_part x c ↔
      (∀ l : Fin L, IsForwardMinOptimal Ω (c l) (x l)) ∧
        ProbabilityTheory.IsClusterPartition S Finset.univ X_part ∧
        (∀ l : Fin L, c l = 0 ↔ Ω = Set.univ) := Iff.rfl

/-- Indexed `MLIO` optimality using dual-consistent forward minimization. -/
def IsIndexedMLIOOptimal [DecidableEq κ] (d : (n → ℝ) → (n → ℝ) → ℝ) (S : Finset κ)
    (xObs : κ → (n → ℝ)) (Ω : Set (n → ℝ))
    (X_part : Fin L → Finset κ) (x c : Fin L → (n → ℝ)) : Prop :=
  IsIndexedMLIOFeasible S Ω X_part x c ∧
    ∀ (X_part' : Fin L → Finset κ) (x' c' : Fin L → (n → ℝ)),
      IsIndexedMLIOFeasible S Ω X_part' x' c' →
        indexedMlioObj d xObs X_part x ≤ indexedMlioObj d xObs X_part' x'

lemma isIndexedMLIOOptimal_def [DecidableEq κ] (d : (n → ℝ) → (n → ℝ) → ℝ) (S : Finset κ)
    (xObs : κ → (n → ℝ)) (Ω : Set (n → ℝ))
    (X_part : Fin L → Finset κ) (x c : Fin L → (n → ℝ)) :
    IsIndexedMLIOOptimal d S xObs Ω X_part x c =
      (IsIndexedMLIOFeasible S Ω X_part x c ∧
        ∀ (X_part' : Fin L → Finset κ) (x' c' : Fin L → (n → ℝ)),
          IsIndexedMLIOFeasible S Ω X_part' x' c' →
            indexedMlioObj d xObs X_part x ≤ indexedMlioObj d xObs X_part' x') := rfl

@[simp, grind =]
lemma isIndexedMLIOOptimal_iff [DecidableEq κ] (d : (n → ℝ) → (n → ℝ) → ℝ) (S : Finset κ)
    (xObs : κ → (n → ℝ)) (Ω : Set (n → ℝ))
    (X_part : Fin L → Finset κ) (x c : Fin L → (n → ℝ)) :
    IsIndexedMLIOOptimal d S xObs Ω X_part x c ↔
      IsIndexedMLIOFeasible S Ω X_part x c ∧
        ∀ (X_part' : Fin L → Finset κ) (x' c' : Fin L → (n → ℝ)),
          IsIndexedMLIOFeasible S Ω X_part' x' c' →
            indexedMlioObj d xObs X_part x ≤ indexedMlioObj d xObs X_part' x' := Iff.rfl

/-- Finite-set `MLIO` feasibility using dual-consistent forward minimization. -/
def IsMLIOFeasible [DecidableEq (n → ℝ)] (X : Finset (n → ℝ)) (Ω : Set (n → ℝ))
    (X_part : Fin L → Finset (n → ℝ)) (x c : Fin L → (n → ℝ)) : Prop :=
  IsIndexedMLIOFeasible X Ω X_part x c

lemma isMLIOFeasible_def [DecidableEq (n → ℝ)] (X : Finset (n → ℝ)) (Ω : Set (n → ℝ))
    (X_part : Fin L → Finset (n → ℝ)) (x c : Fin L → (n → ℝ)) :
    IsMLIOFeasible X Ω X_part x c =
      ((∀ l : Fin L, IsForwardMinOptimal Ω (c l) (x l)) ∧
        ProbabilityTheory.IsClusterPartition X Finset.univ X_part ∧
        (∀ l : Fin L, c l = 0 ↔ Ω = Set.univ)) := rfl

@[simp, grind =]
lemma isMLIOFeasible_iff [DecidableEq (n → ℝ)] (X : Finset (n → ℝ)) (Ω : Set (n → ℝ))
    (X_part : Fin L → Finset (n → ℝ)) (x c : Fin L → (n → ℝ)) :
    IsMLIOFeasible X Ω X_part x c ↔
      (∀ l : Fin L, IsForwardMinOptimal Ω (c l) (x l)) ∧
        ProbabilityTheory.IsClusterPartition X Finset.univ X_part ∧
        (∀ l : Fin L, c l = 0 ↔ Ω = Set.univ) := Iff.rfl

/-- Finite-set `MLIO` optimality using dual-consistent forward minimization. -/
def IsMLIOOptimal [DecidableEq (n → ℝ)] (d : (n → ℝ) → (n → ℝ) → ℝ) (X : Finset (n → ℝ))
    (Ω : Set (n → ℝ)) (X_part : Fin L → Finset (n → ℝ)) (x c : Fin L → (n → ℝ)) : Prop :=
  IsIndexedMLIOOptimal d X id Ω X_part x c

lemma isMLIOOptimal_def [DecidableEq (n → ℝ)] (d : (n → ℝ) → (n → ℝ) → ℝ)
    (X : Finset (n → ℝ)) (Ω : Set (n → ℝ))
    (X_part : Fin L → Finset (n → ℝ)) (x c : Fin L → (n → ℝ)) :
    IsMLIOOptimal d X Ω X_part x c =
      (IsMLIOFeasible X Ω X_part x c ∧
        ∀ (X_part' : Fin L → Finset (n → ℝ)) (x' c' : Fin L → (n → ℝ)),
          IsMLIOFeasible X Ω X_part' x' c' → mlioObj d X_part x ≤ mlioObj d X_part' x') := rfl

@[simp, grind =]
lemma isMLIOOptimal_iff [DecidableEq (n → ℝ)] (d : (n → ℝ) → (n → ℝ) → ℝ)
    (X : Finset (n → ℝ)) (Ω : Set (n → ℝ))
    (X_part : Fin L → Finset (n → ℝ)) (x c : Fin L → (n → ℝ)) :
    IsMLIOOptimal d X Ω X_part x c ↔
      IsMLIOFeasible X Ω X_part x c ∧
        ∀ (X_part' : Fin L → Finset (n → ℝ)) (x' c' : Fin L → (n → ℝ)),
          IsMLIOFeasible X Ω X_part' x' c' → mlioObj d X_part x ≤ mlioObj d X_part' x' := Iff.rfl

/-- Indexed `MLIO` feasibility using literal forward maximization (`IsForwardMaxOptimal`). -/
def IsIndexedMLIOMaxFeasible [DecidableEq κ] (S : Finset κ) (Ω : Set (n → ℝ))
    (X_part : Fin L → Finset κ) (x c : Fin L → (n → ℝ)) : Prop :=
  (∀ l : Fin L, IsForwardMaxOptimal Ω (c l) (x l)) ∧
    ProbabilityTheory.IsClusterPartition S Finset.univ X_part ∧
    (∀ l : Fin L, c l = 0 ↔ Ω = Set.univ)

/-- Indexed `MLIO` optimality using literal forward maximization (`IsForwardMaxOptimal`). -/
def IsIndexedMLIOMaxOptimal [DecidableEq κ] (d : (n → ℝ) → (n → ℝ) → ℝ) (S : Finset κ)
    (xObs : κ → (n → ℝ)) (Ω : Set (n → ℝ))
    (X_part : Fin L → Finset κ) (x c : Fin L → (n → ℝ)) : Prop :=
  IsIndexedMLIOMaxFeasible S Ω X_part x c ∧
    ∀ (X_part' : Fin L → Finset κ) (x' c' : Fin L → (n → ℝ)),
      IsIndexedMLIOMaxFeasible S Ω X_part' x' c' →
        indexedMlioObj d xObs X_part x ≤ indexedMlioObj d xObs X_part' x'

/-- Finite-set `MLIO` feasibility using literal forward maximization (`IsForwardMaxOptimal`). -/
def IsMLIOMaxFeasible [DecidableEq (n → ℝ)] (X : Finset (n → ℝ)) (Ω : Set (n → ℝ))
    (X_part : Fin L → Finset (n → ℝ)) (x c : Fin L → (n → ℝ)) : Prop :=
  IsIndexedMLIOMaxFeasible X Ω X_part x c

/-- Finite-set `MLIO` optimality using literal forward maximization (`IsForwardMaxOptimal`). -/
def IsMLIOMaxOptimal [DecidableEq (n → ℝ)] (d : (n → ℝ) → (n → ℝ) → ℝ) (X : Finset (n → ℝ))
    (Ω : Set (n → ℝ)) (X_part : Fin L → Finset (n → ℝ)) (x c : Fin L → (n → ℝ)) : Prop :=
  IsIndexedMLIOMaxOptimal d X id Ω X_part x c

/-- Indexed maximization `MLIO` feasibility with `c` equals minimization feasibility with `-c`. -/
@[simp]
theorem isIndexedMLIOMaxFeasible_iff_neg [DecidableEq κ] (S : Finset κ) (Ω : Set (n → ℝ))
    (X_part : Fin L → Finset κ) (x c : Fin L → (n → ℝ)) :
    IsIndexedMLIOMaxFeasible S Ω X_part x c ↔ IsIndexedMLIOFeasible S Ω X_part x (-c) := by
  simp [IsIndexedMLIOMaxFeasible, isIndexedMLIOFeasible_iff, Pi.neg_apply, neg_eq_zero]

/-- Maximization `MLIO` feasibility with `c` equals minimization feasibility with `-c`. -/
@[simp]
theorem isMLIOMaxFeasible_iff_neg [DecidableEq (n → ℝ)] (X : Finset (n → ℝ)) (Ω : Set (n → ℝ))
    (X_part : Fin L → Finset (n → ℝ)) (x c : Fin L → (n → ℝ)) :
    IsMLIOMaxFeasible X Ω X_part x c ↔ IsMLIOFeasible X Ω X_part x (-c) :=
  isIndexedMLIOMaxFeasible_iff_neg X Ω X_part x c

/-- Indexed maximization `MLIO` optimality with `c` equals minimization optimality with `-c`. -/
@[simp]
theorem isIndexedMLIOMaxOptimal_iff_neg [DecidableEq κ] (d : (n → ℝ) → (n → ℝ) → ℝ)
    (S : Finset κ) (xObs : κ → (n → ℝ)) (Ω : Set (n → ℝ))
    (X_part : Fin L → Finset κ) (x c : Fin L → (n → ℝ)) :
    IsIndexedMLIOMaxOptimal d S xObs Ω X_part x c ↔
      IsIndexedMLIOOptimal d S xObs Ω X_part x (-c) := by
  simp only [IsIndexedMLIOMaxOptimal, isIndexedMLIOOptimal_iff, isIndexedMLIOMaxFeasible_iff_neg]
  refine and_congr_right fun _ ↦ ⟨fun h X_part' x' c' hc' ↦ ?_, fun h X_part' x' c' hc' ↦ ?_⟩
  · exact h X_part' x' (-c') (by simpa using hc')
  · exact h X_part' x' (-c') hc'

/-- Maximization `MLIO` optimality with `c` equals minimization optimality with `-c`. -/
@[simp]
theorem isMLIOMaxOptimal_iff_neg [DecidableEq (n → ℝ)] (d : (n → ℝ) → (n → ℝ) → ℝ)
    (X : Finset (n → ℝ)) (Ω : Set (n → ℝ))
    (X_part : Fin L → Finset (n → ℝ)) (x c : Fin L → (n → ℝ)) :
    IsMLIOMaxOptimal d X Ω X_part x c ↔ IsMLIOOptimal d X Ω X_part x (-c) :=
  isIndexedMLIOMaxOptimal_iff_neg d X id Ω X_part x c

end MLIOPreds

section FeasibilityAndPartitions

variable {L : ℕ} {m n κ : Type*} [Fintype n]

/-- For every nonempty polyhedron `polyhedronOmega A b`, there exists `(z₀, c₀)` that is forward
minimal optimal on `polyhedronOmega A b` and satisfies `(c₀ = 0 ↔ polyhedronOmega A b = Set.univ)`.
-/
theorem exists_opt_pair_polyhedronOmega [Finite m] (A : Matrix m n ℝ) (b : m → ℝ)
    (hΩ : (polyhedronOmega A b).Nonempty) :
    ∃ z₀ c₀ : n → ℝ,
      IsForwardMinOptimal (polyhedronOmega A b) c₀ z₀ ∧
      (c₀ = 0 ↔ polyhedronOmega A b = Set.univ) := by
  let _ := Fintype.ofFinite m
  by_cases huniv : polyhedronOmega A b = Set.univ
  · obtain ⟨z₀, hz₀⟩ := hΩ
    exact ⟨z₀, 0, (isForwardMinOptimal_zero_iff _ _).mpr hz₀, by simp [huniv]⟩
  · obtain ⟨c₀, _, z₀, _, hfeas, hc₀⟩ :=
      exists_isIOFeasible_of_nonempty_ne_univ A b (∅ : Finset (n → ℝ)) hΩ huniv
    exact ⟨z₀, c₀, IsIOFeasible.isForwardMinOptimal hfeas, iff_of_false hc₀ huniv⟩

/-- Clusterwise `IO` solutions matching `(c l = 0 ↔ Ω = Set.univ)` yield `MLIO` feasibility. -/
theorem isIndexedMLIOFeasible_of_forall_isIndexedIOFeasible [Fintype m] [DecidableEq κ]
    {A : Matrix m n ℝ} {b : m → ℝ} {S : Finset κ} {xObs : κ → (n → ℝ)}
    {X_part : Fin L → Finset κ} {x c : Fin L → (n → ℝ)} {y : Fin L → (m → ℝ)}
    {E : Fin L → (κ → (n → ℝ))}
    (hpart : ProbabilityTheory.IsClusterPartition S Finset.univ X_part)
    (hio : ∀ l : Fin L, IsIndexedIOFeasible A b (X_part l) xObs (c l) (y l) (x l) (E l))
    (hc : ∀ l : Fin L, c l = 0 ↔ polyhedronOmega A b = Set.univ) :
    IsIndexedMLIOFeasible S (polyhedronOmega A b) X_part x c :=
  ⟨fun l ↦ (hio l).isForwardMinOptimal, hpart, hc⟩

/-- Under Slater (`polyhedronOmega A b ≠ Set.univ`), clusterwise `IO` gives `MLIO` feasibility. -/
theorem isIndexedMLIOFeasible_of_forall_isIndexedIOFeasible_of_slater [Fintype m] [DecidableEq κ]
    {A : Matrix m n ℝ} {b : m → ℝ} {S : Finset κ} {xObs : κ → (n → ℝ)}
    {X_part : Fin L → Finset κ} {x c : Fin L → (n → ℝ)} {y : Fin L → (m → ℝ)}
    {E : Fin L → (κ → (n → ℝ))}
    (hslater : ∃ x₀ : n → ℝ, ∀ i, b i < (A *ᵥ x₀) i)
    (hne : polyhedronOmega A b ≠ Set.univ)
    (hpart : ProbabilityTheory.IsClusterPartition S Finset.univ X_part)
    (hio : ∀ l : Fin L, IsIndexedIOFeasible A b (X_part l) xObs (c l) (y l) (x l) (E l)) :
    IsIndexedMLIOFeasible S (polyhedronOmega A b) X_part x c :=
  isIndexedMLIOFeasible_of_forall_isIndexedIOFeasible hpart hio fun l ↦
    iff_of_false ((hio l).cost_ne_zero_of_slater hslater) hne

/-- Set `\bP_L(S)` of all `L`-cluster partitions of `S : Finset κ`. -/
def indexedAllPartitions [DecidableEq κ] (S : Finset κ) (L : ℕ) : Set (Fin L → Finset κ) :=
  {X_part | ProbabilityTheory.IsClusterPartition S Finset.univ X_part}

/-- Set `\hat{\Psi}_L` of partitions realized by feasible indexed `MLIO` solutions. -/
def indexedMlioProjectedPartitions [DecidableEq κ] (S : Finset κ) (Ω : Set (n → ℝ)) (L : ℕ) :
    Set (Fin L → Finset κ) :=
  {X_part | ∃ x c, IsIndexedMLIOFeasible S Ω X_part x c}

/-- Set `\bP_L(X)` of all `L`-cluster partitions of `X : Finset (n → ℝ)`. -/
def allPartitions [DecidableEq (n → ℝ)] (X : Finset (n → ℝ)) (L : ℕ) :
    Set (Fin L → Finset (n → ℝ)) := indexedAllPartitions X L

/-- Set `\hat{\Psi}_L` of partitions realized by feasible `MLIO` solutions. -/
def mlioProjectedPartitions [DecidableEq (n → ℝ)] (X : Finset (n → ℝ)) (Ω : Set (n → ℝ))
    (L : ℕ) : Set (Fin L → Finset (n → ℝ)) := indexedMlioProjectedPartitions X Ω L

/-- Every `L`-partition of `S` extends to a feasible solution of indexed `MLIO` for any
nonempty polyhedron `polyhedronOmega A b`. -/
theorem exists_isIndexedMLIOFeasible_of_partition [Finite m] [DecidableEq κ]
    (A : Matrix m n ℝ) (b : m → ℝ) (S : Finset κ)
    (hΩ : (polyhedronOmega A b).Nonempty)
    {X_part : Fin L → Finset κ}
    (hpart : ProbabilityTheory.IsClusterPartition S Finset.univ X_part) :
    ∃ x c : Fin L → (n → ℝ), IsIndexedMLIOFeasible S (polyhedronOmega A b) X_part x c := by
  obtain ⟨z₀, c₀, hopt, hc⟩ := exists_opt_pair_polyhedronOmega A b hΩ
  exact ⟨fun _ ↦ z₀, fun _ ↦ c₀, fun _ ↦ hopt, hpart, fun _ ↦ hc⟩

/-- Every `L`-partition of `X` extends to a feasible solution of `MLIO(X, \Omega, L)` for any
nonempty polyhedron `polyhedronOmega A b`. -/
theorem exists_isMLIOFeasible_of_partition [Finite m] [DecidableEq (n → ℝ)]
    (A : Matrix m n ℝ) (b : m → ℝ) (X : Finset (n → ℝ))
    (hΩ : (polyhedronOmega A b).Nonempty)
    {X_part : Fin L → Finset (n → ℝ)}
    (hpart : ProbabilityTheory.IsClusterPartition X Finset.univ X_part) :
    ∃ x c : Fin L → (n → ℝ), IsMLIOFeasible X (polyhedronOmega A b) X_part x c :=
  exists_isIndexedMLIOFeasible_of_partition A b X hΩ hpart

/-- Every `L`-partition of `X` extends to maximization `MLIO` feasibility when `Ω` is nonempty. -/
theorem exists_isMLIOMaxFeasible_of_partition [Finite m] [DecidableEq (n → ℝ)]
    (A : Matrix m n ℝ) (b : m → ℝ) (X : Finset (n → ℝ))
    (hΩ : (polyhedronOmega A b).Nonempty)
    {X_part : Fin L → Finset (n → ℝ)}
    (hpart : ProbabilityTheory.IsClusterPartition X Finset.univ X_part) :
    ∃ x c : Fin L → (n → ℝ), IsMLIOMaxFeasible X (polyhedronOmega A b) X_part x c := by
  obtain ⟨x, c, hfeas⟩ := exists_isMLIOFeasible_of_partition A b X hΩ hpart
  exact ⟨x, -c, (isMLIOMaxFeasible_iff_neg X (polyhedronOmega A b) X_part x (-c)).mpr
    (by simpa using hfeas)⟩

/-- Realizable indexed `MLIO` partitions equal all `L`-partitions for nonempty polyhedra. -/
theorem indexedMlioProjectedPartitions_eq_allPartitions [Finite m] [DecidableEq κ]
    (A : Matrix m n ℝ) (b : m → ℝ) (S : Finset κ) (L : ℕ)
    (hΩ : (polyhedronOmega A b).Nonempty) :
    indexedMlioProjectedPartitions S (polyhedronOmega A b) L = indexedAllPartitions S L := by
  ext X_part
  refine ⟨fun ⟨_, _, _, hpart, _⟩ ↦ hpart, fun hpart ↦ ?_⟩
  exact exists_isIndexedMLIOFeasible_of_partition A b S hΩ hpart

/-- Realizable finite-set `MLIO` partitions equal all `L`-partitions for nonempty polyhedra. -/
theorem mlioProjectedPartitions_eq_allPartitions [Finite m] [DecidableEq (n → ℝ)]
    (A : Matrix m n ℝ) (b : m → ℝ) (X : Finset (n → ℝ)) (L : ℕ)
    (hΩ : (polyhedronOmega A b).Nonempty) :
    mlioProjectedPartitions X (polyhedronOmega A b) L = allPartitions X L :=
  indexedMlioProjectedPartitions_eq_allPartitions A b X L hΩ

/-- Feasibility of indexed `MLIO` for every nonempty polyhedron `polyhedronOmega A b` and `0 < L`.
-/
theorem exists_isIndexedMLIOFeasible [Finite m] [DecidableEq κ]
    (A : Matrix m n ℝ) (b : m → ℝ) (S : Finset κ) {L : ℕ} (hL : 0 < L)
    (hΩ : (polyhedronOmega A b).Nonempty) :
    ∃ (X_part : Fin L → Finset κ) (x c : Fin L → (n → ℝ)),
      IsIndexedMLIOFeasible S (polyhedronOmega A b) X_part x c := by
  let l₀ : Fin L := ⟨0, hL⟩
  let X_part : Fin L → Finset κ := fun l ↦ if l = l₀ then S else ∅
  have hpart : ProbabilityTheory.IsClusterPartition S Finset.univ X_part := by
    rw [ProbabilityTheory.isClusterPartition_iff]
    refine ⟨Finset.ext fun k ↦ ?_, fun l₁ _ l₂ _ hne ↦ ?_⟩
    · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, X_part]
      refine ⟨fun ⟨l, hl⟩ ↦ ?_, fun hk ↦ ⟨l₀, by simpa using hk⟩⟩
      split_ifs at hl with heq
      · exact hl
      · exact absurd hl (Finset.notMem_empty k)
    · dsimp only [Function.onFun, X_part]
      by_cases h1 : l₁ = l₀
      · have h2 : l₂ ≠ l₀ := fun h2 ↦ hne (h1.trans h2.symm)
        simp [h1, h2]
      · simp [h1]
  obtain ⟨x, c, hfeas⟩ := exists_isIndexedMLIOFeasible_of_partition A b S hΩ hpart
  exact ⟨X_part, x, c, hfeas⟩

/-- Feasibility of `MLIO(X, \Omega, L)` for every nonempty polyhedron `polyhedronOmega A b` and
`0 < L`. -/
theorem exists_isMLIOFeasible [Finite m] [DecidableEq (n → ℝ)]
    (A : Matrix m n ℝ) (b : m → ℝ) (X : Finset (n → ℝ)) {L : ℕ} (hL : 0 < L)
    (hΩ : (polyhedronOmega A b).Nonempty) :
    ∃ (X_part : Fin L → Finset (n → ℝ)) (x c : Fin L → (n → ℝ)),
      IsMLIOFeasible X (polyhedronOmega A b) X_part x c :=
  exists_isIndexedMLIOFeasible A b X hL hΩ

/-- Feasibility of maximization `MLIO` for every nonempty polyhedron and `0 < L`. -/
theorem exists_isMLIOMaxFeasible [Finite m] [DecidableEq (n → ℝ)]
    (A : Matrix m n ℝ) (b : m → ℝ) (X : Finset (n → ℝ)) {L : ℕ} (hL : 0 < L)
    (hΩ : (polyhedronOmega A b).Nonempty) :
    ∃ (X_part : Fin L → Finset (n → ℝ)) (x c : Fin L → (n → ℝ)),
      IsMLIOMaxFeasible X (polyhedronOmega A b) X_part x c := by
  obtain ⟨X_part, x, c, hfeas⟩ := exists_isMLIOFeasible A b X hL hΩ
  exact ⟨X_part, x, -c, (isMLIOMaxFeasible_iff_neg X (polyhedronOmega A b) X_part x (-c)).mpr
    (by simpa using hfeas)⟩

/-- Sharpness of `0 < L`: for `L = 0` and nonempty `X`, `MLIO(X, \Omega, 0)` is infeasible. -/
theorem exists_nonempty_not_isMLIOFeasible_zero [DecidableEq (n → ℝ)]
    (Ω : Set (n → ℝ)) {X : Finset (n → ℝ)} (hX : X.Nonempty) :
    ¬ ∃ (X_part : Fin 0 → Finset (n → ℝ)) (x c : Fin 0 → (n → ℝ)),
      IsMLIOFeasible X Ω X_part x c := by
  rintro ⟨X_part, x, c, -, hpart, -⟩
  obtain ⟨u, hu⟩ := hX
  rw [← hpart.biUnion_eq, Finset.mem_biUnion] at hu
  obtain ⟨l, -⟩ := hu
  exact Fin.elim0 l

end FeasibilityAndPartitions

section Attainment

private lemma exists_isMinOn_closed_of_coercive {κ n : Type*}
    {d : (n → ℝ) → (n → ℝ) → ℝ} (hd_cont : ∀ x, Continuous fun z ↦ d z x)
    (hd_nonneg : ∀ z x, 0 ≤ d z x)
    (hd_coercive : ∀ x, Filter.Tendsto (fun z ↦ d z x) (Filter.cocompact (n → ℝ)) Filter.atTop)
    (s : Finset κ) (xObs : κ → (n → ℝ)) {C : Set (n → ℝ)}
    (hC_closed : IsClosed C) (hC_ne : C.Nonempty) :
    ∃ z ∈ C, ∀ z' ∈ C, indexedClusterLoss d z s xObs ≤ indexedClusterLoss d z' s xObs := by
  obtain ⟨z₀, hz₀⟩ := hC_ne
  by_cases hs : s.Nonempty
  · obtain ⟨k₀, hk₀⟩ := hs
    let f : (n → ℝ) → ℝ := fun z ↦ indexedClusterLoss d z s xObs
    have hf_cont : Continuous f := by
      change Continuous fun z : n → ℝ ↦ ∑ k ∈ s, d z (xObs k)
      have := hd_cont
      fun_prop
    have hlim := (hd_coercive (xObs k₀)).eventually (Filter.eventually_ge_atTop (f z₀))
    have hcoerc : ∀ᶠ z in Filter.cocompact (n → ℝ) ⊓ Filter.principal C, f z₀ ≤ f z := by
      refine Filter.eventually_inf_principal.mpr ?_
      filter_upwards [hlim] with z hz _
      exact hz.trans (Finset.single_le_sum (fun k _ ↦ hd_nonneg z (xObs k)) hk₀)
    exact hf_cont.continuousOn.exists_isMinOn' hC_closed hz₀ hcoerc
  · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
    exact ⟨z₀, hz₀, fun z' _ ↦ by simp⟩

variable {m n κ : Type*} [Finite m] [Fintype n]

/-- **Global attainment of `MLIO` (indexed)**: for every nonempty polyhedron
`polyhedronOmega A b`, `0 < L`, and continuous nonnegative coercive `d`, indexed `MLIO` attains
a global minimum. -/
theorem exists_isIndexedMLIOOptimal_of_nonempty [DecidableEq κ]
    {d : (n → ℝ) → (n → ℝ) → ℝ} (hd_cont : ∀ x, Continuous fun z ↦ d z x)
    (hd_nonneg : ∀ z x, 0 ≤ d z x)
    (hd_coercive : ∀ x, Filter.Tendsto (fun z ↦ d z x) (Filter.cocompact (n → ℝ)) Filter.atTop)
    (A : Matrix m n ℝ) (b : m → ℝ) (S : Finset κ) (xObs : κ → (n → ℝ)) {L : ℕ} (hL : 0 < L)
    (hΩ : (polyhedronOmega A b).Nonempty) :
    ∃ (X_part : Fin L → Finset κ) (x c : Fin L → (n → ℝ)),
      IsIndexedMLIOOptimal d S xObs (polyhedronOmega A b) X_part x c := by
  classical
  let _ := Fintype.ofFinite m
  let Ω := polyhedronOmega A b
  let P_set : Set (Fin L → Finset κ) := indexedAllPartitions S L
  have hP_finite : P_set.Finite :=
    (Set.Finite.pi fun _ : Fin L ↦ Finset.finite_toSet S.powerset).subset fun X_part hpart l _ ↦
      Finset.mem_powerset.mpr (hpart.subset (Finset.mem_univ l))
  have hP_ne : P_set.Nonempty := by
    obtain ⟨X_part, _, _, _, hpart, _⟩ := exists_isIndexedMLIOFeasible A b S hL hΩ
    exact ⟨X_part, hpart⟩
  have hbest_for_part : ∀ X_part ∈ P_set,
      ∃ x c : Fin L → (n → ℝ),
        IsIndexedMLIOFeasible S Ω X_part x c ∧
        ∀ x' c' : Fin L → (n → ℝ), IsIndexedMLIOFeasible S Ω X_part x' c' →
          indexedMlioObj d xObs X_part x ≤ indexedMlioObj d xObs X_part x' := by
    intro X_part hpart
    by_cases huniv : Ω = Set.univ
    · have hex : ∀ l : Fin L, ∃ z : n → ℝ, ∀ z' : n → ℝ,
          indexedClusterLoss d z (X_part l) xObs ≤ indexedClusterLoss d z' (X_part l) xObs := by
        intro l
        obtain ⟨z, _, hz⟩ := exists_isMinOn_closed_of_coercive hd_cont hd_nonneg hd_coercive
          (X_part l) xObs isClosed_univ ⟨0, Set.mem_univ _⟩
        exact ⟨z, fun z' ↦ hz z' (Set.mem_univ z')⟩
      choose x hx using hex
      refine ⟨x, 0, ⟨fun l ↦ (isForwardMinOptimal_zero_iff Ω (x l)).mpr
        (huniv ▸ Set.mem_univ _), hpart, fun _ ↦ by simp [huniv]⟩, fun x' _ _ ↦ ?_⟩
      exact Finset.sum_le_sum fun l _ ↦ hx l (x' l)
    · have hfr_ne : (frontier Ω).Nonempty :=
        nonempty_frontier_polyhedronOmega_of_nonempty_ne_univ A b hΩ huniv
      have hex : ∀ l : Fin L, ∃ z ∈ frontier Ω, ∀ z' ∈ frontier Ω,
          indexedClusterLoss d z (X_part l) xObs ≤ indexedClusterLoss d z' (X_part l) xObs :=
        fun l ↦ exists_isMinOn_closed_of_coercive hd_cont hd_nonneg hd_coercive
          (X_part l) xObs isClosed_frontier hfr_ne
      choose x hx_mem hx_min using hex
      have hc_ex : ∀ l : Fin L, ∃ c : n → ℝ, c ≠ 0 ∧ IsForwardMinOptimal Ω c (x l) := fun l ↦ by
        have hmem := hx_mem l
        rw [← omegaOptSet_polyhedronOmega_eq_frontier] at hmem
        exact hmem.2
      choose c hc_ne hc_opt using hc_ex
      refine ⟨x, c, ⟨hc_opt, hpart, fun l ↦ iff_of_false (hc_ne l) huniv⟩, fun x' c' h' ↦ ?_⟩
      refine Finset.sum_le_sum fun l _ ↦ hx_min l (x' l) ?_
      rw [← omegaOptSet_polyhedronOmega_eq_frontier]
      exact ⟨(h'.1 l).mem, c' l, mt (h'.2.2 l).mp huniv, h'.1 l⟩
  let P_fin : Finset (Fin L → Finset κ) := hP_finite.toFinset
  have hP_fin_ne : P_fin.Nonempty := by
    obtain ⟨p, hp⟩ := hP_ne; exact ⟨p, hP_finite.mem_toFinset.mpr hp⟩
  let optX : (Fin L → Finset κ) → (Fin L → (n → ℝ)) := fun X_part ↦
    if h : X_part ∈ P_set then (hbest_for_part X_part h).choose else 0
  let optC : (Fin L → Finset κ) → (Fin L → (n → ℝ)) := fun X_part ↦
    if h : X_part ∈ P_set then (hbest_for_part X_part h).choose_spec.choose else 0
  obtain ⟨X_star, hX_star_mem, hX_star_min⟩ :=
    P_fin.exists_min_image (fun X_part ↦ indexedMlioObj d xObs X_part (optX X_part)) hP_fin_ne
  have hX_star_P : X_star ∈ P_set := hP_finite.mem_toFinset.mp hX_star_mem
  have hspec := (hbest_for_part X_star hX_star_P).choose_spec.choose_spec
  refine ⟨X_star, optX X_star, optC X_star, ?_, ?_⟩
  · simpa [optX, optC, hX_star_P, Ω] using hspec.1
  · intro X_part' x' c' h'
    have hP' : X_part' ∈ P_set := h'.2.1
    have hspec' := (hbest_for_part X_part' hP').choose_spec.choose_spec
    have h1 := hX_star_min X_part' (hP_finite.mem_toFinset.mpr hP')
    have h2 : indexedMlioObj d xObs X_part' (optX X_part') ≤
        indexedMlioObj d xObs X_part' x' := by simpa [optX, hP'] using hspec'.2 x' c' h'
    exact h1.trans h2

/-- **Global attainment of `MLIO`**: for every nonempty polyhedron `polyhedronOmega A b`,
`0 < L`, and continuous nonnegative coercive `d`, `MLIO(X, \Omega, L)` attains a global minimum.
-/
theorem exists_isMLIOOptimal_of_nonempty [DecidableEq (n → ℝ)]
    {d : (n → ℝ) → (n → ℝ) → ℝ} (hd_cont : ∀ x, Continuous fun z ↦ d z x)
    (hd_nonneg : ∀ z x, 0 ≤ d z x)
    (hd_coercive : ∀ x, Filter.Tendsto (fun z ↦ d z x) (Filter.cocompact (n → ℝ)) Filter.atTop)
    (A : Matrix m n ℝ) (b : m → ℝ) (X : Finset (n → ℝ)) {L : ℕ} (hL : 0 < L)
    (hΩ : (polyhedronOmega A b).Nonempty) :
    ∃ (X_part : Fin L → Finset (n → ℝ)) (x c : Fin L → (n → ℝ)),
      IsMLIOOptimal d X (polyhedronOmega A b) X_part x c :=
  exists_isIndexedMLIOOptimal_of_nonempty hd_cont hd_nonneg hd_coercive A b X id hL hΩ

end Attainment

section Reductions

lemma mlioObj_fin_one {n : Type*} (d : (n → ℝ) → (n → ℝ) → ℝ)
    (X_part : Fin 1 → Finset (n → ℝ)) (x : Fin 1 → (n → ℝ)) :
    mlioObj d X_part x = clusterLoss d (x 0) (X_part 0) := by simp [mlioObj_apply]

variable {L : ℕ} {κ n : Type*} [Fintype n]

/-- Unconstrained clustering reduction (`\Omega = \mathbb{R}^n`) for indexed `MLIO` feasibility.
-/
theorem isIndexedMLIOFeasible_univ_iff [DecidableEq κ] (S : Finset κ)
    (X_part : Fin L → Finset κ) (x c : Fin L → (n → ℝ)) :
    IsIndexedMLIOFeasible S Set.univ X_part x c ↔
      ProbabilityTheory.IsClusterPartition S Finset.univ X_part ∧ ∀ l : Fin L, c l = 0 := by
  refine ⟨fun ⟨_, hpart, hc⟩ ↦ ⟨hpart, fun l ↦ (hc l).mpr rfl⟩,
    fun ⟨hpart, hc⟩ ↦ ⟨fun l ↦ ?_, hpart, fun l ↦ by simp [hc l]⟩⟩
  rw [hc l, isForwardMinOptimal_zero_iff]; exact Set.mem_univ _

/-- Unconstrained clustering reduction (`Ω = Set.univ`) for finite-set `MLIO` feasibility. -/
theorem isMLIOFeasible_univ_iff [DecidableEq (n → ℝ)] (X : Finset (n → ℝ))
    (X_part : Fin L → Finset (n → ℝ)) (x c : Fin L → (n → ℝ)) :
    IsMLIOFeasible X Set.univ X_part x c ↔
      ProbabilityTheory.IsClusterPartition X Finset.univ X_part ∧ ∀ l : Fin L, c l = 0 :=
  isIndexedMLIOFeasible_univ_iff X X_part x c

/-- Unconstrained clustering reduction (`\Omega = \mathbb{R}^n`) for `MLIO` optimality. -/
theorem isMLIOOptimal_univ_iff [DecidableEq (n → ℝ)] (d : (n → ℝ) → (n → ℝ) → ℝ)
    (X : Finset (n → ℝ)) (X_part : Fin L → Finset (n → ℝ)) (x c : Fin L → (n → ℝ)) :
    IsMLIOOptimal d X Set.univ X_part x c ↔
      ProbabilityTheory.IsClusterPartition X Finset.univ X_part ∧
      (∀ l : Fin L, c l = 0) ∧
      ∀ (X_part' : Fin L → Finset (n → ℝ)) (x' : Fin L → (n → ℝ)),
        ProbabilityTheory.IsClusterPartition X Finset.univ X_part' →
          mlioObj d X_part x ≤ mlioObj d X_part' x' := by
  rw [isMLIOOptimal_iff, isMLIOFeasible_univ_iff]
  constructor
  · rintro ⟨⟨hpart, hc⟩, hmin⟩
    exact ⟨hpart, hc, fun X_part' x' hpart' ↦
      hmin X_part' x' 0 ((isMLIOFeasible_univ_iff X X_part' x' 0).mpr ⟨hpart', fun _ ↦ rfl⟩)⟩
  · rintro ⟨hpart, hc, hmin⟩
    exact ⟨⟨hpart, hc⟩, fun X_part' x' c' h' ↦
      hmin X_part' x' ((isMLIOFeasible_univ_iff X X_part' x' c').mp h').1⟩

lemma isClusterPartition_fin_one_iff [DecidableEq κ] (S : Finset κ) (X_part : Fin 1 → Finset κ) :
    ProbabilityTheory.IsClusterPartition S Finset.univ X_part ↔ X_part 0 = S := by
  rw [ProbabilityTheory.isClusterPartition_iff]
  refine ⟨fun ⟨hbi, _⟩ ↦ by simpa using hbi, fun h0 ↦ ⟨by simpa using h0, ?_⟩⟩
  intro l₁ _ l₂ _ hne; exact absurd (Subsingleton.elim l₁ l₂) hne

/-- Single-cluster reduction (`L = 1`) of `IsMLIOFeasible`. -/
theorem isMLIOFeasible_fin_one_iff [DecidableEq (n → ℝ)] (X : Finset (n → ℝ)) (Ω : Set (n → ℝ))
    (X_part : Fin 1 → Finset (n → ℝ)) (x c : Fin 1 → (n → ℝ)) :
    IsMLIOFeasible X Ω X_part x c ↔
      X_part 0 = X ∧ IsForwardMinOptimal Ω (c 0) (x 0) ∧ (c 0 = 0 ↔ Ω = Set.univ) := by
  rw [isMLIOFeasible_iff, isClusterPartition_fin_one_iff, Fin.forall_fin_one, Fin.forall_fin_one]
  tauto

/-- Single-cluster reduction (`L = 1`) of `IsMLIOOptimal`. -/
theorem isMLIOOptimal_fin_one_iff [DecidableEq (n → ℝ)] (d : (n → ℝ) → (n → ℝ) → ℝ)
    (X : Finset (n → ℝ)) (Ω : Set (n → ℝ))
    (X_part : Fin 1 → Finset (n → ℝ)) (x c : Fin 1 → (n → ℝ)) :
    IsMLIOOptimal d X Ω X_part x c ↔
      X_part 0 = X ∧ IsForwardMinOptimal Ω (c 0) (x 0) ∧ (c 0 = 0 ↔ Ω = Set.univ) ∧
      ∀ z' c' : n → ℝ, IsForwardMinOptimal Ω c' z' → (c' = 0 ↔ Ω = Set.univ) →
        clusterLoss d (x 0) X ≤ clusterLoss d z' X := by
  rw [isMLIOOptimal_iff, isMLIOFeasible_fin_one_iff]
  constructor
  · rintro ⟨⟨hX0, hopt, hc⟩, hmin⟩
    refine ⟨hX0, hopt, hc, fun z' c' hz' hc' ↦ ?_⟩
    have hfeas' : IsMLIOFeasible X Ω (fun _ ↦ X) (fun _ ↦ z') (fun _ ↦ c') :=
      (isMLIOFeasible_fin_one_iff X Ω _ _ _).mpr ⟨rfl, hz', hc'⟩
    simpa [mlioObj_fin_one, hX0] using hmin (fun _ ↦ X) (fun _ ↦ z') (fun _ ↦ c') hfeas'
  · rintro ⟨hX0, hopt, hc, hmin⟩
    refine ⟨⟨hX0, hopt, hc⟩, fun X_part' x' c' h' ↦ ?_⟩
    obtain ⟨hX0', hz', hc'⟩ := (isMLIOFeasible_fin_one_iff X Ω X_part' x' c').mp h'
    simpa [mlioObj_fin_one, hX0, hX0'] using hmin (x' 0) (c' 0) hz' hc'

end Reductions

end MLIOModel

end Papers.arxiv_2212_05201
