module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Pérez-Salinas, Radoica Draškić,
   Jordi Tura, Vedran Dunjko, "Reduce&chop: Shallow circuits for deeper problems",
   arXiv:2212.11862, https://arxiv.org/abs/2212.11862, DOI:
   https://doi.org/10.1103/PhysRevA.108.062423. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11862.Defs
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Optimal Low-CB-Rank Approximation, Examples, and Geometry (`arXiv:2212.11862`)

This module formalizes Section 3 and Appendix B of *"Reduce&chop: Shallow circuits for deeper
problems"* (`arXiv:2212.11862`), including:

1. Counterexamples showing two discrepancies in the literal statement of Lemma 3.1
   (`approx_cb_rank_state`, `main.tex:172-176`, Eq. (B2) `main.tex:662`):
   (a) the formula `√(1 - ∑_{i < K} |α_{π(i)}|²)` has an extra `1 -` under the square root
   (whereas Appendix B Eq. (B1), `main.tex:658`, derives `√(∑_{i < K} |α_{π(i)}|²)`);
   (b) restricting to states of `CB_ε`-rank `≤ K` for `ε > 0` allows `|φ⟩ = |ψ⟩` whenever
   `CB_ε(|ψ⟩) ≤ K`, whereas Appendix B (`main.tex:171, 654`) optimizes over exact `CB_0`-rank
   `≤ K` (`S^{(K)}`).
2. The repaired Lemma 3.1 (`isGreatest_overlap_cbRankAtMost`) via the triangle inequality,
   rearrangement inequality, and Cauchy–Schwarz inequality, plus the exact sorted-amplitude
   characterization of `cbRank ε ψ`.
3. The paper's concrete examples (`main.tex:180`): the uniform Hadamard state
   `H^{⊗ n}|0^n⟩` (`CB_0`-rank `2^n`, `CB_ε`-rank `⌈(1 - ε) 2^n⌉`) and the `n`-qubit GHZ state
   (`CB_0`-rank `2`).
4. The geometric properties of `K`-sparse states `cbRankSet K` and `approxCBRankSet ε K`
   (`main.tex:182`): ray decomposition at `K = 1`, union of `C(2^n, K)` coordinate-subspace
   spheres, empty interior in the unit sphere for `K < 2^n`, path-connectedness for `K ≥ 2`,
   and open spherical neighborhoods in `approxCBRankSet ε K` for `ε > 0`.

## Main results

* `Papers.arxiv_2212_11862.approx_cb_rank_literal_formula_false`
* `Papers.arxiv_2212_11862.approx_cb_rank_eps_condition_false`
* `Papers.arxiv_2212_11862.isGreatest_overlap_cbRankAtMost`
* `Papers.arxiv_2212_11862.cbRank_le_iff_topK_sum_ge`
* `Papers.arxiv_2212_11862.cbRank_zero_hadamardAllState`
* `Papers.arxiv_2212_11862.cbRank_hadamardAllState`
* `Papers.arxiv_2212_11862.cbRank_zero_ghzState`
* `Papers.arxiv_2212_11862.cbRankSet_one_eq`
* `Papers.arxiv_2212_11862.isPathConnected_cbRankSet`
* `Papers.arxiv_2212_11862.not_mem_interior_cbRankSet_sphere`
* `Papers.arxiv_2212_11862.sphere_ball_subset_approxCBRankSet`
-/

public section

namespace Papers.arxiv_2212_11862

open Cslib.Quantum Finset Matrix
open scoped ComplexInnerProductSpace

section OptimalApproximation

variable {ι : Type*} [Fintype ι]

/-- The set of the `K` basis elements `π(0), …, π(K - 1)` selected by an ordering `π`. -/
def topKFinset (π : Fin (Fintype.card ι) ≃ ι) (K : ℕ) : Finset ι :=
  (Finset.univ.filter fun i : Fin (Fintype.card ι) ↦ i.val < K).map π.toEmbedding

/-- Cardinality of `topKFinset π K` is `min K (Fintype.card ι)`. -/
theorem card_topKFinset (π : Fin (Fintype.card ι) ≃ ι) (K : ℕ) :
    (topKFinset π K).card = min K (Fintype.card ι) := by
  rw [topKFinset, Finset.card_map]
  have hbij : (Finset.univ.filter fun i : Fin (Fintype.card ι) ↦ i.val < K).card =
      (Finset.range (min K (Fintype.card ι))).card := by
    refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr (lt_min hi i.isLt)
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro k hk
      rw [Finset.mem_range, lt_min_iff] at hk
      exact ⟨⟨k, hk.2⟩, by simp [hk.1], rfl⟩
  rw [hbij, Finset.card_range]

/-- Measurement probability on `topKFinset π K` equals the partial sum of the first `K`
sorted squared amplitudes. -/
theorem measureProb_topKFinset (ψ : EuclideanSpace ℂ ι)
    (π : Fin (Fintype.card ι) ≃ ι) (K : ℕ) :
    measureProb ψ (topKFinset π K) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ i.val < K),
        ‖ψ.ofLp (π i)‖ ^ 2 := by
  rw [measureProb, topKFinset, Finset.sum_map]
  rfl

/-- The normalized truncated state `|ψ_K⟩ ∝ ∑_{i < K} α_{π(i)} |π(i)⟩`
(`approx_cb_rank_state`, `main.tex:174, 666`). -/
noncomputable def topKState (ψ : EuclideanSpace ℂ ι)
    (π : Fin (Fintype.card ι) ≃ ι) (K : ℕ) : EuclideanSpace ℂ ι :=
  normalizeTruncate (topKFinset π K) ψ

/-- Every finite-dimensional vector admits a bijection `π : Fin (card ι) ≃ ι` ordering its
squared amplitudes in descending order. -/
theorem exists_antitone_perm (ψ : EuclideanSpace ℂ ι) :
    ∃ π : Fin (Fintype.card ι) ≃ ι, Antitone (fun i ↦ ‖ψ.ofLp (π i)‖ ^ 2) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let f : Fin (Fintype.card ι) → ℝᵒᵈ := fun i ↦ OrderDual.toDual (‖ψ.ofLp (e i)‖ ^ 2)
  let p : Equiv.Perm (Fin (Fintype.card ι)) := Tuple.sort f
  refine ⟨p.trans e, ?_⟩
  intro i j hij
  exact Tuple.monotone_sort f hij

private theorem antitone_norm_of_antitone_sq {N : ℕ} {f : Fin N → ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hsq : Antitone (fun i ↦ (f i) ^ 2)) :
    Antitone f := by
  intro i j hij
  have h := hsq hij
  nlinarith [hf0 i, hf0 j]

/-- For a unit state `ψ` and descending ordering `π`, any nonempty prefix `K ≥ 1` has
strictly positive probability mass `∑_{i < K} |α_{π(i)}|² > 0`. -/
theorem topK_sum_pos {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    (π : Fin (Fintype.card ι) ≃ ι) (hπ : Antitone (fun i ↦ ‖ψ.ofLp (π i)‖ ^ 2))
    {K : ℕ} (hK1 : 1 ≤ K) :
    0 < ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ i.val < K),
      ‖ψ.ofLp (π i)‖ ^ 2 := by
  have hne : Nonempty ι := by
    obtain ⟨x, _⟩ := cbSupport_nonempty_of_norm_eq_one hψ
    exact ⟨x⟩
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  let i0 : Fin (Fintype.card ι) := ⟨0, hcard⟩
  have hi0_mem : i0 ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ i.val < K) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, i0]
    omega
  have hi0_pos : 0 < ‖ψ.ofLp (π i0)‖ ^ 2 := by
    by_contra hle
    push Not at hle
    have hzero : ∀ i : Fin (Fintype.card ι), ‖ψ.ofLp (π i)‖ ^ 2 = 0 := fun i ↦ by
      have h1 : ‖ψ.ofLp (π i)‖ ^ 2 ≤ ‖ψ.ofLp (π i0)‖ ^ 2 := hπ (Nat.zero_le i.val)
      have h2 : 0 ≤ ‖ψ.ofLp (π i)‖ ^ 2 := sq_nonneg _
      linarith
    have hsum : ∑ x : ι, ‖ψ.ofLp x‖ ^ 2 = 0 := by
      rw [← Equiv.sum_comp π]
      exact Finset.sum_eq_zero fun i _ ↦ hzero i
    have h1 : ∑ x : ι, ‖ψ.ofLp x‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
    linarith
  calc 0 < ‖ψ.ofLp (π i0)‖ ^ 2 := hi0_pos
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ i.val < K),
          ‖ψ.ofLp (π i)‖ ^ 2 :=
        Finset.single_le_sum (f := fun i : Fin (Fintype.card ι) ↦ ‖ψ.ofLp (π i)‖ ^ 2)
          (fun i _ ↦ sq_nonneg _) hi0_mem

/-- Upper bound in repaired Lemma 3.1 (`approx_cb_rank_state`, `main.tex:172-176`, proof
`app:proof`, `main.tex:654-660`): for every normalized state `φ` with at most `K` non-zero
computational-basis amplitudes, `|⟨ψ|φ⟩| ≤ √(∑_{i < K} |α_{π(i)}|²)`. -/
theorem norm_inner_le_sqrt_topK_sum (ψ : EuclideanSpace ℂ ι)
    (π : Fin (Fintype.card ι) ≃ ι) (hπ : Antitone (fun i ↦ ‖ψ.ofLp (π i)‖ ^ 2))
    {K : ℕ} {φ : EuclideanSpace ℂ ι} (hφ : HasCBRankAtMost K φ) :
    ‖inner ℂ ψ φ‖ ≤
      Real.sqrt (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ i.val < K),
        ‖ψ.ofLp (π i)‖ ^ 2) := by
  obtain ⟨σ, hσsq⟩ := exists_antitone_perm φ
  have hπn : Antitone (fun i ↦ ‖ψ.ofLp (π i)‖) :=
    antitone_norm_of_antitone_sq (fun _ ↦ norm_nonneg _) hπ
  have hσn : Antitone (fun i ↦ ‖φ.ofLp (σ i)‖) :=
    antitone_norm_of_antitone_sq (fun _ ↦ norm_nonneg _) hσsq
  -- Step 1: Triangle inequality (`main.tex:656`).
  have hstep1 : ‖inner ℂ ψ φ‖ ≤ ∑ x : ι, ‖ψ.ofLp x‖ * ‖φ.ofLp x‖ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    calc ‖∑ x : ι, φ.ofLp x * star (ψ.ofLp x)‖
        ≤ ∑ x : ι, ‖φ.ofLp x * star (ψ.ofLp x)‖ := norm_sum_le _ _
      _ = ∑ x : ι, ‖ψ.ofLp x‖ * ‖φ.ofLp x‖ := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [norm_mul, norm_star, mul_comm]
  -- Step 2: Rearrangement inequality (`main.tex:657`).
  have hmono : Monovary (fun i ↦ ‖ψ.ofLp (π i)‖) (fun i ↦ ‖φ.ofLp (σ i)‖) :=
    hπn.monovary hσn
  have hstep2 : ∑ x : ι, ‖ψ.ofLp x‖ * ‖φ.ofLp x‖ ≤
      ∑ i : Fin (Fintype.card ι), ‖ψ.ofLp (π i)‖ * ‖φ.ofLp (σ i)‖ := by
    let τ : Equiv.Perm (Fin (Fintype.card ι)) := π.trans σ.symm
    have hrearr := hmono.sum_mul_comp_perm_le_sum_mul (σ := τ)
    have hrew : ∑ i : Fin (Fintype.card ι), ‖ψ.ofLp (π i)‖ * ‖φ.ofLp (σ (τ i))‖ =
        ∑ x : ι, ‖ψ.ofLp x‖ * ‖φ.ofLp x‖ := by
      rw [← Equiv.sum_comp π]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [τ]
    rwa [hrew] at hrearr
  -- Step 3: Support truncation (`main.tex:657`).
  set s := Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ i.val < K)
  have htail_zero : ∀ i : Fin (Fintype.card ι), i ∉ s → ‖φ.ofLp (σ i)‖ = 0 := by
    intro i hi
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    by_contra hne
    have hpos : 0 < ‖φ.ofLp (σ i)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    let T := (Finset.univ.filter fun j : Fin (Fintype.card ι) ↦ j.val ≤ i.val).map σ.toEmbedding
    have hTsub : T ⊆ cbSupport φ := by
      intro x hx
      rw [Finset.mem_map] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [mem_cbSupport_iff]
      intro h0
      have h0' : φ.ofLp (σ j) = 0 := h0
      have hge : ‖φ.ofLp (σ i)‖ ≤ ‖φ.ofLp (σ j)‖ := hσn hj
      rw [h0', norm_zero] at hge
      linarith
    have hTcard : i.val + 1 ≤ T.card := by
      rw [Finset.card_map]
      have hbij : (Finset.univ.filter fun j : Fin (Fintype.card ι) ↦ j.val ≤ i.val).card =
          (Finset.range (i.val + 1)).card := by
        refine Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
        · intro j₁ _ j₂ _ h
          exact Fin.ext h
        · intro k hk
          rw [Finset.mem_range] at hk
          refine ⟨⟨k, by omega⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
      rw [hbij, Finset.card_range]
    have hcard_le := (Finset.card_le_card hTsub).trans hφ.card_cbSupport_le
    omega
  have hstep3 : ∑ i : Fin (Fintype.card ι), ‖ψ.ofLp (π i)‖ * ‖φ.ofLp (σ i)‖ =
      ∑ i ∈ s, ‖ψ.ofLp (π i)‖ * ‖φ.ofLp (σ i)‖ := by
    symm
    refine Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ ?_
    rw [htail_zero i hi, mul_zero]
  -- Step 4: Cauchy–Schwarz inequality (`main.tex:658`).
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ ‖ψ.ofLp (π i)‖) (fun i ↦ ‖φ.ofLp (σ i)‖)
  have hφ_sum : ∑ i ∈ s, ‖φ.ofLp (σ i)‖ ^ 2 = 1 := by
    have h1 : ∑ i ∈ s, ‖φ.ofLp (σ i)‖ ^ 2 = ∑ i : Fin (Fintype.card ι), ‖φ.ofLp (σ i)‖ ^ 2 := by
      refine Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ ?_
      rw [htail_zero i hi, zero_pow two_ne_zero]
    rw [h1, Equiv.sum_comp σ (fun x : ι ↦ ‖φ.ofLp x‖ ^ 2), ← EuclideanSpace.norm_sq_eq,
      hφ.norm_eq_one, one_pow]
  rw [hφ_sum, mul_one] at hcs
  have hsum_nonneg : 0 ≤ ∑ i ∈ s, ‖ψ.ofLp (π i)‖ * ‖φ.ofLp (σ i)‖ :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hstep4 : ∑ i ∈ s, ‖ψ.ofLp (π i)‖ * ‖φ.ofLp (σ i)‖ ≤
      Real.sqrt (∑ i ∈ s, ‖ψ.ofLp (π i)‖ ^ 2) := by
    rw [← Real.sqrt_sq hsum_nonneg]
    exact Real.sqrt_le_sqrt hcs
  exact (hstep1.trans hstep2).trans (hstep3.le.trans hstep4)

/-- The truncated state `topKState ψ π K` has norm `1` and at most `K` non-zero amplitudes
when `K ≥ 1` and `‖ψ‖ = 1`. -/
theorem hasCBRankAtMost_topKState {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    (π : Fin (Fintype.card ι) ≃ ι) (hπ : Antitone (fun i ↦ ‖ψ.ofLp (π i)‖ ^ 2))
    {K : ℕ} (hK1 : 1 ≤ K) :
    HasCBRankAtMost K (topKState ψ π K) := by
  have hpos : 0 < measureProb ψ (topKFinset π K) := by
    rw [measureProb_topKFinset]
    exact topK_sum_pos hψ π hπ hK1
  refine (hasCBRankAtMost_iff K (topKState ψ π K)).mpr ⟨norm_normalizeTruncate hpos, ?_⟩
  calc (cbSupport (topKState ψ π K)).card
      ≤ (topKFinset π K).card := Finset.card_le_card (cbSupport_normalizeTruncate_subset _ _)
    _ = min K (Fintype.card ι) := card_topKFinset π K
    _ ≤ K := min_le_left _ _

/-- Achievability in repaired Lemma 3.1 (`approx_cb_rank_state`, `main.tex:174, 666`):
`|⟨ψ|topKState ψ π K⟩| = √(∑_{i < K} |α_{π(i)}|²)`. -/
theorem norm_inner_topKState_eq {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    (π : Fin (Fintype.card ι) ≃ ι) (hπ : Antitone (fun i ↦ ‖ψ.ofLp (π i)‖ ^ 2))
    {K : ℕ} (hK1 : 1 ≤ K) :
    ‖inner ℂ ψ (topKState ψ π K)‖ =
      Real.sqrt (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ i.val < K),
        ‖ψ.ofLp (π i)‖ ^ 2) := by
  have hpos : 0 < measureProb ψ (topKFinset π K) := by
    rw [measureProb_topKFinset]
    exact topK_sum_pos hψ π hπ hK1
  rw [topKState, norm_inner_normalizeTruncate_eq hpos, measureProb_topKFinset]

/-- **Repaired Lemma 3.1 (`approx_cb_rank_state`, `main.tex:172-176`, `app:proof`)**:
For any unit state `ψ` sorted antitonely by `π` and any `K ≥ 1`, the maximum absolute overlap
`|⟨ψ|φ⟩|` over all normalized states `φ` with exact `CB_0`-rank at most `K` is
`√(∑_{i < K} |α_{π(i)}|²)` (correcting the `1 -` typo in `main.tex:173, 662`), attained by
`topKState ψ π K`. -/
theorem isGreatest_overlap_cbRankAtMost {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    (π : Fin (Fintype.card ι) ≃ ι) (hπ : Antitone (fun i ↦ ‖ψ.ofLp (π i)‖ ^ 2))
    {K : ℕ} (hK1 : 1 ≤ K) :
    IsGreatest {r : ℝ | ∃ φ : EuclideanSpace ℂ ι, HasCBRankAtMost K φ ∧ r = ‖inner ℂ ψ φ‖}
      (Real.sqrt (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ i.val < K),
        ‖ψ.ofLp (π i)‖ ^ 2)) := by
  refine ⟨⟨topKState ψ π K, hasCBRankAtMost_topKState hψ π hπ hK1,
    (norm_inner_topKState_eq hψ π hπ hK1).symm⟩, ?_⟩
  rintro r ⟨φ, hφ, rfl⟩
  exact norm_inner_le_sqrt_topK_sum ψ π hπ hφ

/-- Exact sorted-amplitude characterization of `cbRank ε ψ`: for `‖ψ‖ = 1`, `ε ≥ 0`, and
`K ≥ 1`, `cbRank ε ψ ≤ K` holds iff the top `K` squared amplitudes sum to at least `1 - ε`. -/
theorem cbRank_le_iff_topK_sum_ge {ε : ℝ} (hε : 0 ≤ ε) {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    (π : Fin (Fintype.card ι) ≃ ι) (hπ : Antitone (fun i ↦ ‖ψ.ofLp (π i)‖ ^ 2))
    {K : ℕ} (hK1 : 1 ≤ K) :
    cbRank ε ψ ≤ K ↔
      1 - ε ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ i.val < K),
        ‖ψ.ofLp (π i)‖ ^ 2 := by
  rw [cbRank_le_iff hε hψ, hasApproxCBRankAtMost_iff]
  set s := Finset.univ.filter (fun i : Fin (Fintype.card ι) ↦ i.val < K)
  have hs_nonneg : 0 ≤ ∑ i ∈ s, ‖ψ.ofLp (π i)‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  constructor
  · rintro ⟨φ, hφ, hfid⟩
    have hle := norm_inner_le_sqrt_topK_sum ψ π hπ hφ
    have hsq : fidelity ψ φ ≤ ∑ i ∈ s, ‖ψ.ofLp (π i)‖ ^ 2 := by
      rw [fidelity_eq_norm_inner_sq, ← Real.sq_sqrt hs_nonneg]
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    exact hfid.trans hsq
  · intro hge
    refine ⟨topKState ψ π K, hasCBRankAtMost_topKState hψ π hπ hK1, ?_⟩
    rw [fidelity_eq_norm_inner_sq, norm_inner_topKState_eq hψ π hπ hK1, Real.sq_sqrt hs_nonneg]
    exact hge

end OptimalApproximation

section Lemma31Counterexamples

/-- Concrete non-degenerate 1-qubit state `|ψ⟩ = √(3/4)|0⟩ + √(1/4)|1⟩` used to witness
the two statement discrepancies in Lemma 3.1 (`main.tex:172-176, 662`). -/
noncomputable def skewedOneQubitState : Qubits 1 :=
  WithLp.toLp 2 fun b ↦
    if b 0 then ((Real.sqrt (1 / 4 : ℝ) : ℝ) : ℂ) else ((Real.sqrt (3 / 4 : ℝ) : ℝ) : ℂ)

private theorem skewedOneQubitState_norm_sq_false :
    ‖skewedOneQubitState.ofLp (fun _ ↦ false)‖ ^ 2 = 3 / 4 := by
  have h : skewedOneQubitState.ofLp (fun _ ↦ false) = ((Real.sqrt (3 / 4 : ℝ) : ℝ) : ℂ) := by
    simp [skewedOneQubitState]
  rw [h, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]

private theorem skewedOneQubitState_norm_sq_true :
    ‖skewedOneQubitState.ofLp (fun _ ↦ true)‖ ^ 2 = 1 / 4 := by
  have h : skewedOneQubitState.ofLp (fun _ ↦ true) = ((Real.sqrt (1 / 4 : ℝ) : ℝ) : ℂ) := by
    simp [skewedOneQubitState]
  rw [h, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]

/-- `skewedOneQubitState` is a normalized pure quantum state (`‖ψ‖ = 1`). -/
theorem norm_skewedOneQubitState : ‖skewedOneQubitState‖ = 1 := by
  have hsq : ‖skewedOneQubitState‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcard : (Finset.univ : Finset (Fin 1 → Bool)) =
        {fun _ ↦ false, fun _ ↦ true} := by
      ext b
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hb : b 0
      · left; funext i; fin_cases i; exact hb
      · right; funext i; fin_cases i; exact hb
    have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦
      Bool.false_ne_true (congrFun h 0)
    rw [hcard, Finset.sum_pair hne, skewedOneQubitState_norm_sq_false,
      skewedOneQubitState_norm_sq_true]
    norm_num
  nlinarith [norm_nonneg skewedOneQubitState]

/-- Descending-amplitude bijection `Fin 2 ≃ (Fin 1 → Bool)` for `skewedOneQubitState`. -/
def skewedPerm : Fin (Fintype.card (Fin 1 → Bool)) ≃ (Fin 1 → Bool) :=
  { toFun := fun i _ ↦ decide (i.val = 1)
    invFun := fun b ↦ if b 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
    left_inv := fun i ↦ by
      fin_cases i <;> decide
    right_inv := fun b ↦ by
      funext j
      fin_cases j
      cases hb : b 0 <;> simp [hb] }

private theorem skewedPerm_zero : skewedPerm ⟨0, by decide⟩ = fun _ ↦ false := by
  funext j; rfl

private theorem skewedPerm_one : skewedPerm ⟨1, by decide⟩ = fun _ ↦ true := by
  funext j; rfl

private theorem antitone_skewedPerm :
    Antitone (fun i ↦ ‖skewedOneQubitState.ofLp (skewedPerm i)‖ ^ 2) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact le_rfl
  · change ‖skewedOneQubitState.ofLp (skewedPerm ⟨1, by decide⟩)‖ ^ 2 ≤
        ‖skewedOneQubitState.ofLp (skewedPerm ⟨0, by decide⟩)‖ ^ 2
    rw [skewedPerm_zero, skewedPerm_one, skewedOneQubitState_norm_sq_false,
      skewedOneQubitState_norm_sq_true]
    norm_num
  · exact absurd hij (by decide)
  · exact le_rfl

private theorem skewedPerm_top1_sum :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin 1 → Bool)) ↦ i.val < 1),
      ‖skewedOneQubitState.ofLp (skewedPerm i)‖ ^ 2 = 3 / 4 := by
  have hfilt : (Finset.univ.filter fun i : Fin (Fintype.card (Fin 1 → Bool)) ↦ i.val < 1) =
      {⟨0, by decide⟩} := by
    ext i
    fin_cases i <;> simp
  rw [hfilt, Finset.sum_singleton, skewedPerm_zero, skewedOneQubitState_norm_sq_false]

/-- **Counterexample to literal Lemma 3.1 (`approx_cb_rank_state`, `main.tex:173`, Eq. (B2)
`main.tex:662`)**: the literal maximum-overlap formula `√(1 - ∑_{i < K} |α_{π(i)}|²)` is false
on `|ψ⟩ = √(3/4)|0⟩ + √(1/4)|1⟩` with `K = 1`, where `√(1 - 3/4) = 1/2` is strictly exceeded
by the 1-sparse state `|0⟩` achieving `|⟨ψ|0⟩| = √(3/4) > 1/2`. -/
theorem approx_cb_rank_literal_formula_false :
    ∃ (ψ : Qubits 1) (π : Fin (Fintype.card (Fin 1 → Bool)) ≃ (Fin 1 → Bool))
      (φ : Qubits 1),
      ‖ψ‖ = 1 ∧ Antitone (fun i ↦ ‖ψ.ofLp (π i)‖ ^ 2) ∧ HasCBRankAtMost 1 φ ∧
        Real.sqrt (1 - ∑ i ∈ Finset.univ.filter (fun i ↦ i.val < 1),
          ‖ψ.ofLp (π i)‖ ^ 2) < ‖inner ℂ ψ φ‖ := by
  refine ⟨skewedOneQubitState, skewedPerm, ket (fun _ ↦ false),
    norm_skewedOneQubitState, antitone_skewedPerm, hasCBRankAtMost_ket _ le_rfl, ?_⟩
  have hov : ‖inner ℂ skewedOneQubitState (ket (fun _ ↦ false))‖ = Real.sqrt (3 / 4) := by
    rw [← inner_conj_symm, RCLike.norm_conj]
    simp only [ket, EuclideanSpace.inner_single_left, map_one, one_mul]
    have hsq := skewedOneQubitState_norm_sq_false
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  rw [skewedPerm_top1_sum, hov]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- **Counterexample to reading `CB_ε`-rank literally in Lemma 3.1 (`main.tex:173`)**:
with `ε = 1/4 > 0` and `K = 1`, `|ψ⟩ = √(3/4)|0⟩ + √(1/4)|1⟩` itself has `CB_{1/4}(|ψ⟩) = 1`,
so taking `|φ⟩ = |ψ⟩` yields overlap `1 > √(3/4)`, confirming that the optimization set is
exact `CB_0`-rank `≤ K` (`S^{(K)}`, `main.tex:171, 654`). -/
theorem approx_cb_rank_eps_condition_false :
    ∃ (ψ : Qubits 1) (π : Fin (Fintype.card (Fin 1 → Bool)) ≃ (Fin 1 → Bool))
      (φ : Qubits 1),
      ‖ψ‖ = 1 ∧ Antitone (fun i ↦ ‖ψ.ofLp (π i)‖ ^ 2) ∧
      ‖φ‖ = 1 ∧ cbRank (1 / 4 : ℝ) φ ≤ 1 ∧
      Real.sqrt (∑ i ∈ Finset.univ.filter (fun i ↦ i.val < 1),
        ‖ψ.ofLp (π i)‖ ^ 2) < ‖inner ℂ ψ φ‖ := by
  refine ⟨skewedOneQubitState, skewedPerm, skewedOneQubitState,
    norm_skewedOneQubitState, antitone_skewedPerm, norm_skewedOneQubitState, ?_, ?_⟩
  · rw [cbRank_le_iff (by norm_num) norm_skewedOneQubitState, hasApproxCBRankAtMost_iff]
    refine ⟨ket (fun _ ↦ false), hasCBRankAtMost_ket _ le_rfl, ?_⟩
    rw [fidelity_ket_right, skewedOneQubitState_norm_sq_false]
    norm_num
  · rw [skewedPerm_top1_sum, inner_self_eq_norm_sq_to_K, norm_skewedOneQubitState]
    simp only [one_pow, RCLike.ofReal_one, norm_one]
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

end Lemma31Counterexamples

section ConcreteExamples

/-- The uniform `n`-qubit superposition `H^{⊗ n} |0^n⟩ = 2^{-n/2} ∑_x |x⟩` (`main.tex:180`). -/
noncomputable def hadamardAllState (n : ℕ) : Qubits n :=
  WithLp.toLp 2 fun _ : Fin n → Bool ↦ (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ)

/-- Coordinate formula for `hadamardAllState n`. -/
@[simp] theorem hadamardAllState_apply (n : ℕ) (x : Fin n → Bool) :
    (hadamardAllState n).ofLp x = (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) := by
  rfl

/-- `hadamardAllState n` is normalized (`‖H^{⊗ n} |0^n⟩‖ = 1`). -/
theorem norm_hadamardAllState (n : ℕ) : ‖hadamardAllState n‖ = 1 := by
  have hsq : ‖hadamardAllState n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [hadamardAllState_apply, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n), Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  nlinarith [norm_nonneg (hadamardAllState n)]

/-- The uniform Hadamard state `H^{⊗ n} |0^n⟩` has exact `CB_0`-rank `2^n` (`main.tex:180`). -/
theorem cbRank_zero_hadamardAllState (n : ℕ) : cbRank 0 (hadamardAllState n) = 2 ^ n := by
  rw [cbRank_zero_eq_support_card (norm_hadamardAllState n)]
  have hsupp : cbSupport (hadamardAllState n) = Finset.univ := by
    ext x
    simp only [mem_cbSupport_iff, hadamardAllState_apply, Finset.mem_univ, iff_true, ne_eq,
      Complex.ofReal_eq_zero, inv_eq_zero]
    exact ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  rw [hsupp, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- For `0 ≤ ε < 1`, the `ε`-approximate `CB`-rank of `H^{⊗ n} |0^n⟩` is
`⌈(1 - ε) * 2^n⌉` (`main.tex:180`). -/
theorem cbRank_hadamardAllState (n : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    cbRank ε (hadamardAllState n) = Nat.ceil ((1 - ε) * (2 : ℝ) ^ n) := by
  let π : Fin (Fintype.card (Fin n → Bool)) ≃ (Fin n → Bool) := (Fintype.equivFin _).symm
  have hπ : Antitone (fun i ↦ ‖(hadamardAllState n).ofLp (π i)‖ ^ 2) := by
    intro i j _
    simp
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hsumK : ∀ K : ℕ,
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card (Fin n → Bool)) ↦ i.val < K),
        ‖(hadamardAllState n).ofLp (π i)‖ ^ 2 = ((min K (2 ^ n) : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    intro K
    rw [← measureProb_topKFinset, measureProb]
    simp only [hadamardAllState_apply, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n), Finset.sum_const, nsmul_eq_mul,
      card_topKFinset, hcard, div_eq_mul_inv]
  have hpos_ceil : 1 ≤ Nat.ceil ((1 - ε) * (2 : ℝ) ^ n) := by
    rw [Nat.one_le_iff_ne_zero, ne_eq, Nat.ceil_eq_zero, not_le]
    have h1 : 0 < 1 - ε := by linarith
    positivity
  have hceil_le : Nat.ceil ((1 - ε) * (2 : ℝ) ^ n) ≤ 2 ^ n := by
    refine Nat.ceil_le.mpr ?_
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    push_cast
    nlinarith
  apply le_antisymm
  · rw [cbRank_le_iff_topK_sum_ge hε0 (norm_hadamardAllState n) π hπ hpos_ceil, hsumK,
      min_eq_left hceil_le]
    rw [le_div_iff₀ (by positivity)]
    exact Nat.le_ceil _
  · refine Nat.ceil_le.mpr ?_
    have h1 : 1 ≤ cbRank ε (hadamardAllState n) := one_le_cbRank hε0 (norm_hadamardAllState n)
    have hge := (cbRank_le_iff_topK_sum_ge hε0 (norm_hadamardAllState n) π hπ h1).mp le_rfl
    rw [hsumK] at hge
    have hmin : ((min (cbRank ε (hadamardAllState n)) (2 ^ n) : ℕ) : ℝ) ≤
        (cbRank ε (hadamardAllState n) : ℝ) := by exact_mod_cast min_le_left _ _
    have hdiv : 1 - ε ≤ (cbRank ε (hadamardAllState n) : ℝ) / (2 : ℝ) ^ n :=
      hge.trans (div_le_div_of_nonneg_right hmin (by positivity))
    exact (le_div_iff₀ (by positivity)).mp hdiv

/-- The `n`-qubit GHZ state `(|0^n⟩ + |1^n⟩) / √2` (`main.tex:180`). -/
noncomputable def ghzState (n : ℕ) : Qubits n :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (fun _ : Fin n ↦ false) + ket (fun _ : Fin n ↦ true))

/-- Explicit linear-combination formula for `ghzState n`. -/
theorem ghzState_eq (n : ℕ) :
    ghzState n =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (fun _ : Fin n ↦ false) + ket (fun _ : Fin n ↦ true)) := by
  rfl

/-- For `n ≥ 1`, `ghzState n` has norm `1`. -/
theorem norm_ghzState {n : ℕ} (hn : 1 ≤ n) : ‖ghzState n‖ = 1 := by
  have hne : (fun _ : Fin n ↦ false) ≠ (fun _ : Fin n ↦ true) := fun h ↦
    Bool.false_ne_true (congrFun h ⟨0, by omega⟩)
  have hsq : ‖ghzState n‖ ^ 2 = 1 := by
    rw [ghzState, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
      Real.sq_sqrt (by norm_num)]
    have hsum : ‖ket (fun _ : Fin n ↦ false) + ket (fun _ : Fin n ↦ true)‖ ^ 2 = 2 := by
      have horth : inner ℂ (ket (fun _ : Fin n ↦ false)) (ket (fun _ : Fin n ↦ true)) = 0 := by
        rw [show inner ℂ (ket (fun _ : Fin n ↦ false)) (ket (fun _ : Fin n ↦ true)) =
            (ket (fun _ : Fin n ↦ true)).ofLp (fun _ : Fin n ↦ false) by
              simp only [ket, EuclideanSpace.inner_single_left, map_one, one_mul],
          ket_apply, ite_eq_right_iff]
        exact fun h ↦ absurd h hne
      rw [norm_add_sq (𝕜 := ℂ), horth, norm_ket, norm_ket]
      simp
      norm_num
    rw [hsum]
    norm_num
  nlinarith [norm_nonneg (ghzState n)]

/-- For `n ≥ 1`, the `n`-qubit GHZ state has exact `CB_0`-rank `2` (`main.tex:180`). -/
theorem cbRank_zero_ghzState {n : ℕ} (hn : 1 ≤ n) : cbRank 0 (ghzState n) = 2 := by
  have hne : (fun _ : Fin n ↦ false) ≠ (fun _ : Fin n ↦ true) := fun h ↦
    Bool.false_ne_true (congrFun h ⟨0, by omega⟩)
  rw [cbRank_zero_eq_support_card (norm_ghzState hn)]
  have hsupp : cbSupport (ghzState n) = {fun _ ↦ false, fun _ ↦ true} := by
    ext x
    simp only [mem_cbSupport_iff, ghzState, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul, ket_apply, Finset.mem_insert, Finset.mem_singleton]
    have hinv : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 := by
      simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    rw [mul_ne_zero_iff, and_iff_right hinv]
    by_cases h0 : x = fun _ ↦ false
    · subst h0; simp [hne]
    · by_cases h1 : x = fun _ ↦ true
      · subst h1; simp [hne.symm]
      · simp [h0, h1]
  rw [hsupp, Finset.card_pair hne]

end ConcreteExamples

section GeometryOfCBRankSets

variable {ι : Type*} [Fintype ι]

/-- The set `K_K` of normalized states with exact `CB_0`-rank at most `K` (`main.tex:182, 320`). -/
def cbRankSet (K : ℕ) : Set (EuclideanSpace ℂ ι) :=
  {ψ | HasCBRankAtMost K ψ}

/-- Membership characterization for `cbRankSet`. -/
theorem mem_cbRankSet_iff (K : ℕ) (ψ : EuclideanSpace ℂ ι) :
    ψ ∈ cbRankSet K ↔ HasCBRankAtMost K ψ := by
  rfl

/-- The set of normalized states with `ε`-approximate `CB`-rank at most `K` (`main.tex:182`). -/
def approxCBRankSet (ε : ℝ) (K : ℕ) : Set (EuclideanSpace ℂ ι) :=
  {ψ | ‖ψ‖ = 1 ∧ cbRank ε ψ ≤ K}

/-- At `K = 1`, `cbRankSet 1` consists precisely of unit-modulus scalar multiples of the
computational basis states (`main.tex:182`). -/
theorem cbRankSet_one_eq [DecidableEq ι] (ψ : EuclideanSpace ℂ ι) :
    ψ ∈ cbRankSet 1 ↔ ∃ x : ι, ∃ c : ℂ, ‖c‖ = 1 ∧ ψ = c • ket x := by
  constructor
  · intro hmem
    obtain ⟨hψ, hcard⟩ := (hasCBRankAtMost_iff 1 ψ).mp hmem
    have hpos : 1 ≤ (cbSupport ψ).card :=
      Finset.one_le_card.mpr (cbSupport_nonempty_of_norm_eq_one hψ)
    have h1 : (cbSupport ψ).card = 1 := le_antisymm hcard hpos
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
    refine ⟨x, ψ.ofLp x, ?_, ?_⟩
    · have hnorm : ‖ψ.ofLp x‖ ^ 2 = 1 := by
        have hmp := measureProb_cbSupport ψ
        rw [hx, hψ, one_pow, measureProb, Finset.sum_singleton] at hmp
        exact hmp
      nlinarith [norm_nonneg (ψ.ofLp x)]
    · ext y
      rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
      split_ifs with hy
      · rw [hy, mul_one]
      · rw [mul_zero]
        have hnot : y ∉ cbSupport ψ := by rw [hx, Finset.mem_singleton]; exact hy
        rwa [mem_cbSupport_iff, not_not] at hnot
  · rintro ⟨x, c, hc, rfl⟩
    have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
    refine (hasCBRankAtMost_iff 1 (c • ket x)).mpr
      ⟨by rw [norm_smul, hc, norm_ket, one_mul], ?_⟩
    rw [cbSupport_smul hc0, cbSupport_ket, Finset.card_singleton]

/-- For `K ≤ card ι`, `cbRankSet K` is the union of the unit spheres of the
`Nat.choose (card ι) K` coordinate `K`-subspaces (`main.tex:182`). -/
theorem cbRankSet_eq_iUnion_coordSubspaces {K : ℕ} (hK : K ≤ Fintype.card ι) :
    cbRankSet (ι := ι) K =
      ⋃ S ∈ Finset.powersetCard K (Finset.univ : Finset ι),
        {ψ : EuclideanSpace ℂ ι | ‖ψ‖ = 1 ∧ cbSupport ψ ⊆ S} := by
  ext ψ
  simp only [cbRankSet, hasCBRankAtMost_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
    Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨hψ, hcard⟩
    obtain ⟨S, hsub, hScard⟩ := Finset.exists_superset_card_eq hcard hK
    exact ⟨S, hScard, hψ, hsub⟩
  · rintro ⟨S, hScard, hψ, hsub⟩
    exact ⟨hψ, (Finset.card_le_card hsub).trans hScard.le⟩

private theorem joinedIn_cbRankSet_basis [DecidableEq ι] {K : ℕ} (hK : 2 ≤ K) (x y : ι) :
    JoinedIn (cbRankSet (ι := ι) K) (ket x) (ket y) := by
  by_cases hxy : x = y
  · subst hxy
    exact JoinedIn.refl (hasCBRankAtMost_ket x (by omega))
  · let γ : unitInterval → EuclideanSpace ℂ ι := fun t ↦
      ((Real.cos (Real.pi / 2 * (t : ℝ)) : ℝ) : ℂ) • ket x +
        ((Real.sin (Real.pi / 2 * (t : ℝ)) : ℝ) : ℂ) • ket y
    have hcont : Continuous γ := by
      unfold γ
      fun_prop
    refine ⟨{ toFun := γ, continuous_toFun := hcont, source' := ?_, target' := ?_ }, ?_⟩
    · simp [γ]
    · simp [γ]
    · intro t
      have horth : inner ℂ (ket x) (ket y) = 0 := by
        rw [show inner ℂ (ket x) (ket y) = (ket y).ofLp x by
              simp only [ket, EuclideanSpace.inner_single_left, map_one, one_mul],
          ket_apply, ite_eq_right_iff]
        exact fun h ↦ absurd h hxy
      have hnorm : ‖γ t‖ = 1 := by
        have hsq : ‖γ t‖ ^ 2 = 1 := by
          have hin : inner ℂ (((Real.cos (Real.pi / 2 * (t : ℝ)) : ℝ) : ℂ) • ket x)
              (((Real.sin (Real.pi / 2 * (t : ℝ)) : ℝ) : ℂ) • ket y) = 0 := by
            rw [inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
          rw [norm_add_sq (𝕜 := ℂ), hin, map_zero, mul_zero, add_zero,
            norm_smul, norm_smul, norm_ket, norm_ket, mul_one, mul_one,
            Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
        nlinarith [norm_nonneg (γ t)]
      refine (hasCBRankAtMost_iff K (γ t)).mpr ⟨hnorm, ?_⟩
      have hsub : cbSupport (γ t) ⊆ {x, y} := by
        intro z hz
        rw [mem_cbSupport_iff] at hz
        by_contra hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        apply hz
        simp [γ, ket_apply, hnot.1, hnot.2]
      exact (Finset.card_le_card hsub).trans ((Finset.card_le_two).trans hK)

private theorem joinedIn_cbRankSet_phase [DecidableEq ι] {K : ℕ} (hK : 1 ≤ K)
    (x : ι) {c : ℂ} (hc : ‖c‖ = 1) :
    JoinedIn (cbRankSet (ι := ι) K) (c • ket x) (ket x) := by
  let θ : ℝ := Complex.arg c
  have hcexp : c = Complex.exp ((θ : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I c
    rw [hc, Complex.ofReal_one, one_mul] at h
    exact h.symm
  let γ : unitInterval → EuclideanSpace ℂ ι := fun t ↦
    Complex.exp ((((1 - (t : ℝ)) * θ : ℝ) : ℂ) * Complex.I) • ket x
  have hcont : Continuous γ := by
    unfold γ
    fun_prop
  refine ⟨{ toFun := γ, continuous_toFun := hcont, source' := ?_, target' := ?_ }, ?_⟩
  · simp [γ, hcexp]
  · simp [γ]
  · intro t
    have hunit : ‖Complex.exp ((((1 - (t : ℝ)) * θ : ℝ) : ℂ) * Complex.I)‖ = 1 :=
      Complex.norm_exp_ofReal_mul_I _
    have hne : Complex.exp ((((1 - (t : ℝ)) * θ : ℝ) : ℂ) * Complex.I) ≠ 0 :=
      Complex.exp_ne_zero _
    refine (hasCBRankAtMost_iff K (γ t)).mpr ⟨?_, ?_⟩
    · dsimp only [γ]
      rw [norm_smul, hunit, norm_ket, mul_one]
    · dsimp only [γ]
      rw [cbSupport_smul hne, cbSupport_ket, Finset.card_singleton]
      exact hK

private theorem joinedIn_cbRankSet_to_phase_ket [DecidableEq ι] {K : ℕ}
    {ψ : EuclideanSpace ℂ ι} (hψ : ψ ∈ cbRankSet K) :
    ∃ x : ι, ∃ c : ℂ, ‖c‖ = 1 ∧ JoinedIn (cbRankSet (ι := ι) K) ψ (c • ket x) := by
  have hψ' : HasCBRankAtMost K ψ := hψ
  obtain ⟨x, hx⟩ := cbSupport_nonempty_of_norm_eq_one hψ'.norm_eq_one
  have hx0 : ψ.ofLp x ≠ 0 := (mem_cbSupport_iff ψ x).mp hx
  have hxpos : 0 < ‖ψ.ofLp x‖ := norm_pos_iff.mpr hx0
  let c : ℂ := ((‖ψ.ofLp x‖⁻¹ : ℝ) : ℂ) * ψ.ofLp x
  have hc : ‖c‖ = 1 := by
    simp only [c, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le), inv_mul_cancel₀ hxpos.ne']
  let raw : unitInterval → EuclideanSpace ℂ ι := fun t ↦
    (((1 - (t : ℝ)) : ℝ) : ℂ) • ψ + (((t : ℝ) : ℝ) : ℂ) • (c • ket x)
  have hraw_ne : ∀ t : unitInterval, raw t ≠ 0 := by
    intro t h0
    have hcoord : (raw t).ofLp x = 0 := by rw [h0]; rfl
    simp only [raw, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ket_apply, ↓reduceIte, mul_one, c] at hcoord
    have hfac : ((((1 - (t : ℝ)) : ℝ) : ℂ) +
        (((t : ℝ) : ℝ) : ℂ) * ((‖ψ.ofLp x‖⁻¹ : ℝ) : ℂ)) * ψ.ofLp x = 0 := by
      linear_combination hcoord
    rcases mul_eq_zero.mp hfac with hcoeff | hzero
    · have hre : (1 - (t : ℝ)) + (t : ℝ) * ‖ψ.ofLp x‖⁻¹ = 0 := by
        have h := congrArg Complex.re hcoeff
        simpa using h
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hpos1 : 0 < (1 - (t : ℝ)) + (t : ℝ) * ‖ψ.ofLp x‖⁻¹ := by
        by_cases ht : (t : ℝ) = 0
        · rw [ht]; norm_num
        · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht)
          have h2 : 0 < (t : ℝ) * ‖ψ.ofLp x‖⁻¹ := mul_pos htpos (inv_pos.mpr hxpos)
          linarith
      linarith
    · exact hx0 hzero
  let γ : unitInterval → EuclideanSpace ℂ ι := fun t ↦ normalizeVec (raw t)
  have hraw_cont : Continuous raw := by
    unfold raw
    fun_prop
  have hcont : Continuous γ := by
    have heq : γ = fun t ↦ (((‖raw t‖⁻¹ : ℝ) : ℂ)) • raw t := by
      funext t
      exact normalizeVec_eq_smul (raw t)
    rw [heq]
    have hsc : Continuous (fun t : unitInterval ↦ (((‖raw t‖⁻¹ : ℝ) : ℂ))) :=
      Complex.continuous_ofReal.comp
        (Continuous.inv₀ (continuous_norm.comp hraw_cont) fun t ↦
          norm_ne_zero_iff.mpr (hraw_ne t))
    exact hsc.smul hraw_cont
  refine ⟨x, c, hc, ⟨{ toFun := γ, continuous_toFun := hcont, source' := ?_, target' := ?_ }, ?_⟩⟩
  · have hraw0 : raw 0 = ψ := by simp [raw]
    change normalizeVec (raw 0) = ψ
    rw [hraw0, normalizeVec_of_norm_eq_one hψ'.norm_eq_one]
  · have hraw1 : raw 1 = c • ket x := by simp [raw]
    change normalizeVec (raw 1) = c • ket x
    rw [hraw1, normalizeVec_of_norm_eq_one (by rw [norm_smul, hc, norm_ket, mul_one])]
  · intro t
    refine (hasCBRankAtMost_iff K (γ t)).mpr ⟨norm_normalizeVec (hraw_ne t), ?_⟩
    have hsub : cbSupport (γ t) ⊆ cbSupport ψ := by
      refine (cbSupport_normalizeVec_subset (raw t)).trans ?_
      intro y hy
      rw [mem_cbSupport_iff] at hy
      by_contra hnot
      have hy0 : ψ.ofLp y = 0 := by rwa [mem_cbSupport_iff, not_not] at hnot
      have hyx : y ≠ x := fun h ↦ hnot (h ▸ hx)
      apply hy
      simp [raw, hy0, ket_apply, hyx]
    exact (Finset.card_le_card hsub).trans hψ'.card_cbSupport_le

/-- **Geometric connectedness (`main.tex:182`)**: for `K ≥ 2` and nonempty basis `ι`,
the set `cbRankSet K` of normalized states with `CB_0`-rank at most `K` is path-connected. -/
theorem isPathConnected_cbRankSet [Nonempty ι] {K : ℕ} (hK : 2 ≤ K) :
    IsPathConnected (cbRankSet (ι := ι) K) := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty ι›
  refine ⟨ket x₀, hasCBRankAtMost_ket x₀ (by omega), fun ψ hψ ↦ ?_⟩
  obtain ⟨x, c, hc, h1⟩ := joinedIn_cbRankSet_to_phase_ket hψ
  have h2 : JoinedIn (cbRankSet (ι := ι) K) (c • ket x) (ket x) :=
    joinedIn_cbRankSet_phase (by omega) x hc
  have h3 : JoinedIn (cbRankSet (ι := ι) K) (ket x) (ket x₀) :=
    joinedIn_cbRankSet_basis hK x x₀
  exact (h1.trans h2).trans h3 |>.symm

/-- **Empty spherical interior for `K < card ι` (`main.tex:182`)**: every spherical
neighborhood of any `ψ ∈ cbRankSet K` contains a normalized state of full support
(hence outside `cbRankSet K`). -/
theorem not_mem_interior_cbRankSet_sphere {K : ℕ} (hK : K < Fintype.card ι)
    {ψ : EuclideanSpace ℂ ι} (hψ : ψ ∈ cbRankSet K) {r : ℝ} (hr : 0 < r) :
    ∃ φ : EuclideanSpace ℂ ι, ‖φ‖ = 1 ∧ ‖φ - ψ‖ < r ∧ φ ∉ cbRankSet K := by
  classical
  set d : ℝ := (Fintype.card ι : ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le K) hK)
  let δ : ℝ := min (r / 4) (1 / 2) / Real.sqrt d
  have hδpos : 0 < δ := div_pos (lt_min (by linarith) (by norm_num)) (Real.sqrt_pos.mpr hd)
  let w : EuclideanSpace ℂ ι :=
    WithLp.toLp 2 fun x ↦ if ψ.ofLp x = 0 then (δ : ℂ) else 0
  have hw_norm : ‖w‖ ≤ δ * Real.sqrt d := by
    have hsq : ‖w‖ ^ 2 ≤ (δ * Real.sqrt d) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hd.le]
      calc ∑ x : ι, ‖w.ofLp x‖ ^ 2
          ≤ ∑ _x : ι, δ ^ 2 := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            simp only [w]
            split_ifs
            · simp [Complex.norm_real, Real.norm_of_nonneg hδpos.le]
            · simp [sq_nonneg δ]
        _ = d * δ ^ 2 := by simp [d]
        _ = δ ^ 2 * d := mul_comm _ _
    nlinarith [norm_nonneg w, mul_nonneg hδpos.le (Real.sqrt_nonneg d)]
  have hw_lt : ‖w‖ ≤ min (r / 4) (1 / 2) := by
    calc ‖w‖ ≤ δ * Real.sqrt d := hw_norm
      _ = min (r / 4) (1 / 2) := div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr hd))
  have hw_lt_half : ‖w‖ ≤ 1 / 2 := hw_lt.trans (min_le_right _ _)
  have hw_lt_r4 : ‖w‖ ≤ r / 4 := hw_lt.trans (min_le_left _ _)
  let v : EuclideanSpace ℂ ι := ψ + w
  have hψ' : HasCBRankAtMost K ψ := hψ
  have hv_ge : 1 / 2 ≤ ‖v‖ := by
    have htri : ‖ψ‖ ≤ ‖v‖ + ‖w‖ := by
      have h := norm_sub_le v w
      have hsub : v - w = ψ := add_sub_cancel_right ψ w
      rw [hsub] at h
      linarith
    linarith [hψ'.norm_eq_one]
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let φ : EuclideanSpace ℂ ι := normalizeVec v
  refine ⟨φ, norm_normalizeVec hv_ne, ?_, ?_⟩
  · have hnv : ‖φ - v‖ = |1 - ‖v‖| := by
      have hdiff : φ - v = ((((‖v‖⁻¹ : ℝ) - 1) : ℝ) : ℂ) • v := by
        rw [show φ = normalizeVec v from rfl, normalizeVec_eq_smul, Complex.ofReal_sub,
          Complex.ofReal_one, sub_smul, one_smul]
      rw [hdiff, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have hpos : 0 < ‖v‖ := by linarith
      calc |‖v‖⁻¹ - 1| * ‖v‖ = |(‖v‖⁻¹ - 1) * ‖v‖| := by
            rw [abs_mul, abs_of_pos hpos]
        _ = |1 - ‖v‖| := by
            rw [sub_mul, inv_mul_cancel₀ hpos.ne', one_mul]
    have habs : |1 - ‖v‖| ≤ ‖w‖ := by
      rw [abs_le]
      have h1 : ‖v‖ ≤ ‖ψ‖ + ‖w‖ := norm_add_le ψ w
      have h2 : ‖ψ‖ ≤ ‖v‖ + ‖w‖ := by
        have h := norm_sub_le v w
        rw [add_sub_cancel_right] at h
        linarith
      constructor <;> linarith [hψ'.norm_eq_one]
    calc ‖φ - ψ‖ = ‖(φ - v) + w‖ := by
          congr 1
          dsimp only [v]
          abel
      _ ≤ ‖φ - v‖ + ‖w‖ := norm_add_le _ _
      _ = |1 - ‖v‖| + ‖w‖ := by rw [hnv]
      _ ≤ ‖w‖ + ‖w‖ := by linarith
      _ ≤ r / 4 + r / 4 := by linarith
      _ < r := by linarith
  · intro hφmem
    have hφ' : HasCBRankAtMost K φ := hφmem
    have hfull : cbSupport φ = Finset.univ := by
      have hnv_ne : (((‖v‖⁻¹ : ℝ) : ℂ)) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (inv_ne_zero (by linarith))
      rw [show φ = (((‖v‖⁻¹ : ℝ) : ℂ)) • v from normalizeVec_eq_smul v, cbSupport_smul hnv_ne]
      ext x
      simp only [mem_cbSupport_iff, v, w, WithLp.ofLp_add, Pi.add_apply, Finset.mem_univ, iff_true]
      by_cases hx : ψ.ofLp x = 0
      · simp [hx, hδpos.ne']
      · simp [hx]
    have hcard := hφ'.card_cbSupport_le
    rw [hfull, Finset.card_univ] at hcard
    omega

/-- **Nonempty spherical interior of `approxCBRankSet ε K` (`main.tex:182`)**:
for any `ε > 0`, `K ≥ 1`, and basis state `|x⟩`, every unit state `φ` within Euclidean
distance `√ε` of `|x⟩` lies in `approxCBRankSet ε K`. -/
theorem sphere_ball_subset_approxCBRankSet [DecidableEq ι] {ε : ℝ} (hε : 0 < ε)
    {K : ℕ} (hK : 1 ≤ K) (x : ι) {φ : EuclideanSpace ℂ ι} (hφ : ‖φ‖ = 1)
    (hdist : ‖φ - ket x‖ ≤ Real.sqrt ε) :
    φ ∈ approxCBRankSet ε K := by
  refine ⟨hφ, (cbRank_le_iff hε.le hφ).mpr
    ((hasApproxCBRankAtMost_iff ε K φ).mpr ⟨ket x, hasCBRankAtMost_ket x hK, ?_⟩)⟩
  have hsq : ‖φ - ket x‖ ^ 2 ≤ ε := by
    calc ‖φ - ket x‖ ^ 2 ≤ (Real.sqrt ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist 2
      _ = ε := Real.sq_sqrt hε.le
  have hre : 1 - ‖φ - ket x‖ ^ 2 / 2 = RCLike.re (inner ℂ φ (ket x)) := by
    have hexp : ‖φ - ket x‖ ^ 2 = ‖φ‖ ^ 2 - 2 * RCLike.re (inner ℂ φ (ket x)) + ‖ket x‖ ^ 2 :=
      norm_sub_sq (𝕜 := ℂ) φ (ket x)
    rw [hφ, norm_ket] at hexp
    linarith
  by_cases hle2 : ‖φ - ket x‖ ^ 2 ≤ 2
  · have hnonneg : 0 ≤ 1 - ‖φ - ket x‖ ^ 2 / 2 := by linarith
    have hnorm_ge : 1 - ‖φ - ket x‖ ^ 2 / 2 ≤ ‖inner ℂ φ (ket x)‖ := by
      rw [hre]
      exact RCLike.re_le_norm (inner ℂ φ (ket x))
    have hfid_ge : (1 - ‖φ - ket x‖ ^ 2 / 2) ^ 2 ≤ fidelity φ (ket x) := by
      rw [fidelity_eq_norm_inner_sq]
      exact pow_le_pow_left₀ hnonneg hnorm_ge 2
    nlinarith [sq_nonneg (‖φ - ket x‖ ^ 2)]
  · have hfid0 : 0 ≤ fidelity φ (ket x) := fidelity_nonneg φ (ket x)
    linarith

end GeometryOfCBRankSets

end Papers.arxiv_2212_11862
