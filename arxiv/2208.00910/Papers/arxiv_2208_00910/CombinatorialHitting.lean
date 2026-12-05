module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Casadio Tarabusi, Massimo A.
   Picardello, "Spherical functions and spectrum of the Laplacian on semi-homogeneous trees",
   arXiv:2208.00910, https://arxiv.org/abs/2208.00910, DOI:
   https://doi.org/10.1007/s11118-025-10244-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SemiHomogeneousTree
public import Papers.arxiv_2208_00910.GeneralizedHitting
public import Papers.arxiv_2208_00910.RadialWalk

/-!
# Combinatorial Hitting Probabilities on Semi-Homogeneous Trees

Formalization of Sections 5.1–5.2 of Casadio Tarabusi and Picardello
(`arXiv:2208.00910v1`) under standard Lean axioms:
- **Nearest-neighbor kernels & walks**: `NearestNeighborKernel`, `isotropicLaplacianKernel`,
  `walkWeight`, `IsFirstVisitWalk`, `firstVisitWeight`, `walkProb`, and `firstVisitProb`.
- **Hitting probabilities**: `hittingProb`, path multiplicativity, step-1 recurrence, coupled
  parity equations, strict transience bound `F(u, v) < 1`, and exact `γ = 1` edge values.

## Source correspondence

`ArxiV-Semihomogeneous_spectra_2022-12-18.tex`:
`SubS:first_visit_probabilities`, `eq:F_as_a_series_of_first_visit_probabilities_at_time_n`,
`eq:multiplicativity_rule`, `eq:recurrence_relation_for_F`, `eq:F_for_homogeneous_trees`,
`eq:recurrence_relation_for_semihomogeneous_visit_probability-0`, and
`eq:recurrence_relation_for_semihomogeneous_visit_probability-2`.
-/

public section

namespace Papers.arxiv_2208_00910

open SimpleGraph

private lemma natSucc_real_pos (n : ℕ) : (0 : ℝ) < (n : ℝ) + 1 := by positivity

private lemma adj_even_dist_iff {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V)
    {x y : V} (hadj : G.Adj x y) : Even (G.dist o y) ↔ ¬ Even (G.dist o x) := by
  rcases hG.dist_eq_add_one_or_add_one_eq_of_adj o hadj with h | h <;>
    { simp only [h, Nat.even_iff]; omega }

/-! ### Combinatorial Hitting Probabilities on Trees (Sections 5.1–5.2) -/

section CombinatorialHittingProbabilities

/-- Nearest-neighbor Markov transition kernel `p(u, v)` on a locally finite graph `G`. -/
structure NearestNeighborKernel {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] where
  /-- One-step transition probability `p(u, v)`. -/
  prob : V → V → ℝ
  /-- Nonnegativity `0 ≤ p(u, v)`. -/
  nonneg : ∀ u v : V, 0 ≤ prob u v
  /-- Support condition: `p(u, v) ≠ 0 → G.Adj u v`. -/
  adj_of_ne_zero : ∀ {u v : V}, prob u v ≠ 0 → G.Adj u v
  /-- Stochasticity: `∑ v ∈ G.neighborFinset u, p(u, v) = 1`. -/
  sum_neighborFinset : ∀ u : V, ∑ v ∈ G.neighborFinset u, prob u v = 1

/-- Isotropic nearest-neighbor transition kernel `p(u, v) = 1/(deg u)` for `G.Adj u v`. -/
noncomputable def isotropicLaplacianKernel {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus) :
    NearestNeighborKernel G where
  prob u v := @ite _ (G.Adj u v) (Classical.propDecidable _) ((G.degree u : ℝ))⁻¹ 0
  nonneg _ _ := by split_ifs <;> positivity
  adj_of_ne_zero hne := by by_contra hadj; exact hne (ite_eq_right hadj)
  sum_neighborFinset u := by
    have hdeg_pos : (0 : ℝ) < G.degree u := by rw [h.degree_eq_degAt_add_one u]; positivity
    rw [Finset.sum_congr rfl fun v hv ↦ ite_eq_left ((mem_neighborFinset G u v).mp hv),
      Finset.sum_const, G.card_neighborFinset_eq_degree u, nsmul_eq_mul,
      mul_inv_cancel₀ hdeg_pos.ne']

@[simp]
theorem isotropicLaplacianKernel_apply {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus) (u v : V) :
    (isotropicLaplacianKernel h).prob u v =
      @ite _ (G.Adj u v) (Classical.propDecidable _) ((G.degree u : ℝ))⁻¹ 0 := by rfl

/-- Path probability weight of a finite walk `q : G.Walk u v` under `p`. -/
def walkWeight {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (p : NearestNeighborKernel G) : ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil => 1
  | u, _, @Walk.cons _ _ _ w _ _ q => p.prob u w * walkWeight p q

/-- Predicate that a walk `q : G.Walk u v` visits `v` for the first time at its endpoint. -/
def IsFirstVisitWalk {V : Type*} {G : SimpleGraph V} {u v : V} (q : G.Walk u v) : Prop :=
  ∀ i < q.length, q.getVert i ≠ v

/-- First-visit walk weight: equals `walkWeight p q` if `IsFirstVisitWalk q`, else `0`. -/
noncomputable def firstVisitWeight {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (p : NearestNeighborKernel G) {u v : V} (q : G.Walk u v) : ℝ :=
  @ite _ (IsFirstVisitWalk q) (Classical.propDecidable _) (walkWeight p q) 0

/-- `n`-step transition probability `p^{(n)}(u, v)`. -/
noncomputable def walkProb {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (p : NearestNeighborKernel G) : ℕ → V → V → ℝ
  | 0, u, v => @ite _ (u = v) (Classical.propDecidable _) 1 0
  | n + 1, u, v => ∑ w ∈ G.neighborFinset u, p.prob u w * walkProb G p n w v

/-- `n`-step first-visit probability `f^{(n)}(u, v)`. -/
noncomputable def firstVisitProb {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (p : NearestNeighborKernel G) : ℕ → V → V → ℝ
  | 0, u, v => @ite _ (u = v) (Classical.propDecidable _) 1 0
  | n + 1, u, v => @ite _ (u = v) (Classical.propDecidable _) 0
      (∑ w ∈ G.neighborFinset u, p.prob u w * firstVisitProb G p n w v)

@[simp]
private lemma firstVisitProb_zero_self {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (p : NearestNeighborKernel G) (u : V) : firstVisitProb G p 0 u u = 1 := ite_eq_left rfl

private lemma firstVisitProb_zero_ne {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (p : NearestNeighborKernel G) {u v : V} (h : u ≠ v) :
    firstVisitProb G p 0 u v = 0 := ite_eq_right h

@[simp]
private lemma firstVisitProb_succ_self {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (p : NearestNeighborKernel G) (n : ℕ) (u : V) : firstVisitProb G p (n + 1) u u = 0 :=
  ite_eq_left rfl

private lemma firstVisitProb_succ_ne {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (p : NearestNeighborKernel G) (n : ℕ) {u v : V} (h : u ≠ v) :
    firstVisitProb G p (n + 1) u v =
      ∑ w ∈ G.neighborFinset u, p.prob u w * firstVisitProb G p n w v := ite_eq_right h

private noncomputable def walkConsEquiv {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (u v : V) (n : ℕ) :
    (Σ w : G.neighborFinset u, {q : G.Walk w.1 v // q.length = n}) ≃
      {q : G.Walk u v // q.length = n + 1} where
  toFun x := ⟨Walk.cons ((mem_neighborFinset G u x.1.1).mp x.1.2) x.2.1, by simp [x.2.2]⟩
  invFun q := by
    rcases q with ⟨_ | ⟨hadj, q'⟩, hq⟩
    · exact absurd hq (by simp)
    · exact ⟨⟨_, (mem_neighborFinset G u _).mpr hadj⟩, ⟨q', by simpa using hq⟩⟩
  left_inv x := by cases x; rfl
  right_inv q := by rcases q with ⟨_ | _, hq⟩ <;> [simp at hq; rfl]

private noncomputable def walkZeroEquivUnit {V : Type*} (G : SimpleGraph V) (u : V) :
    {q : G.Walk u u // q.length = 0} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨.nil, rfl⟩
  left_inv q := by rcases q with ⟨_ | _, hq⟩ <;> [rfl; simp at hq]
  right_inv _ := rfl

private lemma finite_walk_length {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (n : ℕ) : ∀ u v : V, Finite {q : G.Walk u v // q.length = n} := by
  induction n with
  | zero =>
    intro u v; by_cases h : u = v
    · subst h; exact Finite.of_equiv Unit (walkZeroEquivUnit G u).symm
    · have : Subsingleton {q : G.Walk u v // q.length = 0} :=
        ⟨fun q _ ↦ absurd (Walk.eq_of_length_eq_zero q.2) h⟩
      exact Finite.of_subsingleton
  | succ n ih =>
    intro u v; have := fun w : G.neighborFinset u ↦ ih w.1 v
    exact Finite.of_equiv _ (walkConsEquiv G u v n)

/-- `walkProb G p n u v` equals the finite sum of `walkWeight p q` over length-`n` walks. -/
theorem walkProb_eq_tsum_walkWeight {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (p : NearestNeighborKernel G) (n : ℕ) : ∀ u v : V,
    walkProb G p n u v = ∑' q : {q : G.Walk u v // q.length = n}, walkWeight p q.1 := by
  induction n with
  | zero =>
    intro u v; by_cases huv : u = v
    · subst huv; rw [← (walkZeroEquivUnit G u).symm.tsum_eq (fun q ↦ walkWeight p q.1)]
      simp [walkProb, walkZeroEquivUnit, walkWeight]
    · have : IsEmpty {q : G.Walk u v // q.length = 0} :=
        ⟨fun q ↦ huv (Walk.eq_of_length_eq_zero q.2)⟩
      simp [walkProb, ite_eq_right huv]
  | succ n ih =>
    intro u v
    have := fun w : G.neighborFinset u ↦ finite_walk_length G n w.1 v
    have hsum_sig : Summable
        fun c : (Σ w : G.neighborFinset u, {q : G.Walk w.1 v // q.length = n}) ↦
          walkWeight p (walkConsEquiv G u v n c).1 := Summable.of_finite
    rw [← (walkConsEquiv G u v n).tsum_eq (fun q ↦ walkWeight p q.1),
      hsum_sig.tsum_sigma' (fun _ ↦ Summable.of_finite), tsum_fintype, walkProb,
      ← Finset.sum_coe_sort (G.neighborFinset u) (fun w ↦ p.prob u w * walkProb G p n w v)]
    refine Fintype.sum_congr _ _ fun w ↦ ?_
    change p.prob u w.1 * walkProb G p n w.1 v =
      ∑' q : {q : G.Walk w.1 v // q.length = n}, p.prob u w.1 * walkWeight p q.1
    rw [ih w.1 v, ← tsum_mul_left]

/-- `firstVisitProb G p n u v` equals the finite sum of `firstVisitWeight p q` over length-`n`
walks. -/
theorem firstVisitProb_eq_tsum_firstVisitWeight {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (p : NearestNeighborKernel G) (n : ℕ) : ∀ u v : V,
    firstVisitProb G p n u v =
      ∑' q : {q : G.Walk u v // q.length = n}, firstVisitWeight p q.1 := by
  induction n with
  | zero =>
    intro u v; by_cases huv : u = v
    · subst huv
      have hfv : IsFirstVisitWalk (G := G) (.nil : G.Walk u u) := fun i hi ↦ by simp at hi
      rw [← (walkZeroEquivUnit G u).symm.tsum_eq (fun q ↦ firstVisitWeight p q.1),
        firstVisitProb_zero_self]
      simp [walkZeroEquivUnit, firstVisitWeight, hfv, walkWeight]
    · have : IsEmpty {q : G.Walk u v // q.length = 0} :=
        ⟨fun q ↦ huv (Walk.eq_of_length_eq_zero q.2)⟩
      rw [firstVisitProb_zero_ne G p huv, tsum_empty]
  | succ n ih =>
    intro u v; by_cases huv : u = v
    · subst huv
      have h0 : ∀ q : {q : G.Walk u u // q.length = n + 1}, firstVisitWeight p q.1 = 0 := by
        rintro ⟨q, hq⟩; exact ite_eq_right (fun hf ↦ hf 0 (by rw [hq]; omega) (by simp))
      rw [firstVisitProb_succ_self]; simp [h0]
    · have := fun w : G.neighborFinset u ↦ finite_walk_length G n w.1 v
      have hsum_sig : Summable
          fun c : (Σ w : G.neighborFinset u, {q : G.Walk w.1 v // q.length = n}) ↦
            firstVisitWeight p (walkConsEquiv G u v n c).1 := Summable.of_finite
      rw [firstVisitProb_succ_ne G p n huv,
        ← (walkConsEquiv G u v n).tsum_eq (fun q ↦ firstVisitWeight p q.1),
        hsum_sig.tsum_sigma' (fun _ ↦ Summable.of_finite), tsum_fintype,
        ← Finset.sum_coe_sort (G.neighborFinset u)
          (fun w ↦ p.prob u w * firstVisitProb G p n w v)]
      refine Fintype.sum_congr _ _ fun w ↦ ?_
      rw [ih w.1 v, ← tsum_mul_left]; congr 1; ext ⟨q, _⟩
      have hadj : G.Adj u w.1 := (mem_neighborFinset G u w.1).mp w.2
      have hiff : IsFirstVisitWalk (Walk.cons hadj q) ↔ IsFirstVisitWalk q :=
        ⟨fun h i hi ↦ h (i + 1) (by simpa using Nat.add_lt_add_right hi 1),
         fun h i hi ↦ by
           cases i with
           | zero => simpa using huv
           | succ j => exact h j (by simpa using hi)⟩
      dsimp only [walkConsEquiv, Equiv.coe_fn_mk, firstVisitWeight]
      by_cases hf : IsFirstVisitWalk q
      · rw [ite_eq_left (hiff.mpr hf), ite_eq_left hf, walkWeight]
      · rw [ite_eq_right (mt hiff.mp hf), ite_eq_right hf, mul_zero]

/-- Nonnegativity of `firstVisitProb`. -/
theorem firstVisitProb_nonneg {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (p : NearestNeighborKernel G) : ∀ (n : ℕ) (u v : V), 0 ≤ firstVisitProb G p n u v
  | 0, u, v => by
    by_cases h : u = v
    · subst h; simp
    · rw [firstVisitProb_zero_ne G p h]
  | n + 1, u, v => by
    by_cases h : u = v
    · subst h; simp
    · rw [firstVisitProb_succ_ne G p n h]
      exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (p.nonneg u w) (firstVisitProb_nonneg G p n w v)

/-- Every partial sum of `firstVisitProb G p · u v` is at most `1`. -/
theorem sum_range_firstVisitProb_le_one {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (p : NearestNeighborKernel G) : ∀ (N : ℕ) (u v : V),
    ∑ n ∈ Finset.range N, firstVisitProb G p n u v ≤ 1
  | 0, _, _ => by simp
  | N + 1, u, v => by
    rw [Finset.sum_range_succ']
    by_cases huv : u = v
    · subst huv; simp [firstVisitProb_succ_self]
    · rw [firstVisitProb_zero_ne G p huv, add_zero]
      calc ∑ n ∈ Finset.range N, firstVisitProb G p (n + 1) u v
          = ∑ w ∈ G.neighborFinset u,
              p.prob u w * ∑ n ∈ Finset.range N, firstVisitProb G p n w v := by
            simp_rw [firstVisitProb_succ_ne G p _ huv, Finset.mul_sum]; exact Finset.sum_comm
        _ ≤ ∑ w ∈ G.neighborFinset u, p.prob u w * 1 :=
            Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left
              (sum_range_firstVisitProb_le_one G p N w v) (p.nonneg u w)
        _ = 1 := by simp [p.sum_neighborFinset u]

/-- Summability of `n ↦ firstVisitProb G p n u v`. -/
theorem summable_firstVisitProb {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (p : NearestNeighborKernel G) (u v : V) : Summable (fun n ↦ firstVisitProb G p n u v) :=
  summable_of_sum_range_le (fun n ↦ firstVisitProb_nonneg G p n u v)
    (fun N ↦ sum_range_firstVisitProb_le_one G p N u v)

/-- Total hitting probability `F(u, v) = ∑_{n ≥ 0} f^{(n)}(u, v)`
(`eq:F_as_a_series_of_first_visit_probabilities_at_time_n`). -/
noncomputable def hittingProb {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (p : NearestNeighborKernel G) (u v : V) : ℝ :=
  ∑' n, firstVisitProb G p n u v

/-- Definitional unfolding of `hittingProb`. -/
theorem hittingProb_def {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (p : NearestNeighborKernel G) (u v : V) :
    hittingProb G p u v = ∑' n, firstVisitProb G p n u v := by rfl

/-- Nonnegativity `0 ≤ F(u, v)`. -/
theorem hittingProb_nonneg {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (p : NearestNeighborKernel G) (u v : V) : 0 ≤ hittingProb G p u v :=
  tsum_nonneg (fun n ↦ firstVisitProb_nonneg G p n u v)

/-- Upper bound `F(u, v) ≤ 1`. -/
theorem hittingProb_le_one {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (p : NearestNeighborKernel G) (u v : V) : hittingProb G p u v ≤ 1 :=
  Real.tsum_le_of_sum_range_le (fun n ↦ firstVisitProb_nonneg G p n u v)
    (fun N ↦ sum_range_firstVisitProb_le_one G p N u v)

/-- Diagonal value `F(u, u) = 1`. -/
@[simp]
theorem hittingProb_self {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (p : NearestNeighborKernel G) (u : V) : hittingProb G p u u = 1 := by
  rw [hittingProb_def, tsum_eq_single 0]
  · simp
  · intro n hn; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; simp

private lemma mem_uniquePath_support_of_adj {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {u v w x : V} (hne : u ≠ v) (hv : v ∈ (hG.uniquePath u w).support) (hadj : G.Adj u x) :
    v ∈ (hG.uniquePath x w).support := by
  by_cases hx : x ∈ (hG.uniquePath u w).support
  · have hdx : G.dist u x = 1 := dist_eq_one_iff_adj.mpr hadj
    have hdv : 1 ≤ G.dist u v :=
      Nat.pos_of_ne_zero fun h0 ↦ hne (hG.connected.dist_eq_zero_iff.mp h0)
    have hd_xv := hG.isAncestor_iff_dist_add_dist_eq.mp (hG.isAncestor_of_isAncestor_of_dist_le
      ((hG.isAncestor_def u x w).mpr hx) ((hG.isAncestor_def u v w).mpr hv) (by omega))
    have hd_xw := hG.isAncestor_iff_dist_add_dist_eq.mp ((hG.isAncestor_def u x w).mpr hx)
    have hd_vw := hG.isAncestor_iff_dist_add_dist_eq.mp ((hG.isAncestor_def u v w).mpr hv)
    exact (hG.isAncestor_def x v w).mpr (hG.isAncestor_iff_dist_add_dist_eq.mpr (by omega))
  · have hp : (Walk.cons hadj.symm (hG.uniquePath u w)).IsPath := by
      rw [Walk.cons_isPath_iff]; exact ⟨hG.uniquePath_isPath u w, hx⟩
    rw [← hG.uniquePath_eq_of_isPath hp]; exact List.mem_cons_of_mem x hv

private lemma firstVisitProb_eq_sum_range_mul {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.IsTree) (p : NearestNeighborKernel G) : ∀ (n : ℕ) {u v w : V},
    v ∈ (hG.uniquePath u w).support →
      firstVisitProb G p n u w =
        ∑ k ∈ Finset.range (n + 1), firstVisitProb G p k u v * firstVisitProb G p (n - k) v w
  | 0, u, v, w, hv => by
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
    by_cases huw : u = w
    · subst huw; rw [hG.uniquePath_self] at hv; obtain rfl := List.mem_singleton.mp hv; simp
    · rw [firstVisitProb_zero_ne G p huw]
      by_cases huv : u = v
      · subst huv; rw [firstVisitProb_zero_ne G p huw, mul_zero]
      · rw [firstVisitProb_zero_ne G p huv, zero_mul]
  | n + 1, u, v, w, hv => by
    by_cases huv : u = v
    · subst huv; rw [Finset.sum_range_succ']; simp [firstVisitProb_succ_self]
    · by_cases hvw : v = w
      · subst hvw; rw [Finset.sum_range_succ]
        have h0 : ∑ k ∈ Finset.range (n + 1),
            firstVisitProb G p k u v * firstVisitProb G p (n + 1 - k) v v = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            have hlt := Finset.mem_range.mp hk
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n + 1 - k ≠ 0)
            rw [hm, firstVisitProb_succ_self, mul_zero]
        rw [h0, zero_add, Nat.sub_self, firstVisitProb_zero_self, mul_one]
      · have huw : u ≠ w := fun h ↦ by
          subst h; rw [hG.uniquePath_self] at hv; exact huv (List.mem_singleton.mp hv).symm
        calc firstVisitProb G p (n + 1) u w
            = ∑ x ∈ G.neighborFinset u, p.prob u x * firstVisitProb G p n x w :=
              firstVisitProb_succ_ne G p n huw
          _ = ∑ x ∈ G.neighborFinset u, p.prob u x * ∑ k ∈ Finset.range (n + 1),
                firstVisitProb G p k x v * firstVisitProb G p (n - k) v w :=
              Finset.sum_congr rfl fun x hx ↦ by
                rw [firstVisitProb_eq_sum_range_mul hG p n
                  (mem_uniquePath_support_of_adj hG huv hv ((mem_neighborFinset G u x).mp hx))]
          _ = ∑ k ∈ Finset.range (n + 1),
                (∑ x ∈ G.neighborFinset u, p.prob u x * firstVisitProb G p k x v) *
                  firstVisitProb G p (n - k) v w := by
              simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_mul]
          _ = ∑ k ∈ Finset.range (n + 2),
                firstVisitProb G p k u v * firstVisitProb G p (n + 1 - k) v w := by
              symm; rw [Finset.sum_range_succ', firstVisitProb_zero_ne G p huv, zero_mul, add_zero]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [← firstVisitProb_succ_ne G p k huv, Nat.add_sub_add_right]

/-- Path multiplicativity of hitting probabilities on any tree (`eq:multiplicativity_rule`). -/
theorem hittingProb_mul_of_mem_walk {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.IsTree) (p : NearestNeighborKernel G) {u v w : V}
    (hv : v ∈ (hG.uniquePath u w).support) :
    hittingProb G p u w = hittingProb G p u v * hittingProb G p v w := by
  have hconv : (fun n ↦ firstVisitProb G p n u w) =
      fun n ↦ ∑ x ∈ Finset.antidiagonal n,
        firstVisitProb G p x.1 u v * firstVisitProb G p x.2 v w := by
    ext n; rw [firstVisitProb_eq_sum_range_mul hG p n hv,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
        firstVisitProb G p i u v * firstVisitProb G p j v w) n]
  rw [hittingProb_def, hittingProb_def, hittingProb_def, hconv]
  exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_firstVisitProb G p u v).norm (summable_firstVisitProb G p v w).norm).symm

/-- Step-1 hitting-probability recurrence (`eq:recurrence_relation_for_F`) on any tree `G` when
`G.Adj u v`. -/
theorem hittingProb_eq_add_sum_erase {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.IsTree) (p : NearestNeighborKernel G) {u v : V} (hadj : G.Adj u v) :
    hittingProb G p u v = p.prob u v +
      ∑ w ∈ (G.neighborFinset u).erase v,
        p.prob u w * hittingProb G p w u * hittingProb G p u v := by
  have huv : u ≠ v := hadj.ne
  have hstep : hittingProb G p u v =
      ∑ w ∈ G.neighborFinset u, p.prob u w * hittingProb G p w v := by
    rw [hittingProb_def, ← (summable_firstVisitProb G p u v).sum_add_tsum_nat_add 1,
      Finset.sum_range_one, firstVisitProb_zero_ne G p huv, zero_add,
      show (fun n ↦ firstVisitProb G p (n + 1) u v) =
        fun n ↦ ∑ w ∈ G.neighborFinset u, p.prob u w * firstVisitProb G p n w v by
        ext n; exact firstVisitProb_succ_ne G p n huv,
      Summable.tsum_finsetSum fun w _ ↦ (summable_firstVisitProb G p w v).mul_left _]
    exact Finset.sum_congr rfl fun w _ ↦ tsum_mul_left
  nth_rw 1 [hstep]
  rw [← Finset.add_sum_erase _ _ ((mem_neighborFinset G u v).mpr hadj), hittingProb_self, mul_one]
  refine congrArg (p.prob u v + ·) (Finset.sum_congr rfl fun w hw ↦ ?_)
  obtain ⟨hwv, hwu⟩ := Finset.mem_erase.mp hw
  have hadjw : G.Adj w u := ((mem_neighborFinset G u w).mp hwu).symm
  have hp2 : (Walk.cons hadjw (Walk.cons hadj .nil)).IsPath := by
    rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
    exact ⟨⟨Walk.IsPath.nil, by simp [huv]⟩, by simp [hadjw.ne, hwv]⟩
  have hu_mem : u ∈ (hG.uniquePath w v).support := by
    rw [← hG.uniquePath_eq_of_isPath hp2]; simp
  rw [hittingProb_mul_of_mem_walk hG p hu_mem, mul_assoc]

private lemma firstVisitProb_isotropic_map {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus) (φ : G ≃g G) :
    ∀ (n : ℕ) (u v : V),
      firstVisitProb G (isotropicLaplacianKernel h) n (φ u) (φ v) =
        firstVisitProb G (isotropicLaplacianKernel h) n u v
  | 0, u, v => by
    by_cases huv : u = v
    · subst huv; simp
    · rw [firstVisitProb_zero_ne _ _ (fun e ↦ huv (φ.injective e)),
        firstVisitProb_zero_ne _ _ huv]
  | n + 1, u, v => by
    by_cases huv : u = v
    · subst huv; simp
    · rw [firstVisitProb_succ_ne _ _ n (fun e ↦ huv (φ.injective e)),
        firstVisitProb_succ_ne _ _ n huv,
        show G.neighborFinset (φ u) = (G.neighborFinset u).map φ.toEquiv.toEmbedding by
          ext x; simp only [mem_neighborFinset, Finset.mem_map, RelIso.coe_fn_toEquiv,
            Equiv.coe_toEmbedding]
          exact ⟨fun hx ↦ ⟨φ.symm x, by simpa using φ.symm.map_adj_iff.mpr hx, by simp⟩,
            fun ⟨w, hw, hw_eq⟩ ↦ hw_eq ▸ φ.map_adj_iff.mpr hw⟩, Finset.sum_map]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      dsimp only [RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding]
      rw [isotropicLaplacianKernel_apply, isotropicLaplacianKernel_apply, φ.degree_eq u,
        firstVisitProb_isotropic_map h φ n w v]
      by_cases hadj : G.Adj u w
      · rw [ite_eq_left (φ.map_adj_iff.mpr hadj), ite_eq_left hadj]
      · rw [ite_eq_right (mt φ.map_adj_iff.mp hadj), ite_eq_right hadj]

/-- Edge hitting probabilities under `isotropicLaplacianKernel` depend only on starting parity. -/
theorem hittingProb_isotropic_adj_eq_of_even_iff {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    {u₁ v₁ u₂ v₂ : V} (h1 : G.Adj u₁ v₁) (h2 : G.Adj u₂ v₂)
    (hpar : Even (G.dist o u₁) ↔ Even (G.dist o u₂)) :
    hittingProb G (isotropicLaplacianKernel h) u₁ v₁ =
      hittingProb G (isotropicLaplacianKernel h) u₂ v₂ := by
  have heven : Even (G.dist u₁ u₂) := by
    rw [h.isTree.even_dist_iff_parityColoring_eq o u₁ u₂]
    by_cases hpu : Even (G.dist o u₁)
    · rw [(h.isTree.parityColoring_eq_false_iff).mpr hpu,
        (h.isTree.parityColoring_eq_false_iff).mpr (hpar.mp hpu)]
    · rw [(h.isTree.parityColoring_eq_true_iff).mpr (Nat.not_even_iff_odd.mp hpu),
        (h.isTree.parityColoring_eq_true_iff).mpr (Nat.not_even_iff_odd.mp (mt hpar.mpr hpu))]
  obtain ⟨φ₁, hφ₁⟩ := h.exists_iso_self_map_eq heven
  have hdist : G.dist u₂ (φ₁ v₁) = G.dist u₂ v₂ := by
    calc G.dist u₂ (φ₁ v₁) = G.dist (φ₁ u₁) (φ₁ v₁) := by rw [hφ₁]
      _ = G.dist u₁ v₁ := φ₁.dist_eq u₁ v₁
      _ = 1 := dist_eq_one_iff_adj.mpr h1
      _ = G.dist u₂ v₂ := (dist_eq_one_iff_adj.mpr h2).symm
  obtain ⟨ψ, hψ⟩ := (h.reroot u₂).exists_rootedAut_map_eq hdist
  let Φ : G ≃g G := φ₁.trans ψ.1
  have hΦu : Φ u₁ = u₂ := by simp [Φ, hφ₁, ψ.2]
  have hΦv : Φ v₁ = v₂ := by simp [Φ, hψ]
  rw [← hΦu, ← hΦv, hittingProb_def, hittingProb_def]
  congr 1; ext n; exact (firstVisitProb_isotropic_map h Φ n u₁ v₁).symm

/-- Coupled `γ = 1` recurrence relations for the two parity values `F^+, F^-` of `hittingProb`
(`eq:recurrence_relation_for_semihomogeneous_visit_probability-0`). -/
theorem hittingProb_isotropic_coupled_eq {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    {u₁ v₁ u₂ v₂ : V} (h1 : G.Adj u₁ v₁) (h2 : G.Adj u₂ v₂)
    (hu1 : Even (G.dist o u₁)) (hu2 : Odd (G.dist o u₂)) :
    let fp := hittingProb G (isotropicLaplacianKernel h) u₁ v₁
    let fm := hittingProb G (isotropicLaplacianKernel h) u₂ v₂
    fp = (1 + (qPlus : ℝ) * fm * fp) / ((qPlus : ℝ) + 1) ∧
      fm = (1 + (qMinus : ℝ) * fp * fm) / ((qMinus : ℝ) + 1) := by
  classical
  have step_aux : ∀ u v : V, G.Adj u v →
      hittingProb G (isotropicLaplacianKernel h) u v =
        (1 + (h.degAt u : ℝ) * hittingProb G (isotropicLaplacianKernel h) v u *
          hittingProb G (isotropicLaplacianKernel h) u v) / ((h.degAt u : ℝ) + 1) := by
    intro u v hadj
    have hcard : ((G.neighborFinset u).erase v).card = h.degAt u := by
      rw [Finset.card_erase_of_mem ((mem_neighborFinset G u v).mpr hadj),
        G.card_neighborFinset_eq_degree u, h.degree_eq_degAt_add_one u]; omega
    have hsum : ∀ w ∈ (G.neighborFinset u).erase v,
        (isotropicLaplacianKernel h).prob u w * hittingProb G (isotropicLaplacianKernel h) w u *
          hittingProb G (isotropicLaplacianKernel h) u v =
        (G.degree u : ℝ)⁻¹ * hittingProb G (isotropicLaplacianKernel h) v u *
          hittingProb G (isotropicLaplacianKernel h) u v := fun w hw ↦ by
      have hadjw : G.Adj u w := (mem_neighborFinset G u w).mp (Finset.mem_erase.mp hw).2
      have hwu : Even (G.dist o w) ↔ Even (G.dist o v) := by
        rw [adj_even_dist_iff h.isTree o hadjw, adj_even_dist_iff h.isTree o hadj]
      rw [isotropicLaplacianKernel_apply, ite_eq_left hadjw,
        hittingProb_isotropic_adj_eq_of_even_iff h hadjw.symm hadj.symm hwu]
    nth_rw 1 [hittingProb_eq_add_sum_erase h.isTree (isotropicLaplacianKernel h) hadj]
    rw [Finset.sum_congr rfl hsum, Finset.sum_const, hcard, nsmul_eq_mul,
      isotropicLaplacianKernel_apply, ite_eq_left hadj, h.degree_eq_degAt_add_one u]
    push_cast; field_simp [(natSucc_real_pos (h.degAt u)).ne']
  have hv1_odd : Even (G.dist o v₁) ↔ Even (G.dist o u₂) := by
    rw [adj_even_dist_iff h.isTree o h1]; simp [hu1, Nat.not_even_iff_odd.mpr hu2]
  have hv2_even : Even (G.dist o v₂) ↔ Even (G.dist o u₁) := by
    rw [adj_even_dist_iff h.isTree o h2]; simp [hu1, Nat.not_even_iff_odd.mpr hu2]
  refine ⟨?_, ?_⟩
  · have h_1 := step_aux u₁ v₁ h1
    rwa [h.degAt_of_even hu1, hittingProb_isotropic_adj_eq_of_even_iff h h1.symm h2 hv1_odd] at h_1
  · have h_2 := step_aux u₂ v₂ h2
    rwa [h.degAt_of_odd hu2, hittingProb_isotropic_adj_eq_of_even_iff h h2.symm h1 hv2_even] at h_2

/-- Homogeneous quadratic equation solutions (`eq:F_for_homogeneous_trees`). -/
theorem hom_hitting_quadratic_eq_iff {q : ℕ} (hq : 1 ≤ q) (F : ℝ) :
    F = ((q : ℝ) * F ^ 2 + 1) / ((q : ℝ) + 1) ↔ F = 1 ∨ F = (q : ℝ)⁻¹ := by
  have hq0 : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  rw [eq_div_iff (natSucc_real_pos q).ne']
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> [ring; (field_simp [hq0]; ring)]⟩
  rcases mul_eq_zero.mp (by linarith : (F - 1) * ((q : ℝ) * F - 1) = 0) with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (eq_inv_of_mul_eq_one_right (by linarith))

/-- Algebraic classification of solutions to the coupled semi-homogeneous `γ = 1` system. -/
theorem semihom_hitting_coupled_eq_iff {qPlus qMinus : ℕ} (hp : 1 ≤ qPlus) (hm : 1 ≤ qMinus)
    (fp fm : ℝ) :
    (fp = (1 + (qPlus : ℝ) * fm * fp) / ((qPlus : ℝ) + 1) ∧
        fm = (1 + (qMinus : ℝ) * fp * fm) / ((qMinus : ℝ) + 1)) ↔
      (fp = 1 ∧ fm = 1) ∨
        (fp = ((qMinus : ℝ) + 1) / ((qMinus : ℝ) * ((qPlus : ℝ) + 1)) ∧
          fm = ((qPlus : ℝ) + 1) / ((qPlus : ℝ) * ((qMinus : ℝ) + 1))) := by
  have hp0 : (qPlus : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
  have hm0 : (qMinus : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hp1 : (qPlus : ℝ) + 1 ≠ 0 := (natSucc_real_pos qPlus).ne'
  have hm1 : (qMinus : ℝ) + 1 ≠ 0 := (natSucc_real_pos qMinus).ne'
  constructor
  · rintro ⟨h1, h2⟩; rw [eq_div_iff hp1] at h1; rw [eq_div_iff hm1] at h2
    by_cases hf1 : fp = 1
    · left; exact ⟨hf1, by subst hf1; linarith⟩
    · by_cases hf2 : fm = 1
      · left; exact ⟨by subst hf2; linarith, hf2⟩
      · have hprod_eq : (1 - fp) * (1 - fm) =
            ((qPlus : ℝ) * (qMinus : ℝ) * fp * fm) * ((1 - fp) * (1 - fm)) := by
          have e1 : 1 - fp = (qPlus : ℝ) * fp * (1 - fm) := by linarith
          have e2 : 1 - fm = (qMinus : ℝ) * fm * (1 - fp) := by linarith
          calc (1 - fp) * (1 - fm) =
              ((qPlus : ℝ) * fp * (1 - fm)) * ((qMinus : ℝ) * fm * (1 - fp)) :=
                congrArg₂ (· * ·) e1 e2
            _ = _ := by ring
        have hfp_fm : (qPlus : ℝ) * (qMinus : ℝ) * fp * fm = 1 :=
          (mul_left_eq_self₀.mp hprod_eq.symm).resolve_right
            (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hf1)) (sub_ne_zero.mpr (Ne.symm hf2)))
        right; refine ⟨?_, ?_⟩
        · field_simp [hm0, hp1]; linear_combination (qMinus : ℝ) * h1 + hfp_fm
        · field_simp [hp0, hm1]; linear_combination (qPlus : ℝ) * h2 + hfp_fm
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · constructor <;> · field_simp [hp0, hm0, hp1, hm1]; ring
    · constructor <;> field_simp [hp0, hm0, hp1, hm1]

private lemma neighborFinset_eq_insert_treeParent {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] [DecidableEq V] {o v : V} (hv : v ≠ o) :
    G.neighborFinset v = insert (hG.treeParent o v) (hG.childrenFinset o v) := by
  ext w; rw [mem_neighborFinset, Finset.mem_insert, hG.mem_childrenFinset_iff]
  exact ⟨fun ha ↦ (hG.adj_iff_isChild_or_isChild (o := o)).mp ha |>.elim Or.inr fun hwv ↦
      Or.inl (hwv.unique_parent (hG.isChild_treeParent hv)),
    fun h ↦ h.elim (fun e ↦ e ▸ (hG.isChild_treeParent hv).adj.symm) IsTree.IsChild.adj⟩

/-- Strict transience bound `hittingProb G (isotropicLaplacianKernel h) u v < 1` along any edge
whenever `1 ≤ qPlus, 1 ≤ qMinus` and `1 < qPlus * qMinus`. -/
theorem hittingProb_isotropic_lt_one {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hp : 1 ≤ qPlus) (hm : 1 ≤ qMinus) (hmul : 1 < qPlus * qMinus) {u v : V}
    (hadj : G.Adj u v) : hittingProb G (isotropicLaplacianKernel h) u v < 1 := by
  classical
  let aP : ℝ := ((qMinus : ℝ) + 1) / ((qMinus : ℝ) * ((qPlus : ℝ) + 1))
  let aM : ℝ := ((qPlus : ℝ) + 1) / ((qPlus : ℝ) * ((qMinus : ℝ) + 1))
  have hp0 : (0 : ℝ) < qPlus := Nat.cast_pos.mpr hp
  have hm0 : (0 : ℝ) < qMinus := Nat.cast_pos.mpr hm
  have h1lt : (1 : ℝ) < (qPlus : ℝ) * qMinus := by exact_mod_cast hmul
  have haP_pos : 0 < aP := by dsimp [aP]; positivity
  have haM_pos : 0 < aM := by dsimp [aM]; positivity
  have haP_lt : aP < 1 := by dsimp [aP]; rw [div_lt_one (by positivity)]; linarith
  have haM_lt : aM < 1 := by dsimp [aM]; rw [div_lt_one (by positivity)]; linarith
  have hprod : aP * aM = ((qPlus : ℝ) * qMinus)⁻¹ := by
    dsimp [aP, aM]; field_simp [(natSucc_real_pos qPlus).ne', (natSucc_real_pos qMinus).ne']
  have hrecP : (1 + (qPlus : ℝ) * (aP * aM)) / ((qPlus : ℝ) + 1) = aP := by
    rw [hprod]; dsimp [aP]; field_simp [hp0.ne', hm0.ne', (natSucc_real_pos qPlus).ne']
  have hrecM : (1 + (qMinus : ℝ) * (aP * aM)) / ((qMinus : ℝ) + 1) = aM := by
    rw [hprod]; dsimp [aM]; field_simp [hp0.ne', hm0.ne', (natSucc_real_pos qMinus).ne']
  let ψ : V → ℝ := fun x ↦ (aP * aM) ^ (G.dist v x / 2) *
    if Even (G.dist v x) then 1 else if Even (G.dist o x) then aP else aM
  have hψ_pos : ∀ x : V, 0 < ψ x := fun x ↦ by
    dsimp [ψ]; refine mul_pos (pow_pos (mul_pos haP_pos haM_pos) _) ?_
    split_ifs <;> [exact one_pos; assumption; assumption]
  have hψ_harm : ∀ x : V, x ≠ v →
      ∑ w ∈ G.neighborFinset x, (isotropicLaplacianKernel h).prob x w * ψ w = ψ x := by
    intro x hxv
    have hnb := neighborFinset_eq_insert_treeParent h.isTree hxv (o := v)
    have hnot : h.isTree.treeParent v x ∉ h.isTree.childrenFinset v x := fun hc ↦ by
      have h1 :=
        (h.isTree.isChild_iff_adj_and_dist_eq.mp (h.isTree.mem_childrenFinset_iff.mp hc)).2
      have h2 := h.isTree.vertexLength_treeParent_add_one hxv
      rw [vertexLength_def, vertexLength_def] at h2; omega
    let par := h.isTree.treeParent v x
    have hpar_dist : G.dist v par + 1 = G.dist v x := h.isTree.vertexLength_treeParent_add_one hxv
    have hpar_adj : G.Adj x par := (h.isTree.adj_treeParent hxv).symm
    have hcard : (h.isTree.childrenFinset v x).card = h.degAt x := by
      have hc := congrArg Finset.card hnb
      rw [G.card_neighborFinset_eq_degree x, h.degree_eq_degAt_add_one x,
        Finset.card_insert_of_notMem hnot] at hc
      omega
    have hch_adj : ∀ w ∈ h.isTree.childrenFinset v x,
        G.Adj x w ∧ G.dist v w = G.dist v x + 1 := fun w hw ↦
      h.isTree.isChild_iff_adj_and_dist_eq.mp (h.isTree.mem_childrenFinset_iff.mp hw)
    rw [hnb, Finset.sum_insert hnot, isotropicLaplacianKernel_apply, ite_eq_left hpar_adj]
    rcases Nat.even_or_odd (G.dist v x) with ⟨k, hk⟩ | ⟨k, hk⟩
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 ↦
        hxv (h.isTree.connected.dist_eq_zero_iff.mp (by omega))
      have hψ_odd : ∀ y : V, G.Adj x y → Odd (G.dist v y) →
          ψ y = (aP * aM) ^ (G.dist v y / 2) * (if Even (G.dist o x) then aM else aP) :=
        fun y hadj hy ↦ by
          dsimp [ψ]; rw [ite_eq_right (Nat.not_even_iff_odd.mpr hy)]
          have hpo := adj_even_dist_iff h.isTree o hadj
          by_cases hx : Even (G.dist o x)
          · rw [ite_eq_right (mt hpo.mp (not_not.mpr hx)), ite_eq_left hx]
          · rw [ite_eq_left (hpo.mpr hx), ite_eq_right hx]
      have hp_val : ψ par = (aP * aM) ^ k' * (if Even (G.dist o x) then aM else aP) := by
        rw [hψ_odd par hpar_adj ⟨k', by omega⟩, show G.dist v par / 2 = k' by omega]
      have hch_term : ∀ w ∈ h.isTree.childrenFinset v x,
          (isotropicLaplacianKernel h).prob x w * ψ w =
            (G.degree x : ℝ)⁻¹ * ((aP * aM) ^ (k' + 1) *
              (if Even (G.dist o x) then aM else aP)) := fun w hw ↦ by
        obtain ⟨hadj_w, hdw⟩ := hch_adj w hw
        rw [isotropicLaplacianKernel_apply, ite_eq_left hadj_w,
          hψ_odd w hadj_w ⟨k' + 1, by omega⟩, show G.dist v w / 2 = k' + 1 by omega]
      have hch_sum : ∑ w ∈ h.isTree.childrenFinset v x,
          (isotropicLaplacianKernel h).prob x w * ψ w =
          (h.degAt x : ℝ) * ((G.degree x : ℝ)⁻¹ * ((aP * aM) ^ (k' + 1) *
            (if Even (G.dist o x) then aM else aP))) := by
        rw [Finset.sum_congr rfl hch_term, Finset.sum_const, hcard, nsmul_eq_mul]
      have hx_val : ψ x = (aP * aM) ^ (k' + 1) := by
        dsimp [ψ]; rw [ite_eq_left ⟨k' + 1, hk⟩, show G.dist v x / 2 = k' + 1 by omega, mul_one]
      rw [hp_val, hch_sum, hx_val, h.degree_eq_degAt_add_one x, pow_succ (aP * aM) k']
      by_cases hx_o : Even (G.dist o x)
      · rw [ite_eq_left hx_o, h.degAt_of_even hx_o]
        rw [show ((((qPlus + 1 : ℕ) : ℝ))⁻¹ * ((aP * aM) ^ k' * aM) +
            (qPlus : ℝ) * ((((qPlus + 1 : ℕ) : ℝ))⁻¹ * ((aP * aM) ^ k' * (aP * aM) * aM))) =
            (aP * aM) ^ k' * aM * ((1 + (qPlus : ℝ) * (aP * aM)) / ((qPlus : ℝ) + 1)) by
          push_cast; field_simp [(natSucc_real_pos qPlus).ne'], hrecP]; ring
      · have hxo := Nat.not_even_iff_odd.mp hx_o
        rw [ite_eq_right hx_o, h.degAt_of_odd hxo]
        rw [show ((((qMinus + 1 : ℕ) : ℝ))⁻¹ * ((aP * aM) ^ k' * aP) +
            (qMinus : ℝ) * ((((qMinus + 1 : ℕ) : ℝ))⁻¹ * ((aP * aM) ^ k' * (aP * aM) * aP))) =
            (aP * aM) ^ k' * aP * ((1 + (qMinus : ℝ) * (aP * aM)) / ((qMinus : ℝ) + 1)) by
          push_cast; field_simp [(natSucc_real_pos qMinus).ne'], hrecM]; ring
    · have hp_val : ψ par = (aP * aM) ^ k := by
        dsimp [ψ]; rw [ite_eq_left ⟨k, by omega⟩, show G.dist v par / 2 = k by omega, mul_one]
      have hch_term : ∀ w ∈ h.isTree.childrenFinset v x,
          (isotropicLaplacianKernel h).prob x w * ψ w =
            (G.degree x : ℝ)⁻¹ * (aP * aM) ^ (k + 1) := fun w hw ↦ by
        obtain ⟨hadj_w, hdw⟩ := hch_adj w hw
        dsimp [ψ]
        rw [isotropicLaplacianKernel_apply, ite_eq_left hadj_w]
        split_ifs with hev
        · rw [show G.dist v w / 2 = k + 1 by omega, mul_one]
        all_goals exact absurd ⟨k + 1, by omega⟩ hev
      have hch_sum : ∑ w ∈ h.isTree.childrenFinset v x,
          (isotropicLaplacianKernel h).prob x w * ψ w =
          (h.degAt x : ℝ) * ((G.degree x : ℝ)⁻¹ * (aP * aM) ^ (k + 1)) := by
        rw [Finset.sum_congr rfl hch_term, Finset.sum_const, hcard, nsmul_eq_mul]
      have hx_val : ψ x = (aP * aM) ^ k * (if Even (G.dist o x) then aP else aM) := by
        dsimp [ψ]; rw [ite_eq_right (Nat.not_even_iff_odd.mpr ⟨k, hk⟩),
          show G.dist v x / 2 = k by omega]
      rw [hp_val, hch_sum, hx_val, h.degree_eq_degAt_add_one x, pow_succ (aP * aM) k]
      by_cases hx_o : Even (G.dist o x)
      · rw [ite_eq_left hx_o, h.degAt_of_even hx_o]
        rw [show ((((qPlus + 1 : ℕ) : ℝ))⁻¹ * (aP * aM) ^ k +
            (qPlus : ℝ) * ((((qPlus + 1 : ℕ) : ℝ))⁻¹ * ((aP * aM) ^ k * (aP * aM)))) =
            (aP * aM) ^ k * ((1 + (qPlus : ℝ) * (aP * aM)) / ((qPlus : ℝ) + 1)) by
          push_cast; field_simp [(natSucc_real_pos qPlus).ne'], hrecP]
      · have hxo := Nat.not_even_iff_odd.mp hx_o
        rw [ite_eq_right hx_o, h.degAt_of_odd hxo]
        rw [show ((((qMinus + 1 : ℕ) : ℝ))⁻¹ * (aP * aM) ^ k +
            (qMinus : ℝ) * ((((qMinus + 1 : ℕ) : ℝ))⁻¹ * ((aP * aM) ^ k * (aP * aM)))) =
            (aP * aM) ^ k * ((1 + (qMinus : ℝ) * (aP * aM)) / ((qMinus : ℝ) + 1)) by
          push_cast; field_simp [(natSucc_real_pos qMinus).ne'], hrecM]
  have hbound : ∀ (N : ℕ) (x : V),
      ∑ n ∈ Finset.range N, firstVisitProb G (isotropicLaplacianKernel h) n x v ≤ ψ x := by
    intro N; induction N with
    | zero => intro x; simp only [Finset.range_zero, Finset.sum_empty]; exact (hψ_pos x).le
    | succ N ih =>
      intro x; by_cases hxv : x = v
      · subst hxv; rw [Finset.sum_range_succ']; simp [firstVisitProb_succ_self, ψ]
      · rw [Finset.sum_range_succ', firstVisitProb_zero_ne _ _ hxv, add_zero]
        calc ∑ n ∈ Finset.range N, firstVisitProb G (isotropicLaplacianKernel h) (n + 1) x v
            = ∑ w ∈ G.neighborFinset x, (isotropicLaplacianKernel h).prob x w *
                ∑ n ∈ Finset.range N, firstVisitProb G (isotropicLaplacianKernel h) n w v := by
              simp_rw [firstVisitProb_succ_ne _ _ _ hxv, Finset.mul_sum]; exact Finset.sum_comm
          _ ≤ ∑ w ∈ G.neighborFinset x, (isotropicLaplacianKernel h).prob x w * ψ w :=
              Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (ih w)
                ((isotropicLaplacianKernel h).nonneg x w)
          _ = ψ x := hψ_harm x hxv
  have hle := Real.tsum_le_of_sum_range_le
    (fun n ↦ firstVisitProb_nonneg G (isotropicLaplacianKernel h) n u v) (fun N ↦ hbound N u)
  have hψu : ψ u = if Even (G.dist o u) then aP else aM := by
    dsimp [ψ]; rw [dist_eq_one_iff_adj.mpr hadj.symm, show (1 : ℕ) / 2 = 0 by rfl, pow_zero,
      one_mul, ite_eq_right (Nat.not_even_iff_odd.mpr odd_one)]
  rw [← hittingProb_def] at hle
  refine hle.trans_lt (hψu ▸ ?_); split_ifs <;> assumption

/-- Exact `γ = 1` hitting probabilities along any edge `G.Adj u v` for `1 < qPlus * qMinus`
(`eq:recurrence_relation_for_semihomogeneous_visit_probability-2`). -/
theorem hittingProb_isotropic_eq_of_adj {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hp : 1 ≤ qPlus) (hm : 1 ≤ qMinus) (hmul : 1 < qPlus * qMinus) {u v : V}
    (hadj : G.Adj u v) :
    hittingProb G (isotropicLaplacianKernel h) u v =
      if Even (G.dist o u) then ((qMinus : ℝ) + 1) / ((qMinus : ℝ) * ((qPlus : ℝ) + 1))
      else ((qPlus : ℝ) + 1) / ((qPlus : ℝ) * ((qMinus : ℝ) + 1)) := by
  have hdeg_pos : 0 < (G.neighborFinset o).card := by
    rw [G.card_neighborFinset_eq_degree o, h.degree_eq_degAt_add_one o]; omega
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hdeg_pos
  have hadj₀ : G.Adj o v₀ := (mem_neighborFinset G o v₀).mp hv₀
  have ho_ev : Even (G.dist o o) := by simp
  have hv₀_od : Odd (G.dist o v₀) := by rw [dist_eq_one_iff_adj.mpr hadj₀]; exact odd_one
  have hcoup := hittingProb_isotropic_coupled_eq h hadj₀ hadj₀.symm ho_ev hv₀_od
  rcases (semihom_hitting_coupled_eq_iff hp hm _ _).mp hcoup with ⟨h1, _⟩ | ⟨hfp, hfm⟩
  · exact absurd h1 (hittingProb_isotropic_lt_one h hp hm hmul hadj₀).ne
  · by_cases hu : Even (G.dist o u)
    · rw [ite_eq_left hu,
        hittingProb_isotropic_adj_eq_of_even_iff h hadj hadj₀ (iff_of_true hu ho_ev), hfp]
    · rw [ite_eq_right hu,
        hittingProb_isotropic_adj_eq_of_even_iff h hadj hadj₀.symm
          (iff_of_false hu (Nat.not_even_iff_odd.mpr hv₀_od)), hfm]

/-- Homogeneous `γ = 1` specialization `F(u, v) = 1 / q` (`eq:F_for_homogeneous_trees`). -/
theorem hittingProb_isotropic_hom_eq_inv {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {q : ℕ} (h : G.IsSemiHomogeneousTree o q q) (hq : 1 < q) {u v : V}
    (hadj : G.Adj u v) :
    hittingProb G (isotropicLaplacianKernel h) u v = (q : ℝ)⁻¹ := by
  rw [hittingProb_isotropic_eq_of_adj h hq.le hq.le (by nlinarith) hadj]
  have hq1 : (q : ℝ) + 1 ≠ 0 := (natSucc_real_pos q).ne'
  split_ifs <;> field_simp [hq1]

end CombinatorialHittingProbabilities

end Papers.arxiv_2208_00910
