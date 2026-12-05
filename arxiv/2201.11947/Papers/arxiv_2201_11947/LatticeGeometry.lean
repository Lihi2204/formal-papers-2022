module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siva Athreya, Nitya Gadhiwala, Ritvik R.
   Radhakrishnan, "Elliptic Harnack Inequality for ${\mathbb{Z}}^d$", arXiv:2201.11947 (v3),
   https://arxiv.org/abs/2201.11947, DOI: https://doi.org/10.2140/involve.2022.15.687. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Probability.RandomWalk.GraphGreenKernel
public import Mathlib.Data.Nat.Dist

/-!
# Integer Lattice Balls, Geodesic Chaining, Boundaries, and Discrete Harmonic Functions

Geometric and discrete potential-theoretic foundations on $\mathbb{Z}^d$ (`Fin d → ℤ`) for the
elliptic Harnack inequality (`arXiv:2201.11947v3`), proved under standard Lean axioms:
1. **Graph and $\ell^1$ metric bridges**: `latticeGraph d = intLatticeGraph d`, the unit-$\ell^1$
   adjacency characterization, and scoped decidable adjacency on `SimpleGraph.latticeGraph d`.
2. **Real-radius $\ell^1$ balls (`latticeBall`)**: polynomial volume bounds, geodesic convexity,
   and geodesic chaining inside balls.
3. **Boundaries, closure, discrete Laplacian, and harmonicity**: exterior and interior boundaries
   (`Set` and `Finset`), `latticeLaplacian`, `IsLatticeHarmonicOn`, and the single-step Harnack
   inequality.

## Main declarations

- `Papers.arxiv_2201_11947.latticeGraph_eq_intLatticeGraph`,
  `Papers.arxiv_2201_11947.latticeBall`,
  `Papers.«arxiv-2201.11947».card_latticeBall_ge`,
  `Papers.«arxiv-2201.11947».exists_ball_volume_lower_bound`,
  `Papers.«arxiv-2201.11947».card_latticeBall_le`,
  `Papers.«arxiv-2201.11947».exists_geodesic_in_latticeBall`,
  `Papers.«arxiv-2201.11947».exists_chain_steps`,
  `Papers.«arxiv-2201.11947».exists_chain_points_in_latticeBall`
- `Papers.«arxiv-2201.11947».extBoundary`,
  `Papers.«arxiv-2201.11947».latticeClosure`,
  `Papers.«arxiv-2201.11947».intBoundary`,
  `Papers.«arxiv-2201.11947».finsetExtBoundary`,
  `Papers.«arxiv-2201.11947».finsetClosure`,
  `Papers.«arxiv-2201.11947».finsetIntBoundary`,
  `Papers.«arxiv-2201.11947».latticeLaplacian`,
  `Papers.«arxiv-2201.11947».IsLatticeHarmonicOn`,
  `Papers.«arxiv-2201.11947».le_two_mul_of_isLatticeHarmonicOn_of_adj`

## Source correspondence

- `arXiv:2201.11947v3` (`arxiv_submissionv3.tex`): Section 1
  (lines 208–213), Equations (2.9), (3.5), and (3.12).
-/

public section
noncomputable section

open Combinatorics.Grid Filter Function MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory
  Set TauCeti.Probability
open scoped ENNReal Finset

namespace Papers.arxiv_2201_11947

/-! ### 1. Graph and Distance Bridges -/

/-- `SimpleGraph.latticeGraph d` coincides with `SimpleGraph.intLatticeGraph d` for all $d$. -/
theorem latticeGraph_eq_intLatticeGraph (d : ℕ) :
    SimpleGraph.latticeGraph d = SimpleGraph.intLatticeGraph d := by
  ext x y; rw [SimpleGraph.latticeGraph_adj_iff_sum_abs_sub_eq_one, SimpleGraph.intLatticeGraph_adj]

/-- Adjacency in `SimpleGraph.latticeGraph d` is unit $\ell^1$ distance `intL1Dist x y = 1`. -/
private lemma latticeGraph_adj_iff_intL1Dist_eq_one {d : ℕ} {x y : Fin d → ℤ} :
    (SimpleGraph.latticeGraph d).Adj x y ↔ intL1Dist x y = 1 := by
  rw [latticeGraph_eq_intLatticeGraph, SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one]

/-- Scoped decidable adjacency on `SimpleGraph.latticeGraph d`. -/
scoped instance instDecidableRelLatticeGraphAdj (d : ℕ) :
    DecidableRel (SimpleGraph.latticeGraph d).Adj :=
  fun x y ↦ decidable_of_iff' (intL1Dist x y = 1)
    (by rw [latticeGraph_eq_intLatticeGraph, SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one])

/-! ### 2. Real-Radius $\ell^1$ Balls, Volume Bounds, and Geodesic Chaining -/

/-- Closed $\ell^1$ ball $B(x_0, r) = \{x \in \mathbb{Z}^d : d(x, x_0) \le r\}$. -/
def latticeBall {d : ℕ} (x₀ : Fin d → ℤ) (r : ℝ) : Finset (Fin d → ℤ) :=
  if 0 ≤ r then intL1Ball x₀ ⌊r⌋₊ else ∅

/-- Definitional expansion of `Papers.«arxiv-2201.11947».latticeBall`. -/
theorem latticeBall_def {d : ℕ} (x₀ : Fin d → ℤ) (r : ℝ) :
    latticeBall x₀ r = if 0 ≤ r then intL1Ball x₀ ⌊r⌋₊ else ∅ := (rfl)

/-- Membership in `latticeBall x₀ r` holds iff `(intL1Dist x x₀ : ℝ) ≤ r`. -/
@[simp, grind =] theorem mem_latticeBall {d : ℕ} {x₀ x : Fin d → ℤ} {r : ℝ} :
    x ∈ latticeBall x₀ r ↔ (intL1Dist x x₀ : ℝ) ≤ r := by
  rw [latticeBall_def]; split_ifs with hr
  · rw [mem_intL1Ball, intL1Dist_comm x₀ x, Nat.le_floor_iff hr]
  · simp only [Finset.notMem_empty, false_iff, not_le]
    exact lt_of_lt_of_le (not_le.mp hr) (Nat.cast_nonneg _)

/-- The center $x_0$ belongs to `latticeBall x₀ r` whenever $0 \le r$. -/
theorem self_mem_latticeBall {d : ℕ} (x₀ : Fin d → ℤ) {r : ℝ} (hr : 0 ≤ r) :
    x₀ ∈ latticeBall x₀ r := by rw [mem_latticeBall, intL1Dist_self, Nat.cast_zero]; exact hr

/-- For $0 \le r$, `latticeBall x₀ r` is nonempty. -/
theorem latticeBall_nonempty {d : ℕ} (x₀ : Fin d → ℤ) {r : ℝ} (hr : 0 ≤ r) :
    (latticeBall x₀ r).Nonempty := ⟨x₀, self_mem_latticeBall x₀ hr⟩

/-- Monotonicity of `latticeBall x₀ r` in the real radius $r$. -/
theorem latticeBall_mono {d : ℕ} (x₀ : Fin d → ℤ) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    latticeBall x₀ r₁ ⊆ latticeBall x₀ r₂ :=
  fun _ hx ↦ mem_latticeBall.mpr ((mem_latticeBall.mp hx).trans h)

/-- Left translation invariance of membership in `latticeBall`. -/
theorem mem_latticeBall_add_left {d : ℕ} (t x₀ x : Fin d → ℤ) (r : ℝ) :
    t + x ∈ latticeBall (t + x₀) r ↔ x ∈ latticeBall x₀ r := by
  rw [mem_latticeBall, mem_latticeBall, intL1Dist_add_left]

private lemma card_intLInfBall_eq {d : ℕ} (x₀ : Fin d → ℤ) (k : ℕ) :
    #(intLInfBall x₀ k) = (2 * k + 1) ^ d := by
  rw [intLInfBall_def, Fintype.card_piFinset]
  have hcard (i : Fin d) : #(Finset.Icc (x₀ i - (k : ℤ)) (x₀ i + (k : ℤ))) = 2 * k + 1 := by
    rw [Int.card_Icc, show x₀ i + (k : ℤ) + 1 - (x₀ i - (k : ℤ)) = ((2 * k + 1 : ℕ) : ℤ) by
      push_cast; ring, Int.toNat_natCast]
  simp [hcard]

/-- Polynomial volume lower bound: for $d \ge 1$ and $r \ge 1$, $d^{-d} r^d \le |B(x_0, r)|$. -/
theorem card_latticeBall_ge {d : ℕ} (hd : 1 ≤ d) (x₀ : Fin d → ℤ) {r : ℝ} (hr : 1 ≤ r) :
    (d : ℝ) ^ (-(d : ℤ)) * r ^ d ≤ (#(latticeBall x₀ r) : ℝ) := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let m : ℕ := ⌊r / (d : ℝ)⌋₊
  have hdm_le : d * m ≤ ⌊r⌋₊ := (Nat.le_floor_iff hr0).mpr <|
    calc ((d * m : ℕ) : ℝ) = (d : ℝ) * (m : ℝ) := by push_cast; ring
      _ ≤ (d : ℝ) * (r / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg hr0 hd_pos.le)) hd_pos.le
      _ = r := mul_div_cancel₀ r hd_pos.ne'
  have hsub : intLInfBall x₀ m ⊆ latticeBall x₀ r := by
    rw [latticeBall_def, ite_eq_left hr0]
    exact (intLInfBall_subset_intL1Ball_mul x₀ m).trans (intL1Ball_mono x₀ hdm_le)
  have hlt : r / (d : ℝ) ≤ (2 * m + 1 : ℕ) := by
    have hfl := Nat.lt_floor_add_one (r / (d : ℝ))
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m; push_cast; linarith
  calc (d : ℝ) ^ (-(d : ℤ)) * r ^ d = (r / (d : ℝ)) ^ d := by
        rw [zpow_neg, zpow_natCast, div_pow, inv_mul_eq_div]
    _ ≤ ((2 * m + 1 : ℕ) : ℝ) ^ d := pow_le_pow_left₀ (div_nonneg hr0 hd_pos.le) hlt d
    _ = (#(intLInfBall x₀ m) : ℝ) := by rw [card_intLInfBall_eq, Nat.cast_pow]
    _ ≤ (#(latticeBall x₀ r) : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)

/-- Existence of $V_1 \in (0, 2d]$ with $V_1 r^d \le |B(x_0, r)|$ for all $x_0$ and $r \ge 1$. -/
theorem exists_ball_volume_lower_bound {d : ℕ} (hd : 1 ≤ d) :
    ∃ V₁ > 0, V₁ ≤ 2 * (d : ℝ) ∧
      ∀ (x₀ : Fin d → ℤ) ⦃r : ℝ⦄, 1 ≤ r → V₁ * r ^ d ≤ (#(latticeBall x₀ r) : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨(d : ℝ) ^ (-(d : ℤ)), zpow_pos hd_pos _, ?_, fun x₀ r hr ↦ card_latticeBall_ge hd x₀ hr⟩
  linarith [zpow_le_one_of_nonpos₀ hd1 (by omega : -(d : ℤ) ≤ 0)]

/-- Polynomial volume upper bound: for $0 \le r$, $|B(x_0, r)| \le (2r + 1)^d$. -/
theorem card_latticeBall_le {d : ℕ} (x₀ : Fin d → ℤ) {r : ℝ} (hr : 0 ≤ r) :
    (#(latticeBall x₀ r) : ℝ) ≤ (2 * r + 1) ^ d := by
  have hsub : latticeBall x₀ r ⊆ intLInfBall x₀ ⌊r⌋₊ := by
    rw [latticeBall_def, ite_eq_left hr]; exact intL1Ball_subset_intLInfBall x₀ ⌊r⌋₊
  have hfl : (⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le hr
  calc (#(latticeBall x₀ r) : ℝ)
      ≤ (#(intLInfBall x₀ ⌊r⌋₊) : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ = ((2 * ⌊r⌋₊ + 1 : ℕ) : ℝ) ^ d := by rw [card_intLInfBall_eq, Nat.cast_pow]
    _ ≤ (2 * r + 1) ^ d := pow_le_pow_left₀ (by positivity) (by push_cast; linarith) d

private lemma intL1Dist_le_sub_of_chain {d N : ℕ} {γ : Fin (N + 1) → (Fin d → ℤ)}
    (hadj : ∀ k : Fin N, (SimpleGraph.latticeGraph d).Adj (γ k.castSucc) (γ k.succ))
    {i j : Fin (N + 1)} (hij : i ≤ j) : intL1Dist (γ i) (γ j) ≤ (j : ℕ) - (i : ℕ) := by
  suffices h : ∀ (m : ℕ) (b : Fin (N + 1)), (b : ℕ) = (i : ℕ) + m → intL1Dist (γ i) (γ b) ≤ m from
    h ((j : ℕ) - (i : ℕ)) j (by have : (i : ℕ) ≤ (j : ℕ) := hij; omega)
  intro m; induction m with
  | zero => intro b hb; have hEq : i = b := Fin.ext (by omega); subst hEq; simp
  | succ m ih =>
    intro b hb; let k : Fin N := ⟨(i : ℕ) + m, by omega⟩
    have h1 : intL1Dist (γ k.castSucc) (γ b) = 1 :=
      (Fin.ext (by simp [k, hb, Nat.add_assoc]) : b = k.succ) ▸
        latticeGraph_adj_iff_intL1Dist_eq_one.mp (hadj k)
    exact (intL1Dist_triangle _ (γ k.castSucc) _).trans
      (by rw [h1]; exact Nat.add_le_add_right (ih k.castSucc rfl) 1)

private lemma intL1Dist_eq_natDist_of_geodesic {d N : ℕ} {γ : Fin (N + 1) → (Fin d → ℤ)}
    (hadj : ∀ k : Fin N, (SimpleGraph.latticeGraph d).Adj (γ k.castSucc) (γ k.succ))
    (hend : intL1Dist (γ 0) (γ (Fin.last N)) = N) (i j : Fin (N + 1)) :
    intL1Dist (γ i) (γ j) = (i : ℕ).dist (j : ℕ) := by
  suffices hle : ∀ a b : Fin (N + 1), a ≤ b → intL1Dist (γ a) (γ b) = (b : ℕ) - (a : ℕ) by
    rcases le_total i j with hij | hji
    · rw [hle i j hij, Nat.dist_eq_sub_of_le hij]
    · rw [intL1Dist_comm, hle j i hji, Nat.dist_eq_sub_of_le_right hji]
  intro a b hab
  have h0a : intL1Dist (γ 0) (γ a) ≤ (a : ℕ) := by
    simpa using intL1Dist_le_sub_of_chain hadj (Fin.zero_le a)
  have hab' := intL1Dist_le_sub_of_chain hadj hab
  have hbN : intL1Dist (γ b) (γ (Fin.last N)) ≤ N - (b : ℕ) := by
    simpa using intL1Dist_le_sub_of_chain hadj (Fin.le_last b)
  have htri1 := intL1Dist_triangle (γ 0) (γ a) (γ (Fin.last N))
  have htri2 := intL1Dist_triangle (γ a) (γ b) (γ (Fin.last N))
  have hab_val : (a : ℕ) ≤ (b : ℕ) := hab; have hb_val : (b : ℕ) ≤ N := b.is_le; omega

private lemma intL1Dist_add_signedBasis (d : ℕ) (x w : Fin d → ℤ) (c : Fin d) (b : Bool) :
    intL1Dist (x + latticeSignedBasis d (c, b)) w + (x c - w c).natAbs =
      intL1Dist x w + (x c + (if b then 1 else -1) - w c).natAbs := by
  simp_rw [intL1Dist_def, intL1Norm_def, Pi.sub_apply, Pi.add_apply]
  have hrest : ∑ j ∈ Finset.univ.erase c, (x j + latticeSignedBasis d (c, b) j - w j).natAbs =
      ∑ j ∈ Finset.univ.erase c, (x j - w j).natAbs := Finset.sum_congr rfl fun j hj ↦ by
    rw [latticeSignedBasis_apply, ite_eq_right (Finset.ne_of_mem_erase hj), add_zero]
  rw [← Finset.add_sum_erase Finset.univ
        (fun j ↦ (x j + latticeSignedBasis d (c, b) j - w j).natAbs) (Finset.mem_univ c),
      ← Finset.add_sum_erase Finset.univ (fun j ↦ (x j - w j).natAbs) (Finset.mem_univ c),
      hrest, latticeSignedBasis_apply, ite_eq_left rfl]
  cases b <;> ac_rfl

private lemma exists_geodesic_step_in_latticeBall {d : ℕ} {x₀ x y : Fin d → ℤ} {r : ℝ} {L : ℕ}
    (hL : intL1Dist x y = L + 1) (hx : x ∈ latticeBall x₀ r) (hy : y ∈ latticeBall x₀ r) :
    ∃ z : Fin d → ℤ, (SimpleGraph.latticeGraph d).Adj x z ∧
      z ∈ latticeBall x₀ r ∧ intL1Dist z y = L := by
  let step (c : Fin d) : ℤ := if x c < y c then 1 else -1
  let z (c : Fin d) : Fin d → ℤ := x + latticeSignedBasis d (c, decide (x c < y c))
  have hz_adj (c : Fin d) : (SimpleGraph.latticeGraph d).Adj x (z c) :=
    ⟨(c, decide (x c < y c)), rfl⟩
  have hstep_eq (c : Fin d) : (if decide (x c < y c) then (1 : ℤ) else -1) = step c := by
    by_cases hlt : x c < y c <;> simp [step, hlt]
  have hz_dist (c : Fin d) (hne : x c ≠ y c) : intL1Dist (z c) y = L := by
    have h1 := intL1Dist_add_signedBasis d x y c (decide (x c < y c))
    rw [hstep_eq] at h1; dsimp only [z, step] at h1 ⊢; split_ifs at h1 <;> omega
  by_cases hdec : ∃ c : Fin d, x c ≠ y c ∧ (x c + step c - x₀ c).natAbs ≤ (x c - x₀ c).natAbs
  · obtain ⟨c, hne, hle_c⟩ := hdec
    have h1 := intL1Dist_add_signedBasis d x x₀ c (decide (x c < y c)); rw [hstep_eq] at h1
    have hzx₀ : intL1Dist (z c) x₀ ≤ intL1Dist x x₀ := by dsimp only [z]; omega
    exact ⟨z c, hz_adj c, mem_latticeBall.mpr ((Nat.cast_le.mpr hzx₀).trans
      (mem_latticeBall.mp hx)), hz_dist c hne⟩
  · push Not at hdec
    obtain ⟨c, hc_ne⟩ : ∃ c : Fin d, x c ≠ y c := by
      by_contra! hall; exact absurd (funext hall) (fun h ↦ by subst h; simp at hL)
    have hcol (j : Fin d) : (y j - x₀ j).natAbs = (x j - x₀ j).natAbs + (x j - y j).natAbs := by
      by_cases hj : x j = y j
      · simp [hj]
      · have hgt := hdec j hj; dsimp only [step] at hgt; split_ifs at hgt <;> omega
    have hsum_eq : intL1Dist y x₀ = intL1Dist x x₀ + intL1Dist x y := by
      simp only [intL1Dist_def, intL1Norm_def, Pi.sub_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ hcol j
    have hzx₀ : intL1Dist (z c) x₀ ≤ intL1Dist y x₀ := by
      have h1 := latticeGraph_adj_iff_intL1Dist_eq_one.mp (hz_adj c).symm
      have htri := intL1Dist_triangle (z c) x x₀; omega
    exact ⟨z c, hz_adj c, mem_latticeBall.mpr ((Nat.cast_le.mpr hzx₀).trans
      (mem_latticeBall.mp hy)), hz_dist c hc_ne⟩

private lemma exists_geodesic_chain_aux {d : ℕ} {x₀ : Fin d → ℤ} {r : ℝ} (L : ℕ)
    {x y : Fin d → ℤ} (hL : intL1Dist x y = L) (hx : x ∈ latticeBall x₀ r)
    (hy : y ∈ latticeBall x₀ r) : ∃ γ : Fin (L + 1) → (Fin d → ℤ),
      γ 0 = x ∧ γ (Fin.last L) = y ∧
      (∀ k : Fin L, (SimpleGraph.latticeGraph d).Adj (γ k.castSucc) (γ k.succ)) ∧
      (∀ k, γ k ∈ latticeBall x₀ r) := by
  induction L generalizing x with
  | zero =>
    have hxy := intL1Dist_eq_zero_iff.mp hL; subst hxy
    exact ⟨fun _ ↦ x, rfl, rfl, fun k ↦ k.elim0, fun _ ↦ hx⟩
  | succ L ih =>
    obtain ⟨z, hadj, hz_mem, hz_dist⟩ := exists_geodesic_step_in_latticeBall hL hx hy
    obtain ⟨γ', h0, hlast, hadj', hmem'⟩ := ih hz_dist hz_mem
    exact ⟨Fin.cons x γ', Fin.cons_zero _ _, by rw [← Fin.succ_last L, Fin.cons_succ, hlast],
      fun k ↦ Fin.cases (by simpa [h0] using hadj)
        (fun m ↦ by rw [Fin.castSucc_succ, Fin.cons_succ, Fin.cons_succ]; exact hadj' m) k,
      fun k ↦ Fin.cases hx (fun m ↦ by rw [Fin.cons_succ]; exact hmem' m) k⟩

/-- **Geodesic convexity of `latticeBall`**: any $x, y \in B(x_0, r)$ are joined by a lattice
geodesic $\gamma$ inside $B(x_0, r)$ satisfying $d(\gamma_i, \gamma_j) = |i - j|$. -/
theorem exists_geodesic_in_latticeBall {d : ℕ} {x₀ x y : Fin d → ℤ} {r : ℝ}
    (hx : x ∈ latticeBall x₀ r) (hy : y ∈ latticeBall x₀ r) :
    ∃ γ : Fin (intL1Dist x y + 1) → (Fin d → ℤ),
      γ 0 = x ∧ γ (Fin.last _) = y ∧
      (∀ k : Fin (intL1Dist x y), (SimpleGraph.latticeGraph d).Adj (γ k.castSucc) (γ k.succ)) ∧
      (∀ k, γ k ∈ latticeBall x₀ r) ∧
      (∀ i j, intL1Dist (γ i) (γ j) = (i : ℕ).dist (j : ℕ)) := by
  obtain ⟨γ, h0, hlast, hadj, hmem⟩ := exists_geodesic_chain_aux (intL1Dist x y) rfl hx hy
  exact ⟨γ, h0, hlast, hadj, hmem, intL1Dist_eq_natDist_of_geodesic hadj (by rw [h0, hlast])⟩

private lemma exists_nat_partition {n m : ℕ} (hm : 1 ≤ m) :
    ∃ s : Fin m → ℕ, (∀ i, s i = n / m ∨ s i = n / m + 1) ∧ ∑ i, s i = n := by
  let s : Fin m → ℕ := fun i ↦ n / m + if (i : ℕ) < n % m then 1 else 0
  refine ⟨s, fun i ↦ by dsimp only [s]; split_ifs <;> [right; left] <;> omega, ?_⟩
  let f : Fin (n % m) ↪ Fin m :=
    ⟨fun j ↦ ⟨j.1, lt_trans j.2 (Nat.mod_lt n (by omega))⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hEq : ({i : Fin m | (i : ℕ) < n % m} : Finset (Fin m)) = Finset.univ.map f := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ by subst hj; exact j.2⟩
  calc ∑ i : Fin m, s i = m * (n / m) + #{i : Fin m | (i : ℕ) < n % m} := by
        simp [s, Finset.sum_add_distrib, Finset.sum_boole]
    _ = n := by rw [hEq, Finset.card_map, Finset.card_fin]; exact Nat.div_add_mod n m

/-- Every $n \ge m \ge 1$ decomposes into $m$ summands in $\{n / m, n / m + 1\}$. -/
theorem exists_chain_steps {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∃ s : Fin m → ℕ, (∀ i, s i = n / m ∨ s i = n / m + 1) ∧ ∑ i, s i = n := by
  obtain ⟨t, ht_mem, ht_sum⟩ := exists_nat_partition (n := n - m) hm
  have hdiv : n / m = (n - m) / m + 1 := by
    conv_lhs => rw [← Nat.sub_add_cancel hmn]; exact Nat.add_div_right (n - m) (by omega)
  refine ⟨fun i ↦ t i + 1, fun i ↦ ?_, ?_⟩
  · rcases ht_mem i with h0 | h1 <;> [left; right] <;> dsimp only <;> rw [hdiv] <;> omega
  · rw [Finset.sum_add_distrib, ht_sum, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
    exact Nat.sub_add_cancel hmn

/-- **Geodesic chaining in `latticeBall`**: for $x, y \in B(x_0, r)$ and $m \ge 1$, there exist
$z_0, \ldots, z_m \in B(x_0, r)$ from $x$ to $y$ with steps in $\{d(x, y)/m, d(x, y)/m + 1\}$. -/
theorem exists_chain_points_in_latticeBall {d : ℕ} {x₀ x y : Fin d → ℤ} {r : ℝ}
    (hx : x ∈ latticeBall x₀ r) (hy : y ∈ latticeBall x₀ r) {m : ℕ} (hm : 1 ≤ m) :
    ∃ z : Fin (m + 1) → (Fin d → ℤ),
      z 0 = x ∧ z (Fin.last m) = y ∧ (∀ i, z i ∈ latticeBall x₀ r) ∧
      ∀ i : Fin m, intL1Dist (z i.castSucc) (z i.succ) = intL1Dist x y / m ∨
        intL1Dist (z i.castSucc) (z i.succ) = intL1Dist x y / m + 1 := by
  let u : ℕ := intL1Dist x y
  obtain ⟨γ, hγ0, hγlast, _, hγmem, hγdist⟩ := exists_geodesic_in_latticeBall hx hy
  obtain ⟨s, hs_step, hs_sum⟩ := exists_nat_partition (n := u) hm
  let P (i : Fin (m + 1)) : ℕ :=
    ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < (i : ℕ)), s j
  let idx (i : Fin (m + 1)) : Fin (u + 1) :=
    ⟨P i, Nat.lt_succ_of_le (hs_sum ▸ Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))⟩
  have hP0 : idx 0 = 0 := by ext; simp [idx, P]
  have hPlast : idx (Fin.last m) = Fin.last u := by ext; simp [idx, P, hs_sum]
  have hPsucc (i : Fin m) : P i.succ = P i.castSucc + s i := by
    have hfilter : Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < (i.succ : ℕ)) =
        insert i (Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < (i : ℕ))) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
        Finset.mem_insert, Fin.ext_iff]; omega
    have hnotMem : i ∉ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < (i : ℕ)) := by simp
    simp only [P, Fin.val_castSucc, hfilter, Finset.sum_insert hnotMem, add_comm (s i)]
  refine ⟨fun i ↦ γ (idx i), by dsimp only; rw [hP0, hγ0], by dsimp only; rw [hPlast, hγlast],
    fun i ↦ hγmem (idx i), fun i ↦ ?_⟩
  have hd_eq : intL1Dist (γ (idx i.castSucc)) (γ (idx i.succ)) = s i := by
    rw [hγdist]; simp only [idx, hPsucc i]
    exact (Nat.dist_eq_sub_of_le (Nat.le_add_right _ _)).trans (Nat.add_sub_cancel_left _ _)
  rw [hd_eq]; exact hs_step i

/-! ### 3. Boundaries, Closure, Discrete Laplacian, and Harmonicity -/

/-- Exterior vertex boundary $\partial A = \{y \in A^c : \exists x \in A,\, x \sim y\}$. -/
def extBoundary {d : ℕ} (A : Set (Fin d → ℤ)) : Set (Fin d → ℤ) :=
  {y ∈ Aᶜ | ∃ x ∈ A, (SimpleGraph.latticeGraph d).Adj x y}

/-- Definitional expansion of `Papers.«arxiv-2201.11947».extBoundary`. -/
theorem extBoundary_def {d : ℕ} (A : Set (Fin d → ℤ)) :
    extBoundary A = {y ∈ Aᶜ | ∃ x ∈ A, (SimpleGraph.latticeGraph d).Adj x y} := (rfl)

/-- Membership characterization for `Papers.«arxiv-2201.11947».extBoundary`. -/
@[simp, grind =] theorem mem_extBoundary {d : ℕ} {A : Set (Fin d → ℤ)} {y : Fin d → ℤ} :
    y ∈ extBoundary A ↔ y ∉ A ∧ ∃ x ∈ A, (SimpleGraph.latticeGraph d).Adj x y := (Iff.rfl)

/-- Discrete closure $\overline{A} = A \cup \partial A$ of $A \subseteq \mathbb{Z}^d$. -/
def latticeClosure {d : ℕ} (A : Set (Fin d → ℤ)) : Set (Fin d → ℤ) := A ∪ extBoundary A

/-- Definitional expansion of `Papers.«arxiv-2201.11947».latticeClosure`. -/
theorem latticeClosure_def {d : ℕ} (A : Set (Fin d → ℤ)) :
    latticeClosure A = A ∪ extBoundary A := (rfl)

/-- Membership characterization for `Papers.«arxiv-2201.11947».latticeClosure`. -/
@[simp, grind =] theorem mem_latticeClosure {d : ℕ} {A : Set (Fin d → ℤ)} {y : Fin d → ℤ} :
    y ∈ latticeClosure A ↔ y ∈ A ∨ y ∈ extBoundary A := (Iff.rfl)

/-- Every lattice neighbor $y$ of a point $x \in A$ lies in `latticeClosure A`. -/
theorem neighbor_mem_latticeClosure {d : ℕ} {A : Set (Fin d → ℤ)} {x y : Fin d → ℤ}
    (hx : x ∈ A) (hadj : (SimpleGraph.latticeGraph d).Adj x y) : y ∈ latticeClosure A := by
  classical exact if hy : y ∈ A then Or.inl hy else Or.inr ⟨hy, x, hx, hadj⟩

/-- Interior vertex boundary $\partial_i A = \{y \in A : \exists x \in A^c,\, x \sim y\}$. -/
def intBoundary {d : ℕ} (A : Set (Fin d → ℤ)) : Set (Fin d → ℤ) :=
  {y ∈ A | ∃ x ∈ Aᶜ, (SimpleGraph.latticeGraph d).Adj x y}

/-- Definitional expansion of `Papers.«arxiv-2201.11947».intBoundary`. -/
theorem intBoundary_def {d : ℕ} (A : Set (Fin d → ℤ)) :
    intBoundary A = {y ∈ A | ∃ x ∈ Aᶜ, (SimpleGraph.latticeGraph d).Adj x y} := (rfl)

/-- Membership characterization for `Papers.«arxiv-2201.11947».intBoundary`. -/
@[simp, grind =] theorem mem_intBoundary {d : ℕ} {A : Set (Fin d → ℤ)} {y : Fin d → ℤ} :
    y ∈ intBoundary A ↔ y ∈ A ∧ ∃ x ∉ A, (SimpleGraph.latticeGraph d).Adj x y := (Iff.rfl)

/-- Finite exterior boundary of a `Finset` $A \subseteq \mathbb{Z}^d$. -/
def finsetExtBoundary {d : ℕ} (A : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  A.biUnion (fun x ↦ (SimpleGraph.latticeGraph d).neighborFinset x) \ A

/-- Definitional expansion of `Papers.«arxiv-2201.11947».finsetExtBoundary`. -/
theorem finsetExtBoundary_def {d : ℕ} (A : Finset (Fin d → ℤ)) : finsetExtBoundary A =
    A.biUnion (fun x ↦ (SimpleGraph.latticeGraph d).neighborFinset x) \ A := (rfl)

/-- Set coercion of `finsetExtBoundary A` equals `extBoundary (A : Set (Fin d → ℤ))`. -/
@[simp] theorem coe_finsetExtBoundary {d : ℕ} (A : Finset (Fin d → ℤ)) :
    (finsetExtBoundary A : Set (Fin d → ℤ)) = extBoundary (A : Set (Fin d → ℤ)) := by
  ext y; simp only [finsetExtBoundary_def, Finset.coe_sdiff, Finset.coe_biUnion, Set.mem_sdiff,
    Set.mem_iUnion, Finset.mem_coe, SimpleGraph.mem_neighborFinset, mem_extBoundary]; tauto

/-- Membership characterization for `Papers.«arxiv-2201.11947».finsetExtBoundary`. -/
theorem mem_finsetExtBoundary {d : ℕ} {A : Finset (Fin d → ℤ)} {y : Fin d → ℤ} :
    y ∈ finsetExtBoundary A ↔ y ∉ A ∧ ∃ x ∈ A, (SimpleGraph.latticeGraph d).Adj x y := by
  rw [← Finset.mem_coe, coe_finsetExtBoundary, mem_extBoundary]; simp

/-- Finite discrete closure $A \cup \partial A$ of a `Finset` $A \subseteq \mathbb{Z}^d$. -/
def finsetClosure {d : ℕ} (A : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  A ∪ finsetExtBoundary A

/-- Definitional expansion of `Papers.«arxiv-2201.11947».finsetClosure`. -/
theorem finsetClosure_def {d : ℕ} (A : Finset (Fin d → ℤ)) :
    finsetClosure A = A ∪ finsetExtBoundary A := (rfl)

/-- Set coercion of `finsetClosure A` equals `latticeClosure (A : Set (Fin d → ℤ))`. -/
@[simp] theorem coe_finsetClosure {d : ℕ} (A : Finset (Fin d → ℤ)) :
    (finsetClosure A : Set (Fin d → ℤ)) = latticeClosure (A : Set (Fin d → ℤ)) := by
  rw [finsetClosure_def, Finset.coe_union, coe_finsetExtBoundary, latticeClosure_def]

/-- Membership characterization for `Papers.«arxiv-2201.11947».finsetClosure`. -/
theorem mem_finsetClosure {d : ℕ} {A : Finset (Fin d → ℤ)} {y : Fin d → ℤ} :
    y ∈ finsetClosure A ↔ y ∈ A ∨ y ∈ finsetExtBoundary A := by
  rw [finsetClosure_def, Finset.mem_union]

/-- Finite interior boundary of a `Finset` $A \subseteq \mathbb{Z}^d$. -/
def finsetIntBoundary {d : ℕ} (A : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  A.filter fun y ↦ ∃ x ∈ (SimpleGraph.latticeGraph d).neighborFinset y, x ∉ A

/-- Definitional expansion of `Papers.«arxiv-2201.11947».finsetIntBoundary`. -/
theorem finsetIntBoundary_def {d : ℕ} (A : Finset (Fin d → ℤ)) : finsetIntBoundary A =
    A.filter fun y ↦ ∃ x ∈ (SimpleGraph.latticeGraph d).neighborFinset y, x ∉ A := (rfl)

/-- Set coercion of `finsetIntBoundary A` equals `intBoundary (A : Set (Fin d → ℤ))`. -/
@[simp] theorem coe_finsetIntBoundary {d : ℕ} (A : Finset (Fin d → ℤ)) :
    (finsetIntBoundary A : Set (Fin d → ℤ)) = intBoundary (A : Set (Fin d → ℤ)) := by
  ext y; simp only [finsetIntBoundary_def, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe,
    SimpleGraph.mem_neighborFinset, mem_intBoundary]
  exact and_congr_right fun _ ↦ exists_congr fun x ↦
    ⟨fun ⟨hadj, hx⟩ ↦ ⟨hx, hadj.symm⟩, fun ⟨hx, hadj⟩ ↦ ⟨hadj.symm, hx⟩⟩

/-- Membership characterization for `Papers.«arxiv-2201.11947».finsetIntBoundary`. -/
theorem mem_finsetIntBoundary {d : ℕ} {A : Finset (Fin d → ℤ)} {y : Fin d → ℤ} :
    y ∈ finsetIntBoundary A ↔ y ∈ A ∧ ∃ x ∉ A, (SimpleGraph.latticeGraph d).Adj x y := by
  rw [← Finset.mem_coe, coe_finsetIntBoundary, mem_intBoundary]; simp

/-- Normalized discrete Laplacian $\Delta f(x) = \frac{1}{2d} \sum_{y \sim x} (f(x) - f(y))$. -/
def latticeLaplacian {d : ℕ} (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ℝ :=
  (1 / (2 * (d : ℝ))) * ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset x, (f x - f y)

/-- Definitional expansion of `Papers.«arxiv-2201.11947».latticeLaplacian`. -/
theorem latticeLaplacian_def {d : ℕ} (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    latticeLaplacian f x = (1 / (2 * (d : ℝ))) *
      ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset x, (f x - f y) := (rfl)

/-- For $d \ge 1$, $\Delta f(x) = f(x) - \frac{1}{2d} \sum_{y \sim x} f(y)$. -/
theorem latticeLaplacian_eq_self_sub_avg {d : ℕ} (hd : 1 ≤ d) (f : (Fin d → ℤ) → ℝ)
    (x : Fin d → ℤ) : latticeLaplacian f x =
      f x - (1 / (2 * (d : ℝ))) * ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset x, f y := by
  have hd_ne : 2 * (d : ℝ) ≠ 0 := by have : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega); positivity
  rw [latticeLaplacian_def, Finset.sum_sub_distrib, Finset.sum_const,
    SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.degree_latticeGraph, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat, mul_sub, ← mul_assoc, one_div_mul_cancel hd_ne, one_mul]

/-- Discrete harmonicity on $A \subseteq \mathbb{Z}^d$: $\Delta f(x) = 0$ for every $x \in A$. -/
def IsLatticeHarmonicOn {d : ℕ} (A : Set (Fin d → ℤ)) (f : (Fin d → ℤ) → ℝ) : Prop :=
  ∀ x ∈ A, latticeLaplacian f x = 0

/-- Definitional expansion of `Papers.«arxiv-2201.11947».IsLatticeHarmonicOn`. -/
theorem isLatticeHarmonicOn_def {d : ℕ} (A : Set (Fin d → ℤ)) (f : (Fin d → ℤ) → ℝ) :
    IsLatticeHarmonicOn A f = (∀ x ∈ A, latticeLaplacian f x = 0) := (rfl)

/-- Characterization of `IsLatticeHarmonicOn` by pointwise vanishing of `latticeLaplacian`. -/
@[simp, grind =] theorem isLatticeHarmonicOn_iff {d : ℕ} {A : Set (Fin d → ℤ)}
    {f : (Fin d → ℤ) → ℝ} : IsLatticeHarmonicOn A f ↔ ∀ x ∈ A, latticeLaplacian f x = 0 :=
  (Iff.rfl)

/-- Mean-value characterization of discrete harmonicity for $d \ge 1$. -/
theorem isLatticeHarmonicOn_iff_sum_neighbors {d : ℕ} (hd : 1 ≤ d) {A : Set (Fin d → ℤ)}
    {f : (Fin d → ℤ) → ℝ} : IsLatticeHarmonicOn A f ↔ ∀ x ∈ A,
      f x = (1 / (2 * (d : ℝ))) * ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset x, f y := by
  rw [isLatticeHarmonicOn_iff]
  exact forall₂_congr fun x _ ↦ by rw [latticeLaplacian_eq_self_sub_avg hd, sub_eq_zero]

/-- **Single-step Harnack inequality**: if $d \ge 1$, $h \ge 0$ on $\overline{A}$, $h$ is harmonic
on $A$, $x \in A$, and $x \sim y$, then $h(y) \le 2d \, h(x)$. -/
theorem le_two_mul_of_isLatticeHarmonicOn_of_adj {d : ℕ} (hd : 1 ≤ d) {A : Set (Fin d → ℤ)}
    {h : (Fin d → ℤ) → ℝ} (h_nonneg : ∀ z ∈ latticeClosure A, 0 ≤ h z)
    (hharm : IsLatticeHarmonicOn A h) {x y : Fin d → ℤ} (hx : x ∈ A)
    (hadj : (SimpleGraph.latticeGraph d).Adj x y) : h y ≤ (2 * (d : ℝ)) * h x := by
  have hd_pos : (0 : ℝ) < 2 * (d : ℝ) := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega); positivity
  have hmean := (isLatticeHarmonicOn_iff_sum_neighbors hd).mp hharm x hx
  rw [show (2 * (d : ℝ)) * h x = ∑ z ∈ (SimpleGraph.latticeGraph d).neighborFinset x, h z by
    rw [hmean, ← mul_assoc, mul_one_div_cancel hd_pos.ne', one_mul]]
  exact Finset.single_le_sum
    (fun z hz ↦ h_nonneg z (neighbor_mem_latticeClosure hx
      ((SimpleGraph.mem_neighborFinset (SimpleGraph.latticeGraph d) x z).mp hz)))
    ((SimpleGraph.mem_neighborFinset (SimpleGraph.latticeGraph d) x y).mpr hadj)

end Papers.arxiv_2201_11947
end
end
