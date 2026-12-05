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

public import Papers.arxiv_2201_11947.Balayage
public import Papers.arxiv_2201_11947.UniformGreenTwo

/-!
# Scale-Invariant Elliptic Harnack Inequality on $\mathbb{Z}^d$

This module formalizes Theorem 1.1 (`\label{t:ehi}`, `\label{eq:ehi}`), Section 2
(`\label{sec:ehiproof}`), and the oscillation contraction and Strong Liouville corollaries of
`arXiv:2201.11947v3` on $\mathbb{Z}^d$ (`Fin d → ℤ`) under standard Lean axioms:
1. **One-dimensional harmonic characterization and EHI**: harmonic functions on $\mathbb{Z}$ are
   affine $h(k) = \alpha k + \beta$, yielding $h(y) \le 3 \, h(z)$ on $B(x_0, R / 2)$.
2. **Small-radius Harnack inequality ($R \le 32$, `\label{eq:mehi}`)**: geodesic chaining of the
   single-step Harnack bound gives $\max_{B(x_0, R / 2)} h \le (2d)^{32} \min_{B(x_0, R / 2)} h$.
3. **Quarter-ball Harnack inequality ($R > 32$, `\label{eq:hsm}`)**: combining the Balayage
   formula on $A = B(x_0, R / 2)$ with the quarter-ball Green ratio comparison yields
   $h(x_1) \le C \, h(x_2)$ for $x_1, x_2 \in B(x_0, R / 4)$.
4. **Ball chaining (`\label{eq:mehi1}`) and Theorem 1.1 (`\label{t:ehi}`, `\label{eq:ehi}`)**:
   covering a geodesic in $B(x_0, R / 2)$ by $16$ sub-balls of radius $R / 2$ yields the
   scale-invariant Elliptic Harnack Inequality in both pointwise and $\max / \min$ forms.
5. **Oscillation contraction and Strong Liouville theorem**: quantitative decay
   $\mathrm{Osc}(h, B(x_0, R / 2)) \le (1 - \delta) \, \mathrm{Osc}(h, B(x_0, R))$ and
   constancy of globally nonnegative harmonic functions on $\mathbb{Z}^d$.

## Main declarations

- `Papers.«arxiv-2201.11947».isLatticeHarmonicOn_univ_one_iff_affine`
- `Papers.«arxiv-2201.11947».harnack_one_of_ball`
- `Papers.«arxiv-2201.11947».harnack_le_thirtyTwo`
- `Papers.«arxiv-2201.11947».exists_quarterBall_harnack`
- `Papers.«arxiv-2201.11947».elliptic_harnack_pointwise`
- `Papers.«arxiv-2201.11947».elliptic_harnack_max_min`
- `Papers.«arxiv-2201.11947».finsetOsc`
- `Papers.«arxiv-2201.11947».exists_oscillation_contraction`
- `Papers.«arxiv-2201.11947».eq_const_of_isLatticeHarmonicOn_univ_of_nonneg`
- `Papers.«arxiv-2201.11947».elliptic_harnack_two_witness`

## Source correspondence

- `arXiv:2201.11947v3` (`arxiv_submissionv3.tex`): Section 1
  (lines 215–220, 274–277), Theorem 1.1 (`\label{t:ehi}`, `\label{eq:ehi}`), and Section 2
  (`\label{sec:ehiproof}`, lines 302–421, `\label{eq:mehi}`, `\label{eq:hsm}`, `\label{eq:mehi1}`).

-/

public section
noncomputable section
namespace Papers.arxiv_2201_11947

open Combinatorics.Grid Filter Function MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory
  Set TauCeti.Probability
open scoped ENNReal Finset

/-! ### 1. One-Dimensional Harmonic Functions and $d = 1$ Elliptic Harnack Inequality -/

section DimOne

private def ptOne (k : ℤ) : Fin 1 → ℤ := fun _ ↦ k

private lemma sum_neighbors_one (f : (Fin 1 → ℤ) → ℝ) (x : Fin 1 → ℤ) :
    ∑ y ∈ (SimpleGraph.latticeGraph 1).neighborFinset x, f y =
      f (x + latticeSignedBasis 1 (0, true)) + f (x + latticeSignedBasis 1 (0, false)) := by
  rw [SimpleGraph.neighborFinset_latticeGraph,
    Finset.sum_image fun p _ q _ hpq ↦ latticeSignedBasis_injective 1 (add_left_cancel hpq),
    Fintype.sum_prod_type, Fin.sum_univ_one, Fintype.sum_bool]

private lemma ptOne_add_true (k : ℤ) :
    ptOne k + latticeSignedBasis 1 (0, true) = ptOne (k + 1) := by
  ext i; fin_cases i; simp [ptOne]

private lemma ptOne_add_false (k : ℤ) :
    ptOne k + latticeSignedBasis 1 (0, false) = ptOne (k - 1) := by
  ext i; fin_cases i; simp [ptOne, sub_eq_add_neg]

private lemma laplacian_ptOne_eq_zero_iff (f : (Fin 1 → ℤ) → ℝ) (k : ℤ) :
    latticeLaplacian f (ptOne k) = 0 ↔
      f (ptOne (k + 1)) - f (ptOne k) = f (ptOne k) - f (ptOne (k - 1)) := by
  rw [latticeLaplacian_eq_self_sub_avg le_rfl, sum_neighbors_one, ptOne_add_true, ptOne_add_false]
  push_cast; constructor <;> intro h <;> linarith

private lemma affine_on_interval_of_step {g : ℤ → ℝ} {m : ℕ}
    (hstep : ∀ k : ℤ, k.natAbs ≤ m → g (k + 1) - g k = g k - g (k - 1)) :
    ∀ k : ℤ, k.natAbs ≤ m + 1 → g k = (g 1 - g 0) * (k : ℝ) + g 0 := by
  let α : ℝ := g 1 - g 0
  let β : ℝ := g 0
  have hpos : ∀ n : ℕ, n ≤ m + 1 → g (n : ℤ) = α * (n : ℝ) + β := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      rcases n with _ | _ | k
      · simp [β]
      · simp [α, β]
      · have h0 := ih k (by omega) (by omega)
        have h1 := ih (k + 1) (by omega) (by omega)
        have hs := hstep ((k + 1 : ℕ) : ℤ) (by simp; omega)
        have hsucc : ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) := by push_cast; ring
        have hpred : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
        rw [hsucc, hpred] at hs
        have h0' : g (k : ℤ) = α * (k : ℝ) + β := h0
        have h1' : g ((k + 1 : ℕ) : ℤ) = α * ((k : ℝ) + 1) + β := by
          simpa only [Nat.cast_add, Nat.cast_one] using h1
        have hs' : g ((k + 2 : ℕ) : ℤ) = 2 * g ((k + 1 : ℕ) : ℤ) - g (k : ℤ) := by linarith
        have hcast : ((k + 1 + 1 : ℕ) : ℤ) = ((k + 2 : ℕ) : ℤ) := by push_cast; ring
        change g (((k + 1 + 1 : ℕ) : ℤ)) = α * (((k + 1 + 1 : ℕ) : ℝ)) + β
        rw [hcast, hs', h1', h0']; push_cast; ring
  have hneg : ∀ n : ℕ, n ≤ m + 1 → g (-(n : ℤ)) = α * (-(n : ℝ)) + β := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      rcases n with _ | _ | k
      · simp [β]
      · have hs := hstep 0 (by simp)
        have h1 := hpos 1 (by omega)
        simp only [zero_add, zero_sub, Nat.cast_one] at hs h1 ⊢
        have hneg1 : g (-1) = α * (-1 : ℝ) + β := by dsimp [α, β] at h1 ⊢; linarith
        simpa using hneg1
      · have h0 := ih k (by omega) (by omega)
        have h1 := ih (k + 1) (by omega) (by omega)
        have hs := hstep (-((k + 1 : ℕ) : ℤ)) (by simp; omega)
        have hsucc : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by push_cast; ring
        have hpred : -((k + 1 : ℕ) : ℤ) - 1 = -((k + 2 : ℕ) : ℤ) := by push_cast; ring
        rw [hsucc, hpred] at hs
        have h0' : g (-(k : ℤ)) = α * (-(k : ℝ)) + β := h0
        have h1' : g (-((k + 1 : ℕ) : ℤ)) = α * (-((k : ℝ) + 1)) + β := by
          simpa only [Nat.cast_add, Nat.cast_one] using h1
        have hs' : g (-((k + 2 : ℕ) : ℤ)) = 2 * g (-((k + 1 : ℕ) : ℤ)) - g (-(k : ℤ)) := by
          linarith
        have hcast : (-((k + 1 + 1 : ℕ) : ℤ)) = -((k + 2 : ℕ) : ℤ) := by push_cast; ring
        change g (-((k + 1 + 1 : ℕ) : ℤ)) = α * (-((k + 1 + 1 : ℕ) : ℝ)) + β
        rw [hcast, hs', h1', h0']; push_cast; ring
  intro k hk
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact hpos n (by simpa using hk)
  · simp only [Int.natAbs_neg, Int.natAbs_natCast] at hk
    simpa using hneg n hk

/-- **Affine characterization of discrete harmonic functions on $\mathbb{Z}$**:
a function $h : \mathbb{Z}^1 \to \mathbb{R}$ is discrete harmonic everywhere iff
$h(k) = \alpha k + \beta$ for some $\alpha, \beta \in \mathbb{R}$. -/
theorem isLatticeHarmonicOn_univ_one_iff_affine (h : (Fin 1 → ℤ) → ℝ) :
    IsLatticeHarmonicOn Set.univ h ↔
      ∃ α β : ℝ, ∀ k : ℤ, h (fun _ ↦ k) = α * (k : ℝ) + β := by
  constructor
  · intro hharm
    refine ⟨h (ptOne 1) - h (ptOne 0), h (ptOne 0), fun k ↦ ?_⟩
    exact affine_on_interval_of_step (g := fun j ↦ h (ptOne j)) (m := k.natAbs)
      (fun j _ ↦ (laplacian_ptOne_eq_zero_iff h j).mp
        ((isLatticeHarmonicOn_iff.mp hharm) _ (Set.mem_univ _)))
      k (Nat.le_succ _)
  · rintro ⟨α, β, haff⟩
    refine isLatticeHarmonicOn_iff.mpr fun x _ ↦ ?_
    have hx : x = ptOne (x 0) := by ext i; fin_cases i; rfl
    rw [hx, laplacian_ptOne_eq_zero_iff]
    change h (fun _ ↦ x 0 + 1) - h (fun _ ↦ x 0) = h (fun _ ↦ x 0) - h (fun _ ↦ x 0 - 1)
    rw [haff, haff, haff]; push_cast; ring

/-- **One-dimensional Elliptic Harnack Inequality on balls**: for $d = 1$,
$R \ge 1$, and any $h \ge 0$ on $\overline{B(x_0, R)}$ discrete harmonic on $B(x_0, R)$,
$h(y) \le 3 \, h(z)$ for all $y, z \in B(x_0, R / 2)$. -/
theorem harnack_one_of_ball (x₀ : Fin 1 → ℤ) {R : ℝ} (hR : 1 ≤ R)
    {h : (Fin 1 → ℤ) → ℝ}
    (h_nn : ∀ z ∈ latticeClosure (latticeBall x₀ R : Set (Fin 1 → ℤ)), 0 ≤ h z)
    (hharm : IsLatticeHarmonicOn (latticeBall x₀ R : Set (Fin 1 → ℤ)) h)
    {y z : Fin 1 → ℤ} (hy : y ∈ latticeBall x₀ (R / 2)) (hz : z ∈ latticeBall x₀ (R / 2)) :
    h y ≤ 3 * h z := by
  let m : ℕ := ⌊R⌋₊
  have hm1 : 1 ≤ m := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; exact hR)
  let g : ℤ → ℝ := fun k ↦ h (x₀ + ptOne k)
  have hdist_pt (k : ℤ) : intL1Dist (x₀ + ptOne k) x₀ = k.natAbs := by
    rw [intL1Dist_def, add_sub_cancel_left, intL1Norm_def, Fin.sum_univ_one]; rfl
  have hmem_ball (k : ℤ) (hk : k.natAbs ≤ m) :
      x₀ + ptOne k ∈ latticeBall x₀ R := by
    rw [mem_latticeBall, hdist_pt]
    exact (Nat.cast_le.mpr hk).trans (Nat.floor_le (by linarith))
  have hstep (k : ℤ) (hk : k.natAbs ≤ m) : g (k + 1) - g k = g k - g (k - 1) := by
    have hlap := (isLatticeHarmonicOn_iff.mp hharm) (x₀ + ptOne k)
      (Finset.mem_coe.mpr (hmem_ball k hk))
    rw [latticeLaplacian_eq_self_sub_avg le_rfl, sum_neighbors_one] at hlap
    have h1 : x₀ + ptOne k + latticeSignedBasis 1 (0, true) = x₀ + ptOne (k + 1) := by
      rw [add_assoc, ptOne_add_true]
    have h2 : x₀ + ptOne k + latticeSignedBasis 1 (0, false) = x₀ + ptOne (k - 1) := by
      rw [add_assoc, ptOne_add_false]
    rw [h1, h2] at hlap
    dsimp [g]; push_cast at hlap; linarith
  have haff := affine_on_interval_of_step (g := g) (m := m) hstep
  let α : ℝ := g 1 - g 0
  let β : ℝ := g 0
  have hcl_bound (s : ℤ) (hs : s.natAbs = m + 1) : 0 ≤ α * (s : ℝ) + β := by
    rw [← haff s (by omega)]
    dsimp [g]
    refine h_nn (x₀ + ptOne s) (mem_latticeClosure.mpr (Or.inr (mem_extBoundary.mpr ⟨?_, ?_⟩)))
    · rw [Finset.mem_coe, mem_latticeBall, hdist_pt, hs, not_le]
      push_cast; exact Nat.lt_floor_add_one R
    · rcases Int.eq_nat_or_neg s with ⟨n, rfl | rfl⟩
      · have hn : n = m + 1 := by simpa using hs
        subst hn
        refine ⟨x₀ + ptOne (m : ℤ), Finset.mem_coe.mpr (hmem_ball m (by simp)), ?_⟩
        rw [latticeGraph_eq_intLatticeGraph, SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one,
          intL1Dist_def, add_sub_add_left_eq_sub, intL1Norm_def, Fin.sum_univ_one]
        simp [ptOne]
      · simp only [Int.natAbs_neg, Int.natAbs_natCast] at hs
        subst hs
        refine ⟨x₀ + ptOne (-(m : ℤ)), Finset.mem_coe.mpr (hmem_ball (-(m : ℤ)) (by simp)), ?_⟩
        rw [latticeGraph_eq_intLatticeGraph, SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one,
          intL1Dist_def, add_sub_add_left_eq_sub, intL1Norm_def, Fin.sum_univ_one]
        simp [ptOne]
  have hpos_m1 : 0 ≤ α * ((m + 1 : ℕ) : ℝ) + β :=
    hcl_bound ((m + 1 : ℕ) : ℤ) (by omega)
  have hneg_m1 : 0 ≤ -α * ((m + 1 : ℕ) : ℝ) + β := by
    have h1 := hcl_bound (-((m + 1 : ℕ) : ℤ)) (by omega)
    push_cast at h1 ⊢; linarith
  have hR_lt : R < ((m + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one R
  have hm_ge_half : R / 2 ≤ (m : ℝ) := by
    have hm_r : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm1
    have hlt : R < (m : ℝ) + 1 := by simpa using Nat.lt_floor_add_one R
    linarith
  have hcoord_bound {w : Fin 1 → ℤ} (hw : w ∈ latticeBall x₀ (R / 2)) :
      w = x₀ + ptOne (w 0 - x₀ 0) ∧ 2 * ((w 0 - x₀ 0 : ℤ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ∧
        -((m + 1 : ℕ) : ℝ) ≤ 2 * ((w 0 - x₀ 0 : ℤ) : ℝ) := by
    have hw_eq : w = x₀ + ptOne (w 0 - x₀ 0) := by
      ext i; fin_cases i; simp [ptOne]
    have hdist_le : (((w 0 - x₀ 0).natAbs : ℕ) : ℝ) ≤ R / 2 := by
      have h1 := mem_latticeBall.mp hw
      rw [intL1Dist_def, intL1Norm_def, Fin.sum_univ_one] at h1
      exact h1
    have habs_le : ((w 0 - x₀ 0 : ℤ) : ℝ) ≤ ((w 0 - x₀ 0).natAbs : ℝ) ∧
        -((w 0 - x₀ 0).natAbs : ℝ) ≤ ((w 0 - x₀ 0 : ℤ) : ℝ) := by
      rcases Int.eq_nat_or_neg (w 0 - x₀ 0) with ⟨n, hn | hn⟩ <;> rw [hn] <;> simp
    exact ⟨hw_eq, by linarith, by linarith⟩
  obtain ⟨hy_eq, hy_up, hy_lo⟩ := hcoord_bound hy
  obtain ⟨hz_eq, hz_up, hz_lo⟩ := hcoord_bound hz
  have hgy : h y = α * ((y 0 - x₀ 0 : ℤ) : ℝ) + β := by
    have h1 := haff (y 0 - x₀ 0) (by
      have hm := mem_latticeBall.mp hy
      rw [intL1Dist_def, intL1Norm_def, Fin.sum_univ_one] at hm
      have h2 : (((y 0 - x₀ 0).natAbs : ℕ) : ℝ) ≤ m := hm.trans hm_ge_half
      have h3 : (y 0 - x₀ 0).natAbs ≤ m := by exact_mod_cast h2
      omega)
    dsimp only [g] at h1
    rw [← hy_eq] at h1
    exact h1
  have hgz : h z = α * ((z 0 - x₀ 0 : ℤ) : ℝ) + β := by
    have h1 := haff (z 0 - x₀ 0) (by
      have hm := mem_latticeBall.mp hz
      rw [intL1Dist_def, intL1Norm_def, Fin.sum_univ_one] at hm
      have h2 : (((z 0 - x₀ 0).natAbs : ℕ) : ℝ) ≤ m := hm.trans hm_ge_half
      have h3 : (z 0 - x₀ 0).natAbs ≤ m := by exact_mod_cast h2
      omega)
    dsimp only [g] at h1
    rw [← hz_eq] at h1
    exact h1
  have h2y_le : 2 * h y ≤ 3 * β := by
    rw [hgy]
    rcases le_total 0 α with hα0 | hα0
    · nlinarith
    · nlinarith
  have h2z_ge : β ≤ 2 * h z := by
    rw [hgz]
    rcases le_total 0 α with hα0 | hα0
    · nlinarith
    · nlinarith
  linarith

end DimOne

/-! ### 2. Small-Radius Elliptic Harnack Inequality ($R \le 32$, `\label{eq:mehi}`) -/

section SmallRadius

/-- **Small-radius Elliptic Harnack Inequality (`\label{eq:mehi}`, lines 386–395)**: for any
$d \ge 1$, $1 \le R \le 32$, and $h \ge 0$ on $\overline{B(x_0, R)}$ discrete harmonic on
$B(x_0, R)$, $h(y) \le (2d)^{32} h(z)$ for all $y, z \in B(x_0, R / 2)$. -/
theorem harnack_le_thirtyTwo {d : ℕ} (hd : 1 ≤ d) (x₀ : Fin d → ℤ) {R : ℝ}
    (hR1 : 1 ≤ R) (hR32 : R ≤ 32) {h : (Fin d → ℤ) → ℝ}
    (h_nn : ∀ z ∈ latticeClosure (latticeBall x₀ R : Set (Fin d → ℤ)), 0 ≤ h z)
    (hharm : IsLatticeHarmonicOn (latticeBall x₀ R : Set (Fin d → ℤ)) h)
    {y z : Fin d → ℤ} (hy : y ∈ latticeBall x₀ (R / 2)) (hz : z ∈ latticeBall x₀ (R / 2)) :
    h y ≤ (2 * (d : ℝ)) ^ 32 * h z := by
  let L : ℕ := intL1Dist y z
  obtain ⟨γ, hγ0, hγlast, hadj, hγmem, _⟩ := exists_geodesic_in_latticeBall hy hz
  have hL32 : L ≤ 32 := by
    have htri : (L : ℝ) ≤ (intL1Dist y x₀ : ℝ) + (intL1Dist z x₀ : ℝ) := by
      rw [intL1Dist_comm z x₀]; exact_mod_cast intL1Dist_triangle y x₀ z
    have h32 : (L : ℝ) ≤ 32 := by linarith [mem_latticeBall.mp hy, mem_latticeBall.mp hz]
    exact_mod_cast h32
  have h2d_ge1 : (1 : ℝ) ≤ 2 * (d : ℝ) := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hwalk (k : ℕ) (hk : k ≤ L) :
      h (γ 0) ≤ (2 * (d : ℝ)) ^ k * h (γ ⟨k, Nat.lt_succ_of_le hk⟩) := by
    induction k with
    | zero => simp
    | succ k ih =>
      let idx : Fin L := ⟨k, by omega⟩
      have hmemB : γ idx.succ ∈ (latticeBall x₀ R : Set (Fin d → ℤ)) :=
        Finset.mem_coe.mpr (latticeBall_mono x₀ (by linarith) (hγmem idx.succ))
      have hstep :=
        le_two_mul_of_isLatticeHarmonicOn_of_adj hd h_nn hharm hmemB (hadj idx).symm
      have hsucc_eq : idx.succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
      calc h (γ 0)
          ≤ (2 * (d : ℝ)) ^ k * h (γ idx.castSucc) := ih (by omega)
        _ ≤ (2 * (d : ℝ)) ^ k * ((2 * (d : ℝ)) * h (γ idx.succ)) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = (2 * (d : ℝ)) ^ (k + 1) * h (γ ⟨k + 1, Nat.lt_succ_of_le hk⟩) := by
            rw [hsucc_eq, pow_succ']; ring
  have hhz_nn : 0 ≤ h z := h_nn z (mem_latticeClosure.mpr (Or.inl
    (Finset.mem_coe.mpr (latticeBall_mono x₀ (by linarith) hz))))
  have hL_bound : h y ≤ (2 * (d : ℝ)) ^ L * h z := by
    have h1 := hwalk L le_rfl
    have hlast_eq : (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) = Fin.last L := rfl
    rwa [hγ0, hlast_eq, hγlast] at h1
  exact hL_bound.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h2d_ge1 hL32) hhz_nn)

end SmallRadius

/-! ### 3. Quarter-Ball Harnack (`\label{eq:hsm}`) and Ball-Chaining (`\label{eq:mehi1}`) -/

section LargeRadius

/-- **Quarter-ball Elliptic Harnack Inequality (`\label{eq:hsm}`, lines 396–406)**: for every
dimension $d \ge 2$, there exists a scale-invariant constant $C > 0$ such that for all $R > 32$,
$x_0 \in \mathbb{Z}^d$, $h \ge 0$ on $\overline{B(x_0, R)}$ discrete harmonic on $B(x_0, R)$, and
$x_1, x_2 \in B(x_0, R / 4)$, $h(x_1) \le C \, h(x_2)$. -/
theorem exists_quarterBall_harnack {d : ℕ} (hd : 2 ≤ d) :
    ∃ C > 0, ∀ ⦃R : ℝ⦄, 32 < R → ∀ (x₀ : Fin d → ℤ) {h : (Fin d → ℤ) → ℝ},
      (∀ z ∈ latticeClosure (latticeBall x₀ R : Set (Fin d → ℤ)), 0 ≤ h z) →
      IsLatticeHarmonicOn (latticeBall x₀ R : Set (Fin d → ℤ)) h →
      ∀ {x₁ x₂ : Fin d → ℤ}, x₁ ∈ latticeBall x₀ (R / 4) → x₂ ∈ latticeBall x₀ (R / 4) →
      h x₁ ≤ C * h x₂ := by
  obtain ⟨C, hC, hratio⟩ := exists_killedGreen_quarterBall_ratio hd
  refine ⟨C, hC, fun {R} hR x₀ {h} h_nn hharm {x₁ x₂} hx₁ hx₂ ↦ ?_⟩
  let A : Finset (Fin d → ℤ) := latticeBall x₀ (R / 2)
  let B : Finset (Fin d → ℤ) := latticeBall x₀ R
  have hAB : A ⊆ B := latticeBall_mono x₀ (by linarith)
  obtain ⟨f, hf_nn, _, hrep⟩ :=
    exists_balayage_finset_of_subset (by omega : 1 ≤ d) (by linarith : 1 ≤ R) hAB h_nn hharm
  have hx₁A : x₁ ∈ A := latticeBall_mono x₀ (by linarith) hx₁
  have hx₂A : x₂ ∈ A := latticeBall_mono x₀ (by linarith) hx₂
  rw [hrep x₁ hx₁A, hrep x₂ hx₂A, Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy ↦ ?_
  calc killedGreen d (B : Set (Fin d → ℤ)) x₁ y * f y
      ≤ (C * killedGreen d (B : Set (Fin d → ℤ)) x₂ y) * f y :=
        mul_le_mul_of_nonneg_right (hratio hR x₀ hx₁ hx₂ hy) (hf_nn y)
    _ = C * (killedGreen d (B : Set (Fin d → ℤ)) x₂ y * f y) := by ring

private lemma exists_harnack_large_radius {d : ℕ} (hd : 2 ≤ d) :
    ∃ C > 0, ∀ ⦃R : ℝ⦄, 32 < R → ∀ (x₀ : Fin d → ℤ) {h : (Fin d → ℤ) → ℝ},
      (∀ z ∈ latticeClosure (latticeBall x₀ R : Set (Fin d → ℤ)), 0 ≤ h z) →
      IsLatticeHarmonicOn (latticeBall x₀ R : Set (Fin d → ℤ)) h →
      ∀ {y z : Fin d → ℤ}, y ∈ latticeBall x₀ (R / 2) → z ∈ latticeBall x₀ (R / 2) →
      h y ≤ C * h z := by
  obtain ⟨Cq, hCq, hq⟩ := exists_quarterBall_harnack hd
  let Cstep : ℝ := max Cq ((2 * (d : ℝ)) ^ 32)
  have hCstep_pos : 0 < Cstep := lt_of_lt_of_le hCq (le_max_left _ _)
  refine ⟨Cstep ^ 16, pow_pos hCstep_pos 16, fun {R} hR x₀ {h} h_nn hharm {y z} hy hz ↦ ?_⟩
  obtain ⟨chain, hc0, hclast, hcmem, hcstep⟩ :=
    exists_chain_points_in_latticeBall hy hz (m := 16) (by omega)
  have hstep (i : Fin 16) : h (chain i.castSucc) ≤ Cstep * h (chain i.succ) := by
    let w : Fin d → ℤ := chain i.castSucc
    let R' : ℝ := R / 2
    have hR'1 : 1 ≤ R' := by dsimp [R']; linarith
    have hsubB : (latticeBall w R' : Set (Fin d → ℤ)) ⊆
        (latticeBall x₀ R : Set (Fin d → ℤ)) := by
      intro u hu
      rw [Finset.mem_coe, mem_latticeBall] at hu ⊢
      have htri : (intL1Dist u x₀ : ℝ) ≤ (intL1Dist u w : ℝ) + (intL1Dist w x₀ : ℝ) := by
        exact_mod_cast intL1Dist_triangle u w x₀
      have hw_mem := mem_latticeBall.mp (hcmem i.castSucc)
      dsimp [R'] at hu; linarith
    have hsub_cl : latticeClosure (latticeBall w R' : Set (Fin d → ℤ)) ⊆
        latticeClosure (latticeBall x₀ R : Set (Fin d → ℤ)) := by
      intro u hu
      rcases mem_latticeClosure.mp hu with hu' | hu_bdry
      · exact mem_latticeClosure.mpr (Or.inl (hsubB hu'))
      · obtain ⟨_, v, hv, hadj⟩ := mem_extBoundary.mp hu_bdry
        exact neighbor_mem_latticeClosure (hsubB hv) hadj
    have h_nn' : ∀ u ∈ latticeClosure (latticeBall w R' : Set (Fin d → ℤ)), 0 ≤ h u :=
      fun u hu ↦ h_nn u (hsub_cl hu)
    have hharm' : IsLatticeHarmonicOn (latticeBall w R' : Set (Fin d → ℤ)) h :=
      isLatticeHarmonicOn_iff.mpr fun u hu ↦ isLatticeHarmonicOn_iff.mp hharm u (hsubB hu)
    have hdist_step : (intL1Dist (chain i.succ) w : ℝ) ≤ R' / 4 := by
      have hdyz : (intL1Dist y z : ℝ) ≤ R := by
        have htri : (intL1Dist y z : ℝ) ≤ (intL1Dist y x₀ : ℝ) + (intL1Dist z x₀ : ℝ) := by
          rw [intL1Dist_comm z x₀]; exact_mod_cast intL1Dist_triangle y x₀ z
        linarith [mem_latticeBall.mp hy, mem_latticeBall.mp hz]
      have hnat_step : intL1Dist w (chain i.succ) ≤ intL1Dist y z / 16 + 1 := by
        dsimp only [w]
        rcases hcstep i with h0 | h1
        · rw [h0]; omega
        · omega
      have hreal_step : (intL1Dist w (chain i.succ) : ℝ) ≤ (intL1Dist y z : ℝ) / 16 + 1 := by
        have h1 : 16 * (intL1Dist w (chain i.succ)) ≤ intL1Dist y z + 16 := by omega
        have h2 : 16 * (intL1Dist w (chain i.succ) : ℝ) ≤ (intL1Dist y z : ℝ) + 16 := by
          exact_mod_cast h1
        linarith
      rw [intL1Dist_comm]; dsimp [R']; linarith
    have hw_quarter : w ∈ latticeBall w (R' / 4) := self_mem_latticeBall w (by dsimp [R']; linarith)
    have hsucc_quarter : chain i.succ ∈ latticeBall w (R' / 4) := mem_latticeBall.mpr hdist_step
    by_cases hR'32 : 32 < R'
    · exact (hq hR'32 w h_nn' hharm' hw_quarter hsucc_quarter).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (h_nn' _ (mem_latticeClosure.mpr (Or.inl
            (Finset.mem_coe.mpr (latticeBall_mono w (by dsimp [R']; linarith) hsucc_quarter))))))
    · push Not at hR'32
      have h1 := harnack_le_thirtyTwo (by omega : 1 ≤ d) w hR'1 hR'32 h_nn' hharm'
        (latticeBall_mono w (by dsimp [R']; linarith) hw_quarter)
        (latticeBall_mono w (by dsimp [R']; linarith) hsucc_quarter)
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (h_nn' _ (mem_latticeClosure.mpr (Or.inl
          (Finset.mem_coe.mpr (latticeBall_mono w (by dsimp [R']; linarith) hsucc_quarter))))))
  have hwalk (k : ℕ) (hk : k ≤ 16) :
      h (chain 0) ≤ Cstep ^ k * h (chain ⟨k, Nat.lt_succ_of_le hk⟩) := by
    induction k with
    | zero => simp
    | succ k ih =>
      let idx : Fin 16 := ⟨k, by omega⟩
      have hsucc_eq : idx.succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
      calc h (chain 0)
          ≤ Cstep ^ k * h (chain idx.castSucc) := ih (by omega)
        _ ≤ Cstep ^ k * (Cstep * h (chain idx.succ)) :=
            mul_le_mul_of_nonneg_left (hstep idx) (by positivity)
        _ = Cstep ^ (k + 1) * h (chain ⟨k + 1, Nat.lt_succ_of_le hk⟩) := by
            rw [hsucc_eq, pow_succ']; ring
  have h1 := hwalk 16 le_rfl
  have hlast_eq : (⟨16, Nat.lt_succ_self 16⟩ : Fin 17) = Fin.last 16 := rfl
  rwa [hc0, hlast_eq, hclast] at h1

end LargeRadius

/-! ### 4. Scale-Invariant Elliptic Harnack Inequality (Theorem 1.1, `\label{t:ehi}`) -/

section MainTheorem

/-- **Elliptic Harnack Inequality on $\mathbb{Z}^d$, pointwise form** (`\label{t:ehi}`,
`\label{eq:ehi}`): for every dimension $d \ge 1$, there exists a scale-invariant constant $C > 0$
such that for all $x_0 \in \mathbb{Z}^d$, $R \ge 1$, and any function
$h : \mathbb{Z}^d \to \mathbb{R}$ nonnegative on $\overline{B(x_0, R)}$ and discrete harmonic on
$B(x_0, R)$, $h(y) \le C \, h(z)$ for all $y, z \in B(x_0, R / 2)$. -/
theorem elliptic_harnack_pointwise {d : ℕ} (hd : 1 ≤ d) :
    ∃ C > 0, ∀ (x₀ : Fin d → ℤ) {R : ℝ}, 1 ≤ R → ∀ {h : (Fin d → ℤ) → ℝ},
      (∀ z ∈ latticeClosure (latticeBall x₀ R : Set (Fin d → ℤ)), 0 ≤ h z) →
      IsLatticeHarmonicOn (latticeBall x₀ R : Set (Fin d → ℤ)) h →
      ∀ {y z : Fin d → ℤ}, y ∈ latticeBall x₀ (R / 2) → z ∈ latticeBall x₀ (R / 2) →
      h y ≤ C * h z := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · exact ⟨3, by norm_num, fun x₀ {R} hR {h} h_nn hharm {y z} hy hz ↦
      harnack_one_of_ball x₀ hR h_nn hharm hy hz⟩
  · obtain ⟨Clarge, hClarge, hbig⟩ := exists_harnack_large_radius hd2
    let Csmall : ℝ := (2 * (d : ℝ)) ^ 32
    have hCsmall_pos : 0 < Csmall := by positivity
    refine ⟨max Csmall Clarge, lt_of_lt_of_le hCsmall_pos (le_max_left _ _),
      fun x₀ {R} hR {h} h_nn hharm {y z} hy hz ↦ ?_⟩
    have hhz_nn : 0 ≤ h z := h_nn z (mem_latticeClosure.mpr (Or.inl
      (Finset.mem_coe.mpr (latticeBall_mono x₀ (by linarith) hz))))
    by_cases hR32 : R ≤ 32
    · exact (harnack_le_thirtyTwo hd x₀ hR hR32 h_nn hharm hy hz).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hhz_nn)
    · push Not at hR32
      exact (hbig hR32 x₀ h_nn hharm hy hz).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hhz_nn)

/-- **Elliptic Harnack Inequality on $\mathbb{Z}^d$, $\max / \min$ form** (`\label{t:ehi}`,
`\label{eq:ehi}`): for every dimension $d \ge 1$, there exists a scale-invariant constant $C > 0$
such that for all $x_0 \in \mathbb{Z}^d$, $R \ge 1$, and any function
$h : \mathbb{Z}^d \to \mathbb{R}$ nonnegative on $\overline{B(x_0, R)}$ and discrete harmonic on
$B(x_0, R)$,
$$\max_{y \in B(x_0, R / 2)} h(y) \le C \min_{z \in B(x_0, R / 2)} h(z).$$ -/
theorem elliptic_harnack_max_min {d : ℕ} (hd : 1 ≤ d) :
    ∃ C > 0, ∀ (x₀ : Fin d → ℤ) {R : ℝ} (hR : 1 ≤ R) {h : (Fin d → ℤ) → ℝ},
      (∀ z ∈ latticeClosure (latticeBall x₀ R : Set (Fin d → ℤ)), 0 ≤ h z) →
      IsLatticeHarmonicOn (latticeBall x₀ R : Set (Fin d → ℤ)) h →
      (latticeBall x₀ (R / 2)).sup' (latticeBall_nonempty x₀ (by linarith)) h ≤
        C * (latticeBall x₀ (R / 2)).inf' (latticeBall_nonempty x₀ (by linarith)) h := by
  obtain ⟨C, hC, hpt⟩ := elliptic_harnack_pointwise hd
  refine ⟨C, hC, fun x₀ {R} hR {h} h_nn hharm ↦ ?_⟩
  have hne := latticeBall_nonempty x₀ (by linarith : 0 ≤ R / 2)
  refine Finset.sup'_le hne h fun y hy ↦ ?_
  have hle : ∀ z ∈ latticeBall x₀ (R / 2), h y / C ≤ h z := fun z hz ↦
    (div_le_iff₀' hC).mpr (hpt x₀ hR h_nn hharm hy hz)
  have hinf := Finset.le_inf' hne h hle
  exact (div_le_iff₀' hC).mp hinf

end MainTheorem

/-! ### 5. Oscillation Contraction and Strong Liouville Property (Section 1, lines 274–277) -/

section Applications

/-- Oscillation $\mathrm{Osc}(h, A) = \sup_{x \in A} h(x) - \inf_{x \in A} h(x)$ of a real-valued
function $h$ on a nonempty finite set $A$. -/
def finsetOsc {V : Type*} (A : Finset V) (hA : A.Nonempty) (h : V → ℝ) : ℝ :=
  A.sup' hA h - A.inf' hA h

private lemma exists_harnack_interior_nonneg {d : ℕ} (hd : 1 ≤ d) :
    ∃ C > 0, ∀ (x₀ : Fin d → ℤ) {R : ℝ}, 1 ≤ R → ∀ {u : (Fin d → ℤ) → ℝ},
      (∀ z ∈ latticeBall x₀ R, 0 ≤ u z) →
      IsLatticeHarmonicOn (latticeBall x₀ R : Set (Fin d → ℤ)) u →
      ∀ {y z : Fin d → ℤ}, y ∈ latticeBall x₀ (R / 2) → z ∈ latticeBall x₀ (R / 2) →
      u y ≤ C * u z := by
  obtain ⟨C₀, hC₀, hpt⟩ := elliptic_harnack_pointwise hd
  let Cstep : ℝ := max C₀ ((2 * (d : ℝ)) ^ 32)
  have hCstep_pos : 0 < Cstep := lt_of_lt_of_le hC₀ (le_max_left _ _)
  refine ⟨max 1 (Cstep ^ 16), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun x₀ {R} hR {u} hu_nn uharm {y z} hy hz ↦ ?_⟩
  by_cases hR2 : R < 2
  · have hy_eq : y = x₀ := intL1Dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (by
      have h1 := mem_latticeBall.mp hy
      have h2 : (intL1Dist y x₀ : ℝ) < 1 := by linarith
      exact_mod_cast (Nat.lt_one_iff.mp (by exact_mod_cast h2)).le))
    have hz_eq : z = x₀ := intL1Dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (by
      have h1 := mem_latticeBall.mp hz
      have h2 : (intL1Dist z x₀ : ℝ) < 1 := by linarith
      exact_mod_cast (Nat.lt_one_iff.mp (by exact_mod_cast h2)).le))
    have hu_z : 0 ≤ u z := hu_nn z (latticeBall_mono x₀ (by linarith) hz)
    rw [hy_eq, hz_eq]
    exact le_mul_of_one_le_left (by rw [← hz_eq]; exact hu_z) (le_max_left _ _)
  · push Not at hR2
    by_cases hR32 : R ≤ 32
    · have hsub_cl : latticeClosure (latticeBall x₀ (R / 2) : Set (Fin d → ℤ)) ⊆
          (latticeBall x₀ R : Set (Fin d → ℤ)) := by
        intro w hw
        rw [Finset.mem_coe, mem_latticeBall]
        rcases mem_latticeClosure.mp hw with hwB | hw_bdry
        · exact (mem_latticeBall.mp (Finset.mem_coe.mp hwB)).trans (by linarith)
        · obtain ⟨_, v, hv, hadj⟩ := mem_extBoundary.mp hw_bdry
          have hwv : intL1Dist w v = 1 := by
            rw [← SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one,
              ← latticeGraph_eq_intLatticeGraph]
            exact hadj.symm
          have htri : (intL1Dist w x₀ : ℝ) ≤ 1 + (intL1Dist v x₀ : ℝ) := by
            exact_mod_cast (intL1Dist_triangle w v x₀).trans (by rw [hwv])
          linarith [mem_latticeBall.mp (Finset.mem_coe.mp hv)]
      have hL_le : intL1Dist y z ≤ 32 := by
        have htri : (intL1Dist y z : ℝ) ≤ (intL1Dist y x₀ : ℝ) + (intL1Dist z x₀ : ℝ) := by
          rw [intL1Dist_comm z x₀]; exact_mod_cast intL1Dist_triangle y x₀ z
        have h32 : (intL1Dist y z : ℝ) ≤ 32 := by
          linarith [mem_latticeBall.mp hy, mem_latticeBall.mp hz]
        exact_mod_cast h32
      obtain ⟨γ, hγ0, hγlast, hadj, hγmem, _⟩ := exists_geodesic_in_latticeBall hy hz
      have h2d_ge1 : (1 : ℝ) ≤ 2 * (d : ℝ) := by
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      have hwalk (k : ℕ) (hk : k ≤ intL1Dist y z) :
          u (γ 0) ≤ (2 * (d : ℝ)) ^ k * u (γ ⟨k, Nat.lt_succ_of_le hk⟩) := by
        induction k with
        | zero => simp
        | succ k ih =>
          let idx : Fin (intL1Dist y z) := ⟨k, by omega⟩
          have hmemA : γ idx.succ ∈ (latticeBall x₀ (R / 2) : Set (Fin d → ℤ)) :=
            Finset.mem_coe.mpr (hγmem idx.succ)
          have hstep := le_two_mul_of_isLatticeHarmonicOn_of_adj hd
            (fun w hw ↦ hu_nn w (Finset.mem_coe.mp (hsub_cl hw)))
            (isLatticeHarmonicOn_iff.mpr fun w hw ↦
              isLatticeHarmonicOn_iff.mp uharm w
                (Finset.mem_coe.mpr (latticeBall_mono x₀ (by linarith) (Finset.mem_coe.mp hw))))
            hmemA (hadj idx).symm
          have hsucc_eq : idx.succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
          calc u (γ 0)
              ≤ (2 * (d : ℝ)) ^ k * u (γ idx.castSucc) := ih (by omega)
            _ ≤ (2 * (d : ℝ)) ^ k * ((2 * (d : ℝ)) * u (γ idx.succ)) :=
                mul_le_mul_of_nonneg_left hstep (by positivity)
            _ = (2 * (d : ℝ)) ^ (k + 1) * u (γ ⟨k + 1, Nat.lt_succ_of_le hk⟩) := by
                rw [hsucc_eq, pow_succ']; ring
      have hu_z : 0 ≤ u z := hu_nn z (latticeBall_mono x₀ (by linarith) hz)
      have hL_bd : u y ≤ (2 * (d : ℝ)) ^ (intL1Dist y z) * u z := by
        have h1 := hwalk (intL1Dist y z) le_rfl
        have hlast_eq : (⟨intL1Dist y z, Nat.lt_succ_self _⟩ : Fin (intL1Dist y z + 1)) =
            Fin.last _ := rfl
        rwa [hγ0, hlast_eq, hγlast] at h1
      have hCstep_32 : (2 * (d : ℝ)) ^ 32 ≤ Cstep ^ 16 := by
        have h1 : (2 * (d : ℝ)) ^ 32 ≤ Cstep := le_max_right _ _
        have hCstep_ge1 : 1 ≤ Cstep :=
          le_trans (one_le_pow₀ h2d_ge1) (le_max_right _ _)
        exact h1.trans (le_self_pow₀ hCstep_ge1 (by omega))
      exact (hL_bd.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ h2d_ge1 hL_le) hu_z)).trans
        (mul_le_mul_of_nonneg_right (hCstep_32.trans (le_max_right _ _)) hu_z)
    · push Not at hR32
      obtain ⟨chain, hc0, hclast, hcmem, hcstep⟩ :=
        exists_chain_points_in_latticeBall hy hz (m := 16) (by omega)
      have hstep (i : Fin 16) : u (chain i.castSucc) ≤ Cstep * u (chain i.succ) := by
        let w : Fin d → ℤ := chain i.castSucc
        let R' : ℝ := R / 4
        have hR'1 : 1 ≤ R' := by dsimp [R']; linarith
        have hsubB : (latticeBall w R' : Set (Fin d → ℤ)) ⊆
            (latticeBall x₀ R : Set (Fin d → ℤ)) := by
          intro v hv
          rw [Finset.mem_coe, mem_latticeBall] at hv ⊢
          have htri : (intL1Dist v x₀ : ℝ) ≤ (intL1Dist v w : ℝ) + (intL1Dist w x₀ : ℝ) := by
            exact_mod_cast intL1Dist_triangle v w x₀
          dsimp [R'] at hv; linarith [mem_latticeBall.mp (hcmem i.castSucc)]
        have hsub_cl : latticeClosure (latticeBall w R' : Set (Fin d → ℤ)) ⊆
            (latticeBall x₀ R : Set (Fin d → ℤ)) := by
          intro v hv
          rw [Finset.mem_coe, mem_latticeBall]
          rcases mem_latticeClosure.mp hv with hvB | hv_bdry
          · exact mem_latticeBall.mp (Finset.mem_coe.mp (hsubB hvB))
          · obtain ⟨_, a, ha, hadj⟩ := mem_extBoundary.mp hv_bdry
            have hva : intL1Dist v a = 1 := by
              rw [← SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one,
                ← latticeGraph_eq_intLatticeGraph]
              exact hadj.symm
            have htri1 : (intL1Dist v w : ℝ) ≤ 1 + (intL1Dist a w : ℝ) := by
              exact_mod_cast (intL1Dist_triangle v a w).trans (by rw [hva])
            have htri2 : (intL1Dist v x₀ : ℝ) ≤ (intL1Dist v w : ℝ) + (intL1Dist w x₀ : ℝ) := by
              exact_mod_cast intL1Dist_triangle v w x₀
            have ha_le := mem_latticeBall.mp (Finset.mem_coe.mp ha)
            have hw_le := mem_latticeBall.mp (hcmem i.castSucc)
            dsimp [R'] at ha_le; linarith
        have hdist_step : (intL1Dist (chain i.succ) w : ℝ) ≤ R' / 2 := by
          have hdyz : (intL1Dist y z : ℝ) ≤ R := by
            have htri : (intL1Dist y z : ℝ) ≤ (intL1Dist y x₀ : ℝ) + (intL1Dist z x₀ : ℝ) := by
              rw [intL1Dist_comm z x₀]; exact_mod_cast intL1Dist_triangle y x₀ z
            linarith [mem_latticeBall.mp hy, mem_latticeBall.mp hz]
          have hnat_step : intL1Dist w (chain i.succ) ≤ intL1Dist y z / 16 + 1 := by
            dsimp only [w]
            rcases hcstep i with h0 | h1
            · rw [h0]; omega
            · omega
          have hreal_step : (intL1Dist w (chain i.succ) : ℝ) ≤ (intL1Dist y z : ℝ) / 16 + 1 := by
            have h1 : 16 * (intL1Dist w (chain i.succ)) ≤ intL1Dist y z + 16 := by omega
            have h2 : 16 * (intL1Dist w (chain i.succ) : ℝ) ≤ (intL1Dist y z : ℝ) + 16 := by
              exact_mod_cast h1
            linarith
          rw [intL1Dist_comm]; dsimp [R']; linarith
        have h1 := hpt w hR'1 (fun v hv ↦ hu_nn v (Finset.mem_coe.mp (hsub_cl hv)))
          (isLatticeHarmonicOn_iff.mpr fun v hv ↦
            isLatticeHarmonicOn_iff.mp uharm v (hsubB hv))
          (self_mem_latticeBall w (by dsimp [R']; linarith)) (mem_latticeBall.mpr hdist_step)
        have hu_succ : 0 ≤ u (chain i.succ) :=
          hu_nn _ (latticeBall_mono x₀ (by linarith) (hcmem i.succ))
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hu_succ)
      have hwalk (k : ℕ) (hk : k ≤ 16) :
          u (chain 0) ≤ Cstep ^ k * u (chain ⟨k, Nat.lt_succ_of_le hk⟩) := by
        induction k with
        | zero => simp
        | succ k ih =>
          let idx : Fin 16 := ⟨k, by omega⟩
          have hsucc_eq : idx.succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
          calc u (chain 0)
              ≤ Cstep ^ k * u (chain idx.castSucc) := ih (by omega)
            _ ≤ Cstep ^ k * (Cstep * u (chain idx.succ)) :=
                mul_le_mul_of_nonneg_left (hstep idx) (by positivity)
            _ = Cstep ^ (k + 1) * u (chain ⟨k + 1, Nat.lt_succ_of_le hk⟩) := by
                rw [hsucc_eq, pow_succ']; ring
      have h1 := hwalk 16 le_rfl
      have hlast_eq : (⟨16, Nat.lt_succ_self 16⟩ : Fin 17) = Fin.last 16 := rfl
      rw [hc0, hlast_eq, hclast] at h1
      have hu_z : 0 ≤ u z := hu_nn z (latticeBall_mono x₀ (by linarith) hz)
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hu_z)

/-- **Oscillation contraction inequality**: for every dimension $d \ge 1$,
there exists $\delta \in (0, 1)$ such that for every $x_0 \in \mathbb{Z}^d$, $R \ge 1$, and every
function $h : \mathbb{Z}^d \to \mathbb{R}$ discrete harmonic on $B(x_0, R)$,
$$\mathrm{Osc}(h, B(x_0, R / 2)) \le (1 - \delta) \, \mathrm{Osc}(h, B(x_0, R)).$$ -/
theorem exists_oscillation_contraction {d : ℕ} (hd : 1 ≤ d) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ (x₀ : Fin d → ℤ) {R : ℝ} (hR : 1 ≤ R) {h : (Fin d → ℤ) → ℝ},
      IsLatticeHarmonicOn (latticeBall x₀ R : Set (Fin d → ℤ)) h →
      finsetOsc (latticeBall x₀ (R / 2)) (latticeBall_nonempty x₀ (by linarith)) h ≤
        (1 - δ) * finsetOsc (latticeBall x₀ R) (latticeBall_nonempty x₀ (by linarith)) h := by
  obtain ⟨C₀, hC₀, hpt⟩ := exists_harnack_interior_nonneg hd
  let C : ℝ := max 2 C₀
  have hC2 : 2 ≤ C := le_max_left _ _
  have hC_pos : 0 < C := by linarith
  have hlt1 : 2 / (C + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  refine ⟨2 / (C + 1), by positivity, hlt1,
    fun x₀ {R} hR {h} hharm ↦ ?_⟩
  let B : Finset (Fin d → ℤ) := latticeBall x₀ R
  let Bhalf : Finset (Fin d → ℤ) := latticeBall x₀ (R / 2)
  have hB_ne : B.Nonempty := latticeBall_nonempty x₀ (by linarith)
  have hBhalf_ne : Bhalf.Nonempty := latticeBall_nonempty x₀ (by linarith)
  let M : ℝ := B.sup' hB_ne h
  let m : ℝ := B.inf' hB_ne h
  let M' : ℝ := Bhalf.sup' hBhalf_ne h
  let m' : ℝ := Bhalf.inf' hBhalf_ne h
  have hconst_harm (c : ℝ) : IsLatticeHarmonicOn (B : Set (Fin d → ℤ)) (fun _ ↦ c) := by
    rw [isLatticeHarmonicOn_iff]; intro x _; simp [latticeLaplacian_def]
  have hsub_harm (u v : (Fin d → ℤ) → ℝ) (hu : IsLatticeHarmonicOn (B : Set (Fin d → ℤ)) u)
      (hv : IsLatticeHarmonicOn (B : Set (Fin d → ℤ)) v) :
      IsLatticeHarmonicOn (B : Set (Fin d → ℤ)) (fun x ↦ u x - v x) := by
    rw [isLatticeHarmonicOn_iff] at hu hv ⊢
    intro x hx
    simp only [latticeLaplacian_def]
    have hlin : ∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset x, (u x - v x - (u y - v y)) =
        (∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset x, (u x - u y)) -
          (∑ y ∈ (SimpleGraph.latticeGraph d).neighborFinset x, (v x - v y)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hu' := hu x hx
    have hv' := hv x hx
    rw [latticeLaplacian_def] at hu' hv'
    rw [hlin, mul_sub]; linarith
  have hM_nn : ∀ z ∈ B, 0 ≤ M - h z := fun z hz ↦ sub_nonneg.mpr (Finset.le_sup' h hz)
  have hm_nn : ∀ z ∈ B, 0 ≤ h z - m := fun z hz ↦ sub_nonneg.mpr (Finset.inf'_le h hz)
  obtain ⟨y_max, hy_max, hM'_eq⟩ := Finset.exists_mem_eq_sup' hBhalf_ne h
  obtain ⟨y_min, hy_min, hm'_eq⟩ := Finset.exists_mem_eq_inf' hBhalf_ne h
  have h1 : M - m' ≤ C * (M - M') := by
    change M - Bhalf.inf' hBhalf_ne h ≤ C * (M - Bhalf.sup' hBhalf_ne h)
    rw [hM'_eq, hm'_eq]
    have hle := hpt x₀ hR hM_nn (hsub_harm _ h (hconst_harm M) hharm) hy_min hy_max
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (hM_nn y_max (latticeBall_mono x₀ (by linarith) hy_max)))
  have h2 : M' - m ≤ C * (m' - m) := by
    change Bhalf.sup' hBhalf_ne h - m ≤ C * (Bhalf.inf' hBhalf_ne h - m)
    rw [hM'_eq, hm'_eq]
    have hle := hpt x₀ hR hm_nn (hsub_harm h _ hharm (hconst_harm m)) hy_max hy_min
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (hm_nn y_min (latticeBall_mono x₀ (by linarith) hy_min)))
  have hsum : (C + 1) * (M' - m') ≤ (C - 1) * (M - m) := by nlinarith
  have h1_sub : 1 - 2 / (C + 1) = (C - 1) / (C + 1) := by field_simp; ring
  dsimp only [finsetOsc]
  change M' - m' ≤ (1 - 2 / (C + 1)) * (M - m)
  rw [h1_sub, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  nlinarith

/-- **Strong Liouville property on $\mathbb{Z}^d$**: if $d \ge 1$ and
$h : \mathbb{Z}^d \to \mathbb{R}$ is globally nonnegative and discrete harmonic everywhere on
$\mathbb{Z}^d$, then $h$ is constant. -/
theorem eq_const_of_isLatticeHarmonicOn_univ_of_nonneg {d : ℕ} (hd : 1 ≤ d)
    {h : (Fin d → ℤ) → ℝ} (h_nn : ∀ x, 0 ≤ h x) (hharm : IsLatticeHarmonicOn Set.univ h) :
    ∀ x y : Fin d → ℤ, h x = h y := by
  obtain ⟨C, hC, hpt⟩ := elliptic_harnack_pointwise hd
  obtain ⟨δ, hδ0, hδ1, hosc⟩ := exists_oscillation_contraction hd
  have hharm_ball (x₀ : Fin d → ℤ) (R : ℝ) :
      IsLatticeHarmonicOn (latticeBall x₀ R : Set (Fin d → ℤ)) h :=
    isLatticeHarmonicOn_iff.mpr fun z _ ↦ isLatticeHarmonicOn_iff.mp hharm z (Set.mem_univ z)
  have hglob_ub (x₀ w : Fin d → ℤ) : h w ≤ C * h x₀ := by
    let R : ℝ := 2 * (intL1Dist w x₀ : ℝ) + 2
    have hR1 : 1 ≤ R := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) (intL1Dist w x₀)]
    have hw_half : w ∈ latticeBall x₀ (R / 2) := by
      rw [mem_latticeBall]; dsimp [R]; linarith
    have hx₀_half : x₀ ∈ latticeBall x₀ (R / 2) := self_mem_latticeBall x₀ (by linarith)
    exact hpt x₀ hR1 (fun _ _ ↦ h_nn _) (hharm_ball x₀ R) hw_half hx₀_half
  intro x y
  let r₀ : ℝ := max 1 (intL1Dist y x)
  have hr₀_ge1 : 1 ≤ r₀ := le_max_left _ _
  let r (k : ℕ) : ℝ := (2 : ℝ) ^ k * r₀
  have hr_ge1 (k : ℕ) : 1 ≤ r k := by
    dsimp [r]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hr₀_ge1
  have hosc_iter (k : ℕ) :
      finsetOsc (latticeBall x r₀) (latticeBall_nonempty x (by linarith [hr₀_ge1])) h ≤
        (1 - δ) ^ k *
          finsetOsc (latticeBall x (r k))
            (latticeBall_nonempty x (by linarith [hr_ge1 k])) h := by
    induction k with
    | zero => simp [r]
    | succ k ih =>
      have hhalf_eq : r (k + 1) / 2 = r k := by dsimp [r]; rw [pow_succ]; ring
      have hstep := hosc x (hr_ge1 (k + 1)) (hharm_ball x (r (k + 1)))
      have hstep' :
          finsetOsc (latticeBall x (r k)) (latticeBall_nonempty x (by linarith [hr_ge1 k])) h ≤
            (1 - δ) * finsetOsc (latticeBall x (r (k + 1)))
              (latticeBall_nonempty x (by linarith [hr_ge1 (k + 1)])) h := by
        simpa only [hhalf_eq] using hstep
      have hmul := mul_le_mul_of_nonneg_left hstep' (pow_nonneg (sub_nonneg.mpr hδ1.le) k)
      have hrw : (1 - δ) ^ k * ((1 - δ) * finsetOsc (latticeBall x (r (k + 1)))
          (latticeBall_nonempty x (by linarith [hr_ge1 (k + 1)])) h) =
          (1 - δ) ^ (k + 1) * finsetOsc (latticeBall x (r (k + 1)))
            (latticeBall_nonempty x (by linarith [hr_ge1 (k + 1)])) h := by
        rw [← mul_assoc, ← pow_succ]
      exact ih.trans (hrw ▸ hmul)
  have hosc_ub (k : ℕ) :
      finsetOsc (latticeBall x (r k))
        (latticeBall_nonempty x (by linarith [hr_ge1 k])) h ≤ C * h x := by
    dsimp only [finsetOsc]
    have hsup_le : (latticeBall x (r k)).sup' (latticeBall_nonempty x (by linarith [hr_ge1 k])) h ≤
        C * h x :=
      Finset.sup'_le _ h fun w _ ↦ hglob_ub x w
    have hinf_ge : 0 ≤
        (latticeBall x (r k)).inf' (latticeBall_nonempty x (by linarith [hr_ge1 k])) h :=
      Finset.le_inf' _ h fun w _ ↦ h_nn w
    linarith
  have hosc_zero :
      finsetOsc (latticeBall x r₀) (latticeBall_nonempty x (by linarith [hr₀_ge1])) h ≤ 0 := by
    have htend : Tendsto (fun k : ℕ ↦ (1 - δ) ^ k * (C * h x)) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).mul_const
        (C * h x)
    exact ge_of_tendsto' htend fun k ↦
      (hosc_iter k).trans (mul_le_mul_of_nonneg_left (hosc_ub k) (pow_nonneg (by linarith) k))
  have hx_mem : x ∈ latticeBall x r₀ := self_mem_latticeBall x (by linarith [hr₀_ge1])
  have hy_mem : y ∈ latticeBall x r₀ := mem_latticeBall.mpr (le_max_right _ _)
  dsimp only [finsetOsc] at hosc_zero
  have hx_le_sup := Finset.le_sup' h hx_mem
  have hy_le_sup := Finset.le_sup' h hy_mem
  have hinf_le_x := Finset.inf'_le h hx_mem
  have hinf_le_y := Finset.inf'_le h hy_mem
  linarith

end Applications

/-! ### 6. Intended-Domain Non-Vacuity Witness on $\mathbb{Z}^2$ -/

section Witness

/-- **Two-dimensional Elliptic Harnack witness**: on $\mathbb{Z}^2$ (`Fin 2 → ℤ`) with
$x_0 = 0$, $R = 40 > 32$, and $h(x) = x_0 + 42$, $h$ is nonnegative on $\overline{B(0, 40)}$,
discrete harmonic on $B(0, 40)$, strictly nonconstant on $B(0, 20)$
($h(20, 0) = 62 > 22 = h(-20, 0)$), and satisfies the scale-invariant Elliptic Harnack
Inequality. -/
theorem elliptic_harnack_two_witness :
    let B := latticeBall (0 : Fin 2 → ℤ) 40
    let Bhalf := latticeBall (0 : Fin 2 → ℤ) (40 / 2)
    let h : (Fin 2 → ℤ) → ℝ := fun x ↦ (x 0 : ℝ) + 42
    (∀ z ∈ latticeClosure (B : Set (Fin 2 → ℤ)), 0 ≤ h z) ∧
      IsLatticeHarmonicOn (B : Set (Fin 2 → ℤ)) h ∧
      (![20, 0] : Fin 2 → ℤ) ∈ Bhalf ∧ (![-20, 0] : Fin 2 → ℤ) ∈ Bhalf ∧
      h ![20, 0] = 62 ∧ h ![-20, 0] = 22 ∧
      ∃ C > 0, ∀ y ∈ Bhalf, ∀ z ∈ Bhalf, h y ≤ C * h z := by
  dsimp only
  let B := latticeBall (0 : Fin 2 → ℤ) 40
  let Bhalf := latticeBall (0 : Fin 2 → ℤ) (40 / 2)
  let h : (Fin 2 → ℤ) → ℝ := fun x ↦ (x 0 : ℝ) + 42
  have h_nn : ∀ z ∈ latticeClosure (B : Set (Fin 2 → ℤ)), 0 ≤ h z := by
    intro z hz
    have hdist_le : intL1Dist z 0 ≤ 41 := by
      rcases mem_latticeClosure.mp hz with hzB | hz_bdry
      · have hle40 : intL1Dist z 0 ≤ 40 := by
          exact_mod_cast mem_latticeBall.mp (Finset.mem_coe.mp hzB)
        omega
      · obtain ⟨_, u, huB, hadj⟩ := mem_extBoundary.mp hz_bdry
        have hu40 : intL1Dist u 0 ≤ 40 := by
          exact_mod_cast mem_latticeBall.mp (Finset.mem_coe.mp huB)
        have hzu : intL1Dist z u = 1 := by
          rw [← SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one,
            ← latticeGraph_eq_intLatticeGraph]
          exact hadj.symm
        have htri := intL1Dist_triangle z u 0; omega
    have hz0_abs : (z 0).natAbs ≤ 41 := by
      rw [intL1Dist_def, sub_zero, intL1Norm_def, Fin.sum_univ_two] at hdist_le; omega
    have hz0_real : (-41 : ℝ) ≤ (z 0 : ℝ) := by exact_mod_cast (by omega : (-41 : ℤ) ≤ z 0)
    dsimp only [h]; linarith
  have hharm : IsLatticeHarmonicOn (B : Set (Fin 2 → ℤ)) h := by
    rw [isLatticeHarmonicOn_iff]; intro x _
    rw [latticeLaplacian_def, SimpleGraph.neighborFinset_latticeGraph,
      Finset.sum_image fun p _ q _ hpq ↦ latticeSignedBasis_injective 2 (add_left_cancel hpq)]
    have hsum0 : ∑ p : Fin 2 × Bool, (h x - h (x + latticeSignedBasis 2 p)) = 0 := by
      rw [Fintype.sum_prod_type]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Fintype.sum_bool, latticeSignedBasis_true, latticeSignedBasis_false]; dsimp only [h]
      simp only [Pi.add_apply, Pi.neg_apply, Pi.single_apply, Int.cast_add, Int.cast_neg,
        Int.cast_ite, Int.cast_one, Int.cast_zero]
      split_ifs <;> ring
    rw [hsum0, mul_zero]
  have hy_mem : (![20, 0] : Fin 2 → ℤ) ∈ Bhalf := by
    rw [mem_latticeBall, intL1Dist_zero_right, intL1Norm_def, Fin.sum_univ_two]; norm_num
  have hz_mem : (![-20, 0] : Fin 2 → ℤ) ∈ Bhalf := by
    rw [mem_latticeBall, intL1Dist_zero_right, intL1Norm_def, Fin.sum_univ_two]; norm_num
  obtain ⟨C, hC, hpt⟩ := elliptic_harnack_pointwise (by omega : 1 ≤ 2)
  exact ⟨h_nn, hharm, hy_mem, hz_mem, by dsimp [h]; norm_num, by dsimp [h]; norm_num,
    C, hC, fun y hy z hz ↦ hpt 0 (by norm_num) h_nn hharm hy hz⟩

end Witness

end Papers.arxiv_2201_11947
end
end
