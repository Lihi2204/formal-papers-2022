module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Donoso, Alejandro Maass, Samuel
   Petite, "A geometric framework for asymptoticity and expansivity in topological dynamics",
   arXiv:2210.00115v2, https://arxiv.org/abs/2210.00115v2. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00115.ZdNonexpansive
public import Papers.arxiv_2210_00115.CantorDynamics
public import Papers.arxiv_2210_00115.Continua

import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Instances.ZMod

/-!
# Errata Witnesses and Intended-Domain Non-Vacuity Examples

This module provides:

1. **Compiled counterexample to the intermediate claim in the proof of Theorem 4.4**
   (`theo:factors_general`, `main.tex`, line 662): on
   $G = \mathbb{Z}^2$ with the Euclidean $\ell_2$ metric and $k = (1, 0)$, the sequence
   $g_n = (-1, n + 1)$ satisfies $k^{-1} \in B_{d(1, g_n)}(g_n)$ for every $n \in \mathbb{N}$ (so
   $g_n \in G_k$) and converges to a horofunction $j \in \partial G_k$ with $j(k^{-1}) = 0$,
   so $k^{-1} \notin H_j$ (`counterexample_theo_factors_general_proof_step`).
2. **Compiled counterexample to the boundary identification $\overline{b(G)} \setminus b(G)$ vs.
   sequential limits from infinity** (`main.tex`, lines 180 and
   276): on the locally finite group $G = \bigoplus_{i \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$
   with the proper bi-invariant metric $d(x, y) = \sum_{x_i \neq y_i} (i + 1)$, the horofunction
   embedding $b_{e_n}$ along the basis sequence $e_n$ (with $d(e_n, 0) = n + 1 \to \infty$)
   converges in the horofunction compactification to $b_0 \in b(G)$
   (`counterexample_horoboundary_mem_range_emb`).
3. **Compiled counterexample to "infinite group" without non-compactness in Theorems 1.1,
   1.2 / 3.1, 4.3, and Corollary 4.7** (`main.tex`, lines 125, 129,
   426, 595, 683): the circle group `Circle` ($\mathbb{S}^1 \subseteq \mathbb{C}$) is an infinite
   second-countable locally compact metric group with a proper bi-invariant metric, yet both its
   sequential horoboundary `groupHoroboundary Circle` and its topological horoboundary
   `Metric.Horoboundary (1 : Circle)` are empty (`counterexample_compact_infinite_group_circle`).
4. **Intended-domain non-vacuity witnesses** confirming joint consistency of the hypotheses of the
   headline theorems (`IntLattice 2` acting on the full two-shift `IntLattice 2 → Bool`, an
   infinite compact metrizable zero-dimensional space, and the trivial $\mathbb{Z}$-action on
   `Set.Icc (0 : ℝ) 1` for the positive-dimension continuum corollary).

## Main declarations

- `Papers.arxiv_2210_00115.counterexample_theo_factors_general_proof_step`.
- `Papers.arxiv_2210_00115.counterexample_horoboundary_mem_range_emb`.
- `Papers.arxiv_2210_00115.counterexample_compact_infinite_group_circle`.
- `Papers.arxiv_2210_00115.nonvacuity_zd_fullshift`.
- `Papers.arxiv_2210_00115.nonvacuity_continua_interval`.
-/

@[expose] public section

open Filter Function Metric Set Topology TopologicalGroup
open scoped Pointwise Topology RealInnerProductSpace

namespace Papers.arxiv_2210_00115

/-! ### Erratum 1: Proof Step in Theorem 4.4 (`main.tex`, line 662) -/

section ErratumProofStep

/-- **Counterexample to the proof step of Theorem 4.4 (`main.tex`, line 662)**:
On $G = \mathbb{Z}^2$ with the Euclidean $\ell_2$ metric (`IntLattice 2`) and $k = (1, 0)$, the
set $G_k = \{g \in G : k^{-1} \in B_{d(1, g)}(g)\}$ contains $g_n = (-1, n + 1)$ for every
$n \in \mathbb{N}$, and $(b_{g_n})$ converges to a horofunction $j \in \partial G_k$ satisfying
$j(k^{-1}) = 0$, hence $k^{-1} \notin H_j$. -/
theorem counterexample_theo_factors_general_proof_step :
    let k : IntLattice 2 := ⟨![(1 : ℤ), 0]⟩
    let Gk : Set (IntLattice 2) := {g | k⁻¹ ∈ Metric.ball g (dist (1 : IntLattice 2) g)}
    ∃ j ∈ subsetHoroboundary Gk, k⁻¹ ∉ horoball j := by
  intro k Gk
  let g : ℕ → IntLattice 2 := fun n ↦ ⟨![(-1 : ℤ), ((n : ℤ) + 1)]⟩
  have hg_mem : ∀ n : ℕ, g n ∈ Gk := by
    intro n
    change dist k⁻¹ (g n) < dist (1 : IntLattice 2) (g n)
    rw [intLattice_dist_eq_norm_sub, intLattice_dist_eq_norm_sub, intLatticeToEuclidean_one,
      zero_sub, norm_neg]
    have hnorm1 : ‖intLatticeToEuclidean k⁻¹ - intLatticeToEuclidean (g n)‖ = (n : ℝ) + 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have h0 : (intLatticeToEuclidean k⁻¹ - intLatticeToEuclidean (g n)) 0 = 0 := by
        simp [k, g]
      have h1 : (intLatticeToEuclidean k⁻¹ - intLatticeToEuclidean (g n)) 1 = -((n : ℝ) + 1) := by
        simp [k, g]
      rw [h0, h1]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
        norm_neg, Real.norm_eq_abs, sq_abs]
      exact Real.sqrt_sq (by positivity)
    have hnorm2 : ‖intLatticeToEuclidean (g n)‖ = Real.sqrt (1 + ((n : ℝ) + 1) ^ 2) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have h0 : (intLatticeToEuclidean (g n)) 0 = -1 := by simp [g]
      have h1 : (intLatticeToEuclidean (g n)) 1 = (n : ℝ) + 1 := by simp [g]
      rw [h0, h1]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hnorm1, hnorm2]
    have hlt : ((n : ℝ) + 1) ^ 2 < 1 + ((n : ℝ) + 1) ^ 2 := by linarith
    have hsqrt := Real.sqrt_lt_sqrt (by positivity) hlt
    rwa [Real.sqrt_sq (by positivity)] at hsqrt
  have hdiv : Tendsto (fun n ↦ dist (g n) (1 : IntLattice 2)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro R
    obtain ⟨N, hN⟩ := exists_nat_gt R
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    rw [intLattice_dist_one_eq_norm]
    have hle : ‖(intLatticeToEuclidean (g n)) 1‖ ≤ ‖intLatticeToEuclidean (g n)‖ :=
      PiLp.norm_apply_le _ 1
    have h1 : (intLatticeToEuclidean (g n)) 1 = (n : ℝ) + 1 := by simp [g]
    rw [h1, Real.norm_of_nonneg (by positivity)] at hle
    have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  obtain ⟨φ, j, hφ, hj, hlim⟩ := exists_subseq_tendsto_subsetHoroboundary hg_mem hdiv
  refine ⟨j, hj, ?_⟩
  rw [mem_horoball_iff, not_lt]
  have hlim_k : Tendsto (fun n ↦ (Metric.horofunctionEmb (1 : IntLattice 2) (g (φ n))).1 k⁻¹)
      atTop (𝓝 (j.1 k⁻¹)) :=
    tendsto_eval_of_tendsto hlim k⁻¹
  have hzero : Tendsto (fun n ↦ (Metric.horofunctionEmb (1 : IntLattice 2) (g (φ n))).1 k⁻¹)
      atTop (𝓝 (0 : ℝ)) := by
    have hdiff : ∀ n : ℕ, (Metric.horofunctionEmb (1 : IntLattice 2) (g (φ n))).1 k⁻¹ =
        ((φ n : ℝ) + 1) - Real.sqrt (1 + ((φ n : ℝ) + 1) ^ 2) := by
      intro n
      simp only [Metric.horofunctionEmb_apply, intLattice_dist_eq_norm_sub,
        intLatticeToEuclidean_one, zero_sub, norm_neg]
      have hnorm1 : ‖intLatticeToEuclidean k⁻¹ - intLatticeToEuclidean (g (φ n))‖ =
          (φ n : ℝ) + 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        have h0 : (intLatticeToEuclidean k⁻¹ - intLatticeToEuclidean (g (φ n))) 0 = 0 := by
          simp [k, g]
        have h1 : (intLatticeToEuclidean k⁻¹ - intLatticeToEuclidean (g (φ n))) 1 =
            -((φ n : ℝ) + 1) := by
          simp [k, g]
        rw [h0, h1]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
          norm_neg, Real.norm_eq_abs, sq_abs]
        exact Real.sqrt_sq (by positivity)
      have hnorm2 : ‖intLatticeToEuclidean (g (φ n))‖ = Real.sqrt (1 + ((φ n : ℝ) + 1) ^ 2) := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        have h0 : (intLatticeToEuclidean (g (φ n))) 0 = -1 := by simp [g]
        have h1 : (intLatticeToEuclidean (g (φ n))) 1 = (φ n : ℝ) + 1 := by simp [g]
        rw [h0, h1]
        simp [Real.norm_eq_abs, sq_abs]
      rw [hnorm1, hnorm2]
    simp only [hdiff]
    have hinv_zero : Tendsto (fun n ↦ -(((φ n : ℝ) + 1) +
        Real.sqrt (1 + ((φ n : ℝ) + 1) ^ 2))⁻¹) atTop (𝓝 (0 : ℝ)) := by
      have hden_div : Tendsto (fun n ↦ (((φ n : ℝ) + 1) +
          Real.sqrt (1 + ((φ n : ℝ) + 1) ^ 2))) atTop atTop := by
        refine Filter.tendsto_atTop_mono (fun n ↦ ?_)
          ((Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop).comp
            hφ.tendsto_atTop)
        dsimp only [Function.comp_def]
        linarith [Real.sqrt_nonneg (1 + ((φ n : ℝ) + 1) ^ 2)]
      have h := (tendsto_inv_atTop_zero.comp hden_div).neg
      simpa only [Function.comp_def, neg_zero] using h
    refine hinv_zero.congr fun n ↦ ?_
    have hpos : 0 < ((φ n : ℝ) + 1) + Real.sqrt (1 + ((φ n : ℝ) + 1) ^ 2) := by positivity
    rw [← one_div, ← neg_div, div_eq_iff hpos.ne']
    have hsq : Real.sqrt (1 + ((φ n : ℝ) + 1) ^ 2) ^ 2 = 1 + ((φ n : ℝ) + 1) ^ 2 :=
      Real.sq_sqrt (by positivity)
    nlinarith
  have hval : j.1 k⁻¹ = 0 := tendsto_nhds_unique hlim_k hzero
  rw [hval]

end ErratumProofStep

/-! ### Erratum 2: Boundary $\overline{b(G)} \setminus b(G)$ vs. Sequential Limits -/

section ErratumHoroboundary

/-- The countable locally finite elementary abelian $2$-group
$\bigoplus_{i \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$, represented as finite sets of natural
numbers under symmetric difference (`symmDiff`). -/
structure FinSupportBool where
  /-- The finite support in $\mathbb{N}$. -/
  supp : Finset ℕ
  deriving DecidableEq

@[ext]
theorem FinSupportBool.ext {a b : FinSupportBool} (h : a.supp = b.supp) : a = b := by
  cases a; cases b; congr

instance : CommGroup FinSupportBool where
  one := ⟨∅⟩
  mul a b := ⟨symmDiff a.supp b.supp⟩
  inv a := a
  mul_assoc a b c := FinSupportBool.ext (symmDiff_assoc a.supp b.supp c.supp)
  one_mul a := FinSupportBool.ext (bot_symmDiff a.supp)
  mul_one a := FinSupportBool.ext (symmDiff_bot a.supp)
  inv_mul_cancel a := FinSupportBool.ext (symmDiff_self a.supp)
  mul_comm a b := FinSupportBool.ext (symmDiff_comm a.supp b.supp)

@[simp] theorem FinSupportBool.one_supp : (1 : FinSupportBool).supp = ∅ := rfl
@[simp] theorem FinSupportBool.mul_supp (a b : FinSupportBool) :
    (a * b).supp = symmDiff a.supp b.supp := rfl
@[simp] theorem FinSupportBool.inv_supp (a : FinSupportBool) : a⁻¹.supp = a.supp := rfl

/-- The weighted $\ell_1$ norm $\|a\| = \sum_{i \in \mathrm{supp}(a)} (i + 1)$ on
`FinSupportBool`. -/
def finSupportWeight (a : FinSupportBool) : ℝ :=
  ∑ i ∈ a.supp, ((i : ℝ) + 1)

theorem finSupportWeight_nonneg (a : FinSupportBool) : 0 ≤ finSupportWeight a :=
  Finset.sum_nonneg fun i _ ↦ by positivity

theorem finSupportWeight_eq_zero_iff (a : FinSupportBool) :
    finSupportWeight a = 0 ↔ a = 1 := by
  constructor
  · intro h
    apply FinSupportBool.ext
    rw [FinSupportBool.one_supp]
    by_contra hne
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hle : ((i : ℝ) + 1) ≤ finSupportWeight a :=
      Finset.single_le_sum (f := fun j : ℕ ↦ ((j : ℝ) + 1)) (fun j _ ↦ by positivity) hi
    linarith
  · rintro rfl
    simp [finSupportWeight]

theorem finSupportWeight_mul_le (a b : FinSupportBool) :
    finSupportWeight (a * b) ≤ finSupportWeight a + finSupportWeight b := by
  change ∑ i ∈ symmDiff a.supp b.supp, ((i : ℝ) + 1) ≤
    (∑ i ∈ a.supp, ((i : ℝ) + 1)) + ∑ i ∈ b.supp, ((i : ℝ) + 1)
  have hsub : symmDiff a.supp b.supp ⊆ a.supp ∪ b.supp := by
    intro x hx
    rw [Finset.mem_symmDiff] at hx
    rw [Finset.mem_union]
    rcases hx with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  calc ∑ i ∈ symmDiff a.supp b.supp, ((i : ℝ) + 1)
      ≤ ∑ i ∈ a.supp ∪ b.supp, ((i : ℝ) + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ (∑ i ∈ a.supp, ((i : ℝ) + 1)) + ∑ i ∈ b.supp, ((i : ℝ) + 1) := by
        have h := Finset.sum_union_inter (s₁ := a.supp) (s₂ := b.supp)
          (f := fun i : ℕ ↦ ((i : ℝ) + 1))
        have hnn : 0 ≤ ∑ i ∈ a.supp ∩ b.supp, ((i : ℝ) + 1) :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        linarith

/-- Bi-invariant proper metric $d(a, b) = \sum_{i \in a \triangle b} (i + 1)$ on
`FinSupportBool`. -/
instance : MetricSpace FinSupportBool where
  dist a b := finSupportWeight (a * b⁻¹)
  dist_self a := by
    rw [mul_inv_cancel, finSupportWeight_eq_zero_iff]
  dist_comm a b := by
    congr 1
    apply FinSupportBool.ext
    simp [symmDiff_comm]
  dist_triangle a b c := by
    have hEq : a * c⁻¹ = (a * b⁻¹) * (b * c⁻¹) := by
      rw [mul_assoc, inv_mul_cancel_left]
    rw [hEq]
    exact finSupportWeight_mul_le _ _
  eq_of_dist_eq_zero {a b} h := by
    have h1 : a * b⁻¹ = 1 := (finSupportWeight_eq_zero_iff _).mp h
    exact eq_of_mul_inv_eq_one h1

theorem finSupportBool_isRightInvariantDist :
    IsRightInvariantDist (dist : FinSupportBool → FinSupportBool → ℝ) := by
  intro a b c
  change finSupportWeight ((a * c) * (b * c)⁻¹) = finSupportWeight (a * b⁻¹)
  rw [mul_inv_rev, mul_assoc, ← mul_assoc c c⁻¹ b⁻¹, mul_inv_cancel, one_mul]

instance : DiscreteTopology FinSupportBool := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro a
  rw [Metric.isOpen_singleton_iff]
  refine ⟨1, zero_lt_one, fun b hlt ↦ ?_⟩
  by_contra hne
  have hmul : b * a⁻¹ ≠ 1 := fun h ↦ hne (eq_of_mul_inv_eq_one h)
  have hne_supp : (b * a⁻¹).supp.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hmul (FinSupportBool.ext hemp)
  obtain ⟨i, hi⟩ := hne_supp
  have hge : (1 : ℝ) ≤ dist b a := by
    have h1 : ((i : ℝ) + 1) ≤ finSupportWeight (b * a⁻¹) :=
      Finset.single_le_sum (f := fun j : ℕ ↦ ((j : ℝ) + 1)) (fun j _ ↦ by positivity) hi
    have h2 : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    exact h2.trans h1
  linarith

instance : ProperSpace FinSupportBool := by
  refine ⟨fun a r ↦ ?_⟩
  have hfin : (Metric.closedBall a r).Finite := by
    let N : ℕ := ⌈max r 0⌉₊
    have hsub : (fun b : FinSupportBool ↦ (b * a⁻¹).supp) '' Metric.closedBall a r ⊆
        (Finset.range N).powerset := by
      rintro _ ⟨b, hb, rfl⟩
      rw [Finset.mem_coe, Finset.mem_powerset]
      intro i hi
      rw [Finset.mem_range]
      have hle : ((i : ℝ) + 1) ≤ dist b a :=
        Finset.single_le_sum (f := fun j : ℕ ↦ ((j : ℝ) + 1)) (fun j _ ↦ by positivity) hi
      have hr : dist b a ≤ r := Metric.mem_closedBall.mp hb
      have hN : max r 0 ≤ (N : ℝ) := Nat.le_ceil (max r 0)
      have hlt : (i : ℝ) < (N : ℝ) := by linarith [le_max_left r 0]
      exact_mod_cast hlt
    have hinj : Injective (fun b : FinSupportBool ↦ (b * a⁻¹).supp) := fun b₁ b₂ h ↦
      mul_right_cancel (FinSupportBool.ext h)
    exact ((Finset.finite_toSet _).subset hsub).of_finite_image hinj.injOn
  exact hfin.isCompact

instance : IsTopologicalGroup FinSupportBool := ⟨⟩

/-- **Counterexample to $\partial G = \overline{b(G)} \setminus b(G)$ (`main.tex`, line 180)**:
On the locally finite group $G = \bigoplus_{i \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$
(`FinSupportBool`) with the proper bi-invariant weighted $\ell_1$ metric, the basis sequence
$e_n = \{n\}$ diverges to infinity ($d(e_n, 1) = n + 1 \to \infty$), yet its horofunction
embeddings $b_{e_n}$ converge in `Metric.HorofunctionCompactification 1` to $b_1 \in b(G)$.
Consequently:
- `Metric.horofunctionEmb 1 1` belongs to `groupHoroboundary FinSupportBool` (the sequential
  horoboundary of limits from infinity), while it lies in the range of `horofunctionEmb 1`;
- its horoball is empty (`horoball (Metric.horofunctionEmb 1 1) = ∅`). -/
theorem counterexample_horoboundary_mem_range_emb :
    Metric.horofunctionEmb (1 : FinSupportBool) 1 ∈ groupHoroboundary FinSupportBool ∧
      Metric.horofunctionEmb (1 : FinSupportBool) 1 ∈
        Set.range (Metric.horofunctionEmb (1 : FinSupportBool)) ∧
      horoball (Metric.horofunctionEmb (1 : FinSupportBool) 1) = ∅ := by
  let e : ℕ → FinSupportBool := fun n ↦ ⟨{n}⟩
  have hdist_e : ∀ n : ℕ, dist (e n) (1 : FinSupportBool) = (n : ℝ) + 1 := by
    intro n
    change finSupportWeight (e n * 1⁻¹) = (n : ℝ) + 1
    rw [inv_one, mul_one]
    simp [finSupportWeight, e]
  have hdiv : Tendsto (fun n ↦ dist (e n) (1 : FinSupportBool)) atTop atTop := by
    simp only [hdist_e]
    exact Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hlim_pt : ∀ x : FinSupportBool,
      Tendsto (fun n ↦ (Metric.horofunctionEmb (1 : FinSupportBool) (e n)).1 x)
        atTop (𝓝 ((Metric.horofunctionEmb (1 : FinSupportBool) 1).1 x)) := by
    intro x
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i ∈ x.supp, i < N :=
      ⟨x.supp.sup id + 1, fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩
    refine tendsto_const_nhds.congr' ?_
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hnotmem : n ∉ x.supp := fun h ↦ absurd (hN n h) (not_lt_of_ge hn)
    simp only [Metric.horofunctionEmb_apply, dist_self, sub_zero]
    rw [dist_comm (1 : FinSupportBool) (e n), hdist_e n]
    have hsupp : (x * (e n)⁻¹).supp = insert n x.supp := by
      rw [FinSupportBool.mul_supp, FinSupportBool.inv_supp]
      ext i
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert, e]
      constructor
      · rintro (⟨hx, _⟩ | ⟨rfl, _⟩)
        · exact Or.inr hx
        · exact Or.inl rfl
      · rintro (rfl | hx)
        · exact Or.inr ⟨rfl, hnotmem⟩
        · exact Or.inl ⟨hx, fun h ↦ hnotmem (h ▸ hx)⟩
    have hweight : dist x (e n) = ((n : ℝ) + 1) + dist x 1 := by
      change finSupportWeight (x * (e n)⁻¹) = ((n : ℝ) + 1) + finSupportWeight (x * 1⁻¹)
      rw [inv_one, mul_one, finSupportWeight, hsupp, Finset.sum_insert hnotmem, finSupportWeight]
    linarith
  have hlim : Tendsto (fun n ↦ Metric.horofunctionEmb (1 : FinSupportBool) (e n))
      atTop (𝓝 (Metric.horofunctionEmb (1 : FinSupportBool) 1)) := by
    rw [tendsto_subtype_rng]
    have hlip : ∀ y : FinSupportBool,
        LipschitzWith 1 (Metric.horofunctionEmb (1 : FinSupportBool) y).1 := by
      intro y
      rw [lipschitzWith_iff_dist_le_mul]
      intro a b
      simp only [NNReal.coe_one, one_mul, Metric.horofunctionEmb_apply, Real.dist_eq]
      have h := abs_dist_sub_le a b y
      simpa only [sub_sub_sub_cancel_right] using h
    exact Metric.tendsto_compactOpen_of_pointwise_lipschitzWith_one
      (fun n ↦ hlip (e n)) (hlip 1) hlim_pt
  refine ⟨(mem_groupHoroboundary_iff).mpr ⟨e, hdiv, hlim⟩, ⟨1, rfl⟩, ?_⟩
  ext x
  simp only [mem_horoball_iff, Metric.horofunctionEmb_apply, dist_self, sub_zero,
    mem_empty_iff_false, iff_false, not_lt]
  exact dist_nonneg

end ErratumHoroboundary

/-! ### Erratum 3: Compact Infinite Groups Have Empty Horoboundary -/

section ErratumCompactInfiniteGroup

/-- **Counterexample to "infinite group" without non-compactness (`main.tex`, lines 125, 129,
426, 595, 683)**: The unit circle group `Circle` ($\mathbb{S}^1 \subseteq \mathbb{C}$) with its
Euclidean chord metric is an infinite, second-countable, locally compact (in fact compact)
topological group with a proper bi-invariant metric, yet both its sequential horoboundary
`groupHoroboundary Circle` and its topological horoboundary `Metric.Horoboundary (1 : Circle)`
($\overline{b(G)} \setminus b(G)$) are empty. Consequently, the existential horoball conclusions
of Theorems 1.1, 1.2 / 3.1, 4.3, and Corollary 4.7 fail for `Circle` (e.g. acting trivially on
$[0, 1]$), showing that non-compactness (`¬ CompactSpace G`, equivalently unboundedness) is
necessary. -/
theorem counterexample_compact_infinite_group_circle :
    Infinite Circle ∧
      IsRightInvariantDist (dist : Circle → Circle → ℝ) ∧
      ProperSpace Circle ∧
      groupHoroboundary Circle = ∅ ∧
      Metric.Horoboundary (1 : Circle) = ∅ := by
  have hinf : Infinite Circle := by
    refine Infinite.of_injective (fun n : ℕ ↦
      (⟨⟨((n : ℝ) + 1)⁻¹, Real.sqrt (1 - (((n : ℝ) + 1)⁻¹) ^ 2)⟩, by
        change _ ∈ Metric.sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, Complex.norm_def, Complex.normSq_apply]
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hle : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hsq_le : (((n : ℝ) + 1)⁻¹) ^ 2 ≤ 1 := by nlinarith [inv_nonneg.mpr hpos.le]
        have hsqrt : Real.sqrt (1 - (((n : ℝ) + 1)⁻¹) ^ 2) *
            Real.sqrt (1 - (((n : ℝ) + 1)⁻¹) ^ 2) = 1 - (((n : ℝ) + 1)⁻¹) ^ 2 :=
          Real.mul_self_sqrt (by linarith)
        rw [show ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1)⁻¹ +
          Real.sqrt (1 - (((n : ℝ) + 1)⁻¹) ^ 2) * Real.sqrt (1 - (((n : ℝ) + 1)⁻¹) ^ 2) = 1 by
          linarith [sq (((n : ℝ) + 1)⁻¹)], Real.sqrt_one]⟩ : Circle)) ?_
    intro m n hEq
    have hre := congr_arg (fun z : Circle ↦ (z : ℂ).re) hEq
    dsimp only at hre
    have hinv : ((m : ℝ) + 1) = ((n : ℝ) + 1) := inv_injective hre
    have hmn : (m : ℝ) = (n : ℝ) := by linarith
    exact_mod_cast hmn
  have hri : IsRightInvariantDist (dist : Circle → Circle → ℝ) := by
    intro g h f
    have hdist : ∀ a b : Circle, dist a b = ‖(a : ℂ) - (b : ℂ)‖ := fun a b ↦
      dist_eq_norm (a : ℂ) (b : ℂ)
    rw [hdist, hdist, Circle.coe_mul, Circle.coe_mul, ← sub_mul, norm_mul, Circle.norm_coe, mul_one]
  have hseq_empty : groupHoroboundary Circle = ∅ := by
    ext j
    simp only [mem_groupHoroboundary_iff, mem_empty_iff_false, iff_false]
    rintro ⟨g, hdiv, -⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hdiv.eventually (Filter.eventually_gt_atTop (2 : ℝ)))
    have hgt : (2 : ℝ) < dist (g N) (1 : Circle) := hN N le_rfl
    have hle : dist (g N) (1 : Circle) ≤ 2 := by
      have hdist : dist (g N) (1 : Circle) = ‖(g N : ℂ) - ((1 : Circle) : ℂ)‖ :=
        dist_eq_norm (g N : ℂ) ((1 : Circle) : ℂ)
      rw [hdist]
      calc ‖(g N : ℂ) - ((1 : Circle) : ℂ)‖
          ≤ ‖(g N : ℂ)‖ + ‖((1 : Circle) : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by simp
        _ = 2 := by norm_num
    linarith
  have htop_empty : Metric.Horoboundary (1 : Circle) = ∅ := by
    rw [← subset_empty_iff, ← hseq_empty]
    exact horoboundary_subset_groupHoroboundary (G := Circle)
  exact ⟨hinf, hri, inferInstance, hseq_empty, htop_empty⟩

end ErratumCompactInfiniteGroup

/-! ### Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- **Intended-domain witness for Sections 4–5**: the full two-shift `X = IntLattice 2 → Bool`
under the $\mathbb{Z}^2$-shift action is an infinite compact metrizable zero-dimensional system,
directly inhabiting Theorems 1.1, 1.3, 4.3, 4.4, 5.5, and Corollary 5.6 without vacuity. -/
theorem nonvacuity_zd_fullshift :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : Infinite X)
      (_ : MulAction (IntLattice 2) X) (_ : ContinuousConstSMul (IntLattice 2) X),
      ∃ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ¬ IsExpansiveAlong (IntLattice 2) (X := X) (latticeHalfSpace v) := by
  let X := IntLattice 2 → Bool
  have hcountable : Countable (IntLattice 2) := by
    have hinj : Injective (IntLattice.toFun (d := 2)) := fun a b h ↦ by
      ext i; exact congr_fun h i
    exact hinj.countable
  have : TopologicalSpace.MetrizableSpace X := inferInstance
  let mX : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let hact : MulAction (IntLattice 2) X :=
    { smul := fun g x h ↦ x (h * g)
      one_smul := fun x ↦ by funext h; exact congr_arg x (mul_one h)
      mul_smul := fun g₁ g₂ x ↦ by funext h; exact congr_arg x (mul_assoc h g₁ g₂).symm }
  let hcont : ContinuousConstSMul (IntLattice 2) X :=
    ⟨fun g ↦ continuous_pi fun h ↦ continuous_apply (h * g)⟩
  have hinf : Infinite X := by
    have hinfG : Infinite (IntLattice 2) := by
      refine Infinite.of_injective (fun n : ℕ ↦ (⟨![(n : ℤ), 0]⟩ : IntLattice 2)) ?_
      intro m n hEq
      have h1 := congr_arg (fun g : IntLattice 2 ↦ g.toFun 0) hEq
      simp only [Matrix.cons_val_zero] at h1
      exact_mod_cast h1
    exact inferInstance
  refine ⟨X, mX, inferInstance, hinf, hact, hcont, ?_⟩
  exact exists_nonexpansive_l2_halfSpace (d := 2) (X := X) (by decide)

/-- **Intended-domain witness for Section 4.2 (`cor:lemIII`)**: the trivial $\mathbb{Z}$-action on
the unit interval $[0, 1] \subseteq \mathbb{R}$ directly inhabits Corollary 4.7 with a genuine
non-degenerate continuum of positive dimension. -/
theorem nonvacuity_continua_interval :
    let X := Set.Icc (0 : ℝ) 1
    let _ : MulAction (IntLattice 1) X :=
      { smul := fun _ x ↦ x
        one_smul := fun _ ↦ rfl
        mul_smul := fun _ _ _ ↦ rfl }
    let _ : ContinuousSMul (IntLattice 1) X := ⟨continuous_snd⟩
    ∀ ε > 0, ∃ j ∈ groupHoroboundary (IntLattice 1),
      ∃ F : Set X, IsConnected F ∧ ∀ g ∈ insert (1 : IntLattice 1) (horoball j),
        0 < Metric.diam ((fun x : X ↦ g • x) '' F) ∧
        Metric.diam ((fun x : X ↦ g • x) '' F) < ε := by
  intro X _ _ ε hε
  have hnoncomp : ¬ CompactSpace (IntLattice 1) := by
    intro hcomp
    have hfin : (Set.univ : Set (IntLattice 1)).Finite := isCompact_univ.finite_of_discrete
    have hinf : Infinite (IntLattice 1) := by
      refine Infinite.of_injective (fun n : ℕ ↦ (⟨![(n : ℤ)]⟩ : IntLattice 1)) ?_
      intro m n hEq
      have h1 := congr_arg (fun g : IntLattice 1 ↦ g.toFun 0) hEq
      simp only [Matrix.cons_val_zero] at h1
      exact_mod_cast h1
    exact Set.infinite_univ hfin
  have hdim : 0 < smallInductiveDimension X := by
    by_contra hle
    push Not at hle
    have hZD : ZeroDimensionalSpace X :=
      (smallInductiveDimension_le_zero_iff_zeroDimensionalSpace).mp hle
    have hTD : TotallyDisconnectedSpace X := inferInstance
    have hconn : IsConnected (Set.univ : Set X) := isConnected_univ
    have hsub := hTD.isTotallyDisconnected_univ (Set.univ : Set X) (subset_refl _)
      hconn.isPreconnected
    have h01 : (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ : X) =
        ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ := hsub trivial trivial
    have hval := congr_arg Subtype.val h01
    norm_num at hval
  exact exists_horoball_connected_diam_lt (G := IntLattice 1) (X := X)
    (intLattice_isRightInvariantDist 1) hnoncomp hdim hε

end NonVacuity

end Papers.arxiv_2210_00115
