module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wael Baalbaki, Thomas Garrity, "Generating
   New Partition Identities via a Generalized Continued Fraction Algorithm", arXiv:2212.02369,
   https://arxiv.org/abs/2212.02369, DOI: https://doi.org/10.37236/12178. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02369.TriangleInverses

/-!
# Gauss Cylinder Partitions and Iterated Slow Triangle Bijections

Formalization of the Gauss cylinder sets $\triangle_d^G(n) \subset \mathcal{P}_{\geq 2}(n)$,
the iterated branch action $T_1^r$ and its explicit inverse $(T_1^{-1})^r$ for $0 \le r \le d$,
the composite action $T_0 \circ T_1^d$ onto its multiplicity-defined target set (with the exact
dimension-two multiplicity merge condition), and the resulting family of Gauss cylinder partition
identities.

## Main declarations

- `gaussCylinder`, `mem_gaussCylinder`,
  `gaussCylinder_zero_eq_triangle0`,
  `gaussCylinder_subset_triangle1`, `disjoint_gaussCylinder`.
- `stepTriangle1`, `stepTriangle1Inv`,
  `stepTriangle0`, `gaussIterTarget`,
  `stepTriangle1Iter_rep`, `numDistinctParts_stepTriangle1Iter`,
  `partAt_stepTriangle1Iter`, `multAt_stepTriangle1Iter`,
  `stepTriangle1Iter_extremal`,
  `stepTriangle1Iter_mem_gaussIterTarget`,
  `stepTriangle1Iter_mem_triangle0`,
  `stepTriangle1Inv_iter_mem_gaussCylinder`,
  `stepTriangle1Inv_iter_stepTriangle1_iter`,
  `stepTriangle1_iter_stepTriangle1Inv_iter`,
  `gaussIter1Equiv`, `image_stepTriangle1_gaussCylinder`,
  `triangle1Image_iter_gaussCylinder`,
  `card_gaussCylinder_eq_gaussIterTarget`.
- `gaussCompositeTarget`, `mem_gaussCompositeTarget`,
  `mem_gaussCompositeTarget_of_three_le`,
  `mem_gaussCompositeTarget_of_eq_two`,
  `gaussCompositeTarget_zero_eq_imageM0`,
  `triangle0_stepTriangle1Iter_mem_gaussCompositeTarget`,
  `numDistinctParts_triangle0_stepTriangle1Iter`,
  `partAt_triangle0_stepTriangle1Iter`,
  `multAt_triangle0_stepTriangle1Iter_three_le`,
  `gaussCompositeInv`, `gaussCompositeEquiv`,
  `image_stepTriangle0_stepTriangle1_gaussCylinder`,
  `triangle0Image_triangle1Image_iter_gaussCylinder`,
  `card_gaussCylinder_eq_gaussCompositeTarget`,
  `card_gaussCylinder_identities`.
- `gaussCylinder_five_one_eq_empty`,
  `gaussComposite_dim_two_erratum_witness`,
  `gaussCylinder_eleven_one_witness`.

## Source correspondence

Formalized under standard Lean axioms from `arXiv:2212.02369v1`:

`main.tex`: Section 4.2, lines 744–808 (definition of
$\triangle_d^G$, iterated $T_1^r$ bijection onto $\triangle_{d-r}^G \cap \{r k_1 < k_m\}$,
specialization $\triangle_0^G = \triangle_0$, composite $T_0 \circ T_1^d$ bijection, and the
Gauss cylinder partition identity theorem).

## Formalization Notes

In `main.tex` lines 784–807, the target multiplicity conditions
$d k_m < k_{m-1}$ and $k_m < k_1$ for $T_0 \circ T_1^d(\triangle_d^G)$ omit the dimension-two
coalescence: when $m = 2$, the multiplicities $l_1 + l_2$ and $d l_1 + l_m$ in line 794 merge into
the single coordinate $k_1 = (d + 1) l_1 + l_2$ while $k_2 = l_1$, making the exact condition
$(d + 1) k_2 < k_1$. At $n = 5, d = 1$, $q = (2, 1) \times [2, 1]$ satisfies $1 \cdot k_2 < k_1$
and $k_2 < k_1$, yet $T_0^{-1}(q) = (3, 2) \times [1, 1] \notin M_1(5)$ and
$\triangle_1^G(5) = \emptyset$ (`gaussCylinder_five_one_eq_empty`,
`gaussComposite_dim_two_erratum_witness`). Minor typos: line 793 prints $n\mu_m$ for $d\mu_m$, and
line 806 prints $T_0 \circ T_1^p(\triangle_d^G)$ for $T_0 \circ T_1^d(\triangle_d^G)$.
-/

public section

namespace Papers.arxiv_2212_02369

open Nat.Partition

/-! ### Gauss Cylinder Definition and Basic Properties -/

/-- The `d`-th Gauss cylinder $\triangle_d^G(n)$ of partitions of `n` with at least two distinct
part sizes satisfying $\lambda_2 + d\lambda_m < \lambda_1 < \lambda_2 + (d + 1)\lambda_m$. -/
@[expose] def gaussCylinder (n d : ℕ) : Finset n.Partition :=
  (distinctPartSizesGe n 2).filter fun p ↦
    if hp : 2 ≤ p.numDistinctParts then
      secondLargestPart p hp + d * p.smallestPart < p.largestPart ∧
        p.largestPart < secondLargestPart p hp + (d + 1) * p.smallestPart
    else False

theorem gaussCylinder_def (n d : ℕ) :
    gaussCylinder n d = (distinctPartSizesGe n 2).filter fun p ↦
      if hp : 2 ≤ p.numDistinctParts then
        secondLargestPart p hp + d * p.smallestPart < p.largestPart ∧
          p.largestPart < secondLargestPart p hp + (d + 1) * p.smallestPart
      else False := rfl

@[simp, grind =]
theorem mem_gaussCylinder {n d : ℕ} {p : n.Partition} :
    p ∈ gaussCylinder n d ↔
      ∃ hp : 2 ≤ p.numDistinctParts,
        secondLargestPart p hp + d * p.smallestPart < p.largestPart ∧
          p.largestPart < secondLargestPart p hp + (d + 1) * p.smallestPart := by
  rw [gaussCylinder_def, Finset.mem_filter, mem_distinctPartSizesGe]
  exact ⟨fun ⟨hp, h⟩ ↦ ⟨hp, by rwa [dite_eq_left hp] at h⟩,
    fun ⟨hp, h⟩ ↦ ⟨hp, by rwa [dite_eq_left hp]⟩⟩

/-- Any partition in `gaussCylinder n d` has at least two distinct part sizes. -/
theorem two_le_numDistinctParts_of_mem_gaussCylinder {n d : ℕ} {p : n.Partition}
    (hp : p ∈ gaussCylinder n d) : 2 ≤ p.numDistinctParts :=
  (mem_gaussCylinder.mp hp).1

/-- The `0`-th Gauss cylinder $\triangle_0^G(n)$ coincides with $\triangle_0(n)$. -/
theorem gaussCylinder_zero_eq_triangle0 (n : ℕ) : gaussCylinder n 0 = triangle0 n := by
  ext p
  simp only [mem_gaussCylinder, mem_triangle0, zero_mul, add_zero, zero_add, one_mul]
  exact ⟨fun ⟨hp, _, h⟩ ↦ ⟨hp, h⟩, fun ⟨hp, h⟩ ↦ ⟨hp, secondLargestPart_lt_largestPart hp, h⟩⟩

/-- For `1 ≤ d`, the Gauss cylinder $\triangle_d^G(n)$ is contained in $\triangle_1(n)$. -/
theorem gaussCylinder_subset_triangle1 (n d : ℕ) (hd : 1 ≤ d) :
    gaussCylinder n d ⊆ triangle1 n := by
  intro p hp
  obtain ⟨hp2, hlo, _⟩ := mem_gaussCylinder.mp hp
  have hmul : p.smallestPart ≤ d * p.smallestPart := by
    simpa using Nat.mul_le_mul_right p.smallestPart hd
  exact mem_triangle1.mpr ⟨hp2, by omega⟩

/-- Distinct Gauss cylinders $\triangle_{d_1}^G(n)$ and $\triangle_{d_2}^G(n)$ are disjoint. -/
theorem disjoint_gaussCylinder {n d₁ d₂ : ℕ} (hne : d₁ ≠ d₂) :
    Disjoint (gaussCylinder n d₁) (gaussCylinder n d₂) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  obtain ⟨_, hlo1, hhi1⟩ := mem_gaussCylinder.mp h1
  obtain ⟨_, hlo2, hhi2⟩ := mem_gaussCylinder.mp h2
  rcases lt_trichotomy d₁ d₂ with hlt | rfl | hgt
  · have hle : (d₁ + 1) * p.smallestPart ≤ d₂ * p.smallestPart :=
      Nat.mul_le_mul_right p.smallestPart hlt
    omega
  · exact hne rfl
  · have hle : (d₂ + 1) * p.smallestPart ≤ d₁ * p.smallestPart :=
      Nat.mul_le_mul_right p.smallestPart hgt
    omega

/-! ### Totalized Branch Steps and Iterated $T_1$ Target -/

/-- Totalized single step of $T_1$ on `n.Partition`, acting as `triangleMap` on `triangle1 n`
and the identity outside `triangle1 n`. -/
@[expose] def stepTriangle1 {n : ℕ} (p : n.Partition) : n.Partition :=
  if hp : p ∈ triangle1 n then triangleMap p (two_le_numDistinctParts_of_mem_triangle1 hp) else p

theorem stepTriangle1_def {n : ℕ} (p : n.Partition) :
    stepTriangle1 p =
      if hp : p ∈ triangle1 n then triangleMap p (two_le_numDistinctParts_of_mem_triangle1 hp)
      else p := rfl

/-- Evaluation of `stepTriangle1` on `triangle1 n`. -/
theorem stepTriangle1_of_mem {n : ℕ} {p : n.Partition} (hp : p ∈ triangle1 n) :
    stepTriangle1 p = triangleMap p (two_le_numDistinctParts_of_mem_triangle1 hp) :=
  dite_eq_left hp

/-- Evaluation of `stepTriangle1` outside `triangle1 n`. -/
theorem stepTriangle1_of_notMem {n : ℕ} {p : n.Partition} (hp : p ∉ triangle1 n) :
    stepTriangle1 p = p := dite_eq_right hp

/-- Totalized single step of $T_1^{-1}$ on `n.Partition`, acting as `triangleInv1` on `imageM1 n`
and the identity outside `imageM1 n`. -/
@[expose] def stepTriangle1Inv {n : ℕ} (q : n.Partition) : n.Partition :=
  if hq : q ∈ imageM1 n then triangleInv1 q hq else q

theorem stepTriangle1Inv_def {n : ℕ} (q : n.Partition) :
    stepTriangle1Inv q = if hq : q ∈ imageM1 n then triangleInv1 q hq else q := rfl

/-- Evaluation of `stepTriangle1Inv` on `imageM1 n`. -/
theorem stepTriangle1Inv_of_mem {n : ℕ} {q : n.Partition} (hq : q ∈ imageM1 n) :
    stepTriangle1Inv q = triangleInv1 q hq := dite_eq_left hq

/-- Evaluation of `stepTriangle1Inv` outside `imageM1 n`. -/
theorem stepTriangle1Inv_of_notMem {n : ℕ} {q : n.Partition} (hq : q ∉ imageM1 n) :
    stepTriangle1Inv q = q := dite_eq_right hq

/-- Totalized single step of $T_0$ on `n.Partition`, acting as `triangleMap` on `triangle0 n`
and the identity outside `triangle0 n`. -/
@[expose] def stepTriangle0 {n : ℕ} (p : n.Partition) : n.Partition :=
  if hp : p ∈ triangle0 n then triangleMap p (two_le_numDistinctParts_of_mem_triangle0 hp) else p

theorem stepTriangle0_def {n : ℕ} (p : n.Partition) :
    stepTriangle0 p =
      if hp : p ∈ triangle0 n then triangleMap p (two_le_numDistinctParts_of_mem_triangle0 hp)
      else p := rfl

/-- Evaluation of `stepTriangle0` on `triangle0 n`. -/
theorem stepTriangle0_of_mem {n : ℕ} {p : n.Partition} (hp : p ∈ triangle0 n) :
    stepTriangle0 p = triangleMap p (two_le_numDistinctParts_of_mem_triangle0 hp) :=
  dite_eq_left hp

/-- Evaluation of `stepTriangle0` outside `triangle0 n`. -/
theorem stepTriangle0_of_notMem {n : ℕ} {p : n.Partition} (hp : p ∉ triangle0 n) :
    stepTriangle0 p = p := dite_eq_right hp

/-- Single-step left inverse `stepTriangle1Inv (stepTriangle1 p) = p` on `triangle1 n`. -/
theorem stepTriangle1Inv_stepTriangle1 {n : ℕ} {p : n.Partition} (hp : p ∈ triangle1 n) :
    stepTriangle1Inv (stepTriangle1 p) = p := by
  rw [stepTriangle1_of_mem hp, stepTriangle1Inv_of_mem (triangleMap_mem_imageM1 hp _),
    triangleInv1_triangleMap hp]

/-- Single-step right inverse `stepTriangle1 (stepTriangle1Inv q) = q` on `imageM1 n`. -/
theorem stepTriangle1_stepTriangle1Inv {n : ℕ} {q : n.Partition} (hq : q ∈ imageM1 n) :
    stepTriangle1 (stepTriangle1Inv q) = q := by
  rw [stepTriangle1Inv_of_mem hq, stepTriangle1_of_mem (triangleInv1_mem_triangle1 hq),
    triangleMap_triangleInv1 hq]

/-- Target finset $\triangle_{d-r}^G(n) \cap \{q : r \cdot k_1 < k_m\}$ of $T_1^r$ on
$\triangle_d^G(n)$. -/
@[expose] def gaussIterTarget (n d r : ℕ) : Finset n.Partition :=
  (gaussCylinder n (d - r)).filter fun q ↦ r * largestMult q < smallestMult q

theorem gaussIterTarget_def (n d r : ℕ) :
    gaussIterTarget n d r =
      (gaussCylinder n (d - r)).filter fun q ↦ r * largestMult q < smallestMult q := rfl

@[simp, grind =]
theorem mem_gaussIterTarget {n d r : ℕ} {q : n.Partition} :
    q ∈ gaussIterTarget n d r ↔
      q ∈ gaussCylinder n (d - r) ∧ r * largestMult q < smallestMult q :=
  Finset.mem_filter

/-- At `r = 0`, `gaussIterTarget n d 0` coincides with `gaussCylinder n d`. -/
theorem gaussIterTarget_zero (n d : ℕ) : gaussIterTarget n d 0 = gaussCylinder n d := by
  ext q
  simp only [mem_gaussIterTarget, Nat.sub_zero, zero_mul, and_iff_left_iff_imp]
  intro hq
  exact smallestMult_pos (pos_of_two_le_numDistinctParts
    (two_le_numDistinctParts_of_mem_gaussCylinder hq)) q

/-- At `r = d`, `gaussIterTarget n d d` is the subset of `triangle0 n` with `d * k₁ < k_m`. -/
theorem gaussIterTarget_self (n d : ℕ) :
    gaussIterTarget n d d = (triangle0 n).filter fun q ↦ d * largestMult q < smallestMult q := by
  rw [gaussIterTarget_def, Nat.sub_self, gaussCylinder_zero_eq_triangle0]

/-! ### Explicit Part-Multiplicity Representation and Bijection for $T_1^r$ -/

/-- Canonical part-multiplicity representation of `stepTriangle1^[r] p` for
`p ∈ gaussCylinder n d` and `r ≤ d`. -/
theorem stepTriangle1Iter_rep {n d r : ℕ} {p : n.Partition}
    (hp : p ∈ gaussCylinder n d) (hr : r ≤ d) :
    let pv : Fin p.numDistinctParts → ℕ := fun i ↦
      if i.1 = 0 then p.largestPart - r * p.smallestPart else partAt p i
    let mv : Fin p.numDistinctParts → ℕ := fun i ↦
      if i.1 + 1 < p.numDistinctParts then multAt p i else r * largestMult p + smallestMult p
    StrictAnti pv ∧ (∀ i, 0 < mv i) ∧
      (stepTriangle1^[r] p).parts = ∑ i, Multiset.replicate (mv i) (pv i) := by
  obtain ⟨hp2, hlo, _⟩ := mem_gaussCylinder.mp hp
  have hn := pos_of_two_le_numDistinctParts hp2
  let pv (k : ℕ) (i : Fin p.numDistinctParts) : ℕ :=
    if i.1 = 0 then p.largestPart - k * p.smallestPart else partAt p i
  let mv (k : ℕ) (i : Fin p.numDistinctParts) : ℕ :=
    if i.1 + 1 < p.numDistinctParts then multAt p i else k * largestMult p + smallestMult p
  have hAnti_gen : ∀ k ≤ d, StrictAnti (pv k) := fun k hk i j hij ↦ by
    dsimp only [pv]
    rw [ite_eq_right (by change i.1 < j.1 at hij; omega : j.1 ≠ 0)]
    split_ifs
    · have hle1 : partAt p j ≤ secondLargestPart p hp2 := by
        rw [secondLargestPart_def]
        exact (strictAnti_partAt p).antitone (by change 1 ≤ j.1; omega)
      have := Nat.mul_le_mul_right p.smallestPart hk; omega
    · exact strictAnti_partAt p hij
  have hmp_gen : ∀ k i, 0 < mv k i := fun k i ↦ by
    dsimp only [mv]; split_ifs
    · exact multAt_pos p i
    · exact Nat.add_pos_right _ (smallestMult_pos hn p)
  refine ⟨hAnti_gen r hr, hmp_gen r, ?_⟩
  change (stepTriangle1^[r] p).parts = ∑ i, Multiset.replicate (mv r i) (pv r i)
  induction r with
  | zero =>
    rw [Function.iterate_zero, id_eq, parts_eq_sum_partAt p]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [pv, mv]
    congr 1
    · split_ifs with h
      · rfl
      · simp [show i = ⟨p.numDistinctParts - 1, by omega⟩ from Fin.ext (by dsimp; omega),
          multAt_last_eq_smallestMult p (by omega)]
    · split_ifs with h
      · simp [show i = ⟨0, by omega⟩ from Fin.ext h, partAt_zero_eq_largestPart p (by omega)]
      · rfl
  | succ k ih =>
    have hk : k ≤ d := by omega
    have hparts_k := ih hk
    have hAk := hAnti_gen k hk
    have hmk := hmp_gen k
    set q := stepTriangle1^[k] p
    have hq2 : 2 ≤ q.numDistinctParts := by
      rw [numDistinctParts_eq_of_parts_sum (pv k) (mv k) hAk hmk hparts_k]; exact hp2
    have hq_lp : q.largestPart = p.largestPart - k * p.smallestPart := by
      rw [largestPart_eq_of_parts_sum (pv k) (mv k) (by omega) hAk hmk hparts_k]; simp [pv]
    have hq_lm : largestMult q = largestMult p := by
      rw [largestMult_eq_of_parts_sum (pv k) (mv k) (by omega) hAk hmk hparts_k]
      simp [mv, show 0 + 1 < p.numDistinctParts by omega, multAt_zero_eq_largestMult p (by omega)]
    have hq_sp : q.smallestPart = p.smallestPart := by
      rw [smallestPart_eq_of_parts_sum (pv k) (mv k) (by omega) hAk hmk hparts_k]
      simp [pv, show p.numDistinctParts - 1 ≠ 0 by omega, partAt_last_eq_smallestPart p (by omega)]
    have hgt : secondLargestPart q hq2 + q.smallestPart < q.largestPart := by
      rw [secondLargestPart_eq_of_parts_sum (pv k) (mv k) hp2 hAk hmk hparts_k, hq_sp, hq_lp]
      simp only [pv, Nat.one_ne_zero, ite_false, ← secondLargestPart_def]
      have := Nat.mul_le_mul_right p.smallestPart hr
      have : (k + 1) * p.smallestPart = k * p.smallestPart + p.smallestPart := by
        rw [Nat.add_mul, one_mul]
      omega
    have hq1 : q ∈ triangle1 n := mem_triangle1.mpr ⟨hq2, hgt⟩
    rw [Function.iterate_succ_apply', stepTriangle1_of_mem hq1, parts_triangleMap,
      triangleParts_of_gt hgt, hq_lm, hq_lp, hq_sp, hparts_k,
      sum_fin_split_zero_last hp2 (fun i ↦ Multiset.replicate (mv k i) (pv k i)),
      sum_fin_split_zero_last hp2 (fun i ↦ Multiset.replicate (mv (k + 1) i) (pv (k + 1) i))]
    have h0k : Multiset.replicate (mv k ⟨0, by omega⟩) (pv k ⟨0, by omega⟩) =
        Multiset.replicate (largestMult p) (p.largestPart - k * p.smallestPart) := by
      simp [pv, mv, show 0 + 1 < p.numDistinctParts by omega,
        multAt_zero_eq_largestMult p (by omega)]
    have hlk : Multiset.replicate (mv k ⟨p.numDistinctParts - 1, by omega⟩)
        (pv k ⟨p.numDistinctParts - 1, by omega⟩) =
        Multiset.replicate (k * largestMult p + smallestMult p) p.smallestPart := by
      simp [pv, mv, show p.numDistinctParts - 1 ≠ 0 by omega,
        show ¬ (p.numDistinctParts - 1 + 1 < p.numDistinctParts) by omega,
        partAt_last_eq_smallestPart p (by omega)]
    have h0s : Multiset.replicate (mv (k + 1) ⟨0, by omega⟩) (pv (k + 1) ⟨0, by omega⟩) =
        Multiset.replicate (largestMult p)
          (p.largestPart - k * p.smallestPart - p.smallestPart) := by
      simp [pv, mv, show 0 + 1 < p.numDistinctParts by omega,
        multAt_zero_eq_largestMult p (by omega), Nat.sub_sub, Nat.add_mul]
    have hls : Multiset.replicate (mv (k + 1) ⟨p.numDistinctParts - 1, by omega⟩)
        (pv (k + 1) ⟨p.numDistinctParts - 1, by omega⟩) =
        Multiset.replicate (k * largestMult p + smallestMult p) p.smallestPart +
          Multiset.replicate (largestMult p) p.smallestPart := by
      rw [← Multiset.replicate_add]
      simp only [pv, mv, show ¬ (p.numDistinctParts - 1 + 1 < p.numDistinctParts) by omega,
        ite_false, show p.numDistinctParts - 1 ≠ 0 by omega,
        partAt_last_eq_smallestPart p (by omega)]
      congr 1; rw [Nat.add_mul, one_mul]; omega
    have hmid : (∑ j : Fin (p.numDistinctParts - 2),
        Multiset.replicate (mv k ⟨j.1 + 1, by omega⟩) (pv k ⟨j.1 + 1, by omega⟩)) =
        ∑ j : Fin (p.numDistinctParts - 2),
          Multiset.replicate (mv (k + 1) ⟨j.1 + 1, by omega⟩) (pv (k + 1) ⟨j.1 + 1, by omega⟩) :=
      Finset.sum_congr rfl fun j _ ↦ by
        simp [pv, mv, show j.1 + 1 + 1 < p.numDistinctParts by omega]
    rw [h0k, hlk, h0s, hls, hmid, add_assoc (Multiset.replicate (largestMult p) _),
      add_tsub_cancel_left]
    ac_rfl

/-- `stepTriangle1^[r]` preserves `numDistinctParts` on `gaussCylinder n d` for `r ≤ d`. -/
theorem numDistinctParts_stepTriangle1Iter {n d r : ℕ} {p : n.Partition}
    (hp : p ∈ gaussCylinder n d) (hr : r ≤ d) :
    (stepTriangle1^[r] p).numDistinctParts = p.numDistinctParts := by
  obtain ⟨hA, hmp, hparts⟩ := stepTriangle1Iter_rep hp hr
  exact numDistinctParts_eq_of_parts_sum _ _ hA hmp hparts

/-- Explicit distinct parts of `stepTriangle1^[r] p` for `p ∈ gaussCylinder n d` and `r ≤ d`:
$(\lambda_1 - r\lambda_m, \lambda_2, \ldots, \lambda_m)$. -/
theorem partAt_stepTriangle1Iter {n d r : ℕ} {p : n.Partition}
    (hp : p ∈ gaussCylinder n d) (hr : r ≤ d)
    (i : Fin (stepTriangle1^[r] p).numDistinctParts) :
    partAt (stepTriangle1^[r] p) i =
      if i.1 = 0 then p.largestPart - r * p.smallestPart
      else partAt p (Fin.cast (numDistinctParts_stepTriangle1Iter hp hr) i) := by
  obtain ⟨hA, hmp, hparts⟩ := stepTriangle1Iter_rep hp hr
  exact partAt_eq_of_parts_sum _ _ hA hmp hparts i

/-- Explicit multiplicities of `stepTriangle1^[r] p` for `p ∈ gaussCylinder n d` and `r ≤ d`:
$[k_1, \ldots, k_{m-1}, r k_1 + k_m]$. -/
theorem multAt_stepTriangle1Iter {n d r : ℕ} {p : n.Partition}
    (hp : p ∈ gaussCylinder n d) (hr : r ≤ d)
    (i : Fin (stepTriangle1^[r] p).numDistinctParts) :
    multAt (stepTriangle1^[r] p) i =
      if i.1 + 1 < p.numDistinctParts then
        multAt p (Fin.cast (numDistinctParts_stepTriangle1Iter hp hr) i)
      else r * largestMult p + smallestMult p := by
  obtain ⟨hA, hmp, hparts⟩ := stepTriangle1Iter_rep hp hr
  exact multAt_eq_of_parts_sum _ _ hA hmp hparts i

/-- Extremal parts and multiplicities of `stepTriangle1^[r] p` for `p ∈ gaussCylinder n d` and
`r ≤ d`. -/
theorem stepTriangle1Iter_extremal {n d r : ℕ} {p : n.Partition}
    (hp : p ∈ gaussCylinder n d) (hr : r ≤ d) :
    (stepTriangle1^[r] p).largestPart = p.largestPart - r * p.smallestPart ∧
      largestMult (stepTriangle1^[r] p) = largestMult p ∧
      (stepTriangle1^[r] p).smallestPart = p.smallestPart ∧
      smallestMult (stepTriangle1^[r] p) = r * largestMult p + smallestMult p := by
  have hp2 := two_le_numDistinctParts_of_mem_gaussCylinder hp
  obtain ⟨hA, hmp, hparts⟩ := stepTriangle1Iter_rep hp hr
  exact ⟨by rw [largestPart_eq_of_parts_sum _ _ (by omega) hA hmp hparts]; simp,
    by rw [largestMult_eq_of_parts_sum _ _ (by omega) hA hmp hparts]
       simp [show 0 + 1 < p.numDistinctParts by omega, multAt_zero_eq_largestMult p (by omega)],
    by rw [smallestPart_eq_of_parts_sum _ _ (by omega) hA hmp hparts]
       simp [show p.numDistinctParts - 1 ≠ 0 by omega, partAt_last_eq_smallestPart p (by omega)],
    by rw [smallestMult_eq_of_parts_sum _ _ (by omega) hA hmp hparts]
       simp [show ¬ (p.numDistinctParts - 1 + 1 < p.numDistinctParts) by omega]⟩

/-- `stepTriangle1^[r]` preserves `secondLargestPart` on `gaussCylinder n d` for `r ≤ d`. -/
theorem secondLargestPart_stepTriangle1Iter {n d r : ℕ} {p : n.Partition}
    (hp : p ∈ gaussCylinder n d) (hr : r ≤ d)
    (h2 : 2 ≤ (stepTriangle1^[r] p).numDistinctParts) :
    secondLargestPart (stepTriangle1^[r] p) h2 =
      secondLargestPart p (two_le_numDistinctParts_of_mem_gaussCylinder hp) := by
  have hp2 := two_le_numDistinctParts_of_mem_gaussCylinder hp
  obtain ⟨hA, hmp, hparts⟩ := stepTriangle1Iter_rep hp hr
  have hs := secondLargestPart_eq_of_parts_sum _ _ hp2 hA hmp hparts
  simpa [secondLargestPart_def] using hs

/-- For `p ∈ gaussCylinder n d` and `r ≤ d`, `stepTriangle1^[r] p` belongs to
`gaussIterTarget n d r`. -/
theorem stepTriangle1Iter_mem_gaussIterTarget {n d r : ℕ} {p : n.Partition}
    (hp : p ∈ gaussCylinder n d) (hr : r ≤ d) :
    stepTriangle1^[r] p ∈ gaussIterTarget n d r := by
  have hp2 := two_le_numDistinctParts_of_mem_gaussCylinder hp
  obtain ⟨_, hlo, hhi⟩ := mem_gaussCylinder.mp hp
  have hlo' : secondLargestPart p hp2 + d * p.smallestPart < p.largestPart := hlo
  have hhi' : p.largestPart < secondLargestPart p hp2 + (d + 1) * p.smallestPart := hhi
  have h2' : 2 ≤ (stepTriangle1^[r] p).numDistinctParts := by
    rw [numDistinctParts_stepTriangle1Iter hp hr]; exact hp2
  obtain ⟨hlp, hlm, hsp, hsm⟩ := stepTriangle1Iter_extremal hp hr
  have hsec := secondLargestPart_stepTriangle1Iter hp hr h2'
  rw [mem_gaussIterTarget, mem_gaussCylinder]
  refine ⟨⟨h2', ?_, ?_⟩, ?_⟩
  · rw [hsec, hsp, hlp]
    have : (d - r) * p.smallestPart + r * p.smallestPart = d * p.smallestPart := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hr]
    omega
  · rw [hsec, hsp, hlp]
    have := secondLargestPart_pos hp2
    have := Nat.mul_le_mul_right p.smallestPart hr
    have : (d + 1) * p.smallestPart = (d - r + 1) * p.smallestPart + r * p.smallestPart := by
      conv_lhs => rw [show d + 1 = (d - r + 1) + r by omega]
      rw [Nat.add_mul]
    omega
  · rw [hlm, hsm]
    exact Nat.lt_add_of_pos_right (smallestMult_pos (pos_of_two_le_numDistinctParts hp2) p)

/-- Single-step forward action of `stepTriangle1` on `gaussCylinder n d` for `1 ≤ d`. -/
theorem stepTriangle1_mem_gaussCylinder_sub_one {n d : ℕ} {p : n.Partition}
    (hp : p ∈ gaussCylinder n d) (hd : 1 ≤ d) : stepTriangle1 p ∈ gaussCylinder n (d - 1) :=
  (mem_gaussIterTarget.mp (stepTriangle1Iter_mem_gaussIterTarget (r := 1) hp hd)).1

/-- For `p ∈ gaussCylinder n d`, `stepTriangle1^[d] p` belongs to `triangle0 n`. -/
theorem stepTriangle1Iter_mem_triangle0 {n d : ℕ} {p : n.Partition} (hp : p ∈ gaussCylinder n d) :
    stepTriangle1^[d] p ∈ triangle0 n := by
  have hm := stepTriangle1Iter_mem_gaussIterTarget hp le_rfl
  rw [gaussIterTarget_self, Finset.mem_filter] at hm; exact hm.1

private theorem mem_imageM1_of_mem_gaussIterTarget_succ {n d r : ℕ} {q : n.Partition}
    (hq : q ∈ gaussIterTarget n d (r + 1)) : q ∈ imageM1 n := by
  have hmult := (mem_gaussIterTarget.mp hq).2
  have hle : largestMult q ≤ (r + 1) * largestMult q := by
    simpa using Nat.mul_le_mul_right (largestMult q) (by omega : 1 ≤ r + 1)
  exact mem_imageM1.mpr (by omega)

/-- Single-step inverse of `stepTriangle1Inv` on `gaussIterTarget n d (r + 1)` (`r + 1 ≤ d`). -/
theorem stepTriangle1Inv_mem_gaussIterTarget_pred {n d r : ℕ} {q : n.Partition}
    (hq : q ∈ gaussIterTarget n d (r + 1)) (hr : r + 1 ≤ d) :
    stepTriangle1Inv q ∈ gaussIterTarget n d r := by
  have hq1 := mem_imageM1_of_mem_gaussIterTarget_succ hq
  obtain ⟨hqc, hmult⟩ := mem_gaussIterTarget.mp hq
  obtain ⟨hq2, hlo, hhi⟩ := mem_gaussCylinder.mp hqc
  rw [stepTriangle1Inv_of_mem hq1, mem_gaussIterTarget, mem_gaussCylinder]
  have hdim := numDistinctParts_triangleInv1 hq1
  obtain ⟨hlp, hlm, hsp, hsm⟩ := inv1_extremal hq1
  have hsec := secondLargestPart_triangleInv1 hq1
  have hd1 : d - (r + 1) + 1 = d - r := by omega
  refine ⟨⟨by omega, ?_, ?_⟩, ?_⟩
  · rw [hsec, hsp, hlp, ← hd1, Nat.add_mul, one_mul]; omega
  · rw [hsec, hsp, hlp, ← hd1, Nat.add_mul, one_mul]; omega
  · rw [hlm, hsm]; rw [Nat.add_mul, one_mul] at hmult; omega

/-- For `q ∈ gaussIterTarget n d r` (`r ≤ d`), `stepTriangle1Inv^[r] q ∈ gaussCylinder n d`. -/
theorem stepTriangle1Inv_iter_mem_gaussCylinder {n d r : ℕ} {q : n.Partition}
    (hq : q ∈ gaussIterTarget n d r) (hr : r ≤ d) : stepTriangle1Inv^[r] q ∈ gaussCylinder n d := by
  induction r generalizing q with
  | zero => simpa [Nat.sub_zero] using (mem_gaussIterTarget.mp hq).1
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (stepTriangle1Inv_mem_gaussIterTarget_pred hq hr) (by omega)

/-- Left inverse identity `stepTriangle1Inv^[r] (stepTriangle1^[r] p) = p` (`r ≤ d`). -/
theorem stepTriangle1Inv_iter_stepTriangle1_iter {n d r : ℕ} {p : n.Partition}
    (hp : p ∈ gaussCylinder n d) (hr : r ≤ d) : stepTriangle1Inv^[r] (stepTriangle1^[r] p) = p := by
  induction r generalizing d p with
  | zero => rfl
  | succ k ih =>
    have hd : 1 ≤ d := by omega
    rw [Function.iterate_succ_apply' stepTriangle1Inv, Function.iterate_succ_apply stepTriangle1,
      ih (stepTriangle1_mem_gaussCylinder_sub_one hp hd) (by omega),
      stepTriangle1Inv_stepTriangle1 (gaussCylinder_subset_triangle1 n d hd hp)]

/-- Right inverse identity `stepTriangle1^[r] (stepTriangle1Inv^[r] q) = q` (`r ≤ d`). -/
theorem stepTriangle1_iter_stepTriangle1Inv_iter {n d r : ℕ} {q : n.Partition}
    (hq : q ∈ gaussIterTarget n d r) (hr : r ≤ d) :
    stepTriangle1^[r] (stepTriangle1Inv^[r] q) = q := by
  induction r generalizing q with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply' stepTriangle1, Function.iterate_succ_apply stepTriangle1Inv,
      ih (stepTriangle1Inv_mem_gaussIterTarget_pred hq hr) (by omega),
      stepTriangle1_stepTriangle1Inv (mem_imageM1_of_mem_gaussIterTarget_succ hq)]

/-- Bijection $T_1^r : \triangle_d^G(n) \simeq \triangle_{d-r}^G(n) \cap \{q : r k_1 < k_m\}$
for `r ≤ d`. -/
@[expose] def gaussIter1Equiv (n d r : ℕ) (hr : r ≤ d) :
    ↥(gaussCylinder n d) ≃ ↥(gaussIterTarget n d r) where
  toFun p := ⟨stepTriangle1^[r] p.1, stepTriangle1Iter_mem_gaussIterTarget p.2 hr⟩
  invFun q := ⟨stepTriangle1Inv^[r] q.1, stepTriangle1Inv_iter_mem_gaussCylinder q.2 hr⟩
  left_inv p := Subtype.ext (stepTriangle1Inv_iter_stepTriangle1_iter p.2 hr)
  right_inv q := Subtype.ext (stepTriangle1_iter_stepTriangle1Inv_iter q.2 hr)

@[simp]
theorem gaussIter1Equiv_apply (n d r : ℕ) (hr : r ≤ d) (p : ↥(gaussCylinder n d)) :
    gaussIter1Equiv n d r hr p =
      ⟨stepTriangle1^[r] p.1, stepTriangle1Iter_mem_gaussIterTarget p.2 hr⟩ := rfl

@[simp]
theorem gaussIter1Equiv_symm_apply (n d r : ℕ) (hr : r ≤ d) (q : ↥(gaussIterTarget n d r)) :
    (gaussIter1Equiv n d r hr).symm q =
      ⟨stepTriangle1Inv^[r] q.1, stepTriangle1Inv_iter_mem_gaussCylinder q.2 hr⟩ := rfl

/-- Finset image identity `(gaussCylinder n d).image (stepTriangle1^[r]) = gaussIterTarget n d r`
for `r ≤ d`. -/
theorem image_stepTriangle1_gaussCylinder (n d r : ℕ) (hr : r ≤ d) :
    (gaussCylinder n d).image (stepTriangle1^[r]) = gaussIterTarget n d r := by
  ext q
  simp only [Finset.mem_image]
  exact ⟨fun ⟨p, hp, hEq⟩ ↦ hEq ▸ stepTriangle1Iter_mem_gaussIterTarget hp hr,
    fun hq ↦ ⟨stepTriangle1Inv^[r] q, stepTriangle1Inv_iter_mem_gaussCylinder hq hr,
      stepTriangle1_iter_stepTriangle1Inv_iter hq hr⟩⟩

/-- On any subset `S ⊆ triangle1 n`, `triangle1Image S` equals `S.image stepTriangle1`. -/
theorem triangle1Image_eq_image_stepTriangle1 {n : ℕ} {S : Finset n.Partition}
    (hS : S ⊆ triangle1 n) : triangle1Image S = S.image stepTriangle1 := by
  ext q
  simp only [mem_triangle1Image, Finset.mem_image]
  exact ⟨fun ⟨p, hpS, hp1, hEq⟩ ↦ ⟨p, hpS, by rw [stepTriangle1_of_mem hp1, hEq]⟩,
    fun ⟨p, hpS, hEq⟩ ↦ ⟨p, hpS, hS hpS, by rwa [← stepTriangle1_of_mem (hS hpS)]⟩⟩

/-- Iterated subset image `triangle1Image^[r] (gaussCylinder n d) = gaussIterTarget n d r`
for `r ≤ d`. -/
theorem triangle1Image_iter_gaussCylinder (n d r : ℕ) (hr : r ≤ d) :
    triangle1Image^[r] (gaussCylinder n d) = gaussIterTarget n d r := by
  induction r with
  | zero => simp [gaussIterTarget_zero]
  | succ k ih =>
    have hsub : gaussIterTarget n d k ⊆ triangle1 n := fun p hp ↦
      gaussCylinder_subset_triangle1 n (d - k) (by omega) (mem_gaussIterTarget.mp hp).1
    rw [Function.iterate_succ_apply', ih (by omega), triangle1Image_eq_image_stepTriangle1 hsub,
      ← image_stepTriangle1_gaussCylinder n d k (by omega), ← Finset.image_comp,
      ← Function.iterate_succ' stepTriangle1]
    exact image_stepTriangle1_gaussCylinder n d (k + 1) hr

/-- Cardinality identity `|(gaussCylinder n d)| = |(gaussIterTarget n d r)|` for `r ≤ d`. -/
theorem card_gaussCylinder_eq_gaussIterTarget (n d r : ℕ) (hr : r ≤ d) :
    (gaussCylinder n d).card = (gaussIterTarget n d r).card := by
  rw [← Fintype.card_coe (gaussCylinder n d), ← Fintype.card_coe (gaussIterTarget n d r)]
  exact Fintype.card_congr (gaussIter1Equiv n d r hr)

/-! ### Composite Action $T_0 \circ T_1^d$, Repaired Target, and Partition Identity Theorem -/

/-- Exact target finset of the composite map $T_0 \circ T_1^d$ on $\triangle_d^G(n)$:
partitions of `n` with `dim ≥ 3`, $d k_m < k_{m-1}$, and $k_m < k_1$, together with
dimension-two partitions satisfying $(d + 1) k_2 < k_1$. -/
@[expose] def gaussCompositeTarget (n d : ℕ) : Finset n.Partition :=
  (distinctPartSizesGe n 2).filter fun q ↦
    (3 ≤ q.numDistinctParts ∧ ∃ hq : 2 ≤ q.numDistinctParts,
      d * smallestMult q < penultimateMult q hq ∧ smallestMult q < largestMult q) ∨
    (q.numDistinctParts = 2 ∧ (d + 1) * smallestMult q < largestMult q)

theorem gaussCompositeTarget_def (n d : ℕ) :
    gaussCompositeTarget n d = (distinctPartSizesGe n 2).filter fun q ↦
      (3 ≤ q.numDistinctParts ∧ ∃ hq : 2 ≤ q.numDistinctParts,
        d * smallestMult q < penultimateMult q hq ∧ smallestMult q < largestMult q) ∨
      (q.numDistinctParts = 2 ∧ (d + 1) * smallestMult q < largestMult q) := rfl

@[simp, grind =]
theorem mem_gaussCompositeTarget {n d : ℕ} {q : n.Partition} :
    q ∈ gaussCompositeTarget n d ↔
      (3 ≤ q.numDistinctParts ∧ ∃ hq : 2 ≤ q.numDistinctParts,
        d * smallestMult q < penultimateMult q hq ∧ smallestMult q < largestMult q) ∨
      (q.numDistinctParts = 2 ∧ (d + 1) * smallestMult q < largestMult q) := by
  rw [gaussCompositeTarget_def, Finset.mem_filter, mem_distinctPartSizesGe]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rcases h with ⟨h3, _⟩ | ⟨h2, _⟩ <;> omega

/-- For partitions with `3 ≤ numDistinctParts`, membership in `gaussCompositeTarget n d` reduces
to the paper's multiplicity inequalities $d k_m < k_{m-1}$ and $k_m < k_1$. -/
theorem mem_gaussCompositeTarget_of_three_le {n d : ℕ} {q : n.Partition}
    (hq3 : 3 ≤ q.numDistinctParts) :
    q ∈ gaussCompositeTarget n d ↔
      d * smallestMult q < penultimateMult q (by omega) ∧ smallestMult q < largestMult q := by
  rw [mem_gaussCompositeTarget]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨hq3, ⟨by omega, h⟩⟩⟩
  rcases h with ⟨_, ⟨_, h1, h2⟩⟩ | ⟨h2, _⟩
  · exact ⟨h1, h2⟩
  · omega

/-- For partitions with `numDistinctParts = 2`, membership in `gaussCompositeTarget n d` reduces
to the merged multiplicity inequality $(d + 1) k_2 < k_1$. -/
theorem mem_gaussCompositeTarget_of_eq_two {n d : ℕ} {q : n.Partition}
    (hq2 : q.numDistinctParts = 2) :
    q ∈ gaussCompositeTarget n d ↔ (d + 1) * smallestMult q < largestMult q := by
  rw [mem_gaussCompositeTarget]
  refine ⟨fun h ↦ ?_, fun hm ↦ Or.inr ⟨hq2, hm⟩⟩
  rcases h with ⟨h3, _⟩ | ⟨_, hm⟩
  · omega
  · exact hm

/-- Every partition in `gaussCompositeTarget n d` belongs to `imageM0 n`. -/
theorem mem_imageM0_of_mem_gaussCompositeTarget {n d : ℕ} {q : n.Partition}
    (hq : q ∈ gaussCompositeTarget n d) : q ∈ imageM0 n := by
  rw [mem_imageM0]
  rcases mem_gaussCompositeTarget.mp hq with ⟨_, ⟨_, _, hlt⟩⟩ | ⟨_, hm⟩
  · exact hlt
  · have : smallestMult q ≤ (d + 1) * smallestMult q := by
      simpa using Nat.mul_le_mul_right (smallestMult q) (by omega : 1 ≤ d + 1)
    omega

/-- At `d = 0`, `gaussCompositeTarget n 0` coincides with `imageM0 n`. -/
theorem gaussCompositeTarget_zero_eq_imageM0 (n : ℕ) :
    gaussCompositeTarget n 0 = imageM0 n := by
  ext q
  refine ⟨mem_imageM0_of_mem_gaussCompositeTarget, fun hq ↦ ?_⟩
  have h2 := two_le_numDistinctParts_of_mem_imageM0 hq
  have hlt := mem_imageM0.mp hq
  rcases Nat.eq_or_lt_of_le h2 with heq | h3
  · rw [mem_gaussCompositeTarget_of_eq_two heq.symm]; simpa using hlt
  · rw [mem_gaussCompositeTarget_of_three_le h3]
    exact ⟨by simpa using penultimateMult_pos (by omega : 2 ≤ q.numDistinctParts), hlt⟩

/-- For any `r ∈ gaussIterTarget n d d`, applying $T_0$ lands in `gaussCompositeTarget n d`. -/
theorem triangleMap_mem_gaussCompositeTarget_of_mem_gaussIterTarget_self {n d : ℕ}
    {r : n.Partition} (hr : r ∈ gaussIterTarget n d d) :
    triangleMap r (two_le_numDistinctParts_of_mem_triangle0
      (by rw [gaussIterTarget_self] at hr; exact (Finset.mem_filter.mp hr).1)) ∈
      gaussCompositeTarget n d := by
  have hr' := hr
  rw [gaussIterTarget_self, Finset.mem_filter] at hr'
  obtain ⟨hr0, hmult⟩ := hr'
  have hr2 := two_le_numDistinctParts_of_mem_triangle0 hr0
  set q := triangleMap r hr2
  have hq_dim : q.numDistinctParts = r.numDistinctParts :=
    numDistinctParts_triangleMap_of_mem_triangle0 hr0 hr2
  obtain ⟨_, hlm, _, hsm⟩ := tri0_extremal hr0 hr2
  rcases Nat.eq_or_lt_of_le hr2 with heq | hr3
  · rw [mem_gaussCompositeTarget_of_eq_two (by omega)]
    rw [hsm, hlm, secondLargestMult_eq_smallestMult_of_numDistinctParts_eq_two heq.symm,
      Nat.add_mul, one_mul]
    omega
  · rw [mem_gaussCompositeTarget_of_three_le (by omega)]
    have hpen := penultimateMult_triangleMap_of_mem_triangle0_three_le hr0 hr3
    exact ⟨by rw [hsm, hpen]; exact hmult,
      by rw [hsm, hlm]; exact Nat.lt_add_of_pos_right (secondLargestMult_pos hr2)⟩

/-- Applying $T_0 \circ T_1^d$ to `p ∈ gaussCylinder n d` lands in `gaussCompositeTarget n d`. -/
theorem triangle0_stepTriangle1Iter_mem_gaussCompositeTarget {n d : ℕ} {p : n.Partition}
    (hp : p ∈ gaussCylinder n d) :
    triangleMap (stepTriangle1^[d] p)
      (two_le_numDistinctParts_of_mem_triangle0 (stepTriangle1Iter_mem_triangle0 hp)) ∈
      gaussCompositeTarget n d :=
  triangleMap_mem_gaussCompositeTarget_of_mem_gaussIterTarget_self
    (stepTriangle1Iter_mem_gaussIterTarget hp le_rfl)

/-- Totalized composite `stepTriangle0 (stepTriangle1^[d] p)` lands in
`gaussCompositeTarget n d` for `p ∈ gaussCylinder n d`. -/
theorem stepTriangle0_stepTriangle1Iter_mem_gaussCompositeTarget {n d : ℕ} {p : n.Partition}
    (hp : p ∈ gaussCylinder n d) :
    stepTriangle0 (stepTriangle1^[d] p) ∈ gaussCompositeTarget n d := by
  rw [stepTriangle0_of_mem (stepTriangle1Iter_mem_triangle0 hp)]
  exact triangle0_stepTriangle1Iter_mem_gaussCompositeTarget hp

/-- $T_0 \circ T_1^d$ preserves `numDistinctParts` on `gaussCylinder n d`. -/
theorem numDistinctParts_triangle0_stepTriangle1Iter {n d : ℕ} {p : n.Partition}
    (hp : p ∈ gaussCylinder n d) :
    (triangleMap (stepTriangle1^[d] p)
      (two_le_numDistinctParts_of_mem_triangle0
        (stepTriangle1Iter_mem_triangle0 hp))).numDistinctParts = p.numDistinctParts := by
  rw [numDistinctParts_triangleMap_of_mem_triangle0 (stepTriangle1Iter_mem_triangle0 hp),
    numDistinctParts_stepTriangle1Iter hp le_rfl]

/-- Explicit distinct parts of $T_0(T_1^d(p))$ for `p ∈ gaussCylinder n d`:
$(\lambda_2, \ldots, \lambda_m, \lambda_1 - \lambda_2 - d\lambda_m)$. -/
theorem partAt_triangle0_stepTriangle1Iter {n d : ℕ} {p : n.Partition}
    (hp : p ∈ gaussCylinder n d)
    (i : Fin (triangleMap (stepTriangle1^[d] p)
      (two_le_numDistinctParts_of_mem_triangle0
        (stepTriangle1Iter_mem_triangle0 hp))).numDistinctParts) :
    partAt (triangleMap (stepTriangle1^[d] p)
      (two_le_numDistinctParts_of_mem_triangle0 (stepTriangle1Iter_mem_triangle0 hp))) i =
      if h : i.1 + 1 < p.numDistinctParts then partAt p ⟨i.1 + 1, h⟩
      else p.largestPart - secondLargestPart p (two_le_numDistinctParts_of_mem_gaussCylinder hp) -
        d * p.smallestPart := by
  have hp0 := stepTriangle1Iter_mem_triangle0 hp
  have h2 := two_le_numDistinctParts_of_mem_triangle0 hp0
  have hdim := numDistinctParts_stepTriangle1Iter hp le_rfl
  rw [partAt_triangleMap_of_mem_triangle0 hp0 h2]
  by_cases h : i.1 + 1 < p.numDistinctParts
  · rw [dite_eq_left (by omega : i.1 + 1 < (stepTriangle1^[d] p).numDistinctParts),
      dite_eq_left h, partAt_stepTriangle1Iter hp le_rfl]
    simp
  · obtain ⟨hlp, _, _, _⟩ := stepTriangle1Iter_extremal hp le_rfl
    rw [dite_eq_right (by omega : ¬ i.1 + 1 < (stepTriangle1^[d] p).numDistinctParts),
      dite_eq_right h, hlp, secondLargestPart_stepTriangle1Iter hp le_rfl h2]
    omega

/-- Explicit multiplicities of $T_0(T_1^d(p))$ for `p ∈ gaussCylinder n d` when
`3 ≤ p.numDistinctParts`: $[k_1 + k_2, k_3, \ldots, k_{m-1}, d k_1 + k_m, k_1]$. -/
theorem multAt_triangle0_stepTriangle1Iter_three_le {n d : ℕ} {p : n.Partition}
    (hp : p ∈ gaussCylinder n d) (hp3 : 3 ≤ p.numDistinctParts)
    (i : Fin (triangleMap (stepTriangle1^[d] p)
      (two_le_numDistinctParts_of_mem_triangle0
        (stepTriangle1Iter_mem_triangle0 hp))).numDistinctParts) :
    multAt (triangleMap (stepTriangle1^[d] p)
      (two_le_numDistinctParts_of_mem_triangle0 (stepTriangle1Iter_mem_triangle0 hp))) i =
      if i.1 = 0 then largestMult p + secondLargestMult p (by omega)
      else if h : i.1 + 2 < p.numDistinctParts then multAt p ⟨i.1 + 1, by omega⟩
      else if i.1 + 1 < p.numDistinctParts then d * largestMult p + smallestMult p
      else largestMult p := by
  have hp0 := stepTriangle1Iter_mem_triangle0 hp
  have h2 := two_le_numDistinctParts_of_mem_triangle0 hp0
  have hdim := numDistinctParts_stepTriangle1Iter hp le_rfl
  obtain ⟨_, hlm, _, _⟩ := stepTriangle1Iter_extremal hp le_rfl
  rw [multAt_triangleMap_of_mem_triangle0 hp0 h2]
  by_cases hi0 : i.1 = 0
  · rw [dite_eq_left (by omega : i.1 + 1 < (stepTriangle1^[d] p).numDistinctParts),
      ite_eq_left hi0, ite_eq_left hi0, hlm]
    congr 1
    rw [secondLargestMult_def, multAt_stepTriangle1Iter hp le_rfl]
    simp [secondLargestMult_def, show 1 + 1 < p.numDistinctParts by omega]
  · rw [ite_eq_right hi0]
    by_cases hlt1 : i.1 + 1 < p.numDistinctParts
    · rw [dite_eq_left (by omega : i.1 + 1 < (stepTriangle1^[d] p).numDistinctParts),
        ite_eq_right hi0, multAt_stepTriangle1Iter hp le_rfl]
      by_cases hlt2 : i.1 + 2 < p.numDistinctParts
      · rw [dite_eq_left hlt2, ite_eq_left (show i.1 + 1 + 1 < p.numDistinctParts by omega)]; rfl
      · rw [dite_eq_right hlt2, ite_eq_left hlt1,
          ite_eq_right (show ¬ i.1 + 1 + 1 < p.numDistinctParts by omega)]
    · rw [dite_eq_right (by omega : ¬ i.1 + 1 < (stepTriangle1^[d] p).numDistinctParts),
        dite_eq_right (by omega : ¬ i.1 + 2 < p.numDistinctParts), ite_eq_right hlt1, hlm]

/-- On `gaussCompositeTarget n d`, `triangleInv0` lands in `gaussIterTarget n d d`. -/
theorem triangleInv0_mem_gaussIterTarget_self {n d : ℕ} {q : n.Partition}
    (hq : q ∈ gaussCompositeTarget n d) :
    triangleInv0 q (mem_imageM0_of_mem_gaussCompositeTarget hq) ∈ gaussIterTarget n d d := by
  have hq0 := mem_imageM0_of_mem_gaussCompositeTarget hq
  rw [gaussIterTarget_self, Finset.mem_filter]
  refine ⟨triangleInv0_mem_triangle0 hq0, ?_⟩
  obtain ⟨_, hlm, _, hsm⟩ := inv0_extremal hq0
  rw [hlm, hsm]
  rcases mem_gaussCompositeTarget.mp hq with ⟨hq3, ⟨_, hpen, _⟩⟩ | ⟨hq2, hm⟩
  · rwa [ite_eq_left hq3]
  · rw [ite_eq_right (by omega : ¬ 3 ≤ q.numDistinctParts)]
    rw [Nat.add_mul, one_mul] at hm; omega

/-- Explicit inverse $(T_1^{-1})^d \circ T_0^{-1}$ from `gaussCompositeTarget n d` to
`gaussCylinder n d`. -/
@[expose]
def gaussCompositeInv {n : ℕ} (d : ℕ) (q : n.Partition) (hq : q ∈ gaussCompositeTarget n d) :
    n.Partition :=
  stepTriangle1Inv^[d] (triangleInv0 q (mem_imageM0_of_mem_gaussCompositeTarget hq))

theorem gaussCompositeInv_def {n : ℕ} (d : ℕ) (q : n.Partition)
    (hq : q ∈ gaussCompositeTarget n d) :
    gaussCompositeInv d q hq =
      stepTriangle1Inv^[d] (triangleInv0 q (mem_imageM0_of_mem_gaussCompositeTarget hq)) := rfl

/-- `gaussCompositeInv` maps `gaussCompositeTarget n d` into `gaussCylinder n d`. -/
theorem gaussCompositeInv_mem_gaussCylinder {n d : ℕ} {q : n.Partition}
    (hq : q ∈ gaussCompositeTarget n d) :
    gaussCompositeInv d q hq ∈ gaussCylinder n d :=
  stepTriangle1Inv_iter_mem_gaussCylinder (triangleInv0_mem_gaussIterTarget_self hq) le_rfl

/-- Left inverse identity `gaussCompositeInv d (T₀ (T₁^d p)) _ = p` on `gaussCylinder n d`. -/
theorem gaussCompositeInv_triangleMap_stepTriangle1Iter {n d : ℕ} {p : n.Partition}
    (hp : p ∈ gaussCylinder n d) :
    gaussCompositeInv d
      (triangleMap (stepTriangle1^[d] p)
        (two_le_numDistinctParts_of_mem_triangle0 (stepTriangle1Iter_mem_triangle0 hp)))
      (triangle0_stepTriangle1Iter_mem_gaussCompositeTarget hp) = p := by
  rw [gaussCompositeInv_def, triangleInv0_triangleMap (stepTriangle1Iter_mem_triangle0 hp),
    stepTriangle1Inv_iter_stepTriangle1_iter hp le_rfl]

/-- Right inverse identity `T₀ (T₁^d (gaussCompositeInv d q hq)) = q` on
`gaussCompositeTarget n d`. -/
theorem triangleMap_stepTriangle1Iter_gaussCompositeInv {n d : ℕ} {q : n.Partition}
    (hq : q ∈ gaussCompositeTarget n d) :
    triangleMap (stepTriangle1^[d] (gaussCompositeInv d q hq))
      (two_le_numDistinctParts_of_mem_triangle0
        (stepTriangle1Iter_mem_triangle0 (gaussCompositeInv_mem_gaussCylinder hq))) = q := by
  have hiter : stepTriangle1^[d] (gaussCompositeInv d q hq) =
      triangleInv0 q (mem_imageM0_of_mem_gaussCompositeTarget hq) :=
    stepTriangle1_iter_stepTriangle1Inv_iter (triangleInv0_mem_gaussIterTarget_self hq) le_rfl
  rw [← stepTriangle0_of_mem
    (stepTriangle1Iter_mem_triangle0 (gaussCompositeInv_mem_gaussCylinder hq)), hiter,
    stepTriangle0_of_mem (triangleInv0_mem_triangle0 _), triangleMap_triangleInv0]

/-- Repaired composite bijection $T_0 \circ T_1^d : \triangle_d^G(n) \simeq
\text{gaussCompositeTarget}(n, d)$. -/
@[expose] def gaussCompositeEquiv (n d : ℕ) :
    ↥(gaussCylinder n d) ≃ ↥(gaussCompositeTarget n d) where
  toFun p := ⟨triangleMap (stepTriangle1^[d] p.1)
    (two_le_numDistinctParts_of_mem_triangle0 (stepTriangle1Iter_mem_triangle0 p.2)),
    triangle0_stepTriangle1Iter_mem_gaussCompositeTarget p.2⟩
  invFun q := ⟨gaussCompositeInv d q.1 q.2, gaussCompositeInv_mem_gaussCylinder q.2⟩
  left_inv p := Subtype.ext (gaussCompositeInv_triangleMap_stepTriangle1Iter p.2)
  right_inv q := Subtype.ext (triangleMap_stepTriangle1Iter_gaussCompositeInv q.2)

@[simp]
theorem gaussCompositeEquiv_apply (n d : ℕ) (p : ↥(gaussCylinder n d)) :
    gaussCompositeEquiv n d p = ⟨triangleMap (stepTriangle1^[d] p.1)
      (two_le_numDistinctParts_of_mem_triangle0 (stepTriangle1Iter_mem_triangle0 p.2)),
      triangle0_stepTriangle1Iter_mem_gaussCompositeTarget p.2⟩ := rfl

@[simp]
theorem gaussCompositeEquiv_symm_apply (n d : ℕ) (q : ↥(gaussCompositeTarget n d)) :
    (gaussCompositeEquiv n d).symm q =
      ⟨gaussCompositeInv d q.1 q.2, gaussCompositeInv_mem_gaussCylinder q.2⟩ := rfl

/-- Finset image identity for the totalized composite `stepTriangle0 ∘ stepTriangle1^[d]` on
`gaussCylinder n d`. -/
theorem image_stepTriangle0_stepTriangle1_gaussCylinder (n d : ℕ) :
    (gaussCylinder n d).image (fun p ↦ stepTriangle0 (stepTriangle1^[d] p)) =
      gaussCompositeTarget n d := by
  ext q
  simp only [Finset.mem_image]
  refine ⟨fun ⟨p, hp, hEq⟩ ↦ hEq ▸ stepTriangle0_stepTriangle1Iter_mem_gaussCompositeTarget hp,
    fun hq ↦ ⟨gaussCompositeInv d q hq, gaussCompositeInv_mem_gaussCylinder hq, ?_⟩⟩
  rw [stepTriangle0_of_mem
    (stepTriangle1Iter_mem_triangle0 (gaussCompositeInv_mem_gaussCylinder hq))]
  exact triangleMap_stepTriangle1Iter_gaussCompositeInv hq

/-- Subset image identity `triangle0Image (gaussIterTarget n d d) = gaussCompositeTarget n d`. -/
theorem triangle0Image_gaussIterTarget_self (n d : ℕ) :
    triangle0Image (gaussIterTarget n d d) = gaussCompositeTarget n d := by
  ext q
  rw [mem_triangle0Image_iff_inv]
  exact ⟨fun ⟨_, hinv⟩ ↦ by
      have h := triangleMap_mem_gaussCompositeTarget_of_mem_gaussIterTarget_self hinv
      rwa [triangleMap_triangleInv0] at h,
    fun hq ↦ ⟨mem_imageM0_of_mem_gaussCompositeTarget hq,
      triangleInv0_mem_gaussIterTarget_self hq⟩⟩

/-- Subset image identity `triangle0Image (triangle1Image^[d] (gaussCylinder n d)) =
gaussCompositeTarget n d`. -/
theorem triangle0Image_triangle1Image_iter_gaussCylinder (n d : ℕ) :
    triangle0Image (triangle1Image^[d] (gaussCylinder n d)) = gaussCompositeTarget n d := by
  rw [triangle1Image_iter_gaussCylinder n d d le_rfl, triangle0Image_gaussIterTarget_self]

/-- Cardinality identity `|(gaussCylinder n d)| = |(gaussCompositeTarget n d)|`. -/
theorem card_gaussCylinder_eq_gaussCompositeTarget (n d : ℕ) :
    (gaussCylinder n d).card = (gaussCompositeTarget n d).card := by
  rw [← Fintype.card_coe (gaussCylinder n d), ← Fintype.card_coe (gaussCompositeTarget n d)]
  exact Fintype.card_congr (gaussCompositeEquiv n d)

/-- Gauss cylinder partition identities: for every `n`, `d`, and `r ≤ d`, `n` has equally many
partitions in $\triangle_d^G(n)$, in $T_1^r(\triangle_d^G(n)) = \triangle_{d-r}^G(n) \cap
\{r k_1 < k_m\}$, and in $T_0(T_1^d(\triangle_d^G(n))) = \text{gaussCompositeTarget}(n, d)$. -/
theorem card_gaussCylinder_identities (n d r : ℕ) (hr : r ≤ d) :
    (gaussCylinder n d).card = (gaussIterTarget n d r).card ∧
      (gaussCylinder n d).card = (gaussCompositeTarget n d).card :=
  ⟨card_gaussCylinder_eq_gaussIterTarget n d r hr,
    card_gaussCylinder_eq_gaussCompositeTarget n d⟩

/-! ### Source Erratum Counterexample and Concrete Non-Vacuity Witness -/

/-- The Gauss cylinder `gaussCylinder 5 1` is empty. -/
theorem gaussCylinder_five_one_eq_empty : gaussCylinder 5 1 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨hp2, hlo, hhi⟩ := mem_gaussCylinder.mp hp
  have hlm : p.largestPart ≤ largestMult p * p.largestPart :=
    Nat.le_mul_of_pos_left _ (largestMult_pos (by omega) p)
  have hsm : secondLargestPart p hp2 ≤ secondLargestMult p hp2 * secondLargestPart p hp2 :=
    Nat.le_mul_of_pos_left _ (secondLargestMult_pos hp2)
  have hsp : 1 ≤ p.smallestPart := smallestPart_pos (by omega) p
  rcases Nat.eq_or_lt_of_le hp2 with heq | hp3
  · have hsec := secondLargestPart_eq_smallestPart_of_numDistinctParts_eq_two heq.symm
    have hsum := congrArg Multiset.sum (parts_split_zero_one hp2)
    rw [p.parts_sum, Multiset.sum_add, Multiset.sum_add, Multiset.sum_replicate,
      Multiset.sum_replicate, smul_eq_mul, smul_eq_mul] at hsum
    omega
  · have hsum := congrArg Multiset.sum (parts_split_zero_one_last hp3)
    rw [p.parts_sum, Multiset.sum_add, Multiset.sum_add, Multiset.sum_add, Multiset.sum_replicate,
      Multiset.sum_replicate, Multiset.sum_replicate, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      at hsum
    have hsec_eq : secondLargestMult p (by omega) * secondLargestPart p (by omega) =
        secondLargestMult p hp2 * secondLargestPart p hp2 := rfl
    rw [hsec_eq] at hsum
    have hsm_m : p.smallestPart ≤ smallestMult p * p.smallestPart :=
      Nat.le_mul_of_pos_left _ (smallestMult_pos (by omega) p)
    have hlt_sec : p.smallestPart < secondLargestPart p hp2 := by
      rw [← partAt_last_eq_smallestPart p (by omega), secondLargestPart_def]
      exact strictAnti_partAt p (by change 1 < p.numDistinctParts - 1; omega)
    omega

/-- Source erratum witness at `n = 5`, `d = 1`, `dim = 2`: the partition `q = (2, 1) × [2, 1]`
satisfies the un-repaired inequalities `1 * k_m < k_{m-1}` and `k_m < k₁`, yet `T₀⁻¹(q) =
(3, 2) × [1, 1]` fails `k₁ < k_m` (`∉ imageM1 5`) and `gaussCylinder 5 1 = ∅`. -/
theorem gaussComposite_dim_two_erratum_witness :
    ∃ (q : (5 : ℕ).Partition) (hq : 2 ≤ q.numDistinctParts) (hq0 : q ∈ imageM0 5),
      q.parts = Multiset.replicate 2 2 + Multiset.replicate 1 1 ∧
        q.numDistinctParts = 2 ∧
        1 * smallestMult q < penultimateMult q hq ∧
        smallestMult q < largestMult q ∧
        triangleInv0 q hq0 ∉ imageM1 5 ∧
        q ∉ gaussCompositeTarget 5 1 ∧
        (gaussCylinder 5 1).card ≠
          ((distinctPartSizesGe 5 2).filter fun r ↦
            ∃ hr : 2 ≤ r.numDistinctParts,
              1 * smallestMult r < penultimateMult r hr ∧ smallestMult r < largestMult r).card := by
  let pv : Fin 2 → ℕ := ![2, 1]
  let mv : Fin 2 → ℕ := ![2, 1]
  have hA : StrictAnti pv := by decide
  have hmP : ∀ i, 0 < mv i := by decide
  let q : (5 : ℕ).Partition := ofPartMult pv mv hA (by decide) hmP (by decide)
  have hdim : q.numDistinctParts = 2 := numDistinctParts_ofPartMult pv mv hA (by decide) hmP _
  have hq : 2 ≤ q.numDistinctParts := hdim.ge
  have hlm : largestMult q = 2 := largestMult_eq_of_parts_sum pv mv (by omega) hA hmP rfl
  have hsm : smallestMult q = 1 := smallestMult_eq_of_parts_sum pv mv (by omega) hA hmP rfl
  have hpen : penultimateMult q hq = 2 := by
    rw [penultimateMult_eq_largestMult_of_numDistinctParts_eq_two hdim, hlm]
  have hq0 : q ∈ imageM0 5 := by rw [mem_imageM0, hsm, hlm]; omega
  refine ⟨q, hq, hq0, by rw [parts_ofPartMult, Fin.sum_univ_two]; rfl, hdim,
    by rw [hsm, hpen]; omega, by rw [hsm, hlm]; omega, ?_,
    by rw [mem_gaussCompositeTarget_of_eq_two hdim, hsm, hlm]; omega, ?_⟩
  · rw [mem_imageM1]
    obtain ⟨_, hlm', _, hsm'⟩ := inv0_extremal hq0
    rw [hlm', hsm', ite_eq_right (by omega : ¬ 3 ≤ q.numDistinctParts), hlm, hsm]; omega
  · rw [gaussCylinder_five_one_eq_empty, Finset.card_empty]
    exact (Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨mem_distinctPartSizesGe.mpr hq,
      ⟨hq, by rw [hsm, hpen]; omega, by rw [hsm, hlm]; omega⟩⟩⟩).ne

/-- Concrete non-vacuity witness for `d = 1` in dimension `3`: `(6, 3, 2) × [1, 1, 1]` lies in
`gaussCylinder 11 1`, maps under `stepTriangle1` to
`(4, 3, 2) × [1, 1, 2] ∈ gaussIterTarget 11 1 1`, and maps under
`stepTriangle0 ∘ stepTriangle1` to `(3, 2, 1) × [2, 2, 1] ∈ gaussCompositeTarget 11 1`. -/
theorem gaussCylinder_eleven_one_witness :
    ∃ p : (11 : ℕ).Partition,
      p.parts = Multiset.replicate 1 6 + Multiset.replicate 1 3 + Multiset.replicate 1 2 ∧
        p ∈ gaussCylinder 11 1 ∧
        (stepTriangle1 p).parts =
          Multiset.replicate 1 4 + Multiset.replicate 1 3 + Multiset.replicate 2 2 ∧
        stepTriangle1 p ∈ gaussIterTarget 11 1 1 ∧
        (stepTriangle0 (stepTriangle1 p)).parts =
          Multiset.replicate 2 3 + Multiset.replicate 2 2 + Multiset.replicate 1 1 ∧
        stepTriangle0 (stepTriangle1 p) ∈ gaussCompositeTarget 11 1 := by
  let pv : Fin 3 → ℕ := ![6, 3, 2]
  let mv : Fin 3 → ℕ := ![1, 1, 1]
  let pv1 : Fin 3 → ℕ := ![4, 3, 2]
  let mv1 : Fin 3 → ℕ := ![1, 1, 2]
  have hA : StrictAnti pv := by decide
  have hA1 : StrictAnti pv1 := by decide
  have hmP : ∀ i, 0 < mv i := by decide
  have hmP1 : ∀ i, 0 < mv1 i := by decide
  let p : (11 : ℕ).Partition := ofPartMult pv mv hA (by decide) hmP (by decide)
  let q1 : (11 : ℕ).Partition := ofPartMult pv1 mv1 hA1 (by decide) hmP1 (by decide)
  have hdim : p.numDistinctParts = 3 := numDistinctParts_ofPartMult pv mv hA (by decide) hmP _
  have hp2 : 2 ≤ p.numDistinctParts := by omega
  have hlp : p.largestPart = 6 := largestPart_eq_of_parts_sum pv mv (by omega) hA hmP rfl
  have hsp : p.smallestPart = 2 := smallestPart_eq_of_parts_sum pv mv (by omega) hA hmP rfl
  have hlm : largestMult p = 1 := largestMult_eq_of_parts_sum pv mv (by omega) hA hmP rfl
  have hsec : secondLargestPart p hp2 = 3 :=
    secondLargestPart_eq_of_parts_sum pv mv (by omega) hA hmP rfl
  have hp_parts : p.parts =
      Multiset.replicate 1 6 + Multiset.replicate 1 3 + Multiset.replicate 1 2 := by
    rw [parts_ofPartMult, Fin.sum_univ_three]; rfl
  have hpG : p ∈ gaussCylinder 11 1 :=
    mem_gaussCylinder.mpr ⟨hp2, by rw [hsec, hsp, hlp]; omega, by rw [hsec, hsp, hlp]; omega⟩
  have hp1 : p ∈ triangle1 11 := gaussCylinder_subset_triangle1 11 1 le_rfl hpG
  have hstep1_parts : (stepTriangle1 p).parts =
      Multiset.replicate 1 4 + Multiset.replicate 1 3 + Multiset.replicate 2 2 := by
    rw [stepTriangle1_of_mem hp1, parts_triangleMap, triangleParts_of_gt (mem_triangle1.mp hp1).2,
      hp_parts, hlm, hlp, hsp, show (6 : ℕ) - 2 = 4 by rfl, add_assoc (Multiset.replicate 1 6),
      add_tsub_cancel_left, show Multiset.replicate 2 2 =
        Multiset.replicate 1 2 + Multiset.replicate 1 2 from Multiset.replicate_add 1 1 2]
    ac_rfl
  have hq1_parts : q1.parts =
      Multiset.replicate 1 4 + Multiset.replicate 1 3 + Multiset.replicate 2 2 := by
    rw [parts_ofPartMult, Fin.sum_univ_three]; rfl
  have hstep1_eq : stepTriangle1 p = q1 := Nat.Partition.ext (hstep1_parts.trans hq1_parts.symm)
  have hq1_2 : 2 ≤ q1.numDistinctParts := by rw [numDistinctParts_ofPartMult]; omega
  have hq1_lp : q1.largestPart = 4 := largestPart_eq_of_parts_sum pv1 mv1 (by omega) hA1 hmP1 rfl
  have hq1_sp : q1.smallestPart = 2 := smallestPart_eq_of_parts_sum pv1 mv1 (by omega) hA1 hmP1 rfl
  have hq1_lm : largestMult q1 = 1 := largestMult_eq_of_parts_sum pv1 mv1 (by omega) hA1 hmP1 rfl
  have hq1_sec : secondLargestPart q1 hq1_2 = 3 :=
    secondLargestPart_eq_of_parts_sum pv1 mv1 (by omega) hA1 hmP1 rfl
  have hq1_tri0 : q1 ∈ triangle0 11 :=
    mem_triangle0.mpr ⟨hq1_2, by rw [hq1_lp, hq1_sec, hq1_sp]; omega⟩
  refine ⟨p, hp_parts, hpG, hstep1_parts, ?_, ?_, ?_⟩
  · simpa only [Function.iterate_one] using
      stepTriangle1Iter_mem_gaussIterTarget (r := 1) hpG le_rfl
  · have hle0 : q1.largestPart ≤
        secondLargestPart q1 (two_le_numDistinctParts_of_mem_triangle0 hq1_tri0) +
          q1.smallestPart := (mem_triangle0.mp hq1_tri0).2.le
    have hsec0 : secondLargestPart q1 (two_le_numDistinctParts_of_mem_triangle0 hq1_tri0) = 3 :=
      hq1_sec
    rw [hstep1_eq, stepTriangle0_of_mem hq1_tri0, parts_triangleMap,
      triangleParts_of_le hle0, hsec0, hq1_parts, hq1_lm, hq1_lp,
      show (4 : ℕ) - 3 = 1 by rfl, add_assoc (Multiset.replicate 1 4), add_tsub_cancel_left,
      show Multiset.replicate 2 3 =
        Multiset.replicate 1 3 + Multiset.replicate 1 3 from Multiset.replicate_add 1 1 3]
    ac_rfl
  · simpa only [Function.iterate_one] using
      stepTriangle0_stepTriangle1Iter_mem_gaussCompositeTarget (d := 1) hpG

end Papers.arxiv_2212_02369
