module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Heuberger, Sarah J. Selkirk,
   Stephan Wagner, "Enumeration of Generalized Dyck Paths Based on the Height of Down-Steps
   Modulo $k$", arXiv:2204.14023 (v1), https://arxiv.org/abs/2204.14023, DOI:
   https://doi.org/10.37236/11218. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Papers.arxiv_2204_14023.Symmetry

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import TauCeti.Combinatorics.Enumerative.DyckWord

/-!
# Weak Right-to-Left Minima Decomposition and Generating Series Functional Equations

This module formalizes the weak right-to-left minima / first-return segment decomposition of
generalized $k_t$-Dyck paths and derives the multivariate generating function equations from
`arXiv:2204.14023v1` under standard Lean axioms. Cutting a $k_t$-Dyck path at the first return to
the $x$-axis following its leftmost minimum-height down-step endpoint yields bijective
decompositions at $t = 0$ and $1 \le t < k$ into vertically shifted $k_{k-1}$-Dyck paths and
shorter $k_t$-Dyck suffixes. Combining these bijections with the full $S_k$-symmetry of
$k_{k-1}$-Dyck down-step height residue statistics yields the functional equations for $F_t$ and
$F_{k-1}$ together with their Lagrange-inversion substitution forms.

## Main declarations

- `Papers.arxiv_2204_14023.IsWeakRightToLeftMin`,
  `Papers.arxiv_2204_14023.firstReturnAfter`,
  `Papers.arxiv_2204_14023.archSegment`: weak right-to-left minima, first returns to the
  $x$-axis, and arch segments of shape $U^j \, q \, D \, U^{k - j}$.
- `Papers.arxiv_2204_14023.cycShiftPerm`,
  `Papers.arxiv_2204_14023.decompZeroEquiv`,
  `Papers.arxiv_2204_14023.decompStepEquiv`: cyclic residue shift and bijective path
  decompositions at $t = 0$ and $1 \le t < k$ with exact `downStepCountMod` transformation laws.
- `Papers.arxiv_2204_14023.pathWeightMonomial`,
  `Papers.arxiv_2204_14023.genSeries`: multivariate generating series
  $F_t(z, x_1, \ldots, x_k) \in (R[x_1, \ldots, x_k])\llbracket z \rrbracket$ and coefficient API.
- `Papers.arxiv_2204_14023.one_sub_mul_genSeries_zero`,
  `Papers.arxiv_2204_14023.one_sub_mul_genSeries_step`,
  `Papers.arxiv_2204_14023.genSeries_mul_prod_eq_one`,
  `Papers.arxiv_2204_14023.genSeries_pred_mul_prod_eq_one`: recurrence relations and product
  functional equations for $F_t$ and $F_{k-1}$ (plus explicit inverse-product forms).
- `Papers.arxiv_2204_14023.geomFactor`,
  `Papers.arxiv_2204_14023.lagrangeKernel`,
  `Papers.arxiv_2204_14023.upperKernel`,
  `Papers.arxiv_2204_14023.X_mul_genSeries_pred_eq`,
  `Papers.arxiv_2204_14023.genSeries_eq_subst_upperKernel`: formal power series substitution
  identities $z F_{k-1} = z \Phi(z F_{k-1})$ and $F_t = g_t(z F_{k-1})$.

## Source correspondence

- `modk.tex` (lines 350–485, ):
  `IsWeakRightToLeftMin`, `firstReturnAfter`, `archSegment`, `decompZeroEquiv`, `decompStepEquiv`.
- `modk.tex` (lines 487–516, ):
  `genSeries`, `genSeries_pred_mul_prod_eq_one`, `genSeries_pred_eq_prod_invOfUnit`,
  `lagrangeKernel`, `X_mul_genSeries_pred_eq`.
- `modk.tex` (lines 550–569, ):
  `one_sub_mul_genSeries_zero`, `one_sub_mul_genSeries_step`, `genSeries_mul_prod_eq_one`,
  `genSeries_eq_prod_invOfUnit`, `upperKernel`, `genSeries_eq_subst_upperKernel`.

## Formalization Notes

None.
-/

public section

open scoped Finset PowerSeries

namespace Papers.arxiv_2204_14023

/-! ### Weak right-to-left minima and first returns to the $x$-axis -/

/-- Vertex `m` (`1`-indexed along step endpoints) is a weak right-to-left minimum of a $k_t$-Dyck
path `p` if `m = i + 1` is the endpoint of a down-step `(1, -k)` whose height is weakly below the
height of every vertex to its right. -/
def IsWeakRightToLeftMin {k t n : ℕ} (p : GenDyckPath k t n) (m : ℕ) : Prop :=
  ∃ (i : ℕ) (hi : i < (k + 1) * n),
    m = i + 1 ∧ p.step ⟨i, hi⟩ = .D ∧
      ∀ m', m ≤ m' → m' ≤ (k + 1) * n → p.height m ≤ p.height m'

@[simp, grind =]
theorem isWeakRightToLeftMin_iff {k t n : ℕ} {p : GenDyckPath k t n} {m : ℕ} :
    IsWeakRightToLeftMin p m ↔
      ∃ (i : ℕ) (hi : i < (k + 1) * n),
        m = i + 1 ∧ p.step ⟨i, hi⟩ = .D ∧
          ∀ m', m ≤ m' → m' ≤ (k + 1) * n → p.height m ≤ p.height m' := by rfl

theorem IsWeakRightToLeftMin.pos {k t n : ℕ} {p : GenDyckPath k t n} {m : ℕ}
    (hm : IsWeakRightToLeftMin p m) : 1 ≤ m := by
  obtain ⟨_, _, rfl, _, _⟩ := hm; omega

theorem IsWeakRightToLeftMin.le_length {k t n : ℕ} {p : GenDyckPath k t n} {m : ℕ}
    (hm : IsWeakRightToLeftMin p m) : m ≤ (k + 1) * n := by
  obtain ⟨_, hi, rfl, _, _⟩ := hm; omega

/-- Every weak right-to-left minimum of a $k_t$-Dyck path has height in `[-t, 0]`. -/
theorem IsWeakRightToLeftMin.height_bounds {k t n : ℕ} {p : GenDyckPath k t n} {m : ℕ}
    (hm : IsWeakRightToLeftMin p m) : -(t : ℤ) ≤ p.height m ∧ p.height m ≤ 0 := by
  refine ⟨p.neg_t_le_height m, ?_⟩
  obtain ⟨_, _, rfl, _, hmin⟩ := hm
  simpa [p.height_final] using hmin ((k + 1) * n) (by omega) le_rfl

/-- Every $k_t$-Dyck path returns to height `0` at or after any index `m`. -/
theorem exists_height_eq_zero_after {k t n : ℕ} (p : GenDyckPath k t n) (m : ℕ) :
    ∃ r : ℕ, m ≤ r ∧ p.height r = 0 :=
  ⟨max m ((k + 1) * n), le_max_left _ _, p.height_eq_zero_of_le (le_max_right _ _)⟩

/-- The first return of `p` to the $x$-axis (`y = 0`) at or after vertex `m`. -/
def firstReturnAfter {k t n : ℕ} (p : GenDyckPath k t n) (m : ℕ) : ℕ :=
  Nat.find (exists_height_eq_zero_after p m)

theorem le_firstReturnAfter {k t n : ℕ} (p : GenDyckPath k t n) (m : ℕ) :
    m ≤ firstReturnAfter p m := (Nat.find_spec (exists_height_eq_zero_after p m)).1

@[simp, grind =]
theorem height_firstReturnAfter {k t n : ℕ} (p : GenDyckPath k t n) (m : ℕ) :
    p.height (firstReturnAfter p m) = 0 := (Nat.find_spec (exists_height_eq_zero_after p m)).2

theorem firstReturnAfter_le_of_height_eq_zero {k t n : ℕ} (p : GenDyckPath k t n) {m r : ℕ}
    (hmr : m ≤ r) (hr : p.height r = 0) : firstReturnAfter p m ≤ r :=
  Nat.find_min' (exists_height_eq_zero_after p m) ⟨hmr, hr⟩

theorem firstReturnAfter_le {k t n : ℕ} (p : GenDyckPath k t n) {m : ℕ} (hm : m ≤ (k + 1) * n) :
    firstReturnAfter p m ≤ (k + 1) * n := firstReturnAfter_le_of_height_eq_zero p hm p.height_final

theorem height_ne_zero_of_lt_firstReturnAfter {k t n : ℕ} (p : GenDyckPath k t n) {m r : ℕ}
    (hmr : m ≤ r) (hlt : r < firstReturnAfter p m) : p.height r ≠ 0 :=
  fun hr0 ↦ absurd (firstReturnAfter_le_of_height_eq_zero p hmr hr0) (not_le.mpr hlt)

@[simp]
theorem firstReturnAfter_eq_self_of_height_eq_zero {k t n : ℕ} (p : GenDyckPath k t n) {m : ℕ}
    (hm : p.height m = 0) : firstReturnAfter p m = m :=
  le_antisymm (firstReturnAfter_le_of_height_eq_zero p le_rfl hm) (le_firstReturnAfter p m)

private lemma height_add_le {k t n : ℕ} (p : GenDyckPath k t n) (m d : ℕ)
    (hmd : m + d ≤ (k + 1) * n) : p.height (m + d) ≤ p.height m + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := p.height_succ ⟨m + d, by omega⟩; dsimp only at hstep
    have hd : GenDyckPath.stepDisplacement k (p.step ⟨m + d, by omega⟩) ≤ 1 := by
      cases p.step ⟨m + d, by omega⟩ <;> simp
    have hadd : m + (d + 1) = m + d + 1 := by omega
    rw [hadd, hstep]; have := ih (by omega); omega

/-- After any weak right-to-left minimum `m` of a $k_t$-Dyck path (`t ≤ k`), the next
`(-p.height m).toNat` steps are all `.U` and climb straight to `firstReturnAfter p m`. -/
theorem IsWeakRightToLeftMin.up_steps_to_firstReturn {k t n : ℕ} (ht : t ≤ k)
    {p : GenDyckPath k t n} {m : ℕ} (hm : IsWeakRightToLeftMin p m) :
    m + (-p.height m).toNat ≤ (k + 1) * n ∧
      (∀ (r : ℕ), r < (-p.height m).toNat → (hlt : m + r < (k + 1) * n) →
        p.step ⟨m + r, hlt⟩ = .U ∧ p.height (m + r) = p.height m + r) ∧
      firstReturnAfter p m = m + (-p.height m).toNat := by
  have hb := hm.height_bounds; have hm_le := hm.le_length
  set s := (-p.height m).toNat
  have hs_eq : p.height m = -(s : ℤ) := by omega
  have hms_le : m + s ≤ (k + 1) * n := by
    by_contra hgt
    have hle := height_add_le p m ((k + 1) * n - m) (by omega)
    rw [Nat.add_sub_of_le hm_le, p.height_final, hs_eq] at hle; omega
  obtain ⟨_, _, _, _, hmin⟩ := hm
  have hclimb : ∀ r ≤ s, p.height (m + r) = -(s : ℤ) + r ∧
      ∀ r' < r, ∃ hlt : m + r' < (k + 1) * n, p.step ⟨m + r', hlt⟩ = .U := by
    intro r hr
    induction r with
    | zero => simp [hs_eq]
    | succ r ih =>
      obtain ⟨hhr, hprev⟩ := ih (by omega)
      have hlt : m + r < (k + 1) * n := by omega
      have hstep_U : p.step ⟨m + r, hlt⟩ = .U := by
        rcases hs : p.step ⟨m + r, hlt⟩ with _ | _
        · rfl
        · have hnext := p.height_succ ⟨m + r, hlt⟩; dsimp only at hnext
          rw [hs, GenDyckPath.stepDisplacement_D, hhr] at hnext
          have := hmin (m + r + 1) (by omega) (by omega); rw [hs_eq] at this; omega
      have hnext := p.height_succ ⟨m + r, hlt⟩; dsimp only at hnext
      rw [hstep_U, GenDyckPath.stepDisplacement_U, hhr] at hnext
      have hassoc : m + (r + 1) = (m + r) + 1 := by omega
      refine ⟨by rw [hassoc, hnext]; omega, fun r' hr' ↦ ?_⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hr') with rfl | hlt'
      · exact ⟨hlt, hstep_U⟩
      · exact hprev r' hlt'
  obtain ⟨_, hsteps⟩ := hclimb s le_rfl
  refine ⟨hms_le, fun r hr _ ↦ ⟨(hsteps r hr).2, by rw [(hclimb r (le_of_lt hr)).1, hs_eq]⟩,
    le_antisymm (firstReturnAfter_le_of_height_eq_zero p (by omega)
      ((hclimb s le_rfl).1 ▸ by omega)) ?_⟩
  by_contra hlt_ret
  have hlt' : firstReturnAfter p m < m + s := Nat.lt_of_not_ge hlt_ret
  have hge_m : m ≤ firstReturnAfter p m := le_firstReturnAfter p m
  obtain ⟨hh_r, _⟩ := hclimb (firstReturnAfter p m - m) (by omega)
  rw [Nat.add_sub_of_le hge_m, height_firstReturnAfter] at hh_r; omega

/-! ### Arch segments, path glueing, and cyclic residue shifts -/

/-- Segment of shape $U^j \, q \, D \, U^{k - j}$ associated with a weak right-to-left minimum at
height $j - k$ (`1 ≤ j ≤ k`) and an internal $k_{k-1}$-Dyck path `q` of down-step count `m`. -/
def archSegment (k j : ℕ) {m : ℕ} (q : GenDyckPath k (k - 1) m) : List DyckStep :=
  List.replicate j .U ++ q.steps ++ [.D] ++ List.replicate (k - j) .U

theorem archSegment_def (k j : ℕ) {m : ℕ} (q : GenDyckPath k (k - 1) m) :
    archSegment k j q =
      List.replicate j .U ++ q.steps ++ [.D] ++ List.replicate (k - j) .U := by rfl

@[simp, grind =]
theorem length_archSegment {k j m : ℕ} (hjk : j ≤ k) (q : GenDyckPath k (k - 1) m) :
    (archSegment k j q).length = (k + 1) * (m + 1) := by
  have hmul : (k + 1) * (m + 1) = (k + 1) * m + k + 1 := by ring
  rw [archSegment_def]
  simp only [List.length_append, List.length_replicate, List.length_singleton, q.length_steps, hmul]
  omega

@[simp, grind =]
theorem count_U_archSegment {k j m : ℕ} (hjk : j ≤ k) (q : GenDyckPath k (k - 1) m) :
    (archSegment k j q).count .U = k * (m + 1) := by
  have hDU : (DyckStep.D == DyckStep.U) = false := rfl
  have hmul : k * (m + 1) = k * m + k := by ring
  rw [archSegment_def]
  simp only [List.count_append, List.count_replicate_self, q.count_up, List.count_singleton,
    hDU, Bool.false_eq_true, ↓reduceIte, hmul]
  omega

@[simp, grind =]
theorem count_D_archSegment (k j : ℕ) {m : ℕ} (q : GenDyckPath k (k - 1) m) :
    (archSegment k j q).count .D = m + 1 := by
  have hUD : (DyckStep.U == DyckStep.D) = false := rfl
  rw [archSegment_def]; simp [List.count_replicate, hUD, q.count_down]

/-- Exact prefix height profile of `archSegment k j q` across all four sub-intervals. -/
theorem sum_take_archSegment {k j m : ℕ} (hjk : j ≤ k) (q : GenDyckPath k (k - 1) m)
    {r : ℕ} (hr : r ≤ (k + 1) * (m + 1)) :
    (((archSegment k j q).take r).map (GenDyckPath.stepDisplacement k)).sum =
      if r ≤ j then (r : ℤ)
      else if r ≤ j + (k + 1) * m then (j : ℤ) + q.height (r - j)
      else (j : ℤ) - k + ((r - (j + (k + 1) * m + 1) : ℕ) : ℤ) := by
  have hqlen : q.steps.length = (k + 1) * m := q.length_steps
  have hmul : (k + 1) * (m + 1) = (k + 1) * m + k + 1 := by ring
  have hUD : (DyckStep.U == DyckStep.D) = false := rfl
  have hDU : (DyckStep.D == DyckStep.U) = false := rfl
  by_cases hr1 : r ≤ j
  · rw [ite_eq_left hr1, archSegment_def]; simp only [List.append_assoc]
    rw [List.take_append_of_le_length (by simp [hr1]), List.take_replicate, min_eq_left hr1,
      GenDyckPath.sum_map_stepDisplacement]; simp [List.count_replicate, hUD]
  · rw [ite_eq_right hr1]
    by_cases hr2 : r ≤ j + (k + 1) * m
    · rw [ite_eq_left hr2, archSegment_def]; simp only [List.append_assoc]
      rw [List.take_append, List.length_replicate, List.take_of_length_le (by simp; omega),
        List.take_append_of_le_length (by rw [hqlen]; omega), List.map_append, List.sum_append,
        ← GenDyckPath.height_def, GenDyckPath.sum_map_stepDisplacement]
      simp [List.count_replicate, hUD]
    · rw [ite_eq_right hr2, archSegment_def, List.take_append,
        List.take_of_length_le (by simp [hqlen]; omega)]
      simp only [List.length_append, List.length_replicate, hqlen, List.length_singleton]
      rw [List.take_replicate, min_eq_left (by omega : r - (j + (k + 1) * m + 1) ≤ k - j),
        GenDyckPath.sum_map_stepDisplacement]
      simp only [List.count_append, List.count_replicate_self, q.count_up, List.count_singleton,
        beq_self_eq_true, hDU, hUD, List.count_replicate, Bool.false_eq_true, ↓reduceIte,
        q.count_down]
      push_cast; ring

@[simp, grind =]
theorem sum_stepDisplacement_archSegment {k j m : ℕ} (hjk : j ≤ k)
    (q : GenDyckPath k (k - 1) m) :
    ((archSegment k j q).map (GenDyckPath.stepDisplacement k)).sum = 0 := by
  have hmul : (k + 1) * (m + 1) = (k + 1) * m + k + 1 := by ring
  rw [← List.take_length (l := archSegment k j q), length_archSegment hjk,
    sum_take_archSegment hjk q le_rfl]; split_ifs <;> omega

/-- At `r = j + (k + 1) * m + 1`, `archSegment k j q` attains height `(j : ℤ) - k`. -/
theorem archSegment_disp_at_min {k j m : ℕ} (hjk : j ≤ k) (q : GenDyckPath k (k - 1) m) :
    (((archSegment k j q).take (j + (k + 1) * m + 1)).map
      (GenDyckPath.stepDisplacement k)).sum = (j : ℤ) - k := by
  have hmul : (k + 1) * (m + 1) = (k + 1) * m + k + 1 := by ring
  rw [sum_take_archSegment hjk q (by omega)]; split_ifs <;> omega

/-- Every positive index `1 ≤ r ≤ (k + 1) * (m + 1)` other than `j + (k + 1) * m + 1` in
`archSegment k j q` has prefix height strictly above `(j : ℤ) - k`. -/
theorem archSegment_disp_gt_of_ne {k j m : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (q : GenDyckPath k (k - 1) m) {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ (k + 1) * (m + 1))
    (hne : r ≠ j + (k + 1) * m + 1) :
    (j : ℤ) - k + 1 ≤
      (((archSegment k j q).take r).map (GenDyckPath.stepDisplacement k)).sum := by
  rw [sum_take_archSegment hjk q hr]
  split_ifs with h1 h2
  · omega
  · have := q.neg_t_le_height (r - j); omega
  · omega

theorem archSegment_height_ge {k j m : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (q : GenDyckPath k (k - 1) m) {r : ℕ} (hr : r ≤ (archSegment k j q).length) :
    (j : ℤ) - k ≤ (((archSegment k j q).take r).map (GenDyckPath.stepDisplacement k)).sum := by
  rw [length_archSegment hjk] at hr
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · simp; omega
  · by_cases hmin : r = j + (k + 1) * m + 1
    · rw [hmin, archSegment_disp_at_min hjk q]
    · have := archSegment_disp_gt_of_ne hj1 hjk q hr1 hr hmin; omega

theorem archSegment_getElem_D {k j m : ℕ} (hjk : j ≤ k) (q : GenDyckPath k (k - 1) m) :
    (archSegment k j q)[j + (k + 1) * m]'(by
      have hmul : (k + 1) * (m + 1) = (k + 1) * m + k + 1 := by ring
      rw [length_archSegment hjk]; omega) = .D := by
  have hsplit : archSegment k j q =
      (List.replicate j .U ++ q.steps) ++ ([.D] ++ List.replicate (k - j) .U) := by
    rw [archSegment_def]; simp [List.append_assoc]
  have hlen1 : (List.replicate j DyckStep.U ++ q.steps).length = j + (k + 1) * m := by
    simp [q.length_steps]
  simp [hsplit]

/-- Cyclic shift permutation `s ↦ (s + j) mod k` on `Fin k` (`1 ≤ k`), tracking how vertical
translation by `+j` shifts down-step endpoint height residue classes modulo `k`. -/
def cycShiftPerm {k : ℕ} (hk : 1 ≤ k) (j : ℕ) : Equiv.Perm (Fin k) where
  toFun s := ⟨(s.val + j) % k, Nat.mod_lt _ hk⟩
  invFun r := ⟨(r.val + (k - j % k)) % k, Nat.mod_lt _ hk⟩
  left_inv s := by
    ext1; dsimp only
    have hdiv : (j / k) * k + j % k = j := by rw [mul_comm, Nat.div_add_mod]
    have hlt := Nat.mod_lt j hk
    have hsum : s.val + j + (k - j % k) = s.val + k * (j / k + 1) := by
      have : k * (j / k + 1) = (j / k) * k + k := by ring
      omega
    rw [Nat.mod_add_mod, hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.isLt]
  right_inv r := by
    ext1; dsimp only
    have hdiv : (j / k) * k + j % k = j := by rw [mul_comm, Nat.div_add_mod]
    have hlt := Nat.mod_lt j hk
    have hsum : r.val + (k - j % k) + j = r.val + k * (j / k + 1) := by
      have : k * (j / k + 1) = (j / k) * k + k := by ring
      omega
    rw [Nat.mod_add_mod, hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]

@[simp, grind =]
theorem val_cycShiftPerm {k : ℕ} (hk : 1 ≤ k) (j : ℕ) (s : Fin k) :
    (cycShiftPerm hk j s).val = (s.val + j) % k := by rfl

@[simp, grind =]
theorem cycShiftPerm_self {k : ℕ} (hk : 1 ≤ k) :
    cycShiftPerm hk k = Equiv.refl (Fin k) := by
  ext s; simp [Nat.mod_eq_of_lt s.isLt]

private lemma add_modEq_succ_iff_cycShiftPerm {k : ℕ} (hk : 1 ≤ k) (j x : ℕ) (r : Fin k) :
    ((j + x : ℕ) : ℤ) ≡ (r.val + 1 : ℤ) [ZMOD (k : ℤ)] ↔
      (x : ℤ) ≡ (((cycShiftPerm hk j).symm r).val + 1 : ℤ) [ZMOD (k : ℤ)] := by
  set s := (cycShiftPerm hk j).symm r
  have hval : (s.val + j) % k = r.val := by
    have h := congrArg Fin.val (Equiv.apply_symm_apply (cycShiftPerm hk j) r)
    rwa [val_cycShiftPerm] at h
  have hsj : ((s.val + j : ℕ) : ℤ) ≡ (r.val : ℤ) [ZMOD (k : ℤ)] := by
    rw [← hval, Int.modEq_iff_dvd]; refine ⟨-((s.val + j) / k : ℤ), ?_⟩
    have hdiv : ((s.val + j) / k) * k + (s.val + j) % k = s.val + j := by
      rw [mul_comm, Nat.div_add_mod]
    have hdivZ : (((s.val + j) / k : ℕ) : ℤ) * (k : ℤ) + (((s.val + j) % k : ℕ) : ℤ) =
        ((s.val + j : ℕ) : ℤ) := by exact_mod_cast hdiv
    push_cast at hdivZ ⊢; linarith
  constructor
  · intro h
    have h1 := (h.trans (hsj.symm.add_right 1)).sub_right (j : ℤ)
    simpa [Nat.cast_add, add_sub_cancel_right] using
      show (x : ℤ) + j - j ≡ ((s.val : ℤ) + 1 + j) - j [ZMOD (k : ℤ)] by
        convert h1 using 1 <;> push_cast <;> ring
  · intro h
    have h2 : ((j + x : ℕ) : ℤ) ≡ ((s.val + j : ℕ) + 1 : ℤ) [ZMOD (k : ℤ)] := by
      convert h.add_right (j : ℤ) using 1 <;> push_cast <;> ring
    exact h2.trans (hsj.add_right 1)

private def glueArch {k t n : ℕ} (j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k) (ht : k - j ≤ t)
    (m : Fin n) (q : GenDyckPath k (k - 1) m.val)
    (p_rest : GenDyckPath k t (n - 1 - m.val)) : GenDyckPath k t n where
  steps := archSegment k j q ++ p_rest.steps
  count_up := by
    rw [List.count_append, count_U_archSegment hjk, p_rest.count_up, ← Nat.mul_add]
    congr 1; have := m.isLt; omega
  count_down := by
    rw [List.count_append, count_D_archSegment, p_rest.count_down]; have := m.isLt; omega
  height_ge r _ := by
    by_cases hle : r ≤ (archSegment k j q).length
    · rw [List.take_append_of_le_length hle]; have := archSegment_height_ge hj1 hjk q hle; omega
    · rw [List.take_append, List.take_of_length_le (by omega), List.map_append, List.sum_append,
        sum_stepDisplacement_archSegment hjk, zero_add, ← GenDyckPath.height_def]
      exact p_rest.neg_t_le_height _

private lemma upCountsFrom_append_local (c : ℕ) (l₁ l₂ : List DyckStep) :
    GenDyckPath.upCountsFrom c (l₁ ++ l₂) =
      GenDyckPath.upCountsFrom c l₁ ++ GenDyckPath.upCountsFrom (c + l₁.count .U) l₂ := by
  induction l₁ generalizing c with
  | nil => simp
  | cons s _ ih =>
    cases s with
    | U =>
      simp only [List.cons_append, GenDyckPath.upCountsFrom_cons_U, List.count_cons_self]
      rw [ih (c + 1)]; congr 2; omega
    | D => simp [ih]

private lemma downStepCountMod_glueArch {k t n : ℕ} (j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (ht : k - j ≤ t) (m : Fin n) (q : GenDyckPath k (k - 1) m.val)
    (p_rest : GenDyckPath k t (n - 1 - m.val)) (r : Fin k) :
    (glueArch j hj1 hjk ht m q p_rest).downStepCountMod r =
      q.downStepCountMod ((cycShiftPerm (by omega) j).symm r) +
        (if r = ⟨j - 1, by omega⟩ then 1 else 0) +
        p_rest.downStepCountMod r := by
  have hk : 1 ≤ k := by omega
  have hcountP {t₁ n₁ : ℕ} (p₁ : GenDyckPath k t₁ n₁) (r' : Fin k) :
      p₁.downStepCountMod r' = (GenDyckPath.upCountsFrom 0 p₁.steps).countP
        (fun x : ℕ ↦ decide ((x : ℤ) ≡ (r'.val + 1 : ℤ) [ZMOD (k : ℤ)])) := by
    rw [p₁.downStepCountMod_eq_card_upBeforeDown]
    have hofFn : List.ofFn p₁.upBeforeDown = GenDyckPath.upCountsFrom 0 p₁.steps := by
      apply List.ext_getElem
      · have hlen :
            ∀ c (l : List DyckStep), (GenDyckPath.upCountsFrom c l).length = l.count .D := by
          intro c l; induction l generalizing c with
          | nil => simp
          | cons s _ ih => cases s <;> simp [ih]
        simp [hlen, p₁.count_down]
      · intro i _ _; simp [GenDyckPath.upBeforeDown_eq_upCountsFrom]
    rw [← hofFn]
    have hc : ∀ {m : ℕ} (f : Fin m → ℕ),
        #{idx : Fin m | (f idx : ℤ) ≡ (r'.val + 1 : ℤ) [ZMOD (k : ℤ)]} =
          (List.ofFn f).countP
            (fun x : ℕ ↦ decide ((x : ℤ) ≡ (r'.val + 1 : ℤ) [ZMOD (k : ℤ)])) := by
      intro m f; induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.card_filter, Fin.sum_univ_succ, List.ofFn_succ, List.countP_cons,
          ← Finset.card_filter, ih (fun i ↦ f i.succ)]
        by_cases h0 : (f 0 : ℤ) ≡ (r'.val + 1 : ℤ) [ZMOD (k : ℤ)] <;> simp [h0, add_comm]
    exact hc p₁.upBeforeDown
  have hmap : ∀ c (l : List DyckStep),
      GenDyckPath.upCountsFrom c l = (GenDyckPath.upCountsFrom 0 l).map (c + ·) := by
    intro c l
    suffices ∀ a b : ℕ, GenDyckPath.upCountsFrom (a + b) l =
        (GenDyckPath.upCountsFrom b l).map (a + ·) by simpa using this c 0
    intro a b; induction l generalizing b with
    | nil => simp
    | cons s _ ih =>
      cases s with
      | U => simp only [GenDyckPath.upCountsFrom_cons_U]
             have : a + b + 1 = a + (b + 1) := by omega
             rw [this, ih (b + 1)]
      | D => simp [ih b]
  have hrep : ∀ c m', GenDyckPath.upCountsFrom c (List.replicate m' .U) = [] := by
    intro c m'; induction m' generalizing c with
    | zero => simp
    | succ m' ih => rw [List.replicate_succ, GenDyckPath.upCountsFrom_cons_U]; exact ih (c + 1)
  rw [hcountP (glueArch j hj1 hjk ht m q p_rest) r,
    hcountP q ((cycShiftPerm (by omega) j).symm r), hcountP p_rest r]
  change (GenDyckPath.upCountsFrom 0 (archSegment k j q ++ p_rest.steps)).countP _ = _
  have hDU : (DyckStep.D == DyckStep.U) = false := rfl
  have hup : GenDyckPath.upCountsFrom 0 (archSegment k j q ++ p_rest.steps) =
      (GenDyckPath.upCountsFrom 0 q.steps).map (j + ·) ++ [j + k * m.val] ++
        (GenDyckPath.upCountsFrom 0 p_rest.steps).map (k * (m.val + 1) + ·) := by
    rw [upCountsFrom_append_local, count_U_archSegment hjk, zero_add,
      hmap (k * (m.val + 1)) p_rest.steps, archSegment_def]
    simp only [upCountsFrom_append_local, hrep, List.nil_append, List.append_nil,
      List.count_append, List.count_replicate_self, q.count_up, List.count_singleton, hDU,
      Bool.false_eq_true, ↓reduceIte, zero_add, add_zero, GenDyckPath.upCountsFrom_cons_D,
      GenDyckPath.upCountsFrom_nil]
    rw [hmap j q.steps, List.append_assoc]
  rw [hup, List.countP_append, List.countP_append, List.countP_map, List.countP_map]
  congr 1
  · congr 1
    · refine List.countP_congr fun x _ ↦ ?_
      simp only [Function.comp_apply, decide_eq_true_eq]
      exact add_modEq_succ_iff_cycShiftPerm hk j x r
    · rw [List.countP_singleton]
      have h1 : ((j + k * m.val : ℕ) : ℤ) ≡ ((j - 1 : ℕ) + 1 : ℤ) [ZMOD (k : ℤ)] := by
        rw [Int.modEq_iff_dvd]; refine ⟨-(m.val : ℤ), ?_⟩
        have hj : ((j - 1 : ℕ) + 1 : ℤ) = (j : ℤ) := by omega
        rw [hj]; push_cast; ring
      have hmid : ((j + k * m.val : ℕ) : ℤ) ≡ (r.val + 1 : ℤ) [ZMOD (k : ℤ)] ↔
          r = ⟨j - 1, by omega⟩ := by
        constructor
        · intro h; ext1
          have h2 : ((j - 1 : ℕ) : ℤ) ≡ (r.val : ℤ) [ZMOD (k : ℤ)] := by
            simpa using (h1.symm.trans h).sub_right 1
          have h3 : ((j - 1 : ℕ) : ℤ) % (k : ℤ) = (r.val : ℤ) % (k : ℤ) := h2
          rw [Int.emod_eq_of_lt (by positivity) (by omega),
            Int.emod_eq_of_lt (by positivity) (by exact_mod_cast r.isLt)] at h3
          exact_mod_cast h3.symm
        · rintro rfl; exact h1
      simp only [decide_eq_true_eq, hmid]
  · refine List.countP_congr fun x _ ↦ ?_
    simp only [Function.comp_apply, decide_eq_true_eq]
    have hshift : ((k * (m.val + 1) + x : ℕ) : ℤ) ≡ (x : ℤ) [ZMOD (k : ℤ)] := by
      rw [Int.modEq_iff_dvd]; refine ⟨-((m.val + 1 : ℕ) : ℤ), ?_⟩; push_cast; ring
    exact ⟨fun h ↦ hshift.symm.trans h, fun h ↦ hshift.trans h⟩

/-! ### Bijective segment decompositions at $t = 0$ and $1 \le t < k$ -/

private lemma firstReturn_mul_succ {k t n : ℕ} (p : GenDyckPath k t n) {r₀ : ℕ}
    (hr₀_pos : 1 ≤ r₀) (hr₀_le : r₀ ≤ (k + 1) * n) (hr₀_h : p.height r₀ = 0) :
    ∃ m : Fin n, r₀ = (k + 1) * (m.val + 1) := by
  set m₁ := (p.steps.take r₀).count .D
  have hh := p.height_eq_count_up_sub r₀; rw [hr₀_h] at hh
  have htot := List.count_U_add_count_D (p.steps.take r₀)
  rw [List.length_take_of_le (by rw [p.length_steps]; exact hr₀_le)] at htot
  have hcntU : (p.steps.take r₀).count .U = k * m₁ := by
    have hZ : ((p.steps.take r₀).count .U : ℤ) = (k : ℤ) * (m₁ : ℤ) := by linarith
    exact Int.ofNat.inj (by simpa [Nat.cast_mul] using hZ)
  have hr₀_eq : r₀ = (k + 1) * m₁ := by rw [hcntU] at htot; nlinarith
  have hm₁_pos : 1 ≤ m₁ := by
    rcases Nat.eq_zero_or_pos m₁ with hm0 | hpos
    · rw [hm0, mul_zero] at hr₀_eq; omega
    · exact hpos
  have hm₁_le : m₁ ≤ n := Nat.le_of_mul_le_mul_left (hr₀_eq ▸ hr₀_le) (by omega)
  exact ⟨⟨m₁ - 1, by omega⟩, by rw [Nat.sub_add_cancel hm₁_pos, hr₀_eq]⟩

private lemma extractArchPieces {k t j n : ℕ} (hk : 1 ≤ k) (p : GenDyckPath k t n)
    (m : Fin n) (hpreU : p.steps.take j = List.replicate j .U) (hjk : j ≤ k)
    (hD : p.steps[j + (k + 1) * m.val]'(by
      have := m.isLt; have : (k + 1) * (m.val + 1) = (k + 1) * m.val + k + 1 := by ring
      have : (k + 1) * (m.val + 1) ≤ (k + 1) * n := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt m.isLt)
      rw [p.length_steps]; omega) = .D)
    (hpostU : (p.steps.drop (j + (k + 1) * m.val + 1)).take (k - j) =
      List.replicate (k - j) .U)
    (hret0 : p.height ((k + 1) * (m.val + 1)) = 0)
    (hmid : ∀ r', 1 ≤ r' → r' ≤ (k + 1) * m.val → (j : ℤ) - k + 1 ≤ p.height (j + r')) :
    ∃ (q : GenDyckPath k (k - 1) m.val) (p_rest : GenDyckPath k t (n - 1 - m.val)),
      p.steps = archSegment k j q ++ p_rest.steps := by
  have hm_le : m.val + 1 ≤ n := Nat.succ_le_of_lt m.isLt
  have hmul : (k + 1) * (m.val + 1) = (k + 1) * m.val + k + 1 := by ring
  have hr0_le : (k + 1) * (m.val + 1) ≤ p.steps.length := by
    rw [p.length_steps]; exact Nat.mul_le_mul_left _ hm_le
  set seg := p.steps.take ((k + 1) * (m.val + 1))
  have hseg_len : seg.length = (k + 1) * (m.val + 1) := List.length_take_of_le hr0_le
  have hseg_cntD : seg.count .D = m.val + 1 := by
    have hsum := p.height_eq_count_up_sub ((k + 1) * (m.val + 1)); rw [hret0] at hsum
    have htot := List.count_U_add_count_D seg; rw [hseg_len] at htot
    have hU : seg.count .U = k * seg.count .D := by
      have hZ : (seg.count .U : ℤ) = (k : ℤ) * (seg.count .D : ℤ) := by linarith
      exact Int.ofNat.inj (by simpa [Nat.cast_mul] using hZ)
    rw [hU, ← Nat.succ_mul] at htot
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k + 1) (by linarith)
  have hseg_cntU : seg.count .U = k * (m.val + 1) := by
    have htot := List.count_U_add_count_D seg; rw [hseg_len, hseg_cntD] at htot
    have hmul2 : (k + 1) * (m.val + 1) = k * (m.val + 1) + (m.val + 1) := by ring
    omega
  set q_steps := (p.steps.take (j + (k + 1) * m.val)).drop j
  have h1 : p.steps.take (j + (k + 1) * m.val) = List.replicate j .U ++ q_steps := by
    rw [← hpreU]
    have htake_j : (p.steps.take (j + (k + 1) * m.val)).take j = p.steps.take j := by
      rw [List.take_take, min_eq_left (by omega)]
    conv_lhs => rw [← List.take_append_drop j (p.steps.take (j + (k + 1) * m.val)), htake_j]
  have hseg_eq : seg = List.replicate j .U ++ q_steps ++ [.D] ++ List.replicate (k - j) .U := by
    have h2 : p.steps.take (j + (k + 1) * m.val + 1) =
        p.steps.take (j + (k + 1) * m.val) ++ [.D] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), hD]; rfl
    have h3 : seg = p.steps.take (j + (k + 1) * m.val + 1) ++
        (p.steps.drop (j + (k + 1) * m.val + 1)).take (k - j) := by
      have hadd : (k + 1) * (m.val + 1) = (j + (k + 1) * m.val + 1) + (k - j) := by omega
      dsimp [seg]; rw [hadd, List.take_add]
    rw [h3, h2, h1, hpostU]
  have hUD : (DyckStep.U == DyckStep.D) = false := rfl
  have hDU : (DyckStep.D == DyckStep.U) = false := rfl
  have hq_cntD : q_steps.count .D = m.val := by
    have hc := congrArg (List.count .D) hseg_eq
    simp only [hseg_cntD, List.count_append, List.count_replicate, hUD, Bool.false_eq_true,
      ↓reduceIte, zero_add, add_zero, List.count_singleton, beq_self_eq_true] at hc; omega
  have hq_cntU : q_steps.count .U = k * m.val := by
    have hc := congrArg (List.count .U) hseg_eq
    have hkm : k * (m.val + 1) = k * m.val + k := by ring
    simp only [hseg_cntU, hkm, List.count_append, List.count_replicate_self, List.count_singleton,
      hDU, Bool.false_eq_true, ↓reduceIte, add_zero] at hc; omega
  let q : GenDyckPath k (k - 1) m.val :=
    { steps := q_steps, count_up := hq_cntU, count_down := hq_cntD
      height_ge := fun r' _ ↦ by
        rcases Nat.eq_zero_or_pos r' with rfl | hr_pos
        · simp
        · have hlen_q : q_steps.length = (k + 1) * m.val := by
            rw [← List.count_U_add_count_D q_steps, hq_cntU, hq_cntD]; ring
          have htake_jr : p.steps.take (j + r') = List.replicate j .U ++ q_steps.take r' := by
            have hsub : p.steps.take (j + r') =
                (p.steps.take (j + (k + 1) * m.val)).take (j + r') := by
              rw [List.take_take, min_eq_left (by omega)]
            rw [hsub, h1, List.take_append, List.length_replicate,
              List.take_of_length_le (by simp), Nat.add_sub_cancel_left]
          have hh := hmid r' hr_pos (by rwa [← hlen_q])
          rw [GenDyckPath.height_def, htake_jr, List.map_append, List.sum_append,
            GenDyckPath.sum_map_stepDisplacement k (List.replicate j .U)] at hh
          simp only [List.count_replicate_self, List.count_replicate, hUD, Bool.false_eq_true,
            ↓reduceIte] at hh; omega }
  set rest_steps := p.steps.drop ((k + 1) * (m.val + 1))
  have hfull : p.steps = seg ++ rest_steps := (List.take_append_drop _ p.steps).symm
  let p_rest : GenDyckPath k t (n - 1 - m.val) :=
    { steps := rest_steps
      count_up := by
        have hc := congrArg (List.count .U) hfull
        rw [p.count_up, List.count_append, hseg_cntU] at hc
        have : k * n = k * (m.val + 1) + k * (n - 1 - m.val) := by
          rw [← Nat.mul_add]; congr 1; omega
        omega
      count_down := by
        have hc := congrArg (List.count .D) hfull
        rw [p.count_down, List.count_append, hseg_cntD] at hc; omega
      height_ge := fun r'' _ ↦ by
        have hge := p.neg_t_le_height ((k + 1) * (m.val + 1) + r'')
        rw [GenDyckPath.height_def, List.take_add, List.map_append, List.sum_append,
          ← GenDyckPath.height_def, hret0, zero_add] at hge; exact hge }
  exact ⟨q, p_rest, by rw [hfull, hseg_eq, archSegment_def]⟩

private lemma archSegment_sigma_ext {k t j n : ℕ} (hjk : j ≤ k)
    {m₁ m₂ : Fin n} (hm : m₁ = m₂)
    {q₁ : GenDyckPath k (k - 1) m₁.val} {q₂ : GenDyckPath k (k - 1) m₂.val}
    {r₁ : GenDyckPath k t (n - 1 - m₁.val)} {r₂ : GenDyckPath k t (n - 1 - m₂.val)}
    (h : archSegment k j q₁ ++ r₁.steps = archSegment k j q₂ ++ r₂.steps) :
    (⟨m₁, q₁, r₁⟩ : Σ m : Fin n, GenDyckPath k (k - 1) m.val × GenDyckPath k t (n - 1 - m.val)) =
      ⟨m₂, q₂, r₂⟩ := by
  subst hm
  have hlen : (archSegment k j q₁).length = (archSegment k j q₂).length := by
    simp [length_archSegment hjk]
  obtain ⟨harch, hrest⟩ := List.append_inj h hlen
  have htake (q : GenDyckPath k (k - 1) m₁.val) :
      (archSegment k j q).take (j + (k + 1) * m₁.val) = List.replicate j .U ++ q.steps := by
    rw [archSegment_def]; simp only [List.append_assoc]
    rw [List.take_append, List.length_replicate, List.take_of_length_le (by simp),
      Nat.add_sub_cancel_left, List.take_append_of_le_length (by rw [q.length_steps]),
      ← q.length_steps, List.take_length]
  have hq : q₁ = q₂ := by
    ext1; exact List.append_cancel_left (by rw [← htake q₁, harch, htake q₂])
  have hr : r₁ = r₂ := by ext1; exact hrest
  simp [hq, hr]

private lemma take_eq_replicate_U_of_height_ge {k t n : ℕ} (p : GenDyckPath k t n)
    (hlen_kt : k - t ≤ (k + 1) * n) :
    p.steps.take (k - t) = List.replicate (k - t) .U := by
  have hlen : k - t ≤ p.steps.length := by rw [p.length_steps]; exact hlen_kt
  apply List.ext_getElem
  · simp [List.length_take_of_le hlen]
  · intro i hi₁ _
    rw [List.getElem_take, List.getElem_replicate]
    have hi_kt : i < k - t := by simpa only [List.length_take_of_le hlen] using hi₁
    by_contra hne
    have hD : p.steps[i]'(by omega) = .D := by
      rcases h : p.steps[i]'(by omega) with _ | _
      · exact absurd h hne
      · rfl
    have hcntD : 1 ≤ (p.steps.take (i + 1)).count .D := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, hD]; simp
    have hcntU : (p.steps.take (i + 1)).count .U ≤ i := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, hD]
      have hle : (p.steps.take i).count .U ≤ (p.steps.take i).length := List.count_le_length
      have htl : (p.steps.take i).length = i := List.length_take_of_le (by omega)
      simp; omega
    have hge := p.neg_t_le_height (i + 1); rw [p.height_eq_count_up_sub] at hge
    have : (k : ℤ) * 1 ≤ (k : ℤ) * ((p.steps.take (i + 1)).count .D : ℤ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hcntD) (by positivity)
    omega

private lemma decompose_at_zero {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (p : GenDyckPath k 0 n) :
    ∃ (m : Fin n) (q : GenDyckPath k (k - 1) m.val)
      (p_rest : GenDyckPath k 0 (n - 1 - m.val)),
      firstReturnAfter p 1 = (k + 1) * (m.val + 1) ∧
        p.steps = archSegment k k q ++ p_rest.steps := by
  set r₀ := firstReturnAfter p 1
  have hr₀_ge : 1 ≤ r₀ := le_firstReturnAfter p 1
  have hr₀_le : r₀ ≤ (k + 1) * n := firstReturnAfter_le p (by nlinarith)
  have hr₀_h : p.height r₀ = 0 := height_firstReturnAfter p 1
  have hpos_before : ∀ r, 1 ≤ r → r < r₀ → 1 ≤ p.height r := fun r hr1 hlt ↦ by
    have := p.neg_t_le_height r; have := height_ne_zero_of_lt_firstReturnAfter p hr1 hlt; omega
  obtain ⟨m, hr₀_m⟩ := firstReturn_mul_succ p hr₀_ge hr₀_le hr₀_h
  have hmul : (k + 1) * (m.val + 1) = (k + 1) * m.val + k + 1 := by ring
  have hkn : k ≤ (k + 1) * n := le_trans (Nat.le_succ k) (Nat.le_mul_of_pos_right _ hn)
  have hpreU : p.steps.take k = List.replicate k .U := take_eq_replicate_U_of_height_ge p hkn
  have hD_idx : k + (k + 1) * m.val < (k + 1) * n := by
    have := Nat.mul_le_mul_left (k + 1) m.isLt; omega
  have hD : p.steps[k + (k + 1) * m.val]'(by rw [p.length_steps]; exact hD_idx) = .D := by
    have hprev_pos := hpos_before (k + (k + 1) * m.val) (by omega) (by omega)
    have hstep := p.height_succ ⟨k + (k + 1) * m.val, hD_idx⟩; dsimp only at hstep
    have hnext0 : p.height (k + (k + 1) * m.val + 1) = 0 := by
      have : k + (k + 1) * m.val + 1 = r₀ := by omega
      rw [this, hr₀_h]
    rcases hs : p.step ⟨k + (k + 1) * m.val, hD_idx⟩ with _ | _
    · rw [hnext0, hs, GenDyckPath.stepDisplacement_U] at hstep; omega
    · simpa using hs
  obtain ⟨q, p_rest, hsteps⟩ := extractArchPieces hk p m hpreU le_rfl hD (by simp)
    (hr₀_m ▸ hr₀_h) (fun r' hr1 hr2 ↦ by have := hpos_before (k + r') (by omega) (by omega); omega)
  exact ⟨m, q, p_rest, hr₀_m, hsteps⟩

/-- Bijective first-return decomposition of $k_0$-Dyck paths (`1 ≤ k`, `1 ≤ n`) into an initial
arch `archSegment k k q` (with `q : GenDyckPath k (k - 1) m`) and a remaining suffix
`p_rest : GenDyckPath k 0 (n - 1 - m)`. -/
noncomputable def decompZeroEquiv {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    GenDyckPath k 0 n ≃
      Σ m : Fin n, GenDyckPath k (k - 1) m.val × GenDyckPath k 0 (n - 1 - m.val) where
  toFun p :=
    let h := decompose_at_zero hk hn p
    ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose⟩
  invFun x := glueArch k hk le_rfl (by omega) x.1 x.2.1 x.2.2
  left_inv p := by
    ext1; exact (decompose_at_zero hk hn p).choose_spec.choose_spec.choose_spec.2.symm
  right_inv x := by
    rcases x with ⟨m, q, p_rest⟩
    set p := glueArch k hk le_rfl (by omega) m q p_rest
    have hspec := (decompose_at_zero hk hn p).choose_spec
    obtain ⟨hr₀_m', hp_steps⟩ := hspec.choose_spec.choose_spec
    have hr₀_eq : firstReturnAfter p 1 = (k + 1) * (m.val + 1) := by
      have hp_ret0 : p.height ((k + 1) * (m.val + 1)) = 0 := by
        rw [GenDyckPath.height_def]
        change (((archSegment k k q ++ p_rest.steps).take ((k + 1) * (m.val + 1))).map _).sum = 0
        rw [List.take_append_of_le_length (by rw [length_archSegment le_rfl]),
          ← length_archSegment le_rfl, List.take_length, sum_stepDisplacement_archSegment le_rfl]
      refine le_antisymm (firstReturnAfter_le_of_height_eq_zero p (by nlinarith) hp_ret0) ?_
      by_contra hlt
      have hlt' : firstReturnAfter p 1 < (k + 1) * (m.val + 1) := Nat.lt_of_not_ge hlt
      have hmul : (k + 1) * (m.val + 1) = (k + 1) * m.val + k + 1 := by ring
      have hgt := archSegment_disp_gt_of_ne hk le_rfl q (le_firstReturnAfter p 1)
        (le_of_lt hlt') (by omega)
      have hh : p.height (firstReturnAfter p 1) =
          (((archSegment k k q).take (firstReturnAfter p 1)).map
            (GenDyckPath.stepDisplacement k)).sum := by
        rw [GenDyckPath.height_def]
        change (((archSegment k k q ++ p_rest.steps).take _).map _).sum = _
        rw [List.take_append_of_le_length (by rw [length_archSegment le_rfl]; omega)]
      rw [height_firstReturnAfter p 1] at hh; omega
    have hm_eq : (decompose_at_zero hk hn p).choose = m := by
      ext1
      have hsucc := Nat.eq_of_mul_eq_mul_left (by omega : 0 < k + 1) (hr₀_m'.symm.trans hr₀_eq)
      omega
    exact archSegment_sigma_ext le_rfl hm_eq hp_steps.symm

@[simp, grind =]
theorem steps_decompZeroEquiv_symm {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (x : Σ m : Fin n, GenDyckPath k (k - 1) m.val × GenDyckPath k 0 (n - 1 - m.val)) :
    ((decompZeroEquiv hk hn).symm x).steps = archSegment k k x.2.1 ++ x.2.2.steps := by
  change (glueArch k hk le_rfl (by omega) x.1 x.2.1 x.2.2).steps = _; rfl

theorem downStepCountMod_decompZeroEquiv_symm {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (x : Σ m : Fin n, GenDyckPath k (k - 1) m.val × GenDyckPath k 0 (n - 1 - m.val))
    (r : Fin k) :
    ((decompZeroEquiv hk hn).symm x).downStepCountMod r =
      x.2.1.downStepCountMod r + (if r = ⟨k - 1, by omega⟩ then 1 else 0) +
        x.2.2.downStepCountMod r := by
  change (glueArch k hk le_rfl (by omega) x.1 x.2.1 x.2.2).downStepCountMod r = _
  simpa [cycShiftPerm_self hk] using
    downStepCountMod_glueArch k hk le_rfl (by omega) x.1 x.2.1 x.2.2 r

theorem finsupp_downStepCountMod_decompZeroEquiv {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (p : GenDyckPath k 0 n) :
    Finsupp.equivFunOnFinite.symm p.downStepCountMod =
      Finsupp.equivFunOnFinite.symm (decompZeroEquiv hk hn p).2.1.downStepCountMod +
        Finsupp.single ⟨k - 1, by omega⟩ 1 +
        Finsupp.equivFunOnFinite.symm (decompZeroEquiv hk hn p).2.2.downStepCountMod := by
  ext r
  have hp : p = (decompZeroEquiv hk hn).symm (decompZeroEquiv hk hn p) :=
    ((decompZeroEquiv hk hn).symm_apply_apply p).symm
  conv_lhs => rw [hp]
  rw [Finsupp.equivFunOnFinite_symm_apply_apply,
    downStepCountMod_decompZeroEquiv_symm hk hn (decompZeroEquiv hk hn p) r]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.equivFunOnFinite_symm_apply_apply,
    Finsupp.single_apply, eq_comm]

private lemma decompose_at_min {k t n : ℕ} (ht0 : 1 ≤ t) (htk : t < k)
    (p : GenDyckPath k t n)
    (hnot : ¬∀ r ≤ (k + 1) * n, -((t - 1 : ℕ) : ℤ) ≤ p.height r) :
    ∃ (m : Fin n) (q : GenDyckPath k (k - 1) m.val)
      (p_rest : GenDyckPath k t (n - 1 - m.val)),
      (∃ r₁ ≤ (k + 1) * n, p.height r₁ = -(t : ℤ) ∧
        (∀ r < r₁, -(t : ℤ) + 1 ≤ p.height r) ∧ r₁ = (k - t) + (k + 1) * m.val + 1) ∧
        p.steps = archSegment k (k - t) q ++ p_rest.steps := by
  have hex : ∃ r, r ≤ (k + 1) * n ∧ p.height r = -(t : ℤ) := by
    by_contra hall; apply hnot; intro r hr
    have := p.neg_t_le_height r; have hne : p.height r ≠ -(t : ℤ) := fun h ↦ hall ⟨r, hr, h⟩; omega
  have hr₁_spec : ∃ r₁ ≤ (k + 1) * n, p.height r₁ = -(t : ℤ) ∧
      ∀ r < r₁, -(t : ℤ) + 1 ≤ p.height r := by
    classical
    refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun r hlt ↦ ?_⟩
    have := p.neg_t_le_height r
    have hne : p.height r ≠ -(t : ℤ) := fun h ↦
      Nat.find_min hex hlt ⟨le_trans (le_of_lt hlt) (Nat.find_spec hex).1, h⟩
    omega
  obtain ⟨r₁, hr₁_le, hr₁_h, hr₁_gt⟩ := hr₁_spec
  have hr₁_pos : 1 ≤ r₁ := by
    rcases Nat.eq_zero_or_pos r₁ with hr0 | hpos
    · rw [hr0, p.height_zero] at hr₁_h; omega
    · exact hpos
  have hn_pos : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · omega
    · exact hpos
  have hd₁_lt : r₁ - 1 < (k + 1) * n := by omega
  have hd₁_D : p.step ⟨r₁ - 1, hd₁_lt⟩ = .D := by
    have hprev := hr₁_gt (r₁ - 1) (by omega)
    have hstep := p.height_succ ⟨r₁ - 1, hd₁_lt⟩; dsimp only at hstep
    rw [Nat.sub_add_cancel hr₁_pos, hr₁_h] at hstep
    rcases hs : p.step ⟨r₁ - 1, hd₁_lt⟩ with _ | _
    · rw [hs, GenDyckPath.stepDisplacement_U] at hstep; omega
    · rfl
  have hm_wmin : IsWeakRightToLeftMin p r₁ :=
    ⟨r₁ - 1, hd₁_lt, (Nat.sub_add_cancel hr₁_pos).symm, hd₁_D,
      fun m' _ _ ↦ by rw [hr₁_h]; exact p.neg_t_le_height m'⟩
  obtain ⟨hr₀_le_raw, hclimb_U, hret_eq⟩ := hm_wmin.up_steps_to_firstReturn (le_of_lt htk)
  have htoNat : (-p.height r₁).toNat = t := by rw [hr₁_h]; omega
  rw [htoNat] at hr₀_le_raw hclimb_U hret_eq
  have hr₀_h : p.height (r₁ + t) = 0 := by rw [← hret_eq]; exact height_firstReturnAfter p r₁
  obtain ⟨m, hr₀_m⟩ := firstReturn_mul_succ p (by omega) hr₀_le_raw hr₀_h
  have hmul : (k + 1) * (m.val + 1) = (k + 1) * m.val + k + 1 := by ring
  have hr₁_m : r₁ = (k - t) + (k + 1) * m.val + 1 := by omega
  have hpreU := take_eq_replicate_U_of_height_ge p
    (le_trans (Nat.sub_le k t) (le_trans (Nat.le_succ k) (Nat.le_mul_of_pos_right _ hn_pos)))
  have hD_get : p.steps[(k - t) + (k + 1) * m.val]'(by rw [p.length_steps]; omega) = .D := by
    have heq_idx : (k - t) + (k + 1) * m.val = r₁ - 1 := by omega
    rw [GenDyckPath.step_apply] at hd₁_D; convert hd₁_D using 2
  have hpostU : (p.steps.drop ((k - t) + (k + 1) * m.val + 1)).take (k - (k - t)) =
      List.replicate (k - (k - t)) .U := by
    have hkt : k - (k - t) = t := by omega
    rw [hkt]; apply List.ext_getElem
    · rw [List.length_take_of_le (by rw [List.length_drop, p.length_steps]; omega),
        List.length_replicate]
    · intro r hr_lt _
      rw [List.getElem_take, List.getElem_drop, List.getElem_replicate]
      have hr_t : r < t := by
        rw [List.length_take_of_le (by rw [List.length_drop, p.length_steps]; omega)] at hr_lt
        exact hr_lt
      have hstep := (hclimb_U r hr_t (by omega)).1; rw [GenDyckPath.step_apply] at hstep
      have hidx_eq : (k - t) + (k + 1) * m.val + 1 + r = r₁ + r := by omega
      convert hstep using 2
  obtain ⟨q, p_rest, hsteps⟩ := extractArchPieces (by omega) p m hpreU (by omega) hD_get
    hpostU (hr₀_m ▸ hr₀_h) (fun r' hr1 hr2 ↦ by
      have := hr₁_gt ((k - t) + r') (by omega); omega)
  exact ⟨m, q, p_rest, ⟨r₁, hr₁_le, hr₁_h, hr₁_gt, hr₁_m⟩, hsteps⟩

/-- Bijective decomposition of $k_t$-Dyck paths (`1 ≤ t < k`) into either a $k_{t-1}$-Dyck path
(staying weakly above `-(t - 1)`) or an initial arch `archSegment k (k - t) q` reaching `-t`
followed by a suffix `p_rest : GenDyckPath k t (n - 1 - m)`. -/
noncomputable def decompStepEquiv {k t : ℕ} (ht0 : 1 ≤ t) (htk : t < k) (n : ℕ) :
    GenDyckPath k t n ≃
      GenDyckPath k (t - 1) n ⊕
        (Σ m : Fin n, GenDyckPath k (k - 1) m.val × GenDyckPath k t (n - 1 - m.val)) where
  toFun p :=
    let _ := Classical.propDecidable (∀ r ≤ (k + 1) * n, -((t - 1 : ℕ) : ℤ) ≤ p.height r)
    if h : ∀ r ≤ (k + 1) * n, -((t - 1 : ℕ) : ℤ) ≤ p.height r then
      Sum.inl
        { steps := p.steps, count_up := p.count_up, count_down := p.count_down
          height_ge := fun r hr ↦ by
            rw [← GenDyckPath.height_def]; exact h r (by rwa [← p.length_steps]) }
    else
      let hd := decompose_at_min ht0 htk p h
      Sum.inr ⟨hd.choose, hd.choose_spec.choose, hd.choose_spec.choose_spec.choose⟩
  invFun
    | Sum.inl p₀ => p₀.ofLe (by omega)
    | Sum.inr x => glueArch (k - t) (by omega) (Nat.sub_le k t) (by omega) x.1 x.2.1 x.2.2
  left_inv p := by
    let _ := Classical.propDecidable (∀ r ≤ (k + 1) * n, -((t - 1 : ℕ) : ℤ) ≤ p.height r)
    dsimp only; split_ifs with h
    · ext1; simp
    · ext1; exact (decompose_at_min ht0 htk p h).choose_spec.choose_spec.choose_spec.2.symm
  right_inv x := by
    rcases x with p₀ | ⟨m, q, p_rest⟩
    · have habove : ∀ r ≤ (k + 1) * n,
          -((t - 1 : ℕ) : ℤ) ≤ (p₀.ofLe (by omega : t - 1 ≤ t)).height r :=
        fun r _ ↦ by rw [GenDyckPath.height_ofLe]; exact p₀.neg_t_le_height r
      let _ := Classical.propDecidable
        (∀ r ≤ (k + 1) * n, -((t - 1 : ℕ) : ℤ) ≤ (p₀.ofLe (by omega : t - 1 ≤ t)).height r)
      dsimp only; rw [dite_eq_left habove]; congr 1; ext1; simp
    · have hj1 : 1 ≤ k - t := by omega
      have hjk : k - t ≤ k := Nat.sub_le k t
      set p := glueArch (k - t) hj1 hjk (by omega) m q p_rest
      have hmul : (k + 1) * (m.val + 1) = (k + 1) * m.val + k + 1 := by ring
      have hp_min : p.height ((k - t) + (k + 1) * m.val + 1) = -(t : ℤ) := by
        rw [GenDyckPath.height_def]
        change (((archSegment k (k - t) q ++ p_rest.steps).take _).map _).sum = _
        rw [List.take_append_of_le_length (by rw [length_archSegment hjk]; omega),
          archSegment_disp_at_min hjk q]; omega
      have hnot : ¬∀ r ≤ (k + 1) * n, -((t - 1 : ℕ) : ℤ) ≤ p.height r := by
        intro hall
        have hm_le : (k + 1) * (m.val + 1) ≤ (k + 1) * n :=
          Nat.mul_le_mul_left (k + 1) (Nat.succ_le_of_lt m.isLt)
        have hh := hall ((k - t) + (k + 1) * m.val + 1) (by omega); rw [hp_min] at hh; omega
      let _ := Classical.propDecidable (∀ r ≤ (k + 1) * n, -((t - 1 : ℕ) : ℤ) ≤ p.height r)
      dsimp only; rw [dite_eq_right hnot]; congr 1
      have hspec := (decompose_at_min ht0 htk p hnot).choose_spec
      obtain ⟨⟨r₁, _, hr₁_h, hr₁_gt, hr₁_m⟩, hp_steps⟩ := hspec.choose_spec.choose_spec
      have hr₁_eq : r₁ = (k - t) + (k + 1) * m.val + 1 := by
        rcases lt_trichotomy r₁ ((k - t) + (k + 1) * m.val + 1) with hlt | heq | hgt
        · exfalso; rcases Nat.eq_zero_or_pos r₁ with hr0 | hr_pos
          · rw [hr0, p.height_zero] at hr₁_h; omega
          · have hgt_seg := archSegment_disp_gt_of_ne hj1 hjk q hr_pos (by omega) (ne_of_lt hlt)
            have hh : p.height r₁ =
                (((archSegment k (k - t) q).take r₁).map
                  (GenDyckPath.stepDisplacement k)).sum := by
              rw [GenDyckPath.height_def]
              change (((archSegment k (k - t) q ++ p_rest.steps).take r₁).map _).sum = _
              rw [List.take_append_of_le_length (by rw [length_archSegment hjk]; omega)]
            rw [hr₁_h] at hh; omega
        · exact heq
        · exfalso; have := hr₁_gt ((k - t) + (k + 1) * m.val + 1) hgt; rw [hp_min] at this; omega
      have hm_eq : (decompose_at_min ht0 htk p hnot).choose = m := by
        ext1; exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k + 1) (by omega :
          (k + 1) * (decompose_at_min ht0 htk p hnot).choose.val = (k + 1) * m.val)
      exact archSegment_sigma_ext hjk hm_eq hp_steps.symm

@[simp, grind =]
theorem decompStepEquiv_symm_inl {k t : ℕ} (ht0 : 1 ≤ t) (htk : t < k) (n : ℕ)
    (p₀ : GenDyckPath k (t - 1) n) :
    (decompStepEquiv ht0 htk n).symm (Sum.inl p₀) = p₀.ofLe (by omega) := by
  change p₀.ofLe _ = _; rfl

@[simp, grind =]
theorem steps_decompStepEquiv_symm_inr {k t : ℕ} (ht0 : 1 ≤ t) (htk : t < k) (n : ℕ)
    (x : Σ m : Fin n, GenDyckPath k (k - 1) m.val × GenDyckPath k t (n - 1 - m.val)) :
    ((decompStepEquiv ht0 htk n).symm (Sum.inr x)).steps =
      archSegment k (k - t) x.2.1 ++ x.2.2.steps := by
  change (glueArch (k - t) (by omega) (Nat.sub_le k t) (by omega) x.1 x.2.1 x.2.2).steps = _
  rfl

theorem downStepCountMod_decompStepEquiv_symm_inr {k t : ℕ} (ht0 : 1 ≤ t) (htk : t < k) (n : ℕ)
    (x : Σ m : Fin n, GenDyckPath k (k - 1) m.val × GenDyckPath k t (n - 1 - m.val))
    (r : Fin k) :
    ((decompStepEquiv ht0 htk n).symm (Sum.inr x)).downStepCountMod r =
      x.2.1.downStepCountMod ((cycShiftPerm (by omega) (k - t)).symm r) +
        (if r = ⟨k - t - 1, by omega⟩ then 1 else 0) +
        x.2.2.downStepCountMod r := by
  change (glueArch (k - t) (by omega) (Nat.sub_le k t) (by omega) x.1 x.2.1 x.2.2).downStepCountMod
    r = _
  exact downStepCountMod_glueArch (k - t) (by omega) (Nat.sub_le k t) (by omega) x.1 x.2.1 x.2.2 r

theorem finsupp_downStepCountMod_decompStepEquiv_inr {k t : ℕ} (ht0 : 1 ≤ t) (htk : t < k) (n : ℕ)
    (x : Σ m : Fin n, GenDyckPath k (k - 1) m.val × GenDyckPath k t (n - 1 - m.val)) :
    Finsupp.equivFunOnFinite.symm
        ((decompStepEquiv ht0 htk n).symm (Sum.inr x)).downStepCountMod =
      Finsupp.equivFunOnFinite.symm
          (x.2.1.downStepCountMod ∘ (cycShiftPerm (by omega) (k - t)).symm) +
        Finsupp.single ⟨k - t - 1, by omega⟩ 1 +
        Finsupp.equivFunOnFinite.symm x.2.2.downStepCountMod := by
  ext r
  rw [Finsupp.equivFunOnFinite_symm_apply_apply,
    downStepCountMod_decompStepEquiv_symm_inr ht0 htk n x r]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.equivFunOnFinite_symm_apply_apply,
    Finsupp.single_apply, eq_comm, Function.comp_apply]

/-! ### Multivariate generating series and functional equations -/

/-- Multivariate monomial weight $x_1^{a_1} \cdots x_k^{a_k}$ of a $k_t$-Dyck path `p`, where
`a_i = p.downStepCountMod ⟨i - 1, _⟩` records down-steps at height `i` modulo `k`. -/
noncomputable def pathWeightMonomial (R : Type*) [CommSemiring R] {k t n : ℕ}
    (p : GenDyckPath k t n) : MvPolynomial (Fin k) R :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm p.downStepCountMod) 1

theorem pathWeightMonomial_def (R : Type*) [CommSemiring R] {k t n : ℕ}
    (p : GenDyckPath k t n) :
    pathWeightMonomial R p =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm p.downStepCountMod) 1 := by rfl

@[simp, grind =]
theorem pathWeightMonomial_zero (R : Type*) [CommSemiring R] {k t : ℕ}
    (p : GenDyckPath k t 0) : pathWeightMonomial R p = 1 := by
  have hz : Finsupp.equivFunOnFinite.symm p.downStepCountMod = 0 := by ext r; simp
  simp [pathWeightMonomial_def, hz, MvPolynomial.monomial_zero']

@[simp, grind =]
theorem pathWeightMonomial_ofLe (R : Type*) [CommSemiring R] {k t₁ t₂ n : ℕ} (h : t₁ ≤ t₂)
    (p : GenDyckPath k t₁ n) : pathWeightMonomial R (p.ofLe h) = pathWeightMonomial R p := by
  have hd : (p.ofLe h).downStepCountMod = p.downStepCountMod := by ext r; simp
  simp [pathWeightMonomial_def, hd]

@[simp]
theorem map_pathWeightMonomial {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    {k t n : ℕ} (p : GenDyckPath k t n) :
    MvPolynomial.map f (pathWeightMonomial R p) = pathWeightMonomial S p := by
  simp [pathWeightMonomial_def]

@[simp]
theorem eval_one_pathWeightMonomial (R : Type*) [CommSemiring R] {k t n : ℕ}
    (p : GenDyckPath k t n) :
    MvPolynomial.eval (fun _ ↦ (1 : R)) (pathWeightMonomial R p) = 1 := by
  simp [pathWeightMonomial_def, MvPolynomial.eval_monomial]

/-- Multivariate generating series $F_t(z, x_1, \ldots, x_k) \in (R[x_1, \ldots, x_k])\llbracket z
\rrbracket$ enumerating $k_t$-Dyck paths by down-step count `n` (tracked by $z^n$) and down-step
endpoint heights modulo `k` (tracked by $x_1, \ldots, x_k$). -/
noncomputable def genSeries (R : Type*) [CommRing R] (k t : ℕ) :
    PowerSeries (MvPolynomial (Fin k) R) :=
  PowerSeries.mk fun n ↦ ∑ p : GenDyckPath k t n, pathWeightMonomial R p

theorem genSeries_def (R : Type*) [CommRing R] (k t : ℕ) :
    genSeries R k t =
      PowerSeries.mk fun n ↦ ∑ p : GenDyckPath k t n, pathWeightMonomial R p := by rfl

@[simp, grind =]
theorem coeff_genSeries (R : Type*) [CommRing R] (k t n : ℕ) :
    PowerSeries.coeff n (genSeries R k t) = ∑ p : GenDyckPath k t n, pathWeightMonomial R p := by
  simp [genSeries_def]

@[simp, grind =]
theorem constantCoeff_genSeries (R : Type*) [CommRing R] (k t : ℕ) :
    PowerSeries.constantCoeff (genSeries R k t) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_genSeries]; simp

theorem coeff_coeff_genSeries_finsupp (R : Type*) [CommRing R] (k t n : ℕ) (d : Fin k →₀ ℕ) :
    (PowerSeries.coeff n (genSeries R k t)).coeff d =
      (#(GenDyckPath.pathsWithModCounts k t n (Finsupp.equivFunOnFinite d)) : R) := by
  classical
  rw [coeff_genSeries, MvPolynomial.coeff_sum]
  have hiff (p : GenDyckPath k t n) :
      Finsupp.equivFunOnFinite.symm p.downStepCountMod = d ↔
        p ∈ GenDyckPath.pathsWithModCounts k t n (Finsupp.equivFunOnFinite d) := by
    rw [GenDyckPath.mem_pathsWithModCounts]; exact Finsupp.equivFunOnFinite.symm_apply_eq
  simp_rw [pathWeightMonomial_def, MvPolynomial.coeff_monomial, hiff]
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem coeff_coeff_genSeries (R : Type*) [CommRing R] (k t n : ℕ) (a : Fin k → ℕ) :
    (PowerSeries.coeff n (genSeries R k t)).coeff (Finsupp.equivFunOnFinite.symm a) =
      (#(GenDyckPath.pathsWithModCounts k t n a) : R) := by
  simpa using coeff_coeff_genSeries_finsupp R k t n (Finsupp.equivFunOnFinite.symm a)

@[simp]
theorem map_genSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k t : ℕ) :
    (genSeries R k t).map (MvPolynomial.map f) = genSeries S k t := by ext n; simp

theorem eval_one_coeff_genSeries (R : Type*) [CommRing R] (k t n : ℕ) :
    MvPolynomial.eval (fun _ ↦ (1 : R)) (PowerSeries.coeff n (genSeries R k t)) =
      (Fintype.card (GenDyckPath k t n) : R) := by
  rw [coeff_genSeries, map_sum]; simp

private lemma sum_shifted_pathWeightMonomial_pred (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    (σ : Equiv.Perm (Fin k)) (m : ℕ) :
    (∑ q : GenDyckPath k (k - 1) m,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (q.downStepCountMod ∘ σ)) (1 : R)) =
      PowerSeries.coeff m (genSeries R k (k - 1)) := by
  rw [coeff_genSeries]
  refine Fintype.sum_equiv
    (GenDyckPath.permuteResidues (by omega) (GenDyckPath.preservesThreshold_pred hk σ.symm) m)
    _ _ fun q ↦ ?_
  rw [pathWeightMonomial_def]; refine congrArg (fun d ↦ MvPolynomial.monomial d (1 : R)) ?_
  ext r; simp

private lemma isUnit_prod_genSeries_factors (R : Type*) [CommRing R] {k : ℕ} (s : Finset (Fin k)) :
    IsUnit (∏ i ∈ s, (1 - PowerSeries.C (MvPolynomial.X i : MvPolynomial (Fin k) R) *
      PowerSeries.X * genSeries R k (k - 1))) :=
  IsUnit.prod_iff.mpr fun i _ ↦ PowerSeries.isUnit_iff_constantCoeff.mpr <| by
    simp [map_sub, map_mul, PowerSeries.constantCoeff_X]

private lemma mul_genSeries_factor_coeff (R : Type*) [CommRing R] {k : ℕ} (i : Fin k)
    (f : PowerSeries (MvPolynomial (Fin k) R)) (n : ℕ) (hn : 1 ≤ n) :
    PowerSeries.coeff n
        ((PowerSeries.C (MvPolynomial.X i : MvPolynomial (Fin k) R) * PowerSeries.X *
          genSeries R k (k - 1)) * f) =
      ∑ m : Fin n, PowerSeries.coeff m.val (genSeries R k (k - 1)) *
        MvPolynomial.X i * PowerSeries.coeff (n - 1 - m.val) f := by
  have hassoc :
      (PowerSeries.C (MvPolynomial.X i : MvPolynomial (Fin k) R) * PowerSeries.X *
        genSeries R k (k - 1)) * f =
      PowerSeries.X * (PowerSeries.C (MvPolynomial.X i : MvPolynomial (Fin k) R) *
        (genSeries R k (k - 1) * f)) := by ring
  have h1 : n = (n - 1) + 1 := by omega
  rw [hassoc, h1, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hsub : n - 1 - m.val = (n - 1 + 1) - 1 - m.val := by omega
  rw [← hsub]; ring

/-- Functional equation at `t = 0`:
`(1 - x_k z F_{k-1}) * F_0 = 1` for `1 ≤ k`. -/
theorem one_sub_mul_genSeries_zero (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    (1 - PowerSeries.C (MvPolynomial.X ⟨k - 1, by omega⟩ : MvPolynomial (Fin k) R) *
      PowerSeries.X * genSeries R k (k - 1)) * genSeries R k 0 = 1 := by
  ext1 n; rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [map_sub, map_mul, PowerSeries.constantCoeff_X]
  · rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one, ite_eq_right (by omega), sub_eq_zero,
      mul_genSeries_factor_coeff R ⟨k - 1, by omega⟩ (genSeries R k 0) n hn, coeff_genSeries]
    have h1 : (∑ p : GenDyckPath k 0 n, pathWeightMonomial R p) =
        ∑ x : Σ m : Fin n, GenDyckPath k (k - 1) m.val × GenDyckPath k 0 (n - 1 - m.val),
          pathWeightMonomial R ((decompZeroEquiv hk hn).symm x) := by
      symm; exact Fintype.sum_equiv (decompZeroEquiv hk hn).symm _ _ fun _ ↦ rfl
    rw [h1, Fintype.sum_sigma]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Fintype.sum_prod_type, coeff_genSeries, coeff_genSeries, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p_rest _ ↦ ?_
    rw [pathWeightMonomial_def, pathWeightMonomial_def, pathWeightMonomial_def,
      MvPolynomial.X, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial]
    have hexp : Finsupp.equivFunOnFinite.symm
          ((decompZeroEquiv hk hn).symm ⟨m, q, p_rest⟩).downStepCountMod =
        Finsupp.equivFunOnFinite.symm q.downStepCountMod +
          Finsupp.single ⟨k - 1, by omega⟩ 1 +
          Finsupp.equivFunOnFinite.symm p_rest.downStepCountMod := by
      ext r; rw [Finsupp.equivFunOnFinite_symm_apply_apply, downStepCountMod_decompZeroEquiv_symm]
      simp [Finsupp.single_apply, eq_comm (a := r)]
    rw [hexp]; ring

/-- Functional recurrence step for `1 ≤ t < k`:
`(1 - x_{k - t} z F_{k-1}) * F_t = F_{t - 1}`. -/
theorem one_sub_mul_genSeries_step (R : Type*) [CommRing R] {k t : ℕ}
    (ht0 : 1 ≤ t) (htk : t < k) :
    (1 - PowerSeries.C (MvPolynomial.X ⟨k - t - 1, by omega⟩ : MvPolynomial (Fin k) R) *
      PowerSeries.X * genSeries R k (k - 1)) * genSeries R k t = genSeries R k (t - 1) := by
  have hk : 1 ≤ k := by omega
  ext1 n; rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [map_sub, map_mul, PowerSeries.constantCoeff_X]
  · rw [sub_mul, one_mul, map_sub, sub_eq_iff_eq_add,
      mul_genSeries_factor_coeff R ⟨k - t - 1, by omega⟩ (genSeries R k t) n hn,
      coeff_genSeries, coeff_genSeries]
    have h1 : (∑ p : GenDyckPath k t n, pathWeightMonomial R p) =
        ∑ x : GenDyckPath k (t - 1) n ⊕
            (Σ m : Fin n, GenDyckPath k (k - 1) m.val × GenDyckPath k t (n - 1 - m.val)),
          pathWeightMonomial R ((decompStepEquiv ht0 htk n).symm x) := by
      symm; exact Fintype.sum_equiv (decompStepEquiv ht0 htk n).symm _ _ fun _ ↦ rfl
    rw [h1, Fintype.sum_sum_type]; congr 1
    · refine Finset.sum_congr rfl fun p₀ _ ↦ ?_; simp
    · rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← sum_shifted_pathWeightMonomial_pred R hk (cycShiftPerm hk (k - t)).symm m.val,
        Fintype.sum_prod_type, coeff_genSeries, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p_rest _ ↦ ?_
      rw [pathWeightMonomial_def, pathWeightMonomial_def, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
        finsupp_downStepCountMod_decompStepEquiv_inr]; ring_nf

private lemma filter_fin_range_succ {k t : ℕ} (ht0 : 1 ≤ t) (htk : t < k) :
    (Finset.univ.filter (fun i : Fin k ↦ k - t ≤ i.val + 1)) =
      insert ⟨k - t - 1, by omega⟩
        (Finset.univ.filter (fun i : Fin k ↦ k - (t - 1) ≤ i.val + 1)) := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

/-- **Equation (5)**: for `t < k`,
$F_t(\bar{x}) \prod_{i = k - t}^k (1 - z x_i F_{k-1}(\bar{x})) = 1$. -/
theorem genSeries_mul_prod_eq_one (R : Type*) [CommRing R] {k t : ℕ} (ht : t < k) :
    genSeries R k t *
        ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ k - t ≤ i.val + 1),
          (1 - PowerSeries.C (MvPolynomial.X i : MvPolynomial (Fin k) R) *
            PowerSeries.X * genSeries R k (k - 1)) = 1 := by
  induction t with
  | zero =>
    have hfilt : (Finset.univ.filter (fun i : Fin k ↦ k - 0 ≤ i.val + 1)) =
        {⟨k - 1, by omega⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hfilt, Finset.prod_singleton, mul_comm]; exact one_sub_mul_genSeries_zero R (by omega)
  | succ t ih =>
    have hnot : (⟨k - (t + 1) - 1, by omega⟩ : Fin k) ∉
        Finset.univ.filter (fun i : Fin k ↦ k - (t + 1 - 1) ≤ i.val + 1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [filter_fin_range_succ (by omega) ht, Finset.prod_insert hnot]
    have hrec := one_sub_mul_genSeries_step R (by omega : 1 ≤ t + 1) ht
    simp only [Nat.add_sub_cancel] at hrec ⊢
    rw [← mul_assoc, mul_comm (genSeries R k (t + 1)), hrec]; exact ih (by omega)

/-- Explicit inverse-product form of Equation (5):
$F_t(\bar{x}) = \prod_{i = k - t}^k (1 - z x_i F_{k-1}(\bar{x}))^{-1}$. -/
theorem genSeries_eq_prod_invOfUnit (R : Type*) [CommRing R] {k t : ℕ} (ht : t < k) :
    genSeries R k t =
      ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ k - t ≤ i.val + 1),
        PowerSeries.invOfUnit
          (1 - PowerSeries.C (MvPolynomial.X i : MvPolynomial (Fin k) R) *
            PowerSeries.X * genSeries R k (k - 1)) 1 := by
  set S := Finset.univ.filter (fun i : Fin k ↦ k - t ≤ i.val + 1)
  have hmul : (∏ i ∈ S, (1 - PowerSeries.C (MvPolynomial.X i : MvPolynomial (Fin k) R) *
      PowerSeries.X * genSeries R k (k - 1))) *
      (∏ i ∈ S, PowerSeries.invOfUnit
        (1 - PowerSeries.C (MvPolynomial.X i : MvPolynomial (Fin k) R) *
          PowerSeries.X * genSeries R k (k - 1)) 1) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦
      PowerSeries.mul_invOfUnit _ 1 (by simp [map_sub, map_mul, PowerSeries.constantCoeff_X])
  calc
    genSeries R k t = genSeries R k t * 1 := (mul_one _).symm
    _ = (genSeries R k t * ∏ i ∈ S, (1 - PowerSeries.C (MvPolynomial.X i : MvPolynomial (Fin k) R) *
          PowerSeries.X * genSeries R k (k - 1))) *
        ∏ i ∈ S, PowerSeries.invOfUnit
          (1 - PowerSeries.C (MvPolynomial.X i : MvPolynomial (Fin k) R) *
            PowerSeries.X * genSeries R k (k - 1)) 1 := by rw [mul_assoc, hmul]
    _ = ∏ i ∈ S, PowerSeries.invOfUnit
          (1 - PowerSeries.C (MvPolynomial.X i : MvPolynomial (Fin k) R) *
            PowerSeries.X * genSeries R k (k - 1)) 1 := by
        rw [genSeries_mul_prod_eq_one R ht, one_mul]

/-- **Equation (3)**: for `1 ≤ k`,
$F_{k-1}(\bar{x}) \prod_{i = 1}^k (1 - z x_i F_{k-1}(\bar{x})) = 1$. -/
theorem genSeries_pred_mul_prod_eq_one (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    genSeries R k (k - 1) *
        ∏ i : Fin k,
          (1 - PowerSeries.C (MvPolynomial.X i : MvPolynomial (Fin k) R) *
            PowerSeries.X * genSeries R k (k - 1)) = 1 := by
  have hfilt : (Finset.univ.filter (fun i : Fin k ↦ k - (k - 1) ≤ i.val + 1)) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have h := genSeries_mul_prod_eq_one R (by omega : k - 1 < k); rwa [hfilt] at h

/-- Explicit inverse-product form of Equation (3):
$F_{k-1}(\bar{x}) = \prod_{i = 1}^k (1 - z x_i F_{k-1}(\bar{x}))^{-1}$. -/
theorem genSeries_pred_eq_prod_invOfUnit (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    genSeries R k (k - 1) =
      ∏ i : Fin k,
        PowerSeries.invOfUnit
          (1 - PowerSeries.C (MvPolynomial.X i : MvPolynomial (Fin k) R) *
            PowerSeries.X * genSeries R k (k - 1)) 1 := by
  have hfilt : (Finset.univ.filter (fun i : Fin k ↦ k - (k - 1) ≤ i.val + 1)) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have h := genSeries_eq_prod_invOfUnit R (by omega : k - 1 < k); rwa [hfilt] at h

/-! ### Lagrange-inversion kernel series and substitution bridge -/

/-- Geometric factor $(1 - x_i s)^{-1} = \sum_{m \ge 0} x_i^m s^m$ as a univariate formal power
series over `MvPolynomial (Fin k) R`. -/
noncomputable def geomFactor (R : Type*) [CommRing R] {k : ℕ} (i : Fin k) :
    PowerSeries (MvPolynomial (Fin k) R) := PowerSeries.mk fun m ↦ MvPolynomial.X i ^ m

theorem geomFactor_def (R : Type*) [CommRing R] {k : ℕ} (i : Fin k) :
    geomFactor R i = PowerSeries.mk fun m ↦ MvPolynomial.X i ^ m := by rfl

@[simp, grind =]
theorem coeff_geomFactor (R : Type*) [CommRing R] {k : ℕ} (i : Fin k) (m : ℕ) :
    PowerSeries.coeff m (geomFactor R i) = MvPolynomial.X i ^ m := by simp [geomFactor_def]

@[simp, grind =]
theorem constantCoeff_geomFactor (R : Type*) [CommRing R] {k : ℕ} (i : Fin k) :
    PowerSeries.constantCoeff (geomFactor R i) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_geomFactor, pow_zero]

/-- Defining multiplicative inverse identity `(1 - C (X i) * X) * geomFactor R i = 1`. -/
theorem one_sub_mul_geomFactor (R : Type*) [CommRing R] {k : ℕ} (i : Fin k) :
    (1 - PowerSeries.C (MvPolynomial.X i : MvPolynomial (Fin k) R) * PowerSeries.X) *
      geomFactor R i = 1 := by
  ext1 m; rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [map_sub, map_mul, PowerSeries.constantCoeff_X]
  · have hm1 : m = (m - 1) + 1 := by omega
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one, ite_eq_right (by omega), sub_eq_zero,
      mul_assoc, PowerSeries.coeff_C_mul, hm1, PowerSeries.coeff_succ_X_mul, coeff_geomFactor,
      coeff_geomFactor]
    simp [pow_succ']

/-- Lagrange kernel $\Phi(s) = \prod_{i=1}^k (1 - x_i s)^{-1} \in
(R[x_1, \ldots, x_k])\llbracket s \rrbracket$. -/
noncomputable def lagrangeKernel (R : Type*) [CommRing R] (k : ℕ) :
    PowerSeries (MvPolynomial (Fin k) R) := ∏ i : Fin k, geomFactor R i

theorem lagrangeKernel_def (R : Type*) [CommRing R] (k : ℕ) :
    lagrangeKernel R k = ∏ i : Fin k, geomFactor R i := by rfl

@[simp, grind =]
theorem constantCoeff_lagrangeKernel (R : Type*) [CommRing R] (k : ℕ) :
    PowerSeries.constantCoeff (lagrangeKernel R k) = 1 := by simp [lagrangeKernel_def, map_prod]

/-- Upper-residue kernel $g_t(s) = \prod_{i = k - t}^k (1 - x_i s)^{-1} \in
(R[x_1, \ldots, x_k])\llbracket s \rrbracket$. -/
noncomputable def upperKernel (R : Type*) [CommRing R] (k t : ℕ) :
    PowerSeries (MvPolynomial (Fin k) R) :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ k - t ≤ i.val + 1), geomFactor R i

theorem upperKernel_def (R : Type*) [CommRing R] (k t : ℕ) :
    upperKernel R k t =
      ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ k - t ≤ i.val + 1), geomFactor R i := by rfl

@[simp, grind =]
theorem constantCoeff_upperKernel (R : Type*) [CommRing R] (k t : ℕ) :
    PowerSeries.constantCoeff (upperKernel R k t) = 1 := by simp [upperKernel_def, map_prod]

theorem upperKernel_pred {R : Type*} [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    upperKernel R k (k - 1) = lagrangeKernel R k := by
  have hfilt : (Finset.univ.filter (fun i : Fin k ↦ k - (k - 1) ≤ i.val + 1)) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  rw [upperKernel_def, lagrangeKernel_def, hfilt]

private lemma hasSubst_X_mul_genSeries (R : Type*) [CommRing R] (k t : ℕ) :
    PowerSeries.HasSubst (PowerSeries.X * genSeries R k t) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [PowerSeries.constantCoeff_X])

private lemma subst_one_sub_mul_geomFactor (R : Type*) [CommRing R] {k : ℕ} (i : Fin k) :
    (1 - PowerSeries.C (MvPolynomial.X i : MvPolynomial (Fin k) R) *
        PowerSeries.X * genSeries R k (k - 1)) *
      (geomFactor R i).subst (PowerSeries.X * genSeries R k (k - 1)) = 1 := by
  set y : PowerSeries (MvPolynomial (Fin k) R) := PowerSeries.X * genSeries R k (k - 1)
  have hy : PowerSeries.HasSubst y := hasSubst_X_mul_genSeries R k (k - 1)
  have hsubst := congrArg (PowerSeries.subst y) (one_sub_mul_geomFactor R i)
  rw [PowerSeries.subst_mul hy, PowerSeries.subst_sub hy, ← PowerSeries.coe_substAlgHom hy,
    map_one, PowerSeries.coe_substAlgHom hy, PowerSeries.subst_mul hy, PowerSeries.subst_C,
    PowerSeries.subst_X hy] at hsubst
  have heq : 1 - MvPowerSeries.C (MvPolynomial.X i) * y =
      1 - PowerSeries.C (MvPolynomial.X i : MvPolynomial (Fin k) R) *
        PowerSeries.X * genSeries R k (k - 1) := by
    change 1 - PowerSeries.C (MvPolynomial.X i) * y = _; simp [y, mul_assoc]
  rwa [heq] at hsubst

/-- Substitution bridge for Equation (5):
$F_t(\bar{x}) = g_t(z F_{k-1}(\bar{x}))$ for `t < k`. -/
theorem genSeries_eq_subst_upperKernel (R : Type*) [CommRing R] {k t : ℕ} (ht : t < k) :
    genSeries R k t =
      (upperKernel R k t).subst (PowerSeries.X * genSeries R k (k - 1)) := by
  set S := Finset.univ.filter (fun i : Fin k ↦ k - t ≤ i.val + 1)
  set y : PowerSeries (MvPolynomial (Fin k) R) := PowerSeries.X * genSeries R k (k - 1)
  have hy : PowerSeries.HasSubst y := hasSubst_X_mul_genSeries R k (k - 1)
  have hprod : (upperKernel R k t).subst y *
      ∏ i ∈ S, (1 - PowerSeries.C (MvPolynomial.X i : MvPolynomial (Fin k) R) *
        PowerSeries.X * genSeries R k (k - 1)) = 1 := by
    have hs : (upperKernel R k t).subst y = ∏ i ∈ S, (geomFactor R i).subst y := by
      rw [upperKernel_def, ← PowerSeries.coe_substAlgHom hy, map_prod]
    rw [hs, mul_comm, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ subst_one_sub_mul_geomFactor R i
  exact (isUnit_prod_genSeries_factors R S).mul_left_inj.mp
    ((genSeries_mul_prod_eq_one R ht).trans hprod.symm)

/-- Substitution bridge for Equation (3):
$z F_{k-1}(\bar{x}) = z \Phi(z F_{k-1}(\bar{x}))$ for `1 ≤ k`, matching
`PaperLib.Combinatorics.Analytic.LagrangeInversion`. -/
theorem X_mul_genSeries_pred_eq (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.X * genSeries R k (k - 1) =
      PowerSeries.X * (lagrangeKernel R k).subst (PowerSeries.X * genSeries R k (k - 1)) := by
  congr 1; rw [← upperKernel_pred hk]
  exact genSeries_eq_subst_upperKernel R (by omega : k - 1 < k)

end Papers.arxiv_2204_14023
