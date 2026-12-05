module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyeong Min Kim, "Toy model of particle
   scattering theory", arXiv:2211.09709 (v1), https://arxiv.org/abs/2211.09709. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09709.Model
public import Papers.arxiv_2211_09709.ContourDirect
public import Papers.arxiv_2211_09709.ResidueApplications
public import Mathlib.Algebra.BigOperators.Intervals

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.List.OfFn
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Perturbation Approximation for Non-Distinct Speeds (Section 6.1)

Formalization of Section 6.1 (*"Approximation method"*, Eqs. 6.1–6.2) of Kyeong Min Kim,
*"Toy model of particle scattering theory"*, `arXiv:2211.09709v1` (2022). All results are proved
under standard Lean axioms.

## Main declarations

- **Multiplicity speeds and contour representation**: `multiplicitySpeedList`,
  `multiplicitySigmaSpeed`, `multiplicityIntegrandT`, `multiplicityIntegrandW`,
  `multiplicityContourIntegralT`, `multiplicityContourIntegralW`.
- **Perturbation approximation**: `perturbedSpeedA`, `perturbedSpeedB`, `perturbedSpeedListA`,
  `perturbedSpeedListB`, `perturbedWinProb`, `exists_pos_perturbedSpeed_injective`,
  `perturbedDistinctRHS`, `perturbedDistinctGroupTerm`, `perturbedWinProb_eq_distinct`,
  `continuousAt_scatteringWinProb_ofFn`, `tendsto_perturbedWinProb`,
  `tendsto_perturbedContourIntegralW`.

## Source correspondence

- Section 6.1, Eq. (6.1): `multiplicitySpeedList`, `multiplicityIntegrandT`,
  `multiplicityIntegrandW`, `multiplicityContourIntegralT`, `multiplicityContourIntegralW`.
- Section 6.1, Eq. (6.2) & $\epsilon \to 0$ limit: `perturbedSpeedA`, `perturbedSpeedB`,
  `perturbedWinProb`, `perturbedDistinctRHS`, `perturbedWinProb_eq_distinct`,
  `tendsto_perturbedWinProb`, `tendsto_perturbedContourIntegralW`.

## Formalization Notes

None (in Section 6.1, the display for $b_{j, y_j}$ writes $b_j + x_i \epsilon$ instead of
$b_j + y_j \epsilon$, while the subsequent formula in Eq. 6.2 uses $(q + r)\epsilon$ for
$1 \le r \le y_j$, matching $b_{j,r} = b_j + r\epsilon$ in `perturbedSpeedB`).
-/

public section

open Complex Metric MeasureTheory Filter Topology
open scoped Real

namespace Papers.arxiv_2211_09709

noncomputable section

/-! ### Section 6.1: Multiplicity Speeds and Eq. (6.1) Contour Representation -/

/-- Flattened list of particle speeds containing `x i` copies of `a i` for each `i : Fin m`. -/
def multiplicitySpeedList {m : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ) : List ℝ :=
  (List.finRange m).flatMap fun i => List.replicate (x i) (a i)

/-- Definitional equation for `multiplicitySpeedList`. -/
theorem multiplicitySpeedList_def {m : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ) :
    multiplicitySpeedList a x =
      (List.finRange m).flatMap fun i => List.replicate (x i) (a i) := by
  rw [multiplicitySpeedList]

/-- Length of `multiplicitySpeedList a x` equals `∑ i, x i`. -/
@[simp]
theorem multiplicitySpeedList_length {m : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ) :
    (multiplicitySpeedList a x).length = ∑ i : Fin m, x i := by
  rw [multiplicitySpeedList_def, List.length_flatMap]
  simp [Fin.sum_univ_def]

/-- Membership characterization for `multiplicitySpeedList`. -/
@[simp]
theorem mem_multiplicitySpeedList {m : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ) (v : ℝ) :
    v ∈ multiplicitySpeedList a x ↔ ∃ i : Fin m, x i ≠ 0 ∧ v = a i := by
  rw [multiplicitySpeedList_def, List.mem_flatMap]
  simp [List.mem_replicate, and_comm]

/-- Positivity of all entries in `multiplicitySpeedList a x` when `∀ i, 0 < a i`. -/
theorem multiplicitySpeedList_pos {m : ℕ} {a : Fin m → ℝ} (x : Fin m → ℕ)
    (ha : ∀ i, 0 < a i) : ∀ v ∈ multiplicitySpeedList a x, 0 < v := by
  intro v hv
  obtain ⟨i, _, rfl⟩ := (mem_multiplicitySpeedList a x v).mp hv
  exact ha i

/-- When all multiplicities equal `1`, `multiplicitySpeedList a (fun _ => 1)` equals
`List.ofFn a`. -/
theorem multiplicitySpeedList_const_one {m : ℕ} (a : Fin m → ℝ) :
    multiplicitySpeedList a (fun _ => 1) = List.ofFn a := by
  have h : ∀ l : List (Fin m), (l.flatMap fun i => [a i]) = l.map a := fun l => by
    induction l <;> simp [*]
  rw [multiplicitySpeedList_def, List.ofFn_eq_map]
  simpa [List.replicate_one] using h (List.finRange m)

/-- Indexed speed vector of length `∑ i, x i` repeating `a i` with multiplicity `x i`. -/
def multiplicitySigmaSpeed {m : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ) :
    Fin (∑ i : Fin m, x i) → ℝ :=
  fun k => a (finSigmaFinEquiv.symm k).1

/-- Definitional equation for `multiplicitySigmaSpeed`. -/
theorem multiplicitySigmaSpeed_def {m : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ) :
    multiplicitySigmaSpeed a x = fun k => a (finSigmaFinEquiv.symm k).1 := by rfl

/-- Evaluation of `multiplicitySigmaSpeed` at a sigma-encoded index. -/
@[simp]
theorem multiplicitySigmaSpeed_apply {m : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ)
    (p : (i : Fin m) × Fin (x i)) :
    multiplicitySigmaSpeed a x (finSigmaFinEquiv p) = a p.1 := by
  rw [multiplicitySigmaSpeed_def]
  simp

/-- Positivity of `multiplicitySigmaSpeed a x` when `∀ i, 0 < a i`. -/
theorem multiplicitySigmaSpeed_pos {m : ℕ} {a : Fin m → ℝ} (x : Fin m → ℕ)
    (ha : ∀ i, 0 < a i) : ∀ k, 0 < multiplicitySigmaSpeed a x k := by
  intro k
  rw [multiplicitySigmaSpeed_def]
  exact ha (finSigmaFinEquiv.symm k).1

private lemma count_flatMap {α β : Type*} [DecidableEq β] (l : List α) (f : α → List β) (z : β) :
    (l.flatMap f).count z = (l.map fun i => (f i).count z).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.count_append, ih]

private lemma count_ofFn_eq_sum_ite {M : ℕ} (f : Fin M → ℝ) (z : ℝ) :
    (List.ofFn f).count z = ∑ k : Fin M, if f k = z then 1 else 0 := by
  classical
  induction M with
  | zero => simp
  | succ M ih =>
      rw [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih (fun i => f i.succ)]
      by_cases h : f 0 = z <;> simp [h, add_comm]

/-- `multiplicitySpeedList a x` is a permutation of `List.ofFn (multiplicitySigmaSpeed a x)`. -/
theorem multiplicitySpeedList_perm_ofFn {m : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ) :
    (multiplicitySpeedList a x).Perm (List.ofFn (multiplicitySigmaSpeed a x)) := by
  classical
  rw [List.perm_iff_count]
  intro z
  rw [multiplicitySpeedList_def, count_flatMap, ← Fin.sum_univ_def, count_ofFn_eq_sum_ite]
  have hL : (∑ i : Fin m, (List.replicate (x i) (a i)).count z) =
      ∑ i : Fin m, if a i = z then x i else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [List.count_replicate, beq_iff_eq]
  have hR : (∑ k : Fin (∑ i : Fin m, x i), if multiplicitySigmaSpeed a x k = z then 1 else 0) =
      ∑ i : Fin m, if a i = z then x i else 0 := by
    rw [← Fintype.sum_equiv finSigmaFinEquiv
      (fun p => if a p.1 = z then 1 else 0) _
      (fun p => by simp),
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  exact hL.trans hR.symm

/-- Multiplicity contour integrand in the `t`-plane. -/
def multiplicityIntegrandT {m n : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ)
    (b : Fin n → ℝ) (y : Fin n → ℕ) (t : ℂ) : ℂ :=
  (∏ i : Fin m, (1 / (1 + Complex.I * a i * t)) ^ x i) *
    (∏ j : Fin n, (1 / (1 - Complex.I * b j * t)) ^ y j) * (1 / t)

/-- Definitional equation for `multiplicityIntegrandT`. -/
theorem multiplicityIntegrandT_def {m n : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ)
    (b : Fin n → ℝ) (y : Fin n → ℕ) (t : ℂ) :
    multiplicityIntegrandT a x b y t =
      (∏ i : Fin m, (1 / (1 + Complex.I * a i * t)) ^ x i) *
        (∏ j : Fin n, (1 / (1 - Complex.I * b j * t)) ^ y j) * (1 / t) := by
  rw [multiplicityIntegrandT]

/-- Multiplicity contour integrand in the rotated `w`-plane (`w = -I * t`). -/
def multiplicityIntegrandW {m n : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ)
    (b : Fin n → ℝ) (y : Fin n → ℕ) (w : ℂ) : ℂ :=
  (∏ i : Fin m, (1 / (1 - a i * w)) ^ x i) *
    (∏ j : Fin n, (1 / (1 + b j * w)) ^ y j) * (1 / w)

/-- Definitional equation for `multiplicityIntegrandW`. -/
theorem multiplicityIntegrandW_def {m n : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ)
    (b : Fin n → ℝ) (y : Fin n → ℕ) (w : ℂ) :
    multiplicityIntegrandW a x b y w =
      (∏ i : Fin m, (1 / (1 - a i * w)) ^ x i) *
        (∏ j : Fin n, (1 / (1 + b j * w)) ^ y j) * (1 / w) := by
  rw [multiplicityIntegrandW]

private lemma prod_sigma_const {m : ℕ} (x : Fin m → ℕ) (g : Fin m → ℂ) :
    (∏ k : Fin (∑ i : Fin m, x i), g (finSigmaFinEquiv.symm k).1) =
      ∏ i : Fin m, g i ^ x i := by
  rw [← Fintype.prod_equiv finSigmaFinEquiv (fun p : (i : Fin m) × Fin (x i) => g p.1) _
    (fun p => by simp)]
  rw [Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun i _ => by simp

theorem directIntegrandT_multiplicitySigmaSpeed {m n : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ)
    (b : Fin n → ℝ) (y : Fin n → ℕ) (t : ℂ) :
    directIntegrandT (multiplicitySigmaSpeed a x) (multiplicitySigmaSpeed b y) t =
      multiplicityIntegrandT a x b y t := by
  rw [directIntegrandT_def, multiplicityIntegrandT_def]
  simp_rw [multiplicitySigmaSpeed_def]
  rw [prod_sigma_const x (fun i => 1 / (1 + Complex.I * a i * t)),
    prod_sigma_const y (fun j => 1 / (1 - Complex.I * b j * t))]

theorem directIntegrandW_multiplicitySigmaSpeed {m n : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ)
    (b : Fin n → ℝ) (y : Fin n → ℕ) (w : ℂ) :
    directIntegrandW (multiplicitySigmaSpeed a x) (multiplicitySigmaSpeed b y) w =
      multiplicityIntegrandW a x b y w := by
  rw [directIntegrandW_def, multiplicityIntegrandW_def]
  simp_rw [multiplicitySigmaSpeed_def]
  rw [prod_sigma_const x (fun i => 1 / (1 - a i * w)),
    prod_sigma_const y (fun j => 1 / (1 + b j * w))]

private lemma isAPoleCircleT_sigma {m n : ℕ} {a : Fin m → ℝ} {x : Fin m → ℕ}
    {b : Fin n → ℝ} {y : Fin n → ℕ} {c : ℂ} {R : ℝ} (hc : IsAPoleCircleT a b c R) :
    IsAPoleCircleT (multiplicitySigmaSpeed a x) (multiplicitySigmaSpeed b y) c R := by
  rw [IsAPoleCircleT_def] at hc ⊢
  refine ⟨hc.1, fun k => ?_, hc.2.2.1, fun l => ?_⟩
  · simpa [multiplicitySigmaSpeed_def] using hc.2.1 (finSigmaFinEquiv.symm k).1
  · simpa [multiplicitySigmaSpeed_def] using hc.2.2.2 (finSigmaFinEquiv.symm l).1

private lemma isAPoleCircleW_sigma {m n : ℕ} {a : Fin m → ℝ} {x : Fin m → ℕ}
    {b : Fin n → ℝ} {y : Fin n → ℕ} {c : ℂ} {R : ℝ} (hc : IsAPoleCircleW a b c R) :
    IsAPoleCircleW (multiplicitySigmaSpeed a x) (multiplicitySigmaSpeed b y) c R := by
  rw [IsAPoleCircleW_def] at hc ⊢
  refine ⟨hc.1, fun k => ?_, hc.2.2.1, fun l => ?_⟩
  · simpa [multiplicitySigmaSpeed_def] using hc.2.1 (finSigmaFinEquiv.symm k).1
  · simpa [multiplicitySigmaSpeed_def] using hc.2.2.2 (finSigmaFinEquiv.symm l).1

/-- Contour-integral formula in the `t`-plane for `scatteringWinProb` with group multiplicities
`x` and `y` over any `A`-pole enclosing circle `C(c, R)`. -/
theorem multiplicityContourIntegralT {m n : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ)
    (b : Fin n → ℝ) (y : Fin n → ℕ)
    (hx : 0 < ∑ i : Fin m, x i) (hy : 0 < ∑ j : Fin n, y j)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    {c : ℂ} {R : ℝ} (hc : IsAPoleCircleT a b c R) :
    (scatteringWinProb (multiplicitySpeedList a x) (multiplicitySpeedList b y) : ℂ) =
      -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∮ t in C(c, R), multiplicityIntegrandT a x b y t := by
  have hperm := scatteringWinProb_perm
    (multiplicitySpeedList_perm_ofFn a x) (multiplicitySpeedList_perm_ofFn b y)
    (multiplicitySpeedList_pos x ha) (multiplicitySpeedList_pos y hb)
  have hint := contourIntegralT_eq_scatteringWinProb hx hy
    (multiplicitySigmaSpeed a x) (multiplicitySigmaSpeed b y)
    (multiplicitySigmaSpeed_pos x ha) (multiplicitySigmaSpeed_pos y hb)
    (isAPoleCircleT_sigma hc)
  rw [hperm, ← hint]
  simp_rw [directIntegrandT_multiplicitySigmaSpeed]

/-- Rotated contour-integral formula in the `w`-plane for `scatteringWinProb` with group
multiplicities `x` and `y`. -/
theorem multiplicityContourIntegralW {m n : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ)
    (b : Fin n → ℝ) (y : Fin n → ℕ)
    (hx : 0 < ∑ i : Fin m, x i) (hy : 0 < ∑ j : Fin n, y j)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    {c : ℂ} {R : ℝ} (hc : IsAPoleCircleW a b c R) :
    (scatteringWinProb (multiplicitySpeedList a x) (multiplicitySpeedList b y) : ℂ) =
      -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∮ w in C(c, R), multiplicityIntegrandW a x b y w := by
  have hperm := scatteringWinProb_perm
    (multiplicitySpeedList_perm_ofFn a x) (multiplicitySpeedList_perm_ofFn b y)
    (multiplicitySpeedList_pos x ha) (multiplicitySpeedList_pos y hb)
  have hint := contourIntegralW_eq_scatteringWinProb hx hy
    (multiplicitySigmaSpeed a x) (multiplicitySigmaSpeed b y)
    (multiplicitySigmaSpeed_pos x ha) (multiplicitySigmaSpeed_pos y hb)
    (isAPoleCircleW_sigma hc)
  rw [hperm, ← hint]
  simp_rw [directIntegrandW_multiplicitySigmaSpeed]

/-! ### Section 6.1: Perturbed Speeds, Eq. (6.2), and `ε → 0⁺` Limit -/

/-- Perturbed type-`A` speeds `a_{i, q} = a_i + q * ε` for `1 ≤ q ≤ x_i`. -/
def perturbedSpeedA {m : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ) (ε : ℝ) :
    (i : Fin m) × Fin (x i) → ℝ :=
  fun p => a p.1 + (p.2.1 + 1 : ℝ) * ε

/-- Definitional equation for `perturbedSpeedA`. -/
theorem perturbedSpeedA_def {m : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ) (ε : ℝ) :
    perturbedSpeedA a x ε = fun p => a p.1 + (p.2.1 + 1 : ℝ) * ε := by rfl

/-- Evaluation of `perturbedSpeedA` at `⟨i, q⟩`. -/
@[simp]
theorem perturbedSpeedA_apply {m : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ) (ε : ℝ)
    (i : Fin m) (q : Fin (x i)) :
    perturbedSpeedA a x ε ⟨i, q⟩ = a i + (q.1 + 1 : ℝ) * ε := by
  rw [perturbedSpeedA_def]

/-- Perturbed type-`B` speeds `b_{j, r} = b_j + r * ε` for `1 ≤ r ≤ y_j`. -/
def perturbedSpeedB {n : ℕ} (b : Fin n → ℝ) (y : Fin n → ℕ) (ε : ℝ) :
    (j : Fin n) × Fin (y j) → ℝ :=
  fun p => b p.1 + (p.2.1 + 1 : ℝ) * ε

/-- Definitional equation for `perturbedSpeedB`. -/
theorem perturbedSpeedB_def {n : ℕ} (b : Fin n → ℝ) (y : Fin n → ℕ) (ε : ℝ) :
    perturbedSpeedB b y ε = fun p => b p.1 + (p.2.1 + 1 : ℝ) * ε := by rfl

/-- Evaluation of `perturbedSpeedB` at `⟨j, r⟩`. -/
@[simp]
theorem perturbedSpeedB_apply {n : ℕ} (b : Fin n → ℝ) (y : Fin n → ℕ) (ε : ℝ)
    (j : Fin n) (r : Fin (y j)) :
    perturbedSpeedB b y ε ⟨j, r⟩ = b j + (r.1 + 1 : ℝ) * ε := by
  rw [perturbedSpeedB_def]

/-- Flattened list of perturbed type-`A` speeds. -/
def perturbedSpeedListA {m : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ) (ε : ℝ) : List ℝ :=
  (List.finRange m).flatMap fun i => List.ofFn fun q : Fin (x i) => a i + (q.1 + 1 : ℝ) * ε

/-- Definitional equation for `perturbedSpeedListA`. -/
theorem perturbedSpeedListA_def {m : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ) (ε : ℝ) :
    perturbedSpeedListA a x ε =
      (List.finRange m).flatMap fun i =>
        List.ofFn fun q : Fin (x i) => a i + (q.1 + 1 : ℝ) * ε := by
  rw [perturbedSpeedListA]

/-- At `ε = 0`, `perturbedSpeedListA` reduces to `multiplicitySpeedList`. -/
@[simp]
theorem perturbedSpeedListA_zero {m : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ) :
    perturbedSpeedListA a x 0 = multiplicitySpeedList a x := by
  rw [perturbedSpeedListA_def, multiplicitySpeedList_def]
  simp [List.ofFn_const]

/-- Flattened list of perturbed type-`B` speeds. -/
def perturbedSpeedListB {n : ℕ} (b : Fin n → ℝ) (y : Fin n → ℕ) (ε : ℝ) : List ℝ :=
  (List.finRange n).flatMap fun j => List.ofFn fun r : Fin (y j) => b j + (r.1 + 1 : ℝ) * ε

/-- Definitional equation for `perturbedSpeedListB`. -/
theorem perturbedSpeedListB_def {n : ℕ} (b : Fin n → ℝ) (y : Fin n → ℕ) (ε : ℝ) :
    perturbedSpeedListB b y ε =
      (List.finRange n).flatMap fun j =>
        List.ofFn fun r : Fin (y j) => b j + (r.1 + 1 : ℝ) * ε := by
  rw [perturbedSpeedListB]

/-- At `ε = 0`, `perturbedSpeedListB` reduces to `multiplicitySpeedList`. -/
@[simp]
theorem perturbedSpeedListB_zero {n : ℕ} (b : Fin n → ℝ) (y : Fin n → ℕ) :
    perturbedSpeedListB b y 0 = multiplicitySpeedList b y := by
  rw [perturbedSpeedListB_def, multiplicitySpeedList_def]
  simp [List.ofFn_const]

private lemma perturbedSpeedList_perm_ofFn {m : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ) (ε : ℝ) :
    (perturbedSpeedListA a x ε).Perm
      (List.ofFn (fun k : Fin (∑ i : Fin m, x i) =>
        perturbedSpeedA a x ε (finSigmaFinEquiv.symm k))) := by
  classical
  rw [List.perm_iff_count]
  intro z
  rw [perturbedSpeedListA_def, count_flatMap, ← Fin.sum_univ_def, count_ofFn_eq_sum_ite]
  rw [← Fintype.sum_equiv finSigmaFinEquiv
    (fun p => if perturbedSpeedA a x ε p = z then 1 else 0) _ (fun p => by simp),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [count_ofFn_eq_sum_ite]
  simp only [perturbedSpeedA_apply]

private lemma perturbedSpeedListB_perm_ofFn {n : ℕ} (b : Fin n → ℝ) (y : Fin n → ℕ) (ε : ℝ) :
    (perturbedSpeedListB b y ε).Perm
      (List.ofFn (fun k : Fin (∑ j : Fin n, y j) =>
        perturbedSpeedB b y ε (finSigmaFinEquiv.symm k))) :=
  perturbedSpeedList_perm_ofFn b y ε

/-- Perturbed scattering win probability `P(A wins)` with variation parameter `ε`. -/
def perturbedWinProb {m n : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ)
    (b : Fin n → ℝ) (y : Fin n → ℕ) (ε : ℝ) : ℝ :=
  scatteringWinProb (perturbedSpeedListA a x ε) (perturbedSpeedListB b y ε)

/-- Definitional equation for `perturbedWinProb`. -/
theorem perturbedWinProb_def {m n : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ)
    (b : Fin n → ℝ) (y : Fin n → ℕ) (ε : ℝ) :
    perturbedWinProb a x b y ε =
      scatteringWinProb (perturbedSpeedListA a x ε) (perturbedSpeedListB b y ε) := by
  rw [perturbedWinProb]

/-- At `ε = 0`, `perturbedWinProb` equals the unperturbed multiplicity win probability. -/
@[simp]
theorem perturbedWinProb_zero {m n : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ)
    (b : Fin n → ℝ) (y : Fin n → ℕ) :
    perturbedWinProb a x b y 0 =
      scatteringWinProb (multiplicitySpeedList a x) (multiplicitySpeedList b y) := by
  rw [perturbedWinProb_def, perturbedSpeedListA_zero, perturbedSpeedListB_zero]

/-- Positivity of perturbed type-`A` speeds for `0 ≤ ε`. -/
theorem perturbedSpeedA_pos {m : ℕ} {a : Fin m → ℝ} (x : Fin m → ℕ)
    (ha : ∀ i, 0 < a i) {ε : ℝ} (hε : 0 ≤ ε) (p : (i : Fin m) × Fin (x i)) :
    0 < perturbedSpeedA a x ε p := by
  rw [perturbedSpeedA_def]
  have h1 : 0 ≤ (p.2.1 + 1 : ℝ) * ε := mul_nonneg (by positivity) hε
  linarith [ha p.1]

/-- Positivity of perturbed type-`B` speeds for `0 ≤ ε`. -/
theorem perturbedSpeedB_pos {n : ℕ} {b : Fin n → ℝ} (y : Fin n → ℕ)
    (hb : ∀ j, 0 < b j) {ε : ℝ} (hε : 0 ≤ ε) (p : (j : Fin n) × Fin (y j)) :
    0 < perturbedSpeedB b y ε p :=
  perturbedSpeedA_pos y hb hε p

private lemma exists_ball_perturbedSpeed_pos {m : ℕ} {a : Fin m → ℝ} (x : Fin m → ℕ)
    (ha : ∀ i, 0 < a i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {ε : ℝ}, |ε| < δ →
      ∀ p : (i : Fin m) × Fin (x i), 0 < perturbedSpeedA a x ε p := by
  rcases m with _ | m'
  · exact ⟨1, one_pos, fun _ p => Fin.elim0 p.1⟩
  · let a_min : ℝ := Finset.univ.inf' Finset.univ_nonempty a
    have ha_min : 0 < a_min := by
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty a
      dsimp only [a_min]
      rw [hi₀]
      exact ha i₀
    let M : ℝ := (Finset.univ.sup x : ℕ) + 1
    have hM_pos : 0 < M := by positivity
    refine ⟨a_min / M, div_pos ha_min hM_pos, fun {ε} hε p => ?_⟩
    rw [perturbedSpeedA_def]
    have hle : (p.2.1 + 1 : ℝ) ≤ M := by
      have hp : p.2.1 < Finset.univ.sup x :=
        Nat.lt_of_lt_of_le p.2.2 (Finset.le_sup (f := x) (Finset.mem_univ p.1))
      dsimp only [M]
      exact_mod_cast Nat.add_le_add_right hp.le 1
    have hεM : M * |ε| < a_min := by
      have := (lt_div_iff₀ hM_pos).mp hε
      linarith
    have hmul : |(p.2.1 + 1 : ℝ) * ε| < a_min := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < p.2.1 + 1)]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (abs_nonneg ε)) hεM
    have ha_le : a_min ≤ a p.1 := Finset.inf'_le a (Finset.mem_univ p.1)
    linarith [(abs_lt.mp hmul).1]

private lemma perturbedSpeedListA_pos {m : ℕ} {a : Fin m → ℝ} (x : Fin m → ℕ)
    (ha : ∀ i, 0 < a i) {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ v ∈ perturbedSpeedListA a x ε, 0 < v := by
  intro v hv
  have hperm := (perturbedSpeedList_perm_ofFn a x ε).mem_iff.mp hv
  obtain ⟨k, _, rfl⟩ := List.mem_ofFn.mp hperm
  exact perturbedSpeedA_pos x ha hε (finSigmaFinEquiv.symm k)

private lemma perturbedSpeedListB_pos {n : ℕ} {b : Fin n → ℝ} (y : Fin n → ℕ)
    (hb : ∀ j, 0 < b j) {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ v ∈ perturbedSpeedListB b y ε, 0 < v :=
  perturbedSpeedListA_pos y hb hε

/-- Injectivity of `perturbedSpeedA a x ε` for `0 < ε` below `sep / (max_mult + 1)`. -/
theorem perturbedSpeedA_injective {m : ℕ} {a : Fin m → ℝ} (x : Fin m → ℕ)
    {sep ε : ℝ} (hsep : ∀ i k : Fin m, i ≠ k → sep ≤ |a i - a k|)
    (hε0 : 0 < ε) (hε1 : ((Finset.univ.sup x : ℕ) + 1 : ℝ) * ε ≤ sep) :
    Function.Injective (perturbedSpeedA a x ε) := by
  intro p₁ p₂ heq
  rw [perturbedSpeedA_def] at heq
  dsimp only at heq
  by_cases hik : p₁.1 = p₂.1
  · obtain ⟨i₁, q₁⟩ := p₁
    obtain ⟨i₂, q₂⟩ := p₂
    dsimp only at hik heq
    subst hik
    have hq : (q₁.1 + 1 : ℝ) * ε = (q₂.1 + 1 : ℝ) * ε := by linarith
    have hq12 : (q₁.1 + 1 : ℝ) = q₂.1 + 1 := mul_right_cancel₀ hε0.ne' hq
    have hval : q₁.1 = q₂.1 := by exact_mod_cast add_right_cancel hq12
    exact congrArg (Sigma.mk i₁) (Fin.ext hval)
  · have hdiff : a p₁.1 - a p₂.1 = ((p₂.2.1 : ℝ) - p₁.2.1) * ε := by linarith
    have hlt1 : (p₁.2.1 : ℝ) < (Finset.univ.sup x : ℕ) := by
      exact_mod_cast Nat.lt_of_lt_of_le p₁.2.2 (Finset.le_sup (f := x) (Finset.mem_univ p₁.1))
    have hlt2 : (p₂.2.1 : ℝ) < (Finset.univ.sup x : ℕ) := by
      exact_mod_cast Nat.lt_of_lt_of_le p₂.2.2 (Finset.le_sup (f := x) (Finset.mem_univ p₂.1))
    have habs : |(p₂.2.1 : ℝ) - p₁.2.1| < ((Finset.univ.sup x : ℕ) + 1 : ℝ) := by
      rw [abs_lt]
      constructor <;> linarith [show (0 : ℝ) ≤ p₁.2.1 from Nat.cast_nonneg _,
        show (0 : ℝ) ≤ p₂.2.1 from Nat.cast_nonneg _]
    have hmul : |(p₂.2.1 : ℝ) - p₁.2.1| * ε < sep :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right habs hε0) hε1
    have hsep_ik := hsep p₁.1 p₂.1 hik
    rw [hdiff, abs_mul, abs_of_pos hε0] at hsep_ik
    linarith

/-- Injectivity of `perturbedSpeedB b y ε` for `0 < ε` below `sep / (max_mult + 1)`. -/
theorem perturbedSpeedB_injective {n : ℕ} {b : Fin n → ℝ} (y : Fin n → ℕ)
    {sep ε : ℝ} (hsep : ∀ j l : Fin n, j ≠ l → sep ≤ |b j - b l|)
    (hε0 : 0 < ε) (hε1 : ((Finset.univ.sup y : ℕ) + 1 : ℝ) * ε ≤ sep) :
    Function.Injective (perturbedSpeedB b y ε) :=
  perturbedSpeedA_injective y hsep hε0 hε1

/-- Existence of a positive perturbation threshold `δ > 0` ensuring injectivity of
`perturbedSpeedA a x ε` for all `0 < ε < δ`. -/
theorem exists_pos_perturbedSpeed_injective {m : ℕ} {a : Fin m → ℝ} (x : Fin m → ℕ)
    (ha_inj : Function.Injective a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {ε : ℝ}, 0 < ε → ε < δ →
      Function.Injective (perturbedSpeedA a x ε) := by
  let pairs : Finset (Fin m × Fin m) := Finset.univ.filter fun p => p.1 ≠ p.2
  by_cases hp : pairs.Nonempty
  · let sep : ℝ := pairs.inf' hp fun p => |a p.1 - a p.2|
    have hsep_pos : 0 < sep := by
      obtain ⟨p₀, hp₀, hp₀_eq⟩ := Finset.exists_mem_eq_inf' hp fun p => |a p.1 - a p.2|
      dsimp only [sep]
      rw [hp₀_eq]
      have hne : p₀.1 ≠ p₀.2 := (Finset.mem_filter.mp hp₀).2
      exact abs_pos.mpr (sub_ne_zero.mpr (fun h => hne (ha_inj h)))
    let M : ℝ := (Finset.univ.sup x : ℕ) + 1
    have hM_pos : 0 < M := by positivity
    refine ⟨sep / M, div_pos hsep_pos hM_pos, fun {ε} hε0 hεδ => ?_⟩
    refine perturbedSpeedA_injective x (sep := sep) (fun i k hik => ?_) hε0 ?_
    · exact Finset.inf'_le (fun p : Fin m × Fin m => |a p.1 - a p.2|)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, k), hik⟩)
    · have := (lt_div_iff₀ hM_pos).mp hεδ
      dsimp only [M] at this
      linarith
  · refine ⟨1, one_pos, fun {ε} hε0 _ => ?_⟩
    refine perturbedSpeedA_injective x (sep := (Finset.univ.sup x + 1 : ℝ) * ε)
      (fun i k hik => ?_) hε0 le_rfl
    exfalso
    exact hp ⟨(i, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩⟩

/-- Closed-form distinct-speeds RHS for the perturbed system at parameter `ε`. -/
def perturbedDistinctRHS {m n : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ)
    (b : Fin n → ℝ) (y : Fin n → ℕ) (ε : ℝ) : ℝ :=
  ∑ i : Fin m, ∑ q ∈ Finset.Icc 1 (x i),
    (∏ u ∈ (Finset.Icc 1 (x i)).erase q,
      (a i + (q : ℝ) * ε) / (((q : ℝ) - u) * ε)) *
    (∏ k ∈ Finset.univ.erase i, ∏ s ∈ Finset.Icc 1 (x k),
      (a i + (q : ℝ) * ε) / (a i - a k + ((q : ℝ) - s) * ε)) *
    (∏ j : Fin n, ∏ r ∈ Finset.Icc 1 (y j),
      (a i + (q : ℝ) * ε) / (a i + b j + ((q : ℝ) + r) * ε))

/-- Definitional equation for `perturbedDistinctRHS`. -/
theorem perturbedDistinctRHS_def {m n : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ)
    (b : Fin n → ℝ) (y : Fin n → ℕ) (ε : ℝ) :
    perturbedDistinctRHS a x b y ε =
      ∑ i : Fin m, ∑ q ∈ Finset.Icc 1 (x i),
        (∏ u ∈ (Finset.Icc 1 (x i)).erase q,
          (a i + (q : ℝ) * ε) / (((q : ℝ) - u) * ε)) *
        (∏ k ∈ Finset.univ.erase i, ∏ s ∈ Finset.Icc 1 (x k),
          (a i + (q : ℝ) * ε) / (a i - a k + ((q : ℝ) - s) * ε)) *
        (∏ j : Fin n, ∏ r ∈ Finset.Icc 1 (y j),
          (a i + (q : ℝ) * ε) / (a i + b j + ((q : ℝ) + r) * ε)) := by
  rw [perturbedDistinctRHS]

/-- Contribution of the `i`-th speed group to `perturbedDistinctRHS` at parameter `ε`. -/
def perturbedDistinctGroupTerm {m n : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ)
    (b : Fin n → ℝ) (y : Fin n → ℕ) (i : Fin m) (ε : ℝ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 (x i),
    (∏ u ∈ (Finset.Icc 1 (x i)).erase q,
      (a i + (q : ℝ) * ε) / (((q : ℝ) - u) * ε)) *
    (∏ k ∈ Finset.univ.erase i, ∏ s ∈ Finset.Icc 1 (x k),
      (a i + (q : ℝ) * ε) / (a i - a k + ((q : ℝ) - s) * ε)) *
    (∏ j : Fin n, ∏ r ∈ Finset.Icc 1 (y j),
      (a i + (q : ℝ) * ε) / (a i + b j + ((q : ℝ) + r) * ε))

/-- Definitional equation for `perturbedDistinctGroupTerm`. -/
theorem perturbedDistinctGroupTerm_def {m n : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ)
    (b : Fin n → ℝ) (y : Fin n → ℕ) (i : Fin m) (ε : ℝ) :
    perturbedDistinctGroupTerm a x b y i ε =
      ∑ q ∈ Finset.Icc 1 (x i),
        (∏ u ∈ (Finset.Icc 1 (x i)).erase q,
          (a i + (q : ℝ) * ε) / (((q : ℝ) - u) * ε)) *
        (∏ k ∈ Finset.univ.erase i, ∏ s ∈ Finset.Icc 1 (x k),
          (a i + (q : ℝ) * ε) / (a i - a k + ((q : ℝ) - s) * ε)) *
        (∏ j : Fin n, ∏ r ∈ Finset.Icc 1 (y j),
          (a i + (q : ℝ) * ε) / (a i + b j + ((q : ℝ) + r) * ε)) := by
  rw [perturbedDistinctGroupTerm]

/-- Decomposition of `perturbedDistinctRHS` as the sum of `perturbedDistinctGroupTerm` over `i`. -/
theorem perturbedDistinctRHS_eq_sum_groupTerm {m n : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ)
    (b : Fin n → ℝ) (y : Fin n → ℕ) (ε : ℝ) :
    perturbedDistinctRHS a x b y ε = ∑ i : Fin m, perturbedDistinctGroupTerm a x b y i ε := by
  rw [perturbedDistinctRHS_def]
  exact Finset.sum_congr rfl fun i _ => (perturbedDistinctGroupTerm_def a x b y i ε).symm

private lemma prod_fin_eq_prod_Icc {N : ℕ} (f : ℕ → ℝ) :
    (∏ r : Fin N, f (r.1 + 1)) = ∏ r ∈ Finset.Icc 1 N, f r := by
  refine Finset.prod_bij (fun r _ => r.1 + 1)
    (fun r _ => Finset.mem_Icc.mpr ⟨Nat.succ_pos _, r.2⟩)
    (fun r₁ _ r₂ _ h => Fin.ext (Nat.succ.inj h))
    (fun r hr => by
      obtain ⟨hr1, hrN⟩ := Finset.mem_Icc.mp hr
      exact ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩)
    (fun _ _ => rfl)

private lemma prod_erase_fin_eq_prod_erase_Icc {N : ℕ} (q : Fin N) (f : ℕ → ℝ) :
    (∏ u ∈ Finset.univ.erase q, f (u.1 + 1)) =
      ∏ u ∈ (Finset.Icc 1 N).erase (q.1 + 1), f u := by
  refine Finset.prod_bij (fun u _ => u.1 + 1)
    (fun u hu => Finset.mem_erase.mpr
      ⟨fun h => Finset.ne_of_mem_erase hu (Fin.ext (Nat.succ.inj h)),
        Finset.mem_Icc.mpr ⟨Nat.succ_pos _, u.2⟩⟩)
    (fun u₁ _ u₂ _ h => Fin.ext (Nat.succ.inj h))
    (fun u hu => by
      obtain ⟨hne, hu_icc⟩ := Finset.mem_erase.mp hu
      obtain ⟨hu1, huN⟩ := Finset.mem_Icc.mp hu_icc
      refine ⟨⟨u - 1, by omega⟩,
        Finset.mem_erase.mpr ⟨fun h => hne (by have hv := congrArg Fin.val h; dsimp at hv; omega),
          Finset.mem_univ _⟩,
        by dsimp only; omega⟩)
    (fun _ _ => rfl)

private lemma sum_fin_eq_sum_Icc {N : ℕ} (f : ℕ → ℝ) :
    (∑ q : Fin N, f (q.1 + 1)) = ∑ q ∈ Finset.Icc 1 N, f q := by
  refine Finset.sum_bij (fun q _ => q.1 + 1)
    (fun q _ => Finset.mem_Icc.mpr ⟨Nat.succ_pos _, q.2⟩)
    (fun q₁ _ q₂ _ h => Fin.ext (Nat.succ.inj h))
    (fun q hq => by
      obtain ⟨hq1, hqN⟩ := Finset.mem_Icc.mp hq
      exact ⟨⟨q - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩)
    (fun _ _ => rfl)

/-- Product-grouping identity rewriting the sigma-indexed distinct-speeds term for `(i, q)`. -/
theorem perturbedDistinctTerm_eq_sigma_prod {m n : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ)
    (b : Fin n → ℝ) (y : Fin n → ℕ) (ε : ℝ) (i : Fin m) (q : Fin (x i)) :
    (∏ p' ∈ Finset.univ.erase (finSigmaFinEquiv ⟨i, q⟩),
        perturbedSpeedA a x ε ⟨i, q⟩ /
          (perturbedSpeedA a x ε ⟨i, q⟩ - perturbedSpeedA a x ε (finSigmaFinEquiv.symm p'))) *
      (∏ r' : Fin (∑ j : Fin n, y j),
        perturbedSpeedA a x ε ⟨i, q⟩ /
          (perturbedSpeedA a x ε ⟨i, q⟩ + perturbedSpeedB b y ε (finSigmaFinEquiv.symm r'))) =
      (∏ u ∈ (Finset.Icc 1 (x i)).erase (q.1 + 1),
        (a i + ((q.1 + 1 : ℕ) : ℝ) * ε) / ((((q.1 + 1 : ℕ) : ℝ) - u) * ε)) *
      (∏ k ∈ Finset.univ.erase i, ∏ s ∈ Finset.Icc 1 (x k),
        (a i + ((q.1 + 1 : ℕ) : ℝ) * ε) /
          (a i - a k + (((q.1 + 1 : ℕ) : ℝ) - s) * ε)) *
      (∏ j : Fin n, ∏ r ∈ Finset.Icc 1 (y j),
        (a i + ((q.1 + 1 : ℕ) : ℝ) * ε) /
          (a i + b j + (((q.1 + 1 : ℕ) : ℝ) + r) * ε)) := by
  classical
  let qN : ℕ := q.1 + 1
  let gA : (k : Fin m) × Fin (x k) → ℝ := fun p' =>
    if p' = ⟨i, q⟩ then 1 else
      perturbedSpeedA a x ε ⟨i, q⟩ / (perturbedSpeedA a x ε ⟨i, q⟩ - perturbedSpeedA a x ε p')
  have hgA_self : gA ⟨i, q⟩ = 1 := ite_eq_left_iff.mpr fun h => absurd rfl h
  have hA1 : (∏ p' ∈ Finset.univ.erase (finSigmaFinEquiv ⟨i, q⟩),
      perturbedSpeedA a x ε ⟨i, q⟩ /
        (perturbedSpeedA a x ε ⟨i, q⟩ - perturbedSpeedA a x ε (finSigmaFinEquiv.symm p'))) =
      ∏ p' : (k : Fin m) × Fin (x k), gA p' := by
    have hpre : (∏ p' ∈ Finset.univ.erase (finSigmaFinEquiv ⟨i, q⟩),
        perturbedSpeedA a x ε ⟨i, q⟩ /
          (perturbedSpeedA a x ε ⟨i, q⟩ - perturbedSpeedA a x ε (finSigmaFinEquiv.symm p'))) =
        ∏ p' ∈ Finset.univ.erase (⟨i, q⟩ : (k : Fin m) × Fin (x k)),
          perturbedSpeedA a x ε ⟨i, q⟩ /
            (perturbedSpeedA a x ε ⟨i, q⟩ - perturbedSpeedA a x ε p') := by
      refine Finset.prod_bij (fun p' _ => finSigmaFinEquiv.symm p')
        (fun p' hp' => Finset.mem_erase.mpr
          ⟨fun h => Finset.ne_of_mem_erase hp' (by simpa using congrArg finSigmaFinEquiv h),
            Finset.mem_univ _⟩)
        (fun _ _ _ _ h => finSigmaFinEquiv.symm.injective h)
        (fun p' hp' => ⟨finSigmaFinEquiv p',
          Finset.mem_erase.mpr ⟨fun h => Finset.ne_of_mem_erase hp' (finSigmaFinEquiv.injective h),
            Finset.mem_univ _⟩,
          by simp⟩)
        (fun _ _ => rfl)
    rw [hpre, ← Finset.mul_prod_erase Finset.univ gA (Finset.mem_univ ⟨i, q⟩), hgA_self, one_mul]
    exact Finset.prod_congr rfl fun p' hp' =>
      (ite_eq_right_iff.mpr fun h => absurd h (Finset.ne_of_mem_erase hp')).symm
  have hA2 : (∏ p' : (k : Fin m) × Fin (x k), gA p') =
      (∏ u ∈ (Finset.Icc 1 (x i)).erase qN,
        (a i + (qN : ℝ) * ε) / (((qN : ℝ) - u) * ε)) *
      (∏ k ∈ Finset.univ.erase i, ∏ s ∈ Finset.Icc 1 (x k),
        (a i + (qN : ℝ) * ε) / (a i - a k + ((qN : ℝ) - s) * ε)) := by
    rw [Fintype.prod_sigma,
      ← Finset.mul_prod_erase Finset.univ (fun k => ∏ s : Fin (x k), gA ⟨k, s⟩)
        (Finset.mem_univ i)]
    congr 1
    · rw [← Finset.mul_prod_erase Finset.univ (fun u : Fin (x i) => gA ⟨i, u⟩) (Finset.mem_univ q),
        hgA_self, one_mul]
      have hg_same : ∏ u ∈ Finset.univ.erase q, gA ⟨i, u⟩ =
          ∏ u ∈ Finset.univ.erase q,
            (a i + ((q.1 + 1 : ℕ) : ℝ) * ε) / ((((q.1 + 1 : ℕ) : ℝ) - (u.1 + 1 : ℕ)) * ε) := by
        refine Finset.prod_congr rfl fun u hu => ?_
        have hne : (⟨i, u⟩ : (k : Fin m) × Fin (x k)) ≠ ⟨i, q⟩ := fun h =>
          Finset.ne_of_mem_erase hu (eq_of_heq (Sigma.mk.inj h).2)
        simp only [gA, ite_eq_right_iff.mpr (fun h => absurd h hne), perturbedSpeedA_apply]
        push_cast; ring
      rw [hg_same]
      exact prod_erase_fin_eq_prod_erase_Icc q fun u =>
        (a i + (qN : ℝ) * ε) / (((qN : ℝ) - u) * ε)
    · refine Finset.prod_congr rfl fun k hk => ?_
      have hg_diff : ∏ s : Fin (x k), gA ⟨k, s⟩ =
          ∏ s : Fin (x k),
            (a i + ((q.1 + 1 : ℕ) : ℝ) * ε) /
              (a i - a k + (((q.1 + 1 : ℕ) : ℝ) - (s.1 + 1 : ℕ)) * ε) := by
        refine Finset.prod_congr rfl fun s _ => ?_
        have hne : (⟨k, s⟩ : (l : Fin m) × Fin (x l)) ≠ ⟨i, q⟩ := fun h =>
          Finset.ne_of_mem_erase hk (congrArg Sigma.fst h)
        simp only [gA, ite_eq_right_iff.mpr (fun h => absurd h hne), perturbedSpeedA_apply]
        push_cast; ring
      rw [hg_diff]
      exact prod_fin_eq_prod_Icc fun s =>
        (a i + (qN : ℝ) * ε) / (a i - a k + ((qN : ℝ) - s) * ε)
  have hB : (∏ r' : Fin (∑ j : Fin n, y j),
      perturbedSpeedA a x ε ⟨i, q⟩ /
        (perturbedSpeedA a x ε ⟨i, q⟩ + perturbedSpeedB b y ε (finSigmaFinEquiv.symm r'))) =
      ∏ j : Fin n, ∏ r ∈ Finset.Icc 1 (y j),
        (a i + (qN : ℝ) * ε) / (a i + b j + ((qN : ℝ) + r) * ε) := by
    rw [← Fintype.prod_equiv finSigmaFinEquiv
      (fun r' : (j : Fin n) × Fin (y j) => perturbedSpeedA a x ε ⟨i, q⟩ /
        (perturbedSpeedA a x ε ⟨i, q⟩ + perturbedSpeedB b y ε r'))
      _ (fun r' => by simp)]
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hjb : ∏ r : Fin (y j),
        perturbedSpeedA a x ε ⟨i, q⟩ /
          (perturbedSpeedA a x ε ⟨i, q⟩ + perturbedSpeedB b y ε ⟨j, r⟩) =
        ∏ r : Fin (y j),
          (a i + ((q.1 + 1 : ℕ) : ℝ) * ε) /
            (a i + b j + (((q.1 + 1 : ℕ) : ℝ) + (r.1 + 1 : ℕ)) * ε) := by
      refine Finset.prod_congr rfl fun r _ => ?_
      simp only [perturbedSpeedA_apply, perturbedSpeedB_apply]
      push_cast; ring
    rw [hjb]
    exact prod_fin_eq_prod_Icc fun r =>
      (a i + (qN : ℝ) * ε) / (a i + b j + ((qN : ℝ) + r) * ε)
  rw [hA1, hA2, hB, mul_assoc]

/-- For `0 ≤ ε` with `perturbedSpeedA a x ε` injective, the perturbed win probability equals the
distinct-speeds formula `perturbedDistinctRHS a x b y ε`. -/
theorem perturbedWinProb_eq_distinct {m n : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ)
    (b : Fin n → ℝ) (y : Fin n → ℕ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    {ε : ℝ} (hε : 0 ≤ ε) (hinj : Function.Injective (perturbedSpeedA a x ε)) :
    perturbedWinProb a x b y ε = perturbedDistinctRHS a x b y ε := by
  by_cases hsum : 0 < ∑ i : Fin m, x i
  · let aε : Fin (∑ i : Fin m, x i) → ℝ := fun k => perturbedSpeedA a x ε (finSigmaFinEquiv.symm k)
    let bε : Fin (∑ j : Fin n, y j) → ℝ := fun l => perturbedSpeedB b y ε (finSigmaFinEquiv.symm l)
    have haε_inj : Function.Injective aε := fun k₁ k₂ h =>
      finSigmaFinEquiv.symm.injective (hinj h)
    have hperm := scatteringWinProb_perm
      (perturbedSpeedList_perm_ofFn a x ε) (perturbedSpeedListB_perm_ofFn b y ε)
      (perturbedSpeedListA_pos x ha hε) (perturbedSpeedListB_pos y hb hε)
    have hdist := scatteringWinProb_distinct (a := aε) (b := bε) hsum haε_inj
      (fun k => perturbedSpeedA_pos x ha hε _) (fun l => perturbedSpeedB_pos y hb hε _)
    rw [perturbedWinProb_def, hperm, hdist, perturbedDistinctRHS_def]
    rw [← Fintype.sum_equiv finSigmaFinEquiv
      (fun p => (∏ p' ∈ Finset.univ.erase (finSigmaFinEquiv p),
        perturbedSpeedA a x ε p / (perturbedSpeedA a x ε p - aε p')) *
        (∏ r' : Fin (∑ j : Fin n, y j),
          perturbedSpeedA a x ε p / (perturbedSpeedA a x ε p + bε r')))
      _ (fun p => by simp [aε])]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hterm : ∑ q : Fin (x i),
        (∏ p' ∈ Finset.univ.erase (finSigmaFinEquiv ⟨i, q⟩),
          perturbedSpeedA a x ε ⟨i, q⟩ / (perturbedSpeedA a x ε ⟨i, q⟩ - aε p')) *
          (∏ r' : Fin (∑ j : Fin n, y j),
            perturbedSpeedA a x ε ⟨i, q⟩ / (perturbedSpeedA a x ε ⟨i, q⟩ + bε r')) =
        ∑ q : Fin (x i),
          (∏ u ∈ (Finset.Icc 1 (x i)).erase (q.1 + 1),
            (a i + ((q.1 + 1 : ℕ) : ℝ) * ε) / ((((q.1 + 1 : ℕ) : ℝ) - u) * ε)) *
          (∏ k ∈ Finset.univ.erase i, ∏ s ∈ Finset.Icc 1 (x k),
            (a i + ((q.1 + 1 : ℕ) : ℝ) * ε) /
              (a i - a k + (((q.1 + 1 : ℕ) : ℝ) - s) * ε)) *
          (∏ j : Fin n, ∏ r ∈ Finset.Icc 1 (y j),
            (a i + ((q.1 + 1 : ℕ) : ℝ) * ε) /
              (a i + b j + (((q.1 + 1 : ℕ) : ℝ) + r) * ε)) :=
      Finset.sum_congr rfl fun q _ => perturbedDistinctTerm_eq_sigma_prod a x b y ε i q
    rw [hterm]
    exact sum_fin_eq_sum_Icc fun q =>
      (∏ u ∈ (Finset.Icc 1 (x i)).erase q,
        (a i + (q : ℝ) * ε) / (((q : ℝ) - u) * ε)) *
      (∏ k ∈ Finset.univ.erase i, ∏ s ∈ Finset.Icc 1 (x k),
        (a i + (q : ℝ) * ε) / (a i - a k + ((q : ℝ) - s) * ε)) *
      (∏ j : Fin n, ∏ r ∈ Finset.Icc 1 (y j),
        (a i + (q : ℝ) * ε) / (a i + b j + ((q : ℝ) + r) * ε))
  · have hzero : ∀ i : Fin m, x i = 0 := fun i => by
      have hle : x i ≤ ∑ k : Fin m, x k :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have hnil : perturbedSpeedListA a x ε = [] := by
      rw [perturbedSpeedListA_def, List.flatMap_eq_nil_iff]
      intro i _
      simp [hzero i]
    rw [perturbedWinProb_def, hnil, scatteringWinProb_nil_left, perturbedDistinctRHS_def]
    symm
    exact Finset.sum_eq_zero fun i _ => by simp [hzero i]

/-- Continuity of `scatteringWinProb (List.ofFn a) (List.ofFn b)` at any tuple of positive
particle speeds `(a₀, b₀)`. -/
theorem continuousAt_scatteringWinProb_ofFn (M N : ℕ) (a₀ : Fin M → ℝ) (b₀ : Fin N → ℝ)
    (ha : ∀ i, 0 < a₀ i) (hb : ∀ j, 0 < b₀ j) :
    ContinuousAt (fun p : (Fin M → ℝ) × (Fin N → ℝ) =>
      scatteringWinProb (List.ofFn p.1) (List.ofFn p.2)) (a₀, b₀) := by
  induction hK : M + N using Nat.strong_induction_on generalizing M N with
  | ind K ih =>
      rcases M with _ | M'
      · simp [continuousAt_const]
      rcases N with _ | N'
      · simp [List.ofFn_succ, continuousAt_const]
      have hsub1 : (M' + 1) + N' < K := by omega
      have hsub2 : M' + (N' + 1) < K := by omega
      have ih1 := ih ((M' + 1) + N') hsub1 (M' + 1) N' a₀ (fun j => b₀ j.succ) ha
        (fun j => hb j.succ) rfl
      have ih2 := ih (M' + (N' + 1)) hsub2 M' (N' + 1) (fun i => a₀ i.succ) b₀
        (fun i => ha i.succ) hb rfl
      have hfun : (fun p : (Fin (M' + 1) → ℝ) × (Fin (N' + 1) → ℝ) =>
          scatteringWinProb (List.ofFn p.1) (List.ofFn p.2)) =
          fun p => (p.1 0 / (p.1 0 + p.2 0)) *
            scatteringWinProb (List.ofFn p.1) (List.ofFn (fun j => p.2 j.succ)) +
            (p.2 0 / (p.1 0 + p.2 0)) *
              scatteringWinProb (List.ofFn (fun i => p.1 i.succ)) (List.ofFn p.2) := by
        ext p
        rw [List.ofFn_succ, List.ofFn_succ, scatteringWinProb_cons_cons, ← List.ofFn_succ]
      rw [hfun]
      have hc1 : ContinuousAt (fun p : (Fin (M' + 1) → ℝ) × (Fin (N' + 1) → ℝ) =>
          (p.1, fun j : Fin N' => p.2 j.succ)) (a₀, b₀) :=
        continuous_fst.continuousAt.prodMk
          ((continuous_pi fun j => (continuous_apply j.succ).comp continuous_snd).continuousAt)
      have hc2 : ContinuousAt (fun p : (Fin (M' + 1) → ℝ) × (Fin (N' + 1) → ℝ) =>
          (fun i : Fin M' => p.1 i.succ, p.2)) (a₀, b₀) :=
        (continuous_pi fun i => (continuous_apply i.succ).comp continuous_fst).continuousAt.prodMk
          continuous_snd.continuousAt
      have hcomp1 : ContinuousAt (fun p : (Fin (M' + 1) → ℝ) × (Fin (N' + 1) → ℝ) =>
          scatteringWinProb (List.ofFn p.1) (List.ofFn (fun j => p.2 j.succ))) (a₀, b₀) :=
        ih1.comp_of_eq hc1 rfl
      have hcomp2 : ContinuousAt (fun p : (Fin (M' + 1) → ℝ) × (Fin (N' + 1) → ℝ) =>
          scatteringWinProb (List.ofFn (fun i => p.1 i.succ)) (List.ofFn p.2)) (a₀, b₀) :=
        ih2.comp_of_eq hc2 rfl
      have hden : a₀ 0 + b₀ 0 ≠ 0 := (add_pos (ha 0) (hb 0)).ne'
      have hq1 : ContinuousAt (fun p : (Fin (M' + 1) → ℝ) × (Fin (N' + 1) → ℝ) =>
          p.1 0 / (p.1 0 + p.2 0)) (a₀, b₀) :=
        ((continuous_apply 0).comp continuous_fst).continuousAt.div
          (((continuous_apply 0).comp continuous_fst).continuousAt.add
            ((continuous_apply 0).comp continuous_snd).continuousAt) hden
      have hq2 : ContinuousAt (fun p : (Fin (M' + 1) → ℝ) × (Fin (N' + 1) → ℝ) =>
          p.2 0 / (p.1 0 + p.2 0)) (a₀, b₀) :=
        ((continuous_apply 0).comp continuous_snd).continuousAt.div
          (((continuous_apply 0).comp continuous_fst).continuousAt.add
            ((continuous_apply 0).comp continuous_snd).continuousAt) hden
      exact (hq1.mul hcomp1).add (hq2.mul hcomp2)

/-- Continuity limit of `perturbedWinProb`: `perturbedWinProb a x b y ε` converges to
`scatteringWinProb (multiplicitySpeedList a x) (multiplicitySpeedList b y)` as `ε → 0`. -/
theorem tendsto_perturbedWinProb {m n : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ)
    (b : Fin n → ℝ) (y : Fin n → ℕ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    Tendsto (perturbedWinProb a x b y) (𝓝 0)
      (𝓝 (scatteringWinProb (multiplicitySpeedList a x) (multiplicitySpeedList b y))) := by
  let path : ℝ → (Fin (∑ i : Fin m, x i) → ℝ) × (Fin (∑ j : Fin n, y j) → ℝ) := fun ε =>
    (fun k => perturbedSpeedA a x ε (finSigmaFinEquiv.symm k),
      fun l => perturbedSpeedB b y ε (finSigmaFinEquiv.symm l))
  have hpath0 : path 0 = (multiplicitySigmaSpeed a x, multiplicitySigmaSpeed b y) := by
    ext <;> simp [path, perturbedSpeedA_def, perturbedSpeedB_def, multiplicitySigmaSpeed_def]
  have hcont_path : ContinuousAt path 0 := by
    refine Continuous.continuousAt (Continuous.prodMk ?_ ?_)
    · exact continuous_pi fun k => continuous_const.add (continuous_const.mul continuous_id)
    · exact continuous_pi fun l => continuous_const.add (continuous_const.mul continuous_id)
  have hcont_sw := continuousAt_scatteringWinProb_ofFn (∑ i : Fin m, x i) (∑ j : Fin n, y j)
    (multiplicitySigmaSpeed a x) (multiplicitySigmaSpeed b y)
    (multiplicitySigmaSpeed_pos x ha) (multiplicitySigmaSpeed_pos y hb)
  have hlim : Tendsto ((fun p : (Fin (∑ i : Fin m, x i) → ℝ) × (Fin (∑ j : Fin n, y j) → ℝ) =>
      scatteringWinProb (List.ofFn p.1) (List.ofFn p.2)) ∘ path) (𝓝 0)
      (𝓝 (scatteringWinProb (multiplicitySpeedList a x) (multiplicitySpeedList b y))) := by
    have hcomp := hcont_sw.tendsto.comp (hpath0 ▸ hcont_path.tendsto)
    have hperm0 := scatteringWinProb_perm
      (multiplicitySpeedList_perm_ofFn a x) (multiplicitySpeedList_perm_ofFn b y)
      (multiplicitySpeedList_pos x ha) (multiplicitySpeedList_pos y hb)
    rwa [← hperm0] at hcomp
  obtain ⟨δA, hδA, hposA⟩ := exists_ball_perturbedSpeed_pos x ha
  obtain ⟨δB, hδB, hposB⟩ := exists_ball_perturbedSpeed_pos y hb
  refine hlim.congr' ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hδA hδB)] with ε hε
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
  have hεA : |ε| < δA := lt_of_lt_of_le hε (min_le_left _ _)
  have hεB : |ε| < δB := lt_of_lt_of_le hε (min_le_right _ _)
  have hA_list : ∀ v ∈ perturbedSpeedListA a x ε, 0 < v := fun v hv => by
    have hp := (perturbedSpeedList_perm_ofFn a x ε).mem_iff.mp hv
    obtain ⟨k, _, rfl⟩ := List.mem_ofFn.mp hp
    exact hposA hεA (finSigmaFinEquiv.symm k)
  have hB_list : ∀ v ∈ perturbedSpeedListB b y ε, 0 < v := fun v hv => by
    have hp := (perturbedSpeedListB_perm_ofFn b y ε).mem_iff.mp hv
    obtain ⟨k, _, rfl⟩ := List.mem_ofFn.mp hp
    exact hposB hεB (finSigmaFinEquiv.symm k)
  exact (scatteringWinProb_perm (perturbedSpeedList_perm_ofFn a x ε)
    (perturbedSpeedListB_perm_ofFn b y ε) hA_list hB_list).symm

private lemma continuousAt_prod_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (x : ℝ)
    (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_prod_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (g : ι → ℂ)
    (x : ℝ) (hf : ∀ i ∈ s, Tendsto (f i) (𝓝 x) (𝓝 (g i))) :
    Tendsto (fun y => ∏ i ∈ s, f i y) (𝓝 x) (𝓝 (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Convergence of the perturbed `w`-plane circle integral to the unperturbed multiplicity
contour integral along any circle `C(c, R)` avoiding `0`, `(a i)⁻¹`, and `-(b j)⁻¹`. -/
theorem tendsto_circleIntegral_perturbedIntegrandW {m n : ℕ}
    (a : Fin m → ℝ) (x : Fin m → ℕ) (b : Fin n → ℝ) (y : Fin n → ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    {c : ℂ} {R : ℝ} (hR : 0 < R) (h0 : (0 : ℂ) ∉ Metric.sphere c R)
    (ha_sp : ∀ i, (a i : ℂ)⁻¹ ∉ Metric.sphere c R)
    (hb_sp : ∀ j, -(b j : ℂ)⁻¹ ∉ Metric.sphere c R) :
    Tendsto (fun ε : ℝ => ∮ w in C(c, R),
      directIntegrandW (fun k => perturbedSpeedA a x ε (finSigmaFinEquiv.symm k))
        (fun l => perturbedSpeedB b y ε (finSigmaFinEquiv.symm l)) w) (𝓝 0)
      (𝓝 (∮ w in C(c, R), multiplicityIntegrandW a x b y w)) := by
  let aε : ℝ → Fin (∑ i : Fin m, x i) → ℝ := fun ε k =>
    perturbedSpeedA a x ε (finSigmaFinEquiv.symm k)
  let bε : ℝ → Fin (∑ j : Fin n, y j) → ℝ := fun ε l =>
    perturbedSpeedB b y ε (finSigmaFinEquiv.symm l)
  have h0_lb : ∃ m0 > 0, ∀ w ∈ Metric.sphere c R, m0 ≤ ‖w‖ := by
    have hne : ‖c‖ - R ≠ 0 := fun heq => h0 (by
      rw [mem_sphere_iff_norm, zero_sub, norm_neg, sub_eq_zero.mp heq])
    refine ⟨|‖c‖ - R|, abs_pos.mpr hne, fun w hw => ?_⟩
    rw [mem_sphere_iff_norm] at hw
    have h1 : ‖c‖ - ‖w‖ ≤ R := by rw [← hw]; simpa [norm_sub_rev] using norm_sub_norm_le c w
    have h2 : R ≤ ‖w‖ + ‖c‖ := by rw [← hw]; exact norm_sub_le w c
    rcases le_total ‖c‖ R with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  obtain ⟨m0, hm0_pos, hm0_le⟩ := h0_lb
  have hW_ub : ∀ w ∈ Metric.sphere c R, ‖w‖ ≤ ‖c‖ + R := fun w hw => by
    rw [mem_sphere_iff_norm] at hw
    calc ‖w‖ = ‖(w - c) + c‖ := congrArg norm (sub_add_cancel w c).symm
      _ ≤ ‖w - c‖ + ‖c‖ := norm_add_le _ _
      _ = ‖c‖ + R := by rw [hw, add_comm]
  have hA_lb : ∀ i : Fin m, ∃ cA > 0, ∀ w ∈ Metric.sphere c R, cA ≤ ‖1 - (a i : ℂ) * w‖ := by
    intro i
    have hne : dist (a i : ℂ)⁻¹ c - R ≠ 0 := fun heq =>
      ha_sp i (Metric.mem_sphere.mpr (sub_eq_zero.mp heq))
    refine ⟨a i * |dist (a i : ℂ)⁻¹ c - R|, mul_pos (ha i) (abs_pos.mpr hne), fun w hw => ?_⟩
    have hai : (a i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha i).ne'
    have hmul : 1 - (a i : ℂ) * w = -(a i : ℂ) * (w - (a i : ℂ)⁻¹) := by
      field_simp [hai]; ring
    rw [hmul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha i)]
    refine mul_le_mul_of_nonneg_left ?_ (ha i).le
    have hw_dist : dist w c = R := Metric.mem_sphere.mp hw
    rw [← dist_eq_norm]
    have h1 := dist_triangle (a i : ℂ)⁻¹ w c
    have h2 := dist_triangle w (a i : ℂ)⁻¹ c
    rw [hw_dist] at h1 h2
    rw [dist_comm (a i : ℂ)⁻¹ w] at h1
    rcases le_total (dist (a i : ℂ)⁻¹ c) R with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  have hB_lb : ∀ j : Fin n, ∃ cB > 0, ∀ w ∈ Metric.sphere c R, cB ≤ ‖1 + (b j : ℂ) * w‖ := by
    intro j
    have hne : dist (-(b j : ℂ)⁻¹) c - R ≠ 0 := fun heq =>
      hb_sp j (Metric.mem_sphere.mpr (sub_eq_zero.mp heq))
    refine ⟨b j * |dist (-(b j : ℂ)⁻¹) c - R|, mul_pos (hb j) (abs_pos.mpr hne), fun w hw => ?_⟩
    have hbj : (b j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hb j).ne'
    have hmul : 1 + (b j : ℂ) * w = (b j : ℂ) * (w - (-(b j : ℂ)⁻¹)) := by
      field_simp [hbj]; ring
    rw [hmul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hb j)]
    refine mul_le_mul_of_nonneg_left ?_ (hb j).le
    have hw_dist : dist w c = R := Metric.mem_sphere.mp hw
    rw [← dist_eq_norm]
    have h1 := dist_triangle (-(b j : ℂ)⁻¹) w c
    have h2 := dist_triangle w (-(b j : ℂ)⁻¹) c
    rw [hw_dist] at h1 h2
    rw [dist_comm (-(b j : ℂ)⁻¹) w] at h1
    rcases le_total (dist (-(b j : ℂ)⁻¹) c) R with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  choose cA hcA_pos hcA_le using hA_lb
  choose cB hcB_pos hcB_le using hB_lb
  let Wmax : ℝ := ‖c‖ + R
  have hWmax_pos : 0 < Wmax := by
    have : 0 ≤ ‖c‖ := norm_nonneg c
    dsimp only [Wmax]; linarith
  have hA_ev : ∀ k : Fin (∑ i : Fin m, x i), ∀ᶠ ε in 𝓝 (0 : ℝ),
      ∀ w ∈ Metric.sphere c R,
        cA (finSigmaFinEquiv.symm k).1 / 2 ≤ ‖1 - (aε ε k : ℂ) * w‖ := by
    intro k
    let p := finSigmaFinEquiv.symm k
    let δk : ℝ := (cA p.1 / 2) / ((p.2.1 + 1 : ℝ) * Wmax)
    have hδk : 0 < δk := div_pos (half_pos (hcA_pos p.1)) (mul_pos (by positivity) hWmax_pos)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδk] with ε hε w hw
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
    have hε_mul : (p.2.1 + 1 : ℝ) * |ε| * Wmax ≤ cA p.1 / 2 := by
      have h1 := ((lt_div_iff₀ (mul_pos (by positivity : (0 : ℝ) < p.2.1 + 1) hWmax_pos)).mp hε).le
      linarith
    have hshift : ‖(1 - (a p.1 : ℂ) * w) - (1 - (aε ε k : ℂ) * w)‖ ≤ cA p.1 / 2 := by
      have hsub : (1 - (a p.1 : ℂ) * w) - (1 - (aε ε k : ℂ) * w) =
          (((p.2.1 + 1 : ℝ) * ε : ℝ) : ℂ) * w := by
        simp only [aε, perturbedSpeedA_def, p]
        push_cast; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < p.2.1 + 1)]
      exact (mul_le_mul_of_nonneg_left (hW_ub w hw) (by positivity)).trans hε_mul
    have htri : ‖1 - (a p.1 : ℂ) * w‖ ≤
        ‖1 - (aε ε k : ℂ) * w‖ + ‖(1 - (a p.1 : ℂ) * w) - (1 - (aε ε k : ℂ) * w)‖ := by
      simpa using norm_add_le (1 - (aε ε k : ℂ) * w)
        ((1 - (a p.1 : ℂ) * w) - (1 - (aε ε k : ℂ) * w))
    have hbase := hcA_le p.1 w hw
    change cA p.1 / 2 ≤ ‖1 - (aε ε k : ℂ) * w‖
    linarith
  have hB_ev : ∀ l : Fin (∑ j : Fin n, y j), ∀ᶠ ε in 𝓝 (0 : ℝ),
      ∀ w ∈ Metric.sphere c R,
        cB (finSigmaFinEquiv.symm l).1 / 2 ≤ ‖1 + (bε ε l : ℂ) * w‖ := by
    intro l
    let q := finSigmaFinEquiv.symm l
    let δl : ℝ := (cB q.1 / 2) / ((q.2.1 + 1 : ℝ) * Wmax)
    have hδl : 0 < δl := div_pos (half_pos (hcB_pos q.1)) (mul_pos (by positivity) hWmax_pos)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδl] with ε hε w hw
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
    have hε_mul : (q.2.1 + 1 : ℝ) * |ε| * Wmax ≤ cB q.1 / 2 := by
      have h1 := ((lt_div_iff₀ (mul_pos (by positivity : (0 : ℝ) < q.2.1 + 1) hWmax_pos)).mp hε).le
      linarith
    have hshift : ‖(1 + (b q.1 : ℂ) * w) - (1 + (bε ε l : ℂ) * w)‖ ≤ cB q.1 / 2 := by
      have hsub : (1 + (b q.1 : ℂ) * w) - (1 + (bε ε l : ℂ) * w) =
          -(((q.2.1 + 1 : ℝ) * ε : ℝ) : ℂ) * w := by
        simp only [bε, perturbedSpeedB_def, q]
        push_cast; ring
      rw [hsub, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < q.2.1 + 1)]
      exact (mul_le_mul_of_nonneg_left (hW_ub w hw) (by positivity)).trans hε_mul
    have htri : ‖1 + (b q.1 : ℂ) * w‖ ≤
        ‖1 + (bε ε l : ℂ) * w‖ + ‖(1 + (b q.1 : ℂ) * w) - (1 + (bε ε l : ℂ) * w)‖ := by
      simpa using norm_add_le (1 + (bε ε l : ℂ) * w)
        ((1 + (b q.1 : ℂ) * w) - (1 + (bε ε l : ℂ) * w))
    have hbase := hcB_le q.1 w hw
    change cB q.1 / 2 ≤ ‖1 + (bε ε l : ℂ) * w‖
    linarith
  have hA_all : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ k w, w ∈ Metric.sphere c R →
      cA (finSigmaFinEquiv.symm k).1 / 2 ≤ ‖1 - (aε ε k : ℂ) * w‖ := by
    simpa [Filter.eventually_all] using hA_ev
  have hB_all : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ l w, w ∈ Metric.sphere c R →
      cB (finSigmaFinEquiv.symm l).1 / 2 ≤ ‖1 + (bε ε l : ℂ) * w‖ := by
    simpa [Filter.eventually_all] using hB_ev
  let C : ℝ := R *
    ((∏ k : Fin (∑ i : Fin m, x i), (cA (finSigmaFinEquiv.symm k).1 / 2)⁻¹) *
     (∏ l : Fin (∑ j : Fin n, y j), (cB (finSigmaFinEquiv.symm l).1 / 2)⁻¹) * m0⁻¹)
  let F : ℝ → ℝ → ℂ := fun ε θ =>
    deriv (circleMap c R) θ • directIntegrandW (aε ε) (bε ε) (circleMap c R θ)
  let f₀ : ℝ → ℂ := fun θ =>
    deriv (circleMap c R) θ • multiplicityIntegrandW a x b y (circleMap c R θ)
  have hnorm_deriv : ∀ θ : ℝ, ‖deriv (circleMap c R) θ‖ = R := fun θ => by
    rw [deriv_circleMap, norm_mul, norm_I, mul_one, circleMap, zero_add, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hF_meas : ∀ᶠ ε in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (F ε) (volume.restrict (Set.Icc 0 (2 * π))) := by
    filter_upwards [hA_all, hB_all] with ε hAε hBε
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Icc
    intro θ _
    have hsp : circleMap c R θ ∈ Metric.sphere c R := circleMap_mem_sphere c hR.le θ
    have hd_cont : ContinuousAt (deriv (circleMap c R)) θ := by
      have hd_eq : deriv (circleMap c R) = fun t => circleMap 0 R t * Complex.I :=
        funext (deriv_circleMap c R)
      rw [hd_eq]
      exact ((continuous_circleMap 0 R).mul continuous_const).continuousAt
    have hw_ne : circleMap c R θ ≠ 0 := by
      intro h0'
      have := hm0_le (circleMap c R θ) hsp
      rw [h0', norm_zero] at this
      linarith
    have ha_ne : ∀ k, 1 - (aε ε k : ℂ) * circleMap c R θ ≠ 0 := fun k heq => by
      have := hAε k (circleMap c R θ) hsp
      rw [heq, norm_zero] at this
      linarith [hcA_pos (finSigmaFinEquiv.symm k).1]
    have hb_ne : ∀ l, 1 + (bε ε l : ℂ) * circleMap c R θ ≠ 0 := fun l heq => by
      have := hBε l (circleMap c R θ) hsp
      rw [heq, norm_zero] at this
      linarith [hcB_pos (finSigmaFinEquiv.symm l).1]
    have hI_cont : ContinuousAt
        (fun t : ℝ => directIntegrandW (aε ε) (bε ε) (circleMap c R t)) θ := by
      simp_rw [directIntegrandW_def]
      refine ContinuousAt.mul (ContinuousAt.mul ?_ ?_) ?_
      · refine continuousAt_prod_finset Finset.univ _ θ fun k _ => ?_
        exact continuousAt_const.div
          (continuousAt_const.sub
            (continuousAt_const.mul (continuous_circleMap c R).continuousAt))
          (ha_ne k)
      · refine continuousAt_prod_finset Finset.univ _ θ fun l _ => ?_
        exact continuousAt_const.div
          (continuousAt_const.add
            (continuousAt_const.mul (continuous_circleMap c R).continuousAt))
          (hb_ne l)
      · exact continuousAt_const.div (continuous_circleMap c R).continuousAt hw_ne
    exact (hd_cont.smul hI_cont).continuousWithinAt
  have hF_bound : ∀ᶠ ε in 𝓝 (0 : ℝ),
      ∀ᵐ θ ∂(volume.restrict (Set.Icc 0 (2 * π))), ‖F ε θ‖ ≤ C := by
    filter_upwards [hA_all, hB_all] with ε hAε hBε
    refine ae_of_all _ fun θ => ?_
    have hsp : circleMap c R θ ∈ Metric.sphere c R := circleMap_mem_sphere c hR.le θ
    simp only [F, smul_eq_mul, norm_mul, hnorm_deriv θ, directIntegrandW_def, norm_prod,
      one_div, norm_inv]
    refine mul_le_mul_of_nonneg_left ?_ hR.le
    have hCA_nn : 0 ≤ ∏ k : Fin (∑ i : Fin m, x i), (cA (finSigmaFinEquiv.symm k).1 / 2)⁻¹ :=
      Finset.prod_nonneg fun k _ => inv_nonneg.mpr (half_pos (hcA_pos _)).le
    have hCB_nn : 0 ≤ ∏ l : Fin (∑ j : Fin n, y j), (cB (finSigmaFinEquiv.symm l).1 / 2)⁻¹ :=
      Finset.prod_nonneg fun l _ => inv_nonneg.mpr (half_pos (hcB_pos _)).le
    refine mul_le_mul
      (mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => inv_nonneg.mpr (norm_nonneg _)) hCA_nn)
      ?_ (inv_nonneg.mpr (norm_nonneg _)) (mul_nonneg hCA_nn hCB_nn)
    · exact Finset.prod_le_prod₀ (fun _ _ => inv_nonneg.mpr (norm_nonneg _)) fun k _ =>
        inv_anti₀ (half_pos (hcA_pos (finSigmaFinEquiv.symm k).1)) (hAε k _ hsp)
    · exact Finset.prod_le_prod₀ (fun _ _ => inv_nonneg.mpr (norm_nonneg _)) fun l _ =>
        inv_anti₀ (half_pos (hcB_pos (finSigmaFinEquiv.symm l).1)) (hBε l _ hsp)
    · exact inv_anti₀ hm0_pos (hm0_le _ hsp)
  have hF_lim : ∀ᵐ θ ∂(volume.restrict (Set.Icc 0 (2 * π))),
      Tendsto (fun ε : ℝ => F ε θ) (𝓝 0) (𝓝 (f₀ θ)) := by
    refine ae_of_all _ fun θ => ?_
    have hsp : circleMap c R θ ∈ Metric.sphere c R := circleMap_mem_sphere c hR.le θ
    have hw_ne : circleMap c R θ ≠ 0 := fun h0' => by
      have := hm0_le (circleMap c R θ) hsp; rw [h0', norm_zero] at this; linarith
    have ha_ne : ∀ k, 1 - (multiplicitySigmaSpeed a x k : ℂ) * circleMap c R θ ≠ 0 :=
      fun k heq => by
        have := hcA_le (finSigmaFinEquiv.symm k).1 (circleMap c R θ) hsp
        rw [multiplicitySigmaSpeed_def] at heq
        rw [heq, norm_zero] at this
        linarith [hcA_pos (finSigmaFinEquiv.symm k).1]
    have hb_ne : ∀ l, 1 + (multiplicitySigmaSpeed b y l : ℂ) * circleMap c R θ ≠ 0 :=
      fun l heq => by
        have := hcB_le (finSigmaFinEquiv.symm l).1 (circleMap c R θ) hsp
        rw [multiplicitySigmaSpeed_def] at heq
        rw [heq, norm_zero] at this
        linarith [hcB_pos (finSigmaFinEquiv.symm l).1]
    have hlim_int :
        Tendsto (fun ε : ℝ => directIntegrandW (aε ε) (bε ε) (circleMap c R θ)) (𝓝 0)
          (𝓝 (multiplicityIntegrandW a x b y (circleMap c R θ))) := by
      rw [← directIntegrandW_multiplicitySigmaSpeed]
      simp_rw [directIntegrandW_def]
      refine Tendsto.mul (Tendsto.mul ?_ ?_) tendsto_const_nhds
      · refine tendsto_prod_finset Finset.univ _ _ 0 fun k _ => tendsto_const_nhds.div ?_ (ha_ne k)
        refine tendsto_const_nhds.sub (Tendsto.mul ?_ tendsto_const_nhds)
        have hka : Tendsto (fun ε : ℝ => (aε ε k : ℂ)) (𝓝 0)
            (𝓝 (multiplicitySigmaSpeed a x k : ℂ)) := by
          simp only [aε, perturbedSpeedA_def, multiplicitySigmaSpeed_def]
          have hlin : Continuous (fun ε : ℝ =>
              ((a (finSigmaFinEquiv.symm k).1 +
                ((finSigmaFinEquiv.symm k).2.1 + 1 : ℝ) * ε : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.comp
              (continuous_const.add (continuous_const.mul continuous_id))
          simpa using (hlin.continuousAt (x := 0)).tendsto
        exact hka
      · refine tendsto_prod_finset Finset.univ _ _ 0 fun l _ => tendsto_const_nhds.div ?_ (hb_ne l)
        refine tendsto_const_nhds.add (Tendsto.mul ?_ tendsto_const_nhds)
        have hlb : Tendsto (fun ε : ℝ => (bε ε l : ℂ)) (𝓝 0)
            (𝓝 (multiplicitySigmaSpeed b y l : ℂ)) := by
          simp only [bε, perturbedSpeedB_def, multiplicitySigmaSpeed_def]
          have hlin : Continuous (fun ε : ℝ =>
              ((b (finSigmaFinEquiv.symm l).1 +
                ((finSigmaFinEquiv.symm l).2.1 + 1 : ℝ) * ε : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.comp
              (continuous_const.add (continuous_const.mul continuous_id))
          simpa using (hlin.continuousAt (x := 0)).tendsto
        exact hlb
    exact tendsto_const_nhds.smul hlim_int
  have hfin : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) (2 * π))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  have hdom := MeasureTheory.tendsto_integral_filter_of_norm_le_const hF_meas ⟨C, hF_bound⟩ hF_lim
  simpa only [circleIntegral_def_Icc, F, f₀] using hdom

/-- Along any `A`-pole enclosing circle `C(c, R)`, the perturbed `w`-plane contour integral
converges to `scatteringWinProb` as `ε → 0`. -/
theorem tendsto_perturbedContourIntegralW {m n : ℕ} (a : Fin m → ℝ) (x : Fin m → ℕ)
    (b : Fin n → ℝ) (y : Fin n → ℕ)
    (hx : 0 < ∑ i : Fin m, x i) (hy : 0 < ∑ j : Fin n, y j)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    {c : ℂ} {R : ℝ} (hc : IsAPoleCircleW a b c R) :
    Tendsto (fun ε : ℝ => -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
      ∮ w in C(c, R),
        directIntegrandW (fun k => perturbedSpeedA a x ε (finSigmaFinEquiv.symm k))
          (fun l => perturbedSpeedB b y ε (finSigmaFinEquiv.symm l)) w) (𝓝 0)
      (𝓝 (scatteringWinProb (multiplicitySpeedList a x) (multiplicitySpeedList b y) : ℂ)) := by
  rw [IsAPoleCircleW_def] at hc
  rcases hc with ⟨hR, ha_ball, h0_out, hb_out⟩
  have hc_full : IsAPoleCircleW a b c R :=
    (IsAPoleCircleW_def a b c R).mpr ⟨hR, ha_ball, h0_out, hb_out⟩
  have h0_sp : (0 : ℂ) ∉ Metric.sphere c R := fun h => h0_out (Metric.sphere_subset_closedBall h)
  have ha_sp : ∀ i, (a i : ℂ)⁻¹ ∉ Metric.sphere c R := fun i h =>
    Metric.sphere_disjoint_ball.notMem_of_mem_right (ha_ball i) h
  have hb_sp : ∀ j, -(b j : ℂ)⁻¹ ∉ Metric.sphere c R := fun j h =>
    hb_out j (Metric.sphere_subset_closedBall h)
  have hlim :=
    (tendsto_circleIntegral_perturbedIntegrandW a x b y ha hb hR h0_sp ha_sp hb_sp).const_mul
      (-(1 / (2 * (Real.pi : ℂ) * Complex.I)))
  rwa [← multiplicityContourIntegralW a x b y hx hy ha hb hc_full] at hlim

end

end Papers.arxiv_2211_09709
