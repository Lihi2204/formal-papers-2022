module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. U. Jamilov, "A family of non-Volterra
   quadratic operators corresponding to permutations", arXiv:2210.05107,
   https://arxiv.org/abs/2210.05107v2, DOI: https://doi.org/10.46298/cm.10135. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Papers.arxiv_2210_05107.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Limit Behavior and Ergodicity of Permutation Quadratic Stochastic Operators

This module formalizes the limit-set theorems and ergodicity corollary from Section 3 of
U. U. Jamilov, *A family of non-Volterra quadratic operators corresponding to permutations*
(`arXiv:2210.05107`, *Communications in Mathematics* 31 (2023), Issue 1, pp. 31–44), all proved
under standard Lean axioms.

## Main declarations

- `iterate_last_eq_fMap`, `normCoord`, `normCoord_succ`, `normCoord_zero_alpha`,
  `normCoord_one_alpha`, `normCoord_perm_one`: exact last-coordinate recursion and normalized
  coordinate dynamics $y_k^{(t)} = x_k^{(t)} / (1 - x_m^{(t)})$.
- `tendsto_convexPermQSO_iterate_convexLimitPt`, `convexLimitPt_mem_fixedManifold`: global
  convergence of $V_\alpha^t(x)$ to `convexLimitPt π x ∈ fixedManifold π` for $\alpha \in (0, 1)$
  via $\ell^2$-energy contraction on each permutation orbit.
- `cycleMin`, `cycleMin_le_cycleMin_convexPermQSO`, `cycleMin_iterate_mono`: monotonicity of the
  cycle minimum functional $\psi_i(x) = \min_{k \in \mathrm{supp}(\tau_i)} x_k$ on `upperSimplex`.
- `lcm_cycleFactorsFinset_orderOf`, `permQSO_apply_permLimitPt`, `permLimitPt_isPeriodicPt`,
  `thm_pertr_i`, `thm_pertr_ii`, `thm_pertr_iii`: complete $\omega$-limit set and periodic-orbit
  description for $V_\pi$ (Theorem 3.1).
- `thm_pertrcc_i`, `thm_pertrcc_ii`, `thm_pertrcc_iii`, `thm_pertrcc_iv`,
  `thm_pertr_iii_counterexample_gammaSet`: complete $\omega$-limit set description for $V_\alpha$
  (Theorem 3.5) and counterexample demonstrating the necessity of $x \notin \Gamma$ in Theorems
  3.1(iii) and 3.5(iii).
- `isRegularQSO_convexPermQSO_of_pos`, `cor_convexPermQSO_ergodic`,
  `not_isRegularQSO_permQSO_of_ne_one`, `nonvacuity_witness_thm_pertrcc`: Ulam ergodicity of
  $V_\alpha$ for all $\alpha \in [0, 1]$, regularity contrast between $\alpha > 0$ and $\alpha = 0$,
  and a non-vacuity witness on `Fin 4`.
-/

public section

namespace Papers.arxiv_2210_05107

open Filter Dynamics
open scoped Topology BigOperators

/-! ### 1. Local Helpers for `fMap` and Permutation Orbits -/

section Helpers

private lemma fMap_iterate_aux (u : ℝ) (t : ℕ) :
    2 * fMap^[t] u - 1 = (2 * u - 1) ^ (2 ^ t) := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', fMap_apply, pow_succ (2 : ℕ), pow_mul, ← ih]
    ring

private lemma fMap_iterate_eq_aux (u : ℝ) (t : ℕ) :
    fMap^[t] u = (1 + (2 * u - 1) ^ (2 ^ t)) / 2 := by
  linarith [fMap_iterate_aux u t]

private lemma fMap_iterate_mem_Ioo_aux {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (t : ℕ) :
    0 < fMap^[t] u ∧ fMap^[t] u < 1 := by
  induction t with
  | zero => exact ⟨hu0, hu1⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨lt_of_lt_of_le (by norm_num) (half_le_fMap _), fMap_lt_one ih.1 ih.2⟩

private lemma tendsto_fMap_iterate_half_aux {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    Tendsto (fun t : ℕ ↦ fMap^[t] u) atTop (𝓝 (1 / 2 : ℝ)) := by
  have habs : |2 * u - 1| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have h2pow : Tendsto (fun t : ℕ ↦ (2 : ℕ) ^ t) atTop atTop :=
    Filter.tendsto_atTop_mono (fun t : ℕ ↦ Nat.le_of_lt (Nat.lt_two_pow_self (n := t))) tendsto_id
  have hpow : Tendsto (fun t : ℕ ↦ (2 * u - 1) ^ (2 ^ t)) atTop (𝓝 (0 : ℝ)) :=
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).comp h2pow
  have hlim : Tendsto (fun t : ℕ ↦ (1 + (2 * u - 1) ^ (2 ^ t)) / 2) atTop (𝓝 ((1 + 0) / 2)) :=
    (tendsto_const_nhds.add hpow).div_const 2
  have heq : (fun t : ℕ ↦ fMap^[t] u) = fun t : ℕ ↦ (1 + (2 * u - 1) ^ (2 ^ t)) / 2 :=
    funext fun t ↦ fMap_iterate_eq_aux u t
  rw [heq]
  simpa using hlim

private lemma permOrbit_pow_eq {n : ℕ} (π : Equiv.Perm (Fin n)) (k : Fin n) (m : ℕ) :
    permOrbit π ((π ^ m) k) = permOrbit π k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, permOrbit_apply, ih]

private lemma permOrbit_eq_of_mem {n : ℕ} {π : Equiv.Perm (Fin n)} {k a : Fin n}
    (ha : a ∈ permOrbit π k) : permOrbit π a = permOrbit π k := by
  obtain ⟨m, rfl⟩ := mem_permOrbit_iff.mp ha
  exact permOrbit_pow_eq π k m

private lemma apply_mem_permOrbit {n : ℕ} {π : Equiv.Perm (Fin n)} {k j : Fin n}
    (hj : j ∈ permOrbit π k) : π j ∈ permOrbit π k := by
  obtain ⟨m, rfl⟩ := mem_permOrbit_iff.mp hj
  exact mem_permOrbit_iff.mpr ⟨m + 1, by rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply]⟩

private lemma symm_apply_mem_permOrbit {n : ℕ} {π : Equiv.Perm (Fin n)} {k j : Fin n}
    (hj : j ∈ permOrbit π k) : π.symm j ∈ permOrbit π k := by
  have h := mem_permOrbit_self π (π.symm j)
  rw [← permOrbit_apply π (π.symm j), π.apply_symm_apply] at h
  rwa [permOrbit_eq_of_mem hj] at h

private lemma sum_permOrbit_comp_perm {n : ℕ} (π : Equiv.Perm (Fin n)) (k : Fin n)
    (g : Fin n → ℝ) :
    ∑ j ∈ permOrbit π k, g (π j) = ∑ j ∈ permOrbit π k, g j := by
  refine Finset.sum_bij (fun j _ ↦ π j) ?_ ?_ ?_ ?_
  · intro j hj
    exact apply_mem_permOrbit hj
  · intro a _ b _ hab
    exact π.injective hab
  · intro b hb
    exact ⟨π.symm b, symm_apply_mem_permOrbit hb, π.apply_symm_apply b⟩
  · intro _ _
    rfl

private lemma abs_sub_le_sum_permOrbit {n : ℕ} (π : Equiv.Perm (Fin n)) (k : Fin n)
    (z : Fin n → ℝ) {a b : Fin n} (ha : a ∈ permOrbit π k) (hb : b ∈ permOrbit π k) :
    |z a - z b| ≤ ∑ j ∈ permOrbit π k, |z j - z (π j)| := by
  classical
  have hoa : permOrbit π a = permOrbit π k := permOrbit_eq_of_mem ha
  have hex : ∃ m : ℕ, (π ^ m) a = b := mem_permOrbit_iff.mp (hoa.symm ▸ hb)
  let r := Nat.find hex
  have hr_eq : (π ^ r) a = b := Nat.find_spec hex
  have hr_inj : Set.InjOn (fun i : ℕ ↦ (π ^ i) a) (Finset.range r : Set ℕ) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    dsimp only at hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hd_pos : 0 < j - i := Nat.sub_pos_of_lt hlt
      have hd_le : j - i ≤ r := le_trans (Nat.sub_le j i) (le_of_lt hj)
      have hji : i + (j - i) = j := Nat.add_sub_cancel' (le_of_lt hlt)
      have hfix : a = (π ^ (j - i)) a := by
        apply (π ^ i).injective
        change (π ^ i) a = ((π ^ i) * (π ^ (j - i))) a
        rw [← pow_add, hji, hij]
      have hlt_r : r - (j - i) < r := Nat.sub_lt (lt_of_lt_of_le hd_pos hd_le) hd_pos
      have hshorter : (π ^ (r - (j - i))) a = b := by
        calc
          (π ^ (r - (j - i))) a = (π ^ (r - (j - i))) ((π ^ (j - i)) a) := by rw [← hfix]
          _ = ((π ^ (r - (j - i))) * (π ^ (j - i))) a := rfl
          _ = (π ^ (r - (j - i) + (j - i))) a := by rw [← pow_add]
          _ = (π ^ r) a := by rw [Nat.sub_add_cancel hd_le]
          _ = b := hr_eq
      exact Nat.find_min hex hlt_r hshorter
    · have hd_pos : 0 < i - j := Nat.sub_pos_of_lt hgt
      have hd_le : i - j ≤ r := le_trans (Nat.sub_le i j) (le_of_lt hi)
      have hij' : j + (i - j) = i := Nat.add_sub_cancel' (le_of_lt hgt)
      have hfix : a = (π ^ (i - j)) a := by
        apply (π ^ j).injective
        change (π ^ j) a = ((π ^ j) * (π ^ (i - j))) a
        rw [← pow_add, hij', hij.symm]
      have hlt_r : r - (i - j) < r := Nat.sub_lt (lt_of_lt_of_le hd_pos hd_le) hd_pos
      have hshorter : (π ^ (r - (i - j))) a = b := by
        calc
          (π ^ (r - (i - j))) a = (π ^ (r - (i - j))) ((π ^ (i - j)) a) := by rw [← hfix]
          _ = ((π ^ (r - (i - j))) * (π ^ (i - j))) a := rfl
          _ = (π ^ (r - (i - j) + (i - j))) a := by rw [← pow_add]
          _ = (π ^ r) a := by rw [Nat.sub_add_cancel hd_le]
          _ = b := hr_eq
      exact Nat.find_min hex hlt_r hshorter
  have htele : ∀ m : ℕ,
      |z a - z ((π ^ m) a)| ≤ ∑ i ∈ Finset.range m, |z ((π ^ i) a) - z (π ((π ^ i) a))| := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ', Equiv.Perm.coe_mul, Function.comp_apply]
      calc
        |z a - z (π ((π ^ m) a))|
            = |(z a - z ((π ^ m) a)) + (z ((π ^ m) a) - z (π ((π ^ m) a)))| := by ring_nf
        _ ≤ |z a - z ((π ^ m) a)| + |z ((π ^ m) a) - z (π ((π ^ m) a))| := abs_add_le _ _
        _ ≤ ∑ i ∈ Finset.range m, |z ((π ^ i) a) - z (π ((π ^ i) a))| +
              |z ((π ^ m) a) - z (π ((π ^ m) a))| := add_le_add ih le_rfl
  have himg_sub : (Finset.range r).image (fun i : ℕ ↦ (π ^ i) a) ⊆ permOrbit π k := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    rw [← hoa]
    exact mem_permOrbit_iff.mpr ⟨i, rfl⟩
  calc
    |z a - z b| = |z a - z ((π ^ r) a)| := by rw [hr_eq]
    _ ≤ ∑ i ∈ Finset.range r, |z ((π ^ i) a) - z (π ((π ^ i) a))| := htele r
    _ = ∑ j ∈ (Finset.range r).image (fun i : ℕ ↦ (π ^ i) a), |z j - z (π j)| :=
      (Finset.sum_image (f := fun j ↦ |z j - z (π j)|) hr_inj).symm
    _ ≤ ∑ j ∈ permOrbit π k, |z j - z (π j)| :=
      Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ abs_nonneg _

private lemma orbit_poincare_sq {n : ℕ} (π : Equiv.Perm (Fin n)) (k : Fin n)
    (z : Fin n → ℝ) (hzero : ∑ j ∈ permOrbit π k, z j = 0) :
    ∑ j ∈ permOrbit π k, z j ^ 2 ≤
      ((permOrbit π k).card : ℝ) ^ 2 * ∑ j ∈ permOrbit π k, (z j - z (π j)) ^ 2 := by
  set O := permOrbit π k
  set L : ℝ := (O.card : ℝ)
  set S : ℝ := ∑ j ∈ O, |z j - z (π j)|
  have hL_pos : 0 < L := Nat.cast_pos.mpr (permOrbit_nonempty π k).card_pos
  have habs_le : ∀ a ∈ O, |z a| ≤ S := by
    intro a ha
    have hmul : L * z a = ∑ b ∈ O, (z a - z b) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hzero, sub_zero]
    have hle : L * |z a| ≤ L * S := by
      calc
        L * |z a| = |L * z a| := by rw [abs_mul, abs_of_pos hL_pos]
        _ = |∑ b ∈ O, (z a - z b)| := by rw [hmul]
        _ ≤ ∑ b ∈ O, |z a - z b| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _b ∈ O, S := Finset.sum_le_sum fun b hb ↦ abs_sub_le_sum_permOrbit π k z ha hb
        _ = L * S := by rw [Finset.sum_const, nsmul_eq_mul]
    exact le_of_mul_le_mul_left hle hL_pos
  have hS_sq : S ^ 2 ≤ L * ∑ j ∈ O, (z j - z (π j)) ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := O) (f := fun j ↦ |z j - z (π j)|)
    simpa only [sq_abs] using hcs
  have hsum_le : ∑ a ∈ O, z a ^ 2 ≤ L * S ^ 2 := by
    calc
      ∑ a ∈ O, z a ^ 2 = ∑ a ∈ O, |z a| ^ 2 := by simp_rw [sq_abs]
      _ ≤ ∑ _a ∈ O, S ^ 2 := Finset.sum_le_sum fun a ha ↦
        pow_le_pow_left₀ (abs_nonneg _) (habs_le a ha) 2
      _ = L * S ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  calc
    ∑ a ∈ O, z a ^ 2 ≤ L * S ^ 2 := hsum_le
    _ ≤ L * (L * ∑ j ∈ O, (z j - z (π j)) ^ 2) :=
      mul_le_mul_of_nonneg_left hS_sq (le_of_lt hL_pos)
    _ = L ^ 2 * ∑ j ∈ O, (z j - z (π j)) ^ 2 := by ring

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ s, f i N) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have hhead : Tendsto (f a) atTop (𝓝 (l a)) := hf a (Finset.mem_insert_self a s)
    have htail : Tendsto (fun N : ℕ ↦ ∑ i ∈ s, f i N) atTop (𝓝 (∑ i ∈ s, l i)) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using hhead.add htail

end Helpers

/-! ### 2. Core Trajectory and Normalized Coordinate Dynamics -/

section NormalizedDynamics

/-- Along any simplex trajectory of `convexPermQSO π α hα`, the last coordinate evolves via the
one-dimensional map `fMap`. -/
theorem iterate_last_eq_fMap {n : ℕ} (π : Equiv.Perm (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {x : Fin (n + 1) → ℝ} (hx : x ∈ simplex (Fin (n + 1)))
    (t : ℕ) :
    ((convexPermQSO π α hα)^[t] x) (Fin.last n) = fMap^[t] (x (Fin.last n)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      convexPermQSO_apply_last_eq_fMap π hα ((convexPermQSO π α hα).iterate_mem_simplex t hx), ih]

/-- Normalized coordinates $y_k^{(t)} = x_k^{(t)} / (1 - x_m^{(t)})$ along the trajectory of
`convexPermQSO π α hα` starting at `x`. -/
noncomputable def normCoord {n : ℕ} (π : Equiv.Perm (Fin n)) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (x : Fin (n + 1) → ℝ) (t : ℕ) (k : Fin n) : ℝ :=
  ((convexPermQSO π α hα)^[t] x) (Fin.castSucc k) /
    (1 - ((convexPermQSO π α hα)^[t] x) (Fin.last n))

/-- Definitional unfolding of `normCoord`. -/
theorem normCoord_def {n : ℕ} (π : Equiv.Perm (Fin n)) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (x : Fin (n + 1) → ℝ) (t : ℕ) (k : Fin n) :
    normCoord π α hα x t k =
      ((convexPermQSO π α hα)^[t] x) (Fin.castSucc k) /
        (1 - ((convexPermQSO π α hα)^[t] x) (Fin.last n)) := by
  rfl

/-- Initial value of `normCoord` at `t = 0`. -/
@[simp]
theorem normCoord_zero {n : ℕ} (π : Equiv.Perm (Fin n)) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (x : Fin (n + 1) → ℝ) (k : Fin n) :
    normCoord π α hα x 0 k = x (Fin.castSucc k) / (1 - x (Fin.last n)) := by
  rw [normCoord_def]
  simp

/-- For any initial point `x ∈ simplex (Fin (n + 1)) \ gammaSet n`, the denominator
`1 - (V_α^[t] x)_m` stays strictly positive for all `t`. -/
theorem one_sub_iterate_last_pos {n : ℕ} (π : Equiv.Perm (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ simplex (Fin (n + 1)) \ gammaSet n) (t : ℕ) :
    0 < 1 - ((convexPermQSO π α hα)^[t] x) (Fin.last n) := by
  obtain ⟨hxs, hpos, hlt⟩ := mem_simplex_diff_gammaSet_iff.mp hx
  rw [iterate_last_eq_fMap π hα hxs t]
  linarith [(fMap_iterate_mem_Ioo_aux hpos hlt t).2]

/-- Exact linear recursion for the normalized coordinates:
$y_k^{(t + 1)} = \alpha y_k^{(t)} + (1 - \alpha) y_{\pi(k)}^{(t)}$. -/
theorem normCoord_succ {n : ℕ} (π : Equiv.Perm (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ simplex (Fin (n + 1)) \ gammaSet n) (t : ℕ) (k : Fin n) :
    normCoord π α hα x (t + 1) k =
      α * normCoord π α hα x t k + (1 - α) * normCoord π α hα x t (π k) := by
  obtain ⟨hxs, hpos, hlt⟩ := mem_simplex_diff_gammaSet_iff.mp hx
  set z := (convexPermQSO π α hα)^[t] x
  have hz_mem : z ∈ simplex (Fin (n + 1)) := (convexPermQSO π α hα).iterate_mem_simplex t hxs
  have hz_last : z (Fin.last n) = fMap^[t] (x (Fin.last n)) :=
    iterate_last_eq_fMap π hα hxs t
  have hz_Ioo : 0 < z (Fin.last n) ∧ z (Fin.last n) < 1 := by
    rw [hz_last]
    exact fMap_iterate_mem_Ioo_aux hpos hlt t
  have hzm_ne : z (Fin.last n) ≠ 0 := ne_of_gt hz_Ioo.1
  have h1sub_ne : 1 - z (Fin.last n) ≠ 0 := ne_of_gt (sub_pos.mpr hz_Ioo.2)
  rw [normCoord_def, normCoord_def, normCoord_def]
  simp only [Function.iterate_succ_apply']
  change (convexPermQSO π α hα z) (Fin.castSucc k) /
      (1 - (convexPermQSO π α hα z) (Fin.last n)) =
    α * (z (Fin.castSucc k) / (1 - z (Fin.last n))) +
      (1 - α) * (z (Fin.castSucc (π k)) / (1 - z (Fin.last n)))
  rw [convexPermQSO_apply_castSucc, convexPermQSO_apply_last_eq_fMap π hα hz_mem, fMap_apply]
  have hden : 1 - (2 * z (Fin.last n) ^ 2 - 2 * z (Fin.last n) + 1) =
      2 * z (Fin.last n) * (1 - z (Fin.last n)) := by
    ring
  rw [hden]
  field_simp [hzm_ne, h1sub_ne]

/-- At $\alpha = 0$, the normalized coordinates evolve purely by shifting along $\pi$:
$y_k^{(t)} = y_{\pi^t(k)}^{(0)}$. -/
theorem normCoord_zero_alpha {n : ℕ} (π : Equiv.Perm (Fin n))
    (h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ simplex (Fin (n + 1)) \ gammaSet n) (t : ℕ) (k : Fin n) :
    normCoord π 0 h0 x t k = normCoord π 0 h0 x 0 ((π ^ t) k) := by
  induction t generalizing k with
  | zero => simp
  | succ t ih =>
    rw [normCoord_succ π h0 hx t k]
    simp only [zero_mul, sub_zero, one_mul, zero_add]
    rw [ih (π k), pow_succ, Equiv.Perm.coe_mul, Function.comp_apply]

/-- At $\alpha = 1$, the normalized coordinates are constant in $t$. -/
theorem normCoord_one_alpha {n : ℕ} (π : Equiv.Perm (Fin n))
    (h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ simplex (Fin (n + 1)) \ gammaSet n) (t : ℕ) (k : Fin n) :
    normCoord π 1 h1 x t k = normCoord π 1 h1 x 0 k := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [normCoord_succ π h1 hx t k]
    simp only [one_mul, sub_self, zero_mul, add_zero, ih]

/-- When $\pi = 1$, the normalized coordinates are constant in $t$ for every $\alpha \in [0, 1]$. -/
theorem normCoord_perm_one {n : ℕ} {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {x : Fin (n + 1) → ℝ} (hx : x ∈ simplex (Fin (n + 1)) \ gammaSet n) (t : ℕ) (k : Fin n) :
    normCoord (1 : Equiv.Perm (Fin n)) α hα x t k =
      normCoord (1 : Equiv.Perm (Fin n)) α hα x 0 k := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [normCoord_succ (1 : Equiv.Perm (Fin n)) hα hx t k]
    simp only [Equiv.Perm.coe_one, id_eq]
    linarith

private lemma tendsto_normCoord_of_mem_Ioo {n : ℕ} (π : Equiv.Perm (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ simplex (Fin (n + 1)) \ gammaSet n) (k : Fin n) :
    Tendsto (fun t : ℕ ↦ normCoord π α (Set.Ioo_subset_Icc_self hα) x t k) atTop
      (𝓝 ((∑ j ∈ permOrbit π k, normCoord π α (Set.Ioo_subset_Icc_self hα) x 0 j) /
        ((permOrbit π k).card : ℝ))) := by
  have hαIcc : α ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hα
  set y : ℕ → Fin n → ℝ := normCoord π α hαIcc x
  set O := permOrbit π k
  set L : ℝ := (O.card : ℝ)
  set μ : ℝ := (∑ j ∈ O, y 0 j) / L
  have hL_ge_one : (1 : ℝ) ≤ L := Nat.one_le_cast.mpr (permOrbit_nonempty π k).card_pos
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge_one
  have hL_ne : L ≠ 0 := ne_of_gt hL_pos
  have hsum_inv : ∀ t : ℕ, ∑ j ∈ O, y t j = ∑ j ∈ O, y 0 j := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have hstep : ∑ j ∈ O, y (t + 1) j =
          α * ∑ j ∈ O, y t j + (1 - α) * ∑ j ∈ O, y t (π j) := by
        simp_rw [y, normCoord_succ π hαIcc hx t, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hstep, sum_permOrbit_comp_perm π k (y t), ih]
      ring
  have hmean_zero : ∀ t : ℕ, ∑ j ∈ O, (y t j - μ) = 0 := by
    intro t
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum_inv t]
    change ∑ j ∈ O, y 0 j - L * ((∑ j ∈ O, y 0 j) / L) = 0
    field_simp [hL_ne]
    ring
  set E : ℕ → ℝ := fun t ↦ ∑ j ∈ O, (y t j - μ) ^ 2
  have hE_nonneg : ∀ t : ℕ, 0 ≤ E t := fun t ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hE_step : ∀ t : ℕ,
      E (t + 1) = E t - α * (1 - α) * ∑ j ∈ O, ((y t j - μ) - (y t (π j) - μ)) ^ 2 := by
    intro t
    have hterm : ∀ j : Fin n,
        (y (t + 1) j - μ) ^ 2 =
          α * (y t j - μ) ^ 2 + (1 - α) * (y t (π j) - μ) ^ 2 -
            α * (1 - α) * ((y t j - μ) - (y t (π j) - μ)) ^ 2 := by
      intro j
      have hy : y (t + 1) j - μ = α * (y t j - μ) + (1 - α) * (y t (π j) - μ) := by
        have hs := normCoord_succ π hαIcc hx t j
        change y (t + 1) j = α * y t j + (1 - α) * y t (π j) at hs
        linarith
      rw [hy]
      ring
    simp only [E]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_permOrbit_comp_perm π k (fun j ↦ (y t j - μ) ^ 2)]
    ring
  set q : ℝ := 1 - α * (1 - α) / L ^ 2
  have hα_prod_pos : 0 < α * (1 - α) := mul_pos hα.1 (sub_pos.mpr hα.2)
  have hα_prod_le : α * (1 - α) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (α - 1 / 2)]
  have hL_sq_ge : (1 : ℝ) ≤ L ^ 2 := by nlinarith
  have hL_sq_pos : 0 < L ^ 2 := by positivity
  have hq_nonneg : 0 ≤ q := by
    have hdiv : α * (1 - α) / L ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ hL_sq_pos]
      nlinarith
    linarith
  have hq_lt_one : q < 1 := by
    have hdiv : 0 < α * (1 - α) / L ^ 2 := div_pos hα_prod_pos hL_sq_pos
    linarith
  have hE_le : ∀ t : ℕ, E (t + 1) ≤ q * E t := by
    intro t
    have hpoinc := orbit_poincare_sq π k (fun j ↦ y t j - μ) (hmean_zero t)
    have hdir : E t / L ^ 2 ≤ ∑ j ∈ O, ((y t j - μ) - (y t (π j) - μ)) ^ 2 :=
      (div_le_iff₀' hL_sq_pos).mpr hpoinc
    rw [hE_step t]
    have hmul : α * (1 - α) * (E t / L ^ 2) ≤
        α * (1 - α) * ∑ j ∈ O, ((y t j - μ) - (y t (π j) - μ)) ^ 2 :=
      mul_le_mul_of_nonneg_left hdir (le_of_lt hα_prod_pos)
    have hrw : q * E t = E t - α * (1 - α) * (E t / L ^ 2) := by
      simp only [q]
      ring
    linarith
  have hE_bound : ∀ t : ℕ, E t ≤ q ^ t * E 0 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      calc
        E (t + 1) ≤ q * E t := hE_le t
        _ ≤ q * (q ^ t * E 0) := mul_le_mul_of_nonneg_left ih hq_nonneg
        _ = q ^ (t + 1) * E 0 := by rw [pow_succ']; ring
  have hE_tendsto : Tendsto E atTop (𝓝 (0 : ℝ)) := by
    have hq_abs : |q| < 1 := by
      rw [abs_of_nonneg hq_nonneg]
      exact hq_lt_one
    have htop : Tendsto (fun t : ℕ ↦ q ^ t * E 0) atTop (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq_abs).mul_const (E 0)
    exact squeeze_zero hE_nonneg hE_bound htop
  have hsq_tendsto : Tendsto (fun t : ℕ ↦ (y t k - μ) ^ 2) atTop (𝓝 (0 : ℝ)) := by
    refine squeeze_zero (fun t ↦ sq_nonneg _) (fun t ↦ ?_) hE_tendsto
    exact Finset.single_le_sum (f := fun j ↦ (y t j - μ) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (mem_permOrbit_self π k)
  rw [Metric.tendsto_atTop] at hsq_tendsto ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hsq_tendsto (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun t ht ↦ ?_⟩
  have hlt := hN t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hlt
  rw [Real.dist_eq]
  have habs_sq : |y t k - μ| ^ 2 < ε ^ 2 := by
    simpa [sq_abs] using hlt
  nlinarith [abs_nonneg (y t k - μ)]

/-- For every $\alpha \in (0, 1)$ and every initial point `x ∈ simplex (Fin (n + 1)) \ gammaSet n`,
the trajectory `(convexPermQSO π α hα)^[t] x` converges to `convexLimitPt π x`. -/
theorem tendsto_convexPermQSO_iterate_convexLimitPt {n : ℕ} (π : Equiv.Perm (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ simplex (Fin (n + 1)) \ gammaSet n) :
    Tendsto (fun t : ℕ ↦ (convexPermQSO π α (Set.Ioo_subset_Icc_self hα))^[t] x) atTop
      (𝓝 (convexLimitPt π x)) := by
  have hαIcc : α ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hα
  obtain ⟨hxs, hpos, hlt⟩ := mem_simplex_diff_gammaSet_iff.mp hx
  have hlast : Tendsto (fun t : ℕ ↦ ((convexPermQSO π α hαIcc)^[t] x) (Fin.last n)) atTop
      (𝓝 (1 / 2 : ℝ)) := by
    simp_rw [iterate_last_eq_fMap π hαIcc hxs]
    exact tendsto_fMap_iterate_half_aux hpos hlt
  rw [tendsto_pi_nhds]
  intro i
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · simpa only [convexLimitPt_last] using hlast
  · have hnorm := tendsto_normCoord_of_mem_Ioo π hα hx k
    have h1sub : Tendsto (fun t : ℕ ↦ 1 - ((convexPermQSO π α hαIcc)^[t] x) (Fin.last n)) atTop
        (𝓝 (1 - 1 / 2 : ℝ)) :=
      tendsto_const_nhds.sub hlast
    have hprod := hnorm.mul h1sub
    have heq_fn :
        (fun t : ℕ ↦ ((convexPermQSO π α hαIcc)^[t] x) (Fin.castSucc k)) =
          fun t : ℕ ↦ normCoord π α hαIcc x t k *
            (1 - ((convexPermQSO π α hαIcc)^[t] x) (Fin.last n)) := by
      ext t
      have hden_ne : 1 - ((convexPermQSO π α hαIcc)^[t] x) (Fin.last n) ≠ 0 :=
        ne_of_gt (one_sub_iterate_last_pos π hαIcc hx t)
      rw [normCoord_def]
      field_simp [hden_ne]
    have hlim_eq :
        (∑ j ∈ permOrbit π k, normCoord π α hαIcc x 0 j) / ((permOrbit π k).card : ℝ) *
            (1 - 1 / 2 : ℝ) =
          convexLimitPt π x (Fin.castSucc k) := by
      simp_rw [normCoord_zero, div_eq_mul_inv, ← Finset.sum_mul, convexLimitPt_castSucc]
      have h1x_ne : 1 - x (Fin.last n) ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
      have hcard_ne : ((permOrbit π k).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (permOrbit_nonempty π k).card_pos.ne'
      field_simp [h1x_ne, hcard_ne]
      ring
    rw [heq_fn, ← hlim_eq]
    exact hprod

/-- For every `x ∈ simplex (Fin (n + 1)) \ gammaSet n`, the limit point `convexLimitPt π x` lies
in the fixed-point manifold `fixedManifold π`. -/
theorem convexLimitPt_mem_fixedManifold {n : ℕ} (π : Equiv.Perm (Fin n))
    {x : Fin (n + 1) → ℝ} (hx : x ∈ simplex (Fin (n + 1)) \ gammaSet n) :
    convexLimitPt π x ∈ fixedManifold π := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have htend := tendsto_convexPermQSO_iterate_convexLimitPt π hhalf hx
  have hmem : convexLimitPt π x ∈ simplex (Fin (n + 1)) :=
    (mem_simplex_and_isFixedPt_of_tendsto_iterate _ hx.1 htend).1
  rw [mem_fixedManifold_iff]
  refine ⟨hmem, ?_, convexLimitPt_last π x⟩
  intro τ hτ k hk l hl
  obtain ⟨hcyc, hagree⟩ := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hτ
  have hsame : τ.SameCycle k l := hcyc.sameCycle (by rwa [← Equiv.Perm.mem_support])
    (by rwa [← Equiv.Perm.mem_support])
  obtain ⟨i, rfl⟩ := hsame
  set d := orderOf τ
  have hd_pos : 0 < d := orderOf_pos τ
  have hd_ne : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hrem_nonneg : 0 ≤ i % (d : ℤ) := Int.emod_nonneg i hd_ne
  set m : ℕ := (i % (d : ℤ)).toNat
  have hm_cast : (m : ℤ) = i % (d : ℤ) := Int.toNat_of_nonneg hrem_nonneg
  have hzpow_eq : τ ^ i = τ ^ m := by
    have hdiv : i % (d : ℤ) + (d : ℤ) * (i / (d : ℤ)) = i := Int.emod_add_mul_ediv i (d : ℤ)
    calc
      τ ^ i = τ ^ (i % (d : ℤ) + (d : ℤ) * (i / (d : ℤ))) := by rw [hdiv]
      _ = τ ^ (i % (d : ℤ)) * (τ ^ (d : ℤ)) ^ (i / (d : ℤ)) := by rw [zpow_add, zpow_mul]
      _ = τ ^ (i % (d : ℤ)) * ((τ ^ d) ^ (i / (d : ℤ))) := by rw [zpow_natCast]
      _ = τ ^ (i % (d : ℤ)) := by rw [pow_orderOf_eq_one, one_zpow, mul_one]
      _ = τ ^ (m : ℤ) := by rw [← hm_cast]
      _ = τ ^ m := zpow_natCast τ m
  have hl_eq : (τ ^ i) k = (τ ^ m) k := congrFun (congrArg DFunLike.coe hzpow_eq) k
  have hpow_eq : ∀ r : ℕ, (τ ^ r) k ∈ τ.support ∧ (π ^ r) k = (τ ^ r) k := by
    intro r
    induction r with
    | zero => exact ⟨hk, rfl⟩
    | succ r ih =>
      have hstep : π ((τ ^ r) k) = τ ((τ ^ r) k) := (hagree ((τ ^ r) k) ih.1).symm
      refine ⟨?_, ?_⟩
      · rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.apply_mem_support]
        exact ih.1
      · rw [pow_succ', pow_succ', Equiv.Perm.coe_mul, Equiv.Perm.coe_mul,
          Function.comp_apply, Function.comp_apply, ih.2, hstep]
  have hl_mem : (τ ^ i) k ∈ permOrbit π k := by
    rw [hl_eq]
    exact mem_permOrbit_iff.mpr ⟨m, (hpow_eq m).2⟩
  have horb : permOrbit π ((τ ^ i) k) = permOrbit π k := permOrbit_eq_of_mem hl_mem
  rw [convexLimitPt_castSucc, convexLimitPt_castSucc, horb]

/-! ### 3. Monotonicity of the Cycle Minimum Functional $\psi_i$ -/

/-- The cycle minimum functional $\psi_\tau(x) = \min_{k \in \mathrm{supp}(\tau)} x_k$ from
equation (11) of the paper's proof of Theorem 3.5(ii) (defaulting to `0` on empty support). -/
def cycleMin {n : ℕ} (τ : Equiv.Perm (Fin n)) (x : Fin (n + 1) → ℝ) : ℝ :=
  if h : τ.support.Nonempty then τ.support.inf' h (fun k ↦ x (Fin.castSucc k)) else 0

/-- Definitional unfolding of `cycleMin`. -/
theorem cycleMin_def {n : ℕ} (τ : Equiv.Perm (Fin n)) (x : Fin (n + 1) → ℝ) :
    cycleMin τ x =
      if h : τ.support.Nonempty then τ.support.inf' h (fun k ↦ x (Fin.castSucc k)) else 0 := by
  rfl

/-- Equation (11) of the paper: on `upperSimplex n`, for every cycle factor
`τ ∈ π.cycleFactorsFinset`, $\psi_\tau(V_\alpha(x)) \ge \psi_\tau(x)$. -/
theorem cycleMin_le_cycleMin_convexPermQSO {n : ℕ} (π : Equiv.Perm (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ π.cycleFactorsFinset)
    {x : Fin (n + 1) → ℝ} (hx : x ∈ upperSimplex n) :
    cycleMin τ x ≤ cycleMin τ (convexPermQSO π α hα x) := by
  obtain ⟨hx_mem, hx_half⟩ := mem_upperSimplex_iff.mp hx
  obtain ⟨hcyc, hagree⟩ := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hτ
  have hne : τ.support.Nonempty := hcyc.nonempty_support
  simp only [cycleMin_def, hne, ↓reduceDIte]
  refine Finset.le_inf' hne _ fun k hk ↦ ?_
  have hπk : π k = τ k := (hagree k hk).symm
  have hπk_mem : π k ∈ τ.support := by
    rw [hπk, Equiv.Perm.apply_mem_support]
    exact hk
  have hxk_ge : τ.support.inf' hne (fun j ↦ x (Fin.castSucc j)) ≤ x (Fin.castSucc k) :=
    Finset.inf'_le (fun j ↦ x (Fin.castSucc j)) hk
  have hxπk_ge : τ.support.inf' hne (fun j ↦ x (Fin.castSucc j)) ≤ x (Fin.castSucc (π k)) :=
    Finset.inf'_le (fun j ↦ x (Fin.castSucc j)) hπk_mem
  have h1m : 1 ≤ 2 * x (Fin.last n) := by linarith
  have hnonneg : 0 ≤ α * x (Fin.castSucc k) + (1 - α) * x (Fin.castSucc (π k)) :=
    add_nonneg
      (mul_nonneg hα.1 (nonneg_of_mem_simplex hx_mem _))
      (mul_nonneg (sub_nonneg.mpr hα.2) (nonneg_of_mem_simplex hx_mem _))
  rw [convexPermQSO_apply_castSucc]
  calc
    τ.support.inf' hne (fun j ↦ x (Fin.castSucc j))
        = α * τ.support.inf' hne (fun j ↦ x (Fin.castSucc j)) +
            (1 - α) * τ.support.inf' hne (fun j ↦ x (Fin.castSucc j)) := by ring
    _ ≤ α * x (Fin.castSucc k) + (1 - α) * x (Fin.castSucc (π k)) :=
      add_le_add (mul_le_mul_of_nonneg_left hxk_ge hα.1)
        (mul_le_mul_of_nonneg_left hxπk_ge (sub_nonneg.mpr hα.2))
    _ = 1 * (α * x (Fin.castSucc k) + (1 - α) * x (Fin.castSucc (π k))) := (one_mul _).symm
    _ ≤ 2 * x (Fin.last n) * (α * x (Fin.castSucc k) + (1 - α) * x (Fin.castSucc (π k))) :=
      mul_le_mul_of_nonneg_right h1m hnonneg

/-- Equation (12) of the paper: for `x ∈ upperSimplex n`, the sequence
`t ↦ cycleMin τ ((convexPermQSO π α hα)^[t] x)` is monotone increasing. -/
theorem cycleMin_iterate_mono {n : ℕ} (π : Equiv.Perm (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ π.cycleFactorsFinset)
    {x : Fin (n + 1) → ℝ} (hx : x ∈ upperSimplex n) :
    Monotone (fun t : ℕ ↦ cycleMin τ ((convexPermQSO π α hα)^[t] x)) := by
  have hx_mem : x ∈ simplex (Fin (n + 1)) := (mem_upperSimplex_iff.mp hx).1
  refine monotone_nat_of_le_succ fun t ↦ ?_
  rw [Function.iterate_succ_apply']
  have hmem : (convexPermQSO π α hα)^[t] x ∈ upperSimplex n := by
    cases t with
    | zero => exact hx
    | succ m => exact convexPermQSO_iterate_mem_upperSimplex π hα hx_mem (Nat.succ_pos m)
  exact cycleMin_le_cycleMin_convexPermQSO π hα hτ hmem

end NormalizedDynamics

/-! ### 4. Theorem 3.1 (`CiM-647-Jamilov.tex:230-237`): Limit Sets of $V_\pi$ -/

section TheoremPertr

/-- The least common multiple of the orders of the cycle factors of `π` equals `orderOf π`. -/
theorem lcm_cycleFactorsFinset_orderOf {n : ℕ} (π : Equiv.Perm (Fin n)) :
    π.cycleFactorsFinset.lcm orderOf = orderOf π := by
  have hcongr : π.cycleFactorsFinset.lcm orderOf =
      π.cycleFactorsFinset.lcm (fun τ ↦ τ.support.card) := by
    refine Finset.lcm_congr rfl fun τ hτ ↦ ?_
    exact (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hτ).1.orderOf
  rw [hcongr, ← Equiv.Perm.lcm_cycleType π, Equiv.Perm.cycleType_def]
  rfl

private lemma convexPermQSO_apply_eq_lastVertex_of_mem_gammaSet {n : ℕ} (π : Equiv.Perm (Fin n))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {x : Fin (n + 1) → ℝ} (hx : x ∈ gammaSet n) :
    convexPermQSO π α hα x = lastVertex n := by
  rcases mem_gammaSet_iff.mp hx with ⟨hxs, h0⟩ | rfl
  · rw [eq_lastVertex_iff_last_eq_one ((convexPermQSO π α hα).apply_mem_simplex hxs),
      convexPermQSO_apply_last_eq_fMap π hα hxs, h0, fMap_apply]
    norm_num
  · have hxs := lastVertex_mem_simplex n
    rw [eq_lastVertex_iff_last_eq_one ((convexPermQSO π α hα).apply_mem_simplex hxs),
      convexPermQSO_apply_last_eq_fMap π hα hxs, lastVertex_last, fMap_apply]
    norm_num

/-- Every trajectory of `convexPermQSO π α hα` starting in `gammaSet n` hits `lastVertex n` in
one step and converges to `lastVertex n`. -/
theorem tendsto_convexPermQSO_iterate_lastVertex {n : ℕ} (π : Equiv.Perm (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {x : Fin (n + 1) → ℝ} (hx : x ∈ gammaSet n) :
    Tendsto (fun t : ℕ ↦ (convexPermQSO π α hα)^[t] x) atTop (𝓝 (lastVertex n)) := by
  have heq : ∀ m : ℕ, (convexPermQSO π α hα)^[m + 1] x = lastVertex n := by
    intro m
    induction m with
    | zero =>
      simpa using convexPermQSO_apply_eq_lastVertex_of_mem_gammaSet π hα hx
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      exact convexPermQSO_apply_eq_lastVertex_of_mem_gammaSet π hα
        (mem_gammaSet_iff.mpr (Or.inr rfl))
  refine tendsto_atTop_of_eventually_const (i₀ := 1) fun t ht ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  exact heq m

/-- Every trajectory of `permQSO π` starting in `gammaSet n` converges to `lastVertex n`. -/
theorem tendsto_permQSO_iterate_lastVertex {n : ℕ} (π : Equiv.Perm (Fin n))
    {x : Fin (n + 1) → ℝ} (hx : x ∈ gammaSet n) :
    Tendsto (fun t : ℕ ↦ (permQSO π)^[t] x) atTop (𝓝 (lastVertex n)) := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
  rw [← convexPermQSO_zero π h0]
  exact tendsto_convexPermQSO_iterate_lastVertex π h0 hx

/-- Along `q ↦ q * orderOf π + r`, the trajectory of `permQSO π` starting at
`x ∈ simplex (Fin (n + 1)) \ gammaSet n` converges to `permLimitPt π r x`. -/
theorem tendsto_permQSO_iterate_subseq_permLimitPt {n : ℕ} (π : Equiv.Perm (Fin n))
    {x : Fin (n + 1) → ℝ} (hx : x ∈ simplex (Fin (n + 1)) \ gammaSet n) (r : ℕ) :
    Tendsto (fun q : ℕ ↦ (permQSO π)^[q * orderOf π + r] x) atTop (𝓝 (permLimitPt π r x)) := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
  obtain ⟨hxs, hpos, hlt⟩ := mem_simplex_diff_gammaSet_iff.mp hx
  have hs_pos : 0 < orderOf π := orderOf_pos π
  have hsub_atTop : Tendsto (fun q : ℕ ↦ q * orderOf π + r) atTop atTop :=
    Filter.tendsto_atTop_mono (fun q ↦ Nat.le_add_right (q * orderOf π) r)
      (Filter.tendsto_atTop_mono (fun q ↦ Nat.le_mul_of_pos_right q hs_pos) tendsto_id)
  have hlast : Tendsto (fun q : ℕ ↦ ((convexPermQSO π 0 h0)^[q * orderOf π + r] x) (Fin.last n))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    simp_rw [iterate_last_eq_fMap π h0 hxs]
    exact (tendsto_fMap_iterate_half_aux hpos hlt).comp hsub_atTop
  rw [← convexPermQSO_zero π h0, tendsto_pi_nhds]
  intro i
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · simpa only [permLimitPt_last] using hlast
  · have hpow : ∀ q : ℕ, π ^ (q * orderOf π + r) = π ^ r := fun q ↦ by
      rw [pow_add, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]
    have heq_fn :
        (fun q : ℕ ↦ ((convexPermQSO π 0 h0)^[q * orderOf π + r] x) (Fin.castSucc k)) =
          fun q : ℕ ↦ (x (Fin.castSucc ((π ^ r) k)) / (1 - x (Fin.last n))) *
            (1 - ((convexPermQSO π 0 h0)^[q * orderOf π + r] x) (Fin.last n)) := by
      ext q
      have hnc := normCoord_zero_alpha π h0 hx (q * orderOf π + r) k
      rw [hpow q, normCoord_zero, normCoord_def] at hnc
      have hden_ne :
          1 - ((convexPermQSO π 0 h0)^[q * orderOf π + r] x) (Fin.last n) ≠ 0 :=
        ne_of_gt (one_sub_iterate_last_pos π h0 hx (q * orderOf π + r))
      calc
        ((convexPermQSO π 0 h0)^[q * orderOf π + r] x) (Fin.castSucc k)
            = (((convexPermQSO π 0 h0)^[q * orderOf π + r] x) (Fin.castSucc k) /
                (1 - ((convexPermQSO π 0 h0)^[q * orderOf π + r] x) (Fin.last n))) *
              (1 - ((convexPermQSO π 0 h0)^[q * orderOf π + r] x) (Fin.last n)) := by
              field_simp [hden_ne]
        _ = (x (Fin.castSucc ((π ^ r) k)) / (1 - x (Fin.last n))) *
              (1 - ((convexPermQSO π 0 h0)^[q * orderOf π + r] x) (Fin.last n)) := by
              rw [hnc]
    have h1sub :
        Tendsto (fun q : ℕ ↦ 1 - ((convexPermQSO π 0 h0)^[q * orderOf π + r] x) (Fin.last n))
          atTop (𝓝 (1 - 1 / 2 : ℝ)) :=
      tendsto_const_nhds.sub hlast
    have hlim_eq :
        (x (Fin.castSucc ((π ^ r) k)) / (1 - x (Fin.last n))) * (1 - 1 / 2 : ℝ) =
          permLimitPt π r x (Fin.castSucc k) := by
      rw [permLimitPt_castSucc]
      have h1x_ne : 1 - x (Fin.last n) ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
      field_simp [h1x_ne]
      ring
    rw [heq_fn, ← hlim_eq]
    exact tendsto_const_nhds.mul h1sub

/-- For `π = 1` and `x ∈ simplex (Fin (n + 1)) \ gammaSet n`, the trajectory of `permQSO 1`
converges to `idLimitPt x`. -/
theorem tendsto_permQSO_one_iterate_idLimitPt {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : x ∈ simplex (Fin (n + 1)) \ gammaSet n) :
    Tendsto (fun t : ℕ ↦ (permQSO (1 : Equiv.Perm (Fin n)))^[t] x) atTop (𝓝 (idLimitPt x)) := by
  have h := tendsto_permQSO_iterate_subseq_permLimitPt (1 : Equiv.Perm (Fin n)) hx 0
  have hord : orderOf (1 : Equiv.Perm (Fin n)) = 1 := orderOf_one
  have hpt : permLimitPt (1 : Equiv.Perm (Fin n)) 0 x = idLimitPt x := by
    ext i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simp
    · simp
  simpa only [hord, mul_one, add_zero, hpt] using h

private lemma omegaLimitSet_permQSO_eq_range_aux {n : ℕ} (π : Equiv.Perm (Fin n))
    {x : Fin (n + 1) → ℝ} (hx : x ∈ simplex (Fin (n + 1)) \ gammaSet n) :
    omegaLimitSet (permQSO π) x =
      Set.range (fun r : Fin (π.cycleFactorsFinset.lcm orderOf) ↦ permLimitPt π r x) := by
  set s := π.cycleFactorsFinset.lcm orderOf
  have hs_eq : s = orderOf π := lcm_cycleFactorsFinset_orderOf π
  have hs_pos : 0 < s := hs_eq ▸ orderOf_pos π
  have : Nonempty (Fin s) := ⟨⟨0, hs_pos⟩⟩
  ext y
  rw [mem_omegaLimitSet_iff]
  constructor
  · intro hy
    by_contra hnot
    have hdist_pos : ∀ r : Fin s, 0 < dist y (permLimitPt π r x) := fun r ↦
      dist_pos.mpr fun heq ↦ hnot ⟨r, heq.symm⟩
    set ε : ℝ :=
      Finset.univ.inf' Finset.univ_nonempty (fun r : Fin s ↦ dist y (permLimitPt π r x) / 2)
    have hε_pos : 0 < ε := by
      rw [Finset.lt_inf'_iff]
      exact fun r _ ↦ half_pos (hdist_pos r)
    have hQ : ∀ r : Fin s, ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q →
        dist ((permQSO π)^[q * s + r.1] x) (permLimitPt π r x) < ε := by
      intro r
      have ht := tendsto_permQSO_iterate_subseq_permLimitPt π hx r.1
      rw [← hs_eq, Metric.tendsto_atTop] at ht
      exact ht ε hε_pos
    choose Q hQ using hQ
    set Qmax : ℕ := Finset.univ.sup Q
    have hev : ∀ t : ℕ, Qmax * s ≤ t → (permQSO π)^[t] x ∉ Metric.ball y ε := by
      intro t ht hball
      have hq_ge : Qmax ≤ t / s := (Nat.le_div_iff_mul_le hs_pos).mpr ht
      let r : Fin s := ⟨t % s, Nat.mod_lt t hs_pos⟩
      have hQr : Q r ≤ t / s := le_trans (Finset.le_sup (Finset.mem_univ r)) hq_ge
      have ht_eq : (t / s) * s + r.1 = t := by
        simpa [r, Nat.mul_comm] using Nat.div_add_mod t s
      have hclose : dist ((permQSO π)^[t] x) (permLimitPt π r x) < ε := by
        rw [← ht_eq]
        exact hQ r (t / s) hQr
      have hfar : 2 * ε ≤ dist y (permLimitPt π r x) := by
        have hle : ε ≤ dist y (permLimitPt π r x) / 2 :=
          Finset.inf'_le (fun j : Fin s ↦ dist y (permLimitPt π j x) / 2) (Finset.mem_univ r)
        linarith
      have hball' : dist ((permQSO π)^[t] x) y < ε := Metric.mem_ball.mp hball
      have htri := dist_triangle y ((permQSO π)^[t] x) (permLimitPt π r x)
      rw [dist_comm y ((permQSO π)^[t] x)] at htri
      linarith
    have hfreq := (mapClusterPt_iff_frequently.mp hy) (Metric.ball y ε)
      (Metric.ball_mem_nhds y hε_pos)
    rw [Filter.frequently_atTop] at hfreq
    obtain ⟨t, ht, hmem⟩ := hfreq (Qmax * s)
    exact hev t ht hmem
  · rintro ⟨r, rfl⟩
    have hsub_atTop : Tendsto (fun q : ℕ ↦ q * orderOf π + r.1) atTop atTop :=
      Filter.tendsto_atTop_mono (fun q ↦ Nat.le_add_right (q * orderOf π) r.1)
        (Filter.tendsto_atTop_mono (fun q ↦ Nat.le_mul_of_pos_right q (orderOf_pos π)) tendsto_id)
    have ht := tendsto_permQSO_iterate_subseq_permLimitPt π hx r.1
    have hle : map (fun q : ℕ ↦ (permQSO π)^[q * orderOf π + r.1] x) atTop ≤
        map (fun t : ℕ ↦ (permQSO π)^[t] x) atTop := by
      change map ((fun t : ℕ ↦ (permQSO π)^[t] x) ∘ fun q : ℕ ↦ q * orderOf π + r.1) atTop ≤ _
      rw [← Filter.map_map]
      exact Filter.map_mono hsub_atTop
    exact ClusterPt.mono ht.mapClusterPt hle

/-- For `x ∈ simplex (Fin (n + 1)) \ gammaSet n`, applying `permQSO π` shifts `permLimitPt π r x`
to `permLimitPt π (r + 1) x`, showing that `permLimitPt π r x = (permQSO π)^[r] (permLimitPt π 0 x)`
traces the periodic orbit of limit points. -/
theorem permQSO_apply_permLimitPt {n : ℕ} (π : Equiv.Perm (Fin n)) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ simplex (Fin (n + 1)) \ gammaSet n) (r : ℕ) :
    permQSO π (permLimitPt π r x) = permLimitPt π (r + 1) x := by
  obtain ⟨hxs, _, hlt⟩ := mem_simplex_diff_gammaSet_iff.mp hx
  have h1x_ne : 1 - x (Fin.last n) ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
  have hsum_cast : ∑ k : Fin n, x (Fin.castSucc k) = 1 - x (Fin.last n) := by
    have htot := sum_eq_one_of_mem_simplex hxs
    rw [Fin.sum_univ_castSucc] at htot
    linarith
  have hsum_perm : ∑ k : Fin n, x (Fin.castSucc ((π ^ r) k)) = 1 - x (Fin.last n) := by
    rw [Equiv.sum_comp (π ^ r) (fun k : Fin n ↦ x (Fin.castSucc k)), hsum_cast]
  ext i
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · rw [permQSO_apply_last, permLimitPt_last, permLimitPt_last]
    have hsum_div : ∑ k : Fin n, permLimitPt π r x (Fin.castSucc k) = 1 / 2 := by
      simp_rw [permLimitPt_castSucc, div_eq_mul_inv]
      rw [← Finset.sum_mul, hsum_perm]
      field_simp [h1x_ne]
    rw [hsum_div]
    norm_num
  · rw [permQSO_apply_castSucc, permLimitPt_last, permLimitPt_castSucc, permLimitPt_castSucc]
    have hpow : (π ^ r) (π k) = (π ^ (r + 1)) k := by
      rw [pow_succ, Equiv.Perm.coe_mul, Function.comp_apply]
    rw [hpow]
    ring

/-- Each limit point `permLimitPt π r x` is a periodic point of `permQSO π` of period dividing
$s = \mathrm{lcm}\{\mathrm{ord}(\tau) : \tau \in \mathrm{cycles}(\pi)\}$. -/
theorem permLimitPt_isPeriodicPt {n : ℕ} (π : Equiv.Perm (Fin n)) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ simplex (Fin (n + 1)) \ gammaSet n) (r : ℕ) :
    Function.IsPeriodicPt (permQSO π) (π.cycleFactorsFinset.lcm orderOf) (permLimitPt π r x) := by
  have hiter : ∀ m : ℕ, (permQSO π)^[m] (permLimitPt π r x) = permLimitPt π (r + m) x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, permQSO_apply_permLimitPt π hx (r + m), Nat.add_assoc]
  rw [Function.IsPeriodicPt, Function.IsFixedPt, hiter, lcm_cycleFactorsFinset_orderOf]
  ext i
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · simp
  · simp only [permLimitPt_castSucc, pow_add, pow_orderOf_eq_one, mul_one]

/-- Theorem 3.1(i) (`CiM-647-Jamilov.tex:232-233`): for `x ∈ gammaSet n`,
$\omega_{V_\pi}(x) = \{\mathbf{e}_m\}$. -/
theorem thm_pertr_i {n : ℕ} (π : Equiv.Perm (Fin n)) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ gammaSet n) :
    omegaLimitSet (permQSO π) x = {lastVertex n} :=
  omegaLimitSet_eq_singleton_of_tendsto (permQSO π) (tendsto_permQSO_iterate_lastVertex π hx)

/-- Theorem 3.1(ii) (`CiM-647-Jamilov.tex:234`): if $\pi = \mathrm{Id}$ and
`x ∈ simplex (Fin (n + 1)) \ gammaSet n`, then $\omega_{V_\pi}(x) = \{\widetilde{\mathbf{x}}\}$. -/
theorem thm_pertr_ii {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : π = 1)
    {x : Fin (n + 1) → ℝ} (hx : x ∈ simplex (Fin (n + 1)) \ gammaSet n) :
    omegaLimitSet (permQSO π) x = {idLimitPt x} := by
  subst hπ
  exact omegaLimitSet_eq_singleton_of_tendsto (permQSO 1)
    (tendsto_permQSO_one_iterate_idLimitPt hx)

/-- Theorem 3.1(iii) (`CiM-647-Jamilov.tex:235`): for any permutation $\pi$ (in particular
$\pi \neq \mathrm{Id}$) and `x ∈ simplex (Fin (n + 1)) \ gammaSet n`,
$\omega_{V_\pi}(x) = \{\mathbf{x}_\xi^r : 0 \le r < s\}$ where
$s = \mathrm{lcm}\{\mathrm{ord}(\tau) : \tau \in \mathrm{cycles}(\pi)\}$. -/
theorem thm_pertr_iii {n : ℕ} (π : Equiv.Perm (Fin n))
    {x : Fin (n + 1) → ℝ} (hx : x ∈ simplex (Fin (n + 1)) \ gammaSet n) :
    omegaLimitSet (permQSO π) x =
      Set.range (fun r : Fin (π.cycleFactorsFinset.lcm orderOf) ↦ permLimitPt π r x) :=
  omegaLimitSet_permQSO_eq_range_aux π hx

end TheoremPertr

/-! ### 5. Theorem 3.5 (`CiM-647-Jamilov.tex:400-408`): Limit Sets of $V_\alpha$ -/

section TheoremPertrcc

/-- Theorem 3.5(i) (`CiM-647-Jamilov.tex:402-403`): for `x ∈ gammaSet n`,
$\omega_{V_\alpha}(x) = \{\mathbf{e}_m\}$. -/
theorem thm_pertrcc_i {n : ℕ} (π : Equiv.Perm (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {x : Fin (n + 1) → ℝ} (hx : x ∈ gammaSet n) :
    omegaLimitSet (convexPermQSO π α hα) x = {lastVertex n} :=
  omegaLimitSet_eq_singleton_of_tendsto (convexPermQSO π α hα)
    (tendsto_convexPermQSO_iterate_lastVertex π hα hx)

/-- Theorem 3.5(ii) (`CiM-647-Jamilov.tex:404`): for $\alpha \in (0, 1)$, any permutation $\pi$
(in particular $\pi \neq \mathrm{Id}$), and any `x ∈ simplex (Fin (n + 1)) \ gammaSet n`
(in particular `x ∈ simplex (Fin (n + 1)) \ (gammaSet n ∪ fixedManifold π)`), the limit point
`convexLimitPt π x` belongs to `fixedManifold π` and
$\omega_{V_\alpha}(x) = \{\mathrm{convexLimitPt}\ \pi\ x\}$. -/
theorem thm_pertrcc_ii {n : ℕ} (π : Equiv.Perm (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ simplex (Fin (n + 1)) \ gammaSet n) :
    convexLimitPt π x ∈ fixedManifold π ∧
      omegaLimitSet (convexPermQSO π α (Set.Ioo_subset_Icc_self hα)) x =
        {convexLimitPt π x} :=
  ⟨convexLimitPt_mem_fixedManifold π hx,
    omegaLimitSet_eq_singleton_of_tendsto _
      (tendsto_convexPermQSO_iterate_convexLimitPt π hα hx)⟩

/-- Theorem 3.5(iii) (`CiM-647-Jamilov.tex:405`): for $\alpha = 0$, any permutation $\pi$ (in
particular $\pi \neq \mathrm{Id}$), and `x ∈ simplex (Fin (n + 1)) \ gammaSet n`,
$\omega_{V_\alpha}(x)$ is the periodic cycle of limit points of $V_\pi$. -/
theorem thm_pertrcc_iii {n : ℕ} (π : Equiv.Perm (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hα0 : α = 0) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ simplex (Fin (n + 1)) \ gammaSet n) :
    omegaLimitSet (convexPermQSO π α hα) x =
      Set.range (fun r : Fin (π.cycleFactorsFinset.lcm orderOf) ↦ permLimitPt π r x) := by
  subst hα0
  rw [convexPermQSO_zero π hα]
  exact thm_pertr_iii π hx

/-- Theorem 3.5(iv) (`CiM-647-Jamilov.tex:406`): for $\alpha = 1$, any permutation $\pi$ (in
particular $\pi \neq \mathrm{Id}$), and `x ∈ simplex (Fin (n + 1)) \ gammaSet n`,
$\omega_{V_\alpha}(x) = \{\widetilde{\mathbf{x}}\}$. -/
theorem thm_pertrcc_iv {n : ℕ} (π : Equiv.Perm (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hα1 : α = 1) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ simplex (Fin (n + 1)) \ gammaSet n) :
    omegaLimitSet (convexPermQSO π α hα) x = {idLimitPt x} := by
  subst hα1
  rw [convexPermQSO_one π hα]
  exact thm_pertr_ii rfl hx

/-- Counterexample showing the necessity of `x ∉ gammaSet n` in Theorems 3.1(iii) and 3.5(iii):
on $S^2$ (`Fin 3`) with $\pi = (0\ 1) \neq 1$, $\alpha = 0$, and $x = (1, 0, 0) \in \Gamma$
(so $1 - x_m = 1 \neq 0$), $\omega_{V_\pi}(x) = \omega_{V_0}(x) = \{\mathbf{e}_3\}$ disagrees
with the periodic limit cycle $\{\mathbf{x}_\xi^r\}$ (whose last coordinate is $1/2$). -/
theorem thm_pertr_iii_counterexample_gammaSet
    (h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one) :
    let π : Equiv.Perm (Fin 2) := Equiv.swap (0 : Fin 2) 1
    let x : Fin 3 → ℝ := ![(1 : ℝ), 0, 0]
    π ≠ 1 ∧
    x ∈ gammaSet 2 ∧
    1 - x (Fin.last 2) ≠ 0 ∧
    omegaLimitSet (permQSO π) x ≠
      Set.range (fun r : Fin (π.cycleFactorsFinset.lcm orderOf) ↦ permLimitPt π r x) ∧
    omegaLimitSet (convexPermQSO π 0 h0) x ≠
      Set.range (fun r : Fin (π.cycleFactorsFinset.lcm orderOf) ↦ permLimitPt π r x) := by
  intro π x
  have hπne : π ≠ 1 := by
    intro h
    have h0' : π 0 = (1 : Equiv.Perm (Fin 2)) 0 := congrFun (congrArg DFunLike.coe h) 0
    simp [π] at h0'
  have hx_mem : x ∈ simplex (Fin 3) := by
    rw [mem_simplex_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [x]
    · rw [Fin.sum_univ_three]
      simp [x]
  have hx_gamma : x ∈ gammaSet 2 := by
    rw [mem_gammaSet_iff]
    exact Or.inl ⟨hx_mem, by simp [x]⟩
  have hden : 1 - x (Fin.last 2) ≠ 0 := by
    simp [x]
  have hneq : omegaLimitSet (permQSO π) x ≠
      Set.range (fun r : Fin (π.cycleFactorsFinset.lcm orderOf) ↦ permLimitPt π r x) := by
    rw [thm_pertr_i π hx_gamma]
    intro hEq
    have hmem : lastVertex 2 ∈
        Set.range (fun r : Fin (π.cycleFactorsFinset.lcm orderOf) ↦ permLimitPt π r x) := by
      rw [← hEq]
      exact Set.mem_singleton _
    obtain ⟨r, hr⟩ := hmem
    have hlast := congrFun hr (Fin.last 2)
    dsimp only at hlast
    rw [permLimitPt_last, lastVertex_last] at hlast
    norm_num at hlast
  have hneq0 : omegaLimitSet (convexPermQSO π 0 h0) x ≠
      Set.range (fun r : Fin (π.cycleFactorsFinset.lcm orderOf) ↦ permLimitPt π r x) := by
    rw [convexPermQSO_zero π h0]
    exact hneq
  exact ⟨hπne, hx_gamma, hden, hneq, hneq0⟩

end TheoremPertrcc

/-! ### 6. Corollary: Ergodicity, Regularity Contrast, and Non-Vacuity -/

section ErgodicityAndRegularity

/-- For every $\alpha \in (0, 1]$, `convexPermQSO π α hα` is a regular QSO. -/
theorem isRegularQSO_convexPermQSO_of_pos {n : ℕ} (π : Equiv.Perm (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hpos : 0 < α) :
    IsRegularQSO (convexPermQSO π α hα) := by
  rw [isRegularQSO_iff_iterate]
  intro x hx
  by_cases hg : x ∈ gammaSet n
  · exact ⟨lastVertex n, tendsto_convexPermQSO_iterate_lastVertex π hα hg⟩
  · have hxd : x ∈ simplex (Fin (n + 1)) \ gammaSet n := ⟨hx, hg⟩
    rcases eq_or_lt_of_le hα.2 with rfl | hlt
    · rw [convexPermQSO_one π hα]
      exact ⟨idLimitPt x, tendsto_permQSO_one_iterate_idLimitPt hxd⟩
    · exact ⟨convexLimitPt π x,
        tendsto_convexPermQSO_iterate_convexLimitPt π ⟨hpos, hlt⟩ hxd⟩

private lemma sum_range_mul_eq {s q : ℕ} (u : ℕ → ℝ) :
    ∑ t ∈ Finset.range (q * s), u t =
      ∑ r : Fin s, ∑ k ∈ Finset.range q, u (k * s + r.1) := by
  rw [Finset.sum_comm]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ u (q * s + j)) s]

private lemma tendsto_div_nat_mul_inv {s : ℕ} (hs : 0 < s) :
    Tendsto (fun N : ℕ ↦ ((N / s : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 ((s : ℝ)⁻¹)) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hlo : Tendsto (fun N : ℕ ↦ (s : ℝ)⁻¹ - (N : ℝ)⁻¹) atTop (𝓝 ((s : ℝ)⁻¹)) := by
    simpa using (tendsto_const_nhds (x := (s : ℝ)⁻¹)).sub
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hdiv_mod : (N / s) * s + N % s = N := by
      simpa [Nat.mul_comm] using Nat.div_add_mod N s
    have hmod_lt : N % s < s := Nat.mod_lt N hs
    have hcast : ((N / s : ℕ) : ℝ) * (s : ℝ) + ((N % s : ℕ) : ℝ) = (N : ℝ) := by
      exact_mod_cast hdiv_mod
    have hmod_le : ((N % s : ℕ) : ℝ) ≤ (s : ℝ) := by
      exact_mod_cast le_of_lt hmod_lt
    have hmul : (N : ℝ) - (s : ℝ) ≤ ((N / s : ℕ) : ℝ) * (s : ℝ) := by linarith
    rw [sub_le_iff_le_add]
    have hdiv_s : ((N : ℝ) - (s : ℝ)) / ((s : ℝ) * (N : ℝ)) ≤ ((N / s : ℕ) : ℝ) / (N : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hs_pos hN_pos) hN_pos]
      nlinarith
    have heq : ((N : ℝ) - (s : ℝ)) / ((s : ℝ) * (N : ℝ)) = (s : ℝ)⁻¹ - (N : ℝ)⁻¹ := by
      field_simp [hs_pos.ne', hN_pos.ne']
    linarith
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hle_nat : (N / s) * s ≤ N := Nat.div_mul_le_self N s
    have hle : ((N / s : ℕ) : ℝ) * (s : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle_nat
    rw [div_le_iff₀ hN_pos, inv_mul_eq_div, le_div_iff₀ hs_pos]
    exact hle

private lemma tendsto_cesaro_periodic_real {s : ℕ} (hs : 0 < s) (u : ℕ → ℝ) (L : Fin s → ℝ)
    (hbdd : ∀ t : ℕ, 0 ≤ u t ∧ u t ≤ 1)
    (hlim : ∀ r : Fin s, Tendsto (fun q : ℕ ↦ u (q * s + r.1)) atTop (𝓝 (L r))) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, u t) atTop
      (𝓝 ((s : ℝ)⁻¹ * ∑ r : Fin s, L r)) := by
  have hq_atTop : Tendsto (fun N : ℕ ↦ N / s) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b * s, fun N hN ↦ (Nat.le_div_iff_mul_le hs).mpr hN⟩
  have hmain_r : ∀ r : Fin s,
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range (N / s), u (k * s + r.1)) atTop
        (𝓝 ((s : ℝ)⁻¹ * L r)) := by
    intro r
    have hces : Tendsto (fun q : ℕ ↦ (q : ℝ)⁻¹ * ∑ k ∈ Finset.range q, u (k * s + r.1))
        atTop (𝓝 (L r)) := by
      simpa [smul_eq_mul] using (hlim r).cesaro_smul
    have hprod := (tendsto_div_nat_mul_inv hs).mul (hces.comp hq_atTop)
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop s] with N hN
    have hq_pos : 0 < N / s := Nat.div_pos hN hs
    have hq_ne : ((N / s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
    simp only [Function.comp_apply]
    field_simp [hq_ne]
  have hmain :
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range ((N / s) * s), u t) atTop
        (𝓝 ((s : ℝ)⁻¹ * ∑ r : Fin s, L r)) := by
    have hsum := tendsto_finset_sum_real Finset.univ fun r _ ↦ hmain_r r
    rw [← Finset.mul_sum] at hsum
    refine hsum.congr fun N ↦ ?_
    rw [sum_range_mul_eq u, Finset.mul_sum]
  have hrem :
      Tendsto (fun N : ℕ ↦
        (N : ℝ)⁻¹ * ∑ j ∈ Finset.range (N % s), u ((N / s) * s + j)) atTop (𝓝 (0 : ℝ)) := by
    have htop : Tendsto (fun N : ℕ ↦ (s : ℝ) * (N : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (s : ℝ))).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero (fun N ↦ ?_) (fun N ↦ ?_) htop
    · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
        (Finset.sum_nonneg fun j _ ↦ (hbdd _).1)
    · have hle_sum : ∑ j ∈ Finset.range (N % s), u ((N / s) * s + j) ≤ (s : ℝ) := by
        calc
          ∑ j ∈ Finset.range (N % s), u ((N / s) * s + j)
              ≤ ∑ _j ∈ Finset.range (N % s), (1 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ (hbdd _).2
          _ = ((N % s : ℕ) : ℝ) := by simp
          _ ≤ (s : ℝ) := by exact_mod_cast le_of_lt (Nat.mod_lt N hs)
      calc
        (N : ℝ)⁻¹ * ∑ j ∈ Finset.range (N % s), u ((N / s) * s + j)
            ≤ (N : ℝ)⁻¹ * (s : ℝ) :=
          mul_le_mul_of_nonneg_left hle_sum (inv_nonneg.mpr (Nat.cast_nonneg N))
        _ = (s : ℝ) * (N : ℝ)⁻¹ := mul_comm _ _
  have htot := hmain.add hrem
  rw [add_zero] at htot
  refine htot.congr fun N ↦ ?_
  have hsplit : ∑ t ∈ Finset.range N, u t =
      ∑ t ∈ Finset.range ((N / s) * s), u t +
        ∑ j ∈ Finset.range (N % s), u ((N / s) * s + j) := by
    have hdiv_mod : (N / s) * s + N % s = N := by
      simpa [Nat.mul_comm] using Nat.div_add_mod N s
    conv_lhs => rw [← hdiv_mod]
    exact Finset.sum_range_add u ((N / s) * s) (N % s)
  rw [hsplit, mul_add]

/-- Corollary (Section 3, after Theorem 3.5): `convexPermQSO π α hα` is an ergodic QSO for every
dimension `n`, every permutation `π : Equiv.Perm (Fin n)`, and every `α ∈ Set.Icc (0 : ℝ) 1`. -/
theorem cor_convexPermQSO_ergodic {n : ℕ} (π : Equiv.Perm (Fin n)) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    IsErgodicQSO (convexPermQSO π α hα) := by
  rcases eq_or_lt_of_le hα.1 with rfl | hpos
  · rw [convexPermQSO_zero π hα, isErgodicQSO_def]
    intro x hx
    by_cases hg : x ∈ gammaSet n
    · exact ⟨lastVertex n, (tendsto_permQSO_iterate_lastVertex π hg).cesaro_smul⟩
    · have hxd : x ∈ simplex (Fin (n + 1)) \ gammaSet n := ⟨hx, hg⟩
      set s := orderOf π
      have hs : 0 < s := orderOf_pos π
      refine ⟨(s : ℝ)⁻¹ • ∑ r : Fin s, permLimitPt π r x, ?_⟩
      rw [tendsto_pi_nhds]
      intro i
      have hcoord : Tendsto
          (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ t ∈ Finset.range N, ((permQSO π)^[t] x) i) atTop
          (𝓝 ((s : ℝ)⁻¹ * ∑ r : Fin s, permLimitPt π r x i)) := by
        refine tendsto_cesaro_periodic_real hs (fun t ↦ ((permQSO π)^[t] x) i)
          (fun r ↦ permLimitPt π r x i) (fun t ↦ ?_) (fun r ↦ ?_)
        · have hmem := (permQSO π).iterate_mem_simplex t hx
          exact ⟨nonneg_of_mem_simplex hmem i, le_one_of_mem_simplex hmem i⟩
        · exact (tendsto_pi_nhds.mp (tendsto_permQSO_iterate_subseq_permLimitPt π hxd r.1)) i
      simpa only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using hcoord
  · exact (isRegularQSO_convexPermQSO_of_pos π hα hpos).isErgodicQSO

/-- Section 2 regularity-versus-ergodicity contrast: when $\pi \neq \mathrm{Id}$, the permutation
QSO $V_\pi$ is ergodic (by `cor_convexPermQSO_ergodic` at $\alpha = 0$) yet NOT regular. -/
theorem not_isRegularQSO_permQSO_of_ne_one {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : π ≠ 1) :
    ¬ IsRegularQSO (permQSO π) := by
  intro hreg
  have hex : ∃ k : Fin n, π k ≠ k := by
    by_contra hall
    push Not at hall
    exact hπ (Equiv.ext fun k ↦ hall k)
  obtain ⟨k, hk⟩ := hex
  let x : Fin (n + 1) → ℝ :=
    (1 / 2 : ℝ) • Pi.single (Fin.castSucc k) 1 + (1 / 2 : ℝ) • Pi.single (Fin.last n) 1
  have hx_mem : x ∈ simplex (Fin (n + 1)) := by
    rw [mem_simplex_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine add_nonneg (mul_nonneg (by norm_num) ?_) (mul_nonneg (by norm_num) ?_)
      · by_cases h : i = Fin.castSucc k
        · subst h; simp
        · simp [Pi.single_eq_of_ne h]
      · by_cases h : i = Fin.last n
        · subst h; simp
        · simp [Pi.single_eq_of_ne h]
    · simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      simp
      norm_num
  have hx_last : x (Fin.last n) = 1 / 2 := by
    simp [x]
  have hx_k : x (Fin.castSucc k) = 1 / 2 := by
    simp [x]
  have hx_πk : x (Fin.castSucc (π k)) = 0 := by
    have hne1 : Fin.castSucc (π k) ≠ Fin.castSucc k := fun h ↦ hk (Fin.castSucc_inj.mp h)
    simp [x, Pi.single_eq_of_ne hne1]
  have hx_diff : x ∈ simplex (Fin (n + 1)) \ gammaSet n := by
    rw [mem_simplex_diff_gammaSet_iff]
    refine ⟨hx_mem, ?_, ?_⟩ <;> linarith
  obtain ⟨L, hL⟩ := (isRegularQSO_iff_iterate (permQSO π)).mp hreg x hx_mem
  have hsub0 : Tendsto (fun q : ℕ ↦ q * orderOf π + 0) atTop atTop :=
    Filter.tendsto_atTop_mono (fun q ↦ Nat.le_add_right _ 0)
      (Filter.tendsto_atTop_mono (fun q ↦ Nat.le_mul_of_pos_right q (orderOf_pos π)) tendsto_id)
  have hsub1 : Tendsto (fun q : ℕ ↦ q * orderOf π + 1) atTop atTop :=
    Filter.tendsto_atTop_mono (fun q ↦ Nat.le_add_right _ 1)
      (Filter.tendsto_atTop_mono (fun q ↦ Nat.le_mul_of_pos_right q (orderOf_pos π)) tendsto_id)
  have hL0 : L = permLimitPt π 0 x :=
    tendsto_nhds_unique (hL.comp hsub0) (tendsto_permQSO_iterate_subseq_permLimitPt π hx_diff 0)
  have hL1 : L = permLimitPt π 1 x :=
    tendsto_nhds_unique (hL.comp hsub1) (tendsto_permQSO_iterate_subseq_permLimitPt π hx_diff 1)
  have heq_k : permLimitPt π 0 x (Fin.castSucc k) = permLimitPt π 1 x (Fin.castSucc k) :=
    congrFun (hL0.symm.trans hL1) (Fin.castSucc k)
  simp only [permLimitPt_castSucc, pow_zero, pow_one, Equiv.Perm.coe_one, id_eq, hx_k, hx_πk,
    hx_last] at heq_k
  norm_num at heq_k

/-- Non-vacuity witness for Theorem 3.5(ii) on `Fin 4` ($n = 3$): with $\pi = (0\,1)$,
$\alpha = 1/2$, and $x = (1/3, 1/6, 1/4, 1/4) \in \mathrm{int}(S^3)$, all standing and local
hypotheses hold simultaneously. -/
theorem nonvacuity_witness_thm_pertrcc :
    let π : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
    let α : ℝ := 1 / 2
    let x : Fin 4 → ℝ := ![1 / 3, 1 / 6, 1 / 4, 1 / 4]
    α ∈ Set.Ioo (0 : ℝ) 1 ∧ π ≠ 1 ∧ x ∈ simplexInterior (Fin 4) ∧
      x ∈ simplex (Fin 4) \ (gammaSet 3 ∪ fixedManifold π) := by
  dsimp only
  have hx_mem : (![1 / 3, 1 / 6, 1 / 4, 1 / 4] : Fin 4 → ℝ) ∈ simplex (Fin 4) := by
    rw [mem_simplex_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num
    · rw [Fin.sum_univ_four]
      norm_num
  have hx_int : (![1 / 3, 1 / 6, 1 / 4, 1 / 4] : Fin 4 → ℝ) ∈ simplexInterior (Fin 4) := by
    rw [mem_simplexInterior_iff]
    refine ⟨hx_mem, fun i ↦ ?_⟩
    fin_cases i <;> norm_num
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, hx_int, ⟨hx_mem, ?_⟩⟩
  · intro h
    have h0 : Equiv.swap (0 : Fin 3) 1 0 = (1 : Equiv.Perm (Fin 3)) 0 :=
      congrFun (congrArg DFunLike.coe h) 0
    simp at h0
  · rintro (hg | hf)
    · rw [mem_gammaSet_iff_of_mem_simplex hx_mem] at hg
      have hlast : (![1 / 3, 1 / 6, 1 / 4, 1 / 4] : Fin 4 → ℝ) (Fin.last 3) = 1 / 4 := by
        norm_num
      rw [hlast] at hg
      norm_num at hg
    · rw [mem_fixedManifold_iff] at hf
      have hlast : (![1 / 3, 1 / 6, 1 / 4, 1 / 4] : Fin 4 → ℝ) (Fin.last 3) = 1 / 4 := by
        norm_num
      rw [hlast] at hf
      norm_num at hf

end ErgodicityAndRegularity

attribute [nolint defsWithUnderscore] normCoord cycleMin

end Papers.arxiv_2210_05107
