module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Fang, "Bijective proof of a
   conjecture on unit interval posets", arXiv:2212.13040, https://arxiv.org/abs/2212.13040, DOI:
   https://doi.org/10.46298/dmtcs.10837. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Papers.arxiv_2212_13040.PlaneTree
public import Papers.arxiv_2212_13040.UnitIntervalPoset

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Plane Tree Coordinates and the Tree-to-Poset Construction (`constr:lactoposet`)

Formalization of the base-`(m + 2)` node coordinate map `nodeCoord`, the tree-to-poset
construction `lactoposet` (`\Xi_{poset}`), and the repaired parent characterization
(`lem:parent-cond`) from Section 3 of Wenjie Fang, *Bijective proof of a conjecture on unit
interval posets* (`arXiv:2212.13040`), using standard Lean axioms.

## Main declarations

- **Node coordinates and `lactoposet` (`constr:lactoposet`)**: `nodeCoord`, `nodeCoord_def`,
  `nodeCoord_gt_depth`, `nodeCoord_lt_depth_add_one`, `nodeCoord_add_one_ne`,
  `nodeCoord_strictMono_bfs`, `nodeCoord_lt_iff_bfs`, `nodeCoord_le_iff_bfs`,
  `nodeCoord_injective`, `lactoposet`, `lactoposet_def`, `lactoposet_realization_spec`, and
  `lactoposet_rel_iff_le_nodeCoord`.
- **Repaired parent characterization (`lem:parent-cond`)**: `nodeCoord_sub_eq_of_parentPath`,
  `one_lt_nodeCoord_sub_of_parentPath`, `nodeCoord_sub_le_of_parentPath`,
  `nodeCoord_sub_lt_of_parentPath`, `inv_pow_le_abs_nodeCoord_sub`,
  `parentPath_iff_largest_lt_sub_one`, `nodeCoord_parent_lt_add_one_of_root`,
  `not_nodeCoord_add_one_lt_of_root`, and `lactoposet_rel_iff_le_parent`.
- **Source discrepancy counterexamples (`lem:parent-cond`)**:
  `not_parentPath_iff_largest_lt_one_add` and `not_inv_pow_sub_one_le_abs_nodeCoord_sub`.

## Source correspondence

- `unit-interval-order.tex` (Section 3):
  - `\label{constr:lactoposet}` and `\eqref{eq:node-number}`: `nodeCoord`, `lactoposet`,
    `nodeCoord_strictMono_bfs`, `lactoposet_realization_spec`.
  - `\label{lem:parent-cond}`: `parentPath_iff_largest_lt_sub_one`,
    `lactoposet_rel_iff_le_parent`.

## Formalization Notes

- `\label{lem:parent-cond}` (statement): the literal text states "smaller than `1 + x_u`"
  instead of "smaller than `x_u - 1`". Refuted on the 2-edge path tree by
  `not_parentPath_iff_largest_lt_one_add`, and repaired in `parentPath_iff_largest_lt_sub_one`.
- `\label{lem:parent-cond}` (proof): the proof claims upper bound `1 + (m + 2) ^ (-ℓ + 1)` and
  equal-depth lower separation `(m + 2) ^ (-ℓ + 1)` instead of `(m + 2) ^ (-ℓ)`. Refuted on
  the 3-node depth-1 branching tree (`m = 2`, `ℓ = 1`) by
  `not_inv_pow_sub_one_le_abs_nodeCoord_sub`, and repaired in `nodeCoord_sub_lt_of_parentPath`
  and `inv_pow_le_abs_nodeCoord_sub`.
-/

namespace Papers.arxiv_2212_13040

public section

/-! ### 1. Node Coordinates and the Tree-to-Poset Map (`constr:lactoposet`) -/

section LacToPoset

/-- Real coordinate `x_u` associated to a non-root node `u : NonRootNode t.val` of
`t : PlaneTree n` using base `maxArity t.val + 2` (`constr:lactoposet`). -/
noncomputable def nodeCoord {n : ℕ} (t : PlaneTree n) (u : NonRootNode t.val) : ℝ :=
  (u.1.length : ℝ) +
    ∑ k : Fin u.1.length,
      (pathPrefixRTLIndices t.val u k : ℝ) * (((maxArity t.val + 2 : ℝ) ^ (k.1 + 1))⁻¹)

/-- Definitional expansion of `nodeCoord`. -/
theorem nodeCoord_def {n : ℕ} (t : PlaneTree n) (u : NonRootNode t.val) :
    nodeCoord t u =
      (u.1.length : ℝ) +
        ∑ k : Fin u.1.length,
          (pathPrefixRTLIndices t.val u k : ℝ) * (((maxArity t.val + 2 : ℝ) ^ (k.1 + 1))⁻¹) := by
  rw [nodeCoord]

private lemma pathPrefixRTLIndices_eq_rtlChildIndex {α : Type*} (t : OrderedTree α)
    (u : NonRootNode t) (k : Fin u.1.length) :
    pathPrefixRTLIndices t u k = rtlChildIndex t ⟨u.1.take (k.1 + 1),
      List.ne_nil_of_length_pos (by
        simp only [List.length_take, lt_min_iff, Nat.lt_add_left_iff_pos,
          Nat.zero_lt_succ, true_and]
        exact Nat.lt_of_le_of_lt (Nat.zero_le _) k.2),
      validPath_take u.2.2 (k.1 + 1)⟩ := by
  let w : NonRootNode t := ⟨u.1.take (k.1 + 1),
    List.ne_nil_of_length_pos (by
      simp only [List.length_take, lt_min_iff, Nat.lt_add_left_iff_pos,
        Nat.zero_lt_succ, true_and]
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) k.2),
    validPath_take u.2.2 (k.1 + 1)⟩
  rw [pathPrefixRTLIndices_eq,
    ← rtlChildIndex_eq w (List.take_succ_eq_append_getElem k.2)]

private lemma one_le_pathPrefixRTLIndices {α : Type*} (t : OrderedTree α)
    (u : NonRootNode t) (k : Fin u.1.length) : 1 ≤ pathPrefixRTLIndices t u k := by
  rw [pathPrefixRTLIndices_eq_rtlChildIndex]
  exact one_le_rtlChildIndex t _

private lemma pathPrefixRTLIndices_le_maxArity {α : Type*} (t : OrderedTree α)
    (u : NonRootNode t) (k : Fin u.1.length) : pathPrefixRTLIndices t u k ≤ maxArity t := by
  rw [pathPrefixRTLIndices_eq_rtlChildIndex]
  exact rtlChildIndex_le_maxArity t _

private lemma sum_fin_inv_pow_sub (b : ℝ) (hb : b ≠ 0) (s r : ℕ) :
    (b - 1) * ∑ j : Fin r, (b ^ (s + j.1 + 1))⁻¹ = (b ^ s)⁻¹ - (b ^ (s + r))⁻¹ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [mul_add, ih]
    have hstep : (b - 1) * (b ^ (s + r + 1))⁻¹ = (b ^ (s + r))⁻¹ - (b ^ (s + r + 1))⁻¹ := by
      have hne : b ^ (s + r) ≠ 0 := pow_ne_zero _ hb
      rw [pow_succ b (s + r)]
      field_simp
    rw [hstep, show s + (r + 1) = s + r + 1 by omega]
    ring

private lemma base_pos {n : ℕ} (t : PlaneTree n) : (0 : ℝ) < (maxArity t.val + 2 : ℝ) := by
  positivity

private lemma base_ne_zero {n : ℕ} (t : PlaneTree n) : (maxArity t.val + 2 : ℝ) ≠ 0 :=
  (base_pos t).ne'

/-- Every non-root coordinate `nodeCoord t u` strictly exceeds the depth `u.1.length`. -/
theorem nodeCoord_gt_depth {n : ℕ} (t : PlaneTree n) (u : NonRootNode t.val) :
    (u.1.length : ℝ) < nodeCoord t u := by
  let k₀ : Fin u.1.length := ⟨0, List.length_pos_iff.mpr u.2.1⟩
  have hterm_pos : 0 < (pathPrefixRTLIndices t.val u k₀ : ℝ) *
      (((maxArity t.val + 2 : ℝ) ^ (k₀.1 + 1))⁻¹) := by
    have hc : (1 : ℝ) ≤ (pathPrefixRTLIndices t.val u k₀ : ℝ) := by
      exact_mod_cast one_le_pathPrefixRTLIndices t.val u k₀
    have hb : 0 < ((maxArity t.val + 2 : ℝ) ^ (k₀.1 + 1))⁻¹ :=
      inv_pos.mpr (pow_pos (base_pos t) _)
    positivity
  have hle : (pathPrefixRTLIndices t.val u k₀ : ℝ) *
      (((maxArity t.val + 2 : ℝ) ^ (k₀.1 + 1))⁻¹) ≤
      ∑ k : Fin u.1.length,
        (pathPrefixRTLIndices t.val u k : ℝ) * (((maxArity t.val + 2 : ℝ) ^ (k.1 + 1))⁻¹) :=
    Finset.single_le_sum (f := fun k : Fin u.1.length ↦
      (pathPrefixRTLIndices t.val u k : ℝ) * (((maxArity t.val + 2 : ℝ) ^ (k.1 + 1))⁻¹))
      (fun k _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (inv_nonneg.mpr (pow_nonneg (base_pos t).le _)))
      (Finset.mem_univ k₀)
  rw [nodeCoord_def]
  linarith

/-- Every non-root coordinate `nodeCoord t u` is strictly less than `u.1.length + 1`. -/
theorem nodeCoord_lt_depth_add_one {n : ℕ} (t : PlaneTree n) (u : NonRootNode t.val) :
    nodeCoord t u < (u.1.length : ℝ) + 1 := by
  let b : ℝ := (maxArity t.val + 2 : ℝ)
  have hb_pos : 0 < b := base_pos t
  have hsum_le : ∑ k : Fin u.1.length,
      (pathPrefixRTLIndices t.val u k : ℝ) * ((b ^ (k.1 + 1))⁻¹) ≤
      ∑ k : Fin u.1.length, (b - 1) * ((b ^ (k.1 + 1))⁻¹) := by
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_
      (inv_nonneg.mpr (pow_nonneg hb_pos.le _))
    have hc : (pathPrefixRTLIndices t.val u k : ℝ) ≤ (maxArity t.val : ℝ) := by
      exact_mod_cast pathPrefixRTLIndices_le_maxArity t.val u k
    dsimp only [b]
    linarith
  have htel : ∑ k : Fin u.1.length, (b - 1) * ((b ^ (k.1 + 1))⁻¹) = 1 - (b ^ u.1.length)⁻¹ := by
    rw [← Finset.mul_sum]
    simpa using sum_fin_inv_pow_sub b hb_pos.ne' 0 u.1.length
  have hpow_pos : 0 < (b ^ u.1.length)⁻¹ := inv_pos.mpr (pow_pos hb_pos _)
  rw [nodeCoord_def]
  change (u.1.length : ℝ) + ∑ k : Fin u.1.length,
      (pathPrefixRTLIndices t.val u k : ℝ) * ((b ^ (k.1 + 1))⁻¹) < (u.1.length : ℝ) + 1
  linarith

private lemma pow_mul_nodeCoord_eq {n : ℕ} (t : PlaneTree n) (w : NonRootNode t.val) {N : ℕ}
    (hN : w.1.length ≤ N) :
    (((maxArity t.val + 2) ^ N : ℕ) : ℝ) * nodeCoord t w =
      (((maxArity t.val + 2) ^ N * w.1.length +
        ∑ k : Fin w.1.length,
          pathPrefixRTLIndices t.val w k * (maxArity t.val + 2) ^ (N - (k.1 + 1)) : ℕ) : ℝ) := by
  let B : ℕ := maxArity t.val + 2
  have hB_real : ((B : ℕ) : ℝ) = (maxArity t.val + 2 : ℝ) := by
    push_cast [B]
    rfl
  have hB_ne : (maxArity t.val + 2 : ℝ) ≠ 0 := base_ne_zero t
  rw [nodeCoord_def, mul_add, Finset.mul_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_lt : k.1 < w.1.length := k.2
  have hpow : B ^ N = B ^ (k.1 + 1) * B ^ (N - (k.1 + 1)) := by
    rw [← pow_add]
    congr 1
    omega
  change ((B ^ N : ℕ) : ℝ) *
      ((pathPrefixRTLIndices t.val w k : ℝ) * (((maxArity t.val + 2 : ℝ) ^ (k.1 + 1))⁻¹)) =
    ((pathPrefixRTLIndices t.val w k * B ^ (N - (k.1 + 1)) : ℕ) : ℝ)
  rw [hpow, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, hB_real]
  have hpow_ne : (maxArity t.val + 2 : ℝ) ^ (k.1 + 1) ≠ 0 := pow_ne_zero _ hB_ne
  calc ((maxArity t.val + 2 : ℝ) ^ (k.1 + 1) *
          (maxArity t.val + 2 : ℝ) ^ (N - (k.1 + 1))) *
        ((pathPrefixRTLIndices t.val w k : ℝ) *
          ((maxArity t.val + 2 : ℝ) ^ (k.1 + 1))⁻¹)
      = ((maxArity t.val + 2 : ℝ) ^ (k.1 + 1) *
          ((maxArity t.val + 2 : ℝ) ^ (k.1 + 1))⁻¹) *
        ((pathPrefixRTLIndices t.val w k : ℝ) *
          (maxArity t.val + 2 : ℝ) ^ (N - (k.1 + 1))) := by ring
    _ = (pathPrefixRTLIndices t.val w k : ℝ) *
          (maxArity t.val + 2 : ℝ) ^ (N - (k.1 + 1)) := by
        rw [mul_inv_cancel₀ hpow_ne, one_mul]

/-- Shifted coordinates `{nodeCoord t u + 1}` and `{nodeCoord t v}` are disjoint. -/
theorem nodeCoord_add_one_ne {n : ℕ} (t : PlaneTree n) (u v : NonRootNode t.val) :
    nodeCoord t u + 1 ≠ nodeCoord t v := by
  intro heq
  have hu1 := nodeCoord_gt_depth t u
  have hu2 := nodeCoord_lt_depth_add_one t u
  have hv1 := nodeCoord_gt_depth t v
  have hv2 := nodeCoord_lt_depth_add_one t v
  have hlen1 : u.1.length + 1 ≤ v.1.length := by
    by_contra hlt
    have hle : (v.1.length : ℝ) + 1 ≤ (u.1.length : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.not_le.mp hlt)
    linarith
  have hlen2 : v.1.length ≤ u.1.length + 1 := by
    by_contra hlt
    have hle : (u.1.length : ℝ) + 2 ≤ (v.1.length : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.not_le.mp hlt)
    linarith
  have hv_len : v.1.length = u.1.length + 1 := by omega
  let B : ℕ := maxArity t.val + 2
  let N : ℕ := u.1.length + 1
  have hmul := congrArg (fun x : ℝ ↦ ((B ^ N : ℕ) : ℝ) * x) heq
  have hL : ((B ^ N : ℕ) : ℝ) * (nodeCoord t u + 1) =
      ((B ^ N * N + ∑ k : Fin u.1.length,
        pathPrefixRTLIndices t.val u k * B ^ (N - (k.1 + 1)) : ℕ) : ℝ) := by
    rw [mul_add, mul_one, pow_mul_nodeCoord_eq t u (N := N) (Nat.le_succ _), ← Nat.cast_add]
    change (((B ^ N * u.1.length +
        ∑ k : Fin u.1.length, pathPrefixRTLIndices t.val u k * B ^ (N - (k.1 + 1))) + B ^ N : ℕ) :
        ℝ) = _
    congr 1
    have hmulN : B ^ N * N = B ^ N * u.1.length + B ^ N := by
      dsimp only [N]
      ring
    omega
  have hR : ((B ^ N : ℕ) : ℝ) * nodeCoord t v =
      ((B ^ N * N + ∑ k : Fin v.1.length,
        pathPrefixRTLIndices t.val v k * B ^ (N - (k.1 + 1)) : ℕ) : ℝ) := by
    rw [pow_mul_nodeCoord_eq t v hv_len.le]
    congr 2
    rw [hv_len]
  rw [hL, hR] at hmul
  have hmod := congrArg (· % B) (Nat.cast_injective hmul)
  have hdiv_pow : B ∣ B ^ N := dvd_pow_self B (Nat.succ_ne_zero _)
  have hL_dvd : B ∣ B ^ N * N +
      ∑ k : Fin u.1.length, pathPrefixRTLIndices t.val u k * B ^ (N - (k.1 + 1)) :=
    dvd_add (dvd_mul_of_dvd_left hdiv_pow _) (Finset.dvd_sum fun k _ ↦
      dvd_mul_of_dvd_right (dvd_pow_self B (by have := k.2; omega)) _)
  have hsum_v : ∑ k : Fin v.1.length, pathPrefixRTLIndices t.val v k * B ^ (N - (k.1 + 1)) =
      (∑ k : Fin u.1.length,
        pathPrefixRTLIndices t.val v ⟨k.1, by omega⟩ * B ^ (N - (k.1 + 1))) +
        pathPrefixRTLIndices t.val v ⟨u.1.length, by omega⟩ := by
    have heq_lhs : ∑ k : Fin v.1.length, pathPrefixRTLIndices t.val v k * B ^ (N - (k.1 + 1)) =
        ∑ k : Fin (u.1.length + 1),
          pathPrefixRTLIndices t.val v ⟨k.1, by omega⟩ * B ^ (N - (k.1 + 1)) :=
      Finset.sum_bij (fun k _ ↦ ⟨k.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [heq_lhs, Fin.sum_univ_castSucc]
    simp [N]
  have hR_dvd : B ∣ B ^ N * N +
      ∑ k : Fin u.1.length, pathPrefixRTLIndices t.val v ⟨k.1, by omega⟩ * B ^ (N - (k.1 + 1)) :=
    dvd_add (dvd_mul_of_dvd_left hdiv_pow _) (Finset.dvd_sum fun k _ ↦
      dvd_mul_of_dvd_right (dvd_pow_self B (by have := k.2; omega)) _)
  rw [hsum_v, Nat.dvd_iff_mod_eq_zero.mp hL_dvd, ← Nat.add_assoc, Nat.add_mod,
    Nat.dvd_iff_mod_eq_zero.mp hR_dvd, Nat.zero_add, Nat.mod_mod] at hmod
  have hlast_one := one_le_pathPrefixRTLIndices t.val v ⟨u.1.length, by omega⟩
  have hlast_le := pathPrefixRTLIndices_le_maxArity t.val v ⟨u.1.length, by omega⟩
  rw [Nat.mod_eq_of_lt (by omega :
    pathPrefixRTLIndices t.val v ⟨u.1.length, by omega⟩ < B)] at hmod
  omega

private lemma first_diff_of_lex : ∀ {p q : List ℕ} (hlen : p.length = q.length),
    List.Lex (· < ·) p q →
    ∃ s : Fin p.length,
      (∀ k : Fin p.length, k < s → p[k.1] = q[k.1]'(hlen ▸ k.2)) ∧ p[s.1] < q[s.1]'(hlen ▸ s.2)
  | [], [], _, hlex => by cases hlex
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | a :: p, b :: q, hlen, hlex => by
    have hlen' : p.length = q.length := Nat.add_right_cancel hlen
    cases hlex with
    | rel hlt =>
      exact ⟨⟨0, Nat.succ_pos _⟩, fun k hk ↦ absurd hk (Nat.not_lt_zero k.1), hlt⟩
    | cons hlex' =>
      obtain ⟨s, hpre, hs⟩ := first_diff_of_lex hlen' hlex'
      refine ⟨s.succ, fun k hk ↦ ?_, hs⟩
      rcases k with ⟨_ | k, hk'⟩
      · rfl
      · exact hpre ⟨k, Nat.lt_of_succ_lt_succ hk'⟩ (Fin.succ_lt_succ_iff.mp hk)

private lemma sum_fin_eq_add_tail {ℓ : ℕ} (f : Fin ℓ → ℝ) (s : Fin ℓ)
    (hzero : ∀ k : Fin ℓ, k < s → f k = 0) :
    ∑ k : Fin ℓ, f k =
      f s + ∑ j : Fin (ℓ - (s.1 + 1)), f ⟨s.1 + 1 + j.1, by have := s.2; omega⟩ := by
  have hs_lt := s.2
  have hcast : ℓ = s.1 + (1 + (ℓ - (s.1 + 1))) := by omega
  let e : Fin (s.1 + (1 + (ℓ - (s.1 + 1)))) ≃ Fin ℓ := finCongr hcast.symm
  rw [← Equiv.sum_comp e f, Fin.sum_univ_add, Fin.sum_univ_add]
  have h1 : ∑ i : Fin s.1, f (e (Fin.castAdd (1 + (ℓ - (s.1 + 1))) i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hzero _ (show i.1 < s.1 from i.2)
  have h2 : ∑ i : Fin 1, f (e (Fin.natAdd s.1 (Fin.castAdd (ℓ - (s.1 + 1)) i))) = f s := by
    rw [Fin.sum_univ_one]
    exact congrArg f (Fin.ext (by simp [e]))
  have h3 : ∑ i : Fin (ℓ - (s.1 + 1)), f (e (Fin.natAdd s.1 (Fin.natAdd 1 i))) =
      ∑ j : Fin (ℓ - (s.1 + 1)), f ⟨s.1 + 1 + j.1, by omega⟩ :=
    Finset.sum_congr rfl fun j _ ↦ congrArg f (Fin.ext (by simp [e, Nat.add_assoc]))
  rw [h1, zero_add, h2, h3]

private lemma inv_pow_le_nodeCoord_sub_of_lex {n : ℕ} (t : PlaneTree n)
    {w v : NonRootNode t.val} (hlen : w.1.length = v.1.length)
    (hlex : List.Lex (· < ·) w.1 v.1) :
    ((maxArity t.val + 2 : ℝ) ^ v.1.length)⁻¹ ≤ nodeCoord t w - nodeCoord t v := by
  obtain ⟨s, hpre, hs⟩ := first_diff_of_lex hlen hlex
  let ℓ := v.1.length
  have hs_lt : s.1 < ℓ := by have := s.2; omega
  let b : ℝ := (maxArity t.val + 2 : ℝ)
  have hb_pos : 0 < b := base_pos t
  have hdiff : nodeCoord t w - nodeCoord t v =
      ∑ k : Fin ℓ, ((pathPrefixRTLIndices t.val w ⟨k.1, by omega⟩ : ℝ) -
        (pathPrefixRTLIndices t.val v k : ℝ)) * (b ^ (k.1 + 1))⁻¹ := by
    rw [nodeCoord_def, nodeCoord_def]
    have hsum_w : ∑ k : Fin w.1.length,
        (pathPrefixRTLIndices t.val w k : ℝ) * (b ^ (k.1 + 1))⁻¹ =
        ∑ k : Fin ℓ, (pathPrefixRTLIndices t.val w ⟨k.1, by omega⟩ : ℝ) * (b ^ (k.1 + 1))⁻¹ :=
      Finset.sum_bij (fun k _ ↦ ⟨k.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [show (∑ k : Fin w.1.length, (pathPrefixRTLIndices t.val w k : ℝ) *
        (((maxArity t.val + 2 : ℝ) ^ (k.1 + 1))⁻¹)) =
        ∑ k : Fin ℓ, (pathPrefixRTLIndices t.val w ⟨k.1, by omega⟩ : ℝ) * (b ^ (k.1 + 1))⁻¹ from
          hsum_w]
    rw [show (w.1.length : ℝ) = (ℓ : ℝ) by rw [hlen]]
    change ((ℓ : ℝ) + ∑ k : Fin ℓ,
        (pathPrefixRTLIndices t.val w ⟨k.1, by omega⟩ : ℝ) * (b ^ (k.1 + 1))⁻¹) -
      ((ℓ : ℝ) + ∑ k : Fin ℓ, (pathPrefixRTLIndices t.val v k : ℝ) * (b ^ (k.1 + 1))⁻¹) = _
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have htake_eq : ∀ m : ℕ, m ≤ s.1 → w.1.take m = v.1.take m := fun m hm ↦
    List.ext_getElem (by simp [hlen, show m ≤ v.1.length by omega]) fun i hi _ ↦ by
      rw [List.getElem_take, List.getElem_take]
      exact hpre ⟨i, by simp at hi; omega⟩ (Fin.mk_lt_mk.mpr (by simp at hi; omega))
  have hzero : ∀ k : Fin ℓ, k < ⟨s.1, hs_lt⟩ →
      ((pathPrefixRTLIndices t.val w ⟨k.1, by omega⟩ : ℝ) -
        (pathPrefixRTLIndices t.val v k : ℝ)) * (b ^ (k.1 + 1))⁻¹ = 0 := by
    intro k hk
    have hk_lt_s : k.1 < s.1 := hk
    rw [pathPrefixRTLIndices_eq, pathPrefixRTLIndices_eq]
    dsimp only
    rw [htake_eq k.1 hk_lt_s.le, hpre ⟨k.1, by omega⟩ (Fin.mk_lt_mk.mpr hk_lt_s)]
    ring
  rw [hdiff, sum_fin_eq_add_tail _ ⟨s.1, hs_lt⟩ hzero]
  have hs_term : (b ^ (s.1 + 1))⁻¹ ≤
      ((pathPrefixRTLIndices t.val w ⟨s.1, s.2⟩ : ℝ) -
        (pathPrefixRTLIndices t.val v ⟨s.1, hs_lt⟩ : ℝ)) * (b ^ (s.1 + 1))⁻¹ := by
    have hv_one := one_le_pathPrefixRTLIndices t.val v ⟨s.1, hs_lt⟩
    rw [pathPrefixRTLIndices_eq] at hv_one
    dsimp only at hv_one
    rw [pathPrefixRTLIndices_eq, pathPrefixRTLIndices_eq]
    dsimp only
    rw [htake_eq s.1 le_rfl]
    have hnat_le : arityAt t.val (v.1.take s.1) - v.1[s.1] + 1 ≤
        arityAt t.val (v.1.take s.1) - w.1[s.1] := by omega
    have hcast : ((arityAt t.val (v.1.take s.1) - v.1[s.1] : ℕ) : ℝ) + 1 ≤
        ((arityAt t.val (v.1.take s.1) - w.1[s.1] : ℕ) : ℝ) := by exact_mod_cast hnat_le
    have hreal_le : (1 : ℝ) ≤
        ((arityAt t.val (v.1.take s.1) - w.1[s.1] : ℕ) : ℝ) -
          ((arityAt t.val (v.1.take s.1) - v.1[s.1] : ℕ) : ℝ) := by linarith
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hreal_le (inv_nonneg.mpr (pow_nonneg hb_pos.le _))
  have htail_ge : -((b ^ (s.1 + 1))⁻¹ - (b ^ ℓ)⁻¹) ≤
      ∑ j : Fin (ℓ - (s.1 + 1)),
        ((pathPrefixRTLIndices t.val w ⟨s.1 + 1 + j.1, by omega⟩ : ℝ) -
          (pathPrefixRTLIndices t.val v ⟨s.1 + 1 + j.1, by omega⟩ : ℝ)) *
          (b ^ ((s.1 + 1 + j.1) + 1))⁻¹ := by
    have htel := sum_fin_inv_pow_sub b hb_pos.ne' (s.1 + 1) (ℓ - (s.1 + 1))
    rw [show s.1 + 1 + (ℓ - (s.1 + 1)) = ℓ by omega] at htel
    rw [← htel, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj_lt := j.2
    have hw_r : (1 : ℝ) ≤
        (pathPrefixRTLIndices t.val w ⟨s.1 + 1 + j.1, by omega⟩ : ℝ) := by
      exact_mod_cast one_le_pathPrefixRTLIndices t.val w ⟨s.1 + 1 + j.1, by omega⟩
    have hv_r : (pathPrefixRTLIndices t.val v ⟨s.1 + 1 + j.1, by omega⟩ : ℝ) ≤
        (maxArity t.val : ℝ) := by
      exact_mod_cast pathPrefixRTLIndices_le_maxArity t.val v ⟨s.1 + 1 + j.1, by omega⟩
    have hcoeff : -(b - 1) ≤
        (pathPrefixRTLIndices t.val w ⟨s.1 + 1 + j.1, by omega⟩ : ℝ) -
          (pathPrefixRTLIndices t.val v ⟨s.1 + 1 + j.1, by omega⟩ : ℝ) := by
      dsimp only [b]
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff
      (inv_nonneg.mpr (pow_nonneg hb_pos.le (s.1 + 1 + j.1 + 1)))
    rwa [neg_mul] at hmul
  dsimp only at hs_term ⊢
  linarith

/-- `nodeCoord` is strictly increasing with respect to the breadth-first order `bfsEquiv`. -/
theorem nodeCoord_strictMono_bfs {n : ℕ} (t : PlaneTree n) :
    StrictMono fun i : Fin n ↦ nodeCoord t (bfsEquiv t i) := by
  intro i j hij
  have hpw := List.pairwise_iff_getElem.mp (bfsList_pairwise_order t.val)
  have hlen : (bfsList t.val).length = n := by
    rw [bfsList_length t.val, t.nodeCount_eq, Nat.add_sub_cancel]
  have hord := hpw i.1 j.1 (by have := i.2; omega) (by have := j.2; omega) hij
  rw [← bfsEquiv_apply_val t i, ← bfsEquiv_apply_val t j] at hord
  rcases hord with hlt_len | ⟨heq_len, hlex⟩
  · have hi := nodeCoord_lt_depth_add_one t (bfsEquiv t i)
    have hj := nodeCoord_gt_depth t (bfsEquiv t j)
    have hnat : ((bfsEquiv t i).1.length : ℝ) + 1 ≤ ((bfsEquiv t j).1.length : ℝ) := by
      exact_mod_cast hlt_len
    linarith
  · have hsep := inv_pow_le_nodeCoord_sub_of_lex t heq_len.symm hlex
    have hpos : (0 : ℝ) < ((maxArity t.val + 2 : ℝ) ^ (bfsEquiv t i).1.length)⁻¹ :=
      inv_pos.mpr (pow_pos (base_pos t) _)
    linarith

/-- Strict order on `nodeCoord` coincides with BFS order. -/
theorem nodeCoord_lt_iff_bfs {n : ℕ} (t : PlaneTree n) (u v : NonRootNode t.val) :
    nodeCoord t u < nodeCoord t v ↔ (bfsEquiv t).symm u < (bfsEquiv t).symm v := by
  simpa using (nodeCoord_strictMono_bfs t).lt_iff_lt
    (a := (bfsEquiv t).symm u) (b := (bfsEquiv t).symm v)

/-- Weak order on `nodeCoord` coincides with BFS order. -/
theorem nodeCoord_le_iff_bfs {n : ℕ} (t : PlaneTree n) (u v : NonRootNode t.val) :
    nodeCoord t u ≤ nodeCoord t v ↔ (bfsEquiv t).symm u ≤ (bfsEquiv t).symm v := by
  simpa using (nodeCoord_strictMono_bfs t).le_iff_le
    (a := (bfsEquiv t).symm u) (b := (bfsEquiv t).symm v)

/-- `nodeCoord t` is injective on non-root nodes of `t`. -/
theorem nodeCoord_injective {n : ℕ} (t : PlaneTree n) :
    Function.Injective (nodeCoord t) := fun u v huv ↦
  (bfsEquiv t).symm.injective
    ((nodeCoord_strictMono_bfs t).injective (by simpa using huv))

/-- The map $\Xi_{\mathrm{poset}} : \mathcal{T}_n \to \mathcal{P}_n$ (`constr:lactoposet`),
assigning to a plane tree `t` the unit interval poset realized by `nodeCoord t ∘ bfsEquiv t`. -/
noncomputable def lactoposet (n : ℕ) (t : PlaneTree n) : UnitIntervalPoset n :=
  UnitIntervalPoset.ofRealization (fun i ↦ nodeCoord t (bfsEquiv t i))
    (nodeCoord_strictMono_bfs t)

/-- Definitional expansion of `lactoposet`. -/
theorem lactoposet_def (n : ℕ) (t : PlaneTree n) :
    lactoposet n t =
      UnitIntervalPoset.ofRealization (fun i ↦ nodeCoord t (bfsEquiv t i))
        (nodeCoord_strictMono_bfs t) := by
  rw [lactoposet]

/-- Exact realization characterization of `(lactoposet n t).rel`. -/
theorem lactoposet_realization_spec {n : ℕ} (t : PlaneTree n) (i j : Fin n) :
    (lactoposet n t).rel i j ↔
      i = j ∨ nodeCoord t (bfsEquiv t i) + 1 < nodeCoord t (bfsEquiv t j) := by
  rw [lactoposet_def, UnitIntervalPoset.ofRealization_rel]

/-- Order-relation characterization of `lactoposet n t` in terms of `nodeCoord`. -/
theorem lactoposet_rel_iff_le_nodeCoord {n : ℕ} (t : PlaneTree n) (i j : Fin n) :
    (lactoposet n t).rel i j ↔
      i = j ∨ nodeCoord t (bfsEquiv t i) + 1 < nodeCoord t (bfsEquiv t j) :=
  lactoposet_realization_spec t i j

end LacToPoset

/-! ### 2. Repaired Parent Condition (`lem:parent-cond`) and Errata Witnesses -/

section ParentCondition

/-- Exact coordinate difference between a non-root node `u` and its non-root parent `v`. -/
theorem nodeCoord_sub_eq_of_parentPath {n : ℕ} (t : PlaneTree n) {u v : NonRootNode t.val}
    (hp : (parentPath u).1 = v.1) :
    nodeCoord t u - nodeCoord t v =
      1 + (rtlChildIndex t.val u : ℝ) * (((maxArity t.val + 2 : ℝ) ^ (v.1.length + 1))⁻¹) := by
  have hu_eq : u.1 = v.1 ++ [u.1.getLast u.2.1] := by
    rw [← hp, parentPath_val, List.dropLast_append_getLast]
  have hlen : u.1.length = v.1.length + 1 := by
    conv_lhs => rw [hu_eq]
    simp
  have htake : ∀ k : Fin v.1.length,
      pathPrefixRTLIndices t.val u ⟨k.1, by have := k.2; omega⟩ =
        pathPrefixRTLIndices t.val v k := by
    intro k
    rw [pathPrefixRTLIndices_eq, pathPrefixRTLIndices_eq]
    dsimp only
    have ht : List.take k.1 u.1 = List.take k.1 v.1 := by
      conv_lhs => rw [hu_eq]
      exact List.take_append_of_le_length k.2.le
    have hg : u.1[k.1]'(by have := k.2; omega) = v.1[k.1] := by
      have hd := List.getElem_dropLast (xs := u.1) (i := k.1)
        (by rw [← parentPath_val, hp]; exact k.2)
      simpa only [← parentPath_val, hp] using hd.symm
    rw [ht, hg]
  have hlast : pathPrefixRTLIndices t.val u ⟨v.1.length, by omega⟩ = rtlChildIndex t.val u := by
    rw [pathPrefixRTLIndices_eq_rtlChildIndex]
    congr 1
    ext1
    dsimp only
    exact List.take_of_length_le (by omega)
  rw [nodeCoord_def, nodeCoord_def]
  have hsum_u : ∑ k : Fin u.1.length,
      (pathPrefixRTLIndices t.val u k : ℝ) * (((maxArity t.val + 2 : ℝ) ^ (k.1 + 1))⁻¹) =
      (∑ k : Fin v.1.length,
        (pathPrefixRTLIndices t.val v k : ℝ) * (((maxArity t.val + 2 : ℝ) ^ (k.1 + 1))⁻¹)) +
        (rtlChildIndex t.val u : ℝ) * (((maxArity t.val + 2 : ℝ) ^ (v.1.length + 1))⁻¹) := by
    have hcong : ∑ k : Fin u.1.length,
        (pathPrefixRTLIndices t.val u k : ℝ) * (((maxArity t.val + 2 : ℝ) ^ (k.1 + 1))⁻¹) =
        ∑ k : Fin (v.1.length + 1),
          (pathPrefixRTLIndices t.val u ⟨k.1, by omega⟩ : ℝ) *
            (((maxArity t.val + 2 : ℝ) ^ (k.1 + 1))⁻¹) :=
      Finset.sum_bij (fun k _ ↦ ⟨k.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun k _ ↦ ⟨⟨k.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [hcong, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, hlast]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [htake k]
  rw [hsum_u, hlen]
  push_cast
  ring

/-- Sharp lower bound: `1 < nodeCoord t u - nodeCoord t v` when `v` is the parent of `u`. -/
theorem one_lt_nodeCoord_sub_of_parentPath {n : ℕ} (t : PlaneTree n) {u v : NonRootNode t.val}
    (hp : (parentPath u).1 = v.1) : 1 < nodeCoord t u - nodeCoord t v := by
  rw [nodeCoord_sub_eq_of_parentPath t hp]
  have hr : (1 : ℝ) ≤ (rtlChildIndex t.val u : ℝ) := by
    exact_mod_cast one_le_rtlChildIndex t.val u
  have hb : 0 < ((maxArity t.val + 2 : ℝ) ^ (v.1.length + 1))⁻¹ :=
    inv_pos.mpr (pow_pos (base_pos t) _)
  nlinarith

/-- Sharp upper bound in terms of `maxArity` when `v` is the parent of `u`. -/
theorem nodeCoord_sub_le_of_parentPath {n : ℕ} (t : PlaneTree n) {u v : NonRootNode t.val}
    (hp : (parentPath u).1 = v.1) :
    nodeCoord t u - nodeCoord t v ≤
      1 + (maxArity t.val : ℝ) * (((maxArity t.val + 2 : ℝ) ^ (v.1.length + 1))⁻¹) := by
  rw [nodeCoord_sub_eq_of_parentPath t hp]
  have hr : (rtlChildIndex t.val u : ℝ) ≤ (maxArity t.val : ℝ) := by
    exact_mod_cast rtlChildIndex_le_maxArity t.val u
  have hb : 0 ≤ ((maxArity t.val + 2 : ℝ) ^ (v.1.length + 1))⁻¹ :=
    inv_nonneg.mpr (pow_nonneg (base_pos t).le _)
  nlinarith

/-- Repaired sharp upper bound `nodeCoord t u - nodeCoord t v < 1 + (m + 2) ^ (-v.1.length)`
(correcting the exponent `-ℓ + 1` in the proof of `lem:parent-cond` to `-ℓ`). -/
theorem nodeCoord_sub_lt_of_parentPath {n : ℕ} (t : PlaneTree n) {u v : NonRootNode t.val}
    (hp : (parentPath u).1 = v.1) :
    nodeCoord t u - nodeCoord t v < 1 + (((maxArity t.val + 2 : ℝ) ^ v.1.length)⁻¹) := by
  have hle := nodeCoord_sub_le_of_parentPath t hp
  have hb_pos : 0 < (maxArity t.val + 2 : ℝ) := base_pos t
  have hpow_pos : 0 < ((maxArity t.val + 2 : ℝ) ^ (v.1.length + 1))⁻¹ :=
    inv_pos.mpr (pow_pos hb_pos _)
  have hmul : (maxArity t.val : ℝ) * (((maxArity t.val + 2 : ℝ) ^ (v.1.length + 1))⁻¹) <
      (maxArity t.val + 2 : ℝ) * (((maxArity t.val + 2 : ℝ) ^ (v.1.length + 1))⁻¹) :=
    mul_lt_mul_of_pos_right (by linarith) hpow_pos
  have heq : (maxArity t.val + 2 : ℝ) * (((maxArity t.val + 2 : ℝ) ^ (v.1.length + 1))⁻¹) =
      ((maxArity t.val + 2 : ℝ) ^ v.1.length)⁻¹ := by
    have hne : (maxArity t.val + 2 : ℝ) ^ v.1.length ≠ 0 := pow_ne_zero _ hb_pos.ne'
    rw [pow_succ]
    field_simp
  linarith

private lemma lex_dichotomy_of_ne_of_eq_length : ∀ {p q : List ℕ}, p ≠ q → p.length = q.length →
    List.Lex (· < ·) p q ∨ List.Lex (· < ·) q p
  | [], [], hne, _ => absurd rfl hne
  | [], _ :: _, _, hlen => by simp at hlen
  | _ :: _, [], _, hlen => by simp at hlen
  | a :: p, b :: q, hne, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact Or.inl (List.Lex.rel hab)
    · exact (lex_dichotomy_of_ne_of_eq_length (fun h ↦ hne (congrArg (a :: ·) h)) hlen).imp
        List.Lex.cons List.Lex.cons
    · exact Or.inr (List.Lex.rel hba)

/-- Separation bound at equal depth: distinct nodes `w ≠ v` at depth `ℓ` have coordinates
separated by at least `(m + 2) ^ (-ℓ)`. -/
theorem inv_pow_le_abs_nodeCoord_sub {n : ℕ} (t : PlaneTree n) {w v : NonRootNode t.val}
    (hne : w ≠ v) (hlen : w.1.length = v.1.length) :
    (((maxArity t.val + 2 : ℝ) ^ v.1.length)⁻¹) ≤ |nodeCoord t w - nodeCoord t v| := by
  have hpne : w.1 ≠ v.1 := fun h ↦ hne (NonRootNode.ext h)
  have hpos : 0 ≤ ((maxArity t.val + 2 : ℝ) ^ v.1.length)⁻¹ :=
    inv_nonneg.mpr (pow_nonneg (base_pos t).le _)
  rcases lex_dichotomy_of_ne_of_eq_length hpne hlen with hlex | hlex
  · have h := inv_pow_le_nodeCoord_sub_of_lex t hlen hlex
    rwa [abs_of_nonneg (by linarith)]
  · have h := inv_pow_le_nodeCoord_sub_of_lex t hlen.symm hlex
    rw [hlen] at h
    rwa [abs_sub_comm, abs_of_nonneg (by linarith)]

private lemma nodeCoord_le_parent_of_add_one_lt {n : ℕ} (t : PlaneTree n)
    {u v w : NonRootNode t.val} (hp : (parentPath u).1 = v.1)
    (hw : nodeCoord t w + 1 < nodeCoord t u) : nodeCoord t w ≤ nodeCoord t v := by
  by_contra hlt
  have hvw : nodeCoord t v < nodeCoord t w := lt_of_not_ge hlt
  have hv_gt := nodeCoord_gt_depth t v
  have hv_lt := nodeCoord_lt_depth_add_one t v
  have hw_gt := nodeCoord_gt_depth t w
  have hw_lt := nodeCoord_lt_depth_add_one t w
  have hu_lt := nodeCoord_lt_depth_add_one t u
  have hu_len : u.1.length = v.1.length + 1 := by
    have h := List.length_dropLast (xs := u.1)
    rw [← parentPath_val, hp] at h
    have hpos : 0 < u.1.length := List.length_pos_iff.mpr u.2.1
    omega
  have hle1 : v.1.length ≤ w.1.length := by
    by_contra hnot
    have : (w.1.length : ℝ) + 1 ≤ (v.1.length : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.not_le.mp hnot)
    linarith
  have hle2 : w.1.length ≤ v.1.length := by
    by_contra hnot
    have : (v.1.length : ℝ) + 1 ≤ (w.1.length : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.not_le.mp hnot)
    have : (u.1.length : ℝ) + 1 = (v.1.length : ℝ) + 2 := by
      rw [hu_len]
      push_cast
      ring
    linarith
  have hw_ne : w ≠ v := fun h ↦ absurd (congrArg (nodeCoord t) h) hvw.ne'
  have hsep := inv_pow_le_abs_nodeCoord_sub t hw_ne (by omega)
  rw [abs_of_pos (sub_pos.mpr hvw)] at hsep
  linarith [nodeCoord_sub_lt_of_parentPath t hp]

/-- Every child of the root has coordinate strictly below `2`. -/
theorem nodeCoord_parent_lt_add_one_of_root {n : ℕ} (t : PlaneTree n) {u : NonRootNode t.val}
    (hroot : (parentPath u).1 = []) : nodeCoord t u < 2 := by
  have hu_len : u.1.length = 1 := by
    have h := List.length_dropLast (xs := u.1)
    rw [← parentPath_val, hroot, List.length_nil] at h
    have hpos : 0 < u.1.length := List.length_pos_iff.mpr u.2.1
    omega
  have hu_lt := nodeCoord_lt_depth_add_one t u
  rw [hu_len] at hu_lt
  norm_num at hu_lt
  exact hu_lt

/-- No non-root node `w` satisfies `nodeCoord t w + 1 < nodeCoord t u` when `u` is a child of the
root. -/
theorem not_nodeCoord_add_one_lt_of_root {n : ℕ} (t : PlaneTree n) {u : NonRootNode t.val}
    (hroot : (parentPath u).1 = []) (w : NonRootNode t.val) :
    ¬ (nodeCoord t w + 1 < nodeCoord t u) := by
  have hu := nodeCoord_parent_lt_add_one_of_root t hroot
  have hw := nodeCoord_gt_depth t w
  have hw_len : (1 : ℝ) ≤ (w.1.length : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (List.length_pos_iff.mpr w.2.1)
  linarith

/-- Repaired `lem:parent-cond`: for non-root nodes `u, v`, `v` is the parent of `u` iff
`nodeCoord t v` is the largest coordinate strictly smaller than `nodeCoord t u - 1`. -/
theorem parentPath_iff_largest_lt_sub_one {n : ℕ} (t : PlaneTree n) (u v : NonRootNode t.val) :
    (parentPath u).1 = v.1 ↔
      nodeCoord t v + 1 < nodeCoord t u ∧
        ∀ w : NonRootNode t.val, nodeCoord t w + 1 < nodeCoord t u →
          nodeCoord t w ≤ nodeCoord t v := by
  constructor
  · intro hp
    exact ⟨by linarith [one_lt_nodeCoord_sub_of_parentPath t hp], fun w hw ↦
      nodeCoord_le_parent_of_add_one_lt t hp hw⟩
  · rintro ⟨hv_lt, hmax⟩
    by_cases hnil : (parentPath u).1 = []
    · exact absurd hv_lt (not_nodeCoord_add_one_lt_of_root t hnil v)
    · let v' : NonRootNode t.val := ⟨(parentPath u).1, hnil, (parentPath u).2⟩
      have hv'_lt : nodeCoord t v' + 1 < nodeCoord t u := by
        linarith [one_lt_nodeCoord_sub_of_parentPath t (v := v') rfl]
      have heq := nodeCoord_injective t
        (le_antisymm (nodeCoord_le_parent_of_add_one_lt t (v := v') rfl hv_lt) (hmax v' hv'_lt))
      exact congrArg Subtype.val heq.symm

/-- Strict order characterization of `lactoposet n t`: `i < j` in `lactoposet n t` iff the parent
of `bfsEquiv t j` is a non-root node `bfsEquiv t p` with `i ≤ p`. -/
theorem lactoposet_rel_iff_le_parent {n : ℕ} (t : PlaneTree n) (i j : Fin n) :
    (lactoposet n t).rel i j ∧ i ≠ j ↔
      ∃ p : Fin n,
        (parentPath (bfsEquiv t j)).1 = (bfsEquiv t p).1 ∧ i ≤ p := by
  rw [lactoposet_realization_spec]
  constructor
  · rintro ⟨hrel, hne⟩
    have hlt := hrel.resolve_left hne
    by_cases hroot : (parentPath (bfsEquiv t j)).1 = []
    · exact absurd hlt (not_nodeCoord_add_one_lt_of_root t hroot (bfsEquiv t i))
    · let v : NonRootNode t.val :=
        ⟨(parentPath (bfsEquiv t j)).1, hroot, (parentPath (bfsEquiv t j)).2⟩
      let p : Fin n := (bfsEquiv t).symm v
      have hp_eq : (parentPath (bfsEquiv t j)).1 = (bfsEquiv t p).1 :=
        congrArg Subtype.val ((bfsEquiv t).apply_symm_apply v).symm
      have hmax := ((parentPath_iff_largest_lt_sub_one t (bfsEquiv t j)
        (bfsEquiv t p)).mp hp_eq).2 (bfsEquiv t i) hlt
      exact ⟨p, hp_eq, by simpa using (nodeCoord_le_iff_bfs t _ _).mp hmax⟩
  · rintro ⟨p, hp_eq, hip⟩
    have hp_lt := one_lt_nodeCoord_sub_of_parentPath t hp_eq
    have hi_le := (nodeCoord_strictMono_bfs t).monotone hip
    have hlt : nodeCoord t (bfsEquiv t i) + 1 < nodeCoord t (bfsEquiv t j) := by linarith
    exact ⟨Or.inr hlt, fun heq ↦ by subst heq; linarith⟩

/-- Witness showing why the literal bound `< 1 + x_u` in the statement of `lem:parent-cond` fails:
on the 2-edge path tree, the node `u` itself satisfies `x_u < 1 + x_u` and `x_v < x_u`. -/
theorem not_parentPath_iff_largest_lt_one_add :
    ∃ (n : ℕ) (t : PlaneTree n) (u v : NonRootNode t.val),
      (parentPath u).1 = v.1 ∧
      ¬ (nodeCoord t v < 1 + nodeCoord t u ∧
        ∀ w : NonRootNode t.val, nodeCoord t w < 1 + nodeCoord t u →
          nodeCoord t w ≤ nodeCoord t v) := by
  let t : PlaneTree 2 := ⟨.node () [.node () [.node () []]], rfl⟩
  let u : NonRootNode t.val := ⟨[0, 0], List.cons_ne_nil _ _, by simp [t]⟩
  let v : NonRootNode t.val := ⟨[0], List.cons_ne_nil _ _, by simp [t]⟩
  have hp : (parentPath u).1 = v.1 := by rw [parentPath_val]; rfl
  refine ⟨2, t, u, v, hp, fun ⟨_, hmax⟩ ↦ ?_⟩
  have hle : nodeCoord t u ≤ nodeCoord t v := hmax u (by linarith)
  linarith [one_lt_nodeCoord_sub_of_parentPath t hp]

/-- Witness showing why the exponent `-(ℓ - 1)` in the proof of `lem:parent-cond` fails: on the
3-node depth-1 branching tree (`m = 2`, `ℓ = 1`), the two depth-1 children satisfy
`|x_w - x_v| = 1 / 4 < 1 = 4 ^ (-(1 - 1))`. -/
theorem not_inv_pow_sub_one_le_abs_nodeCoord_sub :
    ∃ (n : ℕ) (t : PlaneTree n) (w v : NonRootNode t.val),
      w ≠ v ∧ w.1.length = v.1.length ∧
      ¬ ((((maxArity t.val + 2 : ℝ) ^ (v.1.length - 1))⁻¹) ≤
        |nodeCoord t w - nodeCoord t v|) := by
  let t : PlaneTree 2 := ⟨.node () [.node () [], .node () []], rfl⟩
  let w : NonRootNode t.val := ⟨[0], List.cons_ne_nil _ _, by simp [t]⟩
  let v : NonRootNode t.val := ⟨[1], List.cons_ne_nil _ _, by simp [t]⟩
  have hne : w ≠ v := by
    intro h
    have hval := congrArg Subtype.val h
    simp [w, v] at hval
  have hlen : w.1.length = v.1.length := rfl
  refine ⟨2, t, w, v, hne, hlen, ?_⟩
  have hv_len : v.1.length = 1 := rfl
  have hpow : (((maxArity t.val + 2 : ℝ) ^ (v.1.length - 1))⁻¹) = 1 := by
    rw [hv_len]
    norm_num
  have hw_coord : nodeCoord t w = 1 + 2 * ((maxArity t.val + 2 : ℝ))⁻¹ := by
    rw [nodeCoord_def]
    have hsum : ∑ k : Fin w.1.length,
        (pathPrefixRTLIndices t.val w k : ℝ) * (((maxArity t.val + 2 : ℝ) ^ (k.1 + 1))⁻¹) =
        2 * ((maxArity t.val + 2 : ℝ))⁻¹ := by
      have hw0 : (0 : ℕ) < w.1.length := by simp [w]
      rw [Finset.sum_eq_single ⟨0, hw0⟩
        (fun k _ hk ↦ absurd (Fin.ext (by have := k.2; simp [w] at this; omega)) hk)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [pathPrefixRTLIndices_eq]
      simp [w, t]
    rw [hsum]
    simp [w]
  have hv_coord : nodeCoord t v = 1 + ((maxArity t.val + 2 : ℝ))⁻¹ := by
    rw [nodeCoord_def]
    have hsum : ∑ k : Fin v.1.length,
        (pathPrefixRTLIndices t.val v k : ℝ) * (((maxArity t.val + 2 : ℝ) ^ (k.1 + 1))⁻¹) =
        ((maxArity t.val + 2 : ℝ))⁻¹ := by
      have hv0 : (0 : ℕ) < v.1.length := by simp [v]
      rw [Finset.sum_eq_single ⟨0, hv0⟩
        (fun k _ hk ↦ absurd (Fin.ext (by have := k.2; simp [v] at this; omega)) hk)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [pathPrefixRTLIndices_eq]
      simp [v, t]
    rw [hsum]
    simp [v]
  have hdiff : nodeCoord t w - nodeCoord t v = ((maxArity t.val + 2 : ℝ))⁻¹ := by
    rw [hw_coord, hv_coord]
    ring
  have hm : (2 : ℝ) ≤ (maxArity t.val : ℝ) := by
    exact_mod_cast by simpa [t] using arityAt_le_maxArity t.val ⟨[], validPath_nil t.val⟩
  have hb : (4 : ℝ) ≤ (maxArity t.val + 2 : ℝ) := by linarith
  have hinv_pos : 0 < ((maxArity t.val + 2 : ℝ))⁻¹ := inv_pos.mpr (by linarith)
  have hinv_le : ((maxArity t.val + 2 : ℝ))⁻¹ ≤ 1 / 4 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  rw [hpow, hdiff, abs_of_pos hinv_pos]
  linarith

end ParentCondition

end

end Papers.arxiv_2212_13040
