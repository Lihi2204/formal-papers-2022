module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aren Martinian, Andrés R. Vindas-Meléndez,
   "On the critical group of hinge graphs", arXiv:2210.01793, https://arxiv.org/abs/2210.01793.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01793.CoreReduction
public import Papers.arxiv_2210_01793.DivisorArithmetic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hinge Graphs with Different Base Shapes: Orders of `K(H)`, `δ_{x,y}`, and `ε_{x,y,i}`

This module formalizes the general critical-group order formulas and the orders of `δ_{x,y}` and
`ε_{x,y,i}` for hinge graphs with arbitrary base cycle lengths in *On the critical group of hinge
graphs* (`arXiv:2210.01793v3`) by Aren Martinian and Andrés R. Vindas-Meléndez, under standard Lean
axioms:

1. **General critical group order formula (`natCard_criticalGroup_hingeGraph_div`,
   `natCard_criticalGroup_hingeGraph_snoc`, `natCard_criticalGroup_hingeGraph_one`,
   `natCard_criticalGroup_hingeGraph_two`,
   `natCard_criticalGroup_hingeGraph_add_one_of_sum_div_eq_pow`)**:
   the quotient-sum formula `|K(H)| = a + ∑ i, a / (k_i - 1)` for `a = ∏ i, (k_i - 1)`, together
   with the cycle-attachment recurrence, the one- and two-cycle base cases, and the
   Gaudet-Jensen-Ranganathan specialization for `s`-subdivided banana graphs.
2. **Order of the shared-edge divisor `δ_{x,y}` (`diffDeltaFiringVec`,
   `chipFire_hingeDelta_diffDeltaFiringVec`, `addOrderOf_hingeDeltaDiv`,
   `addOrderOf_hingeDeltaDiv_H234`)**:
   the explicit integer chip-firing vector annihilating `(b + ∑ i, b / (k_i - 1)) • δ_{x,y}` for
   `b = lcm_i (k_i - 1)`, exact order `b + ∑ i, b / (k_i - 1)` via kernel-shift coprimality, and
   the concrete witness `|δ_{x,y}| = 25` on `H_{2,3,4}` (`k = ![3, 4, 5]`).
3. **Order of the cycle-adjacent divisors `ε_{x,y,i}` (`dvd_natCard_criticalGroup_of_exists_dvd`,
   `addOrderOf_hingeEpsilonDiv_eq_gcd_mul`, `addOrderOf_hingeEpsilonDiv_div_hingeDeltaDiv`,
   `addOrderOf_hingeEpsilonDiv_eq_mul_iff`, `addOrderOf_hingeEpsilonDiv`)**:
   unconditional exact order `gcd(lcm_{j ≠ i}(k_j - 1), k_i - 1) * |δ_{x,y}|`, characterization
   of when `|ε_{x,y,i}| = (k_i - 1) * |δ_{x,y}|`, and sufficiency of a second cycle whose
   parameter `k_j - 1` is a multiple of `k_i - 1`.

## Main declarations

* `Papers.«arxiv-2210.01793».natCard_criticalGroup_hingeGraph_div`,
  `Papers.«arxiv-2210.01793».natCard_criticalGroup_hingeGraph_add_one_of_sum_div_eq_pow`
* `Papers.«arxiv-2210.01793».diffDeltaFiringVec`,
  `Papers.«arxiv-2210.01793».addOrderOf_hingeDeltaDiv`
* `Papers.«arxiv-2210.01793».addOrderOf_hingeEpsilonDiv_eq_gcd_mul`,
  `Papers.«arxiv-2210.01793».addOrderOf_hingeEpsilonDiv`

## Source correspondence

* Section 4 (`arXiv:2210.01793v3`, `arxiv.tex:697-818`, Figure 12):
  * Theorem 4.1 (`\label{thm:general_order}`, `arxiv.tex:704-732`):
    `natCard_criticalGroup_hingeGraph_div`, `natCard_criticalGroup_hingeGraph_one`,
    `natCard_criticalGroup_hingeGraph_two`, `natCard_criticalGroup_hingeGraph_snoc`.
  * Remark 4.2 (`arxiv.tex:734-738`):
    `natCard_criticalGroup_hingeGraph_add_one_of_sum_div_eq_pow`.
  * Proposition 4.3 (`\label{diffdelta}`, `arxiv.tex:741-781`), Figure 12 (`\label{figb}`,
    `arxiv.tex:759-764`): `diffDeltaFiringVec`, `chipFire_hingeDelta_diffDeltaFiringVec`,
    `addOrderOf_hingeDeltaDiv`, `addOrderOf_hingeDeltaDiv_H234`.
  * Section 4 prose (`arxiv.tex:785-788`): `dvd_natCard_criticalGroup_of_exists_dvd`.
  * Theorem 4.4 (`\label{thm:diffepsilon}`, `arxiv.tex:790-813`):
    `addOrderOf_hingeEpsilonDiv_eq_gcd_mul`, `addOrderOf_hingeEpsilonDiv_div_hingeDeltaDiv`,
    `addOrderOf_hingeEpsilonDiv_eq_mul_iff`, `addOrderOf_hingeEpsilonDiv`.
  * Remark 4.5 (`\label{rmk:lcmep}`, `arxiv.tex:815-818`): see `DifferentBasesQuotient.lean`.

## Formalization notes

None. (See `DifferentBasesStructure.lean` for Theorem 4.6, Example 4.7, Theorem 4.9, and Example
4.10, and `DifferentBasesQuotient.lean` for Remark 4.5 and quotient identities.)
-/

public section

namespace Papers.arxiv_2210_01793

open Finset Matrix SimpleGraph

/-- Local finiteness instance for the critical group of any hinge graph `hingeGraph k`. -/
local instance instFiniteHingeGraphCriticalGroup {n : ℕ} (k : Fin n → ℕ) :
    Finite (hingeGraph k).criticalGroup :=
  SimpleGraph.finite_criticalGroup (hingeGraph k)

/-! ### 1. General Critical Group Order Formula -/

/-- Closed-form quotient-sum formula for the order of the critical group of `hingeGraph k` when
`∀ i, 3 ≤ k i`: writing `a = ∏ i, (k i - 1)`, the critical group has order
`a + ∑ i, a / (k i - 1)`. -/
theorem natCard_criticalGroup_hingeGraph_div {n : ℕ} {k : Fin n → ℕ}
    (hk : ∀ i : Fin n, 3 ≤ k i) :
    let a := ∏ i : Fin n, (k i - 1)
    Nat.card (hingeGraph k).criticalGroup = a + ∑ i : Fin n, a / (k i - 1) := by
  dsimp only []
  rw [natCard_criticalGroup_hingeGraph hk]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd_pos : 0 < k i - 1 := by have := hk i; omega
  have hmul := Finset.mul_prod_erase Finset.univ (fun j ↦ k j - 1) (Finset.mem_univ i)
  rw [← hmul, Nat.mul_div_cancel_left _ hd_pos]

/-- Inductive recurrence for the order of the critical group under attaching an `(n + 1)`-st cycle
of length `m` along the shared hinge edge. -/
theorem natCard_criticalGroup_hingeGraph_snoc {n : ℕ} {k : Fin n → ℕ} {m : ℕ}
    (hk : ∀ i : Fin n, 3 ≤ k i) (hm : 3 ≤ m) :
    Nat.card (hingeGraph (Fin.snoc (α := fun _ ↦ ℕ) k m)).criticalGroup =
      (m - 1) * Nat.card (hingeGraph k).criticalGroup + ∏ i, (k i - 1) := by
  rw [(hingeGraph_connected _).natCard_criticalGroup_eq_spanningTreeCount,
    (hingeGraph_connected k).natCard_criticalGroup_eq_spanningTreeCount,
    spanningTreeCount_hingeGraph_snoc hk hm]

/-- Base case `n = 1`: a hinge graph with a single cycle of length `k₀ ≥ 3` has critical group of
order `k₀`. -/
theorem natCard_criticalGroup_hingeGraph_one {k₀ : ℕ} (hk₀ : 3 ≤ k₀) :
    Nat.card (hingeGraph ![k₀]).criticalGroup = k₀ := by
  have hk : ∀ i : Fin 1, 3 ≤ (![k₀] : Fin 1 → ℕ) i := Fin.forall_fin_one.mpr hk₀
  rw [natCard_criticalGroup_hingeGraph hk, Fin.prod_univ_one, Fin.sum_univ_one]
  have herase : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
  rw [herase, Finset.prod_empty]; simp only [Matrix.cons_val_zero]; omega

/-- Base case `n = 2`: a hinge graph with two cycles of lengths `k₀ ≥ 3` and `k₁ ≥ 3` has critical
group of order `k₀ * k₁ - 1`. -/
theorem natCard_criticalGroup_hingeGraph_two {k₀ k₁ : ℕ} (hk₀ : 3 ≤ k₀) (hk₁ : 3 ≤ k₁) :
    Nat.card (hingeGraph ![k₀, k₁]).criticalGroup = k₀ * k₁ - 1 := by
  have hk : ∀ i : Fin 2, 3 ≤ (![k₀, k₁] : Fin 2 → ℕ) i := Fin.forall_fin_two.mpr ⟨hk₀, hk₁⟩
  rw [natCard_criticalGroup_hingeGraph hk, Fin.prod_univ_two, Fin.sum_univ_two]
  have herase0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have herase1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [herase0, herase1, Finset.prod_singleton, Finset.prod_singleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  zify [show 1 ≤ k₀ by omega, show 1 ≤ k₁ by omega, show 1 ≤ k₀ * k₁ by nlinarith]
  ring

/-- Gaudet-Jensen-Ranganathan specialization for `s`-subdivided banana (hinge) graphs with
`2 ≤ s i`: when `∑ i, (∏ j, s j) / s i = p ^ r`, the critical group of
`hingeGraph (fun i ↦ s i + 1)` has order `(∏ i, s i) + p ^ r`. -/
theorem natCard_criticalGroup_hingeGraph_add_one_of_sum_div_eq_pow {n : ℕ} {s : Fin n → ℕ}
    (hs : ∀ i : Fin n, 2 ≤ s i) {p r : ℕ}
    (hsum : (∑ i : Fin n, (∏ j : Fin n, s j) / s i) = p ^ r) :
    Nat.card (hingeGraph (fun i ↦ s i + 1)).criticalGroup = (∏ i : Fin n, s i) + p ^ r := by
  rw [natCard_criticalGroup_hingeGraph_div (fun i ↦ by have := hs i; omega)]
  simp only [Nat.add_sub_cancel]
  rw [hsum]

/-! ### 2. Order of the Shared-Edge Divisor `δ_{x,y}` -/

/-- Chip-firing vector for `δ_{x,y}` on a hinge graph with general base cycle lengths: fires
`hingeX` a total of `b = lcm_i (k_i - 1)` times, never fires `hingeY`, and applies `b / (k_j - 1)`
iterations of the consecutive firing vector along each cycle `j`. -/
def diffDeltaFiringVec {n : ℕ} (k : Fin n → ℕ) : HingeVertex k → ℤ :=
  let b : ℕ := Finset.univ.lcm (fun i ↦ k i - 1)
  (b : ℤ) • Pi.single hingeX 1 +
    ∑ j : Fin n, ((b / (k j - 1) : ℕ) : ℤ) • consecutiveFiringVec k j

/-- Definitional equation for `diffDeltaFiringVec`. -/
theorem diffDeltaFiringVec_def {n : ℕ} (k : Fin n → ℕ) :
    diffDeltaFiringVec k =
      let b : ℕ := Finset.univ.lcm (fun i ↦ k i - 1)
      (b : ℤ) • Pi.single hingeX 1 +
        ∑ j : Fin n, ((b / (k j - 1) : ℕ) : ℤ) • consecutiveFiringVec k j := by
  rfl

/-- `diffDeltaFiringVec k` fires `hingeX` exactly `lcm_i (k_i - 1)` times. -/
@[simp] theorem diffDeltaFiringVec_hingeX {n : ℕ} (k : Fin n → ℕ) :
    diffDeltaFiringVec k hingeX = ((Finset.univ.lcm (fun i ↦ k i - 1) : ℕ) : ℤ) := by
  simp [diffDeltaFiringVec_def, Finset.sum_apply]

/-- `diffDeltaFiringVec k` vanishes at `hingeY`. -/
@[simp] theorem diffDeltaFiringVec_hingeY {n : ℕ} (k : Fin n → ℕ) :
    diffDeltaFiringVec k hingeY = 0 := by
  simp [diffDeltaFiringVec_def, Finset.sum_apply]

/-- Evaluation of `diffDeltaFiringVec k` on internal cycle vertices. -/
@[simp] theorem diffDeltaFiringVec_cycleInternal {n : ℕ} (k : Fin n → ℕ) (j : Fin n)
    (s : Fin (k j - 2)) :
    diffDeltaFiringVec k (cycleInternal j s) =
      ((Finset.univ.lcm (fun i ↦ k i - 1) / (k j - 1) : ℕ) : ℤ) * (k j - 2 - s.val : ℤ) := by
  rw [diffDeltaFiringVec_def]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  have h0 : (Pi.single hingeX 1 : HingeVertex k → ℤ) (cycleInternal j s) = 0 := by simp
  rw [h0, mul_zero, zero_add, Finset.sum_eq_single j]
  · simp
  · intro m _ hmj; simp [consecutiveFiringVec_cycleInternal, Ne.symm hmj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- At the last internal vertex of cycle `j` (adjacent to `hingeY`), `diffDeltaFiringVec k` takes
the value `lcm_i (k_i - 1) / (k_j - 1)`. -/
theorem diffDeltaFiringVec_lastInternal {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 3 ≤ k i) (j : Fin n) :
    diffDeltaFiringVec k (cycleInternal j ⟨k j - 3, by have := hk j; omega⟩) =
      ((Finset.univ.lcm (fun i ↦ k i - 1) / (k j - 1) : ℕ) : ℤ) := by
  rw [diffDeltaFiringVec_cycleInternal]
  have := hk j
  rw [show (k j - 2 - (k j - 3 : ℕ) : ℤ) = 1 by omega, mul_one]

/-- Chip-firing `((b + ∑ i, b / (k i - 1) : ℕ) : ℤ) • hingeDelta k` by `diffDeltaFiringVec k`
produces the zero divisor. -/
theorem chipFire_hingeDelta_diffDeltaFiringVec {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 3 ≤ k i) :
    let b := Finset.univ.lcm (fun i ↦ k i - 1)
    (hingeGraph k).chipFire (((b + ∑ i : Fin n, b / (k i - 1) : ℕ) : ℤ) • hingeDelta k)
        (diffDeltaFiringVec k) = 0 := by
  dsimp only []
  let eX : HingeVertex k → ℤ := Pi.single hingeX 1
  let eY : HingeVertex k → ℤ := Pi.single hingeY 1
  let eF : Fin n → HingeVertex k → ℤ := fun j ↦ Pi.single (firstInternal j (hk j)) 1
  have hlapX : (hingeGraph k).lapMatrix ℤ *ᵥ eX =
      (n + 1 : ℤ) • eX - eY - ∑ j : Fin n, eF j := by
    ext v
    rcases v with ((_ | _) | ⟨j, s⟩)
    · rw [SimpleGraph.lapMatrix_mulVec_apply]
      change ↑((hingeGraph k).degree hingeX) * eX hingeX -
        ∑ u ∈ (hingeGraph k).neighborFinset hingeX, eX u = _
      rw [degree_hingeX hk, Finset.sum_eq_zero fun u hu ↦
        Pi.single_eq_of_ne (((hingeGraph k).ne_of_adj ((mem_neighborFinset _ _ _).mp hu)).symm) 1]
      simp [eX, eY, eF, Finset.sum_apply]
    · rw [SimpleGraph.lapMatrix_mulVec_apply]
      change ↑((hingeGraph k).degree hingeY) * eX hingeY -
        ∑ u ∈ (hingeGraph k).neighborFinset hingeY, eX u = _
      rw [neighborFinset_hingeY hk, Finset.sum_insert (by simp),
        Finset.sum_eq_zero (fun x hx ↦ by
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; simp [eX]), add_zero]
      simp [eX, eY, eF, Finset.sum_apply]
    · rw [lapMatrix_mulVec_cycleInternal eX j s]
      have hnext0 : (if h : s.val + 1 = k j - 2 then eX hingeY
          else eX (cycleInternal j ⟨s.val + 1, by have := s.isLt; omega⟩)) = 0 := by
        split_ifs <;> simp [eX]
      rw [hnext0, add_zero, show eX (cycleInternal j s) = 0 by simp [eX], mul_zero, zero_sub]
      by_cases hs0 : s.val = 0
      · have hfirst : cycleInternal j s = firstInternal j (hk j) := by
          rw [firstInternal_def]; congr 2; exact Fin.ext hs0
        simp only [hs0, ↓reduceIte, eX, eY, eF, hfirst, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_apply, Pi.single_eq_of_ne (firstInternal_ne_hingeX j (hk j)),
          Pi.single_eq_of_ne (firstInternal_ne_hingeY j (hk j)), mul_zero, sub_zero]
        rw [Finset.sum_eq_single j (fun m _ hmj ↦ by simp [firstInternal_def, hmj.symm])
          (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp
      · have hnf : ∀ m : Fin n, cycleInternal j s ≠ firstInternal m (hk m) := fun m h ↦ by
          rw [firstInternal_def] at h
          rcases Sigma.mk.inj_iff.mp (Sum.inr.inj h) with ⟨rfl, hheq⟩
          exact hs0 (congrArg Fin.val (eq_of_heq hheq))
        simp [hs0, eX, eY, eF, Finset.sum_apply, Pi.single_eq_of_ne (hnf _)]
  rw [SimpleGraph.chipFire_def, diffDeltaFiringVec_def]
  set b : ℕ := Finset.univ.lcm (fun i ↦ k i - 1)
  change (((b + ∑ i : Fin n, b / (k i - 1) : ℕ) : ℤ) • hingeDelta k) -
      (hingeGraph k).lapMatrix ℤ *ᵥ
        ((b : ℤ) • eX + ∑ j : Fin n, ((b / (k j - 1) : ℕ) : ℤ) • consecutiveFiringVec k j) = 0
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, hlapX, Matrix.mulVec_sum]
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      (hingeGraph k).lapMatrix ℤ *ᵥ (((b / (k j - 1) : ℕ) : ℤ) • consecutiveFiringVec k j) =
        (b : ℤ) • eF j - ((b / (k j - 1) : ℕ) : ℤ) • eY -
          ((b : ℤ) - ((b / (k j - 1) : ℕ) : ℤ)) • eX := by
    intro j _
    rw [Matrix.mulVec_smul, lapMatrix_mulVec_consecutiveFiringVec k j (hk j)]
    have hdvd : k j - 1 ∣ b := Finset.dvd_lcm (Finset.mem_univ j)
    have hmul1 : ((b / (k j - 1) : ℕ) : ℤ) * ((k j : ℤ) - 1) = (b : ℤ) := by
      rw [show ((k j : ℤ) - 1) = ((k j - 1 : ℕ) : ℤ) by have := hk j; omega,
        ← Nat.cast_mul, Nat.div_mul_cancel hdvd]
    ext v
    change ((b / (k j - 1) : ℕ) : ℤ) *
        ((((k j : ℤ) - 1) * eF j v - ((k j : ℤ) - 2) * eX v) - eY v) =
      ((b : ℤ) * eF j v - ((b / (k j - 1) : ℕ) : ℤ) * eY v) -
        ((b : ℤ) - ((b / (k j - 1) : ℕ) : ℤ)) * eX v
    linear_combination (eF j v - eX v) * hmul1
  rw [Finset.sum_congr rfl hterm, hingeDelta_def]
  ext v
  change (((b + ∑ i : Fin n, b / (k i - 1) : ℕ) : ℤ) • (eX - eY) -
      ((b : ℤ) • ((n + 1 : ℤ) • eX - eY - ∑ j : Fin n, eF j) +
        ∑ j : Fin n, ((b : ℤ) • eF j - ((b / (k j - 1) : ℕ) : ℤ) • eY -
          ((b : ℤ) - ((b / (k j - 1) : ℕ) : ℤ)) • eX))) v = 0
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    Nat.cast_add, Nat.cast_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The additive order of the shared-edge divisor `δ_{x,y}` in `(hingeGraph k).criticalGroup` is
`b + ∑ i, b / (k i - 1)`, where `b = lcm_i (k i - 1)`. -/
theorem addOrderOf_hingeDeltaDiv {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i : Fin n, 3 ≤ k i) :
    let b := Finset.univ.lcm (fun i ↦ k i - 1)
    addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeDeltaDiv k)) =
      b + ∑ i : Fin n, b / (k i - 1) := by
  dsimp only []
  set b : ℕ := Finset.univ.lcm (fun i ↦ k i - 1)
  set M : ℕ := b + ∑ i : Fin n, b / (k i - 1)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hb : b = 1 := by simp [b]
    have hM : M = 1 := by simp [M, hb]
    have hzero : (hingeGraph_connected k).toCriticalGroup (hingeDeltaDiv k) = 0 := by
      apply (hingeCriticalGroupEquiv k hk).injective
      rw [map_zero, hingeCriticalGroupEquiv_hingeDeltaDiv]
      exact Subsingleton.elim _ _
    rw [hzero, hM, addOrderOf_zero]
  · have hd_pos : ∀ j : Fin n, 0 < k j - 1 := fun j ↦ by have := hk j; omega
    have hb_pos : 0 < b :=
      Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun j _ ↦ (hd_pos j).ne')
    have hM_pos : 0 < M := Nat.add_pos_left hb_pos _
    set m := addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeDeltaDiv k))
    have hfire := chipFire_hingeDelta_diffDeltaFiringVec hk
    dsimp only [] at hfire
    rw [SimpleGraph.chipFire_def, sub_eq_zero] at hfire
    have hm_dvd_M : m ∣ M := by
      rw [(hingeGraph_connected k).dvd_iff_nsmul_divisorEquiv_zero,
        (hingeGraph k).divisorEquiv_zero_iff_mem_range_lapMatrix, coe_hingeDeltaDiv]
      exact ⟨diffDeltaFiringVec k, hfire.symm⟩
    obtain ⟨q, hMq⟩ := hm_dvd_M
    have hm_zero : (hingeGraph k).DivisorEquiv ((m : ℤ) • (hingeDeltaDiv k).1) 0 :=
      ((hingeGraph_connected k).dvd_iff_nsmul_divisorEquiv_zero (hingeDeltaDiv k)).mp dvd_rfl
    rw [(hingeGraph k).divisorEquiv_zero_iff_mem_range_lapMatrix, coe_hingeDeltaDiv] at hm_zero
    obtain ⟨r, hr⟩ := hm_zero
    rw [mulVecLin_apply] at hr
    have hker : (hingeGraph k).lapMatrix ℤ *ᵥ ((q : ℤ) • r - diffDeltaFiringVec k) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hr, ← hfire, smul_smul]
      rw [show (q : ℤ) * (m : ℤ) = (M : ℤ) by rw [mul_comm]; exact_mod_cast hMq.symm, sub_self]
    obtain ⟨c, hc⟩ := ((hingeGraph_connected k).lapMatrix_mulVec_eq_zero_iff).mp hker
    have hgcd_vec : Finset.univ.gcd (fun v ↦ (diffDeltaFiringVec k v).natAbs) = 1 := by
      apply Nat.dvd_one.mp
      rw [← gcd_lcm_div_eq_one hn hd_pos]
      refine Finset.dvd_gcd fun j _ ↦ ?_
      let vj : HingeVertex k := cycleInternal j ⟨k j - 3, by have := hk j; omega⟩
      have hvj : (diffDeltaFiringVec k vj).natAbs = b / (k j - 1) := by
        rw [diffDeltaFiringVec_lastInternal hk j, Int.natAbs_natCast]
      rw [← hvj]; exact Finset.gcd_dvd (Finset.mem_univ vj)
    have hgcd_shift : Finset.univ.gcd (fun v ↦ (diffDeltaFiringVec k v + c).natAbs) = 1 :=
      gcd_shift_const_eq_one_of_zero_entry (diffDeltaFiringVec_hingeY k) hgcd_vec c
    have hq_dvd_one : q ∣ 1 := by
      rw [← hgcd_shift]
      refine Finset.dvd_gcd fun v _ ↦ ?_
      have hv := congrFun hc v
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hv
      rw [show diffDeltaFiringVec k v + c = (q : ℤ) * r v by linarith,
        Int.natAbs_mul, Int.natAbs_natCast]
      exact dvd_mul_right q _
    rw [Nat.dvd_one.mp hq_dvd_one, mul_one] at hMq
    exact hMq.symm

/-- Concrete witness on `H_{2,3,4}` (`k = ![3, 4, 5]`): the shared-edge divisor `δ_{x,y}` has
additive order `12 + 6 + 4 + 3 = 25`. -/
theorem addOrderOf_hingeDeltaDiv_H234 :
    addOrderOf ((hingeGraph_connected ![3, 4, 5]).toCriticalGroup (hingeDeltaDiv ![3, 4, 5])) =
      25 := by
  have hk : ∀ i : Fin 3, 3 ≤ (![3, 4, 5] : Fin 3 → ℕ) i := by decide
  rw [addOrderOf_hingeDeltaDiv hk]; decide

/-! ### 3. Divisibility of Critical Group Order and Exact Order of `ε_{x,y,i}` -/

/-- If `k i - 1` divides `k j - 1` for some distinct cycle index `j ≠ i`, then `k i - 1` divides
the order of `(hingeGraph k).criticalGroup`. -/
theorem dvd_natCard_criticalGroup_of_exists_dvd {n : ℕ} {k : Fin n → ℕ}
    (hk : ∀ j : Fin n, 3 ≤ k j) (i : Fin n) (h : ∃ j ≠ i, (k i - 1) ∣ (k j - 1)) :
    (k i - 1) ∣ Nat.card (hingeGraph k).criticalGroup := by
  rw [natCard_criticalGroup_hingeGraph hk]
  refine dvd_add (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) (Finset.dvd_sum fun l _ ↦ ?_)
  by_cases hli : l = i
  · subst hli; obtain ⟨j, hji, hdiv⟩ := h
    exact hdiv.trans (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩))
  · exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨Ne.symm hli, Finset.mem_univ i⟩)

private lemma gcd_erase_lcm_mul_order_delta_eq {n : ℕ} {k : Fin n → ℕ}
    (hk : ∀ j : Fin n, 3 ≤ k j) (i : Fin n) :
    let d : Fin n → ℕ := fun j ↦ k j - 1
    let b := Finset.univ.lcm d
    let bi := (Finset.univ.erase i).lcm d
    Nat.gcd bi (d i) * (b + ∑ j : Fin n, b / d j) =
      bi * (d i + 1) + d i * ∑ j ∈ Finset.univ.erase i, bi / d j := by
  dsimp only []
  set d : Fin n → ℕ := fun j ↦ k j - 1
  set b : ℕ := Finset.univ.lcm d
  set bi : ℕ := (Finset.univ.erase i).lcm d
  set gi : ℕ := Nat.gcd bi (d i)
  have hd_pos : ∀ j : Fin n, 0 < d j := fun j ↦ by dsimp only [d]; have := hk j; omega
  have hb_lcm : b = Nat.lcm bi (d i) := by
    rw [Nat.lcm_comm]; change Finset.univ.lcm d = GCDMonoid.lcm (d i) bi
    rw [← Finset.lcm_insert, Finset.insert_erase (Finset.mem_univ i)]
  have hgi_mul_b : gi * b = bi * d i := by rw [hb_lcm]; exact Nat.gcd_mul_lcm bi (d i)
  have hterm_i : gi * (b / d i) = bi := Nat.eq_of_mul_eq_mul_right (hd_pos i) <| by
    calc (gi * (b / d i)) * d i = gi * ((b / d i) * d i) := by ring
      _ = gi * b := by rw [Nat.div_mul_cancel (Finset.dvd_lcm (Finset.mem_univ i))]
      _ = bi * d i := hgi_mul_b
  have hterm_ne : ∀ j ∈ Finset.univ.erase i, gi * (b / d j) = d i * (bi / d j) := fun j hj ↦
    Nat.eq_of_mul_eq_mul_right (hd_pos j) <| by
      calc (gi * (b / d j)) * d j = gi * ((b / d j) * d j) := by ring
        _ = gi * b := by rw [Nat.div_mul_cancel (Finset.dvd_lcm (Finset.mem_univ j))]
        _ = bi * d i := hgi_mul_b
        _ = ((bi / d j) * d j) * d i := by rw [Nat.div_mul_cancel (Finset.dvd_lcm hj)]
        _ = (d i * (bi / d j)) * d j := by ring
  rw [Nat.mul_add, Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hgi_mul_b,
    hterm_i, Finset.sum_congr rfl hterm_ne, ← Finset.mul_sum]
  ring

/-- Unconditional exact formula for the additive order of the cycle-adjacent divisor `ε_{x,y,i}`:
`|ε_{x,y,i}| = gcd(lcm_{j ≠ i}(k_j - 1), k_i - 1) * |δ_{x,y}|`. -/
theorem addOrderOf_hingeEpsilonDiv_eq_gcd_mul {n : ℕ} {k : Fin n → ℕ}
    (hk : ∀ j : Fin n, 3 ≤ k j) (i : Fin n) :
    addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeEpsilonDiv k i (hk i))) =
      Nat.gcd ((Finset.univ.erase i).lcm (fun j ↦ k j - 1)) (k i - 1) *
        addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeDeltaDiv k)) := by
  set d : Fin n → ℕ := fun j ↦ k j - 1
  set b : ℕ := Finset.univ.lcm d
  set bi : ℕ := (Finset.univ.erase i).lcm d
  set gi : ℕ := Nat.gcd bi (d i)
  set ordDelta : ℕ := b + ∑ j : Fin n, b / d j
  rw [addOrderOf_hingeDeltaDiv hk]
  change addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeEpsilonDiv k i (hk i))) =
    gi * ordDelta
  rw [← AddEquiv.addOrderOf_eq (hingeCriticalGroupEquiv k hk),
    hingeCriticalGroupEquiv_hingeEpsilonDiv]
  set q : Matrix.intCokernel (hingeCoreMatrix k) := Submodule.Quotient.mk (-Pi.single i 1)
  have hcast_d : ∀ j : Fin n, (k j - 1 : ℤ) = (d j : ℤ) := fun j ↦ by
    dsimp only [d]; have := hk j; omega
  have hd_pos : ∀ j : Fin n, 0 < d j := fun j ↦ by dsimp only [d]; have := hk j; omega
  have hN_eq : gi * ordDelta = bi * (d i + 1) + d i * ∑ j ∈ Finset.univ.erase i, bi / d j :=
    gcd_erase_lcm_mul_order_delta_eq hk i
  have hnsmul_zero : ∀ m : ℕ, m • q = 0 ↔ (gi * ordDelta) ∣ m := by
    intro m
    rw [show m • q = Submodule.Quotient.mk ((m : ℤ) • (-Pi.single i (1 : ℤ))) from rfl,
      Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨p, hp⟩
      rw [mulVecLin_apply] at hp
      set S : ℤ := ∑ l : Fin n, p l
      have hpj : ∀ j : Fin n, (d j : ℤ) * p j + S = if j = i then -(m : ℤ) else 0 := fun j ↦ by
        have hj := congrFun hp j
        rw [hingeCoreMatrix_def, add_mulVec, Pi.add_apply, mulVec_diagonal] at hj
        simp only [mulVec, dotProduct, Matrix.of_apply, one_mul, hcast_d, Pi.smul_apply,
          Pi.neg_apply, Pi.single_apply, smul_eq_mul] at hj
        dsimp only [S]; split_ifs at hj ⊢ <;> linarith
      have hbi_dvd_S : (bi : ℤ) ∣ S := by
        rw [Int.ofNat_dvd_left]
        refine Finset.lcm_dvd fun j hj ↦ ?_
        have h0 := hpj j; simp only [(Finset.mem_erase.mp hj).1, ↓reduceIte] at h0
        exact Int.ofNat_dvd_left.mp ⟨-p j, by linarith⟩
      obtain ⟨t, ht⟩ := hbi_dvd_S
      have hp_ne : ∀ j ∈ Finset.univ.erase i, p j = -t * ((bi / d j : ℕ) : ℤ) := fun j hj ↦ by
        have h0 := hpj j; simp only [(Finset.mem_erase.mp hj).1, ↓reduceIte] at h0
        have hbi_eq : (bi : ℤ) = (d j : ℤ) * ((bi / d j : ℕ) : ℤ) := by
          exact_mod_cast (Nat.mul_div_cancel' (Finset.dvd_lcm hj)).symm
        refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr (hd_pos j).ne') ?_
        calc (d j : ℤ) * p j = -S := by linarith
          _ = -((bi : ℤ) * t) := by rw [ht]
          _ = (d j : ℤ) * (-t * ((bi / d j : ℕ) : ℤ)) := by rw [hbi_eq]; ring
      have hS_split : S = p i + ∑ j ∈ Finset.univ.erase i, p j := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hpi_eq := hpj i; simp only [↓reduceIte] at hpi_eq
      refine Int.ofNat_dvd.mp ⟨-t, ?_⟩
      rw [hN_eq]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_sum]
      have hsum_ne : ∑ j ∈ Finset.univ.erase i, p j =
          -t * ∑ j ∈ Finset.univ.erase i, ((bi / d j : ℕ) : ℤ) := by
        rw [Finset.sum_congr rfl hp_ne, ← Finset.mul_sum]
      have hdi_S : (d i : ℤ) * ((bi : ℤ) * t) = (d i : ℤ) * p i +
          (d i : ℤ) * (-t * ∑ j ∈ Finset.univ.erase i, ((bi / d j : ℕ) : ℤ)) := by
        rw [← ht, ← hsum_ne, ← mul_add, ← hS_split]
      linear_combination hpi_eq - ht + hdi_S
    · rintro ⟨u, rfl⟩
      let p0 : Fin n → ℤ := fun j ↦
        if j = i then -((bi : ℤ) + ∑ l ∈ Finset.univ.erase i, ((bi / d l : ℕ) : ℤ))
        else ((bi / d j : ℕ) : ℤ)
      have hS0 : ∑ l : Fin n, p0 l = -(bi : ℤ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hrest : ∑ l ∈ Finset.univ.erase i, p0 l =
            ∑ l ∈ Finset.univ.erase i, ((bi / d l : ℕ) : ℤ) :=
          Finset.sum_congr rfl fun l hl ↦ by simp [p0, (Finset.mem_erase.mp hl).1]
        simp only [p0, ↓reduceIte, hrest]; ring
      have hp0_mul : hingeCoreMatrix k *ᵥ p0 =
          ((gi * ordDelta : ℕ) : ℤ) • (-Pi.single i (1 : ℤ)) := by
        ext j; rw [hingeCoreMatrix_def, add_mulVec, Pi.add_apply, mulVec_diagonal]
        simp only [mulVec, dotProduct, Matrix.of_apply, one_mul, hcast_d, hS0,
          Pi.smul_apply, Pi.neg_apply, Pi.single_apply, smul_eq_mul]
        by_cases hji : j = i
        · subst hji; simp only [p0, ↓reduceIte, hN_eq]; push_cast; ring
        · simp only [p0, hji, ↓reduceIte, mul_zero, neg_zero]
          have hmul : (d j : ℤ) * ((bi / d j : ℕ) : ℤ) = (bi : ℤ) := by
            exact_mod_cast
              Nat.mul_div_cancel' (Finset.dvd_lcm (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩))
          linarith
      refine ⟨(u : ℤ) • p0, ?_⟩
      rw [mulVecLin_apply, Matrix.mulVec_smul, hp0_mul, smul_smul]; push_cast; rw [mul_comm]
  exact Nat.dvd_antisymm
    (addOrderOf_dvd_of_nsmul_eq_zero ((hnsmul_zero (gi * ordDelta)).mpr dvd_rfl))
    ((hnsmul_zero (addOrderOf q)).mp (addOrderOf_nsmul_eq_zero q))

/-- Quotient of the additive order of `ε_{x,y,i}` by the additive order of `δ_{x,y}` in least
common multiple form. -/
theorem addOrderOf_hingeEpsilonDiv_div_hingeDeltaDiv {n : ℕ} {k : Fin n → ℕ}
    (hk : ∀ j : Fin n, 3 ≤ k j) (i : Fin n) :
    addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeEpsilonDiv k i (hk i))) /
        addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeDeltaDiv k)) =
      ((Finset.univ.erase i).lcm (fun j ↦ k j - 1) * (k i - 1)) /
        Finset.univ.lcm (fun j ↦ k j - 1) := by
  set d : Fin n → ℕ := fun j ↦ k j - 1
  set b : ℕ := Finset.univ.lcm d
  set bi : ℕ := (Finset.univ.erase i).lcm d
  have hd_pos : ∀ j : Fin n, 0 < d j := fun j ↦ by dsimp only [d]; have := hk j; omega
  have hb_pos : 0 < b :=
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun j _ ↦ (hd_pos j).ne')
  have hord_pos :
      0 < addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeDeltaDiv k)) := by
    rw [addOrderOf_hingeDeltaDiv hk]; exact Nat.add_pos_left hb_pos _
  rw [addOrderOf_hingeEpsilonDiv_eq_gcd_mul hk i, Nat.mul_div_cancel _ hord_pos]
  have hb_lcm : b = Nat.lcm bi (d i) := by
    rw [Nat.lcm_comm]; change Finset.univ.lcm d = GCDMonoid.lcm (d i) bi
    rw [← Finset.lcm_insert, Finset.insert_erase (Finset.mem_univ i)]
  have hmul : Nat.gcd bi (d i) * b = bi * d i := by rw [hb_lcm]; exact Nat.gcd_mul_lcm bi (d i)
  change Nat.gcd bi (d i) = (bi * d i) / b
  rw [← hmul, Nat.mul_div_cancel _ hb_pos]

/-- Necessary and sufficient condition for `ε_{x,y,i}` to have additive order
`(k i - 1) * |δ_{x,y}|`: `k i - 1` must divide `lcm_{j ≠ i}(k j - 1)`. -/
theorem addOrderOf_hingeEpsilonDiv_eq_mul_iff {n : ℕ} {k : Fin n → ℕ}
    (hk : ∀ j : Fin n, 3 ≤ k j) (i : Fin n) :
    addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeEpsilonDiv k i (hk i))) =
        (k i - 1) * addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeDeltaDiv k)) ↔
      (k i - 1) ∣ (Finset.univ.erase i).lcm (fun j ↦ k j - 1) := by
  have hd_pos : ∀ j : Fin n, 0 < k j - 1 := fun j ↦ by have := hk j; omega
  have hb_pos : 0 < Finset.univ.lcm (fun j ↦ k j - 1) :=
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun j _ ↦ (hd_pos j).ne')
  have hord_pos :
      0 < addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeDeltaDiv k)) := by
    rw [addOrderOf_hingeDeltaDiv hk]; exact Nat.add_pos_left hb_pos _
  rw [addOrderOf_hingeEpsilonDiv_eq_gcd_mul hk i, mul_eq_mul_right_iff,
    or_iff_left hord_pos.ne', Nat.gcd_eq_right_iff_dvd]

/-- When another base cycle has the same length `k i` or has length `t * (k i - 1) + 1` for some
`t : ℕ`, the cycle-adjacent divisor `ε_{x,y,i}` has additive order `(k i - 1) * |δ_{x,y}|`. -/
theorem addOrderOf_hingeEpsilonDiv {n : ℕ} {k : Fin n → ℕ} (hk : ∀ j : Fin n, 3 ≤ k j)
    (i : Fin n) (h : (∃ j ≠ i, k j = k i) ∨ (∃ j ≠ i, ∃ t : ℕ, k j = t * (k i - 1) + 1)) :
    addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeEpsilonDiv k i (hk i))) =
      (k i - 1) * addOrderOf ((hingeGraph_connected k).toCriticalGroup (hingeDeltaDiv k)) := by
  rw [addOrderOf_hingeEpsilonDiv_eq_mul_iff hk i]
  rcases h with ⟨j, hji, hkj⟩ | ⟨j, hji, t, hkj⟩
  · exact (show k i - 1 ∣ k j - 1 by rw [hkj]).trans
      (Finset.dvd_lcm (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩))
  · have hdvd : k i - 1 ∣ k j - 1 := ⟨t, by rw [hkj, Nat.add_sub_cancel, mul_comm]⟩
    exact hdvd.trans (Finset.dvd_lcm (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩))

end Papers.arxiv_2210_01793
