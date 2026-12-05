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

public import Mathlib.LinearAlgebra.Matrix.Echelon.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2210_01793.CoreReduction
public import Papers.arxiv_2210_01793.DivisorArithmetic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Divisor Equivalence, Augmented Laplacian Row Reduction, and Order Criteria

This module formalizes the divisor group operations, Laplacian nullspace, augmented-Laplacian
reduced row echelon linear equivalence criterion (with its equal-degree repair and unequal-degree
counterexample on `K₃`), kernel-shift divisor-order criteria, edge-toggle generator
specialization, and `q`-reducedness of the special hinge divisors for *On the critical group of
hinge graphs* (`arXiv:2210.01793v3`, Section 2) by Aren Martinian and Andrés R. Vindas-Meléndez,
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2210.01793».natCard_criticalGroup_eq_spanningTreeCount`,
  `Papers.«arxiv-2210.01793».existsUnique_isQReduced_of_criticalGroup`,
  `Papers.«arxiv-2210.01793».toCriticalGroup_add_pointwise`,
  `Papers.«arxiv-2210.01793».toCriticalGroup_zsmul_pointwise`,
  `Papers.«arxiv-2210.01793».existsUnique_isQReduced_add`,
  `Papers.«arxiv-2210.01793».isLeast_pos_divisorEquiv_zero_addOrderOf`,
  `Papers.«arxiv-2210.01793».addOrderOf_toCriticalGroup_deltaDivisor_swap`,
  `Papers.«arxiv-2210.01793».edgeToggle_index_dvd_gcd`,
  `Papers.«arxiv-2210.01793».gcd_dvd_edgeToggle_index_sq`,
  `Papers.«arxiv-2210.01793».zmultiples_deltaDivisor_eq_top_iff`.
* `Papers.«arxiv-2210.01793».ker_lapMatrix_int_eq_span_one`,
  `Papers.«arxiv-2210.01793».ker_neg_lapMatrix_int_eq_span_one`,
  `Papers.«arxiv-2210.01793».ker_lapMatrix_rat_eq_span_one`,
  `Papers.«arxiv-2210.01793».ker_neg_lapMatrix_rat_eq_span_one`,
  `Papers.«arxiv-2210.01793».chipFire_borrow_eq_chipFire_compl`.
* `Papers.«arxiv-2210.01793».augLapMatrix`, `Papers.«arxiv-2210.01793».augNegLapMatrix`,
  `Papers.«arxiv-2210.01793».IsRowReducedForm`,
  `Papers.«arxiv-2210.01793».existsUnique_isRowReducedForm_augLapMatrix_of_divisorDeg_zero`,
  `Papers.«arxiv-2210.01793».divisorEquiv_iff_augLapMatrix_rref_int_of_divisorDeg_eq`,
  `Papers.«arxiv-2210.01793».divisorEquiv_iff_augLapMatrix_rref_int_degZero`,
  `Papers.«arxiv-2210.01793».augLapMatrix_rref_int_counterexample_top_fin_three`,
  `Papers.«arxiv-2210.01793».augLapMatrix_rref_int_witness_top_fin_three`.
* `Papers.«arxiv-2210.01793».addOrderOf_toCriticalGroup_eq_of_chipFire_gcd_shift`,
  `Papers.«arxiv-2210.01793».addOrderOf_toCriticalGroup_eq_of_zero_entry_gcd`,
  `Papers.«arxiv-2210.01793».addOrderOf_toCriticalGroup_eq_of_sub_natAbs_eq_one`,
  `Papers.«arxiv-2210.01793».addOrderOf_toCriticalGroup_eq_of_augLapMatrix_rref`.
* `Papers.«arxiv-2210.01793».hingeDeltaDiv_index_dvd_gcd`,
  `Papers.«arxiv-2210.01793».gcd_dvd_hingeDeltaDiv_index_sq`,
  `Papers.«arxiv-2210.01793».hingeDeltaDiv_generates_iff`,
  `Papers.«arxiv-2210.01793».isQReduced_single_sub_single_of_edgeDisjoint_walks`,
  `Papers.«arxiv-2210.01793».isQReduced_hingeDelta`,
  `Papers.«arxiv-2210.01793».isQReduced_hingeEpsilon`,
  `Papers.«arxiv-2210.01793».isQReduced_hingeEta`,
  `Papers.«arxiv-2210.01793».isQReduced_hingeEtaAdj`.

## Source correspondence

* Definitions 2.1–2.3, 2.5 (`arxiv.tex:214-232`, `arxiv.tex:239-242`, `arxiv.tex:251-258`).
* Theorem 2.4 (`\label{thm:trees}`, `arxiv.tex:245-247`).
* Proposition 2.7 (`\label{thm:obs1}`, `arxiv.tex:307-309`), Theorem 2.8 (`\label{thm:kernel}`,
  `arxiv.tex:314-317`), Proposition 2.9 (`\label{thm:obs2a}`, `arxiv.tex:323-327`), and
  Proposition 2.10 (`\label{thm:obs2b}`, `arxiv.tex:337-340`).

## Formalization notes

* Proposition 2.9 (`\label{thm:obs2a}`, `arxiv.tex:323-327` in `arXiv:2210.01793v3`) omits the
  hypothesis `divisorDeg a = divisorDeg b`: on `K₃` (`⊤ : SimpleGraph (Fin 3)`), `a = ![1, 0, 0]`
  and `b = 0` have integer reduced row echelon form
  `![![1, 0, -1, 0], ![0, 1, -1, 0], ![0, 0, 0, 1]]` yet `¬ G.DivisorEquiv a b`
  (`augLapMatrix_rref_int_counterexample_top_fin_three`). Repaired in
  `divisorEquiv_iff_augLapMatrix_rref_int_of_divisorDeg_eq` and specialized to degree-zero
  divisors in `divisorEquiv_iff_augLapMatrix_rref_int_degZero`.
-/

public section

namespace Papers.arxiv_2210_01793

open Finset Matrix SimpleGraph

/-! ### 1. Divisor Addition, Scalar Multiplication, Order, and `q`-Reduced Closure -/

/-- On any connected finite simple graph, the order of `G.criticalGroup` equals the number of
spanning trees of `G` (Theorem 2.4 / `\label{thm:trees}`). -/
theorem natCard_criticalGroup_eq_spanningTreeCount {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    Nat.card G.criticalGroup = G.spanningTreeCount :=
  hG.natCard_criticalGroup_eq_spanningTreeCount

/-- On any connected finite simple graph `G` with distinguished vertex `q : V`, every divisor class
in `G.criticalGroup` contains a unique `q`-reduced degree-zero divisor (Definition 2.5). -/
theorem existsUnique_isQReduced_of_criticalGroup {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (q : V)
    (x : G.criticalGroup) :
    ∃! D : degZeroDivisors V, G.IsQReduced q D.1 ∧ hG.toCriticalGroup D = x :=
  hG.existsUnique_isQReduced_of_criticalGroup q x

/-- Pointwise addition of degree-zero divisors maps to addition in `G.criticalGroup`. -/
theorem toCriticalGroup_add_pointwise {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (D₁ D₂ : degZeroDivisors V) :
    hG.toCriticalGroup (D₁ + D₂) = hG.toCriticalGroup D₁ + hG.toCriticalGroup D₂ ∧
      ∀ v : V, (D₁ + D₂).1 v = D₁.1 v + D₂.1 v :=
  ⟨map_add hG.toCriticalGroup D₁ D₂, fun _ ↦ rfl⟩

/-- Pointwise integer scalar multiplication of degree-zero divisors maps to scalar multiplication
in `G.criticalGroup`. -/
theorem toCriticalGroup_zsmul_pointwise {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (c : ℤ) (D : degZeroDivisors V) :
    hG.toCriticalGroup (c • D) = c • hG.toCriticalGroup D ∧
      ∀ v : V, (c • D).1 v = c * D.1 v :=
  ⟨map_zsmul hG.toCriticalGroup c D, fun _ ↦ rfl⟩

/-- On any connected finite simple graph, the pointwise sum of two degree-zero divisors is
linearly equivalent to a unique `q`-reduced degree-zero divisor representing their sum in
`G.criticalGroup`. -/
theorem existsUnique_isQReduced_add {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (q : V)
    (D₁ D₂ : degZeroDivisors V) :
    ∃! D : degZeroDivisors V,
      G.IsQReduced q D.1 ∧ G.DivisorEquiv (D₁ + D₂).1 D.1 ∧
        hG.toCriticalGroup D = hG.toCriticalGroup D₁ + hG.toCriticalGroup D₂ := by
  obtain ⟨D, ⟨hred, hcls⟩, huniq⟩ :=
    hG.existsUnique_isQReduced_of_criticalGroup q (hG.toCriticalGroup (D₁ + D₂))
  refine ⟨D, ⟨hred, (hG.toCriticalGroup_eq_iff (D₁ + D₂) D).mp hcls.symm,
    hcls.trans (map_add hG.toCriticalGroup D₁ D₂)⟩, fun D' ⟨hred', _, hcls'⟩ ↦
      huniq D' ⟨hred', hcls'.trans (map_add hG.toCriticalGroup D₁ D₂).symm⟩⟩

/-- On a connected finite simple graph, the additive order of `hG.toCriticalGroup D` in
`G.criticalGroup` is the smallest positive integer `z` with `(z : ℤ) • D` linearly equivalent to
`0`. -/
theorem isLeast_pos_divisorEquiv_zero_addOrderOf {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (D : degZeroDivisors V) :
    IsLeast {z : ℕ | 0 < z ∧ G.DivisorEquiv ((z : ℤ) • D.1) 0}
      (addOrderOf (hG.toCriticalGroup D)) := by
  have : Finite G.criticalGroup := G.finite_criticalGroup
  refine ⟨⟨addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite _),
    (hG.dvd_iff_nsmul_divisorEquiv_zero D).mp dvd_rfl⟩, fun z ⟨hz_pos, hz_eq⟩ ↦
      Nat.le_of_dvd hz_pos ((hG.dvd_iff_nsmul_divisorEquiv_zero D).mpr hz_eq)⟩

/-- Reversing which endpoint of an elementary difference divisor carries `+1` and which carries
`-1` negates its class in `G.criticalGroup` and preserves its additive order. -/
theorem addOrderOf_toCriticalGroup_deltaDivisor_swap {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (x y : V) :
    addOrderOf (hG.toCriticalGroup (deltaDivisor y x)) =
      addOrderOf (hG.toCriticalGroup (deltaDivisor x y)) := by
  rw [deltaDivisor_swap, map_neg, addOrderOf_neg]

/-- On any connected finite simple graph `G`, the subgroup index of `deltaDivisor x y` in
`G.criticalGroup` divides `gcd(|K(G)|, |K(G')|)` where `G' = G.edgeToggle x y`. -/
theorem edgeToggle_index_dvd_gcd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (x y : V) :
    (AddSubgroup.zmultiples (hG.toCriticalGroup (deltaDivisor x y))).index ∣
      Nat.gcd (Nat.card G.criticalGroup) (Nat.card (G.edgeToggle x y).criticalGroup) :=
  hG.edgeToggle_index_dvd_gcd x y

/-- On any connected finite simple graph `G`, `gcd(|K(G)|, |K(G')|)` divides the squared subgroup
index of `deltaDivisor x y` in `G.criticalGroup`. -/
theorem gcd_dvd_edgeToggle_index_sq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (x y : V) :
    Nat.gcd (Nat.card G.criticalGroup) (Nat.card (G.edgeToggle x y).criticalGroup) ∣
      (AddSubgroup.zmultiples (hG.toCriticalGroup (deltaDivisor x y))).index ^ 2 :=
  hG.gcd_dvd_edgeToggle_index_sq x y

/-- On any connected finite simple graph `G`, `deltaDivisor x y` generates `G.criticalGroup` if and
only if `gcd(|K(G)|, |K(G')|) = 1`. -/
theorem zmultiples_deltaDivisor_eq_top_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (x y : V) :
    AddSubgroup.zmultiples (hG.toCriticalGroup (deltaDivisor x y)) = ⊤ ↔
      Nat.gcd (Nat.card G.criticalGroup) (Nat.card (G.edgeToggle x y).criticalGroup) = 1 :=
  hG.zmultiples_deltaDivisor_eq_top_iff x y

/-! ### 2. Laplacian Kernel and Borrowing-Equals-Complement-Firing -/

/-- On a connected finite simple graph, the integer kernel of `G.lapMatrix ℤ` is the `ℤ`-span of
the all-ones vector. -/
theorem ker_lapMatrix_int_eq_span_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    LinearMap.ker (G.lapMatrix ℤ).mulVecLin = Submodule.span ℤ {fun _ : V ↦ (1 : ℤ)} := by
  ext w
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hG.lapMatrix_mulVec_eq_zero_iff,
    Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, by ext v; simp [hc]⟩, fun ⟨c, hc⟩ ↦ ⟨c, by ext v; simp [← hc]⟩⟩

/-- On a connected finite simple graph, the integer kernel of `-(G.lapMatrix ℤ)` (`A - M`) is the
`ℤ`-span of the all-ones vector. -/
theorem ker_neg_lapMatrix_int_eq_span_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    LinearMap.ker (-(G.lapMatrix ℤ)).mulVecLin = Submodule.span ℤ {fun _ : V ↦ (1 : ℤ)} := by
  rw [← ker_lapMatrix_int_eq_span_one hG]; ext w; simp

/-- On a connected finite simple graph, the rational kernel of `G.lapMatrix ℚ` is the `ℚ`-span of
the all-ones vector. -/
theorem ker_lapMatrix_rat_eq_span_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    LinearMap.ker (G.lapMatrix ℚ).mulVecLin = Submodule.span ℚ {fun _ : V ↦ (1 : ℚ)} := by
  ext w
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
  refine ⟨fun hw ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · let d : ℕ := ∏ v : V, (w v).den
    have hd_ne : (d : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.prod_pos fun v _ ↦ Rat.den_pos (w v)).ne'
    let qv : V → ℕ := fun v ↦ d / (w v).den
    let z : V → ℤ := fun v ↦ (w v).num * (qv v : ℤ)
    have hz_cast : ∀ v : V, (z v : ℚ) = (d : ℚ) * w v := fun v ↦ by
      have hdvd : (w v).den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ v)
      have hmul : ((w v).den : ℚ) * (qv v : ℚ) = (d : ℚ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      calc
        (z v : ℚ) = ((w v).num : ℚ) * (qv v : ℚ) := by push_cast [z]; rfl
        _ = (w v * ((w v).den : ℚ)) * (qv v : ℚ) := by rw [Rat.mul_den_eq_num]
        _ = (d : ℚ) * w v := by linear_combination w v * hmul
    have hLz : G.lapMatrix ℤ *ᵥ z = 0 := by
      ext u
      refine (Int.cast_eq_zero (α := ℚ)).mp ?_
      calc
        ((G.lapMatrix ℤ *ᵥ z) u : ℚ) = (G.lapMatrix ℚ *ᵥ fun v ↦ (z v : ℚ)) u := by
          simp [SimpleGraph.lapMatrix_mulVec_apply]
        _ = (G.lapMatrix ℚ *ᵥ ((d : ℚ) • w)) u := by congr 2; ext v; exact hz_cast v
        _ = (d : ℚ) * (G.lapMatrix ℚ *ᵥ w) u := by rw [Matrix.mulVec_smul]; rfl
        _ = 0 := by rw [hw]; simp
    obtain ⟨c, hc⟩ := hG.lapMatrix_mulVec_eq_zero_iff.mp hLz
    refine ⟨(c : ℚ) / (d : ℚ), ?_⟩
    ext v
    have hzv : (d : ℚ) * w v = (c : ℚ) := by rw [← hz_cast v, hc]
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    exact (div_eq_iff hd_ne).mpr (mul_comm (w v) (d : ℚ) ▸ hzv.symm)
  · rw [← hq, show (fun _ : V ↦ (1 : ℚ)) = (1 : V → ℚ) from rfl, Matrix.mulVec_smul,
      G.lapMatrix_mulVec_one_eq_zero ℚ, smul_zero]

/-- On a connected finite simple graph, the rational kernel of `-(G.lapMatrix ℚ)` (`A - M`) is the
`ℚ`-span of the all-ones vector. -/
theorem ker_neg_lapMatrix_rat_eq_span_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    LinearMap.ker (-(G.lapMatrix ℚ)).mulVecLin = Submodule.span ℚ {fun _ : V ↦ (1 : ℚ)} := by
  rw [← ker_lapMatrix_rat_eq_span_one hG]; ext w; simp

/-- Borrowing once at vertex `i` produces the same divisor as firing every vertex other than `i`
once (`1 - Pi.single i 1`). -/
theorem chipFire_borrow_eq_chipFire_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : V → ℤ) (i : V) :
    G.chipFire D (-Pi.single i 1) = G.chipFire D ((fun _ : V ↦ (1 : ℤ)) - Pi.single i 1) := by
  have hshift : (fun _ : V ↦ (1 : ℤ)) - Pi.single i 1 = (-Pi.single i 1) + fun _ ↦ 1 := by
    ext v; simp [sub_eq_add_neg, add_comm]
  rw [hshift, G.chipFire_add_const]

/-! ### 3. Augmented Laplacian RREF Linear Equivalence Criterion and `K₃` Counterexample -/

/-- The rational `m × (m + 1)` augmented Laplacian matrix `[G.lapMatrix ℚ | d]` obtained by
appending the divisor vector `d` as the final column. -/
def augLapMatrix {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (d : Fin m → ℤ) :
    Matrix (Fin m) (Fin (m + 1)) ℚ :=
  Matrix.of fun i j ↦ Fin.lastCases (d i : ℚ) (fun k : Fin m ↦ G.lapMatrix ℚ i k) j

/-- Definitional equation for `augLapMatrix`. -/
theorem augLapMatrix_def {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (d : Fin m → ℤ) :
    augLapMatrix G d =
      Matrix.of fun i j ↦ Fin.lastCases (d i : ℚ) (fun k : Fin m ↦ G.lapMatrix ℚ i k) j := by rfl

/-- Evaluation of `augLapMatrix` on a Laplacian column `k.castSucc`. -/
@[simp]
theorem augLapMatrix_apply_castSucc {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (d : Fin m → ℤ) (i k : Fin m) :
    augLapMatrix G d i k.castSucc = G.lapMatrix ℚ i k := by simp [augLapMatrix_def]

/-- Evaluation of `augLapMatrix` on the final augmented divisor column `Fin.last m`. -/
@[simp]
theorem augLapMatrix_apply_last {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (d : Fin m → ℤ) (i : Fin m) :
    augLapMatrix G d i (Fin.last m) = (d i : ℚ) := by simp [augLapMatrix_def]

/-- The rational `m × (m + 1)` augmented negated-Laplacian matrix `[-G.lapMatrix ℚ | d]` matching
the `A - M` sign convention. -/
def augNegLapMatrix {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (d : Fin m → ℤ) :
    Matrix (Fin m) (Fin (m + 1)) ℚ :=
  Matrix.of fun i j ↦ Fin.lastCases (d i : ℚ) (fun k : Fin m ↦ -G.lapMatrix ℚ i k) j

/-- Definitional equation for `augNegLapMatrix`. -/
theorem augNegLapMatrix_def {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (d : Fin m → ℤ) :
    augNegLapMatrix G d =
      Matrix.of fun i j ↦ Fin.lastCases (d i : ℚ) (fun k : Fin m ↦ -G.lapMatrix ℚ i k) j := by rfl

/-- Evaluation of `augNegLapMatrix` on a Laplacian column `k.castSucc`. -/
@[simp]
theorem augNegLapMatrix_apply_castSucc {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (d : Fin m → ℤ) (i k : Fin m) :
    augNegLapMatrix G d i k.castSucc = -G.lapMatrix ℚ i k := by simp [augNegLapMatrix_def]

/-- Evaluation of `augNegLapMatrix` on the final augmented divisor column `Fin.last m`. -/
@[simp]
theorem augNegLapMatrix_apply_last {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (d : Fin m → ℤ) (i : Fin m) :
    augNegLapMatrix G d i (Fin.last m) = (d i : ℚ) := by simp [augNegLapMatrix_def]

/-- `R` is a reduced row echelon form of `A` if `R` is row-equivalent to `A` via left
multiplication by an invertible rational matrix and `R` satisfies `Matrix.IsReducedRowEchelon`. -/
def IsRowReducedForm {m n : ℕ} (A R : Matrix (Fin m) (Fin n) ℚ) : Prop :=
  (∃ P : Matrix.GeneralLinearGroup (Fin m) ℚ, P.1 * A = R) ∧ R.IsReducedRowEchelon

/-- Definitional equation for `IsRowReducedForm`. -/
theorem isRowReducedForm_def {m n : ℕ} (A R : Matrix (Fin m) (Fin n) ℚ) :
    IsRowReducedForm A R =
      ((∃ P : Matrix.GeneralLinearGroup (Fin m) ℚ, P.1 * A = R) ∧ R.IsReducedRowEchelon) := by rfl

/-- Characterization of `IsRowReducedForm`. -/
theorem isRowReducedForm_iff {m n : ℕ} (A R : Matrix (Fin m) (Fin n) ℚ) :
    IsRowReducedForm A R ↔
      (∃ P : Matrix.GeneralLinearGroup (Fin m) ℚ, P.1 * A = R) ∧ R.IsReducedRowEchelon := by rfl

private lemma isRowReducedForm_neg_iff {m n : ℕ} (A R : Matrix (Fin m) (Fin n) ℚ) :
    IsRowReducedForm (-A) R ↔ IsRowReducedForm A R := by
  simp only [isRowReducedForm_iff, and_congr_left_iff]
  exact fun _ ↦ ⟨fun ⟨P, hP⟩ ↦ ⟨-P, by simpa using hP⟩, fun ⟨P, hP⟩ ↦ ⟨-P, by simpa using hP⟩⟩

private lemma augNegLapMatrix_eq_neg_augLapMatrix_neg {m : ℕ} (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] (d : Fin m → ℤ) :
    augNegLapMatrix G d = -augLapMatrix G (-d) := by
  ext i j; refine Fin.lastCases (by simp) (fun _ ↦ by simp) j

private noncomputable def reducedLapRat {m : ℕ} (G : SimpleGraph (Fin (m + 1)))
    [DecidableRel G.Adj] : Matrix (Fin m) (Fin m) ℚ :=
  (G.lapMatrix ℚ).submatrix Fin.castSucc Fin.castSucc

private lemma isUnit_det_reducedLapRat {m : ℕ} {G : SimpleGraph (Fin (m + 1))}
    [DecidableRel G.Adj] (hG : G.Connected) :
    IsUnit (reducedLapRat G).det := by
  let e : Fin m ≃ {u : Fin (m + 1) // u ≠ Fin.last m} :=
    { toFun := fun i ↦ ⟨i.castSucc, Fin.castSucc_ne_last i⟩
      invFun := fun u ↦ u.1.castPred u.2
      left_inv := fun _ ↦ Fin.castPred_castSucc
      right_inv := fun u ↦ Subtype.ext (Fin.castSucc_castPred u.1 u.2) }
  have hsub : reducedLapRat G =
      ((G.lapMatrix ℚ).submatrix
        (Subtype.val : {u : Fin (m + 1) // u ≠ Fin.last m} → Fin (m + 1))
        Subtype.val).submatrix e e := rfl
  rw [isUnit_iff_ne_zero, hsub, Matrix.det_submatrix_equiv_self,
    ← Matrix.adjugate_apply_self_eq_det_submatrix_ne (G.lapMatrix ℚ) (Fin.last m),
    G.adjugate_lapMatrix_eq_spanningTreeCount (Fin.last m) (Fin.last m)]
  exact Nat.cast_ne_zero.mpr hG.spanningTreeCount_pos.ne'

private noncomputable def augLapRREF {m : ℕ} (G : SimpleGraph (Fin (m + 1))) [DecidableRel G.Adj]
    (d : Fin (m + 1) → ℤ) : Matrix (Fin (m + 1)) (Fin (m + 2)) ℚ :=
  let r₀ : Fin m → ℚ := (reducedLapRat G)⁻¹ *ᵥ fun u : Fin m ↦ (d u.castSucc : ℚ)
  Matrix.of fun row col ↦
    Fin.lastCases 0
      (fun i : Fin m ↦
        Fin.lastCases (r₀ i)
          (fun k : Fin (m + 1) ↦
            Fin.lastCases (-1 : ℚ) (fun j : Fin m ↦ if i = j then 1 else 0) k) col) row

@[simp]
private lemma augLapRREF_last_row {m : ℕ} (G : SimpleGraph (Fin (m + 1))) [DecidableRel G.Adj]
    (d : Fin (m + 1) → ℤ) (col : Fin (m + 2)) :
    augLapRREF G d (Fin.last m) col = 0 := by simp [augLapRREF]

@[simp]
private lemma augLapRREF_castSucc_castSucc_castSucc {m : ℕ} (G : SimpleGraph (Fin (m + 1)))
    [DecidableRel G.Adj] (d : Fin (m + 1) → ℤ) (i j : Fin m) :
    augLapRREF G d i.castSucc j.castSucc.castSucc = if i = j then 1 else 0 := by simp [augLapRREF]

@[simp]
private lemma augLapRREF_castSucc_last_castSucc {m : ℕ} (G : SimpleGraph (Fin (m + 1)))
    [DecidableRel G.Adj] (d : Fin (m + 1) → ℤ) (i : Fin m) :
    augLapRREF G d i.castSucc (Fin.last m).castSucc = -1 := by simp [augLapRREF]

@[simp]
private lemma augLapRREF_castSucc_last {m : ℕ} (G : SimpleGraph (Fin (m + 1)))
    [DecidableRel G.Adj] (d : Fin (m + 1) → ℤ) (i : Fin m) :
    augLapRREF G d i.castSucc (Fin.last (m + 1)) =
      ((reducedLapRat G)⁻¹ *ᵥ fun u : Fin m ↦ (d u.castSucc : ℚ)) i := by simp [augLapRREF]

private lemma augLapRREF_eq_zero_of_lt_pivot {m : ℕ} (G : SimpleGraph (Fin (m + 1)))
    [DecidableRel G.Adj] (d : Fin (m + 1) → ℤ) (i : Fin m) {c : Fin (m + 2)}
    (hc : c < i.castSucc.castSucc) :
    augLapRREF G d i.castSucc c = 0 := by
  let j : Fin m := ⟨c.val, lt_trans hc i.isLt⟩
  have hcj : c = j.castSucc.castSucc := Fin.ext rfl
  have hij : i ≠ j := fun h ↦ (ne_of_lt (show c.val < i.val from hc)) (congrArg Fin.val h).symm
  rw [hcj, augLapRREF_castSucc_castSucc_castSucc, ite_eq_right_iff.mpr fun h ↦ absurd h hij]

private lemma isLeadingEntry_augLapRREF_iff {m : ℕ} (G : SimpleGraph (Fin (m + 1)))
    [DecidableRel G.Adj] (d : Fin (m + 1) → ℤ) (i : Fin m) (c : Fin (m + 2)) :
    (augLapRREF G d).IsLeadingEntry i.castSucc c ↔ c = i.castSucc.castSucc := by
  have hlead : (augLapRREF G d).IsLeadingEntry i.castSucc i.castSucc.castSucc :=
    ⟨fun _ hj ↦ augLapRREF_eq_zero_of_lt_pivot G d i hj, by simp⟩
  exact ⟨fun hc ↦ hc.unique hlead, fun h ↦ h ▸ hlead⟩

private lemma isReducedRowEchelon_augLapRREF {m : ℕ} (G : SimpleGraph (Fin (m + 1)))
    [DecidableRel G.Adj] (d : Fin (m + 1) → ℤ) :
    (augLapRREF G d).IsReducedRowEchelon where
  isRowEchelon := by
    intro i₁ i₂ hlt j₂ hj₁
    refine Fin.lastCases (by simp) (fun b hb ↦ ?_) i₂ hlt
    let a : Fin m := ⟨i₁.val, lt_trans hb b.isLt⟩
    have hi₁_eq : i₁ = a.castSucc := Fin.ext rfl
    have hab : a < b := show a.val < b.val from hb
    have hj₂_le : j₂ ≤ a.castSucc.castSucc := by
      by_contra hnot; push Not at hnot
      have h0 := hj₁ a.castSucc.castSucc hnot
      simp [hi₁_eq] at h0
    exact augLapRREF_eq_zero_of_lt_pivot G d b (lt_of_le_of_lt hj₂_le
      (Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_castSucc_iff.mpr hab)))
  eq_one := by
    intro row c hlead
    refine Fin.lastCases (fun h ↦ False.elim (h.row_ne_zero (funext fun col ↦ by simp)))
      (fun i hi ↦ by rw [(isLeadingEntry_augLapRREF_iff G d i c).mp hi]; simp) row hlead
  eq_zero := by
    intro i₁ i₂ c hlt hlead
    refine Fin.lastCases (fun _ h ↦ False.elim (h.row_ne_zero (funext fun col ↦ by simp)))
      (fun b hlt' hb ↦ ?_) i₂ hlt hlead
    rw [(isLeadingEntry_augLapRREF_iff G d b c).mp hb]
    let a : Fin m := ⟨i₁.val, lt_trans hlt' b.isLt⟩
    have hi₁_eq : i₁ = a.castSucc := Fin.ext rfl
    have hab : a ≠ b := ne_of_lt (show a.val < b.val from hlt')
    simp [hi₁_eq, hab]

private noncomputable def augLapRowEquivP {m : ℕ} (G : SimpleGraph (Fin (m + 1)))
    [DecidableRel G.Adj] : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
  Matrix.of fun r c ↦ Fin.lastCases 1
    (fun i : Fin m ↦ Fin.lastCases 0 (fun j : Fin m ↦ (reducedLapRat G)⁻¹ i j) c) r

private noncomputable def augLapRowEquivGL {m : ℕ} {G : SimpleGraph (Fin (m + 1))}
    [DecidableRel G.Adj] (hG : G.Connected) : Matrix.GeneralLinearGroup (Fin (m + 1)) ℚ where
  val := augLapRowEquivP G
  inv := Matrix.of fun r c ↦
    Fin.lastCases (Fin.lastCases 1 (fun j : Fin m ↦ -∑ u : Fin m, reducedLapRat G u j) c)
      (fun i : Fin m ↦ Fin.lastCases 0 (fun j : Fin m ↦ reducedLapRat G i j) c) r
  val_inv := by
    have hmul₁ := Matrix.nonsing_inv_mul (reducedLapRat G) (isUnit_det_reducedLapRat hG)
    ext r c; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun i ↦ ?_) r <;> refine Fin.lastCases ?_ (fun j ↦ ?_) c
    · simp [augLapRowEquivP]
    · rw [Matrix.one_apply_ne (Fin.castSucc_ne_last j).symm]
      simp [augLapRowEquivP]
    · simp [augLapRowEquivP]
    · simp only [augLapRowEquivP, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
        zero_mul, add_zero, Matrix.one_apply, Fin.castSucc_inj]
      exact congrFun (congrFun hmul₁ i) j
  inv_val := by
    have hmul₂ := Matrix.mul_nonsing_inv (reducedLapRat G) (isUnit_det_reducedLapRat hG)
    ext r c; rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun i ↦ ?_) r <;> refine Fin.lastCases ?_ (fun j ↦ ?_) c
    · simp [augLapRowEquivP]
    · rw [Matrix.one_apply_ne (Fin.castSucc_ne_last j).symm]
      simp only [augLapRowEquivP, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
        mul_one]
      have hsum : ∑ x : Fin m, (-∑ u : Fin m, reducedLapRat G u x) *
          (reducedLapRat G)⁻¹ x j = -1 := by
        calc
          ∑ x : Fin m, (-∑ u : Fin m, reducedLapRat G u x) * (reducedLapRat G)⁻¹ x j =
              -∑ u : Fin m, ∑ x : Fin m, reducedLapRat G u x * (reducedLapRat G)⁻¹ x j := by
            simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]; rw [Finset.sum_comm]
          _ = -∑ u : Fin m, (1 : Matrix (Fin m) (Fin m) ℚ) u j := by
            congr 1; exact Finset.sum_congr rfl fun u _ ↦ congrFun (congrFun hmul₂ u) j
          _ = -1 := by simp [Matrix.one_apply]
      linarith
    · simp [augLapRowEquivP]
    · simp only [augLapRowEquivP, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
        zero_mul, add_zero, Matrix.one_apply, Fin.castSucc_inj]
      exact congrFun (congrFun hmul₂ i) j

private lemma isRowReducedForm_augLapRREF {m : ℕ} {G : SimpleGraph (Fin (m + 1))}
    [DecidableRel G.Adj] (hG : G.Connected) {d : Fin (m + 1) → ℤ} (hdeg : divisorDeg d = 0) :
    IsRowReducedForm (augLapMatrix G d) (augLapRREF G d) := by
  refine ⟨⟨augLapRowEquivGL hG, ?_⟩, isReducedRowEchelon_augLapRREF G d⟩
  let M₀ := reducedLapRat G
  have hmul₁ : M₀⁻¹ * M₀ = 1 := Matrix.nonsing_inv_mul M₀ (isUnit_det_reducedLapRat hG)
  ext row col
  refine Fin.lastCases ?_ (fun i ↦ ?_) row
  · change (∑ x : Fin (m + 1), augLapRowEquivP G (Fin.last m) x * augLapMatrix G d x col) = _
    simp only [augLapRowEquivP, Matrix.of_apply, Fin.lastCases_last, one_mul, augLapRREF_last_row]
    refine Fin.lastCases ?_ (fun k ↦ ?_) col
    · simp only [augLapMatrix_apply_last]
      have hsum : (∑ x : Fin (m + 1), (d x : ℚ)) = (divisorDeg d : ℚ) := by simp [divisorDeg_def]
      rw [hsum, hdeg, Int.cast_zero]
    · simp only [augLapMatrix_apply_castSucc]
      have hsymm : ∀ x : Fin (m + 1), G.lapMatrix ℚ x k = G.lapMatrix ℚ k x := fun x ↦
        congrFun (congrFun (G.isSymm_lapMatrix ℚ) k) x
      simp_rw [hsymm]
      simpa [Matrix.mulVec, dotProduct] using congrFun (G.lapMatrix_mulVec_one_eq_zero ℚ) k
  · change (∑ x : Fin (m + 1), augLapRowEquivP G i.castSucc x * augLapMatrix G d x col) = _
    rw [Fin.sum_univ_castSucc]
    simp only [augLapRowEquivP, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
      zero_mul, add_zero]
    refine Fin.lastCases (by simp [Matrix.mulVec, dotProduct, reducedLapRat]) (fun k ↦ ?_) col
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp only [augLapMatrix_apply_castSucc, augLapRREF_castSucc_last_castSucc]
      have hlast_col : ∀ x : Fin m,
          G.lapMatrix ℚ x.castSucc (Fin.last m) = -∑ u : Fin m, M₀ x u := fun x ↦ by
        have hrow := congrFun (G.lapMatrix_mulVec_one_eq_zero ℚ) x.castSucc
        simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply] at hrow
        rw [Fin.sum_univ_castSucc] at hrow
        linarith [show ∑ u : Fin m, G.lapMatrix ℚ x.castSucc u.castSucc = ∑ u : Fin m, M₀ x u
          from rfl]
      calc
        ∑ x : Fin m, M₀⁻¹ i x * G.lapMatrix ℚ x.castSucc (Fin.last m) =
            -∑ u : Fin m, ∑ x : Fin m, M₀⁻¹ i x * M₀ x u := by
          simp_rw [hlast_col, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
          rw [Finset.sum_comm]
        _ = -∑ u : Fin m, (1 : Matrix (Fin m) (Fin m) ℚ) i u := by
          congr 1; exact Finset.sum_congr rfl fun u _ ↦ congrFun (congrFun hmul₁ i) u
        _ = -1 := by simp [Matrix.one_apply]
    · simp only [augLapMatrix_apply_castSucc, augLapRREF_castSucc_castSucc_castSucc]
      exact (congrFun (congrFun hmul₁ i) j).trans (by simp [Matrix.one_apply])

private lemma eq_augLapRREF_of_isRowReducedForm {m : ℕ} {G : SimpleGraph (Fin (m + 1))}
    [DecidableRel G.Adj] (hG : G.Connected) {d : Fin (m + 1) → ℤ} (hdeg : divisorDeg d = 0)
    {R' : Matrix (Fin (m + 1)) (Fin (m + 2)) ℚ} (hR' : IsRowReducedForm (augLapMatrix G d) R') :
    R' = augLapRREF G d := by
  let R := augLapRREF G d
  obtain ⟨⟨P₁, hP₁⟩, _⟩ := isRowReducedForm_augLapRREF hG hdeg
  obtain ⟨⟨P₂, hP₂⟩, hR'_rref⟩ := hR'
  let U : Matrix.GeneralLinearGroup (Fin (m + 1)) ℚ := P₂ * P₁⁻¹
  have hUR : U.1 * R = R' := by
    change (P₂.1 * (P₁⁻¹).1) * augLapRREF G d = R'
    rw [← hP₁, Matrix.mul_assoc, ← Matrix.mul_assoc (P₁⁻¹).1, Units.inv_mul, Matrix.one_mul, hP₂]
  have hUinvR' : (U⁻¹).1 * R' = R := by
    rw [← hUR, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  have hUR_apply : ∀ (r : Fin (m + 1)) (c : Fin (m + 2)),
      R' r c = ∑ j : Fin m, U.1 r j.castSucc * R j.castSucc c := fun r c ↦ by
    rw [← hUR, Matrix.mul_apply, Fin.sum_univ_castSucc]; simp [R]
  have hlast_zero : R' (Fin.last m) = 0 := by
    by_contra hne
    have hall_ne : ∀ r : Fin (m + 1), R' r ≠ 0 := fun r hr0 ↦ by
      rcases eq_or_lt_of_le (Fin.le_last r) with rfl | hlt
      · exact hne hr0
      · exact hne (hR'_rref.isRowEchelon.row_eq_zero_of_lt hlt hr0)
    choose piv hpiv using fun r ↦ Matrix.row_ne_zero_iff_exists_isLeadingEntry.mp (hall_ne r)
    have hUinv_row_zero : ∀ s : Fin (m + 1), (U⁻¹).1 (Fin.last m) s = 0 := fun s ↦ by
      have h0 : ((U⁻¹).1 * R') (Fin.last m) (piv s) = 0 := by
        rw [hUinvR']; exact augLapRREF_last_row G d (piv s)
      rw [Matrix.mul_apply, Finset.sum_eq_single s
        (fun r _ hrs ↦ by rw [hR'_rref.eq_zero_of_ne_of_isLeadingEntry hrs (hpiv s), mul_zero])
        (fun hs ↦ False.elim (hs (Finset.mem_univ s))),
        hR'_rref.eq_one (hpiv s), mul_one] at h0
      exact h0
    have hone : ((U⁻¹).1 * U.1) (Fin.last m) (Fin.last m) = 1 := by
      rw [Units.inv_mul]; simp
    rw [Matrix.mul_apply] at hone
    simp only [hUinv_row_zero, zero_mul, Finset.sum_const_zero] at hone
    exact zero_ne_one hone
  have hU_last_castSucc : ∀ j : Fin m, U.1 (Fin.last m) j.castSucc = 0 := fun j ↦ by
    have h := congrFun hlast_zero j.castSucc.castSucc
    rw [hUR_apply] at h; simpa [R] using h
  let B : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun i j ↦ R' i.castSucc j.castSucc.castSucc
  have hB_eq_U : ∀ i j : Fin m, B i j = U.1 i.castSucc j.castSucc := fun i j ↦ by
    change R' i.castSucc j.castSucc.castSucc = _; rw [hUR_apply]; simp [R]
  let B' : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun i j ↦ (U⁻¹).1 i.castSucc j.castSucc
  have hB'B : B' * B = 1 := by
    ext i j
    have hij : ((U⁻¹).1 * U.1) i.castSucc j.castSucc = (1 : Matrix _ _ ℚ) i.castSucc j.castSucc :=
      by rw [Units.inv_mul]
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hU_last_castSucc j, mul_zero, add_zero] at hij
    simpa [Matrix.mul_apply, B', hB_eq_U, Matrix.one_apply, Fin.castSucc_inj] using hij
  have hB_echelon : B.IsRowEchelon := fun i₁ i₂ hlt j₂ hj₁ ↦
    hR'_rref.isRowEchelon (Fin.castSucc_lt_castSucc_iff.mpr hlt) fun c hc ↦ by
      let j₁ : Fin m := ⟨c.val, lt_trans hc j₂.isLt⟩
      exact (show c = j₁.castSucc.castSucc from Fin.ext rfl) ▸ hj₁ j₁ hc
  have hB_diag_ne : ∀ i₀ : Fin m, B i₀ i₀ ≠ 0 := fun i₀ hi0 ↦ by
    have h1 := congrArg Matrix.det hB'B
    have hprod : ∏ i : Fin m, B i i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) hi0
    rw [Matrix.det_mul, hB_echelon.det_eq, hprod, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hpiv_i : ∀ i : Fin m, R'.IsLeadingEntry i.castSucc i.castSucc.castSucc := fun i ↦
    ⟨fun c hc ↦ by
      let j : Fin m := ⟨c.val, lt_trans hc i.isLt⟩
      exact (show c = j.castSucc.castSucc from Fin.ext rfl) ▸
        hB_echelon.isUpperTriangular (show j < i from hc), hB_diag_ne i⟩
  have hU_top : ∀ i j : Fin m, U.1 i.castSucc j.castSucc = if i = j then 1 else 0 := fun i j ↦ by
    rw [← hB_eq_U]; dsimp [B]
    rcases eq_or_ne i j with rfl | hij
    · simp only [↓reduceIte]; exact hR'_rref.eq_one (hpiv_i i)
    · simp only [hij, ↓reduceIte]
      exact hR'_rref.eq_zero_of_ne_of_isLeadingEntry (Fin.castSucc_inj.not.mpr hij) (hpiv_i j)
  ext r c
  refine Fin.lastCases (by simp [congrFun hlast_zero c]) (fun i ↦ ?_) r
  rw [hUR_apply]; simp [hU_top, R]

/-- On a connected graph `G : SimpleGraph (Fin (m + 1))`, every degree-zero divisor `d` admits a
unique reduced row echelon form `R` of `augLapMatrix G d`. -/
theorem existsUnique_isRowReducedForm_augLapMatrix_of_divisorDeg_zero {m : ℕ}
    {G : SimpleGraph (Fin (m + 1))} [DecidableRel G.Adj] (hG : G.Connected)
    {d : Fin (m + 1) → ℤ} (hdeg : divisorDeg d = 0) :
    ∃! R : Matrix (Fin (m + 1)) (Fin (m + 2)) ℚ, IsRowReducedForm (augLapMatrix G d) R :=
  ⟨augLapRREF G d, isRowReducedForm_augLapRREF hG hdeg,
    fun _ hR' ↦ eq_augLapRREF_of_isRowReducedForm hG hdeg hR'⟩

/-- On a connected graph `G : SimpleGraph (Fin (m + 1))`, every degree-zero divisor `d` admits a
unique reduced row echelon form `R` of `augNegLapMatrix G d`. -/
theorem existsUnique_isRowReducedForm_augNegLapMatrix_of_divisorDeg_zero {m : ℕ}
    {G : SimpleGraph (Fin (m + 1))} [DecidableRel G.Adj] (hG : G.Connected)
    {d : Fin (m + 1) → ℤ} (hdeg : divisorDeg d = 0) :
    ∃! R : Matrix (Fin (m + 1)) (Fin (m + 2)) ℚ, IsRowReducedForm (augNegLapMatrix G d) R := by
  have hdeg_neg : divisorDeg (-d) = 0 := by simp [hdeg]
  simp_rw [augNegLapMatrix_eq_neg_augLapMatrix_neg, isRowReducedForm_neg_iff]
  exact existsUnique_isRowReducedForm_augLapMatrix_of_divisorDeg_zero hG hdeg_neg

private lemma eq_of_eq_off_last_of_divisorDeg_eq {m : ℕ} {f g : Fin (m + 1) → ℤ}
    (hoff : ∀ i : Fin m, f i.castSucc = g i.castSucc) (hdeg : divisorDeg f = divisorDeg g) :
    f = g := by
  have hf : divisorDeg f = (∑ i : Fin m, f i.castSucc) + f (Fin.last m) := by
    rw [divisorDeg_def, Fin.sum_univ_castSucc]
  have hg : divisorDeg g = (∑ i : Fin m, g i.castSucc) + g (Fin.last m) := by
    rw [divisorDeg_def, Fin.sum_univ_castSucc]
  have hsum : ∑ i : Fin m, f i.castSucc = ∑ i : Fin m, g i.castSucc :=
    Finset.sum_congr rfl fun i _ ↦ hoff i
  ext v; exact Fin.lastCases (by linarith) hoff v

private lemma lapMatrix_mulVec_last_zero_iff_augLapRREF_last_col {m : ℕ}
    {G : SimpleGraph (Fin (m + 1))} [DecidableRel G.Adj] (hG : G.Connected)
    {d : Fin (m + 1) → ℤ} (hdeg : divisorDeg d = 0) {r : Fin (m + 1) → ℤ}
    (hr_last : r (Fin.last m) = 0) :
    G.lapMatrix ℤ *ᵥ r = d ↔
      ∀ i : Fin m, augLapRREF G d i.castSucc (Fin.last (m + 1)) = (r i.castSucc : ℚ) := by
  let M₀ := reducedLapRat G
  have hdet : IsUnit M₀.det := isUnit_det_reducedLapRat hG
  have hmul_cast : ∀ i : Fin m,
      ((G.lapMatrix ℤ *ᵥ r) i.castSucc : ℚ) = (M₀ *ᵥ fun j : Fin m ↦ (r j.castSucc : ℚ)) i :=
    fun i ↦ by
      rw [show ((G.lapMatrix ℤ *ᵥ r) i.castSucc : ℚ) =
        (G.lapMatrix ℚ *ᵥ fun u : Fin (m + 1) ↦ (r u : ℚ)) i.castSucc by
          simp [SimpleGraph.lapMatrix_mulVec_apply]]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hr_last, M₀, reducedLapRat]
  refine ⟨fun hLr i ↦ ?_, fun hcol ↦ ?_⟩
  · rw [augLapRREF_castSucc_last]
    have hd_eq : (fun u : Fin m ↦ (d u.castSucc : ℚ)) =
        M₀ *ᵥ fun j : Fin m ↦ (r j.castSucc : ℚ) := by ext u; rw [← hLr, hmul_cast u]
    rw [hd_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M₀ hdet, Matrix.one_mulVec]
  · refine eq_of_eq_off_last_of_divisorDeg_eq (fun i ↦ ?_)
      ((G.divisorDeg_lapMatrix_mulVec r).trans hdeg.symm)
    have hrat_eq : (fun u : Fin m ↦ (r u.castSucc : ℚ)) =
        (reducedLapRat G)⁻¹ *ᵥ fun u : Fin m ↦ (d u.castSucc : ℚ) :=
      funext fun u ↦ (hcol u).symm.trans (augLapRREF_castSucc_last G d u)
    exact Int.cast_inj.mp (by
      rw [hmul_cast i, hrat_eq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M₀ hdet,
        Matrix.one_mulVec])

/-- Repaired augmented-Laplacian reduced row echelon criterion: on a connected graph
`G : SimpleGraph (Fin (m + 1))`, if `divisorDeg a = divisorDeg b` and `R` is a reduced row echelon
form of `augLapMatrix G (a - b)`, then all entries of `R` are integers iff
`G.DivisorEquiv a b`. -/
theorem divisorEquiv_iff_augLapMatrix_rref_int_of_divisorDeg_eq {m : ℕ}
    {G : SimpleGraph (Fin (m + 1))} [DecidableRel G.Adj] (hG : G.Connected)
    {a b : Fin (m + 1) → ℤ} (hdeg : divisorDeg a = divisorDeg b)
    {R : Matrix (Fin (m + 1)) (Fin (m + 2)) ℚ}
    (hR : IsRowReducedForm (augLapMatrix G (a - b)) R) :
    (∀ i j, ∃ z : ℤ, R i j = z) ↔ G.DivisorEquiv a b := by
  have hdeg_sub : divisorDeg (a - b) = 0 := by rw [divisorDeg_sub, hdeg, sub_self]
  rw [eq_augLapRREF_of_isRowReducedForm hG hdeg_sub hR]
  refine ⟨fun hint ↦ ?_, fun heq ↦ ?_⟩
  · choose z₀ hz₀ using fun i : Fin m ↦ hint i.castSucc (Fin.last (m + 1))
    let r : Fin (m + 1) → ℤ := Fin.lastCases 0 z₀
    have hLr : G.lapMatrix ℤ *ᵥ r = a - b :=
      (lapMatrix_mulVec_last_zero_iff_augLapRREF_last_col hG hdeg_sub (by simp [r])).mpr
        fun i ↦ by simpa [r] using hz₀ i
    exact (G.divisorEquiv_iff_sub_mem_range_lapMatrix a b).mpr ⟨r, hLr⟩
  · obtain ⟨v, hv⟩ := (G.divisorEquiv_iff_sub_mem_range_lapMatrix a b).mp heq
    let r : Fin (m + 1) → ℤ := fun u ↦ v u - v (Fin.last m)
    have hLr : G.lapMatrix ℤ *ᵥ r = a - b := by
      change G.lapMatrix ℤ *ᵥ (v - fun _ ↦ v (Fin.last m)) = a - b
      rw [Matrix.mulVec_sub, G.lapMatrix_mulVec_const_eq_zero, sub_zero]
      exact hv
    have hcol := (lapMatrix_mulVec_last_zero_iff_augLapRREF_last_col hG hdeg_sub (sub_self _)).mp
      hLr
    intro row col
    refine Fin.lastCases ⟨0, by simp⟩ (fun i ↦ ?_) row
    refine Fin.lastCases ⟨r i.castSucc, hcol i⟩ (fun k ↦ ?_) col
    refine Fin.lastCases ⟨-1, by simp⟩ (fun j ↦ ?_) k
    by_cases hij : i = j <;> [exact ⟨1, by simp [hij]⟩; exact ⟨0, by simp [hij]⟩]

/-- Negated-Laplacian (`A - M`) reduced row echelon linear equivalence criterion for equal-degree
divisors on a connected graph `G : SimpleGraph (Fin (m + 1))`. -/
theorem divisorEquiv_iff_augNegLapMatrix_rref_int_of_divisorDeg_eq {m : ℕ}
    {G : SimpleGraph (Fin (m + 1))} [DecidableRel G.Adj] (hG : G.Connected)
    {a b : Fin (m + 1) → ℤ} (hdeg : divisorDeg a = divisorDeg b)
    {R : Matrix (Fin (m + 1)) (Fin (m + 2)) ℚ}
    (hR : IsRowReducedForm (augNegLapMatrix G (a - b)) R) :
    (∀ i j, ∃ z : ℤ, R i j = z) ↔ G.DivisorEquiv a b := by
  have hR' : IsRowReducedForm (augLapMatrix G (b - a)) R := by
    rwa [augNegLapMatrix_eq_neg_augLapMatrix_neg, show -(a - b) = b - a by abel,
      isRowReducedForm_neg_iff] at hR
  rw [divisorEquiv_iff_augLapMatrix_rref_int_of_divisorDeg_eq hG hdeg.symm hR']
  exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- Degree-zero specialization of the augmented-Laplacian reduced row echelon criterion. -/
theorem divisorEquiv_iff_augLapMatrix_rref_int_degZero {m : ℕ}
    {G : SimpleGraph (Fin (m + 1))} [DecidableRel G.Adj] (hG : G.Connected)
    (a b : degZeroDivisors (Fin (m + 1))) {R : Matrix (Fin (m + 1)) (Fin (m + 2)) ℚ}
    (hR : IsRowReducedForm (augLapMatrix G (a.1 - b.1)) R) :
    (∀ i j, ∃ z : ℤ, R i j = z) ↔ G.DivisorEquiv a.1 b.1 :=
  divisorEquiv_iff_augLapMatrix_rref_int_of_divisorDeg_eq hG
    ((divisorDeg_coe_degZeroDivisors a).trans (divisorDeg_coe_degZeroDivisors b).symm) hR

/-- Degree-zero specialization of the augmented negated-Laplacian reduced row echelon
criterion. -/
theorem divisorEquiv_iff_augNegLapMatrix_rref_int_degZero {m : ℕ}
    {G : SimpleGraph (Fin (m + 1))} [DecidableRel G.Adj] (hG : G.Connected)
    (a b : degZeroDivisors (Fin (m + 1))) {R : Matrix (Fin (m + 1)) (Fin (m + 2)) ℚ}
    (hR : IsRowReducedForm (augNegLapMatrix G (a.1 - b.1)) R) :
    (∀ i j, ∃ z : ℤ, R i j = z) ↔ G.DivisorEquiv a.1 b.1 :=
  divisorEquiv_iff_augNegLapMatrix_rref_int_of_divisorDeg_eq hG
    ((divisorDeg_coe_degZeroDivisors a).trans (divisorDeg_coe_degZeroDivisors b).symm) hR

/-- Unequal-degree counterexample on `K₃` (`⊤ : SimpleGraph (Fin 3)`): `a = ![1, 0, 0]` and
`b = 0` are not linearly equivalent, yet the reduced row echelon form of both
`augLapMatrix G (a - b)` and `augNegLapMatrix G (a - b)` is
`![![1, 0, -1, 0], ![0, 1, -1, 0], ![0, 0, 0, 1]]`, all of whose entries are integers. -/
theorem augLapMatrix_rref_int_counterexample_top_fin_three :
    let G : SimpleGraph (Fin 3) := ⊤
    let a : Fin 3 → ℤ := ![1, 0, 0]
    let b : Fin 3 → ℤ := 0
    let R : Matrix (Fin 3) (Fin 4) ℚ :=
      Matrix.of ![![1, 0, -1, 0], ![0, 1, -1, 0], ![0, 0, 0, 1]]
    G.Connected ∧
      IsRowReducedForm (augLapMatrix G (a - b)) R ∧
      IsRowReducedForm (augNegLapMatrix G (a - b)) R ∧
      (∀ i j, ∃ z : ℤ, R i j = z) ∧
      ¬ G.DivisorEquiv a b := by
  intro G a b R
  have hR_rref : R.IsReducedRowEchelon := by
    have hlead : ∀ i : Fin 3, ∀ c : Fin 4,
        R.IsLeadingEntry i c ↔ (i = 0 ∧ c = 0) ∨ (i = 1 ∧ c = 1) ∨ (i = 2 ∧ c = 3) := by
      intro i c
      fin_cases i <;> fin_cases c <;> simp [Matrix.IsLeadingEntry, R, Fin.forall_fin_succ]
    refine ⟨fun i₁ i₂ hlt j₂ hj₁ ↦ by
        fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> simp_all [R, Fin.forall_fin_succ],
      fun i c hc ↦ by rcases (hlead i c).mp hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl,
      fun i₁ i₂ c hlt hc ↦ by
        rcases (hlead i₂ c).mp hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          fin_cases i₁ <;> simp_all [R]⟩
  let P₁ : Matrix (Fin 3) (Fin 3) ℚ :=
    Matrix.of ![![0, -1 / 3, -2 / 3], ![0, 1 / 3, -1 / 3], ![1, 1, 1]]
  let Q₁ : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![2, -1, 1], ![-1, 2, 0], ![-1, -1, 0]]
  have hPQ₁ : P₁ * Q₁ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P₁, Q₁, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hQP₁ : Q₁ * P₁ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P₁, Q₁, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hmul₁ : P₁ * augLapMatrix G (a - b) = R := by
    ext i j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · rw [Matrix.mul_apply, Fin.sum_univ_three]
      simp only [augLapMatrix_apply_last]
      fin_cases i <;> simp [P₁, R, a, b]
    · rw [Matrix.mul_apply, Fin.sum_univ_three]
      simp only [augLapMatrix_apply_castSucc]
      fin_cases i <;> fin_cases k <;>
        simp [P₁, R, G, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix] <;>
        norm_num
  let P₂ : Matrix (Fin 3) (Fin 3) ℚ :=
    Matrix.of ![![0, 1 / 3, 2 / 3], ![0, -1 / 3, 1 / 3], ![1, 1, 1]]
  let Q₂ : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![-2, 1, 1], ![1, -2, 0], ![1, 1, 0]]
  have hPQ₂ : P₂ * Q₂ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P₂, Q₂, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hQP₂ : Q₂ * P₂ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P₂, Q₂, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hmul₂ : P₂ * augNegLapMatrix G (a - b) = R := by
    ext i j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · rw [Matrix.mul_apply, Fin.sum_univ_three]
      simp only [augNegLapMatrix_apply_last]
      fin_cases i <;> simp [P₂, R, a, b]
    · rw [Matrix.mul_apply, Fin.sum_univ_three]
      simp only [augNegLapMatrix_apply_castSucc]
      fin_cases i <;> fin_cases k <;>
        simp [P₂, R, G, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix] <;>
        norm_num
  let Rℤ : Matrix (Fin 3) (Fin 4) ℤ :=
    Matrix.of ![![1, 0, -1, 0], ![0, 1, -1, 0], ![0, 0, 0, 1]]
  have hint : ∀ i : Fin 3, ∀ j : Fin 4, ∃ z : ℤ, R i j = z := fun i j ↦
    ⟨Rℤ i j, by fin_cases i <;> fin_cases j <;> simp [R, Rℤ]⟩
  have hnot_eq : ¬ G.DivisorEquiv a b := fun heq ↦ by
    have hdeg := heq.divisorDeg_eq
    have hda : divisorDeg a = 1 := by simp [divisorDeg_def, a, Fin.sum_univ_three]
    have hdb : divisorDeg b = 0 := by simp [divisorDeg_def, b]
    omega
  exact ⟨SimpleGraph.connected_top, ⟨⟨⟨P₁, Q₁, hPQ₁, hQP₁⟩, hmul₁⟩, hR_rref⟩,
    ⟨⟨⟨P₂, Q₂, hPQ₂, hQP₂⟩, hmul₂⟩, hR_rref⟩, hint, hnot_eq⟩

/-! ### 4. Divisor-Order Criteria via Kernel-Shift-Invariant Greatest Common Divisors -/

/-- If firing `r : V → ℤ` annihilates `(n : ℤ) • D.1` on a connected graph `G` and
`gcd_v |r v + c| = 1` for every integer shift `c`, then `addOrderOf (hG.toCriticalGroup D) = n`.
-/
theorem addOrderOf_toCriticalGroup_eq_of_chipFire_gcd_shift {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (D : degZeroDivisors V) {n : ℕ} {r : V → ℤ}
    (hfire : G.chipFire ((n : ℤ) • D.1) r = 0)
    (hgcd : ∀ c : ℤ, Finset.univ.gcd (fun v ↦ (r v + c).natAbs) = 1) :
    addOrderOf (hG.toCriticalGroup D) = n := by
  set m := addOrderOf (hG.toCriticalGroup D)
  have hm_dvd : m ∣ n :=
    (hG.dvd_iff_nsmul_divisorEquiv_zero D).mpr ((G.divisorEquiv_iff _ _).mpr ⟨r, hfire⟩)
  set q := n / m
  have hmq : m * q = n := Nat.mul_div_cancel' hm_dvd
  have hLr : G.lapMatrix ℤ *ᵥ r = (n : ℤ) • D.1 := by
    have hf := hfire; rw [SimpleGraph.chipFire_def, sub_eq_zero] at hf; exact hf.symm
  obtain ⟨s, hs⟩ := (G.divisorEquiv_zero_iff_mem_range_lapMatrix _).mp
    ((hG.dvd_iff_nsmul_divisorEquiv_zero D).mp dvd_rfl)
  rw [Matrix.mulVecLin_apply] at hs
  have hLs : G.lapMatrix ℤ *ᵥ ((q : ℤ) • s) = (n : ℤ) • D.1 := by
    rw [Matrix.mulVec_smul, hs, smul_smul, mul_comm (q : ℤ) (m : ℤ), ← Nat.cast_mul, hmq]
  obtain ⟨c₀, hc₀⟩ := hG.lapMatrix_mulVec_eq_zero_iff.mp
    (by rw [Matrix.mulVec_sub, hLr, hLs, sub_self] : G.lapMatrix ℤ *ᵥ (r - (q : ℤ) • s) = 0)
  have hq_dvd : q ∣ Finset.univ.gcd (fun v ↦ (r v + (-c₀)).natAbs) := Finset.dvd_gcd fun v _ ↦ by
    have hv : r v + (-c₀) = (q : ℤ) * s v := by
      have hsub := congrFun hc₀ v
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsub; linarith
    rw [hv, Int.natAbs_mul, Int.natAbs_natCast]; exact dvd_mul_right q (s v).natAbs
  rw [hgcd (-c₀)] at hq_dvd
  rw [← hmq, Nat.dvd_one.mp hq_dvd, mul_one]

/-- Corollary of `addOrderOf_toCriticalGroup_eq_of_chipFire_gcd_shift` when the firing vector `r`
vanishes at a vertex `v₀` and has coprime absolute values. -/
theorem addOrderOf_toCriticalGroup_eq_of_zero_entry_gcd {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (D : degZeroDivisors V) {n : ℕ} {r : V → ℤ} {v₀ : V}
    (hfire : G.chipFire ((n : ℤ) • D.1) r = 0) (hv₀ : r v₀ = 0)
    (hgcd : Finset.univ.gcd (fun v ↦ (r v).natAbs) = 1) :
    addOrderOf (hG.toCriticalGroup D) = n :=
  addOrderOf_toCriticalGroup_eq_of_chipFire_gcd_shift hG D hfire
    (gcd_shift_const_eq_one_of_zero_entry hv₀ hgcd)

/-- Corollary of `addOrderOf_toCriticalGroup_eq_of_chipFire_gcd_shift` when two coordinates of `r`
differ by `±1`. -/
theorem addOrderOf_toCriticalGroup_eq_of_sub_natAbs_eq_one {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (D : degZeroDivisors V) {n : ℕ} {r : V → ℤ}
    (hfire : G.chipFire ((n : ℤ) • D.1) r = 0) (hdiff : ∃ u w : V, (r u - r w).natAbs = 1) :
    addOrderOf (hG.toCriticalGroup D) = n := by
  obtain ⟨u, w, huw⟩ := hdiff
  refine addOrderOf_toCriticalGroup_eq_of_chipFire_gcd_shift hG D hfire fun c ↦ ?_
  set g := Finset.univ.gcd (fun v ↦ (r v + c).natAbs)
  have hgu : (g : ℤ) ∣ r u + c := Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ u))
  have hgw : (g : ℤ) ∣ r w + c := Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ w))
  exact Nat.dvd_one.mp (huw ▸ Int.ofNat_dvd_left.mp (by simpa using dvd_sub hgu hgw))

/-- Augmented-Laplacian reduced row echelon divisor-order criterion. -/
theorem addOrderOf_toCriticalGroup_eq_of_augLapMatrix_rref {m : ℕ}
    {G : SimpleGraph (Fin (m + 1))} [DecidableRel G.Adj] (hG : G.Connected)
    (D : degZeroDivisors (Fin (m + 1))) {n : ℕ}
    {R : Matrix (Fin (m + 1)) (Fin (m + 2)) ℚ}
    (hR : IsRowReducedForm (augLapMatrix G ((n : ℤ) • D.1)) R) {r : Fin (m + 1) → ℤ}
    (hr : ∀ i : Fin m, R i.castSucc (Fin.last (m + 1)) = (r i.castSucc : ℚ))
    (hr_last : r (Fin.last m) = 0)
    (hgcd : ∀ c : ℤ, Finset.univ.gcd (fun v ↦ (r v + c).natAbs) = 1) :
    addOrderOf (hG.toCriticalGroup D) = n := by
  have hdeg : divisorDeg ((n : ℤ) • D.1) = 0 := by
    rw [divisorDeg_smul, divisorDeg_coe_degZeroDivisors, mul_zero]
  have hR_eq := eq_augLapRREF_of_isRowReducedForm hG hdeg hR
  have hLr : G.lapMatrix ℤ *ᵥ r = (n : ℤ) • D.1 :=
    (lapMatrix_mulVec_last_zero_iff_augLapRREF_last_col hG hdeg hr_last).mpr fun i ↦
      hR_eq ▸ hr i
  exact addOrderOf_toCriticalGroup_eq_of_chipFire_gcd_shift hG D
    (by rw [SimpleGraph.chipFire_def, hLr, sub_self]) hgcd

/-- Single-GCD specialization of `addOrderOf_toCriticalGroup_eq_of_augLapMatrix_rref` using
`r (Fin.last m) = 0` to deduce kernel-shift invariance. -/
theorem addOrderOf_toCriticalGroup_eq_of_augLapMatrix_rref_zero_last {m : ℕ}
    {G : SimpleGraph (Fin (m + 1))} [DecidableRel G.Adj] (hG : G.Connected)
    (D : degZeroDivisors (Fin (m + 1))) {n : ℕ}
    {R : Matrix (Fin (m + 1)) (Fin (m + 2)) ℚ}
    (hR : IsRowReducedForm (augLapMatrix G ((n : ℤ) • D.1)) R) {r : Fin (m + 1) → ℤ}
    (hr : ∀ i : Fin m, R i.castSucc (Fin.last (m + 1)) = (r i.castSucc : ℚ))
    (hr_last : r (Fin.last m) = 0) (hgcd : Finset.univ.gcd (fun v ↦ (r v).natAbs) = 1) :
    addOrderOf (hG.toCriticalGroup D) = n :=
  addOrderOf_toCriticalGroup_eq_of_augLapMatrix_rref hG D hR hr hr_last
    (gcd_shift_const_eq_one_of_zero_entry hr_last hgcd)

/-- Negated-Laplacian (`A - M`) reduced row echelon divisor-order criterion. -/
theorem addOrderOf_toCriticalGroup_eq_of_augNegLapMatrix_rref {m : ℕ}
    {G : SimpleGraph (Fin (m + 1))} [DecidableRel G.Adj] (hG : G.Connected)
    (D : degZeroDivisors (Fin (m + 1))) {n : ℕ}
    {R : Matrix (Fin (m + 1)) (Fin (m + 2)) ℚ}
    (hR : IsRowReducedForm (augNegLapMatrix G ((n : ℤ) • D.1)) R) {r : Fin (m + 1) → ℤ}
    (hr : ∀ i : Fin m, R i.castSucc (Fin.last (m + 1)) = (r i.castSucc : ℚ))
    (hr_last : r (Fin.last m) = 0)
    (hgcd : ∀ c : ℤ, Finset.univ.gcd (fun v ↦ (r v + c).natAbs) = 1) :
    addOrderOf (hG.toCriticalGroup D) = n := by
  have hneg : -((n : ℤ) • D.1) = (n : ℤ) • (-D).1 := by ext v; simp
  have hR' : IsRowReducedForm (augLapMatrix G ((n : ℤ) • (-D).1)) R := by
    rwa [augNegLapMatrix_eq_neg_augLapMatrix_neg, hneg, isRowReducedForm_neg_iff] at hR
  have hord := addOrderOf_toCriticalGroup_eq_of_augLapMatrix_rref hG (-D) hR' hr hr_last hgcd
  rwa [map_neg, addOrderOf_neg] at hord

/-- Positive non-vacuity witness on `K₃` (`⊤ : SimpleGraph (Fin 3)`): for `a = ![3, 0, -3]`,
`b = 0`, and `D = SimpleGraph.deltaDivisor 0 2`, `augLapMatrix G (a - b)` reduces to the integer
RREF `![![1, 0, -1, 2], ![0, 1, -1, 1], ![0, 0, 0, 0]]`, certifying `G.DivisorEquiv a b` via
`divisorEquiv_iff_augLapMatrix_rref_int_of_divisorDeg_eq` and
`addOrderOf (SimpleGraph.connected_top.toCriticalGroup D) = 3` via
`addOrderOf_toCriticalGroup_eq_of_augLapMatrix_rref_zero_last`. -/
theorem augLapMatrix_rref_int_witness_top_fin_three :
    let G : SimpleGraph (Fin 3) := ⊤
    let a : Fin 3 → ℤ := ![3, 0, -3]
    let b : Fin 3 → ℤ := 0
    let R : Matrix (Fin 3) (Fin 4) ℚ :=
      Matrix.of ![![1, 0, -1, 2], ![0, 1, -1, 1], ![0, 0, 0, 0]]
    let D : degZeroDivisors (Fin 3) := SimpleGraph.deltaDivisor 0 2
    G.Connected ∧
      divisorDeg a = divisorDeg b ∧
      IsRowReducedForm (augLapMatrix G (a - b)) R ∧
      (∀ i j, ∃ z : ℤ, R i j = z) ∧
      G.DivisorEquiv a b ∧
      addOrderOf (SimpleGraph.connected_top.toCriticalGroup D) = 3 := by
  intro G a b R D
  have hR_rref : R.IsReducedRowEchelon := by
    have hlead : ∀ i : Fin 3, ∀ c : Fin 4,
        R.IsLeadingEntry i c ↔ (i = 0 ∧ c = 0) ∨ (i = 1 ∧ c = 1) := by
      intro i c
      fin_cases i <;> fin_cases c <;> simp [Matrix.IsLeadingEntry, R, Fin.forall_fin_succ]
    refine ⟨fun i₁ i₂ hlt j₂ hj₁ ↦ by
        fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> simp_all [R, Fin.forall_fin_succ],
      fun i c hc ↦ by rcases (hlead i c).mp hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl,
      fun i₁ i₂ c hlt hc ↦ by
        rcases (hlead i₂ c).mp hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          fin_cases i₁ <;> simp_all [R]⟩
  let P₁ : Matrix (Fin 3) (Fin 3) ℚ :=
    Matrix.of ![![2 / 3, 1 / 3, 0], ![1 / 3, 2 / 3, 0], ![1, 1, 1]]
  let Q₁ : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![2, -1, 0], ![-1, 2, 0], ![-1, -1, 1]]
  have hPQ₁ : P₁ * Q₁ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P₁, Q₁, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hQP₁ : Q₁ * P₁ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P₁, Q₁, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hmul₁ : P₁ * augLapMatrix G (a - b) = R := by
    ext i j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · rw [Matrix.mul_apply, Fin.sum_univ_three]
      simp only [augLapMatrix_apply_last]
      fin_cases i <;> simp [P₁, R, a, b]
    · rw [Matrix.mul_apply, Fin.sum_univ_three]
      simp only [augLapMatrix_apply_castSucc]
      fin_cases i <;> fin_cases k <;>
        simp [P₁, R, G, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix] <;>
        norm_num
  have hR : IsRowReducedForm (augLapMatrix G (a - b)) R :=
    ⟨⟨⟨P₁, Q₁, hPQ₁, hQP₁⟩, hmul₁⟩, hR_rref⟩
  have hdeg : divisorDeg a = divisorDeg b := by
    simp [divisorDeg_def, a, b, Fin.sum_univ_three]
  let Rℤ : Matrix (Fin 3) (Fin 4) ℤ :=
    Matrix.of ![![1, 0, -1, 2], ![0, 1, -1, 1], ![0, 0, 0, 0]]
  have hint : ∀ i : Fin 3, ∀ j : Fin 4, ∃ z : ℤ, R i j = z := fun i j ↦
    ⟨Rℤ i j, by fin_cases i <;> fin_cases j <;> simp [R, Rℤ]⟩
  have heq : G.DivisorEquiv a b :=
    (divisorEquiv_iff_augLapMatrix_rref_int_of_divisorDeg_eq SimpleGraph.connected_top hdeg hR).mp
      hint
  have hD_eq : ((3 : ℕ) : ℤ) • D.1 = a - b := by
    ext v; fin_cases v <;> simp [D, SimpleGraph.coe_deltaDivisor, a, b]
  have hRD : IsRowReducedForm (augLapMatrix G (((3 : ℕ) : ℤ) • D.1)) R := hD_eq.symm ▸ hR
  let r : Fin 3 → ℤ := ![2, 1, 0]
  have hord : addOrderOf (SimpleGraph.connected_top.toCriticalGroup D) = 3 :=
    addOrderOf_toCriticalGroup_eq_of_augLapMatrix_rref_zero_last (m := 2) SimpleGraph.connected_top
      D (n := 3) hRD (r := r)
      (fun i ↦ by fin_cases i <;> simp [R, r])
      (by simp [r])
      (by decide)
  exact ⟨SimpleGraph.connected_top, hdeg, hR, hint, heq, hord⟩

/-! ### 5. Hinge Edge-Toggle Specialization and `q`-Reducedness of Special Divisors -/

private lemma hingeDeltaDiv_eq_deltaDivisor {n : ℕ} (k : Fin n → ℕ) :
    hingeDeltaDiv k = SimpleGraph.deltaDivisor hingeX hingeY :=
  Subtype.ext (by rw [coe_hingeDeltaDiv, hingeDelta_def, SimpleGraph.coe_deltaDivisor])

/-- The subgroup index of `hingeDeltaDiv k` in `(hingeGraph k).criticalGroup` divides the greatest
common divisor of the critical group orders before and after deleting the shared hinge edge. -/
theorem hingeDeltaDiv_index_dvd_gcd {n : ℕ} (k : Fin n → ℕ) :
    (AddSubgroup.zmultiples ((hingeGraph_connected k).toCriticalGroup (hingeDeltaDiv k))).index ∣
      Nat.gcd (Nat.card (hingeGraph k).criticalGroup)
        (Nat.card ((hingeGraph k).edgeToggle hingeX hingeY).criticalGroup) := by
  rw [hingeDeltaDiv_eq_deltaDivisor]
  exact (hingeGraph_connected k).edgeToggle_index_dvd_gcd hingeX hingeY

/-- The greatest common divisor of `Nat.card (hingeGraph k).criticalGroup` and
`Nat.card ((hingeGraph k).edgeToggle hingeX hingeY).criticalGroup` divides the squared subgroup
index of `hingeDeltaDiv k`. -/
theorem gcd_dvd_hingeDeltaDiv_index_sq {n : ℕ} (k : Fin n → ℕ) :
    Nat.gcd (Nat.card (hingeGraph k).criticalGroup)
        (Nat.card ((hingeGraph k).edgeToggle hingeX hingeY).criticalGroup) ∣
      (AddSubgroup.zmultiples
        ((hingeGraph_connected k).toCriticalGroup (hingeDeltaDiv k))).index ^ 2 := by
  rw [hingeDeltaDiv_eq_deltaDivisor]
  exact (hingeGraph_connected k).gcd_dvd_edgeToggle_index_sq hingeX hingeY

/-- On any hinge graph `hingeGraph k`, the shared-edge divisor `hingeDeltaDiv k` generates
`(hingeGraph k).criticalGroup` if and only if the critical group orders of `hingeGraph k` and its
hinge-deleted toggle `(hingeGraph k).edgeToggle hingeX hingeY` are coprime. -/
theorem hingeDeltaDiv_generates_iff {n : ℕ} (k : Fin n → ℕ) :
    AddSubgroup.zmultiples ((hingeGraph_connected k).toCriticalGroup (hingeDeltaDiv k)) = ⊤ ↔
      Nat.gcd (Nat.card (hingeGraph k).criticalGroup)
        (Nat.card ((hingeGraph k).edgeToggle hingeX hingeY).criticalGroup) = 1 := by
  rw [hingeDeltaDiv_eq_deltaDivisor]
  exact (hingeGraph_connected k).zmultiples_deltaDivisor_eq_top_iff hingeX hingeY

private lemma exists_boundary_edge_of_walk {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {a b : V} (W : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ v u : V, v ∈ S ∧ u ∉ S ∧ G.Adj v u ∧ s(v, u) ∈ W.edges := by
  induction W with
  | nil => exact False.elim (hb ha)
  | @cons x y _ hadj W' ih =>
    by_cases hy : y ∈ S
    · obtain ⟨v, u, hv, hu, hvu, hmem⟩ := ih hy hb
      exact ⟨v, u, hv, hu, hvu, List.mem_cons_of_mem _ hmem⟩
    · exact ⟨x, y, ha, hy, hadj, List.mem_cons_self⟩

private lemma mem_support_of_mem_edges {V : Type*} {G : SimpleGraph V} {a b : V}
    {W : G.Walk a b} {e : Sym2 V} (he : e ∈ W.edges) {z : V} (hz : z ∈ e) :
    z ∈ W.support := by
  induction W with
  | nil => cases he
  | @cons x y _ _ W' ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
    rcases he with rfl | he'
    · rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (SimpleGraph.Walk.start_mem_support W')
    · exact Or.inr (ih he')

/-- On a connected finite simple graph, if `p` and `q` are joined by two edge-disjoint walks, then
`Pi.single p 1 - Pi.single q 1` is `q`-reduced. -/
theorem isQReduced_single_sub_single_of_edgeDisjoint_walks {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {p q : V} (W₁ W₂ : G.Walk p q) (hdisj : ∀ e, e ∈ W₁.edges → e ∈ W₂.edges → False) :
    G.IsQReduced q (Pi.single p 1 - Pi.single q 1) := by
  let D : V → ℤ := Pi.single p 1 - Pi.single q 1
  rw [G.isQReduced_iff]
  refine ⟨fun v hvq ↦ ?_, fun S hS hqS ↦ ?_⟩
  · dsimp [D]; simp only [Pi.single_eq_of_ne hvq, sub_zero, Pi.single_apply]
    split_ifs <;> omega
  · let indS : V → ℤ := fun u ↦ if u ∈ S then 1 else 0
    let outDeg : V → ℕ := fun v ↦ ((G.neighborFinset v).filter (· ∉ S)).card
    have hfire_eq : ∀ v ∈ S, G.chipFire D indS v = D v - (outDeg v : ℤ) := fun v hvS ↦ by
      rw [G.chipFire_apply]
      have hindv : indS v = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hvS h
      have hdeg_split : (G.degree v : ℤ) - ∑ u ∈ G.neighborFinset v, indS u = (outDeg v : ℤ) := by
        rw [← G.card_neighborFinset_eq_degree v, Finset.card_eq_sum_ones, Nat.cast_sum]
        simp only [outDeg, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, indS,
          ← Finset.sum_sub_distrib, Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ ↦ ?_; split_ifs <;> ring
      rw [hindv, mul_one]; linarith
    have hsum_eq : ∑ v ∈ S, G.chipFire D indS v =
        (∑ v ∈ S, D v) - ∑ v ∈ S, (outDeg v : ℤ) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun v hvS ↦ hfire_eq v hvS
    have hsum_neg : ∑ v ∈ S, G.chipFire D indS v < 0 := by
      by_cases hpS : p ∈ S
      · have hD_sum : ∑ v ∈ S, D v = 1 := by
          have hcongr : ∀ v ∈ S, D v = if v = p then 1 else 0 := fun v hvS ↦ by
            have hvq : v ≠ q := fun h ↦ hqS (h ▸ hvS)
            simp [D, Pi.single_eq_of_ne hvq, Pi.single_apply]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq' S p]
          simp [hpS]
        obtain ⟨v₁, u₁, hv₁, hu₁, hadj₁, he₁⟩ := exists_boundary_edge_of_walk W₁ hpS hqS
        obtain ⟨v₂, u₂, hv₂, hu₂, hadj₂, he₂⟩ := exists_boundary_edge_of_walk W₂ hpS hqS
        have he_ne : s(v₁, u₁) ≠ s(v₂, u₂) := fun h ↦ hdisj _ he₁ (h ▸ he₂)
        have hmem₁ : u₁ ∈ (G.neighborFinset v₁).filter (· ∉ S) :=
          Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v₁ u₁).mpr hadj₁, hu₁⟩
        have hmem₂ : u₂ ∈ (G.neighborFinset v₂).filter (· ∉ S) :=
          Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v₂ u₂).mpr hadj₂, hu₂⟩
        have hge2 : (2 : ℤ) ≤ ∑ v ∈ S, (outDeg v : ℤ) := by
          rcases eq_or_ne v₁ v₂ with rfl | hv_ne
          · have hu_ne : u₁ ≠ u₂ := fun hu_eq ↦ he_ne (hu_eq ▸ rfl)
            have hcard2 : 2 ≤ outDeg v₁ := Finset.one_lt_card.mpr ⟨u₁, hmem₁, u₂, hmem₂, hu_ne⟩
            have hle := Finset.single_le_sum (f := fun v ↦ (outDeg v : ℤ))
              (fun _ _ ↦ Nat.cast_nonneg _) hv₁
            omega
          · have h1 : (1 : ℤ) ≤ (outDeg v₁ : ℤ) := by
              exact_mod_cast Finset.card_pos.mpr ⟨u₁, hmem₁⟩
            have h2 : (1 : ℤ) ≤ (outDeg v₂ : ℤ) := by
              exact_mod_cast Finset.card_pos.mpr ⟨u₂, hmem₂⟩
            have hpair : (outDeg v₁ : ℤ) + (outDeg v₂ : ℤ) ≤ ∑ v ∈ S, (outDeg v : ℤ) := by
              rw [← Finset.sum_pair (f := fun v ↦ (outDeg v : ℤ)) hv_ne]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ Nat.cast_nonneg _
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hv₁
              · exact (Finset.mem_singleton.mp hx') ▸ hv₂
            linarith
        linarith
      · have hD_sum : ∑ v ∈ S, D v = 0 := Finset.sum_eq_zero fun v hvS ↦ by
          have hvq : v ≠ q := fun h ↦ hqS (h ▸ hvS)
          have hvp : v ≠ p := fun h ↦ hpS (h ▸ hvS)
          simp [D, Pi.single_eq_of_ne hvq, Pi.single_eq_of_ne hvp]
        obtain ⟨v₀, hv₀⟩ := hS
        obtain ⟨W₀⟩ := hG.preconnected v₀ q
        obtain ⟨v₁, u₁, hv₁, hu₁, hadj₁, _⟩ := exists_boundary_edge_of_walk W₀ hv₀ hqS
        have hmem₁ : u₁ ∈ (G.neighborFinset v₁).filter (· ∉ S) :=
          Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v₁ u₁).mpr hadj₁, hu₁⟩
        have h1 : (1 : ℤ) ≤ (outDeg v₁ : ℤ) := by exact_mod_cast Finset.card_pos.mpr ⟨u₁, hmem₁⟩
        have hle := Finset.single_le_sum (f := fun v ↦ (outDeg v : ℤ))
          (fun _ _ ↦ Nat.cast_nonneg _) hv₁
        linarith
    by_contra hnot; push Not at hnot; linarith [Finset.sum_nonneg hnot]

private def internalChainFromZero {n : ℕ} (k : Fin n → ℕ) (i : Fin n) :
    (d : ℕ) → (hd : d < k i - 2) →
      (hingeGraph k).Walk (cycleInternal i ⟨0, by omega⟩) (cycleInternal i ⟨d, hd⟩)
  | 0, _ => .nil
  | d + 1, hd => (internalChainFromZero k i d (by omega)).append (.cons (by simp) .nil)

private lemma hingeX_not_mem_support_internalChainFromZero {n : ℕ} (k : Fin n → ℕ) (i : Fin n) :
    ∀ (d : ℕ) (hd : d < k i - 2),
      (hingeX : HingeVertex k) ∉ (internalChainFromZero k i d hd).support
  | 0, _ => by simp [internalChainFromZero]
  | d + 1, hd => by
    rw [internalChainFromZero, SimpleGraph.Walk.support_append]
    simp [hingeX_not_mem_support_internalChainFromZero k i d (by omega)]

private def firstInternalToHingeYWalk {n : ℕ} (k : Fin n → ℕ) (i : Fin n) (hi : 3 ≤ k i) :
    (hingeGraph k).Walk (firstInternal (k := k) i hi) hingeY :=
  have hadjY : (hingeGraph k).Adj (cycleInternal i ⟨k i - 3, by omega⟩) hingeY := by
    rw [hingeGraph_adj_inr_hingeY]; dsimp; omega
  ((internalChainFromZero k i (k i - 3) (by omega)).append (.cons hadjY .nil)).copy
    (firstInternal_def i hi).symm rfl

private lemma hingeX_not_mem_support_firstInternalToHingeYWalk {n : ℕ} (k : Fin n → ℕ)
    (i : Fin n) (hi : 3 ≤ k i) :
    (hingeX : HingeVertex k) ∉ (firstInternalToHingeYWalk k i hi).support := by
  rw [firstInternalToHingeYWalk, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_append]
  simp [hingeX_not_mem_support_internalChainFromZero k i (k i - 3) (by omega)]

/-- For `1 ≤ n` and cycle lengths `∀ i, 3 ≤ k i`, the shared-edge divisor `hingeDelta k` is
`hingeY`-reduced on `hingeGraph k`. -/
theorem isQReduced_hingeDelta {n : ℕ} {k : Fin n → ℕ} (hn : 1 ≤ n) (hk : ∀ i, 3 ≤ k i) :
    (hingeGraph k).IsQReduced hingeY (hingeDelta k) := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hi₀ : 3 ≤ k i₀ := hk i₀
  let W₁ : (hingeGraph k).Walk hingeX hingeY := .cons hingeGraph_adj_hingeX_hingeY .nil
  let W₂ : (hingeGraph k).Walk hingeX hingeY :=
    .cons (hingeGraph_adj_hingeX_firstInternal i₀ hi₀) (firstInternalToHingeYWalk k i₀ hi₀)
  rw [hingeDelta_def]
  refine isQReduced_single_sub_single_of_edgeDisjoint_walks (hingeGraph_connected k) W₁ W₂ ?_
  intro e he₁ he₂
  rw [show e = s(hingeX, hingeY) by simpa [W₁] using he₁] at he₂
  simp only [W₂, SimpleGraph.Walk.edges_cons, List.mem_cons] at he₂
  rcases he₂ with hhd | htl
  · rcases Sym2.eq_iff.mp hhd with ⟨_, h⟩ | ⟨h, _⟩
    · exact hingeY_ne_firstInternal i₀ hi₀ h
    · exact hingeX_ne_firstInternal i₀ hi₀ h
  · exact hingeX_not_mem_support_firstInternalToHingeYWalk k i₀ hi₀
      (mem_support_of_mem_edges htl (Sym2.mem_mk_left hingeX hingeY))

/-- For any cycle `i` with `3 ≤ k i`, the cycle-adjacent divisor `hingeEpsilon k i hi` is
`hingeX`-reduced on `hingeGraph k`. -/
theorem isQReduced_hingeEpsilon {n : ℕ} {k : Fin n → ℕ} (i : Fin n) (hi : 3 ≤ k i) :
    (hingeGraph k).IsQReduced hingeX (hingeEpsilon k i hi) := by
  let W₁ : (hingeGraph k).Walk (firstInternal i hi) hingeX :=
    .cons (hingeGraph_adj_firstInternal_hingeX i hi) .nil
  let W₂ : (hingeGraph k).Walk (firstInternal i hi) hingeX :=
    (firstInternalToHingeYWalk k i hi).append (.cons hingeGraph_adj_hingeY_hingeX .nil)
  rw [hingeEpsilon_def]
  refine isQReduced_single_sub_single_of_edgeDisjoint_walks (hingeGraph_connected k) W₁ W₂ ?_
  intro e he₁ he₂
  rw [show e = s(firstInternal i hi, hingeX) by simpa [W₁] using he₁] at he₂
  simp only [W₂, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
    SimpleGraph.Walk.edges_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he₂
  rcases he₂ with hchain | hxy
  · exact hingeX_not_mem_support_firstInternalToHingeYWalk k i hi
      (mem_support_of_mem_edges hchain (Sym2.mem_mk_right (firstInternal i hi) hingeX))
  · rcases Sym2.eq_iff.mp hxy with ⟨h, _⟩ | ⟨h, _⟩
    · exact firstInternal_ne_hingeY i hi h
    · exact firstInternal_ne_hingeX i hi h

/-- For cycles `i, j` with `3 ≤ k i` and `3 ≤ k j`, the inter-cycle divisor
`hingeEta k i j hi hj` is `firstInternal j hj`-reduced on `hingeGraph k`. -/
theorem isQReduced_hingeEta {n : ℕ} {k : Fin n → ℕ} (i j : Fin n) (hi : 3 ≤ k i) (hj : 3 ≤ k j) :
    (hingeGraph k).IsQReduced (firstInternal j hj) (hingeEta k i j hi hj) := by
  let W₁ : (hingeGraph k).Walk (firstInternal i hi) (firstInternal j hj) :=
    .cons (hingeGraph_adj_firstInternal_hingeX i hi)
      (.cons (hingeGraph_adj_hingeX_firstInternal j hj) .nil)
  let W₂ : (hingeGraph k).Walk (firstInternal i hi) (firstInternal j hj) :=
    (firstInternalToHingeYWalk k i hi).append (firstInternalToHingeYWalk k j hj).reverse
  rw [hingeEta_def]
  refine isQReduced_single_sub_single_of_edgeDisjoint_walks (hingeGraph_connected k) W₁ W₂ ?_
  intro e he₁ he₂
  have hx_mem : (hingeX : HingeVertex k) ∈ e := by
    simp only [W₁, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false] at he₁
    rcases he₁ with rfl | rfl
    · exact Sym2.mem_mk_right _ _
    · exact Sym2.mem_mk_left _ _
  have hx_supp : (hingeX : HingeVertex k) ∈ W₂.support := mem_support_of_mem_edges he₂ hx_mem
  simp only [W₂, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_reverse,
    List.mem_append] at hx_supp
  rcases hx_supp with hi_supp | hj_supp
  · exact hingeX_not_mem_support_firstInternalToHingeYWalk k i hi hi_supp
  · exact hingeX_not_mem_support_firstInternalToHingeYWalk k j hj
      (List.mem_reverse.mp (List.mem_of_mem_tail hj_supp))

/-- Consecutive inter-cycle basis divisors `hingeEtaAdj k hk r` are `q`-reduced on `hingeGraph k`.
-/
theorem isQReduced_hingeEtaAdj {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 3 ≤ k i) (r : Fin (n - 1)) :
    (hingeGraph k).IsQReduced (firstInternal ⟨r.val + 1, by omega⟩ (hk _)) (hingeEtaAdj k hk r) :=
  hingeEtaAdj_def k hk r ▸
    isQReduced_hingeEta ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩ (hk _) (hk _)

end Papers.arxiv_2210_01793
