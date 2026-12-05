module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay Bhattiprolu, Euiwoong Lee, and Madhur
   Tulsiani, "Separating the NP-Hardness of the Grothendieck Problem from the Little-Grothendieck
   Problem", lipics-itcs-2022-22, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.22. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_itcs_2022_22.ConsistencySubspace
public import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Davie–Reeds Grothendieck Reduction and Exact Polynomial-Time Matrix Construction (Section 3.1)

This module formalizes Section 3.1 of Bhattiprolu–Lee–Tulsiani (ITCS 2022):
- The Davie–Reeds linear operator `davieReedsOp lam g` (`A = F_1* P F_1 - λ I`) on `H_E^{⊕ V}` and
  its bilinear form identity (Eq. 5).
- The exact executable rational matrix `grothendieckMatrix R L lam g : Cslib.LinearAlgebra.RatTable`
  computed in polynomial time via exact rational Bareiss elimination (`ratKernelBasis`, `ratSolve`)
  on the stacked consistency-and-orthogonality linear system `[C; B] p = [0; B e_j]`.
- The exact scaling identity relating `ratTableGrothendieckNorm (grothendieckMatrix R L lam g)` to
  `(g.vertices * 2^R) · max_{f, h ∈ {±1}} ⟨f, A h⟩`.
- The multi-tape Turing machine polynomial-time certificate `isPolyTime_grothendieckMatrix`.

## Main definitions

* `Papers.lipics_itcs_2022_22.davieReedsOp`: operator `A = F_1* P F_1 - λ I` on `H_E^{⊕ V}`.
* `Papers.lipics_itcs_2022_22.grothendieckMatrix`: executable rational matrix of `A` scaled by
  `g.vertices * 2^R`.

## Main results

* `Papers.lipics_itcs_2022_22.innerConcatHE_davieReedsOp`: Equation (5).
* `Papers.lipics_itcs_2022_22.ratTableGrothendieckNorm_grothendieckMatrix`: exact Grothendieck
  norm correspondence between `grothendieckMatrix` and `davieReedsOp`.
* `Papers.lipics_itcs_2022_22.isPolyTime_grothendieckMatrix`: multi-tape TM polynomial-time
  computability for fixed `R, L, lam`.
-/

public section

namespace Papers.lipics_itcs_2022_22

open Finset Cslib.BitString Cslib.LinearAlgebra Cslib.PCP.Encoded Turing.MultiTapeTM
open scoped BigOperators Matrix

/-! ### Analytical Davie–Reeds Operator `A = F_1* P F_1 - λ I` (Eq. (5)) -/

/-- The Davie–Reeds linear operator `A = F_1* P F_1 - λ I` acting on `H_E^{⊕ V}`. -/
noncomputable def davieReedsOp {R L : ℕ} (lam : ℝ) (g : SmoothLabelCover R L)
    (h : Fin g.vertices → (Fin R → Bool) → ℝ) : Fin g.vertices → (Fin R → Bool) → ℝ :=
  concatF1Adj (consistencyProj g (concatF1 h)) - lam • h

/-- Pointwise evaluation of `davieReedsOp lam g h`. -/
theorem davieReedsOp_apply {R L : ℕ} (lam : ℝ) (g : SmoothLabelCover R L)
    (h : Fin g.vertices → (Fin R → Bool) → ℝ) (v : Fin g.vertices) (x : Fin R → Bool) :
    davieReedsOp lam g h v x =
      ∑ j : Fin R, consistencyProj g (concatF1 h) v j * signVal (x j) - lam * h v x := by
  unfold davieReedsOp
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, concatF1Adj_apply, linearFourierAdj_apply]

/-- **Equation (5)**: bilinear form of the Davie–Reeds operator:
`⟨f, A h⟩_{H_E^{⊕ V}} = ⟨F_1 f, P F_1 h⟩_{(H_F^1)^{⊕ V}} - λ ⟨f, h⟩_{H_E^{⊕ V}}`. -/
theorem innerConcatHE_davieReedsOp {R L : ℕ} (lam : ℝ) (g : SmoothLabelCover R L)
    (f h : Fin g.vertices → (Fin R → Bool) → ℝ) :
    innerConcatHE f (davieReedsOp lam g h) =
      innerConcatHF1 (concatF1 f) (consistencyProj g (concatF1 h)) - lam * innerConcatHE f h := by
  unfold davieReedsOp
  rw [innerConcatHE_sub_right, innerConcatHE_smul_right, innerConcatHE_concatF1Adj]

/-- Self-adjointness of `davieReedsOp lam g`: `⟨f, A h⟩ = ⟨h, A f⟩`. -/
theorem innerConcatHE_davieReedsOp_comm {R L : ℕ} (lam : ℝ) (g : SmoothLabelCover R L)
    (f h : Fin g.vertices → (Fin R → Bool) → ℝ) :
    innerConcatHE f (davieReedsOp lam g h) = innerConcatHE h (davieReedsOp lam g f) := by
  rw [innerConcatHE_davieReedsOp, innerConcatHE_davieReedsOp, innerConcatHF1_comm,
    innerConcatHF1_consistencyProj_left, innerConcatHE_comm]

/-! ### Computable Bit-Vector Equivalence `Fin (2 ^ R) ≃ (Fin R → Bool)` -/

private def bitVecOfFin (R : ℕ) (k : Fin (2 ^ R)) : Fin R → Bool :=
  fun i => k.val.testBit i.val

private def natOfBits : (R : ℕ) → (Fin R → Bool) → ℕ
  | 0, _ => 0
  | R + 1, x => (if x 0 then 1 else 0) + 2 * natOfBits R (fun i => x i.succ)

private lemma natOfBits_lt (R : ℕ) (x : Fin R → Bool) : natOfBits R x < 2 ^ R := by
  induction R with
  | zero => simp [natOfBits]
  | succ R ih =>
    simp only [natOfBits, pow_succ']
    have hlt := ih (fun i => x i.succ)
    cases x 0 <;> simp <;> omega

private lemma testBit_natOfBits (R : ℕ) (x : Fin R → Bool) (i : Fin R) :
    (natOfBits R x).testBit i.val = x i := by
  induction R with
  | zero => exact Fin.elim0 i
  | succ R ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [natOfBits, Fin.val_zero, Nat.testBit_zero]
      cases x 0 <;> simp
    · simp only [natOfBits, Fin.val_succ, Nat.testBit_succ]
      have hdiv : ((if x 0 then 1 else 0) + 2 * natOfBits R (fun k => x k.succ)) / 2 =
          natOfBits R (fun k => x k.succ) := by
        cases x 0 <;> simp; omega
      rw [hdiv]
      exact ih (fun k => x k.succ) j

private lemma natOfBits_bitVecOfFin (R : ℕ) (k : Fin (2 ^ R)) :
    natOfBits R (bitVecOfFin R k) = k.val := by
  induction R with
  | zero =>
    have hk : k.val < 2 ^ 0 := k.2
    simp only [pow_zero] at hk
    simp only [natOfBits]
    omega
  | succ R ih =>
    have hlt : k.val / 2 < 2 ^ R := by
      have hk : k.val < 2 ^ R * 2 := by simpa [pow_succ] using k.2
      omega
    have hrec : natOfBits R (fun i : Fin R => (k.val / 2).testBit i.val) = k.val / 2 :=
      ih ⟨k.val / 2, hlt⟩
    dsimp only [natOfBits, bitVecOfFin, Fin.val_zero, Fin.val_succ]
    simp only [Nat.testBit_succ, hrec, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one k.val with h | h <;> simp [h] <;> omega

private def bitVecEquiv (R : ℕ) : Fin (2 ^ R) ≃ (Fin R → Bool) where
  toFun := bitVecOfFin R
  invFun x := ⟨natOfBits R x, natOfBits_lt R x⟩
  left_inv k := Fin.ext (natOfBits_bitVecOfFin R k)
  right_inv x := funext fun i => testBit_natOfBits R x i

private def signValQ (b : Bool) : ℚ := if b then -1 else 1

private lemma cast_signValQ (b : Bool) : (signValQ b : ℝ) = signVal b := by
  cases b <;> simp [signValQ, Cslib.BitString.signVal]

/-! ### Exact Rational Construction of the Consistency Projector and Davie–Reeds Matrix -/

private def edgeConstraintRow (R L n : ℕ)
    (e : Edge ((Fin R → Fin L) × (Fin R → Fin L))) (i : Fin L) : List ℚ :=
  (List.range n).flatMap fun w =>
    (List.finRange R).map fun j =>
      (if w == e.src && e.constraint.1 j == i then (1 : ℚ) else 0) -
      (if w == e.dst && e.constraint.2 j == i then (1 : ℚ) else 0)

/-- The `(|E| · L) × (n · R)` rational linear-constraint table defining `consistencySubspace g`. -/
def consistencyConstraintTable (R L : ℕ) (g : SmoothLabelCover R L) : RatTable :=
  ⟨g.edges.length * L, g.vertices * R,
    g.edges.flatMap fun e => (List.finRange L).map fun i => edgeConstraintRow R L g.vertices e i⟩

/-- Stacked consistency-and-orthogonality matrix `[C; B]` for computing the orthogonal projector
onto `ker C`. -/
def consistencyProjSystemMatrix (R L : ℕ) (g : SmoothLabelCover R L) : RatTable :=
  let C := consistencyConstraintTable R L g
  let B := ratKernelBasis C
  ⟨C.numRows + B.length, C.numCols, C.rows ++ B⟩

/-- Column list of the exact rational orthogonal projector `P` onto `consistencySubspace g`, where
column `col` is computed via `ratSolve` on `[C; B] p = [0; B e_col]`. -/
def consistencyProjCols (R L : ℕ) (g : SmoothLabelCover R L) : List (List ℚ) :=
  let C := consistencyConstraintTable R L g
  let B := ratKernelBasis C
  let Aproj : RatTable := ⟨C.numRows + B.length, C.numCols, C.rows ++ B⟩
  (List.range C.numCols).map fun col =>
    let rhs : List ℚ := List.replicate C.numRows (0 : ℚ) ++ B.map (fun row => row.getD col 0)
    (ratSolve ⟨Aproj, rhs⟩).solution.getD []

/-- Exact `(n · 2^R) × (n · 2^R)` rational matrix of the Davie–Reeds operator
`A = F_1* P F_1 - λ I` (scaled by `n · 2^R` so that its Grothendieck norm equals
`(n · 2^R) · max_{f, h ∈ {±1}} ⟨f, A h⟩`). -/
def grothendieckMatrix (R L : ℕ) (lam : ℚ) (g : SmoothLabelCover R L) : RatTable :=
  let Pcols := consistencyProjCols R L g
  let n := g.vertices
  let N := n * 2 ^ R
  let rows : List (List ℚ) :=
    (List.range n).flatMap fun u =>
      (List.finRange (2 ^ R)).map fun x =>
        (List.range n).flatMap fun v =>
          (List.finRange (2 ^ R)).map fun y =>
            ((1 : ℚ) / ((2 ^ R : ℕ) : ℚ)) *
              ((List.finRange R).map fun i =>
                ((List.finRange R).map fun j =>
                  ((Pcols.getD (v * R + j.val) []).getD (u * R + i.val) 0) *
                    signValQ (x.val.testBit i.val) * signValQ (y.val.testBit j.val)).sum).sum -
            (if u == v && x == y then lam else 0)
  ⟨N, N, rows⟩

/-- Row count of `grothendieckMatrix R L lam g`. -/
theorem grothendieckMatrix_numRows (R L : ℕ) (lam : ℚ) (g : SmoothLabelCover R L) :
    (grothendieckMatrix R L lam g).numRows = g.vertices * 2 ^ R := by rfl

/-- Column count of `grothendieckMatrix R L lam g`. -/
theorem grothendieckMatrix_numCols (R L : ℕ) (lam : ℚ) (g : SmoothLabelCover R L) :
    (grothendieckMatrix R L lam g).numCols = g.vertices * 2 ^ R := by rfl

/-! ### Helper Lemmas on List.getD, FlatMap Indexing, and Matrix Casts -/

private lemma list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private lemma list_getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma list_getD_append_right {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ}
    (hi : l₁.length ≤ i) : (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private lemma getD_flatMap_range {α : Type*} (n k : ℕ) (f : ℕ → List α)
    (hf : ∀ i < n, (f i).length = k) (d : α) {u j : ℕ} (hu : u < n) (hj : j < k) :
    ((List.range n).flatMap f).getD (u * k + j) d = (f u).getD j d := by
  induction n generalizing u with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hlen : ((List.range n).flatMap f).length = n * k := by
      rw [List.length_flatMap]
      have hmap : ((List.range n).map fun i => (f i).length) = List.replicate n k := by
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
        exact hf i (by simp at hi1; omega)
      rw [hmap, List.sum_replicate, smul_eq_mul]
    by_cases hun : u < n
    · have hlt : u * k + j < ((List.range n).flatMap f).length := by rw [hlen]; nlinarith
      rw [list_getD_append_left _ _ _ hlt]
      exact ih (fun i hi => hf i (by omega)) hun
    · have hu_eq : u = n := by omega
      subst hu_eq
      rw [list_getD_append_right _ _ _ (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left]

private lemma getD_flatMap_list {α β : Type*} (l : List α) (k : ℕ) (f : α → List β)
    (hf : ∀ a ∈ l, (f a).length = k) (d : β) {u j : ℕ} (hu : u < l.length) (hj : j < k) :
    (l.flatMap f).getD (u * k + j) d = (f l[u]).getD j d := by
  induction l generalizing u with
  | nil => simp at hu
  | cons a as ih =>
    simp only [List.flatMap_cons]
    have hfa : (f a).length = k := hf a (List.mem_cons_self ..)
    cases u with
    | zero =>
      simp only [zero_mul, zero_add, List.getElem_cons_zero]
      exact list_getD_append_left _ _ _ (by omega)
    | succ u' =>
      simp only [List.getElem_cons_succ]
      have hge : (f a).length ≤ (u' + 1) * k + j := by rw [hfa]; nlinarith
      rw [list_getD_append_right _ _ _ hge, hfa]
      have hsub : (u' + 1) * k + j - k = u' * k + j := by rw [Nat.add_mul, one_mul]; omega
      rw [hsub]
      exact ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) (by simpa using hu)

private lemma length_flatMap_const {α β : Type*} (l : List α) (k : ℕ) (f : α → List β)
    (hf : ∀ a ∈ l, (f a).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hf a (List.mem_cons_self ..), ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)),
      Nat.add_mul, one_mul, add_comm]

private lemma length_edgeConstraintRow (R L n : ℕ)
    (e : Edge ((Fin R → Fin L) × (Fin R → Fin L))) (i : Fin L) :
    (edgeConstraintRow R L n e i).length = n * R := by
  unfold edgeConstraintRow
  rw [length_flatMap_const _ R _ (fun _ _ => by simp), List.length_range]

private lemma consistencyConstraintTable_wellFormed (R L : ℕ) (g : SmoothLabelCover R L) :
    (consistencyConstraintTable R L g).WellFormed := by
  refine ⟨?_, ?_⟩
  · simp only [consistencyConstraintTable]
    exact length_flatMap_const g.edges L _ (fun _ _ => by simp)
  · intro row hrow
    simp only [consistencyConstraintTable, List.mem_flatMap, List.mem_map, List.mem_finRange,
      true_and] at hrow
    rcases hrow with ⟨e, _, i, rfl⟩
    exact length_edgeConstraintRow R L g.vertices e i

private lemma consistencyConstraintTable_entry {R L : ℕ} (g : SmoothLabelCover R L)
    {k : ℕ} (hk : k < g.edges.length) (i : Fin L) {w : ℕ} (hw : w < g.vertices) (j : Fin R) :
    (consistencyConstraintTable R L g).entry (k * L + i.val) (w * R + j.val) =
      (if w = g.edges[k].src ∧ g.edges[k].constraint.1 j = i then (1 : ℚ) else 0) -
      (if w = g.edges[k].dst ∧ g.edges[k].constraint.2 j = i then (1 : ℚ) else 0) := by
  unfold Cslib.RowTable.entry consistencyConstraintTable
  dsimp only
  rw [getD_flatMap_list g.edges L _ (fun _ _ => by simp) [] hk i.2]
  conv_lhs =>
    arg 1; rw [list_getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  unfold edgeConstraintRow
  rw [getD_flatMap_range g.vertices R _ (fun _ _ => by simp) 0 hw j.2]
  rw [list_getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  simp only [beq_iff_eq, Bool.and_eq_true, Fin.cast_mk, Fin.eta]

/-! ### Gram Invertibility and Real-Rational Kernel Bridge -/

private lemma gram_mulVec_injective {k N : ℕ} (B : Matrix (Fin k) (Fin N) ℚ)
    (hli : LinearIndependent ℚ B) :
    Function.Injective (B * Bᵀ).mulVecLin := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro c hc
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec] at hc
  have h0 : dotProduct c (B *ᵥ (Bᵀ *ᵥ c)) = 0 := by rw [hc, dotProduct_zero]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at h0
  have hsum : ∑ j : Fin N, (Bᵀ *ᵥ c) j ^ 2 = 0 := by simpa [dotProduct, sq] using h0
  have hzero : Bᵀ *ᵥ c = 0 := by
    funext j
    have hj : (Bᵀ *ᵥ c) j ^ 2 = 0 := by
      have hle := Finset.single_le_sum (f := fun j : Fin N => (Bᵀ *ᵥ c) j ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      linarith [sq_nonneg ((Bᵀ *ᵥ c) j)]
    exact sq_eq_zero_iff.mp hj
  have hcomb : ∑ a : Fin k, c a • B a = 0 := by
    funext j
    have hj := congrFun hzero j
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hj
  exact funext (Fintype.linearIndependent_iff.mp hli c hcomb)

private lemma gram_det_ne_zero {k N : ℕ} (B : Matrix (Fin k) (Fin N) ℚ)
    (hli : LinearIndependent ℚ B) : (B * Bᵀ).det ≠ 0 := by
  have hinj := gram_mulVec_injective B hli
  have hbij : Function.Bijective (B * Bᵀ).mulVecLin :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (Fin k → ℚ) ≃ₗ[ℚ] (Fin k → ℚ) := LinearEquiv.ofBijective _ hbij
  let Minv : Matrix (Fin k) (Fin k) ℚ := LinearMap.toMatrix' e.symm.toLinearMap
  have hprod : Minv * (B * Bᵀ) = 1 := by
    ext i j
    calc (Minv * (B * Bᵀ)) i j
        = ((Minv * (B * Bᵀ)) *ᵥ Pi.single j 1) i := by rw [Matrix.mulVec_single_one]; rfl
      _ = (Minv *ᵥ ((B * Bᵀ) *ᵥ Pi.single j 1)) i := by rw [Matrix.mulVec_mulVec]
      _ = (e.symm.toLinearMap ((B * Bᵀ) *ᵥ Pi.single j 1)) i :=
          congrFun (LinearMap.toMatrix'_mulVec e.symm.toLinearMap _) i
      _ = (Pi.single j 1 : Fin k → ℚ) i := congrFun (e.symm_apply_apply (Pi.single j 1)) i
      _ = (1 : Matrix (Fin k) (Fin k) ℚ) i j := by simp [Matrix.one_apply, Pi.single_apply]
  intro hdet
  have h1 := congrArg Matrix.det hprod
  rw [Matrix.det_mul, hdet, mul_zero, Matrix.det_one] at h1
  exact zero_ne_one h1

private lemma map_mulVec_surjective_of_li {k N : ℕ} (B : Matrix (Fin k) (Fin N) ℚ)
    (hli : LinearIndependent ℚ B) :
    Function.Surjective (B.map (Rat.cast : ℚ → ℝ)).mulVecLin := by
  set BR := B.map (Rat.cast : ℚ → ℝ)
  have hG_det : (BR * BRᵀ).det ≠ 0 := by
    have hmap : BR * BRᵀ = (Rat.castHom ℝ).mapMatrix (B * Bᵀ) := by
      ext i j
      simp only [BR, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
        RingHom.mapMatrix_apply, Rat.coe_castHom, Rat.cast_sum, Rat.cast_mul]
    rw [hmap, ← RingHom.map_det]
    exact Rat.cast_ne_zero.mpr (gram_det_ne_zero B hli)
  have hunit : IsUnit (BR * BRᵀ).det := isUnit_iff_ne_zero.mpr hG_det
  intro y
  refine ⟨BRᵀ *ᵥ ((BR * BRᵀ)⁻¹ *ᵥ y), ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

private lemma linearIndependent_map_of_li {k N : ℕ} (B : Matrix (Fin k) (Fin N) ℚ)
    (hli : LinearIndependent ℚ B) :
    LinearIndependent ℝ (B.map (Rat.cast : ℚ → ℝ)) := by
  set BR : Matrix (Fin k) (Fin N) ℝ := B.map (Rat.cast : ℚ → ℝ)
  change LinearIndependent ℝ (fun i => BR i)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hBT : BRᵀ *ᵥ c = 0 := by
    funext j
    have hj := congrFun hc j
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hj
  have hG : (BR * BRᵀ) *ᵥ c = 0 := by rw [← Matrix.mulVec_mulVec, hBT, Matrix.mulVec_zero]
  have hG_det : (BR * BRᵀ).det ≠ 0 := by
    have hmap : BR * BRᵀ = (Rat.castHom ℝ).mapMatrix (B * Bᵀ) := by
      ext i j
      simp only [BR, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
        RingHom.mapMatrix_apply, Rat.coe_castHom, Rat.cast_sum, Rat.cast_mul]
    rw [hmap, ← RingHom.map_det]
    exact Rat.cast_ne_zero.mpr (gram_det_ne_zero B hli)
  have hunit : IsUnit (BR * BRᵀ).det := isUnit_iff_ne_zero.mpr hG_det
  have hc0 : c = 0 := by
    have := congrArg (fun v => (BR * BRᵀ)⁻¹ *ᵥ v) hG
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
  exact fun i => congrFun hc0 i

private lemma ker_map_eq_span_kernelBasis (C : RatTable) :
    let B := ratKernelBasis C
    Submodule.span ℝ (Set.range fun a : Fin B.length =>
      (fun j : Fin C.numCols => ((B[a.val].getD j.val 0 : ℚ) : ℝ))) =
    LinearMap.ker (C.toMatrix.map (Rat.cast : ℚ → ℝ)).mulVecLin := by
  intro B
  have hspec := rationalElim_spec C
  set res := rationalElim C
  have hB_eq : B = res.kernelBasis := rfl
  have hrank : res.pivotRows.length = res.rank := hspec.2.2.2.2.2.1
  have hker_len : res.kernelBasis.length = C.numCols - res.rank := hspec.2.2.2.2.2.2.2.2.2.2.1
  have hrow_li := hspec.2.2.2.2.2.2.2.2.1
  have hker_li := hspec.2.2.2.2.2.2.2.2.2.2.2.1
  have hker_span := hspec.2.2.2.2.2.2.2.2.2.2.2.2
  let Bmat : Matrix (Fin B.length) (Fin C.numCols) ℚ := fun a j => B[a.val].getD j.val 0
  let Rmat : Matrix (Fin res.pivotRows.length) (Fin C.numCols) ℚ :=
    fun a => C.toMatrix ⟨res.pivotRows[a.val],
      (bareissElim_inv (clearDenoms_wellFormed C)).row_lt _ (List.getElem_mem _)⟩
  -- 1. span ℝ (range Bmat_R) ≤ ker C_R
  have hle_ker : Submodule.span ℝ (Set.range (Bmat.map (Rat.cast : ℚ → ℝ))) ≤
      LinearMap.ker (C.toMatrix.map (Rat.cast : ℚ → ℝ)).mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have hmemQ : Bmat a ∈ LinearMap.ker C.toMatrix.mulVecLin := by
      rw [← hker_span]; exact Submodule.subset_span ⟨a, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hmemQ
    ext i
    have hi := congrFun hmemQ i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at hi ⊢
    simpa [Rat.cast_sum, Rat.cast_mul] using congrArg (Rat.cast : ℚ → ℝ) hi
  -- 2. ker C_R ≤ ker Rmat_R
  have hker_le_R : LinearMap.ker (C.toMatrix.map (Rat.cast : ℚ → ℝ)).mulVecLin ≤
      LinearMap.ker (Rmat.map (Rat.cast : ℚ → ℝ)).mulVecLin := by
    intro u hu
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hu ⊢
    ext a
    exact congrFun hu ⟨res.pivotRows[a.val],
      (bareissElim_inv (clearDenoms_wellFormed C)).row_lt _ (List.getElem_mem _)⟩
  -- 3. finrank (span ℝ (range Bmat_R)) = B.length = N - r = finrank (ker Rmat_R)
  have hB_li_R : LinearIndependent ℝ (Bmat.map (Rat.cast : ℚ → ℝ)) :=
    linearIndependent_map_of_li Bmat hker_li
  have hfin_span : Module.finrank ℝ (Submodule.span ℝ (Set.range (Bmat.map (Rat.cast : ℚ → ℝ)))) =
      B.length := by
    rw [finrank_span_eq_card hB_li_R, Fintype.card_fin]
  have hR_surj : Function.Surjective (Rmat.map (Rat.cast : ℚ → ℝ)).mulVecLin :=
    map_mulVec_surjective_of_li Rmat hrow_li
  have hfin_Rker : Module.finrank ℝ (LinearMap.ker (Rmat.map (Rat.cast : ℚ → ℝ)).mulVecLin) =
      C.numCols - res.rank := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (Rmat.map (Rat.cast : ℚ → ℝ)).mulVecLin
    have hcod : Module.finrank ℝ (LinearMap.range (Rmat.map (Rat.cast : ℚ → ℝ)).mulVecLin) =
        res.rank := by
      rw [LinearMap.range_eq_top.mpr hR_surj, finrank_top, Module.finrank_fin_fun, hrank]
    rw [hcod, Module.finrank_fin_fun] at hrn
    omega
  have hfin_eq : Module.finrank ℝ (LinearMap.ker (Rmat.map (Rat.cast : ℚ → ℝ)).mulVecLin) ≤
      Module.finrank ℝ (Submodule.span ℝ (Set.range (Bmat.map (Rat.cast : ℚ → ℝ)))) := by
    rw [hfin_Rker, hfin_span, hB_eq, hker_len]
  have hspan_eq_Rker : Submodule.span ℝ (Set.range (Bmat.map (Rat.cast : ℚ → ℝ))) =
      LinearMap.ker (Rmat.map (Rat.cast : ℚ → ℝ)).mulVecLin :=
    Submodule.eq_of_le_of_finrank_le (hle_ker.trans hker_le_R) hfin_eq
  exact le_antisymm hle_ker (hker_le_R.trans hspan_eq_Rker.symm.le)

/-! ### Exact Correspondence Between `consistencyProjCols` and `consistencyProj` -/

private def flatIdx (n R : ℕ) : Fin n × Fin R ≃ Fin (n * R) where
  toFun p := ⟨p.1.val * R + p.2.val, by have h1 := p.1.2; have h2 := p.2.2; nlinarith⟩
  invFun k :=
    have hR : 0 < R := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at k; exact Fin.elim0 k
    have hk : k.val < R * n := by have := k.2; nlinarith
    (⟨k.val / R, Nat.div_lt_of_lt_mul hk⟩, ⟨k.val % R, Nat.mod_lt _ hR⟩)
  left_inv p := by
    have hR : 0 < R := Nat.pos_of_ne_zero fun h => by rw [h] at p; exact Fin.elim0 p.2
    ext
    · dsimp only; rw [mul_comm p.1.val R, Nat.mul_add_div hR, Nat.div_eq_of_lt p.2.2, add_zero]
    · dsimp only; rw [mul_comm p.1.val R, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
  right_inv k := by
    have hR : 0 < R := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at k; exact Fin.elim0 k
    apply Fin.ext
    dsimp only
    rw [mul_comm (k.val / R), Nat.div_add_mod]

private lemma mem_consistencySubspace_iff_ker {R L : ℕ} {g : SmoothLabelCover R L}
    (hwf : g.WellFormed) (w : Fin g.vertices → Fin R → ℝ) :
    w ∈ consistencySubspace g ↔
      (fun k : Fin (g.vertices * R) =>
        w ((flatIdx g.vertices R).symm k).1 ((flatIdx g.vertices R).symm k).2) ∈
      LinearMap.ker
        ((consistencyConstraintTable R L g).toMatrix.map (Rat.cast : ℚ → ℝ)).mulVecLin := by
  set C := consistencyConstraintTable R L g
  set wvec : Fin C.numCols → ℝ := fun k =>
    w ((flatIdx g.vertices R).symm k).1 ((flatIdx g.vertices R).symm k).2
  have hrow_eval (k : ℕ) (hk : k < g.edges.length) (i : Fin L) :
      ((C.toMatrix.map (Rat.cast : ℚ → ℝ)) *ᵥ wvec) ⟨k * L + i.val, by
        dsimp only [C, consistencyConstraintTable]; nlinarith [i.2]⟩ =
      (∑ j ∈ Finset.univ.filter (fun j : Fin R => g.edges[k].constraint.1 j = i),
          w ⟨g.edges[k].src, (hwf.2.2 _ (List.getElem_mem hk)).1⟩ j) -
      (∑ j ∈ Finset.univ.filter (fun j : Fin R => g.edges[k].constraint.2 j = i),
          w ⟨g.edges[k].dst, (hwf.2.2 _ (List.getElem_mem hk)).2⟩ j) := by
    have ⟨hu, hv⟩ := hwf.2.2 g.edges[k] (List.getElem_mem hk)
    rw [Matrix.mulVec, dotProduct]
    have hsum : ∑ col : Fin C.numCols,
          (C.toMatrix.map (Rat.cast : ℚ → ℝ))
            ⟨k * L + i.val, by dsimp only [C, consistencyConstraintTable]; nlinarith [i.2]⟩ col *
            wvec col =
        ∑ p : Fin g.vertices × Fin R,
          ((C.entry (k * L + i.val) (p.1.val * R + p.2.val) : ℚ) : ℝ) * w p.1 p.2 := by
      refine Fintype.sum_equiv (flatIdx g.vertices R).symm _ _ fun col => ?_
      have hcol : col.val = ((flatIdx g.vertices R).symm col).1.val * R +
          ((flatIdx g.vertices R).symm col).2.val :=
        (congrArg Fin.val ((flatIdx g.vertices R).apply_symm_apply col)).symm
      change ((C.entry (k * L + i.val) col.val : ℚ) : ℝ) * wvec col = _
      rw [hcol]
    rw [hsum, Fintype.sum_prod_type]
    have hterm (u' : Fin g.vertices) (j : Fin R) :
        ((C.entry (k * L + i.val) (u'.val * R + j.val) : ℚ) : ℝ) * w u' j =
        (if u' = ⟨g.edges[k].src, hu⟩ ∧ g.edges[k].constraint.1 j = i then w u' j else 0) -
        (if u' = ⟨g.edges[k].dst, hv⟩ ∧ g.edges[k].constraint.2 j = i then w u' j else 0) := by
      rw [consistencyConstraintTable_entry g hk i u'.2 j]
      have hsrc : (u'.val = g.edges[k].src) ↔ (u' = ⟨g.edges[k].src, hu⟩) := by simp [Fin.ext_iff]
      have hdst : (u'.val = g.edges[k].dst) ↔ (u' = ⟨g.edges[k].dst, hv⟩) := by simp [Fin.ext_iff]
      simp only [hsrc, hdst, Rat.cast_sub, sub_mul]
      congr 1 <;> split_ifs <;> simp
    simp_rw [hterm, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single ⟨g.edges[k].src, hu⟩]
      · simp
      · intro u' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single ⟨g.edges[k].dst, hv⟩]
      · simp
      · intro u' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  constructor
  · intro hw
    change wvec ∈ LinearMap.ker (C.toMatrix.map (Rat.cast : ℚ → ℝ)).mulVecLin
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext row
    have hrow_lt : row.val < g.edges.length * L := row.2
    have hL : 0 < L := by
      by_contra h0
      have hL0 : L = 0 := by omega
      have hmul : g.edges.length * L = 0 := by nlinarith
      omega
    have hk : row.val / L < g.edges.length :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact row.2)
    have hrow_eq : row = ⟨(row.val / L) * L + (row.val % L), by
        dsimp only [C, consistencyConstraintTable]
        rw [mul_comm (row.val / L), Nat.div_add_mod]; exact row.2⟩ := by
      apply Fin.ext; dsimp only; rw [mul_comm (row.val / L), Nat.div_add_mod]
    rw [hrow_eq]
    have heval := hrow_eval (row.val / L) hk ⟨row.val % L, Nat.mod_lt _ hL⟩
    rw [heval, Pi.zero_apply, sub_eq_zero]
    have ⟨hu, hv⟩ := hwf.2.2 _ (List.getElem_mem hk)
    exact hw g.edges[row.val / L] (List.getElem_mem hk) hu hv ⟨row.val % L, Nat.mod_lt _ hL⟩
  · intro hker e he hu hv i
    change wvec ∈ LinearMap.ker (C.toMatrix.map (Rat.cast : ℚ → ℝ)).mulVecLin at hker
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hker
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    have h0 := congrFun hker ⟨k * L + i.val, by
      dsimp only [C, consistencyConstraintTable]; nlinarith [i.2]⟩
    rw [hrow_eval k hk i, Pi.zero_apply, sub_eq_zero] at h0
    exact h0

private lemma consistencyProjCols_entry_eq {R L : ℕ} {g : SmoothLabelCover R L} (hwf : g.WellFormed)
    (u v : Fin g.vertices) (i j : Fin R) :
    (((consistencyProjCols R L g).getD (v.val * R + j.val) []).getD (u.val * R + i.val) 0 : ℝ) =
      consistencyProj g (fun v' j' => if v' = v ∧ j' = j then 1 else 0) u i := by
  set C := consistencyConstraintTable R L g
  set B := ratKernelBasis C
  set Aproj : RatTable := ⟨C.numRows + B.length, C.numCols, C.rows ++ B⟩
  set col : Fin C.numCols := flatIdx g.vertices R (v, j)
  set rhs : List ℚ := List.replicate C.numRows (0 : ℚ) ++ B.map (fun row => row.getD col.val 0)
  have hCwf := consistencyConstraintTable_wellFormed R L g
  have hCr : C.rows.length = C.numRows := hCwf.1
  have hspec := rationalElim_spec C
  have hker_li := hspec.2.2.2.2.2.2.2.2.2.2.2.1
  have hker_span := hspec.2.2.2.2.2.2.2.2.2.2.2.2
  let Bmat : Matrix (Fin B.length) (Fin C.numCols) ℚ := fun a c => B[a.val].getD c.val 0
  have hAproj_row (r : Fin Aproj.numRows) (c : Fin Aproj.numCols) :
      Aproj.toMatrix r c =
        if hr : r.val < C.numRows then C.toMatrix ⟨r.val, hr⟩ c
        else Bmat ⟨r.val - C.numRows, by have := r.2; dsimp only [Aproj] at this; omega⟩ c := by
    rw [Cslib.RowTable.toMatrix_apply, Cslib.RowTable.entry]
    dsimp only [Aproj]
    split_ifs with hr
    · rw [list_getD_append_left _ _ _ (by rw [hCr]; exact hr)]
      rfl
    · rw [list_getD_append_right _ _ _ (by rw [hCr]; omega), hCr]
      have hlt : r.val - C.numRows < B.length := by have := r.2; dsimp only [Aproj] at this; omega
      rw [list_getD_eq_getElem _ _ hlt]
  have hrhs_val (r : Fin Aproj.numRows) :
      rhs.getD r.val 0 =
        if hr : r.val < C.numRows then 0
        else Bmat ⟨r.val - C.numRows, by have := r.2; dsimp only [Aproj] at this; omega⟩ col := by
    dsimp only [rhs]
    split_ifs with hr
    · rw [list_getD_append_left _ _ _ (by simp [hr]), list_getD_eq_getElem _ _ (by simp [hr]),
        List.getElem_replicate]
    · rw [list_getD_append_right _ _ _ (by simp; omega), List.length_replicate]
      have hlt : r.val - C.numRows < B.length := by have := r.2; dsimp only [Aproj] at this; omega
      rw [list_getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map]
  -- 2. Prove existence of a rational solution to Aproj *ᵥ p = rhs via Gram matrix Bmat * Bmatᵀ
  have hex_sol : ∃ p : Fin Aproj.numCols → ℚ,
      Aproj.toMatrix *ᵥ p = fun r : Fin Aproj.numRows => rhs.getD r.val 0 := by
    have hinj := gram_mulVec_injective Bmat hker_li
    have hsurj := LinearMap.injective_iff_surjective.mp hinj
    obtain ⟨c_vec, hc_vec⟩ := hsurj (fun a : Fin B.length => Bmat a col)
    refine ⟨Bmatᵀ *ᵥ c_vec, ?_⟩
    ext r
    rw [Matrix.mulVec, dotProduct, hrhs_val r]
    split_ifs with hr
    · have hmem : Bmatᵀ *ᵥ c_vec ∈ LinearMap.ker C.toMatrix.mulVecLin := by
        rw [← hker_span]
        have heq : Bmatᵀ *ᵥ c_vec = ∑ a : Fin B.length, c_vec a • Bmat a := by
          funext t; simp [Matrix.mulVec, dotProduct, mul_comm]
        rw [heq]
        exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hmem
      have h0 := congrFun hmem ⟨r.val, hr⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0
      simpa only [hAproj_row r, hr, ↓reduceDIte, Matrix.mulVec, dotProduct] using h0
    · have ha : r.val - C.numRows < B.length := by have := r.2; dsimp only [Aproj] at this; omega
      have hrow : ∑ t : Fin Aproj.numCols, Aproj.toMatrix r t * (Bmatᵀ *ᵥ c_vec) t =
          (Bmat *ᵥ (Bmatᵀ *ᵥ c_vec)) ⟨r.val - C.numRows, ha⟩ := by
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [hAproj_row r, hr, ↓reduceDIte]
      rw [hrow, Matrix.mulVec_mulVec]
      exact congrFun hc_vec ⟨r.val - C.numRows, ha⟩
  -- 3. Apply ratSolve_spec to get exact rational solution pList
  have hsolve := ratSolve_spec ⟨Aproj, rhs⟩
  have hnot_none : (ratSolve ⟨Aproj, rhs⟩).solution ≠ none := by
    intro hnone; exact (hsolve.2.mp hnone) hex_sol
  obtain ⟨pList, hpList⟩ := Option.ne_none_iff_exists'.mp hnot_none
  have ⟨_, hAp⟩ := hsolve.1 pList hpList
  let pQ : Fin C.numCols → ℚ := fun c => pList.getD c.val 0
  let z : Fin g.vertices → Fin R → ℝ := fun u' i' => (pQ (flatIdx g.vertices R (u', i')) : ℝ)
  -- 4. Verify z ∈ consistencySubspace g
  have hz_mem : z ∈ consistencySubspace g := by
    rw [mem_consistencySubspace_iff_ker hwf]
    change (C.toMatrix.map (Rat.cast : ℚ → ℝ)) *ᵥ
      (fun k => z ((flatIdx g.vertices R).symm k).1 ((flatIdx g.vertices R).symm k).2) = 0
    ext r
    have h0 := congrFun hAp ⟨r.val, by dsimp only [Aproj]; omega⟩
    rw [hrhs_val] at h0
    simp only [r.2, ↓reduceDIte] at h0
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at h0 ⊢
    have hEq : ∑ c : Fin C.numCols, (C.toMatrix r c : ℝ) *
        z ((flatIdx g.vertices R).symm c).1 ((flatIdx g.vertices R).symm c).2 =
        ((∑ c : Fin C.numCols, C.toMatrix r c * pQ c : ℚ) : ℝ) := by
      rw [Rat.cast_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      let c' : Fin (g.vertices * R) := c
      have hc_eq : (flatIdx g.vertices R) ((flatIdx g.vertices R).symm c') = c' :=
        (flatIdx g.vertices R).apply_symm_apply c'
      simp only [z, Rat.cast_mul, Prod.mk.eta]
      congr 2; exact congrArg pQ hc_eq
    rw [hEq]
    have hC0 : ∑ c : Fin C.numCols, C.toMatrix r c * pQ c = 0 := by
      simpa only [hAproj_row ⟨r.val, by dsimp only [Aproj]; omega⟩, r.2, ↓reduceDIte, pQ] using h0
    rw [hC0, Rat.cast_zero]
  -- 5. Verify orthogonality (e_{v, j} - z) ⊥ consistencySubspace g via ker_map_eq_span_kernelBasis
  let e_vj : Fin g.vertices → Fin R → ℝ := fun v' j' => if v' = v ∧ j' = j then 1 else 0
  have horth : ∀ w ∈ consistencySubspace g, innerConcatHF1 (e_vj - z) w = 0 := by
    intro w hw
    have hw_ker : (fun c : Fin C.numCols =>
        w ((flatIdx g.vertices R).symm c).1 ((flatIdx g.vertices R).symm c).2) ∈
        Submodule.span ℝ (Set.range fun a : Fin B.length =>
          (fun c : Fin C.numCols => (Bmat a c : ℝ))) := by
      rw [ker_map_eq_span_kernelBasis C]
      exact (mem_consistencySubspace_iff_ker hwf w).mp hw
    have hdot_zero : ∀ uvec ∈ Submodule.span ℝ (Set.range fun a : Fin B.length =>
        (fun c : Fin C.numCols => (Bmat a c : ℝ))),
        ∑ c : Fin C.numCols, ((if c = col then (1 : ℝ) else 0) - (pQ c : ℝ)) * uvec c = 0 := by
      intro uvec huvec
      refine Submodule.span_induction ?_ ?_ ?_ ?_ huvec
      · rintro _ ⟨a, rfl⟩
        have hBa := congrFun hAp ⟨C.numRows + a.val, by dsimp only [Aproj]; omega⟩
        have hnotlt : ¬ C.numRows + a.val < C.numRows := by omega
        have hsub : C.numRows + a.val - C.numRows = a.val := by omega
        rw [hrhs_val] at hBa
        simp only [hnotlt, ↓reduceDIte] at hBa
        have hBa' : ∑ c : Fin C.numCols, Bmat a c * pQ c = Bmat a col := by
          simpa only [Matrix.mulVec, dotProduct, hAproj_row, hnotlt, ↓reduceDIte, hsub, pQ]
            using hBa
        have hcast := congrArg (Rat.cast : ℚ → ℝ) hBa'
        simp only [Rat.cast_sum, Rat.cast_mul] at hcast
        simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hcomm : ∑ c : Fin C.numCols, (pQ c : ℝ) * (Bmat a c : ℝ) =
            ∑ c : Fin C.numCols, (Bmat a c : ℝ) * (pQ c : ℝ) :=
          Finset.sum_congr rfl fun c _ => mul_comm _ _
        rw [hcomm, hcast, sub_self]
      · simp
      · intro x y _ _ hx hy
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
      · intro r x _ hx
        simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc]
        calc ∑ c : Fin C.numCols, ((if c = col then (1 : ℝ) else 0) - (pQ c : ℝ)) * r * x c
            = r * ∑ c : Fin C.numCols, ((if c = col then (1 : ℝ) else 0) - (pQ c : ℝ)) * x c := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
          _ = 0 := by rw [hx, mul_zero]
    have hsum0 := hdot_zero _ hw_ker
    have : Nonempty (Fin g.vertices) := ⟨⟨0, hwf.1⟩⟩
    rw [innerConcatHF1_eq_expect, Fintype.expect_eq_sum_div_card]
    refine div_eq_zero_iff.mpr (Or.inl ?_)
    have hrew : ∑ u' : Fin g.vertices, innerHF1 ((e_vj - z) u') (w u') =
        ∑ c : Fin C.numCols, ((if c = col then (1 : ℝ) else 0) - (pQ c : ℝ)) *
          w ((flatIdx g.vertices R).symm c).1 ((flatIdx g.vertices R).symm c).2 := by
      simp_rw [innerHF1_eq_sum]
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (flatIdx g.vertices R) _ _ fun p => ?_
      simp only [Pi.sub_apply, e_vj, z, Prod.mk.eta, Equiv.symm_apply_apply]
      have hiff : (p.1 = v ∧ p.2 = j) ↔ (flatIdx g.vertices R p = col) := by
        dsimp only [col]
        rw [Equiv.apply_eq_iff_eq, Prod.ext_iff]
      simp only [hiff]
      rfl
    rw [hrew, hsum0]
  have hproj_eq : consistencyProj g e_vj = z := consistencyProj_unique hwf.1 hz_mem horth
  rw [hproj_eq]
  have hcol_lt : v.val * R + j.val < C.numCols := (flatIdx g.vertices R (v, j)).2
  have hget : (consistencyProjCols R L g).getD (v.val * R + j.val) [] = pList := by
    unfold consistencyProjCols
    dsimp only
    have hlt_len : v.val * R + j.val <
        ((List.range (consistencyConstraintTable R L g).numCols).map fun col =>
          let rhs : List ℚ := List.replicate (consistencyConstraintTable R L g).numRows (0 : ℚ) ++
            (ratKernelBasis (consistencyConstraintTable R L g)).map (fun row => row.getD col 0)
          (ratSolve ⟨⟨(consistencyConstraintTable R L g).numRows +
            (ratKernelBasis (consistencyConstraintTable R L g)).length,
            (consistencyConstraintTable R L g).numCols,
            (consistencyConstraintTable R L g).rows ++
              ratKernelBasis (consistencyConstraintTable R L g)⟩,
            rhs⟩).solution.getD []).length := by
      rw [List.length_map, List.length_range]; exact hcol_lt
    rw [list_getD_eq_getElem _ _ hlt_len, List.getElem_map, List.getElem_range]
    change (ratSolve ⟨Aproj, rhs⟩).solution.getD [] = pList
    rw [hpList, Option.getD_some]
  rw [hget]
  rfl

/-! ### Exact Grothendieck Norm Bridge (`ratTableGrothendieckNorm_grothendieckMatrix`) -/

private lemma grothendieckMatrix_entry {R L : ℕ} (lam : ℚ) (g : SmoothLabelCover R L)
    (u v : Fin g.vertices) (x y : Fin (2 ^ R)) :
    (grothendieckMatrix R L lam g).entry (u.val * 2 ^ R + x.val) (v.val * 2 ^ R + y.val) =
      ((1 : ℚ) / ((2 ^ R : ℕ) : ℚ)) *
        (∑ i : Fin R, ∑ j : Fin R,
          (((consistencyProjCols R L g).getD (v.val * R + j.val) []).getD (u.val * R + i.val) 0) *
            signValQ (x.val.testBit i.val) * signValQ (y.val.testBit j.val)) -
      (if u = v ∧ x = y then lam else 0) := by
  unfold Cslib.RowTable.entry grothendieckMatrix
  dsimp only
  rw [getD_flatMap_range g.vertices (2 ^ R) _ (fun _ _ => by simp) [] u.2 x.2]
  conv_lhs =>
    arg 1; rw [list_getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  rw [getD_flatMap_range g.vertices (2 ^ R) _ (fun _ _ => by simp) 0 v.2 y.2]
  rw [list_getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
  simp_rw [← Fin.sum_univ_def]
  simp only [Fin.cast_mk, Fin.eta]
  congr 1
  simp only [Bool.and_eq_true, beq_iff_eq, Fin.ext_iff]

private def prodBitEquiv (n R : ℕ) : (Fin n × (Fin R → Bool)) ≃ Fin (n * 2 ^ R) :=
  (Equiv.prodCongr (Equiv.refl (Fin n)) (bitVecEquiv R).symm).trans (flatIdx n (2 ^ R))

private lemma dotProduct_grothendieckMatrix {R L : ℕ} (lam : ℚ) {g : SmoothLabelCover R L}
    (hwf : g.WellFormed) (f h : Fin g.vertices → (Fin R → Bool) → ℝ) :
    let M := (grothendieckMatrix R L lam g).toMatrix.map (Rat.cast : ℚ → ℝ)
    let fv : Fin (grothendieckMatrix R L lam g).numRows → ℝ :=
      fun idx => f ((prodBitEquiv g.vertices R).symm idx).1 ((prodBitEquiv g.vertices R).symm idx).2
    let hv : Fin (grothendieckMatrix R L lam g).numCols → ℝ :=
      fun idx => h ((prodBitEquiv g.vertices R).symm idx).1 ((prodBitEquiv g.vertices R).symm idx).2
    dotProduct fv (M *ᵥ hv) =
      ((g.vertices * 2 ^ R : ℕ) : ℝ) * innerConcatHE f (davieReedsOp (lam : ℝ) g h) := by
  intro M fv hv
  have : Nonempty (Fin g.vertices) := ⟨⟨0, hwf.1⟩⟩
  have h2R_pos : (0 : ℝ) < ((2 ^ R : ℕ) : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (g.vertices : ℝ) := Nat.cast_pos.mpr hwf.1
  have hsum1 : dotProduct fv (M *ᵥ hv) =
      ∑ p : Fin g.vertices × (Fin R → Bool), ∑ q : Fin g.vertices × (Fin R → Bool),
        f p.1 p.2 * (((grothendieckMatrix R L lam g).entry
          (p.1.val * 2 ^ R + ((bitVecEquiv R).symm p.2).val)
          (q.1.val * 2 ^ R + ((bitVecEquiv R).symm q.2).val) : ℚ) : ℝ) * h q.1 q.2 := by
    rw [dotProduct]
    refine Fintype.sum_equiv (prodBitEquiv g.vertices R).symm _ _ fun idx => ?_
    change fv idx * (∑ idx2, M idx idx2 * hv idx2) = _
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (prodBitEquiv g.vertices R).symm _ _ fun idx2 => ?_
    have h1 : ((prodBitEquiv g.vertices R).symm idx).1.val * 2 ^ R +
        ((bitVecEquiv R).symm ((prodBitEquiv g.vertices R).symm idx).2).val = idx.val :=
      congrArg Fin.val ((prodBitEquiv g.vertices R).apply_symm_apply idx)
    have h2 : ((prodBitEquiv g.vertices R).symm idx2).1.val * 2 ^ R +
        ((bitVecEquiv R).symm ((prodBitEquiv g.vertices R).symm idx2).2).val = idx2.val :=
      congrArg Fin.val ((prodBitEquiv g.vertices R).apply_symm_apply idx2)
    rw [h1, h2]
    change f ((prodBitEquiv g.vertices R).symm idx).1 ((prodBitEquiv g.vertices R).symm idx).2 *
      ((((grothendieckMatrix R L lam g).entry idx.val idx2.val : ℚ) : ℝ) *
        h ((prodBitEquiv g.vertices R).symm idx2).1 ((prodBitEquiv g.vertices R).symm idx2).2) = _
    ring
  rw [hsum1]
  have hentry (p q : Fin g.vertices × (Fin R → Bool)) :
      (((grothendieckMatrix R L lam g).entry
        (p.1.val * 2 ^ R + ((bitVecEquiv R).symm p.2).val)
        (q.1.val * 2 ^ R + ((bitVecEquiv R).symm q.2).val) : ℚ) : ℝ) =
      (1 / ((2 ^ R : ℕ) : ℝ)) *
        (∑ i : Fin R, ∑ j : Fin R,
          consistencyProj g (fun v' j' => if v' = q.1 ∧ j' = j then 1 else 0) p.1 i *
            signVal (p.2 i) * signVal (q.2 j)) -
      (if p = q then (lam : ℝ) else 0) := by
    rw [grothendieckMatrix_entry]
    push_cast
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [consistencyProjCols_entry_eq hwf p.1 q.1 i j, cast_signValQ, cast_signValQ]
      have hx : (((bitVecEquiv R).symm p.2).val.testBit i.val) = p.2 i :=
        congrFun ((bitVecEquiv R).apply_symm_apply p.2) i
      have hy : (((bitVecEquiv R).symm q.2).val.testBit j.val) = q.2 j :=
        congrFun ((bitVecEquiv R).apply_symm_apply q.2) j
      rw [hx, hy]
    · have hpq : (p.1 = q.1 ∧ (bitVecEquiv R).symm p.2 = (bitVecEquiv R).symm q.2) ↔ p = q := by
        rw [Equiv.apply_eq_iff_eq, Prod.ext_iff]
      simp only [hpq]
      split_ifs <;> simp
  simp_rw [hentry, mul_sub, sub_mul, Finset.sum_sub_distrib]
  rw [innerConcatHE_davieReedsOp, mul_sub]
  congr 1
  · have hlin_proj : consistencyProj g (concatF1 h) =
        ∑ qv : Fin g.vertices, ∑ j : Fin R,
          concatF1 h qv j • consistencyProj g (fun v' j' => if v' = qv ∧ j' = j then 1 else 0) := by
      have hdecomp : concatF1 h =
          ∑ qv : Fin g.vertices, ∑ j : Fin R,
            concatF1 h qv j • (fun v' j' => if v' = qv ∧ j' = j then (1 : ℝ) else 0) := by
        funext v' j'
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single v']
        · rw [Finset.sum_eq_single j']
          · simp
          · intro j _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro qv _ hne
          refine Finset.sum_eq_zero fun j _ => by simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      conv_lhs => rw [hdecomp]
      simp only [map_sum, map_smul]
    have hfourier_sum (fn : (Fin R → Bool) → ℝ) (i : Fin R) :
        ∑ x : Fin R → Bool, fn x * signVal (x i) = ((2 ^ R : ℕ) : ℝ) * linearFourier fn i := by
      rw [linearFourier_apply, fourierCoeff, Fintype.expect_eq_sum_div_card, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, mul_div_cancel₀ _ h2R_pos.ne']
      refine Finset.sum_congr rfl fun x _ => by rw [chi_singleton]
    have hL : ∑ p : Fin g.vertices × (Fin R → Bool), ∑ q : Fin g.vertices × (Fin R → Bool),
        f p.1 p.2 * ((1 / ((2 ^ R : ℕ) : ℝ)) *
          (∑ i : Fin R, ∑ j : Fin R,
            consistencyProj g (fun v' j' => if v' = q.1 ∧ j' = j then 1 else 0) p.1 i *
              signVal (p.2 i) * signVal (q.2 j))) * h q.1 q.2 =
        ((2 ^ R : ℕ) : ℝ) * ∑ u : Fin g.vertices, ∑ i : Fin R,
          concatF1 f u i * consistencyProj g (concatF1 h) u i := by
      simp_rw [Fintype.sum_prod_type]
      calc ∑ u : Fin g.vertices, ∑ x : Fin R → Bool, ∑ v : Fin g.vertices, ∑ y : Fin R → Bool,
              f u x * ((1 / ((2 ^ R : ℕ) : ℝ)) *
                (∑ i : Fin R, ∑ j : Fin R,
                  consistencyProj g (fun v' j' => if v' = v ∧ j' = j then 1 else 0) u i *
                    signVal (x i) * signVal (y j))) * h v y
          = (1 / ((2 ^ R : ℕ) : ℝ)) * ∑ u : Fin g.vertices, ∑ i : Fin R,
              (∑ x : Fin R → Bool, f u x * signVal (x i)) *
              (∑ v : Fin g.vertices, ∑ j : Fin R,
                consistencyProj g (fun v' j' => if v' = v ∧ j' = j then 1 else 0) u i *
                  (∑ y : Fin R → Bool, h v y * signVal (y j))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            have hinner_u : ∑ x : Fin R → Bool, ∑ v : Fin g.vertices, ∑ y : Fin R → Bool,
                f u x * ((1 / ((2 ^ R : ℕ) : ℝ)) *
                  (∑ i : Fin R, ∑ j : Fin R,
                    consistencyProj g (fun v' j' => if v' = v ∧ j' = j then 1 else 0) u i *
                      signVal (x i) * signVal (y j))) * h v y =
              ∑ i : Fin R, ∑ x : Fin R → Bool, ∑ v : Fin g.vertices, ∑ j : Fin R,
                ∑ y : Fin R → Bool,
                  (1 / ((2 ^ R : ℕ) : ℝ)) * (f u x * signVal (x i)) *
                    (consistencyProj g (fun v' j' => if v' = v ∧ j' = j then 1 else 0) u i *
                      (h v y * signVal (y j))) := by
              have hperX (x : Fin R → Bool) :
                  ∑ v : Fin g.vertices, ∑ y : Fin R → Bool,
                    f u x * ((1 / ((2 ^ R : ℕ) : ℝ)) *
                      (∑ i : Fin R, ∑ j : Fin R,
                        consistencyProj g (fun v' j' => if v' = v ∧ j' = j then 1 else 0) u i *
                          signVal (x i) * signVal (y j))) * h v y =
                  ∑ i : Fin R, ∑ v : Fin g.vertices, ∑ j : Fin R, ∑ y : Fin R → Bool,
                    (1 / ((2 ^ R : ℕ) : ℝ)) * (f u x * signVal (x i)) *
                      (consistencyProj g (fun v' j' => if v' = v ∧ j' = j then 1 else 0) u i *
                        (h v y * signVal (y j))) := by
                have hdist : ∀ v y,
                    f u x * ((1 / ((2 ^ R : ℕ) : ℝ)) *
                      (∑ i : Fin R, ∑ j : Fin R,
                        consistencyProj g (fun v' j' => if v' = v ∧ j' = j then 1 else 0) u i *
                          signVal (x i) * signVal (y j))) * h v y =
                    ∑ i : Fin R, ∑ j : Fin R,
                      (1 / ((2 ^ R : ℕ) : ℝ)) * (f u x * signVal (x i)) *
                        (consistencyProj g (fun v' j' => if v' = v ∧ j' = j then 1 else 0) u i *
                          (h v y * signVal (y j))) := fun v y => by
                  simp_rw [Finset.mul_sum, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
                simp_rw [hdist]
                conv_lhs => arg 2; ext v; rw [Finset.sum_comm]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ =>
                  Finset.sum_comm
              simp_rw [hperX]
              exact Finset.sum_comm
            rw [hinner_u, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hpull : ∑ x : Fin R → Bool, ∑ v : Fin g.vertices, ∑ j : Fin R, ∑ y : Fin R → Bool,
                (1 / ((2 ^ R : ℕ) : ℝ)) * (f u x * signVal (x i)) *
                  (consistencyProj g (fun v' j' => if v' = v ∧ j' = j then 1 else 0) u i *
                    (h v y * signVal (y j))) =
              (1 / ((2 ^ R : ℕ) : ℝ)) * ((∑ x : Fin R → Bool, f u x * signVal (x i)) *
                (∑ v : Fin g.vertices, ∑ j : Fin R,
                  consistencyProj g (fun v' j' => if v' = v ∧ j' = j then 1 else 0) u i *
                    (∑ y : Fin R → Bool, h v y * signVal (y j)))) := by
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => by ring
            exact hpull
        _ = (1 / ((2 ^ R : ℕ) : ℝ)) * ∑ u : Fin g.vertices, ∑ i : Fin R,
              (((2 ^ R : ℕ) : ℝ) * concatF1 f u i) *
              (((2 ^ R : ℕ) : ℝ) * consistencyProj g (concatF1 h) u i) := by
            congr 1
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ => ?_
            rw [hfourier_sum (f u) i, ← concatF1_apply]
            congr 1
            simp_rw [hfourier_sum, ← concatF1_apply]
            rw [hlin_proj]
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ => by ring
        _ = ((2 ^ R : ℕ) : ℝ) * ∑ u : Fin g.vertices, ∑ i : Fin R,
              concatF1 f u i * consistencyProj g (concatF1 h) u i := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by field_simp [h2R_pos.ne']
    rw [hL, innerConcatHF1_eq_expect, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    simp_rw [innerHF1_eq_sum]
    push_cast
    field_simp [hn_pos.ne']
  · have hdiag : ∑ p : Fin g.vertices × (Fin R → Bool), ∑ q : Fin g.vertices × (Fin R → Bool),
        f p.1 p.2 * (if p = q then (lam : ℝ) else 0) * h q.1 q.2 =
        (lam : ℝ) * ∑ u : Fin g.vertices, ∑ x : Fin R → Bool, f u x * h u x := by
      have h1 (p : Fin g.vertices × (Fin R → Bool)) :
          ∑ q : Fin g.vertices × (Fin R → Bool),
            f p.1 p.2 * (if p = q then (lam : ℝ) else 0) * h q.1 q.2 =
          (lam : ℝ) * (f p.1 p.2 * h p.1 p.2) := by
        rw [Finset.sum_eq_single p]
        · simp; ring
        · intro q _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1, ← Finset.mul_sum, Fintype.sum_prod_type]
    rw [hdiag, innerConcatHE_eq_expect, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    have hinner (u : Fin g.vertices) :
        innerHE (f u) (h u) = (∑ x : Fin R → Bool, f u x * h u x) / ((2 ^ R : ℕ) : ℝ) := by
      rw [innerHE_eq_expect, Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
    simp_rw [hinner, ← Finset.sum_div]
    push_cast
    field_simp [hn_pos.ne', h2R_pos.ne']

/-- **Exact Grothendieck Norm Scaling Identity**: for any well-formed `g : SmoothLabelCover R L`,
`ratTableGrothendieckNorm (grothendieckMatrix R L lam g)` equals `(g.vertices * 2^R)` times the
maximum of `⟨f, davieReedsOp lam g h⟩` over `±1`-valued `f, h`. -/
theorem ratTableGrothendieckNorm_grothendieckMatrix {R L : ℕ} (lam : ℚ)
    {g : SmoothLabelCover R L} (hwf : g.WellFormed) :
    ratTableGrothendieckNorm (grothendieckMatrix R L lam g) =
      ((g.vertices * 2 ^ R : ℕ) : ℝ) *
        (Finset.univ.sup' Finset.univ_nonempty
          fun p : (Fin g.vertices → (Fin R → Bool) → Bool) ×
                  (Fin g.vertices → (Fin R → Bool) → Bool) =>
            innerConcatHE (fun v x => signVal (p.1 v x))
              (davieReedsOp (lam : ℝ) g (fun v x => signVal (p.2 v x)))) := by
  rw [ratTableGrothendieckNorm_eq, grothendieckNorm_eq_sSup_pmOne]
  have hscale_nn : (0 : ℝ) ≤ ((g.vertices * 2 ^ R : ℕ) : ℝ) := Nat.cast_nonneg _
  set M := (grothendieckMatrix R L lam g).toMatrix.map (Rat.cast : ℚ → ℝ)
  set F : (Fin g.vertices → (Fin R → Bool) → Bool) ×
          (Fin g.vertices → (Fin R → Bool) → Bool) → ℝ :=
    fun q => innerConcatHE (fun v x => signVal (q.1 v x))
      (davieReedsOp (lam : ℝ) g (fun v x => signVal (q.2 v x)))
  set S : Set ℝ := { r : ℝ | ∃ (s : Fin (grothendieckMatrix R L lam g).numCols → ℝ)
      (t : Fin (grothendieckMatrix R L lam g).numRows → ℝ),
      (∀ j, s j = 1 ∨ s j = -1) ∧ (∀ i, t i = 1 ∨ t i = -1) ∧ r = dotProduct t (M *ᵥ s) }
  have hmem_of_bool (q : (Fin g.vertices → (Fin R → Bool) → Bool) ×
      (Fin g.vertices → (Fin R → Bool) → Bool)) :
      ((g.vertices * 2 ^ R : ℕ) : ℝ) * F q ∈ S := by
    let f : Fin g.vertices → (Fin R → Bool) → ℝ := fun v x => signVal (q.1 v x)
    let h : Fin g.vertices → (Fin R → Bool) → ℝ := fun v x => signVal (q.2 v x)
    refine ⟨fun idx => h ((prodBitEquiv g.vertices R).symm idx).1
        ((prodBitEquiv g.vertices R).symm idx).2,
      fun idx => f ((prodBitEquiv g.vertices R).symm idx).1
        ((prodBitEquiv g.vertices R).symm idx).2, ?_, ?_, ?_⟩
    · intro idx
      cases hq : q.2 ((prodBitEquiv g.vertices R).symm idx).1
          ((prodBitEquiv g.vertices R).symm idx).2 <;>
        simp [h, hq, Cslib.BitString.signVal]
    · intro idx
      cases hq : q.1 ((prodBitEquiv g.vertices R).symm idx).1
          ((prodBitEquiv g.vertices R).symm idx).2 <;>
        simp [f, hq, Cslib.BitString.signVal]
    · exact (dotProduct_grothendieckMatrix lam hwf f h).symm
  have hle_sup : ∀ r ∈ S, r ≤ ((g.vertices * 2 ^ R : ℕ) : ℝ) *
      Finset.univ.sup' Finset.univ_nonempty F := by
    rintro r ⟨s, t, hs, ht, rfl⟩
    let fb : Fin g.vertices → (Fin R → Bool) → Bool :=
      fun v x => decide (t (prodBitEquiv g.vertices R (v, x)) = -1)
    let hb : Fin g.vertices → (Fin R → Bool) → Bool :=
      fun v x => decide (s (prodBitEquiv g.vertices R (v, x)) = -1)
    have hteq : (fun idx : Fin (grothendieckMatrix R L lam g).numRows =>
        signVal (fb ((prodBitEquiv g.vertices R).symm idx).1
          ((prodBitEquiv g.vertices R).symm idx).2)) = t := by
      funext idx
      let idx' : Fin (g.vertices * 2 ^ R) := idx
      have hidx : (prodBitEquiv g.vertices R)
          (((prodBitEquiv g.vertices R).symm idx').1, ((prodBitEquiv g.vertices R).symm idx').2) =
          idx' := by
        rw [Prod.mk.eta, Equiv.apply_symm_apply]
      dsimp only [fb]
      change signVal (decide (t ((prodBitEquiv g.vertices R)
        (((prodBitEquiv g.vertices R).symm idx').1,
          ((prodBitEquiv g.vertices R).symm idx').2)) = -1)) = t idx
      rw [hidx]
      rcases ht idx with h1 | h1
      · simp [idx', h1, Cslib.BitString.signVal]; norm_num
      · simp [idx', h1, Cslib.BitString.signVal]
    have hseq : (fun idx : Fin (grothendieckMatrix R L lam g).numCols =>
        signVal (hb ((prodBitEquiv g.vertices R).symm idx).1
          ((prodBitEquiv g.vertices R).symm idx).2)) = s := by
      funext idx
      let idx' : Fin (g.vertices * 2 ^ R) := idx
      have hidx : (prodBitEquiv g.vertices R)
          (((prodBitEquiv g.vertices R).symm idx').1, ((prodBitEquiv g.vertices R).symm idx').2) =
          idx' := by
        rw [Prod.mk.eta, Equiv.apply_symm_apply]
      dsimp only [hb]
      change signVal (decide (s ((prodBitEquiv g.vertices R)
        (((prodBitEquiv g.vertices R).symm idx').1,
          ((prodBitEquiv g.vertices R).symm idx').2)) = -1)) = s idx
      rw [hidx]
      rcases hs idx with h1 | h1
      · simp [idx', h1, Cslib.BitString.signVal]; norm_num
      · simp [idx', h1, Cslib.BitString.signVal]
    have hdot := dotProduct_grothendieckMatrix lam hwf
      (fun v x => signVal (fb v x)) (fun v x => signVal (hb v x))
    rw [hteq, hseq] at hdot
    rw [hdot]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' F (Finset.mem_univ (fb, hb))) hscale_nn
  refine le_antisymm ?_ ?_
  · exact csSup_le ⟨_, hmem_of_bool (fun _ _ => false, fun _ _ => false)⟩ hle_sup
  · obtain ⟨q, _, hq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty F
    rw [hq]
    exact le_csSup ⟨_, hle_sup⟩ (hmem_of_bool q)

/-- Lower bound on `ratTableGrothendieckNorm (grothendieckMatrix R L lam g)` from any `±1`-valued
pair `(f, h)`. -/
theorem mul_innerConcatHE_le_ratTableGrothendieckNorm {R L : ℕ} (lam : ℚ)
    {g : SmoothLabelCover R L} (hwf : g.WellFormed)
    {f h : Fin g.vertices → (Fin R → Bool) → ℝ}
    (hf : ∀ v x, f v x = 1 ∨ f v x = -1) (hh : ∀ v x, h v x = 1 ∨ h v x = -1) :
    ((g.vertices * 2 ^ R : ℕ) : ℝ) * innerConcatHE f (davieReedsOp (lam : ℝ) g h) ≤
      ratTableGrothendieckNorm (grothendieckMatrix R L lam g) := by
  rw [ratTableGrothendieckNorm_grothendieckMatrix lam hwf]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  let fb : Fin g.vertices → (Fin R → Bool) → Bool := fun v x => decide (f v x = -1)
  let hb : Fin g.vertices → (Fin R → Bool) → Bool := fun v x => decide (h v x = -1)
  have hfb : (fun v x => signVal (fb v x)) = f := funext fun v => funext fun x => by
    rcases hf v x with h1 | h1
    · simp [fb, h1, Cslib.BitString.signVal]; norm_num
    · simp [fb, h1, Cslib.BitString.signVal]
  have hhb : (fun v x => signVal (hb v x)) = h := funext fun v => funext fun x => by
    rcases hh v x with h1 | h1
    · simp [hb, h1, Cslib.BitString.signVal]; norm_num
    · simp [hb, h1, Cslib.BitString.signVal]
  have heq : innerConcatHE f (davieReedsOp (lam : ℝ) g h) =
      innerConcatHE (fun v x => signVal (fb v x))
        (davieReedsOp (lam : ℝ) g (fun v x => signVal (hb v x))) := by
    rw [hfb, hhb]
  rw [heq]
  exact Finset.le_sup' (f := fun q : (Fin g.vertices → (Fin R → Bool) → Bool) ×
      (Fin g.vertices → (Fin R → Bool) → Bool) =>
    innerConcatHE (fun v x => signVal (q.1 v x))
      (davieReedsOp (lam : ℝ) g (fun v x => signVal (q.2 v x)))) (Finset.mem_univ (fb, hb))

/-- Existence of `±1`-valued maximizers attaining
`ratTableGrothendieckNorm (grothendieckMatrix ...)`. -/
theorem exists_pmOne_maximizer_grothendieckMatrix {R L : ℕ} (lam : ℚ)
    {g : SmoothLabelCover R L} (hwf : g.WellFormed) :
    ∃ f h : Fin g.vertices → (Fin R → Bool) → ℝ,
      (∀ v x, f v x = 1 ∨ f v x = -1) ∧
      (∀ v x, h v x = 1 ∨ h v x = -1) ∧
      (∀ f' h' : Fin g.vertices → (Fin R → Bool) → ℝ,
        (∀ v x, f' v x = 1 ∨ f' v x = -1) → (∀ v x, h' v x = 1 ∨ h' v x = -1) →
        innerConcatHE f' (davieReedsOp (lam : ℝ) g h') ≤
          innerConcatHE f (davieReedsOp (lam : ℝ) g h)) ∧
      ratTableGrothendieckNorm (grothendieckMatrix R L lam g) =
        ((g.vertices * 2 ^ R : ℕ) : ℝ) * innerConcatHE f (davieReedsOp (lam : ℝ) g h) := by
  let F : (Fin g.vertices → (Fin R → Bool) → Bool) ×
          (Fin g.vertices → (Fin R → Bool) → Bool) → ℝ :=
    fun q => innerConcatHE (fun v x => signVal (q.1 v x))
      (davieReedsOp (lam : ℝ) g (fun v x => signVal (q.2 v x)))
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty F
  refine ⟨fun v x => signVal (p.1 v x), fun v x => signVal (p.2 v x),
    fun v x => by cases hp1 : p.1 v x <;> simp [hp1, Cslib.BitString.signVal],
    fun v x => by cases hp2 : p.2 v x <;> simp [hp2, Cslib.BitString.signVal], ?_, ?_⟩
  · intro f' h' hf' hh'
    have hpos : (0 : ℝ) < ((g.vertices * 2 ^ R : ℕ) : ℝ) := by have := hwf.1; positivity
    have h1 := mul_innerConcatHE_le_ratTableGrothendieckNorm lam hwf hf' hh'
    rw [ratTableGrothendieckNorm_grothendieckMatrix lam hwf, hp] at h1
    exact le_of_mul_le_mul_left h1 hpos
  · rw [ratTableGrothendieckNorm_grothendieckMatrix lam hwf, hp]

/-! ### Multi-Tape Turing Machine Polynomial-Time Computability -/

open scoped RatTable LinearSystemInput LinearSolveResult

private lemma isPolyTime_mkRatTable :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℚ) => (⟨p.1.1, p.1.2, p.2⟩ : RatTable))
      (encPair (encPair encUnary encUnary) (encList (encList encRat))) RatTable.enc := by
  fun_prop

private lemma isPolyTime_mkLinearSystemInput :
    ComputableInPolyTime
      (fun p : RatTable × List ℚ => (⟨p.1, p.2⟩ : LinearSystemInput))
      (encPair RatTable.enc (encList encRat)) LinearSystemInput.enc := by
  fun_prop

private lemma isPolyTime_listSumRat_const {α ι : Type} {encIn : α ↪ List Bool}
    (l : List ι) (f : α → ι → ℚ)
    (hf : ∀ i ∈ l, ComputableInPolyTime (fun x => f x i) encIn encRat) :
    ComputableInPolyTime (fun x => (l.map (f x)).sum) encIn encRat := by
  induction l with
  | nil =>
    simpa only [List.map_nil, List.sum_nil] using
      ComputableInPolyTime.const (encIn := encIn) (encOut := encRat) (0 : ℚ)
  | cons a as ih =>
    have ha := hf a (List.mem_cons_self ..)
    have has := ih fun i hi => hf i (List.mem_cons_of_mem _ hi)
    simpa only [List.map_cons, List.sum_cons] using ComputableInPolyTime.rat_add' ha has

private lemma isPolyTime_consistencyConstraintTableAux {C : Type} [Finite C]
    {encC : C ↪ List Bool} (R L : ℕ) (p1 p2 : C → Fin R → Fin L → Bool) :
    ComputableInPolyTime
      (fun g : Graph C =>
        (⟨g.edges.length * L, g.vertices * R,
          g.edges.flatMap fun e =>
            (List.finRange L).map fun i =>
              (List.range g.vertices).flatMap fun w =>
                (List.finRange R).map fun j =>
                  (if w == e.src && p1 e.constraint j i then (1 : ℚ) else 0) -
                  (if w == e.dst && p2 e.constraint j i then (1 : ℚ) else 0)⟩ : RatTable))
      (Graph.encoding encC) RatTable.enc := by
  have : Fintype C := Fintype.ofFinite C
  let encG : Graph C ↪ List Bool := Graph.encoding encC
  let encE : Edge C ↪ List Bool := Edge.encoding encC
  have hnumRows : ComputableInPolyTime (fun g : Graph C => g.edges.length * L) encG encUnary :=
    ComputableInPolyTime.unary_mul'
      ((ComputableInPolyTime.length_list encE).comp
        (Graph.isPolyTime_edges (ComputableInPolyTime.id' (encIn := encG))))
      (ComputableInPolyTime.const (encIn := encG) (encOut := encUnary) L)
  have hnumCols : ComputableInPolyTime (fun g : Graph C => g.vertices * R) encG encUnary :=
    ComputableInPolyTime.unary_mul'
      (Graph.isPolyTime_vertices (ComputableInPolyTime.id' (encIn := encG)))
      (ComputableInPolyTime.const (encIn := encG) (encOut := encUnary) R)
  have hrowStep (i : Fin L) : ComputableInPolyTime
      (fun q : (Graph C × Edge C) × ℕ =>
        (List.finRange R).map fun j =>
          (if q.2 == q.1.2.src && p1 q.1.2.constraint j i then (1 : ℚ) else 0) -
          (if q.2 == q.1.2.dst && p2 q.1.2.constraint j i then (1 : ℚ) else 0))
      (encPair (encPair encG encE) encUnary) (encList encRat) := by
    refine ComputableInPolyTime.mapConst (List.finRange R) fun j _ => ?_
    let encIn := encPair (encPair encG encE) encUnary
    have he := (ComputableInPolyTime.fst (encPair encG encE) encUnary).snd'
    have hw := ComputableInPolyTime.snd (encPair encG encE) encUnary
    have hp1 : ComputableInPolyTime (fun q : (Graph C × Edge C) × ℕ =>
        p1 q.1.2.constraint j i) encIn encBool :=
      (ComputableInPolyTime.of_finite (encIn := encC) (encOut := encBool)
        (fun c => p1 c j i)).comp (Edge.isPolyTime_constraint he)
    have hp2 : ComputableInPolyTime (fun q : (Graph C × Edge C) × ℕ =>
        p2 q.1.2.constraint j i) encIn encBool :=
      (ComputableInPolyTime.of_finite (encIn := encC) (encOut := encBool)
        (fun c => p2 c j i)).comp (Edge.isPolyTime_constraint he)
    have hcond1 : ComputableInPolyTime
        (fun q : (Graph C × Edge C) × ℕ => q.2 == q.1.2.src && p1 q.1.2.constraint j i)
        encIn encBool :=
      ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.unary_beq hw (Edge.isPolyTime_src he)).prod hp1)
    have hcond2 : ComputableInPolyTime
        (fun q : (Graph C × Edge C) × ℕ => q.2 == q.1.2.dst && p2 q.1.2.constraint j i)
        encIn encBool :=
      ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.unary_beq hw (Edge.isPolyTime_dst he)).prod hp2)
    have ht1 := hcond1.ite
      (ComputableInPolyTime.const (encIn := encIn) (encOut := encRat) (1 : ℚ))
      (ComputableInPolyTime.const (encIn := encIn) (encOut := encRat) (0 : ℚ))
    have ht2 := hcond2.ite
      (ComputableInPolyTime.const (encIn := encIn) (encOut := encRat) (1 : ℚ))
      (ComputableInPolyTime.const (encIn := encIn) (encOut := encRat) (0 : ℚ))
    exact ComputableInPolyTime.rat_sub' ht1 ht2
  have hrows : ComputableInPolyTime
      (fun g : Graph C =>
        g.edges.flatMap fun e =>
          (List.finRange L).map fun i =>
            (List.range g.vertices).flatMap fun w =>
              (List.finRange R).map fun j =>
                (if w == e.src && p1 e.constraint j i then (1 : ℚ) else 0) -
                (if w == e.dst && p2 e.constraint j i then (1 : ℚ) else 0))
      encG (encList (encList encRat)) := by
    refine ComputableInPolyTime.flatMapWithInput
      (Graph.isPolyTime_edges (ComputableInPolyTime.id' (encIn := encG))) ?_
    refine ComputableInPolyTime.mapConst (List.finRange L) fun i _ => ?_
    exact ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.unary_range'
        (Graph.isPolyTime_vertices (ComputableInPolyTime.fst encG encE)))
      (hrowStep i)
  exact isPolyTime_mkRatTable.comp ((hnumRows.prod hnumCols).prod hrows)

private lemma isPolyTime_projColsOfTable :
    ComputableInPolyTime
      (fun C : RatTable =>
        let B := ratKernelBasis C
        let Aproj : RatTable := ⟨C.numRows + B.length, C.numCols, C.rows ++ B⟩
        (List.range C.numCols).map fun col =>
          let rhs : List ℚ := List.replicate C.numRows (0 : ℚ) ++ B.map (fun row => row.getD col 0)
          (ratSolve ⟨Aproj, rhs⟩).solution.getD [])
      RatTable.enc (encList (encList encRat)) := by
  have hB : ComputableInPolyTime ratKernelBasis RatTable.enc (encList (encList encRat)) :=
    ratKernelBasis_computableInPolyTime
  have hCrows : ComputableInPolyTime (fun C : RatTable => C.rows)
      RatTable.enc (encList (encList encRat)) := by fun_prop
  have hCnumRows : ComputableInPolyTime (fun C : RatTable => C.numRows) RatTable.enc encUnary := by
    fun_prop
  have hCnumCols : ComputableInPolyTime (fun C : RatTable => C.numCols) RatTable.enc encUnary := by
    fun_prop
  have hBlen : ComputableInPolyTime (fun C : RatTable => (ratKernelBasis C).length)
      RatTable.enc encUnary :=
    (ComputableInPolyTime.length_list (encList encRat)).comp hB
  have hrows_app : ComputableInPolyTime (fun C : RatTable => C.rows ++ ratKernelBasis C)
      RatTable.enc (encList (encList encRat)) :=
    (ComputableInPolyTime.listAppend (encList encRat)).comp (hCrows.prod hB)
  have hAproj : ComputableInPolyTime
      (fun C : RatTable => (⟨C.numRows + (ratKernelBasis C).length, C.numCols,
        C.rows ++ ratKernelBasis C⟩ : RatTable))
      RatTable.enc RatTable.enc :=
    isPolyTime_mkRatTable.comp
      (((ComputableInPolyTime.unary_add' hCnumRows hBlen).prod hCnumCols).prod hrows_app)
  have hstep : ComputableInPolyTime
      (fun p : RatTable × ℕ =>
        let B := ratKernelBasis p.1
        let Aproj : RatTable := ⟨p.1.numRows + B.length, p.1.numCols, p.1.rows ++ B⟩
        let rhs : List ℚ := List.replicate p.1.numRows (0 : ℚ) ++ B.map (fun row => row.getD p.2 0)
        (ratSolve ⟨Aproj, rhs⟩).solution.getD [])
      (encPair RatTable.enc encUnary) (encList encRat) := by
    let encP := encPair RatTable.enc encUnary
    have hC := ComputableInPolyTime.fst RatTable.enc encUnary
    have hcol := ComputableInPolyTime.snd RatTable.enc encUnary
    have hB' := hB.comp hC
    have hA' := hAproj.comp hC
    have hzeros : ComputableInPolyTime
        (fun p : RatTable × ℕ => List.replicate p.1.numRows (0 : ℚ)) encP (encList encRat) := by
      have hnr := hCnumRows.comp hC
      fun_prop
    have hBcol : ComputableInPolyTime
        (fun p : RatTable × ℕ => (ratKernelBasis p.1).map (fun row => row.getD p.2 0))
        encP (encList encRat) := by
      refine ComputableInPolyTime.mapWithInput hB' ?_
      exact ComputableInPolyTime.listGetDWithInput
        (ComputableInPolyTime.snd encP (encList encRat))
        (hcol.comp (ComputableInPolyTime.fst encP (encList encRat)))
        (0 : ℚ)
    have hrhs : ComputableInPolyTime
        (fun p : RatTable × ℕ =>
          List.replicate p.1.numRows (0 : ℚ) ++
            (ratKernelBasis p.1).map (fun row => row.getD p.2 0))
        encP (encList encRat) :=
      (ComputableInPolyTime.listAppend encRat).comp (hzeros.prod hBcol)
    have hsys := isPolyTime_mkLinearSystemInput.comp (hA'.prod hrhs)
    have hsolProj : ComputableInPolyTime (fun r : LinearSolveResult => r.solution)
        LinearSolveResult.enc (encOption (encList encRat)) := by fun_prop
    have hgetD : ComputableInPolyTime (fun o : Option (List ℚ) => o.getD [])
        (encOption (encList encRat)) (encList encRat) := by
      have heq : (fun o : Option (List ℚ) => o.getD []) = fun o => o.elim [] id := by
        funext o; cases o <;> rfl
      rw [heq]
      exact ComputableInPolyTime.optionElimWithInput
        (ComputableInPolyTime.id' (encIn := encOption (encList encRat)))
        (ComputableInPolyTime.const (encIn := encOption (encList encRat))
          (encOut := encList encRat) ([] : List ℚ))
        (ComputableInPolyTime.snd (encOption (encList encRat)) (encList encRat))
    have hcomp := hgetD.comp (hsolProj.comp (ratSolve_computableInPolyTime.comp hsys))
    exact hcomp.of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hCnumCols) hstep

private lemma isPolyTime_expandMatrix (R : ℕ) (lam : ℚ) :
    ComputableInPolyTime
      (fun p : ℕ × List (List ℚ) =>
        (⟨p.1 * 2 ^ R, p.1 * 2 ^ R,
          (List.range p.1).flatMap fun u =>
            (List.finRange (2 ^ R)).map fun x =>
              (List.range p.1).flatMap fun v =>
                (List.finRange (2 ^ R)).map fun y =>
                  ((1 : ℚ) / ((2 ^ R : ℕ) : ℚ)) *
                    ((List.finRange R).map fun i =>
                      ((List.finRange R).map fun j =>
                        ((p.2.getD (v * R + j.val) []).getD (u * R + i.val) 0) *
                          signValQ (x.val.testBit i.val) *
                          signValQ (y.val.testBit j.val)).sum).sum -
                  (if u == v && x == y then lam else 0)⟩ : RatTable))
      (encPair encUnary (encList (encList encRat))) RatTable.enc := by
  let encCols := encList (encList encRat)
  let encPar := encPair encUnary encCols
  have hN : ComputableInPolyTime (fun p : ℕ × List (List ℚ) => p.1 * 2 ^ R) encPar encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.fst encUnary encCols)
      (ComputableInPolyTime.const (encIn := encPar) (encOut := encUnary) (2 ^ R))
  have hcell (x y : Fin (2 ^ R)) : ComputableInPolyTime
      (fun q : ((ℕ × List (List ℚ)) × ℕ) × ℕ =>
        ((1 : ℚ) / ((2 ^ R : ℕ) : ℚ)) *
          ((List.finRange R).map fun i =>
            ((List.finRange R).map fun j =>
              ((q.1.1.2.getD (q.2 * R + j.val) []).getD (q.1.2 * R + i.val) 0) *
                signValQ (x.val.testBit i.val) * signValQ (y.val.testBit j.val)).sum).sum -
        (if q.1.2 == q.2 && x == y then lam else 0))
      (encPair (encPair encPar encUnary) encUnary) encRat := by
    let encS2 := encPair (encPair encPar encUnary) encUnary
    have hP' := (ComputableInPolyTime.fst (encPair encPar encUnary) encUnary).fst'.snd'
    have hu := (ComputableInPolyTime.fst (encPair encPar encUnary) encUnary).snd'
    have hv := ComputableInPolyTime.snd (encPair encPar encUnary) encUnary
    have hdbl : ComputableInPolyTime
        (fun q : ((ℕ × List (List ℚ)) × ℕ) × ℕ =>
          ((List.finRange R).map fun i =>
            ((List.finRange R).map fun j =>
              ((q.1.1.2.getD (q.2 * R + j.val) []).getD (q.1.2 * R + i.val) 0) *
                signValQ (x.val.testBit i.val) * signValQ (y.val.testBit j.val)).sum).sum)
        encS2 encRat := by
      refine isPolyTime_listSumRat_const (List.finRange R) _ fun i _ => ?_
      refine isPolyTime_listSumRat_const (List.finRange R) _ fun j _ => ?_
      have hcolIdx := ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' hv
          (ComputableInPolyTime.const (encIn := encS2) (encOut := encUnary) R))
        (ComputableInPolyTime.const (encIn := encS2) (encOut := encUnary) j.val)
      have hrowIdx := ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' hu
          (ComputableInPolyTime.const (encIn := encS2) (encOut := encUnary) R))
        (ComputableInPolyTime.const (encIn := encS2) (encOut := encUnary) i.val)
      have hcol := ComputableInPolyTime.listGetDWithInput hP' hcolIdx ([] : List ℚ)
      have hent := ComputableInPolyTime.listGetDWithInput hcol hrowIdx (0 : ℚ)
      exact ComputableInPolyTime.rat_mul'
        (ComputableInPolyTime.rat_mul' hent
          (ComputableInPolyTime.const (encIn := encS2) (encOut := encRat)
            (signValQ (x.val.testBit i.val))))
        (ComputableInPolyTime.const (encIn := encS2) (encOut := encRat)
          (signValQ (y.val.testBit j.val)))
    have hterm1 := ComputableInPolyTime.rat_mul'
      (ComputableInPolyTime.const (encIn := encS2) (encOut := encRat)
        ((1 : ℚ) / ((2 ^ R : ℕ) : ℚ))) hdbl
    have hcond : ComputableInPolyTime
        (fun q : ((ℕ × List (List ℚ)) × ℕ) × ℕ => q.1.2 == q.2 && x == y) encS2 encBool :=
      ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.unary_beq hu hv).prod
          (ComputableInPolyTime.const (encIn := encS2) (encOut := encBool) (x == y)))
    have hterm2 := hcond.ite (ComputableInPolyTime.const (encIn := encS2) (encOut := encRat) lam)
      (ComputableInPolyTime.const (encIn := encS2) (encOut := encRat) (0 : ℚ))
    exact ComputableInPolyTime.rat_sub' hterm1 hterm2
  have hrows : ComputableInPolyTime
      (fun p : ℕ × List (List ℚ) =>
        (List.range p.1).flatMap fun u =>
          (List.finRange (2 ^ R)).map fun x =>
            (List.range p.1).flatMap fun v =>
              (List.finRange (2 ^ R)).map fun y =>
                ((1 : ℚ) / ((2 ^ R : ℕ) : ℚ)) *
                  ((List.finRange R).map fun i =>
                    ((List.finRange R).map fun j =>
                      ((p.2.getD (v * R + j.val) []).getD (u * R + i.val) 0) *
                        signValQ (x.val.testBit i.val) * signValQ (y.val.testBit j.val)).sum).sum -
                (if u == v && x == y then lam else 0))
      encPar (encList (encList encRat)) := by
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.unary_range' (ComputableInPolyTime.fst encUnary encCols)) ?_
    refine ComputableInPolyTime.mapConst (List.finRange (2 ^ R)) fun x _ => ?_
    refine ComputableInPolyTime.flatMapWithInput
      (ComputableInPolyTime.unary_range'
        ((ComputableInPolyTime.fst encPar encUnary).fst')) ?_
    exact ComputableInPolyTime.mapConst (List.finRange (2 ^ R)) fun y _ => hcell x y
  exact isPolyTime_mkRatTable.comp ((hN.prod hN).prod hrows)

/-- **Polynomial-Time Computability of `grothendieckMatrix`**: for fixed alphabet sizes `R, L` and
fixed rational parameter `lam`, `grothendieckMatrix R L lam` is computable in polynomial time on a
multi-tape Turing machine. -/
theorem isPolyTime_grothendieckMatrix (R L : ℕ) (lam : ℚ) :
    ComputableInPolyTime (grothendieckMatrix R L lam)
      (SmoothLabelCover.enc R L) RatTable.enc := by
  have hC_aux := isPolyTime_consistencyConstraintTableAux
    (encC := encPair (encPi (encFinEnum (Fin L))) (encPi (encFinEnum (Fin L))))
    R L (fun c j i => c.1 j == i) (fun c j i => c.2 j == i)
  have hC_eq : (fun g : SmoothLabelCover R L =>
        (⟨g.edges.length * L, g.vertices * R,
          g.edges.flatMap fun e =>
            (List.finRange L).map fun i =>
              (List.range g.vertices).flatMap fun w =>
                (List.finRange R).map fun j =>
                  (if w == e.src && (e.constraint.1 j == i) then (1 : ℚ) else 0) -
                  (if w == e.dst && (e.constraint.2 j == i) then (1 : ℚ) else 0)⟩ : RatTable)) =
      consistencyConstraintTable R L := funext fun _ => rfl
  have hC : ComputableInPolyTime (consistencyConstraintTable R L)
      (SmoothLabelCover.enc R L) RatTable.enc := hC_eq ▸ hC_aux
  have hPcols_raw := isPolyTime_projColsOfTable.comp hC
  have hPcols_eq : (fun g : SmoothLabelCover R L =>
        let C := consistencyConstraintTable R L g
        let B := ratKernelBasis C
        let Aproj : RatTable := ⟨C.numRows + B.length, C.numCols, C.rows ++ B⟩
        (List.range C.numCols).map fun col =>
          let rhs : List ℚ := List.replicate C.numRows (0 : ℚ) ++ B.map (fun row => row.getD col 0)
          (ratSolve ⟨Aproj, rhs⟩).solution.getD []) =
      consistencyProjCols R L := funext fun _ => rfl
  have hPcols : ComputableInPolyTime (consistencyProjCols R L)
      (SmoothLabelCover.enc R L) (encList (encList encRat)) := hPcols_eq ▸ hPcols_raw
  have hn : ComputableInPolyTime (fun g : SmoothLabelCover R L => g.vertices)
      (SmoothLabelCover.enc R L) encUnary :=
    Graph.isPolyTime_vertices (ComputableInPolyTime.id' (encIn := SmoothLabelCover.enc R L))
  have hmat_raw := (isPolyTime_expandMatrix R lam).comp (hn.prod hPcols)
  have hmat_eq : (fun g : SmoothLabelCover R L =>
        (⟨g.vertices * 2 ^ R, g.vertices * 2 ^ R,
          (List.range g.vertices).flatMap fun u =>
            (List.finRange (2 ^ R)).map fun x =>
              (List.range g.vertices).flatMap fun v =>
                (List.finRange (2 ^ R)).map fun y =>
                  ((1 : ℚ) / ((2 ^ R : ℕ) : ℚ)) *
                    ((List.finRange R).map fun i =>
                      ((List.finRange R).map fun j =>
                        (((consistencyProjCols R L g).getD (v * R + j.val) []).getD
                          (u * R + i.val) 0) *
                          signValQ (x.val.testBit i.val) *
                          signValQ (y.val.testBit j.val)).sum).sum -
                  (if u == v && x == y then lam else 0)⟩ : RatTable)) =
      grothendieckMatrix R L lam := funext fun _ => rfl
  exact hmat_eq ▸ hmat_raw

end Papers.lipics_itcs_2022_22
