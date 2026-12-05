module

/- Source paper attribution (adapted work):
   Adapted from: Moawwad El-Mikkawy and AbdelRahman Karawia, "A Hybrid Numerical Algorithm for
   Evaluating n-th Order Tridiagonal Determinants", arXiv:2207.11157 (2022-07-22),
   https://arxiv.org/abs/2207.11157. Copyright (c) 2022 Moawwad El-Mikkawy and AbdelRahman
   Karawia, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Papers.arxiv_2207_11157.Defs

/-!
# Three-Term Recurrence and Symbolic DETGTRI Algorithm

Formalization of the three-term minor recurrence (Eq. (5) / Algorithm 2) and the symbolic `DETGTRI`
algorithm (Algorithm 1) from Section 2 of `arXiv:2207.11157`:

1. **Three-term minor recurrence and iterative loop (Eq. (5), Algorithm 2)**: `threeTermMinor`,
   `threeTermLoop`, and `threeTermDet` over arbitrary rings `R`, with transpose symmetry
   `threeTermMinor_swap` and determinant identities `threeTermMinor_eq_det` and
   `threeTermDet_eq_det` over commutative rings.
2. **Symbolic `DETGTRI` algorithm (Algorithm 1)**: rational-function model `detgtriRaw`,
   `detgtriFactor`, `detgtriPoly`, and `detgtriDet` in `RatFunc K` over any field `K`, proving
   `detgtriPoly_eq_algebraMap_det`, unconditional correctness `detgtriDet_eq_det`, specialization to
   constant pivots (`detgtriRaw_eq_C_tridiagPivot`, `detgtriPoly_eq_C_of_forall_pivot_ne_zero`), and
   symbolic `RatFunc.X` substitution when `c₁ = 0`.

## Main declarations

* `Papers.arxiv_2207_11157.threeTermMinor`, `Papers.arxiv_2207_11157.threeTermLoop`,
  `Papers.arxiv_2207_11157.threeTermDet`, `Papers.arxiv_2207_11157.threeTermMinor_swap`,
  `Papers.arxiv_2207_11157.threeTermMinor_eq_det`,
  `Papers.arxiv_2207_11157.threeTermDet_eq_threeTermMinor`,
  `Papers.arxiv_2207_11157.threeTermDet_eq_det`.
* `Papers.arxiv_2207_11157.detgtriRaw`, `Papers.arxiv_2207_11157.detgtriFactor`,
  `Papers.arxiv_2207_11157.detgtriFactor_ne_zero`, `Papers.arxiv_2207_11157.detgtriPoly`,
  `Papers.arxiv_2207_11157.detgtriDet`,
  `Papers.arxiv_2207_11157.detgtriPoly_eq_algebraMap_det`,
  `Papers.arxiv_2207_11157.detgtriDet_eq_det`,
  `Papers.arxiv_2207_11157.detgtriRaw_eq_C_tridiagPivot`,
  `Papers.arxiv_2207_11157.detgtriPoly_eq_C_of_forall_pivot_ne_zero`,
  `Papers.arxiv_2207_11157.detgtriPoly_witness_nonzero_pivots`,
  `Papers.arxiv_2207_11157.detgtriPoly_witness_first_pivot_zero`.

## Source correspondence

* `Paper.tex` (`arXiv:2207.11157`, 2022-07-22):
  - Section 2, Eq. (5) & Algorithm 2: `threeTermMinor`, `threeTermLoop`,
    `threeTermDet`, `threeTermMinor_eq_det`, `threeTermDet_eq_threeTermMinor`,
    `threeTermDet_eq_det`.
  - Section 2, Algorithm 1: `detgtriRaw`, `detgtriFactor`, `detgtriPoly`,
    `detgtriDet`, `detgtriPoly_eq_algebraMap_det`, `detgtriDet_eq_det`,
    `detgtriRaw_eq_C_tridiagPivot`, `detgtriPoly_eq_C_of_forall_pivot_ne_zero`,
    `detgtriPoly_witness_first_pivot_zero`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_11157

open Matrix

/-! ### 1. Three-term minor recurrence and iterative algorithm -/

section ThreeTermRing

variable {R : Type*} [Ring R]

/-- Leading principal minor sequence defined by the three-term tridiagonal recurrence
`f 0 = 1`, `f 1 = d 0`, and `f (k + 2) = d (k + 1) * f (k + 1) - a k * b k * f k`. -/
def threeTermMinor (a b d : ℕ → R) : ℕ → R
  | 0 => 1
  | 1 => d 0
  | k + 2 => d (k + 1) * threeTermMinor a b d (k + 1) - a k * b k * threeTermMinor a b d k

/-- Definitional equation for `threeTermMinor`. -/
theorem threeTermMinor_def (a b d : ℕ → R) :
    threeTermMinor a b d = fun
      | 0 => 1
      | 1 => d 0
      | k + 2 =>
          d (k + 1) * threeTermMinor a b d (k + 1) - a k * b k * threeTermMinor a b d k := by
  ext n
  match n with
  | 0 | 1 | _ + 2 => rfl

/-- Base value `threeTermMinor a b d 0 = 1`. -/
@[simp, grind =]
theorem threeTermMinor_zero (a b d : ℕ → R) : threeTermMinor a b d 0 = 1 := by rfl

/-- Base value `threeTermMinor a b d 1 = d 0`. -/
@[simp, grind =]
theorem threeTermMinor_one (a b d : ℕ → R) : threeTermMinor a b d 1 = d 0 := by rfl

/-- Step relation `threeTermMinor a b d (k + 2) = d (k + 1) * ... - a k * b k * ...`. -/
@[simp, grind =]
theorem threeTermMinor_add_two (a b d : ℕ → R) (k : ℕ) :
    threeTermMinor a b d (k + 2) =
      d (k + 1) * threeTermMinor a b d (k + 1) - a k * b k * threeTermMinor a b d k := by rfl

/-- Iterative two-register loop executing `steps` steps of the three-term recurrence starting at
index `k` (`1 ≤ k`), given `fPrev = f_{k - 1}` and `fCurr = f_k`. -/
def threeTermLoop (a b d : ℕ → R) : ℕ → ℕ → R → R → R
  | 0, _, _, fCurr => fCurr
  | steps + 1, k, fPrev, fCurr =>
      threeTermLoop a b d steps (k + 1) fCurr (d k * fCurr - a (k - 1) * b (k - 1) * fPrev)

/-- Definitional equation for `threeTermLoop`. -/
theorem threeTermLoop_def (a b d : ℕ → R) :
    threeTermLoop a b d = fun steps k fPrev fCurr ↦ match steps with
      | 0 => fCurr
      | steps + 1 =>
          threeTermLoop a b d steps (k + 1) fCurr
            (d k * fCurr - a (k - 1) * b (k - 1) * fPrev) := by
  ext steps k fPrev fCurr
  cases steps <;> rfl

/-- Base step `threeTermLoop a b d 0 k fPrev fCurr = fCurr`. -/
@[simp, grind =]
theorem threeTermLoop_zero (a b d : ℕ → R) (k : ℕ) (fPrev fCurr : R) :
    threeTermLoop a b d 0 k fPrev fCurr = fCurr := by rfl

/-- Recursive step of `threeTermLoop`. -/
@[simp, grind =]
theorem threeTermLoop_succ (a b d : ℕ → R) (steps k : ℕ) (fPrev fCurr : R) :
    threeTermLoop a b d (steps + 1) k fPrev fCurr =
      threeTermLoop a b d steps (k + 1) fCurr (d k * fCurr - a (k - 1) * b (k - 1) * fPrev) := by
  rfl

/-- Iterative two-register tridiagonal determinant evaluator initialized with `f₀ = 1` and
`f₁ = d 0`. -/
def threeTermDet (a b d : ℕ → R) (n : ℕ) : R :=
  if n = 0 then 1 else threeTermLoop a b d (n - 1) 1 1 (d 0)

/-- Definitional equation for `threeTermDet`. -/
theorem threeTermDet_def (a b d : ℕ → R) (n : ℕ) :
    threeTermDet a b d n = if n = 0 then 1 else threeTermLoop a b d (n - 1) 1 1 (d 0) := by rfl

/-- Evaluation `threeTermDet a b d 0 = 1`. -/
@[simp, grind =]
theorem threeTermDet_zero (a b d : ℕ → R) : threeTermDet a b d 0 = 1 := by rfl

/-- Evaluation `threeTermDet a b d 1 = d 0`. -/
@[simp, grind =]
theorem threeTermDet_one (a b d : ℕ → R) : threeTermDet a b d 1 = d 0 := by rfl

/-- Loop invariant identifying `threeTermLoop` with `threeTermMinor` at `k + steps`. -/
theorem threeTermLoop_eq_threeTermMinor (a b d : ℕ → R) (steps : ℕ) {k : ℕ} (hk : 1 ≤ k)
    {fPrev fCurr : R} (hPrev : fPrev = threeTermMinor a b d (k - 1))
    (hCurr : fCurr = threeTermMinor a b d k) :
    threeTermLoop a b d steps k fPrev fCurr = threeTermMinor a b d (k + steps) := by
  induction steps generalizing k fPrev fCurr with
  | zero => simpa using hCurr
  | succ steps ih =>
    rcases k with _ | j
    · omega
    · rw [threeTermLoop_succ]
      have hnext :
          d (j + 1) * fCurr - a (j + 1 - 1) * b (j + 1 - 1) * fPrev =
            threeTermMinor a b d (j + 2) := by
        simp only [Nat.add_sub_cancel] at hPrev ⊢
        rw [hPrev, hCurr, threeTermMinor_add_two]
      rw [ih (by omega) hCurr hnext]
      congr 1
      omega

/-- The iterative evaluator `threeTermDet` equals `threeTermMinor`. -/
theorem threeTermDet_eq_threeTermMinor (a b d : ℕ → R) (n : ℕ) :
    threeTermDet a b d n = threeTermMinor a b d n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [threeTermDet_def]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [threeTermLoop_eq_threeTermMinor a b d m le_rfl (by simp) (by simp), Nat.add_comm]

end ThreeTermRing

section ThreeTermCommRing

variable {R : Type*} [CommRing R]

/-- Exchanging `a` and `b` leaves `threeTermMinor` invariant over a commutative ring. -/
theorem threeTermMinor_swap (a b d : ℕ → R) (k : ℕ) :
    threeTermMinor b a d k = threeTermMinor a b d k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [threeTermMinor_add_two, threeTermMinor_add_two, ih0, ih1, mul_comm (b k) (a k)]

/-- Over any commutative ring `R`, `threeTermMinor a b d n` equals
`(tridiagMatrix a b d n).det`. -/
theorem threeTermMinor_eq_det (a b d : ℕ → R) (n : ℕ) :
    threeTermMinor a b d n = (tridiagMatrix a b d n).det := by
  symm
  refine det_tridiagMatrix_eq_of_threeTerm (u := threeTermMinor a b d) rfl
    (fun _ ↦ rfl) fun k _ ↦ ?_
  rw [threeTermMinor_add_two]

/-- Over any commutative ring `R`, `threeTermDet a b d n` equals
`(tridiagMatrix a b d n).det`. -/
theorem threeTermDet_eq_det (a b d : ℕ → R) (n : ℕ) :
    threeTermDet a b d n = (tridiagMatrix a b d n).det := by
  rw [threeTermDet_eq_threeTermMinor, threeTermMinor_eq_det]

end ThreeTermCommRing

/-! ### 2. Symbolic `DETGTRI` algorithm over `RatFunc K` -/

section DETGTRI

variable {K : Type*} [Field K]

/-- Raw rational-function pivot sequence generated by `DETGTRI` in `RatFunc K`, substituting
`RatFunc.X` whenever a preceding pivot vanishes identically. -/
noncomputable def detgtriRaw (a b d : ℕ → K) : ℕ → RatFunc K
  | 0 => RatFunc.C (d 0)
  | r + 1 =>
      RatFunc.C (d (r + 1)) -
        RatFunc.C (a r * b r) /
          (@ite _ (detgtriRaw a b d r = 0) (Classical.propDecidable _)
            RatFunc.X (detgtriRaw a b d r))

/-- Definitional equation for `detgtriRaw`. -/
theorem detgtriRaw_def (a b d : ℕ → K) :
    detgtriRaw a b d = fun r ↦ match r with
      | 0 => RatFunc.C (d 0)
      | r + 1 =>
          RatFunc.C (d (r + 1)) -
            RatFunc.C (a r * b r) /
              (@ite _ (detgtriRaw a b d r = 0) (Classical.propDecidable _)
                RatFunc.X (detgtriRaw a b d r)) := by
  ext r
  cases r <;> rfl

/-- Base evaluation `detgtriRaw a b d 0 = RatFunc.C (d 0)`. -/
@[simp, grind =]
theorem detgtriRaw_zero (a b d : ℕ → K) : detgtriRaw a b d 0 = RatFunc.C (d 0) := by rfl

/-- Step evaluation of `detgtriRaw`. -/
@[simp, grind =]
theorem detgtriRaw_succ (a b d : ℕ → K) (r : ℕ) :
    detgtriRaw a b d (r + 1) =
      RatFunc.C (d (r + 1)) -
        RatFunc.C (a r * b r) /
          (@ite _ (detgtriRaw a b d r = 0) (Classical.propDecidable _)
            RatFunc.X (detgtriRaw a b d r)) := by rfl

/-- Modified factor `d_r` appearing in the `DETGTRI` product `P(z)`, replacing zero pivots at
indices `r + 1 < n` by `RatFunc.X` while leaving the final factor (`r + 1 = n`) unchanged. -/
noncomputable def detgtriFactor (a b d : ℕ → K) (n r : ℕ) : RatFunc K :=
  @ite _ (r + 1 < n ∧ detgtriRaw a b d r = 0) (Classical.propDecidable _)
    RatFunc.X (detgtriRaw a b d r)

/-- Definitional equation for `detgtriFactor`. -/
theorem detgtriFactor_def (a b d : ℕ → K) (n r : ℕ) :
    detgtriFactor a b d n r =
      @ite _ (r + 1 < n ∧ detgtriRaw a b d r = 0) (Classical.propDecidable _)
        RatFunc.X (detgtriRaw a b d r) := by rfl

/-- Every leading factor `detgtriFactor a b d n r` (`r + 1 < n`) is nonzero in `RatFunc K`. -/
theorem detgtriFactor_ne_zero (a b d : ℕ → K) {n r : ℕ} (hr : r + 1 < n) :
    detgtriFactor a b d n r ≠ 0 := by
  rw [detgtriFactor_def]
  by_cases h0 : detgtriRaw a b d r = 0
  · rw [ite_eq_left ⟨hr, h0⟩]
    exact RatFunc.X_ne_zero
  · rw [ite_eq_right fun h ↦ h0 h.2]
    exact h0

/-- Symbolic rational function `P(z) = ∏ r : Fin n, detgtriFactor a b d n r` produced by Step 2
of `DETGTRI`. -/
noncomputable def detgtriPoly (a b d : ℕ → K) (n : ℕ) : RatFunc K :=
  ∏ r : Fin n, detgtriFactor a b d n r

/-- Definitional equation for `detgtriPoly`. -/
theorem detgtriPoly_def (a b d : ℕ → K) (n : ℕ) :
    detgtriPoly a b d n = ∏ r : Fin n, detgtriFactor a b d n r := by rfl

/-- Base evaluation `detgtriPoly a b d 0 = 1`. -/
@[simp, grind =]
theorem detgtriPoly_zero (a b d : ℕ → K) : detgtriPoly a b d 0 = 1 := by
  simp [detgtriPoly_def]

/-- Determinant output `P(0)` of Step 3 of `DETGTRI`. -/
noncomputable def detgtriDet (a b d : ℕ → K) (n : ℕ) : K :=
  RatFunc.eval (RingHom.id K) 0 (detgtriPoly a b d n)

/-- Definitional equation for `detgtriDet`. -/
theorem detgtriDet_def (a b d : ℕ → K) (n : ℕ) :
    detgtriDet a b d n = RatFunc.eval (RingHom.id K) 0 (detgtriPoly a b d n) := by rfl

/-- Base evaluation `detgtriDet a b d 0 = 1`. -/
@[simp, grind =]
theorem detgtriDet_zero (a b d : ℕ → K) : detgtriDet a b d 0 = 1 := by
  simp [detgtriDet_def]

private lemma tridiagPivot_perturbed_eq_detgtriFactor (a b d : ℕ → K) (n : ℕ) :
    let a' : ℕ → RatFunc K := fun i ↦ RatFunc.C (a i)
    let b' : ℕ → RatFunc K := fun j ↦ RatFunc.C (b j)
    let d' : ℕ → RatFunc K := fun r ↦
      RatFunc.C (d r) +
        @ite _ (r + 1 < n ∧ detgtriRaw a b d r = 0) (Classical.propDecidable _) RatFunc.X 0
    ∀ r < n, tridiagPivot a' b' d' r = detgtriFactor a b d n r := by
  intro a' b' d' r hr
  induction r with
  | zero =>
    rw [tridiagPivot_zero, detgtriFactor_def]
    dsimp only [d']
    by_cases h : 0 + 1 < n ∧ detgtriRaw a b d 0 = 0
    · rw [ite_eq_left h, ite_eq_left h]
      have h0 : RatFunc.C (d 0) = 0 := by simpa using h.2
      rw [h0, zero_add]
    · rw [ite_eq_right h, ite_eq_right h, detgtriRaw_zero, add_zero]
  | succ r ih =>
    have hprev := ih (Nat.lt_of_succ_lt hr)
    have hfac :
        detgtriFactor a b d n r =
          @ite _ (detgtriRaw a b d r = 0) (Classical.propDecidable _)
            RatFunc.X (detgtriRaw a b d r) := by
      rw [detgtriFactor_def]
      by_cases h0 : detgtriRaw a b d r = 0
      · rw [ite_eq_left ⟨hr, h0⟩, ite_eq_left h0]
      · rw [ite_eq_right (fun h ↦ h0 h.2), ite_eq_right h0]
    rw [tridiagPivot_succ, hprev, hfac]
    dsimp only [a', b', d']
    have hraw :
        RatFunc.C (d (r + 1)) -
            RatFunc.C (a r) * RatFunc.C (b r) /
              (@ite _ (detgtriRaw a b d r = 0) (Classical.propDecidable _)
                RatFunc.X (detgtriRaw a b d r)) =
          detgtriRaw a b d (r + 1) := by
      rw [detgtriRaw_succ, map_mul]
    rw [add_sub_right_comm, hraw, detgtriFactor_def]
    by_cases h1 : r + 1 + 1 < n ∧ detgtriRaw a b d (r + 1) = 0
    · rw [ite_eq_left h1, ite_eq_left h1, h1.2, zero_add]
    · rw [ite_eq_right h1, ite_eq_right h1, add_zero]

/-- `detgtriPoly a b d n` is a polynomial in `K[X]` embedded into `RatFunc K`: it equals
`algebraMap (Polynomial K) (RatFunc K)` applied to the determinant of `tridiagMatrix` over `K[X]`
whose diagonal entries `C (d r)` are perturbed by `Polynomial.X` at every leading zero pivot
`r + 1 < n`. -/
theorem detgtriPoly_eq_algebraMap_det (a b d : ℕ → K) (n : ℕ) :
    detgtriPoly a b d n = algebraMap (Polynomial K) (RatFunc K)
      (tridiagMatrix (fun i ↦ Polynomial.C (a i)) (fun j ↦ Polynomial.C (b j))
        (fun r ↦ Polynomial.C (d r) +
          @ite _ (r + 1 < n ∧ detgtriRaw a b d r = 0) (Classical.propDecidable _)
            Polynomial.X 0) n).det := by
  let a' : ℕ → RatFunc K := fun i ↦ RatFunc.C (a i)
  let b' : ℕ → RatFunc K := fun j ↦ RatFunc.C (b j)
  let d' : ℕ → RatFunc K := fun r ↦
    RatFunc.C (d r) +
      @ite _ (r + 1 < n ∧ detgtriRaw a b d r = 0) (Classical.propDecidable _) RatFunc.X 0
  have hmap :
      algebraMap (Polynomial K) (RatFunc K)
        (tridiagMatrix (fun i ↦ Polynomial.C (a i)) (fun j ↦ Polynomial.C (b j))
          (fun r ↦ Polynomial.C (d r) +
            @ite _ (r + 1 < n ∧ detgtriRaw a b d r = 0) (Classical.propDecidable _)
              Polynomial.X 0) n).det =
        (tridiagMatrix a' b' d' n).det := by
    rw [tridiagMatrix_eq_tridiagonalMatrix, RingHom.map_det, mapMatrix_tridiagonalMatrix]
    have hb : (fun j ↦ algebraMap (Polynomial K) (RatFunc K) (Polynomial.C (b j))) = b' := by
      ext j; simp [b']
    have hd :
        (fun r ↦ algebraMap (Polynomial K) (RatFunc K)
          (Polynomial.C (d r) +
            @ite _ (r + 1 < n ∧ detgtriRaw a b d r = 0) (Classical.propDecidable _)
              Polynomial.X 0)) = d' := by
      ext r
      rw [map_add, RatFunc.algebraMap_C]
      dsimp only [d']
      by_cases h : r + 1 < n ∧ detgtriRaw a b d r = 0
      · rw [ite_eq_left h, ite_eq_left h, RatFunc.algebraMap_X]
      · rw [ite_eq_right h, ite_eq_right h, map_zero]
    have ha : (fun i ↦ algebraMap (Polynomial K) (RatFunc K) (Polynomial.C (a i))) = a' := by
      ext i; simp [a']
    rw [hb, hd, ha, tridiagMatrix_eq_tridiagonalMatrix]
  rw [hmap, det_tridiagMatrix_eq_prod_tridiagPivot]
  · rw [detgtriPoly_def]
    exact Finset.prod_congr rfl fun i _ ↦
      (tridiagPivot_perturbed_eq_detgtriFactor a b d n i i.isLt).symm
  · intro i hi
    rw [tridiagPivot_perturbed_eq_detgtriFactor a b d n i (Nat.lt_of_succ_lt hi)]
    exact detgtriFactor_ne_zero a b d hi

/-- Unconditional correctness of `DETGTRI`: `detgtriDet a b d n = (tridiagMatrix a b d n).det`
for every `n : ℕ` and all `a, b, d : ℕ → K` over any field `K`. -/
theorem detgtriDet_eq_det (a b d : ℕ → K) (n : ℕ) :
    detgtriDet a b d n = (tridiagMatrix a b d n).det := by
  rw [detgtriDet_def, detgtriPoly_eq_algebraMap_det, RatFunc.eval_algebraMap]
  change (Polynomial.evalRingHom (0 : K))
    (tridiagMatrix (fun i ↦ Polynomial.C (a i)) (fun j ↦ Polynomial.C (b j))
      (fun r ↦ Polynomial.C (d r) +
        @ite _ (r + 1 < n ∧ detgtriRaw a b d r = 0) (Classical.propDecidable _)
          Polynomial.X 0) n).det = (tridiagMatrix a b d n).det
  rw [tridiagMatrix_eq_tridiagonalMatrix, tridiagMatrix_eq_tridiagonalMatrix, RingHom.map_det,
    mapMatrix_tridiagonalMatrix]
  have hb : (fun j ↦ (Polynomial.evalRingHom (0 : K)) (Polynomial.C (b j))) = b := by
    ext j; simp
  have hd :
      (fun r ↦ (Polynomial.evalRingHom (0 : K))
        (Polynomial.C (d r) +
          @ite _ (r + 1 < n ∧ detgtriRaw a b d r = 0) (Classical.propDecidable _)
            Polynomial.X 0)) = d := by
    ext r
    rw [map_add]
    by_cases h : r + 1 < n ∧ detgtriRaw a b d r = 0
    · rw [ite_eq_left h]
      simp
    · rw [ite_eq_right h]
      simp
  have ha : (fun i ↦ (Polynomial.evalRingHom (0 : K)) (Polynomial.C (a i))) = a := by
    ext i; simp
  rw [hb, hd, ha]

/-- When all preceding pivots `tridiagPivot a b d j` (`j < r`) are nonzero, `detgtriRaw a b d r`
simplifies to the constant rational function `RatFunc.C (tridiagPivot a b d r)`. -/
theorem detgtriRaw_eq_C_tridiagPivot (a b d : ℕ → K) {r : ℕ}
    (hc : ∀ j < r, tridiagPivot a b d j ≠ 0) :
    detgtriRaw a b d r = RatFunc.C (tridiagPivot a b d r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hprev := ih fun j hj ↦ hc j (Nat.lt_succ_of_lt hj)
    have hcr : tridiagPivot a b d r ≠ 0 := hc r (Nat.lt_succ_self r)
    have hne : detgtriRaw a b d r ≠ 0 := by
      rw [hprev]
      exact (RatFunc.C_injective.ne_iff' (map_zero RatFunc.C)).mpr hcr
    rw [detgtriRaw_succ, ite_eq_right hne, hprev, tridiagPivot_succ, map_sub, map_div₀, map_mul]

/-- When all leading pivots `tridiagPivot a b d i` (`i + 1 < n`) are nonzero, the `DETGTRI`
symbolic product `detgtriPoly a b d n` collapses to the constant rational function
`RatFunc.C (∏ i : Fin n, tridiagPivot a b d i)`. -/
theorem detgtriPoly_eq_C_of_forall_pivot_ne_zero (a b d : ℕ → K) (n : ℕ)
    (hc : ∀ i, i + 1 < n → tridiagPivot a b d i ≠ 0) :
    detgtriPoly a b d n = RatFunc.C (∏ i : Fin n, tridiagPivot a b d i) := by
  rw [detgtriPoly_def, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hraw : detgtriRaw a b d i = RatFunc.C (tridiagPivot a b d i) :=
    detgtriRaw_eq_C_tridiagPivot a b d fun j hj ↦ hc j (by omega)
  rw [detgtriFactor_def]
  by_cases hi : (i : ℕ) + 1 < n
  · have hne : detgtriRaw a b d i ≠ 0 := by
      rw [hraw]
      exact (RatFunc.C_injective.ne_iff' (map_zero RatFunc.C)).mpr (hc i hi)
    rw [ite_eq_right (fun h ↦ hne h.2), hraw]
  · rw [ite_eq_right (fun h ↦ hi h.1), hraw]

/-- Non-degenerate witness on `Fin 3` over `ℚ` where all leading pivots are nonzero (`c₀ = 3`,
`c₁ = 7 / 3`, `c₂ = 15 / 7`): `detgtriPoly` collapses to `RatFunc.C 15` and agrees with
`detgtriDet`, `threeTermDet`, and `(tridiagMatrix a b d 3).det`. -/
theorem detgtriPoly_witness_nonzero_pivots :
    let a : ℕ → ℚ := fun _ ↦ 1
    let b : ℕ → ℚ := fun _ ↦ 2
    let d : ℕ → ℚ := fun _ ↦ 3
    (∀ i, i + 1 < 3 → tridiagPivot a b d i ≠ 0) ∧
      detgtriPoly a b d 3 = RatFunc.C 15 ∧
      detgtriDet a b d 3 = 15 ∧
      threeTermDet a b d 3 = 15 ∧
      (tridiagMatrix a b d 3).det = 15 := by
  intro a b d
  have hc0 : tridiagPivot a b d 0 = 3 := tridiagPivot_zero a b d
  have hc1 : tridiagPivot a b d 1 = 7 / 3 := by
    rw [tridiagPivot_succ, hc0]
    norm_num [a, b, d]
  have hc2 : tridiagPivot a b d 2 = 15 / 7 := by
    rw [tridiagPivot_succ, hc1]
    norm_num [a, b, d]
  have hpiv : ∀ i, i + 1 < 3 → tridiagPivot a b d i ≠ 0 := by
    intro i hi
    rcases i with _ | _ | i
    · rw [hc0]; norm_num
    · rw [hc1]; norm_num
    · omega
  have hprod : (∏ i : Fin 3, tridiagPivot a b d i) = 15 := by
    simp only [Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, hc0, hc1, hc2]
    norm_num
  have hpoly : detgtriPoly a b d 3 = RatFunc.C 15 := by
    rw [detgtriPoly_eq_C_of_forall_pivot_ne_zero a b d 3 hpiv, hprod]
  have hdet : (tridiagMatrix a b d 3).det = 15 := by
    rw [det_tridiagMatrix_add_two, det_tridiagMatrix_add_two, det_tridiagMatrix_one,
      det_tridiagMatrix_zero]
    norm_num [a, b, d]
  exact ⟨hpiv, hpoly, by rw [detgtriDet_eq_det, hdet], by rw [threeTermDet_eq_det, hdet], hdet⟩

/-- Symbolic `DETGTRI` witness when `c₁ = d 0 = 0` on `Fin 3` over `ℚ`: `detgtriPoly` acquires
non-constant `RatFunc.X` terms (`RatFunc.X * (2 - 1 / RatFunc.X) * (3 - 1 / (2 - 1 / RatFunc.X))`)
whose evaluation at `0` recovers `(tridiagMatrix a b d 3).det = -3`. -/
theorem detgtriPoly_witness_first_pivot_zero :
    let a : ℕ → ℚ := fun _ ↦ 1
    let b : ℕ → ℚ := fun _ ↦ 1
    let d : ℕ → ℚ := fun i ↦ if i = 0 then 0 else (i + 1 : ℚ)
    detgtriFactor a b d 3 0 = RatFunc.X ∧
      detgtriPoly a b d 3 =
        RatFunc.X * (RatFunc.C 2 - 1 / RatFunc.X) *
          (RatFunc.C 3 - 1 / (RatFunc.C 2 - 1 / RatFunc.X)) ∧
      detgtriDet a b d 3 = -3 ∧ (tridiagMatrix a b d 3).det = -3 := by
  intro a b d
  have hd0 : d 0 = 0 := rfl
  have hd1 : d 1 = 2 := by norm_num [d]
  have hd2 : d 2 = 3 := by norm_num [d]
  have hraw0 : detgtriRaw a b d 0 = 0 := by simp [hd0]
  have hfac0 : detgtriFactor a b d 3 0 = RatFunc.X := by
    rw [detgtriFactor_def, ite_eq_left ⟨by omega, hraw0⟩]
  have hraw1 : detgtriRaw a b d 1 = RatFunc.C 2 - 1 / RatFunc.X := by
    rw [detgtriRaw_succ, ite_eq_left hraw0, hd1]
    simp [a, b]
  have hraw1_ne : detgtriRaw a b d 1 ≠ 0 := by
    rw [hraw1]
    intro hzero
    have hmul : (RatFunc.C (2 : ℚ) - 1 / RatFunc.X) * RatFunc.X = 0 * RatFunc.X :=
      congrArg (· * RatFunc.X) hzero
    rw [sub_mul, div_mul_cancel₀ _ RatFunc.X_ne_zero, zero_mul, sub_eq_zero] at hmul
    have halg :
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C 2 * Polynomial.X) =
          algebraMap (Polynomial ℚ) (RatFunc ℚ) 1 := by
      simpa [RatFunc.algebraMap_C, RatFunc.algebraMap_X] using hmul
    have hpoly : Polynomial.C (2 : ℚ) * Polynomial.X = 1 :=
      RatFunc.algebraMap_injective ℚ halg
    have heval := congrArg (Polynomial.eval (0 : ℚ)) hpoly
    simp at heval
  have hfac1 : detgtriFactor a b d 3 1 = RatFunc.C 2 - 1 / RatFunc.X := by
    rw [detgtriFactor_def, ite_eq_right (fun h ↦ hraw1_ne h.2), hraw1]
  have hraw2 : detgtriRaw a b d 2 = RatFunc.C 3 - 1 / (RatFunc.C 2 - 1 / RatFunc.X) := by
    rw [detgtriRaw_succ, ite_eq_right hraw1_ne, hraw1, hd2]
    simp [a, b]
  have hfac2 : detgtriFactor a b d 3 2 = RatFunc.C 3 - 1 / (RatFunc.C 2 - 1 / RatFunc.X) := by
    rw [detgtriFactor_def, ite_eq_right (fun h ↦ by omega), hraw2]
  have hpoly :
      detgtriPoly a b d 3 =
        RatFunc.X * (RatFunc.C 2 - 1 / RatFunc.X) *
          (RatFunc.C 3 - 1 / (RatFunc.C 2 - 1 / RatFunc.X)) := by
    rw [detgtriPoly_def, Fin.prod_univ_three]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) hfac0 hfac1) hfac2
  have hdet : (tridiagMatrix a b d 3).det = -3 := by
    rw [det_tridiagMatrix_add_two, det_tridiagMatrix_add_two, det_tridiagMatrix_one,
      det_tridiagMatrix_zero]
    norm_num [a, b, d]
  exact ⟨hfac0, hpoly, by rw [detgtriDet_eq_det, hdet], hdet⟩

end DETGTRI

end Papers.arxiv_2207_11157

