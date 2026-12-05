module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michio Seto, "A Fock space approach to the
   theory of strictly positive kernels", arXiv:2208.02980, https://arxiv.org/abs/2208.02980.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov

/-!
# Reproducing Kernels, Finite Separation, Power-Series Convergence, and Weighted Fibers

Core bridges and paper-specific preliminaries for Michio Seto, *An unbounded approach to the
theory of kernel functions* (`arXiv:2208.02980v2`), reusing canonical `Matrix.PosSemidef`,
`Matrix.IsStrictlyPosDef`, `Matrix.PosDef.hadamard`, and `TauCeti.powerSeriesKernel`.

## Main declarations

- `Papers.«arxiv-2208.02980».rkhs_kernel_apply_one`,
  `Papers.«arxiv-2208.02980».posSemidef_of_rkhs`,
  `Papers.«arxiv-2208.02980».posSemidef_inner_swap`,
  `Papers.«arxiv-2208.02980».isStrictlyPosDef_of_rkhs_linearIndependent`: reproducing-kernel
  bridges to `Matrix.PosSemidef` and `Matrix.IsStrictlyPosDef`.
- `Papers.«arxiv-2208.02980».IsFinitelySeparated`: Definition 3.2 (`arXiv:2208.02980v2`), finite
  point-separation property of an `RKHS`.
- `Papers.«arxiv-2208.02980».summable_powerSeriesKernel`: pointwise diagonal summability
  implies off-diagonal summability of `TauCeti.powerSeriesKernel`.
- `Papers.«arxiv-2208.02980».exists_linearFunctional_injective`: existence of a vector in the
  span of a finite injective family separating all members via inner products over `[RCLike 𝕜]`.
- `Papers.«arxiv-2208.02980».WeightedDiag`: $a_n$-weighted Hilbert-space summand used in the
  Fock direct sum $\mathcal{F} = \bigoplus_{n=0}^\infty a_n \mathcal{H}_k^n$.
-/

public section

namespace Papers.arxiv_2208_02980

open ComplexConjugate InnerProductSpace Matrix RKHS
open scoped ComplexOrder Topology

/-! ### Kernel and RKHS bridges -/

/-- The scalar reproducing kernel of a complete `RKHS` satisfies
`RKHS.kernel H x y 1 = ⟪RKHS.kerFun H x 1, RKHS.kerFun H y 1⟫_𝕜`. -/
theorem rkhs_kernel_apply_one {𝕜 H X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H X 𝕜]
    (x y : X) :
    RKHS.kernel H x y 1 = ⟪RKHS.kerFun H x 1, RKHS.kerFun H y 1⟫_𝕜 := by
  have h := RKHS.kernel_inner (H := H) x y 1 1
  simp only [RCLike.inner_apply, one_mul] at h
  have hconj := congrArg (starRingEnd 𝕜) h
  simpa only [starRingEnd_self_apply, inner_conj_symm] using hconj

/-- Any map `Φ : X → E` into an `RCLike`-inner-product space defines a positive-semidefinite
kernel `k(x, y) = ⟪Φ y, Φ x⟫_𝕜`. -/
theorem posSemidef_inner_swap.{u_k, u_x, u_e} {𝕜 : Type u_k} {X : Type u_x} {E : Type u_e}
    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (Φ : X → E) :
    Matrix.PosSemidef (fun x y => ⟪Φ y, Φ x⟫_𝕜) := by
  rw [TauCeti.posSemidef_iff_finite_sum.{u_k, u_x, 0}]
  refine ⟨fun a b => by simpa only [RCLike.star_def] using inner_conj_symm (Φ a) (Φ b),
    fun {ι} _ v c => ?_⟩
  have hsum : ∑ i : ι, ∑ j : ι, star (c i) * ⟪Φ (v j), Φ (v i)⟫_𝕜 * c j =
      ⟪∑ j : ι, conj (c j) • Φ (v j), ∑ i : ι, conj (c i) • Φ (v i)⟫_𝕜 := by
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.star_def,
      starRingEnd_self_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsum, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
  exact RCLike.ofReal_nonneg.mpr (sq_nonneg _)

/-- The scalar reproducing kernel of any complete `RKHS` is positive semidefinite. -/
theorem posSemidef_of_rkhs {𝕜 H X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H X 𝕜] :
    Matrix.PosSemidef (fun x y => RKHS.kernel H x y 1) := by
  have heq : (fun x y => RKHS.kernel H x y 1) =
      fun x y => conj ⟪RKHS.kerFun H y 1, RKHS.kerFun H x 1⟫_𝕜 := by
    ext x y
    rw [rkhs_kernel_apply_one, inner_conj_symm]
  exact heq ▸ (posSemidef_inner_swap (fun x : X => RKHS.kerFun H x 1)).conj

/-- Diagonal entries of a positive-semidefinite scalar kernel have nonnegative real part. -/
theorem re_diag_nonneg_of_posSemidef {𝕜 X : Type*} [RCLike 𝕜] {k : X → X → 𝕜}
    (hk : Matrix.PosSemidef k) (x : X) : 0 ≤ RCLike.re (k x x) :=
  (RCLike.nonneg_iff.mp (by simpa using hk.diag_nonneg (i := x))).1

/-- Diagonal entries of a positive-semidefinite scalar kernel have vanishing imaginary part. -/
theorem im_diag_eq_zero_of_posSemidef {𝕜 X : Type*} [RCLike 𝕜] {k : X → X → 𝕜}
    (hk : Matrix.PosSemidef k) (x : X) : RCLike.im (k x x) = 0 :=
  (RCLike.nonneg_iff.mp (by simpa using hk.diag_nonneg (i := x))).2

/-- Cauchy–Schwarz inequality for a positive-semidefinite kernel:
`‖k x y‖ ^ 2 ≤ re (k x x) * re (k y y)`. -/
theorem norm_sq_le_of_posSemidef {𝕜 X : Type*} [RCLike 𝕜] {k : X → X → 𝕜}
    (hk : Matrix.PosSemidef k) (x y : X) :
    ‖k x y‖ ^ 2 ≤ RCLike.re (k x x) * RCLike.re (k y y) := by
  rw [← RCLike.normSq_eq_def']
  exact hk.normSq_le x y

/-- If the kernel vectors `RKHS.kerFun H (x i) 1` are linearly independent for every finite
injective family `x : Fin n → X`, then the scalar kernel of `H` is strictly positive definite. -/
theorem isStrictlyPosDef_of_rkhs_linearIndependent {𝕜 H X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H X 𝕜]
    (hli : ∀ {n : ℕ} {x : Fin n → X}, Function.Injective x →
      LinearIndependent 𝕜 (fun i : Fin n => RKHS.kerFun H (x i) 1)) :
    Matrix.IsStrictlyPosDef (fun x y => RKHS.kernel H x y 1) := by
  rw [Matrix.isStrictlyPosDef_iff_sum_pos]
  refine ⟨fun x y => by simpa only [RCLike.star_def] using
    (posSemidef_of_rkhs (H := H)).isHermitian.apply y x, fun n x hx c hc => ?_⟩
  have hsum :
      ∑ i, ∑ j, conj (c i) * RKHS.kernel H (x i) (x j) 1 * c j =
        ⟪∑ i, c i • RKHS.kerFun H (x i) 1, ∑ j, c j • RKHS.kerFun H (x j) 1⟫_𝕜 := by
    simp_rw [rkhs_kernel_apply_one]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hsum, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_pos]
  have hne : ∑ i, c i • RKHS.kerFun H (x i) 1 ≠ 0 := by
    intro hzero
    have hli' := hli hx
    rw [Fintype.linearIndependent_iff] at hli'
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
    exact hi (hli' c hzero i)
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

/-- Seto's Section 1 characterization of a positive-semidefinite kernel:
self-adjointness `k y x = conj (k x y)` and `0 ≤ ∑ i, ∑ j, c i * conj (c j) * k (x i) (x j)`
for every `n ≥ 1`, `x : Fin n → X`, and `c : Fin n → 𝕜`. -/
theorem posSemidef_iff_seto_sum_nonneg {𝕜 X : Type*} [RCLike 𝕜] {k : X → X → 𝕜} :
    Matrix.PosSemidef k ↔
      (∀ x y : X, k y x = conj (k x y)) ∧
      ∀ (n : ℕ), 0 < n → ∀ (x : Fin n → X) (c : Fin n → 𝕜),
        0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * conj (c j) * k (x i) (x j) := by
  rw [TauCeti.posSemidef_iff_finite_sum.{_, _, 0}]
  constructor
  · rintro ⟨hsym, hpos⟩
    refine ⟨fun x y => ?_, fun n _ x c => ?_⟩
    · simpa only [RCLike.star_def] using (hsym x y).symm
    · have hnn := hpos x (fun i => conj (c i))
      have hsum :
          (∑ i : Fin n, ∑ j : Fin n, c i * conj (c j) * k (x i) (x j)) =
            ∑ i : Fin n, ∑ j : Fin n,
              star (conj (c i)) * k (x i) (x j) * conj (c j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [RCLike.star_def, starRingEnd_self_apply]
        ring
      rwa [hsum]
  · rintro ⟨hsym, hpos⟩
    refine ⟨fun a b => by simpa only [RCLike.star_def] using (hsym a b).symm,
      fun {ι} _ v d => ?_⟩
    by_cases hcard : Fintype.card ι = 0
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
      simp
    · have hn : 0 < Fintype.card ι := Nat.pos_of_ne_zero hcard
      let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
      have hnn := hpos (Fintype.card ι) hn (fun i => v (e i)) (fun i => conj (d (e i)))
      have hsum :
          (∑ i : Fin (Fintype.card ι), ∑ j : Fin (Fintype.card ι),
              conj (d (e i)) * conj (conj (d (e j))) * k (v (e i)) (v (e j))) =
            ∑ i : ι, ∑ j : ι, star (d i) * k (v i) (v j) * d j := by
        refine Fintype.sum_equiv e _ _ fun i => ?_
        refine Fintype.sum_equiv e _ _ fun j => ?_
        simp only [RCLike.star_def, starRingEnd_self_apply]
        ring
      rwa [← hsum]

/-- Seto's Section 1 characterization of a strictly positive kernel:
self-adjointness `k y x = conj (k x y)` and `0 < ∑ i, ∑ j, c i * conj (c j) * k (x i) (x j)`
for every `n ≥ 1`, injective `x : Fin n → X`, and nonzero `c : Fin n → 𝕜`. -/
theorem isStrictlyPosDef_iff_seto_sum_pos {𝕜 X : Type*} [RCLike 𝕜] {k : X → X → 𝕜} :
    Matrix.IsStrictlyPosDef k ↔
      (∀ x y : X, k y x = conj (k x y)) ∧
      ∀ (n : ℕ), 0 < n → ∀ (x : Fin n → X), Function.Injective x →
        ∀ (c : Fin n → 𝕜), c ≠ 0 →
          0 < ∑ i : Fin n, ∑ j : Fin n, c i * conj (c j) * k (x i) (x j) := by
  rw [Matrix.isStrictlyPosDef_iff_sum_pos]
  constructor
  · rintro ⟨hsym, hpos⟩
    refine ⟨fun x y => (hsym x y).symm, fun n _ x hx c hc => ?_⟩
    have hc' : (fun i => conj (c i)) ≠ 0 := by
      intro h0
      apply hc
      ext i
      exact (starRingEnd 𝕜).injective (by simpa using congrFun h0 i)
    have hp := hpos n x hx (fun i => conj (c i)) hc'
    have hsum :
        (∑ i : Fin n, ∑ j : Fin n, c i * conj (c j) * k (x i) (x j)) =
          ∑ i : Fin n, ∑ j : Fin n, conj (conj (c i)) * k (x i) (x j) * conj (c j) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [starRingEnd_self_apply]
      ring
    rwa [hsum]
  · rintro ⟨hsym, hpos⟩
    refine ⟨fun x y => (hsym x y).symm, fun n x hx c hc => ?_⟩
    cases n with
    | zero => exact False.elim (hc (Subsingleton.elim c 0))
    | succ m =>
        have hc' : (fun i => conj (c i)) ≠ 0 := by
          intro h0
          apply hc
          ext i
          exact (starRingEnd 𝕜).injective (by simpa using congrFun h0 i)
        have hp := hpos (m + 1) (Nat.succ_pos m) x hx (fun i => conj (c i)) hc'
        have hsum :
            (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), conj (c i) * k (x i) (x j) * c j) =
              ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
                conj (c i) * conj (conj (c j)) * k (x i) (x j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp only [starRingEnd_self_apply]
          ring
        rwa [hsum]

/-! ### Finite separation and power-series kernels -/

/-- Definition 3.2 (Seto): `X` is finitely separated by a reproducing kernel Hilbert space `H`
over `𝕜` if for every `n : ℕ` and every `n` distinct points `x : Fin n → X`, there exists a
function `ψ : H` taking pairwise distinct values at the points `x i`. -/
def IsFinitelySeparated (𝕜 H X : Type*) [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [RKHS 𝕜 H X 𝕜] : Prop :=
  ∀ (n : ℕ) (x : Fin n → X), Function.Injective x →
    ∃ ψ : H, Function.Injective (fun i => ψ (x i))

/-- Definitional characterization of `IsFinitelySeparated`. -/
theorem isFinitelySeparated_def (𝕜 H X : Type*) [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [RKHS 𝕜 H X 𝕜] :
    IsFinitelySeparated 𝕜 H X ↔
      ∀ (n : ℕ) (x : Fin n → X), Function.Injective x →
        ∃ ψ : H, Function.Injective (fun i => ψ (x i)) :=
  Iff.rfl

/-- Positive-integer characterization of `IsFinitelySeparated` (matching Seto's `n ≥ 1`). -/
theorem isFinitelySeparated_iff_pos (𝕜 H X : Type*) [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [RKHS 𝕜 H X 𝕜] :
    IsFinitelySeparated 𝕜 H X ↔
      ∀ (n : ℕ), 0 < n → ∀ (x : Fin n → X), Function.Injective x →
        ∃ ψ : H, Function.Injective (fun i => ψ (x i)) := by
  constructor
  · intro h n _ x hx
    exact h n x hx
  · intro h n x hx
    cases n with
    | zero => exact ⟨0, fun i => i.elim0⟩
    | succ m => exact h (m + 1) (Nat.succ_pos m) x hx

/-- Absolute convergence of `TauCeti.powerSeriesKernel a k x y` for all `x, y` from pointwise
diagonal summability. -/
theorem summable_powerSeriesKernel {𝕜 X : Type*} [RCLike 𝕜] {a : ℕ → ℝ} {k : X → X → 𝕜}
    (hk : Matrix.PosSemidef k) (ha_nonneg : ∀ n, 0 ≤ a n)
    (ha_sum : ∀ x, Summable (fun n => a n * (RCLike.re (k x x)) ^ n)) (x y : X) :
    Summable (fun n : ℕ => (a n : 𝕜) * (k x y) ^ n) := by
  refine Summable.of_norm_bounded (((ha_sum x).add (ha_sum y)).div_const 2) fun n => ?_
  have hx : 0 ≤ RCLike.re (k x x) := re_diag_nonneg_of_posSemidef hk x
  have hy : 0 ≤ RCLike.re (k y y) := re_diag_nonneg_of_posSemidef hk y
  have hcs : ‖k x y‖ ≤ Real.sqrt (RCLike.re (k x x)) * Real.sqrt (RCLike.re (k y y)) := by
    rw [← Real.sqrt_mul hx]
    exact Real.le_sqrt_of_sq_le (norm_sq_le_of_posSemidef hk x y)
  have hpow : ‖k x y‖ ^ n ≤
      (Real.sqrt (RCLike.re (k x x))) ^ n * (Real.sqrt (RCLike.re (k y y))) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hcs n
  have hamgm :
      (Real.sqrt (RCLike.re (k x x))) ^ n * (Real.sqrt (RCLike.re (k y y))) ^ n ≤
        ((RCLike.re (k x x)) ^ n + (RCLike.re (k y y)) ^ n) / 2 := by
    have hsq :
        0 ≤ ((Real.sqrt (RCLike.re (k x x))) ^ n - (Real.sqrt (RCLike.re (k y y))) ^ n) ^ 2 :=
      sq_nonneg _
    have h1 : ((Real.sqrt (RCLike.re (k x x))) ^ n) ^ 2 = (RCLike.re (k x x)) ^ n := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hx]
    have h2 : ((Real.sqrt (RCLike.re (k y y))) ^ n) ^ 2 = (RCLike.re (k y y)) ^ n := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hy]
    linarith [show ((Real.sqrt (RCLike.re (k x x))) ^ n - (Real.sqrt (RCLike.re (k y y))) ^ n) ^ 2 =
      ((Real.sqrt (RCLike.re (k x x))) ^ n) ^ 2 -
        2 * ((Real.sqrt (RCLike.re (k x x))) ^ n * (Real.sqrt (RCLike.re (k y y))) ^ n) +
        ((Real.sqrt (RCLike.re (k y y))) ^ n) ^ 2 by ring]
  simp only [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (ha_nonneg n), norm_pow]
  calc
    a n * ‖k x y‖ ^ n ≤
        a n * (((RCLike.re (k x x)) ^ n + (RCLike.re (k y y)) ^ n) / 2) :=
      mul_le_mul_of_nonneg_left (hpow.trans hamgm) (ha_nonneg n)
    _ = (a n * (RCLike.re (k x x)) ^ n + a n * (RCLike.re (k y y)) ^ n) / 2 := by ring

/-! ### Functional separation in `RCLike`-inner-product spaces -/

private theorem exists_inner_ne_zero_list {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (S : Submodule 𝕜 E) :
    ∀ L : List E, (∀ w ∈ L, w ∈ S ∧ w ≠ 0) → ∃ z ∈ S, ∀ w ∈ L, ⟪z, w⟫_𝕜 ≠ 0
  | [], _ => ⟨0, S.zero_mem, fun _ h => by cases h⟩
  | w :: L, hL => by
      classical
      have hwS : w ∈ S := (hL w List.mem_cons_self).1
      have hw0 : w ≠ 0 := (hL w List.mem_cons_self).2
      obtain ⟨z₀, hz₀S, hz₀L⟩ :=
        exists_inner_ne_zero_list S L fun u hu => hL u (List.mem_cons_of_mem w hu)
      by_cases hzw : ⟪z₀, w⟫_𝕜 ≠ 0
      · refine ⟨z₀, hz₀S, fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hzw
        · exact hz₀L u hu'
      · push Not at hzw
        let bad : Finset ℝ :=
          insert 0 (L.toFinset.image fun u => -(RCLike.re (⟪z₀, u⟫_𝕜 / ⟪w, u⟫_𝕜)))
        obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
        have ht0 : t ≠ 0 := fun h => ht (by simp [bad, h])
        refine ⟨z₀ + (t : 𝕜) • w, S.add_mem hz₀S (S.smul_mem (t : 𝕜) hwS), fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hu'
        · simp only [inner_add_left, hzw, zero_add, inner_smul_left, RCLike.conj_ofReal]
          exact mul_ne_zero (RCLike.ofReal_ne_zero.mpr ht0) (inner_self_ne_zero.mpr hw0)
        · simp only [inner_add_left, inner_smul_left, RCLike.conj_ofReal]
          intro heq
          by_cases hwu : ⟪w, u⟫_𝕜 = 0
          · rw [hwu, mul_zero, add_zero] at heq
            exact hz₀L u hu' heq
          · have hdiv : (t : 𝕜) = -(⟪z₀, u⟫_𝕜 / ⟪w, u⟫_𝕜) := by
              rw [eq_neg_iff_add_eq_zero, add_comm]
              apply mul_right_cancel₀ hwu
              rw [add_mul, div_mul_cancel₀ _ hwu, zero_mul]
              exact heq
            have htre : t = -(RCLike.re (⟪z₀, u⟫_𝕜 / ⟪w, u⟫_𝕜)) := by
              have hre := congrArg RCLike.re hdiv
              simpa using hre
            apply ht
            simp only [bad, Finset.mem_insert, Finset.mem_image, List.mem_toFinset]
            right
            exact ⟨u, hu', htre.symm⟩

/-- Given a finite injective family `v : Fin n → E` in an `RCLike`-inner-product space `E`,
there exists `z ∈ Submodule.span 𝕜 (Set.range v)` such that `i ↦ ⟪z, v i⟫_𝕜` is injective. -/
theorem exists_linearFunctional_injective {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] {n : ℕ} {v : Fin n → E}
    (hv : Function.Injective v) :
    ∃ z ∈ Submodule.span 𝕜 (Set.range v), Function.Injective (fun i : Fin n => ⟪z, v i⟫_𝕜) := by
  classical
  let S : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range v)
  let pairs := (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)).toList
  let diffs : List E := pairs.map fun p => v p.1 - v p.2
  have hdiffs : ∀ w ∈ diffs, w ∈ S ∧ w ≠ 0 := by
    intro w hw
    rw [List.mem_map] at hw
    obtain ⟨p, hp, rfl⟩ := hw
    rw [Finset.mem_toList, Finset.mem_filter] at hp
    refine ⟨S.sub_mem (Submodule.subset_span ⟨p.1, rfl⟩) (Submodule.subset_span ⟨p.2, rfl⟩), ?_⟩
    exact sub_ne_zero.mpr (hv.ne hp.2)
  obtain ⟨z, hzS, hz⟩ := exists_inner_ne_zero_list S diffs hdiffs
  refine ⟨z, hzS, fun i j hij => ?_⟩
  dsimp only at hij
  by_contra hne
  have hmem : v i - v j ∈ diffs := by
    rw [List.mem_map]
    refine ⟨(i, j), ?_, rfl⟩
    rw [Finset.mem_toList, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hne⟩
  have hsub : ⟪z, v i - v j⟫_𝕜 = 0 := by
    rw [inner_sub_right, hij, sub_self]
  exact hz (v i - v j) hmem hsub

/-! ### Weighted Fock-space summand -/

/-- The $n$-th weighted summand $a_n E_n$ of an $\ell^2$-direct sum, equipped with the rescaled
inner product `a n * ⟪u, v⟫` for `0 < a n`. -/
structure WeightedDiag (𝕜 : Type*) (E : ℕ → Type*) (a : ℕ → ℝ) (ha_pos : ∀ n, 0 < a n)
    (n : ℕ) where
  /-- Underlying vector in `E n`. -/
  val : E n

namespace WeightedDiag

variable {𝕜 : Type*} {E : ℕ → Type*} {a : ℕ → ℝ} {ha_pos : ∀ n, 0 < a n} {n : ℕ}

@[ext]
theorem ext {u v : WeightedDiag 𝕜 E a ha_pos n} (h : u.val = v.val) : u = v := by
  cases u; cases v; cases h; rfl

instance [AddCommGroup (E n)] : AddCommGroup (WeightedDiag 𝕜 E a ha_pos n) where
  add u v := ⟨u.val + v.val⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  neg u := ⟨-u.val⟩
  neg_add_cancel _ := ext (neg_add_cancel _)
  sub u v := ⟨u.val - v.val⟩
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  add_comm _ _ := ext (add_comm _ _)
  nsmul k u := ⟨k • u.val⟩
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul k u := ⟨k • u.val⟩
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' k u := ext (SubNegMonoid.zsmul_succ' k u.val)
  zsmul_neg' k u := ext (SubNegMonoid.zsmul_neg' k u.val)

instance [RCLike 𝕜] [AddCommGroup (E n)] [Module 𝕜 (E n)] :
    Module 𝕜 (WeightedDiag 𝕜 E a ha_pos n) where
  smul c u := ⟨c • u.val⟩
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul u := ext (zero_smul 𝕜 u.val)

@[simp] theorem val_zero [AddCommGroup (E n)] :
    (0 : WeightedDiag 𝕜 E a ha_pos n).val = 0 := rfl
@[simp] theorem val_add [AddCommGroup (E n)] (u v : WeightedDiag 𝕜 E a ha_pos n) :
    (u + v).val = u.val + v.val := rfl
@[simp] theorem val_sub [AddCommGroup (E n)] (u v : WeightedDiag 𝕜 E a ha_pos n) :
    (u - v).val = u.val - v.val := rfl
@[simp] theorem val_neg [AddCommGroup (E n)] (u : WeightedDiag 𝕜 E a ha_pos n) :
    (-u).val = -u.val := rfl
@[simp] theorem val_smul [RCLike 𝕜] [AddCommGroup (E n)] [Module 𝕜 (E n)]
    (c : 𝕜) (u : WeightedDiag 𝕜 E a ha_pos n) :
    (c • u).val = c • u.val := rfl

/-- Weighted inner product space core on `WeightedDiag 𝕜 E a ha_pos n`. -/
@[expose, instance_reducible]
noncomputable def weightedCore [RCLike 𝕜]
    [NormedAddCommGroup (E n)] [InnerProductSpace 𝕜 (E n)] (ha : 0 < a n) :
    InnerProductSpace.Core 𝕜 (WeightedDiag 𝕜 E a ha_pos n) where
  inner u v := (a n : 𝕜) * ⟪u.val, v.val⟫_𝕜
  conj_inner_symm u v := by
    simp only [map_mul, RCLike.conj_ofReal, inner_conj_symm]
  add_left u v w := by
    simp only [val_add, inner_add_left, mul_add]
  smul_left c u v := by
    simp only [val_smul, inner_smul_left]
    ring
  re_inner_nonneg u := by
    simp only [RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg ha.le inner_self_nonneg
  definite u hu := by
    have hmul : (a n : 𝕜) * ⟪u.val, u.val⟫_𝕜 = 0 := hu
    have ha0 : (a n : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr ha.ne'
    have hinner : ⟪u.val, u.val⟫_𝕜 = 0 := (mul_eq_zero.mp hmul).resolve_left ha0
    exact ext (inner_self_eq_zero.mp hinner)

noncomputable instance instNormedAddCommGroup [RCLike 𝕜]
    [NormedAddCommGroup (E n)] [InnerProductSpace 𝕜 (E n)] :
    NormedAddCommGroup (WeightedDiag 𝕜 E a ha_pos n) :=
  (weightedCore (𝕜 := 𝕜) (E := E) (ha_pos n)).toNormedAddCommGroup

noncomputable instance instInnerProductSpace [RCLike 𝕜]
    [NormedAddCommGroup (E n)] [InnerProductSpace 𝕜 (E n)] :
    InnerProductSpace 𝕜 (WeightedDiag 𝕜 E a ha_pos n) :=
  InnerProductSpace.ofCore (weightedCore (𝕜 := 𝕜) (E := E) (ha_pos n)).toCore

theorem inner_eq [RCLike 𝕜]
    [NormedAddCommGroup (E n)] [InnerProductSpace 𝕜 (E n)]
    (u v : WeightedDiag 𝕜 E a ha_pos n) :
    ⟪u, v⟫_𝕜 = (a n : 𝕜) * ⟪u.val, v.val⟫_𝕜 :=
  rfl

theorem norm_sq_eq [RCLike 𝕜]
    [NormedAddCommGroup (E n)] [InnerProductSpace 𝕜 (E n)]
    (u : WeightedDiag 𝕜 E a ha_pos n) :
    ‖u‖ ^ 2 = a n * ‖u.val‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), inner_eq, ← inner_self_eq_norm_sq (𝕜 := 𝕜)]
  simp [RCLike.mul_re]

noncomputable instance instCompleteSpace [RCLike 𝕜]
    [NormedAddCommGroup (E n)] [InnerProductSpace 𝕜 (E n)] [CompleteSpace (E n)] :
    CompleteSpace (WeightedDiag 𝕜 E a ha_pos n) := by
  let e : E n ≃ₗᵢ[𝕜] WeightedDiag 𝕜 E a ha_pos n :=
    { toFun := fun f => ⟨((Real.sqrt (a n))⁻¹ : 𝕜) • f⟩
      invFun := fun u => (Real.sqrt (a n) : 𝕜) • u.val
      left_inv := fun f => by
        have hs : (Real.sqrt (a n) : 𝕜) ≠ 0 :=
          RCLike.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (ha_pos n))
        simp [smul_smul, mul_inv_cancel₀ hs]
      right_inv := fun u => by
        apply ext
        dsimp only
        have hs : (Real.sqrt (a n) : 𝕜) ≠ 0 :=
          RCLike.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (ha_pos n))
        rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
      map_add' := fun f g => WeightedDiag.ext (smul_add _ _ _)
      map_smul' := fun c f => WeightedDiag.ext (by simp [smul_smul, mul_comm])
      norm_map' := fun f => by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [norm_sq_eq (𝕜 := 𝕜)]
        change a n * ‖((Real.sqrt (a n))⁻¹ : 𝕜) • f‖ ^ 2 = ‖f‖ ^ 2
        rw [norm_smul, norm_inv, RCLike.norm_ofReal,
          abs_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, inv_pow, Real.sq_sqrt (ha_pos n).le]
        have ha0 : a n ≠ 0 := (ha_pos n).ne'
        field_simp }
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hc : CauchySeq (fun k => e.symm (u k)) :=
    e.symm.isometry.uniformContinuous.comp_cauchySeq hu
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨e x, ?_⟩
  have hcomp : Filter.Tendsto (fun k => e (e.symm (u k))) Filter.atTop (𝓝 (e x)) :=
    (e.continuous.tendsto x).comp hx
  simpa only [LinearIsometryEquiv.apply_symm_apply] using hcomp

end WeightedDiag

end Papers.arxiv_2208_02980
