module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xue Zhang, "Periodic multivariate formal
   power series", arXiv:2206.05525 (v1), https://arxiv.org/abs/2206.05525. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05525.PeriodicConjugacy

/-!
# One-Variable Power-Series Engine, Sparse Polynomial Evaluator, and Scalar Uniqueness

Develops shared one-dimensional and computational infrastructure for Sections 3, 5.2, and 6 of
`main.tex` (`arXiv:2206.05525v2`) under standard Lean axioms. All
declarations live in `namespace Papers.arxiv_2206_05525`:

1. **One-variable power-series bridge (`Fin 1`)**: scalar coefficient extractor `coeff1`, sequence
   constructor `seriesOfSeq` / `coordAutoOfSeq`, recursive univariate composition operators
   `mulFun`, `powFun`, `compFun`, `iterFun`, and the scalar periodic recurrence criterion
   `orderOf_eq_iff_coeff1_mul_succ`.
2. **Verified sparse 9-variable polynomial engine over `ℤ[ω]`**: normalized sparse monomials
   `Mono9`, quadratic integer pairs `ZExt`, polynomials `Poly9`, truncated power series `Series9`,
   and soundness theorems `evalPoly9_*`, `evalSeries9_*`.
3. **Scalar periodic uniqueness & helper lemmas**: explicit recurrence sequence `periodicScalarSeq`,
   `existsUnique_periodic_scalar`, primitive-root quadratic relations, `ℤ[ω₃]`/`ℤ[ω₄]`
   linear-independence lemmas over characteristic-`0` fields, and `scalar_check_eq` /
   `scalar_check_one` checking drivers.

## Main declarations (in `Papers.arxiv_2206_05525`)

- `coeff1`, `seriesOfSeq`, `coordAutoOfSeq`, `mulFun`, `powFun`, `compFun`, `iterFun`,
  `orderOf_eq_iff_coeff1_mul_succ`:
  one-variable power-series composition calculus and scalar `p`-periodic characterization.
- `Mono9`, `ZExt`, `Poly9`, `Series9`, `evalPoly9`, `evalSeries9`, `evalSeries9_iterSeries9`:
  verified sparse multivariate polynomial engine over quadratic integer rings.
- `periodicScalarSeq`, `existsUnique_periodic_scalar`, `int_add_mul_primitive_three_eq_zero`,
  `scalar_check_eq`, `scalar_check_one`:
  uniqueness of scalar `p`-periodic series, algebraic `ℤ[ω]` independence, and verification drivers.

## Source correspondence

* `main.tex` (`arXiv:2206.05525v2`): infrastructure supporting
  Section 3, Section 5.1,
  Section 5.2 (`p = 2, 3, 4` examples), and Section 6 (`f_a(x)`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_05525

open MvPowerSeries MvPowerSeries.CoordAuto

/-! ### One-variable coefficient bridge for `Fin 1` -/

section OneVarBridge

/-- Coefficient of `X₀ ^ n` in a one-variable power series `f : MvPowerSeries (Fin 1) R`. -/
@[expose] noncomputable def coeff1 {R : Type*} [Semiring R] (f : MvPowerSeries (Fin 1) R)
    (n : ℕ) : R :=
  coeff (Finsupp.single 0 n) f

/-- Definitional formula for `coeff1`. -/
theorem coeff1_def {R : Type*} [Semiring R] (f : MvPowerSeries (Fin 1) R) (n : ℕ) :
    coeff1 f n = coeff (Finsupp.single 0 n) f := rfl

@[simp]
lemma coeff1_zero {R : Type*} [Semiring R] (n : ℕ) :
    coeff1 (0 : MvPowerSeries (Fin 1) R) n = 0 :=
  coeff_zero _

@[simp]
lemma coeff1_add {R : Type*} [Semiring R] (f g : MvPowerSeries (Fin 1) R) (n : ℕ) :
    coeff1 (f + g) n = coeff1 f n + coeff1 g n :=
  map_add _ _ _

@[simp]
lemma coeff1_neg {R : Type*} [Ring R] (f : MvPowerSeries (Fin 1) R) (n : ℕ) :
    coeff1 (-f) n = -coeff1 f n :=
  map_neg _ _

@[simp]
lemma coeff1_sub {R : Type*} [Ring R] (f g : MvPowerSeries (Fin 1) R) (n : ℕ) :
    coeff1 (f - g) n = coeff1 f n - coeff1 g n :=
  map_sub _ _ _

@[simp]
lemma coeff1_smul {R : Type*} [CommRing R] (c : R) (f : MvPowerSeries (Fin 1) R) (n : ℕ) :
    coeff1 (c • f) n = c * coeff1 f n :=
  coeff_smul _ _ _

@[simp]
lemma coeff1_X {R : Type*} [Semiring R] (n : ℕ) :
    coeff1 (X 0 : MvPowerSeries (Fin 1) R) n = if n = 1 then 1 else 0 := by
  rw [coeff1, coeff_X]
  simp

/-- Constant coefficient of `f` equals `coeff1 f 0`. -/
lemma coeff1_constantCoeff_eq {R : Type*} [Semiring R] (f : MvPowerSeries (Fin 1) R) :
    coeff1 f 0 = constantCoeff f := by
  rw [coeff1, Finsupp.single_zero, coeff_zero_eq_constantCoeff]

private lemma finsupp_fin1_eq_single (d : Fin 1 →₀ ℕ) : d = Finsupp.single 0 (d 0) :=
  Finsupp.ext fun i ↦ by rw [Fin.eq_zero i, Finsupp.single_eq_same]

/-- Extensionality for one-variable multivariate power series via `coeff1`. -/
lemma mvFinOne_ext {R : Type*} [Semiring R] {f g : MvPowerSeries (Fin 1) R}
    (h : ∀ n, coeff1 f n = coeff1 g n) : f = g :=
  MvPowerSeries.ext fun d ↦ by rw [finsupp_fin1_eq_single d]; exact h (d 0)

/-- Construct a one-variable multivariate power series from its sequence of coefficients. -/
@[expose] def seriesOfSeq {R : Type*} (a : ℕ → R) : MvPowerSeries (Fin 1) R :=
  fun d ↦ a (d 0)

/-- Definitional formula for `seriesOfSeq`. -/
theorem seriesOfSeq_def {R : Type*} (a : ℕ → R) :
    seriesOfSeq a = (fun d : Fin 1 →₀ ℕ ↦ a (d 0)) := rfl

@[simp]
lemma coeff1_seriesOfSeq {R : Type*} [Semiring R] (a : ℕ → R) (n : ℕ) :
    coeff1 (seriesOfSeq a) n = a n := by
  simp [coeff1, seriesOfSeq, coeff_apply]

@[simp]
lemma constantCoeff_seriesOfSeq {R : Type*} [Semiring R] (a : ℕ → R) :
    constantCoeff (seriesOfSeq a) = a 0 := by
  rw [← coeff1_constantCoeff_eq, coeff1_seriesOfSeq]

/-- Wrap a coefficient sequence `a : ℕ → K` with `a 0 = 0` and `a 1 ≠ 0` into
`CoordAuto (Fin 1) K`. -/
@[expose] noncomputable def coordAutoOfSeq {K : Type*} [Field K] (a : ℕ → K) (h0 : a 0 = 0)
    (h1 : a 1 ≠ 0) : CoordAuto (Fin 1) K :=
  ⟨fun _ ↦ seriesOfSeq a, isFormalCoordAuto_iff_isUnit_det.mpr
    ⟨fun _ ↦ by simp [h0], by
      have hdet : originJacobian (fun _ : Fin 1 ↦ seriesOfSeq a) =
          Matrix.diagonal (fun _ : Fin 1 ↦ a 1) := by
        ext i j; obtain rfl : i = 0 := Fin.eq_zero i; obtain rfl : j = 0 := Fin.eq_zero j
        rw [originJacobian_eq_coeff_single, Matrix.diagonal_apply_eq]
        exact coeff1_seriesOfSeq a 1
      rw [hdet, Matrix.det_diagonal, Fin.prod_univ_one]; exact h1.isUnit⟩⟩

@[simp]
lemma coordAutoOfSeq_apply {K : Type*} [Field K] (a : ℕ → K) (h0 : a 0 = 0) (h1 : a 1 ≠ 0)
    (i : Fin 1) : ((coordAutoOfSeq a h0 h1 : CoordAuto (Fin 1) K) i) = seriesOfSeq a := rfl

/-- The origin Jacobian of `coordAutoOfSeq a h0 h1` is the scalar matrix `a 1 • 1`. -/
lemma jacobianHom_coordAutoOfSeq_scalar {K : Type*} [Field K] {a : ℕ → K} (h0 : a 0 = 0)
    (h1 : a 1 ≠ 0) :
    (jacobianHom (coordAutoOfSeq a h0 h1) : Matrix (Fin 1) (Fin 1) K) =
      a 1 • (1 : Matrix (Fin 1) (Fin 1) K) := by
  ext i j; obtain rfl : i = 0 := Fin.eq_zero i; obtain rfl : j = 0 := Fin.eq_zero j
  rw [jacobianHom_apply, originJacobian_eq_coeff_single, coordAutoOfSeq_apply,
    ← coeff1, coeff1_seriesOfSeq]
  simp

/-- Cauchy product on coefficient sequences. -/
@[expose] def mulFun {R : Type*} [Semiring R] (f g : ℕ → R) (d : ℕ) : R :=
  ∑ j ∈ Finset.range (d + 1), f j * g (d - j)

/-- Definitional formula for `mulFun`. -/
theorem mulFun_def {R : Type*} [Semiring R] (f g : ℕ → R) (d : ℕ) :
    mulFun f g d = ∑ j ∈ Finset.range (d + 1), f j * g (d - j) := rfl

/-- Repeated Cauchy powers on coefficient sequences (`f ^ m`). -/
@[expose] def powFun {R : Type*} [Semiring R] (f : ℕ → R) : ℕ → ℕ → R
  | 0, d => if d = 0 then 1 else 0
  | m + 1, d => mulFun f (powFun f m) d

/-- Degree-`0` base case for `powFun`. -/
lemma powFun_zero {R : Type*} [Semiring R] (f : ℕ → R) (d : ℕ) :
    powFun f 0 d = if d = 0 then 1 else 0 := rfl

/-- Successor recurrence for `powFun`. -/
lemma powFun_succ {R : Type*} [Semiring R] (f : ℕ → R) (m d : ℕ) :
    powFun f (m + 1) d = mulFun f (powFun f m) d := rfl

/-- Coefficient sequence of formal univariate composition `f ∘ g` (`g 0 = 0`). -/
@[expose] def compFun {R : Type*} [Semiring R] (f g : ℕ → R) (d : ℕ) : R :=
  ∑ m ∈ Finset.range (d + 1), f m * powFun g m d

/-- Definitional formula for `compFun`. -/
theorem compFun_def {R : Type*} [Semiring R] (f g : ℕ → R) (d : ℕ) :
    compFun f g d = ∑ m ∈ Finset.range (d + 1), f m * powFun g m d := rfl

/-- Coefficient sequence of the `p`-th compositional iterate of `f` (`f 0 = 0`). -/
@[expose] def iterFun {R : Type*} [Semiring R] (f : ℕ → R) : ℕ → ℕ → R
  | 0, d => if d = 1 then 1 else 0
  | p + 1, d => compFun f (iterFun f p) d

/-- Zeroth compositional iterate `iterFun f 0` equals the identity sequence `X`. -/
lemma iterFun_zero {R : Type*} [Semiring R] (f : ℕ → R) (d : ℕ) :
    iterFun f 0 d = if d = 1 then 1 else 0 := rfl

/-- Successor recurrence for compositional iterates `iterFun`. -/
lemma iterFun_succ {R : Type*} [Semiring R] (f : ℕ → R) (p d : ℕ) :
    iterFun f (p + 1) d = compFun f (iterFun f p) d := rfl

/-- Vanishing of `powFun f m d` for `d < m` when `f 0 = 0`. -/
lemma powFun_zero_of_lt {R : Type*} [Semiring R] {f : ℕ → R} (hf0 : f 0 = 0) {m d : ℕ}
    (hdm : d < m) : powFun f m d = 0 := by
  induction m generalizing d with
  | zero => omega
  | succ m ih =>
    rw [powFun, mulFun]; refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [hf0, zero_mul]
    · rw [ih (by omega), mul_zero]

/-- First Cauchy power `powFun f 1 d = f d`. -/
lemma powFun_one {R : Type*} [Semiring R] (f : ℕ → R) (d : ℕ) :
    powFun f 1 d = f d := by
  rw [powFun, mulFun, Finset.sum_eq_single d]
  · simp [powFun]
  · intro j hj hjd
    rw [Finset.mem_range] at hj
    simp [powFun, show d - j ≠ 0 by omega]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot

/-- Congruence of `powFun` under coefficient agreement on `0..D`. -/
lemma powFun_congr {R : Type*} [Semiring R] {f g : ℕ → R} (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    {D : ℕ} (hfg : ∀ j ≤ D, f j = g j) (r n : ℕ) (hn : n ≤ D) :
    powFun f r n = powFun g r n := by
  induction r generalizing n with
  | zero => rfl
  | succ r ih =>
    by_cases hlt : n < r + 1
    · rw [powFun_zero_of_lt hf0 hlt, powFun_zero_of_lt hg0 hlt]
    · simp only [powFun, mulFun]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [hfg j (by omega), ih (n - j) (by omega)]

/-- Cauchy powers of the indicator sequence for `X` equal the Kronecker delta
`if m = n then 1 else 0`. -/
lemma powFun_indicator_one {R : Type*} [Semiring R] (m n : ℕ) :
    powFun (fun j ↦ if j = 1 then (1 : R) else 0) m n = if m = n then 1 else 0 := by
  induction m generalizing n with
  | zero => simp [powFun, eq_comm]
  | succ m ih =>
    rw [powFun, mulFun, Finset.sum_range_succ']
    rw [ite_eq_right (by decide : (0 : ℕ) ≠ 1), zero_mul, add_zero]
    by_cases hn0 : n = 0
    · subst hn0; simp
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      rw [Finset.sum_eq_single 0]
      · simp [ih k]
      · intro j _ hj0; simp [hj0]
      · intro hk; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) hk

/-- Every iterate `iterFun f p` vanishes at `0` when `f 0 = 0`. -/
lemma iterFun_zero_eval {R : Type*} [Semiring R] {f : ℕ → R} (hf0 : f 0 = 0) (p : ℕ) :
    iterFun f p 0 = 0 := by
  induction p with
  | zero => simp [iterFun]
  | succ p _ => simp [iterFun, compFun, powFun, hf0]

/-- Multiplication of `MvPowerSeries (Fin 1) R` corresponds to `mulFun` on `coeff1`. -/
lemma coeff1_mul {R : Type*} [CommRing R] (f g : MvPowerSeries (Fin 1) R) (d : ℕ) :
    coeff1 (f * g) d = mulFun (coeff1 f) (coeff1 g) d := by
  classical
  rw [coeff1, coeff_mul, mulFun, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ coeff1 f i * coeff1 g j)]
  refine Finset.sum_bij (fun p _ ↦ (p.1 0, p.2 0)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_antidiagonal] at hp ⊢
    simpa using congrArg (fun x : Fin 1 →₀ ℕ ↦ x 0) hp
  · intro p _ q _ h
    exact Prod.ext
      (finsupp_fin1_eq_single p.1 ▸ finsupp_fin1_eq_single q.1 ▸
        congrArg (fun z : ℕ × ℕ ↦ Finsupp.single 0 z.1) h)
      (finsupp_fin1_eq_single p.2 ▸ finsupp_fin1_eq_single q.2 ▸
        congrArg (fun z : ℕ × ℕ ↦ Finsupp.single 0 z.2) h)
  · intro ab hab
    rw [Finset.mem_antidiagonal] at hab
    refine ⟨(Finsupp.single 0 ab.1, Finsupp.single 0 ab.2), ?_, by simp⟩
    rw [Finset.mem_antidiagonal, ← Finsupp.single_add, hab]
  · intro p _
    simp only [coeff1, ← finsupp_fin1_eq_single]

/-- Powers in `MvPowerSeries (Fin 1) R` correspond to `powFun` on `coeff1`. -/
lemma coeff1_pow {R : Type*} [CommRing R] (f : MvPowerSeries (Fin 1) R) (m d : ℕ) :
    coeff1 (f ^ m) d = powFun (coeff1 f) m d := by
  induction m generalizing d with
  | zero => rw [pow_zero, powFun, coeff1, coeff_one]; simp [Finsupp.single_eq_zero]
  | succ m ih =>
    rw [pow_succ', coeff1_mul, powFun]
    simp_rw [mulFun, ih]

/-- Substitution in `MvPowerSeries (Fin 1) R` corresponds to `compFun` on `coeff1`. -/
lemma coeff1_subst {R : Type*} [CommRing R] {g : Fin 1 → MvPowerSeries (Fin 1) R}
    (hg : constantCoeff (g 0) = 0) (h : MvPowerSeries (Fin 1) R) (d : ℕ) :
    coeff1 (subst g h) d = compFun (coeff1 h) (coeff1 (g 0)) d := by
  classical
  have hg_hs : HasSubst g := hasSubst_of_constantCoeff_zero fun i ↦ by rw [Fin.eq_zero i]; exact hg
  have hg0 : coeff1 (g 0) 0 = 0 := by rwa [coeff1_constantCoeff_eq]
  rw [coeff1, coeff_subst hg_hs]
  have hterm : ∀ α : Fin 1 →₀ ℕ,
      coeff α h • coeff (Finsupp.single 0 d) (α.prod fun j k ↦ g j ^ k) =
        coeff1 h (α 0) * powFun (coeff1 (g 0)) (α 0) d := fun α ↦ by
    have hprod : (α.prod fun j k ↦ g j ^ k) = g 0 ^ (α 0) := by
      dsimp only [Finsupp.prod]
      by_cases h0 : (0 : Fin 1) ∈ α.support
      · rw [Finset.prod_eq_single 0]
        · intro j _ hj; obtain rfl : j = 0 := Fin.eq_zero j; exact absurd rfl hj
        · intro hm; exact absurd h0 hm
      · rw [Finsupp.notMem_support_iff.mp h0, pow_zero, Finset.prod_eq_one]
        intro j hj; obtain rfl : j = 0 := Fin.eq_zero j; exact absurd hj h0
    rw [hprod, smul_eq_mul, ← coeff1, coeff1_pow, coeff1, ← finsupp_fin1_eq_single]
  simp_rw [hterm]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.image (Finsupp.single 0)
      (Finset.range (d + 1)))]
  · rw [Finset.sum_image (by intro a _ b _ hab; simpa using hab)]
    rw [compFun]
    refine Finset.sum_congr rfl fun m _ ↦ by simp
  · intro α hα
    rw [Function.mem_support] at hα
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨α 0, Finset.mem_range.mpr ?_, (finsupp_fin1_eq_single α).symm⟩
    by_contra hge
    apply hα
    rw [powFun_zero_of_lt hg0 (by omega), mul_zero]

/-- Iterated formal substitution in `Fin 1` corresponds to `iterFun` on `coeff1`. -/
lemma coeff1_substCompIter {R : Type*} [CommRing R] {f : Fin 1 → MvPowerSeries (Fin 1) R}
    (hf : constantCoeff (f 0) = 0) (p d : ℕ) :
    coeff1 (substCompIter f p 0) d = iterFun (coeff1 (f 0)) p d := by
  induction p generalizing d with
  | zero => rw [substCompIter_zero, iterFun, coeff1_X]
  | succ p ih =>
    have h0 : constantCoeff (substCompIter f p 0) = 0 :=
      constantCoeff_substCompIter (fun i ↦ by rw [Fin.eq_zero i]; exact hf) p 0
    rw [substCompIter_succ, substComp_apply, coeff1_subst h0, iterFun]
    exact Finset.sum_congr rfl fun m _ ↦ congrArg (coeff1 (f 0) m * ·) (by
      have hg : coeff1 (substCompIter f p 0) = iterFun (coeff1 (f 0)) p := funext ih
      rw [← hg])

/-- Coefficient extraction from `truncTotalFamily k f 0` via `coeff1`. -/
lemma coeff1_truncTotalFamily {R : Type*} [CommRing R] (k : ℕ) (f : Fin 1 → MvPowerSeries (Fin 1) R)
    (n : ℕ) :
    coeff1 (truncTotalFamily k f 0) n = if n ≤ k then coeff1 (f 0) n else 0 := by
  rw [coeff1, coeff_truncTotalFamily]; simp [coeff1]

/-- Coefficient extraction from `homogCompFamily k f 0` via `coeff1`. -/
lemma coeff1_homogCompFamily {R : Type*} [Semiring R] (k : ℕ) (f : Fin 1 → MvPowerSeries (Fin 1) R)
    (n : ℕ) :
    coeff1 (homogCompFamily k f 0) n = if n = k then coeff1 (f 0) n else 0 := by
  rw [coeff1, coeff_homogCompFamily]; simp [coeff1]

/-- One-variable scalar-Jacobian periodicity criterion: for `φ : CoordAuto (Fin 1) K` with
`jacobianHom φ = ω • 1`, `IsPrimitiveRoot ω p`, and `(p : K) ≠ 0`, `orderOf φ = p` holds iff
`coeff1 (φ 0) (p * k + 1) = -(ω / p) * iterFun (trunc (p * k)) p (p * k + 1)` for all `k ≥ 1`. -/
theorem orderOf_eq_iff_coeff1_mul_succ {K : Type*} [Field K] {p : ℕ} (hp : (p : K) ≠ 0) {ω : K}
    (hω : IsPrimitiveRoot ω p) (φ : CoordAuto (Fin 1) K)
    (hJ : (jacobianHom φ : Matrix (Fin 1) (Fin 1) K) = ω • (1 : Matrix (Fin 1) (Fin 1) K)) :
    orderOf φ = p ↔
      ∀ k : ℕ, 1 ≤ k →
        coeff1 (φ 0) (p * k + 1) =
          -(ω / (p : K)) *
            iterFun (fun n ↦ if n ≤ p * k then coeff1 (φ 0) n else 0) p (p * k + 1) := by
  rw [orderOf_eq_iff_homogCompFamily_mul_succ hp hω hJ]
  have htr₀ : ∀ k : ℕ,
      constantCoeff (truncTotalFamily (p * k) (φ : Fin 1 → MvPowerSeries (Fin 1) K) 0) = 0 :=
    fun k ↦ by rw [constantCoeff_truncTotalFamily, φ.constantCoeff_apply]
  constructor
  · intro h k hk
    have hc := congrArg (fun g : Fin 1 → MvPowerSeries (Fin 1) K ↦
      coeff1 (g 0) (p * k + 1)) (h k hk)
    rw [coeff1_homogCompFamily, ite_eq_left rfl, Pi.smul_apply, coeff1_smul, coeff1_homogCompFamily,
      ite_eq_left rfl, coeff1_substCompIter (htr₀ k)] at hc
    rw [hc]; congr 2; ext n; exact coeff1_truncTotalFamily (p * k) _ n
  · intro h k hk
    refine funext fun i ↦ ?_; obtain rfl : i = 0 := Fin.eq_zero i
    refine mvFinOne_ext fun d ↦ ?_
    rw [coeff1_homogCompFamily, Pi.smul_apply, coeff1_smul, coeff1_homogCompFamily]
    split_ifs with hd
    · subst hd; rw [coeff1_substCompIter (htr₀ k)]
      convert h k hk using 3; ext n; exact coeff1_truncTotalFamily (p * k) _ n
    · simp

end OneVarBridge

/-! ### Verified sparse 9-variable polynomial engine over quadratic integer rings -/

section SparsePolyEngine

/-- Nine-variable monomial exponent tuple (covers formal coefficients `b₁..b₉` or up to 9
example indeterminates). -/
@[ext]
structure Mono9 where
  /-- Exponent of variable 1. -/
  e1 : ℕ := 0
  /-- Exponent of variable 2. -/
  e2 : ℕ := 0
  /-- Exponent of variable 3. -/
  e3 : ℕ := 0
  /-- Exponent of variable 4. -/
  e4 : ℕ := 0
  /-- Exponent of variable 5. -/
  e5 : ℕ := 0
  /-- Exponent of variable 6. -/
  e6 : ℕ := 0
  /-- Exponent of variable 7. -/
  e7 : ℕ := 0
  /-- Exponent of variable 8. -/
  e8 : ℕ := 0
  /-- Exponent of variable 9. -/
  e9 : ℕ := 0

/-- Decidable equality for `Mono9` (body exposed for cross-module kernel `decide`). -/
instance instDecidableEqMono9 : DecidableEq Mono9
  | ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ =>
    if h1 : a1 = b1 then if h2 : a2 = b2 then if h3 : a3 = b3 then
    if h4 : a4 = b4 then if h5 : a5 = b5 then if h6 : a6 = b6 then
    if h7 : a7 = b7 then if h8 : a8 = b8 then if h9 : a9 = b9 then
      isTrue (by subst h1 h2 h3 h4 h5 h6 h7 h8 h9; rfl)
    else isFalse (fun h ↦ h9 (congrArg Mono9.e9 h))
    else isFalse (fun h ↦ h8 (congrArg Mono9.e8 h))
    else isFalse (fun h ↦ h7 (congrArg Mono9.e7 h))
    else isFalse (fun h ↦ h6 (congrArg Mono9.e6 h))
    else isFalse (fun h ↦ h5 (congrArg Mono9.e5 h))
    else isFalse (fun h ↦ h4 (congrArg Mono9.e4 h))
    else isFalse (fun h ↦ h3 (congrArg Mono9.e3 h))
    else isFalse (fun h ↦ h2 (congrArg Mono9.e2 h))
    else isFalse (fun h ↦ h1 (congrArg Mono9.e1 h))

/-- Lexicographical comparison on natural-number lists for monomial canonicalization. -/
@[expose] def cmpNatSeq (l₁ l₂ : List ℕ) : Ordering :=
  match l₁, l₂ with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    match compare x y with
    | .eq => cmpNatSeq xs ys
    | o => o

/-- Convert a `Mono9` exponent tuple into a 9-element list. -/
@[expose] def mono9ToList (m : Mono9) : List ℕ :=
  [m.1, m.2, m.3, m.4, m.5, m.6, m.7, m.8, m.9]

/-- Lexicographical ordering on `Mono9`. -/
@[expose] def cmpMono9 (a b : Mono9) : Ordering :=
  cmpNatSeq (mono9ToList a) (mono9ToList b)

private lemma cmpNatSeq_eq_iff {l₁ l₂ : List ℕ} (hl : l₁.length = l₂.length) :
    cmpNatSeq l₁ l₂ = .eq → l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp
    | cons _ _ => simp at hl
  | cons x xs ih =>
    cases l₂ with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      dsimp only [cmpNatSeq]
      cases hxy : compare x y with
      | lt => intro h; cases h
      | gt => intro h; cases h
      | eq =>
        have hx : x = y := Nat.compare_eq_eq.mp hxy
        intro hxs; exact congrArg₂ List.cons hx (ih hl hxs)

private lemma mono9_eq_of_cmp_eq {a b : Mono9} (h : cmpMono9 a b = .eq) : a = b := by
  have hl := cmpNatSeq_eq_iff (l₁ := mono9ToList a) (l₂ := mono9ToList b) rfl h
  cases a; cases b
  simp only [mono9ToList, List.cons.injEq, and_true] at hl
  rcases hl with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl

/-- Coordinatewise addition of `Mono9` exponent tuples. -/
@[expose] def addMono9 (a b : Mono9) : Mono9 :=
  ⟨a.1 + b.1, a.2 + b.2, a.3 + b.3, a.4 + b.4, a.5 + b.5,
   a.6 + b.6, a.7 + b.7, a.8 + b.8, a.9 + b.9⟩

/-- Evaluate a `Mono9` exponent tuple at a vector `v : Fin 9 → R`. -/
def evalMono9 {R : Type*} [CommSemiring R] (v : Fin 9 → R) (m : Mono9) : R :=
  v 0 ^ m.1 * v 1 ^ m.2 * v 2 ^ m.3 * v 3 ^ m.4 * v 4 ^ m.5 *
    v 5 ^ m.6 * v 6 ^ m.7 * v 7 ^ m.8 * v 8 ^ m.9

/-- Explicit expansion of `evalMono9` on a `Mono9` constructor. -/
lemma evalMono9_mk {R : Type*} [CommSemiring R] (v : Fin 9 → R)
    (e1 e2 e3 e4 e5 e6 e7 e8 e9 : ℕ) :
    evalMono9 v ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ =
      v 0 ^ e1 * v 1 ^ e2 * v 2 ^ e3 * v 3 ^ e4 * v 4 ^ e5 *
        v 5 ^ e6 * v 6 ^ e7 * v 7 ^ e8 * v 8 ^ e9 := by
  rw [evalMono9]

/-- Evaluating the zero exponent tuple `⟨0, ..., 0⟩` gives `1`. -/
lemma evalMono9_zero {R : Type*} [CommSemiring R] (v : Fin 9 → R) :
    evalMono9 v ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ = 1 := by
  simp [evalMono9]

private lemma evalMono9_add {R : Type*} [CommSemiring R] (v : Fin 9 → R) (a b : Mono9) :
    evalMono9 v (addMono9 a b) = evalMono9 v a * evalMono9 v b := by
  simp [evalMono9, addMono9, pow_add]; ring

/-- Element `(a, b)` representing `a + b * ω` in a quadratic integer extension `ℤ[ω]`. -/
abbrev ZExt := ℤ × ℤ

/-- Addition in `ZExt`. -/
@[expose] def addZExt (x y : ZExt) : ZExt := (x.1 + y.1, x.2 + y.2)

/-- Multiplication in `ZExt` relative to `ω ^ 2 = c0 + c1 * ω`. -/
@[expose] def mulZExt (c0 c1 : ℤ) (x y : ZExt) : ZExt :=
  (x.1 * y.1 + c0 * x.2 * y.2, x.1 * y.2 + x.2 * y.1 + c1 * x.2 * y.2)

/-- Ring evaluation of `x : ZExt` at `ω : R`. -/
def evalZExt {R : Type*} [CommRing R] (ω : R) (x : ZExt) : R :=
  (x.1 : R) + (x.2 : R) * ω

/-- Expansion of `evalZExt` on a pair `(a, b) : ZExt`. -/
lemma evalZExt_mk {R : Type*} [CommRing R] (ω : R) (a b : ℤ) :
    evalZExt ω (a, b) = (a : R) + (b : R) * ω := by
  rw [evalZExt]

@[simp]
lemma evalZExt_zero {R : Type*} [CommRing R] (ω : R) : evalZExt ω (0, 0) = 0 := by
  simp [evalZExt]

/-- Evaluating `(a, 0) : ZExt` returns `(a : R)`. -/
lemma evalZExt_cast {R : Type*} [CommRing R] (ω : R) (a : ℤ) :
    evalZExt ω (a, 0) = (a : R) := by
  simp [evalZExt]

private lemma evalZExt_add {R : Type*} [CommRing R] (ω : R) (x y : ZExt) :
    evalZExt ω (addZExt x y) = evalZExt ω x + evalZExt ω y := by
  simp [evalZExt, addZExt]; ring

private lemma evalZExt_mul {R : Type*} [CommRing R] {c0 c1 : ℤ} {ω : R}
    (hω : ω ^ 2 = (c0 : R) + (c1 : R) * ω) (x y : ZExt) :
    evalZExt ω (mulZExt c0 c1 x y) = evalZExt ω x * evalZExt ω y := by
  calc evalZExt ω (mulZExt c0 c1 x y)
      = ((x.1 : R) * (y.1 : R) + (c0 : R) * (x.2 : R) * (y.2 : R)) +
          ((x.1 : R) * (y.2 : R) + (x.2 : R) * (y.1 : R) +
            (c1 : R) * (x.2 : R) * (y.2 : R)) * ω := by
        simp [evalZExt, mulZExt]
    _ = (x.1 : R) * (y.1 : R) + ((x.1 : R) * (y.2 : R) + (x.2 : R) * (y.1 : R)) * ω +
          (x.2 : R) * (y.2 : R) * ((c0 : R) + (c1 : R) * ω) := by ring
    _ = (x.1 : R) * (y.1 : R) + ((x.1 : R) * (y.2 : R) + (x.2 : R) * (y.1 : R)) * ω +
          (x.2 : R) * (y.2 : R) * ω ^ 2 := by rw [← hω]
    _ = evalZExt ω x * evalZExt ω y := by simp [evalZExt]; ring

/-- Sparse polynomial in 9 indeterminates over `ZExt`. -/
abbrev Poly9 := List (Mono9 × ZExt)

/-- Evaluate a sparse polynomial `P : Poly9` at `(ω, v)`. -/
def evalPoly9 {R : Type*} [CommRing R] (ω : R) (v : Fin 9 → R) (P : Poly9) : R :=
  (P.map fun t ↦ evalZExt ω t.2 * evalMono9 v t.1).sum

@[simp]
lemma evalPoly9_nil {R : Type*} [CommRing R] (ω : R) (v : Fin 9 → R) :
    evalPoly9 ω v [] = 0 := by
  simp [evalPoly9]

/-- Evaluation of a cons sparse polynomial `(m, c) :: xs`. -/
lemma evalPoly9_cons {R : Type*} [CommRing R] (ω : R) (v : Fin 9 → R) (m : Mono9)
    (c : ZExt) (xs : Poly9) :
    evalPoly9 ω v ((m, c) :: xs) = evalZExt ω c * evalMono9 v m + evalPoly9 ω v xs := by
  simp [evalPoly9]

/-- Insert and combine a monomial term into a canonically sorted `Poly9`. -/
@[expose] def insertTerm (m : Mono9) (c : ZExt) : Poly9 → Poly9
  | [] => if c = (0, 0) then [] else [(m, c)]
  | (m', c') :: xs =>
    match cmpMono9 m m' with
    | .lt => if c = (0, 0) then (m', c') :: xs else (m, c) :: (m', c') :: xs
    | .eq =>
      let s := addZExt c c'
      if s = (0, 0) then xs else (m', s) :: xs
    | .gt => (m', c') :: insertTerm m c xs

private lemma evalPoly9_insertTerm {R : Type*} [CommRing R] (ω : R) (v : Fin 9 → R)
    (m : Mono9) (c : ZExt) (xs : Poly9) :
    evalPoly9 ω v (insertTerm m c xs) = evalZExt ω c * evalMono9 v m + evalPoly9 ω v xs := by
  induction xs with
  | nil =>
    dsimp [insertTerm]; split_ifs with hc
    · simp [hc, evalZExt_zero, evalPoly9_nil]
    · simp [evalPoly9]
  | cons hd tl ih =>
    obtain ⟨m', c'⟩ := hd
    dsimp [insertTerm]
    cases hcmp : cmpMono9 m m' with
    | lt =>
      dsimp only
      split_ifs with hc
      · simp [hc, evalZExt_zero]
      · simp [evalPoly9]
    | eq =>
      obtain rfl : m = m' := mono9_eq_of_cmp_eq hcmp
      dsimp only
      split_ifs with hs
      · have hzero : evalZExt ω (addZExt c c') = 0 := by rw [hs, evalZExt_zero]
        rw [evalZExt_add] at hzero
        rw [evalPoly9_cons, ← add_assoc, ← add_mul, hzero, zero_mul, zero_add]
      · rw [evalPoly9_cons, evalPoly9_cons, evalZExt_add, add_mul, add_assoc]
    | gt =>
      dsimp only
      rw [evalPoly9_cons, ih, evalPoly9_cons]; ring

/-- Normalize a sparse polynomial `Poly9` by merging duplicate monomials and dropping zeros. -/
@[expose] def normPoly9 (xs : Poly9) : Poly9 :=
  xs.foldl (fun acc t ↦ insertTerm t.1 t.2 acc) []

private lemma evalPoly9_foldl_insert {R : Type*} [CommRing R] (ω : R) (v : Fin 9 → R)
    (acc xs : Poly9) :
    evalPoly9 ω v (xs.foldl (fun a t ↦ insertTerm t.1 t.2 a) acc) =
      evalPoly9 ω v acc + evalPoly9 ω v xs := by
  induction xs generalizing acc with
  | nil => simp [evalPoly9_nil]
  | cons hd tl ih =>
    rw [List.foldl_cons, ih, evalPoly9_insertTerm, evalPoly9_cons]; ring

/-- Normalization `normPoly9` preserves evaluation `evalPoly9`. -/
lemma evalPoly9_normPoly9 {R : Type*} [CommRing R] (ω : R) (v : Fin 9 → R) (xs : Poly9) :
    evalPoly9 ω v (normPoly9 xs) = evalPoly9 ω v xs := by
  rw [normPoly9, evalPoly9_foldl_insert, evalPoly9_nil, zero_add]

/-- Normalized addition of sparse polynomials `Poly9`. -/
@[expose] def addPoly9 (P Q : Poly9) : Poly9 :=
  Q.foldl (fun acc t ↦ insertTerm t.1 t.2 acc) P

/-- Evaluation homomorphism for sparse polynomial addition `addPoly9`. -/
lemma evalPoly9_addPoly9 {R : Type*} [CommRing R] (ω : R) (v : Fin 9 → R) (P Q : Poly9) :
    evalPoly9 ω v (addPoly9 P Q) = evalPoly9 ω v P + evalPoly9 ω v Q :=
  evalPoly9_foldl_insert ω v P Q

/-- Normalized multiplication of sparse polynomials `Poly9` over `ℤ[ω]`. -/
@[expose] def mulPoly9 (c0 c1 : ℤ) : Poly9 → Poly9 → Poly9
  | [], _ => []
  | _, [] => []
  | P, Q =>
    P.foldl (fun acc t1 ↦
      Q.foldl (fun acc2 t2 ↦ insertTerm (addMono9 t1.1 t2.1) (mulZExt c0 c1 t1.2 t2.2) acc2) acc)
      []

/-- Evaluation homomorphism for sparse polynomial multiplication `mulPoly9`. -/
lemma evalPoly9_mulPoly9 {R : Type*} [CommRing R] {c0 c1 : ℤ} {ω : R}
    (hω : ω ^ 2 = (c0 : R) + (c1 : R) * ω) (v : Fin 9 → R) (P Q : Poly9) :
    evalPoly9 ω v (mulPoly9 c0 c1 P Q) = evalPoly9 ω v P * evalPoly9 ω v Q := by
  rcases P with _ | ⟨t1, Ps⟩
  · simp [mulPoly9, evalPoly9_nil]
  rcases Q with _ | ⟨t2, Qs⟩
  · simp [mulPoly9, evalPoly9_nil]
  have hinner : ∀ (acc : Poly9) (t : Mono9 × ZExt) (L : Poly9),
      evalPoly9 ω v (L.foldl (fun a x ↦
        insertTerm (addMono9 t.1 x.1) (mulZExt c0 c1 t.2 x.2) a) acc) =
      evalPoly9 ω v acc + (evalZExt ω t.2 * evalMono9 v t.1) * evalPoly9 ω v L := by
    intro acc t L; induction L generalizing acc with
    | nil => simp [evalPoly9_nil]
    | cons x tl ih =>
      rw [List.foldl_cons, ih, evalPoly9_insertTerm, evalPoly9_cons, evalZExt_mul hω,
        evalMono9_add]
      ring
  have hcons (x : Mono9 × ZExt) (xs : Poly9) :
      evalPoly9 ω v (x :: xs) = evalZExt ω x.2 * evalMono9 v x.1 + evalPoly9 ω v xs := rfl
  have houter : ∀ (acc : Poly9) (L : Poly9),
      evalPoly9 ω v (L.foldl (fun acc1 t ↦
        (t2 :: Qs).foldl (fun acc2 x ↦
          insertTerm (addMono9 t.1 x.1) (mulZExt c0 c1 t.2 x.2) acc2) acc1) acc) =
      evalPoly9 ω v acc + evalPoly9 ω v L * evalPoly9 ω v (t2 :: Qs) := by
    intro acc L; induction L generalizing acc with
    | nil => simp [evalPoly9_nil]
    | cons t tl ih =>
      rw [List.foldl_cons, ih, hinner]
      simp only [hcons]; ring
  dsimp only [mulPoly9]
  rw [houter [] (t1 :: Ps), evalPoly9_nil, zero_add]

/-- Constant polynomial `c : ZExt` as a `Poly9`. -/
@[expose] def constPoly9 (c : ZExt) : Poly9 :=
  if c = (0, 0) then [] else [(⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩, c)]

/-- Evaluation of a constant polynomial `constPoly9 c`. -/
lemma evalPoly9_constPoly9 {R : Type*} [CommRing R] (ω : R) (v : Fin 9 → R) (c : ZExt) :
    evalPoly9 ω v (constPoly9 c) = evalZExt ω c := by
  dsimp [constPoly9]; split_ifs with hc
  · simp [hc, evalZExt_zero, evalPoly9_nil]
  · simp [evalPoly9, evalMono9_zero]

/-- Total degree of a `Mono9` monomial. -/
@[expose] def deg9 (m : Mono9) : ℕ :=
  m.1 + m.2 + m.3 + m.4 + m.5 + m.6 + m.7 + m.8 + m.9

private lemma evalMono9_smul_int {R : Type*} [CommRing R] (s : ℤ) (v : Fin 9 → R) (m : Mono9) :
    evalMono9 (fun j ↦ (s : R) * v j) m = (s : R) ^ deg9 m * evalMono9 v m := by
  simp only [evalMono9, deg9, mul_pow, pow_add]; ring

/-- Substitute `v j ↦ s * v j` in `P : Poly9`. -/
@[expose] def substScalePoly9 (s : ℤ) (P : Poly9) : Poly9 :=
  P.map fun t ↦ (t.1, (t.2.1 * s ^ deg9 t.1, t.2.2 * s ^ deg9 t.1))

/-- Evaluation of `substScalePoly9 s P` equals `evalPoly9` at `fun j ↦ s * v j`. -/
lemma evalPoly9_substScalePoly9 {R : Type*} [CommRing R] (ω : R) (s : ℤ) (v : Fin 9 → R)
    (P : Poly9) :
    evalPoly9 ω (fun j ↦ (s : R) * v j) P = evalPoly9 ω v (substScalePoly9 s P) := by
  induction P with
  | nil => simp [substScalePoly9, evalPoly9_nil]
  | cons hd tl ih =>
    obtain ⟨m, c⟩ := hd
    simp only [substScalePoly9, List.map_cons, evalPoly9_cons] at ih ⊢
    rw [ih, evalMono9_smul_int]
    simp only [evalZExt, Int.cast_mul, Int.cast_pow]; ring

/-- Multiply a sparse polynomial `P : Poly9` by a scalar `k : ZExt` and normalize. -/
@[expose] def scalePoly9 (c0 c1 : ℤ) (k : ZExt) (P : Poly9) : Poly9 :=
  normPoly9 (P.map fun t ↦ (t.1, mulZExt c0 c1 k t.2))

/-- Evaluation of `scalePoly9 c0 c1 k P` multiplies `evalPoly9` by `evalZExt ω k`. -/
lemma evalPoly9_scalePoly9 {R : Type*} [CommRing R] {c0 c1 : ℤ} {ω : R}
    (hω : ω ^ 2 = (c0 : R) + (c1 : R) * ω) (v : Fin 9 → R) (k : ZExt) (P : Poly9) :
    evalPoly9 ω v (scalePoly9 c0 c1 k P) = evalZExt ω k * evalPoly9 ω v P := by
  rw [scalePoly9, evalPoly9_normPoly9]
  induction P with
  | nil => simp [evalPoly9_nil]
  | cons hd tl ih =>
    obtain ⟨m, c⟩ := hd
    simp only [List.map_cons, evalPoly9_cons] at ih ⊢
    rw [ih, evalZExt_mul hω]; ring

/-- Variable polynomial `v k` (`k : Fin 9`) as a `Poly9`. -/
@[expose] def varPoly9 (k : Fin 9) : Poly9 :=
  [(match k with
    | 0 => ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩
    | 1 => ⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩
    | 2 => ⟨0, 0, 1, 0, 0, 0, 0, 0, 0⟩
    | 3 => ⟨0, 0, 0, 1, 0, 0, 0, 0, 0⟩
    | 4 => ⟨0, 0, 0, 0, 1, 0, 0, 0, 0⟩
    | 5 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0⟩
    | 6 => ⟨0, 0, 0, 0, 0, 0, 1, 0, 0⟩
    | 7 => ⟨0, 0, 0, 0, 0, 0, 0, 1, 0⟩
    | 8 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 1⟩, (1, 0))]

/-- Evaluation of coordinate polynomial `varPoly9 k` returns `v k`. -/
lemma evalPoly9_varPoly9 {R : Type*} [CommRing R] (ω : R) (v : Fin 9 → R) (k : Fin 9) :
    evalPoly9 ω v (varPoly9 k) = v k := by
  fin_cases k <;> simp [varPoly9, evalPoly9, evalMono9, evalZExt]

/-- Truncated polynomial power series over `Poly9`, indexed from degree `0` to `D`. -/
abbrev Series9 := List Poly9

/-- Extract degree-`d` polynomial coefficient from `S : Series9`. -/
@[expose] def getPoly (S : Series9) (d : ℕ) : Poly9 := S.getD d []

/-- Evaluate degree-`d` coefficient of `S : Series9` at `(ω, v)`. -/
def evalSeries9 {R : Type*} [CommRing R] (ω : R) (v : Fin 9 → R) (S : Series9) (d : ℕ) : R :=
  evalPoly9 ω v (getPoly S d)

/-- Definitional formula expressing `evalSeries9` via `evalPoly9` and `getPoly`. -/
lemma evalSeries9_eq {R : Type*} [CommRing R] (ω : R) (v : Fin 9 → R) (S : Series9) (d : ℕ) :
    evalSeries9 ω v S d = evalPoly9 ω v (getPoly S d) := by
  rw [evalSeries9]

@[simp]
lemma evalSeries9_nil {R : Type*} [CommRing R] (ω : R) (v : Fin 9 → R) (d : ℕ) :
    evalSeries9 ω v [] d = 0 := by
  simp [evalSeries9, getPoly, evalPoly9_nil]

/-- Degree-`0` evaluation of a cons series `P :: S`. -/
lemma evalSeries9_cons_zero {R : Type*} [CommRing R] (ω : R) (v : Fin 9 → R) (P : Poly9)
    (S : Series9) :
    evalSeries9 ω v (P :: S) 0 = evalPoly9 ω v P := by
  simp [evalSeries9, getPoly]

/-- Shifted evaluation of a cons series `P :: S` at `d + 1`. -/
lemma evalSeries9_cons_succ {R : Type*} [CommRing R] (ω : R) (v : Fin 9 → R) (P : Poly9)
    (S : Series9) (d : ℕ) :
    evalSeries9 ω v (P :: S) (d + 1) = evalSeries9 ω v S d := by
  simp [evalSeries9, getPoly]

/-- Evaluation of the truncation `S.take (m + 1)` at degree `n`. -/
lemma evalSeries9_take {R : Type*} [CommRing R] (ω : R) (v : Fin 9 → R) (S : Series9)
    (m n : ℕ) :
    evalSeries9 ω v (S.take (m + 1)) n = if n ≤ m then evalSeries9 ω v S n else 0 := by
  dsimp only [evalSeries9, getPoly]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
  by_cases hn : n ≤ m
  · rw [ite_eq_left hn, ite_eq_left (by omega)]
  · rw [ite_eq_right hn, ite_eq_right (by omega), Option.getD_none, evalPoly9_nil]

/-- Addition of truncated series `S1, S2` through degree `D`. -/
@[expose] def addSeries9 (S1 S2 : Series9) (D : ℕ) : Series9 :=
  (List.range (D + 1)).map fun d ↦ addPoly9 (getPoly S1 d) (getPoly S2 d)

/-- Accumulation helper for truncated series multiplication. -/
@[expose] def mulSeries9Step (c0 c1 : ℤ) (acc P1 P2 : Poly9) : Poly9 :=
  match P1, P2 with
  | [], _ => acc
  | _, [] => acc
  | _, _ => addPoly9 acc (mulPoly9 c0 c1 P1 P2)

/-- Cauchy product of truncated series `S1, S2` through degree `D`. -/
@[expose] def mulSeries9 (c0 c1 : ℤ) (D : ℕ) (S1 S2 : Series9) : Series9 :=
  (List.range (D + 1)).map fun d ↦
    (List.range (d + 1)).foldl (fun acc j ↦
      mulSeries9Step c0 c1 acc (getPoly S1 j) (getPoly S2 (d - j))) []

/-- Scalar-polynomial multiplication of a truncated series through degree `D`. -/
@[expose] def scaleSeries9 (c0 c1 : ℤ) (D : ℕ) : Poly9 → Series9 → Series9
  | [], _ => []
  | P, S => (List.range (D + 1)).map fun d ↦ mulPoly9 c0 c1 P (getPoly S d)

/-- Constant unit series `1` truncated to degree `D`. -/
@[expose] def oneSeries9 (D : ℕ) : Series9 :=
  constPoly9 (1, 0) :: List.replicate D []

/-- Single accumulation step for `compSeries9Aux`. -/
@[expose] def compSeries9Step (c0 c1 : ℤ) (D : ℕ) (Pm : Poly9) (gpow acc : Series9) : Series9 :=
  match Pm with
  | [] => acc
  | _ => addSeries9 acc (scaleSeries9 c0 c1 D Pm gpow) D

/-- Tail-recursive composition loop for `compSeries9`. -/
@[expose] def compSeries9Aux (c0 c1 : ℤ) (D : ℕ) (F G : Series9) :
    ℕ → Series9 → Series9 → Series9
  | 0, _, acc => acc
  | steps + 1, gpow, acc =>
    let m := D + 1 - (steps + 1)
    let acc' := compSeries9Step c0 c1 D (getPoly F m) gpow acc
    let gpow' := if steps = 0 then gpow else mulSeries9 c0 c1 D G gpow
    compSeries9Aux c0 c1 D F G steps gpow' acc'

/-- Composition `F ∘ G` truncated to degree `D` (`G` has zero constant term). -/
@[expose] def compSeries9 (c0 c1 : ℤ) (D : ℕ) (F G : Series9) : Series9 :=
  compSeries9Aux c0 c1 D F G (D + 1) (oneSeries9 D) []

/-- `p`-th compositional iterate of `S : Series9` truncated to degree `D`. -/
@[expose] def iterSeries9 (c0 c1 : ℤ) (D : ℕ) (S : Series9) : ℕ → Series9
  | 0 => [[], constPoly9 (1, 0)]
  | 1 => S
  | p + 2 => compSeries9 c0 c1 D S (iterSeries9 c0 c1 D S (p + 1))

private lemma iterSeries9_succ_succ (c0 c1 : ℤ) (D : ℕ) (S : Series9) (p : ℕ) :
    iterSeries9 c0 c1 D S (p + 2) = compSeries9 c0 c1 D S (iterSeries9 c0 c1 D S (p + 1)) := rfl

private lemma list_sum_map_range {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

private lemma evalPoly9_getPoly_addSeries9 {R : Type*} [CommRing R] (ω : R) (v : Fin 9 → R)
    (S1 S2 : Series9) {D d : ℕ} (hd : d ≤ D) :
    evalSeries9 ω v (addSeries9 S1 S2 D) d = evalSeries9 ω v S1 d + evalSeries9 ω v S2 d := by
  dsimp only [evalSeries9, addSeries9, getPoly]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  exact evalPoly9_addPoly9 ω v _ _

private lemma evalSeries9_scaleSeries9 {R : Type*} [CommRing R] {c0 c1 : ℤ} {ω : R}
    (hω : ω ^ 2 = (c0 : R) + (c1 : R) * ω) (v : Fin 9 → R) (P : Poly9) (S : Series9)
    {D d : ℕ} (hd : d ≤ D) :
    evalSeries9 ω v (scaleSeries9 c0 c1 D P S) d = evalPoly9 ω v P * evalSeries9 ω v S d := by
  rcases P with _ | ⟨t, Ps⟩
  · simp [scaleSeries9, evalSeries9, getPoly, evalPoly9_nil]
  · dsimp only [evalSeries9, scaleSeries9, getPoly]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    exact evalPoly9_mulPoly9 hω v (t :: Ps) _

/-- Evaluation soundness for truncated series multiplication `mulSeries9` up to degree `D`. -/
lemma evalSeries9_mulSeries9 {R : Type*} [CommRing R] {c0 c1 : ℤ} {ω : R}
    (hω : ω ^ 2 = (c0 : R) + (c1 : R) * ω) (v : Fin 9 → R) (S1 S2 : Series9)
    {D d : ℕ} (hd : d ≤ D) :
    evalSeries9 ω v (mulSeries9 c0 c1 D S1 S2) d =
      mulFun (evalSeries9 ω v S1) (evalSeries9 ω v S2) d := by
  have hstep (acc P1 P2 : Poly9) :
      evalPoly9 ω v (mulSeries9Step c0 c1 acc P1 P2) =
        evalPoly9 ω v acc + evalPoly9 ω v P1 * evalPoly9 ω v P2 := by
    rcases P1 with _ | _ <;> rcases P2 with _ | _ <;>
      simp [mulSeries9Step, evalPoly9_nil, evalPoly9_addPoly9, evalPoly9_mulPoly9 hω]
  have hfold : ∀ (L : List ℕ) (acc : Poly9),
      evalPoly9 ω v (L.foldl (fun a j ↦
        mulSeries9Step c0 c1 a (getPoly S1 j) (getPoly S2 (d - j))) acc) =
      evalPoly9 ω v acc + (L.map fun j ↦
        evalSeries9 ω v S1 j * evalSeries9 ω v S2 (d - j)).sum := by
    intro L acc; induction L generalizing acc with
    | nil => simp
    | cons j tl ih =>
      rw [List.foldl_cons, ih, hstep, List.map_cons, List.sum_cons, add_assoc]; rfl
  dsimp only [evalSeries9, mulSeries9]
  rw [getPoly, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  dsimp only [Option.map_some, Option.getD_some]
  change evalPoly9 ω v ((List.range (d + 1)).foldl (fun acc j ↦
    mulSeries9Step c0 c1 acc (getPoly S1 j) (getPoly S2 (d - j))) []) = _
  rw [hfold, evalPoly9_nil, zero_add, mulFun, list_sum_map_range]

/-- Evaluation of `oneSeries9 D` returns `if d = 0 then 1 else 0`. -/
lemma evalSeries9_oneSeries9 {R : Type*} [CommRing R] (ω : R) (v : Fin 9 → R) (D d : ℕ) :
    evalSeries9 ω v (oneSeries9 D) d = if d = 0 then 1 else 0 := by
  cases d with
  | zero =>
    dsimp only [evalSeries9, oneSeries9, getPoly, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
      evalPoly9_constPoly9, evalZExt]
    simp
  | succ d =>
    dsimp only [evalSeries9, oneSeries9, getPoly]
    rw [ite_eq_right (Nat.succ_ne_zero d), List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
    rcases lt_or_ge d D with hlt | hge
    · rw [List.getElem?_replicate, ite_eq_left hlt]; rfl
    · rw [List.getElem?_eq_none (by simp [hge])]; rfl

/-- Evaluation soundness for truncated series composition `compSeries9` up to degree `D`. -/
lemma evalSeries9_compSeries9 {R : Type*} [CommRing R] {c0 c1 : ℤ} {ω : R}
    (hω : ω ^ 2 = (c0 : R) + (c1 : R) * ω) (v : Fin 9 → R) (F G : Series9) {D d : ℕ}
    (hG0 : evalSeries9 ω v G 0 = 0) (hd : d ≤ D) :
    evalSeries9 ω v (compSeries9 c0 c1 D F G) d =
      compFun (evalSeries9 ω v F) (evalSeries9 ω v G) d := by
  have haux : ∀ (steps m : ℕ) (hm : m + steps = D + 1) (gpow acc : Series9)
      (_ : ∀ n ≤ D, evalSeries9 ω v gpow n = powFun (evalSeries9 ω v G) m n),
      evalSeries9 ω v (compSeries9Aux c0 c1 D F G steps gpow acc) d =
        evalSeries9 ω v acc d +
          ∑ r ∈ Finset.range steps,
            evalSeries9 ω v F (m + r) * powFun (evalSeries9 ω v G) (m + r) d := by
    intro steps; induction steps with
    | zero => intro m hm gpow acc hgpow; simp [compSeries9Aux]
    | succ steps ih =>
      intro m hm gpow acc hgpow
      have hm_eq : D + 1 - (steps + 1) = m := by omega
      dsimp only [compSeries9Aux]
      rw [hm_eq]
      have hacc' : evalSeries9 ω v (compSeries9Step c0 c1 D (getPoly F m) gpow acc) d =
          evalSeries9 ω v acc d + evalSeries9 ω v F m * powFun (evalSeries9 ω v G) m d := by
        cases hFm : getPoly F m with
        | nil => simp [compSeries9Step, evalSeries9, hFm, evalPoly9_nil]
        | cons t ts =>
          dsimp only [compSeries9Step]
          rw [evalPoly9_getPoly_addSeries9 ω v _ _ hd, evalSeries9_scaleSeries9 hω v _ _ hd,
            hgpow d hd]
          simp [evalSeries9, hFm]
      by_cases h0 : steps = 0
      · subst h0
        simp only [compSeries9Aux]
        rw [hacc', Finset.range_one, Finset.sum_singleton, add_zero]
      · have hgpow' : ∀ n ≤ D, evalSeries9 ω v (mulSeries9 c0 c1 D G gpow) n =
            powFun (evalSeries9 ω v G) (m + 1) n := fun n hn ↦ by
          rw [evalSeries9_mulSeries9 hω v G gpow hn, powFun, mulFun]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          exact congrArg _ (hgpow (n - j) (by omega))
        rw [ite_eq_right h0, ih (m + 1) (by omega) _ _ hgpow', hacc']
        rw [Finset.sum_range_succ', add_zero, add_assoc]
        congr 1; rw [add_comm]; congr 1
        refine Finset.sum_congr rfl fun r _ ↦ by
          simp only [show m + 1 + r = m + (r + 1) by omega]
  dsimp only [compSeries9]
  rw [haux (D + 1) 0 (by omega) (oneSeries9 D) []
    (fun n _ ↦ by simp [evalSeries9_oneSeries9, powFun])]
  have hnil : evalSeries9 ω v [] d = 0 := by simp [evalSeries9, getPoly, evalPoly9_nil]
  rw [hnil, zero_add, compFun]
  simp only [zero_add]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ D + 1)) fun m hm hnot ↦ ?_
  rw [Finset.mem_range] at hnot
  rw [powFun_zero_of_lt hG0 (by omega : d < m), mul_zero]

/-- Evaluation soundness for iterated series `iterSeries9` up to degree `D`. -/
lemma evalSeries9_iterSeries9 {R : Type*} [CommRing R] {c0 c1 : ℤ} {ω : R}
    (hω : ω ^ 2 = (c0 : R) + (c1 : R) * ω) (v : Fin 9 → R) (S : Series9) {D p d : ℕ}
    (hS0 : evalSeries9 ω v S 0 = 0) (hd : d ≤ D) :
    evalSeries9 ω v (iterSeries9 c0 c1 D S p) d = iterFun (evalSeries9 ω v S) p d := by
  have hiter_le : ∀ n ≤ D,
      evalSeries9 ω v (iterSeries9 c0 c1 D S p) n = iterFun (evalSeries9 ω v S) p n := by
    induction p with
    | zero =>
      intro n _
      rcases eq_or_ne n 1 with rfl | hn1
      · simp [iterSeries9, evalSeries9, getPoly, evalPoly9_constPoly9, evalZExt, iterFun]
      · rcases eq_or_ne n 0 with rfl | hn0
        · simp [iterSeries9, evalSeries9, getPoly, evalPoly9_nil, iterFun]
        · have hnone : (iterSeries9 c0 c1 D S 0)[n]? = none :=
            List.getElem?_eq_none (by simp [iterSeries9]; omega)
          dsimp only [evalSeries9, getPoly]
          rw [List.getD_eq_getElem?_getD, hnone, Option.getD_none, evalPoly9_nil, iterFun,
            ite_eq_right hn1]
    | succ p ih =>
      intro n hn
      cases p with
      | zero =>
        simp only [iterSeries9, iterFun, compFun, powFun_indicator_one]
        rw [Finset.sum_eq_single n]
        · simp
        · intro m _ hmn; simp [ite_eq_right hmn]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot
      | succ q =>
        have hG0 : evalSeries9 ω v (iterSeries9 c0 c1 D S (q + 1)) 0 = 0 := by
          rw [ih 0 (Nat.zero_le _)]; exact iterFun_zero_eval hS0 (q + 1)
        rw [iterSeries9, evalSeries9_compSeries9 hω v S _ hG0 hn, iterFun, compFun, compFun]
        refine Finset.sum_congr rfl fun m _ ↦ congrArg (evalSeries9 ω v S m * ·) ?_
        exact powFun_congr hG0 (iterFun_zero_eval hS0 (q + 1)) ih m n hn
  exact hiter_le d hd

/-- Lift `iterFun` agreement to an arbitrary coefficient function `b : ℕ → R` agreeing with `S`
on indices `0..D` (`b 0 = 0`). -/
lemma iterFun_congr_trunc {R : Type*} [CommRing R] {b₁ b₂ : ℕ → R} (hb1 : b₁ 0 = 0)
    (hb2 : b₂ 0 = 0) {D : ℕ} (hagree : ∀ n ≤ D, b₁ n = b₂ n) (p d : ℕ) (hd : d ≤ D) :
    iterFun b₁ p d = iterFun b₂ p d := by
  have hall : ∀ n ≤ D, iterFun b₁ p n = iterFun b₂ p n := by
    induction p with
    | zero => intro n _; rfl
    | succ p ih =>
      intro n hn
      have h01 : iterFun b₁ p 0 = 0 := iterFun_zero_eval hb1 p
      have h02 : iterFun b₂ p 0 = 0 := iterFun_zero_eval hb2 p
      rw [iterFun, iterFun, compFun, compFun]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      exact congrArg₂ (· * ·) (hagree m (hm_le.trans hn)) (powFun_congr h01 h02 ih m n hn)
  exact hall d hd

end SparsePolyEngine

/-! ### Existence and uniqueness of scalar `p`-periodic series -/

section PeriodicScalarUniqueness

/-- Canonical coefficient sequence of the unique `p`-periodic scalar series with multiplier `ω`
and free coefficients `g n` at indices `n ≥ 2` not congruent to `1 mod p`. -/
noncomputable def periodicScalarSeq {K : Type*} [Field K] (p : ℕ) (ω : K) (g : ℕ → K) : ℕ → K
  | 0 => 0
  | 1 => ω
  | n + 2 =>
    if p ∣ (n + 1) then
      -(ω / (p : K)) *
        iterFun (fun m ↦ if _ : m < n + 2 then periodicScalarSeq p ω g m else 0) p (n + 2)
    else
      g (n + 2)
termination_by n => n

@[simp]
lemma periodicScalarSeq_zero {K : Type*} [Field K] (p : ℕ) (ω : K) (g : ℕ → K) :
    periodicScalarSeq p ω g 0 = 0 := by
  simp [periodicScalarSeq]

@[simp]
lemma periodicScalarSeq_one {K : Type*} [Field K] (p : ℕ) (ω : K) (g : ℕ → K) :
    periodicScalarSeq p ω g 1 = ω := by
  simp [periodicScalarSeq]

/-- At free indices `n ≥ 2` with `¬ p ∣ (n - 1)`, `periodicScalarSeq p ω g n` equals `g n`. -/
lemma periodicScalarSeq_free {K : Type*} [Field K] (p : ℕ) (ω : K) (g : ℕ → K) {n : ℕ}
    (hn : 2 ≤ n) (hndvd : ¬ p ∣ (n - 1)) :
    periodicScalarSeq p ω g n = g n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [periodicScalarSeq] at hndvd ⊢
  exact ite_eq_right (by simpa using hndvd)

/-- At constrained indices `p * k + 1` (`1 ≤ k`, `0 < p`), `periodicScalarSeq` satisfies the
scalar `p`-periodic recurrence. -/
lemma periodicScalarSeq_mul_succ {K : Type*} [Field K] {p : ℕ} (hp0 : 0 < p) (ω : K) (g : ℕ → K)
    {k : ℕ} (hk : 1 ≤ k) :
    periodicScalarSeq p ω g (p * k + 1) =
      -(ω / (p : K)) *
        iterFun (fun m ↦ if m ≤ p * k then periodicScalarSeq p ω g m else 0) p (p * k + 1) := by
  have hge : 2 ≤ p * k + 1 := by
    have : 1 ≤ p * k := Nat.mul_pos hp0 hk
    omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hge
  have hdvd : p ∣ (m + 1) := ⟨k, by omega⟩
  have heq : m + 2 = p * k + 1 := hm.symm
  calc periodicScalarSeq p ω g (p * k + 1)
      = periodicScalarSeq p ω g (m + 2) := by rw [heq]
    _ = -(ω / (p : K)) *
          iterFun (fun j ↦ if _ : j < m + 2 then periodicScalarSeq p ω g j else 0) p (m + 2) := by
        rw [periodicScalarSeq, ite_eq_left hdvd]
    _ = -(ω / (p : K)) *
          iterFun (fun j ↦ if j ≤ p * k then periodicScalarSeq p ω g j else 0) p (p * k + 1) := by
        simp only [heq]
        congr 2; ext j
        split_ifs with h1 h2 h2
        · rfl
        · omega
        · omega
        · rfl

/-- Given a primitive `p`-th root of unity `ω` (`(p : K) ≠ 0`) and arbitrary coefficients `g n` at
all `n ≥ 2` with `¬ p ∣ (n - 1)`, there exists a unique `φ : CoordAuto (Fin 1) K` of order `p`
with `jacobianHom φ = ω • 1` and `coeff1 (φ 0) n = g n` at those free indices. -/
theorem existsUnique_periodic_scalar {K : Type*} [Field K] {p : ℕ} (hp : (p : K) ≠ 0) {ω : K}
    (hω : IsPrimitiveRoot ω p) (g : ℕ → K) :
    ∃! φ : CoordAuto (Fin 1) K,
      orderOf φ = p ∧
      (jacobianHom φ : Matrix (Fin 1) (Fin 1) K) = ω • (1 : Matrix (Fin 1) (Fin 1) K) ∧
      (∀ n, 2 ≤ n → ¬ p ∣ (n - 1) → coeff1 (φ 0) n = g n) := by
  have hp0 : 0 < p := Nat.pos_of_ne_zero fun hpz ↦ hp (by simp [hpz])
  let φ₀ : CoordAuto (Fin 1) K :=
    coordAutoOfSeq (periodicScalarSeq p ω g) (periodicScalarSeq_zero p ω g)
      (by rw [periodicScalarSeq_one]; exact hω.ne_zero hp0.ne')
  have hJ₀ : (jacobianHom φ₀ : Matrix (Fin 1) (Fin 1) K) = ω • (1 : Matrix (Fin 1) (Fin 1) K) := by
    simpa [φ₀] using jacobianHom_coordAutoOfSeq_scalar (periodicScalarSeq_zero p ω g)
      (by rw [periodicScalarSeq_one]; exact hω.ne_zero hp0.ne')
  have hord₀ : orderOf φ₀ = p := by
    rw [orderOf_eq_iff_coeff1_mul_succ hp hω φ₀ hJ₀]
    intro k hk
    simp only [φ₀, coordAutoOfSeq_apply, coeff1_seriesOfSeq]
    exact periodicScalarSeq_mul_succ hp0 ω g hk
  refine ⟨φ₀, ⟨hord₀, hJ₀, fun n hn hndvd ↦ ?_⟩, ?_⟩
  · simpa [φ₀] using periodicScalarSeq_free p ω g hn hndvd
  · rintro ψ ⟨hordψ, hJψ, hfreeψ⟩
    have hcoeff_eq : ∀ n, coeff1 (ψ 0) n = periodicScalarSeq p ω g n := by
      intro n; induction n using Nat.strong_induction_on with
      | _ n ih =>
        rcases n with _ | _ | m
        · rw [coeff1_constantCoeff_eq, ψ.constantCoeff_apply, periodicScalarSeq_zero]
        · have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) K ↦ M 0 0) hJψ
          rw [jacobianHom_apply, originJacobian_eq_coeff_single, Matrix.smul_apply,
            Matrix.one_apply_eq, smul_eq_mul, mul_one, ← coeff1] at h00
          simpa [periodicScalarSeq_one] using h00
        · by_cases hdvd : p ∣ (m + 1)
          · obtain ⟨k, hk⟩ := hdvd
            have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hkz ↦ by simp [hkz] at hk
            have hm_eq : m + 2 = p * k + 1 := by omega
            have hm_eq' : m + 1 + 1 = p * k + 1 := hm_eq
            have hrec := (orderOf_eq_iff_coeff1_mul_succ hp hω ψ hJψ).mp hordψ k hk1
            rw [← hm_eq] at hrec
            rw [hrec]
            conv_rhs => rw [hm_eq']
            rw [periodicScalarSeq_mul_succ hp0 ω g hk1]
            congr 2; ext j
            split_ifs with hj
            · exact ih j (by omega)
            · rfl
          · rw [periodicScalarSeq_free p ω g (by omega) hdvd]
            exact hfreeψ (m + 2) (by omega) hdvd
    ext i d
    obtain rfl : i = 0 := Fin.eq_zero i
    rw [finsupp_fin1_eq_single d]
    change coeff1 (ψ 0) (d 0) = coeff1 (φ₀ 0) (d 0)
    rw [hcoeff_eq (d 0)]
    simp [φ₀]

end PeriodicScalarUniqueness

/-! ### Shared verification helpers for Section 5.2 scalar examples -/

section ScalarCheckHelpers

/-- Extract `coeff1 (φ 0) 1 = ω` from `jacobianHom φ = ω • 1`. -/
lemma originJacobian_coeff1_one {K : Type*} [Field K] (φ : CoordAuto (Fin 1) K) {ω : K}
    (hJ : (jacobianHom φ : Matrix (Fin 1) (Fin 1) K) = ω • (1 : Matrix (Fin 1) (Fin 1) K)) :
    coeff1 (φ 0) 1 = ω := by
  have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) K ↦ M 0 0) hJ
  rw [jacobianHom_apply, originJacobian_eq_coeff_single, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, ← coeff1] at h00
  exact h00

/-- `-1` is a primitive `2`-nd root of unity whenever `(2 : K) ≠ 0`. -/
lemma isPrimitiveRoot_neg_one_field {K : Type*} [Field K] (hp : (2 : K) ≠ 0) :
    IsPrimitiveRoot (-1 : K) 2 := by
  refine IsPrimitiveRoot.mk_of_lt (-1 : K) zero_lt_two (by ring) fun l hl0 hl2 ↦ ?_
  have hl1 : l = 1 := by omega
  subst hl1; simp only [pow_one]
  intro h; apply hp; linear_combination -h

/-- Quadratic minimal relation `ω ^ 2 = -1 - ω` for a primitive `3`-rd root of unity. -/
lemma isPrimitiveRoot_sq_add_add {K : Type*} [Field K] {ω : K} (hω : IsPrimitiveRoot ω 3) :
    ω ^ 2 = ((-1 : ℤ) : K) + ((-1 : ℤ) : K) * ω := by
  have h1 : ω ^ 3 = 1 := hω.pow_eq_one
  have hne : ω - 1 ≠ 0 := sub_ne_zero.mpr (hω.ne_one (by decide))
  have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination h1
  have h0 : ω ^ 2 + ω + 1 = 0 := (mul_eq_zero.mp hfac).resolve_left hne
  simp only [Int.cast_neg, Int.cast_one]; linear_combination h0

/-- Quadratic minimal relation `ω ^ 2 = -1` for a primitive `4`-th root of unity. -/
lemma isPrimitiveRoot_four_sq {K : Type*} [Field K] {ω : K} (hω : IsPrimitiveRoot ω 4) :
    ω ^ 2 = ((-1 : ℤ) : K) + ((0 : ℤ) : K) * ω := by
  have h1 : ω ^ 4 = 1 := hω.pow_eq_one
  have h2 : ω ^ 2 ≠ 1 := fun h ↦ by
    have hdvd := hω.dvd_of_pow_eq_one 2 h
    omega
  have hfac : (ω ^ 2 - 1) * (ω ^ 2 + 1) = 0 := by linear_combination h1
  have h0 : ω ^ 2 + 1 = 0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr h2)
  simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, zero_mul, add_zero]
  linear_combination h0

/-- Over any field of characteristic zero containing a primitive `3`-rd root of unity `ω`,
`1` and `ω` are `ℤ`-linearly independent. -/
lemma int_add_mul_primitive_three_eq_zero {K : Type*} [Field K] [CharZero K] {ω : K}
    (hω : IsPrimitiveRoot ω 3) {a b : ℤ} (h : (a : K) + (b : K) * ω = 0) :
    a = 0 ∧ b = 0 := by
  have hsq := isPrimitiveRoot_sq_add_add hω
  have h0 : ω ^ 2 + ω + 1 = 0 := by
    simp only [Int.cast_neg, Int.cast_one] at hsq
    linear_combination hsq
  have hnorm : ((a ^ 2 - a * b + b ^ 2 : ℤ) : K) = 0 := by
    calc ((a ^ 2 - a * b + b ^ 2 : ℤ) : K)
        = ((a : K) + (b : K) * ω) * (((a - b : ℤ) : K) - (b : K) * ω) +
            (b : K) ^ 2 * (ω ^ 2 + ω + 1) := by push_cast; ring
      _ = 0 := by rw [h, h0, zero_mul, mul_zero, add_zero]
  have hZ : a ^ 2 - a * b + b ^ 2 = 0 := Int.cast_eq_zero.mp hnorm
  have hsqZ : (2 * a - b) ^ 2 + 3 * b ^ 2 = 0 := by linear_combination 4 * hZ
  have hb0 : b = 0 := by nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
  have ha0 : a = 0 := by nlinarith [sq_nonneg (2 * a - b)]
  exact ⟨ha0, hb0⟩

/-- Over any field of characteristic zero containing a primitive `4`-th root of unity `ω`,
`1` and `ω` are `ℤ`-linearly independent. -/
lemma int_add_mul_primitive_four_eq_zero {K : Type*} [Field K] [CharZero K] {ω : K}
    (hω : IsPrimitiveRoot ω 4) {a b : ℤ} (h : (a : K) + (b : K) * ω = 0) :
    a = 0 ∧ b = 0 := by
  have hsq := isPrimitiveRoot_four_sq hω
  have h0 : ω ^ 2 + 1 = 0 := by
    simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, zero_mul, add_zero] at hsq
    linear_combination hsq
  have hnorm : ((a ^ 2 + b ^ 2 : ℤ) : K) = 0 := by
    calc ((a ^ 2 + b ^ 2 : ℤ) : K)
        = ((a : K) + (b : K) * ω) * ((a : K) - (b : K) * ω) + (b : K) ^ 2 * (ω ^ 2 + 1) := by
          push_cast; ring
      _ = 0 := by rw [h, h0, zero_mul, mul_zero, add_zero]
  have hZ : a ^ 2 + b ^ 2 = 0 := Int.cast_eq_zero.mp hnorm
  exact ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b]⟩

/-- General sparse-polynomial verification driver equating `(s : K) * coeff1 (φ 0) (p * k + 1)`
with `evalPoly9 ω v P` from a normalized `Poly9` identity. -/
lemma scalar_check_eq {K : Type*} [Field K] {p : ℕ} (hp : (p : K) ≠ 0) {ω : K}
    (hω : IsPrimitiveRoot ω p) {c0 c1 : ℤ} (hsq : ω ^ 2 = (c0 : K) + (c1 : K) * ω)
    (φ : CoordAuto (Fin 1) K)
    (hJ : (jacobianHom φ : Matrix (Fin 1) (Fin 1) K) = ω • (1 : Matrix (Fin 1) (Fin 1) K))
    (hord : orderOf φ = p) (v : Fin 9 → K) (S : Series9) (hS0 : evalSeries9 ω v S 0 = 0)
    (k D : ℕ) (hk : 1 ≤ k) (hle : p * k + 1 ≤ D) {m s : ℤ} (hm : (m : K) ≠ 0) (P : Poly9)
    (z : ZExt) (hz : -((m : K) * (s : K)) * (ω / (p : K)) = evalZExt ω z)
    (hchk : scalePoly9 c0 c1 (m, 0) P =
      scalePoly9 c0 c1 z (getPoly (iterSeries9 c0 c1 D (S.take (p * k + 1)) p) (p * k + 1)))
    (hagree : ∀ n ≤ p * k, coeff1 (φ 0) n = evalSeries9 ω v S n) :
    (s : K) * coeff1 (φ 0) (p * k + 1) = evalPoly9 ω v P := by
  have hrec := (orderOf_eq_iff_coeff1_mul_succ hp hω φ hJ).mp hord k hk
  have ha0 : coeff1 (φ 0) 0 = 0 := by
    rw [coeff1_constantCoeff_eq, φ.constantCoeff_apply]
  have ha0' : (if 0 ≤ p * k then coeff1 (φ 0) 0 else 0) = 0 := by
    simp [ha0]
  have ht0 : evalSeries9 ω v (S.take (p * k + 1)) 0 = 0 := by
    rw [evalSeries9_take, ite_eq_left (Nat.zero_le _)]; exact hS0
  have hc := congrArg (evalPoly9 ω v) hchk
  rw [evalPoly9_scalePoly9 hsq, evalZExt_cast, evalPoly9_scalePoly9 hsq] at hc
  change (m : K) * evalPoly9 ω v P =
    evalZExt ω z *
      evalSeries9 ω v (iterSeries9 c0 c1 D (S.take (p * k + 1)) p) (p * k + 1) at hc
  rw [evalSeries9_iterSeries9 hsq v _ ht0 hle] at hc
  have hcon : iterFun (fun n ↦ if n ≤ p * k then coeff1 (φ 0) n else 0) p (p * k + 1) =
      iterFun (evalSeries9 ω v (S.take (p * k + 1))) p (p * k + 1) := by
    refine iterFun_congr_trunc ha0' ht0 (fun n hn ↦ ?_) p (p * k + 1) le_rfl
    rw [evalSeries9_take]
    split_ifs with hnk
    · exact hagree n hnk
    · rfl
  rw [hcon] at hrec
  apply mul_left_cancel₀ hm
  calc (m : K) * ((s : K) * coeff1 (φ 0) (p * k + 1))
      = (m : K) * (s : K) * (-(ω / (p : K)) *
          iterFun (evalSeries9 ω v (S.take (p * k + 1))) p (p * k + 1)) := by rw [hrec]; ring
    _ = (-((m : K) * (s : K)) * (ω / (p : K))) *
          iterFun (evalSeries9 ω v (S.take (p * k + 1))) p (p * k + 1) := by ring
    _ = evalZExt ω z * iterFun (evalSeries9 ω v (S.take (p * k + 1))) p (p * k + 1) := by rw [hz]
    _ = (m : K) * evalPoly9 ω v P := hc.symm

/-- Monic sparse-polynomial verification driver equating `coeff1 (φ 0) (p * k + 1)` with
`evalPoly9 ω v P`. -/
lemma scalar_check_one {K : Type*} [Field K] {p : ℕ} (hp : (p : K) ≠ 0) {ω : K}
    (hω : IsPrimitiveRoot ω p) {c0 c1 : ℤ} (hsq : ω ^ 2 = (c0 : K) + (c1 : K) * ω)
    (φ : CoordAuto (Fin 1) K)
    (hJ : (jacobianHom φ : Matrix (Fin 1) (Fin 1) K) = ω • (1 : Matrix (Fin 1) (Fin 1) K))
    (hord : orderOf φ = p) (v : Fin 9 → K) (S : Series9) (hS0 : evalSeries9 ω v S 0 = 0)
    (k D : ℕ) (hk : 1 ≤ k) (hle : p * k + 1 ≤ D) (P : Poly9)
    (z : ZExt) (hz : -(p : K) * (ω / (p : K)) = evalZExt ω z)
    (hchk : scalePoly9 c0 c1 (p, 0) P =
      scalePoly9 c0 c1 z (getPoly (iterSeries9 c0 c1 D (S.take (p * k + 1)) p) (p * k + 1)))
    (hagree : ∀ n ≤ p * k, coeff1 (φ 0) n = evalSeries9 ω v S n) :
    coeff1 (φ 0) (p * k + 1) = evalPoly9 ω v P := by
  have hpz : ((p : ℤ) : K) ≠ 0 := by simpa using hp
  have hz' : -(((p : ℤ) : K) * ((1 : ℤ) : K)) * (ω / (p : K)) = evalZExt ω z := by
    simpa using hz
  simpa using scalar_check_eq hp hω hsq φ hJ hord v S hS0 k D hk hle hpz P z hz' hchk hagree

end ScalarCheckHelpers

end Papers.arxiv_2206_05525
