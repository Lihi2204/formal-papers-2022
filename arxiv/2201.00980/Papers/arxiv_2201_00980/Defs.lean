module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Discrete and Continuous
   Welch Bounds for Banach Spaces with Applications", Journal of Classical Analysis, Vol. 22,
   No. 2 (2023), 81-111, arXiv:2201.00980 (https://arxiv.org/abs/2201.00980),
   DOI: https://doi.org/10.7153/jca-2023-22-07. Original paper copyright (c) 2022 the author(s),
   licensed under CC-BY-4.0 (http://creativecommons.org/licenses/by/4.0/), provided without
   warranties (https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Trace

/-!
# Foundations for Discrete and Continuous Welch Bounds in Banach Spaces

Shared spectral, frame-operator, off-diagonal maximum, and symmetric-tensor definitions and APIs
for the formalization of K. Mahesh Krishna, *Discrete and Continuous Welch Bounds for Banach Spaces
with Applications* (`arXiv:2201.00980`), proved under standard Lean axioms.

## Main declarations

- Spectral diagonalizability and nonnegative eigenvalues: `IsDiagNonnegSpec`,
  `IsDiagNonnegSpec.conj`, `rpowTrace`, `rpowTrace_eq_sum_of_eigenbasis`,
  `trace_pow_eq_sum_of_eigenbasis`, `trace_eq_sum_of_eigenbasis`, `trace_sq_eq_sum_of_eigenbasis`,
  `im_trace_eq_zero_of_isDiagNonnegSpec`, `im_trace_sq_eq_zero_of_isDiagNonnegSpec`,
  `trace_rpow_le_mul_rpowTrace`, `mul_rpowTrace_le_trace_rpow`,
  `trace_sq_le_finrank_mul_trace_sq`, `trace_sq_eq_iff_scalar`,
  `isDiagNonnegSpec_of_isPositive`, `IsDiagNonnegSpecMatrix`,
  `IsDiagNonnegSpecMatrix.rank_bound`.
- Off-diagonal finite maximum: `discreteOffDiagMax`, `le_discreteOffDiagMax`,
  `discreteOffDiagMax_le_iff`, `exists_eq_discreteOffDiagMax`.
- Discrete frame operators and approximate Schauder frames: `linFrameOp`, `discreteFrameOp`,
  `discreteAnalysisOp`, `discreteSynthesisOp`, `discreteFrameOp_eq_comp`, `IsDiscreteASF`,
  `IsTightDiscreteASF`, `trace_linFrameOp`, `trace_linFrameOp_sq`, `trace_discreteFrameOp`,
  `trace_discreteFrameOp_sq`.

## Source correspondence

- `WELCH.tex` Section 2, Definitions 2.1, 2.3, Proposition 2.2, Theorem 2.4.

## Formalization Notes

None in the definitions and trace identities recorded here; equality characterization and
missing-hypothesis discrepancies in downstream theorems are documented in
`README.md#formalization-notes`.
-/

public section

open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2201_00980

/-! ### Off-diagonal finite maximum -/

section OffDiagMax

/-- Nonemptiness of the off-diagonal finset `(Finset.univ : Finset (Fin n)).offDiag` when
`1 < n`. -/
theorem offDiag_univ_fin_nonempty {n : ℕ} (hn : 1 < n) :
    (Finset.univ : Finset (Fin n)).offDiag.Nonempty := by
  refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
  simp

/-- Exact maximum `max_{j ≠ k} g j k` over distinct pairs in `Fin n` (`1 < n`). -/
def discreteOffDiagMax {n : ℕ} (hn : 1 < n) (g : Fin n → Fin n → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin n)).offDiag.sup' (offDiag_univ_fin_nonempty hn) fun p ↦ g p.1 p.2

theorem discreteOffDiagMax_def {n : ℕ} (hn : 1 < n) (g : Fin n → Fin n → ℝ) :
    discreteOffDiagMax hn g =
      (Finset.univ : Finset (Fin n)).offDiag.sup' (offDiag_univ_fin_nonempty hn)
        fun p ↦ g p.1 p.2 := by
  rfl

/-- Every off-diagonal entry `g j k` (`j ≠ k`) is bounded above by `discreteOffDiagMax hn g`. -/
theorem le_discreteOffDiagMax {n : ℕ} (hn : 1 < n) (g : Fin n → Fin n → ℝ)
    {j k : Fin n} (hjk : j ≠ k) :
    g j k ≤ discreteOffDiagMax hn g := by
  rw [discreteOffDiagMax_def]
  exact Finset.le_sup' (f := fun p : Fin n × Fin n ↦ g p.1 p.2)
    (b := (j, k)) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ j, Finset.mem_univ k, hjk⟩)

/-- `discreteOffDiagMax hn g ≤ c` iff `g j k ≤ c` for all `j ≠ k`. -/
@[simp]
theorem discreteOffDiagMax_le_iff {n : ℕ} (hn : 1 < n) {g : Fin n → Fin n → ℝ} {c : ℝ} :
    discreteOffDiagMax hn g ≤ c ↔ ∀ j k : Fin n, j ≠ k → g j k ≤ c := by
  rw [discreteOffDiagMax_def, Finset.sup'_le_iff]
  constructor
  · intro h j k hjk
    exact h (j, k) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ j, Finset.mem_univ k, hjk⟩)
  · intro h p hp
    exact h p.1 p.2 (Finset.mem_offDiag.mp hp).2.2

/-- `c ≤ discreteOffDiagMax hn g` iff `c ≤ g j k` for some `j ≠ k`. -/
theorem le_discreteOffDiagMax_iff {n : ℕ} (hn : 1 < n) {g : Fin n → Fin n → ℝ} {c : ℝ} :
    c ≤ discreteOffDiagMax hn g ↔ ∃ j k : Fin n, j ≠ k ∧ c ≤ g j k := by
  rw [discreteOffDiagMax_def, Finset.le_sup'_iff]
  constructor
  · rintro ⟨p, hp, hle⟩
    exact ⟨p.1, p.2, (Finset.mem_offDiag.mp hp).2.2, hle⟩
  · rintro ⟨j, k, hjk, hle⟩
    exact ⟨(j, k), Finset.mem_offDiag.mpr ⟨Finset.mem_univ j, Finset.mem_univ k, hjk⟩, hle⟩

/-- There exist `j ≠ k` attaining `discreteOffDiagMax hn g`. -/
theorem exists_eq_discreteOffDiagMax {n : ℕ} (hn : 1 < n) (g : Fin n → Fin n → ℝ) :
    ∃ j k : Fin n, j ≠ k ∧ g j k = discreteOffDiagMax hn g := by
  obtain ⟨p, hp, heq⟩ :=
    Finset.exists_mem_eq_sup' (offDiag_univ_fin_nonempty hn) (fun p : Fin n × Fin n ↦ g p.1 p.2)
  exact ⟨p.1, p.2, (Finset.mem_offDiag.mp hp).2.2, heq.symm⟩

/-- Pointwise monotonicity of `discreteOffDiagMax`. -/
theorem discreteOffDiagMax_mono {n : ℕ} (hn : 1 < n) {g₁ g₂ : Fin n → Fin n → ℝ}
    (h : ∀ j k, j ≠ k → g₁ j k ≤ g₂ j k) :
    discreteOffDiagMax hn g₁ ≤ discreteOffDiagMax hn g₂ :=
  (discreteOffDiagMax_le_iff hn).mpr fun j k hjk ↦
    (h j k hjk).trans (le_discreteOffDiagMax hn g₂ hjk)

/-- Symmetry under transposing indices: `max_{j ≠ k} g k j = max_{j ≠ k} g j k`. -/
theorem discreteOffDiagMax_swap {n : ℕ} (hn : 1 < n) (g : Fin n → Fin n → ℝ) :
    discreteOffDiagMax hn (fun j k ↦ g k j) = discreteOffDiagMax hn g := by
  apply le_antisymm
  · exact (discreteOffDiagMax_le_iff hn).mpr fun j k hjk ↦ le_discreteOffDiagMax hn g hjk.symm
  · exact (discreteOffDiagMax_le_iff hn).mpr fun j k hjk ↦
      le_discreteOffDiagMax hn (fun a b ↦ g b a) hjk.symm

end OffDiagMax

/-! ### Spectral diagonalizability and nonnegative eigenvalues -/

section SpectralDefs

variable {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- A linear endomorphism `T : V →ₗ[𝕜] V` is diagonalizable with nonnegative real eigenvalues if
there exists an eigenbasis indexed by `Fin (Module.finrank 𝕜 V)` whose eigenvalues are nonnegative
real numbers. -/
def IsDiagNonnegSpec (T : V →ₗ[𝕜] V) : Prop :=
  ∃ (b : Module.Basis (Fin (Module.finrank 𝕜 V)) 𝕜 V)
    (ev : Fin (Module.finrank 𝕜 V) → ℝ),
    (∀ i, 0 ≤ ev i) ∧ ∀ i, T (b i) = (ev i : 𝕜) • b i

theorem isDiagNonnegSpec_def (T : V →ₗ[𝕜] V) :
    IsDiagNonnegSpec T =
      ∃ (b : Module.Basis (Fin (Module.finrank 𝕜 V)) 𝕜 V)
        (ev : Fin (Module.finrank 𝕜 V) → ℝ),
        (∀ i, 0 ≤ ev i) ∧ ∀ i, T (b i) = (ev i : 𝕜) • b i := by
  rfl

@[simp, grind =]
theorem isDiagNonnegSpec_iff {T : V →ₗ[𝕜] V} :
    IsDiagNonnegSpec T ↔
      ∃ (b : Module.Basis (Fin (Module.finrank 𝕜 V)) 𝕜 V)
        (ev : Fin (Module.finrank 𝕜 V) → ℝ),
        (∀ i, 0 ≤ ev i) ∧ ∀ i, T (b i) = (ev i : 𝕜) • b i := by
  rfl

/-- Real-power spectral trace `∑ i, (ev i) ^ r` of a diagonalizable operator with nonnegative
eigenvalues `ev`. By `rpowTrace_eq_sum_of_eigenbasis`, this value is independent of the choice of
eigenbasis. -/
noncomputable def rpowTrace (T : V →ₗ[𝕜] V) (hT : IsDiagNonnegSpec T) (r : ℝ) : ℝ :=
  ∑ i, ((isDiagNonnegSpec_iff.mp hT).choose_spec.choose i) ^ r

private lemma rpowTrace_eq_choose (T : V →ₗ[𝕜] V) (hT : IsDiagNonnegSpec T) (r : ℝ) :
    rpowTrace T hT r = ∑ i, ((isDiagNonnegSpec_iff.mp hT).choose_spec.choose i) ^ r :=
  rfl

/-- For every `r : ℝ`, `0 ≤ rpowTrace T hT r`. -/
theorem rpowTrace_nonneg (T : V →ₗ[𝕜] V) (hT : IsDiagNonnegSpec T) (r : ℝ) :
    0 ≤ rpowTrace T hT r :=
  Finset.sum_nonneg fun i _ ↦
    Real.rpow_nonneg ((isDiagNonnegSpec_iff.mp hT).choose_spec.choose_spec.1 i) r

/-- Any power `T ^ k` of an eigenbasis-diagonalizable endomorphism acts diagonally on the same
basis with eigenvalues `(ev i) ^ k`. -/
theorem pow_apply_of_forall_eq {ι : Type*} {T : V →ₗ[𝕜] V}
    {b : Module.Basis ι 𝕜 V} {ev : ι → ℝ}
    (hev : ∀ i, T (b i) = (ev i : 𝕜) • b i) (k : ℕ) (i : ι) :
    (T ^ k) (b i) = ((ev i ^ k : ℝ) : 𝕜) • b i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hev, smul_smul, pow_succ', RCLike.ofReal_mul,
      mul_comm]

/-- Basis-independence of real-power eigenvalue sums: any two finite eigenbases of `T` with real
eigenvalue tuples `ev₁` and `ev₂` have identical power sums `∑ i, (ev₁ i) ^ r = ∑ j, (ev₂ j) ^ r`
for every `r : ℝ`. -/
theorem sum_rpow_eq_of_eigenbasis {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {T : V →ₗ[𝕜] V} {b₁ : Module.Basis ι₁ 𝕜 V} {b₂ : Module.Basis ι₂ 𝕜 V}
    {ev₁ : ι₁ → ℝ} {ev₂ : ι₂ → ℝ}
    (hev₁ : ∀ i, T (b₁ i) = (ev₁ i : 𝕜) • b₁ i)
    (hev₂ : ∀ j, T (b₂ j) = (ev₂ j : 𝕜) • b₂ j) (r : ℝ) :
    ∑ i : ι₁, ev₁ i ^ r = ∑ j : ι₂, ev₂ j ^ r := by
  classical
  let P : ι₂ → ι₁ → 𝕜 := fun j i ↦ b₂.repr (b₁ i) j
  let Q : ι₁ → ι₂ → 𝕜 := fun i j ↦ b₁.repr (b₂ j) i
  have hQP : ∀ i : ι₁, ∑ j : ι₂, Q i j * P j i = 1 := fun i ↦ by
    have h := congrArg (fun v ↦ Finsupp.lapply (R := 𝕜) i (b₁.repr v)) (b₂.sum_repr (b₁ i))
    simp only [Finsupp.lapply_apply, Module.Basis.repr_self, Finsupp.single_eq_same, map_sum,
      map_smul, smul_eq_mul] at h
    exact (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _).trans h
  have hPQ : ∀ j : ι₂, ∑ i : ι₁, P j i * Q i j = 1 := fun j ↦ by
    have h := congrArg (fun v ↦ Finsupp.lapply (R := 𝕜) j (b₂.repr v)) (b₁.sum_repr (b₂ j))
    simp only [Finsupp.lapply_apply, Module.Basis.repr_self, Finsupp.single_eq_same, map_sum,
      map_smul, smul_eq_mul] at h
    exact (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _).trans h
  have hinter : ∀ (i : ι₁) (j : ι₂), ev₁ i ≠ ev₂ j → P j i = 0 := by
    intro i j hne
    have h1 : b₂.repr (T (b₁ i)) j = (ev₁ i : 𝕜) * P j i := by
      rw [hev₁ i, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have h2 : b₂.repr (T (b₁ i)) j = (ev₂ j : 𝕜) * P j i := by
      have hexp : Finsupp.lapply (R := 𝕜) j (b₂.repr (T (b₁ i))) =
          Finsupp.lapply (R := 𝕜) j
            (b₂.repr (T (∑ j' : ι₂, b₂.repr (b₁ i) j' • b₂ j'))) := by
        rw [b₂.sum_repr (b₁ i)]
      simp only [map_sum, map_smul, hev₂, smul_smul, Finsupp.lapply_apply,
        Module.Basis.repr_self] at hexp
      rw [hexp, Finset.sum_eq_single j]
      · simp [P, mul_comm]
      · intro j' _ hjj'
        rw [Finsupp.single_eq_of_ne (Ne.symm hjj'), smul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hsub : ((ev₁ i - ev₂ j : ℝ) : 𝕜) * P j i = 0 := by
      rw [RCLike.ofReal_sub, sub_mul, ← h1, ← h2, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left
      (RCLike.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne))
  have hterm : ∀ (i : ι₁) (j : ι₂),
      ((ev₁ i ^ r : ℝ) : 𝕜) * (Q i j * P j i) =
        ((ev₂ j ^ r : ℝ) : 𝕜) * (P j i * Q i j) := by
    intro i j
    by_cases h : ev₁ i = ev₂ j
    · rw [h]; ring
    · simp [hinter i j h]
  suffices hK : (∑ i : ι₁, ((ev₁ i ^ r : ℝ) : 𝕜)) = ∑ j : ι₂, ((ev₂ j ^ r : ℝ) : 𝕜) by
    rw [← RCLike.ofReal_sum, ← RCLike.ofReal_sum] at hK
    exact RCLike.ofReal_inj.mp hK
  calc ∑ i : ι₁, ((ev₁ i ^ r : ℝ) : 𝕜)
      = ∑ i : ι₁, ((ev₁ i ^ r : ℝ) : 𝕜) * ∑ j : ι₂, Q i j * P j i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hQP i, mul_one]
    _ = ∑ i : ι₁, ∑ j : ι₂, ((ev₁ i ^ r : ℝ) : 𝕜) * (Q i j * P j i) := by
        simp_rw [Finset.mul_sum]
    _ = ∑ i : ι₁, ∑ j : ι₂, ((ev₂ j ^ r : ℝ) : 𝕜) * (P j i * Q i j) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j
    _ = ∑ j : ι₂, ((ev₂ j ^ r : ℝ) : 𝕜) * ∑ i : ι₁, P j i * Q i j := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ = ∑ j : ι₂, ((ev₂ j ^ r : ℝ) : 𝕜) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hPQ j, mul_one]

/-- `rpowTrace T hT r` agrees with `∑ i, ev i ^ r` for any finite eigenbasis `(b, ev)` of `T`. -/
theorem rpowTrace_eq_sum_of_eigenbasis {ι : Type*} [Fintype ι]
    {T : V →ₗ[𝕜] V} (hT : IsDiagNonnegSpec T)
    {b : Module.Basis ι 𝕜 V} {ev : ι → ℝ}
    (hev : ∀ i, T (b i) = (ev i : 𝕜) • b i) (r : ℝ) :
    rpowTrace T hT r = ∑ i : ι, ev i ^ r :=
  sum_rpow_eq_of_eigenbasis (isDiagNonnegSpec_iff.mp hT).choose_spec.choose_spec.2 hev r

/-- The trace of `T ^ k` equals the sum of the `k`-th powers of any eigenvalue tuple `ev`
associated to a finite eigenbasis of `T`. -/
theorem trace_pow_eq_sum_of_eigenbasis {ι : Type*} [Fintype ι]
    {T : V →ₗ[𝕜] V} {b : Module.Basis ι 𝕜 V} {ev : ι → ℝ}
    (hev : ∀ i, T (b i) = (ev i : 𝕜) • b i) (k : ℕ) :
    LinearMap.trace 𝕜 V (T ^ k) = ∑ i : ι, ((ev i ^ k : ℝ) : 𝕜) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace 𝕜 b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, pow_apply_of_forall_eq hev k i, map_smul,
    Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_same]

/-- The trace of `T` equals the sum of any eigenvalue tuple `ev` of `T`. -/
theorem trace_eq_sum_of_eigenbasis {ι : Type*} [Fintype ι]
    {T : V →ₗ[𝕜] V} {b : Module.Basis ι 𝕜 V} {ev : ι → ℝ}
    (hev : ∀ i, T (b i) = (ev i : 𝕜) • b i) :
    LinearMap.trace 𝕜 V T = ∑ i : ι, (ev i : 𝕜) := by
  simpa using trace_pow_eq_sum_of_eigenbasis hev 1

/-- The trace of `T ^ 2` equals the sum of the squares of any eigenvalue tuple `ev` of `T`. -/
theorem trace_sq_eq_sum_of_eigenbasis {ι : Type*} [Fintype ι]
    {T : V →ₗ[𝕜] V} {b : Module.Basis ι 𝕜 V} {ev : ι → ℝ}
    (hev : ∀ i, T (b i) = (ev i : 𝕜) • b i) :
    LinearMap.trace 𝕜 V (T ^ 2) = ∑ i : ι, ((ev i ^ 2 : ℝ) : 𝕜) :=
  trace_pow_eq_sum_of_eigenbasis hev 2

/-- Transport `IsDiagNonnegSpec` along a linear equivalence `e : V ≃ₗ[𝕜] W`. -/
theorem IsDiagNonnegSpec.conj {W : Type*} [AddCommGroup W] [Module 𝕜 W]
    {T : V →ₗ[𝕜] V} (hT : IsDiagNonnegSpec T) (e : V ≃ₗ[𝕜] W) :
    IsDiagNonnegSpec (e.conj T) := by
  obtain ⟨b, ev, hev0, hevb⟩ := hT
  have hdim : Module.finrank 𝕜 V = Module.finrank 𝕜 W := e.finrank_eq
  let b' : Module.Basis (Fin (Module.finrank 𝕜 W)) 𝕜 W :=
    (b.map e).reindex (finCongr hdim)
  let ev' : Fin (Module.finrank 𝕜 W) → ℝ := fun i ↦ ev (finCongr hdim.symm i)
  refine ⟨b', ev', fun i ↦ hev0 _, fun i ↦ ?_⟩
  have hb' : b' i = e (b ((finCongr hdim).symm i)) := by simp [b']
  have hev' : ev' i = ev ((finCongr hdim).symm i) := rfl
  rw [hb', hev', LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, hevb, map_smul]

/-- For a diagonalizable operator with nonnegative real eigenvalues, `LinearMap.trace 𝕜 V T` has
zero imaginary part (equals the coercion of its real part). -/
theorem ofReal_re_trace_eq_of_isDiagNonnegSpec {T : V →ₗ[𝕜] V} (hT : IsDiagNonnegSpec T) :
    ((RCLike.re (LinearMap.trace 𝕜 V T) : ℝ) : 𝕜) = LinearMap.trace 𝕜 V T := by
  obtain ⟨b, ev, -, hevb⟩ := hT
  rw [trace_eq_sum_of_eigenbasis hevb, map_sum]
  simp

/-- For a diagonalizable operator with nonnegative real eigenvalues, `LinearMap.trace 𝕜 V (T ^ 2)`
has zero imaginary part (equals the coercion of its real part). -/
theorem ofReal_re_trace_sq_eq_of_isDiagNonnegSpec {T : V →ₗ[𝕜] V} (hT : IsDiagNonnegSpec T) :
    ((RCLike.re (LinearMap.trace 𝕜 V (T ^ 2)) : ℝ) : 𝕜) = LinearMap.trace 𝕜 V (T ^ 2) := by
  obtain ⟨b, ev, -, hevb⟩ := hT
  rw [trace_sq_eq_sum_of_eigenbasis hevb, map_sum]
  simp

/-- Nonnegativity of `RCLike.re (LinearMap.trace 𝕜 V T)` under `IsDiagNonnegSpec T`. -/
theorem re_trace_nonneg_of_isDiagNonnegSpec {T : V →ₗ[𝕜] V} (hT : IsDiagNonnegSpec T) :
    0 ≤ RCLike.re (LinearMap.trace 𝕜 V T) := by
  obtain ⟨b, ev, hev0, hevb⟩ := hT
  rw [trace_eq_sum_of_eigenbasis hevb, map_sum]
  simpa using Finset.sum_nonneg fun i _ ↦ hev0 i

/-- Nonnegativity of `RCLike.re (LinearMap.trace 𝕜 V (T ^ 2))` under `IsDiagNonnegSpec T`. -/
theorem re_trace_sq_nonneg_of_isDiagNonnegSpec {T : V →ₗ[𝕜] V} (hT : IsDiagNonnegSpec T) :
    0 ≤ RCLike.re (LinearMap.trace 𝕜 V (T ^ 2)) := by
  obtain ⟨b, ev, -, hevb⟩ := hT
  rw [trace_sq_eq_sum_of_eigenbasis hevb, map_sum]
  simpa using Finset.sum_nonneg fun i _ ↦ sq_nonneg (ev i)

/-- At `r = 1`, `rpowTrace` equals the real part of `LinearMap.trace 𝕜 V T`. -/
@[simp]
theorem rpowTrace_one (T : V →ₗ[𝕜] V) (hT : IsDiagNonnegSpec T) :
    rpowTrace T hT 1 = RCLike.re (LinearMap.trace 𝕜 V T) := by
  rw [rpowTrace_eq_choose,
    trace_eq_sum_of_eigenbasis (isDiagNonnegSpec_iff.mp hT).choose_spec.choose_spec.2, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.rpow_one, RCLike.ofReal_re]

/-- At `r = 2`, `rpowTrace` equals the real part of `LinearMap.trace 𝕜 V (T ^ 2)`. -/
@[simp]
theorem rpowTrace_two (T : V →ₗ[𝕜] V) (hT : IsDiagNonnegSpec T) :
    rpowTrace T hT 2 = RCLike.re (LinearMap.trace 𝕜 V (T ^ 2)) := by
  rw [rpowTrace_eq_choose,
    trace_sq_eq_sum_of_eigenbasis (isDiagNonnegSpec_iff.mp hT).choose_spec.choose_spec.2, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.rpow_two, RCLike.ofReal_re]

/-- Jensen's convexity inequality (`1 ≤ r`):
`(RCLike.re (LinearMap.trace 𝕜 V T)) ^ r ≤ d ^ (r - 1) * rpowTrace T hT r` when `0 < d`. -/
theorem trace_rpow_le_mul_rpowTrace {T : V →ₗ[𝕜] V} (hT : IsDiagNonnegSpec T)
    (hd : 0 < Module.finrank 𝕜 V) {r : ℝ} (hr : 1 ≤ r) :
    (RCLike.re (LinearMap.trace 𝕜 V T)) ^ r ≤
      (Module.finrank 𝕜 V : ℝ) ^ (r - 1) * rpowTrace T hT r := by
  set d := Module.finrank 𝕜 V
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set ev := (isDiagNonnegSpec_iff.mp hT).choose_spec.choose
  have hev_nonneg : ∀ i, 0 ≤ ev i := (isDiagNonnegSpec_iff.mp hT).choose_spec.choose_spec.1
  have htr : RCLike.re (LinearMap.trace 𝕜 V T) = ∑ i : Fin d, ev i := by
    rw [← rpowTrace_one T hT, rpowTrace_eq_choose]
    simp only [Real.rpow_one, ev, d]
  have hw_sum : ∑ _i : Fin d, (1 / (d : ℝ)) = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, hd_pos.ne']
  have hjensen := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
    (fun _ : Fin d ↦ 1 / (d : ℝ)) ev (fun _ _ ↦ by positivity) hw_sum
    (fun i _ ↦ hev_nonneg i) hr
  have hlhs : (∑ i : Fin d, (1 / (d : ℝ)) * ev i) ^ r =
      (∑ i : Fin d, ev i) ^ r / (d : ℝ) ^ r := by
    rw [← Finset.mul_sum, one_div, inv_mul_eq_div,
      Real.div_rpow (Finset.sum_nonneg fun i _ ↦ hev_nonneg i) hd_pos.le]
  have hrhs : (∑ i : Fin d, (1 / (d : ℝ)) * ev i ^ r) = rpowTrace T hT r / (d : ℝ) := by
    rw [← Finset.mul_sum, one_div, inv_mul_eq_div, rpowTrace_eq_choose]
  rw [hlhs, hrhs] at hjensen
  rw [htr]
  have hpow_split : (d : ℝ) ^ r = (d : ℝ) ^ (r - 1) * (d : ℝ) := by
    conv_lhs => rw [show r = (r - 1) + 1 by ring, Real.rpow_add hd_pos, Real.rpow_one]
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hd_pos r) hd_pos] at hjensen
  calc (∑ i : Fin d, ev i) ^ r
      = ((∑ i : Fin d, ev i) ^ r * (d : ℝ)) / (d : ℝ) := by
        rw [mul_div_cancel_right₀ _ hd_pos.ne']
    _ ≤ (rpowTrace T hT r * (d : ℝ) ^ r) / (d : ℝ) :=
        div_le_div_of_nonneg_right hjensen hd_pos.le
    _ = (d : ℝ) ^ (r - 1) * rpowTrace T hT r := by
        rw [hpow_split]; field_simp [hd_pos.ne']

/-- Jensen's concavity inequality (`0 < r < 1`):
`(d : ℝ) ^ (r - 1) * rpowTrace T hT r ≤ (RCLike.re (LinearMap.trace 𝕜 V T)) ^ r` when `0 < d`. -/
theorem mul_rpowTrace_le_trace_rpow {T : V →ₗ[𝕜] V} (hT : IsDiagNonnegSpec T)
    (hd : 0 < Module.finrank 𝕜 V) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (Module.finrank 𝕜 V : ℝ) ^ (r - 1) * rpowTrace T hT r ≤
      (RCLike.re (LinearMap.trace 𝕜 V T)) ^ r := by
  set d := Module.finrank 𝕜 V
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set ev := (isDiagNonnegSpec_iff.mp hT).choose_spec.choose
  have hev_nonneg : ∀ i, 0 ≤ ev i := (isDiagNonnegSpec_iff.mp hT).choose_spec.choose_spec.1
  set p : ℝ := r⁻¹
  have hp : 1 ≤ p := (one_le_inv₀ hr0).mpr hr1.le
  have hw_sum : ∑ _i : Fin d, (1 / (d : ℝ)) = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, hd_pos.ne']
  have hjensen := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
    (fun _ : Fin d ↦ 1 / (d : ℝ)) (fun i ↦ ev i ^ r)
    (fun _ _ ↦ by positivity) hw_sum (fun i _ ↦ Real.rpow_nonneg (hev_nonneg i) r) hp
  have hp_simp : ∀ i : Fin d, (ev i ^ r) ^ p = ev i := fun i ↦ by
    rw [← Real.rpow_mul (hev_nonneg i), mul_inv_cancel₀ hr0.ne', Real.rpow_one]
  simp_rw [hp_simp] at hjensen
  have htr : RCLike.re (LinearMap.trace 𝕜 V T) = ∑ i : Fin d, ev i := by
    rw [← rpowTrace_one T hT, rpowTrace_eq_choose]
    simp only [Real.rpow_one, ev, d]
  have hbase_nonneg : 0 ≤ ∑ i : Fin d, (1 / (d : ℝ)) * ev i ^ r :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (by positivity) (Real.rpow_nonneg (hev_nonneg i) r)
  have hrpow_r := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nonneg p) hjensen hr0.le
  rw [← Real.rpow_mul hbase_nonneg, inv_mul_cancel₀ hr0.ne', Real.rpow_one] at hrpow_r
  rw [← Finset.mul_sum, ← Finset.mul_sum, one_div, inv_mul_eq_div, inv_mul_eq_div,
    Real.div_rpow (Finset.sum_nonneg fun i _ ↦ hev_nonneg i) hd_pos.le] at hrpow_r
  have hpow_split : (d : ℝ) ^ r = (d : ℝ) ^ (r - 1) * (d : ℝ) := by
    conv_lhs => rw [show r = (r - 1) + 1 by ring, Real.rpow_add hd_pos, Real.rpow_one]
  rw [div_le_div_iff₀ hd_pos (Real.rpow_pos_of_pos hd_pos r)] at hrpow_r
  have hrpow_eq : rpowTrace T hT r = ∑ i : Fin d, ev i ^ r := rpowTrace_eq_choose T hT r
  rw [htr, hrpow_eq]
  calc (d : ℝ) ^ (r - 1) * ∑ i : Fin d, ev i ^ r
      = ((d : ℝ) ^ (r - 1) * (∑ i : Fin d, ev i ^ r) * (d : ℝ)) / (d : ℝ) := by
        rw [mul_div_cancel_right₀ _ hd_pos.ne']
    _ = ((∑ i : Fin d, ev i ^ r) * (d : ℝ) ^ r) / (d : ℝ) := by
        rw [hpow_split]; ring
    _ ≤ ((∑ i : Fin d, ev i) ^ r * (d : ℝ)) / (d : ℝ) :=
        div_le_div_of_nonneg_right hrpow_r hd_pos.le
    _ = (∑ i : Fin d, ev i) ^ r := mul_div_cancel_right₀ _ hd_pos.ne'

/-- Cauchy–Schwarz trace inequality for a diagonalizable endomorphism with nonnegative eigenvalues:
`(RCLike.re (LinearMap.trace 𝕜 V T)) ^ 2 ≤ d * RCLike.re (LinearMap.trace 𝕜 V (T ^ 2))`. -/
theorem trace_sq_le_finrank_mul_trace_sq {T : V →ₗ[𝕜] V} (hT : IsDiagNonnegSpec T) :
    (RCLike.re (LinearMap.trace 𝕜 V T)) ^ 2 ≤
      (Module.finrank 𝕜 V : ℝ) * RCLike.re (LinearMap.trace 𝕜 V (T ^ 2)) := by
  rcases Nat.eq_zero_or_pos (Module.finrank 𝕜 V) with hd0 | hdpos
  · rw [← rpowTrace_one T hT, rpowTrace_eq_choose]
    simp [hd0]
  · have h := trace_rpow_le_mul_rpowTrace hT hdpos (r := 2) (by norm_num)
    rw [rpowTrace_two, Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at h
    exact h

/-- Equality holds in `trace_sq_le_finrank_mul_trace_sq` if and only if `T = a • LinearMap.id`
for some nonnegative real `a ≥ 0`. -/
theorem trace_sq_eq_iff_scalar {T : V →ₗ[𝕜] V} (hT : IsDiagNonnegSpec T) :
    (RCLike.re (LinearMap.trace 𝕜 V T)) ^ 2 =
      (Module.finrank 𝕜 V : ℝ) * RCLike.re (LinearMap.trace 𝕜 V (T ^ 2)) ↔
      ∃ a : ℝ, 0 ≤ a ∧ T = (a : 𝕜) • LinearMap.id := by
  obtain ⟨b, ev, hev0, hevb⟩ := hT
  let d := Module.finrank 𝕜 V
  have htr1 : RCLike.re (LinearMap.trace 𝕜 V T) = ∑ i : Fin d, ev i := by
    rw [trace_eq_sum_of_eigenbasis hevb, map_sum]
    simp [d]
  have htr2 : RCLike.re (LinearMap.trace 𝕜 V (T ^ 2)) = ∑ i : Fin d, ev i ^ 2 := by
    rw [trace_sq_eq_sum_of_eigenbasis hevb, map_sum]
    simp [d]
  rw [htr1, htr2]
  constructor
  · intro heq
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · refine ⟨0, le_rfl, b.ext fun i ↦ ?_⟩
      exact Fin.elim0 (hd0 ▸ i)
    · have hsum_sq : ∑ i : Fin d, ∑ j : Fin d, (ev i - ev j) ^ 2 = 0 := by
        have hid : ∑ i : Fin d, ∑ j : Fin d, (ev i - ev j) ^ 2 =
            2 * ((d : ℝ) * ∑ i : Fin d, ev i ^ 2 - (∑ i : Fin d, ev i) ^ 2) := by
          simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          have h1 : ∑ i : Fin d, (∑ _j : Fin d, ev i ^ 2) = (d : ℝ) * ∑ i : Fin d, ev i ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
          have h2 : ∑ i : Fin d, (∑ j : Fin d, 2 * ev i * ev j) =
              2 * (∑ i : Fin d, ev i) ^ 2 := by
            simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
            ring
          have h3 : ∑ _i : Fin d, (∑ j : Fin d, ev j ^ 2) = (d : ℝ) * ∑ j : Fin d, ev j ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
          rw [h1, h2, h3]
          ring
        linarith
      have hdiff : ∀ i j : Fin d, ev i = ev j := by
        intro i j
        have houter : ∀ x ∈ (Finset.univ : Finset (Fin d)),
            ∑ k : Fin d, (ev x - ev k) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
            Finset.sum_nonneg fun k _ ↦ sq_nonneg (ev x - ev k)).mp hsum_sq
        have hi : ∑ k : Fin d, (ev i - ev k) ^ 2 = 0 := houter i (Finset.mem_univ i)
        have hij : (ev i - ev j) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (ev i - ev k)).mp
            hi j (Finset.mem_univ j)
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hij)
      let i₀ : Fin d := ⟨0, hdpos⟩
      refine ⟨ev i₀, hev0 i₀, b.ext fun i ↦ ?_⟩
      rw [hevb i, hdiff i i₀, LinearMap.smul_apply, LinearMap.id_apply]
  · rintro ⟨a, -, rfl⟩
    have heva : ∀ i : Fin d, ev i = a := fun i ↦ by
      have h1 := hevb i
      rw [LinearMap.smul_apply, LinearMap.id_apply] at h1
      have h2 := congrArg (fun x ↦ b.repr x i) h1
      simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.single_eq_same] at h2
      exact RCLike.ofReal_inj.mp h2.symm
    simp_rw [heva]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, d]
    ring

end SpectralDefs

section Spectral

variable {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]

/-- The zero endomorphism is diagonalizable with all eigenvalues equal to `0`. -/
theorem isDiagNonnegSpec_zero : IsDiagNonnegSpec (0 : V →ₗ[𝕜] V) :=
  ⟨Module.finBasis 𝕜 V, fun _ ↦ 0, fun _ ↦ le_rfl, fun _ ↦ by simp⟩

/-- A nonnegative real scalar multiple of the identity is diagonalizable with nonnegative
eigenvalues. -/
theorem isDiagNonnegSpec_smul_id {a : ℝ} (ha : 0 ≤ a) :
    IsDiagNonnegSpec ((a : 𝕜) • (LinearMap.id : V →ₗ[𝕜] V)) :=
  ⟨Module.finBasis 𝕜 V, fun _ ↦ a, fun _ ↦ ha, fun _ ↦ rfl⟩

end Spectral

section PositiveHilbert

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [FiniteDimensional 𝕜 H]

/-- Any positive linear endomorphism on a finite-dimensional inner product space is
diagonalizable with nonnegative eigenvalues. -/
theorem isDiagNonnegSpec_of_isPositive {T : H →ₗ[𝕜] H} (hT : T.IsPositive) :
    IsDiagNonnegSpec T := by
  let b := hT.isSymmetric.eigenvectorBasis rfl
  refine ⟨b.toBasis, hT.isSymmetric.eigenvalues rfl, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hpos := hT.2 (b i)
    rw [show b i = hT.isSymmetric.eigenvectorBasis rfl i from rfl,
      hT.isSymmetric.apply_eigenvectorBasis rfl i, inner_smul_left, RCLike.conj_ofReal,
      inner_self_eq_norm_sq_to_K, b.orthonormal.1 i] at hpos
    simpa using hpos
  · simp [b, hT.isSymmetric.apply_eigenvectorBasis rfl i]

end PositiveHilbert

section MatrixSpectral

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- A square matrix `M : Matrix (Fin n) (Fin n) 𝕜` is diagonalizable with nonnegative real
eigenvalues if its induced linear endomorphism on `Fin n → 𝕜` satisfies `IsDiagNonnegSpec`. -/
def IsDiagNonnegSpecMatrix (M : Matrix (Fin n) (Fin n) 𝕜) : Prop :=
  IsDiagNonnegSpec (Matrix.toLin' M)

theorem isDiagNonnegSpecMatrix_def (M : Matrix (Fin n) (Fin n) 𝕜) :
    IsDiagNonnegSpecMatrix M = IsDiagNonnegSpec (Matrix.toLin' M) := by
  rfl

@[simp, grind =]
theorem isDiagNonnegSpecMatrix_iff {M : Matrix (Fin n) (Fin n) 𝕜} :
    IsDiagNonnegSpecMatrix M ↔ IsDiagNonnegSpec (Matrix.toLin' M) := by
  rfl

/-- Rank-restricted Cauchy–Schwarz trace bound for a diagonalizable matrix `M` with nonnegative
eigenvalues: `(RCLike.re (Matrix.trace M)) ^ 2 ≤ M.rank * RCLike.re (Matrix.trace (M * M))`. -/
theorem IsDiagNonnegSpecMatrix.rank_bound {M : Matrix (Fin n) (Fin n) 𝕜}
    (hM : IsDiagNonnegSpecMatrix M) :
    (RCLike.re (Matrix.trace M)) ^ 2 ≤
      (M.rank : ℝ) * RCLike.re (Matrix.trace (M * M)) := by
  obtain ⟨b, ev, -, hevb⟩ := isDiagNonnegSpecMatrix_iff.mp hM
  let d := Module.finrank 𝕜 (Fin n → 𝕜)
  have htr1 : RCLike.re (Matrix.trace M) = ∑ i : Fin d, ev i := by
    have htr := trace_eq_sum_of_eigenbasis hevb
    rw [Matrix.trace_toLin'_eq] at htr
    rw [htr, map_sum]
    simp [d]
  have htr2 : RCLike.re (Matrix.trace (M * M)) = ∑ i : Fin d, ev i ^ 2 := by
    have htr := trace_sq_eq_sum_of_eigenbasis hevb
    have hmul : (Matrix.toLin' M) ^ 2 = Matrix.toLin' (M * M) := by
      rw [sq, Module.End.mul_eq_comp, ← Matrix.toLin'_mul]
    rw [hmul, Matrix.trace_toLin'_eq] at htr
    rw [htr, map_sum]
    simp [d]
  let S : Finset (Fin d) := Finset.univ.filter fun i ↦ ev i ≠ 0
  let v : S → LinearMap.range (Matrix.toLin' M) := fun i ↦
    ⟨(ev i.1 : 𝕜) • b i.1, ⟨b i.1, hevb i.1⟩⟩
  have hli_sub : LinearIndependent 𝕜 v := by
    apply LinearIndependent.of_comp (LinearMap.range (Matrix.toLin' M)).subtype
    rw [linearIndependent_iff']
    intro s g hg j hj
    have hb_ind := linearIndependent_iff'.mp
      (b.linearIndependent.comp (fun x : S ↦ x.1) Subtype.val_injective)
      s (fun x ↦ g x * (ev x.1 : 𝕜))
    have hg_sum : ∑ x ∈ s, (g x * (ev x.1 : 𝕜)) • b x.1 = 0 := by
      have hg' : ∑ x ∈ s, g x • ((ev x.1 : 𝕜) • b x.1) = 0 := by
        simpa [Function.comp_def, v] using hg
      simpa only [smul_smul] using hg'
    have hzero := hb_ind hg_sum j hj
    exact (mul_eq_zero.mp hzero).resolve_right
      (RCLike.ofReal_ne_zero.mpr (Finset.mem_filter.mp j.2).2)
  have hcard_le_rank : S.card ≤ M.rank := by
    have h1 : Fintype.card S ≤ Module.finrank 𝕜 (LinearMap.range (Matrix.toLin' M)) :=
      hli_sub.fintype_card_le_finrank
    rw [Fintype.card_coe] at h1
    exact h1.trans_eq rfl
  have hsum1 : ∑ i : Fin d, ev i = ∑ i ∈ S, ev i := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    exact hi
  have hsum2 : ∑ i : Fin d, ev i ^ 2 = ∑ i ∈ S, ev i ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    simp [hi]
  have hcs : (∑ i ∈ S, ev i) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ev i ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) ev
    simpa [Finset.sum_const, nsmul_eq_mul] using h
  rw [htr1, htr2, hsum1, hsum2]
  exact hcs.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le_rank)
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))

end MatrixSpectral

/-! ### Discrete frame operators and approximate Schauder frames -/

section LinearFrame

variable {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V] {n : ℕ}

/-- Linear frame operator `x ↦ ∑ j, φ_j(x) • τ_j` for a finite family of linear functionals
`φ : Fin n → (V →ₗ[𝕜] 𝕜)` and vectors `τ : Fin n → V`. -/
def linFrameOp (φ : Fin n → (V →ₗ[𝕜] 𝕜)) (τ : Fin n → V) : V →ₗ[𝕜] V where
  toFun x := ∑ j : Fin n, φ j x • τ j
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [smul_smul, Finset.smul_sum]

@[simp, grind =]
theorem linFrameOp_apply (φ : Fin n → (V →ₗ[𝕜] 𝕜)) (τ : Fin n → V) (x : V) :
    linFrameOp φ τ x = ∑ j : Fin n, φ j x • τ j := by
  rfl

section TraceLin

variable [FiniteDimensional 𝕜 V]

/-- Trace formula `Tra(S_{φ,τ}) = ∑ j, φ_j(τ_j)` for a finite-dimensional linear frame operator. -/
theorem trace_linFrameOp (φ : Fin n → (V →ₗ[𝕜] 𝕜)) (τ : Fin n → V) :
    LinearMap.trace 𝕜 V (linFrameOp φ τ) = ∑ j : Fin n, φ j (τ j) := by
  let b := Module.finBasis 𝕜 V
  rw [LinearMap.trace_eq_matrix_trace 𝕜 b, Matrix.trace]
  have hdiag : ∀ i, (LinearMap.toMatrix b b (linFrameOp φ τ)).diag i =
      ∑ j : Fin n, φ j (b i) * b.repr (τ j) i := fun i ↦ by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, linFrameOp_apply]
    have h := map_sum (Finsupp.lapply (R := 𝕜) i ∘ₗ b.repr.toLinearMap)
      (fun j : Fin n ↦ φ j (b i) • τ j) Finset.univ
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply, map_smul,
      smul_eq_mul] using h
  simp_rw [hdiag]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hval := congrArg (φ j) (b.sum_repr (τ j)).symm
  rw [map_sum] at hval
  rw [hval]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- Trace formula `Tra(S_{φ,τ}^2) = ∑ j, ∑ k, φ_j(τ_k) * φ_k(τ_j)` for the square of a
finite-dimensional linear frame operator. -/
theorem trace_linFrameOp_sq (φ : Fin n → (V →ₗ[𝕜] 𝕜)) (τ : Fin n → V) :
    LinearMap.trace 𝕜 V (linFrameOp φ τ ^ 2) =
      ∑ j : Fin n, ∑ k : Fin n, φ j (τ k) * φ k (τ j) := by
  let g : Fin n → (V →ₗ[𝕜] 𝕜) := fun j ↦ (φ j).comp (linFrameOp φ τ)
  have hsq : linFrameOp φ τ ^ 2 = linFrameOp g τ := by
    ext x
    simp only [sq, mul_apply_eq_comp, linFrameOp_apply, g, LinearMap.comp_apply, map_sum,
      map_smul, Finset.sum_smul, Finset.smul_sum, smul_smul, smul_eq_mul]
    rw [Finset.sum_comm]
  rw [hsq, trace_linFrameOp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [g, LinearMap.comp_apply, linFrameOp_apply, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

end TraceLin

end LinearFrame

section DiscreteBanachFrame

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] {n : ℕ}

/-- The discrete frame operator `S_{f,τ}(x) = ∑ j, f_j(x) • τ_j` associated to a family of
continuous linear functionals `f` and vectors `τ`. -/
noncomputable def discreteFrameOp (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X) : X →ₗ[𝕜] X :=
  linFrameOp (fun j ↦ (f j).toLinearMap) τ

theorem discreteFrameOp_def (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X) :
    discreteFrameOp f τ = linFrameOp (fun j ↦ (f j).toLinearMap) τ := by
  rfl

@[simp, grind =]
theorem discreteFrameOp_apply (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X) (x : X) :
    discreteFrameOp f τ x = ∑ j : Fin n, f j x • τ j := by
  simp [discreteFrameOp]

/-- The discrete analysis operator `θ_f(x) = (f_j(x))_{j=1}^n ∈ 𝕜^n`. -/
noncomputable def discreteAnalysisOp (f : Fin n → StrongDual 𝕜 X) : X →ₗ[𝕜] (Fin n → 𝕜) where
  toFun x j := f j x
  map_add' x y := by ext j; simp
  map_smul' c x := by ext j; simp

@[simp, grind =]
theorem discreteAnalysisOp_apply (f : Fin n → StrongDual 𝕜 X) (x : X) (j : Fin n) :
    discreteAnalysisOp f x j = f j x := by
  rfl

/-- The discrete synthesis operator `θ_τ((a_j)) = ∑ j, a_j • τ_j`. -/
noncomputable def discreteSynthesisOp (τ : Fin n → X) : (Fin n → 𝕜) →ₗ[𝕜] X where
  toFun a := ∑ j : Fin n, a j • τ j
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c a := by simp [smul_smul, Finset.smul_sum]

@[simp, grind =]
theorem discreteSynthesisOp_apply (τ : Fin n → X) (a : Fin n → 𝕜) :
    discreteSynthesisOp τ a = ∑ j : Fin n, a j • τ j := by
  rfl

/-- Factorization `S_{f,τ} = θ_τ ∘ θ_f` of the discrete frame operator. -/
theorem discreteFrameOp_eq_comp (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X) :
    discreteFrameOp f τ = discreteSynthesisOp τ ∘ₗ discreteAnalysisOp f := by
  ext x
  simp

/-- A pair `(f, τ)` is a discrete approximate Schauder frame (ASF) for `X` if `S_{f,τ}` is
bijective. -/
def IsDiscreteASF (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X) : Prop :=
  Function.Bijective (discreteFrameOp f τ)

theorem isDiscreteASF_def (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X) :
    IsDiscreteASF f τ = Function.Bijective (discreteFrameOp f τ) := by
  rfl

@[simp, grind =]
theorem isDiscreteASF_iff {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X} :
    IsDiscreteASF f τ ↔ Function.Bijective (discreteFrameOp f τ) := by
  rfl

/-- A pair `(f, τ)` is a tight discrete ASF for `X` if `S_{f,τ} = λ • I_X` for some nonzero
scalar `λ ≠ 0`. -/
def IsTightDiscreteASF (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X) : Prop :=
  ∃ lam : 𝕜, lam ≠ 0 ∧ discreteFrameOp f τ = lam • LinearMap.id

theorem isTightDiscreteASF_def (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X) :
    IsTightDiscreteASF f τ = ∃ lam : 𝕜, lam ≠ 0 ∧ discreteFrameOp f τ = lam • LinearMap.id := by
  rfl

@[simp, grind =]
theorem isTightDiscreteASF_iff {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X} :
    IsTightDiscreteASF f τ ↔ ∃ lam : 𝕜, lam ≠ 0 ∧ discreteFrameOp f τ = lam • LinearMap.id := by
  rfl

/-- Every tight discrete ASF is a discrete ASF. -/
theorem IsTightDiscreteASF.isDiscreteASF {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X}
    (h : IsTightDiscreteASF f τ) : IsDiscreteASF f τ := by
  obtain ⟨lam, hlam, heq⟩ := isTightDiscreteASF_iff.mp h
  rw [isDiscreteASF_iff, heq]
  exact ⟨fun x y hxy ↦ smul_right_injective X hlam hxy,
    fun y ↦ ⟨lam⁻¹ • y, by
      simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, mul_inv_cancel₀ hlam,
        one_smul]⟩⟩

section Trace

variable [FiniteDimensional 𝕜 X]

/-- Trace formula for the discrete frame operator: `Tra(S_{f,τ}) = ∑ j, f_j(τ_j)`. -/
theorem trace_discreteFrameOp (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X) :
    LinearMap.trace 𝕜 X (discreteFrameOp f τ) = ∑ j : Fin n, f j (τ j) := by
  rw [discreteFrameOp_def]
  exact trace_linFrameOp (fun j ↦ (f j).toLinearMap) τ

/-- Trace formula for the square of the discrete frame operator:
`Tra(S_{f,τ}^2) = ∑ j, ∑ k, f_j(τ_k) * f_k(τ_j)`. -/
theorem trace_discreteFrameOp_sq (f : Fin n → StrongDual 𝕜 X) (τ : Fin n → X) :
    LinearMap.trace 𝕜 X (discreteFrameOp f τ ^ 2) =
      ∑ j : Fin n, ∑ k : Fin n, f j (τ k) * f k (τ j) := by
  rw [discreteFrameOp_def]
  exact trace_linFrameOp_sq (fun j ↦ (f j).toLinearMap) τ

end Trace

end DiscreteBanachFrame

end Papers.arxiv_2201_00980
