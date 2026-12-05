module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dmitry Mineev, Evgeny Bobrov, and Viktor
Kuznetsov, "On the Interference Cancellation by Reduced Channel Zero Forcing Class of Precodings
in Massive MIMO Systems", arXiv:2202.00340 (v1), https://arxiv.org/abs/2202.00340. Original
paper copyright (c) 2022 Dmitry Mineev, Evgeny Bobrov, and Viktor Kuznetsov, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Multi-User MIMO System Model and Interference Cancellation

Formalizes Section 2 (`\label{sec:system_model}`) of
*On the Interference Cancellation by Reduced Channel Zero Forcing Class of Precodings in Massive
MIMO Systems* (`arXiv:2202.00340v1`). Both the linear-map description on symbol spaces $S_k$,
antenna space $A$, and user spaces $U_k$, and the coordinate matrix formulation
$r_k = G_k(H_k W s + n_k)$ are developed on canonical Mathlib/TauCeti types together with their
exact equivalence.

## Main declarations

- `Papers.arxiv_2202_00340.commonPrecoding`: assembled multi-user precoding map `Π k, S k →ₗ[𝕜] A`.
- `Papers.arxiv_2202_00340.noiselessDetectedSignal`, `Papers.arxiv_2202_00340.noisyDetectedSignal`:
  noiseless and noisy received signals in the linear-map model.
- `Papers.arxiv_2202_00340.CancelsInterference`: Definition 1 (`G_k H_k W_k = id` and
  `G_k H_k W_j = 0` for `j ≠ k`) and its equivalence with exact noiseless symbol recovery.
- `Papers.arxiv_2202_00340.IsFullRankChannel`: surjective / full-rank channel condition
  `rk H_k = dim U_k`.
- `Papers.arxiv_2202_00340.commonPrecodingMatrix`, `Papers.arxiv_2202_00340.commonSymbolVector`,
  `Papers.arxiv_2202_00340.noiselessDetectedMatrixSignal`,
  `Papers.arxiv_2202_00340.noisyDetectedMatrixSignal`,
  `Papers.arxiv_2202_00340.CancelsInterferenceMatrix`,
  `Papers.arxiv_2202_00340.IsFullRankChannelMatrix`: matrix-coordinate formulation matching Eq.
  `(1)` and bridges to `Matrix.toLin'` and `Matrix.toEuclideanLin`.
- `Papers.arxiv_2202_00340.exists_twoUserComplexMIMO_cancelsInterference`: concrete non-degenerate
  2-user complex witness (`p_k = 1 ≤ q_k = 2 ≤ t = 4`) satisfying full channel rank and
  interference cancellation.

## Source correspondence

- `main.tex`, Section `\label{sec:system_model}`:
  - Eq. `\label{System Model}`: `Papers.arxiv_2202_00340.commonPrecodingMatrix`,
    `Papers.arxiv_2202_00340.commonSymbolVector`,
    `Papers.arxiv_2202_00340.noisyDetectedMatrixSignal`,
    `Papers.arxiv_2202_00340.commonPrecodingMatrix_mulVec`,
    `Papers.arxiv_2202_00340.noisyDetectedMatrixSignal_eq_of_cancelsInterferenceMatrix`.
  - Space-and-map model (Fig. `\label{fig:algebraic_system}`):
    `Papers.arxiv_2202_00340.commonPrecoding`, `Papers.arxiv_2202_00340.noiselessDetectedSignal`,
    `Papers.arxiv_2202_00340.noisyDetectedSignal`, `Papers.arxiv_2202_00340.IsFullRankChannel`.
  - Definition 1 (`cancels interference`): `Papers.arxiv_2202_00340.CancelsInterference`,
    `Papers.arxiv_2202_00340.CancelsInterferenceMatrix`,
    `Papers.arxiv_2202_00340.cancelsInterference_iff_noiselessDetectedSignal`,
    `Papers.arxiv_2202_00340.cancelsInterferenceMatrix_iff_toEuclideanLin`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2202_00340

section LinearMapModel

variable {𝕜 ι A : Type*} {S U : ι → Type*}
variable [Semiring 𝕜] [AddCommMonoid A] [Module 𝕜 A]
variable [∀ k, AddCommMonoid (S k)] [∀ k, Module 𝕜 (S k)]
variable [∀ k, AddCommMonoid (U k)] [∀ k, Module 𝕜 (U k)]

/-- The common precoding map `⨁ k, S k →ₗ[𝕜] A` summing the user precoding maps `W k`. -/
def commonPrecoding [Fintype ι] (W : ∀ k, S k →ₗ[𝕜] A) : (∀ k, S k) →ₗ[𝕜] A where
  toFun s := ∑ k, W k (s k)
  map_add' s t := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c s := by simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

/-- Definitional characterization of `Papers.arxiv_2202_00340.commonPrecoding`. -/
theorem commonPrecoding_def [Fintype ι] (W : ∀ k, S k →ₗ[𝕜] A) :
    ⇑(commonPrecoding W) = fun s ↦ ∑ k, W k (s k) := rfl

/-- Evaluation of `Papers.arxiv_2202_00340.commonPrecoding` at a multi-user symbol tuple `s`. -/
@[simp, grind =]
theorem commonPrecoding_apply [Fintype ι] (W : ∀ k, S k →ₗ[𝕜] A) (s : ∀ k, S k) :
    commonPrecoding W s = ∑ k, W k (s k) := rfl

/-- Evaluating `commonPrecoding` on a single user's symbol vector isolates `W k`. -/
theorem commonPrecoding_single [Fintype ι] [DecidableEq ι] (W : ∀ k, S k →ₗ[𝕜] A) (k : ι)
    (x : S k) : commonPrecoding W (Pi.single k x) = W k x := by
  simp only [commonPrecoding_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    simp [hjk]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Noiseless detected symbol vector `G k (H k (commonPrecoding W s))` at user `k`. -/
def noiselessDetectedSignal [Fintype ι] (H : ∀ k, A →ₗ[𝕜] U k) (W : ∀ k, S k →ₗ[𝕜] A)
    (G : ∀ k, U k →ₗ[𝕜] S k) (s : ∀ k, S k) (k : ι) : S k :=
  G k (H k (commonPrecoding W s))

/-- Definitional characterization of `Papers.arxiv_2202_00340.noiselessDetectedSignal`. -/
theorem noiselessDetectedSignal_def [Fintype ι] (H : ∀ k, A →ₗ[𝕜] U k) (W : ∀ k, S k →ₗ[𝕜] A)
    (G : ∀ k, U k →ₗ[𝕜] S k) (s : ∀ k, S k) (k : ι) :
    noiselessDetectedSignal H W G s k = G k (H k (commonPrecoding W s)) := rfl

/-- Expansion of `noiselessDetectedSignal` into desired and interfering user terms. -/
@[simp, grind =]
theorem noiselessDetectedSignal_apply [Fintype ι] (H : ∀ k, A →ₗ[𝕜] U k) (W : ∀ k, S k →ₗ[𝕜] A)
    (G : ∀ k, U k →ₗ[𝕜] S k) (s : ∀ k, S k) (k : ι) :
    noiselessDetectedSignal H W G s k = ∑ j, (G k ∘ₗ H k ∘ₗ W j) (s j) := by
  simp only [noiselessDetectedSignal, commonPrecoding_apply, map_sum, LinearMap.comp_apply]

/-- Noisy detected symbol vector `G k (H k (commonPrecoding W s) + n k)` at user `k`. -/
def noisyDetectedSignal [Fintype ι] (H : ∀ k, A →ₗ[𝕜] U k) (W : ∀ k, S k →ₗ[𝕜] A)
    (G : ∀ k, U k →ₗ[𝕜] S k) (s : ∀ k, S k) (n : ∀ k, U k) (k : ι) : S k :=
  G k (H k (commonPrecoding W s) + n k)

/-- Definitional characterization of `Papers.arxiv_2202_00340.noisyDetectedSignal`. -/
theorem noisyDetectedSignal_def [Fintype ι] (H : ∀ k, A →ₗ[𝕜] U k) (W : ∀ k, S k →ₗ[𝕜] A)
    (G : ∀ k, U k →ₗ[𝕜] S k) (s : ∀ k, S k) (n : ∀ k, U k) (k : ι) :
    noisyDetectedSignal H W G s n k = G k (H k (commonPrecoding W s) + n k) := rfl

/-- Decomposition of `noisyDetectedSignal` into noiseless signal plus filtered noise. -/
@[simp, grind =]
theorem noisyDetectedSignal_apply [Fintype ι] (H : ∀ k, A →ₗ[𝕜] U k) (W : ∀ k, S k →ₗ[𝕜] A)
    (G : ∀ k, U k →ₗ[𝕜] S k) (s : ∀ k, S k) (n : ∀ k, U k) (k : ι) :
    noisyDetectedSignal H W G s n k = noiselessDetectedSignal H W G s k + G k (n k) := by
  simp only [noisyDetectedSignal, noiselessDetectedSignal, map_add]

/-- A noiseless linear MIMO system `(H, W, G)` cancels interference if `G k ∘ₗ H k ∘ₗ W k = id`
and `G k ∘ₗ H k ∘ₗ W j = 0` for all `j ≠ k`. -/
def CancelsInterference (H : ∀ k, A →ₗ[𝕜] U k) (W : ∀ k, S k →ₗ[𝕜] A)
    (G : ∀ k, U k →ₗ[𝕜] S k) : Prop :=
  ∀ k, G k ∘ₗ H k ∘ₗ W k = LinearMap.id ∧ ∀ j, j ≠ k → G k ∘ₗ H k ∘ₗ W j = 0

/-- Definitional equivalence for `Papers.arxiv_2202_00340.CancelsInterference`. -/
theorem cancelsInterference_def (H : ∀ k, A →ₗ[𝕜] U k) (W : ∀ k, S k →ₗ[𝕜] A)
    (G : ∀ k, U k →ₗ[𝕜] S k) :
    CancelsInterference H W G ↔
      ∀ k, G k ∘ₗ H k ∘ₗ W k = LinearMap.id ∧ ∀ j, j ≠ k → G k ∘ₗ H k ∘ₗ W j = 0 := Iff.rfl

/-- Characterization of `Papers.arxiv_2202_00340.CancelsInterference`. -/
@[simp, grind =]
theorem cancelsInterference_iff {H : ∀ k, A →ₗ[𝕜] U k} {W : ∀ k, S k →ₗ[𝕜] A}
    {G : ∀ k, U k →ₗ[𝕜] S k} :
    CancelsInterference H W G ↔
      ∀ k, G k ∘ₗ H k ∘ₗ W k = LinearMap.id ∧ ∀ j, j ≠ k → G k ∘ₗ H k ∘ₗ W j = 0 := Iff.rfl

/-- Under interference cancellation, user `k`'s end-to-end effective channel `G k ∘ₗ H k ∘ₗ W k`
is the identity on `S k`. -/
theorem CancelsInterference.comp_self {H : ∀ k, A →ₗ[𝕜] U k} {W : ∀ k, S k →ₗ[𝕜] A}
    {G : ∀ k, U k →ₗ[𝕜] S k} (h : CancelsInterference H W G) (k : ι) :
    G k ∘ₗ H k ∘ₗ W k = LinearMap.id :=
  (h k).1

/-- Under interference cancellation, cross-user leakage `G k ∘ₗ H k ∘ₗ W j` vanishes for `j ≠ k`. -/
theorem CancelsInterference.comp_ne {H : ∀ k, A →ₗ[𝕜] U k} {W : ∀ k, S k →ₗ[𝕜] A}
    {G : ∀ k, U k →ₗ[𝕜] S k} (h : CancelsInterference H W G) {k j : ι} (hjk : j ≠ k) :
    G k ∘ₗ H k ∘ₗ W j = 0 :=
  (h k).2 j hjk

/-- Under interference cancellation, the noiseless detected signal recovers `s k` exactly. -/
theorem noiselessDetectedSignal_eq_of_cancelsInterference [Fintype ι]
    {H : ∀ k, A →ₗ[𝕜] U k} {W : ∀ k, S k →ₗ[𝕜] A} {G : ∀ k, U k →ₗ[𝕜] S k}
    (h : CancelsInterference H W G) (s : ∀ k, S k) (k : ι) :
    noiselessDetectedSignal H W G s k = s k := by
  classical
  rw [noiselessDetectedSignal_apply, Finset.sum_eq_single k]
  · simp [h.comp_self k]
  · intro j _ hjk
    simp [h.comp_ne hjk]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Under interference cancellation, the noisy detected signal is `s k + G k (n k)`. -/
theorem noisyDetectedSignal_eq_of_cancelsInterference [Fintype ι]
    {H : ∀ k, A →ₗ[𝕜] U k} {W : ∀ k, S k →ₗ[𝕜] A} {G : ∀ k, U k →ₗ[𝕜] S k}
    (h : CancelsInterference H W G) (s : ∀ k, S k) (n : ∀ k, U k) (k : ι) :
    noisyDetectedSignal H W G s n k = s k + G k (n k) := by
  rw [noisyDetectedSignal_apply, noiselessDetectedSignal_eq_of_cancelsInterference h s k]

/-- Interference cancellation holds if and only if the noiseless MIMO system recovers every
multi-user symbol tuple identically. -/
theorem cancelsInterference_iff_noiselessDetectedSignal [Fintype ι]
    (H : ∀ k, A →ₗ[𝕜] U k) (W : ∀ k, S k →ₗ[𝕜] A) (G : ∀ k, U k →ₗ[𝕜] S k) :
    CancelsInterference H W G ↔ ∀ s k, noiselessDetectedSignal H W G s k = s k := by
  classical
  refine ⟨fun h s k ↦ noiselessDetectedSignal_eq_of_cancelsInterference h s k, fun h k ↦ ?_⟩
  refine ⟨LinearMap.ext fun x ↦ ?_, fun j hjk ↦ LinearMap.ext fun x ↦ ?_⟩
  · have hxk := h (Pi.single k x) k
    rw [noiselessDetectedSignal_def, commonPrecoding_single] at hxk
    simpa using hxk
  · have hxj := h (Pi.single j x) k
    rw [noiselessDetectedSignal_def, commonPrecoding_single] at hxj
    simpa [hjk.symm] using hxj

/-- A family of channel maps `H` has full rank if each `H k : A →ₗ[𝕜] U k` is surjective. -/
def IsFullRankChannel (H : ∀ k, A →ₗ[𝕜] U k) : Prop :=
  ∀ k, Function.Surjective (H k)

/-- Definitional equivalence for `Papers.arxiv_2202_00340.IsFullRankChannel`. -/
theorem isFullRankChannel_def (H : ∀ k, A →ₗ[𝕜] U k) :
    IsFullRankChannel H ↔ ∀ k, Function.Surjective (H k) := Iff.rfl

/-- Characterization of `Papers.arxiv_2202_00340.IsFullRankChannel`. -/
@[simp, grind =]
theorem isFullRankChannel_iff {H : ∀ k, A →ₗ[𝕜] U k} :
    IsFullRankChannel H ↔ ∀ k, Function.Surjective (H k) := Iff.rfl

/-- A channel family is full rank if and only if every `H k` has full range `⊤`. -/
theorem isFullRankChannel_iff_range_eq_top (H : ∀ k, A →ₗ[𝕜] U k) :
    IsFullRankChannel H ↔ ∀ k, LinearMap.range (H k) = ⊤ := by
  simp only [isFullRankChannel_iff, LinearMap.range_eq_top]

end LinearMapModel

section FinrankChannel

variable {𝕜 ι A : Type*} {U : ι → Type*}
variable [Field 𝕜] [AddCommGroup A] [Module 𝕜 A]
variable [∀ k, AddCommGroup (U k)] [∀ k, Module 𝕜 (U k)] [∀ k, FiniteDimensional 𝕜 (U k)]

/-- In finite dimensions, `IsFullRankChannel H` holds if and only if
`rk H_k = dim U_k` for every user `k`. -/
theorem isFullRankChannel_iff_finrank_range (H : ∀ k, A →ₗ[𝕜] U k) :
    IsFullRankChannel H ↔
      ∀ k, Module.finrank 𝕜 (LinearMap.range (H k)) = Module.finrank 𝕜 (U k) := by
  rw [isFullRankChannel_iff_range_eq_top]
  exact forall_congr' fun k ↦ Submodule.eq_top_iff_finrank_eq

end FinrankChannel

section MatrixModel

variable {𝕜 ι T : Type*} {P Q : ι → Type*}

/-- Common precoding matrix `W ∈ 𝕜^{t × p}` obtained by horizontally concatenating user precoding
matrices `W k : Matrix T (P k) 𝕜` along `Σ k, P k`. -/
def commonPrecodingMatrix (W : ∀ k, Matrix T (P k) 𝕜) : Matrix T (Σ k, P k) 𝕜 :=
  Matrix.of fun t kp ↦ W kp.1 t kp.2

/-- Definitional characterization of `Papers.arxiv_2202_00340.commonPrecodingMatrix`. -/
theorem commonPrecodingMatrix_def (W : ∀ k, Matrix T (P k) 𝕜) :
    commonPrecodingMatrix W = Matrix.of fun t kp ↦ W kp.1 t kp.2 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2202_00340.commonPrecodingMatrix`. -/
@[simp, grind =]
theorem commonPrecodingMatrix_apply (W : ∀ k, Matrix T (P k) 𝕜) (t : T) (k : ι) (p : P k) :
    commonPrecodingMatrix W t ⟨k, p⟩ = W k t p := rfl

/-- Common symbol vector `s ∈ 𝕜^p` assembling per-user symbol vectors `s k : P k → 𝕜` along
`Σ k, P k`. -/
def commonSymbolVector (s : ∀ k, P k → 𝕜) : (Σ k, P k) → 𝕜 :=
  fun kp ↦ s kp.1 kp.2

/-- Definitional characterization of `Papers.arxiv_2202_00340.commonSymbolVector`. -/
theorem commonSymbolVector_def (s : ∀ k, P k → 𝕜) :
    commonSymbolVector s = fun kp ↦ s kp.1 kp.2 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2202_00340.commonSymbolVector`. -/
@[simp, grind =]
theorem commonSymbolVector_apply (s : ∀ k, P k → 𝕜) (k : ι) (p : P k) :
    commonSymbolVector s ⟨k, p⟩ = s k p := rfl

/-- Noisy detected matrix signal `r_k = G_k (H_k W s + n_k)` at user `k`. -/
def noisyDetectedMatrixSignal [Semiring 𝕜] [Fintype T] [Fintype ι] [∀ k, Fintype (P k)]
    [∀ k, Fintype (Q k)] (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜)
    (G : ∀ k, Matrix (P k) (Q k) 𝕜) (s : (Σ k, P k) → 𝕜) (n : ∀ k, Q k → 𝕜) (k : ι) :
    P k → 𝕜 :=
  G k *ᵥ ((H k * commonPrecodingMatrix W) *ᵥ s + n k)

/-- Definitional characterization of `Papers.arxiv_2202_00340.noisyDetectedMatrixSignal`. -/
theorem noisyDetectedMatrixSignal_def [Semiring 𝕜] [Fintype T] [Fintype ι]
    [∀ k, Fintype (P k)] [∀ k, Fintype (Q k)] (H : ∀ k, Matrix (Q k) T 𝕜)
    (W : ∀ k, Matrix T (P k) 𝕜) (G : ∀ k, Matrix (P k) (Q k) 𝕜)
    (s : (Σ k, P k) → 𝕜) (n : ∀ k, Q k → 𝕜) (k : ι) :
    noisyDetectedMatrixSignal H W G s n k =
      G k *ᵥ ((H k * commonPrecodingMatrix W) *ᵥ s + n k) := rfl

/-- Noiseless detected matrix signal `G_k H_k W s` at user `k`. -/
def noiselessDetectedMatrixSignal [Semiring 𝕜] [Fintype T] [Fintype ι] [∀ k, Fintype (P k)]
    [∀ k, Fintype (Q k)] (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜)
    (G : ∀ k, Matrix (P k) (Q k) 𝕜) (s : (Σ k, P k) → 𝕜) (k : ι) : P k → 𝕜 :=
  G k *ᵥ ((H k * commonPrecodingMatrix W) *ᵥ s)

/-- Definitional characterization of `Papers.arxiv_2202_00340.noiselessDetectedMatrixSignal`. -/
theorem noiselessDetectedMatrixSignal_def [Semiring 𝕜] [Fintype T] [Fintype ι]
    [∀ k, Fintype (P k)] [∀ k, Fintype (Q k)] (H : ∀ k, Matrix (Q k) T 𝕜)
    (W : ∀ k, Matrix T (P k) 𝕜) (G : ∀ k, Matrix (P k) (Q k) 𝕜)
    (s : (Σ k, P k) → 𝕜) (k : ι) :
    noiselessDetectedMatrixSignal H W G s k =
      G k *ᵥ ((H k * commonPrecodingMatrix W) *ᵥ s) := rfl

/-- `noisyDetectedMatrixSignal` with zero noise reduces to `noiselessDetectedMatrixSignal`. -/
@[simp, grind =]
theorem noisyDetectedMatrixSignal_zero [Semiring 𝕜] [Fintype T] [Fintype ι]
    [∀ k, Fintype (P k)] [∀ k, Fintype (Q k)] (H : ∀ k, Matrix (Q k) T 𝕜)
    (W : ∀ k, Matrix T (P k) 𝕜) (G : ∀ k, Matrix (P k) (Q k) 𝕜) (s : (Σ k, P k) → 𝕜)
    (k : ι) :
    noisyDetectedMatrixSignal H W G s 0 k = noiselessDetectedMatrixSignal H W G s k := by
  simp [noisyDetectedMatrixSignal, noiselessDetectedMatrixSignal]

/-- Multiplying the common precoding matrix by a vector decomposes into the user-by-user sum. -/
theorem commonPrecodingMatrix_mulVec [CommSemiring 𝕜] [Fintype ι] [∀ k, Fintype (P k)]
    (W : ∀ k, Matrix T (P k) 𝕜) (s : (Σ k, P k) → 𝕜) :
    commonPrecodingMatrix W *ᵥ s = ∑ j, W j *ᵥ fun p ↦ s ⟨j, p⟩ := by
  ext t
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, commonPrecodingMatrix_apply,
    Fintype.sum_sigma]

/-- Multiplying `H k * commonPrecodingMatrix W` by `commonSymbolVector s` sums
`H k * W j *ᵥ s j`. -/
theorem mul_commonPrecodingMatrix_mulVec [CommSemiring 𝕜] [Fintype T] [Fintype ι]
    [∀ k, Fintype (P k)] (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜)
    (s : ∀ k, P k → 𝕜) (k : ι) :
    (H k * commonPrecodingMatrix W) *ᵥ commonSymbolVector s = ∑ j, (H k * W j) *ᵥ s j := by
  rw [← Matrix.mulVec_mulVec, commonPrecodingMatrix_mulVec, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mulVec_mulVec]
  rfl

/-- Matrix-coordinate interference cancellation predicate: `G k * H k * W k = 1` and
`G k * H k * W j = 0` for `j ≠ k`. -/
def CancelsInterferenceMatrix [Semiring 𝕜] [Fintype T]
    [∀ k, DecidableEq (P k)] [∀ k, Fintype (Q k)]
    (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜)
    (G : ∀ k, Matrix (P k) (Q k) 𝕜) : Prop :=
  ∀ k, G k * H k * W k = 1 ∧ ∀ j, j ≠ k → G k * H k * W j = 0

/-- Definitional equivalence for `Papers.arxiv_2202_00340.CancelsInterferenceMatrix`. -/
theorem cancelsInterferenceMatrix_def [Semiring 𝕜] [Fintype T]
    [∀ k, DecidableEq (P k)] [∀ k, Fintype (Q k)]
    (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜)
    (G : ∀ k, Matrix (P k) (Q k) 𝕜) :
    CancelsInterferenceMatrix H W G ↔
      ∀ k, G k * H k * W k = 1 ∧ ∀ j, j ≠ k → G k * H k * W j = 0 := Iff.rfl

/-- Characterization of `Papers.arxiv_2202_00340.CancelsInterferenceMatrix`. -/
@[simp, grind =]
theorem cancelsInterferenceMatrix_iff [Semiring 𝕜] [Fintype T]
    [∀ k, DecidableEq (P k)] [∀ k, Fintype (Q k)]
    {H : ∀ k, Matrix (Q k) T 𝕜} {W : ∀ k, Matrix T (P k) 𝕜}
    {G : ∀ k, Matrix (P k) (Q k) 𝕜} :
    CancelsInterferenceMatrix H W G ↔
      ∀ k, G k * H k * W k = 1 ∧ ∀ j, j ≠ k → G k * H k * W j = 0 := Iff.rfl

/-- Under matrix interference cancellation, the noisy MIMO model `r_k = G_k(H_k W s + n_k)`
recovers `s_k + G_k *ᵥ n_k`. -/
theorem noisyDetectedMatrixSignal_eq_of_cancelsInterferenceMatrix [CommSemiring 𝕜] [Fintype T]
    [Fintype ι] [∀ k, Fintype (P k)] [∀ k, DecidableEq (P k)] [∀ k, Fintype (Q k)]
    {H : ∀ k, Matrix (Q k) T 𝕜} {W : ∀ k, Matrix T (P k) 𝕜}
    {G : ∀ k, Matrix (P k) (Q k) 𝕜}
    (h : CancelsInterferenceMatrix H W G) (s : ∀ k, P k → 𝕜) (n : ∀ k, Q k → 𝕜) (k : ι) :
    noisyDetectedMatrixSignal H W G (commonSymbolVector s) n k = s k + G k *ᵥ n k := by
  classical
  rw [noisyDetectedMatrixSignal_def, Matrix.mulVec_add, mul_commonPrecodingMatrix_mulVec,
    Matrix.mulVec_sum]
  rw [Finset.sum_eq_single k]
  · simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, (h k).1, Matrix.one_mulVec]
  · intro j _ hjk
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, (h k).2 j hjk, Matrix.zero_mulVec]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Bridge from matrix interference cancellation to `Matrix.mulVecLin` interference cancellation. -/
theorem cancelsInterferenceMatrix_iff_toLin' [Field 𝕜] [Fintype T]
    [∀ k, Fintype (P k)] [∀ k, DecidableEq (P k)] [∀ k, Fintype (Q k)]
    (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜)
    (G : ∀ k, Matrix (P k) (Q k) 𝕜) :
    CancelsInterferenceMatrix H W G ↔
      CancelsInterference (fun k ↦ (H k).mulVecLin) (fun k ↦ (W k).mulVecLin)
        (fun k ↦ (G k).mulVecLin) := by
  simp only [cancelsInterferenceMatrix_iff, cancelsInterference_iff]
  refine forall_congr' fun k ↦ and_congr ?_ (forall₂_congr fun j _ ↦ ?_)
  · rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_one, ← Matrix.mul_assoc]
    have hinj : Function.Injective (Matrix.mulVecLin (m := P k) (n := P k) (R := 𝕜)) :=
      (Matrix.toLin' (m := P k) (n := P k) (R := 𝕜)).injective
    exact hinj.eq_iff.symm
  · rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_zero, ← Matrix.mul_assoc]
    have hinj : Function.Injective (Matrix.mulVecLin (m := P k) (n := P j) (R := 𝕜)) :=
      (Matrix.toLin' (m := P k) (n := P j) (R := 𝕜)).injective
    exact hinj.eq_iff.symm

/-- Bridge from matrix interference cancellation to `Matrix.toEuclideanLin` interference
cancellation over `[RCLike 𝕜]`. -/
theorem cancelsInterferenceMatrix_iff_toEuclideanLin [RCLike 𝕜] [Fintype T] [DecidableEq T]
    [∀ k, Fintype (P k)] [∀ k, DecidableEq (P k)] [∀ k, Fintype (Q k)] [∀ k, DecidableEq (Q k)]
    (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜)
    (G : ∀ k, Matrix (P k) (Q k) 𝕜) :
    CancelsInterferenceMatrix H W G ↔
      CancelsInterference (fun k ↦ (H k).toEuclideanLin) (fun k ↦ (W k).toEuclideanLin)
        (fun k ↦ (G k).toEuclideanLin) := by
  simp only [cancelsInterferenceMatrix_iff, cancelsInterference_iff]
  refine forall_congr' fun k ↦ and_congr ?_ (forall₂_congr fun j _ ↦ ?_)
  · rw [← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_one 2 (R := 𝕜),
      ← Matrix.mul_assoc]
    exact (Matrix.toEuclideanLin (m := P k) (n := P k) (𝕜 := 𝕜)).injective.eq_iff.symm
  · rw [← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same,
      ← map_zero (Matrix.toEuclideanLin (m := P k) (n := P j) (𝕜 := 𝕜)), ← Matrix.mul_assoc]
    exact (Matrix.toEuclideanLin (m := P k) (n := P j) (𝕜 := 𝕜)).injective.eq_iff.symm

/-- Full-rank condition on a family of channel matrices `H k : Matrix (Q k) T 𝕜`. -/
def IsFullRankChannelMatrix [Field 𝕜] [Fintype T] [∀ k, Fintype (Q k)]
    (H : ∀ k, Matrix (Q k) T 𝕜) : Prop :=
  ∀ k, (H k).rank = Fintype.card (Q k)

/-- Definitional equivalence for `Papers.arxiv_2202_00340.IsFullRankChannelMatrix`. -/
theorem isFullRankChannelMatrix_def [Field 𝕜] [Fintype T] [∀ k, Fintype (Q k)]
    (H : ∀ k, Matrix (Q k) T 𝕜) :
    IsFullRankChannelMatrix H ↔ ∀ k, (H k).rank = Fintype.card (Q k) := Iff.rfl

/-- Characterization of `Papers.arxiv_2202_00340.IsFullRankChannelMatrix`. -/
@[simp, grind =]
theorem isFullRankChannelMatrix_iff [Field 𝕜] [Fintype T] [∀ k, Fintype (Q k)]
    {H : ∀ k, Matrix (Q k) T 𝕜} :
    IsFullRankChannelMatrix H ↔ ∀ k, (H k).rank = Fintype.card (Q k) := Iff.rfl

/-- Bridge from matrix full-rank channel condition to `IsFullRankChannel` on
`Matrix.toEuclideanLin`. -/
theorem isFullRankChannelMatrix_iff_toEuclideanLin [RCLike 𝕜] [Fintype T] [DecidableEq T]
    [∀ k, Fintype (Q k)] (H : ∀ k, Matrix (Q k) T 𝕜) :
    IsFullRankChannelMatrix H ↔ IsFullRankChannel (fun k ↦ (H k).toEuclideanLin) := by
  rw [isFullRankChannel_iff_finrank_range, isFullRankChannelMatrix_iff]
  refine forall_congr' fun k ↦ ?_
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, finrank_euclideanSpace]

end MatrixModel

section Witness

/-- Concrete 2-user complex multi-antenna MIMO system (`p_k = 1 ≤ q_k = 2 ≤ t = 4`) with
non-trivial complex full-rank channels, strictly RCZF precoders (`H₀ W₁ ≠ 0` and `H₁ W₀ ≠ 0`),
and interference-canceling detectors. -/
theorem exists_twoUserComplexMIMO_cancelsInterference :
    ∃ (H : Fin 2 → Matrix (Fin 2) (Fin 4) ℂ)
      (W : Fin 2 → Matrix (Fin 4) (Fin 1) ℂ)
      (G : Fin 2 → Matrix (Fin 1) (Fin 2) ℂ),
      IsFullRankChannelMatrix H ∧ CancelsInterferenceMatrix H W G ∧
        H 0 * W 1 ≠ 0 ∧ H 1 * W 0 ≠ 0 := by
  let H₀ : Matrix (Fin 2) (Fin 4) ℂ :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 2 then Complex.I
      else if i = 1 ∧ j = 1 then 1 else if i = 1 ∧ j = 3 then 1 else 0
  let H₁ : Matrix (Fin 2) (Fin 4) ℂ :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1 else if i = 0 ∧ j = 2 then 1
      else if i = 1 ∧ j = 0 then 1 else if i = 1 ∧ j = 3 then Complex.I else 0
  let W₀ : Matrix (Fin 4) (Fin 1) ℂ :=
    Matrix.of fun i _ ↦
      if i = 0 then Complex.I else if i = 1 then 1 else if i = 3 then -1 else 0
  let W₁ : Matrix (Fin 4) (Fin 1) ℂ :=
    Matrix.of fun i _ ↦
      if i = 0 then Complex.I else if i = 1 then 1 else if i = 2 then -1 else 0
  let G₀ : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ j ↦ if j = 0 then -Complex.I else 0
  let G₁ : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ j ↦ if j = 1 then -Complex.I else 0
  let H : Fin 2 → Matrix (Fin 2) (Fin 4) ℂ := fun k ↦ if k = 0 then H₀ else H₁
  let W : Fin 2 → Matrix (Fin 4) (Fin 1) ℂ := fun k ↦ if k = 0 then W₀ else W₁
  let G : Fin 2 → Matrix (Fin 1) (Fin 2) ℂ := fun k ↦ if k = 0 then G₀ else G₁
  refine ⟨H, W, G, ?_, ?_, ?_, ?_⟩
  · intro k
    fin_cases k
    · let R₀ : Matrix (Fin 4) (Fin 2) ℂ :=
        Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
      have hright : H₀ * R₀ = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [H₀, R₀, Matrix.mul_apply, Fin.sum_univ_four]
      have hsurj : Function.Surjective H₀.mulVec := fun y ↦
        ⟨R₀ *ᵥ y, by rw [Matrix.mulVec_mulVec, hright, Matrix.one_mulVec]⟩
      simpa [H] using Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurj
    · let R₁ : Matrix (Fin 4) (Fin 2) ℂ :=
        Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then 1 else 0
      have hright : H₁ * R₁ = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [H₁, R₁, Matrix.mul_apply]
      have hsurj : Function.Surjective H₁.mulVec := fun y ↦
        ⟨R₁ *ᵥ y, by rw [Matrix.mulVec_mulVec, hright, Matrix.one_mulVec]⟩
      simpa [H] using Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurj
  · intro k
    refine ⟨?_, fun j hjk ↦ ?_⟩
    · fin_cases k
      · ext i j; fin_cases i; fin_cases j
        simp [H, W, G, H₀, W₀, G₀, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
      · ext i j; fin_cases i; fin_cases j
        simp [H, W, G, H₁, W₁, G₁, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
    · fin_cases k <;> fin_cases j
      · exact absurd rfl hjk
      · ext a b; fin_cases a; fin_cases b
        simp [H, W, G, H₀, W₁, G₀, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
      · ext a b; fin_cases a; fin_cases b
        simp [H, W, G, H₁, W₀, G₁, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
      · exact absurd rfl hjk
  · intro h0
    have h10 := congrFun (congrFun h0 1) 0
    simp [H, W, H₀, W₁, Matrix.mul_apply, Fin.sum_univ_four] at h10
  · intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [H, W, H₁, W₀, Matrix.mul_apply, Fin.sum_univ_four] at h00

end Witness

end Papers.arxiv_2202_00340
