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

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Papers.arxiv_2202_00340.SystemModel
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Algebra.Module.ULift
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Reduced Channel Zero-Forcing (RCZF) Precoding

Formalizes Section 3 (`\label{sec:rczf_precoding}`) of
*On the Interference Cancellation by Reduced Channel Zero Forcing Class of Precodings in Massive
MIMO Systems* (`arXiv:2202.00340v1`). Defines reduced channels $V_k = B_k H_k$, the Reduced Channel
Zero-Forcing (RCZF) class of precodings, maximal reduced channels, the Interference Cancellation
Condition (existence and uniqueness of linear interference-canceling detectors), explicit
constructions via the Moore–Penrose pseudoinverse of concatenated reduced channels and Eigen
Zero-Forcing (EZF) SVD reduction, and concrete separation/counterexample witnesses.

## Main declarations

- `Papers.arxiv_2202_00340.reducedChannel`, `Papers.arxiv_2202_00340.IsRCZFWith`,
  `Papers.arxiv_2202_00340.IsRCZF`, `Papers.arxiv_2202_00340.IsRCZF.of_witness`:
  linear-map formulation of Definition 2 (`\label{def:RCZF}`).
- `Papers.arxiv_2202_00340.reducedChannelMatrix`, `Papers.arxiv_2202_00340.IsRCZFMatrixWith`,
  `Papers.arxiv_2202_00340.IsRCZFMatrix`, `Papers.arxiv_2202_00340.IsRCZFMatrix.of_witness`,
  `Papers.arxiv_2202_00340.isRCZFMatrixWith_iff_toEuclideanLin`,
  `Papers.arxiv_2202_00340.isRCZFMatrix_iff_toEuclideanLin`: matrix-coordinate formulation of
  Definition 2 and bridges to `Matrix.mulVecLin` and `Matrix.toEuclideanLin`.
- `Papers.arxiv_2202_00340.interferenceSubspace`,
  `Papers.arxiv_2202_00340.IsMaximalReducedChannel`,
  `Papers.arxiv_2202_00340.isMaximalReducedChannel_iff_minimal_ker`,
  `Papers.arxiv_2202_00340.IsRCZF.exists_isMaximalReducedChannel`,
  `Papers.arxiv_2202_00340.IsMaximalReducedChannelMatrix`: maximal reduced channels
  (`\ker B_k = \sum_{j \neq k} \mathrm{Im}(H_k W_j)`).
- `Papers.arxiv_2202_00340.exists_cancelsInterference_iff_isRCZF`,
  `Papers.arxiv_2202_00340.unique_cancelsInterference_of_finrank_eq`,
  `Papers.arxiv_2202_00340.cancelsInterference_eq_of_finrank_eq`,
  `Papers.arxiv_2202_00340.range_sup_interferenceSubspace_eq_top`,
  `Papers.arxiv_2202_00340.exists_cancelsInterferenceMatrix_iff_isRCZFMatrix`,
  `Papers.arxiv_2202_00340.unique_cancelsInterferenceMatrix_of_rank_eq`: Theorem 1
  (`\label{theorem:rczf}`) in both linear-map and matrix forms, plus dimension bounds
  `p_k ≤ q_k ≤ t`.
- `Papers.arxiv_2202_00340.stackedReducedChannel`, `Papers.arxiv_2202_00340.pinvPrecoding`,
  `Papers.arxiv_2202_00340.isRCZFMatrixWith_pinvPrecoding`,
  `Papers.arxiv_2202_00340.ezfReductionMatrix`,
  `Papers.arxiv_2202_00340.reducedChannelMatrix_ezfReductionMatrix_mul_conjTranspose`:
  explicit RCZF precoding via stacked pseudoinverse and EZF singular-value reduction.
- `Papers.arxiv_2202_00340.exists_twoUserComplexRCZF_unique_detector`,
  `Papers.arxiv_2202_00340.exists_nonMaximal_rczf_finrank_eq_not_unique`,
  `Papers.arxiv_2202_00340.exists_mrt_not_isRCZFMatrix`:
  concrete complex MIMO witnesses illustrating RCZF uniqueness, sharpness of maximality, and
  failure of Maximum Ratio Transmission (MRT).

## Source correspondence

- `main.tex`, Section `\label{sec:rczf_precoding}`:
  - Definition 2 (`\label{def:RCZF}`): `Papers.arxiv_2202_00340.reducedChannel`,
    `Papers.arxiv_2202_00340.IsRCZFWith`, `Papers.arxiv_2202_00340.IsRCZF`,
    `Papers.arxiv_2202_00340.reducedChannelMatrix`, `Papers.arxiv_2202_00340.IsRCZFMatrixWith`,
    `Papers.arxiv_2202_00340.IsRCZFMatrix`.
  - EZF SVD reduction (line 181): `Papers.arxiv_2202_00340.ezfReductionMatrix`,
    `Papers.arxiv_2202_00340.reducedChannelMatrix_ezfReductionMatrix_mul_conjTranspose`,
    `Papers.arxiv_2202_00340.rank_reducedChannelMatrix_ezfReductionMatrix`.
  - Stacked pseudoinverse precoding (line 181): `Papers.arxiv_2202_00340.stackedReducedChannel`,
    `Papers.arxiv_2202_00340.pinvPrecoding`,
    `Papers.arxiv_2202_00340.reducedChannelMatrix_pinvPrecoding_self`,
    `Papers.arxiv_2202_00340.reducedChannelMatrix_pinvPrecoding_ne`,
    `Papers.arxiv_2202_00340.isRCZFMatrixWith_pinvPrecoding`.
  - Maximal reduced channels (lines 208, 217): `Papers.arxiv_2202_00340.interferenceSubspace`,
    `Papers.arxiv_2202_00340.IsMaximalReducedChannel`,
    `Papers.arxiv_2202_00340.isMaximalReducedChannel_iff_minimal_ker`,
    `Papers.arxiv_2202_00340.IsRCZF.exists_isMaximalReducedChannel`,
    `Papers.arxiv_2202_00340.IsMaximalReducedChannelMatrix`.
  - Theorem 1 (`\label{theorem:rczf}`, Interference Cancellation Condition):
    - Part 1: `Papers.arxiv_2202_00340.isRCZFWith_of_cancelsInterference`,
      `Papers.arxiv_2202_00340.isRCZF_of_cancelsInterference`.
    - Part 2: `Papers.arxiv_2202_00340.exists_cancelsInterference_of_isRCZF`,
      `Papers.arxiv_2202_00340.exists_cancelsInterference_iff_isRCZF`.
    - Part 3: `Papers.arxiv_2202_00340.unique_cancelsInterference_of_finrank_eq`,
      `Papers.arxiv_2202_00340.cancelsInterference_eq_of_finrank_eq`,
      `Papers.arxiv_2202_00340.range_sup_interferenceSubspace_eq_top`.
    - Matrix counterparts: `exists_cancelsInterferenceMatrix_iff_isRCZFMatrix`,
      `Papers.arxiv_2202_00340.unique_cancelsInterferenceMatrix_of_rank_eq`.
  - MRT non-RCZF comparison (`\label{sec:experiments}`, line 306):
    `Papers.arxiv_2202_00340.exists_mrt_not_isRCZFMatrix`.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2202_00340

universe u v w

section LinearMapRCZF

variable {𝕜 ι A : Type*} [Semiring 𝕜] [AddCommMonoid A] [Module 𝕜 A]
variable {S U D : ι → Type*}
variable [∀ k, AddCommMonoid (S k)] [∀ k, Module 𝕜 (S k)]
variable [∀ k, AddCommMonoid (U k)] [∀ k, Module 𝕜 (U k)]
variable [∀ k, AddCommMonoid (D k)] [∀ k, Module 𝕜 (D k)]

/-- The reduced channel map `V_k = B_k ∘ₗ H_k : A →ₗ[𝕜] D_k` obtained by composing the channel
`H_k : A →ₗ[𝕜] U_k` with a channel-reducing map `B_k : U_k →ₗ[𝕜] D_k`. -/
def reducedChannel (H : ∀ k, A →ₗ[𝕜] U k) (B : ∀ k, U k →ₗ[𝕜] D k) (k : ι) : A →ₗ[𝕜] D k :=
  B k ∘ₗ H k

/-- Definitional characterization of `Papers.arxiv_2202_00340.reducedChannel`. -/
theorem reducedChannel_def (H : ∀ k, A →ₗ[𝕜] U k) (B : ∀ k, U k →ₗ[𝕜] D k) (k : ι) :
    reducedChannel H B k = B k ∘ₗ H k := rfl

/-- Evaluation of `Papers.arxiv_2202_00340.reducedChannel` at an antenna vector `a : A`. -/
@[simp, grind =]
theorem reducedChannel_apply (H : ∀ k, A →ₗ[𝕜] U k) (B : ∀ k, U k →ₗ[𝕜] D k) (k : ι) (a : A) :
    reducedChannel H B k a = B k (H k a) := rfl

/-- Taking `B_k = id` recovers the unreduced channel `H_k` (standard zero-forcing). -/
@[simp]
theorem reducedChannel_id (H : ∀ k, A →ₗ[𝕜] U k) (k : ι) :
    reducedChannel H (fun _ ↦ LinearMap.id) k = H k :=
  LinearMap.id_comp (H k)

/-- The interference subspace `∑_{j ≠ k} Im(H_k ∘ₗ W_j) ≤ U_k` at receiver `k`. -/
def interferenceSubspace (H : ∀ k, A →ₗ[𝕜] U k) (W : ∀ k, S k →ₗ[𝕜] A) (k : ι) :
    Submodule 𝕜 (U k) :=
  ⨆ (j : ι) (_ : j ≠ k), LinearMap.range (H k ∘ₗ W j)

/-- Definitional characterization of `Papers.arxiv_2202_00340.interferenceSubspace`. -/
theorem interferenceSubspace_def (H : ∀ k, A →ₗ[𝕜] U k) (W : ∀ k, S k →ₗ[𝕜] A) (k : ι) :
    interferenceSubspace H W k = ⨆ (j : ι) (_ : j ≠ k), LinearMap.range (H k ∘ₗ W j) := rfl

/-- Every interfering user's image `Im(H_k ∘ₗ W_j)` (`j ≠ k`) lies in
`interferenceSubspace H W k`. -/
theorem range_comp_le_interferenceSubspace (H : ∀ k, A →ₗ[𝕜] U k) (W : ∀ k, S k →ₗ[𝕜] A)
    {j k : ι} (hjk : j ≠ k) : LinearMap.range (H k ∘ₗ W j) ≤ interferenceSubspace H W k :=
  le_iSup_of_le j (le_iSup (fun _ : j ≠ k ↦ LinearMap.range (H k ∘ₗ W j)) hjk)

/-- `interferenceSubspace H W k ≤ M` holds if and only if `Im(H_k ∘ₗ W_j) ≤ M` for all `j ≠ k`. -/
theorem interferenceSubspace_le_iff (H : ∀ k, A →ₗ[𝕜] U k) (W : ∀ k, S k →ₗ[𝕜] A) (k : ι)
    (M : Submodule 𝕜 (U k)) :
    interferenceSubspace H W k ≤ M ↔ ∀ j, j ≠ k → LinearMap.range (H k ∘ₗ W j) ≤ M := by
  simp only [interferenceSubspace_def, iSup_le_iff]

/-- `interferenceSubspace H W k ≤ ker B'` holds if and only if `B' ∘ₗ H_k ∘ₗ W_j = 0` for all
`j ≠ k`. -/
theorem interferenceSubspace_le_ker_iff {D' : Type*} [AddCommMonoid D'] [Module 𝕜 D']
    (H : ∀ k, A →ₗ[𝕜] U k) (W : ∀ k, S k →ₗ[𝕜] A) (k : ι) (B' : U k →ₗ[𝕜] D') :
    interferenceSubspace H W k ≤ LinearMap.ker B' ↔ ∀ j, j ≠ k → B' ∘ₗ H k ∘ₗ W j = 0 := by
  rw [interferenceSubspace_le_iff]; exact forall₂_congr fun j _ ↦ LinearMap.range_le_ker_iff

end LinearMapRCZF

section FieldRCZF

variable {𝕜 : Type*} [Field 𝕜] {ι : Type*} {A : Type*} [AddCommGroup A] [Module 𝕜 A]
variable {S : ι → Type v} [∀ k, AddCommGroup (S k)] [∀ k, Module 𝕜 (S k)]
variable {U : ι → Type u} [∀ k, AddCommGroup (U k)] [∀ k, Module 𝕜 (U k)]

section FieldRCZFWith

variable {D : ι → Type w} [∀ k, AddCommGroup (D k)] [∀ k, Module 𝕜 (D k)]

/-- Witnessed Reduced Channel Zero-Forcing predicate (Definition 2): `W` is RCZF with respect to
channel-reducing maps `B_k : U_k →ₗ[𝕜] D_k` if `V_k ∘ₗ W_j = 0` for `j ≠ k` and
`rk(V_k ∘ₗ W_k) = rk(W_k) = dim S_k`, where `V_k = reducedChannel H B k`. -/
def IsRCZFWith (H : ∀ k, A →ₗ[𝕜] U k) (W : ∀ k, S k →ₗ[𝕜] A) (B : ∀ k, U k →ₗ[𝕜] D k) : Prop :=
  (∀ k j, j ≠ k → reducedChannel H B k ∘ₗ W j = 0) ∧
    ∀ k, Module.finrank 𝕜 (LinearMap.range (reducedChannel H B k ∘ₗ W k)) =
        Module.finrank 𝕜 (S k) ∧
      Module.finrank 𝕜 (LinearMap.range (W k)) = Module.finrank 𝕜 (S k)

/-- Definitional equivalence for `Papers.arxiv_2202_00340.IsRCZFWith`. -/
theorem isRCZFWith_def (H : ∀ k, A →ₗ[𝕜] U k) (W : ∀ k, S k →ₗ[𝕜] A) (B : ∀ k, U k →ₗ[𝕜] D k) :
    IsRCZFWith H W B ↔
      (∀ k j, j ≠ k → reducedChannel H B k ∘ₗ W j = 0) ∧
        ∀ k, Module.finrank 𝕜 (LinearMap.range (reducedChannel H B k ∘ₗ W k)) =
            Module.finrank 𝕜 (S k) ∧
          Module.finrank 𝕜 (LinearMap.range (W k)) = Module.finrank 𝕜 (S k) := Iff.rfl

/-- Characterization of `Papers.arxiv_2202_00340.IsRCZFWith`. -/
@[simp, grind =]
theorem isRCZFWith_iff {H : ∀ k, A →ₗ[𝕜] U k} {W : ∀ k, S k →ₗ[𝕜] A} {B : ∀ k, U k →ₗ[𝕜] D k} :
    IsRCZFWith H W B ↔
      (∀ k j, j ≠ k → reducedChannel H B k ∘ₗ W j = 0) ∧
        ∀ k, Module.finrank 𝕜 (LinearMap.range (reducedChannel H B k ∘ₗ W k)) =
            Module.finrank 𝕜 (S k) ∧
          Module.finrank 𝕜 (LinearMap.range (W k)) = Module.finrank 𝕜 (S k) := Iff.rfl

/-- Under `IsRCZFWith H W B`, cross-user reduced-channel leakage `reducedChannel H B k ∘ₗ W j`
vanishes for `j ≠ k`. -/
theorem IsRCZFWith.comp_ne {H : ∀ k, A →ₗ[𝕜] U k} {W : ∀ k, S k →ₗ[𝕜] A} {B : ∀ k, U k →ₗ[𝕜] D k}
    (h : IsRCZFWith H W B) {k j : ι} (hjk : j ≠ k) : reducedChannel H B k ∘ₗ W j = 0 :=
  h.1 k j hjk

/-- Under `IsRCZFWith H W B`, `reducedChannel H B k ∘ₗ W k` is injective. -/
theorem IsRCZFWith.injective_reducedChannel_comp_self [∀ k, FiniteDimensional 𝕜 (S k)]
    {H : ∀ k, A →ₗ[𝕜] U k} {W : ∀ k, S k →ₗ[𝕜] A} {B : ∀ k, U k →ₗ[𝕜] D k}
    (h : IsRCZFWith H W B) (k : ι) :
    Function.Injective (reducedChannel H B k ∘ₗ W k) := by
  have hsum := (reducedChannel H B k ∘ₗ W k).finrank_range_add_finrank_ker
  rw [(h.2 k).1] at hsum
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))

/-- Under `IsRCZFWith H W B`, `H_k ∘ₗ W_k` is injective. -/
theorem IsRCZFWith.injective_channel_comp_self [∀ k, FiniteDimensional 𝕜 (S k)]
    {H : ∀ k, A →ₗ[𝕜] U k} {W : ∀ k, S k →ₗ[𝕜] A} {B : ∀ k, U k →ₗ[𝕜] D k}
    (h : IsRCZFWith H W B) (k : ι) :
    Function.Injective (H k ∘ₗ W k) := by
  intro x y hxy
  apply h.injective_reducedChannel_comp_self k
  simp only [LinearMap.comp_apply, reducedChannel_apply] at hxy ⊢
  exact congrArg (B k) hxy

/-- Under `IsRCZFWith H W B`, each precoding map `W k` is injective. -/
theorem IsRCZFWith.injective_precoding [∀ k, FiniteDimensional 𝕜 (S k)]
    {H : ∀ k, A →ₗ[𝕜] U k} {W : ∀ k, S k →ₗ[𝕜] A} {B : ∀ k, U k →ₗ[𝕜] D k}
    (h : IsRCZFWith H W B) (k : ι) : Function.Injective (W k) := by
  intro x y hxy; apply h.injective_channel_comp_self k; simp [hxy]

/-- Under `IsRCZFWith H W B`, the signal subspace `Im(H_k ∘ₗ W_k)` and `ker B_k` are disjoint. -/
theorem IsRCZFWith.disjoint_range_ker [∀ k, FiniteDimensional 𝕜 (S k)]
    {H : ∀ k, A →ₗ[𝕜] U k} {W : ∀ k, S k →ₗ[𝕜] A} {B : ∀ k, U k →ₗ[𝕜] D k}
    (h : IsRCZFWith H W B) (k : ι) :
    Disjoint (LinearMap.range (H k ∘ₗ W k)) (LinearMap.ker (B k)) := by
  rw [Submodule.disjoint_def]; rintro _ ⟨x, rfl⟩ hx
  have h0 : (reducedChannel H B k ∘ₗ W k) x = (reducedChannel H B k ∘ₗ W k) 0 := by
    simpa only [LinearMap.mem_ker, LinearMap.comp_apply, reducedChannel_apply, map_zero] using hx
  simp [h.injective_reducedChannel_comp_self k h0]

/-- Under `IsRCZFWith H W B` in finite dimensions, `rk(W_k) ≤ rk(B_k)`. -/
theorem IsRCZFWith.finrank_range_precoding_le_finrank_range [∀ k, FiniteDimensional 𝕜 (U k)]
    {H : ∀ k, A →ₗ[𝕜] U k} {W : ∀ k, S k →ₗ[𝕜] A} {B : ∀ k, U k →ₗ[𝕜] D k}
    (h : IsRCZFWith H W B) (k : ι) :
    Module.finrank 𝕜 (LinearMap.range (W k)) ≤ Module.finrank 𝕜 (LinearMap.range (B k)) := by
  rw [(h.2 k).2, ← (h.2 k).1]
  have hfin : Module.Finite 𝕜 (LinearMap.range (B k)) := Module.Finite.range (B k)
  exact Submodule.finrank_mono (by rintro _ ⟨x, rfl⟩; exact ⟨H k (W k x), rfl⟩)

/-- A channel-reducing family `B` is maximal for `(H, W)` if `ker B_k` equals the interference
subspace `∑_{j ≠ k} Im(H_k ∘ₗ W_j)` for every user `k`. -/
def IsMaximalReducedChannel
    (H : ∀ k, A →ₗ[𝕜] U k) (W : ∀ k, S k →ₗ[𝕜] A) (B : ∀ k, U k →ₗ[𝕜] D k) : Prop :=
  ∀ k, LinearMap.ker (B k) = interferenceSubspace H W k

/-- Definitional equivalence for `Papers.arxiv_2202_00340.IsMaximalReducedChannel`. -/
theorem isMaximalReducedChannel_def
    (H : ∀ k, A →ₗ[𝕜] U k) (W : ∀ k, S k →ₗ[𝕜] A) (B : ∀ k, U k →ₗ[𝕜] D k) :
    IsMaximalReducedChannel H W B ↔
      ∀ k, LinearMap.ker (B k) = interferenceSubspace H W k := Iff.rfl

/-- Characterization of `Papers.arxiv_2202_00340.IsMaximalReducedChannel`. -/
@[simp, grind =]
theorem isMaximalReducedChannel_iff
    {H : ∀ k, A →ₗ[𝕜] U k} {W : ∀ k, S k →ₗ[𝕜] A} {B : ∀ k, U k →ₗ[𝕜] D k} :
    IsMaximalReducedChannel H W B ↔
      ∀ k, LinearMap.ker (B k) = interferenceSubspace H W k := Iff.rfl

/-- A maximal reduced channel has kernel contained in the kernel of every linear map annihilating
all interfering images `Im(H_k ∘ₗ W_j)` (`j ≠ k`), in any universe. -/
theorem IsMaximalReducedChannel.ker_le_ker
    {H : ∀ k, A →ₗ[𝕜] U k} {W : ∀ k, S k →ₗ[𝕜] A} {B : ∀ k, U k →ₗ[𝕜] D k}
    (h : IsMaximalReducedChannel H W B) {k : ι} {D' : Type*} [AddCommGroup D'] [Module 𝕜 D']
    (B' : U k →ₗ[𝕜] D') (hB' : ∀ j, j ≠ k → B' ∘ₗ H k ∘ₗ W j = 0) :
    LinearMap.ker (B k) ≤ LinearMap.ker B' := by
  rw [h k, interferenceSubspace_le_ker_iff]
  exact hB'

/-- `B` is a maximal reduced channel if and only if it annihilates all cross-user terms
`H_k ∘ₗ W_j` (`j ≠ k`) and has minimum kernel among all maps `B' : U_k →ₗ[𝕜] D'` doing so. -/
theorem isMaximalReducedChannel_iff_minimal_ker
    (H : ∀ k, A →ₗ[𝕜] U k) (W : ∀ k, S k →ₗ[𝕜] A) (B : ∀ k, U k →ₗ[𝕜] D k) :
    IsMaximalReducedChannel H W B ↔
      (∀ k j, j ≠ k → B k ∘ₗ H k ∘ₗ W j = 0) ∧
        ∀ (k : ι) {D' : Type u} [AddCommGroup D'] [Module 𝕜 D'] (B' : U k →ₗ[𝕜] D'),
          (∀ j, j ≠ k → B' ∘ₗ H k ∘ₗ W j = 0) → LinearMap.ker (B k) ≤ LinearMap.ker B' := by
  refine ⟨fun h ↦ ⟨fun k ↦ (interferenceSubspace_le_ker_iff H W k (B k)).mp (h k).ge,
    fun k _ _ _ B' hB' ↦ h.ker_le_ker B' hB'⟩, fun ⟨h0, hmin⟩ k ↦ le_antisymm ?_
    ((interferenceSubspace_le_ker_iff H W k (B k)).mpr (h0 k))⟩
  simpa [Submodule.ker_mkQ] using hmin k (interferenceSubspace H W k).mkQ
    (by rw [← interferenceSubspace_le_ker_iff, Submodule.ker_mkQ])

/-- In finite dimensions, a maximal reduced channel satisfies
`rk(B_k) + dim(interferenceSubspace H W k) = dim U_k`. -/
theorem IsMaximalReducedChannel.finrank_range_add_finrank_interferenceSubspace
    [∀ k, FiniteDimensional 𝕜 (U k)]
    {H : ∀ k, A →ₗ[𝕜] U k} {W : ∀ k, S k →ₗ[𝕜] A} {B : ∀ k, U k →ₗ[𝕜] D k}
    (h : IsMaximalReducedChannel H W B) (k : ι) :
    Module.finrank 𝕜 (LinearMap.range (B k)) + Module.finrank 𝕜 (interferenceSubspace H W k) =
      Module.finrank 𝕜 (U k) := by
  rw [← h k]
  exact (B k).finrank_range_add_finrank_ker

end FieldRCZFWith

/-- Reduced Channel Zero-Forcing (Definition 2): there exists a family of channel-reducing linear
maps `B_k : U_k →ₗ[𝕜] D_k` witnessing `IsRCZFWith H W B`. -/
def IsRCZF (H : ∀ k, A →ₗ[𝕜] U k) (W : ∀ k, S k →ₗ[𝕜] A) : Prop :=
  ∃ (D : ι → Type (max u v)) (_ : ∀ k, AddCommGroup (D k)) (_ : ∀ k, Module 𝕜 (D k))
    (B : ∀ k, U k →ₗ[𝕜] D k), IsRCZFWith H W B

/-- Definitional equivalence for `Papers.arxiv_2202_00340.IsRCZF`. -/
theorem isRCZF_def (H : ∀ k, A →ₗ[𝕜] U k) (W : ∀ k, S k →ₗ[𝕜] A) :
    IsRCZF H W ↔
      ∃ (D : ι → Type (max u v)) (_ : ∀ k, AddCommGroup (D k)) (_ : ∀ k, Module 𝕜 (D k))
        (B : ∀ k, U k →ₗ[𝕜] D k), IsRCZFWith H W B := Iff.rfl

/-- Characterization of `Papers.arxiv_2202_00340.IsRCZF`. -/
@[simp, grind =]
theorem isRCZF_iff {H : ∀ k, A →ₗ[𝕜] U k} {W : ∀ k, S k →ₗ[𝕜] A} :
    IsRCZF H W ↔
      ∃ (D : ι → Type (max u v)) (_ : ∀ k, AddCommGroup (D k)) (_ : ∀ k, Module 𝕜 (D k))
        (B : ∀ k, U k →ₗ[𝕜] D k), IsRCZFWith H W B := Iff.rfl

private lemma isRCZFWith_of_factor [∀ k, FiniteDimensional 𝕜 (S k)]
    {D₁ : ι → Type*} {D₂ : ι → Type*}
    [∀ k, AddCommGroup (D₁ k)] [∀ k, Module 𝕜 (D₁ k)]
    [∀ k, AddCommGroup (D₂ k)] [∀ k, Module 𝕜 (D₂ k)]
    {H : ∀ k, A →ₗ[𝕜] U k} {W : ∀ k, S k →ₗ[𝕜] A}
    {B₁ : ∀ k, U k →ₗ[𝕜] D₁ k} {B₂ : ∀ k, U k →ₗ[𝕜] D₂ k}
    (hB₁ : IsRCZFWith H W B₁)
    (φ : ∀ k, D₂ k →ₗ[𝕜] D₁ k) (hφ : ∀ k, φ k ∘ₗ B₂ k = B₁ k)
    (hker : ∀ k j, j ≠ k → reducedChannel H B₂ k ∘ₗ W j = 0) :
    IsRCZFWith H W B₂ := by
  refine ⟨hker, fun k ↦ ⟨?_, (hB₁.2 k).2⟩⟩
  have hcomp : φ k ∘ₗ (reducedChannel H B₂ k ∘ₗ W k) = reducedChannel H B₁ k ∘ₗ W k := by
    ext x; simpa [reducedChannel_apply] using LinearMap.congr_fun (hφ k) (H k (W k x))
  have hfin₁ : Module.Finite 𝕜 (LinearMap.range (reducedChannel H B₂ k ∘ₗ W k)) :=
    Module.Finite.range _
  have hfin₂ : Module.Finite 𝕜 (LinearMap.range (W k)) := Module.Finite.range _
  have hge : Module.finrank 𝕜 (S k) ≤
      Module.finrank 𝕜 (LinearMap.range (reducedChannel H B₂ k ∘ₗ W k)) := by
    rw [← (hB₁.2 k).1, ← hcomp, LinearMap.range_comp]; exact Submodule.finrank_map_le (φ k) _
  have hle : Module.finrank 𝕜 (LinearMap.range (reducedChannel H B₂ k ∘ₗ W k)) ≤
      Module.finrank 𝕜 (S k) := by
    rw [LinearMap.range_comp, ← (hB₁.2 k).2]; exact Submodule.finrank_map_le _ _
  exact le_antisymm hle hge

/-- Lifts any `IsRCZFWith H W B` witness in an arbitrary universe `w` to `IsRCZF H W` via
`ULift.{v} (U k ⧸ LinearMap.ker (B k))`. -/
theorem IsRCZF.of_witness [∀ k, FiniteDimensional 𝕜 (S k)] {D : ι → Type w}
    [∀ k, AddCommGroup (D k)] [∀ k, Module 𝕜 (D k)]
    {H : ∀ k, A →ₗ[𝕜] U k} {W : ∀ k, S k →ₗ[𝕜] A} {B : ∀ k, U k →ₗ[𝕜] D k}
    (h : IsRCZFWith H W B) : IsRCZF H W := by
  let Q : ι → Type (max u v) := fun k ↦ ULift.{v} (U k ⧸ LinearMap.ker (B k))
  let B' : ∀ k, U k →ₗ[𝕜] Q k := fun k ↦
    ULift.moduleEquiv.symm.toLinearMap ∘ₗ (LinearMap.ker (B k)).mkQ
  let φ : ∀ k, Q k →ₗ[𝕜] D k := fun k ↦
    (LinearMap.ker (B k)).liftQ (B k) le_rfl ∘ₗ ULift.moduleEquiv.toLinearMap
  refine ⟨Q, fun _ ↦ inferInstance, fun _ ↦ inferInstance, B',
    isRCZFWith_of_factor h φ (fun k ↦ LinearMap.ext fun _ ↦ rfl) (fun k j hjk ↦ ?_)⟩
  refine LinearMap.ext fun x ↦ ?_
  have hmem : H k (W j x) ∈ LinearMap.ker (B k) := by
    simpa [reducedChannel_apply] using LinearMap.congr_fun (h.comp_ne hjk) x
  simp only [B', reducedChannel_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
    (Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero, LinearMap.zero_apply]

/-- Every RCZF precoding admits a maximal reduced channel realized on
`ULift.{v} (U k ⧸ interferenceSubspace H W k)`. -/
theorem IsRCZF.exists_isMaximalReducedChannel [∀ k, FiniteDimensional 𝕜 (S k)]
    {H : ∀ k, A →ₗ[𝕜] U k} {W : ∀ k, S k →ₗ[𝕜] A} (h : IsRCZF H W) :
    ∃ B : ∀ k, U k →ₗ[𝕜] ULift.{v} (U k ⧸ interferenceSubspace H W k),
      IsRCZFWith H W B ∧ IsMaximalReducedChannel H W B := by
  obtain ⟨D, _, _, B₀, hB₀⟩ := h
  let Q : ι → Type (max u v) := fun k ↦ ULift.{v} (U k ⧸ interferenceSubspace H W k)
  let B : ∀ k, U k →ₗ[𝕜] Q k := fun k ↦
    ULift.moduleEquiv.symm.toLinearMap ∘ₗ (interferenceSubspace H W k).mkQ
  have hle : ∀ k, interferenceSubspace H W k ≤ LinearMap.ker (B₀ k) := fun k ↦
    (interferenceSubspace_le_ker_iff H W k (B₀ k)).mpr fun j hjk ↦ hB₀.comp_ne hjk
  let φ : ∀ k, Q k →ₗ[𝕜] D k := fun k ↦
    (interferenceSubspace H W k).liftQ (B₀ k) (hle k) ∘ₗ ULift.moduleEquiv.toLinearMap
  have hker : ∀ k j, j ≠ k → reducedChannel H B k ∘ₗ W j = 0 := by
    intro k j hjk
    refine LinearMap.ext fun x ↦ ?_
    have hmem : H k (W j x) ∈ interferenceSubspace H W k :=
      range_comp_le_interferenceSubspace H W hjk ⟨x, rfl⟩
    simp only [B, reducedChannel_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero, LinearMap.zero_apply]
  refine ⟨B, isRCZFWith_of_factor hB₀ φ (fun k ↦ LinearMap.ext fun _ ↦ rfl) hker, fun k ↦ ?_⟩
  ext u; simp [B]

end FieldRCZF

section Theorem1LinearMap

variable {𝕜 : Type*} [Field 𝕜] {ι : Type*} {A : Type*} [AddCommGroup A] [Module 𝕜 A]
variable {S : ι → Type v} [∀ k, AddCommGroup (S k)] [∀ k, Module 𝕜 (S k)]
variable {U : ι → Type u} [∀ k, AddCommGroup (U k)] [∀ k, Module 𝕜 (U k)]

/-- **Theorem 1, Part 1 (Necessity)**: if a linear MIMO system `(H, W, G)` cancels interference,
then `W` is RCZF witnessed by `B = G`. -/
theorem isRCZFWith_of_cancelsInterference {H : ∀ k, A →ₗ[𝕜] U k} {W : ∀ k, S k →ₗ[𝕜] A}
    {G : ∀ k, U k →ₗ[𝕜] S k} (h : CancelsInterference H W G) : IsRCZFWith H W G := by
  refine ⟨fun k j hjk ↦ h.comp_ne hjk, fun k ↦ ⟨?_, ?_⟩⟩
  · rw [show reducedChannel H G k ∘ₗ W k = LinearMap.id from h.comp_self k,
      LinearMap.range_id, finrank_top]
  · refine LinearMap.finrank_range_of_inj fun x y hxy ↦ ?_
    have h1 := LinearMap.congr_fun (h.comp_self k) x
    have h2 := LinearMap.congr_fun (h.comp_self k) y
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2; rw [← h1, ← h2, hxy]

/-- **Theorem 1, Part 1 (Necessity)**: if there exists a family of linear detectors canceling
interference, then the precoding `W` is RCZF. -/
theorem isRCZF_of_cancelsInterference [∀ k, FiniteDimensional 𝕜 (S k)]
    {H : ∀ k, A →ₗ[𝕜] U k} {W : ∀ k, S k →ₗ[𝕜] A} {G : ∀ k, U k →ₗ[𝕜] S k}
    (h : CancelsInterference H W G) : IsRCZF H W :=
  IsRCZF.of_witness (isRCZFWith_of_cancelsInterference h)

section Theorem1FinS

variable [∀ k, FiniteDimensional 𝕜 (S k)]

section Theorem1WithD

variable {D : ι → Type w} [∀ k, AddCommGroup (D k)] [∀ k, Module 𝕜 (D k)]

/-- **Theorem 1, Part 2 (Sufficiency, witnessed)**: given any RCZF witness `IsRCZFWith H W B`,
there exist linear detection maps `G_k : U_k →ₗ[𝕜] S_k` canceling interference. -/
theorem exists_cancelsInterference_of_isRCZFWith
    {H : ∀ k, A →ₗ[𝕜] U k} {W : ∀ k, S k →ₗ[𝕜] A} {B : ∀ k, U k →ₗ[𝕜] D k}
    (h : IsRCZFWith H W B) :
    ∃ G : ∀ k, U k →ₗ[𝕜] S k, CancelsInterference H W G := by
  choose C hC using fun k ↦
    Submodule.exists_isCompl (LinearMap.range (H k ∘ₗ W k) ⊔ LinearMap.ker (B k))
  have hcompl : ∀ k, IsCompl (LinearMap.range (H k ∘ₗ W k)) (LinearMap.ker (B k) ⊔ C k) := by
    intro k; refine ⟨?_, by rw [codisjoint_iff, ← sup_assoc, (hC k).sup_eq_top]⟩
    rw [Submodule.disjoint_def]; intro x hxP hxTC
    obtain ⟨t, ht, c, hc, rfl⟩ := Submodule.mem_sup.mp hxTC
    have hc_mem : c ∈ LinearMap.range (H k ∘ₗ W k) ⊔ LinearMap.ker (B k) := by
      simpa using Submodule.sub_mem _ (Submodule.mem_sup_left hxP) (Submodule.mem_sup_right ht)
    have hc0 : c = 0 := Submodule.disjoint_def.mp (hC k).disjoint c hc_mem hc
    subst hc0; rw [add_zero] at hxP ⊢
    exact Submodule.disjoint_def.mp (h.disjoint_range_ker k) t hxP ht
  let G : ∀ k, U k →ₗ[𝕜] S k := fun k ↦
    LinearMap.linearProjOfIsCompl (LinearMap.ker (B k) ⊔ C k) (H k ∘ₗ W k)
      (h.injective_channel_comp_self k) (hcompl k)
  refine ⟨G, fun k ↦ ⟨LinearMap.ext fun x ↦ ?_, fun j hjk ↦ LinearMap.ext fun x ↦ ?_⟩⟩
  · simpa [G] using LinearMap.linearProjOfIsCompl_apply_left (LinearMap.ker (B k) ⊔ C k)
      (H k ∘ₗ W k) (h.injective_channel_comp_self k) (hcompl k) x
  · have hxB : (H k ∘ₗ W j) x ∈ LinearMap.ker (B k) := by
      simpa [reducedChannel_apply] using LinearMap.congr_fun (h.comp_ne hjk) x
    simpa [G] using LinearMap.linearProjOfIsCompl_apply_right' (LinearMap.ker (B k) ⊔ C k)
      (H k ∘ₗ W k) (h.injective_channel_comp_self k) (hcompl k) ((H k ∘ₗ W j) x)
      (Submodule.mem_sup_left hxB)

/-- Under `IsRCZFWith H W B` and `IsMaximalReducedChannel H W B`, the signal subspace
`Im(H_k ∘ₗ W_k)` and the interference subspace `interferenceSubspace H W k` are disjoint. -/
theorem disjoint_range_interferenceSubspace
    {H : ∀ k, A →ₗ[𝕜] U k} {W : ∀ k, S k →ₗ[𝕜] A} {B : ∀ k, U k →ₗ[𝕜] D k}
    (hB : IsRCZFWith H W B) (hmax : IsMaximalReducedChannel H W B) (k : ι) :
    Disjoint (LinearMap.range (H k ∘ₗ W k)) (interferenceSubspace H W k) := by
  rw [← hmax k]
  exact hB.disjoint_range_ker k

/-- Under `IsRCZFWith H W B`, `IsMaximalReducedChannel H W B`, and `rk B_k = rk W_k` in finite
dimensions, `Im(H_k ∘ₗ W_k)` and `interferenceSubspace H W k` are complementary (`IsCompl`). -/
theorem isCompl_range_interferenceSubspace [∀ k, FiniteDimensional 𝕜 (U k)]
    {H : ∀ k, A →ₗ[𝕜] U k} {W : ∀ k, S k →ₗ[𝕜] A} {B : ∀ k, U k →ₗ[𝕜] D k}
    (hB : IsRCZFWith H W B) (hmax : IsMaximalReducedChannel H W B)
    (hrank : ∀ k, Module.finrank 𝕜 (LinearMap.range (B k)) =
      Module.finrank 𝕜 (LinearMap.range (W k))) (k : ι) :
    IsCompl (LinearMap.range (H k ∘ₗ W k)) (interferenceSubspace H W k) := by
  refine (Submodule.isCompl_iff_disjoint _ _ ?_).mpr
    (disjoint_range_interferenceSubspace hB hmax k)
  have hP : Module.finrank 𝕜 (LinearMap.range (H k ∘ₗ W k)) = Module.finrank 𝕜 (S k) :=
    LinearMap.finrank_range_of_inj (hB.injective_channel_comp_self k)
  have hBT := hmax.finrank_range_add_finrank_interferenceSubspace k
  rw [hrank k, (hB.2 k).2] at hBT
  omega

/-- Corollary of Theorem 1, Part 3: when `B` is maximal RCZF and `rk B_k = rk W_k`, the signal
subspace `Im(H_k ∘ₗ W_k)` and interference subspace `∑_{j ≠ k} Im(H_k ∘ₗ W_j)` span `U_k`. -/
theorem range_sup_interferenceSubspace_eq_top [∀ k, FiniteDimensional 𝕜 (U k)]
    {H : ∀ k, A →ₗ[𝕜] U k} {W : ∀ k, S k →ₗ[𝕜] A} {B : ∀ k, U k →ₗ[𝕜] D k}
    (hB : IsRCZFWith H W B) (hmax : IsMaximalReducedChannel H W B)
    (hrank : ∀ k, Module.finrank 𝕜 (LinearMap.range (B k)) =
      Module.finrank 𝕜 (LinearMap.range (W k))) (k : ι) :
    LinearMap.range (H k ∘ₗ W k) ⊔ interferenceSubspace H W k = ⊤ :=
  (isCompl_range_interferenceSubspace hB hmax hrank k).sup_eq_top

/-- **Theorem 1, Part 3 (Detector uniqueness)**: for a maximal RCZF witness `B` satisfying
`rk B_k = rk W_k` in finite dimensions, any two interference-canceling detectors coincide. -/
theorem cancelsInterference_eq_of_finrank_eq [∀ k, FiniteDimensional 𝕜 (U k)]
    {H : ∀ k, A →ₗ[𝕜] U k} {W : ∀ k, S k →ₗ[𝕜] A} {B : ∀ k, U k →ₗ[𝕜] D k}
    (hB : IsRCZFWith H W B) (hmax : IsMaximalReducedChannel H W B)
    (hrank : ∀ k, Module.finrank 𝕜 (LinearMap.range (B k)) =
      Module.finrank 𝕜 (LinearMap.range (W k)))
    {G₁ G₂ : ∀ k, U k →ₗ[𝕜] S k}
    (hG₁ : CancelsInterference H W G₁) (hG₂ : CancelsInterference H W G₂) :
    G₁ = G₂ := by
  funext k
  refine LinearMap.ext fun u ↦ ?_
  have hu : u ∈ LinearMap.range (H k ∘ₗ W k) ⊔ interferenceSubspace H W k := by
    rw [range_sup_interferenceSubspace_eq_top hB hmax hrank k]
    exact Submodule.mem_top
  obtain ⟨_, ⟨x, rfl⟩, t, ht, rfl⟩ := Submodule.mem_sup.mp hu
  have ht₁ : G₁ k t = 0 :=
    ((interferenceSubspace_le_ker_iff H W k (G₁ k)).mpr fun j hjk ↦ hG₁.comp_ne hjk) ht
  have ht₂ : G₂ k t = 0 :=
    ((interferenceSubspace_le_ker_iff H W k (G₂ k)).mpr fun j hjk ↦ hG₂.comp_ne hjk) ht
  have hx₁ : G₁ k (H k (W k x)) = x := by
    simpa using LinearMap.congr_fun (hG₁.comp_self k) x
  have hx₂ : G₂ k (H k (W k x)) = x := by
    simpa using LinearMap.congr_fun (hG₂.comp_self k) x
  simp [map_add, hx₁, hx₂, ht₁, ht₂]

/-- **Theorem 1, Part 3 (Existence and uniqueness)**: for a maximal RCZF witness `B` satisfying
`rk B_k = rk W_k` in finite dimensions, there exists a unique interference-canceling detector
`G : ∀ k, U_k →ₗ[𝕜] S_k`. -/
theorem unique_cancelsInterference_of_finrank_eq [∀ k, FiniteDimensional 𝕜 (U k)]
    {H : ∀ k, A →ₗ[𝕜] U k} {W : ∀ k, S k →ₗ[𝕜] A} {B : ∀ k, U k →ₗ[𝕜] D k}
    (hB : IsRCZFWith H W B) (hmax : IsMaximalReducedChannel H W B)
    (hrank : ∀ k, Module.finrank 𝕜 (LinearMap.range (B k)) =
      Module.finrank 𝕜 (LinearMap.range (W k))) :
    ∃! G : ∀ k, U k →ₗ[𝕜] S k, CancelsInterference H W G := by
  obtain ⟨G, hG⟩ := exists_cancelsInterference_of_isRCZFWith hB
  exact ⟨G, hG, fun _ hG' ↦ cancelsInterference_eq_of_finrank_eq hB hmax hrank hG' hG⟩

end Theorem1WithD

/-- **Theorem 1, Part 2 (Sufficiency)**: if precoding `W` is RCZF, then there exist linear
detection maps `G_k : U_k →ₗ[𝕜] S_k` canceling interference. -/
theorem exists_cancelsInterference_of_isRCZF {H : ∀ k, A →ₗ[𝕜] U k} {W : ∀ k, S k →ₗ[𝕜] A}
    (h : IsRCZF H W) :
    ∃ G : ∀ k, U k →ₗ[𝕜] S k, CancelsInterference H W G := by
  obtain ⟨_, _, _, _, hB⟩ := h
  exact exists_cancelsInterference_of_isRCZFWith hB

/-- **Theorem 1, Parts 1 & 2 (Interference Cancellation Condition)**: in a noiseless linear MIMO
system, interference-canceling detectors exist if and only if the precoding is RCZF. -/
theorem exists_cancelsInterference_iff_isRCZF (H : ∀ k, A →ₗ[𝕜] U k) (W : ∀ k, S k →ₗ[𝕜] A) :
    (∃ G : ∀ k, U k →ₗ[𝕜] S k, CancelsInterference H W G) ↔ IsRCZF H W :=
  ⟨fun ⟨_, hG⟩ ↦ isRCZF_of_cancelsInterference hG, exists_cancelsInterference_of_isRCZF⟩

/-- Dimension inequality `p_k ≤ q_k ≤ t`: under full-rank channels and RCZF precoding,
`dim S_k ≤ dim U_k ≤ dim A`. -/
theorem finrank_le_of_isRCZF_of_isFullRankChannel [FiniteDimensional 𝕜 A]
    [∀ k, FiniteDimensional 𝕜 (U k)]
    {H : ∀ k, A →ₗ[𝕜] U k} {W : ∀ k, S k →ₗ[𝕜] A}
    (hH : IsFullRankChannel H) (hW : IsRCZF H W) (k : ι) :
    Module.finrank 𝕜 (S k) ≤ Module.finrank 𝕜 (U k) ∧
      Module.finrank 𝕜 (U k) ≤ Module.finrank 𝕜 A := by
  obtain ⟨D, _, _, B, hB⟩ := hW
  refine ⟨?_, ?_⟩
  · have hP : Module.finrank 𝕜 (LinearMap.range (H k ∘ₗ W k)) = Module.finrank 𝕜 (S k) :=
      LinearMap.finrank_range_of_inj (hB.injective_channel_comp_self k)
    rw [← hP]
    exact Submodule.finrank_le (LinearMap.range (H k ∘ₗ W k))
  · rw [← (isFullRankChannel_iff_finrank_range H).mp hH k]
    exact LinearMap.finrank_range_le (H k)

end Theorem1FinS

end Theorem1LinearMap

section MatrixRCZF

variable {𝕜 ι T : Type*} {P Q D : ι → Type*}

section MatrixDefs

variable [Semiring 𝕜] [∀ k, Fintype (Q k)]

/-- Matrix-coordinate reduced channel `V_k = B_k * H_k : Matrix (D_k) T 𝕜`. -/
def reducedChannelMatrix (H : ∀ k, Matrix (Q k) T 𝕜) (B : ∀ k, Matrix (D k) (Q k) 𝕜) (k : ι) :
    Matrix (D k) T 𝕜 := B k * H k

/-- Definitional characterization of `Papers.arxiv_2202_00340.reducedChannelMatrix`. -/
theorem reducedChannelMatrix_def (H : ∀ k, Matrix (Q k) T 𝕜) (B : ∀ k, Matrix (D k) (Q k) 𝕜)
    (k : ι) : reducedChannelMatrix H B k = B k * H k := rfl

/-- Entrywise evaluation of `Papers.arxiv_2202_00340.reducedChannelMatrix`. -/
@[simp, grind =]
theorem reducedChannelMatrix_apply (H : ∀ k, Matrix (Q k) T 𝕜) (B : ∀ k, Matrix (D k) (Q k) 𝕜)
    (k : ι) (d : D k) (t : T) : reducedChannelMatrix H B k d t = (B k * H k) d t := rfl

/-- Taking `B_k = 1` recovers the unreduced channel matrix `H_k`. -/
@[simp]
theorem reducedChannelMatrix_one [∀ k, DecidableEq (Q k)] (H : ∀ k, Matrix (Q k) T 𝕜) (k : ι) :
    reducedChannelMatrix H (fun _ ↦ 1) k = H k := Matrix.one_mul (H k)

end MatrixDefs

section MatrixField

variable [Field 𝕜] [Fintype T] [∀ k, Fintype (P k)] [∀ k, Fintype (Q k)]

/-- Matrix-coordinate witnessed RCZF predicate (Definition 2): `V_k * W_j = 0` for `j ≠ k` and
`(V_k * W_k).rank = (W_k).rank = card (P_k)`, where `V_k = reducedChannelMatrix H B k`. -/
def IsRCZFMatrixWith (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜)
    (B : ∀ k, Matrix (D k) (Q k) 𝕜) : Prop :=
  (∀ k j, j ≠ k → reducedChannelMatrix H B k * W j = 0) ∧
    ∀ k, (reducedChannelMatrix H B k * W k).rank = Fintype.card (P k) ∧
      (W k).rank = Fintype.card (P k)

/-- Definitional equivalence for `Papers.arxiv_2202_00340.IsRCZFMatrixWith`. -/
theorem isRCZFMatrixWith_def (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜)
    (B : ∀ k, Matrix (D k) (Q k) 𝕜) :
    IsRCZFMatrixWith H W B ↔
      (∀ k j, j ≠ k → reducedChannelMatrix H B k * W j = 0) ∧
        ∀ k, (reducedChannelMatrix H B k * W k).rank = Fintype.card (P k) ∧
          (W k).rank = Fintype.card (P k) := Iff.rfl

/-- Characterization of `Papers.arxiv_2202_00340.IsRCZFMatrixWith`. -/
@[simp, grind =]
theorem isRCZFMatrixWith_iff {H : ∀ k, Matrix (Q k) T 𝕜} {W : ∀ k, Matrix T (P k) 𝕜}
    {B : ∀ k, Matrix (D k) (Q k) 𝕜} :
    IsRCZFMatrixWith H W B ↔
      (∀ k j, j ≠ k → reducedChannelMatrix H B k * W j = 0) ∧
        ∀ k, (reducedChannelMatrix H B k * W k).rank = Fintype.card (P k) ∧
          (W k).rank = Fintype.card (P k) := Iff.rfl

/-- Matrix-coordinate maximal reduced channel condition: `ker (B_k.mulVecLin)` equals the
interference subspace `∑_{j ≠ k} Im(H_k.mulVecLin ∘ₗ W_j.mulVecLin)`. -/
def IsMaximalReducedChannelMatrix (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜)
    (B : ∀ k, Matrix (D k) (Q k) 𝕜) : Prop :=
  ∀ k, LinearMap.ker (B k).mulVecLin =
    interferenceSubspace (fun k ↦ (H k).mulVecLin) (fun k ↦ (W k).mulVecLin) k

/-- Definitional equivalence for `Papers.arxiv_2202_00340.IsMaximalReducedChannelMatrix`. -/
theorem isMaximalReducedChannelMatrix_def (H : ∀ k, Matrix (Q k) T 𝕜)
    (W : ∀ k, Matrix T (P k) 𝕜) (B : ∀ k, Matrix (D k) (Q k) 𝕜) :
    IsMaximalReducedChannelMatrix H W B ↔
      ∀ k, LinearMap.ker (B k).mulVecLin =
        interferenceSubspace (fun k ↦ (H k).mulVecLin) (fun k ↦ (W k).mulVecLin) k := Iff.rfl

/-- Characterization of `Papers.arxiv_2202_00340.IsMaximalReducedChannelMatrix`. -/
@[simp, grind =]
theorem isMaximalReducedChannelMatrix_iff {H : ∀ k, Matrix (Q k) T 𝕜}
    {W : ∀ k, Matrix T (P k) 𝕜} {B : ∀ k, Matrix (D k) (Q k) 𝕜} :
    IsMaximalReducedChannelMatrix H W B ↔
      ∀ k, LinearMap.ker (B k).mulVecLin =
        interferenceSubspace (fun k ↦ (H k).mulVecLin) (fun k ↦ (W k).mulVecLin) k := Iff.rfl

/-- Dimension identity for a maximal reduced channel matrix:
`rk B_k + dim(interferenceSubspace) = card (Q_k)`. -/
theorem IsMaximalReducedChannelMatrix.rank_add_finrank_interferenceSubspace
    {H : ∀ k, Matrix (Q k) T 𝕜} {W : ∀ k, Matrix T (P k) 𝕜} {B : ∀ k, Matrix (D k) (Q k) 𝕜}
    (h : IsMaximalReducedChannelMatrix H W B) (k : ι) :
    (B k).rank + Module.finrank 𝕜
      (interferenceSubspace (fun k ↦ (H k).mulVecLin) (fun k ↦ (W k).mulVecLin) k) =
      Fintype.card (Q k) := by
  have hsum := (B k).mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, h k, Module.finrank_fintype_fun_eq_card] at hsum
  exact hsum

/-- Bridge from `IsRCZFMatrixWith` to `IsRCZFWith` on `Matrix.mulVecLin`. -/
theorem isRCZFMatrixWith_iff_toLin' (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜)
    (B : ∀ k, Matrix (D k) (Q k) 𝕜) :
    IsRCZFMatrixWith H W B ↔
      IsRCZFWith (fun k ↦ (H k).mulVecLin) (fun k ↦ (W k).mulVecLin)
        (fun k ↦ (B k).mulVecLin) := by
  classical
  simp only [isRCZFMatrixWith_iff, isRCZFWith_iff]
  refine and_congr ?_ (forall_congr' fun k ↦ ?_)
  · refine forall_congr' fun k ↦ forall₂_congr fun j _ ↦ ?_
    rw [reducedChannel_def, reducedChannelMatrix_def, ← Matrix.mulVecLin_mul,
      ← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_zero]
    exact (Matrix.toLin' (m := D k) (n := P j) (R := 𝕜)).injective.eq_iff.symm
  · rw [reducedChannel_def, reducedChannelMatrix_def, ← Matrix.mulVecLin_mul,
      ← Matrix.mulVecLin_mul, Matrix.rank, Matrix.rank, Module.finrank_fintype_fun_eq_card]

/-- Bridge from `IsMaximalReducedChannelMatrix` to `IsMaximalReducedChannel` on
`Matrix.mulVecLin`. -/
theorem isMaximalReducedChannelMatrix_iff_toLin' (H : ∀ k, Matrix (Q k) T 𝕜)
    (W : ∀ k, Matrix T (P k) 𝕜) (B : ∀ k, Matrix (D k) (Q k) 𝕜) :
    IsMaximalReducedChannelMatrix H W B ↔
      IsMaximalReducedChannel (fun k ↦ (H k).mulVecLin) (fun k ↦ (W k).mulVecLin)
        (fun k ↦ (B k).mulVecLin) := Iff.rfl

/-- Matrix-coordinate Reduced Channel Zero-Forcing predicate (Definition 2): there exist row
dimensions `d_k : ℕ` and reducing matrices `B_k : Matrix (Fin (d_k)) (Q_k) 𝕜` witnessing
`IsRCZFMatrixWith H W B`. -/
def IsRCZFMatrix (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜) : Prop :=
  ∃ (d : ι → ℕ) (B : ∀ k, Matrix (Fin (d k)) (Q k) 𝕜), IsRCZFMatrixWith H W B

/-- Definitional equivalence for `Papers.arxiv_2202_00340.IsRCZFMatrix`. -/
theorem isRCZFMatrix_def (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜) :
    IsRCZFMatrix H W ↔
      ∃ (d : ι → ℕ) (B : ∀ k, Matrix (Fin (d k)) (Q k) 𝕜), IsRCZFMatrixWith H W B := Iff.rfl

/-- Characterization of `Papers.arxiv_2202_00340.IsRCZFMatrix`. -/
@[simp, grind =]
theorem isRCZFMatrix_iff {H : ∀ k, Matrix (Q k) T 𝕜} {W : ∀ k, Matrix T (P k) 𝕜} :
    IsRCZFMatrix H W ↔
      ∃ (d : ι → ℕ) (B : ∀ k, Matrix (Fin (d k)) (Q k) 𝕜), IsRCZFMatrixWith H W B := Iff.rfl

private lemma rank_submatrix_equiv_left {K m m' n : Type*} [Field K]
    [Fintype n] (M : Matrix m n K) (e : m' ≃ m) :
    (M.submatrix e id).rank = M.rank := by
  rw [Matrix.rank, Matrix.rank,
    show (M.submatrix e id).mulVecLin =
      (LinearEquiv.funCongrLeft K K e).toLinearMap ∘ₗ M.mulVecLin from rfl,
    LinearMap.range_comp, LinearEquiv.finrank_map_eq]

/-- Reindexes an `IsRCZFMatrixWith H W B` witness over arbitrary finite row index types `D_k`
to `IsRCZFMatrix H W`. -/
theorem IsRCZFMatrix.of_witness [∀ k, Finite (D k)]
    {H : ∀ k, Matrix (Q k) T 𝕜} {W : ∀ k, Matrix T (P k) 𝕜}
    {B : ∀ k, Matrix (D k) (Q k) 𝕜} (h : IsRCZFMatrixWith H W B) :
    IsRCZFMatrix H W := by
  let e : ∀ k, Fin (Nat.card (D k)) ≃ D k := fun k ↦ (Finite.equivFin (D k)).symm
  let B' : ∀ k, Matrix (Fin (Nat.card (D k))) (Q k) 𝕜 := fun k ↦ (B k).submatrix (e k) id
  have hmul : ∀ k j, reducedChannelMatrix H B' k * W j =
      (reducedChannelMatrix H B k * W j).submatrix (e k) id := fun k j ↦ by
    ext i r; rfl
  refine ⟨fun k ↦ Nat.card (D k), B', fun k j hjk ↦ ?_, fun k ↦ ⟨?_, (h.2 k).2⟩⟩
  · rw [hmul k j, h.1 k j hjk]; rfl
  · rw [hmul k k, rank_submatrix_equiv_left, (h.2 k).1]

/-- Bridge from `IsRCZFMatrix` to `IsRCZF` on `Matrix.mulVecLin`. -/
theorem isRCZFMatrix_iff_toLin' (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜) :
    IsRCZFMatrix H W ↔ IsRCZF (fun k ↦ (H k).mulVecLin) (fun k ↦ (W k).mulVecLin) := by
  classical
  refine ⟨fun ⟨d, B, hB⟩ ↦ IsRCZF.of_witness ((isRCZFMatrixWith_iff_toLin' H W B).mp hB),
    fun ⟨D', _, _, B_lin, hB⟩ ↦ ?_⟩
  let d : ι → ℕ := fun k ↦ Module.finrank 𝕜 (LinearMap.range (B_lin k))
  let b : ∀ k, Module.Basis (Fin (d k)) 𝕜 (LinearMap.range (B_lin k)) := fun k ↦
    Module.finBasis 𝕜 (LinearMap.range (B_lin k))
  let B'_lin : ∀ k, (Q k → 𝕜) →ₗ[𝕜] (Fin (d k) → 𝕜) := fun k ↦
    (b k).equivFun.toLinearMap ∘ₗ (B_lin k).rangeRestrict
  let B : ∀ k, Matrix (Fin (d k)) (Q k) 𝕜 := fun k ↦ LinearMap.toMatrix' (B'_lin k)
  have hBmul : ∀ k, (B k).mulVecLin = B'_lin k := fun k ↦ Matrix.toLin'_toMatrix' (B'_lin k)
  let φ : ∀ k, (Fin (d k) → 𝕜) →ₗ[𝕜] D' k := fun k ↦
    (LinearMap.range (B_lin k)).subtype ∘ₗ (b k).equivFun.symm.toLinearMap
  have hφ : ∀ k, φ k ∘ₗ (B k).mulVecLin = B_lin k := by
    intro k
    rw [hBmul k]
    refine LinearMap.ext fun x ↦ ?_
    simp [φ, B'_lin]
  have hφ_inj : ∀ k, Function.Injective (φ k) := fun k ↦
    Subtype.val_injective.comp (b k).equivFun.symm.injective
  have hker : ∀ k j, j ≠ k →
      reducedChannel (fun k ↦ (H k).mulVecLin) (fun k ↦ (B k).mulVecLin) k ∘ₗ
        (W j).mulVecLin = 0 := by
    intro k j hjk
    refine LinearMap.ext fun x ↦ hφ_inj k ?_
    have hx := LinearMap.congr_fun (hB.comp_ne hjk) x
    simpa [reducedChannel_apply, ← hφ k] using hx
  exact ⟨d, B, (isRCZFMatrixWith_iff_toLin' H W B).mpr (isRCZFWith_of_factor hB φ hφ hker)⟩

section MatrixFieldDecP

variable [∀ k, DecidableEq (P k)]

/-- **Theorem 1, Part 1 (Matrix necessity)**: matrix interference cancellation implies
`IsRCZFMatrixWith H W G`. -/
theorem isRCZFMatrixWith_of_cancelsInterferenceMatrix
    {H : ∀ k, Matrix (Q k) T 𝕜} {W : ∀ k, Matrix T (P k) 𝕜}
    {G : ∀ k, Matrix (P k) (Q k) 𝕜} (h : CancelsInterferenceMatrix H W G) :
    IsRCZFMatrixWith H W G :=
  (isRCZFMatrixWith_iff_toLin' H W G).mpr
    (isRCZFWith_of_cancelsInterference ((cancelsInterferenceMatrix_iff_toLin' H W G).mp h))

/-- **Theorem 1, Part 1 (Matrix necessity)**: matrix interference cancellation implies
`IsRCZFMatrix H W`. -/
theorem isRCZFMatrix_of_cancelsInterferenceMatrix
    {H : ∀ k, Matrix (Q k) T 𝕜} {W : ∀ k, Matrix T (P k) 𝕜}
    {G : ∀ k, Matrix (P k) (Q k) 𝕜} (h : CancelsInterferenceMatrix H W G) :
    IsRCZFMatrix H W :=
  IsRCZFMatrix.of_witness (isRCZFMatrixWith_of_cancelsInterferenceMatrix h)

/-- **Theorem 1, Parts 1 & 2 (Matrix Interference Cancellation Condition)**: interference-canceling
detection matrices `G_k` exist if and only if the precoding matrices `W_k` are RCZF. -/
theorem exists_cancelsInterferenceMatrix_iff_isRCZFMatrix
    (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜) :
    (∃ G : ∀ k, Matrix (P k) (Q k) 𝕜, CancelsInterferenceMatrix H W G) ↔
      IsRCZFMatrix H W := by
  classical
  rw [isRCZFMatrix_iff_toLin', ← exists_cancelsInterference_iff_isRCZF]
  refine ⟨fun ⟨G, hG⟩ ↦ ⟨fun k ↦ (G k).mulVecLin,
    (cancelsInterferenceMatrix_iff_toLin' H W G).mp hG⟩, fun ⟨G_lin, hG⟩ ↦ ?_⟩
  refine ⟨fun k ↦ LinearMap.toMatrix' (G_lin k),
    (cancelsInterferenceMatrix_iff_toLin' H W _).mpr ?_⟩
  rwa [show (fun k ↦ (LinearMap.toMatrix' (G_lin k)).mulVecLin) = G_lin from
    funext fun k ↦ Matrix.toLin'_toMatrix' (G_lin k)]

/-- **Theorem 1, Part 3 (Matrix uniqueness)**: for a maximal RCZF witness `B` satisfying
`rk B_k = rk W_k`, any two interference-canceling detection matrix families coincide. -/
theorem cancelsInterferenceMatrix_eq_of_rank_eq
    {H : ∀ k, Matrix (Q k) T 𝕜} {W : ∀ k, Matrix T (P k) 𝕜}
    {B : ∀ k, Matrix (D k) (Q k) 𝕜}
    (hB : IsRCZFMatrixWith H W B) (hmax : IsMaximalReducedChannelMatrix H W B)
    (hrank : ∀ k, (B k).rank = (W k).rank)
    {G₁ G₂ : ∀ k, Matrix (P k) (Q k) 𝕜}
    (hG₁ : CancelsInterferenceMatrix H W G₁) (hG₂ : CancelsInterferenceMatrix H W G₂) :
    G₁ = G₂ := by
  classical
  have heq := cancelsInterference_eq_of_finrank_eq
    ((isRCZFMatrixWith_iff_toLin' H W B).mp hB)
    ((isMaximalReducedChannelMatrix_iff_toLin' H W B).mp hmax)
    hrank
    ((cancelsInterferenceMatrix_iff_toLin' H W G₁).mp hG₁)
    ((cancelsInterferenceMatrix_iff_toLin' H W G₂).mp hG₂)
  funext k
  exact Matrix.toLin'.injective (congrFun heq k)

/-- **Theorem 1, Part 3 (Matrix existence and uniqueness)**: for a maximal RCZF witness `B`
satisfying `rk B_k = rk W_k`, there exists a unique interference-canceling detection matrix
family `G_k : Matrix (P_k) (Q_k) 𝕜`. -/
theorem unique_cancelsInterferenceMatrix_of_rank_eq [∀ k, Finite (D k)]
    {H : ∀ k, Matrix (Q k) T 𝕜} {W : ∀ k, Matrix T (P k) 𝕜}
    {B : ∀ k, Matrix (D k) (Q k) 𝕜}
    (hB : IsRCZFMatrixWith H W B) (hmax : IsMaximalReducedChannelMatrix H W B)
    (hrank : ∀ k, (B k).rank = (W k).rank) :
    ∃! G : ∀ k, Matrix (P k) (Q k) 𝕜, CancelsInterferenceMatrix H W G := by
  obtain ⟨G, hG⟩ := (exists_cancelsInterferenceMatrix_iff_isRCZFMatrix H W).mpr
    (IsRCZFMatrix.of_witness hB)
  exact ⟨G, hG, fun _ hG' ↦ cancelsInterferenceMatrix_eq_of_rank_eq hB hmax hrank hG' hG⟩

end MatrixFieldDecP

/-- Matrix dimension inequality `p_k ≤ q_k ≤ t` under full-rank channels and RCZF precoding. -/
theorem card_le_of_isRCZFMatrix_of_isFullRankChannelMatrix
    {H : ∀ k, Matrix (Q k) T 𝕜} {W : ∀ k, Matrix T (P k) 𝕜}
    (hH : IsFullRankChannelMatrix H) (hW : IsRCZFMatrix H W) (k : ι) :
    Fintype.card (P k) ≤ Fintype.card (Q k) ∧ Fintype.card (Q k) ≤ Fintype.card T := by
  obtain ⟨d, B, hB⟩ := hW
  refine ⟨?_, ?_⟩
  · calc Fintype.card (P k) = (reducedChannelMatrix H B k * W k).rank := (hB.2 k).1.symm
      _ = (B k * (H k * W k)).rank := by rw [reducedChannelMatrix_def, Matrix.mul_assoc]
      _ ≤ (H k * W k).rank := Matrix.rank_mul_le_right (B k) (H k * W k)
      _ ≤ (H k).rank := Matrix.rank_mul_le_left (H k) (W k)
      _ ≤ Fintype.card (Q k) := (H k).rank_le_card_height
  · rw [← hH k]; exact (H k).rank_le_card_width

/-- Matrix dimension inequality `p_k ≤ q_k ≤ t` under full-rank channels and interference
cancellation. -/
theorem card_le_of_cancelsInterferenceMatrix_of_isFullRankChannelMatrix [∀ k, DecidableEq (P k)]
    {H : ∀ k, Matrix (Q k) T 𝕜} {W : ∀ k, Matrix T (P k) 𝕜}
    {G : ∀ k, Matrix (P k) (Q k) 𝕜}
    (hH : IsFullRankChannelMatrix H) (hG : CancelsInterferenceMatrix H W G) (k : ι) :
    Fintype.card (P k) ≤ Fintype.card (Q k) ∧ Fintype.card (Q k) ≤ Fintype.card T :=
  card_le_of_isRCZFMatrix_of_isFullRankChannelMatrix hH
    (isRCZFMatrix_of_cancelsInterferenceMatrix hG) k

end MatrixField

section MatrixEuclidean

variable [RCLike 𝕜] [Fintype T] [DecidableEq T]
  [∀ k, Fintype (P k)] [∀ k, DecidableEq (P k)]
  [∀ k, Fintype (Q k)]

private lemma isRCZF_of_equiv {A₁ A₂ : Type*} {S₁ S₂ U₁ U₂ : ι → Type*}
    [AddCommGroup A₁] [Module 𝕜 A₁] [AddCommGroup A₂] [Module 𝕜 A₂]
    [∀ k, AddCommGroup (S₁ k)] [∀ k, Module 𝕜 (S₁ k)]
    [∀ k, AddCommGroup (S₂ k)] [∀ k, Module 𝕜 (S₂ k)] [∀ k, FiniteDimensional 𝕜 (S₂ k)]
    [∀ k, AddCommGroup (U₁ k)] [∀ k, Module 𝕜 (U₁ k)]
    [∀ k, AddCommGroup (U₂ k)] [∀ k, Module 𝕜 (U₂ k)]
    (eA : A₁ ≃ₗ[𝕜] A₂) (eS : ∀ k, S₁ k ≃ₗ[𝕜] S₂ k) (eU : ∀ k, U₁ k ≃ₗ[𝕜] U₂ k)
    {H₁ : ∀ k, A₁ →ₗ[𝕜] U₁ k} {W₁ : ∀ k, S₁ k →ₗ[𝕜] A₁}
    {H₂ : ∀ k, A₂ →ₗ[𝕜] U₂ k} {W₂ : ∀ k, S₂ k →ₗ[𝕜] A₂}
    (hH : ∀ k, H₂ k = (eU k).toLinearMap ∘ₗ H₁ k ∘ₗ eA.symm.toLinearMap)
    (hW : ∀ k, W₂ k = eA.toLinearMap ∘ₗ W₁ k ∘ₗ (eS k).symm.toLinearMap)
    (h : IsRCZF H₁ W₁) : IsRCZF H₂ W₂ := by
  obtain ⟨D', _, _, B₁, hB₁⟩ := h
  let B₂ : ∀ k, U₂ k →ₗ[𝕜] D' k := fun k ↦ B₁ k ∘ₗ (eU k).symm.toLinearMap
  refine IsRCZF.of_witness (B := B₂) ⟨fun k j hjk ↦ ?_, fun k ↦ ⟨?_, ?_⟩⟩
  · refine LinearMap.ext fun x ↦ ?_
    have hx := LinearMap.congr_fun (hB₁.comp_ne hjk) ((eS j).symm x)
    simpa [B₂, hH k, hW j, reducedChannel_apply] using hx
  · have hrg : LinearMap.range (reducedChannel H₂ B₂ k ∘ₗ W₂ k) =
        LinearMap.range (reducedChannel H₁ B₁ k ∘ₗ W₁ k) := by
      ext y
      simp only [LinearMap.mem_range, LinearMap.comp_apply, reducedChannel_apply, B₂,
        hH k, hW k, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨(eS k).symm x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨eS k x, by simpa using hx⟩⟩
    rw [hrg, (hB₁.2 k).1, (eS k).finrank_eq]
  · have hrg : LinearMap.range (W₂ k) = Submodule.map eA.toLinearMap (LinearMap.range (W₁ k)) := by
      ext y
      simp only [LinearMap.mem_range, Submodule.mem_map, hW k, LinearMap.comp_apply,
        LinearEquiv.coe_coe]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨W₁ k ((eS k).symm x), ⟨(eS k).symm x, rfl⟩, hx⟩,
        fun ⟨_, ⟨x, rfl⟩, hx⟩ ↦ ⟨eS k x, by simpa using hx⟩⟩
    rw [hrg, LinearEquiv.finrank_map_eq, (hB₁.2 k).2, (eS k).finrank_eq]

/-- Bridge from `IsRCZFMatrixWith` to `IsRCZFWith` on `Matrix.toEuclideanLin`. -/
theorem isRCZFMatrixWith_iff_toEuclideanLin [∀ k, DecidableEq (Q k)]
    (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜) (B : ∀ k, Matrix (D k) (Q k) 𝕜) :
    IsRCZFMatrixWith H W B ↔
      IsRCZFWith (fun k ↦ (H k).toEuclideanLin) (fun k ↦ (W k).toEuclideanLin)
        (fun k ↦ (B k).toEuclideanLin) := by
  classical
  simp only [isRCZFMatrixWith_iff, isRCZFWith_iff]
  refine and_congr ?_ (forall_congr' fun k ↦ ?_)
  · refine forall_congr' fun k ↦ forall₂_congr fun j _ ↦ ?_
    rw [reducedChannel_def, reducedChannelMatrix_def, ← Matrix.toLpLin_mul_same,
      ← Matrix.toLpLin_mul_same,
      ← map_zero (Matrix.toEuclideanLin (m := D k) (n := P j) (𝕜 := 𝕜))]
    exact (Matrix.toEuclideanLin (m := D k) (n := P j) (𝕜 := 𝕜)).injective.eq_iff.symm
  · rw [reducedChannel_def, reducedChannelMatrix_def, ← Matrix.toLpLin_mul_same,
      ← Matrix.toLpLin_mul_same, Matrix.rank_eq_finrank_range_toEuclideanLin,
      Matrix.rank_eq_finrank_range_toEuclideanLin, finrank_euclideanSpace]

/-- Bridge from `IsRCZFMatrix` to `IsRCZF` on `Matrix.toEuclideanLin`. -/
theorem isRCZFMatrix_iff_toEuclideanLin (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜) :
    IsRCZFMatrix H W ↔ IsRCZF (fun k ↦ (H k).toEuclideanLin) (fun k ↦ (W k).toEuclideanLin) := by
  rw [isRCZFMatrix_iff_toLin']
  let eT : EuclideanSpace 𝕜 T ≃ₗ[𝕜] (T → 𝕜) := WithLp.linearEquiv 2 𝕜 _
  let eP : ∀ k, EuclideanSpace 𝕜 (P k) ≃ₗ[𝕜] (P k → 𝕜) := fun k ↦ WithLp.linearEquiv 2 𝕜 _
  let eQ : ∀ k, EuclideanSpace 𝕜 (Q k) ≃ₗ[𝕜] (Q k → 𝕜) := fun k ↦ WithLp.linearEquiv 2 𝕜 _
  exact ⟨isRCZF_of_equiv eT.symm (fun k ↦ (eP k).symm) (fun k ↦ (eQ k).symm)
    (fun _ ↦ rfl) (fun _ ↦ rfl), isRCZF_of_equiv eT eP eQ (fun _ ↦ rfl) (fun _ ↦ rfl)⟩

/-- Bridge from `IsMaximalReducedChannelMatrix` to `IsMaximalReducedChannel` on
`Matrix.toEuclideanLin`. -/
theorem isMaximalReducedChannelMatrix_iff_toEuclideanLin [∀ k, DecidableEq (Q k)]
    (H : ∀ k, Matrix (Q k) T 𝕜) (W : ∀ k, Matrix T (P k) 𝕜)
    (B : ∀ k, Matrix (D k) (Q k) 𝕜) :
    IsMaximalReducedChannelMatrix H W B ↔
      IsMaximalReducedChannel (fun k ↦ (H k).toEuclideanLin)
        (fun k ↦ (W k).toEuclideanLin) (fun k ↦ (B k).toEuclideanLin) := by
  classical
  let eP : ∀ k, EuclideanSpace 𝕜 (P k) ≃ₗ[𝕜] (P k → 𝕜) := fun k ↦ WithLp.linearEquiv 2 𝕜 _
  let eQ : ∀ k, EuclideanSpace 𝕜 (Q k) ≃ₗ[𝕜] (Q k → 𝕜) := fun k ↦ WithLp.linearEquiv 2 𝕜 _
  let eD : ∀ k, EuclideanSpace 𝕜 (D k) ≃ₗ[𝕜] (D k → 𝕜) := fun k ↦ WithLp.linearEquiv 2 𝕜 _
  refine forall_congr' fun k ↦ ?_
  let φ := Submodule.orderIsoMapComap (eQ k).symm
  have hker : LinearMap.ker (B k).toEuclideanLin = φ (LinearMap.ker (B k).mulVecLin) := by
    ext x
    simp only [φ, Submodule.orderIsoMapComap_apply, Submodule.mem_map_equiv,
      LinearEquiv.symm_symm, LinearMap.mem_ker]
    exact (eD k).symm.map_eq_zero_iff
  have hint : interferenceSubspace (fun k ↦ (H k).toEuclideanLin)
      (fun k ↦ (W k).toEuclideanLin) k =
      φ (interferenceSubspace (fun k ↦ (H k).mulVecLin) (fun k ↦ (W k).mulVecLin) k) := by
    simp only [interferenceSubspace_def, map_iSup]
    refine iSup_congr fun j ↦ iSup_congr fun _ ↦ ?_
    ext x
    simp only [φ, Submodule.orderIsoMapComap_apply, Submodule.mem_map_equiv,
      LinearEquiv.symm_symm, LinearMap.mem_range, LinearMap.comp_apply]
    have hHW : ∀ v, (H k).toEuclideanLin ((W j).toEuclideanLin v) =
        (eQ k).symm ((H k).mulVecLin ((W j).mulVecLin (eP j v))) := fun _ ↦ rfl
    refine ⟨fun ⟨v, hv⟩ ↦ ⟨eP j v, by simpa [hHW v] using congrArg (eQ k) hv⟩,
      fun ⟨w, hw⟩ ↦ ⟨(eP j).symm w, by rw [hHW, LinearEquiv.apply_symm_apply, hw,
        LinearEquiv.symm_apply_apply]⟩⟩
  rw [hker, hint, φ.injective.eq_iff]

end MatrixEuclidean

end MatrixRCZF

section Constructions

variable {𝕜 ι T : Type*} {P Q : ι → Type*}

section StackedDefs

variable [Semiring 𝕜] [∀ k, Fintype (Q k)]

/-- Vertically concatenated reduced channel matrix `V : Matrix (Σ k, P k) T 𝕜` stacking
`V_k = B_k * H_k` across all users `k`. -/
def stackedReducedChannel (H : ∀ k, Matrix (Q k) T 𝕜) (B : ∀ k, Matrix (P k) (Q k) 𝕜) :
    Matrix (Σ k, P k) T 𝕜 :=
  Matrix.of fun kp t ↦ reducedChannelMatrix H B kp.1 kp.2 t

/-- Definitional characterization of `Papers.arxiv_2202_00340.stackedReducedChannel`. -/
theorem stackedReducedChannel_def (H : ∀ k, Matrix (Q k) T 𝕜)
    (B : ∀ k, Matrix (P k) (Q k) 𝕜) :
    stackedReducedChannel H B = Matrix.of fun kp t ↦ reducedChannelMatrix H B kp.1 kp.2 t :=
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2202_00340.stackedReducedChannel`. -/
@[simp, grind =]
theorem stackedReducedChannel_apply (H : ∀ k, Matrix (Q k) T 𝕜)
    (B : ∀ k, Matrix (P k) (Q k) 𝕜) (k : ι) (p : P k) (t : T) :
    stackedReducedChannel H B ⟨k, p⟩ t = reducedChannelMatrix H B k p t := rfl

end StackedDefs

/-- Block product formula for `stackedReducedChannel H B * commonPrecodingMatrix W`. -/
theorem stackedReducedChannel_mul_commonPrecodingMatrix_apply [CommSemiring 𝕜] [Fintype T]
    [∀ k, Fintype (Q k)]
    (H : ∀ k, Matrix (Q k) T 𝕜) (B : ∀ k, Matrix (P k) (Q k) 𝕜) (W : ∀ k, Matrix T (P k) 𝕜)
    (k j : ι) (p₁ : P k) (p₂ : P j) :
    (stackedReducedChannel H B * commonPrecodingMatrix W) ⟨k, p₁⟩ ⟨j, p₂⟩ =
      (reducedChannelMatrix H B k * W j) p₁ p₂ := by
  simp only [Matrix.mul_apply, stackedReducedChannel_apply, commonPrecodingMatrix_apply]

section StackedPinv

variable [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] [StarOrderedRing 𝕜]
  [Fintype ι] [Fintype T] [∀ k, Fintype (P k)] [∀ k, Fintype (Q k)]

/-- Precoding family `W_k : Matrix T (P_k) 𝕜` extracted from column block `k` of the Moore–Penrose
pseudoinverse `(stackedReducedChannel H B).pinv`. -/
noncomputable def pinvPrecoding (H : ∀ k, Matrix (Q k) T 𝕜) (B : ∀ k, Matrix (P k) (Q k) 𝕜)
    (k : ι) : Matrix T (P k) 𝕜 :=
  Matrix.of fun t p ↦ (stackedReducedChannel H B).pinv t ⟨k, p⟩

/-- Definitional characterization of `Papers.arxiv_2202_00340.pinvPrecoding`. -/
theorem pinvPrecoding_def (H : ∀ k, Matrix (Q k) T 𝕜) (B : ∀ k, Matrix (P k) (Q k) 𝕜) (k : ι) :
    pinvPrecoding H B k = Matrix.of fun t p ↦ (stackedReducedChannel H B).pinv t ⟨k, p⟩ := rfl

/-- Entrywise evaluation of `Papers.arxiv_2202_00340.pinvPrecoding`. -/
@[simp, grind =]
theorem pinvPrecoding_apply (H : ∀ k, Matrix (Q k) T 𝕜) (B : ∀ k, Matrix (P k) (Q k) 𝕜)
    (k : ι) (t : T) (p : P k) :
    pinvPrecoding H B k t p = (stackedReducedChannel H B).pinv t ⟨k, p⟩ := rfl

/-- The common precoding matrix of `pinvPrecoding H B` equals `(stackedReducedChannel H B).pinv`. -/
theorem commonPrecodingMatrix_pinvPrecoding (H : ∀ k, Matrix (Q k) T 𝕜)
    (B : ∀ k, Matrix (P k) (Q k) 𝕜) :
    commonPrecodingMatrix (pinvPrecoding H B) = (stackedReducedChannel H B).pinv := by
  ext t ⟨k, p⟩; rfl

/-- When the stacked reduced channel `V = stackedReducedChannel H B` has full row rank,
`V * V.pinv = 1`. -/
theorem stackedReducedChannel_mul_pinv_eq_one [DecidableEq ι] [∀ k, DecidableEq (P k)]
    {H : ∀ k, Matrix (Q k) T 𝕜} {B : ∀ k, Matrix (P k) (Q k) 𝕜}
    (hrank : (stackedReducedChannel H B).rank = Fintype.card (Σ k, P k)) :
    stackedReducedChannel H B * (stackedReducedChannel H B).pinv = 1 := by
  have hunit : IsUnit (stackedReducedChannel H B * (stackedReducedChannel H B)ᴴ) :=
    ((stackedReducedChannel H B).isUnit_self_mul_conjTranspose_iff_rank_eq_card).mpr hrank
  have hinj : Function.Injective (stackedReducedChannel H B).vecMul :=
    ((stackedReducedChannel H B).isUnit_self_mul_conjTranspose_iff_vecMul_injective).mp hunit
  rw [(stackedReducedChannel H B).pinv_eq_of_vecMul_injective hinj, ← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)

/-- Diagonal zero-forcing identity `B_k * H_k * pinvPrecoding H B k = 1` when the stacked reduced
channel has full row rank. -/
theorem reducedChannelMatrix_pinvPrecoding_self [∀ k, DecidableEq (P k)]
    {H : ∀ k, Matrix (Q k) T 𝕜} {B : ∀ k, Matrix (P k) (Q k) 𝕜}
    (hrank : (stackedReducedChannel H B).rank = Fintype.card (Σ k, P k)) (k : ι) :
    B k * H k * pinvPrecoding H B k = 1 := by
  classical
  ext p₁ p₂
  have h1 := congrFun (congrFun (stackedReducedChannel_mul_pinv_eq_one hrank) ⟨k, p₁⟩) ⟨k, p₂⟩
  rw [← commonPrecodingMatrix_pinvPrecoding,
    stackedReducedChannel_mul_commonPrecodingMatrix_apply] at h1
  simpa [reducedChannelMatrix_def, Matrix.one_apply] using h1

/-- Off-diagonal zero-forcing identity `B_k * H_k * pinvPrecoding H B j = 0` for `j ≠ k` when the
stacked reduced channel has full row rank. -/
theorem reducedChannelMatrix_pinvPrecoding_ne
    {H : ∀ k, Matrix (Q k) T 𝕜} {B : ∀ k, Matrix (P k) (Q k) 𝕜}
    (hrank : (stackedReducedChannel H B).rank = Fintype.card (Σ k, P k))
    {k j : ι} (hjk : j ≠ k) :
    B k * H k * pinvPrecoding H B j = 0 := by
  classical
  ext p₁ p₂
  have h1 := congrFun (congrFun (stackedReducedChannel_mul_pinv_eq_one hrank) ⟨k, p₁⟩) ⟨j, p₂⟩
  rw [← commonPrecodingMatrix_pinvPrecoding,
    stackedReducedChannel_mul_commonPrecodingMatrix_apply] at h1
  have hne : (⟨k, p₁⟩ : Σ i, P i) ≠ ⟨j, p₂⟩ := fun h ↦ hjk (congrArg Sigma.fst h).symm
  simpa [reducedChannelMatrix_def, Matrix.one_apply, hne] using h1

/-- Stacked pseudoinverse precoding `pinvPrecoding H B` satisfies `IsRCZFMatrixWith H _ B`
whenever `stackedReducedChannel H B` has full row rank. -/
theorem isRCZFMatrixWith_pinvPrecoding
    {H : ∀ k, Matrix (Q k) T 𝕜} {B : ∀ k, Matrix (P k) (Q k) 𝕜}
    (hrank : (stackedReducedChannel H B).rank = Fintype.card (Σ k, P k)) :
    IsRCZFMatrixWith H (pinvPrecoding H B) B := by
  classical
  refine ⟨fun k j hjk ↦ reducedChannelMatrix_pinvPrecoding_ne hrank hjk, fun k ↦ ⟨?_, ?_⟩⟩
  · rw [reducedChannelMatrix_def, reducedChannelMatrix_pinvPrecoding_self hrank k, Matrix.rank_one]
  · refine le_antisymm (pinvPrecoding H B k).rank_le_card_width ?_
    calc Fintype.card (P k) = (1 : Matrix (P k) (P k) 𝕜).rank := Matrix.rank_one.symm
      _ = ((B k * H k) * pinvPrecoding H B k).rank := by
        rw [reducedChannelMatrix_pinvPrecoding_self hrank k]
      _ ≤ (pinvPrecoding H B k).rank := Matrix.rank_mul_le_right _ _

/-- Stacked pseudoinverse precoding `pinvPrecoding H B` cancels interference with detector `B`
whenever `stackedReducedChannel H B` has full row rank. -/
theorem cancelsInterferenceMatrix_pinvPrecoding [∀ k, DecidableEq (P k)]
    {H : ∀ k, Matrix (Q k) T 𝕜} {B : ∀ k, Matrix (P k) (Q k) 𝕜}
    (hrank : (stackedReducedChannel H B).rank = Fintype.card (Σ k, P k)) :
    CancelsInterferenceMatrix H (pinvPrecoding H B) B :=
  fun k ↦ ⟨reducedChannelMatrix_pinvPrecoding_self hrank k,
    fun _ hjk ↦ reducedChannelMatrix_pinvPrecoding_ne hrank hjk⟩

end StackedPinv

section EZF

variable [RCLike 𝕜] [Fintype T] [DecidableEq T] [∀ k, Fintype (P k)] [∀ k, Fintype (Q k)]

/-- Orthonormal basis of `EuclideanSpace 𝕜 (Q k)` extending the nonzero left singular vectors
of `(H k).toEuclideanLin`. -/
noncomputable def ezfLeftSingularBasis (H : ∀ k, Matrix (Q k) T 𝕜) (k : ι) :
    OrthonormalBasis (Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 (Q k)))) 𝕜
      (EuclideanSpace 𝕜 (Q k)) :=
  Classical.choose (H k).toEuclideanLin.exists_orthonormalBasis_apply_eq_leftSingularVector

/-- Compatibility of `ezfLeftSingularBasis` with `LinearMap.leftSingularVector` at nonzero
singular values. -/
theorem ezfLeftSingularBasis_spec (H : ∀ k, Matrix (Q k) T 𝕜) (k : ι)
    (i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 T)))
    (j : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 (Q k))))
    (hij : (i : ℕ) = j) (hσ : (H k).toEuclideanLin.singularValues i ≠ 0) :
    ezfLeftSingularBasis H k j = (H k).toEuclideanLin.leftSingularVector i :=
  Classical.choose_spec (H k).toEuclideanLin.exists_orthonormalBasis_apply_eq_leftSingularVector
    i j hij hσ

/-- Eigen Zero-Forcing (EZF) channel-reducing matrix `B_k = I' S_k⁻¹ U_k⁻¹` constructed from the
top `p_k` left singular vectors and singular values of `(H_k).toEuclideanLin`. -/
noncomputable def ezfReductionMatrix (H : ∀ k, Matrix (Q k) T 𝕜) (k : ι) : Matrix (P k) (Q k) 𝕜 :=
  Matrix.of fun r q ↦
    let n := (Fintype.equivFin (P k) r).val
    if hq : n < Module.finrank 𝕜 (EuclideanSpace 𝕜 (Q k)) then
      (((H k).toEuclideanLin.singularValues n : ℝ) : 𝕜)⁻¹ *
        star (ezfLeftSingularBasis H k ⟨n, hq⟩ q)
    else 0

/-- Definitional characterization of `Papers.arxiv_2202_00340.ezfReductionMatrix`. -/
theorem ezfReductionMatrix_def (H : ∀ k, Matrix (Q k) T 𝕜) (k : ι) :
    ezfReductionMatrix H k =
      Matrix.of fun r q ↦
        let n := (Fintype.equivFin (P k) r).val
        if hq : n < Module.finrank 𝕜 (EuclideanSpace 𝕜 (Q k)) then
          (((H k).toEuclideanLin.singularValues n : ℝ) : 𝕜)⁻¹ *
            star (ezfLeftSingularBasis H k ⟨n, hq⟩ q)
        else 0 := rfl

/-- Under full-rank channels and `p_k ≤ q_k`, the EZF reduced channel `V_k = B_k * H_k` has rows
given by the conjugate-transposed top `p_k` right singular vectors of `(H_k).toEuclideanLin`. -/
theorem reducedChannelMatrix_ezfReductionMatrix_apply
    {H : ∀ k, Matrix (Q k) T 𝕜} (hH : IsFullRankChannelMatrix H)
    (hPQ : ∀ k, Fintype.card (P k) ≤ Fintype.card (Q k)) (k : ι) (r : P k) (t : T) :
    reducedChannelMatrix H (ezfReductionMatrix H) k r t =
      star ((H k).toEuclideanLin.rightSingularBasis
        ⟨(Fintype.equivFin (P k) r).val,
          by
            rw [finrank_euclideanSpace]
            have hQT : Fintype.card (Q k) ≤ Fintype.card T :=
              (hH k) ▸ (H k).rank_le_card_width
            exact (Fintype.equivFin (P k) r).isLt.trans_le ((hPQ k).trans hQT)⟩ t) := by
  let A := (H k).toEuclideanLin
  let n : ℕ := (Fintype.equivFin (P k) r).val
  have hnP : n < Fintype.card (P k) := (Fintype.equivFin (P k) r).isLt
  have hnQ : n < Module.finrank 𝕜 (EuclideanSpace 𝕜 (Q k)) := by
    rw [finrank_euclideanSpace]; exact hnP.trans_le (hPQ k)
  have hQT : Fintype.card (Q k) ≤ Fintype.card T := (hH k) ▸ (H k).rank_le_card_width
  have hnT : n < Module.finrank 𝕜 (EuclideanSpace 𝕜 T) := by
    rw [finrank_euclideanSpace]; exact hnP.trans_le ((hPQ k).trans hQT)
  have hfinA : Module.finrank 𝕜 (LinearMap.range A) = Fintype.card (Q k) := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hH k]
  have hσ : A.singularValues n ≠ 0 := by
    intro h0
    have hle := A.singularValues_eq_zero_iff_le_finrank_range.mp h0
    rw [hfinA] at hle
    have hltQ : n < Fintype.card (Q k) := hnP.trans_le (hPQ k)
    omega
  have hmul : reducedChannelMatrix H (ezfReductionMatrix H) k r t =
      ((A.singularValues n : ℝ) : 𝕜)⁻¹ *
        ∑ q : Q k, star (ezfLeftSingularBasis H k ⟨n, hnQ⟩ q) * H k q t := by
    rw [reducedChannelMatrix_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp only [ezfReductionMatrix, Matrix.of_apply]
    split_ifs with hq
    · rw [mul_assoc]
    · exact absurd hnQ hq
  have hsingle : ∀ q : Q k, H k q t = (A (EuclideanSpace.single t 1)) q := fun q ↦ by
    simp only [A, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single,
      PiLp.ofLp_single, Matrix.mulVec_single_one]; rfl
  have hinner : ∑ q : Q k, star (ezfLeftSingularBasis H k ⟨n, hnQ⟩ q) * H k q t =
      inner 𝕜 (ezfLeftSingularBasis H k ⟨n, hnQ⟩) (A (EuclideanSpace.single t 1)) := by
    simp only [hsingle, PiLp.inner_apply, RCLike.inner_apply', RCLike.star_def]
  rw [hmul, hinner, ezfLeftSingularBasis_spec H k ⟨n, hnT⟩ ⟨n, hnQ⟩ rfl hσ,
    ← LinearMap.adjoint_inner_left, A.adjoint_leftSingularVector ⟨n, hnT⟩,
    inner_smul_left, RCLike.conj_ofReal, ← mul_assoc,
    inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr hσ), one_mul]
  simp only [PiLp.inner_apply, EuclideanSpace.single, PiLp.ofLp_single, RCLike.inner_apply',
    RCLike.star_def]
  rw [Finset.sum_eq_single t]
  · simp [A, n]
  · intro t' _ ht'; simp [ht']
  · intro ht; exact absurd (Finset.mem_univ t) ht

/-- The EZF reduced channel `V_k = B_k * H_k` has orthonormal rows (`V_k * V_kᴴ = 1`) whenever
`H` has full rank and `p_k ≤ q_k`. -/
theorem reducedChannelMatrix_ezfReductionMatrix_mul_conjTranspose [∀ k, DecidableEq (P k)]
    {H : ∀ k, Matrix (Q k) T 𝕜} (hH : IsFullRankChannelMatrix H)
    (hPQ : ∀ k, Fintype.card (P k) ≤ Fintype.card (Q k)) (k : ι) :
    reducedChannelMatrix H (ezfReductionMatrix (P := P) H) k *
      (reducedChannelMatrix H (ezfReductionMatrix (P := P) H) k)ᴴ = 1 := by
  let A := (H k).toEuclideanLin
  have hQT : Fintype.card (Q k) ≤ Fintype.card T := (hH k) ▸ (H k).rank_le_card_width
  have hlt : ∀ r : P k, (Fintype.equivFin (P k) r).val < Module.finrank 𝕜 (EuclideanSpace 𝕜 T) :=
    fun r ↦ by
      rw [finrank_euclideanSpace]
      exact (Fintype.equivFin (P k) r).isLt.trans_le ((hPQ k).trans hQT)
  ext r₁ r₂
  rw [Matrix.mul_apply]
  have hsum : ∑ t : T, reducedChannelMatrix H (ezfReductionMatrix (P := P) H) k r₁ t *
      (reducedChannelMatrix H (ezfReductionMatrix (P := P) H) k)ᴴ t r₂ =
      inner 𝕜 (A.rightSingularBasis ⟨(Fintype.equivFin (P k) r₁).val, hlt r₁⟩)
        (A.rightSingularBasis ⟨(Fintype.equivFin (P k) r₂).val, hlt r₂⟩) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply', ← RCLike.star_def, A]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Matrix.conjTranspose_apply, reducedChannelMatrix_ezfReductionMatrix_apply hH hPQ k r₁ t,
      reducedChannelMatrix_ezfReductionMatrix_apply hH hPQ k r₂ t, star_star]
  rw [hsum, orthonormal_iff_ite.mp A.rightSingularBasis.orthonormal]
  simp only [Fin.mk.injEq, Fin.val_eq_val, EmbeddingLike.apply_eq_iff_eq, Matrix.one_apply]

/-- The EZF reduced channel `V_k = B_k * H_k` has rank `p_k` whenever `H` has full rank and
`p_k ≤ q_k`. -/
theorem rank_reducedChannelMatrix_ezfReductionMatrix
    {H : ∀ k, Matrix (Q k) T 𝕜} (hH : IsFullRankChannelMatrix H)
    (hPQ : ∀ k, Fintype.card (P k) ≤ Fintype.card (Q k)) (k : ι) :
    (reducedChannelMatrix H (ezfReductionMatrix (P := P) H) k).rank = Fintype.card (P k) := by
  classical
  refine le_antisymm
    (reducedChannelMatrix H (ezfReductionMatrix (P := P) H) k).rank_le_card_height ?_
  calc Fintype.card (P k) = (1 : Matrix (P k) (P k) 𝕜).rank := Matrix.rank_one.symm
    _ = (reducedChannelMatrix H (ezfReductionMatrix (P := P) H) k *
          (reducedChannelMatrix H (ezfReductionMatrix (P := P) H) k)ᴴ).rank := by
        rw [reducedChannelMatrix_ezfReductionMatrix_mul_conjTranspose hH hPQ k]
    _ ≤ (reducedChannelMatrix H (ezfReductionMatrix (P := P) H) k).rank :=
        Matrix.rank_mul_le_left _ _

/-- The EZF channel-reducing matrix `ezfReductionMatrix H k` has rank `p_k` whenever `H` has
full rank and `p_k ≤ q_k`. -/
theorem rank_ezfReductionMatrix
    {H : ∀ k, Matrix (Q k) T 𝕜} (hH : IsFullRankChannelMatrix H)
    (hPQ : ∀ k, Fintype.card (P k) ≤ Fintype.card (Q k)) (k : ι) :
    (ezfReductionMatrix (P := P) H k).rank = Fintype.card (P k) := by
  refine le_antisymm (ezfReductionMatrix (P := P) H k).rank_le_card_height ?_
  calc Fintype.card (P k) = (reducedChannelMatrix H (ezfReductionMatrix (P := P) H) k).rank :=
        (rank_reducedChannelMatrix_ezfReductionMatrix hH hPQ k).symm
    _ ≤ (ezfReductionMatrix (P := P) H k).rank := Matrix.rank_mul_le_left _ _

end EZF

end Constructions

section Witnesses

private lemma rank_eq_card_of_mul_eq_one {K m n : Type*} [Field K] [Fintype m] [DecidableEq m]
    [Fintype n] (A : Matrix m n K) (R : Matrix n m K) (h : A * R = 1) :
    A.rank = Fintype.card m := by
  refine le_antisymm A.rank_le_card_height ?_
  calc Fintype.card m = (1 : Matrix m m K).rank := Matrix.rank_one.symm
    _ = (A * R).rank := by rw [h]
    _ ≤ A.rank := Matrix.rank_mul_le_left A R

private noncomputable def twoUserH : Fin 2 → Matrix (Fin 2) (Fin 4) ℂ := fun k ↦
  if k = 0 then Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 2 then Complex.I
    else if i = 1 ∧ j = 1 then 1 else if i = 1 ∧ j = 3 then 1 else 0
  else Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1 else if i = 0 ∧ j = 2 then 1
    else if i = 1 ∧ j = 0 then 1 else if i = 1 ∧ j = 3 then Complex.I else 0

private def twoUserB : Fin 2 → Matrix (Fin 1) (Fin 2) ℂ :=
  fun _ ↦ Matrix.of fun _ j ↦ if j = 0 then 1 else 0

private noncomputable def twoUserPinvM : Matrix (Fin 4) (Σ _ : Fin 2, Fin 1) ℂ :=
  (1 / 3 : ℂ) • Matrix.of fun t kp ↦
    if kp.1 = 0 then
      if t = 0 then 2 else if t = 1 then Complex.I else if t = 2 then -Complex.I else 0
    else
      if t = 0 then -Complex.I else if t = 1 then 2 else if t = 2 then 1 else 0

private lemma twoUserH_isFullRank : IsFullRankChannelMatrix twoUserH := by
  intro k; fin_cases k
  · refine rank_eq_card_of_mul_eq_one (twoUserH 0)
      (Matrix.of fun i j ↦ if i.val = j.val then 1 else 0) ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [twoUserH, Matrix.mul_apply, Fin.sum_univ_four]
  · refine rank_eq_card_of_mul_eq_one (twoUserH 1)
      (Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then 1 else 0) ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [twoUserH, Matrix.mul_apply]

private lemma twoUserStacked_pinv_eq :
    (stackedReducedChannel twoUserH twoUserB).pinv = twoUserPinvM := by
  let V := stackedReducedChannel twoUserH twoUserB
  have hVM : V * twoUserPinvM = 1 := by
    ext ⟨k₁, p₁⟩ ⟨k₂, p₂⟩
    fin_cases k₁ <;> fin_cases p₁ <;> fin_cases k₂ <;> fin_cases p₂
    all_goals
      simp only [V, twoUserPinvM, twoUserH, twoUserB, stackedReducedChannel_apply,
        reducedChannelMatrix_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
        Matrix.one_apply, Fin.sum_univ_four, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
        Fin.isValue, Fin.reduceEq, Sigma.mk.injEq, zero_ne_one, one_ne_zero, and_true,
        false_and, true_and, heq_eq_eq, ite_true, ite_false, smul_eq_mul, one_mul, zero_mul,
        add_zero]
    all_goals first | (ring_nf; simp only [Complex.I_sq]; norm_num) | ring_nf
  have hMV_herm : (twoUserPinvM * V).IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    all_goals
      simp only [V, twoUserPinvM, twoUserH, twoUserB, stackedReducedChannel_apply,
        reducedChannelMatrix_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
        Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_one, Fin.reduceFinMk, Fin.reduceEq,
        and_true, and_false, ite_true, ite_false, smul_eq_mul, mul_one, one_mul, zero_mul,
        add_zero, RCLike.star_def, map_add, map_mul, map_neg, map_div₀, map_one, map_zero,
        map_ofNat, Complex.conj_I]
    all_goals first | (ring_nf; simp only [Complex.I_sq]; norm_num) | ring_nf
  refine (Matrix.IsMoorePenroseInverse.eq_pinv ⟨?_, ?_, ?_, hMV_herm⟩).symm
  · rw [hVM, Matrix.one_mul]
  · rw [Matrix.mul_assoc, hVM, Matrix.mul_one]
  · rw [hVM]; exact Matrix.isHermitian_one

private lemma finrank_range_mulVecLin_pos_of_entry {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (i : Fin m) (j : Fin n) (hij : M i j ≠ 0) :
    0 < Module.finrank ℂ (LinearMap.range M.mulVecLin) := by
  by_contra! h0
  have hbot := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp h0)
  have hmem : M *ᵥ Pi.single j 1 ∈ LinearMap.range M.mulVecLin := ⟨Pi.single j 1, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  exact hij (by simpa [Matrix.mulVec_single_one] using congrFun hmem i)

/-- Concrete 2-user complex RCZF system (`t = 4, q_k = 2, p_k = 1`) constructed via stacked
pseudoinverse precoding `W = pinvPrecoding H B`, exhibiting non-zero cross-user channel products
`H_0 W_1 ≠ 0` and `H_1 W_0 ≠ 0`, maximal reduced channels, equal ranks `rk B_k = rk W_k`, and a
unique interference-canceling detector family `G`. -/
theorem exists_twoUserComplexRCZF_unique_detector :
    ∃ (H : Fin 2 → Matrix (Fin 2) (Fin 4) ℂ) (B : Fin 2 → Matrix (Fin 1) (Fin 2) ℂ),
      let W := pinvPrecoding H B
      IsFullRankChannelMatrix H ∧ (∀ k, B k * H k * W k = 1) ∧
        H 0 * W 1 ≠ 0 ∧ H 1 * W 0 ≠ 0 ∧ IsRCZFMatrixWith H W B ∧
        IsMaximalReducedChannelMatrix H W B ∧ (∀ k, (B k).rank = (W k).rank) ∧
        (∃! G : Fin 2 → Matrix (Fin 1) (Fin 2) ℂ, CancelsInterferenceMatrix H W G) := by
  let V := stackedReducedChannel twoUserH twoUserB
  let W := pinvPrecoding twoUserH twoUserB
  have hV_rank : V.rank = Fintype.card (Σ _ : Fin 2, Fin 1) := by
    refine rank_eq_card_of_mul_eq_one V (Matrix.of fun t kp ↦ if t.val = kp.1.val then 1 else 0) ?_
    ext ⟨k₁, p₁⟩ ⟨k₂, p₂⟩
    fin_cases k₁ <;> fin_cases p₁ <;> fin_cases k₂ <;> fin_cases p₂ <;>
      simp [V, twoUserH, twoUserB, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
  have hRCZF : IsRCZFMatrixWith twoUserH W twoUserB := isRCZFMatrixWith_pinvPrecoding hV_rank
  have hH0W1_10 : (twoUserH 0 * W 1) 1 0 ≠ 0 := by
    simp [W, pinvPrecoding_apply, twoUserStacked_pinv_eq, twoUserPinvM, twoUserH,
      Matrix.mul_apply, Fin.sum_univ_four]
  have hH1W0_10 : (twoUserH 1 * W 0) 1 0 ≠ 0 := by
    simp [W, pinvPrecoding_apply, twoUserStacked_pinv_eq, twoUserPinvM, twoUserH,
      Matrix.mul_apply, Fin.sum_univ_four]
  have hBrank : ∀ k, (twoUserB k).rank = 1 := fun k ↦
    rank_eq_card_of_mul_eq_one (twoUserB k) (twoUserH k * W k)
      (by rw [← Matrix.mul_assoc, reducedChannelMatrix_pinvPrecoding_self hV_rank k])
  have hmax : IsMaximalReducedChannelMatrix twoUserH W twoUserB := by
    intro k
    have hle : interferenceSubspace (fun k ↦ (twoUserH k).mulVecLin)
        (fun k ↦ (W k).mulVecLin) k ≤ LinearMap.ker (twoUserB k).mulVecLin := by
      rw [interferenceSubspace_le_ker_iff]
      intro j hjk
      refine LinearMap.ext fun x ↦ ?_
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearMap.zero_apply]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        reducedChannelMatrix_pinvPrecoding_ne hV_rank hjk, Matrix.zero_mulVec]
    have hker_dim : Module.finrank ℂ (LinearMap.ker (twoUserB k).mulVecLin) = 1 := by
      have hsum := (twoUserB k).mulVecLin.finrank_range_add_finrank_ker
      rw [← Matrix.rank, hBrank k, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hsum
      omega
    have hsub_ge : 1 ≤ Module.finrank ℂ
        (interferenceSubspace (fun k ↦ (twoUserH k).mulVecLin) (fun k ↦ (W k).mulVecLin) k) := by
      fin_cases k
      · exact (Nat.succ_le_of_lt (by rw [← Matrix.mulVecLin_mul]; exact
          finrank_range_mulVecLin_pos_of_entry (twoUserH 0 * W 1) 1 0 hH0W1_10)).trans
          (Submodule.finrank_mono (range_comp_le_interferenceSubspace
            (fun k ↦ (twoUserH k).mulVecLin) (fun k ↦ (W k).mulVecLin) (j := 1) (k := 0)
            (by decide)))
      · exact (Nat.succ_le_of_lt (by rw [← Matrix.mulVecLin_mul]; exact
          finrank_range_mulVecLin_pos_of_entry (twoUserH 1 * W 0) 1 0 hH1W0_10)).trans
          (Submodule.finrank_mono (range_comp_le_interferenceSubspace
            (fun k ↦ (twoUserH k).mulVecLin) (fun k ↦ (W k).mulVecLin) (j := 0) (k := 1)
            (by decide)))
    exact (Submodule.eq_of_le_of_finrank_eq hle
      (by have := Submodule.finrank_mono hle; omega)).symm
  have hrank_eq : ∀ k, (twoUserB k).rank = (W k).rank := fun k ↦ by
    rw [hBrank k, (hRCZF.2 k).2, Fintype.card_fin]
  exact ⟨twoUserH, twoUserB, twoUserH_isFullRank, reducedChannelMatrix_pinvPrecoding_self hV_rank,
    fun h0 ↦ hH0W1_10 (by rw [h0]; rfl), fun h0 ↦ hH1W0_10 (by rw [h0]; rfl),
    hRCZF, hmax, hrank_eq, unique_cancelsInterferenceMatrix_of_rank_eq hRCZF hmax hrank_eq⟩

private lemma eq_fin1_of_zero {K : Type*} (M N : Matrix (Fin 1) (Fin 1) K) (h : M 0 0 = N 0 0) :
    M = N := by
  ext i j; fin_cases i; fin_cases j; exact h

private lemma cancels_fin2_fin3 (H : Fin 2 → Matrix (Fin 3) (Fin 4) ℂ)
    (W : Fin 2 → Matrix (Fin 4) (Fin 1) ℂ) (G : Fin 2 → Matrix (Fin 1) (Fin 3) ℂ)
    (h00 : (G 0 * H 0 * W 0) 0 0 = 1) (h11 : (G 1 * H 1 * W 1) 0 0 = 1)
    (h01 : (G 0 * H 0 * W 1) 0 0 = 0) (h10 : (G 1 * H 1 * W 0) 0 0 = 0) :
    CancelsInterferenceMatrix H W G := by
  intro k; refine ⟨?_, fun j hjk ↦ ?_⟩
  · fin_cases k <;> first | exact eq_fin1_of_zero _ _ h00 | exact eq_fin1_of_zero _ _ h11
  · fin_cases k <;> fin_cases j <;>
      first | exact absurd rfl hjk | exact eq_fin1_of_zero _ _ h01 | exact eq_fin1_of_zero _ _ h10

/-- Sharpness witness (`t = 4, q_k = 3, p_k = 1`): when `(B_k).rank = (W_k).rank` holds for a
non-maximal RCZF witness (`¬ IsMaximalReducedChannelMatrix H W B`), interference-canceling
detectors exist (`G₁`, `G₂`) but are not unique (`G₁ ≠ G₂`). -/
theorem exists_nonMaximal_rczf_finrank_eq_not_unique :
    ∃ (H : Fin 2 → Matrix (Fin 3) (Fin 4) ℂ) (W : Fin 2 → Matrix (Fin 4) (Fin 1) ℂ)
      (B : Fin 2 → Matrix (Fin 1) (Fin 3) ℂ),
      IsFullRankChannelMatrix H ∧ IsRCZFMatrixWith H W B ∧ (∀ k, (B k).rank = (W k).rank) ∧
        ¬ IsMaximalReducedChannelMatrix H W B ∧
        ∃ G₁ G₂ : Fin 2 → Matrix (Fin 1) (Fin 3) ℂ,
          CancelsInterferenceMatrix H W G₁ ∧ CancelsInterferenceMatrix H W G₂ ∧ G₁ ≠ G₂ := by
  let H : Fin 2 → Matrix (Fin 3) (Fin 4) ℂ := fun k ↦
    if k = 0 then Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
    else Matrix.of fun i j ↦ if i.val + 1 = j.val then 1 else 0
  let W : Fin 2 → Matrix (Fin 4) (Fin 1) ℂ := fun k ↦
    if k = 0 then Matrix.of fun i _ ↦ if i = 0 ∨ i = 2 then 1 else 0
    else Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  let B : Fin 2 → Matrix (Fin 1) (Fin 3) ℂ := fun _ ↦ Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let G₂ : Fin 2 → Matrix (Fin 1) (Fin 3) ℂ := fun k ↦
    if k = 0 then Matrix.of fun _ j ↦ if j = 2 then 1 else 0
    else Matrix.of fun _ j ↦ if j = 0 ∨ j = 2 then 1 else 0
  have hG₁ : CancelsInterferenceMatrix H W B := cancels_fin2_fin3 H W B
    (by simp [H, W, B, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three])
    (by simp [H, W, B, Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [H, W, B, Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [H, W, B, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three])
  have hG₂ : CancelsInterferenceMatrix H W G₂ := cancels_fin2_fin3 H W G₂
    (by simp [H, W, G₂, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three])
    (by simp [H, W, G₂, Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [H, W, G₂, Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [H, W, G₂, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three])
  have hRCZF : IsRCZFMatrixWith H W B := isRCZFMatrixWith_of_cancelsInterferenceMatrix hG₁
  have hH_full : IsFullRankChannelMatrix H := by
    intro k; fin_cases k
    · refine rank_eq_card_of_mul_eq_one (H 0)
        (Matrix.of fun i j ↦ if i.val = j.val then 1 else 0) ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp [H, Matrix.mul_apply, Fin.sum_univ_four]
    · refine rank_eq_card_of_mul_eq_one (H 1)
        (Matrix.of fun i j ↦ if j.val + 1 = i.val then 1 else 0) ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp [H, Matrix.mul_apply, Fin.sum_univ_four]
  have hBrank : ∀ k, (B k).rank = (W k).rank := fun k ↦ by
    rw [(hRCZF.2 k).2]
    exact rank_eq_card_of_mul_eq_one (B k) (H k * W k) (by rw [← Matrix.mul_assoc, (hG₁ k).1])
  have hnotmax : ¬ IsMaximalReducedChannelMatrix H W B := by
    intro hmax
    have hdim := hmax.rank_add_finrank_interferenceSubspace 0
    rw [hBrank 0, (hRCZF.2 0).2, Fintype.card_fin, Fintype.card_fin] at hdim
    have hle : interferenceSubspace (fun k ↦ (H k).mulVecLin) (fun k ↦ (W k).mulVecLin) 0 ≤
        LinearMap.range ((H 0).mulVecLin ∘ₗ (W 1).mulVecLin) := by
      rw [interferenceSubspace_le_iff]; intro j hj0
      fin_cases j <;> first | exact absurd rfl hj0 | exact le_rfl
    have hrg := LinearMap.finrank_range_le ((H 0).mulVecLin ∘ₗ (W 1).mulVecLin)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrg
    have hsub := Submodule.finrank_mono hle; omega
  have hne : B ≠ G₂ := fun heq ↦ by
    have h00 := congrFun (congrFun (congrFun heq 0) 0) 0; simp [B, G₂] at h00
  exact ⟨H, W, B, hH_full, hRCZF, hBrank, hnotmax, B, G₂, hG₁, hG₂, hne⟩

/-- Non-RCZF Maximum Ratio Transmission (MRT) counterexample: for full-rank complex channels
`H_k`, setting `W_k = H_kᴴ` fails `IsRCZFMatrix H W` and admits no interference-canceling
detector family `G`. -/
theorem exists_mrt_not_isRCZFMatrix :
    ∃ (H : Fin 2 → Matrix (Fin 2) (Fin 4) ℂ), IsFullRankChannelMatrix H ∧
      let W := fun k ↦ (H k)ᴴ
      ¬ IsRCZFMatrix H W ∧ ¬ ∃ G : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
        CancelsInterferenceMatrix H W G := by
  let H : Fin 2 → Matrix (Fin 2) (Fin 4) ℂ := fun k ↦
    if k = 0 then Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 2 then 1 else 0
    else Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then 2 else if i = 1 ∧ j = 3 then 1 else 0
  have hH_full : IsFullRankChannelMatrix H := by
    intro k; fin_cases k
    · refine rank_eq_card_of_mul_eq_one (H 0)
        (Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 2 ∧ j = 1 then 1 else 0) ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp [H, Matrix.mul_apply]
    · refine rank_eq_card_of_mul_eq_one (H 1)
        (Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 3 ∧ j = 1 then 1 else 0) ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp [H, Matrix.mul_apply]
  have hnoG : ¬ ∃ G : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
      CancelsInterferenceMatrix H (fun k ↦ (H k)ᴴ) G := by
    rintro ⟨G, hG⟩
    have hself : G 0 0 0 + G 0 0 0 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four,
        H, Matrix.conjTranspose_apply] using congrFun (congrFun (hG 0).1 0) 0
    have hne : G 0 0 0 + G 0 0 0 * 2 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four,
        H, Matrix.conjTranspose_apply, map_ofNat] using
        congrFun (congrFun ((hG 0).2 1 (by decide)) 0) 0
    exact three_ne_zero (by linear_combination 3 * hself - 2 * hne : (0 : ℂ) = 3).symm
  exact ⟨H, hH_full, fun hrczf ↦ hnoG
    ((exists_cancelsInterferenceMatrix_iff_isRCZFMatrix H (fun k ↦ (H k)ᴴ)).mpr hrczf), hnoG⟩

end Witnesses

end Papers.arxiv_2202_00340
