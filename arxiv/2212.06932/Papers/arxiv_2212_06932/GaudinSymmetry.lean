module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Klyuev, Sanjay Raman,
   "Multiplication Kernels for the Analytic Langlands Program in Genus Zero", arXiv:2212.06932,
   https://arxiv.org/abs/2212.06932. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2212_06932.GaudinDefs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Algebraic Symmetry of the Conjugated Gaudin Eigenvalue `Ω_r`

This module formalizes the algebraic symmetry proof showing that the conjugated Gaudin expression
`Ω_r = ∑_{s ≠ r} Ω_{rs} / (t_r - t_s)` attached to a symmetric inverse `B` of the Gaiotto matrix
`A` is invariant under exchanging `y` and `z` (and hence invariant under all permutations of
`(x, y, z)`).

The proof decomposes `Ω_r = Ω_r^{(2)} + Ω_r^{(1)}` by degree in the entries of `B`, contracts
degree-two sums via `A * B = 1` into `Ω''_r^{(2)} + Σ_r^{(1)} + E_r` (where `E_r` is a
manifestly symmetric diagonal term), and establishes `y ↔ z` symmetry separately for
`Ω''_r^{(2)}` (via cyclic cancellation of `H_{rmsp}`) and for `Ω_r^{(1)} + Σ_r^{(1)}` (via
`s ↔ p` symmetrization).

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2212_06932

open scoped Matrix

public section

/-! ## Section 1: Definitions of `Ω_{rs}`, `Ω_r`, and Decomposition Pieces -/

/-- The summand `Ω_{rs}` in the conjugated Gaudin expression `Ω_r = ∑_{s ≠ r} Ω_{rs} / (t_r - t_s)`,
combining its degree-two and degree-one parts in the entries of `B`. -/
def omegaRS {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜)
    (B : Matrix (Fin n) (Fin n) 𝕜) (r s : Fin n) : 𝕜 :=
  (∑ m ∈ Finset.univ.erase r, ∑ p ∈ Finset.univ.erase s,
    ((y r - y s) ^ 2 * (z r - z m) * (z p - z s) * (x r - x m) * (x s - x p) /
      ((t r - t m) * (t s - t p))) *
      (B m r * B s p + B m s * B r p + B m p * B s r))
  - (∑ m ∈ Finset.univ.erase r,
      ((x r - x m) * (y r - y s) * (z r - z m) / (t r - t m)) * B r m)
  + (∑ p ∈ Finset.univ.erase s,
      ((x s - x p) * (y r - y s) * (z s - z p) / (t s - t p)) * B s p)

/-- Definitional equation for `omegaRS`. -/
theorem omegaRS_def {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜)
    (B : Matrix (Fin n) (Fin n) 𝕜) (r s : Fin n) :
    omegaRS x y z t B r s =
      (∑ m ∈ Finset.univ.erase r, ∑ p ∈ Finset.univ.erase s,
        ((y r - y s) ^ 2 * (z r - z m) * (z p - z s) * (x r - x m) * (x s - x p) /
          ((t r - t m) * (t s - t p))) *
          (B m r * B s p + B m s * B r p + B m p * B s r))
      - (∑ m ∈ Finset.univ.erase r,
          ((x r - x m) * (y r - y s) * (z r - z m) / (t r - t m)) * B r m)
      + (∑ p ∈ Finset.univ.erase s,
          ((x s - x p) * (y r - y s) * (z s - z p) / (t s - t p)) * B s p) := by rfl

/-- The conjugated Gaudin expression `Ω_r = ∑_{s ≠ r} (t_r - t_s)⁻¹ * Ω_{rs}`. -/
def omegaR {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜)
    (B : Matrix (Fin n) (Fin n) 𝕜) (r : Fin n) : 𝕜 :=
  ∑ s ∈ Finset.univ.erase r, (t r - t s)⁻¹ * omegaRS x y z t B r s

/-- Definitional equation for `omegaR`. -/
theorem omegaR_def {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜)
    (B : Matrix (Fin n) (Fin n) 𝕜) (r : Fin n) :
    omegaR x y z t B r =
      ∑ s ∈ Finset.univ.erase r, (t r - t s)⁻¹ * omegaRS x y z t B r s := by rfl

/-- The degree-two part `Ω_r^{(2)}` of `Ω_r` in the entries of `B`. -/
def omegaR2 {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜)
    (B : Matrix (Fin n) (Fin n) 𝕜) (r : Fin n) : 𝕜 :=
  ∑ s ∈ Finset.univ.erase r, (t r - t s)⁻¹ *
    ∑ m ∈ Finset.univ.erase r, ∑ p ∈ Finset.univ.erase s,
      ((y r - y s) ^ 2 * (z r - z m) * (z p - z s) * (x r - x m) * (x s - x p) /
        ((t r - t m) * (t s - t p))) *
        (B m r * B s p + B m s * B r p + B m p * B s r)

/-- Definitional equation for `omegaR2`. -/
theorem omegaR2_def {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜)
    (B : Matrix (Fin n) (Fin n) 𝕜) (r : Fin n) :
    omegaR2 x y z t B r =
      ∑ s ∈ Finset.univ.erase r, (t r - t s)⁻¹ *
        ∑ m ∈ Finset.univ.erase r, ∑ p ∈ Finset.univ.erase s,
          ((y r - y s) ^ 2 * (z r - z m) * (z p - z s) * (x r - x m) * (x s - x p) /
            ((t r - t m) * (t s - t p))) *
            (B m r * B s p + B m s * B r p + B m p * B s r) := by rfl

/-- The degree-one part `Ω_r^{(1)}` of `Ω_r` in the entries of `B`. -/
def omegaR1 {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜)
    (B : Matrix (Fin n) (Fin n) 𝕜) (r : Fin n) : 𝕜 :=
  ∑ s ∈ Finset.univ.erase r, (t r - t s)⁻¹ *
    (-(∑ m ∈ Finset.univ.erase r,
        ((x r - x m) * (y r - y s) * (z r - z m) / (t r - t m)) * B r m) +
      (∑ p ∈ Finset.univ.erase s,
        ((x s - x p) * (y r - y s) * (z s - z p) / (t s - t p)) * B s p))

/-- Definitional equation for `omegaR1`. -/
theorem omegaR1_def {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜)
    (B : Matrix (Fin n) (Fin n) 𝕜) (r : Fin n) :
    omegaR1 x y z t B r =
      ∑ s ∈ Finset.univ.erase r, (t r - t s)⁻¹ *
        (-(∑ m ∈ Finset.univ.erase r,
            ((x r - x m) * (y r - y s) * (z r - z m) / (t r - t m)) * B r m) +
          (∑ p ∈ Finset.univ.erase s,
            ((x s - x p) * (y r - y s) * (z s - z p) / (t s - t p)) * B s p)) := by rfl

/-- Degree decomposition `Ω_r = Ω_r^{(2)} + Ω_r^{(1)}`. -/
theorem omegaR_eq_add {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜)
    (B : Matrix (Fin n) (Fin n) 𝕜) (r : Fin n) :
    omegaR x y z t B r = omegaR2 x y z t B r + omegaR1 x y z t B r := by
  rw [omegaR_def, omegaR2_def, omegaR1_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [omegaRS_def]; ring

/-- First contracted degree-one term `Σ_r^{(1),1}` produced when rearranging `Ω_r^{(2)}`. -/
def sigmaR1_1 {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜)
    (B : Matrix (Fin n) (Fin n) 𝕜) (r : Fin n) : 𝕜 :=
  ∑ m ∈ Finset.univ.erase r, ∑ s ∈ Finset.univ.erase r,
    ((x r - x m) * (y r - y s) * (z r - z m) / ((t r - t m) * (t r - t s))) * B r m

/-- Definitional equation for `sigmaR1_1`. -/
theorem sigmaR1_1_def {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜)
    (B : Matrix (Fin n) (Fin n) 𝕜) (r : Fin n) :
    sigmaR1_1 x y z t B r =
      ∑ m ∈ Finset.univ.erase r, ∑ s ∈ Finset.univ.erase r,
        ((x r - x m) * (y r - y s) * (z r - z m) / ((t r - t m) * (t r - t s))) * B r m := by
  rfl

/-- Second contracted degree-one term `Σ_r^{(1),2}` produced after symmetrizing `Ω'_r^{(2)}`. -/
def sigmaR1_2 {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜)
    (B : Matrix (Fin n) (Fin n) 𝕜) (r : Fin n) : 𝕜 :=
  -(1 / 2 : 𝕜) * ∑ p ∈ Finset.univ.erase r, ∑ s ∈ Finset.univ.erase r,
    ((x s - x p) * (y r - y s) * (z s - z p) / ((t r - t p) * (t r - t s))) * B s p

/-- Definitional equation for `sigmaR1_2`. -/
theorem sigmaR1_2_def {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜)
    (B : Matrix (Fin n) (Fin n) 𝕜) (r : Fin n) :
    sigmaR1_2 x y z t B r =
      -(1 / 2 : 𝕜) * ∑ p ∈ Finset.univ.erase r, ∑ s ∈ Finset.univ.erase r,
        ((x s - x p) * (y r - y s) * (z s - z p) / ((t r - t p) * (t r - t s))) * B s p := by
  rfl

/-- Combined contracted degree-one contribution `Σ_r^{(1)} = Σ_r^{(1),1} + Σ_r^{(1),2}`. -/
def sigmaR1 {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜)
    (B : Matrix (Fin n) (Fin n) 𝕜) (r : Fin n) : 𝕜 :=
  sigmaR1_1 x y z t B r + sigmaR1_2 x y z t B r

/-- Definitional equation for `sigmaR1`. -/
theorem sigmaR1_def {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜)
    (B : Matrix (Fin n) (Fin n) 𝕜) (r : Fin n) :
    sigmaR1 x y z t B r = sigmaR1_1 x y z t B r + sigmaR1_2 x y z t B r := by rfl

/-- Manifestly `y ↔ z` symmetric diagonal term arising from the `m = s` contraction in `Ω_r^{(2)}`
(and canceling the `p = r` term in `Ω_r^{(1)}`). -/
def omegaDiagSymm {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜)
    (B : Matrix (Fin n) (Fin n) 𝕜) (r : Fin n) : 𝕜 :=
  ∑ s ∈ Finset.univ.erase r,
    ((x r - x s) * (y r - y s) * (z r - z s) / ((t r - t s) * (t r - t s))) * B r s

/-- Definitional equation for `omegaDiagSymm`. -/
theorem omegaDiagSymm_def {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜)
    (B : Matrix (Fin n) (Fin n) 𝕜) (r : Fin n) :
    omegaDiagSymm x y z t B r =
      ∑ s ∈ Finset.univ.erase r,
        ((x r - x s) * (y r - y s) * (z r - z s) / ((t r - t s) * (t r - t s))) * B r s := by
  rfl

/-- `omegaDiagSymm` is manifestly symmetric under swapping `y` and `z`. -/
theorem omegaDiagSymm_symm_yz {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜)
    (B : Matrix (Fin n) (Fin n) 𝕜) (r : Fin n) :
    omegaDiagSymm x y z t B r = omegaDiagSymm x z y t B r := by
  rw [omegaDiagSymm_def, omegaDiagSymm_def]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

/-- Intermediate degree-two sum `Ω'_r^{(2)}` obtained after the first `B`-contraction. -/
def omegaPrimeR2 {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜)
    (B : Matrix (Fin n) (Fin n) 𝕜) (r : Fin n) : 𝕜 :=
  ∑ s ∈ Finset.univ.erase r, ∑ m ∈ Finset.univ.erase r,
    ∑ p ∈ (Finset.univ.erase r).erase s,
      ((y r - y s) * (y r - y p) * (z r - z m) * (z p - z s) * (x r - x m) * (x s - x p) /
        ((t r - t m) * (t s - t p) * (t r - t s))) *
        (B m r * B s p + B m s * B r p + B m p * B s r)

/-- Definitional equation for `omegaPrimeR2`. -/
theorem omegaPrimeR2_def {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜)
    (B : Matrix (Fin n) (Fin n) 𝕜) (r : Fin n) :
    omegaPrimeR2 x y z t B r =
      ∑ s ∈ Finset.univ.erase r, ∑ m ∈ Finset.univ.erase r,
        ∑ p ∈ (Finset.univ.erase r).erase s,
          ((y r - y s) * (y r - y p) * (z r - z m) * (z p - z s) * (x r - x m) * (x s - x p) /
            ((t r - t m) * (t s - t p) * (t r - t s))) *
            (B m r * B s p + B m s * B r p + B m p * B s r) := by rfl

/-- The cross-difference polynomial `H_{rmsp}(u) = (u_r - u_m)(u_s - u_p)`. -/
def polyH {𝕜 : Type*} [Field 𝕜] {n : ℕ} (u : Fin n → 𝕜) (r m s p : Fin n) : 𝕜 :=
  (u r - u m) * (u s - u p)

/-- Definitional equation for `polyH`. -/
theorem polyH_def {𝕜 : Type*} [Field 𝕜] {n : ℕ} (u : Fin n → 𝕜) (r m s p : Fin n) :
    polyH u r m s p = (u r - u m) * (u s - u p) := by rfl

/-- The coefficient `A_{rmsp} = H_{rspm}(y) H_{rmsp}(x) H_{rmsp}(z) /
((t_r - t_m)(t_r - t_s)(t_r - t_p))` in `Ω''_r^{(2)}`. -/
def coeffArmsp {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜) (r m s p : Fin n) : 𝕜 :=
  polyH y r s p m * polyH x r m s p * polyH z r m s p /
    ((t r - t m) * (t r - t s) * (t r - t p))

/-- Definitional equation for `coeffArmsp`. -/
theorem coeffArmsp_def {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜) (r m s p : Fin n) :
    coeffArmsp x y z t r m s p =
      polyH y r s p m * polyH x r m s p * polyH z r m s p /
        ((t r - t m) * (t r - t s) * (t r - t p)) := by rfl

/-- The final rearranged degree-two expression `Ω''_r^{(2)}`. -/
def omegaDoublePrimeR2 {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜)
    (B : Matrix (Fin n) (Fin n) 𝕜) (r : Fin n) : 𝕜 :=
  (1 / 2 : 𝕜) * ∑ m ∈ Finset.univ.erase r, ∑ s ∈ Finset.univ.erase r, ∑ p ∈ Finset.univ.erase r,
    coeffArmsp x y z t r m s p * (B m r * B s p + B m s * B r p + B m p * B s r)

/-- Definitional equation for `omegaDoublePrimeR2`. -/
theorem omegaDoublePrimeR2_def {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜)
    (B : Matrix (Fin n) (Fin n) 𝕜) (r : Fin n) :
    omegaDoublePrimeR2 x y z t B r =
      (1 / 2 : 𝕜) * ∑ m ∈ Finset.univ.erase r, ∑ s ∈ Finset.univ.erase r,
        ∑ p ∈ Finset.univ.erase r,
          coeffArmsp x y z t r m s p *
            (B m r * B s p + B m s * B r p + B m p * B s r) := by rfl

/-- `omegaRS` is manifestly symmetric under swapping `x` and `z`. -/
theorem omegaRS_symm_xz {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜)
    (B : Matrix (Fin n) (Fin n) 𝕜) (r s : Fin n) :
    omegaRS x y z t B r s = omegaRS z y x t B r s := by
  rw [omegaRS_def, omegaRS_def]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
    · exact Finset.sum_congr rfl fun m _ ↦ by ring
  · exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- `omegaR` is manifestly symmetric under swapping `x` and `z`. -/
theorem omegaR_symm_xz {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜)
    (B : Matrix (Fin n) (Fin n) 𝕜) (r : Fin n) :
    omegaR x y z t B r = omegaR z y x t B r := by
  rw [omegaR_def, omegaR_def]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [omegaRS_symm_xz]

end

/-! ## Private Reindexing Helpers -/

private theorem sum_erase_eq_sum_ite {α 𝕜 : Type*} [DecidableEq α] [AddCommMonoid 𝕜]
    (U : Finset α) (f : α → α → 𝕜) :
    ∑ s ∈ U, ∑ p ∈ U.erase s, f s p =
      ∑ s ∈ U, ∑ p ∈ U, if s = p then 0 else f s p := by
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [← Finset.add_sum_erase U (fun p ↦ if s = p then 0 else f s p) hs]
  simp only [↓reduceIte, zero_add]
  exact Finset.sum_congr rfl fun p hp ↦ by simp [(Finset.ne_of_mem_erase hp).symm]

private theorem sum_erase_swap {α 𝕜 : Type*} [DecidableEq α] [AddCommMonoid 𝕜]
    (U : Finset α) (f : α → α → 𝕜) :
    ∑ s ∈ U, ∑ p ∈ U.erase s, f s p = ∑ s ∈ U, ∑ p ∈ U.erase s, f p s := by
  rw [sum_erase_eq_sum_ite, sum_erase_eq_sum_ite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h : s = p <;> simp [h, eq_comm]

private theorem sum_erase_symm {α 𝕜 : Type*} [DecidableEq α] [Field 𝕜]
    (h2 : (2 : 𝕜) ≠ 0) (U : Finset α) (f : α → α → 𝕜) :
    ∑ s ∈ U, ∑ p ∈ U.erase s, f s p =
      (1 / 2 : 𝕜) * ∑ s ∈ U, ∑ p ∈ U.erase s, (f s p + f p s) := by
  have hswap := sum_erase_swap U f
  have hadd : ∑ s ∈ U, ∑ p ∈ U.erase s, (f s p + f p s) =
      (∑ s ∈ U, ∑ p ∈ U.erase s, f s p) + ∑ s ∈ U, ∑ p ∈ U.erase s, f p s := by
    simp_rw [Finset.sum_add_distrib]
  rw [hadd, ← hswap, ← two_mul]
  field_simp

private theorem sum_triple_cyc2 {α 𝕜 : Type*} [AddCommMonoid 𝕜] (U : Finset α)
    (f : α → α → α → 𝕜) :
    ∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U, f m s p = ∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U, f p m s := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private theorem sum_triple_cyc1 {α 𝕜 : Type*} [AddCommMonoid 𝕜] (U : Finset α)
    (f : α → α → α → 𝕜) :
    ∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U, f m s p = ∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U, f s p m :=
  (sum_triple_cyc2 U f).trans (sum_triple_cyc2 U fun m s p ↦ f p m s)

public section

/-! ## Section 2: Gaiotto Contraction Identities and Decomposition of `Ω_r^{(2)}` -/

/-- Entrywise row-contraction form of `gaiottoMatrix x y z t * B = 1`. -/
theorem gaiotto_row_contraction {𝕜 : Type*} [Field 𝕜] {n : ℕ} {x y z t : Fin n → 𝕜}
    {B : Matrix (Fin n) (Fin n) 𝕜} (hB_inv : gaiottoMatrix x y z t * B = 1) (i j : Fin n) :
    ∑ k ∈ Finset.univ.erase i,
      ((x i - x k) * (y i - y k) * (z i - z k) / (t i - t k)) * B k j =
      if i = j then 1 else 0 := by
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) 𝕜 ↦ M i j) hB_inv
  rw [Matrix.mul_apply, Matrix.one_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    gaiottoMatrix_diag, zero_mul, zero_add] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [gaiottoMatrix_apply_of_ne (Finset.ne_of_mem_erase hk).symm]

/-- First quadratic contraction identity along the index `p ≠ s`. -/
theorem gaiotto_quad_contraction_s {𝕜 : Type*} [Field 𝕜] {n : ℕ} {x y z t : Fin n → 𝕜}
    {B : Matrix (Fin n) (Fin n) 𝕜} (hB_symm : B.IsSymm)
    (hB_inv : gaiottoMatrix x y z t * B = 1) (m s r : Fin n) :
    ∑ p ∈ Finset.univ.erase s,
      ((y p - y s) * (z p - z s) * (x s - x p) / (t s - t p)) *
        (B m r * B s p + B m s * B r p + B m p * B s r) =
      B r m + (if s = r then B m s else 0) + (if m = s then B r s else 0) := by
  have hterm (p : Fin n) :
      ((y p - y s) * (z p - z s) * (x s - x p) / (t s - t p)) *
        (B m r * B s p + B m s * B r p + B m p * B s r) =
      B m r * (((x s - x p) * (y s - y p) * (z s - z p) / (t s - t p)) * B p s) +
      B m s * (((x s - x p) * (y s - y p) * (z s - z p) / (t s - t p)) * B p r) +
      B s r * (((x s - x p) * (y s - y p) * (z s - z p) / (t s - t p)) * B p m) := by
    rw [hB_symm.apply p s, hB_symm.apply p r, hB_symm.apply p m]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, gaiotto_row_contraction hB_inv]
  rw [hB_symm.apply m r, hB_symm.apply s r]
  simp only [↓reduceIte, mul_one, mul_ite, mul_zero]
  by_cases hms : m = s
  · subst hms; simp
  · simp [hms, Ne.symm hms]

/-- Second quadratic contraction identity along the index `m ≠ r`. -/
theorem gaiotto_quad_contraction_r {𝕜 : Type*} [Field 𝕜] {n : ℕ} {x y z t : Fin n → 𝕜}
    {B : Matrix (Fin n) (Fin n) 𝕜} (hB_symm : B.IsSymm)
    (hB_inv : gaiottoMatrix x y z t * B = 1) (r s p : Fin n) :
    ∑ m ∈ Finset.univ.erase r,
      ((y r - y m) * (z r - z m) * (x r - x m) / (t r - t m)) *
        (B m r * B s p + B m s * B r p + B m p * B s r) =
      B s p + (if r = s then B r p else 0) + (if r = p then B r s else 0) := by
  have hterm (m : Fin n) :
      ((y r - y m) * (z r - z m) * (x r - x m) / (t r - t m)) *
        (B m r * B s p + B m s * B r p + B m p * B s r) =
      B s p * (((x r - x m) * (y r - y m) * (z r - z m) / (t r - t m)) * B m r) +
      B r p * (((x r - x m) * (y r - y m) * (z r - z m) / (t r - t m)) * B m s) +
      B s r * (((x r - x m) * (y r - y m) * (z r - z m) / (t r - t m)) * B m p) := by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, gaiotto_row_contraction hB_inv]
  rw [hB_symm.apply s r]
  simp only [↓reduceIte, mul_one, mul_ite, mul_zero]

/-- First decomposition of `Ω_r^{(2)}` into `Ω'_r^{(2)} + Σ_r^{(1),1}` plus the symmetric
diagonal term `omegaDiagSymm`. -/
theorem omegaR2_eq_omegaPrimeR2_add_sigmaR1_1_add_diag {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    {x y z t : Fin n → 𝕜} {B : Matrix (Fin n) (Fin n) 𝕜} (hB_symm : B.IsSymm)
    (hB_inv : gaiottoMatrix x y z t * B = 1) (r : Fin n) :
    omegaR2 x y z t B r =
      omegaPrimeR2 x y z t B r + sigmaR1_1 x y z t B r + omegaDiagSymm x y z t B r := by
  rw [omegaR2_def, omegaPrimeR2_def, sigmaR1_1_def, omegaDiagSymm_def]
  have hsplit :
      (∑ s ∈ Finset.univ.erase r, (t r - t s)⁻¹ *
        ∑ m ∈ Finset.univ.erase r, ∑ p ∈ Finset.univ.erase s,
          ((y r - y s) ^ 2 * (z r - z m) * (z p - z s) * (x r - x m) * (x s - x p) /
            ((t r - t m) * (t s - t p))) *
            (B m r * B s p + B m s * B r p + B m p * B s r)) =
      (∑ s ∈ Finset.univ.erase r, ∑ m ∈ Finset.univ.erase r, ∑ p ∈ Finset.univ.erase s,
        ((y r - y s) * (y r - y p) * (z r - z m) * (z p - z s) * (x r - x m) * (x s - x p) /
          ((t r - t m) * (t s - t p) * (t r - t s))) *
          (B m r * B s p + B m s * B r p + B m p * B s r)) +
      (∑ s ∈ Finset.univ.erase r, ∑ m ∈ Finset.univ.erase r, ∑ p ∈ Finset.univ.erase s,
        ((y r - y s) * (z r - z m) * (x r - x m) / ((t r - t m) * (t r - t s))) *
          (((y p - y s) * (z p - z s) * (x s - x p) / (t s - t p)) *
            (B m r * B s p + B m s * B r p + B m p * B s r))) := by
    simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun m _ ↦
      Finset.sum_congr rfl fun p _ ↦ ?_
    have hy : (y r - y s) ^ 2 = (y r - y s) * (y r - y p) + (y r - y s) * (y p - y s) := by ring
    simp only [div_eq_mul_inv, mul_inv]
    rw [hy]
    generalize (t r - t m)⁻¹ = dm, (t s - t p)⁻¹ = dsp, (t r - t s)⁻¹ = ds
    generalize B m r * B s p + B m s * B r p + B m p * B s r = q
    generalize z r - z m = zm, z p - z s = zp, x r - x m = xm, x s - x p = xp
    generalize y r - y s = yrs, y r - y p = yrp, y p - y s = yps
    ring
  rw [hsplit]
  have hT1 :
      (∑ s ∈ Finset.univ.erase r, ∑ m ∈ Finset.univ.erase r, ∑ p ∈ Finset.univ.erase s,
        ((y r - y s) * (y r - y p) * (z r - z m) * (z p - z s) * (x r - x m) * (x s - x p) /
          ((t r - t m) * (t s - t p) * (t r - t s))) *
          (B m r * B s p + B m s * B r p + B m p * B s r)) =
      ∑ s ∈ Finset.univ.erase r, ∑ m ∈ Finset.univ.erase r,
        ∑ p ∈ (Finset.univ.erase r).erase s,
          ((y r - y s) * (y r - y p) * (z r - z m) * (z p - z s) * (x r - x m) * (x s - x p) /
            ((t r - t m) * (t s - t p) * (t r - t s))) *
            (B m r * B s p + B m s * B r p + B m p * B s r) := by
    refine Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    have hr_mem : r ∈ Finset.univ.erase s :=
      Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hs).symm, Finset.mem_univ r⟩
    rw [← Finset.add_sum_erase _ _ hr_mem]
    have hzero :
        ((y r - y s) * (y r - y r) * (z r - z m) * (z r - z s) * (x r - x m) * (x s - x r) /
          ((t r - t m) * (t s - t r) * (t r - t s))) *
          (B m r * B s r + B m s * B r r + B m r * B s r) = 0 := by ring
    rw [hzero, zero_add, Finset.erase_right_comm]
  have hT2 :
      (∑ s ∈ Finset.univ.erase r, ∑ m ∈ Finset.univ.erase r, ∑ p ∈ Finset.univ.erase s,
        ((y r - y s) * (z r - z m) * (x r - x m) / ((t r - t m) * (t r - t s))) *
          (((y p - y s) * (z p - z s) * (x s - x p) / (t s - t p)) *
            (B m r * B s p + B m s * B r p + B m p * B s r))) =
      (∑ m ∈ Finset.univ.erase r, ∑ s ∈ Finset.univ.erase r,
        ((x r - x m) * (y r - y s) * (z r - z m) / ((t r - t m) * (t r - t s))) * B r m) +
      ∑ s ∈ Finset.univ.erase r,
        ((x r - x s) * (y r - y s) * (z r - z s) / ((t r - t s) * (t r - t s))) * B r s := by
    have hcontract :
        (∑ s ∈ Finset.univ.erase r, ∑ m ∈ Finset.univ.erase r, ∑ p ∈ Finset.univ.erase s,
          ((y r - y s) * (z r - z m) * (x r - x m) / ((t r - t m) * (t r - t s))) *
            (((y p - y s) * (z p - z s) * (x s - x p) / (t s - t p)) *
              (B m r * B s p + B m s * B r p + B m p * B s r))) =
        ∑ s ∈ Finset.univ.erase r, ∑ m ∈ Finset.univ.erase r,
          (((x r - x m) * (y r - y s) * (z r - z m) / ((t r - t m) * (t r - t s))) * B r m +
            if m = s then
              ((x r - x s) * (y r - y s) * (z r - z s) / ((t r - t s) * (t r - t s))) * B r s
            else 0) := by
      refine Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Finset.mul_sum, gaiotto_quad_contraction_s hB_symm hB_inv m s r]
      have hsr : s ≠ r := Finset.ne_of_mem_erase hs
      simp only [hsr, ↓reduceIte, add_zero]
      by_cases hms : m = s
      · subst hms; simp only [↓reduceIte]; ring
      · simp only [hms, ↓reduceIte, add_zero]; ring
    rw [hcontract]
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
    · refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.sum_ite_eq' (Finset.univ.erase r) s]
      simp [hs]
  rw [hT1, hT2, add_assoc]

/-- Symmetrizing `s ↔ p` and applying the second `B`-contraction splits `Ω'_r^{(2)}` into
`Ω''_r^{(2)} + Σ_r^{(1),2}`. -/
theorem omegaPrimeR2_eq_omegaDoublePrimeR2_add_sigmaR1_2 {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    {x y z t : Fin n → 𝕜} {B : Matrix (Fin n) (Fin n) 𝕜} (h2 : (2 : 𝕜) ≠ 0)
    (ht : Function.Injective t) (hB_symm : B.IsSymm)
    (hB_inv : gaiottoMatrix x y z t * B = 1) (r : Fin n) :
    omegaPrimeR2 x y z t B r = omegaDoublePrimeR2 x y z t B r + sigmaR1_2 x y z t B r := by
  rw [omegaPrimeR2_def, omegaDoublePrimeR2_def, sigmaR1_2_def]
  let U : Finset (Fin n) := Finset.univ.erase r
  let Q : Fin n → Fin n → Fin n → 𝕜 := fun m s p ↦
    B m r * B s p + B m s * B r p + B m p * B s r
  have hQ_sp (m s p : Fin n) : Q m p s = Q m s p := by
    dsimp only [Q]
    rw [hB_symm.apply p s, hB_symm.apply r s, hB_symm.apply r p]
    ring
  have hsymm :
      (∑ s ∈ U, ∑ m ∈ U, ∑ p ∈ U.erase s,
        ((y r - y s) * (y r - y p) * (z r - z m) * (z p - z s) * (x r - x m) * (x s - x p) /
          ((t r - t m) * (t s - t p) * (t r - t s))) * Q m s p) =
      (1 / 2 : 𝕜) * ∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U,
        ((y r - y s) * (y r - y p) * (z r - z m) * (z p - z s) * (x r - x m) * (x s - x p) /
          ((t r - t m) * (t r - t s) * (t r - t p))) * Q m s p := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [sum_erase_symm h2 U]
    congr 1
    have hinner :
        (∑ s ∈ U, ∑ p ∈ U.erase s,
          (((y r - y s) * (y r - y p) * (z r - z m) * (z p - z s) * (x r - x m) * (x s - x p) /
            ((t r - t m) * (t s - t p) * (t r - t s))) * Q m s p +
          ((y r - y p) * (y r - y s) * (z r - z m) * (z s - z p) * (x r - x m) * (x p - x s) /
            ((t r - t m) * (t p - t s) * (t r - t p))) * Q m p s)) =
        ∑ s ∈ U, ∑ p ∈ U.erase s,
          ((y r - y s) * (y r - y p) * (z r - z m) * (z p - z s) * (x r - x m) * (x s - x p) /
            ((t r - t m) * (t r - t s) * (t r - t p))) * Q m s p := by
      refine Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun p hp ↦ ?_
      have hsr : t r - t s ≠ 0 := sub_ne_zero.mpr (ht.ne (Finset.ne_of_mem_erase hs).symm)
      have hpr : t r - t p ≠ 0 :=
        sub_ne_zero.mpr (ht.ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)).symm)
      have hsp : t s - t p ≠ 0 := sub_ne_zero.mpr (ht.ne (Finset.ne_of_mem_erase hp).symm)
      have hps : t p - t s ≠ 0 := sub_ne_zero.mpr (ht.ne (Finset.ne_of_mem_erase hp))
      rw [hQ_sp m s p]
      by_cases htm : t r - t m = 0
      · simp [htm]
      · field_simp [htm, hsr, hpr, hsp, hps]
        ring
    rw [hinner]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [← Finset.add_sum_erase U _ hs]
    have hdiag :
        ((y r - y s) * (y r - y s) * (z r - z m) * (z s - z s) * (x r - x m) * (x s - x s) /
          ((t r - t m) * (t r - t s) * (t r - t s))) * Q m s s = 0 := by ring
    rw [hdiag, zero_add]
  change (∑ s ∈ U, ∑ m ∈ U, ∑ p ∈ U.erase s,
    ((y r - y s) * (y r - y p) * (z r - z m) * (z p - z s) * (x r - x m) * (x s - x p) /
      ((t r - t m) * (t s - t p) * (t r - t s))) * Q m s p) = _
  rw [hsymm]
  have hsplit :
      (1 / 2 : 𝕜) * ∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U,
        ((y r - y s) * (y r - y p) * (z r - z m) * (z p - z s) * (x r - x m) * (x s - x p) /
          ((t r - t m) * (t r - t s) * (t r - t p))) * Q m s p =
      (1 / 2 : 𝕜) * ∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U, coeffArmsp x y z t r m s p * Q m s p +
      (1 / 2 : 𝕜) * ∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U,
        ((y r - y s) * (z p - z s) * (x s - x p) / ((t r - t s) * (t r - t p))) *
          (((y r - y m) * (z r - z m) * (x r - x m) / (t r - t m)) * Q m s p) := by
    rw [← mul_add]
    congr 1
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun s _ ↦
      Finset.sum_congr rfl fun p _ ↦ ?_
    rw [coeffArmsp_def, polyH_def, polyH_def, polyH_def]
    have hy : y r - y p = (y r - y m) + (y m - y p) := by ring
    have hyp : y p - y m = -(y m - y p) := by ring
    have hz : z s - z p = -(z p - z s) := by ring
    simp only [div_eq_mul_inv, mul_inv]
    rw [hy, hyp, hz]
    generalize (t r - t m)⁻¹ = dm, (t r - t s)⁻¹ = ds, (t r - t p)⁻¹ = dp
    generalize Q m s p = q
    generalize z r - z m = zm, z p - z s = zp, x r - x m = xm, x s - x p = xp
    generalize y r - y s = yrs, y r - y m = yrm, y m - y p = ymp
    ring
  rw [hsplit]
  congr 1
  have hswap :
      (∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U,
        ((y r - y s) * (z p - z s) * (x s - x p) / ((t r - t s) * (t r - t p))) *
          (((y r - y m) * (z r - z m) * (x r - x m) / (t r - t m)) * Q m s p)) =
      ∑ p ∈ U, ∑ s ∈ U, ∑ m ∈ U,
        ((y r - y s) * (z p - z s) * (x s - x p) / ((t r - t s) * (t r - t p))) *
          (((y r - y m) * (z r - z m) * (x r - x m) / (t r - t m)) * Q m s p) := by
    rw [Finset.sum_comm]
    calc
      (∑ s ∈ U, ∑ m ∈ U, ∑ p ∈ U,
          ((y r - y s) * (z p - z s) * (x s - x p) / ((t r - t s) * (t r - t p))) *
            (((y r - y m) * (z r - z m) * (x r - x m) / (t r - t m)) * Q m s p))
        = ∑ s ∈ U, ∑ p ∈ U, ∑ m ∈ U,
            ((y r - y s) * (z p - z s) * (x s - x p) / ((t r - t s) * (t r - t p))) *
              (((y r - y m) * (z r - z m) * (x r - x m) / (t r - t m)) * Q m s p) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ p ∈ U, ∑ s ∈ U, ∑ m ∈ U,
            ((y r - y s) * (z p - z s) * (x s - x p) / ((t r - t s) * (t r - t p))) *
              (((y r - y m) * (z r - z m) * (x r - x m) / (t r - t m)) * Q m s p) :=
          Finset.sum_comm
  rw [hswap]
  have hcontract :
      (∑ p ∈ U, ∑ s ∈ U, ∑ m ∈ U,
        ((y r - y s) * (z p - z s) * (x s - x p) / ((t r - t s) * (t r - t p))) *
          (((y r - y m) * (z r - z m) * (x r - x m) / (t r - t m)) * Q m s p)) =
      -(∑ p ∈ U, ∑ s ∈ U,
        ((x s - x p) * (y r - y s) * (z s - z p) / ((t r - t p) * (t r - t s))) * B s p) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [← Finset.mul_sum, gaiotto_quad_contraction_r hB_symm hB_inv r s p]
    have hrs : r ≠ s := (Finset.ne_of_mem_erase hs).symm
    have hrp : r ≠ p := (Finset.ne_of_mem_erase hp).symm
    simp only [hrs, hrp, ↓reduceIte, add_zero]
    ring
  rw [hcontract]
  ring

/-- Complete decomposition `Ω_r^{(2)} = Ω''_r^{(2)} + Σ_r^{(1)} + omegaDiagSymm`. -/
theorem omegaR2_eq_omegaDoublePrimeR2_add_sigmaR1_add_diag {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    {x y z t : Fin n → 𝕜} {B : Matrix (Fin n) (Fin n) 𝕜} (h2 : (2 : 𝕜) ≠ 0)
    (ht : Function.Injective t) (hB_symm : B.IsSymm)
    (hB_inv : gaiottoMatrix x y z t * B = 1) (r : Fin n) :
    omegaR2 x y z t B r =
      omegaDoublePrimeR2 x y z t B r + sigmaR1 x y z t B r + omegaDiagSymm x y z t B r := by
  rw [omegaR2_eq_omegaPrimeR2_add_sigmaR1_1_add_diag hB_symm hB_inv r,
    omegaPrimeR2_eq_omegaDoublePrimeR2_add_sigmaR1_2 h2 ht hB_symm hB_inv r, sigmaR1_def]
  ring

/-- Under `y ↔ z` antisymmetrization, the diagonal term cancels and
`Ω_r^{(2)}(y, z) - Ω_r^{(2)}(z, y)` splits cleanly into `Ω''_r^{(2)}` and `Σ_r^{(1)}`. -/
theorem omegaR2_sub_swap_yz {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    {x y z t : Fin n → 𝕜} {B : Matrix (Fin n) (Fin n) 𝕜} (h2 : (2 : 𝕜) ≠ 0)
    (ht : Function.Injective t) (hB_symm : B.IsSymm)
    (hB_inv : gaiottoMatrix x y z t * B = 1) (r : Fin n) :
    omegaR2 x y z t B r - omegaR2 x z y t B r =
      (omegaDoublePrimeR2 x y z t B r - omegaDoublePrimeR2 x z y t B r) +
      (sigmaR1 x y z t B r - sigmaR1 x z y t B r) := by
  have hB_inv' : gaiottoMatrix x z y t * B = 1 := by rwa [gaiottoMatrix_swap_yz]
  rw [omegaR2_eq_omegaDoublePrimeR2_add_sigmaR1_add_diag h2 ht hB_symm hB_inv r,
    omegaR2_eq_omegaDoublePrimeR2_add_sigmaR1_add_diag h2 ht hB_symm hB_inv' r,
    omegaDiagSymm_symm_yz x y z t B r]
  ring

/-- Full decomposition `Ω_r = Ω''_r^{(2)} + (Ω_r^{(1)} + Σ_r^{(1)}) + omegaDiagSymm`. -/
theorem omegaR_eq_omegaDoublePrimeR2_add_deg1_add_diag {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    {x y z t : Fin n → 𝕜} {B : Matrix (Fin n) (Fin n) 𝕜} (h2 : (2 : 𝕜) ≠ 0)
    (ht : Function.Injective t) (hB_symm : B.IsSymm)
    (hB_inv : gaiottoMatrix x y z t * B = 1) (r : Fin n) :
    omegaR x y z t B r =
      omegaDoublePrimeR2 x y z t B r + (omegaR1 x y z t B r + sigmaR1 x y z t B r) +
      omegaDiagSymm x y z t B r := by
  rw [omegaR_eq_add, omegaR2_eq_omegaDoublePrimeR2_add_sigmaR1_add_diag h2 ht hB_symm hB_inv r]
  ring

/-! ## Section 3: Degree-Two Symmetry -/

/-- Three-term cyclic cancellation identity `H_{rmsp}(u) + H_{rspm}(u) + H_{rpms}(u) = 0`. -/
theorem polyH_cyclic_sum {𝕜 : Type*} [Field 𝕜] {n : ℕ} (u : Fin n → 𝕜) (r m s p : Fin n) :
    polyH u r m s p + polyH u r s p m + polyH u r p m s = 0 := by
  rw [polyH_def, polyH_def, polyH_def]
  ring

/-- The cyclic sum `A_{rmsp} + A_{rspm} + A_{rpms}` is symmetric under exchanging `y` and `z`. -/
theorem coeffArmsp_cyclic_symm_yz {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜)
    (r m s p : Fin n) :
    coeffArmsp x y z t r m s p + coeffArmsp x y z t r s p m + coeffArmsp x y z t r p m s =
      coeffArmsp x z y t r m s p + coeffArmsp x z y t r s p m + coeffArmsp x z y t r p m s := by
  have hden1 : (t r - t s) * (t r - t p) * (t r - t m) =
      (t r - t m) * (t r - t s) * (t r - t p) := by ring
  have hden2 : (t r - t p) * (t r - t m) * (t r - t s) =
      (t r - t m) * (t r - t s) * (t r - t p) := by ring
  rw [coeffArmsp_def, coeffArmsp_def, coeffArmsp_def,
    coeffArmsp_def, coeffArmsp_def, coeffArmsp_def, hden1, hden2,
    ← add_div, ← add_div, ← add_div, ← add_div]
  congr 1
  have hx : polyH x r p m s = -polyH x r m s p - polyH x r s p m := by
    have h := polyH_cyclic_sum x r m s p; linear_combination h
  have hy : polyH y r s p m + polyH y r p m s = -polyH y r m s p := by
    have h := polyH_cyclic_sum y r m s p; linear_combination h
  have hz : polyH z r s p m + polyH z r p m s = -polyH z r m s p := by
    have h := polyH_cyclic_sum z r m s p; linear_combination h
  have hC1 :
      polyH y r s p m * polyH z r m s p - polyH y r m s p * polyH z r p m s =
      polyH z r s p m * polyH y r m s p - polyH z r m s p * polyH y r p m s := by
    linear_combination polyH z r m s p * hy - polyH y r m s p * hz
  have hC2 :
      polyH y r p m s * polyH z r s p m - polyH y r m s p * polyH z r p m s =
      polyH z r p m s * polyH y r s p m - polyH z r m s p * polyH y r p m s := by
    linear_combination polyH y r p m s * hz - polyH z r p m s * hy
  rw [hx]
  linear_combination polyH x r m s p * hC1 + polyH x r s p m * hC2

/-- Collecting the three symmetric pairings rewrites `Ω''_r^{(2)}` in terms of the cyclic sum
`A_{rmsp} + A_{rspm} + A_{rpms}` without dividing by `3`. -/
theorem omegaDoublePrimeR2_eq_cyclic_sum {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜)
    {B : Matrix (Fin n) (Fin n) 𝕜} (hB_symm : B.IsSymm) (r : Fin n) :
    omegaDoublePrimeR2 x y z t B r =
      (1 / 2 : 𝕜) * ∑ m ∈ Finset.univ.erase r, ∑ s ∈ Finset.univ.erase r,
        ∑ p ∈ Finset.univ.erase r,
          (coeffArmsp x y z t r m s p + coeffArmsp x y z t r s p m +
            coeffArmsp x y z t r p m s) * (B m r * B s p) := by
  rw [omegaDoublePrimeR2_def]
  congr 1
  let U : Finset (Fin n) := Finset.univ.erase r
  have hsplit :
      (∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U,
        coeffArmsp x y z t r m s p * (B m r * B s p + B m s * B r p + B m p * B s r)) =
      (∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U, coeffArmsp x y z t r m s p * (B m r * B s p)) +
      (∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U, coeffArmsp x y z t r m s p * (B m s * B r p)) +
      (∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U, coeffArmsp x y z t r m s p * (B m p * B s r)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  have h2 :
      (∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U, coeffArmsp x y z t r m s p * (B m s * B r p)) =
      ∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U, coeffArmsp x y z t r s p m * (B m r * B s p) := by
    rw [sum_triple_cyc1 U]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun s _ ↦
      Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hB_symm.apply r m]; ring
  have h3 :
      (∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U, coeffArmsp x y z t r m s p * (B m p * B s r)) =
      ∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U, coeffArmsp x y z t r p m s * (B m r * B s p) := by
    rw [sum_triple_cyc2 U]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun s _ ↦
      Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hB_symm.apply p s]; ring
  change ∑ m ∈ U, ∑ s ∈ U, ∑ p ∈ U,
    coeffArmsp x y z t r m s p * (B m r * B s p + B m s * B r p + B m p * B s r) = _
  rw [hsplit, h2, h3]
  simp_rw [← Finset.sum_add_distrib, ← add_mul]
  rfl

/-- The rearranged degree-two expression `Ω''_r^{(2)}` is symmetric under exchanging `y` and `z`. -/
theorem lemDeg2_symm_yz {𝕜 : Type*} [Field 𝕜] {n : ℕ} (x y z t : Fin n → 𝕜)
    {B : Matrix (Fin n) (Fin n) 𝕜} (hB_symm : B.IsSymm) (r : Fin n) :
    omegaDoublePrimeR2 x y z t B r = omegaDoublePrimeR2 x z y t B r := by
  rw [omegaDoublePrimeR2_eq_cyclic_sum x y z t hB_symm r,
    omegaDoublePrimeR2_eq_cyclic_sum x z y t hB_symm r]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun s _ ↦
    Finset.sum_congr rfl fun p _ ↦ ?_
  rw [coeffArmsp_cyclic_symm_yz]

/-! ## Section 4: Degree-One Symmetry and Full Symmetry of `Ω_r` -/

/-- Manifestly `y ↔ z` symmetric closed form for the combined degree-one expression
`Ω_r^{(1)} + Σ_r^{(1)}`. -/
theorem omegaR1_add_sigmaR1_eq {𝕜 : Type*} [Field 𝕜] {n : ℕ} {x y z t : Fin n → 𝕜}
    {B : Matrix (Fin n) (Fin n) 𝕜} (h2 : (2 : 𝕜) ≠ 0) (ht : Function.Injective t)
    (hB_symm : B.IsSymm) (r : Fin n) :
    omegaR1 x y z t B r + sigmaR1 x y z t B r =
      -(1 / 4 : 𝕜) * ∑ s ∈ Finset.univ.erase r, ∑ p ∈ (Finset.univ.erase r).erase s,
        ((x s - x p) * (y s - y p) * (z s - z p) * (2 * t r - t s - t p) /
          ((t r - t p) * (t r - t s) * (t s - t p))) * B s p -
      omegaDiagSymm x y z t B r := by
  let U : Finset (Fin n) := Finset.univ.erase r
  rw [omegaR1_def, sigmaR1_def, sigmaR1_1_def, sigmaR1_2_def, omegaDiagSymm_def]
  have hOmega1 :
      (∑ s ∈ U, (t r - t s)⁻¹ *
        (-(∑ m ∈ U, ((x r - x m) * (y r - y s) * (z r - z m) / (t r - t m)) * B r m) +
          ∑ p ∈ Finset.univ.erase s,
            ((x s - x p) * (y r - y s) * (z s - z p) / (t s - t p)) * B s p)) =
      -(∑ m ∈ U, ∑ s ∈ U,
          ((x r - x m) * (y r - y s) * (z r - z m) / ((t r - t m) * (t r - t s))) * B r m) +
      (∑ s ∈ U, ∑ p ∈ U.erase s,
          ((x s - x p) * (y r - y s) * (z s - z p) / ((t r - t s) * (t s - t p))) * B s p) -
      (∑ s ∈ U,
          ((x r - x s) * (y r - y s) * (z r - z s) / ((t r - t s) * (t r - t s))) * B r s) := by
    have hsplit1 :
        (∑ s ∈ U, (t r - t s)⁻¹ *
          (-(∑ m ∈ U, ((x r - x m) * (y r - y s) * (z r - z m) / (t r - t m)) * B r m) +
            ∑ p ∈ Finset.univ.erase s,
              ((x s - x p) * (y r - y s) * (z s - z p) / (t s - t p)) * B s p)) =
        -(∑ s ∈ U, ∑ m ∈ U,
            ((x r - x m) * (y r - y s) * (z r - z m) / ((t r - t m) * (t r - t s))) * B r m) +
        (∑ s ∈ U, ∑ p ∈ Finset.univ.erase s,
            ((x s - x p) * (y r - y s) * (z s - z p) / ((t r - t s) * (t s - t p))) * B s p) := by
      simp_rw [mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [div_eq_mul_inv, mul_inv]; ring
      · refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [div_eq_mul_inv, mul_inv]; ring
    rw [hsplit1, Finset.sum_comm (s := U) (t := U)]
    have hpeel :
        (∑ s ∈ U, ∑ p ∈ Finset.univ.erase s,
          ((x s - x p) * (y r - y s) * (z s - z p) / ((t r - t s) * (t s - t p))) * B s p) =
        (∑ s ∈ U, ∑ p ∈ U.erase s,
          ((x s - x p) * (y r - y s) * (z s - z p) / ((t r - t s) * (t s - t p))) * B s p) -
        (∑ s ∈ U,
          ((x r - x s) * (y r - y s) * (z r - z s) / ((t r - t s) * (t r - t s))) * B r s) := by
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hr_mem : r ∈ Finset.univ.erase s :=
        Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hs).symm, Finset.mem_univ r⟩
      rw [← Finset.add_sum_erase _ _ hr_mem, Finset.erase_right_comm, add_comm]
      congr 1
      rw [hB_symm.apply s r]
      have hneg : (t r - t s) * (t s - t r) = -((t r - t s) * (t r - t s)) := by ring
      rw [hneg, div_neg]
      ring
    rw [hpeel]; ring
  have hSigma2 :
      (-(1 / 2 : 𝕜) * ∑ p ∈ U, ∑ s ∈ U,
        ((x s - x p) * (y r - y s) * (z s - z p) / ((t r - t p) * (t r - t s))) * B s p) =
      ∑ s ∈ U, ∑ p ∈ U.erase s,
        (-(1 / 2 : 𝕜)) *
          (((x s - x p) * (y r - y s) * (z s - z p) / ((t r - t p) * (t r - t s))) * B s p) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mul_sum, ← Finset.add_sum_erase U _ hs]
    have hdiag :
        -(1 / 2 : 𝕜) *
          (((x s - x s) * (y r - y s) * (z s - z s) / ((t r - t s) * (t r - t s))) * B s s) =
          0 := by ring
    rw [hdiag, zero_add]
  change (∑ s ∈ U, (t r - t s)⁻¹ *
    (-(∑ m ∈ U, ((x r - x m) * (y r - y s) * (z r - z m) / (t r - t m)) * B r m) +
      ∑ p ∈ Finset.univ.erase s,
        ((x s - x p) * (y r - y s) * (z s - z p) / (t s - t p)) * B s p)) + _ = _
  rw [hOmega1, hSigma2]
  have hcancel :
      (-(∑ m ∈ U, ∑ s ∈ U,
          ((x r - x m) * (y r - y s) * (z r - z m) / ((t r - t m) * (t r - t s))) * B r m) +
        (∑ s ∈ U, ∑ p ∈ U.erase s,
          ((x s - x p) * (y r - y s) * (z s - z p) / ((t r - t s) * (t s - t p))) * B s p) -
        (∑ s ∈ U,
          ((x r - x s) * (y r - y s) * (z r - z s) / ((t r - t s) * (t r - t s))) * B r s)) +
      ((∑ m ∈ U, ∑ s ∈ U,
          ((x r - x m) * (y r - y s) * (z r - z m) / ((t r - t m) * (t r - t s))) * B r m) +
        (∑ s ∈ U, ∑ p ∈ U.erase s,
          (-(1 / 2 : 𝕜)) *
            (((x s - x p) * (y r - y s) * (z s - z p) / ((t r - t p) * (t r - t s))) * B s p))) =
      (1 / 2 : 𝕜) * (∑ s ∈ U, ∑ p ∈ U.erase s,
        ((x s - x p) * (y r - y s) * (z s - z p) * (2 * t r - t s - t p) /
          ((t r - t p) * (t r - t s) * (t s - t p))) * B s p) -
      (∑ s ∈ U,
        ((x r - x s) * (y r - y s) * (z r - z s) / ((t r - t s) * (t r - t s))) * B r s) := by
    have hcomb :
        (∑ s ∈ U, ∑ p ∈ U.erase s,
          ((x s - x p) * (y r - y s) * (z s - z p) / ((t r - t s) * (t s - t p))) * B s p) +
        (∑ s ∈ U, ∑ p ∈ U.erase s,
          (-(1 / 2 : 𝕜)) *
            (((x s - x p) * (y r - y s) * (z s - z p) / ((t r - t p) * (t r - t s))) * B s p)) =
        (1 / 2 : 𝕜) * ∑ s ∈ U, ∑ p ∈ U.erase s,
          ((x s - x p) * (y r - y s) * (z s - z p) * (2 * t r - t s - t p) /
            ((t r - t p) * (t r - t s) * (t s - t p))) * B s p := by
      simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun p hp ↦ ?_
      have hsr : t r - t s ≠ 0 := sub_ne_zero.mpr (ht.ne (Finset.ne_of_mem_erase hs).symm)
      have hpr : t r - t p ≠ 0 :=
        sub_ne_zero.mpr (ht.ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)).symm)
      have hsp : t s - t p ≠ 0 := sub_ne_zero.mpr (ht.ne (Finset.ne_of_mem_erase hp).symm)
      field_simp [h2, hsr, hpr, hsp]
      ring
    linear_combination hcomb
  rw [hcancel]
  congr 1
  rw [sum_erase_symm h2 U]
  have hsymm_inner :
      (∑ s ∈ U, ∑ p ∈ U.erase s,
        (((x s - x p) * (y r - y s) * (z s - z p) * (2 * t r - t s - t p) /
          ((t r - t p) * (t r - t s) * (t s - t p))) * B s p +
        ((x p - x s) * (y r - y p) * (z p - z s) * (2 * t r - t p - t s) /
          ((t r - t s) * (t r - t p) * (t p - t s))) * B p s)) =
      -(∑ s ∈ U, ∑ p ∈ U.erase s,
        ((x s - x p) * (y s - y p) * (z s - z p) * (2 * t r - t s - t p) /
          ((t r - t p) * (t r - t s) * (t s - t p))) * B s p) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hB_symm.apply p s]
    have hneg :
        (t r - t s) * (t r - t p) * (t p - t s) =
        -((t r - t p) * (t r - t s) * (t s - t p)) := by ring
    rw [hneg, div_neg]
    ring
  have h4 : (1 / 2 : 𝕜) * (1 / 2 : 𝕜) = 1 / 4 := by
    rw [one_div_mul_one_div]; congr 1; ring
  rw [hsymm_inner, mul_neg, mul_neg, ← mul_assoc, h4, neg_mul]

/-- The combined degree-one expression `Ω_r^{(1)} + Σ_r^{(1)}` is symmetric under exchanging
`y` and `z`. -/
theorem lemDeg1_symm_yz {𝕜 : Type*} [Field 𝕜] {n : ℕ} {x y z t : Fin n → 𝕜}
    {B : Matrix (Fin n) (Fin n) 𝕜} (h2 : (2 : 𝕜) ≠ 0) (ht : Function.Injective t)
    (hB_symm : B.IsSymm) (r : Fin n) :
    omegaR1 x y z t B r + sigmaR1 x y z t B r =
      omegaR1 x z y t B r + sigmaR1 x z y t B r := by
  rw [omegaR1_add_sigmaR1_eq h2 ht hB_symm r, omegaR1_add_sigmaR1_eq h2 ht hB_symm r,
    omegaDiagSymm_symm_yz x y z t B r]
  congr 2
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring

/-- Main algebraic symmetry theorem: the conjugated Gaudin expression `Ω_r` is invariant under
exchanging `y` and `z`. -/
theorem omegaR_symm_yz {𝕜 : Type*} [Field 𝕜] {n : ℕ} {x y z t : Fin n → 𝕜}
    {B : Matrix (Fin n) (Fin n) 𝕜} (h2 : (2 : 𝕜) ≠ 0) (ht : Function.Injective t)
    (hB_symm : B.IsSymm) (hB_inv : gaiottoMatrix x y z t * B = 1) (r : Fin n) :
    omegaR x y z t B r = omegaR x z y t B r := by
  have hB_inv' : gaiottoMatrix x z y t * B = 1 := by rwa [gaiottoMatrix_swap_yz]
  rw [omegaR_eq_omegaDoublePrimeR2_add_deg1_add_diag h2 ht hB_symm hB_inv r,
    omegaR_eq_omegaDoublePrimeR2_add_deg1_add_diag h2 ht hB_symm hB_inv' r,
    lemDeg2_symm_yz x y z t hB_symm r,
    lemDeg1_symm_yz h2 ht hB_symm r,
    omegaDiagSymm_symm_yz x y z t B r]

/-- Consequently, `Ω_r` is also invariant under exchanging `x` and `y`. -/
theorem omegaR_symm_xy {𝕜 : Type*} [Field 𝕜] {n : ℕ} {x y z t : Fin n → 𝕜}
    {B : Matrix (Fin n) (Fin n) 𝕜} (h2 : (2 : 𝕜) ≠ 0) (ht : Function.Injective t)
    (hB_symm : B.IsSymm) (hB_inv : gaiottoMatrix x y z t * B = 1) (r : Fin n) :
    omegaR x y z t B r = omegaR y x z t B r := by
  have hB_inv' : gaiottoMatrix z y x t * B = 1 := by rwa [gaiottoMatrix_swap_xz]
  rw [omegaR_symm_xz x y z t B r, omegaR_symm_yz h2 ht hB_symm hB_inv' r,
    omegaR_symm_xz z x y t B r]

/-- Specialization of `omegaR_symm_yz` to `B = (gaiottoMatrix x y z t)⁻¹` when the Gaiotto matrix
has unit determinant. -/
theorem omegaR_symm_yz_inv {𝕜 : Type*} [Field 𝕜] {n : ℕ} {x y z t : Fin n → 𝕜}
    (h2 : (2 : 𝕜) ≠ 0) (ht : Function.Injective t)
    (hdet : IsUnit (gaiottoMatrix x y z t).det) (r : Fin n) :
    omegaR x y z t (gaiottoMatrix x y z t)⁻¹ r =
      omegaR x z y t (gaiottoMatrix x z y t)⁻¹ r := by
  have hB_symm : (gaiottoMatrix x y z t)⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, gaiottoMatrix_transpose]
  have hB_inv : gaiottoMatrix x y z t * (gaiottoMatrix x y z t)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (gaiottoMatrix x y z t) hdet
  rw [gaiottoMatrix_swap_yz x y z t]
  exact omegaR_symm_yz h2 ht hB_symm hB_inv r

end

end Papers.arxiv_2212_06932
