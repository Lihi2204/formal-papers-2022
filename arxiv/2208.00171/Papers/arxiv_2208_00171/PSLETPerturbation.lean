module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Mustafa, "Klein-Gordon particles in
   G\"odel-type Som-Raychaudhuri cosmic string spacetime and the phenomenon of spacetime
   associated degeneracies", arXiv:2208.00171 (v1), https://arxiv.org/abs/2208.00171, DOI:
   https://doi.org/10.1088/1402-4896/aca72b. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2208_00171.PSLET
public import Papers.arxiv_2208_00171.PSLETBasis

import PaperLib.Analysis.SpecialFunctions.HarmonicOscillator
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# PSLET Fourth-Order Rayleigh–Schrödinger Perturbation Theory

Formalizes the finite-support Fock-space Rayleigh–Schrödinger perturbation construction and
4th-order ODE residual proof (`O(t⁵)`) from Section 4 and the Appendix of Omar Mustafa
(`arXiv:2208.00171v1`, `Phys. Scr. 98 (2023) 015302`), using `PSLET.lean` and `PSLETBasis.lean`.
-/

public section
noncomputable section
open Asymptotics Filter MeasureTheory Topology
namespace Papers.arxiv_2208_00171

/-- First-order odd anharmonic potential `V₁(x) = ε₁ x + ε₃ x³`. -/
def psletV1 (ε₁ ε₃ x : ℝ) : ℝ := ε₁ * x + ε₃ * x ^ 3
/-- Second-order even anharmonic potential `V₂(x) = ε₂ x² + ε₄ x⁴`. -/
def psletV2 (ε₂ ε₄ x : ℝ) : ℝ := ε₂ * x ^ 2 + ε₄ * x ^ 4
/-- Third-order odd anharmonic potential `V₃(x) = δ₁ x + δ₃ x³ + δ₅ x⁵`. -/
def psletV3 (δ₁ δ₃ δ₅ x : ℝ) : ℝ := δ₁ * x + δ₃ * x ^ 3 + δ₅ * x ^ 5
/-- Fourth-order even anharmonic potential `V₄(x) = δ₂ x² + δ₄ x⁴ + δ₆ x⁶`. -/
def psletV4 (δ₂ δ₄ δ₆ x : ℝ) : ℝ := δ₂ * x ^ 2 + δ₄ * x ^ 4 + δ₆ * x ^ 6

/-- Fock-space action of `V₁` on `ℤ`-indexed ket coefficients. -/
def psletKetOpV1 (e₁ e₃ : ℝ) (k : ℕ) (u : ℤ → ℝ) (z : ℤ) : ℝ :=
  e₁ * psletKetX k u z + e₃ * ((psletKetX k)^[3] u) z
/-- Fock-space action of `V₂` on `ℤ`-indexed ket coefficients. -/
def psletKetOpV2 (e₂ e₄ : ℝ) (k : ℕ) (u : ℤ → ℝ) (z : ℤ) : ℝ :=
  e₂ * ((psletKetX k)^[2] u) z + e₄ * ((psletKetX k)^[4] u) z
/-- Fock-space action of `V₃` on `ℤ`-indexed ket coefficients. -/
def psletKetOpV3 (d₁ d₃ d₅ : ℝ) (k : ℕ) (u : ℤ → ℝ) (z : ℤ) : ℝ :=
  d₁ * psletKetX k u z + d₃ * ((psletKetX k)^[3] u) z + d₅ * ((psletKetX k)^[5] u) z
/-- Fock-space action of `V₄` on `ℤ`-indexed ket coefficients. -/
def psletKetOpV4 (d₂ d₄ d₆ : ℝ) (k : ℕ) (u : ℤ → ℝ) (z : ℤ) : ℝ :=
  d₂ * ((psletKetX k)^[2] u) z + d₄ * ((psletKetX k)^[4] u) z + d₆ * ((psletKetX k)^[6] u) z

/-- First-order RS residual `V₁ |k⟩`. -/
def psletKetR1 (e₁ e₃ : ℝ) (k : ℕ) : ℤ → ℝ := psletKetOpV1 e₁ e₃ k psletKet0
/-- First-order perturbed Fock ket `ψ_k^(1) = -(H₀ - E₀)⁻¹ Q_k V₁ |k⟩`. -/
def psletKetPsi1 (ω e₁ e₃ : ℝ) (k : ℕ) : ℤ → ℝ := -(psletKetRQ ω (psletKetR1 e₁ e₃ k))
/-- Second-order RS residual `V₁ ψ_k^(1) + V₂ |k⟩`. -/
def psletKetR2 (ω e₁ e₂ e₃ e₄ : ℝ) (k : ℕ) : ℤ → ℝ :=
  psletKetOpV1 e₁ e₃ k (psletKetPsi1 ω e₁ e₃ k) + psletKetOpV2 e₂ e₄ k psletKet0
/-- Second-order perturbed Fock ket `ψ_k^(2)`. -/
def psletKetPsi2 (ω e₁ e₂ e₃ e₄ : ℝ) (k : ℕ) : ℤ → ℝ :=
  -(psletKetRQ ω (psletKetR2 ω e₁ e₂ e₃ e₄ k))
/-- Third-order RS residual `V₁ ψ_k^(2) + (V₂ - α₁) ψ_k^(1) + V₃ |k⟩`. -/
def psletKetR3 (ω e₁ e₂ e₃ e₄ d₁ d₃ d₅ : ℝ) (k : ℕ) : ℤ → ℝ :=
  psletKetOpV1 e₁ e₃ k (psletKetPsi2 ω e₁ e₂ e₃ e₄ k) +
    (psletKetOpV2 e₂ e₄ k (psletKetPsi1 ω e₁ e₃ k) -
      psletAlpha1 k ω e₁ e₂ e₃ e₄ • psletKetPsi1 ω e₁ e₃ k) +
    psletKetOpV3 d₁ d₃ d₅ k psletKet0
/-- Third-order perturbed Fock ket `ψ_k^(3)`. -/
def psletKetPsi3 (ω e₁ e₂ e₃ e₄ d₁ d₃ d₅ : ℝ) (k : ℕ) : ℤ → ℝ :=
  -(psletKetRQ ω (psletKetR3 ω e₁ e₂ e₃ e₄ d₁ d₃ d₅ k))
/-- Fourth-order RS residual `V₁ ψ_k^(3) + (V₂ - α₁) ψ_k^(2) + V₃ ψ_k^(1) + V₄ |k⟩`. -/
def psletKetR4 (ω e₁ e₂ e₃ e₄ d₁ d₂ d₃ d₄ d₅ d₆ : ℝ) (k : ℕ) : ℤ → ℝ :=
  psletKetOpV1 e₁ e₃ k (psletKetPsi3 ω e₁ e₂ e₃ e₄ d₁ d₃ d₅ k) +
    (psletKetOpV2 e₂ e₄ k (psletKetPsi2 ω e₁ e₂ e₃ e₄ k) -
      psletAlpha1 k ω e₁ e₂ e₃ e₄ • psletKetPsi2 ω e₁ e₂ e₃ e₄ k) +
    psletKetOpV3 d₁ d₃ d₅ k (psletKetPsi1 ω e₁ e₃ k) + psletKetOpV4 d₂ d₄ d₆ k psletKet0
/-- Fourth-order perturbed Fock ket `ψ_k^(4)`. -/
def psletKetPsi4 (ω e₁ e₂ e₃ e₄ d₁ d₂ d₃ d₄ d₅ d₆ : ℝ) (k : ℕ) : ℤ → ℝ :=
  -(psletKetRQ ω (psletKetR4 ω e₁ e₂ e₃ e₄ d₁ d₂ d₃ d₄ d₅ d₆ k))

/-- Explicit 4th-order Rayleigh–Schrödinger perturbed state
`ψ_k(t) = w_k + ∑_{j=1}^4 t^j ψ_k^(j)`. -/
def psletPertState (ω ε₁ ε₂ ε₃ ε₄ δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ : ℝ) (k : ℕ) (t x : ℝ) : ℝ :=
  let e₁ := psletE ω 1 ε₁; let e₂ := psletE ω 2 ε₂; let e₃ := psletE ω 3 ε₃; let e₄ := psletE ω 4 ε₄
  let d₁ := psletD ω 1 δ₁; let d₂ := psletD ω 2 δ₂; let d₃ := psletD ω 3 δ₃
  let d₄ := psletD ω 4 δ₄; let d₅ := psletD ω 5 δ₅; let d₆ := psletD ω 6 δ₆
  psletBasis ω k x + t * psletKetEval ω k 3 (psletKetPsi1 ω e₁ e₃ k) x +
    t ^ 2 * psletKetEval ω k 6 (psletKetPsi2 ω e₁ e₂ e₃ e₄ k) x +
    t ^ 3 * psletKetEval ω k 9 (psletKetPsi3 ω e₁ e₂ e₃ e₄ d₁ d₃ d₅ k) x +
    t ^ 4 * psletKetEval ω k 12 (psletKetPsi4 ω e₁ e₂ e₃ e₄ d₁ d₂ d₃ d₄ d₅ d₆ k) x

private def ketNormSq (k : ℕ) (z : ℤ) : ℝ :=
  if 0 ≤ z then ∏ r ∈ Finset.range z.toNat, ((k : ℝ) + r + 1)
  else ∏ r ∈ Finset.range (-z).toNat, ((k : ℝ) - r)
private def ketDot (k N : ℕ) (u v : ℤ → ℝ) : ℝ :=
  ∑ z ∈ Finset.Icc (-(N : ℤ)) N, u z * v z * ketNormSq k z

private lemma ketNormSq_up (k : ℕ) (z : ℤ) :
    (if 0 ≤ z then (1 : ℝ) else (k : ℝ) + z + 1) * ketNormSq k (z + 1) =
      (if 0 < z + 1 then (k : ℝ) + (z + 1) else (1 : ℝ)) * ketNormSq k z := by
  by_cases hz : 0 ≤ z
  · have hc : (z.toNat : ℝ) = z := by exact_mod_cast Int.toNat_of_nonneg hz
    simp only [ketNormSq, hz, show 0 ≤ z + 1 by omega, show 0 < z + 1 by omega, ↓reduceIte,
      show (z + 1).toNat = z.toNat + 1 by omega, Finset.prod_range_succ, hc]; ring
  · rcases eq_or_lt_of_le (by omega : z + 1 ≤ 0) with _ | hlt
    · have hz1 : z = -1 := by omega
      subst hz1; simp [ketNormSq]
    · have hc : ((-(z + 1)).toNat : ℝ) = -((z : ℝ) + 1) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -(z + 1))
      simp only [ketNormSq, hz, show ¬ (0 ≤ z + 1) by omega, show ¬ (0 < z + 1) by omega,
        ↓reduceIte, show (-z).toNat = (-(z + 1)).toNat + 1 by omega, Finset.prod_range_succ, hc]
      ring

private lemma ketDot_mono {k M N : ℕ} (h : M ≤ N) {u v : ℤ → ℝ} (hu : psletKetSupp M u) :
    ketDot k N u v = ketDot k M u v := by
  rw [psletKetSupp_def] at hu
  exact (Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega))
    fun z _ hz ↦ by rw [Finset.mem_Icc] at hz; rw [hu z (by omega), zero_mul, zero_mul]).symm
private lemma ketDot_comm (k N : ℕ) (u v : ℤ → ℝ) : ketDot k N u v = ketDot k N v u :=
  Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma ketDot_add_left (k N : ℕ) (u₁ u₂ v : ℤ → ℝ) :
    ketDot k N (u₁ + u₂) v = ketDot k N u₁ v + ketDot k N u₂ v := by
  simp only [ketDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
private lemma ketDot_add_right (k N : ℕ) (u v₁ v₂ : ℤ → ℝ) :
    ketDot k N u (v₁ + v₂) = ketDot k N u v₁ + ketDot k N u v₂ := by
  rw [ketDot_comm, ketDot_add_left, ketDot_comm k N v₁, ketDot_comm k N v₂]
private lemma ketDot_sub_left (k N : ℕ) (u₁ u₂ v : ℤ → ℝ) :
    ketDot k N (u₁ - u₂) v = ketDot k N u₁ v - ketDot k N u₂ v := by
  simp only [ketDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
private lemma ketDot_smul_left (k N : ℕ) (c : ℝ) (u v : ℤ → ℝ) :
    ketDot k N (c • u) v = c * ketDot k N u v := by
  simp only [ketDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma ketDot_smul_right (k N : ℕ) (c : ℝ) (u v : ℤ → ℝ) :
    ketDot k N u (c • v) = c * ketDot k N u v := by rw [ketDot_comm, ketDot_smul_left, ketDot_comm]
private lemma ketDot_rq (k N : ℕ) (ω : ℝ) (u v : ℤ → ℝ) :
    ketDot k N u (psletKetRQ ω v) = ketDot k N (psletKetRQ ω u) v :=
  Finset.sum_congr rfl fun z _ ↦ by simp only [psletKetRQ_def]; split_ifs <;> ring

private lemma sum_Icc_shift_up (N : ℕ) (f : ℤ → ℝ) (hf : ∀ z : ℤ, z < -(N : ℤ) → f z = 0) :
    ∑ z ∈ Finset.Icc (-(N : ℤ)) N, f z =
      ∑ z ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ), f (z - 1) := by
  rw [Finset.sum_subset (Finset.Icc_subset_Icc (by omega : -(N : ℤ) - 2 ≤ -N) (le_refl _))
    fun z hz hm ↦ hf z (by rw [Finset.mem_Icc] at hz hm; omega)]
  exact Finset.sum_bij (fun z _ ↦ z + 1)
    (fun z hz ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hz; omega)) (fun _ _ _ _ h ↦ by omega)
    (fun w hw ↦ ⟨w - 1, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hw; omega), by omega⟩)
    (fun z _ ↦ by simp)

private lemma sum_Icc_shift_dn (N : ℕ) (f : ℤ → ℝ) (hf : ∀ z : ℤ, (N : ℤ) < z → f z = 0) :
    ∑ z ∈ Finset.Icc (-(N : ℤ)) N, f z =
      ∑ z ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ), f (z + 1) := by
  rw [Finset.sum_subset (Finset.Icc_subset_Icc (le_refl _) (by omega : (N : ℤ) ≤ N + 2))
    fun z hz hm ↦ hf z (by rw [Finset.mem_Icc] at hz hm; omega)]
  exact Finset.sum_bij (fun z _ ↦ z - 1)
    (fun z hz ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hz; omega)) (fun _ _ _ _ h ↦ by omega)
    (fun w hw ↦ ⟨w + 1, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hw; omega), by omega⟩)
    (fun z _ ↦ by simp)

private lemma ketDot_x (k N : ℕ) {u : ℤ → ℝ} (hu : psletKetSupp N u) (v : ℤ → ℝ) :
    ketDot k (N + 1) (psletKetX k u) v = ketDot k N u (psletKetX k v) := by
  rw [psletKetSupp_def] at hu
  simp only [ketDot, psletKetX_def, add_mul, Finset.sum_add_distrib]
  have s1 := sum_Icc_shift_up N
    (fun w ↦ (if 0 ≤ w then (1 : ℝ) else (k : ℝ) + w + 1) * u w * v (w + 1) * ketNormSq k (w + 1))
    fun w hw ↦ by simp [hu w (Or.inl hw)]
  have s2 := sum_Icc_shift_dn N
    (fun w ↦ (if 0 < w then (k : ℝ) + w else (1 : ℝ)) * u w * v (w - 1) * ketNormSq k (w - 1))
    fun w hw ↦ by simp [hu w (Or.inr hw)]
  simp only [Int.cast_sub, Int.cast_add, Int.cast_one, sub_add_cancel,
    add_sub_cancel_right] at s1 s2
  rw [← s1, ← s2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hup := ketNormSq_up k w
  have hdn := ketNormSq_up k (w - 1); rw [sub_add_cancel] at hdn
  simp only [Int.cast_sub, Int.cast_one] at hdn ⊢
  rw [show (k : ℝ) + ((w : ℝ) - 1) + 1 = (k : ℝ) + w by ring,
    show (k : ℝ) + ((w : ℝ) - 1 + 1) = (k : ℝ) + w by ring] at hdn
  rw [show (k : ℝ) + ((w : ℝ) - 1) + 1 = (k : ℝ) + w by ring]
  linear_combination u w * v (w + 1) * hup - u w * v (w - 1) * hdn

private lemma ketDot_x_iter (k N p : ℕ) {u : ℤ → ℝ} (hu : psletKetSupp N u) (v : ℤ → ℝ) :
    ketDot k (N + p) ((psletKetX k)^[p] u) v = ketDot k N u ((psletKetX k)^[p] v) := by
  induction p generalizing v with
  | zero => simp
  | succ p ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ← Nat.add_assoc,
      ketDot_x k (N + p) (psletKetSupp_x_iter p hu), ih]

private lemma ketDot_opV1 (k N : ℕ) (e₁ e₃ : ℝ) {u : ℤ → ℝ} (hu : psletKetSupp N u) (v : ℤ → ℝ) :
    ketDot k (N + 3) (psletKetOpV1 e₁ e₃ k u) v = ketDot k N u (psletKetOpV1 e₁ e₃ k v) := by
  change ketDot k (N + 3) (e₁ • psletKetX k u + e₃ • ((psletKetX k)^[3] u)) v =
    ketDot k N u (e₁ • psletKetX k v + e₃ • ((psletKetX k)^[3] v))
  rw [ketDot_add_left, ketDot_smul_left, ketDot_smul_left,
    ketDot_mono (by omega : N + 1 ≤ N + 3) (psletKetSupp_x hu), ketDot_x k N hu,
    ketDot_x_iter k N 3 hu, ketDot_add_right, ketDot_smul_right, ketDot_smul_right]
private lemma ketDot_opV2 (k N : ℕ) (e₂ e₄ : ℝ) {u : ℤ → ℝ} (hu : psletKetSupp N u) (v : ℤ → ℝ) :
    ketDot k (N + 4) (psletKetOpV2 e₂ e₄ k u) v = ketDot k N u (psletKetOpV2 e₂ e₄ k v) := by
  change ketDot k (N + 4) (e₂ • ((psletKetX k)^[2] u) + e₄ • ((psletKetX k)^[4] u)) v =
    ketDot k N u (e₂ • ((psletKetX k)^[2] v) + e₄ • ((psletKetX k)^[4] v))
  rw [ketDot_add_left, ketDot_smul_left, ketDot_smul_left,
    ketDot_mono (by omega : N + 2 ≤ N + 4) (psletKetSupp_x_iter 2 hu), ketDot_x_iter k N 2 hu,
    ketDot_x_iter k N 4 hu, ketDot_add_right, ketDot_smul_right, ketDot_smul_right]
private lemma ketDot_opV3 (k N : ℕ) (d₁ d₃ d₅ : ℝ) {u : ℤ → ℝ} (hu : psletKetSupp N u)
    (v : ℤ → ℝ) :
    ketDot k (N + 5) (psletKetOpV3 d₁ d₃ d₅ k u) v = ketDot k N u (psletKetOpV3 d₁ d₃ d₅ k v) := by
  change ketDot k (N + 5)
      (d₁ • psletKetX k u + d₃ • ((psletKetX k)^[3] u) + d₅ • ((psletKetX k)^[5] u)) v =
    ketDot k N u (d₁ • psletKetX k v + d₃ • ((psletKetX k)^[3] v) + d₅ • ((psletKetX k)^[5] v))
  rw [ketDot_add_left, ketDot_add_left, ketDot_smul_left, ketDot_smul_left, ketDot_smul_left,
    ketDot_mono (by omega : N + 1 ≤ N + 5) (psletKetSupp_x hu),
    ketDot_mono (by omega : N + 3 ≤ N + 5) (psletKetSupp_x_iter 3 hu), ketDot_x k N hu,
    ketDot_x_iter k N 3 hu, ketDot_x_iter k N 5 hu, ketDot_add_right, ketDot_add_right,
    ketDot_smul_right, ketDot_smul_right, ketDot_smul_right]

private lemma ketSupp_add {N : ℕ} {u v : ℤ → ℝ} (hu : psletKetSupp N u)
    (hv : psletKetSupp N v) : psletKetSupp N (u + v) := by
  rw [psletKetSupp_def] at hu hv ⊢
  exact fun z hz ↦ by simp [hu z hz, hv z hz]
private lemma ketSupp_sub {N : ℕ} {u v : ℤ → ℝ} (hu : psletKetSupp N u)
    (hv : psletKetSupp N v) : psletKetSupp N (u - v) := by
  rw [psletKetSupp_def] at hu hv ⊢
  exact fun z hz ↦ by simp [hu z hz, hv z hz]
private lemma ketSupp_smul {N : ℕ} (c : ℝ) {u : ℤ → ℝ} (hu : psletKetSupp N u) :
    psletKetSupp N (c • u) := by
  rw [psletKetSupp_def] at hu ⊢
  exact fun z hz ↦ by simp [hu z hz]
private lemma ketSupp_opV1 {N k : ℕ} (e₁ e₃ : ℝ) {u : ℤ → ℝ} (hu : psletKetSupp N u) :
    psletKetSupp (N + 3) (psletKetOpV1 e₁ e₃ k u) := by
  rw [psletKetSupp_def]
  intro z hz
  simp [psletKetOpV1, (psletKetSupp_def _ _).mp (psletKetSupp_x hu) z (by omega),
    (psletKetSupp_def _ _).mp (psletKetSupp_x_iter 3 hu) z (by omega)]
private lemma ketSupp_opV2 {N k : ℕ} (e₂ e₄ : ℝ) {u : ℤ → ℝ} (hu : psletKetSupp N u) :
    psletKetSupp (N + 4) (psletKetOpV2 e₂ e₄ k u) := by
  rw [psletKetSupp_def]
  intro z hz
  simp [psletKetOpV2, (psletKetSupp_def _ _).mp (psletKetSupp_x_iter 2 hu) z (by omega),
    (psletKetSupp_def _ _).mp (psletKetSupp_x_iter 4 hu) z (by omega)]
private lemma ketSupp_opV3 {N k : ℕ} (d₁ d₃ d₅ : ℝ) {u : ℤ → ℝ} (hu : psletKetSupp N u) :
    psletKetSupp (N + 5) (psletKetOpV3 d₁ d₃ d₅ k u) := by
  rw [psletKetSupp_def]
  intro z hz
  simp [psletKetOpV3, (psletKetSupp_def _ _).mp (psletKetSupp_x hu) z (by omega),
    (psletKetSupp_def _ _).mp (psletKetSupp_x_iter 3 hu) z (by omega),
    (psletKetSupp_def _ _).mp (psletKetSupp_x_iter 5 hu) z (by omega)]
private lemma ketSupp_opV4 {N k : ℕ} (d₂ d₄ d₆ : ℝ) {u : ℤ → ℝ} (hu : psletKetSupp N u) :
    psletKetSupp (N + 6) (psletKetOpV4 d₂ d₄ d₆ k u) := by
  rw [psletKetSupp_def]
  intro z hz
  simp [psletKetOpV4, (psletKetSupp_def _ _).mp (psletKetSupp_x_iter 2 hu) z (by omega),
    (psletKetSupp_def _ _).mp (psletKetSupp_x_iter 4 hu) z (by omega),
    (psletKetSupp_def _ _).mp (psletKetSupp_x_iter 6 hu) z (by omega)]
private lemma ketSupp_rq_neg {N : ℕ} (ω : ℝ) {u : ℤ → ℝ} (hu : psletKetSupp N u) :
    psletKetSupp N (-(psletKetRQ ω u)) := by
  rw [psletKetSupp_def] at hu ⊢
  exact fun z hz ↦ by simp [psletKetRQ_def, hu z hz]
private lemma ketSupp_psi1 (ω e₁ e₃ : ℝ) (k : ℕ) : psletKetSupp 3 (psletKetPsi1 ω e₁ e₃ k) :=
  ketSupp_rq_neg ω (ketSupp_opV1 e₁ e₃ psletKetSupp_zero)
private lemma ketSupp_psi2 (ω e₁ e₂ e₃ e₄ : ℝ) (k : ℕ) :
    psletKetSupp 6 (psletKetPsi2 ω e₁ e₂ e₃ e₄ k) :=
  ketSupp_rq_neg ω (ketSupp_add (ketSupp_opV1 e₁ e₃ (ketSupp_psi1 ω e₁ e₃ k))
    (psletKetSupp_mono (by omega) (ketSupp_opV2 e₂ e₄ psletKetSupp_zero)))
private lemma ketSupp_psi3 (ω e₁ e₂ e₃ e₄ d₁ d₃ d₅ : ℝ) (k : ℕ) :
    psletKetSupp 9 (psletKetPsi3 ω e₁ e₂ e₃ e₄ d₁ d₃ d₅ k) :=
  ketSupp_rq_neg ω (ketSupp_add (ketSupp_add (ketSupp_opV1 e₁ e₃ (ketSupp_psi2 ω e₁ e₂ e₃ e₄ k))
    (psletKetSupp_mono (by omega) (ketSupp_sub (ketSupp_opV2 e₂ e₄ (ketSupp_psi1 ω e₁ e₃ k))
      (ketSupp_smul _ (psletKetSupp_mono (by omega) (ketSupp_psi1 ω e₁ e₃ k))))))
    (psletKetSupp_mono (by omega) (ketSupp_opV3 d₁ d₃ d₅ psletKetSupp_zero)))

private def ketParity (b : ℕ) (u : ℤ → ℝ) : Prop := ∀ z : ℤ, z % 2 ≠ (b % 2 : ℤ) → u z = 0
private lemma ketParity_x {b k : ℕ} {u : ℤ → ℝ} (hu : ketParity b u) :
    ketParity (b + 1) (psletKetX k u) := fun z hz ↦ by
  simp [psletKetX_def, hu (z - 1) (by omega), hu (z + 1) (by omega)]
private lemma ketParity_x_iter {b k : ℕ} (p : ℕ) {u : ℤ → ℝ} (hu : ketParity b u) :
    ketParity (b + p) ((psletKetX k)^[p] u) := by
  induction p with
  | zero => simpa using hu
  | succ p ih => rw [Function.iterate_succ_apply', ← Nat.add_assoc]; exact ketParity_x ih
private lemma ketParity_opV1 {b : ℕ} (k : ℕ) (e₁ e₃ : ℝ) {u : ℤ → ℝ} (hu : ketParity b u) :
    ketParity (b + 1) (psletKetOpV1 e₁ e₃ k u) := fun z hz ↦ by
  simp [psletKetOpV1, ketParity_x hu z hz, ketParity_x_iter (k := k) 3 hu z (by omega)]
private lemma ketParity_opV2 {b : ℕ} (k : ℕ) (e₂ e₄ : ℝ) {u : ℤ → ℝ} (hu : ketParity b u) :
    ketParity b (psletKetOpV2 e₂ e₄ k u) := fun z hz ↦ by
  simp [psletKetOpV2, ketParity_x_iter (k := k) 2 hu z (by omega),
    ketParity_x_iter (k := k) 4 hu z (by omega)]
private lemma ketParity_opV3 {b : ℕ} (k : ℕ) (d₁ d₃ d₅ : ℝ) {u : ℤ → ℝ} (hu : ketParity b u) :
    ketParity (b + 1) (psletKetOpV3 d₁ d₃ d₅ k u) := fun z hz ↦ by
  simp [psletKetOpV3, ketParity_x hu z hz, ketParity_x_iter (k := k) 3 hu z (by omega),
    ketParity_x_iter (k := k) 5 hu z (by omega)]
private lemma ketParity_zero : ketParity 0 psletKet0 := fun z hz ↦ by
  simp [psletKet0_def, show z ≠ 0 by omega]
private lemma ketParity_rq_neg {b : ℕ} (ω : ℝ) {u : ℤ → ℝ} (hu : ketParity b u) :
    ketParity b (-(psletKetRQ ω u)) := fun z hz ↦ by simp [psletKetRQ_def, hu z hz]
private lemma psletKetR1_odd (e₁ e₃ : ℝ) (k : ℕ) : ketParity 1 (psletKetR1 e₁ e₃ k) :=
  ketParity_opV1 k e₁ e₃ ketParity_zero
private lemma psletKetPsi1_odd (ω e₁ e₃ : ℝ) (k : ℕ) : ketParity 1 (psletKetPsi1 ω e₁ e₃ k) :=
  ketParity_rq_neg ω (psletKetR1_odd e₁ e₃ k)
private lemma psletKetR2_even (ω e₁ e₂ e₃ e₄ : ℝ) (k : ℕ) :
    ketParity 0 (psletKetR2 ω e₁ e₂ e₃ e₄ k) := fun z hz ↦ by
  simp [psletKetR2, ketParity_opV1 k e₁ e₃ (psletKetPsi1_odd ω e₁ e₃ k) z (by omega),
    ketParity_opV2 k e₂ e₄ ketParity_zero z hz]
private lemma psletKetR3_odd (ω e₁ e₂ e₃ e₄ d₁ d₃ d₅ : ℝ) (k : ℕ) :
    ketParity 1 (psletKetR3 ω e₁ e₂ e₃ e₄ d₁ d₃ d₅ k) := fun z hz ↦ by
  have h1 : psletKetOpV1 e₁ e₃ k (psletKetPsi2 ω e₁ e₂ e₃ e₄ k) z = 0 :=
    ketParity_opV1 k e₁ e₃ (ketParity_rq_neg ω (psletKetR2_even ω e₁ e₂ e₃ e₄ k)) z (by omega)
  simp [psletKetR3, h1, ketParity_opV2 k e₂ e₄ (psletKetPsi1_odd ω e₁ e₃ k) z hz,
    ketParity_opV3 k d₁ d₃ d₅ ketParity_zero z hz, psletKetPsi1_odd ω e₁ e₃ k z hz]

private lemma psletKetPsi1_eq (ω e₁ e₃ : ℝ) (k : ℕ) (z : ℤ) :
    psletKetPsi1 ω e₁ e₃ k z =
      if z = -3 then e₃ / (3 * ω) else if z = -1 then (e₁ + 3 * (k : ℝ) * e₃) / ω
      else if z = 1 then -(e₁ + 3 * ((k : ℝ) + 1) * e₃) / ω
      else if z = 3 then -(e₃ / (3 * ω)) else 0 := by
  by_cases hs : z = -3 ∨ z = -1 ∨ z = 1 ∨ z = 3
  · rcases hs with rfl | rfl | rfl | rfl <;>
    · simp only [psletKetPsi1, Pi.neg_apply, psletKetRQ_def, psletKetR1, psletKetOpV1,
        Function.iterate_succ_apply, Function.iterate_zero, id_eq, psletKetX_def, psletKet0_def]
      norm_num; first | done | ring
  · have h0 : psletKetPsi1 ω e₁ e₃ k z = 0 := if hgt : z < -3 ∨ 3 < z
      then (psletKetSupp_def _ _).mp (ketSupp_psi1 ω e₁ e₃ k) z hgt
      else psletKetPsi1_odd ω e₁ e₃ k z (by omega)
    simp [h0, show z ≠ -3 by omega, show z ≠ -1 by omega, show z ≠ 1 by omega, show z ≠ 3 by omega]

private lemma psletKetR2_zero {ω : ℝ} (hω : ω ≠ 0) (e₁ e₂ e₃ e₄ : ℝ) (k : ℕ) :
    psletKetR2 ω e₁ e₂ e₃ e₄ k 0 = psletAlpha1 k ω e₁ e₂ e₃ e₄ := by
  simp only [psletKetR2, Pi.add_apply, psletKetOpV1, psletKetOpV2, psletKetPsi1_eq,
    Function.iterate_succ_apply, Function.iterate_zero, id_eq, psletKetX_def, psletKet0_def,
    psletAlpha1_def]
  norm_num; field_simp [hω]; ring

private lemma sum_Icc3 (f : ℤ → ℝ) :
    ∑ z ∈ Finset.Icc (-((3 : ℕ) : ℤ)) (3 : ℕ), f z =
      f (-3) + f (-2) + f (-1) + f 0 + f 1 + f 2 + f 3 := by
  rw [show Finset.Icc (-((3 : ℕ) : ℤ)) (3 : ℕ) = {-3, -2, -1, 0, 1, 2, 3} by decide]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; ring
private lemma sum_Icc6 (f : ℤ → ℝ) :
    ∑ z ∈ Finset.Icc (-((6 : ℕ) : ℤ)) (6 : ℕ), f z = f (-6) + f (-5) + f (-4) + f (-3) + f (-2) +
      f (-1) + f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [show Finset.Icc (-((6 : ℕ) : ℤ)) (6 : ℕ) =
    {-6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6} by decide]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; ring

private lemma psletKetR4_zero {ω : ℝ} (hω : ω ≠ 0) (e₁ e₂ e₃ e₄ d₁ d₂ d₃ d₄ d₅ d₆ : ℝ) (k : ℕ) :
    psletKetR4 ω e₁ e₂ e₃ e₄ d₁ d₂ d₃ d₄ d₅ d₆ k 0 =
      psletAlpha2 k ω e₁ e₂ e₃ e₄ d₁ d₂ d₃ d₄ d₅ d₆ := by
  set ψ₁ := psletKetPsi1 ω e₁ e₃ k; set ψ₂ := psletKetPsi2 ω e₁ e₂ e₃ e₄ k
  set ψ₃ := psletKetPsi3 ω e₁ e₂ e₃ e₄ d₁ d₃ d₅ k; set r₂ := psletKetR2 ω e₁ e₂ e₃ e₄ k
  set r₃ := psletKetR3 ω e₁ e₂ e₃ e₄ d₁ d₃ d₅ k; set α₁ := psletAlpha1 k ω e₁ e₂ e₃ e₄
  have hψ₁ : psletKetSupp 3 ψ₁ := ketSupp_psi1 ω e₁ e₃ k
  have hdot0 (u : ℤ → ℝ) : u 0 = ketDot k 0 psletKet0 u := by
    simp [ketDot, psletKet0_def, ketNormSq]
  have t1 : ketDot k 0 psletKet0 (psletKetOpV1 e₁ e₃ k ψ₃) =
      ketDot k 6 (psletKetOpV1 e₁ e₃ k ψ₁) ψ₂ +
      ketDot k 3 ψ₁ (psletKetOpV2 e₂ e₄ k ψ₁ - α₁ • ψ₁) +
      ketDot k 3 ψ₁ (psletKetOpV3 d₁ d₃ d₅ k psletKet0) := by
    rw [← ketDot_opV1 k 0 e₁ e₃ psletKetSupp_zero ψ₃]
    have hs : ketDot k 3 (psletKetOpV1 e₁ e₃ k psletKet0) (-(psletKetRQ ω r₃)) =
        ketDot k 3 ψ₁ r₃ := by
      rw [show ketDot k 3 (psletKetOpV1 e₁ e₃ k psletKet0) (-(psletKetRQ ω r₃)) =
        -ketDot k 3 (psletKetOpV1 e₁ e₃ k psletKet0) (psletKetRQ ω r₃) by simp [ketDot], ketDot_rq]
      simp only [ψ₁, psletKetPsi1, psletKetR1, ketDot, Pi.neg_apply, neg_mul,
        Finset.sum_neg_distrib]
    change ketDot k 3 (psletKetOpV1 e₁ e₃ k psletKet0) (-(psletKetRQ ω r₃)) = _
    rw [hs]; change ketDot k 3 ψ₁ (psletKetOpV1 e₁ e₃ k ψ₂ +
      (psletKetOpV2 e₂ e₄ k ψ₁ - α₁ • ψ₁) + psletKetOpV3 d₁ d₃ d₅ k psletKet0) = _
    rw [ketDot_add_right, ketDot_add_right, ← ketDot_opV1 k 3 e₁ e₃ hψ₁ ψ₂]
  have t2 : ketDot k 0 psletKet0 (psletKetOpV2 e₂ e₄ k ψ₂ - α₁ • ψ₂) =
      ketDot k 6 (psletKetOpV2 e₂ e₄ k psletKet0) ψ₂ := by
    rw [ketDot_comm, ketDot_sub_left, ketDot_smul_left,
      show ketDot k 0 ψ₂ psletKet0 = 0 by simp [ketDot, psletKet0_def, ψ₂, psletKetPsi2,
        psletKetRQ_def],
      mul_zero, sub_zero, ketDot_comm, ← ketDot_opV2 k 0 e₂ e₄ psletKetSupp_zero ψ₂]
    exact (ketDot_mono (by omega : 4 ≤ 6) (ketSupp_opV2 e₂ e₄ psletKetSupp_zero)).symm
  have t3 : ketDot k 0 psletKet0 (psletKetOpV3 d₁ d₃ d₅ k ψ₁) =
      ketDot k 3 ψ₁ (psletKetOpV3 d₁ d₃ d₅ k psletKet0) := by
    rw [← ketDot_opV3 k 0 d₁ d₃ d₅ psletKetSupp_zero ψ₁, ketDot_comm,
      ketDot_mono (by omega : 3 ≤ 5) hψ₁]
  have t12 : ketDot k 6 (psletKetOpV1 e₁ e₃ k ψ₁) ψ₂ +
      ketDot k 6 (psletKetOpV2 e₂ e₄ k psletKet0) ψ₂ = -ketDot k 6 r₂ (psletKetRQ ω r₂) := by
    rw [← ketDot_add_left]; change ketDot k 6 r₂ (-(psletKetRQ ω r₂)) = _; simp [ketDot]
  rw [hdot0 (psletKetR4 _ _ _ _ _ _ _ _ _ _ _ _), psletKetR4, ketDot_add_right, ketDot_add_right,
    ketDot_add_right, t1, t2, t3]
  have hr4 : ketDot k 6 (psletKetOpV1 e₁ e₃ k ψ₁) ψ₂ +
      ketDot k 3 ψ₁ (psletKetOpV2 e₂ e₄ k ψ₁ - α₁ • ψ₁) +
      ketDot k 3 ψ₁ (psletKetOpV3 d₁ d₃ d₅ k psletKet0) +
      ketDot k 6 (psletKetOpV2 e₂ e₄ k psletKet0) ψ₂ +
      ketDot k 3 ψ₁ (psletKetOpV3 d₁ d₃ d₅ k psletKet0) +
      ketDot k 0 psletKet0 (psletKetOpV4 d₂ d₄ d₆ k psletKet0) =
      ketDot k 0 psletKet0 (psletKetOpV4 d₂ d₄ d₆ k psletKet0) +
        2 * ketDot k 3 ψ₁ (psletKetOpV3 d₁ d₃ d₅ k psletKet0) +
        ketDot k 3 ψ₁ (psletKetOpV2 e₂ e₄ k ψ₁ - α₁ • ψ₁) - ketDot k 6 r₂ (psletKetRQ ω r₂) := by
    linear_combination t12
  rw [hr4, ← hdot0]
  have hψ₁_ev : ∀ z : ℤ, z % 2 = 0 → ψ₁ z = 0 := fun z hz ↦ psletKetPsi1_odd ω e₁ e₃ k z (by omega)
  have hr₂_odd : ∀ z : ℤ, z % 2 ≠ 0 → r₂ z = 0 := psletKetR2_even ω e₁ e₂ e₃ e₄ k
  simp only [ketDot, sum_Icc3, sum_Icc6, hψ₁_ev (-2) (by decide), hψ₁_ev 0 (by decide),
    hψ₁_ev 2 (by decide), hr₂_odd (-5) (by decide), hr₂_odd (-3) (by decide),
    hr₂_odd (-1) (by decide), hr₂_odd 1 (by decide), hr₂_odd 3 (by decide),
    hr₂_odd 5 (by decide), zero_mul, add_zero]
  norm_num [ketNormSq, Finset.prod_range_succ, Finset.prod_range_zero]
  simp only [r₂, ψ₁, α₁, psletKetR2, psletKetOpV1, psletKetOpV2, psletKetOpV3, psletKetOpV4,
    psletKetRQ_def, psletKetPsi1_eq, psletAlpha1_def, psletAlpha2_def, Pi.add_apply,
    Function.iterate_succ_apply, Function.iterate_zero, id_eq, psletKetX_def, psletKet0_def]
  norm_num; field_simp [hω]; ring

private lemma psletKetEval_ode {ω : ℝ} (hω : 0 < ω) (k N : ℕ) (u : ℤ → ℝ) :
    Differentiable ℝ (psletKetEval ω k N u) ∧ Differentiable ℝ (deriv (psletKetEval ω k N u)) ∧
      ∀ x : ℝ, -deriv (deriv (psletKetEval ω k N u)) x +
          ((1 / 4) * ω ^ 2 * x ^ 2 - ((k : ℝ) + 1 / 2) * ω) * psletKetEval ω k N u x =
        psletKetEval ω k N (fun z ↦ (z : ℝ) * ω * u z) x := by
  have hd1 (n : ℕ) : Differentiable ℝ (psletBasis ω n) := by
    rw [show psletBasis ω n = Real.harmonicOscillatorEigenfun (ω ^ 2 / 4) n from
      funext (psletBasis_def ω n)]
    exact (Real.contDiff_harmonicOscillatorEigenfun (ω ^ 2 / 4) n).differentiable (by simp)
  have hd2 (n : ℕ) : Differentiable ℝ (deriv (psletBasis ω n)) := by
    rw [show psletBasis ω n = Real.harmonicOscillatorEigenfun (ω ^ 2 / 4) n from
      funext (psletBasis_def ω n)]
    exact (contDiff_succ_iff_deriv.mp ((Real.contDiff_harmonicOscillatorEigenfun
      (ω ^ 2 / 4) n).of_le (by simp : ((1 : ℕ∞) + 1 : WithTop ℕ∞) ≤ ⊤))).2.2.differentiable
      (by simp)
  have h_eq : psletKetEval ω k N u = fun y ↦ ∑ z ∈ Finset.Icc (-(N : ℤ)) N,
      (u z * psletKetScale k z) * psletBasis ω ((k : ℤ) + z).toNat y := funext fun y ↦ by
    rw [psletKetEval_def]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [psletKetBasis_def]; ring
  have hdiff1 : Differentiable ℝ (psletKetEval ω k N u) := fun x ↦ by
    rw [h_eq]
    exact DifferentiableAt.fun_sum fun z _ ↦ (hd1 _ x).const_mul _
  have hder1 : deriv (psletKetEval ω k N u) = fun x ↦
      ∑ z ∈ Finset.Icc (-(N : ℤ)) N,
        (u z * psletKetScale k z) * deriv (psletBasis ω ((k : ℤ) + z).toNat) x := by
    ext x
    rw [h_eq, deriv_fun_sum fun z _ ↦ (hd1 _ x).const_mul _]
    exact Finset.sum_congr rfl fun z _ ↦ deriv_const_mul _ (hd1 _ x)
  refine ⟨hdiff1,
    by rw [hder1]; exact fun x ↦ DifferentiableAt.fun_sum fun z _ ↦ (hd2 _ x).const_mul _,
    fun x ↦ ?_⟩
  rw [hder1, deriv_fun_sum fun z _ ↦ (hd2 _ x).const_mul _]
  simp only [psletKetEval_def, psletKetBasis_def, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_; rw [deriv_const_mul _ (hd2 _ x)]
  by_cases hkz : (k : ℤ) + z < 0
  · simp [psletKetScale_neg_eq_zero hkz]
  · have hode := psletBasis_ode hω ((k : ℤ) + z).toNat x
    rw [show ((((k : ℤ) + z).toNat : ℕ) : ℝ) = (k : ℝ) + z by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ (k : ℤ) + z)] at hode
    linear_combination (u z * psletKetScale k z) * hode

private lemma pow_smul_ketEval {ω : ℝ} (hω : 0 < ω) (j M k : ℕ) {N : ℕ} {u : ℤ → ℝ}
    (hu : psletKetSupp N u) (hM : N + j ≤ M) (c x : ℝ) :
    c * x ^ j * psletKetEval ω k N u x =
      psletE ω j c * psletKetEval ω k M ((psletKetX k)^[j] u) x := by
  have hs : Real.sqrt ω ^ j = ω ^ ((j : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (ω ^ (1 / 2 : ℝ)) j, ← Real.rpow_mul hω.le]; ring_nf
  rw [show c * x ^ j = psletE ω j c * (Real.sqrt ω * x) ^ j by
    rw [psletE_def, mul_pow, hs]; field_simp [(Real.rpow_pos_of_pos hω _).ne'], mul_assoc,
    pow_mul_psletKetEval hω j hu x, psletKetEval_mono hM (psletKetSupp_x_iter j hu)]

private lemma psletKetEval_add (ω : ℝ) (k N : ℕ) (u v : ℤ → ℝ) (x : ℝ) :
    psletKetEval ω k N u x + psletKetEval ω k N v x = psletKetEval ω k N (u + v) x := by
  simp only [psletKetEval_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]
private lemma psletKetEval_sub (ω : ℝ) (k N : ℕ) (u v : ℤ → ℝ) (x : ℝ) :
    psletKetEval ω k N u x - psletKetEval ω k N v x = psletKetEval ω k N (u - v) x := by
  simp only [psletKetEval_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
private lemma psletKetEval_smul (ω : ℝ) (k N : ℕ) (c : ℝ) (u : ℤ → ℝ) (x : ℝ) :
    c * psletKetEval ω k N u x = psletKetEval ω k N (c • u) x := by
  simp only [psletKetEval_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma psletV1_mul_eval {ω : ℝ} (hω : 0 < ω) {k N : ℕ} {u : ℤ → ℝ} (hu : psletKetSupp N u)
    (ε₁ ε₃ x : ℝ) : psletV1 ε₁ ε₃ x * psletKetEval ω k N u x =
      psletKetEval ω k (N + 3) (psletKetOpV1 (psletE ω 1 ε₁) (psletE ω 3 ε₃) k u) x := by
  have h1 := pow_smul_ketEval hω 1 (N + 3) k hu (by omega) ε₁ x
  simp only [pow_one, Function.iterate_one] at h1
  rw [psletV1, add_mul, h1, pow_smul_ketEval hω 3 (N + 3) k hu (by omega), psletKetEval_smul,
    psletKetEval_smul, psletKetEval_add]; rfl
private lemma psletV2_mul_eval {ω : ℝ} (hω : 0 < ω) {k N : ℕ} {u : ℤ → ℝ} (hu : psletKetSupp N u)
    (ε₂ ε₄ x : ℝ) : psletV2 ε₂ ε₄ x * psletKetEval ω k N u x =
      psletKetEval ω k (N + 4) (psletKetOpV2 (psletE ω 2 ε₂) (psletE ω 4 ε₄) k u) x := by
  rw [psletV2, add_mul, pow_smul_ketEval hω 2 (N + 4) k hu (by omega),
    pow_smul_ketEval hω 4 (N + 4) k hu (by omega), psletKetEval_smul, psletKetEval_smul,
    psletKetEval_add]; rfl
private lemma psletV3_mul_eval {ω : ℝ} (hω : 0 < ω) {k N : ℕ} {u : ℤ → ℝ} (hu : psletKetSupp N u)
    (δ₁ δ₃ δ₅ x : ℝ) : psletV3 δ₁ δ₃ δ₅ x * psletKetEval ω k N u x = psletKetEval ω k (N + 5)
      (psletKetOpV3 (psletD ω 1 δ₁) (psletD ω 3 δ₃) (psletD ω 5 δ₅) k u) x := by
  have h1 := pow_smul_ketEval hω 1 (N + 5) k hu (by omega) δ₁ x
  simp only [pow_one, Function.iterate_one] at h1
  rw [psletV3, add_mul, add_mul, h1, pow_smul_ketEval hω 3 (N + 5) k hu (by omega),
    pow_smul_ketEval hω 5 (N + 5) k hu (by omega), psletKetEval_smul, psletKetEval_smul,
    psletKetEval_smul, psletKetEval_add, psletKetEval_add]
  congr 1; ext z; simp [psletKetOpV3, psletE_def, psletD_def]
private lemma psletV4_mul_eval {ω : ℝ} (hω : 0 < ω) {k N : ℕ} {u : ℤ → ℝ} (hu : psletKetSupp N u)
    (δ₂ δ₄ δ₆ x : ℝ) : psletV4 δ₂ δ₄ δ₆ x * psletKetEval ω k N u x = psletKetEval ω k (N + 6)
      (psletKetOpV4 (psletD ω 2 δ₂) (psletD ω 4 δ₄) (psletD ω 6 δ₆) k u) x := by
  rw [psletV4, add_mul, add_mul, pow_smul_ketEval hω 2 (N + 6) k hu (by omega),
    pow_smul_ketEval hω 4 (N + 6) k hu (by omega), pow_smul_ketEval hω 6 (N + 6) k hu (by omega),
    psletKetEval_smul, psletKetEval_smul, psletKetEval_smul, psletKetEval_add,
    psletKetEval_add]
  congr 1; ext z; simp [psletKetOpV4, psletE_def, psletD_def]

private lemma pslet_res1_eq {ω : ℝ} (hω : 0 < ω) (ε₁ ε₃ : ℝ) (k : ℕ) (x : ℝ) :
    psletV1 ε₁ ε₃ x * psletKetEval ω k 0 psletKet0 x =
      psletKetEval ω k 3 (psletKetR1 (psletE ω 1 ε₁) (psletE ω 3 ε₃) k) x := by
  rw [psletKetR1]; simpa [Nat.zero_add] using psletV1_mul_eval hω psletKetSupp_zero ε₁ ε₃ x
private lemma pslet_res2_eq {ω : ℝ} (hω : 0 < ω) (ε₁ ε₂ ε₃ ε₄ : ℝ) (k : ℕ) (x : ℝ) :
    psletV2 ε₂ ε₄ x * psletKetEval ω k 0 psletKet0 x +
        psletV1 ε₁ ε₃ x * psletKetEval ω k 3 (psletKetPsi1 ω (psletE ω 1 ε₁) (psletE ω 3 ε₃) k) x =
      psletKetEval ω k 6 (psletKetR2 ω (psletE ω 1 ε₁) (psletE ω 2 ε₂)
        (psletE ω 3 ε₃) (psletE ω 4 ε₄) k) x := by
  rw [psletV2_mul_eval hω psletKetSupp_zero, psletV1_mul_eval hω (ketSupp_psi1 _ _ _ _),
    Nat.zero_add, ← psletKetEval_mono (by omega : 4 ≤ 6) (ketSupp_opV2 _ _ psletKetSupp_zero),
    psletKetEval_add]
  congr 1; exact add_comm _ _
private lemma pslet_res3_eq {ω : ℝ} (hω : 0 < ω) (ε₁ ε₂ ε₃ ε₄ δ₁ δ₃ δ₅ : ℝ) (k : ℕ) (x : ℝ) :
    psletV3 δ₁ δ₃ δ₅ x * psletKetEval ω k 0 psletKet0 x +
        (psletV2 ε₂ ε₄ x - psletAlpha1 k ω (psletE ω 1 ε₁) (psletE ω 2 ε₂)
          (psletE ω 3 ε₃) (psletE ω 4 ε₄)) *
          psletKetEval ω k 3 (psletKetPsi1 ω (psletE ω 1 ε₁) (psletE ω 3 ε₃) k) x +
        psletV1 ε₁ ε₃ x * psletKetEval ω k 6 (psletKetPsi2 ω (psletE ω 1 ε₁) (psletE ω 2 ε₂)
          (psletE ω 3 ε₃) (psletE ω 4 ε₄) k) x =
      psletKetEval ω k 9 (psletKetR3 ω (psletE ω 1 ε₁) (psletE ω 2 ε₂) (psletE ω 3 ε₃)
        (psletE ω 4 ε₄) (psletD ω 1 δ₁) (psletD ω 3 δ₃) (psletD ω 5 δ₅) k) x := by
  rw [sub_mul, psletV3_mul_eval hω psletKetSupp_zero, psletV2_mul_eval hω (ketSupp_psi1 _ _ _ _),
    psletV1_mul_eval hω (ketSupp_psi2 _ _ _ _ _ _), Nat.zero_add,
    ← psletKetEval_mono (by omega : 5 ≤ 9) (ketSupp_opV3 _ _ _ psletKetSupp_zero),
    ← psletKetEval_mono (by omega : 7 ≤ 9) (ketSupp_opV2 _ _ (ketSupp_psi1 _ _ _ _)),
    ← psletKetEval_mono (by omega : 3 ≤ 9) (ketSupp_psi1 _ _ _ _),
    psletKetEval_smul, psletKetEval_sub, psletKetEval_add, psletKetEval_add]
  congr 1; ext z; simp [psletKetR3]; ring
private lemma pslet_res4_eq {ω : ℝ} (hω : 0 < ω) (ε₁ ε₂ ε₃ ε₄ δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ : ℝ)
    (k : ℕ) (x : ℝ) :
    psletV4 δ₂ δ₄ δ₆ x * psletKetEval ω k 0 psletKet0 x + psletV3 δ₁ δ₃ δ₅ x *
          psletKetEval ω k 3 (psletKetPsi1 ω (psletE ω 1 ε₁) (psletE ω 3 ε₃) k) x +
        (psletV2 ε₂ ε₄ x - psletAlpha1 k ω (psletE ω 1 ε₁) (psletE ω 2 ε₂)
          (psletE ω 3 ε₃) (psletE ω 4 ε₄)) * psletKetEval ω k 6
          (psletKetPsi2 ω (psletE ω 1 ε₁) (psletE ω 2 ε₂) (psletE ω 3 ε₃) (psletE ω 4 ε₄) k) x +
        psletV1 ε₁ ε₃ x * psletKetEval ω k 9 (psletKetPsi3 ω (psletE ω 1 ε₁) (psletE ω 2 ε₂)
          (psletE ω 3 ε₃) (psletE ω 4 ε₄) (psletD ω 1 δ₁) (psletD ω 3 δ₃) (psletD ω 5 δ₅) k) x =
      psletKetEval ω k 12 (psletKetR4 ω (psletE ω 1 ε₁) (psletE ω 2 ε₂) (psletE ω 3 ε₃)
        (psletE ω 4 ε₄) (psletD ω 1 δ₁) (psletD ω 2 δ₂) (psletD ω 3 δ₃) (psletD ω 4 δ₄)
        (psletD ω 5 δ₅) (psletD ω 6 δ₆) k) x := by
  rw [sub_mul, psletV4_mul_eval hω psletKetSupp_zero, psletV3_mul_eval hω (ketSupp_psi1 _ _ _ _),
    psletV2_mul_eval hω (ketSupp_psi2 _ _ _ _ _ _),
    psletV1_mul_eval hω (ketSupp_psi3 _ _ _ _ _ _ _ _ _), Nat.zero_add,
    ← psletKetEval_mono (by omega : 6 ≤ 12) (ketSupp_opV4 _ _ _ psletKetSupp_zero),
    ← psletKetEval_mono (by omega : 8 ≤ 12) (ketSupp_opV3 _ _ _ (ketSupp_psi1 _ _ _ _)),
    ← psletKetEval_mono (by omega : 10 ≤ 12) (ketSupp_opV2 _ _ (ketSupp_psi2 _ _ _ _ _ _)),
    ← psletKetEval_mono (by omega : 6 ≤ 12) (ketSupp_psi2 _ _ _ _ _ _),
    psletKetEval_smul, psletKetEval_sub, psletKetEval_add, psletKetEval_add, psletKetEval_add]
  congr 1; ext z; simp [psletKetR4]; ring

/-- Each Rayleigh–Schrödinger correction `ψ_k^(j)` (`j = 1..4`) is orthogonal to `w_k`. -/
theorem psletPert_orth {ω : ℝ} (hω : 0 < ω) (ε₁ ε₂ ε₃ ε₄ δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ : ℝ) (k : ℕ) :
    let e₁ := psletE ω 1 ε₁; let e₂ := psletE ω 2 ε₂
    let e₃ := psletE ω 3 ε₃; let e₄ := psletE ω 4 ε₄
    let d₁ := psletD ω 1 δ₁; let d₃ := psletD ω 3 δ₃; let d₅ := psletD ω 5 δ₅
    let d₂ := psletD ω 2 δ₂; let d₄ := psletD ω 4 δ₄; let d₆ := psletD ω 6 δ₆
    (∫ x : ℝ, psletBasis ω k x * psletKetEval ω k 3 (psletKetPsi1 ω e₁ e₃ k) x = 0) ∧
      (∫ x : ℝ, psletBasis ω k x * psletKetEval ω k 6 (psletKetPsi2 ω e₁ e₂ e₃ e₄ k) x = 0) ∧
      (∫ x : ℝ, psletBasis ω k x *
        psletKetEval ω k 9 (psletKetPsi3 ω e₁ e₂ e₃ e₄ d₁ d₃ d₅ k) x = 0) ∧
      (∫ x : ℝ, psletBasis ω k x *
        psletKetEval ω k 12 (psletKetPsi4 ω e₁ e₂ e₃ e₄ d₁ d₂ d₃ d₄ d₅ d₆ k) x = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [integral_psletBasis_mul_psletKetEval hω]
    simp [psletKetPsi1, psletKetPsi2, psletKetPsi3, psletKetPsi4, psletKetRQ_def]

/-- Exact 1st–4th-order Rayleigh–Schrödinger energy shifts: `0`, `α₁`, `0`, and `α₂`. -/
theorem psletPert_energy {ω : ℝ} (hω : 0 < ω) (ε₁ ε₂ ε₃ ε₄ δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ : ℝ) (k : ℕ) :
    let e₁ := psletE ω 1 ε₁; let e₂ := psletE ω 2 ε₂
    let e₃ := psletE ω 3 ε₃; let e₄ := psletE ω 4 ε₄
    let d₁ := psletD ω 1 δ₁; let d₂ := psletD ω 2 δ₂; let d₃ := psletD ω 3 δ₃
    let d₄ := psletD ω 4 δ₄; let d₅ := psletD ω 5 δ₅; let d₆ := psletD ω 6 δ₆
    let ψ₀ := psletBasis ω k
    let ψ₁ := psletKetEval ω k 3 (psletKetPsi1 ω e₁ e₃ k)
    let ψ₂ := psletKetEval ω k 6 (psletKetPsi2 ω e₁ e₂ e₃ e₄ k)
    let ψ₃ := psletKetEval ω k 9 (psletKetPsi3 ω e₁ e₂ e₃ e₄ d₁ d₃ d₅ k)
    (∫ x : ℝ, ψ₀ x * (psletV1 ε₁ ε₃ x * ψ₀ x) = 0) ∧
      (∫ x : ℝ, ψ₀ x * (psletV2 ε₂ ε₄ x * ψ₀ x + psletV1 ε₁ ε₃ x * ψ₁ x) =
        psletAlpha1 k ω e₁ e₂ e₃ e₄) ∧
      (∫ x : ℝ, ψ₀ x * (psletV3 δ₁ δ₃ δ₅ x * ψ₀ x + psletV2 ε₂ ε₄ x * ψ₁ x +
        psletV1 ε₁ ε₃ x * ψ₂ x) = 0) ∧
      (∫ x : ℝ, ψ₀ x * (psletV4 δ₂ δ₄ δ₆ x * ψ₀ x + psletV3 δ₁ δ₃ δ₅ x * ψ₁ x +
        psletV2 ε₂ ε₄ x * ψ₂ x + psletV1 ε₁ ε₃ x * ψ₃ x) =
        psletAlpha2 k ω e₁ e₂ e₃ e₄ d₁ d₂ d₃ d₄ d₅ d₆) := by
  dsimp only
  set e₁ := psletE ω 1 ε₁; set e₂ := psletE ω 2 ε₂; set e₃ := psletE ω 3 ε₃; set e₄ := psletE ω 4 ε₄
  set d₁ := psletD ω 1 δ₁; set d₂ := psletD ω 2 δ₂; set d₃ := psletD ω 3 δ₃
  set d₄ := psletD ω 4 δ₄; set d₅ := psletD ω 5 δ₅; set d₆ := psletD ω 6 δ₆
  set α₁ := psletAlpha1 k ω e₁ e₂ e₃ e₄
  set ψ₁ := psletKetEval ω k 3 (psletKetPsi1 ω e₁ e₃ k)
  set ψ₂ := psletKetEval ω k 6 (psletKetPsi2 ω e₁ e₂ e₃ e₄ k)
  set ψ₃ := psletKetEval ω k 9 (psletKetPsi3 ω e₁ e₂ e₃ e₄ d₁ d₃ d₅ k)
  have hs0 : ∀ x, psletBasis ω k x = psletKetEval ω k 0 psletKet0 x := fun x ↦ by
    simp [psletKetEval_def, psletKetBasis_def, psletKet0_def, psletKetScale_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp_rw [hs0 _ ▸ pslet_res1_eq hω ε₁ ε₃ k _, integral_psletBasis_mul_psletKetEval hω]
    exact psletKetR1_odd _ _ k 0 (by decide)
  · simp_rw [ψ₁, e₁, e₃, hs0 _ ▸ pslet_res2_eq hω ε₁ ε₂ ε₃ ε₄ k _,
      integral_psletBasis_mul_psletKetEval hω]
    exact psletKetR2_zero hω.ne' _ _ _ _ k
  · have hf (x : ℝ) : psletV3 δ₁ δ₃ δ₅ x * psletBasis ω k x + psletV2 ε₂ ε₄ x * ψ₁ x +
        psletV1 ε₁ ε₃ x * ψ₂ x = psletKetEval ω k 9
          (psletKetR3 ω e₁ e₂ e₃ e₄ d₁ d₃ d₅ k + α₁ • psletKetPsi1 ω e₁ e₃ k) x := by
      have hr := pslet_res3_eq hω ε₁ ε₂ ε₃ ε₄ δ₁ δ₃ δ₅ k x; rw [← hs0 x] at hr
      have hm := psletKetEval_mono (ω := ω) (k := k) (by omega : 3 ≤ 9) (ketSupp_psi1 ω e₁ e₃ k) x
      rw [← psletKetEval_add, ← psletKetEval_smul]; linear_combination hr - α₁ * hm
    simp_rw [hf, integral_psletBasis_mul_psletKetEval hω, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      psletKetR3_odd ω _ _ _ _ _ _ _ k 0 (by decide), psletKetPsi1_odd ω _ _ k 0 (by decide),
      mul_zero, add_zero]
  · have hf (x : ℝ) : psletV4 δ₂ δ₄ δ₆ x * psletBasis ω k x + psletV3 δ₁ δ₃ δ₅ x * ψ₁ x +
        psletV2 ε₂ ε₄ x * ψ₂ x + psletV1 ε₁ ε₃ x * ψ₃ x = psletKetEval ω k 12
          (psletKetR4 ω e₁ e₂ e₃ e₄ d₁ d₂ d₃ d₄ d₅ d₆ k + α₁ • psletKetPsi2 ω e₁ e₂ e₃ e₄ k) x := by
      have hr := pslet_res4_eq hω ε₁ ε₂ ε₃ ε₄ δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ k x; rw [← hs0 x] at hr
      have hm := psletKetEval_mono (ω := ω) (k := k) (by omega : 6 ≤ 12)
        (ketSupp_psi2 ω e₁ e₂ e₃ e₄ k) x
      rw [← psletKetEval_add, ← psletKetEval_smul]; linear_combination hr - α₁ * hm
    simp_rw [hf, integral_psletBasis_mul_psletKetEval hω, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      psletKetR4_zero hω.ne', show psletKetPsi2 ω e₁ e₂ e₃ e₄ k 0 = 0 by
        simp [psletKetPsi2, psletKetRQ_def], mul_zero, add_zero]

private lemma psletKet_ode_coeff {ω : ℝ} (hω : 0 < ω) (k N : ℕ) (r : ℤ → ℝ) (c0 : ℝ)
    (hc0 : r 0 = c0) (x : ℝ) :
    -deriv (deriv (psletKetEval ω k N (-(psletKetRQ ω r)))) x +
        ((1 / 4) * ω ^ 2 * x ^ 2 - ((k : ℝ) + 1 / 2) * ω) *
          psletKetEval ω k N (-(psletKetRQ ω r)) x +
        psletKetEval ω k N r x - c0 * psletKetEval ω k N psletKet0 x = 0 := by
  rw [(psletKetEval_ode hω k N _).2.2 x, add_sub_assoc, psletKetEval_smul, psletKetEval_sub,
    psletKetEval_add]
  simp only [psletKetEval_def]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  have hz : ((fun z : ℤ ↦ (z : ℝ) * ω * (-(psletKetRQ ω r)) z) + (r - c0 • psletKet0)) z =
      0 := by
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, psletKetRQ_def,
      psletKet0_def]; split_ifs with hz0
    · subst hz0; simp [hc0]
    · field_simp [hω.ne', hz0]; ring
  rw [hz, zero_mul]

private lemma deriv_lin5 {f₀ f₁ f₂ f₃ f₄ : ℝ → ℝ} (c₁ c₂ c₃ c₄ x : ℝ) (h0 : Differentiable ℝ f₀)
    (h1 : Differentiable ℝ f₁) (h2 : Differentiable ℝ f₂) (h3 : Differentiable ℝ f₃)
    (h4 : Differentiable ℝ f₄) :
    deriv (fun y ↦ f₀ y + c₁ * f₁ y + c₂ * f₂ y + c₃ * f₃ y + c₄ * f₄ y) x =
      deriv f₀ x + c₁ * deriv f₁ x + c₂ * deriv f₂ x + c₃ * deriv f₃ x + c₄ * deriv f₄ x :=
  ((((h0 x).hasDerivAt.add ((h1 x).hasDerivAt.const_mul c₁)).add
    ((h2 x).hasDerivAt.const_mul c₂)).add ((h3 x).hasDerivAt.const_mul c₃)).add
    ((h4 x).hasDerivAt.const_mul c₄) |>.deriv

/-- Fourth-order eigenvalue residual for `psletPertState`: the coefficients of `t⁰..t⁴` vanish
identically on `ℝ`, leaving an `O(t⁵)` remainder as `t → 0`. -/
theorem psletPert_ode_residual {ω : ℝ} (hω : 0 < ω) (ε₀ ε₁ ε₂ ε₃ ε₄ δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ : ℝ)
    (k : ℕ) (x : ℝ) :
    let e₁ := psletE ω 1 ε₁; let e₂ := psletE ω 2 ε₂
    let e₃ := psletE ω 3 ε₃; let e₄ := psletE ω 4 ε₄
    let d₁ := psletD ω 1 δ₁; let d₂ := psletD ω 2 δ₂; let d₃ := psletD ω 3 δ₃
    let d₄ := psletD ω 4 δ₄; let d₅ := psletD ω 5 δ₅; let d₆ := psletD ω 6 δ₆
    let α₁ := psletAlpha1 k ω e₁ e₂ e₃ e₄; let α₂ := psletAlpha2 k ω e₁ e₂ e₃ e₄ d₁ d₂ d₃ d₄ d₅ d₆
    let ψ := psletPertState ω ε₁ ε₂ ε₃ ε₄ δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ k
    (fun t : ℝ ↦
      -deriv (deriv (ψ t)) x +
        ((1 / 4) * ω ^ 2 * x ^ 2 + ε₀ + t * psletV1 ε₁ ε₃ x + t ^ 2 * psletV2 ε₂ ε₄ x +
          t ^ 3 * psletV3 δ₁ δ₃ δ₅ x + t ^ 4 * psletV4 δ₂ δ₄ δ₆ x) * ψ t x -
        (ε₀ + ((k : ℝ) + 1 / 2) * ω + t ^ 2 * α₁ + t ^ 4 * α₂) * ψ t x)
      =O[𝓝 0] (fun t ↦ t ^ 5) := by
  dsimp only
  set e₁ := psletE ω 1 ε₁; set e₂ := psletE ω 2 ε₂; set e₃ := psletE ω 3 ε₃; set e₄ := psletE ω 4 ε₄
  set d₁ := psletD ω 1 δ₁; set d₂ := psletD ω 2 δ₂; set d₃ := psletD ω 3 δ₃
  set d₄ := psletD ω 4 δ₄; set d₅ := psletD ω 5 δ₅; set d₆ := psletD ω 6 δ₆
  set α₁ := psletAlpha1 k ω e₁ e₂ e₃ e₄; set α₂ := psletAlpha2 k ω e₁ e₂ e₃ e₄ d₁ d₂ d₃ d₄ d₅ d₆
  set ψ₀ := psletKetEval ω k 0 psletKet0; set ψ₁ := psletKetEval ω k 3 (psletKetPsi1 ω e₁ e₃ k)
  set ψ₂ := psletKetEval ω k 6 (psletKetPsi2 ω e₁ e₂ e₃ e₄ k)
  set ψ₃ := psletKetEval ω k 9 (psletKetPsi3 ω e₁ e₂ e₃ e₄ d₁ d₃ d₅ k)
  set ψ₄ := psletKetEval ω k 12 (psletKetPsi4 ω e₁ e₂ e₃ e₄ d₁ d₂ d₃ d₄ d₅ d₆ k)
  have hs0 : psletBasis ω k = ψ₀ := by
    ext y; simp [ψ₀, psletKetEval_def, psletKetBasis_def, psletKet0_def, psletKetScale_def]
  obtain ⟨h0d1, h0d2, h0ode⟩ := psletKetEval_ode hω k 0 psletKet0
  obtain ⟨h1d1, h1d2, _⟩ := psletKetEval_ode hω k 3 (psletKetPsi1 ω e₁ e₃ k)
  obtain ⟨h2d1, h2d2, _⟩ := psletKetEval_ode hω k 6 (psletKetPsi2 ω e₁ e₂ e₃ e₄ k)
  obtain ⟨h3d1, h3d2, _⟩ := psletKetEval_ode hω k 9 (psletKetPsi3 ω e₁ e₂ e₃ e₄ d₁ d₃ d₅ k)
  obtain ⟨h4d1, h4d2, _⟩ :=
    psletKetEval_ode hω k 12 (psletKetPsi4 ω e₁ e₂ e₃ e₄ d₁ d₂ d₃ d₄ d₅ d₆ k)
  have hc0 :
      -deriv (deriv ψ₀) x + ((1 / 4) * ω ^ 2 * x ^ 2 - ((k : ℝ) + 1 / 2) * ω) * ψ₀ x = 0 := by
    rw [h0ode x]; simp [psletKetEval_def, psletKet0_def]
  have hc1 : -deriv (deriv ψ₁) x + ((1 / 4) * ω ^ 2 * x ^ 2 - ((k : ℝ) + 1 / 2) * ω) * ψ₁ x +
      psletV1 ε₁ ε₃ x * ψ₀ x = 0 := by
    have h :=
      psletKet_ode_coeff hω k 3 (psletKetR1 e₁ e₃ k) 0 (psletKetR1_odd e₁ e₃ k 0 (by decide)) x
    rw [zero_mul, sub_zero, ← pslet_res1_eq hω] at h; exact h
  have hc2 : -deriv (deriv ψ₂) x + ((1 / 4) * ω ^ 2 * x ^ 2 - ((k : ℝ) + 1 / 2) * ω) * ψ₂ x +
      psletV1 ε₁ ε₃ x * ψ₁ x + (psletV2 ε₂ ε₄ x - α₁) * ψ₀ x = 0 := by
    have h := psletKet_ode_coeff hω k 6 (psletKetR2 ω e₁ e₂ e₃ e₄ k) α₁
      (psletKetR2_zero hω.ne' e₁ e₂ e₃ e₄ k) x
    rw [← pslet_res2_eq hω, psletKetEval_mono (by omega : 0 ≤ 6) psletKetSupp_zero] at h
    dsimp only [ψ₂, psletKetPsi2]; linear_combination h
  have hc3 : -deriv (deriv ψ₃) x + ((1 / 4) * ω ^ 2 * x ^ 2 - ((k : ℝ) + 1 / 2) * ω) * ψ₃ x +
      psletV1 ε₁ ε₃ x * ψ₂ x + (psletV2 ε₂ ε₄ x - α₁) * ψ₁ x + psletV3 δ₁ δ₃ δ₅ x * ψ₀ x = 0 := by
    have h := psletKet_ode_coeff hω k 9 (psletKetR3 ω e₁ e₂ e₃ e₄ d₁ d₃ d₅ k) 0
      (psletKetR3_odd ω e₁ e₂ e₃ e₄ d₁ d₃ d₅ k 0 (by decide)) x
    rw [zero_mul, sub_zero, ← pslet_res3_eq hω] at h
    dsimp only [ψ₃, psletKetPsi3]; linear_combination h
  have hc4 : -deriv (deriv ψ₄) x + ((1 / 4) * ω ^ 2 * x ^ 2 - ((k : ℝ) + 1 / 2) * ω) * ψ₄ x +
      psletV1 ε₁ ε₃ x * ψ₃ x + (psletV2 ε₂ ε₄ x - α₁) * ψ₂ x + psletV3 δ₁ δ₃ δ₅ x * ψ₁ x +
      (psletV4 δ₂ δ₄ δ₆ x - α₂) * ψ₀ x = 0 := by
    have h := psletKet_ode_coeff hω k 12 (psletKetR4 ω e₁ e₂ e₃ e₄ d₁ d₂ d₃ d₄ d₅ d₆ k) α₂
      (psletKetR4_zero hω.ne' _ _ _ _ _ _ _ _ _ _ k) x
    rw [← pslet_res4_eq hω, psletKetEval_mono (by omega : 0 ≤ 12) psletKetSupp_zero] at h
    dsimp only [ψ₄, psletKetPsi4]; linear_combination h
  have hderiv (t : ℝ) : deriv (deriv (psletPertState ω ε₁ ε₂ ε₃ ε₄ δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ k t)) x =
      deriv (deriv ψ₀) x + t * deriv (deriv ψ₁) x + t ^ 2 * deriv (deriv ψ₂) x +
        t ^ 3 * deriv (deriv ψ₃) x + t ^ 4 * deriv (deriv ψ₄) x := by
    have hfn : psletPertState ω ε₁ ε₂ ε₃ ε₄ δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ k t =
        fun y ↦ ψ₀ y + t * ψ₁ y + t ^ 2 * ψ₂ y + t ^ 3 * ψ₃ y + t ^ 4 * ψ₄ y := by
      ext y; simp [psletPertState, hs0, ψ₀, ψ₁, ψ₂, ψ₃, ψ₄, e₁, e₂, e₃, e₄, d₁, d₂, d₃, d₄, d₅, d₆]
    rw [hfn, show deriv (fun y ↦ ψ₀ y + t * ψ₁ y + t ^ 2 * ψ₂ y + t ^ 3 * ψ₃ y + t ^ 4 * ψ₄ y) =
      fun y ↦ deriv ψ₀ y + t * deriv ψ₁ y + t ^ 2 * deriv ψ₂ y + t ^ 3 * deriv ψ₃ y +
        t ^ 4 * deriv ψ₄ y from funext fun y ↦ deriv_lin5 _ _ _ _ y h0d1 h1d1 h2d1 h3d1 h4d1]
    exact deriv_lin5 _ _ _ _ x h0d2 h1d2 h2d2 h3d2 h4d2
  let c₀ := psletV1 ε₁ ε₃ x * ψ₄ x + psletV2 ε₂ ε₄ x * ψ₃ x + psletV3 δ₁ δ₃ δ₅ x * ψ₂ x +
    psletV4 δ₂ δ₄ δ₆ x * ψ₁ x - α₁ * ψ₃ x - α₂ * ψ₁ x
  let c₁ := psletV2 ε₂ ε₄ x * ψ₄ x + psletV3 δ₁ δ₃ δ₅ x * ψ₃ x + psletV4 δ₂ δ₄ δ₆ x * ψ₂ x -
    α₁ * ψ₄ x - α₂ * ψ₂ x
  let c₂ := psletV3 δ₁ δ₃ δ₅ x * ψ₄ x + psletV4 δ₂ δ₄ δ₆ x * ψ₃ x - α₂ * ψ₃ x
  let c₃ := psletV4 δ₂ δ₄ δ₆ x * ψ₄ x - α₂ * ψ₄ x
  have hpoly (t : ℝ) : -deriv (deriv (psletPertState ω ε₁ ε₂ ε₃ ε₄ δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ k t)) x +
      ((1 / 4) * ω ^ 2 * x ^ 2 + ε₀ + t * psletV1 ε₁ ε₃ x + t ^ 2 * psletV2 ε₂ ε₄ x +
        t ^ 3 * psletV3 δ₁ δ₃ δ₅ x + t ^ 4 * psletV4 δ₂ δ₄ δ₆ x) *
        psletPertState ω ε₁ ε₂ ε₃ ε₄ δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ k t x -
      (ε₀ + ((k : ℝ) + 1 / 2) * ω + t ^ 2 * α₁ + t ^ 4 * α₂) *
        psletPertState ω ε₁ ε₂ ε₃ ε₄ δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ k t x =
      t ^ 5 * (c₀ + t * c₁ + t ^ 2 * c₂ + t ^ 3 * c₃) := by
    rw [hderiv t, show psletPertState ω ε₁ ε₂ ε₃ ε₄ δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ k t x =
      ψ₀ x + t * ψ₁ x + t ^ 2 * ψ₂ x + t ^ 3 * ψ₃ x + t ^ 4 * ψ₄ x by
      simp [psletPertState, hs0, ψ₀, ψ₁, ψ₂, ψ₃, ψ₄, e₁, e₂, e₃, e₄, d₁, d₂, d₃, d₄, d₅, d₆]]
    linear_combination hc0 + t * hc1 + t ^ 2 * hc2 + t ^ 3 * hc3 + t ^ 4 * hc4
  simp_rw [hpoly]
  exact (isBigO_refl (fun t : ℝ ↦ t ^ 5) (𝓝 0)).mul
    ((by continuity : Continuous fun t : ℝ ↦
      c₀ + t * c₁ + t ^ 2 * c₂ + t ^ 3 * c₃).continuousAt.isBigO_one ℝ) |> fun h ↦ by simpa using h

end Papers.arxiv_2208_00171

end
