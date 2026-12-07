module

public import PaperLib.LinearAlgebra.QuantumInformation.Basic
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Papers.arxiv_2202_05006.KrylovDefs
public import Papers.arxiv_2202_05006.KrylovInfDefs

import PaperLib.LinearAlgebra.QuantumInformation.RobertsonSchrodinger
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas Hörnedal, Nicoletta Carabba,
   Apollonas S. Matsoukas-Roubeas, Adolfo del Campo, "Ultimate Speed Limits to the Growth of
   Operator Complexity", arXiv:2202.05006 (v2), https://arxiv.org/abs/2202.05006, DOI:
   https://doi.org/10.1038/s42005-022-00985-1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-!
# Dispersion Bound on Krylov Complexity

Formalization of the main theorem and Methods §1 of *Ultimate Speed Limits to the Growth of
Operator Complexity* (`arXiv:2202.05006v2`, `KCbound.tex:321–330, 431–478`): finite-dimensional
uncertainty relations (reusing `LinearPMap.robertson_schrodinger_uncertainty` and
`LinearPMap.heisenberg_uncertainty` in the unbounded case), $\langle \mathcal{L} \rangle_t = 0$
and $\Delta_t \mathcal{L} = b_1$, identities `commKL`, `anticommKL`, `DiracKL`, `resKL`,
`vanishing anticomm`, and `rate`, and the Krylov dispersion / Mandelstam–Tamm bounds.
-/

noncomputable section

open scoped ComplexConjugate InnerProductSpace LinearPMap
open Filter

namespace Papers.arxiv_2202_05006

public section

/-! ### 1. Finite-Dimensional Uncertainty Relations -/

/-- Finite-dimensional Robertson–Schrödinger uncertainty (`KCbound.tex:434`) for $\mathcal{K},
\mathcal{L}$ at `krylovStateFin D b hD t`. -/
theorem robertson_schrodinger_krylov_fin (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (t : ℝ) :
    QuantumInformation.covariance (complexityOpFin D) (liouvillianFin D b)
        (krylovStateFin D b hD t) ^ 2 +
      (1 / 4 : ℝ) * ‖⟪krylovStateFin D b hD t,
        QuantumInformation.commutatorOp (complexityOpFin D) (liouvillianFin D b)
          (krylovStateFin D b hD t)⟫_ℂ‖ ^ 2 ≤
      QuantumInformation.variance (complexityOpFin D) (krylovStateFin D b hD t) *
        QuantumInformation.variance (liouvillianFin D b) (krylovStateFin D b hD t) :=
  QuantumInformation.robertson_schrodinger_uncertainty
    (isNormalizedState_krylovStateFin D b hD t)
    (isSymmetric_complexityOpFin D) (isSymmetric_liouvillianFin D b)

/-- Finite-dimensional Heisenberg uncertainty (`KCbound.tex:322`) for $\mathcal{K}, \mathcal{L}$
at `krylovStateFin D b hD t`. -/
theorem dispersion_uncertainty_fin (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (t : ℝ) :
    (1 / 2 : ℝ) * ‖⟪krylovStateFin D b hD t,
        QuantumInformation.commutatorOp (complexityOpFin D) (liouvillianFin D b)
          (krylovStateFin D b hD t)⟫_ℂ‖ ≤
      QuantumInformation.stdDev (complexityOpFin D) (krylovStateFin D b hD t) *
        QuantumInformation.stdDev (liouvillianFin D b) (krylovStateFin D b hD t) :=
  QuantumInformation.heisenberg_stdDev_uncertainty
    (isSymmetric_complexityOpFin D) (isSymmetric_liouvillianFin D b)

/-! ### 2. Expectation Value and Dispersion of $\mathcal{L}$ along Evolution -/

/-- Along finite-dimensional Krylov evolution, $\langle \mathcal{O}(t) | \mathcal{L} |
\mathcal{O}(t) \rangle = 0$. -/
theorem inner_krylovStateFin_liouvillianFin_eq_zero (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (t : ℝ) :
    ⟪krylovStateFin D b hD t, liouvillianFin D b (krylovStateFin D b hD t)⟫_ℂ = 0 := by
  rw [krylovStateFin_def, ← evolveFin_comm_liouvillianFin, inner_evolveFin,
    liouvillianFin_ketFin]
  simp only [Nat.lt_irrefl, ↓reduceDIte, add_zero]
  split_ifs with h1
  · rw [inner_smul_right, inner_ketFin]
    have hne : (⟨0, hD⟩ : Fin D) ≠ ⟨1, h1⟩ := by simp [Fin.ext_iff]
    simp [hne]
  · simp

/-- Along finite-dimensional Krylov evolution, $\langle \mathcal{L} \rangle_t = 0$. -/
theorem expectationValue_liouvillianFin_eq_zero (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (t : ℝ) :
    QuantumInformation.expectationValue (liouvillianFin D b) (krylovStateFin D b hD t) = 0 := by
  rw [QuantumInformation.expectationValue_apply, inner_krylovStateFin_liouvillianFin_eq_zero,
    Complex.zero_re]

/-- Under `IsLanczosSeq (D : ℕ∞) b` and `0 < D`, $\|\mathcal{L} \mathcal{O}(t)\| = b_1$ for all
$t \in \mathbb{R}$ (including $D = 1$, where $b_1 = 0$). -/
theorem norm_liouvillianFin_krylovStateFin (D : ℕ) (b : ℕ → ℝ)
    (hb : IsLanczosSeq (D : ℕ∞) b) (hD : 0 < D) (t : ℝ) :
    ‖liouvillianFin D b (krylovStateFin D b hD t)‖ = b 1 := by
  rw [krylovStateFin_def, ← evolveFin_comm_liouvillianFin, norm_evolveFin,
    liouvillianFin_ketFin]
  simp only [Nat.lt_irrefl, ↓reduceDIte, add_zero]
  split_ifs with h1
  · have hket : ‖ketFin D ⟨1, h1⟩‖ = 1 :=
      (QuantumInformation.isNormalizedState_iff _).mp (isNormalizedState_ketFin D ⟨1, h1⟩)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb.b_nonneg 1), hket,
      mul_one]
  · have hD1 : (D : ℕ∞) ≤ (1 : ℕ∞) := by exact_mod_cast (by omega : D ≤ 1)
    rw [norm_zero, hb.b_ge_dim hD1]

/-- Along finite-dimensional Krylov evolution, $\mathrm{Var}_t(\mathcal{L}) = b_1^2$. -/
theorem variance_liouvillianFin_eq (D : ℕ) (b : ℕ → ℝ)
    (hb : IsLanczosSeq (D : ℕ∞) b) (hD : 0 < D) (t : ℝ) :
    QuantumInformation.variance (liouvillianFin D b) (krylovStateFin D b hD t) = b 1 ^ 2 := by
  rw [QuantumInformation.variance_apply, QuantumInformation.deviationOp_apply,
    expectationValue_liouvillianFin_eq_zero, Complex.ofReal_zero, zero_smul, sub_zero,
    norm_liouvillianFin_krylovStateFin D b hb hD t]

/-- Along finite-dimensional Krylov evolution, $\Delta_t \mathcal{L} = b_1$ (`KCbound.tex:322`). -/
theorem stdDev_liouvillianFin_eq (D : ℕ) (b : ℕ → ℝ)
    (hb : IsLanczosSeq (D : ℕ∞) b) (hD : 0 < D) (t : ℝ) :
    QuantumInformation.stdDev (liouvillianFin D b) (krylovStateFin D b hD t) = b 1 := by
  rw [QuantumInformation.stdDev_apply, QuantumInformation.deviationOp_apply,
    expectationValue_liouvillianFin_eq_zero, Complex.ofReal_zero, zero_smul, sub_zero,
    norm_liouvillianFin_krylovStateFin D b hb hD t]

private lemma conj_pow_I_mul_pow_I_add_one (n : ℕ) :
    starRingEnd ℂ (Complex.I ^ n) * Complex.I ^ (n + 1) = Complex.I := by
  rw [map_pow, Complex.conj_I, pow_succ, ← mul_assoc, ← mul_pow]; simp

private lemma conj_pow_I_mul_pow_I_sub_one {n : ℕ} (hn : 0 < n) :
    starRingEnd ℂ (Complex.I ^ n) * Complex.I ^ (n - 1) = -Complex.I := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_sub_one, map_pow, Complex.conj_I, pow_succ', mul_assoc, ← mul_pow]; simp

private lemma inner_stateOfAmpInf_liouvillianInf_term (b : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (t : ℝ)
    (hφ : Summable (fun n : ℕ ↦ φ n t ^ 2))
    (hψ : stateOfAmpInf φ t hφ ∈ (liouvillianInf b).domain) (n : ℕ) :
    ⟪stateOfAmpInf φ t hφ n, liouvillianInf b ⟨stateOfAmpInf φ t hφ, hψ⟩ n⟫_ℂ =
      Complex.I * ((b (n + 1) * φ n t * φ (n + 1) t : ℝ) : ℂ) -
        if 0 < n then Complex.I * ((b n * φ (n - 1) t * φ n t : ℝ) : ℂ) else 0 := by
  rw [RCLike.inner_apply, liouvillianInf_apply]
  simp only [stateOfAmpInf_apply, map_mul, Complex.conj_ofReal]
  by_cases hn : n = 0
  · subst hn; simp [Complex.ofReal_mul]; ring
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    simp only [hn, ↓reduceIte, hpos, Complex.ofReal_mul]
    calc _ = (starRingEnd ℂ (Complex.I ^ n) * Complex.I ^ (n + 1)) *
            ((b (n + 1) : ℂ) * (φ n t : ℂ) * (φ (n + 1) t : ℂ)) +
          (starRingEnd ℂ (Complex.I ^ n) * Complex.I ^ (n - 1)) *
            ((b n : ℂ) * (φ (n - 1) t : ℂ) * (φ n t : ℂ)) := by ring
      _ = _ := by
        rw [conj_pow_I_mul_pow_I_add_one n, conj_pow_I_mul_pow_I_sub_one hpos]; ring

/-- Along an infinite-dimensional Krylov trajectory, $\langle \mathcal{O}(t) | \mathcal{L} |
\mathcal{O}(t) \rangle = 0$ by termwise purely-imaginary telescoping. -/
theorem inner_stateOfAmpInf_liouvillianInf_eq_zero (b : ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    (h : IsKrylovTrajectoryInf b φ) (t : ℝ) :
    ⟪stateOfAmpInf φ t (h.summable_sq t),
      (liouvillianInf b ⟨stateOfAmpInf φ t (h.summable_sq t),
        h.stateOfAmpInf_mem_liouvillianInf t⟩ : KrylovSpaceInf)⟫_ℂ = 0 := by
  rw [lp.inner_eq_tsum]
  simp_rw [inner_stateOfAmpInf_liouvillianInf_term b φ t (h.summable_sq t)
    (h.stateOfAmpInf_mem_liouvillianInf t)]
  have hL1 := (summable_nat_add_iff 1).mpr (h.summable_L t).1
  have ha_real : Summable (fun n : ℕ ↦ b (n + 1) * φ n t * φ (n + 1) t) := by
    refine Summable.of_norm_bounded (((h.summable_sq t).add hL1).div_const 2) fun n ↦ ?_
    rw [Real.norm_eq_abs, mul_assoc, mul_left_comm, abs_mul]
    have hsq := two_mul_le_add_sq |φ n t| |b (n + 1) * φ (n + 1) t|
    rw [sq_abs, sq_abs, mul_pow] at hsq; linarith
  let f : ℕ → ℂ := fun n ↦
    if n = 0 then 0 else Complex.I * ((b n * φ (n - 1) t * φ n t : ℝ) : ℂ)
  have hf_shift : Summable (fun n : ℕ ↦ f (n + 1)) :=
    ((Complex.ofRealCLM.summable ha_real).mul_left Complex.I).congr fun n ↦ by simp [f]
  have hf_sum : Summable f := (summable_nat_add_iff 1).mp hf_shift
  have htele (n : ℕ) :
      (Complex.I * ((b (n + 1) * φ n t * φ (n + 1) t : ℝ) : ℂ) -
        if 0 < n then Complex.I * ((b n * φ (n - 1) t * φ n t : ℝ) : ℂ) else 0) =
        f (n + 1) - f n := by
    by_cases hn : n = 0
    · subst hn; simp [f]
    · simp [f, hn, Nat.pos_of_ne_zero hn]
  simp_rw [htele]; rw [hf_shift.tsum_sub hf_sum]
  have hshift := hf_sum.tsum_eq_zero_add
  simp only [f, ↓reduceIte, zero_add] at hshift; rw [← hshift, sub_self]

/-- Along an infinite-dimensional Krylov trajectory, $\langle \mathcal{L} \rangle_t = 0$. -/
theorem opExpectation_liouvillianInf_eq_zero (b : ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    (h : IsKrylovTrajectoryInf b φ) (t : ℝ) :
    LinearPMap.opExpectation (liouvillianInf b) (stateOfAmpInf φ t (h.summable_sq t))
      (h.stateOfAmpInf_mem_liouvillianInf t) = 0 := by
  rw [LinearPMap.opExpectation_def, inner_stateOfAmpInf_liouvillianInf_eq_zero b φ h t,
    Complex.zero_re]

/-- Under $\mathcal{L}|\mathcal{O}(s)\rangle \in \mathcal{D}(\mathcal{L})$ and
$\partial_s (\mathcal{L}|\mathcal{O}(s)\rangle) = i \mathcal{L}(\mathcal{L}|\mathcal{O}(s)\rangle)$
in $\ell^2(\mathbb{N}, \mathbb{C})$, $\|\mathcal{L}|\mathcal{O}(t)\rangle\| = b_1$ given
`IsLanczosSeq ⊤ b`. -/
theorem norm_liouvillianInf_eq_of_hasDerivAt (b : ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    (hb : IsLanczosSeq ⊤ b) (h : IsKrylovTrajectoryInf b φ)
    (hLL : ∀ s : ℝ,
      (liouvillianInf b ⟨stateOfAmpInf φ s (h.summable_sq s),
        h.stateOfAmpInf_mem_liouvillianInf s⟩ : KrylovSpaceInf) ∈ (liouvillianInf b).domain)
    (hDerivL : ∀ s : ℝ, HasDerivAt
      (fun u : ℝ ↦ (liouvillianInf b ⟨stateOfAmpInf φ u (h.summable_sq u),
        h.stateOfAmpInf_mem_liouvillianInf u⟩ : KrylovSpaceInf))
      (Complex.I • (liouvillianInf b ⟨_, hLL s⟩ : KrylovSpaceInf)) s) (t : ℝ) :
    ‖(liouvillianInf b ⟨stateOfAmpInf φ t (h.summable_sq t),
      h.stateOfAmpInf_mem_liouvillianInf t⟩ : KrylovSpaceInf)‖ = b 1 := by
  let ξ : ℝ → KrylovSpaceInf := fun s ↦
    liouvillianInf b ⟨stateOfAmpInf φ s (h.summable_sq s), h.stateOfAmpInf_mem_liouvillianInf s⟩
  have hderiv : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ ⟪ξ u, ξ u⟫_ℂ) 0 s := fun s ↦ by
    have hi := (hDerivL s).inner ℂ (hDerivL s)
    have hsym := isFormalAdjoint_liouvillianInf b ⟨ξ s, hLL s⟩ ⟨ξ s, hLL s⟩
    convert hi using 1
    simp only [inner_smul_left, inner_smul_right, Complex.conj_I]
    dsimp only [ξ] at hsym ⊢; rw [hsym]; ring
  have hconst := is_const_of_deriv_eq_zero
    (fun s ↦ (hderiv s).differentiableAt) (fun s ↦ (hderiv s).deriv) t 0
  have hsq : ‖ξ t‖ ^ 2 = ‖ξ 0‖ ^ 2 := by
    have hre := congrArg Complex.re hconst
    simp only [inner_self_eq_norm_sq_to_K] at hre; exact_mod_cast hre
  have hnorm_t : ‖ξ t‖ = ‖ξ 0‖ := le_antisymm
    (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq.le)
    (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq.ge)
  have hξ0 : ξ 0 = (b 1 : ℂ) • ketInf 1 := by
    ext n
    simp only [ξ, liouvillianInf_apply, stateOfAmpInf_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, ketInf_apply]
    rcases n with _ | _ | k
    · simp [h.init_succ 0]
    · simp [h.init_zero, h.init_succ 1]
    · simp [h.init_succ k, h.init_succ (k + 2)]
  have hket : ‖ketInf 1‖ = 1 :=
    (QuantumInformation.isNormalizedState_iff _).mp (isNormalizedState_ketInf 1)
  rw [hnorm_t, hξ0, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hb.b_nonneg 1), hket, mul_one]

/-- In infinite dimension, $\|\mathcal{L}|\mathcal{O}(t)\rangle\| = b_1$ implies
$\Delta_t \mathcal{L} = b_1$. -/
theorem opStd_liouvillianInf_eq_of_norm (b : ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    (h : IsKrylovTrajectoryInf b φ) (t : ℝ)
    (hnorm : ‖(liouvillianInf b ⟨stateOfAmpInf φ t (h.summable_sq t),
      h.stateOfAmpInf_mem_liouvillianInf t⟩ : KrylovSpaceInf)‖ = b 1) :
    LinearPMap.opStd (liouvillianInf b) (stateOfAmpInf φ t (h.summable_sq t))
      (h.stateOfAmpInf_mem_liouvillianInf t) = b 1 := by
  rw [LinearPMap.opStd_def, LinearPMap.opCenteredApply_def,
    opExpectation_liouvillianInf_eq_zero b φ h t, Complex.ofReal_zero, zero_smul, sub_zero,
    hnorm]

/-- Infinite-dimensional standard deviation $\Delta_t \mathcal{L} = b_1$ via
`norm_liouvillianInf_eq_of_hasDerivAt`. -/
theorem opStd_liouvillianInf_eq (b : ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    (hb : IsLanczosSeq ⊤ b) (h : IsKrylovTrajectoryInf b φ)
    (hLL : ∀ s : ℝ,
      (liouvillianInf b ⟨stateOfAmpInf φ s (h.summable_sq s),
        h.stateOfAmpInf_mem_liouvillianInf s⟩ : KrylovSpaceInf) ∈ (liouvillianInf b).domain)
    (hDerivL : ∀ s : ℝ, HasDerivAt
      (fun u : ℝ ↦ (liouvillianInf b ⟨stateOfAmpInf φ u (h.summable_sq u),
        h.stateOfAmpInf_mem_liouvillianInf u⟩ : KrylovSpaceInf))
      (Complex.I • (liouvillianInf b ⟨_, hLL s⟩ : KrylovSpaceInf)) s) (t : ℝ) :
    LinearPMap.opStd (liouvillianInf b) (stateOfAmpInf φ t (h.summable_sq t))
      (h.stateOfAmpInf_mem_liouvillianInf t) = b 1 :=
  opStd_liouvillianInf_eq_of_norm b φ h t
    (norm_liouvillianInf_eq_of_hasDerivAt b φ hb h hLL hDerivL t)

/-! ### 3. Commutator, Anticommutator, and Complexity Rate Identities (`KCbound.tex:440–473`) -/

private lemma sub_conj_eq_two_mul_im_I (z : ℂ) :
    z - starRingEnd ℂ z = ((2 * z.im : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp; ring

private lemma add_conj_eq_two_mul_re (z : ℂ) :
    z + starRingEnd ℂ z = ((2 * z.re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp; ring

private lemma inner_LK_eq_conj_KL_fin (D : ℕ) (b : ℕ → ℝ) (ψ : KrylovSpaceFin D) :
    ⟪ψ, liouvillianFin D b (complexityOpFin D ψ)⟫_ℂ =
      starRingEnd ℂ ⟪ψ, complexityOpFin D (liouvillianFin D b ψ)⟫_ℂ := by
  rw [← isSymmetric_liouvillianFin D b ψ (complexityOpFin D ψ),
    ← isSymmetric_complexityOpFin D (liouvillianFin D b ψ) ψ, ← inner_conj_symm]

private lemma inner_LK_eq_conj_KL_inf (b : ℕ → ℝ) {ψ : KrylovSpaceInf}
    (hψK : ψ ∈ complexityOpInf.domain) (hψL : ψ ∈ (liouvillianInf b).domain)
    (hKL : (liouvillianInf b ⟨ψ, hψL⟩ : KrylovSpaceInf) ∈ complexityOpInf.domain)
    (hLK : (complexityOpInf ⟨ψ, hψK⟩ : KrylovSpaceInf) ∈ (liouvillianInf b).domain) :
    ⟪ψ, (liouvillianInf b ⟨_, hLK⟩ : KrylovSpaceInf)⟫_ℂ =
      starRingEnd ℂ ⟪ψ, (complexityOpInf ⟨_, hKL⟩ : KrylovSpaceInf)⟫_ℂ := by
  rw [← isFormalAdjoint_liouvillianInf b ⟨ψ, hψL⟩ ⟨_, hLK⟩,
    ← isFormalAdjoint_complexityOpInf ⟨_, hKL⟩ ⟨ψ, hψK⟩, ← inner_conj_symm]

private lemma complexity_liouvillian_term_identity {m : ℕ} (hm : 0 < m) (a c x y z : ℝ) :
    ((m : ℂ) * ((a : ℂ) * (Complex.I ^ (m - 1) * (x : ℂ)) +
      (c : ℂ) * (Complex.I ^ (m + 1) * (y : ℂ)))) *
      (starRingEnd ℂ (Complex.I ^ m) * (z : ℂ)) =
      -Complex.I * (((m : ℝ) * (z * (a * x - c * y)) : ℝ) : ℂ) := by
  have h1 := conj_pow_I_mul_pow_I_sub_one hm
  have h2 := conj_pow_I_mul_pow_I_add_one m
  push_cast
  calc _ = (m : ℂ) * (z : ℂ) *
        ((starRingEnd ℂ (Complex.I ^ m) * Complex.I ^ (m - 1)) * ((a : ℂ) * (x : ℂ)) +
        (starRingEnd ℂ (Complex.I ^ m) * Complex.I ^ (m + 1)) * ((c : ℂ) * (y : ℂ))) := by ring
    _ = _ := by rw [h1, h2]; ring

/-- Equation `commKL` (`KCbound.tex:440`) in finite dimension:
$\langle \mathcal{O}(t) | [\mathcal{K}, \mathcal{L}] | \mathcal{O}(t) \rangle =
2i \mathrm{Im}\langle \mathcal{O}(t) | \mathcal{K}\mathcal{L} | \mathcal{O}(t) \rangle$. -/
theorem commKL_fin (D : ℕ) (b : ℕ → ℝ) (ψ : KrylovSpaceFin D) :
    ⟪ψ, QuantumInformation.commutatorOp (complexityOpFin D) (liouvillianFin D b) ψ⟫_ℂ =
      ((2 * (⟪ψ, (complexityOpFin D ∘ₗ liouvillianFin D b) ψ⟫_ℂ).im : ℝ) : ℂ) * Complex.I := by
  rw [QuantumInformation.commutatorOp_apply, LinearMap.comp_apply, inner_sub_right,
    inner_LK_eq_conj_KL_fin]
  exact sub_conj_eq_two_mul_im_I _

/-- Equation `anticommKL` (`KCbound.tex:444`) in finite dimension:
$\langle \mathcal{O}(t) | \{\mathcal{K}, \mathcal{L}\} | \mathcal{O}(t) \rangle =
2 \mathrm{Re}\langle \mathcal{O}(t) | \mathcal{K}\mathcal{L} | \mathcal{O}(t) \rangle$. -/
theorem anticommKL_fin (D : ℕ) (b : ℕ → ℝ) (ψ : KrylovSpaceFin D) :
    ⟪ψ, QuantumInformation.anticommutatorOp (complexityOpFin D) (liouvillianFin D b) ψ⟫_ℂ =
      ((2 * (⟪ψ, (complexityOpFin D ∘ₗ liouvillianFin D b) ψ⟫_ℂ).re : ℝ) : ℂ) := by
  rw [QuantumInformation.anticommutatorOp_apply, LinearMap.comp_apply, inner_add_right,
    inner_LK_eq_conj_KL_fin]
  exact add_conj_eq_two_mul_re _

/-- Equation `DiracKL` (`KCbound.tex:448`): expansion of $\mathcal{K}\mathcal{L}$ in the Krylov
basis as $\sum_{n} b_{n+1}\big(n|\mathcal{O}_n\rangle\langle\mathcal{O}_{n+1}| +
(n+1)|\mathcal{O}_{n+1}\rangle\langle\mathcal{O}_n|\big)$. -/
theorem complexityOpFin_liouvillianFin_eq_sum (D : ℕ) (b : ℕ → ℝ) (ψ : KrylovSpaceFin D) :
    (complexityOpFin D ∘ₗ liouvillianFin D b) ψ =
      ∑ n : Fin D, if hn : (n : ℕ) + 1 < D then
        (b ((n : ℕ) + 1) : ℂ) •
          ((((n : ℕ) : ℂ) * ⟪ketFin D ⟨n + 1, hn⟩, ψ⟫_ℂ) • ketFin D n +
           ((((n : ℕ) + 1 : ℕ) : ℂ) * ⟪ketFin D n, ψ⟫_ℂ) • ketFin D ⟨n + 1, hn⟩)
      else 0 := by
  ext i
  rw [LinearMap.comp_apply, complexityOpFin_ofLp, liouvillianFin_apply, PiLp.add_apply,
    raisingOpFin_ofLp, loweringOpFin_ofLp, WithLp.ofLp_sum, Finset.sum_apply]
  have hsplit (n : Fin D) :
      (if hn : (n : ℕ) + 1 < D then
        (b ((n : ℕ) + 1) : ℂ) •
          ((((n : ℕ) : ℂ) * ⟪ketFin D ⟨n + 1, hn⟩, ψ⟫_ℂ) • ketFin D n +
           ((((n : ℕ) + 1 : ℕ) : ℂ) * ⟪ketFin D n, ψ⟫_ℂ) • ketFin D ⟨n + 1, hn⟩)
      else 0).ofLp i =
      (if hn : (n : ℕ) + 1 < D then
        (b ((n : ℕ) + 1) : ℂ) * ((n : ℕ) : ℂ) * ψ.ofLp ⟨n + 1, hn⟩ * (ketFin D n).ofLp i
      else 0) +
      (if hn : (n : ℕ) + 1 < D then
        (b ((n : ℕ) + 1) : ℂ) * (((n : ℕ) + 1 : ℕ) : ℂ) * ψ.ofLp n *
          (ketFin D ⟨n + 1, hn⟩).ofLp i else 0) := by
    by_cases hn : (n : ℕ) + 1 < D
    · simp only [hn, ↓reduceDIte, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
        inner_ketFin_left]; ring
    · simp [hn]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hS1 : (∑ n : Fin D, if hn : (n : ℕ) + 1 < D then
        (b ((n : ℕ) + 1) : ℂ) * ((n : ℕ) : ℂ) * ψ.ofLp ⟨n + 1, hn⟩ * (ketFin D n).ofLp i
      else 0) = if h : (i : ℕ) + 1 < D then
        ((i : ℕ) : ℂ) * ((b ((i : ℕ) + 1) : ℂ) * ψ.ofLp ⟨(i : ℕ) + 1, h⟩) else 0 := by
    rw [Finset.sum_eq_single i]
    · by_cases hi : (i : ℕ) + 1 < D <;> simp [hi]; ring
    · intro n _ hni; by_cases hn : (n : ℕ) + 1 < D <;> simp [hn, hni.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ _))
  have hS2 : (∑ n : Fin D, if hn : (n : ℕ) + 1 < D then
        (b ((n : ℕ) + 1) : ℂ) * (((n : ℕ) + 1 : ℕ) : ℂ) * ψ.ofLp n *
          (ketFin D ⟨n + 1, hn⟩).ofLp i else 0) =
      if h : 0 < (i : ℕ) then
        ((i : ℕ) : ℂ) * ((b (i : ℕ) : ℂ) * ψ.ofLp ⟨(i : ℕ) - 1, by omega⟩) else 0 := by
    by_cases h0 : 0 < (i : ℕ)
    · simp only [h0, ↓reduceDIte]
      let p : Fin D := ⟨(i : ℕ) - 1, by omega⟩
      have hp : (p : ℕ) + 1 < D := by dsimp [p]; omega
      have hpi : (⟨(p : ℕ) + 1, hp⟩ : Fin D) = i := by ext; dsimp [p]; omega
      rw [Finset.sum_eq_single p]
      · simp only [hp, ↓reduceDIte, hpi, ketFin_ofLp, ↓reduceIte, mul_one]
        rw [show (p : ℕ) + 1 = (i : ℕ) by dsimp [p]; omega]; ring
      · intro n _ hnp
        by_cases hn : (n : ℕ) + 1 < D
        · have hne : i ≠ ⟨(n : ℕ) + 1, hn⟩ := fun h ↦ hnp (by
            ext; have hv := congrArg Fin.val h; dsimp [p] at hv ⊢; omega)
          simp [hn, hne]
        · simp [hn]
      · intro hp'; exact False.elim (hp' (Finset.mem_univ _))
    · simp only [h0, ↓reduceDIte]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      by_cases hn : (n : ℕ) + 1 < D
      · have hne : i ≠ ⟨(n : ℕ) + 1, hn⟩ := fun h ↦ h0 (by
          have hv := congrArg Fin.val h; dsimp at hv; omega)
        simp [hn, hne]
      · simp [hn]
  rw [hS1, hS2, add_comm]
  split_ifs <;> ring

/-- Equation `resKL` (`KCbound.tex:460–461`, amplitude form) in finite dimension:
$\langle \mathcal{O}(t) | \mathcal{K}\mathcal{L} | \mathcal{O}(t) \rangle =
-i \sum_{m=0}^{D-1} m \varphi_m(t) \partial_t \varphi_m(t)$. -/
theorem inner_complexity_liouvillian_fin_eq_sum (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (t : ℝ) :
    ⟪krylovStateFin D b hD t,
        (complexityOpFin D ∘ₗ liouvillianFin D b) (krylovStateFin D b hD t)⟫_ℂ =
      -Complex.I * ∑ m : Fin D, ((m : ℕ) : ℂ) * (amplitudeFin D b hD m t : ℂ) *
        ((deriv (amplitudeFin D b hD m) t : ℝ) : ℂ) := by
  rw [LinearMap.comp_apply, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [RCLike.inner_apply, complexityOpFin_ofLp, liouvillianFin_apply, raisingOpFin_ofLp,
    loweringOpFin_ofLp, PiLp.add_apply, krylovStateFin_ofLp_eq, map_mul, Complex.conj_ofReal,
    (hasDerivAt_amplitudeFin D b hD m t).deriv]
  by_cases h0 : 0 < (m : ℕ)
  · by_cases h1 : (m : ℕ) + 1 < D
    · simp only [h0, h1, ↓reduceDIte]
      simpa [mul_assoc] using complexity_liouvillian_term_identity h0 (b m) (b ((m : ℕ) + 1))
        (amplitudeFin D b hD ⟨(m : ℕ) - 1, by omega⟩ t)
        (amplitudeFin D b hD ⟨(m : ℕ) + 1, h1⟩ t) (amplitudeFin D b hD m t)
    · simp only [h0, h1, ↓reduceDIte, add_zero]
      simpa [mul_assoc] using complexity_liouvillian_term_identity h0 (b m) 0
        (amplitudeFin D b hD ⟨(m : ℕ) - 1, by omega⟩ t) 0 (amplitudeFin D b hD m t)
  · simp [Nat.eq_zero_of_not_pos h0]

/-- Equation `resKL` (`KCbound.tex:461`) in finite dimension:
$\langle \mathcal{O}(t) | \mathcal{K}\mathcal{L} | \mathcal{O}(t) \rangle =
-\frac{i}{2}\partial_t K(t)$. -/
theorem inner_complexity_liouvillian_fin_eq (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (t : ℝ) :
    ⟪krylovStateFin D b hD t,
        (complexityOpFin D ∘ₗ liouvillianFin D b) (krylovStateFin D b hD t)⟫_ℂ =
      -(Complex.I / 2) * ((deriv (krylovComplexityFin D b hD) t : ℝ) : ℂ) := by
  rw [inner_complexity_liouvillian_fin_eq_sum, (hasDerivAt_krylovComplexityFin D b hD t).deriv]
  push_cast; rw [Finset.mul_sum]; conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; ring

/-- Vanishing real part of $\langle \mathcal{O}(t) | \mathcal{K}\mathcal{L} | \mathcal{O}(t)
\rangle$ in finite dimension (`KCbound.tex:464–466`). -/
theorem re_inner_complexity_liouvillian_fin_eq_zero (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (t : ℝ) :
    (⟪krylovStateFin D b hD t,
      (complexityOpFin D ∘ₗ liouvillianFin D b) (krylovStateFin D b hD t)⟫_ℂ).re = 0 := by
  rw [inner_complexity_liouvillian_fin_eq]; simp

/-- Equation `vanishing anticomm` (`KCbound.tex:466`) in finite dimension:
$\langle \mathcal{O}(t) | \{\mathcal{K}, \mathcal{L}\} | \mathcal{O}(t) \rangle = 0$. -/
theorem inner_anticommutator_complexity_liouvillian_fin_eq_zero
    (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (t : ℝ) :
    ⟪krylovStateFin D b hD t,
      QuantumInformation.anticommutatorOp (complexityOpFin D) (liouvillianFin D b)
        (krylovStateFin D b hD t)⟫_ℂ = 0 := by
  rw [anticommKL_fin, re_inner_complexity_liouvillian_fin_eq_zero, mul_zero, Complex.ofReal_zero]

/-- Vanishing covariance $\mathrm{Cov}_t(\mathcal{K}, \mathcal{L}) = 0$ in finite dimension. -/
theorem covariance_complexity_liouvillian_fin_eq_zero (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (t : ℝ) :
    QuantumInformation.covariance (complexityOpFin D) (liouvillianFin D b)
      (krylovStateFin D b hD t) = 0 := by
  rw [QuantumInformation.covariance_apply, QuantumInformation.expectationValue_apply,
    inner_anticommutator_complexity_liouvillian_fin_eq_zero, Complex.zero_re,
    expectationValue_liouvillianFin_eq_zero]
  ring

/-- Equation `rate` (`KCbound.tex:472`) in finite dimension:
$\langle \mathcal{O}(t) | [\mathcal{K}, \mathcal{L}] | \mathcal{O}(t) \rangle =
-i \partial_t K(t)$. -/
theorem inner_commutator_complexity_liouvillian_fin_eq (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (t : ℝ) :
    ⟪krylovStateFin D b hD t,
        QuantumInformation.commutatorOp (complexityOpFin D) (liouvillianFin D b)
          (krylovStateFin D b hD t)⟫_ℂ =
      -Complex.I * ((deriv (krylovComplexityFin D b hD) t : ℝ) : ℂ) := by
  rw [commKL_fin, inner_complexity_liouvillian_fin_eq]; simp; ring

/-- Equation `commKL` (`KCbound.tex:440`) on an infinite-dimensional domain vector. -/
theorem commKL_inf (b : ℕ → ℝ) {ψ : KrylovSpaceInf}
    (hψK : ψ ∈ complexityOpInf.domain) (hψL : ψ ∈ (liouvillianInf b).domain)
    (hKL : (liouvillianInf b ⟨ψ, hψL⟩ : KrylovSpaceInf) ∈ complexityOpInf.domain)
    (hLK : (complexityOpInf ⟨ψ, hψK⟩ : KrylovSpaceInf) ∈ (liouvillianInf b).domain) :
    ⟪ψ, (complexityOpInf ⟨_, hKL⟩ : KrylovSpaceInf) -
        (liouvillianInf b ⟨_, hLK⟩ : KrylovSpaceInf)⟫_ℂ =
      ((2 * (⟪ψ, (complexityOpInf ⟨_, hKL⟩ : KrylovSpaceInf)⟫_ℂ).im : ℝ) : ℂ) * Complex.I := by
  rw [inner_sub_right, inner_LK_eq_conj_KL_inf b hψK hψL hKL hLK]
  exact sub_conj_eq_two_mul_im_I _

/-- Equation `anticommKL` (`KCbound.tex:444`) on an infinite-dimensional domain vector. -/
theorem anticommKL_inf (b : ℕ → ℝ) {ψ : KrylovSpaceInf}
    (hψK : ψ ∈ complexityOpInf.domain) (hψL : ψ ∈ (liouvillianInf b).domain)
    (hKL : (liouvillianInf b ⟨ψ, hψL⟩ : KrylovSpaceInf) ∈ complexityOpInf.domain)
    (hLK : (complexityOpInf ⟨ψ, hψK⟩ : KrylovSpaceInf) ∈ (liouvillianInf b).domain) :
    ⟪ψ, (complexityOpInf ⟨_, hKL⟩ : KrylovSpaceInf) +
        (liouvillianInf b ⟨_, hLK⟩ : KrylovSpaceInf)⟫_ℂ =
      ((2 * (⟪ψ, (complexityOpInf ⟨_, hKL⟩ : KrylovSpaceInf)⟫_ℂ).re : ℝ) : ℂ) := by
  rw [inner_add_right, inner_LK_eq_conj_KL_inf b hψK hψL hKL hLK]
  exact add_conj_eq_two_mul_re _

/-- Equation `resKL` (`KCbound.tex:460–461`) along an infinite-dimensional trajectory:
$\langle \mathcal{O}(t) | \mathcal{K}\mathcal{L} | \mathcal{O}(t) \rangle =
-\frac{i}{2}\partial_t K(t)$. -/
theorem inner_complexity_liouvillian_inf_eq (b : ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    (h : IsKrylovTrajectoryInf b φ) (t : ℝ) :
    ⟪stateOfAmpInf φ t (h.summable_sq t),
      (complexityOpInf ⟨(liouvillianInf b ⟨stateOfAmpInf φ t (h.summable_sq t),
        h.stateOfAmpInf_mem_liouvillianInf t⟩ : KrylovSpaceInf),
        h.liouvillianInf_stateOfAmpInf_mem_complexityOpInf t⟩ : KrylovSpaceInf)⟫_ℂ =
      -(Complex.I / 2) * ((deriv (krylovComplexityInf φ) t : ℝ) : ℂ) := by
  rw [lp.inner_eq_tsum]
  have hterm : ∀ n : ℕ,
      ⟪stateOfAmpInf φ t (h.summable_sq t) n,
        (complexityOpInf ⟨(liouvillianInf b ⟨stateOfAmpInf φ t (h.summable_sq t),
          h.stateOfAmpInf_mem_liouvillianInf t⟩ : KrylovSpaceInf),
          h.liouvillianInf_stateOfAmpInf_mem_complexityOpInf t⟩ : KrylovSpaceInf) n⟫_ℂ =
      (-Complex.I) * (((n : ℝ) * (φ n t * deriv (φ n) t) : ℝ) : ℂ) := fun n ↦ by
    rw [RCLike.inner_apply, complexityOpInf_apply, liouvillianInf_apply]
    simp only [stateOfAmpInf_apply, map_mul, Complex.conj_ofReal, (h.hasDerivAt_amp n t).deriv]
    by_cases hn : n = 0
    · subst hn; simp
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn
      simp only [hn, ↓reduceIte, hpos]
      exact complexity_liouvillian_term_identity hpos (b n) (b (n + 1))
        (φ (n - 1) t) (φ (n + 1) t) (φ n t)
  simp_rw [hterm]
  have hsum_md := h.summable_mul_deriv_complexityInf t
  have hsum_c : Summable (fun n : ℕ ↦ (((n : ℝ) * (φ n t * deriv (φ n) t) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.summable hsum_md
  rw [hsum_c.tsum_mul_left (-Complex.I)]
  have hKderiv : deriv (krylovComplexityInf φ) t =
      2 * ∑' n : ℕ, (n : ℝ) * (φ n t * deriv (φ n) t) := by
    rw [(h.hasDerivAt_K t).deriv]
    have h2 : (fun n : ℕ ↦ (n : ℝ) * (2 * φ n t * deriv (φ n) t)) =
        fun n : ℕ ↦ 2 * ((n : ℝ) * (φ n t * deriv (φ n) t)) := by ext n; ring
    rw [h2, hsum_md.tsum_mul_left 2]
  have htsum : (∑' n : ℕ, (((n : ℝ) * (φ n t * deriv (φ n) t) : ℝ) : ℂ)) =
      ((∑' n : ℕ, (n : ℝ) * (φ n t * deriv (φ n) t) : ℝ) : ℂ) := by
    simpa only [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.map_tsum hsum_md).symm
  rw [hKderiv, Complex.ofReal_mul, Complex.ofReal_ofNat, htsum]; ring

/-- Vanishing real part of $\langle \mathcal{O}(t) | \mathcal{K}\mathcal{L} | \mathcal{O}(t)
\rangle$ on an infinite-dimensional trajectory (`KCbound.tex:464–466`). -/
theorem re_inner_complexity_liouvillian_inf_eq_zero (b : ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    (h : IsKrylovTrajectoryInf b φ) (t : ℝ) :
    (⟪stateOfAmpInf φ t (h.summable_sq t),
      (complexityOpInf ⟨(liouvillianInf b ⟨stateOfAmpInf φ t (h.summable_sq t),
        h.stateOfAmpInf_mem_liouvillianInf t⟩ : KrylovSpaceInf),
        h.liouvillianInf_stateOfAmpInf_mem_complexityOpInf t⟩ : KrylovSpaceInf)⟫_ℂ).re = 0 := by
  rw [inner_complexity_liouvillian_inf_eq b φ h t]; simp

/-- Equation `vanishing anticomm` (`KCbound.tex:466`) on an infinite-dimensional trajectory:
$\langle \mathcal{O}(t) | \{\mathcal{K}, \mathcal{L}\} | \mathcal{O}(t) \rangle = 0$. -/
theorem inner_anticommutator_complexity_liouvillian_inf_eq_zero (b : ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    (h : IsKrylovTrajectoryInf b φ) (t : ℝ) :
    ⟪stateOfAmpInf φ t (h.summable_sq t),
      (complexityOpInf ⟨_, h.liouvillianInf_stateOfAmpInf_mem_complexityOpInf t⟩ :
          KrylovSpaceInf) +
        (liouvillianInf b ⟨_, h.complexityOpInf_stateOfAmpInf_mem_liouvillianInf t⟩ :
          KrylovSpaceInf)⟫_ℂ = 0 := by
  rw [anticommKL_inf b (h.stateOfAmpInf_mem_complexityOpInf t)
    (h.stateOfAmpInf_mem_liouvillianInf t) (h.liouvillianInf_stateOfAmpInf_mem_complexityOpInf t)
    (h.complexityOpInf_stateOfAmpInf_mem_liouvillianInf t),
    re_inner_complexity_liouvillian_inf_eq_zero b φ h t, mul_zero, Complex.ofReal_zero]

/-- Vanishing covariance $\mathrm{Cov}_t(\mathcal{K}, \mathcal{L}) = 0$ on an infinite-dimensional
trajectory. -/
theorem opCovariance_complexity_liouvillian_inf_eq_zero (b : ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    (h : IsKrylovTrajectoryInf b φ) (t : ℝ) :
    LinearPMap.opCovariance complexityOpInf (liouvillianInf b)
      (stateOfAmpInf φ t (h.summable_sq t)) (h.stateOfAmpInf_mem_complexityOpInf t)
      (h.stateOfAmpInf_mem_liouvillianInf t) = 0 := by
  have hK := h.stateOfAmpInf_mem_complexityOpInf t
  have hKL := h.liouvillianInf_stateOfAmpInf_mem_complexityOpInf t
  rw [LinearPMap.opCovariance_def, LinearPMap.opCenteredApply_def,
    LinearPMap.opCenteredApply_def, opExpectation_liouvillianInf_eq_zero b φ h t,
    Complex.ofReal_zero, zero_smul, sub_zero, inner_sub_left, inner_smul_left,
    Complex.conj_ofReal,
    isFormalAdjoint_complexityOpInf ⟨stateOfAmpInf φ t (h.summable_sq t), hK⟩ ⟨_, hKL⟩,
    inner_stateOfAmpInf_liouvillianInf_eq_zero b φ h t, Complex.sub_re,
    re_inner_complexity_liouvillian_inf_eq_zero b φ h t]
  simp

/-- Equation `rate` (`KCbound.tex:472`) on an infinite-dimensional trajectory:
$\langle \mathcal{O}(t) | [\mathcal{K}, \mathcal{L}] | \mathcal{O}(t) \rangle =
-i \partial_t K(t)$. -/
theorem inner_commutator_complexity_liouvillian_inf_eq (b : ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    (h : IsKrylovTrajectoryInf b φ) (t : ℝ) :
    ⟪stateOfAmpInf φ t (h.summable_sq t),
      (complexityOpInf ⟨_, h.liouvillianInf_stateOfAmpInf_mem_complexityOpInf t⟩ :
          KrylovSpaceInf) -
        (liouvillianInf b ⟨_, h.complexityOpInf_stateOfAmpInf_mem_liouvillianInf t⟩ :
          KrylovSpaceInf)⟫_ℂ =
      -Complex.I * ((deriv (krylovComplexityInf φ) t : ℝ) : ℂ) := by
  rw [commKL_inf b (h.stateOfAmpInf_mem_complexityOpInf t)
    (h.stateOfAmpInf_mem_liouvillianInf t) (h.liouvillianInf_stateOfAmpInf_mem_complexityOpInf t)
    (h.complexityOpInf_stateOfAmpInf_mem_liouvillianInf t),
    inner_complexity_liouvillian_inf_eq b φ h t]
  simp; ring

/-! ### 4. Main Dispersion Bounds and Mandelstam–Tamm Inequalities (`KCbound.tex:325, 328, 476`) -/

/-- **Krylov Dispersion Bound (Finite Dimension)** (`KCbound.tex:325, 476`):
$|\partial_t K(t)| \le 2 b_1 \Delta_t \mathcal{K}$. -/
theorem dispersion_bound_fin (D : ℕ) (b : ℕ → ℝ)
    (hb : IsLanczosSeq (D : ℕ∞) b) (hD : 0 < D) (t : ℝ) :
    |deriv (krylovComplexityFin D b hD) t| ≤
      2 * b 1 * QuantumInformation.stdDev (complexityOpFin D) (krylovStateFin D b hD t) := by
  have hunc := dispersion_uncertainty_fin D b hD t
  rw [inner_commutator_complexity_liouvillian_fin_eq, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, stdDev_liouvillianFin_eq D b hb hD t] at hunc
  linarith

/-- **Mandelstam–Tamm Bound on Krylov Complexity** (`KCbound.tex:328`, finite dimension):
for $\partial_t K(t) \ne 0$, setting $\tau_K = \Delta_t \mathcal{K} / |\partial_t K(t)|$,
$\frac{1}{2} \le \tau_K b_1$. -/
theorem mandelstam_tamm_fin (D : ℕ) (b : ℕ → ℝ)
    (hb : IsLanczosSeq (D : ℕ∞) b) (hD : 0 < D) (t : ℝ)
    (hderiv : deriv (krylovComplexityFin D b hD) t ≠ 0) :
    (1 / 2 : ℝ) ≤
      (QuantumInformation.stdDev (complexityOpFin D) (krylovStateFin D b hD t) /
        |deriv (krylovComplexityFin D b hD) t|) * b 1 := by
  have hpos : 0 < |deriv (krylovComplexityFin D b hD) t| := abs_pos.mpr hderiv
  have hdb := dispersion_bound_fin D b hb hD t
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]; linarith

/-- **Krylov Dispersion Bound (Infinite Dimension)** (`KCbound.tex:325, 476`) given
$\|\mathcal{L}|\mathcal{O}(t)\rangle\| = b_1$. -/
theorem dispersion_bound_inf (b : ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    (h : IsKrylovTrajectoryInf b φ) (t : ℝ)
    (hnorm : ‖(liouvillianInf b ⟨stateOfAmpInf φ t (h.summable_sq t),
      h.stateOfAmpInf_mem_liouvillianInf t⟩ : KrylovSpaceInf)‖ = b 1) :
    |deriv (krylovComplexityInf φ) t| ≤
      2 * b 1 * LinearPMap.opStd complexityOpInf (stateOfAmpInf φ t (h.summable_sq t))
        (h.stateOfAmpInf_mem_complexityOpInf t) := by
  have hψnorm : ‖stateOfAmpInf φ t (h.summable_sq t)‖ = 1 :=
    norm_stateOfAmpInf_eq_one φ t (h.hasSum_sq_one t)
  have hunc := LinearPMap.heisenberg_uncertainty
    isFormalAdjoint_complexityOpInf (isFormalAdjoint_liouvillianInf b) hψnorm
    (hψA := h.stateOfAmpInf_mem_complexityOpInf t)
    (hψB := h.stateOfAmpInf_mem_liouvillianInf t)
    (h.liouvillianInf_stateOfAmpInf_mem_complexityOpInf t)
    (h.complexityOpInf_stateOfAmpInf_mem_liouvillianInf t)
  rw [LinearPMap.commutatorScale_def, LinearPMap.commutatorApply_def,
    inner_commutator_complexity_liouvillian_inf_eq b φ h t, norm_mul, norm_neg, Complex.norm_I,
    one_mul, Complex.norm_real, Real.norm_eq_abs,
    opStd_liouvillianInf_eq_of_norm b φ h t hnorm] at hunc
  linarith

/-- **Krylov Dispersion Bound (Infinite Dimension via $\ell^2$-Differentiability)**: under
`IsLanczosSeq ⊤ b` and the Krylov Schrödinger equation for $\mathcal{L}|\mathcal{O}(s)\rangle$,
$|\partial_t K(t)| \le 2 b_1 \Delta_t \mathcal{K}$. -/
theorem dispersion_bound_inf_of_hasDerivAt (b : ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    (hb : IsLanczosSeq ⊤ b) (h : IsKrylovTrajectoryInf b φ)
    (hLL : ∀ s : ℝ,
      (liouvillianInf b ⟨stateOfAmpInf φ s (h.summable_sq s),
        h.stateOfAmpInf_mem_liouvillianInf s⟩ : KrylovSpaceInf) ∈ (liouvillianInf b).domain)
    (hDerivL : ∀ s : ℝ, HasDerivAt
      (fun u : ℝ ↦ (liouvillianInf b ⟨stateOfAmpInf φ u (h.summable_sq u),
        h.stateOfAmpInf_mem_liouvillianInf u⟩ : KrylovSpaceInf))
      (Complex.I • (liouvillianInf b ⟨_, hLL s⟩ : KrylovSpaceInf)) s) (t : ℝ) :
    |deriv (krylovComplexityInf φ) t| ≤
      2 * b 1 * LinearPMap.opStd complexityOpInf (stateOfAmpInf φ t (h.summable_sq t))
        (h.stateOfAmpInf_mem_complexityOpInf t) :=
  dispersion_bound_inf b φ h t
    (norm_liouvillianInf_eq_of_hasDerivAt b φ hb h hLL hDerivL t)

/-- **Mandelstam–Tamm Bound on Krylov Complexity** (infinite dimension, `KCbound.tex:328`):
for $\partial_t K(t) \ne 0$, setting $\tau_K = \Delta_t \mathcal{K} / |\partial_t K(t)|$,
$\frac{1}{2} \le \tau_K b_1$. -/
theorem mandelstam_tamm_inf (b : ℕ → ℝ) (φ : ℕ → ℝ → ℝ)
    (h : IsKrylovTrajectoryInf b φ) (t : ℝ)
    (hnorm : ‖(liouvillianInf b ⟨stateOfAmpInf φ t (h.summable_sq t),
      h.stateOfAmpInf_mem_liouvillianInf t⟩ : KrylovSpaceInf)‖ = b 1)
    (hderiv : deriv (krylovComplexityInf φ) t ≠ 0) :
    (1 / 2 : ℝ) ≤
      (LinearPMap.opStd complexityOpInf (stateOfAmpInf φ t (h.summable_sq t))
        (h.stateOfAmpInf_mem_complexityOpInf t) /
        |deriv (krylovComplexityInf φ) t|) * b 1 := by
  have hpos : 0 < |deriv (krylovComplexityInf φ) t| := abs_pos.mpr hderiv
  have hdb := dispersion_bound_inf b φ h t hnorm
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos]; linarith

end

end Papers.arxiv_2202_05006
