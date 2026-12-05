module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas Hörnedal, Nicoletta Carabba,
   Apollonas S. Matsoukas-Roubeas, Adolfo del Campo, "Ultimate Speed Limits to the Growth of
   Operator Complexity", arXiv:2202.05006 (v1), https://arxiv.org/abs/2202.05006, DOI:
   https://doi.org/10.1038/s42005-022-00985-1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Unitary
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Papers.arxiv_2202_05006.KrylovDefs
public import Papers.arxiv_2202_05006.KrylovInfDefs
public import TauCeti.Algebra.Lie.Heisenberg.Basic
public import TauCeti.Algebra.Lie.Sl2.Basic

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Complexity Algebra, Lie Algebra Reductions, and Exact Complexity ODE

Formalization of `KCbound.tex` L340–376, L882–892, and Methods §3 (L499–546):
1. Operator identities for $\tilde{\mathcal{K}} = [\mathcal{L}, \mathcal{B}] =
   2[\mathcal{L}_-, \mathcal{L}_+] = -2[\mathcal{L}_+, \mathcal{L}_-]$
   (repairing `KCbound.tex:506`), diagonal action on Krylov kets, `lanczosSecondDiff`,
   and commutator formulas `commLK`, `commBK`.
2. Equivalence of `IsComplexityAlgebraClosedFin`, `IsQuadraticLanczos` (repairing
   `KCbound.tex:521–523`), constant second difference, `Lanczos growth`, and Lie-span closure
   (`algebra_closure` and one- and two-bracket converses).
3. Rescaled ladder generators $J_\pm, J_0$ (repairing $2\nu^2 = |\alpha|$) and explicit Lie
   homomorphisms from `LieAlgebra.SpecialLinear.sl (Fin 2) ℝ` ($\alpha > 0$),
   `LieAlgebra.Unitary.su (Fin 2)` and `LieAlgebra.SpecialLinear.sl (Fin 2) ℂ` ($\alpha < 0$),
   and `TauCeti.heisenberg ℝ` ($\alpha = 0$, repairing `KCbound.tex:531`).
4. Parity symmetry $K(-t) = K(t)$, second-order complexity ODE $\partial_t^2 K(t) = \alpha K(t) +
   \gamma$, uniqueness, and exact closed-form solutions for $\alpha < 0$, $\alpha > 0$, and
   $\alpha = 0$.
-/

noncomputable section

namespace Papers.arxiv_2202_05006

open Module (Basis)
open QuantumInformation
open scoped ComplexConjugate InnerProductSpace Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

public section

/-! ### 1. Operator Identities for $\tilde{\mathcal{K}}$, $[\mathcal{L}, \tilde{\mathcal{K}}]$,
    and $[\mathcal{B}, \tilde{\mathcal{K}}]$ -/

/-- $\tilde{\mathcal{K}} = [\mathcal{L}, \mathcal{B}] = 2[\mathcal{L}_-, \mathcal{L}_+]$. -/
theorem tildeKFin_eq_two_comm_lowering_raising (D : ℕ) (b : ℕ → ℝ) :
    tildeKFin D b = (2 : ℂ) • commutatorOp (loweringOpFin D b) (raisingOpFin D b) := by
  rw [tildeKFin_def, liouvillianFin_def, conjugateOpFin_def, commutatorOp_add_left,
    commutatorOp_sub_right, commutatorOp_sub_right, commutatorOp_self, commutatorOp_self,
    commutatorOp_skew (raisingOpFin D b) (loweringOpFin D b)]
  ext ψ i; simp [two_smul]

/-- Repaired sign in `KCbound.tex:506`: $\tilde{\mathcal{K}} = -2[\mathcal{L}_+, \mathcal{L}_-]$. -/
theorem tildeKFin_eq_neg_two_comm_raising_lowering (D : ℕ) (b : ℕ → ℝ) :
    tildeKFin D b = -(2 : ℂ) • commutatorOp (raisingOpFin D b) (loweringOpFin D b) := by
  rw [tildeKFin_eq_two_comm_lowering_raising,
    commutatorOp_skew (loweringOpFin D b) (raisingOpFin D b), smul_neg, neg_smul]

/-- Coordinate action of $\tilde{\mathcal{K}}$ on `KrylovSpaceFin D`. -/
@[simp]
theorem tildeKFin_ofLp (D : ℕ) (b : ℕ → ℝ) (ψ : KrylovSpaceFin D) (i : Fin D) :
    (tildeKFin D b ψ).ofLp i =
      ((2 * ((if (i : ℕ) + 1 < D then b ((i : ℕ) + 1) ^ 2 else 0) -
        (if 0 < (i : ℕ) then b i ^ 2 else 0)) : ℝ) : ℂ) * ψ.ofLp i := by
  have hlr : (loweringOpFin D b (raisingOpFin D b ψ)).ofLp i =
      if (i : ℕ) + 1 < D then (b ((i : ℕ) + 1) : ℂ) ^ 2 * ψ.ofLp i else 0 := by
    rw [loweringOpFin_ofLp]; split_ifs with h1
    · rw [raisingOpFin_ofLp, dite_eq_left (by dsimp; omega),
        show (⟨((⟨(i : ℕ) + 1, h1⟩ : Fin D) : ℕ) - 1, by omega⟩ : Fin D) = i from
          Fin.ext (Nat.add_sub_cancel _ 1)]; dsimp; ring
    · rfl
  have hrl : (raisingOpFin D b (loweringOpFin D b ψ)).ofLp i =
      if 0 < (i : ℕ) then (b i : ℂ) ^ 2 * ψ.ofLp i else 0 := by
    rw [raisingOpFin_ofLp]; split_ifs with h0
    · have hi0 : ((⟨(i : ℕ) - 1, by omega⟩ : Fin D) : ℕ) + 1 < D := by dsimp; omega
      rw [loweringOpFin_ofLp, dite_eq_left hi0,
        show (⟨((⟨(i : ℕ) - 1, by omega⟩ : Fin D) : ℕ) + 1, hi0⟩ : Fin D) = i from
          Fin.ext (Nat.sub_add_cancel h0)]; dsimp; rw [Nat.sub_add_cancel h0]; ring
    · rfl
  rw [tildeKFin_eq_two_comm_lowering_raising]
  simp only [LinearMap.smul_apply, commutatorOp_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul, hlr, hrl]; split_ifs <;> push_cast <;> ring

/-- Action of $\tilde{\mathcal{K}}$ on the Krylov basis ket $|\mathcal{O}_n\rangle$. -/
theorem tildeKFin_ketFin (D : ℕ) (b : ℕ → ℝ) (n : Fin D) :
    tildeKFin D b (ketFin D n) =
      ((2 * ((if (n : ℕ) + 1 < D then b ((n : ℕ) + 1) ^ 2 else 0) -
        (if 0 < (n : ℕ) then b n ^ 2 else 0)) : ℝ) : ℂ) • ketFin D n := by
  ext i; simp only [tildeKFin_ofLp, ketFin_ofLp, PiLp.smul_apply, smul_eq_mul]
  by_cases hin : i = n
  · subst hin; simp
  · simp [hin]

private lemma b_sq_ite_lt {D : ℕ} {b : ℕ → ℝ} (hb : IsLanczosSeq (D : ℕ∞) b) (n : ℕ) :
    (if n + 1 < D then b (n + 1) ^ 2 else 0) = b (n + 1) ^ 2 := by
  split_ifs with h
  · rfl
  · rw [hb.b_ge_dim (by exact_mod_cast Nat.le_of_not_lt h), zero_pow two_ne_zero]

private lemma b_sq_ite_pos {D : ℕ∞} {b : ℕ → ℝ} (hb : IsLanczosSeq D b) (n : ℕ) :
    (if 0 < n then b n ^ 2 else 0) = b n ^ 2 := by
  split_ifs with h
  · rfl
  · rw [Nat.eq_zero_of_not_pos h, hb.b_zero, zero_pow two_ne_zero]

/-- Diagonal action $\tilde{\mathcal{K}}|\mathcal{O}_n\rangle =
2(b_{n+1}^2 - b_n^2)|\mathcal{O}_n\rangle$ under `IsLanczosSeq (D : ℕ∞) b`. -/
theorem tildeKFin_ketFin_of_isLanczosSeq {D : ℕ} {b : ℕ → ℝ} (hb : IsLanczosSeq (D : ℕ∞) b)
    (n : Fin D) :
    tildeKFin D b (ketFin D n) =
      ((2 * (b ((n : ℕ) + 1) ^ 2 - b n ^ 2) : ℝ) : ℂ) • ketFin D n := by
  rw [tildeKFin_ketFin, b_sq_ite_lt hb, b_sq_ite_pos hb]

/-- $\tilde{\mathcal{K}}$ is symmetric on `KrylovSpaceFin D`. -/
theorem isSymmetric_tildeKFin (D : ℕ) (b : ℕ → ℝ) : (tildeKFin D b).IsSymmetric := fun x y ↦ by
  simp only [PiLp.inner_apply, RCLike.inner_apply, tildeKFin_ofLp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [map_mul, Complex.conj_ofReal]; ring

private lemma comm_complexityOpFin_raisingOpFin (D : ℕ) (b : ℕ → ℝ) :
    commutatorOp (complexityOpFin D) (raisingOpFin D b) = raisingOpFin D b := by
  ext ψ i; simp only [commutatorOp_apply, PiLp.sub_apply, complexityOpFin_ofLp, raisingOpFin_ofLp]
  split_ifs with h0
  · rw [show (((⟨(i : ℕ) - 1, by omega⟩ : Fin D) : ℕ) : ℂ) = ((i : ℕ) : ℂ) - 1 by
      simp [Nat.cast_sub h0]]; ring
  · ring

private lemma comm_complexityOpFin_loweringOpFin (D : ℕ) (b : ℕ → ℝ) :
    commutatorOp (complexityOpFin D) (loweringOpFin D b) = -loweringOpFin D b := by
  ext ψ i; simp only [commutatorOp_apply, PiLp.sub_apply, complexityOpFin_ofLp, loweringOpFin_ofLp,
    LinearMap.neg_apply, PiLp.neg_apply]
  split_ifs
  · simp [Nat.cast_add]; ring
  · simp

/-- Canonical commutator $[\mathcal{K}, \mathcal{L}] = \mathcal{B}$ on `KrylovSpaceFin D`. -/
theorem commutatorOp_complexityOpFin_liouvillianFin (D : ℕ) (b : ℕ → ℝ) :
    commutatorOp (complexityOpFin D) (liouvillianFin D b) = conjugateOpFin D b := by
  rw [liouvillianFin_def, conjugateOpFin_def, commutatorOp_add_right,
    comm_complexityOpFin_raisingOpFin, comm_complexityOpFin_loweringOpFin, sub_eq_add_neg]

/-- Canonical commutator $[\mathcal{K}, \mathcal{B}] = \mathcal{L}$ on `KrylovSpaceFin D`. -/
theorem commutatorOp_complexityOpFin_conjugateOpFin (D : ℕ) (b : ℕ → ℝ) :
    commutatorOp (complexityOpFin D) (conjugateOpFin D b) = liouvillianFin D b := by
  rw [conjugateOpFin_def, liouvillianFin_def, commutatorOp_sub_right,
    comm_complexityOpFin_raisingOpFin, comm_complexityOpFin_loweringOpFin, sub_neg_eq_add]

/-- Second discrete difference of squared Lanczos coefficients:
$f_{\mathrm{App}}(n) = (b_{n+2}^2 - b_{n+1}^2) - (b_{n+1}^2 - b_n^2) = -f_{\mathrm{Methods}}(n)$. -/
def lanczosSecondDiff (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  (b (n + 2) ^ 2 - b (n + 1) ^ 2) - (b (n + 1) ^ 2 - b n ^ 2)

lemma lanczosSecondDiff_def (b : ℕ → ℝ) :
    lanczosSecondDiff b = fun n ↦ (b (n + 2) ^ 2 - b (n + 1) ^ 2) - (b (n + 1) ^ 2 - b n ^ 2) := by
  unfold lanczosSecondDiff; rfl

@[simp]
lemma lanczosSecondDiff_apply (b : ℕ → ℝ) (n : ℕ) :
    lanczosSecondDiff b n = (b (n + 2) ^ 2 - b (n + 1) ^ 2) - (b (n + 1) ^ 2 - b n ^ 2) := by
  unfold lanczosSecondDiff; rfl

private lemma comm_tildeK_plus_term {D : ℕ} {b : ℕ → ℝ} (hb : IsLanczosSeq (D : ℕ∞) b)
    (n : Fin D) (h : (n : ℕ) + 1 < D) :
    ((2 * (b ((n : ℕ) + 1) ^ 2 - b n ^ 2) : ℝ) : ℂ) •
        ((b ((n : ℕ) + 1) : ℂ) • ketFin D ⟨n + 1, h⟩) -
      tildeKFin D b ((b ((n : ℕ) + 1) : ℂ) • ketFin D ⟨n + 1, h⟩) =
      ((-2 * lanczosSecondDiff b n * b ((n : ℕ) + 1) : ℝ) : ℂ) • ketFin D ⟨n + 1, h⟩ := by
  rw [map_smul, tildeKFin_ketFin_of_isLanczosSeq hb ⟨(n : ℕ) + 1, h⟩, smul_smul, smul_smul,
    ← sub_smul]; congr 1; simp only [lanczosSecondDiff_apply]; push_cast; ring

private lemma comm_tildeK_minus_term {D : ℕ} {b : ℕ → ℝ} (hb : IsLanczosSeq (D : ℕ∞) b)
    (n : Fin D) (h : 0 < (n : ℕ)) :
    ((2 * (b ((n : ℕ) + 1) ^ 2 - b n ^ 2) : ℝ) : ℂ) •
        ((b n : ℂ) • ketFin D ⟨n - 1, by omega⟩) -
      tildeKFin D b ((b n : ℂ) • ketFin D ⟨n - 1, by omega⟩) =
      ((2 * lanczosSecondDiff b ((n : ℕ) - 1) * b n : ℝ) : ℂ) • ketFin D ⟨n - 1, by omega⟩ := by
  rw [map_smul, tildeKFin_ketFin_of_isLanczosSeq hb ⟨(n : ℕ) - 1, by omega⟩, smul_smul,
    smul_smul, ← sub_smul]; congr 1
  have h1 : (n : ℕ) - 1 + 1 = (n : ℕ) := Nat.sub_add_cancel h
  have h2 : (n : ℕ) - 1 + 2 = (n : ℕ) + 1 := by omega
  simp only [lanczosSecondDiff_apply, h1, h2]; push_cast; ring

/-- Commutator $[\mathcal{L}, \tilde{\mathcal{K}}]$ on Krylov basis kets (`KCbound.tex:510`). -/
theorem commutator_liouvillian_tildeK_ketFin {D : ℕ} {b : ℕ → ℝ}
    (hb : IsLanczosSeq (D : ℕ∞) b) (n : Fin D) :
    commutatorOp (liouvillianFin D b) (tildeKFin D b) (ketFin D n) =
      (if h : (n : ℕ) + 1 < D then
        ((-2 * lanczosSecondDiff b n * b ((n : ℕ) + 1) : ℝ) : ℂ) • ketFin D ⟨n + 1, h⟩
      else 0) +
      (if h : 0 < (n : ℕ) then
        ((2 * lanczosSecondDiff b ((n : ℕ) - 1) * b n : ℝ) : ℂ) •
          ketFin D ⟨(n : ℕ) - 1, by omega⟩ else 0) := by
  rw [commutatorOp_apply, tildeKFin_ketFin_of_isLanczosSeq hb n, map_smul, liouvillianFin_ketFin,
    smul_add, map_add, add_sub_add_comm]; congr 1
  · split_ifs with h1
    · exact comm_tildeK_plus_term hb n h1
    · simp
  · split_ifs with h0
    · exact comm_tildeK_minus_term hb n h0
    · simp

/-- Commutator $[\mathcal{B}, \tilde{\mathcal{K}}]$ on Krylov basis kets (`KCbound.tex:513`). -/
theorem commutator_conjugate_tildeK_ketFin {D : ℕ} {b : ℕ → ℝ}
    (hb : IsLanczosSeq (D : ℕ∞) b) (n : Fin D) :
    commutatorOp (conjugateOpFin D b) (tildeKFin D b) (ketFin D n) =
      (if h : (n : ℕ) + 1 < D then
        ((-2 * lanczosSecondDiff b n * b ((n : ℕ) + 1) : ℝ) : ℂ) • ketFin D ⟨n + 1, h⟩
      else 0) +
      (if h : 0 < (n : ℕ) then
        ((-2 * lanczosSecondDiff b ((n : ℕ) - 1) * b n : ℝ) : ℂ) •
          ketFin D ⟨(n : ℕ) - 1, by omega⟩ else 0) := by
  rw [commutatorOp_apply, tildeKFin_ketFin_of_isLanczosSeq hb n, map_smul, conjugateOpFin_ketFin,
    smul_sub, map_sub, sub_sub_sub_comm, sub_eq_add_neg]; congr 1
  · split_ifs with h1
    · exact comm_tildeK_plus_term hb n h1
    · simp
  · split_ifs with h0
    · rw [comm_tildeK_minus_term hb n h0, ← neg_smul]; congr 1; push_cast; ring
    · simp

/-! ### 2. Closure Characterization & Lanczos Growth -/

/-- Quadratic-Lanczos condition $2(b_{n+1}^2 - b_n^2) = \alpha n + \gamma$ for all $n < D$
(repaired form of `KCbound.tex:521–523`, matching `KCbound.tex:885`). -/
def IsQuadraticLanczos (D : ℕ∞) (b : ℕ → ℝ) (α γ : ℝ) : Prop :=
  ∀ n : ℕ, (n : ℕ∞) < D → 2 * (b (n + 1) ^ 2 - b n ^ 2) = α * n + γ

lemma isQuadraticLanczos_iff (D : ℕ∞) (b : ℕ → ℝ) (α γ : ℝ) :
    IsQuadraticLanczos D b α γ ↔
      ∀ n : ℕ, (n : ℕ∞) < D → 2 * (b (n + 1) ^ 2 - b n ^ 2) = α * n + γ := by
  unfold IsQuadraticLanczos; rfl

/-- Finite-dimensional complexity-algebra closure $\tilde{\mathcal{K}} =
\alpha\mathcal{K} + \gamma \mathbb{1}$. -/
def IsComplexityAlgebraClosedFin (D : ℕ) (b : ℕ → ℝ) (α γ : ℝ) : Prop :=
  tildeKFin D b = (α : ℂ) • complexityOpFin D + (γ : ℂ) • LinearMap.id

lemma isComplexityAlgebraClosedFin_iff (D : ℕ) (b : ℕ → ℝ) (α γ : ℝ) :
    IsComplexityAlgebraClosedFin D b α γ ↔
      tildeKFin D b = (α : ℂ) • complexityOpFin D + (γ : ℂ) • LinearMap.id := by
  unfold IsComplexityAlgebraClosedFin; rfl

/-- Equivalence between `IsComplexityAlgebraClosedFin` and `IsQuadraticLanczos` for any valid
finite-dimensional Lanczos sequence (`KCbound.tex:528–529, 885`). -/
theorem isComplexityAlgebraClosedFin_iff_isQuadraticLanczos {D : ℕ} {b : ℕ → ℝ}
    (hb : IsLanczosSeq (D : ℕ∞) b) (α γ : ℝ) :
    IsComplexityAlgebraClosedFin D b α γ ↔ IsQuadraticLanczos (D : ℕ∞) b α γ := by
  rw [isComplexityAlgebraClosedFin_iff, isQuadraticLanczos_iff]; constructor
  · intro h n hn
    have hnD : n < D := by exact_mod_cast hn
    have hket := congrArg (fun T : KrylovSpaceFin D →ₗ[ℂ] KrylovSpaceFin D ↦
      (T (ketFin D ⟨n, hnD⟩)).ofLp ⟨n, hnD⟩) h
    rw [tildeKFin_ketFin_of_isLanczosSeq hb ⟨n, hnD⟩] at hket
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      complexityOpFin_ketFin, PiLp.add_apply, PiLp.smul_apply, ketFin_ofLp, ↓reduceIte,
      smul_eq_mul, mul_one] at hket
    exact_mod_cast congrArg Complex.re hket
  · intro h; ext ψ i
    simp only [tildeKFin_ofLp, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      PiLp.add_apply, PiLp.smul_apply, complexityOpFin_ofLp, smul_eq_mul,
      b_sq_ite_lt hb, b_sq_ite_pos hb, h i (by exact_mod_cast i.isLt)]; push_cast; ring

/-- Infinite-dimensional characterization of `IsQuadraticLanczos ⊤ b α γ` via `tildeKInf` and
`complexityOpInf` on the Krylov basis kets `ketInf n`. -/
theorem isQuadraticLanczos_top_iff_tildeKInf_ketInf (b : ℕ → ℝ) (α γ : ℝ) :
    IsQuadraticLanczos ⊤ b α γ ↔
      ∀ n : ℕ, tildeKInf b ⟨ketInf n, ketInf_mem_tildeKInf_domain b n⟩ =
        (α : ℂ) • complexityOpInf ⟨ketInf n, ketInf_mem_complexityOpInf_domain n⟩ +
          (γ : ℂ) • ketInf n := by
  rw [isQuadraticLanczos_iff]; constructor
  · intro h n
    rw [tildeKInf_ketInf, complexityOpInf_ketInf, smul_smul, ← add_smul,
      h n (WithTop.coe_lt_top n)]; push_cast; rfl
  · intro h n _
    have hn := congrArg (fun ψ : KrylovSpaceInf ↦ ψ n) (h n)
    rw [tildeKInf_ketInf, complexityOpInf_ketInf] at hn
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, ketInf_apply,
      ↓reduceIte, smul_eq_mul, mul_one] at hn
    exact_mod_cast congrArg Complex.re hn

/-- Constant discrete second difference `lanczosSecondDiff b n = α / 2` for all `n + 1 < D`
is equivalent to existence of `γ` satisfying `IsQuadraticLanczos D b α γ` (`KCbound.tex:885`). -/
theorem exists_isQuadraticLanczos_iff_lanczosSecondDiff_eq (D : ℕ∞) (b : ℕ → ℝ) (α : ℝ) :
    (∃ γ : ℝ, IsQuadraticLanczos D b α γ) ↔
      ∀ n : ℕ, (n + 1 : ℕ∞) < D → lanczosSecondDiff b n = α / 2 := by
  simp only [isQuadraticLanczos_iff]; constructor
  · rintro ⟨γ, hq⟩ n hn1
    have h1 := hq n (lt_trans (by norm_cast; omega) hn1)
    have h2 := hq (n + 1) (by simpa using hn1)
    rw [lanczosSecondDiff_apply]; push_cast at h2; linarith
  · intro hconst; refine ⟨2 * (b 1 ^ 2 - b 0 ^ 2), fun n hn ↦ ?_⟩
    induction n with
    | zero => simp
    | succ m ih =>
      have ihm := ih (lt_trans (by norm_cast; omega) hn)
      have hc := hconst m (by simpa using hn)
      rw [lanczosSecondDiff_apply] at hc
      push_cast; linarith

/-- Explicit constant-term form `γ = 2 * b 1 ^ 2` when `0 < D` and `b 0 = 0`. -/
theorem isQuadraticLanczos_iff_lanczosSecondDiff_eq {D : ℕ∞} {b : ℕ → ℝ} (hD : 0 < D)
    (hb0 : b 0 = 0) (α : ℝ) :
    IsQuadraticLanczos D b α (2 * b 1 ^ 2) ↔
      ∀ n : ℕ, (n + 1 : ℕ∞) < D → lanczosSecondDiff b n = α / 2 := by
  constructor
  · exact fun hq ↦ (exists_isQuadraticLanczos_iff_lanczosSecondDiff_eq D b α).mp ⟨_, hq⟩
  · intro hconst
    obtain ⟨γ, hq⟩ := (exists_isQuadraticLanczos_iff_lanczosSecondDiff_eq D b α).mpr hconst
    have h0 := hq 0 hD; rw [hb0] at h0
    rwa [← show γ = 2 * b 1 ^ 2 by simpa using h0.symm]

/-- Closed-form squared Lanczos growth (`KCbound.tex:373, 886–891`) under `IsLanczosSeq`. -/
theorem isQuadraticLanczos_iff_sq_eq {D : ℕ∞} {b : ℕ → ℝ} (hb : IsLanczosSeq D b) (α γ : ℝ) :
    IsQuadraticLanczos D b α γ ↔
      ∀ n : ℕ, (n : ℕ∞) ≤ D →
        b n ^ 2 = (1 / 4 : ℝ) * α * (n : ℝ) * ((n : ℝ) - 1) + (1 / 2 : ℝ) * γ * (n : ℝ) := by
  rw [isQuadraticLanczos_iff]; constructor
  · intro hq n hn
    induction n with
    | zero => simp [hb.b_zero]
    | succ m ih =>
      have hm_lt : (m : ℕ∞) < D := lt_of_lt_of_le (by norm_cast; omega) hn
      have ihm := ih hm_lt.le; have hqm := hq m hm_lt; push_cast; linarith
  · intro hsq n hn
    have hn1_le : ((n + 1 : ℕ) : ℕ∞) ≤ D := by
      cases D with
      | top => exact le_top
      | coe d => exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hn)
    have h1 := hsq n hn.le; have h2 := hsq (n + 1) hn1_le; push_cast at h2; linarith

/-- Explicit square-root Lanczos growth formula `Eq. (Lanczos growth)` (`KCbound.tex:373`). -/
theorem b_eq_sqrt_of_isQuadraticLanczos {D : ℕ∞} {b : ℕ → ℝ} (hb : IsLanczosSeq D b)
    {α γ : ℝ} (hq : IsQuadraticLanczos D b α γ) {n : ℕ} (hn : (n : ℕ∞) ≤ D) :
    b n =
      Real.sqrt ((1 / 4 : ℝ) * α * (n : ℝ) * ((n : ℝ) - 1) + (1 / 2 : ℝ) * γ * (n : ℝ)) := by
  rw [← (isQuadraticLanczos_iff_sq_eq hb α γ).mp hq n hn, Real.sqrt_sq (hb.b_nonneg n)]

/-- On any quadratic Lanczos sequence with `0 < D` and `b 0 = 0`, $\gamma = 2 b_1^2$. -/
theorem gamma_eq_two_mul_b_one_sq {D : ℕ∞} {b : ℕ → ℝ} (hD : 0 < D) (hb0 : b 0 = 0)
    {α γ : ℝ} (hq : IsQuadraticLanczos D b α γ) : γ = 2 * b 1 ^ 2 := by
  have h0 := hq 0 hD; rw [hb0] at h0; simpa using h0.symm

theorem gamma_pos_of_isStrictLanczosSeq {D : ℕ∞} {b : ℕ → ℝ} (hD : 2 ≤ D)
    (hb : IsStrictLanczosSeq D b) {α γ : ℝ} (hq : IsQuadraticLanczos D b α γ) : 0 < γ := by
  rw [gamma_eq_two_mul_b_one_sq (lt_of_lt_of_le (by norm_num) hD) hb.toIsLanczosSeq.b_zero hq]
  exact mul_pos two_pos (sq_pos_of_pos (hb.b_pos le_rfl (lt_of_lt_of_le (by norm_num) hD)))

/-- For finite Krylov dimension `D ≥ 1`, `α * (D - 1) + 2 * γ = 0` (`KCbound.tex:341`). -/
theorem alpha_mul_sub_one_add_two_gamma_eq_zero {D : ℕ} (hD : 0 < D) {b : ℕ → ℝ}
    (hb : IsLanczosSeq (D : ℕ∞) b) {α γ : ℝ} (hq : IsQuadraticLanczos (D : ℕ∞) b α γ) :
    α * ((D : ℝ) - 1) + 2 * γ = 0 := by
  have hDsq := (isQuadraticLanczos_iff_sq_eq hb α γ).mp hq D le_rfl
  rw [hb.b_ge_dim le_rfl, zero_pow two_ne_zero] at hDsq
  exact (mul_eq_zero.mp (show (D : ℝ) * (α * ((D : ℝ) - 1) + 2 * γ) = 0 by linarith)).resolve_left
    (Nat.cast_ne_zero.mpr hD.ne')

/-- For finite Krylov dimension `D ≥ 2`, $\alpha = -\frac{2\gamma}{D - 1}$ (`KCbound.tex:341`). -/
theorem alpha_eq_neg_two_gamma_div {D : ℕ} (hD : 2 ≤ D) {b : ℕ → ℝ}
    (hb : IsLanczosSeq (D : ℕ∞) b) {α γ : ℝ} (hq : IsQuadraticLanczos (D : ℕ∞) b α γ) :
    α = -(2 * γ) / ((D : ℝ) - 1) := by
  have hrel := alpha_mul_sub_one_add_two_gamma_eq_zero (by omega) hb hq
  have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hsub : (D : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hsub]; linarith

/-- For strict finite-dimensional Lanczos sequences with `2 ≤ D`, closure forces `α < 0`. -/
theorem alpha_neg_of_isStrictLanczosSeq {D : ℕ} (hD : 2 ≤ D) {b : ℕ → ℝ}
    (hb : IsStrictLanczosSeq (D : ℕ∞) b) {α γ : ℝ}
    (hq : IsQuadraticLanczos (D : ℕ∞) b α γ) : α < 0 := by
  have hγ := gamma_pos_of_isStrictLanczosSeq (by exact_mod_cast hD) hb hq
  rw [alpha_eq_neg_two_gamma_div hD hb.toIsLanczosSeq hq]
  have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  exact div_neg_of_neg_of_pos (by linarith) (by linarith)

/-- For infinite Krylov dimension `D = ⊤`, closure forces `α ≥ 0` (`KCbound.tex:341`). -/
theorem alpha_nonneg_of_isQuadraticLanczos_top {b : ℕ → ℝ} (hb : IsLanczosSeq ⊤ b)
    {α γ : ℝ} (hq : IsQuadraticLanczos ⊤ b α γ) : 0 ≤ α := by
  by_contra hlt; push Not at hlt
  have hγ : 0 ≤ γ := by rw [gamma_eq_two_mul_b_one_sq (by norm_num) hb.b_zero hq]; positivity
  have hdiv : 2 * γ / α ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by linarith) hlt.le
  obtain ⟨N, hN⟩ := exists_nat_gt (1 - 2 * γ / α)
  have hmul : 2 * γ / α * α = 2 * γ := div_mul_cancel₀ _ hlt.ne
  have hsq := (isQuadraticLanczos_iff_sq_eq hb α γ).mp hq N le_top
  have hNpos : (0 : ℝ) < N := by linarith
  have hlin : α * ((N : ℝ) - 1) + 2 * γ < 0 := by nlinarith [hmul]
  have hneg : b N ^ 2 < 0 := by rw [hsq]; nlinarith [mul_neg_of_pos_of_neg hNpos hlin]
  linarith [sq_nonneg (b N)]

/-- Under `IsComplexityAlgebraClosedFin D b α γ`, $[\tilde{\mathcal{K}}, \mathcal{L}] =
\alpha\mathcal{B}$. -/
theorem commutatorOp_tildeKFin_liouvillianFin {D : ℕ} {b : ℕ → ℝ} {α γ : ℝ}
    (hclosed : IsComplexityAlgebraClosedFin D b α γ) :
    commutatorOp (tildeKFin D b) (liouvillianFin D b) = (α : ℂ) • conjugateOpFin D b := by
  rw [(isComplexityAlgebraClosedFin_iff D b α γ).mp hclosed, commutatorOp_add_left,
    commutatorOp_smul_left, commutatorOp_smul_left, commutatorOp_id_left,
    commutatorOp_complexityOpFin_liouvillianFin, smul_zero, add_zero]

/-- Under `IsComplexityAlgebraClosedFin D b α γ`, $[\tilde{\mathcal{K}}, \mathcal{B}] =
\alpha\mathcal{L}$. -/
theorem commutatorOp_tildeKFin_conjugateOpFin {D : ℕ} {b : ℕ → ℝ} {α γ : ℝ}
    (hclosed : IsComplexityAlgebraClosedFin D b α γ) :
    commutatorOp (tildeKFin D b) (conjugateOpFin D b) = (α : ℂ) • liouvillianFin D b := by
  rw [(isComplexityAlgebraClosedFin_iff D b α γ).mp hclosed, commutatorOp_add_left,
    commutatorOp_smul_left, commutatorOp_smul_left, commutatorOp_id_left,
    commutatorOp_complexityOpFin_conjugateOpFin, smul_zero, add_zero]

/-- Under `IsComplexityAlgebraClosedFin D b α γ`, $[\tilde{\mathcal{K}}, \mathcal{L}_+] =
\alpha\mathcal{L}_+$. -/
theorem commutatorOp_tildeKFin_raisingOpFin {D : ℕ} {b : ℕ → ℝ} {α γ : ℝ}
    (hclosed : IsComplexityAlgebraClosedFin D b α γ) :
    commutatorOp (tildeKFin D b) (raisingOpFin D b) = (α : ℂ) • raisingOpFin D b := by
  have hsum : liouvillianFin D b + conjugateOpFin D b = (2 : ℂ) • raisingOpFin D b := by
    rw [liouvillianFin_def, conjugateOpFin_def, two_smul]; abel
  have h : (2 : ℂ) • commutatorOp (tildeKFin D b) (raisingOpFin D b) =
      (2 : ℂ) • ((α : ℂ) • raisingOpFin D b) := by
    rw [← commutatorOp_smul_right, ← hsum, commutatorOp_add_right,
      commutatorOp_tildeKFin_liouvillianFin hclosed,
      commutatorOp_tildeKFin_conjugateOpFin hclosed, ← smul_add, add_comm, hsum, smul_comm]
  exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h

/-- Under `IsComplexityAlgebraClosedFin D b α γ`, $[\tilde{\mathcal{K}}, \mathcal{L}_-] =
-\alpha\mathcal{L}_-$. -/
theorem commutatorOp_tildeKFin_loweringOpFin {D : ℕ} {b : ℕ → ℝ} {α γ : ℝ}
    (hclosed : IsComplexityAlgebraClosedFin D b α γ) :
    commutatorOp (tildeKFin D b) (loweringOpFin D b) = ((-α : ℝ) : ℂ) • loweringOpFin D b := by
  have hdiff : liouvillianFin D b - conjugateOpFin D b = (2 : ℂ) • loweringOpFin D b := by
    rw [liouvillianFin_def, conjugateOpFin_def, two_smul]; abel
  have h : (2 : ℂ) • commutatorOp (tildeKFin D b) (loweringOpFin D b) =
      (2 : ℂ) • (((-α : ℝ) : ℂ) • loweringOpFin D b) := by
    rw [← commutatorOp_smul_right, ← hdiff, commutatorOp_sub_right,
      commutatorOp_tildeKFin_liouvillianFin hclosed,
      commutatorOp_tildeKFin_conjugateOpFin hclosed, ← smul_sub,
      show conjugateOpFin D b - liouvillianFin D b = -((2 : ℂ) • loweringOpFin D b) by
        rw [← hdiff]; abel,
      smul_neg, smul_comm, Complex.ofReal_neg, neg_smul, smul_neg]
  exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h

/-- Closed complexity algebra relations (`Eq. (algebra closure)`, `KCbound.tex:343, 525`). -/
theorem algebra_closure {D : ℕ} {b : ℕ → ℝ} {α γ : ℝ}
    (hclosed : IsComplexityAlgebraClosedFin D b α γ) :
    commutatorOp (liouvillianFin D b) (conjugateOpFin D b) = tildeKFin D b ∧
    commutatorOp (tildeKFin D b) (liouvillianFin D b) = (α : ℂ) • conjugateOpFin D b ∧
    commutatorOp (tildeKFin D b) (conjugateOpFin D b) = (α : ℂ) • liouvillianFin D b :=
  ⟨(tildeKFin_def D b).symm, commutatorOp_tildeKFin_liouvillianFin hclosed,
    commutatorOp_tildeKFin_conjugateOpFin hclosed⟩

private lemma ketFin_dite_ofLp {D : ℕ} (P : Prop) [Decidable P] (f : P → ℂ)
    (idx : P → Fin D) (k : Fin D) :
    (if h : P then f h • ketFin D (idx h) else 0).ofLp k =
      if h : P then (if k = idx h then f h else 0) else 0 := by
  split_ifs with h hk <;> simp [ketFin_ofLp, *]

/-- Converse of complexity algebra closure (`KCbound.tex:519–529`): if `2 ≤ D`, `b` is a strict
Lanczos sequence, and $[\tilde{\mathcal{K}}, \mathcal{L}] = c_1 \mathcal{L} + c_2 \mathcal{B} +
c_3 \tilde{\mathcal{K}}$, then `c₁ = 0`, `c₃ = 0`, `IsComplexityAlgebraClosedFin`, and
`IsQuadraticLanczos` hold. -/
theorem complexity_algebra_closed_of_commutator_eq {D : ℕ} (hD : 2 ≤ D) {b : ℕ → ℝ}
    (hb : IsStrictLanczosSeq (D : ℕ∞) b) {c₁ c₂ c₃ : ℂ}
    (hspan : commutatorOp (tildeKFin D b) (liouvillianFin D b) =
      c₁ • liouvillianFin D b + c₂ • conjugateOpFin D b + c₃ • tildeKFin D b) :
    c₁ = 0 ∧ c₃ = 0 ∧ ∃ α γ : ℝ,
      c₂ = (α : ℂ) ∧ IsComplexityAlgebraClosedFin D b α γ ∧ IsQuadraticLanczos (D : ℕ∞) b α γ := by
  have h0D : 0 < D := by omega
  have h1D : 1 < D := by omega
  have hdiag0 := congrArg (fun T : KrylovSpaceFin D →ₗ[ℂ] KrylovSpaceFin D ↦
    (T (ketFin D ⟨0, h0D⟩)).ofLp ⟨0, h0D⟩) hspan
  rw [commutatorOp_skew, LinearMap.neg_apply, PiLp.neg_apply,
    commutator_liouvillian_tildeK_ketFin hb.toIsLanczosSeq ⟨0, h0D⟩] at hdiag0
  simp only [LinearMap.add_apply, LinearMap.smul_apply, PiLp.add_apply, PiLp.smul_apply,
    liouvillianFin_ketFin, conjugateOpFin_ketFin,
    tildeKFin_ketFin_of_isLanczosSeq hb.toIsLanczosSeq, smul_eq_mul, ketFin_ofLp, ↓reduceIte,
    mul_one, Fin.ext_iff, lt_self_iff_false, ↓reduceDIte, h1D,
    show (0 : ℕ) ≠ 0 + 1 by omega, add_zero, sub_zero] at hdiag0
  have hb1 : b 1 ≠ 0 := hb.b_ne_zero le_rfl (by exact_mod_cast h1D)
  have hc3 : c₃ = 0 := by
    have hnz : ((2 * (b 1 ^ 2 - b 0 ^ 2) : ℝ) : ℂ) ≠ 0 := by
      rw [hb.toIsLanczosSeq.b_zero, zero_pow two_ne_zero, sub_zero]
      exact_mod_cast (mul_pos two_pos (sq_pos_of_ne_zero hb1)).ne'
    exact (mul_eq_zero.mp (by simpa using hdiag0.symm)).resolve_right hnz
  have hstep : ∀ n : ℕ, (hn1 : n + 1 < D) →
      c₁ + c₂ = ((2 * lanczosSecondDiff b n : ℝ) : ℂ) ∧
      c₁ - c₂ = ((-2 * lanczosSecondDiff b n : ℝ) : ℂ) := fun n hn1 ↦ by
    have hbn1 : (b (n + 1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hb.b_ne_zero (by omega) (by exact_mod_cast hn1))
    have hup := congrArg (fun T : KrylovSpaceFin D →ₗ[ℂ] KrylovSpaceFin D ↦
      (T (ketFin D ⟨n, by omega⟩)).ofLp ⟨n + 1, hn1⟩) hspan
    rw [commutatorOp_skew, LinearMap.neg_apply, PiLp.neg_apply,
      commutator_liouvillian_tildeK_ketFin hb.toIsLanczosSeq ⟨n, by omega⟩] at hup
    simp only [hc3, zero_smul, add_zero, LinearMap.add_apply, LinearMap.smul_apply,
      PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, liouvillianFin_ketFin,
      conjugateOpFin_ketFin, smul_eq_mul, ketFin_dite_ofLp, ketFin_ofLp, Fin.ext_iff, hn1,
      ↓reduceDIte, ↓reduceIte, show n + 1 ≠ n - 1 by omega, dite_eq_ite, ite_self,
      add_zero, sub_zero] at hup
    have hdn := congrArg (fun T : KrylovSpaceFin D →ₗ[ℂ] KrylovSpaceFin D ↦
      (T (ketFin D ⟨n + 1, hn1⟩)).ofLp ⟨n, by omega⟩) hspan
    rw [commutatorOp_skew, LinearMap.neg_apply, PiLp.neg_apply,
      commutator_liouvillian_tildeK_ketFin hb.toIsLanczosSeq ⟨n + 1, hn1⟩] at hdn
    simp only [hc3, zero_smul, add_zero, LinearMap.add_apply, LinearMap.smul_apply,
      PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, liouvillianFin_ketFin,
      conjugateOpFin_ketFin, smul_eq_mul, ketFin_dite_ofLp, ketFin_ofLp, Fin.ext_iff,
      Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel, ↓reduceIte,
      show n ≠ n + 1 + 1 by omega, dite_eq_ite, ite_self, zero_add, zero_sub] at hdn
    exact ⟨mul_right_cancel₀ hbn1 (by push_cast at hup ⊢; linear_combination -hup),
      mul_right_cancel₀ hbn1 (by push_cast at hdn ⊢; linear_combination -hdn)⟩
  obtain ⟨hp0, hm0⟩ := hstep 0 h1D
  have hc1 : c₁ = 0 := by
    have h2 : (2 : ℂ) * c₁ = 0 := by push_cast at hp0 hm0; linear_combination hp0 + hm0
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hc2 : c₂ = ((2 * lanczosSecondDiff b 0 : ℝ) : ℂ) := by linear_combination hp0 - hc1
  let α : ℝ := 2 * lanczosSecondDiff b 0
  let γ : ℝ := 2 * b 1 ^ 2
  have hconst : ∀ n : ℕ, (n + 1 : ℕ∞) < (D : ℕ∞) → lanczosSecondDiff b n = α / 2 := fun n hn1 ↦ by
    obtain ⟨hpn, _⟩ := hstep n (by exact_mod_cast hn1)
    rw [hc1, zero_add, hc2] at hpn
    have hre := congrArg Complex.re hpn
    simp only [Complex.ofReal_re] at hre; dsimp [α]; linarith
  have hq : IsQuadraticLanczos (D : ℕ∞) b α γ :=
    (isQuadraticLanczos_iff_lanczosSecondDiff_eq (by exact_mod_cast h0D)
      hb.toIsLanczosSeq.b_zero α).mpr hconst
  exact ⟨hc1, hc3, α, γ, hc2,
    (isComplexityAlgebraClosedFin_iff_isQuadraticLanczos hb.toIsLanczosSeq α γ).mpr hq, hq⟩

/-- Iff characterization of Lie-span closure for strict Lanczos sequences with `2 ≤ D`. -/
theorem commutator_tildeKFin_liouvillianFin_mem_span_iff {D : ℕ} (hD : 2 ≤ D) {b : ℕ → ℝ}
    (hb : IsStrictLanczosSeq (D : ℕ∞) b) :
    commutatorOp (tildeKFin D b) (liouvillianFin D b) ∈
        Submodule.span ℂ {liouvillianFin D b, conjugateOpFin D b, tildeKFin D b} ↔
      ∃ α γ : ℝ, IsComplexityAlgebraClosedFin D b α γ := by
  constructor
  · intro hmem
    rw [Submodule.mem_span_insert] at hmem; obtain ⟨c₁, y, hy, h1⟩ := hmem
    rw [Submodule.mem_span_insert] at hy; obtain ⟨c₂, z, hz, h2⟩ := hy
    rw [Submodule.mem_span_singleton] at hz; obtain ⟨c₃, h3⟩ := hz
    obtain ⟨_, _, α, γ, _, hcl, _⟩ := complexity_algebra_closed_of_commutator_eq hD hb
      (show commutatorOp (tildeKFin D b) (liouvillianFin D b) =
        c₁ • liouvillianFin D b + c₂ • conjugateOpFin D b + c₃ • tildeKFin D b by
          rw [h1, h2, h3]; abel)
    exact ⟨α, γ, hcl⟩
  · rintro ⟨α, γ, hcl⟩
    rw [commutatorOp_tildeKFin_liouvillianFin hcl]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- Two-bracket Lie-span characterization of complexity algebra closure for strict Lanczos
sequences with `2 ≤ D` (`KCbound.tex:508`): both $[\tilde{\mathcal{K}}, \mathcal{L}]$ and
$[\tilde{\mathcal{K}}, \mathcal{B}]$ lie in the complex span of
$\{\mathcal{L}, \mathcal{B}, \tilde{\mathcal{K}}\}$ iff `IsComplexityAlgebraClosedFin` holds. -/
theorem commutator_tildeKFin_mem_span_iff {D : ℕ} (hD : 2 ≤ D) {b : ℕ → ℝ}
    (hb : IsStrictLanczosSeq (D : ℕ∞) b) :
    (commutatorOp (tildeKFin D b) (liouvillianFin D b) ∈
        Submodule.span ℂ {liouvillianFin D b, conjugateOpFin D b, tildeKFin D b} ∧
      commutatorOp (tildeKFin D b) (conjugateOpFin D b) ∈
        Submodule.span ℂ {liouvillianFin D b, conjugateOpFin D b, tildeKFin D b}) ↔
      ∃ α γ : ℝ, IsComplexityAlgebraClosedFin D b α γ := by
  constructor
  · rintro ⟨hL, _⟩
    exact (commutator_tildeKFin_liouvillianFin_mem_span_iff hD hb).mp hL
  · rintro ⟨α, γ, hcl⟩
    refine ⟨(commutator_tildeKFin_liouvillianFin_mem_span_iff hD hb).mpr ⟨α, γ, hcl⟩, ?_⟩
    rw [commutatorOp_tildeKFin_conjugateOpFin hcl]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-! ### 3. Reduction to $\mathrm{SU}(2)$, $\mathrm{SL}(2, \mathbb{R})$, and $\mathrm{HW}$ -/

/-- Rescaled ladder operator $J_+ = \nu^{-1}\mathcal{L}_+$ (`KCbound.tex:537`). -/
def JplusFin (D : ℕ) (b : ℕ → ℝ) (ν : ℝ) : KrylovSpaceFin D →ₗ[ℂ] KrylovSpaceFin D :=
  (ν⁻¹ : ℂ) • raisingOpFin D b

/-- Rescaled ladder operator $J_- = \nu^{-1}\mathcal{L}_-$ (`KCbound.tex:537`). -/
def JminusFin (D : ℕ) (b : ℕ → ℝ) (ν : ℝ) : KrylovSpaceFin D →ₗ[ℂ] KrylovSpaceFin D :=
  (ν⁻¹ : ℂ) • loweringOpFin D b

/-- Rescaled Cartan operator $J_0 = -(2\nu^2)^{-1}\tilde{\mathcal{K}}$ (`KCbound.tex:537`). -/
def JzeroFin (D : ℕ) (b : ℕ → ℝ) (ν : ℝ) : KrylovSpaceFin D →ₗ[ℂ] KrylovSpaceFin D :=
  ((-(2 * ν ^ 2)⁻¹ : ℝ) : ℂ) • tildeKFin D b

lemma JplusFin_def (D : ℕ) (b : ℕ → ℝ) (ν : ℝ) :
    JplusFin D b ν = (ν⁻¹ : ℂ) • raisingOpFin D b := by unfold JplusFin; rfl

lemma JminusFin_def (D : ℕ) (b : ℕ → ℝ) (ν : ℝ) :
    JminusFin D b ν = (ν⁻¹ : ℂ) • loweringOpFin D b := by unfold JminusFin; rfl

lemma JzeroFin_def (D : ℕ) (b : ℕ → ℝ) (ν : ℝ) :
    JzeroFin D b ν = ((-(2 * ν ^ 2)⁻¹ : ℝ) : ℂ) • tildeKFin D b := by unfold JzeroFin; rfl

/-- Universal rescaled bracket $[J_+, J_-] = J_0$ (`KCbound.tex:539`). -/
theorem commutatorOp_JplusFin_JminusFin (D : ℕ) (b : ℕ → ℝ) {ν : ℝ} (hν : ν ≠ 0) :
    commutatorOp (JplusFin D b ν) (JminusFin D b ν) = JzeroFin D b ν := by
  rw [JplusFin_def, JminusFin_def, JzeroFin_def, commutatorOp_smul_left, commutatorOp_smul_right]
  have hcomm : commutatorOp (raisingOpFin D b) (loweringOpFin D b) =
      (-(2 : ℂ)⁻¹) • tildeKFin D b := by
    rw [tildeKFin_eq_neg_two_comm_raising_lowering, smul_smul]; norm_num
  rw [hcomm, smul_smul, smul_smul]; congr 1; push_cast; field_simp [hν]

/-- Rescaled bracket $[J_0, J_+] = -\frac{\alpha}{2\nu^2} J_+$ (`KCbound.tex:539`). -/
theorem commutatorOp_JzeroFin_JplusFin {D : ℕ} {b : ℕ → ℝ} {α γ : ℝ}
    (hclosed : IsComplexityAlgebraClosedFin D b α γ) (ν : ℝ) :
    commutatorOp (JzeroFin D b ν) (JplusFin D b ν) =
      ((-(α / (2 * ν ^ 2)) : ℝ) : ℂ) • JplusFin D b ν := by
  rw [JzeroFin_def, JplusFin_def, commutatorOp_smul_left, commutatorOp_smul_right,
    commutatorOp_tildeKFin_raisingOpFin hclosed, smul_smul, smul_smul, smul_smul]
  congr 1; push_cast
  by_cases hν : ν = 0
  · simp [hν]
  · field_simp [hν]

/-- Rescaled bracket $[J_0, J_-] = \frac{\alpha}{2\nu^2} J_-$ (`KCbound.tex:539`). -/
theorem commutatorOp_JzeroFin_JminusFin {D : ℕ} {b : ℕ → ℝ} {α γ : ℝ}
    (hclosed : IsComplexityAlgebraClosedFin D b α γ) (ν : ℝ) :
    commutatorOp (JzeroFin D b ν) (JminusFin D b ν) =
      ((α / (2 * ν ^ 2) : ℝ) : ℂ) • JminusFin D b ν := by
  rw [JzeroFin_def, JminusFin_def, commutatorOp_smul_left, commutatorOp_smul_right,
    commutatorOp_tildeKFin_loweringOpFin hclosed, smul_smul, smul_smul, smul_smul]
  congr 1; push_cast
  by_cases hν : ν = 0
  · simp [hν]
  · field_simp [hν]

/-- Equivalence between `Eq. (algebra closure)` in `(L, B, tildeK)` and the ladder form in
`(L_+, L_-, tildeK)` in any real Lie algebra. -/
theorem lie_ladder_iff_algebra_closure {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (Lp Lm tildeK : L) (α : ℝ) :
    (⁅Lp + Lm, Lp - Lm⁆ = tildeK ∧ ⁅tildeK, Lp + Lm⁆ = α • (Lp - Lm) ∧
      ⁅tildeK, Lp - Lm⁆ = α • (Lp + Lm)) ↔
    (⁅Lp, Lm⁆ = (-(1 / 2 : ℝ)) • tildeK ∧ ⁅tildeK, Lp⁆ = α • Lp ∧ ⁅tildeK, Lm⁆ = (-α) • Lm) := by
  have hbr : ⁅Lp + Lm, Lp - Lm⁆ = (-2 : ℝ) • ⁅Lp, Lm⁆ := by
    rw [add_lie, lie_sub, lie_sub, lie_self, lie_self, ← lie_skew Lm Lp]; module
  constructor
  · rintro ⟨hlb, htl, htb⟩
    have hlm2 : (-2 : ℝ) • ⁅Lp, Lm⁆ = tildeK := by rwa [← hbr]
    have hlm : ⁅Lp, Lm⁆ = (-(1 / 2 : ℝ)) • tildeK := by
      simpa [smul_smul] using congrArg (fun x : L ↦ (-(1 / 2 : ℝ)) • x) hlm2
    have htp2 : (2 : ℝ) • ⁅tildeK, Lp⁆ = (2 : ℝ) • (α • Lp) := by
      have := congrArg₂ (· + ·) htl htb
      rw [← lie_add, show (Lp + Lm) + (Lp - Lm) = (2 : ℝ) • Lp by module, lie_smul] at this
      rw [this]; module
    have htm2 : (2 : ℝ) • ⁅tildeK, Lm⁆ = (2 : ℝ) • ((-α) • Lm) := by
      have := congrArg₂ (· - ·) htl htb
      rw [← lie_sub, show (Lp + Lm) - (Lp - Lm) = (2 : ℝ) • Lm by module, lie_smul] at this
      rw [this]; module
    exact ⟨hlm, smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) htp2,
      smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) htm2⟩
  · rintro ⟨hlm, htp, htm⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hbr, hlm]; module
    · rw [lie_add, htp, htm]; module
    · rw [lie_sub, htp, htm]; module

private lemma complexity_pos_sl2_relations {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {Lp Lm tildeK : L} {α : ℝ} (hα : 0 < α) (hlm : ⁅Lp, Lm⁆ = (-(1 / 2 : ℝ)) • tildeK)
    (htp : ⁅tildeK, Lp⁆ = α • Lp) (htm : ⁅tildeK, Lm⁆ = (-α) • Lm) :
    let ν := Real.sqrt (α / 2)
    let E := Real.sqrt 2 • (ν⁻¹ • Lp)
    let F := -Real.sqrt 2 • (ν⁻¹ • Lm)
    let H := -(2 : ℝ) • (-(2 * ν ^ 2)⁻¹ • tildeK)
    ⁅E, F⁆ = H ∧ ⁅H, E⁆ = (2 : ℝ) • E ∧ ⁅H, F⁆ = -((2 : ℝ) • F) := by
  intro ν E F H
  have hν2 : ν ^ 2 = α / 2 := Real.sq_sqrt (by positivity)
  have h2ν : 2 * ν ^ 2 = α := by linarith
  have hH_eq : H = (2 / α) • tildeK := by
    dsimp [H]; rw [h2ν, smul_smul]; congr 1; field_simp [hα.ne']
  refine ⟨?_, ?_, ?_⟩
  · dsimp [E, F]; simp only [smul_lie, lie_smul, hlm, hH_eq, smul_smul]; congr 1
    calc _ = (Real.sqrt 2 * Real.sqrt 2) * (ν ^ 2)⁻¹ * (1 / 2) := by ring
      _ = 2 * (α / 2)⁻¹ * (1 / 2) := by rw [Real.mul_self_sqrt zero_le_two, hν2]
      _ = 2 / α := by field_simp [hα.ne']
  · dsimp [E]; simp only [hH_eq, smul_lie, lie_smul, htp, smul_smul]; congr 1; field_simp [hα.ne']
  · dsimp [F]; simp only [hH_eq, smul_lie, lie_smul, htm, smul_smul, ← neg_smul]
    congr 1; field_simp [hα.ne']

/-- Case $\alpha > 0$ ($\mathrm{SL}(2, \mathbb{R})$): explicit `IsSl2Triple` in any real Lie algebra
satisfying the closed complexity algebra relations with $2\nu^2 = \alpha$ (`KCbound.tex:544`). -/
theorem isSl2Triple_of_complexity_pos {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {Lp Lm tildeK : L} {α : ℝ} (hα : 0 < α) (htk : tildeK ≠ 0)
    (hlm : ⁅Lp, Lm⁆ = (-(1 / 2 : ℝ)) • tildeK)
    (htp : ⁅tildeK, Lp⁆ = α • Lp) (htm : ⁅tildeK, Lm⁆ = (-α) • Lm) :
    let ν := Real.sqrt (α / 2)
    IsSl2Triple (-(2 : ℝ) • (-(2 * ν ^ 2)⁻¹ • tildeK))
      (Real.sqrt 2 • (ν⁻¹ • Lp)) (-Real.sqrt 2 • (ν⁻¹ • Lm)) := by
  intro ν
  have h2ν : 2 * ν ^ 2 = α := by dsimp [ν]; rw [Real.sq_sqrt (by positivity)]; ring
  have hH_ne : -(2 : ℝ) • (-(2 * ν ^ 2)⁻¹ • tildeK) ≠ 0 := by
    rw [h2ν, smul_smul]; intro h0
    have h1 := congrArg (fun x : L ↦ (α / 2) • x) h0
    rw [smul_smul, smul_zero, show α / 2 * (-2 * -α⁻¹) = 1 by field_simp [hα.ne'], one_smul] at h1
    exact htk h1
  obtain ⟨hef, hhe, hhf⟩ := complexity_pos_sl2_relations hα hlm htp htm
  exact ⟨hH_ne, hef, by simpa only [two_smul] using hhe, by simpa only [two_smul] using hhf⟩

/-- Explicit Lie algebra homomorphism `LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L` for
$\alpha > 0$. -/
def slTwoRealHomOfClosed {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (Lp Lm tildeK : L) {α : ℝ} (hα : 0 < α) (hlm : ⁅Lp, Lm⁆ = (-(1 / 2 : ℝ)) • tildeK)
    (htp : ⁅tildeK, Lp⁆ = α • Lp) (htm : ⁅tildeK, Lm⁆ = (-α) • Lm) :
    LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L :=
  let hrel := complexity_pos_sl2_relations hα hlm htp htm
  TauCeti.lieHomOfSl2Basis (TauCeti.slFinTwoBasis ℝ)
    (TauCeti.lie_slFinTwoBasis_zero_one ℝ) (TauCeti.lie_slFinTwoBasis_two_zero ℝ)
    (TauCeti.lie_slFinTwoBasis_two_one ℝ) _ _ _ hrel.1 hrel.2.1 hrel.2.2

theorem slTwoRealHomOfClosed_apply {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (Lp Lm tildeK : L) {α : ℝ} (hα : 0 < α) (hlm : ⁅Lp, Lm⁆ = (-(1 / 2 : ℝ)) • tildeK)
    (htp : ⁅tildeK, Lp⁆ = α • Lp) (htm : ⁅tildeK, Lm⁆ = (-α) • Lm) (k : Fin 3) :
    let ν := Real.sqrt (α / 2)
    slTwoRealHomOfClosed Lp Lm tildeK hα hlm htp htm (TauCeti.slFinTwoBasis ℝ k) =
      ![Real.sqrt 2 • (ν⁻¹ • Lp), -Real.sqrt 2 • (ν⁻¹ • Lm),
        -(2 : ℝ) • (-(2 * ν ^ 2)⁻¹ • tildeK)] k :=
  TauCeti.lieHomOfSl2Basis_apply (L' := L) (TauCeti.slFinTwoBasis ℝ) _ _ _ _ _ _ _ _ _ k

/-- Standard `su(2)` generator $S_1 = -\frac{i}{2}\sigma_x$ in `LieAlgebra.Unitary.su (Fin 2)`. -/
def suFinTwoGen0 : LieAlgebra.Unitary.su (Fin 2) :=
  ⟨!![0, -Complex.I / 2; -Complex.I / 2, 0], LieAlgebra.Unitary.mem_su.mpr ⟨by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply] <;> ring,
    by simp [Matrix.trace]⟩⟩

/-- Standard `su(2)` generator $S_2 = -\frac{i}{2}\sigma_y$ in `LieAlgebra.Unitary.su (Fin 2)`. -/
def suFinTwoGen1 : LieAlgebra.Unitary.su (Fin 2) :=
  ⟨!![0, -(1 / 2 : ℂ); (1 / 2 : ℂ), 0], LieAlgebra.Unitary.mem_su.mpr ⟨by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply],
    by simp [Matrix.trace]⟩⟩

/-- Standard `su(2)` generator $S_3 = -\frac{i}{2}\sigma_z$ in `LieAlgebra.Unitary.su (Fin 2)`. -/
def suFinTwoGen2 : LieAlgebra.Unitary.su (Fin 2) :=
  ⟨!![-Complex.I / 2, 0; 0, Complex.I / 2], LieAlgebra.Unitary.mem_su.mpr ⟨by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply] <;> ring,
    by simp [Matrix.trace]; ring⟩⟩

lemma suFinTwoGen0_val :
    (suFinTwoGen0 : Matrix (Fin 2) (Fin 2) ℂ) = !![0, -Complex.I / 2; -Complex.I / 2, 0] := by
  unfold suFinTwoGen0; rfl

lemma suFinTwoGen1_val :
    (suFinTwoGen1 : Matrix (Fin 2) (Fin 2) ℂ) = !![0, -(1 / 2 : ℂ); (1 / 2 : ℂ), 0] := by
  unfold suFinTwoGen1; rfl

lemma suFinTwoGen2_val :
    (suFinTwoGen2 : Matrix (Fin 2) (Fin 2) ℂ) = !![-Complex.I / 2, 0; 0, Complex.I / 2] := by
  unfold suFinTwoGen2; rfl

theorem lie_suFinTwoGen0_gen1 : ⁅suFinTwoGen0, suFinTwoGen1⁆ = suFinTwoGen2 := by
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  change (suFinTwoGen0.val * suFinTwoGen1.val - suFinTwoGen1.val * suFinTwoGen0.val) i j =
    suFinTwoGen2.val i j
  fin_cases i <;> fin_cases j <;>
    simp [suFinTwoGen0_val, suFinTwoGen1_val, suFinTwoGen2_val] <;> ring

theorem lie_suFinTwoGen1_gen2 : ⁅suFinTwoGen1, suFinTwoGen2⁆ = suFinTwoGen0 := by
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  change (suFinTwoGen1.val * suFinTwoGen2.val - suFinTwoGen2.val * suFinTwoGen1.val) i j =
    suFinTwoGen0.val i j
  fin_cases i <;> fin_cases j <;>
    simp [suFinTwoGen0_val, suFinTwoGen1_val, suFinTwoGen2_val] <;> ring

theorem lie_suFinTwoGen2_gen0 : ⁅suFinTwoGen2, suFinTwoGen0⁆ = suFinTwoGen1 := by
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  change (suFinTwoGen2.val * suFinTwoGen0.val - suFinTwoGen0.val * suFinTwoGen2.val) i j =
    suFinTwoGen1.val i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [suFinTwoGen0_val, suFinTwoGen1_val, suFinTwoGen2_val] <;> ring

/-- Real coordinate isomorphism `LieAlgebra.Unitary.su (Fin 2) ≃ₗ[ℝ] (Fin 3 → ℝ)` in the
basis `(suFinTwoGen0, suFinTwoGen1, suFinTwoGen2)`. -/
def suFinTwoEquivFun : LieAlgebra.Unitary.su (Fin 2) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun A := ![(-2) * (A.val 0 1).im, (-2) * (A.val 0 1).re, (-2) * (A.val 0 0).im]
  map_add' A B := by ext k; fin_cases k <;> simp <;> ring
  map_smul' r A := by ext k; fin_cases k <;> simp [Complex.real_smul] <;> ring
  invFun v := v 0 • suFinTwoGen0 + v 1 • suFinTwoGen1 + v 2 • suFinTwoGen2
  left_inv A := by
    obtain ⟨hA, htr⟩ := LieAlgebra.Unitary.mem_su.mp A.prop
    have h00re : (A.val 0 0).re = 0 :=
      LieAlgebra.Unitary.diag_re_eq_zero_of_mem_u (LieAlgebra.Unitary.su_le_u _ A.prop) 0
    have h11 : A.val 1 1 = -A.val 0 0 := by
      have h := htr; rw [Matrix.trace_fin_two] at h; linear_combination h
    have h10 : A.val 1 0 = -star (A.val 0 1) := by
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) hA
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at h
      exact (neg_neg (A.val 1 0)).symm.trans (congrArg Neg.neg h.symm)
    refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [suFinTwoGen0_val, suFinTwoGen1_val, suFinTwoGen2_val, Complex.real_smul,
        h00re, h11, h10] <;> ring
  right_inv v := by
    ext k; fin_cases k <;>
      simp [suFinTwoGen0_val, suFinTwoGen1_val, suFinTwoGen2_val, Complex.real_smul] <;> ring

/-- Real basis `(suFinTwoGen0, suFinTwoGen1, suFinTwoGen2)` of `LieAlgebra.Unitary.su (Fin 2)`. -/
def suFinTwoBasis : Basis (Fin 3) ℝ (LieAlgebra.Unitary.su (Fin 2)) :=
  Basis.ofEquivFun suFinTwoEquivFun

lemma suFinTwoBasis_apply (k : Fin 3) :
    suFinTwoBasis k = ![suFinTwoGen0, suFinTwoGen1, suFinTwoGen2] k := by
  rw [suFinTwoBasis, Basis.coe_ofEquivFun]
  rcases (show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 by decide) k with rfl | rfl | rfl <;>
    refine Subtype.ext (Matrix.ext fun i j ↦ ?_) <;> fin_cases i <;> fin_cases j <;>
    simp [suFinTwoEquivFun, suFinTwoGen0_val, suFinTwoGen1_val, suFinTwoGen2_val]

private def lieHomOfFinThreeBasis {G L : Type*} [LieRing G] [LieAlgebra ℝ G]
    [LieRing L] [LieAlgebra ℝ L] (B : Basis (Fin 3) ℝ G) (v : Fin 3 → L)
    (hkey : ∀ i j : Fin 3,
      B.constr ℝ v ⁅B i, B j⁆ = ⁅B.constr ℝ v (B i), B.constr ℝ v (B j)⁆) : G →ₗ⁅ℝ⁆ L :=
  { B.constr ℝ v with
    map_lie' := by
      have hB : LinearMap.compr₂ (LieAlgebra.ad ℝ G).toLinearMap (B.constr ℝ v) =
          LinearMap.compl₂ ((LieAlgebra.ad ℝ L).toLinearMap ∘ₗ B.constr ℝ v) (B.constr ℝ v) :=
        LinearMap.ext_basis B B fun i j ↦ by
          simpa [LinearMap.compr₂_apply, LinearMap.compl₂_apply, Basis.constr_basis] using
            hkey i j
      intro x y
      change (B.constr ℝ v) ⁅x, y⁆ = ⁅B.constr ℝ v x, B.constr ℝ v y⁆
      simpa only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
        LieHom.coe_toLinearMap, LieAlgebra.ad_apply] using
        DFunLike.congr_fun (DFunLike.congr_fun hB x) y }

/-- Present a real Lie algebra homomorphism from `LieAlgebra.Unitary.su (Fin 2)` via cyclic
`su(2)` brackets `⁅K₀, K₁⁆ = K₂`, `⁅K₁, K₂⁆ = K₀`, `⁅K₂, K₀⁆ = K₁`. -/
def lieHomOfSuTwoBasis {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (K₀ K₁ K₂ : L) (h01 : ⁅K₀, K₁⁆ = K₂) (h12 : ⁅K₁, K₂⁆ = K₀) (h20 : ⁅K₂, K₀⁆ = K₁) :
    LieAlgebra.Unitary.su (Fin 2) →ₗ⁅ℝ⁆ L :=
  lieHomOfFinThreeBasis suFinTwoBasis ![K₀, K₁, K₂] fun i j ↦ by
    have h0 : suFinTwoBasis.constr ℝ ![K₀, K₁, K₂] (suFinTwoBasis 0) = K₀ := by
      rw [Basis.constr_basis]; rfl
    have h1 : suFinTwoBasis.constr ℝ ![K₀, K₁, K₂] (suFinTwoBasis 1) = K₁ := by
      rw [Basis.constr_basis]; rfl
    have h2 : suFinTwoBasis.constr ℝ ![K₀, K₁, K₂] (suFinTwoBasis 2) = K₂ := by
      rw [Basis.constr_basis]; rfl
    have hb01 : ⁅suFinTwoBasis 0, suFinTwoBasis 1⁆ = suFinTwoBasis 2 := by
      simp only [suFinTwoBasis_apply]; exact lie_suFinTwoGen0_gen1
    have hb12 : ⁅suFinTwoBasis 1, suFinTwoBasis 2⁆ = suFinTwoBasis 0 := by
      simp only [suFinTwoBasis_apply]; exact lie_suFinTwoGen1_gen2
    have hb20 : ⁅suFinTwoBasis 2, suFinTwoBasis 0⁆ = suFinTwoBasis 1 := by
      simp only [suFinTwoBasis_apply]; exact lie_suFinTwoGen2_gen0
    have hb10 : ⁅suFinTwoBasis 1, suFinTwoBasis 0⁆ = -suFinTwoBasis 2 := by rw [← hb01, lie_skew]
    have hb21 : ⁅suFinTwoBasis 2, suFinTwoBasis 1⁆ = -suFinTwoBasis 0 := by rw [← hb12, lie_skew]
    have hb02 : ⁅suFinTwoBasis 0, suFinTwoBasis 2⁆ = -suFinTwoBasis 1 := by rw [← hb20, lie_skew]
    have h10 : ⁅K₁, K₀⁆ = -K₂ := by rw [← h01, lie_skew]
    have h21 : ⁅K₂, K₁⁆ = -K₀ := by rw [← h12, lie_skew]
    have h02 : ⁅K₀, K₂⁆ = -K₁ := by rw [← h20, lie_skew]
    rcases (show ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 by decide) i with rfl | rfl | rfl <;>
      rcases (show ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 by decide) j with rfl | rfl | rfl <;>
      simp only [hb01, hb12, hb20, hb10, hb21, hb02, h0, h1, h2, lie_self, map_zero,
        map_neg, h01, h12, h20, h10, h21, h02]

/-- Case $\alpha < 0$ ($\mathrm{SU}(2)$): explicit real Lie algebra homomorphism
`LieAlgebra.Unitary.su (Fin 2) →ₗ⁅ℝ⁆ (KrylovSpaceFin D →ₗ[ℂ] KrylovSpaceFin D)`
(`KCbound.tex:543`). -/
def suTwoHomFin {D : ℕ} {b : ℕ → ℝ} {α γ : ℝ} (hα : α < 0)
    (hclosed : IsComplexityAlgebraClosedFin D b α γ) :
    LieAlgebra.Unitary.su (Fin 2) →ₗ⁅ℝ⁆ (KrylovSpaceFin D →ₗ[ℂ] KrylovSpaceFin D) :=
  let s : ℝ := Real.sqrt (-α)
  let K₀ : KrylovSpaceFin D →ₗ[ℂ] KrylovSpaceFin D := -(Complex.I / (s : ℂ)) • liouvillianFin D b
  let K₁ : KrylovSpaceFin D →ₗ[ℂ] KrylovSpaceFin D := -(1 / (s : ℂ)) • conjugateOpFin D b
  let K₂ : KrylovSpaceFin D →ₗ[ℂ] KrylovSpaceFin D := -(Complex.I / (α : ℂ)) • tildeKFin D b
  have hne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne
  have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne'
  have hs2 : (s : ℂ) ^ 2 = -(α : ℂ) := by exact_mod_cast Real.sq_sqrt (by linarith : 0 ≤ -α)
  have h01 : ⁅K₀, K₁⁆ = K₂ := by
    dsimp [K₀, K₁, K₂]
    rw [smul_lie, lie_smul, ← commutatorOp_eq_lie, ← tildeKFin_def, smul_smul]
    congr 1; field_simp [hne, hsne]; rw [hs2]; ring
  have h12 : ⁅K₁, K₂⁆ = K₀ := by
    dsimp [K₀, K₁, K₂]
    rw [smul_lie, lie_smul, ← commutatorOp_eq_lie, commutatorOp_skew,
      commutatorOp_tildeKFin_conjugateOpFin hclosed]
    simp only [neg_smul, smul_neg, smul_smul]; congr 1; field_simp [hne, hsne]
  have h20 : ⁅K₂, K₀⁆ = K₁ := by
    dsimp [K₀, K₁, K₂]
    rw [smul_lie, lie_smul, ← commutatorOp_eq_lie, commutatorOp_tildeKFin_liouvillianFin hclosed,
      smul_smul, smul_smul]
    congr 1
    field_simp [hne, hsne]; rw [Complex.I_sq]
  lieHomOfSuTwoBasis K₀ K₁ K₂ h01 h12 h20

theorem suTwoHomFin_apply {D : ℕ} {b : ℕ → ℝ} {α γ : ℝ} (hα : α < 0)
    (hclosed : IsComplexityAlgebraClosedFin D b α γ) (k : Fin 3) :
    suTwoHomFin hα hclosed (suFinTwoBasis k) =
      ![-(Complex.I / (Real.sqrt (-α) : ℂ)) • liouvillianFin D b,
        -(1 / (Real.sqrt (-α) : ℂ)) • conjugateOpFin D b,
        -(Complex.I / (α : ℂ)) • tildeKFin D b] k :=
  Basis.constr_basis suFinTwoBasis ℝ _ k

private lemma sl2_neg_relations {D : ℕ} {b : ℕ → ℝ} {α γ : ℝ} (hα : α < 0)
    (hclosed : IsComplexityAlgebraClosedFin D b α γ) :
    let ν := Real.sqrt (-α / 2)
    let E := (Real.sqrt 2 : ℂ) • JplusFin D b ν
    let F := (Real.sqrt 2 : ℂ) • JminusFin D b ν
    let H := (2 : ℂ) • JzeroFin D b ν
    ⁅E, F⁆ = H ∧ ⁅H, E⁆ = (2 : ℂ) • E ∧ ⁅H, F⁆ = -((2 : ℂ) • F) := by
  intro ν E F H
  have h2ν : 2 * ν ^ 2 = -α := by dsimp [ν]; rw [Real.sq_sqrt (by linarith)]; ring
  have hν0 : ν ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hdiv : α / (2 * ν ^ 2) = -1 := by rw [h2ν]; field_simp [hα.ne]
  refine ⟨?_, ?_, ?_⟩
  · dsimp [E, F, H]
    rw [← commutatorOp_eq_lie, commutatorOp_smul_left, commutatorOp_smul_right,
      commutatorOp_JplusFin_JminusFin D b hν0, smul_smul]
    congr 1; exact_mod_cast Real.mul_self_sqrt zero_le_two
  · dsimp [E, H]
    rw [← commutatorOp_eq_lie, commutatorOp_smul_left, commutatorOp_smul_right,
      commutatorOp_JzeroFin_JplusFin hclosed ν]
    simp only [hdiv, neg_neg, Complex.ofReal_one, one_smul]
  · dsimp [F, H]
    rw [← commutatorOp_eq_lie, commutatorOp_smul_left, commutatorOp_smul_right,
      commutatorOp_JzeroFin_JminusFin hclosed ν]
    simp only [hdiv, Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, smul_neg]

/-- Case $\alpha < 0$ (`KCbound.tex:543`): with $2\nu^2 = |\alpha| = -\alpha$, $J_\pm, J_0$ form
a complex `sl₂` triple when $\tilde{\mathcal{K}} \ne 0$. -/
theorem isSl2Triple_fin_of_neg {D : ℕ} {b : ℕ → ℝ} {α γ : ℝ} (hα : α < 0)
    (hclosed : IsComplexityAlgebraClosedFin D b α γ) (htk : tildeKFin D b ≠ 0) :
    let ν := Real.sqrt (-α / 2)
    IsSl2Triple ((2 : ℂ) • JzeroFin D b ν)
      ((Real.sqrt 2 : ℂ) • JplusFin D b ν) ((Real.sqrt 2 : ℂ) • JminusFin D b ν) := by
  intro ν
  have h2ν : 2 * ν ^ 2 = -α := by dsimp [ν]; rw [Real.sq_sqrt (by linarith)]; ring
  have hH_ne : (2 : ℂ) • JzeroFin D b ν ≠ 0 := by
    rw [JzeroFin_def, smul_smul]; intro h0
    have h1 := congrArg (fun T : KrylovSpaceFin D →ₗ[ℂ] KrylovSpaceFin D ↦ ((α / 2 : ℝ) : ℂ) • T) h0
    rw [smul_smul, smul_zero] at h1
    have hone : ((α / 2 : ℝ) : ℂ) * ((2 : ℂ) * ((-(2 * ν ^ 2)⁻¹ : ℝ) : ℂ)) = 1 := by
      rw [h2ν]; push_cast; field_simp [hα.ne]
    rw [hone, one_smul] at h1; exact htk h1
  obtain ⟨hef, hhe, hhf⟩ := sl2_neg_relations hα hclosed
  exact ⟨hH_ne, hef, by simpa only [two_smul] using hhe, by simpa only [two_smul] using hhf⟩

/-- Explicit complex Lie algebra homomorphism `LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆
(KrylovSpaceFin D →ₗ[ℂ] KrylovSpaceFin D)` when $\alpha < 0$. -/
def slTwoComplexHomFin {D : ℕ} {b : ℕ → ℝ} {α γ : ℝ} (hα : α < 0)
    (hclosed : IsComplexityAlgebraClosedFin D b α γ) :
    LieAlgebra.SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ (KrylovSpaceFin D →ₗ[ℂ] KrylovSpaceFin D) :=
  let hrel := sl2_neg_relations hα hclosed
  TauCeti.lieHomOfSl2Basis (TauCeti.slFinTwoBasis ℂ)
    (TauCeti.lie_slFinTwoBasis_zero_one ℂ) (TauCeti.lie_slFinTwoBasis_two_zero ℂ)
    (TauCeti.lie_slFinTwoBasis_two_one ℂ) _ _ _ hrel.1 hrel.2.1 hrel.2.2

theorem slTwoComplexHomFin_apply {D : ℕ} {b : ℕ → ℝ} {α γ : ℝ} (hα : α < 0)
    (hclosed : IsComplexityAlgebraClosedFin D b α γ) (k : Fin 3) :
    let ν := Real.sqrt (-α / 2)
    slTwoComplexHomFin hα hclosed (TauCeti.slFinTwoBasis ℂ k) =
      ![(Real.sqrt 2 : ℂ) • JplusFin D b ν, (Real.sqrt 2 : ℂ) • JminusFin D b ν,
        (2 : ℂ) • JzeroFin D b ν] k :=
  TauCeti.lieHomOfSl2Basis_apply (L' := KrylovSpaceFin D →ₗ[ℂ] KrylovSpaceFin D)
    (TauCeti.slFinTwoBasis ℂ) _ _ _ _ _ _ _ _ _ k

/-- Case $\alpha = 0$: $\tilde{\mathcal{K}} = \gamma \mathbb{1}$ and repaired L531 relation
$[\mathcal{L}_+, \mathcal{L}_-] = -\frac{\gamma}{2} \mathbb{1}$. Note that on finite $D$-dimensional
Lanczos spaces ($D > 0$), closure forces $\gamma = 0$; for nontrivial $\gamma > 0$ on $D = \infty$
(`KrylovSpaceInf`), see `commutatorOp_raising_lowering_inf_of_alpha_zero` and
`commutatorOp_raising_lowering_core_of_alpha_zero`. -/
theorem commutatorOp_raising_lowering_of_alpha_zero {D : ℕ} {b : ℕ → ℝ} {γ : ℝ}
    (hclosed : IsComplexityAlgebraClosedFin D b 0 γ) :
    tildeKFin D b = (γ : ℂ) • LinearMap.id ∧
    commutatorOp (raisingOpFin D b) (loweringOpFin D b) =
      ((-(γ / 2) : ℝ) : ℂ) • LinearMap.id := by
  have htk : tildeKFin D b = (γ : ℂ) • LinearMap.id := by
    simpa [isComplexityAlgebraClosedFin_iff D b 0 γ] using hclosed
  refine ⟨htk, smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) ?_⟩
  have hneg := tildeKFin_eq_neg_two_comm_raising_lowering D b; rw [htk] at hneg
  calc (2 : ℂ) • commutatorOp (raisingOpFin D b) (loweringOpFin D b)
      = -(-(2 : ℂ) • commutatorOp (raisingOpFin D b) (loweringOpFin D b)) := by
        rw [neg_smul, neg_neg]
    _ = -((γ : ℂ) • LinearMap.id) := by rw [← hneg]
    _ = (2 : ℂ) • (((-(γ / 2) : ℝ) : ℂ) • LinearMap.id) := by
        rw [← neg_smul, smul_smul]; congr 1; push_cast; ring

/-- Polymorphic Heisenberg Lie algebra homomorphism `TauCeti.heisenberg ℝ →ₗ⁅ℝ⁆ A` for any
associative `ℝ`-algebra `A` with elements `Lp, Lm` satisfying `⁅Lp, Lm⁆ = c • 1`. -/
def heisenbergHomOfBracket (A : Type*) [Ring A] [Algebra ℝ A] (Lp Lm : A) (c : ℝ)
    (h : ⁅Lp, Lm⁆ = c • (1 : A)) : TauCeti.heisenberg ℝ →ₗ⁅ℝ⁆ A :=
  lieHomOfFinThreeBasis (TauCeti.heisenbergBasis ℝ) ![Lp, Lm, c • (1 : A)] fun i j ↦ by
    have h0 : (TauCeti.heisenbergBasis ℝ).constr ℝ ![Lp, Lm, c • (1 : A)]
        (TauCeti.heisenbergBasis ℝ 0) = Lp := by rw [Basis.constr_basis]; rfl
    have h1 : (TauCeti.heisenbergBasis ℝ).constr ℝ ![Lp, Lm, c • (1 : A)]
        (TauCeti.heisenbergBasis ℝ 1) = Lm := by rw [Basis.constr_basis]; rfl
    have h2 : (TauCeti.heisenbergBasis ℝ).constr ℝ ![Lp, Lm, c • (1 : A)]
        (TauCeti.heisenbergBasis ℝ 2) = c • (1 : A) := by rw [Basis.constr_basis]; rfl
    have hZl : ∀ a : A, ⁅c • (1 : A), a⁆ = 0 := fun a ↦ by
      rw [smul_lie, LieRing.of_associative_ring_bracket, one_mul, mul_one, sub_self, smul_zero]
    have hZr : ∀ a : A, ⁅a, c • (1 : A)⁆ = 0 := fun a ↦ by rw [← lie_skew, hZl, neg_zero]
    have hb01 : ⁅TauCeti.heisenbergBasis ℝ 0, TauCeti.heisenbergBasis ℝ 1⁆ =
        TauCeti.heisenbergBasis ℝ 2 := by
      rw [TauCeti.heisenbergBasis_zero, TauCeti.heisenbergBasis_one,
        TauCeti.heisenbergBasis_two, TauCeti.lie_heisenbergX_heisenbergY]
    have hb10 : ⁅TauCeti.heisenbergBasis ℝ 1, TauCeti.heisenbergBasis ℝ 0⁆ =
        -TauCeti.heisenbergBasis ℝ 2 := by rw [← hb01, lie_skew]
    have hb2l : ∀ y : TauCeti.heisenberg ℝ,
        ⁅TauCeti.heisenbergBasis ℝ 2, y⁆ = 0 := fun y ↦ by
      rw [TauCeti.heisenbergBasis_two, TauCeti.heisenbergZ_lie]
    have hb2r : ∀ x : TauCeti.heisenberg ℝ,
        ⁅x, TauCeti.heisenbergBasis ℝ 2⁆ = 0 := fun x ↦ by
      rw [TauCeti.heisenbergBasis_two, TauCeti.lie_heisenbergZ]
    have hml : ⁅Lm, Lp⁆ = -(c • (1 : A)) := by rw [← h, lie_skew]
    rcases (show ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 by decide) i with rfl | rfl | rfl <;>
      rcases (show ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 by decide) j with rfl | rfl | rfl <;>
      simp only [hb01, hb10, hb2l, hb2r, lie_self, map_zero, map_neg, h0, h1, h2, h, hml, hZl, hZr]

theorem heisenbergHomOfBracket_apply_X (A : Type*) [Ring A] [Algebra ℝ A] (Lp Lm : A) (c : ℝ)
    (h : ⁅Lp, Lm⁆ = c • (1 : A)) :
    heisenbergHomOfBracket A Lp Lm c h (TauCeti.heisenbergX ℝ) = Lp := by
  rw [← TauCeti.heisenbergBasis_zero]
  exact Basis.constr_basis (TauCeti.heisenbergBasis ℝ) ℝ ![Lp, Lm, c • (1 : A)] 0

theorem heisenbergHomOfBracket_apply_Y (A : Type*) [Ring A] [Algebra ℝ A] (Lp Lm : A) (c : ℝ)
    (h : ⁅Lp, Lm⁆ = c • (1 : A)) :
    heisenbergHomOfBracket A Lp Lm c h (TauCeti.heisenbergY ℝ) = Lm := by
  rw [← TauCeti.heisenbergBasis_one]
  exact Basis.constr_basis (TauCeti.heisenbergBasis ℝ) ℝ ![Lp, Lm, c • (1 : A)] 1

theorem heisenbergHomOfBracket_apply_Z (A : Type*) [Ring A] [Algebra ℝ A] (Lp Lm : A) (c : ℝ)
    (h : ⁅Lp, Lm⁆ = c • (1 : A)) :
    heisenbergHomOfBracket A Lp Lm c h (TauCeti.heisenbergZ ℝ) = c • (1 : A) := by
  rw [← TauCeti.heisenbergBasis_two]
  exact Basis.constr_basis (TauCeti.heisenbergBasis ℝ) ℝ ![Lp, Lm, c • (1 : A)] 2

/-- Specialization of `heisenbergHomOfBracket` for the $\alpha = 0$ complexity algebra
$[L, B] = \gamma \cdot 1$ (`[L_+, L_-] = -(γ/2) • 1`). -/
def heisenbergHomOfClosedZero (A : Type*) [Ring A] [Algebra ℝ A] (Lp Lm : A) (γ : ℝ)
    (hLB : ⁅Lp + Lm, Lp - Lm⁆ = γ • (1 : A)) : TauCeti.heisenberg ℝ →ₗ⁅ℝ⁆ A :=
  heisenbergHomOfBracket A Lp Lm (-(γ / 2)) <| by
    have h2 : (-2 : ℝ) • ⁅Lp, Lm⁆ = γ • (1 : A) := by
      rw [← hLB, add_lie, lie_sub, lie_sub, lie_self, lie_self, ← lie_skew Lm Lp]; module
    have hhalf := congrArg (fun x : A ↦ (-(1 / 2 : ℝ)) • x) h2
    rw [smul_smul, smul_smul, show -(1 / 2 : ℝ) * -2 = 1 by ring, one_smul,
      show -(1 / 2 : ℝ) * γ = -(γ / 2) by ring] at hhalf
    exact hhalf

/-! ### 4. Complexity Differential Equation, Parity Symmetry, and Exact Solutions -/

private def parityOpFin (D : ℕ) : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin D) where
  toFun v := WithLp.toLp 2 fun i : Fin D ↦ (-1 : ℝ) ^ (i : ℕ) * v.ofLp i
  map_add' v₁ v₂ := by ext i; simp [mul_add]
  map_smul' c v := by ext i; simp [mul_left_comm]

private lemma parityOpFin_ofLp (D : ℕ) (v : EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    (parityOpFin D v).ofLp i = (-1 : ℝ) ^ (i : ℕ) * v.ofLp i := by
  unfold parityOpFin; rfl

private lemma parityOpFin_single_zero (D : ℕ) (hD : 0 < D) :
    parityOpFin D (EuclideanSpace.single ⟨0, hD⟩ (1 : ℝ)) =
      EuclideanSpace.single ⟨0, hD⟩ (1 : ℝ) := by
  ext i; rw [parityOpFin_ofLp]; simp only [PiLp.single_apply]
  split_ifs with h
  · subst h; simp
  · simp

private lemma parityOpFin_lanczosAmpOpFin (D : ℕ) (b : ℕ → ℝ) (v : EuclideanSpace ℝ (Fin D)) :
    parityOpFin D (lanczosAmpOpFin D b v) = -(lanczosAmpOpFin D b (parityOpFin D v)) := by
  ext i; simp only [parityOpFin_ofLp, lanczosAmpOpFin_ofLp, PiLp.neg_apply]
  by_cases h0 : 0 < (i : ℕ) <;> by_cases h1 : (i : ℕ) + 1 < D
  · have hp : (-1 : ℝ) ^ (i : ℕ) = -((-1 : ℝ) ^ ((i : ℕ) - 1)) := by
      nth_rw 1 [← Nat.sub_add_cancel h0, pow_succ]; ring
    have hq : (-1 : ℝ) ^ ((i : ℕ) + 1) = (-1 : ℝ) ^ ((i : ℕ) - 1) := by
      rw [pow_succ, hp]; ring
    simp only [h0, h1, ↓reduceDIte]
    rw [hp, hq]; ring
  · have hp : (-1 : ℝ) ^ (i : ℕ) = -((-1 : ℝ) ^ ((i : ℕ) - 1)) := by
      nth_rw 1 [← Nat.sub_add_cancel h0, pow_succ]; ring
    simp only [h0, h1, ↓reduceDIte, sub_zero]
    rw [hp]; ring
  · have hq : (-1 : ℝ) ^ ((i : ℕ) + 1) = -((-1 : ℝ) ^ (i : ℕ)) := by
      rw [pow_succ]; ring
    simp only [h0, h1, ↓reduceDIte, zero_sub]
    rw [hq]; ring
  · simp only [h0, h1, ↓reduceDIte, sub_self, mul_zero, neg_zero]

private lemma ampEvolveFin_neg_parityOpFin (D : ℕ) (b : ℕ → ℝ) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin D)) :
    ampEvolveFin D b (-t) (parityOpFin D v) = parityOpFin D (ampEvolveFin D b t v) := by
  let Jc := (lanczosAmpOpFin D b).toContinuousLinearMap
  let P := (parityOpFin D).toContinuousLinearMap
  let g : ℝ → EuclideanSpace ℝ (Fin D) := fun s ↦
    ampEvolveFin D b (s - t) (parityOpFin D (ampEvolveFin D b s v))
  have h1 : ampEvolveFin D b = fun u : ℝ ↦ NormedSpace.exp (u • Jc) :=
    funext (ampEvolveFin_def D b)
  have hderiv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hclm : HasDerivAt (fun u : ℝ ↦ ampEvolveFin D b (u - t))
        (ampEvolveFin D b (s - t) * Jc) s := by
      refine ((h1 ▸ hasDerivAt_exp_smul_const Jc (s - t)).scomp s
        ((hasDerivAt_id s).sub_const t)).congr_deriv ?_
      rw [one_smul, ampEvolveFin_def]
    have hvec : HasDerivAt (fun u : ℝ ↦ parityOpFin D (ampEvolveFin D b u v))
        (-(lanczosAmpOpFin D b (parityOpFin D (ampEvolveFin D b s v)))) s := by
      have hv := P.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_ampEvolveFin D b v s)
      simpa [Function.comp_def, P, parityOpFin_lanczosAmpOpFin] using hv
    refine (hclm.clm_apply hvec).congr_deriv ?_
    simp only [mul_apply_eq_comp, Jc, LinearMap.coe_toContinuousLinearMap',
      map_neg, add_neg_cancel]
  have hconst := is_const_of_deriv_eq_zero
    (fun s ↦ (hderiv s).differentiableAt) (fun s ↦ (hderiv s).deriv) 0 t
  simpa [g] using hconst

/-- Time-reversal symmetry of real Krylov amplitudes:
$\varphi_n(-t) = (-1)^n \varphi_n(t)$ (`KCbound.tex:365`). -/
theorem amplitudeFin_neg (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (n : Fin D) (t : ℝ) :
    amplitudeFin D b hD n (-t) = (-1 : ℝ) ^ (n : ℕ) * amplitudeFin D b hD n t := by
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin D) ↦ v.ofLp n)
    (ampEvolveFin_neg_parityOpFin D b t (EuclideanSpace.single ⟨0, hD⟩ (1 : ℝ)))
  rw [parityOpFin_single_zero D hD, parityOpFin_ofLp] at h
  simpa only [amplitudeFin_def] using h

/-- Unconditional time-reversal symmetry $K(-t) = K(t)$ of `krylovComplexityFin`
(`KCbound.tex:365`). -/
theorem krylovComplexityFin_neg (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (t : ℝ) :
    krylovComplexityFin D b hD (-t) = krylovComplexityFin D b hD t := by
  simp only [krylovComplexityFin_def, amplitudeFin_neg]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mul_pow, ← pow_mul, mul_comm (n : ℕ) 2, pow_mul]
  norm_num

/-- Exact first derivative of `krylovComplexityFin D b hD`:
$\partial_t K(t) = \mathrm{Re}(i\langle \mathcal{O}(t) | \mathcal{B} | \mathcal{O}(t)\rangle)$. -/
theorem hasDerivAt_krylovComplexityFin_eq (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (t : ℝ) :
    HasDerivAt (krylovComplexityFin D b hD)
      ((Complex.I * ⟪krylovStateFin D b hD t,
        conjugateOpFin D b (krylovStateFin D b hD t)⟫_ℂ).re) t := by
  let K_op := ((complexityOpFin D).toContinuousLinearMap).restrictScalars ℝ
  rw [show krylovComplexityFin D b hD = fun s ↦
    (⟪krylovStateFin D b hD s, K_op (krylovStateFin D b hD s)⟫_ℂ).re by
    ext s; rw [krylovComplexityFin_eq_expectationValue, expectationValue_apply]; rfl]
  have hst := hasDerivAt_krylovStateFin D b hD t
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (hst.inner ℂ (K_op.hasFDerivAt.comp_hasDerivAt t hst))).congr_deriv ?_
  have hsym := isSymmetric_liouvillianFin D b
    (krylovStateFin D b hD t) (complexityOpFin D (krylovStateFin D b hD t))
  simp only [Complex.reCLM_apply, K_op, ContinuousLinearMap.coe_restrictScalars',
    LinearMap.coe_toContinuousLinearMap', Function.comp_apply, inner_smul_left,
    Complex.conj_I, map_smul, inner_smul_right]
  rw [hsym, ← commutatorOp_complexityOpFin_liouvillianFin D b, commutatorOp_apply, inner_sub_right]
  congr 1; ring

theorem deriv_krylovComplexityFin_zero (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) :
    deriv (krylovComplexityFin D b hD) 0 = 0 := by
  rw [(hasDerivAt_krylovComplexityFin_eq D b hD 0).deriv, krylovStateFin_zero,
    conjugateOpFin_ketFin, inner_sub_right]
  simp only [zero_add, lt_self_iff_false, ↓reduceDIte, inner_zero_right, sub_zero]
  have h1 : ⟪ketFin D ⟨0, hD⟩, if h : 1 < D then (b 1 : ℂ) • ketFin D ⟨1, h⟩ else 0⟫_ℂ = 0 := by
    split_ifs with h
    · rw [inner_smul_right, inner_ketFin, ite_eq_right_iff.mpr (by simp [Fin.ext_iff]), mul_zero]
    · exact inner_zero_right _
  rw [h1, mul_zero, Complex.zero_re]

/-- Exact second derivative of `krylovComplexityFin D b hD` for any $b$:
$\partial_t^2 K(t) = \langle \tilde{\mathcal{K}} \rangle_t$. -/
theorem hasDerivAt_deriv_krylovComplexityFin_eq (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (t : ℝ) :
    HasDerivAt (deriv (krylovComplexityFin D b hD))
      (expectationValue (tildeKFin D b) (krylovStateFin D b hD t)) t := by
  rw [show deriv (krylovComplexityFin D b hD) = fun s ↦
    (Complex.I * ⟪krylovStateFin D b hD s,
      conjugateOpFin D b (krylovStateFin D b hD s)⟫_ℂ).re from
    funext fun s ↦ (hasDerivAt_krylovComplexityFin_eq D b hD s).deriv]
  let B_op := ((conjugateOpFin D b).toContinuousLinearMap).restrictScalars ℝ
  have hst := hasDerivAt_krylovStateFin D b hD t
  convert Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    ((hst.inner ℂ (B_op.hasFDerivAt.comp_hasDerivAt t hst)).const_mul Complex.I) using 1
  · ext s; rfl
  · rw [expectationValue_apply]; simp only [Function.comp_def, Complex.reCLM_apply]; congr 1
    have hsym := isSymmetric_liouvillianFin D b
      (krylovStateFin D b hD t) (conjugateOpFin D b (krylovStateFin D b hD t))
    simp only [B_op, ContinuousLinearMap.coe_restrictScalars',
      LinearMap.coe_toContinuousLinearMap', inner_smul_left, Complex.conj_I, map_smul,
      inner_smul_right]
    rw [hsym, tildeKFin_def, commutatorOp_apply, inner_sub_right]
    ring_nf; rw [Complex.I_sq]; ring

/-- Second-order linear ODE $\partial_t^2 K(t) = \alpha K(t) + \gamma$ with $K(0) = K'(0) = 0$
under `IsComplexityAlgebraClosedFin` (`KCbound.tex:363–365`). -/
theorem complexity_ode_fin {D : ℕ} {b : ℕ → ℝ} {α γ : ℝ}
    (hclosed : IsComplexityAlgebraClosedFin D b α γ) (hD : 0 < D) :
    krylovComplexityFin D b hD 0 = 0 ∧
    deriv (krylovComplexityFin D b hD) 0 = 0 ∧
    (∀ t : ℝ, HasDerivAt (krylovComplexityFin D b hD)
      (deriv (krylovComplexityFin D b hD) t) t) ∧
    (∀ t : ℝ, HasDerivAt (deriv (krylovComplexityFin D b hD))
      (α * krylovComplexityFin D b hD t + γ) t) := by
  refine ⟨krylovComplexityFin_zero D b hD, deriv_krylovComplexityFin_zero D b hD, fun t ↦ ?_,
    fun t ↦ ?_⟩
  · rw [(hasDerivAt_krylovComplexityFin_eq D b hD t).deriv]
    exact hasDerivAt_krylovComplexityFin_eq D b hD t
  · have hd2 := hasDerivAt_deriv_krylovComplexityFin_eq D b hD t
    rw [(isComplexityAlgebraClosedFin_iff D b α γ).mp hclosed, expectationValue_add,
      expectationValue_real_smul, expectationValue_real_smul,
      ← krylovComplexityFin_eq_expectationValue,
      (isNormalizedState_krylovStateFin D b hD t).expectationValue_id, mul_one] at hd2
    exact hd2

/-- Uniqueness for $f'' = \alpha f$ with $f(0) = f'(0) = 0$. -/
theorem second_order_ode_unique_zero {f f' : ℝ → ℝ} {α : ℝ}
    (hf : ∀ t : ℝ, HasDerivAt f (f' t) t) (hf' : ∀ t : ℝ, HasDerivAt f' (α * f t) t)
    (hf0 : f 0 = 0) (hf'0 : f' 0 = 0) (t : ℝ) : f t = 0 := by
  rcases lt_trichotomy α 0 with hα | rfl | hα
  · let E : ℝ → ℝ := fun s ↦ f' s ^ 2 - α * f s ^ 2
    have hE : ∀ s : ℝ, HasDerivAt E 0 s := fun s ↦ by
      convert ((hf' s).pow 2).sub (((hf s).pow 2).const_mul α) using 1; ring
    have hEt : f' t ^ 2 - α * f t ^ 2 = 0 := by
      simpa [E, hf0, hf'0] using is_const_of_deriv_eq_zero
        (fun s ↦ (hE s).differentiableAt) (fun s ↦ (hE s).deriv) t 0
    have hnn : 0 ≤ -α * f t ^ 2 := mul_nonneg (by linarith) (sq_nonneg (f t))
    have hmul : -α * f t ^ 2 = 0 := by nlinarith [sq_nonneg (f' t), hnn]
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_left (by linarith))
  · have hfc : ∀ s : ℝ, f' s = 0 := fun s ↦ by
      simpa [hf'0] using is_const_of_deriv_eq_zero
        (fun u ↦ (hf' u).differentiableAt) (fun u ↦ by simpa using (hf' u).deriv) s 0
    simpa [hf0] using is_const_of_deriv_eq_zero
      (fun u ↦ (hf u).differentiableAt) (fun u ↦ by rw [(hf u).deriv, hfc u]) t 0
  · let μ : ℝ := Real.sqrt α
    have hμ2 : μ ^ 2 = α := Real.sq_sqrt hα.le
    let u : ℝ → ℝ := fun s ↦ Real.exp (μ * s) * (f' s - μ * f s)
    have hu : ∀ s : ℝ, HasDerivAt u 0 s := fun s ↦ by
      have hexp := (Real.hasDerivAt_exp (μ * s)).comp s ((hasDerivAt_id s).const_mul μ)
      convert hexp.mul ((hf' s).sub ((hf s).const_mul μ)) using 1
      · ext x; rfl
      · simp only [Function.comp_def, Pi.sub_apply]; rw [← hμ2]; ring
    have hu_eq : ∀ s : ℝ, f' s = μ * f s := fun s ↦ by
      have h0 : Real.exp (μ * s) * (f' s - μ * f s) = 0 := by
        simpa [u, hf0, hf'0] using is_const_of_deriv_eq_zero
          (fun x ↦ (hu x).differentiableAt) (fun x ↦ (hu x).deriv) s 0
      linarith [(mul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne']
    let v : ℝ → ℝ := fun s ↦ Real.exp (-μ * s) * f s
    have hv : ∀ s : ℝ, HasDerivAt v 0 s := fun s ↦ by
      have hexp := (Real.hasDerivAt_exp (-μ * s)).comp s ((hasDerivAt_id s).const_mul (-μ))
      convert hexp.mul (hf s) using 1
      · ext x; rfl
      · simp only [Function.comp_def]; rw [hu_eq s]; ring
    have h0 : Real.exp (-μ * t) * f t = 0 := by
      simpa [v, hf0] using is_const_of_deriv_eq_zero
        (fun x ↦ (hv x).differentiableAt) (fun x ↦ (hv x).deriv) t 0
    exact (mul_eq_zero.mp h0).resolve_left (Real.exp_pos _).ne'

private lemma second_order_ode_unique_of_sol {K K' S S' : ℝ → ℝ} {α γ : ℝ}
    (hK : ∀ t : ℝ, HasDerivAt K (K' t) t) (hK' : ∀ t : ℝ, HasDerivAt K' (α * K t + γ) t)
    (hK0 : K 0 = 0) (hK'0 : K' 0 = 0)
    (hS : ∀ t : ℝ, HasDerivAt S (S' t) t) (hS' : ∀ t : ℝ, HasDerivAt S' (α * S t + γ) t)
    (hS0 : S 0 = 0) (hS'0 : S' 0 = 0) (t : ℝ) : K t = S t := by
  have hdiff := second_order_ode_unique_zero (f := fun s ↦ K s - S s) (f' := fun s ↦ K' s - S' s)
    (fun s ↦ (hK s).sub (hS s)) (fun s ↦ by convert (hK' s).sub (hS' s) using 1; ring)
    (by simp [hK0, hS0]) (by simp [hK'0, hS'0]) t
  linarith

/-- Exact unique solution for $\partial_t^2 K = \alpha K + \gamma$ with $\alpha < 0$. -/
theorem complexity_ode_unique_neg {K K' : ℝ → ℝ} {α γ : ℝ} (hα : α < 0)
    (hK : ∀ t : ℝ, HasDerivAt K (K' t) t) (hK' : ∀ t : ℝ, HasDerivAt K' (α * K t + γ) t)
    (hK0 : K 0 = 0) (hK'0 : K' 0 = 0) (t : ℝ) :
    K t = -(2 * γ / α) * Real.sin (Real.sqrt (-α) * t / 2) ^ 2 := by
  let ω : ℝ := Real.sqrt (-α) / 2
  let c : ℝ := -(2 * γ / α)
  let S : ℝ → ℝ := fun s ↦ c * Real.sin (ω * s) ^ 2
  let S' : ℝ → ℝ := fun s ↦ c * (2 * ω * Real.sin (ω * s) * Real.cos (ω * s))
  have hω2 : 4 * ω ^ 2 = -α := by dsimp [ω]; nlinarith [Real.sq_sqrt (by linarith : 0 ≤ -α)]
  have hcω : c * (2 * ω ^ 2) = γ := by
    calc c * (2 * ω ^ 2) = c * ((4 * ω ^ 2) / 2) := by ring
      _ = γ := by rw [hω2]; dsimp [c]; field_simp [hα.ne]
  have hS : ∀ s : ℝ, HasDerivAt S (S' s) s := fun s ↦ by
    refine ((((Real.hasDerivAt_sin (ω * s)).comp s
      ((hasDerivAt_id s).const_mul ω)).pow 2).const_mul c).congr_deriv ?_
    dsimp [S']; simp only [pow_one]; ring
  have hS' : ∀ s : ℝ, HasDerivAt S' (α * S s + γ) s := fun s ↦ by
    have hsin := ((Real.hasDerivAt_sin (ω * s)).comp s
      ((hasDerivAt_id s).const_mul ω)).const_mul (c * (2 * ω))
    have hcos := (Real.hasDerivAt_cos (ω * s)).comp s ((hasDerivAt_id s).const_mul ω)
    convert hsin.mul hcos using 1
    · ext x; dsimp [S']; ring
    · dsimp [S]
      have hcs : Real.cos (ω * s) * Real.cos (ω * s) = 1 - Real.sin (ω * s) ^ 2 := by
        rw [← sq, Real.cos_sq']
      linear_combination -(c * (2 * ω ^ 2) * hcs) - hcω + c * Real.sin (ω * s) ^ 2 * hω2
  simpa [S, c, show ω * t = Real.sqrt (-α) * t / 2 by dsimp [ω]; ring] using
    second_order_ode_unique_of_sol hK hK' hK0 hK'0 hS hS' (by simp [S]) (by simp [S']) t

/-- Exact unique solution for $\partial_t^2 K = \alpha K + \gamma$ with $\alpha > 0$. -/
theorem complexity_ode_unique_pos {K K' : ℝ → ℝ} {α γ : ℝ} (hα : 0 < α)
    (hK : ∀ t : ℝ, HasDerivAt K (K' t) t) (hK' : ∀ t : ℝ, HasDerivAt K' (α * K t + γ) t)
    (hK0 : K 0 = 0) (hK'0 : K' 0 = 0) (t : ℝ) :
    K t = (2 * γ / α) * Real.sinh (Real.sqrt α * t / 2) ^ 2 := by
  let ω : ℝ := Real.sqrt α / 2
  let c : ℝ := 2 * γ / α
  let S : ℝ → ℝ := fun s ↦ c * Real.sinh (ω * s) ^ 2
  let S' : ℝ → ℝ := fun s ↦ c * (2 * ω * Real.sinh (ω * s) * Real.cosh (ω * s))
  have hω2 : 4 * ω ^ 2 = α := by dsimp [ω]; nlinarith [Real.sq_sqrt hα.le]
  have hcω : c * (2 * ω ^ 2) = γ := by
    calc c * (2 * ω ^ 2) = c * ((4 * ω ^ 2) / 2) := by ring
      _ = γ := by rw [hω2]; dsimp [c]; field_simp [hα.ne']
  have hS : ∀ s : ℝ, HasDerivAt S (S' s) s := fun s ↦ by
    refine ((((Real.hasDerivAt_sinh (ω * s)).comp s
      ((hasDerivAt_id s).const_mul ω)).pow 2).const_mul c).congr_deriv ?_
    dsimp [S']; simp only [pow_one]; ring
  have hS' : ∀ s : ℝ, HasDerivAt S' (α * S s + γ) s := fun s ↦ by
    have hsh := ((Real.hasDerivAt_sinh (ω * s)).comp s
      ((hasDerivAt_id s).const_mul ω)).const_mul (c * (2 * ω))
    have hch := (Real.hasDerivAt_cosh (ω * s)).comp s ((hasDerivAt_id s).const_mul ω)
    convert hsh.mul hch using 1
    · ext x; dsimp [S']; ring
    · dsimp [S]
      have hch2 : Real.cosh (ω * s) * Real.cosh (ω * s) = 1 + Real.sinh (ω * s) ^ 2 := by
        rw [← sq]; linarith [Real.cosh_sq_sub_sinh_sq (ω * s)]
      linear_combination -(c * (2 * ω ^ 2) * hch2) - hcω - c * Real.sinh (ω * s) ^ 2 * hω2
  simpa [S, c, show ω * t = Real.sqrt α * t / 2 by dsimp [ω]; ring] using
    second_order_ode_unique_of_sol hK hK' hK0 hK'0 hS hS' (by simp [S]) (by simp [S']) t

/-- Exact unique solution for $\partial_t^2 K = \gamma$ ($\alpha = 0$). -/
theorem complexity_ode_unique_zero {K K' : ℝ → ℝ} {γ : ℝ}
    (hK : ∀ t : ℝ, HasDerivAt K (K' t) t) (hK' : ∀ t : ℝ, HasDerivAt K' γ t)
    (hK0 : K 0 = 0) (hK'0 : K' 0 = 0) (t : ℝ) : K t = (γ / 2) * t ^ 2 := by
  let S : ℝ → ℝ := fun s ↦ (γ / 2) * s ^ 2
  have hS : ∀ s : ℝ, HasDerivAt S (γ * s) s := fun s ↦ by
    refine (((hasDerivAt_id s).pow 2).const_mul (γ / 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, id_eq]; ring
  have hS' : ∀ s : ℝ, HasDerivAt (fun x ↦ γ * x) (0 * S s + γ) s := fun s ↦ by
    simpa using (hasDerivAt_id s).const_mul γ
  exact second_order_ode_unique_of_sol hK (fun s ↦ by simpa using hK' s) hK0 hK'0
    hS hS' (by simp [S]) (by simp) t

/-- Combined exact solution of $\partial_t^2 K = \alpha K + \gamma$ with $K(0) = K'(0) = 0$. -/
theorem complexity_ode_sol {K K' : ℝ → ℝ} {α γ : ℝ}
    (hK : ∀ t : ℝ, HasDerivAt K (K' t) t) (hK' : ∀ t : ℝ, HasDerivAt K' (α * K t + γ) t)
    (hK0 : K 0 = 0) (hK'0 : K' 0 = 0) (t : ℝ) :
    K t = if α < 0 then -(2 * γ / α) * Real.sin (Real.sqrt (-α) * t / 2) ^ 2
      else if 0 < α then (2 * γ / α) * Real.sinh (Real.sqrt α * t / 2) ^ 2
      else (γ / 2) * t ^ 2 := by
  split_ifs with hlt hgt
  · exact complexity_ode_unique_neg hlt hK hK' hK0 hK'0 t
  · exact complexity_ode_unique_pos hgt hK hK' hK0 hK'0 t
  · have h0 : α = 0 := by linarith
    subst h0; exact complexity_ode_unique_zero hK (fun s ↦ by simpa using hK' s) hK0 hK'0 t

/-- Finite-dimensional closed-form specialization when $2 \le D$, $0 < \gamma$, and
$\alpha = -\frac{2\gamma}{D - 1}$ (`KCbound.tex:365–368`). -/
theorem complexity_ode_unique_fin_neg {K K' : ℝ → ℝ} {D : ℕ} (hD : 2 ≤ D) {γ : ℝ} (hγ : 0 < γ)
    (hK : ∀ t : ℝ, HasDerivAt K (K' t) t)
    (hK' : ∀ t : ℝ, HasDerivAt K' ((-(2 * γ) / ((D : ℝ) - 1)) * K t + γ) t)
    (hK0 : K 0 = 0) (hK'0 : K' 0 = 0) (t : ℝ) :
    K t = ((D : ℝ) - 1) * Real.sin (Real.sqrt (γ / (2 * ((D : ℝ) - 1))) * t) ^ 2 := by
  have hD2 : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hD1 : (0 : ℝ) < (D : ℝ) - 1 := by linarith
  have hα : -(2 * γ) / ((D : ℝ) - 1) < 0 := div_neg_of_neg_of_pos (by linarith) hD1
  rw [complexity_ode_unique_neg hα hK hK' hK0 hK'0 t]
  have hc : -(2 * γ / (-(2 * γ) / ((D : ℝ) - 1))) = (D : ℝ) - 1 := by field_simp [hγ.ne', hD1.ne']
  have hsq : (Real.sqrt (-(-(2 * γ) / ((D : ℝ) - 1))) / 2) ^ 2 =
      (Real.sqrt (γ / (2 * ((D : ℝ) - 1)))) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by linarith [hα.le]), Real.sq_sqrt (by positivity)]
    field_simp [hD1.ne']
  have hrt := (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  rw [hc, show Real.sqrt (-(-(2 * γ) / ((D : ℝ) - 1))) * t / 2 =
    Real.sqrt (γ / (2 * ((D : ℝ) - 1))) * t by rw [← hrt]; ring]

/-- Closed-form Krylov complexity `krylovComplexityFin D b hD t` under
`IsComplexityAlgebraClosedFin D b α γ`. -/
theorem krylovComplexityFin_eq_of_isComplexityAlgebraClosedFin {D : ℕ} {b : ℕ → ℝ} {α γ : ℝ}
    (hclosed : IsComplexityAlgebraClosedFin D b α γ) (hD : 0 < D) (t : ℝ) :
    krylovComplexityFin D b hD t =
      if α < 0 then -(2 * γ / α) * Real.sin (Real.sqrt (-α) * t / 2) ^ 2
      else if 0 < α then (2 * γ / α) * Real.sinh (Real.sqrt α * t / 2) ^ 2
      else (γ / 2) * t ^ 2 := by
  obtain ⟨h0, hd0, hK, hK'⟩ := complexity_ode_fin hclosed hD
  exact complexity_ode_sol hK hK' h0 hd0 t

/-- For any strict finite-dimensional Lanczos sequence with `2 ≤ D` obeying
`IsComplexityAlgebraClosedFin D b α γ`, $K(t) = (D - 1)\sin^2(\omega t)$ with
$\omega = \sqrt{\gamma / (2(D - 1))}$. -/
theorem krylovComplexityFin_neg_of_isComplexityAlgebraClosedFin {D : ℕ} (hD : 2 ≤ D)
    {b : ℕ → ℝ} (hb : IsStrictLanczosSeq (D : ℕ∞) b) {α γ : ℝ}
    (hclosed : IsComplexityAlgebraClosedFin D b α γ) (t : ℝ) :
    krylovComplexityFin D b (by omega) t =
      ((D : ℝ) - 1) * Real.sin (Real.sqrt (γ / (2 * ((D : ℝ) - 1))) * t) ^ 2 := by
  have hq := (isComplexityAlgebraClosedFin_iff_isQuadraticLanczos hb.toIsLanczosSeq α γ).mp hclosed
  have hγ := gamma_pos_of_isStrictLanczosSeq (by exact_mod_cast hD) hb hq
  have hα := alpha_eq_neg_two_gamma_div hD hb.toIsLanczosSeq hq
  obtain ⟨h0, hd0, hK, hK'⟩ := complexity_ode_fin hclosed (by omega)
  rw [hα] at hK'
  exact complexity_ode_unique_fin_neg hD hγ hK hK' h0 hd0 t

end

end Papers.arxiv_2202_05006
