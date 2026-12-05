module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Quantum vs classical birth and
   death processes; exactly solvable examples", arXiv:2212.10710,
   https://arxiv.org/abs/2212.10710v1, DOI: https://doi.org/10.1063/5.0161779. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_10710.QuantumProcess

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Long-Time Quantum Averages, Non-Convergence, and Damped Excited States

Formalization of the remaining parts of Section 4 (`\label{sec:qBD}`, `main.tex:741–789`) of
`arXiv:2212.10710` (`arXiv:2212.10710v1`) on both finite (`Fin (N + 1)`) and semi-infinite (`ℕ`)
state spaces: cosine expansions for continuous-time and discrete-time branching probabilities
(`\eqref{psi2}`, `\eqref{psi2d}`), non-convergence of quantum amplitudes and probabilities as
`t → ∞` (`ℓ → ∞`), continuous-time and discrete-time long-time Cesàro averages (`\eqref{taverage}`,
`\eqref{taverage2}`) and their spatial symmetry, damped excited-state evolution (`\mathcal{E}'(n)`
with decay rate `ε > 0`), and a disproof plus sharp repair of the printed damped point-to-point
limit at `main.tex:788`, verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_10710.finQuantumAmplitude_norm_sq_eq`,
  `Papers.arxiv_2212_10710.finDiscreteQuantumAmplitude_norm_sq_eq`,
  `Papers.arxiv_2212_10710.nat_phiHat_prod_abs_summable`,
  `Papers.arxiv_2212_10710.natQuantumAmplitude_diag_summable`,
  `Papers.arxiv_2212_10710.natQuantumAmplitude_offDiag_summable`,
  `Papers.arxiv_2212_10710.natQuantumAmplitude_norm_sq_eq`,
  `Papers.arxiv_2212_10710.natDiscreteQuantumAmplitude_norm_sq_eq`: cosine expansions of `|Ψ|²`
  and `|Ψᵈ|²` on `Fin (N + 1)` and `ℕ` with explicit diagonal and off-diagonal summability.
* `Papers.arxiv_2212_10710.finQuantumAmplitude_not_tendsto`,
  `Papers.arxiv_2212_10710.finDiscreteQuantumAmplitude_not_tendsto`,
  `Papers.arxiv_2212_10710.natQuantumAmplitude_not_tendsto`,
  `Papers.arxiv_2212_10710.natQuantumAmplitude_not_tendsto_of_bd`,
  `Papers.arxiv_2212_10710.natDiscreteQuantumAmplitude_not_tendsto`,
  `Papers.arxiv_2212_10710.natDiscreteQuantumAmplitude_not_tendsto_of_bounds`: non-convergence
  of `Ψ(0, 0; t)`, `|Ψ(0, 0; t)|²`, `Ψᵈ(0, 0; ℓ)`, and `|Ψᵈ(0, 0; ℓ)|²` as `t → ∞` (`ℓ → ∞`).
* `Papers.arxiv_2212_10710.finQuantumAmplitude_timeAverage_tendsto`,
  `Papers.arxiv_2212_10710.finDiscreteQuantumAmplitude_timeAverage_tendsto`,
  `Papers.arxiv_2212_10710.natQuantumAmplitude_timeAverage_tendsto`,
  `Papers.arxiv_2212_10710.natDiscreteQuantumAmplitude_timeAverage_tendsto`,
  `Papers.arxiv_2212_10710.natDiscreteQuantumAmplitude_timeAverage_tendsto_of_bounds`,
  `Papers.arxiv_2212_10710.fin_timeAverage_symm`,
  `Papers.arxiv_2212_10710.nat_timeAverage_symm`: continuous and discrete long-time Cesàro
  averages on `Fin (N + 1)` and `ℕ` and their symmetry in `x` and `y`.
* `Papers.arxiv_2212_10710.dampedSpectrum`,
  `Papers.arxiv_2212_10710.finDampedQuantumState`,
  `Papers.arxiv_2212_10710.finDampedQuantumAmplitude`,
  `Papers.arxiv_2212_10710.natDampedQuantumOp`,
  `Papers.arxiv_2212_10710.natDampedQuantumState`,
  `Papers.arxiv_2212_10710.natDampedQuantumAmplitude`,
  `Papers.arxiv_2212_10710.finDampedQuantumState_inner_tendsto`,
  `Papers.arxiv_2212_10710.natDampedQuantumState_inner_tendsto`,
  `Papers.arxiv_2212_10710.finDampedQuantumAmplitude_tendsto`,
  `Papers.arxiv_2212_10710.finDampedQuantumAmplitude_norm_sq_tendsto`,
  `Papers.arxiv_2212_10710.natDampedQuantumAmplitude_tendsto`,
  `Papers.arxiv_2212_10710.natDampedQuantumAmplitude_norm_sq_tendsto`,
  `Papers.arxiv_2212_10710.finDampedQuantumAmplitude_erratum_counterexample`,
  `Papers.arxiv_2212_10710.finDampedQuantumAmplitude_erratum_concrete_counterexample`: damped
  excited-state evolution, overlap and sharp point-to-point limits, and Erratum 2 counterexamples.

## Source correspondence

* `main.tex` (`arXiv:2212.10710v1`), Section 4:
  - `\eqref{psi2}`, `\eqref{psi2d}` (lines 741–753): `finQuantumAmplitude_norm_sq_eq`,
    `finDiscreteQuantumAmplitude_norm_sq_eq`, `natQuantumAmplitude_norm_sq_eq`,
    `natDiscreteQuantumAmplitude_norm_sq_eq`.
  - Non-convergence (lines 755–757): `finQuantumAmplitude_not_tendsto`,
    `finDiscreteQuantumAmplitude_not_tendsto`, `natQuantumAmplitude_not_tendsto`,
    `natQuantumAmplitude_not_tendsto_of_bd`, `natDiscreteQuantumAmplitude_not_tendsto`,
    `natDiscreteQuantumAmplitude_not_tendsto_of_bounds`.
  - `\eqref{taverage}`, `\eqref{taverage2}` and symmetry (lines 758–767):
    `finQuantumAmplitude_timeAverage_tendsto`, `finDiscreteQuantumAmplitude_timeAverage_tendsto`,
    `natQuantumAmplitude_timeAverage_tendsto`, `natDiscreteQuantumAmplitude_timeAverage_tendsto`,
    `fin_timeAverage_symm`, `nat_timeAverage_symm`.
  - Damped excited states (lines 768–789): `dampedSpectrum`, `finDampedQuantumState`,
    `finDampedQuantumAmplitude`, `natDampedQuantumOp`, `natDampedQuantumState`,
    `natDampedQuantumAmplitude`, `finDampedQuantumState_inner_tendsto`,
    `natDampedQuantumState_inner_tendsto`, `finDampedQuantumAmplitude_tendsto`,
    `finDampedQuantumAmplitude_norm_sq_tendsto`, `natDampedQuantumAmplitude_tendsto`,
    `natDampedQuantumAmplitude_norm_sq_tendsto`,
    `finDampedQuantumAmplitude_erratum_counterexample`,
    `finDampedQuantumAmplitude_erratum_concrete_counterexample`.

## Formalization Notes

* In `arXiv:2212.10710v1`, Section 4 (`main.tex:786–789`), substituting `φ(z) = δ_{z, y}` and
  `χ(u) = δ_{u, x}` into the overlap limit `∑_{u, z} φ̂₀(u) φ̂₀(z) χ(u)* φ(z)` yields
  `φ̂₀(x) φ̂₀(y) = d₀² φ₀(x) φ₀(y)`, not the unnormalized `φ₀(x) φ₀(y)` printed at
  `main.tex:788`, whereas `|φ̂₀(x) φ̂₀(y)|² = (d₀² φ₀(x)²)(d₀² φ₀(y)²) = π(x) π(y)` is exact.
  For every finite process with `1 ≤ N`, `d₀² < 1`, so at `x = y = 0` (`φ₀(0) = 1`) the damped
  limit equals `d₀² < 1` rather than `1`, and its squared modulus equals `π(0)² < 1`; see
  `finDampedQuantumAmplitude_erratum_counterexample` and
  `finDampedQuantumAmplitude_erratum_concrete_counterexample`, together with the sharp repairs
  `finDampedQuantumAmplitude_tendsto` and `natDampedQuantumAmplitude_tendsto`.
-/

public section
noncomputable section
namespace Papers.arxiv_2212_10710

open Finset Filter Complex MeasureTheory
open scoped ENNReal BigOperators Topology InnerProductSpace

/-! ### Section 1: Transition Probability Cosine Expansions -/
private lemma norm_exp_neg_I (x : ℝ) : ‖Complex.exp (-I * (x : ℂ))‖ = 1 := by
  rw [show -I * (x : ℂ) = ((-x : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
private lemma fin_Ioi_sum_eq_tsum {ι : Type*} [Fintype ι] [LinearOrder ι]
    [LocallyFiniteOrderTop ι] (g : ι → ι → ℝ) :
    (∑ m : ι, ∑ n ∈ Ioi m, g n m) = ∑' p : {p : ι × ι // p.2 < p.1}, g p.1.1 p.1.2 := by
  rw [tsum_fintype, ← sum_subtype (univ.filter fun p : ι × ι ↦ p.2 < p.1) (fun _ ↦ by simp)
    (fun p ↦ g p.1 p.2), sum_filter, Fintype.sum_prod_type, sum_comm]
  exact sum_congr rfl fun _ _ ↦ by rw [← sum_filter]; congr 1; ext; simp
private def pairSplitEquiv (ι : Type*) [LinearOrder ι] :
    ι ⊕ ({p : ι × ι // p.2 < p.1} ⊕ {p : ι × ι // p.2 < p.1}) ≃ ι × ι where
  toFun | .inl n => (n, n) | .inr (.inl p) => p.1 | .inr (.inr p) => (p.1.2, p.1.1)
  invFun p := if h1 : p.2 < p.1 then .inr (.inl ⟨p, h1⟩)
    else if h2 : p.1 < p.2 then .inr (.inr ⟨(p.2, p.1), h2⟩) else .inl p.1
  left_inv
    | .inl _ => by simp
    | .inr (.inl ⟨_, h⟩) => by simp [h]
    | .inr (.inr ⟨_, h⟩) => by simp [h, not_lt.mpr h.le]
  right_inv
    | (a, b) => by
      rcases lt_trichotomy b a with h | rfl | h
      exacts [by simp [h], by simp, by simp [h, not_lt.mpr h.le]]
private lemma pair_tsum_split {ι : Type*} [LinearOrder ι] (g : ι × ι → ℝ) (hg : Summable g)
    (hsym : ∀ n m : ι, g (n, m) = g (m, n)) : (∑' p : ι × ι, g p) =
      (∑' n : ι, g (n, n)) + 2 * ∑' p : {p : ι × ι // p.2 < p.1}, g p.1 := by
  have hg' := (pairSplitEquiv ι).summable_iff.mpr hg
  have hbc := hg'.comp_injective Sum.inr_injective
  have h1 := (hg'.comp_injective Sum.inl_injective).tsum_sum hbc
  have h2 :=
    (hbc.comp_injective Sum.inl_injective).tsum_sum (hbc.comp_injective Sum.inr_injective)
  dsimp only [Function.comp_def] at h1 h2
  rw [← (pairSplitEquiv ι).tsum_eq g, h1, h2]
  simp only [pairSplitEquiv, Equiv.coe_fn_mk]
  rw [tsum_congr fun p : {p : ι × ι // p.2 < p.1} ↦ hsym p.1.2 p.1.1]; ring
private lemma hasSum_phase_norm_sq_eq {ι : Type*} [LinearOrder ι] (c E : ι → ℝ)
    (hc : Summable fun n : ι ↦ |c n|) (t : ℝ) {S : ℂ} (hS : HasSum (fun n : ι ↦
      Complex.exp (-I * (E n : ℂ) * (t : ℂ)) * (c n : ℂ)) S) :
    ‖S‖ ^ 2 = (∑' n : ι, c n ^ 2) + 2 * ∑' p : {p : ι × ι // p.2 < p.1},
      Real.cos ((E p.1.1 - E p.1.2) * t) * (c p.1.1 * c p.1.2) := by
  let a : ι → ℂ := fun n ↦ Complex.exp (-I * (E n : ℂ) * (t : ℂ)) * (c n : ℂ)
  have ha : Summable fun n ↦ ‖a n‖ := hc.congr fun n ↦ by
    dsimp [a]; rw [norm_mul, mul_assoc, ← ofReal_mul, norm_exp_neg_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
  have hb : Summable fun n ↦ ‖starRingEnd ℂ (a n)‖ := ha.congr fun _ ↦ (Complex.norm_conj _).symm
  have hre_hs := reCLM.hasSum (summable_mul_of_summable_norm ha hb).hasSum
  have hre_eq (p : ι × ι) : (a p.1 * starRingEnd ℂ (a p.2)).re =
      Real.cos ((E p.1 - E p.2) * t) * (c p.1 * c p.2) := by
    dsimp [a]
    rw [map_mul, conj_ofReal, ← Complex.exp_conj, mul_mul_mul_comm, ← Complex.exp_add,
      ← ofReal_mul, show -I * (E p.1 : ℂ) * (t : ℂ) +
        starRingEnd ℂ (-I * (E p.2 : ℂ) * (t : ℂ)) = ((-(E p.1 - E p.2) * t : ℝ) : ℂ) * I by
        simp [conj_ofReal]; ring,
      mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, exp_ofReal_mul_I_re,
      show -(E p.1 - E p.2) * t = -((E p.1 - E p.2) * t) by ring, Real.cos_neg]
  have hS2 : ‖S‖ ^ 2 = ∑' p : ι × ι, Real.cos ((E p.1 - E p.2) * t) * (c p.1 * c p.2) := by
    rw [← ofReal_re (‖S‖ ^ 2), ← normSq_eq_norm_sq, ← mul_conj,
      ← ((RCLike.hasSum_conj' ℂ).mpr hS).tsum_eq, ← hS.tsum_eq,
      tsum_mul_tsum_of_summable_norm ha hb, ← reCLM_apply, ← hre_hs.tsum_eq]
    exact tsum_congr hre_eq
  rw [hS2, pair_tsum_split _ (hre_hs.summable.congr hre_eq) fun n m ↦ by
    rw [show (E n - E m) * t = -((E m - E n) * t) by ring, Real.cos_neg, mul_comm (c n)]]
  simp [sq]
/-- Cosine expansion of `|Ψ(x, y; t)|²` on `Fin (N + 1)`. -/
theorem finQuantumAmplitude_norm_sq_eq {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (t : ℝ) (x y : Fin (N + 1)) :
    ‖finQuantumAmplitude B D t x y‖ ^ 2 =
      (∑ n : Fin (N + 1), finPhiHat B D hBD n x ^ 2 * finPhiHat B D hBD n y ^ 2) +
        2 * ∑ m : Fin (N + 1), ∑ n ∈ Finset.Ioi m,
          Real.cos ((finEigenvalue B D hBD n - finEigenvalue B D hBD m) * t) *
            (finPhiHat B D hBD n x * finPhiHat B D hBD m x *
              finPhiHat B D hBD n y * finPhiHat B D hBD m y) := by
  have h := hasSum_phase_norm_sq_eq
    (fun n ↦ finPhiHat B D hBD n x * finPhiHat B D hBD n y) (finEigenvalue B D hBD)
    Summable.of_finite t ((finQuantumAmplitude_eq_spectral hBD t x y).symm ▸
      (hasSum_fintype _).congr_fun fun _ ↦ by push_cast; ring)
  rw [h, tsum_fintype, fin_Ioi_sum_eq_tsum]
  exact congr_arg₂ (· + 2 * ·) (sum_congr rfl fun _ _ ↦ by ring) (tsum_congr fun _ ↦ by ring)
/-- Cosine expansion of `|Ψᵈ(x, y; ℓ)|²` on `Fin (N + 1)`. -/
theorem finDiscreteQuantumAmplitude_norm_sq_eq {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates b d) (ℓ : ℕ) (x y : Fin (N + 1)) :
    ‖finDiscreteQuantumAmplitude b d ℓ x y‖ ^ 2 =
      (∑ n : Fin (N + 1), finPhiHat b d hBD n x ^ 2 * finPhiHat b d hBD n y ^ 2) +
        2 * ∑ m : Fin (N + 1), ∑ n ∈ Finset.Ioi m,
          Real.cos ((finEigenvalue b d hBD n - finEigenvalue b d hBD m) * (ℓ : ℝ)) *
            (finPhiHat b d hBD n x * finPhiHat b d hBD m x *
              finPhiHat b d hBD n y * finPhiHat b d hBD m y) := by
  rw [finDiscreteQuantumAmplitude_apply, finDiscreteUnitary_pow_eq_propagator,
    ← finQuantumAmplitude_apply]; exact finQuantumAmplitude_norm_sq_eq hBD (ℓ : ℝ) x y
/-- Absolute summability `∑' n, |φ̂_n(x) φ̂_n(y)|` on `ℕ`. -/
theorem nat_phiHat_prod_abs_summable (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (x y : ℕ) : Summable fun n : ℕ ↦ |phiHat n x * phiHat n y| := by
  have hs (z) : Summable fun n ↦ phiHat n z ^ 2 := by
    simpa [sq] using (natHilbertBasis_complete phiHat z z).1
  refine (((hs x).add (hs y)).mul_left (1 / 2 : ℝ)).of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    fun n ↦ ?_
  linarith [two_mul_le_add_sq |phiHat n x| |phiHat n y|, abs_mul (phiHat n x) (phiHat n y),
    sq_abs (phiHat n x), sq_abs (phiHat n y)]
/-- Summability of the diagonal terms `φ̂_n(x)² φ̂_n(y)²` on `ℕ`. -/
theorem natQuantumAmplitude_diag_summable (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (x y : ℕ) : Summable fun n : ℕ ↦ phiHat n x ^ 2 * phiHat n y ^ 2 := by
  obtain ⟨hy, h1⟩ := natHilbertBasis_complete phiHat y y; simp_rw [← sq] at hy h1
  simp only [↓reduceIte] at h1
  exact (by simpa [sq] using (natHilbertBasis_complete phiHat x x).1 :
    Summable fun n ↦ phiHat n x ^ 2).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
      mul_le_of_le_one_right (sq_nonneg _) (h1 ▸ hy.le_tsum n fun _ _ ↦ sq_nonneg _)
private lemma nat_offDiag_abs_summable (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (x y : ℕ) : Summable fun p : {p : ℕ × ℕ // p.2 < p.1} ↦
      |phiHat p.1.1 x * phiHat p.1.2 x * phiHat p.1.1 y * phiHat p.1.2 y| := by
  have ha := nat_phiHat_prod_abs_summable phiHat x y
  have hp : Summable fun p : ℕ × ℕ ↦
      |phiHat p.1 x * phiHat p.2 x * phiHat p.1 y * phiHat p.2 y| :=
    (ha.mul_of_nonneg ha (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)).congr fun _ ↦ by
      rw [← abs_mul]; congr 1; ring
  exact hp.subtype fun p : ℕ × ℕ ↦ p.2 < p.1
/-- Summability of the off-diagonal terms `φ̂_n(x) φ̂_m(x) φ̂_n(y) φ̂_m(y)` over `m < n`. -/
theorem natQuantumAmplitude_offDiag_summable
    (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (x y : ℕ) :
    Summable fun p : {p : ℕ × ℕ // p.2 < p.1} ↦
      phiHat p.1.1 x * phiHat p.1.2 x * phiHat p.1.1 y * phiHat p.1.2 y := by
  have ha := nat_phiHat_prod_abs_summable phiHat x y
  have hp : Summable fun p : ℕ × ℕ ↦
      |phiHat p.1 x * phiHat p.2 x * phiHat p.1 y * phiHat p.2 y| :=
    (ha.mul_of_nonneg ha (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)).congr fun _ ↦ by
      rw [← abs_mul]; congr 1; ring
  exact Summable.of_abs (hp.subtype fun p : ℕ × ℕ ↦ p.2 < p.1)
/-- Cosine expansion of `|Ψ(x, y; t)|²` on `ℕ`. -/
theorem natQuantumAmplitude_norm_sq_eq (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (E : ℕ → ℝ) (t : ℝ) (x y : ℕ) :
    ‖natQuantumAmplitude phiHat E t x y‖ ^ 2 =
      (∑' n : ℕ, phiHat n x ^ 2 * phiHat n y ^ 2) +
        2 * ∑' p : {p : ℕ × ℕ // p.2 < p.1},
          Real.cos ((E p.1.1 - E p.1.2) * t) *
            (phiHat p.1.1 x * phiHat p.1.2 x * phiHat p.1.1 y * phiHat p.1.2 y) := by
  have h := hasSum_phase_norm_sq_eq (fun n ↦ phiHat n x * phiHat n y) E
    (nat_phiHat_prod_abs_summable phiHat x y) t
    ((natQuantumAmplitude_hasSum phiHat E t x y).congr_fun fun _ ↦ by push_cast; ring)
  rw [h]; exact congr_arg₂ (· + 2 * ·) (tsum_congr fun _ ↦ by ring) (tsum_congr fun _ ↦ by ring)
/-- Cosine expansion of `|Ψᵈ(x, y; ℓ)|²` on `ℕ`. -/
theorem natDiscreteQuantumAmplitude_norm_sq_eq
    (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (Ed : ℕ → ℝ) (ℓ : ℕ) (x y : ℕ) :
    ‖natDiscreteQuantumAmplitude phiHat Ed ℓ x y‖ ^ 2 =
      (∑' n : ℕ, phiHat n x ^ 2 * phiHat n y ^ 2) +
        2 * ∑' p : {p : ℕ × ℕ // p.2 < p.1},
          Real.cos ((Ed p.1.1 - Ed p.1.2) * (ℓ : ℝ)) *
            (phiHat p.1.1 x * phiHat p.1.2 x * phiHat p.1.1 y * phiHat p.1.2 y) := by
  rw [show natDiscreteQuantumAmplitude phiHat Ed ℓ x y = natQuantumAmplitude phiHat Ed ℓ x y by
    simp only [natDiscreteQuantumAmplitude_eq_spectral, natQuantumAmplitude_eq_spectral,
      ofReal_natCast]]
  exact natQuantumAmplitude_norm_sq_eq phiHat Ed (ℓ : ℝ) x y

/-! ### Section 2: Non-Convergence as `t → ∞` and `ℓ → ∞` -/
private lemma exists_nat_seq_exp_tendsto_one {K : ℕ} (E : Fin K → ℝ) :
    ∃ ℓ : ℕ → ℕ, (∀ m : ℕ, m ≤ ℓ m) ∧ ∀ j : Fin K,
      Tendsto (fun m : ℕ ↦ Complex.exp (-I * (E j : ℂ) * (ℓ m : ℂ))) atTop (𝓝 1) := by
  obtain ⟨_, φ, hm, hl⟩ := CompactSpace.tendsto_subseq (fun m (j : Fin K) ↦ Circle.exp (-E j * m))
  refine ⟨fun m ↦ φ (2 * m) - φ m, fun m ↦ ?_, fun j ↦ ?_⟩
  · have hs (k) : φ m + k ≤ φ (m + k) := Nat.rec (by simp)
      (fun n ih ↦ Nat.succ_le_of_lt (ih.trans_lt (hm (Nat.lt_succ_self (m + n))))) k
    have := hs m; rw [show m + m = 2 * m by omega] at this; dsimp only; omega
  · have hj := (((tendsto_pi_nhds.mp hl) j).comp ((tendsto_atTop_atTop
      (f := fun m : ℕ ↦ 2 * m)).mpr fun b ↦ ⟨b, fun _ _ ↦ by omega⟩)).mul
      ((tendsto_pi_nhds.mp hl) j).inv
    rw [mul_inv_cancel] at hj
    have hcoe : Continuous (fun z : Circle ↦ (z : ℂ)) := continuous_subtype_val
    refine ((hcoe.tendsto 1).comp hj).congr fun m ↦ ?_
    dsimp; rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1
    rw [Nat.cast_sub (hm.monotone (by omega))]; push_cast; ring
private lemma tendsto_subseq_ge {ℓ : ℕ → ℕ} (hge : ∀ m, m ≤ ℓ m) : Tendsto ℓ atTop atTop :=
  tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun m hm ↦ hm.trans (hge m)⟩
private lemma exists_seq_shift_tendsto {ι : Type*} (w E : ι → ℝ) (hw0 : ∀ n, 0 ≤ w n)
    (hw1 : HasSum w 1) (S : ℝ → ℂ) (hS : ∀ t : ℝ, HasSum (fun n : ι ↦
      Complex.exp (-I * (E n : ℂ) * (t : ℂ)) * (w n : ℂ)) (S t)) (t₀ : ℝ) :
    ∃ ℓ : ℕ → ℕ, (∀ m : ℕ, m ≤ ℓ m) ∧
      Tendsto (fun m : ℕ ↦ S ((ℓ m : ℝ) + t₀)) atTop (𝓝 (S t₀)) := by
  have hws := hw1.summable; let ef (t : ℝ) (n : ι) := Complex.exp (-I * (E n : ℂ) * (t : ℂ))
  have he1 (t n) : ‖ef t n‖ = 1 := by
    dsimp [ef]; rw [mul_assoc, ← ofReal_mul]; exact norm_exp_neg_I _
  have hch (m : ℕ) : ∃ ℓm, m ≤ ℓm ∧ ‖S ((ℓm : ℝ) + t₀) - S t₀‖ < 3 / ((m : ℝ) + 2) := by
    let δ : ℝ := 1 / ((m : ℝ) + 2); have hε : 0 < δ := by positivity
    obtain ⟨s, hs⟩ := (hw1.eventually (Metric.ball_mem_nhds 1 hε)).exists
    have hle1 : ∑ n ∈ s, w n ≤ 1 := hw1.tsum_eq ▸ hws.sum_le_tsum s fun _ _ ↦ hw0 _
    have hst : 1 - ∑ n ∈ s, w n < δ := by
      linarith [neg_le_abs (∑ n ∈ s, w n - 1), Metric.mem_ball.mp hs,
        Real.dist_eq (∑ n ∈ s, w n) 1]
    let e := s.equivFin
    obtain ⟨r, hr_ge, hr_lim⟩ := exists_nat_seq_exp_tendsto_one (fun j ↦ E (e.symm j).1)
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (eventually_all.mpr fun j ↦ eventually_atTop.mpr
      (by simpa only [Complex.dist_eq] using Metric.tendsto_atTop.mp (hr_lim j) _ hε))
    let ℓm := r (max m k₀); let d : ι → ℂ := fun n ↦ (ef ℓm n - 1) * (ef t₀ n * w n)
    have hdiff : HasSum d (S ((ℓm : ℝ) + t₀) - S t₀) := ((hS _).sub (hS t₀)).congr_fun fun n ↦ by
      dsimp [d, ef]
      rw [sub_mul, one_mul, ← mul_assoc, ← Complex.exp_add,
        show -I * ↑(E n) * ↑ℓm + -I * ↑(E n) * ↑t₀ =
          -I * ↑(E n) * ↑(↑ℓm + t₀) by push_cast; ring]
    have hnt (n) : ‖d n‖ ≤ ‖ef ℓm n - 1‖ * w n := by
      dsimp [d]; rw [norm_mul, norm_mul, he1, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (hw0 n)]
    have hle2 (n) : ‖d n‖ ≤ 2 * w n := (hnt n).trans (mul_le_mul_of_nonneg_right
      ((norm_sub_le _ _).trans (by rw [he1, norm_one]; norm_num)) (hw0 n))
    have hdom : Summable fun n ↦ ‖d n‖ :=
      (hws.mul_left 2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle2
    have hhead : ∑ n ∈ s, ‖d n‖ ≤ δ := (sum_le_sum fun n hn ↦ (hnt n).trans
      (mul_le_mul_of_nonneg_right (by simpa [ef, e.symm_apply_apply ⟨n, hn⟩] using
        (hk₀ _ (le_max_right m k₀) (e ⟨n, hn⟩)).le) (hw0 n))).trans
      (by rw [← mul_sum]; exact (mul_le_mul_of_nonneg_left hle1 hε.le).trans_eq (mul_one _))
    have h1 := ((hdom.comp_injective Subtype.val_injective).tsum_le_tsum
      (fun n : ↑((s : Set ι)ᶜ) ↦ hle2 n.1)
      ((hws.comp_injective Subtype.val_injective).mul_left 2)).trans_eq tsum_mul_left
    have hts := hws.sum_add_tsum_compl (s := s); rw [hw1.tsum_eq] at hts
    refine ⟨ℓm, (le_max_left m k₀).trans (hr_ge _), ?_⟩; rw [← hdiff.tsum_eq]
    linarith [(norm_tsum_le_tsum_norm hdom).trans_eq (hdom.sum_add_tsum_compl (s := s)).symm,
      mul_lt_mul_of_pos_left hst two_pos, show δ + 2 * δ = 3 / ((m : ℝ) + 2) by dsimp [δ]; ring]
  exact ⟨fun m ↦ (hch m).choose, fun m ↦ (hch m).choose_spec.1,
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ (hch m).choose_spec.2.le) (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))⟩
private lemma phase_norm_sq_lt_one {ι : Type*} [LinearOrder ι] (w E : ι → ℝ)
    (hw0 : ∀ n, 0 ≤ w n) (hw1 : HasSum w 1) (S : ℝ → ℂ) (hS : ∀ t : ℝ, HasSum (fun n : ι ↦
      Complex.exp (-I * (E n : ℂ) * (t : ℂ)) * (w n : ℂ)) (S t)) {t₀ : ℝ} {n₀ n₁ : ι}
    (hcos : Real.cos ((E n₀ - E n₁) * t₀) < 1) (h0 : w n₀ ≠ 0) (h1 : w n₁ ≠ 0) :
    ‖S t₀‖ ^ 2 < 1 := by
  let P := {p : ι × ι // p.2 < p.1}
  let gt : P → ℝ := fun p ↦ Real.cos ((E p.1.1 - E p.1.2) * t₀) * (w p.1.1 * w p.1.2)
  have hg0 : Summable fun p : P ↦ w p.1.1 * w p.1.2 :=
    (hw1.summable.mul_of_nonneg hw1.summable hw0 hw0).subtype fun p : ι × ι ↦ p.2 < p.1
  have hgt : Summable gt := hg0.of_norm_bounded fun p ↦ by
    have hnn := mul_nonneg (hw0 p.1.1) (hw0 p.1.2)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
    exact mul_le_of_le_one_left hnn (Real.abs_cos_le_one _)
  have hwa : Summable fun n ↦ |w n| := hw1.summable.congr fun n ↦ (abs_of_nonneg (hw0 n)).symm
  have h0eq := hasSum_phase_norm_sq_eq w E hwa 0 (hS 0)
  have hteq := hasSum_phase_norm_sq_eq w E hwa t₀ (hS t₀)
  rw [(hS 0).unique (by simpa using ofRealCLM.hasSum hw1), norm_one, one_pow] at h0eq
  simp only [mul_zero, Real.cos_zero, one_mul] at h0eq
  have hle : gt ≤ fun p : P ↦ w p.1.1 * w p.1.2 :=
    fun _ ↦ mul_le_of_le_one_left (mul_nonneg (hw0 _) (hw0 _)) (Real.cos_le_one _)
  have hlt : ∑' p : P, gt p < ∑' p : P, w p.1.1 * w p.1.2 := by
    have hw0p := lt_of_le_of_ne (hw0 n₀) h0.symm; have hw1p := lt_of_le_of_ne (hw0 n₁) h1.symm
    rcases lt_or_gt_of_ne (fun h ↦ by subst h; simp at hcos : n₀ ≠ n₁) with hlt | hlt
    · exact hgt.tsum_lt_tsum hle (i := ⟨(n₁, n₀), hlt⟩) (mul_lt_of_lt_one_left (mul_pos hw1p hw0p)
        (by simpa [show (E n₁ - E n₀) * t₀ = -((E n₀ - E n₁) * t₀) by ring, Real.cos_neg]
          using hcos)) hg0
    · exact hgt.tsum_lt_tsum hle (i := ⟨(n₀, n₁), hlt⟩)
        (mul_lt_of_lt_one_left (mul_pos hw0p hw1p) hcos) hg0
  change ‖S t₀‖ ^ 2 = (∑' n : ι, w n ^ 2) + 2 * ∑' p : P, gt p at hteq
  change 1 = (∑' n : ι, w n ^ 2) + 2 * ∑' p : P, w p.1.1 * w p.1.2 at h0eq; linarith
private lemma spectral_not_tendsto {ι α : Type*} [LinearOrder ι] [Preorder α]
    (w E : ι → ℝ) (hw0 : ∀ n, 0 ≤ w n) (hw1 : HasSum w 1) (S : ℝ → ℂ) (hS : ∀ t : ℝ, HasSum
      (fun n : ι ↦ Complex.exp (-I * (E n : ℂ) * (t : ℂ)) * (w n : ℂ)) (S t))
    (t₀ : ℝ) {n₀ n₁ : ι} (hcos : Real.cos ((E n₀ - E n₁) * t₀) < 1) (h0 : w n₀ ≠ 0)
    (h1 : w n₁ ≠ 0) (F : α → ℂ) (hsub : ∀ L : ℝ, Tendsto (fun x ↦ ‖F x‖ ^ 2) atTop (𝓝 L) →
      (∀ ℓ : ℕ → ℕ, (∀ m, m ≤ ℓ m) → Tendsto (fun m ↦ ‖S (ℓ m : ℝ)‖ ^ 2) atTop (𝓝 L)) ∧
      (∀ ℓ : ℕ → ℕ, (∀ m, m ≤ ℓ m) →
        Tendsto (fun m ↦ ‖S ((ℓ m : ℝ) + t₀)‖ ^ 2) atTop (𝓝 L))) :
    (¬ ∃ L : ℂ, Tendsto F atTop (𝓝 L)) ∧ ¬ ∃ L : ℝ, Tendsto (fun x ↦ ‖F x‖ ^ 2) atTop (𝓝 L) := by
  have hfn : Continuous fun z : ℂ ↦ ‖z‖ ^ 2 := continuous_norm.pow 2
  have hno : ¬ ∃ L : ℝ, Tendsto (fun x ↦ ‖F x‖ ^ 2) atTop (𝓝 L) := by
    rintro ⟨L, hL⟩; obtain ⟨h1', h2'⟩ := hsub L hL
    have hS0 : S 0 = 1 := (hS 0).unique (by simpa using ofRealCLM.hasSum hw1)
    obtain ⟨ℓ₁, hℓ₁_ge, hℓ₁_lim⟩ := exists_seq_shift_tendsto w E hw0 hw1 S hS 0
    have hL1 : L = 1 := tendsto_nhds_unique (h1' ℓ₁ hℓ₁_ge)
      (by simpa [Function.comp_def, add_zero, hS0] using (hfn.tendsto _).comp hℓ₁_lim)
    obtain ⟨ℓ₂, hℓ₂_ge, hℓ₂_lim⟩ := exists_seq_shift_tendsto w E hw0 hw1 S hS t₀
    have hL2 : L = ‖S t₀‖ ^ 2 := tendsto_nhds_unique (h2' ℓ₂ hℓ₂_ge)
      (by simpa [Function.comp_def] using (hfn.tendsto _).comp hℓ₂_lim)
    linarith [phase_norm_sq_lt_one w E hw0 hw1 S hS hcos h0 h1]
  exact ⟨fun ⟨L, hL⟩ ↦ hno ⟨‖L‖ ^ 2, (hfn.tendsto L).comp hL⟩, hno⟩
private lemma spectral_continuous_not_tendsto {ι : Type*} [LinearOrder ι] (w E : ι → ℝ)
    (hw0 : ∀ n, 0 ≤ w n) (hw1 : HasSum w 1) (S : ℝ → ℂ) (hS : ∀ t : ℝ, HasSum (fun n : ι ↦
      Complex.exp (-I * (E n : ℂ) * (t : ℂ)) * (w n : ℂ)) (S t))
    {n₀ n₁ : ι} (hE : E n₀ ≠ E n₁) (h0 : w n₀ ≠ 0) (h1 : w n₁ ≠ 0) :
    (¬ ∃ L : ℂ, Tendsto S atTop (𝓝 L)) ∧ ¬ ∃ L : ℝ, Tendsto (fun t ↦ ‖S t‖ ^ 2) atTop (𝓝 L) := by
  have hcos : Real.cos ((E n₀ - E n₁) * (1 / (E n₀ - E n₁))) < 1 := by
    rw [mul_one_div_cancel (sub_ne_zero.mpr hE)]
    linarith [Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.two_le_pi])
      zero_lt_one, Real.cos_zero]
  exact spectral_not_tendsto w E hw0 hw1 S hS _ hcos h0 h1 S fun _ hL ↦
    ⟨fun _ hge ↦ hL.comp (tendsto_natCast_atTop_atTop.comp (tendsto_subseq_ge hge)),
      fun _ hge ↦ hL.comp ((tendsto_natCast_atTop_atTop.comp
        (tendsto_subseq_ge hge)).atTop_add tendsto_const_nhds)⟩
private lemma spectral_discrete_not_tendsto {ι : Type*} [LinearOrder ι] (w E : ι → ℝ)
    (hw0 : ∀ n, 0 ≤ w n) (hw1 : HasSum w 1) (S : ℝ → ℂ) (hS : ∀ t : ℝ, HasSum (fun n : ι ↦
      Complex.exp (-I * (E n : ℂ) * (t : ℂ)) * (w n : ℂ)) (S t))
    {n₀ n₁ : ι} (hcos : Real.cos ((E n₀ - E n₁) * 1) < 1) (h0 : w n₀ ≠ 0) (h1 : w n₁ ≠ 0)
    (Sd : ℕ → ℂ) (hSd : ∀ k : ℕ, Sd k = S k) : (¬ ∃ L : ℂ, Tendsto Sd atTop (𝓝 L)) ∧
      ¬ ∃ L : ℝ, Tendsto (fun ℓ ↦ ‖Sd ℓ‖ ^ 2) atTop (𝓝 L) :=
  spectral_not_tendsto w E hw0 hw1 S hS 1 hcos h0 h1 Sd fun L hL ↦
    have hL' : Tendsto (fun k : ℕ ↦ ‖S (k : ℝ)‖ ^ 2) atTop (𝓝 L) := hL.congr fun k ↦ by rw [hSd]
    ⟨fun _ hge ↦ hL'.comp (tendsto_subseq_ge hge), fun ℓ hge ↦ (hL'.comp (tendsto_subseq_ge
      (fun m ↦ by have := hge m; omega : ∀ m, m ≤ ℓ m + 1))).congr fun m ↦ by
        simp only [Function.comp_def]; push_cast; rfl⟩
private lemma fin_sq_hasSum {N : ℕ} {B D : Fin (N + 1) → ℝ} (hBD : IsFinBirthDeathRates B D) :
    HasSum (fun n : Fin (N + 1) ↦ finPhiHat B D hBD n 0 ^ 2) 1 :=
  (by simpa [sq] using finPhiHat_complete hBD 0 0 : ∑ n, finPhiHat B D hBD n 0 ^ 2 = 1) ▸
    hasSum_fintype _
private lemma fin_amp_hasSum {N : ℕ} {B D : Fin (N + 1) → ℝ} (hBD : IsFinBirthDeathRates B D)
    (t : ℝ) : HasSum (fun n : Fin (N + 1) ↦ Complex.exp (-I * (finEigenvalue B D hBD n : ℂ) *
      (t : ℂ)) * ((finPhiHat B D hBD n 0 ^ 2 : ℝ) : ℂ)) (finQuantumAmplitude B D t 0 0) := by
  rw [finQuantumAmplitude_eq_spectral hBD t 0 0]
  exact (hasSum_fintype _).congr_fun fun _ ↦ by push_cast; ring
private lemma nat_sq_hasSum (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) :
    HasSum (fun n : ℕ ↦ phiHat n 0 ^ 2) 1 :=
  (by simpa [sq] using (natHilbertBasis_complete phiHat 0 0).2 : ∑' n, phiHat n 0 ^ 2 = 1) ▸
    by simpa [sq] using (natHilbertBasis_complete phiHat 0 0).1.hasSum
/-- Non-convergence of `Ψ(0, 0; t)` and `|Ψ(0, 0; t)|²` as `t → ∞` on `Fin (N + 1)` (`1 ≤ N`). -/
theorem finQuantumAmplitude_not_tendsto {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (hN : 1 ≤ N) :
    (¬ ∃ L : ℂ, Tendsto (fun t : ℝ ↦ finQuantumAmplitude B D t 0 0) atTop (𝓝 L)) ∧
      (¬ ∃ L : ℝ, Tendsto (fun t : ℝ ↦ ‖finQuantumAmplitude B D t 0 0‖ ^ 2) atTop (𝓝 L)) :=
  let n₁ : Fin (N + 1) := ⟨1, by omega⟩
  spectral_continuous_not_tendsto (fun n ↦ finPhiHat B D hBD n 0 ^ 2)
    (finEigenvalue B D hBD) (fun _ ↦ sq_nonneg _) (fin_sq_hasSum hBD)
    (fun t ↦ finQuantumAmplitude B D t 0 0) (fin_amp_hasSum hBD)
    (by rw [finEigenvalue_zero hBD]
        exact (finEigenvalue_pos hBD (by simp [n₁, Fin.ext_iff])).ne')
    (sq_pos_iff.mpr (finPhiHat_zero_coord_pos hBD n₁).ne').ne'
    (sq_pos_iff.mpr (finPhiHat_zero_coord_pos hBD 0).ne').ne'
/-- Non-convergence of `Ψᵈ(0, 0; ℓ)` and `|Ψᵈ(0, 0; ℓ)|²` on `Fin (N + 1)` (`1 ≤ N`). -/
theorem finDiscreteQuantumAmplitude_not_tendsto {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hbd : IsFinDiscreteBirthDeathRates b d) (hN : 1 ≤ N) :
    (¬ ∃ L : ℂ, Tendsto (fun ℓ : ℕ ↦ finDiscreteQuantumAmplitude b d ℓ 0 0) atTop (𝓝 L)) ∧
      (¬ ∃ L : ℝ, Tendsto (fun ℓ : ℕ ↦ ‖finDiscreteQuantumAmplitude b d ℓ 0 0‖ ^ 2)
        atTop (𝓝 L)) := by
  let hBD := hbd.toIsFinBirthDeathRates; let n₁ : Fin (N + 1) := ⟨1, by omega⟩
  have hcos : Real.cos ((finEigenvalue b d hBD n₁ - finEigenvalue b d hBD 0) * 1) < 1 := by
    rw [finEigenvalue_zero hBD, sub_zero, mul_one]
    simpa [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (le_trans (finDiscreteHamiltonian_eigenvalue_bounds hbd n₁).2.le Real.two_le_pi)
      (finEigenvalue_pos hBD (by simp [n₁, Fin.ext_iff]))
  exact spectral_discrete_not_tendsto (fun n ↦ finPhiHat b d hBD n 0 ^ 2)
    (finEigenvalue b d hBD) (fun _ ↦ sq_nonneg _) (fin_sq_hasSum hBD)
    (fun t ↦ finQuantumAmplitude b d t 0 0) (fin_amp_hasSum hBD) hcos
    (sq_pos_iff.mpr (finPhiHat_zero_coord_pos hBD n₁).ne').ne'
    (sq_pos_iff.mpr (finPhiHat_zero_coord_pos hBD 0).ne').ne'
    (fun k ↦ finDiscreteQuantumAmplitude b d k 0 0) fun k ↦ by
      rw [finDiscreteQuantumAmplitude_apply, finDiscreteUnitary_pow_eq_propagator,
        finQuantumAmplitude_apply]
/-- Non-convergence of `Ψ(0, 0; t)` and `|Ψ(0, 0; t)|²` as `t → ∞` on `ℕ`. -/
theorem natQuantumAmplitude_not_tendsto (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (E : ℕ → ℝ) (hSpec : ∃ n₀ n₁ : ℕ, E n₀ ≠ E n₁ ∧ phiHat n₀ 0 ≠ 0 ∧ phiHat n₁ 0 ≠ 0) :
    (¬ ∃ L : ℂ, Tendsto (fun t : ℝ ↦ natQuantumAmplitude phiHat E t 0 0) atTop (𝓝 L)) ∧
      (¬ ∃ L : ℝ, Tendsto (fun t : ℝ ↦ ‖natQuantumAmplitude phiHat E t 0 0‖ ^ 2) atTop (𝓝 L)) :=
  let ⟨_, _, hE_ne, h0, h1⟩ := hSpec
  spectral_continuous_not_tendsto (fun n ↦ phiHat n 0 ^ 2) E (fun _ ↦ sq_nonneg _)
    (nat_sq_hasSum phiHat) (fun t ↦ natQuantumAmplitude phiHat E t 0 0)
    (fun t ↦ (natQuantumAmplitude_hasSum phiHat E t 0 0).congr_fun fun _ ↦ by push_cast; ring)
    hE_ne (pow_ne_zero 2 h0) (pow_ne_zero 2 h1)
/-- Non-convergence of `Ψ(0, 0; t)` and `|Ψ(0, 0; t)|²` on `ℕ` for summable birth-death rates. -/
theorem natQuantumAmplitude_not_tendsto_of_bd {B D : ℕ → ℝ}
    (hBD : IsSummableNatBirthDeathRates B D)
    {phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)}
    (hphi0 : ∀ x : ℕ, phiHat 0 x = natNormConst0 B D * natPhi0 B D x)
    {E : ℕ → ℝ} (hE0 : E 0 = 0) (hE_pos : ∀ n : ℕ, n ≠ 0 → 0 < E n) :
    (¬ ∃ L : ℂ, Tendsto (fun t : ℝ ↦ natQuantumAmplitude phiHat E t 0 0) atTop (𝓝 L)) ∧
      (¬ ∃ L : ℝ,
        Tendsto (fun t : ℝ ↦ ‖natQuantumAmplitude phiHat E t 0 0‖ ^ 2) atTop (𝓝 L)) := by
  have hd0 := natNormConst0_pos hBD; have hsum := natStationaryDist_hasSum hBD
  have h1p : 0 < natStationaryDist B D 1 := natStationaryDist_apply B D 1 ▸ mul_pos
    (sq_pos_of_pos hd0)
    (sq_pos_of_pos (natPhi0_pos ((isSummableNatBirthDeathRates_iff B D).mp hBD).1 1))
  have hs := hsum.summable.sum_le_tsum ({0, 1} : Finset ℕ) fun x _ ↦ by
    rw [natStationaryDist_apply]; positivity
  rw [sum_pair (by decide : (0 : ℕ) ≠ 1), hsum.tsum_eq, natStationaryDist_apply,
    natPhi0_zero, one_pow, mul_one] at hs
  have hn1 : ∃ n₁ : ℕ, n₁ ≠ 0 ∧ phiHat n₁ 0 ≠ 0 := by
    by_contra! hall
    have h1 : (∑' n, phiHat n 0 ^ 2) = 1 := by
      simpa [sq] using (natHilbertBasis_complete phiHat 0 0).2
    rw [tsum_eq_single 0 fun n hn ↦ by simp [hall n hn], hphi0 0, natPhi0_zero, mul_one] at h1
    linarith
  rcases hn1 with ⟨n₁, hn₁_ne, hn₁_ne0⟩
  exact natQuantumAmplitude_not_tendsto phiHat E ⟨0, n₁, by linarith [hE0, hE_pos n₁ hn₁_ne],
    by rw [hphi0 0, natPhi0_zero, mul_one]; exact hd0.ne', hn₁_ne0⟩
private lemma diff_not_mem_range_two_pi_of_bounds {a b : ℝ} (ha : 0 ≤ a ∧ a < 2)
    (hb : 0 ≤ b ∧ b < 2) (hne : a ≠ b) :
    (a - b : ℝ) ∉ Set.range (fun k : ℤ ↦ (k : ℝ) * (2 * Real.pi)) := by
  rintro ⟨k, hk⟩; have hpi : 2 < 2 * Real.pi := by linarith [Real.two_le_pi]
  rcases lt_trichotomy k 0 with h | rfl | h
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
    nlinarith
  · simp at hk; exact hne (sub_eq_zero.mp hk.symm)
  · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
    nlinarith
/-- Non-convergence of `Ψᵈ(0, 0; ℓ)` and `|Ψᵈ(0, 0; ℓ)|²` as `ℓ → ∞` on `ℕ`. -/
theorem natDiscreteQuantumAmplitude_not_tendsto
    (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (Ed : ℕ → ℝ)
    (hSpec : ∃ n₀ n₁ : ℕ,
      (Ed n₀ - Ed n₁ : ℝ) ∉ Set.range (fun k : ℤ ↦ (k : ℝ) * (2 * Real.pi)) ∧
        phiHat n₀ 0 ≠ 0 ∧ phiHat n₁ 0 ≠ 0) :
    (¬ ∃ L : ℂ, Tendsto (fun ℓ : ℕ ↦ natDiscreteQuantumAmplitude phiHat Ed ℓ 0 0) atTop (𝓝 L)) ∧
      (¬ ∃ L : ℝ,
        Tendsto (fun ℓ : ℕ ↦ ‖natDiscreteQuantumAmplitude phiHat Ed ℓ 0 0‖ ^ 2) atTop (𝓝 L)) := by
  rcases hSpec with ⟨n₀, n₁, hmod, h0, h1⟩
  have hcos : Real.cos ((Ed n₀ - Ed n₁) * 1) < 1 := by
    rw [mul_one]
    exact lt_of_le_of_ne (Real.cos_le_one _) fun heq ↦ hmod ((Real.cos_eq_one_iff _).mp heq)
  exact spectral_discrete_not_tendsto (fun n ↦ phiHat n 0 ^ 2) Ed (fun _ ↦ sq_nonneg _)
    (nat_sq_hasSum phiHat) (fun t ↦ natQuantumAmplitude phiHat Ed t 0 0)
    (fun t ↦ (natQuantumAmplitude_hasSum phiHat Ed t 0 0).congr_fun fun _ ↦ by push_cast; ring)
    hcos (pow_ne_zero 2 h0) (pow_ne_zero 2 h1)
    (fun k ↦ natDiscreteQuantumAmplitude phiHat Ed k 0 0) fun k ↦ by
      simp only [natDiscreteQuantumAmplitude_eq_spectral, natQuantumAmplitude_eq_spectral,
        ofReal_natCast]
/-- Non-convergence of `Ψᵈ(0, 0; ℓ)` and `|Ψᵈ(0, 0; ℓ)|²` on `ℕ` under `0 ≤ Eᵈ(n) < 2`. -/
theorem natDiscreteQuantumAmplitude_not_tendsto_of_bounds
    (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (Ed : ℕ → ℝ)
    (hEd_bounds : ∀ n : ℕ, 0 ≤ Ed n ∧ Ed n < 2)
    (hSpec : ∃ n₀ n₁ : ℕ, Ed n₀ ≠ Ed n₁ ∧ phiHat n₀ 0 ≠ 0 ∧ phiHat n₁ 0 ≠ 0) :
    (¬ ∃ L : ℂ, Tendsto (fun ℓ : ℕ ↦ natDiscreteQuantumAmplitude phiHat Ed ℓ 0 0) atTop (𝓝 L)) ∧
      (¬ ∃ L : ℝ,
        Tendsto (fun ℓ : ℕ ↦ ‖natDiscreteQuantumAmplitude phiHat Ed ℓ 0 0‖ ^ 2) atTop (𝓝 L)) :=
  let ⟨n₀, n₁, hne, h0, h1⟩ := hSpec
  natDiscreteQuantumAmplitude_not_tendsto phiHat Ed
    ⟨n₀, n₁, diff_not_mem_range_two_pi_of_bounds (hEd_bounds n₀) (hEd_bounds n₁) hne, h0, h1⟩

/-! ### Section 3: Long-Time Cesàro Averages -/
private lemma tendsto_inv_mul_integral_cos_mul {ω : ℝ} (hω : ω ≠ 0) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, Real.cos (ω * t)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (eventually_gt_atTop (0 : ℝ) |>.mono fun T hT ↦ ?_)
    (by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (|ω|)⁻¹)
  rw [intervalIntegral.integral_comp_mul_left Real.cos hω, mul_zero, integral_cos, Real.sin_zero,
    sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hT),
    abs_inv, mul_comm T⁻¹]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)) (by positivity)
private lemma abs_sum_cos_mul_le {θ : ℝ}
    (hθ : θ ∉ Set.range (fun k : ℤ ↦ (k : ℝ) * (2 * Real.pi))) (T : ℕ) :
    |∑ ℓ ∈ range (T + 1), Real.cos (θ * (ℓ : ℝ))| ≤ 2 / ‖Complex.exp (I * (θ : ℂ)) - 1‖ := by
  let z := Complex.exp (I * (θ : ℂ))
  have hz_ne : z ≠ 1 := fun h1 ↦ by
    rcases Complex.exp_eq_one_iff.mp h1 with ⟨k, hk⟩
    have him := congr_arg im hk; norm_num [mul_im] at him; exact hθ ⟨k, by linarith⟩
  have hcos (ℓ : ℕ) : Real.cos (θ * (ℓ : ℝ)) = (z ^ ℓ).re := by
    rw [show z ^ ℓ = Complex.exp (((θ * (ℓ : ℝ) : ℝ) : ℂ) * I) by
      dsimp [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring, exp_ofReal_mul_I_re]
  simp_rw [hcos]; rw [← re_sum, geom_sum_eq hz_ne]
  have hzn : ‖z‖ = 1 := by dsimp [z]; rw [mul_comm, norm_exp_ofReal_mul_I]
  exact (abs_re_le_norm _).trans (by
    rw [norm_div]; gcongr
    exact (norm_sub_le (z ^ (T + 1)) 1).trans_eq (by
      rw [norm_pow, hzn, one_pow, norm_one]; norm_num))
private lemma tendsto_inv_nat_sum_cos_mul {θ : ℝ}
    (hθ : θ ∉ Set.range (fun k : ℤ ↦ (k : ℝ) * (2 * Real.pi))) :
    Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ ℓ ∈ range (T + 1), Real.cos (θ * (ℓ : ℝ)))
      atTop (𝓝 0) := by
  refine squeeze_zero_norm' (eventually_atTop.mpr ⟨0, fun T _ ↦ ?_⟩) (by
    simpa using Tendsto.const_mul (2 / ‖Complex.exp (I * (θ : ℂ)) - 1‖)
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T)), mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_sum_cos_mul_le hθ T) (inv_nonneg.mpr (Nat.cast_nonneg T))
private lemma tendsto_tsum_mul_coeff_zero {α : Type*} [Preorder α] {P : Type*} {coeff : P → ℝ}
    (hcoeff : Summable fun p ↦ |coeff p|) {K : P → α → ℝ} (hK0 : ∀ p, Tendsto (K p) atTop (𝓝 0))
    (hK_bd : ∀ᶠ T in atTop, ∀ p, |K p T| ≤ 2) :
    Tendsto (fun T ↦ ∑' p : P, K p T * coeff p) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (hcoeff.mul_left 2)
    (fun p ↦ by simpa using (hK0 p).mul_const (coeff p)) (hK_bd.mono fun T hT p ↦ by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hT p) (abs_nonneg _))
  rwa [hasSum_zero.tsum_eq] at h
private lemma continuous_timeAverage_cos_tsum {P : Type*} [Countable P] (F : ℝ → ℝ) (Dsum : ℝ)
    (ω coeff : P → ℝ) (hω : ∀ p, ω p ≠ 0) (hcoeff : Summable fun p ↦ |coeff p|)
    (hF : ∀ t : ℝ, F t = Dsum + 2 * ∑' p : P, Real.cos (ω p * t) * coeff p) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, F t) atTop (𝓝 Dsum) := by
  have hle (p : P) (t : ℝ) : ‖Real.cos (ω p * t) * coeff p‖ ≤ |coeff p| := by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  have heq : ∀ᶠ T in atTop, T⁻¹ * ∫ t in (0 : ℝ)..T, F t =
      Dsum + 2 * ∑' p : P, (T⁻¹ * ∫ t in (0 : ℝ)..T, Real.cos (ω p * t)) * coeff p := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    simp_rw [hF]; let f : P → ℝ → ℝ := fun p t ↦ Real.cos (ω p * t) * coeff p
    have hfc (p : P) : Continuous (f p) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul continuous_const
    have hF_sum : Summable fun p : P ↦ ∫ t in Set.Ioc 0 T, ‖f p t‖ :=
      (hcoeff.mul_left T).of_nonneg_of_le
        (fun _ ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _) fun p ↦
          (setIntegral_mono_on (hfc p).integrableOn_Ioc.norm continuous_const.integrableOn_Ioc
            measurableSet_Ioc fun t _ ↦ hle p t).trans_eq
            (by rw [setIntegral_const, Real.volume_real_Ioc_of_le hT.le, sub_zero, smul_eq_mul])
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 T)
        (((continuous_tsum hfc hcoeff hle).const_mul 2).intervalIntegrable 0 T),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hT.le, ← integral_tsum_of_summable_integral_norm
        (fun p ↦ (hfc p).integrableOn_Ioc) hF_sum]
    simp_rw [show ∀ p : P, (∫ t in Set.Ioc 0 T, f p t) =
      (∫ t in (0 : ℝ)..T, Real.cos (ω p * t)) * coeff p from fun p ↦ by
        rw [← intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_mul_const],
      mul_add, ← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul]
    rw [mul_comm T⁻¹ 2, mul_assoc, ← tsum_mul_left]
    exact congr_arg (Dsum + 2 * ·) (tsum_congr fun p ↦ by ring)
  have hdom := tendsto_tsum_mul_coeff_zero hcoeff
    (K := fun p (T : ℝ) ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, Real.cos (ω p * t))
    (fun p ↦ tendsto_inv_mul_integral_cos_mul (hω p))
    (eventually_gt_atTop (0 : ℝ) |>.mono fun T hT p ↦ by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T) (C := 1)
        (f := fun t ↦ Real.cos (ω p * t))
        fun t _ ↦ (Real.norm_eq_abs _).trans_le (Real.abs_cos_le_one _)
      rw [Real.norm_eq_abs, one_mul, sub_zero, abs_of_pos hT] at h1
      rw [abs_mul, abs_of_pos (inv_pos.mpr hT), inv_mul_le_iff₀ hT]; linarith)
  exact Tendsto.congr' (heq.mono fun _ h ↦ h.symm)
    (by simpa using tendsto_const_nhds.add (hdom.const_mul 2))
private lemma discrete_timeAverage_cos_tsum {P : Type*} (F : ℕ → ℝ) (Dsum : ℝ)
    (θ coeff : P → ℝ) (hθ : ∀ p, θ p ∉ Set.range (fun k : ℤ ↦ (k : ℝ) * (2 * Real.pi)))
    (hcoeff : Summable fun p ↦ |coeff p|)
    (hF : ∀ ℓ : ℕ, F ℓ = Dsum + 2 * ∑' p : P, Real.cos (θ p * (ℓ : ℝ)) * coeff p) :
    Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ ℓ ∈ range (T + 1), F ℓ) atTop (𝓝 Dsum) := by
  have heq (T : ℕ) : (T : ℝ)⁻¹ * ∑ ℓ ∈ range (T + 1), F ℓ =
      ((T : ℝ)⁻¹ * ((T + 1 : ℕ) : ℝ)) * Dsum + 2 * ∑' p : P,
        ((T : ℝ)⁻¹ * ∑ ℓ ∈ range (T + 1), Real.cos (θ p * (ℓ : ℝ))) * coeff p := by
    simp_rw [hF, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
    have hts (ℓ : ℕ) : Summable fun p : P ↦ Real.cos (θ p * (ℓ : ℝ)) * coeff p :=
      hcoeff.of_norm_bounded fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
    rw [← Summable.tsum_finsetSum (fun ℓ _ ↦ hts ℓ), mul_add]
    refine congr_arg₂ (· + ·) (by ring) ?_
    rw [← mul_assoc, mul_comm (T : ℝ)⁻¹ 2, mul_assoc, ← tsum_mul_left]
    exact congr_arg (2 * ·) (tsum_congr fun p ↦ by rw [← sum_mul]; ring)
  have ht1 : Tendsto (fun T : ℕ ↦ ((1 : ℝ) + (T : ℝ)⁻¹) * Dsum) atTop (𝓝 Dsum) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ)).add
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop)).mul_const Dsum
  have h1 : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ((T + 1 : ℕ) : ℝ) * Dsum) atTop (𝓝 Dsum) :=
    ht1.congr' (eventually_ge_atTop 1 |>.mono fun T hT ↦ by
      have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hT0])
  have h2 := tendsto_tsum_mul_coeff_zero hcoeff
    (K := fun p (T : ℕ) ↦ (T : ℝ)⁻¹ * ∑ ℓ ∈ range (T + 1), Real.cos (θ p * (ℓ : ℝ)))
    (fun p ↦ tendsto_inv_nat_sum_cos_mul (hθ p))
    (eventually_ge_atTop (1 : ℕ) |>.mono fun T hT p ↦ by
      have hTp : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsum : |∑ ℓ ∈ range (T + 1), Real.cos (θ p * (ℓ : ℝ))| ≤ (T + 1 : ℝ) :=
        (abs_sum_le_sum_abs _ _).trans
          ((sum_le_sum fun _ _ ↦ Real.abs_cos_le_one _).trans (by simp))
      rw [abs_mul, abs_of_pos (inv_pos.mpr hTp), inv_mul_le_iff₀ hTp]
      exact hsum.trans (by linarith [show (1 : ℝ) ≤ T by exact_mod_cast hT]))
  simp_rw [heq]; simpa using h1.add (h2.const_mul 2)
/-- Continuous-time long-time Cesàro average of `|Ψ(x, y; t)|²` on `Fin (N + 1)`. -/
theorem finQuantumAmplitude_timeAverage_tendsto {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (x y : Fin (N + 1)) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, ‖finQuantumAmplitude B D t x y‖ ^ 2)
      atTop (𝓝 (∑ n : Fin (N + 1), finPhiHat B D hBD n x ^ 2 * finPhiHat B D hBD n y ^ 2)) :=
  continuous_timeAverage_cos_tsum _ _
    (fun p : {p : Fin (N + 1) × Fin (N + 1) // p.2 < p.1} ↦
      finEigenvalue B D hBD p.1.1 - finEigenvalue B D hBD p.1.2)
    (fun p ↦ finPhiHat B D hBD p.1.1 x * finPhiHat B D hBD p.1.2 x *
      finPhiHat B D hBD p.1.1 y * finPhiHat B D hBD p.1.2 y)
    (fun p ↦ sub_ne_zero.mpr (finEigenvalue_strictMono hBD p.2).ne') Summable.of_finite
    fun t ↦ by rw [finQuantumAmplitude_norm_sq_eq hBD t x y, fin_Ioi_sum_eq_tsum]
/-- Discrete-time long-time Cesàro average of `|Ψᵈ(x, y; ℓ)|²` on `Fin (N + 1)`. -/
theorem finDiscreteQuantumAmplitude_timeAverage_tendsto {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hbd : IsFinDiscreteBirthDeathRates b d) (x y : Fin (N + 1)) :
    Tendsto (fun T : ℕ ↦
      (T : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range (T + 1), ‖finDiscreteQuantumAmplitude b d ℓ x y‖ ^ 2)
      atTop (𝓝 (∑ n : Fin (N + 1), finPhiHat b d hbd.toIsFinBirthDeathRates n x ^ 2 *
        finPhiHat b d hbd.toIsFinBirthDeathRates n y ^ 2)) :=
  let hBD := hbd.toIsFinBirthDeathRates
  discrete_timeAverage_cos_tsum _ _
    (fun p : {p : Fin (N + 1) × Fin (N + 1) // p.2 < p.1} ↦
      finEigenvalue b d hBD p.1.1 - finEigenvalue b d hBD p.1.2)
    (fun p ↦ finPhiHat b d hBD p.1.1 x * finPhiHat b d hBD p.1.2 x *
      finPhiHat b d hBD p.1.1 y * finPhiHat b d hBD p.1.2 y)
    (fun p ↦ diff_not_mem_range_two_pi_of_bounds (finDiscreteHamiltonian_eigenvalue_bounds hbd
      p.1.1) (finDiscreteHamiltonian_eigenvalue_bounds hbd p.1.2)
      (finEigenvalue_strictMono hBD p.2).ne')
    Summable.of_finite fun ℓ ↦ by
      rw [finDiscreteQuantumAmplitude_norm_sq_eq hBD ℓ x y, fin_Ioi_sum_eq_tsum]
/-- Continuous-time long-time Cesàro average of `|Ψ(x, y; t)|²` on `ℕ`. -/
theorem natQuantumAmplitude_timeAverage_tendsto
    (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) {E : ℕ → ℝ}
    (hE_inj : Function.Injective E) (x y : ℕ) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, ‖natQuantumAmplitude phiHat E t x y‖ ^ 2)
      atTop (𝓝 (∑' n : ℕ, phiHat n x ^ 2 * phiHat n y ^ 2)) :=
  continuous_timeAverage_cos_tsum _ _ (fun p : {p : ℕ × ℕ // p.2 < p.1} ↦ E p.1.1 - E p.1.2)
    (fun p ↦ phiHat p.1.1 x * phiHat p.1.2 x * phiHat p.1.1 y * phiHat p.1.2 y)
    (fun p ↦ sub_ne_zero.mpr (hE_inj.ne (ne_of_gt p.2))) (nat_offDiag_abs_summable phiHat x y)
    fun t ↦ natQuantumAmplitude_norm_sq_eq phiHat E t x y
/-- Discrete-time long-time Cesàro average of `|Ψᵈ(x, y; ℓ)|²` on `ℕ`. -/
theorem natDiscreteQuantumAmplitude_timeAverage_tendsto
    (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) {Ed : ℕ → ℝ}
    (hEd_mod : ∀ ⦃n m : ℕ⦄, n ≠ m →
      (Ed n - Ed m : ℝ) ∉ Set.range (fun k : ℤ ↦ (k : ℝ) * (2 * Real.pi))) (x y : ℕ) :
    Tendsto (fun T : ℕ ↦
      (T : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range (T + 1), ‖natDiscreteQuantumAmplitude phiHat Ed ℓ x y‖ ^ 2)
      atTop (𝓝 (∑' n : ℕ, phiHat n x ^ 2 * phiHat n y ^ 2)) :=
  discrete_timeAverage_cos_tsum _ _ (fun p : {p : ℕ × ℕ // p.2 < p.1} ↦ Ed p.1.1 - Ed p.1.2)
    (fun p ↦ phiHat p.1.1 x * phiHat p.1.2 x * phiHat p.1.1 y * phiHat p.1.2 y)
    (fun p ↦ hEd_mod (ne_of_gt p.2)) (nat_offDiag_abs_summable phiHat x y)
    fun ℓ ↦ natDiscreteQuantumAmplitude_norm_sq_eq phiHat Ed ℓ x y
/-- Discrete-time long-time Cesàro average on `ℕ` under `StrictMono Ed` and `0 ≤ Ed n < 2`. -/
theorem natDiscreteQuantumAmplitude_timeAverage_tendsto_of_bounds
    (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) {Ed : ℕ → ℝ}
    (hEd_mono : StrictMono Ed) (hEd_bounds : ∀ n : ℕ, 0 ≤ Ed n ∧ Ed n < 2) (x y : ℕ) :
    Tendsto (fun T : ℕ ↦
      (T : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range (T + 1), ‖natDiscreteQuantumAmplitude phiHat Ed ℓ x y‖ ^ 2)
      atTop (𝓝 (∑' n : ℕ, phiHat n x ^ 2 * phiHat n y ^ 2)) :=
  natDiscreteQuantumAmplitude_timeAverage_tendsto phiHat
    (fun _ _ hnm ↦ diff_not_mem_range_two_pi_of_bounds (hEd_bounds _) (hEd_bounds _)
      (hEd_mono.injective.ne hnm)) x y
/-- Symmetry in `x` and `y` of the finite long-time Cesàro average. -/
theorem fin_timeAverage_symm {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (x y : Fin (N + 1)) :
    (∑ n : Fin (N + 1), finPhiHat B D hBD n x ^ 2 * finPhiHat B D hBD n y ^ 2) =
      ∑ n : Fin (N + 1), finPhiHat B D hBD n y ^ 2 * finPhiHat B D hBD n x ^ 2 :=
  sum_congr rfl fun _ _ ↦ mul_comm _ _
/-- Symmetry in `x` and `y` of the semi-infinite long-time Cesàro average. -/
theorem nat_timeAverage_symm (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (x y : ℕ) :
    (∑' n : ℕ, phiHat n x ^ 2 * phiHat n y ^ 2) =
      ∑' n : ℕ, phiHat n y ^ 2 * phiHat n x ^ 2 := tsum_congr fun _ ↦ mul_comm _ _

/-! ### Section 4: Damped Excited States and Erratum 2 -/
/-- Damped spectrum `ℰ'(0) = 0` and `ℰ'(n) = E(n) - i ε` for `n ≠ 0`. -/
def dampedSpectrum {V : Type*} [Zero V] [DecidableEq V] (E : V → ℝ) (ε : ℝ) (n : V) : ℂ :=
  if n = 0 then (0 : ℂ) else (E n : ℂ) - I * (ε : ℂ)
theorem dampedSpectrum_def {V : Type*} [Zero V] [DecidableEq V] (E : V → ℝ) (ε : ℝ) :
    dampedSpectrum E ε = fun n ↦ if n = 0 then (0 : ℂ) else (E n : ℂ) - I * (ε : ℂ) := by
  rfl
@[simp] theorem dampedSpectrum_zero {V : Type*} [Zero V] [DecidableEq V] (E : V → ℝ) (ε : ℝ) :
    dampedSpectrum E ε 0 = 0 := by simp [dampedSpectrum]
@[simp] theorem dampedSpectrum_of_ne {V : Type*} [Zero V] [DecidableEq V] (E : V → ℝ) (ε : ℝ)
    {n : V} (hn : n ≠ 0) : dampedSpectrum E ε n = (E n : ℂ) - I * (ε : ℂ) := by
  simp [dampedSpectrum, hn]
/-- Finite damped quantum state evolution with excited-state decay rate `ε`. -/
def finDampedQuantumState {N : ℕ} {B D : Fin (N + 1) → ℝ} (hBD : IsFinBirthDeathRates B D)
    (ε : ℝ) (φ : Fin (N + 1) → ℂ) (t : ℝ) : Fin (N + 1) → ℂ := fun x ↦ ∑ n : Fin (N + 1),
  Complex.exp (-I * dampedSpectrum (finEigenvalue B D hBD) ε n * (t : ℂ)) *
    (finPhiHat B D hBD n x : ℂ) * ∑ z : Fin (N + 1), (finPhiHat B D hBD n z : ℂ) * φ z
theorem finDampedQuantumState_def {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (ε : ℝ) (φ : Fin (N + 1) → ℂ) :
    finDampedQuantumState hBD ε φ = fun (t : ℝ) x ↦ ∑ n : Fin (N + 1),
      Complex.exp (-I * dampedSpectrum (finEigenvalue B D hBD) ε n * (t : ℂ)) *
        (finPhiHat B D hBD n x : ℂ) *
        ∑ z : Fin (N + 1), (finPhiHat B D hBD n z : ℂ) * φ z := by
  rfl
@[simp] theorem finDampedQuantumState_apply {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (ε : ℝ) (φ : Fin (N + 1) → ℂ) (t : ℝ) (x : Fin (N + 1)) :
    finDampedQuantumState hBD ε φ t x = ∑ n : Fin (N + 1),
      Complex.exp (-I * dampedSpectrum (finEigenvalue B D hBD) ε n * (t : ℂ)) *
        (finPhiHat B D hBD n x : ℂ) *
        ∑ z : Fin (N + 1), (finPhiHat B D hBD n z : ℂ) * φ z := by
  rfl
/-- Finite damped quantum transition amplitude `Ψ_ε(x, y; t)` on `Fin (N + 1)`. -/
def finDampedQuantumAmplitude {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (ε t : ℝ) (x y : Fin (N + 1)) : ℂ := ∑ n : Fin (N + 1),
  Complex.exp (-I * dampedSpectrum (finEigenvalue B D hBD) ε n * (t : ℂ)) *
    (finPhiHat B D hBD n x : ℂ) * (finPhiHat B D hBD n y : ℂ)
theorem finDampedQuantumAmplitude_def {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (ε : ℝ) :
    finDampedQuantumAmplitude hBD ε = fun (t : ℝ) x y ↦ ∑ n : Fin (N + 1),
      Complex.exp (-I * dampedSpectrum (finEigenvalue B D hBD) ε n * (t : ℂ)) *
        (finPhiHat B D hBD n x : ℂ) * (finPhiHat B D hBD n y : ℂ) := by
  rfl
@[simp] theorem finDampedQuantumAmplitude_apply {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (ε t : ℝ) (x y : Fin (N + 1)) :
    finDampedQuantumAmplitude hBD ε t x y = ∑ n : Fin (N + 1),
      Complex.exp (-I * dampedSpectrum (finEigenvalue B D hBD) ε n * (t : ℂ)) *
        (finPhiHat B D hBD n x : ℂ) * (finPhiHat B D hBD n y : ℂ) := by
  rfl
/-- At `ε = 0`, `finDampedQuantumState` reduces to `finQuantumState`. -/
theorem finDampedQuantumState_zero_eps {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (φ : Fin (N + 1) → ℂ) (t : ℝ) :
    finDampedQuantumState hBD 0 φ t = finQuantumState B D φ t := by
  ext x; rw [finDampedQuantumState_apply, finQuantumState_eq_spectral hBD]
  exact sum_congr rfl fun n _ ↦ by by_cases hn : n = 0 <;> simp [hn, finEigenvalue_zero hBD]
/-- At `ε = 0`, `finDampedQuantumAmplitude` reduces to `finQuantumAmplitude`. -/
theorem finDampedQuantumAmplitude_zero_eps {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (t : ℝ) (x y : Fin (N + 1)) :
    finDampedQuantumAmplitude hBD 0 t x y = finQuantumAmplitude B D t x y := by
  rw [finDampedQuantumAmplitude_apply, finQuantumAmplitude_eq_spectral hBD]
  exact sum_congr rfl fun n _ ↦ by by_cases hn : n = 0 <;> simp [hn, finEigenvalue_zero hBD]
private lemma norm_exp_dampedSpectrum_of_ne {V : Type*} [Zero V] [DecidableEq V]
    {E : V → ℝ} {ε t : ℝ} {n : V} (hn : n ≠ 0) :
    ‖Complex.exp (-I * dampedSpectrum E ε n * (t : ℂ))‖ = Real.exp (-ε * t) := by
  rw [dampedSpectrum_of_ne E ε hn, norm_exp]; simp [mul_re, mul_im]
private lemma norm_exp_dampedSpectrum_le (E : ℕ → ℝ) (ε t : ℝ) (n : ℕ) :
    ‖Complex.exp (-I * dampedSpectrum E ε n * (t : ℂ))‖ ≤ max 1 (Real.exp (-ε * t)) := by
  by_cases hn : n = 0
  · subst hn; simp
  · exact (norm_exp_dampedSpectrum_of_ne hn).le.trans (le_max_right _ _)
private def diagDampedCLM (E : ℕ → ℝ) (ε t : ℝ) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  let M := max 1 (Real.exp (-ε * t)); have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hr (c : ℕ → ℂ) (n : ℕ) : ‖Complex.exp (-I * dampedSpectrum E ε n * (t : ℂ)) *
      c n‖ ^ (2 : ℝ≥0∞).toReal ≤ M ^ 2 * ‖c n‖ ^ (2 : ℝ≥0∞).toReal := by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (norm_exp_dampedSpectrum_le E ε t n) 2) (sq_nonneg _)
  let mem (c : lp (fun _ : ℕ ↦ ℂ) 2) :
      Memℓp (fun n ↦ Complex.exp (-I * dampedSpectrum E ε n * (t : ℂ)) * c n) 2 :=
    (memℓp_gen_iff hpos).mpr ((((memℓp_gen_iff hpos).mp (lp.memℓp c)).mul_left
      (M ^ 2)).of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (hr c))
  LinearMap.mkContinuous
    { toFun := fun c ↦ ⟨_, mem c⟩, map_add' := fun _ _ ↦ lp.ext (funext fun _ ↦ mul_add ..)
      map_smul' := fun _ _ ↦ lp.ext (funext fun _ ↦ by simp; ring) } M fun c ↦
    (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (norm_nonneg c))).mp (by
      let pc : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨_, mem c⟩; change ‖pc‖ ^ 2 ≤ (M * ‖c‖) ^ 2
      rw [mul_pow, ← Real.rpow_two ‖pc‖, ← Real.rpow_two ‖c‖,
        show (2 : ℝ) = (2 : ℝ≥0∞).toReal by simp, lp.norm_rpow_eq_tsum hpos,
        lp.norm_rpow_eq_tsum hpos, ← tsum_mul_left]
      exact ((lp.memℓp pc).summable hpos).tsum_le_tsum (hr c)
        (((lp.memℓp c).summable hpos).mul_left _))
/-- Bounded damped spectral evolution operator on `ℓ²(ℕ, ℂ)`. -/
def natDampedQuantumOp (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (E : ℕ → ℝ) (ε t : ℝ) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  ((complexifyHilbertBasis phiHat).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((diagDampedCLM E ε t).comp
      ((complexifyHilbertBasis phiHat).repr.toContinuousLinearEquiv.toContinuousLinearMap))
theorem natDampedQuantumOp_repr (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (E : ℕ → ℝ) (ε t : ℝ) (ψ : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    (complexifyHilbertBasis phiHat).repr (natDampedQuantumOp phiHat E ε t ψ) n =
      Complex.exp (-I * dampedSpectrum E ε n * (t : ℂ)) * ⟪eigenKet phiHat n, ψ⟫_ℂ := by
  change (complexifyHilbertBasis phiHat).repr ((complexifyHilbertBasis phiHat).repr.symm
    (diagDampedCLM E ε t ((complexifyHilbertBasis phiHat).repr ψ))) n = _
  rw [(complexifyHilbertBasis phiHat).repr.apply_symm_apply]
  change Complex.exp (-I * dampedSpectrum E ε n * (t : ℂ)) *
    (complexifyHilbertBasis phiHat).repr ψ n = _
  rw [HilbertBasis.repr_apply_apply, complexifyHilbertBasis_apply]
/-- Semi-infinite damped quantum state `|ψ_ε(t)⟩` in `ℓ²(ℕ, ℂ)`. -/
def natDampedQuantumState (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (E : ℕ → ℝ) (ε : ℝ) (φ : lp (fun _ : ℕ ↦ ℂ) 2) (t : ℝ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  natDampedQuantumOp phiHat E ε t φ
theorem natDampedQuantumState_def (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (E : ℕ → ℝ) (ε : ℝ) (φ : lp (fun _ : ℕ ↦ ℂ) 2) :
    natDampedQuantumState phiHat E ε φ = fun t ↦ natDampedQuantumOp phiHat E ε t φ := by rfl
/-- Semi-infinite damped quantum transition amplitude `Ψ_ε(x, y; t)` on `ℕ`. -/
def natDampedQuantumAmplitude (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (E : ℕ → ℝ) (ε t : ℝ) (x y : ℕ) : ℂ :=
  ⟪vertexKet x, natDampedQuantumState phiHat E ε (vertexKet y) t⟫_ℂ
theorem natDampedQuantumAmplitude_def (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (E : ℕ → ℝ) (ε : ℝ) : natDampedQuantumAmplitude phiHat E ε = fun t x y ↦
      ⟪vertexKet x, natDampedQuantumState phiHat E ε (vertexKet y) t⟫_ℂ := by rfl
@[simp] theorem natDampedQuantumAmplitude_apply
    (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (E : ℕ → ℝ) (ε t : ℝ) (x y : ℕ) :
    natDampedQuantumAmplitude phiHat E ε t x y =
      ⟪vertexKet x, natDampedQuantumState phiHat E ε (vertexKet y) t⟫_ℂ := by rfl
private lemma natDampedQuantumState_hasSum_eigenKet
    (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (E : ℕ → ℝ) (ε : ℝ) (φ : lp (fun _ : ℕ ↦ ℂ) 2) (t : ℝ) :
    HasSum (fun n : ℕ ↦ (Complex.exp (-I * dampedSpectrum E ε n * (t : ℂ)) *
        ⟪eigenKet phiHat n, φ⟫_ℂ) • eigenKet phiHat n)
      (natDampedQuantumState phiHat E ε φ t) := by
  refine ((complexifyHilbertBasis phiHat).hasSum_repr
    (natDampedQuantumState phiHat E ε φ t)).congr_fun fun n ↦ ?_
  rw [show natDampedQuantumState phiHat E ε φ t = natDampedQuantumOp phiHat E ε t φ by rfl,
    natDampedQuantumOp_repr, complexifyHilbertBasis_apply]
/-- Convergent spectral series for `natDampedQuantumAmplitude`. -/
theorem natDampedQuantumAmplitude_hasSum (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
    (E : ℕ → ℝ) (ε t : ℝ) (x y : ℕ) :
    HasSum (fun n : ℕ ↦ Complex.exp (-I * dampedSpectrum E ε n * (t : ℂ)) *
      (phiHat n x : ℂ) * (phiHat n y : ℂ)) (natDampedQuantumAmplitude phiHat E ε t x y) := by
  have hmap := (innerSL ℂ (vertexKet x)).hasSum
    (natDampedQuantumState_hasSum_eigenKet phiHat E ε (vertexKet y) t)
  rw [innerSL_apply_apply, ← natDampedQuantumAmplitude_apply] at hmap
  exact hmap.congr_fun fun n ↦ by
    simp only [innerSL_apply_apply, inner_smul_right, inner_eigenKet_vertexKet,
      inner_vertexKet_eigenKet]; ring
/-- Spectral `tsum` formula for `natDampedQuantumAmplitude`. -/
theorem natDampedQuantumAmplitude_eq_spectral
    (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (E : ℕ → ℝ) (ε t : ℝ) (x y : ℕ) :
    natDampedQuantumAmplitude phiHat E ε t x y = ∑' n : ℕ,
      Complex.exp (-I * dampedSpectrum E ε n * (t : ℂ)) * (phiHat n x : ℂ) * (phiHat n y : ℂ) :=
  (natDampedQuantumAmplitude_hasSum phiHat E ε t x y).tsum_eq.symm
/-- At `ε = 0` with `E(0) = 0`, `natDampedQuantumAmplitude` reduces to `natQuantumAmplitude`. -/
theorem natDampedQuantumAmplitude_zero_eps
    (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) {E : ℕ → ℝ} (hE0 : E 0 = 0)
    (t : ℝ) (x y : ℕ) :
    natDampedQuantumAmplitude phiHat E 0 t x y = natQuantumAmplitude phiHat E t x y := by
  rw [natDampedQuantumAmplitude_eq_spectral, natQuantumAmplitude_eq_spectral]
  exact tsum_congr fun n ↦ by by_cases hn : n = 0 <;> simp [hn, hE0]
private lemma tendsto_exp_dampedSpectrum {V : Type*} [Zero V] [DecidableEq V]
    (E : V → ℝ) {ε : ℝ} (hε : 0 < ε) (n : V) :
    Tendsto (fun t : ℝ ↦ Complex.exp (-I * dampedSpectrum E ε n * (t : ℂ)))
      atTop (𝓝 (if n = 0 then 1 else 0)) := by
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [hn, ↓reduceIte]; rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_exp_dampedSpectrum_of_ne hn]
    exact Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hε) tendsto_id)
/-- Long-time overlap limit `lim_{t → ∞} ⟨χ | ψ_ε(t)⟩` on `Fin (N + 1)`. -/
theorem finDampedQuantumState_inner_tendsto {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) {ε : ℝ} (hε : 0 < ε) (χ φ : Fin (N + 1) → ℂ) :
    Tendsto (fun t : ℝ ↦ ∑ u : Fin (N + 1), star (χ u) * finDampedQuantumState hBD ε φ t u)
      atTop (𝓝 ((∑ u : Fin (N + 1), star (χ u) * (finPhiHat B D hBD 0 u : ℂ)) *
        (∑ z : Fin (N + 1), (finPhiHat B D hBD 0 z : ℂ) * φ z))) := by
  have heq (t : ℝ) : (∑ u : Fin (N + 1), star (χ u) * finDampedQuantumState hBD ε φ t u) =
      ∑ n : Fin (N + 1), Complex.exp (-I * dampedSpectrum (finEigenvalue B D hBD) ε n * (t : ℂ)) *
        ((∑ u : Fin (N + 1), star (χ u) * (finPhiHat B D hBD n u : ℂ)) *
          (∑ z : Fin (N + 1), (finPhiHat B D hBD n z : ℂ) * φ z)) := by
    simp only [finDampedQuantumState_apply]
    rw [Finset.sum_congr rfl (fun _ _ ↦ mul_sum ..), sum_comm]
    exact sum_congr rfl fun _ _ ↦ by rw [sum_mul, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
  simp_rw [heq]; simpa using tendsto_finsetSum Finset.univ fun n _ ↦
    (tendsto_exp_dampedSpectrum (finEigenvalue B D hBD) hε n).mul_const _
/-- Long-time overlap limit `lim_{t → ∞} ⟨χ | ψ_ε(t)⟩` on `ℓ²(ℕ, ℂ)`. -/
theorem natDampedQuantumState_inner_tendsto
    (phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (E : ℕ → ℝ)
    {ε : ℝ} (hε : 0 < ε) (χ φ : lp (fun _ : ℕ ↦ ℂ) 2) :
    Tendsto (fun t : ℝ ↦ ⟪χ, natDampedQuantumState phiHat E ε φ t⟫_ℂ)
      atTop (𝓝 (⟪χ, eigenKet phiHat 0⟫_ℂ * ⟪eigenKet phiHat 0, φ⟫_ℂ)) := by
  have heq (t : ℝ) : ⟪χ, natDampedQuantumState phiHat E ε φ t⟫_ℂ =
      ∑' n : ℕ, Complex.exp (-I * dampedSpectrum E ε n * (t : ℂ)) *
        (⟪χ, eigenKet phiHat n⟫_ℂ * ⟪eigenKet phiHat n, φ⟫_ℂ) := by
    have hs := (innerSL ℂ χ).hasSum (natDampedQuantumState_hasSum_eigenKet phiHat E ε φ t)
    rw [innerSL_apply_apply] at hs; rw [← hs.tsum_eq]
    exact tsum_congr fun _ ↦ by simp only [innerSL_apply_apply, inner_smul_right]; ring
  have hsum_bd : Summable fun n ↦ ‖⟪χ, eigenKet phiHat n⟫_ℂ * ⟪eigenKet phiHat n, φ⟫_ℂ‖ := by
    refine (lp.summable_mul (Real.holderConjugate_iff.mpr (by norm_num))
      ((complexifyHilbertBasis phiHat).repr χ)
      ((complexifyHilbertBasis phiHat).repr φ)).congr fun n ↦ ?_
    rw [norm_mul, HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
      complexifyHilbertBasis_apply, ← inner_conj_symm χ, Complex.norm_conj]
  simp_rw [heq]; simpa using tendsto_tsum_of_dominated_convergence hsum_bd
    (fun n ↦ (tendsto_exp_dampedSpectrum E hε n).mul_const _)
    (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht n ↦ by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _)
        ((norm_exp_dampedSpectrum_le E ε t n).trans (max_le le_rfl
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) ht)))))
private lemma tendsto_norm_sq_of_real {α : Type*} [Preorder α] {f : α → ℂ} {c : ℝ}
    (h : Tendsto f atTop (𝓝 (c : ℂ))) : Tendsto (fun t ↦ ‖f t‖ ^ 2) atTop (𝓝 (c ^ 2)) := by
  have h1 := ((continuous_norm.pow 2 : Continuous fun z : ℂ ↦ ‖z‖ ^ 2).tendsto _).comp h
  dsimp only [Function.comp_def, Pi.pow_apply] at h1
  rwa [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
/-- Sharp damped amplitude limit `lim_{t → ∞} Ψ_ε(x, y; t) = d₀² φ₀(x) φ₀(y)` on `Fin (N + 1)`. -/
theorem finDampedQuantumAmplitude_tendsto {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) {ε : ℝ} (hε : 0 < ε) (x y : Fin (N + 1)) :
    Tendsto (fun t : ℝ ↦ finDampedQuantumAmplitude hBD ε t x y)
      atTop (𝓝 ((finNormConst0 B D ^ 2 * finPhi0 B D x * finPhi0 B D y : ℝ) : ℂ)) := by
  simp_rw [finDampedQuantumAmplitude_apply]
  have hlim := tendsto_finsetSum Finset.univ fun n _ ↦
    ((tendsto_exp_dampedSpectrum (finEigenvalue B D hBD) hε n).mul_const
      (finPhiHat B D hBD n x : ℂ)).mul_const (finPhiHat B D hBD n y : ℂ)
  have hsum : (∑ n : Fin (N + 1), (if n = 0 then (1 : ℂ) else 0) *
      (finPhiHat B D hBD n x : ℂ) * (finPhiHat B D hBD n y : ℂ)) =
      ((finNormConst0 B D ^ 2 * finPhi0 B D x * finPhi0 B D y : ℝ) : ℂ) := by
    simp [finPhiHat_zero_apply hBD x, finPhiHat_zero_apply hBD y]; ring
  rwa [hsum] at hlim
/-- Sharp damped probability limit `lim_{t → ∞} |Ψ_ε(x, y; t)|² = π(x) π(y)` on `Fin (N + 1)`. -/
theorem finDampedQuantumAmplitude_norm_sq_tendsto {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) {ε : ℝ} (hε : 0 < ε) (x y : Fin (N + 1)) :
    Tendsto (fun t : ℝ ↦ ‖finDampedQuantumAmplitude hBD ε t x y‖ ^ 2)
      atTop (𝓝 (finStationaryDist B D x * finStationaryDist B D y)) := by
  rw [show finStationaryDist B D x * finStationaryDist B D y =
      (finNormConst0 B D ^ 2 * finPhi0 B D x * finPhi0 B D y) ^ 2 by
    rw [finStationaryDist_apply, finStationaryDist_apply]; ring]
  exact tendsto_norm_sq_of_real (finDampedQuantumAmplitude_tendsto hBD hε x y)
/-- Sharp damped amplitude limit `lim_{t → ∞} Ψ_ε(x, y; t) = d₀² φ₀(x) φ₀(y)` on `ℕ`. -/
theorem natDampedQuantumAmplitude_tendsto {B D : ℕ → ℝ}
    (_hBD : IsSummableNatBirthDeathRates B D)
    {phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)}
    (hphi0 : ∀ x : ℕ, phiHat 0 x = natNormConst0 B D * natPhi0 B D x)
    (E : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) (x y : ℕ) :
    Tendsto (fun t : ℝ ↦ natDampedQuantumAmplitude phiHat E ε t x y)
      atTop (𝓝 ((natNormConst0 B D ^ 2 * natPhi0 B D x * natPhi0 B D y : ℝ) : ℂ)) := by
  have hrhs : ⟪vertexKet x, eigenKet phiHat 0⟫_ℂ * ⟪eigenKet phiHat 0, vertexKet y⟫_ℂ =
      ((natNormConst0 B D ^ 2 * natPhi0 B D x * natPhi0 B D y : ℝ) : ℂ) := by
    rw [inner_vertexKet_eigenKet, inner_eigenKet_vertexKet, hphi0 x, hphi0 y]; push_cast; ring
  simpa only [natDampedQuantumAmplitude_apply, hrhs] using
    natDampedQuantumState_inner_tendsto phiHat E hε (vertexKet x) (vertexKet y)
/-- Sharp damped probability limit `lim_{t → ∞} |Ψ_ε(x, y; t)|² = π(x) π(y)` on `ℕ`. -/
theorem natDampedQuantumAmplitude_norm_sq_tendsto {B D : ℕ → ℝ}
    (hBD : IsSummableNatBirthDeathRates B D)
    {phiHat : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2)}
    (hphi0 : ∀ x : ℕ, phiHat 0 x = natNormConst0 B D * natPhi0 B D x)
    (E : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) (x y : ℕ) :
    Tendsto (fun t : ℝ ↦ ‖natDampedQuantumAmplitude phiHat E ε t x y‖ ^ 2)
      atTop (𝓝 (natStationaryDist B D x * natStationaryDist B D y)) := by
  rw [show natStationaryDist B D x * natStationaryDist B D y =
      (natNormConst0 B D ^ 2 * natPhi0 B D x * natPhi0 B D y) ^ 2 by
    rw [natStationaryDist_apply, natStationaryDist_apply]; ring]
  exact tendsto_norm_sq_of_real (natDampedQuantumAmplitude_tendsto hBD hphi0 E hε x y)
/-- For every `N ≥ 1`, `d₀² < 1`, so `Ψ_ε(0, 0; t) ↛ φ₀(0)² = 1` and
`|Ψ_ε(0, 0; t)|² ↛ φ₀(0)⁴ = 1 ≠ π(0)²`. -/
theorem finDampedQuantumAmplitude_erratum_counterexample {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    finNormConst0 B D ^ 2 < 1 ∧
      ¬ Tendsto (fun t : ℝ ↦ finDampedQuantumAmplitude hBD ε t 0 0)
          atTop (𝓝 ((finPhi0 B D 0 * finPhi0 B D 0 : ℝ) : ℂ)) ∧
      ¬ Tendsto (fun t : ℝ ↦ ‖finDampedQuantumAmplitude hBD ε t 0 0‖ ^ 2)
          atTop (𝓝 (finPhi0 B D 0 ^ 2 * finPhi0 B D 0 ^ 2)) ∧
      finPhi0 B D 0 ^ 2 * finPhi0 B D 0 ^ 2 ≠
        finStationaryDist B D 0 * finStationaryDist B D 0 := by
  let x₁ : Fin (N + 1) := ⟨1, by omega⟩; have hx₁ : x₁ ≠ 0 := by simp [x₁, Fin.ext_iff]
  have hsum_gt : 1 < ∑ x : Fin (N + 1), finPhi0 B D x ^ 2 := by
    have h1 := add_sum_erase (univ : Finset (Fin (N + 1))) (fun x ↦ finPhi0 B D x ^ 2)
      (mem_univ (0 : Fin (N + 1)))
    have h2 := single_le_sum (f := fun x : Fin (N + 1) ↦ finPhi0 B D x ^ 2)
      (fun _ _ ↦ sq_nonneg _) (mem_erase.mpr ⟨hx₁, mem_univ x₁⟩)
    have h3 := sq_pos_of_pos (finPhi0_pos hBD x₁); rw [finPhi0_zero, one_pow] at h1; linarith
  have hd0_sq_lt : finNormConst0 B D ^ 2 < 1 := by
    rw [finNormConst0_def, div_pow, one_pow, Real.sq_sqrt (by linarith)]
    exact (one_div_lt (by linarith) zero_lt_one).mpr (by linarith)
  have hpi0_lt : finStationaryDist B D 0 * finStationaryDist B D 0 < 1 := by
    rw [finStationaryDist_apply, finPhi0_zero, one_pow, mul_one]
    nlinarith [sq_pos_of_pos (finNormConst0_pos B D)]
  refine ⟨hd0_sq_lt, fun hbad ↦ ?_, fun hbad ↦ ?_,
    by simp only [finPhi0_zero, one_pow, mul_one]; exact hpi0_lt.ne'⟩
  · have hre := congr_arg Complex.re
      (tendsto_nhds_unique (finDampedQuantumAmplitude_tendsto hBD hε 0 0) hbad)
    simp only [finPhi0_zero, mul_one, ofReal_re] at hre; linarith
  · have heq := tendsto_nhds_unique (finDampedQuantumAmplitude_norm_sq_tendsto hBD hε 0 0) hbad
    simp only [finPhi0_zero, one_pow, mul_one] at heq; linarith
/-- Concrete `Fin 2` witness (`B = ![1, 0]`, `D = ![0, 1]`, `ε = 1`) where `d₀² = 1 / 2` and
`π(0)² = 1 / 4 ≠ 1`. -/
theorem finDampedQuantumAmplitude_erratum_concrete_counterexample :
    let B : Fin 2 → ℝ := ![1, 0]
    let D : Fin 2 → ℝ := ![0, 1]
    ∃ hBD : IsFinBirthDeathRates B D,
      finNormConst0 B D ^ 2 = 1 / 2 ∧ finStationaryDist B D 0 ^ 2 = 1 / 4 ∧
        finPhi0 B D 0 ^ 2 * finPhi0 B D 0 ^ 2 = 1 ∧
        Tendsto (fun t : ℝ ↦ finDampedQuantumAmplitude hBD 1 t 0 0) atTop (𝓝 (1 / 2 : ℂ)) ∧
        Tendsto (fun t : ℝ ↦ ‖finDampedQuantumAmplitude hBD 1 t 0 0‖ ^ 2)
          atTop (𝓝 (1 / 4 : ℝ)) ∧
        ¬ Tendsto (fun t : ℝ ↦ finDampedQuantumAmplitude hBD 1 t 0 0)
            atTop (𝓝 ((finPhi0 B D 0 * finPhi0 B D 0 : ℝ) : ℂ)) ∧
        ¬ Tendsto (fun t : ℝ ↦ ‖finDampedQuantumAmplitude hBD 1 t 0 0‖ ^ 2)
            atTop (𝓝 (finPhi0 B D 0 ^ 2 * finPhi0 B D 0 ^ 2)) := by
  intro B D
  have hBD : IsFinBirthDeathRates B D := (isFinBirthDeathRates_iff B D).mpr ⟨fun x hx ↦ by
      fin_cases x <;> simp_all [B], rfl, rfl, fun x hx ↦ by fin_cases x <;> simp_all [D]⟩
  have hphi1 : finPhi0 B D 1 ^ 2 = 1 := by
    rw [finPhi0_sq hBD 1, Fin.val_one, prod_range_one, finRateRatio_of_lt B D (by decide)]
    simp [B, D]
  have hd0 : finNormConst0 B D ^ 2 = 1 / 2 := by
    rw [finNormConst0_def, div_pow, one_pow, Fin.sum_univ_two, finPhi0_zero, one_pow, hphi1,
      Real.sq_sqrt (by norm_num)]; norm_num
  have hpi0 : finStationaryDist B D 0 ^ 2 = 1 / 4 := by
    rw [finStationaryDist_apply, finPhi0_zero, one_pow, mul_one, hd0]; norm_num
  have htrue := finDampedQuantumAmplitude_tendsto hBD one_pos 0 0
  have htrue_sq := finDampedQuantumAmplitude_norm_sq_tendsto hBD one_pos 0 0
  have herr := finDampedQuantumAmplitude_erratum_counterexample hBD le_rfl one_pos
  rw [show ((finNormConst0 B D ^ 2 * finPhi0 B D 0 * finPhi0 B D 0 : ℝ) : ℂ) = (1 / 2 : ℂ) by
    rw [finPhi0_zero, mul_one, mul_one, hd0]; push_cast; norm_num] at htrue
  rw [show finStationaryDist B D 0 * finStationaryDist B D 0 = 1 / 4 by
    rw [← sq]; exact hpi0] at htrue_sq
  exact ⟨hBD, hd0, hpi0, by simp [finPhi0_zero], htrue, htrue_sq, herr.2.1, herr.2.2.1⟩

end Papers.arxiv_2212_10710
