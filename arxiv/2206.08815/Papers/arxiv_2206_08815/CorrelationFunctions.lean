module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gernot Akemann, Sung-Soo Byun, Markus Ebke,
   "Universality of the Number Variance in Rotational Invariant Two-Dimensional Coulomb Gases",
   arXiv:2206.08815, https://arxiv.org/abs/2206.08815, DOI:
   https://doi.org/10.1007/s10955-022-03005-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08815.DysonMehta

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Partition Functions and Determinantal/Pfaffian Correlation Functions

This module formalizes under standard Lean axioms the partition-function evaluations, Gibbs
measure integrability and probability normalization, and marginal $k$-point correlation structures
for rotationally invariant planar complex ($\beta = 2$) and symplectic ($\beta = 4$) Coulomb gas
ensembles:

- Slice and full-space integrability of `complexGibbsWeight` and `symplecticGibbsWeight` with
  respect to `configAreaMeasure`;
- Iterated Dyson–Mehta integration yielding closed partition-function formulas
  $Z_N^{(2)} = N! \prod_{j=0}^{N-1} h_j$ and $Z_N^{(4)} = N! \prod_{k=0}^{N-1} s_k$, strict
  positivity, and `IsProbabilityMeasure` theorems for `complexCoulombMeasure` and
  `symplecticCoulombMeasure`;
- Genuine marginal $k$-point correlation functions `complexCorrFun` and `symplecticCorrFun`,
  together with their exact determinantal and Pfaffian representations for all $k \le N$;
- Explicit $1$- and $2$-point correlation formulas, truncated-covariance kernel identities, and
  marginal normalization and reproducing integral identities.

## Main declarations

- `Papers.arxiv_2206_08815.integrable_complexGibbsWeight`,
  `Papers.arxiv_2206_08815.complexPartitionFun_eq`,
  `Papers.arxiv_2206_08815.complexPartitionFun_pos`,
  `Papers.arxiv_2206_08815.isProbabilityMeasure_complexCoulombMeasure`
- `Papers.arxiv_2206_08815.integrable_symplecticGibbsWeight`,
  `Papers.arxiv_2206_08815.symplecticPartitionFun_eq`,
  `Papers.arxiv_2206_08815.symplecticPartitionFun_pos`,
  `Papers.arxiv_2206_08815.isProbabilityMeasure_symplecticCoulombMeasure`
- `Papers.arxiv_2206_08815.complexCorrFun`, `Papers.arxiv_2206_08815.symplecticCorrFun`,
  `Papers.arxiv_2206_08815.complexCorrFun_eq_det`,
  `Papers.arxiv_2206_08815.symplecticCorrFun_eq_pfaffian`
- `Papers.arxiv_2206_08815.complexCorrFun_one`, `Papers.arxiv_2206_08815.complexCorrFun_two`,
  `Papers.arxiv_2206_08815.symplecticCorrFun_one`,
  `Papers.arxiv_2206_08815.symplecticCorrFun_two`
- `Papers.arxiv_2206_08815.integral_complexCorrFun_one`,
  `Papers.arxiv_2206_08815.integral_symplecticCorrFun_one`,
  `Papers.arxiv_2206_08815.integral_complexCorrFun_two`,
  `Papers.arxiv_2206_08815.integral_symplecticCorrFun_two`

## Source correspondence

- `ABEv2.tex`, Section 1.1 (`\eqref{Gibbs cplx}`, `\eqref{Z cplx}`,
  `\eqref{Gibbs symplectic}`, `\eqref{Z sympl}`, lines 271–319) and Section 2
  (`\eqref{RNk beta}`, `\eqref{RNk det}`, `\eqref{RNk Pfa}`, `\eqref{ExampleR1R2beta2}`,
  `\eqref{ExampleR1R2beta4}`, lines 875–1040).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Matrix
open scoped Real ENNReal ComplexConjugate

namespace Papers.arxiv_2206_08815

/-! ### 1. Measurability and slice/full-space integrability of Gibbs weights -/

/-- Measurability of the planar complex ($\beta = 2$) Gibbs weight for measurable $g$. -/
theorem measurable_complexGibbsWeight {N : ℕ} {g : ℝ → EReal} (hg : Measurable g) :
    Measurable (complexGibbsWeight N g) := by
  rw [funext (complexGibbsWeight_def N g)]
  refine (Finset.measurable_prod _ fun j _ ↦ Finset.measurable_prod _ fun k _ ↦ ?_).mul
    (Finset.measurable_prod _ fun j _ ↦
      (measurable_boltzmannWeight hg).comp (measurable_pi_apply j))
  exact (((continuous_apply j).sub (continuous_apply k)).norm.pow 2).measurable

/-- Measurability of the planar symplectic ($\beta = 4$) Gibbs weight for measurable $g$. -/
theorem measurable_symplecticGibbsWeight {N : ℕ} {g : ℝ → EReal} (hg : Measurable g) :
    Measurable (symplecticGibbsWeight N g) := by
  rw [funext (symplecticGibbsWeight_def N g)]
  refine (Finset.measurable_prod _ fun j _ ↦ Finset.measurable_prod _ fun k _ ↦ ?_).mul
    (Finset.measurable_prod _ fun j _ ↦ ?_)
  · have hc1 : Continuous fun z : Fin N → ℂ ↦ ‖z j - z k‖ ^ 2 :=
      (((continuous_apply j).sub (continuous_apply k)).norm).pow 2
    have hc2 : Continuous fun z : Fin N → ℂ ↦ ‖z j - starRingEnd ℂ (z k)‖ ^ 2 :=
      (((continuous_apply j).sub (Complex.continuous_conj.comp (continuous_apply k))).norm).pow 2
    exact (hc1.mul hc2).measurable
  · have hc : Continuous fun z : Fin N → ℂ ↦ ‖z j - starRingEnd ℂ (z j)‖ ^ 2 :=
      (((continuous_apply j).sub (Complex.continuous_conj.comp (continuous_apply j))).norm).pow 2
    exact hc.measurable.mul ((measurable_boltzmannWeight hg).comp (measurable_pi_apply j))

private theorem prod_comp_append_cast {M : Type*} [CommMonoid M] {N k d : ℕ} (heq : k + d = N)
    (F : Fin N → ℂ → M) (z : Fin k → ℂ) (u : Fin d → ℂ) :
    (∏ j : Fin N, F j (Fin.append z u (Fin.cast heq.symm j))) =
      (∏ i : Fin k, F (Fin.cast heq (Fin.castAdd d i)) (z i)) *
        ∏ r : Fin d, F (Fin.cast heq (Fin.natAdd k r)) (u r) := by
  rw [← Equiv.prod_comp (finCongr heq), Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [finCongr, Fin.append_left]
  · refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp [finCongr, Fin.append_right]

private theorem det_vandermonde_eq_sum_perm {m : ℕ} (w : Fin m → ℂ) :
    (Matrix.vandermonde w).det =
      ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℂ) * ∏ j : Fin m, w j ^ (σ j).1 := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [transpose_apply, Matrix.vandermonde_apply, Units.smul_def, zsmul_eq_mul]

/-- Slice integrability of `complexGibbsWeight` over the remaining $N - k$ coordinates for every
fixed prefix $z \in \mathbb{C}^k$ ($k \le N$). -/
theorem integrable_complexGibbsWeight_append {N k : ℕ} {g : ℝ → EReal} (h : HasFiniteMoments N N g)
    (hk : k ≤ N) (z : Fin k → ℂ) :
    Integrable
      (fun u : Fin (N - k) → ℂ ↦
        complexGibbsWeight N g (Fin.append z u ∘ Fin.cast (Nat.add_sub_of_le hk).symm))
      (configAreaMeasure (N - k)) := by
  have heq : k + (N - k) = N := Nat.add_sub_of_le hk
  have hcoe (W : Fin N → ℂ) :
      (complexGibbsWeight N g W : ℂ) =
        ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ)) *
            ∏ j : Fin N,
              (W j ^ (σ j).1 * (starRingEnd ℂ (W j)) ^ (τ j).1 *
                (boltzmannWeight N g (W j) : ℂ)) := by
    rw [complexGibbsWeight_def, prod_norm_sub_sq_eq_norm_det_vandermonde_sq]
    push_cast
    rw [← Complex.mul_conj', det_vandermonde_eq_sum_perm, map_sum, Finset.sum_mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [map_mul, map_intCast, map_prod]
    simp only [map_pow]
    calc
      ((Equiv.Perm.sign σ : ℂ) * ∏ j : Fin N, W j ^ (σ j).1) *
          ((Equiv.Perm.sign τ : ℂ) * ∏ j : Fin N, (starRingEnd ℂ (W j)) ^ (τ j).1) *
          ∏ j : Fin N, (boltzmannWeight N g (W j) : ℂ)
        = ((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ)) *
            ((∏ j : Fin N, W j ^ (σ j).1) * (∏ j : Fin N, (starRingEnd ℂ (W j)) ^ (τ j).1) *
              ∏ j : Fin N, (boltzmannWeight N g (W j) : ℂ)) := by ring
      _ = _ := by rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have hintC :
      Integrable
        (fun u : Fin (N - k) → ℂ ↦
          (complexGibbsWeight N g (Fin.append z u ∘ Fin.cast heq.symm) : ℂ))
        (configAreaMeasure (N - k)) := by
    simp_rw [hcoe]
    refine integrable_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun τ _ ↦ ?_
    let F (j : Fin N) (w : ℂ) : ℂ :=
      w ^ (σ j).1 * (starRingEnd ℂ w) ^ (τ j).1 * (boltzmannWeight N g w : ℂ)
    have hprod_eq (u : Fin (N - k) → ℂ) :
        (∏ j : Fin N,
          ((Fin.append z u ∘ Fin.cast heq.symm) j ^ (σ j).1 *
            (starRingEnd ℂ ((Fin.append z u ∘ Fin.cast heq.symm) j)) ^ (τ j).1 *
            (boltzmannWeight N g ((Fin.append z u ∘ Fin.cast heq.symm) j) : ℂ))) =
        (∏ i : Fin k, F (Fin.cast heq (Fin.castAdd (N - k) i)) (z i)) *
          ∏ r : Fin (N - k), F (Fin.cast heq (Fin.natAdd k r)) (u r) := by
      simp_rw [Function.comp_apply]
      exact prod_comp_append_cast heq F z u
    simp_rw [hprod_eq]
    rw [configAreaMeasure_def]
    refine Integrable.const_mul (Integrable.const_mul ?_ _) _
    refine Integrable.fintype_prod (f := fun r : Fin (N - k) ↦ F (Fin.cast heq (Fin.natAdd k r)))
      fun r ↦ ?_
    have h1 := (σ (Fin.cast heq (Fin.natAdd k r))).isLt
    have h2 := (τ (Fin.cast heq (Fin.natAdd k r))).isLt
    exact h.integrable_pow_mul_conj_pow (by omega)
  exact Complex.reCLM.integrable_comp hintC

/-- Full-space integrability of `complexGibbsWeight` on `configAreaMeasure N`. -/
theorem integrable_complexGibbsWeight {N : ℕ} {g : ℝ → EReal} (h : HasFiniteMoments N N g) :
    Integrable (complexGibbsWeight N g) (configAreaMeasure N) := by
  have h0 := integrable_complexGibbsWeight_append h (Nat.zero_le N) Fin.elim0
  have heq : (fun u : Fin (N - 0) → ℂ ↦
      complexGibbsWeight N g
        (Fin.append Fin.elim0 u ∘ Fin.cast (Nat.add_sub_of_le (Nat.zero_le N)).symm)) =
      complexGibbsWeight N g := by
    ext u
    apply congrArg (complexGibbsWeight N g); ext j
    have hj : Fin.cast (Nat.add_sub_of_le (Nat.zero_le N)).symm j = Fin.natAdd 0 j :=
      Fin.ext (by simp)
    rw [Function.comp_apply, hj, Fin.append_right]
  rwa [heq] at h0

private theorem prod_fin_two_mul_local {M : Type*} [CommMonoid M] {N : ℕ} (f : Fin (2 * N) → M) :
    (∏ r : Fin (2 * N), f r) =
      ∏ j : Fin N, f ⟨2 * j.1, by omega⟩ * f ⟨2 * j.1 + 1, by omega⟩ := by
  induction N with
  | zero => simp
  | succ n ih =>
    let e : Fin (2 * n + 1 + 1) ≃ Fin (2 * (n + 1)) := finCongr (by omega)
    have hprev : (∏ i : Fin (2 * n), f (e (Fin.castSucc (Fin.castSucc i)))) =
        ∏ j : Fin n,
          f ⟨2 * (Fin.castSucc j).1, by omega⟩ * f ⟨2 * (Fin.castSucc j).1 + 1, by omega⟩ :=
      ih (fun i ↦ f ⟨i.1, by omega⟩)
    rw [← Equiv.prod_comp e, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, hprev, mul_assoc]
    conv_rhs => rw [Fin.prod_univ_castSucc]
    rfl

/-- Slice integrability of `symplecticGibbsWeight` over the remaining $N - k$ coordinates for every
fixed prefix $z \in \mathbb{C}^k$ ($k \le N$). -/
theorem integrable_symplecticGibbsWeight_append {N k : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) (hk : k ≤ N) (z : Fin k → ℂ) :
    Integrable
      (fun u : Fin (N - k) → ℂ ↦
        symplecticGibbsWeight N g (Fin.append z u ∘ Fin.cast (Nat.add_sub_of_le hk).symm))
      (configAreaMeasure (N - k)) := by
  have heq : k + (N - k) = N := Nat.add_sub_of_le hk
  have hcoe (W : Fin N → ℂ) :
      (symplecticGibbsWeight N g W : ℂ) =
        ∑ σ : Equiv.Perm (Fin (2 * N)), (Equiv.Perm.sign σ : ℂ) *
          ∏ j : Fin N,
            ((W j - starRingEnd ℂ (W j)) * W j ^ (σ ⟨2 * j.1, by omega⟩).1 *
              (starRingEnd ℂ (W j)) ^ (σ ⟨2 * j.1 + 1, by omega⟩).1 *
              (boltzmannWeight N g (W j) : ℂ)) := by
    have hfac := congrArg (· * ∏ j : Fin N, (boltzmannWeight N g (W j) : ℂ))
      (prod_sub_conj_mul_det_vandermonde_symplecticPairTuple W)
    have hrhs :
        ((∏ j : Fin N, (‖W j - starRingEnd ℂ (W j)‖ ^ 2 : ℂ)) *
            ∏ j : Fin N, ∏ i ∈ Finset.Iio j,
              ((‖W j - W i‖ ^ 2 * ‖W j - starRingEnd ℂ (W i)‖ ^ 2 : ℝ) : ℂ)) *
          (∏ j : Fin N, (boltzmannWeight N g (W j) : ℂ)) =
        (symplecticGibbsWeight N g W : ℂ) := by
      rw [symplecticGibbsWeight_def]
      simp only [Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_pow,
        Finset.prod_mul_distrib]
      ring
    rw [hrhs] at hfac
    rw [← hfac, det_vandermonde_eq_sum_perm, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [prod_fin_two_mul_local]
    simp only [symplecticPairTuple_two_mul, symplecticPairTuple_two_mul_add_one]
    calc
      (∏ j : Fin N, (W j - starRingEnd ℂ (W j))) *
          ((Equiv.Perm.sign σ : ℂ) *
            ∏ j : Fin N,
              W j ^ (σ ⟨2 * j.1, by omega⟩).1 *
                (starRingEnd ℂ (W j)) ^ (σ ⟨2 * j.1 + 1, by omega⟩).1) *
          (∏ j : Fin N, (boltzmannWeight N g (W j) : ℂ))
        = (Equiv.Perm.sign σ : ℂ) *
            ((∏ j : Fin N, (W j - starRingEnd ℂ (W j))) *
              (∏ j : Fin N,
                W j ^ (σ ⟨2 * j.1, by omega⟩).1 *
                  (starRingEnd ℂ (W j)) ^ (σ ⟨2 * j.1 + 1, by omega⟩).1) *
              ∏ j : Fin N, (boltzmannWeight N g (W j) : ℂ)) := by ring
      _ = _ := by
        congr 1
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ by ring
  have hintC :
      Integrable
        (fun u : Fin (N - k) → ℂ ↦
          (symplecticGibbsWeight N g (Fin.append z u ∘ Fin.cast heq.symm) : ℂ))
        (configAreaMeasure (N - k)) := by
    simp_rw [hcoe]
    refine integrable_finsetSum _ fun σ _ ↦ ?_
    let F (j : Fin N) (w : ℂ) : ℂ :=
      (w - starRingEnd ℂ w) * w ^ (σ ⟨2 * j.1, by omega⟩).1 *
        (starRingEnd ℂ w) ^ (σ ⟨2 * j.1 + 1, by omega⟩).1 * (boltzmannWeight N g w : ℂ)
    have hprod_eq (u : Fin (N - k) → ℂ) :
        (∏ j : Fin N,
          (((Fin.append z u ∘ Fin.cast heq.symm) j -
              starRingEnd ℂ ((Fin.append z u ∘ Fin.cast heq.symm) j)) *
            (Fin.append z u ∘ Fin.cast heq.symm) j ^ (σ ⟨2 * j.1, by omega⟩).1 *
            (starRingEnd ℂ ((Fin.append z u ∘ Fin.cast heq.symm) j)) ^
              (σ ⟨2 * j.1 + 1, by omega⟩).1 *
            (boltzmannWeight N g ((Fin.append z u ∘ Fin.cast heq.symm) j) : ℂ))) =
        (∏ i : Fin k, F (Fin.cast heq (Fin.castAdd (N - k) i)) (z i)) *
          ∏ r : Fin (N - k), F (Fin.cast heq (Fin.natAdd k r)) (u r) := by
      simp_rw [Function.comp_apply]
      exact prod_comp_append_cast heq F z u
    simp_rw [hprod_eq]
    rw [configAreaMeasure_def]
    refine Integrable.const_mul (Integrable.const_mul ?_ _) _
    refine Integrable.fintype_prod (f := fun r : Fin (N - k) ↦ F (Fin.cast heq (Fin.natAdd k r)))
      fun r ↦ ?_
    let j : Fin N := Fin.cast heq (Fin.natAdd k r)
    let a := (σ ⟨2 * j.1, by omega⟩).1
    let b := (σ ⟨2 * j.1 + 1, by omega⟩).1
    have ha_lt : a < 2 * N := (σ ⟨2 * j.1, by omega⟩).isLt
    have hb_lt : b < 2 * N := (σ ⟨2 * j.1 + 1, by omega⟩).isLt
    have hab_ne : a ≠ b := fun heq_ab ↦ by
      have hinj := σ.injective (Fin.ext heq_ab)
      have hv := congrArg Fin.val hinj
      dsimp only at hv; omega
    have hF_eq : F j = fun w : ℂ ↦
        (w ^ (a + 1) * (starRingEnd ℂ w) ^ b * (boltzmannWeight N g w : ℂ)) -
          (w ^ a * (starRingEnd ℂ w) ^ (b + 1) * (boltzmannWeight N g w : ℂ)) := by
      ext w; dsimp only [F, a, b]; simp only [pow_succ]; ring
    rw [hF_eq]
    exact (h.integrable_pow_mul_conj_pow (by omega)).sub (h.integrable_pow_mul_conj_pow (by omega))
  exact Complex.reCLM.integrable_comp hintC

/-- Full-space integrability of `symplecticGibbsWeight` on `configAreaMeasure N`. -/
theorem integrable_symplecticGibbsWeight {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) :
    Integrable (symplecticGibbsWeight N g) (configAreaMeasure N) := by
  have h0 := integrable_symplecticGibbsWeight_append h (Nat.zero_le N) Fin.elim0
  have heq : (fun u : Fin (N - 0) → ℂ ↦
      symplecticGibbsWeight N g
        (Fin.append Fin.elim0 u ∘ Fin.cast (Nat.add_sub_of_le (Nat.zero_le N)).symm)) =
      symplecticGibbsWeight N g := by
    ext u
    apply congrArg (symplecticGibbsWeight N g); ext j
    have hj : Fin.cast (Nat.add_sub_of_le (Nat.zero_le N)).symm j = Fin.natAdd 0 j :=
      Fin.ext (by simp)
    rw [Function.comp_apply, hj, Fin.append_right]
  rwa [heq] at h0

/-! ### 2. Downward Dyson–Mehta Fubini engine, partition functions, and probability measures -/

private theorem append_snoc_eq_snoc_append {k d : ℕ} (z : Fin k → ℂ) (v : Fin d → ℂ) (w : ℂ) :
    Fin.append z (Fin.snoc (α := fun _ ↦ ℂ) v w) ∘ Fin.cast (Nat.add_assoc k d 1).symm =
      Fin.snoc (α := fun _ ↦ ℂ) (Fin.append z v) w := by
  ext i
  rw [Function.comp_apply]
  have hi := i.isLt
  by_cases hlast : i.1 = k + d
  · have hi_eq : i = Fin.last (k + d) := Fin.ext hlast
    have hcast_eq : Fin.cast (Nat.add_assoc k d 1).symm i = Fin.natAdd k (Fin.last d) :=
      Fin.ext (by simp [hlast])
    rw [hcast_eq, Fin.append_right, Fin.snoc_last, hi_eq, Fin.snoc_last]
  · have hlt_kd : i.1 < k + d := by omega
    have hi_cs : i = Fin.castSucc ⟨i.1, hlt_kd⟩ := Fin.ext rfl
    rw [hi_cs, Fin.snoc_castSucc]
    by_cases hlt_k : i.1 < k
    · have hc1 : Fin.cast (Nat.add_assoc k d 1).symm (Fin.castSucc ⟨i.1, hlt_kd⟩) =
          Fin.castAdd (d + 1) ⟨i.1, hlt_k⟩ := Fin.ext rfl
      have hc2 : (⟨i.1, hlt_kd⟩ : Fin (k + d)) = Fin.castAdd d ⟨i.1, hlt_k⟩ := Fin.ext rfl
      rw [hc1, hc2, Fin.append_left, Fin.append_left]
    · let r : Fin d := ⟨i.1 - k, by omega⟩
      have hc1 : Fin.cast (Nat.add_assoc k d 1).symm (Fin.castSucc ⟨i.1, hlt_kd⟩) =
          Fin.natAdd k (Fin.castSucc r) := Fin.ext (by dsimp [r]; omega)
      have hc2 : (⟨i.1, hlt_kd⟩ : Fin (k + d)) = Fin.natAdd k r :=
        Fin.ext (by dsimp [r]; omega)
      rw [hc1, hc2, Fin.append_right, Fin.append_right, Fin.snoc_castSucc]

private theorem apply_comp_finCast (Φ : ∀ r : ℕ, (Fin r → ℂ) → ℂ) {r₁ r₂ : ℕ} (heq : r₁ = r₂)
    (w : Fin r₂ → ℂ) : Φ r₁ (w ∘ Fin.cast heq) = Φ r₂ w := by
  subst heq; rfl

private theorem integral_dysonMehta_append {N : ℕ} (Φ : ∀ r : ℕ, (Fin r → ℂ) → ℂ)
    (hstep : ∀ {r : ℕ}, r < N → ∀ w : Fin r → ℂ,
      ∫ u : ℂ, Φ (r + 1) (Fin.snoc (α := fun _ ↦ ℂ) w u) ∂planarAreaMeasure =
        ((N - r : ℕ) : ℂ) * Φ r w) :
    ∀ (d : ℕ) {k : ℕ}, k + d ≤ N → ∀ (z : Fin k → ℂ),
      Integrable (fun u : Fin d → ℂ ↦ Φ (k + d) (Fin.append z u)) (configAreaMeasure d) →
      ∫ u : Fin d → ℂ, Φ (k + d) (Fin.append z u) ∂configAreaMeasure d =
        ((Nat.descFactorial (N - k) d : ℕ) : ℂ) * Φ k z
  | 0, k, _, z, _ => by
    have hfun : (fun u : Fin 0 → ℂ ↦ Φ (k + 0) (Fin.append z u)) = fun _ ↦ Φ k z := by
      ext u
      rw [← apply_comp_finCast Φ (Nat.add_zero k) z]
      apply congrArg (Φ (k + 0)); ext i
      have hi : i = Fin.castAdd 0 (Fin.cast (Nat.add_zero k) i) := Fin.ext rfl
      conv_lhs => rw [hi]
      exact Fin.append_left z u _
    rw [hfun, integral_const]
    have huniv : (configAreaMeasure 0).real Set.univ = 1 := by
      rw [Measure.real, configAreaMeasure_def, Measure.pi_univ]
      simp
    rw [huniv, one_smul, Nat.descFactorial_zero, Nat.cast_one, one_mul]
  | d + 1, k, hkd, z, hint => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℂ) (Fin.last d)
    have hmp : MeasurePreserving e (configAreaMeasure (d + 1))
        (planarAreaMeasure.prod (configAreaMeasure d)) := by
      rw [configAreaMeasure_def, configAreaMeasure_def]
      exact MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (d + 1) ↦ planarAreaMeasure) (Fin.last d)
    have he_symm (w : ℂ) (v : Fin d → ℂ) :
        e.symm (w, v) = Fin.snoc (α := fun _ ↦ ℂ) v w := by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    let G : (Fin (d + 1) → ℂ) → ℂ := fun u ↦ Φ (k + (d + 1)) (Fin.append z u)
    have hint_prod : Integrable (G ∘ e.symm) (planarAreaMeasure.prod (configAreaMeasure d)) :=
      (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint
    have hint_swap : Integrable (fun q : (Fin d → ℂ) × ℂ ↦ G (e.symm q.swap))
        ((configAreaMeasure d).prod planarAreaMeasure) := hint_prod.swap
    have hcomp_eq (v : Fin d → ℂ) (w : ℂ) :
        G (e.symm (w, v)) = Φ (k + d + 1) (Fin.snoc (α := fun _ ↦ ℂ) (Fin.append z v) w) := by
      dsimp only [G]
      rw [he_symm w v,
        ← apply_comp_finCast Φ (by omega : k + d + 1 = k + (d + 1))
          (Fin.append z (Fin.snoc (α := fun _ ↦ ℂ) v w)),
        append_snoc_eq_snoc_append]
    have hslice_int :
        Integrable
          (fun v : Fin d → ℂ ↦
            ∫ w : ℂ, Φ (k + d + 1) (Fin.snoc (α := fun _ ↦ ℂ) (Fin.append z v) w)
              ∂planarAreaMeasure)
          (configAreaMeasure d) := by
      have h1 := hint_swap.integral_prod_left
      dsimp only [Prod.swap] at h1
      simpa only [hcomp_eq] using h1
    have hlt : k + d < N := by omega
    have hslice_eval (v : Fin d → ℂ) :
        ∫ w : ℂ, Φ (k + d + 1) (Fin.snoc (α := fun _ ↦ ℂ) (Fin.append z v) w)
          ∂planarAreaMeasure =
        ((N - (k + d) : ℕ) : ℂ) * Φ (k + d) (Fin.append z v) :=
      hstep hlt (Fin.append z v)
    simp_rw [hslice_eval] at hslice_int
    have hc_ne : ((N - (k + d) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hint_d : Integrable (fun v : Fin d → ℂ ↦ Φ (k + d) (Fin.append z v))
        (configAreaMeasure d) := by
      have hmul := hslice_int.const_mul ((N - (k + d) : ℕ) : ℂ)⁻¹
      simpa [inv_mul_cancel_left₀ hc_ne] using hmul
    have hprod_int :
        ∫ u : Fin (d + 1) → ℂ, G u ∂configAreaMeasure (d + 1) =
          ∫ v : Fin d → ℂ,
            ∫ w : ℂ, Φ (k + d + 1) (Fin.snoc (α := fun _ ↦ ℂ) (Fin.append z v) w)
              ∂planarAreaMeasure ∂configAreaMeasure d := by
      rw [← hmp.symm.integral_comp e.symm.measurableEmbedding G]
      change ∫ p : ℂ × (Fin d → ℂ), (G ∘ e.symm) p ∂planarAreaMeasure.prod (configAreaMeasure d) = _
      rw [integral_prod_symm (G ∘ e.symm) hint_prod]
      simp_rw [Function.comp_apply, hcomp_eq]
    rw [hprod_int]
    simp_rw [hslice_eval]
    rw [integral_const_mul, integral_dysonMehta_append Φ hstep d (by omega) z hint_d,
      Nat.descFactorial_succ, show N - k - d = N - (k + d) by omega]
    push_cast; ring

private theorem integral_complexGibbsWeight_append_eval {N k : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N N g) (hk : k ≤ N) (z : Fin k → ℂ) :
    ((∏ m ∈ Finset.range N, (planarMoment N g m)⁻¹ : ℝ) : ℂ) *
        ((∫ u : Fin (N - k) → ℂ,
          complexGibbsWeight N g (Fin.append z u ∘ Fin.cast (Nat.add_sub_of_le hk).symm)
          ∂configAreaMeasure (N - k) : ℝ) : ℂ) =
      (((N - k).factorial : ℕ) : ℂ) *
        (Matrix.of fun i j : Fin k ↦ planarKernel N g (z i) (z j)).det := by
  let Φ : ∀ r : ℕ, (Fin r → ℂ) → ℂ :=
    fun r w ↦ (Matrix.of fun i j : Fin r ↦ planarKernel N g (w i) (w j)).det
  have hstep : ∀ {r : ℕ}, r < N → ∀ w : Fin r → ℂ,
      ∫ u : ℂ, Φ (r + 1) (Fin.snoc (α := fun _ ↦ ℂ) w u) ∂planarAreaMeasure =
        ((N - r : ℕ) : ℂ) * Φ r w :=
    fun hr w ↦ integral_det_planarKernel_snoc h hr.le w
  have heq : k + (N - k) = N := Nat.add_sub_of_le hk
  have hpoint (u : Fin (N - k) → ℂ) :
      Φ (k + (N - k)) (Fin.append z u) =
        ((∏ m ∈ Finset.range N, (planarMoment N g m)⁻¹ : ℝ) : ℂ) *
          (complexGibbsWeight N g (Fin.append z u ∘ Fin.cast heq.symm) : ℂ) := by
    rw [← apply_comp_finCast Φ heq.symm (Fin.append z u)]
    dsimp only [Φ]
    rw [det_planarKernel_eq_complexGibbsWeight, Complex.ofReal_mul]
  have hint : Integrable (fun u : Fin (N - k) → ℂ ↦ Φ (k + (N - k)) (Fin.append z u))
      (configAreaMeasure (N - k)) := by
    simp_rw [hpoint]
    exact ((integrable_complexGibbsWeight_append h hk z).ofReal).const_mul _
  have hd := integral_dysonMehta_append Φ hstep (N - k) (by omega) z hint
  simp_rw [hpoint] at hd
  rw [integral_const_mul, integral_complex_ofReal, Nat.descFactorial_self] at hd
  exact hd

private theorem integral_symplecticGibbsWeight_append_eval {N k : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) (hk : k ≤ N) (z : Fin k → ℂ) :
    ((∏ m ∈ Finset.range N, (skewNorm N g m)⁻¹ : ℝ) : ℂ) *
        ((∫ u : Fin (N - k) → ℂ,
          symplecticGibbsWeight N g (Fin.append z u ∘ Fin.cast (Nat.add_sub_of_le hk).symm)
          ∂configAreaMeasure (N - k) : ℝ) : ℂ) =
      (((N - k).factorial : ℕ) : ℂ) *
        ((∏ j : Fin k, (starRingEnd ℂ (z j) - z j)) *
          (isAlternating_symplecticKernelMatrix N g z).pfaffian) := by
  let Φ : ∀ r : ℕ, (Fin r → ℂ) → ℂ := fun r w ↦
    (∏ j : Fin r, (starRingEnd ℂ (w j) - w j)) *
      (isAlternating_symplecticKernelMatrix N g w).pfaffian
  have hstep : ∀ {r : ℕ}, r < N → ∀ w : Fin r → ℂ,
      ∫ u : ℂ, Φ (r + 1) (Fin.snoc (α := fun _ ↦ ℂ) w u) ∂planarAreaMeasure =
        ((N - r : ℕ) : ℂ) * Φ r w := by
    intro r hr w
    have hprod (u : ℂ) :
        Φ (r + 1) (Fin.snoc (α := fun _ ↦ ℂ) w u) =
          (∏ j : Fin r, (starRingEnd ℂ (w j) - w j)) *
            ((starRingEnd ℂ u - u) *
              (isAlternating_symplecticKernelMatrix N g
                (Fin.snoc (α := fun _ ↦ ℂ) w u)).pfaffian) := by
      dsimp only [Φ]
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      ring
    simp_rw [hprod]
    rw [integral_const_mul, integral_pfaffian_symplecticKernelMatrix_snoc h hr.le w]
    dsimp only [Φ]; ring
  have heq : k + (N - k) = N := Nat.add_sub_of_le hk
  have hpoint (u : Fin (N - k) → ℂ) :
      Φ (k + (N - k)) (Fin.append z u) =
        ((∏ m ∈ Finset.range N, (skewNorm N g m)⁻¹ : ℝ) : ℂ) *
          (symplecticGibbsWeight N g (Fin.append z u ∘ Fin.cast heq.symm) : ℂ) := by
    rw [← apply_comp_finCast Φ heq.symm (Fin.append z u)]
    dsimp only [Φ]
    rw [pfaffian_symplecticKernelMatrix_eq_symplecticGibbsWeight, Complex.ofReal_mul]
  have hint : Integrable (fun u : Fin (N - k) → ℂ ↦ Φ (k + (N - k)) (Fin.append z u))
      (configAreaMeasure (N - k)) := by
    simp_rw [hpoint]
    exact ((integrable_symplecticGibbsWeight_append h hk z).ofReal).const_mul _
  have hd := integral_dysonMehta_append Φ hstep (N - k) (by omega) z hint
  simp_rw [hpoint] at hd
  rw [integral_const_mul, integral_complex_ofReal, Nat.descFactorial_self] at hd
  exact hd

/-- Closed evaluation of the complex ($\beta = 2$) partition function:
$Z_N^{(2)} = N! \prod_{j=0}^{N-1} h_j$ (`\eqref{Z cplx}`). -/
theorem complexPartitionFun_eq {N : ℕ} {g : ℝ → EReal} (h : HasFiniteMoments N N g) :
    complexPartitionFun N g = (N.factorial : ℝ) * ∏ j ∈ Finset.range N, planarMoment N g j := by
  have h0 := integral_complexGibbsWeight_append_eval h (Nat.zero_le N) Fin.elim0
  have hint_eq :
      (∫ u : Fin (N - 0) → ℂ,
          complexGibbsWeight N g
            (Fin.append Fin.elim0 u ∘ Fin.cast (Nat.add_sub_of_le (Nat.zero_le N)).symm)
          ∂configAreaMeasure (N - 0)) =
        complexPartitionFun N g := by
    rw [complexPartitionFun_def]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    apply congrArg (complexGibbsWeight N g); ext j
    have hj : Fin.cast (Nat.add_sub_of_le (Nat.zero_le N)).symm j = Fin.natAdd 0 j :=
      Fin.ext (by simp)
    rw [Function.comp_apply, hj, Fin.append_right]
  rw [hint_eq, Matrix.det_isEmpty, mul_one, Nat.sub_zero] at h0
  have hreal :
      (∏ m ∈ Finset.range N, (planarMoment N g m)⁻¹) * complexPartitionFun N g =
        (N.factorial : ℝ) := by
    exact_mod_cast h0
  have hprod_ne : (∏ m ∈ Finset.range N, planarMoment N g m) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m hm ↦ h.planarMoment_ne_zero (Finset.mem_range.mp hm)
  rw [Finset.prod_inv_distrib] at hreal
  calc
    complexPartitionFun N g =
        (∏ m ∈ Finset.range N, planarMoment N g m) *
          ((∏ m ∈ Finset.range N, planarMoment N g m)⁻¹ * complexPartitionFun N g) := by
      field_simp [hprod_ne]
    _ = (N.factorial : ℝ) * ∏ m ∈ Finset.range N, planarMoment N g m := by
      rw [hreal, mul_comm]

/-- Strict positivity of the complex ($\beta = 2$) partition function $Z_N^{(2)} > 0$. -/
theorem complexPartitionFun_pos {N : ℕ} {g : ℝ → EReal} (h : HasFiniteMoments N N g) :
    0 < complexPartitionFun N g := by
  rw [complexPartitionFun_eq h]
  exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos N))
    (Finset.prod_pos fun j hj ↦ h.planarMoment_pos (Finset.mem_range.mp hj))

/-- Under `HasFiniteMoments N N g`, `complexCoulombMeasure N g` is a probability measure. -/
theorem isProbabilityMeasure_complexCoulombMeasure {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N N g) : IsProbabilityMeasure (complexCoulombMeasure N g) := by
  rw [isProbabilityMeasure_iff, complexCoulombMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hZpos := complexPartitionFun_pos h
  have hint : Integrable (fun z ↦ complexGibbsWeight N g z / complexPartitionFun N g)
      (configAreaMeasure N) := (integrable_complexGibbsWeight h).div_const _
  have hnn : 0 ≤ᵐ[configAreaMeasure N] fun z ↦
      complexGibbsWeight N g z / complexPartitionFun N g :=
    ae_of_all _ fun z ↦ div_nonneg (complexGibbsWeight_nonneg N g z) hZpos.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_div, ← complexPartitionFun_def,
    div_self hZpos.ne', ENNReal.ofReal_one]

/-- Integration against `complexCoulombMeasure N g` in terms of `configAreaMeasure N`. -/
theorem integral_complexCoulombMeasure {N : ℕ} {g : ℝ → EReal} (h : HasFiniteMoments N N g)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : (Fin N → ℂ) → E) :
    ∫ z, f z ∂complexCoulombMeasure N g =
      ∫ z, (complexGibbsWeight N g z / complexPartitionFun N g) • f z ∂configAreaMeasure N := by
  rw [complexCoulombMeasure_def]
  have hg : Measurable g := ((hasFiniteMoments_iff N N g).mp h).1
  have hmeas : Measurable fun z : Fin N → ℂ ↦
      ENNReal.ofReal (complexGibbsWeight N g z / complexPartitionFun N g) :=
    ENNReal.measurable_ofReal.comp ((measurable_complexGibbsWeight hg).div_const _)
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hZpos := complexPartitionFun_pos h
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (complexGibbsWeight_nonneg N g z) hZpos.le)]

/-- Closed evaluation of the symplectic ($\beta = 4$) partition function:
$Z_N^{(4)} = N! \prod_{k=0}^{N-1} s_k$ (`\eqref{Z sympl}`). -/
theorem symplecticPartitionFun_eq {N : ℕ} {g : ℝ → EReal} (h : HasFiniteMoments N (2 * N) g) :
    symplecticPartitionFun N g = (N.factorial : ℝ) * ∏ k ∈ Finset.range N, skewNorm N g k := by
  have h0 := integral_symplecticGibbsWeight_append_eval h (Nat.zero_le N) Fin.elim0
  have hint_eq :
      (∫ u : Fin (N - 0) → ℂ,
          symplecticGibbsWeight N g
            (Fin.append Fin.elim0 u ∘ Fin.cast (Nat.add_sub_of_le (Nat.zero_le N)).symm)
          ∂configAreaMeasure (N - 0)) =
        symplecticPartitionFun N g := by
    rw [symplecticPartitionFun_def]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    apply congrArg (symplecticGibbsWeight N g); ext j
    have hj : Fin.cast (Nat.add_sub_of_le (Nat.zero_le N)).symm j = Fin.natAdd 0 j :=
      Fin.ext (by simp)
    rw [Function.comp_apply, hj, Fin.append_right]
  rw [hint_eq, Fin.prod_univ_zero, one_mul, Matrix.IsAlternating.pfaffian_zero, mul_one,
    Nat.sub_zero] at h0
  have hreal :
      (∏ m ∈ Finset.range N, (skewNorm N g m)⁻¹) * symplecticPartitionFun N g =
        (N.factorial : ℝ) := by
    exact_mod_cast h0
  have hprod_ne : (∏ m ∈ Finset.range N, skewNorm N g m) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m hm ↦ by
      have hmN := Finset.mem_range.mp hm
      rw [skewNorm_def]
      exact (mul_pos zero_lt_two (h.planarMoment_pos (by omega))).ne'
  rw [Finset.prod_inv_distrib] at hreal
  calc
    symplecticPartitionFun N g =
        (∏ m ∈ Finset.range N, skewNorm N g m) *
          ((∏ m ∈ Finset.range N, skewNorm N g m)⁻¹ * symplecticPartitionFun N g) := by
      field_simp [hprod_ne]
    _ = (N.factorial : ℝ) * ∏ m ∈ Finset.range N, skewNorm N g m := by
      rw [hreal, mul_comm]

/-- Strict positivity of the symplectic ($\beta = 4$) partition function $Z_N^{(4)} > 0$. -/
theorem symplecticPartitionFun_pos {N : ℕ} {g : ℝ → EReal} (h : HasFiniteMoments N (2 * N) g) :
    0 < symplecticPartitionFun N g := by
  rw [symplecticPartitionFun_eq h]
  refine mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos N)) (Finset.prod_pos fun k hk ↦ ?_)
  have hkN := Finset.mem_range.mp hk
  rw [skewNorm_def]
  exact mul_pos zero_lt_two (h.planarMoment_pos (by omega))

/-- Under `HasFiniteMoments N (2 * N) g`, `symplecticCoulombMeasure N g` is a probability
measure. -/
theorem isProbabilityMeasure_symplecticCoulombMeasure {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) : IsProbabilityMeasure (symplecticCoulombMeasure N g) := by
  rw [isProbabilityMeasure_iff, symplecticCoulombMeasure_def,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hZpos := symplecticPartitionFun_pos h
  have hint : Integrable (fun z ↦ symplecticGibbsWeight N g z / symplecticPartitionFun N g)
      (configAreaMeasure N) := (integrable_symplecticGibbsWeight h).div_const _
  have hnn : 0 ≤ᵐ[configAreaMeasure N] fun z ↦
      symplecticGibbsWeight N g z / symplecticPartitionFun N g :=
    ae_of_all _ fun z ↦ div_nonneg (symplecticGibbsWeight_nonneg N g z) hZpos.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_div, ← symplecticPartitionFun_def,
    div_self hZpos.ne', ENNReal.ofReal_one]

/-- Integration against `symplecticCoulombMeasure N g` in terms of `configAreaMeasure N`. -/
theorem integral_symplecticCoulombMeasure {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin N → ℂ) → E) :
    ∫ z, f z ∂symplecticCoulombMeasure N g =
      ∫ z, (symplecticGibbsWeight N g z / symplecticPartitionFun N g) • f z
        ∂configAreaMeasure N := by
  rw [symplecticCoulombMeasure_def]
  have hg : Measurable g := ((hasFiniteMoments_iff N (2 * N) g).mp h).1
  have hmeas : Measurable fun z : Fin N → ℂ ↦
      ENNReal.ofReal (symplecticGibbsWeight N g z / symplecticPartitionFun N g) :=
    ENNReal.measurable_ofReal.comp ((measurable_symplecticGibbsWeight hg).div_const _)
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hZpos := symplecticPartitionFun_pos h
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (symplecticGibbsWeight_nonneg N g z) hZpos.le)]

/-! ### 3. Marginal $k$-point correlation functions and determinantal/Pfaffian structures -/

/-- Marginal $k$-point correlation function $R_{N,k}^{(2)}(z_1, \dots, z_k)$ of the planar complex
($\beta = 2$) Coulomb gas ensemble (`\eqref{RNk beta}`), equal to $0$ when $k > N$. -/
def complexCorrFun (N k : ℕ) (g : ℝ → EReal) (z : Fin k → ℂ) : ℝ :=
  if hk : k ≤ N then
    ((N.factorial : ℝ) / ((N - k).factorial : ℝ)) *
      ∫ u : Fin (N - k) → ℂ,
        complexGibbsWeight N g (Fin.append z u ∘ Fin.cast (Nat.add_sub_of_le hk).symm) /
          complexPartitionFun N g
        ∂configAreaMeasure (N - k)
  else 0

theorem complexCorrFun_def (N k : ℕ) (g : ℝ → EReal) (z : Fin k → ℂ) :
    complexCorrFun N k g z =
      if hk : k ≤ N then
        ((N.factorial : ℝ) / ((N - k).factorial : ℝ)) *
          ∫ u : Fin (N - k) → ℂ,
            complexGibbsWeight N g (Fin.append z u ∘ Fin.cast (Nat.add_sub_of_le hk).symm) /
              complexPartitionFun N g
            ∂configAreaMeasure (N - k)
      else 0 := by rfl

theorem complexCorrFun_of_gt {N k : ℕ} (g : ℝ → EReal) (hk : N < k) (z : Fin k → ℂ) :
    complexCorrFun N k g z = 0 := by
  simp [complexCorrFun, not_le.mpr hk]

/-- Nonnegativity of the marginal $k$-point correlation function `complexCorrFun`. -/
theorem complexCorrFun_nonneg (N k : ℕ) (g : ℝ → EReal) (z : Fin k → ℂ) :
    0 ≤ complexCorrFun N k g z := by
  rw [complexCorrFun_def]
  split_ifs with hk
  · refine mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (integral_nonneg fun u ↦ div_nonneg (complexGibbsWeight_nonneg N g _) ?_)
    rw [complexPartitionFun_def]
    exact integral_nonneg fun w ↦ complexGibbsWeight_nonneg N g w
  · exact le_rfl

/-- Marginal $k$-point correlation function $R_{N,k}^{(4)}(z_1, \dots, z_k)$ of the planar
symplectic ($\beta = 4$) Coulomb gas ensemble (`\eqref{RNk beta}`), equal to $0$ when $k > N$. -/
def symplecticCorrFun (N k : ℕ) (g : ℝ → EReal) (z : Fin k → ℂ) : ℝ :=
  if hk : k ≤ N then
    ((N.factorial : ℝ) / ((N - k).factorial : ℝ)) *
      ∫ u : Fin (N - k) → ℂ,
        symplecticGibbsWeight N g (Fin.append z u ∘ Fin.cast (Nat.add_sub_of_le hk).symm) /
          symplecticPartitionFun N g
        ∂configAreaMeasure (N - k)
  else 0

theorem symplecticCorrFun_def (N k : ℕ) (g : ℝ → EReal) (z : Fin k → ℂ) :
    symplecticCorrFun N k g z =
      if hk : k ≤ N then
        ((N.factorial : ℝ) / ((N - k).factorial : ℝ)) *
          ∫ u : Fin (N - k) → ℂ,
            symplecticGibbsWeight N g (Fin.append z u ∘ Fin.cast (Nat.add_sub_of_le hk).symm) /
              symplecticPartitionFun N g
            ∂configAreaMeasure (N - k)
      else 0 := by rfl

theorem symplecticCorrFun_of_gt {N k : ℕ} (g : ℝ → EReal) (hk : N < k) (z : Fin k → ℂ) :
    symplecticCorrFun N k g z = 0 := by
  simp [symplecticCorrFun, not_le.mpr hk]

/-- Nonnegativity of the marginal $k$-point correlation function `symplecticCorrFun`. -/
theorem symplecticCorrFun_nonneg (N k : ℕ) (g : ℝ → EReal) (z : Fin k → ℂ) :
    0 ≤ symplecticCorrFun N k g z := by
  rw [symplecticCorrFun_def]
  split_ifs with hk
  · refine mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (integral_nonneg fun u ↦ div_nonneg (symplecticGibbsWeight_nonneg N g _) ?_)
    rw [symplecticPartitionFun_def]
    exact integral_nonneg fun w ↦ symplecticGibbsWeight_nonneg N g w
  · exact le_rfl

/-- Determinantal structure of the planar complex ($\beta = 2$) Coulomb gas: for all $k \le N$,
$R_{N,k}^{(2)}(z_1, \dots, z_k) = \det[K_N(z_i, z_j)]_{i,j=1}^k$ (`\eqref{RNk det}`). -/
theorem complexCorrFun_eq_det {N k : ℕ} {g : ℝ → EReal} (h : HasFiniteMoments N N g)
    (hk : k ≤ N) (z : Fin k → ℂ) :
    (complexCorrFun N k g z : ℂ) =
      (Matrix.of fun i j : Fin k ↦ planarKernel N g (z i) (z j)).det := by
  rw [complexCorrFun_def]
  simp only [hk, ↓reduceDIte]
  rw [integral_div, complexPartitionFun_eq h]
  have heval := integral_complexGibbsWeight_append_eval h hk z
  have hprod_ne : (∏ m ∈ Finset.range N, (planarMoment N g m : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m hm ↦
      Complex.ofReal_ne_zero.mpr (h.planarMoment_ne_zero (Finset.mem_range.mp hm))
  have hfacN : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hfacNk : ((N - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hprod_cast :
      ((∏ m ∈ Finset.range N, (planarMoment N g m)⁻¹ : ℝ) : ℂ) =
        (∏ m ∈ Finset.range N, (planarMoment N g m : ℂ))⁻¹ := by
    push_cast; rw [Finset.prod_inv_distrib]
  rw [hprod_cast] at heval
  push_cast
  calc
    (N.factorial : ℂ) / ((N - k).factorial : ℂ) *
        (((∫ u : Fin (N - k) → ℂ,
            complexGibbsWeight N g (Fin.append z u ∘ Fin.cast (Nat.add_sub_of_le hk).symm)
            ∂configAreaMeasure (N - k) : ℝ) : ℂ) /
          ((N.factorial : ℂ) * ∏ j ∈ Finset.range N, (planarMoment N g j : ℂ)))
      = ((N.factorial : ℂ) / ((N.factorial : ℂ) * ((N - k).factorial : ℂ))) *
          ((∏ j ∈ Finset.range N, (planarMoment N g j : ℂ))⁻¹ *
            ((∫ u : Fin (N - k) → ℂ,
              complexGibbsWeight N g (Fin.append z u ∘ Fin.cast (Nat.add_sub_of_le hk).symm)
              ∂configAreaMeasure (N - k) : ℝ) : ℂ)) := by
        field_simp [hprod_ne, hfacN, hfacNk]
    _ = (Matrix.of fun i j : Fin k ↦ planarKernel N g (z i) (z j)).det := by
        rw [heval]; field_simp [hfacN, hfacNk]

/-- Pfaffian structure of the planar symplectic ($\beta = 4$) Coulomb gas: for all $k \le N$,
$R_{N,k}^{(4)}(z_1, \dots, z_k) = \prod_{j=1}^k (\bar{z}_j - z_j)\,
\mathrm{Pf}[\mathcal{K}_N(z_1, \dots, z_k)]$ (`\eqref{RNk Pfa}`). -/
theorem symplecticCorrFun_eq_pfaffian {N k : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) (hk : k ≤ N) (z : Fin k → ℂ) :
    (symplecticCorrFun N k g z : ℂ) =
      (∏ j : Fin k, (starRingEnd ℂ (z j) - z j)) *
        (isAlternating_symplecticKernelMatrix N g z).pfaffian := by
  rw [symplecticCorrFun_def]
  simp only [hk, ↓reduceDIte]
  rw [integral_div, symplecticPartitionFun_eq h]
  have heval := integral_symplecticGibbsWeight_append_eval h hk z
  have hprod_ne : (∏ m ∈ Finset.range N, (skewNorm N g m : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m hm ↦ by
      have hmN := Finset.mem_range.mp hm
      rw [skewNorm_def]
      exact Complex.ofReal_ne_zero.mpr (mul_pos zero_lt_two (h.planarMoment_pos (by omega))).ne'
  have hfacN : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hfacNk : ((N - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hprod_cast :
      ((∏ m ∈ Finset.range N, (skewNorm N g m)⁻¹ : ℝ) : ℂ) =
        (∏ m ∈ Finset.range N, (skewNorm N g m : ℂ))⁻¹ := by
    push_cast; rw [Finset.prod_inv_distrib]
  rw [hprod_cast] at heval
  push_cast
  calc
    (N.factorial : ℂ) / ((N - k).factorial : ℂ) *
        (((∫ u : Fin (N - k) → ℂ,
            symplecticGibbsWeight N g (Fin.append z u ∘ Fin.cast (Nat.add_sub_of_le hk).symm)
            ∂configAreaMeasure (N - k) : ℝ) : ℂ) /
          ((N.factorial : ℂ) * ∏ k_1 ∈ Finset.range N, (skewNorm N g k_1 : ℂ)))
      = ((N.factorial : ℂ) / ((N.factorial : ℂ) * ((N - k).factorial : ℂ))) *
          ((∏ k_1 ∈ Finset.range N, (skewNorm N g k_1 : ℂ))⁻¹ *
            ((∫ u : Fin (N - k) → ℂ,
              symplecticGibbsWeight N g (Fin.append z u ∘ Fin.cast (Nat.add_sub_of_le hk).symm)
              ∂configAreaMeasure (N - k) : ℝ) : ℂ)) := by
        field_simp [hprod_ne, hfacN, hfacNk]
    _ = (∏ j : Fin k, (starRingEnd ℂ (z j) - z j)) *
          (isAlternating_symplecticKernelMatrix N g z).pfaffian := by
        rw [heval]; field_simp [hfacN, hfacNk]

/-! ### 4. Explicit $1$- and $2$-point formulas and marginal integral identities -/

/-- Complex $1$-point correlation function as the diagonal correlation kernel:
$R_{N,1}^{(2)}(z) = K_N(z, z)$ (`\eqref{ExampleR1R2beta2}`). -/
theorem complexCorrFun_one_coe {N : ℕ} {g : ℝ → EReal} (h : HasFiniteMoments N N g)
    (hN : 1 ≤ N) (z : ℂ) :
    (complexCorrFun N 1 g ![z] : ℂ) = planarKernel N g z z := by
  rw [complexCorrFun_eq_det h hN ![z], Matrix.det_fin_one]
  simp

/-- Explicit real-sum formula for the complex $1$-point correlation function ($N \ge 1$):
$R_{N,1}^{(2)}(z) = e^{-N g(|z|)} \sum_{j=0}^{N-1} \frac{|z|^{2j}}{h_j}$ (`ABEv2.tex`, line 1007).
-/
theorem complexCorrFun_one {N : ℕ} {g : ℝ → EReal} (h : HasFiniteMoments N N g)
    (hN : 1 ≤ N) (z : ℂ) :
    complexCorrFun N 1 g ![z] =
      boltzmannWeight N g z * ∑ j ∈ Finset.range N, ‖z‖ ^ (2 * j) / planarMoment N g j := by
  apply Complex.ofReal_injective
  rw [complexCorrFun_one_coe h hN z, planarKernel_def, mul_self_halfBoltzmannWeight]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.mul_conj', pow_mul]

/-- Explicit $2$-point correlation formula for the complex ($\beta = 2$) ensemble ($N \ge 2$):
$R_{N,2}^{(2)}(z, w) = R_{N,1}^{(2)}(z) R_{N,1}^{(2)}(w) - |K_N(z, w)|^2$
(`\eqref{ExampleR1R2beta2}`). -/
theorem complexCorrFun_two {N : ℕ} {g : ℝ → EReal} (h : HasFiniteMoments N N g)
    (hN : 2 ≤ N) (z w : ℂ) :
    complexCorrFun N 2 g ![z, w] =
      complexCorrFun N 1 g ![z] * complexCorrFun N 1 g ![w] - ‖planarKernel N g z w‖ ^ 2 := by
  apply Complex.ofReal_injective
  have h1 : 1 ≤ N := by omega
  rw [complexCorrFun_eq_det h hN ![z, w], Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [planarKernel_conj_symm N g z w, Complex.mul_conj', ← complexCorrFun_one_coe h h1 z,
    ← complexCorrFun_one_coe h h1 w]
  push_cast; ring

/-- Truncated-covariance kernel identity $R_{N,1}^{(2)}(z) R_{N,1}^{(2)}(w) - R_{N,2}^{(2)}(z, w)
= |K_N(z, w)|^2$, valid for all $N \ge 1$ (including $N = 1$, where $R_{1,2}^{(2)} = 0$). -/
theorem complexCorrFun_one_mul_sub_two {N : ℕ} {g : ℝ → EReal} (h : HasFiniteMoments N N g)
    (hN : 1 ≤ N) (z w : ℂ) :
    complexCorrFun N 1 g ![z] * complexCorrFun N 1 g ![w] - complexCorrFun N 2 g ![z, w] =
      ‖planarKernel N g z w‖ ^ 2 := by
  rcases eq_or_lt_of_le hN with rfl | h2
  · rw [complexCorrFun_of_gt g (by omega : 1 < 2), sub_zero,
      complexCorrFun_one h le_rfl z, complexCorrFun_one h le_rfl w, planarKernel_def]
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_zero, one_div]
    have h0pos : 0 < planarMoment 1 g 0 := h.planarMoment_pos zero_lt_one
    rw [norm_mul, Complex.norm_real, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (halfBoltzmannWeight_nonneg _ _ _)
        (halfBoltzmannWeight_nonneg _ _ _)),
      Real.norm_of_nonneg h0pos.le, mul_pow, mul_pow, sq_halfBoltzmannWeight,
      sq_halfBoltzmannWeight]
    ring
  · rw [complexCorrFun_two h h2 z w]; ring

/-- Explicit $1$-point correlation formula for the symplectic ($\beta = 4$) ensemble ($N \ge 1$):
$R_{N,1}^{(4)}(z) = (\bar{z} - z) e^{-N g(|z|)} \kappa_N(z, \bar{z})$
(`\eqref{ExampleR1R2beta4}`). -/
theorem symplecticCorrFun_one {N : ℕ} {g : ℝ → EReal} (h : HasFiniteMoments N (2 * N) g)
    (hN : 1 ≤ N) (z : ℂ) :
    (symplecticCorrFun N 1 g ![z] : ℂ) =
      (starRingEnd ℂ z - z) * (boltzmannWeight N g z : ℂ) *
        skewPreKernel N g z (starRingEnd ℂ z) := by
  rw [symplecticCorrFun_eq_pfaffian h hN ![z], Fin.prod_univ_one,
    Matrix.IsAlternating.pfaffian_one, symplecticKernelMatrix_apply]
  have h0 : symplecticPairTuple ![z] (0 : Fin (2 * 1)) = z := by
    simpa using symplecticPairTuple_two_mul ![z] 0
  have h1 : symplecticPairTuple ![z] (1 : Fin (2 * 1)) = starRingEnd ℂ z := by
    simpa using symplecticPairTuple_two_mul_add_one ![z] 0
  rw [h0, h1, halfBoltzmannWeight_conj, mul_self_halfBoltzmannWeight]
  simp only [Matrix.cons_val_zero]; ring

/-- Explicit $2$-point correlation formula for the symplectic ($\beta = 4$) ensemble ($N \ge 2$):
$R_{N,2}^{(4)}(z, w) = (\bar{z} - z)(\bar{w} - w) e^{-N(g(|z|) + g(|w|))}
(\kappa_N(z, \bar{z}) \kappa_N(w, \bar{w}) - |\kappa_N(z, w)|^2 + |\kappa_N(z, \bar{w})|^2)$
(`\eqref{ExampleR1R2beta4}`). -/
theorem symplecticCorrFun_two {N : ℕ} {g : ℝ → EReal} (h : HasFiniteMoments N (2 * N) g)
    (hN : 2 ≤ N) (z w : ℂ) :
    (symplecticCorrFun N 2 g ![z, w] : ℂ) =
      (starRingEnd ℂ z - z) * (starRingEnd ℂ w - w) *
        ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) *
        (skewPreKernel N g z (starRingEnd ℂ z) * skewPreKernel N g w (starRingEnd ℂ w) -
          (‖skewPreKernel N g z w‖ ^ 2 : ℂ) +
          (‖skewPreKernel N g z (starRingEnd ℂ w)‖ ^ 2 : ℂ)) := by
  rw [symplecticCorrFun_eq_pfaffian h hN ![z, w], Fin.prod_univ_two,
    Matrix.IsAlternating.pfaffian_two]
  have hp0 : symplecticPairTuple ![z, w] (0 : Fin (2 * 2)) = z := by
    simpa using symplecticPairTuple_two_mul ![z, w] 0
  have hp1 : symplecticPairTuple ![z, w] (1 : Fin (2 * 2)) = starRingEnd ℂ z := by
    simpa using symplecticPairTuple_two_mul_add_one ![z, w] 0
  have hp2 : symplecticPairTuple ![z, w] (2 : Fin (2 * 2)) = w := by
    simpa using symplecticPairTuple_two_mul ![z, w] 1
  have hp3 : symplecticPairTuple ![z, w] (3 : Fin (2 * 2)) = starRingEnd ℂ w := by
    simpa using symplecticPairTuple_two_mul_add_one ![z, w] 1
  simp only [symplecticKernelMatrix_apply, hp0, hp1, hp2, hp3, Matrix.cons_val_zero,
    Matrix.cons_val_one, halfBoltzmannWeight_conj]
  have hbz : (halfBoltzmannWeight N g z : ℂ) * (halfBoltzmannWeight N g z : ℂ) =
      (boltzmannWeight N g z : ℂ) := by
    rw [← Complex.ofReal_mul, mul_self_halfBoltzmannWeight]
  have hbw : (halfBoltzmannWeight N g w : ℂ) * (halfBoltzmannWeight N g w : ℂ) =
      (boltzmannWeight N g w : ℂ) := by
    rw [← Complex.ofReal_mul, mul_self_halfBoltzmannWeight]
  have hn1 : skewPreKernel N g z w * skewPreKernel N g (starRingEnd ℂ z) (starRingEnd ℂ w) =
      (‖skewPreKernel N g z w‖ ^ 2 : ℂ) := by
    rw [← conj_skewPreKernel, Complex.mul_conj']
  have hn2 : skewPreKernel N g z (starRingEnd ℂ w) * skewPreKernel N g (starRingEnd ℂ z) w =
      (‖skewPreKernel N g z (starRingEnd ℂ w)‖ ^ 2 : ℂ) := by
    have hc : skewPreKernel N g (starRingEnd ℂ z) w =
        starRingEnd ℂ (skewPreKernel N g z (starRingEnd ℂ w)) := by
      rw [conj_skewPreKernel, starRingEnd_self_apply]
    rw [hc, Complex.mul_conj']
  push_cast
  linear_combination
    (starRingEnd ℂ z - z) * (starRingEnd ℂ w - w) *
      ((skewPreKernel N g z (starRingEnd ℂ z) * skewPreKernel N g w (starRingEnd ℂ w) -
          (‖skewPreKernel N g z w‖ ^ 2 : ℂ) +
          (‖skewPreKernel N g z (starRingEnd ℂ w)‖ ^ 2 : ℂ)) *
        ((halfBoltzmannWeight N g z : ℂ) ^ 2 * hbw + (boltzmannWeight N g w : ℂ) * hbz) -
      (halfBoltzmannWeight N g z : ℂ) ^ 2 * (halfBoltzmannWeight N g w : ℂ) ^ 2 * hn1 +
      (halfBoltzmannWeight N g z : ℂ) ^ 2 * (halfBoltzmannWeight N g w : ℂ) ^ 2 * hn2)

/-- Truncated-covariance Pfaffian kernel identity
$R_{N,1}^{(4)}(z) R_{N,1}^{(4)}(w) - R_{N,2}^{(4)}(z, w) =
(\bar{z} - z)(\bar{w} - w) e^{-N(g(|z|) + g(|w|))}
(|\kappa_N(z, w)|^2 - |\kappa_N(z, \bar{w})|^2)$, valid for all $N \ge 1$ (including $N = 1$). -/
theorem symplecticCorrFun_one_mul_sub_two {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) (hN : 1 ≤ N) (z w : ℂ) :
    ((symplecticCorrFun N 1 g ![z] * symplecticCorrFun N 1 g ![w] -
        symplecticCorrFun N 2 g ![z, w] : ℝ) : ℂ) =
      (starRingEnd ℂ z - z) * (starRingEnd ℂ w - w) *
        ((boltzmannWeight N g z * boltzmannWeight N g w : ℝ) : ℂ) *
        ((‖skewPreKernel N g z w‖ ^ 2 : ℂ) -
          (‖skewPreKernel N g z (starRingEnd ℂ w)‖ ^ 2 : ℂ)) := by
  push_cast
  rcases eq_or_lt_of_le hN with rfl | h2
  · rw [symplecticCorrFun_of_gt g (by omega : 1 < 2), Complex.ofReal_zero, sub_zero,
      symplecticCorrFun_one h le_rfl z, symplecticCorrFun_one h le_rfl w]
    have hκ (u v : ℂ) : skewPreKernel 1 g u v = (u - v) / (skewNorm 1 g 0 : ℂ) := by
      simp [skewPreKernel_def, skewPreKernelG_def, sub_div]
    have hn1 : (‖skewPreKernel 1 g z w‖ ^ 2 : ℂ) =
        skewPreKernel 1 g z w * skewPreKernel 1 g (starRingEnd ℂ z) (starRingEnd ℂ w) := by
      rw [← conj_skewPreKernel, Complex.mul_conj']
    have hn2 : (‖skewPreKernel 1 g z (starRingEnd ℂ w)‖ ^ 2 : ℂ) =
        skewPreKernel 1 g z (starRingEnd ℂ w) * skewPreKernel 1 g (starRingEnd ℂ z) w := by
      have hc : skewPreKernel 1 g (starRingEnd ℂ z) w =
          starRingEnd ℂ (skewPreKernel 1 g z (starRingEnd ℂ w)) := by
        rw [conj_skewPreKernel, starRingEnd_self_apply]
      rw [hc, Complex.mul_conj']
    rw [hn1, hn2, hκ z (starRingEnd ℂ z), hκ w (starRingEnd ℂ w), hκ z w,
      hκ (starRingEnd ℂ z) (starRingEnd ℂ w), hκ z (starRingEnd ℂ w), hκ (starRingEnd ℂ z) w]
    ring
  · rw [symplecticCorrFun_one h hN z, symplecticCorrFun_one h hN w, symplecticCorrFun_two h h2 z w]
    push_cast; ring

/-- Integrability of the $1$-point correlation function `z ↦ complexCorrFun N 1 g ![z]` on
`planarAreaMeasure` ($N \ge 1$). -/
theorem integrable_complexCorrFun_one {N : ℕ} {g : ℝ → EReal} (h : HasFiniteMoments N N g)
    (hN : 1 ≤ N) :
    Integrable (fun z : ℂ ↦ complexCorrFun N 1 g ![z]) planarAreaMeasure := by
  have hfun (z : ℂ) : (complexCorrFun N 1 g ![z] : ℂ) =
      ∑ j ∈ Finset.range N, (1 / (planarMoment N g j : ℂ)) *
        (z ^ j * (starRingEnd ℂ z) ^ j * (boltzmannWeight N g z : ℂ)) := by
    rw [complexCorrFun_one_coe h hN z, planarKernel_def, mul_self_halfBoltzmannWeight,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow]; ring
  have hintC : Integrable (fun z : ℂ ↦ (complexCorrFun N 1 g ![z] : ℂ)) planarAreaMeasure := by
    simp_rw [hfun]
    refine integrable_finsetSum _ fun j hj ↦ ?_
    have := Finset.mem_range.mp hj
    exact (h.integrable_pow_mul_conj_pow (by omega)).const_mul _
  exact Complex.reCLM.integrable_comp hintC

/-- Normalization identity $\int_{\mathbb{C}} R_{N,1}^{(2)}(w)\,dA(w) = N$ ($N \ge 1$,
`ABEv2.tex`, line 991). -/
theorem integral_complexCorrFun_one {N : ℕ} {g : ℝ → EReal} (h : HasFiniteMoments N N g)
    (hN : 1 ≤ N) :
    ∫ w : ℂ, complexCorrFun N 1 g ![w] ∂planarAreaMeasure = (N : ℝ) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [complexCorrFun_one_coe h hN]
  rw [integral_planarKernel_diag h, Complex.ofReal_natCast]

/-- Integrability of the $1$-point correlation function `z ↦ symplecticCorrFun N 1 g ![z]` on
`planarAreaMeasure` ($N \ge 1$). -/
theorem integrable_symplecticCorrFun_one {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) (hN : 1 ≤ N) :
    Integrable (fun z : ℂ ↦ symplecticCorrFun N 1 g ![z]) planarAreaMeasure := by
  have hpos : ∀ j < 2 * N, 0 < planarMoment N g j := fun j hj ↦ h.planarMoment_pos hj
  have hfun (w : ℂ) : (symplecticCorrFun N 1 g ![w] : ℂ) =
      ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range (k + 1),
        ((skewCoeff N g (2 * k + 1) * skewCoeff N g (2 * l) : ℝ) : ℂ) *
          ((w ^ (2 * k + 1) * (starRingEnd ℂ w) ^ (2 * l + 1) * (boltzmannWeight N g w : ℂ)) -
           (w ^ (2 * k + 2) * (starRingEnd ℂ w) ^ (2 * l) * (boltzmannWeight N g w : ℂ)) -
           (w ^ (2 * l) * (starRingEnd ℂ w) ^ (2 * k + 2) * (boltzmannWeight N g w : ℂ)) +
           (w ^ (2 * l + 1) * (starRingEnd ℂ w) ^ (2 * k + 1) * (boltzmannWeight N g w : ℂ))) := by
    rw [symplecticCorrFun_one h hN w, skewPreKernel_def, skewPreKernelG_eq_double_sum hpos,
      skewPreKernelG_eq_double_sum hpos, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [pow_succ]; ring
  have hintC : Integrable (fun z : ℂ ↦ (symplecticCorrFun N 1 g ![z] : ℂ)) planarAreaMeasure := by
    simp_rw [hfun]
    refine integrable_finsetSum _ fun k hk ↦ integrable_finsetSum _ fun l hl ↦ ?_
    have := Finset.mem_range.mp hk; have := Finset.mem_range.mp hl
    exact ((((h.integrable_pow_mul_conj_pow (by omega)).sub
      (h.integrable_pow_mul_conj_pow (by omega))).sub
      (h.integrable_pow_mul_conj_pow (by omega))).add
      (h.integrable_pow_mul_conj_pow (by omega))).const_mul _
  exact Complex.reCLM.integrable_comp hintC

/-- Normalization identity $\int_{\mathbb{C}} R_{N,1}^{(4)}(w)\,dA(w) = N$ ($N \ge 1$,
`ABEv2.tex`, line 991). -/
theorem integral_symplecticCorrFun_one {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) (hN : 1 ≤ N) :
    ∫ w : ℂ, symplecticCorrFun N 1 g ![w] ∂planarAreaMeasure = (N : ℝ) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [symplecticCorrFun_one h hN]
  rw [integral_skewPreKernel_conj_diag h, Complex.ofReal_natCast]

private theorem integrable_marginal_two_of_append {N : ℕ} (hN : 2 ≤ N)
    (W : (Fin N → ℂ) → ℝ) (Z : ℝ) (z : ℂ)
    (hint : Integrable
      (fun v : Fin (N - 1) → ℂ ↦
        W (Fin.append ![z] v ∘ Fin.cast (Nat.add_sub_of_le (by omega : 1 ≤ N)).symm))
      (configAreaMeasure (N - 1))) :
    Integrable
      (fun w : ℂ ↦
        ((N.factorial : ℝ) / ((N - 2).factorial : ℝ)) *
          ∫ u : Fin (N - 2) → ℂ,
            W (Fin.append ![z, w] u ∘ Fin.cast (Nat.add_sub_of_le hN).symm) / Z
            ∂configAreaMeasure (N - 2))
      planarAreaMeasure := by
  have hcast : (N - 2) + 1 = N - 1 := by omega
  let ec : (Fin (N - 1) → ℂ) ≃ᵐ (Fin ((N - 2) + 1) → ℂ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) (finCongr hcast.symm)
  have hmp_c : MeasurePreserving ec (configAreaMeasure (N - 1))
      (configAreaMeasure ((N - 2) + 1)) := by
    rw [configAreaMeasure_def, configAreaMeasure_def]
    exact MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Fin ((N - 2) + 1) ↦ planarAreaMeasure) (finCongr hcast.symm)
  let es := MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((N - 2) + 1) ↦ ℂ) 0
  have hmp_s : MeasurePreserving es (configAreaMeasure ((N - 2) + 1))
      (planarAreaMeasure.prod (configAreaMeasure (N - 2))) := by
    rw [configAreaMeasure_def, configAreaMeasure_def]
    exact MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin ((N - 2) + 1) ↦ planarAreaMeasure) 0
  let e := ec.trans es
  have hmp : MeasurePreserving e (configAreaMeasure (N - 1))
      (planarAreaMeasure.prod (configAreaMeasure (N - 2))) := hmp_s.comp hmp_c
  let F : (Fin (N - 1) → ℂ) → ℝ := fun v ↦
    W (Fin.append ![z] v ∘ Fin.cast (Nat.add_sub_of_le (by omega : 1 ≤ N)).symm) / Z
  have hint_prod : Integrable (F ∘ e.symm)
      (planarAreaMeasure.prod (configAreaMeasure (N - 2))) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr (hint.div_const Z)
  have hfun (w : ℂ) (u : Fin (N - 2) → ℂ) :
      (F ∘ e.symm) (w, u) =
        W (Fin.append ![z, w] u ∘ Fin.cast (Nat.add_sub_of_le hN).symm) / Z := by
    dsimp only [F, Function.comp_apply, e, MeasurableEquiv.trans_symm,
      MeasurableEquiv.trans_apply]
    congr 1; apply congrArg W; ext j
    have hj := j.isLt
    have hes : es.symm (w, u) = Fin.cons (α := fun _ ↦ ℂ) w u := by
      simp [es, MeasurableEquiv.piFinSuccAbove_symm_apply]
    rw [Function.comp_apply, Function.comp_apply, MeasurableEquiv.trans_apply, hes]
    by_cases hj0 : j.1 = 0
    · have h1 : Fin.cast (Nat.add_sub_of_le (by omega : 1 ≤ N)).symm j =
          Fin.castAdd (N - 1) 0 := Fin.ext hj0
      have h2 : Fin.cast (Nat.add_sub_of_le hN).symm j =
          Fin.castAdd (N - 2) 0 := Fin.ext hj0
      rw [h1, h2, Fin.append_left, Fin.append_left]
      rfl
    · by_cases hj1 : j.1 = 1
      · have h1 : Fin.cast (Nat.add_sub_of_le (by omega : 1 ≤ N)).symm j =
            Fin.natAdd 1 ⟨0, by omega⟩ := Fin.ext hj1
        have h2 : Fin.cast (Nat.add_sub_of_le hN).symm j =
            Fin.castAdd (N - 2) 1 := Fin.ext hj1
        rw [h1, h2, Fin.append_right, Fin.append_left]
        have h3 : ec.symm (Fin.cons (α := fun _ ↦ ℂ) w u) ⟨0, by omega⟩ = w := by
          simp [ec, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
        rw [h3]; rfl
      · let r : Fin (N - 2) := ⟨j.1 - 2, by omega⟩
        have h1 : Fin.cast (Nat.add_sub_of_le (by omega : 1 ≤ N)).symm j =
            Fin.natAdd 1 ⟨r.1 + 1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
        have h2 : Fin.cast (Nat.add_sub_of_le hN).symm j =
            Fin.natAdd 2 r := Fin.ext (by dsimp [r]; omega)
        rw [h1, h2, Fin.append_right, Fin.append_right]
        have h3 : ec.symm (Fin.cons (α := fun _ ↦ ℂ) w u) ⟨r.1 + 1, by omega⟩ = u r := by
          suffices Fin.cons (α := fun _ ↦ ℂ) w u ⟨r.1 + 1, by omega⟩ = u r by
            simp [ec, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, this]
          exact Fin.cons_succ (α := fun _ ↦ ℂ) w u r
        rw [h3]
  have hslice := hint_prod.integral_prod_left
  simp_rw [hfun] at hslice
  exact hslice.const_mul _

/-- Integrability of `w ↦ complexCorrFun N 2 g ![z, w]` on `planarAreaMeasure`. -/
theorem integrable_complexCorrFun_two {N : ℕ} {g : ℝ → EReal} (h : HasFiniteMoments N N g)
    (z : ℂ) :
    Integrable (fun w : ℂ ↦ complexCorrFun N 2 g ![z, w]) planarAreaMeasure := by
  by_cases hN : 2 ≤ N
  · have heq (w : ℂ) : complexCorrFun N 2 g ![z, w] =
        ((N.factorial : ℝ) / ((N - 2).factorial : ℝ)) *
          ∫ u : Fin (N - 2) → ℂ,
            complexGibbsWeight N g (Fin.append ![z, w] u ∘ Fin.cast (Nat.add_sub_of_le hN).symm) /
              complexPartitionFun N g
            ∂configAreaMeasure (N - 2) := by
      rw [complexCorrFun_def]; simp [hN]
    simp_rw [heq]
    exact integrable_marginal_two_of_append hN (complexGibbsWeight N g) (complexPartitionFun N g) z
      (integrable_complexGibbsWeight_append h (by omega) ![z])
  · simp_rw [complexCorrFun_of_gt g (not_le.mp hN)]
    exact integrable_zero _ _ _

/-- Marginal reproducing identity $\int_{\mathbb{C}} R_{N,2}^{(2)}(z, w)\,dA(w) =
(N - 1) R_{N,1}^{(2)}(z)$ ($N \ge 2$, `ABEv2.tex`, line 990). -/
theorem integral_complexCorrFun_two {N : ℕ} {g : ℝ → EReal} (h : HasFiniteMoments N N g)
    (hN : 2 ≤ N) (z : ℂ) :
    ∫ w : ℂ, complexCorrFun N 2 g ![z, w] ∂planarAreaMeasure =
      ((N - 1 : ℕ) : ℝ) * complexCorrFun N 1 g ![z] := by
  apply Complex.ofReal_injective
  have h1 : 1 ≤ N := by omega
  rw [← integral_complex_ofReal]
  have hfun (w : ℂ) : (complexCorrFun N 2 g ![z, w] : ℂ) =
      (Matrix.of fun i j : Fin 2 ↦
        planarKernel N g (Fin.snoc (α := fun _ ↦ ℂ) ![z] w i)
          (Fin.snoc (α := fun _ ↦ ℂ) ![z] w j)).det := by
    rw [complexCorrFun_eq_det h hN ![z, w]]
    have hsnoc : Fin.snoc (α := fun _ ↦ ℂ) ![z] w = ![z, w] := by
      ext i; fin_cases i <;> rfl
    rw [hsnoc]
  simp_rw [hfun]
  rw [integral_det_planarKernel_snoc h h1 ![z], ← complexCorrFun_eq_det h h1 ![z]]
  push_cast; rfl

/-- Integrability of `w ↦ symplecticCorrFun N 2 g ![z, w]` on `planarAreaMeasure`. -/
theorem integrable_symplecticCorrFun_two {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) (z : ℂ) :
    Integrable (fun w : ℂ ↦ symplecticCorrFun N 2 g ![z, w]) planarAreaMeasure := by
  by_cases hN : 2 ≤ N
  · have heq (w : ℂ) : symplecticCorrFun N 2 g ![z, w] =
        ((N.factorial : ℝ) / ((N - 2).factorial : ℝ)) *
          ∫ u : Fin (N - 2) → ℂ,
            symplecticGibbsWeight N g
              (Fin.append ![z, w] u ∘ Fin.cast (Nat.add_sub_of_le hN).symm) /
              symplecticPartitionFun N g
            ∂configAreaMeasure (N - 2) := by
      rw [symplecticCorrFun_def]; simp [hN]
    simp_rw [heq]
    exact integrable_marginal_two_of_append hN (symplecticGibbsWeight N g)
      (symplecticPartitionFun N g) z (integrable_symplecticGibbsWeight_append h (by omega) ![z])
  · simp_rw [symplecticCorrFun_of_gt g (not_le.mp hN)]
    exact integrable_zero _ _ _

/-- Marginal reproducing identity $\int_{\mathbb{C}} R_{N,2}^{(4)}(z, w)\,dA(w) =
(N - 1) R_{N,1}^{(4)}(z)$ ($N \ge 2$, `ABEv2.tex`, line 990). -/
theorem integral_symplecticCorrFun_two {N : ℕ} {g : ℝ → EReal}
    (h : HasFiniteMoments N (2 * N) g) (hN : 2 ≤ N) (z : ℂ) :
    ∫ w : ℂ, symplecticCorrFun N 2 g ![z, w] ∂planarAreaMeasure =
      ((N - 1 : ℕ) : ℝ) * symplecticCorrFun N 1 g ![z] := by
  apply Complex.ofReal_injective
  have h1 : 1 ≤ N := by omega
  rw [← integral_complex_ofReal]
  have hfun (w : ℂ) : (symplecticCorrFun N 2 g ![z, w] : ℂ) =
      (starRingEnd ℂ z - z) *
        ((starRingEnd ℂ w - w) *
          (isAlternating_symplecticKernelMatrix N g
            (Fin.snoc (α := fun _ ↦ ℂ) ![z] w)).pfaffian) := by
    rw [symplecticCorrFun_eq_pfaffian h hN ![z, w], Fin.prod_univ_two]
    have hsnoc : Fin.snoc (α := fun _ ↦ ℂ) ![z] w = ![z, w] := by
      ext i; fin_cases i <;> rfl
    rw [hsnoc]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  simp_rw [hfun]
  rw [integral_const_mul, integral_pfaffian_symplecticKernelMatrix_snoc h h1 ![z]]
  have h1_pf : (symplecticCorrFun N 1 g ![z] : ℂ) =
      (starRingEnd ℂ z - z) * (isAlternating_symplecticKernelMatrix N g ![z]).pfaffian := by
    rw [symplecticCorrFun_eq_pfaffian h h1 ![z], Fin.prod_univ_one]
    simp
  push_cast; rw [h1_pf]; ring

end Papers.arxiv_2206_08815
