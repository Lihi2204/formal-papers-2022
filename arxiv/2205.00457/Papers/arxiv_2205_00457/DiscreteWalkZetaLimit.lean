module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Ide, Takashi Komatsu, Norio Konno,
   Iwao Sato, "Metzler/Zeta Correspondence", arXiv:2205.00457, https://arxiv.org/abs/2205.00457,
   DOI: https://doi.org/10.1016/j.disc.2023.113418. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2205_00457.DiscreteWalkZeta

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Torus Integral Limit and Small-`|u|` Principal-Logarithm Formula (Theorem 2)

This module completes the formalization of Section 3 (`main.tex:294–308`) of Ide, Komatsu, Konno,
and Sato, *Metzler/Zeta Correspondence* (`arXiv:2205.00457`), establishing:

1. **Fourier block norm bounds and small-`|u|` principal-logarithm validity**:
   every entry of $\widehat{M}_A(\mathbf{w})$ has modulus $\|A_{a,b}\|$, so for sufficiently small
   $|u|$ the characteristic determinant $\det F(\mathbf{w}, u)$ stays inside the unit disk around
   $1$ (hence in the open right half-plane with $|\arg \det F(\mathbf{w}, u)| < \pi/2$), yielding
   principal-logarithm validity of the finite-$N$ formula.
2. **Uniform torus Riemann-sum convergence and Theorem 2 $N \to \infty$ limit**:
   for $d \ge 1$, whenever $\det F(\theta, u) \neq 0$ on $[0, 2\pi]^d$, the principal $N^d$-th root
   $\overline{\zeta}(A, T^d_N, u)^{-1}$ converges to the positive real limit
   $\exp\!\left(\int_{[0, 2\pi)^d} \ln \|\det F(\Theta^{(d)}, u)\| \,
   d\Theta^{(d)}_{\mathrm{unif}}\right)$;
   when $\det F(\theta, u) \in \mathbb{C} \setminus (-\infty, 0]$ on $[0, 2\pi]^d$, this coincides
   with $\exp\!\left(\int_{[0, 2\pi)^d} \log \det F(\Theta^{(d)}, u) \,
   d\Theta^{(d)}_{\mathrm{unif}}\right)$
   if and only if $\int_{[0, 2\pi)^d} \arg \det F(\theta, u) \, d\theta = 0$ (which holds
   automatically when $\det F(\theta, u) \in \mathbb{R}_{>0}$, and fails on the Pauli-$X$ unitary
   quantum walk coin at $u = (1 + i)/2$).

## Main declarations

- `norm_fourierWalkBlock_apply`, `norm_det_one_sub_sub_one_le`,
  `norm_det_fourierCharMatrix_sub_one_le`: uniform entrywise and determinant perturbation bounds.
- `theorem2_finite_log_of_small_norm`, `theorem2_finite_log_of_real_det_small_norm`:
  small-`|u|` corollaries of the finite-$N$ logarithm formula.
- `torusCube`, `torusHalfOpenCube`, `torusUniformIntegral`,
  `riemannSum_tendsto_torusUniformIntegral`: multidimensional Riemann-sum convergence on
  $[0, 2\pi)^d$.
- `exp_neg_unguardedLogZetaInv_tendsto`, `walkZetaInv_tendsto_exp_re`,
  `walkZetaInv_tendsto_exp_re_pnat`: unconditional $N \to \infty$ limits of the exponentiated
  Riemann sum and of $\overline{\zeta}(A, T^d_N, u)^{-1}$.
- `theorem2_torus_integral_limit`, `theorem2_torus_integral_limit_pnat`,
  `theorem2_torus_integral_limit_iff`, `theorem2_torus_integral_limit_of_real_re_pos`: the sharp
  $N \to \infty$ uniform torus integral limit of Theorem 2.
- `swapCoin`, `swapCoin_isQuantumWalkCoin`, `erratum1_limit_branch_monodromy_counterexample`:
  unitary quantum walk counterexample showing branch monodromy in the $N \to \infty$ limit.

## Source correspondence

- `main.tex`, Section 3 (lines 294–308).
-/

@[expose] public section

namespace Papers.arxiv_2205_00457

open Filter MeasureTheory Set
open scoped Matrix Topology

/-! ### 1. Fourier Block Norm Bounds and Small-`|u|` Principal-Logarithm Corollaries -/

private lemma fourierWalkBlock_apply (d : ℕ) (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ)
    (w : Fin d → ℝ) (a b : Fin (2 * d)) :
    fourierWalkBlock d A w a b =
      ∑ j : Fin d,
        (Complex.exp (Complex.I * (w j : ℂ)) * (coinProj d (evenCoinIdx d j) * A) a b +
          Complex.exp (-Complex.I * (w j : ℂ)) * (coinProj d (oddCoinIdx d j) * A) a b) := by
  change (∑ j : Fin d,
    (Complex.exp (Complex.I * (w j : ℂ)) • (coinProj d (evenCoinIdx d j) * A) +
      Complex.exp (-Complex.I * (w j : ℂ)) • (coinProj d (oddCoinIdx d j) * A))) a b = _
  simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

private lemma fourierCharMatrix_apply (d : ℕ) (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ)
    (w : Fin d → ℝ) (u : ℂ) (a b : Fin (2 * d)) :
    fourierCharMatrix d A w u a b =
      (1 : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) a b - u * fourierWalkBlock d A w a b :=
  rfl

private lemma evenCoinIdx_val (d : ℕ) (j : Fin d) : (evenCoinIdx d j).1 = 2 * j.1 := rfl

private lemma oddCoinIdx_val (d : ℕ) (j : Fin d) : (oddCoinIdx d j).1 = 2 * j.1 + 1 := rfl

private lemma fourierFreq_apply (d N : ℕ) (k : Fin d → Fin N) (j : Fin d) :
    fourierFreq d N k j = 2 * Real.pi * ((k j).1 : ℝ) / (N : ℝ) :=
  rfl

private lemma unguardedLogZetaInv_def (d N : ℕ)
    (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) (u : ℂ) :
    unguardedLogZetaInv d N A u =
      -((1 : ℂ) / (N : ℂ) ^ d) *
        ∑ k : Fin d → Fin N, Complex.log (fourierCharMatrix d A (fourierFreq d N k) u).det :=
  rfl

/-- Every entry $(a, b)$ of the Fourier walk block $\widehat{M}_A(\mathbf{w})$ has modulus equal
to $\|A_{a,b}\|$, uniformly in $\mathbf{w} \in \mathbb{R}^d$. -/
theorem norm_fourierWalkBlock_apply (d : ℕ) (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ)
    (w : Fin d → ℝ) (a b : Fin (2 * d)) :
    ‖fourierWalkBlock d A w a b‖ = ‖A a b‖ := by
  have heval :
      fourierWalkBlock d A w a b =
        (if a.1 % 2 = 0 then
          Complex.exp (Complex.I * (w ⟨a.1 / 2, by omega⟩ : ℂ))
        else
          Complex.exp (-Complex.I * (w ⟨a.1 / 2, by omega⟩ : ℂ))) * A a b := by
    rw [fourierWalkBlock_apply]
    simp only [coinProj_mul_apply]
    by_cases hpar : a.1 % 2 = 0
    · let j₀ : Fin d := ⟨a.1 / 2, by omega⟩
      have ha_eq : a = evenCoinIdx d j₀ := by
        ext
        rw [evenCoinIdx_val]
        dsimp only [j₀]
        omega
      rw [ite_eq_left hpar, Finset.sum_eq_single j₀]
      · simp only [ha_eq, ↓reduceIte, evenCoinIdx_ne_oddCoinIdx, mul_zero, add_zero]
        have hj_eq : (⟨(evenCoinIdx d j₀).1 / 2, by omega⟩ : Fin d) = j₀ := by
          ext
          have hv := evenCoinIdx_val d j₀
          dsimp only
          omega
        rw [hj_eq]
      · intro j _ hne
        have hne_ev : a ≠ evenCoinIdx d j := fun h ↦
          hne (evenCoinIdx_injective d (h.symm.trans ha_eq))
        have hne_od : a ≠ oddCoinIdx d j := by
          rw [ha_eq]
          exact evenCoinIdx_ne_oddCoinIdx d j₀ j
        simp [hne_ev, hne_od]
      · intro hj₀
        exact absurd (Finset.mem_univ j₀) hj₀
    · let j₀ : Fin d := ⟨a.1 / 2, by omega⟩
      have ha_eq : a = oddCoinIdx d j₀ := by
        ext
        rw [oddCoinIdx_val]
        dsimp only [j₀]
        omega
      rw [ite_eq_right hpar, Finset.sum_eq_single j₀]
      · simp only [ha_eq, (evenCoinIdx_ne_oddCoinIdx d j₀ j₀).symm, ↓reduceIte, mul_zero, zero_add]
        have hj_eq : (⟨(oddCoinIdx d j₀).1 / 2, by omega⟩ : Fin d) = j₀ := by
          ext
          have hv := oddCoinIdx_val d j₀
          dsimp only
          omega
        rw [hj_eq]
      · intro j _ hne
        have hne_ev : a ≠ evenCoinIdx d j := by
          rw [ha_eq]
          exact (evenCoinIdx_ne_oddCoinIdx d j j₀).symm
        have hne_od : a ≠ oddCoinIdx d j := fun h ↦
          hne (oddCoinIdx_injective d (h.symm.trans ha_eq))
        simp [hne_ev, hne_od]
      · intro hj₀
        exact absurd (Finset.mem_univ j₀) hj₀
  rw [heval, norm_mul]
  have hunit :
      ‖if a.1 % 2 = 0 then
          Complex.exp (Complex.I * (w ⟨a.1 / 2, by omega⟩ : ℂ))
        else
          Complex.exp (-Complex.I * (w ⟨a.1 / 2, by omega⟩ : ℂ))‖ = 1 := by
    split_ifs
    · exact Complex.norm_exp_I_mul_ofReal _
    · have hneg : -Complex.I * (w ⟨a.1 / 2, by omega⟩ : ℂ) =
          Complex.I * ((-w ⟨a.1 / 2, by omega⟩ : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hneg]
      exact Complex.norm_exp_I_mul_ofReal _
  rw [hunit, one_mul]

/-- Entrywise bound on $u \widehat{M}_A(\mathbf{w})$ in terms of $\|u\|$ and the $L^1$ entry sum
of $A$. -/
theorem norm_smul_fourierWalkBlock_apply_le (d : ℕ) (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ)
    (w : Fin d → ℝ) (u : ℂ) (a b : Fin (2 * d)) :
    ‖(u • fourierWalkBlock d A w) a b‖ ≤ ‖u‖ * ∑ i : Fin (2 * d), ∑ j : Fin (2 * d), ‖A i j‖ := by
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_fourierWalkBlock_apply]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg u)
  have h1 : ‖A a b‖ ≤ ∑ j : Fin (2 * d), ‖A a j‖ :=
    Finset.single_le_sum (fun j _ ↦ norm_nonneg (A a j)) (Finset.mem_univ b)
  have h2 : ∑ j : Fin (2 * d), ‖A a j‖ ≤ ∑ i : Fin (2 * d), ∑ j : Fin (2 * d), ‖A i j‖ :=
    Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg (A i j))
      (Finset.mem_univ a)
  exact h1.trans h2

/-- Entrywise bound on $u \widehat{M}_A(\mathbf{w})$ in terms of $\|u\|$ and the $L^\infty$
operator norm of $A$. -/
theorem norm_smul_fourierWalkBlock_apply_le_opNorm (d : ℕ)
    (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) (w : Fin d → ℝ) (u : ℂ) (a b : Fin (2 * d)) :
    ‖(u • fourierWalkBlock d A w) a b‖ ≤
      ‖u‖ * (open scoped Matrix.Norms.Operator in ‖A‖) := by
  open scoped Matrix.Norms.Operator in
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_fourierWalkBlock_apply]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg u)
  have h1 : ‖A a b‖ ≤ ∑ j : Fin (2 * d), ‖A a j‖ :=
    Finset.single_le_sum (fun j _ ↦ norm_nonneg (A a j)) (Finset.mem_univ b)
  rw [Matrix.linfty_opNorm_def]
  have hrow : ∑ j : Fin (2 * d), ‖A a j‖ = ((∑ j : Fin (2 * d), ‖A a j‖₊ : NNReal) : ℝ) := by
    rw [NNReal.coe_sum]
    rfl
  rw [hrow] at h1
  exact h1.trans (NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun i : Fin (2 * d) ↦ ∑ j : Fin (2 * d), ‖A i j‖₊) (Finset.mem_univ a)))

private lemma norm_prod_one_sub_sub_one_le {ι : Type*} (s : Finset ι)
    (f : ι → ℂ) {ε : ℝ} (hε : 0 ≤ ε) (hf : ∀ i ∈ s, ‖f i‖ ≤ ε) :
    ‖(∏ i ∈ s, (1 - f i)) - 1‖ ≤ (1 + ε) ^ s.card - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hfa : ‖f a‖ ≤ ε := hf a (Finset.mem_insert_self a s)
    have h1fa : ‖1 - f a‖ ≤ 1 + ε := by
      calc ‖1 - f a‖ ≤ ‖(1 : ℂ)‖ + ‖f a‖ := norm_sub_le _ _
        _ = 1 + ‖f a‖ := by simp
        _ ≤ 1 + ε := by linarith
    have ih' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hid : (1 - f a) * (∏ i ∈ s, (1 - f i)) - 1 =
        (1 - f a) * ((∏ i ∈ s, (1 - f i)) - 1) - f a := by ring
    rw [hid]
    calc ‖(1 - f a) * ((∏ i ∈ s, (1 - f i)) - 1) - f a‖
        ≤ ‖(1 - f a) * ((∏ i ∈ s, (1 - f i)) - 1)‖ + ‖f a‖ := norm_sub_le _ _
      _ = ‖1 - f a‖ * ‖(∏ i ∈ s, (1 - f i)) - 1‖ + ‖f a‖ := by rw [norm_mul]
      _ ≤ (1 + ε) * ((1 + ε) ^ s.card - 1) + ε := by gcongr
      _ = (1 + ε) ^ (s.card + 1) - 1 := by ring

/-- Quantitative perturbation bound for $\det(I_n - M) - 1$ when every entry of $M$ has modulus at
most $\varepsilon \ge 0$. -/
theorem norm_det_one_sub_sub_one_le {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) {ε : ℝ} (hε : 0 ≤ ε) (hM : ∀ i j : n, ‖M i j‖ ≤ ε) :
    ‖((1 : Matrix n n ℂ) - M).det - 1‖ ≤
      ((Fintype.card n).factorial : ℝ) * ((1 + ε) ^ Fintype.card n - 1) := by
  rw [Matrix.det_apply]
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Equiv.Perm n))
    (fun σ : Equiv.Perm n ↦
      Equiv.Perm.sign σ • ∏ i : n, ((1 : Matrix n n ℂ) - M) (σ i) i)
    (Finset.mem_univ (1 : Equiv.Perm n))
  rw [← hsplit, add_sub_right_comm]
  have h1term :
      (Equiv.Perm.sign (1 : Equiv.Perm n) •
        ∏ i : n, ((1 : Matrix n n ℂ) - M) ((1 : Equiv.Perm n) i) i) - 1 =
      (∏ i : n, (1 - M i i)) - 1 := by
    simp
  rw [h1term]
  have hdiag_bound : ‖(∏ i : n, (1 - M i i)) - 1‖ ≤ (1 + ε) ^ Fintype.card n - 1 := by
    simpa using norm_prod_one_sub_sub_one_le Finset.univ (fun i ↦ M i i) hε fun i _ ↦ hM i i
  have hoff_bound :
      ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm n)).erase 1,
        ‖Equiv.Perm.sign σ • ∏ i : n, ((1 : Matrix n n ℂ) - M) (σ i) i‖ ≤
          (1 + ε) ^ Fintype.card n - 1 := by
    intro σ hσ
    have hσ1 : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
    have hne_fn : (σ : n → n) ≠ id := fun h ↦ hσ1 (DFunLike.ext' h)
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne_fn
    have hsign : ‖Equiv.Perm.sign σ • ∏ i : n, ((1 : Matrix n n ℂ) - M) (σ i) i‖ =
        ∏ i : n, ‖((1 : Matrix n n ℂ) - M) (σ i) i‖ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
      · simp [h1, norm_prod]
      · simp [hm1, Units.smul_def, norm_prod]
    rw [hsign]
    have hcard_pos : 0 < Fintype.card n := Fintype.card_pos_iff.mpr ⟨i₀⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hcard_pos.ne'
    have hprod_erase :
        ∏ i : n, ‖((1 : Matrix n n ℂ) - M) (σ i) i‖ =
          ‖((1 : Matrix n n ℂ) - M) (σ i₀) i₀‖ *
            ∏ i ∈ Finset.univ.erase i₀, ‖((1 : Matrix n n ℂ) - M) (σ i) i‖ :=
      (Finset.mul_prod_erase Finset.univ
        (fun i ↦ ‖((1 : Matrix n n ℂ) - M) (σ i) i‖) (Finset.mem_univ i₀)).symm
    have hi₀_le : ‖((1 : Matrix n n ℂ) - M) (σ i₀) i₀‖ ≤ ε := by
      have h10 : (1 : Matrix n n ℂ) (σ i₀) i₀ = 0 := Matrix.one_apply_ne hi₀
      rw [Matrix.sub_apply, h10, zero_sub, norm_neg]
      exact hM (σ i₀) i₀
    have hrest_le :
        ∏ i ∈ Finset.univ.erase i₀, ‖((1 : Matrix n n ℂ) - M) (σ i) i‖ ≤
          (1 + ε) ^ m := by
      have hcard_erase : (Finset.univ.erase i₀).card = m := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, hm]
        omega
      calc ∏ i ∈ Finset.univ.erase i₀, ‖((1 : Matrix n n ℂ) - M) (σ i) i‖
          ≤ ∏ _i ∈ Finset.univ.erase i₀, (1 + ε) := by
            gcongr with i _
            calc ‖((1 : Matrix n n ℂ) - M) (σ i) i‖
                ≤ ‖(1 : Matrix n n ℂ) (σ i) i‖ + ‖M (σ i) i‖ := norm_sub_le _ _
              _ ≤ 1 + ε := by
                  have h1 : ‖(1 : Matrix n n ℂ) (σ i) i‖ ≤ 1 := by
                    by_cases h : σ i = i
                    · rw [h, Matrix.one_apply_eq]
                      norm_num
                    · rw [Matrix.one_apply_ne h]
                      norm_num
                  linarith [hM (σ i) i]
        _ = (1 + ε) ^ m := by rw [Finset.prod_const, hcard_erase]
    have hpow_ge : ε * (1 + ε) ^ m ≤ (1 + ε) ^ Fintype.card n - 1 := by
      rw [hm]
      have h1 : (1 : ℝ) ≤ (1 + ε) ^ m := one_le_pow₀ (by linarith)
      calc ε * (1 + ε) ^ m
          = (1 + ε) ^ (m + 1) - (1 + ε) ^ m := by ring
        _ ≤ (1 + ε) ^ (m + 1) - 1 := by linarith
    calc ∏ i : n, ‖((1 : Matrix n n ℂ) - M) (σ i) i‖
        = ‖((1 : Matrix n n ℂ) - M) (σ i₀) i₀‖ *
            ∏ i ∈ Finset.univ.erase i₀, ‖((1 : Matrix n n ℂ) - M) (σ i) i‖ := hprod_erase
      _ ≤ ε * (1 + ε) ^ m :=
          mul_le_mul hi₀_le hrest_le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hε
      _ ≤ (1 + ε) ^ Fintype.card n - 1 := hpow_ge
  have hsum_bound :
      ‖∑ σ ∈ (Finset.univ : Finset (Equiv.Perm n)).erase 1,
          Equiv.Perm.sign σ • ∏ i : n, ((1 : Matrix n n ℂ) - M) (σ i) i‖ ≤
        (((Fintype.card n).factorial - 1 : ℕ) : ℝ) * ((1 + ε) ^ Fintype.card n - 1) := by
    calc ‖∑ σ ∈ (Finset.univ : Finset (Equiv.Perm n)).erase 1,
            Equiv.Perm.sign σ • ∏ i : n, ((1 : Matrix n n ℂ) - M) (σ i) i‖
        ≤ ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm n)).erase 1,
            ‖Equiv.Perm.sign σ • ∏ i : n, ((1 : Matrix n n ℂ) - M) (σ i) i‖ := norm_sum_le _ _
      _ ≤ ∑ _σ ∈ (Finset.univ : Finset (Equiv.Perm n)).erase 1,
            ((1 + ε) ^ Fintype.card n - 1) := Finset.sum_le_sum hoff_bound
      _ = (((Finset.univ : Finset (Equiv.Perm n)).erase 1).card : ℝ) *
            ((1 + ε) ^ Fintype.card n - 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (((Fintype.card n).factorial - 1 : ℕ) : ℝ) * ((1 + ε) ^ Fintype.card n - 1) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_perm]
  have hfact_pos : 1 ≤ (Fintype.card n).factorial := Nat.factorial_pos _
  have hcast :
      (1 : ℝ) + (((Fintype.card n).factorial - 1 : ℕ) : ℝ) = ((Fintype.card n).factorial : ℝ) := by
    rw [Nat.cast_sub hfact_pos]
    ring
  calc ‖((∏ i : n, (1 - M i i)) - 1) +
          ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm n)).erase 1,
            Equiv.Perm.sign σ • ∏ i : n, ((1 : Matrix n n ℂ) - M) (σ i) i‖
      ≤ ‖(∏ i : n, (1 - M i i)) - 1‖ +
          ‖∑ σ ∈ (Finset.univ : Finset (Equiv.Perm n)).erase 1,
            Equiv.Perm.sign σ • ∏ i : n, ((1 : Matrix n n ℂ) - M) (σ i) i‖ := norm_add_le _ _
    _ ≤ ((1 + ε) ^ Fintype.card n - 1) +
          (((Fintype.card n).factorial - 1 : ℕ) : ℝ) * ((1 + ε) ^ Fintype.card n - 1) :=
        add_le_add hdiag_bound hsum_bound
    _ = ((1 : ℝ) + (((Fintype.card n).factorial - 1 : ℕ) : ℝ)) *
          ((1 + ε) ^ Fintype.card n - 1) := by ring
    _ = ((Fintype.card n).factorial : ℝ) * ((1 + ε) ^ Fintype.card n - 1) := by rw [hcast]

/-- Uniform determinant perturbation bound for
$F(\mathbf{w}, u) = I_{2d} - u\widehat{M}_A(\mathbf{w})$
in terms of $\varepsilon = \|u\| \sum_{i,j} \|A_{i,j}\|$. -/
theorem norm_det_fourierCharMatrix_sub_one_le (d : ℕ)
    (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) (w : Fin d → ℝ) (u : ℂ) :
    ‖(fourierCharMatrix d A w u).det - 1‖ ≤
      ((Nat.factorial (2 * d) : ℝ)) *
        ((1 + ‖u‖ * ∑ i : Fin (2 * d), ∑ j : Fin (2 * d), ‖A i j‖) ^ (2 * d) - 1) := by
  have hε : 0 ≤ ‖u‖ * ∑ i : Fin (2 * d), ∑ j : Fin (2 * d), ‖A i j‖ :=
    mul_nonneg (norm_nonneg u)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have h := norm_det_one_sub_sub_one_le (u • fourierWalkBlock d A w) hε
    (norm_smul_fourierWalkBlock_apply_le d A w u)
  change ‖((1 : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) - u • fourierWalkBlock d A w).det - 1‖ ≤ _
  simpa [Fintype.card_fin] using h

/-- If $\|z - 1\| < 1$ in $\mathbb{C}$, then $z \neq 0$, $\mathrm{Re}(z) > 0$,
$z \in \mathbb{C} \setminus (-\infty, 0]$, and $|\arg(z)| < \pi/2$. -/
theorem rightHalfPlane_of_norm_sub_one_lt_one {z : ℂ} (hz : ‖z - 1‖ < 1) :
    z ≠ 0 ∧ 0 < z.re ∧ z ∈ Complex.slitPlane ∧ |Complex.arg z| < Real.pi / 2 := by
  have hre_sub : (1 - z).re ≤ ‖1 - z‖ := Complex.re_le_norm (1 - z)
  have hnorm_symm : ‖1 - z‖ = ‖z - 1‖ := norm_sub_rev 1 z
  have hre : 0 < z.re := by
    simp only [Complex.sub_re, Complex.one_re] at hre_sub
    linarith
  have hne : z ≠ 0 := by
    intro h0
    rw [h0] at hre
    simp at hre
  have hslit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  have harg : |Complex.arg z| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  exact ⟨hne, hre, hslit, harg⟩

/-- **Small-`|u|` principal-logarithm corollary**: when
$(2d)! \left((1 + \|u\| \sum_{i,j} \|A_{i,j}\|)^{2d} - 1\right) < 1$ and the mode arguments
sum into $(-\pi, \pi]$ (for instance when $\det F(\tilde{\mathbf{k}}, u) \in \mathbb{R}_{>0}$ or
when $N^d \le 2$), the finite-$N$ principal-logarithm formula holds identically. -/
theorem theorem2_finite_log_of_small_norm (d N : ℕ) [NeZero N]
    (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) (u : ℂ)
    (hsmall :
      ((Nat.factorial (2 * d) : ℝ)) *
        ((1 + ‖u‖ * ∑ i : Fin (2 * d), ∑ j : Fin (2 * d), ‖A i j‖) ^ (2 * d) - 1) < 1)
    (harg_sum :
      -Real.pi <
          ∑ k : Fin d → Fin N, Complex.arg (fourierCharMatrix d A (fourierFreq d N k) u).det ∧
        ∑ k : Fin d → Fin N, Complex.arg (fourierCharMatrix d A (fourierFreq d N k) u).det ≤
          Real.pi) :
    walkZetaInv d N A u = Complex.exp (-unguardedLogZetaInv d N A u) := by
  have hne : ∀ k : Fin d → Fin N, (fourierCharMatrix d A (fourierFreq d N k) u).det ≠ 0 := by
    intro k
    have hnorm := (norm_det_fourierCharMatrix_sub_one_le d A (fourierFreq d N k) u).trans_lt hsmall
    exact (rightHalfPlane_of_norm_sub_one_lt_one hnorm).1
  exact theorem2_finite_log_of_arg_sum d N A u hne harg_sum

/-- **Small-`|u|` real-positive principal-logarithm corollary**: when
$\det F(\mathbf{w}, u)$ is real for all $\mathbf{w}$ and
$(2d)! \left((1 + \|u\| \sum_{i,j} \|A_{i,j}\|)^{2d} - 1\right) < 1$, every mode factor is real
and strictly positive, so the principal-logarithm formula holds for **all** $N \ge 1$. -/
theorem theorem2_finite_log_of_real_det_small_norm (d N : ℕ) [NeZero N]
    (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) (u : ℂ)
    (hreal : ∀ w : Fin d → ℝ, ((fourierCharMatrix d A w u).det).im = 0)
    (hsmall :
      ((Nat.factorial (2 * d) : ℝ)) *
        ((1 + ‖u‖ * ∑ i : Fin (2 * d), ∑ j : Fin (2 * d), ‖A i j‖) ^ (2 * d) - 1) < 1) :
    walkZetaInv d N A u = Complex.exp (-unguardedLogZetaInv d N A u) := by
  refine theorem2_finite_log_of_real_re_pos d N A u fun k ↦ ?_
  have hnorm := (norm_det_fourierCharMatrix_sub_one_le d A (fourierFreq d N k) u).trans_lt hsmall
  exact ⟨hreal (fourierFreq d N k), (rightHalfPlane_of_norm_sub_one_lt_one hnorm).2.1⟩

/-! ### 2. Uniform Torus Measure, Riemann-Sum Convergence, and Theorem 2 Limit -/

/-- The compact $d$-dimensional frequency cube $[0, 2\pi]^d \subset \mathbb{R}^d$. -/
noncomputable def torusCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ : Fin d ↦ Set.Icc 0 (2 * Real.pi)

/-- The half-open $d$-dimensional torus fundamental domain $[0, 2\pi)^d \subset \mathbb{R}^d$. -/
noncomputable def torusHalfOpenCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ : Fin d ↦ Set.Ico 0 (2 * Real.pi)

/-- Normalized uniform integral on $[0, 2\pi)^d$:
$$\int_{[0, 2\pi)^d} g(\Theta^{(d)}) \, d\Theta^{(d)}_{\mathrm{unif}} =
\frac{1}{(2\pi)^d} \int_{\theta \in [0, 2\pi)^d} g(\theta) \, d\theta.$$ -/
noncomputable def torusUniformIntegral (d : ℕ) (g : (Fin d → ℝ) → ℂ) : ℂ :=
  (((2 * Real.pi)⁻¹ ^ d : ℝ) : ℂ) * ∫ θ in torusHalfOpenCube d, g θ

private lemma isCompact_torusCube (d : ℕ) : IsCompact (torusCube d) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma fourierFreq_mem_torusCube (d N : ℕ) [NeZero N] (k : Fin d → Fin N) :
    fourierFreq d N k ∈ torusCube d := by
  intro j _
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have h2pi : 0 ≤ 2 * Real.pi := by positivity
  rw [fourierFreq_apply]
  simp only [Set.mem_Icc]
  constructor
  · positivity
  · have hk_le : ((k j).1 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (k j).2.le
    calc 2 * Real.pi * ((k j).1 : ℝ) / (N : ℝ)
        ≤ 2 * Real.pi * (N : ℝ) / (N : ℝ) := by gcongr
      _ = 2 * Real.pi := mul_div_cancel_right₀ _ hNpos.ne'

private noncomputable def torusCell (d N : ℕ) (k : Fin d → Fin N) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun j : Fin d ↦
    Set.Ico (2 * Real.pi * ((k j).1 : ℝ) / (N : ℝ))
      (2 * Real.pi * (((k j).1 + 1 : ℕ) : ℝ) / (N : ℝ))

private lemma torusCell_subset_torusCube {d N : ℕ} [NeZero N] (k : Fin d → Fin N) :
    torusCell d N k ⊆ torusCube d := by
  intro θ hθ j _
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have h2pi : 0 ≤ 2 * Real.pi := by positivity
  have hj := hθ j trivial
  simp only [Set.mem_Ico] at hj
  simp only [Set.mem_Icc]
  refine ⟨le_trans (by positivity) hj.1, ?_⟩
  have hk1 : (((k j).1 + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt (k j).2)
  calc θ j ≤ 2 * Real.pi * (((k j).1 + 1 : ℕ) : ℝ) / (N : ℝ) := hj.2.le
    _ ≤ 2 * Real.pi * (N : ℝ) / (N : ℝ) := by gcongr
    _ = 2 * Real.pi := mul_div_cancel_right₀ _ hNpos.ne'

private lemma measurableSet_torusCell (d N : ℕ) (k : Fin d → Fin N) :
    MeasurableSet (torusCell d N k) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

private lemma pairwiseDisjoint_torusCell (d N : ℕ) [NeZero N] :
    (↑(Finset.univ : Finset (Fin d → Fin N)) : Set (Fin d → Fin N)).Pairwise
      (Function.onFun Disjoint (torusCell d N)) := by
  intro k₁ _ k₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro θ hθ₁ hθ₂
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  have h1 := hθ₁ j trivial
  have h2 := hθ₂ j trivial
  simp only [Set.mem_Ico] at h1 h2
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hval_ne : (k₁ j).1 ≠ (k₂ j).1 := fun hv ↦ hj (Fin.ext hv)
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · have hsucc : (((k₁ j).1 + 1 : ℕ) : ℝ) ≤ ((k₂ j).1 : ℝ) :=
      Nat.cast_le.mpr (Nat.succ_le_of_lt hlt)
    have hle :
        2 * Real.pi * (((k₁ j).1 + 1 : ℕ) : ℝ) / (N : ℝ) ≤
          2 * Real.pi * ((k₂ j).1 : ℝ) / (N : ℝ) := by gcongr
    linarith [h1.2, h2.1]
  · have hsucc : (((k₂ j).1 + 1 : ℕ) : ℝ) ≤ ((k₁ j).1 : ℝ) :=
      Nat.cast_le.mpr (Nat.succ_le_of_lt hgt)
    have hle :
        2 * Real.pi * (((k₂ j).1 + 1 : ℕ) : ℝ) / (N : ℝ) ≤
          2 * Real.pi * ((k₁ j).1 : ℝ) / (N : ℝ) := by gcongr
    linarith [h2.2, h1.1]

private lemma biUnion_torusCell_eq (d N : ℕ) [NeZero N] :
    (⋃ k ∈ (Finset.univ : Finset (Fin d → Fin N)), torusCell d N k) = torusHalfOpenCube d := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have h2pi : 0 < 2 * Real.pi := by positivity
  ext θ
  simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, torusCell, torusHalfOpenCube,
    Set.mem_pi, Set.mem_Ico]
  constructor
  · rintro ⟨k, hk⟩ j _
    obtain ⟨hlo, hhi⟩ := hk j trivial
    have hk1 : (((k j).1 + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt (k j).2)
    refine ⟨le_trans (by positivity) hlo, ?_⟩
    calc θ j < 2 * Real.pi * (((k j).1 + 1 : ℕ) : ℝ) / (N : ℝ) := hhi
      _ ≤ 2 * Real.pi * (N : ℝ) / (N : ℝ) := by gcongr
      _ = 2 * Real.pi := mul_div_cancel_right₀ _ hNpos.ne'
  · intro hθ
    have hex : ∀ j : Fin d, ∃ m : Fin N,
        2 * Real.pi * (m.1 : ℝ) / (N : ℝ) ≤ θ j ∧
          θ j < 2 * Real.pi * ((m.1 + 1 : ℕ) : ℝ) / (N : ℝ) := by
      intro j
      obtain ⟨h0, htop⟩ := hθ j trivial
      have hscaled_nn : 0 ≤ θ j * (N : ℝ) / (2 * Real.pi) := by positivity
      have hscaled_lt : θ j * (N : ℝ) / (2 * Real.pi) < (N : ℝ) := by
        rw [div_lt_iff₀ h2pi]
        nlinarith
      let mNat := Nat.floor (θ j * (N : ℝ) / (2 * Real.pi))
      have hm_lt : mNat < N := (Nat.floor_lt hscaled_nn).mpr hscaled_lt
      refine ⟨⟨mNat, hm_lt⟩, ?_, ?_⟩
      · have hfl : (mNat : ℝ) ≤ θ j * (N : ℝ) / (2 * Real.pi) := Nat.floor_le hscaled_nn
        rw [div_le_iff₀ hNpos]
        rw [le_div_iff₀ h2pi] at hfl
        linarith
      · have hfl : θ j * (N : ℝ) / (2 * Real.pi) < (mNat : ℝ) + 1 := Nat.lt_floor_add_one _
        rw [lt_div_iff₀ hNpos]
        rw [div_lt_iff₀ h2pi] at hfl
        push_cast
        linarith
    choose k hk using hex
    exact ⟨k, fun j _ ↦ hk j⟩

private lemma volume_torusCell (d N : ℕ) [NeZero N] (k : Fin d → Fin N) :
    volume (torusCell d N k) = ENNReal.ofReal ((2 * Real.pi / (N : ℝ)) ^ d) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have h2pi : 0 ≤ 2 * Real.pi := by positivity
  simp only [torusCell, MeasureTheory.volume_pi_pi, Real.volume_Ico]
  have hlen : ∀ j : Fin d,
      ENNReal.ofReal
        (2 * Real.pi * (((k j).1 + 1 : ℕ) : ℝ) / (N : ℝ) -
          2 * Real.pi * ((k j).1 : ℝ) / (N : ℝ)) =
      ENNReal.ofReal (2 * Real.pi / (N : ℝ)) := by
    intro j
    congr 1
    push_cast
    ring
  simp_rw [hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity)]

private lemma dist_le_of_mem_torusCell {d N : ℕ} [NeZero N] {k : Fin d → Fin N}
    {θ : Fin d → ℝ} (hθ : θ ∈ torusCell d N k) :
    dist θ (fourierFreq d N k) ≤ 2 * Real.pi / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have h2pi : 0 ≤ 2 * Real.pi := by positivity
  rw [dist_pi_le_iff (by positivity)]
  intro j
  have hj := hθ j trivial
  simp only [Set.mem_Ico] at hj
  rw [Real.dist_eq]
  rw [fourierFreq_apply]
  rw [abs_of_nonneg (sub_nonneg.mpr hj.1)]
  have hdiff :
      2 * Real.pi * (((k j).1 + 1 : ℕ) : ℝ) / (N : ℝ) -
        2 * Real.pi * ((k j).1 : ℝ) / (N : ℝ) =
      2 * Real.pi / (N : ℝ) := by
    push_cast
    ring
  linarith [hj.2]

/-- **Uniform multidimensional Riemann-sum convergence on $[0, 2\pi)^d$**:
for any function $g : \mathbb{R}^d \to \mathbb{C}$ continuous on $[0, 2\pi]^d$,
$$\lim_{N \to \infty} \frac{1}{N^d} \sum_{k \in (\mathrm{Fin}\, N)^d} g(\tilde{\mathbf{k}}) =
\frac{1}{(2\pi)^d} \int_{\theta \in [0, 2\pi)^d} g(\theta) \, d\theta.$$ -/
theorem riemannSum_tendsto_torusUniformIntegral (d : ℕ) (g : (Fin d → ℝ) → ℂ)
    (hg : ContinuousOn g (torusCube d)) :
    Tendsto
      (fun N : ℕ ↦ ((1 : ℂ) / (N : ℂ) ^ d) * ∑ k : Fin d → Fin N, g (fourierFreq d N k))
      atTop
      (𝓝 (torusUniformIntegral d g)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have huc : UniformContinuousOn g (torusCube d) :=
    (isCompact_torusCube d).uniformContinuousOn_of_continuous hg
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨Nat.floor (2 * Real.pi / δ) + 1, fun N hN ↦ ?_⟩
  have hN_pos_nat : 0 < N := by omega
  have : NeZero N := ⟨Nat.ne_of_gt hN_pos_nat⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
  have hstep_lt : 2 * Real.pi / (N : ℝ) < δ := by
    have hfl : 2 * Real.pi / δ < (N : ℝ) := by
      have h1 : (((Nat.floor (2 * Real.pi / δ) + 1 : ℕ) : ℝ)) ≤ (N : ℝ) := Nat.cast_le.mpr hN
      push_cast at h1
      linarith [Nat.lt_floor_add_one (2 * Real.pi / δ)]
    rw [div_lt_iff₀ hN_pos]
    rw [div_lt_iff₀ hδ_pos] at hfl
    linarith
  have hint_cube : IntegrableOn g (torusCube d) volume :=
    hg.integrableOn_compact (isCompact_torusCube d)
  have hint_split :
      (∫ θ in torusHalfOpenCube d, g θ) =
        ∑ k : Fin d → Fin N, ∫ θ in torusCell d N k, g θ := by
    rw [← biUnion_torusCell_eq d N]
    exact MeasureTheory.integral_biUnion_finset Finset.univ
      (fun k _ ↦ measurableSet_torusCell d N k)
      (pairwiseDisjoint_torusCell d N)
      (fun k _ ↦ hint_cube.mono_set (torusCell_subset_torusCube k))
  have hcell_bound :
      ∀ k : Fin d → Fin N,
        ‖(∫ θ in torusCell d N k, g θ) -
          (((2 * Real.pi / (N : ℝ)) ^ d : ℝ) : ℂ) * g (fourierFreq d N k)‖ ≤
          (ε / 2) * (2 * Real.pi / (N : ℝ)) ^ d := by
    intro k
    have hvol : volume (torusCell d N k) = ENNReal.ofReal ((2 * Real.pi / (N : ℝ)) ^ d) :=
      volume_torusCell d N k
    have hvol_real : (volume (torusCell d N k)).toReal = (2 * Real.pi / (N : ℝ)) ^ d := by
      rw [hvol, ENNReal.toReal_ofReal (by positivity)]
    have hvol_lt_top : volume (torusCell d N k) < ⊤ := by
      rw [hvol]
      exact ENNReal.ofReal_lt_top
    have hconst :
        (∫ _θ in torusCell d N k, g (fourierFreq d N k)) =
          (((2 * Real.pi / (N : ℝ)) ^ d : ℝ) : ℂ) * g (fourierFreq d N k) := by
      rw [MeasureTheory.setIntegral_const]
      change (volume (torusCell d N k)).toReal • g (fourierFreq d N k) = _
      rw [hvol_real, Complex.real_smul]
    have hint_cell : IntegrableOn g (torusCell d N k) volume :=
      hint_cube.mono_set (torusCell_subset_torusCube k)
    have hint_const : IntegrableOn (fun _ : Fin d → ℝ ↦ g (fourierFreq d N k))
        (torusCell d N k) volume :=
      integrableOn_const hvol_lt_top.ne
    rw [← hconst, ← MeasureTheory.integral_sub hint_cell hint_const]
    have hnorm_le :
        ∀ θ ∈ torusCell d N k, ‖g θ - g (fourierFreq d N k)‖ ≤ ε / 2 := by
      intro θ hθ
      have hdist_lt : dist θ (fourierFreq d N k) < δ :=
        (dist_le_of_mem_torusCell hθ).trans_lt hstep_lt
      rw [← dist_eq_norm]
      exact (hδ θ (torusCell_subset_torusCube k hθ) (fourierFreq d N k)
        (fourierFreq_mem_torusCube d N k) hdist_lt).le
    have hbound :
        ‖∫ θ in torusCell d N k, (g θ - g (fourierFreq d N k))‖ ≤
          (ε / 2) * (volume (torusCell d N k)).toReal :=
      MeasureTheory.norm_setIntegral_le_of_norm_le_const hvol_lt_top hnorm_le
    rwa [hvol_real] at hbound
  have halg :
      ((1 : ℂ) / (N : ℂ) ^ d) * ∑ k : Fin d → Fin N, g (fourierFreq d N k) =
        (((2 * Real.pi)⁻¹ ^ d : ℝ) : ℂ) *
          ∑ k : Fin d → Fin N, (((2 * Real.pi / (N : ℝ)) ^ d : ℝ) : ℂ) * g (fourierFreq d N k) := by
    rw [← Finset.mul_sum, ← mul_assoc]
    congr 1
    have hscale_real : (1 / (N : ℝ) ^ d) = (2 * Real.pi)⁻¹ ^ d * (2 * Real.pi / (N : ℝ)) ^ d := by
      rw [← mul_pow]
      field_simp [h2pi_pos.ne', hN_pos.ne']
      rw [← mul_pow, mul_one_div_cancel hN_pos.ne', one_pow]
    have hcast_lhs : ((1 : ℂ) / (N : ℂ) ^ d) = (((1 : ℝ) / (N : ℝ) ^ d : ℝ) : ℂ) := by
      push_cast
      rfl
    have hcast_rhs :
        (((2 * Real.pi)⁻¹ ^ d : ℝ) : ℂ) * (((2 * Real.pi / (N : ℝ)) ^ d : ℝ) : ℂ) =
          (((2 * Real.pi)⁻¹ ^ d * (2 * Real.pi / (N : ℝ)) ^ d : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast_lhs, hcast_rhs, hscale_real]
  rw [dist_eq_norm, torusUniformIntegral, hint_split, halg, ← mul_sub, ← Finset.sum_sub_distrib,
    norm_mul]
  have hpref : ‖(((2 * Real.pi)⁻¹ ^ d : ℝ) : ℂ)‖ = (2 * Real.pi)⁻¹ ^ d := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hpref]
  have hsum_norm :
      ‖∑ k : Fin d → Fin N,
          ((((2 * Real.pi / (N : ℝ)) ^ d : ℝ) : ℂ) * g (fourierFreq d N k) -
            ∫ θ in torusCell d N k, g θ)‖ ≤
        ((N : ℝ) ^ d) * ((ε / 2) * (2 * Real.pi / (N : ℝ)) ^ d) := by
    calc ‖∑ k : Fin d → Fin N,
            ((((2 * Real.pi / (N : ℝ)) ^ d : ℝ) : ℂ) * g (fourierFreq d N k) -
              ∫ θ in torusCell d N k, g θ)‖
        ≤ ∑ k : Fin d → Fin N,
            ‖(((2 * Real.pi / (N : ℝ)) ^ d : ℝ) : ℂ) * g (fourierFreq d N k) -
              ∫ θ in torusCell d N k, g θ‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin d → Fin N, (ε / 2) * (2 * Real.pi / (N : ℝ)) ^ d := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_sub_rev]
          exact hcell_bound k
      _ = ((N : ℝ) ^ d) * ((ε / 2) * (2 * Real.pi / (N : ℝ)) ^ d) := by
          simp
  calc (2 * Real.pi)⁻¹ ^ d *
          ‖∑ k : Fin d → Fin N,
              ((((2 * Real.pi / (N : ℝ)) ^ d : ℝ) : ℂ) * g (fourierFreq d N k) -
                ∫ θ in torusCell d N k, g θ)‖
      ≤ (2 * Real.pi)⁻¹ ^ d * (((N : ℝ) ^ d) * ((ε / 2) * (2 * Real.pi / (N : ℝ)) ^ d)) :=
        mul_le_mul_of_nonneg_left hsum_norm (by positivity)
    _ = ε / 2 := by
        have hcancel :
            (2 * Real.pi)⁻¹ ^ d * ((N : ℝ) ^ d * (2 * Real.pi / (N : ℝ)) ^ d) = 1 := by
          rw [← mul_pow, ← mul_pow, mul_div_cancel₀ _ hN_pos.ne', inv_mul_cancel₀ h2pi_pos.ne',
            one_pow]
        calc (2 * Real.pi)⁻¹ ^ d * (((N : ℝ) ^ d) * ((ε / 2) * (2 * Real.pi / (N : ℝ)) ^ d))
            = ((2 * Real.pi)⁻¹ ^ d * ((N : ℝ) ^ d * (2 * Real.pi / (N : ℝ)) ^ d)) * (ε / 2) := by
              ring
          _ = ε / 2 := by rw [hcancel, one_mul]
    _ < ε := half_lt_self hε

/-- Continuity of the Fourier characteristic determinant $\mathbf{w} \mapsto \det F(\mathbf{w}, u)$
on $\mathbb{R}^d$. -/
theorem continuous_det_fourierCharMatrix (d : ℕ)
    (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) (u : ℂ) :
    Continuous (fun w : Fin d → ℝ ↦ (fourierCharMatrix d A w u).det) := by
  refine Continuous.matrix_det ?_
  refine continuous_matrix fun a b ↦ ?_
  simp only [fourierCharMatrix_apply, fourierWalkBlock_apply]
  refine continuous_const.sub (continuous_const.mul (continuous_finsetSum _ fun j _ ↦ ?_))
  have h1 : Continuous (fun w : Fin d → ℝ ↦ Complex.exp (Complex.I * (w j : ℂ))) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j)))
  have h2 : Continuous (fun w : Fin d → ℝ ↦ Complex.exp (-Complex.I * (w j : ℂ))) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j)))
  exact (h1.mul continuous_const).add (h2.mul continuous_const)

/-- Continuity of $\theta \mapsto \log \det F(\theta, u)$ on $[0, 2\pi]^d$ whenever
$\det F(\theta, u) \in \mathbb{C} \setminus (-\infty, 0]$ throughout $[0, 2\pi]^d$. -/
theorem continuousOn_log_det_fourierCharMatrix (d : ℕ)
    (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) (u : ℂ)
    (hslit : ∀ θ ∈ torusCube d, (fourierCharMatrix d A θ u).det ∈ Complex.slitPlane) :
    ContinuousOn (fun θ : Fin d → ℝ ↦ Complex.log (fourierCharMatrix d A θ u).det) (torusCube d) :=
  fun θ hθ ↦
    (ContinuousAt.comp (g := Complex.log) (f := fun w ↦ (fourierCharMatrix d A w u).det)
      (continuousAt_clog (hslit θ hθ))
      ((continuous_det_fourierCharMatrix d A u).continuousAt)).continuousWithinAt

private lemma torusHalfOpenCube_subset_torusCube (d : ℕ) :
    torusHalfOpenCube d ⊆ torusCube d :=
  fun _ hθ j hj ↦ Set.Ico_subset_Icc_self (hθ j hj)

private lemma measurableSet_torusHalfOpenCube (d : ℕ) :
    MeasurableSet (torusHalfOpenCube d) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

private lemma volume_torusHalfOpenCube (d : ℕ) :
    volume (torusHalfOpenCube d) = ENNReal.ofReal ((2 * Real.pi) ^ d) := by
  have h2pi : 0 ≤ 2 * Real.pi := by positivity
  simp only [torusHalfOpenCube, MeasureTheory.volume_pi_pi, Real.volume_Ico, sub_zero,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow h2pi]

private lemma continuousOn_ofReal_log_norm_det (d : ℕ)
    (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) (u : ℂ)
    (hne : ∀ θ ∈ torusCube d, (fourierCharMatrix d A θ u).det ≠ 0) :
    ContinuousOn
      (fun θ : Fin d → ℝ ↦ ((Real.log ‖(fourierCharMatrix d A θ u).det‖ : ℝ) : ℂ))
      (torusCube d) := by
  intro θ hθ
  have hnorm_ne : ‖(fourierCharMatrix d A θ u).det‖ ≠ 0 := norm_ne_zero_iff.mpr (hne θ hθ)
  have hc1 : ContinuousAt (fun w : Fin d → ℝ ↦ ‖(fourierCharMatrix d A w u).det‖) θ :=
    (continuous_det_fourierCharMatrix d A u).norm.continuousAt
  have hc2 : ContinuousAt (fun w : Fin d → ℝ ↦ Real.log ‖(fourierCharMatrix d A w u).det‖) θ :=
    ContinuousAt.comp (g := Real.log) (f := fun w ↦ ‖(fourierCharMatrix d A w u).det‖)
      (Real.continuousAt_log hnorm_ne) hc1
  exact (ContinuousAt.comp (g := Complex.ofReal)
    (f := fun w ↦ Real.log ‖(fourierCharMatrix d A w u).det‖)
    Complex.continuous_ofReal.continuousAt hc2).continuousWithinAt

private lemma continuousOn_arg_det_fourierCharMatrix (d : ℕ)
    (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) (u : ℂ)
    (hslit : ∀ θ ∈ torusCube d, (fourierCharMatrix d A θ u).det ∈ Complex.slitPlane) :
    ContinuousOn (fun θ : Fin d → ℝ ↦ Complex.arg (fourierCharMatrix d A θ u).det)
      (torusCube d) :=
  fun θ hθ ↦
    (ContinuousAt.comp (g := Complex.arg) (f := fun w ↦ (fourierCharMatrix d A w u).det)
      (Complex.continuousAt_arg (hslit θ hθ))
      (continuous_det_fourierCharMatrix d A u).continuousAt).continuousWithinAt

/-- Whenever $\det F(\theta, u) \in \mathbb{C} \setminus (-\infty, 0]$ on $[0, 2\pi]^d$, the
exponentiated Riemann sum $\exp(-\mathrm{unguardedLogZetaInv})$ converges as $N \to \infty$ to
$\exp\!\left(\int_{[0, 2\pi)^d} \log \det F(\Theta^{(d)}, u) \,
d\Theta^{(d)}_{\mathrm{unif}}\right)$. -/
theorem exp_neg_unguardedLogZetaInv_tendsto (d : ℕ)
    (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) (u : ℂ)
    (hslit : ∀ θ ∈ torusCube d, (fourierCharMatrix d A θ u).det ∈ Complex.slitPlane) :
    Tendsto
      (fun N : ℕ ↦ Complex.exp (-unguardedLogZetaInv d N A u))
      atTop
      (𝓝 (Complex.exp (torusUniformIntegral d
        fun θ ↦ Complex.log (fourierCharMatrix d A θ u).det))) := by
  have hsum := riemannSum_tendsto_torusUniformIntegral d
    (fun θ ↦ Complex.log (fourierCharMatrix d A θ u).det)
    (continuousOn_log_det_fourierCharMatrix d A u hslit)
  refine (Complex.continuous_exp.continuousAt.tendsto.comp hsum).congr fun N ↦ ?_
  dsimp only [Function.comp_apply]
  congr 1
  rw [unguardedLogZetaInv_def]
  ring

/-- **Unconditional $N \to \infty$ Limit of $\overline{\zeta}(A, T^d_N, u)^{-1}$ (`ℕ` version)**:
for $d \ge 1$ and $\det F(\theta, u) \neq 0$ throughout $[0, 2\pi]^d$, because the principal
argument of $\det(I_{2d N^d} - u M_A)$ lies in $(-\pi, \pi]$ and is divided by $N^d \to \infty$,
$$\lim_{N \to \infty} \overline{\zeta}(A, T^d_N, u)^{-1} =
\exp\!\left(\int_{[0, 2\pi)^d} \ln \|\det F(\Theta^{(d)}, u)\| \,
d\Theta^{(d)}_{\mathrm{unif}}\right).$$ -/
theorem walkZetaInv_tendsto_exp_re (d : ℕ) (hd : 1 ≤ d)
    (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) (u : ℂ)
    (hne : ∀ θ ∈ torusCube d, (fourierCharMatrix d A θ u).det ≠ 0) :
    Tendsto
      (fun N : ℕ ↦ if hN : N = 0 then 0 else @walkZetaInv d N ⟨hN⟩ A u)
      atTop
      (𝓝 (Complex.exp (torusUniformIntegral d
        fun θ ↦ ((Real.log ‖(fourierCharMatrix d A θ u).det‖ : ℝ) : ℂ)))) := by
  let g_re : (Fin d → ℝ) → ℂ :=
    fun θ ↦ ((Real.log ‖(fourierCharMatrix d A θ u).det‖ : ℝ) : ℂ)
  let S₁ : ℕ → ℂ := fun N ↦ ((1 : ℂ) / (N : ℂ) ^ d) * ∑ k : Fin d → Fin N, g_re (fourierFreq d N k)
  let S₂ : ℕ → ℂ := fun N ↦
    if hN : N = 0 then 0
    else
      have : NeZero N := ⟨hN⟩
      ((Complex.arg (∏ k : Fin d → Fin N,
          (fourierCharMatrix d A (fourierFreq d N k) u).det) : ℝ) : ℂ) *
        Complex.I * ((1 : ℂ) / (N : ℂ) ^ d)
  have hS₁ : Tendsto S₁ atTop (𝓝 (torusUniformIntegral d g_re)) :=
    riemannSum_tendsto_torusUniformIntegral d g_re (continuousOn_ofReal_log_norm_det d A u hne)
  have hS₂ : Tendsto S₂ atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨Nat.floor (Real.pi / ε) + 1, fun N hN ↦ ?_⟩
    have hN_pos_nat : 0 < N := by omega
    have hN0 : N ≠ 0 := hN_pos_nat.ne'
    have : NeZero N := ⟨hN0⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
    have hpi_lt : Real.pi / (N : ℝ) < ε := by
      have hfl : Real.pi / ε < (N : ℝ) := by
        have h1 : (((Nat.floor (Real.pi / ε) + 1 : ℕ) : ℝ)) ≤ (N : ℝ) := Nat.cast_le.mpr hN
        push_cast at h1
        linarith [Nat.lt_floor_add_one (Real.pi / ε)]
      rw [div_lt_iff₀ hN_pos]
      rw [div_lt_iff₀ hε] at hfl
      linarith
    have hpow_ge : (N : ℝ) ≤ (N : ℝ) ^ d :=
      le_self_pow₀ (by exact_mod_cast Nat.succ_le_of_lt hN_pos_nat) (by omega)
    rw [dist_zero_right]
    dsimp only [S₂]
    rw [dite_eq_right hN0, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one, norm_div, norm_one, norm_pow, Complex.norm_natCast]
    set P := ∏ k : Fin d → Fin N, (fourierCharMatrix d A (fourierFreq d N k) u).det
    calc |Complex.arg P| * (1 / (N : ℝ) ^ d)
        ≤ Real.pi * (1 / (N : ℝ) ^ d) :=
          mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi P) (by positivity)
      _ = Real.pi / (N : ℝ) ^ d := mul_one_div _ _
      _ ≤ Real.pi / (N : ℝ) := div_le_div_of_nonneg_left Real.pi_pos.le hN_pos hpow_ge
      _ < ε := hpi_lt
  have hsum : Tendsto (fun N : ℕ ↦ S₁ N + S₂ N) atTop (𝓝 (torusUniformIntegral d g_re)) := by
    simpa using hS₁.add hS₂
  have hexp : Tendsto (fun N : ℕ ↦ Complex.exp (S₁ N + S₂ N)) atTop
      (𝓝 (Complex.exp (torusUniformIntegral d g_re))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp hsum
  refine hexp.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have : NeZero N := ⟨hN⟩
  dsimp only [Function.comp_apply, S₁, S₂, g_re]
  rw [dite_eq_right hN, dite_eq_right hN, theorem2_finite_prod]
  let f : (Fin d → Fin N) → ℂ := fun k ↦ (fourierCharMatrix d A (fourierFreq d N k) u).det
  have hfk_ne : ∀ k : Fin d → Fin N, f k ≠ 0 := fun k ↦
    hne (fourierFreq d N k) (fourierFreq_mem_torusCube d N k)
  have hprod_ne : (∏ k : Fin d → Fin N, f k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ hfk_ne k
  change Complex.exp (((1 : ℂ) / (N : ℂ) ^ d) *
      (∑ k : Fin d → Fin N, ((Real.log ‖f k‖ : ℝ) : ℂ)) +
      ((Complex.arg (∏ k : Fin d → Fin N, f k) : ℝ) : ℂ) * Complex.I * ((1 : ℂ) / (N : ℂ) ^ d)) =
    (∏ k : Fin d → Fin N, f k) ^ ((1 : ℂ) / (N : ℂ) ^ d)
  rw [Complex.cpow_def_of_ne_zero hprod_ne]
  congr 1
  have hlog_re : ((Real.log ‖∏ k : Fin d → Fin N, f k‖ : ℝ) : ℂ) =
      ∑ k : Fin d → Fin N, ((Real.log ‖f k‖ : ℝ) : ℂ) := by
    rw [norm_prod, Real.log_prod fun k _ ↦ norm_ne_zero_iff.mpr (hfk_ne k), Complex.ofReal_sum]
  rw [Complex.log, hlog_re]
  ring

/-- **Unconditional $N \to \infty$ Limit of $\overline{\zeta}(A, T^d_N, u)^{-1}$
(`PNat` version)**. -/
theorem walkZetaInv_tendsto_exp_re_pnat (d : ℕ) (hd : 1 ≤ d)
    (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) (u : ℂ)
    (hne : ∀ θ ∈ torusCube d, (fourierCharMatrix d A θ u).det ≠ 0) :
    Tendsto
      (fun N : ℕ+ ↦ @walkZetaInv d N.1 ⟨N.2.ne'⟩ A u)
      atTop
      (𝓝 (Complex.exp (torusUniformIntegral d
        fun θ ↦ ((Real.log ‖(fourierCharMatrix d A θ u).det‖ : ℝ) : ℂ)))) := by
  have hpnat : Tendsto (fun N : ℕ+ ↦ (N : ℕ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨⟨max b 1, by omega⟩, fun a ha ↦ le_trans (le_max_left b 1) ha⟩
  refine ((walkZetaInv_tendsto_exp_re d hd A u hne).comp hpnat).congr fun N ↦ ?_
  dsimp only [Function.comp_apply]
  exact dite_eq_right N.2.ne'

private lemma torusUniformIntegral_log_eq (d : ℕ)
    (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) (u : ℂ)
    (hslit : ∀ θ ∈ torusCube d, (fourierCharMatrix d A θ u).det ∈ Complex.slitPlane) :
    torusUniformIntegral d (fun θ ↦ Complex.log (fourierCharMatrix d A θ u).det) =
      torusUniformIntegral d
        (fun θ ↦ ((Real.log ‖(fourierCharMatrix d A θ u).det‖ : ℝ) : ℂ)) +
      ((((2 * Real.pi)⁻¹ ^ d *
          ∫ θ in torusHalfOpenCube d, Complex.arg (fourierCharMatrix d A θ u).det : ℝ)) : ℂ) *
        Complex.I := by
  have hne : ∀ θ ∈ torusCube d, (fourierCharMatrix d A θ u).det ≠ 0 :=
    fun θ hθ ↦ Complex.slitPlane_ne_zero (hslit θ hθ)
  let g_re : (Fin d → ℝ) → ℂ :=
    fun θ ↦ ((Real.log ‖(fourierCharMatrix d A θ u).det‖ : ℝ) : ℂ)
  let g_arg : (Fin d → ℝ) → ℝ := fun θ ↦ Complex.arg (fourierCharMatrix d A θ u).det
  let g_im : (Fin d → ℝ) → ℂ := fun θ ↦ ((g_arg θ : ℝ) : ℂ) * Complex.I
  have hint_re : IntegrableOn g_re (torusHalfOpenCube d) volume :=
    ((continuousOn_ofReal_log_norm_det d A u hne).integrableOn_compact
      (isCompact_torusCube d)).mono_set (torusHalfOpenCube_subset_torusCube d)
  have hc_im : ContinuousOn g_im (torusCube d) :=
    ((Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_arg_det_fourierCharMatrix d A u hslit)).mul continuousOn_const)
  have hint_im : IntegrableOn g_im (torusHalfOpenCube d) volume :=
    (hc_im.integrableOn_compact (isCompact_torusCube d)).mono_set
      (torusHalfOpenCube_subset_torusCube d)
  have hdecomp : (fun θ : Fin d → ℝ ↦ Complex.log (fourierCharMatrix d A θ u).det) =
      fun θ ↦ g_re θ + g_im θ := by
    ext θ; rfl
  have hreal_int : (∫ θ in torusHalfOpenCube d, ((g_arg θ : ℝ) : ℂ)) =
      ((∫ θ in torusHalfOpenCube d, g_arg θ : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ)
  have him_int : (∫ θ in torusHalfOpenCube d, g_im θ) =
      (((∫ θ in torusHalfOpenCube d, g_arg θ : ℝ)) : ℂ) * Complex.I := by
    dsimp only [g_im]
    rw [MeasureTheory.integral_mul_const, hreal_int]
  simp only [torusUniformIntegral, hdecomp, MeasureTheory.integral_add hint_re hint_im, him_int]
  push_cast
  ring

/-- **Theorem 2 ($N \to \infty$ Uniform Torus Integral Limit, `PNat` version)**:
for $d \ge 1$, whenever $\det F(\theta, u) \in \mathbb{C} \setminus (-\infty, 0]$ on $[0, 2\pi]^d$
and $\int_{[0, 2\pi)^d} \arg \det F(\theta, u) \, d\theta = 0$,
$$\lim_{N \to \infty} \overline{\zeta}(A, T^d_N, u)^{-1} =
\exp\!\left(\int_{[0, 2\pi)^d} \log \det F(\Theta^{(d)}, u) \,
d\Theta^{(d)}_{\mathrm{unif}}\right).$$ -/
theorem theorem2_torus_integral_limit_pnat (d : ℕ) (hd : 1 ≤ d)
    (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) (u : ℂ)
    (hslit : ∀ θ ∈ torusCube d, (fourierCharMatrix d A θ u).det ∈ Complex.slitPlane)
    (harg_int : ∫ θ in torusHalfOpenCube d, Complex.arg (fourierCharMatrix d A θ u).det = 0) :
    Tendsto
      (fun N : ℕ+ ↦ @walkZetaInv d N.1 ⟨N.2.ne'⟩ A u)
      atTop
      (𝓝 (Complex.exp (torusUniformIntegral d
        fun θ ↦ Complex.log (fourierCharMatrix d A θ u).det))) := by
  have heq := torusUniformIntegral_log_eq d A u hslit
  rw [harg_int, mul_zero, Complex.ofReal_zero, zero_mul, add_zero] at heq
  rw [heq]
  exact walkZetaInv_tendsto_exp_re_pnat d hd A u fun θ hθ ↦ Complex.slitPlane_ne_zero (hslit θ hθ)

/-- **Theorem 2 ($N \to \infty$ Uniform Torus Integral Limit, `ℕ` version)**:
same limit along $N \to \infty$ in $\mathbb{N}$ under the zero-mean-argument condition. -/
theorem theorem2_torus_integral_limit (d : ℕ) (hd : 1 ≤ d)
    (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) (u : ℂ)
    (hslit : ∀ θ ∈ torusCube d, (fourierCharMatrix d A θ u).det ∈ Complex.slitPlane)
    (harg_int : ∫ θ in torusHalfOpenCube d, Complex.arg (fourierCharMatrix d A θ u).det = 0) :
    Tendsto
      (fun N : ℕ ↦ if hN : N = 0 then 0 else @walkZetaInv d N ⟨hN⟩ A u)
      atTop
      (𝓝 (Complex.exp (torusUniformIntegral d
        fun θ ↦ Complex.log (fourierCharMatrix d A θ u).det))) := by
  have heq := torusUniformIntegral_log_eq d A u hslit
  rw [harg_int, mul_zero, Complex.ofReal_zero, zero_mul, add_zero] at heq
  rw [heq]
  exact walkZetaInv_tendsto_exp_re d hd A u fun θ hθ ↦ Complex.slitPlane_ne_zero (hslit θ hθ)

/-- **Necessary and sufficient condition for the Theorem 2 principal-logarithm integral limit**:
for $d \ge 1$ and $\det F(\theta, u) \in \mathbb{C} \setminus (-\infty, 0]$ on $[0, 2\pi]^d$,
$\overline{\zeta}(A, T^d_N, u)^{-1}$ converges to
$\exp\!\left(\int_{[0, 2\pi)^d} \log \det F(\Theta^{(d)}, u) \,
d\Theta^{(d)}_{\mathrm{unif}}\right)$
if and only if $\int_{[0, 2\pi)^d} \arg \det F(\theta, u) \, d\theta = 0$. -/
theorem theorem2_torus_integral_limit_iff (d : ℕ) (hd : 1 ≤ d)
    (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) (u : ℂ)
    (hslit : ∀ θ ∈ torusCube d, (fourierCharMatrix d A θ u).det ∈ Complex.slitPlane) :
    Tendsto
      (fun N : ℕ+ ↦ @walkZetaInv d N.1 ⟨N.2.ne'⟩ A u)
      atTop
      (𝓝 (Complex.exp (torusUniformIntegral d
        fun θ ↦ Complex.log (fourierCharMatrix d A θ u).det))) ↔
      ∫ θ in torusHalfOpenCube d, Complex.arg (fourierCharMatrix d A θ u).det = 0 := by
  refine ⟨fun hlim ↦ ?_, theorem2_torus_integral_limit_pnat d hd A u hslit⟩
  have hre := walkZetaInv_tendsto_exp_re_pnat d hd A u
    fun θ hθ ↦ Complex.slitPlane_ne_zero (hslit θ hθ)
  have hexp_eq := tendsto_nhds_unique hre hlim
  rw [torusUniformIntegral_log_eq d A u hslit, Complex.exp_add] at hexp_eq
  set Iarg : ℝ := ∫ θ in torusHalfOpenCube d, Complex.arg (fourierCharMatrix d A θ u).det
  set α : ℝ := (2 * Real.pi)⁻¹ ^ d * Iarg
  let E : ℂ := Complex.exp (torusUniformIntegral d
    fun θ ↦ ((Real.log ‖(fourierCharMatrix d A θ u).det‖ : ℝ) : ℂ))
  have hexp1 : Complex.exp ((α : ℂ) * Complex.I) = 1 :=
    mul_left_cancel₀ (a := E) (Complex.exp_ne_zero _) (by rw [mul_one]; exact hexp_eq.symm)
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp1
  have hα_eq_c : (α : ℂ) = (m : ℂ) * (2 * Real.pi) :=
    mul_right_cancel₀ Complex.I_ne_zero (by linear_combination hm)
  have hα_eq : α = (m : ℝ) * (2 * Real.pi) := by exact_mod_cast hα_eq_c
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hvol_lt_top : volume (torusHalfOpenCube d) < ⊤ := by
    rw [volume_torusHalfOpenCube]
    exact ENNReal.ofReal_lt_top
  have hvol_real : (volume (torusHalfOpenCube d)).toReal = (2 * Real.pi) ^ d := by
    rw [volume_torusHalfOpenCube, ENNReal.toReal_ofReal (by positivity)]
  have hIarg_bound : |Iarg| ≤ Real.pi * (2 * Real.pi) ^ d := by
    rw [← Real.norm_eq_abs, ← hvol_real]
    exact MeasureTheory.norm_setIntegral_le_of_norm_le_const hvol_lt_top fun θ _ ↦ by
      rw [Real.norm_eq_abs]
      exact Complex.abs_arg_le_pi _
  have hα_bound : |α| ≤ Real.pi := by
    have hpos_inv : 0 ≤ (2 * Real.pi)⁻¹ ^ d := by positivity
    rw [abs_mul, abs_of_nonneg hpos_inv]
    calc (2 * Real.pi)⁻¹ ^ d * |Iarg|
        ≤ (2 * Real.pi)⁻¹ ^ d * (Real.pi * (2 * Real.pi) ^ d) :=
          mul_le_mul_of_nonneg_left hIarg_bound hpos_inv
      _ = Real.pi * ((2 * Real.pi)⁻¹ ^ d * (2 * Real.pi) ^ d) := by ring
      _ = Real.pi * ((2 * Real.pi)⁻¹ * (2 * Real.pi)) ^ d := by rw [← mul_pow]
      _ = Real.pi := by rw [inv_mul_cancel₀ h2pi_pos.ne', one_pow, mul_one]
  have hm0 : m = 0 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    obtain ⟨hlo, hhi⟩ := abs_le.mp hα_bound
    by_contra hne_m
    rcases lt_or_gt_of_ne hne_m with hlt | hgt
    · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      nlinarith
  have hα0 : α = 0 := by rw [hα_eq, hm0, Int.cast_zero, zero_mul]
  have hinv_ne : (2 * Real.pi)⁻¹ ^ d ≠ 0 := pow_ne_zero d (inv_ne_zero h2pi_pos.ne')
  exact (mul_eq_zero.mp hα0).resolve_left hinv_ne

/-- **Theorem 2 ($N \to \infty$ Limit for Real-Positive Torus Determinants)**:
when $\det F(\theta, u)$ is real and strictly positive on $[0, 2\pi]^d$, both the slit-plane
branch condition and the zero-mean-argument condition hold automatically, yielding the uniform
torus integral limit unconditionally for every dimension $d \ge 0$. -/
theorem theorem2_torus_integral_limit_of_real_re_pos (d : ℕ)
    (A : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ) (u : ℂ)
    (hpos : ∀ θ ∈ torusCube d,
      ((fourierCharMatrix d A θ u).det).im = 0 ∧
        0 < ((fourierCharMatrix d A θ u).det).re) :
    Tendsto
      (fun N : ℕ+ ↦ @walkZetaInv d N.1 ⟨N.2.ne'⟩ A u)
      atTop
      (𝓝 (Complex.exp (torusUniformIntegral d
        fun θ ↦ Complex.log (fourierCharMatrix d A θ u).det))) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hzeta : ∀ N : ℕ+, @walkZetaInv 0 N.1 ⟨N.2.ne'⟩ A u = 1 := fun N ↦ by
      have : NeZero N.1 := ⟨N.2.ne'⟩
      have : IsEmpty (Fin (2 * 0)) := Fin.isEmpty
      rw [theorem2_finite_prod]
      simp [Matrix.det_isEmpty]
    have hint : (Complex.exp (torusUniformIntegral 0
        fun θ ↦ Complex.log (fourierCharMatrix 0 A θ u).det)) = 1 := by
      have : IsEmpty (Fin (2 * 0)) := Fin.isEmpty
      simp [torusUniformIntegral, Matrix.det_isEmpty]
    simp_rw [hzeta, hint]
    exact tendsto_const_nhds
  · refine theorem2_torus_integral_limit_pnat d hd A u
      (fun θ hθ ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (hpos θ hθ).2)) ?_
    have harg0 : ∀ θ ∈ torusHalfOpenCube d,
        Complex.arg (fourierCharMatrix d A θ u).det = 0 := fun θ hθ ↦ by
      have hp := hpos θ (torusHalfOpenCube_subset_torusCube d hθ)
      exact Complex.arg_eq_zero_iff.mpr ⟨hp.2.le, hp.1⟩
    rw [MeasureTheory.setIntegral_congr_fun (measurableSet_torusHalfOpenCube d) harg0]
    simp

/-- Pauli-$X$ unitary quantum walk coin $\sigma_x = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$
on $\mathbb{C}^2$ ($d = 1$). -/
def swapCoin : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ :=
  Matrix.of ![![0, 1], ![1, 0]]

/-- `swapCoin` is a $2 \times 2$ unitary quantum walk coin (`IsQuantumWalkCoin 1`). -/
theorem swapCoin_isQuantumWalkCoin : IsQuantumWalkCoin 1 swapCoin := by
  rw [isQuantumWalkCoin_def, Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapCoin, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]

/-- **Erratum 1 counterexample ($N \to \infty$ branch monodromy)**: for $d = 1$ with the Pauli-$X$
unitary coin $A = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ at $u = (1 + i)/2$,
$\det F(\theta, u) = 1 - i/2 \in \mathbb{C} \setminus (-\infty, 0]$ has strictly positive real
part $1$ uniformly in $\theta \in \mathbb{R}$, and $\exp(-\mathrm{unguardedLogZetaInv})$ converges
to $\exp(\int_{[0, 2\pi)} \log \det F \, d\Theta_{\mathrm{unif}}) = 1 - i/2$, yet
$\overline{\zeta}(A, T^1_N, u)^{-1}$ converges to the strictly positive real number
$\sqrt{5}/2$ and does **not** converge to
$\exp(\int_{[0, 2\pi)} \log \det F \, d\Theta_{\mathrm{unif}})$. -/
theorem erratum1_limit_branch_monodromy_counterexample :
    let u : ℂ := (1 + Complex.I) / 2
    IsQuantumWalkCoin 1 swapCoin ∧
      (∀ θ : Fin 1 → ℝ, (fourierCharMatrix 1 swapCoin θ u).det = 1 - Complex.I / 2) ∧
      (∀ θ ∈ torusCube 1, (fourierCharMatrix 1 swapCoin θ u).det ∈ Complex.slitPlane) ∧
      Tendsto (fun N : ℕ ↦ Complex.exp (-unguardedLogZetaInv 1 N swapCoin u)) atTop
        (𝓝 (Complex.exp (torusUniformIntegral 1
          fun θ ↦ Complex.log (fourierCharMatrix 1 swapCoin θ u).det))) ∧
      ¬ Tendsto (fun N : ℕ+ ↦ @walkZetaInv 1 N.1 ⟨N.2.ne'⟩ swapCoin u) atTop
        (𝓝 (Complex.exp (torusUniformIntegral 1
          fun θ ↦ Complex.log (fourierCharMatrix 1 swapCoin θ u).det))) := by
  intro u
  have hdet : ∀ θ : Fin 1 → ℝ, (fourierCharMatrix 1 swapCoin θ u).det = 1 - Complex.I / 2 := by
    intro θ
    rw [Matrix.det_fin_two]
    simp only [fourierCharMatrix_apply, fourierWalkBlock_apply, Matrix.one_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, coinProj_mul_apply]
    have he0 : evenCoinIdx 1 0 = 0 := rfl
    have ho0 : oddCoinIdx 1 0 = 1 := rfl
    rw [he0, ho0]
    simp only [swapCoin, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      zero_ne_one, ↓reduceIte, one_ne_zero, mul_zero, add_zero, zero_add, sub_zero, zero_sub]
    have hexp : Complex.exp (Complex.I * (θ 0 : ℂ)) * Complex.exp (-Complex.I * (θ 0 : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have h0 : Complex.I * (θ 0 : ℂ) + -Complex.I * (θ 0 : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero]
    have hu2 : u * u = Complex.I / 2 := by
      dsimp only [u]
      ring_nf
      rw [Complex.I_sq]
      ring
    calc (1 : ℂ) * 1 - -(u * (Complex.exp (Complex.I * (θ 0 : ℂ)) * 1)) *
            -(u * (Complex.exp (-Complex.I * (θ 0 : ℂ)) * 1))
        = 1 - (u * u) *
            (Complex.exp (Complex.I * (θ 0 : ℂ)) * Complex.exp (-Complex.I * (θ 0 : ℂ))) := by ring
      _ = 1 - Complex.I / 2 := by rw [hexp, mul_one, hu2]
  have hslit : ∀ θ ∈ torusCube 1, (fourierCharMatrix 1 swapCoin θ u).det ∈ Complex.slitPlane :=
    fun θ _ ↦ by
      rw [hdet θ]
      exact Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num))
  refine ⟨swapCoin_isQuantumWalkCoin, hdet, hslit,
    exp_neg_unguardedLogZetaInv_tendsto 1 swapCoin u hslit, ?_⟩
  rw [theorem2_torus_integral_limit_iff 1 le_rfl swapCoin u hslit]
  simp_rw [hdet]
  rw [MeasureTheory.setIntegral_const, smul_eq_mul]
  change (volume (torusHalfOpenCube 1)).toReal * Complex.arg (1 - Complex.I / 2) ≠ 0
  rw [volume_torusHalfOpenCube, pow_one, ENNReal.toReal_ofReal (by positivity)]
  have harg_lt : Complex.arg (1 - Complex.I / 2) < 0 :=
    Complex.arg_neg_iff.mpr (by norm_num)
  exact mul_ne_zero (by positivity) harg_lt.ne

end Papers.arxiv_2205_00457
