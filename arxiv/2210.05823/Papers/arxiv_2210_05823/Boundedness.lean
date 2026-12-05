module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Raymond Cheng and Christopher Felder,
"On Interpolation by Functions in \ell_A^p", arXiv:2210.05823 (v1),
https://arxiv.org/abs/2210.05823. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2210_05823.Pythagorean

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences

/-!
# Boundedness Conditions, Finite and Infinite Interpolation, and Riesz Systems in $\ell^p_A$

Section 3 (`\label{bnd-cond}`, lines 314--585, excluding Vinogradov's theorems) of Raymond Cheng
and Christopher Felder, *On Interpolation by Functions in $\ell_A^p$* (`arXiv:2210.05823v1`),
formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_05823.LpAnalytic.mobiusFactor`,
  `Papers.arxiv_2210_05823.LpAnalytic.finiteBlaschkeLagrange`,
  `Papers.arxiv_2210_05823.LpAnalytic.finiteInterpolant`: explicit finite Blaschke--Lagrange
  interpolant `\eqref{aitchast}` in $\ell^p_A$.
* `Papers.arxiv_2210_05823.LpAnalytic.vanishingSubspace`,
  `Papers.arxiv_2210_05823.LpAnalytic.finiteKernelCombo`,
  `Papers.arxiv_2210_05823.LpAnalytic.annihilator_vanishingSubspace_eq_span_evalKernel`:
  annihilator characterization $\mathscr{J}^\perp = \bigvee \{\Lambda_{z_0}, \dots, \Lambda_{z_N}\}$
  (Lemma 3.2).
* `Papers.arxiv_2210_05823.LpAnalytic.finiteInterpDualSup`,
  `Papers.arxiv_2210_05823.LpAnalytic.sInf_norm_finiteInterp_eq_finiteInterpDualSup`,
  `Papers.arxiv_2210_05823.LpAnalytic.exists_norm_le_one_finiteInterp_iff`,
  `Papers.arxiv_2210_05823.LpAnalytic.exists_apply_eq_iff_exists_tendsto_finiteInterpDualSup`:
  finite and infinite interpolation duality criteria (Propositions 3.3 and 3.4).
* `Papers.arxiv_2210_05823.LpAnalytic.isUniversalInterpSeq_of_isLowerKernelBounded`,
  `Papers.arxiv_2210_05823.LpAnalytic.isUniversalInterpSeq_iff_isLowerKernelBounded`,
  `Papers.arxiv_2210_05823.LpAnalytic.isUpperKernelBounded_iff_forall_memℓp`,
  `Papers.arxiv_2210_05823.LpAnalytic.isRieszSequence_iff_isUniversalInterpSeq_and_memℓp`:
  sufficiency and necessity of `(LB)` for universal interpolation (Corollary 3.6) and the repaired
  Riesz-system equivalence (Theorem 3.13).
* `Papers.arxiv_2210_05823.LpAnalytic.isPreZeroSet_of_isUniversalInterpSeq`: universal
  interpolation sequences are pre-zero sets (Proposition 3.14).

## Source correspondence

* `Cheng_Felder_Interpolation.tex`, Section 3 (`\eqref{aitchast}`, lines 327--331):
  `LpAnalytic.finiteInterpolant`, `LpAnalytic.finiteInterpolant_apply`.
* `Cheng_Felder_Interpolation.tex`, Section 3 (`\label{lookoverthere}`, Lemma 3.2):
  `LpAnalytic.annihilator_vanishingSubspace_eq_span_evalKernel`.
* `Cheng_Felder_Interpolation.tex`, Section 3 (`\label{interpropn}`, Proposition 3.3):
  `LpAnalytic.sInf_norm_finiteInterp_eq_finiteInterpDualSup`,
  `LpAnalytic.exists_norm_le_one_finiteInterp_iff_sSup_le_one`,
  `LpAnalytic.exists_norm_le_one_finiteInterp_iff`.
* `Cheng_Felder_Interpolation.tex`, Section 3 (`\label{interpinfcase}`, Proposition 3.4):
  `LpAnalytic.exists_apply_eq_iff_exists_tendsto_finiteInterpDualSup`,
  `LpAnalytic.exists_apply_eq_iff_bddAbove_finiteInterpDualSup`,
  `LpAnalytic.exists_apply_eq_iff_exists_bound`.
* `Cheng_Felder_Interpolation.tex`, Section 3 (`\label{suffcondinterp}`, Corollary 3.6):
  `LpAnalytic.isUniversalInterpSeq_of_isLowerKernelBounded`.
* `Cheng_Felder_Interpolation.tex`, Section 3 (`\label{interprieszbas}`, Theorem 3.13):
  `LpAnalytic.isUniversalInterpSeq_iff_isLowerKernelBounded`,
  `LpAnalytic.isRieszSequence_iff_isUniversalInterpSeq_and_memℓp`.
* `Cheng_Felder_Interpolation.tex`, Section 3 (Proposition 3.14, lines 576--584):
  `LpAnalytic.isPreZeroSet_of_isUniversalInterpSeq`.

## Formalization Notes

* **Theorem 3.13 (`\label{interprieszbas}`, `arXiv:2210.05823v1`, lines 537--570)**: The statement
  asserts that a sequence $Z \subset \mathbb{D}$ of distinct points is a universal interpolation
  sequence for $\ell^p_A$ if and only if $\{\Lambda_{z_k} / \|\Lambda_{z_k}\|_q\}$ is a Riesz
  system in $\ell^q_A$. In the proof (lines 543--548), the weighted evaluation operator
  $T f = (f(z_k) / \|\Lambda_{z_k}\|_q)_{k=0}^\infty$ is tacitly assumed to map $\ell^p_A$ into
  $\ell^p$ whenever $Z$ is universal interpolating. In fact, universal interpolation is equivalent
  solely to the lower kernel bound `(LB)` (`isUniversalInterpSeq_iff_isLowerKernelBounded`), whereas
  the Riesz-system property requires in addition the Carleson-type embedding $T(\ell^p_A) \subseteq
  \ell^p$ (`isRieszSequence_iff_isUniversalInterpSeq_and_memℓp`). For every $1 < p < 2$ ($q > 2$),
  shell packets of roots of unity yield universal interpolation sequences satisfying `(LB)` while
  violating `(UB)` and hence failing to form a Riesz system.
-/

public section

namespace Papers.arxiv_2210_05823

open Complex Filter Metric Set
open scoped ComplexConjugate ENNReal NNReal Real Topology

namespace LpAnalytic

/-! ### Finite Blaschke--Lagrange Interpolant (`\eqref{aitchast}`) and Kernel Independence -/

section FiniteInterpolant

private lemma one_sub_conj_mul_ne_zero {a ζ : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hζ : ζ ∈ ball (0 : ℂ) 1) : 1 - starRingEnd ℂ a * ζ ≠ 0 := fun h0 ↦ by
  have h1 : (1 : ℝ) = ‖starRingEnd ℂ a * ζ‖ := by rw [← norm_one (α := ℂ), sub_eq_zero.mp h0]
  have hlt : ‖starRingEnd ℂ a * ζ‖ < 1 := by
    rw [norm_mul, norm_conj]
    calc ‖a‖ * ‖ζ‖ ≤ ‖a‖ * 1 :=
          mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hζ).le (norm_nonneg a)
      _ < 1 := by linarith [mem_ball_zero_iff.mp ha]
  exact hlt.ne h1.symm

/-- Disk automorphism factor $\zeta \mapsto \frac{\zeta - a}{1 - \overline{a} \zeta}$ as an element
of $\ell^1_A$ for $a \in B(0, 1)$. -/
noncomputable def mobiusFactor (a : ℂ) (ha : a ∈ ball (0 : ℂ) 1) : LpAnalytic 1 :=
  l1Mul 1 (monomial 1 1 1 - const 1 a) (evalKernel 1 (starRingEnd ℂ a) (by simpa using ha))

theorem mobiusFactor_def (a : ℂ) (ha : a ∈ ball (0 : ℂ) 1) :
    mobiusFactor a ha = l1Mul 1 (monomial 1 1 1 - const 1 a)
      (evalKernel 1 (starRingEnd ℂ a) (by simpa using ha)) := by rfl

@[simp, grind =] theorem mobiusFactor_apply_of_mem (a : ℂ) (ha : a ∈ ball (0 : ℂ) 1) {ζ : ℂ}
    (hζ : ζ ∈ ball (0 : ℂ) 1) :
    mobiusFactor a ha ζ = (ζ - a) / (1 - starRingEnd ℂ a * ζ) := by
  rw [mobiusFactor_def, l1Mul_apply, sub_apply, monomial_apply_of_mem 1 1 1 hζ,
    const_apply_of_mem 1 a hζ, evalKernel_apply 1 _ _ hζ, one_mul, pow_one, div_eq_mul_inv]

private noncomputable def blaschkePrefix (z : ℕ → ℂ) (k : ℕ) :
    ∀ n : ℕ, (∀ j < n, z j ∈ ball (0 : ℂ) 1) → LpAnalytic 1
  | 0, _ => const 1 1
  | n + 1, h =>
    let prev := blaschkePrefix z k n (fun j hj ↦ h j (Nat.lt_succ_of_lt hj))
    if n = k then prev else l1Mul 1 (mobiusFactor (z n) (h n (Nat.lt_succ_self n))) prev

private lemma blaschkePrefix_apply_of_mem (z : ℕ → ℂ) (k : ℕ) :
    ∀ (n : ℕ) (h : ∀ j < n, z j ∈ ball (0 : ℂ) 1) {ζ : ℂ}, ζ ∈ ball (0 : ℂ) 1 →
      blaschkePrefix z k n h ζ =
        ∏ j ∈ (Finset.range n).erase k, ((ζ - z j) / (1 - starRingEnd ℂ (z j) * ζ))
  | 0, _, _, hζ => by simp [blaschkePrefix, hζ]
  | n + 1, h, ζ, hζ => by
    have ih := blaschkePrefix_apply_of_mem z k n (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)) hζ
    by_cases hnk : n = k
    · subst hnk
      have herase : (Finset.range (n + 1)).erase n = (Finset.range n).erase n := by
        ext j; simp only [Finset.mem_erase, Finset.mem_range]; omega
      simp [blaschkePrefix, ih, herase]
    · have herase : (Finset.range (n + 1)).erase k = insert n ((Finset.range n).erase k) := by
        ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]; omega
      simp only [blaschkePrefix, hnk, ↓reduceIte, l1Mul_apply, mobiusFactor_apply_of_mem _ _ hζ,
        ih, herase, Finset.prod_insert (by simp : n ∉ (Finset.range n).erase k)]

/-- Finite Blaschke product $B_k \in \ell^1_A$ with simple zeros at
$\{z_0, \dots, z_N\} \setminus \{z_k\}$ (`\eqref{aitchast}`). -/
noncomputable def finiteBlaschkeLagrange (N : ℕ) (z : ℕ → ℂ)
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) (k : ℕ) : LpAnalytic 1 :=
  blaschkePrefix z k (N + 1) (fun j hj ↦ hz j (Nat.lt_succ_iff.mp hj))

theorem finiteBlaschkeLagrange_apply_of_mem {N : ℕ} {z : ℕ → ℂ}
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) (k : ℕ) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    finiteBlaschkeLagrange N z hz k ζ =
      ∏ j ∈ (Finset.range (N + 1)).erase k, ((ζ - z j) / (1 - starRingEnd ℂ (z j) * ζ)) :=
  blaschkePrefix_apply_of_mem z k (N + 1) _ hζ

private lemma finiteBlaschkeLagrange_apply_self_ne_zero {N : ℕ} {z : ℕ → ℂ}
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) (hinj : Set.InjOn z (Set.Iic N)) {k : ℕ}
    (hk : k ≤ N) : finiteBlaschkeLagrange N z hz k (z k) ≠ 0 := by
  rw [finiteBlaschkeLagrange_apply_of_mem hz k (hz k hk)]
  refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  have hj_ne : j ≠ k := (Finset.mem_erase.mp hj).1
  have hj_le : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hj).2)
  exact div_ne_zero (sub_ne_zero.mpr fun heq ↦ hj_ne (hinj hj_le hk heq.symm))
    (one_sub_conj_mul_ne_zero (hz j hj_le) (hz k hk))

private lemma finiteBlaschkeLagrange_apply_of_ne {N : ℕ} {z : ℕ → ℂ}
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) {k m : ℕ} (hm : m ≤ N) (hmk : m ≠ k) :
    finiteBlaschkeLagrange N z hz k (z m) = 0 := by
  rw [finiteBlaschkeLagrange_apply_of_mem hz k (hz m hm)]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hmk, Finset.mem_range.mpr (by omega)⟩) (by simp)

/-- Explicit finite Blaschke--Lagrange interpolant
$h_*(z) = \sum_{k=0}^N w_k B_k(z) / B_k(z_k) \in \ell^p_A$ (`\eqref{aitchast}`). -/
noncomputable def finiteInterpolant (p : ℝ) [Fact (1 ≤ p)] (N : ℕ) (z : ℕ → ℂ)
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) (w : ℕ → ℂ) : LpAnalytic p :=
  ∑ k ∈ Finset.range (N + 1),
    (w k / finiteBlaschkeLagrange N z hz k (z k)) •
      l1Mul p (finiteBlaschkeLagrange N z hz k) (const p 1)

theorem finiteInterpolant_def (p : ℝ) [Fact (1 ≤ p)] (N : ℕ) (z : ℕ → ℂ)
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) (w : ℕ → ℂ) :
    finiteInterpolant p N z hz w = ∑ k ∈ Finset.range (N + 1),
      (w k / finiteBlaschkeLagrange N z hz k (z k)) •
        l1Mul p (finiteBlaschkeLagrange N z hz k) (const p 1) := by rfl

private lemma sum_apply {p : ℝ} {ι : Type*} (s : Finset ι) (F : ι → LpAnalytic p) (ζ : ℂ) :
    (∑ i ∈ s, F i) ζ = ∑ i ∈ s, F i ζ := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s his ih => rw [Finset.sum_insert his, add_apply, ih, Finset.sum_insert his]

/-- The finite Blaschke--Lagrange interpolant $h_* \in \ell^p_A$ satisfies $h_*(z_m) = w_m$ for all
$0 \le m \le N$ whenever $z_0, \dots, z_N \in B(0, 1)$ are distinct (`\eqref{aitchast}`). -/
@[simp] theorem finiteInterpolant_apply (p : ℝ) [Fact (1 ≤ p)] {N : ℕ} {z : ℕ → ℂ}
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) (hinj : Set.InjOn z (Set.Iic N)) (w : ℕ → ℂ)
    {m : ℕ} (hm : m ≤ N) : finiteInterpolant p N z hz w (z m) = w m := by
  rw [finiteInterpolant_def, sum_apply, Finset.sum_eq_single m]
  · rw [smul_apply, l1Mul_apply, const_apply_of_mem p 1 (hz m hm), mul_one,
      div_mul_cancel₀ _ (finiteBlaschkeLagrange_apply_self_ne_zero hz hinj hm)]
  · intro k _ hkm
    rw [smul_apply, l1Mul_apply, finiteBlaschkeLagrange_apply_of_ne hz hm hkm.symm,
      zero_mul, mul_zero]
  · intro hm_not; exact absurd (Finset.mem_range.mpr (by omega)) hm_not

/-- Finite linear combination $\sum_{k=0}^N \beta_k \Lambda_{z_k} \in \ell^q_A$ of point-evaluation
kernels. -/
noncomputable def finiteKernelCombo (q : ℝ) [Fact (1 ≤ q)] (N : ℕ) (z : ℕ → ℂ)
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) (β : ℕ → ℂ) : LpAnalytic q :=
  ∑ k : Fin (N + 1), β k • evalKernel q (z k) (hz k (Nat.lt_succ_iff.mp k.isLt))

theorem finiteKernelCombo_def (q : ℝ) [Fact (1 ≤ q)] (N : ℕ) (z : ℕ → ℂ)
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) (β : ℕ → ℂ) :
    finiteKernelCombo q N z hz β =
      ∑ k : Fin (N + 1), β k • evalKernel q (z k) (hz k (Nat.lt_succ_iff.mp k.isLt)) := by rfl

/-- When $z_k \in B(0, 1)$ holds for all $k \in \mathbb{N}$, `finiteKernelCombo` coincides with the
standard `Finset.range (N + 1)` sum. -/
theorem finiteKernelCombo_eq_sum_range (q : ℝ) [Fact (1 ≤ q)] (N : ℕ) {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (β : ℕ → ℂ) :
    finiteKernelCombo q N z (fun k _ ↦ hz k) β =
      ∑ k ∈ Finset.range (N + 1), β k • evalKernel q (z k) (hz k) :=
  Fin.sum_univ_eq_sum_range (fun k ↦ β k • evalKernel q (z k) (hz k)) (N + 1)

private lemma summable_l1_pairing (q : ℝ) [Fact (1 ≤ q)] (f : LpAnalytic 1) (g : LpAnalytic q) :
    Summable (fun n : ℕ ↦ ‖f.coeff n * g.coeff n‖) := by
  have hf : Summable (fun n : ℕ ↦ ‖f.coeff n‖) := by simpa using f.summable_norm_coeff_rpow
  refine (hf.mul_right ‖g‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (g.norm_coeff_le_norm n) (norm_nonneg _)

private lemma norm_pairing_l1_le (q : ℝ) [Fact (1 ≤ q)] (f : LpAnalytic 1) (g : LpAnalytic q) :
    ‖pairing f g‖ ≤ ‖f‖ * ‖g‖ := by
  have hf : Summable (fun n : ℕ ↦ ‖f.coeff n‖) := by simpa using f.summable_norm_coeff_rpow
  have hf1 : ∑' n : ℕ, ‖f.coeff n‖ = ‖f‖ := by
    have h := f.norm_rpow_eq_tsum; simp only [Real.rpow_one] at h; exact h.symm
  rw [pairing_def]
  refine (norm_tsum_le_tsum_norm (summable_l1_pairing q f g)).trans ?_
  refine ((summable_l1_pairing q f g).tsum_le_tsum (fun n ↦ ?_) (hf.mul_right ‖g‖)).trans_eq ?_
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (g.norm_coeff_le_norm n) (norm_nonneg _)
  · rw [tsum_mul_right, hf1]

/-- Pairing any $f \in \ell^p_A$ ($p > 1$, Hölder conjugate to $q$) against
$\sum_{k=0}^N \beta_k \Lambda_{z_k}$ yields $\sum_{k=0}^N \beta_k f(z_k)$. -/
theorem pairing_finiteKernelCombo {p q : ℝ} [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (f : LpAnalytic p) (N : ℕ) {z : ℕ → ℂ}
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) (β : ℕ → ℂ) :
    pairing f (finiteKernelCombo q N z hz β) = ∑ k ∈ Finset.range (N + 1), β k * f (z k) := by
  have hsum : ∀ s : Finset (Fin (N + 1)),
      pairing f (∑ k ∈ s, β k • evalKernel q (z k) (hz k (Nat.lt_succ_iff.mp k.isLt))) =
        ∑ k ∈ s, β k * f (z k) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hks ih =>
      rw [Finset.sum_insert hks, pairing_add_right hpq, pairing_smul_right, pairing_evalKernel, ih,
        Finset.sum_insert hks]
  rw [finiteKernelCombo_def, hsum Finset.univ]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ β k * f (z k)) (N + 1)

private lemma pairing_l1_finiteKernelCombo (q : ℝ) [Fact (1 ≤ q)] (f : LpAnalytic 1) (N : ℕ)
    {z : ℕ → ℂ} (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) (β : ℕ → ℂ) :
    pairing f (finiteKernelCombo q N z hz β) = ∑ k ∈ Finset.range (N + 1), β k * f (z k) := by
  have hadd (g₁ g₂ : LpAnalytic q) : pairing f (g₁ + g₂) = pairing f g₁ + pairing f g₂ := by
    simp_rw [pairing_def, coeff_add, mul_add]
    exact (summable_l1_pairing q f g₁).of_norm.tsum_add (summable_l1_pairing q f g₂).of_norm
  have hsum : ∀ s : Finset (Fin (N + 1)),
      pairing f (∑ k ∈ s, β k • evalKernel q (z k) (hz k (Nat.lt_succ_iff.mp k.isLt))) =
        ∑ k ∈ s, β k * f (z k) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hks ih =>
      rw [Finset.sum_insert hks, hadd, pairing_smul_right, pairing_evalKernel, ih,
        Finset.sum_insert hks]
  rw [finiteKernelCombo_def, hsum Finset.univ]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ β k * f (z k)) (N + 1)

/-- Linear independence of evaluation kernels $\{\Lambda_{z_0}, \dots, \Lambda_{z_N}\}$ in
$\ell^q_A$ ($q \ge 1$) for distinct points $z_0, \dots, z_N \in B(0, 1)$. -/
theorem linearIndependent_evalKernel (q : ℝ) [Fact (1 ≤ q)] {N : ℕ} {z : ℕ → ℂ}
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) (hinj : Set.InjOn z (Set.Iic N)) :
    LinearIndependent ℂ (fun k : Fin (N + 1) ↦
      evalKernel q (z k) (hz k (Nat.lt_succ_iff.mp k.isLt))) := by
  rw [Fintype.linearIndependent_iff]; intro β h0 j
  let w : ℕ → ℂ := fun m ↦ if m = j.1 then 1 else 0
  let f : LpAnalytic 1 := finiteInterpolant 1 N z hz w
  let β' : ℕ → ℂ := fun m ↦ if h : m < N + 1 then β ⟨m, h⟩ else 0
  have hp := pairing_l1_finiteKernelCombo q f N hz β'
  have hcombo : finiteKernelCombo q N z hz β' =
      ∑ k : Fin (N + 1), β k • evalKernel q (z k) (hz k (Nat.lt_succ_iff.mp k.isLt)) := by
    rw [finiteKernelCombo_def]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [β']; omega
  rw [hcombo, h0, pairing_zero_right] at hp
  have hrhs : (∑ k ∈ Finset.range (N + 1), β' k * f (z k)) = β j := by
    rw [Finset.sum_eq_single j.1]
    · simp [β', f, finiteInterpolant_apply 1 hz hinj w (Nat.lt_succ_iff.mp j.isLt), w]; omega
    · intro m hm hmj
      have hm_le : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      simp [f, finiteInterpolant_apply 1 hz hinj w hm_le, w, hmj]
    · intro hj_not; exact absurd (Finset.mem_range.mpr j.isLt) hj_not
  exact (hp.trans hrhs).symm

/-- For distinct $z_0, \dots, z_N \in B(0, 1)$, $\sum_{k=0}^N \beta_k \Lambda_{z_k} = 0$ iff
$\beta_k = 0$ for all $k \le N$. -/
theorem finiteKernelCombo_eq_zero_iff (q : ℝ) [Fact (1 ≤ q)] {N : ℕ} {z : ℕ → ℂ}
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) (hinj : Set.InjOn z (Set.Iic N)) (β : ℕ → ℂ) :
    finiteKernelCombo q N z hz β = 0 ↔ ∀ k ≤ N, β k = 0 := by
  rw [finiteKernelCombo_def]
  refine ⟨fun h0 k hk ↦ Fintype.linearIndependent_iff.mp (linearIndependent_evalKernel q hz hinj)
    (fun j ↦ β j.1) h0 ⟨k, Nat.lt_succ_of_le hk⟩, fun h0 ↦ ?_⟩
  exact Finset.sum_eq_zero fun k _ ↦ by simp [h0 k.1 (Nat.lt_succ_iff.mp k.isLt)]

/-- Strict positivity $\|\sum_{k=0}^N \beta_k \Lambda_{z_k}\|_q > 0$ whenever some $\beta_k \ne 0$
($k \le N$) and $z_0, \dots, z_N \in B(0, 1)$ are distinct. -/
theorem norm_finiteKernelCombo_pos (q : ℝ) [Fact (1 ≤ q)] {N : ℕ} {z : ℕ → ℂ}
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) (hinj : Set.InjOn z (Set.Iic N)) {β : ℕ → ℂ}
    (hβ : ∃ k ≤ N, β k ≠ 0) : 0 < ‖finiteKernelCombo q N z hz β‖ :=
  norm_pos_iff.mpr fun h0 ↦
    let ⟨k, hk, hβk⟩ := hβ
    hβk ((finiteKernelCombo_eq_zero_iff q hz hinj β).mp h0 k hk)

end FiniteInterpolant

/-! ### Lemma 3.2: Annihilator of the Finite Vanishing Subspace -/

section VanishingAnnihilator

/-- Subspace $\mathscr{J} = \{f \in \ell^p_A : \forall k \le N, f(z_k) = 0\}$ of functions
vanishing on $\{z_0, \dots, z_N\}$. -/
def vanishingSubspace (p : ℝ) (N : ℕ) (z : ℕ → ℂ) : Submodule ℂ (LpAnalytic p) where
  carrier := {f : LpAnalytic p | ∀ k ≤ N, f (z k) = 0}
  add_mem' hf hg k hk := by rw [add_apply, hf k hk, hg k hk, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c f hf k hk := by rw [smul_apply, hf k hk, mul_zero]

theorem vanishingSubspace_def (p : ℝ) (N : ℕ) (z : ℕ → ℂ) :
    (vanishingSubspace p N z : Set (LpAnalytic p)) = {f | ∀ k ≤ N, f (z k) = 0} := by rfl

@[simp, grind =] theorem mem_vanishingSubspace_iff {p : ℝ} {N : ℕ} {z : ℕ → ℂ}
    {f : LpAnalytic p} : f ∈ vanishingSubspace p N z ↔ ∀ k ≤ N, f (z k) = 0 := by rfl

/-- Closedness of `vanishingSubspace p N z` in $\ell^p_A$ ($p \ge 1$). -/
theorem isClosed_vanishingSubspace (p : ℝ) [Fact (1 ≤ p)] (N : ℕ) {z : ℕ → ℂ}
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) :
    IsClosed (vanishingSubspace p N z : Set (LpAnalytic p)) := by
  have heq : (vanishingSubspace p N z : Set (LpAnalytic p)) =
      ⋂ k : Fin (N + 1), {f : LpAnalytic p |
        evalCLM p (z k) (hz k (Nat.lt_succ_iff.mp k.isLt)) f = 0} := by
    ext f; simp only [SetLike.mem_coe, mem_vanishingSubspace_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, evalCLM_apply]
    exact ⟨fun h k ↦ h k.1 (Nat.lt_succ_iff.mp k.isLt),
      fun h k hk ↦ h ⟨k, Nat.lt_succ_of_le hk⟩⟩
  rw [heq]; exact isClosed_iInter fun _ ↦ isClosed_eq (evalCLM p _ _).continuous continuous_const

/-- **Lemma 3.2** of `Cheng_Felder_Interpolation.tex`: for Hölder
conjugate $1 < p, q < \infty$ and points $z_0, \dots, z_N \in B(0, 1)$, the annihilator in
$\ell^q_A$ of $\mathscr{J} = \{f \in \ell^p_A : \forall k \le N, f(z_k) = 0\}$ equals the linear
span of $\{\Lambda_{z_0}, \dots, \Lambda_{z_N}\}$. -/
theorem annihilator_vanishingSubspace_eq_span_evalKernel {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {N : ℕ} {z : ℕ → ℂ} (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) :
    {g : LpAnalytic q | ∀ f ∈ vanishingSubspace p N z, pairing f g = 0} =
      (Submodule.span ℂ (Set.range fun k : Fin (N + 1) ↦
        evalKernel q (z k) (hz k (Nat.lt_succ_iff.mp k.isLt))) : Set (LpAnalytic q)) := by
  let S : Submodule ℂ (LpAnalytic q) := Submodule.span ℂ (Set.range fun k : Fin (N + 1) ↦
    evalKernel q (z k) (hz k (Nat.lt_succ_iff.mp k.isLt)))
  have hS_ann : ∀ m ∈ S, ∀ f ∈ vanishingSubspace p N z, pairing f m = 0 := fun m hm f hf ↦ by
    refine Submodule.span_induction (p := fun m _ ↦ pairing f m = 0) ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨k, rfl⟩; rw [pairing_evalKernel]; exact hf k.1 (Nat.lt_succ_iff.mp k.isLt)
    · simp
    · intro g₁ g₂ _ _ h₁ h₂; rw [pairing_add_right hpq, h₁, h₂, add_zero]
    · intro c g _ hg; rw [pairing_smul_right, hg, mul_zero]
  ext g; simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  refine ⟨fun hg ↦ ?_, fun hg f hf ↦ hS_ann g hg f hf⟩
  have hS_fin : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  obtain ⟨m₀, ⟨hm₀S, hm₀_min⟩, -⟩ :=
    existsUnique_metricProjection_submodule hpq.symm.lt S.isClosed_of_finiteDimensional g
  have horth := (metricProjection_iff_forall_isBirkhoffOrthogonal hm₀S).mp hm₀_min
  let r : LpAnalytic q := g - m₀
  have hr_van : r.dualSignedPow hpq.symm ∈ vanishingSubspace p N z := by
    rw [mem_vanishingSubspace_iff]; intro k hk
    have hk_mem : evalKernel q (z k) (hz k hk) ∈ S :=
      Submodule.subset_span ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩
    have h0 := (isBirkhoffOrthogonal_iff_pairing_dualSignedPow_eq_zero hpq.symm).mp
      (horth _ hk_mem)
    rwa [pairing_comm, pairing_evalKernel] at h0
  have hr_pair : pairing (r.dualSignedPow hpq.symm) r = 0 := by
    dsimp [r]; rw [pairing_sub_right hpq, hg _ hr_van, hS_ann m₀ hm₀S _ hr_van, sub_self]
  rw [pairing_dualSignedPow_self hpq.symm, ofReal_eq_zero,
    Real.rpow_eq_zero (norm_nonneg r) hpq.symm.ne_zero, norm_eq_zero] at hr_pair
  rwa [show g = m₀ from sub_eq_zero.mp hr_pair]

/-- Explicit `finiteKernelCombo` form of Lemma 3.2. -/
theorem forall_pairing_vanishingSubspace_eq_zero_iff {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {N : ℕ} {z : ℕ → ℂ} (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1)
    {g : LpAnalytic q} :
    (∀ f ∈ vanishingSubspace p N z, pairing f g = 0) ↔
      ∃ β : ℕ → ℂ, g = finiteKernelCombo q N z hz β := by
  change g ∈ {g : LpAnalytic q | ∀ f ∈ vanishingSubspace p N z, pairing f g = 0} ↔ _
  rw [annihilator_vanishingSubspace_eq_span_evalKernel hpq hz, SetLike.mem_coe,
    Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨fun k ↦ if hk : k < N + 1 then c ⟨k, hk⟩ else 0, ?_⟩,
    fun ⟨β, hβ⟩ ↦ ⟨fun k ↦ β k.1, ?_⟩⟩
  · rw [← hc, finiteKernelCombo_def]; exact Finset.sum_congr rfl fun k _ ↦ by simp [k.isLt]
  · rw [hβ, finiteKernelCombo_def]

end VanishingAnnihilator

/-! ### Proposition 3.3: Finite Interpolation Duality -/

section FiniteInterpolationDuality

/-- Finite dual-ratio supremum
$\sup_{\beta \ne 0} \frac{|\sum_{k=0}^N \beta_k w_k|}{\|\sum_{k=0}^N \beta_k \Lambda_{z_k}\|_q}$
appearing in Propositions 3.3 and 3.4. -/
noncomputable def finiteInterpDualSup (q : ℝ) [Fact (1 ≤ q)] (N : ℕ) (z : ℕ → ℂ)
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) (w : ℕ → ℂ) : ℝ :=
  sSup {r : ℝ | ∃ β : ℕ → ℂ, (∃ k ≤ N, β k ≠ 0) ∧
    r = ‖∑ k ∈ Finset.range (N + 1), β k * w k‖ / ‖finiteKernelCombo q N z hz β‖}

theorem finiteInterpDualSup_def (q : ℝ) [Fact (1 ≤ q)] (N : ℕ) (z : ℕ → ℂ)
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) (w : ℕ → ℂ) :
    finiteInterpDualSup q N z hz w = sSup {r : ℝ | ∃ β : ℕ → ℂ, (∃ k ≤ N, β k ≠ 0) ∧
      r = ‖∑ k ∈ Finset.range (N + 1), β k * w k‖ / ‖finiteKernelCombo q N z hz β‖} := by rfl

private lemma dualRatio_le_norm_of_interp {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {N : ℕ} {z : ℕ → ℂ} (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1)
    {w : ℕ → ℂ} {h : LpAnalytic p} (hh : ∀ k ≤ N, h (z k) = w k) (β : ℕ → ℂ) :
    ‖∑ k ∈ Finset.range (N + 1), β k * w k‖ / ‖finiteKernelCombo q N z hz β‖ ≤ ‖h‖ := by
  rcases eq_or_lt_of_le (norm_nonneg (finiteKernelCombo q N z hz β)) with h0 | hpos
  · rw [← h0, div_zero]; exact norm_nonneg h
  · rw [div_le_iff₀ hpos]
    have heq : (∑ k ∈ Finset.range (N + 1), β k * w k) =
        pairing h (finiteKernelCombo q N z hz β) := by
      rw [pairing_finiteKernelCombo hpq]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hh k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    rw [heq]; exact norm_pairing_le hpq h _

/-- The set of finite dual ratios is bounded above whenever $z_0, \dots, z_N \in B(0, 1)$ are
distinct. -/
theorem bddAbove_finiteInterpDualSet (q : ℝ) [Fact (1 ≤ q)] {N : ℕ} {z : ℕ → ℂ}
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) (hinj : Set.InjOn z (Set.Iic N)) (w : ℕ → ℂ) :
    BddAbove {r : ℝ | ∃ β : ℕ → ℂ, (∃ k ≤ N, β k ≠ 0) ∧
      r = ‖∑ k ∈ Finset.range (N + 1), β k * w k‖ / ‖finiteKernelCombo q N z hz β‖} := by
  rcases eq_or_lt_of_le (Fact.out : 1 ≤ q) with hq1 | hq1
  · subst hq1
    let f : LpAnalytic 1 := finiteInterpolant 1 N z hz w
    refine ⟨‖f‖, ?_⟩; rintro r ⟨β, hβ, rfl⟩
    rw [div_le_iff₀ (norm_finiteKernelCombo_pos 1 hz hinj hβ)]
    have heq : (∑ k ∈ Finset.range (N + 1), β k * w k) =
        pairing f (finiteKernelCombo 1 N z hz β) := by
      rw [pairing_l1_finiteKernelCombo 1]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [finiteInterpolant_apply 1 hz hinj w (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    rw [heq]; exact norm_pairing_l1_le 1 f _
  · let p := q.conjExponent
    have hpq : p.HolderConjugate q := (Real.HolderConjugate.conjExponent hq1).symm
    let _ : Fact (1 ≤ p) := ⟨hpq.lt.le⟩
    refine ⟨‖finiteInterpolant p N z hz w‖, ?_⟩; rintro r ⟨β, _, rfl⟩
    exact dualRatio_le_norm_of_interp hpq hz (fun _ hk ↦ finiteInterpolant_apply p hz hinj w hk) β

theorem finiteInterpDualSup_nonneg (q : ℝ) [Fact (1 ≤ q)] {N : ℕ} {z : ℕ → ℂ}
    (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1) (hinj : Set.InjOn z (Set.Iic N)) (w : ℕ → ℂ) :
    0 ≤ finiteInterpDualSup q N z hz w := by
  let β₀ : ℕ → ℂ := fun k ↦ if k = 0 then 1 else 0
  exact (div_nonneg (norm_nonneg _) (norm_nonneg _)).trans
    (le_csSup (bddAbove_finiteInterpDualSet q hz hinj w)
      ⟨β₀, ⟨0, Nat.zero_le N, by simp [β₀]⟩, rfl⟩)

/-- Unique minimum-norm interpolant in $\ell^p_A$ ($1 < p < \infty$) for a finite set of distinct
points $z_0, \dots, z_N \in B(0, 1)$, with norm equal to `finiteInterpDualSup`. -/
theorem existsUnique_minNorm_finiteInterp {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {N : ℕ} {z : ℕ → ℂ} (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1)
    (hinj : Set.InjOn z (Set.Iic N)) (w : ℕ → ℂ) :
    ∃! h₀ : LpAnalytic p, (∀ k ≤ N, h₀ (z k) = w k) ∧
      (∀ h : LpAnalytic p, (∀ k ≤ N, h (z k) = w k) → ‖h₀‖ ≤ ‖h‖) ∧
      ‖h₀‖ = finiteInterpDualSup q N z hz w := by
  let h_ast := finiteInterpolant p N z hz w
  have hh_ast : ∀ k ≤ N, h_ast (z k) = w k := fun k hk ↦ finiteInterpolant_apply p hz hinj w hk
  obtain ⟨J₀, ⟨hJ₀_mem, hJ₀_min⟩, hJ₀_uniq⟩ :=
    existsUnique_metricProjection_submodule hpq.lt (isClosed_vanishingSubspace p N hz) h_ast
  let h₀ : LpAnalytic p := h_ast - J₀
  have hh₀ : ∀ k ≤ N, h₀ (z k) = w k := fun k hk ↦ by
    rw [sub_apply, hh_ast k hk, mem_vanishingSubspace_iff.mp hJ₀_mem k hk, sub_zero]
  have hh₀_min : ∀ h : LpAnalytic p, (∀ k ≤ N, h (z k) = w k) → ‖h₀‖ ≤ ‖h‖ := fun h hh ↦ by
    have hdiff : h_ast - h ∈ vanishingSubspace p N z := by
      rw [mem_vanishingSubspace_iff]; intro k hk; rw [sub_apply, hh_ast k hk, hh k hk, sub_self]
    simpa [h₀, sub_sub_cancel] using hJ₀_min (h_ast - h) hdiff
  have hh₀_eq : ‖h₀‖ = finiteInterpDualSup q N z hz w := by
    apply le_antisymm
    · rcases eq_or_ne h₀ 0 with hh₀0 | hh₀_ne
      · rw [hh₀0, norm_zero]; exact finiteInterpDualSup_nonneg q hz hinj w
      · have horth := (metricProjection_iff_forall_isBirkhoffOrthogonal hJ₀_mem).mp hJ₀_min
        have hann : ∀ f ∈ vanishingSubspace p N z, pairing f (h₀.dualSignedPow hpq) = 0 :=
          fun f hf ↦ (isBirkhoffOrthogonal_iff_pairing_dualSignedPow_eq_zero hpq).mp (horth f hf)
        obtain ⟨β, hβ_eq⟩ := (forall_pairing_vanishingSubspace_eq_zero_iff hpq hz).mp hann
        have hdual_ne : h₀.dualSignedPow hpq ≠ 0 := (dualSignedPow_eq_zero_iff hpq).not.mpr hh₀_ne
        have hβ_ne : ∃ k ≤ N, β k ≠ 0 := by
          by_contra! hβ0
          exact hdual_ne (hβ_eq.trans ((finiteKernelCombo_eq_zero_iff q hz hinj β).mpr hβ0))
        have hpos : 0 < ‖h₀‖ := norm_pos_iff.mpr hh₀_ne
        have hnum : ‖∑ k ∈ Finset.range (N + 1), β k * w k‖ = ‖h₀‖ ^ p := by
          have hp1 := pairing_finiteKernelCombo hpq h₀ N hz β
          rw [← hβ_eq, pairing_self_dualSignedPow hpq] at hp1
          have hp2 : (∑ k ∈ Finset.range (N + 1), β k * h₀ (z k)) =
              ∑ k ∈ Finset.range (N + 1), β k * w k := Finset.sum_congr rfl fun k hk ↦ by
            rw [hh₀ k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
          rw [← hp2, ← hp1, Complex.norm_of_nonneg (Real.rpow_nonneg hpos.le p)]
        have hden : ‖finiteKernelCombo q N z hz β‖ = ‖h₀‖ ^ (p - 1) := by
          rw [← hβ_eq, norm_dualSignedPow hpq]
        have hrat : ‖h₀‖ = ‖∑ k ∈ Finset.range (N + 1), β k * w k‖ /
            ‖finiteKernelCombo q N z hz β‖ := by
          rw [hnum, hden, eq_div_iff (Real.rpow_pos_of_pos hpos _).ne', mul_comm,
            ← Real.rpow_add_one hpos.ne', sub_add_cancel]
        exact hrat.trans_le (le_csSup (bddAbove_finiteInterpDualSet q hz hinj w) ⟨β, hβ_ne, rfl⟩)
    · let β₀ : ℕ → ℂ := fun k ↦ if k = 0 then 1 else 0
      refine csSup_le ⟨_, β₀, ⟨0, Nat.zero_le N, by simp [β₀]⟩, rfl⟩ ?_
      rintro r ⟨β, _, rfl⟩; exact dualRatio_le_norm_of_interp hpq hz hh₀ β
  refine ⟨h₀, ⟨hh₀, hh₀_min, hh₀_eq⟩, fun h₁ ⟨hh₁, hh₁_min, _⟩ ↦ ?_⟩
  have hdiff : h_ast - h₁ ∈ vanishingSubspace p N z := by
    rw [mem_vanishingSubspace_iff]; intro k hk; rw [sub_apply, hh_ast k hk, hh₁ k hk, sub_self]
  have hJ_eq := hJ₀_uniq (h_ast - h₁) ⟨hdiff, fun J hJ ↦ by
    rw [sub_sub_cancel]
    exact hh₁_min (h_ast - J) fun k hk ↦ by
      rw [sub_apply, hh_ast k hk, mem_vanishingSubspace_iff.mp hJ k hk, sub_zero]⟩
  dsimp [h₀]; rw [← hJ_eq, sub_sub_cancel]

/-- Exact finite-interpolation duality identity (`Cheng_Felder_Interpolation.tex`, lines 380--387):
$\inf\{\|h\|_p : \forall k \le N, h(z_k) = w_k\} = \sup_{\beta \ne 0}
\frac{|\sum_{k=0}^N \beta_k w_k|}{\|\sum_{k=0}^N \beta_k \Lambda_{z_k}\|_q}$. -/
theorem sInf_norm_finiteInterp_eq_finiteInterpDualSup {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {N : ℕ} {z : ℕ → ℂ} (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1)
    (hinj : Set.InjOn z (Set.Iic N)) (w : ℕ → ℂ) :
    sInf (norm '' {h : LpAnalytic p | ∀ k ≤ N, h (z k) = w k}) =
      finiteInterpDualSup q N z hz w := by
  obtain ⟨h₀, ⟨hh₀, hh₀_min, hh₀_eq⟩, -⟩ := existsUnique_minNorm_finiteInterp hpq hz hinj w
  rw [← hh₀_eq]
  refine le_antisymm (csInf_le ⟨0, fun _ ⟨h, _, hr⟩ ↦ hr ▸ norm_nonneg h⟩ ⟨h₀, hh₀, rfl⟩) ?_
  refine le_csInf ⟨‖h₀‖, h₀, hh₀, rfl⟩ ?_; rintro _ ⟨h, hh, rfl⟩; exact hh₀_min h hh

/-- Norm-bounded finite interpolation equivalence for any real bound $M$. -/
theorem exists_norm_le_finiteInterp_iff {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {N : ℕ} {z : ℕ → ℂ} (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1)
    (hinj : Set.InjOn z (Set.Iic N)) (w : ℕ → ℂ) (M : ℝ) :
    (∃ h : LpAnalytic p, ‖h‖ ≤ M ∧ ∀ k ≤ N, h (z k) = w k) ↔
      ∀ β : ℕ → ℂ, (∃ k ≤ N, β k ≠ 0) →
        ‖∑ k ∈ Finset.range (N + 1), β k * w k‖ / ‖finiteKernelCombo q N z hz β‖ ≤ M := by
  obtain ⟨h₀, ⟨hh₀, _, hh₀_eq⟩, -⟩ := existsUnique_minNorm_finiteInterp hpq hz hinj w
  refine ⟨fun ⟨h, hhM, hh⟩ β _ ↦ (dualRatio_le_norm_of_interp hpq hz hh β).trans hhM,
    fun hbound ↦ ⟨h₀, hh₀_eq.trans_le ?_, hh₀⟩⟩
  let β₀ : ℕ → ℂ := fun k ↦ if k = 0 then 1 else 0
  refine csSup_le ⟨_, β₀, ⟨0, Nat.zero_le N, by simp [β₀]⟩, rfl⟩ ?_
  rintro r ⟨β, hβ, rfl⟩; exact hbound β hβ

/-- **Proposition 3.3** (`sSup ≤ 1` formulation): there exists
$h \in \ell^p_A$ with $\|h\|_p \le 1$ and $h(z_k) = w_k$ ($0 \le k \le N$) if and only if
`finiteInterpDualSup q N z hz w ≤ 1`. -/
theorem exists_norm_le_one_finiteInterp_iff_sSup_le_one {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {N : ℕ} {z : ℕ → ℂ} (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1)
    (hinj : Set.InjOn z (Set.Iic N)) (w : ℕ → ℂ) :
    (∃ h : LpAnalytic p, ‖h‖ ≤ 1 ∧ ∀ k ≤ N, h (z k) = w k) ↔
      finiteInterpDualSup q N z hz w ≤ 1 := by
  rw [exists_norm_le_finiteInterp_iff hpq hz hinj w 1]
  let β₀ : ℕ → ℂ := fun k ↦ if k = 0 then 1 else 0
  have hne : {r : ℝ | ∃ β : ℕ → ℂ, (∃ k ≤ N, β k ≠ 0) ∧
      r = ‖∑ k ∈ Finset.range (N + 1), β k * w k‖ / ‖finiteKernelCombo q N z hz β‖}.Nonempty :=
    ⟨_, β₀, ⟨0, Nat.zero_le N, by simp [β₀]⟩, rfl⟩
  rw [finiteInterpDualSup_def, csSup_le_iff (bddAbove_finiteInterpDualSet q hz hinj w) hne]
  exact ⟨fun h r ⟨β, hβ, hr⟩ ↦ hr ▸ h β hβ, fun h β hβ ↦ h _ ⟨β, hβ, rfl⟩⟩

/-- **Proposition 3.3** (explicit quantifier formulation). -/
theorem exists_norm_le_one_finiteInterp_iff {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {N : ℕ} {z : ℕ → ℂ} (hz : ∀ k ≤ N, z k ∈ ball (0 : ℂ) 1)
    (hinj : Set.InjOn z (Set.Iic N)) (w : ℕ → ℂ) :
    (∃ h : LpAnalytic p, ‖h‖ ≤ 1 ∧ ∀ k ≤ N, h (z k) = w k) ↔
      ∀ β : ℕ → ℂ, (∃ k ≤ N, β k ≠ 0) →
        ‖∑ k ∈ Finset.range (N + 1), β k * w k‖ / ‖finiteKernelCombo q N z hz β‖ ≤ 1 :=
  exists_norm_le_finiteInterp_iff hpq hz hinj w 1

end FiniteInterpolationDuality

/-! ### Proposition 3.4: Infinite Interpolation Duality -/

section InfiniteInterpolationDuality

/-- Monotonicity of $N \mapsto \mathrm{finiteInterpDualSup}$ along truncations of an infinite
sequence $z : \mathbb{N} \to B(0, 1)$. -/
theorem monotone_finiteInterpDualSup (q : ℝ) [Fact (1 ≤ q)] {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (hinj : Function.Injective z) (w : ℕ → ℂ) :
    Monotone (fun N : ℕ ↦ finiteInterpDualSup q N z (fun k _ ↦ hz k) w) := by
  intro N₁ N₂ hle
  let β₀ : ℕ → ℂ := fun k ↦ if k = 0 then 1 else 0
  refine csSup_le ⟨_, β₀, ⟨0, Nat.zero_le N₁, by simp [β₀]⟩, rfl⟩ ?_
  rintro r ⟨β, ⟨k₀, hk₀, hβk₀⟩, rfl⟩
  let β' : ℕ → ℂ := fun k ↦ if k ≤ N₁ then β k else 0
  have hnum : (∑ k ∈ Finset.range (N₂ + 1), β' k * w k) =
      ∑ k ∈ Finset.range (N₁ + 1), β k * w k := by
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hle))]
    · exact Finset.sum_congr rfl fun k hk ↦ by
        simp [β', Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)]
    · intro k _ hk_not; rw [Finset.mem_range] at hk_not; simp [β', show ¬ k ≤ N₁ by omega]
  have hden : finiteKernelCombo q N₂ z (fun k _ ↦ hz k) β' =
      finiteKernelCombo q N₁ z (fun k _ ↦ hz k) β := by
    rw [finiteKernelCombo_eq_sum_range, finiteKernelCombo_eq_sum_range,
      ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hle))]
    · exact Finset.sum_congr rfl fun k hk ↦ by
        simp [β', Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)]
    · intro k _ hk_not; rw [Finset.mem_range] at hk_not; simp [β', show ¬ k ≤ N₁ by omega]
  rw [← hnum, ← hden]
  exact le_csSup (bddAbove_finiteInterpDualSet q (fun k _ ↦ hz k) hinj.injOn w)
    ⟨β', ⟨k₀, hk₀.trans hle, by simp [β', hk₀, hβk₀]⟩, rfl⟩

/-- **Proposition 3.4** (explicit uniform bound formulation): for
distinct points $z_k \in B(0, 1)$, there exists $h \in \ell^p_A$ with $h(z_k) = w_k$ for all
$k \in \mathbb{N}$ if and only if the finite dual ratios are uniformly bounded across all $N$. -/
theorem exists_apply_eq_iff_exists_bound {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1)
    (hinj : Function.Injective z) (w : ℕ → ℂ) :
    (∃ h : LpAnalytic p, ∀ k : ℕ, h (z k) = w k) ↔
      ∃ M : ℝ, 0 ≤ M ∧ ∀ (N : ℕ) (β : ℕ → ℂ), (∃ k ≤ N, β k ≠ 0) →
        ‖∑ k ∈ Finset.range (N + 1), β k * w k‖ /
          ‖∑ k ∈ Finset.range (N + 1), β k • evalKernel q (z k) (hz k)‖ ≤ M := by
  refine ⟨fun ⟨h, hh⟩ ↦ ⟨‖h‖, norm_nonneg h, fun N β _ ↦ ?_⟩, fun ⟨M, hM, hbound⟩ ↦ ?_⟩
  · rw [← finiteKernelCombo_eq_sum_range]
    exact dualRatio_le_norm_of_interp hpq (fun k _ ↦ hz k) (fun k _ ↦ hh k) β
  · choose hseq hhseq_norm hhseq_val using fun N : ℕ ↦
      (exists_norm_le_finiteInterp_iff hpq (N := N) (fun k _ ↦ hz k) hinj.injOn w M).mpr
        fun β hβ ↦ by rw [finiteKernelCombo_eq_sum_range]; exact hbound N β hβ
    let K : Set (ℕ → ℂ) := {a : ℕ → ℂ | ∀ n : ℕ, a n ∈ closedBall (0 : ℂ) M}
    have hmem_K : ∀ N : ℕ, (hseq N).coeff ∈ K := fun N n ↦ by
      rw [mem_closedBall_zero_iff]; exact ((hseq N).norm_coeff_le_norm n).trans (hhseq_norm N)
    obtain ⟨a, _, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_pi_infinite fun _ : ℕ ↦ isCompact_closedBall (0 : ℂ) M).tendsto_subseq hmem_K
    have hcoord : ∀ n : ℕ, Tendsto (fun m : ℕ ↦ (hseq (φ m)).coeff n) atTop (𝓝 (a n)) :=
      tendsto_pi_nhds.mp hφ_lim
    have ha_sum_le : ∀ F : Finset ℕ, ∑ n ∈ F, ‖a n‖ ^ p ≤ M ^ p := fun F ↦
      le_of_tendsto' (tendsto_finsetSum F fun n _ ↦ (hcoord n).norm.rpow_const (Or.inr hpq.pos.le))
        fun m ↦ ((hseq (φ m)).summable_norm_coeff_rpow.sum_le_tsum F
          fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p).trans <|
          ((hseq (φ m)).norm_rpow_eq_tsum).symm.trans_le
            (Real.rpow_le_rpow (norm_nonneg _) (hhseq_norm (φ m)) hpq.pos.le)
    have ha_mem : Memℓp a (ENNReal.ofReal p) := by
      rw [memℓp_gen_iff (by rw [ENNReal.toReal_ofReal hpq.pos.le]; exact hpq.pos),
        ENNReal.toReal_ofReal hpq.pos.le]
      exact summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) ha_sum_le
    let h : LpAnalytic p := (coeffEquiv p).symm ⟨a, ha_mem⟩
    refine ⟨h, fun k ↦ ?_⟩
    have hdom_sum : Summable (fun n : ℕ ↦ M * ‖z k‖ ^ n) :=
      (summable_geometric_of_lt_one (norm_nonneg (z k)) (mem_ball_zero_iff.mp (hz k))).mul_left M
    have hev_lim : Tendsto (fun m : ℕ ↦ ∑' n : ℕ, (hseq (φ m)).coeff n * (z k) ^ n) atTop
        (𝓝 (∑' n : ℕ, a n * (z k) ^ n)) :=
      tendsto_tsum_of_dominated_convergence hdom_sum (fun n ↦ (hcoord n).mul_const ((z k) ^ n))
        (Eventually.of_forall fun m n ↦ by
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp (hmem_K (φ m) n))
            (pow_nonneg (norm_nonneg _) n))
    have htsum_h : (∑' n : ℕ, a n * (z k) ^ n) = h (z k) := by
      rw [← h.tsum_coeff_mul_pow (hz k)]
      exact tsum_congr fun n ↦ by rw [coeff_coeffEquiv_symm]
    have hev_eq : Tendsto (fun m : ℕ ↦ hseq (φ m) (z k)) atTop (𝓝 (h (z k))) := by
      rw [← htsum_h]; exact hev_lim.congr fun m ↦ (hseq (φ m)).tsum_coeff_mul_pow (hz k)
    have hev_w : (fun m : ℕ ↦ hseq (φ m) (z k)) =ᶠ[atTop] fun _ ↦ w k := by
      filter_upwards [eventually_ge_atTop k] with m hm
      exact hhseq_val (φ m) k (hm.trans (hφ_mono.id_le m))
    exact tendsto_nhds_unique hev_eq (tendsto_const_nhds.congr' hev_w.symm)

/-- **Proposition 3.4** (`BddAbove` formulation). -/
theorem exists_apply_eq_iff_bddAbove_finiteInterpDualSup {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1)
    (hinj : Function.Injective z) (w : ℕ → ℂ) :
    (∃ h : LpAnalytic p, ∀ k : ℕ, h (z k) = w k) ↔
      BddAbove (Set.range fun N : ℕ ↦ finiteInterpDualSup q N z (fun k _ ↦ hz k) w) := by
  rw [exists_apply_eq_iff_exists_bound hpq hz hinj w]
  refine ⟨fun ⟨M, _, hM⟩ ↦ ⟨M, ?_⟩, fun ⟨B, hB⟩ ↦ ?_⟩
  · rintro _ ⟨N, rfl⟩
    let β₀ : ℕ → ℂ := fun k ↦ if k = 0 then 1 else 0
    refine csSup_le ⟨_, β₀, ⟨0, Nat.zero_le N, by simp [β₀]⟩, rfl⟩ ?_
    rintro r ⟨β, hβ, rfl⟩; rw [finiteKernelCombo_eq_sum_range]; exact hM N β hβ
  · refine ⟨B, (finiteInterpDualSup_nonneg q (fun k _ ↦ hz k) hinj.injOn w).trans (hB ⟨0, rfl⟩),
      fun N β hβ ↦ ?_⟩
    rw [← finiteKernelCombo_eq_sum_range]
    exact (le_csSup (bddAbove_finiteInterpDualSet q (fun k _ ↦ hz k) hinj.injOn w)
      ⟨β, hβ, rfl⟩).trans (hB ⟨N, rfl⟩)

/-- **Proposition 3.4 (`\label{interpinfcase}`, `\eqref{interpbddcrit}`)** (monotone limit
formulation): there exists $h \in \ell^p_A$ with $h(z_k) = w_k$ for all $k \in \mathbb{N}$ if and
only if $\lim_{N \to \infty} S_N$ exists as a finite real number. -/
theorem exists_apply_eq_iff_exists_tendsto_finiteInterpDualSup {p q : ℝ} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1)
    (hinj : Function.Injective z) (w : ℕ → ℂ) :
    (∃ h : LpAnalytic p, ∀ k : ℕ, h (z k) = w k) ↔
      ∃ L : ℝ, Tendsto (fun N : ℕ ↦ finiteInterpDualSup q N z (fun k _ ↦ hz k) w) atTop (𝓝 L) := by
  rw [exists_apply_eq_iff_bddAbove_finiteInterpDualSup hpq hz hinj w]
  exact ⟨fun hbdd ↦ ⟨_, tendsto_atTop_ciSup (monotone_finiteInterpDualSup q hz hinj w) hbdd⟩,
    fun ⟨_, hL⟩ ↦ hL.bddAbove_range⟩

end InfiniteInterpolationDuality

/-! ### Corollary 3.6, Repaired Theorem 3.13, and Proposition 3.14 -/

section UniversalInterpolationAndRiesz

private lemma weight_pos {q : ℝ} (hq : 0 < q) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    0 < (1 - ‖ζ‖ ^ q) ^ (1 / q) :=
  Real.rpow_pos_of_pos (sub_pos.mpr (Real.rpow_lt_one (norm_nonneg ζ)
    (mem_ball_zero_iff.mp hζ) hq)) _

private lemma seqLp_summable_and_norm_rpow {r : ℝ} (hr : 0 < r)
    (w : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal r)) :
    Summable (fun k : ℕ ↦ ‖w k‖ ^ r) ∧ ‖w‖ ^ r = ∑' k : ℕ, ‖w k‖ ^ r := by
  have ht : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr.le
  have hpos : 0 < (ENNReal.ofReal r).toReal := ht.symm ▸ hr
  have hs := (lp.memℓp w).summable hpos
  have hn := lp.norm_rpow_eq_tsum hpos w
  rw [ht] at hs hn; exact ⟨hs, hn⟩

private noncomputable def finsetToFinsupp (F : Finset ℕ) (v : ℕ → ℂ) : ℕ →₀ ℂ :=
  ∑ k ∈ F, Finsupp.single k (v k)

private lemma finsetToFinsupp_apply (F : Finset ℕ) (v : ℕ → ℂ) (k : ℕ) :
    finsetToFinsupp F v k = if k ∈ F then v k else 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [finsetToFinsupp]
  | insert j s hjs ih =>
    simp only [finsetToFinsupp] at ih ⊢
    rw [Finset.sum_insert hjs, Finsupp.add_apply, ih, Finsupp.single_apply]
    by_cases hkj : k = j
    · subst hkj; simp [hjs]
    · simp [hkj, Ne.symm hkj]

private lemma finsetToFinsupp_ne_zero {F : Finset ℕ} {v : ℕ → ℂ} {k₀ : ℕ} (hk₀ : k₀ ∈ F)
    (hv : v k₀ ≠ 0) : finsetToFinsupp F v ≠ 0 := fun h0 ↦ by
  have h : finsetToFinsupp F v k₀ = 0 := by rw [h0]; rfl
  rw [finsetToFinsupp_apply, ite_eq_left_iff.mpr fun hnot ↦ absurd hk₀ hnot] at h; exact hv h

private lemma finsetToFinsupp_sum {M : Type*} [AddCommMonoid M] (F : Finset ℕ) (v : ℕ → ℂ)
    (g : ℕ → ℂ → M) (hg0 : ∀ k, g k 0 = 0) :
    (finsetToFinsupp F v).sum g = ∑ k ∈ F, g k (v k) := by
  let c := finsetToFinsupp F v
  have hsub : c.support ⊆ F := fun k hk ↦ by
    by_contra hnot
    exact Finsupp.mem_support_iff.mp hk
      (by rw [finsetToFinsupp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot])
  change ∑ k ∈ c.support, g k (c k) = ∑ k ∈ F, g k (v k)
  rw [Finset.sum_subset hsub fun k _ hnot ↦ by rw [Finsupp.notMem_support_iff.mp hnot, hg0]]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [show c k = v k by
    dsimp [c]; rw [finsetToFinsupp_apply, ite_eq_left_iff.mpr fun hnot ↦ absurd hk hnot]]

private lemma pairing_finsupp_evalKernel {p q : ℝ} [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (f : LpAnalytic p) {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (c : ℕ →₀ ℂ) :
    pairing f (c.sum fun k ck ↦ ck • evalKernel q (z k) (hz k)) =
      c.sum fun k ck ↦ ck * f (z k) := by
  have hsum : ∀ s : Finset ℕ, pairing f (∑ k ∈ s, c k • evalKernel q (z k) (hz k)) =
      ∑ k ∈ s, c k * f (z k) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hks ih =>
      rw [Finset.sum_insert hks, pairing_add_right hpq, pairing_smul_right, pairing_evalKernel,
        ih, Finset.sum_insert hks]
  exact hsum c.support

/-- **Corollary 3.6** of `Cheng_Felder_Interpolation.tex`: if
$z : \mathbb{N} \to B(0, 1)$ satisfies the lower kernel bound `(LB)` at exponent $q$, then $z$ is
a universal interpolation sequence for $\ell^p_A$. -/
theorem isUniversalInterpSeq_of_isLowerKernelBounded {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1)
    (hLB : IsLowerKernelBounded q z hz) : IsUniversalInterpSeq p q z := by
  rcases isLowerKernelBounded_iff.mp hLB with ⟨hinj, C₁, hC₁, hC₁_le⟩
  refine isUniversalInterpSeq_iff.mpr ⟨hz, hinj, fun w ↦ ?_⟩
  let wt : ℕ → ℝ := fun k ↦ (1 - ‖z k‖ ^ q) ^ (1 / q)
  have hwt_pos : ∀ k : ℕ, 0 < wt k := fun k ↦ weight_pos hpq.symm.pos (hz k)
  let w' : ℕ → ℂ := fun k ↦ w k / (wt k : ℂ)
  obtain ⟨hw_sum, hw_eq⟩ := seqLp_summable_and_norm_rpow hpq.pos w
  have h_ex : ∃ f : LpAnalytic p, ∀ k : ℕ, f (z k) = w' k := by
    rw [exists_apply_eq_iff_exists_bound hpq hz hinj w']
    refine ⟨‖w‖ / C₁, div_nonneg (norm_nonneg w) hC₁.le, fun N β hβ ↦ ?_⟩
    obtain ⟨k₀, hk₀, hβ₀⟩ := hβ
    let F := Finset.range (N + 1)
    have hLB_c := hC₁_le (finsetToFinsupp F β)
      (finsetToFinsupp_ne_zero (Finset.mem_range.mpr (by omega)) hβ₀)
    rw [finsetToFinsupp_sum F β (fun k ck ↦ ck • evalKernel q (z k) (hz k))
        (fun _ ↦ zero_smul _ _),
      finsetToFinsupp_sum F β (fun k ck ↦ ‖ck‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q)
        (fun _ ↦ by simp [Real.zero_rpow hpq.symm.ne_zero])] at hLB_c
    have hden_pos : 0 < ‖∑ k ∈ F, β k • evalKernel q (z k) (hz k)‖ := by
      rw [← finiteKernelCombo_eq_sum_range]
      exact norm_finiteKernelCombo_pos q (fun k _ ↦ hz k) hinj.injOn ⟨k₀, hk₀, hβ₀⟩
    have hrad_pos : 0 < (∑ k ∈ F, ‖β k‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q) ^ (1 / q) := by
      have hk₀F : k₀ ∈ F := Finset.mem_range.mpr (by omega)
      refine Real.rpow_pos_of_pos (lt_of_lt_of_le ?_ (Finset.single_le_sum
        (fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) q)
          (Real.rpow_nonneg (norm_nonneg _) q)) hk₀F)) _
      exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hβ₀) q)
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr (evalKernel_ne_zero q _ _)) q)
    have hC₁_mul := (le_div_iff₀ hrad_pos).mp hLB_c
    have hnum_le : ‖∑ k ∈ F, β k * w' k‖ ≤
        ‖w‖ * (∑ k ∈ F, ‖β k‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q) ^ (1 / q) := by
      calc ‖∑ k ∈ F, β k * w' k‖ ≤ ∑ k ∈ F, ‖β k * w' k‖ := norm_sum_le _ _
        _ = ∑ k ∈ F, ‖w k‖ * (‖β k‖ * ‖evalKernel q (z k) (hz k)‖) :=
            Finset.sum_congr rfl fun k _ ↦ by
              dsimp [w', wt]; rw [norm_mul, norm_div, Complex.norm_of_nonneg (hwt_pos k).le,
                norm_evalKernel, div_eq_mul_inv, one_div]; ring
        _ ≤ (∑ k ∈ F, ‖w k‖ ^ p) ^ (1 / p) *
              (∑ k ∈ F, (‖β k‖ * ‖evalKernel q (z k) (hz k)‖) ^ q) ^ (1 / q) :=
            Real.inner_le_Lp_mul_Lq_of_nonneg F hpq (fun _ _ ↦ norm_nonneg _)
              (fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ ≤ ‖w‖ * (∑ k ∈ F, ‖β k‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q) ^ (1 / q) := by
            rw [Finset.sum_congr rfl fun k _ ↦ Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
            gcongr
            rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
              Real.rpow_nonneg (norm_nonneg _) p) _) (norm_nonneg w) hpq.pos,
              ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
              one_div_mul_cancel hpq.ne_zero, Real.rpow_one, hw_eq]
            exact hw_sum.sum_le_tsum F fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
    rw [div_le_iff₀ hden_pos, div_mul_eq_mul_div, le_div_iff₀ hC₁]
    nlinarith [mul_le_mul_of_nonneg_right hnum_le hC₁.le,
      mul_le_mul_of_nonneg_left hC₁_mul (norm_nonneg w)]
  obtain ⟨f, hf⟩ := h_ex
  exact ⟨f, fun k ↦ by
    rw [hf k]; dsimp [w', wt]; exact div_mul_cancel₀ _ (ofReal_ne_zero.mpr (hwt_pos k).ne')⟩

/-- **Exact characterization of universal interpolation sequences**: for Hölder conjugate
$1 < p, q < \infty$ and $z : \mathbb{N} \to B(0, 1)$, $z$ is a universal interpolation sequence for
$\ell^p_A$ if and only if $z$ satisfies the lower kernel bound `(LB)` at exponent $q$. -/
theorem isUniversalInterpSeq_iff_isLowerKernelBounded {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) :
    IsUniversalInterpSeq p q z ↔ IsLowerKernelBounded q z hz := by
  refine ⟨fun hU ↦ ?_, isUniversalInterpSeq_of_isLowerKernelBounded hpq hz⟩
  rcases isUniversalInterpSeq_iff.mp hU with ⟨_, hinj, hinterp⟩
  let wt : ℕ → ℂ := fun k ↦ (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ)
  have hwt_ne : ∀ k : ℕ, wt k ≠ 0 := fun k ↦ ofReal_ne_zero.mpr (weight_pos hpq.symm.pos (hz k)).ne'
  let K : Submodule ℂ (LpAnalytic p) := ⨅ k : ℕ, LinearMap.ker (evalCLM p (z k) (hz k)).toLinearMap
  have hK_mem (f : LpAnalytic p) : f ∈ K ↔ ∀ k : ℕ, f (z k) = 0 := by simp [K, Submodule.mem_iInf]
  have hK_closed : IsClosed (K : Set (LpAnalytic p)) := by
    rw [show (K : Set (LpAnalytic p)) = ⋂ k : ℕ, {f : LpAnalytic p |
      evalCLM p (z k) (hz k) f = 0} by ext f; simp [SetLike.mem_coe, hK_mem]]
    exact isClosed_iInter fun k ↦ isClosed_eq (evalCLM p (z k) (hz k)).continuous continuous_const
  choose liftFn hliftFn using hinterp
  let S : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p) →ₗ[ℂ] LpAnalytic p ⧸ K :=
    { toFun := fun w ↦ Submodule.Quotient.mk (liftFn w)
      map_add' := fun w₁ w₂ ↦ by
        rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq, hK_mem]; intro k
        refine mul_right_cancel₀ (hwt_ne k) ?_
        rw [sub_apply, add_apply, sub_mul, add_mul, hliftFn (w₁ + w₂) k, hliftFn w₁ k,
          hliftFn w₂ k]; simp
      map_smul' := fun c w ↦ by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, hK_mem]; intro k
        refine mul_right_cancel₀ (hwt_ne k) ?_
        rw [sub_apply, smul_apply, sub_mul, mul_assoc, hliftFn (c • w) k, hliftFn w k]; simp }
  let evQ (k : ℕ) : (LpAnalytic p ⧸ K) →L[ℂ] ℂ := LinearMap.mkContinuous
    (K.liftQ (evalCLM p (z k) (hz k)).toLinearMap (iInf_le _ k)) ‖evalCLM p (z k) (hz k)‖ fun x ↦ by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let M := ‖evalCLM p (z k) (hz k)‖
      obtain ⟨f, rfl, hf_norm⟩ := Submodule.Quotient.norm_mk_lt x
        (div_pos hε (by positivity : 0 < M + 1))
      calc ‖evalCLM p (z k) (hz k) f‖ ≤ M * ‖f‖ := (evalCLM p (z k) (hz k)).le_opNorm f
        _ ≤ M * (‖(Submodule.Quotient.mk f : LpAnalytic p ⧸ K)‖ + ε / (M + 1)) :=
            mul_le_mul_of_nonneg_left hf_norm.le (norm_nonneg _)
        _ ≤ M * ‖(Submodule.Quotient.mk f : LpAnalytic p ⧸ K)‖ + ε := by
            have : M * (ε / (M + 1)) ≤ ε := by
              rw [mul_div_assoc', div_le_iff₀ (by positivity)]
              nlinarith [norm_nonneg (evalCLM p (z k) (hz k))]
            linarith
  have hevQ_mk (k : ℕ) (f : LpAnalytic p) : evQ k (Submodule.Quotient.mk f) = f (z k) := by
    simp [evQ]
  let S_clm : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p) →L[ℂ] LpAnalytic p ⧸ K :=
    ContinuousLinearMap.ofSeqClosedGraph (g := S) fun u w x hu hSu ↦ by
      obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective K x
      change Submodule.Quotient.mk g = Submodule.Quotient.mk (liftFn w)
      rw [Submodule.Quotient.eq, hK_mem]; intro k
      refine mul_right_cancel₀ (hwt_ne k) ?_
      have h1 : Tendsto (fun n ↦ evQ k (S (u n)) * wt k) atTop (𝓝 (g (z k) * wt k)) := by
        simpa only [Function.comp_def, hevQ_mk k g] using
          (((evQ k).continuous.tendsto _).comp hSu).mul_const (wt k)
      have h2 : Tendsto (fun n ↦ evQ k (S (u n)) * wt k) atTop (𝓝 (w k)) := by
        rw [show (fun n ↦ evQ k (S (u n)) * wt k) = fun n ↦ u n k from
          funext fun n ↦ (hevQ_mk k (liftFn (u n))).symm ▸ hliftFn (u n) k]
        exact ((lp.lipschitzWith_one_eval (ENNReal.ofReal p) k).continuous.tendsto w).comp hu
      rw [sub_apply, sub_mul, zero_mul, tendsto_nhds_unique h1 h2, hliftFn w k, sub_self]
  let B : ℝ := ‖S_clm‖ + 1
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hlift_bound : ∀ w : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p),
      ∃ f : LpAnalytic p, ‖f‖ ≤ B * ‖w‖ ∧ ∀ k : ℕ, f (z k) * wt k = w k := fun w ↦ by
    rcases eq_or_ne w 0 with rfl | hw
    · exact ⟨0, by simp, fun _ ↦ by simp⟩
    · have hSw_lt : ‖S_clm w‖ < B * ‖w‖ := by
        have := S_clm.le_opNorm w; have := norm_pos_iff.mpr hw; dsimp [B]; nlinarith
      obtain ⟨f, hf_mk, hf_norm⟩ := Submodule.Quotient.norm_mk_lt (S_clm w) (sub_pos.mpr hSw_lt)
      refine ⟨f, by linarith, fun k ↦ ?_⟩
      have hfk := congrArg (evQ k) hf_mk
      rw [hevQ_mk k f, show evQ k (S_clm w) = liftFn w (z k) from hevQ_mk k (liftFn w)] at hfk
      rw [hfk]; exact hliftFn w k
  refine isLowerKernelBounded_iff.mpr ⟨hinj, B⁻¹, inv_pos.mpr hB_pos, fun c hc ↦ ?_⟩
  let a : ℕ → ℂ := fun k ↦ c k * (‖evalKernel q (z k) (hz k)‖ : ℂ)
  let w : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p) :=
    c.sum fun k ck ↦ lp.single (ENNReal.ofReal p) k
      (signedPow (ck * (‖evalKernel q (z k) (hz k)‖ : ℂ)) (q - 1))
  have hw_apply : ∀ k : ℕ, w k = signedPow (a k) (q - 1) := fun k ↦ by
    classical
    have hcoe : ∀ s : Finset ℕ,
        (∑ j ∈ s, lp.single (ENNReal.ofReal p) j (signedPow (a j) (q - 1))) k =
          ∑ j ∈ s, (lp.single (ENNReal.ofReal p) j (signedPow (a j) (q - 1))) k := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => rfl
      | insert j s hjs ih =>
        rw [Finset.sum_insert hjs, lp.coeFn_add, Pi.add_apply, ih, Finset.sum_insert hjs]
    change (∑ j ∈ c.support, lp.single (ENNReal.ofReal p) j (signedPow (a j) (q - 1))) k = _
    rw [hcoe]
    by_cases hk : k ∈ c.support
    · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Pi.single_eq_of_ne hjk.symm])
        (fun hnot ↦ absurd hk hnot)]; simp
    · rw [Finset.sum_eq_zero fun j hj ↦ by
        simp [Pi.single_eq_of_ne (show k ≠ j from fun heq ↦ hk (heq ▸ hj))]]
      simp [a, Finsupp.notMem_support_iff.mp hk]
  let S_aq : ℝ := c.sum fun k ck ↦ ‖ck‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q
  have hS_pos : 0 < S_aq := by
    obtain ⟨k₀, hk₀⟩ := Finsupp.support_nonempty_iff.mpr hc
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) q)
        (Real.rpow_nonneg (norm_nonneg _) q)) hk₀)
    exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr (Finsupp.mem_support_iff.mp hk₀)) q)
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr (evalKernel_ne_zero q _ _)) q)
  have hw_norm : ‖w‖ = S_aq ^ (1 / p) := by
    have hw_rpow : ‖w‖ ^ p = S_aq := by
      rw [(seqLp_summable_and_norm_rpow hpq.pos w).2, tsum_eq_sum (s := c.support) fun k hk ↦ by
        simp [hw_apply, a, Finsupp.notMem_support_iff.mp hk, Real.zero_rpow hpq.ne_zero]]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hw_apply, norm_signedPow (sub_pos.mpr hpq.symm.lt), ← Real.rpow_mul (norm_nonneg _),
        hpq.symm.sub_one_mul_conj]
      dsimp [a]; rw [norm_mul, Complex.norm_of_nonneg (norm_nonneg _),
        Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    rw [← hw_rpow, one_div, Real.rpow_rpow_inv (norm_nonneg w) hpq.ne_zero]
  obtain ⟨f, hf_norm, hf_val⟩ := hlift_bound w
  let g : LpAnalytic q := c.sum fun k ck ↦ ck • evalKernel q (z k) (hz k)
  have hpair_fg : pairing f g = (S_aq : ℂ) := by
    dsimp [g]; rw [pairing_finsupp_evalKernel hpq f hz c]
    change (∑ k ∈ c.support, c k * f (z k)) =
      ↑(∑ k ∈ c.support, ‖c k‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q)
    rw [ofReal_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfk : f (z k) = w k * (‖evalKernel q (z k) (hz k)‖ : ℂ) := by
      have hker : wt k * (‖evalKernel q (z k) (hz k)‖ : ℂ) = 1 := by
        dsimp [wt]; rw [norm_evalKernel, ofReal_div, ofReal_one, mul_one_div_cancel (hwt_ne k)]
      calc f (z k) = f (z k) * (wt k * (‖evalKernel q (z k) (hz k)‖ : ℂ)) := by rw [hker, mul_one]
        _ = (f (z k) * wt k) * (‖evalKernel q (z k) (hz k)‖ : ℂ) := by ring
        _ = w k * (‖evalKernel q (z k) (hz k)‖ : ℂ) := by rw [hf_val k]
    rw [hfk, ← mul_assoc, show c k * w k * ↑‖evalKernel q (z k) (hz k)‖ = a k * w k by
      dsimp [a]; ring, hw_apply, mul_signedPow_self (sub_pos.mpr hpq.symm.lt), sub_add_cancel]
    dsimp [a]; rw [norm_mul, Complex.norm_of_nonneg (norm_nonneg _),
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  have hle1 : S_aq ≤ B * S_aq ^ (1 / p) * ‖g‖ := by
    calc S_aq = ‖(S_aq : ℂ)‖ := (Complex.norm_of_nonneg hS_pos.le).symm
      _ = ‖pairing f g‖ := by rw [hpair_fg]
      _ ≤ ‖f‖ * ‖g‖ := norm_pairing_le hpq f g
      _ ≤ B * ‖w‖ * ‖g‖ := mul_le_mul_of_nonneg_right hf_norm (norm_nonneg g)
      _ = B * S_aq ^ (1 / p) * ‖g‖ := by rw [hw_norm]
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hS_pos _), inv_mul_le_iff₀' hB_pos]
  have hexp : S_aq ^ (1 / p) * S_aq ^ (1 / q) = S_aq := by
    rw [← Real.rpow_add hS_pos, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
  exact le_of_mul_le_mul_left (by nlinarith) (Real.rpow_pos_of_pos hS_pos _)

/-- **Exact characterization of the upper kernel bound `(UB)`**: for injective
$z : \mathbb{N} \to B(0, 1)$ and Hölder conjugate $1 < p, q < \infty$, `(UB)` holds at exponent
$q$ if and only if the weighted evaluation sequence $(f(z_k) (1 - \|z_k\|^q)^{1/q})_k$ lies in
$\ell^p$ for every $f \in \ell^p_A$. -/
theorem isUpperKernelBounded_iff_forall_memℓp {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1)
    (hinj : Function.Injective z) :
    IsUpperKernelBounded q z hz ↔
      ∀ f : LpAnalytic p,
        Memℓp (fun k : ℕ ↦ f (z k) * (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ))
          (ENNReal.ofReal p) := by
  let wtR : ℕ → ℝ := fun k ↦ (1 - ‖z k‖ ^ q) ^ (1 / q)
  let wt : ℕ → ℂ := fun k ↦ (wtR k : ℂ)
  have hwt_pos : ∀ k : ℕ, 0 < wtR k := fun k ↦ weight_pos hpq.symm.pos (hz k)
  have hwt_ker : ∀ k : ℕ, wtR k * ‖evalKernel q (z k) (hz k)‖ = 1 := fun k ↦ by
    dsimp [wtR]; rw [norm_evalKernel, mul_one_div_cancel (hwt_pos k).ne']
  refine ⟨fun hUB f ↦ ?_, fun hmem ↦ ?_⟩
  · rcases isUpperKernelBounded_iff.mp hUB with ⟨_, C₂, hC₂, hC₂_le⟩
    let u : ℕ → ℂ := fun k ↦ f (z k) * wt k
    have hsum_le : ∀ F : Finset ℕ, ∑ k ∈ F, ‖u k‖ ^ p ≤ (C₂ * ‖f‖) ^ p := fun F ↦ by
      let S_up : ℝ := ∑ k ∈ F, ‖u k‖ ^ p
      by_cases h0 : ∀ k ∈ F, u k = 0
      · have hS0 : S_up = 0 := Finset.sum_eq_zero fun k hk ↦ by
          simp [h0 k hk, Real.zero_rpow hpq.ne_zero]
        dsimp [S_up] at hS0; rw [hS0]
        exact Real.rpow_nonneg (mul_nonneg hC₂.le (norm_nonneg f)) p
      · push Not at h0; obtain ⟨k₀, hk₀F, huk₀⟩ := h0
        let v : ℕ → ℂ := fun k ↦ signedPow (u k) (p - 1) * wt k
        let c := finsetToFinsupp F v
        have hc_ne : c ≠ 0 := finsetToFinsupp_ne_zero hk₀F (mul_ne_zero
          ((signedPow_eq_zero_iff (sub_pos.mpr hpq.lt)).not.mpr huk₀)
          (ofReal_ne_zero.mpr (hwt_pos k₀).ne'))
        have hS_pos : 0 < S_up := lt_of_lt_of_le
          (Real.rpow_pos_of_pos (norm_pos_iff.mpr huk₀) p)
          (Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hk₀F)
        have hc_norm : (c.sum fun k ck ↦ ‖ck‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q) = S_up := by
          dsimp only [c]
          rw [finsetToFinsupp_sum F v (fun k ck ↦ ‖ck‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q)
            (fun _ ↦ by simp [Real.zero_rpow hpq.symm.ne_zero])]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp [v, wt]; rw [norm_mul, norm_signedPow (sub_pos.mpr hpq.lt),
            Complex.norm_of_nonneg (hwt_pos k).le,
            Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (hwt_pos k).le, mul_assoc,
            ← Real.mul_rpow (hwt_pos k).le (norm_nonneg _), hwt_ker k, Real.one_rpow, mul_one,
            ← Real.rpow_mul (norm_nonneg _), hpq.sub_one_mul_conj]
        let g : LpAnalytic q := c.sum fun k ck ↦ ck • evalKernel q (z k) (hz k)
        have hpair : pairing f g = (S_up : ℂ) := by
          dsimp only [g, c, S_up]
          rw [pairing_finsupp_evalKernel hpq f hz (finsetToFinsupp F v),
            finsetToFinsupp_sum F v (fun k ck ↦ ck * f (z k)) (fun _ ↦ zero_mul _), ofReal_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp [v]; rw [mul_assoc, mul_comm (wt k), show f (z k) * wt k = u k from rfl,
            signedPow_mul_self (sub_pos.mpr hpq.lt), sub_add_cancel]
        have hg_le : ‖g‖ ≤ C₂ * S_up ^ (1 / q) := by
          have h1 := hC₂_le c hc_ne
          rw [hc_norm, div_le_iff₀ (Real.rpow_pos_of_pos hS_pos _)] at h1; exact h1
        have hS_le : S_up ≤ C₂ * ‖f‖ * S_up ^ (1 / q) := by
          calc S_up = ‖(S_up : ℂ)‖ := (Complex.norm_of_nonneg hS_pos.le).symm
            _ = ‖pairing f g‖ := by rw [hpair]
            _ ≤ ‖f‖ * ‖g‖ := norm_pairing_le hpq f g
            _ ≤ ‖f‖ * (C₂ * S_up ^ (1 / q)) := mul_le_mul_of_nonneg_left hg_le (norm_nonneg f)
            _ = C₂ * ‖f‖ * S_up ^ (1 / q) := by ring
        have hexp : S_up ^ (1 / q) * S_up ^ (1 / p) = S_up := by
          rw [← Real.rpow_add hS_pos, one_div, one_div, hpq.symm.inv_add_inv_eq_one, Real.rpow_one]
        have h1p : S_up ^ (1 / p) ≤ C₂ * ‖f‖ :=
          le_of_mul_le_mul_left (by nlinarith) (Real.rpow_pos_of_pos hS_pos _)
        have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hS_pos.le _) h1p hpq.pos.le
        rwa [← Real.rpow_mul hS_pos.le, one_div_mul_cancel hpq.ne_zero, Real.rpow_one] at hrpow
    rw [memℓp_gen_iff (by rw [ENNReal.toReal_ofReal hpq.pos.le]; exact hpq.pos),
      ENNReal.toReal_ofReal hpq.pos.le]
    exact summable_of_sum_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hsum_le
  · let T_lin : LpAnalytic p →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p) :=
      { toFun := fun f ↦ ⟨fun k ↦ f (z k) * wt k, hmem f⟩
        map_add' := fun f₁ f₂ ↦ by ext k; exact add_mul (f₁ (z k)) (f₂ (z k)) (wt k)
        map_smul' := fun c f ↦ by ext k; exact mul_assoc c (f (z k)) (wt k) }
    let T_clm : LpAnalytic p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p) :=
      ContinuousLinearMap.ofSeqClosedGraph (g := T_lin) fun u f y hu hTu ↦ by
        ext k
        have h1 : Tendsto (fun n ↦ T_lin (u n) k) atTop (𝓝 (y k)) :=
          ((lp.lipschitzWith_one_eval (ENNReal.ofReal p) k).continuous.tendsto y).comp hTu
        have h2 : Tendsto (fun n ↦ T_lin (u n) k) atTop (𝓝 (f (z k) * wt k)) := by
          change Tendsto (fun n ↦ u n (z k) * wt k) atTop (𝓝 (f (z k) * wt k))
          simpa only [Function.comp_def, evalCLM_apply] using
            (((evalCLM p (z k) (hz k)).continuous.tendsto f).comp hu).mul_const (wt k)
        exact tendsto_nhds_unique h1 h2
    let C₂ : ℝ := ‖T_clm‖ + 1
    have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
    refine isUpperKernelBounded_iff.mpr ⟨hinj, C₂, hC₂_pos, fun c hc ↦ ?_⟩
    let g : LpAnalytic q := c.sum fun k ck ↦ ck • evalKernel q (z k) (hz k)
    let S_cq : ℝ := c.sum fun k ck ↦ ‖ck‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q
    have hS_pos : 0 < S_cq := by
      obtain ⟨k₀, hk₀⟩ := Finsupp.support_nonempty_iff.mpr hc
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum
        (fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) q)
          (Real.rpow_nonneg (norm_nonneg _) q)) hk₀)
      exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr (Finsupp.mem_support_iff.mp hk₀)) q)
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr (evalKernel_ne_zero q _ _)) q)
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hS_pos _)]
    change ‖g‖ ≤ C₂ * S_cq ^ (1 / q)
    rcases eq_or_ne g 0 with hg0 | hg_ne
    · rw [hg0, norm_zero]; positivity
    · let f : LpAnalytic p := g.dualSignedPow hpq.symm
      obtain ⟨hTf_sum, hTf_eq⟩ := seqLp_summable_and_norm_rpow hpq.pos (T_clm f)
      have hpair1 : pairing f g = ((‖g‖ ^ q : ℝ) : ℂ) := pairing_dualSignedPow_self hpq.symm g
      have hpair2 : pairing f g = ∑ k ∈ c.support, c k * f (z k) :=
        pairing_finsupp_evalKernel hpq f hz c
      have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
      have hgq_le : ‖g‖ ^ q ≤ C₂ * ‖g‖ ^ (q - 1) * S_cq ^ (1 / q) := by
        calc ‖g‖ ^ q = ‖((‖g‖ ^ q : ℝ) : ℂ)‖ :=
              (Complex.norm_of_nonneg (Real.rpow_nonneg hg_pos.le q)).symm
          _ = ‖∑ k ∈ c.support, c k * f (z k)‖ := by rw [← hpair1, hpair2]
          _ ≤ ∑ k ∈ c.support, ‖c k * f (z k)‖ := norm_sum_le _ _
          _ = ∑ k ∈ c.support, ‖T_clm f k‖ * (‖c k‖ * ‖evalKernel q (z k) (hz k)‖) :=
              Finset.sum_congr rfl fun k _ ↦ by
                have hTf : ‖T_clm f k‖ = ‖f (z k)‖ * wtR k := by
                  change ‖f (z k) * wt k‖ = _; rw [norm_mul, Complex.norm_of_nonneg (hwt_pos k).le]
                rw [norm_mul, hTf, show ‖f (z k)‖ * wtR k * (‖c k‖ * ‖evalKernel q (z k) (hz k)‖) =
                  ‖c k‖ * ‖f (z k)‖ * (wtR k * ‖evalKernel q (z k) (hz k)‖) by ring, hwt_ker k,
                  mul_one]
          _ ≤ (∑ k ∈ c.support, ‖T_clm f k‖ ^ p) ^ (1 / p) *
                (∑ k ∈ c.support, (‖c k‖ * ‖evalKernel q (z k) (hz k)‖) ^ q) ^ (1 / q) :=
              Real.inner_le_Lp_mul_Lq_of_nonneg c.support hpq
                (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ ≤ ‖T_clm f‖ * S_cq ^ (1 / q) := by
              rw [show (∑ k ∈ c.support, (‖c k‖ * ‖evalKernel q (z k) (hz k)‖) ^ q) = S_cq from
                Finset.sum_congr rfl fun k _ ↦ Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
              gcongr
              rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
                Real.rpow_nonneg (norm_nonneg _) p) _) (norm_nonneg _) hpq.pos,
                ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
                one_div_mul_cancel hpq.ne_zero, Real.rpow_one, hTf_eq]
              exact hTf_sum.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
          _ ≤ C₂ * ‖f‖ * S_cq ^ (1 / q) := mul_le_mul_of_nonneg_right
              ((T_clm.le_opNorm f).trans (by dsimp [C₂]; nlinarith [norm_nonneg f]))
              (Real.rpow_nonneg hS_pos.le _)
          _ = C₂ * ‖g‖ ^ (q - 1) * S_cq ^ (1 / q) := by rw [norm_dualSignedPow hpq.symm]
      have hg_split : ‖g‖ ^ (q - 1) * ‖g‖ = ‖g‖ ^ q := by
        rw [← Real.rpow_add_one hg_pos.ne', sub_add_cancel]
      exact le_of_mul_le_mul_left (by nlinarith) (Real.rpow_pos_of_pos hg_pos _)

/-- **Repaired Theorem 3.13** of `Cheng_Felder_Interpolation.tex`: for
Hölder conjugate $1 < p, q < \infty$ and $z : \mathbb{N} \to B(0, 1)$, the normalized kernels
$\{\Lambda_{z_k} / \|\Lambda_{z_k}\|_q\}_{k=0}^\infty$ form a Riesz system in $\ell^q_A$ if and
only if $z$ is a universal interpolation sequence for $\ell^p_A$ **and** the weighted evaluation
sequence $(f(z_k) (1 - \|z_k\|^q)^{1/q})_k$ belongs to $\ell^p$ for every $f \in \ell^p_A$. -/
theorem isRieszSequence_iff_isUniversalInterpSeq_and_memℓp {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) :
    IsRieszSequence q z hz ↔ IsUniversalInterpSeq p q z ∧
      ∀ f : LpAnalytic p,
        Memℓp (fun k : ℕ ↦ f (z k) * (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ))
          (ENNReal.ofReal p) := by
  rw [isRieszSequence_iff, ← isUniversalInterpSeq_iff_isLowerKernelBounded hpq hz]
  exact ⟨fun ⟨hU, hUB⟩ ↦ ⟨hU, (isUpperKernelBounded_iff_forall_memℓp hpq hz
    (isUniversalInterpSeq_iff.mp hU).2.1).mp hUB⟩, fun ⟨hU, hmem⟩ ↦
    ⟨hU, (isUpperKernelBounded_iff_forall_memℓp hpq hz
      (isUniversalInterpSeq_iff.mp hU).2.1).mpr hmem⟩⟩

/-- **Proposition 3.14** (`Cheng_Felder_Interpolation.tex`, lines 576--584): every universal
interpolation sequence $z : \mathbb{N} \to B(0, 1)$ for $\ell^p_A$ ($1 < p < \infty$, Hölder
conjugate to $q$) is a pre-zero set of $\ell^p_A$. -/
theorem isPreZeroSet_of_isUniversalInterpSeq {p q : ℝ} [Fact (1 ≤ p)]
    (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hU : IsUniversalInterpSeq p q z) :
    IsPreZeroSet p z := by
  rcases isUniversalInterpSeq_iff.mp hU with ⟨hz, hinj, hinterp⟩
  let wt₀ : ℂ := (((1 - ‖z 0‖ ^ q) ^ (1 / q) : ℝ) : ℂ)
  have hwt₀_ne : wt₀ ≠ 0 := ofReal_ne_zero.mpr (weight_pos hpq.symm.pos (hz 0)).ne'
  obtain ⟨f, hf⟩ := hinterp (lp.single (ENNReal.ofReal p) 0 wt₀)
  have hf0 : f (z 0) = 1 := mul_right_cancel₀ hwt₀_ne (by simpa [wt₀] using hf 0)
  have hfk : ∀ k : ℕ, k ≠ 0 → f (z k) = 0 := fun k hk ↦ by
    have h := hf k; rw [lp.single_apply, Pi.single_eq_of_ne hk] at h
    exact (mul_eq_zero.mp h).resolve_right (ofReal_ne_zero.mpr (weight_pos hpq.symm.pos (hz k)).ne')
  let F : LpAnalytic p := l1Mul p (monomial 1 1 1 - const 1 (z 0)) f
  refine isPreZeroSet_iff.mpr ⟨hz, hinj, F, ?_, fun k ↦ ?_⟩
  · intro hF0
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
      (f.differentiableOn.continuousOn.continuousAt (isOpen_ball.mem_nhds (hz 0))) 1 zero_lt_one
    let r : ℝ := min (δ / 2) ((1 - ‖z 0‖) / 2)
    have hr_pos : 0 < r := lt_min (by positivity)
      (div_pos (sub_pos.mpr (mem_ball_zero_iff.mp (hz 0))) zero_lt_two)
    let ζ : ℂ := z 0 + (r : ℂ)
    have hζ_ball : ζ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      calc ‖z 0 + (r : ℂ)‖ ≤ ‖z 0‖ + ‖(r : ℂ)‖ := norm_add_le _ _
        _ = ‖z 0‖ + r := by rw [Complex.norm_of_nonneg hr_pos.le]
        _ < 1 := by linarith [min_le_right (δ / 2) ((1 - ‖z 0‖) / 2), mem_ball_zero_iff.mp (hz 0)]
    have hfζ_ne : f ζ ≠ 0 := fun h0 ↦ by
      have hdist := hball (by
        rw [dist_eq_norm, show ζ - z 0 = (r : ℂ) by dsimp [ζ]; ring,
          Complex.norm_of_nonneg hr_pos.le]
        linarith [min_le_left (δ / 2) ((1 - ‖z 0‖) / 2)])
      rw [h0, hf0, dist_zero_left, norm_one] at hdist; exact lt_irrefl 1 hdist
    have hFζ : F ζ = (r : ℂ) * f ζ := by
      dsimp [F]; rw [l1Mul_apply, sub_apply, monomial_apply_of_mem 1 1 1 hζ_ball,
        const_apply_of_mem 1 (z 0) hζ_ball, one_mul, pow_one]; dsimp [ζ]; ring
    exact mul_ne_zero (ofReal_ne_zero.mpr hr_pos.ne') hfζ_ne (hFζ.symm.trans (by rw [hF0]; rfl))
  · rcases eq_or_ne k 0 with rfl | hk
    · dsimp [F]; rw [l1Mul_apply, sub_apply, monomial_apply_of_mem 1 1 1 (hz 0),
        const_apply_of_mem 1 (z 0) (hz 0), one_mul, pow_one, sub_self, zero_mul]
    · dsimp [F]; rw [l1Mul_apply, hfk k hk, mul_zero]

end UniversalInterpolationAndRiesz

end LpAnalytic

end Papers.arxiv_2210_05823

end
