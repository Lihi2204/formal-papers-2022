module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Raymond Cheng and Christopher Felder,
"On Interpolation by Functions in \ell_A^p", arXiv:2210.05823 (v1),
https://arxiv.org/abs/2210.05823. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2210_05823.Boundedness
public import Papers.arxiv_2210_05823.BoundednessCounterexample
public import Papers.arxiv_2210_05823.Continuity

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Matrix Analysis of Extremal Interpolants and Normalized Evaluation Kernels

Section 5A (Theorem 5.1 and matrix representation of $\Phi$ and $\Psi$, lines 781--836) of Raymond
Cheng and Christopher Felder, *On Interpolation by Functions in $\ell_A^p$* (`arXiv:2210.05823v1`),
formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_05823.LpAnalytic.phiMatrixEntry`,
  `Papers.arxiv_2210_05823.LpAnalytic.psiMatrixEntry`,
  `Papers.arxiv_2210_05823.LpAnalytic.tsum_phiMatrixEntry_mul_psiMatrixEntry`: entries of the
  infinite matrices $\Phi$ and $\Psi$, identification of the columns of $\Psi$ with the normalized
  evaluation kernels $\hat\Lambda_{z_k}$, and the algebraic identity $\Phi \Psi = I$.
* `Papers.arxiv_2210_05823.LpAnalytic.vanishingInfSubspace`,
  `Papers.arxiv_2210_05823.LpAnalytic.RepresentsPsiOp`,
  `Papers.arxiv_2210_05823.LpAnalytic.exists_representsPsiOp_iff_isUpperKernelBounded`,
  `Papers.arxiv_2210_05823.LpAnalytic.exists_representsPsiOp_boundedBelow_iff_isRieszSequence`,
  `Papers.arxiv_2210_05823.LpAnalytic.psiTransposeCLM`,
  `Papers.arxiv_2210_05823.LpAnalytic.psiTransposeQuotientCLM`: vanishing subspace
  $\mathscr{K} = \ker \Psi^T$, boundedness and lower-boundedness of $\Psi : \ell^q \to \ell^q$,
  and boundedness of $\Psi^T$ on $\ell^p_A$ and on the quotient $\ell^p_A / \mathscr{K}$.
* `Papers.arxiv_2210_05823.LpAnalytic.matrixAnalysis_tfae`,
  `Papers.arxiv_2210_05823.LpAnalytic.tendsto_sum_quotient_extremalInterp`,
  `Papers.arxiv_2210_05823.LpAnalytic.pairing_extremalInterp_psiOp`,
  `Papers.arxiv_2210_05823.LpAnalytic.exists_phiTransposeCLM_of_p_eq_two`: sharp repaired
  Theorem 5.1, quotient-space interpolation series via $\Phi^T$ for all $1 < p < \infty$, left
  inverse pairing $\langle f_j, \Psi a \rangle = a_j$, and unquotiented Hilbert-space operator
  $\Phi^T : \ell^2 \to \ell^2_A$ for $p = 2$.
* `LpAnalytic.exists_universalInterp_and_infDist_pos_not_representsPsiOp_of_lt_two`:
  explicit counterexample refuting printed `(i) ⇒ (ii)` of Theorem 5.1 for every $1 < p < 2$.

## Source correspondence

* `Cheng_Felder_Interpolation.tex`, Section 5 (`\label{matrix-analysis}`, lines 781--836):
  definitions of $\Phi$ and $\Psi$, algebraic identity $I = \Phi \Psi$, repaired Theorem 5.1,
  interpolation series via $\Phi^T$, and the $p = 2$ full-space operator $\Phi^T$.

## Formalization Notes

* **Theorem 5.1 (`\label{matrix-analysis}`, `arXiv:2210.05823v1`, lines 811--828)**: The printed
  theorem asserts that under minimality $\mathrm{dist}(\hat\Lambda_{z_j},
  \mathrm{span}\{\Lambda_{z_k}\}_{k \ne j}) > 0$, universal interpolation `(i)` is equivalent to
  $\Psi : \ell^q \to \ell^q$ being bounded and bounded below `(ii)` and to $\Phi$ representing a
  bounded invertible operator from $\ell^q$ onto $\ell^q / \ker \Psi^T$ `(iii)` (with an additional
  exponent/transpose typo in `(iii)`, where the quotient is $\ell^p_A / \ker \Psi^T$ and the map is
  $\Phi^T = (\Psi^T)^{-1}$). Because `(i)` alone is equivalent to `(LB)` rather than the full Riesz
  condition `(LB) ∧ (UB)` (inherited from Theorem 3.13), printed `(i) ⇒ (ii)` fails for every
  $1 < p < 2$: `exists_universalInterp_and_infDist_pos_not_representsPsiOp_of_lt_two` exhibits a
  minimal universal interpolation sequence for which $\Psi$ does not even represent a bounded
  operator on $\ell^q$. Adding the Carleson-type embedding $\Psi^T(\ell^p_A) \subseteq \ell^p$ to
  `(i)` and stating `(iii')` on $\ell^p \simeq \ell^p_A / \ker \Psi^T$ yields the sharp
  equivalence `matrixAnalysis_tfae`.
-/

public section

namespace Papers.arxiv_2210_05823

open Complex Filter Metric Set
open scoped ComplexConjugate ENNReal NNReal Real Topology

namespace LpAnalytic

/-! ### Matrices $\Phi$ and $\Psi$ and the Algebraic Identity $\Phi \Psi = I$ -/

section MatricesAndAlgebraicIdentity

private lemma weight_pos_of_mem_ball {q : ℝ} (hq : 0 < q) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    0 < (1 - ‖w‖ ^ q) ^ (1 / q) :=
  Real.rpow_pos_of_pos (sub_pos.mpr (Real.rpow_lt_one (norm_nonneg w) (mem_ball_zero_iff.mp hw)
    hq)) _

private lemma seqLp_summable_and_norm_rpow {r : ℝ} [Fact (1 ≤ r)]
    (a : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal r)) :
    Summable (fun k : ℕ ↦ ‖a k‖ ^ r) ∧ ‖a‖ ^ r = ∑' k : ℕ, ‖a k‖ ^ r := by
  have hr : 0 < r := zero_lt_one.trans_le Fact.out
  have htr : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr.le
  have hpos : 0 < (ENNReal.ofReal r).toReal := by rw [htr]; exact hr
  exact ⟨by simpa [htr] using (lp.memℓp a).summable hpos,
    by simpa [htr] using lp.norm_rpow_eq_tsum hpos a⟩

private lemma lp_sum_apply {r : ℝ} {ι : Type*} (s : Finset ι)
    (F : ι → lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal r)) (k : ℕ) :
    (∑ i ∈ s, F i) k = ∑ i ∈ s, F i k := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s his ih =>
    rw [Finset.sum_insert his, lp.coeFn_add, Pi.add_apply, ih, Finset.sum_insert his]

private lemma tendsto_sum_range_smul_single {r : ℝ} [Fact (1 ≤ r)]
    (a : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal r)) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, a k • lp.single (ENNReal.ofReal r) k (1 : ℂ))
      atTop (𝓝 a) := by
  have hr : 0 < r := zero_lt_one.trans_le Fact.out
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let u : ℕ → lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal r) :=
    fun N ↦ ∑ k ∈ Finset.range N, a k • lp.single (ENNReal.ofReal r) k (1 : ℂ)
  have hu_apply (N k : ℕ) : u N k = if k < N then a k else 0 := by
    dsimp [u]; rw [lp_sum_apply]
    by_cases hk : k < N
    · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Pi.single_eq_of_ne (Ne.symm hjk)])
        (fun hnot ↦ absurd (Finset.mem_range.mpr hk) hnot)]
      simp [hk]
    · rw [Finset.sum_eq_zero fun j hj ↦ by
        have hkj : k ≠ j := fun h ↦ hk (h ▸ Finset.mem_range.mp hj)
        simp [Pi.single_eq_of_ne hkj]]
      simp [hk]
  obtain ⟨ha_sum, _⟩ := seqLp_summable_and_norm_rpow a
  have hnorm_rpow (N : ℕ) :
      ‖u N - a‖ ^ r = (∑' k : ℕ, ‖a k‖ ^ r) - ∑ k ∈ Finset.range N, ‖a k‖ ^ r := by
    rw [(seqLp_summable_and_norm_rpow (u N - a)).2]
    have hsplit := ha_sum.sum_add_tsum_nat_add N
    have htail : (∑' k : ℕ, ‖(u N - a) k‖ ^ r) = ∑' k : ℕ, ‖a (k + N)‖ ^ r := by
      rw [← (seqLp_summable_and_norm_rpow (u N - a)).1.sum_add_tsum_nat_add N]
      have hpre : ∑ k ∈ Finset.range N, ‖(u N - a) k‖ ^ r = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [lp.coeFn_sub, Pi.sub_apply, hu_apply, ite_eq_left_iff.mpr
            (fun h ↦ absurd (Finset.mem_range.mp hk) h), sub_self, norm_zero,
            Real.zero_rpow hr.ne']
      rw [hpre, zero_add]
      refine tsum_congr fun k ↦ ?_
      have hge : ¬ k + N < N := by omega
      rw [lp.coeFn_sub, Pi.sub_apply, hu_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hge),
        zero_sub, norm_neg]
    rw [htail]; linarith
  have htend_rpow : Tendsto (fun N : ℕ ↦ ‖u N - a‖ ^ r) atTop (𝓝 0) := by
    simp_rw [hnorm_rpow]
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' k : ℕ, ‖a k‖ ^ r)).sub ha_sum.hasSum.tendsto_sum_nat
  have htend_norm := ((Real.continuous_rpow_const (by positivity : 0 ≤ 1 / r)).tendsto 0).comp
    htend_rpow
  rw [Real.zero_rpow (by positivity : (1 / r) ≠ 0)] at htend_norm
  refine htend_norm.congr fun N ↦ ?_
  dsimp only [Function.comp_def]
  rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hr.ne', Real.rpow_one]

/-- Entry $\phi_{j, k}$ of the extremal-interpolant matrix $\Phi$: the $k$-th Maclaurin coefficient
of the canonical infinite extremal interpolant $f_j \in \ell^p_A$. -/
noncomputable def phiMatrixEntry (p q : ℝ) [Fact (1 ≤ p)] (hpq : p.HolderConjugate q)
    (z : ℕ → ℂ) (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1)
    (hex : ∀ j : ℕ, HasExtremalInterp p q z j) (j k : ℕ) : ℂ :=
  (extremalInterp p q hpq z hz j (hex j)).coeff k

theorem phiMatrixEntry_def (p q : ℝ) [Fact (1 ≤ p)] (hpq : p.HolderConjugate q)
    (z : ℕ → ℂ) (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1)
    (hex : ∀ j : ℕ, HasExtremalInterp p q z j) (j k : ℕ) :
    phiMatrixEntry p q hpq z hz hex j k =
      (extremalInterp p q hpq z hz j (hex j)).coeff k := by rfl

/-- Entry $\Psi_{j, k} := z_k^j (1 - |z_k|^q)^{1/q}$ of the normalized evaluation-kernel matrix
$\Psi$. -/
noncomputable def psiMatrixEntry (q : ℝ) (z : ℕ → ℂ) (j k : ℕ) : ℂ :=
  z k ^ j * (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ)

theorem psiMatrixEntry_def (q : ℝ) (z : ℕ → ℂ) (j k : ℕ) :
    psiMatrixEntry q z j k = z k ^ j * (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ) := by rfl

/-- The $k$-th column of $\Psi$ consists of the Maclaurin coefficients of the normalized
evaluation kernel $\hat\Lambda_{z_k} = \Lambda_{z_k} / \|\Lambda_{z_k}\|_q$. -/
theorem psiMatrixEntry_eq_normEvalKernel_coeff {q : ℝ} [Fact (1 ≤ q)] {z : ℕ → ℂ} {k : ℕ}
    (hz : z k ∈ ball (0 : ℂ) 1) (j : ℕ) :
    psiMatrixEntry q z j k = (normEvalKernel q (z k) hz).coeff j := by
  rw [psiMatrixEntry_def, normEvalKernel_eq_weight_smul]
  change z k ^ j * (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ) =
    ((((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ) • evalKernel q (z k) hz).coeff j
  rw [coeff_smul, evalKernel_coeff, mul_comm]

/-- Absolute summability of each formal product entry $\sum_k \phi_{j, k} \Psi_{k, m}$. -/
theorem summable_phiMatrixEntry_mul_psiMatrixEntry {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1)
    (hex : ∀ j : ℕ, HasExtremalInterp p q z j) (j m : ℕ) :
    Summable (fun k : ℕ ↦ phiMatrixEntry p q hpq z hz hex j k * psiMatrixEntry q z k m) := by
  refine (summable_coeff_mul hpq (extremalInterp p q hpq z hz j (hex j))
    (normEvalKernel q (z m) (hz m))).congr fun k ↦ ?_
  rw [phiMatrixEntry_def, psiMatrixEntry_eq_normEvalKernel_coeff (hz m) k]

/-- **Algebraic identity $\Phi \Psi = I$**: under existence of all canonical extremal interpolants
$f_j$ (equivalently minimality of the evaluation kernels),
$\sum_{k=0}^\infty \phi_{j, k} \Psi_{k, m} = \delta_{j, m}$ for all $j, m \in \mathbb{N}$. -/
theorem tsum_phiMatrixEntry_mul_psiMatrixEntry {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1)
    (hex : ∀ j : ℕ, HasExtremalInterp p q z j) (j m : ℕ) :
    (∑' k : ℕ, phiMatrixEntry p q hpq z hz hex j k * psiMatrixEntry q z k m) =
      if j = m then 1 else 0 := by
  have htsum : (∑' k : ℕ, phiMatrixEntry p q hpq z hz hex j k * psiMatrixEntry q z k m) =
      pairing (extremalInterp p q hpq z hz j (hex j)) (normEvalKernel q (z m) (hz m)) := by
    rw [pairing_def]
    exact tsum_congr fun k ↦ by
      rw [phiMatrixEntry_def, psiMatrixEntry_eq_normEvalKernel_coeff (hz m) k]
  rw [htsum, pairing_normEvalKernel]
  by_cases hjm : j = m
  · subst hjm; simp only [↓reduceIte]
    exact extremalInterp_apply_self hpq hz (hex j)
  · rw [ite_eq_right_iff.mpr (absurd · hjm),
      extremalInterp_apply_of_ne hpq hz (hex j) (Ne.symm hjm), mul_zero]

end MatricesAndAlgebraicIdentity

/-! ### Vanishing Subspace $\mathscr{K} = \ker \Psi^T$, Boundedness of $\Psi$ and $\Psi^T$ -/

section VanishingSubspaceAndOperators

/-- Infinite vanishing subspace $\mathscr{K} = \{f \in \ell^p_A : \forall k,\, f(z_k) = 0\}$. -/
def vanishingInfSubspace (p : ℝ) (z : ℕ → ℂ) : Submodule ℂ (LpAnalytic p) where
  carrier := {f : LpAnalytic p | ∀ k : ℕ, f (z k) = 0}
  zero_mem' := fun _ ↦ rfl
  add_mem' := fun hf hg k ↦ by simp [hf k, hg k]
  smul_mem' := fun _ _ hf k ↦ by simp [hf k]

theorem vanishingInfSubspace_def (p : ℝ) (z : ℕ → ℂ) :
    (vanishingInfSubspace p z : Set (LpAnalytic p)) =
      {f : LpAnalytic p | ∀ k : ℕ, f (z k) = 0} := by rfl

@[simp, grind =] theorem mem_vanishingInfSubspace_iff {p : ℝ} {z : ℕ → ℂ} {f : LpAnalytic p} :
    f ∈ vanishingInfSubspace p z ↔ ∀ k : ℕ, f (z k) = 0 := Iff.rfl

/-- The infinite vanishing subspace $\mathscr{K} \subseteq \ell^p_A$ is closed. -/
theorem isClosed_vanishingInfSubspace {p : ℝ} [Fact (1 ≤ p)] {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) :
    IsClosed (vanishingInfSubspace p z : Set (LpAnalytic p)) := by
  rw [show (vanishingInfSubspace p z : Set (LpAnalytic p)) =
    ⋂ k : ℕ, {f : LpAnalytic p | evalCLM p (z k) (hz k) f = 0} by
      ext f; simp [mem_vanishingInfSubspace_iff]]
  exact isClosed_iInter fun k ↦ isClosed_eq (evalCLM p (z k) (hz k)).continuous continuous_const

/-- Predicate expressing that a bounded linear operator $T : \ell^q \to \ell^q$ is represented
by the matrix $\Psi$ on the canonical basis $\{e_k\}$ of $\ell^q$. -/
def RepresentsPsiOp (q : ℝ) [Fact (1 ≤ q)] (z : ℕ → ℂ)
    (T : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q) →L[ℂ]
      lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q)) : Prop :=
  ∀ k j : ℕ, T (lp.single (ENNReal.ofReal q) k 1) j = psiMatrixEntry q z j k

theorem representsPsiOp_def (q : ℝ) [Fact (1 ≤ q)] (z : ℕ → ℂ)
    (T : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q) →L[ℂ]
      lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q)) :
    RepresentsPsiOp q z T =
      (∀ k j : ℕ, T (lp.single (ENNReal.ofReal q) k 1) j = psiMatrixEntry q z j k) := by rfl

@[simp, grind =] theorem representsPsiOp_iff {q : ℝ} [Fact (1 ≤ q)] {z : ℕ → ℂ}
    {T : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q) →L[ℂ]
      lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q)} :
    RepresentsPsiOp q z T ↔
      ∀ k j : ℕ, T (lp.single (ENNReal.ofReal q) k 1) j = psiMatrixEntry q z j k := Iff.rfl

private lemma representsPsiOp_single_eq_toLp {q : ℝ} [Fact (1 ≤ q)] {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1)
    {T : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q) →L[ℂ] lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q)}
    (hT : RepresentsPsiOp q z T) (k : ℕ) :
    T (lp.single (ENNReal.ofReal q) k 1) = (normEvalKernel q (z k) (hz k)).toLp := by
  ext j
  rw [hT k j, psiMatrixEntry_eq_normEvalKernel_coeff (hz k) j, toLp_apply]

private lemma norm_sum_normEvalKernel_le_of_isUpperKernelBounded {q : ℝ} [Fact (1 ≤ q)]
    {z : ℕ → ℂ} {hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1} {C₂ : ℝ} (hC₂ : 0 < C₂)
    (hUB : ∀ c : ℕ →₀ ℂ, c ≠ 0 →
      ‖c.sum fun k ck ↦ ck • evalKernel q (z k) (hz k)‖ /
        (c.sum fun k ck ↦ ‖ck‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q) ^ (1 / q) ≤ C₂)
    (s : Finset ℕ) (a : ℕ → ℂ) :
    ‖∑ k ∈ s, a k • (normEvalKernel q (z k) (hz k)).toLp‖ ≤
      C₂ * (∑ k ∈ s, ‖a k‖ ^ q) ^ (1 / q) := by
  have hq0 : 0 < q := zero_lt_one.trans_le Fact.out
  by_cases ha0 : ∀ k ∈ s, a k = 0
  · have hsum0 : (∑ k ∈ s, a k • (normEvalKernel q (z k) (hz k)).toLp) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [ha0 k hk, zero_smul]
    rw [hsum0, norm_zero]
    exact mul_nonneg hC₂.le (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) q) _)
  · push Not at ha0
    obtain ⟨k₀, hk₀s, hak₀⟩ := ha0
    let b : ℕ → ℂ := fun k ↦ a k * ((‖evalKernel q (z k) (hz k)‖⁻¹ : ℝ) : ℂ)
    let c : ℕ →₀ ℂ := ∑ k ∈ s, Finsupp.single k (b k)
    have hc_apply (k : ℕ) : c k = if k ∈ s then b k else 0 := by
      classical
      dsimp [c]; rw [Finset.sum_apply']
      by_cases hks : k ∈ s
      · rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik])
          (fun hnot ↦ absurd hks hnot), Finsupp.single_eq_same]
        simp only [hks, ↓reduceIte]
      · rw [Finset.sum_eq_zero fun i hi ↦ by simp [show i ≠ k from fun h ↦ hks (h ▸ hi)]]
        simp only [hks, ↓reduceIte]
    have hc_sub : c.support ⊆ s := fun k hk ↦ by
      by_contra hnot
      exact (Finsupp.mem_support_iff.mp hk) (by rw [hc_apply]; simp only [hnot, ↓reduceIte])
    have hc_ne : c ≠ 0 := fun h0 ↦ by
      have hk := congrArg (fun d : ℕ →₀ ℂ ↦ d k₀) h0
      rw [hc_apply] at hk
      simp only [hk₀s, ↓reduceIte, b, Finsupp.coe_zero, Pi.zero_apply] at hk
      have hinv : ((‖evalKernel q (z k₀) (hz k₀)‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (evalKernel_ne_zero q _ _)))
      exact mul_ne_zero hak₀ hinv hk
    have hsum_eq : (∑ k ∈ s, a k • (normEvalKernel q (z k) (hz k)).toLp) =
        (c.sum fun k ck ↦ ck • evalKernel q (z k) (hz k)).toLp := by
      change _ = (∑ k ∈ c.support, c k • evalKernel q (z k) (hz k)).toLp
      rw [Finset.sum_subset hc_sub fun k _ hnot ↦ by
        rw [Finsupp.notMem_support_iff.mp hnot, zero_smul],
        ← coeffEquiv_apply, map_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [coeffEquiv_apply, toLp_smul, hc_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
      dsimp [b]
      rw [normEvalKernel_def]
      change a k • (((‖evalKernel q (z k) (hz k)‖⁻¹ : ℝ) : ℂ) • evalKernel q (z k) (hz k)).toLp = _
      rw [toLp_smul, smul_smul]
    have hden_eq : (c.sum fun k ck ↦ ‖ck‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q) =
        ∑ k ∈ s, ‖a k‖ ^ q := by
      change ∑ k ∈ c.support, ‖c k‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q = _
      rw [Finset.sum_subset hc_sub fun k _ hnot ↦ by
        rw [Finsupp.notMem_support_iff.mp hnot, norm_zero, Real.zero_rpow hq0.ne', zero_mul]]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_pos : 0 < ‖evalKernel q (z k) (hz k)‖ := norm_pos_iff.mpr (evalKernel_ne_zero q _ _)
      rw [hc_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
      dsimp [b]
      rw [norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr hk_pos.le),
        Real.mul_rpow (norm_nonneg _) (inv_nonneg.mpr hk_pos.le), mul_assoc,
        ← Real.mul_rpow (inv_nonneg.mpr hk_pos.le) hk_pos.le,
        inv_mul_cancel₀ hk_pos.ne', Real.one_rpow, mul_one]
    have hS_pos : 0 < ∑ k ∈ s, ‖a k‖ ^ q := lt_of_lt_of_le
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr hak₀) q)
      (Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q) hk₀s)
    have hC := hUB c hc_ne
    rw [hden_eq, div_le_iff₀ (Real.rpow_pos_of_pos hS_pos _)] at hC
    rwa [hsum_eq, ← norm_def]

private lemma norm_sum_normEvalKernel_ge_of_isLowerKernelBounded {q : ℝ} [Fact (1 ≤ q)]
    {z : ℕ → ℂ} {hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1} {C₁ : ℝ} (_hC₁ : 0 < C₁)
    (hLB : ∀ c : ℕ →₀ ℂ, c ≠ 0 →
      C₁ ≤ ‖c.sum fun k ck ↦ ck • evalKernel q (z k) (hz k)‖ /
        (c.sum fun k ck ↦ ‖ck‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q) ^ (1 / q))
    (s : Finset ℕ) (a : ℕ → ℂ) :
    C₁ * (∑ k ∈ s, ‖a k‖ ^ q) ^ (1 / q) ≤
      ‖∑ k ∈ s, a k • (normEvalKernel q (z k) (hz k)).toLp‖ := by
  have hq0 : 0 < q := zero_lt_one.trans_le Fact.out
  by_cases ha0 : ∀ k ∈ s, a k = 0
  · have hsum0 : ∑ k ∈ s, ‖a k‖ ^ q = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [ha0 k hk, norm_zero, Real.zero_rpow hq0.ne']
    rw [hsum0, Real.zero_rpow (by positivity), mul_zero]
    exact norm_nonneg _
  · push Not at ha0
    obtain ⟨k₀, hk₀s, hak₀⟩ := ha0
    let b : ℕ → ℂ := fun k ↦ a k * ((‖evalKernel q (z k) (hz k)‖⁻¹ : ℝ) : ℂ)
    let c : ℕ →₀ ℂ := ∑ k ∈ s, Finsupp.single k (b k)
    have hc_apply (k : ℕ) : c k = if k ∈ s then b k else 0 := by
      classical
      dsimp [c]; rw [Finset.sum_apply']
      by_cases hks : k ∈ s
      · rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik])
          (fun hnot ↦ absurd hks hnot), Finsupp.single_eq_same]
        simp only [hks, ↓reduceIte]
      · rw [Finset.sum_eq_zero fun i hi ↦ by simp [show i ≠ k from fun h ↦ hks (h ▸ hi)]]
        simp only [hks, ↓reduceIte]
    have hc_sub : c.support ⊆ s := fun k hk ↦ by
      by_contra hnot
      exact (Finsupp.mem_support_iff.mp hk) (by rw [hc_apply]; simp only [hnot, ↓reduceIte])
    have hc_ne : c ≠ 0 := fun h0 ↦ by
      have hk := congrArg (fun d : ℕ →₀ ℂ ↦ d k₀) h0
      rw [hc_apply] at hk
      simp only [hk₀s, ↓reduceIte, b, Finsupp.coe_zero, Pi.zero_apply] at hk
      have hinv : ((‖evalKernel q (z k₀) (hz k₀)‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (evalKernel_ne_zero q _ _)))
      exact mul_ne_zero hak₀ hinv hk
    have hsum_eq : (∑ k ∈ s, a k • (normEvalKernel q (z k) (hz k)).toLp) =
        (c.sum fun k ck ↦ ck • evalKernel q (z k) (hz k)).toLp := by
      change _ = (∑ k ∈ c.support, c k • evalKernel q (z k) (hz k)).toLp
      rw [Finset.sum_subset hc_sub fun k _ hnot ↦ by
        rw [Finsupp.notMem_support_iff.mp hnot, zero_smul],
        ← coeffEquiv_apply, map_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [coeffEquiv_apply, toLp_smul, hc_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
      dsimp [b]
      rw [normEvalKernel_def]
      change a k • (((‖evalKernel q (z k) (hz k)‖⁻¹ : ℝ) : ℂ) • evalKernel q (z k) (hz k)).toLp = _
      rw [toLp_smul, smul_smul]
    have hden_eq : (c.sum fun k ck ↦ ‖ck‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q) =
        ∑ k ∈ s, ‖a k‖ ^ q := by
      change ∑ k ∈ c.support, ‖c k‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q = _
      rw [Finset.sum_subset hc_sub fun k _ hnot ↦ by
        rw [Finsupp.notMem_support_iff.mp hnot, norm_zero, Real.zero_rpow hq0.ne', zero_mul]]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_pos : 0 < ‖evalKernel q (z k) (hz k)‖ := norm_pos_iff.mpr (evalKernel_ne_zero q _ _)
      rw [hc_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
      dsimp [b]
      rw [norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr hk_pos.le),
        Real.mul_rpow (norm_nonneg _) (inv_nonneg.mpr hk_pos.le), mul_assoc,
        ← Real.mul_rpow (inv_nonneg.mpr hk_pos.le) hk_pos.le,
        inv_mul_cancel₀ hk_pos.ne', Real.one_rpow, mul_one]
    have hS_pos : 0 < ∑ k ∈ s, ‖a k‖ ^ q := lt_of_lt_of_le
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr hak₀) q)
      (Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q) hk₀s)
    have hC := hLB c hc_ne
    rw [hden_eq, le_div_iff₀ (Real.rpow_pos_of_pos hS_pos _)] at hC
    rwa [hsum_eq, ← norm_def]

private lemma finsupp_to_lp_eq_and_norm {q : ℝ} [Fact (1 ≤ q)] {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1)
    {T : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q) →L[ℂ] lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q)}
    (hT : RepresentsPsiOp q z T) (c : ℕ →₀ ℂ) :
    let a : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q) :=
      c.sum fun k ck ↦ (ck * (‖evalKernel q (z k) (hz k)‖ : ℂ)) •
        lp.single (ENNReal.ofReal q) k 1
    T a = (c.sum fun k ck ↦ ck • evalKernel q (z k) (hz k)).toLp ∧
    ‖a‖ = (c.sum fun k ck ↦ ‖ck‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q) ^ (1 / q) := by
  have hq0 : 0 < q := zero_lt_one.trans_le Fact.out
  intro a
  have ha_apply (k : ℕ) : a k = c k * (‖evalKernel q (z k) (hz k)‖ : ℂ) := by
    classical
    change (∑ j ∈ c.support, (c j * (‖evalKernel q (z j) (hz j)‖ : ℂ)) •
      lp.single (ENNReal.ofReal q) j (1 : ℂ)) k = _
    rw [lp_sum_apply]
    by_cases hk : k ∈ c.support
    · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Pi.single_eq_of_ne (Ne.symm hjk)])
        (fun hnot ↦ absurd hk hnot)]; simp
    · rw [Finset.sum_eq_zero fun j hj ↦ by
        simp [Pi.single_eq_of_ne (show k ≠ j from fun h ↦ hk (h ▸ hj))]]
      simp [Finsupp.notMem_support_iff.mp hk]
  constructor
  · change T (∑ k ∈ c.support, (c k * (‖evalKernel q (z k) (hz k)‖ : ℂ)) •
      lp.single (ENNReal.ofReal q) k 1) = (∑ k ∈ c.support, c k • evalKernel q (z k) (hz k)).toLp
    rw [map_sum, ← coeffEquiv_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, representsPsiOp_single_eq_toLp hz hT k, coeffEquiv_apply, toLp_smul]
    conv_rhs => rw [evalKernel_eq_norm_smul_normEvalKernel]
    change (c k * (‖evalKernel q (z k) (hz k)‖ : ℂ)) • (normEvalKernel q (z k) (hz k)).toLp =
      c k • (((‖evalKernel q (z k) (hz k)‖ : ℝ) : ℂ) • normEvalKernel q (z k) (hz k)).toLp
    rw [toLp_smul, smul_smul]
  · have hpow : ‖a‖ ^ q = c.sum fun k ck ↦ ‖ck‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q := by
      rw [(seqLp_summable_and_norm_rpow a).2, tsum_eq_sum (s := c.support) fun k hk ↦ by
        rw [ha_apply, Finsupp.notMem_support_iff.mp hk, zero_mul, norm_zero,
          Real.zero_rpow hq0.ne']]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ha_apply, norm_mul, Complex.norm_of_nonneg (norm_nonneg _),
        Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    rw [← hpow, ← Real.rpow_mul (norm_nonneg a), mul_one_div_cancel hq0.ne', Real.rpow_one]

/-- **Boundedness equivalence for $\Psi$**: for an injective sequence $z : \mathbb{N} \to B(0, 1)$,
the matrix $\Psi$ represents a bounded linear operator $T : \ell^q \to \ell^q$ if and only if
$z$ satisfies the upper kernel bound `(UB)` at exponent $q$. -/
theorem exists_representsPsiOp_iff_isUpperKernelBounded {q : ℝ} [Fact (1 ≤ q)] {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (hinj : Function.Injective z) :
    (∃ T : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q) →L[ℂ] lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q),
      RepresentsPsiOp q z T) ↔ IsUpperKernelBounded q z hz := by
  have hq0 : 0 < q := zero_lt_one.trans_le Fact.out
  constructor
  · rintro ⟨T, hT⟩
    refine isUpperKernelBounded_iff.mpr ⟨hinj, ‖T‖ + 1, by positivity, fun c hc ↦ ?_⟩
    obtain ⟨hTa, ha_norm⟩ := finsupp_to_lp_eq_and_norm hz hT c
    let a : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q) :=
      c.sum fun k ck ↦ (ck * (‖evalKernel q (z k) (hz k)‖ : ℂ)) •
        lp.single (ENNReal.ofReal q) k 1
    have hden_pos :
        0 < (c.sum fun k ck ↦ ‖ck‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q) ^ (1 / q) := by
      obtain ⟨k₀, hk₀⟩ := Finsupp.support_nonempty_iff.mpr hc
      refine Real.rpow_pos_of_pos (lt_of_lt_of_le ?_ (Finset.single_le_sum
        (fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) q)
          (Real.rpow_nonneg (norm_nonneg _) q)) hk₀)) _
      exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr (Finsupp.mem_support_iff.mp hk₀)) q)
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr (evalKernel_ne_zero q _ _)) q)
    rw [div_le_iff₀ hden_pos, ← ha_norm, norm_def, ← hTa]
    exact (T.le_opNorm a).trans (by nlinarith [norm_nonneg a])
  · intro hUB
    rcases isUpperKernelBounded_iff.mp hUB with ⟨_, C₂, hC₂, hC₂_le⟩
    let S : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q) → ℕ →
        lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q) :=
      fun a N ↦ ∑ k ∈ Finset.range N, a k • (normEvalKernel q (z k) (hz k)).toLp
    have hS_cauchy (a : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q)) : CauchySeq (S a) := by
      obtain ⟨ha_sum, _⟩ := seqLp_summable_and_norm_rpow a
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hδ : 0 < (ε / C₂) ^ q := Real.rpow_pos_of_pos (div_pos hε hC₂) q
      obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp ha_sum.hasSum.tendsto_sum_nat.cauchySeq
        ((ε / C₂) ^ q) hδ
      refine ⟨N₀, fun m hm n hn ↦ ?_⟩
      have hdiff_le {u v : ℕ} (huv : u ≤ v) (hu : N₀ ≤ u) :
          ‖S a v - S a u‖ < ε := by
        have hsub : S a v - S a u =
            ∑ k ∈ Finset.Ico u v, a k • (normEvalKernel q (z k) (hz k)).toLp := by
          dsimp [S]
          rw [← Finset.sum_range_add_sum_Ico _ huv, add_sub_cancel_left]
        have hsum_Ico : ∑ k ∈ Finset.Ico u v, ‖a k‖ ^ q < (ε / C₂) ^ q := by
          have hdist := hN₀ v (hu.trans huv) u hu
          rw [Real.dist_eq, ← Finset.sum_range_add_sum_Ico _ huv, add_sub_cancel_left,
            abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q)]
            at hdist
          exact hdist
        have hle := norm_sum_normEvalKernel_le_of_isUpperKernelBounded hC₂ hC₂_le
          (Finset.Ico u v) (fun k ↦ a k)
        rw [← hsub] at hle
        have hlt : (∑ k ∈ Finset.Ico u v, ‖a k‖ ^ q) ^ (1 / q) < ε / C₂ := by
          have hr := Real.rpow_lt_rpow
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q) hsum_Ico
            (by positivity : 0 < 1 / q)
          rwa [← Real.rpow_mul (div_pos hε hC₂).le, mul_one_div_cancel hq0.ne',
            Real.rpow_one] at hr
        calc ‖S a v - S a u‖ ≤ C₂ * (∑ k ∈ Finset.Ico u v, ‖a k‖ ^ q) ^ (1 / q) := hle
          _ < C₂ * (ε / C₂) := mul_lt_mul_of_pos_left hlt hC₂
          _ = ε := mul_div_cancel₀ ε hC₂.ne'
      rw [dist_eq_norm]
      rcases le_total m n with hmn | hnm
      · rw [norm_sub_rev]; exact hdiff_le hmn hm
      · exact hdiff_le hnm hn
    have hS_lim (a : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q)) :
        Tendsto (S a) atTop (𝓝 (limUnder atTop (S a))) :=
      tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hS_cauchy a))
    let Tlin : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q) →ₗ[ℂ]
        lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q) :=
      { toFun := fun a ↦ limUnder atTop (S a)
        map_add' := fun a b ↦ by
          have hab : S (a + b) = fun N ↦ S a N + S b N := funext fun N ↦ by
            dsimp [S]; rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [add_smul]
          exact tendsto_nhds_unique (hab ▸ hS_lim (a + b)) ((hS_lim a).add (hS_lim b))
        map_smul' := fun c a ↦ by
          have hca : S (c • a) = fun N ↦ c • S a N := funext fun N ↦ by
            dsimp [S]; rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_smul]
          exact tendsto_nhds_unique (hca ▸ hS_lim (c • a)) ((hS_lim a).const_smul c) }
    let T : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q) →L[ℂ] lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q) :=
      Tlin.mkContinuous C₂ fun a ↦ by
        obtain ⟨ha_sum, ha_norm⟩ := seqLp_summable_and_norm_rpow a
        refine le_of_tendsto (hS_lim a).norm (Eventually.of_forall fun N ↦ ?_)
        refine (norm_sum_normEvalKernel_le_of_isUpperKernelBounded hC₂ hC₂_le (Finset.range N)
          (fun k ↦ a k)).trans ?_
        gcongr
        have hsum_le : ∑ k ∈ Finset.range N, ‖a k‖ ^ q ≤ ‖a‖ ^ q := by
          rw [ha_norm]
          exact ha_sum.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q
        have hr := Real.rpow_le_rpow
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q) hsum_le
          (by positivity : 0 ≤ 1 / q)
        rwa [← Real.rpow_mul (norm_nonneg a), mul_one_div_cancel hq0.ne', Real.rpow_one] at hr
    refine ⟨T, fun k j ↦ ?_⟩
    have hconst : Tendsto (S (lp.single (ENNReal.ofReal q) k 1)) atTop
        (𝓝 (normEvalKernel q (z k) (hz k)).toLp) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop k] with N hNk
      dsimp [S]
      rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [Pi.single_eq_of_ne hik])
        (fun hnot ↦ absurd (Finset.mem_range.mpr hNk) hnot)]
      simp
    have hTk : T (lp.single (ENNReal.ofReal q) k 1) = (normEvalKernel q (z k) (hz k)).toLp :=
      tendsto_nhds_unique (hS_lim _) hconst
    rw [hTk, toLp_apply, psiMatrixEntry_eq_normEvalKernel_coeff (hz k) j]

/-- **Riesz-system characterization of $\Psi$**: for injective $z : \mathbb{N} \to B(0, 1)$, $\Psi$
represents a bounded linear operator $T : \ell^q \to \ell^q$ that is bounded below if and only if
the normalized evaluation kernels $\{\hat\Lambda_{z_k}\}$ form a Riesz system in $\ell^q_A$. -/
theorem exists_representsPsiOp_boundedBelow_iff_isRieszSequence {q : ℝ} [Fact (1 ≤ q)]
    {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (hinj : Function.Injective z) :
    (∃ T : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q) →L[ℂ] lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q),
      RepresentsPsiOp q z T ∧ ∃ c : ℝ, 0 < c ∧ ∀ a, c * ‖a‖ ≤ ‖T a‖) ↔
      IsRieszSequence q z hz := by
  have hq0 : 0 < q := zero_lt_one.trans_le Fact.out
  constructor
  · rintro ⟨T, hT, c₀, hc₀, hbelow⟩
    refine isRieszSequence_iff.mpr ⟨?_,
      (exists_representsPsiOp_iff_isUpperKernelBounded hz hinj).mp ⟨T, hT⟩⟩
    refine isLowerKernelBounded_iff.mpr ⟨hinj, c₀, hc₀, fun c hc ↦ ?_⟩
    obtain ⟨hTa, ha_norm⟩ := finsupp_to_lp_eq_and_norm hz hT c
    let a : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q) :=
      c.sum fun k ck ↦ (ck * (‖evalKernel q (z k) (hz k)‖ : ℂ)) •
        lp.single (ENNReal.ofReal q) k 1
    have hden_pos :
        0 < (c.sum fun k ck ↦ ‖ck‖ ^ q * ‖evalKernel q (z k) (hz k)‖ ^ q) ^ (1 / q) := by
      obtain ⟨k₀, hk₀⟩ := Finsupp.support_nonempty_iff.mpr hc
      refine Real.rpow_pos_of_pos (lt_of_lt_of_le ?_ (Finset.single_le_sum
        (fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) q)
          (Real.rpow_nonneg (norm_nonneg _) q)) hk₀)) _
      exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr (Finsupp.mem_support_iff.mp hk₀)) q)
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr (evalKernel_ne_zero q _ _)) q)
    rw [le_div_iff₀ hden_pos, ← ha_norm, norm_def, ← hTa]
    exact hbelow a
  · intro hR
    rcases isRieszSequence_iff.mp hR with ⟨hLB, hUB⟩
    obtain ⟨T, hT⟩ := (exists_representsPsiOp_iff_isUpperKernelBounded hz hinj).mpr hUB
    rcases isLowerKernelBounded_iff.mp hLB with ⟨_, C₁, hC₁, hC₁_le⟩
    refine ⟨T, hT, C₁, hC₁, fun a ↦ ?_⟩
    let u : ℕ → lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q) :=
      fun N ↦ ∑ k ∈ Finset.range N, a k • lp.single (ENNReal.ofReal q) k (1 : ℂ)
    have hu_lim : Tendsto u atTop (𝓝 a) := tendsto_sum_range_smul_single a
    have hTu_lim : Tendsto (fun N ↦ ‖T (u N)‖) atTop (𝓝 ‖T a‖) :=
      ((T.continuous.tendsto a).comp hu_lim).norm
    have hCu_lim : Tendsto (fun N ↦ C₁ * ‖u N‖) atTop (𝓝 (C₁ * ‖a‖)) :=
      hu_lim.norm.const_mul C₁
    refine le_of_tendsto_of_tendsto hCu_lim hTu_lim (Eventually.of_forall fun N ↦ ?_)
    have hTu_eq : T (u N) = ∑ k ∈ Finset.range N, a k • (normEvalKernel q (z k) (hz k)).toLp := by
      dsimp [u]; rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by
        rw [map_smul, representsPsiOp_single_eq_toLp hz hT k]
    have hu_norm : ‖u N‖ = (∑ k ∈ Finset.range N, ‖a k‖ ^ q) ^ (1 / q) := by
      have hu_apply (k : ℕ) : u N k = if k < N then a k else 0 := by
        dsimp [u]; rw [lp_sum_apply]
        by_cases hk : k < N
        · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Pi.single_eq_of_ne (Ne.symm hjk)])
            (fun hnot ↦ absurd (Finset.mem_range.mpr hk) hnot)]; simp [hk]
        · rw [Finset.sum_eq_zero fun j hj ↦ by
            simp [Pi.single_eq_of_ne (show k ≠ j from fun h ↦ hk (h ▸ Finset.mem_range.mp hj))]]
          simp [hk]
      have hpow : ‖u N‖ ^ q = ∑ k ∈ Finset.range N, ‖a k‖ ^ q := by
        rw [(seqLp_summable_and_norm_rpow (u N)).2, tsum_eq_sum (s := Finset.range N) fun k hk ↦ by
          rw [hu_apply, ite_eq_right_iff.mpr (fun h ↦ absurd (Finset.mem_range.mpr h) hk),
            norm_zero, Real.zero_rpow hq0.ne']]
        refine Finset.sum_congr rfl fun k hk ↦ by
          rw [hu_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mp hk) h)]
      rw [← hpow, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq0.ne', Real.rpow_one]
    dsimp only; rw [hTu_eq, hu_norm]
    exact norm_sum_normEvalKernel_ge_of_isLowerKernelBounded hC₁ hC₁_le (Finset.range N)
      (fun k ↦ a k)

/-- The weighted evaluation operator $\Psi^T : \ell^p_A \to \ell^p$, constructed via the Closed
Graph Theorem whenever $\Psi^T(\ell^p_A) \subseteq \ell^p$. -/
noncomputable def psiTransposeCLM {p q : ℝ} [Fact (1 ≤ p)] (_hpq : p.HolderConjugate q)
    {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1)
    (hmem : ∀ f : LpAnalytic p,
      Memℓp (fun k : ℕ ↦ f (z k) * (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ)) (ENNReal.ofReal p)) :
    LpAnalytic p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p) := by
  let wt : ℕ → ℂ := fun k ↦ (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ)
  let Tlin : LpAnalytic p →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p) :=
    { toFun := fun f ↦ ⟨fun k ↦ f (z k) * wt k, hmem f⟩
      map_add' := fun f₁ f₂ ↦ by ext k; exact add_mul (f₁ (z k)) (f₂ (z k)) (wt k)
      map_smul' := fun c f ↦ by ext k; exact mul_assoc c (f (z k)) (wt k) }
  exact ContinuousLinearMap.ofSeqClosedGraph (g := Tlin) fun u f y hu hTu ↦ by
    ext k
    have h1 : Tendsto (fun n ↦ Tlin (u n) k) atTop (𝓝 (y k)) :=
      ((lp.lipschitzWith_one_eval (ENNReal.ofReal p) k).continuous.tendsto y).comp hTu
    have h2 : Tendsto (fun n ↦ Tlin (u n) k) atTop (𝓝 (f (z k) * wt k)) := by
      change Tendsto (fun n ↦ u n (z k) * wt k) atTop (𝓝 (f (z k) * wt k))
      simpa only [Function.comp_def, evalCLM_apply] using
        (((evalCLM p (z k) (hz k)).continuous.tendsto f).comp hu).mul_const (wt k)
    exact tendsto_nhds_unique h1 h2

@[simp, grind =] theorem psiTransposeCLM_apply {p q : ℝ} [Fact (1 ≤ p)]
    (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1)
    (hmem : ∀ f : LpAnalytic p,
      Memℓp (fun k : ℕ ↦ f (z k) * (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ)) (ENNReal.ofReal p))
    (f : LpAnalytic p) (k : ℕ) :
    psiTransposeCLM hpq hz hmem f k =
      f (z k) * (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ) := by rfl

/-- The kernel of $\Psi^T : \ell^p_A \to \ell^p$ is precisely the vanishing subspace
$\mathscr{K} = \{f \in \ell^p_A : \forall k,\, f(z_k) = 0\}$. -/
theorem ker_psiTransposeCLM {p q : ℝ} [Fact (1 ≤ p)] (hpq : p.HolderConjugate q) {z : ℕ → ℂ}
    (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1)
    (hmem : ∀ f : LpAnalytic p,
      Memℓp (fun k : ℕ ↦ f (z k) * (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ)) (ENNReal.ofReal p)) :
    LinearMap.ker (psiTransposeCLM hpq hz hmem).toLinearMap = vanishingInfSubspace p z := by
  ext f
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, mem_vanishingInfSubspace_iff]
  constructor
  · intro hf k
    have hfk : psiTransposeCLM hpq hz hmem f k = 0 := congrArg (fun a ↦ a k) hf
    rw [psiTransposeCLM_apply] at hfk
    exact (mul_eq_zero.mp hfk).resolve_right
      (Complex.ofReal_ne_zero.mpr (weight_pos_of_mem_ball hpq.symm.pos (hz k)).ne')
  · intro hf
    ext k
    rw [psiTransposeCLM_apply, hf k, zero_mul, lp.coeFn_zero, Pi.zero_apply]

/-- Induced bounded linear operator $\overline{\Psi^T} : \ell^p_A / \mathscr{K} \to \ell^p$. -/
noncomputable def psiTransposeQuotientCLM {p q : ℝ} [Fact (1 ≤ p)] (hpq : p.HolderConjugate q)
    {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1)
    (hmem : ∀ f : LpAnalytic p,
      Memℓp (fun k : ℕ ↦ f (z k) * (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ)) (ENNReal.ofReal p)) :
    (LpAnalytic p ⧸ vanishingInfSubspace p z) →L[ℂ]
      lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p) :=
  let _ : IsClosed (vanishingInfSubspace p z : Set (LpAnalytic p)) :=
    isClosed_vanishingInfSubspace hz
  LinearMap.mkContinuous
    ((vanishingInfSubspace p z).liftQ (psiTransposeCLM hpq hz hmem).toLinearMap
      (le_of_eq (ker_psiTransposeCLM hpq hz hmem).symm))
    ‖psiTransposeCLM hpq hz hmem‖ fun x ↦ by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let M := ‖psiTransposeCLM hpq hz hmem‖
      obtain ⟨f, rfl, hf_norm⟩ := Submodule.Quotient.norm_mk_lt x
        (div_pos hε (by positivity : 0 < M + 1))
      calc ‖psiTransposeCLM hpq hz hmem f‖ ≤ M * ‖f‖ := (psiTransposeCLM hpq hz hmem).le_opNorm f
        _ ≤ M * (‖(Submodule.Quotient.mk f : LpAnalytic p ⧸ vanishingInfSubspace p z)‖ +
              ε / (M + 1)) := mul_le_mul_of_nonneg_left hf_norm.le (norm_nonneg _)
        _ ≤ M * ‖(Submodule.Quotient.mk f : LpAnalytic p ⧸ vanishingInfSubspace p z)‖ + ε := by
            have : M * (ε / (M + 1)) ≤ ε := by
              rw [mul_div_assoc', div_le_iff₀ (by positivity)]
              nlinarith [norm_nonneg (psiTransposeCLM hpq hz hmem)]
            linarith

@[simp, grind =] theorem psiTransposeQuotientCLM_mk {p q : ℝ} [Fact (1 ≤ p)]
    (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1)
    (hmem : ∀ f : LpAnalytic p,
      Memℓp (fun k : ℕ ↦ f (z k) * (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ)) (ENNReal.ofReal p))
    (f : LpAnalytic p) :
    psiTransposeQuotientCLM hpq hz hmem (Submodule.Quotient.mk f) =
      psiTransposeCLM hpq hz hmem f := by rfl

/-- The quotient operator $\overline{\Psi^T} : \ell^p_A / \mathscr{K} \to \ell^p$ is injective. -/
theorem psiTransposeQuotientCLM_injective {p q : ℝ} [Fact (1 ≤ p)] (hpq : p.HolderConjugate q)
    {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1)
    (hmem : ∀ f : LpAnalytic p,
      Memℓp (fun k : ℕ ↦ f (z k) * (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ)) (ENNReal.ofReal p)) :
    Function.Injective (psiTransposeQuotientCLM hpq hz hmem) := by
  intro x y hxy
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (vanishingInfSubspace p z) x
  obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective (vanishingInfSubspace p z) y
  rw [psiTransposeQuotientCLM_mk, psiTransposeQuotientCLM_mk] at hxy
  rw [Submodule.Quotient.eq]
  have hker : f - g ∈ LinearMap.ker (psiTransposeCLM hpq hz hmem).toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hxy, sub_self]
  rwa [ker_psiTransposeCLM hpq hz hmem] at hker

end VanishingSubspaceAndOperators

/-! ### Repaired Theorem 5.1, Quotient Interpolation Series, and $p = 2$ Full-Space $\Phi^T$ -/

section RepairedTheorem51

/-- Lower kernel boundedness `(LB)` implies existence of every canonical extremal interpolant $f_j$.
-/
theorem hasExtremalInterp_of_isLowerKernelBounded {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {z : ℕ → ℂ} {hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1}
    (hLB : IsLowerKernelBounded q z hz) (j : ℕ) : HasExtremalInterp p q z j := by
  rw [hasExtremalInterp_iff_infDist_normEvalKernel_pos hpq hz j]
  obtain ⟨δ, hδ, hsep⟩ := uniform_infDist_pos_of_isLowerKernelBounded hLB
  exact hδ.trans_le ((Metric.le_infDist ⟨0, Submodule.zero_mem _⟩).mpr fun m hm ↦ by
    rw [dist_eq_norm]; exact hsep j m hm)

/-- **Repaired Theorem 5.1** (`Cheng_Felder_Interpolation.tex`, lines 811--828): under Hölder
conjugacy $1/p + 1/q = 1$, distinctness of $z : \mathbb{N} \to B(0, 1)$, and minimality of the
normalized evaluation kernels, the following three conditions are equivalent:
- `(i')` $z$ is a universal interpolation sequence for $\ell^p_A$ **and**
  $\Psi^T(\ell^p_A) \subseteq \ell^p$ (equivalently, $\{\hat\Lambda_{z_k}\}$ is a Riesz system),
- `(ii)` $\Psi$ represents a bounded linear operator $\ell^q \to \ell^q$ that is bounded below,
- `(iii')` $\Psi^T(\ell^p_A) \subseteq \ell^p$ and $\overline{\Psi^T}$ has a bounded linear
  inverse $Q : \ell^p \simeq_L \ell^p_A / \mathscr{K}$ mapping each canonical basis vector $e_j$
  to the coset $[f_j]$ of the $j$-th canonical extremal interpolant. -/
theorem matrixAnalysis_tfae {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate q)
    {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1) (hinj : Function.Injective z)
    (hmin : ∀ j : ℕ, 0 < Metric.infDist (normEvalKernel q (z j) (hz j))
      (Submodule.span ℂ
        {g : LpAnalytic q | ∃ k : ℕ, k ≠ j ∧ g = normEvalKernel q (z k) (hz k)} :
        Set (LpAnalytic q))) :
    List.TFAE
      [ IsUniversalInterpSeq p q z ∧
          ∀ f : LpAnalytic p,
            Memℓp (fun k : ℕ ↦ f (z k) * (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ))
              (ENNReal.ofReal p),
        ∃ T : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q) →L[ℂ] lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q),
          RepresentsPsiOp q z T ∧ ∃ c : ℝ, 0 < c ∧ ∀ a, c * ‖a‖ ≤ ‖T a‖,
        ∃ (hmem : ∀ f : LpAnalytic p,
            Memℓp (fun k : ℕ ↦ f (z k) * (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ))
              (ENNReal.ofReal p))
          (Q : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p) ≃L[ℂ]
            (LpAnalytic p ⧸ vanishingInfSubspace p z)),
          (∀ W, psiTransposeQuotientCLM hpq hz hmem (Q W) = W) ∧
          (∀ j : ℕ, Q (lp.single (ENNReal.ofReal p) j 1) =
            Submodule.Quotient.mk (extremalInterp p q hpq z hz j
              ((hasExtremalInterp_iff_infDist_normEvalKernel_pos hpq hz j).mpr (hmin j)))) ] := by
  have hex : ∀ j : ℕ, HasExtremalInterp p q z j := fun j ↦
    (hasExtremalInterp_iff_infDist_normEvalKernel_pos hpq hz j).mpr (hmin j)
  tfae_have 1 ↔ 2 := by
    rw [← isRieszSequence_iff_isUniversalInterpSeq_and_memℓp hpq hz,
      exists_representsPsiOp_boundedBelow_iff_isRieszSequence hz hinj]
  tfae_have 1 → 3 := by
    rintro ⟨hU, hmem⟩
    have _ : IsClosed (vanishingInfSubspace p z : Set (LpAnalytic p)) :=
      isClosed_vanishingInfSubspace hz
    let ΨTq := psiTransposeQuotientCLM hpq hz hmem
    have hker : LinearMap.ker ΨTq.toLinearMap = ⊥ :=
      LinearMap.ker_eq_bot.mpr (psiTransposeQuotientCLM_injective hpq hz hmem)
    have hrange : LinearMap.range ΨTq.toLinearMap = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro W
      obtain ⟨f, hf⟩ := (isUniversalInterpSeq_iff.mp hU).2.2 W
      refine ⟨Submodule.Quotient.mk f, ?_⟩
      ext k
      exact hf k
    let e := ContinuousLinearEquiv.ofBijective ΨTq hker hrange
    refine ⟨hmem, e.symm, fun W ↦ ContinuousLinearEquiv.ofBijective_apply_symm_apply ΨTq hker
      hrange W, fun j ↦ ?_⟩
    apply psiTransposeQuotientCLM_injective hpq hz hmem
    rw [ContinuousLinearEquiv.ofBijective_apply_symm_apply ΨTq hker hrange,
      psiTransposeQuotientCLM_mk]
    ext k
    rw [psiTransposeCLM_apply, lp.single_apply]
    by_cases hkj : k = j
    · subst hkj; simp only [Pi.single_eq_same]
      rw [mul_comm]
      exact (extremalInterp_apply_self hpq hz (hex k)).symm
    · rw [Pi.single_eq_of_ne hkj, extremalInterp_apply_of_ne hpq hz (hex j) hkj, zero_mul]
  tfae_have 3 → 1 := by
    rintro ⟨hmem, Q, hinv, -⟩
    refine ⟨isUniversalInterpSeq_iff.mpr ⟨hz, hinj, fun W ↦ ?_⟩, hmem⟩
    obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective (vanishingInfSubspace p z) (Q W)
    refine ⟨f, fun k ↦ ?_⟩
    have heq := congrArg (fun a : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p) ↦ a k) (hinv W)
    rwa [← hf, psiTransposeQuotientCLM_mk, psiTransposeCLM_apply] at heq
  tfae_finish

/-- **Quotient interpolation series via $\Phi^T$**: under `(iii')` of repaired Theorem 5.1, for
every $W \in \ell^p$, the finite partial sums $\sum_{j=0}^{N-1} W_j [f_j]$ converge in norm in
$\ell^p_A / \mathscr{K}$ to $Q W$, and every representative $f \in \ell^p_A$ of the coset $Q W$
interpolates $(1 - |z_k|^q)^{1/q} f(z_k) = W_k$ for all $k \in \mathbb{N}$. -/
theorem tendsto_sum_quotient_extremalInterp {p q : ℝ} [Fact (1 ≤ p)]
    (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1)
    (hex : ∀ j : ℕ, HasExtremalInterp p q z j)
    (hmem : ∀ f : LpAnalytic p,
      Memℓp (fun k : ℕ ↦ f (z k) * (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ)) (ENNReal.ofReal p))
    (Q : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p) ≃L[ℂ]
      (LpAnalytic p ⧸ vanishingInfSubspace p z))
    (hinv : ∀ W, psiTransposeQuotientCLM hpq hz hmem (Q W) = W)
    (hsingle : ∀ j : ℕ, Q (lp.single (ENNReal.ofReal p) j 1) =
      Submodule.Quotient.mk (extremalInterp p q hpq z hz j (hex j)))
    (W : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p)) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, W j •
      (Submodule.Quotient.mk (extremalInterp p q hpq z hz j (hex j)) :
        LpAnalytic p ⧸ vanishingInfSubspace p z)) atTop (𝓝 (Q W)) ∧
    ∀ f : LpAnalytic p,
      (Submodule.Quotient.mk f : LpAnalytic p ⧸ vanishingInfSubspace p z) = Q W →
      ∀ k : ℕ, (((1 - ‖z k‖ ^ q) ^ (1 / q) : ℝ) : ℂ) * f (z k) = W k := by
  constructor
  · have hlim := (Q.continuous.tendsto W).comp (tendsto_sum_range_smul_single W)
    refine hlim.congr fun N ↦ ?_
    dsimp only [Function.comp_def]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hsingle j]
  · intro f hf k
    have heq := congrArg (fun a : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal p) ↦ a k) (hinv W)
    rw [← hf, psiTransposeQuotientCLM_mk, psiTransposeCLM_apply, mul_comm] at heq
    exact heq

/-- **Left-inverse action of $\Phi$ on $\mathrm{ran}\,\Psi$**: whenever $T : \ell^q \to \ell^q$
represents $\Psi$, $\langle f_j, \Psi a \rangle = a_j$ for every $a \in \ell^q$ and
$j \in \mathbb{N}$. -/
theorem pairing_extremalInterp_psiOp {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1)
    (hex : ∀ j : ℕ, HasExtremalInterp p q z j)
    {T : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q) →L[ℂ] lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q)}
    (hT : RepresentsPsiOp q z T) (a : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q)) (j : ℕ) :
    pairing (extremalInterp p q hpq z hz j (hex j)) (LpAnalytic.ofLp hpq.symm.pos (T a)) = a j := by
  let fj := extremalInterp p q hpq z hz j (hex j)
  let L : LpAnalytic q →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun g ↦ pairing fj g
      map_add' := fun g₁ g₂ ↦ pairing_add_right hpq fj g₁ g₂
      map_smul' := fun c g ↦ pairing_smul_right c fj g }
    ‖fj‖ fun g ↦ norm_pairing_le hpq fj g
  let u : ℕ → lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q) :=
    fun N ↦ ∑ k ∈ Finset.range N, a k • lp.single (ENNReal.ofReal q) k 1
  have hlim1 : Tendsto (fun N ↦ L ((coeffEquiv q).symm (T (u N)))) atTop
      (𝓝 (L ((coeffEquiv q).symm (T a)))) :=
    ((L.continuous.comp ((coeffEquiv q).symm.continuous.comp T.continuous)).tendsto a).comp
      (tendsto_sum_range_smul_single a)
  have hlim2 : Tendsto (fun N ↦ L ((coeffEquiv q).symm (T (u N)))) atTop (𝓝 (a j)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop j] with N hNj
    have hTu : (coeffEquiv q).symm (T (u N)) =
        ∑ k ∈ Finset.range N, a k • normEvalKernel q (z k) (hz k) := by
      dsimp [u]; rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by
        rw [map_smul, map_smul, representsPsiOp_single_eq_toLp hz hT k, coeffEquiv_symm_apply,
          ofLp_toLp]
    have hsum_L : ∑ k ∈ Finset.range N, L (a k • normEvalKernel q (z k) (hz k)) =
        ∑ k ∈ Finset.range N, a k * pairing fj (normEvalKernel q (z k) (hz k)) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [map_smul]; rfl
    rw [hTu, map_sum, hsum_L]
    symm
    rw [Finset.sum_eq_single j]
    · rw [pairing_normEvalKernel, extremalInterp_apply_self hpq hz (hex j), mul_one]
    · intro k _ hkj
      rw [pairing_normEvalKernel, extremalInterp_apply_of_ne hpq hz (hex j) hkj, mul_zero, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr hNj) hnot
  have hres := tendsto_nhds_unique hlim1 hlim2
  simpa [L, fj, coeffEquiv_symm_apply] using hres

private noncomputable def coeffEquivTwo :
    LpAnalytic 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  let h2 : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
  (coeffEquiv 2).trans
    { toFun := fun a ↦ ⟨a.1, show Memℓp (a.1 : ℕ → ℂ) 2 from h2 ▸ lp.memℓp a⟩
      invFun := fun a ↦ ⟨a.1, show Memℓp (a.1 : ℕ → ℂ) (ENNReal.ofReal 2) from h2.symm ▸ lp.memℓp a⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun a ↦ by
        let b : lp (fun _ : ℕ ↦ ℂ) 2 :=
          ⟨a.1, show Memℓp (a.1 : ℕ → ℂ) 2 from h2 ▸ lp.memℓp a⟩
        have h1 : ‖a‖ ^ (2 : ℝ) = ∑' n : ℕ, ‖a n‖ ^ (2 : ℝ) :=
          (seqLp_summable_and_norm_rpow a).2
        have h2' : ‖b‖ ^ (2 : ℝ) = ∑' n : ℕ, ‖a n‖ ^ (2 : ℝ) := by
          simpa [b] using lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) b
        exact (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) (by norm_num : (2 : ℝ) ≠ 0)).mp
          (h2'.trans h1.symm) }

/-- **Full-space Hilbert operator $\Phi^T : \ell^2 \to \ell^2_A$ for $p = 2$**: when $p = q = 2$
and $\{\hat\Lambda_{z_k}\}$ is a Riesz system, orthogonal projection onto $\mathscr{K}^\perp$ lifts
the quotient isomorphism $Q : \ell^2 \simeq_L \ell^2_A / \mathscr{K}$ to a bounded linear operator
$\Phi^T : \ell^2 \to \ell^2_A$ sending every $W \in \ell^2$ to the norm-convergent series
$\sum_{j=0}^\infty W_j f_j$, solving the weighted interpolation problem, and admitting the
unconditional coefficient formula $(\Phi^T W)_n = \sum_{j=0}^\infty \phi_{j, n} W_j$. -/
theorem exists_phiTransposeCLM_of_p_eq_two {z : ℕ → ℂ} (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1)
    (hR : IsRieszSequence 2 z hz) :
    ∃ ΦT : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal 2) →L[ℂ] LpAnalytic 2,
      ∀ W : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal 2),
        Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, W j •
          extremalInterp 2 2 Real.HolderConjugate.two_two z hz j
            (hasExtremalInterp_of_isLowerKernelBounded Real.HolderConjugate.two_two
              (isRieszSequence_iff.mp hR).1 j))
          atTop (𝓝 (ΦT W)) ∧
        (∀ k : ℕ, (((1 - ‖z k‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) : ℝ) : ℂ) * ΦT W (z k) = W k) ∧
        (∀ n : ℕ, (ΦT W).coeff n =
          ∑' j : ℕ, phiMatrixEntry 2 2 Real.HolderConjugate.two_two z hz
            (hasExtremalInterp_of_isLowerKernelBounded Real.HolderConjugate.two_two
              (isRieszSequence_iff.mp hR).1) j n * W j) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have hLB : IsLowerKernelBounded 2 z hz := (isRieszSequence_iff.mp hR).1
  have hinj : Function.Injective z := (isLowerKernelBounded_iff.mp hLB).1
  have hmin : ∀ j : ℕ, 0 < Metric.infDist (normEvalKernel 2 (z j) (hz j))
      (Submodule.span ℂ
        {g : LpAnalytic 2 | ∃ k : ℕ, k ≠ j ∧ g = normEvalKernel 2 (z k) (hz k)} :
        Set (LpAnalytic 2)) := fun j ↦
    (hasExtremalInterp_iff_infDist_normEvalKernel_pos hpq hz j).mp
      (hasExtremalInterp_of_isLowerKernelBounded hpq hLB j)
  have htfae := matrixAnalysis_tfae hpq hz hinj hmin
  have h1 : IsUniversalInterpSeq 2 2 z ∧
      ∀ f : LpAnalytic 2,
        Memℓp (fun k : ℕ ↦ f (z k) * (((1 - ‖z k‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) : ℝ) : ℂ))
          (ENNReal.ofReal 2) :=
    (isRieszSequence_iff_isUniversalInterpSeq_and_memℓp hpq hz).mp hR
  have h3 := (htfae.out 1 3).mp h1
  obtain ⟨hmem, Q, hinv, hsingle⟩ := h3
  let e : LpAnalytic 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := coeffEquivTwo
  let K : Submodule ℂ (LpAnalytic 2) := vanishingInfSubspace 2 z
  have hK_closed : IsClosed (K : Set (LpAnalytic 2)) := isClosed_vanishingInfSubspace hz
  let K₀ : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := K.map e.toLinearEquiv.toLinearMap
  have hK₀_closed : IsClosed (K₀ : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := by
    have heq : (K₀ : Set (lp (fun _ : ℕ ↦ ℂ) 2)) = e.symm ⁻¹' (K : Set (LpAnalytic 2)) := by
      ext v
      simp only [SetLike.mem_coe, K₀, Submodule.mem_map, Set.mem_preimage]
      exact ⟨fun ⟨f, hf, hfe⟩ ↦ by rw [← hfe]; simpa using hf,
        fun hv ↦ ⟨e.symm v, hv, by simp⟩⟩
    rw [heq]
    exact hK_closed.preimage e.symm.continuous
  have _ : CompleteSpace K₀ := hK₀_closed.completeSpace_coe
  have _ : K₀.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K₀
  have _ : K₀ᗮ.HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace K₀ᗮ
  let P_A : LpAnalytic 2 →L[ℂ] LpAnalytic 2 :=
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (K₀ᗮ.starProjection.comp e.toContinuousLinearEquiv.toContinuousLinearMap)
  have hPA_norm (f : LpAnalytic 2) : ‖P_A f‖ ≤ ‖f‖ := by
    dsimp [P_A]
    rw [e.symm.norm_map]
    exact (K₀ᗮ.starProjection.le_opNorm (e f)).trans
      ((mul_le_mul_of_nonneg_right (Submodule.starProjection_norm_le (K := K₀ᗮ))
        (norm_nonneg _)).trans_eq (by rw [one_mul, e.norm_map]))
  have hPA_ker (f : LpAnalytic 2) (hf : f ∈ K) : P_A f = 0 := by
    have hef : e f ∈ K₀ := Submodule.mem_map_of_mem hf
    dsimp [P_A]
    change e.symm (K₀ᗮ.starProjection (e f)) = 0
    rw [Submodule.starProjection_orthogonal_apply_eq_zero hef, map_zero]
  have hPA_sub_mem (f : LpAnalytic 2) : f - P_A f ∈ K := by
    have hmem0 : e (f - P_A f) ∈ K₀ := by
      rw [map_sub]
      change e f - e (e.symm (K₀ᗮ.starProjection (e f))) ∈ K₀
      rw [e.apply_symm_apply, Submodule.starProjection_orthogonal_val, sub_sub_cancel]
      exact Submodule.starProjection_apply_mem K₀ (e f)
    obtain ⟨g, hgK, hge⟩ := Submodule.mem_map.mp hmem0
    rwa [← e.injective hge]
  have hPA_le_ker : K ≤ LinearMap.ker P_A.toLinearMap := fun f hf ↦ by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]; exact hPA_ker f hf
  let P_Q : (LpAnalytic 2 ⧸ K) →L[ℂ] LpAnalytic 2 :=
    LinearMap.mkContinuous (K.liftQ P_A.toLinearMap hPA_le_ker) 1 fun x ↦ by
      rw [one_mul]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨f, rfl, hf_norm⟩ := Submodule.Quotient.norm_mk_lt x hε
      exact (hPA_norm f).trans hf_norm.le
  let ΦT : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal 2) →L[ℂ] LpAnalytic 2 :=
    P_Q.comp Q.toContinuousLinearMap
  have hΦT_single (j : ℕ) :
      ΦT (lp.single (ENNReal.ofReal 2) j 1) =
        extremalInterp 2 2 hpq z hz j (hasExtremalInterp_of_isLowerKernelBounded hpq hLB j) := by
    let fj := extremalInterp 2 2 hpq z hz j (hasExtremalInterp_of_isLowerKernelBounded hpq hLB j)
    have h1 : ΦT (lp.single (ENNReal.ofReal 2) j 1) = P_A fj := by
      dsimp [ΦT]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hsingle j]
      rfl
    rw [h1]
    have hsame (k : ℕ) : P_A fj (z k) = fj (z k) := by
      have hsub := mem_vanishingInfSubspace_iff.mp (hPA_sub_mem fj) k
      rw [sub_apply, sub_eq_zero] at hsub
      exact hsub.symm
    have hPA_int : IsInfiniteInterpolantAt 2 2 z j (P_A fj) :=
      isInfiniteInterpolantAt_iff.mpr ⟨by rw [hsame j]; exact extremalInterp_apply_self hpq hz _,
        fun k hkj ↦ by rw [hsame k]; exact extremalInterp_apply_of_ne hpq hz _ hkj⟩
    exact extremalInterp_unique hpq hz _ hPA_int fun h hh ↦
      (hPA_norm fj).trans (extremalInterp_minNorm hpq hz _ hh)
  refine ⟨ΦT, fun W ↦ ⟨?_, ?_, ?_⟩⟩
  · have hlim := (ΦT.continuous.tendsto W).comp (tendsto_sum_range_smul_single W)
    refine hlim.congr fun N ↦ ?_
    dsimp only [Function.comp_def]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hΦT_single j]
  · intro k
    obtain ⟨g, hg⟩ := Submodule.Quotient.mk_surjective K (Q W)
    have hΦg : ΦT W = P_A g := by
      dsimp [ΦT]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ← hg]
      rfl
    have hsame : ΦT W (z k) = g (z k) := by
      rw [hΦg]
      have hsub := mem_vanishingInfSubspace_iff.mp (hPA_sub_mem g) k
      rw [sub_apply, sub_eq_zero] at hsub
      exact hsub.symm
    rw [hsame]
    exact (tendsto_sum_quotient_extremalInterp hpq hz
      (hasExtremalInterp_of_isLowerKernelBounded hpq hLB) hmem Q hinv hsingle W).2 g hg k
  · intro n
    let coeffCLM : LpAnalytic 2 →L[ℂ] ℂ := LinearMap.mkContinuous
      { toFun := fun f ↦ f.coeff n
        map_add' := fun f g ↦ coeff_add f g n
        map_smul' := fun c f ↦ coeff_smul c f n }
      1 fun f ↦ by simpa using norm_coeff_le_norm f n
    let Ln : StrongDual ℂ (LpAnalytic 2) :=
      (coeffCLM.comp ΦT).comp (coeffEquiv 2).toContinuousLinearEquiv.toContinuousLinearMap
    let vn : LpAnalytic 2 := (dualEquiv hpq).symm Ln
    have hvn_coeff (j : ℕ) :
        vn.coeff j = phiMatrixEntry 2 2 hpq z hz
          (hasExtremalInterp_of_isLowerKernelBounded hpq hLB) j n := by
      rw [dualEquiv_symm_coeff]
      dsimp [Ln, coeffCLM]
      have hmon : coeffEquiv 2 (monomial 2 j 1) = lp.single (ENNReal.ofReal 2) j 1 := by
        ext m
        rw [coeffEquiv_apply, toLp_apply, monomial_coeff, lp.single_apply]
        by_cases hmj : m = j
        · subst hmj; simp
        · rw [ite_eq_right_iff.mpr (absurd · hmj), Pi.single_eq_of_ne hmj]
      change (ΦT (coeffEquiv 2 (monomial 2 j 1))).coeff n = _
      rw [hmon, hΦT_single j, phiMatrixEntry_def]
    have hLnW : Ln ((coeffEquiv 2).symm W) = (ΦT W).coeff n := by
      dsimp [Ln, coeffCLM]
      rw [(coeffEquiv 2).apply_symm_apply W]
    have hpair : Ln ((coeffEquiv 2).symm W) = pairing ((coeffEquiv 2).symm W) vn := by
      have h := congrArg (fun φ : StrongDual ℂ (LpAnalytic 2) ↦ φ ((coeffEquiv 2).symm W))
        ((dualEquiv hpq).apply_symm_apply Ln)
      rw [dualEquiv_apply] at h
      exact h.symm
    rw [← hLnW, hpair, pairing_def]
    refine tsum_congr fun j ↦ ?_
    rw [coeff_coeffEquiv_symm, hvn_coeff j, mul_comm]

end RepairedTheorem51

/-! ### Explicit Counterexample to Printed Theorem 5.1 for $1 < p < 2$ -/

section CounterexampleToPrintedTheorem51

/-- **Refutation of printed Theorem 5.1 (`arXiv:2210.05823v1`, lines 811--828) for $1 < p < 2$**:
for every Hölder conjugate pair $(p, q)$ with $1 < p < 2$, there exists an injective sequence
$z : \mathbb{N} \to B(0, 1)$ satisfying both the standing minimality hypothesis of Theorem 5.1 and
printed condition `(i)` (universal interpolation for $\ell^p_A$), yet violating printed condition
`(ii)`: $\Psi$ does not even represent a bounded linear operator $\ell^q \to \ell^q$. -/
theorem exists_universalInterp_and_infDist_pos_not_representsPsiOp_of_lt_two {p q : ℝ}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate q) (hp2 : p < 2) :
    ∃ (z : ℕ → ℂ) (hz : ∀ k : ℕ, z k ∈ ball (0 : ℂ) 1),
      Function.Injective z ∧
      (∀ j : ℕ, 0 < Metric.infDist (normEvalKernel q (z j) (hz j))
        (Submodule.span ℂ
          {g : LpAnalytic q | ∃ k : ℕ, k ≠ j ∧ g = normEvalKernel q (z k) (hz k)} :
          Set (LpAnalytic q))) ∧
      IsUniversalInterpSeq p q z ∧
      ¬ ∃ T : lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q) →L[ℂ] lp (fun _ : ℕ ↦ ℂ) (ENNReal.ofReal q),
        RepresentsPsiOp q z T := by
  have hq2 : 2 < q := by
    have hinv_gt : (2 : ℝ)⁻¹ < p⁻¹ := inv_strictAnti₀ hpq.pos hp2
    have hq_inv : q⁻¹ < (2 : ℝ)⁻¹ := by linarith [hpq.inv_add_inv_eq_one]
    exact (inv_lt_inv₀ hpq.symm.pos zero_lt_two).mp hq_inv
  obtain ⟨z, hz, hLB, hnotUB, -⟩ :=
    exists_isLowerKernelBounded_not_isUpperKernelBounded_of_two_lt hq2
  have hinj : Function.Injective z := (isLowerKernelBounded_iff.mp hLB).1
  refine ⟨z, hz, hinj, fun j ↦ ?_, isUniversalInterpSeq_of_isLowerKernelBounded hpq hz hLB,
    fun hT ↦ hnotUB ((exists_representsPsiOp_iff_isUpperKernelBounded hz hinj).mp hT)⟩
  exact (hasExtremalInterp_iff_infDist_normEvalKernel_pos hpq hz j).mp
    (hasExtremalInterp_of_isLowerKernelBounded hpq hLB j)

end CounterexampleToPrintedTheorem51

end LpAnalytic

end Papers.arxiv_2210_05823

end
