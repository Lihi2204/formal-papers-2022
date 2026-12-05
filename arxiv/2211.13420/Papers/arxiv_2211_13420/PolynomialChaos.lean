module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoshu Zeng, Roger Ghanem, "Projection
   pursuit adaptation on polynomial chaos expansions", arXiv:2211.13420,
   https://arxiv.org/abs/2211.13420, DOI: https://doi.org/10.1016/j.cma.2022.115845. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Malliavin.IsonormalChaos.WienerChaos
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.RingTheory.MvPolynomial.Basic
public import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Pullback

import Mathlib.Data.Sym.Card
import TauCeti.Probability.Distributions.Gaussian.Hermite.Pi.Parseval
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Polynomial Chaos Expansions

Formalization of Section 2.1 ("Polynomial chaos expansions") and the Section 4.1 term-count
benchmarks of Xiaoshu Zeng and Roger Ghanem, *Projection pursuit adaptation on polynomial chaos
expansions* (`arXiv:2211.13420`, `PPA.tex`):

1. **Multi-index truncation and term counts**: finite degree-bounded multi-index set
   $\mathcal{J}_{d,p} = \{\bm{\alpha} \in \mathbb{N}_0^d : |\bm{\alpha}| \le p\}$, the
   combinatorial identity $|\mathcal{J}_{d,p}| = \binom{d+p}{p} = \frac{(d+p)!}{d!\,p!}$, and the
   concrete counts $\binom{10}{3} = 120$ and $\binom{7}{3} = 35$.
2. **Multivariate Hermite polynomials and normalized evaluation**: unnormalized multivariate
   probabilists' Hermite polynomials $h_{\bm{\alpha}} \in \mathbb{R}[X_1, \dots, X_d]$, algebraic
   spanning of $\{q : \deg(q) \le p\}$ by $\{h_{\bm{\alpha}} : \bm{\alpha} \in \mathcal{J}_{d,p}\}$,
   square-integrability of multivariate polynomials under the standard product Gaussian measure
   $\gamma^d$, and normalized Hermite functions
   $\psi_{\bm{\alpha}}(x) = \prod_{i=1}^d H_{\alpha_i}(x_i)/\sqrt{\alpha_i!}$ with $L^2(\gamma^d)$
   orthonormality.
3. **PCE coefficients, truncated PCE, best approximation, and mean-square convergence**:
   coefficients $Y_{\bm{\alpha}} = \langle Y, \psi_{\bm{\alpha}} \rangle$ on $L^2(\gamma^d)$ and on
   any probability space $(\Omega, P)$ carrying a standard Gaussian vector $\bm{\xi} \sim \gamma^d$,
   the order-$p$ subspace `pceSubmodule d p` and orthogonal projection `truncatedPCE p Y`,
   Parseval's identity, and $L^2$ convergence $\widehat{Y}_p \to Y$ as $p \to \infty$ both on
   $(\mathbb{R}^d, \gamma^d)$ and along the pullback $\bm{\xi}$.
4. **Sampling-based OLS PCE regression**: the empirical design matrix $\Psi$ evaluated at Monte
   Carlo samples $\{\bm{\xi}^{(i)}\}_{i=1}^N$, the residual sum-of-squares objective, normal
   equations, and closed-form OLS coefficient estimator.

## Main declarations

* `Papers.«arxiv-2211.13420».pceIndexSet`, `Papers.«arxiv-2211.13420».mem_pceIndexSet_iff`,
  `Papers.«arxiv-2211.13420».pceIndexSet_zero`, `Papers.«arxiv-2211.13420».pceIndexSet_mono`,
  `Papers.«arxiv-2211.13420».card_pceIndexSet`,
  `Papers.«arxiv-2211.13420».card_pceIndexSet_mul_factorial`,
  `Papers.«arxiv-2211.13420».card_pceIndexSet_seven_three`,
  `Papers.«arxiv-2211.13420».card_pceIndexSet_four_three`.
* `Papers.«arxiv-2211.13420».hermiteMvPoly`, `Papers.«arxiv-2211.13420».eval_hermiteMvPoly`,
  `Papers.«arxiv-2211.13420».totalDegree_hermiteMvPoly_le`,
  `Papers.«arxiv-2211.13420».span_hermiteMvPoly_eq_restrictTotalDegree`,
  `Papers.«arxiv-2211.13420».mem_span_hermiteMvPoly_iff_totalDegree_le`,
  `Papers.«arxiv-2211.13420».memLp_eval_mvPoly`,
  `Papers.«arxiv-2211.13420».memLp_eval_hermiteMvPoly`.
* `Papers.«arxiv-2211.13420».normHermiteFun`,
  `Papers.«arxiv-2211.13420».normHermiteFun_eq_eval_hermiteMvPoly_div`,
  `Papers.«arxiv-2211.13420».memLp_normHermiteFun`,
  `Papers.«arxiv-2211.13420».integral_normHermiteFun_mul`,
  `Papers.«arxiv-2211.13420».integral_eval_hermiteMvPoly_mul`.
* `Papers.«arxiv-2211.13420».pceCoeff`, `Papers.«arxiv-2211.13420».pceCoeff_eq_integral`,
  `Papers.«arxiv-2211.13420».pceCoeff_pullback_eq_integral`,
  `Papers.«arxiv-2211.13420».pceSubmodule`,
  `Papers.«arxiv-2211.13420».pceSubmodule_eq_iSup_wienerChaosSubmodule`,
  `Papers.«arxiv-2211.13420».eval_mvPoly_mem_pceSubmodule_of_totalDegree_le`,
  `Papers.«arxiv-2211.13420».truncatedPCE`, `Papers.«arxiv-2211.13420».truncatedPCE_eq_sum`,
  `Papers.«arxiv-2211.13420».truncatedPCE_mem_pceSubmodule`,
  `Papers.«arxiv-2211.13420».truncatedPCE_eq_starProjection`,
  `Papers.«arxiv-2211.13420».norm_sub_truncatedPCE_le`,
  `Papers.«arxiv-2211.13420».hasSum_pceCoeff_smul_basis`,
  `Papers.«arxiv-2211.13420».tsum_pceCoeff_sq`,
  `Papers.«arxiv-2211.13420».tendsto_truncatedPCE`,
  `Papers.«arxiv-2211.13420».truncatedPCEOn`,
  `Papers.«arxiv-2211.13420».tendsto_truncatedPCEOn`.
* `Papers.«arxiv-2211.13420».pceDesignMatrix`, `Papers.«arxiv-2211.13420».pceOlsObjective`,
  `Papers.«arxiv-2211.13420».pceOlsCoeffs`,
  `Papers.«arxiv-2211.13420».isMinOn_pceOlsObjective_iff_normalEq`,
  `Papers.«arxiv-2211.13420».isMinOn_pceOlsObjective_iff_eq_pceOlsCoeffs`.

## Source correspondence

From `PPA.tex`:

* Section 2.1, lines 200–211 and `\label{eq:PCE}`: `hermiteMvPoly`, `normHermiteFun`,
  `integral_normHermiteFun_mul`, `pceCoeff`, `hasSum_pceCoeff_smul_basis`, `tsum_pceCoeff_sq`.
* Section 2.1, lines 212–217 and `\label{eq:PCEp}`: `pceIndexSet`, `mem_pceIndexSet_iff`,
  `pceSubmodule`, `truncatedPCE`, `truncatedPCE_eq_sum`, `tendsto_truncatedPCE`,
  `truncatedPCEOn`, `tendsto_truncatedPCEOn`.
* Section 2.1, lines 218–221 (Eq. for $P$): `card_pceIndexSet`,
  `card_pceIndexSet_mul_factorial`.
* Section 2.1, lines 222–226 and `\label{eq:project}`: `pceCoeff_eq_integral`,
  `pceCoeff_pullback_eq_integral`, `truncatedPCE_eq_starProjection`, `norm_sub_truncatedPCE_le`.
* Section 2.1, lines 227–233 (OLS regression): `pceDesignMatrix`, `pceOlsObjective`,
  `pceOlsCoeffs`, `isMinOn_pceOlsObjective_iff_normalEq`,
  `isMinOn_pceOlsObjective_iff_eq_pceOlsCoeffs`.
* Section 4.1, line 664: `card_pceIndexSet_seven_three`, `card_pceIndexSet_four_three`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped Matrix Topology

namespace Papers.arxiv_2211_13420

local notation "γ[" ι "]" =>
  Measure.pi (fun _ : ι ↦ (ProbabilityTheory.gaussianReal 0 1 : Measure ℝ))

/-! ### 1. Multi-Index Truncation and PCE Term Count -/

section IndexSet

/-- Finite set $\mathcal{J}_{d,p} = \{\alpha : \mathrm{Fin}\,d \to \mathbb{N} \mid
|\alpha| \le p\}$ of $d$-dimensional multi-indices of total degree at most $p$. -/
def pceIndexSet (d p : ℕ) : Finset (Fin d → ℕ) :=
  (Finset.range (p + 1)).biUnion (ProbabilityTheory.multiIndexFiber (Fin d))

/-- Definitional expansion of `pceIndexSet`. -/
lemma pceIndexSet_def (d p : ℕ) :
    pceIndexSet d p = (Finset.range (p + 1)).biUnion (ProbabilityTheory.multiIndexFiber (Fin d)) :=
  rfl

/-- Membership criterion for `pceIndexSet d p`: total degree at most `p`. -/
@[simp, grind =]
theorem mem_pceIndexSet_iff {d p : ℕ} {α : Fin d → ℕ} :
    α ∈ pceIndexSet d p ↔ ProbabilityTheory.multiIndexDeg α ≤ p := by
  rw [pceIndexSet_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨n, hn, hα⟩
    rw [Finset.mem_range] at hn
    rw [ProbabilityTheory.mem_multiIndexFiber_iff] at hα
    rw [ProbabilityTheory.multiIndexDeg_apply, hα]
    omega
  · intro hdeg
    refine ⟨ProbabilityTheory.multiIndexDeg α, Finset.mem_range.mpr (Nat.lt_succ_of_le hdeg), ?_⟩
    rw [ProbabilityTheory.mem_multiIndexFiber_iff, ← ProbabilityTheory.multiIndexDeg_apply]

/-- The order-`0` multi-index set consists solely of the zero multi-index. -/
@[simp]
theorem pceIndexSet_zero (d : ℕ) : pceIndexSet d 0 = {0} := by
  rw [pceIndexSet_def, Finset.range_one, Finset.singleton_biUnion,
    ProbabilityTheory.multiIndexFiber_zero]

/-- Monotonicity of `pceIndexSet` in the maximum total degree `p`. -/
theorem pceIndexSet_mono {d p q : ℕ} (hpq : p ≤ q) :
    pceIndexSet d p ⊆ pceIndexSet d q := by
  intro α hα
  rw [mem_pceIndexSet_iff] at hα ⊢
  exact hα.trans hpq

private def pceIndexEquivNatSum (d p : ℕ) :
    pceIndexSet d p ≃ {P : Fin (d + 1) → ℕ // ∑ j, P j = p} where
  toFun α := ⟨Fin.snoc α.1 (p - ∑ i, α.1 i), by
    have hα : ∑ i, α.1 i ≤ p := by
      have hmem := mem_pceIndexSet_iff.mp α.2
      rwa [ProbabilityTheory.multiIndexDeg_apply] at hmem
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    omega⟩
  invFun P := ⟨fun i ↦ P.1 i.castSucc, by
    rw [mem_pceIndexSet_iff, ProbabilityTheory.multiIndexDeg_apply]
    have hsum := P.2
    rw [Fin.sum_univ_castSucc] at hsum
    omega⟩
  left_inv α := by
    ext i
    simp
  right_inv P := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ by simp) j
    have hsum := P.2
    rw [Fin.sum_univ_castSucc] at hsum
    simp only [Fin.snoc_last]
    omega

/-- Exact PCE term count $P = \binom{d + p}{p}$. -/
theorem card_pceIndexSet (d p : ℕ) : (pceIndexSet d p).card = (d + p).choose p := by
  classical
  let e : pceIndexSet d p ≃ Sym (Fin (d + 1)) p :=
    (pceIndexEquivNatSum d p).trans (Sym.equivNatSumOfFintype (Fin (d + 1)) p).symm
  rw [← Fintype.card_coe, Fintype.card_congr e, Sym.card_sym_eq_multichoose,
    Fintype.card_fin, Nat.multichoose_eq]
  congr 1
  omega

/-- Factorial identity $(|\mathcal{J}_{d,p}|) \cdot d! \cdot p! = (d + p)!$. -/
theorem card_pceIndexSet_mul_factorial (d p : ℕ) :
    (pceIndexSet d p).card * d.factorial * p.factorial = (d + p).factorial := by
  rw [card_pceIndexSet, mul_right_comm]
  simpa [Nat.add_sub_cancel_right] using
    Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left p d)

/-- Benchmark PCE term count for $d = 7$, $p = 3$: $\binom{10}{3} = 120$. -/
theorem card_pceIndexSet_seven_three : (pceIndexSet 7 3).card = 120 := by
  rw [card_pceIndexSet]
  decide

/-- Benchmark PCE term count for $d = 4$, $p = 3$: $\binom{7}{3} = 35$. -/
theorem card_pceIndexSet_four_three : (pceIndexSet 4 3).card = 35 := by
  rw [card_pceIndexSet]
  decide

end IndexSet

/-! ### 2. Multivariate Hermite Polynomials, Spanning, and Normalized Evaluation -/

section MultivariateHermite

/-- Unnormalized multivariate probabilists' Hermite polynomial
$h_{\alpha}(X) = \prod_{i=1}^d H_{\alpha_i}(X_i) \in \mathbb{R}[X_1, \dots, X_d]$. -/
def hermiteMvPoly {d : ℕ} (α : Fin d → ℕ) : MvPolynomial (Fin d) ℝ :=
  ∏ i, Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X i) (TauCeti.hermiteℝ (α i))

/-- Definitional expansion of `hermiteMvPoly`. -/
lemma hermiteMvPoly_def {d : ℕ} (α : Fin d → ℕ) :
    hermiteMvPoly α =
      ∏ i, Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X i) (TauCeti.hermiteℝ (α i)) := rfl

/-- Pointwise evaluation of `hermiteMvPoly α` at `x : Fin d → ℝ` equals the product of univariate
probabilists' Hermite evaluations $\prod_i H_{\alpha_i}(x_i)$. -/
@[simp, grind =]
theorem eval_hermiteMvPoly {d : ℕ} (α : Fin d → ℕ) (x : Fin d → ℝ) :
    MvPolynomial.eval x (hermiteMvPoly α) =
      ∏ i : Fin d, Polynomial.aeval (x i) (Polynomial.hermite (α i)) := by
  rw [hermiteMvPoly_def, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Polynomial.hom_eval₂]
  have hev : (MvPolynomial.eval x : MvPolynomial (Fin d) ℝ →+* ℝ).comp MvPolynomial.C =
      RingHom.id ℝ := by
    ext r
    simp
  rw [hev, MvPolynomial.eval_X, Polynomial.eval₂_id, TauCeti.eval_hermiteℝ]

/-- At the zero multi-index, `hermiteMvPoly 0 = 1`. -/
@[simp]
theorem hermiteMvPoly_zero (d : ℕ) : hermiteMvPoly (0 : Fin d → ℕ) = 1 := by
  have h0 : TauCeti.hermiteℝ 0 = 1 := by
    have hdeg : (TauCeti.hermiteℝ 0).degree ≤ 0 := (TauCeti.degree_hermiteℝ 0).le
    have hC := Polynomial.eq_C_of_degree_le_zero hdeg
    have hev : (TauCeti.hermiteℝ 0).eval 0 = 1 := by
      rw [TauCeti.eval_hermiteℝ, Polynomial.hermite_zero]
      simp
    rw [hC, Polynomial.eval_C] at hev
    rw [hC, hev, map_one]
  rw [hermiteMvPoly_def]
  simp [h0]

private lemma totalDegree_eval₂_C_X_le {d : ℕ} (i : Fin d) (q : Polynomial ℝ) :
    (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X i) q).totalDegree ≤ q.natDegree := by
  rw [Polynomial.eval₂_eq_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun n hn ↦ ?_
  calc
    (MvPolynomial.C (q.coeff n) * MvPolynomial.X i ^ n).totalDegree
        ≤ (MvPolynomial.C (q.coeff n)).totalDegree + (MvPolynomial.X i ^ n).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
    _ = n := by simp
    _ ≤ q.natDegree := Polynomial.le_natDegree_of_mem_supp n hn

/-- Total degree of `hermiteMvPoly α` is bounded above by `multiIndexDeg α`. -/
theorem totalDegree_hermiteMvPoly_le {d : ℕ} (α : Fin d → ℕ) :
    (hermiteMvPoly α).totalDegree ≤ ProbabilityTheory.multiIndexDeg α := by
  rw [hermiteMvPoly_def, ProbabilityTheory.multiIndexDeg_apply]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hnat : (TauCeti.hermiteℝ (α i)).natDegree = α i :=
    Polynomial.natDegree_eq_of_degree_eq_some (TauCeti.degree_hermiteℝ (α i))
  exact (totalDegree_eval₂_C_X_le i _).trans hnat.le

/-- Any `hermiteMvPoly α` with `α ∈ pceIndexSet d p` belongs to
`MvPolynomial.restrictTotalDegree (Fin d) ℝ p`. -/
theorem hermiteMvPoly_mem_restrictTotalDegree {d p : ℕ} {α : Fin d → ℕ}
    (hα : α ∈ pceIndexSet d p) :
    hermiteMvPoly α ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p :=
  (MvPolynomial.mem_restrictTotalDegree _ _ _).2
    ((totalDegree_hermiteMvPoly_le α).trans (mem_pceIndexSet_iff.mp hα))

/-- The multivariate Hermite polynomials `{hermiteMvPoly α | α ∈ pceIndexSet d p}` span the
subspace `MvPolynomial.restrictTotalDegree (Fin d) ℝ p` of all polynomials of total degree
at most `p`. -/
theorem span_hermiteMvPoly_eq_restrictTotalDegree (d p : ℕ) :
    Submodule.span ℝ (hermiteMvPoly '' (pceIndexSet d p : Set (Fin d → ℕ))) =
      MvPolynomial.restrictTotalDegree (Fin d) ℝ p := by
  let S : Polynomial.Sequence ℝ := ⟨TauCeti.hermiteℝ, TauCeti.degree_hermiteℝ⟩
  have hunit : ∀ k ≤ p, IsUnit (S k).leadingCoeff := fun k _ ↦
    isUnit_iff_ne_zero.mpr <| Polynomial.leadingCoeff_ne_zero.mpr <| S.ne_zero k
  have hspan := Polynomial.Sequence.span_prod_aeval_X_eq_restrictTotalDegree (σ := Fin d) S hunit
  rw [← hspan]
  congr 1
  ext q
  simp only [Set.mem_image, Finset.mem_coe, mem_pceIndexSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨α, hα, rfl⟩
    refine ⟨Finsupp.equivFunOnFinite.symm α, ?_, ?_⟩
    · simpa [Finsupp.degree_eq_sum, ProbabilityTheory.multiIndexDeg_apply] using hα
    · rw [hermiteMvPoly_def]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Polynomial.aeval_def, MvPolynomial.algebraMap_eq]
      simp [S]
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨Finsupp.equivFunOnFinite τ, ?_, ?_⟩
    · simpa [Finsupp.degree_eq_sum, ProbabilityTheory.multiIndexDeg_apply] using hτ
    · rw [hermiteMvPoly_def]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Polynomial.aeval_def, MvPolynomial.algebraMap_eq]
      rfl

/-- A multivariate polynomial lies in the span of `{hermiteMvPoly α | α ∈ pceIndexSet d p}` if and
only if its total degree is at most `p`. -/
theorem mem_span_hermiteMvPoly_iff_totalDegree_le {d p : ℕ} {q : MvPolynomial (Fin d) ℝ} :
    q ∈ Submodule.span ℝ (hermiteMvPoly '' (pceIndexSet d p : Set (Fin d → ℕ))) ↔
      q.totalDegree ≤ p := by
  rw [span_hermiteMvPoly_eq_restrictTotalDegree, MvPolynomial.mem_restrictTotalDegree]

/-- Set-level identification of the span of `{hermiteMvPoly α | α ∈ pceIndexSet d p}` with
`{q : MvPolynomial (Fin d) ℝ | q.totalDegree ≤ p}`. -/
theorem coe_span_hermiteMvPoly_eq (d p : ℕ) :
    (Submodule.span ℝ (hermiteMvPoly '' (pceIndexSet d p : Set (Fin d → ℕ))) :
      Set (MvPolynomial (Fin d) ℝ)) = {q : MvPolynomial (Fin d) ℝ | q.totalDegree ≤ p} := by
  ext q
  exact mem_span_hermiteMvPoly_iff_totalDegree_le

/-- Every multivariate polynomial in `d` variables is square-integrable under the standard product
Gaussian measure $\gamma^d$. -/
theorem memLp_eval_mvPoly {d : ℕ} (q : MvPolynomial (Fin d) ℝ) :
    MemLp (fun x : Fin d → ℝ ↦ MvPolynomial.eval x q) 2 γ[Fin d] := by
  have hfun : (fun x : Fin d → ℝ ↦ MvPolynomial.eval x q) =
      fun x : Fin d → ℝ ↦ ∑ s ∈ q.support, q.coeff s * ∏ i : Fin d, x i ^ s i := by
    ext x
    conv_lhs => rw [q.as_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  rw [hfun]
  refine memLp_finsetSum q.support fun s _ ↦ ?_
  have hprod : MemLp (fun x : Fin d → ℝ ↦ ∏ i : Fin d, x i ^ s i) 2 γ[Fin d] := by
    have hpi := TauCeti.memLp_pi_prod (𝕜 := ℝ)
      (μ := fun _ : Fin d ↦ (ProbabilityTheory.gaussianReal 0 1 : Measure ℝ))
      (f := fun (i : Fin d) (t : ℝ) ↦ (Polynomial.X ^ s i : Polynomial ℝ).eval t)
      fun i ↦ TauCeti.memLp_two_eval_gaussianReal 0 1 (Polynomial.X ^ s i)
    simpa only [Polynomial.eval_pow, Polynomial.eval_X] using hpi
  exact hprod.const_mul (q.coeff s)

/-- Every unnormalized multivariate Hermite polynomial `hermiteMvPoly α` is square-integrable under
$\gamma^d$. -/
theorem memLp_eval_hermiteMvPoly {d : ℕ} (α : Fin d → ℕ) :
    MemLp (fun x : Fin d → ℝ ↦ MvPolynomial.eval x (hermiteMvPoly α)) 2 γ[Fin d] :=
  memLp_eval_mvPoly (hermiteMvPoly α)

/-- Normalized multivariate Hermite function
$\psi_{\alpha}(x) = \prod_{i=1}^d H_{\alpha_i}(x_i) / \sqrt{\alpha_i!}$. -/
def normHermiteFun {d : ℕ} (α : Fin d → ℕ) (x : Fin d → ℝ) : ℝ :=
  ∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i)) / Real.sqrt ((α i).factorial : ℝ)

/-- Definitional expansion of `normHermiteFun α`. -/
lemma normHermiteFun_def {d : ℕ} (α : Fin d → ℕ) :
    normHermiteFun α = fun x ↦
      ∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i)) / Real.sqrt ((α i).factorial : ℝ) :=
  rfl

/-- Pointwise evaluation of `normHermiteFun`. -/
@[grind =]
lemma normHermiteFun_apply {d : ℕ} (α : Fin d → ℕ) (x : Fin d → ℝ) :
    normHermiteFun α x =
      ∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i)) / Real.sqrt ((α i).factorial : ℝ) :=
  rfl

/-- At the zero multi-index, `normHermiteFun 0` is identically `1`. -/
@[simp]
theorem normHermiteFun_zero {d : ℕ} (x : Fin d → ℝ) :
    normHermiteFun (0 : Fin d → ℕ) x = 1 := by
  simp [normHermiteFun_apply]

/-- Normalization identity $\psi_{\alpha}(x) = h_{\alpha}(x) / \sqrt{\prod_i \alpha_i!}$. -/
theorem normHermiteFun_eq_eval_hermiteMvPoly_div {d : ℕ} (α : Fin d → ℕ) (x : Fin d → ℝ) :
    normHermiteFun α x =
      MvPolynomial.eval x (hermiteMvPoly α) / Real.sqrt (∏ i : Fin d, ((α i).factorial : ℝ)) := by
  rw [normHermiteFun_apply, eval_hermiteMvPoly, Finset.prod_div_distrib,
    Real.sqrt_prod _ fun i _ ↦ Nat.cast_nonneg _]

/-- Continuity of `normHermiteFun α`. -/
theorem continuous_normHermiteFun {d : ℕ} (α : Fin d → ℕ) : Continuous (normHermiteFun α) := by
  rw [normHermiteFun_def]
  refine continuous_finsetProd Finset.univ fun i _ ↦ ?_
  have hcont :
      Continuous fun x : Fin d → ℝ ↦ Polynomial.aeval (x i) (Polynomial.hermite (α i)) := by
    have heq : (fun x : Fin d → ℝ ↦ Polynomial.aeval (x i) (Polynomial.hermite (α i))) =
        fun x ↦ (TauCeti.hermiteℝ (α i)).eval (x i) := by
      ext x
      rw [TauCeti.eval_hermiteℝ]
    rw [heq]
    exact (Polynomial.continuous _).comp (continuous_apply i)
  simp only [div_eq_mul_inv]
  exact hcont.mul continuous_const

/-- The `Lp` representative of the `α`-th basis element of
`TauCeti.gaussianHermitePiBasis ℝ (Fin d)` equals `normHermiteFun α` almost everywhere under
$\gamma^d$. -/
theorem coeFn_gaussianHermitePiBasis_eq_normHermiteFun {d : ℕ} (α : Fin d → ℕ) :
    ⇑(TauCeti.gaussianHermitePiBasis ℝ (Fin d) α) =ᵐ[γ[Fin d]] normHermiteFun α := by
  filter_upwards [TauCeti.coeFn_gaussianHermitePiBasis ℝ (Fin d) α] with x hx
  simpa only [Algebra.algebraMap_self, RingHom.id_apply, normHermiteFun_apply] using hx

/-- Every normalized multivariate Hermite function `normHermiteFun α` belongs to $L^2(\gamma^d)$. -/
theorem memLp_normHermiteFun {d : ℕ} (α : Fin d → ℕ) :
    MemLp (normHermiteFun α) 2 γ[Fin d] :=
  (Lp.memLp (TauCeti.gaussianHermitePiBasis ℝ (Fin d) α)).ae_eq
    (coeFn_gaussianHermitePiBasis_eq_normHermiteFun α)

/-- The `Lp` class of `normHermiteFun α` equals `TauCeti.gaussianHermitePiBasis ℝ (Fin d) α`. -/
theorem toLp_normHermiteFun_eq_gaussianHermitePiBasis {d : ℕ} (α : Fin d → ℕ) :
    (memLp_normHermiteFun α).toLp (normHermiteFun α) =
      TauCeti.gaussianHermitePiBasis ℝ (Fin d) α :=
  Lp.ext ((memLp_normHermiteFun α).coeFn_toLp.trans
    (coeFn_gaussianHermitePiBasis_eq_normHermiteFun α).symm)

/-- Orthonormality of the normalized multivariate Hermite functions under $\gamma^d$:
$\int_{\mathbb{R}^d} \psi_{\alpha}(x)\,\psi_{\beta}(x)\,d\gamma^d(x) = \delta_{\alpha \beta}$. -/
theorem integral_normHermiteFun_mul {d : ℕ} (α β : Fin d → ℕ) :
    ∫ x : Fin d → ℝ, normHermiteFun α x * normHermiteFun β x ∂γ[Fin d] =
      if α = β then 1 else 0 := by
  have hint : ∫ x : Fin d → ℝ, normHermiteFun α x * normHermiteFun β x ∂γ[Fin d] =
      inner ℝ (TauCeti.gaussianHermitePiBasis ℝ (Fin d) α)
        (TauCeti.gaussianHermitePiBasis ℝ (Fin d) β) := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_gaussianHermitePiBasis_eq_normHermiteFun α,
      coeFn_gaussianHermitePiBasis_eq_normHermiteFun β] with x hx hy
    rw [hx, hy, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hint, orthonormal_iff_ite.mp (TauCeti.gaussianHermitePiBasis ℝ (Fin d)).orthonormal α β]

/-- Orthogonality and squared $L^2(\gamma^d)$ norm of unnormalized Hermite polynomials:
$\int_{\mathbb{R}^d} h_{\alpha}(x)\,h_{\beta}(x)\,d\gamma^d(x) =
\delta_{\alpha \beta}\prod_i \alpha_i!$. -/
theorem integral_eval_hermiteMvPoly_mul {d : ℕ} (α β : Fin d → ℕ) :
    ∫ x : Fin d → ℝ,
        MvPolynomial.eval x (hermiteMvPoly α) * MvPolynomial.eval x (hermiteMvPoly β) ∂γ[Fin d] =
      if α = β then ∏ i : Fin d, ((α i).factorial : ℝ) else 0 := by
  let cα : ℝ := Real.sqrt (∏ i : Fin d, ((α i).factorial : ℝ))
  let cβ : ℝ := Real.sqrt (∏ i : Fin d, ((β i).factorial : ℝ))
  have hcα_nn : 0 ≤ ∏ i : Fin d, ((α i).factorial : ℝ) :=
    Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _
  have hcβ_nn : 0 ≤ ∏ i : Fin d, ((β i).factorial : ℝ) :=
    Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _
  have hcα_ne : cα ≠ 0 := (Real.sqrt_pos.mpr (Finset.prod_pos fun i _ ↦
    Nat.cast_pos.mpr (α i).factorial_pos)).ne'
  have hcβ_ne : cβ ≠ 0 := (Real.sqrt_pos.mpr (Finset.prod_pos fun i _ ↦
    Nat.cast_pos.mpr (β i).factorial_pos)).ne'
  have hfun : (fun x : Fin d → ℝ ↦
        MvPolynomial.eval x (hermiteMvPoly α) * MvPolynomial.eval x (hermiteMvPoly β)) =
      fun x ↦ (cα * cβ) * (normHermiteFun α x * normHermiteFun β x) := by
    ext x
    rw [normHermiteFun_eq_eval_hermiteMvPoly_div, normHermiteFun_eq_eval_hermiteMvPoly_div]
    dsimp only [cα, cβ]
    field_simp
  rw [hfun, integral_const_mul, integral_normHermiteFun_mul]
  split_ifs with h
  · subst h
    rw [mul_one, Real.mul_self_sqrt hcα_nn]
  · rw [mul_zero]

/-- $L^2(\gamma^d)$ norm of `hermiteMvPoly α`:
$\|h_{\alpha}\|_{L^2(\gamma^d)} = \sqrt{\prod_i \alpha_i!}$. -/
theorem norm_toLp_eval_hermiteMvPoly {d : ℕ} (α : Fin d → ℕ) :
    ‖(memLp_eval_hermiteMvPoly α).toLp (fun x ↦ MvPolynomial.eval x (hermiteMvPoly α))‖ =
      Real.sqrt (∏ i : Fin d, ((α i).factorial : ℝ)) := by
  have hsq : ‖(memLp_eval_hermiteMvPoly α).toLp
        (fun x ↦ MvPolynomial.eval x (hermiteMvPoly α))‖ ^ 2 =
      ∏ i : Fin d, ((α i).factorial : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    have hcongr : ∫ x : Fin d → ℝ, inner ℝ
          ((memLp_eval_hermiteMvPoly α).toLp (fun y ↦ MvPolynomial.eval y (hermiteMvPoly α)) x)
          ((memLp_eval_hermiteMvPoly α).toLp (fun y ↦ MvPolynomial.eval y (hermiteMvPoly α)) x)
          ∂γ[Fin d] =
        ∫ x : Fin d → ℝ,
          MvPolynomial.eval x (hermiteMvPoly α) * MvPolynomial.eval x (hermiteMvPoly α)
          ∂γ[Fin d] := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_eval_hermiteMvPoly α).coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial]
    rw [hcongr, integral_eval_hermiteMvPoly_mul]
    simp
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

end MultivariateHermite

/-! ### 3. PCE Coefficients, Truncated PCE, and Mean-Square Convergence -/

section ExpansionAndConvergence

/-- The $\alpha$-th PCE coefficient $Y_{\alpha}$ of $Y \in L^2(\gamma^d)$ relative to the
normalized multivariate Hermite basis. -/
def pceCoeff {d : ℕ} (Y : Lp ℝ 2 γ[Fin d]) (α : Fin d → ℕ) : ℝ :=
  (TauCeti.gaussianHermitePiBasis ℝ (Fin d)).repr Y α

/-- Definitional expansion of `pceCoeff`. -/
lemma pceCoeff_def {d : ℕ} (Y : Lp ℝ 2 γ[Fin d]) (α : Fin d → ℕ) :
    pceCoeff Y α = (TauCeti.gaussianHermitePiBasis ℝ (Fin d)).repr Y α := rfl

/-- Inner-product representation $Y_{\alpha} = \langle Y, \psi_{\alpha} \rangle$ of the
$\alpha$-th PCE coefficient. -/
theorem pceCoeff_eq_inner {d : ℕ} (Y : Lp ℝ 2 γ[Fin d]) (α : Fin d → ℕ) :
    pceCoeff Y α = inner ℝ Y (TauCeti.gaussianHermitePiBasis ℝ (Fin d) α) := by
  rw [pceCoeff_def, (TauCeti.gaussianHermitePiBasis ℝ (Fin d)).repr_apply_apply, real_inner_comm]

/-- Integral representation $Y_{\alpha} = \int_{\mathbb{R}^d} \psi_{\alpha}(x)\,Y(x)\,d\gamma^d(x)$
of the $\alpha$-th PCE coefficient. -/
theorem pceCoeff_eq_integral {d : ℕ} (Y : Lp ℝ 2 γ[Fin d]) (α : Fin d → ℕ) :
    pceCoeff Y α = ∫ x : Fin d → ℝ, normHermiteFun α x * Y x ∂γ[Fin d] := by
  rw [pceCoeff_def, TauCeti.gaussianHermitePiBasis_repr_apply]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, normHermiteFun_apply]

/-- Pullback integral representation of `pceCoeff Y α` on any probability space $(\Omega, P)$
carrying a measurable standard Gaussian vector $\xi \sim \gamma^d$, in terms of
`gaussianVectorHermite`. -/
theorem pceCoeff_pullback_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {ξ : Ω → Fin d → ℝ} (hξ : ProbabilityTheory.HasLaw ξ γ[Fin d] P)
    (hmeas : Measurable ξ) (Y : Lp ℝ 2 γ[Fin d]) (α : Fin d → ℕ) :
    pceCoeff Y α =
      ∫ ω, ProbabilityTheory.HasLaw.gaussianVectorHermite hξ hmeas α ω *
        ProbabilityTheory.HasLaw.gaussianVectorL2Isometry hξ hmeas Y ω ∂P :=
  ProbabilityTheory.HasLaw.gaussianHermitePiBasis_repr_eq_integral_gaussianVectorHermite
    hξ hmeas Y α

/-- Pointwise normalized-Hermite integral formula for `pceCoeff Y α` on $(\Omega, P)$ along
$\xi \sim \gamma^d$. -/
theorem pceCoeff_pullback_eq_integral_normHermiteFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {ξ : Ω → Fin d → ℝ}
    (hξ : ProbabilityTheory.HasLaw ξ γ[Fin d] P) (hmeas : Measurable ξ)
    (Y : Lp ℝ 2 γ[Fin d]) (α : Fin d → ℕ) :
    pceCoeff Y α =
      ∫ ω, normHermiteFun α (ξ ω) *
        ProbabilityTheory.HasLaw.gaussianVectorL2Isometry hξ hmeas Y ω ∂P := by
  rw [pceCoeff_pullback_eq_integral hξ hmeas Y α]
  refine integral_congr_ae ?_
  filter_upwards [ProbabilityTheory.HasLaw.coeFn_gaussianVectorHermite hξ hmeas α] with ω hω
  rw [hω, normHermiteFun_apply]

/-- Order-$p$ PCE approximation subspace of $L^2(\gamma^d)$ spanned by
$\{\psi_{\alpha} : \alpha \in \mathcal{J}_{d,p}\}$. -/
def pceSubmodule (d p : ℕ) : Submodule ℝ (Lp ℝ 2 γ[Fin d]) :=
  Submodule.span ℝ
    ((TauCeti.gaussianHermitePiBasis ℝ (Fin d)) '' (pceIndexSet d p : Set (Fin d → ℕ)))

/-- Definitional expansion of `pceSubmodule`. -/
lemma pceSubmodule_def (d p : ℕ) :
    pceSubmodule d p = Submodule.span ℝ
      ((TauCeti.gaussianHermitePiBasis ℝ (Fin d)) '' (pceIndexSet d p : Set (Fin d → ℕ))) := rfl

/-- Every order-$p$ PCE subspace `pceSubmodule d p` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalPceSubmodule (d p : ℕ) :
    FiniteDimensional ℝ (pceSubmodule d p) :=
  FiniteDimensional.span_of_finite ℝ ((pceIndexSet d p).finite_toSet.image _)

/-- Every order-$p$ PCE subspace `pceSubmodule d p` is complete and admits an orthogonal
projection. -/
instance instHasOrthogonalProjectionPceSubmodule (d p : ℕ) :
    (pceSubmodule d p).HasOrthogonalProjection := by
  have : CompleteSpace (pceSubmodule d p) := FiniteDimensional.completeSpace ℝ _
  infer_instance

/-- The order-$p$ PCE subspace equals the supremum of the Wiener–Itô chaos subspaces of degree
at most $p$: `pceSubmodule d p = ⨆ n ∈ Finset.range (p + 1), wienerChaosSubmodule (Fin d) n`. -/
theorem pceSubmodule_eq_iSup_wienerChaosSubmodule (d p : ℕ) :
    pceSubmodule d p =
      ⨆ n ∈ Finset.range (p + 1), ProbabilityTheory.wienerChaosSubmodule (Fin d) n := by
  rw [pceSubmodule_def, pceIndexSet_def, Finset.coe_biUnion, Set.image_iUnion₂,
    Submodule.span_iUnion₂]
  refine biSup_congr fun n _ ↦ ?_
  exact (ProbabilityTheory.wienerChaosSubmodule_def n).symm

/-- Monotonicity of `pceSubmodule d` in the truncation order `p`. -/
theorem pceSubmodule_mono {d p q : ℕ} (hpq : p ≤ q) :
    pceSubmodule d p ≤ pceSubmodule d q :=
  Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr (pceIndexSet_mono hpq)))

/-- Every normalized Hermite basis vector `ψ_α` with `α ∈ pceIndexSet d p` belongs to
`pceSubmodule d p`. -/
theorem gaussianHermitePiBasis_mem_pceSubmodule {d p : ℕ} {α : Fin d → ℕ}
    (hα : α ∈ pceIndexSet d p) :
    TauCeti.gaussianHermitePiBasis ℝ (Fin d) α ∈ pceSubmodule d p :=
  Submodule.subset_span ⟨α, hα, rfl⟩

/-- Every multivariate polynomial of total degree at most `p`, viewed in $L^2(\gamma^d)$, belongs
to `pceSubmodule d p`. -/
theorem eval_mvPoly_mem_pceSubmodule_of_totalDegree_le {d p : ℕ}
    {q : MvPolynomial (Fin d) ℝ} (hq : q.totalDegree ≤ p) :
    (memLp_eval_mvPoly q).toLp (fun x ↦ MvPolynomial.eval x q) ∈ pceSubmodule d p := by
  let evalToLp : MvPolynomial (Fin d) ℝ →ₗ[ℝ] Lp ℝ 2 γ[Fin d] :=
    { toFun := fun r ↦ (memLp_eval_mvPoly r).toLp (fun x ↦ MvPolynomial.eval x r)
      map_add' := fun r₁ r₂ ↦ by
        apply Lp.ext
        filter_upwards [(memLp_eval_mvPoly (r₁ + r₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_eval_mvPoly r₁).toLp _) ((memLp_eval_mvPoly r₂).toLp _),
          (memLp_eval_mvPoly r₁).coeFn_toLp, (memLp_eval_mvPoly r₂).coeFn_toLp]
          with x h12 hadd h1 h2
        rw [h12, hadd, Pi.add_apply, h1, h2, map_add]
      map_smul' := fun c r ↦ by
        apply Lp.ext
        filter_upwards [(memLp_eval_mvPoly (c • r)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_eval_mvPoly r).toLp _),
          (memLp_eval_mvPoly r).coeFn_toLp] with x hcr hsm hr
        dsimp only [RingHom.id_apply]
        rw [hcr, hsm, Pi.smul_apply, hr, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul,
          MvPolynomial.eval_C, smul_eq_mul] }
  have hmem : q ∈ Submodule.span ℝ (hermiteMvPoly '' (pceIndexSet d p : Set (Fin d → ℕ))) :=
    mem_span_hermiteMvPoly_iff_totalDegree_le.mpr hq
  clear hq
  change evalToLp q ∈ pceSubmodule d p
  induction hmem using Submodule.span_induction with
  | mem r hr =>
    rcases hr with ⟨α, hα, rfl⟩
    have hbasis : evalToLp (hermiteMvPoly α) =
        Real.sqrt (∏ i : Fin d, ((α i).factorial : ℝ)) •
          TauCeti.gaussianHermitePiBasis ℝ (Fin d) α := by
      have heval : evalToLp (hermiteMvPoly α) =
          (memLp_eval_mvPoly (hermiteMvPoly α)).toLp
            (fun x ↦ MvPolynomial.eval x (hermiteMvPoly α)) := rfl
      rw [heval]
      apply Lp.ext
      filter_upwards [(memLp_eval_mvPoly (hermiteMvPoly α)).coeFn_toLp,
        Lp.coeFn_smul (Real.sqrt (∏ i : Fin d, ((α i).factorial : ℝ)))
          (TauCeti.gaussianHermitePiBasis ℝ (Fin d) α),
        coeFn_gaussianHermitePiBasis_eq_normHermiteFun α] with x hx hsm hb
      rw [hx, hsm, Pi.smul_apply, hb, smul_eq_mul, normHermiteFun_eq_eval_hermiteMvPoly_div]
      have hc_ne : Real.sqrt (∏ i : Fin d, ((α i).factorial : ℝ)) ≠ 0 :=
        (Real.sqrt_pos.mpr (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (α i).factorial_pos)).ne'
      field_simp
    rw [hbasis]
    exact Submodule.smul_mem _ _ (gaussianHermitePiBasis_mem_pceSubmodule hα)
  | zero => simp
  | add r₁ r₂ _ _ hr₁ hr₂ => simpa only [map_add] using add_mem hr₁ hr₂
  | smul c r _ hr => simpa only [map_smul] using Submodule.smul_mem _ c hr

/-- Order-$p$ truncated polynomial chaos expansion $\widehat{Y}_p$ in $L^2(\gamma^d)$, defined
as the sum of the Wiener–Itô chaos projections up to total degree $p$. -/
def truncatedPCE {d : ℕ} (p : ℕ) (Y : Lp ℝ 2 γ[Fin d]) : Lp ℝ 2 γ[Fin d] :=
  ∑ n ∈ Finset.range (p + 1), ProbabilityTheory.wienerChaosProj (Fin d) n Y

/-- Definitional expansion of `truncatedPCE`. -/
lemma truncatedPCE_def {d : ℕ} (p : ℕ) (Y : Lp ℝ 2 γ[Fin d]) :
    truncatedPCE p Y =
      ∑ n ∈ Finset.range (p + 1), ProbabilityTheory.wienerChaosProj (Fin d) n Y := rfl

/-- Explicit Hermite expansion of the order-$p$ truncated PCE:
$\widehat{Y}_p = \sum_{\alpha \in \mathcal{J}_{d,p}} Y_{\alpha} \psi_{\alpha}$. -/
theorem truncatedPCE_eq_sum {d : ℕ} (p : ℕ) (Y : Lp ℝ 2 γ[Fin d]) :
    truncatedPCE p Y =
      ∑ α ∈ pceIndexSet d p, pceCoeff Y α • TauCeti.gaussianHermitePiBasis ℝ (Fin d) α := by
  rw [truncatedPCE_def, pceIndexSet_def]
  rw [Finset.sum_biUnion fun m _ n _ hmn ↦ ProbabilityTheory.disjoint_multiIndexFiber hmn]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [ProbabilityTheory.wienerChaosProj_apply_eq_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← (TauCeti.gaussianHermitePiBasis ℝ (Fin d)).repr_apply_apply, pceCoeff_def]

/-- The order-`0` truncated PCE equals the constant expectation function `∫ x, Y x ∂γ^d`. -/
theorem truncatedPCE_zero {d : ℕ} (Y : Lp ℝ 2 γ[Fin d]) :
    truncatedPCE 0 Y = Lp.const 2 γ[Fin d] (∫ x, Y x ∂γ[Fin d]) := by
  rw [truncatedPCE_def, Finset.range_one, Finset.sum_singleton,
    ProbabilityTheory.wienerChaosProj_zero_apply]

/-- The order-$p$ truncated PCE lies in `pceSubmodule d p`. -/
theorem truncatedPCE_mem_pceSubmodule {d : ℕ} (p : ℕ) (Y : Lp ℝ 2 γ[Fin d]) :
    truncatedPCE p Y ∈ pceSubmodule d p := by
  rw [truncatedPCE_eq_sum]
  exact Submodule.sum_mem _ fun α hα ↦
    Submodule.smul_mem _ _ (gaussianHermitePiBasis_mem_pceSubmodule hα)

/-- PCE coefficients of `truncatedPCE p Y` preserve coefficients of degree `≤ p` and vanish above
degree `p`. -/
@[simp]
theorem pceCoeff_truncatedPCE {d : ℕ} (p : ℕ) (Y : Lp ℝ 2 γ[Fin d]) (α : Fin d → ℕ) :
    pceCoeff (truncatedPCE p Y) α = if α ∈ pceIndexSet d p then pceCoeff Y α else 0 := by
  classical
  rw [pceCoeff_eq_inner, real_inner_comm, truncatedPCE_eq_sum, inner_sum]
  have hterm : ∀ β : Fin d → ℕ,
      inner ℝ (TauCeti.gaussianHermitePiBasis ℝ (Fin d) α)
        (pceCoeff Y β • TauCeti.gaussianHermitePiBasis ℝ (Fin d) β) =
        if β = α then pceCoeff Y β else 0 := fun β ↦ by
    rw [real_inner_smul_right,
      orthonormal_iff_ite.mp (TauCeti.gaussianHermitePiBasis ℝ (Fin d)).orthonormal α β]
    rcases eq_or_ne β α with rfl | hβα
    · simp
    · simp [hβα, hβα.symm]
  simp_rw [hterm]
  exact Finset.sum_ite_eq' (pceIndexSet d p) α (pceCoeff Y)

/-- The order-$p$ truncated PCE equals the orthogonal projection of $Y$ onto `pceSubmodule d p`. -/
theorem truncatedPCE_eq_starProjection {d : ℕ} (p : ℕ) (Y : Lp ℝ 2 γ[Fin d]) :
    truncatedPCE p Y = (pceSubmodule d p).starProjection Y := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (truncatedPCE_mem_pceSubmodule p Y) fun w hw ↦ ?_
  rw [pceSubmodule_def] at hw
  refine Submodule.span_induction (p := fun w _ ↦ inner ℝ (Y - truncatedPCE p Y) w = 0)
    ?_ (inner_zero_right _) ?_ ?_ hw
  · rintro _ ⟨β, hβ, rfl⟩
    rw [inner_sub_left, ← pceCoeff_eq_inner, ← pceCoeff_eq_inner, pceCoeff_truncatedPCE,
      ite_eq_left (Finset.mem_coe.mp hβ), sub_self]
  · intro x y _ _ hx hy
    rw [inner_add_right, hx, hy, add_zero]
  · intro c x _ hx
    rw [real_inner_smul_right, hx, mul_zero]

/-- Best $L^2(\gamma^d)$ approximation property: `truncatedPCE p Y` minimizes `‖Y - Z‖` over all
`Z ∈ pceSubmodule d p`. -/
theorem norm_sub_truncatedPCE_le {d : ℕ} (p : ℕ) (Y : Lp ℝ 2 γ[Fin d])
    {Z : Lp ℝ 2 γ[Fin d]} (hZ : Z ∈ pceSubmodule d p) :
    ‖Y - truncatedPCE p Y‖ ≤ ‖Y - Z‖ := by
  rw [truncatedPCE_eq_starProjection]
  have hmem : (pceSubmodule d p).starProjection Y - Z ∈ pceSubmodule d p :=
    Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _) hZ
  have horth : inner ℝ (Y - (pceSubmodule d p).starProjection Y)
      ((pceSubmodule d p).starProjection Y - Z) = 0 :=
    Submodule.starProjection_inner_eq_zero Y _ hmem
  have hsplit : Y - Z =
      (Y - (pceSubmodule d p).starProjection Y) + ((pceSubmodule d p).starProjection Y - Z) := by
    abel
  have hpyth : ‖Y - Z‖ ^ 2 =
      ‖Y - (pceSubmodule d p).starProjection Y‖ ^ 2 +
        ‖(pceSubmodule d p).starProjection Y - Z‖ ^ 2 := by
    rw [hsplit]
    simpa only [sq] using
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  have hsq : ‖Y - (pceSubmodule d p).starProjection Y‖ ^ 2 ≤ ‖Y - Z‖ ^ 2 := by
    linarith [sq_nonneg ‖(pceSubmodule d p).starProjection Y - Z‖]
  nlinarith [norm_nonneg (Y - (pceSubmodule d p).starProjection Y), norm_nonneg (Y - Z)]

/-- Squared $L^2(\gamma^d)$ norm of the truncated PCE equals the partial sum of squared PCE
coefficients. -/
theorem norm_truncatedPCE_sq {d : ℕ} (p : ℕ) (Y : Lp ℝ 2 γ[Fin d]) :
    ‖truncatedPCE p Y‖ ^ 2 = ∑ α ∈ pceIndexSet d p, pceCoeff Y α ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  nth_rw 1 [truncatedPCE_eq_sum]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [real_inner_smul_left, real_inner_comm, ← pceCoeff_eq_inner, pceCoeff_truncatedPCE,
    ite_eq_left hα, sq]

/-- Unconditional $L^2(\gamma^d)$ polynomial chaos expansion:
$Y = \sum_{\alpha \in \mathcal{J}_d} Y_{\alpha} \psi_{\alpha}$. -/
theorem hasSum_pceCoeff_smul_basis {d : ℕ} (Y : Lp ℝ 2 γ[Fin d]) :
    HasSum (fun α : Fin d → ℕ ↦ pceCoeff Y α • TauCeti.gaussianHermitePiBasis ℝ (Fin d) α) Y :=
  (TauCeti.gaussianHermitePiBasis ℝ (Fin d)).hasSum_repr Y

/-- Square-summability of PCE coefficients. -/
theorem summable_pceCoeff_sq {d : ℕ} (Y : Lp ℝ 2 γ[Fin d]) :
    Summable (fun α : Fin d → ℕ ↦ pceCoeff Y α ^ 2) := by
  have hsum := (TauCeti.gaussianHermitePiBasis ℝ (Fin d)).summable_norm_sq_inner Y
  simpa only [Real.norm_eq_abs, sq_abs,
    ← (TauCeti.gaussianHermitePiBasis ℝ (Fin d)).repr_apply_apply, pceCoeff_def] using hsum

/-- Parseval's identity for PCE coefficients: $\sum_{\alpha \in \mathcal{J}_d} Y_{\alpha}^2 =
\|Y\|_{L^2(\gamma^d)}^2$. -/
theorem tsum_pceCoeff_sq {d : ℕ} (Y : Lp ℝ 2 γ[Fin d]) :
    ∑' α : Fin d → ℕ, pceCoeff Y α ^ 2 = ‖Y‖ ^ 2 := by
  have hrep := (TauCeti.gaussianHermitePiBasis ℝ (Fin d)).tsum_norm_sq_inner Y
  simpa only [Real.norm_eq_abs, sq_abs,
    ← (TauCeti.gaussianHermitePiBasis ℝ (Fin d)).repr_apply_apply, pceCoeff_def] using hrep

/-- Mean-square convergence of the truncated PCE as $p \to \infty$:
$\widehat{Y}_p \to Y$ in $L^2(\gamma^d)$. -/
theorem tendsto_truncatedPCE {d : ℕ} (Y : Lp ℝ 2 γ[Fin d]) :
    Tendsto (fun p ↦ truncatedPCE p Y) atTop (𝓝 Y) := by
  have hsum := ProbabilityTheory.hasSum_wienerChaosProj (ι := Fin d) Y
  exact (hsum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)

/-- Order-$p$ truncated polynomial chaos expansion $\widehat{Y}_p(\bm{\xi})$ on an arbitrary
probability space $(\Omega, P)$ equipped with a measurable standard Gaussian vector
$\xi \sim \gamma^d$. -/
def truncatedPCEOn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {ξ : Ω → Fin d → ℝ} (hξ : ProbabilityTheory.HasLaw ξ γ[Fin d] P) (hmeas : Measurable ξ)
    (p : ℕ) (Y : Lp ℝ 2 γ[Fin d]) : Lp ℝ 2 P :=
  ∑ α ∈ pceIndexSet d p, pceCoeff Y α • ProbabilityTheory.HasLaw.gaussianVectorHermite hξ hmeas α

/-- Definitional expansion of `truncatedPCEOn`. -/
lemma truncatedPCEOn_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {ξ : Ω → Fin d → ℝ} (hξ : ProbabilityTheory.HasLaw ξ γ[Fin d] P) (hmeas : Measurable ξ)
    (p : ℕ) (Y : Lp ℝ 2 γ[Fin d]) :
    truncatedPCEOn hξ hmeas p Y =
      ∑ α ∈ pceIndexSet d p,
        pceCoeff Y α • ProbabilityTheory.HasLaw.gaussianVectorHermite hξ hmeas α := rfl

/-- `truncatedPCEOn` is the isometric pullback of `truncatedPCE` along $\xi$. -/
theorem truncatedPCEOn_eq_isometry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {ξ : Ω → Fin d → ℝ} (hξ : ProbabilityTheory.HasLaw ξ γ[Fin d] P) (hmeas : Measurable ξ)
    (p : ℕ) (Y : Lp ℝ 2 γ[Fin d]) :
    truncatedPCEOn hξ hmeas p Y =
      ProbabilityTheory.HasLaw.gaussianVectorL2Isometry hξ hmeas (truncatedPCE p Y) := by
  rw [truncatedPCEOn_def, truncatedPCE_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_smul, ProbabilityTheory.HasLaw.gaussianVectorL2Isometry_gaussianHermitePiBasis]

/-- Almost-everywhere pointwise formula for `truncatedPCEOn hξ hmeas p Y` on $(\Omega, P)$:
$\widehat{Y}_p(\bm{\xi}(\omega)) =
\sum_{\alpha \in \mathcal{J}_{d,p}} Y_{\alpha}\,\psi_{\alpha}(\bm{\xi}(\omega))$. -/
theorem coeFn_truncatedPCEOn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {ξ : Ω → Fin d → ℝ} (hξ : ProbabilityTheory.HasLaw ξ γ[Fin d] P) (hmeas : Measurable ξ)
    (p : ℕ) (Y : Lp ℝ 2 γ[Fin d]) :
    ⇑(truncatedPCEOn hξ hmeas p Y) =ᵐ[P] fun ω ↦
      ∑ α ∈ pceIndexSet d p, pceCoeff Y α * normHermiteFun α (ξ ω) := by
  classical
  let f : (Fin d → ℕ) → Lp ℝ 2 P := fun α ↦
    pceCoeff Y α • ProbabilityTheory.HasLaw.gaussianVectorHermite hξ hmeas α
  have hsum_ae : ⇑(∑ α ∈ pceIndexSet d p, f α) =ᵐ[P] ∑ α ∈ pceIndexSet d p, ⇑(f α) :=
    Lp.coeFn_finsetSum (pceIndexSet d p) f
  have hterm_ae : ∀ α : Fin d → ℕ,
      (fun ω ↦ f α ω) =ᵐ[P] fun ω ↦ pceCoeff Y α * normHermiteFun α (ξ ω) := fun α ↦ by
    filter_upwards [Lp.coeFn_smul (pceCoeff Y α)
        (ProbabilityTheory.HasLaw.gaussianVectorHermite hξ hmeas α),
      ProbabilityTheory.HasLaw.coeFn_gaussianVectorHermite hξ hmeas α] with ω hsm hher
    rw [hsm, Pi.smul_apply, smul_eq_mul, hher, normHermiteFun_apply]
  filter_upwards [hsum_ae, ae_all_iff.mpr hterm_ae] with ω hsum hterm
  rw [truncatedPCEOn_def]
  change (∑ α ∈ pceIndexSet d p, f α) ω = _
  rw [hsum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun α _ ↦ hterm α

/-- Unconditional $L^2(P)$ polynomial chaos expansion on $(\Omega, P)$ along a measurable standard
Gaussian vector $\xi \sim \gamma^d$. -/
theorem hasSum_pceCoeff_smul_gaussianVectorHermite {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {ξ : Ω → Fin d → ℝ}
    (hξ : ProbabilityTheory.HasLaw ξ γ[Fin d] P) (hmeas : Measurable ξ)
    (Y : Lp ℝ 2 γ[Fin d]) :
    HasSum (fun α : Fin d → ℕ ↦
        pceCoeff Y α • ProbabilityTheory.HasLaw.gaussianVectorHermite hξ hmeas α)
      (ProbabilityTheory.HasLaw.gaussianVectorL2Isometry hξ hmeas Y) := by
  simpa only [pceCoeff_pullback_eq_integral hξ hmeas Y] using
    ProbabilityTheory.HasLaw.hasSum_gaussianVectorHermite hξ hmeas Y

/-- Mean-square convergence on $(\Omega, P)$: along any measurable standard Gaussian vector
$\xi \sim \gamma^d$, the truncated PCE `truncatedPCEOn hξ hmeas p Y` converges in $L^2(P)$ to
`gaussianVectorL2Isometry hξ hmeas Y` as $p \to \infty$. -/
theorem tendsto_truncatedPCEOn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {ξ : Ω → Fin d → ℝ} (hξ : ProbabilityTheory.HasLaw ξ γ[Fin d] P) (hmeas : Measurable ξ)
    (Y : Lp ℝ 2 γ[Fin d]) :
    Tendsto (fun p ↦ truncatedPCEOn hξ hmeas p Y) atTop
      (𝓝 (ProbabilityTheory.HasLaw.gaussianVectorL2Isometry hξ hmeas Y)) := by
  have hcont : Continuous (ProbabilityTheory.HasLaw.gaussianVectorL2Isometry hξ hmeas) :=
    (ProbabilityTheory.HasLaw.gaussianVectorL2Isometry hξ hmeas).continuous
  exact ((hcont.tendsto Y).comp (tendsto_truncatedPCE Y)).congr fun p ↦
    (truncatedPCEOn_eq_isometry hξ hmeas p Y).symm

end ExpansionAndConvergence

/-! ### 4. Sampling-Based OLS PCE Regression -/

section SamplingOLS

/-- PCE design matrix $\Psi \in \mathbb{R}^{N \times |\mathcal{J}_{d,p}|}$ on sample points
`ξ_samples : Fin N → Fin d → ℝ`, with $(i, \alpha)$-entry $\psi_{\alpha}(\bm{\xi}^{(i)})$. -/
def pceDesignMatrix {N d : ℕ} (ξ_samples : Fin N → Fin d → ℝ) (p : ℕ) :
    Matrix (Fin N) (pceIndexSet d p) ℝ :=
  Matrix.of fun i α ↦ normHermiteFun α.1 (ξ_samples i)

/-- Definitional expansion of `pceDesignMatrix`. -/
lemma pceDesignMatrix_def {N d : ℕ} (ξ_samples : Fin N → Fin d → ℝ) (p : ℕ) :
    pceDesignMatrix ξ_samples p = Matrix.of fun i α ↦ normHermiteFun α.1 (ξ_samples i) := rfl

/-- Entrywise evaluation of `pceDesignMatrix`. -/
@[simp, grind =]
lemma pceDesignMatrix_apply {N d : ℕ} (ξ_samples : Fin N → Fin d → ℝ) (p : ℕ)
    (i : Fin N) (α : pceIndexSet d p) :
    pceDesignMatrix ξ_samples p i α = normHermiteFun α.1 (ξ_samples i) := rfl

/-- Empirical squared $\ell^2$ PCE residual objective
$\sum_{i=1}^N \bigl(Y^{(i)} - \sum_{\alpha \in \mathcal{J}_{d,p}}
c_{\alpha} \psi_{\alpha}(\bm{\xi}^{(i)})\bigr)^2$. -/
def pceOlsObjective {N d : ℕ} (ξ_samples : Fin N → Fin d → ℝ) (y_samples : Fin N → ℝ)
    (p : ℕ) (c : pceIndexSet d p → ℝ) : ℝ :=
  ProbabilityTheory.olsObjective (pceDesignMatrix ξ_samples p) y_samples c

/-- Definitional expansion of `pceOlsObjective`. -/
lemma pceOlsObjective_def {N d : ℕ} (ξ_samples : Fin N → Fin d → ℝ) (y_samples : Fin N → ℝ)
    (p : ℕ) :
    pceOlsObjective ξ_samples y_samples p =
      ProbabilityTheory.olsObjective (pceDesignMatrix ξ_samples p) y_samples := rfl

/-- Explicit sum-of-squares formula for `pceOlsObjective`. -/
@[simp, grind =]
lemma pceOlsObjective_apply {N d : ℕ} (ξ_samples : Fin N → Fin d → ℝ) (y_samples : Fin N → ℝ)
    (p : ℕ) (c : pceIndexSet d p → ℝ) :
    pceOlsObjective ξ_samples y_samples p c =
      ∑ i : Fin N, (y_samples i - ∑ α : pceIndexSet d p,
        c α * normHermiteFun α.1 (ξ_samples i)) ^ 2 := by
  rw [pceOlsObjective_def, ProbabilityTheory.olsObjective_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, pceDesignMatrix_apply]
  congr 2
  exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _

/-- Nonnegativity of the empirical PCE OLS objective. -/
theorem pceOlsObjective_nonneg {N d : ℕ} (ξ_samples : Fin N → Fin d → ℝ)
    (y_samples : Fin N → ℝ) (p : ℕ) (c : pceIndexSet d p → ℝ) :
    0 ≤ pceOlsObjective ξ_samples y_samples p c :=
  ProbabilityTheory.olsObjective_nonneg (pceDesignMatrix ξ_samples p) y_samples c

/-- Closed-form OLS PCE coefficient estimator
$\hat{c} = (\Psi^{\mathsf{T}} \Psi)^{-1} \Psi^{\mathsf{T}} \mathcal{Y}$. -/
def pceOlsCoeffs {N d : ℕ} (ξ_samples : Fin N → Fin d → ℝ) (y_samples : Fin N → ℝ)
    (p : ℕ) : pceIndexSet d p → ℝ :=
  ProbabilityTheory.multipleOlsEstimate (pceDesignMatrix ξ_samples p) y_samples

/-- Definitional expansion of `pceOlsCoeffs`. -/
lemma pceOlsCoeffs_def {N d : ℕ} (ξ_samples : Fin N → Fin d → ℝ) (y_samples : Fin N → ℝ)
    (p : ℕ) :
    pceOlsCoeffs ξ_samples y_samples p =
      ProbabilityTheory.multipleOlsEstimate (pceDesignMatrix ξ_samples p) y_samples := rfl

/-- Coordinate evaluation of `pceOlsCoeffs`. -/
@[simp, grind =]
lemma pceOlsCoeffs_apply {N d : ℕ} (ξ_samples : Fin N → Fin d → ℝ) (y_samples : Fin N → ℝ)
    (p : ℕ) (α : pceIndexSet d p) :
    pceOlsCoeffs ξ_samples y_samples p α =
      ProbabilityTheory.multipleOlsEstimate (pceDesignMatrix ξ_samples p) y_samples α := rfl

/-- Unconditional variational characterization of empirical PCE OLS minimizers: `c` minimizes
`pceOlsObjective ξ_samples y_samples p` on `Set.univ` if and only if `c` solves the normal
equations `(Ψᵀ Ψ) c = Ψᵀ y`. -/
theorem isMinOn_pceOlsObjective_iff_normalEq {N d : ℕ} (ξ_samples : Fin N → Fin d → ℝ)
    (y_samples : Fin N → ℝ) (p : ℕ) (c : pceIndexSet d p → ℝ) :
    IsMinOn (pceOlsObjective ξ_samples y_samples p) Set.univ c ↔
      ProbabilityTheory.gramMatrix (pceDesignMatrix ξ_samples p) *ᵥ c =
        (pceDesignMatrix ξ_samples p)ᵀ *ᵥ y_samples := by
  rw [pceOlsObjective_def]
  exact ProbabilityTheory.isMinOn_olsObjective_iff_normalEq
    (pceDesignMatrix ξ_samples p) y_samples c

/-- Under full column rank (`IsUnit (gramMatrix (pceDesignMatrix ξ_samples p)).det`),
`pceOlsCoeffs ξ_samples y_samples p` is the unique global minimizer of the empirical PCE OLS
objective. -/
theorem isMinOn_pceOlsObjective_iff_eq_pceOlsCoeffs {N d : ℕ}
    (ξ_samples : Fin N → Fin d → ℝ) (y_samples : Fin N → ℝ) (p : ℕ)
    (hfull : IsUnit (ProbabilityTheory.gramMatrix (pceDesignMatrix ξ_samples p)).det)
    (c : pceIndexSet d p → ℝ) :
    IsMinOn (pceOlsObjective ξ_samples y_samples p) Set.univ c ↔
      c = pceOlsCoeffs ξ_samples y_samples p := by
  rw [pceOlsObjective_def, pceOlsCoeffs_def]
  exact ProbabilityTheory.isMinOn_olsObjective_iff_eq_multipleOlsEstimate hfull y_samples c

/-- Global optimality of `pceOlsCoeffs` under full column rank. -/
theorem pceOlsObjective_pceOlsCoeffs_le {N d : ℕ} (ξ_samples : Fin N → Fin d → ℝ)
    (y_samples : Fin N → ℝ) (p : ℕ)
    (hfull : IsUnit (ProbabilityTheory.gramMatrix (pceDesignMatrix ξ_samples p)).det)
    (c : pceIndexSet d p → ℝ) :
    pceOlsObjective ξ_samples y_samples p (pceOlsCoeffs ξ_samples y_samples p) ≤
      pceOlsObjective ξ_samples y_samples p c :=
  (isMinOn_pceOlsObjective_iff_eq_pceOlsCoeffs ξ_samples y_samples p hfull _).mpr rfl
    (Set.mem_univ c)

/-- Exact noiseless recovery: if `y_samples` is generated by a truncated PCE with coefficients `c`
and the design matrix has full column rank, then `pceOlsCoeffs` recovers `c`. -/
theorem pceOlsCoeffs_exact_recovery {N d : ℕ} (ξ_samples : Fin N → Fin d → ℝ) (p : ℕ)
    (hfull : IsUnit (ProbabilityTheory.gramMatrix (pceDesignMatrix ξ_samples p)).det)
    (c : pceIndexSet d p → ℝ) :
    pceOlsCoeffs ξ_samples
      (fun i ↦ ∑ α : pceIndexSet d p, c α * normHermiteFun α.1 (ξ_samples i)) p = c := by
  have hy : (fun i ↦ ∑ α : pceIndexSet d p, c α * normHermiteFun α.1 (ξ_samples i)) =
      pceDesignMatrix ξ_samples p *ᵥ c := by
    ext i
    simp only [Matrix.mulVec, dotProduct, pceDesignMatrix_apply]
    exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
  rw [hy, pceOlsCoeffs_def]
  exact ProbabilityTheory.multipleOlsEstimate_mulVec hfull c

/-- Non-vacuity witness for sampling-based PCE OLS regression (`d = 1`, `p = 1`, `N = 2` samples):
at $\xi^{(0)} = 0$, $\xi^{(1)} = 1$ with noiseless responses $y^{(i)} = 3 + 2\,\xi^{(i)}$, the
PCE design matrix has invertible Gram determinant and `pceOlsCoeffs` uniquely recovers the exact
coefficients $(3, 2)$. -/
theorem pceOls_fin_one_deg_one_witness :
    let ξ : Fin 2 → Fin 1 → ℝ := ![ ![0], ![1] ]
    let c₀ : pceIndexSet 1 1 → ℝ := fun α ↦ if α.1 0 = 0 then 3 else 2
    let y : Fin 2 → ℝ := fun i ↦ ∑ α : pceIndexSet 1 1, c₀ α * normHermiteFun α.1 (ξ i)
    IsUnit (ProbabilityTheory.gramMatrix (pceDesignMatrix ξ 1)).det ∧
      pceOlsCoeffs ξ y 1 = c₀ ∧
      (∀ c : pceIndexSet 1 1 → ℝ, IsMinOn (pceOlsObjective ξ y 1) Set.univ c ↔ c = c₀) := by
  intro ξ c₀ y
  have hinj : Function.Injective (pceDesignMatrix ξ 1).mulVec := by
    intro u v huv
    have hmem0 : (fun _ : Fin 1 ↦ (0 : ℕ)) ∈ pceIndexSet 1 1 := by simp [mem_pceIndexSet_iff]
    have hmem1 : (fun _ : Fin 1 ↦ (1 : ℕ)) ∈ pceIndexSet 1 1 := by simp [mem_pceIndexSet_iff]
    let α0 : pceIndexSet 1 1 := ⟨fun _ ↦ 0, hmem0⟩
    let α1 : pceIndexSet 1 1 := ⟨fun _ ↦ 1, hmem1⟩
    have hcases : ∀ α : pceIndexSet 1 1, α = α0 ∨ α = α1 := fun α ↦ by
      have hα := mem_pceIndexSet_iff.mp α.2
      rw [ProbabilityTheory.multiIndexDeg_apply, Fin.sum_univ_one] at hα
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hα with h0 | h1
      · left; ext i; fin_cases i; exact h0
      · right; ext i; fin_cases i; exact h1
    have hval0 : ∀ α : pceIndexSet 1 1, normHermiteFun α.1 (ξ 0) =
        if α.1 0 = 0 then 1 else 0 := fun α ↦ by
      rcases hcases α with rfl | rfl
      · simp [α0, normHermiteFun_apply, ξ]
      · simp [α1, normHermiteFun_apply, ξ]
    have hval1 : ∀ α : pceIndexSet 1 1, normHermiteFun α.1 (ξ 1) = 1 := fun α ↦ by
      rcases hcases α with rfl | rfl
      · simp [α0, normHermiteFun_apply, ξ]
      · simp [α1, normHermiteFun_apply, ξ]
    have hmul0 : ∀ w : pceIndexSet 1 1 → ℝ, (pceDesignMatrix ξ 1 *ᵥ w) 0 = w α0 := fun w ↦ by
      simp only [Matrix.mulVec, dotProduct, pceDesignMatrix_apply, hval0]
      rw [Finset.sum_eq_single α0]
      · simp [α0]
      · intro β _ hne
        have hβ : β.1 0 ≠ 0 := by
          intro h0
          apply hne
          ext i
          fin_cases i
          exact h0
        simp [hβ]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    have hmul1 : ∀ w : pceIndexSet 1 1 → ℝ,
        (pceDesignMatrix ξ 1 *ᵥ w) 1 = w α0 + w α1 := fun w ↦ by
      simp only [Matrix.mulVec, dotProduct, pceDesignMatrix_apply, hval1, one_mul]
      have huniv : (Finset.univ : Finset (pceIndexSet 1 1)) = {α0, α1} := by
        ext α
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        exact hcases α
      have hne : α0 ≠ α1 := by
        intro h
        have h0 := congrFun (congrArg Subtype.val h) 0
        norm_num [α0, α1] at h0
      rw [huniv, Finset.sum_pair hne]
    have heq0 : u α0 = v α0 := by
      rw [← hmul0 u, ← hmul0 v, huv]
    have heq1 : u α1 = v α1 := by
      have h12 := congrFun huv 1
      rw [hmul1 u, hmul1 v, heq0] at h12
      exact add_left_cancel h12
    ext α
    rcases hcases α with rfl | rfl
    · exact heq0
    · exact heq1
  have hfull : IsUnit (ProbabilityTheory.gramMatrix (pceDesignMatrix ξ 1)).det :=
    (ProbabilityTheory.isUnit_det_gramMatrix_iff_injective (pceDesignMatrix ξ 1)).mpr hinj
  have hrec : pceOlsCoeffs ξ y 1 = c₀ := pceOlsCoeffs_exact_recovery ξ 1 hfull c₀
  refine ⟨hfull, hrec, fun c ↦ ?_⟩
  rw [isMinOn_pceOlsObjective_iff_eq_pceOlsCoeffs ξ y 1 hfull c, hrec]

end SamplingOLS

end Papers.arxiv_2211_13420
