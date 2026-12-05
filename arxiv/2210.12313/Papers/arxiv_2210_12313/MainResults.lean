module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. A. Alexeev and A. A. Khartov,
   "A criterion and a Cramér–Wold device for quasi-infinite divisibility for discrete
   multivariate probability laws", arXiv:2210.12313, https://arxiv.org/abs/2210.12313
   (Electronic Journal of Probability, 2023; DOI: 10.1214/23-ejp1032). Original paper
   copyright (c) 2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12313.CoordModule
public import Papers.arxiv_2210_12313.DiscreteLaw

import Papers.arxiv_2210_12313.AlmostPeriodicLevy

/-!
# Quasi-Infinite Divisibility Criterion and Cramér–Wold Devices for Discrete Multivariate Laws

Formalizes Section 2 (`Main results`) and its proofs in Section 4 (pp. 2–3 and 7–10, lines
149–191 and 496–642) of Alexeev and Khartov (`arXiv:2210.12313`), together with the $\mathbb{Z}^d$
lattice specializations in Section 1 (Theorems 1 and 2 of Berger–Lindner, lines 131–141) and
intended-domain separation witnesses on $\mathbb{R}^2$.

1. **Quasi-infinite divisibility criterion and discrete Lévy representation (`\label{th_Repr}`,
   `\eqref{discr_Levy}`)**: a discrete probability measure $\mu$ on $\mathbb{R}^d$ with atom
   support $X = \{x \in \mathbb{R}^d \mid \mu(\{x\}) \ne 0\}$ is quasi-infinitely divisible if and
   only if $\inf_{t \in \mathbb{R}^d} |\widehat{\mu}(t)| > 0$, if and only if
   $\widehat{\mu}(t) = \exp\bigl(i\langle t, \gamma \rangle +
   \sum_{u \in \langle X \rangle \setminus \{0\}} \lambda_u (e^{i\langle t, u\rangle} - 1)\bigr)$
   with $\gamma \in \langle X \rangle$, $\lambda_u \in \mathbb{R}$,
   and $\sum_u |\lambda_u| < \infty$;
   moreover $\mu$ is infinitely divisible if and only if $\lambda_u \ge 0$ for all $u$
   (`Papers.arxiv_2210_12313.isQuasiInfinitelyDivisible_iff_pos_iInf_norm`,
   `Papers.arxiv_2210_12313.exists_coordZSpan_levy_of_pos_iInf_charFun`,
   `Papers.arxiv_2210_12313.exists_coordZSpan_levy_of_isQuasiInfinitelyDivisible`,
   `Papers.arxiv_2210_12313.isQuasiInfinitelyDivisible_iff_exists_coordZSpan_levy`,
   `Papers.arxiv_2210_12313.isInfinitelyDivisible_iff_exists_nonneg_coordZSpan_levy`),
   with sequence-indexed forms for `discreteLaw x p` and $\mathbb{Z}^d$ lattice corollaries.
2. **Cramér–Wold devices for quasi-infinite and infinite divisibility**: a discrete probability
measure $\mu$ (or discrete random vector $\xi$) on
   $\mathbb{R}^d$ is quasi-infinitely divisible (respectively infinitely divisible) if and only if
   every one-dimensional linear projection $\langle c, \xi \rangle$ ($c \in \mathbb{R}^d$) is
   quasi-infinitely divisible (respectively infinitely divisible)
   (`Papers.arxiv_2210_12313.isQuasiInfinitelyDivisible_iff_forall_map_inner`,
   `Papers.arxiv_2210_12313.isInfinitelyDivisible_iff_forall_map_inner`,
   `Papers.arxiv_2210_12313.isQuasiInfinitelyDivisible_map_iff_forall_inner`,
   `Papers.arxiv_2210_12313.isInfinitelyDivisible_map_iff_forall_inner`).
3. **Intended-domain non-vacuity and separation witnesses on $\mathbb{R}^2$**: exhibits a
   non-lattice discrete probability measure $\frac{2}{3}\delta_{(0,0)} +
   \frac{1}{3}\delta_{(1/2, 1/3)}$ on $\mathbb{R}^2$ that is quasi-infinitely divisible (with all
   1D projections quasi-infinitely divisible) yet not infinitely divisible, alongside the
   non-quasi-infinitely-divisible law $\frac{1}{2}\delta_{(0,0)} + \frac{1}{2}\delta_{(1/2, 1/3)}$.

## Main declarations

* `Papers.arxiv_2210_12313.exists_coordZSpan_levy_of_pos_iInf_charFun`,
  `Papers.arxiv_2210_12313.isQuasiInfinitelyDivisible_iff_pos_iInf_norm`,
  `Papers.arxiv_2210_12313.exists_coordZSpan_levy_of_isQuasiInfinitelyDivisible`,
  `Papers.arxiv_2210_12313.isQuasiInfinitelyDivisible_iff_exists_coordZSpan_levy`,
  `Papers.arxiv_2210_12313.isInfinitelyDivisible_iff_exists_nonneg_coordZSpan_levy`: discrete
  quasi-infinite and infinite divisibility criterion and $\langle X \rangle$-supported Lévy
  representation.
* `Papers.arxiv_2210_12313.isQuasiInfinitelyDivisible_discreteLaw_iff_pos_iInf_norm`,
  `Papers.arxiv_2210_12313.exists_coordZSpan_levy_discreteLaw_of_pos_iInf_norm`: sequence-indexed
  `discreteLaw x p` formulations matching `\eqref{main_rep}` and `\eqref{ch_fun}`.
* `Papers.arxiv_2210_12313.isQuasiInfinitelyDivisible_iff_forall_charFun_ne_zero_of_intVec`,
  `Papers.arxiv_2210_12313.exists_intVec_levy_of_isQuasiInfinitelyDivisible`: $\mathbb{Z}^d$
  lattice specialization (`\label{th_QIZ}`, `\eqref{th_QIZ_repr}`).
* `Papers.arxiv_2210_12313.isQuasiInfinitelyDivisible_iff_forall_map_inner`,
  `Papers.arxiv_2210_12313.isQuasiInfinitelyDivisible_iff_forall_projLawEuclidOne`,
  `Papers.arxiv_2210_12313.isInfinitelyDivisible_iff_forall_map_inner`,
  `Papers.arxiv_2210_12313.isInfinitelyDivisible_iff_forall_projLawEuclidOne`,
  `Papers.arxiv_2210_12313.isQuasiInfinitelyDivisible_map_iff_forall_inner`,
  `Papers.arxiv_2210_12313.isInfinitelyDivisible_map_iff_forall_inner`,
  `Papers.arxiv_2210_12313.isQuasiInfinitelyDivisible_discreteLaw_iff_forall_map_inner`,
  `Papers.arxiv_2210_12313.isInfinitelyDivisible_discreteLaw_iff_forall_map_inner`: Cramér–Wold
  devices for quasi-infinite and infinite divisibility.
* `Papers.arxiv_2210_12313.isInfinitelyDivisible_iff_forall_map_inner_of_intVec`,
  `Papers.arxiv_2210_12313.isInfinitelyDivisible_map_iff_forall_inner_of_intVec`: $\mathbb{Z}^d$
  lattice Cramér–Wold device.
* `Papers.arxiv_2210_12313.nonLatticePoint2D`, `Papers.arxiv_2210_12313.twoThirdsOneThird2D`,
  `Papers.arxiv_2210_12313.symmBernoulli2D`,
  `Papers.arxiv_2210_12313.isDiscreteProbabilityMeasure_twoThirdsOneThird2D`,
  `Papers.arxiv_2210_12313.nonLatticePoint2D_notMem_range_intVec`,
  `Papers.arxiv_2210_12313.isQuasiInfinitelyDivisible_twoThirdsOneThird2D`,
  `Papers.arxiv_2210_12313.forall_map_inner_isQuasiInfinitelyDivisible_twoThirdsOneThird2D`,
  `Papers.arxiv_2210_12313.not_isInfinitelyDivisible_twoThirdsOneThird2D`,
  `Papers.arxiv_2210_12313.not_isQuasiInfinitelyDivisible_symmBernoulli2D`: intended-domain
  witnesses on $\mathbb{R}^2$.

## Source correspondence

* `main.tex` (`arXiv:2210.12313`):
  * Section 1 (`\label{th_QIZ}`, `\eqref{th_QIZ_repr}`, lines 131–137) and Section 2 (line 182):
    `isQuasiInfinitelyDivisible_iff_forall_charFun_ne_zero_of_intVec`,
    `exists_intVec_levy_of_isQuasiInfinitelyDivisible`.
  * Section 1 (`\label{th:Cr-W}`, lines 139–141) and Section 2 (line 190):
    `isInfinitelyDivisible_iff_forall_map_inner_of_intVec`,
    `isInfinitelyDivisible_map_iff_forall_inner_of_intVec`.
  * Section 2 (`\label{th_Repr}`, `\eqref{discr_Levy}`, lines 167–181) and Section 4 (line 496):
    `exists_coordZSpan_levy_of_pos_iInf_charFun`,
    `isQuasiInfinitelyDivisible_iff_pos_iInf_norm`,
    `exists_coordZSpan_levy_of_isQuasiInfinitelyDivisible`,
    `isQuasiInfinitelyDivisible_iff_exists_coordZSpan_levy`,
    `isInfinitelyDivisible_iff_exists_nonneg_coordZSpan_levy`,
    `isQuasiInfinitelyDivisible_discreteLaw_iff_pos_iInf_norm`,
    `exists_coordZSpan_levy_discreteLaw_of_pos_iInf_norm`.
  * Section 2 (`\label{th:Cramer-Wold_QID}`, lines 186–188) and Section 4 (lines 498–642):
    `isQuasiInfinitelyDivisible_iff_forall_map_inner`,
    `isQuasiInfinitelyDivisible_iff_forall_projLawEuclidOne`,
    `isInfinitelyDivisible_iff_forall_map_inner`,
    `isInfinitelyDivisible_iff_forall_projLawEuclidOne`,
    `isQuasiInfinitelyDivisible_map_iff_forall_inner`,
    `isInfinitelyDivisible_map_iff_forall_inner`,
    `isQuasiInfinitelyDivisible_discreteLaw_iff_forall_map_inner`,
    `isInfinitelyDivisible_discreteLaw_iff_forall_map_inner`.

## Formalization Notes

None (the proof-step refinement replacing countable coordinate $\mathbb{Z}$-bases with countable
coordinate $\mathbb{Q}$-spans in the proof of `\label{th:Cramer-Wold_QID}` is documented in
`Papers/arxiv_2210_12313/CoordModule.lean` and `README.md#formalization-notes`).
-/

@[expose] public section
noncomputable section

open DiscreteConvolution Filter MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2210_12313

/-! ### 1. Quasi-infinite divisibility criterion and discrete Lévy representation -/

section DiscreteQIDCriterion

variable {d : ℕ}

private abbrev nonzeroCoordZSpanSupport (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {u | u ∈ coordZSpan (atomSupport μ) ∧ u ≠ 0}

private lemma countable_nonzeroCoordZSpanSupport
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsDiscreteProbabilityMeasure μ) :
    (nonzeroCoordZSpanSupport μ).Countable :=
  (countable_coordZSpan (countable_atomSupport hμ)).mono fun _ hu ↦ hu.1

private lemma zero_notMem_nonzeroCoordZSpanSupport
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    (0 : EuclideanSpace ℝ (Fin d)) ∉ nonzeroCoordZSpanSupport μ :=
  fun hu ↦ hu.2 rfl

/-- **Discrete Lévy representation for separated-from-zero characteristic functions**
(`arXiv:2210.12313`, Theorem 1, `\eqref{discr_Levy}`): if $\mu$ is a discrete probability measure on
$\mathbb{R}^d$ with atom support $X = \{x \in \mathbb{R}^d \mid \mu(\{x\}) \ne 0\}$ and
$\inf_{t \in \mathbb{R}^d} |\widehat{\mu}(t)| > 0$, then there exist $\gamma \in \langle X \rangle$
and real weights $\lambda_u \in \mathbb{R}$ ($u \in \langle X \rangle \setminus \{0\}$) with
$\sum_{u \in \langle X \rangle \setminus \{0\}} |\lambda_u| < \infty$ such that
$\widehat{\mu}(t) = \exp\bigl(i\langle t, \gamma \rangle +
\sum_{u \in \langle X \rangle \setminus \{0\}} \lambda_u (e^{i\langle t, u\rangle} - 1)\bigr)$
for all $t \in \mathbb{R}^d$. -/
theorem exists_coordZSpan_levy_of_pos_iInf_charFun
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsDiscreteProbabilityMeasure μ)
    (hinf : 0 < ⨅ t : EuclideanSpace ℝ (Fin d), ‖charFun μ t‖) :
    ∃ (γ : EuclideanSpace ℝ (Fin d))
      (lam : {u : EuclideanSpace ℝ (Fin d) //
        u ∈ coordZSpan (atomSupport μ) ∧ u ≠ 0} → ℝ),
      γ ∈ coordZSpan (atomSupport μ) ∧
      Summable (fun u ↦ |lam u|) ∧
      ∀ t : EuclideanSpace ℝ (Fin d),
        charFun μ t = Complex.exp (Complex.I * (⟪t, γ⟫_ℝ : ℂ) +
          ∑' u : {u : EuclideanSpace ℝ (Fin d) //
            u ∈ coordZSpan (atomSupport μ) ∧ u ≠ 0},
            (lam u : ℂ) * (Complex.exp (Complex.I * (⟪t, u.1⟫_ℝ : ℂ)) - 1)) := by
  have := hμ.isProbabilityMeasure
  obtain ⟨γ, w, hγ, hw_sum, hrep⟩ :=
    exists_coordZSpan_levy_of_pos_iInf (atomSupport μ)
      (nonempty_atomSupport hμ) (countable_atomSupport hμ)
      (fun x : atomSupport μ ↦ (μ.real {x.1} : ℂ))
      (summable_norm_measureReal_atomSupport hμ)
      (pos_tsum_norm_measureReal_atomSupport hμ)
      (charFun_eq_tsum_atomSupport hμ) (by simp [charFun_zero]) hinf
  have hre := ofReal_re_eq_of_charFun_eq_exp_tsum
    (countable_nonzeroCoordZSpanSupport hμ) (zero_notMem_nonzeroCoordZSpanSupport μ) hw_sum hrep
  refine ⟨γ, fun u ↦ (w u).re, hγ, ?_, fun t ↦ ?_⟩
  · refine hw_sum.congr fun u ↦ ?_
    have hu := congrArg norm (hre u)
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hu.symm
  · rw [hrep t]
    congr 2
    exact tsum_congr fun u ↦ by rw [hre u]

/-- **Quasi-infinite divisibility criterion for discrete multivariate probability laws**
(`arXiv:2210.12313`, Theorem 1, `(a) ↔ (b)`): a discrete probability measure $\mu$ on
$\mathbb{R}^d$ is quasi-infinitely divisible if and only if
$\inf_{t \in \mathbb{R}^d} |\widehat{\mu}(t)| > 0$. -/
theorem isQuasiInfinitelyDivisible_iff_pos_iInf_norm
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsDiscreteProbabilityMeasure μ) :
    IsQuasiInfinitelyDivisibleOn μ ↔ 0 < ⨅ t : EuclideanSpace ℝ (Fin d), ‖charFun μ t‖ := by
  have := hμ.isProbabilityMeasure
  constructor
  · intro hqid
    have ha0 : DiscreteConvolution.apFourierEval (atomLpOne hμ) 0 = 1 := by
      simp [apFourierEval_atomLpOne hμ, charFun_zero]
    have hτ : ∀ t : EuclideanSpace ℝ (Fin d),
        DiscreteConvolution.apFourierEval (atomLpOne hμ) t =
          Complex.exp
            (quasiLevyExponent (QuasiLevyTriplet.ofQuasiInfinitelyDivisibleOn hqid) t) :=
      fun t ↦
        (apFourierEval_atomLpOne hμ t).trans (charFun_eq_exp_ofQuasiInfinitelyDivisibleOn hqid t)
    have hinf := pos_iInf_norm_of_quasiLevyExponent_of_apFourierEval ha0 hτ
    simpa only [apFourierEval_atomLpOne hμ] using hinf
  · intro hinf
    obtain ⟨γ, lam, -, hlam, hrep⟩ := exists_coordZSpan_levy_of_pos_iInf_charFun hμ hinf
    exact isQuasiInfinitelyDivisible_of_charFun_eq_exp_tsum
      (countable_nonzeroCoordZSpanSupport hμ) (zero_notMem_nonzeroCoordZSpanSupport μ) hlam hrep

/-- Every quasi-infinitely divisible discrete probability measure $\mu$ on $\mathbb{R}^d$ admits
the $\langle \mathrm{atomSupport}(\mu) \rangle$-supported discrete Lévy representation. -/
theorem exists_coordZSpan_levy_of_isQuasiInfinitelyDivisible
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsDiscreteProbabilityMeasure μ)
    (hqid : IsQuasiInfinitelyDivisibleOn μ) :
    ∃ (γ : EuclideanSpace ℝ (Fin d))
      (lam : {u : EuclideanSpace ℝ (Fin d) //
        u ∈ coordZSpan (atomSupport μ) ∧ u ≠ 0} → ℝ),
      γ ∈ coordZSpan (atomSupport μ) ∧
      Summable (fun u ↦ |lam u|) ∧
      ∀ t : EuclideanSpace ℝ (Fin d),
        charFun μ t = Complex.exp (Complex.I * (⟪t, γ⟫_ℝ : ℂ) +
          ∑' u : {u : EuclideanSpace ℝ (Fin d) //
            u ∈ coordZSpan (atomSupport μ) ∧ u ≠ 0},
            (lam u : ℂ) * (Complex.exp (Complex.I * (⟪t, u.1⟫_ℝ : ℂ)) - 1)) :=
  exists_coordZSpan_levy_of_pos_iInf_charFun hμ
    ((isQuasiInfinitelyDivisible_iff_pos_iInf_norm hμ).mp hqid)

/-- **Equivalence of quasi-infinite divisibility and the discrete Lévy representation**
(`arXiv:2210.12313`, Theorem 1 and Section 2): a discrete probability measure $\mu$ on
$\mathbb{R}^d$ is quasi-infinitely divisible if and only if $\widehat{\mu}$ admits the
$\langle \mathrm{atomSupport}(\mu) \rangle$-supported discrete Lévy representation with real
weights. -/
theorem isQuasiInfinitelyDivisible_iff_exists_coordZSpan_levy
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsDiscreteProbabilityMeasure μ) :
    IsQuasiInfinitelyDivisibleOn μ ↔
      ∃ (γ : EuclideanSpace ℝ (Fin d))
        (lam : {u : EuclideanSpace ℝ (Fin d) //
          u ∈ coordZSpan (atomSupport μ) ∧ u ≠ 0} → ℝ),
        γ ∈ coordZSpan (atomSupport μ) ∧
        Summable (fun u ↦ |lam u|) ∧
        ∀ t : EuclideanSpace ℝ (Fin d),
          charFun μ t = Complex.exp (Complex.I * (⟪t, γ⟫_ℝ : ℂ) +
            ∑' u : {u : EuclideanSpace ℝ (Fin d) //
              u ∈ coordZSpan (atomSupport μ) ∧ u ≠ 0},
              (lam u : ℂ) * (Complex.exp (Complex.I * (⟪t, u.1⟫_ℝ : ℂ)) - 1)) := by
  have := hμ.isProbabilityMeasure
  exact ⟨exists_coordZSpan_levy_of_isQuasiInfinitelyDivisible hμ,
    fun ⟨_, _, _, hlam, hrep⟩ ↦ isQuasiInfinitelyDivisible_of_charFun_eq_exp_tsum
      (countable_nonzeroCoordZSpanSupport hμ) (zero_notMem_nonzeroCoordZSpanSupport μ) hlam hrep⟩

/-- **Characterization of infinite divisibility for discrete multivariate probability laws**
(`arXiv:2210.12313`, Section 2, lines 180–181): a discrete probability measure $\mu$ on
$\mathbb{R}^d$ is infinitely divisible if and only if $\widehat{\mu}$ admits the
$\langle \mathrm{atomSupport}(\mu) \rangle$-supported discrete Lévy representation with
nonnegative weights $\lambda_u \ge 0$ and $\sum_u \lambda_u < \infty$. -/
theorem isInfinitelyDivisible_iff_exists_nonneg_coordZSpan_levy
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsDiscreteProbabilityMeasure μ) :
    IsInfinitelyDivisible μ ↔
      ∃ (γ : EuclideanSpace ℝ (Fin d))
        (lam : {u : EuclideanSpace ℝ (Fin d) //
          u ∈ coordZSpan (atomSupport μ) ∧ u ≠ 0} → ℝ),
        γ ∈ coordZSpan (atomSupport μ) ∧
        (∀ u, 0 ≤ lam u) ∧
        Summable lam ∧
        ∀ t : EuclideanSpace ℝ (Fin d),
          charFun μ t = Complex.exp (Complex.I * (⟪t, γ⟫_ℝ : ℂ) +
            ∑' u : {u : EuclideanSpace ℝ (Fin d) //
              u ∈ coordZSpan (atomSupport μ) ∧ u ≠ 0},
              (lam u : ℂ) * (Complex.exp (Complex.I * (⟪t, u.1⟫_ℝ : ℂ)) - 1)) := by
  have := hμ.isProbabilityMeasure
  let S := nonzeroCoordZSpanSupport μ
  have hSc := countable_nonzeroCoordZSpanSupport hμ
  have hS0 := zero_notMem_nonzeroCoordZSpanSupport μ
  constructor
  · intro hid
    obtain ⟨γ, lam, hγ, hlam_abs, hrep⟩ :=
      exists_coordZSpan_levy_of_isQuasiInfinitelyDivisible hμ hid.isQuasiInfinitelyDivisibleOn
    have hnn : ∀ u : S, 0 ≤ lam u :=
      (isInfinitelyDivisible_iff_nonneg_of_charFun_eq_exp_tsum hSc hS0 hlam_abs hrep).mp hid
    have hlam_sum : Summable lam := (funext fun u ↦ (abs_of_nonneg (hnn u)).symm) ▸ hlam_abs
    exact ⟨γ, lam, hγ, hnn, hlam_sum, hrep⟩
  · rintro ⟨γ, lam, -, hnn, hlam_sum, hrep⟩
    have hlam_abs : Summable fun u : S ↦ |lam u| :=
      hlam_sum.congr fun u ↦ (abs_of_nonneg (hnn u)).symm
    exact (isInfinitelyDivisible_iff_nonneg_of_charFun_eq_exp_tsum hSc hS0 hlam_abs hrep).mpr hnn

/-- Sequence-indexed formulation of `isQuasiInfinitelyDivisible_iff_pos_iInf_norm` for
`discreteLaw x p` (`arXiv:2210.12313`, Theorem 1, `\eqref{main_rep}`, `\eqref{ch_fun}`). -/
theorem isQuasiInfinitelyDivisible_discreteLaw_iff_pos_iInf_norm
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {p : ℕ → ℝ}
    (hx : Function.Injective x) (hp_nonneg : ∀ k : ℕ, 0 ≤ p k) (hp_sum : HasSum p 1) :
    IsQuasiInfinitelyDivisibleOn (discreteLaw x p) ↔
      0 < ⨅ t : EuclideanSpace ℝ (Fin d), ‖charFun (discreteLaw x p) t‖ :=
  isQuasiInfinitelyDivisible_iff_pos_iInf_norm
    (isDiscreteProbabilityMeasure_discreteLaw hx hp_nonneg hp_sum)

/-- Sequence-indexed formulation of `exists_coordZSpan_levy_of_pos_iInf_charFun` for
`discreteLaw x p`, explicitly exposing $X = \{x_k \mid p_k > 0\} \ne \emptyset$ and the
representation `\eqref{discr_Levy}` (`arXiv:2210.12313`, Theorem 1). -/
theorem exists_coordZSpan_levy_discreteLaw_of_pos_iInf_norm
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {p : ℕ → ℝ}
    (hx : Function.Injective x) (hp_nonneg : ∀ k : ℕ, 0 ≤ p k) (hp_sum : HasSum p 1)
    (hinf : 0 < ⨅ t : EuclideanSpace ℝ (Fin d), ‖charFun (discreteLaw x p) t‖) :
    let X : Set (EuclideanSpace ℝ (Fin d)) := {z | ∃ k : ℕ, z = x k ∧ 0 < p k}
    X.Nonempty ∧
      ∃ (γ : EuclideanSpace ℝ (Fin d))
        (lam : {u : EuclideanSpace ℝ (Fin d) //
          u ∈ coordZSpan X ∧ u ≠ 0} → ℝ),
        γ ∈ coordZSpan X ∧
        Summable (fun u ↦ |lam u|) ∧
        ∀ t : EuclideanSpace ℝ (Fin d),
          charFun (discreteLaw x p) t = Complex.exp (Complex.I * (⟪t, γ⟫_ℝ : ℂ) +
            ∑' u : {u : EuclideanSpace ℝ (Fin d) //
              u ∈ coordZSpan X ∧ u ≠ 0},
              (lam u : ℂ) * (Complex.exp (Complex.I * (⟪t, u.1⟫_ℝ : ℂ)) - 1)) := by
  have hdisc := isDiscreteProbabilityMeasure_discreteLaw hx hp_nonneg hp_sum
  have hX_eq : atomSupport (discreteLaw x p) = {z | ∃ k : ℕ, z = x k ∧ 0 < p k} :=
    atomSupport_discreteLaw hx hp_nonneg hp_sum
  have hne : ({z | ∃ k : ℕ, z = x k ∧ 0 < p k} : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
    hX_eq ▸ nonempty_atomSupport hdisc
  have hrep := exists_coordZSpan_levy_of_pos_iInf_charFun hdisc hinf
  rw [hX_eq] at hrep
  exact ⟨hne, hrep⟩

/-- **Berger–Lindner $\mathbb{Z}^d$ quasi-infinite divisibility criterion** (`arXiv:2210.12313`,
Theorem 1 of Section 1): a probability measure $\mu$ on $\mathbb{R}^d$
concentrated on $\mathbb{Z}^d$ is quasi-infinitely divisible if and only if
$\widehat{\mu}(t) \ne 0$ for all $t \in \mathbb{R}^d$. -/
theorem isQuasiInfinitelyDivisible_iff_forall_charFun_ne_zero_of_intVec
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : μ (Set.range (DiscreteConvolution.intVec (d := d)))ᶜ = 0) :
    IsQuasiInfinitelyDivisibleOn μ ↔ ∀ t : EuclideanSpace ℝ (Fin d), charFun μ t ≠ 0 :=
  (isQuasiInfinitelyDivisible_iff_pos_iInf_norm
    (isDiscreteProbabilityMeasure_of_compl_range_intVec_null hμ)).trans
    (forall_charFun_ne_zero_iff_pos_iInf_norm hμ).symm

/-- **Berger–Lindner $\mathbb{Z}^d$ discrete Lévy representation** (`arXiv:2210.12313`,
Theorem 1 of Section 1, `\eqref{th_QIZ_repr}`): every quasi-infinitely divisible probability measure
$\mu$ on $\mathbb{R}^d$ concentrated on $\mathbb{Z}^d$ satisfies
$\widehat{\mu}(t) = \exp\bigl(i\langle t, \gamma \rangle +
\sum_{k \in \mathbb{Z}^d \setminus \{0\}} \lambda_k (e^{i\langle t, k\rangle} - 1)\bigr)$
with $\gamma \in \mathbb{Z}^d$, $\lambda_k \in \mathbb{R}$, and $\sum_k |\lambda_k| < \infty$. -/
theorem exists_intVec_levy_of_isQuasiInfinitelyDivisible
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : μ (Set.range (DiscreteConvolution.intVec (d := d)))ᶜ = 0)
    (hqid : IsQuasiInfinitelyDivisibleOn μ) :
    ∃ (γ : Fin d → ℤ) (lam : {k : Fin d → ℤ // k ≠ 0} → ℝ),
      Summable (fun k ↦ |lam k|) ∧
      ∀ t : EuclideanSpace ℝ (Fin d),
        charFun μ t = Complex.exp (Complex.I * (⟪t, DiscreteConvolution.intVec γ⟫_ℝ : ℂ) +
          ∑' k : {k : Fin d → ℤ // k ≠ 0},
            (lam k : ℂ) *
              (Complex.exp (Complex.I * (⟪t, DiscreteConvolution.intVec k.1⟫_ℝ : ℂ)) - 1)) := by
  classical
  have hdisc := isDiscreteProbabilityMeasure_of_compl_range_intVec_null hμ
  obtain ⟨γ₀, lam₀, hγ₀, hlam₀_sum, hrep⟩ :=
    exists_coordZSpan_levy_of_isQuasiInfinitelyDivisible hdisc hqid
  have hsub : coordZSpan (atomSupport μ) ⊆
      Set.range (DiscreteConvolution.intVec (d := d)) :=
    (coordZSpan_mono (atomSupport_subset_range_intVec hμ)).trans
      coordZSpan_range_intVec.subset
  obtain ⟨γ, rfl⟩ := hsub hγ₀
  let U := {u : EuclideanSpace ℝ (Fin d) //
    u ∈ coordZSpan (atomSupport μ) ∧ u ≠ 0}
  let K := {k : Fin d → ℤ // k ≠ 0}
  have hex_k : ∀ u : U, ∃ k : K, DiscreteConvolution.intVec k.1 = u.1 := fun u ↦ by
    obtain ⟨k, hk⟩ := hsub u.2.1
    refine ⟨⟨k, fun hk0 ↦ u.2.2 ?_⟩, hk⟩
    rw [← hk, hk0, DiscreteConvolution.intVec_zero]
  let incl : U → K := fun u ↦ (hex_k u).choose
  have hincl_apply : ∀ u : U, DiscreteConvolution.intVec (incl u).1 = u.1 :=
    fun u ↦ (hex_k u).choose_spec
  have hincl_inj : Function.Injective incl := fun u₁ u₂ hEq ↦ by
    apply Subtype.ext
    rw [← hincl_apply u₁, ← hincl_apply u₂, hEq]
  let lam : K → ℝ := Function.extend incl lam₀ 0
  have hlam_abs : (fun k : K ↦ |lam k|) = Function.extend incl (fun u : U ↦ |lam₀ u|) 0 := by
    ext k
    dsimp only [lam]
    by_cases hk : ∃ u : U, incl u = k
    · obtain ⟨u, rfl⟩ := hk
      rw [hincl_inj.extend_apply, hincl_inj.extend_apply]
    · rw [Function.extend_apply' _ _ _ hk, Function.extend_apply' _ _ _ hk,
        Pi.zero_apply, abs_zero]
  have hlam_sum : Summable fun k : K ↦ |lam k| :=
    hlam_abs ▸ (summable_extend_zero hincl_inj).mpr hlam₀_sum
  refine ⟨γ, lam, hlam_sum, fun t ↦ ?_⟩
  rw [hrep t]
  congr 2
  have hterm_sum : Summable fun k : K ↦
      (lam k : ℂ) * (Complex.exp (Complex.I * (⟪t, DiscreteConvolution.intVec k.1⟫_ℝ : ℂ)) - 1) :=
    Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (by rw [Complex.norm_exp_I_mul_ofReal, norm_one]; norm_num))
        (abs_nonneg _)) (hlam_sum.mul_right 2)
  refine (tsum_congr fun u ↦ ?_).trans (((hincl_inj.hasSum_iff ?_).mpr hterm_sum.hasSum).tsum_eq)
  · simp only [Function.comp_apply, lam, hincl_inj.extend_apply, hincl_apply]
  · intro k hk
    rw [show lam k = 0 from Function.extend_apply' _ _ _ fun ⟨u, hu⟩ ↦ hk ⟨u, hu⟩,
      Complex.ofReal_zero, zero_mul]

end DiscreteQIDCriterion

/-! ### 2. Cramér–Wold devices for quasi-infinite and infinite divisibility -/

section CramerWoldDevices

variable {d : ℕ}

private lemma mem_span_rat_of_mem_span_int {S : Set ℝ} {x : ℝ}
    (hx : x ∈ Submodule.span ℤ S) : x ∈ Submodule.span ℚ S := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
  | smul z y _ ih =>
    have hcast : z • y = (z : ℚ) • y := by rw [zsmul_eq_mul, Rat.smul_def, Rat.cast_intCast]
    rw [hcast]
    exact Submodule.smul_mem _ (z : ℚ) ih

private lemma norm_exp_I_mul_sub_exp_I_mul_le (α β : ℝ) (k : ℤ) :
    ‖Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ))‖ ≤
      |α - β - 2 * Real.pi * (k : ℝ)| := by
  let θ : ℝ := α - β - 2 * Real.pi * (k : ℝ)
  have hper : Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
    Complex.exp_int_mul_two_pi_mul_I k
  have hfac : Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ)) =
      Complex.exp (Complex.I * (β : ℂ)) * (Complex.exp (Complex.I * (θ : ℂ)) - 1) := by
    rw [mul_sub_one, ← Complex.exp_add]
    congr 1
    have hexp_eq : Complex.I * (β : ℂ) + Complex.I * (θ : ℂ) =
        Complex.I * (α : ℂ) - (k : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp only [θ]
      push_cast
      ring
    rw [hexp_eq, Complex.exp_sub, hper, div_one]
  rw [hfac, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two).trans_eq ?_
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]
  ring

private lemma pos_iInf_norm_of_forall_proj_qid
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsDiscreteProbabilityMeasure μ)
    (hc_qid : ∀ c : EuclideanSpace ℝ (Fin d),
      IsQuasiInfinitelyDivisibleOn (μ.map fun x ↦ ⟪c, x⟫_ℝ)) :
    0 < ⨅ t : EuclideanSpace ℝ (Fin d), ‖charFun μ t‖ := by
  have := hμ.isProbabilityMeasure
  obtain ⟨c, -, hc_ind⟩ :=
    exists_cramerWold_direction_of_countable (countable_atomSupport hμ)
  have h1_qid : IsQuasiInfinitelyDivisibleOn (projLawEuclidOne μ c) :=
    isQuasiInfinitelyDivisible_projLawEuclidOne_iff.mpr (hc_qid c)
  have h1_disc : IsDiscreteProbabilityMeasure (projLawEuclidOne μ c) :=
    isDiscreteProbabilityMeasure_projLawEuclidOne hμ c
  obtain ⟨μc, hμc_pos, hμc_le⟩ :=
    (pos_iInf_norm_iff _).mp ((isQuasiInfinitelyDivisible_iff_pos_iInf_norm h1_disc).mp h1_qid)
  have hline_le : ∀ s : ℝ, μc ≤ ‖charFun μ (s • c)‖ := fun s ↦ by
    have h1 := hμc_le (realToEuclidOne s)
    rw [charFun_projLawEuclidOne, realToEuclidOne_apply] at h1
    exact h1
  refine (pos_iInf_norm_iff (charFun μ)).mpr ⟨μc, hμc_pos, fun t ↦ ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let ε' : ℝ := ε / 3
  have hε' : 0 < ε' := by positivity
  have hsum_real : Summable fun x : atomSupport μ ↦ μ.real {x.1} :=
    summable_measureReal_atomSupport hμ
  obtain ⟨F, hF⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hsum_real.hasSum ε' hε')
  have hF_dist := hF F le_rfl
  have htail_lt : (∑' x : {x : atomSupport μ // x ∉ F}, μ.real {x.1.1}) < ε' := by
    have hsplit := hsum_real.sum_add_tsum_subtype_compl F
    have htail_nn : 0 ≤ ∑' x : {x : atomSupport μ // x ∉ F}, μ.real {x.1.1} :=
      tsum_nonneg fun _ ↦ measureReal_nonneg
    rw [Real.dist_eq, abs_of_nonpos (by linarith)] at hF_dist
    linarith
  let g : EuclideanSpace ℝ (Fin d) → atomSupport μ → ℂ := fun s x ↦
    (μ.real {x.1} : ℂ) * Complex.exp (Complex.I * (⟪s, x.1⟫_ℝ : ℂ))
  have hg_sum : ∀ s : EuclideanSpace ℝ (Fin d), Summable (g s) := fun s ↦
    Summable.of_norm <| by
      simpa only [g, norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg,
        Complex.norm_exp_I_mul_ofReal, mul_one] using hsum_real
  have htail_bound : ∀ s : EuclideanSpace ℝ (Fin d),
      ‖charFun μ s - ∑ x ∈ F, g s x‖ ≤ ε' := fun s ↦ by
    rw [charFun_eq_tsum_atomSupport hμ s, ← (hg_sum s).sum_add_tsum_subtype_compl F,
      add_sub_cancel_left]
    refine ((norm_tsum_le_tsum_norm ((hg_sum s).subtype _).norm).trans ?_).trans htail_lt.le
    refine ((hg_sum s).subtype _).norm.tsum_le_tsum (fun x ↦ ?_) (hsum_real.subtype _)
    simp only [Function.comp_apply, g, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg measureReal_nonneg, Complex.norm_exp_I_mul_ofReal, mul_one, le_refl]
  let YF : Set (EuclideanSpace ℝ (Fin d)) :=
    (fun x : atomSupport μ ↦ x.1) '' (F : Set (atomSupport μ))
  have hYF_fin : YF.Finite := F.finite_toSet.image _
  have hYF_sub : YF ⊆ atomSupport μ := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  obtain ⟨m, β, hβ_li, -, hβ_span, hβ_repr⟩ :=
    exists_coord_int_basis_of_finite hYF_fin
  have hβ_mem : ∀ (j : Fin d) (l : Fin (m j)),
      β j l ∈ Submodule.span ℚ ((fun x : EuclideanSpace ℝ (Fin d) ↦ x j) '' atomSupport μ) := by
    intro j l
    have h1 : β j l ∈ Submodule.span ℤ (Set.range (β j)) := Submodule.subset_span ⟨l, rfl⟩
    rw [hβ_span j] at h1
    exact mem_span_rat_of_mem_span_int (Submodule.span_mono (Set.image_mono hYF_sub) h1)
  have hν_li : LinearIndependent ℤ (fun p : Σ j : Fin d, Fin (m j) ↦ c p.1 * β p.1 p.2) :=
    linearIndependent_int_cramerWold_sigma hc_ind hβ_li hβ_mem
  have hex_z : ∀ (x : F) (j : Fin d), ∃ z : Fin (m j) → ℤ,
      x.1.1 j = ∑ l : Fin (m j), (z l : ℝ) * β j l := fun x j ↦
    hβ_repr x.1.1 ⟨x.1, x.2, rfl⟩ j
  choose z hz using hex_z
  let B : ℝ := 1 + ∑ x ∈ F.attach, ∑ j : Fin d, ∑ l : Fin (m j), |(z x j l : ℝ)|
  have hB_pos : 0 < B := by
    have hnonneg : 0 ≤ ∑ x ∈ F.attach, ∑ j : Fin d, ∑ l : Fin (m j), |(z x j l : ℝ)| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  obtain ⟨s₀, n, hkron⟩ := exists_real_kronecker_approx hν_li
    (fun p : Σ j : Fin d, Fin (m j) ↦ β p.1 p.2 * t p.1) (div_pos hε' hB_pos)
  have hfin_diff : ‖∑ x ∈ F, g (s₀ • c) x - ∑ x ∈ F, g t x‖ ≤ ε' := by
    rw [← Finset.sum_attach F (fun x ↦ g (s₀ • c) x), ← Finset.sum_attach F (fun x ↦ g t x),
      ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm_le : ∀ x ∈ F.attach, ‖g (s₀ • c) x - g t x‖ ≤
        (∑ j : Fin d, ∑ l : Fin (m j), |(z x j l : ℝ)|) * (ε' / B) := by
      intro x _
      dsimp only [g]
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]
      have hprob_le : μ.real {x.1.1} ≤ 1 := by
        have hle := measureReal_mono (μ := μ) (Set.subset_univ ({x.1.1}))
        rwa [probReal_univ] at hle
      let kx : ℤ := ∑ j : Fin d, ∑ l : Fin (m j), z x j l * n ⟨j, l⟩
      have hphase_eq : ⟪s₀ • c, x.1.1⟫_ℝ - ⟪t, x.1.1⟫_ℝ - 2 * Real.pi * (kx : ℝ) =
          ∑ j : Fin d, ∑ l : Fin (m j),
            (z x j l : ℝ) * ((c j * β j l) * s₀ - β j l * t j - 2 * Real.pi * (n ⟨j, l⟩ : ℝ)) := by
        rw [real_inner_smul_left, PiLp.inner_apply, PiLp.inner_apply]
        simp only [RCLike.inner_apply, conj_trivial]
        have h1 : s₀ * ∑ j : Fin d, x.1.1 j * c j =
            ∑ j : Fin d, ∑ l : Fin (m j), (z x j l : ℝ) * ((c j * β j l) * s₀) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hz x j, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by ring
        have h2 : ∑ j : Fin d, x.1.1 j * t j =
            ∑ j : Fin d, ∑ l : Fin (m j), (z x j l : ℝ) * (β j l * t j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hz x j, Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ ↦ by ring
        have h3 : 2 * Real.pi * (kx : ℝ) =
            ∑ j : Fin d, ∑ l : Fin (m j), (z x j l : ℝ) * (2 * Real.pi * (n ⟨j, l⟩ : ℝ)) := by
          dsimp only [kx]
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by ring
        rw [h1, h2, h3, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      have habs_le : |⟪s₀ • c, x.1.1⟫_ℝ - ⟪t, x.1.1⟫_ℝ - 2 * Real.pi * (kx : ℝ)| ≤
          (∑ j : Fin d, ∑ l : Fin (m j), |(z x j l : ℝ)|) * (ε' / B) := by
        rw [hphase_eq, Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hkron ⟨j, l⟩).le (abs_nonneg _)
      have hexp_le :=
        (norm_exp_I_mul_sub_exp_I_mul_le ⟪s₀ • c, x.1.1⟫_ℝ ⟪t, x.1.1⟫_ℝ kx).trans habs_le
      have hsum_nn : 0 ≤ (∑ j : Fin d, ∑ l : Fin (m j), |(z x j l : ℝ)|) * (ε' / B) :=
        mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (div_nonneg hε'.le hB_pos.le)
      calc μ.real {x.1.1} *
            ‖Complex.exp (Complex.I * (⟪s₀ • c, x.1.1⟫_ℝ : ℂ)) -
              Complex.exp (Complex.I * (⟪t, x.1.1⟫_ℝ : ℂ))‖
          ≤ 1 * ((∑ j : Fin d, ∑ l : Fin (m j), |(z x j l : ℝ)|) * (ε' / B)) :=
            mul_le_mul hprob_le hexp_le (norm_nonneg _) zero_le_one
        _ = (∑ j : Fin d, ∑ l : Fin (m j), |(z x j l : ℝ)|) * (ε' / B) := one_mul _
    calc ∑ x ∈ F.attach, ‖g (s₀ • c) x - g t x‖
        ≤ ∑ x ∈ F.attach, (∑ j : Fin d, ∑ l : Fin (m j), |(z x j l : ℝ)|) * (ε' / B) :=
          Finset.sum_le_sum hterm_le
      _ = (∑ x ∈ F.attach, ∑ j : Fin d, ∑ l : Fin (m j), |(z x j l : ℝ)|) * (ε' / B) := by
          rw [Finset.sum_mul]
      _ ≤ B * (ε' / B) := by
          refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hε'.le hB_pos.le)
          dsimp only [B]
          linarith
      _ = ε' := mul_div_cancel₀ ε' hB_pos.ne'
  have h1 := norm_add_le (charFun μ (s₀ • c) - ∑ x ∈ F, g (s₀ • c) x) (∑ x ∈ F, g (s₀ • c) x)
  rw [sub_add_cancel] at h1
  have h2 := norm_add_le (∑ x ∈ F, g (s₀ • c) x - ∑ x ∈ F, g t x) (∑ x ∈ F, g t x)
  rw [sub_add_cancel] at h2
  have h3 := norm_add_le (∑ x ∈ F, g t x - charFun μ t) (charFun μ t)
  rw [sub_add_cancel] at h3
  have h3' : ‖∑ x ∈ F, g t x - charFun μ t‖ ≤ ε' := by
    rw [norm_sub_rev]
    exact htail_bound t
  have hline := hline_le s₀
  have htail_sc := htail_bound (s₀ • c)
  dsimp only [ε'] at htail_sc hfin_diff h3'
  linarith

/-- **Cramér–Wold device for quasi-infinite divisibility** (`arXiv:2210.12313`, Theorem 2): a
discrete probability measure $\mu$ on $\mathbb{R}^d$ is quasi-infinitely divisible if and only if
the one-dimensional projected law $\mu \circ \langle c, \cdot \rangle^{-1}$ is quasi-infinitely
divisible for every $c \in \mathbb{R}^d$. -/
theorem isQuasiInfinitelyDivisible_iff_forall_map_inner
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsDiscreteProbabilityMeasure μ) :
    IsQuasiInfinitelyDivisibleOn μ ↔
      ∀ c : EuclideanSpace ℝ (Fin d), IsQuasiInfinitelyDivisibleOn (μ.map fun x ↦ ⟪c, x⟫_ℝ) := by
  constructor
  · intro hqid c
    let Lc : EuclideanSpace ℝ (Fin d) →+ ℝ :=
      AddMonoidHom.mk' (fun x ↦ ⟪c, x⟫_ℝ) (fun x y ↦ inner_add_right c x y)
    have hLc_meas : Measurable (⇑Lc) := (continuous_const.inner continuous_id).measurable
    exact hqid.map Lc hLc_meas
  · intro hc_qid
    exact (isQuasiInfinitelyDivisible_iff_pos_iInf_norm hμ).mpr
      (pos_iInf_norm_of_forall_proj_qid hμ hc_qid)

/-- Euclidean-1D projection form of `isQuasiInfinitelyDivisible_iff_forall_map_inner`. -/
theorem isQuasiInfinitelyDivisible_iff_forall_projLawEuclidOne
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsDiscreteProbabilityMeasure μ) :
    IsQuasiInfinitelyDivisibleOn μ ↔
      ∀ c : EuclideanSpace ℝ (Fin d), IsQuasiInfinitelyDivisibleOn (projLawEuclidOne μ c) :=
  (isQuasiInfinitelyDivisible_iff_forall_map_inner hμ).trans
    (forall_congr' fun _ ↦ isQuasiInfinitelyDivisible_projLawEuclidOne_iff.symm)

/-- **Cramér–Wold device for infinite divisibility** (`arXiv:2210.12313`, Theorem 2): a discrete
probability measure $\mu$ on $\mathbb{R}^d$ is infinitely divisible if and only if the
one-dimensional projected law $\mu \circ \langle c, \cdot \rangle^{-1}$ is infinitely divisible
for every $c \in \mathbb{R}^d$. -/
theorem isInfinitelyDivisible_iff_forall_map_inner
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsDiscreteProbabilityMeasure μ) :
    IsInfinitelyDivisible μ ↔
      ∀ c : EuclideanSpace ℝ (Fin d), IsInfinitelyDivisible (μ.map fun x ↦ ⟪c, x⟫_ℝ) := by
  have := hμ.isProbabilityMeasure
  constructor
  · intro hid c
    let Lc : EuclideanSpace ℝ (Fin d) →+ ℝ :=
      AddMonoidHom.mk' (fun x ↦ ⟪c, x⟫_ℝ) (fun x y ↦ inner_add_right c x y)
    have hLc_meas : Measurable (⇑Lc) := (continuous_const.inner continuous_id).measurable
    exact hid.map Lc hLc_meas
  · intro hc_id
    have hqid : IsQuasiInfinitelyDivisibleOn μ :=
      (isQuasiInfinitelyDivisible_iff_forall_map_inner hμ).mpr
        fun c ↦ (hc_id c).isQuasiInfinitelyDivisibleOn
    obtain ⟨γ, lam, hγ, hlam_abs, hrep⟩ :=
      exists_coordZSpan_levy_of_isQuasiInfinitelyDivisible hμ hqid
    let S := nonzeroCoordZSpanSupport μ
    have hSc := countable_nonzeroCoordZSpanSupport hμ
    have hS0 := zero_notMem_nonzeroCoordZSpanSupport μ
    have : Countable S := hSc.to_subtype
    obtain ⟨c, -, hc_ind⟩ :=
      exists_cramerWold_direction_of_countable (countable_atomSupport hμ)
    let φ : S → EuclideanSpace ℝ (Fin 1) := fun u ↦ realToEuclidOne ⟪c, u.1⟫_ℝ
    have hφ_inj : Function.Injective φ := fun u₁ u₂ hEq ↦ by
      have hinner : ⟪c, u₁.1⟫_ℝ = ⟪c, u₂.1⟫_ℝ := by
        simpa only [φ, euclidOneToReal_realToEuclidOne] using congrArg euclidOneToReal hEq
      exact Subtype.ext
        (injOn_inner_coordZSpan hc_ind u₁.2.1 u₂.2.1 hinner)
    have hS1_cnt : (Set.range φ).Countable := Set.countable_range φ
    have hS1_0 : (0 : EuclideanSpace ℝ (Fin 1)) ∉ Set.range φ := by
      rintro ⟨u, hu⟩
      have hinner : ⟪c, u.1⟫_ℝ = 0 := by
        simpa only [φ, euclidOneToReal_realToEuclidOne, map_zero] using congrArg euclidOneToReal hu
      exact inner_ne_zero_of_mem_coordZSpan hc_ind u.2.1 u.2.2 hinner
    let eφ : S ≃ Set.range φ :=
      Equiv.ofBijective (fun u ↦ ⟨φ u, ⟨u, rfl⟩⟩)
        ⟨fun _ _ h ↦ hφ_inj (congrArg Subtype.val h), fun ⟨_, u, rfl⟩ ↦ ⟨u, rfl⟩⟩
    let lam₁ : Set.range φ → ℝ := fun v ↦ lam (eφ.symm v)
    have hlam₁_abs : Summable fun v : Set.range φ ↦ |lam₁ v| :=
      eφ.symm.summable_iff.mpr hlam_abs
    have h1_id : IsInfinitelyDivisible (projLawEuclidOne μ c) :=
      isInfinitelyDivisible_projLawEuclidOne_iff.mpr (hc_id c)
    have := h1_id.isProbabilityMeasure
    have h1_rep : ∀ s : EuclideanSpace ℝ (Fin 1),
        charFun (projLawEuclidOne μ c) s =
          Complex.exp (Complex.I * (⟪s, realToEuclidOne ⟪c, γ⟫_ℝ⟫_ℝ : ℂ) +
            ∑' v : Set.range φ,
              (lam₁ v : ℂ) * (Complex.exp (Complex.I * (⟪s, v.1⟫_ℝ : ℂ)) - 1)) := fun s ↦ by
      rw [charFun_projLawEuclidOne, hrep ((s 0) • c)]
      congr 2
      · have hinner_γ : ⟪(s 0) • c, γ⟫_ℝ = ⟪s, realToEuclidOne ⟪c, γ⟫_ℝ⟫_ℝ := by
          rw [real_inner_smul_left, PiLp.inner_apply s, Fin.sum_univ_one, realToEuclidOne_apply,
            RCLike.inner_apply, conj_trivial]
          ring
        rw [hinner_γ]
      · refine (tsum_congr fun u ↦ ?_).trans
          (eφ.tsum_eq fun v : Set.range φ ↦
            (lam₁ v : ℂ) * (Complex.exp (Complex.I * (⟪s, v.1⟫_ℝ : ℂ)) - 1))
        have heφ_val : (eφ u).1 = realToEuclidOne ⟪c, u.1⟫_ℝ := rfl
        have hinner_u : ⟪(s 0) • c, u.1⟫_ℝ = ⟪s, (eφ u).1⟫_ℝ := by
          rw [heφ_val, real_inner_smul_left, PiLp.inner_apply s, Fin.sum_univ_one,
            realToEuclidOne_apply, RCLike.inner_apply, conj_trivial]
          ring
        simp only [lam₁, Equiv.symm_apply_apply, hinner_u]
    have hnn₁ : ∀ v : Set.range φ, 0 ≤ lam₁ v :=
      (isInfinitelyDivisible_iff_nonneg_of_charFun_eq_exp_tsum hS1_cnt hS1_0 hlam₁_abs h1_rep).mp
        h1_id
    have hnn : ∀ u : S, 0 ≤ lam u := fun u ↦ by
      simpa only [lam₁, Equiv.symm_apply_apply] using hnn₁ (eφ u)
    exact (isInfinitelyDivisible_iff_nonneg_of_charFun_eq_exp_tsum hSc hS0 hlam_abs hrep).mpr hnn

/-- Euclidean-1D projection form of `isInfinitelyDivisible_iff_forall_map_inner`. -/
theorem isInfinitelyDivisible_iff_forall_projLawEuclidOne
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : IsDiscreteProbabilityMeasure μ) :
    IsInfinitelyDivisible μ ↔
      ∀ c : EuclideanSpace ℝ (Fin d), IsInfinitelyDivisible (projLawEuclidOne μ c) :=
  (isInfinitelyDivisible_iff_forall_map_inner hμ).trans
    (forall_congr' fun _ ↦ isInfinitelyDivisible_projLawEuclidOne_iff.symm)

/-- **Random-vector Cramér–Wold device for quasi-infinite divisibility** (`arXiv:2210.12313`,
Theorem 2): a discrete $\mathbb{R}^d$-valued random vector $\xi$ has quasi-infinitely divisible
law if and only if $\langle c, \xi \rangle$ is quasi-infinitely divisible for every
$c \in \mathbb{R}^d$. -/
theorem isQuasiInfinitelyDivisible_map_iff_forall_inner {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω)
    {ξ : Ω → EuclideanSpace ℝ (Fin d)} (hξ_meas : Measurable ξ)
    (hξ_disc : IsDiscreteProbabilityMeasure (P.map ξ)) :
    IsQuasiInfinitelyDivisibleOn (P.map ξ) ↔
      ∀ c : EuclideanSpace ℝ (Fin d), IsQuasiInfinitelyDivisibleOn (P.map fun ω ↦ ⟪c, ξ ω⟫_ℝ) := by
  refine (isQuasiInfinitelyDivisible_iff_forall_map_inner hξ_disc).trans (forall_congr' fun c ↦ ?_)
  have hc_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪c, x⟫_ℝ) :=
    (continuous_const.inner continuous_id).measurable
  rw [Measure.map_map hc_meas hξ_meas]
  rfl

/-- **Random-vector Cramér–Wold device for infinite divisibility** (`arXiv:2210.12313`,
Theorem 2): a discrete $\mathbb{R}^d$-valued random vector $\xi$ has infinitely divisible law if
and only if $\langle c, \xi \rangle$ is infinitely divisible for every $c \in \mathbb{R}^d$. -/
theorem isInfinitelyDivisible_map_iff_forall_inner {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω)
    {ξ : Ω → EuclideanSpace ℝ (Fin d)} (hξ_meas : Measurable ξ)
    (hξ_disc : IsDiscreteProbabilityMeasure (P.map ξ)) :
    IsInfinitelyDivisible (P.map ξ) ↔
      ∀ c : EuclideanSpace ℝ (Fin d), IsInfinitelyDivisible (P.map fun ω ↦ ⟪c, ξ ω⟫_ℝ) := by
  refine (isInfinitelyDivisible_iff_forall_map_inner hξ_disc).trans (forall_congr' fun c ↦ ?_)
  have hc_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪c, x⟫_ℝ) :=
    (continuous_const.inner continuous_id).measurable
  rw [Measure.map_map hc_meas hξ_meas]
  rfl

/-- Sequence-indexed `discreteLaw x p` form of `isQuasiInfinitelyDivisible_iff_forall_map_inner`. -/
theorem isQuasiInfinitelyDivisible_discreteLaw_iff_forall_map_inner
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {p : ℕ → ℝ}
    (hx : Function.Injective x) (hp_nonneg : ∀ k : ℕ, 0 ≤ p k) (hp_sum : HasSum p 1) :
    IsQuasiInfinitelyDivisibleOn (discreteLaw x p) ↔
      ∀ c : EuclideanSpace ℝ (Fin d),
        IsQuasiInfinitelyDivisibleOn ((discreteLaw x p).map fun z ↦ ⟪c, z⟫_ℝ) :=
  isQuasiInfinitelyDivisible_iff_forall_map_inner
    (isDiscreteProbabilityMeasure_discreteLaw hx hp_nonneg hp_sum)

/-- Sequence-indexed `discreteLaw x p` form of `isInfinitelyDivisible_iff_forall_map_inner`. -/
theorem isInfinitelyDivisible_discreteLaw_iff_forall_map_inner
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {p : ℕ → ℝ}
    (hx : Function.Injective x) (hp_nonneg : ∀ k : ℕ, 0 ≤ p k) (hp_sum : HasSum p 1) :
    IsInfinitelyDivisible (discreteLaw x p) ↔
      ∀ c : EuclideanSpace ℝ (Fin d),
        IsInfinitelyDivisible ((discreteLaw x p).map fun z ↦ ⟪c, z⟫_ℝ) :=
  isInfinitelyDivisible_iff_forall_map_inner
    (isDiscreteProbabilityMeasure_discreteLaw hx hp_nonneg hp_sum)

/-- **Berger–Lindner $\mathbb{Z}^d$ Cramér–Wold device for infinite divisibility**
(`arXiv:2210.12313`, Theorem 2 of Section 1): a probability measure $\mu$ on
$\mathbb{R}^d$ concentrated on $\mathbb{Z}^d$ is infinitely divisible if and only if
$\mu \circ \langle c, \cdot \rangle^{-1}$ is infinitely divisible for every $c \in \mathbb{R}^d$. -/
theorem isInfinitelyDivisible_iff_forall_map_inner_of_intVec
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : μ (Set.range (DiscreteConvolution.intVec (d := d)))ᶜ = 0) :
    IsInfinitelyDivisible μ ↔
      ∀ c : EuclideanSpace ℝ (Fin d), IsInfinitelyDivisible (μ.map fun x ↦ ⟪c, x⟫_ℝ) :=
  isInfinitelyDivisible_iff_forall_map_inner
    (isDiscreteProbabilityMeasure_of_compl_range_intVec_null hμ)

/-- Random-vector form of `isInfinitelyDivisible_iff_forall_map_inner_of_intVec`
(`arXiv:2210.12313`, Theorem 2 of Section 1). -/
theorem isInfinitelyDivisible_map_iff_forall_inner_of_intVec {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {ξ : Ω → EuclideanSpace ℝ (Fin d)} (hξ_meas : Measurable ξ)
    (hξ_int : (P.map ξ) (Set.range (DiscreteConvolution.intVec (d := d)))ᶜ = 0) :
    IsInfinitelyDivisible (P.map ξ) ↔
      ∀ c : EuclideanSpace ℝ (Fin d), IsInfinitelyDivisible (P.map fun ω ↦ ⟪c, ξ ω⟫_ℝ) :=
  isInfinitelyDivisible_map_iff_forall_inner P hξ_meas
    (isDiscreteProbabilityMeasure_of_compl_range_intVec_null hξ_int)

end CramerWoldDevices

/-! ### 3. Joint intended-domain non-vacuity and separation witnesses on $\mathbb{R}^2$ -/

section NonVacuityWitnesses

/-- A non-lattice point $(1/2, 1/3) \in \mathbb{R}^2$ with both coordinates nonzero and
non-integer. -/
def nonLatticePoint2D : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / 2, 1 / 3]

/-- Definitional equation for `ProbabilityTheory.nonLatticePoint2D`. -/
theorem nonLatticePoint2D_def :
    nonLatticePoint2D = WithLp.toLp 2 ![1 / 2, 1 / 3] := rfl

@[simp, grind =] theorem nonLatticePoint2D_zero : nonLatticePoint2D 0 = 1 / 2 := rfl

@[simp, grind =] theorem nonLatticePoint2D_one : nonLatticePoint2D 1 = 1 / 3 := rfl

/-- `nonLatticePoint2D` does not lie in the integer lattice $\mathbb{Z}^2$. -/
theorem nonLatticePoint2D_notMem_range_intVec :
    nonLatticePoint2D ∉ Set.range (DiscreteConvolution.intVec (d := 2)) := by
  rintro ⟨k, hk⟩
  have h0 : (k 0 : ℝ) = 1 / 2 := by
    simpa only [DiscreteConvolution.intVec_apply, nonLatticePoint2D_zero] using
      congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hk
  have hz : (2 : ℤ) * k 0 = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (k 0 : ℝ) = 1)
  omega

/-- The non-lattice two-point probability measure
$\mu = \frac{2}{3}\delta_{(0,0)} + \frac{1}{3}\delta_{(1/2, 1/3)}$ on $\mathbb{R}^2$. -/
def twoThirdsOneThird2D : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (2 / 3 : ℝ≥0∞) • Measure.dirac 0 + (1 / 3 : ℝ≥0∞) • Measure.dirac nonLatticePoint2D

/-- Definitional equation for `ProbabilityTheory.twoThirdsOneThird2D`. -/
theorem twoThirdsOneThird2D_def :
    twoThirdsOneThird2D =
      (2 / 3 : ℝ≥0∞) • Measure.dirac 0 + (1 / 3 : ℝ≥0∞) • Measure.dirac nonLatticePoint2D := rfl

/-- The symmetric two-point probability measure
$\nu = \frac{1}{2}\delta_{(0,0)} + \frac{1}{2}\delta_{(1/2, 1/3)}$ on $\mathbb{R}^2$. -/
def symmBernoulli2D : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac nonLatticePoint2D

/-- Definitional equation for `ProbabilityTheory.symmBernoulli2D`. -/
theorem symmBernoulli2D_def :
    symmBernoulli2D =
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac nonLatticePoint2D := rfl

private lemma isDiscreteProbabilityMeasure_twoPoint_euclid {d : ℕ}
    (x y : EuclideanSpace ℝ (Fin d)) {a b : ℝ≥0∞} (hab : a + b = 1) :
    IsDiscreteProbabilityMeasure (a • Measure.dirac x + b • Measure.dirac y) := by
  have hprob : IsProbabilityMeasure (a • Measure.dirac x + b • Measure.dirac y) := ⟨by
    simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, hab]⟩
  refine ⟨hprob, ({x, y} : Set (EuclideanSpace ℝ (Fin d))),
    (Set.countable_singleton y).insert x, ?_⟩
  have hx : x ∉ ({x, y} : Set (EuclideanSpace ℝ (Fin d)))ᶜ :=
    Set.notMem_compl_iff.mpr (Set.mem_insert x {y})
  have hy : y ∉ ({x, y} : Set (EuclideanSpace ℝ (Fin d)))ᶜ :=
    Set.notMem_compl_iff.mpr (Set.mem_insert_of_mem x (Set.mem_singleton y))
  simp [add_apply, smul_apply, hx, hy]

private lemma charFun_twoPoint_euclid {d : ℕ}
    (x y : EuclideanSpace ℝ (Fin d)) {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (t : EuclideanSpace ℝ (Fin d)) :
    charFun (a • Measure.dirac x + b • Measure.dirac y) t =
      (a.toReal : ℂ) * Complex.exp (Complex.I * (⟪t, x⟫_ℝ : ℂ)) +
        (b.toReal : ℂ) * Complex.exp (Complex.I * (⟪t, y⟫_ℝ : ℂ)) := by
  have hint_x : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp ((⟪z, t⟫_ℝ : ℂ) * Complex.I)) (a • Measure.dirac x) :=
    (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ by
      simp [Complex.norm_exp_ofReal_mul_I])).smul_measure ha
  have hint_y : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp ((⟪z, t⟫_ℝ : ℂ) * Complex.I)) (b • Measure.dirac y) :=
    (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ by
      simp [Complex.norm_exp_ofReal_mul_I])).smul_measure hb
  rw [MeasureTheory.charFun_apply, integral_add_measure hint_x hint_y,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    Complex.real_smul, Complex.real_smul]
  simp_rw [real_inner_comm _ t, mul_comm _ Complex.I]

/-- `twoThirdsOneThird2D` is a discrete probability measure on $\mathbb{R}^2$. -/
theorem isDiscreteProbabilityMeasure_twoThirdsOneThird2D :
    IsDiscreteProbabilityMeasure twoThirdsOneThird2D :=
  isDiscreteProbabilityMeasure_twoPoint_euclid 0 nonLatticePoint2D <| by
    rw [← ENNReal.add_div, show (2 : ℝ≥0∞) + 1 = 3 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]

/-- `twoThirdsOneThird2D` is quasi-infinitely divisible on $\mathbb{R}^2$. -/
theorem isQuasiInfinitelyDivisible_twoThirdsOneThird2D :
    IsQuasiInfinitelyDivisibleOn twoThirdsOneThird2D := by
  refine (isQuasiInfinitelyDivisible_iff_pos_iInf_norm
    isDiscreteProbabilityMeasure_twoThirdsOneThird2D).mpr ?_
  refine (pos_iInf_norm_iff _).mpr ⟨1 / 3, by norm_num, fun t ↦ ?_⟩
  rw [twoThirdsOneThird2D_def, charFun_twoPoint_euclid 0 nonLatticePoint2D (by finiteness)
    (by finiteness) t, inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  have h23 : ((2 / 3 : ℝ≥0∞).toReal : ℂ) = (2 / 3 : ℂ) := by norm_num [ENNReal.toReal_div]
  have h13 : ((1 / 3 : ℝ≥0∞).toReal : ℂ) = (1 / 3 : ℂ) := by norm_num [ENNReal.toReal_div]
  rw [h23, h13]
  have h1 : ‖(1 / 3 : ℂ) * Complex.exp (Complex.I * (⟪t, nonLatticePoint2D⟫_ℝ : ℂ))‖ = 1 / 3 := by
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
    norm_num
  have htri := norm_add_le
    ((2 / 3 : ℂ) + (1 / 3 : ℂ) * Complex.exp (Complex.I * (⟪t, nonLatticePoint2D⟫_ℝ : ℂ)))
    (-((1 / 3 : ℂ) * Complex.exp (Complex.I * (⟪t, nonLatticePoint2D⟫_ℝ : ℂ))))
  simp only [add_neg_cancel_right, norm_neg, h1] at htri
  have hnorm23 : ‖(2 / 3 : ℂ)‖ = 2 / 3 := by norm_num
  linarith

/-- Every one-dimensional projection of `twoThirdsOneThird2D` is quasi-infinitely divisible. -/
theorem forall_map_inner_isQuasiInfinitelyDivisible_twoThirdsOneThird2D :
    ∀ c : EuclideanSpace ℝ (Fin 2),
      IsQuasiInfinitelyDivisibleOn (twoThirdsOneThird2D.map fun x ↦ ⟪c, x⟫_ℝ) :=
  (isQuasiInfinitelyDivisible_iff_forall_map_inner
    isDiscreteProbabilityMeasure_twoThirdsOneThird2D).mp
    isQuasiInfinitelyDivisible_twoThirdsOneThird2D

/-- `twoThirdsOneThird2D` is not infinitely divisible on $\mathbb{R}^2$. -/
theorem not_isInfinitelyDivisible_twoThirdsOneThird2D :
    ¬ IsInfinitelyDivisible twoThirdsOneThird2D := by
  intro hid
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  have hproj_id : IsInfinitelyDivisible (projLawEuclidOne twoThirdsOneThird2D c) :=
    ((isInfinitelyDivisible_iff_forall_projLawEuclidOne
      isDiscreteProbabilityMeasure_twoThirdsOneThird2D).mp hid) c
  have hproj_eq : projLawEuclidOne twoThirdsOneThird2D c =
      (2 / 3 : ℝ≥0∞) • Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)) +
        (1 / 3 : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
    have hf : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ realToEuclidOne ⟪c, x⟫_ℝ) :=
      (realToEuclidOne.continuous.comp (continuous_const.inner continuous_id)).measurable
    rw [projLawEuclidOne_eq_map, twoThirdsOneThird2D_def, Measure.map_add _ _ hf,
      Measure.map_smul, Measure.map_smul, Measure.map_dirac 0,
      Measure.map_dirac nonLatticePoint2D]
    · have h0 : realToEuclidOne ⟪c, (0 : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 0 := by simp
      have h1 : realToEuclidOne ⟪c, nonLatticePoint2D⟫_ℝ =
          EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
        have hinner : ⟪c, nonLatticePoint2D⟫_ℝ = 1 := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]
          simp [c, nonLatticePoint2D_def]
        ext i
        rw [hinner, realToEuclidOne_apply, Subsingleton.elim i 0]
        simp
      rw [h0, h1]
    · exact hf.aemeasurable
    · exact hf.aemeasurable
  rw [hproj_eq] at hproj_id
  exact not_isInfinitelyDivisible_twoThirds_oneThird hproj_id

/-- `symmBernoulli2D` is not quasi-infinitely divisible on $\mathbb{R}^2$, because its
characteristic function vanishes at $(2\pi, 0)$. -/
theorem not_isQuasiInfinitelyDivisible_symmBernoulli2D :
    ¬ IsQuasiInfinitelyDivisibleOn symmBernoulli2D := by
  intro hqid
  let t : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 * Real.pi, 0]
  apply hqid.charFun_ne_zero t
  rw [symmBernoulli2D_def, charFun_twoPoint_euclid 0 nonLatticePoint2D (by finiteness)
    (by finiteness) t, inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  have hinner : ⟪t, nonLatticePoint2D⟫_ℝ = Real.pi := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [t, nonLatticePoint2D_zero, nonLatticePoint2D_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply,
      conj_trivial]
    ring
  have h12 : ((1 / 2 : ℝ≥0∞).toReal : ℂ) = (1 / 2 : ℂ) := by norm_num [ENNReal.toReal_div]
  rw [hinner, h12, mul_comm Complex.I, Complex.exp_pi_mul_I]
  norm_num

end NonVacuityWitnesses

end Papers.arxiv_2210_12313
