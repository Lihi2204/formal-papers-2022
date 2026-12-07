# Semi-Regular Continued Fractions and Irrationality Exponents

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daniel Duverney and Iekata Shiokawa, *"Irrationality exponents of
semi-regular continued fractions"* (`arXiv:2202.10738`).

## Source & Attribution

- **Title**: *Irrationality exponents of semi-regular continued fractions*
- **Author(s)**: Daniel Duverney, Iekata Shiokawa
- **Copyright**: Copyright © 2022 Daniel Duverney, Iekata Shiokawa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.10738 (`arXiv:2202.10738v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2202_10738/` and its export root `Papers/arxiv_2202_10738.lean`
reside strictly inside `namespace Papers.arxiv_2202_10738`, compile with zero `sorry`s, and
depend solely on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Every
compiled theorem, proposition, lemma, corollary, and Section 7 application in
`main.tex` is formalized on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers (`GenContFract ℝ`, `TauCeti.irrationalityExponent`, `GenContFract.ofSeq`,
`Real.ofContFract`, `Real.contDen`, `Real.IsQuadraticIrrational`, `Real.IsPurelyPeriodicWith`,
`Complex.regularizedHGFun`, `Real.besselIRatio_neg_one_half`).

Six minor boundary, index, or typographical discrepancies in the source preprint are documented
with compiling Lean counterexamples and sharp repaired formulations in [Formalization Notes](#formalization-notes); all
downstream results in Sections 1–7 are proved in full.

## Module Architecture

- [Papers/arxiv_2202_10738.lean](Papers/arxiv_2202_10738/): root export module re-exporting all
  leaf modules.
- [Basic.lean](Papers/arxiv_2202_10738/Basic.lean): Section 1 SRCF generalized continued fraction encoding (`srcfGCF`),
  admissibility (`IsSRCFBase`, `IsSRCF`, `isSRCF_iff_tail_neg_inf_three`), the five special
  subclasses (`IsRCF`, `IsNCF`, `IsNICF`, `IsSCF`, `IsLCF`), continuants (`srcfDen`, `srcfNum`),
  Euler–Cassini determinant identity `(\ref{Int7})`, telescoping convergent series `(\ref{Int8})`,
  and coprimality.
- [Convergence.lean](Papers/arxiv_2202_10738/Convergence.lean): Section 2 denominator inequalities (`Lem1` sharp repair and
  `not_lem1_strict_at_zero`), full proof of Tietze's convergence theorem (`ThDef`, `srcfVal`),
  tail continued fractions (`srcfTail`, `Lem-x-n,k`), irrationality (`ThIrrat`), and
  `omegaCF_eq_one` (`RemIrrat`).
- [NegativeCF.lean](Papers/arxiv_2202_10738/NegativeCF.lean): Section 3 negative continued fractions, excess approximation,
  Lagrange's RCF reduction (`(\ref{F1})`, `(\ref{F2})`, `(\ref{Trans1})`, `(\ref{Trans2})`,
  `(\ref{Trans10})`), Ito's RCF-to-NCF inverse (`RemIto`), failure of `(\ref{Form})`
  (`hanclNcfSeq_counterexample_form`), and `Theorem \ref{ThHancl}` (`s ∈ {1} ∪ [2, +∞)` and
  `s = +∞`).
- [LehnerCF.lean](Papers/arxiv_2202_10738/LehnerCF.lean): Section 4 LCF transition laws (`lcf_step_transition`), block
  reduction `(\ref{Transf2})`, RCF conversion and `(\ref{Yes1})`, the sharp dichotomy
  `isLCF_dichotomy` with all-ones witness `not_lcf_block_inf_neg_of_all_ones`, and
  `Theorem \ref{ThSec4}` (`exists_exAlpha_irrationalityExponent_eq`).
- [GeneralFormula.lean](Papers/arxiv_2202_10738/GeneralFormula.lean): Sections 5–6 `Theorem \ref{ThIrratGen}`
  (`irrational_and_irrationalityExponent_of_approx`), `Lemma \ref{LemNegative}`,
  `Lemma \ref{Lemb_n}`, conditions `(A)`–`(D)`, `Theorem \ref{Th1}` (`(\ref{Form})`, plus
  bounded-denominator specialization `μ = 2`), two-sided product bounds `(\ref{Encad})`, and
  `Corollary \ref{Cor1.1}` (`(\ref{Form1})`).
- [AdamsDavisonContinuants.lean](Papers/arxiv_2202_10738/AdamsDavisonContinuants.lean): RCF continuants of `α⁻¹`,
  Adams–Davison integer coefficients `adCoeff`, sign normalization `(adSignA, adNatB)`, and
  determinant/continuant recurrences.
- [AdamsDavisonBeatty.lean](Papers/arxiv_2202_10738/AdamsDavisonBeatty.lean): Beatty/Christoffel polynomial identity
  (`beatty_poly_identity`), series `adamsDavisonSeries`, summability, and Fubini fractional-part
  rearrangement.
- [AdamsDavison.lean](Papers/arxiv_2202_10738/AdamsDavison.lean): convergence of `(srcfGCF ...).convs` to
  `adamsDavisonSeries α b` (`(\ref{SRCF})`), exact `IsSRCFBase` characterization, and shifted
  `IsSRCF` / `IsNICF` / `IsRCF` representations.
- [GaloisPeriodic.lean](Papers/arxiv_2202_10738/GaloisPeriodic.lean): Galois's reversed periodic continuant theorem
  `(\ref{Formule1})` (`tendsto_adDen_mul_period_div`), `limsup` period maximum
  (`limsup_adDen_succ_div_eq_max`), and two-periodic quadratic specialization
  (`twoPeriodic_quad_and_beta`).
- [HypergeometricExpCF.lean](Papers/arxiv_2202_10738/HypergeometricExpCF.lean): Section 7 Example 1 (`₀F₁(1; z) / ₀F₁(2; z)`
  continued fraction and `μ = 2` for `a_n = ±1`) and Example 2 (`coth(1 / (2b))` RCF,
  convergence to `e^{1/b}`, `b = 1` boundary counterexample `not_isSRCFBase_ex2_one`, and `μ = 2`
  for `e^{1/b}` and arbitrary `a_n = ±1`).
- [AdamsDavisonFormula.lean](Papers/arxiv_2202_10738/AdamsDavisonFormula.lean): asymptotic exponential growth bounds for
  `adNatB` and `adDen`, shifted logarithmic `limsup` comparison, and the general Adams–Davison
  irrationality exponent formula `(\ref{Formule})` (`irrationalityExponent_adamsDavison_general`,
  `irrationalityExponent_adamsDavisonSeries`).
- [AdamsDavisonApplications.lean](Papers/arxiv_2202_10738/AdamsDavisonApplications.lean): golden-ratio formulas and
  `(\ref{NbreOr})` (including `S_{-2}` counterexample `not_isSRCFBase_ad_goldenRatio_neg_two`),
  ratio bounds (`adDigit_le_adDen_div_le`, `not_adDen_ratio_strict_at_zero_and_one`), Liouville
  equivalence (`liouville_adamsDavisonSeries_iff`, `liouville_adamsDavisonSeries_of_two_lt`),
  universal golden lower bound `(3 + √5)/2 ≤ μ(S_b(α))`, and reduced quadratic / two-periodic
  evaluations.
- [Applications.lean](Papers/arxiv_2202_10738/Applications.lean): Section 1 subclass remarks (`IsSCF`, `IsNICF`, `IsLCF`
  including failure of `(\ref{Form})` via `exists_isLCF_counterexample_form`, and `IsNCF`), Euler's
  RCF of `e` and `Liouville (S_b(e))`, Section 7 Example 4 (`μ = σ + 1 > 2`), and Section 6 /
  Section 3 errata witnesses (`not_srcfDen_add_two_le_sum_pred`,
  `not_isNCF_of_irrationalityExponent_one`).

## Formalization Notes

Paper: Daniel Duverney and Iekata Shiokawa, *"Irrationality exponents of semi-regular continued
fractions"*, `arXiv:2202.10738` (source (`main.tex`)).

All statements below reflect minor boundary, indexing, or typographical discrepancies observed
while translating the compiled TeX statements into Lean 4. Every item is accompanied by a
compiling counterexample theorem in `namespace Papers.arxiv_2202_10738` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) together with the sharp repaired theorem;
every downstream theorem and application in the paper is proved in full.

---

### 1. Boundary index `n = 0` in `Proposition \ref{Lem1}` (`main.tex:292-301`)

- **Compiled TeX statement**: For all `n ≥ 0`, `q_{n+1} > q_n` whenever `b_{n+1} ≥ 2` or
  `a_{n+1} = 1`, and `q_{n+2} > q_n > q_{n+1}` whenever `b_{n+1} = 1` and `a_{n+1} = -1`.
- **Discrepancy**: Because `q_0 = 1` and `q_1 = b_1` (`\eqref{Int5}`), when `n = 0` and `b_1 = 1`
  one has `q_1 = q_0 = 1` rather than strict inequality in either branch (`a_1 = 1` or `a_1 = -1`).
- **Lean witness & repair (`Convergence.lean`)**:
  - Counterexample: `Papers.arxiv_2202_10738.not_lem1_strict_at_zero` (both for the all-ones
    golden-ratio SRCF and for `b_1 = 1, a_1 = -1` with `b_k = a_k = 1` for `k ≥ 2`).
  - Sharp repair: `srcfDen_le_succ` (`q_n ≤ q_{n+1}` for all `n ≥ 0` when `b_{n+1} ≥ 2` or
    `a_{n+1} = 1`), `srcfDen_lt_succ_of_two_le` (`q_n < q_{n+1}` when `b_{n+1} ≥ 2`),
    `srcfDen_lt_succ_of_pos` (`q_n < q_{n+1}` for all `n ≥ 1` when `a_{n+1} = 1`),
    `srcfDen_add_two_gt_and_lt` (`q_{n+1} < q_n < q_{n+2}` for all `n ≥ 1` when `b_{n+1} = 1`,
    `a_{n+1} = -1`), and `srcfDen_two_gt_zero_of_one_neg` (`q_1 = q_0` and `q_0 < q_2` at `n = 0`
    when `b_1 = 1`, `a_1 = -1`).

---

### 2. The `s = 1` boundary case in `Theorem \ref{ThHancl}` (`main.tex:669-692`)

- **Compiled TeX statement**: For any `s ∈ {1} ∪ [2, +∞)`, there exists a negative continued
  fraction `α = -1/b_1 - 1/b_2 - …` with `b_n ∈ {2, 3}` for all `n ≥ 1` such that `μ(α) = s`,
  citing `(\ref{Omega})` (`b_n = 2` for all `n`) for `s = 1`.
- **Discrepancy**: Under the paper's definition of an infinite NCF (`IsNCF`), `(\ref{Cond1})`
  requires `b_n ≥ 3` infinitely often, which by `Proposition \ref{ThIrrat}` guarantees that `α` is
  irrational and therefore satisfies `μ(α) ≥ 2 ≠ 1`. Thus `(\ref{Omega})` (`b_n = 2` for all `n`,
  evaluating to `-1`) satisfies the base condition `(\ref{Int2})` (`IsSRCFBase`) rather than `IsNCF`
  or `IsSRCF`.
- **Lean witness & repair (`Applications.lean`, `Convergence.lean`, `NegativeCF.lean`)**:
  - Counterexample: `Papers.arxiv_2202_10738.not_isNCF_of_irrationalityExponent_one` (every
    `IsNCF` has irrationality exponent `≥ 2`, hence never `1`) and
    `Papers.arxiv_2202_10738.omegaCF_eq_one` (witnessing `IsSRCFBase` and `¬ IsSRCF` for
    `(\ref{Omega})`).
  - Sharp repair: `Papers.arxiv_2202_10738.exists_ncf_two_three_irrationalityExponent_eq` asserts
    `IsSRCFBase (fun _ ↦ -1) b` for every `s ∈ {1} ∪ [2, +∞)` and `2 ≤ s → IsNCF (fun _ ↦ -1) b`
    (together with `exists_ncf_two_three_irrationalityExponent_eq_top` for `s = +∞`).

---

### 3. All-ones Lehner continued fractions in Section 4 (`main.tex:715-718`)

- **Compiled TeX statement**: From `(\ref{Cond1})` (`b_n = 1` infinitely often), Section 4
  concludes that every LCF can be written as `α = 1 + β` or `α = 2 - β` with infinitely many blocks
  parametrized by `(l_n, m_n)` (`n ≥ 0`).
- **Discrepancy**: An LCF whose steps are eventually all `(b_n, a_{n+1}) = (1, 1)` satisfies `IsLCF`
  (`b_n = 1` infinitely often) yet has only finitely many `(2, -1)` transitions and admits no
  block expansion `1 + β(l, m)` or `2 - β(l, m)`.
- **Lean witness & repair (`LehnerCF.lean`)**:
  - Counterexample: `Papers.arxiv_2202_10738.not_lcf_block_inf_neg_of_all_ones` (the golden-ratio
    all-ones LCF `(b₀ = 1, a _ = 1, b _ = 1)` satisfies `IsLCF`, has no `(2, -1)` steps, and
    equals neither `1 + β(l, m)` nor `2 - β(l, m)` for any `l, m : ℕ → ℕ`).
  - Sharp repair: `Papers.arxiv_2202_10738.isLCF_dichotomy` classifies every `IsLCF` into either
    having finitely many `(2, -1)` steps (in which case the tail is purely `(1, 1)` and `μ(α) = 2`)
    or having infinitely many `(2, -1)` steps (in which case it admits the exact `(l, m)` block
    representation and satisfies `(\ref{Yes1})`).

---

### 4. Missing `b_{n+1}` factor in the proof of `Corollary \ref{Cor1.1}` (`main.tex:1544`)

- **Compiled TeX statement**: In the proof of `Corollary \ref{Cor1.1}`, the upper-bound recurrence
  reads `q_{n+1} = b_{n+1} q_n + a_n q_{n-1} ≤ q_n + q_{n-1}` (`n ≥ 1`).
- **Discrepancy**: This display has a typographical omission of the factor `b_{n+1}` on the
  right-hand side (and writes `a_n` for `a_{n+1}`). The intended inequality is
  `q_{n+1} ≤ b_{n+1} q_n + q_{n-1}`, which yields `q_n ≤ F_{n+1} ∏_{k=1}^n b_k` in `(\ref{Encad})`.
- **Lean witness & repair (`Applications.lean`, `GeneralFormula.lean`)**:
  - Counterexample: `Papers.arxiv_2202_10738.not_srcfDen_add_two_le_sum_pred` exhibits the
    regular continued fraction `a _ = 1`, `b _ = 2` (`q_2 = 5 > 2 + 1 = q_1 + q_0`).
  - Sharp repair: `Papers.arxiv_2202_10738.srcfDen_between_pow_prod_and_fib` proves the full
    enclosure `(\ref{Encad})` using the intended bound `q_{k+2} ≤ b_{k+1} q_{k+1} + q_k`.

---

### 5. Initial-index `IsSRCFBase` violation in Example 2 (`b = 1`) and Example 3 (`S_{-2}`) (`main.tex:1708-1744, 1810, 1845-1863`)

- **Compiled TeX statement**:
  - Example 2 (`main.tex:1708-1744`) applies `Corollary \ref{Cor1.1}` `(A)` to
    `1 + 1/b - 1/2 + 1/(3b) - 1/2 + …` for all `b ≥ 1`, and `(B)` for arbitrary `a_n = ±1`.
  - Example 3 (`main.tex:1810, 1845-1863`) writes `S_{-2}((1 + √5)/2)` as an SRCF starting with
    `1 / 1 + (-1)^{F_2} / 2^{F_1} + …` and applies `Corollary \ref{Cor1.1}` directly to arbitrary
    `a_n = ±1` on `b_n = (b^{q_n} - b^{q_{n-2}}) / (b^{q_{n-1}} - 1)`.
- **Discrepancy**: Whenever `b_1 = 1` and `a_2 = -1`, one has `b_1 + a_2 = 1 - 1 = 0 < 1`, violating
  `(\ref{Int2})` (`IsSRCFBase`) at index `n = 1`. This occurs in Example 2 when `b = 1`, and in
  Example 3 whenever `c_1 = 1` and `b = -2` (e.g. `α = (1 + √5)/2`) or `a_2 = -1` (note also that
  for `α = (1 + √5)/2, b = -2`, the third term has `b_3 + a_4 = 2 - 1 = 1 < 2`, so NICF
  admissibility starts at index `3`).
- **Lean witness & repair (`HypergeometricExpCF.lean`, `AdamsDavison.lean`, `AdamsDavisonFormula.lean`, `AdamsDavisonApplications.lean`)**:
  - Counterexamples: `Papers.arxiv_2202_10738.not_isSRCFBase_ex2_one` (`b = 1` in Example 2) and
    `Papers.arxiv_2202_10738.not_isSRCFBase_ad_goldenRatio_neg_two` (`S_{-2}((1 + √5)/2)`).
  - Exact admissibility & unconditional shift repairs: `isSRCFBase_adSignA_adNatB_iff` characterizes
    exact `IsSRCFBase` admissibility (`adNatB α b 0 ≠ 1 ∨ adSignA α b 1 = 1`), and shifting past the
    initial finite prefix (`n ≥ 2` in Example 2; `n ≥ 3` in Example 3) yields an unconditional
    `IsNICF` tail related to the original value by a unimodular integer Möbius transformation.
    `irrationalityExponent_exp_one_div`, `irrationalityExponent_ex2_general`,
    `irrationalityExponent_adamsDavison_general`, and `irrationalityExponent_adamsDavisonSeries`
    establish all conclusions unconditionally for all `b ≥ 1`, all `|b| ≥ 2`, and all `a_n = ±1`.

---

### 6. Strictness endpoints `n = 0, 1` for `q_{n+1} / q_n` in Example 3 (`main.tex:1871`)

- **Compiled TeX statement**: `c_{n+1} < q_{n+1} / q_n < c_{n+1} + 1` for all `n ≥ 0` by
  `(\ref{Int5})`.
- **Discrepancy**: At `n = 0`, `q_1 / q_0 = c_1 / 1 = c_1` holds for every `α`. At `n = 1`,
  `q_2 / q_1 = (c_2 c_1 + 1) / c_1 = c_2 + 1 / c_1`, which equals `c_2 + 1` whenever `c_1 = 1`
  (for instance, `α = (1 + √5) / 2`).
- **Lean witness & repair (`AdamsDavisonApplications.lean`)**:
  - Counterexample: `Papers.arxiv_2202_10738.not_adDen_ratio_strict_at_zero_and_one`.
  - Sharp repair: `Papers.arxiv_2202_10738.adDigit_le_adDen_div_le` proves non-strict bounds
    `c_{n+1} ≤ q_{n+1} / q_n ≤ c_{n+1} + 1` for all `n ≥ 0` and strict inequalities
    `c_{n+1} < q_{n+1} / q_n < c_{n+1} + 1` for all `n ≥ 2`, which directly yields
    `liouville_adamsDavisonSeries_iff`.
