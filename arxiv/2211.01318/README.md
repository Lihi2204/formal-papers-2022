# Proving Taylor's Theorem from the Fundamental Theorem of Calculus by Fixed-Point Iteration

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Christopher Thron, *"Proving Taylor's Theorem from the Fundamental Theorem of Calculus by Fixed-point Iteration"* (`arXiv:2211.01318v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Cross-section simplex volume factor in Section 3.2, Eq. (34) (`TaylorLatex.tex`, line 304 of `arXiv:2211.01318v2`)**:
   - **Source statement**: In evaluating the cross-section volume integral over $\mathtt{S}'_N(t) = \{t \le t_N \le t_{N-1} \le \dots \le t_1 \le x\}$, Eq. (34) writes
     $$\mathcal{I}_a^{N+1}\mathcal{D}^{N+1}f = \int_a^x f^{(N+1)}(t)\,\frac{(t-a)^N}{N!}\,dt,$$
     attributing the factor to substituting $n \to N$ and $x \to t$ in the simplex volume formula $(x-a)^n/n!$.
   - **Note**: Because $\mathtt{S}'_N(t)$ is an $N$-simplex contained in $[t, x]^N$ rather than $[a, t]^N$, replacing the lower limit $a \to t$ while keeping the upper limit $x$ yields $\mathrm{Vol}(\mathtt{S}'_N(t)) = \frac{(x-t)^N}{N!}$ rather than $\frac{(t-a)^N}{N!}$, matching Eq. (28) (`TaylorLatex.tex`, line 267) and Eq. (4) (`TaylorLatex.tex`, line 86) as noted on the following line of the preprint.
   - **Lean counterexample & amended theorem**: For $f(t) = t^3$, $N = 1$, $a = 0$, and $x = 1$, `Papers.arxiv_2211_01318.lastInt_printed_counterexample` (`Papers/arxiv_2211_01318/SimplexVolume.lean`) proves that $R_1(1) = 1$, whereas $\int_0^1 f''(t)\frac{(t-0)^1}{1!}\,dt = \int_0^1 6t^2\,dt = 2$. The corrected volume-integral identity $R_N(x) = \int_a^x \left(\int_{s \in \mathtt{S}'_N(t)} f^{(N+1)}(t)\,ds\right) dt = \int_a^x f^{(N+1)}(t)\frac{(x-t)^N}{N!}\,dt$ is proved in `Papers.arxiv_2211_01318.taylorRemainder_eq_volume_integral`.

2. **Interval domain $f : [a, b] \to \mathbb{R}$ and endpoint derivatives (Theorem 2, `TaylorLatex.tex:72-73`)**:
   - In Section 2.2 (`TaylorLatex.tex:109`), the operator calculus models functions as mappings $\mathbb{R} \to \mathbb{R}$, and `Papers.arxiv_2211_01318.taylor_theorem` accordingly uses ambient `iteratedDeriv` (`diffOp^[k]`) with `DifferentiableAt ℝ (iteratedDeriv k f) x` for $k < N$ and $x \in [a, b]$.
   - To also capture functions $f : [a, b] \to \mathbb{R}$ intrinsically without two-sided differentiability at the endpoints $a$ and $b$, `Papers/arxiv_2211_01318/TaylorExpansion.lean` provides `taylor_theorem_within` (using `iteratedDerivWithin k f (Icc a b)` and `DifferentiableOn ℝ ... (Icc a b)`, i.e., one-sided derivatives at $a$ and $b$) as well as `taylor_theorem_Icc` directly for subtype functions `f : Icc a b → ℝ` via zero extension `extendIcc`.

3. **Unconditional extended-real supremum bounds in Eq. (3) (`TaylorLatex.tex:82`) and Eq. (16) (`TaylorLatex.tex:159`)**:
   - Since an integrable function $g \in L^1[a,x]$ or derivative $f^{(N+1)}$ of an absolutely continuous $f^{(N)}$ need not be bounded on $[a, x]$, real-valued `sSup` in Mathlib returns `0` on unbounded sets.
   - `Papers.arxiv_2211_01318.abs_intOp_iterate_le_ereal`, `taylor_remainder_bound_ereal`, `taylor_theorem`, `taylor_theorem_within`, and `taylor_theorem_Icc` state the supremum inequalities unconditionally in `EReal` ($\mathbb{R} \cup \{-\infty, +\infty\}$) with no `BddAbove` guard; `abs_intOp_iterate_le_sSup`, `taylor_remainder_bound`, and `taylor_theorem_real_sSup` provide the corresponding real-valued `sSup` corollaries under `BddAbove`.

## Source & Attribution

- **Title**: *Proving Taylor's Theorem from the Fundamental Theorem of Calculus by Fixed-point Iteration*
- **Author(s)**: Christopher Thron
- **Copyright**: Copyright © 2022 Christopher Thron (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.01318 (`arXiv:2211.01318v2`); arXiv math.GM (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical statements and proofs in Sections 2 and 3 of `arXiv:2211.01318v2` (Sections 1 and 4 are expository introduction and pedagogical discussion):

- **Section 2 — Linear Operators and the Lebesgue Fundamental Theorem of Calculus** (`Papers/arxiv_2211_01318/Operators.lean`):
  - Defines the constant-one function $\mathbf{1}$ (`oneFn`), differentiation operator $\mathcal{D}$ (`diffOp`), definite integral operator $\mathcal{I}_a$ (`intOp`), evaluation operator $f \mapsto f(a)\mathbf{1}$ (`evalOp`), and affine-linear FTOC operator $\mathcal{L}f = f(a)\mathbf{1} + \mathcal{I}_a\mathcal{D}f$ (`ftocOp`).
  - Establishes operator linearity, composition associativity, monotonicity of $\mathcal{I}_a$, and the iterated supremum bound $|(\mathcal{I}_a^n g)(x)| \le \sup_{c \in [a,x]} |g(c)| \cdot (\mathcal{I}_a^n \mathbf{1})(x)$ unconditionally in `EReal` (`abs_intOp_iterate_le_ereal`) and in `ℝ` under `BddAbove` (`abs_intOp_iterate_le_sSup`).
  - Formalizes both directions and the full equivalence of Theorem 1 (Fundamental Theorem of Calculus for the Lebesgue integral: `ftoc_lebesgue_forward`, `ftoc_lebesgue_converse`, `ftoc_lebesgue_iff`) as well as the fixed-point formulation $f = \mathcal{L}f$ (`ftocOp_fixedPt_on`, `ftocOp_fixedPt_ae`).
- **Section 3.1 — Fixed-Point Iteration Proof of Taylor's Theorem** (`Papers/arxiv_2211_01318/TaylorExpansion.lean`):
  - Proves that absolute continuity of $f^{(N)}$ together with differentiability of $f^{(k)}$ ($k < N$) implies absolute continuity of all lower-order derivatives (`absolutelyContinuousOnInterval_iteratedDeriv_of_lt`, `absolutelyContinuousOnInterval_iteratedDerivWithin_of_lt`).
  - Formalizes the single fixed-point replacement step (`ftoc_fixedPt_step`, `ftoc_fixedPt_within_step`), the explicit two- and three-step expansions (`taylor_operator_expansion_two`, `taylor_operator_expansion_three`), and the general $N$-step operator expansion (`taylor_operator_expansion`).
  - Evaluates $(\mathcal{I}_a^n \mathbf{1})(x) = (x-a)^n / n!$ (`intOp_iterate_oneFn`), proves the unconditional `EReal` and bounded-`ℝ` supremum remainder bounds (`taylor_remainder_bound_ereal`, `taylor_remainder_bound`), formalizes the exchange of triangular iterated integrals via Fubini's theorem (`integral_integral_swap_triangle`), derives the exact integral remainder $R_N(x) = \int_a^x \frac{(x-t)^N}{N!} f^{(N+1)}(t)\,dt$ (`taylorRemainder_eq_integral`, `taylorRemainderWithin_eq_integral`), and combines them into Theorem 2 (`taylor_theorem`, `taylor_theorem_real_sSup`, `taylor_theorem_within`, `taylor_theorem_Icc`).
- **Section 3.2 — Simplex Volume Evaluation** (`Papers/arxiv_2211_01318/SimplexVolume.lean`):
  - Decomposes the cube $[a,x]^n$ into $n!$ permutation simplices (`cubeSet_eq_iUnion_permOrderSimplex`) intersecting only along measure-zero diagonal hyperplanes (`volume_coordEq_hyperplane_zero`, `volume_permOrderSimplex_inter_eq_zero`) to obtain $\mathrm{Vol}(\mathtt{S}_n) = (x-a)^n / n!$ (`volume_orderSimplex_toReal`, `volume_antitoneSimplex_toReal`, including the explicit $n = 3$ specialization `volume_orderSimplex_three`).
  - Characterizes the cross-section simplex $\mathtt{S}'_N(t)$ (`slicedSimplex`, `mem_antitoneSimplex_snoc_iff`), proves the repaired volume-integral formula for $R_N(x)$ (`taylorRemainder_eq_volume_integral`), and documents an algebraic slip in Eq. (34) (`lastInt_printed_counterexample`; see `## Formalization Notes`).

## Module Map

| Source Section / Statement | Lean Module | Primary Declarations |
|:--- |:--- |:--- |
| Section 2.1–2.3 (Theorem 1, Eqs. (1), (6)–(16), (18)) | `Papers/arxiv_2211_01318/Operators.lean` | `oneFn`, `diffOp`, `intOp`, `evalOp`, `ftocOp`, `abs_intOp_iterate_le_ereal`, `abs_intOp_iterate_le_sSup`, `ftocOp_fixedPt_on`, `ftoc_lebesgue_iff` |
| Theorem 2 & Section 3.1 (Theorem 2, Eqs. (2)–(4), (19)–(28)) | `Papers/arxiv_2211_01318/TaylorExpansion.lean` | `taylorOpSum`, `taylorPoly`, `taylorRemainder`, `ftoc_fixedPt_step`, `taylor_operator_expansion`, `intOp_iterate_oneFn`, `taylor_remainder_bound_ereal`, `taylor_remainder_bound`, `integral_integral_swap_triangle`, `taylorRemainder_eq_integral`, `taylor_theorem`, `taylor_theorem_within`, `taylor_theorem_Icc` |
| Section 3.2 (Eqs. (31), (34)) | `Papers/arxiv_2211_01318/SimplexVolume.lean` | `cubeSet`, `orderSimplex`, `antitoneSimplex`, `permOrderSimplex`, `volume_orderSimplex_toReal`, `volume_antitoneSimplex_toReal`, `slicedSimplex`, `taylorRemainder_eq_volume_integral`, `lastInt_printed_counterexample` |
