# Formalization of `arXiv:2210.12751`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Gheorghe Ivan, *"A general method for stability controllability in the theory of fractional-order differential systems"* (`arXiv:2210.12751`), built on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source audited: `main.tex` (Gheorghe Ivan, *"A general method for stability controllability in the theory of fractional-order differential systems"*, `arXiv:2210.12751`, 23 October 2022). Every counterexample and adjusted formulation below is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2210_12751`.

1. **Proposition 2.1(i), literal biconditional (`main.tex` L94–98, Eq. `(2.3)`)**
   - *Source statement*: Claims an equilibrium $x_e$ of the $C^\infty$ nonlinear Caputo system `(2.2)` is locally asymptotically stable **if and only if** all eigenvalues $\lambda$ of $J(x_e)$ satisfy $|\arg(\lambda)| > q \pi / 2$.
   - *Discrepancy*: Matignon's criterion is strictly sufficient in general for nonlinear $C^\infty$ systems, not necessary when $J(x_e)$ has a zero eigenvalue and higher-order stabilizing terms are present. For $D_t^q x = -x^3$ on $\mathbb{R}$ at $x_e = 0$, $J(0) = 0$ has eigenvalue $\lambda = 0$ with $|\arg(0)| = 0 \le q \pi / 2$, yet $x_e = 0$ is locally asymptotically stable for all $q \in (0, 1)$.
   - *Formalization*: Sufficiency (`Papers.arxiv_2210_12751.prop_2_1_i_sufficiency`), open-sector instability for nonzero eigenvalues (`Papers.arxiv_2210_12751.prop_2_1_i_unstable_sector`), and counterexample to the literal biconditional (`Papers.arxiv_2210_12751.prop_2_1_i_iff_refuted`).

2. **Proposition 2.1(ii), literal biconditional (`main.tex` L99–101)**
   - *Source statement*: Claims $x_e$ is locally Lyapunov stable **if and only if** either it is asymptotically stable or the critical eigenvalues satisfying $|\arg(\lambda(J(x_e)))| = q\pi/2$ have geometric multiplicity one.
   - *Discrepancy*: The stated right-hand disjunction omits the spectral condition $|\arg(\lambda)| \ge q\pi/2$ for all eigenvalues: for the linear $C^\infty$ system $D_t^q x = x$ at $x_e = 0$, there are no critical eigenvalues (so geometric multiplicity one holds vacuously), yet $x_e = 0$ is unstable for every $q \in (0, 1)$. Conversely, the $C^\infty$ zero system $D_t^q x = 0$ is Lyapunov stable and not asymptotically stable despite having eigenvalue $\lambda = 0$ with $|\arg(0)| = 0 < q\pi/2$.
   - *Formalization*: Sound implication from asymptotic stability (`Papers.arxiv_2210_12751.prop_2_1_ii_of_asymp_stable`), counterexample to the literal sufficiency clause (`Papers.arxiv_2210_12751.prop_2_1_ii_refuted`), and stable zero-field example (`Papers.arxiv_2210_12751.prop_2_1_ii_zero_field_stable`).

3. **Corollary 2.1(i)–(ii), literal equivalence and $\lambda = 0$ instability (`main.tex` L104–109)**
   - *Source statement*: Claims $x_e$ is asymptotically stable **if and only if** $q - \tilde{q} < 0$ for all eigenvalues (`(i)`), and unstable whenever $q - \tilde{q} > 0$ (`(ii)`), where $\tilde{q} = \frac{2}{\pi}|\arg \lambda|$.
   - *Discrepancy*: Same obstruction at $\lambda = 0$ ($\tilde{q}(0) = 0$): on $D_t^q x = -x^3$, $q - \tilde{q}(0) = q > 0$ for every $q \in (0, 1)$, yet $x_e = 0$ is locally asymptotically stable. Instability in `(ii)` requires $\lambda \neq 0$.
   - *Formalization*: Amended theorems (`Papers.arxiv_2210_12751.cor_2_1_i_sufficiency`, `Papers.arxiv_2210_12751.cor_2_1_ii_repaired`) and counterexamples (`Papers.arxiv_2210_12751.cor_2_1_i_iff_refuted`, `Papers.arxiv_2210_12751.cor_2_1_ii_refuted`).

4. **Corollary 2.2(i), $\lambda_i = 0$ clause and proof inequality typo (`main.tex` L110–118)**
   - *Source statement*: Claims $x_e$ is unstable for all $q \in (0, 1)$ if some eigenvalue $\lambda_i$ is equal to zero or positive (and the proof at `main.tex` L116 writes `$\lambda_1 \le 0$`).
   - *Discrepancy*: A real zero eigenvalue $\lambda_i = 0$ (as well as $\lambda_1 < 0$ in the proof typo) does not force instability for nonlinear $C^\infty$ systems; on $D_t^q x = -x^3$, $J(0) = 0$ has $\lambda_1 = 0$ while $0$ is locally asymptotically stable for all $q \in (0, 1)$. Instability holds whenever $J(x_e)$ has a strictly positive real eigenvalue $\lambda_i > 0$.
   - *Formalization*: Amended theorem (`Papers.arxiv_2210_12751.cor_2_2_i_repaired`) and counterexample (`Papers.arxiv_2210_12751.cor_2_2_i_refuted`).

5. **Matrix representation `(3.5)` of `(3.4)` (`main.tex` L193–211)**
   - *Source statement*: Writes `(3.5)` as $D_t^\alpha x(t) = x^1(t) A x(t) + x^3(t) B x(t)$ (with $D_t^\alpha$ for $D_t^q$ and an extra factor $x^3(t)$ multiplying $B x(t)$).
   - *Discrepancy*: With $A$ and $B$ defined in `main.tex` L202–210, $x^3(t) B x(t) = (0, 0, -k (x^3(t))^2)^T$, whereas `(3.4)` at `main.tex` L190 has linear term $-k x^3(t)$. For every $k \neq 0$, $x^1 A x + x^3 B x$ disagrees with `(3.4)` (e.g., at $x = (0, 0, 2)$). The true matrix representation is $x^1(t) A x(t) + B x(t)$.
   - *Formalization*: Amended identity (`Papers.arxiv_2210_12751.toda2DField_eq_matrix_form_repaired`) and counterexample for every $k \neq 0$ (`Papers.arxiv_2210_12751.toda2D_matrixForm_literal_refuted`).

6. **Proposition 3.1 proof inequalities `(b)` and `(d)` (`main.tex` L224, L230)**
   - *Source statement*: Inside the proof of Proposition 3.1 (`main.tex` L212–234), `(b)` asserts $\|x^1 A x - y^1 A y\| \le (\|A\| + |y^1|)\|x - y\|$ (omitting the $\|A\|$ factors on both $|x^1 - y^1|\|x\|$ and $|y^1|\|x - y\|$), and `(d)` asserts a box Lipschitz constant $L = \sqrt{10} + |k| + 2(|x_0| + \delta)$ on $D = \{x \in \mathbb{R}^3 : x^i \in [x_0^i - \delta, x_0^i + \delta]\}$.
   - *Discrepancy*: Inequality `(b)` fails for $x = (100, 0, 0)$, $y = (99, 0, 0)$ (both for $\|A\| = \sqrt{10}$ and for the Euclidean operator norm $\|A\|_{\mathrm{op}}$), where the LHS is $398\sqrt{2} > 398$ and the RHS is at most $\sqrt{10} + 99 < 103$. Inequality `(d)` fails for every $k \in \mathbb{R}$ on $D$ around $x_0 = (|k| + 1000, 0, 0)$ with $\delta = 1$ and $y = (|k| + 999, 0, 0)$. The theorem statement of Proposition 3.1 itself (existence and uniqueness of local and global solutions on $[0, \infty)$) remains valid and is proved via explicit ball-wise Lipschitz bounds on `toda2DField k` and its Jacobian together with a weighted quadratic Lyapunov a priori bound.
   - *Formalization*: Proof-step counterexamples (`Papers.arxiv_2210_12751.prop_3_1_proof_bound_b_refuted`, `Papers.arxiv_2210_12751.prop_3_1_proof_bound_d_refuted`) and full local/global existence and uniqueness proofs (`Papers.arxiv_2210_12751.prop_3_1_local_existsUnique`, `Papers.arxiv_2210_12751.prop_3_1_global_existsUnique`).

7. **Proposition 3.3, instability of equilibria $e_m \in E$ (`main.tex` L265–279)**
   - *Source statement*: Claims that all equilibrium states $e_m = (0, m, 0) \in E$ ($m \in \mathbb{R}$) of `(3.4)` are unstable for all $q \in (0, 1)$, citing the root $\lambda_1 = 0$ and Corollary 2.2(i).
   - *Discrepancy*: For $m < 0$ or $k < 0$, $J(e_m, k) = \mathrm{diag}(-m, 0, -k)$ has a strictly positive eigenvalue and $e_m$ is indeed unstable. However, for every $k > 0$ and $m \ge 0$, the global weighted quadratic Lyapunov functional $V(x) = 2(x^1)^2 + (x^2 - m)^2 + (x^3)^2$ satisfies $\sum_i w_i (x^i - e_m^i) f_i(x) = -2m(x^1)^2 - k(x^3)^2 \le 0$, so $e_m$ is Lyapunov stable for every $q \in (0, 1)$ (though not asymptotically stable because nearby equilibria $e_{m'}$ lie in every neighborhood of $e_m$).
   - *Formalization*: Repaired instability theorem (`Papers.arxiv_2210_12751.prop_3_3_repaired_unstable`), positive Lyapunov stability (`Papers.arxiv_2210_12751.prop_3_3_nonneg_lyapunovStable`), and refutation of universal instability (`Papers.arxiv_2210_12751.prop_3_3_literal_refuted`).

8. **Proposition 4.1.1(ii), closed endpoint $m \in (-\infty, c_1]$ (`main.tex` L334, L349)**
   - *Source statement*: For $k > 0$ and $c_2 < 0$, claims $e_m$ of `(4.4)` is unstable for all $m \in (-\infty, c_1]$ and $q \in (0, 1)$ (and the proof at `main.tex` L349 asserts $\lambda_1 = c_1 - m > 0 \iff m \in (-\infty, c_1]$).
   - *Discrepancy*: Instability holds on the open interval $m \in (-\infty, c_1)$ ($m < c_1$, where $\lambda_1 = c_1 - m > 0$). At the boundary $m = c_1$, $\lambda_1 = 0$, and the weighted Lyapunov functional $V(x) = 2(x^1)^2 + (x^2 - c_1)^2 + (x^3)^2$ yields $\sum_i w_i (x^i - e_{c_1}^i) F_i(x) = c_2 (x^2 - c_1)^2 - k (x^3)^2 \le 0$, proving that $e_{c_1}$ is Lyapunov stable for every $q \in (0, 1)$ (witnessed even under $k, c_1, c_2 \in \mathbb{R}^*$, e.g. $k = 1, c_1 = 1, c_2 = -1, m = 1$).
   - *Formalization*: Repaired instability theorem (`Papers.arxiv_2210_12751.prop_4_1_1_ii_repaired`), boundary Lyapunov stability (`Papers.arxiv_2210_12751.prop_4_1_1_ii_boundary_stable`), and counterexample satisfying all standing and local hypotheses (`Papers.arxiv_2210_12751.prop_4_1_1_ii_literal_refuted`).

## Source & Attribution

- **Title**: *A general method for stability controllability in the theory of fractional-order differential systems*
- **Author(s)**: Gheorghe Ivan
- **Copyright**: Copyright © 2022 Gheorghe Ivan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.12751 (`arXiv:2210.12751v1`); arXiv math.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem and definition is proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms. All compiled mathematical sections of `main.tex` (Sections 2, 3, and 4) are formalized in `namespace Papers.arxiv_2210_12751`. Where the source preprint contains overbroad literal claims or proof-step discrepancies (Propositions 2.1(i)–(ii), Corollaries 2.1(i)–(ii) and 2.2(i), matrix representation `(3.5)`, proof bounds `(b)` and `(d)` of Proposition 3.1, universal instability in Proposition 3.3, and the closed endpoint $m = c_1$ in Proposition 4.1.1(ii)), both the repaired sharp theorem and a standard-Lean-axioms counterexample to the literal claim are proved and documented in `## Formalization Notes`. All downstream results in Sections 3 and 4 remain sound and are proved in full.

## Module Map

- [`Papers/arxiv_2210_12751.lean`](Papers/arxiv_2210_12751/): Root export module importing all three paper modules.
- [`GeneralMethod.lean`](Papers/arxiv_2210_12751/GeneralMethod.lean) (Section 2, `main.tex` L47–158):
  - Equilibria (`IsEquilibrium`), Euclidean Jacobian (`jacobianAt`), and Danca's critical fractional order (`eigenvalueCriticalOrder`).
  - Matignon stability and instability criteria: `prop_2_1_i_sufficiency`, `prop_2_1_i_unstable_sector`, `prop_2_1_i_iff_refuted`, `prop_2_1_ii_of_asymp_stable`, `HasCriticalGeomMultOne`, `prop_2_1_ii_refuted`, `prop_2_1_ii_zero_field_stable`.
  - Corollaries 2.1 and 2.2: `cor_2_1_i_sufficiency`, `cor_2_1_i_iff_refuted`, `cor_2_1_ii_repaired`, `cor_2_1_ii_refuted`, `cor_2_2_i_repaired`, `cor_2_2_i_refuted`, `cor_2_2_ii`.
  - Linear state-feedback controllability framework `(2.4)`–`(2.6)`: `controlledField`, `linearControl`, `controlledSystem`, `isEquilibrium_controlledSystem`, `contDiff_controlledSystem`, `jacobianAt_controlledSystem`, `controlledSystem_isCaputoLocallyAsymptoticallyStable`, `generalMethod_nonvacuity`.
- [`TodaLattice.lean`](Papers/arxiv_2210_12751/TodaLattice.lean) (Section 3, `main.tex` L159–280):
  - $n$-dimensional classical and fractional Toda lattice `(3.1)`–`(3.2)`: `todaXCoord`, `todaYCoord`, `todaNDimField`, `IsClassicalTodaSol`, `IsFractionalTodaSol`.
  - Controlled 2-dimensional Toda lattice `(3.3)`–`(3.4)` and `(3.6)`: `toda2DField`, `toda2DField_eq_todaNDimField_add`, repaired matrix representation `(3.5)` (`toda2DField_eq_matrix_form_repaired`) and refutation of the literal $x^3 B x$ term (`toda2D_matrixForm_literal_refuted`).
  - Proposition 3.1: `toda2DField_hasFDerivAt`, `toda2DField_contDiff`, ball-wise Lipschitz bounds, counterexamples to proof bounds `(b)` and `(d)` (`prop_3_1_proof_bound_b_refuted`, `prop_3_1_proof_bound_d_refuted`), and local and global existence and uniqueness on $[0, \infty)$ (`prop_3_1_local_existsUnique`, `prop_3_1_global_existsUnique`).
  - Propositions 3.2 and 3.3: equilibrium family `todaEquilibrium`, `prop_3_2`, `jacobianAt_toda2DField_equilibrium`, `det_sub_smul_one_toda2DField_equilibrium`, `charpoly_toda2DField_equilibrium`, `prop_3_3_repaired_unstable`, `prop_3_3_nonneg_lyapunovStable`, `prop_3_3_literal_refuted`, `toda2D_nonvacuity`.
- [`ChaosControl.lean`](Papers/arxiv_2210_12751/ChaosControl.lean) (Section 4, `main.tex` L281–361):
  - Controlled 2-dimensional fractional Toda lattice `(4.1)`–`(4.4)`: `todaControlParams`, `controlledToda2DField`, `isEquilibrium_controlledToda2DField`, `contDiff_controlledToda2DField`, `controlledToda2DJacobian`, `jacobianAt_controlledToda2DField_equilibrium`, `charpoly_controlledToda2DField_equilibrium`.
  - Proposition 4.1: `prop_4_1_1_i`, `prop_4_1_1_i_tendsto`, `prop_4_1_1_ii_repaired`, `prop_4_1_1_ii_boundary_stable`, `prop_4_1_1_ii_literal_refuted`, `prop_4_1_1_iii`, `prop_4_1_2`.
  - Example 4.1 and joint non-vacuity: `ex_4_1_1`, `ex_4_1_2`, `ex_4_1_3`, `chaosControl_nonvacuity`.
