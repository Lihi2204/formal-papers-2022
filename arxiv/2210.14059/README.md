# IFS Measures on Generalized Bratteli Diagrams (`arXiv:2210.14059`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies and scope clarifications observed while formalizing Sections 2–4 of Sergey Bezuglyi and Palle E. T. Jorgensen, *"IFS measures on generalized Bratteli diagrams"* (`arXiv:2210.14059`, compiled source `IFS.tex`, lines `1–1720` up to `\end{document}`). Every counterexample and amended theorem below is formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### Summary Table

| Source Item (`IFS.tex`) | Section | Discrepancy in Literal Statement | Concrete Lean Witness | Repaired Lean Theorem(s) |
|:--- |:--- |:--- |:--- |:--- |
| Theorem 2.10 (L573–579) | Section 2.2 | Strict Markov realization (`q_v > 0`, `p_{v,e} > 0`) fails when a tail-invariant probability measure vanishes on some vertex cylinder | `pairedBinaryBlockZeroMeasure` (`Measures.lean`) | `tailInvariant_eq_markovMeasure_iff`, `exists_relaxedMarkovMeasure_of_isTailInvariant` |
| Proposition 2.21 (L1015–1032) | Section 2.4 | Infinite product for `d(m ∘ σ⁻¹)/dm` starts at `i = 1`, omitting the `i = 0` factor | `biasedWalkShiftCounterexampleSeq` (`ShiftInvariant.lean`) | `rnDeriv_map_shift_markovMeasure_ae_eq`, `map_shift_markovMeasure_eq_iff`, `map_shift_markovMeasure_eq_iff_stationary` |
| Proposition 3.2 (L1161–1170) | Section 3.1 | Continuity of the coding map `F` alone does not guarantee full topological support on `X` | `unitQuarterIFSMeasure` (`DiscreteIFS.lean`) | `forall_open_map_symbolicProdMeasure_ne_zero_iff_denseRange` |
| Theorem 3.4 (L1210–1230) | Section 3.2 | `∑_e p_e = 1` (`p_e > 0`) is incompatible with probability `q > 0` when `|V_0| ≥ 2`; `Pq = q` alone does not imply the IFS equation | `not_isIFSMeasure_of_prob_weights_of_prob_measure`, `not_isIFSMeasure_biasedWalkPerturbedMeasure` (`DiscreteIFS.lean`) | `existsUnique_isIFSMeasure_iff`, `isIFSMeasure_iff_cylinder` |
| Theorem 3.5 (L1296–1304) | Section 3.2 | Part (i) requires infinite `V` and summable `p`; part (ii) fails under `∑_e p_e = 1` without column-stochasticity `∑_{r(e)=v} p_e = 1` | `biasedWalkProbEdgeIFSMeasure` (`DiscreteIFS.lean`) | `not_isTailInvariant_of_isIFSMeasure_of_summable`, `isIFSMeasure_map_shift_eq_self_iff` |
| Definition 4.6, Theorem 4.7, & Remarks 4.8–4.9 (L1576–1703) | Section 4.2 | Literal equation (4.4) in Definition 4.6 (and Remark 4.8's `L(ν)`) evaluates `μ` on single-vertex fibers, forcing `μ = 0` for non-atomic `p_2`; shift invariance in Remark 4.9 requires marginal invariance | `unitInterval_literal_ifs_eq_zero`, `unitInterval_literal_operator_univ_eq_zero` (`MeasurableIFS.lean`) | `IsDisintegratedIFS`, `isDisintegratedIFS_harmonic`, `exists_isDisintegratedIFS`, `isDisintegratedIFS_unique`, `isDisintegratedIFS_shift_invariant_iff` |

---

### Detailed Notes, Counterexamples, and Repairs

#### 1. Theorem 2.10 (`IFS.tex:573–579`)

**Source statement**: Every tail-invariant probability measure $\nu$ on the path space $X_B$ equals $m(P_n)$ for a sequence of Markov matrices $(P_n)$ satisfying Definition 2.9 (equations (2.6)–(2.7), lines `533–568`), which enforces $q_v > 0$ for all $v \in V_0$ and $p^{(n)}_{v,e} > 0 \iff s(e) = v$.

**Discrepancy**: Because strict Markov measures assign strictly positive mass `q_{s(e_0)} p^{(0)}_{s(e_0), e_0} ... p^{(n)}_{s(e_n), e_n} > 0` to every cylinder (`markovMeasure_cylinder_pos`), any tail-invariant probability measure that assigns mass zero to some vertex cylinder $[w]$ cannot be realized as `markovMeasure P` for a strict `MarkovMatrixSeq`.

**Counterexample (`Measures.lean`)**: `pairedBinaryDiagram` is the stationary 0-1 diagram on vertex set `ℕ × Bool` consisting of countably many disjoint $2 \times 2$ binary shifts (infinite, 0-1, locally compact, aperiodic, without isolated points). Supporting a Bernoulli $(1/2, 1/2)$ tail-invariant measure strictly on component `0` (`pairedBinaryBlockZeroMeasure`) gives a non-atomic tail-invariant probability measure with `pairedBinaryBlockZeroMeasure (vertCylinder 0 (1, false)) = 0`, whence `not_exists_markovMatrixSeq_pairedBinaryBlockZeroMeasure`.

**Amended statements (`Measures.lean`)**:
- `GenBratteliDiagram.tailInvariant_eq_markovMeasure_iff`: a tail-invariant probability measure `ν` equals `B.markovMeasure P` for some strict `MarkovMatrixSeq B` if and only if `0 < B.tailVector ν n v` for all `n` and `v`.
- `GenBratteliDiagram.exists_relaxedMarkovMeasure_of_isTailInvariant`: every tail-invariant probability measure `ν` equals `B.relaxedMarkovMeasure P` for a `RelaxedMarkovMatrixSeq B` (allowing `P.q v = 0` and allowing outgoing probabilities from zero-mass vertices without imposing strict positivity on every edge).

---

#### 2. Proposition 2.21 (`IFS.tex:1015–1032`)

**Source statement**: For a non-stationary Markov measure $m = m(P_n)$ on a stationary Bratteli diagram with $q P_0 = q$, states that $m$ is $\sigma$-invariant if and only if
$$\prod_{i=1}^\infty \frac{p^{(i+1)}_{s(e_i), r(e_i)}}{p^{(i)}_{s(e_i), r(e_i)}} = 1$$
(also writing $s(i_i)$ in the denominator on lines `1020, 1029` and $q P = q$ on line `1026`).

**Discrepancy**: Computing $m(\sigma^{-1}[e_0, \dots, e_n])$ sums $q_{s(f)} p^{(0)}_{s(f), f}$ over edges $f$ with $r(f) = s(e_0)$, which simplifies to $q_{s(e_0)}$ by $q P_0 = q$, while the remaining factors along $e_0, \dots, e_n$ become $p^{(1)}_{s(e_0), e_0} \cdots p^{(n+1)}_{s(e_n), e_n}$. Dividing by $m([e_0, \dots, e_n]) = q_{s(e_0)} p^{(0)}_{s(e_0), e_0} \cdots p^{(n)}_{s(e_n), e_n}$ yields the finite product starting at **$i = 0$** (`fullRatioPartialProd`), not $i = 1$; the $i = 0$ ratio factor $p^{(1)}_{s(e_0), e_0} / p^{(0)}_{s(e_0), e_0}$ cannot be dropped.

**Counterexample (`ShiftInvariant.lean`)**: `biasedWalkShiftCounterexampleSeq` on `biasedWalkDiagram` takes $q_n = 2^{-(n+1)}$, $P_0 = \mathrm{biasedWalkShiftZeroProb}$ (weights $1/3$ up, $2/3$ down/loop, satisfying $q P_0 = q$), and $P_n = \mathrm{biasedWalkFairProb}$ (weights $1/2, 1/2$) for all $n \ge 1$. Theorem `counterexample_unrepaired_shift_markov` proves that `m` is a non-atomic Borel probability Markov measure on an infinite, stationary, 0-1, irreducible, aperiodic, locally compact diagram without isolated points satisfying `q P_0 = q` and having every $i \ge 1$ partial product equal to `1` everywhere, yet `(m.map shift)(rangeEdge (.up 0)) = 1/4 ≠ 1/6 = m(rangeEdge (.up 0))`.

**Amended statements (`ShiftInvariant.lean`)**:
- `StationaryGenBratteli.rnDeriv_map_shift_markovMeasure_ae_eq`: under `P.IsShiftInvariantInitZero` and `P.IsQuasiStationary`, `d(m ∘ σ⁻¹)/dm` equals `lim_{N → ∞} ∏_{i=0}^{N-1} (p^{(i+1)} / p^{(i)})` `m`-a.e.
- `StationaryGenBratteli.map_shift_markovMeasure_eq_iff` and `map_shift_markovMeasure_eq_iff_stationary`: under `P.IsShiftInvariantInitZero`, `m.map shift = m` iff the $i \ge 0$ partial product `fullRatioPartialProd` tends to `1` `m`-a.e., which holds iff `P.prob n = P.prob 0` for all `n`.

---

#### 3. Proposition 3.2 (`IFS.tex:1161–1170`)

**Source statement**: States that if an IFS $(X; \tau_i, i \in \Lambda)$ admits a coding map $F : \Omega \to X$ and $p$ is a probability vector generating $\mathbb{P} = p^\mathbb{N}$, then $\mu = \mathbb{P} \circ F^{-1}$ is an IFS measure, and moreover if $F$ is continuous then $\mu$ has full support on $X$ (also indexing the finite sum $\sum_{i=1}^N$ when $\Lambda$ may be countable).

**Discrepancy**: Continuity of $F : \Omega \to X$ alone does not ensure that $F(\Omega)$ is dense in $X$: if $F(\Omega)$ misses a nonempty open subset $U \subseteq X$, then $\mu(U) = \mathbb{P}(F^{-1}(U)) = 0$.

**Counterexample (`DiscreteIFS.lean`)**: `unitQuarterIFS` on $X = [0, 1]$ consists of the contractions $\tau_{\mathrm{false}}(x) = x/4$ and $\tau_{\mathrm{true}}(x) = x/4 + 1/4$ with weights $p_{\mathrm{false}} = p_{\mathrm{true}} = 1/2$. Theorem `unitQuarterIFSMeasure_upper_open_eq_zero` verifies that `unitQuarterCoding` is continuous and `unitQuarterIFSMeasure` is a probability IFS measure supported in $[0, 1/3]$, giving mass `0` to the nonempty open set `{x ∈ [0, 1] | 3/4 < x}`.

**Amended statement (`DiscreteIFS.lean`)**:
- `forall_open_map_symbolicProdMeasure_ne_zero_iff_denseRange`: when `∀ i, 0 < p i`, `∑' i, p i = 1`, and `F` is continuous, `(symbolicProdMeasure p).map F` assigns strictly positive measure to every nonempty open subset of `X` if and only if `DenseRange F`.

---

#### 4. Theorem 3.4 (`IFS.tex:1210–1230`)

**Source statement**: On a generalized stationary 0-1 diagram $B$, assumes a probability vector $p = (p_e : e \in E)$ (`p_e > 0`, `\sum_e p_e = 1`), a Borel probability full measure $\nu$ on $X_B$, and positive probability vector $q_w = \nu([w]) > 0$, and states $\nu = \sum_{e \in E} p_e (\nu \circ \tau_e^{-1})$ iff $P q = q$, i.e. $q_w = \sum_{e : s(e) = w} p_{s(e), r(e)} q_{r(e)}$.

**Discrepancies**:
1. **Probability normalization conflict**: Summing $q_w = \sum_{e : s(e)=w} p_e q_{r(e)}$ over all $w \in V_0$ gives $\sum_{w \in V_0} q_w = \sum_{e \in E} p_e q_{r(e)}$. Whenever $|V_0| \ge 2$ and $q_v > 0$ with $\sum_v q_v = 1$, every $q_v < 1$, so $\sum_e p_e q_{r(e)} < \sum_e p_e = 1$, contradicting $\sum_w q_w = 1$. Thus `\sum_e p_e = 1` (`p_e > 0`) is incompatible with any positive probability solution $q$ on a diagram with at least two vertices (`not_tsum_outEdges_eq_of_prob_weights`, `not_isIFSMeasure_of_prob_weights_of_prob_measure`). (Indeed, (3.5) is a stationary eigenrelation where edge weights are unconstrained in global sum, or normalized per incoming target vertex rather than globally.)
2. **Insufficient converse**: Fixing any positive vector $q$ solving $q_w = \sum_{s(e)=w} p_e q_{r(e)}$ does not force an arbitrary full-support non-atomic probability measure $\nu$ with $\nu([w]) = q_w$ to satisfy the IFS equation unless $\nu$ also satisfies the cylinder product law (3.6), i.e. $\nu([e_0, \dots, e_{n-1}]) = p_{e_0} \cdots p_{e_{n-1}} q_{r(e_{n-1})}$.

**Counterexamples (`DiscreteIFS.lean`)**:
- `not_isIFSMeasure_of_prob_weights_of_prob_measure` proves no probability measure with $\nu([w]) > 0$ for all $w$ can be an IFS measure for strictly positive edge weights summing to $1$ whenever `Nontrivial B.V`.
- `not_isIFSMeasure_biasedWalkPerturbedMeasure` constructs a non-atomic, full-support Borel probability stationary Markov measure `biasedWalkPerturbedMeasure` on `biasedWalkDiagram` whose level-`0` vertex masses `geomHalfVertWeights` satisfy the eigenrelation for `biasedWalkColStochWeights`, yet `¬ biasedWalkDiagram.IsIFSMeasure biasedWalkPerturbedMeasure biasedWalkColStochWeights`.

**Amended statements (`DiscreteIFS.lean`)**:
- `StationaryGenBratteli.existsUnique_isIFSMeasure_iff`: for arbitrary `p : B.E → ℝ≥0` and `q : B.V → ℝ≥0` (removing the global `∑_e p_e = 1` restriction and generalizing beyond 0-1 diagrams), there exists a unique measure `ν` satisfying `B.IsIFSMeasure ν p` and `ν (vertCylinder 0 w) = q w` iff `∀ w, ∑' e : outEdges 0 w, p e * q (B.r e) = q w`.
- `StationaryGenBratteli.isIFSMeasure_iff_cylinder`: when `∀ w, ν (vertCylinder 0 w) < ⊤`, `B.IsIFSMeasure ν p` holds iff both the vertex eigenrelation and the cylinder product formula hold.

---

#### 5. Theorem 3.5 (`IFS.tex:1296–1304`)

**Source statement**: Let $B$ be an irreducible generalized stationary Bratteli diagram and $\nu$ be the IFS measure from Theorem 3.4; states unconditionally that (i) $\nu$ is not tail-invariant, and (ii) $\nu$ is shift-invariant.

**Discrepancies**:
1. **Part (i) scope (`Infinite B.V` + summable `p`)**: The proof in `IFS.tex:1307–1331` uses `p` being a summable probability vector and implicitly requires infinitely many vertices/edges so constant matrix entries contradict summability. On a finite one-vertex irreducible diagram (e.g., the binary full shift with $1$ vertex and $2$ self-loops, $p_0 = p_1 = 1/2$, $q_0 = 1$), the uniform Bernoulli IFS measure IS tail-invariant. Under `[Infinite B.V]` and `Summable (fun e ↦ (p e : ℝ))` (with `∀ e, 0 < p e`, `∃ w₀, 0 < ν([w₀])`, and `∀ w, ν([w]) < ⊤`), non-tail-invariance holds (`not_isTailInvariant_of_isIFSMeasure_of_summable`, `not_isTailInvariant_of_isIFSMeasure_of_tsum_eq_one`).
2. **Part (ii) domain restriction**: The proof in `IFS.tex:1337–1348` treats $\tau_e$ as globally defined so $\sigma \circ \tau_e = \mathrm{id}$ everywhere and factors out $\sum_{e \in E} p_e = 1$. Because $\tau_e$ is restricted to $D_e = [r(e)]$, each term contributes $p_e \nu(D_e \cap A)$, summing to $\int_A (\sum_{r(e) = s(x_0)} p_e) \, d\nu(x)$. Thus shift-invariance requires the **incoming column sums** $\sum_{r(e) = v} p_e = 1$ (for vertices $v$ with $\nu([v]) \neq 0$), which cannot hold for a probability vector $\sum_{e \in E} p_e = 1$ when $|V_0| \ge 2$ (`∑_{v} ∑_{r(e)=v} p_e = ∑_e p_e = 1`).

**Counterexample (`DiscreteIFS.lean`)**: `biasedWalkProbEdgeIFSMeasure` is a full-support, $\sigma$-finite IFS measure on `biasedWalkDiagram` with strictly positive probability weights `biasedWalkProbEdgeWeights` (`∑' e, p e = 1`), and `biasedWalkProbEdgeIFSMeasure_map_shift_ne` proves `μ.map shift ≠ μ`. Conversely, `biasedWalkColStochIFSMeasure` uses column-stochastic weights (`∑_{r(e)=v} p_e = 1` for all `v`) to produce a concrete non-atomic probability IFS measure on `biasedWalkDiagram` that IS shift-invariant (`map_shift_biasedWalkColStochIFSMeasure`) and NOT tail-invariant (`not_isTailInvariant_biasedWalkColStochIFSMeasure`).

**Amended statement (`DiscreteIFS.lean`)**:
- `StationaryGenBratteli.isIFSMeasure_map_shift_eq_self_iff`: for any IFS measure `ν` with `∀ v, ν (vertCylinder 0 v) < ⊤`, `ν.map B.shift = ν` if and only if `∀ v, ν (vertCylinder 0 v) ≠ 0 → ∑' e : inEdges 0 v, (p e : ℝ≥0∞) = 1`.

---

#### 6. Definition 4.6, Theorem 4.7, and Remarks 4.8–4.9 (`IFS.tex:1576–1703`)

**Source statement**: Definition 4.6 (`IFS.tex:1576–1587`, equation (4.4)) defines a Borel measure $\mu$ on $\mathcal{X}_{\mathcal{B}}$ to be an IFS measure with respect to $p$ if $\mu = \int_E \mu \circ \tau_e^{-1} \, dp(e)$. Theorem 4.7 states $\mu$ is an IFS measure iff $q(x) = \mu(\mathcal{X}_{\mathcal{B}}(x))$ satisfies $\int_{X_1} p(x, dy) q(y) = q(x)$ (4.5), while Remark 4.8 proposes proving existence as a fixed point of $L(\nu) = \int_E \nu \circ \tau_e^{-1}\, dp(e)$ on $\mathrm{Lip}_1$, and Remark 4.9 states that $\mu$ is shift-invariant.

**Discrepancies**:
1. **Collapse of the literal un-disintegrated integral equation (`eq_zero_of_literal_mbd_ifs`)**: Because $\tau_e$ has domain $D_e = \mathcal{X}_{\mathcal{B}}(e.2)$ (a single fiber), $(\mu \circ \tau_e^{-1})(A) = \mu(\tau_e^{-1}(A) \cap \mathcal{X}_{\mathcal{B}}(e.2)) \le \mu(\mathcal{X}_{\mathcal{B}}(e.2))$. Any $\sigma$-finite measure $\mu$ on $\mathcal{X}_{\mathcal{B}}$ has at most countably many $y \in X$ with $\mu(\mathcal{X}_{\mathcal{B}}(y)) > 0$ (`sigmaFinite_countable_pos_fiber`). Hence, whenever the second marginal `p.snd` of `p` has no atoms (`NullSingletonClass p.snd`), the integrand vanishes `p`-a.e. for every measurable $A$ and every $\sigma$-finite $\mu$:
   $$\int_E \mu(\tau_e^{-1}(A) \cap D_e)\, dp(e) = 0.$$
   In particular, the only $\sigma$-finite solution to the literal equation (4.4) is $\mu = 0$, and the literal Hutchinson operator $L(\nu)$ in Remark 4.8 sends every $\sigma$-finite measure $\nu$ identically to $0$ (`unitInterval_literal_ifs_eq_zero`, `unitInterval_literal_operator_univ_eq_zero`).
2. **Disintegrated repair (`IsDisintegratedIFS`)**: Notice that in the source's own cylinder calculation ((4.6), lines `1639–1645`), the proof replaces $\mu$ on fibers by its conditional disintegration $y \mapsto \mu_y$ from (4.3) so that $\mu(A) = \int_X \mu_x(A)\, dp_1(x)$ and $\mu(A) = \int_E \mu_{e.2}(\tau_e^{-1}(A) \cap D_e)\, dp(e)$. Under this disintegrated definition (`IsDisintegratedIFS`), the length-2 cylinder formula (`isDisintegratedIFS_cyl2`) and equivalence with `p.condKernel`-harmonicity (`isDisintegratedIFS_harmonic`, `exists_isDisintegratedIFS`, `isDisintegratedIFS_unique`) hold faithfully.
3. **Shift-invariance condition in Remark 4.9**: Evaluating $\mu(\sigma^{-1}(A))$ for a disintegrated IFS measure gives $\int_{X} \int_{X} \mu_y(A)\, dp(x, dy)\, dp_1(x) = \int_X \mu_y(A)\, dp_2(y)$ rather than $\int_X \mu_x(A)\, dp_1(x)$. Thus shift-invariance holds iff $q(y)\, dp_2(y) = \int p(x, \cdot)\, q\, dp_1(x)$ integrated against $C$, i.e., when $q \equiv 1$, iff `p.snd = p.fst` (`isDisintegratedIFS_shift_invariant_iff`, `isDisintegratedIFS_shift_invariant_iff_one`).

**Counterexamples & Witnesses (`MeasurableIFS.lean`)**:
- `unitInterval_literal_ifs_eq_zero` and `unitInterval_literal_operator_univ_eq_zero` establish the zero-collapse on the full measurable Bratteli diagram over $[0, 1]$ with product Lebesgue measure `unitIntervalProdLebesgue`.
- `unitInterval_exists_shift_invariant_disintegratedIFS` constructs a nontrivial Borel probability disintegrated IFS measure on `unitIntervalBD` for `unitIntervalProdLebesgue` with $q \equiv 1$ that is shift-invariant and satisfies $\mu([C_0, C_1]) = \mathrm{vol}(C_0) \cdot \mathrm{vol}(C_1)$.

---

### Minor Typographical / Scoping Formalization Notes

- **Definition 2.1 (`IFS.tex:322`)**: Condition `(v)` writes "$i > 1$" for surjective range $r$; the formalization (`GenBratteliDiagram.surjective_r`) follows the accompanying text ("every row and every column of $F_i$ has non-zero entries") at every $i \ge 0$.
- **Proposition 2.18 (`IFS.tex:916–921`)**: The equivalence $\mu \circ \sigma^{-1} = \mu \iff \forall v,\, H^{(1)}_v = \lambda$ assumes every $t_v > 0$ (automatic from $t \neq 0$ when $B$ is irreducible, `map_shift_perronMeasure_eq_iff_of_isIrreducible`; proved generally under `∀ v, 0 < t v` in `map_shift_perronMeasure_eq_iff`).
- **Theorem 2.20 (`IFS.tex:984`)**: Display typo $q P = P$ in the statement for $q P = q$, matching the proof in lines `987–1005` and formalized in `map_shift_stationaryMarkovMeasure_eq_iff`.
- **Remark 4.5 (`IFS.tex:1525–1540`)**: The prose switches $r$ and $s$ when writing vertical fibers $r(s^{-1}(x))$ / $r^{-1}(x)$ and projection $\widehat{p}(\cdot) = p(s^{-1}(\cdot))$; `remark_edge_disintegration` (`MeasurableBD.lean`) uses the unambiguous first-coordinate marginal `p.fst` and conditional kernel `p.condKernel`.

## Source & Attribution

- **Title**: *IFS measures on generalized Bratteli diagrams*
- **Author(s)**: Sergey Bezuglyi, Palle E. T. Jorgensen
- **Copyright**: Copyright © 2022 Sergey Bezuglyi, Palle E. T. Jorgensen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.14059 (`arXiv:2210.14059v1`); arXiv math.DS (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source scope**: Formalizes all definitions, lemmas, propositions, and theorems in Sections 2–4 of the compiled LaTeX source `IFS.tex` (compiled lines `1–1720`, stopping at `\end{document}` and excluding lines `1721–1829`). Zero figures or ancillary files appear in the source.
- **Notes on passing prose remarks**:
  1. **Remark 2.17** (`IFS.tex:875–887`): bounded-size Cuntz–Krieger algebra $\mathcal{O}_A$ representations (for which the preprint states *"We omit the details"*) are an omitted remark in the source itself.
  2. **Remark 2.19** (`IFS.tex:960–968`): we formalize the equivalence $\mu \circ \sigma^{-1} \sim \mu$ and the two-sided Radon–Nikodym bounds $\lambda^{-1} \le d(\mu \circ \sigma^{-1})/d\mu \le M\lambda^{-1}$ (`absolutelyContinuous_map_shift_perronMeasure`, `rnDeriv_map_shift_perronMeasure_bounds`), without constructing the unspecified invariant measure $\mu'$ mentioned in passing prose.
  3. **Remark 3.3** (`IFS.tex:1187–1204`): the stationary 0-1 edge-diagram equivalence and path-space homeomorphism (`edgeZeroOneDiagram`, `edgeZeroOnePathHomeomorph`) are formalized in full; the non-stationary sentence in the remark uses level-dependent vertex sets $V_n = E_n$, whereas `GenBratteliDiagram` fixes a single countable vertex type `V` across levels (matching Definition 2.1).
  4. **Remark 4.8** (`IFS.tex:1674–1697`): we prove (`unitInterval_literal_operator_univ_eq_zero`) that the literal un-disintegrated Hutchinson operator $L(\nu) = \int_E \nu \circ \tau_e^{-1}\, dp(e)$ vanishes identically for every $\sigma$-finite measure $\nu$ when the second marginal $p_2$ is non-atomic; existence and uniqueness of positive solutions proceed instead via the repaired disintegrated equation (`IsDisintegratedIFS`, `exists_isDisintegratedIFS`, `isDisintegratedIFS_unique`).
- **Discrepancies and repairs**: Statement discrepancies identified during formalization (Theorem 2.10, Proposition 2.21, Proposition 3.2, Theorem 3.4, Theorem 3.5, and Theorem 4.7 / Remarks 4.8–4.9) are documented with compiling counterexamples on concrete infinite generalized and measurable Bratteli diagrams and sharp amended theorems in `## Formalization Notes`.

## Canonical Upstream Carriers Reused

- Countable Borel equivalence relations and partial Borel pseudogroup invariance (`Setoid.IsCountableBorel`, `PartialBorelEquiv`, `IsMeasurePreserving`) are imported from `PaperLib.Dynamics.OrbitEquivalence.BorelEquivalence`.
- Note that `Dynamics.BratteliDiagram` (`PaperLib.Dynamics.BratteliVershik.Basic`) requires finite vertex and edge sets at every level and a unique root vertex, whereas generalized Bratteli diagrams (`GenBratteliDiagram`) have countably infinite vertex and edge sets and stationary measurable diagrams (`StationaryMeasurableBratteli`) live over uncountable `StandardBorelSpace` vertex spaces.
- Probability and measure-theoretic machinery (`PolishSpace`, `PiNat`, `StandardBorelSpace`, `Kernel.trajMeasure`, `Measure.condKernel`, Radon–Nikodym derivatives, martingale convergence `tendsto_ae_condExp`, and `Measure.infinitePi`) is built directly on `Mathlib`.

## Module Inventory

| Module | Sections (`IFS.tex`) | Main Content |
|:--- |:--- |:--- |
| [`Papers/arxiv-2210.14059.lean`](Papers/arxiv_2210_14059/) | Sections 2–4 | Public module entrypoint re-exporting all eight modules |
| [`Basic.lean`](Papers/arxiv_2210_14059/Basic.lean) | §2.1, §2.3–2.4 primitives | `GenBratteliDiagram`, `StationaryGenBratteli`, `RootPath`, `dim`, ultrametric Polish `PathSpace`, local compactness and non-isolation, `IsIrreducible`, `tailSetoid`, `IsAperiodic`, `tau`, `shift`, `natShiftDiagram`, `biasedWalkDiagram` |
| [`TailInvariant.lean`](Papers/arxiv_2210_14059/TailInvariant.lean) | §2.2 (Def 2.7, Thm 2.8) | `IsTailInvariant`, `tailVector`, equivalence with `tailSetoid.IsMeasurePreserving`, `A_n μ^{(n+1)} = μ^{(n)}`, unique Ionescu–Tulcea trajectory reconstruction |
| [`Measures.lean`](Papers/arxiv_2210_14059/Measures.lean) | §2.2 (Def 2.9, Thms 2.10–2.11) | `MarkovMatrixSeq`, `StationaryMarkovMatrix`, `RelaxedMarkovMatrixSeq`, `pairedBinaryDiagram` counterexample to unconditional strict Markov realization, sharp positivity criterion, stationary Perron measures (`perronMeasure`, `biasedWalkPerronMeasure`, `summableWalkPerronMeasure`) |
| [`Semibranching.lean`](Papers/arxiv_2210_14059/Semibranching.lean) | §2.3 (Def 2.12, Prop 2.14, Lem 2.15, Thm 2.16) | `SemibranchingFamily`, `IsSaturated`, `IsCuntzKrieger`, `edgeCKMatrix`, de Possel cylinder-ratio convergence via martingale convergence, `IsQuasiStationary`, RN formulas, `biasedWalkQuasiStationarySeq` |
| [`ShiftInvariant.lean`](Papers/arxiv_2210_14059/ShiftInvariant.lean) | §2.4 (Prop 2.18, Rem 2.19, Thm 2.20, Prop 2.21) | Shift preimage fibers, Perron shift-invariance (`H^{(1)}_v = λ`) and two-sided RN bounds, stationary Markov `qP = q`, repaired `i ≥ 0` non-stationary Markov theorem, `biasedWalkShiftCounterexampleSeq` counterexample to `i ≥ 1` |
| [`DiscreteIFS.lean`](Papers/arxiv_2210_14059/DiscreteIFS.lean) | §3 (Def 3.1, Prop 3.2, Rem 3.3, Thms 3.4–3.5) | `IsGlobalIFSMeasure`, contraction coding, `DenseRange` support characterization + `unitQuarterIFSMeasure` counterexample, `edgeZeroOneDiagram`, `StationaryGenBratteli.IsIFSMeasure`, sharp Thm 3.4 & Thm 3.5 repairs, `biasedWalkColStochIFSMeasure` and `biasedWalkProbEdgeIFSMeasure` |
| [`MeasurableBD.lean`](Papers/arxiv_2210_14059/MeasurableBD.lean) | §4.1, §4.2 (Defs 4.1 & 4.3, Thm 4.4, Rem 4.5) | `MeasurableBratteli`, `StationaryMeasurableBratteli`, `pathDist`, cylinder `π`-system and measure uniqueness, `σ`-finite Simmons disintegration (`simmonsDisintegration`, `simmonsDisintegration_unique`), `remark_edge_disintegration`, `pathSpace_xi_disintegration` |
| [`MeasurableIFS.lean`](Papers/arxiv_2210_14059/MeasurableIFS.lean) | §4.2 (Def 4.6, Thm 4.7, Rems 4.8–4.9) | Collapse of literal un-disintegrated IFS on non-atomic `p.snd` (`eq_zero_of_literal_mbd_ifs`, `unitInterval_literal_operator_univ_eq_zero`), `IsDisintegratedIFS`, Doob `h`-transform + Ionescu–Tulcea existence and uniqueness, shift-invariance criterion (`p.snd = p.fst` for `q ≡ 1`) |

## Build & Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2210_14059'
lake exe axioms --module 'Papers.arxiv_2210_14059'
```
