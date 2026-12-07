# Continuous relay fusion frame in Hilbert spaces (`arXiv:2212.14708v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Fakhr-dine Nhari and Mohamed Rossafi,
*"Continuous relay fusion frame in Hilbert spaces"* (`arXiv:2212.14708v1`, `math.FA`, 2022-12-28;
compiled source in `main.tex`).

## Formalization Notes

All citations refer to the compiled LaTeX source
`main.tex` of
Fakhr-dine Nhari and Mohamed Rossafi, *"Continuous relay fusion frame in Hilbert spaces"*
(`arXiv:2212.14708v1`, 2022-12-28). Every substantive mathematical discrepancy documented below is
accompanied by a compiling counterexample inside `Papers/arxiv_2212_14708/` under all standing
assumptions of the paper, together with the corresponding amended theorem.

### Section 2: Continuous Relay Fusion Frames and Operators

1. **Lemma 2.3 (`main.tex:120` vs. `main.tex:127`) — missing square-integrability hypothesis**
   - *Printed statement*: asserts weak convergence of
     $\int_\Omega \int_{\Omega_w} \alpha_{w,v} \pi_{W_w} \Lambda_w^* f_{w,v}\,d\mu(v)\,d\mu(w)$
     for every family $\{f_{w,v}\}$ with $f_{w,v} \in V_{w,v}$, whereas the proof at `main.tex:127`
     assumes $f \in \bigl(\int_\Omega \int_{\Omega_w} \oplus V_{w,v}\bigr)_{l^2}$.
   - *Counterexample*: [`Operators.lean`](Papers/arxiv_2212_14708/Operators.lean) `counterexample_lem2_1_missing_l2`
     constructs a Bessel relay fusion family on $H = \mathbb{C}$, $(\Omega, \mu) = (\mathbb{N}, \text{count})$
     with $\alpha_{n, ()} = (n + 1)^{-1}$ and constant section $f_{n, ()} = 1$, for which the
     synthesis integrand is not weakly integrable (divergent harmonic series).
   - *Repair*: `weaklyIntegrableWithBound_relaySynthesisIntegrand` and
     `norm_weakIntegral_relaySynthesisIntegrand_le` require `IsSquareIntegrableSection` on $f$.

2. **Theorem 2.6 (`main.tex:154-160`) — analysis operator domain / square-integrability**
   - *Printed statement*: states $\mathcal{R}$ is a relay fusion frame iff $T_{\mathcal{R}}$ is
     injective and has closed range without first requiring $T_{\mathcal{R}}$ to land in
     $\bigl(\int_\Omega \int_{\Omega_w} \oplus V_{w,v}\bigr)_{l^2}$ (i.e., pointwise
     square-integrability / Bessel boundedness).
   - *Counterexample*: [`Operators.lean`](Papers/arxiv_2212_14708/Operators.lean) `counterexample_thm2_1_unbounded_not_in_l2`
     exhibits an injective measurable family $\Lambda_n f = (n + 1) f_n$ on $\ell^2(\mathbb{N}, \mathbb{C})$
     whose analysis sections fail to be square-integrable.
   - *Repair*: `isContinuousRelayFusionBessel_iff_forall_integrable` proves via the closed-graph
     theorem and Fatou's lemma that pointwise square-integrability is equivalent to Bessel
     boundedness, and `isContinuousRelayFusionFrame_iff_injective_and_isClosed_range` proves the
     closed-range characterization for any Bessel family.

3. **Theorem 2.8 (`main.tex:194-212`) — $\sigma$-finiteness and omitted squares on line 210**
   - *Printed statement*: the equivalence between Bessel bound $B$ and boundedness of the weak
     synthesis operator of norm $\le \sqrt{B}$ omits $\sigma$-finiteness of the product measure in the
     converse direction, and `main.tex:210` prints
     $\int_\Omega \int_{\Omega_w} \alpha_{w,v}^2 \|P_{V_{w,v}} \Lambda_w \pi_{W_w} f\|^2 \le \|T_{\mathcal{R}}^*\| \|f\| \le \sqrt{B} \|f\|$
     (missing the squares on the middle and right-hand terms).
   - *Counterexamples*: [`Operators.lean`](Papers/arxiv_2212_14708/Operators.lean) `counterexample_thm2_2_not_sigmaFinite`
     constructs an $S$-finite non-$\sigma$-finite measure $\mu = \sum_{n \in \mathbb{N}} \delta_{()}$
     on $\mathrm{Unit}$ where the $L^2$ direct integral reduces to $\{0\}$ (so the weak synthesis
     operator is $0$ of norm $0 \le \sqrt{1}$) while the Bessel integral diverges;
     `counterexample_thm2_2_unsquared_bound` refutes the unsquared bound at $B = 1$, $f = 2$.
   - *Repair*: `isContinuousRelayFusionBesselWithBound_iff_weakSynthesis` and
     `isContinuousRelayFusionBesselWithBound_iff_exists_synthesisCLM` include `[SigmaFinite (μ ⊗ₘ κ)]`.

### Section 3: Duality and Operator Transforms

4. **Subsection 3.1 (`main.tex:278-299`) — $v$-dependence of $\widetilde{\Lambda}$ and global frame operator decomposability**
   - *Printed statement*: writes $\widetilde{\Lambda}_w = S_{\mathcal{F}_{\mathcal{K}}}^{-1} P_{V_{w,v}} \Lambda_w$
     as $v$-independent and applies a global frame operator $S_{\mathcal{F}_{\mathcal{K}}}$ on
     $\mathcal{K} = \bigl(\int_\Omega \oplus K_w\bigr)_{l^2}$ fiberwise inside $K_w$ without a
     fiberwise-decomposability hypothesis.
   - *Counterexample*: [`Duality.lean`](Papers/arxiv_2212_14708/Duality.lean) `counterexample_sec3_1_v_dependence_and_embedding`
     shows both that $\widetilde{\Lambda}$ depends nontrivially on $v$ when $V_{w,v}$ varies with
     $v$, and that for a $(2, 8)$-Hilbert frame on the two-fiber `AmbientL2Space` ($\mathbb{C}^2$),
     $S_{\mathcal{F}_{\mathcal{K}}}^{-1}$ maps the $w = 0$ fiber out of its canonical slice
     embedding `ambientSliceToAmbientL2`.
   - *Repair*: `globalDualOp`, `globalDual_isGenContinuousRelayFusionFrameWithBounds`, and
     `globalDual_reconstruction_{left,right}` use the $v$-dependent generalized predicate
     `IsGenContinuousRelayFusionFrameWithBounds` and a fiberwise-decomposable frame operator with
     uniform Loewner bounds $0 < C_1 \le C_2$.

5. **Subsection 3.2 (`main.tex:303-322`) — uniform local frame bounds across $\Omega$**
   - *Printed statement*: uses $\max_{w \in \Omega} \|S_w^{-1}\|^2$ and
     $\min_{w \in \Omega} \|S_w\|^{-2}$ (`main.tex:312, 316`) without uniform positive bounds across
     non-compact / infinite $\Omega$.
   - *Counterexample*: [`Duality.lean`](Papers/arxiv_2212_14708/Duality.lean) `counterexample_sec3_2_nonuniform_local_bounds`
     exhibits a $(1, 1)$-Parseval relay fusion frame on $\ell^2(\mathbb{N}, \mathbb{C})$ with local
     frames $F_{\text{loc}, n} = (n + 1)$ on $\mathbb{C}$ having $\inf_n \|S_n\|^{-2} = 0$, for
     which the local dual fails to be a generalized relay fusion frame.
   - *Repair*: `localDual_isGenContinuousRelayFusionFrameWithBounds` assumes uniform bounds
     $0 < C_1 \le C_2$ and countable measurable local frame families.

6. **Subsection 3.3, Theorem 3.6 (`main.tex:361-365`) — $\alpha_{w,v}^2$ exponent mismatch**
   - *Printed statement*: combines the $\alpha_{w,v}^2$-weighted synthesis identity
     $f = \int_\Omega \int_{\Omega_w} \alpha_{w,v}^2 \pi_{W_w} \Lambda_w^* g_{w,v}\,d\mu(v)\,d\mu(w)$
     with the unweighted norm $\int_\Omega \int_{\Omega_w} \|g_{w,v}\|^2$ on the left and
     $\|g_{w,v} - \alpha_{w,v}^2 P_{V_{w,v}} \mathring{\Lambda}_w \pi_{\mathring{W}_w} f\|^2$ on
     the right.
   - *Counterexample*: [`CanonicalDual.lean`](Papers/arxiv_2212_14708/CanonicalDual.lean) `counterexample_thm3_6_alpha_sq_typo`
     on $H = \mathbb{C}$, $\alpha = 2$, $f = 4$, $g = 1$ verifies all stated hypotheses while the
     printed equality becomes $1 = 4 + 9$.
   - *Repair*: `canonicalDual_minimal_norm` (unweighted $L^2$ synthesis with factor $\alpha_{w,v}$)
     and `canonicalDual_minimal_norm_weighted` ($\alpha_{w,v}^2$-weighted synthesis with
     $\alpha_{w,v}^2 \|g_{w,v}\|^2$ and $\alpha_{w,v}^2 \|g_{w,v} - P_{V_{w,v}} \mathring{\Lambda}_w \pi_{\mathring{W}_w} f\|^2$).

7. **Subsection 3.3, Example 3.7 (`main.tex:378`) — sign typo $+1/2$ vs. $-1/2$**
   - *Printed statement*: after deriving the Parseval identity using $S_{\mathcal{R}}^{-1/2}$ in
     `main.tex:375-377`, the concluding sentence drops the minus signs and writes
     $\{S_{\mathcal{R}}^{1/2} W_w, V_{w,v}, \Lambda_w \pi_{W_w} S_{\mathcal{R}}^{1/2}, \alpha_{w,v}\}$.
   - *Counterexample*: [`CanonicalDual.lean`](Papers/arxiv_2212_14708/CanonicalDual.lean) `counterexample_ex3_7_sqrt_not_parseval`
     shows on $H = \mathbb{C}$, $\alpha = 2$ ($S_{\mathcal{R}} = 4I$, $S_{\mathcal{R}}^{1/2} = 2I$)
     that the $+1/2$ tuple evaluates to $16 \|f\|^2$ rather than $\|f\|^2$.
   - *Repair*: `parsevalDual_isParsevalContinuousRelayFusionFrame` and `parsevalDualFrameCLM_eq_id`
     using `ContinuousLinearMap.invSqrt`.

8. **Subsection 3.3, Theorem 3.8 (`main.tex:381, 389, 425-426`) — unadapted $\Lambda_w$ and self-referential RHS**
   - *Printed statement*: transforms $W_w \mapsto Q W_w$ while leaving $\Lambda_w$ unchanged, and at
     `main.tex:425-426` writes $\|(Q^{-1})^*\|^2 Q S_{\mathcal{R}_Q} Q^*$ (with $S_{\mathcal{R}_Q}$
     instead of $S_{\mathcal{R}}$) on the right-hand side.
   - *Counterexamples*: [`OperatorTransforms.lean`](Papers/arxiv_2212_14708/OperatorTransforms.lean)
     `counterexample_thm3_8_unchanged_lambda` (a $(1, 1)$-Parseval frame on $\mathbb{C}^2$ with
     coordinate swap $Q$ where unchanged $\Lambda_w$ yields $S_{\mathcal{R}_Q} = 0$) and
     `counterexample_thm3_8_printed_rhs_self_ref` ($Q = \mathrm{diag}(2, 1)$ on $\mathbb{C}^2$, where
     the corrected upper bound with $S_{\mathcal{R}}$ holds while the printed RHS with
     $S_{\mathcal{R}_Q}$ fails at $f = (1, 4)$).
   - *Repair*: `domainTransform_isContinuousRelayFusionFrameWithBounds` and
     `normalizedDomainTransform_loewner` adapt $\Lambda_w \mapsto \Lambda_w \pi_{W_w} Q^*$, and
     `domainTransform_unchanged_id_frame_and_loewner` recovers the unchanged-$\Lambda$ statement in the
     trivial-relay case $K_w = H$, $V_{w,v} = H$, $\Lambda_w = \mathrm{id}_H$.

9. **Subsection 3.3, Theorem 3.9 (`main.tex:429, 434, 442, 450, 454`) — unadapted $\Lambda_w$ and uniform bounds on $Q_w, Q_w^{-1}$**
   - *Printed statement*: transforms $V_{w,v} \mapsto Q_w V_{w,v}$ while leaving $\Lambda_w$ unchanged,
     and uses $\min_{w \in \Omega}$ / $\max_{w \in \Omega}$ (`main.tex:442, 454`) without uniform
     operator-norm bounds over $\Omega$.
   - *Counterexamples*: [`OperatorTransforms.lean`](Papers/arxiv_2212_14708/OperatorTransforms.lean)
     `counterexample_thm3_9_unchanged_lambda` (single-fiber unitary swap on $\mathbb{C}^2$),
     `counterexample_thm3_9_unbounded_Q_no_lower_bound` ($Q_n = (n + 1) I$ on $\ell^2(\mathbb{N})$,
     causing the adapted family to lose any positive lower frame bound), and
     `counterexample_thm3_9_unbounded_Qinv_not_bessel` ($Q_n = (n + 1)^{-1} I$ on $\ell^2(\mathbb{N})$,
     causing the adapted family to fail the Bessel property).
   - *Repair*: `fiberTransform_isContinuousRelayFusionFrameWithBounds` uses adapted
     $\Lambda_w \mapsto (Q_w^{-1})^* \Lambda_w$ and uniform bounds $\|Q_w\| \le M_1$,
     $\|Q_w^{-1}\| \le M_2$, with exact $(A, B)$-preservation for fiberwise unitaries in
     `fiberUnitaryTransform_isContinuousRelayFusionFrameWithBounds`.

### Section 4: Perturbation Stability

10. **Theorem 4.1 (`main.tex:459-466`) — $A$ vs. $C$ in the upper bound and parameter signs**
    - *Printed statement*: prints the upper frame bound as
      $B \bigl(\frac{1 + A + \varepsilon / \sqrt{B}}{1 - D}\bigr)^2$ (`main.tex:465`) with $A$ in
      place of $C$ (whereas the proof at `main.tex:479` derives $C$), and omits the nonnegativity
      conditions $0 \le C, \varepsilon$.
    - *Counterexamples*: [`Perturbation.lean`](Papers/arxiv_2212_14708/Perturbation.lean)
      `counterexample_thm4_1_upper_bound_A_vs_C` ($H = \mathbb{C}$, $K = \mathbb{C}^2$,
      $A = B = 1/25$, $C = 3/4$, $D = \varepsilon = 0$: printed upper bound $676/15625 < 1/16$),
      `counterexample_thm4_1_neg_C` ($C = -2$), and
      `counterexample_thm4_1_neg_eps` ($\varepsilon = -2$).
    - *Repair*: `isContinuousRelayFusionFrameWithBounds_of_perturbation` states the proved upper
      bound $B \bigl(\frac{1 + C + \varepsilon / \sqrt{B}}{1 - D}\bigr)^2$ with $0 \le C, \varepsilon$,
      `[Nontrivial H]` (automatically forcing $0 < 1 + D$ and compatibility of the bounds), and
      joint measurability of $Z$, while `isContinuousRelayFusionFrame_of_perturbation` holds
      unconditionally for all $H$.

11. **Theorem 4.2 (`main.tex:487-490`) — unsquared bounds $\sqrt{C} - \sqrt{A}$ and $\sqrt{C} + \sqrt{B}$**
    - *Printed statement*: states the perturbed frame bounds as $\sqrt{C} - \sqrt{A}$ (negative
      whenever $C < A$) and $\sqrt{C} + \sqrt{B}$ (`main.tex:489`), whereas the proof at
      `main.tex:499, 503` derives $(\sqrt{A} - \sqrt{C})^2$ and $(\sqrt{B} + \sqrt{C})^2$.
    - *Counterexample*: [`Perturbation.lean`](Papers/arxiv_2212_14708/Perturbation.lean)
      `counterexample_thm4_2_unsquared_bounds` ($H = \mathbb{C}$, $\alpha = 2$, $A = B = 4$, $C = 1$
      gives $\sqrt{C} - \sqrt{A} = -1 < 0$ and $\sqrt{C} + \sqrt{B} = 3 < 4$).
    - *Repair*: `isContinuousRelayFusionFrameWithBounds_of_const_perturbation` proves the squared
      bounds $(\sqrt{A} - \sqrt{C})^2$ and $(\sqrt{B} + \sqrt{C})^2$.

### Notational Typos Handled Quietly in Lean Signatures

- `main.tex:96, 459`: frame tuple notations omit $\Lambda_w$ or print $\nu_{w,v}$ instead of
  $\alpha_{w,v}$, and `main.tex:459, 463` print $v \in \Omega$ / $v \in \omega$ instead of
  $v \in \Omega_w$.
- `main.tex:100` (Definition 2.1, item (3)): strong measurability of $P_{V_{w,v}} f$ for
  $f \in K_w$ across varying $w$ is formalized via `StronglyMeasurableFiberSubspace` with respect
  to a fundamental measurable sequence `eK`.
- `main.tex:103, 122, 130, 143, 150, ...`: reuses $d\mu(v)\,d\mu(w)$ (and occasionally reverses the
  differential order relative to the outer/inner integrals); formalized canonically via a base
  measure $\mu$ on $\Omega$ and transition kernel $\kappa$ from $\Omega$ to $\Omega_1$ via
  $\mu \otimes_m \kappa$.
- `main.tex:165, 190, 260, 301, 346, 370`: drops the square on $\alpha_{w,v}$ (`main.tex:165, 190`),
  drops $\alpha'_{w,v}$'s square (`main.tex:260`), omits $\Lambda_w$ (`main.tex:190`), or abbreviates
  $P_{V_{w,v}}$ as $P_{w,v}$.
- `main.tex:254-267` (Theorem 2.11): composes $T_{\mathcal{R}'}^* T_{\mathcal{R}} = I_H$ across
  families with distinct fiber subspaces $V_{w,v}$ and $V'_{w,v}$ via canonical embedding into
  `AmbientL2Space`, while the explicit bounds $1/B'$ and $1/B$ add `[Nontrivial H]` (forcing
  $0 < B, B'$) alongside the unconditional `isContinuousRelayFusionFrame_of_leftInv_ambient`.
- Measurability of transformed/perturbed families (`Z_{w,v}` in Section 4, measurability of local
  frames and fiberwise operators in Section 3) and standard non-triviality/non-negativity standing
  assumptions are stated explicitly where needed.

## Source & Attribution

- **Title**: *Continuous relay fusion frame in Hilbert spaces*
- **Author(s)**: Fakhr-dine Nhari, Mohamed Rossafi
- **Copyright**: Copyright © 2022 Fakhr-dine Nhari, Mohamed Rossafi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.14708 (`arXiv:2212.14708`, version `arXiv:2212.14708v1`, 2022-12-28); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, lemmas, propositions, theorems, and examples in
`main.tex` (lines 58–506, up to `\end{document}`) are formalized
inside `namespace Papers.arxiv_2212_14708` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

Statement discrepancies discovered in `arXiv:2212.14708v1` (missing hypotheses, index-vs-weight
discrepancies, exponent typos, and a misprinted upper perturbation bound) are documented in
`## Formalization Notes`, proved false as printed via compiling counterexamples on genuine Hilbert
space carriers, and proved in amended form under sharp standing assumptions:

- **Section 1 → Section 2 fusion embedding**: proved under `[SeparableSpace H]` (or equivalently
  when `W` is weakly measurable) so `(Ω, μ)` supports a fundamental measurable sequence `eH`.
- **Measurable field of separable fiber Hilbert spaces `{K_w}_{w ∈ Ω}`**: formalized via a
  countable Dixmier fundamental measurable sequence `eK : ℕ → ∀ w : Ω, K w`
  (`MeasureTheory.IsFundamentalMeasurableSeq eK`, matching the separability assumption on `K_w` in
  Definition 2.1, `main.tex:96`) to ground fiberwise section measurability
  (`IsMeasurableSection`), joint subspace projection measurability (`StronglyMeasurableFiberSubspace`),
  and the direct integral `DirectIntegralL2` (`AmbientL2Space`, `RelayL2Space`), while leaving
  the ambient Hilbert space `H` unrestricted (without `[SeparableSpace H]`) outside the Section 1
  fusion embedding.
- **Two-stage measure space `(Ω, μ)` and `(Ω_w, μ_w)`**: modeled via `(μ : Measure Ω)` with
  `SFinite μ` and `(κ : Kernel Ω Ω₁)` with `IsSFiniteKernel κ` so the composition product `μ ⊗ₘ κ`
  is nontrivial and `Measure.integral_compProd` applies; the reverse implication of Theorem 2.8
  additionally carries `[SigmaFinite (μ ⊗ₘ κ)]` (verified sharp by
  `counterexample_thm2_2_not_sigmaFinite`).
- **Duality & operator transforms (Section 3)**: global/local duals (`Subsections 3.1–3.2`) are
  stated with uniform positive frame bounds `0 < C₁ ≤ C₂` over `Ω` on fiberwise-decomposable global
  frame operators (`v`-dependent duals via `IsGenContinuousRelayFusionFrameWithBounds`); domain and
  fiber operator transforms (`Theorems 3.8–3.9`) adapt `Λ_w` cleanly via Găvruță's identity and
  impose uniform operator-norm bounds `M₁, M₂` across non-compact `Ω` (while also covering the
  unchanged-`Λ_w` trivial-relay specialization `K_w = H, V_{w,v} = ⊤, Λ_w = id_H`).

## Module Map

### Paper Formalization (`Papers.arxiv_2212_14708`)

- [`Bundle.lean`](Papers/arxiv_2212_14708/Bundle.lean): unconditional completeness `completeSpace_directIntegralL2` of
  `MeasureTheory.DirectIntegralL2`, product lifts `liftFiberSeq`, joint fiber-subspace measurability
  `StronglyMeasurableFiberSubspace`, and `AmbientL2Space` / `RelayL2Space`.
- [`Defs.lean`](Papers/arxiv_2212_14708/Defs.lean): canonical and `v`-dependent continuous relay fusion Bessel/frame
  predicates, tight/Parseval predicates, accessor APIs, and `Measure.integral_compProd` equivalences.
- [`FrameOperators.lean`](Papers/arxiv_2212_14708/FrameOperators.lean): bounded linear analysis (`genRelayAnalysisCLM` /
  `relayAnalysisCLM`), synthesis (`genRelaySynthesisCLM` / `relaySynthesisCLM`), and frame
  (`genRelayFrameCLM` / `relayFrameCLM`) operators.
- [`Operators.lean`](Papers/arxiv_2212_14708/Operators.lean): Section 1 continuous fusion frame embedding, Lemma 2.3,
  Proposition 2.5, Theorems 2.6, 2.8–2.11, and Section 2 counterexamples.
- [`Duality.lean`](Papers/arxiv_2212_14708/Duality.lean): Lemma 3.1 (`gavruta_projection_lemma`), Subsection 3.1 global
  continuous relay dual (`globalDualSubspace`, `globalDualOp`, `ambientSliceToAmbientL2`),
  Subsection 3.2 local continuous relay dual (`localFrameEquiv`, `localDualSubspace`,
  `localDualOp`), and Subsection 3.1–3.2 counterexamples.
- [`CanonicalDual.lean`](Papers/arxiv_2212_14708/CanonicalDual.lean): Subsection 3.3 canonical dual (`\mathring{\mathcal{R}}`,
  Theorems 3.4–3.6), Parseval square-root frame (`Example 3.7` via `ContinuousLinearMap.invSqrt`),
  and exponent-formalization note counterexamples.
- [`OperatorTransforms.lean`](Papers/arxiv_2212_14708/OperatorTransforms.lean): Subsection 3.3 domain operator transform
  `Q ∈ B(H)` (`Theorem 3.8`) and fiber operator transforms `Q_w ∈ B(K_w)` (`Theorem 3.9`), unitary
  specializations, and counterexamples.
- [`Perturbation.lean`](Papers/arxiv_2212_14708/Perturbation.lean): Section 4 perturbation stability theorems (`Theorems 4.1–4.2`),
  counterexamples for misprinted bounds/signs, and non-tight concrete witnesses on
  `EuclideanSpace ℂ (Fin 2)` and `lp (fun _ : ℕ ↦ ℂ) 2`.

### Reusable Shared Foundations

- [`PaperLib/Topology/LocallyCompactGroupLie/MeasurableBundle.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/LocallyCompactGroupLie/MeasurableBundle.lean):
  `MeasureTheory.IsFundamentalMeasurableSeq`, `IsMeasurableSection`, `DirectIntegralL2`.
- [`PaperLib/Analysis/InnerProductSpace/ContinuousFusion.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/InnerProductSpace/ContinuousFusion.lean):
  `InnerProductSpace.WeaklyMeasurable`, `IsWeakContinuousFrameWithBounds`,
  `StronglyMeasurableSubspace`, `IsContinuousFusionFrameWithBounds`, and strong/weak Pettis
  measurability reductions.
- [`PaperLib/Analysis/InnerProductSpace/WeakIntegral.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/InnerProductSpace/WeakIntegral.lean):
  `InnerProductSpace.WeaklyIntegrable`, `InnerProductSpace.weakIntegral`, and Loewner two-sided
  positive operator invertibility.
- [`PaperLib/Analysis/InnerProductSpace/GavrutaProjection.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/InnerProductSpace/GavrutaProjection.lean):
  `ContinuousLinearMap.gavruta_starProjection_adjoint`, `ContinuousLinearEquiv` projection identities,
  Neumann-series representation `gavrutaIterOp`, and `MeasureTheory.stronglyMeasurable_starProjection_map`.
- [`PaperLib/Analysis/SeipSamplingInterpolation/HilbertFrame.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SeipSamplingInterpolation/HilbertFrame.lean):
  `InnerProductSpace.IsBesselFamily`, `InnerProductSpace.IsHilbertFrame`, and `frameEquiv`.
- [`PaperLib/Analysis/InnerProductSpace/PositivePerturbation.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/InnerProductSpace/PositivePerturbation.lean):
  `ContinuousLinearMap.invSqrt` and `CFC.sqrt` functional calculus identities.

## Source Correspondence Summary

| Source item (`main.tex`) | Primary Lean declarations |
|:--- |:--- |
| Sec. 1, Def. 1.1 (`main.tex:68-78`) | `InnerProductSpace.WeaklyMeasurable`, `IsWeakContinuousFrameWithBounds`, `isWeakContinuousFrameWithBounds_count_iff` |
| Sec. 1, Def. 1.2 (`main.tex:79-89`) | `InnerProductSpace.StronglyMeasurableSubspace`, `IsContinuousFusionFrameWithBounds`, `isContinuousRelayFusionFrameWithBounds_of_fusion` |
| Sec. 2, Def. 2.1 (`main.tex:95-108`) | `StronglyMeasurableFiberSubspace`, `IsContinuousRelayFusionBesselWithBound`, `IsContinuousRelayFusionFrameWithBounds`, `*_iff_iterated` |
| Sec. 2, Def. 2.2 (`main.tex:110-118`) | `completeSpace_directIntegralL2`, `fiberSubspaceSeq`, `AmbientL2Space`, `RelayL2Space` |
| Sec. 2, Lem. 2.3 (`main.tex:119-132`) | `relaySynthesisIntegrand`, `weaklyIntegrableWithBound_relaySynthesisIntegrand`, `norm_weakIntegral_relaySynthesisIntegrand_le` |
| Sec. 2, Def. 2.4 (`main.tex:133-139`) | `relayAnalysisCLM`, `relaySynthesisCLM` |
| Sec. 2, Prop. 2.5 (`main.tex:140-152`) | `genRelaySynthesisCLM_mk`, `relaySynthesisCLM_mk`, `relaySynthesisCLM_mk_of_frame` |
| Sec. 2, Thm. 2.6 (`main.tex:154-185`) | `isContinuousRelayFusionBessel_iff_forall_integrable`, `isContinuousRelayFusionFrame_iff_injective_and_isClosed_range` |
| Sec. 2, Def. 2.7 (`main.tex:187-192`) | `relayFrameCLM`, `re_inner_relayFrameCLM_self` |
| Sec. 2, Thm. 2.8 (`main.tex:194-212`) | `isContinuousRelayFusionBesselWithBound_iff_weakSynthesis`, `isContinuousRelayFusionBesselWithBound_iff_exists_synthesisCLM` |
| Sec. 2, Thm. 2.9 (`main.tex:213-237`) | `smul_one_le_relayFrameCLM`, `relayFrameCLM_le_smul_one`, `isUnit_relayFrameCLM`, `relayFrameEquiv` |
| Sec. 2, Thm. 2.10 (`main.tex:238-253`) | `relayFrame_reconstruction_left`, `relayFrame_reconstruction_right` |
| Sec. 2, Thm. 2.11 (`main.tex:254-267`) | `isContinuousRelayFusionFrameWithBounds_of_leftInv_ambient`, `isContinuousRelayFusionFrameWithBounds_of_leftInv` |
| Sec. 3, Lem. 3.1 (`main.tex:269-274`) | `gavruta_projection_lemma` |
| Sec. 3.1, Thm. 3.2 (`main.tex:275-299`) | `globalDualSubspace`, `globalDualOp`, `globalDual_isGenContinuousRelayFusionFrameWithBounds`, `globalDual_reconstruction_{left,right}` |
| Sec. 3.2, Thm. 3.3 (`main.tex:300-322`) | `localFrameEquiv`, `localDualSubspace`, `localDualOp`, `localDual_isGenContinuousRelayFusionFrameWithBounds`, `localDual_reconstruction_{left,right}` |
| Sec. 3.3, Thm. 3.4 (`main.tex:323-342`) | `canonicalDualSubspace`, `canonicalDualOp`, `canonicalDual_isContinuousRelayFusionFrameWithBounds` |
| Sec. 3.3, Thm. 3.5 (`main.tex:343-359`) | `canonicalDualFrameCLM_eq_ringInverse`, `relayFrameCLM_comp_canonicalDualFrameCLM`, `canonicalDual_reconstruction_{left,right}` |
| Sec. 3.3, Thm. 3.6 (`main.tex:360-372`) | `canonicalDual_minimal_norm`, `canonicalDual_minimal_norm_weighted` |
| Sec. 3.3, Ex. 3.7 (`main.tex:373-379`) | `parsevalDualSubspace`, `parsevalDualOp`, `parsevalDual_isParsevalContinuousRelayFusionFrame`, `parsevalDualFrameCLM_eq_id` |
| Sec. 3.3, Thm. 3.8 (`main.tex:380-427`) | `domainTransformSubspace`, `domainTransformOp`, `domainTransform_isContinuousRelayFusionFrameWithBounds`, `normalizedDomainTransform_loewner` |
| Sec. 3.3, Thm. 3.9 (`main.tex:428-456`) | `fiberTransformSubspace`, `fiberTransformOp`, `fiberTransform_isContinuousRelayFusionFrameWithBounds`, `fiberUnitaryTransform_isContinuousRelayFusionFrameWithBounds` |
| Sec. 4, Thm. 4.1 (`main.tex:458-481`) | `isContinuousRelayFusionFrameWithBounds_of_perturbation`, `isContinuousRelayFusionFrame_of_perturbation` |
| Sec. 4, Thm. 4.2 (`main.tex:482-506`) | `isContinuousRelayFusionFrameWithBounds_of_const_perturbation` |
