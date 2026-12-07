# Probabilistic Stability of Randomized Taylor Schemes

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Tomasz Bochacik, *"A note on the
probabilistic stability of randomized Taylor schemes"*, `arXiv:2205.10908v2`
(`AAM.tex`).

## Source & Attribution

- **Title**: *A note on the probabilistic stability of randomized Taylor schemes*
- **Author(s)**: Tomasz Bochacik
- **Copyright**: Copyright © 2022 Tomasz Bochacik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.10908 (`arXiv:2205.10908v2`); DOI:
  https://doi.org/10.1553/etna_vol58s101; *Electron. Trans. Numer. Anal.* 58 (2023), 101–114
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint `arXiv:2205.10908v2`. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, stability functionals, integrability and continuity
lemmas, stability-region characterizations, structural theorems, and counterexamples across
Sections 2–3 and Appendix A of `arXiv:2205.10908v2` (Sections 1 and 4 are narrative introduction
and conclusions). Every declaration is proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external axiom extensions and no open-conjecture
hypotheses.

For a randomized Taylor scheme of order $r \in \mathbb{N}$ applied with step size $h > 0$ to the
linear scalar test equation $z'(t) = \lambda z(t)$, $z(0) = \eta \neq 0$, the numerical iterates
satisfy $v^r_k = \eta \prod_{l=0}^{k-1} f_{r, z}(\tau_l)$ where $z = \lambda h$,
$\tau_0, \tau_1, \dots \stackrel{\text{i.i.d.}}{\sim} U([0, 1])$, and
$$f_{r, z}(t) = \sum_{j=0}^{r+1} \frac{z^j}{j!} + \frac{t^{r+1}}{(r+1)!} z^{r+2}.$$
Defining the functionals
$$F_r(z) = \int_0^1 \lvert f_{r,z}(t) \rvert^2 \, dt, \qquad
  G_r(z) = \int_0^1 \ln \lvert f_{r,z}(t) \rvert \, dt, \qquad
  \hat F_r(z) = \left\lvert \sum_{j=0}^{r+2} \frac{z^j}{j!} \right\rvert,$$
the formalization establishes:

1. **Integrability and continuity (Appendix A, Lemmas 1–4)**: $\ln \lvert f_{r,z}(\tau) \rvert$ is
   square-integrable for all $r \in \mathbb{N}$ and $z \in \mathbb{C}$, and both $F_r$ and $G_r$ are
   continuous on $\mathbb{C}$.
2. **Region characterizations (Eq. (15), Eq. (16), Eq. (17))**:
   - $\mathcal{R}^r_{MS} = \{z \in \mathbb{C} : F_r(z) < 1\}$ (mean-square stability),
   - $\mathcal{R}^r_{AS} = \mathcal{R}^r_{SP} = \{z \in \mathbb{C} : G_r(z) < 0\}$ (asymptotic
     stability and stability in probability coincide),
   - $\mathcal{R}^r_{ref} = \{z \in \mathbb{C} : \hat F_r(z) < 1\}$ (deterministic Taylor method of
     order $r + 2$).
3. **Openness and symmetry (Theorem 1)**: $\mathcal{R}^r_{MS}$, $\mathcal{R}^r_{AS}$,
   $\mathcal{R}^r_{SP}$, and $\mathcal{R}^r_{ref}$ are open in $\mathbb{C}$ and invariant under
   complex conjugation.
4. **Inclusions, boundedness, and left-half-plane covering (Theorem 2)**: For every $r \in \mathbb{N}$,
   $$\mathcal{R}^r_{MS} \subseteq \mathcal{R}^r_{ref} \cap \mathcal{R}^r_{AS} \subseteq
     \mathcal{R}^r_{ref} \cup \mathcal{R}^r_{AS} \subseteq \{z \in \mathbb{C} : \lvert z \rvert < \gamma_r\}$$
   for some $\gamma_r > 0$ (hence no randomized Taylor scheme is $A$-stable), while
   $\mathbb{C}_- \subseteq \bigcup_{r=0}^\infty \mathcal{R}^r_{MS} \subseteq \bigcup_{r=0}^\infty
   \mathcal{R}^r_{AS}$.
5. **Counterexamples (Remarks 2–6)**: Failure of monotonicity in $r$ ($\mathcal{R}^r_\bullet
   \not\subseteq \mathcal{R}^{r+1}_\bullet$), incomparability of $\mathcal{R}^0_{AS}$ and
   $\mathcal{R}^0_{ref}$, non-containment in $\mathbb{C}_-$ for $r = 1$, non-convexity for $r = 1$,
   and topological disconnectedness of $\mathcal{R}^4_{ref}$ and $\mathcal{R}^4_{AS}$.

## Section-to-Module Mapping

| Paper Section & Items (`arXiv:2205.10908v2`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 2: Randomized Taylor scheme, linear test problem, canonical $U([0, 1])^{\mathbb{N}}$ space, stability regions, Remark 1, and functionals $F_r, G_r, \hat F_r$ | `Papers/arxiv-2205.10908/Scheme.lean` | `randTaylorPoly`, `randTaylorPolyDeriv`, `randTaylorStep`, `hasDerivAt_randTaylorPoly`, `localTestSol`, `iteratedDeriv_localTestSol`, `tendsto_exactTestSol_zero_iff`, `ampFactor`, `randTaylorStep_linearTest`, `randTaylorTestIterate`, `randTaylorTestIterate_step`, `msRegion`, `asRegion`, `spRegion`, `refRegion`, `mem_asRegion_iff_ae_forall_eps`, `tendsto_prob_ge_zero_of_tendsto_L2_sq`, `F`, `G`, `hatF`, `F_eq_closedForm` |
| Appendix A: Lemmas 1–4 | `Papers/arxiv-2205.10908/LogIntegrability.lean` | `intervalIntegrable_log_sq_affinePow`, `memLp_two_log_norm_ampFactor`, `integrable_log_norm_ampFactor`, `continuous_F`, `exists_delta_setIntegral_abs_log_pow_sub_lt`, `hMap`, `H`, `G_eq_log_add_H`, `continuous_H`, `continuous_G` |
| Section 3: Region characterizations (Eq. (15), Eq. (16), Eq. (17)), Remark 1 (Section 2) instantiation via Eq. (15), Theorem 1, and Theorem 2 | `Papers/arxiv-2205.10908/StabilityRegions.lean` | `memLp_two_randTaylorTestIterate`, `tendsto_eLpNorm_randTaylorTestIterate_iff`, `mem_msRegion_iff_tendsto_eLpNorm`, `mem_msRegion_iff`, `tendsto_L2_randTaylorTestIterate_iff`, `mem_msRegion_prob_ge_lt`, `mem_asRegion_iff`, `mem_spRegion_iff`, `asRegion_eq_spRegion`, `mem_refRegion_iff`, `isOpen_msRegion`, `isOpen_asRegion`, `isOpen_spRegion`, `isOpen_refRegion`, `star_mem_msRegion_iff`, `star_mem_asRegion_iff`, `star_mem_spRegion_iff`, `star_mem_refRegion_iff`, `msRegion_subset_refRegion_inter_asRegion`, `exists_bound_stabilityRegions`, `not_aStable_msRegion`, `not_aStable_asRegion`, `not_aStable_spRegion`, `not_aStable_refRegion`, `leftHalfPlane_subset_iUnion_msRegion`, `leftHalfPlane_subset_iUnion_asRegion`, `leftHalfPlane_subset_iUnion_spRegion` |
| Section 3: Counterexamples to monotonicity, inclusion, half-plane containment, and convexity (Remarks 2–5), plus discrepancy witnesses | `Papers/arxiv-2205.10908/Counterexamples.lean` | `not_refRegion_subset_succ`, `not_msRegion_subset_succ`, `not_asRegion_subset_succ`, `not_asRegion_subset_refRegion`, `not_refRegion_subset_asRegion`, `witness_posRe_mem_inter`, `not_msRegion_subset_leftHalfPlane`, `not_refRegion_subset_leftHalfPlane`, `not_asRegion_subset_leftHalfPlane`, `union_stabilityRegions_inter_real_subset_neg`, `not_convex_msRegion`, `not_convex_refRegion`, `not_convex_asRegion`, `erratum_eq_F_missing_square`, `erratum_eq_MS_membership_inequivalent` |
| Section 3: Disconnectedness of $\mathcal{R}^4_{ref}$ and $\mathcal{R}^4_{AS}$ (Remark 6), rational interval certificates, and Remark 6 discrepancy witnesses | `Papers/arxiv-2205.10908/AsRegionCertsLeft.lean`, `Papers/arxiv-2205.10908/AsRegionCertsBot.lean`, `Papers/arxiv-2205.10908/Disconnectedness.lean` | `GSegCert`, `checkGSegCert`, `not_isConnected_refRegion_four`, `not_isConnected_refRegion`, `not_isConnected_asRegion_four`, `not_isConnected_asRegion`, `midpoint_z3_z4_not_mem_asRegion_four`, `erratum_remark_connect_fourth_power`, `erratum_remark_connect_z4_not_mem_refRegion` |
| Paper Entrypoint Re-export | `Papers/arxiv-2205.10908.lean` | Re-exports `Scheme`, `LogIntegrability`, `StabilityRegions`, `Counterexamples`, `AsRegionCertsLeft`, `AsRegionCertsBot`, and `Disconnectedness` |

## Formalization Notes

All notes below refer to the compiled LaTeX source `AAM.tex`
(`arXiv:2205.10908v2`). Items 1–3 record minor typographical discrepancies in compiled displays
or remarks, backed by public zero-`sorry` Lean 4 disproofs under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). None of these slips affects the validity of any theorem, lemma,
or qualitative counterexample claim in the paper.

1. **Missing square in the expanded integrand of $F_r(z)$ and $\mathcal{R}^r_{MS}$**
   (`AAM.tex:281`, Eq. (13), and `AAM.tex:286`, Eq. (15), `arXiv:2205.10908v2`):
   Immediately after defining $F_r(z) = \mathbb{E}\lvert f_{r,z}(\tau)\rvert^2 = \int_0^1 \lvert
   f_{r,z}(t)\rvert^2 \, \mathrm{d}t$, the expanded integrand in line 281 and the set
   comprehension in line 286 omit the exponent $2$ on the modulus. The remainder of the paper
   (e.g., the Jensen bound in line 336 and the exact rational values of $F_2(z_b)$ and $F_3(z_b)$
   in line 399) uses the squared modulus, and our definition `F r z := ∫ t in (0 : ℝ)..1,
   ‖ampFactor r z t‖ ^ 2` matches the intended quantity. At $r = 0$ and $z = -5/3$,
   `Papers.arxiv_2205_10908.erratum_eq_F_missing_square` and
   `Papers.arxiv_2205_10908.erratum_eq_MS_membership_inequivalent`
   (`Papers/arxiv-2205.10908/Counterexamples.lean`) prove
   $\int_0^1 \lvert f_{0,-5/3}(t)\rvert \, \mathrm{d}t = 397/450 < 1$ while
   $F_0(-5/3) = 283/243 > 1$, so $-5/3 \notin \mathcal{R}^0_{MS}$.
2. **Fourth-power fractions printed as squared moduli in Remark 6**
   (`AAM.tex:453–456`, `arXiv:2205.10908v2`): For $z_1 = 0.75 + 3.5i$, $z_2 = -0.25 + 2.5i$, and
   $z_m = (z_1 + z_2)/2 = 0.25 + 3i$, the three exact fractions printed for
   $\lvert \sum_{j=0}^6 z^j / j! \rvert^2$ are in fact the fourth powers $\hat F_4(z)^4$; the true
   squared moduli are $\hat F_4(z_1)^2 = 165\,750\,405\,361 / 347\,892\,350\,976 < 1$,
   $\hat F_4(z_2)^2 = 6\,979\,637\,066\,329 / 8\,697\,308\,774\,400 < 1$, and
   $\hat F_4(z_m)^2 = 3\,070\,363\,102\,493 / 1\,739\,461\,754\,880 > 1$.
   `Papers.arxiv_2205_10908.erratum_remark_connect_fourth_power`
   (`Papers/arxiv-2205.10908/Disconnectedness.lean`) proves the exact squared values, confirms they
   differ from the printed fractions, verifies that the printed fractions equal $\hat F_4(z)^4$,
   and confirms $z_1, z_2 \in \mathcal{R}^4_{ref}$ and $z_m \notin \mathcal{R}^4_{ref}$. Full
   topological disconnectedness of $\mathcal{R}^4_{ref}$ is proved in
   `Papers.arxiv_2205_10908.not_isConnected_refRegion_four`.
3. **Variable-label slip in Remark 6** (`AAM.tex:457`,
   `arXiv:2205.10908v2`): After evaluating $z_1 = 0.75 + 3.5i$ and $z_2 = -0.25 + 2.5i$ in lines
   451–456, line 457 writes "$z_3, z_4 \in \mathcal{R}^4_{ref}$" whereas $z_3 = -0.5 + 2i$ and
   $z_4 = 0.25 + 3.25i$ are introduced subsequently in line 459 for $\mathcal{R}^4_{AS}$. Taken
   literally at $z_4 = 0.25 + 3.25i$,
   `Papers.arxiv_2205_10908.erratum_remark_connect_z4_not_mem_refRegion`
   (`Papers/arxiv-2205.10908/Disconnectedness.lean`) proves $\hat F_4(z_4)^2 > 1$ and hence
   $z_4 \notin \mathcal{R}^4_{ref}$. Our disconnectedness proofs
   `Papers.arxiv_2205_10908.not_isConnected_refRegion_four` and
   `Papers.arxiv_2205_10908.not_isConnected_asRegion_four` use $z_1, z_2$ for
   $\mathcal{R}^4_{ref}$ and $z_3, z_4$ for $\mathcal{R}^4_{AS}$, respectively.
4. **Extra square inside the logarithm in Eq. (21)** (`AAM.tex:494`,
   `arXiv:2205.10908v2`): Line 494 writes $\int_0^1 \ln^2 \lvert z_1 t^k + z_2 \rvert^2 \,
   \mathrm{d}t < \infty$, whereas line 498 and the remainder of the proof of Lemma 1
   write $\int_0^1 \ln^2 \lvert z_1 t^k + z_2 \rvert \, \mathrm{d}t$. Since
   $\ln(\lvert w \rvert^2) = 2 \ln \lvert w \rvert$ for $w \neq 0$, the two integrands differ only
   by a constant factor of $4$; `Papers.arxiv_2205_10908.intervalIntegrable_log_sq_affinePow`
   (`Papers/arxiv-2205.10908/LogIntegrability.lean`) formalizes the identity in line 498.
5. **Numerical estimates replaced by exact rational certificates**: In Remarks 2, 3, and 6
   (`AAM.tex:402`, `431`, `460`), the source paper estimates values of $G_r(z)$ numerically using
   `scipy.integrate.quad` in Python. The formalization replaces every numerical quadrature estimate
   with exact, kernel-verified rational bounds and interval certificates in
   `Papers/arxiv-2205.10908/Counterexamples.lean`, `AsRegionCertsLeft.lean`,
   `AsRegionCertsBot.lean`, and `Disconnectedness.lean`, and supplements the non-convexity
   witnesses of Remark 6 with full open-set topological disconnection proofs in $\mathbb{C}$.
