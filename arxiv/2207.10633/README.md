# Quantum Walk Search with In- and Out-Flows on the Complete Graph (`arXiv:2207.10633v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Yusuke Higuchi, Mohamed Sabri, and Etsuo Segawa**, *"Toward fixed point and pulsation quantum search on graphs driven by quantum walks with in- and out-flows: a trial to the complete graph"* (`arXiv:2207.10633v1`).

## Formalization Notes

The notes below record mathematical discrepancies between specific displayed formulas in `arXiv:2207.10633v1` (`main01.tex`) and the behavior of the underlying quantum walk on $\tilde{K}_N$, together with the Lean 4 counterexamples and amended statements in `namespace Papers.arxiv_2207_10633`.

---

### 1. Summation Domain in the Unnormalized Finding Weight (`main01.tex:151`)

- **Source location (`arXiv:2207.10633v1`, `main01.tex:151` vs. `main01.tex:166-169, 259`)**:
  Section 2 writes the unnormalized finding weight at $u \in V(K_N)$ as
  $$\tilde{\nu}_t(u) = \sum_{a \in A_0 : t(a) = u} |\psi_t(a)|^2,$$
  where Step 1 (`main01.tex:221`) defines $A_0 = \{a \in A : t(a), o(a) \neq u_*\}$. By contrast, Step 1 (`main01.tex:259`) and Step 4 (`main01.tex:381`) evaluate the numerator at $u_*$ as $|\boldsymbol{\alpha}_t(1)|^2 = (N - 1)|a_t|^2$, corresponding to summing over all internal incoming arcs $a \in A$ with $t(a) = u$.
- **Discrepancy and genuine-carrier counterexample**:
  For every $a \in A_0$, $t(a) \neq u_*$, so restricting the sum to $A_0$ (`unnormProbA0`) makes the numerator at $u_*$ identically zero (`unnormProbA0_marked_eq_zero`). Along the infinite dyadic family $N = 2^{k+2}$ ($k \in \mathbb{N}$), `abcSeq_pow_two_odd_num` and `unnormProbA0_pos_denom_and_zero_limit` (`Counterexamples.lean`) show that the total weight $\sum_{v \in V(K_N)} \tilde{\nu}_t^{(A_0)}(v)$ is strictly positive for every $t \ge 1$ (so no division-by-zero convention is invoked), while the normalized probability at $u_*$ is identically $0$ and converges as $t \to \infty$ to $0 \neq 1/2$.
- **Formalization**:
  `unnormProb` (`Setting.lean`) sums over all internal arcs $a \in A$ with $t(a) = u$ (`internalIncomingFinset N u`), under which `tendsto_findingProb_marked`, `limitDist_eq_half`, and `tendsto_limitDist_marked_atTop` establish $\mu_N(u_*) = 1/2$ for all $N \ge 2$ and $\lim_{N\to\infty}\mu_N(u_*) = 1/2$.

---

### 2. Missing Normalization Denominator in Step 1 and Step 4 (`main01.tex:259, 381`)

- **Source location (`arXiv:2207.10633v1`, Step 1 at `main01.tex:259` and Step 4 at `main01.tex:381`)**:
  Line 259 states $\nu_t(u_*) = \|\boldsymbol{\alpha}_t(1)\|^2$ (also using 1-based coordinate `(1)` for 0-based `alphaVec N t 0`), and line 381 concludes that the stationary finding probability at $u_*$ is $1/2$ from $|\boldsymbol{\alpha}_\infty(1)|^2$.
- **Discrepancy and genuine-carrier counterexample**:
  In Section 2 (`main01.tex:154`), $\nu_t(u)$ is the normalized ratio $\tilde{\nu}_t(u) / \sum_{v \in V(K_N)} \tilde{\nu}_t(v)$, whereas $|\boldsymbol{\alpha}_t(0)|^2 = (N - 1)|a_t|^2 = \tilde{\nu}_t(u_*)$ omits the normalization denominator $\|\boldsymbol{\alpha}_t\|^2 = \sum_{j=0}^2 |\boldsymbol{\alpha}_t(j)|^2$. In `norm_denominator_discrepancies` (`Counterexamples.lean`): at $N = 4, t = 1$, $\nu_1(u_*) = 1/4 \neq 3/4 = (\boldsymbol{\alpha}_1)_0^2$; and for every $N \ge 2$, $\mu_N(u_*) = 1/2$ while $(\boldsymbol{\alpha}_\infty)_0^2 = N - 1 \neq 1/2$ and $(\epsilon_N \boldsymbol{\alpha}_\infty)_0^2 = 2 - 2/N \neq 1/2$ (converging to $(\sqrt{2})^2 = 2 \neq 1/2$).
- **Formalization**:
  `unnormProb_marked_eq`, `sum_unnormProb_eq_normSqVec`, and `findingProb_marked_eq` (`Reduction.lean`) divide by `normSqVec (alphaVec N t)` (strictly positive for $N \ge 2, t \ge 1$ by `sum_unnormProb_pos`), giving $\mu_N(u_*) = (N - 1)/(2(N - 1)) = 1/2$ (`limitDist_eq_half`).

---

### 3. Step 2 Perturbation Matrices, Eigenvectors, and Trace Displays (`main01.tex:267, 303, 326-327, 332, 335, 339`)

- **Source location (`arXiv:2207.10633v1`, Step 2 at `main01.tex:267, 303, 326-327, 332, 335, 339`)**:
  1. `main01.tex:267`: displays $T(0)_{2,2} = 2$ instead of $1$.
  2. `main01.tex:303`: displays $(P_{-1})_{1,1} = 1/3$ instead of $1/2$.
  3. `main01.tex:326`: displays $\tilde{T}^{(1)} = P_1 T^{(1)} P_1 = \frac{1}{\sqrt{2}}\begin{bmatrix}0&0&-1\\0&0&1\\1&-1&0\end{bmatrix}$ with opposite overall sign to $P_1 T^{(1)} P_1 = \frac{1}{\sqrt{2}}\begin{bmatrix}0&0&1\\0&0&-1\\-1&1&0\end{bmatrix}$.
  4. `main01.tex:327`: prints $P_1 T^{(1)} P_1$ in place of $P_1 T^{(2)} P_1$ as the leading term of $\tilde{T}^{(2)}$.
  5. `main01.tex:332, 335`: line 332 writes $\boldsymbol{v}_{1,\pm i} = (1/2)[-i, +i, \sqrt{2}]^\top$ for both eigenvectors, omitting the $\mp i, \pm i$ sign alternation for $\boldsymbol{v}_{1,-i} = (1/2)[i, -i, \sqrt{2}]^\top$; line 335 writes $v_{1,\pm}$ instead of $\boldsymbol{v}_{1,\pm i}$ in the first factor of $P_{1,\pm} := v_{1,\pm} v_{1,\pm i}^*$.
  6. `main01.tex:339`: writes $\lambda_{1,\pm}^{(2)} = \mathrm{tr}(\tilde{T}^{(1)} P_{1,\pm}) = -5/4$ instead of $\mathrm{tr}(\tilde{T}^{(2)} P_{1,\pm}) = -5/4$.
- **Genuine-carrier counterexamples (`Counterexamples.lean`)**:
  - `step2_displayed_discrepancies` verifies `TMat 0 2 2 = 1 ≠ 2`, non-idempotence of `printedPMinusOne` ($P^2 \neq P$), and $\mathrm{tr}(\tilde{T}^{(1)} P_{1,+}) = i \neq -5/4$.
  - `step2_reduction_discrepancies` verifies that the negated matrix `-TTildeOneC` (`:326`) satisfies `(-TTildeOneC) *ᵥ vOnePlus = (-i) • vOnePlus ≠ i • vOnePlus`, that `printedTTildeTwoC` (`:327`) satisfies $\mathrm{Im}(\mathrm{tr}(\mathrm{printedTTildeTwoC} \cdot P_{1,+})) = 1 \neq 0$ (so trace $\neq -5/4$), and that using `vOnePlus` for both $\boldsymbol{v}_{1,\pm i}$ (`:332`) fails the $-i$-eigenvector equation and violates $P_1 = \boldsymbol{v}_{1,+i}\boldsymbol{v}_{1,+i}^* + \boldsymbol{v}_{1,-i}\boldsymbol{v}_{1,-i}^*$ (`:334`, since $2 P_{1,+} \neq P_1$).
- **Formalization**:
  `KatoPerturbation.lean` defines `TZero`, `PMinusOne`, `TTildeOneC`, `TTildeTwoC`, `vOnePlus`, `vOneMinus`, `POnePlus`, and `POneMinus` cleanly and proves idempotence, `POnePlus_add_POneMinus`, and Kato's trace identities $\lambda_{-1}^{(1)} = 0$, $\lambda_{-1}^{(2)} = 1/2$ (`kato_eigZero_coeffs`), and $\mathrm{tr}(\tilde{T}^{(2)} P_{1,\pm}) = -5/4$ (`kato_eigOne_second_order`), matching Eqs. (11) and (12).

---

### 4. Step 3 Spectral Decomposition and Step 4 Theorem 1 Formulas (`main01.tex:349, 359-360, 371, 376-379`)

- **Source location (`arXiv:2207.10633v1`, Step 3 at `main01.tex:349, 359-360` and Step 4 at `main01.tex:371, 376-379`)**:
  1. `main01.tex:349`: displays $T(\epsilon) = \lambda_{-1}(\epsilon)P_1(\epsilon) + \lambda_{1,+}(\epsilon)P_{1,+}(\epsilon) + \lambda_{1,-}(\epsilon)P_{1,-}(\epsilon)$, printing $P_1(\epsilon)$ in place of $P_{-1}(\epsilon)$.
  2. `main01.tex:359-360, 371, 376-377`: writes the phase expansion of $(1 - \lambda_{1,\pm}(\epsilon))^{-1}$ as $\pm\frac{i}{\epsilon}e^{\pm \frac{5}{4}i\epsilon(1+O(\epsilon))}$ (plus missing $(\epsilon)$ on $P_{1,+}$ at `:377`), and lines 359–360 (Eq. (14)) also repeat the $e^{-(5/4)\epsilon^2 t}$ modulus decay rate instead of $e^{-(3/4)\epsilon^2 t}$.
  3. `main01.tex:379`: prints $\frac{-1}{\sqrt{2}}[-i, i, 0]^\top$ for $-2\,\mathrm{Im}(P_{1,+}\boldsymbol{b}_0)$.
- **Discrepancies and genuine-carrier counterexamples**:
  1. From $\lambda_{1,\pm}(\epsilon) = 1 \pm i\epsilon - \frac{5}{4}\epsilon^2 + O(\epsilon^3)$, one has $1 - \lambda_{1,\pm}(\epsilon) = \mp i\epsilon(1 \pm \frac{5}{4}i\epsilon + O(\epsilon^2))$, so its reciprocal is $\pm\frac{i}{\epsilon}(1 \mp \frac{5}{4}i\epsilon + O(\epsilon^2)) = \pm\frac{i}{\epsilon}e^{\mp \frac{5}{4}i\epsilon(1+O(\epsilon))}$ with the opposite phase sign.
  2. `step3_4_displayed_discrepancies` (`Counterexamples.lean`) proves that `-POne + POnePlus + POneMinus = 0 ≠ TZero` (`:349`), that for all $0 < \epsilon$ with $\epsilon^2 \le 1/2$ ($N \ge 4$) we have $\mathrm{Re}((1 - \lambda_{1,+}(\epsilon))^{-1}) > 0$ whereas $\mathrm{Re}(\frac{i}{\epsilon}e^{\frac{5}{4}i\epsilon}) = -\sin(\frac{5}{4}\epsilon)/\epsilon < 0$ (while $\mathrm{Re}(\frac{i}{\epsilon}e^{-\frac{5}{4}i\epsilon}) > 0$), and that $\frac{-1}{\sqrt{2}}[-i, i, 0]^\top$ (`:379`) has nonzero imaginary coordinate $0$ equal to $1/\sqrt{2}$ and differs from the real vector $-2\,\mathrm{Im}(P_{1,+}\boldsymbol{b}_0) = [\sqrt{2}, -\sqrt{2}, 0]^\top$.
- **Formalization**:
  `SpectralExpansion.lean` (`TMatC_pow_eq`, `proj_sum_eq_one`) and `MainResults.lean` (`vecC_alphaVec_eq_spectral_bVec`, `neg_two_im_POnePlus_bVec_zero`, `tendsto_eps_smul_alphaInf`) prove the exact Lagrange spectral decomposition and show $-2\,\mathrm{Im}(P_{1,+}\boldsymbol{b}_0) = [\sqrt{2}, -\sqrt{2}, 0]^\top = \lim_{N\to\infty}\epsilon_N \boldsymbol{\alpha}_\infty$.

---

### 5. Step 4 Theorem 2 Proof Formulas (`main01.tex:386-406`)

- **Source location (`arXiv:2207.10633v1`, Step 4 Proof of Theorem 2 at `main01.tex:386-406`)**:
  1. `main01.tex:386` (Eq. (15)): drops the distinct oscillatory phase factors $e^{\pm i\epsilon t}$ inside $\|\boldsymbol{\alpha}_\infty - \boldsymbol{\alpha}_t\|$ and writes the relative exponent $-\frac{3}{4}\epsilon^2 t$ (from $-\frac{5}{4} + \frac{1}{2}$).
  2. `main01.tex:389-390`: equates $\epsilon^2 \ll e^{-3\epsilon^2 t/4}$ with $t < 8|\log\epsilon|/(3\epsilon^2)$.
  3. `main01.tex:393, 396, 398`: repeats the modulus decay factor $e^{-(5/4)\epsilon^2 t(1+o(1))}$ and prefactor $4/(5\epsilon^2)$.
  4. `main01.tex:400, 406`: writes $(3\epsilon)^2 = 9\epsilon^2$ in the denominator $8|\log\epsilon|/(3\epsilon)^2$.
- **Note**:
  Because $|\lambda_{1,\pm}(\epsilon)| = 1 - \frac{3}{4}\epsilon^2 + O(\epsilon^4) = e^{-(3/4)\epsilon^2(1+O(\epsilon))}$ (`norm_eigPlus_bounds`) rather than $1 - \frac{5}{4}\epsilon^2$, factoring out $e^{-\epsilon^2 t / 2}$ in Eq. (15) leaves $e^{-(1/4)\epsilon^2 t}$ rather than $e^{-(3/4)\epsilon^2 t}$, shifting the crossover between $\epsilon^2$ and $e^{-\epsilon^2 t / 4}$ from $8|\log\epsilon|/(3\epsilon^2)$ (and misprinted $8|\log\epsilon|/(3\epsilon)^2$) to $8|\log\epsilon|/\epsilon^2$, and changing $e^{-(5/4)\epsilon^2 t}$ and $4/(5\epsilon^2)$ in lines 393–398 to $e^{-(3/4)\epsilon^2 t}$ and $4/(3\epsilon^2)$. Moreover, the oscillatory factors $e^{\pm i\epsilon t}$ cannot be factored out across the two conjugate modes inside $\|\cdot\|$. The asymptotic conclusion $t(\theta) \in \Theta(|\log\epsilon|/\epsilon^2) = \Theta(N\log N)$ remains true.
- **Formalization**:
  `MixingTime.lean` retains the exact complex eigenvalues for upper bounds (`mixingTime_upper_bound`) and avoids phase cancellation in the lower bound via the exact phase-free Euclidean identity `normSqVec_vPlusLead_re` ($\sum_{i=0}^2 (2\,\mathrm{Re}(z(P_{1,+}(0)\boldsymbol{\alpha}_\infty)_i))^2 = 2(N - 1)\|z\|^2$), proving `mixingTime_lower_bound` and `mixingTime_isTheta`.

---

### 6. Transient Pulsation Profile, Peak Parity, and Step 4 Proof (`main01.tex:192-203, 439, 453-460`)

- **Source location (`arXiv:2207.10633v1`, Theorem 3 at `main01.tex:192-201`, remark at `main01.tex:203`, and proof at `main01.tex:439, 453-460`)**:
  Theorem 3 states that for $t = O(N)$,
  $$\nu_t(u_*) \sim \frac{1}{2}\frac{(1 - c_t \cos[t\sqrt{2/N}])^2}{1 + c_t^2}, \qquad c_t = e^{-(5/2)(t/N)},$$
  and that at $t \sim \pi\sqrt{N/2}$,
  $$\nu_t(u_*) \sim \frac{1}{2}\frac{(1 + e^{-5\pi/(2\sqrt{2N})})^2}{1 + e^{-5\pi/\sqrt{2N}}} > \frac{1}{2},$$
  while line 203 writes $\{\mu_t(u_*)\}_{t>0}$ in place of $\{\nu_t(u_*)\}_{t>0}$.
- **Discrepancies and genuine-carrier counterexamples**:
  1. **Eigenvalue modulus decay rate ($\frac{3}{2N}$ vs. $\frac{5}{2N}$)**: From $\lambda_{1,\pm}(\epsilon) = 1 \pm i\epsilon - \frac{5}{4}\epsilon^2 + O(\epsilon^3)$ (`main01.tex:342`), the complex modulus is
     $$|\lambda_{1,\pm}(\epsilon)| = \sqrt{\left(1 - \tfrac{5}{4}\epsilon^2\right)^2 + \epsilon^2 + O(\epsilon^4)} = \sqrt{1 - \tfrac{3}{2}\epsilon^2 + O(\epsilon^4)} = 1 - \tfrac{3}{4}\epsilon^2 + O(\epsilon^4) = e^{-3/(2N) + O(N^{-2})}$$
     (`norm_eigPlus_bounds` in `SpectralRoots.lean`), rather than $e^{-(5/4)\epsilon^2} = e^{-5/(2N)}$.
  2. **Exponent typo at `main01.tex:439`**: Line 439 prints $e^{-\frac{5}{4}\epsilon t^2}$ (swapping the exponents of $\epsilon$ and $t$) instead of $e^{-\frac{3}{4}\epsilon^2 t}$.
  3. **Leading pulsation vector, cross term, and missing $1/\epsilon^2$ (`main01.tex:453, 456-457, 460`)**:
     Line 453 prints $\frac{i}{\epsilon}[-\sqrt{2}(1 - c_t\cos\epsilon t), \sqrt{2}(1 + c_t\cos\epsilon t), 2\sin\epsilon t]^\top$ in place of the real vector $\frac{1}{\epsilon}[\sqrt{2}(1 - \tilde{c}_t\cos\epsilon t), -\sqrt{2}(1 - \tilde{c}_t\cos\epsilon t), 2\tilde{c}_t\sin\epsilon t]^\top$ ($\tilde{c}_t = e^{-\frac{3}{4}\epsilon^2 t}$), introducing a spurious overall factor of $i$, inverting the signs of coordinates $0$ and $1$, printing $+c_t\cos\epsilon t$ instead of $-c_t\cos\epsilon t$ on coordinate $1$, omitting $\tilde{c}_t$ on coordinate $2$, and using $c_t = e^{-(5/4)\epsilon^2 t}$. Factoring out $\sqrt{2}/\epsilon$ places $\sqrt{2}\tilde{c}_t\sin(\epsilon t)$ in coordinate $2$, giving squared norm $\|\boldsymbol{\alpha}_t\|^2 \sim \frac{2}{\epsilon^2}((1-\tilde{c}_t\cos\epsilon t)^2 + (1-\tilde{c}_t\cos\epsilon t)^2 + 2(\tilde{c}_t\sin\epsilon t)^2) = \frac{4}{\epsilon^2}(1 - 2\tilde{c}_t\cos\epsilon t + \tilde{c}_t^2)$. Line 456 states the normalization constant is $4(1 + c_t^2)$, omitting both the $-2\tilde{c}_t\cos(\epsilon t)$ cross term and the $1/\epsilon^2$ factor (and line 457 omits $1/\epsilon^2$ from both numerator and denominator, while line 460 claims exact `=` at $t = \pi/\epsilon$). Along `peakTime N ~ π √(N/2)`, `tendsto_findingProb_peakTime_half`, `tendsto_printedPulsationPeak_one`, and `not_findingProb_isEquivalent_printedPulsationPeak` (`MainResults.lean`) prove that $\nu_{t_N}(u_*) \to 1/2$ whereas the displayed expression converges to $1$.
  4. **Concrete finite witnesses (`step4_thm3_displayed_discrepancies` in `Counterexamples.lean`)**: For every $N \ge 2$, $\boldsymbol{\alpha}_0 = \boldsymbol{0}$ while coordinate $1$ of `printedStep4AlphaVec` (`:453`) has nonzero imaginary part $2\sqrt{2}/\epsilon_N$; at $N = 10, t = 7$, $\|\boldsymbol{\alpha}_7\|^2 > 8 \ge 4(1 + e^{-(5/4)\epsilon_{10}^2 \cdot 7})^2$ (`:456`), and $e^{-(5/4)\epsilon_{10} \cdot 7^2} < e^{-(3/4)\epsilon_{10}^2 \cdot 7}$ (`:439`).
  5. **Even vs. odd step parity near $\pi\sqrt{N/2}$**: Because the repaired leading profile evaluates to $\frac{1}{2}\frac{(1 + \tilde{c}_t)^2}{1 + 2\tilde{c}_t + \tilde{c}_t^2} = \frac{1}{2}$ when $\cos(\epsilon t) = -1$, the sign of $\nu_t(u_*) - 1/2$ near $\pi\sqrt{N/2}$ is determined at order $O(\epsilon_N)$ by the $(-1)^t$ factor in $1 - \lambda_{-1}(\epsilon_N)^t$. Along `oddPeakTime N = peakTime N + 3 ~ π √(N/2)`, `findingProb_oddPeak_lt_half` (`Pulsation.lean`) proves $\nu_{t_N}(u_*) < 1/2$ for all sufficiently large $N$, and `findingProb_ten_seven_lt_half` (`Counterexamples.lean`) gives the concrete witness $\nu_7(u_*) < 1/2$ on $K_{10}$ ($7 \approx \pi\sqrt{10/2} \approx 7.0248$).
- **Formalization**:
  `pulsationProfile` (`Pulsation.lean`) uses $\tilde{c}_t = e^{-3t/(2N)}$ and denominator $1 - 2\tilde{c}_t\cos(t\sqrt{2/N}) + \tilde{c}_t^2$. `findingProb_pulsation_uniform` proves $|\nu_t(u_*) - \mathrm{pulsationProfile}(N,t)| \le K / \sqrt{N}$ uniformly over $1 \le t \le C N$ for all $N \ge 4$; `findingProb_isEquivalent_pulsationProfile` establishes asymptotic equivalence along any ray $t_N \sim \theta\sqrt{N/2}$ with $\cos\theta \ne 1$; and `findingProb_peak_gt_half` proves $\nu_{t_N}(u_*) > 1/2$ for all sufficiently large $N$ along the even sequence `peakTime N = 2 ⌊(π/2) √(N/2)⌋ ~ π √(N/2)`.

## Source & Attribution

- **Title**: *Toward fixed point and pulsation quantum search on graphs driven by quantum walks with in- and out-flows: a trial to the complete graph*
- **Author(s)**: Yusuke Higuchi, Mohamed Sabri, Etsuo Segawa
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2207.10633 (`arXiv:2207.10633v1`); arXiv math-ph (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, intermediate reductions, spectral perturbation expansions, main theorems, and statement-discrepancy counterexamples from `arXiv:2207.10633v1` are formalized inside `namespace Papers.arxiv_2207_10633` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or conditional conjecture hypotheses.

- Several displayed formulas in `main01.tex` (the summation domain $A_0$ vs. $A$ in $\tilde{\nu}_t(u)$, omitted normalization denominator $\|\boldsymbol{\alpha}_t\|^2$ in Step 1/4, Step 2–3 reduction matrix/projection/phase displays, the transient damping exponent $3/(2N)$ vs. $5/(2N)$ when passing from $\lambda_{1,\pm}(\epsilon) = 1 \pm i\epsilon - \frac{5}{4}\epsilon^2 + O(\epsilon^3)$ to $|\lambda_{1,\pm}(\epsilon)| = 1 - \frac{3}{4}\epsilon^2 + O(\epsilon^4)$, the $-2\tilde{c}_t\cos(t\sqrt{2/N})$ cross term and $1/\epsilon^2$ normalization factor in Theorem 3, and the even-step parity condition for strict peak overshoot $> 1/2$ near $\pi\sqrt{N/2}$) require mathematical repairs. Both the amended theorems and concrete counterexamples to the literal printed expressions are proved in Lean and documented in `## Formalization Notes`.
- Figure 1 (`main01.tex:206-211`, `timecourse.eps`) is an illustrative numerical plot of simulated vertex-finding trajectories at $N = 100$ rather than a separate mathematical claim.

## Mathematical Overview & Module Map

| Module | Contents | Key Declarations |
|:--- |:--- |:--- |
| [`Setting.lean`](Papers/arxiv_2207_10633/Setting.lean) | Semi-infinite tail extension $\tilde{K}_N$ on `SimpleGraph (Fin N × ℕ)`, degrees, graph distance to $K_N$, Grover coin, marked walk operator, stationary state, finding probabilities, and internal $\ell^2$-mixing time | `hedgehogGraph`, `distToCore_eq_snd`, `groverCoinMatrix`, `walkStep`, `walkStep_local_grover`, `walkState`, `stationaryState`, `unnormProb`, `findingProb`, `limitDist`, `internalNorm`, `mixingTime` |
| [`Reduction.lean`](Papers/arxiv_2207_10633/Reduction.lean) | Invariance on inward tail arcs and $A_+ \sqcup A_- \sqcup A_0$, 3D affine master equation $\boldsymbol{\alpha}_{t+1} = T(\epsilon)\boldsymbol{\alpha}_t + \boldsymbol{b}_\epsilon$, exact fixed point $\boldsymbol{\alpha}_\infty$, two-step contraction, pointwise convergence $\Psi_t \to \Psi_\infty$, Theorem 1 ($\mu_N(u_*) = 1/2$), and existence of $t_N(\theta)$ | `abcSeq`, `walkState_inward_tail`, `walkState_internal`, `TMat`, `bVec`, `alphaVec_succ`, `alphaInf_fixed`, `normSqVec_TMat_sq_le`, `tendsto_walkState`, `tendsto_findingProb_marked`, `limitDist_eq_half`, `tendsto_limitDist_marked`, `mixingTime_spec` |
| [`KatoPerturbation.lean`](Papers/arxiv_2207_10633/KatoPerturbation.lean) | Perturbation expansion $T(\epsilon) = T + \epsilon T^{(1)} + \epsilon^2 T^{(2)} + O(\epsilon^3)$, eigenprojections $P_{-1}, P_1, P_{1,\pm}$, reduced resolvents $S_{-1}, S_1$, Kato trace identities ($\lambda_{-1}^{(1)} = 0$, $\lambda_{-1}^{(2)} = 1/2$, $\lambda_{1,\pm}^{(2)} = -5/4$), and exact $3 \times 3$ Cayley–Hamilton theorem | `TZero`, `TOne`, `TTwo`, `TMat_taylor_bound`, `PMinusOne`, `POne`, `SMinusOne`, `SOne`, `kato_eigZero_coeffs`, `TTildeOneC`, `TTildeTwoC`, `POnePlus`, `POneMinus`, `kato_eigOne_second_order`, `TCharPoly`, `TMat_cayley_hamilton`, `TMatC_cayley_hamilton` |
| [`SpectralRoots.lean`](Papers/arxiv_2207_10633/SpectralRoots.lean) | Non-asymptotic localization of $\lambda_{-1}(\epsilon)$ and $\lambda_{1,\pm}(\epsilon)$ for $0 < \epsilon^2 \le 1/2$, modulus $1 - \frac{3}{4}\epsilon^2 + O(\epsilon^4)$, phase $\epsilon + O(\epsilon^3)$, and linear matrix factorization of $T(\epsilon)$ | `eigZero`, `eigZero_spec`, `eigSum_bounds`, `eigProd_bounds`, `eigDisc_bounds`, `eigPlus`, `eigMinus`, `norm_eigPlus_bounds`, `arg_eigPlus_bounds`, `TMatC_factor` |
| [`SpectralExpansion.lean`](Papers/arxiv_2207_10633/SpectralExpansion.lean) | Lagrange eigenprojections $P_{-1}(\epsilon), P_{1,\pm}(\epsilon)$, power decomposition $T(\epsilon)^t$, real error formula for $\boldsymbol{\alpha}_\infty - \boldsymbol{\alpha}_t$, uniform projection norm bounds, and quantitative expansions of $P_{-1}(\epsilon_N)\boldsymbol{\alpha}_\infty$ and $P_{1,+}(\epsilon_N)\boldsymbol{\alpha}_\infty$ | `projZero`, `projPlus`, `projMinus`, `proj_sum_eq_one`, `TMatC_pow_eq`, `alphaInf_sub_alphaVec_spectral`, `projPlus_entry_norm_le`, `vZeroVec_bounds`, `vPlusVec_bounds` |
| [`MixingTime.lean`](Papers/arxiv_2207_10633/MixingTime.lean) | Two-mode decay estimates, phase-free lower bound identity on `vPlusLead`, and Theorem 2 establishing $t_N(\theta) \in \Theta(N \log N)$ for every $\theta > 0$ | `mixingTime_congr`, `internalNorm_diff_two_mode_le`, `internalNorm_diff_le_exp`, `mixingTime_upper_bound`, `normSqVec_vPlusLead_re`, `mixingTime_lower_bound`, `mixingTime_isTheta` |
| [`Pulsation.lean`](Papers/arxiv_2207_10633/Pulsation.lean) | Repaired transient pulsation profile, uniform $O(N^{-1/2})$ approximation over $1 \le t \le C N$, asymptotic equivalence along $t_N \sim \theta\sqrt{N/2}$ ($\cos\theta \ne 1$), strict overshoot $> 1/2$ at even `peakTime N`, and odd-step undershoot $< 1/2$ | `pulsationProfile`, `pulsationProfile_denom_pos`, `norm_eigPlus_pow_sub_le`, `findingProb_pulsation_uniform`, `findingProb_isEquivalent_pulsationProfile`, `peakTime`, `peakTime_isEquivalent`, `findingProb_peak_gt_half`, `oddPeakTime`, `findingProb_oddPeak_lt_half` |
| [`Counterexamples.lean`](Papers/arxiv_2207_10633/Counterexamples.lean) | Concrete witnesses on genuine walk and matrix carriers for the $A_0$ summation-set discrepancy, missing $\|\boldsymbol{\alpha}_t\|^2$ denominator, odd-step evaluation on $K_{10}$ at $t = 7$, and Step 2–4 matrix/eigenvector/phase/pulsation displays | `unnormProbA0_marked_eq_zero`, `unnormProbA0_pos_denom_and_zero_limit`, `norm_denominator_discrepancies`, `findingProb_ten_seven_lt_half`, `printedPMinusOne`, `step2_displayed_discrepancies`, `printedTTildeTwoC`, `step2_reduction_discrepancies`, `step3_4_displayed_discrepancies`, `printedStep4AlphaVec`, `step4_thm3_displayed_discrepancies` |
| [`MainResults.lean`](Papers/arxiv_2207_10633/MainResults.lean) | Induced subgraph embedding `completeGraph (Fin N) ↪g hedgehogGraph N`, Step 3–4 forcing identities and $\epsilon_N \boldsymbol{\alpha}_\infty$ scaling limit, asymptotic refutation of the displayed peak formula, and joint non-vacuity check | `completeGraphEmbedding`, `alphaVec_eq_geom_sum`, `vecC_alphaVec_eq_spectral_bVec`, `PMinusOne_mulVec_bVec_zero`, `neg_two_im_POnePlus_bVec_zero`, `tendsto_eps_smul_alphaInf`, `tendsto_limitDist_marked_atTop`, `not_findingProb_isEquivalent_printedPulsationPeak`, `intended_domain_joint_witness` |
