# Formalization of `arXiv:2208.14534`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daniel Lautzenheiser, *A Note on Fourier Eigenfunctions in Four
Dimensions* (`arXiv:2208.14534`, `modularv4.tex`).

## Scope

Every theorem in this formalization is proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with no external megatheorems and no `sorry`s.

- **Section 1 & Section 2 (Proposition 1)**: Formalized completely and verbatim on canonical
  `Mathlib`, `TauCeti`, and `PaperLib` carriers, including Jacobi theta functions
  $\Theta_2, \Theta_3, \Theta_4$, their modular transformations and $q$-expansions, Jacobi's
  fourth-power identity, the modular discriminant $\Delta$, the weight-0 weakly holomorphic modular
  form $\varphi = \Theta_4^{12}(\Theta_3^{12} + \Theta_2^{12}) / \Delta \in M_0^!(\Gamma(2))$,
  functional equations (1)–(2), $q$-expansions (3), the four-arc contour representation of $a(r)$,
  equivalence with the Laplace integral for $r > \sqrt{2}$ and the regularized integral for all
  $r \ge 0$, Schwartz regularity and Fourier invariance $\widehat{f_+} = f_+$ on $\mathbb{R}^4$,
  exact sign radius $r_{f_+} = \sqrt{2}$, and $f_+(0) = 0$ (hence failure of positive definiteness).
- **Section 3 ($-1$ eigenfunction from $E_2$ and $D_4$ checkerboard lattice)**: Formalizes the
  weight-2 quasi-modular Eisenstein series $E_2$, its $S$-transform, functional equation (4), the
  exact divisor-sum expansion of $b(r)$ and its real counterpart $f_-(r) = \mathrm{Re}(i b(r))$,
  the rigorous tempered-distribution $-1$ Fourier eigenfunction theorems $\widehat{b} = -b$ and
  $\widehat{f_-} = -f_-$ in $\mathcal{S}'(\mathbb{R}^4, \mathbb{C})$, formal counterexamples and
  repairs for the three Section 3 discrepancies (missing factor of $i$, $r^{-2}$ origin singularity
  preventing Schwartz/$L^1$ regularity, and sign radius $1/2 \le r_{f_-} \le 1/\sqrt{3} < \sqrt{2}$;
  see [Formalization Notes](#formalization-notes)), and the minimal-norm, self-homothety, and $2^{-1/4}$-rescaling
  properties of the $D_4$ checkerboard lattice and its dual $D_4^*$ on
  `TauCeti.IntegralLattice.checkerboardLattice 4`.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv-2208.14534.lean` | Umbrella module re-exporting all submodules below. |
| `Papers/arxiv-2208.14534/ThetaAndDiscriminant.lean` | `signRadius`, Jacobi theta functions `theta2`/`theta3`/`theta4`, modular $S$/$T$ transforms, Jacobi fourth-power identity, $q$-expansions, and modular discriminant $\Delta$. |
| `Papers/arxiv-2208.14534/ModularPhi.lean` | $\varphi = \Theta_4^{12}(\Theta_3^{12} + \Theta_2^{12}) / \Delta$, functional equations (1)–(2), $\Gamma(2)$ generation & weight-0 invariance, conjugation symmetry, positivity, and $q$-expansions (3). |
| `Papers/arxiv-2208.14534/EigenfunctionPlusContour.lean` | Four-arc Gaussian superposition representation `aContour`, `aContourSchwartz`, real-valuedness of $i a(r)$, and $\widehat{a} = a$ on $\mathcal{S}(\mathbb{R}^4, \mathbb{C})$. |
| `Papers/arxiv-2208.14534/EigenfunctionPlusLaplace.lean` | Laplace integral `aLaplace` for $r > \sqrt{2}$ and equivalence `aLaplace_eq_aContour` via Cauchy contour deformation. |
| `Papers/arxiv-2208.14534/EigenfunctionPlus.lean` | Regularized representation `aReg` for $r \ge 0$, real radial Schwartz function `fPlusSchwartz`, exact `signRadius_fPlusSchwartz` ($= \sqrt{2}$), `fPlus_zero`, `fPlus_not_positive_definite`, and `proposition_plus_eigenfunction`. |
| `Papers/arxiv-2208.14534/QuasiModularContour.lean` | Divisor-sum bounds, Laplace–Gamma identities, and Cauchy–Goursat / Green's theorem contour deformation lemmas. |
| `Papers/arxiv-2208.14534/QuasiModularMinus.lean` | $E_2$ functional equation (4), `bFun`, `fMinus`, exact divisor-sum expansion, Section 3 counterexamples & sign-radius bounds, and $D_4$/$D_4^*$ lattice theorems. |
| `Papers/arxiv-2208.14534/QuasiModularPairing.lean` | Tempered distributions `bTemperedDist` and `fMinusTemperedDist` in $\mathcal{S}'(\mathbb{R}^4, \mathbb{C})$ and their holomorphic Gaussian pairing representation. |
| `Papers/arxiv-2208.14534/QuasiModularFourier.lean` | Strip decay, contour deformation, and tempered-distribution $-1$ Fourier eigenfunction theorems `fourier_bTemperedDist` and `fourier_fMinusTemperedDist`. |

## Source Correspondence

| Source (`modularv4.tex`) | Lean declaration(s) in `Papers.arxiv_2208_14534` |
| :--- | :--- |
| Section 1 (`L233`): sign radius $r_f$ | `signRadius`, `signRadius_nonneg`, `signRadius_le`, `le_signRadius_of_neg` |
| Section 2 (`L246–273`): $\Theta_2, \Theta_3, \Theta_4$, $S$/$T$ laws, $q$-expansions, Jacobi identity, $\Delta$ | `theta2`, `theta3`, `theta4`, `theta2_neg_one_div`, `theta3_neg_one_div`, `theta4_neg_one_div`, `theta2_add_one`, `theta3_add_one`, `theta4_add_one`, `jacobi_theta_fourth_pow_identity`, `discriminant_eq_q_prod`, `discriminant_eq_eta_pow`, `discriminant_hasSum_ramanujanTau`, `discriminant_eq_E₄_cube_sub_E₆_sq`, `discriminant_I_mul_pos` |
| Section 2 (`L300–313`): Eq. (1) & Eq. (2) for $\varphi$ | `phi_functional_eq_d4`, `functional_eq_modified_of_main`, `phi_functional_eq_modified` |
| Section 2 (`L316–363`): Proposition 1, $\Gamma(2)$ invariance, $q$-series Eq. (3) | `phi`, `Gamma_two_eq_closure`, `phiUHP_smul_Gamma_two`, `phiSlashInvariantForm`, `phi_qExpansion_isBigO`, `phi_neg_one_div_qExpansion_isBigO`, `aLaplace_eq_aContour`, `fPlusSchwartz`, `fourier_fPlusSchwartz`, `signRadius_fPlusSchwartz`, `proposition_plus_eigenfunction` |
| Section 2 (`L365–371`): regularized formula for $a(r)$ ($r \ge 0$), $f_+(0) = 0$, not positive definite | `aReg`, `aContour_eq_aReg`, `fPlus_zero`, `fPlusSchwartz_zero`, `fPlus_not_positive_definite` |
| Section 3 (`L377–387`): $E_2$ transform, Eq. (4), $b(r)$, $\widehat{b} = -b$, Section 3 errata | `E2_S_transform`, `E2_quasiModular_functional_eq`, `bFun`, `fMinus`, `bFun_eq_tsum_sigma`, `fMinus_eq_tsum_sigma`, `bTemperedDist`, `fMinusTemperedDist`, `fourier_bTemperedDist`, `fourier_fMinusTemperedDist`, `bFun_one_im_neg`, `tendsto_sq_mul_fMinus_zero`, `not_exists_schwartz_eq_bFun`, `not_exists_schwartz_eq_fMinusVec`, `not_integrable_bFun_euclideanSpace`, `half_le_signRadius_fMinusVec`, `signRadius_fMinusVec_le_one_div_sqrt_three`, `signRadius_fMinusVec_lt_sqrt_two`, `signRadiusSet_neg_fMinusVec_empty` |
| Section 1 (`L238`) & Section 3 (`L387`): $D_4$ and $D_4^*$ minimal norms, homothety, $2^{-1/4}$ scaling | `d4_minimal_norm_sq`, `d4Dual_minimal_norm_sq`, `d4Dual_homothetic_d4`, `d4_scaled_self_dual_minimal_norm` |

## Source & Attribution

- **Title**: *A Note on Fourier Eigenfunctions in Four Dimensions*
- **Author(s)**: Daniel Lautzenheiser
- **Copyright**: Copyright © 2022 Daniel Lautzenheiser (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.14534 (`arXiv:2208.14534v3`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: Daniel Lautzenheiser, *A Note on Fourier Eigenfunctions in Four Dimensions*
(`arXiv:2208.14534`, `modularv4.tex`).

All statements in Section 1 and Section 2 (including the main result, Proposition 1, the modular
identities, the $q$-expansions (3), the regularized representation of $a(r)$, and the sign radius
$r_{f_+} = \sqrt{2}$) hold verbatim as stated in `modularv4.tex`. Three closely linked
discrepancies occur in the concluding `-1` eigenfunction construction of Section 3
(`modularv4.tex:375-387`) for $d = 4$ and $\phi = E_2$; each is formally verified by a
counterexample and sharp repair under standard Lean axioms in
`Papers/arxiv-2208.14534/QuasiModularMinus.lean`, `QuasiModularPairing.lean`, and
`QuasiModularFourier.lean`.

### 1. Missing factor of $i$ in the $d = 4$ integral formula for $b(r)$ (`modularv4.tex:377, 387`)

- **Compiled statement**: Section 3 defines
  $$b(r) = -4 \sin(\pi r^2 / 2)^2 \int_0^{i\infty} \phi(-1/z) z^{d/2 - 2} e^{\pi i r^2 z}\,dz$$
  (`modularv4.tex:377`) and discusses $b(r)$ alongside real-valued radial Fourier eigenfunctions
  with a sign radius (`modularv4.tex:387`).
- **Discrepancy**: Substituting $z = i t$ ($dz = i\,dt$) with $d = 4$ and $\phi = E_2$ produces a
  purely imaginary function $b(r) = -i f_-(r)$, where $f_-(r) = \mathrm{Re}(i b(r))$ is real-valued
  and strictly positive at $r = 1$ (so $\mathrm{Im}(b(1)) < 0$).
- **Formal counterexample**:
  - `Papers.arxiv_2208_14534.bFun_eq_neg_I_mul_fMinus`
  - `Papers.arxiv_2208_14534.bFun_one_im_neg` (`(bFun 1).im < 0`)
- **Repair**: Define the real radial kernel `Papers.arxiv_2208_14534.fMinus`
  ($f_-(r) = \mathrm{Re}(i b(r))$) and `Papers.arxiv_2208_14534.fMinusVec` ($x \mapsto f_-(\|x\|)$),
  analogously to $f_+(r) = i a(r)$ in Section 2.

### 2. Origin singularity and failure of Schwartz and $L^1$ regularity (`modularv4.tex:377, 387`)

- **Compiled statement**: Section 3 asserts that setting $\phi = E_2$ in the integral formula for
  $b(r)$ gives a $-1$ Fourier eigenfunction (`modularv4.tex:387`) in the same setting as Section 1–2
  (where eigenfunctions are integrable / Schwartz functions on $\mathbb{R}^4$).
- **Discrepancy**: Expanding $E_2(-1/(it)) = -t^2 E_2(it) + 6 t / \pi$ term by term yields the
  exact convergent divisor-sum formula (`Papers.arxiv_2208_14534.fMinus_eq_tsum_sigma`,
  `Papers.arxiv_2208_14534.bFun_eq_tsum_sigma`) for every $r > 0$:
  $$f_-(r) = \frac{4 \sin^2(\pi r^2 / 2)}{\pi^3} \left(-\frac{2}{r^6} + \frac{6}{r^4} + 48 \sum_{n=1}^\infty \frac{\sigma_1(n)}{(r^2 + 2n)^3}\right).$$
  Because $\sin^2(\pi r^2 / 2) \sim \pi^2 r^4 / 4$ as $r \to 0^+$, $f_-(r)$ has an inverse-square
  singularity at the origin,
  $$\lim_{r \to 0^+} r^2 f_-(r) = -\frac{2}{\pi},$$
  and for large $r$ decays only like $r^{-4}$ (which is not integrable on $\mathbb{R}^4$). Hence
  neither $b$ nor $f_-$ extends to a Schwartz function on $\mathbb{R}^4$, and $x \mapsto b(\|x\|)$
  is not in $L^1(\mathbb{R}^4)$.
- **Formal counterexamples**:
  - `Papers.arxiv_2208_14534.tendsto_sq_mul_fMinus_zero`
  - `Papers.arxiv_2208_14534.not_exists_schwartz_eq_bFun`
  - `Papers.arxiv_2208_14534.not_exists_schwartz_eq_fMinusVec`
  - `Papers.arxiv_2208_14534.not_integrable_bFun_euclideanSpace`
- **Repair**: Since $b(\|x\|) = O(\|x\|^{-2})$ near $0$ and $O(\|x\|^{-4})$ at infinity, it is
  locally integrable on $\mathbb{R}^4$ and defines canonical tempered distributions
  `Papers.arxiv_2208_14534.bTemperedDist` and `Papers.arxiv_2208_14534.fMinusTemperedDist` in
  $\mathcal{S}'(\mathbb{R}^4, \mathbb{C})$. The `-1` Fourier eigenfunction identity holds
  rigorously in $\mathcal{S}'(\mathbb{R}^4, \mathbb{C})$:
  - `Papers.arxiv_2208_14534.fourier_bTemperedDist` ($\widehat{b} = -b$)
  - `Papers.arxiv_2208_14534.fourier_fMinusTemperedDist` ($\widehat{f_-} = -f_-$)

### 3. Sign radius of the $-1$ eigenfunction is strictly less than $\sqrt{2}$ (`modularv4.tex:387`)

- **Compiled statement**: Section 3 states that setting $\phi = E_2$ "gives a $-1$ eigenfunction
  also with sign radius $\sqrt{2}$" (`modularv4.tex:387`).
- **Discrepancy**: In the exact divisor-sum formula above, the series term is strictly positive for
  all $r > 0$, while $-2 / r^6 + 6 / r^4 = (6 r^2 - 2) / r^6 \ge 0$ for every $r \ge 1/\sqrt{3}$.
  Consequently $f_-(r) \ge 0$ for all $r \ge 1/\sqrt{3}$, whereas $f_-(1/2) < 0$, forcing the sign
  radius to satisfy
  $$\frac{1}{2} \le r_{f_-} \le \frac{1}{\sqrt{3}} < \sqrt{2}.$$
  Moreover, reversing the sign gives $-f_-$, which takes strictly negative values at arbitrarily
  large radii $r = \sqrt{2k + 1}$, so its sign-radius set is empty.
- **Formal counterexamples and sharp bounds**:
  - `Papers.arxiv_2208_14534.fMinus_nonneg_of_one_div_sqrt_three_le`
  - `Papers.arxiv_2208_14534.fMinus_half_neg`
  - `Papers.arxiv_2208_14534.half_le_signRadius_fMinusVec`
  - `Papers.arxiv_2208_14534.signRadius_fMinusVec_le_one_div_sqrt_three`
  - `Papers.arxiv_2208_14534.signRadius_fMinusVec_lt_sqrt_two`
  - `Papers.arxiv_2208_14534.signRadiusSet_neg_fMinusVec_empty`
