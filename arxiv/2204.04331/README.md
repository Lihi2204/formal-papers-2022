# Boundedness of the Fractional Hardy–Littlewood Maximal Operator on Variable $\ell^{p(\cdot)}(\mathbb{Z})$ Spaces

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms) of the definitions, modular and norm estimates,
discrete Calderón–Zygmund decomposition, and strong/weak variable-exponent maximal inequalities
from A. Sri Sakti Swarup and A. Michael Alphonse, *The boundedness of Fractional Hardy-Littlewood
maximal operator on variable $\ell^{p(\cdot)}(\mathbb{Z})$ spaces using Calderon-Zygmund
decomposition*.

## Formalization Notes

All citations below refer to the compiled LaTeX source `main.tex`
(preprint dated May 19, 2022, up to `\end{document}` at line 1150; `arXiv:2204.04331`,
`CC0 1.0`). Each discrepancy listed below corresponds to a compiled statement or proof step that
does not hold verbatim under the stated hypotheses, together with a compiling Lean counterexample
(under standard Lean axioms) satisfying all standing assumptions of the paper and the repaired
formalization.

---

### 1. Lemma 2.3 (, `main.tex` lines 381–390): Endpoint `p_- = 1` in conjugate equivalence

* **Source statement**: For $\{q(n)\}$ satisfying $\frac{1}{p(n)} + \frac{1}{q(n)} = 1$ for all
  $n \in \mathbb{Z}$ and $1 \le p_- \le p(n) \le p_+ < \infty$, Lemma 2.3 asserts equivalence of
  (1) $p(\cdot) \in LH_\infty(\mathbb{Z})$, (2) $\frac{1}{p(\cdot)} \in LH_\infty(\mathbb{Z})$,
  (3) $\frac{1}{q(\cdot)} \in LH_\infty(\mathbb{Z})$, and (4) $q(\cdot) \in LH_\infty(\mathbb{Z})$.
* **Note**: When $p_- = 1$ (with $p(n) > 1$ everywhere so $q(n)$ is finite), $p(\cdot)$ and
  $1/p(\cdot)$ can belong to $LH_\infty(\mathbb{Z})$ with $p_\infty = 1$ while $q(n) \to \infty$
  is unbounded and fails $q(\cdot) \in LH_\infty(\mathbb{Z})$, and $1/q(n) \to 0$ fails
  $1/q(\cdot) \in LH_\infty(\mathbb{Z})$ (since Definition 2.2 requires positive asymptotic limit
  $r_\infty > 0$).
* **Lean counterexamples**: `Papers.arxiv_2204_04331.sak_lem_LH_infty_counterexample_inf_one`
  and `Papers.arxiv_2204_04331.sak_lem_LH_infty_counterexample_inf_one_inv` in
  `Papers/arxiv_2204_04331/Exponent.lean`, taking $p(n) = 1 + (1 + |n|)^{-1}$ and $q(n) = 2 + |n|$,
  which satisfies $p \in \mathcal{S}$, $p_- = 1$, $1/p(n) + 1/q(n) = 1$, and $p \in LH_\infty(\mathbb{Z})$
  with $p_\infty = 1$, while both $\neg\,\mathrm{IsLogHolderInfty}\,q$ and
  $\neg\,\mathrm{IsLogHolderInfty}\,(1/q)$.
* **Formalized statement**: `Papers.arxiv_2204_04331.isLogHolderInfty_iff_inv` proves `(1) ↔ (2)`
  under $1 \le p_-$, and `Papers.arxiv_2204_04331.isLogHolderInfty_tfae_of_one_lt_inf` proves
  the full four-way equivalence `(1) ↔ (2) ↔ (3) ↔ (4)` once $1 < p_-$ (`1 < varExpInf p`).

---

### 2. Theorem 4.1 (, `main.tex` lines 664–671): Missing $\alpha p \le 1$ condition and index-set quantifiers

* **Source statement**: For $1 \le p < \infty$, $a \in \ell^p(\mathbb{Z})$, $t > 0$, and
  $0 \le \alpha < 1$, Theorem 4.1 asserts the existence of disjoint intervals $\{I_j^t\}$ satisfying
  $t < |I_j^t|^{\alpha - 1} \sum_{k \in I_j^t} |a(k)| \le 2t$ for all $j \in \mathbb{Z}$,
  $|a(n)| \le t$ off $\bigcup_j I_j^t$, and $I_j^{t_1} \subseteq I_m^{t_2}$ for all $j, m \in \mathbb{Z}$
  when $t_1 > t_2$.
* **Note**:
  1. Without $\alpha p \le 1$ ($p \le 1/\alpha$ when $\alpha > 0$), fractional averages over large
     intervals need not decay below $t$, and no decomposition satisfying (i) and (ii) need exist.
     (In addition, line 691 in the proof writes the parent cardinality as $|2I_{r,j}|^{1-\alpha}$
     instead of $2 |I_{r,j}|$.)
  2. The collection of selected intervals is finite (possibly empty, e.g. for $a = 0$), so (i)
     cannot hold for all $j \in \mathbb{Z}$, and nesting (iii) holds as $\forall j, \exists m$ rather
     than $\forall j, m \in \mathbb{Z}$.
* **Lean counterexample**: `Papers.arxiv_2204_04331.cd_general_counterexample_alpha_p` in
  `Papers/arxiv_2204_04331/CalderonZygmundTemplate.lean`, taking $\alpha = 1/2$, $p = 3$
  ($\alpha p = 3/2 > 1$), $t = 1$, and $a(n) = 10 (1 + |n|)^{-1/2} \in \ell^3(\mathbb{Z})$: any
  interval containing $0$ has $|I|^{-1/2} \sum_{k \in I} |a(k)| \ge 10 > 2$, while omitting $0$
  violates $|a(0)| \le 1$.
* **Formalized statement**: `Papers.arxiv_2204_04331.calderon_zygmund_seq` and
  `Papers.arxiv_2204_04331.calderon_zygmund_weak_cov` (`Papers/arxiv_2204_04331/CalderonZygmund.lean`)
  under the sharp hypotheses $0 \le \alpha < 1$, $1 \le p$, and $\alpha p \le 1$ (with
  `Papers.arxiv_2204_04331.calderon_zygmund_seq_endpoint_half_two` in
  `CalderonZygmundTemplate.lean` witnessing the critical endpoint $\alpha p = 1$ at
  $\alpha = 1/2, p = 2$), indexed over the finite stopping-time family `czDyadicFinset α a t`,
  with upper bound $2^{1-\alpha} t \le 2t$ in (i) and
  $\forall u \in \text{cz}(t_1), \exists v \in \text{cz}(t_2), I_u \subseteq I_v$ in (iii).

---

### 3. Lemma 4.3 (, `main.tex` lines 734–738): Parameter range $0 < t < 1/9$ and prefactor sign

* **Source statement**: For $0 < t < 1/9$ ($A = 9t < 1$), $\Omega_k = \{M_\alpha a > A^k\}$, and
  Calderón–Zygmund intervals $\{I_j^k\}$ at height $(9t)^{k-1}$, Lemma 4.3 defines
  $E_j^k \subseteq (\Omega_{k+1} \setminus \Omega_k) \cap 2I_j^k$ and claims
  $$\sum_{i \in \mathbb{Z}} M_\alpha a(i)^{q(i)} \le A^{q_-} 2^{q_+(\alpha - 1)} \sum_{k,j} \sum_{i \in E_j^k} \left(|2I_j^k|^{\alpha - 1} \sum_{r \in 2I_j^k} a(r)\right)^{q(i)}.$$
* **Note**: When $0 < t < 1/9$ ($A < 1$), $A^{k-1} > 9 A^{k-1} = \frac{1}{t} A^k > A^k$, so
  Theorem 4.2 covers $\{M_\alpha a > 9 A^{k-1}\}$, which is strictly smaller than $\Omega_k$ and does
  not cover $\Omega_{k+1} \setminus \Omega_k$. In particular, every $E_j^k$ can be empty while the
  left-hand side is strictly positive. Additionally, $2^{q_+(\alpha - 1)}$ has the negated sign of
  the exponent $q_+(1 - \alpha) \ge 0$ arising from $2^{1-\alpha} \ge 1$.
* **Lean counterexample**: `Papers.arxiv_2204_04331.cd_template_counterexample_small_t` in
  `Papers/arxiv_2204_04331/CalderonZygmundTemplate.lean`, with $\alpha = 0$, $p = 2$, $q \equiv 2$,
  $t = 1/18$ ($A = 1/2$), and $a = \delta_0$: for every $k \in \mathbb{Z}$ and every stopping-time
  interval $I_u$ at height $A^{k-1}$, $M a(i) > \frac{1}{2} A^{k-1} = A^k$ on all of $2I_u$, so
  every intersection $2I_u \cap \{A^{k+1} < M a \le A^k\}$ is empty while
  $\sum_{i \in \mathbb{Z}} M a(i)^2 \ge 1$.
* **Formalized statement**: `Papers.arxiv_2204_04331.calderon_zygmund_template` in
  `Papers/arxiv_2204_04331/CalderonZygmundTemplate.lean`, taking $1 \le t$ ($A = 9t \ge 9 > 1$),
  $0 \le \alpha < 1$, and $1 \le p$ with $\alpha p \le 1$,
  $\Omega_k \setminus \Omega_{k+1} = \{A^k < M_\alpha a \le A^{k+1}\}$,
  and prefactor $(A^2 2^{1-\alpha})^{q_+}$, which cleanly drives the proof of Theorem 5.1
  (`Papers.arxiv_2204_04331.fractionalMaximal_strong_varExp`).

---

### 4. Lemma 6.2 (, `main.tex` lines 927–936): Unscaled first term in `(CD5)`

* **Source statement**: Inequality `(CD5)` (line 930) states for $p(\cdot) \in LH_\infty(\mathbb{Z})$,
  $0 < p_\infty < \infty$, $R(k) = (e + |k|)^{-N}$ ($N > 1/p_\infty$), and $0 \le F \le 1$ on $E$:
  $$\sum_{m \in E} F(m)^{p(m)} \le \sum_{m \in E} F(m)^{p_\infty} + C \sum_{m \in E} R(m)^{p_\infty}.$$
* **Note**: Without a multiplicative constant $C$ on the first sum $\sum_{m \in E} F(m)^{p_\infty}$,
  if $p(m) < p_\infty$ as $|m| \to \infty$, $(1/2)^{p(m)} - (1/2)^{p_\infty} \gg (e+|m|)^{-N p_\infty}$
  for large $|m|$ regardless of $C$. (Notably, the authors apply Lemma 6.2 *with* the constant $C$
  on the first sum in their own applications on lines 828 and 960.)
* **Lean counterexample**: `Papers.arxiv_2204_04331.sak_lem1_cd5_counterexample` in
  `Papers/arxiv_2204_04331/Exponent.lean`, with
  $p(m) = 2 - (\log(e + |m|))^{-1} \in \mathcal{S} \cap LH_\infty(\mathbb{Z})$
  ($C_\infty = 1$, $p_\infty = 2$), $N = 1 > 1/2$, $E = \{m\}$, and $F \equiv 1/2$, giving a counterexample to the
  unscaled inequality for every $C \in \mathbb{R}$ when $m$ is sufficiently large.
* **Formalized statement**: `Papers.arxiv_2204_04331.sak_lem1_cd5` and
  `Papers.arxiv_2204_04331.sak_lem1_cd5_ennreal` in `Papers/arxiv_2204_04331/Exponent.lean`,
  with constant $C = \exp(N C_\infty)$ multiplying both terms on the right-hand side.

---

### 5. Theorem 6.3 (`main.tex` lines 941–945): Omitted $LH_\infty(\mathbb{Z})$ hypothesis

* **Source statement**: Theorem 6.3 states strong $(p(\cdot), p(\cdot))$ boundedness
  $\|Ma\|_{\ell^{p(\cdot)}(\mathbb{Z})} \le C \|a\|_{\ell^{p(\cdot)}(\mathbb{Z})}$ assuming only
  $p(\cdot) \in \mathcal{S}$, $p_+ < \infty$, and $p_- > 1$, omitting $p(\cdot) \in LH_\infty(\mathbb{Z})$
  even though Section 6's proof (lines 959–965) invokes $p_\infty$ and Lemma 6.2.
* **Note**: Without $p(\cdot) \in LH_\infty(\mathbb{Z})$, the Hardy–Littlewood maximal
  operator need not be bounded on $\ell^{p(\cdot)}(\mathbb{Z})$ even when $1 < p_- \le p_+ < \infty$.
* **Lean counterexample**: `Papers.arxiv_2204_04331.hlMaximal_strong_counterexample_no_logHolder`
  in `Papers/arxiv_2204_04331/HardyLittlewoodBounds.lean`, defining $p(k) = 3$ on
  $\bigcup_{m \ge 1} [2 \cdot 4^m, 3 \cdot 4^m - 1]$ and $p(k) = 2$ elsewhere (so $p_- = 2 > 1$,
  $p_+ = 3 < \infty$), and the nonnegative sequence
  $a_r = 2^{-3r} \mathbf{1}_{[2 \cdot 4^{3r}, 3 \cdot 4^{3r} - 1]}$, for which
  $\|a_r\|_{\ell^{p(\cdot)}} \le 2^{-r}$ while $\|M a_r\|_{\ell^{p(\cdot)}} \ge 1/2$.
* **Formalized statement**: `Papers.arxiv_2204_04331.hlMaximal_strong_varExp` in
  `Papers/arxiv_2204_04331/HardyLittlewoodBounds.lean`, adding `IsLogHolderInfty p`.

---

### 6. Proof of Theorem 6.4, Case 3 (`main.tex` line 1019): Claimed inclusion $\ell^{p(\cdot)}(\mathbb{Z}) \subset \ell^1(\mathbb{Z})$ when $p_- = 1$

* **Source statement**: In Case 3 ($p_- = 1$) of Theorem 6.4's proof, line 1019 asserts
  $\|a\|_{p_-} = \|a\|_1 \le \|a\|_{\ell^{p(\cdot)}(\mathbb{Z})}$ "as $\ell_p(\mathbb{Z}) \subset \ell_1(\mathbb{Z})$".
* **Note**: For $p(\cdot) \in \mathcal{S} \cap LH_\infty(\mathbb{Z})$ with $p_- = 1$ and
  $p_\infty > 1$, $\ell^{p(\cdot)}(\mathbb{Z})$ is not contained in $\ell^1(\mathbb{Z})$. (Also, on
  line 1003 `{Ma(n) > t}` is misprinted as `{Ma(n) < t}`, and lines 1013–1014 omit the $p_\pm$
  exponents on $\|a\|_{\ell^{p_\pm}}$.) Theorem 6.4 itself remains completely true, and is proved in
  `Papers.arxiv_2204_04331.hlMaximal_weak_varExp` via splitting at $p_\infty = 1$ versus
  $p_\infty > 1$.
* **Lean counterexample**: `Papers.arxiv_2204_04331.varSeqSpace_not_subset_ell1` in
  `Papers/arxiv_2204_04331/HardyLittlewoodBounds.lean`, taking $p(0) = 1$, $p(n) = 2$ for
  $n \ne 0$ (so $p \in \mathcal{S} \cap LH_\infty(\mathbb{Z})$ with $p_- = 1$ and $p_\infty = 2$),
  and $a(n) = (1 + |n|)^{-1}$, which satisfies `MemVarSeqSpace p hp a` while
  $\neg\,\mathrm{Summable}\,(|a(\cdot)|)$.

## Source & Attribution

* **Title**: The boundedness of Fractional Hardy-Littlewood maximal operator on variable `lp(Z)` spaces using Calderon-Zygmund decomposition
* **Authors**: A. Sri Sakti Swarup, A. Michael Alphonse
* **Source**: `arXiv:2204.04331v3` — <https://arxiv.org/abs/2204.04331> (compiled from `main.tex`, preprint dated May 19, 2022)
* **Source License**: Public Domain Dedication under **CC0 1.0 Universal**
  * Canonical URL: <https://creativecommons.org/publicdomain/zero/1.0/>
  * Legal code: <https://creativecommons.org/publicdomain/zero/1.0/legalcode>
* **Dedication & Disclaimer**: The source preprint is dedicated to the public domain under CC0 1.0 Universal, provided on an "as-is" basis without warranties of any kind (see Section 4(b) of the CC0 1.0 legal code).
* **Adaptation & Non-Endorsement Notice**: The Lean 4 modules under `Papers/arxiv_2204_04331/` (together with `Papers/arxiv_2204_04331.lean`, and `README.md`) are an AI-generated Lean 4 formalization adapted from the source preprint. The original authors are not affiliated with and do not endorse this formalization.

## Mathematical Scope

This formalization covers **all** compiled definitions, lemmas, propositions, and theorems in
`main.tex` (Sections 2–6, lines 1–1150 up to `\end{document}`),
isolated strictly in `namespace Papers.arxiv_2204_04331` and proved completely under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s:

* Variable exponents $p : \mathbb{Z} \to [1, \infty)$ with $p_+ < \infty$, log-Hölder continuity
  at infinity $LH_\infty(\mathbb{Z})$, conjugate and fractional Sobolev exponent permanence, the
  fractional interval Hölder inequality, and pointwise/summable $LH_\infty(\mathbb{Z})$ decay
  comparison estimates.
* Variable-exponent sequence spaces $\ell^{p(\cdot)}(\mathbb{Z})$ realized on `MusielakOrliczSeq`
  (`OrliczFun.power`, `seqModular`, `luxemburgNorm`, `LargeModularSeq`), with full modular, scaling,
  monotone convergence, Fatou, unit-sphere, and norm–modular comparison results.
* Uncentered discrete fractional and Hardy–Littlewood maximal operators $M_\alpha$ and $M = M_0$
  over discrete intervals on $\mathbb{Z}$, pointwise $\ell^p(\mathbb{Z})$ finiteness, two-sided
  comparison with the centered maximal operator, and strong-type $(p, p)$ boundedness on
  $\ell^p(\mathbb{Z})$ for $1 < p$.
* Discrete dyadic Calderón–Zygmund stopping-time decomposition, weak-type covering and $(1, 1/(1-\alpha))$
  cardinality bounds, and the repaired variable-exponent Calderón–Zygmund template inequality.
* Strong $(p(\cdot), q(\cdot))$ and weak $(p(\cdot), q(\cdot))$ inequalities for $M_\alpha$
  ($0 \le \alpha$, $\alpha p_+ < 1$, $p(\cdot) \in LH_\infty(\mathbb{Z})$), and strong/weak
  $(p(\cdot), p(\cdot))$ inequalities for $M$, accompanied by concrete non-vacuity witnesses on
  non-constant $LH_\infty(\mathbb{Z})$ exponents and nontrivial sequences.
* Exact statement repairs and compiling Lean counterexamples for six compiled statement/proof-step
  discrepancies in Lemma 2.3, Theorem 4.1, Lemma 4.3, Lemma 6.2 (`(CD5)`), Theorem 6.3, and the
  `p_- = 1` inclusion step in Case 3 of Theorem 6.4's proof (see `## Formalization Notes`).

## Module Map

All paper declarations live inside `namespace Papers.arxiv_2204_04331`:

| Source section | Lean module | Key declarations |
|:--- |:--- |:--- |
| Sec. 2 (Exponents, Def. 2.2, Lemmas 2.3–2.5) & Sec. 6 (Lemma 6.2) | `Papers/arxiv_2204_04331/Exponent.lean` | `IsBoundedExponent`, `varExpFracConj`, `IsLogHolderInfty`, `isLogHolderInfty_tfae_of_one_lt_inf`, `frac_holder_interval_le`, `sak_lem1_cd5`, `sak_lem1_cd6`, `sak_lem_LH_infty_counterexample_inf_one`, `sak_lem_LH_infty_counterexample_inf_one_inv`, `sak_lem1_cd5_counterexample` |
| Sec. 2 (Def. 2.1, $M_\alpha$ and $M$) & $\ell^p(\mathbb{Z})$ bounds | `Papers/arxiv_2204_04331/MaximalOperator.lean` | `discreteFracMaximalENorm`, `discreteFracMaximal`, `discreteHLMaximalENorm`, `discreteHLMaximal`, `discreteFracMaximalENorm_le_rpow_tsum`, `discreteHLMaximal_lp_bound`, `discreteHLMaximal_summable_rpow` |
| Sec. 2–3 (Modular $\rho_{p(\cdot)}$, norm, Lemmas 3.1–3.8) | `Papers/arxiv_2204_04331/VariableSeqSpace.lean` | `varExpOrlicz`, `varSeqModular`, `MemVarSeqSpace`, `varSeqNorm`, `VarSeqSpace`, `memVarSeqSpace_iff_varSeqModular_lt_top`, `tendsto_varSeqNorm_of_monotone`, `varSeqNorm_le_liminf`, `varSeqNorm_rpow_bounds_of_one_lt`, `varSeqNorm_rpow_bounds_of_le_one` |
| Sec. 4 (Thms. 4.1–4.2) | `Papers/arxiv_2204_04331/CalderonZygmund.lean` | `discreteDyadicDouble`, `czDyadicFinset`, `exists_isCZDyadicPair_superset`, `calderon_zygmund_seq`, `calderon_zygmund_weak_cov`, `discreteFracMaximal_weak_one_cov_card` |
| Sec. 4 (Lemma 4.3 & sharpness witnesses) | `Papers/arxiv_2204_04331/CalderonZygmundTemplate.lean` | `czPartitionSet`, `calderon_zygmund_template`, `cd_general_counterexample_alpha_p`, `calderon_zygmund_seq_endpoint_half_two`, `cd_template_counterexample_small_t` |
| Sec. 5 (Thms. 5.1–5.2 for $M_\alpha$) | `Papers/arxiv_2204_04331/FractionalBounds.lean` | `fractionalMaximal_strong_varExp`, `fractionalMaximal_weak_varExp`, `fractionalMaximal_weak_varExp_iSup`, `fractionalMaximal_strong_varExp_nonvacuity`, `fractionalMaximal_weak_varExp_nonvacuity_inf_one` |
| Sec. 6 (Thms. 6.3–6.4 for $M$) | `Papers/arxiv_2204_04331/HardyLittlewoodBounds.lean` | `hlMaximal_strong_varExp`, `hlMaximal_weak_varExp`, `hlMaximal_weak_varExp_iSup`, `hlMaximal_strong_counterexample_no_logHolder`, `varSeqSpace_not_subset_ell1` |
| Umbrella re-export | `Papers/arxiv_2204_04331.lean` | Re-exports all seven submodules |
