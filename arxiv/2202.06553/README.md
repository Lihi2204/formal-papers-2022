# Composition Operators on Harmonic Bloch-Type Spaces (`arXiv:2202.06553`)

Formalization in Lean 4 of Y. Estaremi, A. Ebadian, and S. Esmaeili, *"Composition operators on Harmonic Bloch-type spaces"* (`main.tex`, `arXiv:2202.06553`), verified strictly under standard Lean axioms. Section 2 and Cowen–MacCluer interpolation (Lemma 1.3) are proved in full, whereas the five remaining Section 1 claims (`Lemma 1.1`, `Lemma 1.2`, `Lemma 1.4`, `Theorem 1.5`, and `Corollary 1.6`, together with the non-harmonicity of `z^m HB(\alpha)`) do not hold as stated and are formally refuted on canonical carriers (see `## Scope`, `## Refuted Key Results`, and `## Formalization Notes`).

## Formalization Notes

The notes below record mathematical statement discrepancies and proof-text notes encountered while formalizing Y. Estaremi, A. Ebadian, and S. Esmaeili, *"Composition operators on Harmonic Bloch-type spaces"* (`main.tex`, `arXiv:2202.06553`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Each of the five Section 1 statements that do not hold as written is paired with an explicit, self-contained counterexample in `Papers.arxiv_2202_06553` ([SpectrumErrata.lean](Papers/arxiv_2202_06553/SpectrumErrata.lean)) and with the standing-hypothesis non-vacuity witness `Papers.arxiv_2202_06553.section1_standing_hypotheses_nonvacuous`. By contrast, Lemma 1.3 (with its printed interpolation condition restored) and all statements in Section 2 hold and are proved unconditionally.

---

### 1. Non-Harmonicity of $z^m HB(\alpha)$ (Section 1, `main.tex:156-157`)

- **Source statement**: `main.tex:156` defines `HB_m(\alpha) := z^m HB(\alpha)`, immediately followed at `main.tex:157` by the alternative description `\{f \in HB(\alpha) : f \text{ has a zero of at least order } m \text{ at zero}\}`.
- **Note**: For $m \ge 1$, multiplying a non-holomorphic harmonic function by $z^m$ need not preserve harmonicity: for instance, $\bar z \in HB(\alpha)$, whereas $z \bar z = |z|^2$ satisfies $\Delta(z \bar z) = 4 \neq 0$.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2202_06553.not_harmonicOnNhd_z_mul_conj` proves `¬ HarmonicOnNhd (fun z : ℂ ↦ z * star z) (ball (0 : ℂ) 1)`.
- **Treatment in formalization**: `Papers.arxiv_2202_06553.harmonicBlochOrderSubspace` formalizes the harmonic subspace description at `main.tex:157`, consisting of functions $f \in HB(\alpha)$ vanishing at $0$ (for $m \ge 1$) whose holomorphic and antiholomorphic Taylor coefficients of orders $1, \dots, m - 1$ at $0$ vanish. On this subspace, $f(0) = 0$ whenever $m \ge 1$, so the homogeneous Bloch seminorm `\|f\|_{HB(\alpha)}` (`main.tex:107`) and the full norm `|||f|||_{HB(\alpha)} = |f(0)| + \|f\|_{HB(\alpha)}` (`main.tex:119`) coincide identically.

---

### 2. Lemma 1.1 (Section 1, `main.tex:161-167`)

- **Source statement**: For $\alpha > 1$ and $m \in \mathbb{N}$, there exists a constant $c(\alpha)$ depending only on $\alpha$ such that
  $$|f(w)| \le c(\alpha)\frac{|w|^m}{(1 - |z|^2)^{\alpha - 1}} \|f\|_{HB(\alpha)}$$
  for all $f \in HB_m(\alpha)$ and $w \in D$.
- **Discrepancies**:
  1. *Unbound variable*: `main.tex:164` writes $(1 - |z|^2)^{\alpha - 1}$ instead of $(1 - |w|^2)^{\alpha - 1}$ (intended as in `main.tex:205`).
  2. *Dependence on $m$*: Even with $(1 - |w|^2)^{\alpha - 1}$ in the denominator, no constant $c(\alpha)$ independent of $m$ can satisfy the bound across all $m \ge 1$. Testing on the symmetric harmonic monomial $f_m(z) = z^m + \bar z^m \in \mathrm{harmonicBlochOrderSubspace}(\alpha, m)$ at $w = 1/2$ gives $|f_m(1/2)| = 2 \cdot 2^{-m}$, whereas $\|f_m\|_{HB(\alpha)} = O(m^{1-\alpha}) \to 0$ as $m \to \infty$ (since $\alpha > 1$). In the analytic setting (Aron–Lindström, *Israel J. Math.* **141** (2004), 263–276, Lemma 6), the corresponding constant likewise depends on $m$ (or uses an adjusted Bloch weight; the subsequent proof at `main.tex:194-210` requires $c(\alpha)$ to be independent of $m$ as $m$ is chosen arbitrarily large).
- **Formal disproof & fixed-$m$ repair**:
  - `Papers.arxiv_2202_06553.lemma1_1_refuted` proves that for every $\alpha > 1$ and every $c \in \mathbb{R}$, there exist $m \ge 1$, $f \in \mathrm{harmonicBlochOrderSubspace}(\alpha, m)$, and $w \in D$ (specifically $w = 1/2$) violating the bound strictly.
  - `Papers.arxiv_2202_06553.lemma1_1_fixed_m_bound` proves the true fixed-$m$ version for any fixed $\alpha > 1$ and $m \ge 1$ with an explicit constant $C(\alpha, m)$ depending on both $\alpha$ and $m$.

---

### 3. Lemma 1.2 (Section 1, `main.tex:168-172`)

- **Source statement**: For $w \in D$ with $|w| \le 1/2$,
  $$\|\delta_w\|_{HB_m(\alpha)} \le \|\delta_w\|_{HB(\alpha)} \le 2^m \|\delta_w\|_{HB_m(\alpha)}.$$
- **Note**: For $m \ge 1$, the upper inequality $\|\delta_w\|_{HB(\alpha)} \le 2^m \|\delta_w\|_{HB_m(\alpha)}$ fails at $w = 0$: every $f \in HB_m(\alpha)$ vanishes at $0$, so $\|\delta_0\|_{HB_m(\alpha)} = 0$, whereas the constant function $1 \in HB(\alpha)$ shows $\|\delta_0\|_{HB(\alpha)} \ge 1$. (More generally, for small nonzero $|w|$, $\|\delta_w\|_{HB_m(\alpha)} = O(|w|^m)$ so $2^m \|\delta_w\|_{HB_m(\alpha)} \to 0$ as $|w| \to 0$ for fixed $m$, or as $m \to \infty$ for fixed $|w| < 1/2$, whereas $\|\delta_w\|_{HB(\alpha)} \ge 1$ everywhere on $D$.)
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2202_06553.lemma1_2_refuted` proves that for every $\alpha \in \mathbb{R}$ and $m \ge 1$, there exists $w \in D$ with $|w| \le 1/2$ (namely $w = 0$) satisfying $2^m \|\delta_w\|_{HB_m(\alpha)} < \|\delta_w\|_{HB(\alpha)}$.

---

### 4. Lemma 1.3 (Section 1, `main.tex:175-177`)

- **Source statement**: States the Cowen–MacCluer interpolation lemma (Cowen–MacCluer, *Composition Operators on Spaces of Analytic Functions*, 1995) for iteration sequences $(z_k)_{k=-K}^\infty$ and target values $(w_k)_{k=-K}^n$, concluding existence of $f \in H^\infty$ with $\|f\|_\infty \le M \sup_{-K \le k \le n} |w_k|$, while omitting the interpolation requirement $f(z_k) = w_k$ ($-K \le k \le n$) from the printed display (`main.tex:176`).
- **Resolution**: Restored and proved in full via an explicit Hayman–Newman finite Blaschke interpolant in `Papers.arxiv_2202_06553.lemma1_3_cowen_macCluer`, from which the literal source display `Papers.arxiv_2202_06553.lemma1_3` follows directly.

---

### 5. Lemma 1.4 (Section 1, `main.tex:178-180`)

- **Source statement**: For $\alpha > 1$, $\varphi(0) = 0$, and bounded $C_\varphi : HB(\alpha) \to HB(\alpha)$, the lemma states that $\{\varphi'(0)^n\}_{n=0}^\infty \subset \sigma_{HB(\alpha)}(C_\varphi)$ and every nonzero eigenvalue $\lambda$ of $C_\varphi$ satisfies $\lambda \in \{\varphi'(0)^n\}_{n=0}^\infty$.
- **Note**: In complex-valued harmonic function spaces, $f = h + \bar g$ contains an antiholomorphic part $\bar g$, on which $C_\varphi$ acts by $\bar g \circ \varphi = \overline{g \circ \varphi}$, contributing the conjugate powers $\overline{\varphi'(0)}^n$ to the point spectrum whenever $\varphi'(0) \notin \mathbb{R}$. In particular, for the holomorphic contraction $\varphi(z) = (i/2) z$, the antiholomorphic function $f(z) = \bar z \in HB(\alpha)$ satisfies $C_\varphi(\bar z) = (-i/2) \bar z$, so $\mu = -i/2 \neq 0$ is an eigenvalue of $C_\varphi$ outside $\{(i/2)^n : n \in \mathbb{N}\}$. (Notice also that boundedness of $C_\varphi$ on $HB(\alpha)$ holds automatically for every holomorphic self-map $\varphi$ when $\alpha \ge 1$ by Schwarz–Pick.)
- **Formal disproof & complete classification**:
  - `Papers.arxiv_2202_06553.lemma1_4_refuted` constructs $\varphi(z) = (i/2) z$ and $\mu = -i/2$ as an explicit counterexample for every $\alpha > 1$.
  - `Papers.arxiv_2202_06553.lemma1_4_spectrum_subset` and `Papers.arxiv_2202_06553.lemma1_4_conj_spectrum_subset` prove both $\{\varphi'(0)^n : n \in \mathbb{N}\} \subseteq \sigma(C_\varphi)$ and $\{\overline{\varphi'(0)}^n : n \in \mathbb{N}\} \subseteq \sigma(C_\varphi)$ for all $\alpha \ge 1$.
  - `Papers.arxiv_2202_06553.lemma1_4_eigenvalue_classification` proves that every eigenvalue $\mu \in \mathbb{C}$ of $C_\varphi$ (for $\alpha \ge 1$ and $\varphi(0) = 0$) lies in $\{\varphi'(0)^n : n \in \mathbb{N}\} \cup \{\overline{\varphi'(0)}^n : n \in \mathbb{N}\}$.

---

### 6. Theorem 1.5 (Section 1, `main.tex:182-186`) and Corollary 1.6 (Section 1, `main.tex:302-306`)

- **Source statements**: For $\alpha > 1$ and a non-automorphic holomorphic self-map $\varphi$ with $\varphi(0) = 0$, Theorem 1.5 (on $HB(\alpha)$) and Corollary 1.6 (on $HB_0(\alpha)$) claim
  $$\sigma(C_\varphi) = \{\lambda \in \mathbb{C} : |\lambda| \le r_e(C_\varphi)\} \cup \{\varphi'(0)^n : n \ge 0\}.$$
- **Note**: Because the conjugate eigenvalues $\{\overline{\varphi'(0)}^n : n \ge 0\}$ are omitted, the formula fails whenever $|\varphi'(0)| > r_e(C_\varphi)$ and $\varphi'(0) \notin \mathbb{R}$. Specifically, for $\varphi(z) = (i/2) z$, the induced composition operators on both $HB(\alpha)$ and $HB_0(\alpha)$ factor through the compact radial dilation $f \mapsto f(\frac{1}{2}\cdot)$ and rotation, hence are compact operators with essential spectral radius $r_e(C_\varphi) = 0$. Yet $f(z) = \bar z \in HB_0(\alpha) \subset HB(\alpha)$ gives the eigenvalue $-i/2 \in \sigma(C_\varphi)$, whereas $-i/2 \notin \{0\} \cup \{(i/2)^n : n \in \mathbb{N}\}$. (Additionally, the proof sketch in `main.tex:187-298` relies on Lemma 1.1, Lemma 1.2, and Lemma 1.4.)
- **Formal disproofs & non-vacuity**:
  - `Papers.arxiv_2202_06553.theorem1_5_refuted` disproves Theorem 1.5 for every $\alpha > 1$.
  - `Papers.arxiv_2202_06553.corollary1_6_refuted` disproves Corollary 1.6 for every $\alpha > 1$.
  - `Papers.arxiv_2202_06553.section1_standing_hypotheses_nonvacuous` exhibits $\alpha = 2$ and $\varphi(z) = (i/2) z$ showing that all standing and local hypotheses of Lemma 1.4, Theorem 1.5, and Corollary 1.6 are jointly satisfied on canonical carriers.

---

### 7. Formalization Notes on Section 2 Proofs (Statements Sound)

All stated theorems and lemmas in Section 2 (`Theorem 2.1`, `Lemma 2.2`, `Theorem 2.3`, `Theorem 2.4`, `Theorem 2.5`) are mathematically true and proved in full in [IsometriesOne.lean](Papers/arxiv_2202_06553/IsometriesOne.lean) and [IsometriesGeneral.lean](Papers/arxiv_2202_06553/IsometriesGeneral.lean). Minor local slips in the source proof prose were handled directly inside the Lean proofs:

- **Lemma 2.2 (Section 2, `main.tex:422-432`)**: Testing $L(z) = z + \bar z$ yields $\|L \circ \varphi\|_{HB(\alpha)} = 2|\mathrm{Re}\,\varphi(0)| + \sup_{z \in D} 2(1 - |z|^2)^\alpha |\varphi'(z)|$ rather than omitting $|\mathrm{Re}\,\varphi(0)|$ (`main.tex:422-423`); testing $z$ directly instead gives $|\varphi(0)| + \sup_{z \in D}(1 - |z|^2)^\alpha |\varphi'(z)| = 1$, whence the supremum is at most $1$ and forces the contradiction $|1 - 2|a|^2| + 2|a| S < 1 + 2|a|$ even when $1 - 2|a|^2 < 0$ (`main.tex:430`).
- **Theorem 2.4 (Section 2, `main.tex:460`)**: The proof of the $0 < \alpha < 1$ case omitted by an incomplete reference to Zorboska is supplied directly via uniform radial approximation (`HarmonicBlochSpace.norm_sub_rad_le_of_lt_one`) and Osserman's Schwarz contraction bound on iterates $\varphi^{[n]}$.

## Source & Attribution

- **Title**: *Composition operators on Harmonic Bloch-type spaces*
- **Author(s)**: Y. Estaremi, A. Ebadian, S. Esmaeili
- **Copyright**: Copyright © 2022 Y. Estaremi, A. Ebadian, S. Esmaeili (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.06553 (`arXiv:2202.06553`); arXiv math.FA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, positive theorems, repairs, standing-hypothesis non-vacuity checks, and formal refutations in `Papers.arxiv_2202_06553` are verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

- **Section 1 (Spectrum of $C_\varphi$, `main.tex:154-306`)**: Lemma 1.3 (Section 1, `main.tex:175-177`, Cowen–MacCluer interpolation and interior Schwarz contraction) and the sound partial spectral inclusions and conjugate-symmetric eigenvalue classification are proved in full; the five remaining key claims in Section 1 (`Lemma 1.1`, `Lemma 1.2`, `Lemma 1.4`, `Theorem 1.5`, and `Corollary 1.6`, together with the non-harmonicity of `z^m HB(\alpha)` at `main.tex:156`) do not hold as stated and are formally refuted on canonical carriers under standard Lean axioms (see `## Refuted Key Results` and `## Formalization Notes`).
- **Section 2 (Isometric composition operators, `main.tex:308-478`)**: All compiled definitions, lemmas, and characterizations (`Theorem 2.1`, `Lemma 2.2`, `Theorem 2.3`, `Theorem 2.4`, and `Theorem 2.5`) are sound and formalized in full.

## Refuted Key Results

All five false statements in Section 1 of `main.tex` (`arXiv:2202.06553`) are directly disproved in Lean 4 inside `namespace Papers.arxiv_2202_06553` under all standing and local hypotheses (jointly witnessed as non-vacuous by `Papers.arxiv_2202_06553.section1_standing_hypotheses_nonvacuous`), using strictly standard Lean axioms. For full mathematical details and upstream repairs, see `## Formalization Notes`.

- **Non-harmonicity of `z^m HB(\alpha)`** (Section 1, `main.tex:156`, `arXiv:2202.06553`): disproved for `m = 1` by `Papers.arxiv_2202_06553.not_harmonicOnNhd_z_mul_conj` (`SpectrumErrata.lean`); the subspace `HB_m(\alpha)` is formalized via the paper's harmonic order-`m` vanishing characterization (`main.tex:157`) as `Papers.arxiv_2202_06553.harmonicBlochOrderSubspace`. See `## Formalization Notes`.
  - Downstream results not formalized (depend on refuted `main.tex:156`): None omitted — all subsequent Section 1 claims are interpreted on `harmonicBlochOrderSubspace` and tested directly below.
- **Lemma 1.1** (Section 1, `main.tex:161-167`, `arXiv:2202.06553`): the `m`-uniform evaluation estimate (and the unbound variable `|z|` in place of `|w|`) is disproved by `Papers.arxiv_2202_06553.lemma1_1_refuted` (`SpectrumErrata.lean`) using `symmMonomial`. A fixed-`m` bound (`m ≥ 1`) is proved in `Papers.arxiv_2202_06553.lemma1_1_fixed_m_bound`. See `## Formalization Notes`.
  - Downstream results not formalized (depend on refuted Lemma 1.1): None omitted separately — the proof of Theorem 1.5 invokes Lemma 1.1, and Theorem 1.5 itself is directly refuted below.
- **Lemma 1.2** (Section 1, `main.tex:168-172`, `arXiv:2202.06553`): the evaluation-norm upper inequality `\|\delta_w\|_{HB(\alpha)} \le 2^m \|\delta_w\|_{HB_m(\alpha)}` is disproved at `w = 0` for every `m ≥ 1` by `Papers.arxiv_2202_06553.lemma1_2_refuted` (`SpectrumErrata.lean`). See `## Formalization Notes`.
  - Downstream results not formalized (depend on refuted Lemma 1.2): None omitted separately — used only in the refuted proof of Theorem 1.5.
- **Lemma 1.4** (Section 1, `main.tex:178-180`, `arXiv:2202.06553`): the holomorphic-only eigenvalue classification `\lambda \in \{\varphi'(0)^n : n \ge 0\}` is disproved by `Papers.arxiv_2202_06553.lemma1_4_refuted` (`SpectrumErrata.lean`) via `\varphi(z) = (i/2) z` and antiholomorphic eigenfunction `\bar z` with eigenvalue `-i/2`. Sound inclusions and the conjugate-symmetric eigenvalue classification are proved in `Papers.arxiv_2202_06553.lemma1_4_spectrum_subset`, `Papers.arxiv_2202_06553.lemma1_4_conj_spectrum_subset`, and `Papers.arxiv_2202_06553.lemma1_4_eigenvalue_classification`. See `## Formalization Notes`.
  - Downstream results not formalized (depend on refuted Lemma 1.4): None omitted separately — Theorem 1.5 and Corollary 1.6 are directly refuted below.
- **Theorem 1.5** (Section 1, `main.tex:182-186`, `arXiv:2202.06553`): the spectrum identity `\sigma_{HB(\alpha)}(C_\varphi) = \{\lambda : |\lambda| \le r_e(C_\varphi)\} \cup \{\varphi'(0)^n : n \ge 0\}` is disproved by `Papers.arxiv_2202_06553.theorem1_5_refuted` (`SpectrumErrata.lean`) via the compact composition operator induced by `\varphi(z) = (i/2) z`. (The intermediate display, Equation (1.1) at `main.tex:275-277`, sits inside this refuted proof.) See `## Formalization Notes`.
  - Downstream results not formalized (depend on refuted Theorem 1.5): None omitted — Corollary 1.6 (Section 1, `main.tex:302-306`) is itself directly refuted below, and Section 2 is independent and formalized in full.
- **Corollary 1.6** (Section 1, `main.tex:302-306`, `arXiv:2202.06553`): the corresponding little-Bloch spectrum identity on `HB_0(\alpha)` is disproved by `Papers.arxiv_2202_06553.corollary1_6_refuted` (`SpectrumErrata.lean`) via `\varphi(z) = (i/2) z` acting on `LittleHarmonicBlochSpace α`. See `## Formalization Notes`.
  - Downstream results not formalized (depend on refuted Corollary 1.6): None.

## Module Layout

| File | Scope |
|:--- |:--- |
| [../arxiv_2202_06553.lean](Papers/arxiv_2202_06553/) | Top-level re-export of all paper modules |
| [Defs.lean](Papers/arxiv_2202_06553/Defs.lean) | Hyperbolic ratio `tauWeight`, `IsDiscAutomorphism`, Schwarz–Pick rigidity, `IsIterationSequence`, `harmonicBlochOrderSubspace`, `IsCompositionIsometry`, rotation and compact `(i/2) z` composition operators, Möbius harmonic test functions `moebiusSymmTest` |
| [Interpolation.lean](Papers/arxiv_2202_06553/Interpolation.lean) | Hayman–Newman / Cowen–MacCluer Blaschke interpolation and interior Schwarz contraction (`lemma1_3_cowen_macCluer`, `lemma1_3`) |
| [SpectrumErrata.lean](Papers/arxiv_2202_06553/SpectrumErrata.lean) | Section 1 refutations, joint non-vacuity witness, non-harmonicity of `z * conj z`, fixed-`m` evaluation bound, and conjugate-symmetric eigenvalue/spectrum theorems |
| [IsometriesOne.lean](Papers/arxiv_2202_06553/IsometriesOne.lean) | Section 2 characterization of isometric composition operators on `HarmonicBlochSpace 1` (`theorem2_1`, `theorem2_1_of_bounded_deriv`, `theorem2_1_of_injOn`) |
| [IsometriesGeneral.lean](Papers/arxiv_2202_06553/IsometriesGeneral.lean) | Section 2 characterization of isometric composition operators on `HarmonicBlochSpace α` for `α > 0`, `α ≠ 1` (`lemma2_2`, `theorem2_3`, `theorem2_4`, `theorem2_5`) |

## Source-to-Lean Correspondence

| Compiled Source Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2202_06553` | Status |
|:--- |:--- |:--- |
| `\tau_{\varphi,\alpha}`, disk automorphisms (`main.tex:135-136`, `main.tex:310-315`) | `tauWeight`, `IsDiscAutomorphism`, `tauWeight_one_le_one`, `tauWeight_one_eq_one_iff_isDiscAutomorphism`, `discMoebius` | Formalized |
| Iteration sequence (`main.tex:154`), `HB_m(\alpha)` (`main.tex:156-157`) | `IsIterationSequence`, `harmonicBlochOrderSubspace`, `not_harmonicOnNhd_z_mul_conj` | `z^m HB(\alpha)` non-harmonic; order-`m` subspace formalized |
| Lemma 1.1 (Section 1, `main.tex:161-167`) | `lemma1_1_refuted`, `lemma1_1_fixed_m_bound` | Refuted (`m`-uniform); repaired for fixed `m ≥ 1` |
| Lemma 1.2 (Section 1, `main.tex:168-172`) | `lemma1_2_refuted` | Refuted |
| Lemma 1.3 (Section 1, `main.tex:175-177`) | `lemma1_3_cowen_macCluer`, `lemma1_3` | Formalized (with omitted `f(z_k) = w_k` restored) |
| Lemma 1.4 (Section 1, `main.tex:178-180`) | `lemma1_4_refuted`, `lemma1_4_spectrum_subset`, `lemma1_4_conj_spectrum_subset`, `lemma1_4_eigenvalue_classification` | Refuted (missing conjugates); conjugate-symmetric version proved |
| Theorem 1.5 (Section 1, `main.tex:182-186`) | `theorem1_5_refuted`, `section1_standing_hypotheses_nonvacuous` | Refuted |
| Corollary 1.6 (Section 1, `main.tex:302-306`) | `corollary1_6_refuted` | Refuted |
| Theorem 2.1 (Section 2, `main.tex:320-413`) | `isometry_comp_map_zero_of_one`, `theorem2_1`, `theorem2_1_of_bounded_deriv`, `theorem2_1_of_injOn` | Formalized in full |
| Lemma 2.2 (Section 2, `main.tex:415-440`) | `lemma2_2`, `lemma2_2_of_one_le` | Formalized in full |
| Theorem 2.3 (Section 2, `main.tex:442-444`) | `theorem2_3` | Formalized in full |
| Theorem 2.4 (Section 2, `main.tex:448-461`) | `theorem2_4` | Formalized in full |
| Theorem 2.5 (Section 2, `main.tex:469-478`) | `theorem2_5`, `theorem2_5_isCompositionIsometry` | Formalized in full |

## Canonical Shared Carriers

The formalization builds directly on canonical carriers and theorems from `PaperLib`, `TauCeti`, and `Mathlib`:

- `Complex.HarmonicBlochSpace α`, `Complex.HarmonicBlochSpace.LittleHarmonicBlochSpace α`, `Complex.HarmonicBlochSpace.compCLMOfOneLe`, `radialDilationCLM`, `littleRadialDilationCLM`, `norm_sub_rad_le_of_lt_one`, and `tendsto_rpow_mul_norm_symmMonomial` (`PaperLib.Analysis.Complex.HarmonicBloch.{Defs,Basic,RadialDilation,WeakNull}`).
- `ContinuousLinearMap.essentialSpectralRadiusReal` and `essentialSpectralRadiusReal_of_isCompactOperator` (`PaperLib.Analysis.Fredholm.EssentialSpectralRadius`).
- `Complex.IsSchwarzMap`, `Complex.IsDiscRotation`, `norm_deriv_zero_eq_one_iff_isDiscRotation`, and `norm_le_ossermanInteriorBound` (`PaperLib.Analysis.BoundarySchwarz.Interior`).
- `Complex.HInftyBanachAlg`, `Complex.toHInftyBanachAlg`, and `Complex.bcfZeroExtend` (`PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra`).
- `TauCeti.unitDiscAut`, `TauCeti.unitDiscStandardAutomorphismEquiv`, and `TauCeti.schwarzPickConjugate` (`TauCeti.Analysis.Complex.Conformal.*`).
