# Formalization of `arXiv:2205.07016v1`

Formalization in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) of Om Prakash, *"A note on the class number of certain real cyclotomic fields"* ([arXiv:2205.07016v1](https://arxiv.org/abs/2205.07016), submitted 2022-05-14; source compiled from `main.tex`). Because several compiled claims in the source preprint are false as stated under their hypotheses, this formalization proves all sound results, formally disproves every refuted claim under all standing hypotheses, and establishes sharp repaired theorems; see [Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes).

## Refuted Key Results

- **Theorem 1.1 (`main.tex:93-100`) and Section 1 Family-2 claims (`main.tex:102-110`)** (`arXiv:2205.07016v1`): Item 1 (`main.tex:95`) omits primality of $p$ and is refuted by `Papers.arxiv_2205_07016.not_theorem_1_1_item1` ($p = 1, n = 1 \implies d = 3, h_{12}^+ = 1$; $p = 1, n = 2 \implies d = 15, \varphi(15) = 8 > 4, h(\mathbb{Q}(\sqrt{15})) = 2, h_{60}^+ = 1$), while the Family-2 Diophantine and splitting claims (`main.tex:96, 106`) are refuted for prime $p$ by `Papers.arxiv_2205_07016.not_chakraborty_hoque_item2_claims` ($p = 3, n = 3 \implies 18^2 - 327 \cdot 1^2 = -3$; $p = 5, n = 3 \implies \left(\frac{903}{5}\right) = -1$). Repaired Diophantine and class-number theorems: `Papers.arxiv_2205_07016.chakraborty_hoque_no_norm_pm_one`, `Papers.arxiv_2205_07016.chakraborty_hoque_no_norm_pm_two`, `Papers.arxiv_2205_07016.chakraborty_hoque_no_norm_pm_three`, `Papers.arxiv_2205_07016.chakraborty_hoque_no_norm_pm_four`, and `Papers.arxiv_2205_07016.chakraborty_hoque_classNumber_item1` through `Papers.arxiv_2205_07016.chakraborty_hoque_classNumber_item4` (with prime-radicand witnesses in `Papers.arxiv_2205_07016.chakraborty_hoque_prime_radicand_witnesses`).
- **Lemma 1.1 (`main.tex:112-114`)** (`arXiv:2205.07016v1`): refuted by `Papers.arxiv_2205_07016.not_lemma_l2` and `Papers.arxiv_2205_07016.not_lemma_l2_squarefree_mod_four` ($d = 15$: $\varphi(15) = 8 > 4$, $h(\mathbb{Q}(\sqrt{15})) = 2 \nmid 1 = h_{60}^+$). Sharp repair: `Papers.arxiv_2205_07016.classNumber_quadraticAlgebra_dvd_two_pow_mul_realCyclotomic` ($h \mid 2^{\omega(d)-1} h_{4d}^+$) and `Papers.arxiv_2205_07016.classNumber_quadraticAlgebra_dvd_realCyclotomic_of_prime`.
- **Theorem 1.2 (`main.tex:118-121`)** (`arXiv:2205.07016v1`): refuted under all §1–§2 standing hypotheses (including $\varphi(d) > 4$, $h(\mathbb{Q}(\sqrt{d})) > 1$, and fundamental Pell unit) by `Papers.arxiv_2205_07016.not_theorem_t11` and `Papers.arxiv_2205_07016.not_theorem_t11_of_classNumber_gt_one` ($d = 3, 7, 15$ with $h_{12}^+ = h_{28}^+ = h_{60}^+ = 1$; non-vacuity in `Papers.arxiv_2205_07016.standing_hypotheses_nonempty`). Sharp repairs: `Papers.arxiv_2205_07016.one_lt_classNumber_realCyclotomic_of_prime_d` (prime $d(n)$ with Diophantine non-solvability), `Papers.arxiv_2205_07016.one_lt_classNumber_realCyclotomic_of_pow_lt` (squarefree $d(n)$ with $q^2 p^{2^{\omega(d(n))-1}} < 2(p(n)-1)$), and `Papers.arxiv_2205_07016.one_lt_classNumber_realCyclotomic_of_two_pow_lt` (joint non-vacuity witnessed in `Papers.arxiv_2205_07016.diophantine_repairs_nonempty`).
- **Proposition 1 (`main.tex:133-152`)** (`arXiv:2205.07016v1`): $z = \lfloor d \rfloor$ transcription (`main.tex:136`) refuted by `Papers.arxiv_2205_07016.prop1_floor_typo_counterexample`; parity equivalence (`main.tex:138`) refuted by `Papers.arxiv_2205_07016.prop1_parity_iff_backward_counterexample`, `Papers.arxiv_2205_07016.prop1_parity_iff_forward_counterexample`, and `Papers.arxiv_2205_07016.not_prop1_parity_iff` (repaired by `Papers.arxiv_2205_07016.exists_hasPeriodicSqrtCF_iff`); universal fundamental-unit claim (`main.tex:147`) refuted by `Papers.arxiv_2205_07016.prop1_fundamental_unit_counterexample` and `Papers.arxiv_2205_07016.not_prop1_fundamental_unit` (repaired by `Papers.arxiv_2205_07016.CFFamily.isFundamental_of_lt` and `Papers.arxiv_2205_07016.CFFamily.eventually_isFundamental`).
- **Lemma 3.1 (`main.tex:167-173`)** (`arXiv:2205.07016v1`): fixed-`n` non-solvability refuted by `Papers.arxiv_2205_07016.not_lemma_l1` and `Papers.arxiv_2205_07016.not_lemma_l1_of_classNumber_gt_one` ($6^2 - 7\cdot 1^2 = 29$; $11^2 - 15\cdot 2^2 = 61$). Sharp repairs: `Papers.arxiv_2205_07016.no_norm_pm_of_lt` and `Papers.arxiv_2205_07016.eventually_no_norm_pm_prime`.
- **Section 4 Legendre symbol assertion (`main.tex:312-315`)** (`arXiv:2205.07016v1`): refuted by `Papers.arxiv_2205_07016.not_section4_legendreSym_claim` ($\left(\frac{3}{5}\right) = -1$ and $\left(\frac{15}{13}\right) = -1$). Sound criterion with explicit `(hleg : legendreSym p (d : ℤ) = 1)`: `Papers.arxiv_2205_07016.one_lt_classNumber_quadraticAlgebra_of_legendreSym_eq_one`.
- **Section 5 family characterization (`main.tex:328-329`)** (`arXiv:2205.07016v1`): $(2np)^2 - 1$ necessity refuted at $d = 15$ by `Papers.arxiv_2205_07016.t2One_d_two_not_chakraborty_hoque` alongside exact characterization `Papers.arxiv_2205_07016.t2One_eq_pred_sq_sub_one_and_odd_z_of_squarefree`.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv-2205.07016.lean` | Root export module importing all 12 sub-modules |
| `Papers/arxiv-2205.07016/CyclotomicClassNumberTools.lean` | Minkowski bound helpers, cyclotomic inertia lower bounds, and real subfield discriminant/degree lemmas |
| `Papers/arxiv-2205.07016/SmallQuadraticClassNumbers.lean` | Proofs of $h(\mathbb{Q}(\sqrt{3}))=1$, $h(\mathbb{Q}(\sqrt{7}))=1$, $h(\mathbb{Q}(\sqrt{15}))=2$, and $\left(\frac{3}{5}\right)=-1$ |
| `Papers/arxiv-2205.07016/SmallRealCyclotomicClassNumbers.lean` | Proofs of $h_{12}^+ = 1$ and $h_{28}^+ = 1$ |
| `Papers/arxiv-2205.07016/SmallRealCyclotomicSixty.lean` | Proof of $h_{60}^+ = 1$ |
| `Papers/arxiv-2205.07016/HilbertClassFieldTower.lean` | General class-number divisibility via the Hilbert class field and embedding $\mathbb{Q}(\sqrt{d}) \hookrightarrow \mathbb{Q}(\zeta_{4d})^+$ |
| `Papers/arxiv-2205.07016/HilbertClassFieldLift.lean` | Sharp genus-field lift $h(\mathbb{Q}(\sqrt{d})) \mid 2^{\omega(d)-1} h_{4d}^+$ and prime-$d$ specialization |
| `Papers/arxiv-2205.07016/PeriodicSqrtCF.lean` | Continuants `qSeq`/`rSeq`, `HasPeriodicSqrtCF`, quadratic equivalence, parity criterion, and Proposition 1 counterexamples |
| `Papers/arxiv-2205.07016/ContinuedFractionFamily.lean` | `CFFamily` parameterization $(d(n), z(n), p(n), q)$, Pell unit, completeness, fundamental-unit criterion, and Section 5 $t=2$ specialization |
| `Papers/arxiv-2205.07016/SquarefreeFamilySieve.lean` | Pell large-square sieve proving infinitude of squarefree $d(n) \equiv 3 \pmod 4$ and the forward Proposition 1 counterexample |
| `Papers/arxiv-2205.07016/DiophantineNonSolvability.lean` | Polynomial cancellation identities, prime-$d(n)$ Pell obstruction, conditional/asymptotic Lemma 3.1, sound Section 4 prime/power-bound cyclotomic criteria, and `diophantine_repairs_nonempty` |
| `Papers/arxiv-2205.07016/ChakrabortyHoqueFamilies.lean` | Section 1 `Theorem 1.1` disproofs, Diophantine non-solvability for all four Chakraborty--Hoque families, and repaired quadratic/cyclotomic class-number bounds |
| `Papers/arxiv-2205.07016/MainDisproofs.lean` | Public standard-Lean-axiom disproofs under all standing hypotheses and joint non-vacuity theorem |

## Source & Attribution

- **Title**: *A note on class number of certain real cyclotomic field*
- **Author(s)**: Om Prakash
- **Copyright**: Copyright © 2022 Om Prakash (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.07016 (`arXiv:2205.07016v1`); arXiv math.NT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This section records mathematical discrepancies identified during formalization of Om Prakash, *"A note on the class number of certain real cyclotomic fields"* ([arXiv:2205.07016v1](https://arxiv.org/abs/2205.07016), submitted 2022-05-14), in `main.tex`. Every counterexample, non-vacuity witness, and repaired theorem listed below is formally verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. `Theorem 1.1` and Section 1 Proof Summary (`main.tex:93-110`)

- **Compiled statement**: Quotes Chakraborty and Hoque's four real cyclotomic families (`d = (2np)^2 - 1`, `(2np)^2 + 3` with $3 \mid n$, `((2n+1)p)^2 + 2`, and `((2n+1)p)^2 - 2`) asserting $h_{4d}^+ > 1$, and summarizes their two-step proof via non-solvability of $x^2 - d y^2 = \pm p$ followed by Yamaguchi's Lemma 1.1.
- **Discrepancies**:
  1. Item 1 (`main.tex:95`) omits primality of $p$ (`Let p ≡ 1 (mod 4) and n ≥ 1`), unlike Items 2–4: at $(p, n) = (1, 1)$, $d = 3$ has $h_{12}^+ = 1$, and at $(p, n) = (1, 2)$, $d = 15$ is squarefree with $\varphi(15) = 8 > 4$ and $h(\mathbb{Q}(\sqrt{15})) = 2$, yet $h_{60}^+ = 1$.
  2. In Family 2 (`main.tex:96, 106`), prime $p \equiv \pm 1 \pmod 4$ permits $p = 3$, for which $n = 3$ gives squarefree $d = 327$ ($\varphi(327) = 216 > 4$) and $18^2 - 327 \cdot 1^2 = -3 = -p$; moreover, $p \equiv \pm 1 \pmod 4$ does not ensure $\left(\frac{d}{p}\right) = 1$ ($p = 5, n = 3 \implies d = 903$ squarefree with $\left(\frac{903}{5}\right) = -1$; splitting requires $p \equiv \pm 1 \pmod{12}$).
  3. Lifting $h(\mathbb{Q}(\sqrt{d})) > 1$ to $h_{4d}^+ > 1$ (`main.tex:110-114`) relies on Lemma 1.1, which omits the genus-field factor $2^{\omega(d)-1}$ (`d` is always composite in Items 1 and 2 since $(2np)^2 - 1 = (2np-1)(2np+1)$ and $3 \mid (2np)^2 + 3$).
- **Lean disproofs & repairs**:
  - Disproofs: `Papers.arxiv_2205_07016.not_theorem_1_1_item1` and `Papers.arxiv_2205_07016.not_chakraborty_hoque_item2_claims`.
  - Diophantine non-solvability for all four families: `Papers.arxiv_2205_07016.chakraborty_hoque_no_norm_pm_one`, `Papers.arxiv_2205_07016.chakraborty_hoque_no_norm_pm_two`, `Papers.arxiv_2205_07016.chakraborty_hoque_no_norm_pm_three`, and `Papers.arxiv_2205_07016.chakraborty_hoque_no_norm_pm_four`.
  - Repaired quadratic and cyclotomic class-number bounds: `Papers.arxiv_2205_07016.chakraborty_hoque_classNumber_item1` through `Papers.arxiv_2205_07016.chakraborty_hoque_classNumber_item4` and `Papers.arxiv_2205_07016.chakraborty_hoque_prime_radicand_witnesses` ($d = 443$ and $d = 1087$).

---

### 2. Lemma 1.1 (`main.tex:112-114`)

- **Compiled statement**: For $d > 0$ with Euler totient $\varphi(d) > 4$, the class number $h$ of $\mathbb{Q}(\sqrt{d})$ divides $h_{4d}^+$.
- **Discrepancy**: False as stated, even when $d > 1$ is restricted to squarefree integers with $d \equiv 3 \pmod 4$. At $d = 15$, $\varphi(15) = 8 > 4$, $15$ is squarefree with $15 \equiv 3 \pmod 4$, yet $h(\mathbb{Q}(\sqrt{15})) = 2$ while $h_{60}^+ = 1$, and $2 \nmid 1$. The genus field of $\mathbb{Q}(\sqrt{d})$ lies inside $\mathbb{Q}(\zeta_{4d})^+$, so $[H_{\mathbb{Q}(\sqrt{d})} \cap \mathbb{Q}(\zeta_{4d})^+ : \mathbb{Q}(\sqrt{d})]$ divides $2^{\omega(d)-1}$ (for $d = 15$, $H_{\mathbb{Q}(\sqrt{15})} = \mathbb{Q}(\sqrt{3}, \sqrt{5}) \subset \mathbb{Q}(\zeta_{60})^+$).
- **Lean disproofs**: `Papers.arxiv_2205_07016.not_lemma_l2` and `Papers.arxiv_2205_07016.not_lemma_l2_squarefree_mod_four` (via `classNumber_quadraticAlgebra_fifteen` and `classNumber_realCyclotomic_sixty`).
- **Sharp repair**: `Papers.arxiv_2205_07016.classNumber_quadraticAlgebra_dvd_two_pow_mul_realCyclotomic` ($h(\mathbb{Q}(\sqrt{d})) \mid 2^{\omega(d)-1} h_{4d}^+$) and `Papers.arxiv_2205_07016.classNumber_quadraticAlgebra_dvd_realCyclotomic_of_prime` ($h(\mathbb{Q}(\sqrt{d})) \mid h_{4d}^+$ when $d$ is prime).

---

### 3. Theorem 1.2 and Section 4 Proof (`main.tex:118-123, 311-326`)

- **Compiled statement**: Under the §2 assumptions ($t$ even, symmetric sequence $a_1, \dots, a_{t-1} > 0$, $q_{t-1}$ odd), if $d = \alpha n^2 + \beta n + \gamma$ is squarefree positive, then $h_{4d}^+ > 1$.
- **Discrepancy**: False under all standing and local hypotheses of §§1–2:
  1. For $t = 2$, $a = [1]$ (`t2One`, constructed at `main.tex:154-157`), $n = 1$ gives squarefree $d(1) = 3 \equiv 3 \pmod 4$, yet $h_{12}^+ = 1$.
  2. For $t = 4$, $a = [1, 1, 1]$ (`t4OneOneOne`, $q_3 = 3$ odd), $n = 1$ gives squarefree $d(1) = 7 \equiv 3 \pmod 4$ with $\varphi(7) = 6 > 4$, yet $h(\mathbb{Q}(\sqrt{7})) = 1$ and $h_{28}^+ = 1$.
  3. For $t = 2$, $a = [1]$ (`t2One`), $n = 2$ gives squarefree $d(2) = 15 \equiv 3 \pmod 4$ with $\varphi(15) = 8 > 4$, fundamental Pell unit $4 + \sqrt{15}$, and $h(\mathbb{Q}(\sqrt{15})) = 2 > 1$, yet $h_{60}^+ = 1$.
- **Lean disproofs, non-vacuity & sharp repairs**:
  - Disproofs & witness: `Papers.arxiv_2205_07016.not_theorem_t11`, `Papers.arxiv_2205_07016.not_theorem_t11_of_classNumber_gt_one`, and `Papers.arxiv_2205_07016.standing_hypotheses_nonempty`.
  - Repaired theorems: `Papers.arxiv_2205_07016.one_lt_classNumber_realCyclotomic_of_prime_d` (for prime $d(n)$ satisfying $(d(n)/p) = 1$ and $x^2 - d(n)y^2 \neq \pm p$; as proved in `Papers.arxiv_2205_07016.p_sub_one_le_q_sq_of_prime_d` and `Papers.arxiv_2205_07016.not_q_sq_mul_prime_lt_of_prime_d`, prime $d(n)$ forces $n = 1$ and $p(n) - 1 \le q^2$, so $q^2 p < 2(p(n) - 1)$ cannot hold when $d(n)$ is prime), `Papers.arxiv_2205_07016.one_lt_classNumber_realCyclotomic_of_pow_lt` (for squarefree $d(n)$, odd prime $p$ with $(d(n)/p) = 1$, and $q^2 p^{2^{\omega(d(n))-1}} < 2(p(n)-1)$), and `Papers.arxiv_2205_07016.one_lt_classNumber_realCyclotomic_of_two_pow_lt` (when $2^{\omega(d(n))-1} < h(\mathbb{Q}(\sqrt{d(n)}))$; joint non-vacuity verified in `Papers.arxiv_2205_07016.diophantine_repairs_nonempty`).

---

### 4. Proposition 1 (`main.tex:133-152, 155, 161-164`)

Four discrepancies appear in the transcription and statement of Proposition 1 (citing Dahl–Kala 2018):

1. **Integer part typo (`main.tex:136, 155`)**: Writes $z = \lfloor d \rfloor$ in place of $z = \lfloor \sqrt{d} \rfloor$; refuted at $d = 3$ by `Papers.arxiv_2205_07016.prop1_floor_typo_counterexample`.
2. **Backward parity sufficiency (`main.tex:138`)**: At $a = [2, 1, 2]$ ($t = 4$), $q_3 = 8$ and $q_2 q_1 = 6$ are both even while $r_2 = 1$ is odd, and zero solutions $(d, z)$ exist (`Papers.arxiv_2205_07016.prop1_parity_iff_backward_counterexample`). The exact solvability criterion is $2 \nmid q_{t-1} \lor 2 \mid r_{t-2}$ (`Papers.arxiv_2205_07016.exists_hasPeriodicSqrtCF_iff`).
3. **Forward parity necessity (`main.tex:138`)**: At $a = [1, 2, 1]$ ($t = 4$), $q_3 = 4$ is even and $q_2 q_1 = 3$ is odd, yet $r_2 = 2$ is even and $d = (16m+3)(4m+1)$ with $z = 8m+1$ gives infinitely many squarefree $d \equiv 3 \pmod 4$ (`Papers.arxiv_2205_07016.prop1_parity_iff_forward_counterexample`, combined in `Papers.arxiv_2205_07016.not_prop1_parity_iff`).
4. **Fundamental unit claim (`main.tex:147-151, 161-164`)**: At $a = [1, 2, 1, 2, 1]$ (`t6Alt`, $t = 6$, $q_5 = 15$ odd) and $n = 1$ ($z = 1$), $d(1) = 3 \equiv 3 \pmod 4$ is squarefree and $26 + 15\sqrt{3} = (2 + \sqrt{3})^3$ is non-fundamental (`Papers.arxiv_2205_07016.prop1_fundamental_unit_counterexample`, `Papers.arxiv_2205_07016.not_prop1_fundamental_unit`). Sharp repairs: `Papers.arxiv_2205_07016.CFFamily.isFundamental_of_lt` ($a_i < 2 z(n)$ for all $i$) and `Papers.arxiv_2205_07016.CFFamily.eventually_isFundamental`.

---

### 5. Lemma 3.1 and Proof (`main.tex:167-310`)

- **Statement discrepancy (`main.tex:167-173`)**: Claims $x^2 - d y^2 = \pm p$ has no integer solutions for $d = \alpha n^2 + \beta n + \gamma$ for arbitrary $n \ge 1$. False for small $n$: $4^2 - 3 \cdot 1^2 = 13$ (`t2One.d 1 = 3`), $6^2 - 7 \cdot 1^2 = 29$ (`t4OneOneOne.d 1 = 7`), and $11^2 - 15 \cdot 2^2 = 61$ (`t2One.d 2 = 15`).
- **Proof discrepancies**: Case 2 (`main.tex:228, 295`) squares $x_0 q \le (p(n) - 1) y_0$ without noting $x_0 \ge 0$ (resolved using $|x_0|$); `main.tex:244, 305` writes $-2x_1 - 2x_1 x_2$ instead of $+2x_1 - 2x_1 x_2$; Eq. `(8)` (`main.tex:256`) writes $x_0^2 - y_0^2 = -p$ instead of $x_0^2 - d y_0^2 = -p$.
- **Lean disproofs & sharp repairs**: `Papers.arxiv_2205_07016.not_lemma_l1` and `Papers.arxiv_2205_07016.not_lemma_l1_of_classNumber_gt_one`; repairs `Papers.arxiv_2205_07016.no_norm_pm_of_lt` ($q^2 p < 2(p(n) - 1)$) and `Papers.arxiv_2205_07016.eventually_no_norm_pm_prime` ($n \ge p + 1$).

---

### 6. Section 4 Legendre Symbol Claim (`main.tex:312-315`)

- **Compiled statement**: Asserts that for prime $p \equiv 1 \pmod 4$ and $d \equiv 3 \pmod 4$, $\left(\frac{d}{p}\right) = 1$.
- **Discrepancy & repair**: Refuted by `Papers.arxiv_2205_07016.not_section4_legendreSym_claim` ($\left(\frac{3}{5}\right) = -1$ and $\left(\frac{15}{13}\right) = -1$). Sound criterion taking `(hleg : legendreSym p (d : ℤ) = 1)` explicitly: `Papers.arxiv_2205_07016.one_lt_classNumber_quadraticAlgebra_of_legendreSym_eq_one` and `Papers.arxiv_2205_07016.eventually_one_lt_classNumber_quadraticAlgebra_family`.

---

### 7. Section 5 Concluding Remarks (`main.tex:328-329`)

- **Compiled statement**: For $a_1 = 1$, $t = 2$, $d = (z+1)^2 - 1$; squarefreeness of $d$ forces $z$ odd, and claims $d$ must have the Chakraborty–Hoque form $(2np)^2 - 1$.
- **Discrepancy & verification**: Odd $z$ gives $d = (2n)^2 - 1$ for $n = (z+1)/2 \ge 1$, proved in `Papers.arxiv_2205_07016.t2One_eq_pred_sq_sub_one_and_odd_z_of_squarefree`, whereas `Papers.arxiv_2205_07016.t2One_d_two_not_chakraborty_hoque` disproves $(2np)^2 - 1$ necessity at $d = 15 = 4^2 - 1$.
