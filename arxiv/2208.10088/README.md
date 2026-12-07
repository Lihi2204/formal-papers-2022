# Diophantine Equation $n(x^4+y^4)=z^4+w^4$ (`arXiv:2208.10088v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Seiji Tomita** and **Oliver Couto**, *"Diophantine Equation $n(x^4+y^4)=z^4+w^4$"* (`arXiv:2208.10088v1`), inside `namespace Papers.arxiv_2208_10088`.

## Formalization Notes

### Statement and Proof-Step Discrepancies (`arXiv:2208.10088v1`)

This note records six discrepancies in Seiji Tomita and Oliver Couto, *"Diophantine Equation $n(x^4+y^4)=z^4+w^4$"* (`arXiv:2208.10088v1`, `main.tex`), together with the formal proofs, adjusted formulations, and compiling counterexamples in `Papers.arxiv_2208_10088`.

### 1. Section 2, Proof of Theorem 1 (`main.tex:72-79`): Omitted Nondegeneracy Conditions $m \neq 0$, $n \neq 0$, and $|m| \neq |n|$

- **Compiled claim (`arXiv:2208.10088v1`, `main.tex:72-79`)**: In the proof of Theorem 1 (`main.tex:40-42`), the text assumes arbitrary same-parity integers $m, n$ and claims without restriction that $Q(0, n)$ yields a birational equivalence with the elliptic curve $E$ (`main.tex:66-68`) and that $P = \bigl(\frac{2m^2(n^4+2m^4)}{n^2}, \frac{-16m(-m^8+n^8)}{n^3}\bigr)$ has infinite order on $E$.
- **Mathematical analysis**: Theorem 1 itself (`main.tex:40-42`) holds unconditionally for all same-parity integers $m, n$: when $|m| = |n|$ one has $a^2 + b^2 = m^4$ and $(x, y, z, w) = (k, 1, mk, m)$ gives infinitely many primitive solutions, and when $m = 0 \neq n$ or $n = 0 \neq m$ one has $a^2 + b^2 = 8c^4$ ($n = 2c$ or $m = 2c$), which inherits infinitely many primitive solutions from $n = 8$. However, the elliptic-curve proof step at `main.tex:72-79` fails at the degenerate cases: when $n = 0$, the coefficients of $E$ and coordinates of $P$ divide by $n$; when $m = 0$ and $n \neq 0$, $P = (0, 0)$ is a $2$-torsion point ($2P = \mathcal{O}$); and when $|m| = |n|$, $\Delta(E) = 262144(m^4 - n^4)^4(m^4 + n^4)^2 = 0$ and $Y(P) = 0$. Under $m \neq 0$, $n \neq 0$, and $|m| \neq |n|$, $E$ is an elliptic curve over $\mathbb{Q}$ and Nagell–Lutz applied to $2P$ (for $|m| \ge 3$) or $3P$ (for $|m| \in \{1, 2\}$) proves that $P$ has infinite order.
- **Counterexamples (`firstMethod_errata_m_eq_zero`, `firstMethod_errata_abs_m_eq_abs_n`)**: At $(m, n) = (0, 2)$ (same parity), `firstMethodCurve 0 2` is elliptic and $P = (0, 0)$ satisfies $2P = \mathcal{O}$; at $(m, n) = (1, 1)$ (same parity), $\Delta(\text{firstMethodCurve } 1\; 1) = 0$ and $P = (6, 0)$.
- **Formalized Lean theorems**: `firstMethodPoint_not_isOfFinAddOrder` in `Papers/arxiv_2208_10088/FirstMethodOrder.lean`; unconditional `theorem1_first_method` and `theorem1_half_fourth_power_sum` in `Papers/arxiv_2208_10088/FirstMethod.lean`.

### 2. Section 3, Polynomial Two-Square Identity (`main.tex:151-152`, `main.tex:154`): Printed Denominators

- **Compiled statement (`arXiv:2208.10088v1`, `main.tex:151-152`, `main.tex:154`)**: Writes
  $$p(t+1)^4 + p(t)^4 = (t^2 + a t + b)^2 + (c t^2 + d t + e)^2$$
  with $(a, b, c, e, p) = \bigl(d + 2, \frac{1}{2d} + 1, 1 + d, \frac{1}{2d}, 1 + d + \frac{1}{2d^2}\bigr)$, and repeats the same inverted denominators in $z^2 = t^2 + (d + 2)t + \frac{1}{2d} + 1$ and $w^2 = (1 + d)t^2 + d t + \frac{1}{2d}$ (`main.tex:154`).
- **Mathematical analysis**: In both displays, $d$ appears in the denominators instead of the numerators; replacing $\frac{1}{2d}$ by $\frac{d}{2}$ and $\frac{1}{2d^2}$ by $\frac{d^2}{2}$ gives $(b, e, p) = \bigl(\frac{d}{2} + 1, \frac{d}{2}, 1 + d + \frac{d^2}{2}\bigr)$, which satisfies the identity identically and yields $p = \frac{m^4 + 1}{2}$ upon substituting $d = m^2 - 1$.
- **Counterexample (`secondMethod_errata_line151_identity`)**: At $m = 3$ ($d = 8$) and $t = 0$, the printed values give $p((t+1)^4 + t^4) = \frac{1153}{128} \neq \frac{290}{256} = (t^2 + at + b)^2 + (ct^2 + dt + e)^2$.
- **Amended Lean theorems**: `secondMethod_repaired_identity_int`, `secondMethod_repaired_identity`, and `secondMethod_coeff_eq` in `Papers/arxiv_2208_10088/SecondMethodCurve.lean`.

### 3. Section 3, Birational Coordinate Transformation (`main.tex:168-171`): Basepoint Sign Mismatch

- **Compiled statement (`arXiv:2208.10088v1`, `main.tex:168-171`)**: Prints transformation formulas between quartic (2) $V^2 = (4m^6 + 5m^2)U^4 + (-8m^4 - 4)U^3 - 2m^2U^2 + 4U + m^2$ and $E$ (`main.tex:164`) with signs corresponding to basepoint $(0, m)$ rather than $(0, -m)$.
- **Mathematical analysis**: The curve $E$ on line 164 is Washington's Weierstrass model `quarticWeierstrass` for quartic (2) with basepoint $(0, -m)$ (since $a_1 = -4/m = 4/(-m)$ and $a_3 = 8m + 16m^5 = 2(-m)(-8m^4 - 4)$), so the birational maps between quartic (2) and $E$ are `quarticToWeierstrass (-2 * m ^ 2) 4 (-m)` and `weierstrassToQuartic (-2 * m ^ 2) 4 (-m)`.
- **Counterexample (`secondMethod_errata_birational_map`)**: At $m = 3$, the point $(X_2, Y_2) = (6886/9, -183680/9)$ lies on $E$ with $Y_2 \neq 0$, whereas the printed formulas send $(X_2, Y_2)$ to a pair $(U_{\mathrm{print}}, V_{\mathrm{print}})$ not satisfying quartic (2).
- **Amended Lean theorems**: `secondMethod_birational_sound_forward`, `secondMethod_birational_sound_inverse`, `secondMethod_birational_left_inv`, and `secondMethod_birational_right_inv` in `Papers/arxiv_2208_10088/SecondMethodCurve.lean`.

### 4. Section 3, Proof of Theorem 2 (`main.tex:162-175`): Omitted Condition $|m| \neq 1$

- **Compiled claim (`arXiv:2208.10088v1`, `main.tex:162-175`)**: In the proof of Theorem 2 (`main.tex:145-147`, stated for arbitrary odd $m$), the text asserts that quartic (2) is birationally equivalent to the elliptic curve $E$ and that $P = \bigl(\frac{2(m^4 + 2)}{m^2}, \frac{-16(-1 + m^8)}{m^3}\bigr)$ has infinite order on $E$.
- **Mathematical analysis**: Theorem 2 itself (`main.tex:145-147`) holds unconditionally for every odd integer $m$: when $|m| = 1$ one has $\frac{m^4 + 1}{2} = 1$, for which $(k, 1, k, 1)$ gives infinitely many primitive solutions. However, the elliptic-curve argument at `main.tex:162-175` fails at $m = \pm 1$: there $\Delta(E) = 262144(m^4 - 1)^4(m^4 + 1)^2 = 0$, the formula for $P$ evaluates to the singular node $(6, 0)$, and the nonsingular point $(-10, \mp 32)$ has order $2$. For every odd integer $m$ with $|m| \neq 1$, $E$ is an elliptic curve over $\mathbb{Q}$ and Nagell–Lutz applied to $3P$ proves that $P$ has infinite order.
- **Counterexample (`secondMethod_errata_abs_m_eq_one`)**: For $m \in \{1, -1\}$, $\Delta(\text{secondMethodCurve } m) = 0$, $(6, 0)$ is singular, and the nonsingular point $(-10, \mp 32)$ satisfies $2P = \mathcal{O}$.
- **Formalized Lean theorems**: `secondMethodPoint_not_isOfFinAddOrder` and unconditional `theorem2_second_method` in `Papers/arxiv_2208_10088/SecondMethod.lean`.

### 5. Section 5, Equation on Line 273 (`main.tex:272-273`): Extraneous Denominator $(-5 + k^2)^2$

- **Compiled statement (`arXiv:2208.10088v1`, `main.tex:272-273`)**: For $(x, y, w) = (2(k-2)(k-3), (k-1)(3k-7), -(25 + 5k^2 - 22k))$, writes
  $$z^2 = \frac{-w^2 + 17y^2}{4} = \frac{4(2k^2 - 5k + 1)(4k^2 - 15k + 13)}{(-5 + k^2)^2}.$$
- **Mathematical analysis**: Expanding $\frac{-w^2 + 17y^2}{4}$ directly yields the polynomial $4(2k^2 - 5k + 1)(4k^2 - 15k + 13)$ without the denominator $(-5 + k^2)^2$, which matches quartic (4) $V^2 = 8U^4 - 50U^3 + 105U^2 - 80U + 13$ on line 278 via $z = 2V$ and $k = U$.
- **Counterexample (`example17_errata_line273_denom`)**: At $k = 4$, $(-w(4)^2 + 17 y(4)^2)/4 = 884$, whereas $4(2 \cdot 4^2 - 5 \cdot 4 + 1)(4 \cdot 4^2 - 15 \cdot 4 + 13)/(-5 + 4^2)^2 = 884/121 \neq 884$.
- **Amended Lean theorems**: `example17_repaired_line273` and `example17_ratQuad_of_quartic` in `Papers/arxiv_2208_10088/Example17.lean`.

### 6. Section 6, Tuple Coordinate Ordering (`main.tex:323`, `main.tex:346`): $(x, y)$ and $(z, w)$ Swapped

- **Compiled statement (`arXiv:2208.10088v1`, `main.tex:323`, `main.tex:346`)**: Writes $(x, y, z, w) = (112, 71, 10, 37)$ on line 323 and $(x, y, z, w) = (174887242544, 240033770927, 68026751110, 68835707869)$ on line 346 for $97(x^4 + y^4) = z^4 + w^4$.
- **Mathematical analysis**: In the ansatz $(pt + 112)^4 + (qt + 71)^4 - 97(rt + 10)^4 - 97(t + 37)^4 = 0$ on line 324, the coordinates multiplied by $97$ are $(rt + 10, t + 37)$ and the right-hand coordinates are $(pt + 112, qt + 71)$, matching Table 4 (`main.tex:375`), which lists $(n, x, y, z, w) = (97, 10, 37, 112, 71)$.
- **Counterexample (`example97_errata_swapped_tuple`)**: Neither $(112, 71, 10, 37)$ nor $(174887242544, 240033770927, 68026751110, 68835707869)$ satisfies $97(x^4 + y^4) = z^4 + w^4$, whereas $(10, 37, 112, 71)$ and $(68026751110, 68835707869, 174887242544, 240033770927)$ are primitive solutions.
- **Amended Lean theorems**: `example97_seed_primitive`, `example97_derived_primitive`, `sec6_parametric_rational_sol`, `sec6_specialization_one`, and `example97_richmondGenStep_recovers_sec6` in `Papers/arxiv_2208_10088/Richmond.lean`.

## Source & Attribution

- **Title**: *Diophantine Equation $n(x^4+y^4)=z^4+w^4$*
- **Author(s)**: Seiji Tomita, Oliver Couto
- **Copyright**: Copyright © 2022 Seiji Tomita, Oliver Couto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.10088 (`arXiv:2208.10088v1`); arXiv math.GM (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, algebraic identities, birational equivalences, non-torsion proofs, infinitude theorems, table verifications, and formalization notes counterexamples in this formalization are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no conditional conjecture hypotheses.

Elliptic curves and affine rational point groups are represented directly on Mathlib's `WeierstrassCurve` and `WeierstrassCurve.Affine.Point` carriers, combined with `TauCeti`'s Nagell–Lutz torsion theorems (`WeierstrassCurve.isInteger_or_order_two_of_torsion_rat`, `WeierstrassCurve.lutz_nagell`, `WeierstrassCurve.Affine.Point.addEquivVariableChange`) and `PaperLib`'s affine quartic genus-one models (`WeierstrassCurve.QuarticEquation`, `WeierstrassCurve.quarticWeierstrass`, `WeierstrassCurve.infinite_quarticEquation_iff_infinite_point`).

Both main results—Theorem 1 (`theorem1_first_method`, together with the Section 1 formulation `theorem1_half_fourth_power_sum`) and Theorem 2 (`theorem2_second_method`)—are proved unconditionally as stated in `arXiv:2208.10088v1`. Three scope boundaries apply to auxiliary computational remarks in the paper: (i) for $E_{41}$ and $E_{17}$, the formalization proves that the distinguished points $P = (6, -11)$ and $P = (7, -6)$ have infinite order (`¬ IsOfFinAddOrder P`, establishing Mordell–Weil rank $\ge 1$) and verifies that the multiples $2P, 3P, 4P, 5P$ yield the solutions tabulated in Tables 2 and 3, without proving the paper's Sage claims that $\mathrm{rank} = 1$ or that $P$ generates the full Mordell–Weil group; (ii) for Table 4 and the Section 7 remark on $n \in \{34, 40, 50, 65, 73, 89\}$, `table4Solutions_spec` verifies primitivity, search-box bounds $0 < n < 1000$ and $0 < x, y, z, w < 50000$, and $n \equiv 1, 2, 8, 9 \pmod{16}$, and `section7_not_form_m4_add_n4_div_two` rules out $n = (a^4 + b^4)/2$ over $\mathbb{Z}$, whereas brute-force minimality of $n(x^4 + y^4)$ and exhaustive non-existence searches below $50000$ are not formalized; and (iii) `table4_all_infinitelyManySolutions` establishes infinitude for all $43$ Table 4 coefficients via quadric-pencil Nagell–Lutz elliptic-curve seed certificates (`QuadricPencil.lean`), while `Richmond.lean` independently formalizes the Section 6 tangent-plane derivation and Richmond's (1944) degree-$9$ transformation. Six statement and proof-step discrepancies in `arXiv:2208.10088v1` (omitted nondegeneracy conditions $m \neq 0$, $n \neq 0$, $|m| \neq |n|$ in the proof of Theorem 1; printed denominators in the Section 3 polynomial identity; birational transformation signs in Section 3; the omitted condition $|m| \neq 1$ in the proof of Theorem 2; an extraneous denominator on line 273 of Section 5; and swapped $(x, y) \leftrightarrow (z, w)$ tuple ordering in Section 6) are documented with adjusted formulations and compiling counterexamples in `## Formalization Notes` and the corresponding modules.

## Module Map

| Module | Contents & Source Correspondence (`arXiv:2208.10088v1`) |
|:--- |:--- |
| `Papers/arxiv_2208_10088/Defs.lean` | Diophantine equations `IsFourthPowerSumEq` and `IsRationalFourthPowerSumEq`, primitive nonzero solutions `IsPrimitiveFourthPowerSol`, infinitude predicate `HasInfinitelyManySolutions`, denominator-clearing bridges `hasInfinitelyManySolutions_of_infinite_rat_x_div_y` and `hasInfinitelyManySolutions_of_infinite_rat_z_div_w`, Nagell–Lutz non-torsion criteria over $\mathbb{Q}$, `brahmagupta_identity` (Sec. 2), and `isFourthPowerSumEq_cube_scaling` (Sec. 7). |
| `Papers/arxiv_2208_10088/QuadricPencil.lean` | Scaling invariance (`HasInfinitelyManySolutions.cube`, `HasInfinitelyManySolutions.mul_pow_four`), universal quadric-pencil identity `quadric_pencil_identity`, rational-seed Nagell–Lutz infinitude criteria (`hasInfinitelyManySolutions_of_rat_seed_infinite_weierstrass`, `hasInfinitelyManySolutions_of_seed_two`, `hasInfinitelyManySolutions_of_seed_three`), and infinitude for $n = 2$ (`hasInfinitelyManySolutions_two`) and $n = 8$ (`hasInfinitelyManySolutions_eight`). |
| `Papers/arxiv_2208_10088/FirstMethodCurve.lean` | Section 2 parameters $(a, b) = ((m^2 - n^2)/2, (m^2 + n^2)/2)$, opposite-parity remark `firstMethod_opposite_parity_link`, quadratic parameterization, quartic curve (1), elliptic curve $E$, integral model `firstMethodIntCurve`, discriminant, explicit birational coordinate maps, and distinguished rational point $P$. |
| `Papers/arxiv_2208_10088/FirstMethodOrder.lean` | Explicit $2P$ and $3P$ formulas and Nagell–Lutz infinite-order proof `firstMethodPoint_not_isOfFinAddOrder` for $P$ on `firstMethodCurve m n` when $m \neq 0$, $n \neq 0$, and $|m| \neq |n|$. |
| `Papers/arxiv_2208_10088/FirstMethod.lean` | Unconditional Theorem 1 (`theorem1_first_method`) for all same-parity integers $m, n$, Section 1 formulation `theorem1_half_fourth_power_sum`, $2Q$ and $3Q$ parametric families derived from $2P$ and $3P$, all $13$ rows of Table 1 (`firstMethodTable1_spec`), and Section 2 proof-step counterexamples (`firstMethod_errata_m_eq_zero`, `firstMethod_errata_abs_m_eq_abs_n`). |
| `Papers/arxiv_2208_10088/SecondMethodCurve.lean` | Section 3 counterexample `secondMethod_errata_line151_identity` and repaired polynomial two-square identity `secondMethod_repaired_identity`, rational parameterization of quartic (2), elliptic curve $E$, birational counterexample `secondMethod_errata_birational_map`, and repaired birational equivalences. |
| `Papers/arxiv_2208_10088/SecondMethod.lean` | Section 3 $|m| = 1$ singularity/torsion counterexample `secondMethod_errata_abs_m_eq_one`, Nagell–Lutz proof via $3P$ (`secondMethodPoint_not_isOfFinAddOrder`), unconditional Theorem 2 (`theorem2_second_method`) for all odd integers $m$, even-$m$ scaling equivalence, and degree-$4$ / degree-$12$ polynomial families (`secondMethodExampleDeg4_spec`, `secondMethodExampleDeg12_spec`). |
| `Papers/arxiv_2208_10088/Example41.lean` | Section 4 quartic curve, elliptic curve $E_{41}$, explicit birational maps, infinite-order point $P = (6, -11)$ (`example41Point_not_isOfFinAddOrder`), infinitude `example41_hasInfinitelyManySolutions`, and Table 2 (`example41_table2_solutions`, derived from $2P, 3P, 4P, 5P$). |
| `Papers/arxiv_2208_10088/Example17.lean` | Section 5 third-method quadratic system, line 273 counterexample `example17_errata_line273_denom` and repair `example17_repaired_line273`, elliptic curve $E_{17}$, infinite-order point $P = (7, -6)$ (`example17Point_not_isOfFinAddOrder`), infinitude `example17_hasInfinitelyManySolutions`, and Table 3 (`example17_table3_solutions`, derived from $2P, 3P, 4P, 5P$). |
| `Papers/arxiv_2208_10088/Richmond.lean` | Section 6 fourth method for $n = 97$, tuple-order counterexample `example97_errata_swapped_tuple`, tangent-plane derivation (`sec6_parametric_rational_sol`, `sec6_specialization_one`), and Richmond's (1944) general degree-$9$ transformation (`richmondGenStep_eq_zero`, `richmondFourthPowerStep`, `example97_richmondGenStep_recovers_sec6`). |
| `Papers/arxiv_2208_10088/Table4Infinitude.lean` | All $43$ rows of Table 4 (`table4Solutions`, `table4Solutions_spec`), infinitude for $n = 97$ (`table4_n97_hasInfinitelyManySolutions`) and all $43$ Table 4 rows via Nagell–Lutz certificates (`table4_all_infinitelyManySolutions`), plus Section 7 final remarks (`section7_example_two_to_eight`, `section7_not_form_m4_add_n4_div_two`). |
| `Papers/arxiv_2208_10088.lean` | Top-level public umbrella re-exporting all modules of the formalization. |
