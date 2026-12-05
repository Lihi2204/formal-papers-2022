# Formalization of *Some results on pseudo MV-algebras with square roots* (`arXiv:2210.09350v1`)

## Source & Attribution

- **Title**: *Some results on pseudo MV-algebras with square roots*
- **Author(s)**: Anatolij Dvurečenskij, Omid Zahiri
- **Copyright**: Copyright © 2022 Anatolij Dvurečenskij, Omid Zahiri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.09350v1 (`arXiv:2210.09350v1`); arXiv math.AC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes Anatolij Dvurečenskij and Omid Zahiri, *"Some results on pseudo MV-algebras with square roots"* (`arXiv:2210.09350v1`, submitted 2022-10-17), inside `namespace Papers.arxiv_2210_09350` on top of canonical pseudo MV-algebra and unital $\ell$-group carriers (`PseudoMVAlgebra`, `UnitIntervalPseudoMV`, `PseudoMVIdeal`, `UniversalGroup`, `IsSquareRoot`, `IsStrictSquareRoot`, `IsWeakSquareRoot`, `FirstOrder.Language`).

- **Scope note**: All sound compiled definitions, constructions, lemmas, propositions, theorems, corollaries, and examples in `main.tex` are proved faithfully, with sharp repairs for locally missing side conditions or typos and formal standard-Lean-axiom refutations for the four false general claims described below and in [Formalization Notes](#formalization-notes).

## Refuted Key Results

Four general claims in the compiled preprint (`arXiv:2210.09350v1`, `main.tex`) are mathematically false even under all standing assumptions of the paper (`[PseudoMVAlgebra M]`, `[Nontrivial M]`, linearly ordered, symmetric, and representable), and are formally disproved under standard Lean axioms (with non-vacuity witness `Papers.arxiv_2210_09350.heisenbergLex4Q_standing_witness` on `UnitIntervalPseudoMV HeisenbergLex4Q HeisenbergLex4Q.unit`; see [Formalization Notes](#formalization-notes)):

- **Proposition 3.3(8) first inequalities and weak extension (`main.tex:350, 375`, `arXiv:2210.09350v1`)**: refuted by `Papers.arxiv_2210_09350.refute_prop_3_2_8_pImpL`, `Papers.arxiv_2210_09350.refute_prop_3_2_8_pImpR`, `Papers.arxiv_2210_09350.refute_prop_3_2_8_first_part`, and `Papers.arxiv_2210_09350.refute_prop_3_2_weak_extension_3_2_8` in `SquareRootProps.lean` (see [Formalization Notes](#formalization-notes)); the "moreover" equivalence holds and forces commutativity (`Papers.arxiv_2210_09350.prop_3_2_8_moreover`, `Papers.arxiv_2210_09350.submultiplicative_add_comm`). Downstream results not formalized (depend on refuted Proposition 3.3(8)): None — all downstream results (Proposition 3.4, Proposition 3.3(9), Proposition 3.3(10) diagonal/fixed-point clauses, Proposition 3.5(viii), etc.) hold unconditionally by independent proofs formalized without the refuted inequalities.
- **Proposition 3.3(10) first inequality (`main.tex:355`, `arXiv:2210.09350v1`)**: refuted by `Papers.arxiv_2210_09350.refute_prop_3_2_10_first_part` in `SquareRootProps.lean` (see [Formalization Notes](#formalization-notes)); the diagonal identity `Papers.arxiv_2210_09350.prop_3_2_10_second`, fixed-point identity `Papers.arxiv_2210_09350.prop_3_2_10_third`, and commutative identity `Papers.arxiv_2210_09350.apply_pMul_eq_sup_of_add_comm` are proved. Downstream results not formalized (depend on refuted Proposition 3.3(10)): None (`prop_3_2_9` and `prop_rmk_cor_viii_eq` hold independently).
- **Proposition 3.3(14) first inequality (`main.tex:371`, `arXiv:2210.09350v1`)**: refuted by `Papers.arxiv_2210_09350.heisenbergLex4Q_not_forall_prop_3_2_14` and `Papers.arxiv_2210_09350.refute_prop_3_2_14_first_part` in `SquareRootProps.lean` (see [Formalization Notes](#formalization-notes)); the "moreover" equality under submultiplicativity / commutativity is proved in `Papers.arxiv_2210_09350.prop_3_2_14_moreover` and `Papers.arxiv_2210_09350.prop_3_2_14_of_add_comm`. Downstream results not formalized (depend on refuted Proposition 3.3(14)): None.
- **General $r$-invariance of prime ideals (`main.tex:778–779`, `arXiv:2210.09350v1`)**: refuted by `Papers.arxiv_2210_09350.realUnitInterval_prime_bot_not_rInvariant` and `Papers.arxiv_2210_09350.refute_prime_ideal_r_invariant` in `AlgebraAndVarieties.lean` via `P = ⊥` on `UnitIntervalPseudoMV ℝ 1` (see [Formalization Notes](#formalization-notes)); Proposition 3.11 (`Papers.arxiv_2210_09350.prop_invIdeal`) correctly characterizes $r$-invariant normal ideals as Boolean ideals. Downstream results not formalized (depend on refuted prime-ideal $r$-invariance): None.

For locally repairable discrepancies (Proposition 3.5(iii) $2n$ vs. $2^n$, nontriviality hypotheses in Example 3.7(vii), Theorem 4.3, and Theorem 5.5, and Section 6 typographical corrections), see [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source Coverage | Main Declarations |
| --- | --- | --- |
| `Papers/arxiv-2210.09350.lean` | Umbrella export | Re-exports all 10 leaf modules |
| `Defs.lean` | §2–§4 predicates & languages | `IsStandardSquareRoot`, `IsStrictWeakSquareRoot`, `IsRInvariantIdeal`, `IsBooleanIdeal`, `IsCyclicOfOrder`, `IsStronglyAtomless`, `pmvLanguage`, `pmvRootLanguage`, variety classes |
| `Preliminaries.lean` | §2 (`main.tex:170–287`) | `pmv_axioms_and_distribLattice`, `prodLex_lub_glb_iff_total`, `gammaPsiEquivalence`, `pmv_prop_{i..xi}`, ideal & representability theorems |
| `SquareRootProps.lean` | §3.1 (`main.tex:301–527`) | `prop_3_2_*`, `weakSquareRoot_prop_3_2_*`, `pr_equi_tfae`, `submultiplicative_add_comm`, Case-2 disproofs (`refute_prop_3_2_{8,10,14}*`) |
| `SquareRootBounds.lean` | §3.1 (`main.tex:529–577`) | `squareRoot_pMul_comm_iff`, `prop_rmk_cor_{i..viii}`, `dyadicUnitInterval`, `not_rmk_cor_iii_literal`, `prop_rmk_cor_iii` |
| `SquareRootExamples.lean` | §3.2 (`main.tex:656–718`) | `ex_sym_{1,2}`, `ex_3_4_{i..vii}`, `ex_3_4_vii_trivial_counterexample`, `ex_3_4_vii_of_nontrivial` |
| `AlgebraAndVarieties.lean` | §3.2 (`main.tex:720–939`) | `thm_3_5`, `prop_Homo`, `cor_corHom_{i,ii}`, `refute_prime_ideal_r_invariant`, `prop_invIdeal`, `rmk_3_6`, `thm_variety`, `thm_corHome`, `lem_3_9`, `thm_intv1` |
| `StrictAndAtomless.lean` | §4 (`main.tex:942–1182`) | `IteratedSquareRootImage`, `rmk_intv5_*`, `prop_strict_pro`, `thm_3_10`, `cor_proper_pmv`, `cor_dipmvsq`, `rmk_3_15`, `pmvSubmulSQClass_ssubset_pmvSQClass`, `prop_3_16`, `thm_3_17` |
| `Representation.lean` | §5 (`main.tex:1186–1395`) | `thm_7_1`, `thm_7_2`, `thm_7_3`, `thm_th_wsr`, `thm_th_D`, `not_thm_th_D_without_nontrivial`, `thm_th_sym`, `cor_co_strict_{1..4}`, `prop_pr_symm` |
| `StrongAtomlessEquiv.lean` | §5 (`main.tex:1397–1485`) | `lem_3_17_1`, `thm_8_1`, `isStrictSquareRoot_iff_isStronglyAtomless_of_representable`, `hasStrictSquareRoot_iff_isStronglyAtomless_of_hasSquareRoot`, `mv_thm_8_1`, `mv_strict_iff_stronglyAtomless` |
| `Examples.lean` | §6 (`main.tex:1488–1564`) | `SemidirectLexProd`, `PosRealAffineGroup`, `exExampleRoot`, `pmvSQClass_ssubset_pmvWSQClass`, `ex_sym_2_strictWeakSquareRoot_not_hasSquareRoot`, `ExpAffineGroup`, `expAffineRoot2`, `expAffineRoot3` |

## Formalization Notes

Reference source: Anatolij Dvurečenskij and Omid Zahiri, *"Some results on pseudo MV-algebras with square roots"*, `arXiv:2210.09350v1` (2022-10-17, compiled `main.tex`). All refutations, counterexamples, and sharp repairs below are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Irreparably False General Claims

The four claims below fail in full generality even when retaining every standing hypothesis of the paper (`[PseudoMVAlgebra M]`, `[Nontrivial M]`, symmetric, linearly ordered, and representable). None of the subsequent theorems in the paper strictly depend on them (every downstream statement holds independently by alternative direct proofs).

1. **Proposition 3.3(8) first inequalities and weak extension (`main.tex:350, 375`, `arXiv:2210.09350v1`)**
   - **Claimed**: For every pseudo MV-algebra $M$ with a square root (or weak square root) $r$, $r(x) \to r(y) \le r(x \to y)$ and $r(x) \rightsquigarrow r(y) \le r(x \rightsquigarrow y)$ for all $x, y \in M$.
   - **Disproof**: Refuted on the linearly ordered, symmetric, representable strict square-root pseudo MV-algebra `UnitIntervalPseudoMV HeisenbergLex4Q HeisenbergLex4Q.unit` (`Papers.arxiv_2210_09350.heisenbergLex4Q_standing_witness` in `SquareRootProps.lean`) via `Papers.arxiv_2210_09350.refute_prop_3_2_8_pImpL`, `Papers.arxiv_2210_09350.refute_prop_3_2_8_pImpR`, `Papers.arxiv_2210_09350.refute_prop_3_2_8_first_part`, and `Papers.arxiv_2210_09350.refute_prop_3_2_weak_extension_3_2_8`.
   - **Valid parts preserved**: The "moreover" equivalence in `(8)` (`r(x) ⊙ r(y) ≤ r(x ⊙ y)` iff `r` preserves `→` and `⇝`, which in fact forces `M` to be a commutative MV-algebra by `Papers.arxiv_2210_09350.submultiplicative_add_comm`) is formalized in `Papers.arxiv_2210_09350.prop_3_2_8_moreover` and `Papers.arxiv_2210_09350.prop_3_2_8_moreover_weak`. Proposition 3.4 (`main.tex:507–516`) is proved independently in `Papers.arxiv_2210_09350.pr_equi_tfae`.

2. **Proposition 3.3(10) first inequality (`main.tex:355`, `arXiv:2210.09350v1`)**
   - **Claimed**: For every pseudo MV-algebra $M$ with a square root $r$, $r(x \odot y) \le (r(x) \odot r(y)) \vee r(0)$ for all $x, y \in M$.
   - **Disproof**: Refuted on `UnitIntervalPseudoMV HeisenbergLex4Q HeisenbergLex4Q.unit` in `Papers.arxiv_2210_09350.refute_prop_3_2_10_first_part` (`SquareRootProps.lean`).
   - **Valid parts preserved**: The diagonal identity `r (x ⊙ x) = (r x ⊙ r x) ⊔ r 0`, the fixed-point identity `r 0 ≤ x → r (x ⊙ x) = x`, and the commutative MV-algebra identity are formalized in `Papers.arxiv_2210_09350.prop_3_2_10_second`, `Papers.arxiv_2210_09350.prop_3_2_10_third`, and `Papers.arxiv_2210_09350.apply_pMul_eq_sup_of_add_comm`. Proposition 3.3(9) (`Papers.arxiv_2210_09350.prop_3_2_9`) and Proposition 3.5(viii) (`Papers.arxiv_2210_09350.prop_rmk_cor_viii_eq`, `Papers.arxiv_2210_09350.prop_rmk_cor_viii`) are proved unconditionally without `(10)`.

3. **Proposition 3.3(14) first inequality (`main.tex:371`, `arXiv:2210.09350v1`)**
   - **Claimed**: For every pseudo MV-algebra $M$ with a square root $r$, $(r(x) \odot r(0)^-) \oplus r(y) \le r(x \oplus y)$ for all $x, y \in M$.
   - **Disproof**: Refuted on `UnitIntervalPseudoMV HeisenbergLex4Q HeisenbergLex4Q.unit` at $x = (0, 0, 1, 0)$ and $y = (0, 1, -1, 0)$ in `Papers.arxiv_2210_09350.heisenbergLex4Q_not_forall_prop_3_2_14` and `Papers.arxiv_2210_09350.refute_prop_3_2_14_first_part` (`SquareRootProps.lean`).
   - **Valid parts preserved**: Equality holds under submultiplicativity `∀ a b, r a ⊙ r b ≤ r (a ⊙ b)` (in particular on commutative MV-algebras), proved in `Papers.arxiv_2210_09350.prop_3_2_14_moreover_weak`, `Papers.arxiv_2210_09350.prop_3_2_14_moreover`, and `Papers.arxiv_2210_09350.prop_3_2_14_of_add_comm`.

4. **General $r$-invariance of prime ideals (`main.tex:778–779`, `arXiv:2210.09350v1`)**
   - **Claimed**: Every prime ideal $P$ of a pseudo MV-algebra $M$ with a square root $r$ is $r$-invariant ($r(P) \subseteq P$).
   - **Disproof**: Even in the standard MV-algebra `UnitIntervalPseudoMV ℝ 1` with `realSquareRoot` ($r(x) = (x+1)/2$), the zero ideal `⊥` is prime, yet $0 \in \bot$ and $r(0) = 1/2 \notin \bot$. Formalized in `Papers.arxiv_2210_09350.realUnitInterval_prime_bot_not_rInvariant` and `Papers.arxiv_2210_09350.refute_prime_ideal_r_invariant` (`AlgebraAndVarieties.lean`). Note that Proposition 3.11 immediately following it (`Papers.arxiv_2210_09350.prop_invIdeal`) correctly characterizes $r$-invariant normal ideals as Boolean ideals.

### 2. Locally Repairable Discrepancies and Missing Side Conditions

1. **Proposition 3.5(iii) (`main.tex:556`)**: The exponent is written as $x_n^{2n} = x$ (`pPow (seq n) (2 * n) = x`), whereas iterating $r$ yields $x_n^{2^n} = x$. Refuted literally at $n = 3$, $x = 1/2$ in the dyadic MV-algebra (`Papers.arxiv_2210_09350.not_exists_pPow_six_dyadicUnitInterval`, `Papers.arxiv_2210_09350.not_rmk_cor_iii_literal`) and proved in sharp form for $2^n$ (`Papers.arxiv_2210_09350.prop_rmk_cor_iii`).
2. **Example 3.7(vii) (`main.tex:717`)**: Claims `Γ(ℤ ×ₗ G, (1, 0))` has no weak square roots for an arbitrary $\ell$-group $G$. For trivial `G = PUnit`, `Γ(ℤ ×ₗ PUnit, (1, 0)) ≃ Bool` has square root `id` (`Papers.arxiv_2210_09350.ex_3_4_vii_punit_hasSquareRoot`, `Papers.arxiv_2210_09350.ex_3_4_vii_trivial_counterexample`). The statement holds under `[Nontrivial G]` (`Papers.arxiv_2210_09350.ex_3_4_vii_of_nontrivial`).
3. **Theorem 4.3 exclusivity (`main.tex:1055–1063`)**: States that $M$ satisfies "only one of" (i) Boolean, (ii) strict, or (iii) $M \cong M_1 \times M_2$. On a subsingleton algebra (`0 = 1`), (i), (ii), and (iii) all hold (`Papers.arxiv_2210_09350.not_thm_3_10_exclusive_of_subsingleton`), and without requiring $M_1, M_2$ nontrivial, `Bool ≃ Bool × PUnit` satisfies both (i) and (iii) (`Papers.arxiv_2210_09350.not_thm_3_10_exclusive_without_nontrivial_factors`). Both the unguarded exhaustive statement (`Papers.arxiv_2210_09350.thm_3_10_exhaustive`) and exact mutual exclusivity under `[Nontrivial M]` and nontrivial factors (`Papers.arxiv_2210_09350.thm_3_10`) are formalized.
4. **Theorem 5.5 (`main.tex:1308–1312`)**: Embedding the dyadic MV-algebra requires `0 ≠ 1` (`[Nontrivial M]`, the standing convention of `main.tex:239`), refuted for subsingletons via `UnitIntervalPseudoMV PUnit 0` (`Papers.arxiv_2210_09350.not_thm_th_D_without_nontrivial`) and proved under `[Nontrivial M]` (`Papers.arxiv_2210_09350.thm_th_D`, `Papers.arxiv_2210_09350.thm_th_D_strictWeak`).
5. **Section 6 semidirect product & affine examples (`main.tex:1493–1564`)**:
   - `main.tex:1493, 1495`: With `((h₁, g₁) + (h₂, g₂)).snd = φ_{h₂}(g₁) + g₂`, associativity requires the right-action law `φ_{a+b} = φ_b ∘ φ_a` (`Papers.arxiv_2210_09350.SemidirectLexProd.add_assoc_iff_rightAction`), which coincides with `φ_a ∘ φ_b` when $H$ is abelian.
   - `main.tex:1508`: Symmetry of $M^{\phi}_{H, u}(G)$ requires both `φ_u = id` and centrality of $u$ in $H$ (`Papers.arxiv_2210_09350.SemidirectLexProd.isSymmetricPseudoMV_unitInterval_iff`).
   - `main.tex:1543`: Prints `((h, g) + (2, 0))/2 = (2h, 2g)` where `(h, g) + (2, 0) = (2h, 2g)` and its half is `(√(2h), (2/(√(2h)+1))g)`; refuted literally (`Papers.arxiv_2210_09350.refute_posRealAffine_add_unit_half_typo`) and proved cleanly (`Papers.arxiv_2210_09350.posRealAffineGroup_add_unit_half`).
   - `main.tex:1545`: Strict inequality `((h, g) + (2, 0))/2 ≠ r(h, g) ≠ (√(2h), (2/√(2h))g)` holds for $g \neq 0$ and is an equality when $g = 0$ (`Papers.arxiv_2210_09350.exExample_half_comparison`).
   - `main.tex:1549`: Prints `r(h, g) ⊙ r(1, 0) = (√(2h), ...) = (√h, ...)`; the first scaling coordinate is √h, not √(2h) (`Papers.arxiv_2210_09350.refute_exExample_pMul_zero_typo`, `Papers.arxiv_2210_09350.exExampleRoot_pMul_apply_zero_formulas`).
   - `main.tex:1561`: Refers to `$M$` where `$M_2$` is intended (`Papers.arxiv_2210_09350.isStrictWeakSquareRoot_expAffineRoot2_not_hasSquareRoot`).

### 3. Minor Typographical Notes

- `main.tex:1131`: Cites `Proposition 4.3` (referring to Theorem 4.3).
- `main.tex:1247`: Prints `\varphi(x) + \varphi(x)` in place of `\varphi(x) + \varphi(u)`.
- `main.tex:1265`: Writes `(x + 1)/2` in place of `(x + u)/2`.
- `main.tex:1268`: Prints `[0, w]` in the second factor where `[0, v]` (`v = w^-`) is intended.
- `main.tex:1400`: Informal introduction remark paraphrases Höhle's Lemma 4.14 without noting completeness/existence of a square root; Theorems 4.9 and 5.10 themselves are stated and proved accurately under the square-root hypothesis (`Papers.arxiv_2210_09350.hasStrictSquareRoot_iff_isStronglyAtomless_of_hasSquareRoot`, `Papers.arxiv_2210_09350.mv_strict_iff_stronglyAtomless`).
