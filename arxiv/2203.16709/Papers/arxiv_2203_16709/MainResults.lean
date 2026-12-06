module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Jaklitsch, Thomas C. Martinez,
   Steven J. Miller, and Sagnik Mukherjee,
   "Class Numbers and Pell's Equation $x^2 + 105y^2 = z^2$", arXiv:2203.16709 (v1),
   https://arxiv.org/abs/2203.16709. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BinaryQuadraticForm.Ambiguous
public import Papers.arxiv_2203_16709.PellCounting
public import Papers.arxiv_2203_16709.CaseD105
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Papers.arxiv_2203_16709.PellStructure
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport

/-!
# General Norm-One Group Structure, Counting Theorems, and Sharpness Witnesses

This module formalizes Section 1 of *Class Numbers and Pell's Equation $x^2 + 105 y^2 = z^2$*
(`arXiv:2203.16709v1`), covering:

1. Mordell's theorem for the rational points $E(\mathbb{Q})$ of an elliptic curve over
   $\mathbb{Q}$, decomposing $E(\mathbb{Q}) \simeq \mathbb{Z}^r \oplus
   E(\mathbb{Q})_{\mathrm{tors}}$ with finite torsion subgroup;
2. Yekutieli's algebraic framework on the rational unit circle $G_1(\mathbb{Q})$, the direct
   product decomposition $G_1(\mathbb{Q}) \simeq \mathcal{O}_{\mathbb{Q}(i)}^\times \times
   \mathbb{Z}^{(\mathcal{P}_1)}$, and the explicit bijection and counting theorem for normalized
   Pythagorean triples of hypotenuse $c > 1$;
3. The general imaginary quadratic norm-one ellipse framework $G_D(\mathbb{Q})$ for squarefree
   $D > 1$ with $D \equiv 1, 2 \pmod 4$ and elementary $2$-abelian form class group $C(-4D)$,
   including existence and uniqueness of prime-denominator solutions at split odd primes,
   prime-power factorization, denominator recovery, the orbit-quotient bijection
   $T_2(c)/\Gamma \simeq T_1(c)$, and the exact $2^{\omega(c)-1}$ counting formula;
4. Self-contained counterexamples certifying the exact boundary hypotheses documented in
   `README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2203_16709.mordell_point_fg`, `Papers.arxiv_2203_16709.mordell_structure`,
  `Papers.arxiv_2203_16709.mordell_theorem`: finite generation and $\mathbb{Z}^r \oplus T$
  structure of $E(\mathbb{Q})$.
* `Papers.arxiv_2203_16709.yekutieliPrimeGen`,
  `Papers.arxiv_2203_16709.groupDecompositionOne`,
  `Papers.arxiv_2203_16709.group_decomposition_one`: canonical prime generators and
  $U \times F$ decomposition of $G_1(\mathbb{Q})$.
* `Papers.arxiv_2203_16709.yekutieliGenSet`, `Papers.arxiv_2203_16709.yekutieliEquiv`,
  `Papers.arxiv_2203_16709.yekutieli_bijection`,
  `Papers.arxiv_2203_16709.yekutieli_theorem_part1`,
  `Papers.arxiv_2203_16709.yekutieli_theorem_part2`: bijection from
  $\{\zeta_{p_1}^{n_1} \prod_{p \ne p_1} \zeta_p^{\pm n_p}\}$ onto normalized Pythagorean
  triples of hypotenuse $c > 1$ and the $2^{\omega(c)-1}$ count.
* `Papers.arxiv_2203_16709.rat_circle_from_prime_sum_sq`,
  `Papers.arxiv_2203_16709.yekutieli_zeta_footnote_counterexample`,
  `Papers.arxiv_2203_16709.exists_sum_sq_prime_eq_unit_mul_yekutieliPrimeGen`: prime-denominator
  identity for $(x_0 + y_0 i)/(x_0 - y_0 i)$ when $x_0^2 + y_0^2 = p$, comparison with
  `yekutieliPrimeGen`, and denominator $25$ at $p = 5$ when $x_0^2 + y_0^2 = p^2$.
* `Papers.arxiv_2203_16709.classGroup_sq_eq_one_iff_pic_four_mul_sq_eq_one`,
  `Papers.arxiv_2203_16709.classGroup_sq_eq_one_of_pic_four_mul_sq_eq_one`,
  `Papers.arxiv_2203_16709.classGroup_sq_eq_one_iff_forall_mem_primitiveReducedForms`:
  equivalence between elementary-$2$ exponent of $\mathrm{Pic}(\mathcal{O}_{-4D})$,
  $\mathrm{Cl}(\mathcal{O}_{\mathbb{Q}(\sqrt{-D})})$, and Cox's reduced-form criterion.
* `Papers.arxiv_2203_16709.pellPrimeGen`, `Papers.arxiv_2203_16709.groupStructureJmmm`,
  `Papers.arxiv_2203_16709.theorem_group_structure_jmmm`: canonical prime generators
  $\zeta_p \in G_D(\mathbb{Q})$ and decomposition
  $G_D(\mathbb{Q}) \simeq \{\pm 1\} \times \mathbb{Z}^{(\mathcal{P}_D)}$.
* `Papers.arxiv_2203_16709.lemma_3_5_jmmm`,
  `Papers.arxiv_2203_16709.exists_normalizedPellSolution_prime_iff_legendreSym`,
  `Papers.arxiv_2203_16709.lemma_3_5_missing_legendre_counterexample`: unique normalized solution
  of denominator $p$ for split odd primes, with sharpness witness at $D = 105$ and
  $p \in \{3, 17\}$.
* `Papers.arxiv_2203_16709.theorem_3_6_jmmm`, `Papers.arxiv_2203_16709.theorem_3_6_jmmm_coords`,
  `Papers.arxiv_2203_16709.theorem_3_9_jmmm`: prime-power factorization and denominator recovery
  in $G_D(\mathbb{Q})$.
* `Papers.arxiv_2203_16709.pellPosSet`, `Papers.arxiv_2203_16709.pellSignedGenSet`,
  `Papers.arxiv_2203_16709.pellHalfGenSet`,
  `Papers.arxiv_2203_16709.pellQuotientEquivPosSet`,
  `Papers.arxiv_2203_16709.theorem_4_1_bijection`, `Papers.arxiv_2203_16709.theorem_4_1_jmmm`:
  explicit $T_2(c)/\Gamma \simeq T_1(c)$ bijection and $2^{\omega(c)-1}$ counting theorem for
  $c > 1$.
* `Papers.arxiv_2203_16709.theorem_4_1_c_eq_one_counterexample`,
  `Papers.arxiv_2203_16709.theorem_4_1_even_prime_counterexample`,
  `Papers.arxiv_2203_16709.eight_counterexample_mod_four_squarefree`,
  `Papers.arxiv_2203_16709.three_counterexample_mod_four`: sharpness witnesses at
  $c = 1$, $c = 2$ ($p = 2$), $D = 8$, and $D = 3$.

## Source correspondence

* Section 1.1, Theorem 1.1 (Mordell's theorem, line 373): `mordell_point_fg`, `mordell_structure`,
  `mordell_theorem`.
* Section 1.1, unit-circle multiplication examples (line 434): `pythag_circle_examples`.
* Section 1.2, Definition 1.2 and $G(\mathbb{Q}) = U \times F$
  (lines 456–470): `QuadraticAlgebra.IsNormalizedPythagTriple`,
  `QuadraticAlgebra.normalizedPythagTriples`, `QuadraticAlgebra.pythagTripleOfNormOne`,
  `yekutieliPrimeGen`, `groupDecompositionOne`, `group_decomposition_one`,
  `rat_circle_from_prime_sum_sq`, `yekutieli_zeta_footnote_counterexample`,
  `exists_sum_sq_prime_eq_unit_mul_yekutieliPrimeGen`.
* Section 1.2, Theorem 1.3 (Theorem 5.3 of `[Ye]`, lines 473–483): `yekutieliGenSet`,
  `yekutieliEquiv`, `yekutieli_bijection`, `yekutieli_theorem_part1`, `yekutieli_theorem_part2`.
* Section 1.3, Definition 1.4 and $G_D(\mathbb{Q}) = U \times F$
  (lines 494–505): `QuadraticAlgebra.IsNormalizedPellSolution`,
  `QuadraticAlgebra.normalizedPellSolutions`, `QuadraticAlgebra.pellTripleOfNormOne`,
  `classGroup_sq_eq_one_of_pic_four_mul_sq_eq_one`, `pellPrimeGen`, `groupStructureJmmm`,
  `theorem_group_structure_jmmm`.
* Section 1.3, Lemma 1.5 (Lemma 3.5 of `[JMMM]`, lines 508–510): `lemma_3_5_jmmm`,
  `exists_normalizedPellSolution_prime_iff_legendreSym`,
  `lemma_3_5_missing_legendre_counterexample`.
* Section 1.3, Theorem 1.6 (Theorem 3.6 of `[JMMM]`, lines 514–516): `theorem_3_6_jmmm`,
  `theorem_3_6_jmmm_coords`.
* Section 1.3, Theorem 1.7 (Theorem 3.9 of `[JMMM]`, lines 518–520): `theorem_3_9_jmmm`.
* Section 1.3, Theorem 1.8 (Theorem 4.1 of `[JMMM]`) and $T_1, T_2, T_2/\Gamma$ (lines 524–532):
  `pellPosSet`, `pellSignedGenSet`, `pellHalfGenSet`, `pellQuotientEquivPosSet`,
  `theorem_4_1_bijection`, `theorem_4_1_jmmm`, `theorem_4_1_c_eq_one_counterexample`,
  `theorem_4_1_even_prime_counterexample`.
* Section 2, concluding list of squarefree $D \equiv 1, 2 \pmod 4$ (line 885):
  `eight_counterexample_mod_four_squarefree`, `three_counterexample_mod_four`.

## Formalization Notes

* In `arXiv:2203.16709v1`, Section 1.2 (line 470), the displayed generator formula for
  $G(\mathbb{Q})$ writes $x_0^2 + y_0^2 = p^2$ inside $\zeta_p = (x_0 + y_0 i)/(x_0 - y_0 i)$;
  at $p = 5$ every positive solution to $x_0^2 + y_0^2 = 5^2$ yields denominator $25 \ne 5$
  (`yekutieli_zeta_footnote_counterexample`), whereas $x_0^2 + y_0^2 = p$ yields reduced
  denominator $p$ (`rat_circle_from_prime_sum_sq`) and agrees with `yekutieliPrimeGen` up to a
  Gaussian unit and sign (`exists_sum_sq_prime_eq_unit_mul_yekutieliPrimeGen`).
* In `arXiv:2203.16709v1`, Section 1.3, Lemma 1.5 (Lemma 3.5 of `[JMMM]`, lines 508–510) omits
  the split hypothesis $\bigl(\frac{-D}{p}\bigr) = 1$ on the odd prime $p$; at $D = 105$, neither
  $p = 3$ nor the unramified odd prime $p = 17$ admits a normalized solution of denominator $p$
  (`lemma_3_5_missing_legendre_counterexample`), while `lemma_3_5_jmmm` proves the sharp statement
  under $\bigl(\frac{-D}{p}\bigr) = 1$.
* In `arXiv:2203.16709v1`, Section 1.3, Theorem 1.8 (Theorem 4.1 of `[JMMM]`, lines 524–526)
  writes $c > 0$ rather than $c > 1$ and leaves oddness of the prime factors implicit in
  $\bigl(\frac{-D}{p_i}\bigr) = 1$; at $D = 105$, $c = 1$ has empty prime-factor set and zero
  normalized solutions (`theorem_4_1_c_eq_one_counterexample`), and $c = 2$ has
  `legendreSym 2 (-105) = 1` and `jacobiSym (-105) 2 = 1` with zero normalized solutions
  (`theorem_4_1_even_prime_counterexample`), while `theorem_4_1_jmmm` proves the sharp statement
  for $c > 1$ with `IsSplitOddPrime D p`.
* In `arXiv:2203.16709v1`, Section 2 (line 885), $D = 8$ appears in the list described as the
  subset of Euler's convenient numbers that are squarefree and congruent to $1$ or $2 \pmod 4$;
  `eight_counterexample_mod_four_squarefree` records that $8$ has elementary-$2$ form class group
  at discriminant $-32$ but is neither squarefree nor congruent to $1$ or $2 \pmod 4$, while
  `three_counterexample_mod_four` shows why the standing hypothesis $D \equiv 1, 2 \pmod 4$
  from the abstract (line 314) and Section 2 (line 885) is explicit in Section 1.3.
-/

public section

namespace Papers.arxiv_2203_16709

open NumberField QuadraticAlgebra TauCeti TauCeti.GlobalNumberFields
open scoped NumberField QuadraticAlgebra

attribute [local instance] instFactNotIsSquareNegNatCastRatNormOneSplitting
  instFactNotIsSquareNegOneRatNormOneSplitting instMulActionKleinUnitary
  instMulActionKleinNormOnePointsOfDenom instMulActionDihedralUnitary

/-! ### Section 1.1: Mordell's theorem for elliptic curves over `ℚ` -/

section Mordell

private theorem fg_addCommGroup_structure (G : Type) [AddCommGroup G] [AddGroup.FG G] :
    ∃ r : ℕ, Finite (AddCommGroup.torsion G) ∧
      Nonempty (G ≃+ (Fin r → ℤ) × AddCommGroup.torsion G) := by
  obtain ⟨r, ι, fι, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  let T := DirectSum ι fun i ↦ ZMod (p i ^ e i)
  have hnez : ∀ i : ι, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
  have hfinT : Finite T := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  let f₁ : G ≃+ (Fin r → ℤ) × T :=
    f.trans (Finsupp.addEquivFunOnFinite.prodCongr (AddEquiv.refl T))
  have hfst_zero : ∀ x : AddCommGroup.torsion G, (f₁ x.1).1 = 0 := fun x ↦ by
    have hord : IsOfFinAddOrder (f₁ x.1) := f₁.toAddMonoidHom.isOfFinAddOrder x.2
    obtain ⟨n, hn_pos, hn0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hord
    have hfst := congrArg Prod.fst hn0
    ext j
    have hj : (n : ℤ) * (f₁ x.1).1 j = 0 := by
      have h1 := congrFun hfst j
      simp only [Prod.smul_fst, Prod.fst_zero, Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul] at h1
      exact h1
    exact (mul_eq_zero.mp hj).resolve_left (Int.natCast_ne_zero.mpr hn_pos.ne')
  let eTors : T ≃+ AddCommGroup.torsion G :=
    { toFun := fun t ↦ ⟨f₁.symm (0, t), by
        rw [AddCommGroup.mem_torsion]
        have ht : IsOfFinAddOrder t := isOfFinAddOrder_of_finite t
        have h0t : IsOfFinAddOrder ((0 : Fin r → ℤ), t) := by
          simpa using (AddMonoidHom.inr (Fin r → ℤ) T).isOfFinAddOrder ht
        exact f₁.symm.toAddMonoidHom.isOfFinAddOrder h0t⟩
      invFun := fun x ↦ (f₁ x.1).2
      left_inv := fun t ↦ by simp
      right_inv := fun x ↦ Subtype.ext <| by
        dsimp only
        have hpair : ((0 : Fin r → ℤ), (f₁ x.1).2) = f₁ x.1 :=
          Prod.ext (hfst_zero x).symm rfl
        rw [hpair, f₁.symm_apply_apply]
      map_add' := fun t₁ t₂ ↦ Subtype.ext <| by
        change f₁.symm (0, t₁ + t₂) = f₁.symm (0, t₁) + f₁.symm (0, t₂)
        rw [← f₁.symm.map_add]
        simp }
  exact ⟨r, Finite.of_equiv T eTors.toEquiv,
    ⟨f₁.trans ((AddEquiv.refl (Fin r → ℤ)).prodCongr eTors)⟩⟩

/-- The group of rational points `E(ℚ)` on an elliptic curve `E` over `ℚ` is finitely generated. -/
theorem mordell_point_fg (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    AddGroup.FG E.toAffine.Point :=
  WeierstrassCurve.Affine.fg_point_of_numberField

/-- For every elliptic curve `E` over `ℚ`, the torsion subgroup of `E(ℚ)` is finite and `E(ℚ)`
decomposes as `(Fin r → ℤ) × AddCommGroup.torsion E.toAffine.Point` for some `r : ℕ`. -/
theorem mordell_structure (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ r : ℕ, Finite (AddCommGroup.torsion E.toAffine.Point) ∧
      Nonempty (E.toAffine.Point ≃+ (Fin r → ℤ) × AddCommGroup.torsion E.toAffine.Point) := by
  have : AddGroup.FG E.toAffine.Point := mordell_point_fg E
  exact fg_addCommGroup_structure E.toAffine.Point

/-- **Mordell's theorem**: for every elliptic curve `E` over `ℚ`, the abelian group `E(ℚ)` of
rational points is isomorphic to `(Fin r → ℤ) × T` for some rank `r : ℕ` and finite abelian group
`T`. -/
theorem mordell_theorem (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (r : ℕ) (T : Type) (_ : AddCommGroup T) (_ : Finite T),
      Nonempty (E.toAffine.Point ≃+ (Fin r → ℤ) × T) := by
  obtain ⟨r, hfin, ⟨e⟩⟩ := mordell_structure E
  exact ⟨r, AddCommGroup.torsion E.toAffine.Point, inferInstance, hfin, ⟨e⟩⟩

end Mordell

/-! ### Shared Picard-class bridge and half-sign prime-generator products -/

section SharedInfrastructure

/-- For squarefree `D ≥ 1` with `D ≡ 1` or `2 (mod 4)`, every ideal class of `ℚ(√(-D))` squares
to `1` iff every Picard class of the quadratic order of discriminant `-4D` squares to `1`. -/
theorem classGroup_sq_eq_one_iff_pic_four_mul_sq_eq_one {D : ℕ} [NeZero D]
    (hsf : Squarefree D) (hmod : D % 4 = 1 ∨ D % 4 = 2) :
    (∀ x : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)), x ^ 2 = 1) ↔
      ∀ c : Pic (QuadraticOrder.numberFieldOrder (-(4 * D : ℕ) : ℤ) (by omega)),
        c ^ 2 = 1 := by
  obtain ⟨e⟩ := QuadraticAlgebra.nonempty_classGroup_mulEquiv_pic_four_mul D hsf hmod
  refine ⟨fun h c ↦ ?_, fun h x ↦ ?_⟩
  · rw [← e.apply_symm_apply c, ← map_pow, h, map_one]
  · apply e.injective
    rw [map_pow, map_one]
    exact h (e x)

/-- Transfers the elementary-`2` exponent condition from `Pic(O_{-4D})` to the ideal class group of
`ℚ(√(-D))` for squarefree `D ≥ 1` with `D ≡ 1, 2 (mod 4)`. -/
theorem classGroup_sq_eq_one_of_pic_four_mul_sq_eq_one {D : ℕ} [NeZero D]
    (hsf : Squarefree D) (hmod : D % 4 = 1 ∨ D % 4 = 2)
    (hPic : ∀ c : Pic (QuadraticOrder.numberFieldOrder (-(4 * D : ℕ) : ℤ) (by omega)),
      c ^ 2 = 1) :
    ∀ x : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)), x ^ 2 = 1 :=
  (classGroup_sq_eq_one_iff_pic_four_mul_sq_eq_one hsf hmod).mpr hPic

/-- Equivalence between elementary-`2` exponent of `ClassGroup (𝓞 ℚ(√(-D)))` and Cox's ambiguity
criterion on all primitive reduced forms of discriminant `-4D`. -/
theorem classGroup_sq_eq_one_iff_forall_mem_primitiveReducedForms {D : ℕ} [NeZero D]
    (hsf : Squarefree D) (hmod : D % 4 = 1 ∨ D % 4 = 2) :
    (∀ x : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)), x ^ 2 = 1) ↔
      ∀ f ∈ primitiveReducedForms (4 * D), f.b = 0 ∨ f.a = f.b ∨ f.a = f.c := by
  exact (classGroup_sq_eq_one_iff_pic_four_mul_sq_eq_one hsf hmod).trans
    (TauCeti.BinaryQuadraticForm.forall_pic_sq_eq_one_iff_forall_mem_primitiveReducedForms
      (4 * D) (by omega))

private theorem gaussian_classGroup_sq_eq_one :
    ∀ x : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0)), x ^ 2 = 1 := by
  rw [classGroup_sq_eq_one_iff_forall_mem_primitiveReducedForms squarefree_one (Or.inl rfl)]
  decide +kernel

private theorem pell105_standing_assumptions :
    1 < 105 ∧ Squarefree 105 ∧ (105 % 4 = 1 ∨ 105 % 4 = 2) ∧
      ∀ c : Pic (QuadraticOrder.numberFieldOrder (-(4 * 105 : ℕ) : ℤ) (by omega)), c ^ 2 = 1 :=
  ⟨by decide, squarefree_105, Or.inl mod_four_105, forall_pic_420_sq_eq_one⟩

private lemma not_isSquare_of_one_lt_squarefree {D : ℕ} (hD : 1 < D) (hsf : Squarefree D) :
    ¬ IsSquare D := fun ⟨r, hr⟩ ↦ by
  rcases eq_or_ne r 0 with rfl | hr0
  · omega
  · have : 2 ≤ r := by nlinarith
    exact absurd (Nat.isUnit_iff.mp (hsf r (by rw [hr]))) (by omega)

private noncomputable def halfSignElem {D c : ℕ} [NeZero D] (hsf : Squarefree D)
    (hmod : D % 4 = 1 ∨ D % 4 = 2)
    (hCl : ∀ x : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)), x ^ 2 = 1)
    (hc : 1 < c) (hall : ∀ p ∈ c.primeFactors, IsSplitOddPrime D p)
    (ε : {p : ℕ // p ∈ c.primeFactors.erase
      (c.primeFactors.min' (Nat.nonempty_primeFactors.mpr hc))} → Bool) :
    unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0) :=
  let p₁ := c.primeFactors.min' (Nat.nonempty_primeFactors.mpr hc)
  have hp₁ : p₁ ∈ c.primeFactors := Finset.min'_mem _ _
  splitPrimeGen hsf hmod hCl ⟨p₁, hall p₁ hp₁⟩ ^ (c.factorization p₁ : ℤ) *
    ∏ q ∈ (c.primeFactors.erase p₁).attach,
      splitPrimeGen hsf hmod hCl ⟨q.1, hall q.1 (Finset.mem_of_mem_erase q.2)⟩ ^
        ((if ε q then (1 : ℤ) else -1) * (c.factorization q.1 : ℤ))

private theorem halfSignElem_eq_mul_prod {D c : ℕ} [NeZero D] (hsf : Squarefree D)
    (hmod : D % 4 = 1 ∨ D % 4 = 2)
    (hCl : ∀ x : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)), x ^ 2 = 1)
    (hc : 1 < c) (hall : ∀ p ∈ c.primeFactors, IsSplitOddPrime D p)
    (ε : {p : ℕ // p ∈ c.primeFactors.erase
      (c.primeFactors.min' (Nat.nonempty_primeFactors.mpr hc))} → Bool) :
    halfSignElem hsf hmod hCl hc hall ε =
      unitToUnitary D 1 * ∏ p ∈ c.primeFactors.attach,
        splitPrimeGen hsf hmod hCl ⟨p.1, hall p.1 p.2⟩ ^
          ((if hp : p.1 ∈ c.primeFactors.erase
              (c.primeFactors.min' (Nat.nonempty_primeFactors.mpr hc))
            then (if ε ⟨p.1, hp⟩ then (1 : ℤ) else -1) else 1) *
            (c.factorization p.1 : ℤ)) := by
  set p₁ := c.primeFactors.min' (Nat.nonempty_primeFactors.mpr hc)
  dsimp only [halfSignElem]
  rw [map_one, one_mul]
  have hp₁ : p₁ ∈ c.primeFactors := Finset.min'_mem _ _
  have hmem_attach : (⟨p₁, hp₁⟩ : {p // p ∈ c.primeFactors}) ∈ c.primeFactors.attach :=
    Finset.mem_attach _ _
  rw [← Finset.mul_prod_erase c.primeFactors.attach _ hmem_attach]
  congr 1
  · have hn : p₁ ∉ c.primeFactors.erase p₁ := Finset.notMem_erase p₁ _
    rw [dite_eq_right_iff.mpr fun h ↦ absurd h hn, one_mul]
  · refine Finset.prod_bij
      (fun q _ ↦ ⟨q.1, Finset.mem_of_mem_erase q.2⟩) ?_ ?_ ?_ ?_
    · intro q _; exact Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp q.2).1 (congrArg Subtype.val h), Finset.mem_attach _ _⟩
    · intro q₁ _ q₂ _ h; exact Subtype.ext (congrArg (fun x ↦ x.1) h)
    · intro r hr
      have hr_ne : r.1 ≠ p₁ := fun h ↦ (Finset.mem_erase.mp hr).1 (Subtype.ext h)
      exact ⟨⟨r.1, Finset.mem_erase.mpr ⟨hr_ne, r.2⟩⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
    · intro q _
      dsimp only
      simp only [q.2, ↓reduceDIte]

private theorem prod_primeFactors_pow_factorization {c : ℕ} (hc : c ≠ 0) :
    ∏ p ∈ c.primeFactors, p ^ c.factorization p = c :=
  Nat.factorization_inj
    (Finset.prod_ne_zero_iff.mpr fun _ hp ↦
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
    hc (Nat.factorization_prod_pow_eq_self fun _ hp ↦ Nat.prime_of_mem_primeFactors hp)

private theorem reducedDenom_halfSignElem {D c : ℕ} [NeZero D] (hsf : Squarefree D)
    (hmod : D % 4 = 1 ∨ D % 4 = 2)
    (hCl : ∀ x : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)), x ^ 2 = 1)
    (hc : 1 < c) (hall : ∀ p ∈ c.primeFactors, IsSplitOddPrime D p)
    (ε : {p : ℕ // p ∈ c.primeFactors.erase
      (c.primeFactors.min' (Nat.nonempty_primeFactors.mpr hc))} → Bool) :
    reducedDenom (halfSignElem hsf hmod hCl hc hall ε :
      QuadraticAlgebra ℚ (-(D : ℚ)) 0) = c := by
  let sgn : ℕ → ℤ := fun p ↦
    if hp : p ∈ c.primeFactors.erase (c.primeFactors.min' (Nat.nonempty_primeFactors.mpr hc))
    then (if ε ⟨p, hp⟩ then 1 else -1) else 1
  have heq : halfSignElem hsf hmod hCl hc hall ε =
      unitToUnitary D 1 * ∏ p ∈ c.primeFactors.attach,
        splitPrimeGen hsf hmod hCl ⟨p.1, hall p.1 p.2⟩ ^ (sgn p.1 * (c.factorization p.1 : ℤ)) :=
    halfSignElem_eq_mul_prod hsf hmod hCl hc hall ε
  rw [heq, reducedDenom_mul_prod_splitPrimeGen hsf hmod hCl 1 c.primeFactors hall c.factorization
    sgn (fun p _ ↦ by dsimp only [sgn]; split_ifs <;> simp)]
  exact prod_primeFactors_pow_factorization (by omega)

private theorem splitValHom_halfSignElem_min {D c : ℕ} [NeZero D] (hsf : Squarefree D)
    (hmod : D % 4 = 1 ∨ D % 4 = 2)
    (hCl : ∀ x : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)), x ^ 2 = 1)
    (hc : 1 < c) (hall : ∀ p ∈ c.primeFactors, IsSplitOddPrime D p)
    (ε : {p : ℕ // p ∈ c.primeFactors.erase
      (c.primeFactors.min' (Nat.nonempty_primeFactors.mpr hc))} → Bool) :
    let p₁ := c.primeFactors.min' (Nat.nonempty_primeFactors.mpr hc)
    Multiplicative.toAdd (splitValHom hsf hmod hCl (halfSignElem hsf hmod hCl hc hall ε))
      ⟨p₁, hall p₁ (Finset.min'_mem _ _)⟩ = (c.factorization p₁ : ℤ) := by
  intro p₁
  dsimp only [halfSignElem]
  rw [map_mul, map_zpow, splitValHom_splitPrimeGen, map_prod, toAdd_mul, toAdd_zpow, toAdd_ofAdd,
    toAdd_prod, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
    mul_one, Finset.sum_apply']
  have hsum0 : ∑ q ∈ (c.primeFactors.erase p₁).attach,
      (Multiplicative.toAdd (splitValHom hsf hmod hCl
        (splitPrimeGen hsf hmod hCl ⟨q.1, hall q.1 (Finset.mem_of_mem_erase q.2)⟩ ^
          ((if ε q then (1 : ℤ) else -1) * (c.factorization q.1 : ℤ)))))
        ⟨p₁, hall p₁ (Finset.min'_mem _ _)⟩ = 0 := by
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [map_zpow, splitValHom_splitPrimeGen, toAdd_zpow, toAdd_ofAdd, Finsupp.smul_apply]
    have hne : (⟨q.1, hall q.1 (Finset.mem_of_mem_erase q.2)⟩ : {p // IsSplitOddPrime D p}) ≠
        ⟨p₁, hall p₁ (Finset.min'_mem _ _)⟩ := fun h ↦
      (Finset.mem_erase.mp q.2).1 (congrArg Subtype.val h)
    rw [Finsupp.single_eq_of_ne hne.symm, smul_zero]
  rw [hsum0, add_zero]

private theorem splitValHom_halfSignElem_erase {D c : ℕ} [NeZero D] (hsf : Squarefree D)
    (hmod : D % 4 = 1 ∨ D % 4 = 2)
    (hCl : ∀ x : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)), x ^ 2 = 1)
    (hc : 1 < c) (hall : ∀ p ∈ c.primeFactors, IsSplitOddPrime D p)
    (ε : {p : ℕ // p ∈ c.primeFactors.erase
      (c.primeFactors.min' (Nat.nonempty_primeFactors.mpr hc))} → Bool)
    (q : {p : ℕ // p ∈ c.primeFactors.erase
      (c.primeFactors.min' (Nat.nonempty_primeFactors.mpr hc))}) :
    Multiplicative.toAdd (splitValHom hsf hmod hCl (halfSignElem hsf hmod hCl hc hall ε))
      ⟨q.1, hall q.1 (Finset.mem_of_mem_erase q.2)⟩ =
      (if ε q then (1 : ℤ) else -1) * (c.factorization q.1 : ℤ) := by
  let p₁ := c.primeFactors.min' (Nat.nonempty_primeFactors.mpr hc)
  dsimp only [halfSignElem]
  rw [map_mul, map_zpow, splitValHom_splitPrimeGen, map_prod, toAdd_mul, toAdd_zpow, toAdd_ofAdd,
    toAdd_prod, Finsupp.add_apply, Finsupp.smul_apply]
  have hne₁ : (⟨p₁, hall p₁ (Finset.min'_mem _ _)⟩ : {p // IsSplitOddPrime D p}) ≠
      ⟨q.1, hall q.1 (Finset.mem_of_mem_erase q.2)⟩ := fun h ↦
    (Finset.mem_erase.mp q.2).1 (congrArg Subtype.val h).symm
  rw [Finsupp.single_eq_of_ne hne₁.symm, smul_zero, zero_add, Finset.sum_apply',
    Finset.sum_eq_single q]
  · rw [map_zpow, splitValHom_splitPrimeGen, toAdd_zpow, toAdd_ofAdd, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · intro b _ hbq
    rw [map_zpow, splitValHom_splitPrimeGen, toAdd_zpow, toAdd_ofAdd, Finsupp.smul_apply]
    have hneb : (⟨b.1, hall b.1 (Finset.mem_of_mem_erase b.2)⟩ : {p // IsSplitOddPrime D p}) ≠
        ⟨q.1, hall q.1 (Finset.mem_of_mem_erase q.2)⟩ := fun h ↦
      hbq (Subtype.ext (congrArg (fun x : {p // IsSplitOddPrime D p} ↦ x.1) h))
    rw [Finsupp.single_eq_of_ne hneb.symm, smul_zero]
  · intro hmem; exact absurd (Finset.mem_attach _ _) hmem

private theorem halfSignElem_eq_of_splitValHom_eq_or_inv {D c : ℕ} [NeZero D]
    (hsf : Squarefree D) (hmod : D % 4 = 1 ∨ D % 4 = 2)
    (hCl : ∀ x : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)), x ^ 2 = 1)
    (hc : 1 < c) (hall : ∀ p ∈ c.primeFactors, IsSplitOddPrime D p)
    {ε₁ ε₂ : {p : ℕ // p ∈ c.primeFactors.erase
      (c.primeFactors.min' (Nat.nonempty_primeFactors.mpr hc))} → Bool}
    (hv : splitValHom hsf hmod hCl (halfSignElem hsf hmod hCl hc hall ε₁) =
        splitValHom hsf hmod hCl (halfSignElem hsf hmod hCl hc hall ε₂) ∨
      splitValHom hsf hmod hCl (halfSignElem hsf hmod hCl hc hall ε₁) =
        (splitValHom hsf hmod hCl (halfSignElem hsf hmod hCl hc hall ε₂))⁻¹) :
    ε₁ = ε₂ := by
  rcases hv with hsame | hinv
  · funext q
    have hq_val := congrFun (congrArg DFunLike.coe (congrArg Multiplicative.toAdd hsame))
      ⟨q.1, hall q.1 (Finset.mem_of_mem_erase q.2)⟩
    rw [splitValHom_halfSignElem_erase, splitValHom_halfSignElem_erase] at hq_val
    have hfac_pos : (0 : ℤ) < (c.factorization q.1 : ℤ) := Nat.cast_pos.mpr
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_of_mem_erase q.2)))
    have hsgn := mul_right_cancel₀ hfac_pos.ne' hq_val
    cases h1 : ε₁ q <;> cases h2 : ε₂ q
    · rfl
    · rw [h1, h2] at hsgn; norm_num at hsgn
    · rw [h1, h2] at hsgn; norm_num at hsgn
    · rfl
  · exfalso
    let p₁ := c.primeFactors.min' (Nat.nonempty_primeFactors.mpr hc)
    have hp₁_mem : p₁ ∈ c.primeFactors := Finset.min'_mem _ _
    have hp₁_val := congrFun (congrArg DFunLike.coe (congrArg Multiplicative.toAdd hinv))
      ⟨p₁, hall p₁ hp₁_mem⟩
    rw [toAdd_inv, Finsupp.coe_neg, Pi.neg_apply, splitValHom_halfSignElem_min,
      splitValHom_halfSignElem_min] at hp₁_val
    have hpos : (0 : ℤ) < (c.factorization p₁ : ℤ) := Nat.cast_pos.mpr
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp₁_mem))
    linarith

private theorem halfSignElem_injective {D c : ℕ} [NeZero D] (hsf : Squarefree D)
    (hmod : D % 4 = 1 ∨ D % 4 = 2)
    (hCl : ∀ x : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)), x ^ 2 = 1)
    (hc : 1 < c) (hall : ∀ p ∈ c.primeFactors, IsSplitOddPrime D p) :
    Function.Injective (halfSignElem hsf hmod hCl hc hall) := fun _ _ h ↦
  halfSignElem_eq_of_splitValHom_eq_or_inv hsf hmod hCl hc hall (Or.inl (congrArg _ h))

end SharedInfrastructure

/-! ### Section 1.2: Yekutieli's framework and Pythagorean triple counting (`D = 1`) -/

section Yekutieli

private def qaOneRingEquiv :
    QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0 ≃+* QuadraticAlgebra ℚ (-1 : ℚ) 0 where
  toFun z := ⟨z.re, z.im⟩
  invFun z := ⟨z.re, z.im⟩
  left_inv z := by ext <;> rfl
  right_inv z := by ext <;> rfl
  map_mul' x y := by ext <;> simp
  map_add' x y := by ext <;> simp

/-- Canonical multiplicative isomorphism between the norm-one groups of
`QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0` and `QuadraticAlgebra ℚ (-1 : ℚ) 0`. -/
@[nolint defsWithUnderscore] def unitaryOneEquiv :
    unitary (QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0) ≃*
      unitary (QuadraticAlgebra ℚ (-1 : ℚ) 0) where
  toFun z := ⟨qaOneRingEquiv z.1, by
    have hz := z.2
    rw [mem_unitary_neg_natCast_iff] at hz
    rw [← norm_eq_one_iff_mem_unitary, norm_def]
    simpa [qaOneRingEquiv, sq] using hz⟩
  invFun z := ⟨qaOneRingEquiv.symm z.1, by
    have hz := QuadraticAlgebra.norm_eq_one_iff_mem_unitary.mpr z.2
    rw [norm_def] at hz
    rw [mem_unitary_neg_natCast_iff]
    simpa [qaOneRingEquiv, sq] using hz⟩
  left_inv z := by ext <;> rfl
  right_inv z := by ext <;> rfl
  map_mul' x y := Subtype.ext (qaOneRingEquiv.map_mul x.1 y.1)

theorem re_unitaryOneEquiv (z : unitary (QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0)) :
    ((unitaryOneEquiv z : unitary _) : QuadraticAlgebra ℚ (-1 : ℚ) 0).re =
      (z : QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0).re := by
  simp [unitaryOneEquiv, qaOneRingEquiv]

theorem im_unitaryOneEquiv (z : unitary (QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0)) :
    ((unitaryOneEquiv z : unitary _) : QuadraticAlgebra ℚ (-1 : ℚ) 0).im =
      (z : QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0).im := by
  simp [unitaryOneEquiv, qaOneRingEquiv]

/-- Concrete unit-circle multiplication examples: squaring `(3 + 4i)/5` yields `(7, 24, 25)` and
multiplying `(3 + 4i)/5` by `(5 + 12i)/13` yields `(33, 56, 65)`. -/
theorem pythag_circle_examples :
    ∃ (h345 : IsNormalizedPythagTriple 3 4 5) (h51213 : IsNormalizedPythagTriple 5 12 13),
      let z345 := unitaryOneEquiv (ofPellSolution 1 3 4 5 h345.1)
      let z51213 := unitaryOneEquiv (ofPellSolution 1 5 12 13 h51213.1)
      ((z345 ^ 2 : unitary _) : QuadraticAlgebra ℚ (-1 : ℚ) 0) = ⟨-7 / 25, 24 / 25⟩ ∧
      pythagTripleOfNormOne (z345 ^ 2) = (7, 24, 25) ∧
      ((z345 * z51213 : unitary _) : QuadraticAlgebra ℚ (-1 : ℚ) 0) = ⟨-33 / 65, 56 / 65⟩ ∧
      pythagTripleOfNormOne (z345 * z51213) = (33, 56, 65) := by
  refine ⟨by decide, by decide, ?_⟩
  intro z345 z51213
  have h1 : ((z345 ^ 2 : unitary _) : QuadraticAlgebra ℚ (-1 : ℚ) 0) = ⟨-7 / 25, 24 / 25⟩ := by
    dsimp only [z345]
    rw [sq, MulMemClass.coe_mul]
    ext <;> simp only [re_mul, im_mul, re_unitaryOneEquiv, im_unitaryOneEquiv,
      re_ofPellSolution, im_ofPellSolution] <;> norm_num
  have h2 : ((z345 * z51213 : unitary _) : QuadraticAlgebra ℚ (-1 : ℚ) 0) =
      ⟨-33 / 65, 56 / 65⟩ := by
    dsimp only [z345, z51213]
    rw [MulMemClass.coe_mul]
    ext <;> simp only [re_mul, im_mul, re_unitaryOneEquiv, im_unitaryOneEquiv,
      re_ofPellSolution, im_ofPellSolution] <;> norm_num
  have hred1 := reduced_unique (x := -7) (y := 24) (c := 25) (by decide) (by decide) h1
  have hred2 := reduced_unique (x := -33) (y := 56) (c := 65) (by decide) (by decide) h2
  refine ⟨h1, ?_, h2, ?_⟩
  · rw [pythagTripleOfNormOne_def, hred1.1, hred1.2.1, hred1.2.2]; decide
  · rw [pythagTripleOfNormOne_def, hred2.1, hred2.2.1, hred2.2.2]; decide

/-- The canonical prime generator `ζ_p ∈ G_1(ℚ)` attached to a prime `p ≡ 1 (mod 4)`. -/
@[nolint defsWithUnderscore] noncomputable def yekutieliPrimeGen
    (p : {p : ℕ // p.Prime ∧ p % 4 = 1}) :
    unitary (QuadraticAlgebra ℚ (-1 : ℚ) 0) :=
  unitaryOneEquiv (splitPrimeGen squarefree_one (Or.inl rfl) gaussian_classGroup_sq_eq_one
    ⟨p.1, isSplitOddPrime_one_iff.mpr p.2⟩)

@[simp]
theorem reducedDenom_yekutieliPrimeGen (p : {p : ℕ // p.Prime ∧ p % 4 = 1}) :
    reducedDenom (yekutieliPrimeGen p : QuadraticAlgebra ℚ (-1 : ℚ) 0) = p.1 :=
  reducedDenom_splitPrimeGen squarefree_one (Or.inl rfl) gaussian_classGroup_sq_eq_one
    ⟨p.1, isSplitOddPrime_one_iff.mpr p.2⟩

/-- Explicit multiplicative group isomorphism decomposing the rational unit circle `G_1(ℚ)` as the
direct product of the Gaussian units `(𝓞 ℚ(i))ˣ` and the free abelian group on primes
`p ≡ 1 (mod 4)`. -/
@[nolint defsWithUnderscore] noncomputable def groupDecompositionOne :
    unitary (QuadraticAlgebra ℚ (-1 : ℚ) 0) ≃*
      (𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0))ˣ ×
        Multiplicative ({p : ℕ // p.Prime ∧ p % 4 = 1} →₀ ℤ) :=
  let eUnits : (𝓞 (QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0))ˣ ≃*
      (𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0))ˣ :=
    Units.mapEquiv (RingOfIntegers.mapRingEquiv qaOneRingEquiv).toMulEquiv
  let eFree : Multiplicative ({p : ℕ // IsSplitOddPrime 1 p} →₀ ℤ) ≃*
      Multiplicative ({p : ℕ // p.Prime ∧ p % 4 = 1} →₀ ℤ) :=
    (Finsupp.domCongr (Equiv.subtypeEquivRight fun _ ↦ isSplitOddPrime_one_iff)).toMultiplicative
  unitaryOneEquiv.symm.trans
    ((unitaryMulEquiv squarefree_one (Or.inl rfl) gaussian_classGroup_sq_eq_one).trans
      (eUnits.prodCongr eFree))

/-- The rational unit circle `G_1(ℚ)` decomposes as `(𝓞 ℚ(i))ˣ × ℤ^{(p : Prime ∧ p ≡ 1 mod 4)}`. -/
theorem group_decomposition_one :
    Nonempty (unitary (QuadraticAlgebra ℚ (-1 : ℚ) 0) ≃*
      (𝓞 (QuadraticAlgebra ℚ (-1 : ℚ) 0))ˣ ×
        Multiplicative ({p : ℕ // p.Prime ∧ p % 4 = 1} →₀ ℤ)) :=
  ⟨groupDecompositionOne⟩

/-- A half-sign prime-generator product `ζ_{p₁}^{n₁} ∏_{p ≠ p₁} ζ_p^{± n_p}` in `G_1(ℚ)` for a
hypotenuse `c > 1` whose prime factors all satisfy `p ≡ 1 (mod 4)`. -/
@[nolint defsWithUnderscore] noncomputable def yekutieliProdElem
    {c : ℕ} (hc : 1 < c) (hall : ∀ p ∈ c.primeFactors, p % 4 = 1)
    (ε : {p : ℕ // p ∈ c.primeFactors.erase
      (c.primeFactors.min' (Nat.nonempty_primeFactors.mpr hc))} → Bool) :
    unitary (QuadraticAlgebra ℚ (-1 : ℚ) 0) :=
  unitaryOneEquiv (halfSignElem squarefree_one (Or.inl rfl) gaussian_classGroup_sq_eq_one hc
    (fun p hp ↦ isSplitOddPrime_one_iff.mpr ⟨Nat.prime_of_mem_primeFactors hp, hall p hp⟩) ε)

/-- Definitional expansion of `yekutieliProdElem` in terms of `yekutieliPrimeGen`. -/
theorem yekutieliProdElem_eq {c : ℕ} (hc : 1 < c)
    (hall : ∀ p ∈ c.primeFactors, p % 4 = 1)
    (ε : {p : ℕ // p ∈ c.primeFactors.erase
      (c.primeFactors.min' (Nat.nonempty_primeFactors.mpr hc))} → Bool) :
    let p₁ := c.primeFactors.min' (Nat.nonempty_primeFactors.mpr hc)
    have hp₁ : p₁ ∈ c.primeFactors := Finset.min'_mem _ _
    yekutieliProdElem hc hall ε =
      yekutieliPrimeGen ⟨p₁, Nat.prime_of_mem_primeFactors hp₁, hall p₁ hp₁⟩ ^
          (c.factorization p₁ : ℤ) *
        ∏ q ∈ (c.primeFactors.erase p₁).attach,
          yekutieliPrimeGen ⟨q.1, Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase q.2),
              hall q.1 (Finset.mem_of_mem_erase q.2)⟩ ^
            ((if ε q then (1 : ℤ) else -1) * (c.factorization q.1 : ℤ)) := by
  intro p₁ hp₁
  simp only [yekutieliProdElem, halfSignElem, yekutieliPrimeGen, map_mul, map_zpow, map_prod]
  rfl

/-- The finite set `{ζ_{p₁}^{n₁} ∏_{p ≠ p₁} ζ_p^{± n_p}} ⊆ G_1(ℚ)` of canonical representatives
for hypotenuse `c > 1` with all prime factors `≡ 1 (mod 4)`. -/
@[nolint defsWithUnderscore] noncomputable def yekutieliGenSet {c : ℕ} (hc : 1 < c)
    (hall : ∀ p ∈ c.primeFactors, p % 4 = 1) :
    Finset (unitary (QuadraticAlgebra ℚ (-1 : ℚ) 0)) := by
  classical
  exact Finset.univ.image (yekutieliProdElem hc hall)

private theorem card_yekutieliGenSet {c : ℕ} (hc : 1 < c)
    (hall : ∀ p ∈ c.primeFactors, p % 4 = 1) :
    (yekutieliGenSet hc hall).card = 2 ^ (c.primeFactors.card - 1) := by
  classical
  have hinj : Function.Injective (yekutieliProdElem hc hall) := fun ε₁ ε₂ h ↦
    halfSignElem_injective squarefree_one (Or.inl rfl) gaussian_classGroup_sq_eq_one hc
      (fun p hp ↦ isSplitOddPrime_one_iff.mpr ⟨Nat.prime_of_mem_primeFactors hp, hall p hp⟩)
      (unitaryOneEquiv.injective h)
  dsimp only [yekutieliGenSet]
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe, Finset.card_erase_of_mem (Finset.min'_mem _ _)]

private theorem splitValHom_unitaryOneEquiv_symm_dihedral (g : DihedralGroup 4)
    (z : unitary (QuadraticAlgebra ℚ (-1 : ℚ) 0)) :
    splitValHom squarefree_one (Or.inl rfl) gaussian_classGroup_sq_eq_one
        (unitaryOneEquiv.symm (g • z)) =
      splitValHom squarefree_one (Or.inl rfl) gaussian_classGroup_sq_eq_one
        (unitaryOneEquiv.symm z) ∨
      splitValHom squarefree_one (Or.inl rfl) gaussian_classGroup_sq_eq_one
        (unitaryOneEquiv.symm (g • z)) =
      (splitValHom squarefree_one (Or.inl rfl) gaussian_classGroup_sq_eq_one
        (unitaryOneEquiv.symm z))⁻¹ := by
  have hu_i : IsUnit (sqrtNegNat 1) := IsUnit.of_mul_eq_one (-sqrtNegNat 1)
    (RingOfIntegers.coe_injective (by
      rw [map_mul, map_neg, map_one, ← RingOfIntegers.coe_eq_algebraMap, coe_sqrtNegNat]
      ext <;> simp))
  have hi_eq : unitaryOneEquiv.symm omegaUnitary = unitToUnitary 1 hu_i.unit := by
    apply Subtype.ext
    rw [coe_unitToUnitary, IsUnit.unit_spec, coe_sqrtNegNat]
    ext <;> simp [unitaryOneEquiv, qaOneRingEquiv]
  rcases g with i | i
  · left
    rw [dihedral_r_smul, map_mul, map_pow, hi_eq, ← map_pow, map_mul, splitValHom_unitToUnitary,
      one_mul]
  · right
    rw [dihedral_sr_smul, Unitary.star_eq_inv, map_mul, map_pow, map_inv, hi_eq, ← map_pow,
      map_mul, splitValHom_unitToUnitary, one_mul, map_inv]

/-- Explicit equivalence between `yekutieliGenSet hc hall` and `normalizedPythagTriples c` induced
by `pythagTripleOfNormOne`. -/
@[nolint defsWithUnderscore] noncomputable def yekutieliEquiv {c : ℕ} (hc : 1 < c)
    (hall : ∀ p ∈ c.primeFactors, p % 4 = 1) :
    {z // z ∈ yekutieliGenSet hc hall} ≃ {ab // ab ∈ normalizedPythagTriples c} := by
  classical
  let f : {z // z ∈ yekutieliGenSet hc hall} → {ab // ab ∈ normalizedPythagTriples c} := fun z ↦
    ⟨((pythagTripleOfNormOne z.1).1, (pythagTripleOfNormOne z.1).2.1), by
      obtain ⟨ε, -, hε⟩ := Finset.mem_image.mp z.2
      have hden : reducedDenom (z.1 : QuadraticAlgebra ℚ (-1 : ℚ) 0) = c := by
        rw [← hε]
        exact reducedDenom_halfSignElem squarefree_one (Or.inl rfl) gaussian_classGroup_sq_eq_one
          hc (fun p hp ↦ isSplitOddPrime_one_iff.mpr ⟨Nat.prime_of_mem_primeFactors hp, hall p hp⟩)
          ε
      have hpyth := isNormalizedPythagTriple_pythagTripleOfNormOne (hden.symm ▸ hc)
      rw [mem_normalizedPythagTriples]
      simpa [pythagTripleOfNormOne_def, hden] using hpyth⟩
  have hinj : Function.Injective f := by
    intro z₁ z₂ hfz
    obtain ⟨ε₁, -, hz₁⟩ := Finset.mem_image.mp z₁.2
    obtain ⟨ε₂, -, hz₂⟩ := Finset.mem_image.mp z₂.2
    have hden₁ : reducedDenom (z₁.1 : QuadraticAlgebra ℚ (-1 : ℚ) 0) = c := by
      rw [← hz₁]
      exact reducedDenom_halfSignElem squarefree_one (Or.inl rfl) gaussian_classGroup_sq_eq_one hc
        (fun p hp ↦ isSplitOddPrime_one_iff.mpr ⟨Nat.prime_of_mem_primeFactors hp, hall p hp⟩) ε₁
    have hden₂ : reducedDenom (z₂.1 : QuadraticAlgebra ℚ (-1 : ℚ) 0) = c := by
      rw [← hz₂]
      exact reducedDenom_halfSignElem squarefree_one (Or.inl rfl) gaussian_classGroup_sq_eq_one hc
        (fun p hp ↦ isSplitOddPrime_one_iff.mpr ⟨Nat.prime_of_mem_primeFactors hp, hall p hp⟩) ε₂
    have hpt : pythagTripleOfNormOne z₁.1 = pythagTripleOfNormOne z₂.1 := by
      have hpair := Prod.mk.inj (congrArg Subtype.val hfz)
      have hc₁ : (pythagTripleOfNormOne z₁.1).2.2 = c := hden₁
      have hc₂ : (pythagTripleOfNormOne z₂.1).2.2 = c := hden₂
      exact Prod.ext hpair.1 (Prod.ext hpair.2 (hc₁.trans hc₂.symm))
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp (pythagTripleOfNormOne_eq_iff_orbitRel.mp hpt))
    have hv := splitValHom_unitaryOneEquiv_symm_dihedral g z₂.1
    rw [hg, ← hz₁, ← hz₂] at hv
    dsimp only [yekutieliProdElem] at hv
    rw [unitaryOneEquiv.symm_apply_apply, unitaryOneEquiv.symm_apply_apply] at hv
    have hε_eq := halfSignElem_eq_of_splitValHom_eq_or_inv squarefree_one (Or.inl rfl)
      gaussian_classGroup_sq_eq_one hc
      (fun p hp ↦ isSplitOddPrime_one_iff.mpr ⟨Nat.prime_of_mem_primeFactors hp, hall p hp⟩) hv
    exact Subtype.ext (hz₁.symm.trans (hε_eq ▸ hz₂))
  have hcard : Fintype.card {z // z ∈ yekutieliGenSet hc hall} =
      Fintype.card {ab // ab ∈ normalizedPythagTriples c} := by
    rw [Fintype.card_coe, Fintype.card_coe, card_yekutieliGenSet hc hall,
      card_normalizedPythagTriples hc, ite_eq_left_iff.mpr fun h ↦ absurd hall h]
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)

/-- For `c > 1` with every prime factor `p ≡ 1 (mod 4)`, `pythagTripleOfNormOne` restricts on
`yekutieliGenSet hc hall` to a bijection onto the set of normalized Pythagorean triples of
hypotenuse `c`. -/
theorem yekutieli_bijection {c : ℕ} (hc : 1 < c)
    (hall : ∀ p ∈ c.primeFactors, p % 4 = 1) :
    ∃ hmem : ∀ z ∈ yekutieliGenSet hc hall,
        IsNormalizedPythagTriple (pythagTripleOfNormOne z).1 (pythagTripleOfNormOne z).2.1
          (pythagTripleOfNormOne z).2.2 ∧ (pythagTripleOfNormOne z).2.2 = c,
      Function.Bijective
        (fun z : {z // z ∈ yekutieliGenSet hc hall} ↦
          (⟨pythagTripleOfNormOne z.1, hmem z.1 z.2⟩ :
            {t : ℕ × ℕ × ℕ // IsNormalizedPythagTriple t.1 t.2.1 t.2.2 ∧ t.2.2 = c})) := by
  have hmem : ∀ z ∈ yekutieliGenSet hc hall,
      IsNormalizedPythagTriple (pythagTripleOfNormOne z).1 (pythagTripleOfNormOne z).2.1
        (pythagTripleOfNormOne z).2.2 ∧ (pythagTripleOfNormOne z).2.2 = c := fun z hz ↦ by
    classical
    obtain ⟨ε, -, rfl⟩ := Finset.mem_image.mp hz
    have hden : reducedDenom (yekutieliProdElem hc hall ε :
        QuadraticAlgebra ℚ (-1 : ℚ) 0) = c :=
      reducedDenom_halfSignElem squarefree_one (Or.inl rfl) gaussian_classGroup_sq_eq_one hc
        (fun p hp ↦ isSplitOddPrime_one_iff.mpr ⟨Nat.prime_of_mem_primeFactors hp, hall p hp⟩) ε
    exact ⟨isNormalizedPythagTriple_pythagTripleOfNormOne (hden.symm ▸ hc), hden⟩
  refine ⟨hmem, ?_⟩
  let eTriple : {ab // ab ∈ normalizedPythagTriples c} ≃
      {t : ℕ × ℕ × ℕ // IsNormalizedPythagTriple t.1 t.2.1 t.2.2 ∧ t.2.2 = c} :=
    { toFun := fun ab ↦ ⟨(ab.1.1, ab.1.2, c), mem_normalizedPythagTriples.mp ab.2, rfl⟩
      invFun := fun ⟨⟨a, b, _⟩, hsol, hc'⟩ ↦ ⟨(a, b), by
        subst hc'; exact mem_normalizedPythagTriples.mpr hsol⟩
      left_inv := fun ab ↦ by ext <;> rfl
      right_inv := fun ⟨⟨a, b, _⟩, _, hc'⟩ ↦ Subtype.ext (Prod.ext rfl (Prod.ext rfl hc'.symm)) }
  have hcomp : (fun z : {z // z ∈ yekutieliGenSet hc hall} ↦
      (⟨pythagTripleOfNormOne z.1, hmem z.1 z.2⟩ :
        {t : ℕ × ℕ × ℕ // IsNormalizedPythagTriple t.1 t.2.1 t.2.2 ∧ t.2.2 = c})) =
      eTriple ∘ yekutieliEquiv hc hall := by
    funext z
    apply Subtype.ext
    have hc_eq := (hmem z.1 z.2).2
    exact Prod.ext rfl (Prod.ext rfl hc_eq)
  rw [hcomp]
  exact eTriple.bijective.comp (yekutieliEquiv hc hall).bijective

/-- For `c > 1`, if every prime factor of `c` satisfies `p ≡ 1 (mod 4)`, then there are exactly
`2 ^ (ω(c) - 1)` normalized Pythagorean triples of hypotenuse `c`. -/
theorem yekutieli_theorem_part1 {c : ℕ} (hc : 1 < c)
    (hall : ∀ p ∈ c.primeFactors, p % 4 = 1) :
    (normalizedPythagTriples c).card = 2 ^ (c.primeFactors.card - 1) := by
  rw [card_normalizedPythagTriples hc, ite_eq_left_iff.mpr fun h ↦ absurd hall h]

/-- For `c > 1`, if some prime factor of `c` satisfies `p ≢ 1 (mod 4)`, then there is no
normalized Pythagorean triple of hypotenuse `c`. -/
theorem yekutieli_theorem_part2 {c : ℕ} (hc : 1 < c)
    (hex : ∃ p ∈ c.primeFactors, p % 4 ≠ 1) :
    normalizedPythagTriples c = ∅ := by
  rw [← Finset.card_eq_zero, card_normalizedPythagTriples hc, ite_eq_right_iff]
  intro hall
  obtain ⟨p, hp, hne⟩ := hex
  exact absurd (hall p hp) hne

/-- If `p` is an odd prime and positive integers `x₀, y₀` satisfy `x₀ ^ 2 + y₀ ^ 2 = p`, then in
`ℚ(i)` the quotient `(x₀ + y₀ i) / (x₀ - y₀ i)` equals `((x₀² - y₀²) + 2 x₀ y₀ i) / p`, lies in
`G_1(ℚ)`, and has reduced denominator `p`. -/
theorem rat_circle_from_prime_sum_sq {p x₀ y₀ : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hx : 0 < x₀) (hy : 0 < y₀) (hsum : x₀ ^ 2 + y₀ ^ 2 = p) :
    let z : QuadraticAlgebra ℚ (-1 : ℚ) 0 :=
      ⟨(x₀ : ℚ), (y₀ : ℚ)⟩ / ⟨(x₀ : ℚ), -(y₀ : ℚ)⟩
    z = ⟨((x₀ : ℚ) ^ 2 - (y₀ : ℚ) ^ 2) / (p : ℚ), (2 * (x₀ : ℚ) * (y₀ : ℚ)) / (p : ℚ)⟩ ∧
      z ∈ unitary (QuadraticAlgebra ℚ (-1 : ℚ) 0) ∧
      reducedDenom z = p := by
  intro z
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hsumQ : (x₀ : ℚ) ^ 2 + (y₀ : ℚ) ^ 2 = (p : ℚ) := by exact_mod_cast hsum
  have hden_ne : (⟨(x₀ : ℚ), -(y₀ : ℚ)⟩ : QuadraticAlgebra ℚ (-1 : ℚ) 0) ≠ 0 := fun h0 ↦
    (Nat.cast_ne_zero.mpr hx.ne') (congrArg QuadraticAlgebra.re h0)
  have hz_eq : z =
      ⟨((x₀ : ℚ) ^ 2 - (y₀ : ℚ) ^ 2) / (p : ℚ), (2 * (x₀ : ℚ) * (y₀ : ℚ)) / (p : ℚ)⟩ := by
    apply mul_right_cancel₀ hden_ne
    dsimp only [z]; rw [div_mul_cancel₀ _ hden_ne]
    ext <;> simp only [re_mul, im_mul] <;> (field_simp; rw [← hsumQ]; ring)
  have hz_mem : z ∈ unitary (QuadraticAlgebra ℚ (-1 : ℚ) 0) := by
    rw [← norm_eq_one_iff_mem_unitary, norm_def, hz_eq]; field_simp; rw [← hsumQ]; ring
  have hgcd : Nat.gcd (((x₀ : ℤ) ^ 2 - (y₀ : ℤ) ^ 2).natAbs)
      (Nat.gcd ((2 * (x₀ : ℤ) * (y₀ : ℤ)).natAbs) p) = 1 := by
    set g := Nat.gcd (((x₀ : ℤ) ^ 2 - (y₀ : ℤ) ^ 2).natAbs)
      (Nat.gcd ((2 * (x₀ : ℤ) * (y₀ : ℤ)).natAbs) p)
    rcases (Nat.dvd_prime hp).mp
        (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)) with hg1 | hgp_eq
    · exact hg1
    · exfalso
      have hpB : p ∣ 2 * x₀ * y₀ := by
        have hd : g ∣ (2 * (x₀ : ℤ) * (y₀ : ℤ)).natAbs :=
          dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
        dsimp only [g] at hd; rw [hgp_eq] at hd; simpa [Int.natAbs_mul] using hd
      have hp_not_2 : ¬ p ∣ 2 := fun hd2 ↦
        hp2 (((Nat.dvd_prime Nat.prime_two).mp hd2).resolve_left hp.ne_one)
      have hp_two : 2 ≤ p := hp.two_le
      rcases hp.dvd_mul.mp hpB with hp2x | hpy
      · have hle := Nat.le_of_dvd hx ((hp.dvd_mul.mp hp2x).resolve_left hp_not_2)
        nlinarith [Nat.mul_le_mul hle hle]
      · have hle := Nat.le_of_dvd hy hpy
        nlinarith [Nat.mul_le_mul hle hle]
  have hred := reduced_unique (x := (x₀ : ℤ) ^ 2 - (y₀ : ℤ) ^ 2)
    (y := 2 * (x₀ : ℤ) * (y₀ : ℤ)) (c := p) hp.pos hgcd (by push_cast; exact hz_eq)
  exact ⟨hz_eq, hz_mem, hred.1⟩

/-- Sharpness counterexample for the `x₀² + y₀² = p²` vs `x₀² + y₀² = p` formula at `p = 5`:
`(3, 4)` satisfies `3² + 4² = 5²`, yet `(3 + 4i) / (3 - 4i) = (-7 + 24i) / 25` has reduced
denominator `25 ≠ 5`, and indeed every positive integer solution `(x₀, y₀)` to `x₀² + y₀² = 5²`
produces reduced denominator `25`. -/
theorem yekutieli_zeta_footnote_counterexample :
    Nat.Prime 5 ∧ 5 % 4 = 1 ∧ (3 : ℕ) ^ 2 + 4 ^ 2 = 5 ^ 2 ∧
      ((⟨3, 4⟩ / ⟨3, -4⟩ : QuadraticAlgebra ℚ (-1 : ℚ) 0) = ⟨-7 / 25, 24 / 25⟩) ∧
      reducedDenom (⟨3, 4⟩ / ⟨3, -4⟩ : QuadraticAlgebra ℚ (-1 : ℚ) 0) = 25 ∧
      ∀ x₀ y₀ : ℕ, 0 < x₀ → 0 < y₀ → x₀ ^ 2 + y₀ ^ 2 = 5 ^ 2 →
        reducedDenom (⟨(x₀ : ℚ), (y₀ : ℚ)⟩ / ⟨(x₀ : ℚ), -(y₀ : ℚ)⟩ :
          QuadraticAlgebra ℚ (-1 : ℚ) 0) = 25 := by
  have hdiv : ∀ (a b : ℚ) (x y : ℚ), a ≠ 0 →
      (⟨a, -b⟩ : QuadraticAlgebra ℚ (-1 : ℚ) 0) * ⟨x, y⟩ = ⟨a, b⟩ →
      (⟨a, b⟩ / ⟨a, -b⟩ : QuadraticAlgebra ℚ (-1 : ℚ) 0) = ⟨x, y⟩ := fun a b x y ha hmul ↦ by
    have hne : (⟨a, -b⟩ : QuadraticAlgebra ℚ (-1 : ℚ) 0) ≠ 0 :=
      fun h ↦ ha (congrArg QuadraticAlgebra.re h)
    exact mul_left_cancel₀ hne (by rw [mul_div_cancel₀ _ hne, hmul])
  have h34 : (⟨3, 4⟩ / ⟨3, -4⟩ : QuadraticAlgebra ℚ (-1 : ℚ) 0) = ⟨-7 / 25, 24 / 25⟩ :=
    hdiv 3 4 (-7 / 25) (24 / 25) (by norm_num) (by ext <;> simp <;> norm_num)
  have h43 : (⟨4, 3⟩ / ⟨4, -3⟩ : QuadraticAlgebra ℚ (-1 : ℚ) 0) = ⟨7 / 25, 24 / 25⟩ :=
    hdiv 4 3 (7 / 25) (24 / 25) (by norm_num) (by ext <;> simp <;> norm_num)
  have hred34 : reducedDenom (⟨3, 4⟩ / ⟨3, -4⟩ : QuadraticAlgebra ℚ (-1 : ℚ) 0) = 25 :=
    (reduced_unique (x := -7) (y := 24) (c := 25) (by decide) (by decide) h34).1
  have hred43 : reducedDenom (⟨4, 3⟩ / ⟨4, -3⟩ : QuadraticAlgebra ℚ (-1 : ℚ) 0) = 25 :=
    (reduced_unique (x := 7) (y := 24) (c := 25) (by decide) (by decide) h43).1
  refine ⟨by decide, rfl, by decide, h34, hred34, fun x₀ y₀ hx hy hsq ↦ ?_⟩
  have hx5 : x₀ ≤ 5 := by nlinarith
  have hy5 : y₀ ≤ 5 := by nlinarith
  have hcases : (x₀ = 3 ∧ y₀ = 4) ∨ (x₀ = 4 ∧ y₀ = 3) := by
    interval_cases x₀ <;> interval_cases y₀ <;> omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa using hred34
  · simpa using hred43

/-- For every prime `p ≡ 1 (mod 4)`, there exist positive integers `x₀, y₀` with
`x₀ ^ 2 + y₀ ^ 2 = p` such that `(x₀ + y₀ i) / (x₀ - y₀ i) ∈ G_1(ℚ)` has reduced denominator
`p` and equals `u * (yekutieliPrimeGen ⟨p, hp, hp4⟩) ^ s` for a Gaussian unit
`u ∈ {±1, ±i}` and sign `s ∈ {1, -1}`. -/
theorem exists_sum_sq_prime_eq_unit_mul_yekutieliPrimeGen {p : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 1) :
    ∃ x₀ y₀ : ℕ, 0 < x₀ ∧ 0 < y₀ ∧ x₀ ^ 2 + y₀ ^ 2 = p ∧
      let z : QuadraticAlgebra ℚ (-1 : ℚ) 0 :=
        ⟨(x₀ : ℚ), (y₀ : ℚ)⟩ / ⟨(x₀ : ℚ), -(y₀ : ℚ)⟩
      ∃ hz : z ∈ unitary (QuadraticAlgebra ℚ (-1 : ℚ) 0),
        reducedDenom z = p ∧
        ∃ (u : unitary (QuadraticAlgebra ℚ (-1 : ℚ) 0)) (s : ℤ),
          (u = 1 ∨ u = -1 ∨ u = omegaUnitary ∨ u = -omegaUnitary) ∧ (s = 1 ∨ s = -1) ∧
          (⟨z, hz⟩ : unitary (QuadraticAlgebra ℚ (-1 : ℚ) 0)) =
            u * (yekutieliPrimeGen ⟨p, hp, hp4⟩) ^ s := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x₀, y₀, hsum⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hx0 : 0 < x₀ := Nat.pos_of_ne_zero fun hx ↦ by
    subst hx; exact hp.not_isSquare ⟨y₀, by simpa [sq] using hsum.symm⟩
  have hy0 : 0 < y₀ := Nat.pos_of_ne_zero fun hy ↦ by
    subst hy; exact hp.not_isSquare ⟨x₀, by simpa [sq] using hsum.symm⟩
  obtain ⟨-, hz, hden⟩ := rat_circle_from_prime_sum_sq hp (by omega) hx0 hy0 hsum
  refine ⟨x₀, y₀, hx0, hy0, hsum, hz, hden, ?_⟩
  set w : unitary (QuadraticAlgebra ℚ (-1 : ℚ) 0) := ⟨_, hz⟩
  set w₀ : unitary (QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0) := unitaryOneEquiv.symm w
  have hden₀ : reducedDenom (w₀ : QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0) = p := by
    rw [← hden, reducedDenom_def, reducedDenom_def]; rfl
  obtain ⟨-, u₀, ε, hu₀, hε, hfac⟩ :=
    eq_unit_mul_prod_splitPrimeGen_of_one gaussian_classGroup_sq_eq_one w₀
  have hattach : (reducedDenom (w₀ : QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0)).primeFactors.attach =
      {⟨p, Nat.mem_primeFactors.mpr ⟨hp, hden₀ ▸ dvd_rfl, hden₀ ▸ hp.ne_zero⟩⟩} := by
    ext q; simp only [Finset.mem_attach, Finset.mem_singleton, true_iff, Subtype.ext_iff]
    simpa [hden₀, hp.primeFactors] using q.2
  rw [hattach, Finset.prod_singleton] at hfac
  dsimp only at hfac
  have hexp : ε p * ((reducedDenom (w₀ : QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0)).factorization p :
      ℤ) = ε p := by
    rw [hden₀, hp.factorization_self]; simp
  rw [hexp] at hfac
  have hw_eq : w = unitaryOneEquiv u₀ * yekutieliPrimeGen ⟨p, hp, hp4⟩ ^ ε p := by
    have h1 := congrArg unitaryOneEquiv hfac
    rwa [unitaryOneEquiv.apply_symm_apply, map_mul, map_zpow] at h1
  refine ⟨unitaryOneEquiv u₀, ε p, ?_, hε p, hw_eq⟩
  rcases hu₀ with rfl | rfl | hω | hmω
  · exact Or.inl (map_one _)
  · exact Or.inr (Or.inl (Subtype.ext (by
      ext <;> simp [unitaryOneEquiv, qaOneRingEquiv, Unitary.coe_neg])))
  · exact Or.inr (Or.inr (Or.inl (Subtype.ext (by
      ext <;> simp [unitaryOneEquiv, qaOneRingEquiv, hω, coe_omegaUnitary]))))
  · exact Or.inr (Or.inr (Or.inr (Subtype.ext (by
      ext <;> simp [unitaryOneEquiv, qaOneRingEquiv, hmω, coe_omegaUnitary, Unitary.coe_neg]))))

end Yekutieli

/-! ### Section 1.3: General Pell ellipse `G_D(ℚ)` (`D > 1`) and sharpness witnesses -/

section JMMM

/-- The canonical prime generator `ζ_p ∈ G_D(ℚ)` at a split odd prime `p` when `D` is squarefree,
`D ≡ 1, 2 (mod 4)`, and `Pic(O_{-4D})` has exponent dividing `2`. -/
@[nolint defsWithUnderscore] noncomputable def pellPrimeGen
    {D : ℕ} [NeZero D] (hsf : Squarefree D) (hmod : D % 4 = 1 ∨ D % 4 = 2)
    (hPic : ∀ c : Pic (QuadraticOrder.numberFieldOrder (-(4 * D : ℕ) : ℤ)
      (by omega)), c ^ 2 = 1)
    (p : {p : ℕ // IsSplitOddPrime D p}) :
    unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0) :=
  splitPrimeGen hsf hmod (classGroup_sq_eq_one_of_pic_four_mul_sq_eq_one hsf hmod hPic) p

@[simp]
theorem reducedDenom_pellPrimeGen {D : ℕ} [NeZero D] (hsf : Squarefree D)
    (hmod : D % 4 = 1 ∨ D % 4 = 2)
    (hPic : ∀ c : Pic (QuadraticOrder.numberFieldOrder (-(4 * D : ℕ) : ℤ)
      (by omega)), c ^ 2 = 1)
    (p : {p : ℕ // IsSplitOddPrime D p}) :
    reducedDenom (pellPrimeGen hsf hmod hPic p : QuadraticAlgebra ℚ (-(D : ℚ)) 0) = p.1 :=
  reducedDenom_splitPrimeGen hsf hmod
    (classGroup_sq_eq_one_of_pic_four_mul_sq_eq_one hsf hmod hPic) p

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Explicit multiplicative isomorphism `G_D(ℚ) ≃* Multiplicative (ZMod 2) × ℤ^{(𝒫_D)}` for
squarefree `D > 1` with `D ≡ 1, 2 (mod 4)` and elementary-`2` Picard group `Pic(O_{-4D})`. -/
@[nolint defsWithUnderscore] noncomputable def groupStructureJmmm
    {D : ℕ} [NeZero D] (hD : 1 < D) (hsf : Squarefree D) (hmod : D % 4 = 1 ∨ D % 4 = 2)
    (hPic : ∀ c : Pic (QuadraticOrder.numberFieldOrder (-(4 * D : ℕ) : ℤ)
      (by omega)), c ^ 2 = 1) :
    unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0) ≃*
      Multiplicative (ZMod 2) × Multiplicative ({p : ℕ // IsSplitOddPrime D p} →₀ ℤ) := by
  have hCl := classGroup_sq_eq_one_of_pic_four_mul_sq_eq_one hsf hmod hPic
  let φ : Multiplicative (ZMod 2) →* (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))ˣ :=
    { toFun := fun g ↦ if Multiplicative.toAdd g = 0 then 1 else -1
      map_one' := rfl
      map_mul' := fun g₁ g₂ ↦ by
        change (if Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂ = 0 then _ else _) = _
        rcases zmod2_eq_zero_or_one (Multiplicative.toAdd g₁) with h₁ | h₁ <;>
          rcases zmod2_eq_zero_or_one (Multiplicative.toAdd g₂) with h₂ | h₂ <;>
          simp [h₁, h₂, show (1 : ZMod 2) + 1 = 0 by decide] }
  have hne : (-1 : (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))ˣ) ≠ 1 := fun h1 ↦ by
    have hc := congrArg (fun u : (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))ˣ ↦
      ((u : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) : QuadraticAlgebra ℚ (-(D : ℚ)) 0).re) h1
    simp only [Units.val_neg, Units.val_one, map_neg, map_one, re_neg, re_one] at hc
    norm_num at hc
  have hbij : Function.Bijective φ := by
    refine ⟨fun g₁ g₂ hg ↦ Multiplicative.toAdd.injective ?_, fun u ↦ ?_⟩
    · change (if Multiplicative.toAdd g₁ = 0 then (1 : (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))ˣ)
          else -1) = (if Multiplicative.toAdd g₂ = 0 then 1 else -1) at hg
      rcases zmod2_eq_zero_or_one (Multiplicative.toAdd g₁) with h₁ | h₁ <;>
        rcases zmod2_eq_zero_or_one (Multiplicative.toAdd g₂) with h₂ | h₂
      · exact h₁.trans h₂.symm
      · rw [h₁, h₂] at hg; simp only [↓reduceIte, one_ne_zero] at hg; exact absurd hg.symm hne
      · rw [h₁, h₂] at hg; simp only [one_ne_zero, ↓reduceIte] at hg; exact absurd hg hne
      · exact h₁.trans h₂.symm
    · rcases units_eq_one_or_neg_one_of_one_lt D hD hsf hmod u with rfl | rfl
      · exact ⟨1, rfl⟩
      · exact ⟨Multiplicative.ofAdd 1, by simp [φ]⟩
  exact (unitaryMulEquiv hsf hmod hCl).trans
    ((MulEquiv.ofBijective φ hbij).symm.prodCongr (MulEquiv.refl _))

/-- For squarefree `D > 1` with `D ≡ 1, 2 (mod 4)` and elementary-`2` `Pic(O_{-4D})`, `G_D(ℚ)` is
multiplicatively isomorphic to `{±1} × ℤ^{(𝒫_D)}`. -/
theorem theorem_group_structure_jmmm {D : ℕ} [NeZero D] (hD : 1 < D) (hsf : Squarefree D)
    (hmod : D % 4 = 1 ∨ D % 4 = 2)
    (hPic : ∀ c : Pic (QuadraticOrder.numberFieldOrder (-(4 * D : ℕ) : ℤ)
      (by omega)), c ^ 2 = 1) :
    Nonempty (unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0) ≃*
      Multiplicative (ZMod 2) × Multiplicative ({p : ℕ // IsSplitOddPrime D p} →₀ ℤ)) :=
  ⟨groupStructureJmmm hD hsf hmod hPic⟩

/-- Under `1 < D`, `Squarefree D`, `D ≡ 1, 2 (mod 4)`, and elementary-`2` `Pic(O_{-4D})`, every
odd prime `p` with `jacobiSym (-D) p = 1` admits a unique normalized solution `(a, b, p)` to
`x² + D y² = z²`. -/
theorem lemma_3_5_jmmm {D p : ℕ} [NeZero D] (hD : 1 < D) (hsf : Squarefree D)
    (hmod : D % 4 = 1 ∨ D % 4 = 2)
    (hPic : ∀ c : Pic (QuadraticOrder.numberFieldOrder (-(4 * D : ℕ) : ℤ)
      (by omega)), c ^ 2 = 1)
    (hp : p.Prime) (hp2 : p ≠ 2) (hjac : jacobiSym (-(D : ℤ)) p = 1) :
    ∃! ab : ℕ × ℕ, IsNormalizedPellSolution D ab.1 ab.2 p :=
  existsUnique_normalizedPellSolution_prime hD hsf hmod
    (classGroup_sq_eq_one_of_pic_four_mul_sq_eq_one hsf hmod hPic) ⟨hp, hp2, hjac⟩

/-- For an odd prime `p`, a normalized Pell solution `(a, b, p)` exists if and only if
`legendreSym p (-D) = 1`, establishing necessity as well as sufficiency of the Legendre-symbol
condition. -/
theorem exists_normalizedPellSolution_prime_iff_legendreSym {D p : ℕ} [NeZero D] [Fact p.Prime]
    (hD : 1 < D) (hsf : Squarefree D) (hmod : D % 4 = 1 ∨ D % 4 = 2)
    (hPic : ∀ c : Pic (QuadraticOrder.numberFieldOrder (-(4 * D : ℕ) : ℤ)
      (by omega)), c ^ 2 = 1) (hp2 : p ≠ 2) :
    (∃ ab : ℕ × ℕ, IsNormalizedPellSolution D ab.1 ab.2 p) ↔ legendreSym p (-(D : ℤ)) = 1 := by
  have hp : p.Prime := Fact.out
  constructor
  · rintro ⟨⟨a, b⟩, hsol⟩
    by_contra hne
    have hnot : ¬ IsSplitOddPrime D p := fun hs ↦ hne hs.legendreSym_eq_one
    exact not_isNormalizedPellSolution_of_not_isSplitOddPrime hsf hmod hp hnot a b hsol
  · intro hleg
    exact (lemma_3_5_jmmm hD hsf hmod hPic hp hp2
      (by rwa [← jacobiSym.legendreSym.to_jacobiSym])).exists

/-- Counterexample showing that an odd prime `p` need not admit a normalized Pell solution of
denominator `p` without the split condition `(-D / p) = 1`: at `D = 105` (which satisfies all
standing hypotheses), neither `p = 3` nor the unramified odd prime `p = 17` admits a normalized
solution `(a, b, p)`. -/
theorem lemma_3_5_missing_legendre_counterexample :
    1 < 105 ∧ Squarefree 105 ∧ (105 % 4 = 1 ∨ 105 % 4 = 2) ∧
      (∀ c : Pic (QuadraticOrder.numberFieldOrder (-(4 * 105 : ℕ) : ℤ)
        (by omega)), c ^ 2 = 1) ∧
      Nat.Prime 3 ∧ 3 ≠ 2 ∧ (¬ ∃ ab : ℕ × ℕ, IsNormalizedPellSolution 105 ab.1 ab.2 3) ∧
      Nat.Prime 17 ∧ 17 ≠ 2 ∧ Nat.Coprime 17 105 ∧
      (¬ ∃ ab : ℕ × ℕ, IsNormalizedPellSolution 105 ab.1 ab.2 17) := by
  obtain ⟨hD, hsf, hmod, hPic⟩ := pell105_standing_assumptions
  have hp17 : Nat.Prime 17 := by decide
  refine ⟨hD, hsf, hmod, hPic, Nat.prime_three, by decide, ?_, hp17, by decide, by decide, ?_⟩
  · rintro ⟨⟨a, b⟩, hsol⟩
    have ha2 : 1 ≤ a ^ 2 := Nat.one_le_pow 2 a hsol.1
    have hb2 : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b hsol.2.1
    have heq := hsol.2.2.2.1
    nlinarith
  · rintro ⟨⟨a, b⟩, hsol⟩
    dsimp only at hsol
    have heq := hsol.2.2.2.1
    have hb_pos := hsol.2.1
    have hb1 : b = 1 := by nlinarith
    rw [hb1] at heq
    have ha14 : a ≤ 14 := by nlinarith
    interval_cases a <;> norm_num at heq

/-- **Prime-power factorization in `G_D(ℚ)`**: for squarefree `D > 1` with `D ≡ 1, 2 (mod 4)` and
elementary-`2` `Pic(O_{-4D})`, every `z ∈ G_D(ℚ)` with reduced denominator `c > 1` has only split
odd prime factors in `c` and factors as `± ∏_{p ∣ c} ζ_p^{± v_p(c)}`. -/
theorem theorem_3_6_jmmm {D : ℕ} [NeZero D] (hD : 1 < D) (hsf : Squarefree D)
    (hmod : D % 4 = 1 ∨ D % 4 = 2)
    (hPic : ∀ c : Pic (QuadraticOrder.numberFieldOrder (-(4 * D : ℕ) : ℤ)
      (by omega)), c ^ 2 = 1)
    (z : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0))
    (hc : 1 < reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :
    0 < (reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).primeFactors.card ∧
      ∃ hsplit : ∀ p ∈ (reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).primeFactors,
          IsSplitOddPrime D p,
        ∃ (s : Bool) (ε : ℕ → ℤ), (∀ p, ε p = 1 ∨ ε p = -1) ∧
          z = (if s then 1 else -1) *
            ∏ p ∈ (reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).primeFactors.attach,
              pellPrimeGen hsf hmod hPic ⟨p.1, hsplit p.1 p.2⟩ ^
                (ε p.1 * ((reducedDenom
                  (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).factorization p.1 : ℤ)) := by
  have hCl := classGroup_sq_eq_one_of_pic_four_mul_sq_eq_one hsf hmod hPic
  obtain ⟨hsplit, s, ε, hε, hz⟩ := eq_sign_mul_prod_splitPrimeGen_of_reduced hsf hmod hCl hD z
  exact ⟨Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hc), hsplit, s, ε, hε, hz⟩

/-- Coordinate form of prime-power factorization: if `z = (a + b √(-D)) / c ∈ G_D(ℚ)` with
`Nat.Coprime a.natAbs b.natAbs` and `1 < c`, then `reducedDenom z = c`, every prime factor of `c`
is a split odd prime, and `z = ± ∏_{p ∣ c} ζ_p^{± v_p(c)}`. -/
theorem theorem_3_6_jmmm_coords {D : ℕ} [NeZero D] (hD : 1 < D) (hsf : Squarefree D)
    (hmod : D % 4 = 1 ∨ D % 4 = 2)
    (hPic : ∀ x : Pic (QuadraticOrder.numberFieldOrder (-(4 * D : ℕ) : ℤ)
      (by omega)), x ^ 2 = 1)
    {a b : ℤ} {c : ℕ} (hcop : Nat.Coprime a.natAbs b.natAbs) (hc : 1 < c)
    (z : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0))
    (hz : (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0) = ⟨(a : ℚ) / c, (b : ℚ) / c⟩) :
    reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0) = c ∧
      ∃ hsplit : ∀ p ∈ c.primeFactors, IsSplitOddPrime D p,
        ∃ (s : Bool) (ε : ℕ → ℤ), (∀ p, ε p = 1 ∨ ε p = -1) ∧
          z = (if s then 1 else -1) *
            ∏ p ∈ c.primeFactors.attach,
              pellPrimeGen hsf hmod hPic ⟨p.1, hsplit p.1 p.2⟩ ^
                (ε p.1 * (c.factorization p.1 : ℤ)) := by
  have hc0 : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnorm := re_sq_add_mul_im_sq_eq_one z
  rw [hz] at hnorm
  have hsqQ : (a : ℚ) ^ 2 + (D : ℚ) * (b : ℚ) ^ 2 = (c : ℚ) ^ 2 := by
    field_simp at hnorm; linarith
  have hsqN : a.natAbs ^ 2 + D * b.natAbs ^ 2 = c ^ 2 := by
    have hZ : (a.natAbs : ℤ) ^ 2 + (D : ℤ) * (b.natAbs : ℤ) ^ 2 = (c : ℤ) ^ 2 := by
      rw [Int.natAbs_sq, Int.natAbs_sq]; exact_mod_cast hsqQ
    exact_mod_cast hZ
  have hgcd := (gcd_eq_one_iff_coprime_of_sq_add_mul_sq hsqN).mpr hcop
  have hden : reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0) = c :=
    (reduced_unique (by omega) hgcd hz).1
  obtain ⟨-, hsplit, s, ε, hε, hfac⟩ := theorem_3_6_jmmm hD hsf hmod hPic z (hden.symm ▸ hc)
  refine ⟨hden, ?_⟩
  subst hden
  exact ⟨hsplit, s, ε, hε, hfac⟩

/-- **Denominator recovery for prime-generator products**: for any finite set `S` of split odd
primes, exponents `α : ℕ → ℕ`, signs `ε : ℕ → ℤ` in `{±1}`, and sign `s : Bool`, the element
`z = (if s then 1 else -1) * ∏_{p ∈ S} ζ_p^{ε_p α_p}` has `reducedDenom z = ∏_{p ∈ S} p^{α_p}`,
and whenever some `p ∈ S` has `0 < α p`, `pellTripleOfNormOne z` is a normalized Pell solution with
third coordinate `∏_{p ∈ S} p^{α_p}`. -/
theorem theorem_3_9_jmmm {D : ℕ} [NeZero D] (hD : 1 < D) (hsf : Squarefree D)
    (hmod : D % 4 = 1 ∨ D % 4 = 2)
    (hPic : ∀ c : Pic (QuadraticOrder.numberFieldOrder (-(4 * D : ℕ) : ℤ)
      (by omega)), c ^ 2 = 1)
    (S : Finset ℕ) (hS : ∀ p ∈ S, IsSplitOddPrime D p)
    (α : ℕ → ℕ) (ε : ℕ → ℤ) (hε : ∀ p ∈ S, ε p = 1 ∨ ε p = -1) (s : Bool) :
    let z : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0) :=
      (if s then 1 else -1) *
        ∏ p ∈ S.attach, pellPrimeGen hsf hmod hPic ⟨p.1, hS p.1 p.2⟩ ^ (ε p.1 * (α p.1 : ℤ))
    reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0) = ∏ p ∈ S, p ^ α p ∧
      (∀ a b c, pellTripleOfNormOne z = (a, b, c) → c = ∏ p ∈ S, p ^ α p) ∧
      ((∃ p ∈ S, 0 < α p) →
        IsNormalizedPellSolution D (pellTripleOfNormOne z).1 (pellTripleOfNormOne z).2.1
          (∏ p ∈ S, p ^ α p)) := by
  intro z
  have hCl := classGroup_sq_eq_one_of_pic_four_mul_sq_eq_one hsf hmod hPic
  let u : (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))ˣ := if s then 1 else -1
  have hu : unitToUnitary D u = (if s then (1 : unitary _) else -1) := by
    cases s
    · simp only [u, Bool.false_eq_true, ↓reduceIte]
      exact Subtype.ext (by
        rw [coe_unitToUnitary, Units.val_neg, Units.val_one, RingOfIntegers.coe_eq_algebraMap,
          map_neg, map_one, Unitary.coe_neg, OneMemClass.coe_one])
    · simp [u]
  have hden : reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0) = ∏ p ∈ S, p ^ α p := by
    dsimp only [z, pellPrimeGen]
    rw [← hu]
    exact reducedDenom_mul_prod_splitPrimeGen hsf hmod hCl u S hS α ε hε
  refine ⟨hden, fun a b c hpt ↦ ?_, fun ⟨p₀, hp₀, hα₀⟩ ↦ ?_⟩
  · rw [pellTripleOfNormOne_def, Prod.mk.injEq, Prod.mk.injEq] at hpt
    exact hpt.2.2.symm.trans hden
  · have hns := not_isSquare_of_one_lt_squarefree hD hsf
    have hgt1 : 1 < ∏ p ∈ S, p ^ α p := by
      rw [← Finset.mul_prod_erase S _ hp₀]
      have hp_gt : 1 < p₀ ^ α p₀ := one_lt_pow₀ (hS p₀ hp₀).1.one_lt hα₀.ne'
      have hrest_pos : 1 ≤ ∏ p ∈ S.erase p₀, p ^ α p :=
        Finset.one_le_prod fun q hq ↦
          Nat.one_le_pow _ _ (hS q (Finset.mem_of_mem_erase hq)).1.pos
      nlinarith
    have hre := reducedRe_ne_zero_of_not_isSquare hns z
    have him := reducedIm_ne_zero_of_one_lt_reducedDenom (hden.symm ▸ hgt1)
    have hsol := isNormalizedPellSolution_pellTripleOfNormOne hre him
    rwa [pellTripleOfNormOne_def, hden] at hsol

/-- The finite set `T_1(c)` of positive-coordinate elements `(a + b √(-D)) / c ∈ G_D(ℚ)` with
`a, b > 0`, `a² + D b² = c²`, and `gcd(a, b, c) = 1`. -/
@[nolint defsWithUnderscore] def pellPosSet (D c : ℕ) :
    Finset (unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :=
  (normOnePointsOfDenom D c).filter fun z ↦
    0 < reducedRe (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0) ∧
      0 < reducedIm (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)

/-- The finite set `T_2(c) = {± ∏_{p ∣ c} ζ_p^{ε_p v_p(c)} : ε_p ∈ {±1}}` of signed prime-generator
products in `G_D(ℚ)` for `c > 1` with all prime factors split and odd. -/
@[nolint defsWithUnderscore] noncomputable def pellSignedGenSet
    {D c : ℕ} [NeZero D] (hsf : Squarefree D) (hmod : D % 4 = 1 ∨ D % 4 = 2)
    (hPic : ∀ x : Pic (QuadraticOrder.numberFieldOrder (-(4 * D : ℕ) : ℤ)
      (by omega)), x ^ 2 = 1)
    (hall : ∀ p ∈ c.primeFactors, IsSplitOddPrime D p) :
    Finset (unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) := by
  classical
  exact Finset.univ.image fun pair : Bool × (c.primeFactors → Bool) ↦
    (if pair.1 then (1 : unitary _) else -1) *
      ∏ p ∈ c.primeFactors.attach,
        pellPrimeGen hsf hmod hPic ⟨p.1, hall p.1 p.2⟩ ^
          ((if pair.2 p then (1 : ℤ) else -1) * (c.factorization p.1 : ℤ))

/-- For `c > 1` with all prime factors split and odd, `pellSignedGenSet` (`T_2(c)`) coincides
with the full denominator-`c` point set `normOnePointsOfDenom D c`. -/
theorem pellSignedGenSet_eq_normOnePointsOfDenom {D c : ℕ} [NeZero D] (hD : 1 < D)
    (hsf : Squarefree D) (hmod : D % 4 = 1 ∨ D % 4 = 2)
    (hPic : ∀ x : Pic (QuadraticOrder.numberFieldOrder (-(4 * D : ℕ) : ℤ)
      (by omega)), x ^ 2 = 1)
    (hc : 1 < c) (hall : ∀ p ∈ c.primeFactors, IsSplitOddPrime D p) :
    pellSignedGenSet hsf hmod hPic hall = normOnePointsOfDenom D c := by
  classical
  ext z
  rw [pellSignedGenSet, Finset.mem_image, mem_normOnePointsOfDenom]
  constructor
  · rintro ⟨⟨s, ε⟩, -, rfl⟩
    have hden := (theorem_3_9_jmmm hD hsf hmod hPic c.primeFactors hall c.factorization
      (fun p ↦ if hp : p ∈ c.primeFactors then (if ε ⟨p, hp⟩ then 1 else -1) else 1)
      (fun p _ ↦ by split_ifs <;> simp) s).1
    have hprod_eq : (∏ p ∈ c.primeFactors.attach,
        pellPrimeGen hsf hmod hPic ⟨p.1, hall p.1 p.2⟩ ^
          ((if ε p then (1 : ℤ) else -1) * (c.factorization p.1 : ℤ))) =
        ∏ p ∈ c.primeFactors.attach,
          pellPrimeGen hsf hmod hPic ⟨p.1, hall p.1 p.2⟩ ^
            ((if hp : p.1 ∈ c.primeFactors then (if ε ⟨p.1, hp⟩ then (1 : ℤ) else -1) else 1) *
              (c.factorization p.1 : ℤ)) :=
      Finset.prod_congr rfl fun p _ ↦ by simp only [p.2, ↓reduceDIte]
    rw [hprod_eq]
    exact hden.trans (prod_primeFactors_pow_factorization (by omega))
  · intro hden
    obtain ⟨-, hsplit, s, ε, hε, hfac⟩ := theorem_3_6_jmmm hD hsf hmod hPic z (hden.symm ▸ hc)
    subst hden
    refine ⟨(s, fun p ↦ decide (ε p.1 = 1)), Finset.mem_univ _, ?_⟩
    conv_rhs => rw [hfac]
    congr 1
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    congr 2
    rcases hε p.1 with h1 | hm1
    · simp [h1]
    · simp [hm1]

/-- The canonical half-sign representative finset
`{ζ_{p₁}^{n₁} ∏_{p ≠ p₁} ζ_p^{± n_p}} ⊆ G_D(ℚ)` for `T_2(c) / Γ`. -/
@[nolint defsWithUnderscore] noncomputable def pellHalfGenSet
    {D c : ℕ} [NeZero D] (hsf : Squarefree D) (hmod : D % 4 = 1 ∨ D % 4 = 2)
    (hPic : ∀ x : Pic (QuadraticOrder.numberFieldOrder (-(4 * D : ℕ) : ℤ)
      (by omega)), x ^ 2 = 1)
    (hc : 1 < c) (hall : ∀ p ∈ c.primeFactors, IsSplitOddPrime D p) :
    Finset (unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) := by
  classical
  exact Finset.univ.image
    (halfSignElem hsf hmod (classGroup_sq_eq_one_of_pic_four_mul_sq_eq_one hsf hmod hPic) hc hall)

private theorem splitValHom_klein_smul {D : ℕ} [NeZero D] (hsf : Squarefree D)
    (hmod : D % 4 = 1 ∨ D % 4 = 2)
    (hCl : ∀ x : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)), x ^ 2 = 1)
    (g : Multiplicative (ZMod 2 × ZMod 2))
    (z : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :
    splitValHom hsf hmod hCl (g • z) = splitValHom hsf hmod hCl z ∨
      splitValHom hsf hmod hCl (g • z) = (splitValHom hsf hmod hCl z)⁻¹ := by
  have hsmul : g • z = (if (Multiplicative.toAdd g).1 = 0 then (1 : unitary _) else -1) *
      (if (Multiplicative.toAdd g).2 = 0 then z else star z) := rfl
  have hneg1 : (-1 : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) = unitToUnitary D (-1) :=
    Subtype.ext (by
      rw [coe_unitToUnitary, Units.val_neg, Units.val_one, RingOfIntegers.coe_eq_algebraMap,
        map_neg, map_one, Unitary.coe_neg, OneMemClass.coe_one])
  rw [hsmul, map_mul]
  have hsgn : splitValHom hsf hmod hCl
      (if (Multiplicative.toAdd g).1 = 0 then (1 : unitary _) else -1) = 1 := by
    split_ifs
    · exact map_one _
    · rw [hneg1, splitValHom_unitToUnitary]
  rw [hsgn, one_mul]
  by_cases h2 : (Multiplicative.toAdd g).2 = 0
  · exact Or.inl (by simp [h2])
  · exact Or.inr (by simp [h2, Unitary.star_eq_inv])

/-- Explicit equivalence between `pellHalfGenSet` and `normalizedPellSolutions D c` induced by
`pellTripleOfNormOne` for `1 < D` and `1 < c`. -/
@[nolint defsWithUnderscore] noncomputable def pellHalfGenEquivSolutions
    {D c : ℕ} [NeZero D] (hD : 1 < D) (hsf : Squarefree D) (hmod : D % 4 = 1 ∨ D % 4 = 2)
    (hPic : ∀ x : Pic (QuadraticOrder.numberFieldOrder (-(4 * D : ℕ) : ℤ)
      (by omega)), x ^ 2 = 1)
    (hc : 1 < c) (hall : ∀ p ∈ c.primeFactors, IsSplitOddPrime D p) :
    {z // z ∈ pellHalfGenSet hsf hmod hPic hc hall} ≃
      {ab // ab ∈ normalizedPellSolutions D c} := by
  classical
  have hCl := classGroup_sq_eq_one_of_pic_four_mul_sq_eq_one hsf hmod hPic
  have hns := not_isSquare_of_one_lt_squarefree hD hsf
  let f : {z // z ∈ pellHalfGenSet hsf hmod hPic hc hall} →
      {ab // ab ∈ normalizedPellSolutions D c} := fun z ↦
    ⟨((pellTripleOfNormOne z.1).1, (pellTripleOfNormOne z.1).2.1), by
      obtain ⟨ε, -, hε⟩ := Finset.mem_image.mp z.2
      have hden : reducedDenom (z.1 : QuadraticAlgebra ℚ (-(D : ℚ)) 0) = c := by
        rw [← hε]; exact reducedDenom_halfSignElem hsf hmod hCl hc hall ε
      have hsol := isNormalizedPellSolution_pellTripleOfNormOne
        (reducedRe_ne_zero_of_not_isSquare hns z.1)
        (reducedIm_ne_zero_of_one_lt_reducedDenom (hden.symm ▸ hc))
      rw [mem_normalizedPellSolutions (by omega)]
      simpa [pellTripleOfNormOne_def, hden] using hsol⟩
  have hinj : Function.Injective f := by
    intro z₁ z₂ hfz
    obtain ⟨ε₁, -, hz₁⟩ := Finset.mem_image.mp z₁.2
    obtain ⟨ε₂, -, hz₂⟩ := Finset.mem_image.mp z₂.2
    have hden₁ : reducedDenom (z₁.1 : QuadraticAlgebra ℚ (-(D : ℚ)) 0) = c := by
      rw [← hz₁]; exact reducedDenom_halfSignElem hsf hmod hCl hc hall ε₁
    have hden₂ : reducedDenom (z₂.1 : QuadraticAlgebra ℚ (-(D : ℚ)) 0) = c := by
      rw [← hz₂]; exact reducedDenom_halfSignElem hsf hmod hCl hc hall ε₂
    have hpt : pellTripleOfNormOne z₁.1 = pellTripleOfNormOne z₂.1 := by
      have hpair := Prod.mk.inj (congrArg Subtype.val hfz)
      have hc₁ : (pellTripleOfNormOne z₁.1).2.2 = c := hden₁
      have hc₂ : (pellTripleOfNormOne z₂.1).2.2 = c := hden₂
      exact Prod.ext hpair.1 (Prod.ext hpair.2 (hc₁.trans hc₂.symm))
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp (pellTripleOfNormOne_eq_iff_orbitRel.mp hpt))
    have hv := splitValHom_klein_smul hsf hmod hCl g z₂.1
    rw [hg, ← hz₁, ← hz₂] at hv
    have hε_eq := halfSignElem_eq_of_splitValHom_eq_or_inv hsf hmod hCl hc hall hv
    exact Subtype.ext (hz₁.symm.trans (hε_eq ▸ hz₂))
  have hcard : Fintype.card {z // z ∈ pellHalfGenSet hsf hmod hPic hc hall} =
      Fintype.card {ab // ab ∈ normalizedPellSolutions D c} := by
    rw [Fintype.card_coe, Fintype.card_coe, pellHalfGenSet,
      Finset.card_image_of_injective _ (halfSignElem_injective hsf hmod hCl hc hall),
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.min'_mem _ _),
      card_normalizedPellSolutions_of_one_lt hD hsf hmod hCl (by omega),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      ite_eq_left_iff.mpr fun h ↦ absurd hall h]
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)

/-- Explicit bijection `T_2(c) / Γ ≃ T_1(c)` between Klein 4-group orbits on
`normOnePointsOfDenom D c` (which equals `pellSignedGenSet` when all prime factors of `c > 1` are
split odd primes) and the positive-coordinate solution set `pellPosSet D c`. -/
@[nolint defsWithUnderscore] noncomputable def pellQuotientEquivPosSet
    {D c : ℕ} [NeZero D] (hD : 1 < D) (hsf : Squarefree D) (hc : 1 < c) :
    MulAction.orbitRel.Quotient (Multiplicative (ZMod 2 × ZMod 2))
      {z // z ∈ normOnePointsOfDenom D c} ≃
      {z // z ∈ pellPosSet D c} := by
  have hns := not_isSquare_of_one_lt_squarefree hD hsf
  let ePosSol : {z // z ∈ pellPosSet D c} ≃ {ab // ab ∈ normalizedPellSolutions D c} :=
    (Equiv.subtypeEquivRight fun z ↦ by
      simp [pellPosSet, Finset.mem_filter, mem_normOnePointsOfDenom]).trans
      (equivNormalizedPellSolutionsOfDenom (NeZero.pos D))
  let toSol : {z // z ∈ normOnePointsOfDenom D c} →
      {ab // ab ∈ normalizedPellSolutions D c} := fun z ↦
    ⟨((pellTripleOfNormOne z.1).1, (pellTripleOfNormOne z.1).2.1), by
      have hz := mem_normOnePointsOfDenom.mp z.2
      have hsol := isNormalizedPellSolution_pellTripleOfNormOne
        (reducedRe_ne_zero_of_not_isSquare hns z.1)
        (reducedIm_ne_zero_of_one_lt_reducedDenom (hz.symm ▸ hc))
      rw [mem_normalizedPellSolutions (NeZero.pos D)]
      simpa [pellTripleOfNormOne_def, hz] using hsol⟩
  let qToSol : MulAction.orbitRel.Quotient (Multiplicative (ZMod 2 × ZMod 2))
      {z // z ∈ normOnePointsOfDenom D c} →
      {ab // ab ∈ normalizedPellSolutions D c} :=
    Quotient.lift toSol fun z₁ z₂ hrel ↦ by
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hrel)
      have hg_val : g • z₂.1 = z₁.1 := congrArg Subtype.val hg
      apply Subtype.ext
      have hpt : pellTripleOfNormOne z₁.1 = pellTripleOfNormOne z₂.1 := by
        rw [← hg_val, pellTripleOfNormOne_smul]
      simp [toSol, hpt]
  let solToQ : {ab // ab ∈ normalizedPellSolutions D c} →
      MulAction.orbitRel.Quotient (Multiplicative (ZMod 2 × ZMod 2))
        {z // z ∈ normOnePointsOfDenom D c} := fun ab ↦
    Quotient.mk'' ⟨ofPellSolution D ab.1.1 ab.1.2 c
      ((mem_normalizedPellSolutions (NeZero.pos D)).mp ab.2), by
      rw [mem_normOnePointsOfDenom, reducedDenom_ofPellSolution]⟩
  have hleft : Function.LeftInverse solToQ qToSol := by
    intro q
    refine Quotient.inductionOn' q fun z ↦ Quotient.sound' ?_
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    have hz_den : reducedDenom (z.1 : QuadraticAlgebra ℚ (-(D : ℚ)) 0) = c :=
      mem_normOnePointsOfDenom.mp z.2
    have hpt : pellTripleOfNormOne (ofPellSolution D (toSol z).1.1 (toSol z).1.2 c
        ((mem_normalizedPellSolutions (NeZero.pos D)).mp (toSol z).2)) =
        pellTripleOfNormOne z.1 := by
      rw [pellTripleOfNormOne_ofPellSolution]
      dsimp only [toSol]
      rw [pellTripleOfNormOne_def, hz_den]
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp (pellTripleOfNormOne_eq_iff_orbitRel.mp hpt))
    exact ⟨g, Subtype.ext hg⟩
  have hright : Function.RightInverse solToQ qToSol := fun ab ↦ by
    have hq : qToSol (solToQ ab) =
        toSol ⟨ofPellSolution D ab.1.1 ab.1.2 c
          ((mem_normalizedPellSolutions (NeZero.pos D)).mp ab.2), by
          rw [mem_normOnePointsOfDenom, reducedDenom_ofPellSolution]⟩ := rfl
    rw [hq]
    apply Subtype.ext
    dsimp only [toSol]
    simp
  exact ({ toFun := qToSol, invFun := solToQ, left_inv := hleft, right_inv := hright } :
    _ ≃ {ab // ab ∈ normalizedPellSolutions D c}).trans ePosSol.symm

/-- **Orbit-quotient and half-sign representative bijections**: for squarefree `D > 1` with
`D ≡ 1, 2 (mod 4)`, elementary-`2` `Pic(O_{-4D})`, and `c > 1` whose prime factors all split and
are odd, `pellSignedGenSet` equals `normOnePointsOfDenom D c`, `T_2(c) / Γ` is in bijection with
`T_1(c)`, and `pellTripleOfNormOne` restricts on `pellHalfGenSet` (of cardinality
`2 ^ (ω(c) - 1)`) to a bijection onto normalized solutions of denominator `c`. -/
theorem theorem_4_1_bijection {D c : ℕ} [NeZero D] (hD : 1 < D) (hsf : Squarefree D)
    (hmod : D % 4 = 1 ∨ D % 4 = 2)
    (hPic : ∀ x : Pic (QuadraticOrder.numberFieldOrder (-(4 * D : ℕ) : ℤ)
      (by omega)), x ^ 2 = 1)
    (hc : 1 < c) (hall : ∀ p ∈ c.primeFactors, IsSplitOddPrime D p) :
    pellSignedGenSet hsf hmod hPic hall = normOnePointsOfDenom D c ∧
      (pellHalfGenSet hsf hmod hPic hc hall).card = 2 ^ (c.primeFactors.card - 1) ∧
      Nonempty (MulAction.orbitRel.Quotient (Multiplicative (ZMod 2 × ZMod 2))
        {z // z ∈ normOnePointsOfDenom D c} ≃ {z // z ∈ pellPosSet D c}) ∧
      ∃ hmem : ∀ z ∈ pellHalfGenSet hsf hmod hPic hc hall,
          IsNormalizedPellSolution D (pellTripleOfNormOne z).1 (pellTripleOfNormOne z).2.1
            (pellTripleOfNormOne z).2.2 ∧ (pellTripleOfNormOne z).2.2 = c,
        Function.Bijective
          (fun z : {z // z ∈ pellHalfGenSet hsf hmod hPic hc hall} ↦
            (⟨pellTripleOfNormOne z.1, hmem z.1 z.2⟩ :
              {t : ℕ × ℕ × ℕ // IsNormalizedPellSolution D t.1 t.2.1 t.2.2 ∧ t.2.2 = c})) := by
  have hCl := classGroup_sq_eq_one_of_pic_four_mul_sq_eq_one hsf hmod hPic
  have hcard : (pellHalfGenSet hsf hmod hPic hc hall).card = 2 ^ (c.primeFactors.card - 1) := by
    classical
    rw [pellHalfGenSet, Finset.card_image_of_injective _
      (halfSignElem_injective hsf hmod hCl hc hall), Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_coe, Finset.card_erase_of_mem (Finset.min'_mem _ _)]
  have hns := not_isSquare_of_one_lt_squarefree hD hsf
  have hmem : ∀ z ∈ pellHalfGenSet hsf hmod hPic hc hall,
      IsNormalizedPellSolution D (pellTripleOfNormOne z).1 (pellTripleOfNormOne z).2.1
        (pellTripleOfNormOne z).2.2 ∧ (pellTripleOfNormOne z).2.2 = c := fun z hz ↦ by
    classical
    obtain ⟨ε, -, rfl⟩ := Finset.mem_image.mp hz
    have hden := reducedDenom_halfSignElem hsf hmod hCl hc hall ε
    exact ⟨isNormalizedPellSolution_pellTripleOfNormOne
      (reducedRe_ne_zero_of_not_isSquare hns _)
      (reducedIm_ne_zero_of_one_lt_reducedDenom (hden.symm ▸ hc)), hden⟩
  refine ⟨pellSignedGenSet_eq_normOnePointsOfDenom hD hsf hmod hPic hc hall,
    hcard, ⟨pellQuotientEquivPosSet hD hsf hc⟩, hmem, ?_⟩
  let eTriple : {ab // ab ∈ normalizedPellSolutions D c} ≃
      {t : ℕ × ℕ × ℕ // IsNormalizedPellSolution D t.1 t.2.1 t.2.2 ∧ t.2.2 = c} :=
    { toFun := fun ab ↦ ⟨(ab.1.1, ab.1.2, c),
        (mem_normalizedPellSolutions (by omega)).mp ab.2, rfl⟩
      invFun := fun ⟨⟨a, b, _⟩, hsol, hc'⟩ ↦ ⟨(a, b), by
        subst hc'; exact (mem_normalizedPellSolutions (by omega)).mpr hsol⟩
      left_inv := fun ab ↦ by ext <;> rfl
      right_inv := fun ⟨⟨a, b, _⟩, _, hc'⟩ ↦ Subtype.ext (Prod.ext rfl (Prod.ext rfl hc'.symm)) }
  have hcomp : (fun z : {z // z ∈ pellHalfGenSet hsf hmod hPic hc hall} ↦
      (⟨pellTripleOfNormOne z.1, hmem z.1 z.2⟩ :
        {t : ℕ × ℕ × ℕ // IsNormalizedPellSolution D t.1 t.2.1 t.2.2 ∧ t.2.2 = c})) =
      eTriple ∘ pellHalfGenEquivSolutions hD hsf hmod hPic hc hall := by
    funext z
    apply Subtype.ext
    exact Prod.ext rfl (Prod.ext rfl (hmem z.1 z.2).2)
  rw [hcomp]
  exact eTriple.bijective.comp (pellHalfGenEquivSolutions hD hsf hmod hPic hc hall).bijective

/-- **Existence and exact counting of normalized Pell solutions**: for squarefree `D > 1` with
`D ≡ 1, 2 (mod 4)`, elementary-`2` `Pic(O_{-4D})`, and `c > 1`, normalized positive integer
solutions `(a, b, c)` to `x² + D y² = z²` exist if and only if every prime factor of `c` is a split
odd prime (`p ≠ 2` and `jacobiSym (-D) p = 1`), in which case there are `2 ^ (ω(c) - 1)` normalized
solutions. -/
theorem theorem_4_1_jmmm {D c : ℕ} [NeZero D] (hD : 1 < D) (hsf : Squarefree D)
    (hmod : D % 4 = 1 ∨ D % 4 = 2)
    (hPic : ∀ x : Pic (QuadraticOrder.numberFieldOrder (-(4 * D : ℕ) : ℤ)
      (by omega)), x ^ 2 = 1)
    (hc : 1 < c) :
    ((normalizedPellSolutions D c).Nonempty ↔ ∀ p ∈ c.primeFactors, IsSplitOddPrime D p) ∧
      ((∀ p ∈ c.primeFactors, IsSplitOddPrime D p) →
        (normalizedPellSolutions D c).card = 2 ^ (c.primeFactors.card - 1)) := by
  classical
  have hCl := classGroup_sq_eq_one_of_pic_four_mul_sq_eq_one hsf hmod hPic
  have hcard := card_normalizedPellSolutions_of_one_lt hD hsf hmod hCl (by omega : 0 < c)
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)] at hcard
  refine ⟨?_, fun hall ↦ ?_⟩
  · rw [← Finset.card_pos, hcard]
    constructor
    · intro hpos
      by_contra hnot
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at hpos
      omega
    · intro hall
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]
      exact pow_pos (by decide) _
  · rwa [ite_eq_left_iff.mpr fun h ↦ absurd hall h] at hcard

/-- Sharpness counterexample at `c = 1` (`0 < 1`): for `D = 105`, every prime factor of `c = 1`
vacuously satisfies `IsSplitOddPrime 105 p`, yet `normalizedPellSolutions 105 1 = ∅` (showing that
`1 < c` rather than `0 < c` is required for existence and `2 ^ (ω(c) - 1)` counting). -/
theorem theorem_4_1_c_eq_one_counterexample :
    1 < 105 ∧ Squarefree 105 ∧ (105 % 4 = 1 ∨ 105 % 4 = 2) ∧
      (∀ c : Pic (QuadraticOrder.numberFieldOrder (-(4 * 105 : ℕ) : ℤ)
        (by omega)), c ^ 2 = 1) ∧
      0 < (1 : ℕ) ∧
      (∀ p ∈ (1 : ℕ).primeFactors, IsSplitOddPrime 105 p) ∧
      normalizedPellSolutions 105 1 = ∅ ∧
      (normalizedPellSolutions 105 1).card ≠ 2 ^ ((1 : ℕ).primeFactors.card - 1) := by
  obtain ⟨hD, hsf, hmod, hPic⟩ := pell105_standing_assumptions
  refine ⟨hD, hsf, hmod, hPic, Nat.one_pos, by simp, normalizedPellSolutions_one (by decide), ?_⟩
  rw [normalizedPellSolutions_one (by decide)]
  simp

/-- Sharpness counterexample at `c = 2`: for `D = 105`, the prime factor `p = 2` satisfies both
`legendreSym 2 (-105) = 1` and `jacobiSym (-105) 2 = 1`, yet `normalizedPellSolutions 105 2 = ∅`
(showing that oddness `p ≠ 2` of the prime factors of `c` is essential). -/
theorem theorem_4_1_even_prime_counterexample :
    1 < 105 ∧ Squarefree 105 ∧ (105 % 4 = 1 ∨ 105 % 4 = 2) ∧
      (∀ c : Pic (QuadraticOrder.numberFieldOrder (-(4 * 105 : ℕ) : ℤ)
        (by omega)), c ^ 2 = 1) ∧
      1 < (2 : ℕ) ∧
      (∀ p ∈ (2 : ℕ).primeFactors,
        @legendreSym 2 ⟨Nat.prime_two⟩ (-105) = 1 ∧ jacobiSym (-105) p = 1) ∧
      normalizedPellSolutions 105 2 = ∅ := by
  obtain ⟨hD, hsf, hmod, hPic⟩ := pell105_standing_assumptions
  refine ⟨hD, hsf, hmod, hPic, by decide, ?_, by decide⟩
  intro p hp
  have hp2 : p = 2 := by
    rw [Nat.Prime.primeFactors Nat.prime_two, Finset.mem_singleton] at hp
    exact hp
  subst hp2
  exact ⟨by decide, by decide +kernel⟩

/-- Sharpness witness for `D = 8`: while every primitive reduced form of discriminant `-32 = -4 * 8`
is ambiguous (`Pic(O_{-32})` has exponent dividing `2`), `8` is neither squarefree nor congruent to
`1` or `2` modulo `4`. -/
theorem eight_counterexample_mod_four_squarefree :
    ¬ Squarefree (8 : ℕ) ∧ (8 % 4 ≠ 1 ∧ 8 % 4 ≠ 2) ∧
      (∀ f ∈ primitiveReducedForms (4 * 8), f.b = 0 ∨ f.a = f.b ∨ f.a = f.c) :=
  ⟨fun h ↦ absurd (Nat.isUnit_iff.mp (h 2 (by decide))) (by decide), ⟨by decide, by decide⟩,
    (TauCeti.BinaryQuadraticForm.forall_pic_sq_eq_one_iff_forall_mem_primitiveReducedForms
      (4 * 8) (by omega)).mp (forall_paperConvenientDList_pic_sq_eq_one 8 (by decide))⟩

/-- Sharpness witness for the standing hypothesis `D ≡ 1, 2 (mod 4)` in Section 1.3: `D = 3`
satisfies `1 < 3`, `Squarefree 3`, and elementary-`2` Picard group `Pic(O_{-12})`, yet
`3 % 4 = 3`, and at `c = 2` the triple `(1, 1, 2)` witnesses
`(normalizedPellSolutions 3 2).Nonempty` even though `p = 2` is not an odd split prime
(`¬ IsSplitOddPrime 3 2`). -/
theorem three_counterexample_mod_four :
    1 < (3 : ℕ) ∧ Squarefree (3 : ℕ) ∧ (3 : ℕ) % 4 ≠ 1 ∧ (3 : ℕ) % 4 ≠ 2 ∧
      (∀ c : Pic (QuadraticOrder.numberFieldOrder (-(4 * 3 : ℕ) : ℤ) (by decide)), c ^ 2 = 1) ∧
      IsNormalizedPellSolution 3 1 1 2 ∧ (normalizedPellSolutions 3 2).Nonempty ∧
      ¬ ∀ p ∈ (2 : ℕ).primeFactors, IsSplitOddPrime 3 p := by
  refine ⟨by decide, Nat.prime_three.squarefree, by decide, by decide, ?_,
    by decide, ⟨(1, 1), by decide⟩,
    fun h ↦ (h 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_rfl, by decide⟩)).2.1 rfl⟩
  rw [TauCeti.BinaryQuadraticForm.forall_pic_sq_eq_one_iff_forall_mem_primitiveReducedForms
    (4 * 3) (by decide)]
  decide +kernel

end JMMM

end Papers.arxiv_2203_16709
