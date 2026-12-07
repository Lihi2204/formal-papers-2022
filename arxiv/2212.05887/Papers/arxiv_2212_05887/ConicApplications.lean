module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Péter Nagy, "Thin Sidon sets and the
   nonlinearity of vectorial Boolean functions", arXiv:2212.05887v2,
   https://arxiv.org/abs/2212.05887. Copyright © 2022 Gábor Péter Nagy, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2212_05887.AffineConicNormalForms

import Mathlib.Tactic.FinCases

/-!
# Conic Applications: Carlet–Mesnager Norm-1 Sets, Standard Conics, and Binary Goppa Sidon Sets

Formalizes conic applications from Sections 3, 5, 6, and 7 of Gábor Péter Nagy,
*Thin Sidon sets and the nonlinearity of vectorial Boolean functions* (`arXiv:2212.05887v2`):
Carlet–Mesnager norm-$1$ sets (`rem:ellipse` (a)), standard conic normal forms and projective
points at infinity (`stdConic_points_at_infinity`, `stdParabola_tangent_at_point_and_infinity`),
bridge to `PaperLib`'s `Set.parabolaSidon` (`parabolaSet_eq_parabolaSidon`), non-affine map
`(x, y) ↦ (x, y ^ 2)` (`frobeniusSecondAddEquiv`, `not_preserves_lines_frobeniusSecondAddEquiv`),
the universal $q = 2$ stabilizer counterexample to `lm:groups` (i)
(`not_exists_subgroup_unique_fixedPoint_stdHyperbola_zmod2`), Remark `rem:hyperbola` AES inverse
APN equivalence (`three_dvd_ncard_hyperbolaSet_iff_even`, `isAPN_aesInv_iff_odd`), and binary
Goppa code / Sidon extension results (`(C4)`, `rem:goppa`, `rem:ellipse` (c)).

## Main declarations

* `Papers.arxiv_2212_05887.carletMesnagerSet`, `Papers.arxiv_2212_05887.carletMesnagerSet_def`,
  `Papers.arxiv_2212_05887.mem_carletMesnagerSet_iff`,
  `Papers.arxiv_2212_05887.carletMesnagerSet_eq_image_ellipseSet`,
  `Papers.arxiv_2212_05887.card_adjoinRoot_quad_eq_sq`,
  `Papers.arxiv_2212_05887.carletMesnagerSet_eq_coe_cyclicSubgroup`,
  `Papers.arxiv_2212_05887.isSidonSet_carletMesnagerSet_and_ncard`,
  `Papers.arxiv_2212_05887.isCompleteSidonSet_carletMesnagerSet_of_odd`,
  `Papers.arxiv_2212_05887.isCompleteSidonSet_insert_zero_carletMesnagerSet_of_even`.
* `Papers.arxiv_2212_05887.stdHyperbolaPoly`, `Papers.arxiv_2212_05887.stdHyperbolaPoly_def`,
  `Papers.arxiv_2212_05887.stdParabolaPoly`, `Papers.arxiv_2212_05887.stdParabolaPoly_def`,
  `Papers.arxiv_2212_05887.stdEllipsePoly`, `Papers.arxiv_2212_05887.stdEllipsePoly_def`,
  `Papers.arxiv_2212_05887.isHyperbolaPoly_stdHyperbola`,
  `Papers.arxiv_2212_05887.isParabolaPoly_stdParabola`,
  `Papers.arxiv_2212_05887.isEllipsePoly_stdEllipse`,
  `Papers.arxiv_2212_05887.parabolaSet_eq_parabolaSidon`,
  `Papers.arxiv_2212_05887.exists_ag2q_conics_fin16_witness`.
* `Papers.arxiv_2212_05887.frobeniusSecondAddEquiv`,
  `Papers.arxiv_2212_05887.frobeniusSecondAddEquiv_apply`,
  `Papers.arxiv_2212_05887.not_preserves_lines_frobeniusSecondAddEquiv`,
  `Papers.arxiv_2212_05887.not_affineCollineation_frobeniusSecondAddEquiv`,
  `Papers.arxiv_2212_05887.stdParabola_tangent_at_point_and_infinity`,
  `Papers.arxiv_2212_05887.stdConic_points_at_infinity`,
  `Papers.arxiv_2212_05887.not_exists_subgroup_unique_fixedPoint_stdHyperbola_zmod2`,
  `Papers.arxiv_2212_05887.three_dvd_ncard_hyperbolaSet_iff_even`,
  `Papers.arxiv_2212_05887.isAPN_aesInv_iff_odd`.
* `Papers.arxiv_2212_05887.goppaSidon_unique_extension_of_even`,
  `Papers.arxiv_2212_05887.isCompleteSidonSet_goppaSidon_of_odd`,
  `Papers.arxiv_2212_05887.exists_complete_goppaSidon_fin32`,
  `Papers.arxiv_2212_05887.goppaSidonCode_params`,
  `Papers.arxiv_2212_05887.ne_bot_sidonCode_goppa_of_three_le`,
  `Papers.arxiv_2212_05887.mem_sidonCode_goppaPoint_iff`,
  `Papers.arxiv_2212_05887.mem_sidonCode_goppaPoint_eval_iff`,
  `Papers.arxiv_2212_05887.exists_goppaSidonCode_fin32`,
  `Papers.arxiv_2212_05887.exists_goppaSidon_unique_extension_fin16`,
  `Papers.arxiv_2212_05887.exists_goppaSidon_unique_extension_fin64`.

## Source correspondence

* `(C4)` & `rem:goppa` (`apn_sidon_dist5.tex:277-284`): `goppaSidonCode_params`,
  `ne_bot_sidonCode_goppa_of_three_le`, `mem_sidonCode_goppaPoint_iff`,
  `mem_sidonCode_goppaPoint_eval_iff`, `exists_goppaSidonCode_fin32`.
* Sec. 5 non-affine Frobenius (`apn_sidon_dist5.tex:337`): `frobeniusSecondAddEquiv`,
  `frobeniusSecondAddEquiv_apply`, `not_preserves_lines_frobeniusSecondAddEquiv`,
  `not_affineCollineation_frobeniusSecondAddEquiv`.
* Sec. 5 tangents & points at infinity (`apn_sidon_dist5.tex:351-354`):
  `stdParabola_tangent_at_point_and_infinity`, `stdConic_points_at_infinity`.
* `lm:groups` (i) (`apn_sidon_dist5.tex:355-360`):
  `not_exists_subgroup_unique_fixedPoint_stdHyperbola_zmod2`.
* `rem:hyperbola` (`apn_sidon_dist5.tex:394-396`): `three_dvd_ncard_hyperbolaSet_iff_even`,
  `isAPN_aesInv_iff_odd`.
* `rem:ellipse` (a), (c) (`apn_sidon_dist5.tex:399-405`): `carletMesnagerSet`,
  `carletMesnagerSet_eq_image_ellipseSet`, `card_adjoinRoot_quad_eq_sq`,
  `carletMesnagerSet_eq_coe_cyclicSubgroup`, `isSidonSet_carletMesnagerSet_and_ncard`,
  `isCompleteSidonSet_carletMesnagerSet_of_odd`,
  `isCompleteSidonSet_insert_zero_carletMesnagerSet_of_even`, `goppaSidon_unique_extension_of_even`,
  `isCompleteSidonSet_goppaSidon_of_odd`, `exists_complete_goppaSidon_fin32`,
  `exists_goppaSidon_unique_extension_fin16`, `exists_goppaSidon_unique_extension_fin64`.

## Formalization Notes

* **Remark `rem:ellipse` (c) at $m = 5$ (`apn_sidon_dist5.tex:403`, `arXiv:2212.05887v2`):**
  For even $m \in \{4, 6\}$, `(C4)` extends uniquely by the nucleus
  (`goppaSidon_unique_extension_of_even`, `exists_goppaSidon_unique_extension_fin16`,
  `exists_goppaSidon_unique_extension_fin64`), whereas for odd $m = 5$ ($q = 32$), $3 \mid 33$,
  so `(C4)` is already complete and admits no one-point Sidon extension
  (`isCompleteSidonSet_goppaSidon_of_odd`, `exists_complete_goppaSidon_fin32`).
* **Parabola tangents at infinity (`apn_sidon_dist5.tex:351`, `arXiv:2212.05887v2`):** For
  $P : Y = X^2$, all affine tangents $Y = a^2$ have gradient $(0, 1)$ and meet $X_2 = 0$ at
  $(1 : 0 : 0)$ (the $x$-axis point at infinity), whereas $(0 : 1 : 0)$ is the point at infinity
  of $P$ itself (`stdParabola_tangent_at_point_and_infinity`).
* **Lemma `lm:groups` (i) at $q = 2$ (`apn_sidon_dist5.tex:355-360`, `arXiv:2212.05887v2`):**
  Over $\mathbb{F}_2$, $H : XY = 1$ consists solely of $(1, 1)$, so every affine subgroup
  $G \le \mathrm{AGL}_2(\mathbb{F}_2)$ preserving $H$ fixes $(1, 1) \neq N = (0, 0)$
  (`not_exists_subgroup_unique_fixedPoint_stdHyperbola_zmod2`).
-/

public section

namespace Papers.arxiv_2212_05887

open MvPolynomial

/-! ### Remark `rem:ellipse` (a): Carlet–Mesnager norm-1 subgroup in $\mathbb{F}_{q^2}$ -/

/-- Carlet–Mesnager norm-1 subgroup `{u ∈ 𝔽_{q^2} | u ^ (q + 1) = 1}`. -/
def carletMesnagerSet (F : Type*) [Field F] [Fintype F] {γ : F}
    (_hγ : Irreducible (Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1 : Polynomial F)) :
    Set (AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1 : Polynomial F)) :=
  {u | u ^ (Fintype.card F + 1) = 1}

/-- Definitional unfolding of `carletMesnagerSet`. -/
theorem carletMesnagerSet_def (F : Type*) [Field F] [Fintype F] {γ : F}
    (hγ : Irreducible (Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1 : Polynomial F)) :
    carletMesnagerSet F hγ = {u | u ^ (Fintype.card F + 1) = 1} := by rfl

/-- Membership characterization for `carletMesnagerSet`. -/
@[simp, grind =]
theorem mem_carletMesnagerSet_iff {F : Type*} [Field F] [Fintype F] {γ : F}
    {hγ : Irreducible (Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1 : Polynomial F)}
    {u : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1 : Polynomial F)} :
    u ∈ carletMesnagerSet F hγ ↔ u ^ (Fintype.card F + 1) = 1 := by rfl

/-- Under `ellipseQuadEquiv γ`, `carletMesnagerSet F hγ` equals
`ellipseQuadEquiv γ '' ellipseSet γ`. -/
theorem carletMesnagerSet_eq_image_ellipseSet {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {γ : F}
    (hγ : Irreducible (Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1 : Polynomial F)) :
    carletMesnagerSet F hγ = ellipseQuadEquiv γ '' ellipseSet γ := by
  ext u; rw [mem_carletMesnagerSet_iff]
  refine ⟨fun hu ↦ ⟨(ellipseQuadEquiv γ).symm u, ?_, (ellipseQuadEquiv γ).apply_symm_apply u⟩,
    fun ⟨p, hp, hp_eq⟩ ↦ ?_⟩
  · rw [← norm_ellipseSetToQuadExt_eq_one_iff hγ, ← ellipseQuadEquiv_apply hγ,
      (ellipseQuadEquiv γ).apply_symm_apply]; exact hu
  · rw [← hp_eq, ellipseQuadEquiv_apply hγ, norm_ellipseSetToQuadExt_eq_one_iff hγ]; exact hp

/-- Ambient cardinality `Nat.card (AdjoinRoot (X^2 + C γ * X + 1)) = Fintype.card F ^ 2`
(`rem:ellipse` (a)). -/
theorem card_adjoinRoot_quad_eq_sq {F : Type*} [Field F] [Fintype F] {γ : F}
    (_hγ : Irreducible (Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1 : Polynomial F)) :
    Nat.card (AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1 : Polynomial F)) =
      Fintype.card F ^ 2 := by
  let _ : Fintype (AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1 :
      Polynomial F)) := Fintype.ofEquiv (F × F) (ellipseQuadEquiv γ).toEquiv
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (ellipseQuadEquiv γ).toEquiv.symm,
    Fintype.card_prod, sq]

/-- `carletMesnagerSet F hγ` is a Sidon set of cardinality `Fintype.card F + 1`. -/
theorem isSidonSet_carletMesnagerSet_and_ncard {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {γ : F}
    (hγ : Irreducible (Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1 : Polynomial F)) :
    IsSidonSet (carletMesnagerSet F hγ) ∧ (carletMesnagerSet F hγ).ncard = Fintype.card F + 1 := by
  rw [carletMesnagerSet_eq_image_ellipseSet hγ]
  have himg : ellipseQuadEquiv γ '' ellipseSet γ =
      (ellipseQuadEquiv γ).toAddEquiv '' ellipseSet γ := rfl
  exact ⟨by rw [himg, isSidonSet_image_addEquiv]; exact isSidonSet_ellipseSet hγ,
    by rw [Set.ncard_image_of_injective _ (ellipseQuadEquiv γ).injective, ncard_ellipseSet hγ]⟩

/-- `carletMesnagerSet F hγ` is the underlying set of a cyclic subgroup `H` of order
`Fintype.card F + 1` in `(AdjoinRoot (X ^ 2 + C γ * X + 1))ˣ` (`rem:ellipse` (a)). -/
theorem carletMesnagerSet_eq_coe_cyclicSubgroup {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {γ : F}
    (hγ : Irreducible (Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1 : Polynomial F)) :
    ∃ H : Subgroup
        (AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1 : Polynomial F))ˣ,
      IsCyclic H ∧ Nat.card H = Fintype.card F + 1 ∧
        carletMesnagerSet F hγ =
          ((fun u : (AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1 :
              Polynomial F))ˣ ↦ (u : AdjoinRoot
              (Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1 : Polynomial F))) ''
            (H : Set (AdjoinRoot
              (Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1 : Polynomial F))ˣ)) := by
  let qf : Polynomial F := Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1
  let _ : Fact (Irreducible qf) := ⟨hγ⟩
  let K := AdjoinRoot qf
  let _ : Fintype K := Fintype.ofEquiv (F × F) (ellipseQuadEquiv γ).toEquiv
  let _ : Finite K := inferInstance
  let H : Subgroup Kˣ :=
    { carrier := {u : Kˣ | (u : K) ^ (Fintype.card F + 1) = 1}
      mul_mem' := fun {u v} hu hv ↦ by
        change ((u : K) * (v : K)) ^ (Fintype.card F + 1) = 1
        rw [mul_pow, hu, hv, one_mul]
      one_mem' := by change (1 : K) ^ (Fintype.card F + 1) = 1; exact one_pow _
      inv_mem' := fun {u} hu ↦ by
        change ((u⁻¹ : Kˣ) : K) ^ (Fintype.card F + 1) = 1
        rw [Units.val_inv_eq_inv_val, inv_pow, hu, inv_one] }
  have hcyc : IsCyclic H := inferInstance
  have hcoe : carletMesnagerSet F hγ = ((↑) '' (H : Set Kˣ)) := by
    ext x
    rw [mem_carletMesnagerSet_iff, Set.mem_image]
    constructor
    · intro hx
      have hx0 : x ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow (Nat.succ_ne_zero _)] at hx
        exact zero_ne_one hx
      exact ⟨Units.mk0 x hx0, hx, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact hu
  let eH : H ≃ carletMesnagerSet F hγ :=
    { toFun := fun u ↦ ⟨(u.1 : K), u.2⟩
      invFun := fun x ↦ ⟨Units.mk0 (x : K) (fun h0 ↦ by
        have hx := x.2
        rw [mem_carletMesnagerSet_iff, h0, zero_pow (Nat.succ_ne_zero _)] at hx
        exact zero_ne_one hx), x.2⟩
      left_inv := fun _ ↦ Subtype.ext (Units.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hcardH : Nat.card H = Fintype.card F + 1 := by
    rw [Nat.card_congr eH, Nat.card_coe_set_eq, (isSidonSet_carletMesnagerSet_and_ncard hγ).2]
  exact ⟨H, hcyc, hcardH, hcoe⟩

/-- When `Nat.card F = 2 ^ m` with `Odd m`, `carletMesnagerSet F hγ` is a complete Sidon set. -/
theorem isCompleteSidonSet_carletMesnagerSet_of_odd {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {m : ℕ} (hcard : Nat.card F = 2 ^ m) (hodd : Odd m) {γ : F}
    (hγ : Irreducible (Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1 : Polynomial F)) :
    IsCompleteSidonSet (carletMesnagerSet F hγ) := by
  rw [carletMesnagerSet_eq_image_ellipseSet hγ]
  change IsCompleteSidonSet ((ellipseQuadEquiv γ).toAddEquiv '' ellipseSet γ)
  rw [isCompleteSidonSet_image_addEquiv]; exact isCompleteSidonSet_ellipseSet_of_odd hcard hodd hγ

/-- When `Nat.card F = 2 ^ m` with `Even m`, `insert 0 (carletMesnagerSet F hγ)` is a complete
Sidon set of cardinality `2 ^ m + 2`. -/
theorem isCompleteSidonSet_insert_zero_carletMesnagerSet_of_even
    {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {m : ℕ} (hcard : Nat.card F = 2 ^ m) (heven : Even m) {γ : F}
    (hγ : Irreducible (Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1 : Polynomial F)) :
    IsCompleteSidonSet (insert 0 (carletMesnagerSet F hγ)) ∧
      (insert 0 (carletMesnagerSet F hγ)).ncard = 2 ^ m + 2 := by
  have himg : insert (0 : AdjoinRoot _) (carletMesnagerSet F hγ) =
      (ellipseQuadEquiv γ).toAddEquiv '' insert (0 : F × F) (ellipseSet γ) := by
    rw [Set.image_insert_eq, map_zero]
    exact congrArg (insert 0) (carletMesnagerSet_eq_image_ellipseSet hγ)
  rw [himg, isCompleteSidonSet_image_addEquiv,
    Set.ncard_image_of_injective _ (ellipseQuadEquiv γ).toAddEquiv.injective]
  exact isCompleteSidonSet_insert_zero_ellipseSet_of_even hcard heven hγ

/-! ### Standard conic polynomials, parabola tangents at infinity, and `AG(2, 16)` witness -/

/-- Standard hyperbola polynomial `X * Y + 1` in `MvPolynomial (Fin 2) F`. -/
noncomputable def stdHyperbolaPoly (F : Type*) [CommRing F] : MvPolynomial (Fin 2) F :=
  X 0 * X 1 + 1

/-- Definitional unfolding of `stdHyperbolaPoly`. -/
theorem stdHyperbolaPoly_def (F : Type*) [CommRing F] :
    stdHyperbolaPoly F = X 0 * X 1 + 1 := by rfl

/-- Standard parabola polynomial `Y + X^2` in `MvPolynomial (Fin 2) F`. -/
noncomputable def stdParabolaPoly (F : Type*) [CommRing F] : MvPolynomial (Fin 2) F :=
  X 1 + X 0 ^ 2

/-- Definitional unfolding of `stdParabolaPoly`. -/
theorem stdParabolaPoly_def (F : Type*) [CommRing F] :
    stdParabolaPoly F = X 1 + X 0 ^ 2 := by rfl

/-- Standard ellipse polynomial `X^2 + γ X Y + Y^2 + 1` in `MvPolynomial (Fin 2) F`. -/
noncomputable def stdEllipsePoly {F : Type*} [CommRing F] (γ : F) : MvPolynomial (Fin 2) F :=
  X 0 ^ 2 + C γ * X 0 * X 1 + X 1 ^ 2 + 1

/-- Definitional unfolding of `stdEllipsePoly`. -/
theorem stdEllipsePoly_def {F : Type*} [CommRing F] (γ : F) :
    stdEllipsePoly γ = X 0 ^ 2 + C γ * X 0 * X 1 + X 1 ^ 2 + 1 := by rfl

private lemma isAffineConicPoly_of_coeffs {F : Type*} [Field F] [CharP F 2]
    {Q : MvPolynomial (Fin 2) F} {a b c d e f : F}
    (hQ : Q = C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2 + C d * X 0 + C e * X 1 + C f)
    (hdeg2 : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (hdisc : a * e ^ 2 + b * d * e + c * d ^ 2 + b ^ 2 * f ≠ 0) :
    IsAffineConicPoly Q ∧ Q.coeff (Finsupp.single 0 2) = a ∧
      Q.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) = b ∧ Q.coeff (Finsupp.single 1 2) = c ∧
      Q.coeff (Finsupp.single 0 1) = d ∧ Q.coeff (Finsupp.single 1 1) = e := by
  subst hQ; have hc := coeff_quad_build a b c d e f
  refine ⟨isAffineConicPoly_iff_conicDiscriminant_ne_zero.mpr ⟨?_, ?_⟩,
    hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩
  · rw [totalDegree_eq_two_iff_of_le_two (totalDegree_quad_build_le_two a b c d e f),
      hc.1, hc.2.1, hc.2.2.1]; exact hdeg2
  · rw [conicDiscriminant_def, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1,
      hc.2.2.2.2.2.1]; exact hdisc

private lemma hom2_of_coeffs {F : Type*} [Field F] {Q : MvPolynomial (Fin 2) F}
    {a b c d e f : F}
    (hQ : Q = C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2 + C d * X 0 + C e * X 1 + C f) :
    homogeneousComponent 2 Q = C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2 := by
  subst hQ; have hc := coeff_quad_build a b c d e f
  rw [homogeneousComponent_two, hc.1, hc.2.1, hc.2.2.1]

/-- `stdHyperbolaPoly F` is an intrinsic hyperbola with zero locus `hyperbolaSet F` and nucleus
`(0, 0)`. -/
theorem isHyperbolaPoly_stdHyperbola {F : Type*} [Field F] [CharP F 2] :
    IsHyperbolaPoly (stdHyperbolaPoly F) ∧ conicZeroSet (stdHyperbolaPoly F) = hyperbolaSet F ∧
      conicNucleus (stdHyperbolaPoly F) = (0, 0) := by
  obtain ⟨hconic, ha, hb, hc, hd, he⟩ := isAffineConicPoly_of_coeffs
    (by rw [stdHyperbolaPoly_def]; simp : stdHyperbolaPoly F =
      C (0 : F) * X 0 ^ 2 + C 1 * X 0 * X 1 + C 0 * X 1 ^ 2 + C 0 * X 0 + C 0 * X 1 + C 1)
    (Or.inr (Or.inl one_ne_zero)) (by simp)
  refine ⟨isHyperbolaPoly_iff.mpr ⟨hconic, (1, 0), (0, 1), by simp,
    by rw [homogeneousComponent_two, ha, hb, hc]; simp,
    by rw [homogeneousComponent_two, ha, hb, hc]; simp⟩, ?_,
    by rw [conicNucleus_def, hd, he, hb]; simp⟩
  ext ⟨x, y⟩; rw [mem_conicZeroSet_iff, stdHyperbolaPoly_def, mem_hyperbolaSet_iff]
  simp only [map_add, map_mul, map_one, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨CharTwo.add_eq_zero.mp, fun h ↦ by rw [h, CharTwo.add_self_eq_zero]⟩

/-- `stdParabolaPoly F` is an intrinsic parabola with zero locus `parabolaSet F`. -/
theorem isParabolaPoly_stdParabola {F : Type*} [Field F] [CharP F 2] :
    IsParabolaPoly (stdParabolaPoly F) ∧ conicZeroSet (stdParabolaPoly F) = parabolaSet F := by
  obtain ⟨hconic, ha, hb, hc, _, _⟩ := isAffineConicPoly_of_coeffs
    (by rw [stdParabolaPoly_def]; simp [add_comm] : stdParabolaPoly F =
      C (1 : F) * X 0 ^ 2 + C 0 * X 0 * X 1 + C 0 * X 1 ^ 2 + C 0 * X 0 + C 1 * X 1 + C 0)
    (Or.inl one_ne_zero) (by simp)
  refine ⟨isParabolaPoly_iff.mpr ⟨hconic, (0, 1), by simp, fun u v ↦ ?_⟩, ?_⟩
  · rw [homogeneousComponent_two, ha, hb, hc]; simp [Matrix.cons_val_zero]
  · ext ⟨x, y⟩; rw [mem_conicZeroSet_iff, stdParabolaPoly_def, mem_parabolaSet_iff]
    simp only [map_add, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨CharTwo.add_eq_zero.mp, fun h ↦ by rw [h, CharTwo.add_self_eq_zero]⟩

/-- Tangent clarification for `stdParabolaPoly F` (`Y = X^2`, Section 5 line 351): every affine
tangent at `(a, a^2)` has gradient `(0, 1)` and equation `Y - a^2 = 0`, meeting `X_2 = 0` at the
$x$-axis point `(1 : 0 : 0)` rather than at the parabola's point `(0 : 1 : 0)`. -/
theorem stdParabola_tangent_at_point_and_infinity {F : Type*} [Field F] [CharP F 2] (a : F) :
    let P := stdParabolaPoly F
    let Phom : MvPolynomial (Fin 3) F := X 1 * X 2 + X 0 ^ 2
    (a, a ^ 2) ∈ conicZeroSet P ∧
    (aeval ![a, a ^ 2] (pderiv 0 P), aeval ![a, a ^ 2] (pderiv 1 P)) = (0, 1) ∧
    (∀ x y : F, aeval ![a, a ^ 2] (pderiv 0 P) * (x - a) +
      aeval ![a, a ^ 2] (pderiv 1 P) * (y - a ^ 2) = 0 ↔ y - a ^ 2 = 0) ∧
    aeval ![(0 : F), 1, 0] Phom = 0 ∧
    (aeval ![a, a ^ 2, 1] (pderiv 0 Phom) * 1 + aeval ![a, a ^ 2, 1] (pderiv 1 Phom) * 0 +
      aeval ![a, a ^ 2, 1] (pderiv 2 Phom) * 0 = 0) ∧
    (aeval ![a, a ^ 2, 1] (pderiv 0 Phom) * 0 + aeval ![a, a ^ 2, 1] (pderiv 1 Phom) * 1 +
      aeval ![a, a ^ 2, 1] (pderiv 2 Phom) * 0 ≠ 0) ∧
    (aeval ![(0 : F), 1, 0] (pderiv 0 Phom) * 1 + aeval ![(0 : F), 1, 0] (pderiv 1 Phom) * 0 +
      aeval ![(0 : F), 1, 0] (pderiv 2 Phom) * 0 = 0) := by
  have h2F : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have h2M : ∀ {σ : Type}, (2 : MvPolynomial σ F) = 0 := fun {σ} ↦ by
    simpa [h2F] using (map_ofNat (C : F →+* MvPolynomial σ F) 2).symm
  have hp20 : pderiv 0 (stdParabolaPoly F) = 0 := by
    rw [stdParabolaPoly_def, map_add, pderiv_X_of_ne (by decide), pderiv_pow, pderiv_X_self]
    simp [Nat.cast_ofNat, h2M]
  have hp21 : pderiv 1 (stdParabolaPoly F) = 1 := by
    rw [stdParabolaPoly_def, map_add, pderiv_X_self, pderiv_pow, pderiv_X_of_ne (by decide)]; simp
  have hph0 : pderiv 0 (X 1 * X 2 + X 0 ^ 2 : MvPolynomial (Fin 3) F) = 0 := by
    rw [map_add, Derivation.leibniz, pderiv_X_of_ne (by decide), pderiv_X_of_ne (by decide),
      pderiv_pow, pderiv_X_self]; simp [Nat.cast_ofNat, h2M]
  have hph1 : pderiv 1 (X 1 * X 2 + X 0 ^ 2 : MvPolynomial (Fin 3) F) = X 2 := by
    rw [map_add, Derivation.leibniz, pderiv_X_self, pderiv_X_of_ne (by decide)]; simp
  have hph2 : pderiv 2 (X 1 * X 2 + X 0 ^ 2 : MvPolynomial (Fin 3) F) = X 1 := by
    rw [map_add, Derivation.leibniz, pderiv_X_self, pderiv_X_of_ne (by decide)]; simp
  refine ⟨by rw [mem_conicZeroSet_iff, stdParabolaPoly_def]; simp [CharTwo.add_self_eq_zero],
    by rw [hp20, hp21]; simp, fun x y ↦ by rw [hp20, hp21]; simp, by simp,
    by rw [hph0, hph1, hph2]; simp, by rw [hph0, hph1, hph2]; simp,
    by rw [hph0, hph1, hph2]; simp⟩

/-- `stdEllipsePoly γ` is an intrinsic ellipse with zero locus `ellipseSet γ` and nucleus
`(0, 0)`. -/
theorem isEllipsePoly_stdEllipse {F : Type*} [Field F] [CharP F 2] {γ : F}
    (hγ : Irreducible (Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1 : Polynomial F)) :
    IsEllipsePoly (stdEllipsePoly γ) ∧ conicZeroSet (stdEllipsePoly γ) = ellipseSet γ ∧
      conicNucleus (stdEllipsePoly γ) = (0, 0) := by
  have hγ0 : γ ≠ 0 := fun h0 ↦ quad_ne_zero_of_irreducible hγ 1
    (by rw [h0]; simpa [zero_mul] using CharTwo.add_self_eq_zero (1 : F))
  obtain ⟨hconic, ha, hb, hc, hd, he⟩ := isAffineConicPoly_of_coeffs
    (by rw [stdEllipsePoly_def]; simp : stdEllipsePoly γ =
      C 1 * X 0 ^ 2 + C γ * X 0 * X 1 + C 1 * X 1 ^ 2 + C 0 * X 0 + C 0 * X 1 + C 1)
    (Or.inl one_ne_zero) (by simpa using hγ0)
  refine ⟨isEllipsePoly_iff.mpr ⟨hconic, fun u v huv ↦ ?_⟩, ?_,
    by rw [conicNucleus_def, hd, he, hb]; simp⟩
  · rw [homogeneousComponent_two, ha, hb, hc] at huv
    have hmem : (u, v) ∈ ({p : F × F | p.1 ^ 2 + γ * p.1 * p.2 + p.2 ^ 2 = 0} : Set _) := by
      simpa using huv
    rw [ellipseGroup_zeroLevel_eq_singleton hγ, Set.mem_singleton_iff] at hmem
    exact ⟨congrArg Prod.fst hmem, congrArg Prod.snd hmem⟩
  · ext ⟨x, y⟩; rw [mem_conicZeroSet_iff, stdEllipsePoly_def, mem_ellipseSet_iff]
    simp only [map_add, map_pow, map_mul, aeval_C, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Algebra.algebraMap_self, RingHom.id_apply, map_one]
    exact ⟨CharTwo.add_eq_zero.mp, fun h ↦ by rw [h, CharTwo.add_self_eq_zero]⟩

/-- Joint `AG(2, 16)` witness over `GaloisField 2 4`. -/
theorem exists_ag2q_conics_fin16_witness :
    ∃ γ : GaloisField 2 4,
      IsHyperbolaPoly (stdHyperbolaPoly (GaloisField 2 4)) ∧ IsEllipsePoly (stdEllipsePoly γ) ∧
      IsCompleteSidonSet (conicZeroSet (stdHyperbolaPoly (GaloisField 2 4))) ∧
      IsCompleteSidonSet (insert (conicNucleus (stdEllipsePoly γ))
        (conicZeroSet (stdEllipsePoly γ))) ∧
      (insert (conicNucleus (stdEllipsePoly γ))
        (conicZeroSet (stdEllipsePoly γ))).ncard = 18 := by
  obtain ⟨γ, hγ, _, _⟩ := exists_completeSidonSet_card_eighteen_fin16
  have hcard16 : Nat.card (GaloisField 2 4) = 2 ^ 4 := GaloisField.card 2 4 (by decide)
  obtain ⟨hE, hEZ, hEN⟩ := isEllipsePoly_stdEllipse hγ
  refine ⟨γ, (isHyperbolaPoly_stdHyperbola (F := GaloisField 2 4)).1, hE,
    isCompleteSidonSet_conicZeroSet (m := 4) le_rfl hcard16
      (Or.inl ⟨(isHyperbolaPoly_stdHyperbola (F := GaloisField 2 4)).1, by decide⟩),
    isCompleteSidonSet_insert_conicNucleus (m := 4) le_rfl hcard16 (Or.inr ⟨hE, by decide⟩), ?_⟩
  rwa [hEN, hEZ]

/-- Bridge identifying `parabolaSet F` with `PaperLib`'s `Set.parabolaSidon F`. -/
theorem parabolaSet_eq_parabolaSidon {F : Type*} [Field F] :
    parabolaSet F = Set.parabolaSidon F := by
  ext p; rw [mem_parabolaSet_iff, Set.mem_parabolaSidon_iff]

/-! ### Section 5 prose facts, points at infinity, $q = 2$ stabilizer, and `rem:hyperbola` -/

/-- Additive group automorphism `(x, y) ↦ (x, y ^ 2)` of `F × F` in characteristic `2`
(Section 5, line 337). -/
noncomputable def frobeniusSecondAddEquiv (F : Type*) [Field F] [Finite F] [CharP F 2] :
    (F × F) ≃+ (F × F) :=
  (AddEquiv.refl F).prodCongr (AddEquiv.ofBijective (frobenius F 2 : F →+ F)
    (Finite.injective_iff_bijective.mp (RingHom.injective (frobenius F 2))))

/-- Pointwise evaluation of `frobeniusSecondAddEquiv`. -/
@[simp, grind =]
theorem frobeniusSecondAddEquiv_apply (F : Type*) [Field F] [Finite F] [CharP F 2]
    (p : F × F) :
    frobeniusSecondAddEquiv F p = (p.1, p.2 ^ 2) := by
  dsimp [frobeniusSecondAddEquiv]; rfl

/-- When `4 ≤ Fintype.card F`, `frobeniusSecondAddEquiv F` maps `{p | p.1 = p.2}` onto
`parabolaSet F`, which is not an affine line `{p | a * p.1 + b * p.2 + c = 0}` (`(a, b) ≠ 0`),
and no `F`-affine equivalence agrees with `frobeniusSecondAddEquiv F` (Section 5, line 337). -/
theorem not_preserves_lines_frobeniusSecondAddEquiv
    {F : Type*} [Field F] [Fintype F] [CharP F 2] (h4 : 4 ≤ Fintype.card F) :
    frobeniusSecondAddEquiv F '' {p : F × F | p.1 = p.2} = parabolaSet F ∧
      (¬ ∃ a b c : F, (a, b) ≠ (0, 0) ∧
        parabolaSet F = {p : F × F | a * p.1 + b * p.2 + c = 0}) ∧
      (¬ ∃ φ : (F × F) ≃ᵃ[F] (F × F),
        ∀ p : F × F, φ p = frobeniusSecondAddEquiv F p) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨x, y⟩
    simp only [Set.mem_image, Set.mem_ofPred_eq, frobeniusSecondAddEquiv_apply,
      mem_parabolaSet_iff, Prod.mk.injEq]
    exact ⟨by rintro ⟨⟨u, v⟩, huv, h1, h2⟩; dsimp only at huv h1 h2; rw [← h2, ← h1, huv],
      by rintro rfl; exact ⟨(x, x), rfl, rfl, rfl⟩⟩
  · rintro ⟨a, b, c, hab, hline⟩
    let q : Polynomial F := Polynomial.C b * Polynomial.X ^ 2 +
      Polynomial.C a * Polynomial.X + Polynomial.C c
    have hq_ne : q ≠ 0 := fun h0 ↦ hab (Prod.ext
      (by simpa [q] using congrArg (fun r : Polynomial F ↦ r.coeff 1) h0)
      (by simpa [q] using congrArg (fun r : Polynomial F ↦ r.coeff 2) h0))
    have hq_deg : q.natDegree ≤ 2 := by dsimp only [q]; compute_degree!
    have hsub : (Finset.univ : Finset F) ⊆ q.roots.toFinset := fun x _ ↦ by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot.def]
      have hx : (x, x ^ 2) ∈ parabolaSet F := mem_parabolaSet_iff.mpr rfl
      rw [hline] at hx; simp only [Set.mem_ofPred_eq] at hx
      simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      linear_combination hx
    have : Fintype.card F ≤ 2 := calc
      Fintype.card F = (Finset.univ : Finset F).card := Finset.card_univ.symm
      _ ≤ q.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ q.roots.card := Multiset.toFinset_card_le _
      _ ≤ q.natDegree := Polynomial.card_roots' q
      _ ≤ 2 := hq_deg
    omega
  · rintro ⟨φ, hφ⟩
    obtain ⟨y, -, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({0, 1} : Finset F).card < (Finset.univ : Finset F).card by
        rw [Finset.card_univ]; exact lt_of_le_of_lt Finset.card_le_two (by omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    have h00 : (0 : F × F) = (0, 0) := Prod.ext rfl rfl
    have hφ0 : φ 0 = 0 := by rw [h00]; simpa using hφ (0, 0)
    have hφ_smul : ∀ (r : F) (v : F × F), φ (r • v) = r • φ v := fun r v ↦ by
      have h1 : φ (r • v + (0 : F × F)) = φ.linear (r • v) + φ 0 := φ.map_vadd 0 (r • v)
      have h2 : φ (v + (0 : F × F)) = φ.linear v + φ 0 := φ.map_vadd 0 v
      rw [add_zero, hφ0, add_zero] at h1 h2
      rw [h1, h2, map_smul]
    have hy_eq : φ (0, y) = (0, y) := by
      have hsm : ((0 : F), y) = y • ((0 : F), 1) := by ext <;> simp
      rw [hsm, hφ_smul, hφ (0, 1), frobeniusSecondAddEquiv_apply]; ext <;> simp
    rw [hφ (0, y), frobeniusSecondAddEquiv_apply] at hy_eq
    exact (mul_eq_zero.mp (by linear_combination congrArg Prod.snd hy_eq : y * (y - 1) = 0)).elim
      hy.1 (fun h ↦ hy.2 (sub_eq_zero.mp h))

/-- More generally, `frobeniusSecondAddEquiv F` is not an affine collineation (`φ ∘ (· ^ 2^k)`)
for any `φ : (F × F) ≃ᵃ[F] (F × F)` and any `k : ℕ` (Section 5, line 337). -/
theorem not_affineCollineation_frobeniusSecondAddEquiv
    {F : Type*} [Field F] [Fintype F] [CharP F 2] (h4 : 4 ≤ Fintype.card F) :
    ¬ ∃ (φ : (F × F) ≃ᵃ[F] (F × F)) (k : ℕ),
      ∀ p : F × F, frobeniusSecondAddEquiv F p = φ (p.1 ^ 2 ^ k, p.2 ^ 2 ^ k) := by
  rintro ⟨φ, k, hφ⟩
  have hsurj : Function.Surjective (fun x : F ↦ x ^ 2 ^ k) := by
    clear hφ
    intro x
    induction k generalizing x with
    | zero => exact ⟨x, by simp⟩
    | succ k ih =>
      have h2 : Function.Surjective (fun u : F ↦ u ^ 2) :=
        Finite.surjective_of_injective (RingHom.injective (frobenius F 2))
      obtain ⟨y, hy2⟩ := h2 x
      obtain ⟨z, hz⟩ := ih y
      refine ⟨z, ?_⟩
      have h1 : z ^ 2 ^ k = y := hz
      have h2' : y ^ 2 = x := hy2
      calc z ^ 2 ^ (k + 1) = z ^ (2 ^ k + 2 ^ k) := by rw [pow_succ, mul_two]
        _ = z ^ 2 ^ k * z ^ 2 ^ k := pow_add z (2 ^ k) (2 ^ k)
        _ = y * y := by rw [h1]
        _ = y ^ 2 := (sq y).symm
        _ = x := h2'
  let L₀ : Set (F × F) := {p : F × F | p.1 = p.2}
  have himg_L₀ : (fun p : F × F ↦ (p.1 ^ 2 ^ k, p.2 ^ 2 ^ k)) '' L₀ = L₀ := by
    ext ⟨x, y⟩
    simp only [L₀, Set.mem_image, Set.mem_ofPred_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨u, v⟩, huv, rfl, rfl⟩; exact congrArg (· ^ 2 ^ k) huv
    · rintro rfl; obtain ⟨u, rfl⟩ := hsurj x; exact ⟨(u, u), rfl, rfl, rfl⟩
  have hpar : parabolaSet F = φ '' L₀ := by
    rw [← (not_preserves_lines_frobeniusSecondAddEquiv h4).1, ← himg_L₀, Set.image_image]
    exact Set.image_congr fun p _ ↦ hφ p
  let v₁ := φ.symm.linear (1, 0)
  let v₂ := φ.symm.linear (0, 1)
  let c₀ := φ.symm 0
  let a : F := v₁.1 - v₁.2
  let b : F := v₂.1 - v₂.2
  let c : F := c₀.1 - c₀.2
  have hsymm_eq : ∀ p : F × F, (φ.symm p).1 - (φ.symm p).2 = a * p.1 + b * p.2 + c := fun p ↦ by
    have hmap : φ.symm p = φ.symm.linear p + φ.symm 0 := by
      simpa [vadd_eq_add] using φ.symm.map_vadd 0 p
    have hp_lin : φ.symm.linear p = p.1 • v₁ + p.2 • v₂ := by
      have hp_decomp : p = p.1 • ((1 : F), 0) + p.2 • ((0 : F), 1) := by ext <;> simp
      conv_lhs => rw [hp_decomp, map_add, map_smul, map_smul]
    rw [hmap, hp_lin]
    dsimp only [a, b, c, v₁, v₂, c₀]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hab : (a, b) ≠ (0, 0) := by
    intro h0
    have ha0 : v₁.1 = v₁.2 := sub_eq_zero.mp (congrArg Prod.fst h0)
    have hb0 : v₂.1 = v₂.2 := sub_eq_zero.mp (congrArg Prod.snd h0)
    let w := φ.symm.linear.symm (1, 0)
    have hw_decomp : w = w.1 • ((1 : F), 0) + w.2 • ((0 : F), 1) := by ext <;> simp
    have hlin_w : φ.symm.linear w = (1, 0) := φ.symm.linear.apply_symm_apply (1, 0)
    have hlin_eq : φ.symm.linear w = w.1 • v₁ + w.2 • v₂ := by
      conv_lhs => rw [hw_decomp, map_add, map_smul, map_smul]
    have h10 : ((1 : F), (0 : F)) = w.1 • v₁ + w.2 • v₂ := hlin_w.symm.trans hlin_eq
    have hf := congrArg Prod.fst h10
    have hs := congrArg Prod.snd h10
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      ha0, hb0] at hf hs
    exact one_ne_zero (hf.trans hs.symm)
  apply (not_preserves_lines_frobeniusSecondAddEquiv h4).2.1
  refine ⟨a, b, c, hab, ?_⟩
  rw [hpar]
  ext p
  simp only [L₀, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [← hsymm_eq (φ q), φ.symm_apply_apply, sub_eq_zero.mpr hq]
  · intro hp
    refine ⟨φ.symm p, sub_eq_zero.mp ((hsymm_eq p).trans hp), φ.apply_symm_apply p⟩

/-- Projective points at infinity (`X_2 = 0`) of the three standard conics
(Section 5, line 353): `(1 : 0 : 0)` and `(0 : 1 : 0)` for `stdHyperbolaPoly`, `(0 : 1 : 0)`
uniquely (up to scaling) for `stdParabolaPoly`, and `(1 : δ : 0)` and `(δ : 1 : 0)` over
`K := AdjoinRoot (X ^ 2 + C γ * X + 1)` (`δ = AdjoinRoot.root _ ∉ Set.range (algebraMap F K)`)
for `stdEllipsePoly γ`. -/
theorem stdConic_points_at_infinity {F : Type*} [Field F] [CharP F 2] {γ : F}
    (hγ : Irreducible (Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1 : Polynomial F)) :
    let Hhom : MvPolynomial (Fin 3) F := X 0 * X 1 + X 2 ^ 2
    let Phom : MvPolynomial (Fin 3) F := X 1 * X 2 + X 0 ^ 2
    let Ehom : MvPolynomial (Fin 3) F := X 0 ^ 2 + C γ * X 0 * X 1 + X 1 ^ 2 + X 2 ^ 2
    let qf : Polynomial F := Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1
    let K := AdjoinRoot qf
    let δ : K := AdjoinRoot.root qf
    let EhomK : MvPolynomial (Fin 3) K := Ehom.map (algebraMap F K)
    (aeval ![(1 : F), 0, 0] Hhom = 0 ∧ aeval ![(0 : F), 1, 0] Hhom = 0 ∧
      (∀ x y : F, aeval ![x, y, 0] Hhom = 0 ↔ y = 0 ∨ x = 0) ∧
      (∀ x y : F, aeval ![x, y] (homogeneousComponent 2 (stdHyperbolaPoly F)) = 0 ↔
        y = 0 ∨ x = 0)) ∧
    (aeval ![(0 : F), 1, 0] Phom = 0 ∧
      (∀ x y : F, aeval ![x, y, 0] Phom = 0 ↔ x = 0) ∧
      (∀ x y : F, aeval ![x, y] (homogeneousComponent 2 (stdParabolaPoly F)) = 0 ↔ x = 0)) ∧
    ((∀ x y : F, aeval ![x, y, 0] Ehom = 0 → x = 0 ∧ y = 0) ∧
      (∀ x y : F, aeval ![x, y] (homogeneousComponent 2 (stdEllipsePoly γ)) = 0 →
        x = 0 ∧ y = 0) ∧
      δ ∉ Set.range (algebraMap F K) ∧ (1 : K) * 1 ≠ δ * δ ∧
      aeval ![(1 : K), δ, 0] EhomK = 0 ∧ aeval ![δ, (1 : K), 0] EhomK = 0 ∧
      (∀ x y : K, aeval ![x, y, 0] EhomK = 0 ↔ x = δ * y ∨ y = δ * x)) := by
  intro Hhom Phom Ehom qf K δ EhomK
  have hH_hom2 : homogeneousComponent 2 (stdHyperbolaPoly F) = X 0 * X 1 := by
    simpa using hom2_of_coeffs (by rw [stdHyperbolaPoly_def]; simp : stdHyperbolaPoly F =
      C (0 : F) * X 0 ^ 2 + C 1 * X 0 * X 1 + C 0 * X 1 ^ 2 + C 0 * X 0 + C 0 * X 1 + C 1)
  have hP_hom2 : homogeneousComponent 2 (stdParabolaPoly F) = X 0 ^ 2 := by
    simpa using hom2_of_coeffs (by rw [stdParabolaPoly_def]; simp [add_comm] :
      stdParabolaPoly F =
        C (1 : F) * X 0 ^ 2 + C 0 * X 0 * X 1 + C 0 * X 1 ^ 2 + C 0 * X 0 + C 1 * X 1 + C 0)
  have hE_hom2 : homogeneousComponent 2 (stdEllipsePoly γ) =
      X 0 ^ 2 + C γ * X 0 * X 1 + X 1 ^ 2 := by
    simpa using hom2_of_coeffs (by rw [stdEllipsePoly_def]; simp : stdEllipsePoly γ =
      C 1 * X 0 ^ 2 + C γ * X 0 * X 1 + C 1 * X 1 ^ 2 + C 0 * X 0 + C 0 * X 1 + C 1)
  refine ⟨⟨by simp [Hhom], by simp [Hhom], fun x y ↦ by simp [Hhom, mul_eq_zero, or_comm],
      fun x y ↦ by rw [hH_hom2]; simp [mul_eq_zero, or_comm]⟩,
    ⟨by simp [Phom], fun x y ↦ by simp [Phom], fun x y ↦ by rw [hP_hom2]; simp⟩, ?_⟩
  let _ : Fact (Irreducible qf) := ⟨hγ⟩
  let _ : CharP K 2 := charP_of_injective_algebraMap (algebraMap F K).injective 2
  have hδ_eq : δ ^ 2 + algebraMap F K γ * δ + 1 = 0 := by
    simpa [qf, δ] using (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self] : Polynomial.aeval δ qf =
      0)
  have hγ0 : γ ≠ 0 := fun h0 ↦ quad_ne_zero_of_irreducible hγ 1
    (by rw [h0]; simpa [zero_mul] using CharTwo.add_self_eq_zero (1 : F))
  have hδ0 : δ ≠ 0 := fun h0 ↦ by simp [h0] at hδ_eq
  have hδ_not_mem : δ ∉ Set.range (algebraMap F K) := fun ⟨a, ha⟩ ↦
    quad_ne_zero_of_irreducible hγ a ((algebraMap F K).injective (by
      rw [map_zero, map_add, map_add, map_pow, map_mul, map_one, ha]; exact hδ_eq))
  have hδ_sq_ne : (1 : K) * 1 ≠ δ * δ := fun h1 ↦ by
    have hδ2 : δ ^ 2 = 1 := by simpa [sq] using h1.symm
    rw [hδ2, add_comm 1 (algebraMap F K γ * δ), add_assoc, CharTwo.add_self_eq_zero, add_zero]
      at hδ_eq
    exact hδ0 ((mul_eq_zero.mp hδ_eq).resolve_left ((map_ne_zero (algebraMap F K)).mpr hγ0))
  have hEhomK_eval : ∀ x y : K,
      aeval ![x, y, 0] EhomK = x ^ 2 + algebraMap F K γ * x * y + y ^ 2 := fun x y ↦ by
    simp [EhomK, Ehom]
  have hδ_sq : δ ^ 2 + 1 = algebraMap F K γ * δ :=
    CharTwo.add_eq_zero.mp (by linear_combination hδ_eq)
  refine ⟨fun x y hxy ↦ by
      have hell := (isEllipsePoly_iff.mp (isEllipsePoly_stdEllipse hγ).1).2 x y
      rw [hE_hom2] at hell; exact hell (by simpa [Ehom] using hxy),
    (isEllipsePoly_iff.mp (isEllipsePoly_stdEllipse hγ).1).2, hδ_not_mem, hδ_sq_ne,
    by rw [hEhomK_eval]; linear_combination hδ_eq,
    by rw [hEhomK_eval]; linear_combination hδ_eq, fun x y ↦ ?_⟩
  rw [hEhomK_eval]
  have hfac : (x + δ * y) * (y + δ * x) = δ * (x ^ 2 + algebraMap F K γ * x * y + y ^ 2) := by
    calc (x + δ * y) * (y + δ * x)
        = δ * x ^ 2 + (δ ^ 2 + 1) * x * y + δ * y ^ 2 := by ring
      _ = δ * (x ^ 2 + algebraMap F K γ * x * y + y ^ 2) := by rw [hδ_sq]; ring
  have hmul0 : δ * (x ^ 2 + algebraMap F K γ * x * y + y ^ 2) = 0 ↔
      x ^ 2 + algebraMap F K γ * x * y + y ^ 2 = 0 :=
    ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left hδ0, fun h ↦ by rw [h, mul_zero]⟩
  rw [← hmul0, ← hfac, mul_eq_zero, CharTwo.add_eq_zero, CharTwo.add_eq_zero]

/-- Universal $q = 2$ counterexample to Lemma `lm:groups` (i) (`apn_sidon_dist5.tex:355-360`):
`stdHyperbolaPoly (ZMod 2)` is an affine hyperbola with nucleus `(0, 0)`, and every affine
subgroup `G` preserving `conicZeroSet (stdHyperbolaPoly (ZMod 2))` fixes `(1, 1) ≠ (0, 0)`. -/
theorem not_exists_subgroup_unique_fixedPoint_stdHyperbola_zmod2 :
    IsHyperbolaPoly (stdHyperbolaPoly (ZMod 2)) ∧
      ∀ G : Subgroup ((ZMod 2 × ZMod 2) ≃ᵃ[ZMod 2] (ZMod 2 × ZMod 2)),
        (∀ g ∈ G, ∀ p ∈ conicZeroSet (stdHyperbolaPoly (ZMod 2)),
          g p ∈ conicZeroSet (stdHyperbolaPoly (ZMod 2))) →
        (1, 1) ≠ conicNucleus (stdHyperbolaPoly (ZMod 2)) ∧
          ∀ g ∈ G, g (1, 1) = (1, 1) := by
  obtain ⟨hH, hZ, hN⟩ := isHyperbolaPoly_stdHyperbola (F := ZMod 2)
  refine ⟨hH, fun G hinv ↦ ⟨by rw [hN]; decide, fun g hg ↦ ?_⟩⟩
  have hg11 := hinv g hg (1, 1) (by rw [hZ, mem_hyperbolaSet_iff]; decide)
  rcases h : g (1, 1) with ⟨x, y⟩
  rw [h, hZ, mem_hyperbolaSet_iff] at hg11
  fin_cases x <;> fin_cases y <;> revert hg11 <;> decide

private lemma three_dvd_two_pow_sub_one_iff (m : ℕ) : 3 ∣ 2 ^ m - 1 ↔ Even m := by
  have hmod : ∀ k : ℕ, 2 ^ k % 3 = if Even k then 1 else 2 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      by_cases hk : Even k <;> simp [hk, Nat.even_add_one]
  have hge : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [Nat.dvd_iff_mod_eq_zero, show (2 ^ m - 1) % 3 = (2 ^ m % 3 + 2) % 3 by omega, hmod m]
  by_cases hm : Even m <;> simp [hm]

/-- Remark `rem:hyperbola` (`apn_sidon_dist5.tex:394-396`): for `F` of cardinality `2 ^ m`,
`3 ∣ (hyperbolaSet F).ncard` if and only if `Even m`. -/
theorem three_dvd_ncard_hyperbolaSet_iff_even {F : Type*} [Field F] [Finite F]
    {m : ℕ} (hcard : Nat.card F = 2 ^ m) :
    3 ∣ (hyperbolaSet F).ncard ↔ Even m := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [ncard_hyperbolaSet, ← Nat.card_eq_fintype_card, hcard]
  exact three_dvd_two_pow_sub_one_iff m

/-- Remark `rem:hyperbola` (`apn_sidon_dist5.tex:394-396`): over `F` of characteristic `2` with
`Nat.card F = 2 ^ m`, the AES inverse S-box `x ↦ x ^ (Fintype.card F - 2)` is APN if and only if
`Odd m`. -/
theorem isAPN_aesInv_iff_odd {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {m : ℕ} (hcard : Nat.card F = 2 ^ m) :
    Function.IsAPN (fun x : F ↦ x ^ (Fintype.card F - 2)) ↔ Odd m := by
  by_cases h3 : 3 ≤ Fintype.card F
  · rw [isAPN_iff_isSidonSet_functionGraph_field,
      ← insert_zero_hyperbolaSet_eq_functionGraph_aesInv h3,
      isSidonSet_insert_zero_hyperbolaSet_iff, three_dvd_ncard_hyperbolaSet_iff_even hcard,
      Nat.not_even_iff_odd]
  · have h2le : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have hcard2 : Fintype.card F = 2 := by omega
    have hm1 : m = 1 := by
      have hp : 2 ^ m = 2 ^ 1 := by
        calc 2 ^ m = Nat.card F := hcard.symm
          _ = Fintype.card F := Nat.card_eq_fintype_card
          _ = 2 ^ 1 := by rw [hcard2]; norm_num
      exact Nat.pow_right_injective (by decide : 1 < 2) hp
    have hapn : Function.IsAPN (fun x : F ↦ x ^ (Fintype.card F - 2)) := by
      rw [Function.isAPN_iff_forall_diffTableCount_le_two CharTwo.add_self_eq_zero
        CharTwo.add_self_eq_zero]
      intro a _ b
      exact (Function.diffTableCount_le_card _ a b).trans (by rw [Nat.card_eq_fintype_card, hcard2])
    rw [hm1]
    exact iff_of_true hapn (by decide)

/-! ### Remark `rem:ellipse` (c) and `(C4)`: binary Goppa codes and Sidon extensions -/

/-- Remark `rem:ellipse` (c) for even `m` (`m = 4, 6`): `(C4)` extends uniquely by
`conicNucleus (goppaConicPoly g)` to a complete Sidon set of cardinality `2 ^ m + 2`. -/
theorem goppaSidon_unique_extension_of_even {F : Type*} [Field F] [Finite F] [CharP F 2]
    {m : ℕ} (hcard : Nat.card F = 2 ^ m) (heven : Even m)
    {g : Polynomial F} (hirr : Irreducible g) (hdeg : g.natDegree = 2) :
    let S : Set (F × F) := insert (0, 0) (Set.range (goppaPoint g))
    let N : F × F := conicNucleus (goppaConicPoly g)
    IsCompleteSidonSet (insert N S) ∧ (insert N S).ncard = 2 ^ m + 2 ∧ N ∉ S ∧
      ∀ P ∉ insert N S, ¬ IsSidonSet (insert P S) := by
  intro S N
  obtain ⟨γ, hγ, φ, _, hN, himg, _⟩ :=
    exists_affineEquiv_ellipseSet (isEllipsePoly_goppaConicPoly hirr hdeg)
  rw [conicZeroSet_goppaConicPoly hirr hdeg] at himg
  have h00 : (0 : F × F) = (0, 0) := rfl
  have hN' : N = φ 0 := by simpa [N, h00] using hN.symm
  have hins : insert N S = φ '' insert (0 : F × F) (ellipseSet γ) := by
    rw [Set.image_insert_eq, ← hN', ← himg]
  obtain ⟨hcomp, hncard⟩ := isCompleteSidonSet_insert_zero_ellipseSet_of_even hcard heven hγ
  refine ⟨by rwa [hins, isCompleteSidonSet_image_affineEquiv_iff],
    by rwa [hins, Set.ncard_image_of_injective _ φ.injective], fun hmem ↦ ?_, fun P hP ↦ ?_⟩
  · change N ∈ insert (0, 0) (Set.range (goppaPoint g)) at hmem
    rw [himg, hN'] at hmem
    obtain ⟨q, hq, hq0⟩ := hmem
    have h0 : q = 0 := φ.injective hq0
    subst h0; simp [mem_ellipseSet_iff] at hq
  · let p := φ.symm P
    have hp : p ∉ insert (0 : F × F) (ellipseSet γ) := fun hm ↦
      hP (hins ▸ ⟨p, hm, φ.apply_symm_apply P⟩)
    have hinsP : insert P S = φ '' insert p (ellipseSet γ) := by
      rw [Set.image_insert_eq, ← himg, show φ p = P from φ.apply_symm_apply P]
    rw [hinsP, isSidonSet_image_affineEquiv_iff]; exact ellipseSet_not_isSidonSet_insert hγ hp

/-- Remark `rem:ellipse` (c) for odd `m` (`m = 5`): the binary Goppa Sidon set `(C4)` has size
`2 ^ m + 1` and is already a complete Sidon set. -/
theorem isCompleteSidonSet_goppaSidon_of_odd {F : Type*} [Field F] [Finite F] [CharP F 2]
    {m : ℕ} (hcard : Nat.card F = 2 ^ m) (hodd : Odd m)
    {g : Polynomial F} (hirr : Irreducible g) (hdeg : g.natDegree = 2) :
    IsCompleteSidonSet (insert (0, 0) (Set.range (goppaPoint g))) ∧
      (insert (0, 0) (Set.range (goppaPoint g))).ncard = 2 ^ m + 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨γ, hγ, _, himg, _⟩ := exists_affineEquiv_ellipseSet_goppa hirr hdeg
  exact ⟨by rw [himg, isCompleteSidonSet_image_affineEquiv_iff]
            exact isCompleteSidonSet_ellipseSet_of_odd hcard hodd hγ,
    by rw [ncard_goppaPointSet hirr hdeg, ← Nat.card_eq_fintype_card, hcard]⟩

private lemma trace_quadExt_add_frobenius {F : Type*} [Field F] [Fintype F] [CharP F 2] {γ : F}
    (hγ : Irreducible (Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1 : Polynomial F)) :
    let qf : Polynomial F := Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1
    let _ : Fact (Irreducible qf) := ⟨hγ⟩
    let K := AdjoinRoot qf
    ∀ z : K, algebraMap F K (Algebra.trace F K z) = z + z ^ Fintype.card F := by
  intro qf _ K z
  let _ : CharP K 2 := charP_of_injective_algebraMap (algebraMap F K).injective 2
  have hdeg : qf.natDegree = 2 := by dsimp only [qf]; compute_degree!
  have hmon : qf.Monic := by
    dsimp only [qf]; rw [add_assoc]; exact Polynomial.monic_X_pow_add (by compute_degree!)
  let pb := AdjoinRoot.powerBasis' hmon
  let b2 : Module.Basis (Fin 2) F K :=
    pb.basis.reindex (finCongr (by rw [AdjoinRoot.powerBasis'_dim, hdeg]))
  have htr1 : Algebra.trace F K 1 = 0 := by
    have h1 := Algebra.trace_algebraMap (R := F) (S := K) (1 : F)
    rw [map_one, pb.finrank, AdjoinRoot.powerBasis'_dim, hdeg, two_smul,
      CharTwo.add_self_eq_zero] at h1
    exact h1
  have htrδ : Algebra.trace F K (AdjoinRoot.root qf) = γ := by
    rw [Algebra.trace_eq_matrix_trace b2, Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag_apply, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    have hmul_apply : ∀ x y : K, Algebra.lmul F K x y = x * y := fun _ _ ↦ rfl
    rw [hmul_apply, hmul_apply]
    have hb0 : b2 0 = 1 := by simp [b2]
    have hb1 : b2 1 = AdjoinRoot.root qf := by simp [b2, pb, AdjoinRoot.powerBasis'_gen]
    rw [hb0, hb1, mul_one]
    have hc0 : b2.repr (AdjoinRoot.root qf) 0 = 0 := by
      have h0 : (0 : Fin 2) ≠ 1 := by decide
      rw [← hb1, b2.repr_self]
      exact Finsupp.single_eq_of_ne h0
    have hδ_eq : AdjoinRoot.root qf ^ 2 + algebraMap F K γ * AdjoinRoot.root qf + 1 = 0 := by
      have hroot : Polynomial.aeval (AdjoinRoot.root qf) qf = 0 := by
        rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
      rwa [map_add, map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
        map_one] at hroot
    have hsq : AdjoinRoot.root qf * AdjoinRoot.root qf = (1 : F) • b2 0 + γ • b2 1 := by
      rw [hb0, hb1, Algebra.smul_def, Algebra.smul_def, map_one, mul_one]
      have h0 : AdjoinRoot.root qf ^ 2 + (algebraMap F K γ * AdjoinRoot.root qf + 1) = 0 := by
        simpa [add_assoc] using hδ_eq
      calc AdjoinRoot.root qf * AdjoinRoot.root qf = AdjoinRoot.root qf ^ 2 := (sq _).symm
        _ = algebraMap F K γ * AdjoinRoot.root qf + 1 := CharTwo.add_eq_zero.mp h0
        _ = 1 + algebraMap F K γ * AdjoinRoot.root qf := add_comm _ _
    have hc1 : b2.repr (AdjoinRoot.root qf * AdjoinRoot.root qf) 1 = γ := by
      rw [hsq, map_add, map_smul, map_smul, b2.repr_self, b2.repr_self]; simp
    rw [hc0, hc1, zero_add]
  have hcard_even : ∃ k : ℕ, Fintype.card F = 2 ^ k := by
    obtain ⟨k, _, hk⟩ := FiniteField.card F 2; exact ⟨k, hk⟩
  obtain ⟨k, hk⟩ := hcard_even
  have hadd_pow : ∀ u v : K, (u + v) ^ Fintype.card F = u ^ Fintype.card F + v ^ Fintype.card F :=
    fun u v ↦ by rw [hk]; exact add_pow_expChar_pow u v 2 k
  have hsmul_pow : ∀ (r : F) (u : K), (r • u) ^ Fintype.card F = r • (u ^ Fintype.card F) :=
    fun r u ↦ by
      rw [Algebra.smul_def, mul_pow, ← map_pow, FiniteField.pow_card, ← Algebra.smul_def]
  let f : K →ₗ[F] K := (Algebra.linearMap F K).comp (Algebra.trace F K)
  let g : K →ₗ[F] K :=
    { toFun := fun u ↦ u + u ^ Fintype.card F
      map_add' := fun u v ↦ by rw [hadd_pow]; abel
      map_smul' := fun r u ↦ by simp only [RingHom.id_apply, smul_add, hsmul_pow] }
  change f z = g z
  suffices hfg : f = g by rw [hfg]
  apply b2.ext
  intro i
  have hb0 : b2 0 = 1 := by simp [b2]
  have hb1 : b2 1 = AdjoinRoot.root qf := by simp [b2, pb, AdjoinRoot.powerBasis'_gen]
  fin_cases i
  · change f (b2 0) = g (b2 0)
    rw [hb0]
    simp only [f, g, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, htr1, map_zero,
      one_pow, CharTwo.add_self_eq_zero]
  · change f (b2 1) = g (b2 1)
    rw [hb1]
    simp only [f, g, LinearMap.comp_apply, Algebra.linearMap_apply, LinearMap.coe_mk,
      AddHom.coe_mk, htrδ]
    have hδq : AdjoinRoot.root qf ^ Fintype.card F = AdjoinRoot.root qf + algebraMap F K γ := by
      have hroot : Polynomial.aeval (AdjoinRoot.root qf) qf = 0 := by
        rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
      have hδ_eq : AdjoinRoot.root qf ^ 2 + algebraMap F K γ * AdjoinRoot.root qf + 1 = 0 := by
        rwa [map_add, map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
          map_one] at hroot
      have hδq_root : (AdjoinRoot.root qf ^ Fintype.card F) ^ 2 +
          algebraMap F K γ * (AdjoinRoot.root qf ^ Fintype.card F) + 1 = 0 := by
        have hpow := congrArg (· ^ Fintype.card F) hδ_eq
        rw [zero_pow (by positivity), hadd_pow, hadd_pow, mul_pow, ← pow_mul,
          mul_comm 2 (Fintype.card F), pow_mul, ← map_pow, FiniteField.pow_card, one_pow] at hpow
        exact hpow
      have hdiff : (AdjoinRoot.root qf ^ Fintype.card F + AdjoinRoot.root qf) *
          (AdjoinRoot.root qf ^ Fintype.card F + (AdjoinRoot.root qf + algebraMap F K γ)) = 0 := by
        have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
        have hid : (AdjoinRoot.root qf ^ Fintype.card F + AdjoinRoot.root qf) *
            (AdjoinRoot.root qf ^ Fintype.card F + (AdjoinRoot.root qf + algebraMap F K γ)) =
            ((AdjoinRoot.root qf ^ Fintype.card F) ^ 2 +
              algebraMap F K γ * (AdjoinRoot.root qf ^ Fintype.card F) + 1) +
            (AdjoinRoot.root qf ^ 2 + algebraMap F K γ * AdjoinRoot.root qf + 1) +
            (2 : K) * (AdjoinRoot.root qf ^ Fintype.card F * AdjoinRoot.root qf - 1) := by
          linear_combination
        rw [hid, hδq_root, hδ_eq, h2, zero_mul, zero_add, zero_add]
      rcases mul_eq_zero.mp hdiff with hfix | hsum
      · exfalso
        have hfix' : AdjoinRoot.root qf ^ Fintype.card F = AdjoinRoot.root qf :=
          CharTwo.add_eq_zero.mp hfix
        have hmem : ∀ a : F, (Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial K).IsRoot
            (algebraMap F K a) := fun a ↦ by
          simp [Polynomial.IsRoot.def, ← map_pow, FiniteField.pow_card]
        have hdvd : (∏ a : F, (Polynomial.X - Polynomial.C (algebraMap F K a))) ∣
            (Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial K) :=
          Finset.prod_dvd_of_coprime
            (fun a _ b _ hab ↦ Polynomial.pairwise_coprime_X_sub_C
              (algebraMap F K).injective hab)
            (fun a _ ↦ Polynomial.dvd_iff_isRoot.mpr (hmem a))
        have hdeg_prod : (∏ a : F, (Polynomial.X - Polynomial.C (algebraMap F K a))).natDegree =
            Fintype.card F := by
          rw [Polynomial.natDegree_prod _ _ fun _ _ ↦ Polynomial.X_sub_C_ne_zero _]; simp
        have hcard1 : 1 < Fintype.card F := Fintype.one_lt_card
        have hne_sub : (Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial K) ≠ 0 := by
          intro h0
          have hc0 : (Polynomial.X ^ Fintype.card F : Polynomial K).coeff 1 -
              (Polynomial.X : Polynomial K).coeff 1 = 0 := by
            simpa using congrArg (fun p : Polynomial K ↦ p.coeff 1) h0
          rw [Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hcard1.ne),
            Polynomial.coeff_X_one, zero_sub, neg_eq_zero] at hc0
          exact one_ne_zero hc0
        have hdeg_sub : (Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial K).natDegree =
            Fintype.card F := by
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
            (by rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]; exact hcard1),
            Polynomial.natDegree_X_pow]
        rcases hdvd with ⟨q₀, hq₀⟩
        have hq₀0 : q₀ ≠ 0 := fun h0 ↦ hne_sub (by rw [hq₀, h0, mul_zero])
        have hprod0 : (∏ a : F, (Polynomial.X - Polynomial.C (algebraMap F K a))) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
        have hdeg_q₀ : q₀.natDegree = 0 := by
          have hs := congrArg Polynomial.natDegree hq₀
          rw [Polynomial.natDegree_mul hprod0 hq₀0, hdeg_prod, hdeg_sub] at hs; omega
        obtain ⟨c₀, rfl⟩ := Polynomial.natDegree_eq_zero.mp hdeg_q₀
        have hc₀0 : c₀ ≠ 0 := fun h0 ↦ hne_sub (by rw [hq₀, h0, map_zero, mul_zero])
        have hev0 : Polynomial.eval (AdjoinRoot.root qf)
            (∏ a : F, (Polynomial.X - Polynomial.C (algebraMap F K a))) = 0 := by
          have h1 : Polynomial.eval (AdjoinRoot.root qf)
              (Polynomial.X ^ Fintype.card F - Polynomial.X : Polynomial K) = 0 := by
            simp [hfix']
          rw [hq₀, Polynomial.eval_mul, Polynomial.eval_C] at h1
          exact (mul_eq_zero.mp h1).resolve_right hc₀0
        rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hev0
        obtain ⟨a, -, ha⟩ := hev0
        have hδa : AdjoinRoot.root qf = algebraMap F K a := sub_eq_zero.mp (by simpa using ha)
        have ha_root : a ^ 2 + γ * a + 1 = 0 := (algebraMap F K).injective (by
          rw [map_zero, map_add, map_add, map_pow, map_mul, map_one, ← hδa]; exact hδ_eq)
        exact quad_ne_zero_of_irreducible hγ a ha_root
      · exact CharTwo.add_eq_zero.mp hsum
    rw [hδq, add_comm (AdjoinRoot.root qf) (algebraMap F K γ)]
    calc algebraMap F K γ = 0 + algebraMap F K γ := (zero_add _).symm
      _ = (AdjoinRoot.root qf + AdjoinRoot.root qf) + algebraMap F K γ := by
          rw [CharTwo.add_self_eq_zero]
      _ = AdjoinRoot.root qf + (AdjoinRoot.root qf + algebraMap F K γ) := add_assoc _ _ _
      _ = AdjoinRoot.root qf + (algebraMap F K γ + AdjoinRoot.root qf) := by
          rw [add_comm (AdjoinRoot.root qf) (algebraMap F K γ)]

private lemma not_exists_addMap_const_on_carletMesnagerSet
    {F : Type*} [Field F] [Fintype F] [CharP F 2] {γ : F}
    (hγ : Irreducible (Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1 : Polynomial F))
    (ψFun : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1 : Polynomial F) →
      ZMod 2)
    (hadd : ∀ x y, ψFun (x + y) = ψFun x + ψFun y)
    (hne : ∃ z, ψFun z ≠ 0)
    (a : ZMod 2)
    (hconst : ∀ u ∈ carletMesnagerSet F hγ, ψFun u = a) :
    False := by
  classical
  let qf : Polynomial F := Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1
  let _ : Fact (Irreducible qf) := ⟨hγ⟩
  let K := AdjoinRoot qf
  let _ : Fintype K := Fintype.ofEquiv (F × F) (ellipseQuadEquiv γ).toEquiv
  let _ : Finite K := inferInstance
  let _ : CharP K 2 := charP_of_injective_algebraMap (algebraMap F K).injective 2
  let _ : Algebra (ZMod 2) F := ZMod.algebra F 2
  have hψ0 : ψFun 0 = 0 := by
    have h := hadd 0 0
    rw [add_zero] at h
    rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) (ψFun 0) with h0 | h1
    · exact h0
    · exfalso; revert h; rw [h1]; decide
  let ψ : K →ₗ[ZMod 2] ZMod 2 :=
    { toFun := ψFun
      map_add' := hadd
      map_smul' := fun r x ↦ by
        rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) r with rfl | rfl
        · rw [zero_smul, RingHom.id_apply, zero_smul, hψ0]
        · rw [one_smul, RingHom.id_apply, one_smul] }
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ by
    obtain ⟨z, hz⟩ := hne
    exact hz (DFunLike.congr_fun h0 z)
  have hndK : (Algebra.traceForm (ZMod 2) K).Nondegenerate :=
    traceForm_nondegenerate (ZMod 2) K
  let c : K := ((Algebra.traceForm (ZMod 2) K).toDual hndK).symm ψ
  have hc_ne : c ≠ 0 := fun hc0 ↦ hψ_ne (LinearMap.ext fun z ↦ by
    have hz : Algebra.traceForm (ZMod 2) K c z = ψ z :=
      LinearMap.BilinForm.apply_toDual_symm_apply (B := Algebra.traceForm (ZMod 2) K)
        (hB := hndK) ψ z
    rw [← hz, hc0, map_zero, LinearMap.zero_apply])
  have hψ_trace : ∀ z : K, ψ z = Algebra.trace (ZMod 2) K (c * z) := fun z ↦ by
    have hz : Algebra.traceForm (ZMod 2) K c z = ψ z :=
      LinearMap.BilinForm.apply_toDual_symm_apply (B := Algebra.traceForm (ZMod 2) K)
        (hB := hndK) ψ z
    rw [← hz, Algebra.traceForm_apply]
  have htr_tower : ∀ z : K,
      Algebra.trace (ZMod 2) K z = Algebra.trace (ZMod 2) F (Algebra.trace F K z) := fun z ↦ by
    have hcomp := Algebra.trace_comp_trace (R := ZMod 2) (S := F) (T := K)
    exact (DFunLike.congr_fun hcomp z).symm
  let q : ℕ := Fintype.card F
  have htr_poly : ∀ u ∈ carletMesnagerSet F hγ,
      (Polynomial.C c * Polynomial.X ^ 2 +
        Polynomial.C (algebraMap F K (Algebra.trace F K (c * u))) * Polynomial.X +
        Polynomial.C (c ^ q) : Polynomial K).IsRoot u := fun u hu ↦ by
    rw [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, trace_quadExt_add_frobenius hγ]
    have hu1 : u ^ (q + 1) = 1 := hu
    have hu_pow : u ^ q * u = 1 := by simpa [q, pow_succ] using hu1
    have hmul_pow : (c * u) ^ q = c ^ q * u ^ q := mul_pow c u q
    calc c * u ^ 2 + (c * u + (c * u) ^ q) * u + c ^ q
        = c * u ^ 2 + (c * u + c ^ q * u ^ q) * u + c ^ q := by rw [hmul_pow]
      _ = (c * u ^ 2 + c * u ^ 2) + (c ^ q * (u ^ q * u) + c ^ q) := by ring
      _ = 0 + (c ^ q * 1 + c ^ q) := by
          rw [CharTwo.add_self_eq_zero, hu_pow]
      _ = 0 := by rw [mul_one, CharTwo.add_self_eq_zero, add_zero]
  let P (y : F) : Polynomial K :=
    Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C (algebraMap F K y) * Polynomial.X +
      Polynomial.C (c ^ q)
  have hP_ne : ∀ y : F, P y ≠ 0 := fun y h0 ↦ by
    have hc2 : (P y).coeff 2 = 0 := by rw [h0, Polynomial.coeff_zero]
    have hdeg2 : (Polynomial.C (algebraMap F K y) * Polynomial.X +
        Polynomial.C (c ^ q) : Polynomial K).natDegree < 2 := by
      compute_degree!
    have hc_eq : (P y).coeff 2 = c := by
      dsimp only [P]
      rw [add_assoc, Polynomial.coeff_add,
        Polynomial.coeff_eq_zero_of_natDegree_lt hdeg2, add_zero]
      simp
    exact hc_ne (hc_eq.symm.trans hc2)
  have hP_deg : ∀ y : F, (P y).natDegree ≤ 2 := fun y ↦ by dsimp only [P]; compute_degree!
  let Y : Finset F := Finset.univ.filter fun y : F ↦ Algebra.trace (ZMod 2) F y = a
  have hndF : (Algebra.traceForm (ZMod 2) F).Nondegenerate :=
    traceForm_nondegenerate (ZMod 2) F
  have htrF_ne : Algebra.trace (ZMod 2) F ≠ 0 := by
    intro h0
    have hker : (1 : F) ∈ LinearMap.ker (Algebra.traceForm (ZMod 2) F) := by
      rw [LinearMap.mem_ker]
      ext x
      simp [Algebra.traceForm_apply, h0]
    rw [hndF.ker_eq_bot, Submodule.mem_bot] at hker
    exact one_ne_zero hker
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : F, Algebra.trace (ZMod 2) F y₀ ≠ 0 := by
    by_contra! hall; exact htrF_ne (LinearMap.ext hall)
  have hy₀1 : Algebra.trace (ZMod 2) F y₀ = 1 := by
    rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) (Algebra.trace (ZMod 2) F y₀) with h0 | h1
    · exact (hy₀ h0).elim
    · exact h1
  let Y' : Finset F := Finset.univ.filter fun y : F ↦ Algebra.trace (ZMod 2) F y = a + 1
  have hY_card : Y.card = Y'.card := by
    refine Finset.card_bij (fun y _ ↦ y + y₀) (fun y hy ↦ ?_) (fun y₁ _ y₂ _ h ↦ add_right_cancel h)
      (fun y hy ↦ ⟨y + y₀, ?_, by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]⟩)
    · simp only [Y, Y', Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [map_add, hy, hy₀1]
    · simp only [Y, Y', Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [map_add, hy, hy₀1, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hdisj : Disjoint Y Y' := Finset.disjoint_filter.mpr fun y _ ha0 ha1 ↦ by
    rw [ha0] at ha1
    have h10 : (1 : ZMod 2) = 0 := by simpa using congrArg (· - a) ha1.symm
    exact one_ne_zero h10
  have hunion : Y ∪ Y' = Finset.univ := by
    ext y
    simp only [Y, Y', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) (Algebra.trace (ZMod 2) F y) with h | h <;>
      rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) a with ha | ha <;>
      rw [h, ha] <;> decide
  have hY_le : 2 * Y.card = q := by
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, ← hY_card, ← two_mul] at hsum
    exact hsum.symm
  let Ufin : Finset K := (carletMesnagerSet F hγ).toFinite.toFinset
  have hU_sub : Ufin ⊆ Y.biUnion (fun y ↦ (P y).roots.toFinset) := fun u hu ↦ by
    have hu_mem : u ∈ carletMesnagerSet F hγ := (Set.Finite.mem_toFinset _).mp hu
    refine Finset.mem_biUnion.mpr ⟨Algebra.trace F K (c * u), ?_, ?_⟩
    · simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and]
      have hψu : ψ u = ψFun u := rfl
      rw [← htr_tower (c * u), ← hψ_trace u, hψu, hconst u hu_mem]
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots (hP_ne _)]
      exact htr_poly u hu_mem
  have hU_card : Ufin.card ≤ q := calc
    Ufin.card ≤ (Y.biUnion fun y ↦ (P y).roots.toFinset).card := Finset.card_le_card hU_sub
    _ ≤ ∑ y ∈ Y, (P y).roots.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ Y, 2 := Finset.sum_le_sum fun y _ ↦
        (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' (P y)).trans (hP_deg y))
    _ = 2 * Y.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = q := hY_le
  have hU_eq : Ufin.card = q + 1 := by
    rw [← Set.ncard_eq_toFinset_card (carletMesnagerSet F hγ) (carletMesnagerSet F hγ).toFinite]
    exact (isSidonSet_carletMesnagerSet_and_ncard hγ).2
  omega

private lemma span_goppaPointSet_eq_top {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Module (ZMod 2) (F × F)] {g : Polynomial F} (hirr : Irreducible g) (hdeg : g.natDegree = 2) :
    Submodule.span (ZMod 2) (insert (0, 0) (Set.range (goppaPoint g))) = ⊤ := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let S : Set (F × F) := insert (0, 0) (Set.range (goppaPoint g))
  let M : Submodule (ZMod 2) (F × F) := Submodule.span (ZMod 2) S
  change M = ⊤
  by_contra hne_top
  have hnt : Nontrivial ((F × F) ⧸ M) := Submodule.Quotient.nontrivial_iff.mpr hne_top
  obtain ⟨ω₀, hω₀⟩ : ∃ ω₀ : Module.Dual (ZMod 2) ((F × F) ⧸ M), ω₀ ≠ 0 := by
    let bQ := Module.Basis.ofVectorSpace (ZMod 2) ((F × F) ⧸ M)
    obtain ⟨v, hv⟩ := exists_ne (0 : (F × F) ⧸ M)
    have hrepr : bQ.repr v ≠ 0 := fun h0 ↦ hv (bQ.repr.injective (h0.trans (map_zero bQ.repr).symm))
    have hex : ∃ i, bQ.repr v i ≠ 0 := by
      by_contra hall; push Not at hall; exact hrepr (Finsupp.ext hall)
    rcases hex with ⟨i, hi⟩
    exact ⟨bQ.coord i, fun hcoord ↦ hi (DFunLike.congr_fun hcoord v)⟩
  let ω : Module.Dual (ZMod 2) (F × F) := ω₀.comp (Submodule.mkQ M)
  have hω_ne : ω ≠ 0 := fun h0 ↦ hω₀ (LinearMap.ext fun q ↦ by
    obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective M q
    exact DFunLike.congr_fun h0 p)
  have hω_zero : ∀ p ∈ S, ω p = 0 := fun p hp ↦ by
    have hmk : Submodule.mkQ M p = 0 :=
      (Submodule.Quotient.mk_eq_zero M).mpr (Submodule.subset_span hp)
    simp [ω, hmk]
  obtain ⟨γ, hγ, φ, himg, _⟩ := exists_affineEquiv_ellipseSet_goppa hirr hdeg
  let eQ := ellipseQuadEquiv γ
  let eAdd : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1 : Polynomial F) ≃+
      (F × F) := eQ.symm.toAddEquiv.trans φ.linear.toAddEquiv
  let ψFun : AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1 : Polynomial F) →
      ZMod 2 := fun z ↦ ω (eAdd z)
  have hadd : ∀ x y, ψFun (x + y) = ψFun x + ψFun y := fun x y ↦ by
    simp [ψFun, map_add]
  have hne : ∃ z, ψFun z ≠ 0 := by
    by_contra! hall
    exact hω_ne (LinearMap.ext fun p ↦ by
      have h1 := hall (eAdd.symm p)
      simpa [ψFun] using h1)
  let a : ZMod 2 := ω (φ 0)
  have hconst : ∀ u ∈ carletMesnagerSet F hγ, ψFun u = a := fun u hu ↦ by
    rw [carletMesnagerSet_eq_image_ellipseSet hγ] at hu
    obtain ⟨p, hp, rfl⟩ := hu
    have hφ_in : φ p ∈ S := by
      change φ p ∈ insert (0, 0) (Set.range (goppaPoint g))
      rw [himg]
      exact Set.mem_image_of_mem φ hp
    have h0 : ω (φ p) = 0 := hω_zero (φ p) hφ_in
    have hmap : φ p = φ.linear p + φ 0 := by simpa [vadd_eq_add] using φ.map_vadd 0 p
    have heAdd : eAdd (eQ p) = φ.linear p := by simp [eAdd, eQ]
    have hψ_eq : ψFun (eQ p) = ω (φ.linear p) := by simp [ψFun, heAdd]
    rw [hmap, map_add, ← hψ_eq] at h0
    have h2 : ψFun (eQ p) + a = 0 := h0
    calc ψFun (eQ p) = ψFun (eQ p) + (a + a) := by rw [CharTwo.add_self_eq_zero, add_zero]
      _ = (ψFun (eQ p) + a) + a := (add_assoc _ _ _).symm
      _ = a := by rw [h2, zero_add]
  exact not_exists_addMap_const_on_carletMesnagerSet hγ ψFun hadd hne a hconst

/-- `(C4)` & Remark `rem:goppa` (`apn_sidon_dist5.tex:277-284`): binary Goppa code `sidonCode b e`
of length `Fintype.card F = 2 ^ m` associated to an irreducible quadratic `g ∈ F[X]` over
`F` (`|F| = 2 ^ m`), with $\mathbb{F}_2$-dimension `= 2 ^ m - 2 * m` for all `m` and minimum
Hamming distance `≥ 5` when nontrivial. -/
theorem goppaSidonCode_params {F : Type*} [Field F] [Fintype F] [CharP F 2]
    [Module (ZMod 2) (F × F)] {m : ℕ} (hcard : Nat.card F = 2 ^ m)
    {g : Polynomial F} (hirr : Irreducible g) (hdeg : g.natDegree = 2)
    {ρ : Type*} (b : Module.Basis ρ (ZMod 2) (F × F))
    (e : F ≃ ↑((insert (0, 0) (Set.range (goppaPoint g))) \ {(0, 0)})) :
    Fintype.card F = 2 ^ m ∧
      Module.finrank (ZMod 2) (sidonCode b e) = 2 ^ m - 2 * m ∧
      (sidonCode b e ≠ ⊥ → 5 ≤ (sidonCode b e : Set (F → ZMod 2)).hammingMinDist) := by
  have hcardF : Fintype.card F = 2 ^ m := by rw [← Nat.card_eq_fintype_card, hcard]
  have hcard_prod : Fintype.card (F × F) = 2 ^ (2 * m) := by
    rw [Fintype.card_prod, hcardF, two_mul, pow_add]
  have hmod_card : Fintype.card (F × F) = 2 ^ Module.finrank (ZMod 2) (F × F) := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := F × F)
  have hfin_prod : Module.finrank (ZMod 2) (F × F) = 2 * m :=
    Nat.pow_right_injective (by decide : 1 < 2) (hmod_card.symm.trans hcard_prod)
  refine ⟨hcardF, ?_, fun hne ↦ ?_⟩
  · let S : Set (F × F) := insert (0, 0) (Set.range (goppaPoint g))
    have hspanS : Submodule.span (ZMod 2) S = ⊤ := span_goppaPointSet_eq_top hirr hdeg
    have h00 : (0 : F × F) = (0, 0) := Prod.ext rfl rfl
    have hS_eq : insert (0 : F × F) (S \ {((0 : F), (0 : F))}) = S := by
      rw [h00, Set.insert_sdiff_singleton, Set.insert_eq_of_mem (Set.mem_insert _ _)]
    rw [finrank_sidonCode_eq_of_span_eq_top b e
      (by rw [← Submodule.span_insert_zero, hS_eq, hspanS]), hcardF, hfin_prod]
  · obtain ⟨_, _, _, _, hsidon⟩ := exists_affineEquiv_ellipseSet_goppa hirr hdeg
    exact five_le_hammingMinDist_sidonCode b hsidon (Set.mem_insert _ _) e hne

private lemma two_mul_lt_two_pow_of_three_le : ∀ m : ℕ, 3 ≤ m → 2 * m < 2 ^ m
  | 3, _ => by decide
  | m + 4, _ => by
      have ih := two_mul_lt_two_pow_of_three_le (m + 3) (by omega)
      rw [pow_succ']
      omega

/-- For `3 ≤ m` (`q = 2 ^ m ≥ 8`), the binary Goppa code `sidonCode b e` has positive
$\mathbb{F}_2$-dimension `2 ^ m - 2 * m > 0`, hence is nontrivial (`sidonCode b e ≠ ⊥`). -/
theorem ne_bot_sidonCode_goppa_of_three_le {F : Type*} [Field F] [Fintype F] [CharP F 2]
    [Module (ZMod 2) (F × F)] {m : ℕ} (hm3 : 3 ≤ m) (hcard : Nat.card F = 2 ^ m)
    {g : Polynomial F} (hirr : Irreducible g) (hdeg : g.natDegree = 2)
    {ρ : Type*} (b : Module.Basis ρ (ZMod 2) (F × F))
    (e : F ≃ ↑((insert (0, 0) (Set.range (goppaPoint g))) \ {(0, 0)})) :
    sidonCode b e ≠ ⊥ := by
  intro hbot
  have hdim := (goppaSidonCode_params hcard hirr hdeg b e).2.1
  rw [hbot, finrank_bot] at hdim
  have hlt := two_mul_lt_two_pow_of_three_le m hm3
  omega

/-- Parity-check membership characterization for `sidonCode b e` (`rem:goppa`, line 281):
`x ∈ sidonCode b e` if and only if both coordinate sums of `(e i).1` vanish over `F`. -/
theorem mem_sidonCode_goppaPoint_iff {F : Type*} [Field F]
    [Module (ZMod 2) (F × F)] {g : Polynomial F} {ρ ι : Type*} [Fintype ι]
    (b : Module.Basis ρ (ZMod 2) (F × F))
    (e : ι ≃ ↑((insert (0, 0) (Set.range (goppaPoint g))) \ {(0, 0)}))
    (x : ι → ZMod 2) :
    x ∈ sidonCode b e ↔
      (∑ i : ι, (if x i = 0 then (0 : F) else 1) * (e i).1.1 = 0 ∧
       ∑ i : ι, (if x i = 0 then (0 : F) else 1) * (e i).1.2 = 0) := by
  rw [mem_sidonCode_iff, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.fst_zero, Prod.snd_zero]
  simp only [show ∀ (r : ZMod 2) (p : F × F),
      (r • p).1 = (if r = 0 then (0 : F) else 1) * p.1 from fun r p ↦ by
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) r with rfl | rfl <;> simp,
    show ∀ (r : ZMod 2) (p : F × F),
      (r • p).2 = (if r = 0 then (0 : F) else 1) * p.2 from fun r p ↦ by
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) r with rfl | rfl <;> simp]

/-- Explicit `t^k / g(t)` (`k = 0, 1`) parity-check evaluation for `sidonCode b e` when
`(e i).1 = goppaPoint g (L i)` (`rem:goppa`, line 281). -/
theorem mem_sidonCode_goppaPoint_eval_iff {F : Type*} [Field F]
    [Module (ZMod 2) (F × F)] {g : Polynomial F} {ρ ι : Type*} [Fintype ι]
    (b : Module.Basis ρ (ZMod 2) (F × F))
    (e : ι ≃ ↑((insert (0, 0) (Set.range (goppaPoint g))) \ {(0, 0)}))
    (L : ι → F) (heL : ∀ i : ι, (e i).1 = goppaPoint g (L i)) (x : ι → ZMod 2) :
    x ∈ sidonCode b e ↔
      (∑ i : ι, (if x i = 0 then (0 : F) else 1) * (1 / g.eval (L i)) = 0 ∧
       ∑ i : ι, (if x i = 0 then (0 : F) else 1) * (L i / g.eval (L i)) = 0) := by
  rw [mem_sidonCode_goppaPoint_iff]
  have h1 : ∀ i : ι, (e i).1.1 = 1 / g.eval (L i) := fun i ↦ by
    rw [heL i, goppaPoint_def]
  have h2 : ∀ i : ι, (e i).1.2 = L i / g.eval (L i) := fun i ↦ by
    rw [heL i, goppaPoint_def]
  simp_rw [h1, h2]

private lemma irreducible_quad_of_no_root {F : Type*} [Field F]
    {g : Polynomial F} (hdeg : g.natDegree = 2) (hno_root : ∀ t : F, g.eval t ≠ 0) :
    Irreducible g := by
  have hg0 : g ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  refine irreducible_iff.mpr ⟨fun hu ↦ by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun r s hrs ↦ ?_⟩
  have hr0 : r ≠ 0 := fun h0 ↦ hg0 (by rw [hrs, h0, zero_mul])
  have hs0 : s ≠ 0 := fun h0 ↦ hg0 (by rw [hrs, h0, mul_zero])
  have hsum : r.natDegree + s.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul hr0 hs0, ← hrs, hdeg]
  by_cases hr0d : r.natDegree = 0
  · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hr0d
    exact Or.inl (Polynomial.isUnit_C.mpr (Ne.isUnit fun h0 ↦ hr0 (by simp [h0])))
  · by_cases hs0d : s.natDegree = 0
    · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hs0d
      exact Or.inr (Polynomial.isUnit_C.mpr (Ne.isUnit fun h0 ↦ hs0 (by simp [h0])))
    · obtain ⟨t, ht⟩ := Polynomial.exists_root_of_degree_eq_one
        (by rw [Polynomial.degree_eq_natDegree hr0, show r.natDegree = 1 by omega]; simp)
      exact (hno_root t (by
        simpa [Polynomial.IsRoot.def.mp ht] using congrArg (Polynomial.eval t) hrs)).elim

private lemma exists_goppaSidon_unique_extension_of_even_card
    {F : Type*} [Field F] [Finite F] [CharP F 2]
    {m : ℕ} (hcard : Nat.card F = 2 ^ m) (heven : Even m) :
    ∃ g : Polynomial F,
      Irreducible g ∧ g.natDegree = 2 ∧
      let S : Set (F × F) := insert (0, 0) (Set.range (goppaPoint g))
      let N : F × F := conicNucleus (goppaConicPoly g)
      IsCompleteSidonSet (insert N S) ∧ (insert N S).ncard = 2 ^ m + 2 ∧ N ∉ S ∧
        ∀ P ∉ insert N S, ¬ IsSidonSet (insert P S) := by
  let f : F → F := fun t ↦ t ^ 2 + t
  have hnot_inj : ¬ Function.Injective f := fun hinj ↦ one_ne_zero (hinj (by
    dsimp only [f]; rw [one_pow, zero_pow (by decide : 2 ≠ 0), add_zero, CharTwo.add_self_eq_zero]))
  obtain ⟨a, ha⟩ : ∃ a : F, ∀ t : F, f t ≠ a := by
    by_contra! hsurj; exact hnot_inj (Finite.injective_iff_surjective.mpr hsurj)
  have ha0 : a ≠ 0 := fun h ↦ ha 0 (by simp [f, h])
  obtain ⟨b, hb2⟩ := Finite.surjective_of_injective (RingHom.injective (frobenius F 2)) a
  change b ^ 2 = a at hb2
  have hb0 : b ≠ 0 := fun h ↦ ha0 (by rw [← hb2, h, zero_pow (by decide)])
  let γ : F := b⁻¹
  let g : Polynomial F := Polynomial.X ^ 2 + Polynomial.C γ * Polynomial.X + 1
  have hdeg : g.natDegree = 2 := by dsimp only [g]; compute_degree!
  have hirr : Irreducible g := irreducible_quad_of_no_root hdeg fun t ht ↦ ha (t / γ) (by
    dsimp only [f]
    have htev : t ^ 2 + γ * t + 1 = 0 := by simpa [g] using ht
    have hid : (t / γ) ^ 2 + (t / γ) + γ⁻¹ ^ 2 = (t ^ 2 + γ * t + 1) / γ ^ 2 := by
      field_simp [inv_ne_zero hb0]
    rw [htev, zero_div] at hid
    rw [CharTwo.add_eq_zero.mp hid, show γ⁻¹ = b from inv_inv b, hb2])
  exact ⟨g, hirr, hdeg, goppaSidon_unique_extension_of_even hcard heven hirr hdeg⟩

private lemma exists_irreducible_quad_fin32 :
    ∃ g : Polynomial (GaloisField 2 5), Irreducible g ∧ g.natDegree = 2 := by
  classical
  let _ : Fintype (GaloisField 2 5) := Fintype.ofFinite (GaloisField 2 5)
  set g : Polynomial (GaloisField 2 5) := Polynomial.X ^ 2 + Polynomial.X + 1
  have hdeg : g.natDegree = 2 := by dsimp only [g]; compute_degree!
  have hcard : Nat.card (GaloisField 2 5) = 2 ^ 5 := GaloisField.card 2 5 (by decide)
  refine ⟨g, irreducible_quad_of_no_root hdeg fun t ht ↦ ?_, hdeg⟩
  have htev : t ^ 2 + t + 1 = 0 := by simpa [g] using ht
  have ht0 : t ≠ 0 := fun h0 ↦ by simp [h0] at htev
  have ht1 : t ≠ 1 := fun h1 ↦ by simp [h1, CharTwo.add_self_eq_zero] at htev
  let u : (GaloisField 2 5)ˣ := Units.mk0 t ht0
  have hdvd := orderOf_dvd_iff_pow_eq_one.mpr
    (Units.ext (by simpa [u] using sub_eq_zero.mp (by linear_combination (t - 1) * htev)) :
      u ^ 3 = 1)
  have hne1 : orderOf u ≠ 1 := fun h ↦ ht1 (congrArg Units.val (orderOf_eq_one_iff.mp h))
  have hne2 : orderOf u ≠ 2 := fun h ↦ by rw [h] at hdvd; revert hdvd; decide
  have hord : orderOf u = 3 := by
    have := orderOf_pos u; have := Nat.le_of_dvd (by decide) hdvd; omega
  have hcd : 3 ∣ Fintype.card (GaloisField 2 5)ˣ := hord ▸ orderOf_dvd_card
  rw [Fintype.card_units, ← Nat.card_eq_fintype_card, hcard] at hcd; revert hcd; decide

private noncomputable def goppaPointEquiv {F : Type*} [Field F]
    {g : Polynomial F} (hirr : Irreducible g) (hdeg : g.natDegree = 2) :
    F ≃ ↑((insert (0, 0) (Set.range (goppaPoint g))) \ {(0, 0)}) := by
  have hroot : ∀ t : F, g.eval t ≠ 0 := fun t ht ↦ by
    have h1 := Polynomial.degree_eq_one_of_irreducible_of_root hirr (Polynomial.IsRoot.def.mpr ht)
    rw [Polynomial.degree_eq_natDegree hirr.ne_zero, hdeg] at h1; norm_num at h1
  have hinj : Function.Injective (goppaPoint g) := fun t₁ t₂ heq ↦ by
    have h1 : (goppaPoint g t₁).1 = (goppaPoint g t₂).1 := congrArg Prod.fst heq
    rw [goppaPoint_def, goppaPoint_def] at h1
    have hge : g.eval t₁ = g.eval t₂ := by simpa using congrArg Inv.inv h1
    have h2 : (goppaPoint g t₁).2 = (goppaPoint g t₂).2 := congrArg Prod.snd heq
    rw [goppaPoint_def, goppaPoint_def, hge] at h2
    exact mul_right_cancel₀ (inv_ne_zero (hroot t₂)) (by simpa [div_eq_mul_inv] using h2)
  have h0_not : (0, 0) ∉ Set.range (goppaPoint g) := by
    rintro ⟨t, ht⟩
    have h1 : (goppaPoint g t).1 = 0 := congrArg Prod.fst ht
    rw [goppaPoint_def] at h1
    exact one_div_ne_zero (hroot t) h1
  have hset_eq : (insert (0, 0) (Set.range (goppaPoint g))) \ {(0, 0)} =
      Set.range (goppaPoint g) := Set.insert_sdiff_self_of_notMem h0_not
  exact (Equiv.ofInjective (goppaPoint g) hinj).trans
    { toFun := fun p ↦ ⟨p.1, Eq.mp (congrArg (p.1 ∈ ·) hset_eq.symm) p.2⟩
      invFun := fun p ↦ ⟨p.1, Eq.mp (congrArg (p.1 ∈ ·) hset_eq) p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Concrete `m = 5` (`q = 32`) witness for Remark `rem:ellipse` (c) over `GaloisField 2 5`. -/
theorem exists_complete_goppaSidon_fin32 :
    ∃ g : Polynomial (GaloisField 2 5),
      Irreducible g ∧ g.natDegree = 2 ∧
      let S : Set (GaloisField 2 5 × GaloisField 2 5) := insert (0, 0) (Set.range (goppaPoint g))
      IsCompleteSidonSet S ∧ S.ncard = 33 ∧ ∀ P ∉ S, ¬ IsSidonSet (insert P S) := by
  obtain ⟨g, hirr, hdeg⟩ := exists_irreducible_quad_fin32
  have hcard : Nat.card (GaloisField 2 5) = 2 ^ 5 := GaloisField.card 2 5 (by decide)
  obtain ⟨hc, hnc⟩ := isCompleteSidonSet_goppaSidon_of_odd hcard (by decide) hirr hdeg
  exact ⟨g, hirr, hdeg, hc, hnc, (isCompleteSidonSet_iff.mp hc).2⟩

/-- Concrete binary Goppa code witness over `GaloisField 2 5` (`m = 5`, `q = 32`): yields a
nontrivial `[32, 22, ≥ 5]_2` binary linear code via `sidonCode`. -/
theorem exists_goppaSidonCode_fin32 :
    ∃ (g : Polynomial (GaloisField 2 5))
      (b : Module.Basis (Fin 10) (ZMod 2) (GaloisField 2 5 × GaloisField 2 5))
      (e : Fin 32 ≃ ↑((insert (0, 0) (Set.range (goppaPoint g))) \ {(0, 0)})),
      Irreducible g ∧ g.natDegree = 2 ∧
      Fintype.card (Fin 32) = 32 ∧
      sidonCode b e ≠ ⊥ ∧
      Module.finrank (ZMod 2) (sidonCode b e) = 22 ∧
      5 ≤ (sidonCode b e : Set (Fin 32 → ZMod 2)).hammingMinDist := by
  let _ : Fintype (GaloisField 2 5) := Fintype.ofFinite (GaloisField 2 5)
  obtain ⟨g, hirr, hdeg⟩ := exists_irreducible_quad_fin32
  let e₀ := goppaPointEquiv hirr hdeg
  have hcard : Nat.card (GaloisField 2 5) = 2 ^ 5 := GaloisField.card 2 5 (by decide)
  have hcardF : Fintype.card (GaloisField 2 5) = 32 := by
    rw [← Nat.card_eq_fintype_card, hcard]; norm_num
  let e : Fin 32 ≃ ↑((insert (0, 0) (Set.range (goppaPoint g))) \ {(0, 0)}) :=
    (Fintype.equivFinOfCardEq hcardF).symm.trans e₀
  let b : Module.Basis (Fin 10) (ZMod 2) (GaloisField 2 5 × GaloisField 2 5) :=
    Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 5 × GaloisField 2 5)
      (by rw [Module.finrank_prod, GaloisField.finrank 2 (by decide : 5 ≠ 0)])
  obtain ⟨_, heq, hdist⟩ := goppaSidonCode_params hcard hirr hdeg b e₀
  have hperm := isPermutationEquivalent_sidonCode b b e₀ e
  have hdim₀ : Module.finrank (ZMod 2) (sidonCode b e₀) = 22 := by simpa using heq
  have hdim : Module.finrank (ZMod 2) (sidonCode b e) = 22 := by
    rw [← hperm.finrank_eq, hdim₀]
  have hne : sidonCode b e ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  have hne₀ : sidonCode b e₀ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim₀; omega
  exact ⟨g, b, e, hirr, hdeg, Fintype.card_fin 32, hne, hdim,
    hperm.hammingMinDist_eq ▸ hdist hne₀⟩

/-- Concrete `m = 4` (`q = 16`) witness for Remark `rem:ellipse` (c) over `GaloisField 2 4`. -/
theorem exists_goppaSidon_unique_extension_fin16 :
    ∃ g : Polynomial (GaloisField 2 4),
      Irreducible g ∧ g.natDegree = 2 ∧
      let S : Set (GaloisField 2 4 × GaloisField 2 4) := insert (0, 0) (Set.range (goppaPoint g))
      let N : GaloisField 2 4 × GaloisField 2 4 := conicNucleus (goppaConicPoly g)
      IsCompleteSidonSet (insert N S) ∧ (insert N S).ncard = 18 ∧ N ∉ S ∧
        ∀ P ∉ insert N S, ¬ IsSidonSet (insert P S) :=
  exists_goppaSidon_unique_extension_of_even_card (GaloisField.card 2 4 (by decide)) (by decide)

/-- Concrete `m = 6` (`q = 64`) witness for Remark `rem:ellipse` (c) over `GaloisField 2 6`. -/
theorem exists_goppaSidon_unique_extension_fin64 :
    ∃ g : Polynomial (GaloisField 2 6),
      Irreducible g ∧ g.natDegree = 2 ∧
      let S : Set (GaloisField 2 6 × GaloisField 2 6) := insert (0, 0) (Set.range (goppaPoint g))
      let N : GaloisField 2 6 × GaloisField 2 6 := conicNucleus (goppaConicPoly g)
      IsCompleteSidonSet (insert N S) ∧ (insert N S).ncard = 66 ∧ N ∉ S ∧
        ∀ P ∉ insert N S, ¬ IsSidonSet (insert P S) :=
  exists_goppaSidon_unique_extension_of_even_card (GaloisField.card 2 6 (by decide)) (by decide)

end Papers.arxiv_2212_05887
