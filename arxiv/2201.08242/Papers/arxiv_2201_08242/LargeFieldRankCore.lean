module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Bartoli, Giovanni Zini, Ferdinando
   Zullo, "Non-minimum tensor rank Gabidulin codes", arXiv:2201.08242,
   https://arxiv.org/abs/2201.08242, DOI: https://doi.org/10.1016/j.laa.2022.06.012. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_08242.FrobeniusMatrix

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Algebraic Elimination and Parameter Selection for Large Base Fields

This module formalizes the parameter-existence lemmas for $\mathbb{F}_q$ with $q \ge 5$, the
relative norm-one property of $N(\lambda) / D(\lambda)$ along the norm-one locus $Z^{q^2 + 1} = 1$
and $Y = 1 / Z^{q^2 + q}$, and the purely algebraic elimination theorem proving triviality of
solutions to the normalized linear system `(eq:sistquasi)` over a degree-four finite-field
extension $\mathbb{F}_{q^4} / \mathbb{F}_q$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_08242.exists_four_distinct_units_of_card_ge_five`: existence of four
  distinct nonzero elements of a finite field of cardinality at least `5`.
* `Papers.arxiv_2201_08242.exists_norm_sq_add_one_good_of_card_ge_five`: existence of
  `Z ∈ E \ frobeniusPow F E 2` satisfying `Z ^ (q ^ 2 + 1) = 1` and the non-vanishing polynomial
  condition `Z ^ (3 * q + 3) - 2 * Z ^ (2 * q + 2) + Z ^ (2 * q) - Z ^ (q + 1) + Z ^ 2 ≠ 0`
  when `5 ≤ q` and `[E : F] = 4`.
* `Papers.arxiv_2201_08242.norm_stepOneN_div_stepOneD_eq_one`: along `Z ∉ frobeniusPow F E 2`,
  `Z ^ (q ^ 2 + 1) = 1`, and `Y = 1 / Z ^ (q ^ 2 + q)`, the ratio
  `stepOneN F Y Z lam / stepOneD F Y Z lam` has relative norm `1` over `F`.
* `Papers.arxiv_2201_08242.eq_zero_of_sistquasi`: purely algebraic elimination proving that
  solutions over `F` to the normalized system vanish identically under the parameter hypotheses.

## Source correspondence

* `arXiv:2201.08242` (`main.tex`):
  * Section 4.2 (, `main.tex:461–473`):
    `exists_four_distinct_units_of_card_ge_five`, `exists_norm_sq_add_one_good_of_card_ge_five`
  * Section 4.2 (, `main.tex:411–412`): `norm_stepOneN_div_stepOneD_eq_one`
  * Section 4.2 (, `main.tex:427–475`): `eq_zero_of_sistquasi`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_08242

/-! ### 1. Frobenius Helpers and Parameter Selection for `q ≥ 5` -/

section ParameterChoice

private lemma frob_apply {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] (x : E) :
    FiniteField.frobeniusAlgHom F E x = x ^ Fintype.card F := by
  have h := TauCeti.FiniteField.frobeniusAlgHom_pow_apply (K := F) (A := E) 1 x
  rwa [pow_one, pow_one, Nat.card_eq_fintype_card] at h

private lemma add_pow_card (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    (a b : E) :
    (a + b) ^ Fintype.card F = a ^ Fintype.card F + b ^ Fintype.card F := by
  rw [← frob_apply (F := F), map_add, frob_apply, frob_apply]

private lemma sum_pow_card (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Algebra F E]
    {ι : Type*} (s : Finset ι) (f : ι → E) :
    (∑ i ∈ s, f i) ^ Fintype.card F = ∑ i ∈ s, (f i) ^ Fintype.card F := by
  rw [← frob_apply (F := F), map_sum]
  simp only [frob_apply]

private lemma algebraMap_pow_card {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (c : F) :
    (algebraMap F E c) ^ Fintype.card F = algebraMap F E c := by
  rw [← map_pow, FiniteField.pow_card]

private lemma mem_frobeniusPow_two_iff {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {x : E} :
    x ∈ IntermediateField.frobeniusPow F E 2 ↔ x ^ (Fintype.card F ^ 2) = x := by
  rw [IntermediateField.mem_frobeniusPow, Nat.card_eq_fintype_card]

private lemma pow_card_pow_four {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hdim : Module.finrank F E = 4) (x : E) :
    x ^ (Fintype.card F ^ 4) = x := by
  have _ : Module.Finite F E := Module.finite_of_finrank_pos (by omega)
  have _ : Finite E := Module.finite_of_finite F
  let _ : Fintype E := Fintype.ofFinite E
  have hcard : Fintype.card E = Fintype.card F ^ 4 := by
    simpa [Nat.card_eq_fintype_card, hdim] using Module.natCard_eq_pow_finrank (K := F) (V := E)
  rw [← hcard]
  exact FiniteField.pow_card x

private lemma pow_card_injective (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] :
    Function.Injective (fun x : E ↦ x ^ Fintype.card F) := by
  intro a b hab
  apply (FiniteField.frobeniusAlgHom F E).injective
  change FiniteField.frobeniusAlgHom F E a = FiniteField.frobeniusAlgHom F E b
  rwa [frob_apply, frob_apply]

/-- Over any finite field `F` of cardinality at least `5`, there exist four pairwise distinct
nonzero elements of `F`. -/
theorem exists_four_distinct_units_of_card_ge_five {F : Type*} [Field F] [Fintype F]
    (hq5 : 5 ≤ Fintype.card F) :
    ∃ lam : Fin 4 → F, Function.Injective lam ∧ ∀ i : Fin 4, lam i ≠ 0 := by
  classical
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  have hcardU : Nat.card Fˣ = Fintype.card F - 1 := by
    rw [Nat.card_units, Nat.card_eq_fintype_card]
  rw [hcardU] at hu
  refine ⟨fun i ↦ (u : F) ^ (i.val + 1), ?_, fun i ↦ pow_ne_zero _ u.ne_zero⟩
  intro i j hij
  wlog hle : i.val ≤ j.val generalizing i j
  · exact (this hij.symm (Nat.le_of_not_ge hle)).symm
  have hunit : u ^ (i.val + 1) = u ^ (j.val + 1) := by
    apply Units.val_inj.mp
    simpa using hij
  have hdiff : u ^ (j.val - i.val) = 1 := by
    apply mul_left_cancel (a := u ^ (i.val + 1))
    rw [mul_one, ← pow_add, show i.val + 1 + (j.val - i.val) = j.val + 1 by omega, hunit]
  have hdvd : orderOf u ∣ (j.val - i.val) := orderOf_dvd_iff_pow_eq_one.mpr hdiff
  rw [hu] at hdvd
  have hzero : j.val - i.val = 0 := by
    by_contra hne
    have hle' := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
    omega
  exact Fin.ext (by omega)

/-- Over a degree-four extension `E / F` of a finite field `F` of cardinality `q ≥ 5`, there
exists `Z ∈ E \ frobeniusPow F E 2` satisfying `Z ^ (q ^ 2 + 1) = 1` and
`Z ^ (3 * q + 3) - 2 * Z ^ (2 * q + 2) + Z ^ (2 * q) - Z ^ (q + 1) + Z ^ 2 ≠ 0`. -/
theorem exists_norm_sq_add_one_good_of_card_ge_five {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (hdim : Module.finrank F E = 4) (hq5 : 5 ≤ Fintype.card F) :
    ∃ Z : E,
      Z ∉ IntermediateField.frobeniusPow F E 2 ∧
      Z ^ (Fintype.card F ^ 2 + 1) = 1 ∧
      Z ^ (3 * Fintype.card F + 3) - 2 * Z ^ (2 * Fintype.card F + 2) +
        Z ^ (2 * Fintype.card F) - Z ^ (Fintype.card F + 1) + Z ^ 2 ≠ 0 := by
  classical
  have _ : Module.Finite F E := Module.finite_of_finrank_pos (by omega)
  have _ : Finite E := Module.finite_of_finite F
  let _ : Fintype E := Fintype.ofFinite E
  set q := Fintype.card F
  have hcardE : Fintype.card E = q ^ 4 := by
    simpa [Nat.card_eq_fintype_card, hdim] using Module.natCard_eq_pow_finrank (K := F) (V := E)
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Eˣ)
  have hcardEU : Nat.card Eˣ = q ^ 4 - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, hcardE]
  rw [hcardEU] at hu
  have hq2_gt : 1 < q ^ 2 := by nlinarith
  have hprod : (q ^ 2 - 1) * (q ^ 2 + 1) = q ^ 4 - 1 := by
    zify [show 1 ≤ q ^ 2 by omega, show 1 ≤ q ^ 4 by nlinarith]
    ring
  have hdvd : q ^ 2 - 1 ∣ orderOf u := by
    rw [hu]
    exact ⟨q ^ 2 + 1, hprod.symm⟩
  let w : Eˣ := u ^ (q ^ 2 - 1)
  have hw_ord : orderOf w = q ^ 2 + 1 := by
    rw [orderOf_pow_of_dvd (by omega) hdvd, hu, ← hprod, Nat.mul_div_cancel_left _ (by omega)]
  let f : Fin (q ^ 2 + 1) → E := fun k ↦ ((w ^ k.val : Eˣ) : E)
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ hk
    wlog hle : k₁.val ≤ k₂.val generalizing k₁ k₂
    · exact (this hk.symm (Nat.le_of_not_ge hle)).symm
    have hunit : w ^ k₁.val = w ^ k₂.val := Units.val_inj.mp (by simpa [f] using hk)
    have hdiff : w ^ (k₂.val - k₁.val) = 1 := by
      apply mul_left_cancel (a := w ^ k₁.val)
      rw [mul_one, ← pow_add, show k₁.val + (k₂.val - k₁.val) = k₂.val by omega, hunit]
    have hdvd' := orderOf_dvd_iff_pow_eq_one.mpr hdiff
    rw [hw_ord] at hdvd'
    have hzero : k₂.val - k₁.val = 0 := by
      by_contra hne
      have hle' := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd'
      omega
    exact Fin.ext (by omega)
  have hf_norm : ∀ k : Fin (q ^ 2 + 1), f k ^ (q ^ 2 + 1) = 1 := by
    intro k
    have hw_pow : w ^ (q ^ 2 + 1) = 1 := by rw [← hw_ord, pow_orderOf_eq_one]
    have hpow : (w ^ k.val) ^ (q ^ 2 + 1) = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hw_pow, one_pow]
    simpa [f] using congrArg (fun x : Eˣ ↦ (x : E)) hpow
  let P₁ : Polynomial E := Polynomial.X ^ 2 - Polynomial.C 1
  let P₂ : Polynomial E :=
    Polynomial.X ^ (3 * q + 3) - Polynomial.C 2 * Polynomial.X ^ (2 * q + 2) +
      Polynomial.X ^ (2 * q) - Polynomial.X ^ (q + 1) + Polynomial.X ^ 2
  have hP₁_card : P₁.roots.toFinset.card ≤ 2 :=
    (Multiset.toFinset_card_le P₁.roots).trans (Polynomial.card_roots_X_pow_sub_C (by decide) 1)
  have hP₂_ne : P₂ ≠ 0 := by
    intro h0
    have hc : P₂.coeff (3 * q + 3) = 0 := by rw [h0, Polynomial.coeff_zero]
    have h1 : 3 * q + 3 ≠ 2 * q + 2 := by omega
    have h2 : 3 * q + 3 ≠ 2 * q := by omega
    have h3 : 3 * q + 3 ≠ q + 1 := by omega
    have h4 : 3 * q + 3 ≠ 2 := by omega
    simp [P₂, Polynomial.coeff_X_pow, h1, h2, h3, h4] at hc
  have hP₂_deg : P₂.natDegree ≤ 3 * q + 3 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp; omega))
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp; omega))
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp; omega)
  have hP₂_card : P₂.roots.toFinset.card ≤ 3 * q + 3 :=
    (Multiset.toFinset_card_le P₂.roots).trans ((Polynomial.card_roots' P₂).trans hP₂_deg)
  let S : Finset E := Finset.image f Finset.univ
  let B : Finset E := P₁.roots.toFinset ∪ P₂.roots.toFinset
  have hS_card : S.card = q ^ 2 + 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hB_card : B.card ≤ 3 * q + 5 :=
    (Finset.card_union_le P₁.roots.toFinset P₂.roots.toFinset).trans (by omega)
  have hlt : B.card < S.card := by
    have : 3 * q + 5 < q ^ 2 + 1 := by nlinarith
    omega
  have hne : (S \ B).Nonempty := by
    rw [← Finset.card_pos]
    have hsum := Finset.card_sdiff_add_card_inter S B
    have hinter : (S ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨Z, hZ⟩ := hne
  rw [Finset.mem_sdiff, Finset.mem_image] at hZ
  rcases hZ with ⟨⟨k, _, rfl⟩, hZB⟩
  have hZ1 : f k ∉ P₁.roots.toFinset := fun h ↦ hZB (Finset.mem_union_left _ h)
  have hZ2 : f k ∉ P₂.roots.toFinset := fun h ↦ hZB (Finset.mem_union_right _ h)
  have hP₁_ne : P₁ ≠ 0 := by
    intro h0
    have hc : P₁.coeff 2 = 0 := by rw [h0, Polynomial.coeff_zero]
    simp [P₁, Polynomial.coeff_X_pow, Polynomial.coeff_one] at hc
  have hsq_ne : f k ^ 2 ≠ 1 := by
    intro hsq
    apply hZ1
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP₁_ne, Polynomial.IsRoot.def]
    simp [P₁, hsq]
  have hnot2 : f k ∉ IntermediateField.frobeniusPow F E 2 := by
    intro hmem
    rw [mem_frobeniusPow_two_iff] at hmem
    apply hsq_ne
    calc
      f k ^ 2 = f k * f k := sq (f k)
      _ = f k * f k ^ (q ^ 2) := by rw [hmem]
      _ = f k ^ (q ^ 2 + 1) := by rw [← pow_succ']
      _ = 1 := hf_norm k
  have hgood : f k ^ (3 * q + 3) - 2 * f k ^ (2 * q + 2) +
      f k ^ (2 * q) - f k ^ (q + 1) + f k ^ 2 ≠ 0 := by
    intro h0
    apply hZ2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP₂_ne, Polynomial.IsRoot.def]
    simpa [P₂] using h0
  exact ⟨f k, hnot2, hf_norm k, hgood⟩

end ParameterChoice

/-! ### 2. Relative Norm-One Property Along `Z ^ (q ^ 2 + 1) = 1` -/

section NormOne

private lemma frob_not_mem_frobeniusPow_two {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {Z : E} (hZ2 : Z ∉ IntermediateField.frobeniusPow F E 2) :
    Z ^ Fintype.card F ∉ IntermediateField.frobeniusPow F E 2 := by
  intro hmem
  rw [mem_frobeniusPow_two_iff] at hmem hZ2
  apply hZ2
  apply pow_card_injective F
  simpa [← pow_mul, mul_comm] using hmem

private lemma frob_pow_norm_sq_add_one {F E : Type*} [Fintype F] [Monoid E] {Z : E}
    (hZnorm : Z ^ (Fintype.card F ^ 2 + 1) = 1) :
    (Z ^ Fintype.card F) ^ (Fintype.card F ^ 2 + 1) = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, hZnorm, one_pow]

private lemma z_sq_pow_eq_inv {F E : Type*} [Fintype F] [Field E]
    {Z : E} (hZ0 : Z ≠ 0) (hZnorm : Z ^ (Fintype.card F ^ 2 + 1) = 1) :
    Z ^ (Fintype.card F ^ 2) = 1 / Z := by
  apply mul_right_cancel₀ hZ0
  rw [← pow_succ, hZnorm, div_mul_cancel₀ _ hZ0]

private lemma z_cube_pow_eq_inv {F E : Type*} [Fintype F] [Field E]
    {Z : E} (hZ0 : Z ≠ 0) (hZnorm : Z ^ (Fintype.card F ^ 2 + 1) = 1) :
    Z ^ (Fintype.card F ^ 3) = 1 / Z ^ Fintype.card F := by
  have h2 := z_sq_pow_eq_inv (F := F) hZ0 hZnorm
  calc
    Z ^ (Fintype.card F ^ 3) = (Z ^ (Fintype.card F ^ 2)) ^ Fintype.card F := by
      rw [← pow_mul, show Fintype.card F ^ 2 * Fintype.card F = Fintype.card F ^ 3 by ring]
    _ = (1 / Z) ^ Fintype.card F := by rw [h2]
    _ = 1 / Z ^ Fintype.card F := by rw [div_pow, one_pow]

private lemma y_eq_of_norm_sq_add_one {F E : Type*} [Fintype F] [Field E]
    {Y Z : E} (hZ0 : Z ≠ 0) (hZnorm : Z ^ (Fintype.card F ^ 2 + 1) = 1)
    (hY : Y = 1 / Z ^ (Fintype.card F ^ 2 + Fintype.card F)) :
    Y = Z / Z ^ Fintype.card F := by
  have h2 := z_sq_pow_eq_inv (F := F) hZ0 hZnorm
  have hZq : Z ^ Fintype.card F ≠ 0 := pow_ne_zero _ hZ0
  rw [hY, pow_add, h2]
  field_simp

private lemma y_pow_card_eq_of_norm_sq_add_one {F E : Type*} [Fintype F] [Field E]
    {Y Z : E} (hZ0 : Z ≠ 0) (hZnorm : Z ^ (Fintype.card F ^ 2 + 1) = 1)
    (hY : Y = 1 / Z ^ (Fintype.card F ^ 2 + Fintype.card F)) :
    Y ^ Fintype.card F = Z * Z ^ Fintype.card F := by
  have h2 := z_sq_pow_eq_inv (F := F) hZ0 hZnorm
  rw [y_eq_of_norm_sq_add_one hZ0 hZnorm hY, div_pow, ← pow_mul, ← sq, h2]
  field_simp

private lemma y_pow_sq_eq_of_norm_sq_add_one {F E : Type*} [Fintype F] [Field E]
    {Y Z : E} (hZ0 : Z ≠ 0) (hZnorm : Z ^ (Fintype.card F ^ 2 + 1) = 1)
    (hY : Y = 1 / Z ^ (Fintype.card F ^ 2 + Fintype.card F)) :
    Y ^ (Fintype.card F ^ 2) = Z ^ Fintype.card F / Z := by
  have h2 := z_sq_pow_eq_inv (F := F) hZ0 hZnorm
  rw [sq, pow_mul, y_pow_card_eq_of_norm_sq_add_one hZ0 hZnorm hY, mul_pow, ← pow_mul, ← sq, h2]
  field_simp

private lemma stepOneD_eq_of_norm_sq_add_one {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {Y Z : E} (lam : F) (hZ0 : Z ≠ 0)
    (hZnorm : Z ^ (Fintype.card F ^ 2 + 1) = 1)
    (hY : Y = 1 / Z ^ (Fintype.card F ^ 2 + Fintype.card F)) :
    stepOneD F Y Z lam = algebraMap F E lam / Z ^ Fintype.card F + 1 := by
  have h2 := z_sq_pow_eq_inv (F := F) hZ0 hZnorm
  have hZq : Z ^ Fintype.card F ≠ 0 := pow_ne_zero _ hZ0
  rw [stepOneD_apply, h2, y_eq_of_norm_sq_add_one hZ0 hZnorm hY]
  field_simp

private lemma stepOneN_eq_of_norm_sq_add_one {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {Y Z : E} (lam : F) (hZ0 : Z ≠ 0)
    (hZnorm : Z ^ (Fintype.card F ^ 2 + 1) = 1)
    (hY : Y = 1 / Z ^ (Fintype.card F ^ 2 + Fintype.card F)) :
    stepOneN F Y Z lam = algebraMap F E lam * Z ^ Fintype.card F + 1 := by
  have h2 := z_sq_pow_eq_inv (F := F) hZ0 hZnorm
  rw [stepOneN_apply, h2, y_pow_card_eq_of_norm_sq_add_one hZ0 hZnorm hY]
  field_simp

private lemma stepOneD_pow_sq_eq_stepOneN {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {Y Z : E} (lam : F) (hZ0 : Z ≠ 0)
    (hZnorm : Z ^ (Fintype.card F ^ 2 + 1) = 1)
    (hY : Y = 1 / Z ^ (Fintype.card F ^ 2 + Fintype.card F)) :
    stepOneD F Y Z lam ^ (Fintype.card F ^ 2) = stepOneN F Y Z lam := by
  have h3 := z_cube_pow_eq_inv (F := F) hZ0 hZnorm
  have hZq : Z ^ Fintype.card F ≠ 0 := pow_ne_zero _ hZ0
  rw [stepOneD_eq_of_norm_sq_add_one lam hZ0 hZnorm hY,
    stepOneN_eq_of_norm_sq_add_one lam hZ0 hZnorm hY]
  rw [sq, pow_mul, add_pow_card, add_pow_card, div_pow, div_pow, one_pow, one_pow,
    algebraMap_pow_card, algebraMap_pow_card, ← pow_mul, ← pow_mul,
    show Fintype.card F * (Fintype.card F * Fintype.card F) = Fintype.card F ^ 3 by ring, h3]
  field_simp

private lemma stepOneN_pow_sq_eq_stepOneD {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (hdim : Module.finrank F E = 4) {Y Z : E} (lam : F)
    (hZ0 : Z ≠ 0) (hZnorm : Z ^ (Fintype.card F ^ 2 + 1) = 1)
    (hY : Y = 1 / Z ^ (Fintype.card F ^ 2 + Fintype.card F)) :
    stepOneN F Y Z lam ^ (Fintype.card F ^ 2) = stepOneD F Y Z lam := by
  rw [← stepOneD_pow_sq_eq_stepOneN lam hZ0 hZnorm hY, ← pow_mul,
    show Fintype.card F ^ 2 * Fintype.card F ^ 2 = Fintype.card F ^ 4 by ring]
  exact pow_card_pow_four hdim _

/-- Over a degree-four extension `E / F`, when `Z ∉ frobeniusPow F E 2`, `Z ^ (q ^ 2 + 1) = 1`,
and `Y = 1 / Z ^ (q ^ 2 + q)`, the ratio `stepOneN F Y Z lam / stepOneD F Y Z lam` has relative
norm `1` over `F` for every `lam : F`. -/
theorem norm_stepOneN_div_stepOneD_eq_one {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (hdim : Module.finrank F E = 4) {Y Z : E} (lam : F)
    (hZ2 : Z ∉ IntermediateField.frobeniusPow F E 2)
    (hZnorm : Z ^ (Fintype.card F ^ 2 + 1) = 1)
    (hY : Y = 1 / Z ^ (Fintype.card F ^ 2 + Fintype.card F)) :
    Algebra.norm F (stepOneN F Y Z lam / stepOneD F Y Z lam) = 1 := by
  obtain ⟨hZ0, _, _⟩ := not_mem_frobeniusPow_two_orbit hdim hZ2
  have hR3 : ∃ ρ : Fˣ, Y = algebraMap F E (ρ : F) / Z ^ (Fintype.card F ^ 2 + Fintype.card F) :=
    ⟨1, by simpa using hY⟩
  have hN0 : stepOneN F Y Z lam ≠ 0 := stepOneN_ne_zero_of_R3 hdim lam hZ2 hR3
  have hD0 : stepOneD F Y Z lam ≠ 0 := stepOneD_ne_zero_of_R3 hdim lam hZ2 hR3
  set r := stepOneN F Y Z lam / stepOneD F Y Z lam
  have hr0 : r ≠ 0 := div_ne_zero hN0 hD0
  have hrq0 : r ^ Fintype.card F ≠ 0 := pow_ne_zero _ hr0
  have hr2 : r ^ (Fintype.card F ^ 2) = r⁻¹ := by
    simp only [r, div_pow, stepOneN_pow_sq_eq_stepOneD hdim lam hZ0 hZnorm hY,
      stepOneD_pow_sq_eq_stepOneN lam hZ0 hZnorm hY, inv_div]
  have hr3 : r ^ (Fintype.card F ^ 3) = (r ^ Fintype.card F)⁻¹ := by
    calc
      r ^ (Fintype.card F ^ 3) = (r ^ (Fintype.card F ^ 2)) ^ Fintype.card F := by
        rw [← pow_mul, show Fintype.card F ^ 2 * Fintype.card F = Fintype.card F ^ 3 by ring]
      _ = (r⁻¹) ^ Fintype.card F := by rw [hr2]
      _ = (r ^ Fintype.card F)⁻¹ := inv_pow r (Fintype.card F)
  have _ : Module.Finite F E := Module.finite_of_finrank_pos (by omega)
  have _ : Finite E := Module.finite_of_finite F
  apply (algebraMap F E).injective
  rw [FiniteField.algebraMap_norm_eq_prod_pow, hdim, map_one]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_one]
  simp only [Nat.card_eq_fintype_card, pow_zero, pow_one]
  rw [hr2, hr3]
  field_simp

end NormOne

/-! ### 3. Pure Algebraic Elimination for the Normalized System -/

section AlgebraicElimination

private lemma z_add_alg_ne_zero_of_orbit {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (hdim : Module.finrank F E = 4)
    {Z : E} (hZ2 : Z ∉ IntermediateField.frobeniusPow F E 2) (c : F) :
    ∀ k : Fin 4,
      (![Z, Z ^ Fintype.card F, Z ^ (Fintype.card F ^ 2), Z ^ (Fintype.card F ^ 3)] :
        Fin 4 → E) k + algebraMap F E c ≠ 0 := by
  obtain ⟨_, _, hinj⟩ := not_mem_frobeniusPow_two_orbit hdim hZ2
  have hZ4 := pow_card_pow_four hdim Z
  set q := Fintype.card F
  intro k h0
  have hxk : (![Z, Z ^ q, Z ^ (q ^ 2), Z ^ (q ^ 3)] : Fin 4 → E) k = algebraMap F E (-c) := by
    rw [map_neg]
    linear_combination h0
  have hqfix : ((![Z, Z ^ q, Z ^ (q ^ 2), Z ^ (q ^ 3)] : Fin 4 → E) k) ^ q =
      (![Z, Z ^ q, Z ^ (q ^ 2), Z ^ (q ^ 3)] : Fin 4 → E) k := by
    rw [hxk, algebraMap_pow_card]
  fin_cases k
  · exact absurd (hinj (show (![Z, Z ^ q, Z ^ (q ^ 2), Z ^ (q ^ 3)] : Fin 4 → E) 1 =
      (![Z, Z ^ q, Z ^ (q ^ 2), Z ^ (q ^ 3)] : Fin 4 → E) 0 from hqfix)) (by decide)
  · have h21 : Z ^ (q ^ 2) = Z ^ q := by
      simpa [← pow_mul, ← sq] using hqfix
    exact absurd (hinj (show (![Z, Z ^ q, Z ^ (q ^ 2), Z ^ (q ^ 3)] : Fin 4 → E) 2 =
      (![Z, Z ^ q, Z ^ (q ^ 2), Z ^ (q ^ 3)] : Fin 4 → E) 1 from h21)) (by decide)
  · have h32 : Z ^ (q ^ 3) = Z ^ (q ^ 2) := by
      simpa [← pow_mul, show q ^ 2 * q = q ^ 3 by ring] using hqfix
    exact absurd (hinj (show (![Z, Z ^ q, Z ^ (q ^ 2), Z ^ (q ^ 3)] : Fin 4 → E) 3 =
      (![Z, Z ^ q, Z ^ (q ^ 2), Z ^ (q ^ 3)] : Fin 4 → E) 2 from h32)) (by decide)
  · have h03 : Z = Z ^ (q ^ 3) := by
      simpa [← pow_mul, show q ^ 3 * q = q ^ 4 by ring, hZ4] using hqfix
    exact absurd (hinj (show (![Z, Z ^ q, Z ^ (q ^ 2), Z ^ (q ^ 3)] : Fin 4 → E) 0 =
      (![Z, Z ^ q, Z ^ (q ^ 2), Z ^ (q ^ 3)] : Fin 4 → E) 3 from h03)) (by decide)

private lemma sq_sub_one_ne_zero_of_not_mem_frobeniusPow_two {F E : Type*} [Field F] [Finite F]
    [Field E] [Algebra F E] (hdim : Module.finrank F E = 4) {x : E}
    (hx2 : x ∉ IntermediateField.frobeniusPow F E 2) :
    x ^ 2 - 1 ≠ 0 := by
  let _ : Fintype F := Fintype.ofFinite F
  intro h0
  obtain ⟨_, hxq, _⟩ := not_mem_frobeniusPow_two_orbit hdim hx2
  have hmul : (x - 1) * (x + 1) = 0 := by linear_combination h0
  rcases mul_eq_zero.mp hmul with hx1 | hxm1
  · have hx : x = algebraMap F E 1 := by
      rw [map_one]
      linear_combination hx1
    exact hxq (by rw [hx, algebraMap_pow_card])
  · have hx : x = algebraMap F E (-1) := by
      rw [map_neg, map_one]
      linear_combination hxm1
    exact hxq (by rw [hx, algebraMap_pow_card])

private lemma stepOne_ratio1_sub_of_norm_sq_add_one {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (hdim : Module.finrank F E = 4) {Y Z : E} (lam : F)
    (hZ2 : Z ∉ IntermediateField.frobeniusPow F E 2)
    (hZnorm : Z ^ (Fintype.card F ^ 2 + 1) = 1)
    (hY : Y = 1 / Z ^ (Fintype.card F ^ 2 + Fintype.card F)) :
    stepOneD F Y Z lam ^ (Fintype.card F ^ 2 + Fintype.card F + 1) /
        stepOneN F Y Z lam ^ (Fintype.card F + 1) - 1 - Y * Z * algebraMap F E lam =
      -algebraMap F E lam * (Z ^ 2 - 1) * (Z - Z ^ Fintype.card F) /
        (Z ^ Fintype.card F * (Z + algebraMap F E lam)) := by
  obtain ⟨hZ0, _, _⟩ := not_mem_frobeniusPow_two_orbit hdim hZ2
  have hZq : Z ^ Fintype.card F ≠ 0 := pow_ne_zero _ hZ0
  have hZlam : Z + algebraMap F E lam ≠ 0 := z_add_alg_ne_zero_of_orbit hdim hZ2 lam 0
  have hR3 : ∃ ρ : Fˣ, Y = algebraMap F E (ρ : F) / Z ^ (Fintype.card F ^ 2 + Fintype.card F) :=
    ⟨1, by simpa using hY⟩
  have hN0 : stepOneN F Y Z lam ≠ 0 := stepOneN_ne_zero_of_R3 hdim lam hZ2 hR3
  have h2 := z_sq_pow_eq_inv (F := F) hZ0 hZnorm
  have hD := stepOneD_eq_of_norm_sq_add_one lam hZ0 hZnorm hY
  have hN := stepOneN_eq_of_norm_sq_add_one lam hZ0 hZnorm hY
  have hD2 : stepOneD F Y Z lam ^ (Fintype.card F ^ 2) = stepOneN F Y Z lam :=
    stepOneD_pow_sq_eq_stepOneN lam hZ0 hZnorm hY
  have hDq : stepOneD F Y Z lam ^ Fintype.card F = algebraMap F E lam * Z + 1 := by
    rw [hD, add_pow_card, div_pow, one_pow, algebraMap_pow_card, ← pow_mul, ← sq, h2]
    field_simp
  have hNq : stepOneN F Y Z lam ^ Fintype.card F = (Z + algebraMap F E lam) / Z := by
    rw [hN, add_pow_card, mul_pow, one_pow, algebraMap_pow_card, ← pow_mul, ← sq, h2]
    field_simp
    ring
  have hpowD : stepOneD F Y Z lam ^ (Fintype.card F ^ 2 + Fintype.card F + 1) =
      stepOneN F Y Z lam * stepOneD F Y Z lam ^ Fintype.card F * stepOneD F Y Z lam := by
    rw [pow_add, pow_add, pow_one, hD2]
  have hpowN : stepOneN F Y Z lam ^ (Fintype.card F + 1) =
      stepOneN F Y Z lam ^ Fintype.card F * stepOneN F Y Z lam := by
    rw [pow_add, pow_one, mul_comm]
  have hN0' : algebraMap F E lam * Z ^ Fintype.card F + 1 ≠ 0 := hN ▸ hN0
  rw [hpowD, hpowN, hNq, hN, hDq, hD, y_eq_of_norm_sq_add_one hZ0 hZnorm hY]
  have hNq0 : (Z + algebraMap F E lam) / Z ≠ 0 := div_ne_zero hZlam hZ0
  field_simp
  ring

private lemma stepOne_ratio2_sub_of_norm_sq_add_one {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (hdim : Module.finrank F E = 4) {Y Z : E} (lam : F)
    (hZ2 : Z ∉ IntermediateField.frobeniusPow F E 2)
    (hZnorm : Z ^ (Fintype.card F ^ 2 + 1) = 1)
    (hY : Y = 1 / Z ^ (Fintype.card F ^ 2 + Fintype.card F)) :
    stepOneD F Y Z lam ^ (Fintype.card F ^ 2 + Fintype.card F) /
        stepOneN F Y Z lam ^ Fintype.card F -
        1 - Y ^ Fintype.card F * Z * algebraMap F E lam =
      -algebraMap F E lam * (Z ^ 2 - 1) * (Z * Z ^ Fintype.card F - 1) /
        (Z + algebraMap F E lam) := by
  obtain ⟨hZ0, _, _⟩ := not_mem_frobeniusPow_two_orbit hdim hZ2
  have hZlam : Z + algebraMap F E lam ≠ 0 := z_add_alg_ne_zero_of_orbit hdim hZ2 lam 0
  have h2 := z_sq_pow_eq_inv (F := F) hZ0 hZnorm
  have hD := stepOneD_eq_of_norm_sq_add_one lam hZ0 hZnorm hY
  have hN := stepOneN_eq_of_norm_sq_add_one lam hZ0 hZnorm hY
  have hD2 : stepOneD F Y Z lam ^ (Fintype.card F ^ 2) = stepOneN F Y Z lam :=
    stepOneD_pow_sq_eq_stepOneN lam hZ0 hZnorm hY
  have hDq : stepOneD F Y Z lam ^ Fintype.card F = algebraMap F E lam * Z + 1 := by
    rw [hD, add_pow_card, div_pow, one_pow, algebraMap_pow_card, ← pow_mul, ← sq, h2]
    field_simp
  have hNq : stepOneN F Y Z lam ^ Fintype.card F = (Z + algebraMap F E lam) / Z := by
    rw [hN, add_pow_card, mul_pow, one_pow, algebraMap_pow_card, ← pow_mul, ← sq, h2]
    field_simp
    ring
  rw [pow_add, hD2, hDq, hNq, hN, y_pow_card_eq_of_norm_sq_add_one hZ0 hZnorm hY]
  field_simp
  ring

private lemma stepOneD_pow_sq_eq_linear {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] (hdim : Module.finrank F E = 4) {Y Z : E} (lam : F)
    (hZ2 : Z ∉ IntermediateField.frobeniusPow F E 2)
    (hZnorm : Z ^ (Fintype.card F ^ 2 + 1) = 1)
    (hY : Y = 1 / Z ^ (Fintype.card F ^ 2 + Fintype.card F)) :
    stepOneD F Y Z lam ^ (Fintype.card F ^ 2) = algebraMap F E lam * Z ^ Fintype.card F + 1 := by
  obtain ⟨hZ0, _, _⟩ := not_mem_frobeniusPow_two_orbit hdim hZ2
  rw [stepOneD_pow_sq_eq_stepOneN lam hZ0 hZnorm hY,
    stepOneN_eq_of_norm_sq_add_one lam hZ0 hZnorm hY]

private lemma cauchy_sum_vanish_of_base {F E : Type*} [Field F] [Finite F]
    [Field E] [Algebra F E] (hdim : Module.finrank F E = 4) {Z : E}
    (hZ2 : Z ∉ IntermediateField.frobeniusPow F E 2) {lam c : Fin 4 → F}
    (hlam_inj : Function.Injective lam) (hlam_ne : ∀ i : Fin 4, lam i ≠ 0)
    (h0 : ∑ i : Fin 4, algebraMap F E (c i * lam i) / (Z + algebraMap F E (lam i)) = 0) :
    c = 0 := by
  let _ : Fintype F := Fintype.ofFinite F
  set q := Fintype.card F
  have hZ4 := pow_card_pow_four hdim Z
  let orb : Fin 4 → E := ![Z, Z ^ q, Z ^ (q ^ 2), Z ^ (q ^ 3)]
  have step : ∀ w : E,
      (∑ i : Fin 4, algebraMap F E (c i * lam i) / (w + algebraMap F E (lam i)) = 0) →
      (∑ i : Fin 4, algebraMap F E (c i * lam i) / (w ^ q + algebraMap F E (lam i)) = 0) := by
    intro w hw
    have hpow := congrArg (· ^ q) hw
    rw [zero_pow Fintype.card_pos.ne', sum_pow_card F] at hpow
    simpa only [div_pow, add_pow_card F, algebraMap_pow_card] using hpow
  have h1 : ∑ i : Fin 4, algebraMap F E (c i * lam i) / (Z ^ q + algebraMap F E (lam i)) = 0 :=
    step Z h0
  have h2 :
      ∑ i : Fin 4, algebraMap F E (c i * lam i) / (Z ^ (q ^ 2) + algebraMap F E (lam i)) = 0 := by
    have h := step (Z ^ q) h1
    rwa [← pow_mul, ← sq] at h
  have h3 :
      ∑ i : Fin 4, algebraMap F E (c i * lam i) / (Z ^ (q ^ 3) + algebraMap F E (lam i)) = 0 := by
    have h := step (Z ^ (q ^ 2)) h2
    rwa [← pow_mul, show q ^ 2 * q = q ^ 3 by ring] at h
  have hsum : ∀ k : Fin 4,
      ∑ i : Fin 4, algebraMap F E (c i * lam i) / (orb k + algebraMap F E (lam i)) = 0 := by
    intro k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  obtain ⟨_, _, hinj⟩ := not_mem_frobeniusPow_two_orbit hdim hZ2
  have hc_mul : ∀ i : Fin 4, algebraMap F E (c i * lam i) = 0 :=
    cauchy_four_eq_zero hinj ((algebraMap F E).injective.comp hlam_inj)
      (fun k i ↦ z_add_alg_ne_zero_of_orbit hdim hZ2 (lam i) k) hsum
  ext i
  have hci : c i * lam i = 0 := (algebraMap F E).injective (by simpa using hc_mul i)
  exact (mul_eq_zero.mp hci).resolve_right (hlam_ne i)

private lemma eq3_linear_elim {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hdim : Module.finrank F E = 4) {Z : E}
    (hZ2 : Z ∉ IntermediateField.frobeniusPow F E 2)
    (hZnorm : Z ^ (Fintype.card F ^ 2 + 1) = 1) {S0 a b : F}
    (heq : algebraMap F E S0 + algebraMap F E a * Z ^ Fintype.card F +
      algebraMap F E b * Z ^ (Fintype.card F ^ 2) = 0) :
    S0 = 0 ∧ a = 0 ∧ b = 0 := by
  set q := Fintype.card F
  obtain ⟨hZ0, _, hinj⟩ := not_mem_frobeniusPow_two_orbit hdim hZ2
  have hZ4 := pow_card_pow_four hdim Z
  have hadd_q (u v : E) : (u + v) ^ q = u ^ q + v ^ q := add_pow_card F u v
  let Z1 := Z ^ q
  let Z2 := Z ^ (q ^ 2)
  let Z3 := Z ^ (q ^ 3)
  have hS0q : (algebraMap F E S0) ^ q = algebraMap F E S0 := algebraMap_pow_card S0
  have haq : (algebraMap F E a) ^ q = algebraMap F E a := algebraMap_pow_card a
  have hbq : (algebraMap F E b) ^ q = algebraMap F E b := algebraMap_pow_card b
  have hZ1q : Z1 ^ q = Z2 := by simp [Z1, Z2, ← pow_mul, ← sq]
  have hZ2q : Z2 ^ q = Z3 := by simp [Z2, Z3, ← pow_mul, show q ^ 2 * q = q ^ 3 by ring]
  have hZ3q : Z3 ^ q = Z := by
    change (Z ^ (q ^ 3)) ^ q = Z
    rw [← pow_mul, show q ^ 3 * q = q ^ 4 by ring]
    exact hZ4
  have e0 : algebraMap F E S0 + algebraMap F E a * Z1 + algebraMap F E b * Z2 = 0 := heq
  have e1 : algebraMap F E S0 + algebraMap F E a * Z2 + algebraMap F E b * Z3 = 0 := by
    have h := congrArg (· ^ q) e0
    rw [zero_pow Fintype.card_pos.ne'] at h
    simp only [hadd_q, mul_pow, hS0q, haq, hbq, hZ1q, hZ2q] at h
    exact h
  have e2 : algebraMap F E S0 + algebraMap F E a * Z3 + algebraMap F E b * Z = 0 := by
    have h := congrArg (· ^ q) e1
    rw [zero_pow Fintype.card_pos.ne'] at h
    simp only [hadd_q, mul_pow, hS0q, haq, hbq, hZ2q, hZ3q] at h
    exact h
  have e3 : algebraMap F E S0 + algebraMap F E a * Z + algebraMap F E b * Z1 = 0 := by
    have h := congrArg (· ^ q) e2
    rw [zero_pow Fintype.card_pos.ne'] at h
    simp only [hadd_q, mul_pow, hS0q, haq, hbq, hZ3q] at h
    exact h
  have hZ2_inv : Z2 = 1 / Z := z_sq_pow_eq_inv (F := F) hZ0 hZnorm
  have hZ3_inv : Z3 = 1 / Z1 := z_cube_pow_eq_inv (F := F) hZ0 hZnorm
  have hZ1_ne : Z1 ≠ 0 := pow_ne_zero _ hZ0
  have hcomb : (algebraMap F E a - algebraMap F E b) * (Z1 - Z2 + Z3 - Z) = 0 := by
    linear_combination (e0 + e2) - (e1 + e3)
  have hfac : Z1 - Z2 + Z3 - Z = -(Z - Z1) * (Z * Z1 - 1) / (Z * Z1) := by
    rw [hZ2_inv, hZ3_inv]
    field_simp
    ring
  have hZ01_ne : Z - Z1 ≠ 0 := sub_ne_zero.mpr fun h ↦
    absurd (hinj (show (![Z, Z1, Z2, Z3] : Fin 4 → E) 0 =
      (![Z, Z1, Z2, Z3] : Fin 4 → E) 1 from h)) (by decide)
  have hZ01_prod_ne : Z * Z1 - 1 ≠ 0 := by
    intro h0
    have hprod1 : Z * Z1 = 1 := by linear_combination h0
    have hprod2 : Z * Z2 = 1 := by rw [hZ2_inv]; field_simp
    have h12 : Z1 = Z2 := mul_left_cancel₀ hZ0 (hprod1.trans hprod2.symm)
    exact absurd (hinj (show (![Z, Z1, Z2, Z3] : Fin 4 → E) 1 =
      (![Z, Z1, Z2, Z3] : Fin 4 → E) 2 from h12)) (by decide)
  have hfac_ne : Z1 - Z2 + Z3 - Z ≠ 0 := by
    rw [hfac]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hZ01_ne) hZ01_prod_ne)
      (mul_ne_zero hZ0 hZ1_ne)
  have hab_alg : algebraMap F E a = algebraMap F E b :=
    sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_right hfac_ne)
  have h13_ne : Z1 - Z3 ≠ 0 := sub_ne_zero.mpr fun h ↦
    absurd (hinj (show (![Z, Z1, Z2, Z3] : Fin 4 → E) 1 =
      (![Z, Z1, Z2, Z3] : Fin 4 → E) 3 from h)) (by decide)
  have ha_mul : algebraMap F E a * (Z1 - Z3) = 0 := by
    linear_combination e0 - e1 + hab_alg * Z2 - hab_alg * Z3
  have ha_alg : algebraMap F E a = 0 := (mul_eq_zero.mp ha_mul).resolve_right h13_ne
  have hb_alg : algebraMap F E b = 0 := hab_alg.symm.trans ha_alg
  have hS0_alg : algebraMap F E S0 = 0 := by
    linear_combination e0 - ha_alg * Z1 - hb_alg * Z2
  exact ⟨(algebraMap F E).injective (by simpa using hS0_alg),
    (algebraMap F E).injective (by simpa using ha_alg),
    (algebraMap F E).injective (by simpa using hb_alg)⟩

/-- Purely algebraic elimination for the normalized Section 4.2 linear system over a degree-four
finite-field extension `E / F`: under the norm-one parameter hypotheses on `Z` and four distinct
nonzero parameters `lam : Fin 4 → F`, any solution `(μ, μ', μ0, μ1, μ1')` over `F` vanishes
identically. -/
theorem eq_zero_of_sistquasi {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hdim : Module.finrank F E = 4) {Y Z Y' Z' : E}
    (hZ2 : Z ∉ IntermediateField.frobeniusPow F E 2)
    (hZnorm : Z ^ (Fintype.card F ^ 2 + 1) = 1)
    (hZgood : Z ^ (3 * Fintype.card F + 3) - 2 * Z ^ (2 * Fintype.card F + 2) +
      Z ^ (2 * Fintype.card F) - Z ^ (Fintype.card F + 1) + Z ^ 2 ≠ 0)
    (hZ' : Z' = Z ^ Fintype.card F)
    (hY : Y = 1 / Z ^ (Fintype.card F ^ 2 + Fintype.card F))
    (hY' : Y' = 1 / Z' ^ (Fintype.card F ^ 2 + Fintype.card F))
    {lam : Fin 4 → F} (hlam_inj : Function.Injective lam) (hlam_ne : ∀ i : Fin 4, lam i ≠ 0)
    {μ μ' μ0 : F} {μ1 μ1' : Fin 4 → F}
    (heq1 : algebraMap F E μ * (Y * Z) + algebraMap F E μ' * (Y' * Z') + algebraMap F E μ0 +
      ∑ i : Fin 4,
        (algebraMap F E (μ1 i) *
          (stepOneD F Y Z (lam i) ^ (Fintype.card F ^ 2 + Fintype.card F + 1) /
            stepOneN F Y Z (lam i) ^ (Fintype.card F + 1)) +
        algebraMap F E (μ1' i) *
          (stepOneD F Y' Z' (lam i) ^ (Fintype.card F ^ 2 + Fintype.card F + 1) /
            stepOneN F Y' Z' (lam i) ^ (Fintype.card F + 1))) = 0)
    (heq2 : algebraMap F E μ * (Y ^ Fintype.card F * Z) +
      algebraMap F E μ' * (Y' ^ Fintype.card F * Z') + algebraMap F E μ0 +
      ∑ i : Fin 4,
        (algebraMap F E (μ1 i) *
          (stepOneD F Y Z (lam i) ^ (Fintype.card F ^ 2 + Fintype.card F) /
            stepOneN F Y Z (lam i) ^ Fintype.card F) +
        algebraMap F E (μ1' i) *
          (stepOneD F Y' Z' (lam i) ^ (Fintype.card F ^ 2 + Fintype.card F) /
            stepOneN F Y' Z' (lam i) ^ Fintype.card F)) = 0)
    (heq3 : algebraMap F E μ * (Y ^ (Fintype.card F ^ 2) * Z) +
      algebraMap F E μ' * (Y' ^ (Fintype.card F ^ 2) * Z') + algebraMap F E μ0 +
      ∑ i : Fin 4,
        (algebraMap F E (μ1 i) * stepOneD F Y Z (lam i) ^ (Fintype.card F ^ 2) +
        algebraMap F E (μ1' i) * stepOneD F Y' Z' (lam i) ^ (Fintype.card F ^ 2)) = 0) :
    μ = 0 ∧ μ' = 0 ∧ μ0 = 0 ∧ μ1 = 0 ∧ μ1' = 0 := by
  set q := Fintype.card F with hq_def
  obtain ⟨hZ0, _, _⟩ := not_mem_frobeniusPow_two_orbit hdim hZ2
  have hZ1_ne : Z ^ q ≠ 0 := pow_ne_zero _ hZ0
  have hZ'2 : Z' ∉ IntermediateField.frobeniusPow F E 2 := hZ' ▸ frob_not_mem_frobeniusPow_two hZ2
  have hZ'norm : Z' ^ (q ^ 2 + 1) = 1 := hZ' ▸ frob_pow_norm_sq_add_one hZnorm
  have hZ2_inv : Z ^ (q ^ 2) = 1 / Z := z_sq_pow_eq_inv (F := F) hZ0 hZnorm
  have hZ'q : Z' ^ q = 1 / Z := by
    rw [hZ', ← pow_mul, ← sq, hZ2_inv]
  have hYZ2 : Y ^ (q ^ 2) * Z = Z ^ q := by
    rw [y_pow_sq_eq_of_norm_sq_add_one hZ0 hZnorm hY, ← hq_def]
    field_simp
  have hY'Z'2 : Y' ^ (q ^ 2) * Z' = Z ^ (q ^ 2) := by
    have hZ'0 : Z' ≠ 0 := hZ' ▸ hZ1_ne
    rw [y_pow_sq_eq_of_norm_sq_add_one hZ'0 hZ'norm hY', ← hq_def, hZ'q, hZ', hZ2_inv]
    field_simp
  let S0 : F := μ0 + ∑ i : Fin 4, μ1 i + ∑ i : Fin 4, μ1' i
  let a : F := μ + ∑ i : Fin 4, μ1 i * lam i
  let b : F := μ' + ∑ i : Fin 4, μ1' i * lam i
  have heq3_lin : algebraMap F E S0 + algebraMap F E a * Z ^ q +
      algebraMap F E b * Z ^ (q ^ 2) = 0 := by
    have hD2 : ∀ i : Fin 4,
        stepOneD F Y Z (lam i) ^ (q ^ 2) = algebraMap F E (lam i) * Z ^ q + 1 :=
      fun i ↦ stepOneD_pow_sq_eq_linear hdim (lam i) hZ2 hZnorm hY
    have hD'2 : ∀ i : Fin 4,
        stepOneD F Y' Z' (lam i) ^ (q ^ 2) = algebraMap F E (lam i) * Z ^ (q ^ 2) + 1 := by
      intro i
      rw [stepOneD_pow_sq_eq_linear hdim (lam i) hZ'2 hZ'norm hY', ← hq_def, hZ'q, hZ2_inv]
    have hs1 : (∑ i : Fin 4, algebraMap F E (μ1 i) * algebraMap F E (lam i)) * Z ^ q =
        ∑ i : Fin 4, algebraMap F E (μ1 i) * (algebraMap F E (lam i) * Z ^ q) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
    have hs2 : (∑ i : Fin 4, algebraMap F E (μ1' i) * algebraMap F E (lam i)) * Z ^ (q ^ 2) =
        ∑ i : Fin 4, algebraMap F E (μ1' i) * (algebraMap F E (lam i) * Z ^ (q ^ 2)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
    simp only [S0, a, b, map_add, map_sum, map_mul]
    rw [← heq3, hYZ2, hY'Z'2]
    simp only [hD2, hD'2, Finset.sum_add_distrib, mul_add, mul_one]
    rw [add_mul, hs1, add_mul, hs2]
    ring
  obtain ⟨hS0, ha, hb⟩ := eq3_linear_elim hdim hZ2 hZnorm heq3_lin
  have hμ0 : algebraMap F E μ0 =
      -(∑ i : Fin 4, algebraMap F E (μ1 i)) - ∑ i : Fin 4, algebraMap F E (μ1' i) := by
    have h := congrArg (algebraMap F E) hS0
    simp only [S0, map_add, map_sum, map_zero] at h
    linear_combination h
  have hμ : algebraMap F E μ = -∑ i : Fin 4, algebraMap F E (μ1 i) * algebraMap F E (lam i) := by
    have h := congrArg (algebraMap F E) ha
    simp only [a, map_add, map_sum, map_mul, map_zero] at h
    linear_combination h
  have hμ' :
      algebraMap F E μ' = -∑ i : Fin 4, algebraMap F E (μ1' i) * algebraMap F E (lam i) := by
    have h := congrArg (algebraMap F E) hb
    simp only [b, map_add, map_sum, map_mul, map_zero] at h
    linear_combination h
  let U : E := ∑ i : Fin 4, algebraMap F E (μ1 i * lam i) / (Z + algebraMap F E (lam i))
  let V : E := ∑ i : Fin 4, algebraMap F E (μ1' i * lam i) / (Z ^ q + algebraMap F E (lam i))
  let a1 : E := -(Z ^ 2 - 1) * (Z - Z ^ q) / Z ^ q
  let b1 : E := -((Z ^ q) ^ 2 - 1) * (Z * Z ^ q - 1)
  let a2 : E := -(Z ^ 2 - 1) * (Z * Z ^ q - 1)
  let b2 : E := ((Z ^ q) ^ 2 - 1) * (Z - Z ^ q) / Z
  have hr1 : ∀ i : Fin 4,
      stepOneD F Y Z (lam i) ^ (q ^ 2 + q + 1) / stepOneN F Y Z (lam i) ^ (q + 1) -
        1 - Y * Z * algebraMap F E (lam i) =
      -algebraMap F E (lam i) * (Z ^ 2 - 1) * (Z - Z ^ q) /
        (Z ^ q * (Z + algebraMap F E (lam i))) :=
    fun i ↦ stepOne_ratio1_sub_of_norm_sq_add_one hdim (lam i) hZ2 hZnorm hY
  have hr1' : ∀ i : Fin 4,
      stepOneD F Y' Z' (lam i) ^ (q ^ 2 + q + 1) / stepOneN F Y' Z' (lam i) ^ (q + 1) -
        1 - Y' * Z' * algebraMap F E (lam i) =
      -algebraMap F E (lam i) * ((Z ^ q) ^ 2 - 1) * (Z * Z ^ q - 1) /
        (Z ^ q + algebraMap F E (lam i)) := by
    intro i
    rw [stepOne_ratio1_sub_of_norm_sq_add_one hdim (lam i) hZ'2 hZ'norm hY', ← hq_def, hZ'q, hZ']
    have hZl : Z ^ q + algebraMap F E (lam i) ≠ 0 :=
      z_add_alg_ne_zero_of_orbit hdim hZ2 (lam i) 1
    field_simp
  have hr2 : ∀ i : Fin 4,
      stepOneD F Y Z (lam i) ^ (q ^ 2 + q) / stepOneN F Y Z (lam i) ^ q -
        1 - Y ^ q * Z * algebraMap F E (lam i) =
      -algebraMap F E (lam i) * (Z ^ 2 - 1) * (Z * Z ^ q - 1) /
        (Z + algebraMap F E (lam i)) :=
    fun i ↦ stepOne_ratio2_sub_of_norm_sq_add_one hdim (lam i) hZ2 hZnorm hY
  have hr2' : ∀ i : Fin 4,
      stepOneD F Y' Z' (lam i) ^ (q ^ 2 + q) / stepOneN F Y' Z' (lam i) ^ q -
        1 - Y' ^ q * Z' * algebraMap F E (lam i) =
      algebraMap F E (lam i) * ((Z ^ q) ^ 2 - 1) * (Z - Z ^ q) /
        (Z * (Z ^ q + algebraMap F E (lam i))) := by
    intro i
    rw [stepOne_ratio2_sub_of_norm_sq_add_one hdim (lam i) hZ'2 hZ'norm hY', ← hq_def, hZ'q, hZ']
    have hZl : Z ^ q + algebraMap F E (lam i) ≠ 0 :=
      z_add_alg_ne_zero_of_orbit hdim hZ2 (lam i) 1
    field_simp
    ring
  have hsum_lam (c : Fin 4 → F) (w : E) :
      (∑ i : Fin 4, algebraMap F E (c i) * algebraMap F E (lam i)) * w =
      ∑ i : Fin 4, algebraMap F E (c i) * (w * algebraMap F E (lam i)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hUV1 : a1 * U + b1 * V = 0 := by
    have hrewrite :
        ∑ i : Fin 4,
          (algebraMap F E (μ1 i) *
            (stepOneD F Y Z (lam i) ^ (q ^ 2 + q + 1) / stepOneN F Y Z (lam i) ^ (q + 1) -
              1 - Y * Z * algebraMap F E (lam i)) +
          algebraMap F E (μ1' i) *
            (stepOneD F Y' Z' (lam i) ^ (q ^ 2 + q + 1) / stepOneN F Y' Z' (lam i) ^ (q + 1) -
              1 - Y' * Z' * algebraMap F E (lam i))) = 0 := by
      calc
        _ = algebraMap F E μ * (Y * Z) + algebraMap F E μ' * (Y' * Z') + algebraMap F E μ0 +
              ∑ i : Fin 4,
                (algebraMap F E (μ1 i) *
                  (stepOneD F Y Z (lam i) ^ (q ^ 2 + q + 1) / stepOneN F Y Z (lam i) ^ (q + 1)) +
                algebraMap F E (μ1' i) *
                  (stepOneD F Y' Z' (lam i) ^ (q ^ 2 + q + 1) /
                    stepOneN F Y' Z' (lam i) ^ (q + 1))) := by
          rw [hμ, hμ', hμ0, neg_mul, neg_mul, hsum_lam μ1 (Y * Z), hsum_lam μ1' (Y' * Z')]
          simp only [mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          ring
        _ = 0 := heq1
    simp only [hr1, hr1', Finset.sum_add_distrib] at hrewrite
    have hterm1 : ∀ i : Fin 4,
        algebraMap F E (μ1 i) *
          (-algebraMap F E (lam i) * (Z ^ 2 - 1) * (Z - Z ^ q) /
            (Z ^ q * (Z + algebraMap F E (lam i)))) =
        a1 * (algebraMap F E (μ1 i * lam i) / (Z + algebraMap F E (lam i))) := by
      intro i
      have hZlam : Z + algebraMap F E (lam i) ≠ 0 := z_add_alg_ne_zero_of_orbit hdim hZ2 (lam i) 0
      rw [map_mul]
      dsimp only [a1]
      field_simp
    have hterm1' : ∀ i : Fin 4,
        algebraMap F E (μ1' i) *
          (-algebraMap F E (lam i) * ((Z ^ q) ^ 2 - 1) * (Z * Z ^ q - 1) /
            (Z ^ q + algebraMap F E (lam i))) =
        b1 * (algebraMap F E (μ1' i * lam i) / (Z ^ q + algebraMap F E (lam i))) := by
      intro i
      have hZl : Z ^ q + algebraMap F E (lam i) ≠ 0 :=
        z_add_alg_ne_zero_of_orbit hdim hZ2 (lam i) 1
      rw [map_mul]
      dsimp only [b1]
      field_simp
    simp only [hterm1, hterm1', ← Finset.mul_sum] at hrewrite
    exact hrewrite
  have hUV2 : a2 * U + b2 * V = 0 := by
    have hrewrite :
        ∑ i : Fin 4,
          (algebraMap F E (μ1 i) *
            (stepOneD F Y Z (lam i) ^ (q ^ 2 + q) / stepOneN F Y Z (lam i) ^ q -
              1 - Y ^ q * Z * algebraMap F E (lam i)) +
          algebraMap F E (μ1' i) *
            (stepOneD F Y' Z' (lam i) ^ (q ^ 2 + q) / stepOneN F Y' Z' (lam i) ^ q -
              1 - Y' ^ q * Z' * algebraMap F E (lam i))) = 0 := by
      calc
        _ = algebraMap F E μ * (Y ^ q * Z) + algebraMap F E μ' * (Y' ^ q * Z') +
              algebraMap F E μ0 +
              ∑ i : Fin 4,
                (algebraMap F E (μ1 i) *
                  (stepOneD F Y Z (lam i) ^ (q ^ 2 + q) / stepOneN F Y Z (lam i) ^ q) +
                algebraMap F E (μ1' i) *
                  (stepOneD F Y' Z' (lam i) ^ (q ^ 2 + q) /
                    stepOneN F Y' Z' (lam i) ^ q)) := by
          rw [hμ, hμ', hμ0, neg_mul, neg_mul,
            hsum_lam μ1 (Y ^ q * Z), hsum_lam μ1' (Y' ^ q * Z')]
          simp only [mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          ring
        _ = 0 := heq2
    simp only [hr2, hr2', Finset.sum_add_distrib] at hrewrite
    have hterm2 : ∀ i : Fin 4,
        algebraMap F E (μ1 i) *
          (-algebraMap F E (lam i) * (Z ^ 2 - 1) * (Z * Z ^ q - 1) /
            (Z + algebraMap F E (lam i))) =
        a2 * (algebraMap F E (μ1 i * lam i) / (Z + algebraMap F E (lam i))) := by
      intro i
      have hZlam : Z + algebraMap F E (lam i) ≠ 0 := z_add_alg_ne_zero_of_orbit hdim hZ2 (lam i) 0
      rw [map_mul]
      dsimp only [a2]
      field_simp
    have hterm2' : ∀ i : Fin 4,
        algebraMap F E (μ1' i) *
          (algebraMap F E (lam i) * ((Z ^ q) ^ 2 - 1) * (Z - Z ^ q) /
            (Z * (Z ^ q + algebraMap F E (lam i)))) =
        b2 * (algebraMap F E (μ1' i * lam i) / (Z ^ q + algebraMap F E (lam i))) := by
      intro i
      have hZl : Z ^ q + algebraMap F E (lam i) ≠ 0 :=
        z_add_alg_ne_zero_of_orbit hdim hZ2 (lam i) 1
      rw [map_mul]
      dsimp only [b2]
      field_simp
    simp only [hterm2, hterm2', ← Finset.mul_sum] at hrewrite
    exact hrewrite
  have hdet_eq : a1 * b2 - a2 * b1 =
      -(Z ^ 2 - 1) * ((Z ^ q) ^ 2 - 1) *
        (Z ^ (3 * q + 3) - 2 * Z ^ (2 * q + 2) + Z ^ (2 * q) - Z ^ (q + 1) + Z ^ 2) /
        (Z * Z ^ q) := by
    have h1 : Z ^ (3 * q + 3) = Z ^ 3 * (Z ^ q) ^ 3 := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    have h2 : Z ^ (2 * q + 2) = Z ^ 2 * (Z ^ q) ^ 2 := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    have h3 : Z ^ (2 * q) = (Z ^ q) ^ 2 := by
      rw [← pow_mul, mul_comm]
    have h4 : Z ^ (q + 1) = Z * Z ^ q := by
      rw [add_comm, pow_add, pow_one]
    rw [h1, h2, h3, h4]
    dsimp only [a1, b1, a2, b2]
    field_simp
    ring
  have hZsq : Z ^ 2 - 1 ≠ 0 := sq_sub_one_ne_zero_of_not_mem_frobeniusPow_two hdim hZ2
  have hZ'sq : (Z ^ q) ^ 2 - 1 ≠ 0 :=
    sq_sub_one_ne_zero_of_not_mem_frobeniusPow_two hdim (frob_not_mem_frobeniusPow_two hZ2)
  have hdet_ne : a1 * b2 - a2 * b1 ≠ 0 := by
    rw [hdet_eq]
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hZsq) hZ'sq) hZgood)
      (mul_ne_zero hZ0 hZ1_ne)
  have hU0 : U = 0 := by
    have hmul : (a1 * b2 - a2 * b1) * U = 0 := by linear_combination b2 * hUV1 - b1 * hUV2
    exact (mul_eq_zero.mp hmul).resolve_left hdet_ne
  have hV0 : V = 0 := by
    have hmul : (a1 * b2 - a2 * b1) * V = 0 := by linear_combination a1 * hUV2 - a2 * hUV1
    exact (mul_eq_zero.mp hmul).resolve_left hdet_ne
  have hμ1 : μ1 = 0 := cauchy_sum_vanish_of_base hdim hZ2 hlam_inj hlam_ne hU0
  have hμ1' : μ1' = 0 :=
    cauchy_sum_vanish_of_base hdim (frob_not_mem_frobeniusPow_two hZ2) hlam_inj hlam_ne hV0
  have hμ_zero : μ = 0 := (algebraMap F E).injective (by simp [hμ, hμ1])
  have hμ'_zero : μ' = 0 := (algebraMap F E).injective (by simp [hμ', hμ1'])
  have hμ0_zero : μ0 = 0 := (algebraMap F E).injective (by simp [hμ0, hμ1, hμ1'])
  exact ⟨hμ_zero, hμ'_zero, hμ0_zero, hμ1, hμ1'⟩

end AlgebraicElimination

end Papers.arxiv_2201_08242
