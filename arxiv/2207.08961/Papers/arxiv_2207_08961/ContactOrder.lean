module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Sola, "A note on polydegree $(n,1)$
   rational inner functions, slice matrices, and singularities", arXiv:2207.08961,
   https://arxiv.org/abs/2207.08961, DOI: https://doi.org/10.1007/s00013-022-01812-3. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08961.LocalIntegrability
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Div

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Contact Order and Automatic Bidisc Finiteness for Polydegree $(n, 1)$ RIFs

This module develops the two-variable ($d = 2$) slice-determinant theory for bidegree $(n_1, 1)$
rational inner functions on `unitPolydisc 2`, proves automatic finiteness of boundary singularities
in two variables via the resultant identity, and establishes the algebraic and analytic contact
order `2K` together with its exact relation to the local $z_2$-derivative integrability index. All
declarations live in `namespace Papers.arxiv_2207_08961`.

## Main declarations

* **Univariate slice determinant and bidisc finiteness**: `mvPolyFinOneEquiv`, `sliceDetUnivar`,
  `eval_sliceDetUnivar`, `natDegree_finSuccEquiv'_last_eq_one`,
  `sliceDetPoly_ne_zero_of_irreducible`, `sliceDetUnivar_ne_zero_of_irreducible`,
  `sliceDetUnivar_ne_zero`, `finite_polydiscSingularitySet_of_bidisc`,
  `isFiniteSingularityPoly_of_bidisc`.
* **Contact order and local derivative integrability index**: `contactOrder`, `HasContactOrderAt`,
  `rootMultiplicity_sliceDetUnivar_eq_contactOrder`, `hasContactOrderAt_iff_rootMultiplicity`,
  `exists_pos_two_mul_contactOrder`, `isLocalLpDerivAt_iff_lt_one_add_inv_contactOrder`,
  `localDerivIntegrabilityIndex_eq_one_add_inv_contactOrder`, `rootMultiplicity_pow_eq`,
  `rootMultiplicity_sliceDetUnivar_pow`.

## Source correspondence

In `main.tex` (`arXiv:2207.08961`):

* Section 3 Bézout finiteness remark (`main.tex:245`): `finite_polydiscSingularitySet_of_bidisc`,
  `isFiniteSingularityPoly_of_bidisc`.
* Section 3 $z_2$-contact order $2K$ and multiplicativity under powers (`main.tex:245-250`):
  `contactOrder`, `HasContactOrderAt`, `hasContactOrderAt_iff_rootMultiplicity`,
  `exists_pos_two_mul_contactOrder`, `localDerivIntegrabilityIndex_eq_one_add_inv_contactOrder`,
  `rootMultiplicity_sliceDetUnivar_pow`.

## Formalization Notes

None in this module (the Definition 1 global-index erratum witness is proved in
`Papers.arxiv_2207_08961.BPSExample`).
-/

public section

namespace Papers.arxiv_2207_08961

open MvPolynomial Complex Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology

/-! ### Univariate slice determinant and automatic finiteness in the bidisc -/

section UnivariateSliceDet

/-- The canonical $\mathbb{C}$-algebra equivalence identifying `MvPolynomial (Fin 1) ℂ` with
univariate polynomials `Polynomial ℂ`. -/
noncomputable def mvPolyFinOneEquiv : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)

theorem mvPolyFinOneEquiv_def :
    mvPolyFinOneEquiv = MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) := by rfl

@[simp]
theorem mvPolyFinOneEquiv_C (a : ℂ) : mvPolyFinOneEquiv (C a) = Polynomial.C a := by
  rw [mvPolyFinOneEquiv_def, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
  rfl

@[simp]
theorem mvPolyFinOneEquiv_X (i : Fin 1) : mvPolyFinOneEquiv (X i) = Polynomial.X := by
  have hi : i = default := Subsingleton.elim i default
  subst hi
  rw [mvPolyFinOneEquiv_def, MvPolynomial.X, MvPolynomial.uniqueAlgEquiv_monomial]
  simp [Polynomial.X]

/-- Evaluating `mvPolyFinOneEquiv q` at `z : ℂ` equals evaluating `q` at `fun _ : Fin 1 ↦ z`. -/
@[simp]
theorem eval_mvPolyFinOneEquiv (q : MvPolynomial (Fin 1) ℂ) (z : ℂ) :
    Polynomial.eval z (mvPolyFinOneEquiv q) = eval (fun _ : Fin 1 ↦ z) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Evaluating `mvPolyFinOneEquiv.symm f` at `ξ : Fin 1 → ℂ` equals `Polynomial.eval (ξ 0) f`. -/
@[simp]
theorem eval_mvPolyFinOneEquiv_symm (f : Polynomial ℂ) (ξ : Fin 1 → ℂ) :
    eval ξ (mvPolyFinOneEquiv.symm f) = Polynomial.eval (ξ 0) f := by
  have hξ : ξ = fun _ : Fin 1 ↦ ξ 0 := by ext i; rw [Subsingleton.elim i 0]
  conv_lhs => rw [hξ, ← eval_mvPolyFinOneEquiv]
  simp

/-- The univariate slice determinant polynomial `P_φ(z₁) ∈ ℂ[X]` of a two-variable polynomial
`p : MvPolynomial (Fin 2) ℂ` and phase factor `c : ℂ`. -/
noncomputable def sliceDetUnivar (p : MvPolynomial (Fin 2) ℂ) (c : ℂ) : Polynomial ℂ :=
  mvPolyFinOneEquiv (sliceDetPoly p c)

theorem sliceDetUnivar_def (p : MvPolynomial (Fin 2) ℂ) (c : ℂ) :
    sliceDetUnivar p c = mvPolyFinOneEquiv (sliceDetPoly p c) := by rfl

/-- Evaluating `sliceDetUnivar p c` at `z : ℂ` gives `sliceDet p c (fun _ ↦ z)`. -/
@[simp]
theorem eval_sliceDetUnivar (p : MvPolynomial (Fin 2) ℂ) (c z : ℂ) :
    Polynomial.eval z (sliceDetUnivar p c) = sliceDet p c (fun _ : Fin 1 ↦ z) := by
  rw [sliceDetUnivar_def, eval_mvPolyFinOneEquiv, eval_sliceDetPoly]

/-- Scaling identity `sliceDetPoly p c = C c * sliceDetPoly p 1`. -/
theorem sliceDetPoly_eq_C_mul {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ) :
    sliceDetPoly p c = C c * sliceDetPoly p 1 := by
  rw [sliceDetPoly_eq, sliceDetPoly_eq]
  simp only [map_one, one_mul]
  ring

/-- Scaling identity `sliceDetUnivar p c = Polynomial.C c * sliceDetUnivar p 1`. -/
theorem sliceDetUnivar_eq_C_mul (p : MvPolynomial (Fin 2) ℂ) (c : ℂ) :
    sliceDetUnivar p c = Polynomial.C c * sliceDetUnivar p 1 := by
  rw [sliceDetUnivar_def, sliceDetPoly_eq_C_mul, map_mul, mvPolyFinOneEquiv_C, sliceDetUnivar_def]

/-- **Resultant identity** in the last variable: when `p.degreeOf (Fin.last m) = 1`,
`rename Fin.castSucc (sliceRefl₁ p) * p - rename Fin.castSucc (slicePoly₂ p) * p.reflection`
equals `rename Fin.castSucc (sliceDetPoly p 1)`. -/
theorem rename_sliceDetPoly_one_eq {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hdeg : p.degreeOf (Fin.last m) = 1) :
    rename Fin.castSucc (sliceRefl₁ p) * p -
        rename Fin.castSucc (slicePoly₂ p) * p.reflection =
      rename Fin.castSucc (sliceDetPoly p 1) := by
  conv_lhs => arg 1; arg 2; rw [eq_slicePoly₁_add_X_mul_slicePoly₂ hdeg.le]
  conv_lhs => arg 2; arg 2; rw [reflection_eq_sliceRefl₂_add_X_mul_sliceRefl₁ hdeg]
  simp only [sliceDetPoly_eq, map_sub, map_mul, map_one, one_mul]
  ring

private lemma finSuccEquiv'_last_rename_castSucc {m : ℕ} (q : MvPolynomial (Fin m) ℂ) :
    finSuccEquiv' ℂ (Fin.last m) (rename Fin.castSucc q) = Polynomial.C q := by
  simpa [Fin.succAbove_last] using finSuccEquiv'_rename_succAbove (R := ℂ) (Fin.last m) q

private lemma finSuccEquiv'_last_eq_linear {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hdeg : p.degreeOf (Fin.last m) ≤ 1) :
    finSuccEquiv' ℂ (Fin.last m) p =
      Polynomial.C (slicePoly₂ p) * Polynomial.X + Polynomial.C (slicePoly₁ p) := by
  conv_lhs => arg 2; rw [eq_slicePoly₁_add_X_mul_slicePoly₂ hdeg]
  rw [map_add, map_mul, finSuccEquiv'_last_rename_castSucc, finSuccEquiv'_last_rename_castSucc,
    finSuccEquiv'_X_self]
  ring

private lemma degreeOf_rename_castSucc_last {m : ℕ} (q : MvPolynomial (Fin m) ℂ) :
    (rename Fin.castSucc q).degreeOf (Fin.last m) = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  conv_lhs => rw [q.as_sum, map_sum]
  refine (degreeOf_sum_le (Fin.last m) _ _).trans (Finset.sup_le fun s _ ↦ ?_)
  rw [rename_monomial]
  by_cases hc : q.coeff s = 0
  · rw [hc, map_zero, degreeOf_zero]
  · rw [degreeOf_monomial_eq _ _ hc, Finsupp.mapDomain_of_notMem_range]
    rintro ⟨j, hj⟩; exact (Fin.castSucc_lt_last j).ne hj

private lemma slicePoly₂_ne_zero_of_degreeOf_last_eq_one {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hdeg : p.degreeOf (Fin.last m) = 1) :
    slicePoly₂ p ≠ 0 := by
  intro h2
  have hp_eq : p = rename Fin.castSucc (slicePoly₁ p) := by
    have h := eq_slicePoly₁_add_X_mul_slicePoly₂ hdeg.le
    simpa [h2] using h
  have h0 : p.degreeOf (Fin.last m) = 0 := by
    rw [hp_eq]
    exact degreeOf_rename_castSucc_last (slicePoly₁ p)
  exact one_ne_zero (hdeg.symm.trans h0)

/-- If `p : MvPolynomial (Fin (m + 1)) ℂ` has degree `1` in `Fin.last m`, then its image under
`finSuccEquiv' ℂ (Fin.last m)` has univariate degree `1`. -/
theorem natDegree_finSuccEquiv'_last_eq_one {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hdeg : p.degreeOf (Fin.last m) = 1) :
    (finSuccEquiv' ℂ (Fin.last m) p).natDegree = 1 := by
  rw [finSuccEquiv'_last_eq_linear hdeg.le]
  have h1 : (Polynomial.C (slicePoly₂ p) * Polynomial.X).natDegree = 1 :=
    Polynomial.natDegree_C_mul_X _ (slicePoly₂_ne_zero_of_degreeOf_last_eq_one hdeg)
  have h0 : (Polynomial.C (slicePoly₁ p)).natDegree < 1 := by
    rw [Polynomial.natDegree_C]; exact zero_lt_one
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (h1.symm ▸ h0), h1]

/-- For any irreducible atoral polynomial `p : MvPolynomial (Fin (m + 1)) ℂ` of degree `1` in
`Fin.last m` and any `c ≠ 0`, `sliceDetPoly p c ≠ 0` without assuming finite singularities. -/
theorem sliceDetPoly_ne_zero_of_irreducible {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hirr : Irreducible p) (hator : p.IsAtoral) (hdeg : p.degreeOf (Fin.last m) = 1)
    {c : ℂ} (hc : c ≠ 0) :
    sliceDetPoly p c ≠ 0 := by
  rw [sliceDetPoly_eq_C_mul]
  refine mul_ne_zero (by simpa using hc) fun h0 ↦ ?_
  have hres := rename_sliceDetPoly_one_eq hdeg
  rw [h0, map_zero, sub_eq_zero] at hres
  have hdvd : p ∣ rename Fin.castSucc (slicePoly₂ p) * p.reflection :=
    ⟨rename Fin.castSucc (sliceRefl₁ p), by rw [← hres, mul_comm]⟩
  have hprime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  rcases hprime.dvd_or_dvd hdvd with hdvd2 | hdvd_refl
  · obtain ⟨q, hq⟩ := hdvd2
    have hmap := congrArg (finSuccEquiv' ℂ (Fin.last m)) hq
    rw [finSuccEquiv'_last_rename_castSucc, map_mul] at hmap
    have h2ne : Polynomial.C (slicePoly₂ p) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (slicePoly₂_ne_zero_of_degreeOf_last_eq_one hdeg)
    have hpne : finSuccEquiv' ℂ (Fin.last m) p ≠ 0 := fun hp0 ↦ by
      rw [hp0, zero_mul] at hmap; exact h2ne hmap
    have hqne : finSuccEquiv' ℂ (Fin.last m) q ≠ 0 := fun hq0 ↦ by
      rw [hq0, mul_zero] at hmap; exact h2ne hmap
    have hnd := congrArg Polynomial.natDegree hmap
    rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hpne hqne,
      natDegree_finSuccEquiv'_last_eq_one hdeg] at hnd
    omega
  · exact hirr.not_isUnit (hator dvd_rfl hdvd_refl)

/-- Univariate nonvanishing of `sliceDetUnivar p c` for irreducible atoral bidegree `(n₁, 1)`
polynomials. -/
theorem sliceDetUnivar_ne_zero_of_irreducible {p : MvPolynomial (Fin 2) ℂ}
    (hirr : Irreducible p) (hator : p.IsAtoral) (hdeg : p.degreeOf (Fin.last 1) = 1)
    {c : ℂ} (hc : c ≠ 0) :
    sliceDetUnivar p c ≠ 0 := by
  rw [sliceDetUnivar_def]
  exact fun h0 ↦ sliceDetPoly_ne_zero_of_irreducible hirr hator hdeg hc
    (mvPolyFinOneEquiv.injective (by simpa using h0))

/-- For a finite-singularity bidegree `(n₁, 1)` polynomial `p` and `c ≠ 0`,
`sliceDetUnivar p c ≠ 0`. -/
theorem sliceDetUnivar_ne_zero {p : MvPolynomial (Fin 2) ℂ}
    (hp : IsFiniteSingularityPoly p) {c : ℂ} (hc : c ≠ 0) :
    sliceDetUnivar p c ≠ 0 :=
  sliceDetUnivar_ne_zero_of_irreducible hp.1 hp.2.2.1 hp.2.2.2.1 hc

private lemma eval_slicePoly₁_or_slicePoly₂_ne_zero_of_irreducible {p : MvPolynomial (Fin 2) ℂ}
    (hirr : Irreducible p) (hdeg : p.degreeOf (Fin.last 1) = 1) (ξ : ℂ) :
    eval (fun _ : Fin 1 ↦ ξ) (slicePoly₁ p) ≠ 0 ∨
      eval (fun _ : Fin 1 ↦ ξ) (slicePoly₂ p) ≠ 0 := by
  by_contra hboth
  push Not at hboth
  obtain ⟨h1, h2⟩ := hboth
  have hd1 : Polynomial.X - Polynomial.C ξ ∣ mvPolyFinOneEquiv (slicePoly₁ p) :=
    Polynomial.dvd_iff_isRoot.mpr (by rwa [Polynomial.IsRoot, eval_mvPolyFinOneEquiv])
  have hd2 : Polynomial.X - Polynomial.C ξ ∣ mvPolyFinOneEquiv (slicePoly₂ p) :=
    Polynomial.dvd_iff_isRoot.mpr (by rwa [Polynomial.IsRoot, eval_mvPolyFinOneEquiv])
  let lin : MvPolynomial (Fin 1) ℂ := X 0 - C ξ
  have hlin_map : mvPolyFinOneEquiv lin = Polynomial.X - Polynomial.C ξ := by
    simp [lin]
  have hd1' : lin ∣ slicePoly₁ p := by
    obtain ⟨q1, hq1⟩ := hd1
    refine ⟨mvPolyFinOneEquiv.symm q1, mvPolyFinOneEquiv.injective ?_⟩
    simp [hlin_map, hq1]
  have hd2' : lin ∣ slicePoly₂ p := by
    obtain ⟨q2, hq2⟩ := hd2
    refine ⟨mvPolyFinOneEquiv.symm q2, mvPolyFinOneEquiv.injective ?_⟩
    simp [hlin_map, hq2]
  have hdvd_p : rename Fin.castSucc lin ∣ p := by
    rw [eq_slicePoly₁_add_X_mul_slicePoly₂ hdeg.le]
    exact dvd_add (map_dvd (rename Fin.castSucc) hd1')
      (dvd_mul_of_dvd_right (map_dvd (rename Fin.castSucc) hd2') _)
  obtain ⟨q, hq⟩ := hdvd_p
  rcases hirr.isUnit_or_isUnit hq with hlin_u | hq_u
  · obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hlin_u
    have hev := congrArg (eval (fun _ : Fin 2 ↦ ξ)) hu
    simp [lin] at hev
  · have hmap := congrArg (finSuccEquiv' ℂ (Fin.last 1)) hq
    rw [map_mul, finSuccEquiv'_last_rename_castSucc] at hmap
    have hqu : IsUnit (finSuccEquiv' ℂ (Fin.last 1) q) := hq_u.map _
    have hqdeg : (finSuccEquiv' ℂ (Fin.last 1) q).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit hqu
    have hpdeg : (finSuccEquiv' ℂ (Fin.last 1) p).natDegree ≤ 0 := by
      rw [hmap]
      exact (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_C, hqdeg])
    rw [natDegree_finSuccEquiv'_last_eq_one hdeg] at hpdeg
    omega

/-- **Automatic finiteness of bidisc singularities** (Bézout remark in Section 3): any
irreducible, polydisc-stable, atoral bidegree `(n₁, 1)` polynomial `p : MvPolynomial (Fin 2) ℂ`
automatically has finitely many boundary singularities on `polytorus (Fin 2)`. -/
theorem finite_polydiscSingularitySet_of_bidisc {p : MvPolynomial (Fin 2) ℂ}
    (hirr : Irreducible p) (hstab : p.IsStableOnPolydisc) (hator : p.IsAtoral)
    (hdeg : p.degreeOf (Fin.last 1) = 1) {c : ℂ} (hc : ‖c‖ = 1) :
    (polydiscSingularitySet (ratInner p c 0)).Finite := by
  have hP_ne : sliceDetUnivar p 1 ≠ 0 :=
    sliceDetUnivar_ne_zero_of_irreducible hirr hator hdeg one_ne_zero
  let R : Finset ℂ := (sliceDetUnivar p 1).roots.toFinset
  let g : ℂ → Fin 2 → ℂ := fun ξ ↦
    Fin.snoc (fun _ : Fin 1 ↦ ξ)
      (-(eval (fun _ : Fin 1 ↦ ξ) (slicePoly₁ p) / eval (fun _ : Fin 1 ↦ ξ) (slicePoly₂ p)))
  refine ((Finset.finite_toSet R).image g).subset fun ζ hζ ↦ ?_
  rw [polydiscSingularitySet_ratInner_eq hstab hator hc 0 fun _ _ ↦ rfl] at hζ
  obtain ⟨hζ_tor, hζ_zero⟩ := hζ
  let ξ : ℂ := ζ 0
  let η : ℂ := ζ 1
  have hξ_norm : ‖ξ‖ = 1 := mem_polytorus_iff.mp hζ_tor 0
  have hη_norm : ‖η‖ = 1 := mem_polytorus_iff.mp hζ_tor 1
  have hζ_snoc : ζ = Fin.snoc (fun _ : Fin 1 ↦ ξ) η := by
    ext i; fin_cases i <;> rfl
  have hlin : eval (fun _ : Fin 1 ↦ ξ) (slicePoly₁ p) +
      η * eval (fun _ : Fin 1 ↦ ξ) (slicePoly₂ p) = 0 := by
    have h := hζ_zero
    rwa [hζ_snoc, eval_snoc_eq_of_degreeOf_last_le_one hdeg.le] at h
  have h2_ne : eval (fun _ : Fin 1 ↦ ξ) (slicePoly₂ p) ≠ 0 := by
    intro h2
    have h1 : eval (fun _ : Fin 1 ↦ ξ) (slicePoly₁ p) = 0 := by simpa [h2] using hlin
    exact (eval_slicePoly₁_or_slicePoly₂_ne_zero_of_irreducible hirr hdeg ξ).elim
      (fun hn ↦ hn h1) (fun hn ↦ hn h2)
  have hη_eq : η = -(eval (fun _ : Fin 1 ↦ ξ) (slicePoly₁ p) /
      eval (fun _ : Fin 1 ↦ ξ) (slicePoly₂ p)) := by
    field_simp [h2_ne]
    linear_combination hlin
  have hnorm_eq : ‖eval (fun _ : Fin 1 ↦ ξ) (slicePoly₁ p)‖ =
      ‖eval (fun _ : Fin 1 ↦ ξ) (slicePoly₂ p)‖ := by
    have h1eq : eval (fun _ : Fin 1 ↦ ξ) (slicePoly₁ p) =
        -(η * eval (fun _ : Fin 1 ↦ ξ) (slicePoly₂ p)) := eq_neg_of_add_eq_zero_left hlin
    rw [h1eq, norm_neg, norm_mul, hη_norm, one_mul]
  have hξ_tor : (fun _ : Fin 1 ↦ ξ) ∈ polytorus (Fin 1) :=
    mem_polytorus_iff.mpr fun _ ↦ hξ_norm
  have hroot : Polynomial.IsRoot (sliceDetUnivar p 1) ξ := by
    rw [Polynomial.IsRoot, eval_sliceDetUnivar, sliceDet_eq_polytorus p 1 hξ_tor,
      norm_eval_sliceRefl₁_polytorus p hξ_tor, norm_eval_sliceRefl₂_polytorus p hξ_tor,
      hnorm_eq, sub_self, Complex.ofReal_zero, mul_zero]
  refine ⟨ξ, ?_, ?_⟩
  · exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr hroot))
  · simp only [g, ← hη_eq, ← hζ_snoc]

/-- In dimension `d = 2`, a nonempty boundary singularity set suffices for
`IsFiniteSingularityPoly p` whenever `p` is irreducible, polydisc-stable, atoral, and has
degree `1` in `Fin.last 1`. -/
theorem isFiniteSingularityPoly_of_bidisc {p : MvPolynomial (Fin 2) ℂ}
    (hirr : Irreducible p) (hstab : p.IsStableOnPolydisc) (hator : p.IsAtoral)
    (hdeg : p.degreeOf (Fin.last 1) = 1)
    (hne : (polydiscSingularitySet (ratInner p 1 0)).Nonempty) :
    IsFiniteSingularityPoly p :=
  ⟨hirr, hstab, hator, hdeg, hne,
    finite_polydiscSingularitySet_of_bidisc hirr hstab hator hdeg norm_one⟩

end UnivariateSliceDet

/-! ### Two-variable $z_2$-contact order and exact local integrability index -/

section ContactOrder

/-- The $z_2$-contact order of a bidegree `(n₁, 1)` polynomial `p : MvPolynomial (Fin 2) ℂ` at
`ζ : Fin 2 → ℂ`, defined algebraically as the vanishing multiplicity of `sliceDetUnivar p 1`
at `ζ 0`. -/
noncomputable def contactOrder (p : MvPolynomial (Fin 2) ℂ) (ζ : Fin 2 → ℂ) : ℕ :=
  (sliceDetUnivar p 1).rootMultiplicity (ζ 0)

theorem contactOrder_def (p : MvPolynomial (Fin 2) ℂ) (ζ : Fin 2 → ℂ) :
    contactOrder p ζ = (sliceDetUnivar p 1).rootMultiplicity (ζ 0) := by rfl

/-- The root multiplicity of `sliceDetUnivar p c` at `ζ 0` equals `contactOrder p ζ` for every
nonzero phase factor `c`. -/
theorem rootMultiplicity_sliceDetUnivar_eq_contactOrder (p : MvPolynomial (Fin 2) ℂ)
    {c : ℂ} (hc : c ≠ 0) (ζ : Fin 2 → ℂ) :
    (sliceDetUnivar p c).rootMultiplicity (ζ 0) = contactOrder p ζ := by
  rw [sliceDetUnivar_eq_C_mul, Polynomial.rootMultiplicity_C_mul hc, contactOrder_def]

/-- Analytic asymptotic predicate for $z_2$-contact order `K2` at `θ₀ : AddCircle (1 : ℝ)`:
`1 - ‖sliceZeroPole p (fun _ ↦ circleChar (θ₀ + t))‖ ^ 2 ≍ |t| ^ K2` for small real `t`. -/
def HasContactOrderAt (p : MvPolynomial (Fin 2) ℂ) (θ₀ : AddCircle (1 : ℝ)) (K2 : ℕ) : Prop :=
  ∃ c₁ c₂ ε : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < ε ∧ ∀ t : ℝ, |t| < ε →
    c₁ * |t| ^ K2 ≤
      1 - ‖sliceZeroPole p
        (fun _ ↦ PolydiscHardyCore.circleChar (θ₀ + (t : AddCircle (1 : ℝ))))‖ ^ 2 ∧
    1 - ‖sliceZeroPole p
        (fun _ ↦ PolydiscHardyCore.circleChar (θ₀ + (t : AddCircle (1 : ℝ))))‖ ^ 2 ≤
      c₂ * |t| ^ K2

theorem hasContactOrderAt_def (p : MvPolynomial (Fin 2) ℂ) (θ₀ : AddCircle (1 : ℝ)) (K2 : ℕ) :
    HasContactOrderAt p θ₀ K2 =
      (∃ c₁ c₂ ε : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < ε ∧ ∀ t : ℝ, |t| < ε →
        c₁ * |t| ^ K2 ≤
          1 - ‖sliceZeroPole p
            (fun _ ↦ PolydiscHardyCore.circleChar (θ₀ + (t : AddCircle (1 : ℝ))))‖ ^ 2 ∧
        1 - ‖sliceZeroPole p
            (fun _ ↦ PolydiscHardyCore.circleChar (θ₀ + (t : AddCircle (1 : ℝ))))‖ ^ 2 ≤
          c₂ * |t| ^ K2) := by rfl

@[simp, grind =]
theorem hasContactOrderAt_iff {p : MvPolynomial (Fin 2) ℂ} {θ₀ : AddCircle (1 : ℝ)} {K2 : ℕ} :
    HasContactOrderAt p θ₀ K2 ↔
      (∃ c₁ c₂ ε : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < ε ∧ ∀ t : ℝ, |t| < ε →
        c₁ * |t| ^ K2 ≤
          1 - ‖sliceZeroPole p
            (fun _ ↦ PolydiscHardyCore.circleChar (θ₀ + (t : AddCircle (1 : ℝ))))‖ ^ 2 ∧
        1 - ‖sliceZeroPole p
            (fun _ ↦ PolydiscHardyCore.circleChar (θ₀ + (t : AddCircle (1 : ℝ))))‖ ^ 2 ≤
          c₂ * |t| ^ K2) := by rfl

/-- Multiplicativity of `Polynomial.rootMultiplicity` under powers of a nonzero complex
polynomial. -/
theorem rootMultiplicity_pow_eq (P : Polynomial ℂ) (ξ : ℂ) (N : ℕ) (hP : P ≠ 0) :
    (P ^ N).rootMultiplicity ξ = N * P.rootMultiplicity ξ := by
  induction N with
  | zero =>
    rw [pow_zero, zero_mul]
    simpa only [map_one] using Polynomial.rootMultiplicity_C (1 : ℂ) ξ
  | succ n ih =>
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hP) hP), ih]
    ring

/-- Multiplicativity of the vanishing order of `sliceDetUnivar p c` under powers `^ N`. -/
theorem rootMultiplicity_sliceDetUnivar_pow (p : MvPolynomial (Fin 2) ℂ) (c ξ : ℂ) (N : ℕ)
    (hP : sliceDetUnivar p c ≠ 0) :
    ((sliceDetUnivar p c) ^ N).rootMultiplicity ξ =
      N * (sliceDetUnivar p c).rootMultiplicity ξ :=
  rootMultiplicity_pow_eq (sliceDetUnivar p c) ξ N hP

private lemma norm_exp_two_pi_I_sub_one (t : ℝ) :
    ‖Complex.exp ((2 * Real.pi * Complex.I) * (t : ℂ)) - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
  let a : ℂ := ((Real.pi * t : ℝ) : ℂ) * Complex.I
  have h1 : (2 * Real.pi * Complex.I) * (t : ℂ) = a + a := by
    dsimp [a]; push_cast; ring
  have hfact : Complex.exp (a + a) - 1 = Complex.exp a * (Complex.exp a - Complex.exp (-a)) := by
    have hmul : Complex.exp a * Complex.exp (-a) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [Complex.exp_add, mul_sub, hmul]
  have hsin : Complex.exp a - Complex.exp (-a) =
      2 * Complex.I * ((Real.sin (Real.pi * t) : ℝ) : ℂ) := by
    have hcs : Complex.sin ((Real.pi * t : ℝ) : ℂ) = ((Real.sin (Real.pi * t) : ℝ) : ℂ) :=
      (Complex.ofReal_sin (Real.pi * t)).symm
    rw [← hcs, Complex.sin]
    have hneg : -((Real.pi * t : ℝ) : ℂ) * Complex.I = -a := by dsimp [a]; ring
    change Complex.exp a - Complex.exp (-a) =
      2 * Complex.I * ((Complex.exp (-((Real.pi * t : ℝ) : ℂ) * Complex.I) -
        Complex.exp a) * Complex.I / 2)
    rw [hneg]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (Complex.exp a - Complex.exp (-a)) * hI2
  rw [h1, hfact, hsin, norm_mul, norm_mul, norm_mul,
    show ‖Complex.exp a‖ = 1 from Complex.norm_exp_ofReal_mul_I (Real.pi * t),
    one_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_circleChar_add_sub_bounds (θ₀ : AddCircle (1 : ℝ)) {t : ℝ}
    (ht : |t| ≤ 1 / 2) :
    4 * |t| ≤
        ‖PolydiscHardyCore.circleChar (θ₀ + (t : AddCircle (1 : ℝ))) -
          PolydiscHardyCore.circleChar θ₀‖ ∧
      ‖PolydiscHardyCore.circleChar (θ₀ + (t : AddCircle (1 : ℝ))) -
          PolydiscHardyCore.circleChar θ₀‖ ≤ 2 * Real.pi * |t| := by
  have heq : PolydiscHardyCore.circleChar (θ₀ + (t : AddCircle (1 : ℝ))) -
      PolydiscHardyCore.circleChar θ₀ =
      PolydiscHardyCore.circleChar θ₀ *
        (Complex.exp ((2 * Real.pi * Complex.I) * (t : ℂ)) - 1) := by
    rw [PolydiscHardyCore.circleChar_add, PolydiscHardyCore.circleChar_coe_real]; ring
  rw [heq, norm_mul, PolydiscHardyCore.norm_circleChar, one_mul, norm_exp_two_pi_I_sub_one]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have habs_sin : |Real.sin (Real.pi * t)| = Real.sin (Real.pi * |t|) := by
    rcases le_total 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hpi_pos.le ht0)
        (by nlinarith [abs_of_nonneg ht0])
    · have hneg : Real.pi * t = -(Real.pi * (-t)) := by ring
      rw [abs_of_nonpos ht0, hneg, Real.sin_neg, abs_neg, abs_of_nonneg]
      have hnt : 0 ≤ -t := neg_nonneg.mpr ht0
      exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hpi_pos.le hnt)
        (by nlinarith [abs_of_nonpos ht0])
  constructor
  · rw [habs_sin]
    have hlow := Real.mul_le_sin (mul_nonneg hpi_pos.le (abs_nonneg t))
      (by nlinarith : Real.pi * |t| ≤ Real.pi / 2)
    have hsimp : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by
      field_simp [hpi_pos.ne']
    linarith [hlow, hsimp]
  · have hup := Real.abs_sin_le_abs (x := Real.pi * t)
    rw [abs_mul, abs_of_pos hpi_pos] at hup
    linarith

private lemma sliceDetUnivar_isRoot_of_singularity {p : MvPolynomial (Fin 2) ℂ}
    (hp : IsFiniteSingularityPoly p) {c : ℂ} (hc : ‖c‖ = 1)
    {θ₀ : Fin 1 → AddCircle (1 : ℝ)} {η : ℂ}
    (hζ : Fin.snoc (polydiscChar θ₀) η ∈ polydiscSingularitySet (ratInner p c 0)) :
    Polynomial.IsRoot (sliceDetUnivar p 1) (PolydiscHardyCore.circleChar (θ₀ 0)) := by
  have hmem := hζ
  rw [hp.singularitySet_eq hc] at hmem
  have hη : ‖η‖ = 1 := by
    have h1 := mem_polytorus_iff.mp hmem.1 (Fin.last 1)
    rw [Fin.snoc_last] at h1
    exact h1
  have hsing1 : IsPolydiscBoundarySingularity (ratInner p 1 0) (Fin.snoc (polydiscChar θ₀) η) := by
    rw [← mem_polydiscSingularitySet_iff, hp.singularitySet_eq norm_one]
    exact hmem
  have hdet0 : sliceDet p 1 (polydiscChar θ₀) = 0 :=
    (sliceDet_eq_zero_iff_exists_singularity hp norm_one (polydiscChar_mem_polytorus θ₀)).mpr
      ⟨η, hη, hsing1⟩
  rw [Polynomial.IsRoot, eval_sliceDetUnivar]
  have hchar : (fun _ : Fin 1 ↦ PolydiscHardyCore.circleChar (θ₀ 0)) = polydiscChar θ₀ := by
    ext i; rw [Subsingleton.elim i 0]; simp
  rwa [hchar]

private lemma contactOrder_pos_of_snoc_singularity {p : MvPolynomial (Fin 2) ℂ}
    (hp : IsFiniteSingularityPoly p) {c : ℂ} (hc : ‖c‖ = 1)
    {θ₀ : Fin 1 → AddCircle (1 : ℝ)} {η : ℂ}
    (hζ : Fin.snoc (polydiscChar θ₀) η ∈ polydiscSingularitySet (ratInner p c 0)) :
    0 < contactOrder p (Fin.snoc (polydiscChar θ₀) η) := by
  have hP_ne : sliceDetUnivar p 1 ≠ 0 := sliceDetUnivar_ne_zero hp one_ne_zero
  have hroot := sliceDetUnivar_isRoot_of_singularity hp hc hζ
  have h0_eq :
      (Fin.snoc (polydiscChar θ₀) η : Fin 2 → ℂ) 0 = PolydiscHardyCore.circleChar (θ₀ 0) := by
    change (Fin.snoc (polydiscChar θ₀) η : Fin 2 → ℂ) (Fin.castSucc 0) = _
    rw [Fin.snoc_castSucc, polydiscChar_apply]
  rw [contactOrder_def, h0_eq]
  exact Nat.pos_of_ne_zero fun hr0 ↦ hP_ne ((Polynomial.rootMultiplicity_eq_zero_iff.mp hr0) hroot)

private lemma exists_sliceDet_asymp_near_singularity {p : MvPolynomial (Fin 2) ℂ}
    (hp : IsFiniteSingularityPoly p) {c : ℂ} (hc : ‖c‖ = 1)
    (θ₀ : Fin 1 → AddCircle (1 : ℝ)) (η : ℂ) :
    ∃ a₁ a₂ δ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ 0 < δ ∧ δ < 1 / 2 ∧ ∀ t : ℝ, |t| < δ →
      a₁ * |t| ^ contactOrder p (Fin.snoc (polydiscChar θ₀) η) ≤
        ‖sliceDet p c (polydiscChar (θ₀ + fun _ ↦ (t : AddCircle (1 : ℝ))))‖ ∧
      ‖sliceDet p c (polydiscChar (θ₀ + fun _ ↦ (t : AddCircle (1 : ℝ))))‖ ≤
        a₂ * |t| ^ contactOrder p (Fin.snoc (polydiscChar θ₀) η) := by
  let ξ : ℂ := PolydiscHardyCore.circleChar (θ₀ 0)
  let P : Polynomial ℂ := sliceDetUnivar p 1
  let r : ℕ := P.rootMultiplicity ξ
  have hr_eq : r = contactOrder p (Fin.snoc (polydiscChar θ₀) η) := by
    have h0_eq :
        (Fin.snoc (polydiscChar θ₀) η : Fin 2 → ℂ) 0 = PolydiscHardyCore.circleChar (θ₀ 0) := by
      change (Fin.snoc (polydiscChar θ₀) η : Fin 2 → ℂ) (Fin.castSucc 0) = _
      rw [Fin.snoc_castSucc, polydiscChar_apply]
    rw [contactOrder_def, h0_eq]
  have hP_ne : P ≠ 0 := sliceDetUnivar_ne_zero hp one_ne_zero
  obtain ⟨Q, hPQ, hQdvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP_ne ξ
  have hQξ_ne : Polynomial.eval ξ Q ≠ 0 := fun h0 ↦ hQdvd (Polynomial.dvd_iff_isRoot.mpr h0)
  have hQξ_pos : 0 < ‖Polynomial.eval ξ Q‖ := norm_pos_iff.mpr hQξ_ne
  let γ : ℝ → ℂ := fun t ↦ PolydiscHardyCore.circleChar (θ₀ 0 + (t : AddCircle (1 : ℝ)))
  have hγ_cont : Continuous γ := by
    have hfun : γ = fun t : ℝ ↦ ξ * Complex.exp ((2 * Real.pi * Complex.I) * (t : ℂ)) := by
      ext t; simp [γ, ξ, PolydiscHardyCore.circleChar_add, PolydiscHardyCore.circleChar_coe_real]
    rw [hfun]
    exact continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))
  have hQγ_cont : Continuous (fun t : ℝ ↦ Polynomial.eval (γ t) Q) :=
    Q.continuous.comp hγ_cont
  have hγ0 : γ 0 = ξ := by simp [γ, ξ]
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hQγ_cont.continuousAt (x := 0))
    (‖Polynomial.eval ξ Q‖ / 2) (half_pos hQξ_pos)
  let δ : ℝ := min δ₁ (1 / 4)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (by norm_num)
  have hδ_half : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let a₁ : ℝ := 4 ^ r * (‖Polynomial.eval ξ Q‖ / 2)
  let a₂ : ℝ := (2 * Real.pi) ^ r * (2 * ‖Polynomial.eval ξ Q‖)
  refine ⟨a₁, a₂, δ, by positivity, by positivity, hδ_pos, hδ_half, fun t ht ↦ ?_⟩
  have ht_dist : dist t 0 < δ₁ := by
    simpa [Real.dist_eq] using lt_of_lt_of_le ht (min_le_left _ _)
  have hQ_dist := hδ₁ ht_dist
  rw [hγ0, dist_eq_norm] at hQ_dist
  have hQ_low : ‖Polynomial.eval ξ Q‖ / 2 ≤ ‖Polynomial.eval (γ t) Q‖ := by
    have htri := norm_sub_norm_le (Polynomial.eval ξ Q) (Polynomial.eval (γ t) Q)
    rw [norm_sub_rev] at htri
    linarith
  have hQ_up : ‖Polynomial.eval (γ t) Q‖ ≤ 2 * ‖Polynomial.eval ξ Q‖ := by
    have htri := norm_sub_norm_le (Polynomial.eval (γ t) Q) (Polynomial.eval ξ Q)
    linarith
  have hchar : polydiscChar (θ₀ + fun _ : Fin 1 ↦ (t : AddCircle (1 : ℝ))) =
      fun _ : Fin 1 ↦ γ t := by
    ext i; rw [Subsingleton.elim i 0]; simp [γ]
  have hdet_eq : ‖sliceDet p c (polydiscChar (θ₀ + fun _ ↦ (t : AddCircle (1 : ℝ))))‖ =
      ‖γ t - ξ‖ ^ r * ‖Polynomial.eval (γ t) Q‖ := by
    rw [hchar, ← eval_sliceDetUnivar, sliceDetUnivar_eq_C_mul, Polynomial.eval_mul,
      Polynomial.eval_C, norm_mul, hc, one_mul]
    change ‖Polynomial.eval (γ t) P‖ = _
    rw [hPQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, norm_mul, norm_pow]
  have hstep := norm_circleChar_add_sub_bounds (θ₀ 0)
    (le_trans ht.le (le_trans (min_le_right _ _) (by norm_num)))
  rw [hdet_eq, ← hr_eq]
  constructor
  · calc a₁ * |t| ^ r
        = (4 * |t|) ^ r * (‖Polynomial.eval ξ Q‖ / 2) := by dsimp [a₁]; rw [mul_pow]; ring
      _ ≤ ‖γ t - ξ‖ ^ r * ‖Polynomial.eval (γ t) Q‖ :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hstep.1 r) hQ_low
            (by positivity) (by positivity)
  · calc ‖γ t - ξ‖ ^ r * ‖Polynomial.eval (γ t) Q‖
        ≤ (2 * Real.pi * |t|) ^ r * (2 * ‖Polynomial.eval ξ Q‖) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hstep.2 r) hQ_up
            (norm_nonneg _) (by positivity)
      _ = a₂ * |t| ^ r := by dsimp [a₂]; rw [mul_pow]; ring

private lemma hasContactOrderAt_unique {p : MvPolynomial (Fin 2) ℂ} {θ₀ : AddCircle (1 : ℝ)}
    {k₁ k₂ : ℕ} (h1 : HasContactOrderAt p θ₀ k₁) (h2 : HasContactOrderAt p θ₀ k₂) :
    k₁ = k₂ := by
  by_contra hne
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact this h2 h1 (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  obtain ⟨c₁, _, ε₁, hc₁, _, hε₁, hbd1⟩ := h1
  obtain ⟨_, c₂, ε₂, _, hc₂, hε₂, hbd2⟩ := h2
  let t : ℝ := min (min (ε₁ / 2) (ε₂ / 2)) (min (1 / 2) (c₁ / (2 * c₂)))
  have ht_pos : 0 < t := lt_min (lt_min (half_pos hε₁) (half_pos hε₂))
    (lt_min (by norm_num) (div_pos hc₁ (by positivity)))
  have ht_lt1 : |t| < ε₁ := by
    rw [abs_of_pos ht_pos]
    exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hε₁)
  have ht_lt2 : |t| < ε₂ := by
    rw [abs_of_pos ht_pos]
    exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hε₂)
  have hle : c₁ * t ^ k₁ ≤ c₂ * t ^ k₂ := by
    have h1' := (hbd1 t ht_lt1).1
    have h2' := (hbd2 t ht_lt2).2
    rw [abs_of_pos ht_pos] at h1' h2'
    exact h1'.trans h2'
  have ht_le_one : t ≤ 1 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (by norm_num))
  have ht_le_c : t ≤ c₁ / (2 * c₂) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hpow_le : t ^ (k₂ - k₁) ≤ t := by
    calc t ^ (k₂ - k₁) ≤ t ^ 1 := pow_le_pow_of_le_one ht_pos.le ht_le_one (by omega)
      _ = t := pow_one t
  have hsplit : t ^ k₂ = t ^ (k₂ - k₁) * t ^ k₁ := by
    rw [← pow_add, Nat.sub_add_cancel hlt.le]
  rw [hsplit, ← mul_assoc] at hle
  have hcancel : c₁ ≤ c₂ * t ^ (k₂ - k₁) :=
    le_of_mul_le_mul_right hle (pow_pos ht_pos k₁)
  have hbound : c₂ * t ^ (k₂ - k₁) ≤ c₁ / 2 := by
    calc c₂ * t ^ (k₂ - k₁) ≤ c₂ * t := mul_le_mul_of_nonneg_left hpow_le hc₂.le
      _ ≤ c₂ * (c₁ / (2 * c₂)) := mul_le_mul_of_nonneg_left ht_le_c hc₂.le
      _ = c₁ / 2 := by field_simp [hc₂.ne']
  linarith

/-- **Equivalence between analytic contact order and slice-determinant root multiplicity**:
at any point `ζ = Fin.snoc (polydiscChar θ₀) η` (in particular any boundary singularity),
`HasContactOrderAt p (θ₀ 0) k` holds if and only if `k = contactOrder p ζ`. -/
theorem hasContactOrderAt_iff_rootMultiplicity {p : MvPolynomial (Fin 2) ℂ}
    (hp : IsFiniteSingularityPoly p) (θ₀ : Fin 1 → AddCircle (1 : ℝ)) (η : ℂ) (k : ℕ) :
    HasContactOrderAt p (θ₀ 0) k ↔ k = contactOrder p (Fin.snoc (polydiscChar θ₀) η) := by
  have hasymp : HasContactOrderAt p (θ₀ 0) (contactOrder p (Fin.snoc (polydiscChar θ₀) η)) := by
    obtain ⟨a₁, a₂, δ, ha₁, ha₂, hδ, _, hbd⟩ :=
      exists_sliceDet_asymp_near_singularity hp norm_one θ₀ η
    have hcont : Continuous (fun θ' : Fin 1 → AddCircle (1 : ℝ) ↦
        ‖eval (polydiscChar θ') (sliceRefl₁ p)‖ ^ 2) :=
      ((continuous_eval (sliceRefl₁ p)).comp (continuous_polydiscChar 1)).norm.pow 2
    obtain ⟨θ_min, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
    obtain ⟨θ_max, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
    let m₁ : ℝ := ‖eval (polydiscChar θ_min) (sliceRefl₁ p)‖ ^ 2
    let m₂ : ℝ := ‖eval (polydiscChar θ_max) (sliceRefl₁ p)‖ ^ 2
    have hm₁_pos : 0 < m₁ := sq_pos_of_pos (norm_pos_iff.mpr
      (eval_sliceRefl₁_ne_zero_of_mem_polytorus hp (polydiscChar_mem_polytorus θ_min)))
    have hm₂_pos : 0 < m₂ := lt_of_lt_of_le hm₁_pos (hmin (Set.mem_univ θ_max))
    refine ⟨a₁ / m₂, a₂ / m₁, δ, div_pos ha₁ hm₂_pos, div_pos ha₂ hm₁_pos, hδ, fun t ht ↦ ?_⟩
    let θt : Fin 1 → AddCircle (1 : ℝ) := θ₀ + fun _ ↦ (t : AddCircle (1 : ℝ))
    have hchar : (fun _ : Fin 1 ↦ PolydiscHardyCore.circleChar (θ₀ 0 + (t : AddCircle (1 : ℝ)))) =
        polydiscChar θt := by
      ext i; rw [Subsingleton.elim i 0]; simp [θt]
    have hB₁_ne : eval (polydiscChar θt) (sliceRefl₁ p) ≠ 0 :=
      eval_sliceRefl₁_ne_zero_of_mem_polytorus hp (polydiscChar_mem_polytorus θt)
    have hB₁_lo : m₁ ≤ ‖eval (polydiscChar θt) (sliceRefl₁ p)‖ ^ 2 := hmin (Set.mem_univ θt)
    have hB₁_hi : ‖eval (polydiscChar θt) (sliceRefl₁ p)‖ ^ 2 ≤ m₂ := hmax (Set.mem_univ θt)
    have hB₁_pos : 0 < ‖eval (polydiscChar θt) (sliceRefl₁ p)‖ ^ 2 :=
      lt_of_lt_of_le hm₁_pos hB₁_lo
    have h1sub : 1 - ‖sliceZeroPole p (polydiscChar θt)‖ ^ 2 =
        ‖sliceDet p 1 (polydiscChar θt)‖ / ‖eval (polydiscChar θt) (sliceRefl₁ p)‖ ^ 2 := by
      rw [one_sub_norm_sq_sliceZeroPole p hB₁_ne,
        norm_sliceDet_eq_polytorus_of_isStable hp.2.1 hp.2.2.2.1.le 1
          (polydiscChar_mem_polytorus θt), norm_one, one_mul]
    rw [hchar, h1sub]
    have hdet := hbd t ht
    constructor
    · calc (a₁ / m₂) * |t| ^ contactOrder p (Fin.snoc (polydiscChar θ₀) η)
          = (a₁ * |t| ^ contactOrder p (Fin.snoc (polydiscChar θ₀) η)) / m₂ := by ring
        _ ≤ ‖sliceDet p 1 (polydiscChar θt)‖ / m₂ :=
            div_le_div_of_nonneg_right hdet.1 hm₂_pos.le
        _ ≤ ‖sliceDet p 1 (polydiscChar θt)‖ / ‖eval (polydiscChar θt) (sliceRefl₁ p)‖ ^ 2 :=
            div_le_div_of_nonneg_left (norm_nonneg _) hB₁_pos hB₁_hi
    · calc ‖sliceDet p 1 (polydiscChar θt)‖ / ‖eval (polydiscChar θt) (sliceRefl₁ p)‖ ^ 2
          ≤ (a₂ * |t| ^ contactOrder p (Fin.snoc (polydiscChar θ₀) η)) /
              ‖eval (polydiscChar θt) (sliceRefl₁ p)‖ ^ 2 :=
            div_le_div_of_nonneg_right hdet.2 hB₁_pos.le
        _ ≤ (a₂ * |t| ^ contactOrder p (Fin.snoc (polydiscChar θ₀) η)) / m₁ :=
            div_le_div_of_nonneg_left (by positivity) hm₁_pos hB₁_lo
        _ = (a₂ / m₁) * |t| ^ contactOrder p (Fin.snoc (polydiscChar θ₀) η) := by ring
  exact ⟨fun hk ↦ hasContactOrderAt_unique hk hasymp, fun hEq ↦ hEq ▸ hasymp⟩

/-- **Positivity and evenness of contact order**: at any boundary singularity
`ζ ∈ polydiscSingularitySet (ratInner p c 0)` of a finite-singularity bidegree `(n₁, 1)`
polynomial `p`, `contactOrder p ζ = 2 * K` for some integer `K ≥ 1`. -/
theorem exists_pos_two_mul_contactOrder {p : MvPolynomial (Fin 2) ℂ}
    (hp : IsFiniteSingularityPoly p) {c : ℂ} (hc : ‖c‖ = 1) {ζ : Fin 2 → ℂ}
    (hζ : ζ ∈ polydiscSingularitySet (ratInner p c 0)) :
    ∃ K : ℕ, 1 ≤ K ∧ contactOrder p ζ = 2 * K := by
  have hmem := hζ
  rw [hp.singularitySet_eq hc] at hmem
  obtain ⟨θ₀, hθ₀⟩ := exists_polydiscChar_eq (m := 1)
    (mem_polytorus_iff.mpr fun i ↦ mem_polytorus_iff.mp hmem.1 i.castSucc)
  have hζ_snoc : Fin.snoc (polydiscChar θ₀) (ζ 1) = ζ := by
    rw [hθ₀]; ext i; fin_cases i <;> rfl
  have hr_pos : 0 < contactOrder p ζ := by
    rw [← hζ_snoc]
    exact contactOrder_pos_of_snoc_singularity hp hc (hζ_snoc.symm ▸ hζ)
  let ξ : ℂ := ζ 0
  have hξ_norm : ‖ξ‖ = 1 := mem_polytorus_iff.mp hmem.1 0
  have hξ_ne : ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hξ_norm]; exact one_ne_zero)
  let P : Polynomial ℂ := sliceDetUnivar p 1
  let r : ℕ := contactOrder p ζ
  have hr_def : r = P.rootMultiplicity ξ := by rfl
  have hP_ne : P ≠ 0 := sliceDetUnivar_ne_zero hp one_ne_zero
  obtain ⟨Q, hPQ, hQdvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP_ne ξ
  have hQξ_ne : Polynomial.eval ξ Q ≠ 0 := fun h0 ↦ hQdvd (Polynomial.dvd_iff_isRoot.mpr h0)
  let n₁ : ℕ := p.degreeOf (0 : Fin 2)
  let z : ℝ → ℂ := fun t ↦ ξ * Complex.exp ((2 * Real.pi * Complex.I) * (t : ℂ))
  have hz_norm (t : ℝ) : ‖z t‖ = 1 := by
    dsimp [z]
    rw [norm_mul, hξ_norm, one_mul,
      show (2 * Real.pi * Complex.I) * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hz_ne (t : ℝ) : z t ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_norm t]; exact one_ne_zero)
  let g : ℝ → ℝ := fun t ↦
    ‖eval (fun _ : Fin 1 ↦ z t) (sliceRefl₁ p)‖ ^ 2 -
      ‖eval (fun _ : Fin 1 ↦ z t) (sliceRefl₂ p)‖ ^ 2
  have hg_nonneg (t : ℝ) : 0 ≤ g t :=
    sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (norm_eval_sliceRefl₂_le_of_mem_polytorus hp.2.1 hp.2.2.2.1.le
        (mem_polytorus_iff.mpr fun _ ↦ hz_norm t)))
  have hg_eq (t : ℝ) (ht : t ≠ 0) :
      ((g t / t ^ r : ℝ) : ℂ) =
        (z t ^ n₁)⁻¹ * ((z t - ξ) / (t : ℂ)) ^ r * Polynomial.eval (z t) Q := by
    have htor : (fun _ : Fin 1 ↦ z t) ∈ polytorus (Fin 1) :=
      mem_polytorus_iff.mpr fun _ ↦ hz_norm t
    have hdet := sliceDet_eq_polytorus p 1 htor
    rw [← eval_sliceDetUnivar, one_mul, Fin.prod_univ_one] at hdet
    change Polynomial.eval (z t) P = z t ^ n₁ * ((g t : ℝ) : ℂ) at hdet
    rw [hPQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, ← hr_def] at hdet
    have hzn : z t ^ n₁ ≠ 0 := pow_ne_zero n₁ (hz_ne t)
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    have htr : (t : ℂ) ^ r ≠ 0 := pow_ne_zero r htc
    push_cast
    rw [div_pow]
    field_simp [hzn, htr]
    linear_combination -hdet
  let L : ℂ := (ξ ^ n₁)⁻¹ * (ξ * (2 * Real.pi * Complex.I)) ^ r * Polynomial.eval ξ Q
  have hL_ne : L ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero n₁ hξ_ne)) ?_) hQξ_ne
    exact pow_ne_zero r (mul_ne_zero hξ_ne
      (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
        Complex.I_ne_zero))
  have hf_deriv : HasDerivAt (fun t : ℝ ↦ Complex.exp ((2 * Real.pi * Complex.I) * (t : ℂ)))
      (2 * Real.pi * Complex.I) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (2 * Real.pi * Complex.I) * (t : ℂ))
        (2 * Real.pi * Complex.I) 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul
        (2 * Real.pi * Complex.I : ℂ)
    simpa using hlin.cexp
  have hz_cont : Continuous z :=
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))
  have hz0 : z 0 = ξ := by simp [z]
  have htend_dir (S : Set ℝ) (h0S : ∀ᶠ t in 𝓝[S] (0 : ℝ), t ≠ 0)
      (hslope : Tendsto (fun t : ℝ ↦ t⁻¹ •
        (Complex.exp ((2 * Real.pi * Complex.I) * ((0 + t : ℝ) : ℂ)) -
          Complex.exp ((2 * Real.pi * Complex.I) * ((0 : ℝ) : ℂ))))
        (𝓝[S] 0) (𝓝 (2 * Real.pi * Complex.I))) :
      Tendsto (fun t : ℝ ↦ ((g t / t ^ r : ℝ) : ℂ)) (𝓝[S] 0) (𝓝 L) := by
    have hq_tend : Tendsto (fun t : ℝ ↦ (z t - ξ) / (t : ℂ)) (𝓝[S] 0)
        (𝓝 (ξ * (2 * Real.pi * Complex.I))) := by
      have hmul := hslope.const_mul ξ
      refine hmul.congr fun t ↦ ?_
      simp only [zero_add, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        Complex.real_smul, Complex.ofReal_inv, z]
      ring
    have hz_tend : Tendsto (fun t : ℝ ↦ (z t ^ n₁)⁻¹) (𝓝[S] 0) (𝓝 (ξ ^ n₁)⁻¹) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ (z t ^ n₁)⁻¹) 0 :=
        ((continuous_pow n₁).comp hz_cont).continuousAt.inv₀
          (by dsimp; rw [hz0]; exact pow_ne_zero n₁ hξ_ne)
      simpa [hz0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hQ_tend : Tendsto (fun t : ℝ ↦ Polynomial.eval (z t) Q) (𝓝[S] 0)
        (𝓝 (Polynomial.eval ξ Q)) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ Polynomial.eval (z t) Q) 0 :=
        (Q.continuous.comp hz_cont).continuousAt
      simpa [hz0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine ((hz_tend.mul (hq_tend.pow r)).mul hQ_tend).congr' ?_
    filter_upwards [h0S] with t ht
    exact (hg_eq t ht).symm
  have htend_right := htend_dir (Ioi 0)
    (eventually_nhdsWithin_of_forall fun _ ht ↦ ne_of_gt ht) hf_deriv.tendsto_slope_zero_right
  have htend_left := htend_dir (Iio 0)
    (eventually_nhdsWithin_of_forall fun _ ht ↦ ne_of_lt ht) hf_deriv.tendsto_slope_zero_left
  have hre_right : Tendsto (fun t : ℝ ↦ g t / t ^ r) (𝓝[>] 0) (𝓝 L.re) := by
    simpa only [Function.comp_def, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto L).comp htend_right
  have hre_left : Tendsto (fun t : ℝ ↦ g t / t ^ r) (𝓝[<] 0) (𝓝 L.re) := by
    simpa only [Function.comp_def, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto L).comp htend_left
  have him_zero : L.im = 0 := by
    have him : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] 0) (𝓝 L.im) := by
      simpa only [Function.comp_def, Complex.ofReal_im] using
        (Complex.continuous_im.tendsto L).comp htend_right
    exact tendsto_nhds_unique him tendsto_const_nhds
  have heven : Even r := by
    by_contra hnot_even
    have hodd : Odd r := Nat.not_even_iff_odd.mp hnot_even
    have hL_ge : 0 ≤ L.re := ge_of_tendsto hre_right <|
      eventually_nhdsWithin_of_forall fun t ht ↦ div_nonneg (hg_nonneg t) (pow_pos ht r).le
    have hL_le : L.re ≤ 0 := le_of_tendsto hre_left <|
      eventually_nhdsWithin_of_forall fun t ht ↦
        div_nonpos_of_nonneg_of_nonpos (hg_nonneg t) (hodd.pow_neg ht).le
    have hL0 : L = 0 := Complex.ext (le_antisymm hL_le hL_ge) him_zero
    exact hL_ne hL0
  obtain ⟨K, hK⟩ := heven
  exact ⟨K, by omega, by omega⟩

private lemma polydiscTorusMeasure_ball_eq_box_real_one (θ₀ : Fin 1 → AddCircle (1 : ℝ))
    {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    (f : (Fin 1 → AddCircle (1 : ℝ)) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ θ' in Metric.ball θ₀ ε, f θ' ∂(polydiscTorusMeasure 1) =
      ∫⁻ h in Set.univ.pi (fun _ : Fin 1 ↦ Set.Ioo (-ε) ε),
        f (θ₀ + fun i ↦ (h i : AddCircle (1 : ℝ))) ∂(volume : Measure (Fin 1 → ℝ)) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hvol_circle : (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have htorus_eq : polydiscTorusMeasure 1 =
      Measure.pi (fun _ : Fin 1 ↦ (volume : Measure (AddCircle (1 : ℝ)))) := by
    rw [polydiscTorusMeasure_def]; congr 1; funext _; exact hvol_circle.symm
  have hmp_trans : MeasurePreserving (fun θ' : Fin 1 → AddCircle (1 : ℝ) ↦ θ₀ + θ')
      (polydiscTorusMeasure 1) (polydiscTorusMeasure 1) := by
    rw [htorus_eq]
    exact measurePreserving_pi _ _ fun i ↦ MeasureTheory.measurePreserving_add_left _ (θ₀ i)
  let I_box : Set (Fin 1 → ℝ) := Set.univ.pi fun _ ↦ Set.Ioc (-1 / 2 : ℝ) (1 / 2)
  let T : (Fin 1 → ℝ) → (Fin 1 → AddCircle (1 : ℝ)) := fun h i ↦ (h i : AddCircle (1 : ℝ))
  have hmp_mk1 : MeasurePreserving ((↑) : ℝ → AddCircle (1 : ℝ))
      (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))) (volume : Measure (AddCircle (1 : ℝ))) := by
    have hm := AddCircle.measurePreserving_mk (1 : ℝ) (-1 / 2)
    rwa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hm
  have hmp_mk : MeasurePreserving T
      ((volume : Measure (Fin 1 → ℝ)).restrict I_box) (polydiscTorusMeasure 1) := by
    rw [htorus_eq]
    have hpi_res : ((volume : Measure (Fin 1 → ℝ)).restrict I_box) =
        Measure.pi (fun _ : Fin 1 ↦
          (volume : Measure ℝ).restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))) := by
      change (Measure.pi fun _ : Fin 1 ↦ (volume : Measure ℝ)).restrict I_box = _
      rw [Measure.restrict_pi_pi]
    rw [hpi_res]; exact measurePreserving_pi _ _ fun _ ↦ hmp_mk1
  have hpre_trans : (fun θ' : Fin 1 → AddCircle (1 : ℝ) ↦ θ₀ + θ') ⁻¹' Metric.ball θ₀ ε =
      Metric.ball (0 : Fin 1 → AddCircle (1 : ℝ)) ε := by
    ext θ'; simp [Metric.mem_ball, dist_eq_norm]
  have htrans_eq :
      ∫⁻ θ' in Metric.ball (0 : Fin 1 → AddCircle (1 : ℝ)) ε, f (θ₀ + θ')
          ∂(polydiscTorusMeasure 1) =
        ∫⁻ θ' in Metric.ball θ₀ ε, f θ' ∂(polydiscTorusMeasure 1) := by
    have hcomp := hmp_trans.setLIntegral_comp_preimage (s := Metric.ball θ₀ ε) measurableSet_ball hf
    rwa [hpre_trans] at hcomp
  have hf_shift : Measurable (fun θ' : Fin 1 → AddCircle (1 : ℝ) ↦ f (θ₀ + θ')) :=
    hf.comp (continuous_const.add continuous_id).measurable
  rw [← htrans_eq, ← hmp_mk.setLIntegral_comp_preimage (s := Metric.ball 0 ε)
    measurableSet_ball hf_shift]
  have hT_cont : Continuous T :=
    continuous_pi fun i ↦ (AddCircle.continuous_mk' 1).comp (continuous_apply i)
  rw [Measure.restrict_restrict (measurableSet_ball.preimage hT_cont.measurable)]
  have hset_eq : T ⁻¹' Metric.ball (0 : Fin 1 → AddCircle (1 : ℝ)) ε ∩ I_box =
      Set.univ.pi (fun _ : Fin 1 ↦ Set.Ioo (-ε) ε) := by
    ext h
    simp only [Set.mem_inter_iff, Set.mem_preimage, Metric.mem_ball, dist_zero_right,
      pi_norm_lt_iff hε0, Set.mem_univ_pi, I_box, Set.mem_Ioc, Set.mem_Ioo]
    constructor
    · rintro ⟨hball, hbox⟩ i
      have hbi := hbox i
      have habs : |h i| ≤ |(1 : ℝ)| / 2 := by
        rw [abs_one, abs_le]; constructor <;> linarith [hbi.1, hbi.2]
      have hnorm_eq : ‖(h i : AddCircle (1 : ℝ))‖ = |h i| :=
        (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr habs
      have hlt := hball i
      change ‖(h i : AddCircle (1 : ℝ))‖ < ε at hlt
      rw [hnorm_eq] at hlt
      exact abs_lt.mp hlt
    · intro hh
      refine ⟨fun i ↦ ?_, fun i ↦ ⟨by linarith [(hh i).1], by linarith [(hh i).2]⟩⟩
      change ‖(h i : AddCircle (1 : ℝ))‖ < ε
      rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr
        (by rw [abs_one]; linarith [abs_lt.mpr (hh i)])]
      exact abs_lt.mpr (hh i)
  rw [hset_eq]

private lemma exists_dyadic_shell {ε x : ℝ} (hε : 0 < ε) (hx0 : 0 < x) (hxε : x < ε) :
    ∃ k : ℕ, ε * (1 / 2 : ℝ) ^ (k + 1) ≤ x ∧ x < ε * (1 / 2 : ℝ) ^ k := by
  classical
  have hex : ∃ n : ℕ, ε * (1 / 2 : ℝ) ^ n ≤ x := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hx0 hε) (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨n, ((lt_div_iff₀ hε).mp hn |> fun h ↦ by linarith)⟩
  let n : ℕ := Nat.find hex
  have hn_le : ε * (1 / 2 : ℝ) ^ n ≤ x := Nat.find_spec hex
  have hn_ne : n ≠ 0 := fun h0 ↦ by rw [h0, pow_zero, mul_one] at hn_le; linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
  rw [hk] at hn_le
  refine ⟨k, hn_le, ?_⟩
  by_contra hge
  push Not at hge
  exact Nat.find_min hex (show k < n by rw [hk]; exact Nat.lt_succ_self k) hge

private lemma lintegral_box_pow_rpow_lt_top {r : ℕ} (hr : 0 < r)
    {a₁ ε q : ℝ} (ha₁ : 0 < a₁) (hε : 0 < ε) (hq1 : 1 ≤ q) (hq : q < 1 + 1 / (r : ℝ))
    {G : (Fin 1 → ℝ) → ℝ}
    (hG_low : ∀ h ∈ Set.univ.pi (fun _ : Fin 1 ↦ Set.Ioo (-ε) ε), a₁ * |h 0| ^ r ≤ G h) :
    ∫⁻ h in Set.univ.pi (fun _ : Fin 1 ↦ Set.Ioo (-ε) ε),
        ENNReal.ofReal (G h) ^ (1 - q) ∂(volume : Measure (Fin 1 → ℝ)) < ⊤ := by
  let rad : ℕ → ℝ := fun k ↦ ε * (1 / 2 : ℝ) ^ k
  let P : ℕ → Set (Fin 1 → ℝ) := fun k ↦ Set.univ.pi fun _ : Fin 1 ↦ Set.Ico (rad (k + 1)) (rad k)
  let N : ℕ → Set (Fin 1 → ℝ) := fun k ↦
    Set.univ.pi fun _ : Fin 1 ↦ Set.Ioc (-rad k) (-rad (k + 1))
  have hrad_pos (k : ℕ) : 0 < rad k := mul_pos hε (pow_pos (by norm_num) k)
  have hrad_le (k : ℕ) : rad k ≤ ε :=
    mul_le_of_le_one_right hε.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hcov : Set.univ.pi (fun _ : Fin 1 ↦ Set.Ioo (-ε) ε) ⊆
      ({(0 : Fin 1 → ℝ)} ∪ ⋃ k : ℕ, P k) ∪ ⋃ k : ℕ, N k := by
    intro h hh
    have hx := hh 0 (Set.mem_univ 0)
    rcases lt_trichotomy (h 0) 0 with hneg | hzero | hpos
    · right
      obtain ⟨k, hk1, hk2⟩ := exists_dyadic_shell hε (neg_pos.mpr hneg) (by linarith [hx.1])
      refine Set.mem_iUnion.mpr ⟨k, fun i _ ↦ ?_⟩
      rw [Subsingleton.elim i 0]
      exact ⟨by linarith, by linarith⟩
    · left; left
      ext i; rw [Subsingleton.elim i 0]; exact hzero
    · left; right
      obtain ⟨k, hk1, hk2⟩ := exists_dyadic_shell hε hpos hx.2
      refine Set.mem_iUnion.mpr ⟨k, fun i _ ↦ ?_⟩
      rw [Subsingleton.elim i 0]
      exact ⟨hk1, hk2⟩
  let expVal : ℝ := (r : ℝ) * (1 - q) + 1
  have hexp_pos : 0 < expVal := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    have hmul : (q - 1) * (r : ℝ) < 1 := (lt_div_iff₀ hr_pos).mp (by linarith)
    dsimp [expVal]; linarith
  let ρ : ℝ := (1 / 2 : ℝ) ^ expVal
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos (by norm_num) _
  have hρ_lt : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hexp_pos
  let C₀ : ℝ := a₁ ^ (1 - q) * (ε / 2) ^ ((r : ℝ) * (1 - q)) * (ε / 2)
  have hC₀_pos : 0 < C₀ := by positivity
  have hshell_bound : ∀ (S : Set (Fin 1 → ℝ)) (k : ℕ),
      (S ⊆ Set.univ.pi (fun _ : Fin 1 ↦ Set.Ioo (-ε) ε)) →
      (∀ h ∈ S, rad (k + 1) ≤ |h 0|) →
      (volume : Measure (Fin 1 → ℝ)) S = ENNReal.ofReal ((ε / 2) * (1 / 2 : ℝ) ^ k) →
      ∫⁻ h in S, ENNReal.ofReal (G h) ^ (1 - q) ∂(volume : Measure (Fin 1 → ℝ)) ≤
        ENNReal.ofReal C₀ * (ENNReal.ofReal ρ) ^ k := by
    intro S k hS_sub hS_abs hS_vol
    have hpt : ∀ h ∈ S, ENNReal.ofReal (G h) ^ (1 - q) ≤
        ENNReal.ofReal (a₁ * rad (k + 1) ^ r) ^ (1 - q) := by
      intro h hh
      have hG_ge : a₁ * rad (k + 1) ^ r ≤ G h :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hrad_pos (k + 1)).le (hS_abs h hh) r)
          ha₁.le).trans (hG_low h (hS_sub hh))
      rw [show (1 - q : ℝ) = -(q - 1) by ring, ENNReal.rpow_neg, ENNReal.rpow_neg,
        ENNReal.inv_le_inv]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hG_ge) (by linarith)
    have hset_le : ∫⁻ h in S, ENNReal.ofReal (G h) ^ (1 - q) ∂(volume : Measure (Fin 1 → ℝ)) ≤
        ENNReal.ofReal (a₁ * rad (k + 1) ^ r) ^ (1 - q) * (volume : Measure (Fin 1 → ℝ)) S := by
      calc ∫⁻ h in S, ENNReal.ofReal (G h) ^ (1 - q) ∂(volume : Measure (Fin 1 → ℝ))
          ≤ ∫⁻ _ in S, ENNReal.ofReal (a₁ * rad (k + 1) ^ r) ^ (1 - q)
              ∂(volume : Measure (Fin 1 → ℝ)) :=
            setLIntegral_mono_ae (Measurable.aemeasurable measurable_const)
              (Filter.Eventually.of_forall hpt)
        _ = ENNReal.ofReal (a₁ * rad (k + 1) ^ r) ^ (1 - q) * (volume : Measure (Fin 1 → ℝ)) S :=
            setLIntegral_const S _
    refine hset_le.trans ?_
    rw [hS_vol, ENNReal.ofReal_rpow_of_pos (mul_pos ha₁ (pow_pos (hrad_pos (k + 1)) r)),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_pos ha₁ (pow_pos (hrad_pos (k + 1)) r)).le _),
      ← ENNReal.ofReal_pow hρ_pos.le k, ← ENNReal.ofReal_mul hC₀_pos.le]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hrad_eq : rad (k + 1) = (ε / 2) * (1 / 2 : ℝ) ^ k := by
      dsimp [rad]; rw [pow_succ]; ring
    have hhalf_pos : 0 < (1 / 2 : ℝ) ^ k := pow_pos (by norm_num) k
    have hpow_r : (rad (k + 1) ^ r) ^ (1 - q) =
        (ε / 2) ^ ((r : ℝ) * (1 - q)) * ((1 / 2 : ℝ) ^ k) ^ ((r : ℝ) * (1 - q)) := by
      rw [← Real.rpow_natCast (rad (k + 1)) r, ← Real.rpow_mul (hrad_pos (k + 1)).le, hrad_eq,
        Real.mul_rpow (half_pos hε).le hhalf_pos.le]
    have hρk : ρ ^ k = ((1 / 2 : ℝ) ^ k) ^ expVal := by
      dsimp [ρ]
      rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← Real.rpow_natCast (1 / 2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
        mul_comm]
    rw [Real.mul_rpow ha₁.le (pow_nonneg (hrad_pos (k + 1)).le r), hpow_r, hρk]
    have hadd : ((1 / 2 : ℝ) ^ k) ^ expVal =
        ((1 / 2 : ℝ) ^ k) ^ ((r : ℝ) * (1 - q)) * (1 / 2 : ℝ) ^ k := by
      dsimp [expVal]
      rw [Real.rpow_add hhalf_pos, Real.rpow_one]
    rw [hadd]
    dsimp [C₀]
    ring
  have hP_bd (k : ℕ) :
      ∫⁻ h in P k, ENNReal.ofReal (G h) ^ (1 - q) ∂(volume : Measure (Fin 1 → ℝ)) ≤
        ENNReal.ofReal C₀ * (ENNReal.ofReal ρ) ^ k := by
    refine hshell_bound (P k) k (fun h hh i _ ↦ ?_) (fun h hh ↦ ?_) ?_
    · have hi := hh i (Set.mem_univ i)
      exact ⟨by linarith [hrad_pos (k + 1), hi.1], lt_of_lt_of_le hi.2 (hrad_le k)⟩
    · have h0 := hh 0 (Set.mem_univ 0)
      rw [abs_of_pos (lt_of_lt_of_le (hrad_pos (k + 1)) h0.1)]; exact h0.1
    · change Measure.pi (fun _ : Fin 1 ↦ (volume : Measure ℝ)) (P k) = _
      rw [Measure.pi_pi, Fin.prod_univ_one, Real.volume_Ico]
      congr 1; dsimp [rad]; rw [pow_succ]; ring
  have hN_bd (k : ℕ) :
      ∫⁻ h in N k, ENNReal.ofReal (G h) ^ (1 - q) ∂(volume : Measure (Fin 1 → ℝ)) ≤
        ENNReal.ofReal C₀ * (ENNReal.ofReal ρ) ^ k := by
    refine hshell_bound (N k) k (fun h hh i _ ↦ ?_) (fun h hh ↦ ?_) ?_
    · have hi := hh i (Set.mem_univ i)
      exact ⟨lt_of_le_of_lt (neg_le_neg (hrad_le k)) hi.1,
        by linarith [hrad_pos (k + 1), hi.2]⟩
    · have h0 := hh 0 (Set.mem_univ 0)
      rw [abs_of_neg (lt_of_le_of_lt h0.2 (neg_lt_zero.mpr (hrad_pos (k + 1))))]
      linarith [h0.2]
    · change Measure.pi (fun _ : Fin 1 ↦ (volume : Measure ℝ)) (N k) = _
      rw [Measure.pi_pi, Fin.prod_univ_one, Real.volume_Ioc]
      congr 1; dsimp [rad]; rw [pow_succ]; ring
  have hgeom_lt : ∑' k : ℕ, ENNReal.ofReal C₀ * (ENNReal.ofReal ρ) ^ k < ⊤ := by
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    exact tsum_geometric_lt_top.mpr (ENNReal.ofReal_lt_one.mpr hρ_lt)
  have hP_lt : ∫⁻ h in ⋃ k : ℕ, P k, ENNReal.ofReal (G h) ^ (1 - q)
      ∂(volume : Measure (Fin 1 → ℝ)) < ⊤ :=
    lt_of_le_of_lt ((lintegral_iUnion_le _ _).trans (tsum_le_tsum hP_bd)) hgeom_lt
  have hN_lt : ∫⁻ h in ⋃ k : ℕ, N k, ENNReal.ofReal (G h) ^ (1 - q)
      ∂(volume : Measure (Fin 1 → ℝ)) < ⊤ :=
    lt_of_le_of_lt ((lintegral_iUnion_le _ _).trans (tsum_le_tsum hN_bd)) hgeom_lt
  have h0_zero : ∫⁻ h in ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)),
      ENNReal.ofReal (G h) ^ (1 - q) ∂(volume : Measure (Fin 1 → ℝ)) = 0 :=
    setLIntegral_measure_zero _ _ (measure_singleton 0)
  calc ∫⁻ h in Set.univ.pi (fun _ : Fin 1 ↦ Set.Ioo (-ε) ε),
          ENNReal.ofReal (G h) ^ (1 - q) ∂(volume : Measure (Fin 1 → ℝ))
      ≤ ∫⁻ h in ({(0 : Fin 1 → ℝ)} ∪ ⋃ k : ℕ, P k) ∪ ⋃ k : ℕ, N k,
          ENNReal.ofReal (G h) ^ (1 - q) ∂(volume : Measure (Fin 1 → ℝ)) :=
        lintegral_mono_set hcov
    _ ≤ ∫⁻ h in {(0 : Fin 1 → ℝ)} ∪ ⋃ k : ℕ, P k,
            ENNReal.ofReal (G h) ^ (1 - q) ∂(volume : Measure (Fin 1 → ℝ)) +
          ∫⁻ h in ⋃ k : ℕ, N k,
            ENNReal.ofReal (G h) ^ (1 - q) ∂(volume : Measure (Fin 1 → ℝ)) :=
        lintegral_union_le _ _ _
    _ ≤ (∫⁻ h in {(0 : Fin 1 → ℝ)},
            ENNReal.ofReal (G h) ^ (1 - q) ∂(volume : Measure (Fin 1 → ℝ)) +
          ∫⁻ h in ⋃ k : ℕ, P k,
            ENNReal.ofReal (G h) ^ (1 - q) ∂(volume : Measure (Fin 1 → ℝ))) +
          ∫⁻ h in ⋃ k : ℕ, N k,
            ENNReal.ofReal (G h) ^ (1 - q) ∂(volume : Measure (Fin 1 → ℝ)) :=
        add_le_add (lintegral_union_le _ _ _) le_rfl
    _ < ⊤ := by rw [h0_zero, zero_add]; exact ENNReal.add_lt_top.mpr ⟨hP_lt, hN_lt⟩

private lemma lintegral_box_pow_rpow_eq_top {r : ℕ} (hr : 0 < r)
    {a₂ ε q : ℝ} (ha₂ : 0 < a₂) (hε : 0 < ε) (hq : 1 + 1 / (r : ℝ) ≤ q)
    {G : (Fin 1 → ℝ) → ℝ}
    (hG_up : ∀ h ∈ Set.univ.pi (fun _ : Fin 1 ↦ Set.Ioo (-ε) ε), G h ≤ a₂ * |h 0| ^ r) :
    ∫⁻ h in Set.univ.pi (fun _ : Fin 1 ↦ Set.Ioo (-ε) ε),
        ENNReal.ofReal (G h) ^ (1 - q) ∂(volume : Measure (Fin 1 → ℝ)) = ⊤ := by
  let rad : ℕ → ℝ := fun k ↦ ε * (1 / 2 : ℝ) ^ k
  let B : ℕ → Set (Fin 1 → ℝ) := fun k ↦ Set.univ.pi fun _ : Fin 1 ↦ Set.Ioo (rad (k + 1)) (rad k)
  have hrad_pos (k : ℕ) : 0 < rad k := mul_pos hε (pow_pos (by norm_num) k)
  have hB_meas (k : ℕ) : MeasurableSet (B k) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hB_sub : (⋃ k : ℕ, B k) ⊆ Set.univ.pi (fun _ : Fin 1 ↦ Set.Ioo (-ε) ε) :=
    Set.iUnion_subset fun k _ hk i _ ↦ by
      have hi := hk i (Set.mem_univ i)
      exact ⟨by linarith [hrad_pos (k + 1), hi.1], lt_of_lt_of_le hi.2
        (mul_le_of_le_one_right hε.le (pow_le_one₀ (by norm_num) (by norm_num)))⟩
  have hB_disj_lt {k₁ k₂ : ℕ} (hlt : k₁ < k₂) : Disjoint (B k₁) (B k₂) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      have hi1 := h1 0 (Set.mem_univ 0); have hi2 := h2 0 (Set.mem_univ 0)
      have hr_le : rad k₂ ≤ rad (k₁ + 1) := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hlt)) hε.le
      linarith [hi1.1, hi2.2, hr_le]
  have hB_disj : Pairwise fun k₁ k₂ ↦ Disjoint (B k₁) (B k₂) := fun k₁ k₂ hne ↦
    (lt_or_gt_of_ne hne).elim hB_disj_lt fun hgt ↦ (hB_disj_lt hgt).symm
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hexp_le : (r : ℝ) * (1 - q) + 1 ≤ 0 := by
    have hmul : 1 ≤ (q - 1) * (r : ℝ) := (div_le_iff₀ hr_pos).mp (by linarith)
    linarith
  have hq1 : 1 ≤ q := by
    have : (0 : ℝ) ≤ 1 / (r : ℝ) := by positivity
    linarith
  let c₀ : ℝ := a₂ ^ (1 - q) * ε ^ ((r : ℝ) * (1 - q)) * (ε / 2)
  have hc₀_pos : 0 < c₀ := by positivity
  have hterm (k : ℕ) : ENNReal.ofReal c₀ ≤
      ∫⁻ h in B k, ENNReal.ofReal (G h) ^ (1 - q) ∂(volume : Measure (Fin 1 → ℝ)) := by
    have hpt (h : Fin 1 → ℝ) (hhB : h ∈ B k) :
        ENNReal.ofReal (a₂ * rad k ^ r) ^ (1 - q) ≤ ENNReal.ofReal (G h) ^ (1 - q) := by
      have h0 := hhB 0 (Set.mem_univ 0)
      have habs_le : |h 0| ≤ rad k := by
        rw [abs_of_pos (lt_trans (hrad_pos (k + 1)) h0.1)]; exact h0.2.le
      have hG_le : G h ≤ a₂ * rad k ^ r :=
        (hG_up h (hB_sub (Set.mem_iUnion.mpr ⟨k, hhB⟩))).trans <|
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) habs_le r) ha₂.le
      rw [show (1 - q : ℝ) = -(q - 1) by ring, ENNReal.rpow_neg, ENNReal.rpow_neg,
        ENNReal.inv_le_inv]
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hG_le) (by linarith)
    have hvol_B : (volume : Measure (Fin 1 → ℝ)) (B k) =
        ENNReal.ofReal ((ε / 2) * (1 / 2 : ℝ) ^ k) := by
      change Measure.pi (fun _ : Fin 1 ↦ (volume : Measure ℝ)) (B k) = _
      rw [Measure.pi_pi, Fin.prod_univ_one, Real.volume_Ioo]
      congr 1; dsimp [rad]; rw [pow_succ]; ring
    have hset_ge : ENNReal.ofReal (a₂ * rad k ^ r) ^ (1 - q) *
        (volume : Measure (Fin 1 → ℝ)) (B k) ≤
        ∫⁻ h in B k, ENNReal.ofReal (G h) ^ (1 - q) ∂(volume : Measure (Fin 1 → ℝ)) := by
      rw [← setLIntegral_const (B k)]
      exact setLIntegral_mono_ae' (hB_meas k) (Filter.Eventually.of_forall hpt)
    refine le_trans ?_ hset_ge
    rw [hvol_B, ENNReal.ofReal_rpow_of_pos (mul_pos ha₂ (pow_pos (hrad_pos k) r)),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_pos ha₂ (pow_pos (hrad_pos k) r)).le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hk_pow_pos : 0 < (1 / 2 : ℝ) ^ k := pow_pos (by norm_num) k
    have hfactor_ge : 1 ≤ ((1 / 2 : ℝ) ^ k) ^ ((r : ℝ) * (1 - q) + 1) := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hk_pow_pos
        (pow_le_one₀ (by norm_num) (by norm_num)) hexp_le
    have hprod_eq : (a₂ * rad k ^ r) ^ (1 - q) * ((ε / 2) * (1 / 2 : ℝ) ^ k) =
        c₀ * ((1 / 2 : ℝ) ^ k) ^ ((r : ℝ) * (1 - q) + 1) := by
      have hrpow : (rad k ^ r) ^ (1 - q) =
          ε ^ ((r : ℝ) * (1 - q)) * ((1 / 2 : ℝ) ^ k) ^ ((r : ℝ) * (1 - q)) := by
        rw [← Real.rpow_natCast (rad k) r, ← Real.rpow_mul (hrad_pos k).le]
        dsimp [rad]; rw [Real.mul_rpow hε.le hk_pow_pos.le]
      rw [Real.mul_rpow ha₂.le (pow_nonneg (hrad_pos k).le r), hrpow,
        Real.rpow_add hk_pow_pos, Real.rpow_one]
      dsimp [c₀]; ring
    rw [hprod_eq]; exact le_mul_of_one_le_right hc₀_pos.le hfactor_ge
  refine eq_top_iff.mpr ?_
  calc ⊤ = ∑' _ : ℕ, ENNReal.ofReal c₀ :=
        (ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr hc₀_pos).ne').symm
    _ ≤ ∑' k : ℕ, ∫⁻ h in B k, ENNReal.ofReal (G h) ^ (1 - q) ∂(volume : Measure (Fin 1 → ℝ)) :=
        tsum_le_tsum hterm
    _ = ∫⁻ h in ⋃ k : ℕ, B k, ENNReal.ofReal (G h) ^ (1 - q) ∂(volume : Measure (Fin 1 → ℝ)) :=
        (lintegral_iUnion hB_meas hB_disj _).symm
    _ ≤ ∫⁻ h in Set.univ.pi (fun _ : Fin 1 ↦ Set.Ioo (-ε) ε),
          ENNReal.ofReal (G h) ^ (1 - q) ∂(volume : Measure (Fin 1 → ℝ)) :=
        lintegral_mono_set hB_sub

/-- **Sharp local $L^q$ characterization in two variables**: at any boundary singularity
`ζ ∈ polydiscSingularitySet (ratInner p c 0)` of a finite-singularity bidegree `(n₁, 1)`
polynomial `p`, for `1 ≤ q`, `IsLocalLpDerivAt (ratInner p c 0) ζ q` holds if and only if
`q < 1 + 1 / (contactOrder p ζ : ℝ)`. -/
theorem isLocalLpDerivAt_iff_lt_one_add_inv_contactOrder {p : MvPolynomial (Fin 2) ℂ}
    (hp : IsFiniteSingularityPoly p) {c : ℂ} (hc : ‖c‖ = 1) {ζ : Fin 2 → ℂ}
    (hζ : ζ ∈ polydiscSingularitySet (ratInner p c 0)) {q : ℝ} (hq : 1 ≤ q) :
    IsLocalLpDerivAt (ratInner p c 0) ζ q ↔ q < 1 + 1 / (contactOrder p ζ : ℝ) := by
  have hmem := hζ
  rw [hp.singularitySet_eq hc] at hmem
  obtain ⟨θ₀, hθ₀⟩ := exists_polydiscChar_eq (m := 1)
    (mem_polytorus_iff.mpr fun i ↦ mem_polytorus_iff.mp hmem.1 i.castSucc)
  have hζ_snoc : Fin.snoc (polydiscChar θ₀) (ζ 1) = ζ := by
    rw [hθ₀]; ext i; fin_cases i <;> rfl
  have hη : ‖ζ 1‖ = 1 := mem_polytorus_iff.mp hmem.1 1
  have hz : eval (Fin.snoc (polydiscChar θ₀) (ζ 1)) p = 0 := by simpa [hζ_snoc] using hmem.2
  have hζ' : Fin.snoc (polydiscChar θ₀) (ζ 1) ∈ polydiscSingularitySet (ratInner p c 0) :=
    hζ_snoc.symm ▸ hζ
  have hr_pos : 0 < contactOrder p (Fin.snoc (polydiscChar θ₀) (ζ 1)) :=
    contactOrder_pos_of_snoc_singularity hp hc hζ'
  obtain ⟨a₁, a₂, δ, ha₁, ha₂, hδ_pos, hδ_half, hasymp⟩ :=
    exists_sliceDet_asymp_near_singularity hp hc θ₀ (ζ 1)
  have hcont_det : Continuous (fun θ' : Fin 1 → AddCircle (1 : ℝ) ↦
      ‖sliceDet p c (polydiscChar θ')‖) := by
    have hfun : (fun θ' : Fin 1 → AddCircle (1 : ℝ) ↦ ‖sliceDet p c (polydiscChar θ')‖) =
        fun θ' ↦ ‖eval (polydiscChar θ') (sliceDetPoly p c)‖ := by
      ext θ'; simp
    rw [hfun]
    exact ((continuous_eval (sliceDetPoly p c)).comp (continuous_polydiscChar 1)).norm
  have hmeas_int : Measurable (fun θ' : Fin 1 → AddCircle (1 : ℝ) ↦
      ENNReal.ofReal ‖sliceDet p c (polydiscChar θ')‖ ^ (1 - q)) :=
    (ENNReal.continuous_ofReal.comp hcont_det).measurable.pow_const (1 - q)
  rw [← hζ_snoc, isLocalLpDerivAt_iff_eventually_lintegral_ball_sliceDet_lt_top hp hc θ₀ hη hz hq]
  let G : (Fin 1 → ℝ) → ℝ := fun h ↦
    ‖sliceDet p c (polydiscChar (θ₀ + fun i ↦ (h i : AddCircle (1 : ℝ))))‖
  have hG_eq (h : Fin 1 → ℝ) :
      G h = ‖sliceDet p c (polydiscChar (θ₀ + fun _ ↦ (h 0 : AddCircle (1 : ℝ))))‖ := by
    have hfun : (fun i : Fin 1 ↦ (h i : AddCircle (1 : ℝ))) =
        fun _ ↦ (h 0 : AddCircle (1 : ℝ)) := by
      ext i; rw [Subsingleton.elim i 0]
    simp [G, hfun]
  constructor
  · rintro ⟨ε₀, hε₀, hball⟩
    by_contra hnot
    push Not at hnot
    let ε : ℝ := min (ε₀ / 2) (δ / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hε₀) (half_pos hδ_pos)
    have hε_lt0 : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀)
    have hε_ltδ : ε < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
    have hε_half : ε < 1 / 2 := lt_trans hε_ltδ hδ_half
    have hlt := hball ε ⟨hε_pos, hε_lt0⟩
    rw [polydiscTorusMeasure_ball_eq_box_real_one θ₀ hε_pos hε_half _ hmeas_int] at hlt
    have htop := lintegral_box_pow_rpow_eq_top hr_pos ha₂ hε_pos hnot (G := G) fun h hh ↦ by
      have h0 : |h 0| < δ := lt_trans (abs_lt.mpr (hh 0 (Set.mem_univ 0))) hε_ltδ
      rw [hG_eq h]; exact (hasymp (h 0) h0).2
    exact not_lt_of_ge (le_of_eq htop.symm) hlt
  · intro hq_lt
    refine ⟨δ, hδ_pos, fun ε ⟨hε_pos, hε_lt⟩ ↦ ?_⟩
    rw [polydiscTorusMeasure_ball_eq_box_real_one θ₀ hε_pos (lt_trans hε_lt hδ_half) _ hmeas_int]
    exact lintegral_box_pow_rpow_lt_top hr_pos ha₁ hε_pos hq hq_lt (G := G) fun h hh ↦ by
      have h0 : |h 0| < δ := lt_trans (abs_lt.mpr (hh 0 (Set.mem_univ 0))) hε_lt
      rw [hG_eq h]; exact (hasymp (h 0) h0).1

/-- **Exact formula for the two-variable local $z_2$-derivative integrability index**:
at every boundary singularity `ζ ∈ polydiscSingularitySet (ratInner p c 0)` of a
finite-singularity bidegree `(n₁, 1)` polynomial `p`,
`localDerivIntegrabilityIndex (ratInner p c 0) ζ = 1 + 1 / contactOrder p ζ`. -/
theorem localDerivIntegrabilityIndex_eq_one_add_inv_contactOrder
    {p : MvPolynomial (Fin 2) ℂ} (hp : IsFiniteSingularityPoly p)
    {c : ℂ} (hc : ‖c‖ = 1) {ζ : Fin 2 → ℂ}
    (hζ : ζ ∈ polydiscSingularitySet (ratInner p c 0)) :
    localDerivIntegrabilityIndex (ratInner p c 0) ζ =
      ((1 + 1 / (contactOrder p ζ : ℝ) : ℝ) : EReal) := by
  rw [localDerivIntegrabilityIndex_eq_coe_iff
    (isLocalLpDerivAt_one_of_isFiniteSingularity hp hc ζ)]
  refine ⟨fun q hq1 hq_lt ↦
      (isLocalLpDerivAt_iff_lt_one_add_inv_contactOrder hp hc hζ hq1).mpr hq_lt,
    fun q hq_gt ↦ ?_⟩
  have h1_le : 1 ≤ q := by
    have : (0 : ℝ) ≤ 1 / (contactOrder p ζ : ℝ) := by positivity
    linarith
  rw [isLocalLpDerivAt_iff_lt_one_add_inv_contactOrder hp hc hζ h1_le]
  linarith

end ContactOrder

end Papers.arxiv_2207_08961
