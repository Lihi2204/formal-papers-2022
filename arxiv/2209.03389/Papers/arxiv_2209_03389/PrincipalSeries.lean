module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuantong Qu, "On explicit computation of
   Curtis homomorphisms for $GL(n,\mathbb{F}_q)$", arXiv:2209.03389 (v1),
   https://arxiv.org/abs/2209.03389. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03389.GelfandGraev
public import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.RepresentationTheory.Irreducible

/-!
# Principal Series Representations, Generalized Steinberg, and Split-Torus Curtis Homomorphisms

Formalization of Section 1.2 (`arXiv:2209.03389v1`, `main.tex` lines 360–502) and Section 2.1
(`main.tex` lines 529–557): Borel characters (`borelChar`), principal series (`principalSeriesRep`,
`principalSeriesSpace`, `principalSeriesFDRep`), the Whittaker vector `whittakerVector` (Lemma 1.1
and uniqueness), Whittaker matrix coefficients (`whittakerMatrixCoeff`, `whittakerFunction`),
generalized Steinberg (`generalizedSteinberg`, Kilmoyer uniqueness, Prop. 1.1 Whittaker model,
Prop. 1.2 Bessel proportionality, eq. (3.11) duality), and split-torus Curtis homomorphisms
(`torusAlgChar`, `curtisTorusCharAlgHom`, `curtisHomSplitTorus`) with `ZMod 3` witnesses.

## Source correspondence

* Section 1.2: `borelChar`, `principalSeriesSpace`, `principalSeriesRep`, `whittakerVector`,
  `principalSeriesRep_upperUnitriangular_whittakerVector` (Lemma 1.1), `whittakerMatrixCoeff`,
  `whittakerFunction`, `generalizedSteinberg`, `whittakerModel_generalizedSteinberg_eq_range`
  (Prop. 1.1), `besselFunction_generalizedSteinberg_eq` (Prop. 1.2).
* Section 2.1: `torusAlgChar`, `curtisTorusCharAlgHom`, `curtisHomSplitTorus`,
  `torusAlgChar_comp_curtisHomSplitTorus`, `curtisHomSplitTorus_unique`.
* Section 3 (eq. (3.11)): `star_whittakerFunction`, `whittakerFunction_inv`,
  `whittakerFunction_gMaxII_inv`.

## Formalization Notes

None in this module (the exact Bruhat sum uses `lowerBruhatSlice n F w`).
-/

public section

namespace Papers.arxiv_2209_03389

open scoped BigOperators Matrix ComplexConjugate Pointwise
open CategoryTheory TauCeti
open Matrix (lowerTriangularGroup lowerUnitriangularGroup
  isLowerUnitriangular_def lowerUnitriangularGroup_le_lowerTriangularGroup)

/-! ### Private Helpers -/

section PrivateHelpers

private lemma norm_coe_monoidHom_units_eq_one {G : Type*} [Group G] [Finite G]
    (θ : G →* ℂˣ) (x : G) : ‖((θ x : ℂˣ) : ℂ)‖ = 1 := by
  let _ : Fintype G := Fintype.ofFinite G
  have hpow : ((θ x : ℂˣ) : ℂ) ^ Fintype.card G = 1 := by
    have h1 : θ x ^ Fintype.card G = 1 := by rw [← map_pow, pow_card_eq_one, map_one]
    simpa [Units.val_pow_eq_pow_val] using congrArg (fun u : ℂˣ ↦ (u : ℂ)) h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp
    (by rw [← norm_pow, hpow, norm_one])

private lemma star_coe_monoidHom_units_eq_inv {G : Type*} [Group G] [Finite G]
    (θ : G →* ℂˣ) (x : G) : star ((θ x : ℂˣ) : ℂ) = (((θ x)⁻¹ : ℂˣ) : ℂ) := by
  rw [Units.val_inv_eq_inv_val]; refine eq_inv_of_mul_eq_one_right ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    norm_coe_monoidHom_units_eq_one θ x, one_pow, Complex.ofReal_one]

private lemma strictMono_perm_eq_one {n : ℕ} (w : Equiv.Perm (Fin n)) (hw : StrictMono w) :
    w = 1 := by
  have hle : ∀ (f : Equiv.Perm (Fin n)), StrictMono f → ∀ x : Fin n, x ≤ f x := fun f hf x ↦ by
    have hind : ∀ (k : ℕ) (hk : k < n), k ≤ (f ⟨k, hk⟩).1 := fun k ↦ by
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih => intro hk; exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
          (hf (by simp [Fin.lt_def] : (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩)))
    exact hind x.1 x.isLt
  have hw_inv : StrictMono (w⁻¹ : Equiv.Perm (Fin n)) := fun a b hab ↦ by
    by_contra hle'
    exact hab.not_ge (by simpa [Equiv.Perm.inv_def] using hw.monotone (not_lt.mp hle'))
  ext x; exact congrArg Fin.val (le_antisymm (by simpa using hle w⁻¹ hw_inv (w x)) (hle w hw x))

private lemma exists_adjacent_inversion_of_perm_ne_one {n : ℕ} {w : Equiv.Perm (Fin n)}
    (hw : w ≠ 1) : ∃ i : Fin n, ∃ hi : i.1 + 1 < n, w ⟨i.1 + 1, hi⟩ < w i := by
  by_contra h; push Not at h
  have hstep : ∀ (d : ℕ) (i : Fin n) (hd : i.1 + d < n), w i ≤ w ⟨i.1 + d, hd⟩ := fun d ↦ by
    induction d with
    | zero => intro i _; exact le_rfl
    | succ d ih => intro i hd; exact le_trans (ih i (by omega)) (h ⟨i.1 + d, by omega⟩ hd)
  have hmono : Monotone w := fun i j hij ↦ by
    have heq : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
    simpa [heq] using hstep (j.1 - i.1) i (by omega)
  exact hw (strictMono_perm_eq_one w (hmono.strictMono_of_injective w.injective))

private lemma transvectionUnit_mem_lowerUnitriangularGroup {n : ℕ} {F : Type*} [CommRing F]
    {a b : Fin n} (hab : b < a) (c : F) :
    TauCeti.transvectionUnit hab.ne' c ∈ lowerUnitriangularGroup (Fin n) F := by
  rw [Matrix.LowerUnitriangularGroup.mem_iff, isLowerUnitriangular_def]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
    rw [TauCeti.coe_transvectionUnit, Matrix.transvection, Matrix.add_apply,
      Matrix.one_apply_ne hij'.ne, zero_add, Matrix.single_apply]
    split_ifs with hp
    · exact False.elim (hab.not_gt (hp.1 ▸ hp.2 ▸ hij'))
    · rfl
  · rw [TauCeti.coe_transvectionUnit, Matrix.transvection, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.single_apply]
    split_ifs with hp
    · exact False.elim (hab.ne (hp.2.trans hp.1.symm))
    · exact add_zero 1

private lemma gelfandGraevInner_smul_right {n : ℕ} {F : Type*} [Field F] [Finite F]
    (c : ℂ) (x y : GL (Fin n) F → ℂ) :
    gelfandGraevInner n x (c • y) = star c * gelfandGraevInner n x y := by
  rw [← gelfandGraevInner_conj_symm, gelfandGraevInner_smul_left, star_mul',
    gelfandGraevInner_conj_symm]

private lemma gelfandGraevInner_sum_left {n : ℕ} {F : Type*} [Field F] [Finite F]
    {ι : Type*} (s : Finset ι) (f : ι → GL (Fin n) F → ℂ) (y : GL (Fin n) F → ℂ) :
    gelfandGraevInner n (∑ i ∈ s, f i) y = ∑ i ∈ s, gelfandGraevInner n (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _; simp [gelfandGraevInner_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, gelfandGraevInner_add_left, ih, Finset.sum_insert ha]

end PrivateHelpers

/-! ### 1. Borel Characters and Principal Series Representations -/

section BorelAndPrincipalSeries

variable (n : ℕ) {F : Type*}

/-- Unit-valued Borel character $\underline{\chi}_n : B_n^-(F) \to \mathbb{C}^\times$ sending a
lower-triangular matrix $b$ to $\prod_{i=0}^{n-1} \chi_i(b_{i,i})$. -/
@[expose] def borelCharUnits [CommRing F] (χ : Fin n → Fˣ →* ℂˣ) :
    lowerTriangularGroup (Fin n) F →* ℂˣ where
  toFun b := ∏ i : Fin n, χ i (lowerTriangularDiag b i)
  map_one' := by simp
  map_mul' _ _ := by simp only [map_mul, Pi.mul_apply, ← Finset.prod_mul_distrib]
/-- Borel character $\underline{\chi}_n : B_n^-(F) \to \mathbb{C}$ sending a lower-triangular
matrix $b$ to $\prod_{i=0}^{n-1} \chi_i(b_{i,i})$. -/
@[expose] def borelChar [CommRing F] (χ : Fin n → Fˣ →* ℂˣ) :
    lowerTriangularGroup (Fin n) F →* ℂ :=
  (Units.coeHom ℂ).comp (borelCharUnits n χ)
theorem borelChar_def [CommRing F] (χ : Fin n → Fˣ →* ℂˣ) (b : lowerTriangularGroup (Fin n) F) :
    borelChar n χ b = ((borelCharUnits n χ b : ℂˣ) : ℂ) := rfl
theorem borelChar_apply [CommRing F] (χ : Fin n → Fˣ →* ℂˣ) (b : lowerTriangularGroup (Fin n) F) :
    borelChar n χ b = ∏ i : Fin n, ((χ i (lowerTriangularDiag b i) : ℂˣ) : ℂ) := by
  simp [borelChar, borelCharUnits]
@[simp] theorem borelChar_diagonalHom [CommRing F] (χ : Fin n → Fˣ →* ℂˣ) (t : Fin n → Fˣ) :
    borelChar n χ (lowerTriangularDiagonalHom t) =
      ∏ i : Fin n, ((χ i (t i) : ℂˣ) : ℂ) := by simp [borelChar_apply]
theorem borelChar_ne_zero [CommRing F] (χ : Fin n → Fˣ →* ℂˣ) (b : lowerTriangularGroup (Fin n) F) :
    borelChar n χ b ≠ 0 := by rw [borelChar_def]; exact Units.ne_zero _
theorem norm_borelChar_eq_one [CommRing F] [Finite F] (χ : Fin n → Fˣ →* ℂˣ)
    (b : lowerTriangularGroup (Fin n) F) : ‖borelChar n χ b‖ = 1 :=
  norm_coe_monoidHom_units_eq_one (borelCharUnits n χ) b
@[simp] theorem star_borelChar_eq_inv [CommRing F] [Finite F] (χ : Fin n → Fˣ →* ℂˣ)
    (b : lowerTriangularGroup (Fin n) F) : star (borelChar n χ b) = (borelChar n χ b)⁻¹ := by
  rw [borelChar_def, star_coe_monoidHom_units_eq_inv, Units.val_inv_eq_inv_val]
theorem borelChar_mul_star_self [CommRing F] [Finite F] (χ : Fin n → Fˣ →* ℂˣ)
    (b : lowerTriangularGroup (Fin n) F) : borelChar n χ b * star (borelChar n χ b) = 1 := by
  rw [star_borelChar_eq_inv, mul_inv_cancel₀ (borelChar_ne_zero n χ b)]
theorem star_borelChar_mul_self [CommRing F] [Finite F] (χ : Fin n → Fˣ →* ℂˣ)
    (b : lowerTriangularGroup (Fin n) F) : star (borelChar n χ b) * borelChar n χ b = 1 := by
  rw [mul_comm, borelChar_mul_star_self]
/-- The **principal series space** $\mathcal{V}_{\underline{\chi}_n} =
\mathrm{Ind}_{B_n^-}^{G_n} \underline{\chi}_n$ of functions $f : \mathrm{GL}_n(F) \to \mathbb{C}$
satisfying $f(b g) = \underline{\chi}_n(b) f(g)$ for all $b \in B_n^-(F)$ and
$g \in \mathrm{GL}_n(F)$. -/
@[expose] def principalSeriesSpace [CommRing F] (χ : Fin n → Fˣ →* ℂˣ) :
    Submodule ℂ (GL (Fin n) F → ℂ) where
  carrier := {f | ∀ (b : lowerTriangularGroup (Fin n) F) (g : GL (Fin n) F),
    f ((b : GL (Fin n) F) * g) = borelChar n χ b * f g}
  add_mem' hf₁ hf₂ b g := by simp [hf₁ b g, hf₂ b g, mul_add]
  zero_mem' _ _ := by simp
  smul_mem' c f hf b g := by simp [hf b g]; ring

@[simp, grind =] theorem mem_principalSeriesSpace_iff [CommRing F] (χ : Fin n → Fˣ →* ℂˣ)
    {f : GL (Fin n) F → ℂ} :
    f ∈ principalSeriesSpace n χ ↔ ∀ (b : lowerTriangularGroup (Fin n) F) (g : GL (Fin n) F),
      f ((b : GL (Fin n) F) * g) = borelChar n χ b * f g := Iff.rfl

/-- `principalSeriesSpace n χ` as a `Subrepresentation` of the right regular representation. -/
@[expose] def principalSeriesSubrep [CommRing F] (χ : Fin n → Fˣ →* ℂˣ) :
    Subrepresentation (rightRegularRep (GL (Fin n) F) ℂ) where
  toSubmodule := principalSeriesSpace n χ
  apply_mem_toSubmodule g' f hf b g := by
    change f ((b : GL (Fin n) F) * g * g') = borelChar n χ b * f (g * g')
    rw [mul_assoc, hf b (g * g')]

@[simp] theorem toSubmodule_principalSeriesSubrep [CommRing F] (χ : Fin n → Fˣ →* ℂˣ) :
    (principalSeriesSubrep n χ).toSubmodule = principalSeriesSpace n χ := rfl

/-- The **principal series representation** $(\pi_{\underline{\chi}_n},
\mathcal{V}_{\underline{\chi}_n})$ of $\mathrm{GL}_n(F)$. -/
@[expose] def principalSeriesRep [CommRing F] (χ : Fin n → Fˣ →* ℂˣ) :
    Representation ℂ (GL (Fin n) F) (principalSeriesSpace n χ) :=
  (principalSeriesSubrep n χ).toRepresentation

@[simp, grind =] theorem coe_principalSeriesRep_apply [CommRing F] (χ : Fin n → Fˣ →* ℂˣ)
    (g' : GL (Fin n) F) (f : principalSeriesSpace n χ) (g : GL (Fin n) F) :
    ((principalSeriesRep n χ g' f : principalSeriesSpace n χ) : GL (Fin n) F → ℂ) g =
      (f : GL (Fin n) F → ℂ) (g * g') := rfl

/-- Coset-representative evaluation identifies `principalSeriesSpace n χ` with functions on
`Quotient (QuotientGroup.rightRel (lowerTriangularGroup (Fin n) F))`. -/
noncomputable def principalSeriesSpaceEquivQuotFun [CommRing F] (χ : Fin n → Fˣ →* ℂˣ) :
    principalSeriesSpace n χ ≃ₗ[ℂ]
      (Quotient (QuotientGroup.rightRel (lowerTriangularGroup (Fin n) F)) → ℂ) where
  toFun f q := f.1 q.out
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun φ := ⟨fun g ↦ borelChar n χ (Rep.rightCosetFactor g) * φ (Quotient.mk'' g), fun b g ↦ by
    dsimp only; rw [Rep.rightCoset_mk_mul, Rep.rightCosetFactor_mul, map_mul, mul_assoc]⟩
  left_inv f := Subtype.ext <| funext fun g ↦ by
    dsimp only; have hf := f.2 (Rep.rightCosetFactor g) (Quotient.out (Quotient.mk'' g :
      Quotient (QuotientGroup.rightRel (lowerTriangularGroup (Fin n) F))))
    rw [← hf, Rep.rightCosetFactor_mul_out]
  right_inv φ := funext fun q ↦ by
    dsimp only; rw [Rep.rightCosetFactor_out, map_one, one_mul, Quotient.out_eq']

@[simp] theorem principalSeriesSpaceEquivQuotFun_apply [CommRing F] (χ : Fin n → Fˣ →* ℂˣ)
    (f : principalSeriesSpace n χ)
    (q : Quotient (QuotientGroup.rightRel (lowerTriangularGroup (Fin n) F))) :
    principalSeriesSpaceEquivQuotFun n χ f q = (f : GL (Fin n) F → ℂ) q.out := by rfl

@[simp] theorem principalSeriesSpaceEquivQuotFun_symm_apply [CommRing F] (χ : Fin n → Fˣ →* ℂˣ)
    (φ : Quotient (QuotientGroup.rightRel (lowerTriangularGroup (Fin n) F)) → ℂ)
    (g : GL (Fin n) F) :
    ((principalSeriesSpaceEquivQuotFun n χ).symm φ : GL (Fin n) F → ℂ) g =
      borelChar n χ (Rep.rightCosetFactor g) * φ (Quotient.mk'' g) := by rfl

section FinitePrincipalSeries
variable [Field F] [Finite F]

instance instFiniteDimensionalPrincipalSeriesSpace (χ : Fin n → Fˣ →* ℂˣ) :
    FiniteDimensional ℂ (principalSeriesSpace n χ) := by
  let _ : Finite (GL (Fin n) F) := inferInstance; infer_instance

/-- The dimension of `principalSeriesSpace n χ` equals `[G_n : B_n^-]`. -/
theorem finrank_principalSeriesSpace (χ : Fin n → Fˣ →* ℂˣ) :
    Module.finrank ℂ (principalSeriesSpace n χ) = (lowerTriangularGroup (Fin n) F).index := by
  classical
  let _ : Fintype (Quotient (QuotientGroup.rightRel (lowerTriangularGroup (Fin n) F))) :=
    Fintype.ofFinite _
  rw [(principalSeriesSpaceEquivQuotFun n χ).finrank_eq, Module.finrank_fintype_fun_eq_card,
    ← Nat.card_eq_fintype_card, Subgroup.index_eq_card, Nat.card_congr
      (QuotientGroup.quotientRightRelEquivQuotientLeftRel (lowerTriangularGroup (Fin n) F)).symm]

/-- The principal series representation packaged in `FDRep ℂ (GL (Fin n) F)`. -/
noncomputable def principalSeriesFDRep (χ : Fin n → Fˣ →* ℂˣ) : FDRep ℂ (GL (Fin n) F) :=
  FDRep.ofShrink (principalSeriesRep n χ)

/-- Equivalence between `(principalSeriesFDRep n χ).ρ` and `principalSeriesRep n χ`. -/
noncomputable def principalSeriesFDRepEquiv (χ : Fin n → Fˣ →* ℂˣ) :
    Representation.Equiv (principalSeriesFDRep n χ).ρ (principalSeriesRep n χ) :=
  FDRep.ofShrinkEquiv (principalSeriesRep n χ)

theorem finrank_principalSeriesFDRep (χ : Fin n → Fˣ →* ℂˣ) :
    Module.finrank ℂ (principalSeriesFDRep n χ) = (lowerTriangularGroup (Fin n) F).index := by
  rw [principalSeriesFDRep, FDRep.finrank_ofShrink, finrank_principalSeriesSpace]

/-- The Hermitian inner product is invariant under `principalSeriesRep n χ`. -/
theorem gelfandGraevInner_principalSeriesRep_invariant (χ : Fin n → Fˣ →* ℂˣ)
    (g' : GL (Fin n) F) (f₁ f₂ : principalSeriesSpace n χ) :
    gelfandGraevInner n (principalSeriesRep n χ g' f₁ : GL (Fin n) F → ℂ)
      (principalSeriesRep n χ g' f₂ : GL (Fin n) F → ℂ) =
      gelfandGraevInner n (f₁ : GL (Fin n) F → ℂ) (f₂ : GL (Fin n) F → ℂ) :=
  gelfandGraevInner_rightRegularRep_invariant n g' f₁.1 f₂.1

/-- Adjointness for `gelfandGraevInner`: `⟨π(g') f₁, f₂⟩ = ⟨f₁, π(g'⁻¹) f₂⟩`. -/
theorem gelfandGraevInner_principalSeriesRep_adjoint (χ : Fin n → Fˣ →* ℂˣ)
    (g' : GL (Fin n) F) (f₁ f₂ : principalSeriesSpace n χ) :
    gelfandGraevInner n (principalSeriesRep n χ g' f₁ : GL (Fin n) F → ℂ) (f₂ : GL (Fin n) F → ℂ) =
      gelfandGraevInner n (f₁ : GL (Fin n) F → ℂ)
        (principalSeriesRep n χ g'⁻¹ f₂ : GL (Fin n) F → ℂ) := by
  have h := gelfandGraevInner_principalSeriesRep_invariant n χ g'⁻¹
    (principalSeriesRep n χ g' f₁) f₂
  simpa only [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
    using h.symm

/-- Exact Bruhat formula for the inner product on `principalSeriesSpace n χ`. -/
theorem gelfandGraevInner_principalSeriesSpace_eq_sum_bruhat (χ : Fin n → Fˣ →* ℂˣ)
    (f₁ f₂ : principalSeriesSpace n χ) :
    let _ : ∀ w : Equiv.Perm (Fin n), Fintype (lowerBruhatSlice n F w) := fun _ ↦ Fintype.ofFinite _
    gelfandGraevInner n (f₁ : GL (Fin n) F → ℂ) (f₂ : GL (Fin n) F → ℂ) =
      ((lowerTriangularGroup (Fin n) F).index : ℂ)⁻¹ *
        ∑ w : Equiv.Perm (Fin n), ∑ u : lowerBruhatSlice n F w,
          (f₁ : GL (Fin n) F → ℂ) (TauCeti.permutationGL (k := F) w * (u : GL (Fin n) F)) *
            star ((f₂ : GL (Fin n) F → ℂ)
              (TauCeti.permutationGL (k := F) w * (u : GL (Fin n) F))) := by
  classical
  let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _
  let _ : Fintype (lowerTriangularGroup (Fin n) F) := Fintype.ofFinite _
  let _ : ∀ w : Equiv.Perm (Fin n), Fintype (lowerBruhatSlice n F w) := fun _ ↦ Fintype.ofFinite _
  rw [gelfandGraevInner_def]
  have hsum : (∑ g : GL (Fin n) F, (f₁ : GL (Fin n) F → ℂ) g * star ((f₂ : GL (Fin n) F → ℂ) g)) =
      (Nat.card (lowerTriangularGroup (Fin n) F) : ℂ) * ∑ w : Equiv.Perm (Fin n),
        ∑ u : lowerBruhatSlice n F w,
          (f₁ : GL (Fin n) F → ℂ) (TauCeti.permutationGL (k := F) w * (u : GL (Fin n) F)) *
            star ((f₂ : GL (Fin n) F → ℂ)
              (TauCeti.permutationGL (k := F) w * (u : GL (Fin n) F))) := by
    rw [← Fintype.sum_equiv (lowerBruhatNormalFormEquiv n F)
      (fun p : (Σ w : Equiv.Perm (Fin n),
          lowerTriangularGroup (Fin n) F × lowerBruhatSlice n F w) ↦
        (f₁ : GL (Fin n) F → ℂ) ((p.2.1 : GL (Fin n) F) * TauCeti.permutationGL (k := F) p.1 *
          (p.2.2 : GL (Fin n) F)) * star ((f₂ : GL (Fin n) F → ℂ) ((p.2.1 : GL (Fin n) F) *
          TauCeti.permutationGL (k := F) p.1 * (p.2.2 : GL (Fin n) F)))) _ fun _ ↦ rfl,
      Fintype.sum_sigma]
    simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ (w : Equiv.Perm (Fin n)) (b : lowerTriangularGroup (Fin n) F),
        (∑ u : lowerBruhatSlice n F w, (f₁ : GL (Fin n) F → ℂ) ((b : GL (Fin n) F) *
          TauCeti.permutationGL (k := F) w * (u : GL (Fin n) F)) *
          star ((f₂ : GL (Fin n) F → ℂ) ((b : GL (Fin n) F) *
            TauCeti.permutationGL (k := F) w * (u : GL (Fin n) F)))) =
        ∑ u : lowerBruhatSlice n F w,
          (f₁ : GL (Fin n) F → ℂ) (TauCeti.permutationGL (k := F) w * (u : GL (Fin n) F)) *
            star ((f₂ : GL (Fin n) F → ℂ)
              (TauCeti.permutationGL (k := F) w * (u : GL (Fin n) F))) := fun w b ↦
      Finset.sum_congr rfl fun u _ ↦ by
        rw [mul_assoc (b : GL (Fin n) F), f₁.2 b _, f₂.2 b _, star_mul', mul_mul_mul_comm,
          borelChar_mul_star_self, one_mul]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      nsmul_eq_mul, ← Finset.mul_sum]
  have hB_ne : (Nat.card (lowerTriangularGroup (Fin n) F) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hG_eq : (Nat.card (GL (Fin n) F) : ℂ) = (Nat.card (lowerTriangularGroup (Fin n) F) : ℂ) *
      ((lowerTriangularGroup (Fin n) F).index : ℂ) := by
    exact_mod_cast (Subgroup.card_mul_index (lowerTriangularGroup (Fin n) F)).symm
  dsimp only; rw [hsum, hG_eq]; field_simp [hB_ne]

end FinitePrincipalSeries

/-! ### 2. Whittaker Vector and Lemma 1.1 -/

section WhittakerVector

variable [Field F]

/-- The **Whittaker vector** $\psi_n \in \mathcal{V}_{\underline{\chi}_n}$ supported on
$B_n^-(F) U_n(F)$, where $\psi_n(b u) = \underline{\chi}_n(b)\psi_{U_n}(u)$. -/
noncomputable def whittakerVector (ψ : AddChar F ℂ) (χ : Fin n → Fˣ →* ℂˣ) :
    principalSeriesSpace n χ where
  val g :=
    let p := (lowerBruhatNormalFormEquiv n F).symm g
    if p.1 = 1 then
      borelChar n χ p.2.1 * unipotentChar n ψ
        ⟨(p.2.2 : GL (Fin n) F), lowerBruhatSlice_le_upperUnitriangularGroup p.1 p.2.2.2⟩
    else 0
  property b₀ g := by
    classical
    let p := (lowerBruhatNormalFormEquiv n F).symm g
    have hp : (lowerBruhatNormalFormEquiv n F) p = g :=
      (lowerBruhatNormalFormEquiv n F).apply_symm_apply g
    have hbg : (lowerBruhatNormalFormEquiv n F).symm ((b₀ : GL (Fin n) F) * g) =
        ⟨p.1, b₀ * p.2.1, p.2.2⟩ := by
      apply (lowerBruhatNormalFormEquiv n F).symm_apply_eq.mpr
      rw [lowerBruhatNormalFormEquiv_apply, Subgroup.coe_mul, mul_assoc, mul_assoc,
        ← mul_assoc (p.2.1 : GL (Fin n) F), ← lowerBruhatNormalFormEquiv_apply p.1 p.2.1 p.2.2, hp]
    dsimp only; rw [hbg]; dsimp only
    split_ifs <;> [rw [map_mul, mul_assoc]; rw [mul_zero]]

theorem whittakerVector_apply_normalForm (ψ : AddChar F ℂ) (χ : Fin n → Fˣ →* ℂˣ)
    (w : Equiv.Perm (Fin n)) (b : lowerTriangularGroup (Fin n) F) (u : lowerBruhatSlice n F w) :
    (whittakerVector n ψ χ : GL (Fin n) F → ℂ)
        ((b : GL (Fin n) F) * TauCeti.permutationGL (k := F) w * (u : GL (Fin n) F)) =
      if w = 1 then
        borelChar n χ b * unipotentChar n ψ
          ⟨(u : GL (Fin n) F), lowerBruhatSlice_le_upperUnitriangularGroup w u.2⟩
      else 0 := by
  have hq : (lowerBruhatNormalFormEquiv n F).symm ((b : GL (Fin n) F) *
      TauCeti.permutationGL (k := F) w * (u : GL (Fin n) F)) = ⟨w, b, u⟩ := by
    rw [← lowerBruhatNormalFormEquiv_apply w b u, (lowerBruhatNormalFormEquiv n F).symm_apply_apply]
  dsimp only [whittakerVector]
  by_cases hw : w = 1
  · have hq1 : ((lowerBruhatNormalFormEquiv n F).symm ((b : GL (Fin n) F) *
        TauCeti.permutationGL (k := F) w * (u : GL (Fin n) F))).1 = 1 := by rw [hq]; exact hw
    rw [ite_eq_left hq1, ite_eq_left hw]
    exact congrArg₂ (· * ·)
      (congrArg (fun x : (Σ w', lowerTriangularGroup (Fin n) F × lowerBruhatSlice n F w') ↦
        borelChar n χ x.2.1) hq)
      (congrArg (fun x : (Σ w', lowerTriangularGroup (Fin n) F × lowerBruhatSlice n F w') ↦
        unipotentChar n ψ ⟨(x.2.2 : GL (Fin n) F),
          lowerBruhatSlice_le_upperUnitriangularGroup x.1 x.2.2.2⟩) hq)
  · have hq1 : ((lowerBruhatNormalFormEquiv n F).symm ((b : GL (Fin n) F) *
        TauCeti.permutationGL (k := F) w * (u : GL (Fin n) F))).1 ≠ 1 := by rw [hq]; exact hw
    rw [ite_eq_right hq1, ite_eq_right hw]

theorem whittakerVector_apply_perm_mul_upperUnitriangular (ψ : AddChar F ℂ)
    (χ : Fin n → Fˣ →* ℂˣ) (w : Equiv.Perm (Fin n)) (u : upperUnitriangularGroup (Fin n) F) :
    (whittakerVector n ψ χ : GL (Fin n) F → ℂ)
        (TauCeti.permutationGL (k := F) w * (u : GL (Fin n) F)) =
      if w = 1 then unipotentChar n ψ u else 0 := by
  by_cases hw : w = 1
  · subst hw; have hu : (u : GL (Fin n) F) ∈ lowerBruhatSlice n F 1 := by
      rw [lowerBruhatSlice_one]; exact u.2
    simpa only [OneMemClass.coe_one, one_mul, map_one, ↓reduceIte, Subtype.coe_eta] using
      whittakerVector_apply_normalForm n ψ χ 1 1 ⟨u, hu⟩
  · let p := (lowerBruhatNormalFormEquiv n F).symm
      (TauCeti.permutationGL (k := F) w * (u : GL (Fin n) F))
    have hp : (p.2.1 : GL (Fin n) F) * TauCeti.permutationGL (k := F) p.1 *
        (p.2.2 : GL (Fin n) F) = TauCeti.permutationGL (k := F) w * (u : GL (Fin n) F) :=
      (lowerBruhatNormalFormEquiv n F).apply_symm_apply _
    have hp1 : p.1 = w := eq_of_lowerTriangular_mul_perm_mul_upperUnitriangular_eq
      (b₁ := p.2.1) (b₂ := 1)
      (u₁ := ⟨p.2.2, lowerBruhatSlice_le_upperUnitriangularGroup p.1 p.2.2.2⟩) (u₂ := u)
      (by simpa using hp)
    change (if p.1 = 1 then _ else 0) = if w = 1 then unipotentChar n ψ u else 0
    rw [ite_eq_right (hp1 ▸ hw), ite_eq_right hw]

@[simp] theorem whittakerVector_apply_upperUnitriangular (ψ : AddChar F ℂ)
    (χ : Fin n → Fˣ →* ℂˣ) (u : upperUnitriangularGroup (Fin n) F) :
    (whittakerVector n ψ χ : GL (Fin n) F → ℂ) (u : GL (Fin n) F) = unipotentChar n ψ u := by
  have h := whittakerVector_apply_perm_mul_upperUnitriangular n ψ χ 1 u
  rwa [map_one, one_mul, ite_eq_left rfl] at h

@[simp] theorem whittakerVector_apply_one (ψ : AddChar F ℂ) (χ : Fin n → Fˣ →* ℂˣ) :
    (whittakerVector n ψ χ : GL (Fin n) F → ℂ) 1 = 1 := by
  rw [← OneMemClass.coe_one (upperUnitriangularGroup (Fin n) F),
    whittakerVector_apply_upperUnitriangular, map_one]

theorem whittakerVector_apply_of_notMem_borel_mul_unipotent (ψ : AddChar F ℂ)
    (χ : Fin n → Fˣ →* ℂˣ) {g : GL (Fin n) F}
    (hg : g ∉ (lowerTriangularGroup (Fin n) F : Set (GL (Fin n) F)) *
      (upperUnitriangularGroup (Fin n) F : Set (GL (Fin n) F))) :
    (whittakerVector n ψ χ : GL (Fin n) F → ℂ) g = 0 := by
  let p := (lowerBruhatNormalFormEquiv n F).symm g
  have hp : (p.2.1 : GL (Fin n) F) * TauCeti.permutationGL (k := F) p.1 *
      (p.2.2 : GL (Fin n) F) = g := (lowerBruhatNormalFormEquiv n F).apply_symm_apply g
  have hne : p.1 ≠ 1 := fun h1 ↦ hg <| by
    have h1' : TauCeti.permutationGL (k := F) p.1 = 1 := by rw [h1, map_one]
    exact ⟨p.2.1, p.2.1.2, p.2.2, lowerBruhatSlice_le_upperUnitriangularGroup p.1 p.2.2.2,
      by rw [← hp, h1', mul_one]⟩
  change (if p.1 = 1 then _ else 0) = 0; exact ite_eq_right hne

theorem whittakerVector_ne_zero (ψ : AddChar F ℂ) (χ : Fin n → Fˣ →* ℂˣ) :
    whittakerVector n ψ χ ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun f : principalSeriesSpace n χ ↦ (f : GL (Fin n) F → ℂ) 1) h
  rw [whittakerVector_apply_one] at h1; exact one_ne_zero h1

/-- Equivariance of the Whittaker vector under right translation by `U_n(F)`:
$\pi_{\underline{\chi}_n}(u') \psi_n = \psi_{U_n}(u') \psi_n$. -/
theorem principalSeriesRep_upperUnitriangular_whittakerVector (ψ : AddChar F ℂ)
    (χ : Fin n → Fˣ →* ℂˣ) (u' : upperUnitriangularGroup (Fin n) F) :
    principalSeriesRep n χ (u' : GL (Fin n) F) (whittakerVector n ψ χ) =
      unipotentChar n ψ u' • whittakerVector n ψ χ := by
  ext g; obtain ⟨w, b, u, rfl⟩ := exists_lowerTriangular_mul_perm_mul_upperUnitriangular g
  simp only [coe_principalSeriesRep_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hf1 : (whittakerVector n ψ χ : GL (Fin n) F → ℂ) ((b : GL (Fin n) F) *
      TauCeti.permutationGL (k := F) w * (u : GL (Fin n) F) * (u' : GL (Fin n) F)) =
      borelChar n χ b * (whittakerVector n ψ χ : GL (Fin n) F → ℂ)
        (TauCeti.permutationGL (k := F) w *
          ((u * u' : upperUnitriangularGroup (Fin n) F) : GL (Fin n) F)) := by
    rw [Subgroup.coe_mul, mul_assoc (b : GL (Fin n) F), mul_assoc (b : GL (Fin n) F),
      (whittakerVector n ψ χ).2 b _, ← mul_assoc (TauCeti.permutationGL (k := F) w)]
  have hf2 : (whittakerVector n ψ χ : GL (Fin n) F → ℂ)
      ((b : GL (Fin n) F) * TauCeti.permutationGL (k := F) w * (u : GL (Fin n) F)) =
      borelChar n χ b * (whittakerVector n ψ χ : GL (Fin n) F → ℂ)
        (TauCeti.permutationGL (k := F) w * (u : GL (Fin n) F)) := by
    rw [mul_assoc (b : GL (Fin n) F), (whittakerVector n ψ χ).2 b _]
  rw [hf1, hf2, whittakerVector_apply_perm_mul_upperUnitriangular,
    whittakerVector_apply_perm_mul_upperUnitriangular]
  split_ifs
  · rw [map_mul]; ring
  · ring

/-- Uniqueness of the `(U_n, ψ)`-Whittaker vector in `principalSeriesSpace n χ`: when `ψ ≠ 1`,
any vector satisfying `π(u) f = ψ_{U_n}(u) • f` for all `u ∈ U_n(F)` is a scalar multiple of
`whittakerVector n ψ χ`. -/
theorem eq_smul_whittakerVector_of_isWhittaker (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)
    (χ : Fin n → Fˣ →* ℂˣ) {f : principalSeriesSpace n χ}
    (hf : ∀ u : upperUnitriangularGroup (Fin n) F,
      principalSeriesRep n χ (u : GL (Fin n) F) f = unipotentChar n ψ u • f) :
    f = ((f : GL (Fin n) F → ℂ) 1) • whittakerVector n ψ χ := by
  have hf_val : ∀ (u : upperUnitriangularGroup (Fin n) F) (g : GL (Fin n) F),
      (f : GL (Fin n) F → ℂ) (g * (u : GL (Fin n) F)) =
        unipotentChar n ψ u * (f : GL (Fin n) F → ℂ) g := fun u g ↦ by
    simpa [coe_principalSeriesRep_apply] using
      congrArg (fun v : principalSeriesSpace n χ ↦ (v : GL (Fin n) F → ℂ) g) (hf u)
  have hvanish : ∀ w : Equiv.Perm (Fin n), w ≠ 1 →
      (f : GL (Fin n) F → ℂ) (TauCeti.permutationGL (k := F) w) = 0 := fun w hw ↦ by
    obtain ⟨i, hi, hinv⟩ := exists_adjacent_inversion_of_perm_ne_one hw
    let j : Fin n := ⟨i.1 + 1, hi⟩; have hij : i < j := Fin.lt_def.mpr (Nat.lt_succ_self i.1)
    obtain ⟨c, hc⟩ : ∃ c : F, ψ c ≠ 1 := by
      by_contra h1; push Not at h1; exact hψ (by ext c; exact h1 c)
    let u : upperUnitriangularGroup (Fin n) F :=
      ⟨TauCeti.transvectionUnit hij.ne c, transvectionUnit_mem_upperUnitriangularGroup hij c⟩
    have hconj_mem : TauCeti.permutationGL (k := F) w * (u : GL (Fin n) F) *
        (TauCeti.permutationGL (k := F) w)⁻¹ ∈ lowerUnitriangularGroup (Fin n) F := by
      have h := TauCeti.permutationGL_inv_mul_transvectionUnit_mul_permutationGL (A := F) w⁻¹
        hij.ne c
      rw [show TauCeti.permutationGL (k := F) w * (u : GL (Fin n) F) *
          (TauCeti.permutationGL (k := F) w)⁻¹ =
          TauCeti.transvectionUnit (w.injective.ne hij.ne) c by simpa [map_inv] using h]
      exact transvectionUnit_mem_lowerUnitriangularGroup hinv c
    let b : lowerTriangularGroup (Fin n) F :=
      ⟨_, lowerUnitriangularGroup_le_lowerTriangularGroup hconj_mem⟩
    have hborel : borelChar n χ b = 1 := by
      simp [borelChar_apply, (lowerTriangularDiag_eq_one_iff b).mpr hconj_mem]
    have h1 : (f : GL (Fin n) F → ℂ) (TauCeti.permutationGL (k := F) w * (u : GL (Fin n) F)) =
        (f : GL (Fin n) F → ℂ) (TauCeti.permutationGL (k := F) w) := by
      rw [show TauCeti.permutationGL (k := F) w * (u : GL (Fin n) F) =
          (b : GL (Fin n) F) * TauCeti.permutationGL (k := F) w by simp [b, mul_assoc],
        f.2 b _, hborel, one_mul]
    have h2 : (f : GL (Fin n) F → ℂ) (TauCeti.permutationGL (k := F) w * (u : GL (Fin n) F)) =
        ψ c * (f : GL (Fin n) F → ℂ) (TauCeti.permutationGL (k := F) w) := by
      rw [hf_val u, show unipotentChar n ψ u = ψ c by
        simpa [u, j] using unipotentChar_transvectionUnit ψ hij c]
    exact (mul_eq_zero.mp (by rw [sub_mul, one_mul, ← h2, h1, sub_self])).resolve_left
      (sub_ne_zero.mpr hc)
  ext g; obtain ⟨w, b, u, rfl⟩ := exists_lowerTriangular_mul_perm_mul_upperUnitriangular g
  rw [mul_assoc (b : GL (Fin n) F), f.2 b _, hf_val u, Submodule.coe_smul, Pi.smul_apply,
    smul_eq_mul, (whittakerVector n ψ χ).2 b _, whittakerVector_apply_perm_mul_upperUnitriangular]
  by_cases hw : w = 1
  · subst hw; simp only [map_one, ↓reduceIte]; ring
  · simp only [hw, ↓reduceIte, hvanish w hw, mul_zero]

/-- Projection onto the `(U_n, ψ)`-isotypic subspace inside `principalSeriesSpace n χ`. -/
noncomputable def principalSeriesUnipotentProj [Finite F] (ψ : AddChar F ℂ)
    (χ : Fin n → Fˣ →* ℂˣ) : principalSeriesSpace n χ →ₗ[ℂ] principalSeriesSpace n χ where
  toFun f :=
    let _ : Fintype (upperUnitriangularGroup (Fin n) F) := Fintype.ofFinite _
    (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ)⁻¹ • ∑ u : upperUnitriangularGroup (Fin n) F,
      (unipotentChar n ψ u)⁻¹ • principalSeriesRep n χ (u : GL (Fin n) F) f
  map_add' _ _ := by
    let _ : Fintype (upperUnitriangularGroup (Fin n) F) := Fintype.ofFinite _
    simp only [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' c _ := by
    let _ : Fintype (upperUnitriangularGroup (Fin n) F) := Fintype.ofFinite _
    simp only [map_smul, smul_comm c, Finset.smul_sum, RingHom.id_apply]

theorem principalSeriesUnipotentProj_def [Finite F]
    [Fintype (upperUnitriangularGroup (Fin n) F)] (ψ : AddChar F ℂ) (χ : Fin n → Fˣ →* ℂˣ)
    (f : principalSeriesSpace n χ) :
    principalSeriesUnipotentProj n ψ χ f = (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ)⁻¹ •
      ∑ u : upperUnitriangularGroup (Fin n) F,
        (unipotentChar n ψ u)⁻¹ • principalSeriesRep n χ (u : GL (Fin n) F) f := by
  simp only [principalSeriesUnipotentProj, LinearMap.coe_mk, AddHom.coe_mk]; congr 2; convert rfl

theorem principalSeriesRep_principalSeriesUnipotentProj [Finite F] (ψ : AddChar F ℂ)
    (χ : Fin n → Fˣ →* ℂˣ) (v : upperUnitriangularGroup (Fin n) F)
    (f : principalSeriesSpace n χ) :
    principalSeriesRep n χ (v : GL (Fin n) F) (principalSeriesUnipotentProj n ψ χ f) =
      unipotentChar n ψ v • principalSeriesUnipotentProj n ψ χ f := by
  let _ : Fintype (upperUnitriangularGroup (Fin n) F) := Fintype.ofFinite _
  rw [principalSeriesUnipotentProj_def]
  simp only [map_smul, map_sum, smul_comm (unipotentChar n ψ v)]; congr 1; rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft v) _ _ fun u ↦ ?_
  simp only [Equiv.coe_mulLeft, Subgroup.coe_mul, map_mul, mul_apply_eq_comp, smul_smul]
  congr 1; rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (unipotentChar_ne_zero n ψ v), one_mul]

theorem gelfandGraevInner_principalSeriesUnipotentProj_whittakerVector [Finite F]
    (ψ : AddChar F ℂ) (χ : Fin n → Fˣ →* ℂˣ) (f : principalSeriesSpace n χ) :
    gelfandGraevInner n ((principalSeriesUnipotentProj n ψ χ f : principalSeriesSpace n χ) :
        GL (Fin n) F → ℂ) (whittakerVector n ψ χ : GL (Fin n) F → ℂ) =
      gelfandGraevInner n (f : GL (Fin n) F → ℂ) (whittakerVector n ψ χ : GL (Fin n) F → ℂ) := by
  let _ : Fintype (upperUnitriangularGroup (Fin n) F) := Fintype.ofFinite _
  rw [principalSeriesUnipotentProj_def, Submodule.coe_smul, gelfandGraevInner_smul_left,
    Submodule.coe_sum, show ((∑ u : upperUnitriangularGroup (Fin n) F,
      ((unipotentChar n ψ u)⁻¹ • principalSeriesRep n χ (u : GL (Fin n) F) f :
        principalSeriesSpace n χ)) : GL (Fin n) F → ℂ) =
      ∑ u : upperUnitriangularGroup (Fin n) F, (unipotentChar n ψ u)⁻¹ •
        ((principalSeriesRep n χ (u : GL (Fin n) F) f : principalSeriesSpace n χ) :
          GL (Fin n) F → ℂ) by ext; simp [Finset.sum_apply],
    gelfandGraevInner_sum_left]
  have hterm : ∀ u : upperUnitriangularGroup (Fin n) F,
      gelfandGraevInner n ((unipotentChar n ψ u)⁻¹ • ((principalSeriesRep n χ (u : GL (Fin n) F) f :
        principalSeriesSpace n χ) : GL (Fin n) F → ℂ)) (whittakerVector n ψ χ : GL (Fin n) F → ℂ) =
        gelfandGraevInner n (f : GL (Fin n) F → ℂ) (whittakerVector n ψ χ : GL (Fin n) F → ℂ) :=
    fun u ↦ by
      rw [gelfandGraevInner_smul_left, gelfandGraevInner_principalSeriesRep_adjoint,
        show (u : GL (Fin n) F)⁻¹ = ((u⁻¹ : upperUnitriangularGroup (Fin n) F) : GL (Fin n) F)
          from rfl, principalSeriesRep_upperUnitriangular_whittakerVector,
        unipotentChar_inv, Submodule.coe_smul, gelfandGraevInner_smul_right, star_inv₀,
        star_unipotentChar, inv_inv, ← mul_assoc,
        inv_mul_cancel₀ (unipotentChar_ne_zero n ψ u), one_mul]
  rw [Finset.sum_congr rfl fun u _ ↦ hterm u, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]

/-- The **generalized Steinberg representation** $\mathcal{V}_{\underline{\chi}_n}^S \le
\mathcal{V}_{\underline{\chi}_n}$ generated by the Whittaker vector $\psi_n$. -/
noncomputable def generalizedSteinberg (ψ : AddChar F ℂ) (χ : Fin n → Fˣ →* ℂˣ) :
    Subrepresentation (principalSeriesRep n χ) where
  toSubmodule := Submodule.span ℂ
    (Set.range fun g : GL (Fin n) F ↦ principalSeriesRep n χ g (whittakerVector n ψ χ))
  apply_mem_toSubmodule g' v hv := by
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun c _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hv
    rintro _ ⟨g, rfl⟩; refine Submodule.subset_span ⟨g' * g, ?_⟩; dsimp only; rw [map_mul]; rfl

theorem whittakerVector_mem_generalizedSteinberg (ψ : AddChar F ℂ) (χ : Fin n → Fˣ →* ℂˣ) :
    whittakerVector n ψ χ ∈ (generalizedSteinberg n ψ χ).toSubmodule :=
  Submodule.subset_span ⟨1, by simp⟩

theorem generalizedSteinberg_ne_bot (ψ : AddChar F ℂ) (χ : Fin n → Fˣ →* ℂˣ) :
    generalizedSteinberg n ψ χ ≠ ⊥ := fun h0 ↦ by
  have hm := whittakerVector_mem_generalizedSteinberg n ψ χ
  rw [h0, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hm
  exact whittakerVector_ne_zero n ψ χ hm

end WhittakerVector

end BorelAndPrincipalSeries

/-! ### 3. Whittaker Matrix Coefficients, Generalized Steinberg, and Bessel Proportionality -/

section GeneralizedSteinbergAndBessel

variable (n : ℕ) {F : Type*} [Field F] [Finite F] (ψ : AddChar F ℂ) (χ : Fin n → Fˣ →* ℂˣ)

/-- Matrix coefficient $W_\psi(f)(g) = \langle \pi_{\underline{\chi}_n}(g) f, \psi_n \rangle$
mapping `principalSeriesSpace n χ` into `gelfandGraevSpace n ψ`. -/
noncomputable def whittakerMatrixCoeff (f : principalSeriesSpace n χ) : gelfandGraevSpace n ψ where
  val g := gelfandGraevInner n (principalSeriesRep n χ g f : GL (Fin n) F → ℂ)
    (whittakerVector n ψ χ : GL (Fin n) F → ℂ)
  property u g := by
    dsimp only
    rw [map_mul, mul_apply_eq_comp, gelfandGraevInner_principalSeriesRep_adjoint,
      show (u : GL (Fin n) F)⁻¹ = ((u⁻¹ : upperUnitriangularGroup (Fin n) F) : GL (Fin n) F)
        from rfl, principalSeriesRep_upperUnitriangular_whittakerVector,
      unipotentChar_inv, Submodule.coe_smul, gelfandGraevInner_smul_right, star_inv₀,
      star_unipotentChar, inv_inv]

@[simp] theorem whittakerMatrixCoeff_apply (f : principalSeriesSpace n χ) (g : GL (Fin n) F) :
    (whittakerMatrixCoeff n ψ χ f : GL (Fin n) F → ℂ) g =
      gelfandGraevInner n (principalSeriesRep n χ g f : GL (Fin n) F → ℂ)
        (whittakerVector n ψ χ : GL (Fin n) F → ℂ) := by rfl

/-- Coset-sum formula for `whittakerMatrixCoeff`:
$W_\psi(f)(g) = [G_n : B_n^-]^{-1} \sum_{u \in U_n} (\pi_{\underline{\chi}_n}(g) f)(u)
\overline{\psi_{U_n}(u)}$. -/
theorem whittakerMatrixCoeff_apply_eq_sum_upperUnitriangular (f : principalSeriesSpace n χ)
    (g : GL (Fin n) F) :
    let _ : Fintype (upperUnitriangularGroup (Fin n) F) := Fintype.ofFinite _
    (whittakerMatrixCoeff n ψ χ f : GL (Fin n) F → ℂ) g =
      ((lowerTriangularGroup (Fin n) F).index : ℂ)⁻¹ *
        ∑ u : upperUnitriangularGroup (Fin n) F,
          ((principalSeriesRep n χ g f : principalSeriesSpace n χ) : GL (Fin n) F → ℂ)
            (u : GL (Fin n) F) * star (unipotentChar n ψ u) := by
  classical
  let _ : Fintype (upperUnitriangularGroup (Fin n) F) := Fintype.ofFinite _
  let _ : ∀ w : Equiv.Perm (Fin n), Fintype (lowerBruhatSlice n F w) := fun _ ↦ Fintype.ofFinite _
  have hbru := gelfandGraevInner_principalSeriesSpace_eq_sum_bruhat n χ
    (principalSeriesRep n χ g f) (whittakerVector n ψ χ)
  dsimp only at hbru; rw [whittakerMatrixCoeff_apply, hbru]; congr 1
  have hsum1 : (∑ w : Equiv.Perm (Fin n), ∑ u : lowerBruhatSlice n F w,
      ((principalSeriesRep n χ g f : principalSeriesSpace n χ) : GL (Fin n) F → ℂ)
        (TauCeti.permutationGL (k := F) w * (u : GL (Fin n) F)) *
      star ((whittakerVector n ψ χ : GL (Fin n) F → ℂ)
        (TauCeti.permutationGL (k := F) w * (u : GL (Fin n) F)))) =
      ∑ u : lowerBruhatSlice n F 1,
        ((principalSeriesRep n χ g f : principalSeriesSpace n χ) : GL (Fin n) F → ℂ)
          (TauCeti.permutationGL (k := F) 1 * (u : GL (Fin n) F)) *
        star ((whittakerVector n ψ χ : GL (Fin n) F → ℂ)
          (TauCeti.permutationGL (k := F) 1 * (u : GL (Fin n) F))) :=
    Finset.sum_eq_single 1
      (fun w _ hw ↦ Finset.sum_eq_zero fun u _ ↦ by
        let u' : upperUnitriangularGroup (Fin n) F :=
          ⟨u, lowerBruhatSlice_le_upperUnitriangularGroup w u.2⟩
        change _ * star ((whittakerVector n ψ χ : GL (Fin n) F → ℂ)
          (TauCeti.permutationGL (k := F) w * (u' : GL (Fin n) F))) = 0
        rw [whittakerVector_apply_perm_mul_upperUnitriangular n ψ χ w u', ite_eq_right hw,
          star_zero, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ 1) h)
  rw [hsum1]
  let e : lowerBruhatSlice n F 1 ≃ upperUnitriangularGroup (Fin n) F :=
    { toFun := fun u ↦ ⟨u.1, lowerBruhatSlice_le_upperUnitriangularGroup 1 u.2⟩,
      invFun := fun u ↦ ⟨u.1, (lowerBruhatSlice_one (n := n) (F := F)).symm ▸ u.2⟩,
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl }
  refine Fintype.sum_equiv e _ _ fun u ↦ ?_
  have hcoe : ((e u : upperUnitriangularGroup (Fin n) F) : GL (Fin n) F) = (u : GL (Fin n) F) := rfl
  simp only [map_one, one_mul]; rw [← hcoe, whittakerVector_apply_upperUnitriangular]

/-- Intertwining map
$W_\psi : \mathcal{V}_{\underline{\chi}_n} \to \mathrm{Ind}_{U_n}^{G_n}\psi$. -/
noncomputable def whittakerMatrixCoeffMap :
    Representation.IntertwiningMap (principalSeriesRep n χ) (gelfandGraevRep n ψ) where
  toFun := whittakerMatrixCoeff n ψ χ
  map_add' f₁ f₂ := by
    ext g; change gelfandGraevInner n (principalSeriesRep n χ g (f₁ + f₂) : GL (Fin n) F → ℂ) _ =
      _ + _; rw [map_add, Submodule.coe_add, gelfandGraevInner_add_left]; rfl
  map_smul' c f := by
    ext g; change gelfandGraevInner n (principalSeriesRep n χ g (c • f) : GL (Fin n) F → ℂ) _ =
      c * _; rw [map_smul, Submodule.coe_smul, gelfandGraevInner_smul_left]; rfl
  isIntertwining' g' := by
    ext f g; change gelfandGraevInner n (principalSeriesRep n χ g
      (principalSeriesRep n χ g' f) : GL (Fin n) F → ℂ) _ =
      gelfandGraevInner n (principalSeriesRep n χ (g * g') f : GL (Fin n) F → ℂ) _
    rw [map_mul, mul_apply_eq_comp]

@[simp] theorem whittakerMatrixCoeffMap_apply (f : principalSeriesSpace n χ) :
    whittakerMatrixCoeffMap n ψ χ f = whittakerMatrixCoeff n ψ χ f := by rfl

/-- The **Whittaker function** $\Psi_{\underline{\chi}_n}^{\mathrm{GL}_n} = W_\psi(\psi_n)$. -/
noncomputable def whittakerFunction : gelfandGraevSpace n ψ :=
  whittakerMatrixCoeff n ψ χ (whittakerVector n ψ χ)

theorem whittakerFunction_def :
    whittakerFunction n ψ χ = whittakerMatrixCoeff n ψ χ (whittakerVector n ψ χ) := by rfl

theorem whittakerFunction_apply (g : GL (Fin n) F) :
    let _ : Fintype (upperUnitriangularGroup (Fin n) F) := Fintype.ofFinite _
    (whittakerFunction n ψ χ : GL (Fin n) F → ℂ) g =
      ((lowerTriangularGroup (Fin n) F).index : ℂ)⁻¹ * ∑ u : upperUnitriangularGroup (Fin n) F,
        (whittakerVector n ψ χ : GL (Fin n) F → ℂ) ((u : GL (Fin n) F) * g) *
          star (unipotentChar n ψ u) := by
  rw [whittakerFunction_def, whittakerMatrixCoeff_apply_eq_sum_upperUnitriangular]; rfl

/-- Value of the Whittaker function at the identity: $|U_n| / [G_n : B_n^-]$. -/
@[simp] theorem whittakerFunction_one :
    (whittakerFunction n ψ χ : GL (Fin n) F → ℂ) 1 =
      (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ) /
        ((lowerTriangularGroup (Fin n) F).index : ℂ) := by
  let _ : Fintype (upperUnitriangularGroup (Fin n) F) := Fintype.ofFinite _
  rw [whittakerFunction_apply]
  have hterm : ∀ u : upperUnitriangularGroup (Fin n) F,
      (whittakerVector n ψ χ : GL (Fin n) F → ℂ) ((u : GL (Fin n) F) * 1) *
        star (unipotentChar n ψ u) = 1 := fun u ↦ by
    rw [mul_one, whittakerVector_apply_upperUnitriangular, unipotentChar_mul_star_self]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul,
    mul_one, div_eq_inv_mul]

/-- The Whittaker function is `(U_n, ψ)`-equivariant on the right in `gelfandGraevSpace n ψ`. -/
theorem gelfandGraevRep_upperUnitriangular_whittakerFunction
    (u : upperUnitriangularGroup (Fin n) F) :
    gelfandGraevRep n ψ (u : GL (Fin n) F) (whittakerFunction n ψ χ) =
      unipotentChar n ψ u • whittakerFunction n ψ χ := by
  rw [whittakerFunction_def, ← whittakerMatrixCoeffMap_apply]
  have hinter := LinearMap.congr_fun
    ((whittakerMatrixCoeffMap n ψ χ).isIntertwining' (u : GL (Fin n) F))
    (whittakerVector n ψ χ)
  change whittakerMatrixCoeffMap n ψ χ (principalSeriesRep n χ (u : GL (Fin n) F)
      (whittakerVector n ψ χ)) = gelfandGraevRep n ψ (u : GL (Fin n) F)
      (whittakerMatrixCoeffMap n ψ χ (whittakerVector n ψ χ)) at hinter
  rw [← hinter, principalSeriesRep_upperUnitriangular_whittakerVector, map_smul]

/-- `(U_n, ψ)`-bi-equivariance of the Whittaker function. -/
theorem whittakerFunction_biEquiv (u₁ u₂ : upperUnitriangularGroup (Fin n) F)
    (g : GL (Fin n) F) :
    (whittakerFunction n ψ χ : GL (Fin n) F → ℂ) ((u₁ : GL (Fin n) F) * g * (u₂ : GL (Fin n) F)) =
      unipotentChar n ψ u₁ * (whittakerFunction n ψ χ : GL (Fin n) F → ℂ) g *
        unipotentChar n ψ u₂ := by
  have h2 := congrArg (fun v : gelfandGraevSpace n ψ ↦
    (v : GL (Fin n) F → ℂ) ((u₁ : GL (Fin n) F) * g))
    (gelfandGraevRep_upperUnitriangular_whittakerFunction n ψ χ u₂)
  simp only [coe_gelfandGraevRep_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at h2
  rw [h2, (whittakerFunction n ψ χ).2 u₁ g]; ring

/-- Complex-conjugation / inversion duality:
$\overline{\Psi_{\underline{\chi}_n}^{\mathrm{GL}_n}(g)} =
\Psi_{\underline{\chi}_n}^{\mathrm{GL}_n}(g^{-1})$. -/
@[simp] theorem star_whittakerFunction (g : GL (Fin n) F) :
    star ((whittakerFunction n ψ χ : GL (Fin n) F → ℂ) g) =
      (whittakerFunction n ψ χ : GL (Fin n) F → ℂ) g⁻¹ := by
  rw [whittakerFunction_def, whittakerMatrixCoeff_apply, gelfandGraevInner_conj_symm]
  have h := gelfandGraevInner_principalSeriesRep_invariant n χ g⁻¹
    (whittakerVector n ψ χ) (principalSeriesRep n χ g (whittakerVector n ψ χ))
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at h
  exact h.symm

theorem whittakerFunction_inv (g : GL (Fin n) F) :
    (whittakerFunction n ψ χ : GL (Fin n) F → ℂ) g⁻¹ =
      star ((whittakerFunction n ψ χ : GL (Fin n) F → ℂ) g) :=
  (star_whittakerFunction n ψ χ g).symm

/-- Maximal-parabolic conjugation duality (`gMaxII m a⁻¹ = (gMaxI m a)⁻¹`). -/
theorem whittakerFunction_gMaxII_inv (m : ℕ) (χ' : Fin (m + 1) → Fˣ →* ℂˣ) (a : Fˣ) :
    (whittakerFunction (m + 1) ψ χ' : GL (Fin (m + 1)) F → ℂ) (gMaxII m a⁻¹) =
      star ((whittakerFunction (m + 1) ψ χ' : GL (Fin (m + 1)) F → ℂ) (gMaxI m a)) := by
  rw [← gMaxI_inv, whittakerFunction_inv]

/-- **Irreducibility of `generalizedSteinberg n ψ χ`** when `ψ ≠ 1`. -/
theorem isIrreducible_generalizedSteinberg (hψ : ψ ≠ 1) :
    Representation.IsIrreducible (generalizedSteinberg n ψ χ).toRepresentation := by
  have hnt : Nontrivial (generalizedSteinberg n ψ χ).toSubmodule :=
    ⟨⟨⟨whittakerVector n ψ χ, whittakerVector_mem_generalizedSteinberg n ψ χ⟩, 0,
      fun h ↦ whittakerVector_ne_zero n ψ χ (congrArg Subtype.val h)⟩⟩
  refine ⟨fun W ↦ ?_⟩; by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨v, hvW, hv_ne⟩ :
        ∃ v : (generalizedSteinberg n ψ χ).toSubmodule, v ∈ W.toSubmodule ∧ v ≠ 0 := by
      by_contra hall; push Not at hall
      exact hbot (Subrepresentation.toSubmodule_injective ((Submodule.eq_bot_iff _).mpr hall))
    let f : principalSeriesSpace n χ := v.1
    have hf_inner_ne : gelfandGraevInner n (f : GL (Fin n) F → ℂ) (f : GL (Fin n) F → ℂ) ≠ 0 :=
      mt (gelfandGraevInner_self_eq_zero_iff n _).mp (fun h ↦ hv_ne (Subtype.ext (Subtype.ext h)))
    have hex_g : ∃ g : GL (Fin n) F,
        gelfandGraevInner n (principalSeriesRep n χ g f : GL (Fin n) F → ℂ)
          (whittakerVector n ψ χ : GL (Fin n) F → ℂ) ≠ 0 := by
      by_contra h0; push Not at h0
      let M : Submodule ℂ (principalSeriesSpace n χ) :=
        { carrier := {u | gelfandGraevInner n (f : GL (Fin n) F → ℂ) (u : GL (Fin n) F → ℂ) = 0}
          add_mem' := fun {u₁ u₂} h₁ h₂ ↦ by
            change gelfandGraevInner n (f : GL (Fin n) F → ℂ)
              ((u₁ : GL (Fin n) F → ℂ) + (u₂ : GL (Fin n) F → ℂ)) = 0
            rw [← gelfandGraevInner_conj_symm, gelfandGraevInner_add_left, star_add,
              gelfandGraevInner_conj_symm, gelfandGraevInner_conj_symm, h₁, h₂, add_zero]
          zero_mem' := by
            let _ : Fintype (GL (Fin n) F) := Fintype.ofFinite _; simp [gelfandGraevInner_def]
          smul_mem' := fun c {u} hu ↦ by
            change gelfandGraevInner n (f : GL (Fin n) F → ℂ) (c • (u : GL (Fin n) F → ℂ)) = 0
            rw [gelfandGraevInner_smul_right, hu, mul_zero] }
      have hspan : (generalizedSteinberg n ψ χ).toSubmodule ≤ M := Submodule.span_le.mpr <| by
        rintro _ ⟨g, rfl⟩; change gelfandGraevInner n (f : GL (Fin n) F → ℂ)
          (principalSeriesRep n χ g (whittakerVector n ψ χ) : GL (Fin n) F → ℂ) = 0
        have h := h0 g⁻¹; rwa [gelfandGraevInner_principalSeriesRep_adjoint, inv_inv] at h
      exact hf_inner_ne (hspan v.2)
    obtain ⟨g, hg⟩ := hex_g
    let v₁ := (generalizedSteinberg n ψ χ).toRepresentation g v
    have hv₁W : v₁ ∈ W.toSubmodule := W.apply_mem_toSubmodule g hvW
    let _ : Fintype (upperUnitriangularGroup (Fin n) F) := Fintype.ofFinite _
    let v₂ : (generalizedSteinberg n ψ χ).toSubmodule :=
      (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ)⁻¹ •
        ∑ u : upperUnitriangularGroup (Fin n) F, (unipotentChar n ψ u)⁻¹ •
          (generalizedSteinberg n ψ χ).toRepresentation (u : GL (Fin n) F) v₁
    have hv₂W : v₂ ∈ W.toSubmodule := W.toSubmodule.smul_mem _
      (W.toSubmodule.sum_mem fun u _ ↦ W.toSubmodule.smul_mem _ (W.apply_mem_toSubmodule _ hv₁W))
    have hv₂_coe : v₂.1 = principalSeriesUnipotentProj n ψ χ (principalSeriesRep n χ g f) := by
      rw [principalSeriesUnipotentProj_def]; simp only [v₂, v₁, Submodule.coe_smul,
        Submodule.coe_sum]; rfl
    have hv₂_smul := eq_smul_whittakerVector_of_isWhittaker n ψ hψ χ (f := v₂.1) fun u ↦ by
      rw [hv₂_coe]; exact principalSeriesRep_principalSeriesUnipotentProj n ψ χ u _
    let c : ℂ := (v₂.1 : GL (Fin n) F → ℂ) 1
    have hc_inner : gelfandGraevInner n (v₂.1 : GL (Fin n) F → ℂ)
        (whittakerVector n ψ χ : GL (Fin n) F → ℂ) = c * gelfandGraevInner n
          (whittakerVector n ψ χ : GL (Fin n) F → ℂ) (whittakerVector n ψ χ : GL (Fin n) F → ℂ) :=
      by conv_lhs => rw [hv₂_smul, Submodule.coe_smul, gelfandGraevInner_smul_left]
    have hc_ne : c ≠ 0 := fun hc0 ↦ hg <| by
      simpa [hv₂_coe, gelfandGraevInner_principalSeriesUnipotentProj_whittakerVector, hc0] using
        hc_inner
    have hwh_mem : (⟨whittakerVector n ψ χ, whittakerVector_mem_generalizedSteinberg n ψ χ⟩ :
        (generalizedSteinberg n ψ χ).toSubmodule) ∈ W.toSubmodule := by
      have heq : (⟨whittakerVector n ψ χ, whittakerVector_mem_generalizedSteinberg n ψ χ⟩ :
          (generalizedSteinberg n ψ χ).toSubmodule) = c⁻¹ • v₂ := Subtype.ext <| by
        rw [Submodule.coe_smul, hv₂_smul, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
      rw [heq]; exact W.toSubmodule.smul_mem c⁻¹ hv₂W
    refine Subrepresentation.toSubmodule_injective ((Submodule.eq_top_iff').mpr fun x ↦ ?_)
    have hsub : ∀ y : principalSeriesSpace n χ, y ∈ (generalizedSteinberg n ψ χ).toSubmodule →
        ∃ hy : y ∈ (generalizedSteinberg n ψ χ).toSubmodule,
          (⟨y, hy⟩ : (generalizedSteinberg n ψ χ).toSubmodule) ∈ W.toSubmodule := fun y hy ↦ by
      refine Submodule.span_induction ?_ ⟨Submodule.zero_mem _, W.toSubmodule.zero_mem⟩
        (fun _ _ _ _ ⟨h₁, w₁⟩ ⟨h₂, w₂⟩ ↦ ⟨Submodule.add_mem _ h₁ h₂, W.toSubmodule.add_mem w₁ w₂⟩)
        (fun r _ _ ⟨h₁, w₁⟩ ↦ ⟨Submodule.smul_mem _ r h₁, W.toSubmodule.smul_mem r w₁⟩) hy
      rintro _ ⟨g', rfl⟩
      exact ⟨Submodule.subset_span ⟨g', rfl⟩, W.apply_mem_toSubmodule g' hwh_mem⟩
    exact (hsub x.1 x.2).2

/-- The generalized Steinberg representation packaged in `FDRep ℂ (GL (Fin n) F)`. -/
noncomputable def generalizedSteinbergFDRep : FDRep ℂ (GL (Fin n) F) :=
  FDRep.ofShrink (generalizedSteinberg n ψ χ).toRepresentation

/-- Equivalence between `(generalizedSteinbergFDRep n ψ χ).ρ` and
`(generalizedSteinberg n ψ χ).toRepresentation`. -/
noncomputable def generalizedSteinbergFDRepEquiv :
    Representation.Equiv (generalizedSteinbergFDRep n ψ χ).ρ
      (generalizedSteinberg n ψ χ).toRepresentation :=
  FDRep.ofShrinkEquiv (generalizedSteinberg n ψ χ).toRepresentation

theorem simple_generalizedSteinbergFDRep (hψ : ψ ≠ 1) :
    Simple (generalizedSteinbergFDRep n ψ χ) := by
  rw [FDRep.simple_iff_isIrreducible]
  exact Representation.isIrreducible_of_linearEquiv
    (generalizedSteinbergFDRepEquiv n ψ χ).symm.toLinearEquiv
    (fun g v ↦ LinearMap.congr_fun
      ((generalizedSteinbergFDRepEquiv n ψ χ).symm.isIntertwining' g) v)
    (isIrreducible_generalizedSteinberg n ψ χ hψ)

private noncomputable def generalizedSteinbergToGelfandGraev :
    Representation.IntertwiningMap (generalizedSteinberg n ψ χ).toRepresentation
      (gelfandGraevRep n ψ) :=
  (whittakerMatrixCoeffMap n ψ χ).comp (generalizedSteinberg n ψ χ).subtype

private theorem injective_generalizedSteinbergToGelfandGraev (hψ : ψ ≠ 1) :
    Function.Injective (generalizedSteinbergToGelfandGraev n ψ χ) := by
  have hT_ne : generalizedSteinbergToGelfandGraev n ψ χ ≠ 0 := fun h0 ↦ by
    have hw : (generalizedSteinbergToGelfandGraev n ψ χ ⟨whittakerVector n ψ χ,
        whittakerVector_mem_generalizedSteinberg n ψ χ⟩ : GL (Fin n) F → ℂ) 1 = 0 := by
      rw [h0]; rfl
    have h1 : (whittakerFunction n ψ χ : GL (Fin n) F → ℂ) 1 = 0 := by
      simpa [generalizedSteinbergToGelfandGraev, whittakerFunction_def] using hw
    rw [whittakerFunction_one] at h1
    exact div_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      (Nat.cast_ne_zero.mpr Subgroup.index_pos.ne') h1
  exact ((isIrreducible_generalizedSteinberg n ψ χ hψ).injective_or_eq_zero _).resolve_right hT_ne

private noncomputable def fdRepHomEquivIntertwining {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin n) F) V) {Y : FDRep ℂ (GL (Fin n) F)}
    (eY : Representation.Equiv Y.ρ ρ) (π : FDRep ℂ (GL (Fin n) F)) :
    (π ⟶ Y) ≃ₗ[ℂ] Representation.IntertwiningMap π.ρ ρ :=
  ((FDRep.forget₂HomLinearEquiv π Y).symm.trans (Rep.homLinearEquiv _ _)).trans
    { toFun := fun T ↦ eY.toIntertwiningMap.comp T
      invFun := fun T ↦ eY.symm.toIntertwiningMap.comp T
      map_add' := fun _ _ ↦ Representation.IntertwiningMap.ext <| LinearMap.ext fun _ ↦
        eY.toLinearEquiv.map_add _ _
      map_smul' := fun _ _ ↦ Representation.IntertwiningMap.ext <| LinearMap.ext fun _ ↦
        eY.toLinearEquiv.map_smul _ _
      left_inv := fun T ↦ Representation.IntertwiningMap.ext <| LinearMap.ext fun x ↦
        eY.symm_apply_apply (T x)
      right_inv := fun T ↦ Representation.IntertwiningMap.ext <| LinearMap.ext fun x ↦
        eY.apply_symm_apply (T x) }

/-- Explicit morphism embedding `generalizedSteinbergFDRep n ψ χ` into `gelfandGraevFDRep n ψ`
via the Whittaker matrix-coefficient map. -/
noncomputable def whittakerEmbedding :
    generalizedSteinbergFDRep n ψ χ ⟶ gelfandGraevFDRep n ψ :=
  (fdRepHomEquivIntertwining n (gelfandGraevRep n ψ) (gelfandGraevFDRepEquiv n ψ)
    (generalizedSteinbergFDRep n ψ χ)).symm
    ((generalizedSteinbergToGelfandGraev n ψ χ).comp
      (generalizedSteinbergFDRepEquiv n ψ χ).toIntertwiningMap)

theorem whittakerEmbedding_ne_zero : whittakerEmbedding n ψ χ ≠ 0 := by
  let eHom := fdRepHomEquivIntertwining n (gelfandGraevRep n ψ) (gelfandGraevFDRepEquiv n ψ)
    (generalizedSteinbergFDRep n ψ χ)
  let v₀ : generalizedSteinbergFDRep n ψ χ := (generalizedSteinbergFDRepEquiv n ψ χ).symm
    ⟨whittakerVector n ψ χ, whittakerVector_mem_generalizedSteinberg n ψ χ⟩
  intro h0
  have h1 := congrArg (fun f ↦ ((eHom f) v₀ : GL (Fin n) F → ℂ) 1) h0
  have h2 := congrArg (fun S : Representation.IntertwiningMap
      (generalizedSteinbergFDRep n ψ χ).ρ (gelfandGraevRep n ψ) ↦ (S v₀ : GL (Fin n) F → ℂ) 1)
    (eHom.apply_symm_apply ((generalizedSteinbergToGelfandGraev n ψ χ).comp
      (generalizedSteinbergFDRepEquiv n ψ χ).toIntertwiningMap))
  have hlhs : ((eHom (whittakerEmbedding n ψ χ)) v₀ : GL (Fin n) F → ℂ) 1 =
      (whittakerFunction n ψ χ : GL (Fin n) F → ℂ) 1 := by
    change ((eHom (eHom.symm _)) v₀ : GL (Fin n) F → ℂ) 1 = _
    rw [h2]; simp only [Representation.IntertwiningMap.comp_apply,
      generalizedSteinbergToGelfandGraev, Subrepresentation.coe_subtype,
      whittakerMatrixCoeffMap_apply]
    have hv₀ : ((generalizedSteinbergFDRepEquiv n ψ χ).toIntertwiningMap v₀) =
        ⟨whittakerVector n ψ χ, whittakerVector_mem_generalizedSteinberg n ψ χ⟩ :=
      (generalizedSteinbergFDRepEquiv n ψ χ).apply_symm_apply _
    rw [hv₀]; rfl
  have hrhs : ((eHom 0) v₀ : GL (Fin n) F → ℂ) 1 = 0 := by rw [map_zero]; rfl
  rw [hlhs, hrhs, whittakerFunction_one] at h1
  exact div_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    (Nat.cast_ne_zero.mpr Subgroup.index_pos.ne') h1

theorem isGeneric_generalizedSteinberg : IsGeneric n ψ (generalizedSteinbergFDRep n ψ χ) :=
  ⟨whittakerEmbedding n ψ χ, whittakerEmbedding_ne_zero n ψ χ⟩

/-- **Kilmoyer's uniqueness theorem**: every generic simple constituent of
`principalSeriesFDRep n χ` is isomorphic to `generalizedSteinbergFDRep n ψ χ`. -/
theorem generalizedSteinberg_unique_common_constituent (hψ : ψ ≠ 1)
    (π : FDRep ℂ (GL (Fin n) F)) [Simple π]
    (hπ_ps : ∃ f : π ⟶ principalSeriesFDRep n χ, f ≠ 0) (hπ_gen : IsGeneric n ψ π) :
    Nonempty (π ≅ generalizedSteinbergFDRep n ψ χ) := by
  obtain ⟨f, hf⟩ := hπ_ps
  let eHom := fdRepHomEquivIntertwining n (principalSeriesRep n χ) (principalSeriesFDRepEquiv n χ) π
  let T := eHom f
  have hT_ne : T ≠ 0 := fun h0 ↦ hf ((map_eq_zero_iff eHom eHom.injective).mp h0)
  have hT_inj : Function.Injective T :=
    ((FDRep.isIrreducible_of_simple π).injective_or_eq_zero T).resolve_right hT_ne
  obtain ⟨eW⟩ := whittakerModel_iso n ψ π hπ_gen
  let J := besselFunction n ψ hψ π hπ_gen
  let v₀ : π := eW.symm ⟨J, besselFunction_mem n ψ hψ π hπ_gen⟩
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
    have he0 : (⟨J, besselFunction_mem n ψ hψ π hπ_gen⟩ :
        (whittakerModel n ψ π hπ_gen).toSubmodule) = 0 := by simpa [v₀] using congrArg eW h0
    have hJ1 : (J : GL (Fin n) F → ℂ) 1 = 0 := congrArg
      (fun x : (whittakerModel n ψ π hπ_gen).toSubmodule ↦ (x.1 : GL (Fin n) F → ℂ) 1) he0
    rw [besselFunction_one] at hJ1; exact one_ne_zero hJ1
  have hv₀_u : ∀ u : upperUnitriangularGroup (Fin n) F,
      π.ρ (u : GL (Fin n) F) v₀ = unipotentChar n ψ u • v₀ := fun u ↦ by
    apply eW.injective
    have h1 := LinearMap.congr_fun (eW.isIntertwining' (u : GL (Fin n) F)) v₀
    have h2 : (whittakerModel n ψ π hπ_gen).toRepresentation (u : GL (Fin n) F)
        ⟨J, besselFunction_mem n ψ hψ π hπ_gen⟩ =
        unipotentChar n ψ u • ⟨J, besselFunction_mem n ψ hψ π hπ_gen⟩ :=
      Subtype.ext (besselFunction_rep_unit n ψ hψ π hπ_gen u)
    have h3 : eW v₀ = ⟨J, besselFunction_mem n ψ hψ π hπ_gen⟩ := eW.apply_symm_apply _
    change eW (π.ρ (u : GL (Fin n) F) v₀) = eW (unipotentChar n ψ u • v₀)
    have h1' : eW (π.ρ (u : GL (Fin n) F) v₀) = (whittakerModel n ψ π hπ_gen).toRepresentation
        (u : GL (Fin n) F) (eW v₀) := h1
    rw [h1', h3, h2, map_smul, h3]
  have hTv₀_smul := eq_smul_whittakerVector_of_isWhittaker n ψ hψ χ fun u ↦ by
    have h1 := LinearMap.congr_fun (T.isIntertwining' (u : GL (Fin n) F)) v₀
    change T (π.ρ (u : GL (Fin n) F) v₀) = principalSeriesRep n χ (u : GL (Fin n) F) (T v₀) at h1
    rw [← h1, hv₀_u u, map_smul]
  let c : ℂ := (T v₀ : GL (Fin n) F → ℂ) 1
  have hc_ne : c ≠ 0 := fun hc0 ↦ hv₀_ne (hT_inj <| by
    calc T v₀ = c • whittakerVector n ψ χ := hTv₀_smul
      _ = 0 := by rw [hc0, zero_smul]
      _ = T 0 := (map_zero T).symm)
  have hwh_mem : whittakerVector n ψ χ ∈ LinearMap.range T.toLinearMap := ⟨c⁻¹ • v₀, by
    change T (c⁻¹ • v₀) = _; rw [map_smul, hTv₀_smul, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]⟩
  let R : Subrepresentation (principalSeriesRep n χ) :=
    ⟨LinearMap.range T.toLinearMap, fun g _ ⟨v, hv⟩ ↦
      ⟨π.ρ g v, hv ▸ LinearMap.congr_fun (T.isIntertwining' g) v⟩⟩
  have heR : Representation.Equiv π.ρ R.toRepresentation :=
    Representation.Equiv.mk (LinearEquiv.ofInjective T.toLinearMap hT_inj) fun g ↦
      LinearMap.ext fun v ↦ Subtype.ext (LinearMap.congr_fun (T.isIntertwining' g) v)
  have hR_irr : R.toRepresentation.IsIrreducible :=
    Representation.isIrreducible_of_linearEquiv heR.toLinearEquiv
      (fun g v ↦ LinearMap.congr_fun (heR.isIntertwining' g) v) (FDRep.isIrreducible_of_simple π)
  let S' : Subrepresentation R.toRepresentation :=
    ⟨Submodule.comap R.toSubmodule.subtype (generalizedSteinberg n ψ χ).toSubmodule,
      fun g x hx ↦ (generalizedSteinberg n ψ χ).apply_mem_toSubmodule g hx⟩
  have hS'_top : S' = ⊤ := (hR_irr.eq_bot_or_eq_top S').resolve_left fun h0 ↦ by
    have hm : (⟨whittakerVector n ψ χ, hwh_mem⟩ : R.toSubmodule) ∈ S'.toSubmodule :=
      whittakerVector_mem_generalizedSteinberg n ψ χ
    rw [h0, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hm
    exact whittakerVector_ne_zero n ψ χ (congrArg Subtype.val hm)
  have hR_eq : R.toSubmodule = (generalizedSteinberg n ψ χ).toSubmodule := le_antisymm
    (fun x hx ↦ by
      have hm : (⟨x, hx⟩ : R.toSubmodule) ∈ S'.toSubmodule := by
        rw [hS'_top, Subrepresentation.toSubmodule_top]; trivial
      exact hm)
    (Submodule.span_le.mpr <| by rintro _ ⟨g, rfl⟩; exact R.apply_mem_toSubmodule g hwh_mem)
  let eRG : R.toSubmodule ≃ₗ[ℂ] (generalizedSteinberg n ψ χ).toSubmodule :=
    { toFun := fun x ↦ ⟨x.1, hR_eq ▸ x.2⟩, invFun := fun x ↦ ⟨x.1, hR_eq.symm ▸ x.2⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl }
  refine ⟨LinearEquiv.toFDRepIso ((heR.toLinearEquiv.trans eRG).trans
      (generalizedSteinbergFDRepEquiv n ψ χ).symm.toLinearEquiv) fun g x ↦ ?_⟩
  have h1 : heR (π.ρ g x) = R.toRepresentation g (heR x) :=
    LinearMap.congr_fun (heR.isIntertwining' g) x
  have h3 := LinearMap.congr_fun ((generalizedSteinbergFDRepEquiv n ψ χ).symm.isIntertwining' g)
    (eRG (heR x))
  change (generalizedSteinbergFDRepEquiv n ψ χ).symm (eRG (heR (π.ρ g x))) =
    (generalizedSteinbergFDRep n ψ χ).ρ g
      ((generalizedSteinbergFDRepEquiv n ψ χ).symm (eRG (heR x)))
  rw [h1, show eRG (R.toRepresentation g (heR x)) =
      (generalizedSteinberg n ψ χ).toRepresentation g (eRG (heR x)) from Subtype.ext rfl]; exact h3

/-- The Whittaker model of `generalizedSteinbergFDRep n ψ χ` equals the range of
`whittakerMatrixCoeffMap n ψ χ` restricted to `generalizedSteinberg n ψ χ`. -/
theorem whittakerModel_generalizedSteinberg_eq_range (hψ : ψ ≠ 1)
    (hgen : IsGeneric n ψ (generalizedSteinbergFDRep n ψ χ)) :
    whittakerModel n ψ (generalizedSteinbergFDRep n ψ χ) hgen =
      ((whittakerMatrixCoeffMap n ψ χ).comp (generalizedSteinberg n ψ χ).subtype).range := by
  have _ : Simple (generalizedSteinbergFDRep n ψ χ) := simple_generalizedSteinbergFDRep n ψ χ hψ
  let T := generalizedSteinbergToGelfandGraev n ψ χ
  have heT : Representation.Equiv (generalizedSteinberg n ψ χ).toRepresentation
      T.range.toRepresentation :=
    Representation.Equiv.mk (LinearEquiv.ofInjective T.toLinearMap
      (injective_generalizedSteinbergToGelfandGraev n ψ χ hψ)) fun g ↦
      LinearMap.ext fun v ↦ Subtype.ext (LinearMap.congr_fun (T.isIntertwining' g) v)
  exact (whittakerModel_unique n ψ hψ (generalizedSteinbergFDRep n ψ χ) hgen T.range
    ⟨(generalizedSteinbergFDRepEquiv n ψ χ).trans heT⟩).symm

/-- Explicit identification of `generalizedSteinberg n ψ χ` with its Whittaker model via the
matrix-coefficient map $W_\psi$. -/
noncomputable def whittakerMatrixCoeff_generalizedSteinberg_equiv (hψ : ψ ≠ 1)
    (hgen : IsGeneric n ψ (generalizedSteinbergFDRep n ψ χ)) :
    Representation.Equiv (generalizedSteinberg n ψ χ).toRepresentation
      (whittakerModel n ψ (generalizedSteinbergFDRep n ψ χ) hgen).toRepresentation := by
  let T := generalizedSteinbergToGelfandGraev n ψ χ
  have hT_inj := injective_generalizedSteinbergToGelfandGraev n ψ χ hψ
  have hrange : T.range.toSubmodule =
      (whittakerModel n ψ (generalizedSteinbergFDRep n ψ χ) hgen).toSubmodule :=
    congrArg Subrepresentation.toSubmodule
      (whittakerModel_generalizedSteinberg_eq_range n ψ χ hψ hgen).symm
  have hmem : ∀ w : (whittakerModel n ψ (generalizedSteinbergFDRep n ψ χ) hgen).toSubmodule,
      (w.1 : gelfandGraevSpace n ψ) ∈ T.range.toSubmodule := fun w ↦ by rw [hrange]; exact w.2
  let eLin : (generalizedSteinberg n ψ χ).toSubmodule ≃ₗ[ℂ]
      (whittakerModel n ψ (generalizedSteinbergFDRep n ψ χ) hgen).toSubmodule :=
    { toFun := fun v ↦ ⟨T v, hrange ▸ ⟨v, rfl⟩⟩
      invFun := fun w ↦ (LinearEquiv.ofInjective T.toLinearMap hT_inj).symm ⟨w.1, hmem w⟩
      map_add' := fun v₁ v₂ ↦ Subtype.ext (T.map_add v₁ v₂)
      map_smul' := fun c v ↦ Subtype.ext (T.map_smul c v)
      left_inv := fun v ↦ (LinearEquiv.ofInjective T.toLinearMap hT_inj).symm_apply_apply v
      right_inv := fun w ↦ Subtype.ext <| by
        have hr := congrArg (Subtype.val : LinearMap.range T.toLinearMap → gelfandGraevSpace n ψ)
          ((LinearEquiv.ofInjective T.toLinearMap hT_inj).apply_symm_apply ⟨w.1, hmem w⟩)
        dsimp only [LinearEquiv.ofInjective_apply] at hr; exact hr }
  exact Representation.Equiv.mk eLin fun g ↦ LinearMap.ext fun v ↦
    Subtype.ext (LinearMap.congr_fun (T.isIntertwining' g) v)

/-- **Bessel proportionality for the generalized Steinberg representation**:
$J_{\pi_{\underline{\chi}_n}^S} = \frac{[G_n : B_n^-]}{|U_n|}
\Psi_{\underline{\chi}_n}^{\mathrm{GL}_n}$. -/
theorem besselFunction_generalizedSteinberg_eq (hψ : ψ ≠ 1)
    (hgen : IsGeneric n ψ (generalizedSteinbergFDRep n ψ χ)) :
    let _ : Simple (generalizedSteinbergFDRep n ψ χ) := simple_generalizedSteinbergFDRep n ψ χ hψ
    besselFunction n ψ hψ (generalizedSteinbergFDRep n ψ χ) hgen =
      (((lowerTriangularGroup (Fin n) F).index : ℂ) /
        (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ)) • whittakerFunction n ψ χ := by
  let _ : Simple (generalizedSteinbergFDRep n ψ χ) := simple_generalizedSteinbergFDRep n ψ χ hψ
  let c : ℂ := ((lowerTriangularGroup (Fin n) F).index : ℂ) /
    (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ)
  let J := c • whittakerFunction n ψ χ
  have hJ_mem : J ∈ (whittakerModel n ψ (generalizedSteinbergFDRep n ψ χ) hgen).toSubmodule := by
    rw [whittakerModel_generalizedSteinberg_eq_range n ψ χ hψ hgen]
    refine Submodule.smul_mem _ c ⟨⟨whittakerVector n ψ χ,
      whittakerVector_mem_generalizedSteinberg n ψ χ⟩, ?_⟩
    simp only [Representation.IntertwiningMap.coe_toLinearMap,
      Representation.IntertwiningMap.comp_apply, Subrepresentation.coe_subtype,
      whittakerMatrixCoeffMap_apply, whittakerFunction_def]
  have hJ_one : (J : GL (Fin n) F → ℂ) 1 = 1 := by
    simp only [J, c, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, whittakerFunction_one]
    rw [div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr (Nat.card_pos (α :=
      upperUnitriangularGroup (Fin n) F)).ne'),
      div_self (Nat.cast_ne_zero.mpr Subgroup.index_pos.ne')]
  have hJ_u : ∀ u : upperUnitriangularGroup (Fin n) F,
      gelfandGraevRep n ψ (u : GL (Fin n) F) J = unipotentChar n ψ u • J := fun u ↦ by
    simp only [J, map_smul, gelfandGraevRep_upperUnitriangular_whittakerFunction,
      smul_comm c (unipotentChar n ψ u)]
  exact (existsUnique_besselFunction n ψ hψ (generalizedSteinbergFDRep n ψ χ) hgen).unique
    ⟨besselFunction_mem n ψ hψ (generalizedSteinbergFDRep n ψ χ) hgen,
      besselFunction_one n ψ hψ (generalizedSteinbergFDRep n ψ χ) hgen,
      besselFunction_rep_unit n ψ hψ (generalizedSteinbergFDRep n ψ χ) hgen⟩ ⟨hJ_mem, hJ_one, hJ_u⟩

end GeneralizedSteinbergAndBessel

/-! ### 4. Split-Torus Curtis Character Homomorphisms and `curtisHomSplitTorus` -/

section CurtisSplitTorus

variable (n : ℕ) {F : Type*}

/-- Linear extension $\widehat{\theta} : \mathbb{C}[T_n] \to_{\mathrm{Alg}} \mathbb{C}$ of a
character $\theta : T_n \to \mathbb{C}^\times$ of the split diagonal torus. -/
noncomputable def torusAlgChar [CommRing F] (θ : TauCeti.diagonalTorus F n →* ℂˣ) :
    MonoidAlgebra ℂ (TauCeti.diagonalTorus F n) →ₐ[ℂ] ℂ :=
  MonoidAlgebra.lift ℂ ℂ (TauCeti.diagonalTorus F n) ((Units.coeHom ℂ).comp θ)

@[simp] theorem torusAlgChar_single [CommRing F] (θ : TauCeti.diagonalTorus F n →* ℂˣ)
    (t : TauCeti.diagonalTorus F n) (c : ℂ) :
    torusAlgChar n θ (MonoidAlgebra.single t c) =
      c * ((θ t : ℂˣ) : ℂ) := by simp [torusAlgChar, smul_eq_mul]

theorem torusAlgChar_apply [CommRing F] [Fintype (TauCeti.diagonalTorus F n)]
    (θ : TauCeti.diagonalTorus F n →* ℂˣ) (a : MonoidAlgebra ℂ (TauCeti.diagonalTorus F n)) :
    torusAlgChar n θ a = ∑ t : TauCeti.diagonalTorus F n, a.coeff t * ((θ t : ℂˣ) : ℂ) := by
  simp only [torusAlgChar, MonoidAlgebra.lift_apply, smul_eq_mul, MonoidHom.coe_comp,
    Units.coeHom_apply, Function.comp_apply]
  exact Finsupp.sum_fintype _ _ (fun _ ↦ by simp)

/-- Characters of the diagonal torus jointly separate elements of $\mathbb{C}[T_n]$. -/
theorem torusAlgChar_jointly_injective [Field F] [Finite F]
    {a b : MonoidAlgebra ℂ (TauCeti.diagonalTorus F n)}
    (h : ∀ θ : TauCeti.diagonalTorus F n →* ℂˣ, torusAlgChar n θ a = torusAlgChar n θ b) :
    a = b := by
  classical
  let _ : Fintype (TauCeti.diagonalTorus F n) := Fintype.ofFinite _
  let D := Fin n → Fˣ; let e := TauCeti.diagonalTorusEquiv F n
  let eChar : (TauCeti.diagonalTorus F n →* ℂˣ) ≃ (D →* ℂˣ) :=
    { toFun := fun θ ↦ θ.comp e.toMonoidHom, invFun := fun η ↦ η.comp e.symm.toMonoidHom,
      left_inv := fun θ ↦ by ext t; simp, right_inv := fun η ↦ by ext d; simp }
  let _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent D) := by
    have : NeZero ((Monoid.exponent D : ℕ) : ℂ) :=
      ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
    exact IsSepClosed.hasEnoughRootsOfUnity ℂ (Monoid.exponent D)
  have horth : ∀ s t : TauCeti.diagonalTorus F n,
      (∑ θ : TauCeti.diagonalTorus F n →* ℂˣ, (((θ s)⁻¹ : ℂˣ) : ℂ) * ((θ t : ℂˣ) : ℂ)) =
      if t = s then (Nat.card (TauCeti.diagonalTorus F n) : ℂ) else 0 := fun s t ↦ by
    have hsum := (Fintype.sum_equiv eChar
      (fun θ : TauCeti.diagonalTorus F n →* ℂˣ ↦ (((θ s)⁻¹ : ℂˣ) : ℂ) * ((θ t : ℂˣ) : ℂ))
      (fun η : D →* ℂˣ ↦ (((η (e.symm s))⁻¹ : ℂˣ) : ℂ) * ((η (e.symm t) : ℂˣ) : ℂ))
      fun θ ↦ by simp [eChar]).trans
      (CommGroup.sum_inv_mul_monoidHom_apply_eq_ite (e.symm s) (e.symm t))
    rw [hsum, Nat.card_congr e.toEquiv]
    split_ifs with h1 h2 h2 <;> [rfl; exact absurd (e.symm.injective h1) h2;
      exact absurd (congrArg e.symm h2) h1; rfl]
  have hrec : ∀ (x : MonoidAlgebra ℂ (TauCeti.diagonalTorus F n)) (s : TauCeti.diagonalTorus F n),
      (∑ θ : TauCeti.diagonalTorus F n →* ℂˣ, (((θ s)⁻¹ : ℂˣ) : ℂ) * torusAlgChar n θ x) =
      x.coeff s * (Nat.card (TauCeti.diagonalTorus F n) : ℂ) := fun x s ↦ by
    simp_rw [torusAlgChar_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    have hinner : ∀ t : TauCeti.diagonalTorus F n, (∑ θ : TauCeti.diagonalTorus F n →* ℂˣ,
        (((θ s)⁻¹ : ℂˣ) : ℂ) * (x.coeff t * ((θ t : ℂˣ) : ℂ))) =
        x.coeff t * if t = s then (Nat.card (TauCeti.diagonalTorus F n) : ℂ) else 0 := fun t ↦ by
      rw [← horth s t, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hinner]; rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hts; simp [hts]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  ext s
  have heq := congrArg (fun (f : (TauCeti.diagonalTorus F n →* ℂˣ) → ℂ) ↦
    ∑ θ : TauCeti.diagonalTorus F n →* ℂˣ, (((θ s)⁻¹ : ℂˣ) : ℂ) * f θ) (funext h)
  rw [hrec a s, hrec b s] at heq
  exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne') heq

/-- Convert `χ : Fin n → Fˣ →* ℂˣ` to a character `TauCeti.diagonalTorus F n →* ℂˣ`. -/
noncomputable def torusCharOfTuple [CommRing F] (χ : Fin n → Fˣ →* ℂˣ) :
    TauCeti.diagonalTorus F n →* ℂˣ where
  toFun t := ∏ i : Fin n, χ i ((TauCeti.diagonalTorusEquiv F n).symm t i)
  map_one' := by simp
  map_mul' _ _ := by simp only [map_mul, Pi.mul_apply, ← Finset.prod_mul_distrib]

@[simp] theorem torusCharOfTuple_apply [CommRing F] (χ : Fin n → Fˣ →* ℂˣ) (d : Fin n → Fˣ) :
    torusCharOfTuple n χ (TauCeti.diagonalTorusEquiv F n d) = ∏ i : Fin n, χ i (d i) := by
  simp [torusCharOfTuple]

/-- Recover coordinate characters `Fin n → Fˣ →* ℂˣ` from `θ : diagonalTorus F n →* ℂˣ`. -/
noncomputable def tupleOfTorusChar [CommRing F] (θ : TauCeti.diagonalTorus F n →* ℂˣ)
    (i : Fin n) : Fˣ →* ℂˣ where
  toFun x := θ (TauCeti.diagonalTorusEquiv F n (Pi.mulSingle i x))
  map_one' := by simp
  map_mul' _ _ := by simp [Pi.mulSingle_mul]

@[simp] theorem tupleOfTorusChar_apply [CommRing F] (θ : TauCeti.diagonalTorus F n →* ℂˣ)
    (i : Fin n) (x : Fˣ) :
    tupleOfTorusChar n θ i x = θ (TauCeti.diagonalTorusEquiv F n (Pi.mulSingle i x)) := by rfl

/-- Canonical equivalence `(TauCeti.diagonalTorus F n →* ℂˣ) ≃ (Fin n → Fˣ →* ℂˣ)`. -/
noncomputable def torusCharEquivTuple (F : Type*) [CommRing F] :
    (TauCeti.diagonalTorus F n →* ℂˣ) ≃ (Fin n → Fˣ →* ℂˣ) where
  toFun := tupleOfTorusChar n
  invFun := torusCharOfTuple n
  left_inv θ := by
    ext t; simp only [torusCharOfTuple, tupleOfTorusChar_apply, MonoidHom.coe_mk, OneHom.coe_mk]
    have hcomp : (∏ i : Fin n, θ (TauCeti.diagonalTorusEquiv F n
          (Pi.mulSingle i ((TauCeti.diagonalTorusEquiv F n).symm t i)))) =
        θ (TauCeti.diagonalTorusEquiv F n
          (∏ i : Fin n, Pi.mulSingle i ((TauCeti.diagonalTorusEquiv F n).symm t i))) := by
      change (∏ i : Fin n, (θ.comp (TauCeti.diagonalTorusEquiv F n).toMonoidHom)
        (Pi.mulSingle i ((TauCeti.diagonalTorusEquiv F n).symm t i))) = _
      rw [← map_prod (θ.comp (TauCeti.diagonalTorusEquiv F n).toMonoidHom)]; rfl
    have hprod : (∏ i : Fin n, Pi.mulSingle i ((TauCeti.diagonalTorusEquiv F n).symm t i)) =
        (TauCeti.diagonalTorusEquiv F n).symm t := by
      ext j; rw [Finset.prod_apply, Finset.prod_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.mulSingle_eq_of_ne hij.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hcomp, hprod, (TauCeti.diagonalTorusEquiv F n).apply_symm_apply]
  right_inv χ := by
    ext i x; simp only [tupleOfTorusChar_apply, torusCharOfTuple_apply]
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.mulSingle_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi

@[simp] theorem torusCharOfTuple_tupleOfTorusChar [CommRing F]
    (θ : TauCeti.diagonalTorus F n →* ℂˣ) :
    torusCharOfTuple n (tupleOfTorusChar n θ) = θ := (torusCharEquivTuple n F).left_inv θ

@[simp] theorem tupleOfTorusChar_torusCharOfTuple [CommRing F] (χ : Fin n → Fˣ →* ℂˣ) :
    tupleOfTorusChar n (torusCharOfTuple n χ) = χ := (torusCharEquivTuple n F).right_inv χ

/-- Restriction of `borelChar n χ` to `diagonalTorus F n` equals `torusCharOfTuple n χ`. -/
@[simp] theorem borelChar_diagonalTorus [CommRing F] (χ : Fin n → Fˣ →* ℂˣ)
    (t : TauCeti.diagonalTorus F n) :
    borelChar n χ ⟨(t : GL (Fin n) F), diagonalTorus_le_lowerTriangularGroup n F t.2⟩ =
      ((torusCharOfTuple n χ t : ℂˣ) : ℂ) := by
  simp only [borelChar_apply, torusCharOfTuple, MonoidHom.coe_mk, OneHom.coe_mk, Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; congr 1; congr 1; apply Units.ext
  rw [lowerTriangularDiag_apply_val, TauCeti.coe_diagonalTorusEquiv_symm_apply]

section SplitTorusCurtis

variable [Field F] [Finite F] (ψ : AddChar F ℂ) (hψ : ψ ≠ 1)

/-- The torus-character algebra homomorphism $f_{T_n, \theta} : e_{\psi_n} \mathbb{C}[G_n]
e_{\psi_n} \to \mathbb{C}$ associated to $\theta : T_n \to \mathbb{C}^\times$. -/
noncomputable def curtisTorusCharAlgHom (θ : TauCeti.diagonalTorus F n →* ℂˣ) :
    HeckeCorner n ψ →ₐ[ℂ] ℂ :=
  let _ : Simple (generalizedSteinbergFDRep n ψ (tupleOfTorusChar n θ)) :=
    simple_generalizedSteinbergFDRep n ψ (tupleOfTorusChar n θ) hψ
  besselAlgHom n ψ hψ (generalizedSteinbergFDRep n ψ (tupleOfTorusChar n θ))
    (isGeneric_generalizedSteinberg n ψ (tupleOfTorusChar n θ))

/-- Value of $f_{T_n, \theta}$ on a corner generator $e_{\psi_n} g e_{\psi_n}$:
$\frac{[G_n : B_n^-]}{|U_n|} \Psi_{\underline{\chi}_n}^{\mathrm{GL}_n}(g)$. -/
@[simp] theorem curtisTorusCharAlgHom_heckeCornerBasisGen (θ : TauCeti.diagonalTorus F n →* ℂˣ)
    (g : GL (Fin n) F) :
    curtisTorusCharAlgHom n ψ hψ θ (heckeCornerBasisGen n ψ g) =
      ((lowerTriangularGroup (Fin n) F).index : ℂ) /
        (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ) *
        (whittakerFunction n ψ (tupleOfTorusChar n θ) : GL (Fin n) F → ℂ) g := by
  let _ : Simple (generalizedSteinbergFDRep n ψ (tupleOfTorusChar n θ)) :=
    simple_generalizedSteinbergFDRep n ψ (tupleOfTorusChar n θ) hψ
  change besselAlgHom n ψ hψ (generalizedSteinbergFDRep n ψ (tupleOfTorusChar n θ))
    (isGeneric_generalizedSteinberg n ψ (tupleOfTorusChar n θ)) (heckeCornerBasisGen n ψ g) = _
  rw [besselAlgHom_heckeCornerBasisGen,
    besselFunction_generalizedSteinberg_eq n ψ (tupleOfTorusChar n θ) hψ]; rfl

private lemma sum_torus_inv_mul_eq_ite (θ θ₀ : TauCeti.diagonalTorus F n →* ℂˣ) :
    let _ : Fintype (TauCeti.diagonalTorus F n) := Fintype.ofFinite _
    (∑ t : TauCeti.diagonalTorus F n, (((θ t)⁻¹ : ℂˣ) : ℂ) * ((θ₀ t : ℂˣ) : ℂ)) =
      by classical exact if θ = θ₀ then (Nat.card (TauCeti.diagonalTorus F n) : ℂ) else 0 := by
  classical
  let _ : Fintype (TauCeti.diagonalTorus F n) := Fintype.ofFinite _
  let _ : Fintype (Fin n → Fˣ) := Fintype.ofFinite _
  by_cases hθ : θ = θ₀
  · subst hθ; rw [ite_eq_left rfl]
    simp_rw [show ∀ t : TauCeti.diagonalTorus F n, (((θ t)⁻¹ : ℂˣ) : ℂ) * ((θ t : ℂˣ) : ℂ) = 1
      from fun t ↦ by rw [← Units.val_mul, inv_mul_cancel, Units.val_one],
      Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right hθ]; let e := TauCeti.diagonalTorusEquiv F n
    let f : (Fin n → Fˣ) →* ℂˣ :=
      { toFun := fun d ↦ (θ (e d))⁻¹ * θ₀ (e d), map_one' := by simp,
        map_mul' := fun d₁ d₂ ↦ by simp only [map_mul, mul_inv]; exact mul_mul_mul_comm _ _ _ _ }
    have hf_ne : (Units.coeHom ℂ).comp f ≠ 1 := fun h1 ↦ hθ <| by
      ext t; have ht := DFunLike.congr_fun h1 (e.symm t)
      simp only [MonoidHom.coe_comp, Units.coeHom_apply, Function.comp_apply, MonoidHom.one_apply,
        Units.val_eq_one] at ht
      change (θ (e (e.symm t)))⁻¹ * θ₀ (e (e.symm t)) = 1 at ht
      rw [e.apply_symm_apply] at ht; exact congrArg Units.val (inv_mul_eq_one.mp ht)
    exact Eq.trans (Fintype.sum_equiv e _ _ fun d ↦ by simp [f]).symm
      (sum_hom_units_eq_zero ((Units.coeHom ℂ).comp f) hf_ne)

private noncomputable def curtisHomSplitTorusFun (a : HeckeCorner n ψ) :
    MonoidAlgebra ℂ (TauCeti.diagonalTorus F n) :=
  let _ : Fintype (TauCeti.diagonalTorus F n) := Fintype.ofFinite _
  ∑ t : TauCeti.diagonalTorus F n, MonoidAlgebra.single t
    ((Nat.card (TauCeti.diagonalTorus F n) : ℂ)⁻¹ * ∑ θ : TauCeti.diagonalTorus F n →* ℂˣ,
      (((θ t)⁻¹ : ℂˣ) : ℂ) * curtisTorusCharAlgHom n ψ hψ θ a)

private lemma torusAlgChar_curtisHomSplitTorusFun (θ₀ : TauCeti.diagonalTorus F n →* ℂˣ)
    (a : HeckeCorner n ψ) :
    torusAlgChar n θ₀ (curtisHomSplitTorusFun n ψ hψ a) =
      curtisTorusCharAlgHom n ψ hψ θ₀ a := by
  classical
  let _ : Fintype (TauCeti.diagonalTorus F n) := Fintype.ofFinite _
  simp only [curtisHomSplitTorusFun, map_sum, torusAlgChar_single, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ θ : TauCeti.diagonalTorus F n →* ℂˣ,
      (∑ t : TauCeti.diagonalTorus F n, (Nat.card (TauCeti.diagonalTorus F n) : ℂ)⁻¹ *
        ((((θ t)⁻¹ : ℂˣ) : ℂ) * curtisTorusCharAlgHom n ψ hψ θ a) * ((θ₀ t : ℂˣ) : ℂ)) =
      if θ = θ₀ then curtisTorusCharAlgHom n ψ hψ θ₀ a else 0 := fun θ ↦ by
    have hfac : (∑ t : TauCeti.diagonalTorus F n, (Nat.card (TauCeti.diagonalTorus F n) : ℂ)⁻¹ *
          ((((θ t)⁻¹ : ℂˣ) : ℂ) * curtisTorusCharAlgHom n ψ hψ θ a) * ((θ₀ t : ℂˣ) : ℂ)) =
        ((Nat.card (TauCeti.diagonalTorus F n) : ℂ)⁻¹ * curtisTorusCharAlgHom n ψ hψ θ a) *
          ∑ t : TauCeti.diagonalTorus F n, (((θ t)⁻¹ : ℂˣ) : ℂ) * ((θ₀ t : ℂˣ) : ℂ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hfac, sum_torus_inv_mul_eq_ite]; split_ifs with hθ
    · subst hθ; rw [mul_assoc, mul_comm (curtisTorusCharAlgHom n ψ hψ θ a), ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]
    · simp
  simp_rw [hinner]; simp

/-- The **split-torus Curtis homomorphism**
$f_{T_n} : e_{\psi_n}\mathbb{C}[G_n]e_{\psi_n} \to_{\mathrm{Alg}} \mathbb{C}[T_n]$
constructed unconditionally by finite-torus Fourier inversion of `curtisTorusCharAlgHom`. -/
noncomputable def curtisHomSplitTorus :
    HeckeCorner n ψ →ₐ[ℂ] MonoidAlgebra ℂ (TauCeti.diagonalTorus F n) where
  toFun := curtisHomSplitTorusFun n ψ hψ
  map_one' := torusAlgChar_jointly_injective n fun θ ↦ by
    rw [torusAlgChar_curtisHomSplitTorusFun, map_one, map_one]
  map_mul' a b := torusAlgChar_jointly_injective n fun θ ↦ by
    rw [torusAlgChar_curtisHomSplitTorusFun, map_mul, map_mul,
      torusAlgChar_curtisHomSplitTorusFun, torusAlgChar_curtisHomSplitTorusFun]
  map_zero' := by
    let _ : Fintype (TauCeti.diagonalTorus F n) := Fintype.ofFinite _
    change (∑ t : TauCeti.diagonalTorus F n, MonoidAlgebra.single t _) = 0; simp [map_zero]
  map_add' a b := by
    let _ : Fintype (TauCeti.diagonalTorus F n) := Fintype.ofFinite _
    change (∑ t : TauCeti.diagonalTorus F n, MonoidAlgebra.single t _) =
      (∑ t, MonoidAlgebra.single t _) + (∑ t, MonoidAlgebra.single t _)
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by
      simp only [map_add, mul_add, Finset.sum_add_distrib, MonoidAlgebra.single_add]
  commutes' r := torusAlgChar_jointly_injective n fun θ ↦ by
    rw [torusAlgChar_curtisHomSplitTorusFun, AlgHom.commutes, AlgHom.commutes]

omit [Finite F] in
private lemma coeff_sum_single_torus [Fintype (TauCeti.diagonalTorus F n)]
    (c : TauCeti.diagonalTorus F n → ℂ) (t : TauCeti.diagonalTorus F n) :
    (∑ s : TauCeti.diagonalTorus F n, MonoidAlgebra.single s (c s)).coeff t = c t := by
  rw [MonoidAlgebra.coeff_sum, Finset.sum_apply', Finset.sum_eq_single t]
  · simp
  · intro s _ hst; simp [MonoidAlgebra.coeff_single, hst]
  · intro ht; exact absurd (Finset.mem_univ t) ht

theorem curtisHomSplitTorus_coeff (a : HeckeCorner n ψ) (t : TauCeti.diagonalTorus F n) :
    (curtisHomSplitTorus n ψ hψ a).coeff t =
      (Nat.card (TauCeti.diagonalTorus F n) : ℂ)⁻¹ * ∑ θ : TauCeti.diagonalTorus F n →* ℂˣ,
        (((θ t)⁻¹ : ℂˣ) : ℂ) * curtisTorusCharAlgHom n ψ hψ θ a := by
  let _ : Fintype (TauCeti.diagonalTorus F n) := Fintype.ofFinite _
  exact coeff_sum_single_torus n _ t

/-- Diagram commutativity: $\widehat{\theta} \circ f_{T_n} = f_{T_n, \theta}$. -/
@[simp] theorem torusAlgChar_comp_curtisHomSplitTorus (θ : TauCeti.diagonalTorus F n →* ℂˣ) :
    (torusAlgChar n θ).comp (curtisHomSplitTorus n ψ hψ) = curtisTorusCharAlgHom n ψ hψ θ := by
  ext a; exact torusAlgChar_curtisHomSplitTorusFun n ψ hψ θ a

@[simp] theorem torusAlgChar_curtisHomSplitTorus (θ : TauCeti.diagonalTorus F n →* ℂˣ)
    (a : HeckeCorner n ψ) :
    torusAlgChar n θ (curtisHomSplitTorus n ψ hψ a) = curtisTorusCharAlgHom n ψ hψ θ a :=
  torusAlgChar_curtisHomSplitTorusFun n ψ hψ θ a

/-- Uniqueness of the split-torus Curtis homomorphism. -/
theorem curtisHomSplitTorus_unique
    (f : HeckeCorner n ψ →ₐ[ℂ] MonoidAlgebra ℂ (TauCeti.diagonalTorus F n))
    (hf : ∀ θ : TauCeti.diagonalTorus F n →* ℂˣ,
      (torusAlgChar n θ).comp f = curtisTorusCharAlgHom n ψ hψ θ) :
    f = curtisHomSplitTorus n ψ hψ := by
  apply AlgHom.ext; intro a; apply torusAlgChar_jointly_injective n fun θ ↦ ?_
  have h1 := AlgHom.congr_fun (hf θ) a
  change torusAlgChar n θ (f a) = curtisTorusCharAlgHom n ψ hψ θ a at h1
  rw [h1, torusAlgChar_curtisHomSplitTorus]

/-- Coefficient extraction criterion for explicit split-torus Curtis formulas. -/
theorem curtisHomSplitTorus_coeff_eq_of_whittakerFunction_sum (g : GL (Fin n) F)
    (c : TauCeti.diagonalTorus F n → ℂ)
    (hc : let _ : Fintype (TauCeti.diagonalTorus F n) := Fintype.ofFinite _
      ∀ χ : Fin n → Fˣ →* ℂˣ,
        ((lowerTriangularGroup (Fin n) F).index : ℂ) /
            (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ) *
            (whittakerFunction n ψ χ : GL (Fin n) F → ℂ) g =
          ∑ t : TauCeti.diagonalTorus F n, c t * ((torusCharOfTuple n χ t : ℂˣ) : ℂ))
    (t : TauCeti.diagonalTorus F n) :
    (curtisHomSplitTorus n ψ hψ (heckeCornerBasisGen n ψ g)).coeff t = c t := by
  let _ : Fintype (TauCeti.diagonalTorus F n) := Fintype.ofFinite _
  let rhs : MonoidAlgebra ℂ (TauCeti.diagonalTorus F n) :=
    ∑ s : TauCeti.diagonalTorus F n, MonoidAlgebra.single s (c s)
  have heq : curtisHomSplitTorus n ψ hψ (heckeCornerBasisGen n ψ g) = rhs := by
    apply torusAlgChar_jointly_injective n fun θ ↦ ?_
    rw [torusAlgChar_curtisHomSplitTorus, curtisTorusCharAlgHom_heckeCornerBasisGen,
      hc (tupleOfTorusChar n θ)]
    simp only [rhs, map_sum, torusAlgChar_single, torusCharOfTuple_tupleOfTorusChar]
  rw [heq]; exact coeff_sum_single_torus n c t

end SplitTorusCurtis
end CurtisSplitTorus

/-! ### 5. Concrete Non-Vacuity Witnesses over $\mathbb{F}_3$ -/

section Witnesses

private def zmod3SignInt : (ZMod 3)ˣ →* ℤˣ where
  toFun x := if x = 1 then 1 else -1
  map_one' := rfl
  map_mul' := by decide

/-- Nontrivial quadratic character on `(ZMod 3)ˣ` valued in `ℂˣ`. -/
noncomputable def zmod3SignChar : (ZMod 3)ˣ →* ℂˣ :=
  (Units.map (Int.castRingHom ℂ : ℤ →* ℂ)).comp zmod3SignInt

theorem zmod3SignChar_ne_one : zmod3SignChar ≠ 1 := by
  intro h; have h1 := DFunLike.congr_fun h (-1 : (ZMod 3)ˣ)
  have h2 : ((zmod3SignChar (-1 : (ZMod 3)ˣ) : ℂˣ) : ℂ) = 1 := by simp [h1]
  change (((if (-1 : (ZMod 3)ˣ) = 1 then (1 : ℤˣ) else -1 : ℤˣ) : ℤ) : ℂ) = 1 at h2
  rw [ite_eq_right (by decide : (-1 : (ZMod 3)ˣ) ≠ 1)] at h2; norm_num at h2

/-- Non-vacuity witness for `n = 2` over `ZMod 3`: $\Psi_{\underline{\chi}_2}(I_2) = 3 / 4$. -/
theorem whittakerFunction_one_finTwo_zmodThree :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    (whittakerFunction 2 zmod3NontrivialAddChar ![1, zmod3SignChar] :
      GL (Fin 2) (ZMod 3) → ℂ) 1 = 3 / 4 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩; dsimp only
  rw [whittakerFunction_one, natCard_upperUnitriangularGroup, Nat.card_zmod,
    index_lowerTriangularGroup_finTwo_zmodThree]; norm_num

/-- Non-vacuity witness for `n = 3` over `ZMod 3`: $\Psi_{\underline{\chi}_3}(I_3) = 27 / 52$. -/
theorem whittakerFunction_one_finThree_zmodThree :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    (whittakerFunction 3 zmod3NontrivialAddChar ![1, zmod3SignChar, 1] :
      GL (Fin 3) (ZMod 3) → ℂ) 1 = 27 / 52 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩; dsimp only
  rw [whittakerFunction_one, natCard_upperUnitriangularGroup, Nat.card_zmod,
    index_lowerTriangularGroup_finThree_zmodThree]; norm_num

/-- Non-vacuity witness for generalized Steinberg Bessel normalization in `GL_2(ZMod 3)`. -/
theorem besselFunction_generalizedSteinberg_finTwo_zmodThree :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let χ : Fin 2 → (ZMod 3)ˣ →* ℂˣ := ![1, zmod3SignChar]
    let _ : Simple (generalizedSteinbergFDRep 2 zmod3NontrivialAddChar χ) :=
      simple_generalizedSteinbergFDRep 2 zmod3NontrivialAddChar χ zmod3NontrivialAddChar_ne_one
    (besselFunction 2 zmod3NontrivialAddChar zmod3NontrivialAddChar_ne_one
      (generalizedSteinbergFDRep 2 zmod3NontrivialAddChar χ)
      (isGeneric_generalizedSteinberg 2 zmod3NontrivialAddChar χ) :
      GL (Fin 2) (ZMod 3) → ℂ) 1 = 1 :=
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let χ : Fin 2 → (ZMod 3)ˣ →* ℂˣ := ![1, zmod3SignChar]
  let _ : Simple (generalizedSteinbergFDRep 2 zmod3NontrivialAddChar χ) :=
    simple_generalizedSteinbergFDRep 2 zmod3NontrivialAddChar χ zmod3NontrivialAddChar_ne_one
  besselFunction_one 2 zmod3NontrivialAddChar zmod3NontrivialAddChar_ne_one _ _

/-- Non-vacuity witness: `curtisHomSplitTorus` on `heckeCornerBasisGen 1`. -/
theorem curtisHomSplitTorus_heckeCornerBasisGen_one_finTwo_zmodThree :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let curtis := curtisHomSplitTorus 2 zmod3NontrivialAddChar zmod3NontrivialAddChar_ne_one
    curtis (heckeCornerBasisGen 2 zmod3NontrivialAddChar 1) = 1 ∧
      torusAlgChar 2 (torusCharOfTuple 2 ![1, zmod3SignChar])
        (curtis (heckeCornerBasisGen 2 zmod3NontrivialAddChar 1)) = 1 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩; dsimp only; refine ⟨?_, ?_⟩
  · rw [heckeCornerBasisGen_one, map_one]
  · rw [torusAlgChar_curtisHomSplitTorus, curtisTorusCharAlgHom_heckeCornerBasisGen,
      whittakerFunction_one, natCard_upperUnitriangularGroup, Nat.card_zmod,
      index_lowerTriangularGroup_finTwo_zmodThree]; norm_num

end Witnesses
end Papers.arxiv_2209_03389
