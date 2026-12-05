module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Cros, Pierre-Olivier Amblard,
   Christophe Prieur, Jean-François Da Rocha, "Conic Frameworks Infinitesimal Rigidity",
   arXiv:2207.03310 (arXiv:2207.03310v1), https://arxiv.org/abs/2207.03310. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2207_03310.ConicGraph
public import PaperLib.FieldTheory.IntermediateField.QuadraticTower
public import PaperLib.FieldTheory.Transcendence.RationalFunctionField

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Basic.Complex.Basic

/-!
# Multi-Quadratic Distance Function Extensions and Generic Nullity

Field-theoretic machinery for $d$-dimensional ($d \ge 2$) conic rigidity over the rational function
field $\mathbb{K} = \mathbb{Q}(X_u^{(i)})_{u \in V,\,i \in \mathrm{Fin}\,d}$ and the adjoined
distance-function algebra $\mathbb{L}(E)$, together with the natural basis (Lemma 4.3),
generic nullity (Lemma 4.4), and evaluation subfields, formalizing Section 4.2 (L445--483) and
Appendix A.1 of Cros, Amblard, Prieur, and Da Rocha, *Conic Frameworks Infinitesimal Rigidity*
(`arXiv:2207.03310v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2207.03310».isField_adjoin_and_finrank_eq_two_pow`: Appendix Lemma A.1.
* `Papers.«arxiv-2207.03310».CoordRatField`, `Papers.«arxiv-2207.03310».distSqRat`,
  `Papers.«arxiv-2207.03310».not_isSquare_prod_distSqRat`,
  `Papers.«arxiv-2207.03310».isSquare_distSqRat_one`: symbolic squared distances and
  square-independence for $d \ge 2$ ($d = 1$ contrast).
* `Papers.«arxiv-2207.03310».conicFuncSpace`, `Papers.«arxiv-2207.03310».conicNaturalBasis`,
  `Papers.«arxiv-2207.03310».isField_conicFuncSpace`,
  `Papers.«arxiv-2207.03310».finrank_conicFuncSpace_eq_two_pow`,
  `Papers.«arxiv-2207.03310».eq_zero_of_apply_generic_eq_zero`,
  `Papers.«arxiv-2207.03310».conicEvalSubfield`,
  `Papers.«arxiv-2207.03310».inv_matrix_apply_mem_conicEvalSubfield`: Lemmas 4.3, 4.4, and
  subfield closure under matrix inversion.

## Source correspondence

* `article.tex` (`arXiv:2207.03310v1`):
  - `\label{eq: Definition of L}` & `\label{lem: Field extension}` (L445--461):
    `CoordRatField`, `distFunc`, `conicFuncSpace`, `conicNaturalBasis`, `isField_conicFuncSpace`,
    `finrank_conicFuncSpace_eq_two_pow`.
  - `\label{lem: Extension generic nullity}` (L468--483): `eq_zero_of_apply_generic_eq_zero`,
    `evalConicFuncSpace_injective`.
  - `\label{lem: Field extension multidimensional rigidity}` (L890--924):
    `isField_adjoin_and_finrank_eq_two_pow`, `not_isSquare_prod_distSqRat`,
    `isSquare_distSqRat_one`.
-/

public section

open IntermediateField
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2207_03310

/-! ### Appendix A.1: Abstract Multi-Quadratic Field Extension Criterion -/

section AppendixLemmaA1

private lemma toSubalgebra_bot_sup_finset_eq_adjoin {K Ω ι : Type*} [Field K] [Field Ω]
    [Algebra K Ω] {s : ι → Ω} {T : Finset ι}
    (hs : ∀ x ∈ T, (s x) ^ 2 ∈ (⊥ : IntermediateField K Ω)) :
    ((⊥ : IntermediateField K Ω) ⊔ T.sup (fun x ↦ K⟮s x⟯)).toSubalgebra =
      Algebra.adjoin K (s '' (T : Set ι)) := by
  classical
  refine le_antisymm ?_ (Algebra.adjoin_le fun _ ⟨x, hxT, hEq⟩ ↦ hEq ▸
    (le_sup_right : T.sup (fun y ↦ K⟮s y⟯) ≤ _)
      (Finset.le_sup (f := fun y ↦ K⟮s y⟯) hxT (IntermediateField.mem_adjoin_simple_self K (s x))))
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, sup_bot_eq]; rintro z hz
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hz; exact Subalgebra.algebraMap_mem _ c
  | @insert x₀ T₀ _ ih =>
    have hs₀ := hs x₀ (Finset.mem_insert_self x₀ T₀)
    have hsT₀ : ∀ x ∈ T₀, (s x) ^ 2 ∈ (⊥ : IntermediateField K Ω) :=
      fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)
    have hsup : ((⊥ : IntermediateField K Ω) ⊔ (insert x₀ T₀).sup (fun x ↦ K⟮s x⟯)) =
        ((⊥ : IntermediateField K Ω) ⊔ T₀.sup (fun x ↦ K⟮s x⟯)) ⊔ K⟮s x₀⟯ := by
      rw [Finset.sup_insert, sup_comm K⟮s x₀⟯, ← sup_assoc]
    intro z hz
    change z ∈ ((⊥ : IntermediateField K Ω) ⊔ (insert x₀ T₀).sup (fun x ↦ K⟮s x⟯)) at hz
    rw [hsup, TauCeti.IntermediateField.mem_sup_adjoin_sq
      ((le_sup_left : (⊥ : IntermediateField K Ω) ≤ _) hs₀)] at hz
    obtain ⟨u, v, hu, hv, rfl⟩ := hz
    have hsub : Algebra.adjoin K (s '' (T₀ : Set ι)) ≤
        Algebra.adjoin K (s '' ((insert x₀ T₀ : Finset ι) : Set ι)) :=
      Algebra.adjoin_mono (Set.image_mono (Finset.subset_insert x₀ T₀))
    exact Subalgebra.add_mem _ (hsub (ih hsT₀ hu)) (Subalgebra.mul_mem _ (hsub (ih hsT₀ hv))
      (Algebra.subset_adjoin ⟨x₀, Finset.mem_insert_self x₀ T₀, rfl⟩))

/-- Appendix Lemma A.1 (`\label{lem: Field extension multidimensional rigidity}`, L890–917): let
$K$ be a characteristic-zero field and $R \colon \mathrm{Fin}\,m \to \Omega$ a family in an
extension field $\Omega / K$ satisfying **H.1** ($R_i^2 \in K$), **H.2** ($R_i^2 \notin K^{(2)}$),
and **H.3** ($\prod_{i \in I} R_i \notin K$ for nonempty $I$). Then $K[R_1, \dots, R_m]$ is a field
of degree $2^m$ over $K$. -/
theorem isField_adjoin_and_finrank_eq_two_pow {K Ω : Type*} [Field K] [CharZero K] [Field Ω]
    [Algebra K Ω] {m : ℕ} (R : Fin m → Ω)
    (h1 : ∀ i : Fin m, ∃ a : K, (R i) ^ 2 = algebraMap K Ω a)
    (h2 : ∀ i : Fin m, ¬ ∃ p : K, (R i) ^ 2 = algebraMap K Ω (p ^ 2))
    (h3 : ∀ I : Finset (Fin m), I.Nonempty → ¬ ∃ p : K, (∏ i ∈ I, R i) = algebraMap K Ω p) :
    IsField (Algebra.adjoin K (Set.range R)) ∧
      Module.finrank K (Algebra.adjoin K (Set.range R)) = 2 ^ m := by
  have htwo : (2 : Ω) ≠ 0 := by
    rw [← map_ofNat (algebraMap K Ω) 2]; exact (map_ne_zero (algebraMap K Ω)).mpr two_ne_zero
  have hs : ∀ i ∈ (Finset.univ : Finset (Fin m)), (R i) ^ 2 ∈ (⊥ : IntermediateField K Ω) := by
    intro i _; obtain ⟨a, ha⟩ := h1 i; exact IntermediateField.mem_bot.mpr ⟨a, ha.symm⟩
  have hnot_sq : ∀ S ⊆ (Finset.univ : Finset (Fin m)), S.Nonempty →
      ¬ ∃ w ∈ (⊥ : IntermediateField K Ω), (∏ i ∈ S, (R i) ^ 2) = w * w := by
    intro S _ hSne ⟨w, hw, hprod⟩; obtain ⟨p, rfl⟩ := IntermediateField.mem_bot.mp hw
    by_cases hcard : S.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
      rw [Finset.prod_singleton, ← sq, ← map_pow] at hprod; exact h2 i ⟨p, hprod⟩
    · have hsq : (∏ i ∈ S, R i) ^ 2 = (algebraMap K Ω p) ^ 2 := by
        rw [← Finset.prod_pow, hprod, sq]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | heq
      · exact h3 S hSne ⟨p, heq⟩
      · exact h3 S hSne ⟨-p, by rw [map_neg, ← heq]⟩
  set F : IntermediateField K Ω := (⊥ : IntermediateField K Ω) ⊔ Finset.univ.sup (fun i ↦ K⟮R i⟯)
  have hadj : F.toSubalgebra = Algebra.adjoin K (Set.range R) := by
    simpa [F, Set.image_univ] using toSubalgebra_bot_sup_finset_eq_adjoin hs
  have hfin := IntermediateField.finrank_sup_finset_eq_mul_two_pow_of_forall_nonempty_not_sq
    htwo (⊥ : IntermediateField K Ω) hs hnot_sq
  rw [IntermediateField.finrank_bot, one_mul, Finset.card_univ, Fintype.card_fin] at hfin
  let eF : F ≃ₐ[K] Algebra.adjoin K (Set.range R) :=
    ({ toFun := fun z ↦ ⟨z.1, z.2⟩, invFun := fun z ↦ ⟨z.1, z.2⟩, left_inv := fun _ ↦ rfl,
       right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl,
       commutes' := fun _ ↦ rfl } : F ≃ₐ[K] F.toSubalgebra).trans (Subalgebra.equivOfEq _ _ hadj)
  refine ⟨{ exists_pair_ne := ⟨0, 1, zero_ne_one⟩, mul_comm := mul_comm,
            mul_inv_cancel := fun {x} hx0 ↦ ?_ }, eF.toLinearEquiv.finrank_eq.symm.trans hfin⟩
  have hx' : eF.symm x ≠ 0 := fun h ↦ hx0 (eF.symm.injective (h.trans (map_zero eF.symm).symm))
  refine ⟨eF (eF.symm x)⁻¹, ?_⟩
  have hmul : eF (eF.symm x * (eF.symm x)⁻¹) = 1 := by rw [mul_inv_cancel₀ hx', map_one]
  simpa only [map_mul, eF.apply_symm_apply] using hmul

end AppendixLemmaA1

/-! ### Rational Coordinate Field $\mathbb{K}$ and Square-Independence of Squared Distances -/

section SquareIndependence

/-- Canonical rational function field $\mathbb{K} = \mathbb{Q}(X_u^{(i)})_{(u, i) \in V \times
\mathrm{Fin}\,d}$ of spatial coordinates (Section 4.2, L448). -/
abbrev CoordRatField (V : Type*) (d : ℕ) : Type _ :=
  FractionRing (MvPolynomial (V × Fin d) ℚ)

/-- Canonical spatial coordinate $X_u^{(i)} \in \mathbb{K}$. -/
noncomputable def coordRat (V : Type*) (d : ℕ) (u : V) (i : Fin d) : CoordRatField V d :=
  algebraMap (MvPolynomial (V × Fin d) ℚ) (CoordRatField V d) (MvPolynomial.X (u, i))

/-- Definitional equation for `coordRat`. -/
theorem coordRat_def (V : Type*) (d : ℕ) (u : V) (i : Fin d) :
    coordRat V d u i =
      algebraMap (MvPolynomial (V × Fin d) ℚ) (CoordRatField V d) (MvPolynomial.X (u, i)) := by rfl

/-- Symbolic squared-distance polynomial $\sum_{i=1}^d (X_u^{(i)} - X_w^{(i)})^2 \in
\mathbb{Q}[X_v^{(i)}]$ attached to $e \in \mathrm{Sym2}\,V$. -/
noncomputable def distSqMvPoly {V : Type*} (d : ℕ) (e : Sym2 V) : MvPolynomial (V × Fin d) ℚ :=
  Sym2.lift ⟨fun u w ↦ ∑ i : Fin d, (MvPolynomial.X (u, i) - MvPolynomial.X (w, i)) ^ 2,
    fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring⟩ e

@[simp]
theorem distSqMvPoly_mk {V : Type*} (d : ℕ) (u w : V) :
    distSqMvPoly d s(u, w) = ∑ i : Fin d, (MvPolynomial.X (u, i) - MvPolynomial.X (w, i)) ^ 2 := by
  rfl

/-- Symbolic squared distance $D_{u,w}^2 \in \mathbb{K}$ attached to $e \in \mathrm{Sym2}\,V$. -/
noncomputable def distSqRat {V : Type*} (d : ℕ) (e : Sym2 V) : CoordRatField V d :=
  algebraMap (MvPolynomial (V × Fin d) ℚ) (CoordRatField V d) (distSqMvPoly d e)

/-- Definitional equation for `distSqRat`. -/
theorem distSqRat_def {V : Type*} (d : ℕ) (e : Sym2 V) :
    distSqRat d e =
      algebraMap (MvPolynomial (V × Fin d) ℚ) (CoordRatField V d) (distSqMvPoly d e) := by rfl

@[simp]
theorem distSqRat_mk {V : Type*} (d : ℕ) (u w : V) :
    distSqRat d s(u, w) = ∑ i : Fin d, (coordRat V d u i - coordRat V d w i) ^ 2 := by
  simp [distSqRat_def, coordRat_def]

/-- Unidimensional contrast (Appendix A.1 remark, L923): when $d = 1$, every squared distance
$D_{u,w}^2 = (X_u^{(0)} - X_w^{(0)})^2$ is a square in $\mathbb{K}$. -/
theorem isSquare_distSqRat_one {V : Type*} (u w : V) : IsSquare (distSqRat 1 s(u, w)) :=
  ⟨coordRat V 1 u 0 - coordRat V 1 w 0, by simp [sq]⟩

private lemma generic_coord_ne {V : Type*} {d : ℕ} {y : V → EuclideanSpace ℝ (Fin d)}
    (hy : EuclideanGeometry.IsGenericConfig y) (z₁ z₂ : V × Fin d) (hne : z₁ ≠ z₂) :
    y z₁.1 z₁.2 ≠ y z₂.1 z₂.2 := by
  classical
  intro heq
  have hzero : MvPolynomial.aeval (fun z : V × Fin d ↦ y z.1 z.2)
      (MvPolynomial.X (R := ℚ) z₁ - MvPolynomial.X z₂) = 0 := by simp [heq]
  have hpol := algebraicIndependent_iff.mp hy _ hzero
  have hev := congrArg (MvPolynomial.aeval (fun z : V × Fin d ↦ if z = z₁ then (1 : ℚ) else 0)) hpol
  simp [hne.symm] at hev

private lemma rootMultiplicity_prod_finset {R ι : Type*} [CommRing R] [IsDomain R]
    (T : Finset ι) (f : ι → Polynomial R) (hf : ∀ t ∈ T, f t ≠ 0) (ζ : R) :
    Polynomial.rootMultiplicity ζ (∏ t ∈ T, f t) =
      ∑ t ∈ T, Polynomial.rootMultiplicity ζ (f t) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert t₀ T₀ ht₀ ih =>
    have hf₀ := hf t₀ (Finset.mem_insert_self t₀ T₀)
    have hfT₀ : ∀ t ∈ T₀, f t ≠ 0 := fun t ht ↦ hf t (Finset.mem_insert_of_mem ht)
    rw [Finset.prod_insert ht₀, Finset.sum_insert ht₀,
      Polynomial.rootMultiplicity_mul (mul_ne_zero hf₀ (Finset.prod_ne_zero_iff.mpr hfT₀)),
      ih hfT₀]

/-- Square-independence of symbolic squared distances in dimension $d \ge 2$ (Appendix A.1,
L919–922): for every nonempty finite set $S$ of non-loop edges on $V$, $\prod_{e \in S} D_e^2$ is
not a square in $\mathbb{K} = \mathrm{CoordRatField}\,V\,d$. -/
theorem not_isSquare_prod_distSqRat {V : Type*} [Finite V] {d : ℕ} (hd : 2 ≤ d)
    {S : Finset (Sym2 V)} (hS_loop : ∀ e ∈ S, ¬ e.IsDiag) (hS_ne : S.Nonempty) :
    ¬ ∃ w : CoordRatField V d, (∏ e ∈ S, distSqRat d e) = w * w := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rintro ⟨w, hw⟩
  obtain ⟨P, Q, hQ_mem, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (V × Fin d) ℚ) w
  have hQ_ne : Q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hQ_mem
  let ι := algebraMap (MvPolynomial (V × Fin d) ℚ) (CoordRatField V d)
  have hι_inj := IsFractionRing.injective (MvPolynomial (V × Fin d) ℚ) (CoordRatField V d)
  have hιQ_ne : ι Q ≠ 0 := (map_ne_zero_iff ι hι_inj).mpr hQ_ne
  have hpoly : (∏ e ∈ S, distSqMvPoly d e) * Q ^ 2 = P ^ 2 := by
    apply hι_inj; simp only [map_mul, map_pow, map_prod]
    change (∏ e ∈ S, distSqRat d e) * ι Q ^ 2 = ι P ^ 2; rw [hw, div_mul_div_comm]
    change (ι P * ι P) / (ι Q * ι Q) * ι Q ^ 2 = ι P ^ 2
    rw [← sq (ι P), ← sq (ι Q), div_mul_cancel₀ _ (pow_ne_zero 2 hιQ_ne)]
  obtain ⟨y, hy⟩ := EuclideanGeometry.exists_isGenericConfig V d
  obtain ⟨e₀, he₀⟩ := hS_ne
  induction e₀ using Sym2.inductionOn with
  | _ u₀ w₀ =>
  have hu₀w₀ : u₀ ≠ w₀ := Sym2.mk_isDiag_iff.not.mp (hS_loop _ he₀)
  let i₀ : Fin d := ⟨0, by omega⟩; let i₁ : Fin d := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  let Φ : MvPolynomial (V × Fin d) ℚ →+* Polynomial ℂ :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℚ ℂ))
      (fun z ↦ if z = (u₀, i₀) then Polynomial.X else Polynomial.C ((y z.1 z.2 : ℝ) : ℂ))
  have hΦ_ne_zero : ∀ {R : MvPolynomial (V × Fin d) ℚ}, R ≠ 0 → Φ R ≠ 0 := by
    intro R hR hΦR
    have hev_hom : (Polynomial.evalRingHom ((y u₀ i₀ : ℝ) : ℂ)).comp Φ =
        Complex.ofRealHom.comp (MvPolynomial.aeval (fun z : V × Fin d ↦ y z.1 z.2)).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun q ↦ by simp [Φ]) fun z ↦ ?_
      by_cases hz : z = (u₀, i₀) <;> simp [Φ, hz]
    have hev := DFunLike.congr_fun hev_hom R; rw [RingHom.comp_apply, hΦR, map_zero] at hev
    exact hR (algebraicIndependent_iff.mp hy R (Complex.ofReal_eq_zero.mp hev.symm))
  let b_sq : ℝ := ∑ i ∈ Finset.univ.erase i₀, (y u₀ i - y w₀ i) ^ 2
  have hb_sq_pos : 0 < b_sq := by
    have hi₁_mem : i₁ ∈ (Finset.univ : Finset (Fin d)).erase i₀ :=
      Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ i₁⟩
    have hne₁ : y u₀ i₁ - y w₀ i₁ ≠ 0 :=
      sub_ne_zero.mpr (generic_coord_ne hy (u₀, i₁) (w₀, i₁) (fun h ↦ hu₀w₀ (congrArg Prod.fst h)))
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hne₁)
      (Finset.single_le_sum (f := fun i : Fin d ↦ (y u₀ i - y w₀ i) ^ 2)
        (fun _ _ ↦ sq_nonneg _) hi₁_mem)
  let b : ℝ := √b_sq
  have hb_pos : 0 < b := Real.sqrt_pos.mpr hb_sq_pos
  have hb_sq : b ^ 2 = b_sq := Real.sq_sqrt hb_sq_pos.le
  let ζ : ℂ := ((y w₀ i₀ : ℝ) : ℂ) + (b : ℂ) * Complex.I
  let ζ' : ℂ := ((y w₀ i₀ : ℝ) : ℂ) - (b : ℂ) * Complex.I
  have hζ_ne : ζ ≠ ζ' := fun h ↦ by
    have him := congrArg Complex.im h
    simp only [ζ, ζ', Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im] at him
    linarith
  have hΦ_e₀ : Φ (distSqMvPoly d s(u₀, w₀)) =
      (Polynomial.X - Polynomial.C ζ) * (Polynomial.X - Polynomial.C ζ') := by
    rw [distSqMvPoly_mk, map_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hwne : (w₀, i₀) ≠ (u₀, i₀) := fun h ↦ hu₀w₀ (congrArg Prod.fst h).symm
    have hhead : Φ ((MvPolynomial.X (u₀, i₀) - MvPolynomial.X (w₀, i₀)) ^ 2) =
        (Polynomial.X - Polynomial.C ((y w₀ i₀ : ℝ) : ℂ)) ^ 2 := by simp [Φ, hwne]
    have htail : (∑ i ∈ Finset.univ.erase i₀,
        Φ ((MvPolynomial.X (u₀, i) - MvPolynomial.X (w₀, i)) ^ 2)) =
        Polynomial.C ((b_sq : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, map_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne0 : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      have h1 : (u₀, i) ≠ (u₀, i₀) := fun h ↦ hne0 (congrArg Prod.snd h)
      have h2 : (w₀, i) ≠ (u₀, i₀) := fun h ↦ hne0 (congrArg Prod.snd h)
      simp only [Φ, map_pow, map_sub, MvPolynomial.eval₂Hom_X', h1, h2, ↓reduceIte,
        Complex.ofReal_pow, Complex.ofReal_sub]
    have hI : (Polynomial.C ((b : ℂ) * Complex.I)) ^ 2 = -Polynomial.C ((b ^ 2 : ℝ) : ℂ) := by
      rw [← map_pow, mul_pow, Complex.I_sq, mul_neg_one, map_neg, Complex.ofReal_pow]
    have hprod : (Polynomial.X - Polynomial.C ζ) * (Polynomial.X - Polynomial.C ζ') =
        (Polynomial.X - Polynomial.C ((y w₀ i₀ : ℝ) : ℂ)) ^ 2 -
          (Polynomial.C ((b : ℂ) * Complex.I)) ^ 2 := by
      simp only [ζ, ζ', map_add, map_sub]; ring
    rw [hhead, htail, ← hb_sq, hprod, hI, sub_neg_eq_add]
  have hmult_e₀ : Polynomial.rootMultiplicity ζ (Φ (distSqMvPoly d s(u₀, w₀))) = 1 := by
    rw [hΦ_e₀, Polynomial.rootMultiplicity_mul
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero ζ) (Polynomial.X_sub_C_ne_zero ζ')),
      Polynomial.rootMultiplicity_X_sub_C_self, Polynomial.rootMultiplicity_X_sub_C]
    simp [hζ_ne]
  have heval_other : ∀ e ∈ S.erase s(u₀, w₀), ¬ Polynomial.IsRoot (Φ (distSqMvPoly d e)) ζ := by
    intro e he; have heS := Finset.mem_of_mem_erase he; have he_ne := (Finset.mem_erase.mp he).1
    induction e using Sym2.inductionOn with
    | _ u w =>
    intro hroot
    have huw : u ≠ w := Sym2.mk_isDiag_iff.not.mp (hS_loop _ heS)
    change (Polynomial.evalRingHom ζ) (Φ (distSqMvPoly d s(u, w))) = 0 at hroot
    rw [distSqMvPoly_mk, map_sum, map_sum] at hroot
    have hterm : ∀ i : Fin d,
        (Polynomial.evalRingHom ζ) (Φ ((MvPolynomial.X (u, i) - MvPolynomial.X (w, i)) ^ 2)) =
          ((if (u, i) = (u₀, i₀) then ζ else ((y u i : ℝ) : ℂ)) -
            (if (w, i) = (u₀, i₀) then ζ else ((y w i : ℝ) : ℂ))) ^ 2 := fun i ↦ by
      simp only [Φ, map_pow, map_sub, MvPolynomial.eval₂Hom_X']
      split_ifs <;> simp
    simp_rw [hterm] at hroot
    have hcase_u₀ : ∀ v : V, u₀ ≠ v → v ≠ w₀ →
        (∑ i : Fin d, ((if (u₀, i) = (u₀, i₀) then ζ else ((y u₀ i : ℝ) : ℂ)) -
          (if (v, i) = (u₀, i₀) then ζ else ((y v i : ℝ) : ℂ))) ^ 2) ≠ 0 := by
      intro v hu₀v hvw₀ hsum0
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at hsum0
      have hv_ne : (v, i₀) ≠ (u₀, i₀) := fun h ↦ hu₀v (congrArg Prod.fst h).symm
      have him := congrArg Complex.im hsum0
      have htail_im : (∑ i ∈ Finset.univ.erase i₀,
          ((if (u₀, i) = (u₀, i₀) then ζ else ((y u₀ i : ℝ) : ℂ)) -
            (if (v, i) = (u₀, i₀) then ζ else ((y v i : ℝ) : ℂ))) ^ 2).im = 0 := by
        rw [Complex.im_sum]; refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi0 : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        have h1 : (u₀, i) ≠ (u₀, i₀) := fun h ↦ hi0 (congrArg Prod.snd h)
        have h2 : (v, i) ≠ (u₀, i₀) := fun h ↦ hi0 (congrArg Prod.snd h)
        simp only [h1, h2, ↓reduceIte, ← Complex.ofReal_sub, ← Complex.ofReal_pow,
          Complex.ofReal_im]
      rw [Complex.add_im, htail_im, add_zero, Complex.zero_im] at him
      simp only [↓reduceIte, hv_ne, ζ, sq, Complex.mul_im, Complex.mul_re, Complex.sub_re,
        Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im] at him
      have hcoord_ne : y w₀ i₀ - y v i₀ ≠ 0 := sub_ne_zero.mpr <|
        generic_coord_ne hy (w₀, i₀) (v, i₀) fun h ↦ hvw₀ (congrArg Prod.fst h).symm
      exact mul_ne_zero (mul_ne_zero two_ne_zero hcoord_ne) hb_pos.ne' (by linarith)
    by_cases hu : u = u₀
    · rw [hu] at huw he_ne hroot; exact hcase_u₀ w huw (fun h ↦ he_ne (by rw [h])) hroot
    · by_cases hw : w = u₀
      · rw [hw] at he_ne hroot
        have hroot' : (∑ i : Fin d, ((if (u₀, i) = (u₀, i₀) then ζ else ((y u₀ i : ℝ) : ℂ)) -
            (if (u, i) = (u₀, i₀) then ζ else ((y u i : ℝ) : ℂ))) ^ 2) = 0 := by
          rw [← hroot]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        exact hcase_u₀ u (Ne.symm hu) (fun h ↦ he_ne (by rw [h, Sym2.eq_swap])) hroot'
      · have hreal : (∑ i : Fin d, ((if (u, i) = (u₀, i₀) then ζ else ((y u i : ℝ) : ℂ)) -
            (if (w, i) = (u₀, i₀) then ζ else ((y w i : ℝ) : ℂ))) ^ 2) =
            ((∑ i : Fin d, (y u i - y w i) ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h1 : (u, i) ≠ (u₀, i₀) := fun h ↦ hu (congrArg Prod.fst h)
          have h2 : (w, i) ≠ (u₀, i₀) := fun h ↦ hw (congrArg Prod.fst h)
          simp [h1, h2]
        rw [hreal, Complex.ofReal_eq_zero] at hroot
        have hpos : 0 < ∑ i : Fin d, (y u i - y w i) ^ 2 :=
          lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr
            (generic_coord_ne hy (u, i₀) (w, i₀) (fun h ↦ huw (congrArg Prod.fst h)))))
            (Finset.single_le_sum (f := fun i : Fin d ↦ (y u i - y w i) ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
        linarith
  have hΦ_dist_ne : ∀ e ∈ S, Φ (distSqMvPoly d e) ≠ 0 := fun e he h0 ↦ by
    by_cases heq : e = s(u₀, w₀)
    · rw [heq, hΦ_e₀] at h0
      exact mul_ne_zero (Polynomial.X_sub_C_ne_zero ζ) (Polynomial.X_sub_C_ne_zero ζ') h0
    · exact heval_other e (Finset.mem_erase.mpr ⟨heq, he⟩) (by simp [h0])
  have hΦQ_ne := hΦ_ne_zero hQ_ne
  have hΦ_eq := congrArg Φ hpoly; simp only [map_mul, map_pow, map_prod] at hΦ_eq
  have hlhs_ne : (∏ e ∈ S, Φ (distSqMvPoly d e)) * (Φ Q) ^ 2 ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr hΦ_dist_ne) (pow_ne_zero 2 hΦQ_ne)
  have hΦP_ne : Φ P ≠ 0 := fun h0 ↦ (hΦ_eq ▸ hlhs_ne) (by rw [h0, zero_pow two_ne_zero])
  have hmult_eq := congrArg (Polynomial.rootMultiplicity ζ) hΦ_eq
  rw [Polynomial.rootMultiplicity_mul hlhs_ne, rootMultiplicity_prod_finset S _ hΦ_dist_ne ζ,
    ← Finset.add_sum_erase S _ he₀, hmult_e₀,
    Finset.sum_eq_zero (fun e he ↦ Polynomial.rootMultiplicity_eq_zero (heval_other e he)),
    add_zero, sq (Φ Q), Polynomial.rootMultiplicity_mul (mul_ne_zero hΦQ_ne hΦQ_ne),
    sq (Φ P), Polynomial.rootMultiplicity_mul (mul_ne_zero hΦP_ne hΦP_ne)] at hmult_eq
  omega

end SquareIndependence

/-! ### Space $\mathbb{L}(E)$ of Conic Distance Functions, Lemma 4.3, and Lemma 4.4 -/

section ConicFuncSpace

/-- Subtype of generic spatial configurations $x \colon V \to \mathbb{R}^d$ (`IsGenericConfig x`).
-/
abbrev GenSpatialConfig (V : Type*) (d : ℕ) : Type _ :=
  {x : V → EuclideanSpace ℝ (Fin d) // EuclideanGeometry.IsGenericConfig x}

/-- Evaluation ring homomorphism $\mathbb{K} \to \mathbb{R}$ at a generic spatial configuration. -/
noncomputable def evalCoordRatAt {V : Type*} {d : ℕ} (x : GenSpatialConfig V d) :
    CoordRatField V d →+* ℝ :=
  IsFractionRing.lift (algebraicIndependent_iff_injective_aeval.mp x.2)

/-- Definitional equation for `evalCoordRatAt`. -/
theorem evalCoordRatAt_def {V : Type*} {d : ℕ} (x : GenSpatialConfig V d) :
    evalCoordRatAt x = IsFractionRing.lift (algebraicIndependent_iff_injective_aeval.mp x.2) := by
  rfl

@[simp]
theorem evalCoordRatAt_algebraMap {V : Type*} {d : ℕ} (x : GenSpatialConfig V d)
    (P : MvPolynomial (V × Fin d) ℚ) :
    evalCoordRatAt x (algebraMap (MvPolynomial (V × Fin d) ℚ) (CoordRatField V d) P) =
      MvPolynomial.aeval (fun z : V × Fin d ↦ x.1 z.1 z.2) P :=
  IsFractionRing.lift_algebraMap (K := CoordRatField V d)
    (algebraicIndependent_iff_injective_aeval.mp x.2) P

@[simp]
theorem evalCoordRatAt_coordRat {V : Type*} {d : ℕ} (x : GenSpatialConfig V d) (u : V)
    (i : Fin d) : evalCoordRatAt x (coordRat V d u i) = x.1 u i := by
  rw [coordRat_def, evalCoordRatAt_algebraMap, MvPolynomial.aeval_X]

/-- Injectivity of `evalCoordRatAt x` at any generic spatial configuration $x$. -/
theorem evalCoordRatAt_injective {V : Type*} {d : ℕ} (x : GenSpatialConfig V d) :
    Function.Injective (evalCoordRatAt x) := (evalCoordRatAt x).injective

/-- Simultaneous evaluation homomorphism $\mathbb{K} \to (\mathrm{GenSpatialConfig}\,V\,d \to
\mathbb{R})$. -/
noncomputable def evalCoordRat (V : Type*) (d : ℕ) :
    CoordRatField V d →+* (GenSpatialConfig V d → ℝ) :=
  { toFun := fun P x ↦ evalCoordRatAt x P, map_one' := funext fun x ↦ map_one (evalCoordRatAt x),
    map_mul' := fun P Q ↦ funext fun x ↦ map_mul (evalCoordRatAt x) P Q,
    map_zero' := funext fun x ↦ map_zero (evalCoordRatAt x),
    map_add' := fun P Q ↦ funext fun x ↦ map_add (evalCoordRatAt x) P Q }

@[simp]
theorem evalCoordRat_apply {V : Type*} {d : ℕ} (P : CoordRatField V d) (x : GenSpatialConfig V d) :
    evalCoordRat V d P x = evalCoordRatAt x P := by rfl

/-- When $V$ is countable, `evalCoordRat V d` is injective. -/
theorem evalCoordRat_injective (V : Type*) [Countable V] (d : ℕ) :
    Function.Injective (evalCoordRat V d) := by
  obtain ⟨y, hy⟩ := EuclideanGeometry.exists_isGenericConfig V d
  exact fun _ _ hPQ ↦ evalCoordRatAt_injective ⟨y, hy⟩ (congrFun hPQ ⟨y, hy⟩)

/-- Canonical `CoordRatField V d`-algebra structure on `GenSpatialConfig V d → ℝ`. -/
noncomputable instance instAlgebraCoordRatFieldGenSpatialFun {V : Type*} {d : ℕ} :
    Algebra (CoordRatField V d) (GenSpatialConfig V d → ℝ) :=
  RingHom.toAlgebra (evalCoordRat V d)

@[simp]
theorem algebraMap_coordRatField_apply {V : Type*} {d : ℕ} (P : CoordRatField V d)
    (x : GenSpatialConfig V d) :
    algebraMap (CoordRatField V d) (GenSpatialConfig V d → ℝ) P x = evalCoordRatAt x P := by rfl

/-- Euclidean distance function $D_{u,w}(x) = \|x_u - x_w\|$ on generic spatial configurations
(Eq. (4.50), L449–456). -/
noncomputable def distFunc {V : Type*} (d : ℕ) (e : Sym2 V) : GenSpatialConfig V d → ℝ :=
  fun x ↦ Sym2.lift ⟨fun u w ↦ ‖x.1 u - x.1 w‖, fun u w ↦ norm_sub_rev (x.1 u) (x.1 w)⟩ e

/-- Evaluation of `distFunc d e` at a generic spatial configuration. -/
theorem distFunc_apply {V : Type*} (d : ℕ) (e : Sym2 V) (x : GenSpatialConfig V d) :
    distFunc d e x = Sym2.lift ⟨fun u w ↦ ‖x.1 u - x.1 w‖, fun u w ↦ norm_sub_rev (x.1 u) (x.1 w)⟩
      e := by rfl

@[simp]
theorem distFunc_mk {V : Type*} (d : ℕ) (u w : V) (x : GenSpatialConfig V d) :
    distFunc d s(u, w) x = ‖x.1 u - x.1 w‖ := by rfl

/-- The square of `distFunc d e` equals the rational coordinate image of `distSqRat d e`. -/
theorem distFunc_sq {V : Type*} (d : ℕ) (e : Sym2 V) :
    (distFunc d e) ^ 2 =
      algebraMap (CoordRatField V d) (GenSpatialConfig V d → ℝ) (distSqRat d e) := by
  ext x; induction e using Sym2.inductionOn with | _ u w =>
  rw [Pi.pow_apply, distFunc_mk, ← real_inner_self_eq_norm_sq, algebraMap_coordRatField_apply,
    distSqRat_def, evalCoordRatAt_algebraMap, distSqMvPoly_mk]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, map_sum, sq,
    map_mul, map_sub, MvPolynomial.aeval_X]

/-- The $\mathbb{K}$-algebra $\mathbb{L}(E)$ generated by $\{D_e \mid e \in E\}$ on generic
configurations (`\label{eq: Definition of L}`, L445–447). -/
noncomputable def conicFuncSpace {V : Type*} (d : ℕ) (E : Finset (Sym2 V)) :
    Subalgebra (CoordRatField V d) (GenSpatialConfig V d → ℝ) :=
  Algebra.adjoin (CoordRatField V d) (distFunc d '' (E : Set (Sym2 V)))

/-- Definitional equation for `conicFuncSpace`. -/
theorem conicFuncSpace_def {V : Type*} (d : ℕ) (E : Finset (Sym2 V)) :
    conicFuncSpace d E =
      Algebra.adjoin (CoordRatField V d) (distFunc d '' (E : Set (Sym2 V))) := by rfl

/-- Every generator $D_e$ ($e \in E$) belongs to `conicFuncSpace d E`. -/
theorem distFunc_mem_conicFuncSpace {V : Type*} {d : ℕ} {E : Finset (Sym2 V)} {e : Sym2 V}
    (he : e ∈ E) : distFunc d e ∈ conicFuncSpace d E := Algebra.subset_adjoin ⟨e, he, rfl⟩

/-- Bundled distance generator $D_e \in \mathbb{L}(E)$ for $e \in E$. -/
noncomputable def distFuncElem {V : Type*} (d : ℕ) {E : Finset (Sym2 V)} {e : Sym2 V}
    (he : e ∈ E) : conicFuncSpace d E := ⟨distFunc d e, distFunc_mem_conicFuncSpace he⟩

@[simp]
theorem coe_distFuncElem {V : Type*} (d : ℕ) {E : Finset (Sym2 V)} {e : Sym2 V}
    (he : e ∈ E) : (distFuncElem d he : GenSpatialConfig V d → ℝ) = distFunc d e := by rfl

@[simp]
theorem distFuncElem_apply {V : Type*} (d : ℕ) {E : Finset (Sym2 V)} {e : Sym2 V} (he : e ∈ E)
    (x : GenSpatialConfig V d) : (distFuncElem d he).1 x = distFunc d e x := by rfl

/-- Bundled spatial coordinate $X_u^{(i)} \in \mathbb{L}(E)$. -/
noncomputable def coordFunc {V : Type*} (d : ℕ) (E : Finset (Sym2 V)) (u : V) (i : Fin d) :
    conicFuncSpace d E :=
  algebraMap (CoordRatField V d) (conicFuncSpace d E) (coordRat V d u i)

/-- Definitional equation for `coordFunc`. -/
theorem coordFunc_def {V : Type*} (d : ℕ) (E : Finset (Sym2 V)) (u : V) (i : Fin d) :
    coordFunc d E u i =
      algebraMap (CoordRatField V d) (conicFuncSpace d E) (coordRat V d u i) := by rfl

@[simp]
theorem coordFunc_apply {V : Type*} (d : ℕ) (E : Finset (Sym2 V)) (u : V) (i : Fin d)
    (x : GenSpatialConfig V d) : (coordFunc d E u i).1 x = x.1 u i :=
  evalCoordRatAt_coordRat x u i

/-- Monotonicity of $\mathbb{L}(E)$ with respect to edge-set inclusion $E_1 \subseteq E_2$. -/
theorem conicFuncSpace_mono {V : Type*} {d : ℕ} {E₁ E₂ : Finset (Sym2 V)} (h : E₁ ⊆ E₂) :
    conicFuncSpace d E₁ ≤ conicFuncSpace d E₂ := Algebra.adjoin_mono (Set.image_mono h)

/-- Canonical $\mathbb{K}$-algebra embedding $\mathbb{L}(E_1) \hookrightarrow \mathbb{L}(E_2)$
for $E_1 \subseteq E_2$. -/
noncomputable def conicFuncSpaceInclusion {V : Type*} {d : ℕ} {E₁ E₂ : Finset (Sym2 V)}
    (h : E₁ ⊆ E₂) : conicFuncSpace d E₁ →ₐ[CoordRatField V d] conicFuncSpace d E₂ :=
  Subalgebra.inclusion (conicFuncSpace_mono h)

@[simp]
theorem coe_conicFuncSpaceInclusion_apply {V : Type*} {d : ℕ} {E₁ E₂ : Finset (Sym2 V)}
    (h : E₁ ⊆ E₂) (f : conicFuncSpace d E₁) :
    (conicFuncSpaceInclusion h f : GenSpatialConfig V d → ℝ) = f.1 := by rfl

/-- Pointwise evaluation ring homomorphism $\mathrm{ev}_x \colon \mathbb{L}(E) \to \mathbb{R}$. -/
def evalConicFuncSpace {V : Type*} {d : ℕ} {E : Finset (Sym2 V)} (x : GenSpatialConfig V d) :
    conicFuncSpace d E →+* ℝ :=
  { toFun := fun f ↦ f.1 x, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
    map_zero' := rfl, map_add' := fun _ _ ↦ rfl }

theorem evalConicFuncSpace_apply {V : Type*} {d : ℕ} {E : Finset (Sym2 V)}
    (x : GenSpatialConfig V d) (f : conicFuncSpace d E) : evalConicFuncSpace x f = f.1 x := by rfl

theorem evalConicFuncSpace_algebraMap {V : Type*} {d : ℕ} {E : Finset (Sym2 V)}
    (x : GenSpatialConfig V d) (P : CoordRatField V d) :
    evalConicFuncSpace (E := E) x (algebraMap (CoordRatField V d) (conicFuncSpace d E) P) =
      evalCoordRatAt x P := by rfl

theorem evalConicFuncSpace_coordFunc {V : Type*} {d : ℕ} {E : Finset (Sym2 V)}
    (x : GenSpatialConfig V d) (u : V) (i : Fin d) :
    evalConicFuncSpace x (coordFunc d E u i) = x.1 u i := evalCoordRatAt_coordRat x u i

theorem evalConicFuncSpace_distFuncElem {V : Type*} {d : ℕ} {E : Finset (Sym2 V)} {e : Sym2 V}
    (he : e ∈ E) (x : GenSpatialConfig V d) :
    evalConicFuncSpace x (distFuncElem d he) = distFunc d e x := by rfl

theorem evalConicFuncSpace_inclusion {V : Type*} {d : ℕ} {E₁ E₂ : Finset (Sym2 V)}
    (h : E₁ ⊆ E₂) (x : GenSpatialConfig V d) (f : conicFuncSpace d E₁) :
    evalConicFuncSpace x (conicFuncSpaceInclusion h f) = evalConicFuncSpace x f := by rfl

theorem evalConicFuncSpace_add {V : Type*} {d : ℕ} {E : Finset (Sym2 V)}
    (x : GenSpatialConfig V d) (f g : conicFuncSpace d E) :
    evalConicFuncSpace x (f + g) = evalConicFuncSpace x f + evalConicFuncSpace x g := by rfl

theorem evalConicFuncSpace_mul {V : Type*} {d : ℕ} {E : Finset (Sym2 V)}
    (x : GenSpatialConfig V d) (f g : conicFuncSpace d E) :
    evalConicFuncSpace x (f * g) = evalConicFuncSpace x f * evalConicFuncSpace x g := by rfl

theorem evalConicFuncSpace_smul {V : Type*} {d : ℕ} {E : Finset (Sym2 V)}
    (x : GenSpatialConfig V d) (c : CoordRatField V d) (f : conicFuncSpace d E) :
    evalConicFuncSpace x (c • f) = evalCoordRatAt x c * evalConicFuncSpace x f := by rfl

theorem evalConicFuncSpace_sum {V ι : Type*} {d : ℕ} {E : Finset (Sym2 V)}
    (x : GenSpatialConfig V d) (s : Finset ι) (f : ι → conicFuncSpace d E) :
    evalConicFuncSpace x (∑ i ∈ s, f i) = ∑ i ∈ s, evalConicFuncSpace x (f i) :=
  map_sum (evalConicFuncSpace x) f s

theorem coe_conicFuncSpace_add {V : Type*} {d : ℕ} {E : Finset (Sym2 V)}
    (f g : conicFuncSpace d E) : (↑(f + g) : GenSpatialConfig V d → ℝ) = f.1 + g.1 := by rfl

/-- Subset-product vector $\prod_{e \in F} D_e \in \mathbb{L}(E)$ for $F \in \mathcal{P}(E)$. -/
noncomputable def conicBasisVec {V : Type*} (d : ℕ) (E : Finset (Sym2 V)) (F : E.powerset) :
    conicFuncSpace d E :=
  ⟨∏ e ∈ F.1, distFunc d e,
    prod_mem fun _ he ↦ distFunc_mem_conicFuncSpace (Finset.mem_powerset.mp F.2 he)⟩

@[simp]
theorem conicBasisVec_coe {V : Type*} (d : ℕ) (E : Finset (Sym2 V)) (F : E.powerset) :
    (conicBasisVec d E F : GenSpatialConfig V d → ℝ) = ∏ e ∈ F.1, distFunc d e := by rfl

@[simp]
theorem conicBasisVec_empty {V : Type*} (d : ℕ) (E : Finset (Sym2 V)) :
    conicBasisVec d E ⟨∅, Finset.empty_mem_powerset E⟩ = 1 := by
  ext x; simp [conicBasisVec]

@[simp]
theorem conicBasisVec_singleton {V : Type*} (d : ℕ) {E : Finset (Sym2 V)} {e : Sym2 V}
    (he : e ∈ E) :
    conicBasisVec d E ⟨{e}, Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr he)⟩ =
      distFuncElem d he := by
  ext x; simp [conicBasisVec]

theorem distFuncElem_mul_conicBasisVec {V : Type*} [DecidableEq V] (d : ℕ) {E : Finset (Sym2 V)}
    {e : Sym2 V} (he : e ∈ E) {F : E.powerset} (hnot : e ∉ F.1) :
    distFuncElem d he * conicBasisVec d E F =
      conicBasisVec d E ⟨insert e F.1, Finset.mem_powerset.mpr
        (Finset.insert_subset he (Finset.mem_powerset.mp F.2))⟩ := by
  ext x; simp [conicBasisVec, Finset.prod_insert hnot]

private lemma disjoint_sdiff_sdiff {α : Type*} [DecidableEq α] (A B : Finset α) :
    Disjoint (A \ B) (B \ A) :=
  Finset.disjoint_left.mpr fun _ hx hy ↦ (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1

/-- Multiplicative closure of the natural basis vectors in `conicFuncSpace`. -/
theorem conicBasisVec_mul {V : Type*} [DecidableEq V] (d : ℕ) (E : Finset (Sym2 V))
    (F₁ F₂ : E.powerset) :
    conicBasisVec d E F₁ * conicBasisVec d E F₂ =
      (∏ e ∈ F₁.1 ∩ F₂.1, distSqRat d e) •
        conicBasisVec d E ⟨symmDiff F₁.1 F₂.1, Finset.mem_powerset.mpr <|
          (Finset.symmDiff_def F₁.1 F₂.1).symm ▸ Finset.union_subset
            (Finset.sdiff_subset.trans (Finset.mem_powerset.mp F₁.2))
            (Finset.sdiff_subset.trans (Finset.mem_powerset.mp F₂.2))⟩ := by
  ext x
  have h1 : ∏ e ∈ F₁.1, distFunc d e x =
      (∏ e ∈ F₁.1 \ F₂.1, distFunc d e x) * (∏ e ∈ F₁.1 ∩ F₂.1, distFunc d e x) := by
    conv_lhs => rw [← Finset.sdiff_union_inter F₁.1 F₂.1,
      Finset.prod_union (Finset.disjoint_sdiff_inter F₁.1 F₂.1)]
  have h2 : ∏ e ∈ F₂.1, distFunc d e x =
      (∏ e ∈ F₂.1 \ F₁.1, distFunc d e x) * (∏ e ∈ F₁.1 ∩ F₂.1, distFunc d e x) := by
    conv_lhs => rw [← Finset.sdiff_union_inter F₂.1 F₁.1,
      Finset.prod_union (Finset.disjoint_sdiff_inter F₂.1 F₁.1), Finset.inter_comm]
  have hsymm : ∏ e ∈ symmDiff F₁.1 F₂.1, distFunc d e x =
      (∏ e ∈ F₁.1 \ F₂.1, distFunc d e x) * (∏ e ∈ F₂.1 \ F₁.1, distFunc d e x) := by
    rw [Finset.symmDiff_def, Finset.prod_union (disjoint_sdiff_sdiff F₁.1 F₂.1)]
  have hsq : evalCoordRatAt x (∏ e ∈ F₁.1 ∩ F₂.1, distSqRat d e) =
      (∏ e ∈ F₁.1 ∩ F₂.1, distFunc d e x) * (∏ e ∈ F₁.1 ∩ F₂.1, distFunc d e x) := by
    rw [map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun e _ ↦ by simpa [sq] using (congrFun (distFunc_sq d e) x).symm
  simp only [MulMemClass.coe_mul, Algebra.smul_def, conicBasisVec_coe, Finset.prod_apply,
    Pi.mul_apply, Subalgebra.coe_algebraMap, algebraMap_coordRatField_apply]
  rw [h1, h2, hsymm, hsq]; ring

/-- Equation `\label{eq: Definition of L}` (L446): the subset products $\{\prod_{e \in F} D_e \mid
F \in \mathcal{P}(E)\}$ span `conicFuncSpace d E` over `CoordRatField V d`. -/
theorem span_conicBasisVec_eq_top {V : Type*} (d : ℕ) (E : Finset (Sym2 V)) :
    Submodule.span (CoordRatField V d) (Set.range (conicBasisVec d E)) = ⊤ := by
  classical
  rw [eq_top_iff]
  let S : Submodule (CoordRatField V d) (GenSpatialConfig V d → ℝ) :=
    Submodule.span (CoordRatField V d) (Set.range fun F : E.powerset ↦ ∏ e ∈ F.1, distFunc d e)
  have hone : (1 : GenSpatialConfig V d → ℝ) ∈ S := by
    have h0 : (∏ e ∈ (∅ : Finset (Sym2 V)), distFunc d e) = 1 := Finset.prod_empty
    exact h0 ▸ Submodule.subset_span ⟨⟨∅, Finset.empty_mem_powerset E⟩, rfl⟩
  have hmul : ∀ u v, u ∈ S → v ∈ S → u * v ∈ S := by
    intro u v hu hv
    refine Submodule.span_induction (fun a ha ↦ ?_) (by simp)
      (fun a b _ _ ha hb ↦ by rw [add_mul]; exact S.add_mem ha hb)
      (fun c a _ ha ↦ by rw [smul_mul_assoc]; exact S.smul_mem c ha) hu
    obtain ⟨F₁, rfl⟩ := ha
    refine Submodule.span_induction (fun b hb ↦ ?_) (by simp)
      (fun a b _ _ ha hb ↦ by rw [mul_add]; exact S.add_mem ha hb)
      (fun c a _ ha ↦ by rw [mul_smul_comm]; exact S.smul_mem c ha) hv
    obtain ⟨F₂, rfl⟩ := hb
    have h := congrArg Subtype.val (conicBasisVec_mul d E F₁ F₂)
    change (∏ e ∈ F₁.1, distFunc d e) * (∏ e ∈ F₂.1, distFunc d e) =
      (∏ e ∈ F₁.1 ∩ F₂.1, distSqRat d e) • (∏ e ∈ symmDiff F₁.1 F₂.1, distFunc d e) at h
    rw [h]
    exact S.smul_mem _ (Submodule.subset_span ⟨⟨symmDiff F₁.1 F₂.1, Finset.mem_powerset.mpr <|
      (Finset.symmDiff_def F₁.1 F₂.1).symm ▸ Finset.union_subset
        (Finset.sdiff_subset.trans (Finset.mem_powerset.mp F₁.2))
        (Finset.sdiff_subset.trans (Finset.mem_powerset.mp F₂.2))⟩, rfl⟩)
  let A : Subalgebra (CoordRatField V d) (GenSpatialConfig V d → ℝ) :=
    { carrier := S, mul_mem' := fun {u v} hu hv ↦ hmul u v hu hv, one_mem' := hone,
      add_mem' := fun {u v} hu hv ↦ S.add_mem hu hv, zero_mem' := S.zero_mem,
      algebraMap_mem' := fun c ↦ by simpa [Algebra.smul_def] using S.smul_mem c hone }
  have hle : conicFuncSpace d E ≤ A := Algebra.adjoin_le <| by
    rintro _ ⟨e, he, rfl⟩
    have hsing : (∏ x ∈ ({e} : Finset (Sym2 V)), distFunc d x) = distFunc d e :=
      Finset.prod_singleton _ _
    exact hsing ▸ Submodule.subset_span
      ⟨⟨{e}, Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr he)⟩, rfl⟩
  intro f _
  have hmap : S ≤ (Submodule.span (CoordRatField V d) (Set.range (conicBasisVec d E))).map
      (conicFuncSpace d E).val.toLinearMap := Submodule.span_le.mpr <| by
    rintro _ ⟨F, rfl⟩; exact ⟨conicBasisVec d E F, Submodule.subset_span ⟨F, rfl⟩, rfl⟩
  obtain ⟨g, hg, hgf⟩ := hmap (hle f.2); exact Subtype.ext hgf ▸ hg

private lemma linearIndependent_conicBasisVec_and_eval_bijective {V : Type*} [Finite V] {d : ℕ}
    (hd : 2 ≤ d) {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag) (x : GenSpatialConfig V d) :
    LinearIndependent (CoordRatField V d) (conicBasisVec d E) ∧
      Function.Injective (evalConicFuncSpace (E := E) x) ∧ IsField (conicFuncSpace d E) := by
  classical
  let Fx : IntermediateField ℚ ℝ := (evalCoordRatAt x).fieldRange.toIntermediateField fun q ↦
    ⟨algebraMap ℚ (CoordRatField V d) q, by simp⟩
  let eK : CoordRatField V d ≃+* Fx := RingEquiv.ofBijective (evalCoordRatAt x).rangeRestrictField
    ⟨fun a b hab ↦ evalCoordRatAt_injective x (congrArg Subtype.val hab),
      fun ⟨_, P, hP⟩ ↦ ⟨P, Subtype.ext hP⟩⟩
  let M : IntermediateField ℚ ℝ := Fx ⊔ E.sup (fun e ↦ ℚ⟮distFunc d e x⟯)
  let Lx : IntermediateField Fx ℝ := IntermediateField.extendScalars (le_sup_left : Fx ≤ M)
  have hs : ∀ e ∈ E, (distFunc d e x) ^ 2 ∈ Fx := fun e _ ↦
    ⟨distSqRat d e, (congrFun (distFunc_sq d e) x).symm⟩
  have hnot_sq : ∀ S ⊆ E, S.Nonempty → ¬ ∃ w ∈ Fx, (∏ e ∈ S, (distFunc d e x) ^ 2) = w * w := by
    intro S hSE hSne ⟨w, ⟨w₀, hw₀⟩, hprod⟩; subst hw₀
    refine not_isSquare_prod_distSqRat hd (fun e he ↦ hE e (hSE he)) hSne ⟨w₀, ?_⟩
    refine evalCoordRatAt_injective x ?_; rw [map_prod, map_mul, ← hprod]
    exact Finset.prod_congr rfl fun e _ ↦ (congrFun (distFunc_sq d e) x).symm
  have _ : FiniteDimensional Fx Lx :=
    IntermediateField.finiteDimensional_extendScalars_sup_finset_of_sq_mem Fx hs
  have hfin : Module.finrank Fx Lx = 2 ^ E.card :=
    IntermediateField.finrank_extendScalars_sup_finset_eq_two_pow_of_not_sq
      (two_ne_zero : (2 : ℝ) ≠ 0) Fx hs hnot_sq
  have heval_mem : ∀ f : conicFuncSpace d E, evalConicFuncSpace x f ∈ M := by
    rintro ⟨f, hf⟩
    refine Algebra.adjoin_induction (fun y hy ↦ ?_) (fun c ↦ (le_sup_left : Fx ≤ M) ⟨c, rfl⟩)
      (fun _ _ _ _ ha hb ↦ M.add_mem ha hb) (fun _ _ _ _ ha hb ↦ M.mul_mem ha hb) hf
    obtain ⟨e, he, rfl⟩ := hy
    exact (le_sup_right : E.sup (fun y ↦ ℚ⟮distFunc d y x⟯) ≤ M)
      (Finset.le_sup (f := fun y ↦ ℚ⟮distFunc d y x⟯) he
        (IntermediateField.mem_adjoin_simple_self ℚ _))
  have hsurj_M : ∀ z ∈ M, ∃ f : conicFuncSpace d E, evalConicFuncSpace x f = z := by
    suffices ∀ T ⊆ E, ∀ z ∈ Fx ⊔ T.sup (fun e ↦ ℚ⟮distFunc d e x⟯),
        ∃ f : conicFuncSpace d E, evalConicFuncSpace x f = z from this E (Finset.Subset.refl E)
    intro T hTE; induction T using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty, sup_bot_eq]; rintro z ⟨P, rfl⟩
      exact ⟨algebraMap (CoordRatField V d) (conicFuncSpace d E) P, rfl⟩
    | @insert e₀ T₀ _ ih =>
      have he₀E : e₀ ∈ E := hTE (Finset.mem_insert_self e₀ T₀)
      have hT₀E : T₀ ⊆ E := (Finset.subset_insert e₀ T₀).trans hTE
      have hsup : (Fx ⊔ (insert e₀ T₀).sup (fun e ↦ ℚ⟮distFunc d e x⟯)) =
          (Fx ⊔ T₀.sup (fun e ↦ ℚ⟮distFunc d e x⟯)) ⊔ ℚ⟮distFunc d e₀ x⟯ := by
        rw [Finset.sup_insert, sup_comm ℚ⟮distFunc d e₀ x⟯, ← sup_assoc]
      rw [hsup]; intro z hz
      rw [TauCeti.IntermediateField.mem_sup_adjoin_sq
        ((le_sup_left : Fx ≤ _) (hs e₀ he₀E))] at hz
      obtain ⟨u, v, hu, hv, rfl⟩ := hz
      obtain ⟨fu, rfl⟩ := ih hT₀E u hu; obtain ⟨fv, rfl⟩ := ih hT₀E v hv
      exact ⟨fu + fv * distFuncElem d he₀E, rfl⟩
  let ψ : conicFuncSpace d E →+* Lx :=
    { toFun := fun f ↦ ⟨evalConicFuncSpace x f, heval_mem f⟩,
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hψ_smul : ∀ (c : CoordRatField V d) (f : conicFuncSpace d E), ψ (c • f) = eK c • ψ f :=
    fun c f ↦ Subtype.ext (by
      change (c • f).1 x = evalCoordRatAt x c * f.1 x; simp [Algebra.smul_def])
  let wVec : E.powerset → Lx := fun F ↦ ψ (conicBasisVec d E F)
  have hψ_sum : ∀ g : E.powerset → CoordRatField V d,
      ψ (∑ F : E.powerset, g F • conicBasisVec d E F) = ∑ F : E.powerset, eK (g F) • wVec F :=
    fun g ↦ (map_sum ψ _ _).trans (Finset.sum_congr rfl fun F _ ↦ hψ_smul (g F) _)
  let Λ : (E.powerset → Fx) →ₗ[Fx] Lx := Fintype.linearCombination Fx wVec
  have hΛ_surj : Function.Surjective Λ := by
    rintro ⟨z, hz⟩; obtain ⟨f, hfz⟩ := hsurj_M z hz
    have hf_span : f ∈ Submodule.span (CoordRatField V d) (Set.range (conicBasisVec d E)) := by
      rw [span_conicBasisVec_eq_top]; trivial
    rw [← Fintype.range_linearCombination (CoordRatField V d) (conicBasisVec d E)] at hf_span
    obtain ⟨g, hfg⟩ := hf_span
    refine ⟨fun F ↦ eK (g F), (Fintype.linearCombination_apply Fx wVec _).trans ?_⟩
    rw [← hψ_sum g, ← Fintype.linearCombination_apply, hfg]; exact Subtype.ext hfz
  have hrn := LinearMap.finrank_range_add_finrank_ker Λ
  rw [LinearMap.range_eq_top.mpr hΛ_surj, finrank_top, hfin, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe, Finset.card_powerset] at hrn
  have hΛ_inj : Function.Injective Λ :=
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  have hw_li : LinearIndependent Fx wVec := Fintype.linearIndependent_iff.mpr fun g hg F ↦
    congrFun (hΛ_inj ((Fintype.linearCombination_apply Fx wVec g).trans
      (hg.trans (map_zero Λ).symm))) F
  have hbasis_li : LinearIndependent (CoordRatField V d) (conicBasisVec d E) := by
    rw [Fintype.linearIndependent_iff]; intro g hg F
    have hψg := (hψ_sum g).symm.trans ((congrArg ψ hg).trans (map_zero ψ))
    exact eK.injective ((Fintype.linearIndependent_iff.mp hw_li (fun G ↦ eK (g G)) hψg F).trans
      (map_zero eK).symm)
  have hψ_inj : Function.Injective ψ := by
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro f hf0
    have hf_span : f ∈ Submodule.span (CoordRatField V d) (Set.range (conicBasisVec d E)) := by
      rw [span_conicBasisVec_eq_top]; trivial
    rw [← Fintype.range_linearCombination (CoordRatField V d) (conicBasisVec d E)] at hf_span
    obtain ⟨g, rfl⟩ := hf_span; rw [Fintype.linearCombination_apply, hψ_sum g] at hf0
    have hg0 : g = 0 := funext fun F ↦ eK.injective
      ((Fintype.linearIndependent_iff.mp hw_li (fun G ↦ eK (g G)) hf0 F).trans (map_zero eK).symm)
    simp [hg0]
  let eRing : conicFuncSpace d E ≃+* Lx := RingEquiv.ofBijective ψ
    ⟨hψ_inj, fun ⟨z, hz⟩ ↦ by obtain ⟨f, rfl⟩ := hsurj_M z hz; exact ⟨f, rfl⟩⟩
  refine ⟨hbasis_li, fun _ _ h ↦ hψ_inj (Subtype.ext h),
    { exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg eRing h)⟩, mul_comm := mul_comm,
      mul_inv_cancel := fun {f} hf0 ↦ ?_ }⟩
  have he0 : eRing f ≠ 0 := fun h ↦ hf0 (eRing.injective (h.trans (map_zero eRing).symm))
  exact ⟨eRing.symm (eRing f)⁻¹, eRing.injective
    (by rw [map_mul, eRing.apply_symm_apply, mul_inv_cancel₀ he0, map_one])⟩

/-- Lemma 4.3, natural basis (`\label{lem: Field extension}`, L459–461): for $d \ge 2$ and any
loopless edge set $E$, $\{\prod_{e \in F} D_e \mid F \in \mathcal{P}(E)\}$ forms a basis of
$\mathbb{L}(E)$ over $\mathbb{K}$. -/
noncomputable def conicNaturalBasis {V : Type*} [Finite V] {d : ℕ} (hd : 2 ≤ d)
    {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag) :
    Module.Basis E.powerset (CoordRatField V d) (conicFuncSpace d E) :=
  let y := Classical.choose (EuclideanGeometry.exists_isGenericConfig V d)
  let hy := Classical.choose_spec (EuclideanGeometry.exists_isGenericConfig V d)
  Module.Basis.mk (linearIndependent_conicBasisVec_and_eval_bijective hd hE ⟨y, hy⟩).1
    (span_conicBasisVec_eq_top d E).ge

@[simp]
theorem conicNaturalBasis_apply {V : Type*} [Finite V] {d : ℕ} (hd : 2 ≤ d)
    {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag) (F : E.powerset) :
    conicNaturalBasis hd hE F = conicBasisVec d E F := by simp [conicNaturalBasis]

/-- Lemma 4.3, field property (`\label{lem: Field extension}`, L459–461): for $d \ge 2$ and any
loopless edge set $E$, $\mathbb{L}(E)$ is a field. -/
theorem isField_conicFuncSpace {V : Type*} [Finite V] {d : ℕ} (hd : 2 ≤ d)
    {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag) : IsField (conicFuncSpace d E) := by
  obtain ⟨y, hy⟩ := EuclideanGeometry.exists_isGenericConfig V d
  exact (linearIndependent_conicBasisVec_and_eval_bijective hd hE ⟨y, hy⟩).2.2

/-- Lemma 4.3, extension degree (`\label{lem: Field extension}`, L459–461): for $d \ge 2$ and any
loopless edge set $E$, $[\mathbb{L}(E) : \mathbb{K}] = 2^{|E|}$. -/
theorem finrank_conicFuncSpace_eq_two_pow {V : Type*} [Finite V] {d : ℕ} (hd : 2 ≤ d)
    {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag) :
    Module.finrank (CoordRatField V d) (conicFuncSpace d E) = 2 ^ E.card := by
  classical
  rw [Module.finrank_eq_card_basis (conicNaturalBasis hd hE), Fintype.card_coe,
    Finset.card_powerset]

/-- Injectivity of evaluation $\mathrm{ev}_x \colon \mathbb{L}(E) \to \mathbb{R}$ at every generic
spatial configuration $x$ when $d \ge 2$. -/
theorem evalConicFuncSpace_injective {V : Type*} [Finite V] {d : ℕ} (hd : 2 ≤ d)
    {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag) (x : GenSpatialConfig V d) :
    Function.Injective (evalConicFuncSpace (E := E) x) :=
  (linearIndependent_conicBasisVec_and_eval_bijective hd hE x).2.1

/-- Lemma 4.4 (`\label{lem: Extension generic nullity}`, L468–483): for $d \ge 2$ and loopless $E$,
if $f \in \mathbb{L}(E)$ vanishes at a single generic spatial configuration $x$, then $f = 0$. -/
theorem eq_zero_of_apply_generic_eq_zero {V : Type*} [Finite V] {d : ℕ} (hd : 2 ≤ d)
    {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag) {f : conicFuncSpace d E}
    {x : V → EuclideanSpace ℝ (Fin d)} (hx : EuclideanGeometry.IsGenericConfig x)
    (hf : f.1 ⟨x, hx⟩ = 0) : f = 0 :=
  evalConicFuncSpace_injective hd hE ⟨x, hx⟩ hf

/-- Unit characterization in `conicFuncSpace d E` for $d \ge 2$: nonzero elements are units. -/
theorem isUnit_conicFuncSpace_iff_ne_zero {V : Type*} [Finite V] {d : ℕ} (hd : 2 ≤ d)
    {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag) {f : conicFuncSpace d E} :
    IsUnit f ↔ f ≠ 0 := by
  obtain ⟨_, _, h01⟩ := (isField_conicFuncSpace hd hE).exists_pair_ne
  have _ : Nontrivial (conicFuncSpace d E) := ⟨_, _, h01⟩
  refine ⟨IsUnit.ne_zero, fun hf ↦ ?_⟩
  obtain ⟨g, hfg⟩ := (isField_conicFuncSpace hd hE).mul_inv_cancel hf
  exact isUnit_iff_exists_inv.mpr ⟨g, hfg⟩

/-- Pointwise evaluation criterion for invertibility of a square matrix over `conicFuncSpace d E`.
-/
theorem isUnit_matrix_conicFuncSpace_iff_eval {V m : Type*} [Finite V] [Fintype m]
    [DecidableEq m] {d : ℕ} (hd : 2 ≤ d) {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (x : GenSpatialConfig V d) (M : Matrix m m (conicFuncSpace d E)) :
    IsUnit M ↔ IsUnit (M.map (evalConicFuncSpace x)) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
    isUnit_conicFuncSpace_iff_ne_zero hd hE, isUnit_iff_ne_zero,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    map_ne_zero_iff _ (evalConicFuncSpace_injective hd hE x)]

/-- Subfield of $\mathbb{R}$ consisting of values $\{f(x) \mid f \in \mathbb{L}(E)\}$ at a generic
spatial configuration $x$ for $d \ge 2$, closed under field inversion and matrix inversion. -/
noncomputable def conicEvalSubfield {V : Type*} [Finite V] {d : ℕ} (hd : 2 ≤ d)
    {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag) (x : GenSpatialConfig V d) : Subfield ℝ where
  toSubring := (evalConicFuncSpace (E := E) x).range
  inv_mem' := by
    rintro _ ⟨f, rfl⟩
    by_cases hf : f = 0
    · subst hf; exact ⟨0, by simp⟩
    · obtain ⟨g, hfg⟩ := (isField_conicFuncSpace hd hE).mul_inv_cancel hf
      have hmul : evalConicFuncSpace x f * evalConicFuncSpace x g = 1 := by
        rw [← (evalConicFuncSpace x).map_mul, hfg, map_one]
      have hfx : evalConicFuncSpace x f ≠ 0 := fun h0 ↦ by simp [h0] at hmul
      exact ⟨g, mul_left_cancel₀ hfx (hmul.trans (mul_inv_cancel₀ hfx).symm)⟩

/-- Ring isomorphism between `conicFuncSpace d E` and `conicEvalSubfield hd hE x` induced by
evaluation at a generic spatial configuration $x$ for $d \ge 2$. -/
noncomputable def conicFuncSpaceEquivEvalSubfield {V : Type*} [Finite V] {d : ℕ} (hd : 2 ≤ d)
    {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag) (x : GenSpatialConfig V d) :
    conicFuncSpace d E ≃+* conicEvalSubfield hd hE x :=
  let φ : conicFuncSpace d E →+* conicEvalSubfield hd hE x :=
    { toFun := fun f ↦ ⟨evalConicFuncSpace x f, ⟨f, rfl⟩⟩, map_one' := rfl,
      map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  RingEquiv.ofBijective φ
    ⟨fun _ _ h ↦ evalConicFuncSpace_injective hd hE x (congrArg Subtype.val h),
      fun ⟨_, f, hf⟩ ↦ ⟨f, Subtype.ext hf⟩⟩

theorem evalConicFuncSpace_conicFuncSpaceEquivEvalSubfield_symm {V : Type*} [Finite V] {d : ℕ}
    (hd : 2 ≤ d) {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag) (x : GenSpatialConfig V d)
    (r : conicEvalSubfield hd hE x) :
    evalConicFuncSpace x ((conicFuncSpaceEquivEvalSubfield hd hE x).symm r) = r.1 :=
  congrArg Subtype.val ((conicFuncSpaceEquivEvalSubfield hd hE x).apply_symm_apply r)

@[simp]
theorem coe_conicFuncSpaceEquivEvalSubfield_symm {V : Type*} [Finite V] {d : ℕ}
    (hd : 2 ≤ d) {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag) (x : GenSpatialConfig V d)
    (r : conicEvalSubfield hd hE x) :
    ((conicFuncSpaceEquivEvalSubfield hd hE x).symm r).1 x = r.1 :=
  evalConicFuncSpace_conicFuncSpaceEquivEvalSubfield_symm hd hE x r

@[simp]
theorem mem_conicEvalSubfield_iff {V : Type*} [Finite V] {d : ℕ} (hd : 2 ≤ d)
    {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag) (x : GenSpatialConfig V d) {r : ℝ} :
    r ∈ conicEvalSubfield hd hE x ↔ ∃ f : conicFuncSpace d E, evalConicFuncSpace x f = r := by rfl

/-- Spatial coordinates $x_u^{(i)}$ belong to `conicEvalSubfield hd hE x`. -/
theorem coord_mem_conicEvalSubfield {V : Type*} [Finite V] {d : ℕ} (hd : 2 ≤ d)
    {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag) (x : GenSpatialConfig V d) (u : V)
    (i : Fin d) : x.1 u i ∈ conicEvalSubfield hd hE x :=
  ⟨coordFunc d E u i, evalConicFuncSpace_coordFunc x u i⟩

/-- Inter-agent distances $\|x_u - x_w\|$ for $s(u, w) \in E$ belong to
`conicEvalSubfield hd hE x`. -/
theorem norm_sub_mem_conicEvalSubfield {V : Type*} [Finite V] {d : ℕ} (hd : 2 ≤ d)
    {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag) (x : GenSpatialConfig V d) {u w : V}
    (huw : s(u, w) ∈ E) : ‖x.1 u - x.1 w‖ ∈ conicEvalSubfield hd hE x := ⟨distFuncElem d huw, rfl⟩

/-- Entries of $M^{-1}$ for any real square matrix $M$ with entries in `conicEvalSubfield hd hE x`
remain in `conicEvalSubfield hd hE x`. -/
theorem inv_matrix_apply_mem_conicEvalSubfield {V m : Type*} [Finite V] [Fintype m]
    [DecidableEq m] {d : ℕ} (hd : 2 ≤ d) {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (x : GenSpatialConfig V d) {M : Matrix m m ℝ}
    (hM : ∀ i j : m, M i j ∈ conicEvalSubfield hd hE x) (i j : m) :
    M⁻¹ i j ∈ conicEvalSubfield hd hE x := by
  let S := conicEvalSubfield hd hE x
  have hdet : M.det ∈ S := by
    rw [Matrix.det_apply]; refine S.sum_mem fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    exact S.mul_mem (S.intCast_mem _) (S.prod_mem fun k _ ↦ hM (σ k) k)
  have hadj : ∀ a b : m, M.adjugate a b ∈ S := by
    intro a b; rw [Matrix.adjugate_apply, Matrix.det_apply]; refine S.sum_mem fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    refine S.mul_mem (S.intCast_mem _) (S.prod_mem fun k _ ↦ ?_)
    simp only [Matrix.updateRow_apply]; split_ifs with hk
    · simp only [Pi.single_apply]; split_ifs <;> [exact S.one_mem; exact S.zero_mem]
    · exact hM _ _
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact S.mul_mem (S.inv_mem hdet) (hadj i j)

end ConicFuncSpace

end Papers.arxiv_2207_03310
