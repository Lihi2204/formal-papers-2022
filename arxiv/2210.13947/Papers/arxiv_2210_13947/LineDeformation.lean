module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Movasati, "Computing the lines of a
   smooth cubic surface", arXiv:2210.13947, https://arxiv.org/abs/2210.13947, DOI:
   https://doi.org/10.4310/arkiv.2025.v63.n2.a7. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Gorenstein.SocleIdeal
public import Papers.arxiv_2210_13947.HenselLineSplit

import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Formal Period Vanishing and Cramer Line Containment

Formalization under standard Lean axioms of formal period vanishing and Cramer kernel
reconstruction for the `27` deformed Fermat lines over `SeriesRing`: symmetric formal period matrix
`periodSeriesMatrix k`, `Y`-coordinate chain rule and integration by parts, `t = 0` degree-`5`
monomial decomposition in `⟨Y₀, Y₁⟩²`, `t`-degree induction proving formal period annihilation, and
the invertible `2 × 2` transition to `(cramerVec₁ k, cramerVec₂ k)` with formal line containment.

## Main declarations
- `Papers.«arxiv-2210.13947».periodSeriesMatrix`, `periodSeriesMatrix_transpose`.
- `Papers.«arxiv-2210.13947».coordEquivSeries_pderiv_zero`, `coordEquivSeries_pderiv_one`,
  `coordEquivSeries_pderiv_two`, `coordEquivSeries_pderiv_three`,
  `periodFunctional_coordEquiv_pderiv_mul`, `periodFunctional_pderiv_cubicSeries`.
- `Papers.«arxiv-2210.13947».InYIdealDeg`, `yCubicZero`, `exists_t0_decomp_deg5`, `VanishesUpTo`,
  `periodFunctional_f₁Series_mul_X`, `periodFunctional_f₂Series_mul_X`,
  `periodFunctional_g₁Series`, `periodFunctional_g₂Series`.
- `Papers.«arxiv-2210.13947».cramerVec₁`, `cramerVec₂`, `periodSeriesMatrix_mulVec_cramerVec₁`,
  `periodSeriesMatrix_mulVec_cramerVec₂`, `cramerLineParam`,
  `aeval_cramerLineParam_cubicSeriesPoly`.

## Source correspondence
`main.tex` (`arXiv:2210.13947`, Section 2, Theorem `\ref{main}`,
`\eqref{CarolinePilar2022}`).
-/

@[expose] public section
namespace Papers.arxiv_2210_13947
open MvPolynomial
open scoped Matrix

private abbrev BaseField := CyclotomicField 6 ℚ
private abbrev PolyS := MvPolynomial (Fin 4) SeriesRing
private abbrev PolyK := MvPolynomial (Fin 4) BaseField
attribute [local simp] FermatLineIndex.mCoord_ne_zero FermatLineIndex.nCoord_ne_zero
  FermatLineIndex.lCoord_ne_zero FermatLineIndex.mCoord_ne_nCoord FermatLineIndex.mCoord_ne_lCoord
  FermatLineIndex.nCoord_ne_lCoord

section LocalSimp
variable (k : FermatLineIndex)
@[simp] private lemma zero_ne_mCoord : 0 ≠ k.mCoord := k.mCoord_ne_zero.symm
@[simp] private lemma zero_ne_nCoord : 0 ≠ k.nCoord := k.nCoord_ne_zero.symm
@[simp] private lemma zero_ne_lCoord : 0 ≠ k.lCoord := k.lCoord_ne_zero.symm
@[simp] private lemma nCoord_ne_mCoord : k.nCoord ≠ k.mCoord := k.mCoord_ne_nCoord.symm
@[simp] private lemma lCoord_ne_mCoord : k.lCoord ≠ k.mCoord := k.mCoord_ne_lCoord.symm
@[simp] private lemma lCoord_ne_nCoord : k.lCoord ≠ k.nCoord := k.nCoord_ne_lCoord.symm
@[simp] private lemma perm_symm_zero : k.perm.symm 0 = 0 := by simp [Equiv.symm_apply_eq]
@[simp] private lemma perm_symm_mCoord : k.perm.symm k.mCoord = 1 := by simp [Equiv.symm_apply_eq]
@[simp] private lemma perm_symm_nCoord : k.perm.symm k.nCoord = 2 := by simp [Equiv.symm_apply_eq]
@[simp] private lemma perm_symm_lCoord : k.perm.symm k.lCoord = 3 := by simp [Equiv.symm_apply_eq]
private lemma f₁Series_eq : f₁Series k =
    X 0 - C (MvPowerSeries.C k.ζ₁ + henselParam k 0) * X k.mCoord -
      C (henselParam k 1) * X k.lCoord := rfl
private lemma f₂Series_eq : f₂Series k = X k.nCoord - C (henselParam k 2) * X k.mCoord -
    C (MvPowerSeries.C k.ζ₂ + henselParam k 3) * X k.lCoord := rfl
@[simp] private lemma toYVar_zero : toYVar k 0 = f₁Series k := rfl
@[simp] private lemma toYVar_one : toYVar k 1 = f₂Series k := rfl
@[simp] private lemma toYVar_two : toYVar k 2 = X k.mCoord := rfl
@[simp] private lemma toYVar_three : toYVar k 3 = X k.lCoord := rfl
private lemma toXVar_eq (s : Fin 4) : toXVar k s = match k.perm.symm s with
    | 0 => X 0 + C (MvPowerSeries.C k.ζ₁ + henselParam k 0) * X 2 + C (henselParam k 1) * X 3
    | 1 => X 2
    | 2 => X 1 + C (henselParam k 2) * X 2 + C (MvPowerSeries.C k.ζ₂ + henselParam k 3) * X 3
    | 3 => X 3 := rfl
end LocalSimp

/-! ### Part 1: Formal Period Matrix over `SeriesRing` -/
/-- The `4 × 4` formal period matrix `(p_{ij}(k, t))_{0 ≤ i, j ≤ 3}` over `SeriesRing`. -/
noncomputable def periodSeriesMatrix (k : FermatLineIndex) : Matrix (Fin 4) (Fin 4) SeriesRing :=
  Matrix.of fun i j ↦ pSeries k i j
/-- Definitional unfolding of `periodSeriesMatrix`. -/
theorem periodSeriesMatrix_def (k : FermatLineIndex) :
    periodSeriesMatrix k = Matrix.of fun i j ↦ pSeries k i j := rfl
/-- Entrywise evaluation of `periodSeriesMatrix k`. -/
@[simp, grind =] theorem periodSeriesMatrix_apply (k : FermatLineIndex) (i j : Fin 4) :
    periodSeriesMatrix k i j = pSeries k i j := rfl
/-- `periodSeriesMatrix k` is symmetric (`Aᵀ = A`). -/
theorem periodSeriesMatrix_transpose (k : FermatLineIndex) :
    (periodSeriesMatrix k)ᵀ = periodSeriesMatrix k := by ext i j; simp [pSeries_symm]

/-! ### Part 2: Chain Rule and `Y`-Coordinate Integration by Parts -/
private lemma fin4_cases (r : Fin 4) : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by fin_cases r <;> simp
private lemma sum_fin4_perm {M : Type*} [AddCommMonoid M] (k : FermatLineIndex) (f : Fin 4 → M) :
    ∑ s : Fin 4, f s = f 0 + f k.mCoord + f k.nCoord + f k.lCoord := by
  rw [← Fintype.sum_equiv k.perm (fun r ↦ f (k.perm r)) f (fun _ ↦ rfl), Fin.sum_univ_four]; simp
private lemma coordEquivSeries_X (k : FermatLineIndex) (r : Fin 4) :
    coordEquivSeries k (X r) = toYVar k r := aeval_X (toYVar k) r
private lemma coordEquivSeries_C (k : FermatLineIndex) (a : SeriesRing) :
    coordEquivSeries k (C a) = C a := aeval_C (toYVar k) a
private lemma periodFunctional_C_mul (k : FermatLineIndex) (c : SeriesRing) (Q : PolyS) :
    periodFunctional k (C c * Q) = c * periodFunctional k Q := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
private lemma coordEquivSeries_pderiv_of_on_vars (k : FermatLineIndex) (r : Fin 4)
    (c₀ cₘ cₙ cₗ : SeriesRing) (P : PolyS) (hvars : ∀ i : Fin 4,
      C c₀ * pderiv 0 (toYVar k i) + C cₘ * pderiv k.mCoord (toYVar k i) +
        C cₙ * pderiv k.nCoord (toYVar k i) + C cₗ * pderiv k.lCoord (toYVar k i) =
      if r = i then 1 else 0 := by intro i; fin_cases i <;> simp [f₁Series_eq, f₂Series_eq]) :
    coordEquivSeries k (pderiv r P) =
      C c₀ * pderiv 0 (coordEquivSeries k P) + C cₘ * pderiv k.mCoord (coordEquivSeries k P) +
        C cₙ * pderiv k.nCoord (coordEquivSeries k P) +
        C cₗ * pderiv k.lCoord (coordEquivSeries k P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [coordEquivSeries_C]
  | add P Q ihP ihQ => simp only [map_add, ihP, ihQ]; ring
  | mul_X P i ih =>
    have hX : coordEquivSeries k (pderiv r (X i)) = if r = i then 1 else 0 := by
      by_cases hri : r = i; · subst hri; simp
      · simp [pderiv_X_of_ne (Ne.symm hri), hri]
    rw [pderiv_mul, map_add, map_mul, map_mul, ih, coordEquivSeries_X, hX, ← hvars i]
    simp only [map_mul, coordEquivSeries_X, pderiv_mul]; ring

/-- Chain rule for `pderiv 0` under `coordEquivSeries k`. -/
theorem coordEquivSeries_pderiv_zero (k : FermatLineIndex) (P : MvPolynomial (Fin 4) SeriesRing) :
    coordEquivSeries k (pderiv 0 P) = pderiv 0 (coordEquivSeries k P) := by
  simpa only [map_one, map_zero, one_mul, zero_mul, add_zero, zero_add] using
    coordEquivSeries_pderiv_of_on_vars k 0 1 0 0 0 P
/-- Chain rule for `pderiv 1` under `coordEquivSeries k`. -/
theorem coordEquivSeries_pderiv_one (k : FermatLineIndex) (P : MvPolynomial (Fin 4) SeriesRing) :
    coordEquivSeries k (pderiv 1 P) = pderiv k.nCoord (coordEquivSeries k P) := by
  simpa only [map_one, map_zero, one_mul, zero_mul, add_zero, zero_add] using
    coordEquivSeries_pderiv_of_on_vars k 1 0 0 1 0 P
/-- Chain rule for `pderiv 2` under `coordEquivSeries k`. -/
theorem coordEquivSeries_pderiv_two (k : FermatLineIndex) (P : MvPolynomial (Fin 4) SeriesRing) :
    coordEquivSeries k (pderiv 2 P) =
      C (MvPowerSeries.C k.ζ₁ + henselParam k 0) * pderiv 0 (coordEquivSeries k P) +
        pderiv k.mCoord (coordEquivSeries k P) +
        C (henselParam k 2) * pderiv k.nCoord (coordEquivSeries k P) := by
  simpa only [map_one, map_zero, one_mul, zero_mul, add_zero, zero_add] using
    coordEquivSeries_pderiv_of_on_vars k 2 (MvPowerSeries.C k.ζ₁ + henselParam k 0) 1
      (henselParam k 2) 0 P
/-- Chain rule for `pderiv 3` under `coordEquivSeries k`. -/
theorem coordEquivSeries_pderiv_three (k : FermatLineIndex) (P : MvPolynomial (Fin 4) SeriesRing) :
    coordEquivSeries k (pderiv 3 P) =
      C (henselParam k 1) * pderiv 0 (coordEquivSeries k P) +
        C (MvPowerSeries.C k.ζ₂ + henselParam k 3) * pderiv k.nCoord (coordEquivSeries k P) +
        pderiv k.lCoord (coordEquivSeries k P) := by
  simpa only [map_one, map_zero, one_mul, zero_mul, add_zero, zero_add] using
    coordEquivSeries_pderiv_of_on_vars k 3 (henselParam k 1) 0
      (MvPowerSeries.C k.ζ₂ + henselParam k 3) 1 P
/-- `Y`-coordinate Jacobian integration-by-parts identity for `periodFunctional k`. -/
theorem periodFunctional_coordEquiv_pderiv_mul (k : FermatLineIndex) (r : Fin 4)
    (H : MvPolynomial (Fin 4) SeriesRing) :
    periodFunctional k (coordEquivSeries k
      (pderiv r ((coordEquivSeries k).symm cubicSeriesPoly) * H)) =
      periodFunctional k (coordEquivSeries k (pderiv r H)) := by
  rcases fin4_cases r with rfl | rfl | rfl | rfl <;>
    [rw [map_mul, coordEquivSeries_pderiv_zero, coordEquivSeries_pderiv_zero k H];
     rw [map_mul, coordEquivSeries_pderiv_one, coordEquivSeries_pderiv_one k H];
     rw [map_mul, coordEquivSeries_pderiv_two, coordEquivSeries_pderiv_two k H];
     rw [map_mul, coordEquivSeries_pderiv_three, coordEquivSeries_pderiv_three k H]] <;>
    simp only [AlgEquiv.apply_symm_apply, add_mul, mul_assoc, map_add, periodFunctional_C_mul,
      periodFunctional_pderiv_cubicSeries_mul]
/-- `periodFunctional k` annihilates all coordinate partial derivatives of `cubicSeriesPoly`. -/
theorem periodFunctional_pderiv_cubicSeries (k : FermatLineIndex) (s : Fin 4) :
    periodFunctional k (pderiv s cubicSeriesPoly) = 0 := by
  simpa using periodFunctional_pderiv_cubicSeries_mul k s 1

/-! ### Part 3: Elementary `t = 0` Monomial Reduction of `⟨Y₀, Y₁⟩²₅` -/

/-- Homogeneous degree-`d` polynomial lying in `⟨X 0, X 1⟩ ^ p`. -/
def InYIdealDeg {R : Type*} [CommSemiring R] (d p : ℕ) (P : MvPolynomial (Fin 4) R) : Prop :=
  ∀ m ∈ P.support, m.degree = d ∧ p ≤ m 0 + m 1
/-- Definitional unfolding of `InYIdealDeg`. -/
theorem inYIdealDeg_def {R : Type*} [CommSemiring R] (d p : ℕ) (P : MvPolynomial (Fin 4) R) :
    InYIdealDeg d p P = ∀ m ∈ P.support, m.degree = d ∧ p ≤ m 0 + m 1 := rfl

section YIdealHelpers
variable {R : Type*} [CommSemiring R]
private lemma fin4_degree_eq (m : Fin 4 →₀ ℕ) : m.degree = m 0 + m 1 + m 2 + m 3 := by
  rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ m.support)
    (fun _ _ hi ↦ Finsupp.notMem_support_iff.mp hi), Fin.sum_univ_four]
private lemma inYIdealDeg_add {d p : ℕ} {P Q : MvPolynomial (Fin 4) R}
    (hP : InYIdealDeg d p P) (hQ : InYIdealDeg d p Q) : InYIdealDeg d p (P + Q) := by
  classical exact fun m hm ↦ (Finset.mem_union.mp (support_add hm)).elim (hP m) (hQ m)
private lemma inYIdealDeg_C_mul {d p : ℕ} (c : R) {P : MvPolynomial (Fin 4) R}
    (hP : InYIdealDeg d p P) : InYIdealDeg d p (C c * P) := by
  rw [← smul_eq_C_mul]; exact fun m hm ↦ hP m (support_smul hm)
private lemma inYIdealDeg_monomial {d p : ℕ} {m : Fin 4 →₀ ℕ}
    (hd : m.degree = d) (hp : p ≤ m 0 + m 1) (c : R) : InYIdealDeg d p (monomial m c) := by
  classical exact fun _ he ↦ Finset.mem_singleton.mp (support_monomial_subset he) ▸ ⟨hd, hp⟩
private lemma inYIdealDeg_X_zero_one {r : Fin 4} (hr : r = 0 ∨ r = 1) :
    InYIdealDeg 1 1 (X r : PolyS) := by
  rw [← pow_one (X r), X_pow_eq_monomial]
  exact inYIdealDeg_monomial (by simp) (by rcases hr with rfl | rfl <;> simp) 1
private lemma inYIdealDeg_of_isHomogeneous {d : ℕ} {P : MvPolynomial (Fin 4) R}
    (hP : P.IsHomogeneous d) : InYIdealDeg d 0 P := fun m hm ↦ by
  rw [Finsupp.degree_eq_weight_one]; exact ⟨hP (mem_support_iff.mp hm), Nat.zero_le _⟩
private lemma inYIdealDeg_mono {d p₁ p₂ : ℕ} (hp : p₁ ≤ p₂) {P : MvPolynomial (Fin 4) R}
    (hP : InYIdealDeg d p₂ P) : InYIdealDeg d p₁ P := fun m hm ↦ ⟨(hP m hm).1, hp.trans (hP m hm).2⟩
private lemma inYIdealDeg_map {S : Type*} [CommSemiring S] (φ : R →+* S) {d p : ℕ}
    {P : MvPolynomial (Fin 4) R} (hP : InYIdealDeg d p P) :
    InYIdealDeg d p (MvPolynomial.map φ P) := fun m hm ↦
  hP m (mem_support_iff.mpr fun h0 ↦ mem_support_iff.mp hm (by rw [coeff_map, h0, map_zero]))
private lemma inYIdealDeg_mul {d₁ d₂ p₁ p₂ : ℕ} {P Q : MvPolynomial (Fin 4) R}
    (hP : InYIdealDeg d₁ p₁ P) (hQ : InYIdealDeg d₂ p₂ Q) :
    InYIdealDeg (d₁ + d₂) (p₁ + p₂) (P * Q) := by
  classical
  intro m hm; have hne := mem_support_iff.mp hm; rw [coeff_mul] at hne
  obtain ⟨x, hx_anti, hx_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hx1 := hP x.1 (mem_support_iff.mpr (left_ne_zero_of_mul hx_ne))
  have hx2 := hQ x.2 (mem_support_iff.mpr (right_ne_zero_of_mul hx_ne))
  rw [← Finset.mem_antidiagonal.mp hx_anti, map_add, Finsupp.add_apply, Finsupp.add_apply]
  exact ⟨by omega, by omega⟩
private lemma inYIdealDeg_pderiv {d p : ℕ} (r : Fin 4) {P : MvPolynomial (Fin 4) R}
    (hP : InYIdealDeg (d + 1) (p + if r = 0 ∨ r = 1 then 1 else 0) P) :
    InYIdealDeg d p (pderiv r P) := fun m hm ↦ by
  have hne := mem_support_iff.mp hm; rw [coeff_pderiv] at hne
  obtain ⟨hdeg, hp'⟩ := hP (m + Finsupp.single r 1) (mem_support_iff.mpr (left_ne_zero_of_mul hne))
  rw [map_add, Finsupp.degree_single] at hdeg
  rcases fin4_cases r with rfl | rfl | rfl | rfl <;> simp at hp' <;> exact ⟨by omega, by omega⟩
private lemma monomial_split_X_pow (r : Fin 4) (d : ℕ) {m : Fin 4 →₀ ℕ} (hm : d ≤ m r) :
    (monomial m (1 : R)) = X r ^ d * monomial (m - Finsupp.single r d) 1 := by
  rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  refine congrArg (monomial · (1 : R)) (Finsupp.ext fun i ↦ ?_)
  by_cases hi : i = r; · subst hi; simp; omega
  · simp [Ne.symm hi]
end YIdealHelpers

/-- Specialization `Ftilde|_{t = 0}` of `(coordEquivSeries k).symm cubicSeriesPoly` at `t = 0`. -/
noncomputable def yCubicZero (k : FermatLineIndex) : MvPolynomial (Fin 4) (CyclotomicField 6 ℚ) :=
  MvPolynomial.map MvPowerSeries.constantCoeff ((coordEquivSeries k).symm cubicSeriesPoly)
/-- Elementary `t = 0` decomposition of every degree-`5` monomial in `⟨Y₀, Y₁⟩²` along the
partial derivatives of `yCubicZero k`. -/
theorem exists_t0_decomp_deg5 (k : FermatLineIndex) (m : Fin 4 →₀ ℕ)
    (hdeg : m.degree = 5) (hp : 2 ≤ m 0 + m 1) :
    ∃ K₀ K₁ K₂ K₃ : MvPolynomial (Fin 4) (CyclotomicField 6 ℚ),
      InYIdealDeg 3 2 K₀ ∧ InYIdealDeg 3 2 K₁ ∧ InYIdealDeg 3 1 K₂ ∧ InYIdealDeg 3 1 K₃ ∧
        monomial m (1 : CyclotomicField 6 ℚ) = pderiv 0 (yCubicZero k) * K₀ +
          pderiv 1 (yCubicZero k) * K₁ + pderiv 2 (yCubicZero k) * K₂ +
          pderiv 3 (yCubicZero k) * K₃ := by
  have hy : yCubicZero k = (X 0 + C k.ζ₁ * X 2) ^ 3 + X 2 ^ 3 +
      (X 1 + C k.ζ₂ * X 3) ^ 3 + X 3 ^ 3 := by
    let g (s : Fin 4) := MvPolynomial.map MvPowerSeries.constantCoeff (toXVar k s)
    have hc : MvPolynomial.map MvPowerSeries.constantCoeff cubicSeriesPoly = fermatPoly 3 4 := by
      rw [cubicSeriesPoly_def, cubicFamilyPoly_def]; simp [map_sub, map_sum, fermatPoly_def]
    change MvPolynomial.map MvPowerSeries.constantCoeff (eval₂ C (toXVar k) cubicSeriesPoly) = _
    rw [map_eval₂, hc]; change aeval g (fermatPoly 3 4) = _
    rw [fermatPoly_def, map_sum]; simp_rw [map_pow, aeval_X]; rw [sum_fin4_perm k fun s ↦ g s ^ 3]
    simp [g, toXVar_eq]
  let i3 : BaseField := (3 : BaseField)⁻¹; let c3 : PolyK := C i3
  let D (r : Fin 4) := pderiv r (yCubicZero k)
  have h3 : 3 * c3 = 1 := by
    dsimp only [c3, i3]; rw [← map_ofNat C 3, ← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  have hζ₁ : (C k.ζ₁ : PolyK) ^ 3 = -1 := by rw [← map_pow, k.ζ₁_pow_three, map_neg, map_one]
  have hζ₂ : (C k.ζ₂ : PolyK) ^ 3 = -1 := by rw [← map_pow, k.ζ₂_pow_three, map_neg, map_one]
  have hd2 : D 2 = 3 * C k.ζ₁ * (X 0 ^ 2 + 2 * C k.ζ₁ * X 0 * X 2) := by
    dsimp [D]; rw [hy]; simp only [map_add, pderiv_pow, pderiv_C_mul, pderiv_X_self,
      pderiv_X_of_ne (by decide : (0 : Fin 4) ≠ 2), pderiv_X_of_ne (by decide : (1 : Fin 4) ≠ 2),
      pderiv_X_of_ne (by decide : (3 : Fin 4) ≠ 2)]; linear_combination 3 * X 2 ^ 2 * hζ₁
  have hd3 : D 3 = 3 * C k.ζ₂ * (X 1 ^ 2 + 2 * C k.ζ₂ * X 1 * X 3) := by
    dsimp [D]; rw [hy]; simp only [map_add, pderiv_pow, pderiv_C_mul, pderiv_X_self,
      pderiv_X_of_ne (by decide : (0 : Fin 4) ≠ 3), pderiv_X_of_ne (by decide : (1 : Fin 4) ≠ 3),
      pderiv_X_of_ne (by decide : (2 : Fin 4) ≠ 3)]; linear_combination 3 * X 3 ^ 2 * hζ₂
  have hz (p : ℕ) : InYIdealDeg 3 p (0 : PolyK) := fun _ hm ↦ by simp at hm
  have hmul_step (a b : Fin 4) (q : Fin 4 →₀ ℕ) :
      (X a * X b : PolyK) * monomial q 1 =
        monomial (q + Finsupp.single a 1 + Finsupp.single b 1) 1 := by
    rw [← pow_one (X a), ← pow_one (X b), X_pow_eq_monomial, X_pow_eq_monomial, mul_assoc,
      monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul]
    exact congrArg (monomial · 1) (Finsupp.ext fun i ↦ by simp; ac_rfl)
  generalize hmN : m 0 + m 1 = N; induction N generalizing m with
  | zero => omega
  | succ N ih =>
    have hsum := fin4_degree_eq m
    have hq_mem (r : Fin 4) (hr : 2 ≤ m r) (p₀ : ℕ)
        (hp₀ : p₀ ≤ (m - Finsupp.single r (2 : ℕ)) 0 + (m - Finsupp.single r (2 : ℕ)) 1) :
        InYIdealDeg 3 p₀ (monomial (m - Finsupp.single r (2 : ℕ)) (1 : BaseField)) :=
      inYIdealDeg_monomial (by
        have hd := fin4_degree_eq (m - Finsupp.single r (2 : ℕ))
        rcases fin4_cases r with rfl | rfl | rfl | rfl <;> simp at hd <;> omega) hp₀ 1
    by_cases hm2 : 2 ≤ m 2
    · refine ⟨C (-k.ζ₁ * i3) * monomial _ 1, 0, c3 * monomial _ 1, 0,
        inYIdealDeg_C_mul _ (hq_mem 2 hm2 2 (by simp; omega)), hz 2,
        inYIdealDeg_C_mul _ (hq_mem 2 hm2 1 (by simp; omega)), hz 1, ?_⟩
      have id2 : X 2 ^ 2 = (-C k.ζ₁ * c3) * D 0 + c3 * D 2 := by
        rw [show D 0 = 3 * (X 0 + C k.ζ₁ * X 2) ^ 2 by dsimp [D]; rw [hy]; simp, hd2]
        linear_combination C k.ζ₁ ^ 3 * X 2 ^ 2 * h3 + X 2 ^ 2 * hζ₁
      rw [monomial_split_X_pow 2 2 hm2, id2, map_mul, map_neg]; ring
    by_cases hm3 : 2 ≤ m 3
    · refine ⟨0, C (-k.ζ₂ * i3) * monomial _ 1, 0, c3 * monomial _ 1, hz 2,
        inYIdealDeg_C_mul _ (hq_mem 3 hm3 2 (by simp; omega)), hz 1,
        inYIdealDeg_C_mul _ (hq_mem 3 hm3 1 (by simp; omega)), ?_⟩
      have id3 : X 3 ^ 2 = (-C k.ζ₂ * c3) * D 1 + c3 * D 3 := by
        rw [show D 1 = 3 * (X 1 + C k.ζ₂ * X 3) ^ 2 by dsimp [D]; rw [hy]; simp, hd3]
        linear_combination C k.ζ₂ ^ 3 * X 3 ^ 2 * h3 + X 3 ^ 2 * hζ₂
      rw [monomial_split_X_pow 3 2 hm3, id3, map_mul, map_neg]; ring
    have hrec (r s : Fin 4) (ζ : BaseField) (hr : 2 ≤ m r) (hrs : r = 0 ∧ s = 2 ∨ r = 1 ∧ s = 3)
        (hid : (X r ^ 2 : PolyK) = (-C ζ ^ 2 * c3) * D s - 2 * C ζ * (X r * X s)) :
        ∃ K₀ K₁ K₂ K₃ : PolyK, InYIdealDeg 3 2 K₀ ∧ InYIdealDeg 3 2 K₁ ∧ InYIdealDeg 3 1 K₂ ∧
          InYIdealDeg 3 1 K₃ ∧ monomial m 1 = D 0 * K₀ + D 1 * K₁ + D 2 * K₂ + D 3 * K₃ := by
      obtain ⟨K₀, K₁, K₂, K₃, hK₀, hK₁, hK₂, hK₃, hm'_eq⟩ :=
        ih (m - Finsupp.single r (2 : ℕ) + Finsupp.single r 1 + Finsupp.single s 1)
          (by rw [fin4_degree_eq]; rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> omega)
          (by rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> omega)
          (by rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> omega)
      let qm : PolyK := C (-ζ ^ 2 * i3) * monomial (m - Finsupp.single r 2) 1
      have hqm : InYIdealDeg 3 1 qm := inYIdealDeg_C_mul _ (hq_mem r hr 1
        (by rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> omega))
      refine ⟨C (-2 * ζ) * K₀, C (-2 * ζ) * K₁,
        (if r = 0 then qm else 0) + C (-2 * ζ) * K₂, (if r = 1 then qm else 0) + C (-2 * ζ) * K₃,
        inYIdealDeg_C_mul _ hK₀, inYIdealDeg_C_mul _ hK₁,
        inYIdealDeg_add (by split_ifs <;> [exact hqm; exact hz 1]) (inYIdealDeg_C_mul _ hK₂),
        inYIdealDeg_add (by split_ifs <;> [exact hqm; exact hz 1]) (inYIdealDeg_C_mul _ hK₃), ?_⟩
      rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rw [monomial_split_X_pow _ 2 hr, hid, sub_mul, mul_assoc (2 * C ζ), hmul_step, hm'_eq] <;>
        simp only [qm, c3, D, ↓reduceIte, show (1 : Fin 4) ≠ 0 by decide,
          show (0 : Fin 4) ≠ 1 by decide, zero_add, map_mul, map_neg, map_pow, map_ofNat] <;> ring
    by_cases hm0 : 2 ≤ m 0
    · exact hrec 0 2 k.ζ₁ hm0 (Or.inl ⟨rfl, rfl⟩) (by
        rw [hd2]; linear_combination C k.ζ₁ ^ 3 * (X 0 ^ 2 + 2 * C k.ζ₁ * X 0 * X 2) * h3 +
          (X 0 ^ 2 + 2 * C k.ζ₁ * X 0 * X 2) * hζ₁)
    · exact hrec 1 3 k.ζ₂ (by omega) (Or.inr ⟨rfl, rfl⟩) (by
        rw [hd3]; linear_combination C k.ζ₂ ^ 3 * (X 1 ^ 2 + 2 * C k.ζ₂ * X 1 * X 3) * h3 +
          (X 1 ^ 2 + 2 * C k.ζ₂ * X 1 * X 3) * hζ₂)

/-! ### Part 4: Induction on `t`-Degree and Formal Period Vanishing -/
/-- Vanishing of all monomial coefficients of `f : SeriesRing` of `t`-degree `≤ n`. -/
def VanishesUpTo (n : ℕ) (f : SeriesRing) : Prop :=
  ∀ a : CubicExponent →₀ ℕ, a.degree ≤ n → MvPowerSeries.coeff a f = 0
/-- Definitional unfolding of `VanishesUpTo`. -/
theorem vanishesUpTo_def (n : ℕ) (f : SeriesRing) :
    VanishesUpTo n f = ∀ a : CubicExponent →₀ ℕ, a.degree ≤ n → MvPowerSeries.coeff a f = 0 := rfl
private lemma vanishesUpTo_add {n : ℕ} {f g : SeriesRing} (hf : VanishesUpTo n f)
    (hg : VanishesUpTo n g) : VanishesUpTo n (f + g) := fun a ha ↦ by simp [hf a ha, hg a ha]
private lemma vanishesUpTo_sub {n : ℕ} {f g : SeriesRing} (hf : VanishesUpTo n f)
    (hg : VanishesUpTo n g) : VanishesUpTo n (f - g) := fun a ha ↦ by simp [hf a ha, hg a ha]
private lemma vanishesUpTo_sum {ι : Type*} (s : Finset ι) {n : ℕ} (f : ι → SeriesRing)
    (h : ∀ i ∈ s, VanishesUpTo n (f i)) : VanishesUpTo n (∑ i ∈ s, f i) :=
  fun a ha ↦ by rw [map_sum]; exact Finset.sum_eq_zero fun i hi ↦ h i hi a ha
private lemma vanishesUpTo_mul_left {n : ℕ} (c : SeriesRing) {f : SeriesRing}
    (hf : VanishesUpTo n f) : VanishesUpTo n (c * f) := fun a ha ↦ by
  classical
  rw [MvPowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hpq := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hp); rw [map_add] at hpq
  rw [hf p.2 (by omega), mul_zero]
private lemma vanishesUpTo_mul_of_constantCoeff {m : ℕ} {c f : SeriesRing}
    (hc : MvPowerSeries.constantCoeff c = 0) (hf : ∀ k < m, VanishesUpTo k f) :
    VanishesUpTo m (c * f) := fun a ha ↦ by
  classical
  rw [MvPowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hpq := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hp); rw [map_add] at hpq
  by_cases hp1 : p.1 = 0; · rw [hp1, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hc, zero_mul]
  have hne : p.1.degree ≠ 0 := mt (Finsupp.degree_eq_zero_iff p.1).mp hp1
  rw [hf p.2.degree (by omega) p.2 le_rfl, mul_zero]
private lemma periodFunctional_coordEquiv_as_sum (k : FermatLineIndex) (P : PolyS) :
    periodFunctional k (coordEquivSeries k P) =
      ∑ e ∈ P.support, P.coeff e * periodFunctional k (coordEquivSeries k (monomial e 1)) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← mul_one (P.coeff e), ← C_mul_monomial, map_mul, coordEquivSeries_C, periodFunctional_C_mul,
    mul_one]
private lemma vanishesUpTo_deg5_of_deg2 (k : FermatLineIndex) {n : ℕ}
    (hQ2 : ∀ Q, InYIdealDeg 2 1 Q → VanishesUpTo n (periodFunctional k (coordEquivSeries k Q)))
    (P : PolyS) (hP : InYIdealDeg 5 2 P) :
    VanishesUpTo n (periodFunctional k (coordEquivSeries k P)) := by
  have hFt : InYIdealDeg 3 1 ((coordEquivSeries k).symm cubicSeriesPoly) := by
    obtain ⟨G₁, G₂, hG₁, hG₂, hsplit⟩ := exists_ySplit_cubicSeriesPoly k; rw [hsplit]
    exact inYIdealDeg_add
      (inYIdealDeg_mul (inYIdealDeg_X_zero_one (Or.inl rfl)) (inYIdealDeg_of_isHomogeneous hG₁))
      (inYIdealDeg_mul (inYIdealDeg_X_zero_one (Or.inr rfl)) (inYIdealDeg_of_isHomogeneous hG₂))
  have hF₀ (e : Fin 4 →₀ ℕ) :
      MvPowerSeries.constantCoeff (((coordEquivSeries k).symm cubicSeriesPoly).coeff e) =
        (yCubicZero k).coeff e := (coeff_map _ _ _).symm
  have hF0_mem : InYIdealDeg 3 1 (yCubicZero k) := fun m hm ↦
    hFt m (mem_support_iff.mpr fun h0 ↦ mem_support_iff.mp hm (by rw [← hF₀, h0, map_zero]))
  have hibp := periodFunctional_coordEquiv_pderiv_mul k; have hdec := exists_t0_decomp_deg5 k
  generalize (coordEquivSeries k).symm cubicSeriesPoly = F at hFt hF₀ hibp
  generalize yCubicZero k = F₀ at hF₀ hF0_mem hdec
  suffices hmon : ∀ m ≤ n, ∀ e : Fin 4 →₀ ℕ, e.degree = 5 → 2 ≤ e 0 + e 1 →
      VanishesUpTo m (periodFunctional k (coordEquivSeries k (monomial e 1))) by
    rw [periodFunctional_coordEquiv_as_sum]
    exact vanishesUpTo_sum P.support _ fun e he ↦
      vanishesUpTo_mul_left _ (hmon n le_rfl e (hP e he).1 (hP e he).2)
  intro m₀; induction m₀ using Nat.strong_induction_on with
  | ind m₀ ih =>
    intro hmn₀ e hdeg hp
    have hterm (r : Fin 4) (K : PolyK) (hK : InYIdealDeg 3 (1 + if r = 0 ∨ r = 1 then 1 else 0) K) :
        VanishesUpTo m₀ (periodFunctional k (coordEquivSeries k
          (MvPolynomial.map MvPowerSeries.C (pderiv r F₀ * K)))) := by
      let cHom : BaseField →+* SeriesRing := MvPowerSeries.C
      let LK := MvPolynomial.map cHom K; let Δ := pderiv r F - MvPolynomial.map cHom (pderiv r F₀)
      rw [show MvPolynomial.map cHom (pderiv r F₀ * K) = pderiv r F * LK - Δ * LK by
        dsimp only [LK, Δ]; rw [map_mul, sub_mul, sub_sub_cancel], map_sub, map_sub]
      refine vanishesUpTo_sub (by
        rw [hibp]
        exact fun a ha ↦ hQ2 _ (inYIdealDeg_pderiv r (inYIdealDeg_map _ hK)) a (ha.trans hmn₀)) ?_
      have hp' : (if r = 0 ∨ r = 1 then 0 else 1) + (if r = 0 ∨ r = 1 then 1 else 0) ≤ 1 := by
        split_ifs <;> omega
      have hΔ : InYIdealDeg 2 (if r = 0 ∨ r = 1 then 0 else 1) Δ := by
        dsimp only [Δ]; rw [sub_eq_add_neg]
        exact inYIdealDeg_add (inYIdealDeg_pderiv r (inYIdealDeg_mono hp' hFt)) fun m hm ↦
          inYIdealDeg_map cHom (inYIdealDeg_pderiv r (inYIdealDeg_mono hp' hF0_mem)) m
            (by simpa using hm)
      have hΔL := inYIdealDeg_mono (by split_ifs <;> omega : 2 ≤ _)
        (inYIdealDeg_mul hΔ (inYIdealDeg_map cHom hK))
      rw [periodFunctional_coordEquiv_as_sum]; refine vanishesUpTo_sum _ _ fun d hd ↦ ?_
      have hc0 : MvPowerSeries.constantCoeff ((Δ * LK).coeff d) = 0 := by
        classical
        rw [coeff_mul, map_sum]; refine Finset.sum_eq_zero fun x _ ↦ ?_
        rw [map_mul, show MvPowerSeries.constantCoeff (Δ.coeff x.1) = 0 by
          simp [Δ, cHom, coeff_pderiv, coeff_map, hF₀], zero_mul]
      exact vanishesUpTo_mul_of_constantCoeff hc0 fun l hl ↦
        ih l hl (by omega) d (hΔL d hd).1 (hΔL d hd).2
    obtain ⟨K₀, K₁, K₂, K₃, hK₀, hK₁, hK₂, hK₃, heq⟩ := hdec e hdeg hp
    have hm := congrArg (MvPolynomial.map (MvPowerSeries.C : BaseField →+* SeriesRing)) heq
    rw [map_monomial, map_one, map_add, map_add, map_add] at hm
    rw [hm, map_add, map_add, map_add, map_add, map_add, map_add]
    exact vanishesUpTo_add (vanishesUpTo_add (vanishesUpTo_add (hterm 0 K₀ hK₀) (hterm 1 K₁ hK₁))
      (hterm 2 K₂ hK₂)) (hterm 3 K₃ hK₃)
private lemma vanishesUpTo_mul_hom1 (k : FermatLineIndex) {n : ℕ} {f L : PolyS}
    (hf : ∀ j : Fin 4, VanishesUpTo n (periodFunctional k (f * X j))) (hL : L.IsHomogeneous 1) :
    VanishesUpTo n (periodFunctional k (f * L)) := by
  rw [← linearForm_coeffVec hL, Finset.mul_sum, map_sum]
  exact vanishesUpTo_sum Finset.univ _ fun j _ ↦ by
    rw [mul_left_comm, periodFunctional_C_mul]; exact vanishesUpTo_mul_left _ (hf j)
private lemma isHomogeneous_coordEquivSeries_both (k : FermatLineIndex) {d : ℕ} {P : PolyS}
    (hP : P.IsHomogeneous d) :
    (coordEquivSeries k P).IsHomogeneous d ∧ ((coordEquivSeries k).symm P).IsHomogeneous d := by
  have hC (c : SeriesRing) (i : Fin 4) : (C c * X i : PolyS).IsHomogeneous 1 := by
    simpa using (isHomogeneous_C (Fin 4) c).mul (isHomogeneous_X _ i)
  have hY (r : Fin 4) : (toYVar k r).IsHomogeneous 1 := by
    fin_cases r <;> [exact isHomogeneous_f₁Series k; exact isHomogeneous_f₂Series k;
      exact isHomogeneous_X _ _; exact isHomogeneous_X _ _]
  have hX (s : Fin 4) : (toXVar k s).IsHomogeneous 1 := by
    rcases fin4_coords_cases k s with rfl | rfl | rfl | rfl <;> simp only [toXVar_eq,
      perm_symm_zero, perm_symm_mCoord, perm_symm_nCoord, perm_symm_lCoord] <;>
      [exact ((isHomogeneous_X _ 0).add (hC _ 2)).add (hC _ 3); exact isHomogeneous_X _ 2;
       exact ((isHomogeneous_X _ 1).add (hC _ 2)).add (hC _ 3); exact isHomogeneous_X _ 3]
  exact ⟨by change (aeval (toYVar k) P).IsHomogeneous d; simpa [one_mul] using hP.aeval _ hY,
    by change (aeval (toXVar k) P).IsHomogeneous d; simpa [one_mul] using hP.aeval _ hX⟩
private lemma vanishesUpTo_deg2_of_toYVar (k : FermatLineIndex) {n : ℕ}
    (hf : ∀ r : Fin 4, r = 0 ∨ r = 1 → ∀ j : Fin 4,
      VanishesUpTo n (periodFunctional k (toYVar k r * X j)))
    {Q : PolyS} (hQ : InYIdealDeg 2 1 Q) :
    VanishesUpTo n (periodFunctional k (coordEquivSeries k Q)) := by
  rw [periodFunctional_coordEquiv_as_sum]
  refine vanishesUpTo_sum Q.support _ fun e he ↦ vanishesUpTo_mul_left _ ?_
  obtain ⟨hdeg, hp⟩ := hQ e he
  generalize hr_def : (if 1 ≤ e 0 then (0 : Fin 4) else 1) = r
  have hr : r = 0 ∨ r = 1 := by subst hr_def; split_ifs <;> simp
  have her : 1 ≤ e r := by subst hr_def; split_ifs <;> omega
  have hq1 : (monomial (e - Finsupp.single r 1) (1 : SeriesRing)).IsHomogeneous 1 :=
    isHomogeneous_monomial 1 (by
      have h1 := fin4_degree_eq e; have h2 := fin4_degree_eq (e - Finsupp.single r 1)
      rcases hr with rfl | rfl <;> simp at h2 <;> omega)
  rw [monomial_split_X_pow r 1 her, pow_one, map_mul, coordEquivSeries_X]
  exact vanishesUpTo_mul_hom1 k (hf r hr) (isHomogeneous_coordEquivSeries_both k hq1).1
private lemma vanishesUpTo_zero_toYVar (k : FermatLineIndex) (r : Fin 4) (hr : r = 0 ∨ r = 1)
    (j : Fin 4) : VanishesUpTo 0 (periodFunctional k (toYVar k r * X j)) := fun a ha ↦ by
  rw [(Finsupp.degree_eq_zero_iff a).mp (Nat.eq_zero_of_le_zero ha),
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hp0 (i s : Fin 4) : MvPowerSeries.constantCoeff (pSeries k i s) = pCoeff k i s 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_pSeries]
  have hc (c : SeriesRing) (i : Fin 4) :
      MvPowerSeries.constantCoeff (periodFunctional k (C c * X i * X j)) =
        MvPowerSeries.constantCoeff c * pCoeff k i j 0 := by
    rw [mul_assoc, periodFunctional_C_mul, periodFunctional_X_mul_X, map_mul, hp0]
  rcases hr with rfl | rfl <;> [rw [toYVar_zero, f₁Series_eq]; rw [toYVar_one, f₂Series_eq]] <;> (
    rw [sub_mul, sub_mul, map_sub, map_sub, map_sub, map_sub, periodFunctional_X_mul_X, hp0, hc, hc]
    simp only [map_add, MvPowerSeries.constantCoeff_C, constantCoeff_henselParam, add_zero,
      zero_mul, sub_zero]
    rcases fin4_coords_cases k j with rfl | rfl | rfl | rfl <;> simp [pCoeff_zero] <;> ring)
private lemma pderiv_fSeries (k : FermatLineIndex) :
    pderiv 0 (f₁Series k) = 1 ∧ pderiv 0 (f₂Series k) = 0 ∧
      pderiv k.nCoord (f₁Series k) = 0 ∧ pderiv k.nCoord (f₂Series k) = 1 :=
  ⟨by simp [f₁Series_eq], by simp [f₂Series_eq], by simp [f₁Series_eq], by simp [f₂Series_eq]⟩
private lemma gSeries_eq_pderiv_sub (k : FermatLineIndex) :
    (g₁Series k = pderiv 0 cubicSeriesPoly - f₁Series k * pderiv 0 (g₁Series k) -
      f₂Series k * pderiv 0 (g₂Series k)) ∧
    (g₂Series k = pderiv k.nCoord cubicSeriesPoly - f₁Series k * pderiv k.nCoord (g₁Series k) -
      f₂Series k * pderiv k.nCoord (g₂Series k)) := by
  obtain ⟨hp01, hp02, hpn1, hpn2⟩ := pderiv_fSeries k
  have h0 := congrArg (pderiv 0) (cubicSeriesPoly_eq_line_split k)
  have hn := congrArg (pderiv k.nCoord) (cubicSeriesPoly_eq_line_split k)
  rw [map_add, pderiv_mul, pderiv_mul, hp01, hp02] at h0
  rw [map_add, pderiv_mul, pderiv_mul, hpn1, hpn2] at hn
  generalize pderiv 0 cubicSeriesPoly = F₀ at h0 ⊢
  generalize pderiv k.nCoord cubicSeriesPoly = Fₙ at hn ⊢
  exact ⟨by linear_combination -h0, by linear_combination -hn⟩
private lemma vanishesUpTo_pderiv_toYVar_step (k : FermatLineIndex) {n : ℕ}
    (hf : ∀ r : Fin 4, r = 0 ∨ r = 1 → ∀ j : Fin 4,
      VanishesUpTo n (periodFunctional k (toYVar k r * X j)))
    (α : CubicExponent) (j r : Fin 4) (hr : r = 0 ∨ r = 1) :
    VanishesUpTo n (MvPowerSeries.pderiv α (periodFunctional k (toYVar k r * X j))) := by
  have hquad {M : PolyS} (hM : M.IsHomogeneous 3) (r₂ : Fin 4) (hr₂ : r₂ = 0 ∨ r₂ = 1) :
      VanishesUpTo n (periodFunctional k (toYVar k r * toYVar k r₂ * M)) := by
    have h := vanishesUpTo_deg5_of_deg2 k (fun _ ↦ vanishesUpTo_deg2_of_toYVar k hf)
      (X r * X r₂ * (coordEquivSeries k).symm M)
      (inYIdealDeg_mul (inYIdealDeg_mul (inYIdealDeg_X_zero_one hr) (inYIdealDeg_X_zero_one hr₂))
        (inYIdealDeg_of_isHomogeneous (isHomogeneous_coordEquivSeries_both k hM).2))
    simpa [coordEquivSeries_X, AlgEquiv.apply_symm_apply] using h
  have ht_hom {d : ℕ} {P : PolyS} (hP : P.IsHomogeneous d) : (polyTDeriv α P).IsHomogeneous d :=
    fun m hm ↦ hP fun h0 ↦ hm (by rw [coeff_polyTDeriv, h0, map_zero])
  obtain ⟨hg1_eq, hg2_eq⟩ := gSeries_eq_pderiv_sub k
  obtain ⟨hp01, hp02, hpn1, hpn2⟩ := pderiv_fSeries k
  let v₀ := -polyTDeriv α (f₁Series k); let v₁ := -polyTDeriv α (f₂Series k)
  have hv₀_hom : v₀.IsHomogeneous 1 := (ht_hom (isHomogeneous_f₁Series k)).neg
  have hv₁_hom : v₁.IsHomogeneous 1 := (ht_hom (isHomogeneous_f₂Series k)).neg
  let B (g : PolyS) := v₀ * pderiv 0 g + v₁ * pderiv k.nCoord g + polyTDeriv α g
  have hBX {g : PolyS} (hg : g.IsHomogeneous 2) : (B g * X j).IsHomogeneous 3 :=
    (((hv₀_hom.mul hg.pderiv).add (hv₁_hom.mul hg.pderiv)).add (ht_hom hg)).mul
      (isHomogeneous_X SeriesRing j)
  have hxα : monomial (Finsupp.equivFunOnFinite.symm α.1) (1 : SeriesRing) =
      pderiv 0 cubicSeriesPoly * v₀ + pderiv k.nCoord cubicSeriesPoly * v₁ -
        f₁Series k * B (g₁Series k) - f₂Series k * B (g₂Series k) := by
    have ht := polyTDeriv_cubicSeriesPoly α
    rw [cubicSeriesPoly_eq_line_split k, map_add, polyTDeriv_mul, polyTDeriv_mul] at ht
    dsimp only [v₀, v₁, B] at ht ⊢
    generalize pderiv 0 cubicSeriesPoly = F₀ at hg1_eq ⊢
    generalize pderiv k.nCoord cubicSeriesPoly = Fₙ at hg2_eq ⊢
    linear_combination ht + v₀ * hg1_eq + v₁ * hg2_eq
  have hL_rem : (v₀ * pderiv 0 (X j) + v₁ * pderiv k.nCoord (X j)).IsHomogeneous 1 :=
    (hv₀_hom.mul (isHomogeneous_X SeriesRing j).pderiv).add
      (hv₁_hom.mul (isHomogeneous_X SeriesRing j).pderiv)
  have hcancel : polyTDeriv α (toYVar k r) * X j + pderiv 0 (v₀ * toYVar k r * X j) +
      pderiv k.nCoord (v₁ * toYVar k r * X j) =
      toYVar k r * (v₀ * pderiv 0 (X j) + v₁ * pderiv k.nCoord (X j)) := by
    have hp0_v₀ : pderiv 0 v₀ = 0 := by simp [v₀, f₁Series_eq, map_sub, polyTDeriv_mul]
    have hpn_v₁ : pderiv k.nCoord v₁ = 0 := by simp [v₁, f₂Series_eq, map_sub, polyTDeriv_mul]
    rcases hr with rfl | rfl <;>
      simp only [toYVar_zero, toYVar_one, pderiv_mul, hp0_v₀, hpn_v₁, hp01, hp02, hpn1, hpn2] <;>
      dsimp [v₀, v₁] <;> ring
  let fr := toYVar k r; let F₀ := pderiv 0 cubicSeriesPoly
  let Fₙ := pderiv k.nCoord cubicSeriesPoly
  rw [pderiv_periodFunctional, polyTDeriv_mul, polyTDeriv_X, mul_zero, add_zero, hxα,
    show polyTDeriv α fr * X j +
        (F₀ * v₀ + Fₙ * v₁ - f₁Series k * B (g₁Series k) - f₂Series k * B (g₂Series k)) *
          (fr * X j) = polyTDeriv α fr * X j + F₀ * (v₀ * fr * X j) + Fₙ * (v₁ * fr * X j) -
          (fr * toYVar k 0 * (B (g₁Series k) * X j) + fr * toYVar k 1 * (B (g₂Series k) * X j)) by
      change _ = _ - (fr * f₁Series k * _ + fr * f₂Series k * _)
      generalize F₀ = a, Fₙ = b; ring,
    map_sub, map_add, map_add, periodFunctional_pderiv_cubicSeries_mul,
    periodFunctional_pderiv_cubicSeries_mul, ← map_add, ← map_add, hcancel, map_add]
  exact vanishesUpTo_sub (vanishesUpTo_mul_hom1 k (hf r hr) hL_rem)
    (vanishesUpTo_add (hquad (hBX (isHomogeneous_g₁Series k)) 0 (Or.inl rfl))
      (hquad (hBX (isHomogeneous_g₂Series k)) 1 (Or.inr rfl)))
private lemma vanishesUpTo_succ_of_pderiv {n : ℕ} {φ : SeriesRing}
    (hn : VanishesUpTo n φ) (hp : ∀ α : CubicExponent, VanishesUpTo n (MvPowerSeries.pderiv α φ)) :
    VanishesUpTo (n + 1) φ := fun a ha ↦ by
  by_cases hle : a.degree ≤ n; · exact hn a hle
  obtain ⟨α, hα⟩ := Finsupp.ne_iff.mp (show a ≠ 0 from fun h0 ↦ by simp [h0] at hle)
  have hba : a - Finsupp.single α (1 : ℕ) + Finsupp.single α 1 = a :=
    tsub_add_cancel_of_le fun β ↦ by
      by_cases hβα : β = α; · subst hβα; simp at hα ⊢; omega
      · simp [Finsupp.single_eq_of_ne hβα]
  have hd := congrArg Finsupp.degree hba; rw [map_add, Finsupp.degree_single] at hd
  have h0 := hp α (a - Finsupp.single α (1 : ℕ)) (by omega)
  rw [MvPowerSeries.coeff_pderiv, hba] at h0
  exact (mul_eq_zero.mp h0).resolve_right
    (by exact_mod_cast Nat.succ_ne_zero ((a - Finsupp.single α (1 : ℕ)) α))
private lemma vanishesUpTo_all_toYVar (k : FermatLineIndex) :
    ∀ (n : ℕ) (r : Fin 4), r = 0 ∨ r = 1 → ∀ j : Fin 4,
      VanishesUpTo n (periodFunctional k (toYVar k r * X j))
  | 0, r, hr, j => vanishesUpTo_zero_toYVar k r hr j
  | n + 1, r, hr, j => vanishesUpTo_succ_of_pderiv (vanishesUpTo_all_toYVar k n r hr j)
      fun α ↦ vanishesUpTo_pderiv_toYVar_step k (vanishesUpTo_all_toYVar k n) α j r hr

/-- `periodFunctional k` annihilates `f₁Series k * X j` for every `j : Fin 4`. -/
theorem periodFunctional_f₁Series_mul_X (k : FermatLineIndex) (j : Fin 4) :
    periodFunctional k (f₁Series k * X j) = 0 := by
  ext a; exact vanishesUpTo_all_toYVar k a.degree 0 (Or.inl rfl) j a le_rfl
/-- `periodFunctional k` annihilates `f₂Series k * X j` for every `j : Fin 4`. -/
theorem periodFunctional_f₂Series_mul_X (k : FermatLineIndex) (j : Fin 4) :
    periodFunctional k (f₂Series k * X j) = 0 := by
  ext a; exact vanishesUpTo_all_toYVar k a.degree 1 (Or.inr rfl) j a le_rfl
private lemma periodFunctional_of_eq_pderiv_sub (k : FermatLineIndex) {g : PolyS} (s : Fin 4)
    (hg : g = pderiv s cubicSeriesPoly - f₁Series k * pderiv s (g₁Series k) -
      f₂Series k * pderiv s (g₂Series k)) : periodFunctional k g = 0 := by
  have hmul {f L : PolyS} (hf : ∀ j, periodFunctional k (f * X j) = 0) (hL : L.IsHomogeneous 1) :
      periodFunctional k (f * L) = 0 := by
    rw [← linearForm_coeffVec hL, Finset.mul_sum, map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [mul_left_comm, periodFunctional_C_mul, hf, mul_zero]
  rw [hg, map_sub, map_sub, periodFunctional_pderiv_cubicSeries,
    hmul (periodFunctional_f₁Series_mul_X k) (isHomogeneous_g₁Series k).pderiv,
    hmul (periodFunctional_f₂Series_mul_X k) (isHomogeneous_g₂Series k).pderiv, sub_zero, sub_zero]
/-- `periodFunctional k` annihilates the first quadratic cofactor `g₁Series k`. -/
theorem periodFunctional_g₁Series (k : FermatLineIndex) : periodFunctional k (g₁Series k) = 0 :=
  periodFunctional_of_eq_pderiv_sub k 0 (gSeries_eq_pderiv_sub k).1
/-- `periodFunctional k` annihilates the second quadratic cofactor `g₂Series k`. -/
theorem periodFunctional_g₂Series (k : FermatLineIndex) : periodFunctional k (g₂Series k) = 0 :=
  periodFunctional_of_eq_pderiv_sub k k.nCoord (gSeries_eq_pderiv_sub k).2

/-! ### Part 5: Formal Cramer Kernel and Formal Line Containment -/
/-- First formal Cramer minor kernel vector of `periodSeriesMatrix k`. -/
noncomputable def cramerVec₁ (k : FermatLineIndex) : Fin 4 → SeriesRing :=
  (periodSeriesMatrix k).minorKernelVecFst 0 k.nCoord k.mCoord
/-- Second formal Cramer minor kernel vector of `periodSeriesMatrix k`. -/
noncomputable def cramerVec₂ (k : FermatLineIndex) : Fin 4 → SeriesRing :=
  (periodSeriesMatrix k).minorKernelVecSnd 0 k.nCoord k.lCoord
/-- Definitional unfolding of `cramerVec₁`. -/
theorem cramerVec₁_def (k : FermatLineIndex) :
    cramerVec₁ k = (periodSeriesMatrix k).minorKernelVecFst 0 k.nCoord k.mCoord := rfl
/-- Definitional unfolding of `cramerVec₂`. -/
theorem cramerVec₂_def (k : FermatLineIndex) :
    cramerVec₂ k = (periodSeriesMatrix k).minorKernelVecSnd 0 k.nCoord k.lCoord := rfl
@[simp] private lemma minorTwoByTwo_periodSeriesMatrix (k : FermatLineIndex) (i₁ i₂ j₁ j₂ : Fin 4) :
    (periodSeriesMatrix k).minorTwoByTwo i₁ i₂ j₁ j₂ = cSeries k i₁ i₂ j₁ j₂ := rfl
private lemma mulVec_periodSeriesMatrix_apply (k : FermatLineIndex) (v : Fin 4 → SeriesRing)
    (i : Fin 4) : ((periodSeriesMatrix k).mulVec v) i = pSeries k i 0 * v 0 +
      pSeries k i k.mCoord * v k.mCoord + pSeries k i k.nCoord * v k.nCoord +
      pSeries k i k.lCoord * v k.lCoord := sum_fin4_perm k fun s ↦ pSeries k i s * v s
private lemma eq_zero_of_isUnit_mul {R : Type*} [MonoidWithZero R] {c x : R} (hc : IsUnit c)
    (h : c * x = 0) : x = 0 := by
  rcases hc with ⟨u, rfl⟩; simpa [← mul_assoc] using congrArg (fun y : R ↦ (↑u⁻¹ : R) * y) h
private lemma zero_of_rows_zero_nCoord (k : FermatLineIndex) {a b : Fin 4}
    (hu : IsUnit (cSeries k 0 k.nCoord a b)) {x y : SeriesRing}
    (h0 : pSeries k 0 a * x + pSeries k 0 b * y = 0)
    (hn : pSeries k k.nCoord a * x + pSeries k k.nCoord b * y = 0) : x = 0 ∧ y = 0 :=
  ⟨eq_zero_of_isUnit_mul hu
      (by rw [cSeries_def]; linear_combination pSeries k k.nCoord b * h0 - pSeries k 0 b * hn),
   eq_zero_of_isUnit_mul hu
      (by rw [cSeries_def]; linear_combination pSeries k 0 a * hn - pSeries k k.nCoord a * h0)⟩
private lemma coeff_f₁_single (k : FermatLineIndex) (s : Fin 4) :
    (f₁Series k).coeff (Finsupp.single s 1) = (if 0 = s then 1 else 0) -
      (if k.mCoord = s then MvPowerSeries.C k.ζ₁ + henselParam k 0 else 0) -
      (if k.lCoord = s then henselParam k 1 else 0) := by
  rw [← coeffVec_apply, f₁Series_eq]; simp only [map_sub, ← smul_eq_C_mul, map_smul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, coeffVec_X, mul_ite, mul_one, mul_zero]
private lemma coeff_f₂_single (k : FermatLineIndex) (s : Fin 4) :
    (f₂Series k).coeff (Finsupp.single s 1) = (if k.nCoord = s then 1 else 0) -
      (if k.mCoord = s then henselParam k 2 else 0) -
      (if k.lCoord = s then MvPowerSeries.C k.ζ₂ + henselParam k 3 else 0) := by
  rw [← coeffVec_apply, f₂Series_eq]; simp only [map_sub, ← smul_eq_C_mul, map_smul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, coeffVec_X, mul_ite, mul_one, mul_zero]
private lemma mulVec_coeffVec_eq_zero_of_hom1 (k : FermatLineIndex) {f : PolyS}
    (hf : f.IsHomogeneous 1) (hvan : ∀ i : Fin 4, periodFunctional k (f * X i) = 0) :
    (periodSeriesMatrix k).mulVec (coeffVec f) = 0 := by
  funext i; rw [Pi.zero_apply]; change ∑ j : Fin 4, pSeries k i j * coeffVec f j = 0
  have h := hvan i; rw [mul_comm, ← linearForm_coeffVec hf, Finset.mul_sum, map_sum] at h
  rw [← h]; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [mul_left_comm, periodFunctional_C_mul, periodFunctional_X_mul_X, mul_comm]
/-- `MvPolynomial.coeffVec (f₁Series k)` lies in the kernel of `periodSeriesMatrix k`. -/
theorem periodSeriesMatrix_mulVec_coeffVec_f₁Series (k : FermatLineIndex) :
    (periodSeriesMatrix k).mulVec (coeffVec (f₁Series k)) = 0 :=
  mulVec_coeffVec_eq_zero_of_hom1 k (isHomogeneous_f₁Series k) (periodFunctional_f₁Series_mul_X k)
/-- `MvPolynomial.coeffVec (f₂Series k)` lies in the kernel of `periodSeriesMatrix k`. -/
theorem periodSeriesMatrix_mulVec_coeffVec_f₂Series (k : FermatLineIndex) :
    (periodSeriesMatrix k).mulVec (coeffVec (f₂Series k)) = 0 :=
  mulVec_coeffVec_eq_zero_of_hom1 k (isHomogeneous_f₂Series k) (periodFunctional_f₂Series_mul_X k)
private lemma eq_comb_coeffVec_of_rows_zero_nCoord (k : FermatLineIndex) {v : Fin 4 → SeriesRing}
    (h0 : ((periodSeriesMatrix k).mulVec v) 0 = 0)
    (hn : ((periodSeriesMatrix k).mulVec v) k.nCoord = 0) :
    v = v 0 • coeffVec (f₁Series k) + v k.nCoord • coeffVec (f₂Series k) := by
  have hcross : IsUnit (cSeries k 0 k.nCoord k.mCoord k.lCoord) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, cSeries_def, map_sub, map_mul,
      map_mul]
    simp [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_pSeries, pCoeff_zero,
      k.ζ₁_ne_zero, k.ζ₂_ne_zero]
  let d := v - (v 0 • coeffVec (f₁Series k) + v k.nCoord • coeffVec (f₂Series k))
  have hd0 : d 0 = 0 := by simp [d, coeff_f₁_single, coeff_f₂_single]
  have hdn : d k.nCoord = 0 := by simp [d, coeff_f₁_single, coeff_f₂_single]
  have hAd (i : Fin 4) (hi : ((periodSeriesMatrix k).mulVec v) i = 0) :
      pSeries k i k.mCoord * d k.mCoord + pSeries k i k.lCoord * d k.lCoord = 0 := by
    have hdi : ((periodSeriesMatrix k).mulVec d) i = 0 := by
      simp [d, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, hi,
        periodSeriesMatrix_mulVec_coeffVec_f₁Series, periodSeriesMatrix_mulVec_coeffVec_f₂Series]
    rw [mulVec_periodSeriesMatrix_apply] at hdi; simpa [hd0, hdn] using hdi
  obtain ⟨hdm, hdl⟩ := zero_of_rows_zero_nCoord k hcross (hAd 0 h0) (hAd k.nCoord hn)
  exact sub_eq_zero.mp (funext fun s ↦ by
    rcases fin4_coords_cases k s with rfl | rfl | rfl | rfl <;> assumption)
/-- Explicit expansion of `cramerVec₁ k` in `(coeffVec f₁Series, coeffVec f₂Series)`. -/
theorem cramerVec₁_eq_linear_comb (k : FermatLineIndex) :
    cramerVec₁ k = cSeries k 0 k.nCoord k.mCoord k.nCoord • coeffVec (f₁Series k) +
      cSeries k 0 k.nCoord 0 k.mCoord • coeffVec (f₂Series k) := by
  have heq := eq_comb_coeffVec_of_rows_zero_nCoord k (v := cramerVec₁ k)
    (by rw [mulVec_periodSeriesMatrix_apply]; simp [cramerVec₁_def, cSeries_def]; ring)
    (by rw [mulVec_periodSeriesMatrix_apply]; simp [cramerVec₁_def, cSeries_def]; ring)
  simpa [cramerVec₁_def] using heq
/-- Explicit expansion of `cramerVec₂ k` in `(coeffVec f₁Series, coeffVec f₂Series)`. -/
theorem cramerVec₂_eq_linear_comb (k : FermatLineIndex) :
    cramerVec₂ k = cSeries k 0 k.nCoord k.nCoord k.lCoord • coeffVec (f₁Series k) -
      cSeries k 0 k.nCoord 0 k.lCoord • coeffVec (f₂Series k) := by
  have h2 := Matrix.minorKernelVecSnd_def (periodSeriesMatrix k) 0 k.nCoord k.lCoord
  have heq := eq_comb_coeffVec_of_rows_zero_nCoord k (v := cramerVec₂ k)
    (by rw [mulVec_periodSeriesMatrix_apply]; simp [cramerVec₂_def, h2, cSeries_def]; ring)
    (by rw [mulVec_periodSeriesMatrix_apply]; simp [cramerVec₂_def, h2, cSeries_def]; ring)
  simpa [cramerVec₂_def, h2, sub_eq_add_neg] using heq
/-- `cramerVec₁ k` lies in the kernel of `periodSeriesMatrix k` over `SeriesRing`. -/
theorem periodSeriesMatrix_mulVec_cramerVec₁ (k : FermatLineIndex) :
    (periodSeriesMatrix k).mulVec (cramerVec₁ k) = 0 := by
  simp [cramerVec₁_eq_linear_comb, Matrix.mulVec_add, Matrix.mulVec_smul,
    periodSeriesMatrix_mulVec_coeffVec_f₁Series, periodSeriesMatrix_mulVec_coeffVec_f₂Series]
/-- `cramerVec₂ k` lies in the kernel of `periodSeriesMatrix k` over `SeriesRing`. -/
theorem periodSeriesMatrix_mulVec_cramerVec₂ (k : FermatLineIndex) :
    (periodSeriesMatrix k).mulVec (cramerVec₂ k) = 0 := by
  simp [cramerVec₂_eq_linear_comb, Matrix.mulVec_sub, Matrix.mulVec_smul,
    periodSeriesMatrix_mulVec_coeffVec_f₁Series, periodSeriesMatrix_mulVec_coeffVec_f₂Series]
private lemma cSeries_key_smul_eq_cramer_comb (k : FermatLineIndex) {v : Fin 4 → SeriesRing}
    (hv : (periodSeriesMatrix k).mulVec v = 0) {a b : SeriesRing}
    (hm : v k.mCoord = -a) (hl : v k.lCoord = -b) :
    cSeries k 0 k.nCoord 0 k.nCoord • v = a • cramerVec₁ k - b • cramerVec₂ k := by
  let d := cSeries k 0 k.nCoord 0 k.nCoord • v - (a • cramerVec₁ k - b • cramerVec₂ k)
  have h2 := Matrix.minorKernelVecSnd_def (periodSeriesMatrix k) 0 k.nCoord k.lCoord
  have hdm : d k.mCoord = 0 := by simp [d, hm, cramerVec₁_def, cramerVec₂_def, h2]; ring
  have hdl : d k.lCoord = 0 := by simp [d, hl, cramerVec₁_def, cramerVec₂_def, h2]; ring
  have hAd (i : Fin 4) : pSeries k i 0 * d 0 + pSeries k i k.nCoord * d k.nCoord = 0 := by
    have hdi : ((periodSeriesMatrix k).mulVec d) i = 0 := by
      simp [d, Matrix.mulVec_sub, Matrix.mulVec_smul, hv, periodSeriesMatrix_mulVec_cramerVec₁,
        periodSeriesMatrix_mulVec_cramerVec₂]
    rw [mulVec_periodSeriesMatrix_apply] at hdi; simpa [hdm, hdl] using hdi
  obtain ⟨hd0, hdn⟩ := zero_of_rows_zero_nCoord k (isUnit_cSeries_key k) (hAd 0) (hAd k.nCoord)
  exact sub_eq_zero.mp (funext fun s ↦ by
    rcases fin4_coords_cases k s with rfl | rfl | rfl | rfl <;> assumption)
/-- Inverse transition expressing `cSeries k 0 k.nCoord 0 k.nCoord • coeffVec (f₁Series k)` in
terms of `cramerVec₁ k` and `cramerVec₂ k`. -/
theorem cSeries_key_smul_coeffVec_f₁Series (k : FermatLineIndex) :
    cSeries k 0 k.nCoord 0 k.nCoord • coeffVec (f₁Series k) =
      (MvPowerSeries.C k.ζ₁ + henselParam k 0) • cramerVec₁ k - henselParam k 1 • cramerVec₂ k :=
  cSeries_key_smul_eq_cramer_comb k (periodSeriesMatrix_mulVec_coeffVec_f₁Series k)
    (by simp [coeff_f₁_single]) (by simp [coeff_f₁_single])
/-- Inverse transition expressing `cSeries k 0 k.nCoord 0 k.nCoord • coeffVec (f₂Series k)` in
terms of `cramerVec₁ k` and `cramerVec₂ k`. -/
theorem cSeries_key_smul_coeffVec_f₂Series (k : FermatLineIndex) :
    cSeries k 0 k.nCoord 0 k.nCoord • coeffVec (f₂Series k) =
      henselParam k 2 • cramerVec₁ k - (MvPowerSeries.C k.ζ₂ + henselParam k 3) • cramerVec₂ k :=
  cSeries_key_smul_eq_cramer_comb k (periodSeriesMatrix_mulVec_coeffVec_f₂Series k)
    (by simp [coeff_f₂_single]) (by simp [coeff_f₂_single])
/-- Formal Cramer parametrization sending homogeneous coordinates `(X₀, X₁)` to the deformed line
cut out by `cramerVec₁ k` and `cramerVec₂ k`. -/
noncomputable def cramerLineParam (k : FermatLineIndex) (s : Fin 4) :
    MvPolynomial (Fin 2) SeriesRing :=
  match k.perm.symm s with
  | 0 => C (cSeries k 0 k.nCoord 0 k.nCoord) * X 0
  | 1 => C (cSeries k 0 k.nCoord k.mCoord k.nCoord) * X 0 +
      C (cSeries k 0 k.nCoord 0 k.mCoord) * X 1
  | 2 => C (cSeries k 0 k.nCoord 0 k.nCoord) * X 1
  | 3 => C (-cSeries k 0 k.nCoord k.nCoord k.lCoord) * X 0 +
      C (cSeries k 0 k.nCoord 0 k.lCoord) * X 1
/-- Formula for `cramerLineParam k 0`. -/
theorem cramerLineParam_zero (k : FermatLineIndex) :
    cramerLineParam k 0 = C (cSeries k 0 k.nCoord 0 k.nCoord) * X 0 := by simp [cramerLineParam]
/-- Formula for `cramerLineParam k k.mCoord`. -/
theorem cramerLineParam_mCoord (k : FermatLineIndex) :
    cramerLineParam k k.mCoord = C (cSeries k 0 k.nCoord k.mCoord k.nCoord) * X 0 +
      C (cSeries k 0 k.nCoord 0 k.mCoord) * X 1 := by simp [cramerLineParam]
/-- Formula for `cramerLineParam k k.nCoord`. -/
theorem cramerLineParam_nCoord (k : FermatLineIndex) :
    cramerLineParam k k.nCoord = C (cSeries k 0 k.nCoord 0 k.nCoord) * X 1 := by
  simp [cramerLineParam]
/-- Formula for `cramerLineParam k k.lCoord`. -/
theorem cramerLineParam_lCoord (k : FermatLineIndex) :
    cramerLineParam k k.lCoord = C (-cSeries k 0 k.nCoord k.nCoord k.lCoord) * X 0 +
      C (cSeries k 0 k.nCoord 0 k.lCoord) * X 1 := by simp [cramerLineParam]
/-- Formal line containment: `cubicSeriesPoly` vanishes identically along `cramerLineParam k`. -/
theorem aeval_cramerLineParam_cubicSeriesPoly (k : FermatLineIndex) :
    aeval (cramerLineParam k) cubicSeriesPoly = 0 := by
  have hc1 : aeval (cramerLineParam k) (∑ s : Fin 4, C (cramerVec₁ k s) * X s) = 0 := by
    rw [sum_fin4_perm k fun s ↦ C (cramerVec₁ k s) * X s]
    simp [cramerVec₁_def, cramerLineParam_zero, cramerLineParam_mCoord, cramerLineParam_nCoord]
    ring
  have hc2 : aeval (cramerLineParam k) (∑ s : Fin 4, C (cramerVec₂ k s) * X s) = 0 := by
    rw [sum_fin4_perm k fun s ↦ C (cramerVec₂ k s) * X s]
    simp [cramerVec₂_def, Matrix.minorKernelVecSnd_def, cramerLineParam_zero,
      cramerLineParam_nCoord, cramerLineParam_lCoord]; ring
  have hf_zero {f : PolyS} (hf : f.IsHomogeneous 1) {a b : SeriesRing}
      (hab : cSeries k 0 k.nCoord 0 k.nCoord • coeffVec f = a • cramerVec₁ k - b • cramerVec₂ k) :
      aeval (cramerLineParam k) f = 0 := by
    have hpoly : C (cSeries k 0 k.nCoord 0 k.nCoord) * f =
        C a * (∑ s : Fin 4, C (cramerVec₁ k s) * X s) -
          C b * (∑ s : Fin 4, C (cramerVec₂ k s) * X s) := by
      conv_lhs => rw [← linearForm_coeffVec hf]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hs : cSeries k 0 k.nCoord 0 k.nCoord * coeffVec f s =
          a * cramerVec₁ k s - b * cramerVec₂ k s := congrFun hab s
      rw [← mul_assoc, ← C_mul, hs, map_sub, map_mul, map_mul]; ring
    have hev := congrArg (aeval (cramerLineParam k)) hpoly
    simp only [map_mul, aeval_C, algebraMap_eq, map_sub, hc1, hc2, mul_zero, sub_zero] at hev
    exact eq_zero_of_isUnit_mul ((isUnit_cSeries_key k).map C) hev
  rw [cubicSeriesPoly_eq_line_split k, map_add, map_mul, map_mul,
    hf_zero (isHomogeneous_f₁Series k) (cSeries_key_smul_coeffVec_f₁Series k),
    hf_zero (isHomogeneous_f₂Series k) (cSeries_key_smul_coeffVec_f₂Series k),
    zero_mul, zero_mul, add_zero]
end Papers.arxiv_2210_13947
