module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doowon Koh, "Restriction estimates for the
   flat disks over finite fields", arXiv:2208.07784, https://arxiv.org/abs/2208.07784, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126714. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FiniteFieldRestriction.FlatDiskConjecture
public import PaperLib.FieldTheory.Finite.QuadraticInvolution

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Positivity

/-!
# Definitions, Surface Measure, Characters, and Standard Gauss Sums (`arXiv:2208.07784`)

Foundational definitions, surface measure, discrete Fourier analysis, characters, and standard
Gauss sums for the finite-field flat disk $\mathcal{F} \subseteq F^{2d}$.

## Main declarations

- Flat disk & Fourier operators: `flatDisk`, `flatDiskCoordEquiv`, `flatDiskMeasure`,
  `flatDiskSurfaceDensity_integral`, `flatDiskExt`, `ffDFT`, `ffConv`, `flatDiskRStar`,
  `flatDiskR`, and `flatDiskRStar_eq_flatDiskR`.
- Paper notation: `deltaZero`, `coordNormSq`, and `indicatorC`.
- Characters & Gauss sums: `canonicalAddChar`, `quadChar`,
  `quadChar_neg_one_eq_neg_one_iff_mod_four`, `quadChar_neg_one_eq_one_iff_mod_four`,
  `addChar_orthog_sum`, `quadChar_orthog_sum`, `stdGaussSum`, `stdGaussSum_sq`, and
  `sum_addChar_quad_complete_sq`.
- Concrete witnesses over `ZMod 3`: `card_flatDisk_zmod3`, `mem_flatDisk_zmod3_witness`,
  `notMem_flatDisk_zmod3_witness`, `stdGaussSum_sq_zmod3`, and
  `sum_addChar_quad_complete_sq_zmod3`.

## Source correspondence

From Doowon Koh, *Restriction estimates for the flat disks over finite fields*
(`arXiv:2208.07784v1`, `main.tex`):

- Sec. 1 (`\eqref{DefFlat}`, `\eqref{defFeq}`, $d\sigma$, `\eqref{Duality}`): `flatDisk`,
  `mem_flatDisk_iff`, `flatDiskMeasure`, `flatDiskSurfaceDensity_integral`, `flatDiskExt`,
  `ffDFT`, `ffConv`, `flatDiskRStar`, `flatDiskR`, `flatDiskRStar_eq_flatDiskR`.
- Notation (`main.tex`, `L235-247`): `deltaZero`, `coordNormSq`, `indicatorC`.
- Sec. 2.2 (`Definition \ref{def1}`, `Lemma \ref{SGa}`, `\eqref{CSQ}`, `main.tex:288-330`):
  `canonicalAddChar`, `quadChar`, `stdGaussSum`, `stdGaussSum_conj_rel`, `norm_stdGaussSum_sq`,
  `stdGaussSum_sq`, `sum_addChar_quad_mul`, `sum_addChar_quad_complete_sq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_07784

open FiniteFieldRestriction
open scoped BigOperators ENNReal NNReal

/-! ### 1. Flat Disk, Coordinate Splitting, Surface Measure, and Operators -/

section FlatDiskSection

/-- The $2d$-dimensional finite-field flat disk $\mathcal{F} \subseteq F^{2d}$. -/
def flatDisk (F : Type*) [CommSemiring F] [Fintype F] [DecidableEq F] (d : ℕ) :
    Finset (Fin (2 * d) → F) := FiniteFieldRestriction.flatDiskFinset F d

/-- Definitional identity for `flatDisk`. -/
theorem flatDisk_def (F : Type*) [CommSemiring F] [Fintype F] [DecidableEq F] (d : ℕ) :
    flatDisk F d = flatDiskFinset F d := by rfl

/-- Membership criterion for `flatDisk F 0`. -/
theorem mem_flatDisk_zero_iff {F : Type*} [CommSemiring F] [Fintype F] [DecidableEq F]
    (x : Fin (2 * 0) → F) : x ∈ flatDisk F 0 ↔ x = 0 := mem_flatDiskFinset_zero_iff x

/-- Membership criterion for `flatDisk F (m + 1)`. -/
theorem mem_flatDisk_succ_iff {F : Type*} [CommSemiring F] [Fintype F] [DecidableEq F]
    {m : ℕ} (x : Fin (2 * (m + 1)) → F) :
    x ∈ flatDisk F (m + 1) ↔
      x ⟨m, by omega⟩ = ∑ i : Fin m, x ⟨i.1, by omega⟩ ^ 2 ∧
        x ⟨2 * m + 1, by omega⟩ =
          ∑ i : Fin m, x ⟨i.1, by omega⟩ * x ⟨(m + 1) + i.1, by omega⟩ :=
  mem_flatDiskFinset_succ_iff x

/-- Defining quadratic equations for `flatDisk F d` ($d \ge 1$). -/
@[simp] theorem mem_flatDisk_iff {F : Type*} [CommSemiring F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hd : 1 ≤ d) (x : Fin (2 * d) → F) :
    x ∈ flatDisk F d ↔
      x ⟨d - 1, by omega⟩ = ∑ i : Fin (d - 1), x ⟨i.1, by omega⟩ ^ 2 ∧
        x ⟨2 * d - 1, by omega⟩ =
          ∑ i : Fin (d - 1), x ⟨i.1, by omega⟩ * x ⟨d + i.1, by omega⟩ :=
  mem_flatDiskFinset_iff hd x

/-- Cardinality of `flatDisk F (m + 1)` is $|F|^{2m}$. -/
theorem card_flatDisk_succ (F : Type*) [CommSemiring F] [Fintype F] [DecidableEq F] (m : ℕ) :
    (flatDisk F (m + 1)).card = Fintype.card F ^ (2 * m) := card_flatDiskFinset_succ F m

/-- Cardinality of `flatDisk F d` is $|F|^{2d - 2}$ for $d \ge 1$. -/
@[simp] theorem card_flatDisk (F : Type*) [CommSemiring F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hd : 1 ≤ d) : (flatDisk F d).card = Fintype.card F ^ (2 * d - 2) :=
  card_flatDiskFinset F hd

/-- The flat disk `flatDisk F d` is nonempty. -/
theorem flatDisk_nonempty (F : Type*) [CommSemiring F] [Fintype F] [DecidableEq F] (d : ℕ) :
    (flatDisk F d).Nonempty := flatDiskFinset_nonempty F d

/-- Coordinate splitting $F^{2d} \simeq (F^{d-1} \times F) \times (F^{d-1} \times F)$
for $d \ge 1$. -/
def flatDiskCoordEquiv (F : Type*) {d : ℕ} (hd : 1 ≤ d) :
    (Fin (2 * d) → F) ≃ ((Fin (d - 1) → F) × F) × ((Fin (d - 1) → F) × F) where
  toFun x :=
    ((fun i : Fin (d - 1) ↦ x ⟨i.1, by omega⟩, x ⟨d - 1, by omega⟩),
     (fun i : Fin (d - 1) ↦ x ⟨d + i.1, by omega⟩, x ⟨2 * d - 1, by omega⟩))
  invFun p k :=
    if hk1 : k.1 < d - 1 then p.1.1 ⟨k.1, hk1⟩
    else if hk2 : k.1 = d - 1 then p.1.2
    else if hk3 : k.1 < 2 * d - 1 then p.2.1 ⟨k.1 - d, by omega⟩
    else p.2.2
  left_inv x := by
    ext ⟨k, hk⟩; dsimp only; split_ifs with hk1 hk2 hk3
    · rfl
    · subst hk2; rfl
    · congr 1; ext; dsimp; omega
    · exact congrArg x (Fin.ext (by dsimp; omega))
  right_inv p := by
    rcases p with ⟨⟨u, s⟩, ⟨v, t⟩⟩
    refine Prod.ext (Prod.ext (funext fun i ↦ ?_) ?_) (Prod.ext (funext fun i ↦ ?_) ?_)
    · have hi := i.2; dsimp only; split_ifs; rfl
    · dsimp only; split_ifs <;> first | rfl | omega
    · have hi := i.2; dsimp only
      split_ifs <;> first | omega | exact congrArg v (Fin.ext (by dsimp; omega))
    · dsimp only; split_ifs <;> first | rfl | omega

/-- First-block projection of `flatDiskCoordEquiv`. -/
@[simp] theorem flatDiskCoordEquiv_apply_fst_fst {F : Type*} {d : ℕ} (hd : 1 ≤ d)
    (x : Fin (2 * d) → F) (i : Fin (d - 1)) :
    (flatDiskCoordEquiv F hd x).1.1 i = x ⟨i.1, by omega⟩ := by rfl

/-- Middle-coordinate projection of `flatDiskCoordEquiv`. -/
@[simp] theorem flatDiskCoordEquiv_apply_fst_snd {F : Type*} {d : ℕ} (hd : 1 ≤ d)
    (x : Fin (2 * d) → F) : (flatDiskCoordEquiv F hd x).1.2 = x ⟨d - 1, by omega⟩ := by rfl

/-- Second-block projection of `flatDiskCoordEquiv`. -/
@[simp] theorem flatDiskCoordEquiv_apply_snd_fst {F : Type*} {d : ℕ} (hd : 1 ≤ d)
    (x : Fin (2 * d) → F) (i : Fin (d - 1)) :
    (flatDiskCoordEquiv F hd x).2.1 i = x ⟨d + i.1, by omega⟩ := by rfl

/-- Last-coordinate projection of `flatDiskCoordEquiv`. -/
@[simp] theorem flatDiskCoordEquiv_apply_snd_snd {F : Type*} {d : ℕ} (hd : 1 ≤ d)
    (x : Fin (2 * d) → F) : (flatDiskCoordEquiv F hd x).2.2 = x ⟨2 * d - 1, by omega⟩ := by rfl

/-- Inverse projection of `flatDiskCoordEquiv` onto the first $d - 1$ coordinates. -/
@[simp] theorem flatDiskCoordEquiv_symm_apply_fst_fst {F : Type*} {d : ℕ} (hd : 1 ≤ d)
    (p : ((Fin (d - 1) → F) × F) × ((Fin (d - 1) → F) × F)) (i : Fin (d - 1)) :
    (flatDiskCoordEquiv F hd).symm p ⟨i.1, by omega⟩ = p.1.1 i := by
  have hi := i.2; dsimp only [flatDiskCoordEquiv, Equiv.coe_fn_symm_mk]; split_ifs; rfl

/-- Inverse projection of `flatDiskCoordEquiv` onto coordinate $d - 1$. -/
@[simp] theorem flatDiskCoordEquiv_symm_apply_fst_snd {F : Type*} {d : ℕ} (hd : 1 ≤ d)
    (p : ((Fin (d - 1) → F) × F) × ((Fin (d - 1) → F) × F)) :
    (flatDiskCoordEquiv F hd).symm p ⟨d - 1, by omega⟩ = p.1.2 := by
  dsimp only [flatDiskCoordEquiv, Equiv.coe_fn_symm_mk]; split_ifs <;> first | rfl | omega

/-- Inverse projection of `flatDiskCoordEquiv` onto coordinates $d, \dots, 2d - 2$. -/
@[simp] theorem flatDiskCoordEquiv_symm_apply_snd_fst {F : Type*} {d : ℕ} (hd : 1 ≤ d)
    (p : ((Fin (d - 1) → F) × F) × ((Fin (d - 1) → F) × F)) (i : Fin (d - 1)) :
    (flatDiskCoordEquiv F hd).symm p ⟨d + i.1, by omega⟩ = p.2.1 i := by
  have hi := i.2; dsimp only [flatDiskCoordEquiv, Equiv.coe_fn_symm_mk]
  split_ifs <;> first | omega | exact congrArg p.2.1 (Fin.ext (by dsimp; omega))

/-- Inverse projection of `flatDiskCoordEquiv` onto coordinate $2d - 1$. -/
@[simp] theorem flatDiskCoordEquiv_symm_apply_snd_snd {F : Type*} {d : ℕ} (hd : 1 ≤ d)
    (p : ((Fin (d - 1) → F) × F) × ((Fin (d - 1) → F) × F)) :
    (flatDiskCoordEquiv F hd).symm p ⟨2 * d - 1, by omega⟩ = p.2.2 := by
  dsimp only [flatDiskCoordEquiv, Equiv.coe_fn_symm_mk]; split_ifs <;> first | rfl | omega

private lemma flatDiskLift_first {F : Type*} [CommSemiring F] {m : ℕ} (u v : Fin m → F)
    (i : Fin m) : flatDiskLift u v ⟨i.1, by omega⟩ = u i := by
  have h : Fin.cast (by omega : 2 * (m + 1) = (m + 1) + (m + 1)) ⟨i.1, by omega⟩ =
      Fin.castAdd (m + 1) (Fin.castSucc i) := Fin.ext rfl
  rw [flatDiskLift_def, Function.comp_apply, h, Fin.append_left, Fin.snoc_castSucc]

private lemma flatDiskLift_mid {F : Type*} [CommSemiring F] {m : ℕ} (u v : Fin m → F) :
    flatDiskLift u v ⟨m, by omega⟩ = dotProd u u := by
  have h : Fin.cast (by omega : 2 * (m + 1) = (m + 1) + (m + 1)) ⟨m, by omega⟩ =
      Fin.castAdd (m + 1) (Fin.last m) := Fin.ext rfl
  rw [flatDiskLift_def, Function.comp_apply, h, Fin.append_left, Fin.snoc_last]

private lemma flatDiskLift_second {F : Type*} [CommSemiring F] {m : ℕ} (u v : Fin m → F)
    (i : Fin m) : flatDiskLift u v ⟨(m + 1) + i.1, by omega⟩ = v i := by
  have h : Fin.cast (by omega : 2 * (m + 1) = (m + 1) + (m + 1)) ⟨(m + 1) + i.1, by omega⟩ =
      Fin.natAdd (m + 1) (Fin.castSucc i) := Fin.ext rfl
  rw [flatDiskLift_def, Function.comp_apply, h, Fin.append_right, Fin.snoc_castSucc]

private lemma flatDiskLift_last {F : Type*} [CommSemiring F] {m : ℕ} (u v : Fin m → F) :
    flatDiskLift u v ⟨2 * m + 1, by omega⟩ = dotProd u v := by
  have h : Fin.cast (by omega : 2 * (m + 1) = (m + 1) + (m + 1)) ⟨2 * m + 1, by omega⟩ =
      Fin.natAdd (m + 1) (Fin.last m) := Fin.ext (by simp [Fin.natAdd]; omega)
  rw [flatDiskLift_def, Function.comp_apply, h, Fin.append_right, Fin.snoc_last]

/-- Evaluation of `flatDiskCoordEquiv` on `flatDiskLift α β`. -/
theorem flatDiskCoordEquiv_flatDiskLift {F : Type*} [CommSemiring F] {m : ℕ}
    (hd : 1 ≤ m + 1) (α β : Fin m → F) :
    flatDiskCoordEquiv F hd (flatDiskLift α β) = ((α, dotProd α α), (β, dotProd α β)) :=
  Prod.ext (Prod.ext (funext fun i ↦ flatDiskLift_first α β i) (flatDiskLift_mid α β))
    (Prod.ext (funext fun i ↦ flatDiskLift_second α β i) (flatDiskLift_last α β))

/-- Inverse of `flatDiskCoordEquiv` sends `((α, α · α), (β, α · β))` to `flatDiskLift α β`. -/
theorem flatDiskCoordEquiv_symm_lift {F : Type*} [CommSemiring F] {m : ℕ}
    (hd : 1 ≤ m + 1) (α β : Fin m → F) :
    (flatDiskCoordEquiv F hd).symm ((α, dotProd α α), (β, dotProd α β)) = flatDiskLift α β :=
  (flatDiskCoordEquiv F hd).injective
    (by rw [Equiv.apply_symm_apply, flatDiskCoordEquiv_flatDiskLift])

/-- Decomposition of `dotProd x y` on $F^{2d}$ along `flatDiskCoordEquiv`. -/
theorem dotProd_flatDiskCoordEquiv {F : Type*} [CommSemiring F] {d : ℕ} (hd : 1 ≤ d)
    (x y : Fin (2 * d) → F) :
    dotProd x y =
      dotProd (flatDiskCoordEquiv F hd x).1.1 (flatDiskCoordEquiv F hd y).1.1 +
        (flatDiskCoordEquiv F hd x).1.2 * (flatDiskCoordEquiv F hd y).1.2 +
        dotProd (flatDiskCoordEquiv F hd x).2.1 (flatDiskCoordEquiv F hd y).2.1 +
        (flatDiskCoordEquiv F hd x).2.2 * (flatDiskCoordEquiv F hd y).2.2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  let e := finCongr (by omega : (m + 1) + (m + 1) = 2 * m.succ)
  rw [dotProd_def, dotProd_def, dotProd_def,
    ← Fintype.sum_equiv e (fun k ↦ x (e k) * y (e k)) (fun k ↦ x k * y k) fun _ ↦ rfl,
    Fin.sum_univ_add, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [flatDiskCoordEquiv_apply_fst_fst, flatDiskCoordEquiv_apply_fst_snd,
    flatDiskCoordEquiv_apply_snd_fst, flatDiskCoordEquiv_apply_snd_snd, add_assoc]
  rw [show e (Fin.natAdd (m + 1) (Fin.last m)) = ⟨2 * m.succ - 1, by omega⟩ from
    Fin.ext (by simp [e, Fin.natAdd]; omega)]
  rfl

/-- Normalized surface probability measure $d\sigma$ on `flatDisk F d ⊆ F^{2d}`. -/
noncomputable def flatDiskMeasure (F : Type*) [CommSemiring F] [Fintype F] [DecidableEq F]
    (d : ℕ) [m : MeasurableSpace (Fin (2 * d) → F)] :
    MeasureTheory.Measure (Fin (2 * d) → F) := varietySurfaceMeasure (flatDisk F d)

/-- Definitional identity for `flatDiskMeasure`. -/
theorem flatDiskMeasure_def (F : Type*) [CommSemiring F] [Fintype F] [DecidableEq F]
    (d : ℕ) [m : MeasurableSpace (Fin (2 * d) → F)] :
    flatDiskMeasure F d = varietySurfaceMeasure (flatDisk F d) := by rfl

/-- `flatDiskMeasure F d` is a probability measure. -/
theorem isProbabilityMeasure_flatDiskMeasure (F : Type*) [CommSemiring F] [Fintype F]
    [DecidableEq F] (d : ℕ) [m : MeasurableSpace (Fin (2 * d) → F)] :
    MeasureTheory.IsProbabilityMeasure (flatDiskMeasure F d) :=
  isProbabilityMeasure_varietySurfaceMeasure (flatDisk_nonempty F d)

/-- Bochner integral with respect to `flatDiskMeasure F d`. -/
theorem integral_flatDiskMeasure {F : Type*} [CommSemiring F] [Fintype F] [DecidableEq F]
    (d : ℕ) [m : MeasurableSpace (Fin (2 * d) → F)] [MeasurableSingletonClass (Fin (2 * d) → F)]
    (f : (Fin (2 * d) → F) → ℂ) :
    ∫ x, f x ∂(flatDiskMeasure F d) = ((flatDisk F d).card : ℂ)⁻¹ * ∑ x ∈ flatDisk F d, f x := by
  have hmeas : flatDiskMeasure F d = ((flatDisk F d).card : ℝ≥0∞)⁻¹ •
      ∑ x ∈ flatDisk F d, MeasureTheory.Measure.dirac x := by rfl
  rw [hmeas, MeasureTheory.integral_smul_measure, MeasureTheory.integral_finsetSum_measure
    fun _ _ ↦ MeasureTheory.integrable_dirac eNorm_lt_top]
  simp only [MeasureTheory.integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]

/-- Surface averaging identity $d\sigma(x) = q^2\,\mathbf{1}_{\mathcal{F}}(x)\,dx$ against
normalized counting measure $dx$. -/
theorem flatDiskSurfaceDensity_integral {F : Type*} [CommSemiring F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hd : 1 ≤ d) (f : (Fin (2 * d) → F) → ℂ) :
    ((flatDisk F d).card : ℂ)⁻¹ * ∑ x ∈ flatDisk F d, f x =
      ((Fintype.card F : ℂ) ^ 2 / (Fintype.card F : ℂ) ^ (2 * d)) *
        ∑ x : Fin (2 * d) → F, (if x ∈ flatDisk F d then (1 : ℂ) else 0) * f x := by
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcoeff : ((flatDisk F d).card : ℂ)⁻¹ =
      (Fintype.card F : ℂ) ^ 2 / (Fintype.card F : ℂ) ^ (2 * d) := by
    rw [card_flatDisk F hd, Nat.cast_pow, show (Fintype.card F : ℂ) ^ (2 * d) =
      (Fintype.card F : ℂ) ^ 2 * (Fintype.card F : ℂ) ^ (2 * d - 2) from by
        rw [← pow_add]; congr 1; omega, div_mul_cancel_left₀ (pow_ne_zero 2 hq)]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, hcoeff]

/-- Extension operator $(f\,d\sigma)^\vee$ on `flatDisk F d`. -/
noncomputable def flatDiskExt {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    (e : AddChar F ℂ) (d : ℕ) (f : (Fin (2 * d) → F) → ℂ) (m : Fin (2 * d) → F) : ℂ :=
  varietyExt e (flatDisk F d) f m

/-- Definitional identity for `flatDiskExt`. -/
theorem flatDiskExt_def {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    (e : AddChar F ℂ) (d : ℕ) (f : (Fin (2 * d) → F) → ℂ) :
    flatDiskExt e d f = varietyExt e (flatDisk F d) f := by rfl

/-- Evaluation of `flatDiskExt`. -/
@[simp] theorem flatDiskExt_apply {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    (e : AddChar F ℂ) (d : ℕ) (f : (Fin (2 * d) → F) → ℂ) (m : Fin (2 * d) → F) :
    flatDiskExt e d f m = varietyExt e (flatDisk F d) f m := by rfl

/-- Discrete Fourier transform $\widehat{g}(x) = \sum_{m \in F^n} g(m)\,e(-m \cdot x)$ on $F^n$. -/
def ffDFT {F : Type*} [CommRing F] [Fintype F] {n : ℕ} (e : AddChar F ℂ)
    (g : (Fin n → F) → ℂ) (x : Fin n → F) : ℂ := varietyFourier e g x

/-- Definitional identity for `ffDFT`. -/
theorem ffDFT_def {F : Type*} [CommRing F] [Fintype F] {n : ℕ} (e : AddChar F ℂ)
    (g : (Fin n → F) → ℂ) : ffDFT e g = varietyFourier e g := by rfl

/-- Evaluation of `ffDFT`. -/
@[simp] theorem ffDFT_apply {F : Type*} [CommRing F] [Fintype F] {n : ℕ} (e : AddChar F ℂ)
    (g : (Fin n → F) → ℂ) (x : Fin n → F) : ffDFT e g x = varietyFourier e g x := by rfl

/-- Discrete additive convolution $(f * g)(m) = \sum_{k \in F^n} f(k)\,g(m - k)$ on $F^n$. -/
def ffConv {F : Type*} [AddGroup F] [Fintype F] {n : ℕ}
    (f g : (Fin n → F) → ℂ) (m : Fin n → F) : ℂ := varietyConv f g m

/-- Definitional identity for `ffConv`. -/
theorem ffConv_def {F : Type*} [AddGroup F] [Fintype F] {n : ℕ}
    (f g : (Fin n → F) → ℂ) : ffConv f g = varietyConv f g := by rfl

/-- Evaluation of `ffConv`. -/
@[simp] theorem ffConv_apply {F : Type*} [AddGroup F] [Fintype F] {n : ℕ}
    (f g : (Fin n → F) → ℂ) (m : Fin n → F) : ffConv f g m = varietyConv f g m := by rfl

/-- Optimal extension constant $R^*_{\mathcal{F}}(p \to r)$ for `flatDisk F d`. -/
noncomputable def flatDiskRStar {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    (e : AddChar F ℂ) (d : ℕ) (p r : ℝ≥0∞) : ℝ := extensionBestConst e (flatDisk F d) p r

/-- Definitional identity for `flatDiskRStar`. -/
theorem flatDiskRStar_def {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    (e : AddChar F ℂ) (d : ℕ) (p r : ℝ≥0∞) :
    flatDiskRStar e d p r = extensionBestConst e (flatDisk F d) p r := by rfl

/-- Optimal restriction constant $R_{\mathcal{F}}(a \to b)$ for `flatDisk F d`. -/
noncomputable def flatDiskR {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    (e : AddChar F ℂ) (d : ℕ) (a b : ℝ≥0∞) : ℝ := restrictionBestConst e (flatDisk F d) a b

/-- Definitional identity for `flatDiskR`. -/
theorem flatDiskR_def {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    (e : AddChar F ℂ) (d : ℕ) (a b : ℝ≥0∞) :
    flatDiskR e d a b = restrictionBestConst e (flatDisk F d) a b := by rfl

/-- Parametric sum formula for `flatDiskExt e (m + 1) f` over
$(\alpha, \beta) \in F^m \times F^m$. -/
theorem flatDiskExt_eq_sum_lift {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {m : ℕ} (e : AddChar F ℂ) (f : (Fin (2 * (m + 1)) → F) → ℂ) (x : Fin (2 * (m + 1)) → F) :
    flatDiskExt e (m + 1) f x =
      (Fintype.card F : ℂ) ^ (-(2 * ((m + 1 - 1 : ℕ) : ℤ))) *
        ∑ α : Fin m → F, ∑ β : Fin m → F,
          f (flatDiskLift α β) * e (dotProd x (flatDiskLift α β)) := by
  have hsum : ∑ y ∈ flatDisk F (m + 1), f y * e (dotProd x y) =
      ∑ p : (Fin m → F) × (Fin m → F),
        f (flatDiskLift p.1 p.2) * e (dotProd x (flatDiskLift p.1 p.2)) := by
    let φ := flatDiskCoordEquiv F (Nat.succ_pos m)
    refine (Finset.sum_bij (fun p _ ↦ flatDiskLift p.1 p.2) (fun p _ ↦ (mem_flatDisk_succ_iff _).mpr
      ⟨by simp only [flatDiskLift_mid, flatDiskLift_first, dotProd_def, sq],
       by simp only [flatDiskLift_last, flatDiskLift_first, flatDiskLift_second, dotProd_def]⟩)
      (fun p₁ _ p₂ _ h ↦ ?_) (fun y hy ↦ ?_) fun _ _ ↦ rfl).symm
    · have hc := congrArg φ h
      simp only [φ, flatDiskCoordEquiv_flatDiskLift, Prod.mk.injEq] at hc
      exact Prod.ext hc.1.1 hc.2.1
    · rw [mem_flatDisk_succ_iff] at hy
      refine ⟨((φ y).1.1, (φ y).2.1), Finset.mem_univ _, φ.injective ?_⟩
      dsimp only [φ]; rw [flatDiskCoordEquiv_flatDiskLift]
      exact Prod.ext (Prod.ext rfl (hy.1.trans (Finset.sum_congr rfl fun _ _ ↦ sq _)).symm)
        (Prod.ext rfl hy.2.symm)
  rw [flatDiskExt_apply, varietyExt_def, card_flatDisk (F := F) (Nat.succ_pos m), Nat.cast_pow,
    ← zpow_natCast, ← zpow_neg, hsum, Fintype.sum_prod_type]
  dsimp only; congr 2

/-- Exact duality $R^*_{\mathcal{F}}(p \to r) = R_{\mathcal{F}}(r' \to p')$ for Hölder conjugate
pairs $(p, p')$ and $(r, r')$ in $[1, \infty]$. -/
theorem flatDiskRStar_eq_flatDiskR {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    (e : AddChar F ℂ) (d : ℕ) {p p' r r' : ℝ≥0∞}
    (hp : p.HolderConjugate p') (hr : r.HolderConjugate r') :
    flatDiskRStar e d p r = flatDiskR e d r' p' :=
  extensionBestConst_eq_restrictionBestConst e (flatDisk_nonempty F d) hp hr

end FlatDiskSection

/-! ### 2. Paper Notation (`δ_0`, `‖m‖`, `1_E`) -/

section PaperNotation

/-- Point-mass indicator $\delta_{\mathbf{0}}(x) = 1$ if $x = 0$, and $0$ otherwise. -/
def deltaZero {α : Type*} [DecidableEq α] [Zero α] (x : α) : ℂ := if x = 0 then 1 else 0

/-- Evaluative equation for `deltaZero`. -/
@[simp] theorem deltaZero_apply {α : Type*} [DecidableEq α] [Zero α] (x : α) :
    deltaZero x = if x = 0 then 1 else 0 := by rfl

/-- `deltaZero` evaluates to $1$ at $0$. -/
theorem deltaZero_zero {α : Type*} [DecidableEq α] [Zero α] : deltaZero (0 : α) = 1 := by simp

/-- `deltaZero` vanishes away from $0$. -/
theorem deltaZero_of_ne_zero {α : Type*} [DecidableEq α] [Zero α] {x : α} (hx : x ≠ 0) :
    deltaZero x = 0 := by simp [hx]

/-- Coordinate sum of squares $\|m\| = \sum_{j=1}^\alpha m_j^2$ on $F^\alpha$. -/
def coordNormSq {F : Type*} [CommSemiring F] {α : ℕ} (m : Fin α → F) : F :=
  FiniteFieldRestriction.dotProd m m

/-- Definitional identity for `coordNormSq`. -/
theorem coordNormSq_def {F : Type*} [CommSemiring F] {α : ℕ} (m : Fin α → F) :
    coordNormSq m = dotProd m m := by rfl

/-- Coordinate expansion $\|m\| = \sum_{j} m_j^2$. -/
theorem coordNormSq_eq_sum_sq {F : Type*} [CommSemiring F] {α : ℕ} (m : Fin α → F) :
    coordNormSq m = ∑ j : Fin α, m j ^ 2 := by simp [coordNormSq_def, dotProd_def, sq]

/-- `coordNormSq` vanishes at $0$. -/
@[simp] theorem coordNormSq_zero {F : Type*} [CommSemiring F] {α : ℕ} :
    coordNormSq (0 : Fin α → F) = 0 := by simp [coordNormSq_def]

/-- Complex-valued indicator function $1_E$ of a finite set $E$. -/
def indicatorC {α : Type*} [DecidableEq α] (E : Finset α) (x : α) : ℂ := if x ∈ E then 1 else 0

/-- Evaluative equation for `indicatorC`. -/
@[simp] theorem indicatorC_apply {α : Type*} [DecidableEq α] (E : Finset α) (x : α) :
    indicatorC E x = if x ∈ E then 1 else 0 := by rfl

/-- Value of `indicatorC E` on a member of $E$. -/
theorem indicatorC_of_mem {α : Type*} [DecidableEq α] {E : Finset α} {x : α} (hx : x ∈ E) :
    indicatorC E x = 1 := by simp [hx]

/-- Value of `indicatorC E` outside $E$. -/
theorem indicatorC_of_notMem {α : Type*} [DecidableEq α] {E : Finset α} {x : α} (hx : x ∉ E) :
    indicatorC E x = 0 := by simp [hx]

end PaperNotation

/-! ### 3. Canonical Additive Character and Quadratic Character -/

section Characters

/-- Canonical complex additive character $\chi$ of a finite field $F$. -/
noncomputable def canonicalAddChar (F : Type*) [Field F] [Fintype F] : AddChar F ℂ :=
  AddChar.FiniteField.stdAddChar F

/-- Definitional identity for `canonicalAddChar`. -/
theorem canonicalAddChar_def (F : Type*) [Field F] [Fintype F] :
    canonicalAddChar F = AddChar.FiniteField.stdAddChar F := by rfl

/-- Evaluation of `canonicalAddChar`. -/
@[simp] theorem canonicalAddChar_apply (F : Type*) [Field F] [Fintype F] (c : F) :
    canonicalAddChar F c = AddChar.FiniteField.stdAddChar F c := by rfl

/-- The canonical additive character `canonicalAddChar F` is primitive. -/
theorem isPrimitive_canonicalAddChar (F : Type*) [Field F] [Fintype F] :
    (canonicalAddChar F).IsPrimitive := AddChar.FiniteField.isPrimitive_stdAddChar F

/-- Explicit formula $\chi(c) = e^{2\pi i \mathrm{Tr}(c)/p}$ for `canonicalAddChar F`. -/
theorem canonicalAddChar_eq_exp (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod (ringChar F)) F] (c : F) :
    canonicalAddChar F c =
      Complex.exp (2 * Real.pi * Complex.I *
        ((ZMod.val (Algebra.trace (ZMod (ringChar F)) F c) : ℝ) / (ringChar F : ℝ))) := by
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  let _ : NeZero (ringChar F) := ⟨hp.ne_zero⟩
  rw [canonicalAddChar_apply, AddChar.FiniteField.stdAddChar_apply]
  let t := Algebra.trace (ZMod (ringChar F)) F c
  have ht : ((t.val : ℤ) : ZMod (ringChar F)) = t := by
    simpa only [Int.cast_natCast] using ZMod.natCast_zmod_val t
  conv_lhs => rw [show Algebra.trace (ZMod (ringChar F)) F c =
    ((t.val : ℤ) : ZMod (ringChar F)) from ht.symm, ZMod.stdAddChar_coe]
  congr 1; push_cast; rw [mul_div_assoc]

/-- The quadratic character $\eta$ on a finite field $F$, equal to `quadraticChar F`. -/
def quadChar (F : Type*) [Field F] [Fintype F] [DecidableEq F] : MulChar F ℤ := quadraticChar F

/-- Definitional identity for `quadChar`. -/
theorem quadChar_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    quadChar F = quadraticChar F := by rfl

/-- Evaluation of `quadChar`. -/
@[simp] theorem quadChar_apply {F : Type*} [Field F] [Fintype F] [DecidableEq F] (a : F) :
    quadChar F a = quadraticChar F a := by rfl

/-- For nonzero $a \in F$, `quadChar F a = 1` when $a$ is a square. -/
theorem quadChar_apply_of_isSquare {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {a : F} (ha : a ≠ 0) (hsq : IsSquare a) : quadChar F a = 1 :=
  (quadraticChar_one_iff_isSquare ha).mpr hsq

/-- For $a \in F$, `quadChar F a = -1` when $a$ is not a square. -/
theorem quadChar_apply_of_not_isSquare {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {a : F} (hnsq : ¬IsSquare a) : quadChar F a = -1 :=
  quadraticChar_neg_one_iff_not_isSquare.mpr hnsq

/-- Over any finite field $F$, $\eta(-1) = -1$ if and only if $|F| \equiv 3 \pmod{4}$. -/
theorem quadChar_neg_one_eq_neg_one_iff_mod_four {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] : quadChar F (-1) = -1 ↔ Fintype.card F % 4 = 3 := by
  rw [quadChar_apply, quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff,
    not_not]

/-- Over a finite field $F$ of odd characteristic, $\eta(-1) = 1$ if and only if
$|F| \equiv 1 \pmod{4}$. -/
theorem quadChar_neg_one_eq_one_iff_mod_four {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) : quadChar F (-1) = 1 ↔ Fintype.card F % 4 = 1 := by
  have hmod2 : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
  rw [quadChar_apply, quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero),
    FiniteField.isSquare_neg_one_iff]
  omega

end Characters

/-! ### 4. Orthogonality and the Standard Gauss Sum -/

section OrthogonalityAndGaussSum

/-- Additive character orthogonality on $F$: $\sum_{t \in F} e(at) = |F|$ if $a = 0$, else $0$. -/
theorem addChar_orthog_sum {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) (a : F) :
    ∑ t : F, e (a * t) = if a = 0 then (Fintype.card F : ℂ) else 0 := by
  simp_rw [mul_comm a]; rw [AddChar.sum_mulShift a he]; split_ifs <;> simp

/-- Quadratic character orthogonality on $F^\times$: for $\mathrm{char}\,F \ne 2$ and $a \in F$,
$\sum_{t \in F^\times} \eta(a t) = 0$. -/
theorem quadChar_orthog_sum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {a : F} :
    ∑ t ∈ Finset.univ.erase (0 : F), (quadraticChar F (a * t) : ℂ) = 0 := by
  have hsum : ∑ t ∈ Finset.univ.erase (0 : F), quadraticChar F t = 0 := by
    have h0 := quadraticChar_sum_zero hF
    rwa [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F)),
      MulChar.map_zero, zero_add] at h0
  simp_rw [map_mul, Int.cast_mul, ← Finset.mul_sum, ← Int.cast_sum, hsum, Int.cast_zero, mul_zero]

/-- Standard quadratic Gauss sum $\mathcal{G}(\eta, e) = \sum_{t \in F^\times} \eta(t)\,e(t)$. -/
def stdGaussSum {F : Type*} [Field F] [Fintype F] [DecidableEq F] (e : AddChar F ℂ) : ℂ :=
  ∑ t ∈ Finset.univ.erase (0 : F), (quadraticChar F t : ℂ) * e t

/-- Definitional identity for `stdGaussSum`. -/
theorem stdGaussSum_def {F : Type*} [Field F] [Fintype F] [DecidableEq F] (e : AddChar F ℂ) :
    stdGaussSum e = ∑ t ∈ Finset.univ.erase (0 : F), (quadraticChar F t : ℂ) * e t := by rfl

/-- Identification of `stdGaussSum e` with `FiniteFieldRestriction.quadGaussSum e 1`. -/
theorem stdGaussSum_eq_quadGaussSum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) :
    stdGaussSum e = quadGaussSum e 1 := by
  rw [quadGaussSum_eq_gaussSum hF he one_ne_zero, AddChar.mulShift_one, gaussSum,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F))]
  simp only [MulChar.ringHomComp_apply, eq_intCast, MulChar.map_zero, zero_mul, zero_add]; rfl

/-- Conjugate symmetry $\mathcal{G}(\eta, e) = \eta(-1)\,\overline{\mathcal{G}(\eta, e)}$. -/
theorem stdGaussSum_conj_rel {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (e : AddChar F ℂ) :
    stdGaussSum e = (quadraticChar F (-1) : ℂ) * star (stdGaussSum e) := by
  have hstar : star (stdGaussSum e) = (quadraticChar F (-1) : ℂ) * stdGaussSum e := by
    rw [stdGaussSum_def, star_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun t _ ↦ -t) (fun _ ht ↦ by simpa using ht)
      (fun _ _ _ _ h ↦ neg_injective h) (fun u hu ↦ ⟨-u, by simpa using hu, neg_neg u⟩)
      fun t _ ↦ ?_
    rw [star_mul', Complex.star_def, map_intCast, ← Complex.star_def, star_addChar_eq_neg,
      show quadraticChar F t = quadraticChar F (-1) * quadraticChar F (-t) from by
        rw [← map_mul, neg_mul_neg, one_mul], Int.cast_mul]; ring
  have hsq : ((quadraticChar F (-1) : ℂ)) ^ 2 = 1 := by
    exact_mod_cast quadraticChar_sq_one (neg_ne_zero.mpr (one_ne_zero' F))
  rw [hstar, ← mul_assoc, ← sq, hsq, one_mul]

/-- Squared modulus $|\mathcal{G}(\eta, e)|^2 = |F|$, via change of variables & orthogonality. -/
theorem norm_stdGaussSum_sq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) :
    ‖stdGaussSum e‖ ^ 2 = (Fintype.card F : ℝ) := by
  suffices hC : ((‖stdGaussSum e‖ ^ 2 : ℝ) : ℂ) = (Fintype.card F : ℂ) by exact_mod_cast hC
  have hnorm_eq : ((‖stdGaussSum e‖ ^ 2 : ℝ) : ℂ) = stdGaussSum e * star (stdGaussSum e) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hprod : stdGaussSum e * star (stdGaussSum e) =
      ∑ t ∈ Finset.univ.erase (0 : F), ∑ a ∈ Finset.univ.erase (0 : F),
        (quadraticChar F (a * t⁻¹) : ℂ) * e (a - t) := by
    rw [stdGaussSum_def, star_sum, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t ht ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
    have h1 : quadraticChar F (a * t⁻¹) * quadraticChar F t = quadraticChar F a := by
      rw [← map_mul, inv_mul_cancel_right₀ ht0]
    have hq : (quadraticChar F a : ℂ) * quadraticChar F t = quadraticChar F (a * t⁻¹) := by
      exact_mod_cast (by rw [← h1, mul_assoc, ← sq, quadraticChar_sq_one ht0, mul_one] :
        quadraticChar F a * quadraticChar F t = quadraticChar F (a * t⁻¹))
    rw [star_mul', Complex.star_def, map_intCast, ← Complex.star_def, star_addChar_eq_neg,
      sub_eq_add_neg, e.map_add_eq_mul, ← hq]; ring
  have hsum_step : stdGaussSum e * star (stdGaussSum e) =
      ∑ b ∈ Finset.univ.erase (0 : F), (quadraticChar F b : ℂ) *
        (-1 + ∑ t : F, e ((b - 1) * t)) := by
    have hcov : ∀ t ∈ Finset.univ.erase (0 : F),
        (∑ a ∈ Finset.univ.erase (0 : F), (quadraticChar F (a * t⁻¹) : ℂ) * e (a - t)) =
          ∑ b ∈ Finset.univ.erase (0 : F), (quadraticChar F b : ℂ) * e ((b - 1) * t) := fun t ht ↦
      let ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
      Finset.sum_bij (fun a _ ↦ a * t⁻¹) (fun _ ha ↦ by simpa [ht0] using ha)
        (fun _ _ _ _ h ↦ by simpa [ht0] using congrArg (· * t) h)
        (fun b hb ↦ ⟨b * t, by simpa [ht0] using hb, mul_inv_cancel_right₀ ht0 b⟩)
        fun _ _ ↦ by rw [sub_mul, inv_mul_cancel_right₀ ht0, one_mul]
    rw [hprod, Finset.sum_congr rfl hcov, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ (0 : F)), mul_zero,
      e.map_zero_eq_one, sub_eq_neg_add]
  have horth : ∑ b ∈ Finset.univ.erase (0 : F),
      (quadraticChar F b : ℂ) * ∑ t : F, e ((b - 1) * t) = (Fintype.card F : ℂ) := by
    simp_rw [addChar_orthog_sum he]
    rw [Finset.sum_eq_single (1 : F) (fun b _ hb ↦ by simp [sub_ne_zero.mpr hb]) (by simp)]
    simp
  rw [hnorm_eq, hsum_step]
  simp only [mul_add, mul_neg_one, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    by simpa only [one_mul] using quadChar_orthog_sum hF (a := 1), horth, neg_zero, zero_add]

/-- Square evaluation $\mathcal{G}(\eta, e)^2 = \eta(-1)\,|F|$. -/
theorem stdGaussSum_sq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) :
    stdGaussSum e ^ 2 = (quadraticChar F (-1) : ℂ) * (Fintype.card F : ℂ) := by
  rw [sq]; nth_rw 2 [stdGaussSum_conj_rel e]
  rw [mul_left_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact congrArg _ (by exact_mod_cast norm_stdGaussSum_sq hF he)

/-- Quadratic exponential sum $\sum_{t \in F} e(a t^2) = \eta(a)\,\mathcal{G}(\eta, e)$
for $a \ne 0$. -/
theorem sum_addChar_quad_mul {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) {a : F} (ha : a ≠ 0) :
    ∑ t : F, e (a * t ^ 2) = (quadraticChar F a : ℂ) * stdGaussSum e := by
  rw [← quadGaussSum_def, quadGaussSum_eq_quadraticChar_mul hF he ha,
    stdGaussSum_eq_quadGaussSum hF he]

/-- Completing-the-square quadratic Gauss sum formula:
$\sum_{t \in F} e(a t^2 + b t) = \eta(a)\,\mathcal{G}(\eta, e)\,e\bigl(b^2 / (-4a)\bigr)$. -/
theorem sum_addChar_quad_complete_sq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) {a : F} (ha : a ≠ 0) (b : F) :
    ∑ t : F, e (a * t ^ 2 + b * t) =
      (quadraticChar F a : ℂ) * stdGaussSum e * e (b ^ 2 / (-(4 * a))) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hsq : ∀ t : F, a * t ^ 2 + b * t = a * (t + b / (2 * a)) ^ 2 + b ^ 2 / (-(4 * a)) :=
    fun t ↦ by field_simp [h2, h4, ha]; ring
  simp_rw [hsq, e.map_add_eq_mul, ← Finset.sum_mul]
  congr 1
  exact (Fintype.sum_equiv (Equiv.addRight (b / (2 * a))) _ (fun s ↦ e (a * s ^ 2))
    fun _ ↦ rfl).trans (sum_addChar_quad_mul hF he ha)

end OrthogonalityAndGaussSum

/-! ### 5. Concrete Witnesses over `ZMod 3` -/

section ZMod3Witnesses

private lemma ringChar_zmod3_ne_two : ringChar (ZMod 3) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; norm_num

/-- Cardinality witness for the flat disk in $\mathbb{F}_3^4$: $|\mathcal{F}| = 9$. -/
theorem card_flatDisk_zmod3 : (flatDisk (ZMod 3) 2).card = 9 := by
  rw [card_flatDisk (ZMod 3) (by norm_num), ZMod.card]; norm_num

/-- Active membership witness in `flatDisk (ZMod 3) 2`: $(1, 1, 2, 2) \in \mathcal{F}$. -/
theorem mem_flatDisk_zmod3_witness :
    (![1, 1, 2, 2] : Fin (2 * 2) → ZMod 3) ∈ flatDisk (ZMod 3) 2 := by
  rw [mem_flatDisk_iff (by norm_num)]; decide

/-- Active non-membership witness in `flatDisk (ZMod 3) 2`: $(1, 0, 2, 2) \notin \mathcal{F}$. -/
theorem notMem_flatDisk_zmod3_witness :
    (![1, 0, 2, 2] : Fin (2 * 2) → ZMod 3) ∉ flatDisk (ZMod 3) 2 := by
  rw [mem_flatDisk_iff (by norm_num)]; decide

/-- Standard Gauss sum square over $\mathbb{F}_3$: $\mathcal{G}(\eta, \chi)^2 = -3$. -/
theorem stdGaussSum_sq_zmod3 : stdGaussSum (canonicalAddChar (ZMod 3)) ^ 2 = -3 := by
  have hq : quadChar (ZMod 3) (-1) = -1 :=
    (quadChar_neg_one_eq_neg_one_iff_mod_four).mpr (by rw [ZMod.card])
  have hsq := stdGaussSum_sq (F := ZMod 3) ringChar_zmod3_ne_two
    (isPrimitive_canonicalAddChar (ZMod 3))
  rw [← quadChar_apply, hq, ZMod.card] at hsq; simpa using hsq

/-- Completing-the-square identity on $\mathbb{F}_3$ with $(a, b) = (1, 1)$. -/
theorem sum_addChar_quad_complete_sq_zmod3 :
    ∑ t : ZMod 3, canonicalAddChar (ZMod 3) (1 * t ^ 2 + 1 * t) =
      stdGaussSum (canonicalAddChar (ZMod 3)) * canonicalAddChar (ZMod 3) 2 := by
  have h := sum_addChar_quad_complete_sq (F := ZMod 3) ringChar_zmod3_ne_two
    (isPrimitive_canonicalAddChar (ZMod 3)) (a := (1 : ZMod 3)) one_ne_zero 1
  have harg : (1 : ZMod 3) ^ 2 / (-(4 * 1)) = 2 := div_eq_of_eq_mul (by decide) (by decide)
  rw [harg] at h; simpa using h

end ZMod3Witnesses

end Papers.arxiv_2208_07784
