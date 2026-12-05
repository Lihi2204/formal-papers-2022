module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malik Amir, Yang-Hui He, Kyu-Hwan Lee,
   Thomas Oliver, Eldar Sultanow, "Machine Learning Class Numbers of Real Quadratic Fields",
   arXiv:2209.09283v1 (v1), https://arxiv.org/abs/2209.09283, DOI:
   https://doi.org/10.1142/S2810939223500016. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BinaryQuadraticForm.IndefiniteCycles
public import PaperLib.NumberTheory.QuadraticOrder.PellUnits.NarrowPicard
public import Papers.arxiv_2209_09283.DedekindZeta
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Prime.Basic
import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
import TauCeti.NumberTheory.NumberField.Global.Orders.Discriminant
import TauCeti.NumberTheory.NumberField.Global.Orders.Maximal
import TauCeti.RingTheory.FractionalIdeal.Operations

/-!
# Gauss-cycle ordinary class-number certificates for real quadratic fields

Small-domain computable certificates proving exact values of `classNumberQuad d` (`h_d`),
`Squarefree (d : ℤ)`, and `NumberField.ramifiedPrimes (QuadField d)` for square-free integers
`d > 1` in *Machine learning class numbers of real quadratic fields* (`arXiv:2209.09283v1`),
without Pell-equation search, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2209.09283».hasNegOneNormUnit_numberFieldOrder_iff_exists_iterate`:
  Gauss-cycle criterion for negative-norm units in `numberFieldOrder D hD`.
* `Papers.«arxiv-2209.09283».GaussCycleDecomposition`,
  `Papers.«arxiv-2209.09283».classNumberQuad_eq_of_gaussCycleDecomposition`,
  `Papers.«arxiv-2209.09283».quadWitness_of_check`.
* `Papers.«arxiv-2209.09283».ramifiedPrimes_quadField_eq_primeFactors`.

## Source correspondence

* `MLCN.tex` (`arXiv:2209.09283v1`), Section 2.2 (lines 308, 323,
  334, 355), Section 3.1 (`\label{tab:g123}`, lines 439–450), and Section 3.4
  (`\label{tab:collision}`, lines 587–603).
-/

public section

open Finset Matrix NumberField TauCeti
open TauCeti.BinaryQuadraticForm TauCeti.GlobalNumberFields TauCeti.QuadraticOrder
open scoped MatrixGroups NumberField

namespace Papers.arxiv_2209_09283

/-! ### Bridging `classNumberQuad d` to `Pic` and `NarrowPic` of `numberFieldOrder` -/

/-- Kernel-exposed formula for `quadDisc d`. -/
@[expose] def quadDiscExplicit (d : ℤ) : ℤ := if d % 4 == 1 then d else 4 * d
/-- Agreement between `quadDisc` and `quadDiscExplicit`. -/
theorem quadDisc_eq_explicit (d : ℤ) : quadDisc d = quadDiscExplicit d := by
  rw [quadDisc_def, quadDiscExplicit]; by_cases h : d % 4 = 1 <;> simp [h]
/-- A square-free integer `d > 1` is not a square in `ℤ`. -/
theorem not_isSquare_of_squarefree_gt_one {d : ℤ} (hsf : Squarefree d) (hd : 1 < d) :
    ¬ IsSquare d := by
  rintro ⟨r, rfl⟩; rcases Int.isUnit_iff.mp (hsf r dvd_rfl) with rfl | rfl <;> omega

private lemma not_isSquare_quadDisc {d : ℤ} (hsf : Squarefree d) (hd : 1 < d) :
    ¬ IsSquare (quadDisc d) := by
  have hnsd := not_isSquare_of_squarefree_gt_one hsf hd
  rw [quadDisc_def]; split_ifs; · exact hnsd
  rintro ⟨k, hk⟩; have hq : k = 2 * (k / 2) + k % 2 := (Int.mul_ediv_add_emod k 2).symm
  rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with hr | hr
  · exact hnsd ⟨k / 2, by rw [hq, hr] at hk; linarith⟩
  · have : 4 * d = 4 * ((k / 2) * (k / 2) + k / 2) + 1 := by rw [hq, hr] at hk; linarith
    omega

private noncomputable def quadDiscFieldEquiv (d : ℤ) :
    QuadraticAlgebra ℚ (quadDisc d : ℚ) 0 ≃ₐ[ℚ] QuadField d :=
  let u : ℚˣ := if d % 4 = 1 then 1 else Units.mk0 2 two_ne_zero
  QuadraticAlgebra.changeGeneratorEquiv (d : ℚ) 0 u 0
    (by dsimp only [u]; rw [quadDisc_def]
        split_ifs <;> simp only [Units.val_one, Units.val_mk0, mul_zero, sub_zero] <;>
          push_cast <;> ring) (by simp)

private lemma card_pic_and_pos_discr {d : ℤ} (hsf : Squarefree d) (hd : 1 < d)
    (hD : quadDisc d % 4 = 0 ∨ quadDisc d % 4 = 1) [Fact (¬ IsSquare (quadDisc d))] :
    Nat.card (Pic (numberFieldOrder (quadDisc d) hD)) = classNumberQuad d ∧
      0 < NumberField.discr (QuadraticAlgebra ℚ (quadDisc d : ℚ) 0) := by
  have : Fact (¬ IsSquare d) := ⟨not_isSquare_of_squarefree_gt_one hsf hd⟩
  set K := QuadraticAlgebra ℚ (quadDisc d : ℚ) 0
  have hmax : numberFieldOrder (quadDisc d) hD = maximalNumberFieldOrder K :=
    (numberFieldOrder_eq_maximal_iff (quadDisc d) hD).mpr (isFundamentalDiscr_quadDisc hsf)
  refine ⟨?_, ?_⟩
  · rw [hmax, Nat.card_congr (maximalOrderPicEquiv K).toEquiv, Nat.card_eq_fintype_card,
      classNumberQuad_eq]; exact RingEquiv.classNumber_eq (quadDiscFieldEquiv d).toRingEquiv
  · rw [(((numberFieldOrder (quadDisc d) hD).discr_eq_discr_iff.mpr hmax).symm.trans
      (numberFieldOrder_discr (quadDisc d) hD))]; exact quadDisc_pos_of_pos (by omega)

private lemma classNumberQuad_eq_of_hasNegOneNormUnit {d : ℤ} (hsf : Squarefree d) (hd : 1 < d)
    (hD : quadDisc d % 4 = 0 ∨ quadDisc d % 4 = 1) [Fact (¬ IsSquare (quadDisc d))]
    (hneg : (numberFieldOrder (quadDisc d) hD).HasNegOneNormUnit) :
    classNumberQuad d = Nat.card (NarrowPic (numberFieldOrder (quadDisc d) hD)) := by
  obtain ⟨hpic, hpos⟩ := card_pic_and_pos_discr hsf hd hD
  rw [(NumberFieldOrder.card_narrowPic_eq_card_pic_iff_hasNegOneNormUnit
    (QuadraticAlgebra.finrank_eq_two _ 0) hpos _).mpr hneg, hpic]
private lemma two_mul_classNumberQuad_eq_of_not_hasNegOneNormUnit {d : ℤ} (hsf : Squarefree d)
    (hd : 1 < d) (hD : quadDisc d % 4 = 0 ∨ quadDisc d % 4 = 1) [Fact (¬ IsSquare (quadDisc d))]
    (hneg : ¬ (numberFieldOrder (quadDisc d) hD).HasNegOneNormUnit) :
    2 * classNumberQuad d = Nat.card (NarrowPic (numberFieldOrder (quadDisc d) hD)) := by
  obtain ⟨hpic, hpos⟩ := card_pic_and_pos_discr hsf hd hD
  rw [NumberFieldOrder.card_narrowPic_eq_two_mul_card_pic
    (QuadraticAlgebra.finrank_eq_two _ 0) hpos _ hneg, hpic]

/-! ### Principal Gauss reduced forms and the negative-norm unit criterion -/

/-- Middle coefficient `b₀` of the canonical Gauss reduced principal form of discriminant `D`. -/
def principalFormB (D : ℤ) : ℤ := if Int.sqrt D % 2 = D % 2 then Int.sqrt D else Int.sqrt D - 1
/-- Definitional formula for `principalFormB`. -/
theorem principalFormB_def (D : ℤ) :
    principalFormB D = if Int.sqrt D % 2 = D % 2 then Int.sqrt D else Int.sqrt D - 1 := by rfl
/-- Canonical positive-leading Gauss reduced principal form `⟨1, b₀, (b₀² - D) / 4⟩`. -/
def principalReducedForm (D : ℤ) : BinaryQuadraticForm ℤ :=
  ⟨1, principalFormB D, (principalFormB D ^ 2 - D) / 4⟩
/-- Definitional formula for `principalReducedForm`. -/
theorem principalReducedForm_def (D : ℤ) :
    principalReducedForm D = ⟨1, principalFormB D, (principalFormB D ^ 2 - D) / 4⟩ := by rfl
/-- Canonical negative-leading Gauss reduced principal form `⟨-1, b₀, -(b₀² - D) / 4⟩`. -/
def negPrincipalReducedForm (D : ℤ) : BinaryQuadraticForm ℤ :=
  ⟨-1, principalFormB D, -((principalFormB D ^ 2 - D) / 4)⟩
/-- Definitional formula for `negPrincipalReducedForm`. -/
theorem negPrincipalReducedForm_def (D : ℤ) :
    negPrincipalReducedForm D = ⟨-1, principalFormB D, -((principalFormB D ^ 2 - D) / 4)⟩ := by rfl

private lemma four_dvd_sq_principalFormB_sub {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) :
    4 ∣ principalFormB D ^ 2 - D := by
  have hmod2 : principalFormB D % 2 = D % 2 := by
    rw [principalFormB_def]; split_ifs with h; exacts [h, by omega]
  have hq : principalFormB D = 2 * (principalFormB D / 2) + principalFormB D % 2 :=
    (Int.mul_ediv_add_emod (principalFormB D) 2).symm
  have hexp : principalFormB D ^ 2 =
      4 * ((principalFormB D / 2) ^ 2 + (principalFormB D / 2) * (D % 2)) + (D % 2) ^ 2 := by
    nth_rw 1 [hq]; rw [hmod2]; ring
  rcases hD with h0 | h1
  · have hd2 : D % 2 = 0 := by omega
    exact Int.dvd_of_emod_eq_zero (by rw [hexp, hd2]; omega)
  · have hd2 : D % 2 = 1 := by omega
    exact Int.dvd_of_emod_eq_zero (by rw [hexp, hd2]; omega)

private lemma unit_principal_mem_primitiveGaussReducedForms {D : ℤ} (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hD : D % 4 = 0 ∨ D % 4 = 1) (hD5 : 5 ≤ D) (hns : ¬ IsSquare D) :
    (⟨ε, principalFormB D, ε * ((principalFormB D ^ 2 - D) / 4)⟩ : BinaryQuadraticForm ℤ) ∈
      primitiveGaussReducedForms D := by
  set f : BinaryQuadraticForm ℤ := ⟨ε, principalFormB D, ε * ((principalFormB D ^ 2 - D) / 4)⟩
  obtain ⟨k, hk⟩ := four_dvd_sq_principalFormB_sub hD
  have hdiv : (principalFormB D ^ 2 - D) / 4 = k := by
    rw [hk, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> rfl
  have hdisc : f.discrim = D := by
    simp only [f, discrim_def, discrim, hdiv]
    calc principalFormB D ^ 2 - 4 * ε * (ε * k) = principalFormB D ^ 2 - 4 * (ε * ε) * k := by ring
      _ = D := by rw [hε2]; linarith
  have hs2 : 2 ≤ Int.sqrt D := by
    rw [Int.sqrt]; exact_mod_cast Nat.le_sqrt.mpr (show 2 * 2 ≤ D.toNat by omega)
  rw [mem_primitiveGaussReducedForms]
  refine ⟨hdisc, ?_, by rcases hε with rfl | rfl <;> simp [f, isPrimitive_iff, content_def]⟩
  rw [isGaussReduced_iff_le_sqrt (hdisc ▸ hns), hdisc]
  have habs : |f.a| = 1 := by rcases hε with rfl | rfl <;> simp [f]
  simp only [f, habs, mul_one, principalFormB_def]; split_ifs <;> omega

/-- `principalReducedForm D` belongs to `primitiveGaussReducedForms D` for nonsquare `D ≥ 5`. -/
theorem principalReducedForm_mem_primitiveGaussReducedForms {D : ℤ}
    (hD : D % 4 = 0 ∨ D % 4 = 1) (hD5 : 5 ≤ D) (hns : ¬ IsSquare D) :
    principalReducedForm D ∈ primitiveGaussReducedForms D := by
  simpa [principalReducedForm_def] using
    unit_principal_mem_primitiveGaussReducedForms 1 (Or.inl rfl) hD hD5 hns
/-- `negPrincipalReducedForm D` belongs to `primitiveGaussReducedForms D` for nonsquare `D ≥ 5`. -/
theorem negPrincipalReducedForm_mem_primitiveGaussReducedForms {D : ℤ}
    (hD : D % 4 = 0 ∨ D % 4 = 1) (hD5 : 5 ≤ D) (hns : ¬ IsSquare D) :
    negPrincipalReducedForm D ∈ primitiveGaussReducedForms D := by
  simpa [negPrincipalReducedForm_def] using
    unit_principal_mem_primitiveGaussReducedForms (-1) (Or.inr rfl) hD hD5 hns

private lemma exists_smul_unit_forms_iff_hasNegOneNormUnit {D : ℤ}
    (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)] (hpos : 0 < D) {b₀ c₀ : ℤ}
    (hb₀ : b₀ ^ 2 - 4 * c₀ = D) :
    (∃ γ : SL(2, ℤ), γ • (⟨1, b₀, c₀⟩ : BinaryQuadraticForm ℤ) = ⟨-1, b₀, -c₀⟩) ↔
      (numberFieldOrder D hD).HasNegOneNormUnit := by
  set f₀ : BinaryQuadraticForm ℤ := ⟨1, b₀, c₀⟩
  set g₀ : BinaryQuadraticForm ℤ := ⟨-1, b₀, -c₀⟩
  set K := QuadraticAlgebra ℚ (D : ℚ) 0; set O := numberFieldOrder D hD
  have hf₀ : f₀.discrim = D := by simp [f₀, discrim_def, discrim, hb₀]
  have hg₀ : g₀.discrim = D := by simp [g₀, discrim_def, discrim]; linarith
  have hpf₀ : f₀.IsPrimitive := by simp [f₀, isPrimitive_iff, content_def]
  have hpg₀ : g₀.IsPrimitive := by simp [g₀, isPrimitive_iff, content_def]
  rw [← narrowPicClass_eq_narrowPicClass_iff_of_pos D hpos hf₀ hpf₀ hg₀ hpg₀]
  have hcf₀ : f₀.narrowPicClass D hf₀ hpf₀ = 1 := by
    rw [narrowPicClass_def, orientedInvertibleFractionalIdeal_def,
      invertibleFractionalIdeal_eq_one_of_isUnit_a f₀ D hf₀ hpf₀ isUnit_one, mul_one,
      idealSignFactor_of_a_pos f₀ D (by simp [f₀]), map_one, map_one]
  have hcg₀ : g₀.narrowPicClass D hg₀ hpg₀ = NarrowPic.mkPrincipal O (g₀.idealSignFactor D) := by
    rw [narrowPicClass_def, orientedInvertibleFractionalIdeal_def,
      invertibleFractionalIdeal_eq_one_of_isUnit_a g₀ D hg₀ hpg₀ isUnit_one.neg, mul_one]
    exact (NarrowPic.mkPrincipal_apply O (g₀.idealSignFactor D)).symm
  rw [hcf₀, hcg₀, eq_comm]
  have hng : Algebra.norm ℚ (g₀.idealSignFactor D : K) = -(D : ℚ) := by
    rw [norm_idealSignFactor]; simp [g₀]
  refine ⟨fun hmk ↦ ?_, fun ⟨ε, hε⟩ ↦ ?_⟩
  · by_contra hno
    refine NarrowPic.mkPrincipal_ne_one_of_norm_neg O (fun u ↦ ?_)
      (by rw [hng]; exact neg_lt_zero.mpr (Int.cast_pos.mpr hpos)) hmk
    rcases O.norm_rat_unit_eq_one_or_neg_one u with h1 | hm1
    exacts [by linarith, absurd ⟨u, hm1⟩ hno]
  · set u : Kˣ := Units.map (algebraMap O.toSubalgebra K : O.toSubalgebra →* K) ε
    have hu_mk : NarrowPic.mkPrincipal O u = 1 := by
      rw [NarrowPic.mkPrincipal_apply, (FractionalIdeal.toPrincipalIdeal_eq_one_iff u).mpr ⟨ε, rfl⟩,
        map_one]
    rw [show NarrowPic.mkPrincipal O (g₀.idealSignFactor D) =
        NarrowPic.mkPrincipal O (g₀.idealSignFactor D * u⁻¹) by
      rw [map_mul, map_inv, hu_mk, inv_one, mul_one]]
    refine NarrowPic.mkPrincipal_eq_one_of_norm_pos O (QuadraticAlgebra.finrank_eq_two (D : ℚ) 0) ?_
    have h1 : Algebra.norm ℚ (u : K) * Algebra.norm ℚ ((u⁻¹ : Kˣ) : K) = 1 := by
      rw [← map_mul]; simp
    have hu_n : Algebra.norm ℚ (u : K) = -1 := hε
    have hinv : Algebra.norm ℚ ((u⁻¹ : Kˣ) : K) = -1 := by rw [hu_n] at h1; linarith
    rw [Units.val_mul, map_mul, hng, hinv, mul_neg_one, neg_neg]; exact Int.cast_pos.mpr hpos

/-- **Gauss-cycle negative-norm unit criterion.** For nonsquare `D ≥ 5` with `D ≡ 0, 1 (mod 4)`,
`numberFieldOrder D hD` contains a unit of norm `-1` iff an iterate of `reductionStep` sends
`principalReducedForm D` to `negPrincipalReducedForm D`. -/
theorem hasNegOneNormUnit_numberFieldOrder_iff_exists_iterate {D : ℤ}
    (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)] (hD5 : 5 ≤ D) :
    (numberFieldOrder D hD).HasNegOneNormUnit ↔
      ∃ n : ℕ, (reductionStep^[n]) (principalReducedForm D) = negPrincipalReducedForm D := by
  have hns : ¬ IsSquare D := Fact.out
  have hf_mem := principalReducedForm_mem_primitiveGaussReducedForms hD hD5 hns
  have hg_mem := negPrincipalReducedForm_mem_primitiveGaussReducedForms hD hD5 hns
  have hb₀ : principalFormB D ^ 2 - 4 * ((principalFormB D ^ 2 - D) / 4) = D := by
    have hdisc := (mem_primitiveGaussReducedForms.mp hf_mem).1
    simp only [principalReducedForm_def, discrim_def, discrim] at hdisc; linarith
  rw [← exists_smul_unit_forms_iff_hasNegOneNormUnit hD (by omega) hb₀]
  let f' : primitiveGaussReducedForms D := ⟨principalReducedForm D, hf_mem⟩
  let g' : primitiveGaussReducedForms D := ⟨negPrincipalReducedForm D, hg_mem⟩
  change (∃ γ : SL(2, ℤ), γ • (f' : BinaryQuadraticForm ℤ) = g') ↔ _
  rw [exists_smul_eq_iff_sameCycle_primitiveReductionPerm,
    sameCycle_primitiveReductionPerm_iff_exists_iterate]

/-! ### Small-domain primality, square-freeness, ramified primes, and divisor generation -/

/-- Bounded trial-division helper testing divisors `k, k + 1, …` up to `k * k > p`. -/
@[expose] def noDivisorsFrom (p k : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 => if decide (p < k * k) then true else (p % k != 0) && noDivisorsFrom p (k + 1) fuel
private lemma noDivisorsFrom_sound {p k fuel m : ℕ} (h : noDivisorsFrom p k fuel = true)
    (hkm : k ≤ m) (hmsq : m * m ≤ p) : p % m ≠ 0 := by
  induction fuel generalizing k with
  | zero => simp [noDivisorsFrom] at h
  | succ fuel ih =>
    have hnotlt : ¬ p < k * k := by nlinarith
    simp only [noDivisorsFrom, hnotlt, decide_false, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases eq_or_lt_of_le hkm with rfl | hlt; exacts [h.1, ih h.2 (by omega)]

/-- Small-domain computable primality check testing trial divisors up to `⌊√p⌋` (`fuel = 60`). -/
@[expose] def isPrimeBool (p : ℕ) : Bool := decide (2 ≤ p) && noDivisorsFrom p 2 60
/-- Soundness of `isPrimeBool`. -/
theorem isPrimeBool_eq_true {p : ℕ} (hp : isPrimeBool p = true) : p.Prime := by
  simp only [isPrimeBool, Bool.and_eq_true, decide_eq_true_eq] at hp
  by_contra hnp; have hm_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
  exact noDivisorsFrom_sound hp.2 hm_prime.two_le
    (by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp)
    (Nat.dvd_iff_mod_eq_zero.mp p.minFac_dvd)

/-- Checks that `ps` is a strictly increasing list of primes all greater than `bound`. -/
@[expose] def allPrimesAbove : List ℕ → ℕ → Bool
  | [], _ => true
  | p :: ps, bound => decide (bound < p) && isPrimeBool p && allPrimesAbove ps p
private lemma gt_of_allPrimesAbove {ps : List ℕ} {bound : ℕ}
    (h : allPrimesAbove ps bound = true) : ∀ q ∈ ps, bound < q ∧ q.Prime := by
  induction ps generalizing bound with
  | nil => simp
  | cons p rest ih =>
    simp only [allPrimesAbove, Bool.and_eq_true, decide_eq_true_eq] at h
    intro q hq; rcases List.mem_cons.mp hq with rfl | hqr
    · exact ⟨h.1.1, isPrimeBool_eq_true h.1.2⟩
    · obtain ⟨hlt, hpr⟩ := ih h.2 q hqr; exact ⟨lt_trans h.1.1 hlt, hpr⟩

/-- Small-domain computable certificate that `d > 1` is a product of strictly increasing primes. -/
@[expose] def checkSquarefreeNat (d : ℕ) (ps : List ℕ) : Bool :=
  decide (1 < d) && allPrimesAbove ps 1 && (ps.prod == d)
private lemma squarefree_of_allPrimesAbove {ps : List ℕ} {bound : ℕ}
    (h : allPrimesAbove ps bound = true) : Squarefree ps.prod := by
  induction ps generalizing bound with
  | nil => exact squarefree_one
  | cons p rest ih =>
    simp only [allPrimesAbove, Bool.and_eq_true, decide_eq_true_eq] at h
    have hp := isPrimeBool_eq_true h.1.2
    have hcop : p.Coprime rest.prod := Nat.coprime_list_prod_right_iff.mpr fun q hq ↦ by
      obtain ⟨hlt, hqp⟩ := gt_of_allPrimesAbove h.2 q hq
      exact (Nat.coprime_primes hp hqp).mpr (ne_of_lt hlt)
    rw [List.prod_cons]; exact Nat.squarefree_mul_iff.mpr ⟨hcop, hp.squarefree, ih h.2⟩
/-- Soundness of `checkSquarefreeNat` for `Squarefree (d : ℤ)`. -/
theorem squarefree_intCast_of_checkSquarefreeNat {d : ℕ} {ps : List ℕ}
    (h : checkSquarefreeNat d ps = true) : Squarefree (d : ℤ) := by
  simp only [checkSquarefreeNat, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact h.2 ▸ Int.squarefree_natCast.mpr (squarefree_of_allPrimesAbove h.1.2)
/-- Soundness of `checkSquarefreeNat` for `1 < (d : ℤ)`. -/
theorem one_lt_intCast_of_checkSquarefreeNat {d : ℕ} {ps : List ℕ}
    (h : checkSquarefreeNat d ps = true) : (1 : ℤ) < d := by
  simp only [checkSquarefreeNat, Bool.and_eq_true, decide_eq_true_eq] at h; exact_mod_cast h.1.1

/-- Generates all positive divisors from a prime-power factorization `[(p₁, e₁), ...]`. -/
@[expose] def divisorsFromPrimePowers : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | pe :: rest =>
    (List.range (pe.2 + 1)).flatMap fun k ↦ (divisorsFromPrimePowers rest).map fun m ↦ pe.1 ^ k * m
/-- Checks that `pes` is a prime-power factorization of `n`. -/
@[expose] def validPrimePowers (pes : List (ℕ × ℕ)) (n : ℕ) : Bool :=
  pes.all (fun pe ↦ isPrimeBool pe.1) && ((pes.map fun pe ↦ pe.1 ^ pe.2).prod == n)
private lemma mem_divisorsFromPrimePowers_of_dvd {pes : List (ℕ × ℕ)} {n m : ℕ}
    (hv : validPrimePowers pes n = true) (hm : m ∣ n) : m ∈ divisorsFromPrimePowers pes := by
  simp only [validPrimePowers, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hv
  obtain ⟨hpr, rfl⟩ := hv
  induction pes generalizing m with
  | nil => simp [divisorsFromPrimePowers, Nat.eq_one_of_dvd_one hm]
  | cons pe rest ih =>
    simp only [List.map_cons, List.prod_cons] at hm
    obtain ⟨m₁, m₂, hm₁, hm₂, rfl⟩ := Nat.dvd_mul.mp hm
    obtain ⟨k, hk, rfl⟩ :=
      (Nat.dvd_prime_pow (isPrimeBool_eq_true (hpr _ List.mem_cons_self))).mp hm₁
    simp only [divisorsFromPrimePowers, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨k, by omega, m₂, ih (fun q hq ↦ hpr q (List.mem_cons_of_mem _ hq)) hm₂, rfl⟩

/-- The rational primes ramified in `QuadField d` (`d > 1` square-free) are the prime factors of
`(quadDisc d).natAbs` (Section 2.2, line 291). -/
theorem ramifiedPrimes_quadField_eq_primeFactors {d : ℤ} (hsf : Squarefree d) (hd : 1 < d)
    [Fact (¬ IsSquare d)] :
    NumberField.ramifiedPrimes (QuadField d) = ↑((quadDisc d).natAbs.primeFactors) := by
  have hne : (quadDisc d).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (quadDisc_pos_of_pos (by omega)).ne'
  ext p; simp only [Finset.mem_coe, Nat.mem_primeFactors, ne_eq, hne, not_false_eq_true, and_true]
  refine ⟨fun hp ↦ ?_, fun ⟨hp, hdvd⟩ ↦ ?_⟩
  · have hpr := NumberField.prime_of_mem_ramifiedPrimes hp
    exact ⟨hpr, Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr
      ((zetaCoeffQuad_prime_eq_one_iff_dvd d hpr).mp
        ((zetaCoeffQuad_prime_eq_one_iff_mem_ramifiedPrimes hsf hpr).mpr hp)))⟩
  · exact (zetaCoeffQuad_prime_eq_one_iff_mem_ramifiedPrimes hsf hp).mp
      ((zetaCoeffQuad_prime_eq_one_iff_dvd d hp).mpr
        (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdvd)))

/-! ### Computable Gauss cycle decomposition certificate -/

/-- Explicit certificate decomposing `primitiveGaussReducedForms (quadDisc d)` into cycles. -/
structure GaussCycleDecomposition where
  /-- Floor square root `⌊√D⌋` of `D = quadDisc d`. -/
  s : ℕ
  /-- Prime-power factorizations `(b, [(p₁, e₁), ...])` of `((D - b²) / 4).toNat`. -/
  bFactors : List (ℤ × List (ℕ × ℕ))
  /-- Disjoint cycles of `reductionStepExplicit D`, with `cycles[0]` starting at `f₀`. -/
  cycles : List (List (BinaryQuadraticForm ℤ))

/-- Kernel-exposed equality test on `BinaryQuadraticForm ℤ`. -/
@[expose] def formEq (f g : BinaryQuadraticForm ℤ) : Bool :=
  (f.a == g.a) && (f.b == g.b) && (f.c == g.c)
/-- Kernel-exposed list equality test on `List (BinaryQuadraticForm ℤ)`. -/
@[expose] def formListEq : List (BinaryQuadraticForm ℤ) → List (BinaryQuadraticForm ℤ) → Bool
  | [], [] => true | [], _ :: _ => false | _ :: _, [] => false
  | x :: xs, y :: ys => formEq x y && formListEq xs ys
/-- Expected list of middle coefficients `b ∈ [1, s]` satisfying `b ≡ D (mod 2)`. -/
@[expose] def validMiddleCoeffs (D : ℤ) (s : ℕ) : List ℤ :=
  if D % 2 == 0 then (List.range (s / 2)).map fun k ↦ ((2 * (k + 1) : ℕ) : ℤ)
  else (List.range ((s + 1) / 2)).map fun k ↦ ((2 * k + 1 : ℕ) : ℤ)
/-- Candidate primitive Gauss reduced forms at middle coefficient `b`. -/
@[expose] def reducedFormsAtB (D b : ℤ) (pes : List (ℕ × ℕ)) : List (BinaryQuadraticForm ℤ) :=
  let divs := divisorsFromPrimePowers pes
  ((divs.map fun m : ℕ ↦ (⟨(m : ℤ), b, (b ^ 2 - D) / (4 * (m : ℤ))⟩ : BinaryQuadraticForm ℤ)) ++
    (divs.map fun m : ℕ ↦ (⟨-(m : ℤ), b, (b ^ 2 - D) / (4 * -(m : ℤ))⟩ : BinaryQuadraticForm ℤ)))
    |>.filter (isPrimitiveGaussReducedBool D)
/-- Strict lexicographic comparison on `BinaryQuadraticForm ℤ`. -/
@[expose] def formLexLt (f g : BinaryQuadraticForm ℤ) : Bool :=
  decide (f.a < g.a ∨ (f.a = g.a ∧ (f.b < g.b ∨ (f.b = g.b ∧ f.c < g.c))))
/-- Fuel-bounded structural merge of two sorted form lists (`Nat.rec`). -/
@[expose] def mergeFormsFuel :
    ℕ → List (BinaryQuadraticForm ℤ) → List (BinaryQuadraticForm ℤ) → List (BinaryQuadraticForm ℤ)
  | 0, xs, ys => xs ++ ys | _ + 1, [], ys => ys | _ + 1, x :: xs, [] => x :: xs
  | fuel + 1, x :: xs, y :: ys =>
    if formLexLt x y then x :: mergeFormsFuel fuel xs (y :: ys)
    else y :: mergeFormsFuel fuel (x :: xs) ys
/-- Splits a list of forms into alternating sublists for merge sort (`List.rec`). -/
@[expose] def splitEvensOdds :
    List (BinaryQuadraticForm ℤ) → List (BinaryQuadraticForm ℤ) × List (BinaryQuadraticForm ℤ)
  | [] => ([], [])
  | x :: rest => match rest with
    | [] => ([x], []) | y :: tail => let p := splitEvensOdds tail; (x :: p.1, y :: p.2)
/-- Fuel-bounded `O(N log N)` merge sort on `List (BinaryQuadraticForm ℤ)` (`Nat.rec`). -/
@[expose] def mergeSortForms : ℕ → List (BinaryQuadraticForm ℤ) → List (BinaryQuadraticForm ℤ)
  | 0, xs => xs
  | fuel + 1, xs => match xs with
    | [] => [] | [x] => [x]
    | _ => let p := splitEvensOdds xs
           mergeFormsFuel 250 (mergeSortForms fuel p.1) (mergeSortForms fuel p.2)
/-- Computable strict-increase check on a list of forms under `formLexLt`. -/
@[expose] def isStrictlyIncreasingForm : List (BinaryQuadraticForm ℤ) → Bool
  | [] => true
  | f :: rest =>
    match rest with | [] => true | g :: _ => formLexLt f g && isStrictlyIncreasingForm rest
/-- Kernel-exposed Gauss reduction step taking the pre-verified `s = ⌊√D⌋`. -/
@[expose] def reductionStepWithSqrt (s : ℤ) (f : BinaryQuadraticForm ℤ) : BinaryQuadraticForm ℤ :=
  ⟨f.c, s - (s + f.b) % (2 * f.c),
    f.c * ((s + f.b) / (2 * f.c)) ^ 2 - f.b * ((s + f.b) / (2 * f.c)) + f.a⟩
/-- Linear-time check that `l` steps by `reductionStepWithSqrt s` back to `first`. -/
@[expose] def isCycleSteps (s : ℤ) (first : BinaryQuadraticForm ℤ) :
    List (BinaryQuadraticForm ℤ) → Bool
  | [] => false
  | x :: rest => match rest with
    | [] => formEq (reductionStepWithSqrt s x) first
    | y :: _ => formEq (reductionStepWithSqrt s x) y && isCycleSteps s first rest
/-- Checks that `cyc` is a non-empty closed cycle of `reductionStepWithSqrt s`. -/
@[expose] def isCycleClosed (s : ℤ) : List (BinaryQuadraticForm ℤ) → Bool
  | [] => false | first :: rest => isCycleSteps s first (first :: rest)

/-- Full computable verification of a `GaussCycleDecomposition` for `d : ℤ`. -/
@[expose] def checkGaussCycleDecomposition (d : ℤ) (decomp : GaussCycleDecomposition) : Bool :=
  let D := quadDiscExplicit d; let sZ : ℤ := decomp.s
  let b0 : ℤ := if sZ % 2 == D % 2 then sZ else sZ - 1
  let f0 : BinaryQuadraticForm ℤ := ⟨1, b0, (b0 ^ 2 - D) / 4⟩
  let genForms := decomp.bFactors.flatMap fun bp ↦ reducedFormsAtB D bp.1 bp.2
  let flat := decomp.cycles.flatten; let sortedCyc := mergeSortForms 8 flat
  decide (sZ ^ 2 < D ∧ D < (sZ + 1) ^ 2) &&
    (decomp.bFactors.map Prod.fst == validMiddleCoeffs D decomp.s) &&
    decomp.bFactors.all (fun bp ↦ validPrimePowers bp.2 ((D - bp.1 ^ 2) / 4).toNat) &&
    (match decomp.cycles with | (first :: _) :: _ => formEq first f0 | _ => false) &&
    decomp.cycles.all (isCycleClosed sZ) && flat.all (isPrimitiveGaussReducedBool D) &&
    isStrictlyIncreasingForm sortedCyc && formListEq sortedCyc (mergeSortForms 8 genForms)

/-- Extracted ordinary class number `h_d` from a verified `GaussCycleDecomposition`. -/
@[expose] def computedClassNumber (d : ℤ) (decomp : GaussCycleDecomposition) : ℕ :=
  let D := quadDiscExplicit d; let sZ : ℤ := decomp.s
  let b0 : ℤ := if sZ % 2 == D % 2 then sZ else sZ - 1
  let g0 : BinaryQuadraticForm ℤ := ⟨-1, b0, -((b0 ^ 2 - D) / 4)⟩
  match decomp.cycles with
  | [] => 0
  | c₀ :: _ => if c₀.any (formEq g0) then decomp.cycles.length else decomp.cycles.length / 2

private lemma formEq_iff {f g : BinaryQuadraticForm ℤ} : formEq f g = true ↔ f = g := by
  cases f; cases g; simp [formEq, and_assoc]
private lemma formListEq_iff {xs ys : List (BinaryQuadraticForm ℤ)} :
    formListEq xs ys = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [formListEq]
  | cons x xs ih => cases ys <;> simp [formListEq, formEq_iff, ih]
private lemma splitEvensOdds_perm :
    ∀ xs : List (BinaryQuadraticForm ℤ),
      ((splitEvensOdds xs).1 ++ (splitEvensOdds xs).2).Perm xs
  | [] => .nil | [x] => .refl [x]
  | x :: y :: rest => (List.perm_middle.trans ((splitEvensOdds_perm rest).cons y)).cons x
private lemma mergeSortForms_perm (fuel : ℕ) :
    ∀ xs : List (BinaryQuadraticForm ℤ), (mergeSortForms fuel xs).Perm xs := by
  have hmerge : ∀ k xs ys, (mergeFormsFuel k xs ys).Perm (xs ++ ys) := by
    intro k; induction k with
    | zero => intro xs ys; exact .refl _
    | succ k ih =>
      intro xs ys; rcases xs with _ | ⟨x, xs⟩; · exact .refl _
      rcases ys with _ | ⟨y, ys⟩; · simp [mergeFormsFuel]
      rw [mergeFormsFuel]; split_ifs
      exacts [(ih xs (y :: ys)).cons x, ((ih (x :: xs) ys).cons y).trans List.perm_middle.symm]
  induction fuel with
  | zero => intro xs; exact .refl xs
  | succ fuel ih =>
    intro xs; rcases xs with _ | ⟨x, _ | ⟨y, rest⟩⟩
    exacts [.nil, .refl [x],
      (hmerge 250 _ _).trans (((ih _).append (ih _)).trans (splitEvensOdds_perm (x :: y :: rest)))]

private lemma nodup_of_isStrictlyIncreasingForm {l : List (BinaryQuadraticForm ℤ)}
    (h : isStrictlyIncreasingForm l = true) : l.Nodup := by
  have hlt : ∀ {x : BinaryQuadraticForm ℤ} {xs : List (BinaryQuadraticForm ℤ)},
      isStrictlyIncreasingForm (x :: xs) = true → ∀ y ∈ xs, formLexLt x y = true := by
    intro x xs hxs; induction xs generalizing x with
    | nil => simp
    | cons z tail ih =>
      simp only [isStrictlyIncreasingForm, Bool.and_eq_true] at hxs
      intro y hy; rcases List.mem_cons.mp hy with rfl | hyt; · exact hxs.1
      have h1 := hxs.1; have h2 := ih hxs.2 y hyt
      simp only [formLexLt, decide_eq_true_eq] at h1 h2 ⊢; omega
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    refine List.nodup_cons.mpr ⟨fun hx ↦ by have := hlt h x hx; simp [formLexLt] at this, ih ?_⟩
    cases xs with
    | nil => rfl
    | cons _ _ => simp only [isStrictlyIncreasingForm, Bool.and_eq_true] at h; exact h.2

private lemma sqrt_eq_of_sq_bounds {D : ℤ} {s : ℕ}
    (h : (s : ℤ) ^ 2 < D ∧ D < ((s : ℤ) + 1) ^ 2) : Int.sqrt D = s := by
  have hD : (D.toNat : ℤ) = D := Int.toNat_of_nonneg (by nlinarith)
  have hs_nat : s * s ≤ D.toNat ∧ D.toNat < (s + 1) * (s + 1) :=
    ⟨by exact_mod_cast (show (s : ℤ) * s ≤ (D.toNat : ℤ) by nlinarith),
      by exact_mod_cast (show (D.toNat : ℤ) < ((s + 1 : ℕ) : ℤ) * (s + 1 : ℕ) by
        push_cast; nlinarith)⟩
  rw [Int.sqrt, (Nat.eq_sqrt.mpr hs_nat).symm]

private lemma mem_validMiddleCoeffs {D : ℤ} {s : ℕ} (hD : D % 4 = 0 ∨ D % 4 = 1) {b : ℤ}
    (hb1 : 1 ≤ b) (hbs : b ≤ s) (hdiv4 : (D - b ^ 2) % 4 = 0) : b ∈ validMiddleCoeffs D s := by
  have hqb : b = 2 * (b / 2) + b % 2 := (Int.mul_ediv_add_emod b 2).symm
  have hsq : b ^ 2 = 4 * ((b / 2) ^ 2 + (b / 2) * (b % 2)) + (b % 2) ^ 2 := by
    nth_rw 1 [hqb]; ring
  rw [validMiddleCoeffs]; rcases hD with h0 | h1
  · have hd2 : (D % 2 == 0) = true := by simp; omega
    have hb2 : b % 2 = 0 := (by omega : b % 2 = 0 ∨ b % 2 = 1).resolve_right
      fun ho ↦ by rw [hsq, ho] at hdiv4; omega
    simp only [hd2, ↓reduceIte, List.mem_map, List.mem_range]
    exact ⟨(b / 2 - 1).toNat, by omega, by omega⟩
  · have hd2 : (D % 2 == 0) = false := by simp; omega
    have hb2 : b % 2 = 1 := (by omega : b % 2 = 0 ∨ b % 2 = 1).resolve_left
      fun he ↦ by rw [hsq, he] at hdiv4; omega
    simp only [hd2, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_range]
    exact ⟨(b / 2).toNat, by omega, by omega⟩

private lemma mem_reducedFormsAtB {D : ℤ} {pes : List (ℕ × ℕ)} {f : BinaryQuadraticForm ℤ}
    (hf : f ∈ primitiveGaussReducedForms D)
    (hv : validPrimePowers pes ((D - f.b ^ 2) / 4).toNat = true) :
    f ∈ reducedFormsAtB D f.b pes := by
  obtain ⟨hd, hred, -⟩ := mem_primitiveGaussReducedForms.mp hf
  have hac : f.a * f.c < 0 := (isGaussReduced_iff.mp hred).1
  have hDb : D - f.b ^ 2 = 4 * (-f.a * f.c) := by rw [← hd, discrim_def, discrim]; ring
  have hquot : (D - f.b ^ 2) / 4 = -f.a * f.c := by
    rw [hDb, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hdvd_nat : f.a.natAbs ∣ ((D - f.b ^ 2) / 4).toNat := by
    rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg (by nlinarith), hquot]
    exact dvd_mul_of_dvd_left (Int.dvd_neg.mpr (Int.natCast_dvd.mpr dvd_rfl)) f.c
  have hm_mem := mem_divisorsFromPrimePowers_of_dvd hv hdvd_nat
  have hc_eq : (f.b ^ 2 - D) / (4 * f.a) = f.c := by
    have : f.b ^ 2 - D = 4 * f.a * f.c := by rw [← hd, discrim_def, discrim]; ring
    rw [this, Int.mul_ediv_cancel_left _ (mul_ne_zero (by norm_num) (left_ne_zero_of_mul hac.ne))]
  rw [reducedFormsAtB, List.mem_filter, List.mem_append]
  refine ⟨?_, isPrimitiveGaussReducedBool_eq_true_iff.mpr hf⟩
  rcases Int.natAbs_eq f.a with ha_pos | ha_neg
  · exact Or.inl (List.mem_map.mpr ⟨f.a.natAbs, hm_mem, by rw [← ha_pos, hc_eq]⟩)
  · exact Or.inr (List.mem_map.mpr ⟨f.a.natAbs, hm_mem, by rw [show -(f.a.natAbs : ℤ) = f.a by
      omega, hc_eq]⟩)

private lemma cycleSteps_closed {s : ℤ} {first : BinaryQuadraticForm ℤ}
    {cyc l : List (BinaryQuadraticForm ℤ)} (hfirst : first ∈ cyc) (hsub : ∀ z ∈ l, z ∈ cyc)
    (hstep : isCycleSteps s first l = true) : ∀ z ∈ l, reductionStepWithSqrt s z ∈ cyc := by
  induction l with
  | nil => simp [isCycleSteps] at hstep
  | cons a tail ih =>
    cases tail with
    | nil =>
      simp only [isCycleSteps, formEq_iff] at hstep
      intro z hz; rcases List.mem_singleton.mp hz with rfl; rwa [hstep]
    | cons b rest =>
      simp only [isCycleSteps, Bool.and_eq_true, formEq_iff] at hstep
      intro z hz; rcases List.mem_cons.mp hz with rfl | hzt
      · rw [hstep.1]; exact hsub b (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ih (fun w hw ↦ hsub w (List.mem_cons_of_mem _ hw)) hstep.2 z hzt
private lemma cycleSteps_reachable {s : ℤ} {first a : BinaryQuadraticForm ℤ}
    {tail : List (BinaryQuadraticForm ℤ)} (hstep : isCycleSteps s first (a :: tail) = true) :
    ∀ y ∈ a :: tail, ∃ n : ℕ, (reductionStepWithSqrt s)^[n] a = y := by
  induction tail generalizing a with
  | nil => intro y hy; rcases List.mem_singleton.mp hy with rfl; exact ⟨0, rfl⟩
  | cons b rest ih =>
    simp only [isCycleSteps, Bool.and_eq_true, formEq_iff] at hstep
    intro y hy; rcases List.mem_cons.mp hy with rfl | hyt; · exact ⟨0, rfl⟩
    obtain ⟨n, hn⟩ := ih hstep.2 y hyt
    exact ⟨n + 1, by rw [Function.iterate_succ_apply, hstep.1, hn]⟩
private lemma iterate_mem_of_closed_list {D : ℤ} {cyc : List (BinaryQuadraticForm ℤ)}
    (hclosed : ∀ x ∈ cyc, reductionStepExplicit D x ∈ cyc)
    (hdisc : ∀ x ∈ cyc, x.discrim = D) {x : BinaryQuadraticForm ℤ} (hx : x ∈ cyc) (n : ℕ) :
    (reductionStep^[n]) x ∈ cyc := by
  rw [← reductionStepExplicit_iterate_eq (hdisc x hx) n]
  induction n generalizing x with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih (hclosed x hx)
private lemma nodup_map_of_pairwise_disjoint {α : Type*} {l : List (List α)}
    {f : List α → α} (hdisj : l.Pairwise List.Disjoint) (hmem : ∀ c ∈ l, f c ∈ c) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons c cs ih =>
    obtain ⟨hd, hp⟩ := List.pairwise_cons.mp hdisj
    refine List.nodup_cons.mpr ⟨?_, ih hp fun c' hc' ↦ hmem c' (List.mem_cons_of_mem c hc')⟩
    rw [List.mem_map]; rintro ⟨c', hc', hfc⟩
    exact hd c' hc' (hmem c List.mem_cons_self) (hfc ▸ hmem c' (List.mem_cons_of_mem c hc'))
private lemma disjoint_of_pairwise_ne {α : Type*} {l : List (List α)}
    (hdisj : l.Pairwise List.Disjoint) {c₁ c₂ : List α} (hc₁ : c₁ ∈ l) (hc₂ : c₂ ∈ l)
    (hne : c₁ ≠ c₂) : List.Disjoint c₁ c₂ := by
  induction l with
  | nil => cases hc₁
  | cons x xs ih =>
    obtain ⟨hd, hp⟩ := List.pairwise_cons.mp hdisj
    rcases List.mem_cons.mp hc₁ with rfl | h1 <;> rcases List.mem_cons.mp hc₂ with rfl | h2
    exacts [absurd rfl hne, hd c₂ h2, (hd c₁ h1).symm, ih hp h1 h2]

/-- **Master class-number certificate theorem.** Given a square-free integer `d > 1` and a
verified `GaussCycleDecomposition` for `d`, `classNumberQuad d` equals `computedClassNumber d
decomp`. -/
theorem classNumberQuad_eq_of_gaussCycleDecomposition {d : ℤ} {h : ℕ}
    (hsf : Squarefree d) (hd : 1 < d) (decomp : GaussCycleDecomposition)
    (hcert : checkGaussCycleDecomposition d decomp = true ∧
      computedClassNumber d decomp = h) :
    classNumberQuad d = h := by
  obtain ⟨hchk, rfl⟩ := hcert; set D := quadDisc d
  have hD_exp : quadDiscExplicit d = D := (quadDisc_eq_explicit d).symm
  have hD : D % 4 = 0 ∨ D % 4 = 1 := by
    dsimp only [D]; rw [quadDisc_def]; split_ifs with hm; exacts [Or.inr hm, Or.inl (by omega)]
  have hD5 : 5 ≤ D := by dsimp only [D]; rw [quadDisc_def]; split_ifs <;> omega
  have hns : ¬ IsSquare D := not_isSquare_quadDisc hsf hd
  have : Fact (¬ IsSquare D) := ⟨hns⟩
  simp only [checkGaussCycleDecomposition, hD_exp, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, beq_iff_eq, formListEq_iff] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨hs_bnd, hb_map⟩, hb_fac⟩, hc0_match⟩, hcyc_cl⟩, hflat_red⟩, hinc⟩, hsort_eq⟩ :=
    hchk
  have hs_eq : Int.sqrt D = (decomp.s : ℤ) := sqrt_eq_of_sq_bounds hs_bnd
  have hstep_eq : reductionStepWithSqrt (decomp.s : ℤ) = reductionStepExplicit D := by
    ext f <;> simp [reductionStepWithSqrt, reductionStepExplicit_def, hs_eq]
  obtain ⟨c₀, cs, hcycles_eq⟩ : ∃ c₀ cs, decomp.cycles = c₀ :: cs := by
    cases h : decomp.cycles with | nil => simp [h] at hc0_match | cons c₀ cs => exact ⟨c₀, cs, rfl⟩
  obtain ⟨f_head, c₀_tail, hc₀_eq⟩ : ∃ f_head c₀_tail, c₀ = f_head :: c₀_tail := by
    cases h : c₀ with | nil => simp [hcycles_eq, h] at hc0_match | cons a b => exact ⟨a, b, rfl⟩
  have hf_head_eq : f_head = principalReducedForm D := by
    rw [hcycles_eq, hc₀_eq, formEq_iff] at hc0_match
    exact hc0_match.trans (by rw [principalReducedForm_def, principalFormB_def, hs_eq])
  have hpair_disj : decomp.cycles.Pairwise List.Disjoint :=
    (List.nodup_flatten.mp ((mergeSortForms_perm 8 _).nodup_iff.mp
      (nodup_of_isStrictlyIncreasingForm hinc))).2
  have hflat_mem_red : ∀ f ∈ decomp.cycles.flatten, f ∈ primitiveGaussReducedForms D :=
    fun f hf ↦ isPrimitiveGaussReducedBool_eq_true_iff.mp (hflat_red f hf)
  have hcyc_disc : ∀ c ∈ decomp.cycles, ∀ x ∈ c, x.discrim = D := fun c hc x hx ↦
    (mem_primitiveGaussReducedForms.mp (hflat_mem_red x (List.mem_flatten.mpr ⟨c, hc, hx⟩))).1
  have hcyc_step_closed : ∀ c ∈ decomp.cycles, ∀ x ∈ c, reductionStepExplicit D x ∈ c := by
    intro c hc; have hcl := hcyc_cl c hc; rw [← hstep_eq]
    cases c with
    | nil => simp [isCycleClosed] at hcl
    | cons _ _ => exact cycleSteps_closed List.mem_cons_self (fun _ h ↦ h) hcl
  have hred_mem_flat : ∀ f ∈ primitiveGaussReducedForms D, f ∈ decomp.cycles.flatten := by
    intro f hf; obtain ⟨hfD, hred, -⟩ := mem_primitiveGaussReducedForms.mp hf
    obtain ⟨hb_le, -, -⟩ := (isGaussReduced_iff_le_sqrt (hfD ▸ hns)).mp hred
    rw [hfD, hs_eq] at hb_le
    have hdiv4 : (D - f.b ^ 2) % 4 = 0 := by
      have : D - f.b ^ 2 = 4 * (-f.a * f.c) := by rw [← hfD, discrim_def, discrim]; ring
      omega
    obtain ⟨⟨b', pes⟩, hbp_mem, hb'_eq⟩ :=
      List.mem_map.mp (hb_map.symm ▸ mem_validMiddleCoeffs hD hred.b_pos hb_le hdiv4)
    dsimp only at hb'_eq; subst hb'_eq
    have hf_gen : f ∈ decomp.bFactors.flatMap (fun bp ↦ reducedFormsAtB D bp.1 bp.2) :=
      List.mem_flatMap.mpr ⟨(f.b, pes), hbp_mem, mem_reducedFormsAtB hf (hb_fac (f.b, pes) hbp_mem)⟩
    exact (mergeSortForms_perm 8 _).subset
      (hsort_eq ▸ (mergeSortForms_perm 8 _).symm.subset hf_gen)
  let headFn : List (BinaryQuadraticForm ℤ) → BinaryQuadraticForm ℤ :=
    fun c ↦ c.headD (principalReducedForm D)
  have hhead_mem : ∀ c ∈ decomp.cycles, headFn c ∈ c := by
    intro c hc; have hcl := hcyc_cl c hc
    cases c with | nil => simp [isCycleClosed] at hcl | cons _ _ => exact List.mem_cons_self
  have hnarrow : Nat.card (NarrowPic (numberFieldOrder D hD)) = decomp.cycles.length := by
    rw [← List.length_map (f := headFn),
      ← List.toFinset_card_of_nodup (nodup_map_of_pairwise_disjoint hpair_disj hhead_mem)]
    refine natCard_narrowPic_eq_of_cycles hD (by omega) (decomp.cycles.map headFn).toFinset
      (fun r hr ↦ ?_) (fun f hf ↦ ?_) (fun r₁ hr₁ r₂ hr₂ hne n hn ↦ ?_)
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
      exact hflat_mem_red _ (List.mem_flatten.mpr ⟨c, hc, hhead_mem c hc⟩)
    · obtain ⟨c, hc, hfc⟩ := List.mem_flatten.mp (hred_mem_flat f hf)
      have hcl := hcyc_cl c hc
      cases c with
      | nil => simp [isCycleClosed] at hcl
      | cons a tail =>
        obtain ⟨n, hn⟩ := cycleSteps_reachable hcl f hfc
        rw [hstep_eq,
          reductionStepExplicit_iterate_eq (hcyc_disc (a :: tail) hc a List.mem_cons_self) n] at hn
        exact ⟨a, List.mem_toFinset.mpr (List.mem_map.mpr ⟨a :: tail, hc, rfl⟩), n, hn⟩
    · obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr₁)
      obtain ⟨c₂, hc₂, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr₂)
      exact disjoint_of_pairwise_ne hpair_disj hc₁ hc₂ (fun h ↦ hne (congrArg headFn h))
        (iterate_mem_of_closed_list (hcyc_step_closed c₁ hc₁) (hcyc_disc c₁ hc₁)
          (hhead_mem c₁ hc₁) n) (hn ▸ hhead_mem c₂ hc₂)
  have hc₀_mem : c₀ ∈ decomp.cycles := hcycles_eq ▸ List.mem_cons_self
  have hneg_iff : (numberFieldOrder D hD).HasNegOneNormUnit ↔ negPrincipalReducedForm D ∈ c₀ := by
    rw [hasNegOneNormUnit_numberFieldOrder_iff_exists_iterate hD hD5]
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun hmem ↦ ?_⟩
    · rw [← hn, ← hf_head_eq]
      exact iterate_mem_of_closed_list (hcyc_step_closed c₀ hc₀_mem) (hcyc_disc c₀ hc₀_mem)
        (hc₀_eq ▸ List.mem_cons_self) n
    · have hcl₀ := hcyc_cl c₀ hc₀_mem; rw [hc₀_eq] at hcl₀ hmem
      obtain ⟨n, hn⟩ := cycleSteps_reachable hcl₀ (negPrincipalReducedForm D) hmem
      rw [hstep_eq, reductionStepExplicit_iterate_eq
        (hcyc_disc c₀ hc₀_mem f_head (hc₀_eq ▸ List.mem_cons_self)) n, hf_head_eq] at hn
      exact ⟨n, hn⟩
  have hg0_eq : (⟨-1, if (decomp.s : ℤ) % 2 == D % 2 then (decomp.s : ℤ) else (decomp.s : ℤ) - 1,
      -(((if (decomp.s : ℤ) % 2 == D % 2 then (decomp.s : ℤ) else (decomp.s : ℤ) - 1) ^ 2 - D) /
        4)⟩ : BinaryQuadraticForm ℤ) = negPrincipalReducedForm D := by
    rw [negPrincipalReducedForm_def, principalFormB_def, hs_eq]
    by_cases hmod : (decomp.s : ℤ) % 2 = D % 2 <;> simp [hmod]
  have hany_iff : c₀.any (formEq (negPrincipalReducedForm D)) = true ↔
      negPrincipalReducedForm D ∈ c₀ := by
    simp only [List.any_eq_true, formEq_iff]
    exact ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ hx, fun hx ↦ ⟨_, hx, rfl⟩⟩
  rw [computedClassNumber]; simp only [hD_exp, hcycles_eq, hg0_eq]; split_ifs with hany
  · have h1 := classNumberQuad_eq_of_hasNegOneNormUnit hsf hd hD
      (hneg_iff.mpr (hany_iff.mp hany))
    rwa [hnarrow, hcycles_eq] at h1
  · have h2 := two_mul_classNumberQuad_eq_of_not_hasNegOneNormUnit hsf hd hD
      (fun h ↦ hany (hany_iff.mpr (hneg_iff.mp h)))
    rw [hnarrow, hcycles_eq] at h2; omega

/-- Combined computable certificate for `Squarefree (d : ℤ)` and `classNumberQuad d = h`. -/
@[expose] def checkQuadWitness (d : ℕ) (ps : List ℕ) (h : ℕ)
    (decomp : GaussCycleDecomposition) : Bool :=
  checkSquarefreeNat d ps && checkGaussCycleDecomposition d decomp &&
    (computedClassNumber d decomp == h)

/-- Extracts `Squarefree (d : ℤ) ∧ classNumberQuad d = h` from `checkQuadWitness`. -/
theorem quadWitness_of_check (d : ℕ) (ps : List ℕ) (h : ℕ) (decomp : GaussCycleDecomposition)
    (hc : checkQuadWitness d ps h decomp = true) :
    Squarefree (d : ℤ) ∧ classNumberQuad d = h := by
  simp only [checkQuadWitness, Bool.and_eq_true, beq_iff_eq] at hc
  have hsf := squarefree_intCast_of_checkSquarefreeNat hc.1.1
  exact ⟨hsf, classNumberQuad_eq_of_gaussCycleDecomposition hsf
    (one_lt_intCast_of_checkSquarefreeNat hc.1.1) decomp ⟨hc.1.2, hc.2⟩⟩

end Papers.arxiv_2209_09283
