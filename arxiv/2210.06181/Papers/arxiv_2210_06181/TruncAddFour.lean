module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Aserrar and Elhoucien Elqorachi,
   "Five trigonometric addition laws on semigroups", arXiv:2210.06181 (v1),
   https://arxiv.org/abs/2210.06181. Original paper copyright (c) 2022 Youssef Aserrar and
   Elhoucien Elqorachi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import PaperLib.Analysis.FunctionalEquation.SemigroupCharacter
public import Papers.arxiv_2210_06181.Defs

/-!
# Four-Element Commutative Counterexample Semigroup `TruncAddFour` (`arXiv:2210.06181v1`)

Concrete 4-element commutative semigroup `{e, p, q, z}` with identity `e`, non-identity products
equal to `z`, involutive prime-swapping automorphism `swapEquiv` (`p ↔ q`), indicator character
`indicatorChar`, prime layer `{p, q}`, odd profile `oddPrimeProfile`, and vanishing of all additive
maps on non-null elements.

## Main declarations

- `TruncAddFour`, `TruncAddFour.swapEquiv`, `TruncAddFour.swapEquiv_involutive`,
  `TruncAddFour.indicatorChar`, `TruncAddFour.primeLayer_indicatorChar`,
  `TruncAddFour.oddPrimeProfile`, `TruncAddFour.isOddOnPrimeLayer_oddPrimeProfile`,
  `TruncAddFour.eq_zero_of_isAdditive_on_nonNull`.

## Source correspondence

Counterexample carrier constructed for Section 8 of
`Levi_Civita_with_involutive.tex` (`arXiv:2210.06181v1`).

All declarations in this module live in `namespace Papers.arxiv_2210_06181`.

## Formalization notes

Supports the sharpness counterexample in `Papers.arxiv_2210_06181.ScaledSineSubtraction`
demonstrating that Case (6) of `\label{Appli2}` cannot require `A ≠ 0`.
-/

@[expose] public section

namespace Papers.arxiv_2210_06181

open Semigroup MulHom

/-- Concrete 4-element commutative semigroup `{e, p, q, z}` with identity `e`, non-identity
products equal to the absorbing element `z`, and involutive automorphism `p ↔ q`. -/
@[ext]
structure TruncAddFour where
  /-- Underlying coordinate in `Fin 4`. -/
  val : Fin 4
  deriving DecidableEq

namespace TruncAddFour

/-- Identity element `e` of `TruncAddFour`. -/
def e : TruncAddFour := ⟨0⟩

/-- First prime-layer generator `p` of `TruncAddFour`. -/
def p : TruncAddFour := ⟨1⟩

/-- Second prime-layer generator `q` of `TruncAddFour`. -/
def q : TruncAddFour := ⟨2⟩

/-- Absorbing element `z` of `TruncAddFour`. -/
def z : TruncAddFour := ⟨3⟩

/-- `TruncAddFour` is finite with `4` elements via `Fin 4`. -/
instance instFintype : Fintype TruncAddFour :=
  Fintype.ofEquiv (Fin 4) ⟨fun i ↦ ⟨i⟩, TruncAddFour.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Multiplication on `TruncAddFour`: `e` is identity and every product of non-identity elements
equals `z`. -/
instance instMul : Mul TruncAddFour where
  mul a b := if a = e then b else if b = e then a else z

/-- Exhaustive case split on elements of `TruncAddFour`. -/
theorem eq_e_or_p_or_q_or_z (x : TruncAddFour) : x = e ∨ x = p ∨ x = q ∨ x = z := by
  obtain ⟨v⟩ := x; fin_cases v
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- Commutative semigroup structure on `TruncAddFour`. -/
instance instCommSemigroup : CommSemigroup TruncAddFour where
  mul_assoc a b c := by
    rcases eq_e_or_p_or_q_or_z a with rfl | rfl | rfl | rfl <;>
      rcases eq_e_or_p_or_q_or_z b with rfl | rfl | rfl | rfl <;>
        rcases eq_e_or_p_or_q_or_z c with rfl | rfl | rfl | rfl <;> rfl
  mul_comm a b := by
    rcases eq_e_or_p_or_q_or_z a with rfl | rfl | rfl | rfl <;>
      rcases eq_e_or_p_or_q_or_z b with rfl | rfl | rfl | rfl <;> rfl

@[simp]
theorem e_mul (x : TruncAddFour) : e * x = x := by
  rcases eq_e_or_p_or_q_or_z x with rfl | rfl | rfl | rfl <;> rfl

@[simp]
theorem mul_e (x : TruncAddFour) : x * e = x := by
  rcases eq_e_or_p_or_q_or_z x with rfl | rfl | rfl | rfl <;> rfl

@[simp]
theorem z_mul (x : TruncAddFour) : z * x = z := by
  rcases eq_e_or_p_or_q_or_z x with rfl | rfl | rfl | rfl <;> rfl

@[simp]
theorem mul_z (x : TruncAddFour) : x * z = z := by
  rcases eq_e_or_p_or_q_or_z x with rfl | rfl | rfl | rfl <;> rfl

@[simp] theorem p_mul_p : p * p = z := rfl
@[simp] theorem p_mul_q : p * q = z := rfl
@[simp] theorem q_mul_p : q * p = z := rfl
@[simp] theorem q_mul_q : q * q = z := rfl

/-- Involutive automorphism of `TruncAddFour` swapping `p ↔ q` and fixing `e` and `z`. -/
def swapEquiv : TruncAddFour ≃* TruncAddFour where
  toFun x := if x = p then q else if x = q then p else x
  invFun x := if x = p then q else if x = q then p else x
  left_inv x := by rcases eq_e_or_p_or_q_or_z x with rfl | rfl | rfl | rfl <;> rfl
  right_inv x := by rcases eq_e_or_p_or_q_or_z x with rfl | rfl | rfl | rfl <;> rfl
  map_mul' x y := by
    rcases eq_e_or_p_or_q_or_z x with rfl | rfl | rfl | rfl <;>
      rcases eq_e_or_p_or_q_or_z y with rfl | rfl | rfl | rfl <;> rfl

@[simp] theorem swapEquiv_e : swapEquiv e = e := rfl
@[simp] theorem swapEquiv_p : swapEquiv p = q := rfl
@[simp] theorem swapEquiv_q : swapEquiv q = p := rfl
@[simp] theorem swapEquiv_z : swapEquiv z = z := rfl

@[simp]
theorem swapEquiv_swapEquiv (x : TruncAddFour) : swapEquiv (swapEquiv x) = x := by
  rcases eq_e_or_p_or_q_or_z x with rfl | rfl | rfl | rfl <;> rfl

/-- `TruncAddFour.swapEquiv` is involutive. -/
theorem swapEquiv_involutive : Function.Involutive swapEquiv := swapEquiv_swapEquiv

/-- Indicator character `χ₀ : TruncAddFour →ₙ* ℂ` sending `e ↦ 1` and `p, q, z ↦ 0`. -/
def indicatorChar : TruncAddFour →ₙ* ℂ where
  toFun x := if x = e then 1 else 0
  map_mul' x y := by
    have hpe : p ≠ e := by decide
    have hqe : q ≠ e := by decide
    have hze : z ≠ e := by decide
    rcases eq_e_or_p_or_q_or_z x with rfl | rfl | rfl | rfl <;>
      rcases eq_e_or_p_or_q_or_z y with rfl | rfl | rfl | rfl <;> simp [hpe, hqe, hze]

@[simp]
theorem indicatorChar_e : indicatorChar e = 1 := by
  change (if e = e then (1 : ℂ) else 0) = 1; exact ite_eq_left rfl

@[simp]
theorem indicatorChar_p : indicatorChar p = 0 := by
  change (if p = e then (1 : ℂ) else 0) = 0; exact ite_eq_right (by decide)

@[simp]
theorem indicatorChar_q : indicatorChar q = 0 := by
  change (if q = e then (1 : ℂ) else 0) = 0; exact ite_eq_right (by decide)

@[simp]
theorem indicatorChar_z : indicatorChar z = 0 := by
  change (if z = e then (1 : ℂ) else 0) = 0; exact ite_eq_right (by decide)

/-- `indicatorChar` is nonzero. -/
theorem indicatorChar_ne_zero : (indicatorChar : TruncAddFour → ℂ) ≠ 0 := fun h0 ↦ by
  have h := congrFun h0 e; simp at h

/-- `indicatorChar` is invariant under `swapEquiv`. -/
theorem indicatorChar_comp_swapEquiv : indicatorChar.comp swapEquiv.toMulHom = indicatorChar := by
  ext x; rcases eq_e_or_p_or_q_or_z x with rfl | rfl | rfl | rfl <;> simp

/-- The null ideal of `indicatorChar` is `{p, q, z}`. -/
theorem nullIdeal_indicatorChar : indicatorChar.nullIdeal = {p, q, z} := by
  ext x; rcases eq_e_or_p_or_q_or_z x with rfl | rfl | rfl | rfl
  · simp only [MulHom.mem_nullIdeal_iff, indicatorChar_e, one_ne_zero,
      Set.mem_insert_iff, Set.mem_singleton_iff, false_iff]; decide
  · simp
  · simp
  · simp

/-- The square set of `indicatorChar.nullIdeal` is `{z}`. -/
theorem sqSet_nullIdeal_indicatorChar : sqSet indicatorChar.nullIdeal = {z} := by
  rw [nullIdeal_indicatorChar]
  ext w; constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp
  · rintro rfl; exact ⟨p, by simp, p, by simp, rfl⟩

private lemma not_mem_nullIdeal_iff {x : TruncAddFour} :
    x ∉ indicatorChar.nullIdeal ↔ x = e := by
  rw [nullIdeal_indicatorChar]
  rcases eq_e_or_p_or_q_or_z x with rfl | rfl | rfl | rfl
  · simp [show e ≠ p by decide, show e ≠ q by decide, show e ≠ z by decide]
  · simp [show p ≠ e by decide]
  · simp [show q ≠ e by decide]
  · simp [show z ≠ e by decide]

/-- The prime layer of `indicatorChar` is `{p, q}`. -/
theorem primeLayer_indicatorChar : indicatorChar.primeLayer = {p, q} := by
  ext x
  rw [MulHom.mem_primeLayer_iff]
  refine ⟨fun ⟨⟨hx_mem, hx_sq⟩, _⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rw [nullIdeal_indicatorChar] at hx_mem
    rw [sqSet_nullIdeal_indicatorChar] at hx_sq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx_mem hx_sq ⊢
    rcases hx_mem with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hx_sq
  · have hzp : z ≠ p := by decide
    have hzq : z ≠ q := by decide
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · refine ⟨by simp [nullIdeal_indicatorChar, hzp], fun u hu v hv ↦ ?_⟩
      obtain rfl := not_mem_nullIdeal_iff.mp hu
      obtain rfl := not_mem_nullIdeal_iff.mp hv
      simp [nullIdeal_indicatorChar, hzp]
    · refine ⟨by simp [nullIdeal_indicatorChar, hzq], fun u hu v hv ↦ ?_⟩
      obtain rfl := not_mem_nullIdeal_iff.mp hu
      obtain rfl := not_mem_nullIdeal_iff.mp hv
      simp [nullIdeal_indicatorChar, hzq]

/-- `p` belongs to `indicatorChar.primeLayer`. -/
@[simp]
theorem p_mem_primeLayer_indicatorChar : p ∈ indicatorChar.primeLayer := by
  rw [primeLayer_indicatorChar]; simp

/-- `q` belongs to `indicatorChar.primeLayer`. -/
@[simp]
theorem q_mem_primeLayer_indicatorChar : q ∈ indicatorChar.primeLayer := by
  rw [primeLayer_indicatorChar]; simp

/-- `e` belongs to `indicatorChar.nonNullSubsemigroup`. -/
theorem e_mem_nonNullSubsemigroup_indicatorChar : e ∈ indicatorChar.nonNullSubsemigroup := by
  rw [MulHom.mem_nonNullSubsemigroup_iff, indicatorChar_e]; exact one_ne_zero

private lemma val_eq_e_of_mem_nonNull (u : ↥indicatorChar.nonNullSubsemigroup) : u.1 = e :=
  not_mem_nullIdeal_iff.mp u.2

/-- Odd prime-layer profile `ρ : ↥indicatorChar.primeLayer → ℂ` sending `p ↦ 1` and `q ↦ -1`. -/
def oddPrimeProfile : ↥indicatorChar.primeLayer → ℂ :=
  fun x ↦ if x.1 = p then 1 else -1

@[simp]
theorem oddPrimeProfile_p (hp : p ∈ indicatorChar.primeLayer) :
    oddPrimeProfile ⟨p, hp⟩ = 1 := by
  change (if p = p then (1 : ℂ) else -1) = 1; exact ite_eq_left rfl

@[simp]
theorem oddPrimeProfile_q (hq : q ∈ indicatorChar.primeLayer) :
    oddPrimeProfile ⟨q, hq⟩ = -1 := by
  change (if q = p then (1 : ℂ) else -1) = -1; exact ite_eq_right (by decide)

/-- `oddPrimeProfile` is nonzero. -/
theorem oddPrimeProfile_ne_zero : oddPrimeProfile ≠ 0 := fun h0 ↦ by
  have hp := congrFun h0 ⟨p, p_mem_primeLayer_indicatorChar⟩
  simp at hp

/-- `oddPrimeProfile` satisfies Condition (I) (`MulHom.IsPrimeLayerMultiplier`). -/
theorem isPrimeLayerMultiplier_oddPrimeProfile :
    indicatorChar.IsPrimeLayerMultiplier oddPrimeProfile := by
  rw [MulHom.isPrimeLayerMultiplier_iff]
  intro x u v
  have hu : u.1 = e := val_eq_e_of_mem_nonNull u
  have hv : v.1 = e := val_eq_e_of_mem_nonNull v
  have h1 : (⟨u.1 * x.1, indicatorChar.mul_left_mem_primeLayer x.2 u.2⟩ :
      ↥indicatorChar.primeLayer) = x := Subtype.ext (by simp [hu])
  have h2 : (⟨x.1 * v.1, indicatorChar.mul_right_mem_primeLayer x.2 v.2⟩ :
      ↥indicatorChar.primeLayer) = x := Subtype.ext (by simp [hv])
  have h3 : (⟨u.1 * x.1 * v.1, indicatorChar.mul_lr_mem_primeLayer x.2 u.2 v.2⟩ :
      ↥indicatorChar.primeLayer) = x := Subtype.ext (by simp [hu, hv])
  rw [h1, h2, h3, hu, hv]
  simp

/-- `oddPrimeProfile` is odd under `swapEquiv` on `indicatorChar.primeLayer`. -/
theorem isOddOnPrimeLayer_oddPrimeProfile :
    IsOddOnPrimeLayer indicatorChar swapEquiv indicatorChar_comp_swapEquiv oddPrimeProfile := by
  rw [isOddOnPrimeLayer_iff]
  intro x
  have hx : x.1 ∈ ({p, q} : Set TruncAddFour) := by
    simpa only [primeLayer_indicatorChar] using x.2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with hxp | hxq
  · have hx_eq : x = ⟨p, p_mem_primeLayer_indicatorChar⟩ := Subtype.ext hxp
    have hσx : indicatorChar.primeLayerEquiv swapEquiv indicatorChar_comp_swapEquiv x =
        ⟨q, q_mem_primeLayer_indicatorChar⟩ := Subtype.ext (by simp [hxp])
    rw [hσx, hx_eq, oddPrimeProfile_q, oddPrimeProfile_p]
  · have hx_eq : x = ⟨q, q_mem_primeLayer_indicatorChar⟩ := Subtype.ext hxq
    have hσx : indicatorChar.primeLayerEquiv swapEquiv indicatorChar_comp_swapEquiv x =
        ⟨p, p_mem_primeLayer_indicatorChar⟩ := Subtype.ext (by simp [hxq])
    rw [hσx, hx_eq, oddPrimeProfile_p, oddPrimeProfile_q]; ring

/-- `oddPrimeProfile` satisfies Condition (II) (`MulHom.IsNonPrimeAnnihilated`). -/
theorem isNonPrimeAnnihilated_oddPrimeProfile :
    indicatorChar.IsNonPrimeAnnihilated oddPrimeProfile := by
  rw [MulHom.isNonPrimeAnnihilated_iff]
  intro a ha b hb
  rw [nullIdeal_indicatorChar, primeLayer_indicatorChar] at ha
  rw [nullIdeal_indicatorChar] at hb
  have ha_eq : a = z := by
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha
    rcases ha.1 with rfl | rfl | rfl
    · exact absurd rfl ha.2.1
    · exact absurd rfl ha.2.2
    · rfl
  have hb_eq : b = e := by
    rcases eq_e_or_p_or_q_or_z b with rfl | rfl | rfl | rfl
    · rfl
    · exact False.elim (hb (by simp))
    · exact False.elim (hb (by simp))
    · exact False.elim (hb (by simp))
  subst ha_eq hb_eq
  have hzp : z ≠ p := by decide
  have hzq : z ≠ q := by decide
  refine ⟨fun hxy ↦ ?_, fun hyx ↦ ?_⟩
  · rw [primeLayer_indicatorChar] at hxy; simp [hzp, hzq] at hxy
  · rw [primeLayer_indicatorChar] at hyx; simp [hzp, hzq] at hyx

/-- Every multiplicative function `μ : TruncAddFour →ₙ* ℂ` is `swapEquiv`-even. -/
theorem apply_swapEquiv (μ : TruncAddFour →ₙ* ℂ) (x : TruncAddFour) :
    μ (swapEquiv x) = μ x := by
  have hzz : μ z * μ z = μ z := by rw [← map_mul, z_mul]
  have hpq : μ p = μ q := by
    rcases mul_eq_zero.mp (show μ z * (μ z - 1) = 0 by linear_combination hzz) with hz0 | hz1
    · have hp0 : μ p = 0 := mul_self_eq_zero.mp (by rw [← map_mul, p_mul_p, hz0])
      have hq0 : μ q = 0 := mul_self_eq_zero.mp (by rw [← map_mul, q_mul_q, hz0])
      rw [hp0, hq0]
    · have hz1' : μ z = 1 := sub_eq_zero.mp hz1
      have hp1 : μ p = 1 := by
        have hpz : μ p * μ z = μ z := by rw [← map_mul, mul_z]
        simpa [hz1'] using hpz
      have hq1 : μ q = 1 := by
        have hqz : μ q * μ z = μ z := by rw [← map_mul, mul_z]
        simpa [hz1'] using hqz
      rw [hp1, hq1]
  rcases eq_e_or_p_or_q_or_z x with rfl | rfl | rfl | rfl <;> simp [hpq]

/-- Every multiplicative homomorphism `μ : TruncAddFour →ₙ* ℂ` satisfies
`μ.comp swapEquiv.toMulHom = μ`. -/
theorem comp_swapEquiv (μ : TruncAddFour →ₙ* ℂ) : μ.comp swapEquiv.toMulHom = μ :=
  MulHom.ext (apply_swapEquiv μ)

/-- Every multiplicative function `μ : TruncAddFour →ₙ* ℂ` is `swapEquiv`-even. -/
theorem isEvenUnder_swapEquiv (μ : TruncAddFour →ₙ* ℂ) :
    IsEvenUnder swapEquiv (μ : TruncAddFour → ℂ) :=
  (isEvenUnder_iff swapEquiv (μ : TruncAddFour → ℂ)).mpr (apply_swapEquiv μ)

private lemma mul_self_mul_self_eq (x : TruncAddFour) : (x * x) * (x * x) = x * x := by
  rcases eq_e_or_p_or_q_or_z x with rfl | rfl | rfl | rfl <;> rfl

/-- For every multiplicative function `χ : TruncAddFour →ₙ* ℂ` (in particular every nonzero `χ`),
every additive function `A : ↥χ.nonNullSubsemigroup → ℂ` vanishes identically. -/
theorem eq_zero_of_isAdditive_on_nonNull (χ : TruncAddFour →ₙ* ℂ)
    {A : ↥χ.nonNullSubsemigroup → ℂ} (hA : IsAdditive A) : A = 0 := by
  ext u
  let v : ↥χ.nonNullSubsemigroup := u * u
  have hvv : v * v = v := Subtype.ext (mul_self_mul_self_eq u.1)
  have hv0 : A v = 0 := by
    have h1 := hA v v
    rw [hvv] at h1
    linear_combination -h1
  have hu0 : A u + A u = 0 := by
    have h2 := hA u u
    change A v = A u + A u at h2
    rw [hv0] at h2
    exact h2.symm
  rw [Pi.zero_apply]
  linear_combination hu0 / 2

end TruncAddFour

end Papers.arxiv_2210_06181

end
