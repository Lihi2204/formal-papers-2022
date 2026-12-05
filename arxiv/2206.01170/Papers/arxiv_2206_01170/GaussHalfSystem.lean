module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Lemmermeyer, "Hermite's identity and
   the quadratic reciprocity law", arXiv:2206.01170 (v1), https://arxiv.org/abs/2206.01170.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Half Systems, Gauss's Lemma, and Parity Reduction for Quadratic Reciprocity

This module formalizes the first part of Franz Lemmermeyer's note *"Hermite's identity and the
quadratic reciprocity law"* (`arXiv:2206.01170v1`, compiled lines 47–113 of `main.tex`), passing
from Gauss's half-system product argument to the floor-sum form of Gauss's Lemma and its parity
equivalence with Eisenstein's floor sum.

## Main declarations

- `halfSystem`: the half system $A = \{1, 2, \dots, (p-1)/2\}$ modulo an odd prime $p$.
- `halfResidue`, `halfSign`, `halfFold`: for $a \in A$, the residue $r_a = qa \bmod p$, sign
  $\varepsilon_a = \pm 1$, and folded representative $a' \in A$ satisfying $qa \equiv \varepsilon_a
  a' \pmod p$.
- `pow_mul_factorial_zmod`, `legendreSym_eq_prod_halfSign`: the product congruence
  $q^{(p-1)/2} m! \equiv \prod_{a \in A} \varepsilon_a a' \pmod p$ and
  $\left(\frac{q}{p}\right) = \prod_{a \in A} \varepsilon_a$.
- `floor_two_mul_sub_two_mul_floor`, `gaussFloorSum`, `gauss_lemma_floor`: evaluation of
  $\lfloor 2qa/p \rfloor - 2\lfloor qa/p \rfloor$ and Gauss's Lemma in the form
  $\left(\frac{q}{p}\right) = (-1)^M$ for $M = \sum_{a \in A} \lfloor 2qa/p \rfloor$.
- `floor_intCast_sub_of_notMem_range`: the floor reflection identity
  $\lfloor a - x \rfloor = a - 1 - \lfloor x \rfloor$ for $a \in \mathbb{Z}$ and
  $x \in \mathbb{R} \setminus \mathbb{Z}$, proved from the $(0, 1)$ base case and integer shift
  invariance.
- `eisensteinFloorSum`, `gaussFloorSum_modEq_eisensteinFloorSum`: the congruence
  $\sum_{a \in A} \lfloor 2qa/p \rfloor \equiv \sum_{a \in A} \lfloor qa/p \rfloor \pmod 2$.
- `legendreSym_eq_neg_one_pow_eisensteinFloorSum`, `legendreSym_mul_symm_eq_neg_one_pow`:
  Eisenstein's floor formula $\left(\frac{q}{p}\right) = (-1)^\mu$ and the symmetric product
  $\left(\frac{p}{q}\right)\left(\frac{q}{p}\right) = (-1)^{\mu + \nu}$.

## Source correspondence

- `main.tex` (`arXiv:2206.01170v1`):
  - Lines 47–58: `halfSystem`, `halfResidue`, `halfSign`, `halfFold`,
    `pow_mul_factorial_zmod`, `legendreSym_eq_prod_halfSign`.
  - Lines 60–65: `floor_two_mul_sub_two_mul_floor`, `halfSign_eq_neg_one_pow_floor`.
  - Lines 67–70 (Lemma, Gauss's Lemma): `gaussFloorSum`, `gauss_lemma_floor`.
  - Lines 74–100 (Lemma and proof): `floor_intCast_sub_of_Ioo`,
    `floor_intCast_sub_of_notMem_range`, `gaussFloorSum_modEq_eisensteinFloorSum`.
  - Lines 102–111: `eisensteinFloorSum`,
    `legendreSym_eq_neg_one_pow_eisensteinFloorSum`, `legendreSym_mul_symm_eq_neg_one_pow`.

## Formalization Notes

None. The standing hypothesis `p ≠ q` (or `(q : ZMod p) ≠ 0`), tacitly used in the paper's
Legendre-symbol and divisibility steps, is stated explicitly.
-/

public section

namespace Papers.arxiv_2206_01170

open Finset Nat

section HalfSystem

/-- The canonical half system $\{1, 2, \dots, \lfloor p/2 \rfloor\}$ modulo `p`. -/
def halfSystem (p : ℕ) : Finset ℕ :=
  Finset.Icc 1 (p / 2)

/-- Definitional unfolding of `halfSystem`. -/
theorem halfSystem_def (p : ℕ) : halfSystem p = Finset.Icc 1 (p / 2) := by
  rfl

@[simp]
theorem mem_halfSystem {p a : ℕ} : a ∈ halfSystem p ↔ 1 ≤ a ∧ a ≤ p / 2 :=
  Finset.mem_Icc

@[simp]
theorem card_halfSystem (p : ℕ) : (halfSystem p).card = p / 2 := by
  simp [halfSystem]

/-- `halfSystem p` coincides with `Finset.Ico 1 (p / 2).succ`. -/
theorem halfSystem_eq_Ico (p : ℕ) : halfSystem p = Finset.Ico 1 (p / 2).succ := by
  ext x
  simp only [mem_halfSystem, Finset.mem_Ico]
  omega

/-- The product of the elements of `halfSystem p` is `(p / 2)!`. -/
theorem prod_halfSystem_eq_factorial (p : ℕ) : ∏ a ∈ halfSystem p, a = (p / 2)! := by
  rw [halfSystem_eq_Ico, Finset.prod_Ico_id_eq_factorial]

/-- For an integer `a` in `halfSystem p`, `0 < a` and `a < p` whenever `2 ≤ p`. -/
theorem pos_and_lt_of_mem_halfSystem {p a : ℕ} (hp : 2 ≤ p) (ha : a ∈ halfSystem p) :
    0 < a ∧ a < p := by
  rw [mem_halfSystem] at ha
  exact ⟨ha.1, lt_of_le_of_lt ha.2 (Nat.div_lt_self (by omega) (by decide))⟩

end HalfSystem

section GaussLemma

/-- The least nonnegative residue `r_a = (q * a) % p` of `q * a` modulo `p`. -/
def halfResidue (p q a : ℕ) : ℕ :=
  (q * a) % p

/-- Definitional unfolding of `halfResidue`. -/
theorem halfResidue_def (p q a : ℕ) : halfResidue p q a = (q * a) % p := by
  rfl

/-- The sign `ε_a ∈ {1, -1}` attached to `a` according to whether `r_a ≤ p / 2`. -/
def halfSign (p q a : ℕ) : ℤ :=
  if halfResidue p q a ≤ p / 2 then 1 else -1

/-- Definitional unfolding of `halfSign`. -/
theorem halfSign_def (p q a : ℕ) :
    halfSign p q a = if halfResidue p q a ≤ p / 2 then 1 else -1 := by
  rfl

/-- The folded representative `a' ∈ halfSystem p` satisfying `q * a ≡ ε_a * a' (mod p)`. -/
def halfFold (p q a : ℕ) : ℕ :=
  if halfResidue p q a ≤ p / 2 then halfResidue p q a else p - halfResidue p q a

/-- Definitional unfolding of `halfFold`. -/
theorem halfFold_def (p q a : ℕ) :
    halfFold p q a =
      if halfResidue p q a ≤ p / 2 then halfResidue p q a else p - halfResidue p q a := by
  rfl

/-- `halfSign p q a` is either `1` or `-1`. -/
theorem halfSign_eq_one_or_neg_one (p q a : ℕ) :
    halfSign p q a = 1 ∨ halfSign p q a = -1 := by
  rw [halfSign_def]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `halfSign p q a = 1` if and only if `halfResidue p q a ≤ p / 2`. -/
theorem halfSign_eq_one_iff (p q a : ℕ) :
    halfSign p q a = 1 ↔ halfResidue p q a ≤ p / 2 := by
  rw [halfSign_def]
  split_ifs with h <;> simp [h]

/-- `halfSign p q a = -1` if and only if `p / 2 < halfResidue p q a`. -/
theorem halfSign_eq_neg_one_iff (p q a : ℕ) :
    halfSign p q a = -1 ↔ p / 2 < halfResidue p q a := by
  rw [halfSign_def]
  split_ifs with h
  · simp [Nat.not_lt.mpr h]
  · simp [Nat.lt_of_not_ge h]

/-- When `p` is prime, `(q : ZMod p) ≠ 0`, and `a ∈ halfSystem p`, the remainder
`halfResidue p q a` satisfies `0 < halfResidue p q a < p`. -/
theorem halfResidue_pos_and_lt {p q a : ℕ} [hp : Fact p.Prime] (hq : (q : ZMod p) ≠ 0)
    (ha : a ∈ halfSystem p) : 0 < halfResidue p q a ∧ halfResidue p q a < p := by
  have hp_pos : 0 < p := hp.out.pos
  have ha_bounds := pos_and_lt_of_mem_halfSystem hp.out.two_le ha
  have hpa : ¬ p ∣ a := Nat.not_dvd_of_pos_of_lt ha_bounds.1 ha_bounds.2
  have hpq : ¬ p ∣ q := (CharP.cast_eq_zero_iff (ZMod p) p q).not.mp hq
  have hndvd : ¬ p ∣ q * a := fun h ↦ (hp.out.dvd_mul.mp h).elim hpq hpa
  refine ⟨Nat.pos_of_ne_zero ?_, Nat.mod_lt _ hp_pos⟩
  rwa [halfResidue_def, ne_eq, ← Nat.dvd_iff_mod_eq_zero]

/-- For an odd prime `p`, `(q : ZMod p) ≠ 0`, and `a ∈ halfSystem p`, the folded representative
`halfFold p q a` belongs to `halfSystem p`. -/
theorem halfFold_mem_halfSystem {p q a : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hq : (q : ZMod p) ≠ 0) (ha : a ∈ halfSystem p) : halfFold p q a ∈ halfSystem p := by
  have hodd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp.out).mpr hp2
  obtain ⟨hr_pos, hr_lt⟩ := halfResidue_pos_and_lt hq ha
  rw [halfFold_def, mem_halfSystem]
  split_ifs with h
  · exact ⟨hr_pos, h⟩
  · omega

/-- Congruence relation `q * a ≡ halfSign p q a * halfFold p q a (mod p)`. -/
theorem zmod_mul_eq_halfSign_mul_halfFold {p q a : ℕ} [hp : Fact p.Prime]
    (hq : (q : ZMod p) ≠ 0) (ha : a ∈ halfSystem p) :
    ((q * a : ℕ) : ZMod p) = (halfSign p q a : ZMod p) * (halfFold p q a : ZMod p) := by
  have hr_lt : halfResidue p q a < p := (halfResidue_pos_and_lt hq ha).2
  have hmod : ((q * a : ℕ) : ZMod p) = (halfResidue p q a : ZMod p) := by
    rw [halfResidue_def, ← ZMod.natCast_mod (q * a) p]
  rw [hmod, halfSign_def, halfFold_def]
  split_ifs with h
  · simp
  · rw [Nat.cast_sub hr_lt.le, ZMod.natCast_self]
    simp

/-- `halfFold p q` is injective on `halfSystem p`. -/
theorem halfFold_injOn {p q : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hq : (q : ZMod p) ≠ 0) :
    Set.InjOn (halfFold p q) (halfSystem p) := by
  intro a₁ ha₁ a₂ ha₂ heq
  rw [Finset.mem_coe] at ha₁ ha₂
  have h1 := zmod_mul_eq_halfSign_mul_halfFold hq ha₁
  have h2 := zmod_mul_eq_halfSign_mul_halfFold hq ha₂
  have hb₁ := pos_and_lt_of_mem_halfSystem hp.out.two_le ha₁
  have hb₂ := pos_and_lt_of_mem_halfSystem hp.out.two_le ha₂
  rw [mem_halfSystem] at ha₁ ha₂
  have hs : halfSign p q a₁ = halfSign p q a₂ ∨ halfSign p q a₁ = -halfSign p q a₂ := by
    rcases halfSign_eq_one_or_neg_one p q a₁ with h | h <;>
    rcases halfSign_eq_one_or_neg_one p q a₂ with h' | h' <;>
    simp [h, h']
  rcases hs with hs | hs
  · have hmul : (q : ZMod p) * (a₁ : ZMod p) = (q : ZMod p) * (a₂ : ZMod p) := by
      push_cast at h1 h2
      rw [h1, h2, hs, heq]
    have hza : (a₁ : ZMod p) = (a₂ : ZMod p) := mul_left_cancel₀ hq hmul
    have hval := congrArg ZMod.val hza
    rwa [ZMod.val_natCast_of_lt hb₁.2, ZMod.val_natCast_of_lt hb₂.2] at hval
  · exfalso
    have hsum : (q : ZMod p) * ((a₁ + a₂ : ℕ) : ZMod p) = 0 := by
      push_cast at h1 h2 ⊢
      rw [mul_add, h1, h2, hs, heq, Int.cast_neg]
      ring
    have hzsum : ((a₁ + a₂ : ℕ) : ZMod p) = 0 := (mul_eq_zero.mp hsum).resolve_left hq
    have hdvd : p ∣ a₁ + a₂ := (CharP.cast_eq_zero_iff (ZMod p) p (a₁ + a₂)).mp hzsum
    have hodd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp.out).mpr hp2
    have hpos : 0 < a₁ + a₂ := by omega
    have hlt : a₁ + a₂ < p := by omega
    exact Nat.not_dvd_of_pos_of_lt hpos hlt hdvd

/-- The folded map `halfFold p q` permutes `halfSystem p`, so the product of its values equals
`(p / 2)!`. -/
theorem prod_halfFold_eq_factorial {p q : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hq : (q : ZMod p) ≠ 0) : ∏ a ∈ halfSystem p, halfFold p q a = (p / 2)! := by
  have himg : (halfSystem p).image (halfFold p q) = halfSystem p := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      exact halfFold_mem_halfSystem hp2 hq ha
    · rw [Finset.card_image_of_injOn (halfFold_injOn hp2 hq)]
  calc
    ∏ a ∈ halfSystem p, halfFold p q a
        = ∏ x ∈ (halfSystem p).image (halfFold p q), x :=
      (Finset.prod_image (f := fun x ↦ x) fun x hx y hy h ↦
        halfFold_injOn hp2 hq hx hy h).symm
    _ = ∏ x ∈ halfSystem p, x := by rw [himg]
    _ = (p / 2)! := prod_halfSystem_eq_factorial p

/-- The product congruence $q^{(p-1)/2} m! \equiv (\prod_{a \in A} \varepsilon_a) m! \pmod p$. -/
theorem pow_mul_factorial_zmod {p q : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hq : (q : ZMod p) ≠ 0) :
    (q : ZMod p) ^ (p / 2) * ((p / 2)! : ZMod p) =
      ((∏ a ∈ halfSystem p, halfSign p q a : ℤ) : ZMod p) * ((p / 2)! : ZMod p) := by
  calc
    (q : ZMod p) ^ (p / 2) * ((p / 2)! : ZMod p)
        = (∏ _a ∈ halfSystem p, (q : ZMod p)) * (∏ a ∈ halfSystem p, (a : ZMod p)) := by
      rw [Finset.prod_const, card_halfSystem, ← prod_halfSystem_eq_factorial p, Nat.cast_prod]
    _ = ∏ a ∈ halfSystem p, ((q * a : ℕ) : ZMod p) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      push_cast
      rfl
    _ = ∏ a ∈ halfSystem p, ((halfSign p q a : ZMod p) * (halfFold p q a : ZMod p)) :=
      Finset.prod_congr rfl fun a ha ↦ zmod_mul_eq_halfSign_mul_halfFold hq ha
    _ = (∏ a ∈ halfSystem p, (halfSign p q a : ZMod p)) *
          (∏ a ∈ halfSystem p, (halfFold p q a : ZMod p)) :=
      Finset.prod_mul_distrib
    _ = ((∏ a ∈ halfSystem p, halfSign p q a : ℤ) : ZMod p) * ((p / 2)! : ZMod p) := by
      rw [Int.cast_prod, ← Nat.cast_prod, prod_halfFold_eq_factorial hp2 hq]

/-- For an odd prime `p` and `(q : ZMod p) ≠ 0`, `legendreSym p q = ∏ a ∈ halfSystem p,
halfSign p q a`. -/
theorem legendreSym_eq_prod_halfSign {p q : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hq : (q : ZMod p) ≠ 0) :
    legendreSym p q = ∏ a ∈ halfSystem p, halfSign p q a := by
  have hfac_ne : ((p / 2)! : ZMod p) ≠ 0 := by
    rw [ne_eq, CharP.cast_eq_zero_iff (ZMod p) p ((p / 2)!), hp.out.dvd_factorial, not_le]
    exact Nat.div_lt_self hp.out.pos (by decide)
  have hpow : (q : ZMod p) ^ (p / 2) = ((∏ a ∈ halfSystem p, halfSign p q a : ℤ) : ZMod p) :=
    mul_right_cancel₀ hfac_ne (pow_mul_factorial_zmod hp2 hq)
  have hzmod : (legendreSym p q : ZMod p) =
      ((∏ a ∈ halfSystem p, halfSign p q a : ℤ) : ZMod p) := by
    rw [legendreSym.eq_pow, Int.cast_natCast, hpow]
  have hprod_dich :
      (∏ a ∈ halfSystem p, halfSign p q a) = 1 ∨
        (∏ a ∈ halfSystem p, halfSign p q a) = -1 := by
    refine Finset.prod_induction _ (fun z ↦ z = 1 ∨ z = -1) ?_ (Or.inl rfl) fun a _ ↦
      halfSign_eq_one_or_neg_one p q a
    intro x y hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
  have hleg_dich : legendreSym p q = 1 ∨ legendreSym p q = -1 := by
    refine legendreSym.eq_one_or_neg_one p ?_
    exact_mod_cast hq
  have hne : (1 : ZMod p) ≠ (-1 : ZMod p) := by
    intro h
    have h1 : (1 : ZMod p) + 1 = 0 := by
      calc
        (1 : ZMod p) + 1 = (-1 : ZMod p) + 1 := by nth_rw 1 [h]
        _ = 0 := neg_add_cancel 1
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      simpa [← one_add_one_eq_two] using h1
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have h2le : 2 ≤ p := hp.out.two_le
    omega
  rcases hleg_dich with hl | hl <;> rcases hprod_dich with hr | hr
  · rw [hl, hr]
  · exfalso; rw [hl, hr] at hzmod; exact hne (by simpa using hzmod)
  · exfalso; rw [hl, hr] at hzmod; exact hne.symm (by simpa using hzmod)
  · rw [hl, hr]

/-- For an odd prime `p`, `(q : ZMod p) ≠ 0`, and `a ∈ halfSystem p`,
$\lfloor 2qa/p \rfloor - 2\lfloor qa/p \rfloor$ is `0` when `halfResidue p q a < p / 2` (in `ℝ`)
and `1` otherwise. -/
theorem floor_two_mul_sub_two_mul_floor {p q a : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hq : (q : ZMod p) ≠ 0) (ha : a ∈ halfSystem p) :
    ⌊(2 * (q : ℝ) * a) / p⌋ - 2 * ⌊((q : ℝ) * a) / p⌋ =
      if (halfResidue p q a : ℝ) < (p : ℝ) / 2 then 0 else 1 := by
  have hodd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp.out).mpr hp2
  obtain ⟨hr_pos, hr_lt⟩ := halfResidue_pos_and_lt hq ha
  set k : ℕ := (q * a) / p
  set r : ℕ := halfResidue p q a
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have hdiv : q * a = k * p + r := by
    dsimp [k, r]
    rw [halfResidue_def, mul_comm ((q * a) / p) p]
    exact (Nat.div_add_mod (q * a) p).symm
  have hfl1 : ⌊((q : ℝ) * a) / p⌋ = (k : ℤ) := by
    rw [Int.floor_eq_iff]
    have hqa : (q : ℝ) * a = ((q * a : ℕ) : ℝ) := by push_cast; rfl
    have hkp : ((k : ℤ) : ℝ) * p = ((k * p : ℕ) : ℝ) := by push_cast; rfl
    have hkp1 : (((k : ℤ) : ℝ) + 1) * p = ((k * p + p : ℕ) : ℝ) := by push_cast; ring
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hp_pos, hkp, hqa, Nat.cast_le, hdiv]
      omega
    · rw [div_lt_iff₀ hp_pos, hkp1, hqa, Nat.cast_lt, hdiv]
      omega
  have hle_iff : (r : ℝ) < (p : ℝ) / 2 ↔ r ≤ p / 2 := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    norm_cast
    omega
  rw [hfl1]
  simp only [hle_iff]
  split_ifs with hr_half
  · have hfl2 : ⌊(2 * (q : ℝ) * a) / p⌋ = 2 * (k : ℤ) := by
      rw [Int.floor_eq_iff]
      have hcast : ((2 * (k : ℤ) : ℤ) : ℝ) * p = ((2 * (k * p) : ℕ) : ℝ) := by push_cast; ring
      have hcast1 : (((2 * (k : ℤ) : ℤ) : ℝ) + 1) * p = ((2 * (k * p) + p : ℕ) : ℝ) := by
        push_cast; ring
      have hqa : 2 * (q : ℝ) * a = ((2 * (q * a) : ℕ) : ℝ) := by push_cast; ring
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ hp_pos, hcast, hqa, Nat.cast_le, hdiv]
        omega
      · rw [div_lt_iff₀ hp_pos, hcast1, hqa, Nat.cast_lt, hdiv]
        omega
    rw [hfl2, sub_self]
  · have hfl2 : ⌊(2 * (q : ℝ) * a) / p⌋ = 2 * (k : ℤ) + 1 := by
      rw [Int.floor_eq_iff]
      have hcast1 : (((2 * (k : ℤ) + 1 : ℤ) : ℝ) * p) = ((2 * (k * p) + p : ℕ) : ℝ) := by
        push_cast; ring
      have hcast2 : (((2 * (k : ℤ) + 1 : ℤ) : ℝ) + 1) * p = ((2 * (k * p) + 2 * p : ℕ) : ℝ) := by
        push_cast; ring
      have hqa : 2 * (q : ℝ) * a = ((2 * (q * a) : ℕ) : ℝ) := by push_cast; ring
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ hp_pos, hcast1, hqa, Nat.cast_le, hdiv]
        omega
      · rw [div_lt_iff₀ hp_pos, hcast2, hqa, Nat.cast_lt, hdiv]
        omega
    rw [hfl2]
    ring

/-- Identification `halfSign p q a = (-1) ^ ⌊(2 * q * a) / p⌋.toNat`. -/
theorem halfSign_eq_neg_one_pow_floor {p q a : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hq : (q : ZMod p) ≠ 0) (ha : a ∈ halfSystem p) :
    halfSign p q a = (-1 : ℤ) ^ ⌊(2 * (q : ℝ) * a) / p⌋.toNat := by
  have hsub := floor_two_mul_sub_two_mul_floor hp2 hq ha
  have hnonneg : 0 ≤ ⌊(2 * (q : ℝ) * a) / p⌋ := Int.floor_nonneg.mpr (by positivity)
  have hodd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp.out).mpr hp2
  have hle_iff : (halfResidue p q a : ℝ) < (p : ℝ) / 2 ↔ halfResidue p q a ≤ p / 2 := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    norm_cast
    omega
  simp only [hle_iff] at hsub
  rw [halfSign_def]
  split_ifs at hsub ⊢ with hr
  · have hev : Even ⌊(2 * (q : ℝ) * a) / p⌋.toNat := by
      have hk : ⌊(2 * (q : ℝ) * a) / p⌋ = 2 * ⌊((q : ℝ) * a) / p⌋ := by omega
      have hnn1 : 0 ≤ ⌊((q : ℝ) * a) / p⌋ := Int.floor_nonneg.mpr (by positivity)
      refine ⟨⌊((q : ℝ) * a) / p⌋.toNat, ?_⟩
      omega
    rw [hev.neg_one_pow]
  · have hod : Odd ⌊(2 * (q : ℝ) * a) / p⌋.toNat := by
      have hk : ⌊(2 * (q : ℝ) * a) / p⌋ = 2 * ⌊((q : ℝ) * a) / p⌋ + 1 := by omega
      have hnn1 : 0 ≤ ⌊((q : ℝ) * a) / p⌋ := Int.floor_nonneg.mpr (by positivity)
      refine ⟨⌊((q : ℝ) * a) / p⌋.toNat, ?_⟩
      omega
    rw [hod.neg_one_pow]

/-- The Gauss floor sum $M(p, q) = \sum_{a \in A} \lfloor 2qa/p \rfloor$. -/
noncomputable def gaussFloorSum (p q : ℕ) : ℤ :=
  ∑ a ∈ halfSystem p, ⌊(2 * (q : ℝ) * a) / p⌋

/-- Definitional unfolding of `gaussFloorSum`. -/
theorem gaussFloorSum_def (p q : ℕ) :
    gaussFloorSum p q = ∑ a ∈ halfSystem p, ⌊(2 * (q : ℝ) * a) / p⌋ := by
  rfl

/-- `gaussFloorSum p q` is nonnegative. -/
theorem gaussFloorSum_nonneg (p q : ℕ) : 0 ≤ gaussFloorSum p q :=
  Finset.sum_nonneg fun _ _ ↦ Int.floor_nonneg.mpr (by positivity)

/-- **Gauss's Lemma** in floor-sum form: for an odd prime `p` and `(q : ZMod p) ≠ 0`,
`legendreSym p q = (-1) ^ (gaussFloorSum p q).toNat`. -/
theorem gauss_lemma_floor {p q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hq : (q : ZMod p) ≠ 0) :
    legendreSym p q = (-1 : ℤ) ^ (gaussFloorSum p q).toNat := by
  rw [legendreSym_eq_prod_halfSign hp2 hq]
  calc
    ∏ a ∈ halfSystem p, halfSign p q a
        = ∏ a ∈ halfSystem p, (-1 : ℤ) ^ ⌊(2 * (q : ℝ) * a) / p⌋.toNat :=
      Finset.prod_congr rfl fun a ha ↦ halfSign_eq_neg_one_pow_floor hp2 hq ha
    _ = (-1 : ℤ) ^ ∑ a ∈ halfSystem p, ⌊(2 * (q : ℝ) * a) / p⌋.toNat := by
      rw [Finset.prod_pow_eq_pow_sum]
    _ = (-1 : ℤ) ^ (gaussFloorSum p q).toNat := by
      congr 1
      have hsum :
          ((∑ a ∈ halfSystem p, ⌊(2 * (q : ℝ) * a) / p⌋.toNat : ℕ) : ℤ) =
            gaussFloorSum p q := by
        rw [gaussFloorSum_def, Nat.cast_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        exact Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))
      omega

end GaussLemma

section ParityReduction

/-- Base case of the floor reflection identity: for `a : ℤ` and `0 < x < 1`,
`⌊(a : ℝ) - x⌋ = a - 1`. -/
theorem floor_intCast_sub_of_Ioo (a : ℤ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ⌊(a : ℝ) - x⌋ = a - 1 := by
  rw [Int.floor_eq_iff, Int.cast_sub, Int.cast_one]
  constructor <;> linarith

/-- Periodicity of `x ↦ ⌊(a : ℝ) - x⌋ + ⌊x⌋` under integer shifts `x ↦ x + z`. -/
theorem floor_intCast_sub_add_floor_shift (a z : ℤ) (x : ℝ) :
    ⌊(a : ℝ) - (x + z)⌋ + ⌊x + z⌋ = ⌊(a : ℝ) - x⌋ + ⌊x⌋ := by
  have h1 : (a : ℝ) - (x + z) = ((a : ℝ) - x) - (z : ℤ) := by ring
  rw [h1, Int.floor_sub_intCast, Int.floor_add_intCast]
  ring

/-- Floor reflection identity: for `a : ℤ` and `x ∈ ℝ \ ℤ`, `⌊(a : ℝ) - x⌋ = a - 1 - ⌊x⌋`. -/
theorem floor_intCast_sub_of_notMem_range (a : ℤ) {x : ℝ} (hx : x ∉ Set.range Int.cast) :
    ⌊(a : ℝ) - x⌋ = a - 1 - ⌊x⌋ := by
  have hfr_ne : Int.fract x ≠ 0 := Int.fract_ne_zero_iff.mpr hx
  have hfr0 : 0 < Int.fract x := lt_of_le_of_ne (Int.fract_nonneg x) hfr_ne.symm
  have hfr1 : Int.fract x < 1 := Int.fract_lt_one x
  have hbase : ⌊(a : ℝ) - Int.fract x⌋ = a - 1 := floor_intCast_sub_of_Ioo a hfr0 hfr1
  have hshift := floor_intCast_sub_add_floor_shift a ⌊x⌋ (Int.fract x)
  rw [Int.fract_add_floor, Int.floor_fract, add_zero, hbase] at hshift
  omega

/-- For an odd prime `p`, `(q : ZMod p) ≠ 0`, and `a ∈ halfSystem p`, the real number
`(2 * q * a : ℝ) / p` is not an integer. -/
theorem two_mul_div_notMem_intRange {p q a : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hq : (q : ZMod p) ≠ 0) (ha : a ∈ halfSystem p) :
    (2 * (q : ℝ) * a) / p ∉ Set.range Int.cast := by
  rintro ⟨z, hz⟩
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have h2qa_real : 2 * (q : ℝ) * a = ((2 * q * a : ℕ) : ℝ) := by push_cast; ring
  have hzp_real : (z : ℝ) * p = ((z * p : ℤ) : ℝ) := by push_cast; ring
  have hreal : (((2 * q * a : ℕ) : ℤ) : ℝ) = ((z * p : ℤ) : ℝ) := by
    have hmul := congrArg (· * (p : ℝ)) hz
    rw [div_mul_cancel₀ _ hp_ne] at hmul
    rw [Int.cast_natCast, ← h2qa_real, ← hzp_real, ← hmul]
  have hint : ((2 * q * a : ℕ) : ℤ) = z * (p : ℤ) := Int.cast_injective hreal
  have hdvd : (p : ℕ) ∣ 2 * q * a := by
    rw [← Int.natCast_dvd_natCast, hint]
    exact dvd_mul_left _ _
  have hzmod : ((2 * q * a : ℕ) : ZMod p) = 0 :=
    (CharP.cast_eq_zero_iff (ZMod p) p (2 * q * a)).mpr hdvd
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp h
    have hle := Nat.le_of_dvd (by decide) hd
    have h2le := hp.out.two_le
    omega
  have ha_bounds := pos_and_lt_of_mem_halfSystem hp.out.two_le ha
  have ha0 : (a : ZMod p) ≠ 0 := by
    rw [ne_eq, CharP.cast_eq_zero_iff (ZMod p) p a]
    exact Nat.not_dvd_of_pos_of_lt ha_bounds.1 ha_bounds.2
  push_cast at hzmod
  rcases mul_eq_zero.mp hzmod with h2q | ha'
  · rcases mul_eq_zero.mp h2q with h2' | hq'
    · exact h2 h2'
    · exact hq hq'
  · exact ha0 ha'

/-- Pairing identity: for an odd prime `p`, `(q : ZMod p) ≠ 0`, and `a ∈ halfSystem p`,
`⌊(2 * q * a) / p⌋ + ⌊q * (p - 2 * a) / p⌋ = q - 1`. -/
theorem floor_two_mul_add_floor_sub_two_mul {p q a : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hq : (q : ZMod p) ≠ 0) (ha : a ∈ halfSystem p) :
    ⌊(2 * (q : ℝ) * a) / p⌋ + ⌊((q : ℝ) * ((p - 2 * a : ℕ) : ℝ)) / p⌋ = (q : ℤ) - 1 := by
  have hodd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp.out).mpr hp2
  rw [mem_halfSystem] at ha
  have h2a_le : 2 * a ≤ p := by omega
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hrew :
      ((q : ℝ) * ((p - 2 * a : ℕ) : ℝ)) / p =
        ((q : ℤ) : ℝ) - (2 * (q : ℝ) * a) / p := by
    rw [Nat.cast_sub h2a_le, Int.cast_natCast]
    have hcast : ((2 * a : ℕ) : ℝ) = 2 * (a : ℝ) := by push_cast; ring
    rw [hcast]
    field_simp [hp_ne]
  have ha' : a ∈ halfSystem p := mem_halfSystem.mpr ha
  rw [hrew, floor_intCast_sub_of_notMem_range (q : ℤ) (two_mul_div_notMem_intRange hp2 hq ha')]
  ring

/-- The Eisenstein floor sum $\mu(p, q) = \sum_{a \in A} \lfloor qa/p \rfloor$. -/
noncomputable def eisensteinFloorSum (p q : ℕ) : ℤ :=
  ∑ a ∈ halfSystem p, ⌊((q : ℝ) * a) / p⌋

/-- Definitional unfolding of `eisensteinFloorSum`. -/
theorem eisensteinFloorSum_def (p q : ℕ) :
    eisensteinFloorSum p q = ∑ a ∈ halfSystem p, ⌊((q : ℝ) * a) / p⌋ := by
  rfl

/-- `eisensteinFloorSum p q` is nonnegative. -/
theorem eisensteinFloorSum_nonneg (p q : ℕ) : 0 ≤ eisensteinFloorSum p q :=
  Finset.sum_nonneg fun _ _ ↦ Int.floor_nonneg.mpr (by positivity)

/-- Parity equivalence between `gaussFloorSum` and `eisensteinFloorSum`: for distinct odd primes
`p` and `q` (more generally, odd prime `p`, odd `q`, and `(q : ZMod p) ≠ 0`),
$\sum_{a \in A} \lfloor 2qa/p \rfloor \equiv \sum_{a \in A} \lfloor qa/p \rfloor \pmod 2$. -/
theorem gaussFloorSum_modEq_eisensteinFloorSum {p q : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hq_odd : Odd q) (hq : (q : ZMod p) ≠ 0) :
    gaussFloorSum p q ≡ eisensteinFloorSum p q [ZMOD 2] := by
  have hp_odd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two hp.out).mpr hp2
  rw [gaussFloorSum_def, eisensteinFloorSum_def]
  have hsplit_lhs :
      ∑ a ∈ halfSystem p, ⌊(2 * (q : ℝ) * a) / p⌋ =
        (∑ a ∈ (halfSystem p).filter (fun a ↦ 2 * a ≤ p / 2), ⌊(2 * (q : ℝ) * a) / p⌋) +
          (∑ a ∈ (halfSystem p).filter (fun a ↦ ¬ 2 * a ≤ p / 2), ⌊(2 * (q : ℝ) * a) / p⌋) :=
    (Finset.sum_filter_add_sum_filter_not (halfSystem p) (fun a ↦ 2 * a ≤ p / 2) _).symm
  have hsplit_rhs :
      ∑ a ∈ halfSystem p, ⌊((q : ℝ) * a) / p⌋ =
        (∑ c ∈ (halfSystem p).filter (fun c ↦ c % 2 = 0), ⌊((q : ℝ) * c) / p⌋) +
          (∑ c ∈ (halfSystem p).filter (fun c ↦ ¬ c % 2 = 0), ⌊((q : ℝ) * c) / p⌋) :=
    (Finset.sum_filter_add_sum_filter_not (halfSystem p) (fun c ↦ c % 2 = 0) _).symm
  have heven_eq :
      ∑ a ∈ (halfSystem p).filter (fun a ↦ 2 * a ≤ p / 2), ⌊(2 * (q : ℝ) * a) / p⌋ =
        ∑ c ∈ (halfSystem p).filter (fun c ↦ c % 2 = 0), ⌊((q : ℝ) * c) / p⌋ := by
    refine Finset.sum_bij' (fun a _ ↦ 2 * a) (fun c _ ↦ c / 2) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, mem_halfSystem] at ha ⊢
      exact ⟨⟨by omega, ha.2⟩, by omega⟩
    · intro c hc
      rw [Finset.mem_filter, mem_halfSystem] at hc ⊢
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro a _; omega
    · intro c hc
      rw [Finset.mem_filter] at hc
      omega
    · intro a _
      congr 1
      push_cast
      ring
  have hodd_pair :
      (∑ a ∈ (halfSystem p).filter (fun a ↦ ¬ 2 * a ≤ p / 2), ⌊(2 * (q : ℝ) * a) / p⌋) +
          (∑ c ∈ (halfSystem p).filter (fun c ↦ ¬ c % 2 = 0), ⌊((q : ℝ) * c) / p⌋) =
        (((halfSystem p).filter (fun a ↦ ¬ 2 * a ≤ p / 2)).card : ℤ) * ((q : ℤ) - 1) := by
    have hbij :
        ∑ c ∈ (halfSystem p).filter (fun c ↦ ¬ c % 2 = 0), ⌊((q : ℝ) * c) / p⌋ =
          ∑ a ∈ (halfSystem p).filter (fun a ↦ ¬ 2 * a ≤ p / 2),
            ⌊((q : ℝ) * ((p - 2 * a : ℕ) : ℝ)) / p⌋ := by
      refine (Finset.sum_bij' (fun a _ ↦ p - 2 * a) (fun c _ ↦ (p - c) / 2)
        ?_ ?_ ?_ ?_ ?_).symm
      · intro a ha
        rw [Finset.mem_filter, mem_halfSystem] at ha ⊢
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro c hc
        rw [Finset.mem_filter, mem_halfSystem] at hc ⊢
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro a ha
        rw [Finset.mem_filter, mem_halfSystem] at ha
        omega
      · intro c hc
        rw [Finset.mem_filter, mem_halfSystem] at hc
        omega
      · intro a _
        rfl
    rw [hbij, ← Finset.sum_add_distrib]
    calc
      ∑ a ∈ (halfSystem p).filter (fun a ↦ ¬ 2 * a ≤ p / 2),
          (⌊(2 * (q : ℝ) * a) / p⌋ + ⌊((q : ℝ) * ((p - 2 * a : ℕ) : ℝ)) / p⌋)
          = ∑ _a ∈ (halfSystem p).filter (fun a ↦ ¬ 2 * a ≤ p / 2), ((q : ℤ) - 1) := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        exact floor_two_mul_add_floor_sub_two_mul hp2 hq (Finset.mem_filter.mp ha).1
      _ = (((halfSystem p).filter (fun a ↦ ¬ 2 * a ≤ p / 2)).card : ℤ) * ((q : ℤ) - 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsplit_lhs, hsplit_rhs, heven_eq]
  rw [Int.modEq_iff_dvd]
  obtain ⟨k, hk⟩ := hq_odd
  set S₁ := ∑ c ∈ (halfSystem p).filter (fun c ↦ c % 2 = 0), ⌊((q : ℝ) * c) / p⌋
  set S₂ := ∑ a ∈ (halfSystem p).filter (fun a ↦ ¬ 2 * a ≤ p / 2), ⌊(2 * (q : ℝ) * a) / p⌋
  set S₂' := ∑ c ∈ (halfSystem p).filter (fun c ↦ ¬ c % 2 = 0), ⌊((q : ℝ) * c) / p⌋
  set N : ℤ := (((halfSystem p).filter (fun a ↦ ¬ 2 * a ≤ p / 2)).card : ℤ)
  have hdiff : (S₁ + S₂') - (S₁ + S₂) = 2 * S₂' - (S₂ + S₂') := by ring
  have hq_sub : (q : ℤ) - 1 = 2 * (k : ℤ) := by omega
  rw [hdiff, hodd_pair, hq_sub]
  refine ⟨S₂' - N * (k : ℤ), ?_⟩
  ring

/-- Eisenstein's floor formula: for an odd prime `p`, odd `q`, and `(q : ZMod p) ≠ 0`,
`legendreSym p q = (-1) ^ (eisensteinFloorSum p q).toNat`. -/
theorem legendreSym_eq_neg_one_pow_eisensteinFloorSum {p q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hq_odd : Odd q) (hq : (q : ZMod p) ≠ 0) :
    legendreSym p q = (-1 : ℤ) ^ (eisensteinFloorSum p q).toNat := by
  rw [gauss_lemma_floor hp2 hq]
  have hmod := gaussFloorSum_modEq_eisensteinFloorSum hp2 hq_odd hq
  have hm_nn := gaussFloorSum_nonneg p q
  have hmu_nn := eisensteinFloorSum_nonneg p q
  obtain ⟨d, hd⟩ := Int.modEq_iff_dvd.mp hmod
  have hnat_parity : (gaussFloorSum p q).toNat % 2 = (eisensteinFloorSum p q).toNat % 2 := by
    omega
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := (eisensteinFloorSum p q).toNat),
    hnat_parity]

/-- Symmetric product identity `(q / p) * (p / q) = (-1)^(μ + ν)` for distinct odd primes `p`
and `q`. -/
theorem legendreSym_mul_symm_eq_neg_one_pow {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) :
    legendreSym q p * legendreSym p q =
      (-1 : ℤ) ^ (eisensteinFloorSum q p + eisensteinFloorSum p q).toNat := by
  have hp_odd : Odd p := hp.out.odd_of_ne_two hp2
  have hq_odd : Odd q := hq.out.odd_of_ne_two hq2
  have hqp0 : (q : ZMod p) ≠ 0 := by
    rw [ne_eq, CharP.cast_eq_zero_iff (ZMod p) p q]
    intro hd
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp hd)
  have hpq0 : (p : ZMod q) ≠ 0 := by
    rw [ne_eq, CharP.cast_eq_zero_iff (ZMod q) q p]
    intro hd
    exact hpq.symm ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp hd)
  rw [legendreSym_eq_neg_one_pow_eisensteinFloorSum hq2 hp_odd hpq0,
    legendreSym_eq_neg_one_pow_eisensteinFloorSum hp2 hq_odd hqp0, ← pow_add,
    ← Int.toNat_add (eisensteinFloorSum_nonneg q p) (eisensteinFloorSum_nonneg p q)]

end ParityReduction

end Papers.arxiv_2206_01170
