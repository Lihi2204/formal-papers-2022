module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Zhang, H. D. Yan, "On the c-differential
   spectrum of power functions over finite fields", arXiv:2201.06172 (v1),
   https://arxiv.org/abs/2201.06172. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Finset.Interval
public import Papers.arxiv_2201_06172.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# General Identities for the $c$-Differential Spectrum of Power Functions

This module formalizes Section 3 (`Theorem 1` / `properties1`) of Zhang–Yan
(`arXiv:2201.06172v1`): the linear and second-moment identities for the $c$-differential
spectrum counts ${}_c\omega_i$ of a power function $F(x) = x^d$ over a finite field
$\mathbb{F}_q$ with $c \ne 1$ and $d > 0$.

## Main declarations

* `Papers.arxiv_2201_06172.cN4`: the $4$-variable solution count ${}_c N_4$.
* `Papers.arxiv_2201_06172.cPairCount`: the $2$-variable difference pair count
  ${}_c n(\alpha, \beta)$.
* `Papers.arxiv_2201_06172.sum_cDiffSpectrumCount_eq_card`:
  $\sum_{i=0}^{{}_c\Delta_F} {}_c\omega_i = q$.
* `Papers.arxiv_2201_06172.sum_mul_cDiffSpectrumCount_eq_card`:
  $\sum_{i=0}^{{}_c\Delta_F} i \cdot {}_c\omega_i = q$.
* `Papers.arxiv_2201_06172.cN4_eq_sum_sq_cDiffSpectrumCount`,
  `Papers.arxiv_2201_06172.sum_sq_mul_cDiffSpectrumCount_eq`:
  the second-moment identity
  $\sum_{i=0}^{{}_c\Delta_F} i^2 \cdot {}_c\omega_i = \frac{{}_c N_4 - 1}{q - 1} - \gcd(d, q - 1)$.

## Source correspondence

* `arXiv:2201.06172v1`:
  * Section 3, Theorem 1 (`properties1`), Eq. (1):
    `sum_cDiffSpectrumCount_eq_card`, `sum_mul_cDiffSpectrumCount_eq_card`.
  * Section 3, Theorem 1 (`properties1`), Eq. (2)–(3):
    `cN4`, `cN4_eq_sum_sq_cDiffSpectrumCount`, `sum_sq_mul_cDiffSpectrumCount_eq`.
  * Section 3 proof auxiliary ${}_c n(\alpha, \beta)$:
    `cPairCount`, `cN4_eq_sum_sq_cPairCount`.

## Formalization Notes

None in this module (`0 < d` is the standing power-function exponent positivity assumption).
-/

public section

namespace Papers.arxiv_2201_06172

section Definitions

/-- The $4$-variable count ${}_c N_4$ of solutions $(x_1, x_2, x_3, x_4) \in K^4$ to
$x_1 - x_2 + x_3 - x_4 = 0$ and $x_1^d - c x_2^d + c x_3^d - x_4^d = 0$. -/
noncomputable def cN4 (K : Type*) [Field K] (d : ℕ) (c : K) : ℕ :=
  Nat.card {p : K × K × K × K //
    p.1 - p.2.1 + p.2.2.1 - p.2.2.2 = 0 ∧
      p.1 ^ d - c * p.2.1 ^ d + c * p.2.2.1 ^ d - p.2.2.2 ^ d = 0}

theorem cN4_def (K : Type*) [Field K] (d : ℕ) (c : K) :
    cN4 K d c = Nat.card {p : K × K × K × K //
      p.1 - p.2.1 + p.2.2.1 - p.2.2.2 = 0 ∧
        p.1 ^ d - c * p.2.1 ^ d + c * p.2.2.1 ^ d - p.2.2.2 ^ d = 0} := by
  rfl

/-- The auxiliary pair count ${}_c n(\alpha, \beta)$ of solutions $(x, y) \in K^2$ to
$x - y = \alpha$ and $x^d - c y^d = \beta$. -/
noncomputable def cPairCount (K : Type*) [Field K] (d : ℕ) (c α β : K) : ℕ :=
  Nat.card {p : K × K // p.1 - p.2 = α ∧ p.1 ^ d - c * p.2 ^ d = β}

theorem cPairCount_def (K : Type*) [Field K] (d : ℕ) (c α β : K) :
    cPairCount K d c α β =
      Nat.card {p : K × K // p.1 - p.2 = α ∧ p.1 ^ d - c * p.2 ^ d = β} := by
  rfl

end Definitions

section SpectrumSums

variable {K : Type*} [Field K] [Finite K]

/-- Over a finite field $K$, $\sum_{i=0}^{{}_c\Delta_F} {}_c\omega_i = |K|$ for any function
$F : K \to K$ and $c \in K$. -/
theorem sum_cDiffSpectrumCount_eq_card (F : K → K) (c : K) :
    ∑ i ∈ Finset.Icc 0 (cDiffUniformity F c), cDiffSpectrumCount F c i = Nat.card K :=
  sum_cDiffSpectrumCount_eq_card_of_le F c _
    (fun b ↦ le_cDiffUniformity F c 1 b (fun _ ↦ one_ne_zero))

/-- Weighted first moment of `cDiffSpectrumCount` over any upper bound `k` exceeding all
`cDiffEntry F c 1 b`. -/
theorem sum_mul_cDiffSpectrumCount_eq_card_of_le (F : K → K) (c : K) (k : ℕ)
    (hle : ∀ b : K, cDiffEntry F c 1 b ≤ k) :
    ∑ i ∈ Finset.Icc 0 k, i * cDiffSpectrumCount F c i = Nat.card K := by
  classical
  cases nonempty_fintype K
  have hterm :
      ∑ i ∈ Finset.Icc 0 k, i * cDiffSpectrumCount F c i =
        ∑ i ∈ Finset.Icc 0 k,
          ∑ b ∈ Finset.univ.filter fun b : K ↦ cDiffEntry F c 1 b = i, cDiffEntry F c 1 b := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cDiffSpectrumCount_eq_card_filter]
    have hconst :
        (∑ b ∈ Finset.univ.filter fun b : K ↦ cDiffEntry F c 1 b = i, cDiffEntry F c 1 b) =
          ∑ _b ∈ Finset.univ.filter fun b : K ↦ cDiffEntry F c 1 b = i, i := by
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      exact (Finset.mem_filter.mp hb).2
    rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    exact congrArg (· * i)
      (congrArg Finset.card (Finset.filter_congr_decidable Finset.univ
        (fun b : K ↦ cDiffEntry F c 1 b = i) _))
  rw [hterm,
    Finset.sum_fiberwise_of_maps_to (fun b _ ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, hle b⟩)]
  have hfib : ∀ b : K, cDiffEntry F c 1 b =
      ∑ _x ∈ Finset.univ.filter fun x : K ↦ F (x + 1) - c * F x = b, (1 : ℕ) := by
    intro b
    rw [cDiffEntry_eq_card_filter, Finset.sum_const, smul_eq_mul, mul_one]
  simp_rw [hfib]
  rw [Finset.sum_fiberwise (Finset.univ : Finset K) (fun x : K ↦ F (x + 1) - c * F x)
    (fun _ : K ↦ (1 : ℕ))]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Nat.card_eq_fintype_card]

/-- Over a finite field $K$, $\sum_{i=0}^{{}_c\Delta_F} i \cdot {}_c\omega_i = |K|$ for any
function $F : K \to K$ and $c \in K$. -/
theorem sum_mul_cDiffSpectrumCount_eq_card (F : K → K) (c : K) :
    ∑ i ∈ Finset.Icc 0 (cDiffUniformity F c), i * cDiffSpectrumCount F c i = Nat.card K :=
  sum_mul_cDiffSpectrumCount_eq_card_of_le F c _
    (fun b ↦ le_cDiffUniformity F c 1 b (fun _ ↦ one_ne_zero))

omit [Finite K] in
/-- Second moment of `cDiffSpectrumCount` equals `∑ b : K, (cDiffEntry F c 1 b) ^ 2` for any
upper bound `k` exceeding all `cDiffEntry F c 1 b`. -/
theorem sum_sq_mul_cDiffSpectrumCount_eq_sum_sq_of_le [Fintype K] (F : K → K) (c : K) (k : ℕ)
    (hle : ∀ b : K, cDiffEntry F c 1 b ≤ k) :
    ∑ i ∈ Finset.Icc 0 k, i ^ 2 * cDiffSpectrumCount F c i =
      ∑ b ∈ Finset.univ, (cDiffEntry F c 1 b) ^ 2 := by
  classical
  have hterm :
      ∑ i ∈ Finset.Icc 0 k, i ^ 2 * cDiffSpectrumCount F c i =
        ∑ i ∈ Finset.Icc 0 k,
          ∑ b ∈ Finset.univ.filter fun b : K ↦ cDiffEntry F c 1 b = i,
            (cDiffEntry F c 1 b) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cDiffSpectrumCount_eq_card_filter]
    have hconst :
        (∑ b ∈ Finset.univ.filter fun b : K ↦ cDiffEntry F c 1 b = i,
            (cDiffEntry F c 1 b) ^ 2) =
          ∑ _b ∈ Finset.univ.filter fun b : K ↦ cDiffEntry F c 1 b = i, i ^ 2 := by
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [(Finset.mem_filter.mp hb).2]
    rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    exact congrArg (· * i ^ 2)
      (congrArg Finset.card (Finset.filter_congr_decidable Finset.univ
        (fun b : K ↦ cDiffEntry F c 1 b = i) _))
  rw [hterm]
  exact Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset K))
    (t := Finset.Icc 0 k) (g := fun b : K ↦ cDiffEntry F c 1 b)
    (f := fun b : K ↦ (cDiffEntry F c 1 b) ^ 2)
    (fun b _ ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, hle b⟩)

end SpectrumSums

section SecondMoment

variable {K : Type*} [Field K] [Finite K]

omit [Finite K] in
/-- Decomposition of ${}_c N_4$ as $\sum_{\alpha, \beta \in K} ({}_c n(\alpha, \beta))^2$. -/
theorem cN4_eq_sum_sq_cPairCount [Fintype K] (d : ℕ) (c : K) :
    cN4 K d c = ∑ α : K, ∑ β : K, (cPairCount K d c α β) ^ 2 := by
  classical
  have e :
      {p : K × K × K × K //
        p.1 - p.2.1 + p.2.2.1 - p.2.2.2 = 0 ∧
          p.1 ^ d - c * p.2.1 ^ d + c * p.2.2.1 ^ d - p.2.2.2 ^ d = 0} ≃
      Σ ab : K × K,
        {p : K × K // p.1 - p.2 = ab.1 ∧ p.1 ^ d - c * p.2 ^ d = ab.2} ×
          {q : K × K // q.1 - q.2 = ab.1 ∧ q.1 ^ d - c * q.2 ^ d = ab.2} :=
    { toFun := fun ⟨⟨x₁, x₂, x₃, x₄⟩, h₁, h₂⟩ ↦
        ⟨(x₁ - x₂, x₁ ^ d - c * x₂ ^ d),
          (⟨(x₁, x₂), rfl, rfl⟩,
            ⟨(x₄, x₃), by linear_combination -h₁, by linear_combination -h₂⟩)⟩
      invFun := fun ⟨⟨_, _⟩, (⟨⟨x₁, x₂⟩, hx₁, hx₂⟩, ⟨⟨x₄, x₃⟩, hq₁, hq₂⟩)⟩ ↦
        ⟨(x₁, x₂, x₃, x₄),
          by linear_combination hx₁ - hq₁,
          by linear_combination hx₂ - hq₂⟩
      left_inv := fun ⟨⟨_, _, _, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨α, β⟩, (⟨⟨x₁, x₂⟩, hx₁, hx₂⟩, ⟨⟨x₄, x₃⟩, _, _⟩)⟩ ↦ by
        cases hx₁
        cases hx₂
        rfl }
  rw [cN4_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [Fintype.card_prod, ← sq, ← Nat.card_eq_fintype_card, ← cPairCount_def]
  exact Fintype.sum_prod_type _

omit [Finite K] in
/-- For `0 < d` and `c ≠ 1`, ${}_c n(0, 0) = 1$. -/
theorem cPairCount_zero_zero {d : ℕ} (hd : 0 < d) {c : K} (hc : c ≠ 1) :
    cPairCount K d c 0 0 = 1 := by
  have h1c : (1 : K) - c ≠ 0 := sub_ne_zero.mpr hc.symm
  rw [cPairCount_def]
  have e : {p : K × K // p.1 - p.2 = 0 ∧ p.1 ^ d - c * p.2 ^ d = 0} ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨(0, 0), sub_self 0, by simp [hd.ne']⟩
      left_inv := fun ⟨⟨x, y⟩, hxy, hpow⟩ ↦ by
        apply Subtype.ext
        have hx : x = y := sub_eq_zero.mp hxy
        subst hx
        have hmul : (1 - c) * x ^ d = 0 := by linear_combination hpow
        rcases mul_eq_zero.mp hmul with h0 | hx0
        · exact absurd h0 h1c
        · have hxz : x = 0 := (pow_eq_zero_iff hd.ne').mp hx0
          subst hxz
          rfl
      right_inv := fun () ↦ rfl }
  rw [Nat.card_congr e, Nat.card_unique]

omit [Finite K] in
/-- For `0 < d`, `c ≠ 1`, and `β ≠ 0`,
`cPairCount K d c 0 β = Nat.card {y : K // y ^ d = β / (1 - c)}`. -/
theorem cPairCount_zero_eq {d : ℕ} {c : K} (hc : c ≠ 1) (β : K) :
    cPairCount K d c 0 β = Nat.card {y : K // y ^ d = β / (1 - c)} := by
  have h1c : (1 : K) - c ≠ 0 := sub_ne_zero.mpr hc.symm
  rw [cPairCount_def]
  have e : {p : K × K // p.1 - p.2 = 0 ∧ p.1 ^ d - c * p.2 ^ d = β} ≃
      {y : K // y ^ d = β / (1 - c)} :=
    { toFun := fun ⟨⟨x, y⟩, hxy, hpow⟩ ↦ ⟨y, by
        have hx : x = y := sub_eq_zero.mp hxy
        subst hx
        rw [eq_div_iff h1c]
        linear_combination hpow⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨(y, y), sub_self y, by
        have hy' : (1 - c) * y ^ d = β := by
          rw [mul_comm]
          exact (eq_div_iff h1c).mp hy
        linear_combination hy'⟩
      left_inv := fun ⟨⟨x, y⟩, hxy, _⟩ ↦ by
        apply Subtype.ext
        ext
        · exact (sub_eq_zero.mp hxy).symm
        · rfl
      right_inv := fun ⟨y, _⟩ ↦ rfl }
  rw [Nat.card_congr e]

omit [Finite K] in
private lemma sum_sq_cPairCount_zero_ne_zero [Fintype K] [DecidableEq K] {d : ℕ} (hd : 0 < d)
    {c : K} (hc : c ≠ 1) :
    ∑ β ∈ (Finset.univ : Finset K).erase 0, (cPairCount K d c 0 β) ^ 2 =
      (Nat.card K - 1) * Nat.gcd d (Nat.card K - 1) := by
  classical
  have h1c : (1 : K) - c ≠ 0 := sub_ne_zero.mpr hc.symm
  have hcard_u : ∀ u : Kˣ,
      Nat.card {y : K // y ^ d = (u : K)} = Nat.card {v : Kˣ // v ^ d = u} := by
    intro u
    refine Nat.card_congr ?_
    refine
      { toFun := fun ⟨y, hy⟩ ↦
          have hy0 : y ≠ 0 := by
            rintro rfl
            rw [zero_pow hd.ne'] at hy
            exact u.ne_zero hy.symm
          ⟨Units.mk0 y hy0, Units.ext hy⟩
        invFun := fun ⟨v, hv⟩ ↦ ⟨v, congrArg Units.val hv⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext rfl
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Units.ext rfl) }
  have hbij :
      ∑ β ∈ (Finset.univ : Finset K).erase 0, (cPairCount K d c 0 β) ^ 2 =
        ∑ u : Kˣ, (Nat.card {v : Kˣ // v ^ d = u}) ^ 2 := by
    refine Finset.sum_bij
      (fun β hβ ↦ Units.mk0 (β / (1 - c))
        (div_ne_zero (Finset.mem_erase.mp hβ).1 h1c))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro β₁ h₁ β₂ h₂ heq
      have hval : β₁ / (1 - c) = β₂ / (1 - c) := congrArg Units.val heq
      exact (div_left_inj₀ h1c).mp hval
    · intro u _
      refine ⟨(u : K) * (1 - c), Finset.mem_erase.mpr
        ⟨mul_ne_zero u.ne_zero h1c, Finset.mem_univ _⟩, ?_⟩
      ext
      simp [mul_div_cancel_right₀ _ h1c]
    · intro β hβ
      rw [cPairCount_zero_eq hc β]
      congr 1
      exact hcard_u (Units.mk0 (β / (1 - c)) (div_ne_zero (Finset.mem_erase.mp hβ).1 h1c))
  rw [hbij]
  set φ : Kˣ →* Kˣ := powMonoidHom d
  have hfib : ∀ u : Kˣ,
      (Nat.card {v : Kˣ // v ^ d = u}) ^ 2 =
        if u ∈ φ.range then (Nat.card φ.ker) ^ 2 else 0 := by
    intro u
    split_ifs with hu
    · obtain ⟨v₀, hv₀⟩ := hu
      have e : {v : Kˣ // v ^ d = u} ≃ φ.ker :=
        { toFun := fun ⟨v, hv⟩ ↦ ⟨v * v₀⁻¹, by
            rw [MonoidHom.mem_ker, map_mul, map_inv]
            change φ v * (φ v₀)⁻¹ = 1
            rw [show φ v = u from hv, hv₀, mul_inv_cancel]⟩
          invFun := fun ⟨z, hz⟩ ↦ ⟨z * v₀, by
            have hz1 : φ z = 1 := MonoidHom.mem_ker.mp hz
            change φ (z * v₀) = u
            rw [map_mul, hz1, one_mul, hv₀]⟩
          left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (inv_mul_cancel_right v v₀)
          right_inv := fun ⟨z, _⟩ ↦ Subtype.ext (mul_inv_cancel_right z v₀) }
      rw [Nat.card_congr e]
    · have h0 : Nat.card {v : Kˣ // v ^ d = u} = 0 := by
        rw [Nat.card_eq_zero]
        exact Or.inl ⟨fun ⟨v, hv⟩ ↦ hu ⟨v, hv⟩⟩
      rw [h0, zero_pow two_ne_zero]
  simp_rw [hfib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hrange_card :
      (Finset.univ.filter fun u : Kˣ ↦ u ∈ φ.range).card = Nat.card φ.range := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hquot : Nat.card φ.range * Nat.card φ.ker = Nat.card Kˣ := by
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv]
    exact (Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker).symm
  rw [hrange_card, sq, ← mul_assoc, hquot,
    IsCyclic.card_powMonoidHom_ker (G := Kˣ) d, Nat.card_units, Nat.gcd_comm]

omit [Finite K] in
/-- For `α ≠ 0`, ${}_c n(\alpha, \beta) = {}_c\delta_F(1, \beta / \alpha^d)$ for the power
function $F(x) = x^d$. -/
theorem cPairCount_ne_zero (d : ℕ) (c : K) {α : K} (hα : α ≠ 0) (β : K) :
    cPairCount K d c α β =
      cDiffEntry (fun x : K ↦ x ^ d) c 1 (β / α ^ d) := by
  rw [← cDiffEntry_pow_eq_one d c hα β, cPairCount_def, cDiffEntry_def]
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨⟨x, y⟩, hxy, hpow⟩ ↦ ⟨y, by
        have hx : x = y + α := by linear_combination hxy
        rw [← hx]
        exact hpow⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨(y + α, y), by ring, hy⟩
      left_inv := fun ⟨⟨x, y⟩, hxy, _⟩ ↦ by
        apply Subtype.ext
        ext
        · change y + α = x
          linear_combination -hxy
        · rfl
      right_inv := fun ⟨y, _⟩ ↦ rfl }

/-- Full non-division identity for ${}_c N_4$ in **Theorem 1** (`properties1`): for `0 < d` and
`c ≠ 1`, `cN4 K d c` equals
`1 + (q - 1) * gcd d (q - 1) + (q - 1) * ∑ i ∈ Icc 0 Δ, i ^ 2 * ω_i`. -/
theorem cN4_eq_sum_sq_cDiffSpectrumCount {d : ℕ} (hd : 0 < d) {c : K} (hc : c ≠ 1) :
    cN4 K d c =
      1 + (Nat.card K - 1) * Nat.gcd d (Nat.card K - 1) +
        (Nat.card K - 1) *
          ∑ i ∈ Finset.Icc 0 (cDiffUniformity (fun x : K ↦ x ^ d) c),
            i ^ 2 * cDiffSpectrumCount (fun x : K ↦ x ^ d) c i := by
  classical
  cases nonempty_fintype K
  rw [cN4_eq_sum_sq_cPairCount, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
  have hzero_split :
      ∑ β : K, (cPairCount K d c 0 β) ^ 2 =
        1 + (Nat.card K - 1) * Nat.gcd d (Nat.card K - 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)),
      cPairCount_zero_zero hd hc, one_pow, sum_sq_cPairCount_zero_ne_zero hd hc]
  have hne_term : ∀ α ∈ (Finset.univ : Finset K).erase 0,
      ∑ β : K, (cPairCount K d c α β) ^ 2 =
        ∑ b : K, (cDiffEntry (fun x : K ↦ x ^ d) c 1 b) ^ 2 := by
    intro α hα
    have hα0 : α ≠ 0 := (Finset.mem_erase.mp hα).1
    have had : α ^ d ≠ 0 := pow_ne_zero d hα0
    simp_rw [cPairCount_ne_zero d c hα0]
    exact Equiv.sum_comp (Equiv.divRight₀ (α ^ d) had)
      (fun b : K ↦ (cDiffEntry (fun x : K ↦ x ^ d) c 1 b) ^ 2)
  rw [hzero_split, Finset.sum_congr rfl hne_term, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ← Nat.card_eq_fintype_card,
    smul_eq_mul]
  congr 1
  congr 1
  exact (sum_sq_mul_cDiffSpectrumCount_eq_sum_sq_of_le (fun x : K ↦ x ^ d) c _
    (fun b ↦ le_cDiffUniformity _ c 1 b (fun _ ↦ one_ne_zero))).symm

/-- Divisibility property `(Nat.card K - 1) ∣ (cN4 K d c - 1)` for `0 < d` and `c ≠ 1`. -/
theorem card_sub_one_dvd_cN4_sub_one {d : ℕ} (hd : 0 < d) {c : K} (hc : c ≠ 1) :
    Nat.card K - 1 ∣ cN4 K d c - 1 := by
  rw [cN4_eq_sum_sq_cDiffSpectrumCount hd hc, add_assoc, Nat.add_sub_cancel_left, ← mul_add]
  exact dvd_mul_right _ _

/-- **Theorem 1** (`properties1`, Eq. (2)): for a power function $F(x) = x^d$ over a finite
field $K$ of cardinality $q$ with $0 < d$ and $c \ne 1$,
$\sum_{i=0}^{{}_c\Delta_F} i^2 \cdot {}_c\omega_i = \frac{{}_c N_4 - 1}{q - 1} - \gcd(d, q - 1)$. -/
theorem sum_sq_mul_cDiffSpectrumCount_eq {d : ℕ} (hd : 0 < d) {c : K} (hc : c ≠ 1) :
    ∑ i ∈ Finset.Icc 0 (cDiffUniformity (fun x : K ↦ x ^ d) c),
      i ^ 2 * cDiffSpectrumCount (fun x : K ↦ x ^ d) c i =
      (cN4 K d c - 1) / (Nat.card K - 1) - Nat.gcd d (Nat.card K - 1) := by
  have hpos : 0 < Nat.card K - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
  have h := cN4_eq_sum_sq_cDiffSpectrumCount (K := K) hd hc
  have h1 : cN4 K d c - 1 = (Nat.card K - 1) *
      (Nat.gcd d (Nat.card K - 1) +
        ∑ i ∈ Finset.Icc 0 (cDiffUniformity (fun x : K ↦ x ^ d) c),
          i ^ 2 * cDiffSpectrumCount (fun x : K ↦ x ^ d) c i) := by
    rw [h, add_assoc, Nat.add_sub_cancel_left, mul_add]
  rw [h1, Nat.mul_div_cancel_left _ hpos, Nat.add_sub_cancel_left]

/-- Variant of **Theorem 1** (`properties1`, Eq. (2)) summed up to any upper bound `k` exceeding
all `cDiffEntry (· ^ d) c 1 b`. -/
theorem sum_sq_mul_cDiffSpectrumCount_eq_of_le {d : ℕ} (hd : 0 < d) {c : K} (hc : c ≠ 1)
    (k : ℕ) (hle : ∀ b : K, cDiffEntry (fun x : K ↦ x ^ d) c 1 b ≤ k) :
    ∑ i ∈ Finset.Icc 0 k, i ^ 2 * cDiffSpectrumCount (fun x : K ↦ x ^ d) c i =
      (cN4 K d c - 1) / (Nat.card K - 1) - Nat.gcd d (Nat.card K - 1) := by
  cases nonempty_fintype K
  have hsum :
      ∑ i ∈ Finset.Icc 0 k, i ^ 2 * cDiffSpectrumCount (fun x : K ↦ x ^ d) c i =
        ∑ i ∈ Finset.Icc 0 (cDiffUniformity (fun x : K ↦ x ^ d) c),
          i ^ 2 * cDiffSpectrumCount (fun x : K ↦ x ^ d) c i := by
    rw [sum_sq_mul_cDiffSpectrumCount_eq_sum_sq_of_le _ _ k hle,
      ← sum_sq_mul_cDiffSpectrumCount_eq_sum_sq_of_le _ _ _
        (fun b ↦ le_cDiffUniformity _ c 1 b (fun _ ↦ one_ne_zero))]
  rw [hsum, sum_sq_mul_cDiffSpectrumCount_eq hd hc]

end SecondMoment

end Papers.arxiv_2201_06172

end
