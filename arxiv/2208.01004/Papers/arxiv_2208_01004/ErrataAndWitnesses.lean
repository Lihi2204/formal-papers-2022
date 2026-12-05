module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Pal, "Some new classes of (almost)
   perfect $c$-nonlinear permutations", arXiv:2208.01004 (v1), https://arxiv.org/abs/2208.01004.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01004.FirstClass
public import Papers.arxiv_2208_01004.SecondClass
public import Papers.arxiv_2208_01004.ThirdClass

/-!
# Printed-Exponent Counterexamples and Intended-Domain Non-Vacuity Witnesses

This module supplements `Papers.arxiv_2208_01004.FirstClass`,
`Papers.arxiv_2208_01004.SecondClass`, and `Papers.arxiv_2208_01004.ThirdClass` for
Mohit Pal, *"Some new classes of (almost) perfect $c$-nonlinear permutations"*
(`arXiv:2208.01004v1`):

1. **Counterexamples to the printed exponent $\gamma^{2^i+1}$ in Theorem 4.1 (`\label{T3}`,
   `main.tex:282,286`)**: for $t = 2$ ($q = 4$), $i = 1$ ($\gcd(i, t) = 1$), and any odd
   $n \ge 1$ over $\mathbb{F}_{4^{2n}}$, there exists $\gamma \in \mathbb{F}_{16}^\times$
   satisfying the printed condition
   $\mathrm{Tr}_{16/4}(\gamma^{-(2^1+1)})^{(4-1)/\gcd(2^2-1, 2^2-1)} \ne 1$ while
   $\mathrm{Tr}_{16/4}(\gamma^{-2^{1+1}}) = 1$, causing $h(u / \gamma) = 0$ for all
   $u \in \mathbb{F}_4$, so $h$ is not a permutation and ${}_c \Delta_h \ge 4$ for every
   $c \ne 1$ (`thirdClassFun_printed_exponent_counterexample`,
   `thirdClassFun_printed_exponent_counterexample_galoisField_two_twelve`).
2. **Non-degenerate intended-domain non-vacuity witnesses**: concrete instantiations on
   `GaloisField 2 8` and `GaloisField 2 12` for:
   * Theorem 2.2 (`\label{T1}`, `nonvacuous_firstClassFun_galoisField_two_eight`),
   * Theorem 3.1 (`\label{T2}`, `nonvacuous_secondClassFun_galoisField_two_eight`), and
   * Theorem 4.1 (`\label{T3}`, both even $n$ and odd $n$,
     `nonvacuous_thirdClassFun_even_galoisField_two_eight`,
     `nonvacuous_thirdClassFun_odd_galoisField_two_twelve`).

## Main declarations

* `Papers.arxiv_2208_01004.thirdClassFun_printed_exponent_counterexample`,
  `Papers.arxiv_2208_01004.thirdClassFun_printed_exponent_counterexample_galoisField_two_twelve`:
  counterexamples to the printed $\gamma^{2^i+1}$ exponent in `main.tex:282,286`.
* `Papers.arxiv_2208_01004.nonvacuous_firstClassFun_galoisField_two_eight`,
  `Papers.arxiv_2208_01004.nonvacuous_secondClassFun_galoisField_two_eight`,
  `Papers.arxiv_2208_01004.nonvacuous_thirdClassFun_even_galoisField_two_eight`,
  `Papers.arxiv_2208_01004.nonvacuous_thirdClassFun_odd_galoisField_two_twelve`: concrete
  intended-domain non-vacuity witnesses for all three permutation classes.

## Source correspondence

* `main.tex` (`arXiv:2208.01004v1`):
  * Section 4 erratum (`main.tex:282,286` vs `main.tex:106,319`):
    `thirdClassFun_printed_exponent_counterexample`,
    `thirdClassFun_printed_exponent_counterexample_galoisField_two_twelve`.
  * Intended-domain witnesses for `\label{T1}`, `\label{T3}`:
    `nonvacuous_firstClassFun_galoisField_two_eight`,
    `nonvacuous_secondClassFun_galoisField_two_eight`,
    `nonvacuous_thirdClassFun_even_galoisField_two_eight`,
    `nonvacuous_thirdClassFun_odd_galoisField_two_twelve`.

## Formalization Notes

* Documents and proves the counterexample to the printed exponent $\gamma^{2^i+1}$ in
  `main.tex:282,286` (where `main.tex:106,319` use $\gamma^{2^{i+1}}$).
-/

public section

namespace Papers.arxiv_2208_01004

open Finset Polynomial TauCeti FiniteField PaperLib.FiniteField

/-! ### 1. Counterexample to the Printed Exponent $\gamma^{2^i+1}$ in `main.tex:282,286` -/

section PrintedExponentCounterexample

variable {F : Type*} [Field F] [Finite F] [CharP F 2]

/-- Over any finite field $F$ of characteristic $2$ whose degree over $\mathbb{F}_2$ is divisible
by $4$, there exists $\beta \in \mathbb{F}_{16}^\times$ satisfying $\beta^4 = \beta + 1$. -/
private lemma exists_mem_frobeniusFixedSubfield_four_pow_four_eq_add_one {M : ℕ}
    (hcard : Nat.card F = 2 ^ M) (hd4 : 4 ∣ M) :
    ∃ β ∈ frobeniusFixedSubfield F 2 4, β ≠ 0 ∧ β ^ 4 = β + 1 := by
  have hd2 : 2 ∣ M := dvd_trans (by decide : 2 ∣ 4) hd4
  obtain ⟨x, hx4, hx2⟩ :=
    exists_mem_frobeniusFixedSubfield_notMem_of_lt hcard (by decide : 2 < 4) hd2 hd4
  rw [mem_frobeniusFixedSubfield] at hx4 hx2
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  set w := x ^ 4 + x
  have hw_ne : w ≠ 0 := fun hw0 ↦ hx2 (by linear_combination hw0 - x * h2)
  have hx16 : x ^ 16 = x := hx4
  have hw4 : w ^ 4 = w := by
    calc w ^ 4 = (x ^ 4 + x) ^ 2 ^ 2 := rfl
      _ = (x ^ 4) ^ 2 ^ 2 + x ^ 2 ^ 2 := add_pow_expChar_pow (p := 2) (x ^ 4) x 2
      _ = x ^ 16 + x ^ 4 := by ring
      _ = w := by rw [hx16, add_comm]
  have hw16 : w ^ 16 = w := by
    have h16 : w ^ 16 = (w ^ 4) ^ 4 := by ring
    rw [h16, hw4, hw4]
  set β := x / w
  have hx_ne : x ≠ 0 := fun hx0 ↦ hx2 (by simp [hx0])
  have hβ_ne : β ≠ 0 := div_ne_zero hx_ne hw_ne
  have hβ16 : β ^ 2 ^ 4 = β := by
    dsimp [β]
    rw [div_pow, hx16, hw16]
  have hβ4 : β ^ 4 = β + 1 := by
    have hwx : x ^ 4 = x + w := by
      dsimp [w]
      rw [add_comm (x ^ 4) x, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    dsimp [β]
    rw [div_pow, hw4, hwx, add_div, div_self hw_ne]
  exact ⟨β, mem_frobeniusFixedSubfield.mpr hβ16, hβ_ne, hβ4⟩

/-- **Counterexample to the printed exponent $\gamma^{2^i+1}$ in Theorem 4.1 (`\label{T3}`,
`main.tex:282,286`)**: for $t = 2$ ($q = 4$), $i = 1$ ($\gcd(i, t) = 1$), and any odd $n \ge 1$
over a finite field $F$ of characteristic $2$ and cardinality $4^{2n}$, there exists
$\gamma \in \mathbb{F}_{16}^\times$ such that:
1. the printed trace condition holds:
   $\mathrm{Tr}_{16/4}(\gamma^{-(2^1+1)})^{(4-1)/\gcd(2^{1+1}-1, 2^2-1)} \ne 1$,
2. the intended trace equals $1$:
   $\mathrm{Tr}_{16/4}(\gamma^{-2^{1+1}}) = 1$,
3. $h(u / \gamma) = 0$ for every $u \in \mathbb{F}_4$, so $h$ is not bijective and
   `thirdClassPoly (2 ^ 2) n 1 γ` is not a permutation polynomial, and
4. for every $c \in F$, ${}_c \Delta_h(0, 0) \ge 4$, and for every $c \ne 1$,
   ${}_c \Delta_h \ge 4$ (so $h$ is neither P$c$N for $c \in \mathbb{F}_{16} \setminus \mathbb{F}_2$
   nor satisfies ${}_c \Delta_h \le 2$ for $c \in F \setminus \mathbb{F}_{16}$). -/
theorem thirdClassFun_printed_exponent_counterexample {n : ℕ} (hn : Odd n)
    (hcard : Nat.card F = (2 ^ 2) ^ (2 * n)) :
    ∃ γ ∈ frobeniusFixedSubfield F 2 (2 * 2),
      γ ≠ 0 ∧
      (traceSum (2 ^ 2) 2 (γ⁻¹ ^ (2 ^ 1 + 1))) ^
        ((2 ^ 2 - 1) / Nat.gcd (2 ^ (1 + 1) - 1) (2 ^ 2 - 1)) ≠ 1 ∧
      traceSum (2 ^ 2) 2 (γ⁻¹ ^ 2 ^ (1 + 1)) = 1 ∧
      (∀ u ∈ frobeniusFixedSubfield F 2 2,
        thirdClassFun (2 ^ 2) n 1 γ (u / γ) = 0) ∧
      ¬ Function.Bijective (thirdClassFun (2 ^ 2) n 1 γ) ∧
      ¬ (thirdClassPoly (2 ^ 2) n 1 γ).IsPermutation ∧
      (∀ c : F, 4 ≤ cDiffCount F (thirdClassFun (2 ^ 2) n 1 γ) c 0 0) ∧
      (∀ c : F, c ≠ 1 → 4 ≤ cDiffUniformity F (thirdClassFun (2 ^ 2) n 1 γ) c) := by
  have hcard' : Nat.card F = 2 ^ (4 * n) := by
    rw [hcard, ← pow_mul]
    ring_nf
  have hd4 : 4 ∣ 4 * n := dvd_mul_right 4 n
  have hd2 : 2 ∣ 4 * n := dvd_trans (by decide : 2 ∣ 4) hd4
  obtain ⟨β, hβ_mem, hβ_ne, hβ4⟩ :=
    exists_mem_frobeniusFixedSubfield_four_pow_four_eq_add_one hcard' hd4
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  set γ := β⁻¹
  have hγ_mem : γ ∈ frobeniusFixedSubfield F 2 (2 * 2) :=
    (frobeniusFixedSubfield F 2 4).inv_mem hβ_mem
  have hγ_ne : γ ≠ 0 := inv_ne_zero hβ_ne
  have hγ_inv : γ⁻¹ = β := inv_inv β
  have hprinted_tr : traceSum (2 ^ 2) 2 (γ⁻¹ ^ (2 ^ 1 + 1)) = β ^ 2 + β + 1 := by
    rw [hγ_inv, traceSum_two]
    change β ^ 3 + (β ^ 3) ^ 4 = β ^ 2 + β + 1
    have hβ12 : (β ^ 3) ^ 4 = (β + 1) ^ 3 := by
      calc (β ^ 3) ^ 4 = (β ^ 4) ^ 3 := by ring
        _ = (β + 1) ^ 3 := by rw [hβ4]
    rw [hβ12]
    linear_combination (β ^ 3 + β ^ 2 + β) * h2
  have hprinted_ne_one :
      (traceSum (2 ^ 2) 2 (γ⁻¹ ^ (2 ^ 1 + 1))) ^
        ((2 ^ 2 - 1) / Nat.gcd (2 ^ (1 + 1) - 1) (2 ^ 2 - 1)) ≠ 1 := by
    have hexp : (2 ^ 2 - 1) / Nat.gcd (2 ^ (1 + 1) - 1) (2 ^ 2 - 1) = 1 := by decide
    rw [hexp, pow_one, hprinted_tr]
    intro h1
    have hβ2 : β ^ 2 = β := by linear_combination h1 - β * h2
    have hβ4_eq : β ^ 4 = β := by
      calc β ^ 4 = (β ^ 2) ^ 2 := by ring
        _ = β := by rw [hβ2, hβ2]
    have h01 : (1 : F) = 0 := by linear_combination -hβ4 + hβ4_eq
    exact one_ne_zero h01
  have htrue_tr : traceSum (2 ^ 2) 2 (γ⁻¹ ^ 2 ^ (1 + 1)) = 1 := by
    rw [hγ_inv, traceSum_two]
    change β ^ 4 + (β ^ 4) ^ 4 = 1
    have hβ16 : (β ^ 4) ^ 4 = β + 1 + 1 := by
      rw [hβ4]
      have hadd := add_pow_expChar_pow (p := 2) β 1 2
      have h22 : (2 : ℕ) ^ 2 = 4 := by decide
      rw [h22, one_pow, hβ4] at hadd
      exact hadd
    rw [hβ16, hβ4]
    linear_combination (β + 1) * h2
  have hzero_on_f4 : ∀ u ∈ frobeniusFixedSubfield F 2 2,
      thirdClassFun (2 ^ 2) n 1 γ (u / γ) = 0 := by
    intro u hu
    rw [mem_frobeniusFixedSubfield] at hu
    have hu_eval := thirdClass_u_eval (t := 2) (n := n) 1 hcard hγ_mem 0 0 hu
      (by simp : (0 : F) ^ 2 ^ 2 = 0)
    have hq : 0 < 2 ^ 2 := by decide
    have hexp_pos : 0 < 2 ^ 1 * ((2 ^ 2) ^ 2 + 1) := by decide
    simp only [mul_zero, zero_mul, add_zero, zero_div, zero_pow hexp_pos.ne', traceSum_zero hq,
      zero_pow (by decide : 2 ^ 1 ≠ 0)] at hu_eval
    have hT : traceSum (2 ^ 2) (2 * n) (γ⁻¹ ^ 2 ^ (1 + 1)) = 1 := by
      rw [traceSum_gamma_inv_pow_odd hn 1 hγ_mem, htrue_tr]
    have hu4 : u ^ 2 ^ (1 + 1) = u := hu
    rw [thirdClassFun_def, mul_div_cancel₀ u hγ_ne, hu_eval, hT, hu4, mul_one,
      CharTwo.add_self_eq_zero]
  have hcDDT_ge_four : ∀ c : F, 4 ≤ cDiffCount F (thirdClassFun (2 ^ 2) n 1 γ) c 0 0 := by
    intro c
    let ψ : frobeniusFixedSubfield F 2 2 →
        {x : F // cDiffDeriv (thirdClassFun (2 ^ 2) n 1 γ) c 0 x = 0} :=
      fun ⟨u, hu⟩ ↦ ⟨u / γ, by
        rw [cDiffDeriv_zero_dir_of_char_two, hzero_on_f4 u hu, mul_zero]⟩
    have hψ_inj : Function.Injective ψ := fun ⟨u₁, _⟩ ⟨u₂, _⟩ h ↦
      Subtype.ext ((div_left_inj₀ hγ_ne).mp (congrArg Subtype.val h))
    have hcard_f4 : Nat.card (frobeniusFixedSubfield F 2 2) = 4 :=
      natCard_frobeniusFixedSubfield_of_dvd hcard' hd2
    rw [cDiffCount_eq_card_cDiffDeriv, ← hcard_f4]
    exact Nat.card_le_card_of_injective ψ hψ_inj
  have hcDiff_ge_four : ∀ c : F, c ≠ 1 →
      4 ≤ cDiffUniformity F (thirdClassFun (2 ^ 2) n 1 γ) c :=
    fun c hc1 ↦ (hcDDT_ge_four c).trans
      (cDiffCount_le_cDiffUniformity fun h1 ↦ (hc1 h1).elim)
  have hnot_bij : ¬ Function.Bijective (thirdClassFun (2 ^ 2) n 1 γ) := by
    rw [← isPerfectCNonlinear_zero_iff_bijective, isPerfectCNonlinear_def]
    have h4 := hcDiff_ge_four 0 zero_ne_one
    omega
  have hnot_perm : ¬ (thirdClassPoly (2 ^ 2) n 1 γ).IsPermutation := by
    rw [Polynomial.isPermutation_iff]
    simpa only [eval_thirdClassPoly] using hnot_bij
  exact ⟨γ, hγ_mem, hγ_ne, hprinted_ne_one, htrue_tr, hzero_on_f4, hnot_bij, hnot_perm,
    hcDDT_ge_four, hcDiff_ge_four⟩

/-- Concrete instantiation of `thirdClassFun_printed_exponent_counterexample` on
`GaloisField 2 12` ($t = 2$, $q = 4$, $n = 3$, $i = 1$), demonstrating that both conclusions (i)
and (ii) of Theorem 4.1 fail under the printed exponent $\gamma^{2^i+1}$ on active
parameters $c \in \mathbb{F}_{16} \setminus \mathbb{F}_2$ and
$c \in \mathbb{F}_{4^6} \setminus \mathbb{F}_{16}$. -/
theorem thirdClassFun_printed_exponent_counterexample_galoisField_two_twelve :
    ∃ γ ∈ frobeniusFixedSubfield (GaloisField 2 12) 2 (2 * 2),
      γ ≠ 0 ∧
      (traceSum (2 ^ 2) 2 (γ⁻¹ ^ (2 ^ 1 + 1))) ^
        ((2 ^ 2 - 1) / Nat.gcd (2 ^ (1 + 1) - 1) (2 ^ 2 - 1)) ≠ 1 ∧
      ¬ (thirdClassPoly (2 ^ 2) 3 1 γ).IsPermutation ∧
      (∃ c ∈ frobeniusFixedSubfield (GaloisField 2 12) 2 (2 * 2),
        c ∉ frobeniusFixedSubfield (GaloisField 2 12) 2 1 ∧
        ¬ IsPerfectCNonlinear (GaloisField 2 12) (thirdClassFun (2 ^ 2) 3 1 γ) c) ∧
      (∃ c : GaloisField 2 12,
        c ∉ frobeniusFixedSubfield (GaloisField 2 12) 2 (2 * 2) ∧
        ¬ (cDiffUniformity (GaloisField 2 12) (thirdClassFun (2 ^ 2) 3 1 γ) c ≤ 2)) := by
  have hcard12 : Nat.card (GaloisField 2 12) = 2 ^ 12 := GaloisField.card 2 12 (by decide)
  have hcard : Nat.card (GaloisField 2 12) = (2 ^ 2) ^ (2 * 3) := by rw [hcard12]; decide
  obtain ⟨γ, hγ_mem, hγ_ne, hprinted, -, -, -, hnot_perm, -, hcDiff⟩ :=
    thirdClassFun_printed_exponent_counterexample (F := GaloisField 2 12) (⟨1, rfl⟩ : Odd 3) hcard
  obtain ⟨c₁, hc₁_mem, hc₁_not_f2⟩ :=
    exists_mem_frobeniusFixedSubfield_notMem_of_lt hcard12 (by decide : 1 < 2 * 2)
      (by decide : 1 ∣ 12) (by decide : 2 * 2 ∣ 12)
  obtain ⟨c₂, -, hc₂_not_fq2⟩ :=
    exists_mem_frobeniusFixedSubfield_notMem_of_lt hcard12 (by decide : 2 * 2 < 12)
      (by decide : 2 * 2 ∣ 12) (dvd_refl 12)
  have hc₁_ne_one : c₁ ≠ 1 :=
    (ne_zero_and_ne_one_of_notMem_frobeniusFixedSubfield_one hc₁_not_f2).2.1
  have hc₂_not_f2 : c₂ ∉ frobeniusFixedSubfield (GaloisField 2 12) 2 1 := fun hc2 ↦
    hc₂_not_fq2 (frobeniusFixedSubfield_le_of_dvd (by decide : 1 ∣ 2 * 2) hc2)
  have hc₂_ne_one : c₂ ≠ 1 :=
    (ne_zero_and_ne_one_of_notMem_frobeniusFixedSubfield_one hc₂_not_f2).2.1
  refine ⟨γ, hγ_mem, hγ_ne, hprinted, hnot_perm, ⟨c₁, hc₁_mem, hc₁_not_f2, ?_⟩,
    ⟨c₂, hc₂_not_fq2, ?_⟩⟩
  · rw [isPerfectCNonlinear_def]; have h4 := hcDiff c₁ hc₁_ne_one; omega
  · have h4 := hcDiff c₂ hc₂_ne_one; omega

end PrintedExponentCounterexample

/-! ### 2. Non-Degenerate Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- Non-degenerate intended-domain non-vacuity witness for Theorem 2.2 on
`GaloisField 2 8` with $t = 2$ ($q = 4$), $n = 2$, $i = 1$ ($\gcd(i, t) = 1$), and
$\gamma \in \mathbb{F}_{16} \setminus \mathbb{F}_4$. -/
theorem nonvacuous_firstClassFun_galoisField_two_eight :
    ∃ γ ∈ frobeniusFixedSubfield (GaloisField 2 8) 2 (2 * 2),
      γ ∉ frobeniusFixedSubfield (GaloisField 2 8) 2 2 ∧
      γ ≠ 0 ∧
      (firstClassPoly (2 ^ 2) 2 1 γ).IsPermutation ∧
      (∃ c ∈ frobeniusFixedSubfield (GaloisField 2 8) 2 (2 * 2),
        c ∉ frobeniusFixedSubfield (GaloisField 2 8) 2 1 ∧
        IsPerfectCNonlinear (GaloisField 2 8) (firstClassFun (2 ^ 2) 2 1 γ) c) ∧
      (∃ c : GaloisField 2 8,
        c ∉ frobeniusFixedSubfield (GaloisField 2 8) 2 (2 * 2) ∧
        cDiffUniformity (GaloisField 2 8) (firstClassFun (2 ^ 2) 2 1 γ) c ≤ 2) := by
  have hcard8 : Nat.card (GaloisField 2 8) = 2 ^ 8 := GaloisField.card 2 8 (by decide)
  have hcard : Nat.card (GaloisField 2 8) = (2 ^ 2) ^ (2 * 2) := by rw [hcard8]; decide
  obtain ⟨γ, hγ_mem, hγ_not_f4⟩ :=
    exists_mem_frobeniusFixedSubfield_notMem_of_lt hcard8 (by decide : 2 < 2 * 2)
      (by decide : 2 ∣ 8) (by decide : 2 * 2 ∣ 8)
  have hγ_ne : γ ≠ 0 := fun h0 ↦ hγ_not_f4 (h0 ▸ (frobeniusFixedSubfield _ 2 2).zero_mem)
  obtain ⟨c₁, hc₁_mem, hc₁_not_f2⟩ :=
    exists_mem_frobeniusFixedSubfield_notMem_of_lt hcard8 (by decide : 1 < 2 * 2)
      (by decide : 1 ∣ 8) (by decide : 2 * 2 ∣ 8)
  obtain ⟨c₂, -, hc₂_not_fq2⟩ :=
    exists_mem_frobeniusFixedSubfield_notMem_of_lt hcard8 (by decide : 2 * 2 < 8)
      (by decide : 2 * 2 ∣ 8) (dvd_refl 8)
  refine ⟨γ, hγ_mem, hγ_not_f4, hγ_ne, isPermutation_firstClassPoly hcard hγ_mem hγ_ne,
    ⟨c₁, hc₁_mem, hc₁_not_f2,
      isPerfectCNonlinear_firstClassFun hcard hγ_mem hγ_ne hc₁_mem hc₁_not_f2⟩,
    ⟨c₂, hc₂_not_fq2,
      cDiffUniformity_firstClassFun_le_two (by decide) hcard hγ_mem hγ_ne hc₂_not_fq2⟩⟩

/-- Non-degenerate intended-domain non-vacuity witness for repaired Theorem 3.1 on
`GaloisField 2 8` with $t = 2$ ($q = 4$), $n = 2$, $\gamma \in \mathbb{F}_4 \setminus
\mathbb{F}_2$, and $c \in \mathbb{F}_{256} \setminus \mathbb{F}_{16}$. -/
theorem nonvacuous_secondClassFun_galoisField_two_eight :
    ∃ γ ∈ frobeniusFixedSubfield (GaloisField 2 8) 2 2,
      γ ∉ frobeniusFixedSubfield (GaloisField 2 8) 2 1 ∧
      γ ≠ 0 ∧
      (secondClassPoly (2 ^ 2) 2 γ).IsPermutation ∧
      ∃ c : GaloisField 2 8,
        c ∉ frobeniusFixedSubfield (GaloisField 2 8) 2 (2 * 2) ∧
        IsPerfectCNonlinear (GaloisField 2 8) (secondClassFun (2 ^ 2) 2 γ) c := by
  have hcard8 : Nat.card (GaloisField 2 8) = 2 ^ 8 := GaloisField.card 2 8 (by decide)
  have hcard : Nat.card (GaloisField 2 8) = (2 ^ 2) ^ (2 * 2) := by rw [hcard8]; decide
  obtain ⟨γ, hγ_mem, hγ_not_f2⟩ :=
    exists_mem_frobeniusFixedSubfield_notMem_of_lt hcard8 (by decide : 1 < 2)
      (by decide : 1 ∣ 8) (by decide : 2 ∣ 8)
  have hγ_ne : γ ≠ 0 := (ne_zero_and_ne_one_of_notMem_frobeniusFixedSubfield_one hγ_not_f2).1
  obtain ⟨c, -, hc_not_fq2⟩ :=
    exists_mem_frobeniusFixedSubfield_notMem_of_lt hcard8 (by decide : 2 * 2 < 8)
      (by decide : 2 * 2 ∣ 8) (dvd_refl 8)
  have hc_not_f2 : c ∉ frobeniusFixedSubfield (GaloisField 2 8) 2 1 := fun hc1 ↦
    hc_not_fq2 (frobeniusFixedSubfield_le_of_dvd (by decide : 1 ∣ 2 * 2) hc1)
  exact ⟨γ, hγ_mem, hγ_not_f2, hγ_ne, isPermutation_secondClassPoly hcard hγ_mem hγ_ne,
    c, hc_not_fq2,
    isPerfectCNonlinear_secondClassFun_of_n_le_two hcard (by decide) hγ_mem hγ_ne hc_not_f2⟩

/-- Non-degenerate intended-domain non-vacuity witness for the even-$n$ branch of Theorem 4.1 on
`GaloisField 2 8` with $t = 2$ ($q = 4$), $n = 2$, $i = 1$ ($\gcd(i, t) = 1$),
and $\gamma \in \mathbb{F}_{16} \setminus \mathbb{F}_4$. -/
theorem nonvacuous_thirdClassFun_even_galoisField_two_eight :
    ∃ γ ∈ frobeniusFixedSubfield (GaloisField 2 8) 2 (2 * 2),
      γ ∉ frobeniusFixedSubfield (GaloisField 2 8) 2 2 ∧
      γ ≠ 0 ∧
      (thirdClassPoly (2 ^ 2) 2 1 γ).IsPermutation ∧
      (∃ c ∈ frobeniusFixedSubfield (GaloisField 2 8) 2 (2 * 2),
        c ∉ frobeniusFixedSubfield (GaloisField 2 8) 2 1 ∧
        IsPerfectCNonlinear (GaloisField 2 8) (thirdClassFun (2 ^ 2) 2 1 γ) c) ∧
      (∃ c : GaloisField 2 8,
        c ∉ frobeniusFixedSubfield (GaloisField 2 8) 2 (2 * 2) ∧
        cDiffUniformity (GaloisField 2 8) (thirdClassFun (2 ^ 2) 2 1 γ) c ≤ 2) := by
  have hcard8 : Nat.card (GaloisField 2 8) = 2 ^ 8 := GaloisField.card 2 8 (by decide)
  have hcard : Nat.card (GaloisField 2 8) = (2 ^ 2) ^ (2 * 2) := by rw [hcard8]; decide
  obtain ⟨γ, hγ_mem, hγ_not_f4⟩ :=
    exists_mem_frobeniusFixedSubfield_notMem_of_lt hcard8 (by decide : 2 < 2 * 2)
      (by decide : 2 ∣ 8) (by decide : 2 * 2 ∣ 8)
  have hγ_ne : γ ≠ 0 := fun h0 ↦ hγ_not_f4 (h0 ▸ (frobeniusFixedSubfield _ 2 2).zero_mem)
  have hn : Even 2 ∨ (Odd 2 ∧ (traceSum (2 ^ 2) 2 (γ⁻¹ ^ 2 ^ (1 + 1))) ^
      ((2 ^ 2 - 1) / Nat.gcd (2 ^ (1 + 1) - 1) (2 ^ 2 - 1)) ≠ 1) := Or.inl ⟨1, rfl⟩
  obtain ⟨c₁, hc₁_mem, hc₁_not_f2⟩ :=
    exists_mem_frobeniusFixedSubfield_notMem_of_lt hcard8 (by decide : 1 < 2 * 2)
      (by decide : 1 ∣ 8) (by decide : 2 * 2 ∣ 8)
  obtain ⟨c₂, -, hc₂_not_fq2⟩ :=
    exists_mem_frobeniusFixedSubfield_notMem_of_lt hcard8 (by decide : 2 * 2 < 8)
      (by decide : 2 * 2 ∣ 8) (dvd_refl 8)
  refine ⟨γ, hγ_mem, hγ_not_f4, hγ_ne, isPermutation_thirdClassPoly hcard hγ_mem hγ_ne hn,
    ⟨c₁, hc₁_mem, hc₁_not_f2,
      isPerfectCNonlinear_thirdClassFun hcard hγ_mem hγ_ne hn hc₁_mem hc₁_not_f2⟩,
    ⟨c₂, hc₂_not_fq2,
      cDiffUniformity_thirdClassFun_le_two (by decide) hcard hγ_mem hγ_ne hn hc₂_not_fq2⟩⟩

/-- Non-degenerate intended-domain non-vacuity witness for the odd-$n$ branch of Theorem 4.1 on
`GaloisField 2 12` with $t = 2$ ($q = 4$), $n = 3$ (odd), $i = 1$
($\gcd(i, t) = 1$), and $\gamma \in \mathbb{F}_{16} \setminus \mathbb{F}_4$ satisfying
$T_1 = \mathrm{Tr}_{16/4}(\gamma^{-2^2}) \notin \{0, 1\}$ and
$T_1^{(4-1)/\gcd(2^2-1, 2^2-1)} \ne 1$. -/
theorem nonvacuous_thirdClassFun_odd_galoisField_two_twelve :
    ∃ γ ∈ frobeniusFixedSubfield (GaloisField 2 12) 2 (2 * 2),
      γ ∉ frobeniusFixedSubfield (GaloisField 2 12) 2 2 ∧
      γ ≠ 0 ∧
      traceSum (2 ^ 2) 2 (γ⁻¹ ^ 2 ^ (1 + 1)) ≠ 0 ∧
      (traceSum (2 ^ 2) 2 (γ⁻¹ ^ 2 ^ (1 + 1))) ^
        ((2 ^ 2 - 1) / Nat.gcd (2 ^ (1 + 1) - 1) (2 ^ 2 - 1)) ≠ 1 ∧
      (thirdClassPoly (2 ^ 2) 3 1 γ).IsPermutation ∧
      (∃ c ∈ frobeniusFixedSubfield (GaloisField 2 12) 2 (2 * 2),
        c ∉ frobeniusFixedSubfield (GaloisField 2 12) 2 1 ∧
        IsPerfectCNonlinear (GaloisField 2 12) (thirdClassFun (2 ^ 2) 3 1 γ) c) ∧
      (∃ c : GaloisField 2 12,
        c ∉ frobeniusFixedSubfield (GaloisField 2 12) 2 (2 * 2) ∧
        cDiffUniformity (GaloisField 2 12) (thirdClassFun (2 ^ 2) 3 1 γ) c ≤ 2) := by
  have hcard12 : Nat.card (GaloisField 2 12) = 2 ^ 12 := GaloisField.card 2 12 (by decide)
  have hcard : Nat.card (GaloisField 2 12) = (2 ^ 2) ^ (2 * 3) := by rw [hcard12]; decide
  obtain ⟨β, hβ_mem, hβ_ne, hβ4⟩ :=
    exists_mem_frobeniusFixedSubfield_four_pow_four_eq_add_one hcard12 (by decide : 4 ∣ 12)
  have h2 : (2 : GaloisField 2 12) = 0 := CharP.cast_eq_zero (GaloisField 2 12) 2
  set γ := (β ^ 3)⁻¹
  have hγ_mem : γ ∈ frobeniusFixedSubfield (GaloisField 2 12) 2 (2 * 2) :=
    (frobeniusFixedSubfield _ 2 4).inv_mem ((frobeniusFixedSubfield _ 2 4).pow_mem hβ_mem 3)
  have hγ_ne : γ ≠ 0 := inv_ne_zero (pow_ne_zero 3 hβ_ne)
  have hγ_inv : γ⁻¹ = β ^ 3 := inv_inv (β ^ 3)
  have htr_β3 : (β ^ 3) ^ 4 + β ^ 3 = β ^ 2 + β + 1 := by
    have hβ12 : (β ^ 3) ^ 4 = (β + 1) ^ 3 := by
      calc (β ^ 3) ^ 4 = (β ^ 4) ^ 3 := by ring
        _ = (β + 1) ^ 3 := by rw [hβ4]
    rw [hβ12]
    linear_combination (β ^ 3 + β ^ 2 + β) * h2
  have htr_γ_inv : traceSum (2 ^ 2) 2 γ⁻¹ = β ^ 2 + β + 1 := by
    rw [hγ_inv, traceSum_two, add_comm]
    exact htr_β3
  have hT₁_val : traceSum (2 ^ 2) 2 (γ⁻¹ ^ 2 ^ (1 + 1)) = β ^ 2 + β + 1 := by
    rw [traceSum_pow_two_pow, htr_γ_inv]
    change (β ^ 2 + β + 1) ^ 2 ^ 2 = β ^ 2 + β + 1
    rw [add_pow_expChar_pow (p := 2), add_pow_expChar_pow (p := 2)]
    have hrew : (β ^ 2) ^ 2 ^ 2 + β ^ 2 ^ 2 + 1 ^ 2 ^ 2 = (β ^ 4) ^ 2 + β ^ 4 + 1 := by ring
    rw [hrew, hβ4]
    have hsq : (β + 1) ^ 2 = β ^ 2 + 1 := by
      simpa using add_pow_expChar_pow (p := 2) β 1 1
    rw [hsq]
    linear_combination h2
  have hT₁_ne_one :
      (traceSum (2 ^ 2) 2 (γ⁻¹ ^ 2 ^ (1 + 1))) ^
        ((2 ^ 2 - 1) / Nat.gcd (2 ^ (1 + 1) - 1) (2 ^ 2 - 1)) ≠ 1 := by
    have hexp : (2 ^ 2 - 1) / Nat.gcd (2 ^ (1 + 1) - 1) (2 ^ 2 - 1) = 1 := by decide
    rw [hexp, pow_one, hT₁_val]
    intro h1
    have hβ2 : β ^ 2 = β := by linear_combination h1 - β * h2
    have hβ4_eq : β ^ 4 = β := by
      calc β ^ 4 = (β ^ 2) ^ 2 := by ring
        _ = β := by rw [hβ2, hβ2]
    exact one_ne_zero (by linear_combination -hβ4 + hβ4_eq)
  have hT₁_ne_zero : traceSum (2 ^ 2) 2 (γ⁻¹ ^ 2 ^ (1 + 1)) ≠ 0 := by
    rw [hT₁_val]
    intro h0
    have hβ2 : β ^ 2 = β + 1 := by linear_combination h0 - (β + 1) * h2
    have hsq : (β + 1) ^ 2 = β ^ 2 + 1 := by
      simpa using add_pow_expChar_pow (p := 2) β 1 1
    have hβ4_eq : β ^ 4 = β := by
      calc β ^ 4 = (β ^ 2) ^ 2 := by ring
        _ = (β + 1) ^ 2 := by rw [hβ2]
        _ = β ^ 2 + 1 := hsq
        _ = β := by rw [hβ2]; linear_combination h2
    exact one_ne_zero (by linear_combination -hβ4 + hβ4_eq)
  have hγ_not_f4 : γ ∉ frobeniusFixedSubfield (GaloisField 2 12) 2 2 := by
    intro hγ_f4
    have hβ3_f4 : γ⁻¹ ∈ frobeniusFixedSubfield (GaloisField 2 12) 2 2 :=
      (frobeniusFixedSubfield _ 2 2).inv_mem hγ_f4
    rw [mem_frobeniusFixedSubfield, hγ_inv] at hβ3_f4
    have hsum0 : (β ^ 3) ^ 4 + β ^ 3 = 0 := by
      change (β ^ 3) ^ 2 ^ 2 + β ^ 3 = 0
      rw [hβ3_f4, CharTwo.add_self_eq_zero]
    rw [htr_β3, ← hT₁_val] at hsum0
    exact hT₁_ne_zero hsum0
  have hn : Even 3 ∨ (Odd 3 ∧ (traceSum (2 ^ 2) 2 (γ⁻¹ ^ 2 ^ (1 + 1))) ^
      ((2 ^ 2 - 1) / Nat.gcd (2 ^ (1 + 1) - 1) (2 ^ 2 - 1)) ≠ 1) :=
    Or.inr ⟨⟨1, rfl⟩, hT₁_ne_one⟩
  obtain ⟨c₁, hc₁_mem, hc₁_not_f2⟩ :=
    exists_mem_frobeniusFixedSubfield_notMem_of_lt hcard12 (by decide : 1 < 2 * 2)
      (by decide : 1 ∣ 12) (by decide : 2 * 2 ∣ 12)
  obtain ⟨c₂, -, hc₂_not_fq2⟩ :=
    exists_mem_frobeniusFixedSubfield_notMem_of_lt hcard12 (by decide : 2 * 2 < 12)
      (by decide : 2 * 2 ∣ 12) (dvd_refl 12)
  refine ⟨γ, hγ_mem, hγ_not_f4, hγ_ne, hT₁_ne_zero, hT₁_ne_one,
    isPermutation_thirdClassPoly hcard hγ_mem hγ_ne hn,
    ⟨c₁, hc₁_mem, hc₁_not_f2,
      isPerfectCNonlinear_thirdClassFun hcard hγ_mem hγ_ne hn hc₁_mem hc₁_not_f2⟩,
    ⟨c₂, hc₂_not_fq2,
      cDiffUniformity_thirdClassFun_le_two (by decide) hcard hγ_mem hγ_ne hn hc₂_not_fq2⟩⟩

end NonVacuity

end Papers.arxiv_2208_01004
