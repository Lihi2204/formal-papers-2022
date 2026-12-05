module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang-dong Hou, Vincenzo Pallozzi
   Lavorante, "A General Construction of Permutation Polynomials of $\Bbb F_{q^2}$",
   arXiv:2204.01545, https://arxiv.org/abs/2204.01545. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01545.Binomials
public import Papers.arxiv_2204_01545.Examples
public import Papers.arxiv_2204_01545.TrinomialClasses
public import Papers.arxiv_2204_01545.TrinomialExamples
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Compiled-Source Mathematical Errata Counterexamples

Formal counterexamples on canonical finite fields (`GaloisField 5 2`, `GaloisField 7 2`,
`GaloisField 11 2`, `GaloisField 29 2`, `GaloisField 2 10`) and universal refutations, verified
under standard Lean axioms, for the compiled-source mathematical discrepancies in Hou and Pallozzi
Lavorante, *A General Construction of Permutation Polynomials of $\mathbb{F}_{q^2}$*
(`arXiv:2204.01545v1`):

1. **Section 3, Case 2 (`erratum_binomial_case2_unexponentiated_counterexample`,
   `main.tex:583`)**: in the subcase $\tau_0 \in [(q + 1) / d - t_0, t_0]$ ($2 d \mid q + 1$), the
   compiled source omits the outer exponent $(q^2 - 1) / (2 d)$ on $1 + a X^{1 + 2 v}$ when
   characterizing when $X^r (1 + a X^{(1 + 2 v) (q^2 - 1) / (2 d)})$ permutes $\mathbb{F}_{q^2}$.
   Over $\mathbb{F}_{5^2}$ ($q = 5, d = 1, r = 1, v = 0, a = 2$), all standing hypotheses
   (including $\gcd(1, 5 - 1) = 1$ and $1 + 2 X^3 \in \mathcal{L}_0(3, 3; 1)$) hold, and
   $X (1 + 2 X^{12})$ permutes $\mathbb{F}_{5^2}$, whereas $x \mapsto x (1 + 2 x)$ fails to map
   $\mu_2(\mathbb{F}_{5^2})$ into itself.
2. **Section 4.1 Lemma 4.3(ii) and Section 4.2 Class 3
   (`erratum_lemma4_3_ii_and_class3_two_branch_counterexample`, `main.tex:873, 1631`)**: both
   statements merge $k \equiv 1$ and $k \equiv 2 \pmod 3$ into a single $k \not\equiv 0 \pmod 3$
   branch for $\pi(k)$. Over $\mathbb{F}_{2^{10}}$ ($q = 32, d = 3, i_2 = 1, j_1 = 1, j_2 = 0,
   r = 3, b = 1 - \varepsilon$), the 2-branch Class 3 map permutes $\mathbb{Z}/3\mathbb{Z}$, yet
   $\pi(2) = 0 \neq 1$ and the trinomial fails to permute $\mathbb{F}_{32^2}$.
3. **Section 4.3, Example 3 (`erratum_class3_example_missing_mod3_counterexample`,
   `main.tex:1767–1788`)**: Example (Class 3) omits $n \equiv 1 \pmod 3$ ($9 \mid q + 1$); at
   $n = 2$ ($q = 32, i_2 = 1, r = 3, b = 1 - \varepsilon$) over $\mathbb{F}_{2^{10}}$, all printed
   hypotheses hold yet $X^3(1 - X^{341} + b X^{31})$ fails to permute $\mathbb{F}_{32^2}$.
4. **Section 4.1, Lemma 4.5 & Figure 4 (`erratum_lemma4_5_i_counterexample`,
   `erratum_lemma4_5_ii_counterexample`, `main.tex:1029–1051, 1092–1125`)**: assuming gapless
   $P, Q$ falsely restricts $(i_1, i_2)$ to $(\frac{m - 1}{2}, \frac{m + 1}{2})$ in (i) and
   $(1, \frac{m + 1}{2})$ in (ii) with $e_k = r - 1$. Counterexamples $1 + 3 X^2 + 3 X^4$ over
   $\mathbb{F}_{5^2}$ and $1 + X^2 + X^5$ over $\mathbb{F}_{7^2}$ both yield genuine Case 3 PPs.
5. **Section 4.1, Lemma 4.6 & mixed-$\tau$ (`erratum_lemma4_6_and_mixed_tau_counterexample`,
   `main.tex:1206–1208, 1230`)**: $(q + 1) / d \neq 3$ does not force uniformity when
   $3 \mid (q + 1) / d > 3$, and $K_0, K_1 \neq \emptyset$ does not force $(q + 1) / d = 3$. Over
   $\mathbb{F}_{11^2}$ ($q = 11, d = 2, (q + 1)/d = 6, i_1 = 2, i_2 = 4, j_1 = 0, j_2 = 1, r = 3$),
   $X^3 (1 + a X^{20} + a^2 X^{100})$ ($a \in \mu_6 \setminus \mu_3$) permutes $\mathbb{F}_{11^2}$
   with $K_0 = \{0\}$ and $K_1 = \{1\}$.
6. **Section 4.2, Class 4 Table 1 (`erratum_class4_table1_missing_coprime_counterexample`,
   `main.tex:1680–1702`)**: Table 1 (`\label{Tb-cls7}`) omits $\gcd(r, (q + 1) / 3) = 1$, refuted
   at $q = 29, r = 15$ over $\mathbb{F}_{29^2}$.
7. **Section 4.2, Table 1 Row 6 (`erratum_table1_row6_exponent_not_dvd`, `main.tex:1698`)**:
   prints $(5 q + 1) / 6$ instead of $5 (q + 1) / 6$; $6 \nmid 5 q + 1$ for $q \equiv 11 \pmod{18}$.
8. **Section 4.3, Example 1 (`erratum_class1_example_plus_sign_not_perm`,
   `erratum_class1_example_plus_sign_counterexample_gf25`, `main.tex:1739`)**: misprints
   $+ (1 - a) X^{q - 1}$ for $- (1 - a) X^{q - 1}$.
9. **Section 5, Lemma 5.3 (`erratum_lemma5_3_mod_four_eq_one_counterexample`,
   `main.tex:1806, 1838–1874`)**: $|\mathcal{A}| = (q^2 - 9) / 4$ when $q \equiv 1 \pmod 4$,
   refuted at $q = 5$ over $\mathbb{F}_{5^2}$.
10. **Section 5, Example 5.2 (`erratum_example5_2_explicit_exponent_counterexample`,
    `main.tex:1834`)**: prints $a X^{(q + 5)(q - 1)}$ missing $/ 2$, refuted at
    $q = 5, r = 3, a = 2$ over $\mathbb{F}_{5^2}$.
-/

@[expose] public section

namespace Papers.arxiv_2204_01545

open Finset Polynomial FiniteField

local instance instFactPrime2Err : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance instFactPrime5Err : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instFactPrime7Err : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance instFactPrime11Err : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance instFactPrime29 : Fact (Nat.Prime 29) := ⟨by decide⟩

/-! ### 1. Section 3, Case 2: Omitted Outer Exponent `(q² - 1) / (2 d)` -/

section Section3Case2Erratum

private lemma mem_sq_eq_one_iff_eq_one_or_neg_one {E : Type*} [Field E] {x : E} :
    x ^ (2 * 1) = 1 ↔ x = 1 ∨ x = -1 := by
  rw [mul_one, sq_eq_one_iff]

/-- **Erratum 1 Counterexample (Section 3, Case 2, $\tau_0 \in [(q+1)/d - t_0, t_0]$)**:
over $E = \mathbb{F}_{5^2}$ (`GaloisField 5 2`) with $q = 5$, $d = 1$, $r = 1$, $v = 0$, and
$a = 2 \in E^\times$, all standing hypotheses hold (including $\gcd(1, 5 - 1) = 1$ and
$1 + 2 X^3 \in \mathcal{L}_0(3, 3; 1)$), and $X (1 + 2 X^{12})$ permutes $E$, while the
un-exponentiated map $x \mapsto x (1 + 2 x)$ fails to map $\mu_2(E) = \{x \in E : x^2 = 1\}$
into itself (sending $1 \mapsto 3$ with $3^2 = 4 \neq 1$). -/
theorem erratum_binomial_case2_unexponentiated_counterexample :
    let a : GaloisField 5 2 := 2
    a ≠ 0 ∧
    Nat.card (GaloisField 5 2) = 5 ^ 2 ∧
    1 ∣ 5 + 1 ∧
    2 * 1 ∣ 5 + 1 ∧
    0 < 1 ∧
    Nat.Coprime 1 (5 - 1) ∧
    (1 + C a * X ^ ((5 + 1) / (2 * 1)) : (GaloisField 5 2)[X]) ∈
      cosetPolyClass 5 1 1 (frobenius (GaloisField 5 2) 5) 0 ((5 + 1) / (2 * 1))
        ((5 + 1) / (2 * 1)) 1 ∧
    Nat.Coprime 1 ((5 ^ 2 - 1) / (2 * 1)) ∧
    (X ^ 1 * (1 + C a * X ^ ((1 + 2 * 0) * ((5 ^ 2 - 1) / (2 * 1))))).IsPermutation ∧
    ¬ Set.BijOn (fun x : GaloisField 5 2 ↦ x ^ 1 * (1 + a * x ^ (1 + 2 * 0)))
        {x : GaloisField 5 2 | x ^ (2 * 1) = 1}
        {x : GaloisField 5 2 | x ^ (2 * 1) = 1} := by
  let E := GaloisField 5 2
  have hq : Nat.card E = 5 ^ 2 := GaloisField.card 5 2 (by decide)
  have hchar5 : (5 : E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 5
  have ha0 : (2 : E) ≠ 0 :=
    fun h0 ↦ one_ne_zero (by linear_combination 3 * h0 - hchar5 : (1 : E) = 0)
  have h1ne_neg1 : (1 : E) ≠ -1 := fun h1 ↦
    one_ne_zero (by linear_combination -2 * h1 + hchar5 : (1 : E) = 0)
  have h2pow5 : (2 : E) ^ 5 = 2 := by linear_combination 6 * hchar5
  have hL0 : (1 + C (2 : E) * X ^ ((5 + 1) / (2 * 1)) : E[X]) ∈
      cosetPolyClass 5 1 1 (frobenius E 5) 0 ((5 + 1) / (2 * 1)) ((5 + 1) / (2 * 1)) 1 := by
    refine ⟨by decide, Or.inr ⟨by decide, by decide⟩, ?_⟩
    rw [ite_eq_right (by decide : (5 + 1) / (2 * 1) ≠ 0)]
    refine ⟨?_, 1, C (2 : E), one_ne_zero, C_ne_zero.mpr ha0, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show ((5 + 1) / 1 : ℕ) = 5 + 1 by decide, show (1 : E) ^ (0 : ZMod 1).val = 1 by simp,
        map_one, isCoprime_X_pow_sub_one_iff (add_one_dvd_natCard_sub_one_of_natCard_eq_sq hq)]
      intro x hx6 hev
      rw [show (5 + 1) / (2 * 1) = 3 by decide] at hev
      simp only [eval_add, eval_one, eval_mul, eval_C, eval_pow, eval_X] at hev
      have hsq : (2 * x ^ 3) ^ 2 = (-1 : E) ^ 2 :=
        congrArg (· ^ 2) (eq_neg_of_add_eq_zero_right hev)
      have h3 : (3 : E) = 0 := by linear_combination hsq - 4 * hx6
      exact one_ne_zero (by linear_combination 2 * h3 - hchar5 : (1 : E) = 0)
    · rw [show (5 + 1) / (2 * 1) = 3 by decide, show (5 + 1) / 1 - 3 = 3 by decide]; ring
    · simp
    · rw [← C_1, mapReverse_C, map_one, C_1, one_mul]
    · simp
    · simp only [mapReverse_C, frobenius_def, h2pow5, ZMod.val_zero, pow_zero, mul_one, map_one,
        one_mul]
  have h3_sq : (3 : E) ^ 2 = -1 := by linear_combination 2 * hchar5
  have h3_pow12 : (3 : E) ^ ((5 ^ 2 - 1) / (2 * 1)) = 1 := by
    rw [show (5 ^ 2 - 1) / (2 * 1) = 2 * 6 by decide, pow_mul, h3_sq]; norm_num
  have hneg1_pow12 : (-1 : E) ^ ((5 ^ 2 - 1) / (2 * 1)) = 1 := by
    rw [show (5 ^ 2 - 1) / (2 * 1) = 12 by decide]; norm_num
  let f : E → E := fun x ↦ x ^ 1 * (1 + (2 : E) * x ^ (1 + 2 * 0)) ^ ((5 ^ 2 - 1) / (2 * 1))
  have hf_one : f 1 = 1 := by
    dsimp only [f]; simp only [mul_zero, add_zero, pow_one, one_mul, mul_one]
    rw [show (1 + 2 : E) = 3 by norm_num, h3_pow12]
  have hf_neg1 : f (-1) = -1 := by
    dsimp only [f]; simp only [mul_zero, add_zero, pow_one, mul_neg_one]
    rw [show (1 + -2 : E) = -1 by norm_num, hneg1_pow12, mul_one]
  have hbij_true : Set.BijOn f {x : E | x ^ (2 * 1) = 1} {x : E | x ^ (2 * 1) = 1} := by
    refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_, fun y hy ↦ ?_⟩
    · rw [Set.mem_ofPred_eq, mem_sq_eq_one_iff_eq_one_or_neg_one] at hx ⊢
      rcases hx with rfl | rfl <;> [exact Or.inl hf_one; exact Or.inr hf_neg1]
    · rw [Set.mem_ofPred_eq, mem_sq_eq_one_iff_eq_one_or_neg_one] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rfl
      · exact False.elim (h1ne_neg1 (by rwa [hf_one, hf_neg1] at hxy))
      · exact False.elim (h1ne_neg1.symm (by rwa [hf_neg1, hf_one] at hxy))
      · rfl
    · rw [Set.mem_ofPred_eq, mem_sq_eq_one_iff_eq_one_or_neg_one] at hy
      rcases hy with rfl | rfl
      · exact ⟨1, by simp, hf_one⟩
      · exact ⟨-1, by simp, hf_neg1⟩
  have hperm_true :
      (X ^ 1 * (1 + C (2 : E) * X ^ ((1 + 2 * 0) * ((5 ^ 2 - 1) / (2 * 1))))).IsPermutation :=
    (isPermutation_binomial_case2_tau_pos_iff hq (by decide : 2 * 1 ∣ 5 + 1)
      (by decide : 0 < 1) ⟨0, by decide⟩ 2).mpr ⟨by decide, hbij_true⟩
  have hnot_bij_unexp :
      ¬ Set.BijOn (fun x : E ↦ x ^ 1 * (1 + (2 : E) * x ^ (1 + 2 * 0)))
          {x : E | x ^ (2 * 1) = 1} {x : E | x ^ (2 * 1) = 1} := by
    intro hbij
    have hmap1 := hbij.mapsTo (by simp : (1 : E) ∈ {x : E | x ^ (2 * 1) = 1})
    rw [Set.mem_ofPred_eq] at hmap1
    simp only [mul_zero, add_zero, pow_one, one_mul, mul_one] at hmap1
    have h9 : ((1 + 2 : E) ^ 2 - 1) = 8 := by ring
    have h8 : (8 : E) = 0 := by linear_combination -h9 + hmap1
    exact one_ne_zero (by linear_combination -3 * h8 + 5 * hchar5 : (1 : E) = 0)
  exact ⟨ha0, hq, by decide, by decide, by decide, by decide, hL0, by decide,
    hperm_true, hnot_bij_unexp⟩

end Section3Case2Erratum

private lemma exists_primRoot_of_dvd_card_sub_one_err {E : Type*} [Field E] [Finite E] {m : ℕ}
    (hm0 : m ≠ 0) (hm : m ∣ Nat.card E - 1) : ∃ ζ : E, IsPrimitiveRoot ζ m := by
  let _ : Fintype E := Fintype.ofFinite E
  have hcard_pos : 1 < Nat.card E := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hord : orderOf (g : E) = Nat.card E - 1 := by
    rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units]
  have hk_dvd : (Nat.card E - 1) / m ∣ Nat.card E - 1 := Nat.div_dvd_of_dvd hm
  have hk_div : (Nat.card E - 1) / ((Nat.card E - 1) / m) = m := Nat.div_div_self hm (by omega)
  have hk0 : (Nat.card E - 1) / m ≠ 0 := fun h0 ↦ by rw [h0] at hk_div; omega
  refine ⟨(g : E) ^ ((Nat.card E - 1) / m), ?_⟩
  have hpr := (IsPrimitiveRoot.iff_orderOf.mpr hord).pow_of_dvd hk0 hk_dvd
  rwa [hk_div] at hpr

/-! ### 2. Section 4.1–4.3 Trinomial Errata (Lemmas 4.3(ii), 4.5, 4.6, Class 3, Example 3) -/

section Section41And43TrinomialErrata

private lemma mapReverse_quadratic {E : Type*} [Field E] {σ : E →+* E} {c₀ c₁ c₂ : E}
    (hc₂ : c₂ ≠ 0) :
    (C c₀ + C c₁ * X ^ 1 + C c₂ * X ^ 2 : E[X]).mapReverse σ =
      C (σ c₂) + C (σ c₁) * X ^ 1 + C (σ c₀) * X ^ 2 := by
  have hdeg : (C c₀ + C c₁ * X ^ 1 + C c₂ * X ^ 2 : E[X]).natDegree = 2 := by compute_degree!
  ext n; rw [coeff_mapReverse, hdeg]
  rcases lt_or_ge 2 n with hn | hn
  · rw [ite_eq_right (by omega), coeff_add, coeff_add, coeff_C, coeff_C_mul_X_pow,
      coeff_C_mul_X_pow, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]; simp
  · rw [ite_eq_left hn]; interval_cases n <;> simp

private lemma gf2_10_setup :
    Nat.card (GaloisField 2 10) = (2 ^ (2 * 2 + 1)) ^ 2 ∧
    (2 : GaloisField 2 10) = 0 ∧
    ∃ ε : GaloisField 2 10, IsPrimitiveRoot ε 3 ∧
      ε ≠ 0 ∧ ε ≠ 1 ∧ ε ^ 3 = 1 ∧ ε ^ 2 + ε + 1 = 0 ∧
      1 - ε ≠ 0 ∧
      (let b := 1 - ε
       let P : (GaloisField 2 10)[X] :=
         1 - X ^ (1 * ((32 + 1) / 3)) + C b * X ^ (1 + 0 * ((32 + 1) / 3))
       IsCoprime P (X ^ (32 + 1) - 1) ∧
       ((1 - ε ^ 1) / b) ^ ((32 + 1) / 3) = ε ^ (0 : ZMod 3).val ∧
       ¬ (X ^ 3 * (1 - X ^ (1 * ((32 ^ 2 - 1) / 3)) +
           C b * X ^ ((32 - 1) * (1 + 0 * ((32 + 1) / 3))))).IsPermutation) := by
  let E := GaloisField 2 10
  have hq210 : Nat.card E = 2 ^ 10 := GaloisField.card 2 10 (by decide)
  have hq : Nat.card E = (2 ^ (2 * 2 + 1)) ^ 2 := by rw [hq210]; decide
  have hq32 : Nat.card E = 32 ^ 2 := by rw [hq210]; decide
  have h2 : (2 : E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 2
  have hneg (x : E) : -x = x := by linear_combination -x * h2
  obtain ⟨ε, hε⟩ := exists_primRoot_of_dvd_card_sub_one_err (E := E) (by decide : 3 ≠ 0)
    (by rw [hq210]; decide)
  have hε_ne : ε ≠ 0 := hε.ne_zero (by decide)
  have hε_ne1 : ε ≠ 1 := hε.ne_one (by decide)
  have hε3 : ε ^ 3 = 1 := hε.pow_eq_one
  have hε_quad : ε ^ 2 + ε + 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination hε3 : (ε - 1) * (ε ^ 2 + ε + 1) = 0)).resolve_left
      (sub_ne_zero.mpr hε_ne1)
  have hb : 1 - ε ≠ 0 := sub_ne_zero.mpr hε_ne1.symm
  let b := 1 - ε
  have hb_eq : b = 1 + ε := by dsimp only [b]; rw [sub_eq_add_neg, hneg]
  have hcop : IsCoprime
      (1 - X ^ (1 * ((32 + 1) / 3)) + C b * X ^ (1 + 0 * ((32 + 1) / 3)) : E[X])
      (X ^ (32 + 1) - 1) := by
    rw [isCoprime_X_pow_sub_one_iff (add_one_dvd_natCard_sub_one_of_natCard_eq_sq hq32)]
    intro x hx33
    have hx_ne : x ≠ 0 := fun h0 ↦ zero_ne_one (by rw [← hx33, h0, zero_pow (by decide)])
    have hx11_3 : (x ^ 11) ^ 3 = 1 := by rw [← pow_mul]; exact hx33
    obtain ⟨m, hm⟩ := exists_eps_pow_of_pow_eq_one (by decide : 0 < 3) hε hx11_3
    rw [show 1 * ((32 + 1) / 3) = 11 by decide, show 1 + 0 * ((32 + 1) / 3) = 1 by decide]
    simp only [eval_add, eval_sub, eval_one, eval_pow, eval_X, eval_mul, eval_C]
    have hmlt : m.val < 3 := m.2
    interval_cases hmv : m.val
    · rw [pow_zero] at hm; rw [hm, sub_self, zero_add]; exact mul_ne_zero hb (pow_ne_zero 1 hx_ne)
    · rw [pow_one] at hm; intro h0
      have h' : (1 - ε) * (1 + x) = 0 := by
        rw [hm, pow_one] at h0; dsimp only [b] at h0; linear_combination h0
      have hx_neg1 : x = -1 := eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp h').resolve_left hb)
      have hx1 : x = 1 := hx_neg1.trans (hneg 1)
      rw [hx1, one_pow] at hm; exact hε_ne1 hm.symm
    · rw [show ε ^ 2 = ε + 1 by linear_combination hε_quad - (ε + 1) * h2] at hm
      intro h0
      have hx_eq : x = ε ^ 2 := mul_left_cancel₀ hb (by
        have h1 : b * x = ε := by rw [hm, pow_one] at h0; linear_combination h0
        have h2' : b * ε ^ 2 = ε := by
          dsimp only [b]; linear_combination hε_quad - hε3 - (ε + 1) * h2
        exact h1.trans h2'.symm)
      have hx11 : x ^ 11 = ε := by
        rw [hx_eq, ← pow_mul, show 2 * 11 = 3 * 7 + 1 by decide, pow_add, pow_mul, hε3, one_pow,
          one_mul, pow_one]
      rw [hm] at hx11; exact one_ne_zero (by linear_combination hx11)
  have hη : ((1 - ε ^ 1) / b) ^ ((32 + 1) / 3) = ε ^ (0 : ZMod 3).val := by
    rw [pow_one, div_self hb, one_pow, ZMod.val_zero, pow_zero]
  have hnot_perm : ¬ (X ^ 3 * (1 - X ^ (1 * ((32 ^ 2 - 1) / 3)) +
      C b * X ^ ((32 - 1) * (1 + 0 * ((32 + 1) / 3))))).IsPermutation := by
    intro hperm
    let P : E[X] := X ^ 3 * (1 - X ^ (1 * ((32 ^ 2 - 1) / 3)) +
      C b * X ^ ((32 - 1) * (1 + 0 * ((32 + 1) / 3))))
    have hev1 : P.eval 1 = b := by
      dsimp only [P]; simp only [eval_mul, eval_pow, eval_X, eval_add, eval_sub, eval_one, eval_C,
        one_pow, mul_one, one_mul, sub_self, zero_add]
    have hevε : P.eval ε = b := by
      dsimp only [P]; simp only [eval_mul, eval_pow, eval_X, eval_add, eval_sub, eval_one, eval_C]
      rw [show 1 * ((32 ^ 2 - 1) / 3) = 3 * 113 + 2 by decide,
        show (32 - 1) * (1 + 0 * ((32 + 1) / 3)) = 3 * 10 + 1 by decide,
        pow_add, pow_mul, pow_add, pow_mul, hε3, one_pow, one_mul, one_mul, pow_one, hb_eq]
      ring
    exact hε_ne1 (hperm.injective (hev1.trans hevε.symm)).symm
  exact ⟨hq, h2, ε, hε, hε_ne, hε_ne1, hε3, hε_quad, hb, hcop, hη, hnot_perm⟩

/-- **Erratum Counterexample (Lemma 4.3(ii) and Class 3 two-branch $\pi(k)$, `main.tex:873,
1631`)**: over `GaloisField 2 10` ($q = 32, d = 3, i_2 = 1, j_1 = 1, j_2 = 0, r = 3, \eta = 0$,
$b = 1 - \varepsilon$), all hypotheses of Lemma 4.3(ii) and Class 3 hold and the printed 2-branch
Class 3 map (`k % 3 = 0` vs `k % 3 ≠ 0`) permutes `ZMod 3`, yet the true $\pi(2) = 0$ disagrees
with the printed `k ≠ 0` formula (`π(2) = 1`), and $X^3 (1 - X^{341} + b X^{31})$ fails to permute
$\mathbb{F}_{32^2}$. -/
theorem erratum_lemma4_3_ii_and_class3_two_branch_counterexample :
    let E := GaloisField 2 10
    ∃ ε : E,
      Nat.card E = 32 ^ 2 ∧ 3 ∣ 32 + 1 ∧ IsPrimitiveRoot ε 3 ∧ orderOf (ε ^ 1) = 3 ∧
      0 < 1 ∧ 1 < (32 + 1) / 3 ∧ 1 - ε ≠ 0 ∧
      ((1 - ε ^ 1) / (1 - ε)) ^ ((32 + 1) / 3) = ε ^ (0 : ZMod 3).val ∧
      IsCoprime (1 - X ^ (1 * ((32 + 1) / 3)) + C (1 - ε) * X ^ (1 + 0 * ((32 + 1) / 3)) : E[X])
        (X ^ (32 + 1) - 1) ∧
      Nat.Coprime 3 (32 - 1) ∧
      Int.gcd ((3 : ℤ) - 1) ((32 + 1) / 3) = 1 ∧
      Int.gcd ((3 : ℤ) - 2 * 1) ((32 + 1) / 3) = 1 ∧
      Function.Bijective (fun k : ZMod 3 ↦
        if k.val % 3 = 0 then
          (-2 * (0 : ZMod 3) * (((32 + 1) / 3 : ℕ) : ZMod 3) + (3 - 2 * 1)) * k -
            1 * (((32 + 1) / 3 : ℕ) : ZMod 3) + (((32 + 1) / Nat.gcd 2 3 : ℕ) : ZMod 3) + 2 * 0
        else
          (-(0 * (((32 + 1) / 3 : ℕ) : ZMod 3)) + (3 - 1)) * k -
            1 * (((32 + 1) / 3 : ℕ) : ZMod 3) + (((32 + 1) / Nat.gcd 2 3 : ℕ) : ZMod 3) + 0) ∧
      (let k : ZMod 3 := 2
       (1 : E) ∈ cosetOfUnity (32 + 1) 3 ε (0 : ZMod 3) ∧
       (1 - ε ^ (1 * k.val)) ^ 32 = 1 * ((1 - ε) * ε ^ (0 * k.val)) ∧
       (0 : ZMod 3) ≠ -((0 : ZMod 3) * k + 1) * (((32 + 1) / 3 : ℕ) : ZMod 3) + 0 +
         (((32 + 1) / Nat.gcd 2 3 : ℕ) : ZMod 3)) ∧
      ¬ (X ^ 3 * (1 - X ^ (1 * ((32 ^ 2 - 1) / 3)) +
          C (1 - ε) * X ^ ((32 - 1) * (1 + 0 * ((32 + 1) / 3))))).IsPermutation := by
  obtain ⟨hq, h2, ε, hε, _, hε_ne1, hε3, hε_quad, hb, hcop, hη, hnot_perm⟩ := gf2_10_setup
  have hq32 : Nat.card (GaloisField 2 10) = 32 ^ 2 := by rw [hq]; norm_num
  refine ⟨ε, hq32, by decide, hε, by rw [pow_one]; exact hε.eq_orderOf ▸ rfl, by decide,
    by decide, hb, hη, hcop, by decide, by decide, by decide, ?_, ?_, hnot_perm⟩
  · have hfn : (fun k : ZMod 3 ↦
        if k.val % 3 = 0 then
          (-2 * (0 : ZMod 3) * (((32 + 1) / 3 : ℕ) : ZMod 3) + (3 - 2 * 1)) * k -
            1 * (((32 + 1) / 3 : ℕ) : ZMod 3) + (((32 + 1) / Nat.gcd 2 3 : ℕ) : ZMod 3) + 2 * 0
        else
          (-(0 * (((32 + 1) / 3 : ℕ) : ZMod 3)) + (3 - 1)) * k -
            1 * (((32 + 1) / 3 : ℕ) : ZMod 3) + (((32 + 1) / Nat.gcd 2 3 : ℕ) : ZMod 3) + 0) =
        fun k : ZMod 3 ↦ if k = 0 then 1 else if k = 1 then 0 else 2 := by
      funext k; fin_cases k <;> decide
    rw [hfn]
    refine ⟨fun a b hab ↦ (by decide : ∀ x y : ZMod 3,
        (if x = 0 then (1 : ZMod 3) else if x = 1 then 0 else 2) =
          (if y = 0 then (1 : ZMod 3) else if y = 1 then 0 else 2) → x = y) a b hab,
      fun y ↦ ?_⟩
    fin_cases y
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  · refine ⟨⟨one_pow _, by rw [ZMod.val_zero, pow_zero, one_pow]⟩, ?_, by decide⟩
    rw [show (2 : ZMod 3).val = 2 by decide]
    simp only [mul_one, zero_mul, pow_zero, one_mul]
    have hfrob : ∀ x : GaloisField 2 10, (1 - x) ^ 2 = 1 - x ^ 2 := fun x ↦ by
      calc (1 - x) ^ 2 = 1 - 2 * x + x ^ 2 := by ring
        _ = 1 - 0 * x + x ^ 2 := by rw [h2]
        _ = 1 + x ^ 2 := by ring
        _ = 1 - x ^ 2 := by
          rw [sub_eq_add_neg, show -(x ^ 2) = x ^ 2 by linear_combination -x ^ 2 * h2]
    have hsq : ∀ k : ℕ, (1 - ε ^ 2) ^ (2 ^ k) = 1 - (ε ^ 2) ^ (2 ^ k) := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [pow_succ 2 k, pow_mul, ih, hfrob, ← pow_mul (ε ^ 2) (2 ^ k) 2,
        ← pow_succ 2 k]
    rw [show (32 : ℕ) = 2 ^ 5 by decide, hsq 5, ← pow_mul,
      show 2 * 2 ^ 5 = 3 * 21 + 1 by decide, pow_add, pow_mul, hε3, one_pow, one_mul, pow_one]

/-- **Erratum Counterexample (Section 4.3, Example 3 without $n \equiv 1 \pmod 3$,
`main.tex:1767–1788`)**: at $n = 2$ ($q = 2^{2 \cdot 2 + 1} = 32$) over `GaloisField 2 10`,
with $i_2 = 1$, $r = 3$, and $b = 1 - \varepsilon$, all printed hypotheses of Example 3 hold, yet
$X^3 (1 - X^{(32^2 - 1) / 3} + b X^{32 - 1})$ fails to permute $\mathbb{F}_{32^2}$. -/
theorem erratum_class3_example_missing_mod3_counterexample :
    let q := 2 ^ (2 * 2 + 1)
    ∃ (ε b : GaloisField 2 10),
      Nat.card (GaloisField 2 10) = q ^ 2 ∧
      IsPrimitiveRoot ε 3 ∧
      0 < 1 ∧ 1 < (q + 1) / 3 ∧ 0 < 3 ∧
      1 % 3 ≠ 0 ∧ 1 % 3 ≠ 3 % 3 ∧ 1 % 3 ≠ ((q + 1) / 3) % 3 ∧
      b ≠ 0 ∧ ((1 - ε) / b) ^ ((q + 1) / 3) = 1 ∧
      Nat.Coprime 3 (q - 1) ∧
      Int.gcd ((3 : ℤ) - 1) ((q + 1) / 3) = 1 ∧
      Int.gcd ((3 : ℤ) - 2 * 1) ((q + 1) / 3) = 1 ∧
      ¬ (X ^ 3 * (1 - X ^ ((q ^ 2 - 1) / 3) + C b * X ^ (1 * (q - 1)))).IsPermutation := by
  obtain ⟨hq, _, ε, hε, _, _, _, _, hb, _, hη, hnot_perm⟩ := gf2_10_setup
  refine ⟨ε, 1 - ε, hq, hε, by decide, by decide, by decide, by decide, by decide, by decide,
    hb, ?_, by decide, by decide, by decide, ?_⟩
  · simpa only [show 2 ^ (2 * 2 + 1) = 32 by decide, pow_one, ZMod.val_zero, pow_zero] using hη
  · simpa only [show 2 ^ (2 * 2 + 1) = 32 by decide, one_mul, zero_mul, add_zero] using hnot_perm

/-- **Erratum Counterexample (Lemma 4.5(i) & Fig. 4, `main.tex:1029–1051, 1092–1125`)**:
over `GaloisField 5 2` ($q = 5, d = 1$), $h(X) = 1 + 3 X^2 + 3 X^4 \in \mathcal{L}_0(4, 4; 1)$
satisfies all Case 3 and Lemma 4.5 hypotheses with $\tau_0 = 4 > 0$, yet $X h(X^4)$ is a PP of
$\mathbb{F}_{5^2}$ while Lemma 4.5's $(i_1, i_2) = (\frac{m - 1}{2}, \frac{m + 1}{2})$ and
$i_1 = 1$ fail (indeed $(q + 1)/d + 1 = 7$ is odd). -/
theorem erratum_lemma4_5_i_counterexample :
    let E := GaloisField 5 2
    let h : E[X] := 1 + C (3 : E) * X ^ 2 + C (3 : E) * X ^ 4
    Nat.card E = 5 ^ 2 ∧ 1 ∣ 5 + 1 ∧ 0 < 2 ∧ 2 < 4 ∧ 4 < (5 + 1) / 1 ∧
      (3 : E) ≠ 0 ∧ 0 < 4 ∧ (1 : E) ∈ cosetOfUnity (5 + 1) 1 1 (0 : ZMod 1) ∧
      h ∈ cosetPolyClass 5 1 1 (frobenius E 5) 0 4 4 1 ∧
      (X ^ 1 * h.comp (X ^ (5 - 1))).IsPermutation ∧
      (2 * 2 + 1 ≠ (5 + 1) / 1 ∧ 2 * 4 ≠ (5 + 1) / 1 + 1 ∧ (2 : ℕ) ≠ 1) := by
  let E := GaloisField 5 2
  have hq : Nat.card E = 5 ^ 2 := GaloisField.card 5 2 (by decide)
  have hchar5 : (5 : E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 5
  have h2_ne : (2 : E) ≠ 0 :=
    fun h0 ↦ one_ne_zero (by linear_combination 3 * h0 - hchar5 : (1 : E) = 0)
  have h3_ne : (3 : E) ≠ 0 :=
    fun h0 ↦ one_ne_zero (by linear_combination 2 * h0 - hchar5 : (1 : E) = 0)
  have h3_pow5 : (3 : E) ^ 5 = 3 := by
    have h3sq : (3 : E) ^ 2 = -1 := by linear_combination 2 * hchar5
    calc (3 : E) ^ 5 = ((3 : E) ^ 2) ^ 2 * 3 := by ring
      _ = (-1) ^ 2 * 3 := by rw [h3sq]
      _ = 3 := by ring
  let h : E[X] := 1 + C (3 : E) * X ^ 2 + C (3 : E) * X ^ 4
  have hcop : IsCoprime h (X ^ ((5 + 1) / 1) - C ((1 : E) ^ (0 : ZMod 1).val)) := by
    rw [show ((5 + 1) / 1 : ℕ) = 5 + 1 by decide, ZMod.val_zero, pow_zero, map_one,
      isCoprime_X_pow_sub_one_iff (add_one_dvd_natCard_sub_one_of_natCard_eq_sq hq)]
    intro x hx6 hev
    simp only [h, eval_add, eval_one, eval_mul, eval_C, eval_pow, eval_X] at hev
    have hy : (x ^ 2) ^ 3 = 1 := by rw [← pow_mul]; exact hx6
    rcases mul_eq_zero.mp (by linear_combination hy : (x ^ 2 - 1) * ((x ^ 2) ^ 2 + x ^ 2 + 1) = 0)
      with hy1 | hy2
    · exact h2_ne (by linear_combination hev - 3 * (x ^ 2 + 2) * hy1 - hchar5 : (2 : E) = 0)
    · exact h2_ne (by linear_combination -hev + 3 * hy2 : (2 : E) = 0)
  have hL0 : h ∈ cosetPolyClass 5 1 1 (frobenius E 5) 0 4 4 1 := by
    refine ⟨by decide, Or.inr ⟨by decide, by decide⟩, ?_⟩
    rw [ite_eq_right (by decide : 4 ≠ 0)]
    refine ⟨hcop, 1, C (3 : E) + C (3 : E) * X ^ 2, one_ne_zero, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h0; have hc := congrArg (fun p : E[X] ↦ p.coeff 0) h0
      simp only [coeff_add, coeff_C, coeff_C_mul_X_pow, coeff_zero] at hc
      norm_num at hc; exact h3_ne hc
    · dsimp only [h]; rw [show (5 + 1) / 1 - 4 = 2 by decide]; ring
    · simp
    · rw [← C_1, mapReverse_C, map_one, C_1]; simp
    · rw [show 4 + 4 - (5 + 1) / 1 = 2 by decide]; compute_degree!
    · rw [show C (3 : E) + C (3 : E) * X ^ 2 = C (3 : E) + C (0 : E) * X ^ 1 + C (3 : E) * X ^ 2
        by simp, mapReverse_quadratic h3_ne, frobenius_def, frobenius_def, h3_pow5, map_zero,
        ZMod.val_zero, pow_zero, mul_one, map_one, one_mul]; simp
  have hperm : (X ^ 1 * h.comp (X ^ (5 - 1))).IsPermutation := by
    let A := trinomialCoeffMatrix 5 1 (3 : E) 3 ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩
      ⟨0, by decide⟩
    have hA_idx : cosetIndexPoly 5 1 A = h := by
      dsimp only [A]
      rw [cosetIndexPoly_trinomialCoeffMatrix (by decide) (by decide) (by decide) (3 : E) 3]
      simp [h, add_assoc]
    rw [← hA_idx]
    refine ((isPermutation_cosetIndexPoly_iff hq (by decide : 1 ∣ 5 + 1) IsPrimitiveRoot.one
      (fun x ↦ frobenius_def 5 x) (by decide : 0 < 1) A).mpr ⟨fun _ ↦ 0, fun _ ↦ 4, fun _ ↦ 4,
        fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ h, fun k ↦ ?_, by decide, fun k ↦ ?_, ?_⟩).1
    · refine ⟨(by decide : 0 + 4 < (5 + 1) / 1), ⟨one_pow _, by simp⟩,
        by simpa only [Subsingleton.elim k 0] using hL0, ?_⟩
      dsimp only [A]
      rw [cosetColPoly_trinomialCoeffMatrix_case3 1 (3 : E) 3 (by decide) (by decide)
        ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨k.val, val_lt_of_dvd_add_one (by decide : 1 ∣ 5 + 1) k⟩]
      simp [h, add_assoc]
    · exact (by decide : Int.gcd ((1 : ℤ) - 2 * 0 - 4 + 4) ((5 + 1) / 1) = 1)
    · exact Function.bijective_of_subsingleton _
  exact ⟨hq, by decide, by decide, by decide, by decide, h3_ne, by decide,
    ⟨one_pow _, by simp⟩, hL0, hperm, by decide, by decide, by decide⟩

/-- **Erratum Counterexample (Lemma 4.5(ii) & Fig. 4, `main.tex:1040–1051, 1092–1125`)**:
over `GaloisField 7 2` ($q = 7, d = 1$, $(q + 1) / d = 8$ even), $h(X) = 1 + X^2 + X^5 \in
\mathcal{L}_0(5, 3; 1)$ satisfies all Case 3 and Lemma 4.5 hypotheses with $\tau_0 = 3 > 0$, yet
$X h(X^6)$ is a PP of $\mathbb{F}_{7^2}$ while $i_1 = 2 \neq 1$, $2 i_2 = 10 \neq 9$, and
$e_0 = r - 2 = -1 \neq r - 1$. -/
theorem erratum_lemma4_5_ii_counterexample :
    let E := GaloisField 7 2
    let h : E[X] := 1 + C (1 : E) * X ^ 2 + C (1 : E) * X ^ 5
    Nat.card E = 7 ^ 2 ∧ 1 ∣ 7 + 1 ∧ 0 < 2 ∧ 2 < 5 ∧ 5 < (7 + 1) / 1 ∧
      0 < 3 ∧ (1 : E) ∈ cosetOfUnity (7 + 1) 1 1 (0 : ZMod 1) ∧
      h ∈ cosetPolyClass 7 1 1 (frobenius E 7) 0 5 3 1 ∧
      (X ^ 1 * h.comp (X ^ (7 - 1))).IsPermutation ∧
      ((2 : ℕ) ≠ 1 ∧ 2 * 5 ≠ (7 + 1) / 1 + 1 ∧ (1 : ℤ) - 5 + 3 ≠ (1 : ℤ) - 1) := by
  let E := GaloisField 7 2
  have hq : Nat.card E = 7 ^ 2 := GaloisField.card 7 2 (by decide)
  have hchar7 : (7 : E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 7
  have h3_ne : (3 : E) ≠ 0 :=
    fun h0 ↦ one_ne_zero (by linear_combination 5 * h0 - 2 * hchar7 : (1 : E) = 0)
  let h : E[X] := 1 + C (1 : E) * X ^ 2 + C (1 : E) * X ^ 5
  have hcop : IsCoprime h (X ^ ((7 + 1) / 1) - C ((1 : E) ^ (0 : ZMod 1).val)) := by
    rw [show ((7 + 1) / 1 : ℕ) = 7 + 1 by decide, ZMod.val_zero, pow_zero, map_one,
      isCoprime_X_pow_sub_one_iff (add_one_dvd_natCard_sub_one_of_natCard_eq_sq hq)]
    intro x hx8 hev
    simp only [h, eval_add, eval_one, eval_mul, eval_C, eval_pow, eval_X, one_mul] at hev
    have hx5 : x ^ 5 = -(1 + x ^ 2) := eq_neg_of_add_eq_zero_right hev
    have hx10 : x ^ 10 = (1 + x ^ 2) ^ 2 := by
      rw [show (10 : ℕ) = 5 * 2 by decide, pow_mul, hx5, neg_sq]
    have hx10' : x ^ 10 = x ^ 2 := by
      rw [show (10 : ℕ) = 8 + 2 by decide, pow_add, hx8, one_mul]
    have hq4 : x ^ 4 + x ^ 2 + 1 = 0 := by linear_combination hx10.symm.trans hx10'
    have hx6 : x ^ 6 = 1 := by linear_combination (x ^ 2 - 1) * hq4
    have hx6_ne : x ^ 6 ≠ 0 := fun h0 ↦ by rw [h0] at hx6; exact one_ne_zero hx6.symm
    have hx2 : x ^ 2 = 1 := mul_right_cancel₀ hx6_ne
      (by rw [← pow_add, show 2 + 6 = 7 + 1 by decide, hx8, hx6, one_mul])
    exact h3_ne (by linear_combination hq4 - (x ^ 2 + 2) * hx2 : (3 : E) = 0)
  have hL0 : h ∈ cosetPolyClass 7 1 1 (frobenius E 7) 0 5 3 1 := by
    refine ⟨by decide, Or.inr ⟨by decide, by decide⟩, ?_⟩
    rw [ite_eq_right (by decide : 3 ≠ 0)]
    refine ⟨hcop, 1 + X ^ 2, 1, ?_, one_ne_zero, ?_, ?_, ?_, ?_, ?_⟩
    · intro h0; have hc := congrArg (fun p : E[X] ↦ p.coeff 0) h0
      simp only [coeff_add, coeff_one, coeff_X_pow, coeff_zero] at hc; norm_num at hc
    · dsimp only [h]; rw [show (7 + 1) / 1 - 3 = 5 by decide]; simp [add_assoc]
    · rw [show 5 - 3 = 2 by decide]; compute_degree!
    · rw [show (1 + X ^ 2 : E[X]) = C (1 : E) + C (0 : E) * X ^ 1 + C (1 : E) * X ^ 2 by simp,
        mapReverse_quadratic one_ne_zero, frobenius_def, frobenius_def, one_pow, map_zero, map_one,
        one_mul]; simp
    · simp
    · rw [← C_1, mapReverse_C, map_one, C_1]; simp
  have hperm : (X ^ 1 * h.comp (X ^ (7 - 1))).IsPermutation := by
    let A := trinomialCoeffMatrix 7 1 (1 : E) 1 ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨5, by decide⟩
      ⟨0, by decide⟩
    have hA_idx : cosetIndexPoly 7 1 A = h := by
      dsimp only [A]
      rw [cosetIndexPoly_trinomialCoeffMatrix (by decide) (by decide) (by decide) (1 : E) 1]
      simp [h, add_assoc]
    rw [← hA_idx]
    refine ((isPermutation_cosetIndexPoly_iff hq (by decide : 1 ∣ 7 + 1) IsPrimitiveRoot.one
      (fun x ↦ frobenius_def 7 x) (by decide : 0 < 1) A).mpr ⟨fun _ ↦ 0, fun _ ↦ 5, fun _ ↦ 3,
        fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ h, fun k ↦ ?_, by decide, fun k ↦ ?_, ?_⟩).1
    · refine ⟨(by decide : 0 + 5 < (7 + 1) / 1), ⟨one_pow _, by simp⟩,
        by simpa only [Subsingleton.elim k 0] using hL0, ?_⟩
      dsimp only [A]
      rw [cosetColPoly_trinomialCoeffMatrix_case3 1 (1 : E) 1 (by decide) (by decide)
        ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨k.val, val_lt_of_dvd_add_one (by decide : 1 ∣ 7 + 1) k⟩]
      simp [h, add_assoc]
    · exact (by decide : Int.gcd ((1 : ℤ) - 2 * 0 - 5 + 3) ((7 + 1) / 1) = 1)
    · exact Function.bijective_of_subsingleton _
  exact ⟨hq, by decide, by decide, by decide, by decide, by decide,
    ⟨one_pow _, by simp⟩, hL0, hperm, by decide, by decide, by decide⟩

/-- **Erratum Counterexample (Lemma 4.6 & mixed-$\tau$ hypothesis `main.tex:1206–1208, 1230`)**:
over `GaloisField 11 2` ($q = 11, d = 2, (q + 1)/d = 6 \neq 3$), for a primitive $6$-th root of
unity $a$ and $b = a^2$, $i_1 = 2, i_2 = 4, j_1 = 0, j_2 = 1, r = 3$, we have
$L_0 = 1 + a X^2 + b X^4 \in \mathcal{L}_0(4, 0; a^{10})$ and
$L_1 = 1 + a X^2 - b X^4 \in \mathcal{L}_1(4, 2; a^{11})$ (with $K_0 = \{0\} \neq \emptyset$ and
$K_1 = \{1\} \neq \emptyset$), and $X^3 (1 + a X^{20} + b X^{100})$ permutes $\mathbb{F}_{11^2}$. -/
theorem erratum_lemma4_6_and_mixed_tau_counterexample :
    let E := GaloisField 11 2
    let ε : E := -1
    let σ := frobenius E 11
    let τ : ZMod 2 → ℕ := fun k ↦ if k = 0 then 0 else 2
    ∃ a : E,
      let b := a ^ 2
      let lam' : ZMod 2 → E := fun k ↦ if k = 0 then a ^ 10 else a ^ 11
      Nat.card E = 11 ^ 2 ∧ 2 ∣ 11 + 1 ∧ (11 + 1) / 2 ≠ 3 ∧
      0 < 2 ∧ 2 < 4 ∧ 4 < (11 + 1) / 2 ∧
      IsPrimitiveRoot ε 2 ∧ a ≠ 0 ∧ b ≠ 0 ∧ 0 < 3 ∧ Nat.Coprime 3 (11 - 1) ∧
      (∀ k : ZMod 2, lam' k ∈ cosetOfUnity (11 + 1) 2 ε 0) ∧
      (∀ k : ZMod 2, (1 + C (a * ε ^ (0 * k.val)) * X ^ 2 +
          C (b * ε ^ (1 * k.val)) * X ^ 4 : E[X]) ∈ cosetPolyClass 11 2 ε σ k 4 (τ k) (lam' k)) ∧
      {k : ZMod 2 | τ k = 0}.Nonempty ∧ {k : ZMod 2 | 0 < τ k}.Nonempty ∧
      (X ^ 3 * (1 + C a * X ^ 2 + C b * X ^ (4 + 1 * ((11 + 1) / 2))).comp
        (X ^ (11 - 1))).IsPermutation := by
  let E := GaloisField 11 2
  have hq : Nat.card E = 11 ^ 2 := GaloisField.card 11 2 (by decide)
  have hchar11 : (11 : E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 11
  have h2_ne : (2 : E) ≠ 0 :=
    fun h0 ↦ one_ne_zero (by linear_combination 6 * h0 - hchar11 : (1 : E) = 0)
  have hε : IsPrimitiveRoot (-1 : E) 2 := ⟨by norm_num, fun l hl ↦ by
    by_contra hndvd
    have hodd : Odd l := Nat.not_even_iff_odd.mp fun hev ↦ hndvd (even_iff_two_dvd.mp hev)
    rw [hodd.neg_one_pow] at hl
    exact h2_ne (by linear_combination -hl)⟩
  obtain ⟨a, ha⟩ := exists_primRoot_of_dvd_card_sub_one_err (E := E) (by decide : 6 ≠ 0)
    (by rw [hq]; decide)
  have ha0 : a ≠ 0 := ha.ne_zero (by decide)
  have ha6 : a ^ 6 = 1 := ha.pow_eq_one
  have ha12 : a ^ 12 = 1 := by rw [show (12 : ℕ) = 6 * 2 by decide, pow_mul, ha6, one_pow]
  have ha3 : a ^ 3 = -1 := (sq_eq_one_iff.mp (by rw [← pow_mul, ha6])).resolve_left (fun h1 ↦ by
    have := Nat.le_of_dvd (by decide) (ha.dvd_of_pow_eq_one 3 h1); omega)
  have ha_ne_neg1 : a ≠ -1 := fun hm1 ↦ by
    have hsq : a ^ 2 = 1 := by rw [hm1, neg_one_sq]
    have := Nat.le_of_dvd (by decide) (ha.dvd_of_pow_eq_one 2 hsq); omega
  have ha_quad : a ^ 2 - a + 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination ha3 : (a + 1) * (a ^ 2 - a + 1) = 0)).resolve_left
      (fun h ↦ ha_ne_neg1 (eq_neg_of_add_eq_zero_left h))
  have ha11_inv : a ^ 11 = a⁻¹ :=
    mul_right_cancel₀ ha0 (by rw [← pow_succ, ha12, inv_mul_cancel₀ ha0])
  have ha10_inv2 : a ^ 10 = a⁻¹ ^ 2 := mul_right_cancel₀ (pow_ne_zero 2 ha0)
    (by rw [← pow_add, ha12, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 ha0)])
  have hcop_x12 : IsCoprime (1 + C a * X ^ 2 + C (a ^ 2) * X ^ 10 : E[X]) (X ^ (11 + 1) - 1) := by
    rw [isCoprime_X_pow_sub_one_iff (add_one_dvd_natCard_sub_one_of_natCard_eq_sq hq)]
    intro x hx12 hev
    simp only [eval_add, eval_one, eval_mul, eval_C, eval_pow, eval_X] at hev
    have hx6_sq : (x ^ 6) ^ 2 = 1 := by rw [← pow_mul]; exact hx12
    rcases sq_eq_one_iff.mp hx6_sq with hx6 | hx6
    · have hx0 : x ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow (by decide)] at hx6; exact one_ne_zero hx6.symm
      have hx10 : x ^ 10 = x ^ 4 := mul_right_cancel₀ (pow_ne_zero 2 hx0)
        (by rw [← pow_add, show 10 + 2 = 6 * 2 by decide, pow_mul, hx6, one_pow,
          ← pow_add, show 4 + 2 = 6 by decide, hx6])
      rw [hx10] at hev
      let z := a * x ^ 2
      have hz3 : z ^ 3 = -1 := by dsimp only [z]; rw [mul_pow, ha3, ← pow_mul, hx6, mul_one]
      have hz2 : 1 + z + z ^ 2 = 0 := by
        dsimp only [z]; rw [mul_pow, show (x ^ 2) ^ 2 = x ^ 4 by ring]; linear_combination hev
      have hz_eq1 : z = -1 := eq_neg_of_add_eq_zero_left
        ((mul_eq_zero.mp (by linear_combination hz3 : (z + 1) * (z ^ 2 - z + 1) = 0)).resolve_right
          fun h0 ↦ by
            have h2z : 2 * z = 0 := by linear_combination hz2 - h0
            have hz6 : z ^ 6 = 1 := by rw [show 6 = 3 * 2 by decide, pow_mul, hz3, neg_one_sq]
            exact h2_ne (by linear_combination z ^ 5 * h2z - 2 * hz6))
      exact one_ne_zero (by linear_combination hz2 - z * hz_eq1 : (1 : E) = 0)
    · have hx10 : x ^ 10 = -(x ^ 4) := by
        calc x ^ 10 = x ^ 6 * x ^ 4 := by ring
          _ = -1 * x ^ 4 := by rw [hx6]
          _ = -(x ^ 4) := by ring
      rw [hx10] at hev
      let z := a * x ^ 2
      have hz3 : z ^ 3 = 1 := by
        dsimp only [z]; rw [mul_pow, ha3, ← pow_mul, hx6]; norm_num
      have hz2 : 1 + z - z ^ 2 = 0 := by
        dsimp only [z]; rw [mul_pow, show (x ^ 2) ^ 2 = x ^ 4 by ring]; linear_combination hev
      have h2z : 2 * z = 0 := by linear_combination (z + 1) * hz2 + hz3
      exact h2_ne (by linear_combination z ^ 2 * h2z - 2 * hz3)
  let A := trinomialCoeffMatrix 11 2 a (a ^ 2) ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩ ⟨1,
    by decide⟩
  have hA_idx : cosetIndexPoly 11 2 A =
    1 + C a * X ^ 2 + C (a ^ 2) * X ^ (4 + 1 * ((11 + 1) / 2)) := by
    dsimp only [A]
    rw [cosetIndexPoly_trinomialCoeffMatrix (by decide) (by decide) (by decide) a (a ^ 2)]
    simp [add_assoc]
  have hcop_col := (forall_isCoprime_cosetColPoly_iff_isCoprime_X_pow_add_one_sub_one hq
    (by decide : 2 ∣ 11 + 1) hε A).mpr (by rw [hA_idx]; exact hcop_x12)
  have hCk_eq (k : ZMod 2) : cosetColPoly 11 2 (-1 : E) A ⟨k.val,
    val_lt_of_dvd_add_one (by decide : 2 ∣ 11 + 1) k⟩ =
      1 + C (a * (-1 : E) ^ (0 * k.val)) * X ^ 2 + C (a ^ 2 * (-1 : E) ^ (1 * k.val)) * X ^ 4 := by
    rw [cosetColPoly_trinomialCoeffMatrix_case3 (-1 : E) a (a ^ 2) (by decide) (by decide)
      ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨k.val, val_lt_of_dvd_add_one (by decide : 2 ∣ 11 + 1) k⟩]
  let τ : ZMod 2 → ℕ := fun k ↦ if k = 0 then 0 else 2
  let lam' : ZMod 2 → E := fun k ↦ if k = 0 then a ^ 10 else a ^ 11
  have hlam' (k : ZMod 2) : lam' k ∈ cosetOfUnity (11 + 1) 2 (-1 : E) 0 := by
    dsimp only [lam']; split_ifs
    · refine ⟨by rw [← pow_mul, show 10 * 12 = 12 * 10 by ring, pow_mul, ha12, one_pow],
        by rw [ZMod.val_zero, pow_zero, show (11 + 1) / 2 = 6 by decide, ← pow_mul,
          show 10 * 6 = 6 * 10 by ring, pow_mul, ha6, one_pow]⟩
    · refine ⟨by rw [← pow_mul, mul_comm 11 12, pow_mul, ha12, one_pow],
        by rw [ZMod.val_zero, pow_zero, show (11 + 1) / 2 = 6 by decide, ← pow_mul,
          mul_comm 11 6, pow_mul, ha6, one_pow]⟩
  have hLk (k : ZMod 2) : (1 + C (a * (-1 : E) ^ (0 * k.val)) * X ^ 2 +
      C (a ^ 2 * (-1 : E) ^ (1 * k.val)) * X ^ 4 : E[X]) ∈
      cosetPolyClass 11 2 (-1 : E) (frobenius E 11) k 4 (τ k) (lam' k) := by
    have hcop_k := hcop_col k; rw [hCk_eq k] at hcop_k
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) k with rfl | rfl
    · refine ⟨by decide, Or.inl rfl, ?_⟩
      change (1 + C (a * (-1 : E) ^ (0 * (0 : ZMod 2).val)) * X ^ 2 +
        C (a ^ 2 * (-1 : E) ^ (1 * (0 : ZMod 2).val)) * X ^ 4 : E[X]) ∈
        cosetPolyClassZero 11 2 (-1 : E) (frobenius E 11) 0 4 (a ^ 10)
      refine ⟨fun h0 ↦ ?_, by compute_degree!, ?_, hcop_k⟩
      · have hc := congrArg (fun p : E[X] ↦ p.coeff 0) h0
        simp only [coeff_add, coeff_one, coeff_C_mul_X_pow, coeff_zero] at hc; norm_num at hc
      · have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha0
        have hdeg4 : (C (1 : E) + C a * X ^ 2 + C (a ^ 2) * X ^ 4 : E[X]).natDegree = 4 := by
          compute_degree!
        have hmr4 : (C (1 : E) + C a * X ^ 2 + C (a ^ 2) * X ^ 4 : E[X]).mapReverse
            (frobenius E 11) = C ((a ^ 2) ^ 11) + C (a ^ 11) * X ^ 2 + C (1 : E) * X ^ 4 := by
          ext n; rw [coeff_mapReverse, hdeg4]
          rcases lt_or_ge 4 n with h4 | h4
          · rw [ite_eq_right (by omega), coeff_add, coeff_add, coeff_C, coeff_C_mul_X_pow,
              coeff_C_mul_X_pow, ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega)]; simp
          · rw [ite_eq_left h4]; interval_cases n <;>
              simp only [Nat.reduceSub, coeff_add, coeff_C, coeff_C_mul_X_pow, ite_true,
                ite_false, OfNat.zero_ne_ofNat, Nat.reduceEqDiff, frobenius_def, add_zero,
                zero_add, one_pow]
            · exact zero_pow (by decide)
            · exact zero_pow (by decide)
        rw [show (1 + C (a * (-1 : E) ^ (0 * (0 : ZMod 2).val)) * X ^ 2 +
            C (a ^ 2 * (-1 : E) ^ (1 * (0 : ZMod 2).val)) * X ^ 4 : E[X]) =
            C (1 : E) + C a * X ^ 2 + C (a ^ 2) * X ^ 4 by simp,
          hmr4, show (a ^ 2) ^ 11 = (a ^ 11) ^ 2 by ring, ha11_inv, ha10_inv2]
        have ha2_eq : a⁻¹ ^ 2 * a ^ 2 = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ ha0, one_pow]
        have ha_eq : a⁻¹ ^ 2 * a = a⁻¹ := by rw [sq, mul_assoc, inv_mul_cancel₀ ha0, mul_one]
        rw [mul_add, mul_add, ← C_mul, mul_one, ← mul_assoc (C (a⁻¹ ^ 2)), ← C_mul,
          ← mul_assoc (C (a⁻¹ ^ 2)), ← C_mul, ha_eq, ha2_eq]
    · refine ⟨by decide, Or.inr ⟨by decide, by decide⟩, ?_⟩
      change (1 + C (a * (-1 : E) ^ (0 * (1 : ZMod 2).val)) * X ^ 2 +
        C (a ^ 2 * (-1 : E) ^ (1 * (1 : ZMod 2).val)) * X ^ 4 : E[X]) ∈
        cosetPolyClassPos 11 2 (-1 : E) (frobenius E 11) 1 4 2 (a ^ 11)
      refine ⟨hcop_k, 1 +
        C a * X ^ 2, C (-(a ^ 2)), ?_, C_ne_zero.mpr (neg_ne_zero.mpr (pow_ne_zero 2 ha0)),
        ?_, ?_, ?_, ?_, ?_⟩
      · intro h0; have hc := congrArg (fun p : E[X] ↦ p.coeff 0) h0; simp at hc
      · rw [show (11 + 1) / 2 - 2 = 4 by decide, show (1 : ZMod 2).val = 1 by decide]; simp; ring
      · rw [show (4 - 2 : ℕ) = 2 by decide, show (1 + C a * X ^ 2 : E[X]) =
          C (1 : E) + C a * X ^ 2 by simp]; compute_degree!
      · rw [show (1 + C a * X ^ 2 : E[X]) = C (1 : E) + C (0 : E) * X ^ 1 + C a * X ^ 2 by simp,
          mapReverse_quadratic ha0, frobenius_def, frobenius_def, frobenius_def, one_pow,
          show (0 : E) ^ 11 = 0 by simp, ha11_inv]
        simp only [map_zero, zero_mul, add_zero]
        rw [mul_add, ← C_mul, mul_one, ← mul_assoc (C a⁻¹), ← C_mul, inv_mul_cancel₀ ha0, add_comm]
      · simp
      · rw [mapReverse_C, frobenius_def, ZMod.val_one'' (by decide : 2 ≠ 1), pow_one,
          show (-(a ^ 2)) ^ 11 = -(a ^ 22) by rw [Odd.neg_pow (by decide : Odd 11), ← pow_mul],
          show (22 : ℕ) = 12 + 10 by decide, pow_add, ha12, one_mul, ha10_inv2, ha11_inv,
          ← C_mul]
        congr 1; apply mul_right_cancel₀ (pow_ne_zero 2 ha0)
        rw [inv_pow, neg_mul, inv_mul_cancel₀ (pow_ne_zero 2 ha0)]
        calc -(1 : E) = a ^ 3 := ha3.symm
          _ = a⁻¹ * a ^ 4 := by
              rw [show (4 : ℕ) = 1 + 3 by decide, pow_add, pow_one, ← mul_assoc,
                inv_mul_cancel₀ ha0, one_mul]
          _ = a⁻¹ * (-1) * -(a ^ 2) * a ^ 2 := by ring
  have hperm : (X ^ 3 * (1 + C a * X ^ 2 + C (a ^ 2) * X ^ (4 + 1 * ((11 + 1) / 2))).comp
      (X ^ (11 - 1))).IsPermutation := by
    rw [← hA_idx]
    refine ((isPermutation_cosetIndexPoly_iff hq (by decide : 2 ∣ 11 + 1) hε
      (fun x ↦ frobenius_def 11 x) (by decide : 0 < 3) A).mpr ⟨fun _ ↦ 0, fun _ ↦ 4, τ, fun _ ↦ 0,
        lam', fun k ↦ 1 + C (a * (-1 : E) ^ (0 * k.val)) * X ^ 2 +
          C (a ^ 2 * (-1 : E) ^ (1 * k.val)) * X ^ 4,
        fun k ↦ ⟨by exact (by decide : 0 + 4 < (11 + 1) / 2),
          hlam' k, hLk k, by simpa using hCk_eq k⟩,
        by decide, fun k ↦ ?_, ?_⟩).1
    · dsimp only [τ]; split_ifs <;> decide
    · refine Function.bijective_iff_has_inverse.mpr ⟨id, fun k ↦ ?_, fun k ↦ ?_⟩ <;>
        (rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) k with rfl | rfl <;> decide)
  refine ⟨a, hq, by decide, by decide, by decide, by decide, by decide, hε, ha0,
    pow_ne_zero 2 ha0, by decide, by decide, hlam', hLk, ⟨0, rfl⟩, ⟨1, by decide⟩, hperm⟩

end Section41And43TrinomialErrata

/-! ### 3. Section 4.2, Class 4 Table 1: Missing `gcd(r, (q + 1) / 3) = 1` and Row 6 Exponent -/

section Section42Table1Errata

/-- **Erratum 2 Counterexample (Section 4.2, Table 1 `\label{Tb-cls7}`, `main.tex:1680–1702`)**:
Table 1 states only $\gcd(r, q - 1) = 1$ (omitting $\gcd(r, (q + 1) / 3) = 1$). Over
$\mathbb{F}_{29^2}$ (`GaloisField 29 2`) with $q = 29 \equiv 11 \pmod{18}$, $r = 15 \equiv 0
\pmod{3}$, $a = 1$, and $b = -1$, Row 4 of Table 1 (`IsClass4TableRow`) holds with
$\gcd(15, 28) = 1$, yet $\gcd(15, 10) = 5 \neq 1$ and
$X^{15} h(X^{28}) = X^{15} (1 + X^{25 \cdot 28} - X^{5 \cdot 28})$ is not a permutation
polynomial (mapping $1$ and any primitive $5$-th root of unity both to $1$). -/
theorem erratum_class4_table1_missing_coprime_counterexample :
    Nat.card (GaloisField 29 2) = 29 ^ 2 ∧
    0 < 15 ∧
    IsClass4TableRow 29 15 (1 : GaloisField 29 2) (-1)
      (1 + C (1 : GaloisField 29 2) * X ^ (5 * (29 + 1) / 6) +
        C (-1 : GaloisField 29 2) * X ^ ((29 + 1) / 6)) ∧
    ¬ Nat.Coprime 15 ((29 + 1) / 3) ∧
    ¬ (X ^ 15 *
        (1 + C (1 : GaloisField 29 2) * X ^ (5 * (29 + 1) / 6) +
          C (-1 : GaloisField 29 2) * X ^ ((29 + 1) / 6)).comp (X ^ (29 - 1))).IsPermutation := by
  let E := GaloisField 29 2
  have hq : Nat.card E = 29 ^ 2 := GaloisField.card 29 2 (by decide)
  have hrow : IsClass4TableRow 29 15 (1 : E) (-1)
      (1 + C (1 : E) * X ^ (5 * (29 + 1) / 6) + C (-1 : E) * X ^ ((29 + 1) / 6)) := by
    refine ⟨by decide, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
    exact ⟨by decide, by decide, Or.inl (one_pow 3), by rw [inv_one], rfl⟩
  refine ⟨hq, by decide, hrow, by decide, fun hperm ↦ ?_⟩
  obtain ⟨ζ, hζ⟩ :=
    exists_primRoot_of_dvd_card_sub_one_err (E := E) (by decide : 5 ≠ 0) (by rw [hq]; decide)
  have hζ_ne1 : ζ ≠ 1 := hζ.ne_one (by decide)
  have hζ5 : ζ ^ 5 = 1 := hζ.pow_eq_one
  let P : E[X] :=
    X ^ 15 * (1 + C (1 : E) * X ^ (5 * (29 + 1) / 6) + C (-1 : E) * X ^ ((29 + 1) / 6)).comp
      (X ^ (29 - 1))
  have hev_ζ : P.eval ζ = 1 := by
    dsimp only [P]
    simp only [eval_mul, eval_pow, eval_X, eval_comp, eval_add, eval_one, eval_C]
    rw [show (15 : ℕ) = 5 * 3 by decide, pow_mul ζ 5 3, hζ5, one_pow, one_mul,
      show 29 - 1 = 28 by decide, show 5 * (29 + 1) / 6 = 25 by decide,
      show (29 + 1) / 6 = 5 by decide, ← pow_mul ζ 28 25, ← pow_mul ζ 28 5,
      show 28 * 25 = 5 * 140 by decide, show 28 * 5 = 5 * 28 by decide,
      pow_mul ζ 5 140, pow_mul ζ 5 28, hζ5, one_pow, one_pow, mul_one, mul_one,
      add_neg_cancel_right]
  have hev_1 : P.eval 1 = 1 := by
    dsimp only [P]
    simp only [eval_mul, eval_pow, eval_X, eval_comp, eval_add, eval_one, eval_C, one_pow,
      mul_one, add_neg_cancel_right]
  exact hζ_ne1 (hperm.injective (hev_ζ.trans hev_1.symm))

/-- **Erratum 3 (Section 4.2, Table 1 Row 6, `main.tex:1698`)**: Table 1 Row 6 prints the
exponent $(5 q + 1) / 6$ in $1 \pm b^2 X^{(5 q + 1) / 6} + b X^{2 (q + 1) / 3}$, whereas for
every $q \equiv 11 \pmod{18}$, $5 q + 1 \equiv 2 \pmod{6}$, so $6 \nmid 5 q + 1$ (Lemma 4.10
requires $5 (q + 1) / 6$). -/
theorem erratum_table1_row6_exponent_not_dvd :
    ∀ q : ℕ, q % 18 = 11 → ¬ (6 ∣ 5 * q + 1) := by
  intro q hq ⟨k, hk⟩
  omega

end Section42Table1Errata

/-! ### 3. Section 4.3, Example 1: Concluding Sign Error `+ (1 - a) X^(q - 1)` -/

section Section43Example1Erratum

/-- **Erratum 4 Refutation (Section 4.3, Example 1, `main.tex:1739`)**: while `main.tex:1729`
correctly defines $h(X) = 1 + a X^{(q + 1) / 2} - (1 - a) X$, the concluding equation at
`main.tex:1739` writes $+ (1 - a) X^{q - 1}$ in place of $- (1 - a) X^{q - 1}$. Under all standing
hypotheses of Example 1, $X^r (1 + a X^{(q^2 - 1) / 2} + (1 - a) X^{q - 1})$ never permutes $E$
because $-(1 + a) / (1 - a) \in \mu_{q + 1}(E)$ pulls back to a nonzero root $x_0 \in E^\times$,
colliding with $0 \mapsto 0$. -/
theorem erratum_class1_example_plus_sign_not_perm {E : Type*} [Field E] [Finite E] {q : ℕ}
    (hq : Nat.card E = q ^ 2) (hq4 : q % 4 = 1)
    {a : E} (_ha : a ≠ 0) (ha_q : a ^ (q - 1) = -1)
    (ha_half : ((1 + a) / (1 - a)) ^ ((q + 1) / 2) = -1)
    {r : ℕ} (hr : 0 < r) (_hcop_r : Nat.Coprime r (q - 1))
    (_hcop_e : Int.gcd ((r : ℤ) - 1) ((q + 1) / 2) = 1) :
    ¬ (X ^ r * (1 + C a * X ^ ((q ^ 2 - 1) / 2) + C (1 - a) * X ^ (q - 1))).IsPermutation := by
  have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hq
  have h2_ne : (2 : E) ≠ 0 := two_ne_zero_of_odd_card hq ⟨q / 2, by omega⟩
  have h1_sub_ne : 1 - a ≠ 0 := fun h0 ↦ h2_ne (by
    have ha1 : a = 1 := (sub_eq_zero.mp h0).symm
    rw [ha1, one_pow] at ha_q; linear_combination ha_q)
  let x : E := -((1 + a) / (1 - a))
  have hm_odd : Odd ((q + 1) / 2) := ⟨(q - 1) / 4, by omega⟩
  have hx_half : x ^ ((q + 1) / 2) = 1 := by
    dsimp only [x]
    rw [hm_odd.neg_pow, ha_half, neg_neg]
  have hx_q1 : x ^ (q + 1) = 1 := by
    rw [show q + 1 = ((q + 1) / 2) * 2 by omega, pow_mul, hx_half, one_pow]
  obtain ⟨x₀, hx₀_ne, hx₀_pow⟩ :=
    exists_pow_card_sub_one_div_eq (add_one_dvd_natCard_sub_one_of_natCard_eq_sq hq) hx_q1
  rw [natCard_sub_one_div_add_one_of_natCard_eq_sq hq] at hx₀_pow
  intro hperm
  have hev0 :
      (X ^ r * (1 + C a * X ^ ((q ^ 2 - 1) / 2) + C (1 - a) * X ^ (q - 1))).eval 0 = 0 := by
    simp [hr.ne']
  have hhalf_sq : (q ^ 2 - 1) / 2 = (q - 1) * ((q + 1) / 2) := by
    have hq1_even : (q + 1) / 2 * 2 = q + 1 := by omega
    have h1 : q ^ 2 - 1 = (q - 1) * (q + 1) := by
      zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
    have hq_sq : q ^ 2 - 1 = (q - 1) * ((q + 1) / 2) * 2 := by
      calc q ^ 2 - 1 = (q - 1) * (q + 1) := h1
        _ = (q - 1) * ((q + 1) / 2 * 2) := by rw [hq1_even]
        _ = (q - 1) * ((q + 1) / 2) * 2 := by ring
    rw [hq_sq, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  have hevx :
      (X ^ r * (1 + C a * X ^ ((q ^ 2 - 1) / 2) + C (1 - a) * X ^ (q - 1))).eval x₀ = 0 := by
    simp only [eval_mul, eval_pow, eval_X, eval_add, eval_one, eval_C]
    rw [hhalf_sq, pow_mul, hx₀_pow, hx_half, mul_one]
    dsimp only [x]
    rw [mul_neg, mul_div_cancel₀ _ h1_sub_ne]
    ring
  exact hx₀_ne (hperm.injective (hevx.trans hev0.symm))

/-- **Erratum 4 Non-Vacuous Concrete Witness (`GaloisField 5 2`, $q = 5, r = 3$)**: there exists
$a \in \mathbb{F}_{5^2}^\times$ satisfying all Example 1 hypotheses such that the repaired
polynomial $X^3 (1 + a X^{12} - (1 - a) X^4)$ permutes $\mathbb{F}_{5^2}$, whereas the
misprinted formula $X^3 (1 + a X^{12} + (1 - a) X^4)$ from `main.tex:1739` does not. -/
theorem erratum_class1_example_plus_sign_counterexample_gf25 :
    ∃ a : GaloisField 5 2,
      a ≠ 0 ∧ a ^ (5 - 1) = -1 ∧ ((1 + a) / (1 - a)) ^ ((5 + 1) / 2) = -1 ∧
      (X ^ 3 * (1 + C a * X ^ ((5 ^ 2 - 1) / 2) - C (1 - a) * X ^ (5 - 1))).IsPermutation ∧
      ¬ (X ^ 3 * (1 + C a * X ^ ((5 ^ 2 - 1) / 2) + C (1 - a) * X ^ (5 - 1))).IsPermutation := by
  have hq : Nat.card (GaloisField 5 2) = 5 ^ 2 := GaloisField.card 5 2 (by decide)
  obtain ⟨a, ha, ha_q, ha_half, hperm⟩ := isPermutation_class1_concrete_q5
  exact ⟨a, ha, ha_q, ha_half, hperm,
    erratum_class1_example_plus_sign_not_perm hq (by decide) ha ha_q ha_half
      (by decide) (by decide) (by decide)⟩

end Section43Example1Erratum

/-! ### 4. Section 5, Lemma 5.3: Spurious `±1` Contribution When `q ≡ 1 (mod 4)` -/

section Section5Lemma53Erratum

/-- **Erratum 5 Counterexample (Section 5, Lemma 5.3, $q \equiv 1 \pmod{4}$)**:
over $E = \mathbb{F}_{5^2}$ (`GaloisField 5 2`) with $q = 5$ odd, $1 \notin \mathcal{A}$ and
$-1 \notin \mathcal{A}$ because $(1 - 1)^{12} = 0 \neq 1 = (-1)^2$ and
$(1 + (-1))^{12} = 0 \neq 1 = (-1)^2$. Consequently $|\mathcal{A}| = (5^2 - 9) / 4 = 4$,
refuting the formula $|\mathcal{A}| = (q^2 - 1) / 4 = 6$ in the $q \equiv 1 \pmod{4}$ case. -/
theorem erratum_lemma5_3_mod_four_eq_one_counterexample :
    Nat.card (GaloisField 5 2) = 5 ^ 2 ∧
    Odd 5 ∧
    (1 : GaloisField 5 2) ∉ example5_2_paramSet (GaloisField 5 2) 5 ∧
    (-1 : GaloisField 5 2) ∉ example5_2_paramSet (GaloisField 5 2) 5 ∧
    Nat.card (example5_2_paramSet (GaloisField 5 2) 5) = 4 ∧
    Nat.card (example5_2_paramSet (GaloisField 5 2) 5) ≠ (5 ^ 2 - 1) / 4 := by
  let E := GaloisField 5 2
  have hq : Nat.card E = 5 ^ 2 := GaloisField.card 5 2 (by decide)
  have hodd : Odd 5 := ⟨2, rfl⟩
  have hnot_one : (1 : E) ∉ example5_2_paramSet E 5 := by
    rw [mem_example5_2_paramSet_iff]
    rintro ⟨_, _, h1m⟩
    rw [sub_self, show (5 ^ 2 - 1) / 2 = 12 by decide, zero_pow (by decide : 12 ≠ 0),
      show (5 - 1) / 2 = 2 by decide, neg_one_sq] at h1m
    exact zero_ne_one h1m
  have hnot_neg_one : (-1 : E) ∉ example5_2_paramSet E 5 := by
    rw [mem_example5_2_paramSet_iff]
    rintro ⟨_, h1p, _⟩
    rw [add_neg_cancel, show (5 ^ 2 - 1) / 2 = 12 by decide, zero_pow (by decide : 12 ≠ 0),
      show (5 - 1) / 2 = 2 by decide, neg_one_sq] at h1p
    exact zero_ne_one h1p
  have hcard : Nat.card (example5_2_paramSet E 5) = 4 := by
    rw [natCard_example5_2_paramSet hq hodd]
    decide
  refine ⟨hq, hodd, hnot_one, hnot_neg_one, hcard, ?_⟩
  rw [hcard]
  decide

end Section5Lemma53Erratum

/-! ### 5. Section 5, Example 5.2: Missing `/ 2` in Expanded Exponent `(q + 5)(q - 1) / 2` -/

section Section5Example52Erratum

private lemma exists_root_X_sq_add_X_add_two_gf25 :
    ∃ x : GaloisField 5 2, x ^ 2 + x + 2 = 0 := by
  let p : (ZMod 5)[X] := X ^ 2 + X + C 2
  let r5 : (ZMod 5)[X] := X ^ 5 + X + 1
  have h5p : (5 : (ZMod 5)[X]) = 0 := CharP.cast_eq_zero ((ZMod 5)[X]) 5
  have hp_r5 : p ∣ r5 := ⟨X ^ 3 - X ^ 2 + 4 * X + 3, by
    dsimp only [p, r5]; rw [C_ofNat]
    linear_combination -((X ^ 3 + X ^ 2 + 2 * X + 1) * h5p)⟩
  have hchar : CharP ((ZMod 5)[X]) 5 := inferInstance
  have hr5_pow : r5 ^ 5 = X ^ 5 ^ 2 + X ^ 5 + 1 := by
    dsimp only [r5]
    rw [add_pow_char, add_pow_char, one_pow, ← pow_mul]
    rfl
  have hr5_sub : r5 ^ 5 - r5 = X ^ 5 ^ 2 - X := by
    rw [hr5_pow]; dsimp only [r5]; ring
  have hp_dvd : p ∣ (X ^ 5 ^ 2 - X : (ZMod 5)[X]) :=
    dvd_trans hp_r5 (by rw [← hr5_sub]; exact dvd_sub (dvd_pow_self _ (by decide)) dvd_rfl)
  have hsplits_big :
      ((X ^ 5 ^ 2 - X : (ZMod 5)[X]).map (algebraMap (ZMod 5) (GaloisField 5 2))).Splits :=
    SplittingField.splits (X ^ 5 ^ 2 - X : (ZMod 5)[X])
  have hsplits_p : (p.map (algebraMap (ZMod 5) (GaloisField 5 2))).Splits :=
    hsplits_big.of_dvd (Polynomial.map_ne_zero (X_pow_sub_X_ne_zero (by decide : 1 < 5 ^ 2)))
      (Polynomial.map_dvd _ hp_dvd)
  have hp_natDeg : p.natDegree = 2 := by
    dsimp only [p]; rw [add_assoc]; compute_degree!
  have hdeg : (p.map (algebraMap (ZMod 5) (GaloisField 5 2))).degree ≠ 0 := by
    rw [degree_map_eq_of_injective (RingHom.injective _)]
    intro h0
    have h2 := natDegree_eq_of_degree_eq_some h0
    rw [hp_natDeg] at h2; cases h2
  obtain ⟨x, hx⟩ := hsplits_p.exists_eval_eq_zero hdeg
  refine ⟨x, ?_⟩
  dsimp only [p] at hx
  have h2map : (algebraMap (ZMod 5) (GaloisField 5 2)) 2 = 2 := map_ofNat _ 2
  simp only [Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_C, eval_add,
    eval_pow, eval_X, eval_C, h2map] at hx
  exact hx

/-- **Erratum 6 Counterexample (Section 5, Example 5.2, `main.tex:1834`)**: `main.tex:1808`
correctly sets $h(X) = 1 + X^2 + X^{(q + 1)/2}(a^q + a X^2)$, so $X^r h(X^{q - 1})$ has last
exponent $r + (q + 5)(q - 1) / 2$; however `main.tex:1834` prints $a X^{(q + 5)(q - 1)}$. Over
$\mathbb{F}_{5^2}$ (`GaloisField 5 2`) with $q = 5$, $r = 3$, and $a = 2 \in \mathcal{A}$, the
true polynomial $X^3 h(X^4)$ permutes $\mathbb{F}_{5^2}$, whereas the printed polynomial
$X^3(1 + X^{2(5 - 1)} + 2^5 X^{(5^2 - 1)/2} + 2 X^{(5 + 5)(5 - 1)})$ does not (evaluating to $1$
at both $1$ and a root of $X^2 + X + 2$). -/
theorem erratum_example5_2_explicit_exponent_counterexample :
    Nat.card (GaloisField 5 2) = 5 ^ 2 ∧
    (2 : GaloisField 5 2) ∈ example5_2_paramSet (GaloisField 5 2) 5 ∧
    Nat.Coprime 3 (5 - 1) ∧
    Int.gcd ((3 : ℤ) - 2) (5 + 1) = 1 ∧
    (X ^ 3 * (1 + X ^ 2 + X ^ ((5 + 1) / 2) *
      (C ((2 : GaloisField 5 2) ^ 5) + C (2 : GaloisField 5 2) * X ^ 2)).comp
        (X ^ (5 - 1))).IsPermutation ∧
    ¬ (X ^ 3 * (1 + X ^ (2 * (5 - 1)) +
        C ((2 : GaloisField 5 2) ^ 5) * X ^ ((5 ^ 2 - 1) / 2) +
        C (2 : GaloisField 5 2) * X ^ ((5 + 5) * (5 - 1)))).IsPermutation := by
  let E := GaloisField 5 2
  let _ : Fintype E := Fintype.ofFinite E
  have hq : Nat.card E = 5 ^ 2 := GaloisField.card 5 2 (by decide)
  have hchar5 : (5 : E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 5
  have h2_ne : (2 : E) ≠ 0 := fun h0 ↦
    one_ne_zero (by linear_combination 3 * h0 - hchar5 : (1 : E) = 0)
  have ha_mem : (2 : E) ∈ example5_2_paramSet E 5 := by
    have h3_sq : (1 + (2 : E)) ^ 2 = -1 := by linear_combination 2 * hchar5
    refine ⟨h2_ne, ?_, ?_⟩
    · rw [show (5 ^ 2 - 1) / 2 = 2 * 6 by decide, pow_mul, h3_sq,
        show (5 - 1) / 2 = 2 by decide]; norm_num
    · rw [show (1 - (2 : E)) = -1 by ring, show (5 ^ 2 - 1) / 2 = 12 by decide,
        show (5 - 1) / 2 = 2 by decide]; norm_num
  have hperm :=
    isPermutation_example5_2_explicit (r :=
      3) hq ⟨2, rfl⟩ (by decide) (by decide) (by decide) ha_mem
  refine ⟨hq, ha_mem, by decide, by decide, hperm, fun hbad ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_root_X_sq_add_X_add_two_gf25
  have hx0 : x ≠ 0 := fun h0 ↦ h2_ne (by linear_combination hx - (x + 1) * h0)
  have hx1 : x ≠ 1 := fun h1 ↦
    one_ne_zero (by linear_combination hchar5 - hx + (x + 2) * h1 : (1 : E) = 0)
  have hx24 : x ^ 24 = 1 := by
    have h1 := FiniteField.pow_card_sub_one_eq_one x hx0
    rw [← Nat.card_eq_fintype_card, hq] at h1
    exact h1
  have hx2 : x ^ 2 = -x - 2 := by linear_combination hx
  have hx4 : x ^ 4 = 3 * x + 2 := by
    calc x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ = (-x - 2) ^ 2 := by rw [hx2]
      _ = x ^ 2 + 4 * x + 4 := by ring
      _ = (-x - 2) + 4 * x + 4 := by rw [hx2]
      _ = 3 * x + 2 := by ring
  have hx8 : x ^ 8 = 3 * x + 1 := by
    calc x ^ 8 = (x ^ 4) ^ 2 := by ring
      _ = (3 * x + 2) ^ 2 := by rw [hx4]
      _ = 9 * x ^ 2 + 12 * x + 4 := by ring
      _ = 9 * (-x - 2) + 12 * x + 4 := by rw [hx2]
      _ = 3 * x + 1 - 3 * 5 := by ring
      _ = 3 * x + 1 := by rw [hchar5, mul_zero, sub_zero]
  have hx12 : x ^ 12 = -1 := by
    calc x ^ 12 = x ^ 4 * x ^ 8 := by ring
      _ = (3 * x + 2) * (3 * x + 1) := by rw [hx4, hx8]
      _ = 9 * x ^ 2 + 9 * x + 2 := by ring
      _ = 9 * (-x - 2) + 9 * x + 2 := by rw [hx2]
      _ = -1 - 3 * 5 := by ring
      _ = -1 := by rw [hchar5, mul_zero, sub_zero]
  have hx40 : x ^ 40 = -(3 * x + 2) := by
    calc x ^ 40 = x ^ 24 * x ^ 4 * x ^ 12 := by ring
      _ = 1 * (3 * x + 2) * (-1) := by rw [hx24, hx4, hx12]
      _ = -(3 * x + 2) := by ring
  have h2pow5 : (2 : E) ^ 5 = 2 := by linear_combination 6 * hchar5
  let P : E[X] := X ^ 3 * (1 + X ^ (2 * (5 - 1)) + C ((2 : E) ^ 5) * X ^ ((5 ^ 2 - 1) / 2) +
    C (2 : E) * X ^ ((5 + 5) * (5 - 1)))
  have hev1 : P.eval 1 = 1 := by
    dsimp only [P]; simp only [eval_mul, eval_pow, eval_X, eval_add, eval_one, eval_C]
    rw [one_pow, one_pow, one_pow, one_pow, mul_one, mul_one, h2pow5]
    linear_combination 1 * hchar5
  have hevx : P.eval x = 1 := by
    dsimp only [P]; simp only [eval_mul, eval_pow, eval_X, eval_add, eval_one, eval_C]
    rw [show 2 * (5 - 1) = 8 by decide, show (5 ^ 2 - 1) / 2 = 12 by decide,
      show (5 + 5) * (5 - 1) = 40 by decide, hx8, hx12, hx40, h2pow5]
    calc x ^ 3 * (1 + (3 * x + 1) + 2 * (-1) + 2 * -(3 * x + 2))
        = x * x ^ 2 * (-3 * x - 4) := by ring
      _ = x * (-x - 2) * (-3 * x - 4) := by rw [hx2]
      _ = 3 * x ^ 3 + 10 * x ^ 2 + 8 * x := by ring
      _ = 3 * (x * x ^ 2) + 10 * x ^ 2 + 8 * x := by ring
      _ = 3 * (x * (-x - 2)) + 10 * (-x - 2) + 8 * x := by rw [hx2]
      _ = -3 * x ^ 2 - 8 * x - 20 := by ring
      _ = -3 * (-x - 2) - 8 * x - 20 := by rw [hx2]
      _ = 1 - (x + 3) * 5 := by ring
      _ = 1 := by rw [hchar5, mul_zero, sub_zero]
  exact hx1 (hbad.injective (hevx.trans hev1.symm))

end Section5Example52Erratum

end Papers.arxiv_2204_01545
