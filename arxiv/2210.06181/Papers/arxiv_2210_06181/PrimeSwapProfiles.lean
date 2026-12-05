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

public import Papers.arxiv_2210_06181.PrimeSwapSemigroup

/-!
# Prime-Swap Example: Prime-Layer Profiles and Additive Maps (`arXiv:2210.06181v1`)

Characterization of prime-layer elements `{p, q, p * w, q * w}` and Conditions (I)–(II),
constant and odd prime-layer profiles `constRho` and `oddRho`, prime-factorization representation
`apply_eq_sum_factorization`, its converse `isAdditive_sum_factorization`, and the
bidirectional characterization `isAdditive_on_nonNull_iff`, `swapEquiv`-invariance of all
additive maps on `S \ I`, and the explicit nonzero additive map `exampleAdditive` from Section 9,
Example 1 of `arXiv:2210.06181v1`.

## Main declarations

- `PrimeSwapExample.p_not_eq_mul_prime`, `PrimeSwapExample.q_not_eq_mul_prime`,
  `PrimeSwapExample.mem_primeLayer_iff_eq_or_mul_nonNull`,
  `PrimeSwapExample.primeLayer_values_of_isPrimeLayerMultiplier`,
  `PrimeSwapExample.constRho`, `PrimeSwapExample.oddRho`.
- `PrimeSwapExample.apply_eq_sum_factorization`, `PrimeSwapExample.isAdditive_sum_factorization`,
  `PrimeSwapExample.isAdditive_on_nonNull_iff`, `PrimeSwapExample.isEvenOnNonNull_of_isAdditive`,
  `PrimeSwapExample.exampleAdditive`, `PrimeSwapExample.isAdditive_exampleAdditive`,
  `PrimeSwapExample.exampleAdditive_ne_zero`.

## Source correspondence

Corresponds to Section 9, Example 1 of
`Levi_Civita_with_involutive.tex` (`arXiv:2210.06181v1`).

All declarations in this module live in `namespace Papers.arxiv_2210_06181.PrimeSwapExample`.

## Formalization notes

Because `1 ∉ S`, neither `p` nor `q` has the form `p * w` or `q * w` (`p_not_eq_mul_prime`,
`q_not_eq_mul_prime`), yet Condition (I) forces `ρ = constRho c` everywhere on `P_χ`
(`primeLayer_values_of_isPrimeLayerMultiplier`). Moreover every additive `A` on `S \ I` is
`swapEquiv`-even (`isEvenOnNonNull_of_isAdditive`).
-/

@[expose] public section

namespace Papers.arxiv_2210_06181

open Semigroup MulHom

namespace PrimeSwapExample

section ProfilesAndAdditiveMaps

/-- In `↥geTwoSubsemigroup` (`1 ∉ S`), `p` cannot be written as `p * w` or `q * w` for any
`w : ↥geTwoSubsemigroup`. -/
theorem p_not_eq_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (w : ↥geTwoSubsemigroup) :
    (⟨p, hp.two_le⟩ : ↥geTwoSubsemigroup) ≠ ⟨p, hp.two_le⟩ * w ∧
      (⟨p, hp.two_le⟩ : ↥geTwoSubsemigroup) ≠ ⟨q, hq.two_le⟩ * w := by
  have hw2 : 2 ≤ w.1 := w.2
  have hp2 : 2 ≤ p := hp.two_le
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hval : p = p * w.1 := congrArg Subtype.val h
    nlinarith
  · have hval : p = q * w.1 := congrArg Subtype.val h
    rcases hp.eq_one_or_self_of_dvd q ⟨w.1, hval⟩ with hq1 | hqp
    · have := hq.two_le; omega
    · subst hqp; nlinarith

/-- In `↥geTwoSubsemigroup` (`1 ∉ S`), `q` cannot be written as `p * w` or `q * w` for any
`w : ↥geTwoSubsemigroup`. -/
theorem q_not_eq_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (w : ↥geTwoSubsemigroup) :
    (⟨q, hq.two_le⟩ : ↥geTwoSubsemigroup) ≠ ⟨p, hp.two_le⟩ * w ∧
      (⟨q, hq.two_le⟩ : ↥geTwoSubsemigroup) ≠ ⟨q, hq.two_le⟩ * w := by
  have hw := p_not_eq_mul_prime hq hp w
  exact ⟨hw.2, hw.1⟩

private lemma primeLayer_dvd_cases {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {x : ↥geTwoSubsemigroup} (hx : x ∈ (indicatorChar hp hq).primeLayer) :
    (p ∣ x.1 ∧ ¬ q ∣ x.1) ∨ (q ∣ x.1 ∧ ¬ p ∣ x.1) := by
  rw [primeLayer_indicatorChar hp hq hpq, Set.mem_ofPred_eq] at hx
  have hx0 : x.1 ≠ 0 := val_ne_zero x
  rw [hp.dvd_iff_one_le_factorization hx0, hq.dvd_iff_one_le_factorization hx0]
  omega

private lemma primeLayer_div_eq_mul_nonNull {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {x : ↥geTwoSubsemigroup} (hsum : x.1.factorization p + x.1.factorization q = 1)
    (hpd : p ∣ x.1) (hnq : ¬ q ∣ x.1) :
    x = ⟨p, hp.two_le⟩ ∨
      ∃ w ∈ (indicatorChar hp hq).nonNullSubsemigroup, x = ⟨p, hp.two_le⟩ * w := by
  by_cases hxp : x.1 = p
  · exact Or.inl (Subtype.ext hxp)
  · have hdiv_ne1 : x.1 / p ≠ 1 := fun h1 ↦
      hxp ((Nat.mul_div_cancel' hpd).symm.trans (by rw [h1, mul_one]))
    have hdiv_ne0 : x.1 / p ≠ 0 := fun h0 ↦
      val_ne_zero x ((Nat.mul_div_cancel' hpd).symm.trans (by rw [h0, mul_zero]))
    have hdiv_ge2 : 2 ≤ x.1 / p := by
      have : 0 < x.1 / p := Nat.pos_of_ne_zero hdiv_ne0
      omega
    let w : ↥geTwoSubsemigroup := ⟨x.1 / p, hdiv_ge2⟩
    have hnw : w ∉ primePairIdeal p q := by
      rw [mem_primePairIdeal_iff]
      rintro (hpw | hqw)
      · have hpf : (x.1 / p).factorization p = 0 := by
          rw [Nat.factorization_div hpd, Finsupp.tsub_apply, hp.factorization_self]
          omega
        have h1 := (hp.dvd_iff_one_le_factorization hdiv_ne0).mp hpw
        omega
      · exact hnq (dvd_trans hqw (Nat.div_dvd_of_dvd hpd))
    have hw_nn : w ∈ (indicatorChar hp hq).nonNullSubsemigroup := by
      rw [MulHom.mem_nonNullSubsemigroup_iff, indicatorChar_of_notMem hp hq hnw]
      exact one_ne_zero
    exact Or.inr ⟨w, hw_nn, Subtype.ext (Nat.mul_div_cancel' hpd).symm⟩

/-- Every element of `(indicatorChar hp hq).primeLayer` is either `p`, `q`, `p * w`, or `q * w`
for some `w ∈ (indicatorChar hp hq).nonNullSubsemigroup`. -/
theorem mem_primeLayer_iff_eq_or_mul_nonNull {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {x : ↥geTwoSubsemigroup} :
    x ∈ (indicatorChar hp hq).primeLayer ↔
      x = ⟨p, hp.two_le⟩ ∨ x = ⟨q, hq.two_le⟩ ∨
        ∃ w ∈ (indicatorChar hp hq).nonNullSubsemigroup,
          x = ⟨p, hp.two_le⟩ * w ∨ x = ⟨q, hq.two_le⟩ * w := by
  constructor
  · intro hx
    have hx_sum : x.1.factorization p + x.1.factorization q = 1 := by
      simpa only [primeLayer_indicatorChar hp hq hpq, Set.mem_ofPred_eq] using hx
    rcases primeLayer_dvd_cases hp hq hpq hx with ⟨hpd, hnq⟩ | ⟨hqd, hnp⟩
    · rcases primeLayer_div_eq_mul_nonNull hp hq hx_sum hpd hnq with hxp | ⟨w, hw, hxw⟩
      · exact Or.inl hxp
      · exact Or.inr (Or.inr ⟨w, hw, Or.inl hxw⟩)
    · have hsum' : x.1.factorization q + x.1.factorization p = 1 := by omega
      rcases primeLayer_div_eq_mul_nonNull hq hp hsum' hqd hnp with hxq | ⟨w, hw, hxw⟩
      · exact Or.inr (Or.inl hxq)
      · have hw' : w ∈ (indicatorChar hp hq).nonNullSubsemigroup := by
          simpa only [MulHom.mem_nonNullSubsemigroup_iff, indicatorChar_def, or_comm] using hw
        exact Or.inr (Or.inr ⟨w, hw', Or.inr hxw⟩)
  · rintro (rfl | rfl | ⟨w, hw, rfl | rfl⟩)
    · exact p_mem_primeLayer hp hq hpq
    · exact q_mem_primeLayer hp hq hpq
    · exact (indicatorChar hp hq).mul_right_mem_primeLayer (p_mem_primeLayer hp hq hpq) hw
    · exact (indicatorChar hp hq).mul_right_mem_primeLayer (q_mem_primeLayer hp hq hpq) hw

/-- Condition `(I)` (`MulHom.IsPrimeLayerMultiplier`) uniquely determines `ρ` on all of
`(indicatorChar hp hq).primeLayer` (including at `p` and `q`) from its values at `p * w` and
`q * w` for any `w ∈ S \ I`. -/
theorem primeLayer_values_of_isPrimeLayerMultiplier {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) {ρ : ↥(indicatorChar hp hq).primeLayer → ℂ}
    (hρ : (indicatorChar hp hq).IsPrimeLayerMultiplier ρ)
    (w : ↥(indicatorChar hp hq).nonNullSubsemigroup) {c₁ c₂ : ℂ}
    (hpw : ρ ⟨⟨p, hp.two_le⟩ * w.1,
      (indicatorChar hp hq).mul_right_mem_primeLayer (p_mem_primeLayer hp hq hpq) w.2⟩ = c₁)
    (hqw : ρ ⟨⟨q, hq.two_le⟩ * w.1,
      (indicatorChar hp hq).mul_right_mem_primeLayer (q_mem_primeLayer hp hq hpq) w.2⟩ = c₂) :
    ρ ⟨⟨p, hp.two_le⟩, p_mem_primeLayer hp hq hpq⟩ = c₁ ∧
      ρ ⟨⟨q, hq.two_le⟩, q_mem_primeLayer hp hq hpq⟩ = c₂ ∧
      ∀ x : ↥(indicatorChar hp hq).primeLayer, ρ x = if p ∣ x.1.1 then c₁ else c₂ := by
  have hw_not : w.1 ∉ primePairIdeal p q := by
    rw [← nullIdeal_indicatorChar hp hq]; exact w.2
  have hχw : indicatorChar hp hq w.1 = 1 := indicatorChar_of_notMem hp hq hw_not
  have hp_eq : ρ ⟨⟨p, hp.two_le⟩, p_mem_primeLayer hp hq hpq⟩ = c₁ := by
    have h := (hρ ⟨⟨p, hp.two_le⟩, p_mem_primeLayer hp hq hpq⟩ w w).2.1
    rw [hχw, mul_one] at h
    exact h.symm.trans hpw
  have hq_eq : ρ ⟨⟨q, hq.two_le⟩, q_mem_primeLayer hp hq hpq⟩ = c₂ := by
    have h := (hρ ⟨⟨q, hq.two_le⟩, q_mem_primeLayer hp hq hpq⟩ w w).2.1
    rw [hχw, mul_one] at h
    exact h.symm.trans hqw
  refine ⟨hp_eq, hq_eq, fun x ↦ ?_⟩
  rcases (mem_primeLayer_iff_eq_or_mul_nonNull hp hq hpq).mp x.2 with
      hxp | hxq | ⟨u, hu, hxu | hxu⟩
  · have hpx : p ∣ x.1.1 := by rw [hxp]
    have hx_sub : x = ⟨⟨p, hp.two_le⟩, p_mem_primeLayer hp hq hpq⟩ := Subtype.ext hxp
    rw [ite_eq_left hpx, hx_sub, hp_eq]
  · have hnx : ¬ p ∣ x.1.1 := by
      intro hdiv
      rw [hxq] at hdiv
      exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdiv)
    have hx_sub : x = ⟨⟨q, hq.two_le⟩, q_mem_primeLayer hp hq hpq⟩ := Subtype.ext hxq
    rw [ite_eq_right hnx, hx_sub, hq_eq]
  · have hpx : p ∣ x.1.1 := by rw [hxu]; exact dvd_mul_right p u.1
    have hu_not : u ∉ primePairIdeal p q := by
      rw [← nullIdeal_indicatorChar hp hq]; exact hu
    have hχu : indicatorChar hp hq u = 1 := indicatorChar_of_notMem hp hq hu_not
    have hx_sub : x = ⟨⟨p, hp.two_le⟩ * u,
        (indicatorChar hp hq).mul_right_mem_primeLayer (p_mem_primeLayer hp hq hpq) hu⟩ :=
      Subtype.ext hxu
    have h := (hρ ⟨⟨p, hp.two_le⟩, p_mem_primeLayer hp hq hpq⟩ ⟨u, hu⟩ ⟨u, hu⟩).2.1
    rw [hχu, mul_one] at h
    rw [ite_eq_left hpx, hx_sub, h, hp_eq]
  · have hnx : ¬ p ∣ x.1.1 := by
      intro hdiv
      rw [hxu] at hdiv
      rcases hp.dvd_mul.mp hdiv with hpq' | hpu
      · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpq')
      · apply hu
        rw [indicatorChar_of_mem hp hq ((mem_primePairIdeal_iff).mpr (Or.inl hpu))]
    have hu_not : u ∉ primePairIdeal p q := by
      rw [← nullIdeal_indicatorChar hp hq]; exact hu
    have hχu : indicatorChar hp hq u = 1 := indicatorChar_of_notMem hp hq hu_not
    have hx_sub : x = ⟨⟨q, hq.two_le⟩ * u,
        (indicatorChar hp hq).mul_right_mem_primeLayer (q_mem_primeLayer hp hq hpq) hu⟩ :=
      Subtype.ext hxu
    have h := (hρ ⟨⟨q, hq.two_le⟩, q_mem_primeLayer hp hq hpq⟩ ⟨u, hu⟩ ⟨u, hu⟩).2.1
    rw [hχu, mul_one] at h
    rw [ite_eq_right hnx, hx_sub, h, hq_eq]

/-- Every profile `ρ : ↥(indicatorChar hp hq).primeLayer → ℂ` satisfies Condition `(II)`
(`MulHom.IsNonPrimeAnnihilated`), because products of `I \ P_χ = I²` with `S \ I` stay in `I²`. -/
theorem isNonPrimeAnnihilated_of_primeLayer {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ρ : ↥(indicatorChar hp hq).primeLayer → ℂ) :
    (indicatorChar hp hq).IsNonPrimeAnnihilated ρ := by
  rw [MulHom.isNonPrimeAnnihilated_iff]
  intro x hx y _hy
  rw [nullIdeal_indicatorChar hp hq, primeLayer_indicatorChar hp hq hpq, Set.mem_sdiff,
    mem_primePairIdeal_iff_one_le_sum hp hq, Set.mem_ofPred_eq] at hx
  have hx2 : 2 ≤ x.1.factorization p + x.1.factorization q := by omega
  refine ⟨fun hxy ↦ ?_, fun hyx ↦ ?_⟩
  · rw [primeLayer_indicatorChar hp hq hpq, Set.mem_ofPred_eq] at hxy
    simp only [MulMemClass.coe_mul, Nat.factorization_mul (val_ne_zero x) (val_ne_zero y),
      Finsupp.add_apply] at hxy
    omega
  · rw [primeLayer_indicatorChar hp hq hpq, Set.mem_ofPred_eq] at hyx
    simp only [MulMemClass.coe_mul, Nat.factorization_mul (val_ne_zero y) (val_ne_zero x),
      Finsupp.add_apply] at hyx
    omega

/-- Constant prime-layer profile `ρ ≡ c` on `↥(indicatorChar hp hq).primeLayer`. -/
def constRho {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (c : ℂ) :
    ↥(indicatorChar hp hq).primeLayer → ℂ :=
  fun _ ↦ c

@[simp]
theorem constRho_apply {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (c : ℂ)
    (x : ↥(indicatorChar hp hq).primeLayer) : constRho hp hq c x = c := rfl

/-- `constRho hp hq c` is nonzero whenever `p ≠ q` and `c ≠ 0`. -/
theorem constRho_ne_zero {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {c : ℂ} (hc : c ≠ 0) : constRho hp hq c ≠ 0 := by
  intro h0
  have hp0 := congrFun h0 ⟨⟨p, hp.two_le⟩, p_mem_primeLayer hp hq hpq⟩
  exact hc hp0

/-- `constRho hp hq c` satisfies Condition `(I)` (`MulHom.IsPrimeLayerMultiplier`). -/
theorem isPrimeLayerMultiplier_constRho {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (c : ℂ) :
    (indicatorChar hp hq).IsPrimeLayerMultiplier (constRho hp hq c) := by
  rw [MulHom.isPrimeLayerMultiplier_iff]
  intro _x u v
  have hu : u.1 ∉ primePairIdeal p q := by rw [← nullIdeal_indicatorChar hp hq]; exact u.2
  have hv : v.1 ∉ primePairIdeal p q := by rw [← nullIdeal_indicatorChar hp hq]; exact v.2
  have huv : u.1 * v.1 ∉ primePairIdeal p q := fun h ↦
    ((mul_mem_primePairIdeal_iff hp hq).mp h).elim hu hv
  simp [indicatorChar_of_notMem hp hq hu, indicatorChar_of_notMem hp hq hv,
    indicatorChar_of_notMem hp hq huv]

/-- `constRho hp hq c` is even on `↥(indicatorChar hp hq).primeLayer` under `swapEquiv`. -/
theorem isEvenOnPrimeLayer_constRho {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (c : ℂ) :
    IsEvenOnPrimeLayer (indicatorChar hp hq) (swapEquiv hp hq hpq) (comp_swapEquiv hp hq hpq)
      (constRho hp hq c) := by
  rw [isEvenOnPrimeLayer_iff]
  intro _x; rfl

/-- `constRho hp hq c` satisfies Condition `(II)` (`MulHom.IsNonPrimeAnnihilated`). -/
theorem isNonPrimeAnnihilated_constRho {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (c : ℂ) : (indicatorChar hp hq).IsNonPrimeAnnihilated (constRho hp hq c) :=
  isNonPrimeAnnihilated_of_primeLayer hp hq hpq (constRho hp hq c)

/-- Odd prime-layer profile on `↥(indicatorChar hp hq).primeLayer` taking `+c` on multiples of
`p` and `-c` on multiples of `q`. -/
def oddRho {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (c : ℂ) :
    ↥(indicatorChar hp hq).primeLayer → ℂ :=
  fun x ↦ if p ∣ x.1.1 then c else -c

/-- Evaluation of `oddRho` on multiples of `p`. -/
theorem oddRho_of_dvd_left {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (c : ℂ)
    {x : ↥(indicatorChar hp hq).primeLayer} (hpx : p ∣ x.1.1) : oddRho hp hq c x = c :=
  ite_eq_left hpx

/-- Evaluation of `oddRho` on multiples of `q` in the prime layer. -/
theorem oddRho_of_dvd_right {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (c : ℂ)
    {x : ↥(indicatorChar hp hq).primeLayer} (hqx : q ∣ x.1.1) : oddRho hp hq c x = -c := by
  have hnpx : ¬ p ∣ x.1.1 := by
    rcases primeLayer_dvd_cases hp hq hpq x.2 with ⟨_, hnq⟩ | ⟨_, hnp⟩
    · exact False.elim (hnq hqx)
    · exact hnp
  exact ite_eq_right hnpx

@[simp]
theorem oddRho_p {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (c : ℂ) :
    oddRho hp hq c ⟨⟨p, hp.two_le⟩, p_mem_primeLayer hp hq hpq⟩ = c :=
  oddRho_of_dvd_left hp hq c dvd_rfl

@[simp]
theorem oddRho_q {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (c : ℂ) :
    oddRho hp hq c ⟨⟨q, hq.two_le⟩, q_mem_primeLayer hp hq hpq⟩ = -c :=
  oddRho_of_dvd_right hp hq hpq c dvd_rfl

/-- `oddRho hp hq c` is nonzero whenever `p ≠ q` and `c ≠ 0`. -/
theorem oddRho_ne_zero {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {c : ℂ} (hc : c ≠ 0) : oddRho hp hq c ≠ 0 := by
  intro h0
  have hp0 := congrFun h0 ⟨⟨p, hp.two_le⟩, p_mem_primeLayer hp hq hpq⟩
  rw [oddRho_p hp hq hpq, Pi.zero_apply] at hp0
  exact hc hp0

/-- `oddRho hp hq c` satisfies Condition `(I)` (`MulHom.IsPrimeLayerMultiplier`). -/
theorem isPrimeLayerMultiplier_oddRho {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (c : ℂ) :
    (indicatorChar hp hq).IsPrimeLayerMultiplier (oddRho hp hq c) := by
  rw [MulHom.isPrimeLayerMultiplier_iff]
  intro x u v
  have hu : u.1 ∉ primePairIdeal p q := by rw [← nullIdeal_indicatorChar hp hq]; exact u.2
  have hv : v.1 ∉ primePairIdeal p q := by rw [← nullIdeal_indicatorChar hp hq]; exact v.2
  have huv : u.1 * v.1 ∉ primePairIdeal p q := fun h ↦
    ((mul_mem_primePairIdeal_iff hp hq).mp h).elim hu hv
  have hnpu : ¬ p ∣ u.1.1 := fun h ↦ hu ((mem_primePairIdeal_iff).mpr (Or.inl h))
  have hnpv : ¬ p ∣ v.1.1 := fun h ↦ hv ((mem_primePairIdeal_iff).mpr (Or.inl h))
  have hux_dvd : p ∣ (u.1 * x.1).1 ↔ p ∣ x.1.1 := by
    simp [MulMemClass.coe_mul, hp.dvd_mul, hnpu]
  have hxv_dvd : p ∣ (x.1 * v.1).1 ↔ p ∣ x.1.1 := by
    simp [MulMemClass.coe_mul, hp.dvd_mul, hnpv]
  have huxv_dvd : p ∣ (u.1 * x.1 * v.1).1 ↔ p ∣ x.1.1 := by
    simp [MulMemClass.coe_mul, hp.dvd_mul, hnpu, hnpv]
  simp only [indicatorChar_of_notMem hp hq hu, indicatorChar_of_notMem hp hq hv,
    indicatorChar_of_notMem hp hq huv, mul_one]
  refine ⟨?_, ?_, ?_⟩ <;> dsimp only [oddRho]
  · simp only [hux_dvd]
  · simp only [hxv_dvd]
  · simp only [huxv_dvd]

/-- `oddRho hp hq c` is odd on `↥(indicatorChar hp hq).primeLayer` under `swapEquiv`. -/
theorem isOddOnPrimeLayer_oddRho {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (c : ℂ) :
    IsOddOnPrimeLayer (indicatorChar hp hq) (swapEquiv hp hq hpq) (comp_swapEquiv hp hq hpq)
      (oddRho hp hq c) := by
  rw [isOddOnPrimeLayer_iff]
  intro x
  have hs0 : ((indicatorChar hp hq).primeLayerEquiv (swapEquiv hp hq hpq)
      (comp_swapEquiv hp hq hpq) x).1.1 ≠ 0 := val_ne_zero _
  have hx0 : x.1.1 ≠ 0 := val_ne_zero x.1
  rcases primeLayer_dvd_cases hp hq hpq x.2 with ⟨hpx, hnqx⟩ | ⟨hqx, hnpx⟩
  · have hq_swap : q ∣ ((indicatorChar hp hq).primeLayerEquiv (swapEquiv hp hq hpq)
        (comp_swapEquiv hp hq hpq) x).1.1 := by
      rw [hq.dvd_iff_one_le_factorization hs0, MulHom.coe_primeLayerEquiv_apply,
        coe_swapEquiv_apply, factorization_swapNat_right hp hq hpq]
      exact (hp.dvd_iff_one_le_factorization hx0).mp hpx
    rw [oddRho_of_dvd_right hp hq hpq c hq_swap, oddRho_of_dvd_left hp hq c hpx]
  · have hp_swap : p ∣ ((indicatorChar hp hq).primeLayerEquiv (swapEquiv hp hq hpq)
        (comp_swapEquiv hp hq hpq) x).1.1 := by
      rw [hp.dvd_iff_one_le_factorization hs0, MulHom.coe_primeLayerEquiv_apply,
        coe_swapEquiv_apply, factorization_swapNat_left hp hq hpq]
      exact (hq.dvd_iff_one_le_factorization hx0).mp hqx
    rw [oddRho_of_dvd_left hp hq c hp_swap, oddRho_of_dvd_right hp hq hpq c hqx, neg_neg]

/-- `oddRho hp hq c` satisfies Condition `(II)` (`MulHom.IsNonPrimeAnnihilated`). -/
theorem isNonPrimeAnnihilated_oddRho {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (c : ℂ) : (indicatorChar hp hq).IsNonPrimeAnnihilated (oddRho hp hq c) :=
  isNonPrimeAnnihilated_of_primeLayer hp hq hpq (oddRho hp hq c)

end ProfilesAndAdditiveMaps

section AdditiveFunctions

/-- Any prime `r ∉ {p, q}` lies in `(indicatorChar hp hq).nonNullSubsemigroup`. -/
theorem mem_nonNullSubsemigroup_of_prime {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hrp : r ≠ p) (hrq : r ≠ q) :
    (⟨r, hr.two_le⟩ : ↥geTwoSubsemigroup) ∈ (indicatorChar hp hq).nonNullSubsemigroup := by
  have hnot : (⟨r, hr.two_le⟩ : ↥geTwoSubsemigroup) ∉ primePairIdeal p q := by
    rw [mem_primePairIdeal_iff]
    rintro (hpr | hqr)
    · exact hrp ((Nat.prime_dvd_prime_iff_eq hp hr).mp hpr).symm
    · exact hrq ((Nat.prime_dvd_prime_iff_eq hq hr).mp hqr).symm
  rw [MulHom.mem_nonNullSubsemigroup_iff, indicatorChar_of_notMem hp hq hnot]
  exact one_ne_zero

/-- Every prime factor of an element in `(indicatorChar hp hq).nonNullSubsemigroup` also lies in
`(indicatorChar hp hq).nonNullSubsemigroup`. -/
theorem primeFactor_mem_nonNull {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {x : ↥geTwoSubsemigroup} (hx : x ∈ (indicatorChar hp hq).nonNullSubsemigroup)
    {r : ℕ} (hr : r ∈ x.1.primeFactors) :
    (⟨r, (Nat.prime_of_mem_primeFactors hr).two_le⟩ : ↥geTwoSubsemigroup) ∈
      (indicatorChar hp hq).nonNullSubsemigroup := by
  have hrp : r ≠ p := by
    rintro rfl
    apply hx
    rw [indicatorChar_of_mem hp hq ((mem_primePairIdeal_iff).mpr
      (Or.inl (Nat.dvd_of_mem_primeFactors hr)))]
  have hrq : r ≠ q := by
    rintro rfl
    apply hx
    rw [indicatorChar_of_mem hp hq ((mem_primePairIdeal_iff).mpr
      (Or.inr (Nat.dvd_of_mem_primeFactors hr)))]
  exact mem_nonNullSubsemigroup_of_prime hp hq (Nat.prime_of_mem_primeFactors hr) hrp hrq

/-- `swapEquiv` restricts to the identity on `(indicatorChar hp hq).nonNullSubsemigroup`. -/
theorem nonNullEquiv_eq_self {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (u : ↥(indicatorChar hp hq).nonNullSubsemigroup) :
    (indicatorChar hp hq).nonNullEquiv (swapEquiv hp hq hpq) (comp_swapEquiv hp hq hpq) u = u := by
  apply Subtype.ext
  apply Subtype.ext
  rw [MulHom.coe_nonNullEquiv_apply, coe_swapEquiv_apply]
  have hu : u.1 ∉ primePairIdeal p q := by rw [← nullIdeal_indicatorChar hp hq]; exact u.2
  rw [mem_primePairIdeal_iff, not_or] at hu
  exact swapNat_eq_self_of_not_dvd hu.1 hu.2

private noncomputable def primeExtend {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (A : ↥(indicatorChar hp hq).nonNullSubsemigroup → ℂ) (r : ℕ) : ℂ :=
  by
    classical
    exact if hr : r.Prime ∧ r ≠ p ∧ r ≠ q then
      A ⟨⟨r, hr.1.two_le⟩, mem_nonNullSubsemigroup_of_prime hp hq hr.1 hr.2.1 hr.2.2⟩
    else 0

private lemma primeExtend_eq_of_mem {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (A : ↥(indicatorChar hp hq).nonNullSubsemigroup → ℂ)
    {x : ↥geTwoSubsemigroup} (hx : x ∈ (indicatorChar hp hq).nonNullSubsemigroup)
    {r : ℕ} (hr : r ∈ x.1.primeFactors) :
    primeExtend hp hq A r =
      A ⟨⟨r, (Nat.prime_of_mem_primeFactors hr).two_le⟩, primeFactor_mem_nonNull hp hq hx hr⟩ := by
  classical
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hx_not : x ∉ primePairIdeal p q := by rw [← nullIdeal_indicatorChar hp hq]; exact hx
  rw [mem_primePairIdeal_iff, not_or] at hx_not
  have hrp : r ≠ p := fun h ↦ hx_not.1 (h ▸ Nat.dvd_of_mem_primeFactors hr)
  have hrq : r ≠ q := fun h ↦ hx_not.2 (h ▸ Nat.dvd_of_mem_primeFactors hr)
  exact dite_eq_left ⟨hr_prime, hrp, hrq⟩

private lemma apply_eq_sum_primeExtend_aux {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {A : ↥(indicatorChar hp hq).nonNullSubsemigroup → ℂ} (hA : IsAdditive A) :
    ∀ n : ℕ, ∀ x : ↥(indicatorChar hp hq).nonNullSubsemigroup, x.1.1 = n →
      A x = ∑ r ∈ x.1.1.primeFactors, (x.1.1.factorization r : ℂ) * primeExtend hp hq A r := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hxn
    subst hxn
    have hx2 : 2 ≤ x.1.1 := x.1.2
    let r := x.1.1.minFac
    have hr_prime : r.Prime := Nat.minFac_prime (by omega)
    have hr_dvd : r ∣ x.1.1 := x.1.1.minFac_dvd
    have hr_mem : r ∈ x.1.1.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd, by omega⟩
    have hr_nn := primeFactor_mem_nonNull hp hq x.2 hr_mem
    by_cases hxr : x.1.1 = r
    · have hpf : x.1.1.primeFactors = {r} := by rw [hxr]; exact hr_prime.primeFactors
      rw [hpf, Finset.sum_singleton, hxr, hr_prime.factorization_self, Nat.cast_one, one_mul,
        primeExtend_eq_of_mem hp hq A x.2 hr_mem]
      congr 1; exact Subtype.ext (Subtype.ext hxr)
    · have hm_lt : x.1.1 / r < x.1.1 := Nat.div_lt_self (by omega) hr_prime.one_lt
      have hm_ne1 : x.1.1 / r ≠ 1 := fun h1 ↦
        hxr ((Nat.mul_div_cancel' hr_dvd).symm.trans (by rw [h1, mul_one]))
      have hm_ne0 : x.1.1 / r ≠ 0 := fun h0 ↦
        val_ne_zero x.1 ((Nat.mul_div_cancel' hr_dvd).symm.trans (by rw [h0, mul_zero]))
      have hm_ge2 : 2 ≤ x.1.1 / r := by
        have : 0 < x.1.1 / r := Nat.pos_of_ne_zero hm_ne0
        omega
      let m_sub : ↥geTwoSubsemigroup := ⟨x.1.1 / r, hm_ge2⟩
      have hx_not : x.1 ∉ primePairIdeal p q := by
        rw [← nullIdeal_indicatorChar hp hq]; exact x.2
      rw [mem_primePairIdeal_iff, not_or] at hx_not
      have hm_not : m_sub ∉ primePairIdeal p q := by
        rw [mem_primePairIdeal_iff, not_or]
        exact ⟨fun h ↦ hx_not.1 (dvd_trans h (Nat.div_dvd_of_dvd hr_dvd)),
          fun h ↦ hx_not.2 (dvd_trans h (Nat.div_dvd_of_dvd hr_dvd))⟩
      have hm_nn : m_sub ∈ (indicatorChar hp hq).nonNullSubsemigroup := by
        rw [MulHom.mem_nonNullSubsemigroup_iff, indicatorChar_of_notMem hp hq hm_not]
        exact one_ne_zero
      let r_elem : ↥(indicatorChar hp hq).nonNullSubsemigroup := ⟨⟨r, hr_prime.two_le⟩, hr_nn⟩
      let m_elem : ↥(indicatorChar hp hq).nonNullSubsemigroup := ⟨m_sub, hm_nn⟩
      have hmul_elem : x = r_elem * m_elem :=
        Subtype.ext (Subtype.ext (Nat.mul_div_cancel' hr_dvd).symm)
      have hAx : A x = A r_elem + A m_elem := by rw [hmul_elem, hA r_elem m_elem]
      have hAm := ih (x.1.1 / r) hm_lt m_elem rfl
      have hm_sub_pf : m_sub.1.primeFactors ⊆ x.1.1.primeFactors := by
        intro s hs
        exact Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors hs, dvd_trans (Nat.dvd_of_mem_primeFactors hs)
            (Nat.div_dvd_of_dvd hr_dvd), by omega⟩
      have hfac : x.1.1.factorization = Finsupp.single r 1 + m_sub.1.factorization := by
        calc x.1.1.factorization
            = (r * m_sub.1).factorization := by rw [Nat.mul_div_cancel' hr_dvd]
          _ = r.factorization + m_sub.1.factorization :=
            Nat.factorization_mul hr_prime.ne_zero hm_ne0
          _ = Finsupp.single r 1 + m_sub.1.factorization := by rw [hr_prime.factorization]
      have hsum_single :
          ∑ s ∈ x.1.1.primeFactors,
              ((Finsupp.single r 1 s : ℕ) : ℂ) * primeExtend hp hq A s =
            primeExtend hp hq A r := by
        rw [Finset.sum_eq_single r]
        · simp
        · intro s _ hsr; simp [hsr.symm]
        · intro hnot; exact absurd hr_mem hnot
      have hsum_m :
          ∑ s ∈ x.1.1.primeFactors, (m_sub.1.factorization s : ℂ) * primeExtend hp hq A s =
            ∑ s ∈ m_sub.1.primeFactors, (m_sub.1.factorization s : ℂ) * primeExtend hp hq A s := by
        refine (Finset.sum_subset hm_sub_pf fun s _ hs_not ↦ ?_).symm
        have h0 : m_sub.1.factorization s = 0 :=
          Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hs_not)
        simp [h0]
      rw [hAx, hAm, ← primeExtend_eq_of_mem hp hq A x.2 hr_mem, ← hsum_single, ← hsum_m,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hfac, Finsupp.add_apply, Nat.cast_add, add_mul]

/-- Prime-factorization representation of additive functions on `S \ I`:
`A x = ∑ r ∈ x.1.1.primeFactors, (x.1.1.factorization r : ℂ) * A r`. -/
theorem apply_eq_sum_factorization {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {A : ↥(indicatorChar hp hq).nonNullSubsemigroup → ℂ} (hA : IsAdditive A)
    (x : ↥(indicatorChar hp hq).nonNullSubsemigroup) :
    A x = ∑ r : x.1.1.primeFactors,
      (x.1.1.factorization r.1 : ℂ) *
        A ⟨⟨r.1, (Nat.prime_of_mem_primeFactors r.2).two_le⟩,
          primeFactor_mem_nonNull hp hq x.2 r.2⟩ := by
  rw [apply_eq_sum_primeExtend_aux hp hq hA x.1.1 x rfl,
    ← Finset.sum_coe_sort x.1.1.primeFactors
      (fun r ↦ (x.1.1.factorization r : ℂ) * primeExtend hp hq A r)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [primeExtend_eq_of_mem hp hq A x.2 r.2]

/-- Every prime-factorization weighted sum `x ↦ ∑ r ∈ x.primeFactors, x.factorization r * c r`
defines an additive function on `(indicatorChar hp hq).nonNullSubsemigroup`. -/
theorem isAdditive_sum_factorization {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (c : ℕ → ℂ) :
    IsAdditive (fun x : ↥(indicatorChar hp hq).nonNullSubsemigroup ↦
      ∑ r ∈ x.1.1.primeFactors, (x.1.1.factorization r : ℂ) * c r) := by
  rw [isAdditive_iff]
  intro x y
  have hx0 : x.1.1 ≠ 0 := val_ne_zero x.1
  have hy0 : y.1.1 ≠ 0 := val_ne_zero y.1
  have hpf : (x * y).1.1.primeFactors = x.1.1.primeFactors ∪ y.1.1.primeFactors := by
    change (x.1.1 * y.1.1).primeFactors = _
    exact Nat.primeFactors_mul hx0 hy0
  have hsub_x : x.1.1.primeFactors ⊆ (x * y).1.1.primeFactors := by
    rw [hpf]; exact Finset.subset_union_left
  have hsub_y : y.1.1.primeFactors ⊆ (x * y).1.1.primeFactors := by
    rw [hpf]; exact Finset.subset_union_right
  have hsum_x :
      ∑ r ∈ (x * y).1.1.primeFactors, (x.1.1.factorization r : ℂ) * c r =
        ∑ r ∈ x.1.1.primeFactors, (x.1.1.factorization r : ℂ) * c r := by
    refine (Finset.sum_subset hsub_x fun r _ hr_not ↦ ?_).symm
    have h0 : x.1.1.factorization r = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hr_not)
    simp [h0]
  have hsum_y :
      ∑ r ∈ (x * y).1.1.primeFactors, (y.1.1.factorization r : ℂ) * c r =
        ∑ r ∈ y.1.1.primeFactors, (y.1.1.factorization r : ℂ) * c r := by
    refine (Finset.sum_subset hsub_y fun r _ hr_not ↦ ?_).symm
    have h0 : y.1.1.factorization r = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hr_not)
    simp [h0]
  rw [← hsum_x, ← hsum_y, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  change (((x.1.1 * y.1.1).factorization r : ℕ) : ℂ) * c r = _
  rw [Nat.factorization_mul hx0 hy0, Finsupp.add_apply, Nat.cast_add, add_mul]

/-- An arbitrary function `A : ↥(indicatorChar hp hq).nonNullSubsemigroup → ℂ` is additive if
and only if it has the prime-factorization form `∑ r ∈ x.primeFactors, x.factorization r * c r`. -/
theorem isAdditive_on_nonNull_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (A : ↥(indicatorChar hp hq).nonNullSubsemigroup → ℂ) :
    IsAdditive A ↔ ∃ c : ℕ → ℂ, ∀ x : ↥(indicatorChar hp hq).nonNullSubsemigroup,
      A x = ∑ r ∈ x.1.1.primeFactors, (x.1.1.factorization r : ℂ) * c r := by
  constructor
  · intro hA
    refine ⟨primeExtend hp hq A, fun x ↦ ?_⟩
    rw [apply_eq_sum_factorization hp hq hA x,
      ← Finset.sum_coe_sort x.1.1.primeFactors
        (fun r ↦ (x.1.1.factorization r : ℂ) * primeExtend hp hq A r)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [primeExtend_eq_of_mem hp hq A x.2 r.2]
  · rintro ⟨c, hc⟩
    rw [show A = fun x : ↥(indicatorChar hp hq).nonNullSubsemigroup ↦
        ∑ r ∈ x.1.1.primeFactors, (x.1.1.factorization r : ℂ) * c r from funext hc]
    exact isAdditive_sum_factorization hp hq c

/-- Every additive function on `(indicatorChar hp hq).nonNullSubsemigroup` is `swapEquiv`-even. -/
theorem isEvenOnNonNull_of_isAdditive {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {A : ↥(indicatorChar hp hq).nonNullSubsemigroup → ℂ} (hA : IsAdditive A) :
    IsEvenOnNonNull (indicatorChar hp hq) (swapEquiv hp hq hpq) (comp_swapEquiv hp hq hpq) A := by
  rw [isEvenOnNonNull_iff]
  intro u
  have h1 := apply_eq_sum_factorization hp hq hA
    ((indicatorChar hp hq).nonNullEquiv (swapEquiv hp hq hpq) (comp_swapEquiv hp hq hpq) u)
  have h2 := apply_eq_sum_factorization hp hq hA u
  have heq : (indicatorChar hp hq).nonNullEquiv (swapEquiv hp hq hpq)
      (comp_swapEquiv hp hq hpq) u = u := nonNullEquiv_eq_self hp hq hpq u
  calc A ((indicatorChar hp hq).nonNullEquiv (swapEquiv hp hq hpq)
          (comp_swapEquiv hp hq hpq) u)
      = A u := by rw [heq]
    _ = ∑ r : u.1.1.primeFactors, (u.1.1.factorization r.1 : ℂ) *
          A ⟨⟨r.1, (Nat.prime_of_mem_primeFactors r.2).two_le⟩,
            primeFactor_mem_nonNull hp hq u.2 r.2⟩ := h2
    _ = A u := h2.symm

/-- Explicit additive function `x ↦ x.factorization r` on
`(indicatorChar hp hq).nonNullSubsemigroup` indexed by a prime `r`. -/
def exampleAdditive {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (r : ℕ) :
    ↥(indicatorChar hp hq).nonNullSubsemigroup → ℂ :=
  fun x ↦ (x.1.1.factorization r : ℂ)

@[simp]
theorem exampleAdditive_apply {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (r : ℕ)
    (x : ↥(indicatorChar hp hq).nonNullSubsemigroup) :
    exampleAdditive hp hq r x = (x.1.1.factorization r : ℂ) := rfl

/-- `exampleAdditive hp hq r` is additive on `(indicatorChar hp hq).nonNullSubsemigroup`. -/
theorem isAdditive_exampleAdditive {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (r : ℕ) :
    IsAdditive (exampleAdditive hp hq r) := by
  rw [isAdditive_iff]
  intro x y
  simp only [exampleAdditive_apply]
  change (((x.1.1 * y.1.1).factorization r : ℕ) : ℂ) =
    (x.1.1.factorization r : ℂ) + (y.1.1.factorization r : ℂ)
  rw [Nat.factorization_mul (val_ne_zero x.1) (val_ne_zero y.1), Finsupp.add_apply, Nat.cast_add]

/-- `exampleAdditive hp hq r` is nonzero whenever `r` is a prime distinct from `p` and `q`. -/
theorem exampleAdditive_ne_zero {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hrp : r ≠ p) (hrq : r ≠ q) : exampleAdditive hp hq r ≠ 0 := by
  intro h0
  have hr_nn := mem_nonNullSubsemigroup_of_prime hp hq hr hrp hrq
  have hval := congrFun h0 ⟨⟨r, hr.two_le⟩, hr_nn⟩
  simp [hr.factorization_self] at hval

end AdditiveFunctions

end PrimeSwapExample

end Papers.arxiv_2210_06181

end
