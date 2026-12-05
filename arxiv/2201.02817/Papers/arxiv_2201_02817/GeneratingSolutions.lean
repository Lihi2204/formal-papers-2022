module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Bovdi, V. P. Shchedryk, "Generating
   solutions of a linear equation and structure of elements of the Zelisko group II",
   arXiv:2201.02817, https://arxiv.org/abs/2201.02817. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_02817.Defs
public import Papers.arxiv_2201_02817.DeterminantSymmetry

import Mathlib.RingTheory.Int.Basic

/-!
# Multiplicativity of Generating Solutions and Coherent Annihilator Generators

This module formalizes Section 2, Part A (Lemma 1, Equations (2) and (3), Lemma 2, Corollary 1,
and Example 2) of V. A. Bovdi and V. P. Shchedryk (`arXiv:2201.02817v1`, lines 135–318), including
compiling counterexamples and sharp repairs for the uninverted unit in Equation (3) / Lemma 2 /
Corollary 1 and the omitted residue class in Example 2.

## Main declarations

- `eq1_generatingSolution_mul_eq`, `lemma1_isGeneratingSolution_mul`: Lemma 1, proving that the
  product of generating solutions of $\overline{c}_1 x = \overline{c}_2$ and
  $\overline{c}_2 x = \overline{c}_3$ in $R / (m)$ is a generating solution of
  $\overline{c}_1 x = \overline{c}_3$.
- `mul_telescopingWeight_eq`, `isGeneratingSolution_telescopingWeight`: Equation (2), connecting
  iterated products of step generating solutions directly to `telescopingWeight`.
- `counterexample_lemma2_corollary1_uninverted_unit`: genuine counterexample in
  $\mathbb{Z} / 25\mathbb{Z}$ demonstrating that setting $\overline{\alpha}_i =
  \overline{\alpha}_{c_i} \overline{e}_i$ (with $\overline{e}_i$ uninverted) falsifies both
  Lemma 2 and Corollary 1 for every choice of Eq. (1) units and generating solution.
- `lemma2_eq1_isGeneratingSolution_annihilator`, `corollary1_eq1_mul_annihilator`,
  `lemma2_exists_coherent_annihilators`, `exists_coherent_annihilators_of_chain`: sharp repair of
  Equation (3), Lemma 2, and Corollary 1 (setting $\overline{\alpha}_i =
  \overline{\alpha}_{c_i} \overline{e}_i^{-1}$) both for a pair of elements and coherently along
  any finite divisibility chain.
- `counterexample_example2_annihilator_omission`, `example2_zmod144`,
  `example2_zmod144_annihilator8_and_solutions18`: formal verification of Example 2 in `ZMod 144`.

All theorems are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2201_02817

public section

/-! ### Lemma 1 and Equation (2): Products and Chains of Generating Solutions -/

section Lemma1AndEq2

/-- Explicit unit-cancellation identity for products of Eq. (1) generating solutions in any
commutative ring:
$(d_{21} e_2 e_1^{-1})(d_{32} e_3 e_2^{-1}) = (d_{21} d_{32}) e_3 e_1^{-1}$. -/
theorem eq1_generatingSolution_mul_eq {S : Type*} [CommRing S] (d₂₁ d₃₂ : S) (e₁ e₂ e₃ : Sˣ) :
    (d₂₁ * (e₂ : S) * (↑e₁⁻¹ : S)) * (d₃₂ * (e₃ : S) * (↑e₂⁻¹ : S)) =
      (d₂₁ * d₃₂) * (e₃ : S) * (↑e₁⁻¹ : S) := by
  calc
    (d₂₁ * (e₂ : S) * (↑e₁⁻¹ : S)) * (d₃₂ * (e₃ : S) * (↑e₂⁻¹ : S))
        = (d₂₁ * d₃₂) * (e₃ : S) * (↑e₁⁻¹ : S) * ((e₂ : S) * (↑e₂⁻¹ : S)) := by ring
    _ = (d₂₁ * d₃₂) * (e₃ : S) * (↑e₁⁻¹ : S) := by rw [Units.mul_inv, mul_one]

/-- **Lemma 1**: Over a Bézout domain $R$ of almost stable range one modulo a nonzero principal
ideal $(m)$, if $\gamma_{21}$ is a generating solution of $c_1 x = c_2$ and $\gamma_{32}$ is a
generating solution of $c_2 x = c_3$, then $\gamma_{21} \gamma_{32}$ is a generating solution of
$c_1 x = c_3$. -/
theorem lemma1_isGeneratingSolution_mul {R : Type*} [CommRing R] [IsDomain R] [IsBezout R]
    [Ring.HasAlmostStableRangeOne R] {m : R} (hm0 : m ≠ 0)
    {c₁ c₂ c₃ γ₂₁ γ₃₂ : R ⧸ Ideal.span {m}}
    (hγ₂₁ : IsGeneratingSolution c₁ c₂ γ₂₁)
    (hγ₃₂ : IsGeneratingSolution c₂ c₃ γ₃₂) :
    IsGeneratingSolution c₁ c₃ (γ₂₁ * γ₃₂) := by
  let q := Ideal.Quotient.mk (Ideal.span {m})
  obtain ⟨c₁₀, rfl⟩ := Ideal.Quotient.mk_surjective c₁
  obtain ⟨c₂₀, rfl⟩ := Ideal.Quotient.mk_surjective c₂
  obtain ⟨c₃₀, rfl⟩ := Ideal.Quotient.mk_surjective c₃
  obtain ⟨μ₁, e₁, hspan₁, _, _, hc₁⟩ := exists_eq_gcd_mul_isUnit_quotient hm0 c₁₀
  obtain ⟨μ₂, e₂, hspan₂, _, _, hc₂⟩ := exists_eq_gcd_mul_isUnit_quotient hm0 c₂₀
  obtain ⟨μ₃, e₃, hspan₃, _, _, hc₃⟩ := exists_eq_gcd_mul_isUnit_quotient hm0 c₃₀
  obtain ⟨d₂₁, hd₂₁⟩ :=
    dvd_gcd_of_dvd_quotient hspan₁ hspan₂ ⟨γ₂₁, hγ₂₁.mul_eq.symm⟩
  obtain ⟨d₃₂, hd₃₂⟩ :=
    dvd_gcd_of_dvd_quotient hspan₂ hspan₃ ⟨γ₃₂, hγ₃₂.mul_eq.symm⟩
  have hd₃₁ : μ₃ = μ₁ * (d₂₁ * d₃₂) := by rw [hd₃₂, hd₂₁, mul_assoc]
  have hψ₂₁ := eq1_isGeneratingSolution hm0 hspan₁ hspan₂ hc₁ hc₂ hd₂₁
  have hψ₃₂ := eq1_isGeneratingSolution hm0 hspan₂ hspan₃ hc₂ hc₃ hd₃₂
  have hψ₃₁ := eq1_isGeneratingSolution hm0 hspan₁ hspan₃ hc₁ hc₃ hd₃₁
  have hψ_prod :
      (q d₂₁ * (e₂ : R ⧸ Ideal.span {m}) * (↑e₁⁻¹ : R ⧸ Ideal.span {m})) *
        (q d₃₂ * (e₃ : R ⧸ Ideal.span {m}) * (↑e₂⁻¹ : R ⧸ Ideal.span {m})) =
      q (d₂₁ * d₃₂) * (e₃ : R ⧸ Ideal.span {m}) * (↑e₁⁻¹ : R ⧸ Ideal.span {m}) := by
    rw [map_mul]
    exact eq1_generatingSolution_mul_eq (q d₂₁) (q d₃₂) e₁ e₂ e₃
  have hmul_eq : q c₁₀ * (γ₂₁ * γ₃₂) = q c₃₀ := by
    rw [← mul_assoc, hγ₂₁.mul_eq, hγ₃₂.mul_eq]
  have hdvd :
      γ₂₁ * γ₃₂ ∣
        q (d₂₁ * d₃₂) * (e₃ : R ⧸ Ideal.span {m}) * (↑e₁⁻¹ : R ⧸ Ideal.span {m}) := by
    rw [← hψ_prod]
    exact mul_dvd_mul (hγ₂₁.dvd_of_eq hψ₂₁.mul_eq) (hγ₃₂.dvd_of_eq hψ₃₂.mul_eq)
  exact hψ₃₁.of_dvd_and_eq hmul_eq hdvd

/-- Telescoping linear-equation identity over any commutative ring: if $\varphi_r \delta_r =
\varphi_{r+1}$ for all $q \le r < p$ and $q \le p$, then $\varphi_q \cdot
\mathrm{telescopingWeight}(\delta, p, q) = \varphi_p$. -/
theorem mul_telescopingWeight_eq {S : Type*} [CommRing S] (φ δ : ℕ → S) {q p : ℕ} (hqp : q ≤ p)
    (hδ : ∀ r, q ≤ r → r < p → φ r * δ r = φ (r + 1)) :
    φ q * telescopingWeight δ p q = φ p := by
  induction p, hqp using Nat.le_induction with
  | base => rw [telescopingWeight_self, mul_one]
  | succ p hqp ih =>
    rw [telescopingWeight_succ_left δ hqp, ← mul_assoc,
      ih (fun r hqr hrp ↦ hδ r hqr (Nat.lt_succ_of_lt hrp)),
      hδ p hqp (Nat.lt_succ_self p)]

/-- **Equation (2)**: Over a Bézout domain $R$ of almost stable range one modulo $(m)$ ($m \neq 0$),
if $\delta_r$ is a generating solution of $\varphi_r x = \varphi_{r+1}$ for each step $q \le r < p$
with $q \le p$, then `telescopingWeight δ p q` is a generating solution of
$\varphi_q x = \varphi_p$. -/
theorem isGeneratingSolution_telescopingWeight {R : Type*} [CommRing R] [IsDomain R] [IsBezout R]
    [Ring.HasAlmostStableRangeOne R] {m : R} (hm0 : m ≠ 0)
    (φ δ : ℕ → R ⧸ Ideal.span {m}) {q p : ℕ} (hqp : q ≤ p)
    (hδ : ∀ r, q ≤ r → r < p → IsGeneratingSolution (φ r) (φ (r + 1)) (δ r)) :
    IsGeneratingSolution (φ q) (φ p) (telescopingWeight δ p q) := by
  induction p, hqp using Nat.le_induction with
  | base =>
    rw [telescopingWeight_self]
    exact isGeneratingSolution_self_one (φ q)
  | succ p hqp ih =>
    rw [telescopingWeight_succ_left δ hqp]
    exact lemma1_isGeneratingSolution_mul hm0
      (ih (fun r hqr hrp ↦ hδ r hqr (Nat.lt_succ_of_lt hrp)))
      (hδ p hqp (Nat.lt_succ_self p))

end Lemma1AndEq2

/-! ### Equation (3), Lemma 2, and Corollary 1: Annihilator Duality -/

section Lemma2AndCorollary1

/-- Counterexample in $\mathbb{Z} / 25\mathbb{Z}$ (`R = ℤ`, `m = 25`, `c₁ = q 5`, `c₂ = q 10`) to
the uninverted unit formula $\overline{\alpha}_i = \overline{\alpha}_{c_i} \overline{e}_i$:
here $\mu_{c_1} = (5, 25) = 5$, $\mu_{c_2} = (10, 25) = 5$, and
$\alpha_{c_1} = \alpha_{c_2} = 25 / 5 = 5$, Eq. (1) decompositions and generating solutions exist,
yet for **every** choice of units $e_1, e_2$ with $c_1 = \overline{5} e_1$ and
$c_2 = \overline{5} e_2$ and **every** generating solution $\gamma$ of $c_1 x = c_2$, setting
$\alpha_1 = \overline{5} e_1$ and $\alpha_2 = \overline{5} e_2$ yields $\alpha_2 \gamma \neq
\alpha_1$ and hence $\neg \mathrm{IsGeneratingSolution}(\alpha_2, \alpha_1, \gamma)$. -/
theorem counterexample_lemma2_corollary1_uninverted_unit :
    let q := Ideal.Quotient.mk (Ideal.span {(25 : ℤ)})
    let c₁ := q 5
    let c₂ := q 10
    (25 : ℤ) ≠ 0 ∧
      ¬ IsUnit (25 : ℤ) ∧
      c₁ ≠ 0 ∧
      c₂ ≠ 0 ∧
      c₁ ∣ c₂ ∧
      Ideal.span {(5 : ℤ)} = Ideal.span {(5 : ℤ), 25} ∧
      Ideal.span {(5 : ℤ)} = Ideal.span {(10 : ℤ), 25} ∧
      (∃ (e₁ e₂ : (ℤ ⧸ Ideal.span {(25 : ℤ)})ˣ) (γ : ℤ ⧸ Ideal.span {(25 : ℤ)}),
        c₁ = q 5 * (e₁ : ℤ ⧸ Ideal.span {(25 : ℤ)}) ∧
          c₂ = q 5 * (e₂ : ℤ ⧸ Ideal.span {(25 : ℤ)}) ∧
          IsGeneratingSolution c₁ c₂ γ) ∧
      ∀ (e₁ e₂ : (ℤ ⧸ Ideal.span {(25 : ℤ)})ˣ) (γ : ℤ ⧸ Ideal.span {(25 : ℤ)}),
        c₁ = q 5 * (e₁ : ℤ ⧸ Ideal.span {(25 : ℤ)}) →
        c₂ = q 5 * (e₂ : ℤ ⧸ Ideal.span {(25 : ℤ)}) →
        IsGeneratingSolution c₁ c₂ γ →
        (q 5 * (e₂ : ℤ ⧸ Ideal.span {(25 : ℤ)})) * γ ≠
            q 5 * (e₁ : ℤ ⧸ Ideal.span {(25 : ℤ)}) ∧
          ¬ IsGeneratingSolution
            (q 5 * (e₂ : ℤ ⧸ Ideal.span {(25 : ℤ)}))
            (q 5 * (e₁ : ℤ ⧸ Ideal.span {(25 : ℤ)})) γ := by
  intro q c₁ c₂
  have hm0 : (25 : ℤ) ≠ 0 := by decide
  have hm_unit : ¬ IsUnit (25 : ℤ) := by
    intro hu
    rcases Int.isUnit_iff.mp hu with h | h <;> omega
  have hc₁0 : c₁ ≠ 0 := by
    intro h0
    have hmem : (5 : ℤ) ∈ Ideal.span {(25 : ℤ)} := (Ideal.Quotient.eq_zero_iff_mem).mp h0
    rcases Ideal.mem_span_singleton.mp hmem with ⟨k, hk⟩
    omega
  have hc₂0 : c₂ ≠ 0 := by
    intro h0
    have hmem : (10 : ℤ) ∈ Ideal.span {(25 : ℤ)} := (Ideal.Quotient.eq_zero_iff_mem).mp h0
    rcases Ideal.mem_span_singleton.mp hmem with ⟨k, hk⟩
    omega
  have hc₁₂ : c₁ ∣ c₂ := ⟨q 2, by change q 10 = q 5 * q 2; rw [← map_mul]; rfl⟩
  have hspan₁ : Ideal.span {(5 : ℤ)} = Ideal.span {(5 : ℤ), 25} := by
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_pair]
      exact ⟨1, 0, by ring⟩
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Ideal.mem_span_singleton_self 5, Ideal.mem_span_singleton.mpr ⟨5, by ring⟩⟩
  have hspan₂ : Ideal.span {(5 : ℤ)} = Ideal.span {(10 : ℤ), 25} := by
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_pair]
      exact ⟨-2, 1, by ring⟩
    · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Ideal.mem_span_singleton.mpr ⟨2, by ring⟩,
        Ideal.mem_span_singleton.mpr ⟨5, by ring⟩⟩
  refine ⟨hm0, hm_unit, hc₁0, hc₂0, hc₁₂, hspan₁, hspan₂, ?_, ?_⟩
  · let e₂₀ : (ℤ ⧸ Ideal.span {(25 : ℤ)})ˣ :=
      Units.mkOfMulEqOne (q 2) (q 13) (by
        rw [← map_mul, ← map_one q, Ideal.Quotient.eq]
        exact Ideal.mem_span_singleton.mpr ⟨1, by ring⟩)
    have hc₁_eq : c₁ = q 5 * ((1 : (ℤ ⧸ Ideal.span {(25 : ℤ)})ˣ) :
        ℤ ⧸ Ideal.span {(25 : ℤ)}) := by
      simp [c₁]
    have hc₂_eq : c₂ = q 5 * (e₂₀ : ℤ ⧸ Ideal.span {(25 : ℤ)}) := by
      change q 10 = q 5 * q 2
      rw [← map_mul]; rfl
    refine ⟨1, e₂₀, q 1 * (e₂₀ : ℤ ⧸ Ideal.span {(25 : ℤ)}) * ↑(1 :
      (ℤ ⧸ Ideal.span {(25 : ℤ)})ˣ)⁻¹, hc₁_eq, hc₂_eq, ?_⟩
    exact eq1_isGeneratingSolution hm0 hspan₁ hspan₂ hc₁_eq hc₂_eq (mul_one (5 : ℤ)).symm
  · intro e₁ e₂ γ he₁ he₂ hγ
    have hne :
        (q 5 * (e₂ : ℤ ⧸ Ideal.span {(25 : ℤ)})) * γ ≠
          q 5 * (e₁ : ℤ ⧸ Ideal.span {(25 : ℤ)}) := by
      rw [← he₂, ← he₁]
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective γ
      have h1 : q (5 * g) = q 10 := by
        rw [map_mul]
        exact hγ.mul_eq
      rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h1) with ⟨k₁, hk₁⟩
      intro h2
      have h2' : q (10 * g) = q 5 := by
        rw [map_mul]
        exact h2
      rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h2') with ⟨k₂, hk₂⟩
      omega
    exact ⟨hne, fun hgen ↦ hne hgen.mul_eq⟩

/-- **Sharp repair of Lemma 2 (Eq. (1) / Eq. (3) form)**: over an integral domain $R$ modulo
$(m)$ ($m \neq 0$), if $(\mu_1) = (c_1, m)$, $(\mu_2) = (c_2, m)$, $\mu_1 \alpha_{0,1} = m$,
$\mu_2 \alpha_{0,2} = m$, $\mu_2 = \mu_1 d$, and $e_1, e_2 \in (R / (m))^\times$, then setting
$\alpha_1 = \overline{\alpha}_{0,1} e_1^{-1}$, $\alpha_2 = \overline{\alpha}_{0,2} e_2^{-1}$, and
$\gamma = \overline{d} e_2 e_1^{-1}$ gives
$\mathrm{Ann}(\overline{c}_1) = \langle \alpha_1 \rangle$,
$\mathrm{Ann}(\overline{c}_2) = \langle \alpha_2 \rangle$, and that $\gamma$ is a generating
solution of $\alpha_2 x = \alpha_1$. -/
theorem lemma2_eq1_isGeneratingSolution_annihilator {R : Type*} [CommRing R] [IsDomain R]
    {m : R} (hm0 : m ≠ 0) {c₁ c₂ μ₁ μ₂ α₀₁ α₀₂ d : R}
    (hspan₁ : Ideal.span {μ₁} = Ideal.span {c₁, m})
    (hspan₂ : Ideal.span {μ₂} = Ideal.span {c₂, m})
    (hα₁ : μ₁ * α₀₁ = m) (hα₂ : μ₂ * α₀₂ = m) (hd : μ₂ = μ₁ * d)
    (e₁ e₂ : (R ⧸ Ideal.span {m})ˣ) :
    let q := Ideal.Quotient.mk (Ideal.span {m})
    let α₁ := q α₀₁ * (↑e₁⁻¹ : R ⧸ Ideal.span {m})
    let α₂ := q α₀₂ * (↑e₂⁻¹ : R ⧸ Ideal.span {m})
    let γ := q d * (e₂ : R ⧸ Ideal.span {m}) * (↑e₁⁻¹ : R ⧸ Ideal.span {m})
    (⊥ : Ideal (R ⧸ Ideal.span {m})).colon {q c₁} = Ideal.span {α₁} ∧
      (⊥ : Ideal (R ⧸ Ideal.span {m})).colon {q c₂} = Ideal.span {α₂} ∧
      IsGeneratingSolution α₂ α₁ γ := by
  intro q α₁ α₂ γ
  have hann₁ := annihilator_ideal_of_eq_gcd_mul_isUnit hm0 hspan₁ hα₁ e₁⁻¹
  have hann₂ := annihilator_ideal_of_eq_gcd_mul_isUnit hm0 hspan₂ hα₂ e₂⁻¹
  refine ⟨hann₁, hann₂, ?_⟩
  have hμ₁0 : μ₁ ≠ 0 := fun h0 ↦ hm0 (by rw [← hα₁, h0, zero_mul])
  have hα_rel : α₀₁ = α₀₂ * d :=
    mul_left_cancel₀ hμ₁0 (by
      calc
        μ₁ * α₀₁ = m := hα₁
        _ = μ₂ * α₀₂ := hα₂.symm
        _ = μ₁ * (α₀₂ * d) := by rw [hd]; ring)
  rw [isGeneratingSolution_iff_dvd_annihilator]
  refine ⟨?_, ?_⟩
  · calc
      α₂ * γ
          = (q α₀₂ * q d) *
              ((↑e₂⁻¹ : R ⧸ Ideal.span {m}) * (e₂ : R ⧸ Ideal.span {m})) *
              (↑e₁⁻¹ : R ⧸ Ideal.span {m}) := by
            dsimp [α₂, γ]; ring
      _ = q (α₀₂ * d) * (↑e₁⁻¹ : R ⧸ Ideal.span {m}) := by
            rw [Units.inv_mul, mul_one, map_mul]
      _ = α₁ := by rw [← hα_rel]
  · intro z hz
    have hqα₀₂_z : q α₀₂ * z = 0 := by
      calc
        q α₀₂ * z
            = (e₂ : R ⧸ Ideal.span {m}) * ((q α₀₂ * (↑e₂⁻¹ : R ⧸ Ideal.span {m})) * z) := by
              calc
                q α₀₂ * z = q α₀₂ * ((e₂ : R ⧸ Ideal.span {m}) *
                    (↑e₂⁻¹ : R ⧸ Ideal.span {m})) * z := by
                  rw [Units.mul_inv, mul_one]
                _ = (e₂ : R ⧸ Ideal.span {m}) *
                    ((q α₀₂ * (↑e₂⁻¹ : R ⧸ Ideal.span {m})) * z) := by ring
        _ = 0 := by rw [hz, mul_zero]
    have hspan_α₀₂ : Ideal.span {α₀₂} = Ideal.span {α₀₂, m} := by
      apply le_antisymm
      · exact Ideal.span_mono (by simp)
      · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
        exact ⟨Ideal.mem_span_singleton_self α₀₂,
          Ideal.mem_span_singleton.mpr ⟨μ₂, by rw [← hα₂, mul_comm]⟩⟩
    have hann_α₀₂ := IsBezout.annihilator_mk_span_singleton_of_span_eq hm0 hspan_α₀₂
      (by rw [mul_comm, hα₂])
    have hzmem : z ∈ (⊥ : Ideal (R ⧸ Ideal.span {m})).colon {q α₀₂} := by
      rw [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot, mul_comm]
      exact hqα₀₂_z
    rw [hann_α₀₂, Ideal.mem_span_singleton] at hzmem
    have hqd_z : q d ∣ z :=
      dvd_trans (map_dvd q ⟨μ₁, by rw [hd, mul_comm]⟩) hzmem
    rcases hqd_z with ⟨w, rfl⟩
    refine ⟨(e₁ : R ⧸ Ideal.span {m}) * (↑e₂⁻¹ : R ⧸ Ideal.span {m}) * w, ?_⟩
    calc
      q d * w
          = q d * ((e₂ : R ⧸ Ideal.span {m}) * (↑e₂⁻¹ : R ⧸ Ideal.span {m})) *
              ((↑e₁⁻¹ : R ⧸ Ideal.span {m}) * (e₁ : R ⧸ Ideal.span {m})) * w := by
            rw [Units.mul_inv, Units.inv_mul, mul_one, mul_one]
      _ = γ * ((e₁ : R ⧸ Ideal.span {m}) * (↑e₂⁻¹ : R ⧸ Ideal.span {m}) * w) := by
            dsimp [γ]; ring

/-- **Sharp repair of Corollary 1 (Eq. (1) / Eq. (3) form)**: under the repaired Eq. (3)
annihilator definitions $\alpha_1 = \overline{\alpha}_{0,1} e_1^{-1}$ and
$\alpha_2 = \overline{\alpha}_{0,2} e_2^{-1}$, the Eq. (1) generating solution
$\gamma = \overline{d} e_2 e_1^{-1}$ satisfies $\gamma \alpha_2 = \alpha_1$. -/
theorem corollary1_eq1_mul_annihilator {R : Type*} [CommRing R] [IsDomain R]
    {m : R} (hm0 : m ≠ 0) {μ₁ μ₂ α₀₁ α₀₂ d : R}
    (hα₁ : μ₁ * α₀₁ = m) (hα₂ : μ₂ * α₀₂ = m) (hd : μ₂ = μ₁ * d)
    (e₁ e₂ : (R ⧸ Ideal.span {m})ˣ) :
    let q := Ideal.Quotient.mk (Ideal.span {m})
    let α₁ := q α₀₁ * (↑e₁⁻¹ : R ⧸ Ideal.span {m})
    let α₂ := q α₀₂ * (↑e₂⁻¹ : R ⧸ Ideal.span {m})
    let γ := q d * (e₂ : R ⧸ Ideal.span {m}) * (↑e₁⁻¹ : R ⧸ Ideal.span {m})
    γ * α₂ = α₁ := by
  intro q α₁ α₂ γ
  have hspan₁ : Ideal.span {μ₁} = Ideal.span {μ₁, m} := by
    apply le_antisymm (Ideal.span_mono (by simp))
    rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨Ideal.mem_span_singleton_self μ₁, Ideal.mem_span_singleton.mpr ⟨α₀₁, hα₁.symm⟩⟩
  have hspan₂ : Ideal.span {μ₂} = Ideal.span {μ₂, m} := by
    apply le_antisymm (Ideal.span_mono (by simp))
    rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨Ideal.mem_span_singleton_self μ₂, Ideal.mem_span_singleton.mpr ⟨α₀₂, hα₂.symm⟩⟩
  have hgen :=
    (lemma2_eq1_isGeneratingSolution_annihilator hm0 hspan₁ hspan₂ hα₁ hα₂ hd e₁ e₂).2.2
  rw [mul_comm]
  exact hgen.mul_eq

/-- **Chain Lemma 2 and Corollary 1**: over a Bézout domain $R$ of almost stable range one modulo
$(m)$ ($m \neq 0$), for any chain $\varphi_p, \ldots, \varphi_{k-1} \in R / (m)$ and chosen step
generating solutions $\delta_r$ of $\varphi_r x = \varphi_{r+1}$ ($p \le r$, $r + 1 < k$), there
exist coherent annihilator generators $\alpha_j \in R / (m)$ such that:
1. $\mathrm{Ann}(\varphi_j) = \langle \alpha_j \rangle$ for all $p \le j < k$,
2. `telescopingWeight δ j₂ j₁` is a generating solution of $\alpha_{j_2} x = \alpha_{j_1}$ for all
   $p \le j_1 \le j_2 < k$, and
3. `telescopingWeight δ j₂ j₁ * α j₂ = α j₁` for all $p \le j_1 \le j_2 < k$. -/
theorem exists_coherent_annihilators_of_chain {R : Type*} [CommRing R] [IsDomain R] [IsBezout R]
    [Ring.HasAlmostStableRangeOne R] {m : R} (hm0 : m ≠ 0) {p k : ℕ}
    {φ δ : ℕ → R ⧸ Ideal.span {m}}
    (hδ : ∀ r, p ≤ r → r + 1 < k → IsGeneratingSolution (φ r) (φ (r + 1)) (δ r)) :
    ∃ α : ℕ → R ⧸ Ideal.span {m},
      (∀ j, p ≤ j → j < k →
        (⊥ : Ideal (R ⧸ Ideal.span {m})).colon {φ j} = Ideal.span {α j}) ∧
      (∀ j₁ j₂, p ≤ j₁ → j₁ ≤ j₂ → j₂ < k →
        IsGeneratingSolution (α j₂) (α j₁) (telescopingWeight δ j₂ j₁)) ∧
      (∀ j₁ j₂, p ≤ j₁ → j₁ ≤ j₂ → j₂ < k →
        telescopingWeight δ j₂ j₁ * α j₂ = α j₁) := by
  classical
  let q := Ideal.Quotient.mk (Ideal.span {m})
  let c : ℕ → R := fun j ↦ (Ideal.Quotient.mk_surjective (φ j)).choose
  have hc : ∀ j, q (c j) = φ j := fun j ↦ (Ideal.Quotient.mk_surjective (φ j)).choose_spec
  have hgcd_ex := fun j ↦ exists_eq_gcd_mul_isUnit_quotient hm0 (c j)
  let μ : ℕ → R := fun j ↦ (hgcd_ex j).choose
  let e₀ : ℕ → (R ⧸ Ideal.span {m})ˣ := fun j ↦ (hgcd_ex j).choose_spec.choose
  have hspan : ∀ j, Ideal.span {μ j} = Ideal.span {c j, m} :=
    fun j ↦ (hgcd_ex j).choose_spec.choose_spec.1
  have hμm : ∀ j, μ j ∣ m :=
    fun j ↦ (hgcd_ex j).choose_spec.choose_spec.2.2.1
  have he₀ : ∀ j, φ j = q (μ j) * (e₀ j : R ⧸ Ideal.span {m}) :=
    fun j ↦ (hc j).symm.trans (hgcd_ex j).choose_spec.choose_spec.2.2.2
  let α₀ : ℕ → R := fun j ↦ (hμm j).choose
  have hα₀ : ∀ j, μ j * α₀ j = m := fun j ↦ (hμm j).choose_spec.symm
  have hd_ex : ∀ r : ℕ, ∃ d : R, p ≤ r → r + 1 < k → μ (r + 1) = μ r * d := by
    intro r
    by_cases h : p ≤ r ∧ r + 1 < k
    · obtain ⟨d, hd⟩ := dvd_gcd_of_dvd_quotient (hspan r) (hspan (r + 1))
        ⟨δ r, by rw [hc r, hc (r + 1)]; exact (hδ r h.1 h.2).mul_eq.symm⟩
      exact ⟨d, fun _ _ ↦ hd⟩
    · exact ⟨1, fun hpr hrk ↦ False.elim (h ⟨hpr, hrk⟩)⟩
  let d : ℕ → R := fun r ↦ (hd_ex r).choose
  have hd : ∀ r, p ≤ r → r + 1 < k → μ (r + 1) = μ r * d r := fun r ↦ (hd_ex r).choose_spec
  have hstep_ex : ∀ (r : ℕ) (er : (R ⧸ Ideal.span {m})ˣ),
      ∃ er' : (R ⧸ Ideal.span {m})ˣ,
        p ≤ r → r + 1 < k → φ r = q (μ r) * (er : R ⧸ Ideal.span {m}) →
          φ (r + 1) = q (μ (r + 1)) * (er' : R ⧸ Ideal.span {m}) ∧
            δ r = q (d r) * (er' : R ⧸ Ideal.span {m}) * (↑er⁻¹ : R ⧸ Ideal.span {m}) := by
    intro r er
    by_cases h : p ≤ r ∧ r + 1 < k ∧ φ r = q (μ r) * (er : R ⧸ Ideal.span {m})
    · rcases h with ⟨hpr, hrk, hφr⟩
      let ψ : R ⧸ Ideal.span {m} :=
        q (d r) * (e₀ (r + 1) : R ⧸ Ideal.span {m}) * (↑er⁻¹ : R ⧸ Ideal.span {m})
      have hψ : IsGeneratingSolution (φ r) (φ (r + 1)) ψ := by
        rw [← hc r, ← hc (r + 1)]
        exact eq1_isGeneratingSolution hm0 (hspan r) (hspan (r + 1))
          ((hc r).trans hφr) ((hc (r + 1)).trans (he₀ (r + 1))) (hd r hpr hrk)
      obtain ⟨u, hu⟩ := associated_of_isGeneratingSolution hm0 hψ (hδ r hpr hrk)
      refine ⟨e₀ (r + 1) * u, fun _ _ _ ↦ ⟨?_, ?_⟩⟩
      · calc
          φ (r + 1) = φ r * δ r := (hδ r hpr hrk).mul_eq.symm
          _ = φ r * (ψ * (u : R ⧸ Ideal.span {m})) := by rw [← hu]
          _ = (φ r * ψ) * (u : R ⧸ Ideal.span {m}) := (mul_assoc _ _ _).symm
          _ = φ (r + 1) * (u : R ⧸ Ideal.span {m}) := by rw [hψ.mul_eq]
          _ = (q (μ (r + 1)) * (e₀ (r + 1) : R ⧸ Ideal.span {m})) *
                (u : R ⧸ Ideal.span {m}) := by rw [← he₀ (r + 1)]
          _ = q (μ (r + 1)) * (↑(e₀ (r + 1) * u) : R ⧸ Ideal.span {m}) := by
                rw [Units.val_mul, mul_assoc]
      · calc
          δ r = ψ * (u : R ⧸ Ideal.span {m}) := hu.symm
          _ = q (d r) * (↑(e₀ (r + 1) * u) : R ⧸ Ideal.span {m}) *
                (↑er⁻¹ : R ⧸ Ideal.span {m}) := by
              dsimp [ψ]
              ring
    · exact ⟨e₀ (r + 1), fun hpr hrk hφr ↦ False.elim (h ⟨hpr, hrk, hφr⟩)⟩
  let stepUnit : ℕ → (R ⧸ Ideal.span {m})ˣ → (R ⧸ Ideal.span {m})ˣ :=
    fun r er ↦ (hstep_ex r er).choose
  have hstep_spec : ∀ (r : ℕ) (er : (R ⧸ Ideal.span {m})ˣ),
      p ≤ r → r + 1 < k → φ r = q (μ r) * (er : R ⧸ Ideal.span {m}) →
        φ (r + 1) = q (μ (r + 1)) * (stepUnit r er : R ⧸ Ideal.span {m}) ∧
          δ r = q (d r) * (stepUnit r er : R ⧸ Ideal.span {m}) * (↑er⁻¹ : R ⧸ Ideal.span {m}) :=
    fun r er ↦ (hstep_ex r er).choose_spec
  let eAux : ℕ → (R ⧸ Ideal.span {m})ˣ := fun s ↦
    Nat.rec (e₀ p) (fun s es ↦ stepUnit (p + s) es) s
  have heAux_φ : ∀ s : ℕ, p + s < k →
      φ (p + s) = q (μ (p + s)) * (eAux s).val := by
    intro s
    induction s with
    | zero =>
      intro _
      simpa [eAux] using he₀ p
    | succ s ih =>
      intro hlt
      have hlt' : p + s < k := Nat.lt_of_succ_lt hlt
      have hstep := hstep_spec (p + s) (eAux s) (Nat.le_add_right p s) hlt (ih hlt')
      simpa only [Nat.add_assoc, eAux] using hstep.1
  let eTilde : ℕ → (R ⧸ Ideal.span {m})ˣ := fun j ↦ eAux (j - p)
  have heTilde_δ : ∀ r : ℕ, p ≤ r → r + 1 < k →
      δ r = q (d r) * (eTilde (r + 1)).val * (eTilde r)⁻¹.val := by
    intro r hpr hrk
    let s := r - p
    have hrs : p + s = r := Nat.add_sub_of_le hpr
    have hs1 : r + 1 - p = s + 1 := Nat.succ_sub hpr
    have hlt : p + s + 1 < k := by omega
    have hlt0 : p + s < k := by omega
    have hstep := hstep_spec (p + s) (eAux s) (Nat.le_add_right p s) hlt (heAux_φ s hlt0)
    simpa only [eTilde, s, hs1, eAux, hrs] using hstep.2
  let α : ℕ → R ⧸ Ideal.span {m} := fun j ↦ q (α₀ j) * (eTilde j)⁻¹.val
  have hchain : ∀ j₁ j₂ : ℕ, p ≤ j₁ → j₁ ≤ j₂ → j₂ < k →
      ∃ D : R, μ j₂ = μ j₁ * D ∧
        telescopingWeight δ j₂ j₁ = q D * (eTilde j₂).val * (eTilde j₁)⁻¹.val := by
    intro j₁ j₂ hpj₁ hj₁₂
    induction j₂, hj₁₂ using Nat.le_induction with
    | base =>
      intro _
      refine ⟨1, (mul_one (μ j₁)).symm, ?_⟩
      rw [telescopingWeight_self, map_one, one_mul, Units.mul_inv]
    | succ j₂ hj₁₂ ih =>
      intro hj₂k
      obtain ⟨D, hDμ, hDw⟩ := ih (Nat.lt_of_succ_lt hj₂k)
      have hpj₂ : p ≤ j₂ := le_trans hpj₁ hj₁₂
      refine ⟨D * d j₂, by rw [hd j₂ hpj₂ hj₂k, hDμ, mul_assoc], ?_⟩
      rw [telescopingWeight_succ_left δ hj₁₂, hDw, heTilde_δ j₂ hpj₂ hj₂k, map_mul]
      exact eq1_generatingSolution_mul_eq (q D) (q (d j₂))
        (eTilde j₁) (eTilde j₂) (eTilde (j₂ + 1))
  have hgen_all : ∀ j₁ j₂, p ≤ j₁ → j₁ ≤ j₂ → j₂ < k →
      IsGeneratingSolution (α j₂) (α j₁) (telescopingWeight δ j₂ j₁) := by
    intro j₁ j₂ hpj₁ hj₁₂ hj₂k
    obtain ⟨D, hDμ, hDw⟩ := hchain j₁ j₂ hpj₁ hj₁₂ hj₂k
    rw [hDw]
    exact (lemma2_eq1_isGeneratingSolution_annihilator hm0 (hspan j₁) (hspan j₂)
      (hα₀ j₁) (hα₀ j₂) hDμ (eTilde j₁) (eTilde j₂)).2.2
  refine ⟨α, ?_, hgen_all, ?_⟩
  · intro j _ _
    rw [← hc j]
    exact annihilator_ideal_of_eq_gcd_mul_isUnit hm0 (hspan j) (hα₀ j) (eTilde j)⁻¹
  · intro j₁ j₂ hpj₁ hj₁₂ hj₂k
    rw [mul_comm]
    exact (hgen_all j₁ j₂ hpj₁ hj₁₂ hj₂k).mul_eq

/-- **Sharp repair of Lemma 2 and Corollary 1 (pair form)**: over a Bézout domain $R$ of almost
stable range one modulo $(m)$ ($m \neq 0$), for any generating solution $\gamma$ of $c_1 x = c_2$
in $R / (m)$, there exist annihilator generators $\alpha_1, \alpha_2 \in R / (m)$ with
$\mathrm{Ann}(c_1) = \langle \alpha_1 \rangle$ and $\mathrm{Ann}(c_2) = \langle \alpha_2 \rangle$
such that $\gamma$ is a generating solution of $\alpha_2 x = \alpha_1$ and $\gamma \alpha_2 =
\alpha_1$. -/
theorem lemma2_exists_coherent_annihilators {R : Type*} [CommRing R] [IsDomain R] [IsBezout R]
    [Ring.HasAlmostStableRangeOne R] {m : R} (hm0 : m ≠ 0)
    {c₁ c₂ γ : R ⧸ Ideal.span {m}} (hγ : IsGeneratingSolution c₁ c₂ γ) :
    ∃ α₁ α₂ : R ⧸ Ideal.span {m},
      (⊥ : Ideal (R ⧸ Ideal.span {m})).colon {c₁} = Ideal.span {α₁} ∧
        (⊥ : Ideal (R ⧸ Ideal.span {m})).colon {c₂} = Ideal.span {α₂} ∧
        IsGeneratingSolution α₂ α₁ γ ∧
        γ * α₂ = α₁ := by
  let φ : ℕ → R ⧸ Ideal.span {m} := fun j ↦ if j = 0 then c₁ else c₂
  let δ : ℕ → R ⧸ Ideal.span {m} := fun _ ↦ γ
  have hδ : ∀ r, 0 ≤ r → r + 1 < 2 → IsGeneratingSolution (φ r) (φ (r + 1)) (δ r) := by
    intro r _ hr2
    have hr0 : r = 0 := by omega
    subst hr0
    simpa [φ, δ] using hγ
  obtain ⟨α, hann, hgen, hmul⟩ := exists_coherent_annihilators_of_chain hm0 hδ
  refine ⟨α 0, α 1, ?_, ?_, ?_, ?_⟩
  · simpa [φ] using hann 0 (le_refl 0) (by decide)
  · simpa [φ] using hann 1 (Nat.zero_le 1) (by decide)
  · have hg := hgen 0 1 (le_refl 0) (Nat.zero_le 1) (by decide)
    simpa [δ, telescopingWeight_succ_self] using hg
  · have hm := hmul 0 1 (le_refl 0) (Nat.zero_le 1) (by decide)
    simpa [δ, telescopingWeight_succ_self] using hm

end Lemma2AndCorollary1

/-! ### Example 2 in `ZMod 144` (`main.tex`, lines 294–318) -/

section Example2

private theorem zmod144_four_mul_eq_zero_iff (x : ZMod 144) :
    (4 : ZMod 144) * x = 0 ↔ x = 0 ∨ x = 36 ∨ x = 72 ∨ x = 108 := by
  constructor
  · intro hx
    have hval : ((4 * x.val : ℕ) : ZMod 144) = 0 := by
      simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using hx
    obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff (4 * x.val) 144).mp hval
    have hlt : x.val < 144 := x.val_lt
    have hcases : x.val = 0 ∨ x.val = 36 ∨ x.val = 72 ∨ x.val = 108 := by omega
    rcases hcases with h | h | h | h
    · left; rw [← ZMod.natCast_zmod_val x, h]; rfl
    · right; left; rw [← ZMod.natCast_zmod_val x, h]; rfl
    · right; right; left; rw [← ZMod.natCast_zmod_val x, h]; rfl
    · right; right; right; rw [← ZMod.natCast_zmod_val x, h]; rfl
  · rintro (rfl | rfl | rfl | rfl) <;> decide

private theorem zmod144_four_mul_eq_eight_iff (x : ZMod 144) :
    (4 : ZMod 144) * x = 8 ↔ x = 2 ∨ x = 38 ∨ x = 74 ∨ x = 110 := by
  constructor
  · intro hx
    have h0 : (4 : ZMod 144) * (x - 2) = 0 := by
      rw [mul_sub, hx]
      decide
    have hx_add : x = (x - 2) + 2 := (sub_add_cancel x 2).symm
    rcases (zmod144_four_mul_eq_zero_iff (x - 2)).mp h0 with h | h | h | h
    · left; rw [hx_add, h]; decide
    · right; left; rw [hx_add, h]; decide
    · right; right; left; rw [hx_add, h]; decide
    · right; right; right; rw [hx_add, h]; decide
  · rintro (rfl | rfl | rfl | rfl) <;> decide

private theorem zmod144_eight_mul_eq_zero_iff (x : ZMod 144) :
    (8 : ZMod 144) * x = 0 ↔
      x = 0 ∨ x = 18 ∨ x = 36 ∨ x = 54 ∨ x = 72 ∨ x = 90 ∨ x = 108 ∨ x = 126 := by
  constructor
  · intro hx
    have hval : ((8 * x.val : ℕ) : ZMod 144) = 0 := by
      simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using hx
    obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff (8 * x.val) 144).mp hval
    have hlt : x.val < 144 := x.val_lt
    have hcases :
        x.val = 0 ∨ x.val = 18 ∨ x.val = 36 ∨ x.val = 54 ∨
          x.val = 72 ∨ x.val = 90 ∨ x.val = 108 ∨ x.val = 126 := by omega
    rcases hcases with h | h | h | h | h | h | h | h
    · left; rw [← ZMod.natCast_zmod_val x, h]; rfl
    · right; left; rw [← ZMod.natCast_zmod_val x, h]; rfl
    · right; right; left; rw [← ZMod.natCast_zmod_val x, h]; rfl
    · right; right; right; left; rw [← ZMod.natCast_zmod_val x, h]; rfl
    · right; right; right; right; left; rw [← ZMod.natCast_zmod_val x, h]; rfl
    · right; right; right; right; right; left; rw [← ZMod.natCast_zmod_val x, h]; rfl
    · right; right; right; right; right; right; left; rw [← ZMod.natCast_zmod_val x, h]; rfl
    · right; right; right; right; right; right; right; rw [← ZMod.natCast_zmod_val x, h]; rfl
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

private theorem zmod144_eight_dvd_of_mul_126_eq_zero {z : ZMod 144}
    (hz : (126 : ZMod 144) * z = 0) : (8 : ZMod 144) ∣ z := by
  have hval : ((126 * z.val : ℕ) : ZMod 144) = 0 := by
    simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using hz
  obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff (126 * z.val) 144).mp hval
  have hdvd : 8 ∣ z.val := ⟨z.val - q, by omega⟩
  rcases hdvd with ⟨m, hm⟩
  refine ⟨(m : ZMod 144), ?_⟩
  rw [← ZMod.natCast_zmod_val z, hm, Nat.cast_mul]
  rfl

/-- Counterexample to the three-element annihilator and solution sets printed in Example 2: in
`ZMod 144`, $108 \notin \{0, 36, 72\}$ satisfies $4 \cdot 108 = 0$, and $110 \notin \{2, 38, 74\}$
satisfies $4 \cdot 110 = 8$. -/
theorem counterexample_example2_annihilator_omission :
    (4 : ZMod 144) * 108 = 0 ∧
      (108 : ZMod 144) ∉ ({0, 36, 72} : Set (ZMod 144)) ∧
      (4 : ZMod 144) * 110 = 8 ∧
      (110 : ZMod 144) ∉ ({2, 38, 74} : Set (ZMod 144)) := by
  refine ⟨by decide, ?_, by decide, ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    decide

/-- Complete verification of Example 2 in `ZMod 144`:
- $\mathrm{Ann}(4) = \langle 36 \rangle = \{0, 36, 72, 108\}$,
- the solutions of $4 x = 8$ are $\{2, 38, 74, 110\}$, and each of these four solutions is a
  generating solution of $4 x = 8$,
- $\mathrm{Ann}(8) = \langle 18 \rangle = \langle 126 \rangle$,
- for $\alpha_1 = 36$ and $\alpha_2 = 18$, the generating solution $38$ of $4 x = 8$ does **not**
  solve $18 x = 36$ ($18 \cdot 38 \neq 36$), whereas
- for $\alpha_1 = 36$ and $\alpha_2 = 126$, $38$ solves $126 x = 36$ and is a generating solution
  of $126 x = 36$. -/
theorem example2_zmod144 :
    (⊥ : Ideal (ZMod 144)).colon {(4 : ZMod 144)} = Ideal.span {(36 : ZMod 144)} ∧
      (∀ x : ZMod 144, (4 : ZMod 144) * x = 0 ↔ x = 0 ∨ x = 36 ∨ x = 72 ∨ x = 108) ∧
      (∀ x : ZMod 144, (4 : ZMod 144) * x = 8 ↔ x = 2 ∨ x = 38 ∨ x = 74 ∨ x = 110) ∧
      (∀ x : ZMod 144,
        x ∈ ({2, 38, 74, 110} : Set (ZMod 144)) → IsGeneratingSolution (4 : ZMod 144) 8 x) ∧
      (⊥ : Ideal (ZMod 144)).colon {(8 : ZMod 144)} = Ideal.span {(18 : ZMod 144)} ∧
      (⊥ : Ideal (ZMod 144)).colon {(8 : ZMod 144)} = Ideal.span {(126 : ZMod 144)} ∧
      (18 : ZMod 144) * 38 ≠ 36 ∧
      (126 : ZMod 144) * 38 = 36 ∧
      IsGeneratingSolution (126 : ZMod 144) 36 38 := by
  have hann4 : (⊥ : Ideal (ZMod 144)).colon {(4 : ZMod 144)} = Ideal.span {(36 : ZMod 144)} := by
    apply le_antisymm
    · intro x hx
      rw [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot, mul_comm,
        zmod144_four_mul_eq_zero_iff] at hx
      rw [Ideal.mem_span_singleton]
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨3, by decide⟩
    · rw [Ideal.span_singleton_le_iff_mem, Submodule.mem_colon_singleton, smul_eq_mul,
        Submodule.mem_bot]
      decide
  have hgen4 : ∀ x : ZMod 144,
      x ∈ ({2, 38, 74, 110} : Set (ZMod 144)) → IsGeneratingSolution (4 : ZMod 144) 8 x := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    have h2 : IsGeneratingSolution (4 : ZMod 144) 8 2 := by
      rw [isGeneratingSolution_iff_dvd_annihilator]
      refine ⟨by decide, fun z hz ↦ ?_⟩
      rcases (zmod144_four_mul_eq_zero_iff z).mp hz with rfl | rfl | rfl | rfl
      · exact ⟨0, by decide⟩
      · exact ⟨18, by decide⟩
      · exact ⟨36, by decide⟩
      · exact ⟨54, by decide⟩
    rcases hx with rfl | rfl | rfl | rfl
    · exact h2
    · exact h2.of_associated ⟨Units.mkOfMulEqOne 19 91 (by decide), by decide⟩ (by decide)
    · exact h2.of_associated ⟨Units.mkOfMulEqOne 37 109 (by decide), by decide⟩ (by decide)
    · exact h2.of_associated ⟨Units.mkOfMulEqOne 55 55 (by decide), by decide⟩ (by decide)
  have hann8_18 :
      (⊥ : Ideal (ZMod 144)).colon {(8 : ZMod 144)} = Ideal.span {(18 : ZMod 144)} := by
    apply le_antisymm
    · intro x hx
      rw [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot, mul_comm,
        zmod144_eight_mul_eq_zero_iff] at hx
      rw [Ideal.mem_span_singleton]
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨3, by decide⟩
      · exact ⟨4, by decide⟩
      · exact ⟨5, by decide⟩
      · exact ⟨6, by decide⟩
      · exact ⟨7, by decide⟩
    · rw [Ideal.span_singleton_le_iff_mem, Submodule.mem_colon_singleton, smul_eq_mul,
        Submodule.mem_bot]
      decide
  have hann8_126 :
      (⊥ : Ideal (ZMod 144)).colon {(8 : ZMod 144)} = Ideal.span {(126 : ZMod 144)} := by
    rw [hann8_18]
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨-1, by decide⟩
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
      exact ⟨-1, by decide⟩
  have hgen126 : IsGeneratingSolution (126 : ZMod 144) 36 38 := by
    rw [isGeneratingSolution_iff_dvd_annihilator]
    refine ⟨by decide, fun z hz ↦ ?_⟩
    exact dvd_trans ⟨76, by decide⟩ (zmod144_eight_dvd_of_mul_126_eq_zero hz)
  exact ⟨hann4, zmod144_four_mul_eq_zero_iff, zmod144_four_mul_eq_eight_iff, hgen4,
    hann8_18, hann8_126, by decide, by decide, hgen126⟩

/-- Explicit element enumerations in Example 2 (`ZMod 144`):
$\mathrm{Ann}(8) = \{0, 18, 36, 54, 72, 90, 108, 126\}$ and the solution set $S$ of $18 x = 36$ is
$\{2 + 8 k \mid k \in \mathrm{Fin}\,18\}$, to which $38$ does not belong. -/
theorem example2_zmod144_annihilator8_and_solutions18 :
    (∀ x : ZMod 144,
      (8 : ZMod 144) * x = 0 ↔
        x ∈ ({0, 18, 36, 54, 72, 90, 108, 126} : Set (ZMod 144))) ∧
      (∀ x : ZMod 144,
        (18 : ZMod 144) * x = 36 ↔ ∃ k : Fin 18, x = 2 + 8 * (k : ZMod 144)) ∧
      (38 : ZMod 144) ∉ {x : ZMod 144 | ∃ k : Fin 18, x = 2 + 8 * (k : ZMod 144)} := by
  have h144_zero : (144 : ZMod 144) = 0 := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact zmod144_eight_mul_eq_zero_iff x
  · intro x
    constructor
    · intro hx
      have hy0 : (18 : ZMod 144) * (x - 2) = 0 := by
        rw [mul_sub, hx]
        decide
      let y := x - 2
      have hval : ((18 * y.val : ℕ) : ZMod 144) = 0 := by
        simpa [y, Nat.cast_mul, ZMod.natCast_zmod_val] using hy0
      obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff (18 * y.val) 144).mp hval
      have hy_lt : y.val < 144 := y.val_lt
      have hq_lt : q < 18 := by omega
      have hy_eq : y.val = 8 * q := by omega
      refine ⟨⟨q, hq_lt⟩, ?_⟩
      have hy_cast : y = 8 * (q : ZMod 144) := by
        calc
          y = (y.val : ZMod 144) := (ZMod.natCast_zmod_val y).symm
          _ = ((8 * q : ℕ) : ZMod 144) := by rw [hy_eq]
          _ = 8 * (q : ZMod 144) := by push_cast; rfl
      calc
        x = 2 + y := by simp [y]
        _ = 2 + 8 * (q : ZMod 144) := by rw [hy_cast]
    · rintro ⟨k, rfl⟩
      calc
        (18 : ZMod 144) * (2 + 8 * (k : ZMod 144))
            = 36 + (144 : ZMod 144) * (k : ZMod 144) := by ring
        _ = 36 := by rw [h144_zero, zero_mul, add_zero]
  · rintro ⟨k, hk⟩
    have hmul : (18 : ZMod 144) * 38 = 36 := by
      rw [hk]
      calc
        (18 : ZMod 144) * (2 + 8 * (k : ZMod 144))
            = 36 + (144 : ZMod 144) * (k : ZMod 144) := by ring
        _ = 36 := by rw [h144_zero, zero_mul, add_zero]
    exact (by decide : (18 : ZMod 144) * 38 ≠ 36) hmul

end Example2

end

end Papers.arxiv_2201_02817
