module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwei Zhu, Minjia Shi, "The b-symbol
   weight distribution of irreducible cyclic codes and related consequences", arXiv:2203.11567
   (v1), https://arxiv.org/abs/2203.11567. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import PaperLib.InformationTheory.Coding.BSymbolBounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2203_11567.Defs
public import Papers.arxiv_2203_11567.GaussianPeriods
public import Papers.arxiv_2203_11567.WeightEnumerator
public import Papers.arxiv_2203_11567.WeightEnumeratorLemSix

import Mathlib.Tactic.FinCases

/-!
# $b$-Symbol Weight Enumerators for Irreducible Cyclic Codes ($N_1 = 2, 3, 4$)

Formalization of Sections 3.1, 3.2, and 3.3 of `arXiv:2203.11567v1` (,
, , and ), together with sharp repairs and
literal counterexamples where hypotheses were omitted. (Section 3.4 is in
`WeightEnumeratorSemiPrimitive.lean`.)

## Main declarations

* `Papers.arxiv_2203_11567.bSymbolWeightPolynomial_irrCyclicCode_eq`:
  general $b$-symbol weight enumerator `1 + ((Q - 1)/N₁) ∑ i < N₁, X^{u_i}` when `k₀ = m`.
* `Papers.arxiv_2203_11567.pSet`, `Papers.arxiv_2203_11567.muParam`,
  `Papers.arxiv_2203_11567.card_pSet_eq`,
  `Papers.arxiv_2203_11567.card_uSet_zero_two_eq_mul_muParam`:
  repaired projective set `\mathcal{P}(b)`, invariant `μ(b)`, and `#U(b, 0, 2) = (q - 1) μ(b)`.
* `Papers.arxiv_2203_11567.bSymbolWeight_irrCyclicWord_of_n1Param_eq_two`,
  `Papers.arxiv_2203_11567.bSymbolWeightPolynomial_of_n1Param_eq_two`,
  `Papers.arxiv_2203_11567.bSymbolWeightPolynomial_of_n1Param_eq_two_mu`:
  `N₁ = 2` weight distribution for `1 ≤ b ≤ m` ( and ).
* `Papers.arxiv_2203_11567.bSymbolWeight_irrCyclicWord_of_n1Param_eq_three`,
  `Papers.arxiv_2203_11567.bSymbolWeightPolynomial_of_n1Param_eq_three`,
  `Papers.arxiv_2203_11567.thm11_literal_counterexample`:
  repaired `N₁ = 3` (`p ≡ 2 mod 3`) weight enumerator requiring `k₀ = m`, and
  its literal counterexample over `(ZMod 2, GaloisField 2 2, N = 3, b = 1)`.
* `Papers.arxiv_2203_11567.bSymbolWeight_irrCyclicWord_of_n1Param_eq_four`,
  `Papers.arxiv_2203_11567.bSymbolWeightPolynomial_of_n1Param_eq_four`,
  `Papers.arxiv_2203_11567.thm1717_literal_k0_counterexample`,
  `Papers.arxiv_2203_11567.thm1717_literal_mod8_counterexample`:
  repaired `N₁ = 4` (`p ≡ 3 mod 4`) weight enumerator restoring `k₀ = m` and
  the `p ≡ 3 (mod 8), Odd (sm/2)` index shift `i + j ≡ 2 (mod 4)`, plus literal counterexamples
  for both omissions.

## Source correspondence

* `main.tex` (`arXiv:2203.11567v1`, Sections 3.1–3.3):
  * Theorem (, L648–685): `pSet`, `muParam`, `card_pSet_eq`,
    `card_uSet_zero_two_eq_mul_muParam`, `bSymbolWeightPolynomial_of_n1Param_eq_two_mu`.
  * Theorem (, L686–722): `bSymbolWeight_irrCyclicWord_of_n1Param_eq_two`,
    `bSymbolWeightPolynomial_of_n1Param_eq_two`.
  * Theorem (, L728–757): `bSymbolWeight_irrCyclicWord_of_n1Param_eq_three`,
    `bSymbolWeightPolynomial_of_n1Param_eq_three`, `thm11_literal_counterexample`.
  * Theorem (, L778–808): `bSymbolWeight_irrCyclicWord_of_n1Param_eq_four`,
    `bSymbolWeightPolynomial_of_n1Param_eq_four`, `thm1717_literal_k0_counterexample`,
    `thm1717_literal_mod8_counterexample`.

## Formalization Notes

*  (`L653`) writes `(x_1, ..., x_j) ∈ F_q^j` instead of
  `(x_1, ..., x_{b-j}) ∈ F_q^{b-j}` (`pSet`).
*  (`L728–757`) omits `k₀ = m`, failing at `(ZMod 2, GaloisField 2 2, N = 3, b = 1)`
  (`thm11_literal_counterexample`).
*  (`L778–808`) omits `k₀ = m` (`thm1717_literal_k0_counterexample`) and uses
  `i + j ≡ 0 (mod 4)` even when `p % 8 = 3` and `Odd (s * m / 2)`, where `η_2` carries the
  distinguished value and the correct condition is `i + j ≡ 2 (mod 4)`
  (`thm1717_literal_mod8_counterexample`).
-/

public section

namespace Papers.arxiv_2203_11567

open Finset Polynomial

/-! ### Shared Polynomial, Characteristic, and Modular-Order Helpers -/

section SharedHelpers

/-- General $b$-symbol weight enumerator for `irrCyclicCode Fq FQ N α` whenever `k₀ = m`
(`1 ≤ b`) and `w_b(c(β)) = u i` on every cyclotomic class `C_i^{(N₁, Q)}` (`i < N₁`). -/
theorem bSymbolWeightPolynomial_irrCyclicCode_eq {Fq FQ : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Field FQ] [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ] {N b : ℕ}
    (hN : N ∣ Fintype.card FQ - 1) {α : FQˣ} (hα : IsPrimitiveElem α)
    (hk0 : qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N) = Module.finrank Fq FQ)
    (u : ℕ → ℕ) (hu : ∀ i < n1Param Fq FQ N, ∀ β ∈ cyclotomicClass FQ (n1Param Fq FQ N) α i,
      TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) = u i) :
    TauCeti.bSymbolWeightPolynomial b
        (irrCyclicCode Fq FQ N α : Set (Fin ((Fintype.card FQ - 1) / N) → Fq)) =
      1 + Polynomial.C (((Fintype.card FQ - 1) / n1Param Fq FQ N : ℕ) : ℤ) *
        ∑ i ∈ Finset.range (n1Param Fq FQ N), (Polynomial.X : ℤ[X]) ^ u i := by
  classical
  set Q := Fintype.card FQ
  set N₁ := n1Param Fq FQ N
  have hN1 := n1Param_dvd_and_pos Fq FQ hN
  have hinj : Function.Injective (irrCyclicWord Fq FQ N α) :=
    irrCyclicWord_injective_of_qOrderMod_eq_finrank hα hN hk0
  ext w
  rw [TauCeti.coeff_bSymbolWeightPolynomial, TauCeti.bSymbolWeightDistribution_def,
    Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
    Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow]
  let e : {β : FQ // TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) = w} ≃
      {x : Fin ((Q - 1) / N) → Fq //
        x ∈ (irrCyclicCode Fq FQ N α : Set (Fin ((Q - 1) / N) → Fq)) ∧
          TauCeti.bSymbolWeight b x = w} :=
    { toFun := fun ⟨β, hβ⟩ ↦
        ⟨irrCyclicWord Fq FQ N α β,
          ⟨SetLike.mem_coe.mpr (mem_irrCyclicCode_iff.mpr ⟨β, rfl⟩), hβ⟩⟩
      invFun := fun ⟨x, hx⟩ ↦
        ⟨Classical.choose (mem_irrCyclicCode_iff.mp hx.1), by
          rw [Classical.choose_spec (mem_irrCyclicCode_iff.mp hx.1)]; exact hx.2⟩
      left_inv := fun ⟨β, _⟩ ↦ Subtype.ext (hinj (Classical.choose_spec
        (mem_irrCyclicCode_iff.mp (SetLike.mem_coe.mpr (mem_irrCyclicCode_iff.mpr ⟨β, rfl⟩)))))
      right_inv := fun ⟨x, hx⟩ ↦
        Subtype.ext (Classical.choose_spec (mem_irrCyclicCode_iff.mp hx.1)) }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  have hdisj : Set.Pairwise (Finset.range N₁ : Set ℕ)
      (fun i j ↦ Disjoint (cyclotomicClass FQ N₁ α i) (cyclotomicClass FQ N₁ α j)) :=
    fun _ hi _ hj hne ↦ disjoint_cyclotomicClass hα hN1.2.2.1
      (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hne
  have hsum : ∑ β : FQ,
      (if TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) = w then 1 else 0) =
      (if w = 0 then 1 else 0) +
        ∑ i ∈ Finset.range N₁, if w = u i then (Q - 1) / N₁ else 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : FQ)),
      ← biUnion_cyclotomicClass_eq_erase_zero hα hN1.2.2.1, Finset.sum_biUnion hdisj]
    have h0 : (if TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α 0) = w then 1 else 0) =
        if w = 0 then 1 else 0 := by simp [map_zero, TauCeti.bSymbolWeight_zero, eq_comm]
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < N₁ := Finset.mem_range.mp hi
    have hconst : ∑ β ∈ cyclotomicClass FQ N₁ α i,
        (if TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) = w then 1 else 0) =
        ∑ _ ∈ cyclotomicClass FQ N₁ α i, if w = u i then 1 else 0 :=
      Finset.sum_congr rfl fun β hβ ↦ by
        rw [hu i hi_lt β hβ]
        exact if_congr eq_comm rfl rfl
    rw [hconst, Finset.sum_const, card_cyclotomicClass hα hN1.2.2.1 i, smul_eq_mul]
    split_ifs <;> ring
  rw [hsum]
  push_cast [Q]
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

/-- Modular multiplicative order `qOrderMod q n` computed via specification. -/
lemma qOrderMod_eq_of_spec {q n k : ℕ} (hcop : Nat.Coprime q n) (hk : 0 < k)
    (h1 : q ^ k % n = 1 % n) (hlt : ∀ m : ℕ, 0 < m → m < k → q ^ m % n ≠ 1 % n) :
    qOrderMod q n = k := by
  rw [qOrderMod_eq_orderOf hcop, orderOf_eq_iff hk]
  refine ⟨Units.ext ?_, fun m hm hpos heq ↦ hlt m hpos hm ?_⟩
  · simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one]
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff, Nat.ModEq]
    exact h1
  · have hv := congrArg (fun u : (ZMod n)ˣ ↦ (u : ZMod n)) heq
    simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at hv
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff, Nat.ModEq] at hv
    exact hv

/-- Unified two-valued Gaussian-period evaluation of `bSymbolWeight b (irrCyclicWord ... β)`:
given `r ^ 2 = |FQ|`, distinguished index `j₀ < N₁`, and sign `sgn : ℤ` such that
`η_{j₀} = (-1 + sgn * (N₁ - 1) * r) / N₁` and `η_k = (-1 - sgn * r) / N₁` for `k < N₁, k ≠ j₀`,
for `β ∈ C_i^{(N₁, Q)}` and `j = (N₁ + j₀ - i % N₁) % N₁`, proves exact divisibility, `ℤ`/`ℝ`
formulas, and `Nat.toNat` identity. -/
lemma bSymbolWeight_of_twoValued_gaussianPeriod (p : ℕ) [NeZero p] {Fq FQ : Type*}
    [Field Fq] [Fintype Fq] [DecidableEq Fq] [Field FQ] [Fintype FQ] [DecidableEq FQ]
    [Algebra Fq FQ] [CharP FQ p] {N b N₁ r j₀ i : ℕ} (sgn : ℤ)
    (hN : N ∣ Fintype.card FQ - 1) (hN1 : n1Param Fq FQ N = N₁) {α : FQˣ}
    (hα : IsPrimitiveElem α) (hb : 1 ≤ b)
    (hbk : b ≤ qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N))
    (hr_sq : r ^ 2 = Fintype.card FQ) (hj₀ : j₀ < N₁)
    (hgp₀ : gaussianPeriod p FQ N₁ α j₀ =
      (-1 + (sgn : ℂ) * ((N₁ : ℂ) - 1) * (r : ℂ)) / (N₁ : ℂ))
    (hgp_ne : ∀ k < N₁, k ≠ j₀ →
      gaussianPeriod p FQ N₁ α k = (-1 - (sgn : ℂ) * (r : ℂ)) / (N₁ : ℂ))
    {β : FQ} (hβ : β ∈ cyclotomicClass FQ N₁ α i) :
    let q := Fintype.card Fq
    let Q := Fintype.card FQ
    let j := (N₁ + j₀ - i % N₁) % N₁
    let num : ℤ := ((q ^ b - 1 : ℕ) : ℤ) * ((Q : ℤ) + sgn * (r : ℤ)) -
      sgn * (N₁ : ℤ) * (r : ℤ) * ((uSet Fq FQ N α b j N₁).card : ℤ)
    ((q ^ b * N : ℕ) : ℤ) ∣ num ∧
      TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) =
        (num / ((q ^ b * N : ℕ) : ℤ)).toNat ∧
      ((TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) : ℝ) =
        (((q ^ b - 1 : ℕ) : ℝ) * ((Q : ℝ) + (sgn : ℝ) * Real.sqrt Q) -
          (sgn : ℝ) * (N₁ : ℝ) * Real.sqrt Q * ((uSet Fq FQ N α b j N₁).card : ℝ)) /
            ((q ^ b * N : ℕ) : ℝ)) := by
  classical
  intro q Q j num
  have hN1_spec := n1Param_dvd_and_pos Fq FQ hN
  rw [hN1] at hN1_spec
  have hN1_dvd : N₁ ∣ Q - 1 := hN1_spec.2.2.1
  have hN1_pos : 0 < N₁ := hN1_spec.2.2.2
  have hN_pos : 0 < N := (pos_of_dvd_card_sub_one hN).1
  have hq_pos : 0 < q := Fintype.card_pos
  have hQ_pos : 1 ≤ Q := Fintype.card_pos
  have hqb_pos : 1 ≤ q ^ b := Nat.one_le_pow b q hq_pos
  have hden_pos : 0 < q ^ b * N := Nat.mul_pos (pow_pos hq_pos b) hN_pos
  have hj_lt : j < N₁ := Nat.mod_lt _ hN1_pos
  have hij_mod : (i + j) % N₁ = j₀ := by
    have h1 : i % N₁ < N₁ := Nat.mod_lt i hN1_pos
    have hadd : (i % N₁ + (N₁ + j₀ - i % N₁) % N₁) % N₁ =
        (i % N₁ + (N₁ + j₀ - i % N₁)) % N₁ := by
      have hm := (Nat.add_mod (i % N₁) (N₁ + j₀ - i % N₁) N₁).symm
      rwa [Nat.mod_eq_of_lt h1] at hm
    have hsum : i % N₁ + (N₁ + j₀ - i % N₁) = N₁ + j₀ := by omega
    rw [Nat.add_mod, Nat.mod_mod, hadd, hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hj₀]
  have hβ' : β ∈ cyclotomicClass FQ (n1Param Fq FQ N) α i := hN1.symm ▸ hβ
  have hwt := bSymbolWeight_irrCyclicWord_eq_sum_card_uSet p hN hα hb hbk hβ'
  rw [hN1] at hwt
  have hsum_u : ∑ k ∈ Finset.range N₁, ((uSet Fq FQ N α b k N₁).card : ℂ) =
      ((q ^ b - 1 : ℕ) : ℂ) := by
    have hsu := sum_card_uSet_eq hN hα hbk
    rw [hN1] at hsu
    exact_mod_cast hsu
  have hgp_val : ∀ k ∈ Finset.range N₁,
      gaussianPeriod p FQ N₁ α (i + k) =
        if k = j then (-1 + (sgn : ℂ) * ((N₁ : ℂ) - 1) * (r : ℂ)) / (N₁ : ℂ)
        else (-1 - (sgn : ℂ) * (r : ℂ)) / (N₁ : ℂ) := by
    intro k hk
    have hk_lt : k < N₁ := Finset.mem_range.mp hk
    rw [← gaussianPeriod_mod p hα hN1_dvd (i + k)]
    split_ifs with hkj
    · subst hkj; rwa [hij_mod]
    · refine hgp_ne ((i + k) % N₁) (Nat.mod_lt _ hN1_pos) fun heq ↦ hkj ?_
      have hmod : i + k ≡ i + j [MOD N₁] := by rw [Nat.ModEq, heq, hij_mod]
      exact (Nat.ModEq.add_left_cancel' i hmod).eq_of_lt_of_lt hk_lt hj_lt
  have hsum_gp : ∑ k ∈ Finset.range N₁,
      ((uSet Fq FQ N α b k N₁).card : ℂ) * gaussianPeriod p FQ N₁ α (i + k) =
      (-((q ^ b - 1 : ℕ) : ℂ) + (sgn : ℂ) * (r : ℂ) *
        (((uSet Fq FQ N α b j N₁).card : ℂ) * (N₁ : ℂ) - ((q ^ b - 1 : ℕ) : ℂ))) /
        (N₁ : ℂ) := by
    have hrew : ∑ k ∈ Finset.range N₁,
        ((uSet Fq FQ N α b k N₁).card : ℂ) * gaussianPeriod p FQ N₁ α (i + k) =
        ∑ k ∈ Finset.range N₁, ((uSet Fq FQ N α b k N₁).card : ℂ) *
          ((-1 - (sgn : ℂ) * (r : ℂ)) / (N₁ : ℂ) +
            if k = j then (sgn : ℂ) * (r : ℂ) else 0) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hgp_val k hk]
      have hN1_ne : (N₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN1_pos.ne'
      split_ifs <;> · field_simp; ring
    rw [hrew]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_u]
    rw [Finset.sum_eq_single j (fun k _ hne ↦ by simp [hne])
      (fun hm ↦ absurd (Finset.mem_range.mpr hj_lt) hm)]
    simp only [↓reduceIte]
    have hN1_ne : (N₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN1_pos.ne'
    field_simp
    ring
  rw [hsum_gp] at hwt
  have hN1_ne : (N₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN1_pos.ne'
  have hden_ne : ((q ^ b * N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
  have hwt_C : ((TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) : ℕ) : ℂ) =
      (num : ℂ) / ((q ^ b * N : ℕ) : ℂ) := by
    rw [hwt]
    dsimp [num]
    rw [show Fintype.card Fq = q from rfl, show Fintype.card FQ = Q from rfl]
    push_cast [hqb_pos, hQ_pos]
    field_simp
    ring
  have hmul_C : ((TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) : ℤ) : ℂ) *
      (((q ^ b * N : ℕ) : ℤ) : ℂ) = (num : ℂ) := by
    have := congrArg (· * ((q ^ b * N : ℕ) : ℂ)) hwt_C
    rw [div_mul_cancel₀ _ hden_ne] at this
    simpa only [Int.cast_natCast] using this
  have hmul_Z : (TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) : ℤ) *
      ((q ^ b * N : ℕ) : ℤ) = num := by
    exact_mod_cast hmul_C
  have hdvd : ((q ^ b * N : ℕ) : ℤ) ∣ num :=
    ⟨TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β), hmul_Z.symm.trans (mul_comm _ _)⟩
  have hdiv : num / ((q ^ b * N : ℕ) : ℤ) =
      (TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) : ℤ) :=
    Int.ediv_eq_of_eq_mul_left (Int.natCast_ne_zero.mpr hden_pos.ne') hmul_Z.symm
  have hsqrt : Real.sqrt (Q : ℝ) = (r : ℝ) := by
    have hr : (Q : ℝ) = (r : ℝ) ^ 2 := by exact_mod_cast hr_sq.symm
    rw [hr, Real.sqrt_sq (Nat.cast_nonneg r)]
  have hwt_R : (TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) : ℝ) =
      (num : ℝ) / ((q ^ b * N : ℕ) : ℝ) := by
    have hmul_R : ((TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) : ℝ)) *
        ((q ^ b * N : ℕ) : ℝ) = (num : ℝ) := by exact_mod_cast hmul_Z
    exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr hden_pos.ne') hmul_R
  refine ⟨hdvd, by rw [hdiv, Int.toNat_natCast], ?_⟩
  rw [hwt_R, hsqrt]
  dsimp [num]
  push_cast [hqb_pos]
  ring

/-- Evaluating `TauCeti.bSymbolWeightPolynomial b (irrCyclicCode ...)` at `1` yields `q ^ k₀`. -/
lemma eval_one_bSymbolWeightPolynomial_irrCyclicCode {Fq FQ : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Field FQ] [Fintype FQ] [Algebra Fq FQ] {N b : ℕ}
    (hN : N ∣ Fintype.card FQ - 1) {α : FQˣ} (hα : IsPrimitiveElem α) :
    (TauCeti.bSymbolWeightPolynomial b
      (irrCyclicCode Fq FQ N α : Set (Fin ((Fintype.card FQ - 1) / N) → Fq))).eval 1 =
      ((Fintype.card Fq ^ qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N) : ℕ) : ℤ) := by
  classical
  set n := (Fintype.card FQ - 1) / N
  let C : Finset (Fin n → Fq) := Finset.univ.filter fun x ↦
    x ∈ (irrCyclicCode Fq FQ N α : Set (Fin n → Fq))
  rw [TauCeti.bSymbolWeightPolynomial_def, Polynomial.eval_finsetSum]
  simp_rw [Polynomial.eval_monomial, one_pow, mul_one, TauCeti.bSymbolWeightDistribution_def]
  have hfib : ∀ w,
      Nat.card {x : Fin n → Fq //
        x ∈ (irrCyclicCode Fq FQ N α : Set (Fin n → Fq)) ∧ TauCeti.bSymbolWeight b x = w} =
        (C.filter fun x ↦ TauCeti.bSymbolWeight b x = w).card := fun w ↦ by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun ⟨x, hx1, hx2⟩ ↦
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩, hx2⟩⟩,
      fun ⟨x, hx⟩ ↦ ⟨x, (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2,
        (Finset.mem_filter.mp hx).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Finset.sum_congr rfl fun w _ ↦ congrArg (Nat.cast (R := ℤ)) (hfib w)]
  rw [← Nat.cast_sum,
    ← Finset.card_eq_sum_card_fiberwise (f := fun x ↦ TauCeti.bSymbolWeight b x)
      (fun x _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (TauCeti.bSymbolWeight_le b x)))]
  congr 1
  have hcard_C : Nat.card (irrCyclicCode Fq FQ N α) = C.card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe C]
    refine Fintype.card_congr ⟨fun ⟨x, hx⟩ ↦
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩,
      fun ⟨x, hx⟩ ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← hcard_C]
  have _ : FiniteDimensional Fq (irrCyclicCode Fq FQ N α) := Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K := Fq) (V := irrCyclicCode Fq FQ N α),
    Nat.card_eq_fintype_card, finrank_irrCyclicCode hα hN]

end SharedHelpers

/-! ### Section 3.1 (`N₁ = 2`):  (`L648–685`) and  (`L686–722`) -/

section CaseN1Two

/-- Projective subset `\mathcal{P}(b) ⊆ F_Q^*` (, `L650–656`, repairing
`(x₁,...,x_j) ∈ F_q^j` in `L653` to `(x₁,...,x_{b-j}) ∈ F_q^{b-j}`). -/
def pSet (Fq FQ : Type*) [Field Fq] [Fintype Fq] [Field FQ] [DecidableEq FQ]
    [Algebra Fq FQ] (N : ℕ) (α : FQˣ) (b : ℕ) : Finset FQ :=
  (Finset.Icc 1 b).biUnion fun j ↦
    (Finset.univ : Finset (Fin (b - j) → Fq)).image fun x ↦
      ((α : FQ) ^ N) ^ (j - 1) +
        ∑ t : Fin (b - j), algebraMap Fq FQ (x t) * ((α : FQ) ^ N) ^ (j + t.1)

/-- Definitional expansion of `pSet`. -/
theorem pSet_def (Fq FQ : Type*) [Field Fq] [Fintype Fq] [Field FQ] [DecidableEq FQ]
    [Algebra Fq FQ] (N : ℕ) (α : FQˣ) (b : ℕ) :
    pSet Fq FQ N α b = (Finset.Icc 1 b).biUnion fun j ↦
      (Finset.univ : Finset (Fin (b - j) → Fq)).image fun x ↦
        ((α : FQ) ^ N) ^ (j - 1) +
          ∑ t : Fin (b - j), algebraMap Fq FQ (x t) * ((α : FQ) ^ N) ^ (j + t.1) := by rfl

/-- Membership characterization for `pSet`. -/
@[simp, grind =]
theorem mem_pSet_iff {Fq FQ : Type*} [Field Fq] [Fintype Fq] [Field FQ] [DecidableEq FQ]
    [Algebra Fq FQ] {N : ℕ} {α : FQˣ} {b : ℕ} {y : FQ} :
    y ∈ pSet Fq FQ N α b ↔
      ∃ j ∈ Finset.Icc 1 b, ∃ x : Fin (b - j) → Fq,
        ((α : FQ) ^ N) ^ (j - 1) +
          ∑ t : Fin (b - j), algebraMap Fq FQ (x t) * ((α : FQ) ^ N) ^ (j + t.1) = y := by
  rw [pSet_def, Finset.mem_biUnion]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

/-- The invariant `μ(b)` counting squares in `\mathcal{P}(b) ⊆ F_Q^*` (,
`L657`). -/
def muParam (Fq FQ : Type*) [Field Fq] [Fintype Fq] [Field FQ] [Fintype FQ] [DecidableEq FQ]
    [Algebra Fq FQ] (N : ℕ) (α : FQˣ) (b : ℕ) : ℕ :=
  ((pSet Fq FQ N α b).filter fun x ↦ x ∈ cyclotomicClass FQ 2 α 0).card

/-- Definitional expansion of `muParam`. -/
theorem muParam_def (Fq FQ : Type*) [Field Fq] [Fintype Fq] [Field FQ] [Fintype FQ]
    [DecidableEq FQ] [Algebra Fq FQ] (N : ℕ) (α : FQˣ) (b : ℕ) :
    muParam Fq FQ N α b =
      ((pSet Fq FQ N α b).filter fun x ↦ x ∈ cyclotomicClass FQ 2 α 0).card := by rfl

/-- When `2 ∣ |FQ| - 1` and `α` is primitive, `x ∈ C_0^{(2, Q)}` iff `x` is a nonzero square. -/
theorem mem_cyclotomicClass_two_zero_iff_isSquare {FQ : Type*} [Field FQ] [Fintype FQ]
    [DecidableEq FQ] {α : FQˣ} (hα : IsPrimitiveElem α) (h2 : 2 ∣ Fintype.card FQ - 1)
    {x : FQ} :
    x ∈ cyclotomicClass FQ 2 α 0 ↔ x ≠ 0 ∧ IsSquare x := by
  rw [mem_cyclotomicClass_iff hα h2]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨pow_ne_zero _ α.ne_zero, ⟨(α : FQ) ^ t, ?_⟩⟩
    rw [zero_add, mul_comm, pow_mul, sq]
  · rintro ⟨hx0, ⟨z, rfl⟩⟩
    have hz0 : z ≠ 0 := fun h0 ↦ hx0 (by rw [h0, zero_mul])
    obtain ⟨k, _, hk⟩ := hα.exists_pow_eq (Units.mk0 z hz0)
    refine ⟨k, ?_⟩
    have hzk : (α : FQ) ^ k = z := by simpa using congrArg Units.val hk
    rw [zero_add, mul_comm 2 k, pow_mul, hzk, sq]

private def pTuple {Fq : Type*} [Field Fq] {b : ℕ} (j : Fin b) (x : Fin (b - 1 - j.1) → Fq) :
    Fin b → Fq :=
  fun r ↦ if hlt : r.1 < j.1 then 0 else if heq : r.1 = j.1 then 1 else
    x ⟨r.1 - j.1 - 1, by omega⟩

private lemma pTuple_ne_zero {Fq : Type*} [Field Fq] {b : ℕ} (j : Fin b)
    (x : Fin (b - 1 - j.1) → Fq) : pTuple j x ≠ 0 := fun h0 ↦ by
  have hj := congrFun h0 j
  simp [pTuple] at hj

private lemma eval_pTuple {Fq FQ : Type*} [Field Fq] [Field FQ] [Algebra Fq FQ]
    (θ : FQ) {b : ℕ} (j : Fin b) (x : Fin (b - 1 - j.1) → Fq) :
    (∑ r : Fin b, algebraMap Fq FQ (pTuple j x r) * θ ^ r.1) =
      θ ^ j.1 + ∑ t : Fin (b - 1 - j.1), algebraMap Fq FQ (x t) * θ ^ (j.1 + 1 + t.1) := by
  let f : ℕ → FQ := fun r ↦ if h : r < b then algebraMap Fq FQ (pTuple j x ⟨r, h⟩) * θ ^ r else 0
  have hf_sum : ∑ r : Fin b, algebraMap Fq FQ (pTuple j x r) * θ ^ r.1 =
      ∑ r ∈ Finset.range b, f r := by
    rw [← Fin.sum_univ_eq_sum_range f b]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [f, r.2]
  rw [hf_sum, ← Nat.Ico_zero_eq_range,
    ← Finset.sum_Ico_consecutive f (Nat.zero_le j.1) j.2.le,
    Finset.sum_eq_sum_Ico_succ_bot j.2]
  have h1 : ∑ r ∈ Finset.Ico 0 j.1, f r = 0 := Finset.sum_eq_zero fun r hr ↦ by
    have hrj : r < j.1 := (Finset.mem_Ico.mp hr).2
    simp [f, lt_trans hrj j.2, pTuple, hrj]
  have h2 : f j.1 = θ ^ j.1 := by simp [f, j.2, pTuple]
  have h3 : ∑ k ∈ Finset.Ico (j.1 + 1) b, f k =
      ∑ t : Fin (b - 1 - j.1), algebraMap Fq FQ (x t) * θ ^ (j.1 + 1 + t.1) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hdim : b - (j.1 + 1) = b - 1 - j.1 := by omega
    rw [hdim, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have htb : j.1 + 1 + t.1 < b := by omega
    have hn1 : ¬ (j.1 + 1 + t.1 < j.1) := by omega
    have hn2 : j.1 + 1 + t.1 ≠ j.1 := by omega
    simp only [f, htb, ↓reduceDIte, pTuple, hn1, hn2]
    rw [show (⟨j.1 + 1 + t.1 - j.1 - 1, by omega⟩ : Fin (b - 1 - j.1)) = t from
      Fin.ext (by dsimp; omega)]
  rw [h1, h2, h3, zero_add]

private lemma exists_smul_pTuple_of_ne_zero {Fq : Type*} [Field Fq] {b : ℕ} {u : Fin b → Fq}
    (hu : u ≠ 0) :
    ∃ (c : Fqˣ) (j : Fin b) (x : Fin (b - 1 - j.1) → Fq), u = (c : Fq) • pTuple j x := by
  classical
  let S := Finset.univ.filter fun r : Fin b ↦ u r ≠ 0
  have hS : S.Nonempty := by
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hu
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
  let j := S.min' hS
  have huj : u j ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  let c : Fqˣ := Units.mk0 (u j) huj
  let x : Fin (b - 1 - j.1) → Fq := fun t ↦ (c : Fq)⁻¹ * u ⟨j.1 + 1 + t.1, by omega⟩
  refine ⟨c, j, x, ?_⟩
  ext r
  simp only [Pi.smul_apply, smul_eq_mul, pTuple]
  rcases Nat.lt_trichotomy r.1 j.1 with hlt | heq | hgt
  · simp only [hlt, ↓reduceDIte, mul_zero]
    by_contra hr0
    exact absurd hlt
      (not_lt.mpr (Finset.min'_le S r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0⟩)))
  · have hrj : r = j := Fin.ext heq; subst hrj; simp [c]
  · have h1 : ¬ r.1 < j.1 := by omega
    have h2 : r.1 ≠ j.1 := by omega
    simp only [h1, ↓reduceDIte, h2, x]
    rw [show (⟨j.1 + 1 + (r.1 - j.1 - 1), by omega⟩ : Fin b) = r from Fin.ext (by dsimp; omega),
      mul_inv_cancel_left₀ c.ne_zero]

private lemma smul_pTuple_injective {Fq : Type*} [Field Fq] {b : ℕ} :
    Function.Injective (fun p : Fqˣ × (j : Fin b) × (Fin (b - 1 - j.1) → Fq) ↦
      (p.1 : Fq) • pTuple p.2.1 p.2.2) := by
  rintro ⟨c₁, j₁, x₁⟩ ⟨c₂, j₂, x₂⟩ heq
  have hj_eq : j₁ = j₂ := by
    have h1 := congrFun heq j₁
    have h2 := congrFun heq j₂
    simp only [Pi.smul_apply, smul_eq_mul, pTuple, lt_self_iff_false, ↓reduceDIte] at h1 h2
    have h12 : ¬ j₁.1 < j₂.1 := fun hlt ↦ by
      simp only [hlt, ↓reduceDIte, mul_zero] at h1; simp at h1
    have h21 : ¬ j₂.1 < j₁.1 := fun hlt ↦ by
      simp only [hlt, ↓reduceDIte, mul_zero] at h2; exact c₂.ne_zero (by simpa using h2.symm)
    exact Fin.ext (by omega)
  subst hj_eq
  have hc_eq : c₁ = c₂ := by
    have h1 := congrFun heq j₁
    simp only [Pi.smul_apply, smul_eq_mul, pTuple, lt_self_iff_false, ↓reduceDIte, mul_one] at h1
    exact Units.ext h1
  subst hc_eq
  have hx_eq : x₁ = x₂ := by
    ext t
    have hr := mul_left_cancel₀ c₁.ne_zero (congrFun heq ⟨j₁.1 + 1 + t.1, by omega⟩)
    have hn1 : ¬ (j₁.1 + 1 + t.1 < j₁.1) := by omega
    have hn2 : j₁.1 + 1 + t.1 ≠ j₁.1 := by omega
    simp only [pTuple, hn1, ↓reduceDIte, hn2] at hr
    simpa only [show (⟨j₁.1 + 1 + t.1 - j₁.1 - 1, by omega⟩ : Fin (b - 1 - j₁.1)) = t from
      Fin.ext (by dsimp; omega)] using hr
  subst hx_eq; rfl

private lemma pTuple_injective {Fq : Type*} [Field Fq] {b : ℕ} :
    Function.Injective (fun p : (j : Fin b) × (Fin (b - 1 - j.1) → Fq) ↦ pTuple p.1 p.2) :=
  fun p₁ p₂ h ↦ congrArg Prod.snd (smul_pTuple_injective (a₁ := (1, p₁)) (a₂ := (1, p₂))
    (by simpa only [Units.val_one, one_smul] using h))

private lemma pSet_eq_image_pTuple {Fq FQ : Type*} [Field Fq] [Fintype Fq] [Field FQ]
    [DecidableEq FQ] [Algebra Fq FQ] (N : ℕ) (α : FQˣ) (b : ℕ) :
    pSet Fq FQ N α b = Finset.univ.image (fun p : (j : Fin b) × (Fin (b - 1 - j.1) → Fq) ↦
      ∑ r : Fin b, algebraMap Fq FQ (pTuple p.1 p.2 r) * ((α : FQ) ^ N) ^ r.1) := by
  ext y
  rw [mem_pSet_iff, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, x, hy⟩
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjb : j ≤ b := (Finset.mem_Icc.mp hj).2
    let j0 : Fin b := ⟨j - 1, by omega⟩
    have hdim : b - 1 - j0.1 = b - j := by dsimp [j0]; omega
    let x0 : Fin (b - 1 - j0.1) → Fq := fun t ↦ x (Fin.cast hdim t)
    refine ⟨⟨j0, x0⟩, Finset.mem_univ _, ?_⟩
    rw [eval_pTuple, ← hy, ← Equiv.sum_comp (finCongr hdim)]
    have hj_eq : j0.1 + 1 = j := by dsimp [j0]; omega
    simp [j0, x0, hj_eq]
  · rintro ⟨⟨j0, x0⟩, _, hy⟩
    have hdim : b - (j0.1 + 1) = b - 1 - j0.1 := by omega
    refine ⟨j0.1 + 1, Finset.mem_Icc.mpr ⟨by omega, j0.2⟩, fun t ↦ x0 (Fin.cast hdim t), ?_⟩
    rw [← hy, eval_pTuple, Nat.add_sub_cancel, ← Equiv.sum_comp (finCongr hdim)]
    rfl

/-- For `1 ≤ b ≤ k₀`, `(pSet Fq FQ N α b).card = (q ^ b - 1) / (q - 1)` (,
`L650`). -/
theorem card_pSet_eq {Fq FQ : Type*} [Field Fq] [Fintype Fq] [Field FQ] [Fintype FQ]
    [DecidableEq FQ] [Algebra Fq FQ] {N b : ℕ} (hN : N ∣ Fintype.card FQ - 1)
    {α : FQˣ} (hα : IsPrimitiveElem α)
    (hbk : b ≤ qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N)) :
    (pSet Fq FQ N α b).card = (Fintype.card Fq ^ b - 1) / (Fintype.card Fq - 1) := by
  classical
  set q := Fintype.card Fq
  have hq : 1 < q := Fintype.one_lt_card
  let eval : (Fin b → Fq) → FQ := fun u ↦ ∑ r : Fin b, algebraMap Fq FQ (u r) * ((α : FQ) ^ N) ^ r.1
  have heval_inj : Function.Injective eval := fun u₁ u₂ h ↦ by
    have h0 : eval (u₁ - u₂) = 0 := by
      simp only [eval, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
      exact h
    exact sub_eq_zero.mp ((sum_algebraMap_mul_pow_eq_zero_iff hN hα hbk (u₁ - u₂)).mp h0)
  rw [pSet_eq_image_pTuple, show (fun p : (j : Fin b) × (Fin (b - 1 - j.1) → Fq) ↦
      ∑ r : Fin b, algebraMap Fq FQ (pTuple p.1 p.2 r) * ((α : FQ) ^ N) ^ r.1) =
    eval ∘ (fun p ↦ pTuple p.1 p.2) from rfl,
    Finset.card_image_of_injective _ (heval_inj.comp pTuple_injective),
    Finset.card_univ, Fintype.card_sigma]
  simp_rw [Fintype.card_fun, Fintype.card_fin]
  have hsum : ∑ j : Fin b, q ^ (b - 1 - j.1) = ∑ k ∈ Finset.range b, q ^ k := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ q ^ (b - 1 - j))]
    exact Finset.sum_bij (fun j _ ↦ b - 1 - j)
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        have h1 := Finset.mem_range.mp hj₁; have h2 := Finset.mem_range.mp hj₂; omega)
      (fun k hk ↦ ⟨b - 1 - k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega),
        by have := Finset.mem_range.mp hk; omega⟩) (fun _ _ ↦ rfl)
  rw [hsum]
  have hgeom : (q - 1) * ∑ k ∈ Finset.range b, q ^ k = q ^ b - 1 := by
    have hz : ((q : ℤ) - 1) * ∑ k ∈ Finset.range b, (q : ℤ) ^ k = (q : ℤ) ^ b - 1 := by
      rw [mul_comm]; exact geom_sum_mul (q : ℤ) b
    zify [hq.le, Nat.one_le_pow b q (by omega)]; exact hz
  rw [← hgeom, Nat.mul_div_cancel_left _ (by omega)]

/-- When `N₁ = 2` and `1 ≤ b ≤ k₀`, `#U(b, 0, 2) = (q - 1) * μ(b)` (`main.tex:685`). -/
theorem card_uSet_zero_two_eq_mul_muParam {Fq FQ : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Field FQ] [Fintype FQ] [DecidableEq FQ] [Algebra Fq FQ] {N b : ℕ}
    (hN : N ∣ Fintype.card FQ - 1) (hN1 : n1Param Fq FQ N = 2) {α : FQˣ}
    (hα : IsPrimitiveElem α)
    (hbk : b ≤ qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N)) :
    (uSet Fq FQ N α b 0 2).card = (Fintype.card Fq - 1) * muParam Fq FQ N α b := by
  classical
  have hN1_spec := n1Param_dvd_and_pos Fq FQ hN
  rw [hN1] at hN1_spec
  have h2 : 2 ∣ Fintype.card FQ - 1 := hN1_spec.2.2.1
  let eval : (Fin b → Fq) → FQ := fun u ↦ ∑ r : Fin b, algebraMap Fq FQ (u r) * ((α : FQ) ^ N) ^ r.1
  have heval_inj : Function.Injective eval := fun u₁ u₂ h ↦ by
    have h0 : eval (u₁ - u₂) = 0 := by
      simp only [eval, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
      exact h
    exact sub_eq_zero.mp ((sum_algebraMap_mul_pow_eq_zero_iff hN hα hbk (u₁ - u₂)).mp h0)
  let PSub := (Finset.univ : Finset ((j : Fin b) × (Fin (b - 1 - j.1) → Fq))).filter
    fun p ↦ eval (pTuple p.1 p.2) ∈ cyclotomicClass FQ 2 α 0
  have hmu_card : muParam Fq FQ N α b = PSub.card := by
    have hfilt : (pSet Fq FQ N α b).filter (· ∈ cyclotomicClass FQ 2 α 0) =
        PSub.image (fun p ↦ eval (pTuple p.1 p.2)) := by
      rw [pSet_eq_image_pTuple]
      ext y
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, PSub, eval]
      exact ⟨fun ⟨⟨p, hp⟩, hy⟩ ↦ ⟨p, hp ▸ hy, hp⟩, fun ⟨p, hp, hy⟩ ↦ ⟨⟨p, hy⟩, hy ▸ hp⟩⟩
    rw [muParam_def, hfilt,
      Finset.card_image_of_injective _ (fun p₁ p₂ h ↦ pTuple_injective (heval_inj h))]
  have hu_card : ((Finset.univ : Finset Fqˣ) ×ˢ PSub).card = (uSet Fq FQ N α b 0 2).card := by
    refine Finset.card_bij (fun p _ ↦ (p.1 : Fq) • pTuple p.2.1 p.2.2) ?_
      (fun _ _ _ _ h ↦ smul_pTuple_injective h) ?_
    · rintro ⟨c, ⟨j, x⟩⟩ hp
      have hp_mem := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
      refine mem_uSet_iff.mpr ⟨?_, ?_⟩
      · intro h0
        exact pTuple_ne_zero j x ((smul_eq_zero.mp h0).resolve_left c.ne_zero)
      · have heval_smul : (∑ r : Fin b,
            algebraMap Fq FQ (((c : Fq) • pTuple j x) r) * ((α : FQ) ^ N) ^ r.1) =
            algebraMap Fq FQ (c : Fq) * eval (pTuple j x) := by
          simp only [eval, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum]
        rw [heval_smul]
        have hc_mem : algebraMap Fq FQ (c : Fq) ∈ cyclotomicClass FQ 2 α 0 := by
          have hm := algebraMap_mem_cyclotomicClass_zero (Fq := Fq) (FQ := FQ) hN hα c.ne_zero
          rwa [hN1] at hm
        simpa only [zero_add] using cyclotomicClass_mul_mem hα h2 hc_mem hp_mem
    · intro u hu
      obtain ⟨hu0, hmem⟩ := mem_uSet_iff.mp hu
      obtain ⟨c, j, x, rfl⟩ := exists_smul_pTuple_of_ne_zero hu0
      have heval_smul : eval ((c : Fq) • pTuple j x) =
          algebraMap Fq FQ (c : Fq) * eval (pTuple j x) := by
        simp only [eval, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum]
      have hc_mem : algebraMap Fq FQ (c : Fq) ∈ cyclotomicClass FQ 2 α 0 := by
        have hm := algebraMap_mem_cyclotomicClass_zero (Fq := Fq) (FQ := FQ) hN hα c.ne_zero
        rwa [hN1] at hm
      have hpy_nz : eval (pTuple j x) ≠ 0 := fun h0 ↦
        pTuple_ne_zero j x ((sum_algebraMap_mul_pow_eq_zero_iff hN hα hbk _).mp h0)
      have hpy_bi : eval (pTuple j x) ∈
          (Finset.range 2).biUnion (cyclotomicClass FQ 2 α) := by
        rw [biUnion_cyclotomicClass_eq_erase_zero hα h2]
        exact Finset.mem_erase.mpr ⟨hpy_nz, Finset.mem_univ _⟩
      obtain ⟨i, hi, hpy_i⟩ := Finset.mem_biUnion.mp hpy_bi
      have hi_lt : i < 2 := Finset.mem_range.mp hi
      have hprod : eval ((c : Fq) • pTuple j x) ∈ cyclotomicClass FQ 2 α i := by
        rw [heval_smul]
        simpa only [zero_add] using cyclotomicClass_mul_mem hα h2 hc_mem hpy_i
      have hi0 : i = 0 := by
        by_contra hne
        exact Finset.disjoint_left.mp (disjoint_cyclotomicClass hα h2 hi_lt (by norm_num) hne)
          hprod hmem
      have hp_mem : eval (pTuple j x) ∈ cyclotomicClass FQ 2 α 0 := by rwa [← hi0]
      exact ⟨⟨c, ⟨j, x⟩⟩, Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_mem⟩⟩, rfl⟩
  rw [← hu_card, Finset.card_product, Finset.card_univ, Fintype.card_units, hmu_card]

private lemma sum_pow_odd_mod_two' (q m : ℕ) (hq : q % 2 = 1) :
    (∑ i ∈ Finset.range m, q ^ i) % 2 = m % 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hq, one_pow]
    omega

/-- When `N₁ = 2`, `m = [FQ : Fq]` is even and both `|FQ|` and `|Fq|` are odd. -/
theorem even_finrank_and_odd_card_of_n1Param_eq_two {Fq FQ : Type*} [Field Fq] [Fintype Fq]
    [Field FQ] [Fintype FQ] [Algebra Fq FQ] {N : ℕ} (hN : N ∣ Fintype.card FQ - 1)
    (hN1 : n1Param Fq FQ N = 2) :
    Even (Module.finrank Fq FQ) ∧ Odd (Fintype.card FQ) ∧ Odd (Fintype.card Fq) := by
  obtain ⟨_, hdsub, hdQ1, _⟩ := n1Param_dvd_and_pos Fq FQ hN
  rw [hN1] at hdsub hdQ1
  have hQ_odd : Odd (Fintype.card FQ) := by
    obtain ⟨t, ht⟩ := hdQ1
    have hQ_pos : 0 < Fintype.card FQ := Fintype.card_pos
    exact ⟨t, by omega⟩
  obtain ⟨hcard, hm_pos⟩ := card_eq_pow_finrank Fq FQ
  set q := Fintype.card Fq
  set Q := Fintype.card FQ
  set m := Module.finrank Fq FQ
  have hq_odd : Odd q := by
    rw [Nat.odd_iff]
    by_contra hne
    have hq2 : 2 ∣ q := by omega
    have hQ2 : 2 ∣ Q := by
      rw [hcard]
      exact dvd_trans hq2 (dvd_pow_self q hm_pos.ne')
    obtain ⟨k, hk⟩ := hQ_odd
    omega
  have hq1_dvd : q - 1 ∣ Q - 1 := by
    rw [hcard]
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 m
  have hgeom : ((q : ℤ) - 1) * ∑ i ∈ Finset.range m, (q : ℤ) ^ i = (q : ℤ) ^ m - 1 := by
    rw [mul_comm]
    exact geom_sum_mul (q : ℤ) m
  have hq1_pos_le : 1 ≤ q := Fintype.card_pos
  have hQ1_pos_le : 1 ≤ Q := Fintype.card_pos
  have hdivZ : ((q : ℤ) - 1) * (((Q - 1) / (q - 1) : ℕ) : ℤ) = (q : ℤ) ^ m - 1 := by
    have hmul : (q - 1) * ((Q - 1) / (q - 1)) = Q - 1 := Nat.mul_div_cancel' hq1_dvd
    zify [hq1_pos_le, hQ1_pos_le] at hmul ⊢
    rw [hmul, hcard]
    push_cast
    rfl
  have hq_gt_one : 1 < q := Fintype.one_lt_card
  have hsumZ : (((Q - 1) / (q - 1) : ℕ) : ℤ) = ∑ i ∈ Finset.range m, (q : ℤ) ^ i :=
    mul_left_cancel₀ (by omega : (q : ℤ) - 1 ≠ 0) (hdivZ.trans hgeom.symm)
  have hsumN : (Q - 1) / (q - 1) = ∑ i ∈ Finset.range m, q ^ i := by
    exact_mod_cast hsumZ
  have hm_even : Even m := by
    rw [Nat.even_iff, ← sum_pow_odd_mod_two' q m (Nat.odd_iff.mp hq_odd), ← hsumN]
    exact Nat.dvd_iff_mod_eq_zero.mp hdsub
  exact ⟨hm_even, hQ_odd, hq_odd⟩

/-- **Theorem (, `main.tex:686–722`)**: when `N₁ = 2` and `1 ≤ b ≤ m`
(in particular `1 ≤ b ≤ m - 1`), `k₀ = m` and `m` are forced to hold with `m` even, and
`w_b(c(β))` takes the explicit integer and `ℝ` values `0, u₁, u₂` on `{0}, C_0^{(2, Q)},` and
`C_1^{(2, Q)}`. Both `p % 4 = 1` and `p % 4 = 3` branches hold via `(-1)^(sm - 1) = -1` in
`gaussianPeriod_two`. -/
theorem bSymbolWeight_irrCyclicWord_of_n1Param_eq_two (p s : ℕ) [NeZero p] {Fq FQ : Type*}
    [Field Fq] [Fintype Fq] [DecidableEq Fq] [Field FQ] [Fintype FQ] [DecidableEq FQ]
    [Algebra Fq FQ] [CharP FQ p] (hs : Fintype.card Fq = p ^ s) {N b : ℕ}
    (hN : N ∣ Fintype.card FQ - 1) (hN1 : n1Param Fq FQ N = 2) {α : FQˣ}
    (hα : IsPrimitiveElem α) (hb : 1 ≤ b) (hbm : b ≤ Module.finrank Fq FQ) :
    let q := Fintype.card Fq
    let Q := Fintype.card FQ
    let m := Module.finrank Fq FQ
    let r := q ^ (m / 2)
    let eSgn : ℤ := if p % 4 = 1 then 1 else (-1 : ℤ) ^ (s * m / 2)
    let u0Card : ℤ := ((uSet Fq FQ N α b 0 2).card : ℤ)
    let num1 : ℤ := ((q ^ b - 1 : ℕ) : ℤ) * ((Q : ℤ) - eSgn * (r : ℤ)) +
      2 * eSgn * (r : ℤ) * u0Card
    let num2 : ℤ := ((q ^ b - 1 : ℕ) : ℤ) * ((Q : ℤ) + eSgn * (r : ℤ)) -
      2 * eSgn * (r : ℤ) * u0Card
    let u1 : ℕ := (num1 / ((q ^ b * N : ℕ) : ℤ)).toNat
    let u2 : ℕ := (num2 / ((q ^ b * N : ℕ) : ℤ)).toNat
    ((q ^ b * N : ℕ) : ℤ) ∣ num1 ∧
    ((q ^ b * N : ℕ) : ℤ) ∣ num2 ∧
    (u1 : ℝ) = (((q ^ b - 1 : ℕ) : ℝ) * ((Q : ℝ) - (eSgn : ℝ) * Real.sqrt Q) +
      2 * (eSgn : ℝ) * Real.sqrt Q * ((uSet Fq FQ N α b 0 2).card : ℝ)) /
        ((q ^ b * N : ℕ) : ℝ) ∧
    (u2 : ℝ) = (((q ^ b - 1 : ℕ) : ℝ) * ((Q : ℝ) + (eSgn : ℝ) * Real.sqrt Q) -
      2 * (eSgn : ℝ) * Real.sqrt Q * ((uSet Fq FQ N α b 0 2).card : ℝ)) /
        ((q ^ b * N : ℕ) : ℝ) ∧
    TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α 0) = 0 ∧
    (∀ β ∈ cyclotomicClass FQ 2 α 0,
      TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) = u1) ∧
    (∀ β ∈ cyclotomicClass FQ 2 α 1,
      TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) = u2) := by
  intro q Q m r eSgn u0Card num1 num2 u1 u2
  have hk0 : qOrderMod q ((Q - 1) / N) = m :=
    qOrderMod_eq_finrank_of_n1Param_le_two Fq FQ hN (by omega)
  have hbk : b ≤ qOrderMod q ((Q - 1) / N) := by rw [hk0]; exact hbm
  obtain ⟨hm_even, hQ_odd, _⟩ :=
    even_finrank_and_odd_card_of_n1Param_eq_two (Fq := Fq) (FQ := FQ) hN hN1
  have h2 : 2 ∣ Q - 1 := by
    have hs' := n1Param_dvd_and_pos Fq FQ hN
    rw [hN1] at hs'; exact hs'.2.2.1
  obtain ⟨hcard_m, _⟩ := card_eq_pow_finrank Fq FQ
  have hcard_p : Fintype.card FQ = p ^ (s * m) := by rw [hcard_m, hs, ← pow_mul]
  have hr_sq : r ^ 2 = Q := by
    dsimp [r, Q]; rw [hcard_m, ← pow_mul]; congr 1; obtain ⟨t, ht⟩ := hm_even; omega
  have hsm_pos : 0 < s * m := Nat.pos_of_ne_zero fun h0 ↦
    Fintype.one_lt_card.ne' (by simpa [h0] using hcard_p)
  have hp_odd : Odd p := Nat.odd_iff.mpr (by
    by_contra hp2
    have h2Q : 2 ∣ Q := by
      change 2 ∣ Fintype.card FQ; rw [hcard_p]
      exact dvd_trans (by omega : 2 ∣ p) (dvd_pow_self p hsm_pos.ne')
    obtain ⟨k, hk⟩ := hQ_odd; omega)
  have hsm_even : Even (s * m) := hm_even.mul_left s
  have hpow_neg1 : (-1 : ℂ) ^ (s * m - 1) = -1 := by
    obtain ⟨t, ht⟩ := hsm_even
    exact Odd.neg_one_pow ⟨t - 1, by omega⟩
  have hIe : Complex.I ^ (s * m) = (-1 : ℂ) ^ (s * m / 2) := by
    obtain ⟨t, ht⟩ := hsm_even
    rw [show s * m = 2 * t by omega, show (2 * t) / 2 = t by omega, pow_mul, Complex.I_sq]
  have hgp := gaussianPeriod_two p hcard_p hα h2
  have hgp0 : gaussianPeriod p FQ 2 α 0 =
      (-1 + ((-eSgn : ℤ) : ℂ) * ((2 : ℂ) - 1) * (r : ℂ)) / (2 : ℂ) := by
    have hsqrt : (Real.sqrt (Q : ℝ) : ℂ) = (r : ℂ) := by
      have hr : (Q : ℝ) = (r : ℝ) ^ 2 := by exact_mod_cast hr_sq.symm
      rw [hr, Real.sqrt_sq (Nat.cast_nonneg r), Complex.ofReal_natCast]
    rcases (by have := Nat.odd_iff.mp hp_odd; omega : p % 4 = 1 ∨ p % 4 = 3) with hp1 | hp3
    · have hes : eSgn = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hp1 h
      rw [hgp.1 hp1, hpow_neg1, show (Fintype.card FQ : ℝ) = (Q : ℝ) from rfl, hsqrt, hes]
      push_cast; ring
    · have hes : eSgn = (-1 : ℤ) ^ (s * m / 2) := ite_eq_right_iff.mpr fun h ↦ by omega
      rw [hgp.2.1 hp3, hpow_neg1, hIe, show (Fintype.card FQ : ℝ) = (Q : ℝ) from rfl, hsqrt, hes]
      push_cast; ring
  have hgp1 : ∀ k < 2, k ≠ 0 →
      gaussianPeriod p FQ 2 α k = (-1 - ((-eSgn : ℤ) : ℂ) * (r : ℂ)) / (2 : ℂ) := by
    intro k hk hne
    have hk1 : k = 1 := by omega
    subst hk1
    rw [hgp.2.2, hgp0]
    ring
  have h1_mem0 : (1 : FQ) ∈ cyclotomicClass FQ 2 α 0 :=
    (mem_cyclotomicClass_iff hα h2).mpr ⟨0, by simp⟩
  have hα_mem1 : (α : FQ) ∈ cyclotomicClass FQ 2 α 1 :=
    (mem_cyclotomicClass_iff hα h2).mpr ⟨0, by simp⟩
  have hsum_u : (uSet Fq FQ N α b 0 2).card + (uSet Fq FQ N α b 1 2).card = q ^ b - 1 := by
    have hsu := sum_card_uSet_eq hN hα hbk
    rwa [hN1, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton] at hsu
  have hu1_cardZ : ((uSet Fq FQ N α b 1 2).card : ℤ) = ((q ^ b - 1 : ℕ) : ℤ) - u0Card := by
    have hz : u0Card + ((uSet Fq FQ N α b 1 2).card : ℤ) = ((q ^ b - 1 : ℕ) : ℤ) := by
      dsimp [u0Card]; exact_mod_cast hsum_u
    omega
  have hnum0 : (((q ^ b - 1 : ℕ) : ℤ) * ((Q : ℤ) + (-eSgn) * (r : ℤ)) -
      (-eSgn) * ((2 : ℕ) : ℤ) * (r : ℤ) *
        ((uSet Fq FQ N α b ((2 + 0 - 0 % 2) % 2) 2).card : ℤ)) = num1 := by
    rw [show (2 + 0 - 0 % 2) % 2 = 0 by norm_num]; dsimp [num1, u0Card]; ring
  have hnum1 : (((q ^ b - 1 : ℕ) : ℤ) * ((Q : ℤ) + (-eSgn) * (r : ℤ)) -
      (-eSgn) * ((2 : ℕ) : ℤ) * (r : ℤ) *
        ((uSet Fq FQ N α b ((2 + 0 - 1 % 2) % 2) 2).card : ℤ)) = num2 := by
    rw [show (2 + 0 - 1 % 2) % 2 = 1 by norm_num, hu1_cardZ]; dsimp [num2]; ring
  have h0_eq := bSymbolWeight_of_twoValued_gaussianPeriod p (-eSgn) hN hN1 hα hb hbk hr_sq
    (by norm_num : (0 : ℕ) < 2) hgp0 hgp1 (i := 0) h1_mem0
  have h1_eq := bSymbolWeight_of_twoValued_gaussianPeriod p (-eSgn) hN hN1 hα hb hbk hr_sq
    (by norm_num : (0 : ℕ) < 2) hgp0 hgp1 (i := 1) hα_mem1
  have hu1_R : (u1 : ℝ) = (((q ^ b - 1 : ℕ) : ℝ) * ((Q : ℝ) - (eSgn : ℝ) * Real.sqrt Q) +
      2 * (eSgn : ℝ) * Real.sqrt Q * ((uSet Fq FQ N α b 0 2).card : ℝ)) /
        ((q ^ b * N : ℕ) : ℝ) := by
    have hu1_eq : u1 = TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α 1) := by
      change (num1 / ((q ^ b * N : ℕ) : ℤ)).toNat = _; rw [← hnum0, h0_eq.2.1]
    rw [hu1_eq, h0_eq.2.2, show (2 + 0 - 0 % 2) % 2 = 0 by norm_num]; push_cast; ring
  have hu2_R : (u2 : ℝ) = (((q ^ b - 1 : ℕ) : ℝ) * ((Q : ℝ) + (eSgn : ℝ) * Real.sqrt Q) -
      2 * (eSgn : ℝ) * Real.sqrt Q * ((uSet Fq FQ N α b 0 2).card : ℝ)) /
        ((q ^ b * N : ℕ) : ℝ) := by
    have hu2_eq : u2 = TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α (α : FQ)) := by
      change (num2 / ((q ^ b * N : ℕ) : ℤ)).toNat = _; rw [← hnum1, h1_eq.2.1]
    have hu1_R' : ((uSet Fq FQ N α b 1 2).card : ℝ) =
        ((q ^ b - 1 : ℕ) : ℝ) - ((uSet Fq FQ N α b 0 2).card : ℝ) := by
      have hz : ((uSet Fq FQ N α b 0 2).card : ℝ) +
          ((uSet Fq FQ N α b 1 2).card : ℝ) = ((q ^ b - 1 : ℕ) : ℝ) := by exact_mod_cast hsum_u
      linarith
    rw [hu2_eq, h1_eq.2.2, show (2 + 0 - 1 % 2) % 2 = 1 by norm_num, hu1_R']; push_cast; ring
  refine ⟨hnum0 ▸ h0_eq.1, hnum1 ▸ h1_eq.1, hu1_R, hu2_R, by simp [TauCeti.bSymbolWeight_zero],
    fun β hβ ↦ ?_, fun β hβ ↦ ?_⟩
  · have hb0 := bSymbolWeight_of_twoValued_gaussianPeriod p (-eSgn) hN hN1 hα hb hbk hr_sq
      (by norm_num : (0 : ℕ) < 2) hgp0 hgp1 (i := 0) hβ
    change _ = (num1 / ((q ^ b * N : ℕ) : ℤ)).toNat; rw [← hnum0, hb0.2.1]
  · have hb1 := bSymbolWeight_of_twoValued_gaussianPeriod p (-eSgn) hN hN1 hα hb hbk hr_sq
      (by norm_num : (0 : ℕ) < 2) hgp0 hgp1 (i := 1) hβ
    change _ = (num2 / ((q ^ b * N : ℕ) : ℤ)).toNat; rw [← hnum1, hb1.2.1]

/-- **Theorem (, `main.tex:686–722`)**: complete $b$-symbol weight enumerator
`A_b(T) = 1 + ((Q - 1) / 2) (T^{u₁} + T^{u₂})` of `C(Q, N)` when `N₁ = 2` and `1 ≤ b ≤ m`. -/
theorem bSymbolWeightPolynomial_of_n1Param_eq_two (p s : ℕ) [NeZero p] {Fq FQ : Type*}
    [Field Fq] [Fintype Fq] [DecidableEq Fq] [Field FQ] [Fintype FQ] [DecidableEq FQ]
    [Algebra Fq FQ] [CharP FQ p] (hs : Fintype.card Fq = p ^ s) {N b : ℕ}
    (hN : N ∣ Fintype.card FQ - 1) (hN1 : n1Param Fq FQ N = 2) {α : FQˣ}
    (hα : IsPrimitiveElem α) (hb : 1 ≤ b) (hbm : b ≤ Module.finrank Fq FQ) :
    let q := Fintype.card Fq
    let Q := Fintype.card FQ
    let r := q ^ (Module.finrank Fq FQ / 2)
    let eSgn : ℤ := if p % 4 = 1 then 1 else (-1 : ℤ) ^ (s * Module.finrank Fq FQ / 2)
    let num1 : ℤ := ((q ^ b - 1 : ℕ) : ℤ) * ((Q : ℤ) - eSgn * (r : ℤ)) +
      2 * eSgn * (r : ℤ) * ((uSet Fq FQ N α b 0 2).card : ℤ)
    let num2 : ℤ := ((q ^ b - 1 : ℕ) : ℤ) * ((Q : ℤ) + eSgn * (r : ℤ)) -
      2 * eSgn * (r : ℤ) * ((uSet Fq FQ N α b 0 2).card : ℤ)
    let u1 : ℕ := (num1 / ((q ^ b * N : ℕ) : ℤ)).toNat
    let u2 : ℕ := (num2 / ((q ^ b * N : ℕ) : ℤ)).toNat
    TauCeti.bSymbolWeightPolynomial b
        (irrCyclicCode Fq FQ N α : Set (Fin ((Q - 1) / N) → Fq)) =
      1 + Polynomial.C (((Q - 1) / 2 : ℕ) : ℤ) *
        ((Polynomial.X : ℤ[X]) ^ u1 + Polynomial.X ^ u2) := by
  intro q Q r eSgn num1 num2 u1 u2
  have hk0 : qOrderMod q ((Q - 1) / N) = Module.finrank Fq FQ :=
    qOrderMod_eq_finrank_of_n1Param_le_two Fq FQ hN (by omega)
  have hthm := bSymbolWeight_irrCyclicWord_of_n1Param_eq_two p s hs hN hN1 hα hb hbm
  let u : ℕ → ℕ := fun i ↦ if i = 0 then u1 else u2
  have hu : ∀ i < n1Param Fq FQ N,
      ∀ β ∈ cyclotomicClass FQ (n1Param Fq FQ N) α i,
        TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) = u i := by
    intro i hi β hβ; rw [hN1] at hi hβ
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact hthm.2.2.2.2.2.1 β hβ
    · exact hthm.2.2.2.2.2.2 β hβ
  have hpoly := bSymbolWeightPolynomial_irrCyclicCode_eq hN hα hk0 u hu
  rwa [hN1, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton] at hpoly

/-- **Theorem (, `main.tex:648–684`)**: `μ(b)` form of the `N₁ = 2` $b$-symbol
weight enumerator for `1 ≤ b ≤ m`, deduced via `#U(b, 0, 2) = (q - 1) * μ(b)`. -/
theorem bSymbolWeightPolynomial_of_n1Param_eq_two_mu (p s : ℕ) [NeZero p] {Fq FQ : Type*}
    [Field Fq] [Fintype Fq] [DecidableEq Fq] [Field FQ] [Fintype FQ] [DecidableEq FQ]
    [Algebra Fq FQ] [CharP FQ p] (hs : Fintype.card Fq = p ^ s) {N b : ℕ}
    (hN : N ∣ Fintype.card FQ - 1) (hN1 : n1Param Fq FQ N = 2) {α : FQˣ}
    (hα : IsPrimitiveElem α) (hb : 1 ≤ b) (hbm : b ≤ Module.finrank Fq FQ) :
    let q := Fintype.card Fq
    let Q := Fintype.card FQ
    let r := q ^ (Module.finrank Fq FQ / 2)
    let eSgn : ℤ := if p % 4 = 1 then 1 else (-1 : ℤ) ^ (s * Module.finrank Fq FQ / 2)
    let muCard : ℤ := ((q - 1 : ℕ) : ℤ) * (muParam Fq FQ N α b : ℤ)
    let num1 : ℤ := ((q ^ b - 1 : ℕ) : ℤ) * ((Q : ℤ) - eSgn * (r : ℤ)) +
      2 * eSgn * (r : ℤ) * muCard
    let num2 : ℤ := ((q ^ b - 1 : ℕ) : ℤ) * ((Q : ℤ) + eSgn * (r : ℤ)) -
      2 * eSgn * (r : ℤ) * muCard
    let u1 : ℕ := (num1 / ((q ^ b * N : ℕ) : ℤ)).toNat
    let u2 : ℕ := (num2 / ((q ^ b * N : ℕ) : ℤ)).toNat
    (u1 : ℝ) = (((q ^ b - 1 : ℕ) : ℝ) / ((N * (q - 1) * q ^ (b - 1) : ℕ) : ℝ)) *
        ((Q : ℝ) - ((Q : ℝ) + (eSgn : ℝ) * ((q - 1 : ℕ) : ℝ) * Real.sqrt Q) / (q : ℝ)) +
      (2 * (muParam Fq FQ N α b : ℝ) * (eSgn : ℝ) * ((q - 1 : ℕ) : ℝ) * Real.sqrt Q) /
        ((N * q ^ b : ℕ) : ℝ) ∧
    (u2 : ℝ) = (((q ^ b - 1 : ℕ) : ℝ) / ((N * (q - 1) * q ^ (b - 1) : ℕ) : ℝ)) *
        ((Q : ℝ) - ((Q : ℝ) - (eSgn : ℝ) * ((q - 1 : ℕ) : ℝ) * Real.sqrt Q) / (q : ℝ)) -
      (2 * (muParam Fq FQ N α b : ℝ) * (eSgn : ℝ) * ((q - 1 : ℕ) : ℝ) * Real.sqrt Q) /
        ((N * q ^ b : ℕ) : ℝ) ∧
    TauCeti.bSymbolWeightPolynomial b
        (irrCyclicCode Fq FQ N α : Set (Fin ((Q - 1) / N) → Fq)) =
      1 + Polynomial.C (((Q - 1) / 2 : ℕ) : ℤ) *
        ((Polynomial.X : ℤ[X]) ^ u1 + Polynomial.X ^ u2) := by
  intro q Q r eSgn muCard num1 num2 u1 u2
  have hk0 : qOrderMod q ((Q - 1) / N) = Module.finrank Fq FQ :=
    qOrderMod_eq_finrank_of_n1Param_le_two Fq FQ hN (by omega)
  have hmu :=
    card_uSet_zero_two_eq_mul_muParam (b := b) hN hN1 hα (by rw [hk0]; exact hbm)
  have hmuZ : ((uSet Fq FQ N α b 0 2).card : ℤ) = muCard := by
    dsimp [muCard]; exact_mod_cast hmu
  have hthm := bSymbolWeight_irrCyclicWord_of_n1Param_eq_two p s hs hN hN1 hα hb hbm
  have hpoly := bSymbolWeightPolynomial_of_n1Param_eq_two p s hs hN hN1 hα hb hbm
  have h1 : (q - 1 : ℕ) ≠ 0 := by have := Fintype.one_lt_card (α := Fq); omega
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hq1 : ((q - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h1
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pos_of_dvd_card_sub_one hN).1.ne'
  have hqb_eq : (q : ℝ) ^ b = (q : ℝ) ^ (b - 1) * (q : ℝ) := by
    conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
  have hq1_eq : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (Fintype.card_pos : 1 ≤ q), Nat.cast_one]
  have hmuR : ((uSet Fq FQ N α b 0 2).card : ℝ) =
      ((q - 1 : ℕ) : ℝ) * (muParam Fq FQ N α b : ℝ) := by exact_mod_cast hmu
  have hden2 : ((q ^ b * N : ℕ) : ℝ) ≠ 0 := by
    push_cast; exact mul_ne_zero (pow_ne_zero _ hq0) hN0
  have hu1_eq : (u1 : ℝ) = (((q ^ b - 1 : ℕ) : ℝ) / ((N * (q - 1) * q ^ (b - 1) : ℕ) : ℝ)) *
      ((Q : ℝ) - ((Q : ℝ) + (eSgn : ℝ) * ((q - 1 : ℕ) : ℝ) * Real.sqrt Q) / (q : ℝ)) +
      (2 * (muParam Fq FQ N α b : ℝ) * (eSgn : ℝ) * ((q - 1 : ℕ) : ℝ) * Real.sqrt Q) /
        ((N * q ^ b : ℕ) : ℝ) := by
    have hr1 : (u1 : ℝ) = (((q ^ b - 1 : ℕ) : ℝ) * ((Q : ℝ) - (eSgn : ℝ) * Real.sqrt Q) +
        2 * (eSgn : ℝ) * Real.sqrt Q * ((uSet Fq FQ N α b 0 2).card : ℝ)) /
        ((q ^ b * N : ℕ) : ℝ) := by
      convert hthm.2.2.1 using 1; dsimp only [u1, num1]; rw [hmuZ]
    rw [hr1, hmuR, div_eq_iff hden2]
    field_simp; push_cast; rw [hqb_eq, hq1_eq]; ring
  have hu2_eq : (u2 : ℝ) = (((q ^ b - 1 : ℕ) : ℝ) / ((N * (q - 1) * q ^ (b - 1) : ℕ) : ℝ)) *
      ((Q : ℝ) - ((Q : ℝ) - (eSgn : ℝ) * ((q - 1 : ℕ) : ℝ) * Real.sqrt Q) / (q : ℝ)) -
      (2 * (muParam Fq FQ N α b : ℝ) * (eSgn : ℝ) * ((q - 1 : ℕ) : ℝ) * Real.sqrt Q) /
        ((N * q ^ b : ℕ) : ℝ) := by
    have hr2 : (u2 : ℝ) = (((q ^ b - 1 : ℕ) : ℝ) * ((Q : ℝ) + (eSgn : ℝ) * Real.sqrt Q) -
        2 * (eSgn : ℝ) * Real.sqrt Q * ((uSet Fq FQ N α b 0 2).card : ℝ)) /
        ((q ^ b * N : ℕ) : ℝ) := by
      convert hthm.2.2.2.1 using 1; dsimp only [u2, num2]; rw [hmuZ]
    rw [hr2, hmuR, div_eq_iff hden2]
    field_simp; push_cast; rw [hqb_eq, hq1_eq]; ring
  have hpoly' : TauCeti.bSymbolWeightPolynomial b
      (irrCyclicCode Fq FQ N α : Set (Fin ((Q - 1) / N) → Fq)) =
      1 + Polynomial.C (((Q - 1) / 2 : ℕ) : ℤ) *
        ((Polynomial.X : ℤ[X]) ^ u1 + Polynomial.X ^ u2) := by
    convert hpoly using 3; dsimp only [u1, u2, num1, num2]; rw [hmuZ]
  exact ⟨hu1_eq, hu2_eq, hpoly'⟩

end CaseN1Two

/-! ### Section 3.2 (`N₁ = 3`):  (`L728–757`) and Counterexample -/

section CaseN1Three

/-- Repaired Theorem (, `main.tex:728–757`): when `N₁ = 3`, `p % 3 = 2`, and
`1 ≤ b ≤ k₀`, `s * m` is automatically even and `w_b(c(β))` evaluates explicitly on `{0}` and
`C_i^{(3, Q)}` (`i < 3`) using `j = (3 - i % 3) % 3`. -/
theorem bSymbolWeight_irrCyclicWord_of_n1Param_eq_three (p s : ℕ) [NeZero p] {Fq FQ : Type*}
    [Field Fq] [Fintype Fq] [DecidableEq Fq] [Field FQ] [Fintype FQ] [DecidableEq FQ]
    [Algebra Fq FQ] [CharP FQ p] (hs : Fintype.card Fq = p ^ s) {N b : ℕ}
    (hN : N ∣ Fintype.card FQ - 1) (hN1 : n1Param Fq FQ N = 3) (hp3 : p % 3 = 2)
    {α : FQˣ} (hα : IsPrimitiveElem α) (hb : 1 ≤ b)
    (hbk : b ≤ qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N)) :
    let q := Fintype.card Fq
    let Q := Fintype.card FQ
    let m := Module.finrank Fq FQ
    let r := p ^ (s * m / 2)
    let eSgn : ℤ := if Even (s * m / 2) then -1 else 1
    let num : ℕ → ℤ := fun i ↦ ((q ^ b - 1 : ℕ) : ℤ) * ((Q : ℤ) + eSgn * (r : ℤ)) -
      eSgn * ((3 : ℕ) : ℤ) * (r : ℤ) * ((uSet Fq FQ N α b ((3 - i % 3) % 3) 3).card : ℤ)
    let u : ℕ → ℕ := fun i ↦ (num i / ((q ^ b * N : ℕ) : ℤ)).toNat
    Even (s * m) ∧
    (∀ i < 3, ((q ^ b * N : ℕ) : ℤ) ∣ num i) ∧
    (∀ i < 3, (u i : ℝ) = if Even (s * m / 2) then
        (((q ^ b - 1 : ℕ) : ℝ) * ((Q : ℝ) - Real.sqrt Q) +
          3 * Real.sqrt Q * ((uSet Fq FQ N α b ((3 - i % 3) % 3) 3).card : ℝ)) /
          ((q ^ b * N : ℕ) : ℝ)
      else
        (((q ^ b - 1 : ℕ) : ℝ) * ((Q : ℝ) + Real.sqrt Q) -
          3 * Real.sqrt Q * ((uSet Fq FQ N α b ((3 - i % 3) % 3) 3).card : ℝ)) /
          ((q ^ b * N : ℕ) : ℝ)) ∧
    TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α 0) = 0 ∧
    (∀ i < 3, ∀ β ∈ cyclotomicClass FQ 3 α i,
      TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) = u i) := by
  intro q Q m r eSgn num u
  have hN1_spec := n1Param_dvd_and_pos Fq FQ hN
  rw [hN1] at hN1_spec
  have h3 : 3 ∣ Q - 1 := hN1_spec.2.2.1
  obtain ⟨hcard_m, _⟩ := card_eq_pow_finrank Fq FQ
  have hcard_p : Fintype.card FQ = p ^ (s * m) := by rw [hcard_m, hs, ← pow_mul]
  obtain ⟨hsm_even, hgp0', hgp1', hgp2'⟩ := gaussianPeriod_three p hcard_p hp3 h3 hα
  have hr_sq : r ^ 2 = Q := by
    dsimp [r, Q]
    rw [hcard_p, ← pow_mul]
    congr 1
    obtain ⟨t, ht⟩ := hsm_even
    omega
  have hsqrt : (Real.sqrt (Q : ℝ) : ℂ) = (r : ℂ) := by
    have hr : (Q : ℝ) = (r : ℝ) ^ 2 := by exact_mod_cast hr_sq.symm
    rw [hr, Real.sqrt_sq (Nat.cast_nonneg r), Complex.ofReal_natCast]
  have hIe : Complex.I ^ (s * m) = (-1 : ℂ) ^ (s * m / 2) := by
    obtain ⟨t, ht⟩ := hsm_even
    rw [show s * m = 2 * t by omega, show (2 * t) / 2 = t by omega, pow_mul, Complex.I_sq]
  have hgp0 : gaussianPeriod p FQ 3 α 0 =
      (-1 + (eSgn : ℂ) * ((3 : ℂ) - 1) * (r : ℂ)) / (3 : ℂ) := by
    rw [hgp0', hIe, show (Fintype.card FQ : ℝ) = (Q : ℝ) from rfl, hsqrt]
    by_cases hev : Even (s * m / 2)
    · simp only [eSgn, hev, ↓reduceIte, hev.neg_one_pow]; push_cast; ring
    · simp only [eSgn, hev, ↓reduceIte, (Nat.not_even_iff_odd.mp hev).neg_one_pow]
      push_cast; ring
  have hgp_ne : ∀ k < 3, k ≠ 0 →
      gaussianPeriod p FQ 3 α k = (-1 - (eSgn : ℂ) * (r : ℂ)) / (3 : ℂ) := by
    intro k hk hne
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;> [rw [hgp1']; rw [hgp2']]
    all_goals
      rw [hIe, show (Fintype.card FQ : ℝ) = (Q : ℝ) from rfl, hsqrt]
      by_cases hev : Even (s * m / 2)
      · simp only [eSgn, hev, ↓reduceIte, hev.neg_one_pow]; push_cast; ring
      · simp only [eSgn, hev, ↓reduceIte, (Nat.not_even_iff_odd.mp hev).neg_one_pow]
        push_cast; ring
  have hw : ∀ i < 3, ∀ {β : FQ}, β ∈ cyclotomicClass FQ 3 α i →
      ((q ^ b * N : ℕ) : ℤ) ∣ num i ∧
      TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) = u i ∧
      (TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) : ℝ) =
        (((q ^ b - 1 : ℕ) : ℝ) * ((Q : ℝ) + (eSgn : ℝ) * Real.sqrt Q) -
          (eSgn : ℝ) * 3 * Real.sqrt Q *
            ((uSet Fq FQ N α b ((3 - i % 3) % 3) 3).card : ℝ)) /
          ((q ^ b * N : ℕ) : ℝ) := by
    intro i hi β hβ
    have hres := bSymbolWeight_of_twoValued_gaussianPeriod p eSgn hN hN1 hα hb hbk hr_sq
      (by norm_num : (0 : ℕ) < 3) hgp0 hgp_ne (i := i) hβ
    have hj : (3 + 0 - i % 3) % 3 = (3 - i % 3) % 3 := by simp only [Nat.add_zero]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [num, q, Q]; rw [← hj]; exact hres.1
    · rw [hres.2.1]
    · rw [hres.2.2, hj]; dsimp only [q, Q]; norm_num
  have hmem : ∀ i : ℕ, (α : FQ) ^ i ∈ cyclotomicClass FQ 3 α i := fun i ↦
    (mem_cyclotomicClass_iff hα h3).mpr ⟨0, by simp⟩
  refine ⟨hsm_even, fun i hi ↦ (hw i hi (hmem i)).1, fun i hi ↦ ?_,
    by simp [TauCeti.bSymbolWeight_zero], fun i hi β hβ ↦ (hw i hi hβ).2.1⟩
  have h := hw i hi (hmem i)
  rw [← h.2.1, h.2.2]
  by_cases hev : Even (s * m / 2) <;> simp only [eSgn, hev, ↓reduceIte] <;> push_cast <;> ring

/-- **Repaired Theorem (, `main.tex:728–757`)**: restoring the omitted condition
`k₀ = m`, for `N₁ = 3`, `p % 3 = 2`, and `1 ≤ b ≤ m`, `A_b(T) = 1 + ((Q - 1) / 3)(T^{u₀} +
T^{u₁} + T^{u₂})`. -/
theorem bSymbolWeightPolynomial_of_n1Param_eq_three (p s : ℕ) [NeZero p] {Fq FQ : Type*}
    [Field Fq] [Fintype Fq] [DecidableEq Fq] [Field FQ] [Fintype FQ] [DecidableEq FQ]
    [Algebra Fq FQ] [CharP FQ p] (hs : Fintype.card Fq = p ^ s) {N b : ℕ}
    (hN : N ∣ Fintype.card FQ - 1) (hN1 : n1Param Fq FQ N = 3) (hp3 : p % 3 = 2)
    {α : FQˣ} (hα : IsPrimitiveElem α) (hb : 1 ≤ b) (hbm : b ≤ Module.finrank Fq FQ)
    (hk0 : qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N) = Module.finrank Fq FQ) :
    let q := Fintype.card Fq
    let Q := Fintype.card FQ
    let r := p ^ (s * Module.finrank Fq FQ / 2)
    let eSgn : ℤ := if Even (s * Module.finrank Fq FQ / 2) then -1 else 1
    let num : ℕ → ℤ := fun i ↦ ((q ^ b - 1 : ℕ) : ℤ) * ((Q : ℤ) + eSgn * (r : ℤ)) -
      eSgn * ((3 : ℕ) : ℤ) * (r : ℤ) * ((uSet Fq FQ N α b ((3 - i % 3) % 3) 3).card : ℤ)
    let u : ℕ → ℕ := fun i ↦ (num i / ((q ^ b * N : ℕ) : ℤ)).toNat
    TauCeti.bSymbolWeightPolynomial b
        (irrCyclicCode Fq FQ N α : Set (Fin ((Q - 1) / N) → Fq)) =
      1 + Polynomial.C (((Q - 1) / 3 : ℕ) : ℤ) *
        ((Polynomial.X : ℤ[X]) ^ u 0 + Polynomial.X ^ u 1 + Polynomial.X ^ u 2) := by
  intro q Q r eSgn num u
  have hbk : b ≤ qOrderMod q ((Q - 1) / N) := by rw [hk0]; exact hbm
  have hu := (bSymbolWeight_irrCyclicWord_of_n1Param_eq_three p s hs hN hN1 hp3 hα hb hbk).2.2.2.2
  have hpoly := bSymbolWeightPolynomial_irrCyclicCode_eq hN hα hk0 u
    fun i hi β hβ ↦ by rw [hN1] at hi hβ; exact hu i hi β hβ
  rwa [hN1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton] at hpoly

/-- **Literal counterexample to unconditioned  (`main.tex:728–757`)**: over
`(ZMod 2, GaloisField 2 2, N = 3, b = 1)`, all stated hypotheses hold (`N₁ = 3`, `p % 3 = 2`,
`1 ≤ b ≤ m - 1`), yet `k₀ = 1 < 2 = m` and `A₁(T) = 1 + T` differs from
`1 + ((4 - 1) / 3)(T^{u₀} + T^{u₁} + T^{u₂})` (which evaluates to `4 ≠ 2` at `T = 1`). -/
theorem thm11_literal_counterexample :
    let _ := Fintype.ofFinite (GaloisField 2 2)
    let _ := Classical.decEq (GaloisField 2 2)
    n1Param (ZMod 2) (GaloisField 2 2) 3 = 3 ∧
    2 % 3 = 2 ∧
    1 ≤ Module.finrank (ZMod 2) (GaloisField 2 2) - 1 ∧
    qOrderMod (Fintype.card (ZMod 2)) ((Fintype.card (GaloisField 2 2) - 1) / 3) = 1 ∧
    1 < Module.finrank (ZMod 2) (GaloisField 2 2) ∧
    (∃ α : (GaloisField 2 2)ˣ, IsPrimitiveElem α) ∧
    ∀ α : (GaloisField 2 2)ˣ, IsPrimitiveElem α →
      TauCeti.bSymbolWeightPolynomial 1
          (irrCyclicCode (ZMod 2) (GaloisField 2 2) 3 α :
            Set (Fin ((Fintype.card (GaloisField 2 2) - 1) / 3) → ZMod 2)) =
        1 + Polynomial.X ∧
      ∀ u₀ u₁ u₂ : ℕ,
        TauCeti.bSymbolWeightPolynomial 1
            (irrCyclicCode (ZMod 2) (GaloisField 2 2) 3 α :
              Set (Fin ((Fintype.card (GaloisField 2 2) - 1) / 3) → ZMod 2)) ≠
          1 + Polynomial.C (((Fintype.card (GaloisField 2 2) - 1) / 3 : ℕ) : ℤ) *
            ((Polynomial.X : ℤ[X]) ^ u₀ + Polynomial.X ^ u₁ + Polynomial.X ^ u₂) := by
  classical
  intro _ _
  have hQ : Fintype.card (GaloisField 2 2) = 4 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 (by norm_num)]; norm_num
  have hq : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hm : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := GaloisField.finrank 2 (by norm_num)
  have hN : 3 ∣ Fintype.card (GaloisField 2 2) - 1 := by rw [hQ]
  have hn : (Fintype.card (GaloisField 2 2) - 1) / 3 = 1 := by rw [hQ]
  have hk0 :
      qOrderMod (Fintype.card (ZMod 2)) ((Fintype.card (GaloisField 2 2) - 1) / 3) = 1 := by
    rw [hq, hn]
    exact qOrderMod_eq_of_spec (by decide) one_pos (by decide) fun m' hm' hlt ↦ by omega
  refine ⟨by rw [n1Param_def, hQ, hq]; norm_num, by norm_num, by rw [hm], hk0, by rw [hm]; omega,
    ?_, fun α hα ↦ ?_⟩
  · obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := (GaloisField 2 2)ˣ)
    exact ⟨α, (isPrimitiveElem_iff α).mpr ((Subgroup.eq_top_iff' _).mpr hα_gen)⟩
  · set C := irrCyclicCode (ZMod 2) (GaloisField 2 2) 3 α
    let CSet : Set (Fin ((Fintype.card (GaloisField 2 2) - 1) / 3) → ZMod 2) := ↑C
    have hdim : Module.finrank (ZMod 2) C = 1 := by rw [finrank_irrCyclicCode hα hN, hk0]
    let S := Finset.univ.filter
      fun x : Fin ((Fintype.card (GaloisField 2 2) - 1) / 3) → ZMod 2 ↦ x ∈ CSet
    have hS_card : S.card = 2 := by
      have _ : FiniteDimensional (ZMod 2) C := Module.Finite.of_finite
      have he : {x // x ∈ S} ≃ C :=
        ⟨fun ⟨x, hx⟩ ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩,
         fun ⟨x, hx⟩ ↦ ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr he,
        Module.natCard_eq_pow_finrank (K := ZMod 2) (V := C), Nat.card_zmod, hdim, pow_one]
    have hmem : ∀ x, x ∈ CSet := fun x ↦ by
      have hU := Finset.eq_univ_of_card S (by
        rw [hS_card, Fintype.card_fun, Fintype.card_fin, hn, hq, pow_one])
      have hxS : x ∈ S := hU ▸ Finset.mem_univ x
      exact (Finset.mem_filter.mp hxS).2
    have h0 : TauCeti.bSymbolWeightDistribution 1 CSet 0 = 1 := by
      have he0 : {x // x ∈ CSet ∧ TauCeti.bSymbolWeight 1 x = 0} ≃ Unit :=
        ⟨fun _ ↦ (), fun _ ↦ ⟨0, hmem 0, TauCeti.bSymbolWeight_zero _ _⟩,
         fun ⟨x, _, hw⟩ ↦ Subtype.ext ((TauCeti.bSymbolWeight_eq_zero_iff le_rfl).mp hw).symm,
         fun _ ↦ rfl⟩
      rw [TauCeti.bSymbolWeightDistribution_def, Nat.card_congr he0, Nat.card_unique]
    let x1 : Fin ((Fintype.card (GaloisField 2 2) - 1) / 3) → ZMod 2 := fun _ ↦ 1
    have hx1_wt : TauCeti.bSymbolWeight 1 x1 = 1 := by
      have hne : x1 ≠ 0 := fun h ↦ by simpa [x1] using congrFun h ⟨0, by omega⟩
      have hpos := (TauCeti.bSymbolWeight_pos_iff le_rfl).mpr hne
      have hle := TauCeti.bSymbolWeight_le 1 x1; omega
    have h1 : TauCeti.bSymbolWeightDistribution 1 CSet 1 = 1 := by
      rw [TauCeti.bSymbolWeightDistribution_def]
      have he : {x // x ∈ CSet ∧ TauCeti.bSymbolWeight 1 x = 1} ≃ Unit :=
        ⟨fun _ ↦ (), fun _ ↦ ⟨x1, hmem x1, hx1_wt⟩, fun ⟨x, _, hw⟩ ↦ Subtype.ext (funext fun i ↦ by
          have hpos : 0 < TauCeti.bSymbolWeight 1 x := by omega
          have hxi : x i ≠ 0 := fun h0' ↦
            ((TauCeti.bSymbolWeight_pos_iff le_rfl).mp hpos) (funext fun j ↦ by
              rw [Fin.ext (by have := j.2; have := i.2; omega : j.1 = i.1), h0', Pi.zero_apply])
          have hlt : (x i).val < 2 := ZMod.val_lt (x i)
          rcases (by omega : (x i).val = 0 ∨ (x i).val = 1) with hv0 | hv1
          · exact absurd ((ZMod.val_eq_zero _).mp hv0) hxi
          · have hxi1 : x i = 1 := by
              rw [← ZMod.natCast_zmod_val (x i), hv1, Nat.cast_one]
            exact hxi1.symm), fun _ ↦ rfl⟩
      rw [Nat.card_congr he, Nat.card_unique]
    have hpoly : TauCeti.bSymbolWeightPolynomial 1 CSet = 1 + Polynomial.X := by
      rw [TauCeti.bSymbolWeightPolynomial_def,
        show Finset.range ((Fintype.card (GaloisField 2 2) - 1) / 3 + 1) = Finset.range 2 by
          rw [hn],
        Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, h0, h1]
      ext k; rcases k with _ | _ | k <;> simp [Polynomial.coeff_monomial, Polynomial.coeff_X]
    refine ⟨hpoly, fun u₀ u₁ u₂ heq ↦ ?_⟩
    have hev := congrArg (fun p : ℤ[X] ↦ p.eval 1) heq
    rw [hpoly, hQ] at hev; norm_num at hev

end CaseN1Three

/-! ### Section 3.3 (`N₁ = 4`):  (`L778–808`) and Counterexamples -/

section CaseN1Four

/-- Repaired Theorem (, `main.tex:778–808`): for `N₁ = 4`, `p % 4 = 3`, and
`1 ≤ b ≤ k₀`, `s * m` is even, and `w_b(c(β))` on `C_i^{(4, Q)}` uses `j` satisfying
`i + j ≡ 2 [MOD 4]` when `p % 8 = 3 ∧ Odd (s * m / 2)` (matching `gaussianPeriod_four_repaired`)
and `i + j ≡ 0 [MOD 4]` otherwise. -/
theorem bSymbolWeight_irrCyclicWord_of_n1Param_eq_four (p s : ℕ) [NeZero p] {Fq FQ : Type*}
    [Field Fq] [Fintype Fq] [DecidableEq Fq] [Field FQ] [Fintype FQ] [DecidableEq FQ]
    [Algebra Fq FQ] [CharP FQ p] (hs : Fintype.card Fq = p ^ s) {N b : ℕ}
    (hN : N ∣ Fintype.card FQ - 1) (hN1 : n1Param Fq FQ N = 4) (hp4 : p % 4 = 3)
    {α : FQˣ} (hα : IsPrimitiveElem α) (hb : 1 ≤ b)
    (hbk : b ≤ qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N)) :
    let q := Fintype.card Fq
    let Q := Fintype.card FQ
    let m := Module.finrank Fq FQ
    let r := p ^ (s * m / 2)
    let eSgn : ℤ := if Even (s * m / 2) then -1 else 1
    let j : ℕ → ℕ := fun i ↦
      if p % 8 = 3 ∧ Odd (s * m / 2) then (6 - i % 4) % 4 else (4 - i % 4) % 4
    let num : ℕ → ℤ := fun i ↦ ((q ^ b - 1 : ℕ) : ℤ) * ((Q : ℤ) + eSgn * (r : ℤ)) -
      eSgn * ((4 : ℕ) : ℤ) * (r : ℤ) * ((uSet Fq FQ N α b (j i) 4).card : ℤ)
    let u : ℕ → ℕ := fun i ↦ (num i / ((q ^ b * N : ℕ) : ℤ)).toNat
    Even (s * m) ∧
    (∀ i < 4, ((q ^ b * N : ℕ) : ℤ) ∣ num i) ∧
    (∀ i < 4, (u i : ℝ) = if Even (s * m / 2) then
        (((q ^ b - 1 : ℕ) : ℝ) * ((Q : ℝ) - Real.sqrt Q) +
          4 * Real.sqrt Q * ((uSet Fq FQ N α b (j i) 4).card : ℝ)) /
          ((q ^ b * N : ℕ) : ℝ)
      else
        (((q ^ b - 1 : ℕ) : ℝ) * ((Q : ℝ) + Real.sqrt Q) -
          4 * Real.sqrt Q * ((uSet Fq FQ N α b (j i) 4).card : ℝ)) /
          ((q ^ b * N : ℕ) : ℝ)) ∧
    TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α 0) = 0 ∧
    (∀ i < 4, ∀ β ∈ cyclotomicClass FQ 4 α i,
      TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) = u i) := by
  intro q Q m r eSgn j num u
  have h4 : 4 ∣ Q - 1 := by
    have hN1_spec := n1Param_dvd_and_pos Fq FQ hN
    rw [hN1] at hN1_spec; exact hN1_spec.2.2.1
  obtain ⟨hcard_m, _⟩ := card_eq_pow_finrank Fq FQ
  have hcard_p : Fintype.card FQ = p ^ (s * m) := by rw [hcard_m, hs, ← pow_mul]
  obtain ⟨hsm_even, hbr1, hbr2, _⟩ := gaussianPeriod_four_repaired p hcard_p hp4 h4 hα
  have hr_sq : r ^ 2 = Q := by
    dsimp [r, Q]; rw [hcard_p, ← pow_mul]; congr 1; obtain ⟨t, ht⟩ := hsm_even; omega
  have hsqrt : (Real.sqrt (Q : ℝ) : ℂ) = (r : ℂ) := by
    have hr : (Q : ℝ) = (r : ℝ) ^ 2 := by exact_mod_cast hr_sq.symm
    rw [hr, Real.sqrt_sq (Nat.cast_nonneg r), Complex.ofReal_natCast]
  have hIe : Complex.I ^ (s * m) = (-1 : ℂ) ^ (s * m / 2) := by
    obtain ⟨t, ht⟩ := hsm_even
    rw [show s * m = 2 * t by omega, show (2 * t) / 2 = t by omega, pow_mul, Complex.I_sq]
  have hw : ∀ i < 4, ∀ {β : FQ}, β ∈ cyclotomicClass FQ 4 α i →
      ((q ^ b * N : ℕ) : ℤ) ∣ num i ∧
      TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) = u i ∧
      (TauCeti.bSymbolWeight b (irrCyclicWord Fq FQ N α β) : ℝ) =
        (((q ^ b - 1 : ℕ) : ℝ) * ((Q : ℝ) + (eSgn : ℝ) * Real.sqrt Q) -
          (eSgn : ℝ) * 4 * Real.sqrt Q * ((uSet Fq FQ N α b (j i) 4).card : ℝ)) /
          ((q ^ b * N : ℕ) : ℝ) := by
    intro i hi β hβ
    by_cases hcond : p % 8 = 3 ∧ Odd (s * m / 2)
    · obtain ⟨h2, h0, h1, h3⟩ := hbr1 hcond
      have hes : eSgn = 1 := by simp [eSgn, Nat.not_even_iff_odd.mpr hcond.2]
      have hgp2 : gaussianPeriod p FQ 4 α 2 =
          (-1 + (eSgn : ℂ) * ((4 : ℂ) - 1) * (r : ℂ)) / (4 : ℂ) := by
        rw [h2, hes, show (Fintype.card FQ : ℝ) = (Q : ℝ) from rfl, hsqrt]; ring
      have hgp_ne : ∀ k < 4, k ≠ 2 →
          gaussianPeriod p FQ 4 α k = (-1 - (eSgn : ℂ) * (r : ℂ)) / (4 : ℂ) := by
        intro k hk hne
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 3) with rfl | rfl | rfl <;>
          [rw [h0]; rw [h1]; rw [h3]] <;>
          · rw [hes, show (Fintype.card FQ : ℝ) = (Q : ℝ) from rfl, hsqrt]; ring
      have hres := bSymbolWeight_of_twoValued_gaussianPeriod p eSgn hN hN1 hα hb hbk hr_sq
        (by norm_num : (2 : ℕ) < 4) hgp2 hgp_ne (i := i) hβ
      have hj : (4 + 2 - i % 4) % 4 = j i := by
        dsimp only [j]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [num, q, Q]; rw [← hj]; exact hres.1
      · rw [hres.2.1]; dsimp only [u, num, q, Q]; rw [hj]
      · rw [hres.2.2, hj]; dsimp only [q, Q]; norm_num
    · obtain ⟨h0, h1, h2, h3⟩ := hbr2 hcond
      have hgp0 : gaussianPeriod p FQ 4 α 0 =
          (-1 + (eSgn : ℂ) * ((4 : ℂ) - 1) * (r : ℂ)) / (4 : ℂ) := by
        rw [h0, hIe, show (Fintype.card FQ : ℝ) = (Q : ℝ) from rfl, hsqrt]
        by_cases hev : Even (s * m / 2)
        · simp only [eSgn, hev, ↓reduceIte, hev.neg_one_pow]; push_cast; ring
        · simp only [eSgn, hev, ↓reduceIte, (Nat.not_even_iff_odd.mp hev).neg_one_pow]
          push_cast; ring
      have hgp_ne : ∀ k < 4, k ≠ 0 →
          gaussianPeriod p FQ 4 α k = (-1 - (eSgn : ℂ) * (r : ℂ)) / (4 : ℂ) := by
        intro k hk hne
        have hval : gaussianPeriod p FQ 4 α k =
            (-1 + Complex.I ^ (s * m) * (Real.sqrt (Fintype.card FQ) : ℂ)) / 4 := by
          rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl <;> assumption
        rw [hval, hIe, show (Fintype.card FQ : ℝ) = (Q : ℝ) from rfl, hsqrt]
        by_cases hev : Even (s * m / 2)
        · simp only [eSgn, hev, ↓reduceIte, hev.neg_one_pow]; push_cast; ring
        · simp only [eSgn, hev, ↓reduceIte, (Nat.not_even_iff_odd.mp hev).neg_one_pow]
          push_cast; ring
      have hres := bSymbolWeight_of_twoValued_gaussianPeriod p eSgn hN hN1 hα hb hbk hr_sq
        (by norm_num : (0 : ℕ) < 4) hgp0 hgp_ne (i := i) hβ
      have hj : (4 + 0 - i % 4) % 4 = j i := by
        dsimp only [j]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [num, q, Q]; rw [← hj]; exact hres.1
      · rw [hres.2.1]; dsimp only [u, num, q, Q]; rw [hj]
      · rw [hres.2.2, hj]; dsimp only [q, Q]; norm_num
  have hmem : ∀ i : ℕ, (α : FQ) ^ i ∈ cyclotomicClass FQ 4 α i := fun i ↦
    (mem_cyclotomicClass_iff hα h4).mpr ⟨0, by simp⟩
  refine ⟨hsm_even, fun i hi ↦ (hw i hi (hmem i)).1, fun i hi ↦ ?_,
    by simp [TauCeti.bSymbolWeight_zero], fun i hi β hβ ↦ (hw i hi hβ).2.1⟩
  have h := hw i hi (hmem i)
  rw [← h.2.1, h.2.2]
  by_cases hev : Even (s * m / 2) <;> simp only [eSgn, hev, ↓reduceIte] <;> push_cast <;> ring

/-- **Repaired Theorem (, `main.tex:778–808`)**: restoring `k₀ = m` and the
`p % 8 = 3 ∧ Odd (s * m / 2)` index shift `i + j ≡ 2 [MOD 4]`, gives the complete $b$-symbol
weight enumerator `1 + ((Q - 1) / 4)(T^{u₀} + T^{u₁} + T^{u₂} + T^{u₃})` for `1 ≤ b ≤ m`. -/
theorem bSymbolWeightPolynomial_of_n1Param_eq_four (p s : ℕ) [NeZero p] {Fq FQ : Type*}
    [Field Fq] [Fintype Fq] [DecidableEq Fq] [Field FQ] [Fintype FQ] [DecidableEq FQ]
    [Algebra Fq FQ] [CharP FQ p] (hs : Fintype.card Fq = p ^ s) {N b : ℕ}
    (hN : N ∣ Fintype.card FQ - 1) (hN1 : n1Param Fq FQ N = 4) (hp4 : p % 4 = 3)
    {α : FQˣ} (hα : IsPrimitiveElem α) (hb : 1 ≤ b) (hbm : b ≤ Module.finrank Fq FQ)
    (hk0 : qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / N) = Module.finrank Fq FQ) :
    let q := Fintype.card Fq
    let Q := Fintype.card FQ
    let r := p ^ (s * Module.finrank Fq FQ / 2)
    let eSgn : ℤ := if Even (s * Module.finrank Fq FQ / 2) then -1 else 1
    let j : ℕ → ℕ := fun i ↦ if p % 8 = 3 ∧ Odd (s * Module.finrank Fq FQ / 2)
      then (6 - i % 4) % 4 else (4 - i % 4) % 4
    let num : ℕ → ℤ := fun i ↦ ((q ^ b - 1 : ℕ) : ℤ) * ((Q : ℤ) + eSgn * (r : ℤ)) -
      eSgn * ((4 : ℕ) : ℤ) * (r : ℤ) * ((uSet Fq FQ N α b (j i) 4).card : ℤ)
    let u : ℕ → ℕ := fun i ↦ (num i / ((q ^ b * N : ℕ) : ℤ)).toNat
    TauCeti.bSymbolWeightPolynomial b
        (irrCyclicCode Fq FQ N α : Set (Fin ((Q - 1) / N) → Fq)) =
      1 + Polynomial.C (((Q - 1) / 4 : ℕ) : ℤ) *
        ((Polynomial.X : ℤ[X]) ^ u 0 + Polynomial.X ^ u 1 +
          Polynomial.X ^ u 2 + Polynomial.X ^ u 3) := by
  intro q Q r eSgn j num u
  have hbk : b ≤ qOrderMod q ((Q - 1) / N) := by rw [hk0]; exact hbm
  have hu := (bSymbolWeight_irrCyclicWord_of_n1Param_eq_four p s hs hN hN1 hp4 hα hb hbk).2.2.2.2
  have hpoly := bSymbolWeightPolynomial_irrCyclicCode_eq hN hα hk0 u
    fun i hi β hβ ↦ by rw [hN1] at hi hβ; exact hu i hi β hβ
  rwa [hN1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.range_one, Finset.sum_singleton] at hpoly

/-- **Counterexample 1 to  (`k₀ < m`)**: over `(ZMod 3, GaloisField 3 2, N = 4,
b = 1)`, `N₁ = 4`, `p % 4 = 3`, `1 ≤ b ≤ m - 1`, yet `k₀ = 1 < 2 = m` so `A₁(1) = 3 ≠ 9`. -/
theorem thm1717_literal_k0_counterexample :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let _ := Fintype.ofFinite (GaloisField 3 2)
    let _ := Classical.decEq (GaloisField 3 2)
    n1Param (ZMod 3) (GaloisField 3 2) 4 = 4 ∧
    3 % 4 = 3 ∧
    1 ≤ Module.finrank (ZMod 3) (GaloisField 3 2) - 1 ∧
    qOrderMod (Fintype.card (ZMod 3)) ((Fintype.card (GaloisField 3 2) - 1) / 4) = 1 ∧
    1 < Module.finrank (ZMod 3) (GaloisField 3 2) ∧
    (∃ α : (GaloisField 3 2)ˣ, IsPrimitiveElem α) ∧
    ∀ α : (GaloisField 3 2)ˣ, IsPrimitiveElem α →
      (TauCeti.bSymbolWeightPolynomial 1
        (irrCyclicCode (ZMod 3) (GaloisField 3 2) 4 α :
          Set (Fin ((Fintype.card (GaloisField 3 2) - 1) / 4) → ZMod 3))).eval 1 = 3 ∧
      ∀ u₀ u₁ u₂ u₃ : ℕ,
        TauCeti.bSymbolWeightPolynomial 1
            (irrCyclicCode (ZMod 3) (GaloisField 3 2) 4 α :
              Set (Fin ((Fintype.card (GaloisField 3 2) - 1) / 4) → ZMod 3)) ≠
          1 + Polynomial.C (((Fintype.card (GaloisField 3 2) - 1) / 4 : ℕ) : ℤ) *
            ((Polynomial.X : ℤ[X]) ^ u₀ + Polynomial.X ^ u₁ +
              Polynomial.X ^ u₂ + Polynomial.X ^ u₃) := by
  intro _ _ _
  have hQ : Fintype.card (GaloisField 3 2) = 9 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 3 2 (by norm_num)]; norm_num
  have hq : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have hm : Module.finrank (ZMod 3) (GaloisField 3 2) = 2 := GaloisField.finrank 3 (by norm_num)
  have hk0 :
      qOrderMod (Fintype.card (ZMod 3)) ((Fintype.card (GaloisField 3 2) - 1) / 4) = 1 := by
    rw [hq, hQ]
    exact qOrderMod_eq_of_spec (by decide) one_pos (by decide) fun m' hm' hlt ↦ by omega
  refine ⟨by rw [n1Param_def, hQ, hq]; norm_num, by norm_num, by rw [hm], hk0, by rw [hm]; omega,
    ?_, fun α hα ↦ ?_⟩
  · obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := (GaloisField 3 2)ˣ)
    exact ⟨α, (isPrimitiveElem_iff α).mpr ((Subgroup.eq_top_iff' _).mpr hα_gen)⟩
  · have hN : 4 ∣ Fintype.card (GaloisField 3 2) - 1 := by rw [hQ]; norm_num
    have hev1 : (TauCeti.bSymbolWeightPolynomial 1
        (irrCyclicCode (ZMod 3) (GaloisField 3 2) 4 α :
          Set (Fin ((Fintype.card (GaloisField 3 2) - 1) / 4) → ZMod 3))).eval 1 = 3 := by
      rw [eval_one_bSymbolWeightPolynomial_irrCyclicCode hN hα, hk0, hq, pow_one]; norm_num
    refine ⟨hev1, fun u₀ u₁ u₂ u₃ heq ↦ ?_⟩
    have hev := congrArg (fun p : ℤ[X] ↦ p.eval 1) heq
    rw [hev1, hQ] at hev; norm_num at hev

/-- **Counterexample 2 to  (`p % 8 = 3 ∧ Odd (s * m / 2)`)**: over `Fq = F_{27}`,
`FQ = F_{729}`, `N = 4`, `b = 1`, all hypotheses including `k₀ = m = 2` hold, yet for
`β = 1 ∈ C_0^{(4, 729)}`, `w₁(c(1)) = 182 ≠ 156` (the paper's unshifted `j = 0` value). -/
theorem thm1717_literal_mod8_counterexample :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let FQ := GaloisField 3 6
    let Fq := IntermediateField.frobeniusPow (ZMod 3) FQ 3
    let _ := Fintype.ofFinite FQ
    let _ := Fintype.ofFinite Fq
    let _ := Classical.decEq FQ
    let _ := Classical.decEq Fq
    Fintype.card Fq = 3 ^ 3 ∧
    Fintype.card FQ = 3 ^ 6 ∧
    Module.finrank Fq FQ = 2 ∧
    n1Param Fq FQ 4 = 4 ∧
    qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / 4) = Module.finrank Fq FQ ∧
    1 ≤ Module.finrank Fq FQ - 1 ∧
    (∃ α : FQˣ, IsPrimitiveElem α) ∧
    ∀ α : FQˣ, IsPrimitiveElem α →
      (1 : FQ) ∈ cyclotomicClass FQ 4 α 0 ∧
      TauCeti.bSymbolWeight 1 (irrCyclicWord Fq FQ 4 α 1) = 182 ∧
      (((Fintype.card Fq ^ 1 - 1 : ℕ) : ℝ) * ((Fintype.card FQ : ℝ) +
          Real.sqrt (Fintype.card FQ)) -
          4 * Real.sqrt (Fintype.card FQ) * ((uSet Fq FQ 4 α 1 0 4).card : ℝ)) /
          ((Fintype.card Fq ^ 1 * 4 : ℕ) : ℝ) = 156 ∧
      (TauCeti.bSymbolWeight 1 (irrCyclicWord Fq FQ 4 α 1) : ℝ) ≠ 156 := by
  intro _ FQ Fq _ _ _ _
  have hQ : Fintype.card FQ = 3 ^ 6 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 3 6 (by norm_num)]
  have hfin_Z_FQ : Module.finrank (ZMod 3) FQ = 6 := GaloisField.finrank 3 (by norm_num)
  have h3_dvd : 3 ∣ Module.finrank (ZMod 3) FQ := by rw [hfin_Z_FQ]; norm_num
  have hq : Fintype.card Fq = 3 ^ 3 := by
    rw [Fintype.card_eq_nat_card, IntermediateField.natCard_frobeniusPow_of_dvd h3_dvd,
      Nat.card_zmod]
  have _ : FiniteDimensional (ZMod 3) Fq := Module.Finite.of_finite
  have _ : FiniteDimensional Fq FQ := Module.Finite.of_finite
  have hm : Module.finrank Fq FQ = 2 := by
    have hmul := Module.finrank_mul_finrank (ZMod 3) Fq FQ
    rw [IntermediateField.finrank_frobeniusPow_of_dvd h3_dvd, hfin_Z_FQ] at hmul; omega
  have hN : 4 ∣ Fintype.card FQ - 1 := by rw [hQ]; norm_num
  have hN1 : n1Param Fq FQ 4 = 4 := by rw [n1Param_def, hq, hQ]; norm_num
  have hk0 : qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / 4) = Module.finrank Fq FQ := by
    rw [hq, hQ, hm]
    refine qOrderMod_eq_of_spec (by decide) (by norm_num) (by decide) fun m' hm' hlt ↦ ?_
    have hm1 : m' = 1 := by omega
    subst hm1
    decide
  refine ⟨hq, hQ, hm, hN1, hk0, by rw [hm], ?_, fun α hα ↦ ?_⟩
  · obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := FQˣ)
    exact ⟨α, (isPrimitiveElem_iff α).mpr ((Subgroup.eq_top_iff' _).mpr hα_gen)⟩
  · have h1 : (1 : FQ) ∈ cyclotomicClass FQ 4 α 0 :=
      (mem_cyclotomicClass_iff hα hN).mpr ⟨0, by simp⟩
    have hbk : 1 ≤ qOrderMod (Fintype.card Fq) ((Fintype.card FQ - 1) / 4) := by
      rw [hk0, hm]; norm_num
    have hthm := bSymbolWeight_irrCyclicWord_of_n1Param_eq_four 3 3 hq hN hN1 (by decide) hα
      le_rfl hbk
    have hwt := hthm.2.2.2.2 0 (by norm_num) 1 h1
    have hu2_empty : uSet Fq FQ 4 α 1 2 4 = ∅ := by
      simpa [hN1] using uSet_one_ne_zero (Fq := Fq) (FQ := FQ) hN hα (j := 2) (by norm_num)
        (by rw [hN1]; norm_num)
    have hu0_card : (uSet Fq FQ 4 α 1 0 4).card = 26 := by
      have hu0 := uSet_one_zero (Fq := Fq) (FQ := FQ) hN hα
      rw [hN1] at hu0
      rw [hu0, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, pow_one, hq]; norm_num
    have hwt_val : TauCeti.bSymbolWeight 1 (irrCyclicWord Fq FQ 4 α 1) = 182 := by
      rw [hwt]; dsimp only
      have hj0 : (if 3 % 8 = 3 ∧ Odd (3 * Module.finrank Fq FQ / 2) then
          (6 - 0 % 4) % 4 else (4 - 0 % 4) % 4) = 2 := by rw [hm]; decide
      have he0 : (if Even (3 * Module.finrank Fq FQ / 2) then (-1 : ℤ) else 1) = 1 := by
        rw [hm]; decide
      rw [hj0, he0, hu2_empty, Finset.card_empty, hq, hQ, hm]; norm_num
    have hsqrt : Real.sqrt (Fintype.card FQ : ℝ) = 27 := by
      rw [hQ, Nat.cast_pow, show ((3 : ℕ) : ℝ) ^ 6 = (27 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hpaper : (((Fintype.card Fq ^ 1 - 1 : ℕ) : ℝ) * ((Fintype.card FQ : ℝ) +
          Real.sqrt (Fintype.card FQ)) -
          4 * Real.sqrt (Fintype.card FQ) * ((uSet Fq FQ 4 α 1 0 4).card : ℝ)) /
          ((Fintype.card Fq ^ 1 * 4 : ℕ) : ℝ) = 156 := by
      rw [hu0_card, hsqrt, hq, hQ]; norm_num
    exact ⟨h1, hwt_val, hpaper, by rw [hwt_val]; norm_num⟩

end CaseN1Four

end Papers.arxiv_2203_11567
