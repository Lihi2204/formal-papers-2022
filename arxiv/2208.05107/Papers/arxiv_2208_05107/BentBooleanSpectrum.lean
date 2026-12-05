module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiwang Cao, Gaojun Luo, "Fractional revival
   on abelian Cayley graphs", arXiv:2208.05107 (v1), https://arxiv.org/abs/2208.05107. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_05107.CubelikeFourier

/-!
# Bent and Semi-Bent Boolean Function Spectrum Identities (Lemma 4.4)

Formalizes Lemma 4.4 (`\label{lem-4.4}`, `main.tex:996-1023`) from Section 4 of Xiwang Cao and
Gaojun Luo, *"Fractional revival on abelian Cayley graphs"*, `arXiv:2208.05107v1`, proved under
standard Lean axioms on canonical `Mathlib` and `PaperLib` finite-field and Boolean-function
carriers.

## Main declarations & source correspondence

- **Lemma 4.4(1), bent Boolean functions on `Fq` and `Fin (2 * k) → ZMod 2`**
  (`main.tex:1000-1005`):
  `IsBentFieldBool.card_boolSupportFinset`, `IsBentFieldBool.walshTransform_eq_bentDual`,
  `IsBentFieldBool.bentDual`, `IsBentFieldBool.walsh_frequencies`,
  `IsBentVecBool.card_boolSupportFinset`, `IsBentVecBool.walshTransform_eq_bentDual`,
  `IsBentVecBool.bentDual`, `IsBentVecBool.walsh_frequencies`.
- **Lemma 4.4(2), semi-bent support sizes and Table 1 Walsh spectrum frequencies**
  (`main.tex:1007-1023`):
  `IsSemiBentFieldBool.card_boolSupportFinset`, `IsSemiBentFieldBool.two_mul_walsh_frequencies`,
  `IsSemiBentFieldBool.walsh_frequencies`, `IsSemiBentVecBool.card_boolSupportFinset`,
  `IsSemiBentVecBool.two_mul_walsh_frequencies`, `IsSemiBentVecBool.walsh_frequencies`.
- **Semi-bent support counterexample (`k = 2`, `n = 4`)**:
  `semiBentCounterexample4`, `semiBentCounterexample4_def`, `semiBentCounterexample4_apply`,
  `counterexample_lem44_semiBent_support`, `counterexample_lem44_semiBent_support_field`.
- **Bridge to abelian plateaued functions (`main.tex:748, 787`) & general existence
  (`main.tex:989`)**: `isBentVecBool_iff_isRPlateauedVecBool_zero`,
  `isPlateauedOver_sign_of_isRPlateauedVecBool`, `stdQuadBent`, `stdQuadBent_def`,
  `stdQuadBent_apply`, `isBentVecBool_stdQuadBent`, `exists_isBentVecBool`,
  `exists_isBentFieldBool`, `stdSemiBent`, `stdSemiBent_def`, `stdSemiBent_apply`,
  `isSemiBentVecBool_stdSemiBent`, `exists_isSemiBentVecBool`, `exists_isSemiBentFieldBool`.

## Mathematical Discrepancies and Repairs

1. In Lemma 4.4(2) (`main.tex:1007`), for a semi-bent Boolean function `f` in `2 * k` variables
   (`1 ≤ k`), evaluating `W_f(0) = 2 ^ (2 * k) - 2 * |supp(f)| ∈ {0, ± 2 ^ (k + 1)}` yields
   `|supp(f)| ∈ {2 ^ (2 * k - 1), 2 ^ (2 * k - 1) ± 2 ^ k}`
   (`IsSemiBentFieldBool.card_boolSupportFinset`, `IsSemiBentVecBool.card_boolSupportFinset`),
   not `2 ^ (2 * k - 1) ± 2 ^ (k - 1)`. The `4`-variable semi-bent function
   `semiBentCounterexample4 x = x 0 * x 1` (`k = 2`) has `f 0 = 0`
   and `|supp(f)| = 4 ∉ {8, 6, 10}`, formalized on `Fin 4 → ZMod 2`
   (`counterexample_lem44_semiBent_support`) and on any `16`-element characteristic-`2` field `Fq`
   (`counterexample_lem44_semiBent_support_field`).
2. In Lemma 4.4(2), Table 1 (`main.tex:1008-1022`), the frequency formulas
   `P = 2 ^ (2 * k - 3) + 2 ^ (k - 2)` and `N = 2 ^ (2 * k - 3) - 2 ^ (k - 2)` require `2 ≤ k`
   (`walsh_frequencies`), whereas the doubled identities `2 * P = 2 ^ (2 * k - 2) + 2 ^ (k - 1)`
   and `2 * N = 2 ^ (2 * k - 2) - 2 ^ (k - 1)` hold for all `1 ≤ k`
   (`two_mul_walsh_frequencies`).
-/

public section

namespace Papers.arxiv_2208_05107

/-! ### 1. Elementary `ZMod 2` Sign Helpers -/

section SignHelpers

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

private lemma neg_one_pow_zmod2_add_int (a b : ZMod 2) :
    (-1 : ℤ) ^ (a + b).val = (-1 : ℤ) ^ a.val * (-1 : ℤ) ^ b.val := by revert a b; decide

private lemma neg_one_pow_zmod2_eq_one_sub_two_ite (a : ZMod 2) :
    (-1 : ℤ) ^ a.val = 1 - 2 * (if a = 1 then 1 else 0) := by revert a; decide

private lemma sum_zmod2_pair_quad (a b : ZMod 2) :
    (∑ p : ZMod 2 × ZMod 2, (-1 : ℤ) ^ (p.1 * p.2 + (a * p.1 + b * p.2)).val) =
      2 * (-1 : ℤ) ^ (a * b).val := by revert a b; decide

private lemma sum_zmod2_pair_linear (a b : ZMod 2) :
    (∑ p : ZMod 2 × ZMod 2, (-1 : ℤ) ^ (a * p.1 + b * p.2).val) =
      if a = 0 ∧ b = 0 then 4 else 0 := by revert a b; decide

end SignHelpers

/-! ### 2. Bent and Semi-Bent Spectrum Identities (`\label{lem-4.4}`) and Counterexample -/

section Lemma44

attribute [local instance] ZMod.algebra

private lemma walsh_zero_eq_card_sub_two_mul_support {α : Type*} [Fintype α]
    (f : α → ZMod 2) (w0 : ℤ) (hw0 : w0 = ∑ x : α, (-1 : ℤ) ^ (f x).val) :
    w0 = (Fintype.card α : ℤ) - 2 * ((boolSupportFinset f).card : ℤ) := by
  classical
  rw [hw0]
  simp_rw [neg_one_pow_zmod2_eq_one_sub_two_ite, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_one, ← Finset.mul_sum]
  have hfilt : (∑ x : α, (if f x = 1 then (1 : ℤ) else 0)) = ((boolSupportFinset f).card : ℤ) := by
    simp_rw [← Finset.sum_filter, boolSupportFinset_def, Finset.sum_const, nsmul_one]
  rw [hfilt]

private lemma card_support_bent_of_walsh_zero {k : ℕ} (hk : 1 ≤ k) {c : ℕ} {w0 : ℤ}
    (hw0 : w0 = ((2 ^ (2 * k) : ℕ) : ℤ) - 2 * (c : ℤ))
    (hpm : w0 = (2 : ℤ) ^ k ∨ w0 = -((2 : ℤ) ^ k)) :
    c = 2 ^ (2 * k - 1) - 2 ^ (k - 1) ∨ c = 2 ^ (2 * k - 1) + 2 ^ (k - 1) := by
  have hp2k : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by
    rw [← pow_succ', show 2 * k - 1 + 1 = 2 * k by omega]
  have hpk : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ', show k - 1 + 1 = k by omega]
  have hle : 2 ^ (k - 1) ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hw0' : w0 = 2 * (2 ^ (2 * k - 1) : ℤ) - 2 * (c : ℤ) := by
    rw [hw0, hp2k]; push_cast; rfl
  rcases hpm with hpos | hneg
  · have hpk' : w0 = 2 * ((2 ^ (k - 1) : ℕ) : ℤ) := by
      rw [hpos, show (2 : ℤ) ^ k = ((2 ^ k : ℕ) : ℤ) by push_cast; rfl, hpk]; push_cast; rfl
    left; omega
  · have hpk' : w0 = -(2 * ((2 ^ (k - 1) : ℕ) : ℤ)) := by
      rw [hneg, show (2 : ℤ) ^ k = ((2 ^ k : ℕ) : ℤ) by push_cast; rfl, hpk]; push_cast; rfl
    right; omega

private lemma card_support_semibent_of_walsh_zero {k : ℕ} (hk : 1 ≤ k) {c : ℕ} {w0 : ℤ}
    (hw0 : w0 = ((2 ^ (2 * k) : ℕ) : ℤ) - 2 * (c : ℤ))
    (hvals : w0 = 0 ∨ w0 = (2 : ℤ) ^ (k + 1) ∨ w0 = -((2 : ℤ) ^ (k + 1))) :
    c = 2 ^ (2 * k - 1) ∨ c = 2 ^ (2 * k - 1) - 2 ^ k ∨ c = 2 ^ (2 * k - 1) + 2 ^ k := by
  have hp2k : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by
    rw [← pow_succ', show 2 * k - 1 + 1 = 2 * k by omega]
  have hle : 2 ^ k ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hw0' : w0 = 2 * ((2 ^ (2 * k - 1) : ℕ) : ℤ) - 2 * (c : ℤ) := by
    rw [hw0, hp2k]; push_cast; rfl
  rcases hvals with hz | hpos | hneg
  · left; omega
  · have hpk' : w0 = 2 * ((2 ^ k : ℕ) : ℤ) := by rw [hpos, pow_succ']; push_cast; rfl
    right; left; omega
  · have hpk' : w0 = -(2 * ((2 ^ k : ℕ) : ℤ)) := by rw [hneg, pow_succ']; push_cast; rfl
    right; right; omega

private lemma card_pos_neg_freq_of_bent {α : Type*} [Fintype α] {k : ℕ}
    (hk : 1 ≤ k) (hcard : Fintype.card α = 2 ^ (2 * k)) {W : α → ℤ}
    (hpm : ∀ x : α, W x = (2 : ℤ) ^ k ∨ W x = -((2 : ℤ) ^ k))
    (hsum : ∑ x : α, W x = (2 : ℤ) ^ (2 * k) ∨ ∑ x : α, W x = -((2 : ℤ) ^ (2 * k))) :
    let P := (Finset.univ.filter fun x : α ↦ W x = (2 : ℤ) ^ k).card
    let N := (Finset.univ.filter fun x : α ↦ W x = -((2 : ℤ) ^ k)).card
    (P = 2 ^ (2 * k - 1) + 2 ^ (k - 1) ∧ N = 2 ^ (2 * k - 1) - 2 ^ (k - 1)) ∨
      (P = 2 ^ (2 * k - 1) - 2 ^ (k - 1) ∧ N = 2 ^ (2 * k - 1) + 2 ^ (k - 1)) := by
  classical
  intro P N
  have h2k : (2 : ℤ) ^ k ≠ 0 := by positivity
  have hdisj : Disjoint (Finset.univ.filter fun x : α ↦ W x = (2 : ℤ) ^ k)
      (Finset.univ.filter fun x : α ↦ W x = -((2 : ℤ) ^ k)) := by
    rw [Finset.disjoint_left]; intro x hx0 hx1
    have e0 := (Finset.mem_filter.mp hx0).2; have e1 := (Finset.mem_filter.mp hx1).2; omega
  have hunion : (Finset.univ.filter fun x : α ↦ W x = (2 : ℤ) ^ k) ∪
      (Finset.univ.filter fun x : α ↦ W x = -((2 : ℤ) ^ k)) = Finset.univ := by
    ext x; simp [hpm x]
  have hPN : P + N = 2 ^ (2 * k) := by
    dsimp only [P, N]; rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, hcard]
  have hsumPN : ∑ x : α, W x = ((P : ℤ) - (N : ℤ)) * (2 : ℤ) ^ k := by
    rw [← hunion, Finset.sum_union hdisj,
      Finset.sum_congr rfl (fun x hx ↦ (Finset.mem_filter.mp hx).2),
      Finset.sum_congr rfl (fun x hx ↦ (Finset.mem_filter.mp hx).2),
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    change (P : ℤ) * (2 : ℤ) ^ k + (N : ℤ) * (-((2 : ℤ) ^ k)) = _; ring
  have h2_2k : (2 : ℤ) ^ (2 * k) = (2 : ℤ) ^ k * (2 : ℤ) ^ k := by
    rw [← pow_add, show k + k = 2 * k by omega]
  have hp1 : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by
    rw [← pow_succ', show 2 * k - 1 + 1 = 2 * k by omega]
  have hp2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ', show k - 1 + 1 = k by omega]
  have hle : 2 ^ (k - 1) ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  rcases hsum with hpos | hneg
  · have hdiff : (P : ℤ) - (N : ℤ) = ((2 ^ k : ℕ) : ℤ) := by
      push_cast; apply mul_right_cancel₀ h2k; linarith [hsumPN, hpos, h2_2k]
    left; omega
  · have hdiff : (P : ℤ) - (N : ℤ) = -((2 ^ k : ℕ) : ℤ) := by
      push_cast; apply mul_right_cancel₀ h2k; linarith [hsumPN, hneg, h2_2k]
    right; omega

private lemma card_semibent_freq_of_sums {α : Type*} [Fintype α] {k : ℕ}
    (hk : 1 ≤ k) (hcard : Fintype.card α = 2 ^ (2 * k)) {W : α → ℤ}
    (hvals : ∀ x : α, W x = 0 ∨ W x = (2 : ℤ) ^ (k + 1) ∨ W x = -((2 : ℤ) ^ (k + 1)))
    (hsum1 : ∑ x : α, W x = (2 : ℤ) ^ (2 * k))
    (hsum2 : ∑ x : α, W x ^ 2 = ((2 : ℤ) ^ (2 * k)) ^ 2) :
    let Z := (Finset.univ.filter fun x : α ↦ W x = 0).card
    let P := (Finset.univ.filter fun x : α ↦ W x = (2 : ℤ) ^ (k + 1)).card
    let N := (Finset.univ.filter fun x : α ↦ W x = -((2 : ℤ) ^ (k + 1))).card
    Z = 2 ^ (2 * k - 1) + 2 ^ (2 * k - 2) ∧
      2 * P = 2 ^ (2 * k - 2) + 2 ^ (k - 1) ∧
      2 * N = 2 ^ (2 * k - 2) - 2 ^ (k - 1) := by
  classical
  intro Z P N
  let S0 := Finset.univ.filter fun x : α ↦ W x = 0
  let Sp := Finset.univ.filter fun x : α ↦ W x = (2 : ℤ) ^ (k + 1)
  let Sn := Finset.univ.filter fun x : α ↦ W x = -((2 : ℤ) ^ (k + 1))
  have hq : (2 : ℤ) ^ (k + 1) ≠ 0 := by positivity
  have hd0p : Disjoint S0 Sp := Finset.disjoint_left.mpr fun x h0 hp ↦
    hq ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp h0).2)
  have hd0n : Disjoint S0 Sn := Finset.disjoint_left.mpr fun x h0 hn ↦ by
    have e0 := (Finset.mem_filter.mp h0).2; have en := (Finset.mem_filter.mp hn).2; omega
  have hdpn : Disjoint Sp Sn := Finset.disjoint_left.mpr fun x hp hn ↦ by
    have ep := (Finset.mem_filter.mp hp).2; have en := (Finset.mem_filter.mp hn).2; omega
  have hunion : S0 ∪ (Sp ∪ Sn) = Finset.univ := by
    ext x; simp only [S0, Sp, Sn, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]; exact hvals x
  have hZPN : Z + P + N = 2 ^ (2 * k) := by
    have hc1 := Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd0p, hd0n⟩)
    have hc2 := Finset.card_union_of_disjoint hdpn
    rw [hunion, Finset.card_univ, hcard] at hc1
    change 2 ^ (2 * k) = Z + (Sp ∪ Sn).card at hc1; change (Sp ∪ Sn).card = P + N at hc2; omega
  have hs1 : ∑ x : α, W x = ((P : ℤ) - (N : ℤ)) * (2 : ℤ) ^ (k + 1) := by
    rw [← hunion, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hd0p, hd0n⟩),
      Finset.sum_union hdpn, Finset.sum_eq_zero (fun x hx ↦ (Finset.mem_filter.mp hx).2),
      zero_add, Finset.sum_congr rfl (fun x hx ↦ (Finset.mem_filter.mp hx).2),
      Finset.sum_congr rfl (fun x hx ↦ (Finset.mem_filter.mp hx).2),
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    change (P : ℤ) * (2 : ℤ) ^ (k + 1) + (N : ℤ) * (-((2 : ℤ) ^ (k + 1))) = _; ring
  have hs2 : ∑ x : α, W x ^ 2 = ((P : ℤ) + (N : ℤ)) * ((2 : ℤ) ^ (k + 1)) ^ 2 := by
    rw [← hunion, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hd0p, hd0n⟩),
      Finset.sum_union hdpn,
      Finset.sum_eq_zero (fun x hx ↦ by
        rw [(Finset.mem_filter.mp hx).2, zero_pow (by decide)]),
      zero_add]
    have hsp : ∑ x ∈ Sp, W x ^ 2 = (P : ℤ) * ((2 : ℤ) ^ (k + 1)) ^ 2 := by
      rw [Finset.sum_congr rfl fun x hx ↦ congrArg (· ^ 2) (Finset.mem_filter.mp hx).2,
        Finset.sum_const, nsmul_eq_mul]
    have hsn : ∑ x ∈ Sn, W x ^ 2 = (N : ℤ) * ((2 : ℤ) ^ (k + 1)) ^ 2 := by
      rw [Finset.sum_congr rfl fun x hx ↦
          (congrArg (· ^ 2) (Finset.mem_filter.mp hx).2).trans (neg_sq _),
        Finset.sum_const, nsmul_eq_mul]
    rw [hsp, hsn]; ring
  have h2_2k_sq :
      ((2 : ℤ) ^ (2 * k)) ^ 2 = ((2 : ℤ) ^ (2 * k - 2)) * ((2 : ℤ) ^ (k + 1)) ^ 2 := by
    rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
  have hPN_add : (P : ℤ) + (N : ℤ) = (2 : ℤ) ^ (2 * k - 2) := by
    apply mul_right_cancel₀ (by positivity : ((2 : ℤ) ^ (k + 1)) ^ 2 ≠ 0)
    linarith [hs2, hsum2, h2_2k_sq]
  have h2_2k_fac : (2 : ℤ) ^ (2 * k) = (2 : ℤ) ^ (k - 1) * (2 : ℤ) ^ (k + 1) := by
    rw [← pow_add]; congr 1; omega
  have hPN_sub : (P : ℤ) - (N : ℤ) = (2 : ℤ) ^ (k - 1) := by
    apply mul_right_cancel₀ hq; linarith [hs1, hsum1, h2_2k_fac]
  have hPN_add_n : P + N = 2 ^ (2 * k - 2) := by exact_mod_cast hPN_add
  have hPN_sub_n : (P : ℤ) - (N : ℤ) = (2 ^ (k - 1) : ℕ) := by exact_mod_cast hPN_sub
  have hp_n1 : 2 ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by
    rw [← pow_succ', show 2 * k - 1 + 1 = 2 * k by omega]
  have hp_n2 : 2 ^ (2 * k - 1) = 2 * 2 ^ (2 * k - 2) := by
    rw [← pow_succ', show 2 * k - 2 + 1 = 2 * k - 1 by omega]
  exact ⟨by omega, by omega, by omega⟩

/-- Support cardinality of a bent Boolean function `f : Fq → ZMod 2` in `2 * k` dimensions over
`ZMod 2`: `|supp(f)| = 2 ^ (2 * k - 1) ∓ 2 ^ (k - 1)`. -/
theorem IsBentFieldBool.card_boolSupportFinset {Fq : Type*} [Field Fq] [Fintype Fq] [CharP Fq 2]
    {k : ℕ} {f : Fq → ZMod 2} (hf : IsBentFieldBool k f) :
    (boolSupportFinset f).card = 2 ^ (2 * k - 1) - 2 ^ (k - 1) ∨
      (boolSupportFinset f).card = 2 ^ (2 * k - 1) + 2 ^ (k - 1) := by
  classical
  obtain ⟨hk, hdim, hpm⟩ := (isBentFieldBool_def k f).mp hf
  have hcard : Fintype.card Fq = 2 ^ (2 * k) := by rw [card_eq_two_pow_finrank, hdim]
  have hw0 := walsh_zero_eq_card_sub_two_mul_support f (fieldWalshTransform f 0) (by
    simp [fieldWalshTransform_apply])
  rw [hcard] at hw0; exact card_support_bent_of_walsh_zero hk (by simpa using hw0) (hpm 0)

/-- Walsh dual formula for a bent Boolean function on `Fq`:
`fieldWalshTransform f x = 2 ^ k * (-1) ^ (bentDualField k f x).val`. -/
theorem IsBentFieldBool.walshTransform_eq_bentDual {Fq : Type*} [Field Fq] [Fintype Fq]
    [CharP Fq 2] {k : ℕ} {f : Fq → ZMod 2} (hf : IsBentFieldBool k f) (x : Fq) :
    fieldWalshTransform f x = (2 : ℤ) ^ k * (-1 : ℤ) ^ (bentDualField k f x).val := by
  rw [bentDualField_apply]
  rcases ((isBentFieldBool_def k f).mp hf).2.2 x with hpos | hneg
  · have hne : fieldWalshTransform f x ≠ -((2 : ℤ) ^ k) := by
      have hp : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
      omega
    rw [hpos, ite_eq_right_iff.mpr (fun hc ↦ absurd hc (hpos ▸ hne))]; simp
  · rw [hneg, ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc, ZMod.val_one, pow_one, mul_neg_one]

/-- The dual `bentDualField k f` of a bent Boolean function on `Fq` is bent. -/
theorem IsBentFieldBool.bentDual {Fq : Type*} [Field Fq] [Fintype Fq] [CharP Fq 2]
    {k : ℕ} {f : Fq → ZMod 2} (hf : IsBentFieldBool k f) :
    IsBentFieldBool k (bentDualField k f) := by
  obtain ⟨hk, hdim, _⟩ := (isBentFieldBool_def k f).mp hf
  rw [isBentFieldBool_def]; refine ⟨hk, hdim, fun a ↦ ?_⟩
  have hcard : Fintype.card Fq = 2 ^ (2 * k) := by rw [card_eq_two_pow_finrank, hdim]
  have hinv := sum_fieldWalshTransform_mul_trace f a; rw [hcard] at hinv
  have hdual_sum : (∑ x : Fq, fieldWalshTransform f x *
      (-1 : ℤ) ^ (Algebra.trace (ZMod 2) Fq (a * x)).val) =
      (2 : ℤ) ^ k * fieldWalshTransform (bentDualField k f) a := by
    rw [fieldWalshTransform_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [hf.walshTransform_eq_bentDual x, mul_assoc, ← neg_one_pow_zmod2_add_int]
  have hsum_comm : (∑ x : Fq, fieldWalshTransform f x *
      (-1 : ℤ) ^ (Algebra.trace (ZMod 2) Fq (x * a)).val) =
      (∑ x : Fq, fieldWalshTransform f x *
        (-1 : ℤ) ^ (Algebra.trace (ZMod 2) Fq (a * x)).val) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [mul_comm x a]
  rw [hsum_comm, hdual_sum, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℤ) ^ (2 * k) = (2 : ℤ) ^ k * (2 : ℤ) ^ k by
      rw [← pow_add, show k + k = 2 * k by omega], mul_assoc] at hinv
  have hwa := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ k ≠ 0) hinv
  rcases zmod2_eq_zero_or_one (f a) with h0 | h1
  · exact Or.inl (by rw [hwa, h0, ZMod.val_zero, pow_zero, mul_one])
  · exact Or.inr (by rw [hwa, h1, ZMod.val_one, pow_one, mul_neg_one])

/-- Walsh value frequencies `± 2 ^ k` of a bent Boolean function on `Fq`. -/
theorem IsBentFieldBool.walsh_frequencies {Fq : Type*} [Field Fq] [Fintype Fq] [CharP Fq 2]
    {k : ℕ} {f : Fq → ZMod 2} (hf : IsBentFieldBool k f) :
    let P := (Finset.univ.filter fun x : Fq ↦ fieldWalshTransform f x = (2 : ℤ) ^ k).card
    let N := (Finset.univ.filter fun x : Fq ↦ fieldWalshTransform f x = -((2 : ℤ) ^ k)).card
    (P = 2 ^ (2 * k - 1) + 2 ^ (k - 1) ∧ N = 2 ^ (2 * k - 1) - 2 ^ (k - 1)) ∨
      (P = 2 ^ (2 * k - 1) - 2 ^ (k - 1) ∧ N = 2 ^ (2 * k - 1) + 2 ^ (k - 1)) := by
  classical
  obtain ⟨hk, hdim, hpm⟩ := (isBentFieldBool_def k f).mp hf
  have hcard : Fintype.card Fq = 2 ^ (2 * k) := by rw [card_eq_two_pow_finrank, hdim]
  have hinv := sum_fieldWalshTransform_mul_trace f 0
  simp only [mul_zero, map_zero, ZMod.val_zero, pow_zero, mul_one, hcard, Nat.cast_pow,
    Nat.cast_ofNat] at hinv
  have hsum : ∑ x : Fq, fieldWalshTransform f x = (2 : ℤ) ^ (2 * k) ∨
      ∑ x : Fq, fieldWalshTransform f x = -((2 : ℤ) ^ (2 * k)) := by
    rcases zmod2_eq_zero_or_one (f 0) with h0 | h1
    · left; rw [hinv, h0, ZMod.val_zero, pow_zero, mul_one]
    · right; rw [hinv, h1, ZMod.val_one, pow_one, mul_neg_one]
  exact card_pos_neg_freq_of_bent hk hcard hpm hsum

/-- Support cardinality of a bent Boolean function on `Fin (2 * k) → ZMod 2`. -/
theorem IsBentVecBool.card_boolSupportFinset {k : ℕ} {f : (Fin (2 * k) → ZMod 2) → ZMod 2}
    (hf : IsBentVecBool f) :
    (boolSupportFinset f).card = 2 ^ (2 * k - 1) - 2 ^ (k - 1) ∨
      (boolSupportFinset f).card = 2 ^ (2 * k - 1) + 2 ^ (k - 1) := by
  obtain ⟨hk, hpm⟩ := (isBentVecBool_def f).mp hf
  have hcard : Fintype.card (Fin (2 * k) → ZMod 2) = 2 ^ (2 * k) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hw0 := walsh_zero_eq_card_sub_two_mul_support f (vecWalshTransform f 0) (by
    simp [vecWalshTransform_apply, dotProduct])
  rw [hcard] at hw0; exact card_support_bent_of_walsh_zero hk (by simpa using hw0) (hpm 0)

/-- Walsh dual formula for a bent Boolean function on `Fin (2 * k) → ZMod 2`. -/
theorem IsBentVecBool.walshTransform_eq_bentDual {k : ℕ} {f : (Fin (2 * k) → ZMod 2) → ZMod 2}
    (hf : IsBentVecBool f) (x : Fin (2 * k) → ZMod 2) :
    vecWalshTransform f x = (2 : ℤ) ^ k * (-1 : ℤ) ^ (bentDualVec f x).val := by
  rw [bentDualVec_apply]
  rcases ((isBentVecBool_def f).mp hf).2 x with hpos | hneg
  · have hne : vecWalshTransform f x ≠ -((2 : ℤ) ^ k) := by
      have hp : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
      omega
    rw [hpos, ite_eq_right_iff.mpr (fun hc ↦ absurd hc (hpos ▸ hne))]; simp
  · rw [hneg, ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc, ZMod.val_one, pow_one, mul_neg_one]

/-- The dual `bentDualVec f` of a bent Boolean function on `Fin (2 * k) → ZMod 2` is bent. -/
theorem IsBentVecBool.bentDual {k : ℕ} {f : (Fin (2 * k) → ZMod 2) → ZMod 2}
    (hf : IsBentVecBool f) : IsBentVecBool (bentDualVec f) := by
  obtain ⟨hk, _⟩ := (isBentVecBool_def f).mp hf
  rw [isBentVecBool_def]; refine ⟨hk, fun a ↦ ?_⟩
  have hinv := sum_vecWalshTransform_mul_dotProduct f a
  have hdual_sum : (∑ x : Fin (2 * k) → ZMod 2,
      vecWalshTransform f x * (-1 : ℤ) ^ (dotProduct a x).val) =
      (2 : ℤ) ^ k * vecWalshTransform (bentDualVec f) a := by
    rw [vecWalshTransform_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [hf.walshTransform_eq_bentDual x, mul_assoc, ← neg_one_pow_zmod2_add_int]
  have hsum_comm : (∑ x : Fin (2 * k) → ZMod 2,
      vecWalshTransform f x * (-1 : ℤ) ^ (dotProduct x a).val) =
      (∑ x : Fin (2 * k) → ZMod 2,
        vecWalshTransform f x * (-1 : ℤ) ^ (dotProduct a x).val) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [dotProduct_comm]
  rw [hsum_comm, hdual_sum, show (2 : ℤ) ^ (2 * k) = (2 : ℤ) ^ k * (2 : ℤ) ^ k by
    rw [← pow_add, show k + k = 2 * k by omega], mul_assoc] at hinv
  have hwa := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ k ≠ 0) hinv
  rcases zmod2_eq_zero_or_one (f a) with h0 | h1
  · exact Or.inl (by rw [hwa, h0, ZMod.val_zero, pow_zero, mul_one])
  · exact Or.inr (by rw [hwa, h1, ZMod.val_one, pow_one, mul_neg_one])

/-- Walsh value frequencies `± 2 ^ k` of a bent Boolean function on `Fin (2 * k) → ZMod 2`. -/
theorem IsBentVecBool.walsh_frequencies {k : ℕ} {f : (Fin (2 * k) → ZMod 2) → ZMod 2}
    (hf : IsBentVecBool f) :
    let P := (Finset.univ.filter fun x ↦ vecWalshTransform f x = (2 : ℤ) ^ k).card
    let N := (Finset.univ.filter fun x ↦ vecWalshTransform f x = -((2 : ℤ) ^ k)).card
    (P = 2 ^ (2 * k - 1) + 2 ^ (k - 1) ∧ N = 2 ^ (2 * k - 1) - 2 ^ (k - 1)) ∨
      (P = 2 ^ (2 * k - 1) - 2 ^ (k - 1) ∧ N = 2 ^ (2 * k - 1) + 2 ^ (k - 1)) := by
  obtain ⟨hk, hpm⟩ := (isBentVecBool_def f).mp hf
  have hcard : Fintype.card (Fin (2 * k) → ZMod 2) = 2 ^ (2 * k) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hinv := sum_vecWalshTransform_mul_dotProduct f 0
  simp only [dotProduct_zero, ZMod.val_zero, pow_zero, mul_one] at hinv
  have hsum : ∑ x : Fin (2 * k) → ZMod 2, vecWalshTransform f x = (2 : ℤ) ^ (2 * k) ∨
      ∑ x : Fin (2 * k) → ZMod 2, vecWalshTransform f x = -((2 : ℤ) ^ (2 * k)) := by
    rcases zmod2_eq_zero_or_one (f 0) with h0 | h1
    · left; rw [hinv, h0, ZMod.val_zero, pow_zero, mul_one]
    · right; rw [hinv, h1, ZMod.val_one, pow_one, mul_neg_one]
  exact card_pos_neg_freq_of_bent hk hcard hpm hsum

/-- Support cardinality of a semi-bent Boolean function on `Fq`:
`|supp(f)| ∈ {2 ^ (2 * k - 1), 2 ^ (2 * k - 1) ± 2 ^ k}`. -/
theorem IsSemiBentFieldBool.card_boolSupportFinset {Fq : Type*} [Field Fq] [Fintype Fq]
    [CharP Fq 2] {k : ℕ} {f : Fq → ZMod 2} (hf : IsSemiBentFieldBool k f) :
    (boolSupportFinset f).card = 2 ^ (2 * k - 1) ∨
      (boolSupportFinset f).card = 2 ^ (2 * k - 1) - 2 ^ k ∨
      (boolSupportFinset f).card = 2 ^ (2 * k - 1) + 2 ^ k := by
  classical
  obtain ⟨hk, hdim, hvals⟩ := (isSemiBentFieldBool_def k f).mp hf
  have hcard : Fintype.card Fq = 2 ^ (2 * k) := by rw [card_eq_two_pow_finrank, hdim]
  have hw0 := walsh_zero_eq_card_sub_two_mul_support f (fieldWalshTransform f 0) (by
    simp [fieldWalshTransform_apply])
  rw [hcard] at hw0; exact card_support_semibent_of_walsh_zero hk (by simpa using hw0) (hvals 0)

/-- Support cardinality of a semi-bent Boolean function on `Fin (2 * k) → ZMod 2`:
`|supp(f)| ∈ {2 ^ (2 * k - 1), 2 ^ (2 * k - 1) ± 2 ^ k}`. -/
theorem IsSemiBentVecBool.card_boolSupportFinset {k : ℕ} {f : (Fin (2 * k) → ZMod 2) → ZMod 2}
    (hf : IsSemiBentVecBool f) :
    (boolSupportFinset f).card = 2 ^ (2 * k - 1) ∨
      (boolSupportFinset f).card = 2 ^ (2 * k - 1) - 2 ^ k ∨
      (boolSupportFinset f).card = 2 ^ (2 * k - 1) + 2 ^ k := by
  obtain ⟨hk, hvals⟩ := (isSemiBentVecBool_def f).mp hf
  have hcard : Fintype.card (Fin (2 * k) → ZMod 2) = 2 ^ (2 * k) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hw0 := walsh_zero_eq_card_sub_two_mul_support f (vecWalshTransform f 0) (by
    simp [vecWalshTransform_apply, dotProduct])
  rw [hcard] at hw0; exact card_support_semibent_of_walsh_zero hk (by simpa using hw0) (hvals 0)

/-- Doubled Walsh spectrum frequencies (`1 ≤ k`, `f 0 = 0`) of a semi-bent function on `Fq`. -/
theorem IsSemiBentFieldBool.two_mul_walsh_frequencies {Fq : Type*} [Field Fq] [Fintype Fq]
    [CharP Fq 2] {k : ℕ} {f : Fq → ZMod 2} (hf : IsSemiBentFieldBool k f) (hf0 : f 0 = 0) :
    let Z := (Finset.univ.filter fun x : Fq ↦ fieldWalshTransform f x = 0).card
    let P := (Finset.univ.filter fun x : Fq ↦ fieldWalshTransform f x = (2 : ℤ) ^ (k + 1)).card
    let N :=
      (Finset.univ.filter fun x : Fq ↦ fieldWalshTransform f x = -((2 : ℤ) ^ (k + 1))).card
    Z = 2 ^ (2 * k - 1) + 2 ^ (2 * k - 2) ∧
      2 * P = 2 ^ (2 * k - 2) + 2 ^ (k - 1) ∧
      2 * N = 2 ^ (2 * k - 2) - 2 ^ (k - 1) := by
  classical
  obtain ⟨hk, hdim, hvals⟩ := (isSemiBentFieldBool_def k f).mp hf
  have hcard : Fintype.card Fq = 2 ^ (2 * k) := by rw [card_eq_two_pow_finrank, hdim]
  have hinv := sum_fieldWalshTransform_mul_trace f 0
  simp only [mul_zero, map_zero, ZMod.val_zero, pow_zero, mul_one, hcard, hf0] at hinv
  have hpv := sum_fieldWalshTransform_sq f; rw [hcard] at hpv
  exact card_semibent_freq_of_sums hk hcard hvals (by simpa using hinv) (by simpa using hpv)

/-- Exact Walsh spectrum frequencies (`2 ≤ k`, `f 0 = 0`) of a semi-bent function on `Fq`. -/
theorem IsSemiBentFieldBool.walsh_frequencies {Fq : Type*} [Field Fq] [Fintype Fq] [CharP Fq 2]
    {k : ℕ} {f : Fq → ZMod 2} (hf : IsSemiBentFieldBool k f) (hk2 : 2 ≤ k) (hf0 : f 0 = 0) :
    let Z := (Finset.univ.filter fun x : Fq ↦ fieldWalshTransform f x = 0).card
    let P := (Finset.univ.filter fun x : Fq ↦ fieldWalshTransform f x = (2 : ℤ) ^ (k + 1)).card
    let N :=
      (Finset.univ.filter fun x : Fq ↦ fieldWalshTransform f x = -((2 : ℤ) ^ (k + 1))).card
    Z = 2 ^ (2 * k - 1) + 2 ^ (2 * k - 2) ∧
      P = 2 ^ (2 * k - 3) + 2 ^ (k - 2) ∧
      N = 2 ^ (2 * k - 3) - 2 ^ (k - 2) := by
  obtain ⟨hZ, hP, hN⟩ := hf.two_mul_walsh_frequencies hf0
  have ha : 2 ^ (2 * k - 2) = 2 * 2 ^ (2 * k - 3) := by
    rw [← pow_succ', show 2 * k - 3 + 1 = 2 * k - 2 by omega]
  have hb : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
  exact ⟨hZ, by omega, by omega⟩

/-- Doubled Walsh spectrum frequencies (`1 ≤ k`, `f 0 = 0`) of a semi-bent function on
`Fin (2 * k) → ZMod 2`. -/
theorem IsSemiBentVecBool.two_mul_walsh_frequencies {k : ℕ}
    {f : (Fin (2 * k) → ZMod 2) → ZMod 2} (hf : IsSemiBentVecBool f) (hf0 : f 0 = 0) :
    let Z := (Finset.univ.filter fun x ↦ vecWalshTransform f x = 0).card
    let P := (Finset.univ.filter fun x ↦ vecWalshTransform f x = (2 : ℤ) ^ (k + 1)).card
    let N := (Finset.univ.filter fun x ↦ vecWalshTransform f x = -((2 : ℤ) ^ (k + 1))).card
    Z = 2 ^ (2 * k - 1) + 2 ^ (2 * k - 2) ∧
      2 * P = 2 ^ (2 * k - 2) + 2 ^ (k - 1) ∧
      2 * N = 2 ^ (2 * k - 2) - 2 ^ (k - 1) := by
  obtain ⟨hk, hvals⟩ := (isSemiBentVecBool_def f).mp hf
  have hcard : Fintype.card (Fin (2 * k) → ZMod 2) = 2 ^ (2 * k) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hinv := sum_vecWalshTransform_mul_dotProduct f 0
  simp only [dotProduct_zero, ZMod.val_zero, pow_zero, mul_one, hf0] at hinv
  exact card_semibent_freq_of_sums hk hcard hvals hinv (sum_vecWalshTransform_sq f)

/-- Exact Walsh spectrum frequencies (`2 ≤ k`, `f 0 = 0`) of a semi-bent function on
`Fin (2 * k) → ZMod 2`. -/
theorem IsSemiBentVecBool.walsh_frequencies {k : ℕ} {f : (Fin (2 * k) → ZMod 2) → ZMod 2}
    (hf : IsSemiBentVecBool f) (hk2 : 2 ≤ k) (hf0 : f 0 = 0) :
    let Z := (Finset.univ.filter fun x ↦ vecWalshTransform f x = 0).card
    let P := (Finset.univ.filter fun x ↦ vecWalshTransform f x = (2 : ℤ) ^ (k + 1)).card
    let N := (Finset.univ.filter fun x ↦ vecWalshTransform f x = -((2 : ℤ) ^ (k + 1))).card
    Z = 2 ^ (2 * k - 1) + 2 ^ (2 * k - 2) ∧
      P = 2 ^ (2 * k - 3) + 2 ^ (k - 2) ∧
      N = 2 ^ (2 * k - 3) - 2 ^ (k - 2) := by
  obtain ⟨hZ, hP, hN⟩ := hf.two_mul_walsh_frequencies hf0
  have ha : 2 ^ (2 * k - 2) = 2 * 2 ^ (2 * k - 3) := by
    rw [← pow_succ', show 2 * k - 3 + 1 = 2 * k - 2 by omega]
  have hb : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
  exact ⟨hZ, by omega, by omega⟩

/-- Four-variable semi-bent Boolean function `x 0 * x 1` on `Fin 4 → ZMod 2` with support size `4`
outside `{8, 6, 10}`. -/
def semiBentCounterexample4 (x : Fin 4 → ZMod 2) : ZMod 2 := x 0 * x 1

/-- Definitional unfolding of `semiBentCounterexample4`. -/
theorem semiBentCounterexample4_def :
    semiBentCounterexample4 = fun x : Fin 4 → ZMod 2 ↦ x 0 * x 1 := by rfl

/-- Evaluation lemma for `semiBentCounterexample4`. -/
@[simp, grind =]
theorem semiBentCounterexample4_apply (x : Fin 4 → ZMod 2) :
    semiBentCounterexample4 x = x 0 * x 1 := by rfl

private lemma vecWalshTransform_semiBentCounterexample4 (a : Fin 4 → ZMod 2) :
    vecWalshTransform semiBentCounterexample4 a =
      if a 2 = 0 ∧ a 3 = 0 then 8 * (-1 : ℤ) ^ (a 0 * a 1).val else 0 := by
  let e : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) ≃ (Fin 4 → ZMod 2) :=
    { toFun := fun t ↦ ![t.1.1, t.1.2, t.2.1, t.2.2]
      invFun := fun x ↦ ((x 0, x 1), (x 2, x 3))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun x ↦ by ext i; fin_cases i <;> rfl }
  rw [vecWalshTransform_apply, ← e.sum_comp, Fintype.sum_prod_type]
  have hterm (p q : ZMod 2 × ZMod 2) :
      (-1 : ℤ) ^ (semiBentCounterexample4 (e (p, q)) + dotProduct a (e (p, q))).val =
        (-1 : ℤ) ^ (p.1 * p.2 + (a 0 * p.1 + a 1 * p.2)).val *
        (-1 : ℤ) ^ (a 2 * q.1 + a 3 * q.2).val := by
    have hv : semiBentCounterexample4 (e (p, q)) + dotProduct a (e (p, q)) =
        (p.1 * p.2 + (a 0 * p.1 + a 1 * p.2)) + (a 2 * q.1 + a 3 * q.2) := by
      simp only [e, semiBentCounterexample4_apply, dotProduct, Fin.sum_univ_four,
        Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [hv, neg_one_pow_zmod2_add_int]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, sum_zmod2_pair_quad, sum_zmod2_pair_linear]
  split_ifs <;> ring

private lemma boolSupportFinset_card_of_walsh_zero {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    {c : ℕ} (hc : vecWalshTransform f 0 = (2 : ℤ) ^ n - 2 * (c : ℤ)) :
    (boolSupportFinset f).card = c := by
  have hw0 := walsh_zero_eq_card_sub_two_mul_support f (vecWalshTransform f 0) (by
    simp [vecWalshTransform_apply, dotProduct])
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hw0
  omega

/-- Counterexample on `Fin 4 → ZMod 2` (`k = 2`) refuting `|supp(f)| ∈ {2 ^ (n - 1), 2 ^ (n - 1) ±
2 ^ (k - 1)}` for semi-bent functions: `|supp(semiBentCounterexample4)| = 4 ≠ 8, 6, 10`. -/
theorem counterexample_lem44_semiBent_support :
    IsSemiBentVecBool (k := 2) semiBentCounterexample4 ∧
      semiBentCounterexample4 0 = 0 ∧
      (boolSupportFinset semiBentCounterexample4).card = 4 ∧
      (boolSupportFinset semiBentCounterexample4).card ∉
        ({2 ^ (4 - 1), 2 ^ (4 - 1) - 2 ^ (2 - 1), 2 ^ (4 - 1) + 2 ^ (2 - 1)} : Set ℕ) := by
  have hsb : IsSemiBentVecBool (k := 2) semiBentCounterexample4 := by
    rw [isSemiBentVecBool_def]; refine ⟨by decide, fun a ↦ ?_⟩
    rw [vecWalshTransform_semiBentCounterexample4]; split_ifs
    · rcases zmod2_eq_zero_or_one (a 0 * a 1) with h0 | h1
      · right; left; simp [h0]
      · right; right; simp [h1, ZMod.val_one]
    · left; rfl
  have hc4 : (boolSupportFinset semiBentCounterexample4).card = 4 := by
    apply boolSupportFinset_card_of_walsh_zero
    rw [vecWalshTransform_semiBentCounterexample4]; simp
  refine ⟨hsb, by simp [semiBentCounterexample4_apply], hc4, ?_⟩
  rw [hc4]; norm_num

/-- Transport of `semiBentCounterexample4` along `e : Fq ≃ₗ[ZMod 2] (Fin 4 → ZMod 2)` on
a `16`-element finite field `Fq` of characteristic `2`. -/
theorem counterexample_lem44_semiBent_support_field {Fq : Type*} [Field Fq] [Fintype Fq]
    [CharP Fq 2] (e : Fq ≃ₗ[ZMod 2] (Fin 4 → ZMod 2)) :
    IsSemiBentFieldBool 2 (semiBentCounterexample4 ∘ e) ∧
      (semiBentCounterexample4 ∘ e) 0 = 0 ∧
      (boolSupportFinset (semiBentCounterexample4 ∘ e)).card = 4 ∧
      (boolSupportFinset (semiBentCounterexample4 ∘ e)).card ∉
        ({2 ^ (4 - 1), 2 ^ (4 - 1) - 2 ^ (2 - 1), 2 ^ (4 - 1) + 2 ^ (2 - 1)} : Set ℕ) := by
  classical
  have hdim : Module.finrank (ZMod 2) Fq = 4 := by
    simpa [Module.finrank_fin_fun] using e.finrank_eq
  have hsb : IsSemiBentFieldBool 2 (semiBentCounterexample4 ∘ e) := by
    rw [isSemiBentFieldBool_def]; refine ⟨by decide, by rw [hdim], fun a ↦ ?_⟩
    rw [fieldWalshTransform_comp_linearEquiv e semiBentCounterexample4 a]
    exact ((isSemiBentVecBool_def (k := 2) semiBentCounterexample4).mp
      counterexample_lem44_semiBent_support.1).2 _
  have hcard : (boolSupportFinset (semiBentCounterexample4 ∘ e)).card = 4 := by
    calc (boolSupportFinset (semiBentCounterexample4 ∘ e)).card
        = (boolSupportFinset semiBentCounterexample4).card :=
          Finset.card_bij (fun x _ ↦ e x) (fun x hx ↦ by simpa using hx)
            (fun _ _ _ _ h ↦ e.injective h)
            (fun y hy ↦ ⟨e.symm y, by simpa using hy, e.apply_symm_apply y⟩)
      _ = 4 := counterexample_lem44_semiBent_support.2.2.1
  exact ⟨hsb, by simp [map_zero, semiBentCounterexample4_apply], hcard,
    by rw [hcard]; norm_num⟩

end Lemma44

/-! ### 3. Bridge to Abelian Plateaued Functions and General Bent / Semi-Bent Existence -/

section PlateauedBridgeAndExistence

attribute [local instance] ZMod.algebra

private lemma isClassFunctionOver_sign_vecBool {n : ℕ} (hn : 1 ≤ n)
    (f : (Fin n → ZMod 2) → ZMod 2) :
    IsClassFunctionOver (fun x : Fin n → ZMod 2 ↦ (-1 : ℂ) ^ (f x).val) := by
  rw [isClassFunctionOver_def]
  have h2 : ∀ x : Fin n → ZMod 2, 2 • x = 0 := fun x ↦
    funext fun i ↦ by rw [Pi.smul_apply, two_nsmul]; exact (by decide : ∀ z : ZMod 2, z + z = 0) _
  have hdvd := AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero h2
  have hexp : AddMonoid.exponent (Fin n → ZMod 2) = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
    · exfalso
      have h0 := AddMonoid.exponent_nsmul_eq_zero
        (Pi.single (⟨0, hn⟩ : Fin n) (1 : ZMod 2) : Fin n → ZMod 2)
      rw [h1, one_nsmul] at h0
      have h10 : (1 : ZMod 2) = 0 := by simpa using congrFun h0 ⟨0, hn⟩
      exact (by decide : (1 : ZMod 2) ≠ 0) h10
    · exact h2'
  refine ⟨fun x ↦ ⟨(-1 : ℤ) ^ (f x).val, by simp⟩, fun ℓ hcop x ↦ ?_⟩
  rw [hexp] at hcop
  have hmod1 : ℓ % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one ℓ with h0 | h1
    · exfalso
      have h1' : 2 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (dvd_refl 2)
      omega
    · exact h1
  have hsmul : ℓ • x = x := by
    conv_lhs => rw [← Nat.div_add_mod ℓ 2, add_nsmul, mul_comm, mul_nsmul, h2 ((ℓ / 2) • x),
      zero_add, hmod1, one_nsmul]
  rw [hsmul]

private lemma walsh_ne_zero_of_isRPlateauedVecBool_zero {n : ℕ}
    {f : (Fin n → ZMod 2) → ZMod 2} (hf : IsRPlateauedVecBool 0 f) (a : Fin n → ZMod 2) :
    vecWalshTransform f a ≠ 0 := by
  obtain ⟨⟨k, hk_add⟩, hvals⟩ := (isRPlateauedVecBool_def 0 f).mp hf
  have hn_eq : n = 2 * k := by omega
  have hdiv : (n + 0) / 2 = k := by omega
  have hsq_le : ∀ x : Fin n → ZMod 2, vecWalshTransform f x ^ 2 ≤ (2 : ℤ) ^ n := fun x ↦ by
    have h2n : ((2 : ℤ) ^ k) ^ 2 = (2 : ℤ) ^ n := by rw [← pow_mul, mul_comm, ← hn_eq]
    rcases hvals x with h0 | hp | hm
    · rw [h0]; positivity
    · rw [hp, hdiv, h2n]
    · rw [hm, hdiv, neg_sq, h2n]
  intro ha0
  have hlt := Finset.sum_lt_sum (s := Finset.univ) (fun x _ ↦ hsq_le x)
    ⟨a, Finset.mem_univ a, by rw [ha0, zero_pow two_ne_zero]; positivity⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← sq, sum_vecWalshTransform_sq] at hlt
  exact lt_irrefl _ hlt

/-- Characterization of `IsBentVecBool`: a `2 * k`-variable Boolean function is bent if and only if
`1 ≤ k` and it is `0`-plateaued (`IsRPlateauedVecBool 0 f`). -/
theorem isBentVecBool_iff_isRPlateauedVecBool_zero {k : ℕ}
    (f : (Fin (2 * k) → ZMod 2) → ZMod 2) :
    IsBentVecBool (k := k) f ↔ 1 ≤ k ∧ IsRPlateauedVecBool (n := 2 * k) 0 f := by
  refine ⟨fun hf ↦ ⟨((isBentVecBool_def f).mp hf).1, hf.isRPlateauedVecBool⟩, fun ⟨hk, hf⟩ ↦ ?_⟩
  rw [isBentVecBool_def]; refine ⟨hk, fun a ↦ ?_⟩
  have hne := walsh_ne_zero_of_isRPlateauedVecBool_zero hf a
  have h := ((isRPlateauedVecBool_def 0 f).mp hf).2 a
  rw [show (2 * k + 0) / 2 = k by omega] at h
  exact h.resolve_left hne

/-- For every `1 ≤ n` and every `r`-plateaued Boolean function `f : (Fin n → ZMod 2) → ZMod 2`,
its `±1` encoding `x ↦ (-1 : ℂ) ^ (f x).val` is a `2 ^ s`-plateaued class function over
`Fin n → ZMod 2`, with `s = n / 2 + 1` when `r = 0` (`f` bent) and `s = (n + r) / 2` when
`1 ≤ r`. -/
theorem isPlateauedOver_sign_of_isRPlateauedVecBool {n r : ℕ} (hn : 1 ≤ n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hf : IsRPlateauedVecBool r f) :
    IsPlateauedOver 2 (if r = 0 then n / 2 + 1 else (n + r) / 2)
      (fun x : Fin n → ZMod 2 ↦ (-1 : ℂ) ^ (f x).val) := by
  obtain ⟨heven, hvals⟩ := (isRPlateauedVecBool_def r f).mp hf
  set g : (Fin n → ZMod 2) → ℂ := fun x ↦ (-1 : ℂ) ^ (f x).val
  rw [isPlateauedOver_def]
  refine ⟨Nat.prime_two, isClassFunctionOver_sign_vecBool hn f, ?_, ?_⟩
  · by_cases hr0 : r = 0
    · subst hr0; simp only [↓reduceIte]
      obtain ⟨k, hk_add⟩ := heven
      have hdiv : n / 2 = k := by omega
      have hdiv' : (n + 0) / 2 = k := by omega
      rw [hdiv, isPlateauedMod_def]
      refine ⟨2 ^ k, fun χ ↦ ?_⟩
      obtain ⟨a, rfl⟩ := addChar_vec_surjective χ
      rw [dft_sign_vecAddChar]
      have hne := walsh_ne_zero_of_isRPlateauedVecBool_zero hf a
      rcases (hvals a).resolve_left hne with hp | hm
      · exact ⟨0, by rw [hp, hdiv']; push_cast; ring⟩
      · exact ⟨-1, by rw [hm, hdiv', pow_succ']; push_cast; ring⟩
    · simp only [hr0, ↓reduceIte]; rw [isPlateauedMod_def]
      refine ⟨0, fun χ ↦ ?_⟩
      obtain ⟨a, rfl⟩ := addChar_vec_surjective χ
      rw [dft_sign_vecAddChar]
      rcases hvals a with h0 | hp | hm
      · exact ⟨0, by rw [h0]; simp⟩
      · exact ⟨1, by rw [hp]; push_cast; ring⟩
      · exact ⟨-1, by rw [hm]; push_cast; ring⟩
  · by_cases hr0 : r = 0
    · subst hr0; simp only [↓reduceIte]
      obtain ⟨k, hk_add⟩ := heven
      have hn_eq : n = 2 * k := by omega
      have hk1 : 1 ≤ k := by omega
      have hdiv : n / 2 = k := by omega
      have hdiv' : (n + 0) / 2 = k := by omega
      rw [hdiv]
      have hpm : ∀ x : Fin n → ZMod 2,
          vecWalshTransform f x = (2 : ℤ) ^ k ∨ vecWalshTransform f x = -((2 : ℤ) ^ k) := fun x ↦ by
        simpa only [hdiv'] using
          (hvals x).resolve_left (walsh_ne_zero_of_isRPlateauedVecBool_zero hf x)
      have hcard : Fintype.card (Fin n → ZMod 2) = 2 ^ (2 * k) := by
        rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, hn_eq]
      have hinv := sum_vecWalshTransform_mul_dotProduct f 0
      simp only [dotProduct_zero, ZMod.val_zero, pow_zero, mul_one, hn_eq] at hinv
      have hsum : ∑ x : Fin n → ZMod 2, vecWalshTransform f x = (2 : ℤ) ^ (2 * k) ∨
          ∑ x : Fin n → ZMod 2, vecWalshTransform f x = -((2 : ℤ) ^ (2 * k)) := by
        rcases zmod2_eq_zero_or_one (f 0) with h0 | h1
        · left; rw [hinv, h0, ZMod.val_zero, pow_zero, mul_one]
        · right; rw [hinv, h1, ZMod.val_one, pow_one, mul_neg_one]
      have hpos_sub : 0 < 2 ^ (2 * k - 1) - 2 ^ (k - 1) :=
        Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
      have hpos_add : 0 < 2 ^ (2 * k - 1) + 2 ^ (k - 1) := by positivity
      have hexists_both : (∃ a, vecWalshTransform f a = (2 : ℤ) ^ k) ∧
          (∃ a, vecWalshTransform f a = -((2 : ℤ) ^ k)) := by
        have hfreq := card_pos_neg_freq_of_bent hk1 hcard hpm hsum
        dsimp only at hfreq
        rcases hfreq with ⟨hP, hN⟩ | ⟨hP, hN⟩
        · obtain ⟨ap, hap⟩ := Finset.card_pos.mp (hP.symm ▸ hpos_add)
          obtain ⟨an, han⟩ := Finset.card_pos.mp (hN.symm ▸ hpos_sub)
          exact ⟨⟨ap, (Finset.mem_filter.mp hap).2⟩, ⟨an, (Finset.mem_filter.mp han).2⟩⟩
        · obtain ⟨ap, hap⟩ := Finset.card_pos.mp (hP.symm ▸ hpos_sub)
          obtain ⟨an, han⟩ := Finset.card_pos.mp (hN.symm ▸ hpos_add)
          exact ⟨⟨ap, (Finset.mem_filter.mp hap).2⟩, ⟨an, (Finset.mem_filter.mp han).2⟩⟩
      obtain ⟨⟨ap, hap⟩, ⟨an, han⟩⟩ := hexists_both
      rw [isPlateauedMod_def]
      rintro ⟨c, hc⟩
      obtain ⟨mp, hmp⟩ := hc (vecAddChar ap)
      obtain ⟨mn, hmn⟩ := hc (vecAddChar an)
      rw [dft_sign_vecAddChar, hap] at hmp
      rw [dft_sign_vecAddChar, han] at hmn
      have hzp : (2 : ℤ) ^ k = (c : ℤ) + (2 : ℤ) ^ (k + 1 + 1) * mp := by exact_mod_cast hmp
      have hzn : -((2 : ℤ) ^ k) = (c : ℤ) + (2 : ℤ) ^ (k + 1 + 1) * mn := by exact_mod_cast hmn
      have hdiff : (2 : ℤ) ^ k * 2 = (2 : ℤ) ^ k * (4 * (mp - mn)) := by
        rw [pow_succ', pow_succ'] at hzp hzn
        linear_combination hzp - hzn
      have h12 := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ k ≠ 0) hdiff
      omega
    · simp only [hr0, ↓reduceIte]
      set q := (n + r) / 2
      obtain ⟨u, hu_add⟩ := heven
      have h2q : 2 * q = n + r := by omega
      have hex_nz : ∃ a : Fin n → ZMod 2, vecWalshTransform f a ≠ 0 := by
        by_contra hall0; push Not at hall0
        have hpv := sum_vecWalshTransform_sq f
        simp_rw [hall0, zero_pow two_ne_zero, Finset.sum_const_zero] at hpv
        exact (by positivity : ((2 : ℤ) ^ n) ^ 2 ≠ 0) hpv.symm
      have hex_z : ∃ a : Fin n → ZMod 2, vecWalshTransform f a = 0 := by
        by_contra hall_nz; push Not at hall_nz
        have hsq_eq : ∀ a : Fin n → ZMod 2, vecWalshTransform f a ^ 2 = (2 : ℤ) ^ (n + r) :=
          fun a ↦ by
            rcases (hvals a).resolve_left (hall_nz a) with hp | hm
            · rw [hp, ← pow_mul, mul_comm, h2q]
            · rw [hm, neg_sq, ← pow_mul, mul_comm, h2q]
        have hpv := sum_vecWalshTransform_sq f
        simp_rw [hsq_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_add,
          ← pow_mul] at hpv
        have hlt : (2 : ℤ) ^ (n * 2) < (2 : ℤ) ^ (n + (n + r)) :=
          pow_lt_pow_right₀ (by norm_num) (by omega)
        omega
      obtain ⟨a₁, ha₁_nz⟩ := hex_nz
      obtain ⟨a₀, ha₀_z⟩ := hex_z
      rw [isPlateauedMod_def]
      rintro ⟨c, hc⟩
      obtain ⟨m₁, hm₁⟩ := hc (vecAddChar a₁)
      obtain ⟨m₀, hm₀⟩ := hc (vecAddChar a₀)
      rw [dft_sign_vecAddChar] at hm₁
      rw [dft_sign_vecAddChar, ha₀_z, Int.cast_zero] at hm₀
      have hz1 : vecWalshTransform f a₁ = (c : ℤ) + (2 : ℤ) ^ (q + 1) * m₁ := by exact_mod_cast hm₁
      have hz0 : (0 : ℤ) = (c : ℤ) + (2 : ℤ) ^ (q + 1) * m₀ := by exact_mod_cast hm₀
      rcases (hvals a₁).resolve_left ha₁_nz with hp | hm
      · have hdiff : (2 : ℤ) ^ q * 1 = (2 : ℤ) ^ q * (2 * (m₁ - m₀)) := by
          rw [hp] at hz1; rw [pow_succ'] at hz1 hz0; linarith
        have := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ q ≠ 0) hdiff
        omega
      · have hdiff : (2 : ℤ) ^ q * (-1) = (2 : ℤ) ^ q * (2 * (m₁ - m₀)) := by
          rw [hm] at hz1; rw [pow_succ'] at hz1 hz0; linarith
        have := mul_left_cancel₀ (by positivity : (2 : ℤ) ^ q ≠ 0) hdiff
        omega

/-- Standard `2 * k`-variable Maiorana–McFarland quadratic Boolean function
`∑ i : Fin k, x_{2 i} x_{2 i + 1}` on `Fin (2 * k) → ZMod 2`. -/
def stdQuadBent (k : ℕ) (x : Fin (2 * k) → ZMod 2) : ZMod 2 :=
  ∑ i : Fin k, x ⟨2 * i.val, by omega⟩ * x ⟨2 * i.val + 1, by omega⟩

/-- Definitional expansion of `stdQuadBent`. -/
theorem stdQuadBent_def (k : ℕ) :
    stdQuadBent k = fun x : Fin (2 * k) → ZMod 2 ↦
      ∑ i : Fin k, x ⟨2 * i.val, by omega⟩ * x ⟨2 * i.val + 1, by omega⟩ := by rfl

/-- Pointwise evaluation of `stdQuadBent`. -/
@[simp, grind =]
theorem stdQuadBent_apply (k : ℕ) (x : Fin (2 * k) → ZMod 2) :
    stdQuadBent k x = ∑ i : Fin k, x ⟨2 * i.val, by omega⟩ * x ⟨2 * i.val + 1, by omega⟩ := by rfl

private def splitFin2kSucc (k : ℕ) :
    ((Fin (2 * k) → ZMod 2) × (ZMod 2 × ZMod 2)) ≃ (Fin (2 * (k + 1)) → ZMod 2) where
  toFun p j := if h : j.val < 2 * k then p.1 ⟨j.val, h⟩
    else if j.val = 2 * k then p.2.1 else p.2.2
  invFun x := (fun i ↦ x ⟨i.val, by omega⟩, (x ⟨2 * k, by omega⟩, x ⟨2 * k + 1, by omega⟩))
  left_inv := fun ⟨y, u, v⟩ ↦ by
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext ?_ ?_)
    · simp [i.isLt]
    · simp
    · have hlt : ¬ (2 * k + 1 < 2 * k) := by omega
      simp [hlt]
  right_inv x := funext fun j ↦ by
    have hj := j.isLt
    dsimp; split_ifs with h1 h2
    · rfl
    · exact congrArg x (Fin.ext (by simp [h2]))
    · exact congrArg x (Fin.ext (by simp; omega))

private lemma splitFin2kSucc_of_lt {k : ℕ} (y : Fin (2 * k) → ZMod 2) (p : ZMod 2 × ZMod 2)
    (j : Fin (2 * (k + 1))) (hj : j.val < 2 * k) :
    splitFin2kSucc k (y, p) j = y ⟨j.val, hj⟩ := by
  simp [splitFin2kSucc, hj]

private lemma splitFin2kSucc_two_mul {k : ℕ} (y : Fin (2 * k) → ZMod 2) (p : ZMod 2 × ZMod 2)
    (j : Fin (2 * (k + 1))) (hj : j.val = 2 * k) :
    splitFin2kSucc k (y, p) j = p.1 := by
  simp [splitFin2kSucc, hj]

private lemma splitFin2kSucc_two_mul_add_one {k : ℕ} (y : Fin (2 * k) → ZMod 2)
    (p : ZMod 2 × ZMod 2) (j : Fin (2 * (k + 1))) (hj : j.val = 2 * k + 1) :
    splitFin2kSucc k (y, p) j = p.2 := by
  have hlt : ¬ (2 * k + 1 < 2 * k) := by omega
  simp [splitFin2kSucc, hj, hlt]

private lemma dotProduct_splitFin2kSucc {k : ℕ} (a : Fin (2 * (k + 1)) → ZMod 2)
    (y : Fin (2 * k) → ZMod 2) (p : ZMod 2 × ZMod 2) :
    dotProduct a (splitFin2kSucc k (y, p)) =
      dotProduct (fun i : Fin (2 * k) ↦ a ⟨i.val, by omega⟩) y +
        (a ⟨2 * k, by omega⟩ * p.1 + a ⟨2 * k + 1, by omega⟩ * p.2) := by
  simp only [dotProduct]
  change (∑ j : Fin ((2 * k + 1) + 1), a j * splitFin2kSucc k (y, p) j) = _
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hsum : (∑ i : Fin (2 * k),
      a (Fin.castSucc (Fin.castSucc i)) *
        splitFin2kSucc k (y, p) (Fin.castSucc (Fin.castSucc i))) =
      ∑ i : Fin (2 * k), a ⟨i.val, by omega⟩ * y i :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [splitFin2kSucc_of_lt y p (Fin.castSucc (Fin.castSucc i)) i.isLt]; rfl
  have h1 : a (Fin.castSucc (Fin.last (2 * k))) *
      splitFin2kSucc k (y, p) (Fin.castSucc (Fin.last (2 * k))) =
      a ⟨2 * k, by omega⟩ * p.1 := by
    rw [splitFin2kSucc_two_mul y p (Fin.castSucc (Fin.last (2 * k))) rfl]; rfl
  have h2 : a (Fin.last (2 * k + 1)) * splitFin2kSucc k (y, p) (Fin.last (2 * k + 1)) =
      a ⟨2 * k + 1, by omega⟩ * p.2 := by
    rw [splitFin2kSucc_two_mul_add_one y p (Fin.last (2 * k + 1)) rfl]; rfl
  rw [hsum, h1, h2, add_assoc]

private lemma vecWalshTransform_stdQuadBent (k : ℕ) (a : Fin (2 * k) → ZMod 2) :
    vecWalshTransform (stdQuadBent k) a = (2 : ℤ) ^ k * (-1 : ℤ) ^ (stdQuadBent k a).val := by
  induction k with
  | zero =>
    have hx0 : ∀ x : Fin (2 * 0) → ZMod 2, x = 0 := fun x ↦ funext fun i ↦ absurd i.isLt (by omega)
    have huniv : (Finset.univ : Finset (Fin (2 * 0) → ZMod 2)) = {0} :=
      Finset.ext fun x ↦ ⟨fun _ ↦ Finset.mem_singleton.mpr (hx0 x), fun _ ↦ Finset.mem_univ x⟩
    rw [vecWalshTransform_apply, huniv, Finset.sum_singleton, hx0 a]
    simp [stdQuadBent_apply, dotProduct]
  | succ k ih =>
    rw [vecWalshTransform_apply, ← (splitFin2kSucc k).sum_comp, Fintype.sum_prod_type]
    let a' : Fin (2 * k) → ZMod 2 := fun i ↦ a ⟨i.val, by omega⟩
    let u₀ : ZMod 2 := a ⟨2 * k, by omega⟩
    let v₀ : ZMod 2 := a ⟨2 * k + 1, by omega⟩
    have hquad (y : Fin (2 * k) → ZMod 2) (p : ZMod 2 × ZMod 2) :
        stdQuadBent (k + 1) (splitFin2kSucc k (y, p)) = stdQuadBent k y + p.1 * p.2 := by
      rw [stdQuadBent_apply, Fin.sum_univ_castSucc, stdQuadBent_apply]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [splitFin2kSucc_of_lt y p _ (by have := i.isLt; simp),
          splitFin2kSucc_of_lt y p _ (by have := i.isLt; simp; omega)]
        congr 2
      · rw [splitFin2kSucc_two_mul y p _ rfl, splitFin2kSucc_two_mul_add_one y p _ rfl]
    have hterm (y : Fin (2 * k) → ZMod 2) (p : ZMod 2 × ZMod 2) :
        (-1 : ℤ) ^ (stdQuadBent (k + 1) (splitFin2kSucc k (y, p)) +
          dotProduct a (splitFin2kSucc k (y, p))).val =
          (-1 : ℤ) ^ (stdQuadBent k y + dotProduct a' y).val *
            (-1 : ℤ) ^ (p.1 * p.2 + (u₀ * p.1 + v₀ * p.2)).val := by
      rw [hquad y p, dotProduct_splitFin2kSucc a y p,
        show stdQuadBent k y + p.1 * p.2 + (dotProduct a' y + (u₀ * p.1 + v₀ * p.2)) =
          (stdQuadBent k y + dotProduct a' y) + (p.1 * p.2 + (u₀ * p.1 + v₀ * p.2)) by ring,
        neg_one_pow_zmod2_add_int]
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, sum_zmod2_pair_quad]
    rw [← vecWalshTransform_apply, ih a',
      show ((2 : ℤ) ^ k * (-1 : ℤ) ^ (stdQuadBent k a').val) *
        (2 * (-1 : ℤ) ^ (u₀ * v₀).val) =
        (2 : ℤ) ^ (k + 1) * ((-1 : ℤ) ^ (stdQuadBent k a').val * (-1 : ℤ) ^ (u₀ * v₀).val) by
        rw [pow_succ]; ring,
      ← neg_one_pow_zmod2_add_int]
    congr 2
    rw [stdQuadBent_apply (k + 1), Fin.sum_univ_castSucc, stdQuadBent_apply k]
    rfl

/-- For every `1 ≤ k`, `stdQuadBent k` is a bent Boolean function on `Fin (2 * k) → ZMod 2`
vanishing at `0`. -/
theorem isBentVecBool_stdQuadBent {k : ℕ} (hk : 1 ≤ k) :
    IsBentVecBool (k := k) (stdQuadBent k) ∧ stdQuadBent k 0 = 0 := by
  refine ⟨(isBentVecBool_def _).mpr ⟨hk, fun a ↦ ?_⟩, by simp [stdQuadBent_apply]⟩
  rw [vecWalshTransform_stdQuadBent]
  rcases zmod2_eq_zero_or_one (stdQuadBent k a) with h0 | h1
  · left; rw [h0]; simp
  · right; rw [h1, ZMod.val_one]; ring

/-- Existence of bent Boolean functions vanishing at `0` on `Fin (2 * k) → ZMod 2` for every
`1 ≤ k`. -/
theorem exists_isBentVecBool {k : ℕ} (hk : 1 ≤ k) :
    ∃ f : (Fin (2 * k) → ZMod 2) → ZMod 2, IsBentVecBool (k := k) f ∧ f 0 = 0 :=
  ⟨stdQuadBent k, isBentVecBool_stdQuadBent hk⟩

/-- Existence of bent Boolean functions vanishing at `0` on any finite field `Fq` of
characteristic `2` and even dimension `2 * k` (`1 ≤ k`) over `ZMod 2`. -/
theorem exists_isBentFieldBool {Fq : Type*} [Field Fq] [Fintype Fq] [CharP Fq 2] {k : ℕ}
    (hk : 1 ≤ k) (e : Fq ≃ₗ[ZMod 2] (Fin (2 * k) → ZMod 2)) :
    ∃ f : Fq → ZMod 2, IsBentFieldBool k f ∧ f 0 = 0 := by
  refine ⟨stdQuadBent k ∘ e, ?_, by simp [map_zero, stdQuadBent_apply]⟩
  rw [isBentFieldBool_def]
  refine ⟨hk, by simpa [Module.finrank_fin_fun] using e.finrank_eq, fun a ↦ ?_⟩
  rw [fieldWalshTransform_comp_linearEquiv e (stdQuadBent k) a]
  exact ((isBentVecBool_def (stdQuadBent k)).mp (isBentVecBool_stdQuadBent hk).1).2 _

/-- Standard `2 * k`-variable semi-bent Boolean function
`∑ i : Fin (k - 1), x_{2 i} x_{2 i + 1}` on `Fin (2 * k) → ZMod 2`. -/
def stdSemiBent (k : ℕ) (x : Fin (2 * k) → ZMod 2) : ZMod 2 :=
  ∑ i : Fin (k - 1), x ⟨2 * i.val, by omega⟩ * x ⟨2 * i.val + 1, by omega⟩

/-- Definitional expansion of `stdSemiBent`. -/
theorem stdSemiBent_def (k : ℕ) :
    stdSemiBent k = fun x : Fin (2 * k) → ZMod 2 ↦
      ∑ i : Fin (k - 1), x ⟨2 * i.val, by omega⟩ * x ⟨2 * i.val + 1, by omega⟩ := by rfl

/-- Pointwise evaluation of `stdSemiBent`. -/
@[simp, grind =]
theorem stdSemiBent_apply (k : ℕ) (x : Fin (2 * k) → ZMod 2) :
    stdSemiBent k x = ∑ i : Fin (k - 1), x ⟨2 * i.val, by omega⟩ * x ⟨2 * i.val + 1, by omega⟩ := by
  rfl

/-- For every `1 ≤ k`, `stdSemiBent k` is a semi-bent Boolean function on `Fin (2 * k) → ZMod 2`
vanishing at `0`. -/
theorem isSemiBentVecBool_stdSemiBent {k : ℕ} (hk : 1 ≤ k) :
    IsSemiBentVecBool (k := k) (stdSemiBent k) ∧ stdSemiBent k 0 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  refine ⟨(isSemiBentVecBool_def _).mpr ⟨hk, fun a ↦ ?_⟩, by simp [stdSemiBent_apply]⟩
  rw [vecWalshTransform_apply, ← (splitFin2kSucc m).sum_comp, Fintype.sum_prod_type]
  let a' : Fin (2 * m) → ZMod 2 := fun i ↦ a ⟨i.val, by omega⟩
  let u₀ : ZMod 2 := a ⟨2 * m, by omega⟩
  let v₀ : ZMod 2 := a ⟨2 * m + 1, by omega⟩
  have hsemi (y : Fin (2 * m) → ZMod 2) (p : ZMod 2 × ZMod 2) :
      stdSemiBent (m + 1) (splitFin2kSucc m (y, p)) = stdQuadBent m y := by
    rw [stdSemiBent_apply, stdQuadBent_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [splitFin2kSucc_of_lt y p _ (by have := i.isLt; simp),
      splitFin2kSucc_of_lt y p _ (by have := i.isLt; simp; omega)]
  have hterm (y : Fin (2 * m) → ZMod 2) (p : ZMod 2 × ZMod 2) :
      (-1 : ℤ) ^ (stdSemiBent (m + 1) (splitFin2kSucc m (y, p)) +
        dotProduct a (splitFin2kSucc m (y, p))).val =
        (-1 : ℤ) ^ (stdQuadBent m y + dotProduct a' y).val *
          (-1 : ℤ) ^ (u₀ * p.1 + v₀ * p.2).val := by
    rw [hsemi y p, dotProduct_splitFin2kSucc a y p, ← add_assoc, neg_one_pow_zmod2_add_int]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, sum_zmod2_pair_linear]
  rw [← vecWalshTransform_apply, vecWalshTransform_stdQuadBent m a']
  split_ifs
  · rcases zmod2_eq_zero_or_one (stdQuadBent m a') with h0 | h1
    · right; left; rw [h0, ZMod.val_zero, pow_zero, Nat.succ_eq_add_one, pow_succ]; ring
    · right; right; rw [h1, ZMod.val_one, pow_one, Nat.succ_eq_add_one, pow_succ]; ring
  · left; ring

/-- Existence of semi-bent Boolean functions vanishing at `0` on `Fin (2 * k) → ZMod 2` for every
`1 ≤ k`. -/
theorem exists_isSemiBentVecBool {k : ℕ} (hk : 1 ≤ k) :
    ∃ f : (Fin (2 * k) → ZMod 2) → ZMod 2, IsSemiBentVecBool (k := k) f ∧ f 0 = 0 :=
  ⟨stdSemiBent k, isSemiBentVecBool_stdSemiBent hk⟩

/-- Existence of semi-bent Boolean functions vanishing at `0` on any finite field `Fq` of
characteristic `2` and even dimension `2 * k` (`1 ≤ k`) over `ZMod 2`. -/
theorem exists_isSemiBentFieldBool {Fq : Type*} [Field Fq] [Fintype Fq] [CharP Fq 2] {k : ℕ}
    (hk : 1 ≤ k) (e : Fq ≃ₗ[ZMod 2] (Fin (2 * k) → ZMod 2)) :
    ∃ f : Fq → ZMod 2, IsSemiBentFieldBool k f ∧ f 0 = 0 := by
  refine ⟨stdSemiBent k ∘ e, ?_, by simp [map_zero, stdSemiBent_apply]⟩
  rw [isSemiBentFieldBool_def]
  refine ⟨hk, by simpa [Module.finrank_fin_fun] using e.finrank_eq, fun a ↦ ?_⟩
  rw [fieldWalshTransform_comp_linearEquiv e (stdSemiBent k) a]
  exact ((isSemiBentVecBool_def (stdSemiBent k)).mp (isSemiBentVecBool_stdSemiBent hk).1).2 _

end PlateauedBridgeAndExistence

end Papers.arxiv_2208_05107
