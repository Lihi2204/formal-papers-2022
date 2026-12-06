module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Perling, "Unfocused notes on the
   Markoff equation and T-Singularities", arXiv:2210.12982, https://arxiv.org/abs/2210.12982.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12982.FrobeniusWeights

import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Frobenius Words, Lattice Basis Splits, Complement Symmetry, and Prefix Extensions

Formalization of Section 3.2 (extended Frobenius indexing on `ℚ≥0 ∪ {1/0}`, primitive lattice
basis splits, Frobenius sequences `κ(i)`, `S(μ, ν)`, and `[2, S(μ, ν), 2]`, Item 3.9
complement symmetry, palindromicity, concatenation, and prefix extensions) of Markus Perling,
*Unfocused notes on the Markoff equation and T-Singularities* (`arXiv:2210.12982v1`).

## Main declarations & source correspondence

- **Extended Frobenius indexing & lattice basis split**:
  `sbPairToExtRat`, `frobeniusMarkoff`, `frobeniusMarkoff_sbAt`, `mem_range_frobeniusMarkoff_iff`,
  `injective_frobeniusMarkoff_iff`, `sbAt_mid_eq_add`, `sbAt_pathOfPair_mid`,
  `sbAt_lattice_basis_unique`, `sbAt_replicate_L`, `sbAt_replicate_R`.
- **Frobenius words & Item 3.9**: `frobeniusKappa`, `frobeniusS`,
  `frobeniusCF`, `frobeniusKappa_add_right`, `frobeniusCF_mem`, `coprime_div_symm`,
  `frobeniusS_swap`, `frobeniusS_length`, `frobeniusCF_length`, `frobeniusS_zipWith_add`,
  `frobeniusS_reverse`, `frobeniusCF_reverse`, `frobeniusS_one_right`, `frobeniusS_one_left`,
  `frobeniusCF_one_left`, `frobeniusS_concat`, `frobeniusS_snoc_L_prefix`,
  `frobeniusS_snoc_R_prefix`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_12982

/-! ### 1. Extended Frobenius Indexing and Primitive Lattice Basis Split -/
@[simp] private lemma sbRoot_left : sbRoot.left = (1, 0) := rfl
@[simp] private lemma sbRoot_mid : sbRoot.mid = (1, 1) := rfl
@[simp] private lemma sbRoot_right : sbRoot.right = (0, 1) := rfl
@[simp] private lemma sbLeft_left (S : SBTriple) : (sbLeft S).left = S.left := rfl
@[simp] private lemma sbLeft_mid (S : SBTriple) :
    (sbLeft S).mid = (S.left.1 + S.mid.1, S.left.2 + S.mid.2) := rfl
@[simp] private lemma sbLeft_right (S : SBTriple) : (sbLeft S).right = S.mid := rfl
@[simp] private lemma sbRight_left (S : SBTriple) : (sbRight S).left = S.mid := rfl
@[simp] private lemma sbRight_mid (S : SBTriple) :
    (sbRight S).mid = (S.mid.1 + S.right.1, S.mid.2 + S.right.2) := rfl
@[simp] private lemma sbRight_right (S : SBTriple) : (sbRight S).right = S.right := rfl
@[simp] private lemma sbMap_L_left (S : SBTriple) :
    (sbMap .L S).left = (S.left.1 + S.left.2, S.left.2) := by rw [sbMap_L S]
@[simp] private lemma sbMap_L_mid (S : SBTriple) :
    (sbMap .L S).mid = (S.mid.1 + S.mid.2, S.mid.2) := by rw [sbMap_L S]
@[simp] private lemma sbMap_L_right (S : SBTriple) :
    (sbMap .L S).right = (S.right.1 + S.right.2, S.right.2) := by rw [sbMap_L S]
/-- Map a Stern-Brocot pair `(a, b)` to `ℚ≥0 ∪ {1/0}` (`none` for `b = 0`). -/
def sbPairToExtRat (v : ℕ × ℕ) : Option {q : ℚ // 0 ≤ q} :=
  if v.2 = 0 then none
  else some ⟨(v.1 : ℚ) / v.2, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩
/-- Extended Frobenius indexing `m_{μ/ν}` from `ℚ≥0 ∪ {1/0}` to `ℤ`. -/
def frobeniusMarkoff : Option {q : ℚ // 0 ≤ q} → ℤ
  | none => 1 | some q => if h : 0 < q.1 then (markoffAt (sbEquiv.symm ⟨q.1, h⟩)).g else 2
/-- Root value `m_{1/0} = 1`. -/
@[simp] theorem frobeniusMarkoff_none : frobeniusMarkoff none = 1 := by rfl
/-- Root value `m_{0/1} = 2`. -/
@[simp] theorem frobeniusMarkoff_zero : frobeniusMarkoff (some 0) = 2 := by rfl
/-- Positive rational indexing `m_q = (markoffAt (sbEquiv.symm q)).g` for `0 < q`. -/
theorem frobeniusMarkoff_pos {q : ℚ} (hq : 0 < q) :
    frobeniusMarkoff (some ⟨q, hq.le⟩) = (markoffAt (sbEquiv.symm ⟨q, hq⟩)).g := by
  simp [frobeniusMarkoff, hq]
/-- Root value `m_{1/1} = 5`. -/
@[simp] theorem frobeniusMarkoff_one : frobeniusMarkoff (some ⟨1, zero_le_one⟩) = 5 := by
  rw [frobeniusMarkoff_pos one_pos]
  have h1 : sbEquiv.symm ⟨1, one_pos⟩ = [] := sbEquiv.injective
    ((sbEquiv.apply_symm_apply ⟨1, one_pos⟩).trans (Subtype.ext (by simp [sbEquiv_apply])).symm)
  simp [h1]
/-- Root triple `(m_{1/0}, m_{1/1}, m_{0/1}) = (1, 5, 2)`. -/
theorem frobeniusMarkoff_root : (frobeniusMarkoff none, frobeniusMarkoff (some ⟨1, zero_le_one⟩),
    frobeniusMarkoff (some ⟨0, le_rfl⟩)) = (1, 5, 2) := by
  simp [show (⟨0, le_rfl⟩ : {q : ℚ // 0 ≤ q}) = 0 from rfl]
/-- Compatibility of `frobeniusMarkoff` with Stern-Brocot and Markoff triples at every `p`. -/
theorem frobeniusMarkoff_sbAt (p : TreePath) :
    frobeniusMarkoff (sbPairToExtRat (sbAt p).left) = (markoffAt p).e ∧
    frobeniusMarkoff (sbPairToExtRat (sbAt p).mid) = (markoffAt p).g ∧
    frobeniusMarkoff (sbPairToExtRat (sbAt p).right) = (markoffAt p).f := by
  have hmid : ∀ q : TreePath, frobeniusMarkoff (sbPairToExtRat (sbAt q).mid) = (markoffAt q).g :=
    fun q ↦ by
      obtain ⟨h1, h2⟩ := sbAt_mid_pos q
      have hq : 0 < ((sbAt q).mid.1 : ℚ) / (sbAt q).mid.2 := div_pos (by positivity) (by positivity)
      rw [sbPairToExtRat, ite_eq_right h2.ne', frobeniusMarkoff_pos hq]
      have heq : (⟨((sbAt q).mid.1 : ℚ) / (sbAt q).mid.2, hq⟩ : {r : ℚ // 0 < r}) = sbEquiv q :=
        Subtype.ext (sbEquiv_apply q).symm
      rw [heq, sbEquiv.symm_apply_apply]
  induction p using List.reverseRecOn with
  | nil =>
    refine ⟨by simp [sbPairToExtRat], hmid [], ?_⟩
    have hr : sbPairToExtRat (sbAt []).right = some 0 := by simp [sbPairToExtRat]
    rw [hr, frobeniusMarkoff_zero]; rfl
  | append_singleton p d ih =>
    rcases ih with ⟨ihl, ihm, ihr⟩; have hm := hmid (p ++ [d])
    cases d
    · refine ⟨?_, hm, ?_⟩ <;> [simpa using ihl; simpa using ihm]
    · refine ⟨?_, hm, ?_⟩ <;> [simpa using ihm; simpa using ihr]
/-- `frobeniusMarkoff` surjects onto `{m : ℤ | IsMarkoffNumber m}`. -/
theorem mem_range_frobeniusMarkoff_iff (m : ℤ) :
    m ∈ Set.range frobeniusMarkoff ↔ TauCeti.IsMarkoffNumber m := by
  constructor
  · rintro ⟨x, rfl⟩; cases x with | none => exact TauCeti.isMarkoffNumber_one | some q =>
      dsimp [frobeniusMarkoff]; split_ifs with hq
      · rw [← RegularMarkoffTriple.toFin3_one]
        exact TauCeti.isMarkoffNumber_of_mem_positiveMarkoffTriples
          (markoffAt _).mem_positiveMarkoffTriples 1
      · exact TauCeti.isMarkoffNumber_two
  · intro hm; have h1 := hm.one_le
    rcases (by omega : m = 1 ∨ m = 2 ∨ 2 < m) with rfl | rfl | hm2
    · exact ⟨none, rfl⟩
    · exact ⟨some 0, rfl⟩
    · obtain ⟨a, b, ha, hab, hbm, heq⟩ := hm.exists_ordered_triple
      have hbm' : b < m := hbm.lt_of_ne fun h ↦ by subst h; nlinarith [sq_nonneg (b - a)]
      have hab' : a < b := hab.lt_of_ne fun h ↦ by
        subst h
        have hmem : (![a, m, a] : Fin 3 → ℤ) ∈ TauCeti.positiveMarkoffTriples :=
          TauCeti.mem_positiveMarkoffTriples.mpr ⟨TauCeti.mem_markoffSet.mpr (by
            simpa using by linear_combination heq), fun i ↦ by fin_cases i <;> simp <;> omega⟩
        have hns : ¬ TauCeti.IsSingularMarkoffTriple ![a, m, a] := fun hs ↦ by
          have := (TauCeti.isSingularMarkoffTriple_iff.mp hs).2 1; dsimp at this; omega
        exact absurd (TauCeti.injective_of_mem_positiveMarkoffTriples_of_not_isSingular hmem hns
          (by simp) : (0 : Fin 3) = 2) (by decide)
      rcases inMarkoffTree_or_swap ha (ha.trans hab') (hab'.trans hbm') hbm' hm2
          (by linear_combination heq) with ht | ht <;>
        (let T := RegularMarkoffTriple.ofInMarkoffTree ht; let q := sbEquiv (pathOfTriple T)
         refine ⟨some ⟨q.1, q.2.le⟩, ?_⟩
         rw [frobeniusMarkoff_pos q.2, show (⟨q.1, q.2⟩ : {r : ℚ // 0 < r}) = q from rfl,
           sbEquiv.symm_apply_apply, markoffAt_pathOfTriple]; rfl)
/-- `frobeniusMarkoff` is injective iff Frobenius's Markoff uniqueness conjecture holds. -/
theorem injective_frobeniusMarkoff_iff :
    Function.Injective frobeniusMarkoff ↔ TauCeti.MarkoffUniquenessConjecture := by
  rw [markoffUniquenessConjecture_iff_injective_g]; constructor
  · intro hinj T₁ T₂ hg
    let q₁ := sbEquiv (pathOfTriple T₁); let q₂ := sbEquiv (pathOfTriple T₂)
    have h1 : frobeniusMarkoff (some ⟨q₁.1, q₁.2.le⟩) = T₁.g := by
      rw [frobeniusMarkoff_pos q₁.2, sbEquiv.symm_apply_apply, markoffAt_pathOfTriple]
    have h2 : frobeniusMarkoff (some ⟨q₂.1, q₂.2.le⟩) = T₂.g := by
      rw [frobeniusMarkoff_pos q₂.2, sbEquiv.symm_apply_apply, markoffAt_pathOfTriple]
    have hsome : (⟨q₁.1, q₁.2.le⟩ : {q : ℚ // 0 ≤ q}) = ⟨q₂.1, q₂.2.le⟩ :=
      Option.some.inj (hinj (h1.trans (hg.trans h2.symm)))
    have hp := sbEquiv.injective (Subtype.ext (Subtype.mk.inj hsome))
    exact markoffEquiv.symm.injective (by simpa [markoffEquiv_symm_apply] using hp)
  · intro hinj x₁ x₂ hx
    have h5 : ∀ r : {q : ℚ // 0 < q}, 5 ≤ (markoffAt (sbEquiv.symm r)).g :=
      fun r ↦ (markoffAt _).five_le_g
    cases x₁ with
    | none => cases x₂ with | none => rfl | some q₂ =>
      dsimp [frobeniusMarkoff] at hx
      split_ifs at hx with hq₂ <;> [linarith [h5 ⟨q₂.1, hq₂⟩]; omega]
    | some q₁ => cases x₂ with
      | none =>
        dsimp [frobeniusMarkoff] at hx; split_ifs at hx with hq₁ <;>
          [linarith [h5 ⟨q₁.1, hq₁⟩]; omega]
      | some q₂ =>
        dsimp [frobeniusMarkoff] at hx; split_ifs at hx with hq₁ hq₂ hq₂
        · have hq := congrArg (fun r ↦ (sbEquiv r).1) (markoffAt_bijective.1 (hinj hx))
          simp only [Equiv.apply_symm_apply] at hq; exact congrArg some (Subtype.ext hq)
        · linarith [h5 ⟨q₁.1, hq₁⟩]
        · linarith [h5 ⟨q₂.1, hq₂⟩]
        · exact congrArg some (Subtype.ext (le_antisymm (not_lt.mp hq₁) q₁.2 |>.trans
            (le_antisymm (not_lt.mp hq₂) q₂.2).symm))
/-- At every Stern-Brocot node `p`, `(sbAt p).mid` is `(sbAt p).left + (sbAt p).right`. -/
theorem sbAt_mid_eq_add (p : TreePath) :
    (sbAt p).mid = ((sbAt p).left.1 + (sbAt p).right.1, (sbAt p).left.2 + (sbAt p).right.2) := by
  cases p using List.reverseRecOn with | nil => rfl | append_singleton q d => cases d <;> simp
/-- Stern-Brocot triple `sbAt (List.replicate n .L) = ((1, 0), (n + 1, 1), (n, 1))`. -/
theorem sbAt_replicate_L (n : ℕ) :
    sbAt (List.replicate n .L) = ⟨(1, 0), (n + 1, 1), (n, 1)⟩ := by
  induction n with | zero => rfl | succ n ih =>
    rw [List.replicate_succ', sbAt_snoc_L, ih]; ext <;> simp; omega
/-- Stern-Brocot triple `sbAt (List.replicate n .R) = ((1, n), (1, n + 1), (0, 1))`. -/
theorem sbAt_replicate_R (n : ℕ) :
    sbAt (List.replicate n .R) = ⟨(1, n), (1, n + 1), (0, 1)⟩ := by
  induction n with | zero => rfl | succ n ih =>
    rw [List.replicate_succ', sbAt_snoc_R, ih]; ext <;> simp
/-- For positive coprime `μ, ν`, `(sbAt (pathOfPair μ ν)).mid = (μ, ν)`. -/
theorem sbAt_pathOfPair_mid {μ ν : ℕ} (hμ : 0 < μ) (hν : 0 < ν) (hcop : Nat.Coprime μ ν) :
    (sbAt (pathOfPair μ ν)).mid = (μ, ν) := by
  let q : {r : ℚ // 0 < r} := ⟨(μ : ℚ) / ν, div_pos (Nat.cast_pos.mpr hμ) (Nat.cast_pos.mpr hν)⟩
  have hnum_pos : 0 < q.1.num := Rat.num_pos.mpr q.2
  have hnat : μ * q.1.den = q.1.num.natAbs * ν := by
    have hcross : (μ : ℤ) * q.1.den = q.1.num * ν := by
      exact_mod_cast (div_eq_div_iff (Nat.cast_ne_zero.mpr hν.ne')
        (Nat.cast_ne_zero.mpr q.1.den_nz)).mp q.1.num_div_den.symm
    zify; rw [abs_of_pos hnum_pos]; exact hcross
  have hμ_eq : q.1.num.natAbs = μ := Nat.dvd_antisymm
    (q.1.reduced.dvd_of_dvd_mul_right ⟨ν, hnat⟩) (hcop.dvd_of_dvd_mul_right ⟨q.1.den, hnat.symm⟩)
  have hν_eq : q.1.den = ν := mul_left_cancel₀ hμ.ne' (hnat.trans (hμ_eq ▸ rfl))
  have hp : sbEquiv.symm q = pathOfPair μ ν := by
    rw [sbEquiv_symm_apply, hμ_eq, hν_eq]
  have hrat :
      ((sbAt (pathOfPair μ ν)).mid.1 : ℚ) / (sbAt (pathOfPair μ ν)).mid.2 = (μ : ℚ) / ν := by
    have h := congrArg Subtype.val (sbEquiv.apply_symm_apply q); rwa [hp, sbEquiv_apply] at h
  obtain ⟨ha, hb⟩ := sbAt_mid_pos (pathOfPair μ ν)
  have hmul : (sbAt (pathOfPair μ ν)).mid.1 * ν = μ * (sbAt (pathOfPair μ ν)).mid.2 := by
    exact_mod_cast (div_eq_div_iff (Nat.cast_ne_zero.mpr hb.ne')
      (Nat.cast_ne_zero.mpr hν.ne')).mp hrat
  have h1 : (sbAt (pathOfPair μ ν)).mid.1 = μ := Nat.dvd_antisymm
    ((sbAt_mid_coprime _).dvd_of_dvd_mul_right ⟨ν, hmul.symm⟩)
    (hcop.dvd_of_dvd_mul_right ⟨_, hmul⟩)
  exact Prod.ext h1 (mul_left_cancel₀ hμ.ne' (by rw [← hmul, h1]))
private lemma int_eq_zero_of_dvd_of_lt {m d : ℤ} (hd : m ∣ d) (hlo : -m < d) (hhi : d < m) :
    d = 0 := by
  have hm0 : 0 ≤ m := by omega
  obtain ⟨k, rfl⟩ := hd; rcases (by omega : k ≤ -1 ∨ k = 0 ∨ 1 ≤ k) with hk | rfl | hk
  · exact absurd (mul_le_mul_of_nonneg_left hk hm0) (by omega)
  · simp
  · exact absurd (mul_le_mul_of_nonneg_left hk hm0) (by omega)
private lemma lattice_basis_aux {μ ν : ℕ} (hμ : 0 < μ) (hcop : Nat.Coprime μ ν)
    (S : SBTriple) (hadd : S.mid = (S.left.1 + S.right.1, S.left.2 + S.right.2))
    (hmid : S.mid = (μ, ν))
    (hunim1 : (S.left.1 : ℤ) * S.mid.2 - S.left.2 * S.mid.1 = 1)
    (hunim2 : (S.mid.1 : ℤ) * S.right.2 - S.mid.2 * S.right.1 = 1) :
    S.left ≠ S.right ∧
    ∀ x y : ℤ, ((x * ν - y * μ = 1 ∨ x * ν - y * μ = -1) ∧
      0 ≤ x ∧ x ≤ μ ∧ 0 ≤ y ∧ y ≤ ν) ↔
      (x = S.left.1 ∧ y = S.left.2) ∨ (x = S.right.1 ∧ y = S.right.2) := by
  rw [hmid] at hadd hunim1 hunim2
  have hsum1 : S.left.1 + S.right.1 = μ := (Prod.mk.inj hadd).1.symm
  have hsum2 : S.left.2 + S.right.2 = ν := (Prod.mk.inj hadd).2.symm
  have hl_det : (S.left.1 : ℤ) * ν - S.left.2 * μ = 1 := hunim1
  have hr_det : (S.right.1 : ℤ) * ν - S.right.2 * μ = -1 := by linarith
  have hne : S.left ≠ S.right := fun h ↦ by rw [h] at hl_det; linarith
  have hlμ : (S.left.1 : ℤ) ≤ μ := by omega
  have hrμ : (S.right.1 : ℤ) ≤ μ := by omega
  have hlν : (S.left.2 : ℤ) ≤ ν := by omega
  have hrν : (S.right.2 : ℤ) ≤ ν := by omega
  have hcopZ : IsCoprime (μ : ℤ) (ν : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have hμZ : (0 : ℤ) < μ := Nat.cast_pos.mpr hμ
  refine ⟨hne, fun x y ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨hdet | hdet, hx0, hxμ, hy0, hyν⟩
    · left
      have hx1 : 1 ≤ x := by by_contra h; rw [show x = 0 by omega] at hdet; nlinarith
      have hl1 : 1 ≤ (S.left.1 : ℤ) := by
        by_contra h; rw [show S.left.1 = 0 by omega] at hl_det; nlinarith
      have hmul : (μ : ℤ) ∣ (x - S.left.1) * ν :=
        ⟨y - S.left.2, by linear_combination hdet - hl_det⟩
      have hd0 := int_eq_zero_of_dvd_of_lt (hcopZ.dvd_of_dvd_mul_right hmul) (by omega) (by omega)
      have hxeq : x = S.left.1 := by omega
      have hyeq : (y - S.left.2) * (μ : ℤ) = 0 := by
        rw [hxeq] at hdet; linear_combination hl_det - hdet
      exact ⟨hxeq, sub_eq_zero.mp ((mul_eq_zero.mp hyeq).resolve_right hμZ.ne')⟩
    · right
      have hx1 : x ≤ (μ : ℤ) - 1 := by
        by_contra h; rw [show x = μ by omega] at hdet
        linarith [mul_nonneg (sub_nonneg.mpr hyν) hμZ.le]
      have hr1 : (S.right.1 : ℤ) ≤ (μ : ℤ) - 1 := by
        by_contra h; rw [show (S.right.1 : ℤ) = μ by omega] at hr_det
        linarith [mul_nonneg (sub_nonneg.mpr hrν) hμZ.le]
      have hmul : (μ : ℤ) ∣ (x - S.right.1) * ν :=
        ⟨y - S.right.2, by linear_combination hdet - hr_det⟩
      have hd0 := int_eq_zero_of_dvd_of_lt (hcopZ.dvd_of_dvd_mul_right hmul)
        (by have := Int.natCast_nonneg S.right.1; omega)
        (by have := Int.natCast_nonneg S.right.1; omega)
      have hxeq : x = S.right.1 := by omega
      have hyeq : (y - S.right.2) * (μ : ℤ) = 0 := by
        rw [hxeq] at hdet; linear_combination hr_det - hdet
      exact ⟨hxeq, sub_eq_zero.mp ((mul_eq_zero.mp hyeq).resolve_right hμZ.ne')⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨Or.inl hl_det, Int.natCast_nonneg _, hlμ, Int.natCast_nonneg _, hlν⟩
    · exact ⟨Or.inr hr_det, Int.natCast_nonneg _, hrμ, Int.natCast_nonneg _, hrν⟩
/-- Primitive lattice basis split: for coprime `μ, ν ≥ 1`, `(sbAt (pathOfPair μ ν)).left` and
`(sbAt (pathOfPair μ ν)).right` are the unique integer vectors `(x, y) ∈ [0, μ] × [0, ν]` with
`x * ν - y * μ = ±1`. -/
theorem sbAt_lattice_basis_unique {μ ν : ℕ} (hμ : 0 < μ) (hν : 0 < ν) (hcop : Nat.Coprime μ ν) :
    let S := sbAt (pathOfPair μ ν)
    S.left ≠ S.right ∧
    ∀ x y : ℤ, ((x * ν - y * μ = 1 ∨ x * ν - y * μ = -1) ∧
      0 ≤ x ∧ x ≤ μ ∧ 0 ≤ y ∧ y ≤ ν) ↔
      (x = S.left.1 ∧ y = S.left.2) ∨ (x = S.right.1 ∧ y = S.right.2) :=
  lattice_basis_aux hμ hcop (sbAt (pathOfPair μ ν)) (sbAt_mid_eq_add _)
    (sbAt_pathOfPair_mid hμ hν hcop) (sbAt_unimodular _).1 (sbAt_unimodular _).2.1

/-! ### 2. Frobenius Sequences, Complement Symmetry, and Prefix Extensions -/
/-- Step difference `κ(i) = ⌊i μ / ν⌋ - ⌊(i - 1) μ / ν⌋`. -/
@[expose] def frobeniusKappa (μ ν i : ℕ) : ℕ := (i * μ) / ν - ((i - 1) * μ) / ν
/-- Definitional unfolding of `frobeniusKappa`. -/
theorem frobeniusKappa_def (μ ν i : ℕ) : frobeniusKappa μ ν i = (i * μ) / ν - ((i - 1) * μ) / ν :=
  rfl
/-- Interior Frobenius sequence `S(μ, ν)` of even runs of `1`s and `2`s. -/
@[expose] def frobeniusS (μ ν : ℕ) : List ℕ :=
  if ν ≤ 1 then List.replicate (2 * (μ - 1)) 1
  else ((List.range (ν - 1)).flatMap fun j ↦
    List.replicate (2 * frobeniusKappa μ ν (j + 1)) 1 ++ [2, 2]) ++
    List.replicate (2 * frobeniusKappa μ ν 1) 1
/-- Definitional unfolding of `frobeniusS`. -/
theorem frobeniusS_def (μ ν : ℕ) : frobeniusS μ ν =
    if ν ≤ 1 then List.replicate (2 * (μ - 1)) 1
    else ((List.range (ν - 1)).flatMap fun j ↦
      List.replicate (2 * frobeniusKappa μ ν (j + 1)) 1 ++ [2, 2]) ++
      List.replicate (2 * frobeniusKappa μ ν 1) 1 := rfl
/-- Full Frobenius continued-fraction word `[2, S(μ, ν), 2]`. -/
@[expose] def frobeniusCF (μ ν : ℕ) : List ℕ := [2] ++ frobeniusS μ ν ++ [2]
/-- Definitional unfolding of `frobeniusCF`. -/
theorem frobeniusCF_def (μ ν : ℕ) : frobeniusCF μ ν = [2] ++ frobeniusS μ ν ++ [2] := rfl
/-- Shift identity `frobeniusKappa (μ + ν) ν i = frobeniusKappa μ ν i + 1` for `0 < ν, 1 ≤ i`. -/
theorem frobeniusKappa_add_right {μ ν i : ℕ} (hν : 0 < ν) (hi : 1 ≤ i) :
    frobeniusKappa (μ + ν) ν i = frobeniusKappa μ ν i + 1 := by
  have h1 : (i * (μ + ν)) / ν = (i * μ) / ν + i := by rw [mul_add, Nat.add_mul_div_right _ _ hν]
  have h2 : ((i - 1) * (μ + ν)) / ν = ((i - 1) * μ) / ν + (i - 1) := by
    rw [mul_add, Nat.add_mul_div_right _ _ hν]
  have hle := Nat.div_le_div_right (c := ν) (Nat.mul_le_mul_right μ (show i - 1 ≤ i by omega))
  dsimp [frobeniusKappa]; omega
private def frobeniusBool (μ ν : ℕ) : List Bool :=
  if ν ≤ 1 then List.replicate (μ - 1) false
  else ((List.range (ν - 1)).flatMap fun j ↦
    List.replicate (frobeniusKappa μ ν (j + 1)) false ++ [true]) ++
    List.replicate (frobeniusKappa μ ν 1) false
private def expandPairs (bs : List Bool) : List ℕ :=
  bs.flatMap fun b ↦ if b then [2, 2] else [1, 1]
private lemma expandPairs_nil : expandPairs [] = [] := rfl
private lemma expandPairs_cons (b : Bool) (bs : List Bool) :
    expandPairs (b :: bs) = (if b then [2, 2] else [1, 1]) ++ expandPairs bs := rfl
private lemma expandPairs_append (u v : List Bool) :
    expandPairs (u ++ v) = expandPairs u ++ expandPairs v := List.flatMap_append
private lemma expandPairs_replicate_false (k : ℕ) :
    expandPairs (List.replicate k false) = List.replicate (2 * k) 1 := by
  induction k with | zero => rfl | succ k ih =>
    rw [List.replicate_succ, expandPairs_cons, ite_eq_right Bool.false_ne_true, ih,
      show 2 * (k + 1) = 2 + 2 * k by omega, List.replicate_add]; rfl
private lemma expandPairs_replicate_true (k : ℕ) :
    expandPairs (List.replicate k true) = List.replicate (2 * k) 2 := by
  induction k with | zero => rfl | succ k ih =>
    rw [List.replicate_succ, expandPairs_cons, ite_eq_left rfl, ih,
      show 2 * (k + 1) = 2 + 2 * k by omega, List.replicate_add]; rfl
private lemma frobeniusS_eq_expandPairs (μ ν : ℕ) :
    frobeniusS μ ν = expandPairs (frobeniusBool μ ν) := by
  dsimp [frobeniusS, frobeniusBool]; split_ifs with hν
  · exact (expandPairs_replicate_false (μ - 1)).symm
  · rw [expandPairs_append, expandPairs_replicate_false]; congr 1
    induction (ν - 1) with | zero => rfl | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_append, expandPairs_append, ih]
      simp only [List.flatMap_singleton, expandPairs_append, expandPairs_replicate_false]; rfl
private lemma expandPairs_length (bs : List Bool) : (expandPairs bs).length = 2 * bs.length := by
  induction bs with | nil => rfl | cons b bs ih => cases b <;> simp [expandPairs_cons, ih] <;> omega
private lemma expandPairs_reverse (bs : List Bool) :
    (expandPairs bs).reverse = expandPairs bs.reverse := by
  induction bs with | nil => rfl | cons b bs ih =>
    cases b <;> simp [expandPairs_cons, expandPairs_append, expandPairs_nil, ih]
private lemma expandPairs_map_not (bs : List Bool) :
    expandPairs (bs.map Bool.not) = (expandPairs bs).map (3 - ·) := by
  induction bs with | nil => rfl | cons b bs ih => cases b <;> simp [expandPairs_cons, ih]
private lemma frobeniusS_mem {μ ν x : ℕ} (hx : x ∈ frobeniusS μ ν) : x = 1 ∨ x = 2 := by
  rw [frobeniusS_eq_expandPairs] at hx; obtain ⟨b, -, hb⟩ := List.mem_flatMap.mp hx
  cases b <;> [exact Or.inl (by simpa using hb); exact Or.inr (by simpa using hb)]
/-- Every entry of `frobeniusCF μ ν` is `1` or `2`. -/
theorem frobeniusCF_mem {μ ν x : ℕ} (hx : x ∈ frobeniusCF μ ν) : x = 1 ∨ x = 2 := by
  simp only [frobeniusCF_def, List.mem_append, List.mem_singleton] at hx
  rcases hx with (rfl | h) | rfl <;> [exact Or.inr rfl; exact frobeniusS_mem h; exact Or.inr rfl]
private lemma coprime_mod_ne_zero {a b m : ℕ} (hab : Nat.Coprime a b) (hm1 : 1 ≤ m) (hmb : m < b) :
    (m * a) % b ≠ 0 := fun h0 ↦ by
  have := Nat.le_of_dvd (by omega) (hab.symm.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h0))
  omega
private lemma div_add_div_eq_sub_one {b x y c : ℕ} (hb : 0 < b) (hx : x % b ≠ 0) (hy : y % b ≠ 0)
    (hsum : x + y = b * c) : x / b + y / b = c - 1 := by
  have hr1 : 1 ≤ x % b := Nat.pos_of_ne_zero hx; have hr2 : 1 ≤ y % b := Nat.pos_of_ne_zero hy
  have hlt1 := Nat.mod_lt x hb; have hlt2 := Nat.mod_lt y hb
  have hd1 := Nat.div_add_mod x b; have hd2 := Nat.div_add_mod y b
  have hmul : b * (x / b + y / b) + (x % b + y % b) = b * c := by linarith
  have hle : x / b + y / b ≤ c := by nlinarith
  obtain ⟨d, hd⟩ := (⟨c - (x / b + y / b), by rw [Nat.mul_sub, ← hmul]; omega⟩ : b ∣ x % b + y % b)
  have hd1' : d = 1 := by rcases (by omega : d = 0 ∨ d = 1 ∨ 2 ≤ d) with rfl | rfl | h <;> nlinarith
  have hmod : x % b + y % b = b := by rw [hd, hd1', mul_one]
  have hc := Nat.mul_left_cancel hb (by linarith : b * (x / b + y / b + 1) = b * c)
  rw [← hc, Nat.add_sub_cancel]
/-- Floor complement `⌊(b - m) a / b⌋ + ⌊m a / b⌋ = a - 1` for coprime `a, b` and `1 ≤ m < b`. -/
theorem coprime_div_symm {a b m : ℕ} (hab : Nat.Coprime a b) (hm1 : 1 ≤ m) (hmb : m < b) :
    ((b - m) * a) / b + (m * a) / b = a - 1 :=
  div_add_div_eq_sub_one (by omega) (coprime_mod_ne_zero hab (by omega) (by omega))
    (coprime_mod_ne_zero hab hm1 hmb) (by rw [← Nat.add_mul, Nat.sub_add_cancel hmb.le])
private lemma coprime_div_complement {μ ν k : ℕ} (hcop : Nat.Coprime μ ν)
    (hk1 : 1 ≤ k) (hk2 : k < μ + ν) :
    (k * ν) / (μ + ν) + (k * μ) / (μ + ν) = k - 1 :=
  div_add_div_eq_sub_one (by omega)
    (coprime_mod_ne_zero (Nat.coprime_add_self_right.mpr hcop.symm) hk1 hk2)
    (coprime_mod_ne_zero (by rw [Nat.add_comm]; exact Nat.coprime_add_self_right.mpr hcop) hk1 hk2)
    (by ring)
private lemma snake_step_le_iff {μ ν m k : ℕ} (hμ : 0 < μ) (hcop : Nat.Coprime μ ν)
    (hm1 : 1 ≤ m) (hmν : m < ν) :
    m ≤ (k * ν) / (μ + ν) ↔ m + (m * μ) / ν + 1 ≤ k := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  have hcop' : Nat.Coprime (μ + ν) ν := Nat.coprime_add_self_left.mpr hcop
  have hr1 : 1 ≤ (m * (μ + ν)) % ν := Nat.pos_of_ne_zero (coprime_mod_ne_zero hcop' hm1 hmν)
  have hlt : (m * (μ + ν)) % ν < ν := Nat.mod_lt _ (by omega)
  have hd := Nat.div_add_mod (m * (μ + ν)) ν
  have hdiv : (m * (μ + ν)) / ν = (m * μ) / ν + m := by
    rw [mul_add, Nat.add_mul_div_right _ _ (by omega)]
  rw [hdiv] at hd; constructor <;> intro h <;> nlinarith
private def beattyBool (μ ν : ℕ) : List Bool :=
  (List.range (μ + ν - 2)).map fun t ↦ decide (((t + 1) * ν) / (μ + ν) < ((t + 2) * ν) / (μ + ν))
private lemma flatMap_blocks_eq_map_range (s : ℕ → ℕ) (hs0 : s 0 = 0)
    (hmono : ∀ j, s j + 1 ≤ s (j + 1)) :
    ∀ m : ℕ, ((List.range m).flatMap fun j ↦ List.replicate (s (j + 1) - s j - 1) false ++ [true]) =
      (List.range (s m)).map fun t ↦ decide (∃ j < m, t + 1 = s (j + 1)) := by
  have hs_le : ∀ {a b}, a ≤ b → s a ≤ s b := fun {a b} hab ↦
    Nat.le_induction le_rfl (fun k _ ihs ↦ ihs.trans (by linarith [hmono k])) b hab
  intro m; induction m with | zero => simp [hs0] | succ m ih =>
    have hm := hmono m
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih]
    conv_rhs => rw [show s (m + 1) = s m + (s (m + 1) - s m - 1) + 1 by omega]
    rw [List.range_add, List.map_append, List.range_add, List.map_append,
      show List.range 1 = [0] from rfl, List.map_singleton, List.map_singleton]
    have hleft : ((List.range (s m)).map fun t ↦ decide (∃ j < m, t + 1 = s (j + 1))) =
        (List.range (s m)).map fun t ↦ decide (∃ j < m + 1, t + 1 = s (j + 1)) := by
      refine List.map_congr_left fun t ht ↦ ?_; have ht_lt : t < s m := List.mem_range.mp ht
      simp only [decide_eq_decide]
      refine ⟨fun ⟨j, hj, he⟩ ↦ ⟨j, by omega, he⟩, fun ⟨j, hj, he⟩ ↦ ?_⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt <;> [omega; exact ⟨j, hlt, he⟩]
    have hmid : (List.map (fun x ↦ s m + x) (List.range (s (m + 1) - s m - 1))).map
        (fun t ↦ decide (∃ j < m + 1, t + 1 = s (j + 1))) =
        List.replicate (s (m + 1) - s m - 1) false := by
      rw [List.map_map]; refine List.eq_replicate_iff.mpr ⟨by simp, fun b hb ↦ ?_⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
      have hx_lt : x < s (m + 1) - s m - 1 := List.mem_range.mp hx
      simp only [Function.comp_apply, decide_eq_false_iff_not]; rintro ⟨j, hj, he⟩
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
      · omega
      · have := hs_le (show j + 1 ≤ m by omega); omega
    have hlast : decide (∃ j < m + 1, (s m + (s (m + 1) - s m - 1) + 0) + 1 = s (j + 1)) = true :=
      decide_eq_true ⟨m, Nat.lt_succ_self m, by omega⟩
    rw [hleft, hmid, hlast, List.append_assoc]
private lemma frobeniusBool_eq_beattyBool {μ ν : ℕ} (hμ : 0 < μ) (hν : 0 < ν)
    (hcop : Nat.Coprime μ ν) : frobeniusBool μ ν = beattyBool μ ν := by
  by_cases hν1 : ν ≤ 1
  · obtain rfl : ν = 1 := by omega
    rw [frobeniusBool, ite_eq_left le_rfl, beattyBool, show μ + 1 - 2 = μ - 1 by omega]
    symm; refine List.eq_replicate_iff.mpr ⟨by simp, fun b hb ↦ ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb; have ht_lt : t < μ - 1 := List.mem_range.mp ht
    simp [Nat.div_eq_of_lt (by omega : t + 1 < μ + 1),
      Nat.div_eq_of_lt (by omega : t + 2 < μ + 1)]
  · have hν2 : 2 ≤ ν := by omega
    rw [frobeniusBool, ite_eq_right hν1]
    let s : ℕ → ℕ := fun i ↦ i + (i * μ) / ν
    have hs_mono : ∀ j, s j + 1 ≤ s (j + 1) := fun j ↦ by
      have := Nat.div_le_div_right (c := ν) (Nat.mul_le_mul_right μ (show j ≤ j + 1 by omega))
      dsimp [s]; omega
    have hsm_le : ∀ {a b}, a ≤ b → s a ≤ s b := fun {a b} hab ↦
      Nat.le_induction le_rfl (fun k _ ihs ↦ ihs.trans (by linarith [hs_mono k])) b hab
    have hkap : ∀ j, frobeniusKappa μ ν (j + 1) = s (j + 1) - s j - 1 := fun j ↦ by
      have := Nat.div_le_div_right (c := ν) (Nat.mul_le_mul_right μ (show j ≤ j + 1 by omega))
      dsimp [frobeniusKappa, s]; omega
    have htot : s (ν - 1) + (s 1 - s 0 - 1) = μ + ν - 2 := by
      have hsym := coprime_div_symm hcop (m := 1) (by omega) (by omega); dsimp only [s]
      generalize ((ν - 1) * μ) / ν = q2 at hsym ⊢; generalize (1 * μ) / ν = q1 at hsym ⊢
      have : (0 * μ) / ν = 0 := by simp
      omega
    simp only [hkap]; rw [flatMap_blocks_eq_map_range s (by simp [s]) hs_mono (ν - 1)]
    apply List.ext_getElem (by simp [beattyBool, htot])
    intro t ht1 ht2; have ht_lt : t < μ + ν - 2 := by simpa [beattyBool] using ht2
    simp only [beattyBool, List.getElem_map, List.getElem_range]
    have hstep : ((t + 1) * ν) / (μ + ν) < ((t + 2) * ν) / (μ + ν) ↔
        ∃ j < ν - 1, t + 1 = s (j + 1) := by
      constructor
      · intro hlt; set m := ((t + 2) * ν) / (μ + ν)
        have hm1 : 1 ≤ m := Nat.one_le_of_lt ((Nat.zero_le _).trans_lt hlt)
        have hmν : m < ν := (Nat.div_lt_iff_lt_mul (by omega)).mpr
          (by rw [mul_comm ν]; exact Nat.mul_lt_mul_of_pos_right (by omega : t + 2 < μ + ν) hν)
        have hge : s m + 1 ≤ t + 2 := (snake_step_le_iff hμ hcop hm1 hmν).mp le_rfl
        have hlt' : ¬ (s m + 1 ≤ t + 1) := fun h ↦ by
          have := (snake_step_le_iff hμ hcop hm1 hmν).mpr h; omega
        exact ⟨m - 1, by omega, by rw [Nat.sub_add_cancel hm1]; omega⟩
      · rintro ⟨j, hj, heq⟩; have hm1 : 1 ≤ j + 1 := by omega
        have hmν : j + 1 < ν := by omega
        have hs_def : j + 1 + (j + 1) * μ / ν = s (j + 1) := rfl
        have hge : j + 1 ≤ ((t + 2) * ν) / (μ + ν) :=
          (snake_step_le_iff hμ hcop hm1 hmν).mpr (by rw [hs_def, ← heq])
        have hlt' : ¬ (j + 1 ≤ ((t + 1) * ν) / (μ + ν)) := fun h ↦ by
          have := (snake_step_le_iff hμ hcop hm1 hmν).mp h; omega
        omega
    by_cases hlt_s : t < s (ν - 1)
    · rw [List.getElem_append_left (by simpa using hlt_s)]; simp [hstep]
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hlt_s), List.getElem_replicate]
      simp only [false_eq_decide_iff, not_lt]; by_contra hbad
      obtain ⟨j, hj, heq⟩ := hstep.mp (Nat.lt_of_not_ge hbad)
      have := hsm_le (show j + 1 ≤ ν - 1 by omega); omega
private lemma frobeniusBool_swap {μ ν : ℕ} (hμ : 0 < μ) (hν : 0 < ν) (hcop : Nat.Coprime μ ν) :
    frobeniusBool ν μ = (frobeniusBool μ ν).map Bool.not := by
  rw [frobeniusBool_eq_beattyBool hν hμ hcop.symm, frobeniusBool_eq_beattyBool hμ hν hcop]
  dsimp [beattyBool]; rw [Nat.add_comm ν μ, List.map_map]
  refine List.map_congr_left fun t ht ↦ ?_; have ht_lt : t < μ + ν - 2 := List.mem_range.mp ht
  have hc1 := coprime_div_complement hcop (k := t + 1) (by omega) (by omega)
  have hc2 := coprime_div_complement hcop (k := t + 2) (by omega) (by omega)
  have hle1 : ((t + 1) * ν) / (μ + ν) ≤ ((t + 2) * ν) / (μ + ν) :=
    Nat.div_le_div_right (by nlinarith)
  have hle2 : ((t + 1) * μ) / (μ + ν) ≤ ((t + 2) * μ) / (μ + ν) :=
    Nat.div_le_div_right (by nlinarith)
  dsimp only [Function.comp_apply]
  by_cases h : ((t + 1) * ν) / (μ + ν) < ((t + 2) * ν) / (μ + ν)
  · simp [h, show ¬ (((t + 1) * μ) / (μ + ν) < ((t + 2) * μ) / (μ + ν)) by omega]
  · simp [h, show ((t + 1) * μ) / (μ + ν) < ((t + 2) * μ) / (μ + ν) by omega]
/-- Complement symmetry: `S(ν, μ) = S(μ, ν).map (3 - ·)` for coprime `μ, ν ≥ 1`. -/
theorem frobeniusS_swap {μ ν : ℕ} (hμ : 0 < μ) (hν : 0 < ν) (hcop : Nat.Coprime μ ν) :
    frobeniusS ν μ = (frobeniusS μ ν).map (3 - ·) := by
  rw [frobeniusS_eq_expandPairs, frobeniusS_eq_expandPairs, frobeniusBool_swap hμ hν hcop,
    expandPairs_map_not]
/-- Length of `frobeniusS μ ν` equals `2 * (μ + ν - 2)` for coprime `μ, ν ≥ 1`. -/
theorem frobeniusS_length {μ ν : ℕ} (hμ : 0 < μ) (hν : 0 < ν) (hcop : Nat.Coprime μ ν) :
    (frobeniusS μ ν).length = 2 * (μ + ν - 2) := by
  rw [frobeniusS_eq_expandPairs, expandPairs_length, frobeniusBool_eq_beattyBool hμ hν hcop]
  simp [beattyBool]
/-- Length of `frobeniusCF μ ν` equals `2 * (μ + ν - 1)` for coprime `μ, ν ≥ 1`. -/
theorem frobeniusCF_length {μ ν : ℕ} (hμ : 0 < μ) (hν : 0 < ν) (hcop : Nat.Coprime μ ν) :
    (frobeniusCF μ ν).length = 2 * (μ + ν - 1) := by
  rw [frobeniusCF_def, List.length_append, List.length_append, frobeniusS_length hμ hν hcop]
  simp; omega
/-- Entrywise sum `x_i + y_i = 3` between `S(μ, ν)` and `S(ν, μ)` for coprime `μ, ν ≥ 1`. -/
theorem frobeniusS_zipWith_add {μ ν : ℕ} (hμ : 0 < μ) (hν : 0 < ν) (hcop : Nat.Coprime μ ν) :
    List.zipWith (· + ·) (frobeniusS μ ν) (frobeniusS ν μ) =
      List.replicate (2 * (μ + ν - 2)) 3 := by
  rw [frobeniusS_swap hμ hν hcop, ← frobeniusS_length hμ hν hcop]
  have hmem : ∀ x ∈ frobeniusS μ ν, x = 1 ∨ x = 2 := fun _ hx ↦ frobeniusS_mem hx
  generalize frobeniusS μ ν = l at hmem
  induction l with | nil => rfl | cons x xs ih =>
    rcases hmem x List.mem_cons_self with rfl | rfl <;>
      simp [ih fun y hy ↦ hmem y (List.mem_cons_of_mem _ hy), List.replicate_succ]
private lemma frobeniusBool_reverse {μ ν : ℕ} (hμ : 0 < μ) (hν : 0 < ν) (hcop : Nat.Coprime μ ν) :
    (frobeniusBool μ ν).reverse = frobeniusBool μ ν := by
  rw [frobeniusBool_eq_beattyBool hμ hν hcop]
  apply List.ext_getElem (by simp [beattyBool])
  intro t ht1 ht2; have ht_lt : t < μ + ν - 2 := by simpa [beattyBool] using ht2
  rw [List.getElem_reverse]
  simp only [beattyBool, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
  have hcop' : Nat.Coprime ν (μ + ν) := Nat.coprime_add_self_right.mpr hcop.symm
  have hs1 := coprime_div_symm hcop' (m := t + 1) (by omega) (by omega)
  have hs2 := coprime_div_symm hcop' (m := t + 2) (by omega) (by omega)
  rw [Nat.add_comm μ ν] at hs1 hs2 ⊢
  rw [show ν + μ - 2 - 1 - t + 1 = ν + μ - (t + 2) by omega,
      show ν + μ - 2 - 1 - t + 2 = ν + μ - (t + 1) by omega]
  by_cases h : ((t + 1) * ν) / (ν + μ) < ((t + 2) * ν) / (ν + μ)
  · simp [h, show (ν + μ - (t + 2)) * ν / (ν + μ) < (ν + μ - (t + 1)) * ν / (ν + μ) by omega]
  · simp [h, show ¬ ((ν + μ - (t + 2)) * ν / (ν + μ) < (ν + μ - (t + 1)) * ν / (ν + μ)) by omega]
/-- Palindrome symmetry `(frobeniusS μ ν).reverse = frobeniusS μ ν` for coprime `μ, ν ≥ 1`. -/
theorem frobeniusS_reverse {μ ν : ℕ} (hμ : 0 < μ) (hν : 0 < ν) (hcop : Nat.Coprime μ ν) :
    (frobeniusS μ ν).reverse = frobeniusS μ ν := by
  rw [frobeniusS_eq_expandPairs, expandPairs_reverse, frobeniusBool_reverse hμ hν hcop]
/-- Palindrome symmetry `(frobeniusCF μ ν).reverse = frobeniusCF μ ν` for coprime `μ, ν ≥ 1`. -/
theorem frobeniusCF_reverse {μ ν : ℕ} (hμ : 0 < μ) (hν : 0 < ν) (hcop : Nat.Coprime μ ν) :
    (frobeniusCF μ ν).reverse = frobeniusCF μ ν := by
  simp [frobeniusCF_def, frobeniusS_reverse hμ hν hcop]
private def morphL (bs : List Bool) : List Bool :=
  false :: bs.flatMap fun b ↦ if b then [true, false] else [false]
private lemma morphL_replicate_false (k : ℕ) :
    morphL (List.replicate k false) = List.replicate (k + 1) false := by
  induction k with | zero => rfl | succ k ih =>
    simp only [morphL, List.replicate_succ, List.flatMap_cons, Bool.false_eq_true, ↓reduceIte,
      List.singleton_append] at ih ⊢; rw [ih]
private lemma flatMap_morphL_replicate_false (k : ℕ) :
    (List.replicate k false).flatMap (fun b : Bool ↦ if b then [true, false] else [false]) =
      List.replicate k false := by
  induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, ih]
private lemma flatMap_morphL_replicate_true (k : ℕ) :
    (List.replicate k true).flatMap (fun b : Bool ↦ if b then [true, false] else [false]) =
      (List.replicate k [true, false]).flatten := by
  induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, ih]
private lemma blocks_shift_false (f : ℕ → ℕ) :
    ∀ m : ℕ, ((List.range m).flatMap fun j ↦ List.replicate (f j + 1) false ++ [true]) ++ [false] =
      false :: ((List.range m).flatMap fun j ↦ List.replicate (f j) false ++ [true, false]) := by
  intro m; induction m with | zero => rfl | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.replicate_succ,
      ← List.singleton_append (l := List.replicate (f m) false), ← List.append_assoc,
      ← List.append_assoc _ [false], ih]; simp [List.append_assoc]
private lemma frobeniusBool_add_right {μ ν : ℕ} (hμ : 0 < μ) (hν : 0 < ν) :
    frobeniusBool (μ + ν) ν = morphL (frobeniusBool μ ν) := by
  by_cases hν1 : ν ≤ 1
  · obtain rfl : ν = 1 := by omega
    rw [frobeniusBool, frobeniusBool, ite_eq_left le_rfl, ite_eq_left le_rfl,
      morphL_replicate_false, Nat.add_sub_cancel, Nat.sub_add_cancel hμ]
  · rw [frobeniusBool, frobeniusBool, ite_eq_right hν1, ite_eq_right hν1]
    have hkj : ∀ j, frobeniusKappa (μ + ν) ν (j + 1) = frobeniusKappa μ ν (j + 1) + 1 :=
      fun j ↦ frobeniusKappa_add_right hν (by omega)
    simp only [hkj]
    rw [show List.replicate (frobeniusKappa μ ν 1 + 1) false =
        [false] ++ List.replicate (frobeniusKappa μ ν 1) false by
          rw [Nat.add_comm, List.replicate_add]; rfl,
      ← List.append_assoc, blocks_shift_false (fun j ↦ frobeniusKappa μ ν (j + 1)) (ν - 1)]
    simp only [morphL, List.cons_append, List.cons.injEq, true_and, List.flatMap_append,
      flatMap_morphL_replicate_false]; congr 1
    induction (ν - 1) with | zero => rfl | succ m ih =>
      simp [List.range_succ, List.flatMap_append, ih, flatMap_morphL_replicate_false]
private lemma morphL_concat_tf (u v : List Bool) :
    morphL (u ++ [true, false] ++ v) = morphL u ++ [true, false] ++ morphL v := by
  simp [morphL, List.flatMap_append, List.append_assoc]
private lemma morphL_concat_ft (u v : List Bool) :
    morphL (u ++ [false, true] ++ v) = morphL u ++ [false, true] ++ morphL v := by
  simp [morphL, List.flatMap_append, List.append_assoc]
private lemma frobeniusBool_one_left (ν : ℕ) (hν : 0 < ν) :
    frobeniusBool 1 ν = List.replicate (ν - 1) true := by
  by_cases hν1 : ν ≤ 1
  · obtain rfl : ν = 1 := by omega
    rfl
  · rw [frobeniusBool, ite_eq_right hν1]
    have hk0 : ∀ j < ν - 1, frobeniusKappa 1 ν (j + 1) = 0 := fun j hj ↦ by
      simp [frobeniusKappa, Nat.div_eq_of_lt (by omega : j + 1 < ν),
        Nat.div_eq_of_lt (by omega : j < ν)]
    rw [hk0 0 (by omega), List.replicate_zero, List.append_nil]
    have : ∀ m ≤ ν - 1, ((List.range m).flatMap fun j ↦
        List.replicate (frobeniusKappa 1 ν (j + 1)) false ++ [true]) = List.replicate m true := by
      intro m hm; induction m with | zero => rfl | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih (by omega),
          hk0 m (by omega), List.replicate_zero, List.nil_append, List.replicate_succ']
    exact this (ν - 1) le_rfl
/-- On the Fibonacci branch (`ν = 1`), `frobeniusS μ 1 = List.replicate (2 * (μ - 1)) 1`. -/
theorem frobeniusS_one_right (μ : ℕ) : frobeniusS μ 1 = List.replicate (2 * (μ - 1)) 1 := by
  simp [frobeniusS]
/-- On the Pell branch (`μ = 1, 0 < ν`), `frobeniusS 1 ν = List.replicate (2 * (ν - 1)) 2`. -/
theorem frobeniusS_one_left {ν : ℕ} (hν : 0 < ν) :
    frobeniusS 1 ν = List.replicate (2 * (ν - 1)) 2 := by
  rw [frobeniusS_eq_expandPairs, frobeniusBool_one_left ν hν, expandPairs_replicate_true]
/-- On the Pell branch (`μ = 1, 0 < ν`), `frobeniusCF 1 ν = List.replicate (2 * ν) 2`. -/
theorem frobeniusCF_one_left {ν : ℕ} (hν : 0 < ν) :
    frobeniusCF 1 ν = List.replicate (2 * ν) 2 := by
  rw [frobeniusCF_def, frobeniusS_one_left hν, List.singleton_append, ← List.replicate_succ,
    ← List.replicate_succ', show 2 * (ν - 1) + 2 = 2 * ν by omega]
private lemma frobeniusBool_succ_base (k : ℕ) :
    frobeniusBool (k + 2) (k + 1) = false :: (List.replicate k [true, false]).flatten := by
  have h1 : frobeniusBool (k + 2) (k + 1) = morphL (frobeniusBool 1 (k + 1)) := by
    simpa [Nat.add_comm 1 (k + 1)] using frobeniusBool_add_right zero_lt_one (by omega : 0 < k + 1)
  rw [h1, frobeniusBool_one_left (k + 1) (by omega), Nat.add_sub_cancel, morphL,
    flatMap_morphL_replicate_true]
private lemma sbAt_left_right_pos {p : TreePath} (hμ : 1 < (sbAt p).mid.1)
    (hν : 1 < (sbAt p).mid.2) :
    0 < (sbAt p).left.1 ∧ 0 < (sbAt p).left.2 ∧
      0 < (sbAt p).right.1 ∧ 0 < (sbAt p).right.2 := by
  have hunim := sbAt_unimodular p
  have hl1 : 0 < (sbAt p).left.1 := by
    by_contra h; rw [Nat.eq_zero_of_not_pos h] at hunim; norm_num at hunim
    nlinarith [Int.natCast_nonneg (sbAt p).left.2, Int.natCast_nonneg (sbAt p).mid.1]
  have hl2 : 0 < (sbAt p).left.2 := by
    by_contra h; rw [Nat.eq_zero_of_not_pos h] at hunim; norm_num at hunim
    have : ((sbAt p).left.1 : ℤ) * (sbAt p).mid.2 = 1 := by linarith [hunim.1]
    have : (2 : ℤ) ≤ (sbAt p).mid.2 := by exact_mod_cast hν
    nlinarith [Int.natCast_nonneg (sbAt p).left.1]
  have hr1 : 0 < (sbAt p).right.1 := by
    by_contra h; rw [Nat.eq_zero_of_not_pos h] at hunim; norm_num at hunim
    have h1 : ((sbAt p).mid.1 : ℤ) * (sbAt p).right.2 = 1 := by linarith [hunim.2.1]
    have h2 : (2 : ℤ) ≤ (sbAt p).mid.1 := by exact_mod_cast hμ
    rcases Nat.eq_zero_or_pos (sbAt p).right.2 with hr0 | hrp
    · rw [hr0] at h1; norm_num at h1
    · have : (1 : ℤ) ≤ (sbAt p).right.2 := by exact_mod_cast hrp
      nlinarith
  have hr2 : 0 < (sbAt p).right.2 := by
    by_contra h; rw [Nat.eq_zero_of_not_pos h] at hunim; norm_num at hunim
    nlinarith [Int.natCast_nonneg (sbAt p).right.1, Int.natCast_nonneg (sbAt p).mid.2]
  exact ⟨hl1, hl2, hr1, hr2⟩
private def frobeniusBoolConcatAt (p : TreePath) : Prop :=
  1 < (sbAt p).mid.1 → 1 < (sbAt p).mid.2 →
    frobeniusBool (sbAt p).mid.1 (sbAt p).mid.2 =
      frobeniusBool (sbAt p).left.1 (sbAt p).left.2 ++ [true, false] ++
        frobeniusBool (sbAt p).right.1 (sbAt p).right.2 ∧
    frobeniusBool (sbAt p).mid.1 (sbAt p).mid.2 =
      frobeniusBool (sbAt p).right.1 (sbAt p).right.2 ++ [false, true] ++
        frobeniusBool (sbAt p).left.1 (sbAt p).left.2
private lemma frobeniusBool_concat_sbAt : ∀ p : TreePath, frobeniusBoolConcatAt p := by
  have hL_case : ∀ q : TreePath, frobeniusBoolConcatAt q → frobeniusBoolConcatAt (.L :: q) := by
    intro q ihq hμL hνL
    simp only [sbAt_cons, sbMap_L_left, sbMap_L_mid, sbMap_L_right] at hμL hνL ⊢
    obtain ⟨hm1, hm2⟩ := sbAt_mid_pos q; have hunim := sbAt_unimodular q
    have hadd := sbAt_mid_eq_add q
    have hsum1 : (sbAt q).left.1 + (sbAt q).right.1 = (sbAt q).mid.1 := (Prod.mk.inj hadd).1.symm
    have hsum2 : (sbAt q).left.2 + (sbAt q).right.2 = (sbAt q).mid.2 := (Prod.mk.inj hadd).2.symm
    rcases eq_or_lt_of_le (show 1 ≤ (sbAt q).mid.1 from hm1) with hμ1 | hμ_gt
    · have hl1 : (sbAt q).left.1 = 1 ∧ (sbAt q).right.1 = 0 := by
        rcases Nat.eq_zero_or_pos (sbAt q).left.1 with h0 | hp
        · rw [h0] at hunim; norm_num at hunim
          have : ((sbAt q).left.2 : ℤ) * (sbAt q).mid.1 = -1 := by linarith [hunim.1]
          nlinarith [Int.natCast_nonneg (sbAt q).left.2, Int.natCast_nonneg (sbAt q).mid.1]
        · omega
      have hr2 : (sbAt q).right.2 = 1 := by rw [← hμ1, hl1.2] at hunim; norm_num at hunim; omega
      have hl2 : (sbAt q).left.2 = (sbAt q).mid.2 - 1 := by omega
      obtain ⟨k, hk⟩ : ∃ k, (sbAt q).mid.2 = k + 2 := ⟨(sbAt q).mid.2 - 2, by omega⟩
      rw [← hμ1, hl1.1, hl1.2, hr2, hl2, hk]
      simp only [show k + 2 - 1 = k + 1 by omega, show 1 + (k + 1) = k + 2 by omega,
        show 1 + (k + 2) = (k + 1) + 2 by omega, zero_add,
        show frobeniusBool 1 1 = [] from rfl, List.append_nil, List.nil_append]
      rw [frobeniusBool_succ_base (k + 1), frobeniusBool_succ_base k]
      exact ⟨by simp [List.replicate_succ', List.flatten_append],
        by simp [List.replicate_succ, List.flatten_cons]⟩
    · obtain ⟨ih1, ih2⟩ := ihq hμ_gt hνL
      obtain ⟨hl1_pos, hl2_pos, hr1_pos, hr2_pos⟩ := sbAt_left_right_pos hμ_gt hνL
      rw [frobeniusBool_add_right hm1 (by omega), frobeniusBool_add_right hl1_pos hl2_pos,
        frobeniusBool_add_right hr1_pos hr2_pos]
      exact ⟨by rw [ih1, morphL_concat_tf], by rw [ih2, morphL_concat_ft]⟩
  intro p; induction hlen : p.length generalizing p with
  | zero => obtain rfl := List.eq_nil_of_length_eq_zero hlen; intro h1 _; simp at h1
  | succ n ih =>
    cases p with | nil => simp at hlen | cons d q =>
      have hq_len : q.length = n := by simpa using hlen
      cases d
      · exact hL_case q (ih q hq_len)
      · intro hμR hνR; let q' := q.map TreeDir.flip
        have hflip := sbAt_map_flip (.R :: q); simp only [List.map_cons, TreeDir.flip_R] at hflip
        obtain ⟨c1, c2⟩ := hL_case q' (ih q' (by simp [q', hq_len]))
          (by rw [hflip]; exact hνR) (by rw [hflip]; exact hμR)
        rw [hflip] at c1 c2; dsimp only [Prod.swap] at c1 c2
        have hunim := sbAt_unimodular (.R :: q); have hcop_m := sbAt_mid_coprime (.R :: q)
        have hcop_l : Nat.Coprime (sbAt (.R :: q)).left.1 (sbAt (.R :: q)).left.2 :=
          Nat.isCoprime_iff_coprime.mp ⟨(sbAt (.R :: q)).mid.2, -(sbAt (.R :: q)).mid.1,
            by linear_combination hunim.1⟩
        have hcop_r : Nat.Coprime (sbAt (.R :: q)).right.1 (sbAt (.R :: q)).right.2 :=
          Nat.isCoprime_iff_coprime.mp ⟨-(sbAt (.R :: q)).mid.2, (sbAt (.R :: q)).mid.1,
            by linear_combination hunim.2.1⟩
        obtain ⟨hl1_pos, hl2_pos, hr1_pos, hr2_pos⟩ := sbAt_left_right_pos hμR hνR
        have hnot_m := frobeniusBool_swap (by omega) (by omega) hcop_m.symm
        have hnot_l := frobeniusBool_swap hl2_pos hl1_pos hcop_l.symm
        have hnot_r := frobeniusBool_swap hr2_pos hr1_pos hcop_r.symm
        exact ⟨by rw [hnot_m, c2]; simp [List.map_append, ← hnot_l, ← hnot_r, List.append_assoc],
          by rw [hnot_m, c1]; simp [List.map_append, ← hnot_l, ← hnot_r, List.append_assoc]⟩
/-- Tree-step concatenation identities for `S(μ, ν)` when `1 < μ` and `1 < ν`. -/
theorem frobeniusS_concat (p : TreePath) (hμ : 1 < (sbAt p).mid.1) (hν : 1 < (sbAt p).mid.2) :
    frobeniusS (sbAt p).mid.1 (sbAt p).mid.2 =
      frobeniusS (sbAt p).left.1 (sbAt p).left.2 ++ [2, 2, 1, 1] ++
        frobeniusS (sbAt p).right.1 (sbAt p).right.2 ∧
    frobeniusS (sbAt p).mid.1 (sbAt p).mid.2 =
      frobeniusS (sbAt p).right.1 (sbAt p).right.2 ++ [1, 1, 2, 2] ++
        frobeniusS (sbAt p).left.1 (sbAt p).left.2 := by
  obtain ⟨c1, c2⟩ := frobeniusBool_concat_sbAt p hμ hν; simp only [frobeniusS_eq_expandPairs]
  exact ⟨by rw [c1, expandPairs_append, expandPairs_append]; rfl,
    by rw [c2, expandPairs_append, expandPairs_append]; rfl⟩
private lemma frobeniusBool_snoc_L_prefix (p : TreePath) :
    ∃ rest : List Bool,
      frobeniusBool (sbAt (p ++ [.L])).mid.1 (sbAt (p ++ [.L])).mid.2 =
        frobeniusBool (sbAt p).mid.1 (sbAt p).mid.2 ++ [false] ++ rest := by
  obtain ⟨hm1, hm2⟩ := sbAt_mid_pos p; have hunim := sbAt_unimodular p
  rcases Nat.eq_zero_or_pos (sbAt p).left.2 with h0 | hl2_pos
  · have hprod : ((sbAt p).left.1 : ℤ) * (sbAt p).mid.2 = 1 := by
      have h := hunim.1; simp [h0] at h; linarith
    have hl1_pos : 0 < (sbAt p).left.1 := by
      rcases Nat.eq_zero_or_pos (sbAt p).left.1 with h | h <;> [rw [h] at hprod; exact h]
      norm_num at hprod
    have hl1_ν : (sbAt p).left.1 = 1 ∧ (sbAt p).mid.2 = 1 := ⟨by nlinarith, by nlinarith⟩
    refine ⟨[], ?_⟩; simp only [sbAt_snoc_L, sbLeft_mid, hl1_ν.1, h0, hl1_ν.2, zero_add]
    rw [frobeniusBool, frobeniusBool, ite_eq_left (by decide), ite_eq_left (by decide),
      show 1 + (sbAt p).mid.1 - 1 = ((sbAt p).mid.1 - 1) + 1 by omega, List.replicate_succ']; simp
  · have hl1_pos : 0 < (sbAt p).left.1 := by
      by_contra h; rw [Nat.eq_zero_of_not_pos h] at hunim; norm_num at hunim; nlinarith
    have hμ' : 1 < (sbAt (p ++ [.L])).mid.1 := by simp; omega
    have hν' : 1 < (sbAt (p ++ [.L])).mid.2 := by simp; omega
    obtain ⟨_, c2⟩ := frobeniusBool_concat_sbAt (p ++ [.L]) hμ' hν'
    refine ⟨true :: frobeniusBool (sbAt p).left.1 (sbAt p).left.2, ?_⟩
    rw [c2]; simp [List.append_assoc]
/-- Prefix extension along a left step: `S_{p ++ [.L]} = S_p ++ [1, 1] ++ rest`. -/
theorem frobeniusS_snoc_L_prefix (p : TreePath) :
    ∃ rest : List ℕ,
      frobeniusS (sbAt (p ++ [.L])).mid.1 (sbAt (p ++ [.L])).mid.2 =
        frobeniusS (sbAt p).mid.1 (sbAt p).mid.2 ++ [1, 1] ++ rest := by
  obtain ⟨restB, hB⟩ := frobeniusBool_snoc_L_prefix p
  refine ⟨expandPairs restB, ?_⟩
  simp only [frobeniusS_eq_expandPairs]; rw [hB, expandPairs_append, expandPairs_append]; rfl
/-- Prefix extension along a right step: `S_{p ++ [.R]} = S_p ++ [2, 2] ++ rest`. -/
theorem frobeniusS_snoc_R_prefix (p : TreePath) :
    ∃ rest : List ℕ,
      frobeniusS (sbAt (p ++ [.R])).mid.1 (sbAt (p ++ [.R])).mid.2 =
        frobeniusS (sbAt p).mid.1 (sbAt p).mid.2 ++ [2, 2] ++ rest := by
  let p' := p.map TreeDir.flip; obtain ⟨restB, hB⟩ := frobeniusBool_snoc_L_prefix p'
  have hflip1 := sbAt_map_flip p; have hflip2 := sbAt_map_flip (p ++ [.R])
  simp only [List.map_append, List.map_singleton, TreeDir.flip_R] at hflip2
  obtain ⟨hm1, hm2⟩ := sbAt_mid_pos p; obtain ⟨hm1', hm2'⟩ := sbAt_mid_pos (p ++ [.R])
  have hswap1 := frobeniusBool_swap hm2 hm1 (sbAt_mid_coprime p).symm
  have hswap2 := frobeniusBool_swap hm2' hm1' (sbAt_mid_coprime (p ++ [.R])).symm
  refine ⟨expandPairs (restB.map Bool.not), ?_⟩; simp only [frobeniusS_eq_expandPairs]
  have hB' : frobeniusBool (sbAt (p ++ [.R])).mid.1 (sbAt (p ++ [.R])).mid.2 =
      frobeniusBool (sbAt p).mid.1 (sbAt p).mid.2 ++ [true] ++ restB.map Bool.not := by
    rw [hswap2]
    have hmid2 : (sbAt (p' ++ [.L])).mid =
        ((sbAt (p ++ [.R])).mid.2, (sbAt (p ++ [.R])).mid.1) := by rw [hflip2]; rfl
    have hmid1 : (sbAt p').mid = ((sbAt p).mid.2, (sbAt p).mid.1) := by rw [hflip1]; rfl
    rw [show (sbAt (p ++ [.R])).mid.2 = (sbAt (p' ++ [.L])).mid.1 by rw [hmid2],
        show (sbAt (p ++ [.R])).mid.1 = (sbAt (p' ++ [.L])).mid.2 by rw [hmid2],
        hB, List.map_append, List.map_append,
        show (sbAt p').mid.1 = (sbAt p).mid.2 by rw [hmid1],
        show (sbAt p').mid.2 = (sbAt p).mid.1 by rw [hmid1], ← hswap1]; rfl
  rw [hB', expandPairs_append, expandPairs_append]; rfl

end Papers.arxiv_2210_12982
