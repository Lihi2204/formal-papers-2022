module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rumi Melih Pelen, "Three Weight Ternary
   Linear Codes from Non-Weakly Regular Bent Functions", arXiv:2201.07113 (v1),
   https://arxiv.org/abs/2201.07113. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.PAryGMMF
public import Papers.arxiv_2201_07113.TernaryWeights

/-!
# Fast Ternary KSW Spectral Decoding

This module provides computable ternary Kumar–Scholtz–Welch (KSW) coordinate decoding on the output
of `BooleanFunction.fastPAryWalshTable`, used to verify sporadic bent and non-dual-bent ternary
examples in Section 4 (`\label{SectionConstruction-}`) of Rumi Melih Pelen, *Three Weight Ternary
Linear Codes from Non-Weakly Regular Bent Functions* (`arXiv:2201.07113v1`).

## Main declarations

- `kswCoords3`: integer coordinates $(a, b)$ of $(\pm 1)\,\varepsilon_{3, n}\,3^{n/2}\,\zeta_3^c$
  in the $\{1, \zeta_3\}$ integral basis of $\mathbb{Z}[\zeta_3]$.
- `decodeKSWEntry3`: computable matcher decoding a length-$3$ cyclotomic coefficient list into its
  KSW sign and dual value `(Bool × ZMod 3)`.
- `polyDecode_three_eq_of_decodeKSWEntry3`: soundness of `decodeKSWEntry3`.
- `decodeKSWEntry3_eq_none_not_bent`: completeness of `decodeKSWEntry3` (refuting bentness when
  decoding returns `none`).

## Source correspondence

- Section 4 (`\label{SectionConstruction-}`, `main.tex:1091-1120`): spectral verification engine
  for the sporadic trace examples $g_1 : \mathbb{F}_{3^6} \to \mathbb{F}_3$ and
  $g_2 : \mathbb{F}_{3^4} \to \mathbb{F}_3$.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_07113

open Finset BooleanFunction TauCeti InformationTheory
open scoped BigOperators

section FastTernaryWalshDecoding

private lemma pRootOfUnity_three_sq :
    pRootOfUnity 3 ^ 2 = -1 - pRootOfUnity 3 := by
  have hsum := sum_pRootOfUnityZMod 3 (by decide)
  have h3 : (∑ j : ZMod 3, pRootOfUnityZMod 3 j) =
      pRootOfUnityZMod 3 0 + pRootOfUnityZMod 3 1 + pRootOfUnityZMod 3 2 := by
    exact Fin.sum_univ_three (pRootOfUnityZMod 3)
  rw [h3, pRootOfUnityZMod_zero, pRootOfUnityZMod_def, pRootOfUnityZMod_def] at hsum
  have hv1 : (1 : ZMod 3).val = 1 := rfl
  have hv2 : (2 : ZMod 3).val = 2 := rfl
  rw [hv1, hv2, pow_one] at hsum
  linear_combination hsum


/-- Expected integer coordinates $(a, b)$ of $( \pm 1 ) \cdot \epsilon_{3, n} 3^{n/2} \zeta_3^c$
in the $\{1, \zeta_3\}$ basis of $\mathbb{Z}[\zeta_3]$. -/
def kswCoords3 (n : ℕ) (s : Bool) (c : ZMod 3) : ℤ × ℤ :=
  let sgn : ℤ := if s then 1 else -1
  if n % 2 = 0 then
    let mag : ℤ := (3 ^ (n / 2) : ℕ)
    if c = 0 then (sgn * mag, 0)
    else if c = 1 then (0, sgn * mag)
    else (-sgn * mag, -sgn * mag)
  else
    let mag : ℤ := (3 ^ ((n - 1) / 2) : ℕ)
    if c = 0 then (sgn * mag, sgn * 2 * mag)
    else if c = 1 then (-sgn * 2 * mag, -sgn * mag)
    else (sgn * mag, -sgn * mag)

/-- Computable decoder matching a length-3 cyclotomic coefficient list `[c₀, c₁, c₂]` from
`fastPAryWalshTable 3 n f` against the 6 KSW spectral values for $p = 3$. -/
def decodeKSWEntry3 (n : ℕ) (v : List ℤ) : Option (Bool × ZMod 3) :=
  if v.length = 3 then
    let ab : ℤ × ℤ := (v.getD 0 0 - v.getD 2 0, v.getD 1 0 - v.getD 2 0)
    if ab = kswCoords3 n true 0 then some (true, 0)
    else if ab = kswCoords3 n true 1 then some (true, 1)
    else if ab = kswCoords3 n true 2 then some (true, 2)
    else if ab = kswCoords3 n false 0 then some (false, 0)
    else if ab = kswCoords3 n false 1 then some (false, 1)
    else if ab = kswCoords3 n false 2 then some (false, 2)
    else none
  else none

private lemma pRootOfUnity_three_sub_sq :
    pRootOfUnity 3 - pRootOfUnity 3 ^ 2 = Complex.I * Real.sqrt 3 := by
  have harg : (2 * Real.pi * Complex.I / (3 : ℕ)) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h1 : pRootOfUnity 3 =
      ((Real.cos (2 * Real.pi / 3) : ℝ) : ℂ) +
        ((Real.sin (2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I := by
    rw [pRootOfUnity_def, harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    ring
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [pRootOfUnity_three_sq, h1, hcos, hsin]
  push_cast
  ring

private lemma ite_zmod3 {α : Type*} (a b c : α) :
    (if (0 : ZMod 3) = 0 then a else if (0 : ZMod 3) = 1 then b else c) = a ∧
    (if (1 : ZMod 3) = 0 then a else if (1 : ZMod 3) = 1 then b else c) = b ∧
    (if (2 : ZMod 3) = 0 then a else if (2 : ZMod 3) = 1 then b else c) = c := by
  refine ⟨ite_eq_left rfl, ?_, ?_⟩
  · rw [ite_eq_right (by decide), ite_eq_left rfl]
  · rw [ite_eq_right (by decide), ite_eq_right (by decide)]

private lemma polyDecode_three (v : List ℤ) :
    polyDecode 3 v =
      ((v.getD 0 0 - v.getD 2 0 : ℤ) : ℂ) +
        ((v.getD 1 0 - v.getD 2 0 : ℤ) : ℂ) * pRootOfUnity 3 := by
  have hdef : polyDecode 3 v = ∑ r ∈ Finset.range 3, (v.getD r 0 : ℂ) * pRootOfUnity 3 ^ r := rfl
  rw [hdef, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, mul_one, pow_one, pRootOfUnity_three_sq]
  push_cast
  ring

/-- Soundness of `decodeKSWEntry3`: whenever `decodeKSWEntry3 n v = some (s, c)`, `polyDecode 3 v`
equals the exact KSW spectral value $( \pm 1 ) \epsilon_{3, n} 3^{n/2} \zeta_3^c$. -/
theorem polyDecode_three_eq_of_decodeKSWEntry3 {n : ℕ} {v : List ℤ} {s : Bool} {c : ZMod 3}
    (h : decodeKSWEntry3 n v = some (s, c)) :
    polyDecode 3 v =
      (if s then 1 else -1) * kswBaseFactor 3 n *
        Complex.ofReal ((3 : ℝ) ^ ((n : ℝ) / 2)) *
        pRootOfUnityZMod 3 c := by
  have hlen : v.length = 3 := by
    unfold decodeKSWEntry3 at h
    split_ifs at h with h1
    exact h1
  have hab : (v.getD 0 0 - v.getD 2 0, v.getD 1 0 - v.getD 2 0) = kswCoords3 n s c := by
    unfold decodeKSWEntry3 at h
    simp only [hlen, ↓reduceIte] at h
    split_ifs at h with h1 h2 h3 h4 h5 h6 <;>
      cases h <;> assumption
  have hpoly : polyDecode 3 v =
      ((v.getD 0 0 - v.getD 2 0 : ℤ) : ℂ) +
        ((v.getD 1 0 - v.getD 2 0 : ℤ) : ℂ) * pRootOfUnity 3 :=
    polyDecode_three v
  have ha : (v.getD 0 0 - v.getD 2 0) = (kswCoords3 n s c).1 := congrArg Prod.fst hab
  have hb : (v.getD 1 0 - v.getD 2 0) = (kswCoords3 n s c).2 := congrArg Prod.snd hab
  have hc : c = 0 ∨ c = 1 ∨ c = 2 := by
    have hlt : c.val < 3 := ZMod.val_lt c
    have hval : (c.val : ZMod 3) = c := ZMod.natCast_zmod_val c
    interval_cases h : c.val
    · left; rw [← hval]; norm_num
    · right; left; rw [← hval]; norm_num
    · right; right; rw [← hval]; norm_num
  have hv1 : (1 : ZMod 3).val = 1 := rfl
  have hv2 : (2 : ZMod 3).val = 2 := rfl
  have hs_cases :
      ((if s then (1 : ℤ) else -1) = -1 ∧ (if s then (1 : ℂ) else -1) = -1) ∨
      ((if s then (1 : ℤ) else -1) = 1 ∧ (if s then (1 : ℂ) else -1) = 1) := by
    cases s <;> simp
  rw [hpoly, ha, hb]
  by_cases hn : n % 2 = 0
  · obtain ⟨m, hm⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    have hmod : 3 ^ n % 4 = 1 := by
      rw [hm, pow_mul]; norm_num [Nat.pow_mod]
    have hkb : kswBaseFactor 3 n = 1 := by simp [kswBaseFactor_def, hmod]
    have hrpow : Complex.ofReal ((3 : ℝ) ^ ((n : ℝ) / 2)) = ((3 ^ (n / 2) : ℕ) : ℂ) := by
      have hn_eq : (n : ℝ) / 2 = ((n / 2 : ℕ) : ℝ) := by
        have : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n = 2 * (n / 2))
        linarith
      rw [hn_eq, Real.rpow_natCast]
      norm_cast
    rw [hkb, mul_one, hrpow]
    dsimp [kswCoords3]
    simp only [hn, ↓reduceIte]
    rcases hc with rfl | rfl | rfl <;> rcases hs_cases with ⟨hsZ, hsC⟩ | ⟨hsZ, hsC⟩
    · rw [(ite_zmod3 _ _ _).1, hsZ, hsC, pRootOfUnityZMod_zero]; push_cast; ring
    · rw [(ite_zmod3 _ _ _).1, hsZ, hsC, pRootOfUnityZMod_zero]; push_cast; ring
    · rw [(ite_zmod3 _ _ _).2.1, hsZ, hsC, pRootOfUnityZMod_def, hv1, pow_one]; push_cast; ring
    · rw [(ite_zmod3 _ _ _).2.1, hsZ, hsC, pRootOfUnityZMod_def, hv1, pow_one]; push_cast; ring
    · rw [(ite_zmod3 _ _ _).2.2, hsZ, hsC, pRootOfUnityZMod_def, hv2, pRootOfUnity_three_sq]
      push_cast; ring
    · rw [(ite_zmod3 _ _ _).2.2, hsZ, hsC, pRootOfUnityZMod_def, hv2, pRootOfUnity_three_sq]
      push_cast; ring
  · obtain ⟨m, hm⟩ : ∃ m, n = 2 * m + 1 := ⟨(n - 1) / 2, by omega⟩
    have hmod : ¬ (3 ^ n % 4 = 1) := by
      rw [hm, pow_add, pow_mul, show 3 ^ 2 = 9 from rfl, Nat.mul_mod, Nat.pow_mod]
      norm_num
    have hkb : kswBaseFactor 3 n = Complex.I := by simp [kswBaseFactor_def, hmod]
    have hrpow : Complex.ofReal ((3 : ℝ) ^ ((n : ℝ) / 2)) =
        ((3 ^ ((n - 1) / 2) : ℕ) : ℂ) * Real.sqrt 3 := by
      have hn_eq : (n : ℝ) / 2 = (((n - 1) / 2 : ℕ) : ℝ) + 1 / 2 := by
        have : (n : ℝ) = 2 * (((n - 1) / 2 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (by omega : n = 2 * ((n - 1) / 2) + 1)
        linarith
      rw [hn_eq, Real.rpow_add (by norm_num), Real.rpow_natCast, ← Real.sqrt_eq_rpow,
        Complex.ofReal_mul]
      norm_cast
    have hI_sqrt : Complex.I * Real.sqrt 3 = pRootOfUnity 3 - pRootOfUnity 3 ^ 2 :=
      pRootOfUnity_three_sub_sq.symm
    rw [hkb, hrpow]
    have hrhs :
        (if s then (1 : ℂ) else -1) * Complex.I *
          (((3 ^ ((n - 1) / 2) : ℕ) : ℂ) * Real.sqrt 3) * pRootOfUnityZMod 3 c =
        (if s then 1 else -1) * ((3 ^ ((n - 1) / 2) : ℕ) : ℂ) *
          (Complex.I * Real.sqrt 3) * pRootOfUnityZMod 3 c := by ring
    rw [hrhs, hI_sqrt]
    dsimp [kswCoords3]
    simp only [hn, ↓reduceIte]
    rcases hc with rfl | rfl | rfl <;> rcases hs_cases with ⟨hsZ, hsC⟩ | ⟨hsZ, hsC⟩
    · rw [(ite_zmod3 _ _ _).1, hsZ, hsC, pRootOfUnityZMod_zero, pRootOfUnity_three_sq]
      push_cast; ring
    · rw [(ite_zmod3 _ _ _).1, hsZ, hsC, pRootOfUnityZMod_zero, pRootOfUnity_three_sq]
      push_cast; ring
    · rw [(ite_zmod3 _ _ _).2.1, hsZ, hsC, pRootOfUnityZMod_def, hv1, pow_one,
        pRootOfUnity_three_sq]; push_cast; ring_nf; rw [pRootOfUnity_three_sq]; ring
    · rw [(ite_zmod3 _ _ _).2.1, hsZ, hsC, pRootOfUnityZMod_def, hv1, pow_one,
        pRootOfUnity_three_sq]; push_cast; ring_nf; rw [pRootOfUnity_three_sq]; ring
    · rw [(ite_zmod3 _ _ _).2.2, hsZ, hsC, pRootOfUnityZMod_def, hv2, pRootOfUnity_three_sq]
      push_cast; ring_nf; rw [pRootOfUnity_three_sq]; ring
    · rw [(ite_zmod3 _ _ _).2.2, hsZ, hsC, pRootOfUnityZMod_def, hv2, pRootOfUnity_three_sq]
      push_cast; ring_nf; rw [pRootOfUnity_three_sq]; ring

private lemma normSq_add_mul_pRootOfUnity_three (a b : ℤ) :
    ‖(a : ℂ) + (b : ℂ) * pRootOfUnity 3‖ ^ 2 = ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) := by
  have harg : (2 * Real.pi * Complex.I / (3 : ℕ)) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h1 : pRootOfUnity 3 =
      ((Real.cos (2 * Real.pi / 3) : ℝ) : ℂ) +
        ((Real.sin (2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I := by
    rw [pRootOfUnity_def, harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    ring
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [h1, hcos, hsin]
  have hre : ((a : ℂ) + (b : ℂ) * (((-1 / 2 : ℝ) : ℂ) +
      ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)).re = (a : ℝ) - (b : ℝ) / 2 := by
    simp; ring
  have him : ((a : ℂ) + (b : ℂ) * (((-1 / 2 : ℝ) : ℂ) +
      ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)).im = (b : ℝ) * (Real.sqrt 3 / 2) := by
    simp
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  push_cast
  linear_combination ((b : ℝ) ^ 2 / 4) * hsq3

private lemma exists_kswCoords3_of_normSq_eq_three_pow :
    ∀ (n : ℕ) (a b : ℤ), a ^ 2 - a * b + b ^ 2 = (3 ^ n : ℕ) →
      ∃ (s : Bool) (c : ZMod 3), (a, b) = kswCoords3 n s c
  | 0, a, b, h => by
    have h4 : (2 * a - b) ^ 2 + 3 * b ^ 2 = 4 := by
      have : (a ^ 2 - a * b + b ^ 2 : ℤ) = 1 := by simpa using h
      linarith
    have hb_bounds : -1 ≤ b ∧ b ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg (2 * a - b), sq_nonneg (b + 1), sq_nonneg (b - 1)]
    have ha_bounds : -2 ≤ a ∧ a ≤ 2 := by
      constructor <;> nlinarith [sq_nonneg (2 * a - b), sq_nonneg b, sq_nonneg (a + 2),
        sq_nonneg (a - 2)]
    have hb_cases : b = -1 ∨ b = 0 ∨ b = 1 := by omega
    rcases hb_cases with rfl | rfl | rfl
    · have ha_cases : a = -1 ∨ a = 0 := by
        have : -1 ≤ a ∧ a ≤ 0 := by
          constructor <;> nlinarith [sq_nonneg (a + 1), sq_nonneg a]
        omega
      rcases ha_cases with rfl | rfl
      · exact ⟨true, 2, by decide⟩
      · exact ⟨false, 1, by decide⟩
    · have ha_cases : a = -1 ∨ a = 1 := by
        have : a ^ 2 = 1 := by linarith
        have : (a - 1) * (a + 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h1 | h1 <;> [right; left] <;> omega
      rcases ha_cases with rfl | rfl
      · exact ⟨false, 0, by decide⟩
      · exact ⟨true, 0, by decide⟩
    · have ha_cases : a = 0 ∨ a = 1 := by
        have : 0 ≤ a ∧ a ≤ 1 := by
          constructor <;> nlinarith [sq_nonneg a, sq_nonneg (a - 1)]
        omega
      rcases ha_cases with rfl | rfl
      · exact ⟨true, 1, by decide⟩
      · exact ⟨false, 2, by decide⟩
  | n + 1, a, b, h => by
    have hpow : ((3 ^ (n + 1) : ℕ) : ℤ) = 3 * ((3 ^ n : ℕ) : ℤ) := by
      rw [pow_succ']; push_cast; ring
    have h3 : (2 * a - b) ^ 2 + 3 * b ^ 2 = 4 * ((3 ^ (n + 1) : ℕ) : ℤ) := by linarith
    have hdvd_sq : (3 : ℤ) ∣ (2 * a - b) ^ 2 := by
      refine ⟨4 * ((3 ^ n : ℕ) : ℤ) - b ^ 2, ?_⟩
      rw [hpow] at h3
      linarith
    have hdvd1 : (3 : ℤ) ∣ 2 * a - b :=
      Prime.dvd_of_dvd_pow Int.prime_three hdvd_sq
    obtain ⟨a', ha'⟩ := hdvd1
    have hdvd2 : (3 : ℤ) ∣ a + b := by
      refine ⟨a - a', ?_⟩
      omega
    obtain ⟨b', hb'⟩ := hdvd2
    have hsub : (a') ^ 2 - a' * b' + (b') ^ 2 = (3 ^ n : ℕ) := by
      have h9 : 9 * ((a') ^ 2 - a' * b' + (b') ^ 2) = 9 * ((3 ^ n : ℕ) : ℤ) := by
        calc 9 * ((a') ^ 2 - a' * b' + (b') ^ 2)
          _ = (3 * a') ^ 2 - (3 * a') * (3 * b') + (3 * b') ^ 2 := by ring
          _ = (2 * a - b) ^ 2 - (2 * a - b) * (a + b) + (a + b) ^ 2 := by rw [← ha', ← hb']
          _ = 3 * (a ^ 2 - a * b + b ^ 2) := by ring
          _ = 3 * ((3 ^ (n + 1) : ℕ) : ℤ) := by rw [h]
          _ = 9 * ((3 ^ n : ℕ) : ℤ) := by rw [hpow]; ring
      omega
    obtain ⟨s', c', hrec⟩ := exists_kswCoords3_of_normSq_eq_three_pow n a' b' hsub
    have ha_eq : a = a' + b' := by omega
    have hb_eq : b = 2 * b' - a' := by omega
    have hstep (s₀ : Bool) (c₀ : ZMod 3) :
        let p₀ := kswCoords3 n s₀ c₀
        ∃ (s : Bool) (c : ZMod 3), (p₀.1 + p₀.2, 2 * p₀.2 - p₀.1) = kswCoords3 (n + 1) s c := by
      dsimp only [kswCoords3]
      have hc₀ : c₀ = 0 ∨ c₀ = 1 ∨ c₀ = 2 := by
        have hlt : c₀.val < 3 := ZMod.val_lt c₀
        have hval : (c₀.val : ZMod 3) = c₀ := ZMod.natCast_zmod_val c₀
        interval_cases h : c₀.val
        · left; rw [← hval]; norm_num
        · right; left; rw [← hval]; norm_num
        · right; right; rw [← hval]; norm_num
      by_cases hn : n % 2 = 0
      · have hn1 : ¬ ((n + 1) % 2 = 0) := by omega
        have hdiv : (n + 1 - 1) / 2 = n / 2 := by omega
        simp only [hn, hn1, ↓reduceIte, hdiv]
        rcases hc₀ with rfl | rfl | rfl <;> cases s₀
        · refine ⟨false, 2, ?_⟩
          rw [(ite_zmod3 _ _ _).1, (ite_zmod3 _ _ _).2.2]; ext <;> dsimp <;> ring
        · refine ⟨true, 2, ?_⟩
          rw [(ite_zmod3 _ _ _).1, (ite_zmod3 _ _ _).2.2]; ext <;> dsimp <;> ring
        · refine ⟨false, 0, ?_⟩
          rw [(ite_zmod3 _ _ _).2.1, (ite_zmod3 _ _ _).1]; ext <;> dsimp <;> ring
        · refine ⟨true, 0, ?_⟩
          rw [(ite_zmod3 _ _ _).2.1, (ite_zmod3 _ _ _).1]; ext <;> dsimp <;> ring
        · refine ⟨false, 1, ?_⟩
          rw [(ite_zmod3 _ _ _).2.2, (ite_zmod3 _ _ _).2.1]; ext <;> dsimp <;> ring
        · refine ⟨true, 1, ?_⟩
          rw [(ite_zmod3 _ _ _).2.2, (ite_zmod3 _ _ _).2.1]; ext <;> dsimp <;> ring
      · have hn1 : (n + 1) % 2 = 0 := by omega
        have hdiv : (n + 1) / 2 = (n - 1) / 2 + 1 := by omega
        have hpow_step : ((3 ^ ((n - 1) / 2 + 1) : ℕ) : ℤ) =
            3 * ((3 ^ ((n - 1) / 2) : ℕ) : ℤ) := by
          rw [pow_succ']; push_cast; ring
        simp only [hn, hn1, ↓reduceIte, hdiv]
        rw [hpow_step]
        rcases hc₀ with rfl | rfl | rfl <;> cases s₀
        · refine ⟨true, 2, ?_⟩
          rw [(ite_zmod3 _ _ _).1, (ite_zmod3 _ _ _).2.2]; ext <;> dsimp <;> ring
        · refine ⟨false, 2, ?_⟩
          rw [(ite_zmod3 _ _ _).1, (ite_zmod3 _ _ _).2.2]; ext <;> dsimp <;> ring
        · refine ⟨true, 0, ?_⟩
          rw [(ite_zmod3 _ _ _).2.1, (ite_zmod3 _ _ _).1]; ext <;> dsimp <;> ring
        · refine ⟨false, 0, ?_⟩
          rw [(ite_zmod3 _ _ _).2.1, (ite_zmod3 _ _ _).1]; ext <;> dsimp <;> ring
        · refine ⟨true, 1, ?_⟩
          rw [(ite_zmod3 _ _ _).2.2, (ite_zmod3 _ _ _).2.1]; ext <;> dsimp <;> ring
        · refine ⟨false, 1, ?_⟩
          rw [(ite_zmod3 _ _ _).2.2, (ite_zmod3 _ _ _).2.1]; ext <;> dsimp <;> ring
    obtain ⟨s, c, hsc⟩ := hstep s' c'
    have ha'eq : a' = (kswCoords3 n s' c').1 := congrArg Prod.fst hrec
    have hb'eq : b' = (kswCoords3 n s' c').2 := congrArg Prod.snd hrec
    refine ⟨s, c, ?_⟩
    rw [ha_eq, hb_eq, ha'eq, hb'eq]
    exact hsc

/-- Completeness of `decodeKSWEntry3`: if `v.length = 3` and `decodeKSWEntry3 n v = none`, then
`‖polyDecode 3 v‖ ≠ 3 ^ (n / 2)`. -/
theorem decodeKSWEntry3_eq_none_not_bent {n : ℕ} {v : List ℤ} (hlen : v.length = 3)
    (hnone : decodeKSWEntry3 n v = none) :
    ‖polyDecode 3 v‖ ≠ (3 : ℝ) ^ ((n : ℝ) / 2) := by
  intro hnorm
  have hpoly : polyDecode 3 v =
      ((v.getD 0 0 - v.getD 2 0 : ℤ) : ℂ) +
        ((v.getD 1 0 - v.getD 2 0 : ℤ) : ℂ) * pRootOfUnity 3 :=
    polyDecode_three v
  have hsq : ‖polyDecode 3 v‖ ^ 2 = ((3 ^ n : ℕ) : ℝ) := by
    rw [hnorm, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      Nat.cast_two, div_mul_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), Real.rpow_natCast]
    norm_cast
  rw [hpoly, normSq_add_mul_pRootOfUnity_three] at hsq
  have hZ : (v.getD 0 0 - v.getD 2 0) ^ 2 -
      (v.getD 0 0 - v.getD 2 0) * (v.getD 1 0 - v.getD 2 0) +
      (v.getD 1 0 - v.getD 2 0) ^ 2 = (3 ^ n : ℕ) :=
    Int.cast_injective hsq
  obtain ⟨s, c, hsc⟩ := exists_kswCoords3_of_normSq_eq_three_pow n _ _ hZ
  unfold decodeKSWEntry3 at hnone
  simp only [hlen, ↓reduceIte, hsc] at hnone
  split_ifs at hnone with h1 h2 h3 h4 h5 h6
  · fin_cases c <;> cases s <;>
      first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3
            | exact absurd rfl h4 | exact absurd rfl h5 | exact absurd rfl h6


end FastTernaryWalshDecoding

end Papers.arxiv_2201_07113
