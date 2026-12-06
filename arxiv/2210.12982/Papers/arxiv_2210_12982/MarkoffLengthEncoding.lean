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

public import Papers.arxiv_2210_12982.TSingularities
public import Papers.arxiv_2210_12982.TSingularityBranches

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Length Encodings of Markoff T-Singularities

Formalization of Section 7, Part II (lines 2036–2138) of Markus Perling, *Unfocused notes on the
Markoff equation and T-Singularities* (`arXiv:2210.12982v1`), under standard Lean axioms.

## Main declarations & source correspondence
- Canonical length encoding & minimal-resolution plumbing: `tSingLE`, `tSingLE_def`,
  `tSingLE_ne_nil`, `pos_of_mem_tSingLE`, `leToCF_tSingLE`, `div_eq_continuant_leToCF_tSingLE`,
  `length_tSingCF_eq_two_mul_length_tSingLE`, `one_le_length_tSingLE`, `isLengthEncoding_tSingLE`,
  `eq_tSingLE_iff`, `leToHJ_tSingLE_eq_hjExpand`,
  `isNegativeDefinite_tSingResolutionPlumbing_tSingLE`, `tSingLE_rootTriple`.
- Recovery from continued fractions (Theorem 7.8):
  `tSingLE_of_tSingCF_even`, `tSingLE_of_tSingCF_odd`, `tSingLE_of_tSingCF_odd_three_le`,
  `tSingLE_of_tSingCF_odd_one`, `tSingCF_eq_pali_tSingLE`,
  `leProposition_even_paper_counterexample`.
- Explicit Fibonacci/Pell branch length encodings (Lemma 7.9): `tSingLE_fibonacci_branch`,
  `tSingLE_pell_branch`, `pell_le_q_paper_counterexample`.
- Opposite-position length-encoding sum (Corollary 7.10): `two_le_length_tSingLE_of_ne_nil`,
  `tSingLE_zipWith_add_flip`.

## Formalization Notes
- Theorem 7.8 (`arXiv:2210.12982v1`, lines 2096–2099):
  - When `s` is even (`a = [a_1, ..., a_{2s}]`), the printed entry `a_{s+1} + 2` has the wrong
    sign and should be `a_{s+1} - 2` (`leProposition_even_paper_counterexample` at `(1, 13, 5)`
    with `a = [6, 1, 3, 6]`, `s = 2`: `a_3 + 2 = 5` gives `[5, 5] ≠ [1, 5]`).
  - When `s = 1` (at `(1, 5, 2)` with `a = [6, 4]`), the `s ≥ 3` left formula collapses to
    `[a_1 - 3] = [3]`, whereas `[a_{s+1}, ..., a_{2s-1}, a_{2s} - 1]` gives `[a_2 - 1] = [3]`
    uniformly for all odd `s ≥ 1`.
- Lemma 7.9(ii) (`arXiv:2210.12982v1`, lines 2117–2122): the printed statement cites T-weights
  `(Q_{2n-3}, Q_{2n-1}, 1)` instead of `(S_{2n-3}, S_{2n-1}, 1)` (`Q_k = P_{k+2} - S_k` from
  Lemma 5.6; `pell_le_q_paper_counterexample` at `n = 2`, `(5, 29, 2)`, where `(w_e, w_g) =
  (1, 7) ≠ (4, 22) = (Q_1, Q_3)` and `cfNat (leToCF [6, 3]) = 29 / 7 ≠ 29 / 22`). Because
  `IsLengthEncoding` is invariant under `k ↔ n - k`, `[6, (4, 8)_{n-2}, 3]` / `[(4, 8)_{n-1}, 3]`
  encodes both `(P_{2n+1}, S_{2n-1})` and `(P_{2n+1}, Q_{2n-1})`.
-/

public section

namespace Papers.arxiv_2210_12982

open GenContFract List RegularMarkoffTriple

/-! ### 1. Canonical Length Encoding `tSingLE` and Minimal-Resolution Plumbing -/

private lemma last_eq' {α : Type*} [Inhabited α] {l : List α} (hl : l ≠ []) :
    l.getLast hl = l.getLast! := by
  induction l with | nil => exact absurd rfl hl | cons _ xs ih =>
    cases xs <;> [rfl; exact ih (by simp)]

private lemma last!_snoc' {α : Type*} [Inhabited α] (l : List α) (a : α) :
    (l ++ [a]).getLast! = a := by
  induction l with | nil => rfl | cons _ xs _ => cases xs <;> simp [getLast!]

private lemma getLast!_append_right' {α : Type*} [Inhabited α] (l₁ : List α) {l₂ : List α}
    (hl₂ : l₂ ≠ []) : (l₁ ++ l₂).getLast! = l₂.getLast! := by
  rw [← last_eq' (append_ne_nil_of_right_ne_nil l₁ hl₂),
    getLast_append_of_ne_nil _ hl₂, last_eq' hl₂]

private lemma getElem!_eq_of_lt' {α : Type*} [Inhabited α] {l : List α} {i : ℕ}
    (hi : i < l.length) : l[i]! = l[i] := by
  rw [getElem!_eq_getElem?_getD, getElem?_eq_getElem hi]; rfl

private lemma continuant_coe_rat' (l : List ℕ) :
    (continuant l : ℚ) = ((continuant l : ℕ) : ℚ) := by
  have hm : (do let a ← l; pure (a : ℚ)) = l.map (Nat.cast : ℕ → ℚ) := by
    induction l with
    | nil => rfl
    | cons a r ih => change (a : ℚ) :: (do let x ← r; pure (x : ℚ)) = _; rw [ih]; rfl
  change continuant (do let a ← l; pure (a : ℚ)) = _; rw [hm, continuant_map_natCast]

private lemma can_of_last' {l : List ℕ} (hne : l ≠ []) (hpos : ∀ x ∈ l, 0 < x)
    (hlast : 2 ≤ l.getLast!) : IsCanonicalCF l := ⟨hne, hpos, Or.inr fun h ↦ last_eq' h ▸ hlast⟩

private lemma coprime_nat_g_wG (T : RegularMarkoffTriple) :
    Nat.Coprime T.g.natAbs T.wG.natAbs := by
  refine Nat.coprime_iff_gcd_eq_one.mpr ?_
  set d := Nat.gcd T.g.natAbs T.wG.natAbs
  have hd_g : (d : ℤ) ∣ T.g := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hd_w : (d : ℤ) ∣ T.wG := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hd9 : d ∣ 9 := Int.natCast_dvd.mp <|
    (dvd_add_right (dvd_pow hd_w (by decide : 2 ≠ 0))).mp (hd_g.trans T.wG_sq_add_nine_dvd)
  have hle : d ≤ 9 := Nat.le_of_dvd (by decide) hd9
  interval_cases d <;> first | rfl | exact absurd hd_g T.not_three_dvd_g |
    exact absurd (dvd_trans (by decide : (3 : ℤ) ∣ 9) hd_g) T.not_three_dvd_g |
    (exfalso; norm_num at hd9)

private def invLeToCF : List ℕ → List ℕ
  | [] => []
  | [b₀] => [b₀ - 2]
  | b₀ :: b₁ :: r => ((b₁ :: r).getLast! - 1) :: (b₁ :: r).dropLast.reverse ++ [b₀ - 1]

private lemma invLeToCF_length (b : List ℕ) : (invLeToCF b).length = b.length := by
  rcases b with _ | ⟨b₀, _ | ⟨b₁, r⟩⟩ <;> simp [invLeToCF]

private lemma invLeToCF_pos {b : List ℕ} (hpos : ∀ x ∈ b, 0 < x) (hhead : 2 ≤ b.head!)
    (hlast : 2 ≤ b.getLast!) (hone : b.length = 1 → 3 ≤ b.head!) :
    ∀ x ∈ invLeToCF b, 0 < x := by
  rcases b with _ | ⟨b₀, _ | ⟨b₁, r⟩⟩
  · simp [invLeToCF]
  · simp only [invLeToCF, mem_singleton]
    rintro x rfl; have := hone rfl; simp only [head!_cons] at this; omega
  · intro x hx
    have hlt : 2 ≤ (b₁ :: r).getLast! := by simpa [getLast!] using hlast
    have hhd : 2 ≤ b₀ := by simpa using hhead
    simp only [invLeToCF, cons_append, mem_cons, mem_append, mem_reverse, not_mem_nil,
      or_false] at hx
    rcases hx with rfl | hx | rfl
    · omega
    · exact hpos x (mem_cons_of_mem b₀ (dropLast_subset _ hx))
    · omega

private lemma leToCF_invLeToCF {b : List ℕ} (hb : b ≠ []) (hhead : 2 ≤ b.head!)
    (hlast : 2 ≤ b.getLast!) : leToCF (invLeToCF b) = b := by
  rcases b with _ | ⟨b₀, _ | ⟨b₁, r⟩⟩
  · exact absurd rfl hb
  · simp only [head!_cons] at hhead; simp [invLeToCF, leToCF_singleton]; omega
  · set t := (b₁ :: r).dropLast.reverse ++ [b₀ - 1]
    have ht : t ≠ [] := by simp [t]
    change leToCF (((b₁ :: r).getLast! - 1) :: t) = b₀ :: b₁ :: r
    rw [leToCF_cons_ne_nil _ ht]
    have htl : t.getLast! = b₀ - 1 := last!_snoc' _ _
    have htd : t.dropLast.reverse = (b₁ :: r).dropLast := by simp [t]
    have hhd : 2 ≤ b₀ := by simpa using hhead
    have hlt : 2 ≤ (b₁ :: r).getLast! := by simpa [getLast!] using hlast
    rw [htl, htd, show b₀ - 1 + 1 = b₀ by omega, show (b₁ :: r).getLast! - 1 + 1 =
      (b₁ :: r).getLast! by omega]
    exact congrArg (b₀ :: ·) (by
      rw [← last_eq' (cons_ne_nil b₁ r)]
      simpa using dropLast_append_getLast (cons_ne_nil b₁ r))

private lemma invLeToCF_leToCF {c : List ℕ} (hc : c ≠ []) : invLeToCF (leToCF c) = c := by
  rcases c with _ | ⟨c₁, _ | ⟨d, ds⟩⟩
  · exact absurd rfl hc
  · simp [leToCF_singleton, invLeToCF]
  · set t := (d :: ds).dropLast.reverse ++ [c₁ + 1]
    have ht : t ≠ [] := by simp [t]
    obtain ⟨b₁, bs, hbs⟩ := exists_cons_of_ne_nil ht
    rw [leToCF_cons_ne_nil c₁ (cons_ne_nil d ds), cons_append]
    change invLeToCF (((d :: ds).getLast! + 1) :: t) = c₁ :: d :: ds
    rw [hbs, invLeToCF, ← hbs, last!_snoc', show c₁ + 1 - 1 = c₁ by omega, show t.dropLast.reverse =
      (d :: ds).dropLast by simp [t], show (d :: ds).getLast! + 1 - 1 = (d :: ds).getLast! by
      omega]
    exact congrArg (c₁ :: ·) (by
      rw [← last_eq' (cons_ne_nil d ds)]
      simpa using dropLast_append_getLast (cons_ne_nil d ds))

private lemma can_leToCF {c : List ℕ} (hc : c ≠ []) (hpos : ∀ x ∈ c, 0 < x) :
    IsCanonicalCF (leToCF c) := by
  rcases exists_cons_of_ne_nil hc with ⟨c₁, r, rfl⟩
  have h1 : 0 < c₁ := hpos c₁ mem_cons_self
  cases r with
  | nil => simp [leToCF_singleton, h1]
  | cons b bs =>
    have hr_pos : ∀ x ∈ b :: bs, 0 < x := fun x hx ↦ hpos x (mem_cons_of_mem c₁ hx)
    rw [leToCF_cons_ne_nil c₁ (cons_ne_nil b bs)]
    refine can_of_last' (by simp) (fun x hx ↦ ?_) (by rw [last!_snoc']; omega)
    simp only [mem_cons, mem_append, mem_reverse, not_mem_nil, or_false] at hx
    rcases hx with (rfl | hx) | rfl
    · have : 0 < (b :: bs).getLast! := by
        rw [← last_eq' (cons_ne_nil b bs)]; exact hr_pos _ (getLast_mem _)
      omega
    · exact hr_pos x (dropLast_subset _ hx)
    · omega

/-- Canonical length encoding of the minimal resolution of `1 / g² (1, g w_g - 1)`, extracted from
`tSingCF T`. -/
def tSingLE (T : RegularMarkoffTriple) : List ℕ :=
  let a := tSingCF T
  let s := a.length / 2
  if s % 2 = 0 then (a.take s).reverse.dropLast ++ [a.head! - 1]
  else (a.drop s).dropLast ++ [a.getLast! - 1]

/-- Defining equation for `tSingLE`. -/
theorem tSingLE_def (T : RegularMarkoffTriple) :
    tSingLE T = let a := tSingCF T; let s := a.length / 2
      if s % 2 = 0 then (a.take s).reverse.dropLast ++ [a.head! - 1]
      else (a.drop s).dropLast ++ [a.getLast! - 1] := by rfl

private lemma tSingCF_pali_and_invLeToCF (T : RegularMarkoffTriple) :
    let n := T.g.natAbs; let k := T.wG.natAbs; let b := canonicalCFNat ((n : ℚ) / k)
    IsCanonicalCF b ∧ cfNat b = (n : ℚ) / k ∧ b ≠ [] ∧ (∀ x ∈ b, 0 < x) ∧
      2 ≤ b.head! ∧ 2 ≤ b.getLast! ∧ (b.length = 1 → 3 ≤ b.head!) ∧
      tSingCF T = (if Even b.length then paliEven b else paliOdd b) ∧
      tSingLE T = invLeToCF b ∧
      (Even b.length → 3 ≤ (tSingCF T)[b.length]!) ∧
      (Odd b.length → 3 ≤ b.length → 3 ≤ (tSingCF T)[b.length - 1]!) := by
  set n := T.g.natAbs; set k := T.wG.natAbs
  have hn_eq : (n : ℤ) = T.g := Int.natAbs_of_nonneg T.g_pos.le
  have hk_eq : (k : ℤ) = T.wG := Int.natAbs_of_nonneg T.wG_bounds.1.le
  have hkn : k < n - k := by have := (tcofactor_lemma T).2.2.2.2.1; omega
  have hk0 : 0 < k := by have := T.wG_bounds.1; omega
  have h2lt : (2 : ℚ) < (n : ℚ) / k := by
    rw [lt_div_iff₀ (Nat.cast_pos.mpr hk0)]; exact_mod_cast (by omega : 2 * k < n)
  set b := canonicalCFNat ((n : ℚ) / k)
  have hcan : IsCanonicalCF b := isCanonicalCF_canonicalCFNat (by linarith)
  have hcf : cfNat b = (n : ℚ) / k := cfNat_canonicalCFNat (by linarith)
  have ⟨hb_ne, hb_pos, hb_can_last⟩ := hcan
  have hhead : 2 ≤ b.head! := by
    rcases exists_cons_of_ne_nil hb_ne with ⟨x, r, hxr⟩
    rw [hxr, head!_cons]
    cases r with
    | nil =>
      rw [hxr, cfNat_singleton] at hcf
      have hx2 : (2 : ℚ) < x := hcf ▸ h2lt
      exact_mod_cast hx2.le
    | cons y ys =>
      have hy := hb_pos y (by rw [hxr]; simp)
      have h1 : 1 < cfNat (y :: ys) := by
        cases ys with
        | nil =>
          rcases hb_can_last with hlen | hlt
          · simp [hxr] at hlen
          · simpa using (by exact_mod_cast (by simpa [hxr] using hlt hb_ne : 2 ≤ y) : (1 : ℚ) < y)
        | cons _ _ =>
          exact one_lt_cfNat_of_two_le_length (by simp)
            fun z hz ↦ hb_pos z (by rw [hxr]; simp [hz])
      have hcf_eq : cfNat (x :: y :: ys) = (x : ℚ) + (cfNat (y :: ys))⁻¹ :=
        cfNat_cons_cons_of_pos x hy fun z hz ↦ hb_pos z (by rw [hxr]; simp [hz])
      have hlt1 : (cfNat (y :: ys))⁻¹ < 1 := (inv_lt_one₀ (zero_lt_one.trans h1)).mpr h1
      rw [hxr, hcf_eq] at hcf
      have hx2 : (2 : ℚ) < x + 1 := by linarith
      have hx_nat : 2 < x + 1 := by exact_mod_cast hx2
      omega
  have hlast : 2 ≤ b.getLast! := by
    rcases hb_can_last with hlen | hlt
    · rcases exists_cons_of_ne_nil hb_ne with ⟨x, r, hxr⟩
      cases r with
      | nil => simpa [hxr] using hhead
      | cons _ _ => simp [hxr] at hlen
    · rw [← last_eq' hb_ne]; exact hlt hb_ne
  have hone : b.length = 1 → 3 ≤ b.head! := fun hlen ↦ by
    rcases b with _ | ⟨x, _ | ⟨_, _⟩⟩
    · simp at hlen
    · rw [cfNat_singleton] at hcf; have : (2 : ℚ) < x := hcf ▸ h2lt
      have : 2 < x := by exact_mod_cast this
      simp only [head!_cons]; omega
    · simp at hlen
  have hdiv : (n : ℚ) / k = (continuant b : ℚ) / (continuant b.tail : ℚ) := by
    rw [← hcf, cfNat_def, continuant_coe_rat', continuant_coe_rat']
  have hps := palisplit hk0 (coprime_nat_g_wG T) hb_ne hb_pos hlast hdiv
  have hts_cf : cfNat (tSingCF T) = (n : ℚ) ^ 2 / (n * k - 1) := by
    rw [cfNat_tSingCF, ← Int.cast_natCast n, ← Int.cast_natCast k, hn_eq, hk_eq]
  have hp_can : (Even b.length → IsCanonicalCF (paliEven b)) ∧
      (Odd b.length → IsCanonicalCF (paliOdd b)) := by
    have hdrop : ∀ x ∈ b.dropLast, 0 < x := fun x hx ↦ hb_pos x (dropLast_subset _ hx)
    have hblast_hd : 2 ≤ b.length → (b.dropLast.reverse).getLast! = b.head! := fun h2 ↦ by
      rcases b with _ | ⟨x, _ | ⟨y, r⟩⟩ <;> try (simp at h2; done)
      simp [dropLast_cons_of_ne_nil (cons_ne_nil y r), reverse_cons]
    refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
    · have h2 : 2 ≤ b.length := by
        obtain ⟨m, hm⟩ := hev; have := length_pos_of_ne_nil hb_ne; omega
      have hdrop_ne : b.dropLast.reverse ≠ [] := ne_nil_of_length_pos (by simp; omega)
      refine can_of_last' (by simp [paliEven_def]) (fun x hx ↦ ?_) (by
        simp only [paliEven_def]
        rw [getLast!_append_right' _ hdrop_ne]
        exact (hblast_hd h2).symm ▸ hhead)
      simp only [paliEven_def, mem_append, mem_cons, mem_reverse] at hx
      rcases hx with ((hx | (rfl | rfl | _)) | hx) <;> first | exact hdrop x hx | omega | simp at *
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt (length_pos_of_ne_nil hb_ne)) with h1 | h1
      · rcases b with _ | ⟨x, _ | ⟨_, _⟩⟩
        · simp at h1
        · have hx3 : 3 ≤ x := by simpa using hone h1.symm
          have hp_eq : paliOdd [x] = [x + 1, x - 1] := by rw [paliOdd_def]; rfl
          rw [hp_eq]
          refine can_of_last' (by simp) (fun z hz ↦ ?_)
            (by rw [show ([x + 1, x - 1] : List ℕ).getLast! = x - 1 from rfl]; omega)
          simp only [mem_cons, not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl <;> omega
        · simp at h1
      · have hdrop_ne : b.dropLast.reverse ≠ [] := ne_nil_of_length_pos (by simp; omega)
        refine can_of_last' (by simp [paliOdd_def]) (fun x hx ↦ ?_) (by
          simp only [paliOdd_def]
          rw [getLast!_append_right' _ hdrop_ne]
          exact (hblast_hd h1).symm ▸ hhead)
        simp only [paliOdd_def, mem_append, mem_cons, mem_reverse] at hx
        rcases hx with ((hx | (rfl | rfl | _)) | hx) <;>
          first | exact hdrop x hx | omega | simp at *
  have hts_eq : tSingCF T = if Even b.length then paliEven b else paliOdd b := by
    rcases Nat.even_or_odd b.length with hev | hodd
    · rw [ite_eq_left hev]
      refine cfNat_inj_of_isCanonicalCF (isCanonicalCF_tSingCF T) (hp_can.1 hev) ?_
      rw [hts_cf, cfNat_def, ← continuant_coe_rat', ← continuant_coe_rat']; exact hps.1 hev
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd)]
      refine cfNat_inj_of_isCanonicalCF (isCanonicalCF_tSingCF T) (hp_can.2 hodd) ?_
      rw [hts_cf, cfNat_def, ← continuant_coe_rat', ← continuant_coe_rat']; exact hps.2 hodd
  have hlen_p : (if Even b.length then paliEven b else paliOdd b).length = 2 * b.length := by
    have hd : b.dropLast.length = b.length - 1 := by simp
    have h1 := length_pos_of_ne_nil hb_ne
    split_ifs <;> simp [paliEven_def, paliOdd_def, hd] <;> omega
  have hlen_ts : (tSingCF T).length / 2 = b.length := by rw [hts_eq, hlen_p]; omega
  have hle_eq : tSingLE T = invLeToCF b := by
    rw [tSingLE_def]; dsimp only; rw [hlen_ts]
    rcases Nat.even_or_odd b.length with hev | hodd
    · have h2 : 2 ≤ b.length := by
        obtain ⟨m, hm⟩ := hev; have := length_pos_of_ne_nil hb_ne; omega
      rcases b with _ | ⟨b₀, _ | ⟨b₁, r⟩⟩ <;> try (simp at h2; done)
      set m := (b₁ :: r).dropLast; set z := (b₁ :: r).getLast!
      have hb_d : (b₀ :: b₁ :: r).dropLast = b₀ :: m := by simp [m]
      have hb_l : (b₀ :: b₁ :: r).getLast! = z := rfl
      have hm_len : m.length + 2 = (b₀ :: b₁ :: r).length := by simp [m]
      rw [ite_eq_left (Nat.even_iff.mp hev), hts_eq, ite_eq_left hev]
      simp only [paliEven_def, hb_d, hb_l]
      have htk : ((b₀ :: m) ++ [z - 1, z + 1] ++ (b₀ :: m).reverse).take (b₀ :: b₁ :: r).length =
          b₀ :: m ++ [z - 1] := by
        rw [append_assoc, show [z - 1, z + 1] ++ (b₀ :: m).reverse =
          [z - 1] ++ ([z + 1] ++ (b₀ :: m).reverse) by simp, ← append_assoc,
          take_left' (by simp [hm_len])]
      rw [htk, show ((b₀ :: m) ++ [z - 1, z + 1] ++ (b₀ :: m).reverse).head! = b₀ by simp,
        show (b₀ :: m ++ [z - 1]).reverse = (z - 1) :: m.reverse ++ [b₀] by simp [reverse_append],
        dropLast_append_of_ne_nil (cons_ne_nil b₀ []), dropLast_singleton, append_nil]
      rfl
    · rw [ite_eq_right (by rw [Nat.odd_iff.mp hodd]; decide), hts_eq,
        ite_eq_right (Nat.not_even_iff_odd.mpr hodd)]
      rcases b with _ | ⟨b₀, _ | ⟨b₁, r⟩⟩
      · exact absurd rfl hb_ne
      · simp [paliOdd_def, invLeToCF]; omega
      · set m := (b₁ :: r).dropLast; set z := (b₁ :: r).getLast!
        have hb_d : (b₀ :: b₁ :: r).dropLast = b₀ :: m := by simp [m]
        have hb_l : (b₀ :: b₁ :: r).getLast! = z := rfl
        have hm_len : m.length + 2 = (b₀ :: b₁ :: r).length := by simp [m]
        simp only [paliOdd_def, hb_d, hb_l]
        have hdr : ((b₀ :: m) ++ [z + 1, z - 1] ++ (b₀ :: m).reverse).drop
            (b₀ :: b₁ :: r).length = ([z - 1] ++ m.reverse) ++ [b₀] := by
          rw [append_assoc, show [z + 1, z - 1] ++ (b₀ :: m).reverse =
            [z + 1] ++ ([z - 1] ++ (b₀ :: m).reverse) by simp, ← append_assoc,
            drop_left' (by simp [hm_len])]
          simp [reverse_cons]
        rw [hdr, dropLast_concat,
          show ((b₀ :: m) ++ [z + 1, z - 1] ++ (b₀ :: m).reverse).getLast! = b₀ by
            rw [reverse_cons, ← append_assoc]; exact last!_snoc' _ b₀]
        rfl
  have hmid_e : Even b.length → 3 ≤ (tSingCF T)[b.length]! := fun hev ↦ by
    have h2 : 2 ≤ b.length := by
      obtain ⟨m, hm⟩ := hev; have := length_pos_of_ne_nil hb_ne; omega
    have hl : (b.dropLast ++ [b.getLast! - 1]).length = b.length := by simp; omega
    have hrew : paliEven b =
        (b.dropLast ++ [b.getLast! - 1]) ++ ([b.getLast! + 1] ++ b.dropLast.reverse) := by
      simp [paliEven_def, append_assoc]
    have hget? : (tSingCF T)[b.length]? = some (b.getLast! + 1) := by
      rw [hts_eq, ite_eq_left hev, hrew, getElem?_append_right (by omega), hl, Nat.sub_self]
      rfl
    rw [getElem!_eq_getElem?_getD, hget?, Option.getD_some]; omega
  have hmid_o : Odd b.length → 3 ≤ b.length → 3 ≤ (tSingCF T)[b.length - 1]! := fun hodd h3 ↦ by
    have hl : b.dropLast.length = b.length - 1 := by simp
    have hget? : (tSingCF T)[b.length - 1]? = some (b.getLast! + 1) := by
      rw [hts_eq, ite_eq_right (Nat.not_even_iff_odd.mpr hodd), paliOdd_def, append_assoc,
        getElem?_append_right (by omega), hl, Nat.sub_self]
      rfl
    rw [getElem!_eq_getElem?_getD, hget?, Option.getD_some]; omega
  exact ⟨hcan, hcf, hb_ne, hb_pos, hhead, hlast, hone, hts_eq, hle_eq, hmid_e, hmid_o⟩

/-- `tSingLE T` is nonempty. -/
theorem tSingLE_ne_nil (T : RegularMarkoffTriple) : tSingLE T ≠ [] := by
  have h := tSingCF_pali_and_invLeToCF T
  exact ne_nil_of_length_pos (by rw [h.2.2.2.2.2.2.2.2.1, invLeToCF_length]
                                 exact length_pos_of_ne_nil h.2.2.1)

/-- Every entry of `tSingLE T` is strictly positive. -/
theorem pos_of_mem_tSingLE (T : RegularMarkoffTriple) : ∀ x ∈ tSingLE T, 0 < x := by
  have h := tSingCF_pali_and_invLeToCF T
  rw [h.2.2.2.2.2.2.2.2.1]
  exact invLeToCF_pos h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1

/-- `leToCF (tSingLE T)` equals the canonical continued fraction of `g / w_g`. -/
theorem leToCF_tSingLE (T : RegularMarkoffTriple) :
    leToCF (tSingLE T) = canonicalCFNat ((T.g.natAbs : ℚ) / T.wG.natAbs) := by
  have h := tSingCF_pali_and_invLeToCF T
  rw [h.2.2.2.2.2.2.2.2.1]
  exact leToCF_invLeToCF h.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1

/-- Continuant quotient of `leToCF (tSingLE T)` equals `g / w_g`. -/
theorem div_eq_continuant_leToCF_tSingLE (T : RegularMarkoffTriple) :
    (T.g : ℚ) / T.wG =
      (continuant (leToCF (tSingLE T)) : ℚ) / (continuant (leToCF (tSingLE T)).tail : ℚ) := by
  have h := tSingCF_pali_and_invLeToCF T
  rw [leToCF_tSingLE, continuant_coe_rat', continuant_coe_rat', ← cfNat_def, h.2.1,
    ← Int.cast_natCast T.g.natAbs, ← Int.cast_natCast T.wG.natAbs,
    Int.natAbs_of_nonneg T.g_pos.le, Int.natAbs_of_nonneg T.wG_bounds.1.le]

/-- `tSingCF T` has twice the length of `tSingLE T`. -/
theorem length_tSingCF_eq_two_mul_length_tSingLE (T : RegularMarkoffTriple) :
    (tSingCF T).length = 2 * (tSingLE T).length := by
  have h := tSingCF_pali_and_invLeToCF T
  have hpos := length_pos_of_ne_nil h.2.2.1
  rw [h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, invLeToCF_length]
  split_ifs <;> simp only [paliEven_def, paliOdd_def, length_append, length_cons, length_nil,
    length_reverse, length_dropLast] <;> omega

/-- `tSingLE T` has length at least `1`. -/
theorem one_le_length_tSingLE (T : RegularMarkoffTriple) : 1 ≤ (tSingLE T).length :=
  length_pos_of_ne_nil (tSingLE_ne_nil T)

/-- `tSingLE T` is a length encoding of `(T.g.natAbs, T.wG.natAbs)`. -/
theorem isLengthEncoding_tSingLE (T : RegularMarkoffTriple) :
    IsLengthEncoding (tSingLE T) T.g.natAbs T.wG.natAbs := by
  refine isLengthEncoding_of_div_eq_continuant_leToCF (tSingLE_ne_nil T) (pos_of_mem_tSingLE T)
    (coprime_nat_g_wG T) ?_
  have hg : (T.g.natAbs : ℚ) = (T.g : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg T.g_pos.le]
  have hw : (T.wG.natAbs : ℚ) = (T.wG : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg T.wG_bounds.1.le]
  rw [hg, hw, div_eq_continuant_leToCF_tSingLE]

/-- Uniqueness of `tSingLE T` among all lists encoding `(T.g.natAbs, T.wG.natAbs)`. -/
theorem eq_tSingLE_iff (T : RegularMarkoffTriple) (c : List ℕ) :
    IsLengthEncoding c T.g.natAbs T.wG.natAbs ↔ c = tSingLE T := by
  refine ⟨fun hle ↦ ?_, fun hc ↦ hc ▸ isLengthEncoding_tSingLE T⟩
  have hg_eq : (T.g.natAbs : ℤ) = T.g := Int.natAbs_of_nonneg T.g_pos.le
  have hw_eq : (T.wG.natAbs : ℤ) = T.wG := Int.natAbs_of_nonneg T.wG_bounds.1.le
  have hne : c ≠ [] := by
    rintro rfl
    rcases hle.2 with h | h <;>
      simp only [leToHJ_nil, reverse_singleton, TauCeti.hjFraction_singleton] at h
    all_goals
      have hg : 5 ≤ T.g.natAbs := by have := T.five_le_g; omega
      have hw : 1 ≤ T.wG.natAbs := by have := T.wG_bounds.1; omega
      have hq : ((T.g.natAbs ^ 2 : ℕ) : ℚ) / ((T.g.natAbs * T.wG.natAbs - 1 : ℕ) : ℚ) = 4 := by
        rw [Nat.cast_sub (by nlinarith)]; push_cast; exact h.symm
      have hden : (0 : ℚ) < ((T.g.natAbs * T.wG.natAbs - 1 : ℕ) : ℚ) :=
        Nat.cast_pos.mpr (Nat.sub_pos_of_lt (by nlinarith : 1 < T.g.natAbs * T.wG.natAbs))
      rw [div_eq_iff hden.ne'] at hq
      have hnat : T.g.natAbs ^ 2 = 4 * (T.g.natAbs * T.wG.natAbs - 1) := by exact_mod_cast hq
      have hmul1 : 1 ≤ T.g.natAbs * T.wG.natAbs := by nlinarith
      have hnatZ : T.g ^ 2 = 4 * (T.g * T.wG - 1) := by
        have hqZ : (T.g.natAbs : ℤ) ^ 2 = 4 * ((T.g.natAbs : ℤ) * T.wG.natAbs - 1) := by
          have := congrArg Int.ofNat hnat
          simpa [Nat.cast_sub hmul1] using this
        rwa [hg_eq, hw_eq] at hqZ
      have hdv : T.g.natAbs ∣ 4 := Int.natCast_dvd.mp
        (show (T.g.natAbs : ℤ) ∣ (4 : ℤ) by rw [hg_eq]; exact ⟨4 * T.wG - T.g, by linarith⟩)
      exact absurd (Nat.le_of_dvd (by decide) hdv) (by omega)
  have hk : 0 < T.wG.natAbs := by have := T.wG_bounds.1; omega
  have hkn : T.wG.natAbs < T.g.natAbs - T.wG.natAbs := by
    have := (tcofactor_lemma T).2.2.2.2.1; omega
  have hdiv := div_eq_continuant_leToCF_of_isLengthEncoding_ne_nil hne hle hk hkn
  rw [continuant_coe_rat', continuant_coe_rat'] at hdiv
  have hcan := can_leToCF hne hle.1
  have hcf_c : cfNat (leToCF c) = (T.g.natAbs : ℚ) / T.wG.natAbs := by
    rw [cfNat_def, ← hdiv]
  have hcf_eq : leToCF c = leToCF (tSingLE T) := by
    rw [leToCF_tSingLE]; exact (canonicalCFNat_eq_of_isCanonicalCF hcan hcf_c).symm
  rw [← invLeToCF_leToCF hne, hcf_eq, invLeToCF_leToCF (tSingLE_ne_nil T)]

/-- Compatibility of `leToHJ (tSingLE T)` with the canonical Hirzebruch–Jung expansion `hjExpand`
of `g² / (g w_g - 1)`. -/
theorem leToHJ_tSingLE_eq_hjExpand (T : RegularMarkoffTriple) :
    let l := TauCeti.hjExpand (T.g.natAbs ^ 2) (T.g.natAbs * T.wG.natAbs - 1)
    (leToHJ (tSingLE T) = l ∨ (leToHJ (tSingLE T)).reverse = l) ∧ IsTSingHJ l := by
  have hg_eq : (T.g.natAbs : ℤ) = T.g := Int.natAbs_of_nonneg T.g_pos.le
  have hw_eq : (T.wG.natAbs : ℤ) = T.wG := Int.natAbs_of_nonneg T.wG_bounds.1.le
  have hg5 : 5 ≤ T.g.natAbs := by have := T.five_le_g; omega
  have hw1 : 1 ≤ T.wG.natAbs := by have := T.wG_bounds.1; omega
  have hwg : T.wG.natAbs < T.g.natAbs := by have := T.wG_bounds.2; omega
  have hq0 : 0 < T.g.natAbs * T.wG.natAbs - 1 :=
    Nat.sub_pos_of_lt (by nlinarith : 1 < T.g.natAbs * T.wG.natAbs)
  have hqp : T.g.natAbs * T.wG.natAbs - 1 < T.g.natAbs ^ 2 := by
    have := Nat.mul_le_mul_left T.g.natAbs hwg.le; rw [sq]; omega
  have hcop : Nat.Coprime (T.g.natAbs ^ 2) (T.g.natAbs * T.wG.natAbs - 1) := by
    rw [← continuant_tSingCF T, ← continuant_tSingCF_tail T]; exact coprime_continuant_tail _
  set p := T.g.natAbs ^ 2; set q := T.g.natAbs * T.wG.natAbs - 1
  set l := TauCeti.hjExpand p q
  have hl_ne := TauCeti.hjExpand_ne_nil hq0 hqp hcop
  have hl2 : ∀ x ∈ l, 2 ≤ x := fun x hx ↦ TauCeti.two_le_of_mem_hjExpand hq0 hqp hcop hx
  have hl_frac :
      TauCeti.hjFraction l = (T.g.natAbs : ℚ) ^ 2 / (T.g.natAbs * T.wG.natAbs - 1) := by
    rw [TauCeti.hjFraction_hjExpand hq0 hqp hcop,
      show (p : ℚ) = (T.g.natAbs : ℚ) ^ 2 by push_cast [p]; rfl,
      show (q : ℚ) = T.g.natAbs * T.wG.natAbs - 1 by
        rw [Nat.cast_sub (by nlinarith)]; push_cast; rfl]
  have hne := leToHJ_ne_nil (tSingLE T); have h2 := two_le_of_mem_leToHJ (tSingLE T)
  have hor : leToHJ (tSingLE T) = l ∨ (leToHJ (tSingLE T)).reverse = l := by
    rcases (isLengthEncoding_tSingLE T).2 with hdir | hrev
    · exact Or.inl (TauCeti.hjFraction_injOn ⟨hne, h2⟩ ⟨hl_ne, hl2⟩ (hdir.trans hl_frac.symm))
    · exact Or.inr (TauCeti.hjFraction_injOn ⟨by simp [hne], fun x hx ↦ h2 x (mem_reverse.mp hx)⟩
        ⟨hl_ne, hl2⟩ (hrev.trans hl_frac.symm))
  exact ⟨hor, hor.elim (fun h ↦ h ▸ isTSingHJ_leToHJ _)
    fun h ↦ h ▸ isTSingHJ_reverse (isTSingHJ_leToHJ _)⟩

/-- Negative definiteness of the minimal-resolution plumbing graphs for `tSingLE T`. -/
theorem isNegativeDefinite_tSingResolutionPlumbing_tSingLE (T : RegularMarkoffTriple) :
    (tSingResolutionPlumbing (leToHJ (tSingLE T))).IsNegativeDefinite ∧
      (tSingResolutionPlumbing
        (TauCeti.hjExpand (T.g.natAbs ^ 2) (T.g.natAbs * T.wG.natAbs - 1))).IsNegativeDefinite :=
  ⟨isNegativeDefinite_tSingResolutionPlumbing (isTSingHJ_leToHJ _),
   isNegativeDefinite_tSingResolutionPlumbing (leToHJ_tSingLE_eq_hjExpand T).2⟩

/-- Explicit value `tSingLE rootTriple = [3]` at the root `(1, 5, 2)`. -/
@[simp] theorem tSingLE_rootTriple : tSingLE rootTriple = [3] := by
  rw [tSingLE_def, tSingCF_rootTriple]; decide

/-! ### 2. Recovery of `tSingLE` from `tSingCF` -/

/-- Recovery of `tSingLE T` from `a = tSingCF T` when `s = a.length / 2` is even. -/
theorem tSingLE_of_tSingCF_even {T : RegularMarkoffTriple}
    (hs : Even ((tSingCF T).length / 2)) :
    let a := tSingCF T; let s := a.length / 2
    tSingLE T = (a.take s).reverse.dropLast ++ [a.head! - 1] ∧
      tSingLE T = [a[s]! - 2] ++ (a.drop (s + 1)).dropLast ++ [a.getLast! - 1] := by
  have h := tSingCF_pali_and_invLeToCF T
  set b := canonicalCFNat ((T.g.natAbs : ℚ) / T.wG.natAbs)
  have hb_ne : b ≠ [] := h.2.2.1
  have hle_inv : tSingLE T = invLeToCF b := h.2.2.2.2.2.2.2.2.1
  have hlen : (tSingCF T).length / 2 = b.length := by
    have hl := length_tSingCF_eq_two_mul_length_tSingLE T
    rw [hle_inv, invLeToCF_length] at hl; omega
  rw [hlen] at hs
  have hts_even : tSingCF T = paliEven b := by rw [h.2.2.2.2.2.2.2.1, ite_eq_left hs]
  have h2 : 2 ≤ b.length := by
    obtain ⟨m, hm⟩ := hs; have := length_pos_of_ne_nil hb_ne; omega
  have hleft :
      tSingLE T = ((tSingCF T).take b.length).reverse.dropLast ++ [(tSingCF T).head! - 1] := by
    rw [tSingLE_def]; dsimp only; rw [hlen, ite_eq_left (Nat.even_iff.mp hs)]
  refine ⟨by rw [hlen]; exact hleft, ?_⟩
  dsimp only [b] at hb_ne h2 hlen hts_even hle_inv
  rcases hbq : canonicalCFNat ((T.g.natAbs : ℚ) / T.wG.natAbs) with _ | ⟨b₀, _ | ⟨b₁, r⟩⟩
  · exact absurd hbq hb_ne
  · rw [hbq] at h2; simp at h2
  · rw [hbq] at hlen hts_even hle_inv
    set m := (b₁ :: r).dropLast; set z := (b₁ :: r).getLast!
    have hb_d : (b₀ :: b₁ :: r).dropLast = b₀ :: m := by simp [m]
    have hb_l : (b₀ :: b₁ :: r).getLast! = z := rfl
    have hm_len : m.length + 2 = (b₀ :: b₁ :: r).length := by simp [m]
    have hts : tSingCF T = (b₀ :: m) ++ [z - 1, z + 1] ++ (m.reverse ++ [b₀]) := by
      rw [hts_even, paliEven_def, hb_d, hb_l, reverse_cons]
    have hget? : (tSingCF T)[(b₀ :: b₁ :: r).length]? = some (z + 1) := by
      have hrew : tSingCF T = ((b₀ :: m) ++ [z - 1]) ++ ([z + 1] ++ (m.reverse ++ [b₀])) := by
        rw [hts]; simp [append_assoc]
      rw [hrew, getElem?_append_right (by simp [hm_len])]
      simp [hm_len]
    have hget : (tSingCF T)[(b₀ :: b₁ :: r).length]! = z + 1 := by
      rw [getElem!_eq_getElem?_getD, hget?]; rfl
    have hdrop : (tSingCF T).drop ((b₀ :: b₁ :: r).length + 1) = m.reverse ++ [b₀] := by
      rw [hts, append_assoc, ← append_assoc (b₀ :: m) [z - 1, z + 1],
        drop_left' (by simp [hm_len])]
    have hlast_ts : (tSingCF T).getLast! = b₀ := by
      rw [hts, getLast!_append_right' _ (by simp), last!_snoc']
    rw [hlen, hle_inv, hget, hdrop, hlast_ts,
      show (m.reverse ++ [b₀]).dropLast = m.reverse by
        rw [dropLast_append_of_ne_nil (cons_ne_nil b₀ []), dropLast_singleton, append_nil]]
    simp [invLeToCF, z, m]

/-- Uniform recovery of `tSingLE T` from the right half of `a = tSingCF T` when `s = a.length / 2`
is odd (valid for all odd `s ≥ 1`, including `s = 1`). -/
theorem tSingLE_of_tSingCF_odd {T : RegularMarkoffTriple}
    (hs : Odd ((tSingCF T).length / 2)) :
    let a := tSingCF T; let s := a.length / 2
    tSingLE T = (a.drop s).dropLast ++ [a.getLast! - 1] := by
  rw [tSingLE_def, ite_eq_right (by rw [Nat.odd_iff.mp hs]; decide)]

/-- Left-half recovery of `tSingLE T` from `a = tSingCF T` when `s = a.length / 2` is odd and
`3 ≤ s`. -/
theorem tSingLE_of_tSingCF_odd_three_le {T : RegularMarkoffTriple}
    (hs : Odd ((tSingCF T).length / 2)) (hs3 : 3 ≤ (tSingCF T).length / 2) :
    let a := tSingCF T; let s := a.length / 2
    tSingLE T = [a[s - 1]! - 2] ++ (a.take (s - 1)).reverse.dropLast ++ [a.head! - 1] := by
  have h := tSingCF_pali_and_invLeToCF T
  set b := canonicalCFNat ((T.g.natAbs : ℚ) / T.wG.natAbs)
  have hle_inv : tSingLE T = invLeToCF b := h.2.2.2.2.2.2.2.2.1
  have hlen : (tSingCF T).length / 2 = b.length := by
    have hl := length_tSingCF_eq_two_mul_length_tSingLE T
    rw [hle_inv, invLeToCF_length] at hl; omega
  rw [hlen] at hs hs3
  have hts_odd : tSingCF T = paliOdd b := by
    rw [h.2.2.2.2.2.2.2.1, ite_eq_right (Nat.not_even_iff_odd.mpr hs)]
  dsimp only [b] at hlen hs hs3 hts_odd hle_inv
  rcases hbq : canonicalCFNat ((T.g.natAbs : ℚ) / T.wG.natAbs) with _ | ⟨b₀, _ | ⟨b₁, r⟩⟩
  · rw [hbq] at hs3; simp at hs3
  · rw [hbq] at hs3; simp at hs3
  · rw [hbq] at hlen hts_odd hle_inv
    set m := (b₁ :: r).dropLast; set z := (b₁ :: r).getLast!
    have hb_d : (b₀ :: b₁ :: r).dropLast = b₀ :: m := by simp [m]
    have hb_l : (b₀ :: b₁ :: r).getLast! = z := rfl
    have hm_len : m.length + 1 = (b₀ :: b₁ :: r).length - 1 := by simp [m]
    have hts : tSingCF T = (b₀ :: m) ++ [z + 1, z - 1] ++ (m.reverse ++ [b₀]) := by
      rw [hts_odd, paliOdd_def, hb_d, hb_l, reverse_cons]
    have hget? : (tSingCF T)[(b₀ :: b₁ :: r).length - 1]? = some (z + 1) := by
      rw [hts, append_assoc, getElem?_append_right (by simp [hm_len])]
      simp [hm_len]
    have hget : (tSingCF T)[(b₀ :: b₁ :: r).length - 1]! = z + 1 := by
      rw [getElem!_eq_getElem?_getD, hget?]; rfl
    have htake : (tSingCF T).take ((b₀ :: b₁ :: r).length - 1) = b₀ :: m := by
      rw [hts, append_assoc, take_left' (by simp [hm_len])]
    have hhd_ts : (tSingCF T).head! = b₀ := by rw [hts]; simp
    dsimp only; rw [hlen, hle_inv, hget, htake, hhd_ts,
      show (b₀ :: m).reverse = m.reverse ++ [b₀] from reverse_cons,
      dropLast_append_of_ne_nil (cons_ne_nil b₀ []), dropLast_singleton, append_nil]
    simp [invLeToCF, z, m]

/-- Degenerate `s = 1` left-half formula `[a_1 - 3]` for `tSingLE T` (matching `rootTriple`). -/
theorem tSingLE_of_tSingCF_odd_one {T : RegularMarkoffTriple}
    (hs1 : (tSingCF T).length / 2 = 1) :
    tSingLE T = [(tSingCF T).head! - 3] := by
  have hp : pathOfTriple T = [] := by
    by_contra hp
    have := four_le_length_tSingCF_of_ne_nil hp
    rw [markoffAt_pathOfTriple] at this; omega
  have hT : T = rootTriple := by rw [← markoffAt_pathOfTriple T, hp, markoffAt_nil]
  rw [hT, tSingLE_rootTriple, tSingCF_rootTriple]; decide

/-- Palindromic-split expression for `tSingCF T` in terms of `leToCF (tSingLE T)`. -/
theorem tSingCF_eq_pali_tSingLE (T : RegularMarkoffTriple) :
    tSingCF T = if Even (tSingLE T).length then paliEven (leToCF (tSingLE T))
      else paliOdd (leToCF (tSingLE T)) := by
  have h := tSingCF_pali_and_invLeToCF T
  rw [leToCF_tSingLE, h.2.2.2.2.2.2.2.2.1, invLeToCF_length, h.2.2.2.2.2.2.2.1]

/-- Counterexample (`Theorem 7.8`, even `s`): at `T = markoffAt [.L]` (`(1, 13, 5)`),
`tSingCF T = [6, 1, 3, 6]` has `s = 2` (even) and `tSingLE T = [1, 5]`, whereas the printed
even-case RHS `a_{s+1} + 2, ..., a_{2s} - 1` evaluates to `[5, 5] ≠ [1, 5]`. -/
theorem leProposition_even_paper_counterexample :
    let T := markoffAt [.L]; let a := tSingCF T; let s := a.length / 2
    T.e = 1 ∧ T.g = 13 ∧ T.f = 5 ∧ T.wG = 2 ∧
      a = [6, 1, 3, 6] ∧ s = 2 ∧ Even s ∧ tSingLE T = [1, 5] ∧
      [a[s]! + 2] ++ (a.drop (s + 1)).dropLast ++ [a.getLast! - 1] = [5, 5] ∧
      [5, 5] ≠ tSingLE T ∧ ¬ IsLengthEncoding [5, 5] T.g.natAbs T.wG.natAbs := by
  have ha : tSingCF (markoffAt [.L]) = [6, 1, 3, 6] := by
    simpa [cyclicRepeat_def] using (tSingCF_fibonacci_branch (n := 3) le_rfl).1
  have hwG : (markoffAt [.L]).wG = 2 := by
    simpa [show fibInt 3 = 2 from rfl] using
      (fibonacci_pell_t_weights (n := 3) (by omega)).1.2.2.2.2.1
  have hle : tSingLE (markoffAt [.L]) = [1, 5] := by rw [tSingLE_def, ha]; decide
  refine ⟨rfl, rfl, rfl, hwG, ha, by rw [ha]; rfl, by rw [ha]; decide, hle, by rw [ha]; decide,
    by rw [hle]; decide, fun h ↦ by have := (eq_tSingLE_iff (markoffAt [.L]) [5, 5]).mp h
                                    rw [hle] at this; exact absurd this (by decide)⟩

/-! ### 3. Explicit Fibonacci and Pell Branch Length Encodings -/

/-- Explicit length encoding on the Fibonacci branch `(1, F_{2n+1}, F_{2n-1})` (`n ≥ 3`). -/
theorem tSingLE_fibonacci_branch {n : ℕ} (hn : 3 ≤ n) :
    let T := markoffAt (replicate (n - 2) .L)
    tSingLE T =
        (if n % 2 = 0 then 3 :: cyclicRepeat [1, 5] (n - 2) else cyclicRepeat [1, 5] (n - 1)) ∧
      IsLengthEncoding (tSingLE T) (Nat.fib (2 * n + 1)) (Nat.fib (2 * n - 3)) := by
  set T := markoffAt (replicate (n - 2) .L); set k := n - 3
  have hsplit : tSingCF T = [6] ++ cyclicRepeat [1, 5] (n - 2) ++ [3] ++
      (cyclicRepeat [1, 5] k).reverse ++ [6] := by
    have h1 := (tSingCF_fibonacci_branch hn).1
    have h2 := fib_branch_split k
    rw [show k + 3 = n by omega, show 2 * k + 1 = 2 * n - 5 by omega,
      show k + 1 = n - 2 by omega] at h2
    exact h1.trans h2
  have hlen : (tSingCF T).length / 2 = n - 1 := by
    rw [hsplit]; simp [k]; omega
  have hle_eq : tSingLE T =
      if n % 2 = 0 then 3 :: cyclicRepeat [1, 5] (n - 2) else cyclicRepeat [1, 5] (n - 1) := by
    rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1
    · rw [ite_eq_left hn0]
      have hodd : Odd ((tSingCF T).length / 2) := by rw [hlen, Nat.odd_iff]; omega
      rw [tSingLE_of_tSingCF_odd hodd, hlen, hsplit]
      have hdrop : ([6] ++ cyclicRepeat [1, 5] (n - 2) ++ [3] ++
          (cyclicRepeat [1, 5] k).reverse ++ [6]).drop (n - 1) =
          [3] ++ (cyclicRepeat [1, 5] k).reverse ++ [6] := by
        rw [append_assoc ([6] ++ cyclicRepeat [1, 5] (n - 2)), append_assoc,
          drop_left' (by simp; omega)]
      have hlast : (([6] : List ℕ) ++ cyclicRepeat [1, 5] (n - 2) ++ [3] ++
          (cyclicRepeat [1, 5] k).reverse ++ [6]).getLast! = 6 :=
        last!_snoc' _ 6
      have hdl : (([3] : List ℕ) ++ (cyclicRepeat [1, 5] k).reverse ++ [6]).dropLast =
          3 :: (cyclicRepeat [1, 5] k).reverse := by
        simp only [singleton_append, dropLast_concat]
      obtain ⟨m, hm⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
      have hrhs : cyclicRepeat [1, 5] (n - 2) = cyclicRepeat [1, 5] (2 * m + 1) ++ [5] := by
        rw [show n - 2 = (2 * m + 1) + 1 by omega, cyclicRepeat_succ]
        have hmod : (2 * m + 1) % ([1, 5] : List ℕ).length = 1 := by simp
        rw [hmod]; rfl
      rw [hdrop, hlast, hdl, hm, cyclicRepeat_pair_odd_reverse 1 5 m, show 6 - 1 = 5 from rfl,
        show 3 :: cyclicRepeat [1, 5] (2 * m + 1) ++ [5] =
          3 :: (cyclicRepeat [1, 5] (2 * m + 1) ++ [5]) from rfl, ← hrhs]
    · rw [ite_eq_right (by omega : ¬ n % 2 = 0)]
      have hev : Even ((tSingCF T).length / 2) := by rw [hlen, Nat.even_iff]; omega
      rw [(tSingLE_of_tSingCF_even hev).1, hlen, hsplit]
      have htk : ([6] ++ cyclicRepeat [1, 5] (n - 2) ++ [3] ++
          (cyclicRepeat [1, 5] k).reverse ++ [6]).take (n - 1) =
          6 :: cyclicRepeat [1, 5] (n - 2) := by
        rw [append_assoc ([6] ++ cyclicRepeat [1, 5] (n - 2)), append_assoc,
          take_left' (by simp; omega)]; rfl
      have hhd : ([6] ++ cyclicRepeat [1, 5] (n - 2) ++ [3] ++
          (cyclicRepeat [1, 5] k).reverse ++ [6]).head! = 6 := by simp
      obtain ⟨m, hm⟩ : ∃ m, n - 2 = 2 * m + 1 := ⟨(n - 2) / 2, by omega⟩
      have hrhs : cyclicRepeat [1, 5] (n - 1) = cyclicRepeat [1, 5] (2 * m + 1) ++ [5] := by
        rw [show n - 1 = (2 * m + 1) + 1 by omega, cyclicRepeat_succ]
        simp [show (2 * m + 1) % 2 = 1 by omega]
      rw [htk, hhd, reverse_cons, dropLast_append_of_ne_nil (by simp), dropLast_singleton,
        append_nil, hm, cyclicRepeat_pair_odd_reverse 1 5 m, show 6 - 1 = 5 from rfl, hrhs]
  have hw := (fibonacci_pell_t_weights (n := n) (by omega)).1; dsimp only at hw
  have hle := isLengthEncoding_tSingLE T
  rw [show T.g.natAbs = Nat.fib (2 * n + 1) by rw [hw.2.1]; simp,
    show T.wG.natAbs = Nat.fib (2 * n - 3) by
      rw [hw.2.2.2.2.1, show 2 * (n : ℤ) - 3 = ((2 * n - 3 : ℕ) : ℤ) by omega, fibInt_ofNat]; simp]
    at hle
  exact ⟨hle_eq, hle⟩

/-- Explicit length encoding on the Pell branch `(P_{2n-1}, P_{2n+1}, 2)` (`n ≥ 2`), together
with its T-weights `(S_{2n-3}, S_{2n-1}, 1)` and symmetry with `Q_{2n-1} = P_{2n+1} - S_{2n-1}`. -/
theorem tSingLE_pell_branch {n : ℕ} (hn : 2 ≤ n) :
    let T := markoffAt (replicate (n - 1) .R)
    T.wE = pellS (2 * (n : ℤ) - 3) ∧ T.wG = pellS (2 * (n : ℤ) - 1) ∧ T.wF = 1 ∧
      tSingLE T = (if n % 2 = 0 then 6 :: cyclicRepeat [4, 8] (n - 2)
        else cyclicRepeat [4, 8] (n - 1)) ++ [3] ∧
      IsLengthEncoding (tSingLE T) (pell (2 * n + 1)) (pellS (2 * (n : ℤ) - 1)).natAbs ∧
      IsLengthEncoding (tSingLE T) (pell (2 * n + 1)) (pellQ (2 * (n : ℤ) - 1)).natAbs := by
  set T := markoffAt (replicate (n - 1) .R)
  have hw := (fibonacci_pell_t_weights (n := n) hn).2; dsimp only at hw
  have hsplit : tSingCF T = cyclicRepeat [4, 8] (n - 1) ++ [6] ++
      (cyclicRepeat [4, 8] n).reverse :=
    (tSingCF_pell_branch (by omega : 1 ≤ n)).1.trans (pell_branch_split (by omega))
  have hlen : (tSingCF T).length / 2 = n := by rw [hsplit]; simp; omega
  have hhd_c : ∀ m : ℕ, 1 ≤ m →
      ∃ t, cyclicRepeat [4, 8] m = 4 :: t ∧ t = cyclicRepeat [8, 4] (m - 1) := by
    intro m hm; obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    exact ⟨cyclicRepeat [8, 4] j, cyclicRepeat_pair_succ 4 8 j, rfl⟩
  have hlast_ts : (tSingCF T).getLast! = 4 := by
    obtain ⟨t, ht, _⟩ := hhd_c n (by omega)
    rw [hsplit, ht, reverse_cons, ← append_assoc]; exact last!_snoc' _ 4
  have hle_eq : tSingLE T = (if n % 2 = 0 then 6 :: cyclicRepeat [4, 8] (n - 2)
      else cyclicRepeat [4, 8] (n - 1)) ++ [3] := by
    rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1
    · rw [ite_eq_left hn0]
      have hev : Even ((tSingCF T).length / 2) := by rw [hlen, Nat.even_iff]; exact hn0
      rw [(tSingLE_of_tSingCF_even hev).1, hlen, hsplit]
      obtain ⟨t, ht, hteq⟩ := hhd_c (n - 1) (by omega)
      have htk : (cyclicRepeat [4, 8] (n - 1) ++ [6] ++
          (cyclicRepeat [4, 8] n).reverse).take n = cyclicRepeat [4, 8] (n - 1) ++ [6] := by
        rw [take_left' (by simp; omega)]
      have hhd_ts : (cyclicRepeat [4, 8] (n - 1) ++ [6] ++
          (cyclicRepeat [4, 8] n).reverse).head! = 4 := by rw [ht]; simp
      obtain ⟨m, hm⟩ : ∃ m, n - 2 = 2 * m := ⟨(n - 2) / 2, by omega⟩
      rw [htk, hhd_ts, reverse_append, reverse_singleton, singleton_append, ht, reverse_cons,
        dropLast_cons_of_ne_nil (by simp), dropLast_concat, hteq,
        show n - 1 - 1 = n - 2 by omega, hm, cyclicRepeat_pair_even_reverse 8 4 m]
    · rw [ite_eq_right (by omega : ¬ n % 2 = 0)]
      have hodd : Odd ((tSingCF T).length / 2) := by rw [hlen, Nat.odd_iff]; exact hn1
      rw [tSingLE_of_tSingCF_odd hodd, hlen, hlast_ts, hsplit]
      obtain ⟨t, ht, hteq⟩ := hhd_c n (by omega)
      have hdrop : (cyclicRepeat [4, 8] (n - 1) ++ [6] ++
          (cyclicRepeat [4, 8] n).reverse).drop n = (cyclicRepeat [4, 8] n).reverse := by
        rw [drop_left' (by simp; omega)]
      obtain ⟨m, hm⟩ : ∃ m, n - 1 = 2 * m := ⟨(n - 1) / 2, by omega⟩
      rw [hdrop, ht, reverse_cons, dropLast_append_of_ne_nil (cons_ne_nil 4 []), dropLast_singleton,
        append_nil, hteq, hm, cyclicRepeat_pair_even_reverse 8 4 m]
  have hleS := isLengthEncoding_tSingLE T
  have hg_nat : T.g.natAbs = pell (2 * n + 1) := by
    rw [show T.g = pell (2 * n + 1) from hw.2.1]; simp
  have hk_eq : (pellS (2 * (n : ℤ) - 1)).natAbs = (T.wG.natAbs) := by
    rw [show T.wG = pellS (2 * (n : ℤ) - 1) from hw.2.2.2.2.1]
  have h1 : 0 < T.wG := T.wG_bounds.1
  have h2 : T.wG < T.g := T.wG_bounds.2
  have hw_pos : 0 < pellS (2 * (n : ℤ) - 1) := by
    rwa [← show T.wG = pellS (2 * (n : ℤ) - 1) from hw.2.2.2.2.1]
  have hw_lt : pellS (2 * (n : ℤ) - 1) < (pell (2 * n + 1) : ℤ) := by
    rw [← show T.g = pell (2 * n + 1) from hw.2.1,
      ← show T.wG = pellS (2 * (n : ℤ) - 1) from hw.2.2.2.2.1]; exact h2
  have hq_nat : T.g - T.wG = pellQ (2 * (n : ℤ) - 1) := hw.2.2.2.2.2.2.2.1
  rw [show T.g = pell (2 * n + 1) from hw.2.1,
    show T.wG = pellS (2 * (n : ℤ) - 1) from hw.2.2.2.2.1] at hq_nat
  rw [hg_nat, ← hk_eq] at hleS
  have hk_pos : 0 < (pellS (2 * (n : ℤ) - 1)).natAbs := by omega
  have hkn : (pellS (2 * (n : ℤ) - 1)).natAbs < pell (2 * n + 1) := by omega
  have hq_eq : pell (2 * n + 1) - (pellS (2 * (n : ℤ) - 1)).natAbs =
      (pellQ (2 * (n : ℤ) - 1)).natAbs := by omega
  have hleQ := (isLengthEncoding_symm_sub hk_pos hkn).mp hleS
  rw [hq_eq] at hleQ
  exact ⟨hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hle_eq, hleS, hleQ⟩

/-- Counterexample (`Lemma 7.9(ii)`): at `n = 2` (`T = markoffAt [.R] = (5, 29, 2)`),
the actual T-weights are `(1, 7, 1) = (S_1, S_3, 1)` rather than `(Q_1, Q_3, 1) = (4, 22, 1)`,
and `tSingLE T = [6, 3]` satisfies `cfNat (leToCF [6, 3]) = 29 / 7 ≠ 29 / 22`, although
`IsLengthEncoding [6, 3] 29 22` still holds by `k ↔ n - k` symmetry (`29 - 7 = 22`). -/
theorem pell_le_q_paper_counterexample :
    let T := markoffAt [.R]
    T.e = 5 ∧ T.g = 29 ∧ T.f = 2 ∧ T.wE = 1 ∧ T.wG = 7 ∧ T.wF = 1 ∧
      pellQ 1 = 4 ∧ pellQ 3 = 22 ∧ T.wE ≠ pellQ 1 ∧ T.wG ≠ pellQ 3 ∧
      ¬ (pellQ 3 < T.g - pellQ 3) ∧ tSingLE T = [6, 3] ∧
      IsLengthEncoding [6, 3] 29 7 ∧ IsLengthEncoding [6, 3] 29 22 ∧
      cfNat (leToCF [6, 3]) = 29 / 7 ∧ cfNat (leToCF [6, 3]) ≠ 29 / 22 := by
  have hp := tSingLE_pell_branch (n := 2) le_rfl; dsimp only at hp
  have hle : tSingLE (markoffAt [.R]) = [6, 3] := by
    simpa [replicate_one, show cyclicRepeat [4, 8] 0 = [] from rfl] using hp.2.2.2.1
  have hq1 : pellQ 1 = 4 := rfl
  have hq3 : pellQ 3 = 22 := by decide
  have hs3 : pellS 3 = 7 := by decide
  have hw := hp.1; have hwg := hp.2.1; have hwf := hp.2.2.1
  norm_num [replicate_one] at hw hwg
  rw [show pellS 1 = 1 from rfl] at hw; rw [hs3] at hwg
  have hcf : cfNat (leToCF [6, 3]) = 29 / 7 := by rw [leToCF_pair, cfNat_def]; norm_num
  have hS : IsLengthEncoding [6, 3] 29 7 := by
    have hpS := hp.2.2.2.2.1
    have hidx : (pellS (2 * ((2 : ℕ) : ℤ) - 1)).natAbs = 7 := by
      rw [show (2 * ((2 : ℕ) : ℤ) - 1 : ℤ) = 3 by norm_num, hs3]; rfl
    rw [show replicate (2 - 1) TreeDir.R = [.R] from rfl, hle,
      show pell (2 * 2 + 1) = 29 from rfl, hidx] at hpS
    exact hpS
  have hQ : IsLengthEncoding [6, 3] 29 22 := (isLengthEncoding_symm_sub (n := 29) (k := 7)
    (by decide) (by decide)).mp hS
  exact ⟨rfl, rfl, rfl, hw, hwg, hwf, hq1, hq3, by omega, by omega, by rw [hq3]; decide, hle,
    hS, hQ, hcf, by rw [hcf]; norm_num⟩

/-! ### 4. Opposite-Position Length-Encoding Sum (`[7, 9, ..., 9, 8]`) -/

/-- For every non-root path `p ≠ []`, the length encoding has length `s ≥ 2`. -/
theorem two_le_length_tSingLE_of_ne_nil {p : TreePath} (hp : p ≠ []) :
    2 ≤ (tSingLE (markoffAt p)).length := by
  have h4 := four_le_length_tSingCF_of_ne_nil hp
  have h2 := length_tSingCF_eq_two_mul_length_tSingLE (markoffAt p); omega

/-- Opposite-position length-encoding sum identity: for `p ≠ []`, `T = markoffAt p`, and
`T' = markoffAt (p.map TreeDir.flip)`, `tSingLE T` and `tSingLE T'` have equal length `s ≥ 2`
and sum entrywise to `[7] ++ replicate (s - 2) 9 ++ [8]`. -/
theorem tSingLE_zipWith_add_flip {p : TreePath} (hp : p ≠ []) :
    let c := tSingLE (markoffAt p); let c' := tSingLE (markoffAt (p.map TreeDir.flip))
    c.length = c'.length ∧ 2 ≤ c.length ∧
      zipWith (· + ·) c c' = [7] ++ replicate (c.length - 2) 9 ++ [8] := by
  set T := markoffAt p; set T' := markoffAt (p.map TreeDir.flip)
  set a := tSingCF T; set b := tSingCF T'
  set c := tSingLE T; set c' := tSingLE T'
  have hT := tSingCF_pali_and_invLeToCF T; have hT' := tSingCF_pali_and_invLeToCF T'
  obtain ⟨hlen_ab, hzw⟩ := tSingCF_zipWith_add_reverse_flip p
  change a.length = b.length at hlen_ab
  change zipWith (· + ·) a b.reverse = [10] ++ replicate (a.length - 2) 9 ++ [10] at hzw
  have ha4 : 4 ≤ a.length := four_le_length_tSingCF_of_ne_nil hp
  have hla := length_tSingCF_eq_two_mul_length_tSingLE T
  have hlb := length_tSingCF_eq_two_mul_length_tSingLE T'
  set s := c.length
  have hs2 : 2 ≤ s := two_le_length_tSingLE_of_ne_nil hp
  have hcs : c'.length = s := by
    change a.length = 2 * s at hla; change b.length = 2 * c'.length at hlb; omega
  have ha_len : a.length = 2 * s := hla
  have hb_len : b.length = 2 * s := hlen_ab.symm.trans hla
  have has_div : a.length / 2 = s := by rw [ha_len]; omega
  have hbs_div : b.length / 2 = s := by rw [hb_len]; omega
  have hpair : ∀ i, i < s → a[s - 1 - i]! + b[s + i]! = if i = s - 1 then 10 else 9 := by
    intro i hi
    have hgi := congrArg (·[s - 1 - i]?) hzw
    rw [getElem?_zipWith, getElem?_eq_getElem (by omega : s - 1 - i < a.length),
      getElem?_eq_getElem (by rw [length_reverse, hb_len]; omega :
        s - 1 - i < b.reverse.length),
      getElem_reverse (by rw [length_reverse, hb_len]; omega)] at hgi
    dsimp only at hgi
    have hb_eq : b[b.length - 1 - (s - 1 - i)]'(by rw [hb_len]; omega) =
        b[s + i]'(by rw [hb_len]; omega) := by congr 1; omega
    rw [hb_eq] at hgi
    rw [getElem!_eq_of_lt' (by rw [ha_len]; omega), getElem!_eq_of_lt' (by rw [hb_len]; omega)]
    by_cases his : i = s - 1
    · have hget_rhs : ([10] ++ replicate (a.length - 2) 9 ++ [10])[s - 1 - i]? = some 10 := by
        rw [his, Nat.sub_self]; rfl
      rw [hget_rhs, Option.some.injEq] at hgi; rw [ite_eq_left his, hgi]
    · have hsub1 : s - 1 - i = (s - 2 - i) + 1 := by omega
      have hget_rhs : ([10] ++ replicate (a.length - 2) 9 ++ [10])[s - 1 - i]? = some 9 := by
        rw [show [10] ++ replicate (a.length - 2) 9 ++ [10] =
            10 :: (replicate (a.length - 2) 9 ++ [10]) by rfl, hsub1, getElem?_cons_succ,
          getElem?_append_left (by simp [ha_len]; omega), getElem?_replicate,
          ite_eq_left (by omega)]
      rw [hget_rhs, Option.some.injEq] at hgi; rw [ite_eq_right his, hgi]
  refine ⟨hcs.symm, hs2, ext_getElem (by dsimp [s] at hcs ⊢; simp [hcs]; omega) fun i hi1 _ ↦ ?_⟩
  have hi : i < s := by
    rw [length_zipWith, hcs, min_eq_left (by dsimp [s]; omega)] at hi1; exact hi1
  rw [getElem_zipWith]
  have hrhs : ([7] ++ replicate (s - 2) 9 ++ [8])[i] =
      if i = 0 then 7 else if i = s - 1 then 8 else 9 := by
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi0
    · simp
    · by_cases his : i = s - 1
      · simp only [ite_eq_right (by omega : i ≠ 0), ite_eq_left his]
        have hs1 : i = (i - 1) + 1 := by omega
        have hr : ([7] ++ replicate (s - 2) 9 ++ [8])[i]? = some 8 := by
          rw [show [7] ++ replicate (s - 2) 9 ++ [8] = 7 :: (replicate (s - 2) 9 ++ [8]) by rfl,
            hs1, getElem?_cons_succ, getElem?_append_right (by simp; omega),
            show i - 1 - (replicate (s - 2) 9).length = 0 by simp; omega]
          rfl
        exact Option.some.inj ((getElem?_eq_getElem _).symm.trans hr)
      · simp only [ite_eq_right (by omega : i ≠ 0), ite_eq_right his]
        have hs1 : i = (i - 1) + 1 := by omega
        have hr : ([7] ++ replicate (s - 2) 9 ++ [8])[i]? = some 9 := by
          rw [show [7] ++ replicate (s - 2) 9 ++ [8] = 7 :: (replicate (s - 2) 9 ++ [8]) by rfl,
            hs1, getElem?_cons_succ, getElem?_append_left (by simp; omega), getElem?_replicate,
            ite_eq_left (by omega)]
        exact Option.some.inj ((getElem?_eq_getElem _).symm.trans hr)
  rw [hrhs, ← getElem!_eq_of_lt' (by omega : i < c.length),
    ← getElem!_eq_of_lt' (by omega : i < c'.length)]
  have ha_hd : a.head! = a[0]! := by
    obtain ⟨x, xs, hx⟩ := exists_cons_of_ne_nil (tSingCF_ne_nil T)
    dsimp [a]; rw [hx]; rfl
  have hha : 2 ≤ a[0]! := ha_hd ▸ two_le_head!_tSingCF T
  have hb_last : b.getLast! = b[2 * s - 1]! := by
    have hget? : b[2 * s - 1]? = some b.getLast! := by
      have hdl : b.dropLast ++ [b.getLast!] = b := by
        rw [← last_eq' (tSingCF_ne_nil T')]
        exact dropLast_append_getLast (tSingCF_ne_nil T')
      conv_lhs => rw [← hdl]
      rw [getElem?_append_right (by simp [hb_len]),
        show 2 * s - 1 - b.dropLast.length = 0 by simp [hb_len]]
      rfl
    rw [getElem!_eq_getElem?_getD, hget?]; rfl
  have hlb' : 2 ≤ b[2 * s - 1]! := hb_last ▸ two_le_getLast!_tSingCF T'
  have hget_take_rev_dropLast : ∀ (l : List ℕ) (m j : ℕ), 1 ≤ m → m ≤ l.length → j < m - 1 →
      ((l.take m).reverse.dropLast)[j]! = l[m - 1 - j]! := fun l m j hm hml hjm ↦ by
    have hlen_t : (l.take m).length = m := length_take_of_le hml
    have hlen_td : (l.take m).reverse.dropLast.length = m - 1 := by simp [hlen_t]
    rw [getElem!_eq_of_lt' (by omega : j < (l.take m).reverse.dropLast.length),
      getElem_dropLast, getElem_reverse (by simp [hlen_t]; omega), getElem_take,
      getElem!_eq_of_lt' (by omega : m - 1 - j < l.length)]
    congr 1; omega
  have hget_drop_dropLast : ∀ (l : List ℕ) (m j : ℕ), m + j + 1 < l.length →
      ((l.drop m).dropLast)[j]! = l[m + j]! := fun l m j hmj ↦ by
    have hlen_d : (l.drop m).length = l.length - m := length_drop
    have hlen_dd : (l.drop m).dropLast.length = l.length - m - 1 := by simp [hlen_d]
    rw [getElem!_eq_of_lt' (by omega : j < (l.drop m).dropLast.length),
      getElem_dropLast, getElem_drop, getElem!_eq_of_lt' (by omega : m + j < l.length)]
  have hsum := hpair i hi
  rcases Nat.even_or_odd s with hev | hodd
  · have hEa := (tSingLE_of_tSingCF_even (has_div.symm ▸ hev)).1
    have hEb := (tSingLE_of_tSingCF_even (hbs_div.symm ▸ hev)).2
    have hmid_b : 3 ≤ b[s]! := by
      have hb_can_len : (canonicalCFNat ((T'.g.natAbs : ℚ) / T'.wG.natAbs)).length = s := by
        have hcl := congrArg length hT'.2.2.2.2.2.2.2.2.1
        change c'.length = (invLeToCF _).length at hcl
        rw [invLeToCF_length, hcs] at hcl; exact hcl.symm
      rw [← hb_can_len]
      exact hT'.2.2.2.2.2.2.2.2.2.1 (hb_can_len ▸ hev)
    have hci : c[i]! = if i = s - 1 then a[0]! - 1 else a[s - 1 - i]! := by
      change (tSingLE T)[i]! = _; rw [hEa, has_div]
      set p₁ := (a.take s).reverse.dropLast
      have hlen1 : p₁.length = s - 1 := by simp [p₁, ha_len]; omega
      by_cases his : i = s - 1
      · have hget? : (p₁ ++ [a.head! - 1])[i]? = some (a.head! - 1) := by
          rw [getElem?_append_right (by omega), show i - p₁.length = 0 by omega]; rfl
        rw [ite_eq_left his, getElem!_eq_getElem?_getD,
          show (p₁ ++ [a.head! - 1])[i]? = some (a.head! - 1) from hget?,
          Option.getD_some, ha_hd]
      · have hget? : (p₁ ++ [a.head! - 1])[i]? = some p₁[i]! := by
          rw [getElem?_append_left (by omega), getElem?_eq_getElem (by omega),
            getElem!_eq_of_lt' (by omega)]
        rw [ite_eq_right his, getElem!_eq_getElem?_getD,
          show (p₁ ++ [a.head! - 1])[i]? = some p₁[i]! from hget?, Option.getD_some]
        exact hget_take_rev_dropLast a s i (by omega) (by omega) (by omega)
    have hc'i : c'[i]! =
        if i = 0 then b[s]! - 2 else if i = s - 1 then b[2 * s - 1]! - 1 else b[s + i]! := by
      change (tSingLE T')[i]! = _; rw [hEb, hbs_div]
      rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi0
      · rfl
      · set q₁ := (b.drop (s + 1)).dropLast
        have hlen1 : q₁.length = s - 2 := by simp [q₁, hb_len]; omega
        by_cases his : i = s - 1
        · have hget? : ([b[s]! - 2] ++ q₁ ++ [b.getLast! - 1])[i]? = some (b.getLast! - 1) := by
            rw [getElem?_append_right (by simp [hlen1]; omega),
              show i - ([b[s]! - 2] ++ q₁).length = 0 by simp [hlen1]; omega]
            rfl
          rw [ite_eq_right (by omega : i ≠ 0), ite_eq_left his, getElem!_eq_getElem?_getD,
            show ([b[s]! - 2] ++ q₁ ++ [b.getLast! - 1])[i]? = some (b.getLast! - 1) from hget?,
            Option.getD_some, hb_last]
        · have hget? : ([b[s]! - 2] ++ q₁ ++ [b.getLast! - 1])[i]? = some q₁[i - 1]! := by
            rw [getElem?_append_left (by simp [hlen1]; omega),
              show ([b[s]! - 2] ++ q₁)[i]? = ((b[s]! - 2) :: q₁)[i]? from rfl,
              show i = (i - 1) + 1 by omega, getElem?_cons_succ,
              getElem?_eq_getElem (by omega), getElem!_eq_of_lt' (by omega)]
            rfl
          rw [ite_eq_right (by omega : i ≠ 0), ite_eq_right his, getElem!_eq_getElem?_getD,
            show ([b[s]! - 2] ++ q₁ ++ [b.getLast! - 1])[i]? = some q₁[i - 1]! from hget?,
            Option.getD_some]
          have hg := hget_drop_dropLast b (s + 1) (i - 1) (by omega)
          rw [show s + 1 + (i - 1) = s + i by omega] at hg; exact hg
    rw [hci, hc'i]
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi0
    · simp only [show (0 : ℕ) ≠ s - 1 by omega, ↓reduceIte, Nat.sub_zero, Nat.add_zero]
        at hsum ⊢
      omega
    · by_cases his : i = s - 1
      · subst his
        simp only [show s - 1 ≠ 0 by omega, ↓reduceIte, Nat.sub_self,
          show s + (s - 1) = 2 * s - 1 by omega] at hsum ⊢
        omega
      · simp only [show i ≠ 0 by omega, his, ↓reduceIte] at hsum ⊢
        omega
  · have hs3 : 3 ≤ s := by obtain ⟨m, hm⟩ := hodd; omega
    have hOa := tSingLE_of_tSingCF_odd_three_le (has_div.symm ▸ hodd) (has_div.symm ▸ hs3)
    have hOb := tSingLE_of_tSingCF_odd (hbs_div.symm ▸ hodd)
    have hmid_a : 3 ≤ a[s - 1]! := by
      have ha_can_len : (canonicalCFNat ((T.g.natAbs : ℚ) / T.wG.natAbs)).length = s := by
        have hcl := congrArg length hT.2.2.2.2.2.2.2.2.1
        change s = (invLeToCF _).length at hcl
        rw [invLeToCF_length] at hcl; exact hcl.symm
      rw [← ha_can_len]
      exact hT.2.2.2.2.2.2.2.2.2.2 (ha_can_len ▸ hodd) (ha_can_len ▸ hs3)
    have hci : c[i]! =
        if i = 0 then a[s - 1]! - 2 else if i = s - 1 then a[0]! - 1 else a[s - 1 - i]! := by
      change (tSingLE T)[i]! = _; rw [hOa, has_div]
      rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi0
      · rfl
      · set p₁ := (a.take (s - 1)).reverse.dropLast
        have hlen1 : p₁.length = s - 2 := by simp [p₁, ha_len]; omega
        by_cases his : i = s - 1
        · have hget? : ([a[s - 1]! - 2] ++ p₁ ++ [a.head! - 1])[i]? = some (a.head! - 1) := by
            rw [getElem?_append_right (by simp [hlen1]; omega),
              show i - ([a[s - 1]! - 2] ++ p₁).length = 0 by simp [hlen1]; omega]
            rfl
          rw [ite_eq_right (by omega : i ≠ 0), ite_eq_left his, getElem!_eq_getElem?_getD,
            show ([a[s - 1]! - 2] ++ p₁ ++ [a.head! - 1])[i]? = some (a.head! - 1) from hget?,
            Option.getD_some, ha_hd]
        · have hget? : ([a[s - 1]! - 2] ++ p₁ ++ [a.head! - 1])[i]? = some p₁[i - 1]! := by
            rw [getElem?_append_left (by simp [hlen1]; omega),
              show ([a[s - 1]! - 2] ++ p₁)[i]? = ((a[s - 1]! - 2) :: p₁)[i]? from rfl,
              show i = (i - 1) + 1 by omega, getElem?_cons_succ,
              getElem?_eq_getElem (by omega), getElem!_eq_of_lt' (by omega)]
            rfl
          rw [ite_eq_right (by omega : i ≠ 0), ite_eq_right his, getElem!_eq_getElem?_getD,
            show ([a[s - 1]! - 2] ++ p₁ ++ [a.head! - 1])[i]? = some p₁[i - 1]! from hget?,
            Option.getD_some]
          have hg := hget_take_rev_dropLast a (s - 1) (i - 1) (by omega) (by omega) (by omega)
          rw [show s - 1 - 1 - (i - 1) = s - 1 - i by omega] at hg; exact hg
    have hc'i : c'[i]! = if i = s - 1 then b[2 * s - 1]! - 1 else b[s + i]! := by
      change (tSingLE T')[i]! = _; rw [hOb, hbs_div]
      set q₁ := (b.drop s).dropLast
      have hlen1 : q₁.length = s - 1 := by simp [q₁, hb_len]; omega
      by_cases his : i = s - 1
      · have hget? : (q₁ ++ [b.getLast! - 1])[i]? = some (b.getLast! - 1) := by
          rw [getElem?_append_right (by omega), show i - q₁.length = 0 by omega]; rfl
        rw [ite_eq_left his, getElem!_eq_getElem?_getD,
          show (q₁ ++ [b.getLast! - 1])[i]? = some (b.getLast! - 1) from hget?,
          Option.getD_some, hb_last]
      · have hget? : (q₁ ++ [b.getLast! - 1])[i]? = some q₁[i]! := by
          rw [getElem?_append_left (by omega), getElem?_eq_getElem (by omega),
            getElem!_eq_of_lt' (by omega)]
        rw [ite_eq_right his, getElem!_eq_getElem?_getD,
          show (q₁ ++ [b.getLast! - 1])[i]? = some q₁[i]! from hget?, Option.getD_some]
        exact hget_drop_dropLast b s i (by omega)
    rw [hci, hc'i]
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi0
    · simp only [show (0 : ℕ) ≠ s - 1 by omega, ↓reduceIte, Nat.sub_zero, Nat.add_zero]
        at hsum ⊢
      omega
    · by_cases his : i = s - 1
      · subst his
        simp only [show s - 1 ≠ 0 by omega, ↓reduceIte, Nat.sub_self,
          show s + (s - 1) = 2 * s - 1 by omega] at hsum ⊢
        omega
      · simp only [show i ≠ 0 by omega, his, ↓reduceIte] at hsum ⊢
        omega

end Papers.arxiv_2210_12982
