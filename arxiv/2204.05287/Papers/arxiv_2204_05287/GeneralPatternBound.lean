module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Sobolewski, "On monochromatic
   arithmetic progressions in binary words associated with pattern sequences", arXiv:2204.05287,
   https://arxiv.org/abs/2204.05287, DOI: https://doi.org/10.1016/j.tcs.2024.114815. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_05287.ThueMorseGlobal

/-!
# General $2$-adic Pattern Progression Bounds and the Zero-Digit Case (`arxiv-2204.05287`)

Universal $2$-adic upper bounds on monochromatic arithmetic progression lengths $A_v(n, d)$ and
$A_v(d)$ for binary patterns $v$ of length $|v| \ge 2$, together with the complete analysis of the
single-zero pattern $v = 0$ (`[false]`) and finiteness of $A_v(n, d), A_v(d)$ for all nonempty
patterns $v$, for Bartosz Sobolewski, *On monochromatic arithmetic progressions in binary words
associated with pattern sequences* (`arXiv:2204.05287v2`).

## Main declarations
- `Papers.arxiv_2204_05287.exists_prefix_wordOccurrenceCount_mod_two_ne`.
- `Papers.arxiv_2204_05287.patternProgLenFrom_replicate_false_zero_le`,
  `Papers.arxiv_2204_05287.patternProgLenFrom_le_two_pow_binLength_add_length`,
  `Papers.arxiv_2204_05287.patternProgLen_le_two_pow_binLength_add_length`,
  `Papers.arxiv_2204_05287.patternProgLenFrom_le_general_bound`,
  `Papers.arxiv_2204_05287.patternProgLen_le_general_bound`,
  `Papers.arxiv_2204_05287.sup_patternProgLen_Ico_le_general_bound`,
  `Papers.arxiv_2204_05287.sup_two_pow_padicValNat_mul_patternProgLen_Ico_le`.
- `Papers.arxiv_2204_05287.two_pow_padicValNat_mul_patternProgLen_le`,
  `Papers.arxiv_2204_05287.patternProgLen_le_two_zpow_mul`.
- `Papers.arxiv_2204_05287.patternProgLenFrom_singleton_false_five_nine`,
  `Papers.arxiv_2204_05287.patternProgLen_singleton_false_nine_ne_singleton_true`,
  `Papers.arxiv_2204_05287.patternProgLen_singleton_true_le_singleton_false`,
  `Papers.arxiv_2204_05287.patternProgLen_singleton_false_two_mul`,
  `Papers.arxiv_2204_05287.patternProgLen_singleton_false_two_pow_mul`,
  `Papers.arxiv_2204_05287.patternProgLen_singleton_false_two_pow_sub_one`,
  `Papers.arxiv_2204_05287.patternProgLen_singleton_false_le_two_pow`,
  `Papers.arxiv_2204_05287.sup_patternProgLen_singleton_false_Icc_le_two_pow`,
  `Papers.arxiv_2204_05287.sup_patternProgLen_singleton_false_Ico_eq`,
  `Papers.arxiv_2204_05287.patternProgLen_singleton_false_le_two_pow_binLength_sub_padicValNat`.
- `Papers.arxiv_2204_05287.patternProgLen_ne_top`,
  `Papers.arxiv_2204_05287.patternProgLenFrom_ne_top`.

## Source correspondence
Corresponds to `Monochromatic_arithmetic_progressions.tex`:
- : `exists_prefix_wordOccurrenceCount_mod_two_ne`.
- , :
  `patternProgLenFrom_le_general_bound`, `patternProgLen_le_general_bound`,
  `sup_patternProgLen_Ico_le_general_bound`, `sup_two_pow_padicValNat_mul_patternProgLen_Ico_le`,
  `patternProgLenFrom_le_two_pow_binLength_add_length`,
  `patternProgLen_le_two_pow_binLength_add_length`, `patternProgLen_ne_top`,
  `patternProgLenFrom_ne_top`.
- , Section 5 zero-block bound:
  `two_pow_padicValNat_mul_patternProgLen_le`, `patternProgLen_le_two_zpow_mul`,
  `patternProgLenFrom_replicate_false_zero_le`.
- , Section 6 doubling note,  ($v = 0$):
  `patternProgLenFrom_singleton_false_five_nine`,
  `patternProgLen_singleton_false_nine_ne_singleton_true`,
  `patternProgLen_singleton_true_le_singleton_false`, `patternProgLen_singleton_false_two_mul`,
  `patternProgLen_singleton_false_two_pow_mul`,
  `patternProgLen_singleton_false_two_pow_sub_one`, `patternProgLen_singleton_false_le_two_pow`,
  `sup_patternProgLen_singleton_false_Icc_le_two_pow`,
  `sup_patternProgLen_singleton_false_Ico_eq`,
  `patternProgLen_singleton_false_le_two_pow_binLength_sub_padicValNat`.

## Formalization Notes
In `arXiv:2204.05287v2`,  (line 941; also cited on lines 180, 1207, 1323,
and 1386) states that $A_0(d) = A_{\mathbf{t}}(d)$ for all integers $d \ge 1$. At $d = 9$ and
$n = 5$, the $11$ consecutive progression terms $5 + 9i$ ($0 \le i \le 10$, namely
$5, 14, 23, 32, 41, 50, 59, 68, 77, 86, 95$) each have an odd number of zeros in their canonical
binary expansions, whereas $5 + 9 \cdot 11 = 104 = [1101000]_2$ has four zeros, giving
$A_0(5, 9) = 11$ and $A_0(9) \ge 11 > 10 = A_{\mathbf{t}}(9)$
(`patternProgLenFrom_singleton_false_five_nine`,
`patternProgLen_singleton_false_nine_ne_singleton_true`). In the proof on line 954,
prepending $2^l$ introduces $l - \ell(n + id)$ padding zeros, so $e_0(2^l + m) = l - e_1(m)$
relates $A_0(2^l + n, d)$ to $A_{\mathbf{t}}(n, d)$ (yielding $A_{\mathbf{t}}(d) \le A_0(d)$ for
all $d \ge 1$) rather than $A_0(n, d)$ when $\ell(n + id)$ varies across powers of $2$. Both
displayed dyadic formulas of  (lines 943–948) and the doubling identity
$A_0(2d) = A_0(d)$ ($d \ge 1$, line 1207) remain valid and are proved unconditionally. -/

public section
open scoped ENNReal
namespace Papers.arxiv_2204_05287
open TauCeti

/-! ### 1. Prefix Parity Separation -/

private lemma sum_two_pow_range (K : ℕ) : ∑ i ∈ Finset.range K, 2 ^ i = 2 ^ K - 1 := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih, pow_succ']; have := @Nat.one_le_two_pow K; omega
private lemma wordOccurrenceCount_append_of_length_eq_pred {v w : List Bool}
    (hv : 2 ≤ v.length) (hw : w.length = v.length - 1) (u : List Bool) :
    InfiniteWord.wordOccurrenceCount v (w ++ u) =
      ((Finset.range w.length).filter fun i ↦
        v.drop (w.length - i) <+: u ∧ w.drop i = v.take (w.length - i)).card +
      InfiniteWord.wordOccurrenceCount v u := by
  rw [InfiniteWord.wordOccurrenceCount_def, InfiniteWord.wordOccurrenceCount_def,
    Finset.card_filter, Finset.card_filter, Finset.card_filter, List.length_append,
    Finset.sum_range_add]; congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < w.length := Finset.mem_range.mp hi; set m := w.length - i
    have hm_le : m ≤ v.length := by omega
    have hdrop_len : (w.drop i).length = m := by simp [m]
    suffices (i + v.length ≤ w.length + u.length ∧ ((w ++ u).drop i).take v.length = v) ↔
        (v.drop m <+: u ∧ w.drop i = v.take m) by simp [this]
    rw [List.drop_append_of_le_length hi_lt.le, List.take_append, hdrop_len,
      List.take_of_length_le (by rw [hdrop_len]; exact hm_le)]
    refine ⟨fun ⟨_, heq⟩ ↦ ?_, fun ⟨⟨r, hr⟩, htake⟩ ↦ ?_⟩
    · have htake : w.drop i = v.take m := by
        simpa [List.take_left' hdrop_len] using congrArg (List.take m) heq
      have hdrop : u.take (v.length - m) = v.drop m := by
        simpa [List.drop_left' hdrop_len] using congrArg (List.drop m) heq
      exact ⟨hdrop ▸ List.take_prefix (v.length - m) u, htake⟩
    · subst hr; have hv_drop_len : (v.drop m).length = v.length - m := by simp
      exact ⟨by simp; omega, by rw [htake, ← hv_drop_len, List.take_left, List.take_append_drop]⟩
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append,
      Nat.add_sub_cancel_left]; simp [Nat.add_assoc]
private lemma exists_prefix_avoiding_longer_overlaps {v : List Bool} {m₀ : ℕ}
    (hm1 : 1 ≤ m₀) (hm2 : m₀ ≤ v.length - 1) :
    ∃ z : List Bool, z.length = v.length - 1 - m₀ ∧
      ∀ i < v.length - 1 - m₀, (z ++ v.take m₀).drop i ≠ v.take (v.length - 1 - i) := by
  set L := v.length - 1; set K := L - m₀; let U : Finset ℕ := Finset.range (2 ^ K)
  let B : ℕ → Finset ℕ := fun i ↦
    U.filter fun c ↦ (paddedBinWord K c ++ v.take m₀).drop i = v.take (L - i)
  have hcard_B : ∀ i ∈ Finset.range K, (B i).card ≤ 2 ^ i := fun i hi ↦ by
    have hi_lt : i < K := Finset.mem_range.mp hi
    have hsub : B i ⊆ (Finset.range (2 ^ i)).image
        (fun a ↦ 2 ^ (K - i) * a + binWordVal (v.take (K - i))) := fun c hc ↦ by
      simp only [B, U, Finset.mem_filter, Finset.mem_range] at hc; rcases hc with ⟨hc_lt, heq⟩
      rw [List.drop_append_of_le_length (by simp [hi_lt.le])] at heq
      have hdrop_len : ((paddedBinWord K c).drop i).length = K - i := by simp
      have hfix : (paddedBinWord K c).drop i = v.take (K - i) := by
        have ht := congrArg (List.take (K - i)) heq
        rwa [List.take_left' hdrop_len, List.take_take, Nat.min_eq_left (by omega)] at ht
      have hc_val : c = 2 ^ (K - i) * binWordVal ((paddedBinWord K c).take i) +
          binWordVal (v.take (K - i)) := by
        calc c = binWordVal (paddedBinWord K c) := by
              rw [binWordVal_paddedBinWord, Nat.mod_eq_of_lt hc_lt]
          _ = binWordVal ((paddedBinWord K c).take i ++ (paddedBinWord K c).drop i) := by
              rw [List.take_append_drop]
          _ = _ := by rw [binWordVal_append, hdrop_len, hfix]
      refine Finset.mem_image.mpr ⟨binWordVal ((paddedBinWord K c).take i), ?_, hc_val.symm⟩
      have htake_len : ((paddedBinWord K c).take i).length = i := by simp [hi_lt.le]
      simpa [Finset.mem_range, htake_len] using binWordVal_lt_two_pow ((paddedBinWord K c).take i)
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  by_contra! hall
  have hcov : U ⊆ (Finset.range K).biUnion B := fun c hc ↦ by
    obtain ⟨i, hi_lt, heq⟩ := hall (paddedBinWord K c) (length_paddedBinWord K c)
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi_lt, Finset.mem_filter.mpr ⟨hc, heq⟩⟩
  have hle : 2 ^ K ≤ 2 ^ K - 1 := calc
    2 ^ K = U.card := by simp [U]
    _ ≤ ((Finset.range K).biUnion B).card := Finset.card_le_card hcov
    _ ≤ ∑ i ∈ Finset.range K, (B i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Finset.range K, 2 ^ i := Finset.sum_le_sum hcard_B
    _ = 2 ^ K - 1 := sum_two_pow_range K
  have := @Nat.one_le_two_pow K; omega
/-- For any nonempty binary words `x, y, v` with `2 ≤ v.length` and distinct initial digits, there
exists a word `w` of length `v.length - 1` such that `w ++ x` and `w ++ y` contain `v` with
opposite parities. -/
theorem exists_prefix_wordOccurrenceCount_mod_two_ne {x y v : List Bool} (hx : x ≠ [])
    (hy : y ≠ []) (hv : 2 ≤ v.length) (hhead : x.head? ≠ y.head?) :
    ∃ w : List Bool, w.length = v.length - 1 ∧
      InfiniteWord.wordOccurrenceCount v (w ++ x) % 2 ≠
        InfiniteWord.wordOccurrenceCount v (w ++ y) % 2 := by
  set L := v.length - 1
  by_cases hpar :
      InfiniteWord.wordOccurrenceCount v x % 2 ≠ InfiniteWord.wordOccurrenceCount v y % 2
  · cases hv_eq : v with
    | nil => simp [hv_eq] at hv
    | cons b₀ v' =>
      refine ⟨List.replicate L (!b₀), List.length_replicate, ?_⟩
      have hno_cross : ∀ u : List Bool,
          ((Finset.range (List.replicate L (!b₀)).length).filter fun i ↦
            (b₀ :: v').drop ((List.replicate L (!b₀)).length - i) <+: u ∧
              (List.replicate L (!b₀)).drop i =
                (b₀ :: v').take ((List.replicate L (!b₀)).length - i)).card = 0 := fun u ↦ by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i hi ⟨_, hmatch⟩
        rw [Finset.mem_range, List.length_replicate] at hi
        rw [List.length_replicate, List.drop_replicate] at hmatch
        obtain ⟨k, hk⟩ : ∃ k, L - i = k + 1 := ⟨L - i - 1, by omega⟩
        rw [hk, List.replicate_succ, List.take_succ_cons] at hmatch
        have hhd := (List.cons.inj hmatch).1; cases b₀ <;> simp at hhd
      rw [← hv_eq] at hno_cross ⊢
      rw [wordOccurrenceCount_append_of_length_eq_pred hv List.length_replicate x,
        wordOccurrenceCount_append_of_length_eq_pred hv List.length_replicate y,
        hno_cross x, hno_cross y, zero_add, zero_add]; exact hpar
  · push Not at hpar
    let S : Finset ℕ := (Finset.Icc 1 L).filter fun m ↦ v.drop m <+: x ∨ v.drop m <+: y
    have hL_mem : L ∈ S := by
      rw [Finset.mem_filter, Finset.mem_Icc]; refine ⟨⟨by omega, le_rfl⟩, ?_⟩
      have hdrop_len : (v.drop L).length = 1 := by simp [L]; omega
      cases hd : v.drop L with
      | nil => simp [hd] at hdrop_len
      | cons c cs =>
        have hcs : cs = [] := List.length_eq_zero_iff.mp (by simpa [hd] using hdrop_len); subst hcs
        cases hx_eq : x with
        | nil => exact absurd hx_eq hx
        | cons a xs => cases hy_eq : y with
          | nil => exact absurd hy_eq hy
          | cons b ys =>
            rw [hx_eq, hy_eq, List.head?_cons, List.head?_cons, ne_eq, Option.some.injEq] at hhead
            cases c <;> cases a <;> cases b <;> simp_all
    set m₀ := S.min' ⟨L, hL_mem⟩; have hm₀_mem : m₀ ∈ S := Finset.min'_mem S ⟨L, hL_mem⟩
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm₀_mem
    rcases hm₀_mem with ⟨⟨hm1, hm2⟩, hm_or⟩
    have hm_min : ∀ m, 1 ≤ m → m < m₀ → ¬ v.drop m <+: x ∧ ¬ v.drop m <+: y := fun m hge hlt ↦ by
      have hnot : m ∉ S := fun hmS ↦ (not_le.mpr hlt) (Finset.min'_le S m hmS)
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hnot
      exact ⟨fun hx' ↦ hnot ⟨⟨hge, by omega⟩, Or.inl hx'⟩,
        fun hy' ↦ hnot ⟨⟨hge, by omega⟩, Or.inr hy'⟩⟩
    have hnot_both : ¬ (v.drop m₀ <+: x ∧ v.drop m₀ <+: y) := by
      rintro ⟨⟨rx, hrx⟩, ⟨ry, hry⟩⟩
      have hne_drop : v.drop m₀ ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
      exact hhead (by rw [← hrx, ← hry, List.head?_append_of_ne_nil _ hne_drop,
        List.head?_append_of_ne_nil _ hne_drop])
    obtain ⟨z, hz_len, hz_avoid⟩ := exists_prefix_avoiding_longer_overlaps hm1 hm2
    set w := z ++ v.take m₀
    have hw_len : w.length = L := by
      rw [List.length_append, hz_len, List.length_take, Nat.min_eq_left (by omega)]; omega
    have hcross_eq : ∀ u : List Bool, (u = x ∨ u = y) →
        ((Finset.range w.length).filter fun i ↦
          v.drop (w.length - i) <+: u ∧ w.drop i = v.take (w.length - i)) =
        if v.drop m₀ <+: u then {L - m₀} else ∅ := fun u hu ↦ by
      ext i; rw [hw_len]; split_ifs with hpref_u
      · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        refine ⟨fun ⟨_, hpu, hwi⟩ ↦ ?_, fun h ↦ ?_⟩
        · rcases lt_trichotomy i (L - m₀) with hlt | rfl | hgt
          · exact absurd hwi (hz_avoid i hlt)
          · rfl
          · have hnone := hm_min (L - i) (by omega) (by omega)
            rcases hu with rfl | rfl <;> [exact absurd hpu hnone.1; exact absurd hpu hnone.2]
        · subst h; refine ⟨by omega, by rwa [show L - (L - m₀) = m₀ by omega], ?_⟩
          rw [show L - (L - m₀) = m₀ by omega, List.drop_left' hz_len]
      · simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
        intro hi_lt hpu hwi; rcases lt_trichotomy i (L - m₀) with hlt | rfl | hgt
        · exact hz_avoid i hlt hwi
        · rw [show L - (L - m₀) = m₀ by omega] at hpu; exact hpref_u hpu
        · have hnone := hm_min (L - i) (by omega) (by omega)
          rcases hu with rfl | rfl <;> [exact hnone.1 hpu; exact hnone.2 hpu]
    refine ⟨w, hw_len, ?_⟩
    rw [wordOccurrenceCount_append_of_length_eq_pred hv hw_len x,
      wordOccurrenceCount_append_of_length_eq_pred hv hw_len y,
      hcross_eq x (Or.inl rfl), hcross_eq y (Or.inr rfl)]
    rcases hm_or with hx_p | hy_p
    · have hy_np : ¬ v.drop m₀ <+: y := fun hy' ↦ hnot_both ⟨hx_p, hy'⟩
      simp only [hx_p, hy_np, ↓reduceIte, Finset.card_singleton, Finset.card_empty, zero_add]; omega
    · have hx_np : ¬ v.drop m₀ <+: x := fun hx' ↦ hnot_both ⟨hx', hy_p⟩
      simp only [hx_np, hy_p, ↓reduceIte, Finset.card_singleton, Finset.card_empty, zero_add]; omega

/-! ### 2. Zero-Block Bounds, General $2$-adic Bound, and
Corollary -/

private lemma patternProgLenFrom_le_of_step_ne {v : List Bool} {n d j L : ℕ} (hj : j < L)
    (hne : patternWord v (n + (j + 1) * d) ≠ patternWord v (n + j * d)) :
    patternProgLenFrom v n d ≤ (L : ℕ∞) := by
  rw [patternProgLenFrom_def, monoProgLenFrom_le_natCast_iff]
  rcases eq_or_ne j 0 with rfl | hj0
  · exact ⟨1, le_rfl, by omega, by simpa using hne⟩
  · by_cases hsame : patternWord v (n + j * d) = patternWord v n
    · exact ⟨j + 1, by omega, by omega, by rwa [← hsame]⟩
    · exact ⟨j, Nat.pos_of_ne_zero hj0, by omega, hsame⟩
private lemma two_pow_padicValNat_mul_odd {m : ℕ} (hm : m ≠ 0) :
    Odd (m.divMaxPow 2) ∧ 2 ^ padicValNat 2 m * m.divMaxPow 2 = m := by
  have hndvd : ¬ 2 ∣ m.divMaxPow 2 := Nat.not_dvd_divMaxPow Nat.one_lt_two hm
  exact ⟨Nat.not_even_iff_odd.mp fun he ↦ hndvd (even_iff_two_dvd.mp he),
    (mul_comm _ _).trans (Nat.divMaxPow_mul_pow_padicValNat 2 m)⟩
private lemma padicValNat_two_lt_of_lt_two_pow {k d : ℕ} (hd1 : 1 ≤ d) (hd2 : d < 2 ^ k) :
    padicValNat 2 d < k ∧ 1 ≤ d.divMaxPow 2 := by
  obtain ⟨_, hd_eq⟩ := two_pow_padicValNat_mul_odd (show d ≠ 0 by omega)
  have hq_pos : 1 ≤ d.divMaxPow 2 := by
    by_contra! h0; rw [show d.divMaxPow 2 = 0 by omega, mul_zero] at hd_eq; omega
  refine ⟨?_, hq_pos⟩; by_contra! hge
  have h1 : 2 ^ k ≤ 2 ^ padicValNat 2 d := Nat.pow_le_pow_right Nat.zero_lt_two hge
  have h2 : 2 ^ padicValNat 2 d ≤ d := (Nat.le_mul_of_pos_right _ hq_pos).trans_eq hd_eq
  omega
private lemma binLength_two_pow_mul_of_pos {a q : ℕ} (hq : 0 < q) :
    binLength (2 ^ a * q) = binLength q + a := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ', mul_assoc, binLength_two_mul_of_pos (by positivity), ih]; ring
private lemma paddedBinWord_add_eq_replicate_append {m a n : ℕ} (hn : n < 2 ^ a) :
    paddedBinWord (m + a) n = List.replicate m false ++ paddedBinWord a n := by
  have hn' : n < 2 ^ (m + a) := lt_of_lt_of_le hn (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  refine binWordVal_inj_of_length_eq (by simp) ?_
  rw [binWordVal_paddedBinWord, Nat.mod_eq_of_lt hn', binWordVal_append,
    binWordVal_replicate_false, mul_zero, zero_add, binWordVal_paddedBinWord, Nat.mod_eq_of_lt hn]
private lemma wordOccurrenceCount_replicate_false_append_true_append {i : ℕ} (hi : 1 ≤ i)
    (a b : List Bool) :
    InfiniteWord.wordOccurrenceCount (List.replicate i false) (a ++ [true] ++ b) =
      InfiniteWord.wordOccurrenceCount (List.replicate i false) a +
        InfiniteWord.wordOccurrenceCount (List.replicate i false) b := by
  rw [InfiniteWord.wordOccurrenceCount_def, InfiniteWord.wordOccurrenceCount_def,
    InfiniteWord.wordOccurrenceCount_def, Finset.card_filter, Finset.card_filter,
    Finset.card_filter, List.length_append, List.length_append, List.length_singleton,
    Finset.sum_range_add, Finset.sum_range_add]
  have hmid : (∑ x ∈ Finset.range 1,
      if a.length + x + (List.replicate i false).length ≤ a.length + 1 + b.length ∧
          (((a ++ [true] ++ b).drop (a.length + x)).take (List.replicate i false).length =
            List.replicate i false) then 1 else 0) = 0 := by
    rw [Finset.range_one, Finset.sum_singleton, add_zero, ite_eq_right_iff]; rintro ⟨_, heq⟩
    rw [List.length_replicate, List.append_assoc, List.drop_left] at heq
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    simp [List.replicate_succ] at heq
  rw [hmid, add_zero]; congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < a.length := Finset.mem_range.mp hj; rw [List.length_replicate]
    suffices (j + i ≤ a.length + 1 + b.length ∧
        ((a ++ [true] ++ b).drop j).take i = List.replicate i false) ↔
        (j + i ≤ a.length ∧ (a.drop j).take i = List.replicate i false) from if_congr this rfl rfl
    refine ⟨fun ⟨_, heq⟩ ↦ ?_, fun ⟨hfit, heq⟩ ↦ ⟨by omega, ?_⟩⟩
    · have hfit : j + i ≤ a.length := by
        by_contra! hgt; set k := a.length - j; have hk_lt : k < i := by omega
        have hlhs := congrArg (·[k]?) heq
        rw [List.getElem?_take_of_lt hk_lt, List.getElem?_drop, show j + k = a.length by omega,
          List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self, List.cons_append,
          List.getElem?_cons_zero, List.getElem?_replicate] at hlhs
        simp [hk_lt] at hlhs
      rw [List.append_assoc, List.drop_append_of_le_length hj_lt.le,
        List.take_append_of_le_length (by simp; omega)] at heq; exact ⟨hfit, heq⟩
    · rwa [List.append_assoc, List.drop_append_of_le_length hj_lt.le,
        List.take_append_of_le_length (by simp; omega)]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdrop : (a ++ [true] ++ b).drop (a.length + 1 + j) = b.drop j := by
      rw [show a.length + 1 + j = (a ++ [true]).length + j by simp, List.drop_append,
        List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append, Nat.add_sub_cancel_left]
    rw [hdrop, List.length_replicate]; simp [Nat.add_assoc]
private lemma wordOccurrenceCount_replicate_false_cons_of_prefix {i : ℕ} (hi : 1 ≤ i)
    {w : List Bool} (hw : List.replicate (i - 1) false <+: w) :
    InfiniteWord.wordOccurrenceCount (List.replicate i false) (false :: w) =
      1 + InfiniteWord.wordOccurrenceCount (List.replicate i false) w := by
  change InfiniteWord.wordOccurrenceCount (List.replicate i false) ([false] ++ w) = _
  rw [InfiniteWord.wordOccurrenceCount_def, InfiniteWord.wordOccurrenceCount_def,
    Finset.card_filter, Finset.card_filter, List.length_append, List.length_singleton,
    Finset.sum_range_add, Finset.range_one, Finset.sum_singleton]; congr 1
  · rcases hw with ⟨r, rfl⟩; rw [ite_eq_left_iff]; intro hnot
    refine absurd ⟨by simp; omega, ?_⟩ hnot
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    simp [List.replicate_succ]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdrop : ([false] ++ w).drop (1 + j) = w.drop j := by simp [Nat.add_comm 1 j]
    rw [hdrop, List.length_replicate]; exact if_congr (and_congr_left' (by omega)) rfl rfl
private lemma patternProgLenFrom_replicate_false_le_of_lt_padic {i n d : ℕ} (hi : 1 ≤ i)
    (hd : 1 ≤ d) (hn : n < 2 ^ padicValNat 2 d) :
    patternProgLenFrom (List.replicate i false) n d ≤ (2 ^ i : ℕ∞) := by
  obtain ⟨hd'_odd, hd_eq⟩ := two_pow_padicValNat_mul_odd (show d ≠ 0 by omega)
  set a := padicValNat 2 d; set d' := d.divMaxPow 2
  have hd'_pos : 0 < d' := by by_contra! h0; rw [show d' = 0 by omega, mul_zero] at hd_eq; omega
  obtain ⟨q, hq⟩ := hd'_odd
  have hbe_d' : binExpansion d' = binExpansion q ++ [true] := by
    rw [hq, binExpansion_two_mul_add_one]
  have h1 : n + 2 ^ i * d = 2 ^ (i + a) * d' + n := by rw [← hd_eq, pow_add]; ring
  have h0 : n + 2 ^ (i - 1) * d = 2 ^ (i - 1 + a) * d' + n := by rw [← hd_eq, pow_add]; ring
  have hn1 : n < 2 ^ (i + a) := lt_of_lt_of_le hn (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  have hn0 : n < 2 ^ (i - 1 + a) :=
    lt_of_lt_of_le hn (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  have hntrue : true ∉ List.replicate i false := by simp
  have hc1 : patternCount (List.replicate i false) (n + 2 ^ i * d) =
      1 + patternCount (List.replicate i false) (n + 2 ^ (i - 1) * d) := by
    simp only [patternCount_def, hntrue, ↓reduceIte]
    rw [h1, h0, binExpansion_two_pow_mul_add hd'_pos hn1, binExpansion_two_pow_mul_add hd'_pos hn0,
      hbe_d', paddedBinWord_add_eq_replicate_append hn, paddedBinWord_add_eq_replicate_append hn,
      wordOccurrenceCount_replicate_false_append_true_append hi,
      wordOccurrenceCount_replicate_false_append_true_append hi]
    have hrep : List.replicate i false ++ paddedBinWord a n =
        false :: (List.replicate (i - 1) false ++ paddedBinWord a n) := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega, List.replicate_succ, List.cons_append]
    rw [hrep, wordOccurrenceCount_replicate_false_cons_of_prefix hi (List.prefix_append _ _)]; omega
  have hne : patternWord (List.replicate i false) (n + 2 ^ i * d) ≠
      patternWord (List.replicate i false) (n + 2 ^ (i - 1) * d) := by
    rw [patternWord_def, patternWord_def, hc1]
    rcases Nat.mod_two_eq_zero_or_one
        (patternCount (List.replicate i false) (n + 2 ^ (i - 1) * d)) with hm | hm <;>
      simp [Nat.add_mod, hm]
  rw [patternProgLenFrom_def, show (2 ^ i : ℕ∞) = ((2 ^ i : ℕ) : ℕ∞) by norm_cast,
    monoProgLenFrom_le_natCast_iff]
  by_cases hsame : patternWord (List.replicate i false) (n + 2 ^ (i - 1) * d) =
      patternWord (List.replicate i false) n
  · exact ⟨2 ^ i, Nat.one_le_two_pow, le_rfl, by rwa [← hsame]⟩
  · exact ⟨2 ^ (i - 1), Nat.one_le_two_pow,
      Nat.pow_le_pow_right Nat.zero_lt_two (by omega), hsame⟩
/-- For every $i \ge 1$ and $d \ge 1$, the monochromatic progression in `patternWord (0^i)` starting
at $0$ with step $d$ has length at most $2^i$. -/
theorem patternProgLenFrom_replicate_false_zero_le {i d : ℕ} (hi : 1 ≤ i) (hd : 1 ≤ d) :
    patternProgLenFrom (List.replicate i false) 0 d ≤ (2 ^ i : ℕ∞) :=
  patternProgLenFrom_replicate_false_le_of_lt_padic hi hd (by positivity)
private lemma wordOccurrenceCount_cons_false_replicate_leadingZeros {v c : List Bool}
    (hv : true ∈ v) :
    InfiniteWord.wordOccurrenceCount v (false :: List.replicate (leadingZeros v) false ++ c) =
      InfiniteWord.wordOccurrenceCount v (List.replicate (leadingZeros v) false ++ c) := by
  obtain ⟨u, hu_head, _, hv_eq⟩ := exists_leading_trailing_zeros_decomp hv
  set rest := List.replicate (leadingZeros v) false ++ c
  change InfiniteWord.wordOccurrenceCount v ([false] ++ rest) = _
  rw [InfiniteWord.wordOccurrenceCount_def, InfiniteWord.wordOccurrenceCount_def,
    Finset.card_filter, Finset.card_filter, List.length_append, List.length_singleton,
    Finset.sum_range_add, Finset.range_one, Finset.sum_singleton]
  have h0 : ¬ (0 + v.length ≤ 1 + rest.length ∧ (([false] ++ rest).drop 0).take v.length = v) := by
    rintro ⟨_, heq⟩; have hlhs := congrArg (·[leadingZeros v]?) heq
    have hlt_v : leadingZeros v < v.length := by
      have hlen := congrArg List.length hv_eq
      have hu_pos : 0 < u.length := by cases u <;> simp at hu_head ⊢
      simp only [List.length_append, List.length_replicate] at hlen; omega
    have hw_eq : ([false] ++ rest).drop 0 = List.replicate (leadingZeros v + 1) false ++ c := by
      simp [rest, List.replicate_succ]
    have hv_idx : v[leadingZeros v]? = some true := by
      set lz := leadingZeros v
      have hv_lz : v = List.replicate lz false ++ (u ++ List.replicate (trailingZeros v) false) :=
        by simpa [lz, List.append_assoc] using hv_eq
      rw [hv_lz, List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]
      cases u with
      | nil => simp at hu_head
      | cons b us => simp only [List.head?_cons, Option.some.injEq] at hu_head; subst hu_head; simp
    rw [hw_eq, List.getElem?_take_of_lt hlt_v, List.getElem?_append_left (by simp),
      List.getElem?_replicate, hv_idx] at hlhs; simp at hlhs
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, zero_add]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdrop : ([false] ++ rest).drop (1 + j) = rest.drop j := by simp [Nat.add_comm 1 j]
  rw [hdrop]; exact if_congr (and_congr_left' (by omega)) rfl rfl
private lemma patternCount_two_pow_mul_add_of_mem_true {v : List Bool} (hv : true ∈ v) {M r : ℕ}
    (hr : r < 2 ^ M) (Q : ℕ) :
    patternCount v (2 ^ M * Q + r) = InfiniteWord.wordOccurrenceCount v
      (List.replicate (leadingZeros v) false ++ binExpansion Q ++ paddedBinWord M r) := by
  rcases eq_or_ne Q 0 with rfl | hQ
  · simp only [mul_zero, zero_add, binExpansion_zero, List.append_nil, patternCount_def, hv,
      ↓reduceIte, paddedBinWord_eq_replicate_append_binExpansion hr]
    generalize M - (binExpansion r).length = t
    induction t with
    | zero => simp
    | succ t ih =>
      have hrep : List.replicate (leadingZeros v) false ++
          (List.replicate (t + 1) false ++ binExpansion r) =
          false :: List.replicate (leadingZeros v) false ++
            (List.replicate t false ++ binExpansion r) := by
        rw [← List.append_assoc, ← List.replicate_add,
          show leadingZeros v + (t + 1) = (1 + leadingZeros v) + t by omega,
          List.replicate_add, List.replicate_add, List.append_assoc]; rfl
      rw [hrep, wordOccurrenceCount_cons_false_replicate_leadingZeros hv, ih]
  · simp only [patternCount_def, hv, ↓reduceIte,
      binExpansion_two_pow_mul_add (Nat.pos_of_ne_zero hQ) hr, List.append_assoc]
private lemma exists_step_mod_two_pow_eq {m d : ℕ} (hodd : Odd d) (n : ℕ) {r : ℕ}
    (hr : r < 2 ^ m) : ∃ j < 2 ^ m, (n + j * d) % 2 ^ m = r := by
  have hcop : Nat.Coprime (2 ^ m) d := (Nat.prime_two.coprime_iff_not_dvd.mpr fun hdvd ↦
    Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hdvd)).pow_left m
  let f : Fin (2 ^ m) → Fin (2 ^ m) := fun j ↦
    ⟨(n + j.1 * d) % 2 ^ m, Nat.mod_lt _ (by positivity)⟩
  have hinj : Function.Injective f := by
    intro j₁ j₂ hfeq
    have hmod : (n + j₁.1 * d) % 2 ^ m = (n + j₂.1 * d) % 2 ^ m := congrArg Fin.val hfeq
    wlog hle : j₁.1 ≤ j₂.1 generalizing j₁ j₂
    · exact (this hfeq.symm hmod.symm (le_of_not_ge hle)).symm
    have hcong : n + j₁.1 * d ≡ n + j₁.1 * d + (j₂.1 - j₁.1) * d [MOD 2 ^ m] := by
      rwa [show n + j₁.1 * d + (j₂.1 - j₁.1) * d = n + j₂.1 * d by zify [hle]; ring]
    have h0 : 0 ≡ (j₂.1 - j₁.1) * d [MOD 2 ^ m] := by
      simpa using Nat.ModEq.add_left_cancel' (n + j₁.1 * d) hcong
    have hzero := Nat.eq_zero_of_dvd_of_lt
      (hcop.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h0.symm)) (by omega)
    exact Fin.ext (by omega)
  obtain ⟨j, hj⟩ := Finite.surjective_of_injective hinj ⟨r, hr⟩
  exact ⟨j.1, j.2, congrArg Fin.val hj⟩
private lemma not_mem_true_iff_eq_replicate_false {v : List Bool} :
    true ∉ v ↔ v = List.replicate v.length false := by
  induction v with
  | nil => simp
  | cons b v ih => cases b <;> [simpa [List.replicate_succ] using ih; simp [List.replicate_succ]]
private lemma patternCount_binWordVal_append_of_not_mem_true {v w : List Bool} (hv : 2 ≤ v.length)
    (hw_len : w.length = v.length - 1) (htrue : true ∉ v) (hw_true : true ∈ w) (s : List Bool) :
    patternCount v (binWordVal (w ++ s)) = InfiniteWord.wordOccurrenceCount v (w ++ s) := by
  obtain ⟨u_w, hu_head, _, hw_decomp⟩ := exists_leading_trailing_zeros_decomp hw_true
  set w₁ := u_w ++ List.replicate (trailingZeros w) false
  have hw_eq : w = List.replicate (leadingZeros w) false ++ w₁ := by
    simpa [w₁, List.append_assoc] using hw_decomp
  have hw₁_ne : w₁ ≠ [] := by cases u_w <;> simp [w₁] at hu_head ⊢
  have hw₁_head : w₁.head? = some true := by
    rw [List.head?_append_of_ne_nil _ (by cases u_w <;> simp at hu_head ⊢)]; exact hu_head
  have hbe : binExpansion (binWordVal (w ++ s)) = w₁ ++ s := by
    rw [show binWordVal (w ++ s) = binWordVal (w₁ ++ s) by
      rw [hw_eq, List.append_assoc, binWordVal_append, binWordVal_replicate_false, mul_zero,
        zero_add], binExpansion_binWordVal_of_head_true]
    rw [List.head?_append_of_ne_nil _ hw₁_ne]; exact hw₁_head
  rw [patternCount_def]; simp only [htrue, ↓reduceIte, hbe]
  cases hw₁_c : w₁ with
  | nil => exact absurd hw₁_c hw₁_ne
  | cons b ws =>
    rw [hw₁_c, List.head?_cons, Option.some.injEq] at hw₁_head; subst hw₁_head
    have hlt_lead : leadingZeros w < v.length := by
      have hlen := congrArg List.length hw_eq; rw [hw₁_c] at hlen
      simp only [List.length_append, List.length_replicate, List.length_cons] at hlen; omega
    conv_rhs => rw [hw_eq, hw₁_c]
    have hz_occ : InfiniteWord.wordOccurrenceCount (List.replicate v.length false)
        (List.replicate (leadingZeros w) false) = 0 :=
      wordOccurrenceCount_eq_zero_of_lt (by simpa using hlt_lead)
    rw [not_mem_true_iff_eq_replicate_false.mp htrue,
      show List.replicate (leadingZeros w) false ++ (true :: ws) ++ s =
        List.replicate (leadingZeros w) false ++ [true] ++ (ws ++ s) by simp,
      wordOccurrenceCount_replicate_false_append_true_append (by omega), hz_occ, zero_add,
      show (true :: ws) ++ s = [] ++ [true] ++ (ws ++ s) by simp,
      wordOccurrenceCount_replicate_false_append_true_append (by omega),
      InfiniteWord.wordOccurrenceCount_nil_right, zero_add]
/-- Pointwise a priori bound $A_v(n, d) \le 2^{\ell(d) + |v| - \nu_2(d) - 1}$ for every pattern
`v` of length `2 ≤ v.length`, starting index `n : ℕ`, and common difference `1 ≤ d`. -/
theorem patternProgLenFrom_le_two_pow_binLength_add_length {v : List Bool} {n d : ℕ}
    (hv : 2 ≤ v.length) (hd : 1 ≤ d) :
    patternProgLenFrom v n d ≤ (2 ^ (binLength d + v.length - padicValNat 2 d - 1) : ℕ∞) := by
  obtain ⟨hd'_odd, hd_eq⟩ := two_pow_padicValNat_mul_odd (show d ≠ 0 by omega)
  set a := padicValNat 2 d; set d' := d.divMaxPow 2
  have hd'_pos : 0 < d' := by by_contra! h0; rw [show d' = 0 by omega, mul_zero] at hd_eq; omega
  set m' := binLength d'; have hm'_pos : 1 ≤ m' := binLength_pos_iff.mpr hd'_pos
  have hbl_d : binLength d = m' + a := by rw [← hd_eq]; exact binLength_two_pow_mul_of_pos hd'_pos
  rw [show binLength d + v.length - a - 1 = v.length - 1 + m' by omega]
  by_cases hspec : true ∉ v ∧ n < 2 ^ a
  · rcases hspec with ⟨hntrue, hn_lt⟩
    conv_lhs => rw [not_mem_true_iff_eq_replicate_false.mp hntrue]
    exact (patternProgLenFrom_replicate_false_le_of_lt_padic (by omega) hd hn_lt).trans
      (by norm_cast; exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  · have hor : true ∈ v ∨ 2 ^ a ≤ n :=
      if ht : true ∈ v then Or.inl ht else Or.inr (le_of_not_gt fun hlt ↦ hspec ⟨ht, hlt⟩)
    set z := paddedBinWord a n; set x := List.replicate m' false ++ z; set y := binExpansion d' ++ z
    have hx_head : x.head? = some false := by
      obtain ⟨k, hk⟩ : ∃ k, m' = k + 1 := ⟨m' - 1, by omega⟩; simp [x, hk, List.replicate_succ]
    have hy_head : y.head? = some true := by
      rw [List.head?_append_of_ne_nil _ (binExpansion_eq_nil_iff.not.mpr hd'_pos.ne')]
      exact head?_binExpansion_of_pos hd'_pos
    have hx_ne : x ≠ [] := fun h ↦ by simp [h] at hx_head
    have hy_ne : y ≠ [] := fun h ↦ by simp [h] at hy_head
    obtain ⟨w, hw_len, hw_par⟩ := exists_prefix_wordOccurrenceCount_mod_two_ne hx_ne hy_ne hv
      (fun heq ↦ by have := hx_head.symm.trans (heq.trans hy_head); simp at this)
    set K := v.length - 1 + m'; set M := K + a
    have hwx_len : (w ++ x).length = M := by simp [x, z, hw_len, M, K]; omega
    have hwy_len : (w ++ y).length = M := by simp [y, z, hw_len, M, K, m']; omega
    set rw0 := binWordVal (w ++ List.replicate m' false)
    have hrw0_lt : rw0 < 2 ^ K := by
      simpa [rw0, hw_len, K] using binWordVal_lt_two_pow (w ++ List.replicate m' false)
    obtain ⟨j, hj_lt, hj_mod⟩ := exists_step_mod_two_pow_eq hd'_odd (n / 2 ^ a) hrw0_lt
    set Q := (n / 2 ^ a + j * d') / 2 ^ K
    have hquot_step : n / 2 ^ a + j * d' = 2 ^ K * Q + rw0 := by
      have hdiv := Nat.div_add_mod (n / 2 ^ a + j * d') (2 ^ K); rw [hj_mod] at hdiv
      exact hdiv.symm
    have hwx_val : binWordVal (w ++ x) = 2 ^ a * rw0 + n % 2 ^ a := by
      rw [show w ++ x = (w ++ List.replicate m' false) ++ z by simp [x, List.append_assoc],
        binWordVal_append]; simp [z, rw0]
    have hwy_val : binWordVal (w ++ y) = binWordVal (w ++ x) + d := by
      rw [hwx_val, ← hd_eq]; simp [y, z, rw0, m']; ring
    have hwx_lt : binWordVal (w ++ x) < 2 ^ M := by
      simpa [hwx_len] using binWordVal_lt_two_pow (w ++ x)
    have hwy_lt : binWordVal (w ++ y) < 2 ^ M := by
      simpa [hwy_len] using binWordVal_lt_two_pow (w ++ y)
    have hn_jd : n + j * d = 2 ^ M * Q + binWordVal (w ++ x) := by
      have hdiv_n := Nat.div_add_mod n (2 ^ a)
      calc n + j * d = (2 ^ a * (n / 2 ^ a) + n % 2 ^ a) + j * (2 ^ a * d') := by rw [hdiv_n, hd_eq]
        _ = 2 ^ a * (2 ^ K * Q + rw0) + n % 2 ^ a := by rw [← hquot_step]; ring
        _ = 2 ^ M * Q + binWordVal (w ++ x) := by
            rw [hwx_val, show M = K + a from rfl, pow_add]; ring
    have hn_j1d : n + (j + 1) * d = 2 ^ M * Q + binWordVal (w ++ y) := by
      calc n + (j + 1) * d = (n + j * d) + d := by ring
        _ = 2 ^ M * Q + binWordVal (w ++ y) := by rw [hn_jd, hwy_val]; ring
    rw [show (2 ^ K : ℕ∞) = ((2 ^ K : ℕ) : ℕ∞) by norm_cast]
    refine patternProgLenFrom_le_of_step_ne hj_lt ?_
    suffices patternCount v (n + j * d) % 2 ≠ patternCount v (n + (j + 1) * d) % 2 by
      intro heq; rw [patternWord_def, patternWord_def] at heq
      rcases Nat.mod_two_eq_zero_or_one (patternCount v (n + j * d)) with h1 | h1 <;>
        rcases Nat.mod_two_eq_zero_or_one (patternCount v (n + (j + 1) * d)) with h2 | h2 <;>
        simp_all
    have hpad_wx : paddedBinWord M (binWordVal (w ++ x)) = w ++ x := by
      simpa [hwx_len] using paddedBinWord_binWordVal (w ++ x)
    have hpad_wy : paddedBinWord M (binWordVal (w ++ y)) = w ++ y := by
      simpa [hwy_len] using paddedBinWord_binWordVal (w ++ y)
    by_cases htrue : true ∈ v
    · rw [hn_jd, hn_j1d, patternCount_two_pow_mul_add_of_mem_true htrue hwx_lt,
        patternCount_two_pow_mul_add_of_mem_true htrue hwy_lt, hpad_wx, hpad_wy]
      set pref := List.replicate (leadingZeros v) false ++ binExpansion Q
      rw [(List.append_assoc pref w x).symm, (List.append_assoc pref w y).symm,
        wordOccurrenceCount_append_mid_of_length_eq hv hw_len pref x,
        wordOccurrenceCount_append_mid_of_length_eq hv hw_len pref y]; omega
    · have hn_ge : 2 ^ a ≤ n := hor.resolve_left htrue
      rcases eq_or_ne Q 0 with hQ0 | hQ
      · rw [hQ0, mul_zero, zero_add] at hn_jd hn_j1d
        have hx_val_lt : binWordVal x < 2 ^ a := by
          simp only [x, z, binWordVal_append, binWordVal_replicate_false, mul_zero, zero_add,
            binWordVal_paddedBinWord]; exact Nat.mod_lt _ (by positivity)
        have hw_true : true ∈ w := by
          by_contra hnt_w; have hw_rep := not_mem_true_iff_eq_replicate_false.mp hnt_w
          have hwx_eq : binWordVal (w ++ x) = binWordVal x := by
            rw [binWordVal_append, hw_rep, binWordVal_replicate_false, mul_zero, zero_add]
          omega
        rw [hn_jd, hn_j1d, patternCount_binWordVal_append_of_not_mem_true hv hw_len htrue hw_true x,
          patternCount_binWordVal_append_of_not_mem_true hv hw_len htrue hw_true y]
        exact hw_par
      · simp only [hn_jd, hn_j1d, patternCount_def, htrue, ↓reduceIte,
          binExpansion_two_pow_mul_add (Nat.pos_of_ne_zero hQ) hwx_lt,
          binExpansion_two_pow_mul_add (Nat.pos_of_ne_zero hQ) hwy_lt, hpad_wx, hpad_wy]
        rw [(List.append_assoc (binExpansion Q) w x).symm,
          (List.append_assoc (binExpansion Q) w y).symm,
          wordOccurrenceCount_append_mid_of_length_eq hv hw_len (binExpansion Q) x,
          wordOccurrenceCount_append_mid_of_length_eq hv hw_len (binExpansion Q) y]; omega
/-- Supremum a priori bound $A_v(d) \le 2^{\ell(d) + |v| - \nu_2(d) - 1}$ for every pattern `v` of
length `2 ≤ v.length` and every integer `1 ≤ d`. -/
theorem patternProgLen_le_two_pow_binLength_add_length {v : List Bool} {d : ℕ}
    (hv : 2 ≤ v.length) (hd : 1 ≤ d) :
    patternProgLen v d ≤ (2 ^ (binLength d + v.length - padicValNat 2 d - 1) : ℕ∞) := by
  rw [patternProgLen_def, monoProgLen_le_iff]; intro n; rw [← patternProgLenFrom_def]
  exact patternProgLenFrom_le_two_pow_binLength_add_length hv hd
/-- Pointwise dyadic $2$-adic upper bound $A_v(n, d) \le 2^{k + |v| - \nu_2(d) - 1}$ for every
pattern `v` with `2 ≤ v.length`, exponent `1 ≤ k`, start `n`, and step `1 ≤ d < 2 ^ k`. -/
theorem patternProgLenFrom_le_general_bound {v : List Bool} {k n d : ℕ} (hv : 2 ≤ v.length)
    (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd2 : d < 2 ^ k) :
    patternProgLenFrom v n d ≤ (2 ^ (k + v.length - padicValNat 2 d - 1) : ℕ∞) := by
  induction k, hk using Nat.le_induction with
  | base =>
    obtain rfl : d = 1 := by omega
    simpa using patternProgLenFrom_le_two_pow_binLength_add_length (n := n) hv le_rfl
  | succ k hk ih =>
    rcases lt_or_ge d (2 ^ k) with hlt | hge
    · exact (ih hlt).trans (by norm_cast; exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    · have hbl : binLength d = k + 1 := binLength_eq_of_Ico_two_pow hge hd2
      simpa [hbl] using patternProgLenFrom_le_two_pow_binLength_add_length (n := n) hv hd1
/-- Dyadic $2$-adic upper bound $A_v(d) \le 2^{k + |v| - \nu_2(d) - 1}$ for every pattern `v` with
`2 ≤ v.length`, exponent `1 ≤ k`, and common difference `1 ≤ d < 2 ^ k`. -/
theorem patternProgLen_le_general_bound {v : List Bool} {k d : ℕ} (hv : 2 ≤ v.length)
    (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd2 : d < 2 ^ k) :
    patternProgLen v d ≤ (2 ^ (k + v.length - padicValNat 2 d - 1) : ℕ∞) := by
  rw [patternProgLen_def, monoProgLen_le_iff]; intro n; rw [← patternProgLenFrom_def]
  exact patternProgLenFrom_le_general_bound hv hk hd1 hd2
/-- Weighted `Finset.sup` form $\max_{1 \le d < 2^k} 2^{\nu_2(d)} A_v(d) \le 2^{k + |v| - 1}$ for
`2 ≤ v.length` and `1 ≤ k`. -/
theorem sup_two_pow_padicValNat_mul_patternProgLen_Ico_le {v : List Bool} {k : ℕ}
    (hv : 2 ≤ v.length) (hk : 1 ≤ k) :
    (Finset.Ico 1 (2 ^ k)).sup (fun d ↦ (2 ^ padicValNat 2 d : ℕ∞) * patternProgLen v d) ≤
      (2 ^ (k + v.length - 1) : ℕ∞) := by
  refine Finset.sup_le fun d hd ↦ ?_; rw [Finset.mem_Ico] at hd
  obtain ⟨ha_lt, _⟩ := padicValNat_two_lt_of_lt_two_pow hd.1 hd.2
  calc (2 ^ padicValNat 2 d : ℕ∞) * patternProgLen v d
      ≤ (2 ^ padicValNat 2 d : ℕ∞) * (2 ^ (k + v.length - padicValNat 2 d - 1) : ℕ∞) := by
        gcongr; exact patternProgLen_le_general_bound hv hk hd.1 hd.2
    _ = (2 ^ (k + v.length - 1) : ℕ∞) := by norm_cast; rw [← pow_add]; congr 1; omega
/-- Unweighted `Finset.sup` bound $\max_{1 \le d < 2^k} A_v(d) \le 2^{k + |v| - 1}$ for
`2 ≤ v.length` and `1 ≤ k`. -/
theorem sup_patternProgLen_Ico_le_general_bound {v : List Bool} {k : ℕ} (hv : 2 ≤ v.length)
    (hk : 1 ≤ k) :
    (Finset.Ico 1 (2 ^ k)).sup (patternProgLen v) ≤ (2 ^ (k + v.length - 1) : ℕ∞) := by
  refine Finset.sup_le fun d hd ↦ ?_; rw [Finset.mem_Ico] at hd
  exact (patternProgLen_le_general_bound hv hk hd.1 hd.2).trans
    (by norm_cast; exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
/-- Denominator-cleared linear upper bound $2^{\nu_2(d)} A_v(d) \le 2^{|v|} d$ in `ℕ∞` for every
pattern `v` with `2 ≤ v.length` and every `1 ≤ d`. -/
theorem two_pow_padicValNat_mul_patternProgLen_le {v : List Bool} {d : ℕ} (hv : 2 ≤ v.length)
    (hd : 1 ≤ d) :
    2 ^ padicValNat 2 d * patternProgLen v d ≤ (2 ^ v.length * d : ℕ∞) := by
  obtain ⟨_, hd_eq⟩ := two_pow_padicValNat_mul_odd (show d ≠ 0 by omega)
  set a := padicValNat 2 d; set d' := d.divMaxPow 2
  have hd'_pos : 0 < d' := by by_contra! h0; rw [show d' = 0 by omega, mul_zero] at hd_eq; omega
  have hbl_d : binLength d = binLength d' + a := by
    rw [← hd_eq]; exact binLength_two_pow_mul_of_pos hd'_pos
  have hpow_d' : 2 ^ (binLength d' - 1) ≤ d' := two_pow_pred_le_of_pos hd'_pos
  have hbl_pos : 1 ≤ binLength d' := binLength_pos_iff.mpr hd'_pos
  have hexp : a + (binLength d + v.length - a - 1) = a + (v.length + (binLength d' - 1)) := by omega
  calc (2 ^ a : ℕ∞) * patternProgLen v d
      ≤ (2 ^ a : ℕ∞) * (2 ^ (binLength d + v.length - a - 1) : ℕ∞) := by
        gcongr; exact patternProgLen_le_two_pow_binLength_add_length hv hd
    _ = ((2 ^ a * (2 ^ v.length * 2 ^ (binLength d' - 1)) : ℕ) : ℕ∞) := by
        norm_cast; rw [← pow_add, ← pow_add, ← pow_add, hexp]
    _ ≤ ((2 ^ a * (2 ^ v.length * d') : ℕ) : ℕ∞) := by
        norm_cast; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow_d')
    _ = (2 ^ v.length * d : ℕ∞) := by
        have hmul : 2 ^ a * (2 ^ v.length * d') = 2 ^ v.length * d := by
          calc 2 ^ a * (2 ^ v.length * d') = 2 ^ v.length * (2 ^ a * d') := by ring
            _ = 2 ^ v.length * d := by rw [hd_eq]
        rw [hmul]; norm_cast
/-- Linear $2$-adic upper bound $A_v(0, d) \le A_v(d) \le 2^{|v| - \nu_2(d)} d$ in `ℝ≥0∞` (with
signed integer exponent) for every pattern `v` of length `2 ≤ v.length` and every `1 ≤ d`. -/
theorem patternProgLen_le_two_zpow_mul {v : List Bool} {d : ℕ} (hv : 2 ≤ v.length) (hd : 1 ≤ d) :
    ENat.toENNReal (patternProgLenFrom v 0 d) ≤ ENat.toENNReal (patternProgLen v d) ∧
      ENat.toENNReal (patternProgLen v d) ≤
        (2 : ℝ≥0∞) ^ ((v.length : ℤ) - (padicValNat 2 d : ℤ)) * (d : ℝ≥0∞) := by
  refine ⟨ENat.toENNReal_mono (by
    rw [patternProgLenFrom_def, patternProgLen_def]; exact monoProgLenFrom_le_monoProgLen _ 0 d),
    ?_⟩
  have hclear := ENat.toENNReal_mono (two_pow_padicValNat_mul_patternProgLen_le hv hd)
  simp only [ENat.toENNReal_mul, ENat.toENNReal_pow, ENat.toENNReal_ofNat,
    ENat.toENNReal_coe] at hclear
  set a := padicValNat 2 d
  have hpow_ne0 : ((2 : ℝ≥0∞) ^ a) ≠ 0 := pow_ne_zero a (by norm_num)
  have hpow_top : ((2 : ℝ≥0∞) ^ a) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have hmul : ((2 : ℝ≥0∞) ^ a)⁻¹ * (((2 : ℝ≥0∞) ^ a) * ENat.toENNReal (patternProgLen v d)) ≤
      ((2 : ℝ≥0∞) ^ a)⁻¹ * ((2 : ℝ≥0∞) ^ v.length * (d : ℝ≥0∞)) := by gcongr
  rw [← mul_assoc, ENNReal.inv_mul_cancel hpow_ne0 hpow_top, one_mul] at hmul
  refine hmul.trans_eq ?_
  rw [sub_eq_add_neg, ENNReal.zpow_add (by norm_num) (by norm_num), zpow_natCast,
    ENNReal.zpow_neg, zpow_natCast]; ring

/-! ### 3. The Single-Zero Pattern $v = 0$ and Global Finiteness -/

private lemma four_le_two_pow {k : ℕ} (hk : 2 ≤ k) : 4 ≤ 2 ^ k :=
  (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right Nat.zero_lt_two hk)
private lemma thueMorse_two : TauCeti.thueMorse 2 = true := by
  rw [show (2 : ℕ) = 2 * 1 from rfl, thueMorse_two_mul, thueMorse_one]
private lemma thueMorse_two_pow_sub_two {k : ℕ} (hk : 2 ≤ k) :
    TauCeti.thueMorse (2 ^ k - 2) = !decide (k % 2 = 1) := by
  have := four_le_two_pow hk
  rw [show 2 ^ k - 2 = 2 ^ k - 1 - 1 by omega, thueMorse_two_pow_sub_one_sub (by omega),
    thueMorse_one]; cases decide (k % 2 = 1) <;> rfl
private lemma thueMorse_two_pow_sub_three {k : ℕ} (hk : 2 ≤ k) :
    TauCeti.thueMorse (2 ^ k - 3) = !decide (k % 2 = 1) := by
  have := four_le_two_pow hk
  rw [show 2 ^ k - 3 = 2 ^ k - 1 - 2 by omega, thueMorse_two_pow_sub_one_sub (by omega),
    thueMorse_two]; cases decide (k % 2 = 1) <;> rfl
private lemma patternWord_singleton_false_eq_bne_binLength (n : ℕ) :
    patternWord [false] n = bne (decide (binLength n % 2 = 1)) (TauCeti.thueMorse n) := by
  have hmod : binLength n % 2 = (patternCount [false] n % 2 + patternCount [true] n % 2) % 2 := by
    rw [← patternCount_singleton_false_add_singleton_true n, Nat.add_mod]
  rw [← patternWord_singleton_true, patternWord_def, patternWord_def, hmod]
  rcases Nat.mod_two_eq_zero_or_one (patternCount [false] n) with h0 | h0 <;>
    rcases Nat.mod_two_eq_zero_or_one (patternCount [true] n) with h1 | h1 <;>
    rw [h0, h1] <;> decide
private lemma patternWord_singleton_false_two_mul_of_pos {n : ℕ} (hn : 0 < n) :
    patternWord [false] (2 * n) = !patternWord [false] n := by
  rw [patternWord_singleton_false_eq_bne_binLength, patternWord_singleton_false_eq_bne_binLength,
    binLength_two_mul_of_pos hn, thueMorse_two_mul]
  rcases Nat.mod_two_eq_zero_or_one (binLength n) with hm | hm <;>
    cases TauCeti.thueMorse n <;> simp [Nat.add_mod, hm]
private lemma patternWord_singleton_false_two_mul_add_one (n : ℕ) :
    patternWord [false] (2 * n + 1) = patternWord [false] n := by
  rw [patternWord_singleton_false_eq_bne_binLength, patternWord_singleton_false_eq_bne_binLength,
    binLength_two_mul_add_one, thueMorse_two_mul_add_one]
  rcases Nat.mod_two_eq_zero_or_one (binLength n) with hm | hm <;>
    cases TauCeti.thueMorse n <;> simp [Nat.add_mod, hm]
private lemma patternWord_singleton_false_two_pow_mul_of_pos (a : ℕ) {q : ℕ} (hq : 0 < q) :
    patternWord [false] (2 ^ a * q) = bne (decide (a % 2 = 1)) (patternWord [false] q) := by
  rw [patternWord_singleton_false_eq_bne_binLength, patternWord_singleton_false_eq_bne_binLength,
    binLength_two_pow_mul_of_pos hq, thueMorse_two_pow_mul]
  rcases Nat.mod_two_eq_zero_or_one (binLength q) with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one a with h2 | h2 <;>
    cases TauCeti.thueMorse q <;> simp [Nat.add_mod, h1, h2]
private lemma patternWord_singleton_false_two_pow_mul_add {k m r : ℕ} (hm : 0 < m)
    (hr : r < 2 ^ k) : patternWord [false] (2 ^ k * m + r) =
      bne (patternWord [false] m) (bne (decide (k % 2 = 1)) (TauCeti.thueMorse r)) := by
  have hbl : binLength (2 ^ k * m + r) = binLength m + k := by
    rw [binLength_def, binExpansion_two_pow_mul_add hm hr, List.length_append,
      length_binExpansion, length_paddedBinWord]
  rw [patternWord_singleton_false_eq_bne_binLength, patternWord_singleton_false_eq_bne_binLength,
    hbl, thueMorse_two_pow_mul_add hr]
  rcases Nat.mod_two_eq_zero_or_one (binLength m) with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one k with h2 | h2 <;>
    cases TauCeti.thueMorse m <;> cases TauCeti.thueMorse r <;> simp [Nat.add_mod, h1, h2]
private lemma patternWord_singleton_false_two_pow_add {l m : ℕ} (hm : m < 2 ^ l) :
    patternWord [false] (2 ^ l + m) = bne (decide (l % 2 = 1)) (TauCeti.thueMorse m) := by
  have h1 : patternWord [false] 1 = false := by
    rw [patternWord_singleton_false_eq_bne_binLength, binLength_one, thueMorse_one]; rfl
  simpa [h1] using patternWord_singleton_false_two_pow_mul_add (k := l) (m := 1) Nat.zero_lt_one hm
private def zeroParityAux : ℕ → ℕ → Bool
  | 0, _ | _ + 1, 0 | _ + 1, 1 => false
  | fuel + 1, k + 2 =>
    if (k + 2) % 2 = 0 then !zeroParityAux fuel ((k + 2) / 2) else zeroParityAux fuel ((k + 2) / 2)
private def zeroParity (n : ℕ) : Bool := zeroParityAux n n
private lemma zeroParityAux_eq (fuel n : ℕ) (h : n ≤ fuel) :
    patternWord [false] n = zeroParityAux fuel n := by
  induction fuel generalizing n with
  | zero => obtain rfl : n = 0 := by omega
            exact patternWord_zero (v := [false]) (by decide)
  | succ fuel ih =>
    rcases lt_or_ge n 2 with hlt | hge
    · interval_cases n
      · exact patternWord_zero (v := [false]) (by decide)
      · rw [patternWord_singleton_false_eq_bne_binLength, binLength_one, thueMorse_one,
          zeroParityAux]; decide
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      have hdiv := Nat.div_add_mod (k + 2) 2; have hq_le : (k + 2) / 2 ≤ fuel := by omega
      rw [zeroParityAux]; rcases Nat.mod_two_eq_zero_or_one (k + 2) with hm | hm
      · conv_lhs => rw [show k + 2 = 2 * ((k + 2) / 2) by omega,
          patternWord_singleton_false_two_mul_of_pos (by omega), ih _ hq_le]
        simp [hm]
      · conv_lhs => rw [show k + 2 = 2 * ((k + 2) / 2) + 1 by omega,
          patternWord_singleton_false_two_mul_add_one, ih _ hq_le]
        simp [hm]
private lemma patternWord_singleton_false_eq_zeroParity (n : ℕ) :
    patternWord [false] n = zeroParity n := zeroParityAux_eq n n le_rfl
/-- At `n = 5` and `d = 9`, the monochromatic progression in `patternWord [false]` ($v = 0$) has
exact length $A_0(5, 9) = 11$. -/
theorem patternProgLenFrom_singleton_false_five_nine :
    patternProgLenFrom [false] 5 9 = 11 := by
  rw [patternProgLenFrom_def, funext patternWord_singleton_false_eq_zeroParity,
    show (11 : ℕ∞) = ((11 : ℕ) : ℕ∞) from rfl, monoProgLenFrom_eq_natCast_iff (by decide)]
  decide
/-- Counterexample to $A_0(d) = A_{\mathbf{t}}(d)$ at $d = 9$: $A_0(9) \ge 11$ while
$A_1(9) = 10$. -/
theorem patternProgLen_singleton_false_nine_ne_singleton_true :
    patternProgLen [false] 9 ≠ patternProgLen [true] 9 := by
  intro heq
  have hle : (11 : ℕ∞) ≤ patternProgLen [false] 9 := by
    rw [← patternProgLenFrom_singleton_false_five_nine, patternProgLenFrom_def, patternProgLen_def]
    exact monoProgLenFrom_le_monoProgLen _ 5 9
  rw [heq, patternProgLen_singleton_true_nine] at hle; norm_cast at hle
private lemma le_two_pow_succ_binLength_sub_two {d : ℕ} (hd : 1 ≤ d) :
    d ≤ 2 ^ (binLength d + 1) - 2 := by
  have h2pow : 2 ≤ 2 ^ binLength d :=
    (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right Nat.zero_lt_two (binLength_pos_iff.mpr hd))
  have hd_lt := lt_two_pow_binLength d; rw [pow_succ']; omega
private lemma patternProgLen_singleton_true_ne_top {d : ℕ} (hd : 1 ≤ d) :
    patternProgLen [true] d ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top (2 ^ (binLength d + 1)))
    (patternProgLen_singleton_true_le_two_pow (Nat.le_add_left 1 _) hd
      (le_two_pow_succ_binLength_sub_two hd))
/-- For every positive integer `1 ≤ d`, $A_{\mathbf{t}}(d) \le A_0(d)$
(`patternProgLen [true] d ≤ patternProgLen [false] d`). -/
theorem patternProgLen_singleton_true_le_singleton_false {d : ℕ} (hd : 1 ≤ d) :
    patternProgLen [true] d ≤ patternProgLen [false] d := by
  cases hL : patternProgLen [true] d with
  | top => exact absurd hL (patternProgLen_singleton_true_ne_top hd)
  | coe L =>
    obtain ⟨n, hn⟩ := natCast_le_monoProgLen_iff.mp
      (by rw [← patternProgLen_singleton_true, hL] : (L : ℕ∞) ≤ monoProgLen TauCeti.thueMorse d)
    have hall := natCast_le_monoProgLenFrom_iff.mp hn; set l := binLength (n + L * d)
    have hlt_top : n + L * d < 2 ^ l := lt_two_pow_binLength (n + L * d)
    rw [patternProgLen_def, natCast_le_monoProgLen_iff]
    refine ⟨2 ^ l + n, natCast_le_monoProgLenFrom_iff.mpr fun i hi ↦ ?_⟩
    have hi_le : n + i * d ≤ n + L * d := Nat.add_le_add_left (Nat.mul_le_mul_right d hi.le) n
    rw [show 2 ^ l + n + i * d = 2 ^ l + (n + i * d) by ring,
      patternWord_singleton_false_two_pow_add (lt_of_le_of_lt hi_le hlt_top),
      patternWord_singleton_false_two_pow_add (lt_of_le_of_lt (Nat.le_add_right _ _) hlt_top),
      hall i hi]
/-- Doubling invariance $A_0(2d) = A_0(d)$ for all $d \ge 1$. -/
theorem patternProgLen_singleton_false_two_mul {d : ℕ} (hd : 1 ≤ d) :
    patternProgLen [false] (2 * d) = patternProgLen [false] d := by
  have hodds : ∀ q : ℕ,
      patternProgLenFrom [false] (2 * q + 1) (2 * d) = patternProgLenFrom [false] q d := fun q ↦ by
    rw [patternProgLenFrom_def, patternProgLenFrom_def, monoProgLenFrom_def, monoProgLenFrom_def]
    congr 2; ext l; simp only [Set.mem_ofPred_eq]
    rw [show 2 * q + 1 + l * (2 * d) = 2 * (q + l * d) + 1 by ring,
      patternWord_singleton_false_two_mul_add_one, patternWord_singleton_false_two_mul_add_one]
  refine le_antisymm ?_ ?_
  · rw [patternProgLen_def, monoProgLen_le_iff]; intro n; rw [← patternProgLenFrom_def]
    rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rcases eq_or_ne q 0 with rfl | hq0
      · have h0_le : patternProgLenFrom [false] 0 (2 * d) ≤ 2 := by
          simpa using patternProgLenFrom_replicate_false_zero_le (i := 1) le_rfl (by omega)
        have h2_le : (2 : ℕ∞) ≤ patternProgLen [true] d := by
          rw [patternProgLen_singleton_true, show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl,
            natCast_le_monoProgLen_iff]
          refine ⟨d, natCast_le_monoProgLenFrom_iff.mpr fun i hi ↦ ?_⟩
          interval_cases i <;> [simp; rw [one_mul, ← two_mul, thueMorse_two_mul]]
        exact h0_le.trans (h2_le.trans (patternProgLen_singleton_true_le_singleton_false hd))
      · have hevens : patternProgLenFrom [false] (q + q) (2 * d) =
            patternProgLenFrom [false] q d := by
          rw [patternProgLenFrom_def, patternProgLenFrom_def, monoProgLenFrom_def,
            monoProgLenFrom_def]; congr 2; ext l; simp only [Set.mem_ofPred_eq]
          rw [show q + q + l * (2 * d) = 2 * (q + l * d) by ring, show q + q = 2 * q by ring,
            patternWord_singleton_false_two_mul_of_pos (Nat.pos_of_ne_zero (by omega)),
            patternWord_singleton_false_two_mul_of_pos (Nat.pos_of_ne_zero hq0)]
          cases patternWord [false] (q + l * d) <;> cases patternWord [false] q <;> simp
        rw [hevens, patternProgLenFrom_def, patternProgLen_def]
        exact monoProgLenFrom_le_monoProgLen _ q d
    · rw [hodds q, patternProgLenFrom_def, patternProgLen_def]
      exact monoProgLenFrom_le_monoProgLen _ q d
  · rw [patternProgLen_def, monoProgLen_le_iff]; intro q; rw [← patternProgLenFrom_def, ← hodds q,
      patternProgLenFrom_def, patternProgLen_def]
    exact monoProgLenFrom_le_monoProgLen _ (2 * q + 1) (2 * d)
/-- Scaling the common difference by $2^j$ preserves $A_0(2^j d) = A_0(d)$ for all $d \ge 1$. -/
theorem patternProgLen_singleton_false_two_pow_mul (j : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    patternProgLen [false] (2 ^ j * d) = patternProgLen [false] d := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hpos : 1 ≤ 2 ^ j * d := Nat.mul_pos (by positivity) hd
    rw [pow_succ', mul_assoc, patternProgLen_singleton_false_two_mul hpos, ih]
private lemma forall_patternWord_false_eq_of_lt {n d L : ℕ}
    (hgt : ((L : ℕ) : ℕ∞) < patternProgLenFrom [false] n d) :
    ∀ i < L + 1, patternWord [false] (n + i * d) = patternWord [false] n := by
  rw [patternProgLenFrom_def] at hgt; refine natCast_le_monoProgLenFrom_iff.mp ?_
  cases h : monoProgLenFrom (patternWord [false]) n d with
  | top => simp
  | coe u => rw [h] at hgt; exact_mod_cast hgt
private lemma dvd_pred_of_forall_bne_patternWord_false_eq {k M : ℕ} (hk : 1 ≤ k) (hM : 0 < M)
    (hlow : ∀ i < 2 ^ k, bne (patternWord [false] (M + i)) (TauCeti.thueMorse i) =
      patternWord [false] M) : 2 ^ (k - 1) ∣ M := by
  by_contra hndvd; obtain ⟨⟨r, hqr⟩, hMeq⟩ := two_pow_padicValNat_mul_odd hM.ne'
  set a := padicValNat 2 M
  have hab : a + 1 ≤ k - 1 := by
    by_contra! hlt
    exact hndvd ((Nat.pow_dvd_pow 2 (Nat.le_of_lt_succ hlt)).trans ⟨M.divMaxPow 2, hMeq.symm⟩)
  have h1 := hlow (2 ^ a) (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
  have h2 := hlow (2 ^ (a + 1)) (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
  rw [← hMeq, hqr, show 2 ^ a * (2 * r + 1) + 2 ^ a = 2 ^ a * (2 * (r + 1)) by ring,
    patternWord_singleton_false_two_pow_mul_of_pos a (by positivity),
    patternWord_singleton_false_two_mul_of_pos (by positivity), thueMorse_two_pow] at h1
  rw [← hMeq, hqr,
    show 2 ^ a * (2 * r + 1) + 2 ^ (a + 1) = 2 ^ a * (2 * (r + 1) + 1) by rw [pow_succ]; ring,
    patternWord_singleton_false_two_pow_mul_of_pos a (by positivity),
    patternWord_singleton_false_two_mul_add_one, thueMorse_two_pow] at h2
  cases decide (a % 2 = 1) <;> cases patternWord [false] (r + 1) <;>
    cases patternWord [false] (2 ^ a * (2 * r + 1)) <;> simp_all
private lemma patternProgLenFrom_anchor_singleton_false_two_pow_sub_one_le {k : ℕ} (hk : 2 ≤ k)
    (heven : Even k) (M : ℕ) :
    patternProgLenFrom [false] (2 ^ k * M + (2 ^ k - 1)) (2 ^ k - 1) ≤ (2 ^ k + 2 : ℕ∞) := by
  have hpow4 := four_le_two_pow hk
  rcases eq_or_ne M 0 with rfl | hM0
  · rw [mul_zero, zero_add, patternProgLenFrom_def]
    refine (monoProgLenFrom_le_natCast_iff (L := 1)).mpr ⟨1, le_rfl, le_rfl, ?_⟩ |>.trans
      (by norm_cast; omega)
    rw [one_mul, ← two_mul, patternWord_singleton_false_two_mul_of_pos (by omega)]
    cases patternWord [false] (2 ^ k - 1) <;> decide
  · by_contra! hgt
    have hall := forall_patternWord_false_eq_of_lt (L := 2 ^ k + 2) (by exact_mod_cast hgt)
    have hM_pos : 0 < M := Nat.pos_of_ne_zero hM0
    have heven_mod : k % 2 = 0 := Nat.even_iff.mp heven
    set d := 2 ^ k - 1; set N := 2 ^ k * M + d
    have hN0 : patternWord [false] N = patternWord [false] M := by
      rw [show N = 2 ^ k * M + (2 ^ k - 1) from rfl,
        patternWord_singleton_false_two_pow_mul_add hM_pos (by omega),
        thueMorse_two_pow_sub_one, heven_mod]; cases patternWord [false] M <;> rfl
    have hlow : ∀ i < 2 ^ k, bne (patternWord [false] (M + i)) (TauCeti.thueMorse i) =
        patternWord [false] M := fun i hi ↦ by
      have hstep := hall i (by omega)
      rw [show N + i * d = 2 ^ k * (M + i) + (2 ^ k - 1 - i) by
          simp only [N, d]; zify [show 1 ≤ 2 ^ k by omega, show i ≤ 2 ^ k - 1 by omega]; ring,
        patternWord_singleton_false_two_pow_mul_add (by omega) (by omega),
        thueMorse_two_pow_sub_one_sub hi, heven_mod, hN0] at hstep; simpa using hstep
    have h2k_split : 2 ^ k = 2 * 2 ^ (k - 1) := by cases k <;> [omega; simp [pow_succ']]
    have hstep1 : (!patternWord [false] (M + 2 ^ k)) = patternWord [false] M := by
      have h := hall (2 ^ k + 1) (by omega)
      rw [show N + (2 ^ k + 1) * d = 2 ^ k * (M + 2 ^ k) + (2 ^ k - 2) by
          simp only [N, d]; zify [show 1 ≤ 2 ^ k by omega, show 2 ≤ 2 ^ k by omega]; ring,
        patternWord_singleton_false_two_pow_mul_add (by omega) (by omega),
        thueMorse_two_pow_sub_two hk, heven_mod, hN0] at h; simpa using h
    obtain ⟨q, hMq⟩ := dvd_pred_of_forall_bne_patternWord_false_eq (by omega) hM_pos hlow
    have hq_pos : 0 < q := by by_contra! h0; rw [show q = 0 by omega, mul_zero] at hMq; omega
    have hodd_k1 : (k - 1) % 2 = 1 := by omega
    rcases Nat.even_or_odd q with ⟨J, rfl⟩ | ⟨r, rfl⟩
    · have hJ_pos : 0 < J := by omega
      have hM_eq : M = 2 ^ k * J := by rw [hMq]; linear_combination J * h2k_split.symm
      have hstep2 := hall (2 ^ k + 2) (by omega)
      rw [show N + (2 ^ k + 2) * d = 2 ^ k * (2 ^ k * (J + 1) + 1) + (2 ^ k - 3) by
          simp only [N, d]; rw [hM_eq]; zify [show 1 ≤ 2 ^ k by omega, show 3 ≤ 2 ^ k by omega]
          ring,
        patternWord_singleton_false_two_pow_mul_add (by positivity) (by omega),
        patternWord_singleton_false_two_pow_mul_add (by positivity) (by omega),
        thueMorse_one, thueMorse_two_pow_sub_three hk, heven_mod, hN0, hM_eq,
        patternWord_singleton_false_two_pow_mul_of_pos k hJ_pos, heven_mod] at hstep2
      rw [hM_eq, show 2 ^ k * J + 2 ^ k = 2 ^ k * (J + 1) by ring,
        patternWord_singleton_false_two_pow_mul_of_pos k (by positivity),
        patternWord_singleton_false_two_pow_mul_of_pos k hJ_pos, heven_mod] at hstep1
      cases patternWord [false] (J + 1) <;> cases patternWord [false] J <;> simp_all
    · have hhalf := hlow (2 ^ (k - 1)) (Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
      rw [hMq, show 2 ^ (k - 1) * (2 * r + 1) + 2 ^ (k - 1) = 2 ^ (k - 1) * (2 * (r + 1)) by ring,
        patternWord_singleton_false_two_pow_mul_of_pos (k - 1) (by positivity),
        patternWord_singleton_false_two_mul_of_pos (by positivity), thueMorse_two_pow,
        hodd_k1] at hhalf
      rw [hMq, show 2 ^ (k - 1) * (2 * r + 1) + 2 ^ k = 2 ^ (k - 1) * (2 * (r + 1) + 1) by
          linear_combination h2k_split,
        patternWord_singleton_false_two_pow_mul_of_pos (k - 1) (by positivity),
        patternWord_singleton_false_two_mul_add_one, hodd_k1] at hstep1
      cases patternWord [false] (r + 1) <;>
        cases patternWord [false] (2 ^ (k - 1) * (2 * r + 1)) <;> simp_all
private lemma patternProgLen_singleton_false_two_pow_sub_one_le_of_even {k : ℕ} (hk : 2 ≤ k)
    (heven : Even k) : patternProgLen [false] (2 ^ k - 1) ≤ (2 ^ k + 4 : ℕ∞) := by
  rw [patternProgLen_def, monoProgLen_le_iff]; intro n; rw [← patternProgLenFrom_def]
  have hpow4 := four_le_two_pow hk; have heven_mod : k % 2 = 0 := Nat.even_iff.mp heven
  set d := 2 ^ k - 1
  obtain ⟨m, l, hl_lt, hn_eq⟩ : ∃ m l, l < 2 ^ k ∧ n = 2 ^ k * m + l :=
    ⟨n / 2 ^ k, n % 2 ^ k, Nat.mod_lt n (by positivity), (Nat.div_add_mod n (2 ^ k)).symm⟩
  rcases eq_or_lt_of_le ((Nat.lt_iff_le_pred (by positivity)).mp hl_lt) with hl_top | hl_le
  · rw [hn_eq, hl_top]
    exact (patternProgLenFrom_anchor_singleton_false_two_pow_sub_one_le hk heven m).trans
      (by norm_cast; omega)
  · rcases lt_or_ge l 2 with hl_small | hl2
    · have hshift : n + (l + 1) * d = 2 ^ k * (m + l) + (2 ^ k - 1) := by
        rw [hn_eq]; simp only [d]; zify [show 1 ≤ 2 ^ k by omega]; ring
      rw [patternProgLenFrom_def]
      calc monoProgLenFrom (patternWord [false]) n d
          ≤ ((l + 1 : ℕ) : ℕ∞) + monoProgLenFrom (patternWord [false]) (n + (l + 1) * d) d :=
            monoProgLenFrom_shift_le _ _ _ _
        _ ≤ ((l + 1 : ℕ) : ℕ∞) + (2 ^ k + 2 : ℕ∞) := by
            gcongr; rw [← patternProgLenFrom_def, hshift]
            exact patternProgLenFrom_anchor_singleton_false_two_pow_sub_one_le hk heven _
        _ ≤ (2 ^ k + 4 : ℕ∞) := by norm_cast; omega
    · by_cases hm0l2 : m = 0 ∧ l = 2
      · rw [show n = 2 by rw [hn_eq, hm0l2.1, hm0l2.2]; simp]
        rcases eq_or_lt_of_le hk with rfl | hk3
        · rw [patternProgLenFrom_def, funext patternWord_singleton_false_eq_zeroParity,
            show (2 ^ 2 + 4 : ℕ∞) = ((8 : ℕ) : ℕ∞) by norm_num, monoProgLenFrom_le_natCast_iff]
          exact ⟨8, by decide, le_rfl, by decide⟩
        · have hk4 : 4 ≤ k := by obtain ⟨t, rfl⟩ := heven; omega
          have hpow16 : 16 ≤ 2 ^ k :=
            (by decide : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right Nat.zero_lt_two hk4)
          rw [patternProgLenFrom_def,
            show (2 ^ k + 4 : ℕ∞) = ((2 ^ k + 4 : ℕ) : ℕ∞) by norm_cast,
            monoProgLenFrom_le_natCast_iff]
          refine ⟨7, by decide, by omega, ?_⟩
          have h7 : 2 + 7 * d = 2 ^ k * 6 + (2 ^ k - 1 - 4) := by simp only [d]; omega
          have hg6 : patternWord [false] 6 = true := by
            rw [patternWord_singleton_false_eq_zeroParity]; rfl
          have hg2 : patternWord [false] 2 = true := by
            rw [patternWord_singleton_false_eq_zeroParity]; rfl
          have ht4 : TauCeti.thueMorse 4 = true := by simpa using thueMorse_two_pow 2
          rw [h7, patternWord_singleton_false_two_pow_mul_add (by decide) (by omega),
            thueMorse_two_pow_sub_one_sub (by omega), heven_mod, hg6, hg2, ht4]; decide
      · by_contra! hgt
        have hall := forall_patternWord_false_eq_of_lt (L := 2 ^ k + 4) (by exact_mod_cast hgt)
        set M := m + l; have hM3 : 3 ≤ M := by omega
        have hb3 := hall (l - 2) (by omega); have hb2 := hall (l - 1) (by omega)
        have hf1 := hall (l + 2) (by omega); have hf2 := hall (l + 3) (by omega)
        rw [show n + (l - 2) * d = 2 ^ k * (M - 2) + 2 by
            rw [hn_eq]; simp only [M, d]
            zify [show 1 ≤ 2 ^ k by omega, hl2, show 2 ≤ m + l by omega]; ring,
          patternWord_singleton_false_two_pow_mul_add (by omega) (by omega),
          thueMorse_two, heven_mod] at hb3
        rw [show n + (l - 1) * d = 2 ^ k * (M - 1) + 1 by
            rw [hn_eq]; simp only [M, d]
            zify [show 1 ≤ 2 ^ k by omega, show 1 ≤ l by omega, show 1 ≤ m + l by omega]; ring,
          patternWord_singleton_false_two_pow_mul_add (by omega) (by omega),
          thueMorse_one, heven_mod] at hb2
        rw [show n + (l + 2) * d = 2 ^ k * (M + 1) + (2 ^ k - 2) by
            rw [hn_eq]; simp only [M, d]; zify [show 1 ≤ 2 ^ k by omega, show 2 ≤ 2 ^ k by omega]
            ring,
          patternWord_singleton_false_two_pow_mul_add (by omega) (by omega),
          thueMorse_two_pow_sub_two hk, heven_mod] at hf1
        rw [show n + (l + 3) * d = 2 ^ k * (M + 2) + (2 ^ k - 3) by
            rw [hn_eq]; simp only [M, d]; zify [show 1 ≤ 2 ^ k by omega, show 3 ≤ 2 ^ k by omega]
            ring,
          patternWord_singleton_false_two_pow_mul_add (by omega) (by omega),
          thueMorse_two_pow_sub_three hk, heven_mod] at hf2
        rcases Nat.even_or_odd M with ⟨r, hr⟩ | ⟨r, hrM⟩
        · rw [show M - 2 = 2 * (r - 1) by omega,
            patternWord_singleton_false_two_mul_of_pos (by omega)] at hb3
          rw [show M - 1 = 2 * (r - 1) + 1 by omega,
            patternWord_singleton_false_two_mul_add_one] at hb2
          cases patternWord [false] (r - 1) <;> cases patternWord [false] n <;> simp_all
        · rw [hrM, show 2 * r + 1 + 1 = 2 * (r + 1) by ring,
            patternWord_singleton_false_two_mul_of_pos (by positivity)] at hf1
          rw [hrM, show 2 * r + 1 + 2 = 2 * (r + 1) + 1 by ring,
            patternWord_singleton_false_two_mul_add_one] at hf2
          cases patternWord [false] (r + 1) <;> cases patternWord [false] n <;> simp_all
private lemma patternProgLen_singleton_false_two_pow_sub_one_le_of_odd {k : ℕ} (hodd : Odd k) :
    patternProgLen [false] (2 ^ k - 1) ≤ (2 ^ k : ℕ∞) := by
  have hk1 : 1 ≤ k := by obtain ⟨r, rfl⟩ := hodd; omega
  have hd_pos : 1 ≤ 2 ^ k - 1 := by have := Nat.one_lt_two_pow (n := k) (by omega); omega
  rw [show (2 ^ k : ℕ∞) = ((2 ^ k : ℕ) : ℕ∞) by norm_cast, patternProgLen_def, monoProgLen_le_iff]
  intro n; rw [← patternProgLenFrom_def]
  rcases eq_or_ne n 0 with rfl | hn0
  · exact (patternProgLenFrom_replicate_false_zero_le (i := 1) le_rfl hd_pos).trans
      (by norm_cast; exact Nat.pow_le_pow_right Nat.zero_lt_two hk1)
  · set d := 2 ^ k - 1
    obtain ⟨m, l, hl_lt, hn_eq⟩ : ∃ m l, l < 2 ^ k ∧ n = 2 ^ k * m + l :=
      ⟨n / 2 ^ k, n % 2 ^ k, Nat.mod_lt n (by positivity), (Nat.div_add_mod n (2 ^ k)).symm⟩
    have hml_pos : 0 < m + l := by
      by_contra! h0; have hm0 : m = 0 := by omega
      have hl0 : l = 0 := by omega
      rw [hm0, hl0, mul_zero, add_zero] at hn_eq; exact hn0 hn_eq
    have hodd_mod : k % 2 = 1 := Nat.odd_iff.mp hodd
    have step_l : n + l * d = 2 ^ k * (m + l) := by
      rw [hn_eq]; simp only [d]; zify [@Nat.one_le_two_pow k]; ring
    refine patternProgLenFrom_le_of_step_ne hl_lt ?_
    rw [show n + (l + 1) * d = (n + l * d) + d by ring, step_l,
      patternWord_singleton_false_two_pow_mul_add hml_pos (by omega),
      patternWord_singleton_false_two_pow_mul_of_pos k hml_pos,
      thueMorse_two_pow_sub_one, hodd_mod]
    cases patternWord [false] (m + l) <;> decide
/-- Exact formula for $A_0(2^k - 1)$ for all $k \ge 1$: $2^k + 4$ when $k$ is even and $2^k$ when
$k$ is odd. -/
theorem patternProgLen_singleton_false_two_pow_sub_one {k : ℕ} (hk : 1 ≤ k) :
    patternProgLen [false] (2 ^ k - 1) =
      if Even k then (2 ^ k + 4 : ℕ∞) else (2 ^ k : ℕ∞) := by
  have hd_pos : 1 ≤ 2 ^ k - 1 := by have := Nat.one_lt_two_pow (n := k) (by omega); omega
  refine le_antisymm ?_ (by
    rw [← patternProgLen_singleton_true_two_pow_sub_one hk]
    exact patternProgLen_singleton_true_le_singleton_false hd_pos)
  split_ifs with heven
  · have hk2 : 2 ≤ k := by rcases eq_or_lt_of_le hk with rfl | _ <;> [simp at heven; omega]
    exact patternProgLen_singleton_false_two_pow_sub_one_le_of_even hk2 heven
  · exact patternProgLen_singleton_false_two_pow_sub_one_le_of_odd (Nat.not_even_iff_odd.mp heven)
private lemma exists_residue_flip_of_odd_le_sub_three {m d : ℕ} (hm : 2 ≤ m) (hodd : Odd d)
    (hd : d ≤ 2 ^ m - 3) :
    ∃ r < 4, r + d < 2 ^ m ∧ TauCeti.thueMorse (r + d) ≠ TauCeti.thueMorse r := by
  have hpow4 := four_le_two_pow hm
  obtain ⟨hq_odd, hd1_eq⟩ := two_pow_padicValNat_mul_odd (show d + 1 ≠ 0 by omega)
  set b := padicValNat 2 (d + 1); set q := (d + 1).divMaxPow 2
  have hb1 : 1 ≤ b := by
    by_contra! hb0; rw [show b = 0 by omega, pow_zero, one_mul] at hd1_eq
    obtain ⟨u, rfl⟩ := hodd; obtain ⟨v, hv⟩ := hq_odd; omega
  rcases eq_or_lt_of_le hb1 with hb_one | hb2
  · obtain ⟨s, hqs⟩ := hq_odd
    have htd : TauCeti.thueMorse (1 + d) = TauCeti.thueMorse d := by
      have h1d : 1 + d = 2 * (2 * s + 1) := by
        have := hd1_eq; rw [← hb_one, pow_one] at this; omega
      rw [h1d, thueMorse_two_mul, thueMorse_two_mul_add_one, show d = 2 * (2 * s) + 1 by omega,
        thueMorse_two_mul_add_one, thueMorse_two_mul]
    cases hval : TauCeti.thueMorse d
    · exact ⟨1, by decide, by omega, by rw [htd, hval, thueMorse_one]; decide⟩
    · exact ⟨0, by decide, by omega, by rw [zero_add, hval, thueMorse_zero]; decide⟩
  · have h1_lt : 1 < 2 ^ b := Nat.one_lt_two_pow (by omega)
    have ht1 : TauCeti.thueMorse (1 + d) = TauCeti.thueMorse q := by
      rw [add_comm, ← hd1_eq, thueMorse_two_pow_mul]
    have ht2_step : TauCeti.thueMorse (2 + d) = !TauCeti.thueMorse q := by
      rw [show 2 + d = (d + 1) + 1 by omega, ← hd1_eq, thueMorse_two_pow_mul_add h1_lt,
        thueMorse_one]; cases TauCeti.thueMorse q <;> rfl
    cases hq_val : TauCeti.thueMorse q
    · exact ⟨1, by decide, by omega, by rw [ht1, hq_val, thueMorse_one]; decide⟩
    · exact ⟨2, by decide, by omega, by rw [ht2_step, hq_val, thueMorse_two]; decide⟩
private lemma patternProgLenFrom_singleton_false_le_eight_of_lt_four {n d : ℕ} (hd : 1 ≤ d)
    (hn : n < 4) : patternProgLenFrom [false] n d ≤ 8 := by
  have h8 : patternWord [false] (n + 8 * d) = !patternWord [false] (n + 4 * d) := by
    rw [show n + 8 * d = 2 ^ 3 * d + n by ring, show n + 4 * d = 2 ^ 2 * d + n by ring,
      patternWord_singleton_false_two_pow_mul_add hd (by omega),
      patternWord_singleton_false_two_pow_mul_add hd hn]
    cases patternWord [false] d <;> cases TauCeti.thueMorse n <;> rfl
  rw [patternProgLenFrom_def, show (8 : ℕ∞) = ((8 : ℕ) : ℕ∞) from rfl,
    monoProgLenFrom_le_natCast_iff]
  by_cases hsame : patternWord [false] (n + 4 * d) = patternWord [false] n
  · refine ⟨8, by decide, le_rfl, ?_⟩
    rw [h8, ← hsame]; cases patternWord [false] (n + 4 * d) <;> decide
  · exact ⟨4, by decide, by decide, hsame⟩
/-- Pointwise dyadic bound $A_0(d) \le 2^k$ for all $k \ge 1$ and $1 \le d \le 2^k - 2$. -/
theorem patternProgLen_singleton_false_le_two_pow {k d : ℕ} (hk : 1 ≤ k) (hd1 : 1 ≤ d)
    (hd2 : d ≤ 2 ^ k - 2) : patternProgLen [false] d ≤ (2 ^ k : ℕ∞) := by
  induction k, hk using Nat.le_induction generalizing d with
  | base => omega
  | succ k hk ih =>
    rcases Nat.even_or_odd d with ⟨d', rfl⟩ | hodd
    · rw [show d' + d' = 2 * d' by ring, patternProgLen_singleton_false_two_mul (by omega)]
      have hd'_le : d' ≤ 2 ^ k - 1 := by rw [pow_succ'] at hd2; omega
      rcases eq_or_lt_of_le hd'_le with rfl | hd'_lt
      · rw [patternProgLen_singleton_false_two_pow_sub_one hk]; split_ifs with heven
        · have hk2 : 2 ≤ k := by rcases eq_or_lt_of_le hk with rfl | _ <;> [simp at heven; omega]
          have := four_le_two_pow hk2; rw [pow_succ']; norm_cast; omega
        · rw [pow_succ']; norm_cast; omega
      · exact (ih (by omega) (by omega)).trans (by rw [pow_succ']; norm_cast; omega)
    · rcases eq_or_lt_of_le hk with rfl | hk2
      · obtain ⟨u, rfl⟩ := hodd; norm_num at hd2; obtain rfl : u = 0 := by omega
        have h1 := patternProgLen_singleton_false_two_pow_sub_one (k := 1) le_rfl
        norm_num at h1 ⊢; rw [h1]; norm_num
      · have hpow8 : 8 ≤ 2 ^ (k + 1) :=
          (by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
        have hd_sub3 : d ≤ 2 ^ (k + 1) - 3 := by
          have heven_top : Even (2 ^ (k + 1) - 2) := by
            rw [pow_succ', show 2 * 2 ^ k - 2 = 2 * (2 ^ k - 1) by
              have := @Nat.one_le_two_pow k; omega]; exact even_two_mul _
          rcases eq_or_lt_of_le hd2 with rfl | _ <;>
            [exact absurd heven_top (Nat.not_even_iff_odd.mpr hodd); omega]
        obtain ⟨r, hr4, hrd_lt, hflip⟩ :=
          exists_residue_flip_of_odd_le_sub_three (by omega) hodd hd_sub3
        rw [patternProgLen_def, monoProgLen_le_iff]; intro n; rw [← patternProgLenFrom_def]
        obtain ⟨j, hj_lt, hj_mod⟩ :=
          exists_step_mod_two_pow_eq hodd n (show r < 2 ^ (k + 1) by omega)
        set Q := (n + j * d) / 2 ^ (k + 1)
        have hstep_j : n + j * d = 2 ^ (k + 1) * Q + r := by
          have hdiv := Nat.div_add_mod (n + j * d) (2 ^ (k + 1)); rw [hj_mod] at hdiv
          exact hdiv.symm
        rcases eq_or_ne Q 0 with hQ0 | hQ
        · rw [hQ0, mul_zero, zero_add] at hstep_j
          exact (patternProgLenFrom_singleton_false_le_eight_of_lt_four hd1 (by omega)).trans
            (by norm_cast)
        · rw [show (2 ^ (k + 1) : ℕ∞) = ((2 ^ (k + 1) : ℕ) : ℕ∞) by norm_cast]
          refine patternProgLenFrom_le_of_step_ne hj_lt ?_
          rw [show n + (j + 1) * d = 2 ^ (k + 1) * Q + (r + d) by
              calc n + (j + 1) * d = (n + j * d) + d := by ring
                _ = 2 ^ (k + 1) * Q + (r + d) := by rw [hstep_j]; ring,
            hstep_j, patternWord_singleton_false_two_pow_mul_add (Nat.pos_of_ne_zero hQ) hrd_lt,
            patternWord_singleton_false_two_pow_mul_add (Nat.pos_of_ne_zero hQ) (by omega)]
          intro heq; apply hflip
          cases patternWord [false] Q <;> cases decide ((k + 1) % 2 = 1) <;>
            cases TauCeti.thueMorse (r + d) <;> cases TauCeti.thueMorse r <;> simp_all
/-- `Finset.sup` bound $\max_{1 \le d \le 2^k - 2} A_0(d) \le 2^k$ for all $k \ge 1$. -/
theorem sup_patternProgLen_singleton_false_Icc_le_two_pow {k : ℕ} (hk : 1 ≤ k) :
    (Finset.Icc 1 (2 ^ k - 2)).sup (patternProgLen [false]) ≤ (2 ^ k : ℕ∞) :=
  Finset.sup_le fun _ hd ↦
    patternProgLen_singleton_false_le_two_pow hk (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2
/-- Exact dyadic maximum $\max_{1 \le d < 2^k} A_0(d) = A_0(2^k - 1)$ for all $k \ge 1$. -/
theorem sup_patternProgLen_singleton_false_Ico_eq {k : ℕ} (hk : 1 ≤ k) :
    (Finset.Ico 1 (2 ^ k)).sup (patternProgLen [false]) = patternProgLen [false] (2 ^ k - 1) := by
  have h2pow : 2 ≤ 2 ^ k :=
    (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right Nat.zero_lt_two hk)
  refine le_antisymm (Finset.sup_le fun d hd ↦ ?_)
    (Finset.le_sup (f := patternProgLen [false]) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
  rw [Finset.mem_Ico] at hd
  rcases eq_or_lt_of_le (Nat.lt_iff_le_pred (by omega) |>.mp hd.2) with rfl | hd_lt
  · exact le_rfl
  · refine (patternProgLen_singleton_false_le_two_pow hk hd.1 (by omega)).trans ?_
    rw [patternProgLen_singleton_false_two_pow_sub_one hk]; split_ifs
    · norm_cast; omega
    · exact le_rfl
/-- Sharp odd-part a priori bound $A_0(d) \le 2^{\ell(d) - \nu_2(d)}$ for every $d \ge 1$ whose
odd part $d / 2^{\nu_2(d)}$ is not of the form $2^m - 1$ with $m \ge 2$ even. -/
theorem patternProgLen_singleton_false_le_two_pow_binLength_sub_padicValNat {d : ℕ} (hd : 1 ≤ d)
    (hodd_part : ∀ m ≥ 2, Even m → d / 2 ^ padicValNat 2 d ≠ 2 ^ m - 1) :
    patternProgLen [false] d ≤ (2 ^ (binLength d - padicValNat 2 d) : ℕ∞) := by
  have hd_lt : d < 2 ^ binLength d := lt_two_pow_binLength d
  obtain ⟨_, hd_eq⟩ := two_pow_padicValNat_mul_odd (show d ≠ 0 by omega)
  obtain ⟨ha_lt, hq_pos⟩ := padicValNat_two_lt_of_lt_two_pow hd hd_lt
  set a := padicValNat 2 d; set q := d.divMaxPow 2; set m := binLength d - a
  have hm_pos : 1 ≤ m := by omega
  have hq_lt : q < 2 ^ m := by
    have hprod : 2 ^ a * q < 2 ^ a * 2 ^ m := calc
      2 ^ a * q = d := hd_eq
      _ < 2 ^ binLength d := hd_lt
      _ = 2 ^ a * 2 ^ m := by rw [← pow_add]; congr 1; omega
    exact (Nat.mul_lt_mul_left (by positivity)).mp hprod
  rw [← hd_eq, patternProgLen_singleton_false_two_pow_mul a hq_pos]
  rcases eq_or_lt_of_le (Nat.lt_iff_le_pred Nat.one_le_two_pow |>.mp hq_lt) with hq_top | hq_small
  · rw [hq_top, patternProgLen_singleton_false_two_pow_sub_one hm_pos]; split_ifs with heven
    · have hm2 : 2 ≤ m := by
        by_contra! hm1; exact absurd ((show m = 1 by omega) ▸ heven : Even 1) (by decide)
      exact absurd (by rw [← hd_eq, hq_top, Nat.mul_div_cancel_left _ (by positivity)])
        (hodd_part m hm2 heven)
    · exact le_rfl
  · exact patternProgLen_singleton_false_le_two_pow hm_pos hq_pos (by omega)
/-- For every nonempty binary pattern `v ≠ []` and positive difference `1 ≤ d`, the supremum
monochromatic progression length `patternProgLen v d` is finite (`≠ ⊤`). -/
theorem patternProgLen_ne_top {v : List Bool} {d : ℕ} (hv : v ≠ []) (hd : 1 ≤ d) :
    patternProgLen v d ≠ ⊤ := by
  rcases lt_or_ge v.length 2 with hlt | hv2
  · cases v with
    | nil => exact absurd rfl hv
    | cons b vs =>
      have hvs : vs = [] := List.length_eq_zero_iff.mp (by simpa using hlt); subst hvs
      cases b
      · exact ne_top_of_le_ne_top (ENat.natCast_ne_top (2 ^ (binLength d + 1)))
          (patternProgLen_singleton_false_le_two_pow (Nat.le_add_left 1 _) hd
            (le_two_pow_succ_binLength_sub_two hd))
      · exact patternProgLen_singleton_true_ne_top hd
  · exact ne_top_of_le_ne_top
      (ENat.natCast_ne_top (2 ^ (binLength d + v.length - padicValNat 2 d - 1)))
      (patternProgLen_le_two_pow_binLength_add_length hv2 hd)
/-- For every nonempty binary pattern `v ≠ []`, start `n : ℕ`, and positive difference `1 ≤ d`,
`patternProgLenFrom v n d` is finite (`≠ ⊤`). -/
theorem patternProgLenFrom_ne_top {v : List Bool} {n d : ℕ} (hv : v ≠ []) (hd : 1 ≤ d) :
    patternProgLenFrom v n d ≠ ⊤ :=
  ne_top_of_le_ne_top (patternProgLen_ne_top hv hd)
    (by rw [patternProgLenFrom_def, patternProgLen_def]; exact monoProgLenFrom_le_monoProgLen _ n d)

end Papers.arxiv_2204_05287
