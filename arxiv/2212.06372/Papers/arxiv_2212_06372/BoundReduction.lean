module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kisan Bhoi and Prasanta Kumar Ray,
"On the Diophantine equation $B_{n_{1}}+B_{n_{2}}=2^{a_{1}}+2^{a_{2}}+2^{a_{3}}$",
arXiv:2212.06372 (v1), https://arxiv.org/abs/2212.06372 (DOI: 10.46298/cm.10476).
Original paper copyright (c) 2022-2023 Kisan Bhoi and Prasanta Kumar Ray, arXiv source licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors or copyright holders is implied. See README.md. -/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Papers.arxiv_2212_06372.Balancing

import Papers.arxiv_2212_06372.Convergents
import Papers.arxiv_2212_06372.LogBounds
import Papers.arxiv_2212_06372.Preliminaries

/-!
# Baker--Davenport Bound Reduction for $B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$

This module formalizes the Baker--Davenport exponent-reduction argument from Section 3.2 of Kisan
Bhoi and Prasanta Kumar Ray,
*On the Diophantine equation $B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$*
(`arXiv:2212.06372v1`, Communications in Mathematics 31 (2023), no. 1, 375--389), in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

Starting from the Matveev upper bound $n_1 < 7.9 \cdot 10^{59} = 79 \cdot 10^{58}$ for any
non-negative integer solution $(n_1, n_2, a_1, a_2, a_3)$ of
$B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$ (with $B_n = \mathrm{balancingNumber}\ n$,
$n_2 \le n_1$, and $a_3 \le a_2 \le a_1$), we execute a two-pass Dujella--Pethő
continued-fraction reduction using certified convergents of
$\tau = \log(3 + \sqrt{8}) / \log 2$ (`Papers.arxiv_2212_06372.tauBalancing`) together with the
2-adic bound $2^{a_3} \le 2 n_1$:

1. **First reduction pass ($n_1 < 79 \cdot 10^{58} \implies n_1 \le 167$)**: assuming
   $168 \le n_1 < 79 \cdot 10^{58}$ ($a_1 \ge 424$, $a_3 \le 199$), Dujella--Pethő reduction at
   $q_{126}$ (`Papers.arxiv_2212_06372.tauConvQ126`) yields
   $a_1 - a_2 \le 214 \lor n_1 - n_2 \le 84$ (Step 1), refines $n_1 - n_2 \le 84$ to
   $a_1 - a_2 \le 219$ (Step 5), deduces
   $n_1 - n_2 \le 86$ by ruling out $a_1 - a_3 \le 219$ against $a_3 \le 199$ and $a_1 \ge 424$
   (Step 2), and eliminates all $(d, \Delta n) \in [0, 219] \times [0, 86]$ via sorted-remainder
   separation at $q_{126}$ with secondary check at $q_{128}$
   (`Papers.arxiv_2212_06372.tauConvQ128`) on the $14$ close-remainder pairs (Steps 4 and 6).
2. **Second reduction pass ($n_1 \le 167 \implies n_1 \le 15$)**: assuming $16 \le n_1 \le 167$
   ($a_1 \ge 37$, $a_3 \le 8$), repeating the reduction at $q_8 = 2749$ and $q_{13} = 1908095$
   yields $a_1 - a_2 \le 19$ and $n_1 - n_2 \le 10$, and eliminates all $20 \times 11 = 220$
   remaining gap pairs, proving $n_1 \le 15$ (and in particular $n_1 < 86$).

All declarations are isolated inside `Papers.arxiv_2212_06372` and proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) alone.

## Main declarations

* `Papers.arxiv_2212_06372.le_distInt_of_scaled_enclosure`: lower bound
  $\mathrm{margin} / S \le \|\mu q\|$ for `Real.distInt` from a certified integer enclosure
  $L / S \le \mu \le U / S$.
* `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.first_le_one_six_seven_of_lt_matveev_bound`:
  first-pass Baker--Davenport reduction $n_1 < 79 \cdot 10^{58} \implies n_1 \le 167$.
* `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.first_le_fifteen_of_lt_matveev_bound`:
  full two-pass Baker--Davenport reduction $n_1 < 79 \cdot 10^{58} \implies n_1 \le 15$, bridging
  directly to `Papers.arxiv_2212_06372.isBalancingThreePowTwoSol_iff_of_le_fifteen`.
* `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.first_lt_eighty_six_of_lt_matveev_bound`:
  corollary $n_1 < 86$ matching the bound stated at the end of Section 3.2.

## Source correspondence

* `CiM-919-Bhoi_Ray.tex`, Section 3.2, inhomogeneous nearest-integer
  margin evaluation (Lemma 2.2 applications, lines 618, 649, 706, 731, 769):
  `Papers.arxiv_2212_06372.le_distInt_of_scaled_enclosure`.
* `CiM-919-Bhoi_Ray.tex`, Section 3.2, Steps 1--7 and concluding
  bound reduction (lines 142 and 585--770):
  `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.first_le_one_six_seven_of_lt_matveev_bound`,
  `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.first_le_fifteen_of_lt_matveev_bound`,
  `Papers.arxiv_2212_06372.IsBalancingThreePowTwoSol.first_lt_eighty_six_of_lt_matveev_bound`.

## Formalization notes

* **Formalization notes on Section 3.2 numerical constants and positivity hypotheses**:
  1. In `arXiv:2212.06372v1`, Section 3.2 Step 5 (line 724), $4.4 / \log 2 \approx 6.3479$ is
     written as $< 6.3$; we use the valid upper bound $6.4 > 4.4 / \log 2$ (likewise using exact
     valid majorants in Steps 4/6).
  2. Applying Lemma 2.2 in Steps 2 and 4--6 with $u = n_2$ or $v = a_2$ requires
     $u \ge 1$ and $v \ge 1$; in both passes ($168 \le n_1$ and $16 \le n_1$), the established
     bounds on $a_1$, $a_1 - a_2$, and $n_1 - n_2$ ensure $n_2 \ge 1$ and $a_2 \ge 1$ prior to each
     invocation of `Papers.arxiv_2212_06372.baker_davenport_dujella_petho`.
-/

public section

namespace Papers.arxiv_2212_06372

/-! ### Nearest-integer distance lower bounds from scaled enclosures -/

private lemma le_distInt_of_int_sandwich
    {S L U margin k : ℤ} {q : ℕ} {μ : ℝ}
    (hS : 0 < S) (hL : (L : ℝ) / (S : ℝ) ≤ μ) (hU : μ ≤ (U : ℝ) / (S : ℝ))
    (hkL : k * S + margin ≤ L * (q : ℤ))
    (hkU : U * (q : ℤ) ≤ (k + 1) * S - margin) :
    (margin : ℝ) / (S : ℝ) ≤ Real.distInt (μ * (q : ℝ)) := by
  have hSR : (0 : ℝ) < (S : ℝ) := Int.cast_pos.mpr hS
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hμL : (L : ℝ) * (q : ℝ) ≤ μ * (q : ℝ) * (S : ℝ) := by
    have h1 : (L : ℝ) ≤ μ * (S : ℝ) := (div_le_iff₀ hSR).mp hL
    nlinarith
  have hμU : μ * (q : ℝ) * (S : ℝ) ≤ (U : ℝ) * (q : ℝ) := by
    have h1 : μ * (S : ℝ) ≤ (U : ℝ) := (le_div_iff₀ hSR).mp hU
    nlinarith
  have hkLR : (k : ℝ) * (S : ℝ) + (margin : ℝ) ≤ (L : ℝ) * (q : ℝ) := by exact_mod_cast hkL
  have hkUR : (U : ℝ) * (q : ℝ) ≤ ((k : ℝ) + 1) * (S : ℝ) - (margin : ℝ) := by exact_mod_cast hkU
  refine le_distInt fun m ↦ ?_
  rcases (by omega : m ≤ k ∨ k + 1 ≤ m) with hmk | hkm
  · have hmkR : (m : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hmk
    exact ((div_le_iff₀ hSR).mpr (by nlinarith)).trans (le_abs_self _)
  · have hkmR : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hkm
    exact ((div_le_iff₀ hSR).mpr (by nlinarith)).trans (neg_le_abs _)

/-- Lower bound on `Real.distInt (μ * q)` from a certified scaled integer enclosure
$L / S \le \mu \le U / S$ with $0 < S$: if $(L q) \bmod S \ge \mathrm{margin}$ and
$((L q) \bmod S) + (U - L) q + \mathrm{margin} \le S$, then
$\mathrm{margin} / S \le \|\mu q\|$. -/
theorem le_distInt_of_scaled_enclosure
    {S L U margin : ℤ} {q : ℕ} {μ : ℝ}
    (hS : 0 < S) (hL : (L : ℝ) / (S : ℝ) ≤ μ) (hU : μ ≤ (U : ℝ) / (S : ℝ))
    (hrL : margin ≤ (L * (q : ℤ)) % S)
    (hrU : (L * (q : ℤ)) % S + (U - L) * (q : ℤ) + margin ≤ S) :
    (margin : ℝ) / (S : ℝ) ≤ Real.distInt (μ * (q : ℝ)) := by
  have hdiv : (L * (q : ℤ)) % S + S * ((L * (q : ℤ)) / S) = L * (q : ℤ) :=
    Int.emod_add_mul_ediv (L * (q : ℤ)) S
  exact le_distInt_of_int_sandwich (k := (L * (q : ℤ)) / S) hS hL hU (by linarith) (by linarith)

private lemma muScale_pos : 0 < muScale := by rw [muScale_def]; norm_num

private lemma muScale_pos_real : (0 : ℝ) < (muScale : ℝ) := Int.cast_pos.mpr muScale_pos

private def checkDistMargin (L U : ℤ) (q : ℕ) (margin : ℤ) : Bool :=
  let rL := (L * (q : ℤ)) % muScale
  let rU := rL + (U - L) * (q : ℤ)
  decide (margin ≤ rL ∧ rU + margin ≤ muScale)

private lemma le_distInt_of_checkDistMargin {L U margin : ℤ} {q : ℕ} {μ : ℝ}
    (hL : (L : ℝ) / (muScale : ℝ) ≤ μ) (hU : μ ≤ (U : ℝ) / (muScale : ℝ))
    (hcert : checkDistMargin L U q margin = true) :
    (margin : ℝ) / (muScale : ℝ) ≤ Real.distInt (μ * (q : ℝ)) := by
  simp only [checkDistMargin, decide_eq_true_eq] at hcert
  exact le_distInt_of_scaled_enclosure muScale_pos hL hU hcert.1 (by linarith [hcert.2])

private lemma le_distInt_sub_of_checkDistMargin {d dn q : ℕ} {num den : ℤ} (hden : 0 < den)
    (hcert : checkDistMargin (fAlphaLogLower dn - gTwoLogUpper d)
      (fAlphaLogUpper dn - gTwoLogLower d) q ((num * muScale) / den + 1) = true)
    (hm : num * muScale ≤ ((num * muScale) / den + 1) * den) :
    (num : ℝ) / (den : ℝ) ≤ Real.distInt ((fAlphaLog dn - gTwoLog d) * (q : ℝ)) := by
  obtain ⟨hfL, hfU⟩ := fAlphaLog_mem_Icc dn
  obtain ⟨hgL, hgU⟩ := gTwoLog_mem_Icc d
  have hL : ((fAlphaLogLower dn - gTwoLogUpper d : ℤ) : ℝ) / (muScale : ℝ) ≤
      fAlphaLog dn - gTwoLog d := by rw [Int.cast_sub, sub_div]; linarith
  have hU : fAlphaLog dn - gTwoLog d ≤
      ((fAlphaLogUpper dn - gTwoLogLower d : ℤ) : ℝ) / (muScale : ℝ) := by
    rw [Int.cast_sub, sub_div]; linarith
  have hrat : (num : ℝ) / (den : ℝ) ≤ (((num * muScale) / den + 1 : ℤ) : ℝ) / (muScale : ℝ) := by
    rw [div_le_div_iff₀ (Int.cast_pos.mpr hden) muScale_pos_real]; exact_mod_cast hm
  exact hrat.trans (le_distInt_of_checkDistMargin hL hU hcert)

private lemma half_le_distInt_neg_five_halves_mul {q : ℕ} (hq : q % 2 = 1) :
    (1 / 2 : ℝ) ≤ Real.distInt ((-5 / 2 : ℝ) * (q : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = 2 * m + 1 := ⟨q / 2, by omega⟩
  set k : ℤ := -5 * (m : ℤ) - 3
  have hval : (-5 / 2 : ℝ) * ((2 * m + 1 : ℕ) : ℝ) = (k : ℝ) + 1 / 2 := by
    simp only [k]; push_cast; ring
  rw [hval]
  refine le_distInt fun z ↦ ?_
  rcases (by omega : z ≤ k ∨ k + 1 ≤ z) with hzk | hkz
  · have hzkR : (z : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hzk
    exact (by linarith : (1 / 2 : ℝ) ≤ (k : ℝ) + 1 / 2 - (z : ℝ)).trans (le_abs_self _)
  · have hkzR : (k : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast hkz
    exact (by linarith : (1 / 2 : ℝ) ≤ -((k : ℝ) + 1 / 2 - (z : ℝ))).trans (neg_le_abs _)

private lemma le_distInt_fAlpha_sub_five_halves (dn : ℕ)
    {q fuel len : ℕ} {num den : ℤ} (hden : 0 < den)
    (hlen : len ≤ 2 ^ fuel) (hdn : dn < len)
    (hcert : checkTree
      (fun k ↦ checkDistMargin (fAlphaLogLower k - 5 * (muScale / 2))
        (fAlphaLogUpper k - 5 * (muScale / 2)) q ((num * muScale) / den + 1))
      fuel 0 len = true)
    (hm : num * muScale ≤ ((num * muScale) / den + 1) * den) :
    (num : ℝ) / (den : ℝ) ≤ Real.distInt ((fAlphaLog dn - 5 / 2) * (q : ℝ)) := by
  have hk := of_checkTree_true hcert hlen (Nat.zero_le dn) (by omega)
  obtain ⟨hfL, hfU⟩ := fAlphaLog_mem_Icc dn
  have hhalf : ((5 * (muScale / 2) : ℤ) : ℝ) / (muScale : ℝ) = 5 / 2 := by
    have h2R : 2 * ((5 * (muScale / 2) : ℤ) : ℝ) = 5 * (muScale : ℝ) := by
      exact_mod_cast (by rw [muScale_def]; decide : 2 * (5 * (muScale / 2)) = 5 * muScale)
    have hne : (muScale : ℝ) ≠ 0 := muScale_pos_real.ne'
    field_simp; linarith
  have hL : ((fAlphaLogLower dn - 5 * (muScale / 2) : ℤ) : ℝ) / (muScale : ℝ) ≤
      fAlphaLog dn - 5 / 2 := by rw [Int.cast_sub, sub_div, hhalf]; linarith
  have hU : fAlphaLog dn - 5 / 2 ≤
      ((fAlphaLogUpper dn - 5 * (muScale / 2) : ℤ) : ℝ) / (muScale : ℝ) := by
    rw [Int.cast_sub, sub_div, hhalf]; linarith
  have hrat : (num : ℝ) / (den : ℝ) ≤ (((num * muScale) / den + 1 : ℤ) : ℝ) / (muScale : ℝ) := by
    rw [div_le_div_iff₀ (Int.cast_pos.mpr hden) muScale_pos_real]
    exact_mod_cast hm
  exact hrat.trans (le_distInt_of_checkDistMargin hL hU hk)

private lemma le_distInt_neg_gTwo (d : ℕ)
    {q fuel len : ℕ} {num den : ℤ} (hden : 0 < den)
    (hlen : len ≤ 2 ^ fuel) (hd : d < len)
    (hcert : checkTree
      (fun k ↦ checkDistMargin (-gTwoLogUpper k) (-gTwoLogLower k) q ((num * muScale) / den + 1))
      fuel 0 len = true)
    (hm : num * muScale ≤ ((num * muScale) / den + 1) * den) :
    (num : ℝ) / (den : ℝ) ≤ Real.distInt ((-gTwoLog d) * (q : ℝ)) := by
  have hk := of_checkTree_true hcert hlen (Nat.zero_le d) (by omega)
  obtain ⟨hgL, hgU⟩ := gTwoLog_mem_Icc d
  have hL : ((-gTwoLogUpper d : ℤ) : ℝ) / (muScale : ℝ) ≤ -gTwoLog d := by
    rw [Int.cast_neg, neg_div]; linarith
  have hU : -gTwoLog d ≤ ((-gTwoLogLower d : ℤ) : ℝ) / (muScale : ℝ) := by
    rw [Int.cast_neg, neg_div]; linarith
  have hrat : (num : ℝ) / (den : ℝ) ≤ (((num * muScale) / den + 1 : ℤ) : ℝ) / (muScale : ℝ) := by
    rw [div_le_div_iff₀ (Int.cast_pos.mpr hden) muScale_pos_real]
    exact_mod_cast hm
  exact hrat.trans (le_distInt_of_checkDistMargin hL hU hk)

/-! ### Sorted-neighbor separation for `fAlphaLog dn - gTwoLog d` at `q126` and `q128` -/

private def remG126 (d : ℕ) : ℤ := (gTwoLogLower d * (tauConvQ126 : ℤ)) % muScale
private def remF126 (dn : ℕ) : ℤ := (fAlphaLogLower dn * (tauConvQ126 : ℤ)) % muScale
private def margin126 : ℤ := (4 * muScale) / 10000 + 1
private def pad126 : ℤ := margin126 + 16 * (tauConvQ126 : ℤ)
private def margin128 : ℤ := (21 * muScale) / 1000 + 1

private lemma le_distInt_sub_of_rem_gap {d dn : ℕ} (hd : d ≤ 219) (hdn : dn ≤ 86)
    (hgap : pad126 ≤ remF126 dn - remG126 d ∨ pad126 ≤ remG126 d - remF126 dn)
    (hhi1 : remF126 dn - remG126 d ≤ muScale - pad126)
    (hhi2 : remG126 d - remF126 dn ≤ muScale - pad126) :
    (margin126 : ℝ) / (muScale : ℝ) ≤
      Real.distInt ((fAlphaLog dn - gTwoLog d) * (tauConvQ126 : ℝ)) := by
  have hS := muScale_pos
  have hSR := muScale_pos_real
  obtain ⟨hfL, hfU⟩ := fAlphaLog_mem_Icc dn
  obtain ⟨hgL, hgU⟩ := gTwoLog_mem_Icc d
  have hf_le : fAlphaLogLower dn ≤ fAlphaLogUpper dn :=
    Int.cast_le.mp ((div_le_div_iff_of_pos_right hSR).mp (hfL.trans hfU))
  have hg_le : gTwoLogLower d ≤ gTwoLogUpper d :=
    Int.cast_le.mp ((div_le_div_iff_of_pos_right hSR).mp (hgL.trans hgU))
  have hf_w : fAlphaLogUpper dn - fAlphaLogLower dn ≤ 16 := fAlphaLogUpper_sub_lower_le (by omega)
  have hg_w : gTwoLogUpper d - gTwoLogLower d ≤ 4 := gTwoLogUpper_sub_lower_le (by omega)
  set q : ℤ := (tauConvQ126 : ℤ)
  have hq0 : 0 ≤ q := Nat.cast_nonneg tauConvQ126
  have hδF : (fAlphaLogUpper dn - fAlphaLogLower dn) * q ≤ 16 * q :=
    mul_le_mul_of_nonneg_right hf_w hq0
  have hδG0 : 0 ≤ (gTwoLogUpper d - gTwoLogLower d) * q := mul_nonneg (sub_nonneg.mpr hg_le) hq0
  have hδG : (gTwoLogUpper d - gTwoLogLower d) * q ≤ 4 * q := mul_le_mul_of_nonneg_right hg_w hq0
  have hδF0 : 0 ≤ (fAlphaLogUpper dn - fAlphaLogLower dn) * q :=
    mul_nonneg (sub_nonneg.mpr hf_le) hq0
  set kF : ℤ := (fAlphaLogLower dn * q) / muScale
  set kG : ℤ := (gTwoLogLower d * q) / muScale
  have hdivF : remF126 dn + muScale * kF = fAlphaLogLower dn * q :=
    Int.emod_add_mul_ediv (fAlphaLogLower dn * q) muScale
  have hdivG : remG126 d + muScale * kG = gTwoLogLower d * q :=
    Int.emod_add_mul_ediv (gTwoLogLower d * q) muScale
  have hL : ((fAlphaLogLower dn - gTwoLogUpper d : ℤ) : ℝ) / (muScale : ℝ) ≤
      fAlphaLog dn - gTwoLog d := by rw [Int.cast_sub, sub_div]; linarith
  have hU : fAlphaLog dn - gTwoLog d ≤
      ((fAlphaLogUpper dn - gTwoLogLower d : ℤ) : ℝ) / (muScale : ℝ) := by
    rw [Int.cast_sub, sub_div]; linarith
  have hpad : pad126 = margin126 + 16 * q := rfl
  rcases hgap with hpos | hneg
  · exact le_distInt_of_int_sandwich (k := kF - kG) hS hL hU (by nlinarith) (by nlinarith)
  · exact le_distInt_of_int_sandwich (k := kF - kG - 1) hS hL hU (by nlinarith) (by nlinarith)

private inductive NatTrie where
  | l (v : ℕ)
  | p (a c : ℕ)
  | b (x y : NatTrie)

private def NatTrie.get : NatTrie → ℕ → ℕ
  | .l v, _ => v
  | .p a c, i => if i % 2 = 0 then a else c
  | .b x y, i => if i % 2 = 0 then x.get (i / 2) else y.get (i / 2)

namespace NatTrie

private def perm126 : NatTrie :=
  (b (b (b (b (b (b (b (p 145 59) (p 55 44)) (b (p 50 42) (l 167))) (b (b (p 107 151) (p 17 180))
    (b (p 134 89) (l 217)))) (b (b (b (p 2 46) (p 184 185)) (b (p 186 209) (l 200))) (b (b (p 71
    127) (p 130 76)) (b (p 73 126) (l 195))))) (b (b (b (b (p 13 141) (p 39 161)) (b (p 118 82) (l
    121))) (b (b (p 128 34) (p 109 16)) (b (p 62 171) (l 214)))) (b (b (b (p 164 106) (p 58 68))
    (b (p 116 139) (l 24))) (b (b (p 91 85) (l 188)) (b (p 129 117) (l 212)))))) (b (b (b (b (b (p
    30 211) (p 72 147)) (b (p 78 95) (l 131))) (b (b (p 152 99) (p 198 168)) (b (p 146 4) (l
    215)))) (b (b (b (p 11 210) (p 205 22)) (b (p 177 10) (l 132))) (b (b (p 170 136) (p 120 201))
    (b (p 108 97) (l 60))))) (b (b (b (b (p 69 35) (p 29 65)) (b (p 125 92) (l 189))) (b (b (p 80
    41) (p 81 208)) (b (p 84 66) (l 14)))) (b (b (b (p 100 140) (p 32 176)) (b (p 123 37) (l
    219))) (b (b (p 21 162) (l 114)) (b (p 12 203) (l 142))))))) (b (b (b (b (b (b (p 196 83) (p
    19 31)) (b (p 96 70) (l 110))) (b (b (p 159 101) (p 90 115)) (b (p 8 150) (l 216)))) (b (b (b
    (p 156 163) (p 119 28)) (b (p 88 191) (l 93))) (b (b (p 7 86) (p 52 74)) (b (p 160 27) (l
    143))))) (b (b (b (b (p 1 155) (p 15 79)) (b (p 45 105) (l 207))) (b (b (p 63 9) (p 175 122))
    (b (p 25 6) (l 144)))) (b (b (b (p 57 158) (p 178 40)) (b (p 112 20) (l 0))) (b (b (p 23 43)
    (l 179)) (b (p 36 124) (l 194)))))) (b (b (b (b (b (p 33 193) (p 77 75)) (b (p 183 48) (l
    94))) (b (b (p 173 172) (p 166 111)) (b (p 197 47) (l 53)))) (b (b (b (p 138 192) (p 187 98))
    (b (p 181 157) (l 87))) (b (b (p 51 148) (p 206 133)) (b (p 174 182) (l 3))))) (b (b (b (b (p
    18 137) (p 5 102)) (b (p 204 169) (l 64))) (b (b (p 149 103) (p 26 190)) (b (p 165 104) (l
    213)))) (b (b (b (p 61 154) (p 113 49)) (b (p 202 153) (l 218))) (b (b (p 38 54) (l 199)) (b
    (p 56 135) (l 67))))))))

private def invPerm126 : NatTrie :=
  (b (b (b (b (b (b (b (p 109 20) (p 103 139)) (b (p 78 57) (l 33))) (b (b (p 212 117) (p 22 214))
    (b (p 163 206) (l 45)))) (b (b (b (p 49 154) (p 66 104)) (b (p 205 210) (l 183))) (b (b (p 108
    18) (p 41 113)) (b (p 63 72) (l 90))))) (b (b (b (b (p 178 106) (p 204 1)) (b (p 61 12) (l
    14))) (b (b (p 173 155) (p 54 124)) (b (p 89 208) (l 44)))) (b (b (b (p 62 142) (p 216 39)) (b
    (p 192 147) (l 58))) (b (b (p 201 9) (l 166)) (b (p 122 92) (l 189)))))) (b (b (b (b (b (p 8
    88) (p 182 125)) (b (p 148 158) (l 203))) (b (b (p 7 50) (p 164 138)) (b (p 32 77) (l 94))))
    (b (b (b (p 170 11) (p 217 47)) (b (p 160 26) (l 140))) (b (b (p 87 143) (p 81 111)) (b (p 76
    40) (l 213))))) (b (b (b (b (p 181 48) (p 161 82)) (b (p 31 83) (l 199))) (b (b (p 202 177) (p
    153 116)) (b (p 159 187) (l 36)))) (b (b (b (p 118 126) (p 34 91)) (b (p 136 59) (l 97))) (b
    (b (p 2 141) (l 99)) (b (p 52 215) (l 184))))))) (b (b (b (b (b (b (p 5 60) (p 198 131)) (b (p
    3 196) (l 186))) (b (b (p 80 0) (p 86 168)) (b (p 207 42) (l 79)))) (b (b (b (p 149 135) (p 56
    218)) (b (p 150 167) (l 165))) (b (b (p 53 175) (p 176 112)) (b (p 13 200) (l 100))))) (b (b
    (b (b (p 71 219) (p 6 51)) (b (p 174 55) (l 145))) (b (b (p 30 23) (p 156 119)) (b (p 115 43)
    (l 188)))) (b (b (b (p 4 132) (p 67 74)) (b (p 37 19) (l 84))) (b (b (p 70 171) (l 105)) (b (p
    15 102) (l 38)))))) (b (b (b (b (b (p 123 98) (p 127 120)) (b (p 134 137) (l 146))) (b (b (p
    65 194) (p 129 130)) (b (p 27 93) (l 209)))) (b (b (b (p 10 172) (p 195 190)) (b (p 157 180)
    (l 16))) (b (b (p 185 133) (p 28 110)) (b (p 128 75) (l 46))))) (b (b (b (b (p 25 191) (p 24
    95)) (b (p 68 96) (l 151))) (b (b (p 29 144) (p 107 114)) (b (p 64 35) (l 73)))) (b (b (b (p
    69 121) (p 197 101)) (b (p 179 85) (l 211))) (b (b (p 193 17) (l 162)) (b (p 21 169) (l
    152))))))))

private def loHi126 : NatTrie :=
  (b (b (b (b (b (b (p 0 455) (l 72)) (b (p 30 55) (l 195))) (b (b (p 57 138) (l 256)) (p 142
    205))) (b (b (b (p 322 78) (l 6)) (b (p 171 259) (l 124))) (b (b (p 300 97) (l 43)) (p 18
    6)))) (b (b (b (b (p 118 33) (l 261)) (b (p 414 72) (l 197))) (b (b (p 94 106) (l 151)) (p 138
    134))) (b (b (b (p 72 45) (l 167)) (b (p 107 0) (l 18))) (b (b (p 193 143) (l 22)) (p 430
    277))))) (b (b (b (b (b (p 220 185) (l 307)) (b (p 15 205) (l 63))) (b (b (p 43 75) (l 13)) (p
    138 51))) (b (b (b (p 189 24) (l 197)) (b (p 431 0) (l 24))) (b (b (p 0 35) (l 129)) (p 118
    187)))) (b (b (b (b (p 127 277) (l 163)) (b (p 78 14) (l 18))) (b (b (p 163 109) (l 182)) (p
    368 55))) (b (b (b (p 130 67) (l 312)) (p 184 72)) (b (b (p 0 145) (l 220)) (p 195 151))))))

end NatTrie

private lemma invPerm126_spec {d : ℕ} (hd : d < 220) :
    NatTrie.invPerm126.get d < 220 ∧ NatTrie.perm126.get (NatTrie.invPerm126.get d) = d := by
  have hcert : checkTree
      (fun k ↦ decide (NatTrie.invPerm126.get k < 220 ∧
        NatTrie.perm126.get (NatTrie.invPerm126.get k) = k)) 8 0 220 = true := by decide
  exact of_decide_eq_true (of_checkTree_true hcert (by decide) (Nat.zero_le d) (by omega))

private lemma remG126_perm_step {i : ℕ} (hi : i < 219) :
    remG126 (NatTrie.perm126.get i) ≤ remG126 (NatTrie.perm126.get (i + 1)) := by
  have hcert : checkTree
      (fun k ↦ decide (remG126 (NatTrie.perm126.get k) ≤ remG126 (NatTrie.perm126.get (k + 1))))
      8 0 219 = true := by decide
  exact of_decide_eq_true (of_checkTree_true hcert (by decide) (Nat.zero_le i) (by omega))

private lemma remG126_perm_mono {i j : ℕ} (hij : i ≤ j) (hj : j < 220) :
    remG126 (NatTrie.perm126.get i) ≤ remG126 (NatTrie.perm126.get j) := by
  induction j with
  | zero => rw [Nat.le_zero.mp hij]
  | succ m ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_refl _
    · exact (ih (by omega) (by omega)).trans (remG126_perm_step (by omega))

private lemma remG126_ends :
    pad126 ≤ remG126 (NatTrie.perm126.get 0) ∧
      remG126 (NatTrie.perm126.get 219) ≤ muScale - pad126 := by
  decide

private def checkDnSlot126 (dn v : ℕ) : Bool :=
  let lo := v % 256
  let hi := lo + v / 256
  let rf := remF126 dn
  decide (lo ≤ hi ∧ hi ≤ lo + 1 ∧ hi ≤ 220) &&
    (if 0 < lo then decide (remG126 (NatTrie.perm126.get (lo - 1)) ≤ rf - pad126) else true) &&
    (if hi < 220 then decide (rf + pad126 ≤ remG126 (NatTrie.perm126.get hi)) else true) &&
    (if lo < hi then
      let d := NatTrie.perm126.get lo
      checkDistMargin (fAlphaLogLower dn - gTwoLogUpper d)
        (fAlphaLogUpper dn - gTwoLogLower d) tauConvQ128 margin128
    else true)

private lemma checkDnSlot126_true {dn : ℕ} (hdn : dn ≤ 86) :
    checkDnSlot126 dn (NatTrie.loHi126.get dn) = true := by
  have hcert : checkTree (fun k ↦ checkDnSlot126 k (NatTrie.loHi126.get k)) 7 0 87 = true := by
    decide
  exact of_checkTree_true (p := fun k ↦ checkDnSlot126 k (NatTrie.loHi126.get k))
    hcert (by decide) (Nat.zero_le dn) (by omega)

private lemma pass1_step46_of_slot {d dn idx v : ℕ} (hd : d ≤ 219) (hdn : dn ≤ 86)
    (hidx_lt : idx < 220) (hperm_idx : NatTrie.perm126.get idx = d)
    (hdn_cert : checkDnSlot126 dn v = true) :
    (4 : ℝ) / 10000 ≤ Real.distInt ((fAlphaLog dn - gTwoLog d) * (tauConvQ126 : ℝ)) ∨
      (21 : ℝ) / 1000 ≤ Real.distInt ((fAlphaLog dn - gTwoLog d) * (tauConvQ128 : ℝ)) := by
  simp only [checkDnSlot126, Bool.and_eq_true] at hdn_cert
  rcases hdn_cert with ⟨⟨⟨hbounds, hlo_br⟩, hhi_br⟩, hmid_br⟩
  rw [decide_eq_true_eq] at hbounds
  rcases hbounds with ⟨hlohi, hhilo1, hhi220⟩
  set lo := v % 256
  set hi := lo + v / 256
  have hrf0 : 0 ≤ remF126 dn := Int.emod_nonneg _ muScale_pos.ne'
  have hrfS : remF126 dn < muScale := Int.emod_lt_of_pos _ muScale_pos
  obtain ⟨hend0, hend219⟩ := remG126_ends
  have hrg_lo : pad126 ≤ remG126 d := by
    rw [← hperm_idx]
    exact hend0.trans (remG126_perm_mono (Nat.zero_le idx) hidx_lt)
  have hrg_hi : remG126 d ≤ muScale - pad126 := by
    rw [← hperm_idx]
    exact (remG126_perm_mono (by omega : idx ≤ 219) (by decide)).trans hend219
  have hhi1 : remF126 dn - remG126 d ≤ muScale - pad126 := by linarith
  have hhi2 : remG126 d - remF126 dn ≤ muScale - pad126 := by linarith
  have hm126 : (4 : ℝ) / 10000 ≤ (margin126 : ℝ) / (muScale : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) muScale_pos_real]
    exact_mod_cast (by decide : 4 * muScale ≤ margin126 * 10000)
  rcases (by omega : idx < lo ∨ hi ≤ idx ∨ (lo < hi ∧ idx = lo)) with hlt | hge | ⟨hlthi, rfl⟩
  · left
    have hlo_pos : 0 < lo := by omega
    simp only [hlo_pos, ↓reduceIte, decide_eq_true_eq] at hlo_br
    have hle : remG126 d ≤ remF126 dn - pad126 := by
      rw [← hperm_idx]
      exact (remG126_perm_mono (by omega : idx ≤ lo - 1) (by omega)).trans hlo_br
    exact hm126.trans (le_distInt_sub_of_rem_gap hd hdn (Or.inl (by linarith)) hhi1 hhi2)
  · left
    have hhi_lt : hi < 220 := by omega
    simp only [hhi_lt, ↓reduceIte, decide_eq_true_eq] at hhi_br
    have hge_val : remF126 dn + pad126 ≤ remG126 d := by
      rw [← hperm_idx]
      exact hhi_br.trans (remG126_perm_mono hge hidx_lt)
    exact hm126.trans (le_distInt_sub_of_rem_gap hd hdn (Or.inr (by linarith)) hhi1 hhi2)
  · right
    simp only [hlthi, ↓reduceIte, hperm_idx] at hmid_br
    exact le_distInt_sub_of_checkDistMargin (by decide) hmid_br
      (by rw [muScale_def]; decide)

private lemma pass1_step46_distInt_or {d dn : ℕ} (hd : d ≤ 219) (hdn : dn ≤ 86) :
    (4 : ℝ) / 10000 ≤ Real.distInt ((fAlphaLog dn - gTwoLog d) * (tauConvQ126 : ℝ)) ∨
      (21 : ℝ) / 1000 ≤ Real.distInt ((fAlphaLog dn - gTwoLog d) * (tauConvQ128 : ℝ)) := by
  obtain ⟨hidx_lt, hperm_idx⟩ := invPerm126_spec (by omega : d < 220)
  exact pass1_step46_of_slot hd hdn hidx_lt hperm_idx (checkDnSlot126_true hdn)

/-! ### Reusable Baker--Davenport elimination wrappers -/

private lemma balancingAlpha_ge_frac : (582 / 100 : ℝ) ≤ balancingAlpha := by
  linarith [balancingAlpha_gt_d2]

private lemma elim_bd {M q u v w K : ℕ} {p : ℤ} {A B B₀ μ ε₀ τErr : ℝ} (hM : 1 ≤ M)
    (hconv : ∃ k : ℕ, (GenContFract.of tauBalancing).convs k = (p : ℚ) / (q : ℚ)) (hq : 6 * M < q)
    (hu1 : 1 ≤ u) (hv1 : 1 ≤ v) (huM : u ≤ M) (hK1 : 1 ≤ K) (hwK : K ≤ w)
    (hA : 0 < A) (hB₀ : 1 < B₀) (hBB₀ : B₀ ≤ B) (hε₀ : 0 < ε₀)
    (hτ : (M : ℝ) * |tauBalancing * (q : ℝ) - (p : ℝ)| < τErr)
    (hμ : τErr + ε₀ ≤ Real.distInt (μ * (q : ℝ))) (hpow : A * (q : ℝ) ≤ ε₀ * B₀ ^ K)
    (hne : (u : ℝ) * tauBalancing - (v : ℝ) + μ ≠ 0)
    (hlt : |(u : ℝ) * tauBalancing - (v : ℝ) + μ| < A * B ^ (-(w : ℝ))) : False := by
  have hB : 1 < B := hB₀.trans_le hBB₀
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdist_τ : (M : ℝ) * Real.distInt (tauBalancing * (q : ℝ)) < τErr :=
    (mul_le_mul_of_nonneg_left (Real.distInt_le_abs_sub_int (tauBalancing * (q : ℝ)) p)
      (Nat.cast_nonneg M)).trans_lt hτ
  set ε : ℝ := Real.distInt (μ * (q : ℝ)) - (M : ℝ) * Real.distInt (tauBalancing * (q : ℝ))
  have hε_gt : ε₀ < ε := by linarith
  have hε_pos : 0 < ε := hε₀.trans hε_gt
  have hquot_le : A * (q : ℝ) / ε ≤ B ^ K :=
    (div_le_div_of_nonneg_left (mul_pos hA hq_pos).le hε₀ hε_gt.le).trans
      (((div_le_iff₀ hε₀).mpr (by linarith)).trans
        (pow_le_pow_left₀ (zero_lt_one.trans hB₀).le hBB₀ K))
  have hlog_le : Real.log (A * (q : ℝ) / ε) / Real.log B ≤ (w : ℝ) := by
    rw [div_le_iff₀ (Real.log_pos hB)]
    calc Real.log (A * (q : ℝ) / ε)
        ≤ Real.log (B ^ K) := Real.log_le_log (div_pos (mul_pos hA hq_pos) hε_pos) hquot_le
      _ = (K : ℝ) * Real.log B := Real.log_pow B K
      _ ≤ (w : ℝ) * Real.log B :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hwK) (Real.log_pos hB).le
  exact baker_davenport_dujella_petho hM irrational_tauBalancing hconv hq hA hB hε_pos
    ⟨u, v, w, hu1, hv1, hK1.trans hwK, huM, hlog_le, abs_pos.mpr hne, hlt⟩

private lemma elim_bd_max {M q u v w₁ w₂ K₁ K₂ : ℕ} {p : ℤ} {A μ ε₀ τErr : ℝ} (hM : 1 ≤ M)
    (hconv : ∃ k : ℕ, (GenContFract.of tauBalancing).convs k = (p : ℚ) / (q : ℚ)) (hq : 6 * M < q)
    (hu1 : 1 ≤ u) (hv1 : 1 ≤ v) (huM : u ≤ M) (hK1 : 1 ≤ K₁) (hw1 : K₁ ≤ w₁)
    (hK2 : 1 ≤ K₂) (hw2 : K₂ ≤ w₂) (hA : 0 < A) (hε₀ : 0 < ε₀)
    (hτ : (M : ℝ) * |tauBalancing * (q : ℝ) - (p : ℝ)| < τErr)
    (hμ : τErr + ε₀ ≤ Real.distInt (μ * (q : ℝ)))
    (hpow1 : A * (q : ℝ) ≤ ε₀ * (2 : ℝ) ^ K₁) (hpow2 : A * (q : ℝ) ≤ ε₀ * (582 / 100 : ℝ) ^ K₂)
    (hne : (u : ℝ) * tauBalancing - (v : ℝ) + μ ≠ 0)
    (hlt : |(u : ℝ) * tauBalancing - (v : ℝ) + μ| <
      A * max ((2 : ℝ) ^ (-(w₁ : ℝ))) (balancingAlpha ^ (-(w₂ : ℝ)))) : False := by
  rcases le_total ((2 : ℝ) ^ (-(w₁ : ℝ))) (balancingAlpha ^ (-(w₂ : ℝ))) with hle | hle
  · rw [max_eq_right hle] at hlt
    exact elim_bd hM hconv hq hu1 hv1 huM hK2 hw2 hA (by norm_num) balancingAlpha_ge_frac hε₀
      hτ hμ hpow2 hne hlt
  · rw [max_eq_left hle] at hlt
    exact elim_bd hM hconv hq hu1 hv1 huM hK1 hw1 hA (by norm_num) (le_refl 2) hε₀ hτ hμ hpow1
      hne hlt

/-! ### Binet identities and linear-form inequalities for `IsBalancingThreePowTwoSol` -/

private lemma log_balancingAlpha_div_log_two :
    Real.log balancingAlpha / Real.log 2 = tauBalancing := by
  rw [tauBalancing_def, balancingAlpha_def]

private lemma inv_pow_eq_rpow_neg {B : ℝ} (hB : 0 ≤ B) (w : ℕ) :
    (B ^ w)⁻¹ = B ^ (-(w : ℝ)) := by
  rw [Real.rpow_neg hB, Real.rpow_natCast]

private lemma binet_sum_eq {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) :
    balancingAlpha ^ n₁ / (4 * Real.sqrt 2) +
        balancingAlpha ^ n₂ / (4 * Real.sqrt 2) -
        ((2 : ℝ) ^ a₁ + (2 : ℝ) ^ a₂ + (2 : ℝ) ^ a₃) =
      (balancingBeta ^ n₁ + balancingBeta ^ n₂) / (4 * Real.sqrt 2) := by
  have heq : ((balancingNumber n₁ + balancingNumber n₂ : ℕ) : ℝ) =
      ((2 ^ a₁ + 2 ^ a₂ + 2 ^ a₃ : ℕ) : ℝ) := by
    rw [isBalancingThreePowTwoSol_iff] at h
    exact_mod_cast h.2.2.2
  push_cast at heq
  rw [cast_balancingNumber_eq_binet, cast_balancingNumber_eq_binet] at heq
  have hden : (4 * Real.sqrt 2) ≠ 0 := by positivity
  field_simp [hden] at heq ⊢
  linarith

private lemma beta_sum_div_bounds {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) :
    0 < (balancingBeta ^ n₁ + balancingBeta ^ n₂) / (4 * Real.sqrt 2) ∧
      (balancingBeta ^ n₁ + balancingBeta ^ n₂) / (4 * Real.sqrt 2) < 1 / 5 := by
  have hn1 : 2 ≤ n₁ := h.two_le_first
  have hβ0 : 0 < balancingBeta := balancingBeta_pos
  have hβ1 : balancingBeta ≤ 18 / 100 := by linarith [balancingBeta_lt_d2]
  have hp1 : balancingBeta ^ n₁ ≤ (18 / 100 : ℝ) ^ 2 :=
    (pow_le_pow_of_le_one hβ0.le (by linarith) hn1).trans (pow_le_pow_left₀ hβ0.le hβ1 2)
  have hp2 : balancingBeta ^ n₂ ≤ 1 := pow_le_one₀ hβ0.le (by linarith)
  have hden_gt : (565 / 100 : ℝ) < 4 * Real.sqrt 2 := by linarith [sqrt_two_gt_1414213]
  exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by nlinarith)⟩

private lemma alpha_pow_div_lt_two_pow {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) :
    balancingAlpha ^ n₁ / (3 * balancingAlpha) < (2 : ℝ) ^ a₁ := by
  have hn1 : 2 ≤ n₁ := h.two_le_first
  rw [isBalancingThreePowTwoSol_iff] at h
  rcases h with ⟨_, ha32, ha21, heq⟩
  have ha2_pow : 2 ^ a₂ ≤ 2 ^ a₁ := Nat.pow_le_pow_right (by decide) ha21
  have ha3_pow : 2 ^ a₃ ≤ 2 ^ a₁ := Nat.pow_le_pow_right (by decide) (ha32.trans ha21)
  have hlt : balancingAlpha ^ (n₁ - 1) < 3 * (2 : ℝ) ^ a₁ :=
    (balancingAlpha_pow_sub_one_lt_balancingNumber (by omega)).trans_le
      (by exact_mod_cast (by omega : balancingNumber n₁ ≤ 3 * 2 ^ a₁))
  have hpow : balancingAlpha ^ n₁ = balancingAlpha ^ (n₁ - 1) * balancingAlpha := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hα : 0 < balancingAlpha := balancingAlpha_pos
  rw [div_lt_iff₀ (by positivity), hpow]
  nlinarith

private lemma two_pow_div_two_lt_alpha_div {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) :
    (2 : ℝ) ^ a₁ / 2 < balancingAlpha ^ n₁ / (4 * Real.sqrt 2) := by
  rw [isBalancingThreePowTwoSol_iff] at h
  rcases h with ⟨hn21, _, _, heq⟩
  have hBn2 : balancingNumber n₂ ≤ balancingNumber n₁ :=
    balancingNumber_strictMono.monotone hn21
  have hp2 : 1 ≤ 2 ^ a₂ := Nat.one_le_two_pow
  have hp3 : 1 ≤ 2 ^ a₃ := Nat.one_le_two_pow
  have hltR : (2 : ℝ) ^ a₁ < 2 * (balancingNumber n₁ : ℝ) :=
    by exact_mod_cast (by omega : 2 ^ a₁ < 2 * balancingNumber n₁)
  rw [cast_balancingNumber_eq_binet, sub_div] at hltR
  have hβ_pos : 0 < balancingBeta ^ n₁ / (4 * Real.sqrt 2) := by
    have := balancingBeta_pos; positivity
  linarith

private lemma alpha_pow_ne_four_mul_sqrt_two (n₁ k : ℕ) (hk : 1 ≤ k) :
    balancingAlpha ^ n₁ ≠ 4 * (k : ℝ) * Real.sqrt 2 := by
  intro heq
  rw [balancingAlpha_def] at heq
  have hne := zpow_linComb_three_add_sqrt_eight_ne_mul_sqrt_two (n₁ : ℤ) 0
    (c₁ := 1) (c₂ := 0) (c₃ := 4 * (k : ℚ)) (by positivity) (by positivity) (by positivity)
  apply hne
  simp only [zpow_natCast, zpow_zero, Rat.cast_zero, zero_mul, add_zero, Rat.cast_one, one_mul]
  push_cast
  linarith

private lemma inv_pow_max_le {w₁ w₂ k : ℕ} (hw₁ : k ≤ w₁) (hw₂ : k ≤ w₂) :
    max (((2 : ℝ) ^ w₁)⁻¹) ((balancingAlpha ^ w₂)⁻¹) ≤ ((2 : ℝ) ^ k)⁻¹ := by
  refine max_le ?_ ?_
  · exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hw₁)
  · exact inv_anti₀ (by positivity)
      ((pow_le_pow_right₀ (by norm_num) hw₂).trans
        (pow_le_pow_left₀ (by norm_num) (by linarith [balancingAlpha_gt_d2]) w₂))

private lemma log_div_log_two_bound {Q c R A : ℝ}
    (hQ_pos : 0 < Q) (hQ_ne : Q ≠ 1) (hR0 : 0 ≤ R)
    (hsub : |Q - 1| < c * R) (hhalf : c * R ≤ 1 / 2)
    (hA : 2 * c / Real.log 2 ≤ A) :
    Real.log Q / Real.log 2 ≠ 0 ∧ |Real.log Q / Real.log 2| < A * R := by
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hne : Real.log Q / Real.log 2 ≠ 0 := by
    rw [div_ne_zero_iff]
    refine ⟨fun h0 ↦ hQ_ne ?_, hl2_pos.ne'⟩
    have hexp := congrArg Real.exp h0
    rwa [Real.exp_log hQ_pos, Real.exp_zero] at hexp
  have hexp_sub : |Real.exp (Real.log Q) - 1| < c * R := by rwa [Real.exp_log hQ_pos]
  have hlin := abs_div_lt_of_abs_exp_sub_one_lt hexp_sub hhalf hl2_pos
  have hcoeff : 2 * (c * R) / Real.log 2 ≤ A * R := by
    calc 2 * (c * R) / Real.log 2 = (2 * c / Real.log 2) * R := by ring
      _ ≤ A * R := mul_le_mul_of_nonneg_right hA hR0
  exact ⟨hne, hlin.trans_le hcoeff⟩

private lemma linearForm_step1 {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃)
    (hda : 7 ≤ a₁ - a₂) (hdn : 7 ≤ n₁ - n₂) :
    (n₁ : ℝ) * tauBalancing - (a₁ : ℝ) + (-5 / 2 : ℝ) ≠ 0 ∧
      |(n₁ : ℝ) * tauBalancing - (a₁ : ℝ) + (-5 / 2 : ℝ)| <
        127 * max ((2 : ℝ) ^ (-((a₁ - a₂ : ℕ) : ℝ)))
          (balancingAlpha ^ (-((n₁ - n₂ : ℕ) : ℝ))) := by
  have hbinet := binet_sum_eq h
  obtain ⟨herr0, herr⟩ := beta_sum_div_bounds h
  have ha1_gt := alpha_pow_div_lt_two_pow h
  rw [isBalancingThreePowTwoSol_iff] at h
  rcases h with ⟨hn21, ha32, ha21, -⟩
  have hα_pos : 0 < balancingAlpha := balancingAlpha_pos
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Q : ℝ := balancingAlpha ^ n₁ / (4 * Real.sqrt 2 * (2 : ℝ) ^ a₁)
  have hQ_pos : 0 < Q := by positivity
  have hQ_ne : Q ≠ 1 := fun hQ1 ↦ by
    have heq := (div_eq_one_iff_eq (by positivity)).mp hQ1
    exact alpha_pow_ne_four_mul_sqrt_two n₁ (2 ^ a₁) Nat.one_le_two_pow
      (by push_cast; linarith)
  have hlogQ_eq : Real.log Q / Real.log 2 =
      (n₁ : ℝ) * tauBalancing - (a₁ : ℝ) + (-5 / 2 : ℝ) := by
    dsimp only [Q]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      log_four_mul_sqrt_two_eq, ← log_balancingAlpha_div_log_two]
    field_simp [hl2_pos.ne']; ring
  set M₀ : ℝ := max ((2 : ℝ) ^ a₂) (balancingAlpha ^ n₂)
  have h2a2_le : (2 : ℝ) ^ a₂ ≤ M₀ := le_max_left _ _
  have hαn2_le : balancingAlpha ^ n₂ ≤ M₀ := le_max_right _ _
  have h2a3_0 : (0 : ℝ) ≤ (2 : ℝ) ^ a₃ := by positivity
  have h2a3_le : (2 : ℝ) ^ a₃ ≤ (2 : ℝ) ^ a₂ := pow_le_pow_right₀ (by norm_num) ha32
  have h2a2_pos : (1 : ℝ) ≤ (2 : ℝ) ^ a₂ := one_le_pow₀ (by norm_num)
  have hY_0 : 0 < balancingAlpha ^ n₂ / (4 * Real.sqrt 2) := by positivity
  have hY_lt : balancingAlpha ^ n₂ / (4 * Real.sqrt 2) < (5 / 2 : ℝ) * M₀ := by
    rw [div_lt_iff₀ (by positivity)]
    have h4s2 : (5 : ℝ) < 4 * Real.sqrt 2 := by linarith [sqrt_two_gt_1414213]
    have h0 : 0 < balancingAlpha ^ n₂ := by positivity
    nlinarith
  have hnum_abs : |balancingAlpha ^ n₁ / (4 * Real.sqrt 2) - (2 : ℝ) ^ a₁| <
      (5 / 2 : ℝ) * M₀ := abs_lt.mpr ⟨by linarith, by linarith⟩
  set R : ℝ := max (((2 : ℝ) ^ (a₁ - a₂))⁻¹) ((balancingAlpha ^ (n₁ - n₂))⁻¹)
  have hQ_sub : |Q - 1| < (4372 / 100 : ℝ) * R := by
    have hrew : Q - 1 =
        (balancingAlpha ^ n₁ / (4 * Real.sqrt 2) - (2 : ℝ) ^ a₁) / (2 : ℝ) ^ a₁ := by
      dsimp only [Q]
      have h2ne : (2 : ℝ) ^ a₁ ≠ 0 := by positivity
      have h4ne : (4 * Real.sqrt 2 : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hrew, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ a₁)]
    refine (div_lt_div_of_pos_right hnum_abs (by positivity)).trans_le ?_
    dsimp only [M₀]
    rcases le_total ((2 : ℝ) ^ a₂) (balancingAlpha ^ n₂) with hmax | hmax
    · rw [max_eq_right hmax]
      have hn_eq : balancingAlpha ^ n₁ =
          balancingAlpha ^ n₂ * balancingAlpha ^ (n₁ - n₂) := by
        rw [← pow_add, Nat.add_sub_of_le hn21]
      have hquot : balancingAlpha ^ n₂ / (2 : ℝ) ^ a₁ ≤
          3 * balancingAlpha * (balancingAlpha ^ (n₁ - n₂))⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : balancingAlpha ^ n₂ * balancingAlpha ^ (n₁ - n₂) <
            3 * balancingAlpha * (2 : ℝ) ^ a₁ := by
          rw [← hn_eq]; rw [div_lt_iff₀ (by positivity)] at ha1_gt; linarith
        have hp_ne : balancingAlpha ^ (n₁ - n₂) ≠ 0 := by positivity
        calc balancingAlpha ^ n₂
            = balancingAlpha ^ n₂ * balancingAlpha ^ (n₁ - n₂) *
                (balancingAlpha ^ (n₁ - n₂))⁻¹ := by field_simp
          _ ≤ 3 * balancingAlpha * (2 : ℝ) ^ a₁ *
                (balancingAlpha ^ (n₁ - n₂))⁻¹ :=
              mul_le_mul_of_nonneg_right h1.le (by positivity)
          _ = 3 * balancingAlpha * (balancingAlpha ^ (n₁ - n₂))⁻¹ * (2 : ℝ) ^ a₁ := by
              ring
      have hα_ub : balancingAlpha < 582843 / 100000 := by
        rw [balancingAlpha_eq_three_add_two_mul_sqrt_two]
        linarith [sqrt_two_lt_1414214]
      calc (5 / 2 : ℝ) * balancingAlpha ^ n₂ / (2 : ℝ) ^ a₁
          ≤ (5 / 2 : ℝ) * (3 * balancingAlpha) * (balancingAlpha ^ (n₁ - n₂))⁻¹ := by
            rw [mul_div_assoc]; nlinarith [show (0 : ℝ) ≤ (balancingAlpha ^ (n₁ - n₂))⁻¹ by
              positivity]
        _ ≤ (4372 / 100 : ℝ) * R :=
            mul_le_mul (by linarith) (le_max_right _ _) (by positivity) (by norm_num)
    · rw [max_eq_left hmax]
      have ha_eq : (2 : ℝ) ^ a₁ = (2 : ℝ) ^ a₂ * (2 : ℝ) ^ (a₁ - a₂) := by
        rw [← pow_add, Nat.add_sub_of_le ha21]
      have hquot : (2 : ℝ) ^ a₂ / (2 : ℝ) ^ a₁ = ((2 : ℝ) ^ (a₁ - a₂))⁻¹ := by
        rw [ha_eq]; have : (2 : ℝ) ^ a₂ ≠ 0 := by positivity
        field_simp
      rw [mul_div_assoc, hquot]
      exact mul_le_mul (by norm_num) (le_max_left _ _) (by positivity) (by norm_num)
  have hR_le : R ≤ ((2 : ℝ) ^ 7)⁻¹ := inv_pow_max_le hda hdn
  have hy_half : (4372 / 100 : ℝ) * R ≤ 1 / 2 := by norm_num at hR_le; linarith
  have hA : 2 * (4372 / 100 : ℝ) / Real.log 2 ≤ 127 := by
    rw [div_le_iff₀ hl2_pos]; linarith [log_two_gt_693147]
  obtain ⟨hne, hlt⟩ := log_div_log_two_bound hQ_pos hQ_ne (by positivity) hQ_sub hy_half hA
  rw [hlogQ_eq] at hne hlt
  refine ⟨hne, hlt.trans_eq ?_⟩
  dsimp only [R]
  rw [inv_pow_eq_rpow_neg (by norm_num), inv_pow_eq_rpow_neg hα_pos.le]

private lemma linearForm_step5 {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) (hda : 3 ≤ a₁ - a₂) :
    (n₂ : ℝ) * tauBalancing - (a₁ : ℝ) + (fAlphaLog (n₁ - n₂) - 5 / 2) ≠ 0 ∧
      |(n₂ : ℝ) * tauBalancing - (a₁ : ℝ) + (fAlphaLog (n₁ - n₂) - 5 / 2)| <
        (64 / 10 : ℝ) * (2 : ℝ) ^ (-((a₁ - a₂ : ℕ) : ℝ)) := by
  have hbinet := binet_sum_eq h
  obtain ⟨herr0, herr⟩ := beta_sum_div_bounds h
  rw [isBalancingThreePowTwoSol_iff] at h
  rcases h with ⟨hn21, ha32, ha21, -⟩
  have hα_pos : 0 < balancingAlpha := balancingAlpha_pos
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set dn := n₁ - n₂
  set Q : ℝ := balancingAlpha ^ n₂ * (1 + balancingAlpha ^ dn) /
      (4 * Real.sqrt 2 * (2 : ℝ) ^ a₁)
  have hQ_pos : 0 < Q := by positivity
  have hnum_eq : balancingAlpha ^ n₂ * (1 + balancingAlpha ^ dn) =
      balancingAlpha ^ n₁ + balancingAlpha ^ n₂ := by
    rw [mul_add, mul_one, ← pow_add, Nat.add_sub_of_le hn21, add_comm]
  have hQ_sub_eq : Q - 1 =
      ((2 : ℝ) ^ a₂ + (2 : ℝ) ^ a₃ +
        (balancingBeta ^ n₁ + balancingBeta ^ n₂) / (4 * Real.sqrt 2)) /
        (2 : ℝ) ^ a₁ := by
    dsimp only [Q]; rw [hnum_eq]
    have h2ne : (2 : ℝ) ^ a₁ ≠ 0 := by positivity
    have h4ne : (4 * Real.sqrt 2 : ℝ) ≠ 0 := by positivity
    field_simp at hbinet ⊢; linarith
  have hQ_sub_pos : 0 < Q - 1 := by rw [hQ_sub_eq]; positivity
  have hlogQ_eq : Real.log Q / Real.log 2 =
      (n₂ : ℝ) * tauBalancing - (a₁ : ℝ) + (fAlphaLog dn - 5 / 2) := by
    dsimp only [Q]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      log_four_mul_sqrt_two_eq, ← log_balancingAlpha_div_log_two, fAlphaLog_def,
      ← balancingAlpha_def]
    field_simp [hl2_pos.ne']; ring
  have h2a3_le : (2 : ℝ) ^ a₃ ≤ (2 : ℝ) ^ a₂ := pow_le_pow_right₀ (by norm_num) ha32
  have h2a2_pos : (1 : ℝ) ≤ (2 : ℝ) ^ a₂ := one_le_pow₀ (by norm_num)
  have ha_eq : (2 : ℝ) ^ a₁ = (2 : ℝ) ^ a₂ * (2 : ℝ) ^ (a₁ - a₂) := by
    rw [← pow_add, Nat.add_sub_of_le ha21]
  have hQ_sub_lt : |Q - 1| < (22 / 10 : ℝ) * ((2 : ℝ) ^ (a₁ - a₂))⁻¹ := by
    rw [abs_of_pos hQ_sub_pos, hQ_sub_eq, ha_eq]
    refine (div_lt_div_of_pos_right (by linarith : _ < (22 / 10 : ℝ) * (2 : ℝ) ^ a₂)
      (by positivity)).trans_eq ?_
    have : (2 : ℝ) ^ a₂ ≠ 0 := by positivity
    field_simp
  have hinv_le : ((2 : ℝ) ^ (a₁ - a₂))⁻¹ ≤ ((2 : ℝ) ^ 3)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hda)
  have hy_half : (22 / 10 : ℝ) * ((2 : ℝ) ^ (a₁ - a₂))⁻¹ ≤ 1 / 2 := by
    norm_num at hinv_le; linarith
  have hA : 2 * (22 / 10 : ℝ) / Real.log 2 ≤ 64 / 10 := by
    rw [div_le_iff₀ hl2_pos]; linarith [log_two_gt_693147]
  obtain ⟨hne, hlt⟩ := log_div_log_two_bound hQ_pos (by linarith) (by positivity) hQ_sub_lt
    hy_half hA
  rw [hlogQ_eq] at hne hlt
  exact ⟨hne, hlt.trans_eq (by rw [inv_pow_eq_rpow_neg (by norm_num)])⟩

private lemma linearForm_step2 {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) (hda3 : 5 ≤ a₁ - a₃) (hdn : 5 ≤ n₁ - n₂) :
    (n₁ : ℝ) * tauBalancing - (a₂ : ℝ) + (-gTwoLog (a₁ - a₂)) ≠ 0 ∧
      |(n₁ : ℝ) * tauBalancing - (a₂ : ℝ) + (-gTwoLog (a₁ - a₂))| <
        40 * max ((2 : ℝ) ^ (-((a₁ - a₃ : ℕ) : ℝ)))
          (balancingAlpha ^ (-((n₁ - n₂ : ℕ) : ℝ))) := by
  have hbinet := binet_sum_eq h
  obtain ⟨herr0, herr⟩ := beta_sum_div_bounds h
  have hdiv_gt := two_pow_div_two_lt_alpha_div h
  rw [isBalancingThreePowTwoSol_iff] at h
  rcases h with ⟨hn21, ha32, ha21, -⟩
  have ha31 : a₃ ≤ a₁ := ha32.trans ha21
  have hα_pos : 0 < balancingAlpha := balancingAlpha_pos
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set d := a₁ - a₂
  set Q : ℝ := (2 : ℝ) ^ a₂ * (4 * Real.sqrt 2 * ((2 : ℝ) ^ d + 1)) / balancingAlpha ^ n₁
  have hQ_pos : 0 < Q := by positivity
  have h2sum : (2 : ℝ) ^ a₂ * ((2 : ℝ) ^ d + 1) = (2 : ℝ) ^ a₁ + (2 : ℝ) ^ a₂ := by
    rw [mul_add, mul_one, ← pow_add, Nat.add_sub_of_le ha21]
  have hQ_ne : Q ≠ 1 := fun hQ1 ↦ by
    have heq := (div_eq_one_iff_eq (by positivity)).mp hQ1
    have hp1 : 1 ≤ 2 ^ a₁ + 2 ^ a₂ := Nat.add_pos_left (Nat.two_pow_pos a₁) (2 ^ a₂)
    have heq' : balancingAlpha ^ n₁ = 4 * ((2 : ℝ) ^ a₁ + (2 : ℝ) ^ a₂) * Real.sqrt 2 := by
      linear_combination -heq + 4 * Real.sqrt 2 * h2sum
    exact alpha_pow_ne_four_mul_sqrt_two n₁ (2 ^ a₁ + 2 ^ a₂) hp1 (by push_cast; linarith)
  have hlogQ_eq : -(Real.log Q / Real.log 2) =
      (n₁ : ℝ) * tauBalancing - (a₂ : ℝ) + (-gTwoLog d) := by
    dsimp only [Q]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      ← log_balancingAlpha_div_log_two, gTwoLog_def]
    field_simp [hl2_pos.ne']; ring
  set M₀ : ℝ := max ((2 : ℝ) ^ a₃) (balancingAlpha ^ n₂)
  have h2a3_le : (2 : ℝ) ^ a₃ ≤ M₀ := le_max_left _ _
  have hαn2_le : balancingAlpha ^ n₂ ≤ M₀ := le_max_right _ _
  have h2a3_pos : (1 : ℝ) ≤ (2 : ℝ) ^ a₃ := one_le_pow₀ (by norm_num)
  have hY_0 : 0 < balancingAlpha ^ n₂ / (4 * Real.sqrt 2) := by positivity
  have hY_lt : balancingAlpha ^ n₂ / (4 * Real.sqrt 2) < (6 / 5 : ℝ) * M₀ := by
    rw [div_lt_iff₀ (by positivity)]
    have h4s2 : (5 : ℝ) < 4 * Real.sqrt 2 := by linarith [sqrt_two_gt_1414213]
    have h0 : 0 < balancingAlpha ^ n₂ := by positivity
    nlinarith
  have hnum_abs : |balancingAlpha ^ n₁ / (4 * Real.sqrt 2) - (2 : ℝ) ^ a₁ - (2 : ℝ) ^ a₂| <
      (6 / 5 : ℝ) * M₀ := abs_lt.mpr ⟨by linarith, by linarith⟩
  set R : ℝ := max (((2 : ℝ) ^ (a₁ - a₃))⁻¹) ((balancingAlpha ^ (n₁ - n₂))⁻¹)
  have hQ_sub : |Q - 1| < (1357 / 100 : ℝ) * R := by
    have hrew : 1 - Q = (balancingAlpha ^ n₁ / (4 * Real.sqrt 2) - (2 : ℝ) ^ a₁ -
        (2 : ℝ) ^ a₂) / (balancingAlpha ^ n₁ / (4 * Real.sqrt 2)) := by
      dsimp only [Q]
      have hαne : balancingAlpha ^ n₁ ≠ 0 := by positivity
      have h4ne : (4 * Real.sqrt 2 : ℝ) ≠ 0 := by positivity
      field_simp; linear_combination -4 * Real.sqrt 2 * h2sum
    rw [abs_sub_comm, hrew, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < balancingAlpha ^ n₁ / (4 * Real.sqrt 2))]
    refine (div_lt_div_of_pos_right hnum_abs (by positivity)).trans_le ?_
    dsimp only [M₀]
    rcases le_total ((2 : ℝ) ^ a₃) (balancingAlpha ^ n₂) with hmax | hmax
    · rw [max_eq_right hmax]
      have hn_eq : balancingAlpha ^ n₁ =
          balancingAlpha ^ n₂ * balancingAlpha ^ (n₁ - n₂) := by
        rw [← pow_add, Nat.add_sub_of_le hn21]
      have hquot : (6 / 5 : ℝ) * balancingAlpha ^ n₂ /
          (balancingAlpha ^ n₁ / (4 * Real.sqrt 2)) =
          (24 / 5 : ℝ) * Real.sqrt 2 * (balancingAlpha ^ (n₁ - n₂))⁻¹ := by
        rw [hn_eq]
        have hn2_ne : balancingAlpha ^ n₂ ≠ 0 := by positivity
        have hdn_ne : balancingAlpha ^ (n₁ - n₂) ≠ 0 := by positivity
        have h4ne : (4 * Real.sqrt 2 : ℝ) ≠ 0 := by positivity
        field_simp; ring
      rw [hquot]; exact mul_le_mul (by linarith [sqrt_two_lt_1414214]) (le_max_right _ _)
        (by positivity) (by norm_num)
    · rw [max_eq_left hmax]
      have ha_eq : (2 : ℝ) ^ a₁ = (2 : ℝ) ^ a₃ * (2 : ℝ) ^ (a₁ - a₃) := by
        rw [← pow_add, Nat.add_sub_of_le ha31]
      have hle_den : (6 / 5 : ℝ) * (2 : ℝ) ^ a₃ / (balancingAlpha ^ n₁ / (4 * Real.sqrt 2)) ≤
          (6 / 5 : ℝ) * (2 : ℝ) ^ a₃ / ((2 : ℝ) ^ a₁ / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hdiv_gt.le
      have hquot : (6 / 5 : ℝ) * (2 : ℝ) ^ a₃ / ((2 : ℝ) ^ a₁ / 2) =
          (12 / 5 : ℝ) * ((2 : ℝ) ^ (a₁ - a₃))⁻¹ := by
        rw [ha_eq]
        have h2a3_ne : (2 : ℝ) ^ a₃ ≠ 0 := by positivity
        have hd3_ne : (2 : ℝ) ^ (a₁ - a₃) ≠ 0 := by positivity
        field_simp; ring
      refine hle_den.trans ?_; rw [hquot]
      exact mul_le_mul (by norm_num) (le_max_left _ _) (by positivity) (by norm_num)
  have hR_le : R ≤ ((2 : ℝ) ^ 5)⁻¹ := inv_pow_max_le hda3 hdn
  have hy_half : (1357 / 100 : ℝ) * R ≤ 1 / 2 := by norm_num at hR_le; linarith
  have hA : 2 * (1357 / 100 : ℝ) / Real.log 2 ≤ 40 := by
    rw [div_le_iff₀ hl2_pos]; linarith [log_two_gt_693147]
  obtain ⟨hne, hlt⟩ := log_div_log_two_bound hQ_pos hQ_ne (by positivity) hQ_sub hy_half hA
  have hne' : -(Real.log Q / Real.log 2) ≠ 0 := neg_ne_zero.mpr hne
  have hlt' : |-(Real.log Q / Real.log 2)| < 40 * R := by rwa [abs_neg]
  rw [hlogQ_eq] at hne' hlt'
  refine ⟨hne', hlt'.trans_eq ?_⟩
  dsimp only [R]; rw [inv_pow_eq_rpow_neg (by norm_num), inv_pow_eq_rpow_neg hα_pos.le]

private lemma linearForm_step46 {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) {C A : ℝ} (hC : (2 : ℝ) ^ a₃ + 1 / 5 ≤ C)
    (hC_pos : 0 < C) (hhalf : 3 * balancingAlpha * C * (balancingAlpha ^ n₁)⁻¹ ≤ 1 / 2)
    (hA : 6 * balancingAlpha * C / Real.log 2 ≤ A) :
    (n₂ : ℝ) * tauBalancing - (a₂ : ℝ) +
        (fAlphaLog (n₁ - n₂) - gTwoLog (a₁ - a₂)) ≠ 0 ∧
      |(n₂ : ℝ) * tauBalancing - (a₂ : ℝ) +
        (fAlphaLog (n₁ - n₂) - gTwoLog (a₁ - a₂))| <
        A * balancingAlpha ^ (-(n₁ : ℝ)) := by
  have hbinet := binet_sum_eq h
  obtain ⟨herr0, herr⟩ := beta_sum_div_bounds h
  have ha1_gt := alpha_pow_div_lt_two_pow h
  rw [isBalancingThreePowTwoSol_iff] at h
  rcases h with ⟨hn21, _, ha21, -⟩
  have hα_pos : 0 < balancingAlpha := balancingAlpha_pos
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set dn := n₁ - n₂; set d := a₁ - a₂
  set Q : ℝ := balancingAlpha ^ n₂ * (1 + balancingAlpha ^ dn) /
      (4 * Real.sqrt 2 * ((2 : ℝ) ^ a₂ * ((2 : ℝ) ^ d + 1)))
  have hQ_pos : 0 < Q := by positivity
  have hnum_eq : balancingAlpha ^ n₂ * (1 + balancingAlpha ^ dn) =
      balancingAlpha ^ n₁ + balancingAlpha ^ n₂ := by
    rw [mul_add, mul_one, ← pow_add, Nat.add_sub_of_le hn21, add_comm]
  have h2sum : (2 : ℝ) ^ a₂ * ((2 : ℝ) ^ d + 1) = (2 : ℝ) ^ a₁ + (2 : ℝ) ^ a₂ := by
    rw [mul_add, mul_one, ← pow_add, Nat.add_sub_of_le ha21]
  have hQ_sub_eq : Q - 1 =
      ((2 : ℝ) ^ a₃ + (balancingBeta ^ n₁ + balancingBeta ^ n₂) / (4 * Real.sqrt 2)) /
        ((2 : ℝ) ^ a₁ + (2 : ℝ) ^ a₂) := by
    dsimp only [Q]; rw [hnum_eq, h2sum]
    have h4ne : (4 * Real.sqrt 2 : ℝ) ≠ 0 := by positivity
    have hden1 : (2 : ℝ) ^ a₁ + (2 : ℝ) ^ a₂ ≠ 0 := by positivity
    field_simp at hbinet ⊢; linarith
  have hQ_sub_pos : 0 < Q - 1 := by rw [hQ_sub_eq]; positivity
  have hlogQ_eq : Real.log Q / Real.log 2 =
      (n₂ : ℝ) * tauBalancing - (a₂ : ℝ) + (fAlphaLog dn - gTwoLog d) := by
    dsimp only [Q]
    rw [show 4 * Real.sqrt 2 * ((2 : ℝ) ^ a₂ * ((2 : ℝ) ^ d + 1)) =
        (2 : ℝ) ^ a₂ * (4 * Real.sqrt 2 * ((2 : ℝ) ^ d + 1)) by ring,
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      ← log_balancingAlpha_div_log_two, fAlphaLog_def, gTwoLog_def,
      ← balancingAlpha_def]
    field_simp [hl2_pos.ne']; ring
  have hQ_sub_lt : |Q - 1| < 3 * balancingAlpha * C * (balancingAlpha ^ n₁)⁻¹ := by
    rw [abs_of_pos hQ_sub_pos, hQ_sub_eq]
    have htop : (2 : ℝ) ^ a₃ +
        (balancingBeta ^ n₁ + balancingBeta ^ n₂) / (4 * Real.sqrt 2) < C := by linarith
    have hbot : balancingAlpha ^ n₁ / (3 * balancingAlpha) <
        (2 : ℝ) ^ a₁ + (2 : ℝ) ^ a₂ := by
      have hp2 : (0 : ℝ) < (2 : ℝ) ^ a₂ := by positivity
      linarith
    calc ((2 : ℝ) ^ a₃ +
          (balancingBeta ^ n₁ + balancingBeta ^ n₂) / (4 * Real.sqrt 2)) /
          ((2 : ℝ) ^ a₁ + (2 : ℝ) ^ a₂)
        < C / ((2 : ℝ) ^ a₁ + (2 : ℝ) ^ a₂) := div_lt_div_of_pos_right htop (by positivity)
      _ < C / (balancingAlpha ^ n₁ / (3 * balancingAlpha)) :=
          div_lt_div_of_pos_left hC_pos (by positivity) hbot
      _ = 3 * balancingAlpha * C * (balancingAlpha ^ n₁)⁻¹ := by
          have hαne : balancingAlpha ≠ 0 := hα_pos.ne'
          have hn1ne : balancingAlpha ^ n₁ ≠ 0 := by positivity
          field_simp
  have hA' : 2 * (3 * balancingAlpha * C) / Real.log 2 ≤ A := by
    rw [show 2 * (3 * balancingAlpha * C) = 6 * balancingAlpha * C by ring]; exact hA
  obtain ⟨hne, hlt⟩ := log_div_log_two_bound hQ_pos (by linarith) (by positivity) hQ_sub_lt
    hhalf hA'
  rw [hlogQ_eq] at hne hlt
  exact ⟨hne, hlt.trans_eq (by rw [inv_pow_eq_rpow_neg hα_pos.le])⟩

/-! ### Pass 1: Reduction from `n₁ < 79 * 10 ^ 58` to `n₁ ≤ 167` -/

private lemma first_exp_ge_of_first_ge {n₁ n₂ a₁ a₂ a₃ N A₀ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃)
    (hn₁ : N + 1 ≤ n₁) (hcert : 1098613 + (A₀ - 1) * 693148 ≤ N * 1762747) :
    A₀ ≤ a₁ := by
  rcases Nat.eq_zero_or_pos A₀ with rfl | hA0_pos
  · exact Nat.zero_le a₁
  · have hsub := h.sub_one_lt_div_log_balancingAlpha
    have hlα_pos : 0 < Real.log balancingAlpha := log_balancingAlpha_pos
    have hmul : ((n₁ : ℝ) - 1) * Real.log balancingAlpha <
        Real.log 3 + (a₁ : ℝ) * Real.log 2 := by
      have h1 := mul_lt_mul_of_pos_right hsub hlα_pos
      have hne : Real.log balancingAlpha ≠ 0 := hlα_pos.ne'
      have hrhs : (Real.log 3 / Real.log balancingAlpha +
          (a₁ : ℝ) * (Real.log 2 / Real.log balancingAlpha)) *
          Real.log balancingAlpha = Real.log 3 + (a₁ : ℝ) * Real.log 2 := by field_simp
      linarith
    have hlα_lb : (1762747 : ℝ) / 1000000 < Real.log balancingAlpha := by
      rw [balancingAlpha_def]; exact log_three_add_sqrt_eight_gt
    have hnR : (N : ℝ) ≤ (n₁ : ℝ) - 1 := by
      have : ((N + 1 : ℕ) : ℝ) ≤ (n₁ : ℝ) := Nat.cast_le.mpr hn₁
      push_cast at this; linarith
    have hcertR : (1098613 : ℝ) + ((A₀ - 1 : ℕ) : ℝ) * 693148 ≤ (N : ℝ) * 1762747 := by
      exact_mod_cast hcert
    by_contra! hlt
    have ha1_le : a₁ ≤ A₀ - 1 := by omega
    have ha1R : (a₁ : ℝ) ≤ ((A₀ - 1 : ℕ) : ℝ) := Nat.cast_le.mpr ha1_le
    nlinarith [log_three_lt_1098613, log_two_lt_693148]

private lemma first_exp_ge_424_of_ge_168 {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) (hn₁ : 168 ≤ n₁) : 424 ≤ a₁ :=
  first_exp_ge_of_first_ge h hn₁ (by decide)

private lemma third_exp_le_199_of_lt_matveev {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) (hM : n₁ < 79 * 10 ^ 58) : a₃ ≤ 199 := by
  have hp : 2 ^ a₃ ≤ 2 * n₁ := h.two_pow_third_le_two_mul
  have hbound : 2 * (79 * 10 ^ 58) ≤ 2 ^ 200 := by decide
  have ha3 : a₃ < 200 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  omega

private lemma tau_err_q126 :
    ((79 * 10 ^ 58 : ℕ) : ℝ) *
      |tauBalancing * (tauConvQ126 : ℝ) - (tauConvP126 : ℝ)| < 3 / 10000 := by
  rw [show ((79 * 10 ^ 58 : ℕ) : ℝ) = (79 : ℝ) * 10 ^ 58 by norm_num]
  exact abs_tauBalancing_mul_q126_sub_lt

private lemma tau_err_q128 :
    ((79 * 10 ^ 58 : ℕ) : ℝ) *
      |tauBalancing * (tauConvQ128 : ℝ) - (tauConvP128 : ℝ)| < 5 / 100000 := by
  rw [show ((79 * 10 ^ 58 : ℕ) : ℝ) = (79 : ℝ) * 10 ^ 58 by norm_num]
  exact abs_tauBalancing_mul_q128_sub_lt

private lemma pass1_step1 {n₁ n₂ a₁ a₂ a₃ : ℕ} (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃)
    (hn₁ : 168 ≤ n₁) (hM : n₁ < 79 * 10 ^ 58) : a₁ - a₂ ≤ 214 ∨ n₁ - n₂ ≤ 84 := by
  by_contra! hbad; rcases hbad with ⟨hda, hdn⟩
  have ha1 : 424 ≤ a₁ := first_exp_ge_424_of_ge_168 h hn₁
  obtain ⟨hne, hlt⟩ := linearForm_step1 h (by omega) (by omega)
  have hμ : (3 / 10000 : ℝ) + 499 / 1000 ≤
      Real.distInt ((-5 / 2 : ℝ) * (tauConvQ126 : ℝ)) := by
    linarith [half_le_distInt_neg_five_halves_mul
      (q := tauConvQ126) (by rw [tauConvQ126_def])]
  exact elim_bd_max (M := 79 * 10 ^ 58) (K₁ := 215) (K₂ := 85) (by decide)
    exists_convs_tauBalancing_126 (by rw [tauConvQ126_def]; decide)
    (by omega) (by omega) (by omega) (by decide) (by omega) (by decide) (by omega)
    (by norm_num) (by norm_num) tau_err_q126 hμ
    (by rw [tauConvQ126_def]; norm_num) (by rw [tauConvQ126_def]; norm_num) hne hlt

private lemma pass1_da_le_219 {n₁ n₂ a₁ a₂ a₃ : ℕ} (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃)
    (hn₁ : 168 ≤ n₁) (hM : n₁ < 79 * 10 ^ 58) : a₁ - a₂ ≤ 219 := by
  rcases pass1_step1 h hn₁ hM with hda | hdn
  · omega
  · by_contra! hda_gt
    have ha1 : 424 ≤ a₁ := first_exp_ge_424_of_ge_168 h hn₁
    have hn21 : n₂ ≤ n₁ := (isBalancingThreePowTwoSol_iff.mp h).1
    obtain ⟨hne, hlt⟩ := linearForm_step5 h (by omega)
    have hd_mu := le_distInt_fAlpha_sub_five_halves (n₁ - n₂) (q := tauConvQ126)
      (fuel := 7) (len := 85) (num := 10) (den := 10000) (by decide) (by decide) (by omega)
      (by decide) (by rw [muScale_def]; decide)
    exact elim_bd (M := 79 * 10 ^ 58) (K := 220) (B₀ := 2) (ε₀ := 7 / 10000) (by decide)
      exists_convs_tauBalancing_126 (by rw [tauConvQ126_def]; decide)
      (by omega) (by omega) (by omega) (by decide) (by omega)
      (by norm_num) (by norm_num) (le_refl 2) (by norm_num)
      tau_err_q126 (by linarith) (by rw [tauConvQ126_def]; norm_num) hne hlt

private lemma pass1_dn_le_86 {n₁ n₂ a₁ a₂ a₃ : ℕ} (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃)
    (hn₁ : 168 ≤ n₁) (hM : n₁ < 79 * 10 ^ 58) : n₁ - n₂ ≤ 86 := by
  have ha1 : 424 ≤ a₁ := first_exp_ge_424_of_ge_168 h hn₁
  have ha3 : a₃ ≤ 199 := third_exp_le_199_of_lt_matveev h hM
  have hda : a₁ - a₂ ≤ 219 := pass1_da_le_219 h hn₁ hM
  have ha21 : a₂ ≤ a₁ := (isBalancingThreePowTwoSol_iff.mp h).2.2.1
  by_contra! hdn_gt
  obtain ⟨hne, hlt⟩ := linearForm_step2 h (by omega) (by omega)
  have hd_mu := le_distInt_neg_gTwo (a₁ - a₂) (q := tauConvQ126)
    (fuel := 8) (len := 220) (num := 39) (den := 10000) (by decide) (by decide) (by omega)
    (by decide) (by rw [muScale_def]; decide)
  exact elim_bd_max (M := 79 * 10 ^ 58) (K₁ := 220) (K₂ := 87) (ε₀ := 36 / 10000) (by decide)
    exists_convs_tauBalancing_126 (by rw [tauConvQ126_def]; decide)
    (by omega) (by omega) (by omega) (by decide) (by omega) (by decide) (by omega)
    (by norm_num) (by norm_num) tau_err_q126 (by linarith)
    (by rw [tauConvQ126_def]; norm_num) (by rw [tauConvQ126_def]; norm_num) hne hlt

/-- **First-pass Baker--Davenport reduction**: every non-negative integer solution
$(n_1, n_2, a_1, a_2, a_3)$ of $B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$ with $n_2 \le n_1$,
$a_3 \le a_2 \le a_1$, and $n_1 < 79 \cdot 10^{58}$ satisfies $n_1 \le 167$. -/
theorem IsBalancingThreePowTwoSol.first_le_one_six_seven_of_lt_matveev_bound {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) (hM : n₁ < 79 * 10 ^ 58) : n₁ ≤ 167 := by
  by_contra! hn₁
  have ha1 : 424 ≤ a₁ := first_exp_ge_424_of_ge_168 h hn₁
  have ha3 : a₃ ≤ 199 := third_exp_le_199_of_lt_matveev h hM
  have hda : a₁ - a₂ ≤ 219 := pass1_da_le_219 h hn₁ hM
  have hdn : n₁ - n₂ ≤ 86 := pass1_dn_le_86 h hn₁ hM
  have hn21 : n₂ ≤ n₁ := (isBalancingThreePowTwoSol_iff.mp h).1
  have ha21 : a₂ ≤ a₁ := (isBalancingThreePowTwoSol_iff.mp h).2.2.1
  have ha3R : (2 : ℝ) ^ a₃ + 1 / 5 ≤ (158 : ℝ) * 10 ^ 58 := by
    have hp : (2 : ℝ) ^ a₃ ≤ (2 : ℝ) ^ 199 := pow_le_pow_right₀ (by norm_num) ha3
    have hp199 : (2 : ℝ) ^ 199 + 1 / 5 ≤ (158 : ℝ) * 10 ^ 58 := by norm_num
    linarith
  have hhalf : 3 * balancingAlpha * ((158 : ℝ) * 10 ^ 58) *
      (balancingAlpha ^ n₁)⁻¹ ≤ 1 / 2 := by
    have hpow : (582 / 100 : ℝ) ^ 168 ≤ balancingAlpha ^ n₁ :=
      (pow_le_pow_left₀ (by norm_num) balancingAlpha_ge_frac 168).trans
        (pow_le_pow_right₀ one_lt_balancingAlpha.le hn₁)
    have hnum : 2 * (3 * balancingAlpha * ((158 : ℝ) * 10 ^ 58)) ≤ (582 / 100 : ℝ) ^ 168 := by
      have hc : 2 * (3 * (583 / 100 : ℝ) * ((158 : ℝ) * 10 ^ 58)) ≤ (582 / 100 : ℝ) ^ 168 := by
        norm_num
      have h583 : balancingAlpha ≤ 583 / 100 := by linarith [balancingAlpha_lt_d2]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h583 (by norm_num)) (by positivity))
        (by norm_num)).trans hc
    rw [mul_inv_le_iff₀ (by positivity)]; linarith
  have hA : 6 * balancingAlpha * ((158 : ℝ) * 10 ^ 58) / Real.log 2 ≤
      (101 : ℝ) * 79 * 10 ^ 58 := by
    rw [div_le_iff₀ (Real.log_pos (by norm_num))]
    have hα : balancingAlpha ≤ 583 / 100 := by linarith [balancingAlpha_lt_d2]
    have hl2 : (693147 : ℝ) / 1000000 ≤ Real.log 2 := log_two_gt_693147.le
    calc 6 * balancingAlpha * ((158 : ℝ) * 10 ^ 58)
        ≤ 6 * (583 / 100 : ℝ) * ((158 : ℝ) * 10 ^ 58) := by gcongr
      _ ≤ (101 : ℝ) * 79 * 10 ^ 58 * (693147 / 1000000) := by norm_num
      _ ≤ (101 : ℝ) * 79 * 10 ^ 58 * Real.log 2 := by gcongr
  obtain ⟨hne, hlt⟩ := linearForm_step46 h ha3R (by norm_num) hhalf hA
  rcases pass1_step46_distInt_or hda hdn with h126 | h128
  · exact elim_bd (M := 79 * 10 ^ 58) (K := 168) (B₀ := 582 / 100) (ε₀ := 1 / 10000)
      (by decide) exists_convs_tauBalancing_126 (by rw [tauConvQ126_def]; decide)
      (by omega) (by omega) (by omega) (by decide) hn₁
      (by norm_num) (by norm_num) balancingAlpha_ge_frac (by norm_num)
      tau_err_q126 (by linarith) (by rw [tauConvQ126_def]; norm_num) hne hlt
  · exact elim_bd (M := 79 * 10 ^ 58) (K := 168) (B₀ := 582 / 100) (ε₀ := 2 / 100)
      (by decide) exists_convs_tauBalancing_128 (by rw [tauConvQ128_def]; decide)
      (by omega) (by omega) (by omega) (by decide) hn₁
      (by norm_num) (by norm_num) balancingAlpha_ge_frac (by norm_num)
      tau_err_q128 (by linarith) (by rw [tauConvQ128_def]; norm_num) hne hlt

/-! ### Pass 2: Reduction from `n₁ ≤ 167` to `n₁ ≤ 15` -/

private lemma first_exp_ge_37_of_ge_16 {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) (hn₁ : 16 ≤ n₁) : 37 ≤ a₁ :=
  first_exp_ge_of_first_ge h hn₁ (by decide)

private lemma third_exp_le_8_of_le_167 {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) (hM : n₁ ≤ 167) : a₃ ≤ 8 := by
  have hp : 2 ^ a₃ ≤ 2 * n₁ := h.two_pow_third_le_two_mul
  have ha3 : a₃ < 9 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega : 2 ^ a₃ < 2 ^ 9)
  omega

private lemma tau_err_q8 :
    ((167 : ℕ) : ℝ) * |tauBalancing * (tauConvQ8 : ℝ) - (tauConvP8 : ℝ)| <
      102 / 10000 := by
  rw [tauConvQ8_def, tauConvP8_def]; push_cast
  linarith [abs_tauBalancing_mul_2749_sub_lt]

private lemma tau_err_q13 :
    ((167 : ℕ) : ℝ) * |tauBalancing * (tauConvQ13 : ℝ) - (tauConvP13 : ℝ)| <
      1 / 1000 := by
  rw [tauConvQ13_def, tauConvP13_def]; push_cast
  linarith [abs_tauBalancing_mul_1908095_sub_lt]

private lemma pass2_step1 {n₁ n₂ a₁ a₂ a₃ : ℕ} (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃)
    (hn₁ : 16 ≤ n₁) (hM : n₁ ≤ 167) : a₁ - a₂ ≤ 19 ∨ n₁ - n₂ ≤ 7 := by
  by_contra! hbad; rcases hbad with ⟨hda, hdn⟩
  have ha1 : 37 ≤ a₁ := first_exp_ge_37_of_ge_16 h hn₁
  obtain ⟨hne, hlt⟩ := linearForm_step1 h (by omega) (by omega)
  have hμ : (102 / 10000 : ℝ) + 48 / 100 ≤
      Real.distInt ((-5 / 2 : ℝ) * (tauConvQ8 : ℝ)) := by
    linarith [half_le_distInt_neg_five_halves_mul
      (q := tauConvQ8) (by rw [tauConvQ8_def])]
  exact elim_bd_max (M := 167) (K₁ := 20) (K₂ := 8) (by decide)
    exists_convs_tauBalancing_8 (by rw [tauConvQ8_def]; decide)
    (by omega) (by omega) hM (by decide) (by omega) (by decide) (by omega)
    (by norm_num) (by norm_num) tau_err_q8 hμ
    (by rw [tauConvQ8_def]; norm_num) (by rw [tauConvQ8_def]; norm_num) hne hlt

private lemma pass2_da_le_19 {n₁ n₂ a₁ a₂ a₃ : ℕ} (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃)
    (hn₁ : 16 ≤ n₁) (hM : n₁ ≤ 167) : a₁ - a₂ ≤ 19 := by
  rcases pass2_step1 h hn₁ hM with hda | hdn
  · exact hda
  · by_contra! hda_gt
    have ha1 : 37 ≤ a₁ := first_exp_ge_37_of_ge_16 h hn₁
    have hn21 : n₂ ≤ n₁ := (isBalancingThreePowTwoSol_iff.mp h).1
    obtain ⟨hne, hlt⟩ := linearForm_step5 h (by omega)
    have hd_mu := le_distInt_fAlpha_sub_five_halves (n₁ - n₂) (q := tauConvQ8)
      (fuel := 3) (len := 8) (num := 6) (den := 100) (by decide) (by decide) (by omega)
      (by decide) (by rw [muScale_def]; decide)
    exact elim_bd (M := 167) (K := 20) (B₀ := 2) (ε₀ := 4 / 100) (by decide)
      exists_convs_tauBalancing_8 (by rw [tauConvQ8_def]; decide)
      (by omega) (by omega) (by omega) (by decide) (by omega)
      (by norm_num) (by norm_num) (le_refl 2) (by norm_num)
      tau_err_q8 (by linarith) (by rw [tauConvQ8_def]; norm_num) hne hlt

private lemma pass2_dn_le_10 {n₁ n₂ a₁ a₂ a₃ : ℕ} (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃)
    (hn₁ : 16 ≤ n₁) (hM : n₁ ≤ 167) : n₁ - n₂ ≤ 10 := by
  have ha1 : 37 ≤ a₁ := first_exp_ge_37_of_ge_16 h hn₁
  have ha3 : a₃ ≤ 8 := third_exp_le_8_of_le_167 h hM
  have hda : a₁ - a₂ ≤ 19 := pass2_da_le_19 h hn₁ hM
  have ha21 : a₂ ≤ a₁ := (isBalancingThreePowTwoSol_iff.mp h).2.2.1
  by_contra! hdn_gt
  obtain ⟨hne, hlt⟩ := linearForm_step2 h (by omega) (by omega)
  have hd_mu := le_distInt_neg_gTwo (a₁ - a₂) (q := tauConvQ8)
    (fuel := 5) (len := 20) (num := 108) (den := 10000) (by decide) (by decide) (by omega)
    (by decide) (by rw [muScale_def]; decide)
  exact elim_bd_max (M := 167) (K₁ := 28) (K₂ := 11) (ε₀ := 6 / 10000) (by decide)
    exists_convs_tauBalancing_8 (by rw [tauConvQ8_def]; decide)
    (by omega) (by omega) hM (by decide) (by omega) (by decide) (by omega)
    (by norm_num) (by norm_num) tau_err_q8 (by linarith)
    (by rw [tauConvQ8_def]; norm_num) (by rw [tauConvQ8_def]; norm_num) hne hlt

private def checkPass2PairAt (fL fU : ℤ) (d : ℕ) : Bool :=
  let L := fL - gTwoLogUpper d
  let U := fU - gTwoLogLower d
  checkDistMargin L U tauConvQ8 ((16 * muScale) / 1000 + 1) ||
    checkDistMargin L U tauConvQ13 ((21 * muScale) / 1000 + 1)

private def checkPass2Dn (dn : ℕ) : Bool :=
  checkTree (checkPass2PairAt (fAlphaLogLower dn) (fAlphaLogUpper dn)) 5 0 20

private lemma pass2_step46_distInt_or {d dn : ℕ} (hd : d ≤ 19) (hdn : dn ≤ 10) :
    (16 : ℝ) / 1000 ≤ Real.distInt ((fAlphaLog dn - gTwoLog d) * (tauConvQ8 : ℝ)) ∨
      (21 : ℝ) / 1000 ≤
        Real.distInt ((fAlphaLog dn - gTwoLog d) * (tauConvQ13 : ℝ)) := by
  have hcert : checkTree checkPass2Dn 4 0 11 = true := by decide
  have hdn_ok := of_checkTree_true hcert (by decide) (Nat.zero_le dn) (by omega)
  simp only [checkPass2Dn] at hdn_ok
  have hk := of_checkTree_true hdn_ok (by decide) (Nat.zero_le d) (by omega)
  simp only [checkPass2PairAt, Bool.or_eq_true] at hk
  rcases hk with h8 | h13
  · exact Or.inl (le_distInt_sub_of_checkDistMargin (by decide) h8
      (by rw [muScale_def]; decide))
  · exact Or.inr (le_distInt_sub_of_checkDistMargin (by decide) h13
      (by rw [muScale_def]; decide))

/-- **Two-pass Baker--Davenport reduction**: every non-negative integer solution
$(n_1, n_2, a_1, a_2, a_3)$ of $B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$ with $n_2 \le n_1$,
$a_3 \le a_2 \le a_1$, and $n_1 < 79 \cdot 10^{58}$ satisfies $n_1 \le 15$. -/
theorem IsBalancingThreePowTwoSol.first_le_fifteen_of_lt_matveev_bound {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) (hM : n₁ < 79 * 10 ^ 58) : n₁ ≤ 15 := by
  have h167 : n₁ ≤ 167 := h.first_le_one_six_seven_of_lt_matveev_bound hM
  by_contra! hn₁
  have ha1 : 37 ≤ a₁ := first_exp_ge_37_of_ge_16 h hn₁
  have ha3 : a₃ ≤ 8 := third_exp_le_8_of_le_167 h h167
  have hda : a₁ - a₂ ≤ 19 := pass2_da_le_19 h hn₁ h167
  have hdn : n₁ - n₂ ≤ 10 := pass2_dn_le_10 h hn₁ h167
  have hn21 : n₂ ≤ n₁ := (isBalancingThreePowTwoSol_iff.mp h).1
  have ha21 : a₂ ≤ a₁ := (isBalancingThreePowTwoSol_iff.mp h).2.2.1
  have ha3R : (2 : ℝ) ^ a₃ + 1 / 5 ≤ 257 := by
    have hp : (2 : ℝ) ^ a₃ ≤ (2 : ℝ) ^ 8 := pow_le_pow_right₀ (by norm_num) ha3
    norm_num at hp; linarith
  have hhalf : 3 * balancingAlpha * 257 * (balancingAlpha ^ n₁)⁻¹ ≤ 1 / 2 := by
    have hpow : (582 / 100 : ℝ) ^ 16 ≤ balancingAlpha ^ n₁ :=
      (pow_le_pow_left₀ (by norm_num) balancingAlpha_ge_frac 16).trans
        (pow_le_pow_right₀ one_lt_balancingAlpha.le hn₁)
    have h1 : 3 * balancingAlpha * 257 ≤ 4500 := by linarith [balancingAlpha_lt_d2]
    have h2 : (9000 : ℝ) ≤ (582 / 100 : ℝ) ^ 16 := by norm_num
    rw [mul_inv_le_iff₀ (by positivity)]; linarith
  have hA : 6 * balancingAlpha * 257 / Real.log 2 ≤ 13000 := by
    rw [div_le_iff₀ (Real.log_pos (by norm_num))]
    nlinarith [balancingAlpha_lt_d2, log_two_gt_693147]
  obtain ⟨hne, hlt⟩ := linearForm_step46 h ha3R (by norm_num) hhalf hA
  rcases pass2_step46_distInt_or hda hdn with h8 | h13
  · exact elim_bd (M := 167) (K := 16) (B₀ := 582 / 100) (ε₀ := 5 / 1000) (by decide)
      exists_convs_tauBalancing_8 (by rw [tauConvQ8_def]; decide)
      (by omega) (by omega) (by omega) (by decide) hn₁
      (by norm_num) (by norm_num) balancingAlpha_ge_frac (by norm_num)
      tau_err_q8 (by linarith) (by rw [tauConvQ8_def]; norm_num) hne hlt
  · exact elim_bd (M := 167) (K := 16) (B₀ := 582 / 100) (ε₀ := 2 / 100) (by decide)
      exists_convs_tauBalancing_13 (by rw [tauConvQ13_def]; decide)
      (by omega) (by omega) (by omega) (by decide) hn₁
      (by norm_num) (by norm_num) balancingAlpha_ge_frac (by norm_num)
      tau_err_q13 (by linarith) (by rw [tauConvQ13_def]; norm_num) hne hlt

/-- **Concluding bound reduction ($n_1 < 86$)**: every non-negative integer solution
$(n_1, n_2, a_1, a_2, a_3)$ of $B_{n_1} + B_{n_2} = 2^{a_1} + 2^{a_2} + 2^{a_3}$ with $n_2 \le n_1$,
$a_3 \le a_2 \le a_1$, and $n_1 < 79 \cdot 10^{58}$ satisfies $n_1 < 86$. -/
theorem IsBalancingThreePowTwoSol.first_lt_eighty_six_of_lt_matveev_bound {n₁ n₂ a₁ a₂ a₃ : ℕ}
    (h : IsBalancingThreePowTwoSol n₁ n₂ a₁ a₂ a₃) (hM : n₁ < 79 * 10 ^ 58) : n₁ < 86 :=
  lt_of_le_of_lt (h.first_le_fifteen_of_lt_matveev_bound hM) (by decide)

end Papers.arxiv_2212_06372
