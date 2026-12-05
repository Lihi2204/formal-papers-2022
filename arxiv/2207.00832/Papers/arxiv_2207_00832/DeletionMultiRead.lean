module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongsheng Wu, Xiande Zhang, "Balanced
   reconstruction codes for single edits", arXiv:2207.00832 (v1),
   https://arxiv.org/abs/2207.00832. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00832.Defs
public import Papers.arxiv_2207_00832.SubstitutionAndBalls
public import Papers.arxiv_2207_00832.ConfusabilityBounds
public import Papers.arxiv_2207_00832.DeletionInsertionIntersections
public import Papers.arxiv_2207_00832.CombinedBallIntersections
public import Papers.arxiv_2207_00832.PeriodicFreeWords
public import Papers.arxiv_2207_00832.DeletionSingleRead
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log

/-!
# Multi-Read Balanced Reconstruction for Deletion and Insertion Channels

Formalizes Section 3.2 (`main.tex:651-689`) of Wu and Zhang (`arXiv:2207.00832v1`), establishing
the optimal redundancy characterizations for $B^{\mathrm{D}}$, $B^{\mathrm{I}}$, and
$B^{\mathrm{DI}}$ at multi-read thresholds $N \ge 2$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_00832.c2Code`: the modular inversion code $\mathcal{C}_2(n, t, P)$
  inside $\mathcal{R}_2^b(n, 2, P)$.
- `Papers.arxiv_2207_00832.c2Code_isBalancedReconstructionCode_D_I`,
  `Papers.arxiv_2207_00832.c2Code_isBalancedReconstructionCode_DI`: reconstruction guarantees for
  $N = 2$ on $B^{\mathrm{D}}, B^{\mathrm{I}}$ and $N \in \{3, 4\}$ on $B^{\mathrm{DI}}$.
- `Papers.arxiv_2207_00832.exists_c2Code_card_ge`,
  `Papers.arxiv_2207_00832.exists_c2Code_redundancy_le`,
  `Papers.arxiv_2207_00832.optBalancedRedundancy_D_I_two_upper_bound`: pigeonhole cardinality
  and redundancy upper bounds using $P = 2\lceil \log_2 n \rceil + 4$.
- `Papers.arxiv_2207_00832.optBalancedRedundancy_D_I_two_lower_bound`,
  `Papers.arxiv_2207_00832.redundancy_D_I_two_isBigO`,
  `Papers.arxiv_2207_00832.redundancy_D_I_characterization`: Theorem .
- `Papers.arxiv_2207_00832.optBalancedRedundancy_DI_two_eq_one`,
  `Papers.arxiv_2207_00832.optBalancedRedundancy_DI_four_eq_three`,
  `Papers.arxiv_2207_00832.redundancy_DI_le_two_bounds`,
  `Papers.arxiv_2207_00832.redundancy_DI_le_two_isBigO`,
  `Papers.arxiv_2207_00832.optBalancedRedundancy_DI_three_four_upper_bound`,
  `Papers.arxiv_2207_00832.redundancy_DI_three_four_isBigO`,
  `Papers.arxiv_2207_00832.redundancy_DI_characterization`: Theorem .

## Source correspondence

- `main.tex:651-673`: optimal redundancy for $B^{\mathrm{D}}$ and
  $B^{\mathrm{I}}$ at $N \ge 2$. In the proof of  (`main.tex:665-667`),
  where $P$ is assumed even and instantiated as $2\lceil \log_2 n \rceil + 3$, we take the even
  parameter $P = 2\lceil \log_2 n \rceil + 4$ so that $2(1 + P / 2) = 2 + P$ holds cleanly.
- `main.tex:677-689`: optimal redundancy for $B^{\mathrm{DI}}$ across
  $N \in \{1, 2\}$, $N \in \{3, 4\}$, and $N \ge 5$.

## Formalization Notes

- `main.tex:664-668, 688`: the proof requires $P$ even and then sets $P = 2\lceil\log_2 n\rceil + 3$
  (`dIRedundancy_proof_param_odd_false`), repaired via $P = 2\lceil\log_2 n\rceil + 4$.
- `main.tex:443, 497`: Theorem  writes unbound $N$ in
  $\rho_b(n, N; B^{\mathrm{D}})$ (`deletion1_counterexample_N_ge_three`).
-/

public section

namespace Papers.arxiv_2207_00832

open Finset

/-! ### 1. Construction $\mathcal{C}_2(n, t, P)$ (`main.tex:664`) -/

/-- The balanced multi-read code $\mathcal{C}_2(n, t, P) =
\{\mathbf{c} \in \mathcal{R}_2^b(n, 2, P) : \mathrm{Inv}(\mathbf{c}) \equiv t
\pmod{1 + P / 2}\}$ (`main.tex:664`). -/
noncomputable def c2Code (n P : ℕ) (t : ZMod (1 + P / 2)) : Finset (Fin n → ZMod 2) :=
  (periodicFreeBalancedWords n 2 P).filter fun c ↦ (inversionCount c : ZMod (1 + P / 2)) = t

theorem c2Code_def (n P : ℕ) (t : ZMod (1 + P / 2)) :
    c2Code n P t =
      (periodicFreeBalancedWords n 2 P).filter fun c ↦
        (inversionCount c : ZMod (1 + P / 2)) = t := by
  unfold c2Code
  rfl

@[simp]
theorem mem_c2Code {n P : ℕ} {t : ZMod (1 + P / 2)} {c : Fin n → ZMod 2} :
    c ∈ c2Code n P t ↔
      c ∈ periodicFreeBalancedWords n 2 P ∧ (inversionCount c : ZMod (1 + P / 2)) = t := by
  simp [c2Code]

/-- Every codeword in $\mathcal{C}_2(n, t, P)$ is balanced. -/
theorem c2Code_subset_balancedWords (n P : ℕ) (t : ZMod (1 + P / 2)) :
    c2Code n P t ⊆ balancedWords n := fun _ hc ↦
  periodicFreeBalancedWords_subset_balancedWords n 2 P (mem_c2Code.mp hc).1

/-! ### 2. Reconstruction guarantees (`main.tex:665-666, 688`) -/

/-- For $P \ge 2$ and $B_2 \in \{B^{\mathrm{D}}, B^{\mathrm{I}}\}$, $\mathcal{C}_2(n, t, P)$
is a balanced $(n, 2; B_2)$-reconstruction code (`main.tex:665-666`). -/
theorem c2Code_isBalancedReconstructionCode_D_I {n P : ℕ} (hP : 2 ≤ P)
    (t : ZMod (1 + P / 2)) {B : EditChannel}
    (hB : B ∈ ({.D, .I} : Finset EditChannel)) :
    IsBalancedReconstructionCode n 2 B (c2Code n P t) := by
  rw [isBalancedReconstructionCode_iff (by omega)]
  refine ⟨c2Code_subset_balancedWords n P t, fun x hx y hy hxy ↦ ?_⟩
  have hx' := mem_c2Code.mp hx
  have hy' := mem_c2Code.mp hy
  have hx_bal := periodicFreeBalancedWords_subset_balancedWords n 2 P hx'.1
  have hy_bal := periodicFreeBalancedWords_subset_balancedWords n 2 P hy'.1
  have hle := ballInterCard_D_I_le_two hB hx_bal hy_bal hxy
  have hmod : (inversionCount x : ZMod (1 + P / 2)) = inversionCount y :=
    hx'.2.trans hy'.2.symm
  have hnotA := not_typeAConfusable_of_inversionCount_mod_eq hx'.1 hP hmod
  have hne2 : B.ballInterCard x y ≠ 2 := by
    intro h2
    rw [ballInterCard_D_I_eq_two_iff hB hx_bal hy_bal hxy] at h2
    exact absurd h2 fun ⟨m, hm⟩ ↦ hnotA m hm
  omega

/-- For $P \ge 2$ and $N \in \{3, 4\}$, $\mathcal{C}_2(n, t, P)$ is a balanced
$(n, N; B^{\mathrm{DI}})$-reconstruction code (`main.tex:688`). -/
theorem c2Code_isBalancedReconstructionCode_DI {n P : ℕ} (hP : 2 ≤ P)
    (t : ZMod (1 + P / 2)) {N : ℕ} (hN : N ∈ ({3, 4} : Finset ℕ)) :
    IsBalancedReconstructionCode n N .DI (c2Code n P t) := by
  have h3 : 3 ≤ N := by
    simp only [mem_insert, mem_singleton] at hN
    omega
  have hD := c2Code_isBalancedReconstructionCode_D_I (n := n) hP t (B := .D) (by simp)
  rw [isBalancedReconstructionCode_iff (by omega)] at hD ⊢
  refine ⟨hD.1, fun x hx y hy hxy ↦ ?_⟩
  rw [ballInterCard_DI_eq_two_mul_D (hD.1 hx) (hD.1 hy) hxy]
  have hlt := hD.2 x hx y hy hxy
  omega

/-! ### 3. Pigeonhole size and redundancy upper bounds (`main.tex:667-670`) -/

/-- Pigeonhole lower bound on $|\mathcal{C}_2(n, t, P)|$ for even $n$ and
$P = 2\lceil \log_2 n \rceil + 4$: there exists $t \in \mathbb{Z}_{1 + P / 2}$ with
$|\mathcal{C}_2(n, t, P)| \ge \binom{n}{n/2} / (2 + P)$ (`main.tex:667-668`). -/
theorem exists_c2Code_card_ge {n : ℕ} (heven : Even n) :
    ∃ t : ZMod (1 + (2 * Nat.clog 2 n + 4) / 2),
      (n.choose (n / 2) : ℝ) / (2 + ((2 * Nat.clog 2 n + 4 : ℕ) : ℝ)) ≤
          ((c2Code n (2 * Nat.clog 2 n + 4) t).card : ℝ) ∧
        1 ≤ (c2Code n (2 * Nat.clog 2 n + 4) t).card := by
  let P : ℕ := 2 * Nat.clog 2 n + 4
  have hnz : NeZero (1 + P / 2) := ⟨by omega⟩
  have hsub : periodicFreeBalancedWords n 2 (2 * Nat.clog 2 n + 3) ⊆
      periodicFreeBalancedWords n 2 P :=
    periodicFreeBalancedWords_mono_m (by omega)
  have hR_lb : (n.choose (n / 2) : ℝ) / 2 ≤ ((periodicFreeBalancedWords n 2 P).card : ℝ) := by
    have h1 := card_periodicFreeBalancedWords_two_clog_ge heven
    have h2 : ((periodicFreeBalancedWords n 2 (2 * Nat.clog 2 n + 3)).card : ℝ) ≤
        ((periodicFreeBalancedWords n 2 P).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    exact h1.trans h2
  have hpart : (periodicFreeBalancedWords n 2 P).card =
      ∑ t : ZMod (1 + P / 2), (c2Code n P t).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext c
      simp only [mem_biUnion, mem_univ, true_and, mem_c2Code]
      exact ⟨fun hc ↦ ⟨_, hc, rfl⟩, fun ⟨_, hc, _⟩ ↦ hc⟩
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro c hca hcb
      exact hab ((mem_c2Code.mp hca).2.symm.trans (mem_c2Code.mp hcb).2)
  have hsumR : ∑ t : ZMod (1 + P / 2), ((c2Code n P t).card : ℝ) =
      ((periodicFreeBalancedWords n 2 P).card : ℝ) := by
    exact_mod_cast hpart.symm
  have hex : ∃ t : ZMod (1 + P / 2),
      (n.choose (n / 2) : ℝ) / (2 + (P : ℝ)) ≤ ((c2Code n P t).card : ℝ) := by
    by_contra hno
    push Not at hno
    have hlt : ∑ t : ZMod (1 + P / 2), ((c2Code n P t).card : ℝ) <
        ∑ _t : ZMod (1 + P / 2), (n.choose (n / 2) : ℝ) / (2 + (P : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty) fun t _ ↦ hno t
    have hmul : (∑ _t : ZMod (1 + P / 2), (n.choose (n / 2) : ℝ) / (2 + (P : ℝ))) =
        (n.choose (n / 2) : ℝ) / 2 := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      have h2eq : (2 : ℝ) * ((1 + P / 2 : ℕ) : ℝ) = 2 + (P : ℝ) := by
        exact_mod_cast (by omega : 2 * (1 + P / 2) = 2 + P)
      rw [← h2eq]
      field_simp
    linarith
  obtain ⟨t, ht⟩ := hex
  have hpos_ch : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
  have hpos_card : (0 : ℝ) < ((c2Code n P t).card : ℝ) :=
    lt_of_lt_of_le (div_pos hpos_ch (by positivity)) ht
  have hcard1 : 1 ≤ (c2Code n P t).card := Nat.cast_pos.mp hpos_card
  exact ⟨t, ht, hcard1⟩

private theorem codeRedundancy_c2Code_le {n P : ℕ} (heven : Even n) (hn : 2 ≤ n)
    {t : ZMod (1 + P / 2)}
    (ht : (n.choose (n / 2) : ℝ) / (2 + (P : ℝ)) ≤ ((c2Code n P t).card : ℝ)) :
    codeRedundancy n (c2Code n P t) ≤
      1 / 2 * Real.logb 2 (n : ℝ) + Real.logb 2 (2 + (P : ℝ)) + 1 / 2 := by
  have hch_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
  have hden_pos : (0 : ℝ) < 2 + (P : ℝ) := by positivity
  have hdiv_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) / (2 + (P : ℝ)) :=
    div_pos hch_pos hden_pos
  have hcard_pos : (0 : ℝ) < ((c2Code n P t).card : ℝ) := lt_of_lt_of_le hdiv_pos ht
  have hlog := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hdiv_pos hcard_pos).mpr ht
  rw [Real.logb_div hch_pos.ne' hden_pos.ne'] at hlog
  have hbal := (balancedSpaceRedundancy_bounds heven hn).2
  rw [balancedSpaceRedundancy_def] at hbal
  rw [codeRedundancy_def]
  linarith

private theorem logb_two_add_clog_le {n : ℕ} (hn : 4 ≤ n) :
    Real.logb 2 (2 + ((2 * Nat.clog 2 n + 4 : ℕ) : ℝ)) ≤
      Real.logb 2 (Real.logb 2 (n : ℝ)) + 7 / 2 := by
  have hclog_pos : 1 ≤ Nat.clog 2 n :=
    Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < n)
  have hpow_lt : 2 ^ (Nat.clog 2 n - 1) < n := by
    by_contra hle
    have hle' : n ≤ 2 ^ (Nat.clog 2 n - 1) := Nat.le_of_not_lt hle
    have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hle'
    omega
  have hpowR : (2 : ℝ) ^ (Nat.clog 2 n - 1) < (n : ℝ) := by exact_mod_cast hpow_lt
  have hlog_pow := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hpowR
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one,
    Nat.cast_sub hclog_pos, Nat.cast_one] at hlog_pow
  have h4_le : (2 : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
  have hlog2_le : 2 ≤ Real.logb 2 (n : ℝ) := by
    have := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity)
      (by positivity : (0 : ℝ) < (n : ℝ))).mpr h4_le
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at this
    simpa using this
  have harg_le : 2 + ((2 * Nat.clog 2 n + 4 : ℕ) : ℝ) ≤ 6 * Real.logb 2 (n : ℝ) := by
    push_cast
    linarith
  have harg_pos : (0 : ℝ) < 2 + ((2 * Nat.clog 2 n + 4 : ℕ) : ℝ) := by positivity
  have hrhs_pos : (0 : ℝ) < 6 * Real.logb 2 (n : ℝ) := by positivity
  have hmono := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) harg_pos hrhs_pos).mpr harg_le
  rw [Real.logb_mul (by norm_num : (6 : ℝ) ≠ 0) (by linarith : Real.logb 2 (n : ℝ) ≠ 0)]
    at hmono
  have hlog6 : Real.logb 2 6 ≤ 3 := by
    have h68 : (6 : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ) := by norm_num
    have h := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 6) (by positivity)).mpr h68
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
    simpa using h
  linarith

/-- Existence of a $\mathcal{C}_2(n, t, 2\lceil\log_2 n\rceil + 4)$ code with bounded redundancy
for $B_2 \in \{B^{\mathrm{D}}, B^{\mathrm{I}}\}$ and even $n \ge 2$ (`main.tex:668-670`). -/
theorem exists_c2Code_redundancy_le {n : ℕ} (heven : Even n) (hn : 2 ≤ n)
    {B : EditChannel} (hB : B ∈ ({.D, .I} : Finset EditChannel)) :
    ∃ t : ZMod (1 + (2 * Nat.clog 2 n + 4) / 2),
      IsBalancedReconstructionCode n 2 B (c2Code n (2 * Nat.clog 2 n + 4) t) ∧
        (c2Code n (2 * Nat.clog 2 n + 4) t).Nonempty ∧
        codeRedundancy n (c2Code n (2 * Nat.clog 2 n + 4) t) ≤
          1 / 2 * Real.logb 2 (n : ℝ) +
            Real.logb 2 (2 + ((2 * Nat.clog 2 n + 4 : ℕ) : ℝ)) + 1 / 2 := by
  obtain ⟨t, ht, hcard1⟩ := exists_c2Code_card_ge heven
  refine ⟨t, c2Code_isBalancedReconstructionCode_D_I (by omega) t hB,
    Finset.card_pos.mp (by omega), codeRedundancy_c2Code_le heven hn ht⟩

/-- Upper bound $\rho_b(n, 2; B_2) \le \frac{1}{2}\log_2 n + \log_2 \log_2 n + 4$ for even
$n \ge 4$ and $B_2 \in \{B^{\mathrm{D}}, B^{\mathrm{I}}\}$ (`main.tex:669-670`). -/
theorem optBalancedRedundancy_D_I_two_upper_bound {n : ℕ} (heven : Even n) (hn : 4 ≤ n)
    {B : EditChannel} (hB : B ∈ ({.D, .I} : Finset EditChannel)) :
    optBalancedRedundancy n 2 B ≤
      1 / 2 * Real.logb 2 (n : ℝ) + Real.logb 2 (Real.logb 2 (n : ℝ)) + 4 := by
  obtain ⟨t, hcode, hne, hred⟩ := exists_c2Code_redundancy_le heven (by omega) hB
  have hopt := optBalancedRedundancy_le_codeRedundancy hne hcode
  have hclog := logb_two_add_clog_le hn
  linarith

/-! ### 4. Theorem  (`main.tex:653-673`) -/

private theorem optBalancedRedundancy_lower_bound_of_no_typeA {N : ℕ} (hN : 1 ≤ N)
    {B : EditChannel}
    (himp : ∀ {n : ℕ} {x y : Fin n → ZMod 2},
      x ∈ balancedWords n → y ∈ balancedWords n → x ≠ y →
      B.ballInterCard x y < N → ∀ m, ¬ TypeAConfusable x y m) :
    ∃ C₀ : ℝ, ∀ᶠ k in Filter.atTop,
      1 / 2 * Real.logb 2 ((2 * k : ℕ) : ℝ) +
        Real.logb 2 (Real.logb 2 ((2 * k : ℕ) : ℝ)) - C₀ ≤
          optBalancedRedundancy (2 * k) N B := by
  obtain ⟨C₀, hC₀⟩ := lowerbound_typeA
  refine ⟨C₀, ?_⟩
  filter_upwards [hC₀] with k hk
  obtain ⟨C, hC, hCcard⟩ :=
    exists_isBalancedReconstructionCode_card_eq (n := 2 * k) (N := N) hN B
  have hCne : C.Nonempty :=
    Finset.card_pos.mp (hCcard.symm ▸ one_le_maxBalancedReconSize (2 * k) hN B)
  rw [isBalancedReconstructionCode_iff hN] at hC
  have hfree : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∀ m, ¬ TypeAConfusable x y m :=
    fun x hx y hy hxy ↦ himp (hC.1 hx) (hC.1 hy) hxy (hC.2 x hx y hy hxy)
  have hlb := hk C hC.1 hCne hfree
  have hred_eq : codeRedundancy (2 * k) C = optBalancedRedundancy (2 * k) N B := by
    rw [codeRedundancy_def, optBalancedRedundancy_def, hCcard]
  have hcast : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
  rw [hred_eq] at hlb
  simpa only [hcast] using hlb

private theorem isBigO_log_logb_of_bounds {N : ℕ} {B : EditChannel}
    (hlb : ∃ C₀ : ℝ, ∀ᶠ k in Filter.atTop,
      1 / 2 * Real.logb 2 ((2 * k : ℕ) : ℝ) +
        Real.logb 2 (Real.logb 2 ((2 * k : ℕ) : ℝ)) - C₀ ≤
          optBalancedRedundancy (2 * k) N B)
    (hub : ∀ {n : ℕ}, Even n → 4 ≤ n →
      optBalancedRedundancy n N B ≤
        1 / 2 * Real.logb 2 (n : ℝ) + Real.logb 2 (Real.logb 2 (n : ℝ)) + 4) :
    (fun k : ℕ ↦
        optBalancedRedundancy (2 * k) N B -
          (1 / 2 * Real.logb 2 ((2 * k : ℕ) : ℝ) +
            Real.logb 2 (Real.logb 2 ((2 * k : ℕ) : ℝ))))
      =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  obtain ⟨C₀, hC₀⟩ := hlb
  refine Asymptotics.IsBigO.of_bound (max C₀ 4) ?_
  filter_upwards [hC₀, Filter.eventually_ge_atTop 2] with k hlo hk
  have hhi := hub (even_two_mul k) (by omega : 4 ≤ 2 * k)
  have hC₀_le : C₀ ≤ max C₀ 4 := le_max_left _ _
  have h4_le : (4 : ℝ) ≤ max C₀ 4 := le_max_right _ _
  rw [Real.norm_eq_abs, abs_le, norm_one, mul_one]
  exact ⟨by linarith, by linarith⟩

/-- Lower bound $\rho_b(2k, 2; B_2) \ge \frac{1}{2}\log_2(2k) + \log_2\log_2(2k) - O(1)$
for $B_2 \in \{B^{\mathrm{D}}, B^{\mathrm{I}}\}$ (`main.tex:672`). -/
theorem optBalancedRedundancy_D_I_two_lower_bound {B : EditChannel}
    (hB : B ∈ ({.D, .I} : Finset EditChannel)) :
    ∃ C₀ : ℝ, ∀ᶠ k in Filter.atTop,
      1 / 2 * Real.logb 2 ((2 * k : ℕ) : ℝ) +
        Real.logb 2 (Real.logb 2 ((2 * k : ℕ) : ℝ)) - C₀ ≤
          optBalancedRedundancy (2 * k) 2 B :=
  optBalancedRedundancy_lower_bound_of_no_typeA (by omega) fun hx hy hxy hlt m hA ↦ by
    have h2 := (ballInterCard_D_I_eq_two_iff hB hx hy hxy).mpr ⟨m, hA⟩
    omega

/-- Asymptotic estimate $\rho_b(2k, 2; B_2) = \frac{1}{2}\log_2(2k) + \log_2\log_2(2k) +
\Theta(1)$ for $B_2 \in \{B^{\mathrm{D}}, B^{\mathrm{I}}\}$. -/
theorem redundancy_D_I_two_isBigO {B : EditChannel}
    (hB : B ∈ ({.D, .I} : Finset EditChannel)) :
    (fun k : ℕ ↦
        optBalancedRedundancy (2 * k) 2 B -
          (1 / 2 * Real.logb 2 ((2 * k : ℕ) : ℝ) +
            Real.logb 2 (Real.logb 2 ((2 * k : ℕ) : ℝ))))
      =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
  isBigO_log_logb_of_bounds (optBalancedRedundancy_D_I_two_lower_bound hB)
    fun heven hn ↦ optBalancedRedundancy_D_I_two_upper_bound heven hn hB

/-- **Theorem  (`main.tex:653-661`)**: Complete characterization of the
optimal redundancy $\rho_b(n, N; B_2)$ for $B_2 \in \{B^{\mathrm{D}}, B^{\mathrm{I}}\}$ and
$N \ge 2$. -/
theorem redundancy_D_I_characterization {B : EditChannel}
    (hB : B ∈ ({.D, .I} : Finset EditChannel)) :
    ((fun k : ℕ ↦
        optBalancedRedundancy (2 * k) 2 B -
          (1 / 2 * Real.logb 2 ((2 * k : ℕ) : ℝ) +
            Real.logb 2 (Real.logb 2 ((2 * k : ℕ) : ℝ))))
      =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) ∧
    (∀ n N : ℕ, 3 ≤ N → optBalancedRedundancy n N B = balancedSpaceRedundancy n) :=
  ⟨redundancy_D_I_two_isBigO hB,
   fun _ _ hN ↦ optBalancedRedundancy_D_I_eq_balancedSpaceRedundancy hB hN⟩

/-! ### 5. Theorem  for $B^{\mathrm{DI}}$ (`main.tex:677-689`) -/

private theorem maxBalancedReconSize_eq_of_lt_iff {n N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    {B : EditChannel}
    (h : ∀ x ∈ balancedWords n, ∀ y ∈ balancedWords n, x ≠ y →
      (B.ballInterCard x y < N₁ ↔ B.ballInterCard x y < N₂)) :
    maxBalancedReconSize n N₁ B = maxBalancedReconSize n N₂ B := by
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hC, hcard⟩ := exists_isBalancedReconstructionCode_card_eq (n := n) hN₁ B
    rw [← hcard]
    refine card_le_maxBalancedReconSize ?_
    rw [isBalancedReconstructionCode_iff hN₁] at hC
    rw [isBalancedReconstructionCode_iff hN₂]
    exact ⟨hC.1, fun x hx y hy hxy ↦ (h x (hC.1 hx) y (hC.1 hy) hxy).mp (hC.2 x hx y hy hxy)⟩
  · obtain ⟨C, hC, hcard⟩ := exists_isBalancedReconstructionCode_card_eq (n := n) hN₂ B
    rw [← hcard]
    refine card_le_maxBalancedReconSize ?_
    rw [isBalancedReconstructionCode_iff hN₂] at hC
    rw [isBalancedReconstructionCode_iff hN₁]
    exact ⟨hC.1, fun x hx y hy hxy ↦ (h x (hC.1 hx) y (hC.1 hy) hxy).mpr (hC.2 x hx y hy hxy)⟩

/-- Since $|B^{\mathrm{DI}}(\mathbf{x}) \cap B^{\mathrm{DI}}(\mathbf{y})| \in \{0, 2, 4\}$
for distinct $\mathbf{x}, \mathbf{y} \in U_n$, $\rho_b(n, 2; B^{\mathrm{DI}}) =
\rho_b(n, 1; B^{\mathrm{DI}})$ (`main.tex:688`). -/
theorem optBalancedRedundancy_DI_two_eq_one (n : ℕ) :
    optBalancedRedundancy n 2 .DI = optBalancedRedundancy n 1 .DI := by
  have hmax : maxBalancedReconSize n 2 .DI = maxBalancedReconSize n 1 .DI := by
    refine maxBalancedReconSize_eq_of_lt_iff (by omega) le_rfl fun x hx y hy hxy ↦ ?_
    have hmem := ballInterCard_DI_mem hx hy hxy
    simp only [mem_insert, mem_singleton] at hmem
    omega
  rw [optBalancedRedundancy_def, optBalancedRedundancy_def, hmax]

/-- Since $|B^{\mathrm{DI}}(\mathbf{x}) \cap B^{\mathrm{DI}}(\mathbf{y})| \in \{0, 2, 4\}$
for distinct $\mathbf{x}, \mathbf{y} \in U_n$, $\rho_b(n, 4; B^{\mathrm{DI}}) =
\rho_b(n, 3; B^{\mathrm{DI}})$ (`main.tex:688`). -/
theorem optBalancedRedundancy_DI_four_eq_three (n : ℕ) :
    optBalancedRedundancy n 4 .DI = optBalancedRedundancy n 3 .DI := by
  have hmax : maxBalancedReconSize n 4 .DI = maxBalancedReconSize n 3 .DI := by
    refine maxBalancedReconSize_eq_of_lt_iff (by omega) (by omega) fun x hx y hy hxy ↦ ?_
    have hmem := ballInterCard_DI_mem hx hy hxy
    simp only [mem_insert, mem_singleton] at hmem
    omega
  rw [optBalancedRedundancy_def, optBalancedRedundancy_def, hmax]

/-- Explicit bounds $\frac{3}{2}\log_2 n - 2 \le \rho_b(n, N; B^{\mathrm{DI}}) \le
\frac{3}{2}\log_2 n + 2$ for $N \in \{1, 2\}$ and even $n \ge 4$ (`main.tex:681, 688`). -/
theorem redundancy_DI_le_two_bounds {n N : ℕ} (heven : Even n) (hn : 4 ≤ n)
    (hN : N ∈ ({1, 2} : Finset ℕ)) :
    3 / 2 * Real.logb 2 (n : ℝ) - 2 ≤ optBalancedRedundancy n N .DI ∧
      optBalancedRedundancy n N .DI ≤ 3 / 2 * Real.logb 2 (n : ℝ) + 2 := by
  simp only [mem_insert, mem_singleton] at hN
  rcases hN with rfl | rfl
  · exact redundancy_DI1_bounds heven hn (by simp)
  · rw [optBalancedRedundancy_DI_two_eq_one]
    exact redundancy_DI1_bounds heven hn (by simp)

/-- Asymptotic estimate $\rho_b(2k, N; B^{\mathrm{DI}}) = \frac{3}{2}\log_2(2k) + \Theta(1)$
for $N \in \{1, 2\}$. -/
theorem redundancy_DI_le_two_isBigO {N : ℕ} (hN : N ∈ ({1, 2} : Finset ℕ)) :
    (fun k : ℕ ↦
        optBalancedRedundancy (2 * k) N .DI - 3 / 2 * Real.logb 2 ((2 * k : ℕ) : ℝ))
      =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  simp only [mem_insert, mem_singleton] at hN
  rcases hN with rfl | rfl
  · exact redundancy_DI1_isBigO (by simp)
  · simpa only [optBalancedRedundancy_DI_two_eq_one] using redundancy_DI1_isBigO (by simp)

/-- Upper bound $\rho_b(n, N; B^{\mathrm{DI}}) \le \frac{1}{2}\log_2 n + \log_2 \log_2 n + 4$
for even $n \ge 4$ and $N \in \{3, 4\}$ (`main.tex:682, 688`). -/
theorem optBalancedRedundancy_DI_three_four_upper_bound {n N : ℕ} (heven : Even n) (hn : 4 ≤ n)
    (hN : N ∈ ({3, 4} : Finset ℕ)) :
    optBalancedRedundancy n N .DI ≤
      1 / 2 * Real.logb 2 (n : ℝ) + Real.logb 2 (Real.logb 2 (n : ℝ)) + 4 := by
  obtain ⟨t, ht, hcard1⟩ := exists_c2Code_card_ge heven
  have hcode := c2Code_isBalancedReconstructionCode_DI (n := n) (by omega) t hN
  have hopt := optBalancedRedundancy_le_codeRedundancy (Finset.card_pos.mp (by omega)) hcode
  have hred := codeRedundancy_c2Code_le heven (by omega) ht
  have hclog := logb_two_add_clog_le hn
  linarith

/-- Lower bound $\rho_b(2k, N; B^{\mathrm{DI}}) \ge \frac{1}{2}\log_2(2k) + \log_2\log_2(2k) -
O(1)$ for $N \in \{3, 4\}$ (`main.tex:682, 688`). -/
theorem optBalancedRedundancy_DI_three_four_lower_bound {N : ℕ}
    (hN : N ∈ ({3, 4} : Finset ℕ)) :
    ∃ C₀ : ℝ, ∀ᶠ k in Filter.atTop,
      1 / 2 * Real.logb 2 ((2 * k : ℕ) : ℝ) +
        Real.logb 2 (Real.logb 2 ((2 * k : ℕ) : ℝ)) - C₀ ≤
          optBalancedRedundancy (2 * k) N .DI := by
  have h34 : 1 ≤ N ∧ N ≤ 4 := by
    simp only [mem_insert, mem_singleton] at hN
    omega
  exact optBalancedRedundancy_lower_bound_of_no_typeA h34.1 fun hx hy hxy hlt m hA ↦ by
    have h4 := (ballInterCard_DI_eq_four_iff hx hy hxy).mpr ⟨m, hA⟩
    omega

/-- Asymptotic estimate $\rho_b(2k, N; B^{\mathrm{DI}}) = \frac{1}{2}\log_2(2k) +
\log_2\log_2(2k) + \Theta(1)$ for $N \in \{3, 4\}$. -/
theorem redundancy_DI_three_four_isBigO {N : ℕ} (hN : N ∈ ({3, 4} : Finset ℕ)) :
    (fun k : ℕ ↦
        optBalancedRedundancy (2 * k) N .DI -
          (1 / 2 * Real.logb 2 ((2 * k : ℕ) : ℝ) +
            Real.logb 2 (Real.logb 2 ((2 * k : ℕ) : ℝ))))
      =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
  isBigO_log_logb_of_bounds (optBalancedRedundancy_DI_three_four_lower_bound hN)
    fun heven hn ↦ optBalancedRedundancy_DI_three_four_upper_bound heven hn hN

/-- **Theorem  (`main.tex:677-686`)**: Complete characterization of the
optimal redundancy $\rho_b(n, N; B^{\mathrm{DI}})$ across $N \in \{1, 2\}$, $N \in \{3, 4\}$,
and $N \ge 5$. -/
theorem redundancy_DI_characterization :
    (∀ N ∈ ({1, 2} : Finset ℕ),
      (fun k : ℕ ↦
          optBalancedRedundancy (2 * k) N .DI - 3 / 2 * Real.logb 2 ((2 * k : ℕ) : ℝ))
        =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) ∧
    (∀ N ∈ ({3, 4} : Finset ℕ),
      (fun k : ℕ ↦
          optBalancedRedundancy (2 * k) N .DI -
            (1 / 2 * Real.logb 2 ((2 * k : ℕ) : ℝ) +
              Real.logb 2 (Real.logb 2 ((2 * k : ℕ) : ℝ))))
        =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) ∧
    (∀ n N : ℕ, 5 ≤ N → optBalancedRedundancy n N .DI = balancedSpaceRedundancy n) :=
  ⟨fun _ hN ↦ redundancy_DI_le_two_isBigO hN,
   fun _ hN ↦ redundancy_DI_three_four_isBigO hN,
   fun _ _ hN ↦ optBalancedRedundancy_DI_eq_balancedSpaceRedundancy hN⟩

/-- Witness to the parity discrepancy in the proof of Theorem
(`main.tex:664-668`): the proof requires $P$ even so $1 + P / 2 \in \mathbb{Z}$ and
$2(1 + P / 2) = 2 + P$, then sets $P = 2\lceil \log_2 n \rceil + 3$, which is always odd. -/
theorem dIRedundancy_proof_param_odd_false (n : ℕ) :
    ¬ Even (2 * Nat.clog 2 n + 3) ∧
      2 * (1 + (2 * Nat.clog 2 n + 3) / 2) ≠ 2 + (2 * Nat.clog 2 n + 3) := by
  refine ⟨?_, by omega⟩
  rintro ⟨r, hr⟩
  omega

/-- Counterexample showing that the unbound $N$ in Theorem
(`main.tex:443, 497`: $\rho_b(n, N; B^{\mathrm{D}}) \ge \frac{3}{2}\log_2 n - O(1)$) must be
restricted to $N = 1$: for any constant $C_0$ and any $N \ge 3$, there exists an even length
$n = 2k \ge 4$ such that $\rho_b(2k, N; B^{\mathrm{D}}) < \frac{3}{2}\log_2(2k) - C_0$. -/
theorem deletion1_counterexample_N_ge_three {N : ℕ} (hN : 3 ≤ N) (C₀ : ℝ) :
    ∃ k : ℕ, 2 ≤ k ∧
      optBalancedRedundancy (2 * k) N .D < 3 / 2 * Real.logb 2 ((2 * k : ℕ) : ℝ) - C₀ := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max (C₀ + 1 / 2) 1)
  have hm1 : 1 < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
  have hm_nat : 1 ≤ m := by
    have : 1 < m := by exact_mod_cast hm1
    omega
  refine ⟨2 ^ m, ?_, ?_⟩
  · calc 2 ≤ 2 ^ 1 := by omega
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm_nat
  · have h2k_ge : 4 ≤ 2 * 2 ^ m := by
      have : 2 ≤ 2 ^ m := calc 2 = 2 ^ 1 := by omega
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm_nat
      omega
    have hopt := optBalancedRedundancy_D_I_eq_balancedSpaceRedundancy
      (n := 2 * 2 ^ m) (N := N) (B := .D) (by simp) hN
    have hbal := (balancedSpaceRedundancy_bounds (n := 2 * 2 ^ m)
      ⟨2 ^ m, two_mul (2 ^ m)⟩ (by omega)).2
    have hlog_eq : Real.logb 2 ((2 * 2 ^ m : ℕ) : ℝ) = (m : ℝ) + 1 := by
      have hpow : (2 * 2 ^ m : ℕ) = 2 ^ (m + 1) := by ring
      rw [hpow]
      push_cast
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
      push_cast
      ring
    have hm_gt : C₀ + 1 / 2 < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
    rw [hopt]
    rw [hlog_eq] at hbal ⊢
    linarith

end Papers.arxiv_2207_00832
