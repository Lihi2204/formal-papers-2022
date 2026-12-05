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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2207_00832.BallIntersections
public import Papers.arxiv_2207_00832.CombinedBallIntersections
public import Papers.arxiv_2207_00832.ConfusabilityBounds
public import Papers.arxiv_2207_00832.Defs
public import Papers.arxiv_2207_00832.DeletionInsertionIntersections
public import Papers.arxiv_2207_00832.PeriodicFreeWords
public import Papers.arxiv_2207_00832.SubstitutionAndBalls

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Papers.arxiv_2207_00832.DeletionSingleRead
import Papers.arxiv_2207_00832.DeletionMultiRead

/-!
# Balanced Reconstruction Codes for Combined Substitutions, Deletions, and Insertions

Formalizes Sections 4 and 5 (`main.tex:691-784`) of Wu and Zhang (`arXiv:2207.00832v1`) under
standard Lean axioms:
- **Balanced Levenshtein codes $BLT_a(n)$ (`main.tex:733-736`)**: single-edit disjointness,
  validity, pigeonhole bound, and $\rho_b(n, 1; B_2) \le \frac{3}{2}\log_2 n + \frac{3}{2}$.
- **Corollary  (`main.tex:695-698`)** & **Theorem
  (`main.tex:702-730`)**: $\mathcal{D}_2(n, P, t)$, even-position parity codes $\mathcal{C}_a$,
  and all four redundancy regimes for $B_2 \in \{B^{\mathrm{SD}}, B^{\mathrm{SI}}\}$.
- **Theorem  (`main.tex:738-744`)** & **Theorem  for
  $B^{\mathrm{edit}}$ (`main.tex:748-771`)**: $\mathcal{E}_2(n, P, t)$ and all four regimes.
- **Section 5 normalized redundancy $\rho'_b$ (`main.tex:780-782`)**: $\rho'_b(n, N; B_2) =
  (n - \Delta) - \log_2 A^{B_2}(n, N) = \rho_b(n, N; B_2) - \Delta$ across all seven single-edit
  channels.

## Formalization Notes

None in Sections 4–5 of the source paper.
-/

public section

namespace Papers.arxiv_2207_00832

open Finset

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hlt : a.val < 2 := ZMod.val_lt a
  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
  · left
    exact (ZMod.val_eq_zero a).mp (by omega)
  · right
    have hcast : a = ((a.val : ℕ) : ZMod 2) := (ZMod.natCast_zmod_val a).symm
    rw [hcast, h1]
    norm_num

/-! ### 1. General pigeonhole, monotonicity, and logarithmic helpers -/

private theorem exists_fiber_card_ge {α β : Type*} [Fintype β] [Nonempty β] [DecidableEq β]
    (S : Finset α) (f : α → β) :
    ∃ b : β, (S.card : ℝ) / (Fintype.card β : ℝ) ≤ ((S.filter fun x ↦ f x = b).card : ℝ) := by
  by_contra h; simp only [not_exists, not_le] at h
  have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (f := fun b : β ↦
    ((S.filter fun x ↦ f x = b).card : ℝ)) (g := fun _ ↦ (S.card : ℝ) / (Fintype.card β : ℝ))
    fun b _ ↦ h b
  have hpart : (S.card : ℝ) = ∑ b : β, ((S.filter fun x ↦ f x = b).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise fun x _ ↦ Finset.mem_univ (f x)
  have hpos : (0 : ℝ) < (Fintype.card β : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hpos.ne'] at hsum
  linarith

private theorem maxBalancedReconSize_mono_N {n N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN : N₁ ≤ N₂)
    (B : EditChannel) : maxBalancedReconSize n N₁ B ≤ maxBalancedReconSize n N₂ B := by
  obtain ⟨C, hC, hcard⟩ := exists_isBalancedReconstructionCode_card_eq (n := n) hN₁ B
  rw [← hcard]; refine card_le_maxBalancedReconSize ?_
  rw [isBalancedReconstructionCode_iff hN₁] at hC; rw [isBalancedReconstructionCode_iff (by omega)]
  exact ⟨hC.1, fun x hx y hy hxy ↦ lt_of_lt_of_le (hC.2 x hx y hy hxy) hN⟩

private theorem optBalancedRedundancy_le_of_size_le {n N₁ N₂ : ℕ} {B₁ B₂ : EditChannel}
    (hN₁ : 1 ≤ N₁) (hle : maxBalancedReconSize n N₁ B₁ ≤ maxBalancedReconSize n N₂ B₂) :
    optBalancedRedundancy n N₂ B₂ ≤ optBalancedRedundancy n N₁ B₁ := by
  rw [optBalancedRedundancy_def, optBalancedRedundancy_def]
  have hleR : (maxBalancedReconSize n N₁ B₁ : ℝ) ≤ (maxBalancedReconSize n N₂ B₂ : ℝ) :=
    Nat.cast_le.mpr hle
  have hpos : (0 : ℝ) < (maxBalancedReconSize n N₁ B₁ : ℝ) :=
    Nat.cast_pos.mpr (one_le_maxBalancedReconSize n hN₁ B₁)
  linarith [(Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hpos
    (lt_of_lt_of_le hpos hleR)).mpr hleR]

private theorem optBalancedRedundancy_anti_N {n N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN : N₁ ≤ N₂)
    (B : EditChannel) : optBalancedRedundancy n N₂ B ≤ optBalancedRedundancy n N₁ B :=
  optBalancedRedundancy_le_of_size_le hN₁ (maxBalancedReconSize_mono_N hN₁ hN B)

private theorem optBalancedRedundancy_le_of_card_ge {n N : ℕ} {B : EditChannel}
    (heven : Even n) (hn : 2 ≤ n) {C : Finset (Fin n → ZMod 2)}
    (hC : IsBalancedReconstructionCode n N B C) {D : ℝ} (hD : 0 < D)
    (hcard : (n.choose (n / 2) : ℝ) / (2 * D) ≤ (C.card : ℝ)) :
    optBalancedRedundancy n N B ≤ 1 / 2 * Real.logb 2 (n : ℝ) + Real.logb 2 D + 3 / 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hch_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
  have hC_pos : (0 : ℝ) < (C.card : ℝ) := lt_of_lt_of_le (by positivity) hcard
  have hopt := optBalancedRedundancy_le_codeRedundancy
    (Finset.card_pos.mp (Nat.cast_pos.mp hC_pos)) hC
  have hC_lb : ((2 : ℝ) ^ n / Real.sqrt (2 * (n : ℝ))) / (2 * D) ≤ (C.card : ℝ) :=
    le_trans (div_le_div_of_nonneg_right (centralBinom_lower_bound heven hn) (by positivity)) hcard
  have hlog_card :=
    (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hC_pos).mpr hC_lb
  have hlog_sqrt : Real.logb 2 (Real.sqrt (2 * (n : ℝ))) = 1 / 2 + 1 / 2 * Real.logb 2 (n : ℝ) := by
    rw [Real.sqrt_mul (by norm_num), Real.logb_mul (by positivity) (by positivity),
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos (by norm_num),
      Real.logb_rpow_eq_mul_logb_of_pos hn_pos, Real.logb_self_eq_one (by norm_num), mul_one]
  have h2pow : Real.logb 2 ((2 : ℝ) ^ n) = (n : ℝ) := by
    rw [← Real.rpow_natCast (2 : ℝ) n, Real.logb_rpow (by norm_num) (by norm_num)]
  rw [Real.logb_div (by positivity) (by positivity), Real.logb_div (by positivity) (by positivity),
    Real.logb_mul (by norm_num) hD.ne', Real.logb_self_eq_one (by norm_num),
    h2pow, hlog_sqrt] at hlog_card
  rw [codeRedundancy_def] at hopt; linarith

private theorem clog_two_sub_one_lt_logb {n : ℕ} (hn : 2 ≤ n) :
    (Nat.clog 2 n : ℝ) - 1 < Real.logb 2 (n : ℝ) := by
  have hclog : 1 ≤ Nat.clog 2 n := by
    by_contra h0
    have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (by omega : Nat.clog 2 n ≤ 0); omega
  have hlt : 2 ^ (Nat.clog 2 n - 1) < n := by
    by_contra hle
    have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.le_of_not_lt hle); omega
  have hltR : (2 : ℝ) ^ ((Nat.clog 2 n - 1 : ℕ) : ℝ) < (n : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast hlt
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hltR
  rwa [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1),
    Nat.cast_sub hclog, Nat.cast_one] at hlog

private theorem three_le_logb_two {k : ℕ} (hk : 4 ≤ k) : 3 ≤ Real.logb 2 ((2 * k : ℕ) : ℝ) := by
  have h8 : (2 : ℝ) ^ (3 : ℕ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 8 ≤ 2 * k)
  have h := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity)
    (by positivity : (0 : ℝ) < ((2 * k : ℕ) : ℝ))).mpr h8
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
  rwa [show ((3 : ℕ) : ℝ) * 1 = 3 by norm_num] at h

private theorem codeRedundancy_le_logb_logb_of_card_ge {n N P : ℕ} {B : EditChannel}
    (heven : Even n) (hn : 8 ≤ n) {C : Finset (Fin n → ZMod 2)}
    (hC : IsBalancedReconstructionCode n N B C)
    (hcard : (n.choose (n / 2) : ℝ) / (2 * (1 + (P : ℝ))) ≤ (C.card : ℝ))
    {M : ℝ} (hM : 0 < M) (hP : 1 + (P : ℝ) ≤ M * Real.logb 2 (n : ℝ)) :
    optBalancedRedundancy n N B ≤ 1 / 2 * Real.logb 2 (n : ℝ) +
      Real.logb 2 (Real.logb 2 (n : ℝ)) + (3 / 2 + Real.logb 2 M) := by
  have hlog_pos : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
  have hP_pos : (0 : ℝ) < 1 + (P : ℝ) := by positivity
  have hlog_P := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hP_pos (mul_pos hM hlog_pos)).mpr hP
  rw [Real.logb_mul hM.ne' hlog_pos.ne'] at hlog_P
  linarith [optBalancedRedundancy_le_of_card_ge heven (by omega) hC hP_pos hcard]

private theorem tendsto_sub_add_one_of_bounds {N : ℕ} {B : EditChannel}
    (hub : ∀ n : ℕ, optBalancedRedundancy n N B ≤ balancedSpaceRedundancy n + 1)
    (hlb : ∀ ε > 0, ∀ᶠ k in Filter.atTop,
      balancedSpaceRedundancy (2 * k) + 1 - ε ≤ optBalancedRedundancy (2 * k) N B) :
    Filter.Tendsto (fun k : ℕ ↦ optBalancedRedundancy (2 * k) N B -
      (balancedSpaceRedundancy (2 * k) + 1)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hlb (ε / 2) (by linarith))
  refine ⟨K, fun k hk ↦ ?_⟩
  have := hK k hk; have := hub (2 * k)
  rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith

private theorem hammingNorm_eq_sum_val {m : ℕ} (u : Fin m → ZMod 2) :
    hammingNorm u = ∑ i : Fin m, (u i).val := by
  simp only [hammingNorm, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases zmod2_eq_zero_or_one (u i) with h | h <;> simp [h, ZMod.val_zero, ZMod.val_one]

private theorem one_two_isBigO_of_bounds {N : ℕ} {B : EditChannel}
    (hb : ∀ {n : ℕ}, Even n → 2 ≤ n →
      3 / 2 * Real.logb 2 (n : ℝ) - 1 ≤ optBalancedRedundancy n N B ∧
        optBalancedRedundancy n N B ≤ 3 / 2 * Real.logb 2 (n : ℝ) + 3 / 2) :
    (fun k : ℕ ↦ optBalancedRedundancy (2 * k) N B - 3 / 2 * Real.logb 2 ((2 * k : ℕ) : ℝ))
      =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (3 / 2) (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  obtain ⟨hlo, hhi⟩ := hb ⟨k, two_mul k⟩ (by omega)
  rw [Real.norm_eq_abs, abs_le, norm_one, mul_one]; constructor <;> linarith

private theorem maxBalancedReconSize_le_S_of {n N : ℕ} {B : EditChannel} (hN1 : 1 ≤ N) (hN2 : N ≤ 2)
    (hS : ∀ x y : Fin n → ZMod 2, (ballS x ∩ ballS y).card ≤ B.ballInterCard x y) :
    maxBalancedReconSize n N B ≤ maxBalancedReconSize n 1 .S := by
  obtain ⟨C, hC, hcard⟩ := exists_isBalancedReconstructionCode_card_eq (n := n) hN1 B
  rw [← hcard]; refine card_le_maxBalancedReconSize ?_
  rw [isBalancedReconstructionCode_iff hN1] at hC; rw [isBalancedReconstructionCode_iff le_rfl]
  refine ⟨hC.1, fun x hx y hy hxy ↦ ?_⟩
  have hlt := hC.2 x hx y hy hxy; have hle := hS x y
  have h2 := two_le_hammingDist_of_mem_balancedWords (hC.1 hx) (hC.1 hy) hxy
  obtain ⟨k, hk⟩ := even_hammingDist_of_mem_balancedWords (hC.1 hx) (hC.1 hy)
  simp only [EditChannel.ballInterCard_S]
  rcases Nat.eq_or_lt_of_le h2 with hdist2 | hdist_gt
  · rw [card_ballS_inter_eq_two hdist2.symm] at hle; omega
  · rw [card_ballS_inter_eq_zero (by omega)]; decide

private theorem exists_periodicFree_invMod_card_ge {n l P : ℕ}
    (hpf : (n.choose (n / 2) : ℝ) / 2 ≤ ((periodicFreeBalancedWords n l P).card : ℝ)) :
    ∃ t : ZMod (1 + P), (n.choose (n / 2) : ℝ) / (2 * (1 + (P : ℝ))) ≤
      (((periodicFreeBalancedWords n l P).filter fun c ↦
        (inversionCount c : ZMod (1 + P)) = t).card : ℝ) := by
  have : NeZero (1 + P) := ⟨by omega⟩
  obtain ⟨t, ht⟩ := exists_fiber_card_ge (periodicFreeBalancedWords n l P)
    (fun c ↦ (inversionCount c : ZMod (1 + P)))
  rw [ZMod.card] at ht; push_cast at ht
  exact ⟨t, by rw [← div_div]; exact le_trans (div_le_div_of_nonneg_right hpf (by positivity)) ht⟩

/-! ### 2. Balanced Levenshtein codes $BLT_a(n)$ (`main.tex:733-736`) -/

private theorem bltCode_ballS_inter_eq_zero {n : ℕ} {a : ZMod (2 * n)}
    {x y : Fin n → ZMod 2} (hx : x ∈ bltCode n a) (hy : y ∈ bltCode n a) (hxy : x ≠ y) :
    (ballS x ∩ ballS y).card = 0 := by
  have hx_mem := mem_bltCode.mp hx; have hy_mem := mem_bltCode.mp hy
  have h2 := two_le_hammingDist_of_mem_balancedWords hx_mem.1 hy_mem.1 hxy
  obtain ⟨k, hk⟩ := even_hammingDist_of_mem_balancedWords hx_mem.1 hy_mem.1
  rcases Nat.eq_or_lt_of_le h2 with hdist2 | hdist_gt
  · exfalso
    obtain ⟨i, j, hij, hdiff⟩ := Finset.card_eq_two.mp hdist2.symm
    have hxy_eq : ∀ m : Fin n, m ≠ i → m ≠ j → x m = y m := fun m hmi hmj ↦ by
      simpa [hmi, hmj] using Finset.ext_iff.mp hdiff m
    have hxi : x i ≠ y i := by simpa using Finset.ext_iff.mp hdiff i
    let d : ℤ := ((x i).val : ℤ) - ((y i).val : ℤ)
    have hdj : ((x j).val : ℤ) - ((y j).val : ℤ) = -d := by
      have hbal : hammingNorm x = hammingNorm y :=
        (mem_balancedWords.mp hx_mem.1).trans (mem_balancedWords.mp hy_mem.1).symm
      have hsplit : ∀ w : Fin n → ZMod 2, hammingNorm w =
          (w i).val + (w j).val + ∑ m ∈ (Finset.univ.erase i).erase j, (w m).val := fun w ↦ by
        rw [hammingNorm_eq_sum_val, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]; ring
      have htail : (∑ m ∈ (Finset.univ.erase i).erase j, (x m).val) =
          ∑ m ∈ (Finset.univ.erase i).erase j, (y m).val := Finset.sum_congr rfl fun m hm ↦ by
        simp only [mem_erase] at hm; rw [hxy_eq m hm.2.1 hm.1]
      rw [hsplit x, hsplit y, htail] at hbal; dsimp [d]; omega
    have hsyn_diff : (TauCeti.vtSyndrome 1 x : ℤ) - (TauCeti.vtSyndrome 1 y : ℤ) =
        ((i.val : ℤ) - (j.val : ℤ)) * d := by
      have hsplit : ∀ w : Fin n → ZMod 2, (TauCeti.vtSyndrome 1 w : ℤ) =
          ((i.val : ℤ) + 1) * ((w i).val : ℤ) + ((j.val : ℤ) + 1) * ((w j).val : ℤ) +
            ∑ m ∈ (Finset.univ.erase i).erase j, ((m.val : ℤ) + 1) * ((w m).val : ℤ) := fun w ↦ by
        rw [TauCeti.vtSyndrome_one_eq]; push_cast
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]; ring
      have htail : (∑ m ∈ (Finset.univ.erase i).erase j, ((m.val : ℤ) + 1) * ((x m).val : ℤ)) =
          ∑ m ∈ (Finset.univ.erase i).erase j, ((m.val : ℤ) + 1) * ((y m).val : ℤ) :=
        Finset.sum_congr rfl fun m hm ↦ by simp only [mem_erase] at hm; rw [hxy_eq m hm.2.1 hm.1]
      rw [hsplit x, hsplit y, htail]; dsimp only [d]; linear_combination ((j.val : ℤ) + 1) * hdj
    have hd_abs : |d| = 1 := by
      rcases zmod2_eq_zero_or_one (x i) with h0 | h0 <;>
        rcases zmod2_eq_zero_or_one (y i) with h1 | h1 <;> first
        | exact absurd (h0.trans h1.symm) hxi | simp [d, h0, h1, ZMod.val_zero, ZMod.val_one]
    have hmod0 : (((TauCeti.vtSyndrome 1 x : ℤ) - (TauCeti.vtSyndrome 1 y : ℤ) : ℤ) :
        ZMod (2 * n)) = 0 := by push_cast; rw [hx_mem.2, hy_mem.2, sub_self]
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod0
    have habs : |(i.val : ℤ) - (j.val : ℤ)| = ((2 * n : ℕ) : ℤ) * |q| := by
      have h := congrArg abs (hsyn_diff.symm.trans hq)
      rwa [abs_mul, hd_abs, mul_one, abs_mul, abs_of_nonneg (Int.natCast_nonneg (2 * n))] at h
    have hi := i.isLt; have hj := j.isLt
    have h1 : 1 ≤ |(i.val : ℤ) - (j.val : ℤ)| :=
      Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne hij))
    have hlt : |(i.val : ℤ) - (j.val : ℤ)| < (n : ℤ) := by rw [abs_lt]; constructor <;> omega
    have hq1 : 1 ≤ |q| := Int.one_le_abs (by rintro rfl; simp at habs; omega)
    push_cast at habs; nlinarith
  · exact card_ballS_inter_eq_zero (by omega)

private theorem bltCode_deleteAt_eq_imp {n : ℕ} {a : ZMod (2 * n)} {x y : Fin n → ZMod 2}
    (hx : x ∈ bltCode n a) (hy : y ∈ bltCode n a) {d₁ d₂ : Fin n} (hd : d₁ ≤ d₂)
    (hdel : TauCeti.deleteAt x d₁ = TauCeti.deleteAt y d₂) : x = y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero d₁.pos.ne'
  have hx_mem := mem_bltCode.mp hx; have hy_mem := mem_bltCode.mp hy
  have hxd1_eq : x d₁ = y d₂ := by
    have h1 := hammingNorm_deleteAt x d₁; have h2 := hammingNorm_deleteAt y d₂
    rw [hdel, mem_balancedWords.mp hx_mem.1] at h1; rw [mem_balancedWords.mp hy_mem.1] at h2
    rcases zmod2_eq_zero_or_one (x d₁) with h | h <;>
      rcases zmod2_eq_zero_or_one (y d₂) with h' | h' <;> simp_all
  let z : Fin m → ZMod 2 := TauCeti.deleteAt x d₁
  have hxz : ∀ j : Fin m, x (d₁.succAbove j) = z j := fun j ↦ (TauCeti.deleteAt_apply x d₁ j).symm
  have hyz : ∀ j : Fin m, y (d₂.succAbove j) = z j :=
    fun j ↦ ((congrFun hdel j).trans (TauCeti.deleteAt_apply y d₂ j)).symm
  let S : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ d₁.val ≤ j.val ∧ j.val < d₂.val
  have hS_card : S.card = d₂.val - d₁.val := by
    rw [Finset.card_bij (fun j _ ↦ j.val) (fun j hj ↦ Finset.mem_Ico.mpr (by simpa [S] using hj))
      (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ by
        rw [Finset.mem_Ico] at hk; have := d₂.isLt; exact ⟨⟨k, by omega⟩, by simp [S, hk], rfl⟩),
      Nat.card_Ico]
  have hterm_diff : ∀ j : Fin m, (((d₁.succAbove j).val : ℤ) + 1) -
      (((d₂.succAbove j).val : ℤ) + 1) = if j ∈ S then (1 : ℤ) else 0 := fun j ↦ by
    rcases lt_or_ge j.val d₁.val with hj1 | hj1
    · have h1 : j.castSucc < d₁ := Fin.lt_def.mpr hj1
      rw [Fin.succAbove_of_castSucc_lt _ _ h1,
        Fin.succAbove_of_castSucc_lt _ _ (lt_of_lt_of_le h1 hd)]
      simp only [S, mem_filter, mem_univ, true_and]; split_ifs <;> omega
    · rcases lt_or_ge j.val d₂.val with hj2 | hj2
      · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simpa using hj1)),
          Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr hj2)]
        simp only [S, mem_filter, mem_univ, true_and, Fin.val_succ, Fin.val_castSucc]
        split_ifs <;> omega
      · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simpa using hj1)),
          Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simpa using hj2))]
        simp only [S, mem_filter, mem_univ, true_and]; split_ifs <;> omega
  have hsyn_diff : (TauCeti.vtSyndrome 1 x : ℤ) - (TauCeti.vtSyndrome 1 y : ℤ) =
      ∑ j ∈ S, (((z j).val : ℤ) - ((x d₁).val : ℤ)) := by
    have hsplit : ∀ (w : Fin (m + 1) → ZMod 2) (d : Fin (m + 1)), (TauCeti.vtSyndrome 1 w : ℤ) =
        ((d.val : ℤ) + 1) * ((w d).val : ℤ) +
          ∑ j : Fin m, (((d.succAbove j).val : ℤ) + 1) * ((w (d.succAbove j)).val : ℤ) :=
      fun w d ↦ by rw [TauCeti.vtSyndrome_one_eq]; push_cast; exact Fin.sum_univ_succAbove _ d
    rw [hsplit x d₁, hsplit y d₂]; simp_rw [hxz, hyz, ← hxd1_eq]
    have hdiff_sum : (∑ j : Fin m, (((d₁.succAbove j).val : ℤ) + 1) * ((z j).val : ℤ)) -
          (∑ j : Fin m, (((d₂.succAbove j).val : ℤ) + 1) * ((z j).val : ℤ)) =
          ∑ j ∈ S, ((z j).val : ℤ) := by
      rw [← Finset.sum_sub_distrib, show (∑ j ∈ S, ((z j).val : ℤ)) =
        ∑ j : Fin m, if j ∈ S then ((z j).val : ℤ) else 0 from by simp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← sub_mul, hterm_diff j]; split_ifs <;> simp
    have hcoeff : ((d₁.val : ℤ) + 1) * ((x d₁).val : ℤ) - ((d₂.val : ℤ) + 1) * ((x d₁).val : ℤ) =
        - ∑ _j ∈ S, ((x d₁).val : ℤ) := by
      rw [Finset.sum_const, nsmul_eq_mul, hS_card, Nat.cast_sub (Fin.le_def.mp hd)]; ring
    rw [Finset.sum_sub_distrib]; linarith
  have hsum_abs : |∑ j ∈ S, (((z j).val : ℤ) - ((x d₁).val : ℤ))| ≤ (m : ℤ) :=
    calc _ ≤ ∑ j ∈ S, |((z j).val : ℤ) - ((x d₁).val : ℤ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ S, (1 : ℤ) := Finset.sum_le_sum fun j _ ↦ by
        have := ZMod.val_lt (z j); have := ZMod.val_lt (x d₁); rw [abs_le]; constructor <;> omega
      _ ≤ (m : ℤ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast le_trans (Finset.card_le_univ S) (by simp)
  have hmod0 : (((TauCeti.vtSyndrome 1 x : ℤ) - (TauCeti.vtSyndrome 1 y : ℤ) : ℤ) :
      ZMod (2 * (m + 1))) = 0 := by push_cast; rw [hx_mem.2, hy_mem.2, sub_self]
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod0
  have hsum_zero : (∑ j ∈ S, (((z j).val : ℤ) - ((x d₁).val : ℤ))) = 0 := by
    rw [hsyn_diff] at hq
    have hq0 : q = 0 := by
      by_contra hne; have hq1 : 1 ≤ |q| := Int.one_le_abs hne
      have habs : |∑ j ∈ S, (((z j).val : ℤ) - ((x d₁).val : ℤ))| =
          ((2 * (m + 1) : ℕ) : ℤ) * |q| := by rw [hq, abs_mul, abs_of_nonneg (by positivity)]
      push_cast at habs; nlinarith
    rw [hq, hq0, mul_zero]
  have hz_eq : ∀ j : Fin m, d₁.val ≤ j.val → j.val < d₂.val → z j = x d₁ := fun j hj1 hj2 ↦ by
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj1, hj2⟩
    have hval : (z j).val = (x d₁).val := by
      rcases zmod2_eq_zero_or_one (x d₁) with h0 | h1
      · have := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ by
          rw [h0, ZMod.val_zero]; exact Int.natCast_nonneg _).mp hsum_zero j hjS
        rw [h0, ZMod.val_zero] at this ⊢; omega
      · have hneg : (∑ j' ∈ S, (((x d₁).val : ℤ) - ((z j').val : ℤ))) = 0 := by
          rw [show (∑ j' ∈ S, (((x d₁).val : ℤ) - ((z j').val : ℤ))) =
            - ∑ j' ∈ S, (((z j').val : ℤ) - ((x d₁).val : ℤ)) from by simp, hsum_zero, neg_zero]
        have := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ by
          have := ZMod.val_lt (z j'); rw [h1, ZMod.val_one]; omega).mp hneg j hjS
        omega
    simpa only [ZMod.natCast_zmod_val] using congrArg ((↑) : ℕ → ZMod 2) hval
  ext k
  rcases lt_or_ge k.val d₁.val with hk1 | hk1
  · let j : Fin m := ⟨k.val, by have := d₁.isLt; omega⟩
    exact (deleteAt_apply_lt x (d := d₁) (k := j) hk1).symm.trans ((congrFun hdel j).trans
      (deleteAt_apply_lt y (d := d₂) (k := j) (lt_of_lt_of_le hk1 (Fin.le_def.mp hd))))
  · rcases lt_or_ge d₂.val k.val with hk2 | hk2
    · let j : Fin m := ⟨k.val - 1, by have := k.isLt; omega⟩
      have h1 := deleteAt_apply_ge x (d := d₁) (k := j)
        (by dsimp [j]; have := Fin.le_def.mp hd; omega)
      have h2 := deleteAt_apply_ge y (d := d₂) (k := j) (by dsimp [j]; omega)
      have hjk : (⟨j.val + 1, by omega⟩ : Fin (m + 1)) = k := Fin.ext (by dsimp [j]; omega)
      rw [hjk] at h1 h2; exact h1.symm.trans ((congrFun hdel j).trans h2)
    · have hxk : x k = x d₁ := by
        rcases eq_or_lt_of_le hk1 with heq | hlt
        · exact congrArg x (Fin.ext heq.symm)
        · let j : Fin m := ⟨k.val - 1, by have := d₂.isLt; omega⟩
          have h1 := deleteAt_apply_ge x (d := d₁) (k := j) (by dsimp [j]; omega)
          have hjk : (⟨j.val + 1, by omega⟩ : Fin (m + 1)) = k := Fin.ext (by dsimp [j]; omega)
          rw [hjk] at h1; exact h1.symm.trans (hz_eq j (by dsimp [j]; omega) (by dsimp [j]; omega))
      have hyk : y k = x d₁ := by
        rcases eq_or_lt_of_le hk2 with heq | hlt
        · exact (congrArg y (Fin.ext heq)).trans hxd1_eq.symm
        · let j : Fin m := ⟨k.val, by have := d₂.isLt; omega⟩
          have h2 := deleteAt_apply_lt y (d := d₂) (k := j) hlt
          rw [show (⟨j.val, by omega⟩ : Fin (m + 1)) = k from Fin.ext rfl] at h2
          exact h2.symm.trans ((congrFun hdel.symm j).trans (hz_eq j hk1 hlt))
      exact hxk.trans hyk.symm

private theorem bltCode_ballD_inter_eq_zero {n : ℕ} {a : ZMod (2 * n)}
    {x y : Fin n → ZMod 2} (hx : x ∈ bltCode n a) (hy : y ∈ bltCode n a) (hxy : x ≠ y) :
    (ballD x ∩ ballD y).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro z hz; rw [mem_inter, mem_ballD, mem_ballD] at hz
  rcases hz with ⟨⟨d₁, rfl⟩, ⟨d₂, h2⟩⟩
  rcases le_total d₁ d₂ with hd | hd
  · exact hxy (bltCode_deleteAt_eq_imp hx hy hd h2.symm)
  · exact hxy (bltCode_deleteAt_eq_imp hy hx hd h2).symm

/-- Distinct codewords in $BLT_a(n)$ (`main.tex:735-736`) have disjoint single-edit balls. -/
theorem bltCode_single_edit_disjoint {n : ℕ} {a : ZMod (2 * n)} {x y : Fin n → ZMod 2}
    (hx : x ∈ bltCode n a) (hy : y ∈ bltCode n a) (hxy : x ≠ y) :
    (ballS x ∩ ballS y).card = 0 ∧ (ballD x ∩ ballD y).card = 0 ∧
      (ballI x ∩ ballI y).card = 0 := by
  refine ⟨bltCode_ballS_inter_eq_zero hx hy hxy, bltCode_ballD_inter_eq_zero hx hy hxy, ?_⟩
  rw [← card_ballD_inter_eq_card_ballI_inter (mem_bltCode.mp hx).1 (mem_bltCode.mp hy).1 hxy]
  exact bltCode_ballD_inter_eq_zero hx hy hxy

/-- Every $BLT_a(n)$ is a balanced $(n, 1; B_2)$-reconstruction code (`main.tex:735-736`). -/
theorem bltCode_isBalancedReconstructionCode_one (n : ℕ) (a : ZMod (2 * n)) (B : EditChannel) :
    IsBalancedReconstructionCode n 1 B (bltCode n a) := by
  rw [isBalancedReconstructionCode_iff le_rfl]
  refine ⟨fun x hx ↦ (mem_bltCode.mp hx).1, fun x hx y hy hxy ↦ ?_⟩
  obtain ⟨hS, hD, hI⟩ := bltCode_single_edit_disjoint hx hy hxy
  cases B <;> simp only [EditChannel.ballInterCard_S, EditChannel.ballInterCard_D,
    EditChannel.ballInterCard_I, EditChannel.ballInterCard_DI, EditChannel.ballInterCard_SD,
    EditChannel.ballInterCard_SI, EditChannel.ballInterCard_edit, card_ballDI_inter,
    card_ballSD_inter, card_ballSI_inter, card_ballEdit_inter, hS, hD, hI] <;> decide

/-- Pigeonhole lower bound (`main.tex:736`): $|BLT_a(n)| \ge \binom{n}{n/2} / (2n)$. -/
theorem exists_bltCode_card_ge {n : ℕ} (hn : 1 ≤ n) :
    ∃ a : ZMod (2 * n), (n.choose (n / 2) : ℝ) / (2 * (n : ℝ)) ≤ ((bltCode n a).card : ℝ) := by
  have : NeZero (2 * n) := ⟨by omega⟩
  obtain ⟨a, ha⟩ := exists_fiber_card_ge (balancedWords n)
    (fun x ↦ (TauCeti.vtSyndrome 1 x : ZMod (2 * n)))
  rw [card_balancedWords, ZMod.card] at ha
  have hcard_eq : ((balancedWords n).filter fun x ↦
      (TauCeti.vtSyndrome 1 x : ZMod (2 * n)) = a).card = (bltCode n a).card := by
    congr 1; ext x; simp [mem_bltCode]
  rw [hcard_eq] at ha; push_cast at ha; exact ⟨a, ha⟩

/-- Upper bound $\rho_b(n, 1; B_2) \le \frac{3}{2}\log_2 n + \frac{3}{2}$ from $BLT_a(n)$. -/
theorem optBalancedRedundancy_one_le_of_bltCode {n : ℕ} (heven : Even n) (hn : 2 ≤ n)
    (B : EditChannel) : optBalancedRedundancy n 1 B ≤ 3 / 2 * Real.logb 2 (n : ℝ) + 3 / 2 := by
  obtain ⟨a, ha⟩ := exists_bltCode_card_ge (by omega : 1 ≤ n)
  linarith [optBalancedRedundancy_le_of_card_ge heven hn
    (bltCode_isBalancedReconstructionCode_one n a B) (by positivity : (0 : ℝ) < (n : ℝ)) ha]

/-! ### 3. Corollary  (`main.tex:695-698`) -/

/-- For $B_2 \in \{B^{\mathrm{SD}}, B^{\mathrm{SI}}\}$ and $N \in \{1, 2\}$,
$A^{B_2}(n, N) \le A^{\mathrm{S}}(n, 1)$. -/
theorem maxBalancedReconSize_SDI_le_S {n N : ℕ} {B : EditChannel}
    (hB : B ∈ ({.SD, .SI} : Finset EditChannel)) (hN1 : 1 ≤ N) (hN2 : N ≤ 2) :
    maxBalancedReconSize n N B ≤ maxBalancedReconSize n 1 .S :=
  maxBalancedReconSize_le_S_of hN1 hN2 fun x y ↦ by
    rcases (by simpa using hB : B = .SD ∨ B = .SI) with rfl | rfl
    · rw [EditChannel.ballInterCard_SD, card_ballSD_inter]; omega
    · rw [EditChannel.ballInterCard_SI, card_ballSI_inter]; omega

/-- **Corollary  (`main.tex:695-698`, explicit bounds)**:
$\frac{3}{2}\log_2 n - 1 \le \rho_b(n, N; B_2) \le \frac{3}{2}\log_2 n + \frac{3}{2}$. -/
theorem redundancy_SDI1_bounds {n N : ℕ} (heven : Even n) (hn : 2 ≤ n)
    {B : EditChannel} (hB : B ∈ ({.SD, .SI} : Finset EditChannel))
    (hN : N ∈ ({1, 2} : Finset ℕ)) :
    3 / 2 * Real.logb 2 (n : ℝ) - 1 ≤ optBalancedRedundancy n N B ∧
      optBalancedRedundancy n N B ≤ 3 / 2 * Real.logb 2 (n : ℝ) + 3 / 2 := by
  have hN' : N = 1 ∨ N = 2 := by simpa using hN
  have hN1 : 1 ≤ N := by omega
  have hS := optBalancedRedundancy_S_lower_bound (n := n) (N := 1) (by simp) heven hn
  rw [← optBalancedRedundancy_def] at hS
  have hle := optBalancedRedundancy_le_of_size_le hN1
    (maxBalancedReconSize_SDI_le_S (n := n) hB hN1 (by omega))
  exact ⟨by linarith, le_trans (optBalancedRedundancy_anti_N le_rfl (by omega) B)
    (optBalancedRedundancy_one_le_of_bltCode heven hn B)⟩

/-- **Corollary  (`main.tex:695-698`, asymptotic form)**:
$\rho_b(2k, N; B_2) = \frac{3}{2}\log_2(2k) + \Theta(1)$ for $N \in \{1, 2\}$. -/
theorem redundancy_SDI1_isBigO {B : EditChannel} (hB : B ∈ ({.SD, .SI} : Finset EditChannel))
    {N : ℕ} (hN : N ∈ ({1, 2} : Finset ℕ)) :
    (fun k : ℕ ↦ optBalancedRedundancy (2 * k) N B - 3 / 2 * Real.logb 2 ((2 * k : ℕ) : ℝ))
      =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
  one_two_isBigO_of_bounds fun heven hn ↦ redundancy_SDI1_bounds heven hn hB hN

/-! ### 4. Codes $\mathcal{D}_2(n, P, t)$ (`main.tex:714`) and $\mathcal{C}_a$ (`main.tex:725`) -/

/-- The code $\mathcal{D}_2(n, t, P) = \{\mathbf{c} \in \mathcal{R}_2^b(n, 1, P) :
\mathrm{Inv}(\mathbf{c}) \equiv t \pmod{1 + P}\}$ (`main.tex:714`). -/
noncomputable def d2Code (n P : ℕ) (t : ZMod (1 + P)) : Finset (Fin n → ZMod 2) :=
  (periodicFreeBalancedWords n 1 P).filter fun c ↦ (inversionCount c : ZMod (1 + P)) = t

theorem d2Code_def (n P : ℕ) (t : ZMod (1 + P)) : d2Code n P t =
    (periodicFreeBalancedWords n 1 P).filter fun c ↦ (inversionCount c : ZMod (1 + P)) = t := by
  unfold d2Code; rfl

@[simp]
theorem mem_d2Code {n P : ℕ} {t : ZMod (1 + P)} {c : Fin n → ZMod 2} :
    c ∈ d2Code n P t ↔
      c ∈ periodicFreeBalancedWords n 1 P ∧ (inversionCount c : ZMod (1 + P)) = t := by
  simp [d2Code]

/-- For $P \ge 1$ and $B_2 \in \{B^{\mathrm{SD}}, B^{\mathrm{SI}}\}$, $\mathcal{D}_2(n, t, P)$ is
a balanced $(n, 3; B_2)$-reconstruction code (`main.tex:714-716`). -/
theorem d2Code_isBalancedReconstructionCode {n P : ℕ} (hP : 1 ≤ P) (t : ZMod (1 + P))
    {B : EditChannel} (hB : B ∈ ({.SD, .SI} : Finset EditChannel)) :
    IsBalancedReconstructionCode n 3 B (d2Code n P t) := by
  rw [isBalancedReconstructionCode_iff (by omega)]
  refine ⟨fun c hc ↦ periodicFreeBalancedWords_subset_balancedWords n 1 P (mem_d2Code.mp hc).1,
    fun x hx y hy hxy ↦ ?_⟩
  rw [mem_d2Code] at hx hy
  have hnot := not_typeA_one_not_typeB_of_inversionCount_mod_eq hx.1 hP (hx.2.trans hy.2.symm)
  exact lt_of_not_ge fun h3 ↦ ((ballInterCard_SDI_ge_three_iff hB
    (periodicFreeBalancedWords_subset_balancedWords n 1 P hx.1)
    (periodicFreeBalancedWords_subset_balancedWords n 1 P hy.1) hxy).mp h3).elim
    hnot.1 fun ⟨m, hm⟩ ↦ hnot.2 m hm

/-- Pigeonhole lower bound (`main.tex:718`) for $\mathcal{D}_2(n, t, \lceil\log_2 n\rceil + 1)$. -/
theorem exists_d2Code_card_ge {n : ℕ} (heven : Even n) :
    ∃ t : ZMod (1 + (Nat.clog 2 n + 1)),
      (n.choose (n / 2) : ℝ) / (2 * (1 + ((Nat.clog 2 n + 1 : ℕ) : ℝ))) ≤
        ((d2Code n (Nat.clog 2 n + 1) t).card : ℝ) :=
  exists_periodicFree_invMod_card_ge (card_periodicFreeBalancedWords_one_clog_ge heven)

/-- The even-position parity code
$\mathcal{C}_a = \{\mathbf{x} \in U_n : \sum_{i=1}^{n/2} x_{2i} \equiv a \pmod 2\}$
(`main.tex:725`). -/
def parityEvenPosCode (n : ℕ) (a : ZMod 2) : Finset (Fin n → ZMod 2) :=
  (balancedWords n).filter fun x ↦ (∑ j : Fin (n / 2), x ⟨2 * j.val + 1, by omega⟩) = a

theorem parityEvenPosCode_def (n : ℕ) (a : ZMod 2) : parityEvenPosCode n a =
    (balancedWords n).filter fun x ↦ (∑ j : Fin (n / 2), x ⟨2 * j.val + 1, by omega⟩) = a := by
  unfold parityEvenPosCode; rfl

@[simp]
theorem mem_parityEvenPosCode {n : ℕ} {a : ZMod 2} {x : Fin n → ZMod 2} :
    x ∈ parityEvenPosCode n a ↔
      x ∈ balancedWords n ∧ (∑ j : Fin (n / 2), x ⟨2 * j.val + 1, by omega⟩) = a := by
  simp [parityEvenPosCode]

/-- No two codewords in $\mathcal{C}_a$ are Type-A-confusable with $m = 1$ (`main.tex:725-727`). -/
theorem parityEvenPosCode_not_typeAConfusable_one {n : ℕ} {a : ZMod 2} {x y : Fin n → ZMod 2}
    (hx : x ∈ parityEvenPosCode n a) (hy : y ∈ parityEvenPosCode n a) :
    ¬ TypeAConfusable x y 1 := by
  intro hA
  rw [mem_parityEvenPosCode] at hx hy; rw [typeAConfusable_iff] at hA
  rcases hA with ⟨_, _, _, _, u, v, hxy_cases⟩
  have hsum_eq : (∑ j : Fin (n / 2), x ⟨2 * j.val + 1, by omega⟩) =
      ∑ j : Fin (n / 2), y ⟨2 * j.val + 1, by omega⟩ := hx.2.trans hy.2.symm
  have hcoord : ∀ {c c' : List (ZMod 2)} (hc : c.length = 2) (hc' : c'.length = 2),
      List.ofFn x = u ++ c ++ v → List.ofFn y = u ++ c' ++ v →
      (∀ t : ℕ, (ht : t < 2) → c[t]'(by omega) ≠ c'[t]'(by omega)) → False := by
    intro c c' hc hc' hfx hfy hdiff
    obtain ⟨hlen, hlo, hhi, hmid⟩ := list_ofFn_eq_append_elim hc hc' hfx hfy
    let t : ℕ := if u.length % 2 = 0 then 1 else 0
    have ht : t < 2 := by dsimp [t]; split_ifs <;> omega
    let j₀ : Fin (n / 2) := ⟨u.length / 2, by omega⟩
    have hj₀ : 2 * j₀.val + 1 = u.length + t := by dsimp [j₀, t]; split_ifs <;> omega
    have hsplit : ∀ w : Fin n → ZMod 2, (∑ j : Fin (n / 2), w ⟨2 * j.val + 1, by omega⟩) =
        w ⟨2 * j₀.val + 1, by omega⟩ +
          ∑ j ∈ Finset.univ.erase j₀, w ⟨2 * j.val + 1, by omega⟩ := fun w ↦
      (Finset.add_sum_erase _ _ (Finset.mem_univ j₀)).symm
    have htail : (∑ j ∈ Finset.univ.erase j₀, x ⟨2 * j.val + 1, by omega⟩) =
        ∑ j ∈ Finset.univ.erase j₀, y ⟨2 * j.val + 1, by omega⟩ :=
      Finset.sum_congr rfl fun j hj ↦ by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (Finset.mem_erase.mp hj).1) with hlt | hgt
        · exact hlo ⟨2 * j.val + 1, by omega⟩ (by dsimp; omega)
        · exact hhi ⟨2 * j.val + 1, by omega⟩ (by dsimp; omega)
    rw [hsplit x, hsplit y, htail] at hsum_eq
    have hval := add_right_cancel hsum_eq; obtain ⟨hxt, hyt⟩ := hmid t ht (by omega)
    rw [show (⟨2 * j₀.val + 1, by omega⟩ : Fin n) = ⟨u.length + t, by omega⟩ from Fin.ext hj₀,
      hxt, hyt] at hval; exact hdiff t ht hval
  have halt : ∀ t : ℕ, (ht : t < 2) → (altList10 1)[t]'(by rw [length_altList10]; omega) ≠
      (altList01 1)[t]'(by rw [length_altList01]; omega) := fun t ht ↦ by
    rw [altList10_getElem (by rw [length_altList10]; omega),
      altList01_getElem (by rw [length_altList01]; omega)]; split_ifs <;> decide
  rcases hxy_cases with ⟨hfx, hfy⟩ | ⟨hfx, hfy⟩
  · exact hcoord (length_altList10 1) (length_altList01 1) hfx hfy halt
  · exact hcoord (length_altList01 1) (length_altList10 1) hfx hfy fun t ht h ↦ halt t ht h.symm

/-- $\mathcal{C}_a$ is a balanced $(n, 4; B_2)$-reconstruction code for
$B_2 \in \{B^{\mathrm{SD}}, B^{\mathrm{SI}}\}$ (`main.tex:727-728`). -/
theorem parityEvenPosCode_isBalancedReconstructionCode_SDI {n : ℕ} (a : ZMod 2)
    {B : EditChannel} (hB : B ∈ ({.SD, .SI} : Finset EditChannel)) :
    IsBalancedReconstructionCode n 4 B (parityEvenPosCode n a) := by
  rw [isBalancedReconstructionCode_iff (by omega)]
  refine ⟨fun x hx ↦ (mem_parityEvenPosCode.mp hx).1, fun x hx y hy hxy ↦ ?_⟩
  have hxb := (mem_parityEvenPosCode.mp hx).1; have hyb := (mem_parityEvenPosCode.mp hy).1
  have hle := ballInterCard_SDI_le_four hB hxb hyb hxy
  have hne := mt (ballInterCard_SDI_eq_four_iff hB hxb hyb hxy).mp
    (parityEvenPosCode_not_typeAConfusable_one hx hy)
  omega

/-- $\mathcal{C}_a$ is a balanced $(n, N; B^{\mathrm{edit}})$-reconstruction code for
$N \in \{5, 6\}$ (`main.tex:770`). -/
theorem parityEvenPosCode_isBalancedReconstructionCode_edit {n : ℕ} (a : ZMod 2)
    {N : ℕ} (hN : N ∈ ({5, 6} : Finset ℕ)) :
    IsBalancedReconstructionCode n N .edit (parityEvenPosCode n a) := by
  have hN' : N = 5 ∨ N = 6 := by simpa using hN
  rw [isBalancedReconstructionCode_iff (by omega)]
  refine ⟨fun x hx ↦ (mem_parityEvenPosCode.mp hx).1, fun x hx y hy hxy ↦ ?_⟩
  have hxb := (mem_parityEvenPosCode.mp hx).1; have hyb := (mem_parityEvenPosCode.mp hy).1
  have hle := ballInterCard_edit_le_six hxb hyb hxy
  have hne := mt (ballInterCard_edit_eq_six_iff hxb hyb hxy).mp
    (parityEvenPosCode_not_typeAConfusable_one hx hy)
  have hlt5 := (ballInterCard_edit_lt_five_iff_lt_six hxb hyb hxy).mpr (by omega); omega

/-- Pigeonhole lower bound (`main.tex:726`): $|\mathcal{C}_a| \ge \frac{1}{2}\binom{n}{n/2}$. -/
theorem exists_parityEvenPosCode_card_ge (n : ℕ) :
    ∃ a : ZMod 2, (n.choose (n / 2) : ℝ) / 2 ≤ ((parityEvenPosCode n a).card : ℝ) := by
  obtain ⟨a, ha⟩ := exists_fiber_card_ge (balancedWords n)
    (fun x ↦ ∑ j : Fin (n / 2), x ⟨2 * j.val + 1, by omega⟩)
  rw [card_balancedWords, ZMod.card] at ha; push_cast at ha; exact ⟨a, ha⟩

private theorem optBalancedRedundancy_le_of_parityEvenPosCode {n N : ℕ} {B : EditChannel}
    (hcode : ∀ a : ZMod 2, IsBalancedReconstructionCode n N B (parityEvenPosCode n a)) :
    optBalancedRedundancy n N B ≤ balancedSpaceRedundancy n + 1 := by
  obtain ⟨a, ha⟩ := exists_parityEvenPosCode_card_ge n
  have hch_pos : (0 : ℝ) < n.choose (n / 2) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hC_pos : (0 : ℝ) < ((parityEvenPosCode n a).card : ℝ) := lt_of_lt_of_le (by positivity) ha
  have hlog := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hC_pos).mpr ha
  rw [Real.logb_div hch_pos.ne' (by norm_num), Real.logb_self_eq_one (by norm_num)] at hlog
  have hopt := optBalancedRedundancy_le_codeRedundancy
    (Finset.card_pos.mp (Nat.cast_pos.mp hC_pos)) (hcode a)
  rw [codeRedundancy_def] at hopt; rw [balancedSpaceRedundancy_def]; linarith

/-- Upper bound $\rho_b(n, 4; B_2) \le \Delta + 1$ for
$B_2 \in \{B^{\mathrm{SD}}, B^{\mathrm{SI}}\}$ (`main.tex:728`). -/
theorem optBalancedRedundancy_SDI_four_le (n : ℕ) {B : EditChannel}
    (hB : B ∈ ({.SD, .SI} : Finset EditChannel)) :
    optBalancedRedundancy n 4 B ≤ balancedSpaceRedundancy n + 1 :=
  optBalancedRedundancy_le_of_parityEvenPosCode fun a ↦
    parityEvenPosCode_isBalancedReconstructionCode_SDI a hB

/-- Upper bound $\rho_b(n, N; B^{\mathrm{edit}}) \le \Delta + 1$ for $N \in \{5, 6\}$
(`main.tex:770`). -/
theorem optBalancedRedundancy_edit_five_six_le (n : ℕ) {N : ℕ} (hN : N ∈ ({5, 6} : Finset ℕ)) :
    optBalancedRedundancy n N .edit ≤ balancedSpaceRedundancy n + 1 :=
  optBalancedRedundancy_le_of_parityEvenPosCode fun a ↦
    parityEvenPosCode_isBalancedReconstructionCode_edit a hN

/-! ### 5. Theorem  (`main.tex:702-730`) -/

private theorem exists_optCode_at {n N : ℕ} (hN : 1 ≤ N) (B : EditChannel) :
    ∃ C : Finset (Fin n → ZMod 2), C ⊆ balancedWords n ∧ C.Nonempty ∧
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → B.ballInterCard x y < N) ∧
      codeRedundancy n C = optBalancedRedundancy n N B := by
  obtain ⟨C, hC, hcard⟩ := exists_isBalancedReconstructionCode_card_eq (n := n) hN B
  have hsub := (isBalancedReconstructionCode_iff hN B C).mp hC
  exact ⟨C, hsub.1, Finset.card_pos.mp (hcard ▸ one_le_maxBalancedReconSize n hN B), hsub.2,
    by rw [codeRedundancy_def, optBalancedRedundancy_def, hcard]⟩

private theorem optBalancedRedundancy_mid_isBigO_of {N : ℕ} {B : EditChannel} (hN : 1 ≤ N)
    (hfree_imp : ∀ {n : ℕ} {x y : Fin n → ZMod 2},
      x ∈ balancedWords n → y ∈ balancedWords n → x ≠ y →
      B.ballInterCard x y < N → ∀ m, ¬ TypeBConfusable x y m) (C_ub : ℝ)
    (hub_ev : ∀ k : ℕ, 4 ≤ k → optBalancedRedundancy (2 * k) N B ≤ 1 / 2 *
      Real.logb 2 ((2 * k : ℕ) : ℝ) + Real.logb 2 (Real.logb 2 ((2 * k : ℕ) : ℝ)) + C_ub) :
    (fun k : ℕ ↦ optBalancedRedundancy (2 * k) N B - (1 / 2 * Real.logb 2 ((2 * k : ℕ) : ℝ) +
      Real.logb 2 (Real.logb 2 ((2 * k : ℕ) : ℝ)))) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  obtain ⟨C₀, hC₀⟩ := lowerbound_typeB
  rw [Asymptotics.isBigO_iff]; refine ⟨max C₀ C_ub, ?_⟩
  filter_upwards [hC₀, Filter.eventually_ge_atTop 4] with k hk_lb hk4
  obtain ⟨C, hsub, hne, hcov, hopt⟩ := exists_optCode_at (n := 2 * k) hN B
  have hlb := hk_lb C hsub hne fun x hx y hy hxy ↦
    hfree_imp (hsub hx) (hsub hy) hxy (hcov x hx y hy hxy)
  have hub := hub_ev k hk4; rw [hopt] at hlb
  rw [Real.norm_eq_abs, norm_one, mul_one, abs_le]; push_cast at hlb hub ⊢
  constructor <;> linarith [le_max_left C₀ C_ub, le_max_right C₀ C_ub]

private theorem optBalancedRedundancy_const_tendsto_of {N : ℕ} {B : EditChannel} (hN : 1 ≤ N)
    (hub : ∀ n : ℕ, optBalancedRedundancy n N B ≤ balancedSpaceRedundancy n + 1)
    (hfree_imp : ∀ {n : ℕ} {x y : Fin n → ZMod 2},
      x ∈ balancedWords n → y ∈ balancedWords n → x ≠ y →
      B.ballInterCard x y < N → ¬ TypeAConfusable x y 1) :
    (∀ n : ℕ, optBalancedRedundancy n N B ≤ balancedSpaceRedundancy n + 1) ∧
      (∀ ε > 0, ∀ᶠ k in Filter.atTop,
        balancedSpaceRedundancy (2 * k) + 1 - ε ≤ optBalancedRedundancy (2 * k) N B) ∧
      Filter.Tendsto (fun k : ℕ ↦ optBalancedRedundancy (2 * k) N B -
        (balancedSpaceRedundancy (2 * k) + 1)) Filter.atTop (nhds 0) := by
  have hlb : ∀ ε > 0, ∀ᶠ k in Filter.atTop,
      balancedSpaceRedundancy (2 * k) + 1 - ε ≤ optBalancedRedundancy (2 * k) N B := by
    intro ε hε
    filter_upwards [lowerbound_typeB_one ε hε] with k hk
    obtain ⟨C, hsub, hne, hcov, hopt⟩ := exists_optCode_at (n := 2 * k) hN B
    have hcode := hk C hsub hne fun x hx y hy hxy ↦
      hfree_imp (hsub hx) (hsub hy) hxy (hcov x hx y hy hxy)
    rwa [hopt] at hcode
  exact ⟨hub, hlb, tendsto_sub_add_one_of_bounds hub hlb⟩

/-- **Theorem  ($N = 3$ case, `main.tex:706, 713-723`)**:
$\rho_b(2k, 3; B_2) = \frac{1}{2}\log_2(2k) + \log_2\log_2(2k) + \Theta(1)$. -/
theorem redundancy_SDI_three_isBigO {B : EditChannel}
    (hB : B ∈ ({.SD, .SI} : Finset EditChannel)) :
    (fun k : ℕ ↦ optBalancedRedundancy (2 * k) 3 B - (1 / 2 * Real.logb 2 ((2 * k : ℕ) : ℝ) +
      Real.logb 2 (Real.logb 2 ((2 * k : ℕ) : ℝ)))) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine optBalancedRedundancy_mid_isBigO_of (by omega)
    (fun hx hy hxy hlt m hm ↦ by
      have := (ballInterCard_SDI_ge_three_iff hB hx hy hxy).mpr (Or.inr ⟨m, hm⟩); omega)
    (5 / 2) fun k hk4 ↦ ?_
  have heven : Even (2 * k) := ⟨k, two_mul k⟩
  obtain ⟨t, ht⟩ := exists_d2Code_card_ge heven
  have hP_le : 1 + ((Nat.clog 2 (2 * k) + 1 : ℕ) : ℝ) ≤ 2 * Real.logb 2 ((2 * k : ℕ) : ℝ) := by
    have := clog_two_sub_one_lt_logb (by omega : 2 ≤ 2 * k); have := three_le_logb_two hk4
    rw [Nat.cast_add, Nat.cast_one]; linarith
  have hub := codeRedundancy_le_logb_logb_of_card_ge heven (by omega)
    (d2Code_isBalancedReconstructionCode (by omega) t hB) ht (by norm_num : (0 : ℝ) < 2) hP_le
  rw [Real.logb_self_eq_one (by norm_num)] at hub; linarith

/-- **Theorem  ($N = 4$ case, `main.tex:707, 724-730`)**:
$\rho_b(n, 4; B_2) \le \Delta + 1$, $\rho_b(2k, 4; B_2) \ge \Delta(2k) + 1 - o(1)$, and
$\rho_b(2k, 4; B_2) - (\Delta(2k) + 1) \to 0$. -/
theorem redundancy_SDI_four_bounds_and_tendsto {B : EditChannel}
    (hB : B ∈ ({.SD, .SI} : Finset EditChannel)) :
    (∀ n : ℕ, optBalancedRedundancy n 4 B ≤ balancedSpaceRedundancy n + 1) ∧
      (∀ ε > 0, ∀ᶠ k in Filter.atTop,
        balancedSpaceRedundancy (2 * k) + 1 - ε ≤ optBalancedRedundancy (2 * k) 4 B) ∧
      Filter.Tendsto (fun k : ℕ ↦ optBalancedRedundancy (2 * k) 4 B -
        (balancedSpaceRedundancy (2 * k) + 1)) Filter.atTop (nhds 0) :=
  optBalancedRedundancy_const_tendsto_of (by omega) (fun n ↦ optBalancedRedundancy_SDI_four_le n hB)
    fun hx hy hxy hlt hA ↦ by have := (ballInterCard_SDI_eq_four_iff hB hx hy hxy).mpr hA; omega

/-- Consolidated redundancy characterization across all $N \ge 1$ for
$B_2 \in \{B^{\mathrm{SD}}, B^{\mathrm{SI}}\}$ (`main.tex:695-730`). -/
theorem redundancy_SDI_characterization {B : EditChannel}
    (hB : B ∈ ({.SD, .SI} : Finset EditChannel)) :
    (∀ {N : ℕ}, N ∈ ({1, 2} : Finset ℕ) →
      (fun k : ℕ ↦ optBalancedRedundancy (2 * k) N B -
          3 / 2 * Real.logb 2 ((2 * k : ℕ) : ℝ)) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) ∧
    ((fun k : ℕ ↦ optBalancedRedundancy (2 * k) 3 B - (1 / 2 * Real.logb 2 ((2 * k : ℕ) : ℝ) +
      Real.logb 2 (Real.logb 2 ((2 * k : ℕ) : ℝ)))) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) ∧
    Filter.Tendsto
      (fun k : ℕ ↦ optBalancedRedundancy (2 * k) 4 B - (balancedSpaceRedundancy (2 * k) + 1))
      Filter.atTop (nhds 0) ∧
    (∀ {n N : ℕ}, 5 ≤ N → optBalancedRedundancy n N B = balancedSpaceRedundancy n) :=
  ⟨fun hN ↦ redundancy_SDI1_isBigO hB hN, redundancy_SDI_three_isBigO hB,
    (redundancy_SDI_four_bounds_and_tendsto hB).2.2,
    fun hN ↦ optBalancedRedundancy_SDI_eq_balancedSpaceRedundancy hB hN⟩

/-! ### 6. Theorem  (`main.tex:738-744`) -/

private theorem maxBalancedReconSize_edit_succ_eq {n N : ℕ} (hN : 1 ≤ N)
    (himp : ∀ {x y : Fin n → ZMod 2}, x ∈ balancedWords n → y ∈ balancedWords n →
      x ≠ y → EditChannel.edit.ballInterCard x y < N + 1 →
      EditChannel.edit.ballInterCard x y < N) :
    maxBalancedReconSize n (N + 1) .edit = maxBalancedReconSize n N .edit := by
  refine le_antisymm ?_ (maxBalancedReconSize_mono_N hN (by omega) .edit)
  obtain ⟨C, hC, hcard⟩ :=
    exists_isBalancedReconstructionCode_card_eq (n := n) (N := N + 1) (by omega) .edit
  rw [← hcard]; refine card_le_maxBalancedReconSize ?_
  rw [isBalancedReconstructionCode_iff (by omega)] at hC; rw [isBalancedReconstructionCode_iff hN]
  exact ⟨hC.1, fun x hx y hy hxy ↦ himp (hC.1 hx) (hC.1 hy) hxy (hC.2 x hx y hy hxy)⟩

/-- For $B^{\mathrm{edit}}$, $A^{\mathrm{edit}}(n, 2) = A^{\mathrm{edit}}(n, 1)$
(`main.tex:743`). -/
theorem maxBalancedReconSize_edit_two_eq_one (n : ℕ) :
    maxBalancedReconSize n 2 .edit = maxBalancedReconSize n 1 .edit :=
  maxBalancedReconSize_edit_succ_eq le_rfl fun hx hy hxy hlt ↦ by
    have hmem := ballInterCard_edit_mem hx hy hxy
    simp only [mem_insert, mem_singleton] at hmem; omega

/-- For $B^{\mathrm{edit}}$, $\rho_b(n, 2; B^{\mathrm{edit}}) = \rho_b(n, 1; B^{\mathrm{edit}})$
(`main.tex:743`). -/
theorem optBalancedRedundancy_edit_two_eq_one (n : ℕ) :
    optBalancedRedundancy n 2 .edit = optBalancedRedundancy n 1 .edit := by
  rw [optBalancedRedundancy_def, optBalancedRedundancy_def, maxBalancedReconSize_edit_two_eq_one]

/-- For $N \in \{1, 2\}$, $A^{\mathrm{edit}}(n, N) \le A^{\mathrm{S}}(n, 1)$ (`main.tex:743`). -/
theorem maxBalancedReconSize_edit_le_S {n N : ℕ} (hN1 : 1 ≤ N) (hN2 : N ≤ 2) :
    maxBalancedReconSize n N .edit ≤ maxBalancedReconSize n 1 .S :=
  maxBalancedReconSize_le_S_of hN1 hN2 fun x y ↦ by
    rw [EditChannel.ballInterCard_edit, card_ballEdit_inter]; omega

/-- **Theorem  (`main.tex:738-744`, explicit bounds)**:
$\frac{3}{2}\log_2 n - 1 \le \rho_b(n, N; B^{\mathrm{edit}}) \le \frac{3}{2}\log_2 n +
\frac{3}{2}$ for $N \in \{1, 2\}$. -/
theorem redundancy_E1_bounds {n N : ℕ} (heven : Even n) (hn : 2 ≤ n)
    (hN : N ∈ ({1, 2} : Finset ℕ)) :
    3 / 2 * Real.logb 2 (n : ℝ) - 1 ≤ optBalancedRedundancy n N .edit ∧
      optBalancedRedundancy n N .edit ≤ 3 / 2 * Real.logb 2 (n : ℝ) + 3 / 2 := by
  have hN' : N = 1 ∨ N = 2 := by simpa using hN
  have hN1 : 1 ≤ N := by omega
  have hS := optBalancedRedundancy_S_lower_bound (n := n) (N := 1) (by simp) heven hn
  rw [← optBalancedRedundancy_def] at hS
  have hle := optBalancedRedundancy_le_of_size_le hN1
    (maxBalancedReconSize_edit_le_S (n := n) hN1 (by omega))
  exact ⟨by linarith, le_trans (optBalancedRedundancy_anti_N le_rfl (by omega) .edit)
    (optBalancedRedundancy_one_le_of_bltCode heven hn .edit)⟩

/-- **Theorem  (`main.tex:738-744`, asymptotic form)**:
$\rho_b(2k, N; B^{\mathrm{edit}}) = \frac{3}{2}\log_2(2k) + \Theta(1)$ for $N \in \{1, 2\}$. -/
theorem redundancy_E1_isBigO {N : ℕ} (hN : N ∈ ({1, 2} : Finset ℕ)) :
    (fun k : ℕ ↦ optBalancedRedundancy (2 * k) N .edit -
        3 / 2 * Real.logb 2 ((2 * k : ℕ) : ℝ)) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
  one_two_isBigO_of_bounds fun heven hn ↦ redundancy_E1_bounds heven hn hN

/-! ### 7. Code $\mathcal{E}_2(n, P, t)$ & Theorem  (`main.tex:748-771`) -/

/-- For $B^{\mathrm{edit}}$, $A^{\mathrm{edit}}(n, 4) = A^{\mathrm{edit}}(n, 3)$. -/
theorem maxBalancedReconSize_edit_four_eq_three (n : ℕ) :
    maxBalancedReconSize n 4 .edit = maxBalancedReconSize n 3 .edit :=
  maxBalancedReconSize_edit_succ_eq (by omega) fun hx hy hxy ↦
    (ballInterCard_edit_lt_three_iff_lt_four hx hy hxy).mpr

/-- For $B^{\mathrm{edit}}$, $\rho_b(n, 4; B^{\mathrm{edit}}) = \rho_b(n, 3; B^{\mathrm{edit}})$
(`main.tex:760`). -/
theorem optBalancedRedundancy_edit_four_eq_three (n : ℕ) :
    optBalancedRedundancy n 4 .edit = optBalancedRedundancy n 3 .edit := by
  simp only [optBalancedRedundancy_def, maxBalancedReconSize_edit_four_eq_three]

/-- For $B^{\mathrm{edit}}$, $A^{\mathrm{edit}}(n, 6) = A^{\mathrm{edit}}(n, 5)$. -/
theorem maxBalancedReconSize_edit_six_eq_five (n : ℕ) :
    maxBalancedReconSize n 6 .edit = maxBalancedReconSize n 5 .edit :=
  maxBalancedReconSize_edit_succ_eq (by omega) fun hx hy hxy ↦
    (ballInterCard_edit_lt_five_iff_lt_six hx hy hxy).mpr

/-- For $B^{\mathrm{edit}}$, $\rho_b(n, 6; B^{\mathrm{edit}}) = \rho_b(n, 5; B^{\mathrm{edit}})$
(`main.tex:760`). -/
theorem optBalancedRedundancy_edit_six_eq_five (n : ℕ) :
    optBalancedRedundancy n 6 .edit = optBalancedRedundancy n 5 .edit := by
  simp only [optBalancedRedundancy_def, maxBalancedReconSize_edit_six_eq_five]

/-- The code $\mathcal{E}_2(n, t, P) = \{\mathbf{c} \in \mathcal{R}_2^b(n, 2, P) :
\mathrm{Inv}(\mathbf{c}) \equiv t \pmod{1 + P}\}$ (`main.tex:762`). -/
noncomputable def e2Code (n P : ℕ) (t : ZMod (1 + P)) : Finset (Fin n → ZMod 2) :=
  (periodicFreeBalancedWords n 2 P).filter fun c ↦ (inversionCount c : ZMod (1 + P)) = t

theorem e2Code_def (n P : ℕ) (t : ZMod (1 + P)) : e2Code n P t =
    (periodicFreeBalancedWords n 2 P).filter fun c ↦ (inversionCount c : ZMod (1 + P)) = t := by
  unfold e2Code; rfl

@[simp]
theorem mem_e2Code {n P : ℕ} {t : ZMod (1 + P)} {c : Fin n → ZMod 2} :
    c ∈ e2Code n P t ↔
      c ∈ periodicFreeBalancedWords n 2 P ∧ (inversionCount c : ZMod (1 + P)) = t := by
  simp [e2Code]

/-- For $P \ge 2$ and $N \in \{3, 4\}$, $\mathcal{E}_2(n, t, P)$ is a balanced
$(n, N; B^{\mathrm{edit}})$-reconstruction code (`main.tex:764`). -/
theorem e2Code_isBalancedReconstructionCode {n P : ℕ} (hP : 2 ≤ P) (t : ZMod (1 + P))
    {N : ℕ} (hN : N ∈ ({3, 4} : Finset ℕ)) :
    IsBalancedReconstructionCode n N .edit (e2Code n P t) := by
  have hN' : N = 3 ∨ N = 4 := by simpa using hN
  rw [isBalancedReconstructionCode_iff (by omega)]
  refine ⟨fun c hc ↦ periodicFreeBalancedWords_subset_balancedWords n 2 P (mem_e2Code.mp hc).1,
    fun x hx y hy hxy ↦ ?_⟩
  rw [mem_e2Code] at hx hy
  have hx_bal := periodicFreeBalancedWords_subset_balancedWords n 2 P hx.1
  have hy_bal := periodicFreeBalancedWords_subset_balancedWords n 2 P hy.1
  have hlt4 : EditChannel.edit.ballInterCard x y < 4 := by
    have hge := (ballInterCard_edit_ge_four_iff hx_bal hy_bal hxy).not; push Not at hge
    exact hge.mpr (not_typeA_not_typeB_of_inversionCount_mod_eq hx.1 hP (hx.2.trans hy.2.symm))
  have hlt3 := (ballInterCard_edit_lt_three_iff_lt_four hx_bal hy_bal hxy).mpr hlt4; omega

/-- Pigeonhole lower bound (`main.tex:765`) for $\mathcal{E}_2(n, t, 2\lceil\log_2 n\rceil + 3)$. -/
theorem exists_e2Code_card_ge {n : ℕ} (heven : Even n) :
    ∃ t : ZMod (1 + (2 * Nat.clog 2 n + 3)),
      (n.choose (n / 2) : ℝ) / (2 * (1 + ((2 * Nat.clog 2 n + 3 : ℕ) : ℝ))) ≤
        ((e2Code n (2 * Nat.clog 2 n + 3) t).card : ℝ) :=
  exists_periodicFree_invMod_card_ge (card_periodicFreeBalancedWords_two_clog_ge heven)

/-- **Theorem  for $B^{\mathrm{edit}}$ ($N \in \{3, 4\}$ case,
`main.tex:752, 761-768`)**:
$\rho_b(2k, N; B^{\mathrm{edit}}) = \frac{1}{2}\log_2(2k) + \log_2\log_2(2k) + \Theta(1)$. -/
theorem redundancy_edit_three_four_isBigO {N : ℕ} (hN : N ∈ ({3, 4} : Finset ℕ)) :
    (fun k : ℕ ↦ optBalancedRedundancy (2 * k) N .edit - (1 / 2 * Real.logb 2 ((2 * k : ℕ) : ℝ) +
      Real.logb 2 (Real.logb 2 ((2 * k : ℕ) : ℝ)))) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  have hN' : N = 3 ∨ N = 4 := by simpa using hN
  refine optBalancedRedundancy_mid_isBigO_of (by omega)
    (fun hx hy hxy hlt m hm ↦ by
      have := (ballInterCard_edit_ge_four_iff hx hy hxy).mpr (Or.inr ⟨m, hm⟩); omega)
    (7 / 2) fun k hk4 ↦ ?_
  have heven : Even (2 * k) := ⟨k, two_mul k⟩
  obtain ⟨t, ht⟩ := exists_e2Code_card_ge heven
  have hP_le : 1 + ((2 * Nat.clog 2 (2 * k) + 3 : ℕ) : ℝ) ≤
      4 * Real.logb 2 ((2 * k : ℕ) : ℝ) := by
    have := clog_two_sub_one_lt_logb (by omega : 2 ≤ 2 * k); have := three_le_logb_two hk4
    rw [Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ℝ) = 2 by rfl,
      show ((3 : ℕ) : ℝ) = 3 by rfl]; linarith
  have hub := codeRedundancy_le_logb_logb_of_card_ge heven (by omega)
    (e2Code_isBalancedReconstructionCode (by omega) t hN) ht (by norm_num : (0 : ℝ) < 4) hP_le
  have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]; norm_num
  rw [hlog4] at hub; linarith

/-- **Theorem  for $B^{\mathrm{edit}}$ ($N \in \{5, 6\}$ case,
`main.tex:753, 770`)**: $\rho_b(n, N; B^{\mathrm{edit}}) \le \Delta + 1$,
$\rho_b(2k, N; B^{\mathrm{edit}}) \ge \Delta(2k) + 1 - o(1)$, and
$\rho_b(2k, N; B^{\mathrm{edit}}) - (\Delta(2k) + 1) \to 0$. -/
theorem redundancy_edit_five_six_bounds_and_tendsto {N : ℕ}
    (hN : N ∈ ({5, 6} : Finset ℕ)) :
    (∀ n : ℕ, optBalancedRedundancy n N .edit ≤ balancedSpaceRedundancy n + 1) ∧
      (∀ ε > 0, ∀ᶠ k in Filter.atTop,
        balancedSpaceRedundancy (2 * k) + 1 - ε ≤ optBalancedRedundancy (2 * k) N .edit) ∧
      Filter.Tendsto (fun k : ℕ ↦
        optBalancedRedundancy (2 * k) N .edit - (balancedSpaceRedundancy (2 * k) + 1))
        Filter.atTop (nhds 0) := by
  have hN' : N = 5 ∨ N = 6 := by simpa using hN
  refine optBalancedRedundancy_const_tendsto_of (by omega)
    (fun n ↦ optBalancedRedundancy_edit_five_six_le n hN)
    fun hx hy hxy hlt hA ↦ by have := (ballInterCard_edit_eq_six_iff hx hy hxy).mpr hA; omega

/-- Consolidated redundancy characterization across all $N \ge 1$ for $B^{\mathrm{edit}}$
(Theorems  and , `main.tex:738-771`). -/
theorem redundancy_edit_characterization :
    (∀ {N : ℕ}, N ∈ ({1, 2} : Finset ℕ) →
      (fun k : ℕ ↦ optBalancedRedundancy (2 * k) N .edit -
          3 / 2 * Real.logb 2 ((2 * k : ℕ) : ℝ)) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) ∧
    (∀ {N : ℕ}, N ∈ ({3, 4} : Finset ℕ) →
      (fun k : ℕ ↦ optBalancedRedundancy (2 * k) N .edit - (1 / 2 * Real.logb 2 ((2 * k : ℕ) : ℝ) +
        Real.logb 2 (Real.logb 2 ((2 * k : ℕ) : ℝ)))) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) ∧
    (∀ {N : ℕ}, N ∈ ({5, 6} : Finset ℕ) → Filter.Tendsto (fun k : ℕ ↦
      optBalancedRedundancy (2 * k) N .edit - (balancedSpaceRedundancy (2 * k) + 1))
        Filter.atTop (nhds 0)) ∧
    (∀ {n N : ℕ}, 7 ≤ N → optBalancedRedundancy n N .edit = balancedSpaceRedundancy n) :=
  ⟨fun hN ↦ redundancy_E1_isBigO hN, fun hN ↦ redundancy_edit_three_four_isBigO hN,
    fun hN ↦ (redundancy_edit_five_six_bounds_and_tendsto hN).2.2,
    fun hN ↦ optBalancedRedundancy_edit_eq_balancedSpaceRedundancy hN⟩

/-! ### 8. Section 5 normalized redundancy $\rho'_b$ (`main.tex:780-782`) -/

/-- Normalized balanced redundancy $\rho'_b(n, N; B_2) = (n - \Delta) - \log_2 A^{B_2}(n, N)$
relative to $U_n$ (`main.tex:781`). -/
noncomputable def normBalancedRedundancy (n N : ℕ) (B : EditChannel) : ℝ :=
  ((n : ℝ) - balancedSpaceRedundancy n) - Real.logb 2 (maxBalancedReconSize n N B : ℝ)

theorem normBalancedRedundancy_def (n N : ℕ) (B : EditChannel) : normBalancedRedundancy n N B =
    ((n : ℝ) - balancedSpaceRedundancy n) - Real.logb 2 (maxBalancedReconSize n N B : ℝ) := by
  unfold normBalancedRedundancy; rfl

/-- $\rho'_b(n, N; B_2) = \rho_b(n, N; B_2) - \Delta(n)$ (`main.tex:781`). -/
theorem normBalancedRedundancy_eq_sub (n N : ℕ) (B : EditChannel) :
    normBalancedRedundancy n N B = optBalancedRedundancy n N B - balancedSpaceRedundancy n := by
  rw [normBalancedRedundancy_def, optBalancedRedundancy_def]; ring

/-- For $N \ge 1$, $\rho'_b(n, N; B_2) \ge 0$. -/
theorem normBalancedRedundancy_nonneg (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (B : EditChannel) :
    0 ≤ normBalancedRedundancy n N B := by
  rw [normBalancedRedundancy_eq_sub]
  linarith [balancedSpaceRedundancy_le_optBalancedRedundancy n hN B]

/-- On plateau thresholds where $\rho_b(n, N; B_2) = \Delta$, $\rho'_b(n, N; B_2) = 0$
(`main.tex:781`). -/
theorem normBalancedRedundancy_eq_zero_of_eq {n N : ℕ} {B : EditChannel}
    (h : optBalancedRedundancy n N B = balancedSpaceRedundancy n) :
    normBalancedRedundancy n N B = 0 := by rw [normBalancedRedundancy_eq_sub, h, sub_self]

/-- Plateau vanishing of $\rho'_b(n, N; B_2)$ across all seven single-edit channels. -/
theorem normBalancedRedundancy_plateau_eq_zero {n N : ℕ} {B : EditChannel}
    (h : (B = .S ∧ 3 ≤ N) ∨ (B ∈ ({.D, .I} : Finset EditChannel) ∧ 3 ≤ N) ∨
      (B ∈ ({.DI, .SD, .SI} : Finset EditChannel) ∧ 5 ≤ N) ∨ (B = .edit ∧ 7 ≤ N)) :
    normBalancedRedundancy n N B = 0 := by
  refine normBalancedRedundancy_eq_zero_of_eq ?_
  rcases h with ⟨rfl, hN⟩ | ⟨hB, hN⟩ | ⟨hB, hN⟩ | ⟨rfl, hN⟩
  · exact optBalancedRedundancy_S_eq_balancedSpaceRedundancy hN
  · exact optBalancedRedundancy_D_I_eq_balancedSpaceRedundancy hB hN
  · rcases (by simpa using hB : B = .DI ∨ B ∈ ({.SD, .SI} : Finset EditChannel)) with rfl | hSDI
    · exact optBalancedRedundancy_DI_eq_balancedSpaceRedundancy hN
    · exact optBalancedRedundancy_SDI_eq_balancedSpaceRedundancy hSDI hN
  · exact optBalancedRedundancy_edit_eq_balancedSpaceRedundancy hN

/-- Generic excess redundancy $\rho'_b(2k, N; B_2) = \log_2(2k) + \Theta(1)$ whenever
$\rho_b(2k, N; B_2) = \frac{3}{2}\log_2(2k) + \Theta(1)$ (`main.tex:780-782`). -/
theorem normBalancedRedundancy_one_isBigO_of {N : ℕ} {B : EditChannel}
    (h : (fun k : ℕ ↦ optBalancedRedundancy (2 * k) N B -
        3 / 2 * Real.logb 2 ((2 * k : ℕ) : ℝ)) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    (fun k : ℕ ↦ normBalancedRedundancy (2 * k) N B - Real.logb 2 ((2 * k : ℕ) : ℝ))
      =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
  (h.sub balancedSpaceRedundancy_isBigO).congr' (Filter.Eventually.of_forall fun k ↦ by
    dsimp only; rw [normBalancedRedundancy_eq_sub]; ring) Filter.EventuallyEq.rfl

/-- Excess redundancy $\rho'_b(2k, N; B_2) = \log_2(2k) + \Theta(1)$ across all single-edit
channels in the $\frac{3}{2}\log_2 n + \Theta(1)$ regime: $(B^{\mathrm{S}}, \{1, 2\})$,
$(B^{\mathrm{D}}, 1)$, $(B^{\mathrm{I}}, 1)$, $(B^{\mathrm{DI}}, \{1, 2\})$,
$(B^{\mathrm{SD}}, \{1, 2\})$, $(B^{\mathrm{SI}}, \{1, 2\})$, and $(B^{\mathrm{edit}}, \{1, 2\})$
(`main.tex:780-782`). -/
theorem normBalancedRedundancy_one_isBigO {N : ℕ} {B : EditChannel}
    (h : (B ∈ ({.S, .DI, .SD, .SI, .edit} : Finset EditChannel) ∧ N ∈ ({1, 2} : Finset ℕ)) ∨
      (B ∈ ({.D, .I} : Finset EditChannel) ∧ N = 1)) :
    (fun k : ℕ ↦ normBalancedRedundancy (2 * k) N B - Real.logb 2 ((2 * k : ℕ) : ℝ))
      =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  apply normBalancedRedundancy_one_isBigO_of
  rcases h with ⟨hB, hN⟩ | ⟨hB, rfl⟩
  · rcases (by simpa using hB :
        B = .S ∨ B = .DI ∨ B = .SD ∨ B = .SI ∨ B = .edit) with
        rfl | rfl | rfl | rfl | rfl
    · simpa only [optBalancedRedundancy_def] using optBalancedRedundancy_S_isBigO hN
    · exact redundancy_DI_le_two_isBigO hN
    · exact redundancy_SDI1_isBigO (by simp) hN
    · exact redundancy_SDI1_isBigO (by simp) hN
    · exact redundancy_E1_isBigO hN
  · exact redundancy_DI1_isBigO (by simp at hB ⊢; tauto)

/-- Generic intermediate excess redundancy $\rho'_b(2k, N; B_2) = \log_2\log_2(2k) + \Theta(1)$
whenever $\rho_b(2k, N; B_2) = \frac{1}{2}\log_2(2k) + \log_2\log_2(2k) + \Theta(1)$
(`main.tex:780-782`). -/
theorem normBalancedRedundancy_mid_isBigO_of {N : ℕ} {B : EditChannel}
    (h : (fun k : ℕ ↦ optBalancedRedundancy (2 * k) N B -
        (1 / 2 * Real.logb 2 ((2 * k : ℕ) : ℝ) +
          Real.logb 2 (Real.logb 2 ((2 * k : ℕ) : ℝ)))) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    (fun k : ℕ ↦ normBalancedRedundancy (2 * k) N B -
        Real.logb 2 (Real.logb 2 ((2 * k : ℕ) : ℝ))) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
  (h.sub balancedSpaceRedundancy_isBigO).congr' (Filter.Eventually.of_forall fun k ↦ by
    dsimp only; rw [normBalancedRedundancy_eq_sub]; ring) Filter.EventuallyEq.rfl

/-- Intermediate excess redundancy $\rho'_b(2k, N; B_2) = \log_2\log_2(2k) + \Theta(1)$ across
all single-edit channels in the $\frac{1}{2}\log_2 n + \log_2\log_2 n + \Theta(1)$ regime:
$(B^{\mathrm{D}}, 2)$, $(B^{\mathrm{I}}, 2)$, $(B^{\mathrm{DI}}, \{3, 4\})$,
$(B^{\mathrm{SD}}, 3)$, $(B^{\mathrm{SI}}, 3)$, and $(B^{\mathrm{edit}}, \{3, 4\})$
(`main.tex:780-782`). -/
theorem normBalancedRedundancy_mid_isBigO {N : ℕ} {B : EditChannel}
    (h : (B ∈ ({.D, .I} : Finset EditChannel) ∧ N = 2) ∨
      (B = .DI ∧ N ∈ ({3, 4} : Finset ℕ)) ∨
      (B ∈ ({.SD, .SI} : Finset EditChannel) ∧ N = 3) ∨
      (B = .edit ∧ N ∈ ({3, 4} : Finset ℕ))) :
    (fun k : ℕ ↦ normBalancedRedundancy (2 * k) N B -
        Real.logb 2 (Real.logb 2 ((2 * k : ℕ) : ℝ))) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  apply normBalancedRedundancy_mid_isBigO_of
  rcases h with ⟨hB, rfl⟩ | ⟨rfl, hN⟩ | ⟨hB, rfl⟩ | ⟨rfl, hN⟩
  · exact redundancy_D_I_two_isBigO hB
  · exact redundancy_DI_three_four_isBigO hN
  · exact redundancy_SDI_three_isBigO hB
  · exact redundancy_edit_three_four_isBigO hN

/-- Constant excess redundancy $\rho'_b(2k, N; B_2) = 1 - o(1)$ for $(B^{\mathrm{SD}}, 4)$,
$(B^{\mathrm{SI}}, 4)$, $(B^{\mathrm{edit}}, 5)$, and $(B^{\mathrm{edit}}, 6)$. -/
theorem normBalancedRedundancy_const_tendsto_one {N : ℕ} {B : EditChannel}
    (h : (B ∈ ({.SD, .SI} : Finset EditChannel) ∧ N = 4) ∨
      (B = .edit ∧ N ∈ ({5, 6} : Finset ℕ))) :
    (∀ n : ℕ, normBalancedRedundancy n N B ≤ 1) ∧
      Filter.Tendsto (fun k : ℕ ↦ normBalancedRedundancy (2 * k) N B) Filter.atTop (nhds 1) := by
  rcases h with ⟨hB, rfl⟩ | ⟨rfl, hN⟩
  · have hres := redundancy_SDI_four_bounds_and_tendsto hB
    exact ⟨fun n ↦ by rw [normBalancedRedundancy_eq_sub]; linarith [hres.1 n],
      tendsto_sub_nhds_zero_iff.mp <| hres.2.2.congr fun k ↦ by
        rw [normBalancedRedundancy_eq_sub]; ring⟩
  · have hres := redundancy_edit_five_six_bounds_and_tendsto hN
    exact ⟨fun n ↦ by rw [normBalancedRedundancy_eq_sub]; linarith [hres.1 n],
      tendsto_sub_nhds_zero_iff.mp <| hres.2.2.congr fun k ↦ by
        rw [normBalancedRedundancy_eq_sub]; ring⟩

end Papers.arxiv_2207_00832
