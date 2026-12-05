module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pandelis Dodos, Konstantinos Tyros,
   "Anticoncentration and Berry–Esseen bounds for random tensors", arXiv:2205.00708,
   https://arxiv.org/abs/2205.00708, DOI: https://doi.org/10.1007/s00440-023-01211-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00708.Defs
public import Papers.arxiv_2205_00708.VarianceFormula

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Section 9: Decomposition from `Z`-Statistics to `W`-Statistics

Formalizes Section 9.2–9.3 of `arXiv:2205.00708v3` (`\label{subsec9.2}`–`\label{subsubsec9.3}`,
`\label{e9.5}`–`\label{e9.32}`, Lemma `l9.3`, Proposition `p9.4`).

## Formalization notes

- In `arXiv:2205.00708v3`, Proposition `p9.4` (`(e9.12)`) fails with the verbatim `(e9.7)` weights
  (`paperMuWeight` / `paperDecompWeight`) because `(e9.18)` omits the injectivity constraint
  between `F \ G` and `G \ F` (`counterexample_paper_p94` gives discrepancy `2 * (n - 1)^2 / n > 0`
  for all `n ≥ 2` at `r = 2`). Including the matching inclusion-exclusion terms (`m ≥ 1` in
  `muWeight`) restores `(e9.16)` and `(e9.12)` while preserving Lemma `l9.3`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2205_00708

open ProbabilityTheory

/-! ## Decomposition Weights `\mu_{h,s}`, `\mu_u`, `w_{s,r}`, and Tail Sums `D_{s,p}` -/

section Weights

/-- Source paper's verbatim weight `\mu_{h,s}` from equation `(e9.7)`. -/
noncomputable def paperMuWeight (n h s : ℕ) : ℝ :=
  (Nat.choose s h : ℝ) * ∑ f ∈ range (s - h + 1), (2 : ℝ) ^ (s - h - f) * (-1 : ℝ) ^ f *
    (Nat.choose (s - h) f : ℝ) * (((n - s + f).factorial : ℝ) / (((n - s).factorial : ℝ) * n ^ f))
theorem paperMuWeight_def (n h s : ℕ) : paperMuWeight n h s =
    (Nat.choose s h : ℝ) * ∑ f ∈ range (s - h + 1), (2 : ℝ) ^ (s - h - f) * (-1 : ℝ) ^ f *
      (Nat.choose (s - h) f : ℝ) * (((n - s +
        f).factorial : ℝ) / (((n - s).factorial : ℝ) * n ^ f)) := rfl
@[simp, grind =] lemma paperMuWeight_apply (n h s : ℕ) : paperMuWeight n h s =
    (Nat.choose s h : ℝ) * ∑ f ∈ range (s - h + 1), (2 : ℝ) ^ (s - h - f) * (-1 : ℝ) ^ f *
      (Nat.choose (s - h) f : ℝ) * (((n - s +
        f).factorial : ℝ) / (((n - s).factorial : ℝ) * n ^ f)) := rfl

/-- Exact inclusion-exclusion weight `\mu_{h,s}` repairing `(e9.7)` (`m = 0` is `paperMuWeight`). -/
noncomputable def muWeight (n h s : ℕ) : ℝ :=
  (Nat.choose s h : ℝ) * ∑ m ∈ range (min h (s - h) + 1), (Nat.choose h m : ℝ) *
    (Nat.choose (s - h) m : ℝ) * (m.factorial : ℝ) * ∑ f ∈ range (s - h - m + 1),
      (2 : ℝ) ^ (s - h - m - f) * (-1 : ℝ) ^ f * (Nat.choose (s - h - m) f : ℝ) *
      (((n - s + f).factorial : ℝ) / (((n - s).factorial : ℝ) * (n : ℝ) ^ (m + f)))
theorem muWeight_def (n h s : ℕ) : muWeight n h s =
    (Nat.choose s h : ℝ) * ∑ m ∈ range (min h (s - h) + 1), (Nat.choose h m : ℝ) *
      (Nat.choose (s - h) m : ℝ) * (m.factorial : ℝ) * ∑ f ∈ range (s - h - m + 1),
        (2 : ℝ) ^ (s - h - m - f) * (-1 : ℝ) ^ f * (Nat.choose (s - h - m) f : ℝ) *
        (((n - s + f).factorial : ℝ) / (((n - s).factorial : ℝ) * (n : ℝ) ^ (m + f))) := rfl
@[simp, grind =] lemma muWeight_apply (n h s : ℕ) : muWeight n h s =
    (Nat.choose s h : ℝ) * ∑ m ∈ range (min h (s - h) + 1), (Nat.choose h m : ℝ) *
      (Nat.choose (s - h) m : ℝ) * (m.factorial : ℝ) * ∑ f ∈ range (s - h - m + 1),
        (2 : ℝ) ^ (s - h - m - f) * (-1 : ℝ) ^ f * (Nat.choose (s - h - m) f : ℝ) *
        (((n - s + f).factorial : ℝ) / (((n - s).factorial : ℝ) * (n : ℝ) ^ (m + f))) := rfl

/-- Chain product `\mu_u` along a list `u : List ℕ` from `(e9.8)`. -/
noncomputable def chainMuProd (n : ℕ) (u : List ℕ) : ℝ := chainProd (muWeight n) u
theorem chainMuProd_def (n : ℕ) (u : List ℕ) : chainMuProd n u = chainProd (muWeight n) u := rfl
@[simp, grind =] lemma chainMuProd_apply (n : ℕ) (u : List ℕ) :
    chainMuProd n u = chainProd (muWeight n) u := rfl

/-- Decomposition weight `w_{s,r}` from `(e9.9)`–`(e9.10)` using `muWeight`. -/
noncomputable def decompWeight (n s r : ℕ) : ℝ :=
  if s = r then 1 else if s < r then
    (-1 : ℝ) ^ (r - s + 1) * ∑ u ∈ chainSet s r, (-1 : ℝ) ^ u.length * chainMuProd n u else 0
theorem decompWeight_def (n s r : ℕ) : decompWeight n s r = if s = r then 1 else if s < r then
    (-1 : ℝ) ^ (r - s + 1) * ∑ u ∈ chainSet s r, (-1 : ℝ) ^ u.length * chainMuProd n u else 0 := rfl
@[simp,
  grind =] lemma decompWeight_self (n r : ℕ) : decompWeight n r r = 1 := by simp [decompWeight]
@[simp, grind =] lemma decompWeight_of_gt {n s r : ℕ} (h : r < s) : decompWeight n s r = 0 := by
  simp [decompWeight, show s ≠ r by omega, show ¬ s < r by omega]
/-- Unfolding of `decompWeight n s r` when `s < r`. -/
theorem decompWeight_of_lt {n s r : ℕ} (h : s < r) : decompWeight n s r =
    (-1 : ℝ) ^ (r - s + 1) * ∑ u ∈ chainSet s r, (-1 : ℝ) ^ u.length * chainMuProd n u := by
  simp [decompWeight, Nat.ne_of_lt h, h]
/-- Uniform chain-sum formula for `decompWeight n s r` whenever `s ≤ r`. -/
theorem decompWeight_eq_of_le {n s r : ℕ} (h : s ≤ r) : decompWeight n s r =
    (-1 : ℝ) ^ (r - s + 1) * ∑ u ∈ chainSet s r, (-1 : ℝ) ^ u.length * chainMuProd n u := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · simp
  · exact decompWeight_of_lt hlt

/-- Source paper's verbatim decomposition weight `w_{s,r}` built from `paperMuWeight`. -/
noncomputable def paperDecompWeight (n s r : ℕ) : ℝ :=
  if s = r then 1 else if s < r then (-1 : ℝ) ^ (r - s + 1) *
    ∑ u ∈ chainSet s r, (-1 : ℝ) ^ u.length * chainProd (paperMuWeight n) u else 0
theorem paperDecompWeight_def (n s r : ℕ) : paperDecompWeight n s r = if s = r then 1 else
    if s < r then (-1 : ℝ) ^ (r - s + 1) *
      ∑ u ∈ chainSet s r, (-1 : ℝ) ^ u.length * chainProd (paperMuWeight n) u else 0 := rfl
@[simp, grind =] lemma paperDecompWeight_self (n r : ℕ) : paperDecompWeight n r r = 1 := by
  simp [paperDecompWeight]
@[simp, grind =] lemma paperDecompWeight_of_gt {n s r : ℕ} (h : r < s) :
    paperDecompWeight n s r = 0 := by
  simp [paperDecompWeight, show s ≠ r by omega, show ¬ s < r by omega]
/-- Unfolding of `paperDecompWeight n s r` when `s < r`. -/
theorem paperDecompWeight_of_lt {n s r : ℕ} (h : s < r) : paperDecompWeight n s r =
    (-1 : ℝ) ^ (r - s + 1) * ∑ u ∈ chainSet s r,
      (-1 : ℝ) ^ u.length * chainProd (paperMuWeight n) u := by
  simp [paperDecompWeight, Nat.ne_of_lt h, h]

/-- Subset `\mathcal{X}_{s,p,r}` of chains in `chainSet s r` of length `≥ 2` with `u(2) ≥ p`. -/
def tailChainSet (s p r : ℕ) : Finset (List ℕ) :=
  (chainSet s r).filter (fun u ↦ 2 ≤ u.length ∧ p ≤ u.getD 1 0)
theorem tailChainSet_def (s p r : ℕ) :
    tailChainSet s p r = (chainSet s r).filter (fun u ↦ 2 ≤ u.length ∧ p ≤ u.getD 1 0) := rfl
@[simp, grind =] lemma mem_tailChainSet_iff {s p r : ℕ} {u : List ℕ} :
    u ∈ tailChainSet s p r ↔ u ∈ chainSet s r ∧ 2 ≤ u.length ∧ p ≤ u.getD 1 0 := by
  simp [tailChainSet]

private lemma chainSet_head_cons {a b : ℕ} {v : List ℕ} (hv : v ∈ chainSet a b) :
    ∃ rest, v = a :: rest := by
  rw [mem_chainSet_iff] at hv; rcases v with _ | ⟨x, rest⟩
  · simp at hv
  · simp only [List.head?_cons, Option.some.injEq] at hv; exact ⟨rest, hv.2.1 ▸ rfl⟩

/-- Every chain in `chainSet s r` (`s < r`) has second element `≥ s + 1`. -/
theorem tailChainSet_succ {s r : ℕ} (h : s < r) : tailChainSet s (s + 1) r = chainSet s r := by
  ext u; rw [mem_tailChainSet_iff, and_iff_left_iff_imp]; intro hu
  obtain ⟨_ | ⟨b, rest⟩, rfl⟩ := chainSet_head_cons hu
  · simp only [mem_chainSet_iff, List.getLast?_singleton, Option.some.injEq] at hu; omega
  · simp only [mem_chainSet_iff, List.isChain_cons_cons] at hu; exact ⟨by simp, by simp; omega⟩

/-- At `p = r` (`s < r`), `tailChainSet s r r = {[s, r]}`. -/
theorem tailChainSet_self_right {s r : ℕ} (h : s < r) : tailChainSet s r r = {[s, r]} := by
  ext u; rw [mem_tailChainSet_iff, mem_singleton]
  refine ⟨fun ⟨hu, _, hge⟩ ↦ ?_, fun hu ↦ hu ▸ ⟨mem_chainSet_iff.mpr ⟨by simp [h], rfl, rfl⟩,
    by simp, by simp⟩⟩
  obtain ⟨_ | ⟨b, _ | ⟨c, rest'⟩⟩, rfl⟩ := chainSet_head_cons hu
  · simp only [mem_chainSet_iff, List.getLast?_singleton, Option.some.injEq] at hu; omega
  · simp only [mem_chainSet_iff, List.getLast?_cons_cons, List.getLast?_singleton,
      Option.some.injEq] at hu; rw [hu.2.2]
  · rw [mem_chainSet_iff] at hu; have hne : c :: rest' ≠ [] := List.cons_ne_nil _ _
    have hl := hu.2.2; rw [List.getLast?_cons_cons, List.getLast?_cons_cons,
      List.getLast?_eq_some_getLast hne, Option.some.injEq] at hl
    have hbr := hl ▸ (List.pairwise_cons.mp
      (List.isChain_iff_pairwise.mp (List.isChain_cons_cons.mp hu.1).2)).1 _ (List.getLast_mem hne)
    simp only [List.getD_cons_succ, List.getD_cons_zero] at hge; omega

/-- Partition of `tailChainSet s p r` (`s < p < r`) into `tailChainSet s (p + 1) r` and chains
starting with `[s, p, …]`. -/
theorem tailChainSet_eq_union {s p r : ℕ} (hsp : s < p) (hpr : p < r) : tailChainSet s p r =
    tailChainSet s (p + 1) r ∪ (tailChainSet p (p + 1) r).image (s :: ·) := by
  rw [tailChainSet_succ hpr]; ext u; simp only [mem_tailChainSet_iff, mem_union, mem_image]
  refine ⟨fun ⟨hu, hlen, hge⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hgt : p + 1 ≤ u.getD 1 0
    · exact Or.inl ⟨hu, hlen, hgt⟩
    · right; obtain ⟨_ | ⟨b, rest⟩, rfl⟩ := chainSet_head_cons hu
      · simp at hlen
      · simp only [List.getD_cons_succ, List.getD_cons_zero] at hge hgt
        obtain rfl : b = p := by omega
        rw [mem_chainSet_iff] at hu
        exact ⟨b :: rest, mem_chainSet_iff.mpr ⟨(List.isChain_cons_cons.mp hu.1).2, rfl,
          by simpa [List.getLast?_cons_cons] using hu.2.2⟩, rfl⟩
  · rcases h with ⟨hu, hlen, hge⟩ | ⟨v, hv, rfl⟩
    · exact ⟨hu, hlen, by omega⟩
    · obtain ⟨rest, rfl⟩ := chainSet_head_cons hv; rw [mem_chainSet_iff] at hv
      exact ⟨mem_chainSet_iff.mpr ⟨List.isChain_cons_cons.mpr ⟨hsp, hv.1⟩, rfl,
        by simpa [List.getLast?_cons_cons] using hv.2.2⟩, by simp, by simp⟩

/-- Tail chain sum `D_{s,p}` from `(e9.13)`. -/
noncomputable def tailWeightSum (n s p r : ℕ) : ℝ :=
  ∑ u ∈ tailChainSet s p r, (-1 : ℝ) ^ u.length * chainMuProd n u
theorem tailWeightSum_def (n s p r : ℕ) :
    tailWeightSum n s p r = ∑ u ∈ tailChainSet s p r, (-1 : ℝ) ^ u.length * chainMuProd n u := rfl
@[simp, grind =] lemma tailWeightSum_apply (n s p r : ℕ) :
    tailWeightSum n s p r = ∑ u ∈ tailChainSet s p r, (-1 : ℝ) ^ u.length * chainMuProd n u := rfl
/-- Equation `(e9.14)`: `w_{s,r} = (-1)^{r - s + 1} D_{s, s+1}` for `s < r`. -/
theorem decompWeight_eq_tailWeightSum {n s r : ℕ} (h : s < r) :
    decompWeight n s r = (-1 : ℝ) ^ (r - s + 1) * tailWeightSum n s (s + 1) r := by
  rw [decompWeight_of_lt h, tailWeightSum_def, tailChainSet_succ h]
/-- Base value of `D_{s,r}` for `s < r`: `D_{s,r} = \mu_{s,r}`. -/
theorem tailWeightSum_self_right {n s r : ℕ} (h : s < r) :
    tailWeightSum n s r r = muWeight n s r := by
  rw [tailWeightSum_def, tailChainSet_self_right h, sum_singleton]; simp
/-- Equation `(e9.15)`: `D_{s,p} = D_{s,p+1} - D_{p,p+1} * \mu_{s,p}` for `s < p < r`. -/
theorem tailWeightSum_rec {n s p r : ℕ} (hsp : s < p) (hpr : p < r) : tailWeightSum n s p r =
    tailWeightSum n s (p + 1) r - tailWeightSum n p (p + 1) r * muWeight n s p := by
  rw [tailWeightSum_def, tailChainSet_eq_union hsp hpr, sum_union]
  · rw [sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2), tailWeightSum_def, tailWeightSum_def,
      sum_mul, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1; refine sum_congr rfl fun v hv ↦ ?_
    obtain ⟨rest, rfl⟩ := chainSet_head_cons (tailChainSet_succ hpr ▸ hv)
    simp only [List.length_cons, chainMuProd_apply, chainProd_cons_cons, pow_succ]; ring
  · rw [disjoint_left]; intro u hu1 hu2; rw [mem_tailChainSet_iff] at hu1
    rcases mem_image.mp hu2 with ⟨v, hv, rfl⟩
    obtain ⟨rest, rfl⟩ := chainSet_head_cons (tailChainSet_succ hpr ▸ hv)
    simp only [List.getD_cons_succ, List.getD_cons_zero] at hu1; omega

end Weights

/-! ## Proof of Lemma `l9.3` (Asymptotic Approximation of `w_{s,r}`) -/

section WeightApproximation

private noncomputable def innerFSum (n p k : ℕ) : ℝ :=
  ∑ f ∈ range (k + 1), (2 : ℝ) ^ (k - f) * (-1 : ℝ) ^ f * (Nat.choose k f : ℝ) *
    (((n - p + f).factorial : ℝ) / (((n - p).factorial : ℝ) * (n : ℝ) ^ f))

private lemma three_pow_mul_sq_div_le_half {n r : ℕ} (hr : 1 ≤ r) (hn : 6 ^ r * r ^ 2 ≤ n) :
    (3 : ℝ) ^ r * ((r : ℝ) ^ 2 / (n : ℝ)) ≤ 1 / 2 := by
  have h1 : 1 ≤ 6 ^ r := Nat.one_le_pow r 6 (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by nlinarith)
  have hn_real : (6 : ℝ) ^ r * (r : ℝ) ^ 2 ≤ n := by exact_mod_cast hn
  have h6 : (6 : ℝ) ^ r = (2 : ℝ) ^ r * (3 : ℝ) ^ r := by rw [← mul_pow]; norm_num
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ r := by simpa using pow_le_pow_right₀ (by norm_num) hr
  rw [← mul_div_assoc, div_le_iff₀ hn_pos]; nlinarith [sq_nonneg (r : ℝ),
    pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) r]

private lemma abs_innerFSum_sub_one_le {n p r k : ℕ} (hn : 0 < n) (hkp : k ≤ p)
    (hpr : p ≤ r) (hrn : r ≤ n) : |innerFSum n p k - 1| ≤ (3 : ℝ) ^ k * (r : ℝ) ^ 2 / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hq : ∀ f ≤ p, 1 - (f : ℝ) * r / n ≤
      (((n - p + f).factorial : ℝ) / (((n - p).factorial : ℝ) * n ^ f)) ∧
      (((n - p + f).factorial : ℝ) / (((n - p).factorial : ℝ) * n ^ f)) ≤ 1 := fun f ↦ by
    induction f with
    | zero => intro _; simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
    | succ f ih =>
      intro hf; obtain ⟨hlo, hhi⟩ := ih (by omega)
      set q := ((n - p + f).factorial : ℝ) / (((n - p).factorial : ℝ) * n ^ f)
      set c := ((p - (f + 1) : ℕ) : ℝ) / n
      have hcr : c ≤ (r : ℝ) / n :=
        div_le_div_of_nonneg_right (by exact_mod_cast (by omega : p - (f + 1) ≤ r)) hn_pos.le
      have hc1 : c ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : p - (f + 1) ≤ n))
      have hstep : (((n - p + (f + 1)).factorial : ℝ) / (((n - p).factorial : ℝ) * n ^ (f +
        1))) = q * (1 - c) := by
        have hfac : ((n - p + (f + 1)).factorial : ℝ) = ((n - p + f + 1 : ℕ) : ℝ) * ((n - p +
          f).factorial : ℝ) := by
          rw [show n - p + (f + 1) = (n - p + f) + 1 by omega, Nat.factorial_succ]; push_cast; ring
        have hsum : ((n - p + f + 1 : ℕ) : ℝ) + ((p - (f + 1) : ℕ) : ℝ) = n := by
          exact_mod_cast (show n - p + f + 1 + (p - (f + 1)) = n by omega)
        dsimp only [q, c]; rw [hfac, pow_succ]; field_simp [hn_pos.ne']; linarith
      have hq0 : 0 ≤ q := by positivity
      have hc0 : 0 ≤ c := by positivity
      have hadd : ((f : ℝ) + 1) * r / n = (f : ℝ) * r / n + r / n := by ring
      rw [hstep]; push_cast; exact ⟨by nlinarith, by nlinarith⟩
  have h1 : (1 : ℝ) = ∑ f ∈ range (k + 1),
    (2 : ℝ) ^ (k - f) * (-1 : ℝ) ^ f * (Nat.choose k f : ℝ) := by
    conv_lhs => rw [show (1 : ℝ) = ((-1 : ℝ) + 2) ^ k by norm_num, add_pow]
    exact sum_congr rfl fun _ _ ↦ by ring
  have h3 : ∑ f ∈ range (k + 1), (2 : ℝ) ^ (k - f) * (Nat.choose k f : ℝ) = (3 : ℝ) ^ k := by
    simpa [one_pow, one_mul] using (add_pow (1 : ℝ) (2 : ℝ) k).symm.trans (by norm_num)
  rw [show innerFSum n p k - 1 = ∑ f ∈ range (k + 1), (2 : ℝ) ^ (k - f) * (-1 : ℝ) ^ f *
      (Nat.choose k f : ℝ) * ((((n - p + f).factorial : ℝ) / (((n - p).factorial : ℝ) *
      n ^ f)) - 1) by
    conv_lhs => rw [h1]
    rw [innerFSum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring]
  calc _ ≤ ∑ f ∈ range (k + 1), |(2 : ℝ) ^ (k - f) * (-1 : ℝ) ^ f * (Nat.choose k f : ℝ) *
          ((((n - p + f).factorial : ℝ) / (((n - p).factorial : ℝ) * n ^ f)) - 1)| :=
            abs_sum_le_sum_abs _ _
    _ ≤ ∑ f ∈ range (k + 1), (2 : ℝ) ^ (k - f) * (Nat.choose k f : ℝ) * ((r : ℝ) ^ 2 / n) :=
        sum_le_sum fun f hf ↦ by
          obtain ⟨hlo, hhi⟩ := hq f ((Nat.le_of_lt_succ (mem_range.mp hf)).trans hkp)
          have hfr : (f : ℝ) * r / n ≤ (r : ℝ) ^ 2 / n := by
            rw [sq]; gcongr; exact_mod_cast ((Nat.le_of_lt_succ (mem_range.mp hf)).trans (hkp.trans
              hpr))
          simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Nat.abs_cast]
          gcongr; rw [abs_le]; exact ⟨by linarith, by linarith⟩
    _ = (3 : ℝ) ^ k * (r : ℝ) ^ 2 / n := by rw [← sum_mul, h3]; ring

/-- Sharper `(e9.29)` estimate for the verbatim weight `paperMuWeight`. -/
theorem abs_paperMuWeight_sub_choose_le {n r q p : ℕ} (hn : 0 < n) (hqp : q ≤ p)
    (hpr : p ≤ r) (hrn : r ≤ n) : |paperMuWeight n q p - (Nat.choose p q : ℝ)| ≤
      (Nat.choose p q : ℝ) * (3 : ℝ) ^ r * (r : ℝ) ^ 2 / n := by
  rw [show paperMuWeight n q p - (Nat.choose p q : ℝ) = (Nat.choose p q : ℝ) *
      (innerFSum n p (p - q) - 1) by rw [paperMuWeight_apply, innerFSum]; ring, abs_mul,
        Nat.abs_cast]
  have h3 : (3 : ℝ) ^ (p - q) ≤ (3 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) (by omega)
  have h1 := abs_innerFSum_sub_one_le hn (show p - q ≤ p by omega) hpr hrn
  calc _ ≤ (Nat.choose p q : ℝ) * ((3 : ℝ) ^ (p - q) * (r : ℝ) ^ 2 / n) := by gcongr
    _ ≤ (Nat.choose p q : ℝ) * ((3 : ℝ) ^ r * (r : ℝ) ^ 2 / n) := by gcongr
    _ = _ := by ring

/-- Repaired `(e9.29)` estimate for the exact weight `muWeight`. -/
theorem abs_muWeight_sub_choose_le {n r q p : ℕ} (hr : 1 ≤ r) (hn : 6 ^ r * r ^ 2 ≤ n)
    (hqp : q < p) (hpr : p ≤ r) : |muWeight n q p - (Nat.choose p q : ℝ)| ≤
      (Nat.choose p q : ℝ) * (2 * (3 : ℝ) ^ r) * (r : ℝ) ^ 2 / n := by
  have h1pow : 1 ≤ 6 ^ r := Nat.one_le_pow r 6 (by omega)
  have hn_pos : 0 < n := by nlinarith
  have hrn : r ≤ n := by nlinarith
  set x := (r : ℝ) ^ 2 / n; have hx0 : 0 ≤ x := by positivity
  have hhalf := three_pow_mul_sq_div_le_half hr hn
  have h3r : (3 : ℝ) ≤ (3 : ℝ) ^ r := by simpa using pow_le_pow_right₀ (by norm_num) hr
  have hx_le : x ≤ 1 / 6 := by nlinarith
  let M := min q (p - q)
  let term (m : ℕ) : ℝ := ((Nat.choose q m : ℝ) * (Nat.choose (p - q) m : ℝ) * (m.factorial : ℝ) /
    (n : ℝ) ^ m) * innerFSum n p (p - q - m)
  have hmu_eq : muWeight n q p - paperMuWeight n q p = (Nat.choose p q : ℝ) * ∑ k ∈ range M,
    term (k + 1) := by
    have hrw : muWeight n q p = (Nat.choose p q : ℝ) * ∑ m ∈ range (M + 1), term m := by
      rw [muWeight_apply]; congr 1; refine sum_congr rfl fun m _ ↦ ?_
      simp only [term, innerFSum, mul_sum]; exact sum_congr rfl fun f _ ↦ by rw [pow_add]; ring
    rw [hrw, sum_range_succ', paperMuWeight_apply]
    simp only [term, innerFSum, Nat.choose_zero_right, Nat.factorial_zero, Nat.cast_one, pow_zero,
      div_one, one_mul, Nat.sub_zero]; ring
  have hgeom : ∑ k ∈ range M, x ^ (k + 1) ≤ (6 / 5 : ℝ) * x := by
    simp_rw [pow_succ', ← mul_sum]
    have : ∑ k ∈ range M, x ^ k ≤ 6 / 5 := by
      nlinarith [geom_sum_mul_neg x M, pow_nonneg hx0 M,
        sum_nonneg fun k (_ : k ∈ range M) ↦ pow_nonneg hx0 k]
    nlinarith
  have htail : |muWeight n q p - paperMuWeight n q p| ≤ (Nat.choose p q : ℝ) * (2 * x) := by
    rw [hmu_eq, abs_mul, Nat.abs_cast]; gcongr
    calc _ ≤ ∑ k ∈ range M, |term (k + 1)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ range M, (3 / 2 : ℝ) * x ^ (k + 1) := sum_le_sum fun k hk ↦ by
            have hm := Nat.succ_le_of_lt (mem_range.mp hk); rw [abs_mul,
              abs_of_nonneg (by positivity)]
            have hA : |innerFSum n p (p - q - (k + 1))| ≤ 3 / 2 := by
              have h1 := abs_innerFSum_sub_one_le hn_pos (by omega : p - q - (k + 1) ≤ p) hpr hrn
              have h3x : (3 : ℝ) ^ (p - q - (k + 1)) * x ≤ 1 / 2 :=
                (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hx0).trans
                  hhalf
              have htri := abs_sub_abs_le_abs_sub (innerFSum n p (p - q - (k + 1))) 1
              simp only [abs_one] at htri; rw [mul_div_assoc] at h1; linarith
            have hle (a : ℕ) (ha : a ≤ r) : a.choose (k + 1) * (k + 1).factorial ≤ r ^ (k + 1) := by
              rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
              exact (Nat.descFactorial_le_pow a _).trans (Nat.pow_le_pow_left ha _)
            have hcomb_nat : q.choose (k + 1) * (p - q).choose (k + 1) * (k +
              1).factorial ≤ (r ^ 2) ^ (k + 1) :=
              calc _ = (q.choose (k + 1) * (k + 1).factorial) * (p - q).choose (k + 1) := by ring
                _ ≤ r ^ (k + 1) * r ^ (k + 1) := Nat.mul_le_mul (hle q (by omega))
                    ((Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)).trans (hle (p - q) (by
                      omega)))
                _ = (r ^ 2) ^ (k + 1) := by rw [← mul_pow, sq]
            have hcomb : (q.choose (k + 1) : ℝ) * ((p - q).choose (k + 1) : ℝ) * ((k +
              1).factorial : ℝ) /
                (n : ℝ) ^ (k + 1) ≤ x ^ (k + 1) := by
              rw [div_pow]; exact div_le_div_of_nonneg_right (by exact_mod_cast hcomb_nat) (by
                positivity)
            calc _ ≤ x ^ (k + 1) * (3 / 2 : ℝ) := by gcongr
              _ = _ := mul_comm _ _
      _ ≤ (3 / 2 : ℝ) * ((6 / 5 : ℝ) * x) := by rw [← mul_sum]; gcongr
      _ ≤ 2 * x := by linarith
  have hpaper := abs_paperMuWeight_sub_choose_le hn_pos (le_of_lt hqp) hpr hrn
  calc _ ≤ |muWeight n q p - paperMuWeight n q p| + |paperMuWeight n q p - (Nat.choose p q : ℝ)| :=
    by
        simpa [sub_add_sub_cancel] using abs_add_le (muWeight n q p - paperMuWeight n q p)
          (paperMuWeight n q p - (Nat.choose p q : ℝ))
    _ ≤ (Nat.choose p q : ℝ) * (2 * x) + (Nat.choose p q : ℝ) * (3 : ℝ) ^ r * x :=
        add_le_add htail (by simpa [x, mul_div_assoc] using hpaper)
    _ ≤ (Nat.choose p q : ℝ) * ((3 : ℝ) ^ r * x) + (Nat.choose p q : ℝ) * (3 : ℝ) ^ r * x := by
        gcongr; linarith
    _ = _ := by dsimp only [x]; ring

private lemma chainProd_choose_nonneg (u : List ℕ) :
    0 ≤ chainProd (fun a b ↦ (Nat.choose b a : ℝ)) u := by
  rcases u with _ | ⟨a, t⟩
  · simp
  · induction t generalizing a with
    | nil => simp
    | cons b rest ih => exact mul_nonneg (Nat.cast_nonneg _) (ih b)

private lemma abs_chainProd_sub_choose_of_bound {n r s : ℕ} {f : ℕ → ℕ → ℝ} (hr : 1 ≤ r)
    (hn : 6 ^ r * r ^ 2 ≤ n) (hsr : s < r)
    (hf : ∀ a b, a < b → b ≤ r → |f a b - (Nat.choose b a : ℝ)| ≤
      (Nat.choose b a : ℝ) * (2 * (3 : ℝ) ^ r) * (r : ℝ) ^ 2 / n)
    {u : List ℕ} (hu : u ∈ chainSet s r) :
    |chainProd f u - chainProd (fun a b ↦ (Nat.choose b a : ℝ)) u| ≤
      2 * (6 : ℝ) ^ r * (r : ℝ) ^ 3 * (r.factorial : ℝ) / n := by
  let g (a b : ℕ) : ℝ := (Nat.choose b a : ℝ)
  set ε : ℝ := (2 * (3 : ℝ) ^ r) * (r : ℝ) ^ 2 / n
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 := by
    have h3 := three_pow_mul_sq_div_le_half hr hn; rw [← mul_div_assoc] at h3
    dsimp only [ε]; rw [mul_assoc, mul_div_assoc]; linarith
  have hlen : u.length - 1 ≤ r := by
    rcases mem_image.mp (chainSet_of_lt hsr ▸ hu) with ⟨S, hS, rfl⟩
    have hc := card_le_card (mem_powerset.mp hS); rw [Nat.card_Ioo] at hc
    simp only [List.length_cons, List.length_append, List.length_nil, length_sort]; omega
  have hle_r : ∀ x ∈ u, x ≤ r := by
    rw [mem_chainSet_iff] at hu; intro x hx; have hne : u ≠ [] := by rintro rfl; simp at hu
    have hlast : u.getLast hne = r := by
      have := hu.2.2; rwa [List.getLast?_eq_some_getLast hne, Option.some.injEq] at this
    have hpw := List.isChain_iff_pairwise.mp hu.1
    have hdrop := List.dropLast_append_getLast hne; rw [hlast] at hdrop; rw [← hdrop] at hx hpw
    exact (List.mem_append.mp hx).elim
      (fun hx' ↦ le_of_lt ((List.pairwise_append.mp hpw).2.2 x hx' r (List.mem_singleton_self r)))
      (fun hx' ↦ le_of_eq (List.mem_singleton.mp hx'))
  have hfac : chainProd g u ≤ (r.factorial : ℝ) := by
    have hmul : ∀ {v : List ℕ} {a : ℕ}, v.IsChain (· < ·) → v.head? = some a →
        v.getLast? = some r → chainProd g v * (a.factorial : ℝ) ≤ (r.factorial : ℝ) := by
      intro v; induction v with
      | nil => intro _ _ hh; simp at hh
      | cons a t ih =>
        intro a' hc hh hl; simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
        rcases t with _ | ⟨b, rest⟩
        · simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst hl; simp
        · rw [List.isChain_cons_cons] at hc
          have hch : g a b * (a.factorial : ℝ) ≤ (b.factorial : ℝ) := by
            dsimp only [g]; exact_mod_cast (Nat.le_mul_of_pos_right _ (Nat.factorial_pos (b -
              a))).trans_eq
              (Nat.choose_mul_factorial_mul_factorial (le_of_lt hc.1))
          have h0 : 0 ≤ chainProd g (b :: rest) := chainProd_choose_nonneg (b :: rest)
          calc _ = chainProd g (b :: rest) * (g a b * (a.factorial : ℝ)) := by
                simp [chainProd_cons_cons]; ring
            _ ≤ chainProd g (b :: rest) * (b.factorial : ℝ) := by gcongr
            _ ≤ _ := ih hc.2 rfl (by simpa [List.getLast?_cons_cons] using hl)
    rw [mem_chainSet_iff] at hu
    nlinarith [hmul hu.1 hu.2.1 hu.2.2, chainProd_choose_nonneg u,
      (by exact_mod_cast Nat.factorial_pos s : (1 : ℝ) ≤ (s.factorial : ℝ))]
  have htel : ∀ {v : List ℕ}, v.IsChain (· < ·) → (∀ x ∈ v, x ≤ r) →
      |chainProd f v - chainProd g v| ≤
        ((v.length - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (v.length - 1) * ε * chainProd g v := by
    intro v; induction v with
    | nil => intro _ _; simp
    | cons a t ih =>
      intro hc hle; rcases t with _ | ⟨b, rest⟩
      · simp
      · rw [List.isChain_cons_cons] at hc
        have hih := ih hc.2 fun x hx ↦ hle x (List.mem_cons_of_mem a hx)
        have hgt : 0 ≤ chainProd g (b :: rest) := chainProd_choose_nonneg (b :: rest)
        have hfab : |f a b - g a b| ≤ g a b * ε :=
          (hf a b hc.1 (hle b (by simp))).trans_eq (by ring)
        have hf_bnd : |f a b| ≤ 2 * g a b := by
          have htri := abs_sub_abs_le_abs_sub (f a b) (g a b); rw [Nat.abs_cast] at htri
          nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.choose b a)]
        let k := (b :: rest).length - 1
        have h1pow2 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
        calc _ = |(f a b - g a b) * chainProd g (b :: rest) +
              f a b * (chainProd f (b :: rest) - chainProd g (b :: rest))| := by
              simp only [chainProd_cons_cons]; congr 1; ring
          _ ≤ |f a b - g a b| * chainProd g (b :: rest) +
              |f a b| * |chainProd f (b :: rest) - chainProd g (b :: rest)| := by
              simpa [abs_mul, abs_of_nonneg hgt] using abs_add_le
                ((f a b - g a b) * chainProd g (b :: rest))
                (f a b * (chainProd f (b :: rest) - chainProd g (b :: rest)))
          _ ≤ (g a b * ε) * chainProd g (b :: rest) +
              (2 * g a b) * ((k : ℝ) * (2 : ℝ) ^ k * ε * chainProd g (b :: rest)) := by gcongr
          _ = (1 + (k : ℝ) * (2 : ℝ) ^ (k + 1)) * ε * chainProd g (a :: b :: rest) := by
              simp only [chainProd_cons_cons, pow_succ]; ring
          _ ≤ ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) * ε * chainProd g (a :: b :: rest) := by
              have : 0 ≤ chainProd g (a :: b :: rest) :=
                chainProd_choose_nonneg _; gcongr; push_cast; linarith
          _ = _ := by rw [show (a :: b :: rest).length - 1 = k + 1 by simp [k]]
  have htel' := htel (mem_chainSet_iff.mp hu).1 hle_r
  have h0 : 0 ≤ chainProd g u := chainProd_choose_nonneg u
  have hlen_real : ((u.length - 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast hlen
  have hpow_le : (2 : ℝ) ^ (u.length - 1) ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hlen
  calc _ ≤ ((u.length - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (u.length - 1) * ε * chainProd g u := htel'
    _ ≤ (r : ℝ) * (2 : ℝ) ^ r * ε * (r.factorial : ℝ) := by gcongr
    _ = 2 * ((2 : ℝ) ^ r * (3 : ℝ) ^ r) * (r : ℝ) ^ 3 * (r.factorial : ℝ) / n :=
      by dsimp only [ε]; ring
    _ = _ := by rw [← mul_pow]; norm_num

/-- Estimate `(e9.31)` for `chainMuProd` along any chain `u ∈ chainSet s r`. -/
theorem abs_chainMuProd_sub_prod_choose_le {n r s : ℕ} (hr : 1 ≤ r) (hn : 6 ^ r * r ^ 2 ≤ n)
    (hsr : s < r) {u : List ℕ} (hu : u ∈ chainSet s r) :
    |chainMuProd n u - chainProd (fun a b ↦ (Nat.choose b a : ℝ)) u| ≤
      2 * (6 : ℝ) ^ r * (r : ℝ) ^ 3 * (r.factorial : ℝ) / n :=
  abs_chainProd_sub_choose_of_bound hr hn hsr
    (fun _ _ hab hbr ↦ abs_muWeight_sub_choose_le hr hn hab hbr) hu

private lemma abs_chainSum_sub_choose_le {n r s : ℕ} {f : ℕ → ℕ → ℝ} (hr : 1 ≤ r) (hsr : s < r)
    (hchain : ∀ u ∈ chainSet s r, |chainProd f u - chainProd (fun a b ↦ (Nat.choose b a : ℝ)) u| ≤
      2 * (6 : ℝ) ^ r * (r : ℝ) ^ 3 * (r.factorial : ℝ) / n) :
    |(-1 : ℝ) ^ (r - s + 1) * (∑ u ∈ chainSet s r, (-1 : ℝ) ^ u.length * chainProd f u) -
        (Nat.choose r s : ℝ)| ≤ (r : ℝ) ^ 3 * (18 : ℝ) ^ r * (r.factorial : ℝ) / n := by
  have hchoose_eq : (Nat.choose r s : ℝ) = (-1 : ℝ) ^ (r - s + 1) *
      ∑ u ∈ chainSet s r, (-1 : ℝ) ^ u.length * chainProd (fun a b ↦ (Nat.choose b a : ℝ)) u := by
    have hgam := gammaCoeff_eq (le_of_lt hsr); rw [gammaCoeff_def] at hgam
    have hsq : (-1 : ℝ) ^ (r - s) * (-1 : ℝ) ^ (r - s) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (Nat.choose r s : ℝ) = (-1 : ℝ) ^ (r - s) * ((-1 : ℝ) ^ (r - s) * (Nat.choose r s : ℝ)) :=
          by rw [← mul_assoc, hsq, one_mul]
      _ = (-1 : ℝ) ^ (r - s) * ∑ u ∈ chainSet s r, (-1 : ℝ) ^ (u.length + 1) *
            chainProd (fun a b ↦ (Nat.choose b a : ℝ)) u := by rw [← hgam]
      _ = _ := by rw [mul_sum, mul_sum]; exact sum_congr rfl fun _ _ ↦ by simp only [pow_succ]; ring
  rw [hchoose_eq, ← mul_sub, ← sum_sub_distrib, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul]
  have hcard_le : ((chainSet s r).card : ℝ) ≤ (2 : ℝ) ^ (r - 1) := by
    rw [card_chainSet hsr]; push_cast; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (2 : ℝ) ^ (r - 1) * 2 = (2 : ℝ) ^ r := by rw [← pow_succ, show r - 1 + 1 = r by omega]
  calc _ ≤ ∑ u ∈ chainSet s r, |(-1 : ℝ) ^ u.length * (chainProd f u -
          chainProd (fun a b ↦ (Nat.choose b a : ℝ)) u)| :=
        (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun _ _ ↦ by ring_nf)
    _ ≤ ∑ _u ∈ chainSet s r, (2 * (6 : ℝ) ^ r * (r : ℝ) ^ 3 * (r.factorial : ℝ) / n) :=
        sum_le_sum fun u hu ↦ by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hchain u hu
    _ ≤ (2 : ℝ) ^ (r - 1) * (2 * (6 : ℝ) ^ r * (r : ℝ) ^ 3 * (r.factorial : ℝ) / n) := by
        simp only [sum_const, nsmul_eq_mul]; gcongr
    _ = (r : ℝ) ^ 3 * ((2 : ℝ) ^ r * (6 : ℝ) ^ r) * (r.factorial : ℝ) / n := by rw [← h2]; ring
    _ = (r : ℝ) ^ 3 * (12 : ℝ) ^ r * (r.factorial : ℝ) / n := by rw [← mul_pow]; norm_num
    _ ≤ _ := by gcongr; norm_num

/-- **Lemma `l9.3` (`(e9.11)`)** for `decompWeight`. -/
theorem abs_decompWeight_sub_choose_le {n r s : ℕ} (hr : 1 ≤ r) (hn : 6 ^ r * r ^ 2 ≤ n)
    (hsr : s ≤ r) : |decompWeight n s r - (Nat.choose r s : ℝ)| ≤
      (r : ℝ) ^ 3 * (18 : ℝ) ^ r * (r.factorial : ℝ) / n := by
  rcases eq_or_lt_of_le hsr with rfl | hlt
  · simp only [decompWeight_self, Nat.choose_self, Nat.cast_one, sub_self, abs_zero]; positivity
  · rw [decompWeight_of_lt hlt]
    exact abs_chainSum_sub_choose_le hr hlt fun u hu ↦
      abs_chainMuProd_sub_prod_choose_le hr hn hlt hu

/-- **Lemma `l9.3` (`(e9.11)`)** also holds for the verbatim `(e9.7)` weight `paperDecompWeight`. -/
theorem abs_paperDecompWeight_sub_choose_le {n r s : ℕ} (hr : 1 ≤ r) (hn : 6 ^ r * r ^ 2 ≤ n)
    (hsr : s ≤ r) : |paperDecompWeight n s r - (Nat.choose r s : ℝ)| ≤
      (r : ℝ) ^ 3 * (18 : ℝ) ^ r * (r.factorial : ℝ) / n := by
  rcases eq_or_lt_of_le hsr with rfl | hlt
  · simp only [paperDecompWeight_self, Nat.choose_self, Nat.cast_one, sub_self,
    abs_zero]; positivity
  · have h1pow : 1 ≤ 6 ^ r := Nat.one_le_pow r 6 (by omega)
    rw [paperDecompWeight_of_lt hlt]
    refine abs_chainSum_sub_choose_le hr hlt fun u hu ↦
      abs_chainProd_sub_choose_of_bound hr hn hlt (fun a b hab hbr ↦ ?_) hu
    calc |paperMuWeight n a b - (Nat.choose b a : ℝ)|
        ≤ (Nat.choose b a : ℝ) * (3 : ℝ) ^ r * (r : ℝ) ^ 2 / n :=
          abs_paperMuWeight_sub_choose_le (by nlinarith) (le_of_lt hab) hbr (by nlinarith)
      _ ≤ (Nat.choose b a : ℝ) * (2 * (3 : ℝ) ^ r) * (r : ℝ) ^ 2 / n := by
          gcongr; linarith [show (0 : ℝ) ≤ (3 : ℝ) ^ r by positivity]

end WeightApproximation

/-! ## Proof of Proposition `p9.4` (Exact `Z`-to-`W` Decomposition) -/

section ZToWDecomposition

private def liftPermPrefix {s r : ℕ} (hsr : s ≤
  r) (σ : Equiv.Perm (Fin s)) : Equiv.Perm (Fin r) where
  toFun k := if hk : k.1 < s then Fin.castLE hsr (σ ⟨k.1, hk⟩) else k
  invFun k := if hk : k.1 < s then Fin.castLE hsr (σ.symm ⟨k.1, hk⟩) else k
  left_inv k := by by_cases hk : k.1 < s <;> simp [hk]
  right_inv k := by by_cases hk : k.1 < s <;> simp [hk]

private lemma isDoubleTensorA5_doubleTensorAvgPrefix {n r s : ℕ} (hsr : s ≤ r)
    {ζ : (Fin r → Fin n) → (Fin r → Fin n) → ℝ} (hA5 : IsDoubleTensorA5 ζ) :
    IsDoubleTensorA5 (doubleTensorAvgPrefix hsr ζ) := by
  have hperm (x : Fin s → Fin n) (σ : Equiv.Perm (Fin s)) (f : (Fin r → Fin n) → ℝ) :
      ∑ j ∈ univ.filter (ExtendsPrefix hsr (x ∘ σ)), f j =
        ∑ j ∈ univ.filter (ExtendsPrefix hsr x), f (j ∘ liftPermPrefix hsr σ) :=
    (sum_bij (fun j _ ↦ j ∘ liftPermPrefix hsr σ)
      (fun j hj ↦ mem_filter.mpr ⟨mem_univ _, fun k ↦ by
        simpa [liftPermPrefix, k.2] using (mem_filter.mp hj).2 (σ k)⟩)
      (fun _ _ _ _ hEq ↦ funext fun k ↦ by simpa using congrFun hEq ((liftPermPrefix hsr σ).symm k))
      (fun j hj ↦ ⟨j ∘ (liftPermPrefix hsr σ).symm, mem_filter.mpr ⟨mem_univ _, fun k ↦ by
        simpa [liftPermPrefix, k.2] using (mem_filter.mp hj).2 (σ.symm k)⟩, funext fun k ↦ by simp⟩)
      (fun _ _ ↦ rfl)).symm
  rw [isDoubleTensorA5_iff]; intro i p τ ρ; simp only [doubleTensorAvgPrefix_apply]; congr 1
  rw [hperm i τ]
  exact sum_congr rfl fun j _ ↦ (hperm p ρ _).trans
    (sum_congr rfl fun q _ ↦ hA5 j q (liftPermPrefix hsr τ) (liftPermPrefix hsr ρ))

private lemma isDoubleTensorA6_doubleTensorAvgPrefix {n r s : ℕ} (hsr : s ≤ r)
    {ζ : (Fin r → Fin n) → (Fin r → Fin n) → ℝ} (hA6 : IsDoubleTensorA6 ζ) :
    IsDoubleTensorA6 (doubleTensorAvgPrefix hsr ζ) := by
  rw [isDoubleTensorA6_iff]; intro i p hnot; simp only [doubleTensorAvgPrefix_apply]
  suffices ∑ j ∈ univ.filter (ExtendsPrefix hsr i), ∑ q ∈ univ.filter (ExtendsPrefix hsr p),
    ζ j q = 0 by
    rw [this, mul_zero]
  refine sum_eq_zero fun j hj ↦ sum_eq_zero fun q hq ↦ hA6 j q ?_
  rcases hnot with hi | hp
  · exact Or.inl fun hji ↦ hi fun a b hab ↦ Fin.castLE_injective hsr
      (hji (by rw [(mem_filter.mp hj).2 a, (mem_filter.mp hj).2 b, hab]))
  · exact Or.inr fun hqi ↦ hp fun a b hab ↦ Fin.castLE_injective hsr
      (hqi (by rw [(mem_filter.mp hq).2 a, (mem_filter.mp hq).2 b, hab]))

private lemma card_inj_ext_subset {n s : ℕ} (hsn : s ≤ n) (U : Finset (Fin s))
    (i₀ : ↥U → Fin n) (hi₀ : Function.Injective i₀) :
    ((injTupleSet n s).filter (ExtendsSubset i₀)).card *
      (n - s).factorial = (n - U.card).factorial := by
  let S : Finset (Fin n) := (univ.image i₀)ᶜ
  have hU_le : U.card ≤ s := by simpa using card_le_univ U
  have hS : S.card = n - U.card := by
    rw [card_compl, Fintype.card_fin, card_image_of_injective _ hi₀, card_univ, Fintype.card_coe]
  have hbij : ((injTupleSet n s).filter (ExtendsSubset i₀)).card = Fintype.card (↥Uᶜ ↪ ↥S) := by
    rw [← card_univ]
    refine card_bij (fun i hi ↦ ⟨fun u ↦ ⟨i u.1, mem_compl.mpr fun hm ↦ by
        obtain ⟨v, _, hv⟩ := mem_image.mp hm; rw [mem_filter, mem_injTupleSet] at hi
        exact (mem_compl.mp u.2) (hi.1 ((hi.2 v).trans hv).symm ▸ v.2)⟩,
      fun _ _ hEq ↦
        Subtype.ext ((mem_injTupleSet.mp (mem_filter.mp hi).1) (Subtype.ext_iff.mp hEq))⟩)
      (fun _ _ ↦ mem_univ _) (fun _ h₁ _ h₂ hEq ↦ funext fun k ↦ if hk : k ∈ U then
        ((mem_filter.mp h₁).2 ⟨k, hk⟩).trans ((mem_filter.mp h₂).2 ⟨k, hk⟩).symm
        else Subtype.ext_iff.mp (DFunLike.congr_fun hEq ⟨k, mem_compl.mpr hk⟩))
      (fun emb _ ↦ ⟨fun k ↦ if hk : k ∈ U then i₀ ⟨k, hk⟩ else (emb ⟨k, mem_compl.mpr hk⟩).1,
        mem_filter.mpr ⟨mem_injTupleSet.mpr fun k₁ k₂ hEq ↦ by
          split_ifs at hEq with h1 h2 h2
          · exact congrArg Subtype.val (hi₀ hEq)
          · exact absurd (hEq ▸ mem_image_of_mem i₀ (mem_univ (⟨k₁,
            h1⟩ : ↥U))) (mem_compl.mp (emb _).2)
          · exact absurd (hEq.symm ▸ mem_image_of_mem i₀ (mem_univ (⟨k₂,
            h2⟩ : ↥U))) (mem_compl.mp (emb _).2)
          · exact congrArg Subtype.val (emb.injective (Subtype.ext hEq)),
          fun u ↦ by simp [u.2]⟩, by ext u; simp [mem_compl.mp u.2]⟩)
  rw [hbij, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe, hS, card_compl,
    Fintype.card_fin, Nat.descFactorial_eq_div (by omega),
      show n - U.card - (s - U.card) = n - s by omega]
  exact Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))

private def IsPartialMatching {α β : Type*} (M : Finset (α × β)) : Prop :=
  (∀ p₁ ∈ M, ∀ p₂ ∈ M, p₁.1 = p₂.1 → p₁ = p₂) ∧ (∀ p₁ ∈ M, ∀ p₂ ∈ M, p₁.2 = p₂.2 → p₁ = p₂)

private instance instDecidableIsPartialMatching {α β : Type*} [DecidableEq α] [DecidableEq β]
    (M : Finset (α × β)) : Decidable (IsPartialMatching M) :=
  inferInstanceAs (Decidable ((∀ p₁ ∈ M, ∀ p₂ ∈ M, p₁.1 = p₂.1 → p₁ = p₂) ∧
    (∀ p₁ ∈ M, ∀ p₂ ∈ M, p₁.2 = p₂.2 → p₁ = p₂)))

private lemma neg_one_pow_eq_of_add_two_mul {a b k l : ℕ} (h : a + 2 * k = b + 2 * l) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  have hpow := congrArg ((-1 : ℝ) ^ ·) h
  simp only [pow_add, pow_mul, neg_one_sq, one_pow, mul_one] at hpow; exact hpow

private lemma sum_filter_double_eq_prod {α β : Type*} [Fintype α] [Fintype β]
    (P : α → Prop) (Q : β → Prop) [DecidablePred P] [DecidablePred Q] (f : α → β → ℝ) :
    (∑ a ∈ univ.filter P, ∑ b ∈ univ.filter Q, f a b) =
      ∑ ab : α × β, if P ab.1 ∧ Q ab.2 then f ab.1 ab.2 else 0 := by
  simp_rw [sum_filter, show ∀ a, (if P a then ∑ b : β, if Q b then f a b else 0 else 0) =
    ∑ b : β, if P a ∧ Q b then f a b else 0 from fun a ↦ by by_cases h : P a <;> simp [h]]
  rw [← sum_product', univ_product_univ]

private lemma ite_and_mul (P Q : Prop) [Decidable P] [Decidable Q] (a x : ℝ) :
    (if P then (1 : ℝ) else 0) * (a * if Q then (1 : ℝ) else 0) * x = a * if P ∧ Q then x else 0 :=
      by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma indicator_forall_not_eq_sum_powerset {α : Type*} (E : Finset α) (P : α → Prop)
    [Decidable (∀ p ∈ E, ¬P p)] [∀ M : Finset α, Decidable (∀ p ∈ M, P p)] :
    (if ∀ p ∈ E, ¬P p then (1 : ℝ) else 0) =
      ∑ M ∈ E.powerset, (-1 : ℝ) ^ M.card * if ∀ p ∈ M, P p then (1 : ℝ) else 0 := by
  classical
  have hprod : (if ∀ p ∈ E, ¬P p then (1 : ℝ) else 0) = ∏ p ∈ E,
    ((1 : ℝ) - if P p then 1 else 0) := by
    by_cases h : ∀ p ∈ E, ¬P p
    · rw [ite_eq_left h, prod_eq_one fun p hp ↦ by simp [h p hp]]
    · rw [ite_eq_right h]; push Not at h; rcases h with ⟨p₀, hp₀, hP⟩
      exact (prod_eq_zero hp₀ (by simp [hP])).symm
  rw [hprod, prod_sub (fun _ ↦ (1 : ℝ)) (fun p ↦ if P p then (1 : ℝ) else 0)]
  refine sum_congr rfl fun M _ ↦ ?_; simp only [prod_const_one, mul_one]
  by_cases hM : ∀ p ∈ M, P p
  · rw [ite_eq_left hM, prod_eq_one fun p hp ↦ by simp [hM p hp]]
  · rw [ite_eq_right hM]; push Not at hM; rcases hM with ⟨p₀, hp₀,
    hne⟩; rw [prod_eq_zero hp₀ (by simp [hne])]

private lemma card_inter_add_two_mul_matching_le {s : ℕ} {F G : Finset (Fin s)}
    {M : Finset (Fin s × Fin s)} (hMsub : M ⊆ (F \ G) ×ˢ (G \ F)) (hM : IsPartialMatching M) :
    (F ∩ G).card + 2 * M.card ≤ (F ∪ G).card := by
  have h1 : M.image Prod.fst ⊆ F \ G := fun _ hx ↦ by
    rcases mem_image.mp hx with ⟨p, hp, rfl⟩; exact (mem_product.mp (hMsub hp)).1
  have h2 : M.image Prod.snd ⊆ G \ F := fun _ hx ↦ by
    rcases mem_image.mp hx with ⟨p, hp, rfl⟩; exact (mem_product.mp (hMsub hp)).2
  have hc1 : (M.image Prod.fst).card = M.card :=
    card_image_of_injOn fun _ ha _ hb h ↦ hM.1 _ ha _ hb h
  have hc2 : (M.image Prod.snd).card = M.card :=
    card_image_of_injOn fun _ ha _ hb h ↦ hM.2 _ ha _ hb h
  have hd1 : Disjoint (F ∩ G) (M.image Prod.fst) := disjoint_left.mpr fun _ ha hb ↦
    (mem_sdiff.mp (h1 hb)).2 (mem_inter.mp ha).2
  have hd2 : Disjoint ((F ∩ G) ∪ M.image Prod.fst) (M.image Prod.snd) :=
    disjoint_left.mpr fun _ ha hb ↦
    (mem_sdiff.mp (h2 hb)).2 ((mem_union.mp ha).elim (fun h ↦ (mem_inter.mp h).1) (fun h ↦
      (mem_sdiff.mp (h1 h)).1))
  have hsub : (F ∩ G) ∪ M.image Prod.fst ∪ M.image Prod.snd ⊆ F ∪ G := union_subset
    (union_subset (inter_subset_left.trans subset_union_left) (h1.trans (sdiff_subset.trans
      subset_union_left)))
    (h2.trans (sdiff_subset.trans subset_union_right))
  have hc := card_le_card hsub; rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, hc1,
    hc2] at hc; omega

private lemma sum_condJ_eq_permZStat {n s : ℕ} (hn : 0 < n) {F G : Finset (Fin s)}
    {ξ : (Fin s → Fin n) → (Fin s → Fin n) → ℝ} (hA5 : IsDoubleTensorA5 ξ)
    (π : Equiv.Perm (Fin n)) {M : Finset (Fin s × Fin s)} (hMsub : M ⊆ (F \ G) ×ˢ (G \ F))
    (hM : IsPartialMatching M) (hts : (F ∩ G).card + M.card ≤ s) :
    (1 / (n : ℝ) ^ (2 * s - F.card - G.card)) * ∑ jq : (Fin s → Fin n) × (Fin s → Fin n),
        (if (∀ x ∈ F ∩ G, jq.2 x = π (jq.1 x)) ∧ (∀ p ∈ M, jq.2 p.2 = π (jq.1 p.1))
        then ξ jq.1 jq.2 else 0) =
      (n : ℝ) ^ ((F ∪ G).card - (F ∩ G).card - 2 * M.card) *
        permZStat (doubleTensorAvgPrefix hts ξ) π := by
  classical
  have hU_le : (F ∪ G).card ≤ s := by simpa using card_le_univ (F ∪ G)
  have h2m := card_inter_add_two_mul_matching_le hMsub hM; have hFG_c :=
    card_union_add_card_inter F G
  let e : Fin ((F ∩ G).card + M.card) ≃ ↥(F ∩ G) ⊕ ↥M :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe])).symm
  let g₁ := Sum.elim (Subtype.val : ↥(F ∩ G) → Fin s) (fun p : ↥M ↦ p.1.1) ∘ e
  let g₂ := Sum.elim (Subtype.val : ↥(F ∩ G) → Fin s) (fun p : ↥M ↦ p.1.2) ∘ e
  have hg_inj (proj : Fin s × Fin s → Fin s) (hd : ∀ p ∈ M, proj p ∉ F ∩ G)
      (hi : ∀ p₁ ∈ M, ∀ p₂ ∈ M, proj p₁ = proj p₂ → p₁ = p₂) :
      Function.Injective (Sum.elim (Subtype.val : ↥(F ∩ G) → Fin s) (fun p : ↥M ↦ proj p.1) ∘ e) :=
    Function.Injective.comp (fun a b hEq ↦ by
      rcases a with x | p <;> rcases b with y | q <;> simp only [Sum.elim_inl, Sum.elim_inr] at hEq
      · exact congrArg Sum.inl (Subtype.ext hEq)
      · exact absurd (hEq ▸ x.2) (hd q.1 q.2)
      · exact absurd (hEq.symm ▸ y.2) (hd p.1 p.2)
      · exact congrArg Sum.inr (Subtype.ext (hi p.1 p.2 q.1 q.2 hEq))) e.injective
  obtain ⟨τ₁,
    hτ₁⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE hts) g₁ (Fin.castLE_injective hts)
    (hg_inj Prod.fst (fun p hp hm ↦
      (mem_sdiff.mp (mem_product.mp (hMsub hp)).1).2 (mem_inter.mp hm).2) hM.1)
  obtain ⟨τ₂,
    hτ₂⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE hts) g₂ (Fin.castLE_injective hts)
    (hg_inj Prod.snd (fun p hp hm ↦
      (mem_sdiff.mp (mem_product.mp (hMsub hp)).2).2 (mem_inter.mp hm).1) hM.2)
  have hcond_iff (j q : Fin s → Fin n) :
      ((∀ x ∈ F ∩ G, q x = π (j x)) ∧ ∀ p ∈ M, q p.2 = π (j p.1)) ↔ ∀ k,
        q (g₂ k) = π (j (g₁ k)) := by
    refine ⟨fun hc k ↦ ?_, fun hk ↦ ⟨fun x hx ↦ ?_, fun p hp ↦ ?_⟩⟩
    · dsimp only [g₁, g₂,
      Function.comp_apply]; rcases e k with x | p <;> [exact hc.1 x.1 x.2; exact hc.2 p.1 p.2]
    · simpa [g₁, g₂] using hk (e.symm (Sum.inl ⟨x, hx⟩))
    · simpa [g₁, g₂] using hk (e.symm (Sum.inr ⟨p, hp⟩))
  symm; rw [permZStat_def]; simp_rw [doubleTensorAvgPrefix_apply, ← mul_sum]
  have hsum1 : (∑ i : Fin ((F ∩ G).card + M.card) → Fin n,
        ∑ j ∈ univ.filter (ExtendsPrefix hts i), ∑ q ∈ univ.filter (ExtendsPrefix hts (π ∘ i)),
          ξ j q) =
      ∑ jq : (Fin s → Fin n) × (Fin s → Fin n), if ∀ k : Fin ((F ∩ G).card + M.card),
          jq.2 (Fin.castLE hts k) = π (jq.1 (Fin.castLE hts k)) then ξ jq.1 jq.2 else 0 := by
    simp_rw [sum_filter_double_eq_prod]; rw [sum_comm]; refine sum_congr rfl fun ⟨j, q⟩ _ ↦ ?_
    have hi (i : Fin ((F ∩ G).card +
      M.card) → Fin n) : (ExtendsPrefix hts i j ∧ ExtendsPrefix hts (π ∘ i) q) ↔
        (∀ k, q (Fin.castLE hts k) = π (j (Fin.castLE hts k))) ∧ i = fun k ↦ j (Fin.castLE hts k) :=
      ⟨fun ⟨hj, hq⟩ ↦ ⟨fun k ↦ by simpa [hj k] using hq k, funext fun k ↦ (hj k).symm⟩,
        fun ⟨hc, hEq⟩ ↦ hEq ▸ ⟨fun _ ↦ rfl, fun k ↦ hc k⟩⟩
    simp_rw [hi]; by_cases hc : ∀ k, q (Fin.castLE hts k) = π (j (Fin.castLE hts k)) <;> simp [hc,
      sum_ite_eq']
  let ePerm : ((Fin s → Fin n) × (Fin s → Fin n)) ≃ ((Fin s → Fin n) × (Fin s → Fin n)) :=
    { toFun jq := (jq.1 ∘ τ₁, jq.2 ∘ τ₂), invFun jq := (jq.1 ∘ τ₁.symm, jq.2 ∘ τ₂.symm),
      left_inv jq := Prod.ext (funext fun k ↦ by simp) (funext fun k ↦ by simp),
      right_inv jq := Prod.ext (funext fun k ↦ by simp) (funext fun k ↦ by simp) }
  have hsum2 : (∑ jq : (Fin s → Fin n) × (Fin s → Fin n), if ∀ k : Fin ((F ∩ G).card + M.card),
          jq.2 (Fin.castLE hts k) = π (jq.1 (Fin.castLE hts k)) then ξ jq.1 jq.2 else 0) =
      ∑ jq : (Fin s → Fin n) × (Fin s → Fin n), if (∀ x ∈ F ∩ G, jq.2 x = π (jq.1 x)) ∧
          ∀ p ∈ M, jq.2 p.2 = π (jq.1 p.1) then ξ jq.1 jq.2 else 0 := by
    rw [← Equiv.sum_comp ePerm]; refine sum_congr rfl fun ⟨j, q⟩ _ ↦ ?_
    simp only [ePerm, Equiv.coe_fn_mk, Function.comp_apply, hτ₁, hτ₂, hA5 j q τ₁ τ₂,
      ← hcond_iff j q]
  rw [hsum1, hsum2, ← mul_assoc]; congr 1
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : 2 * s - F.card - G.card + ((F ∪ G).card - (F ∩ G).card - 2 * M.card) =
      2 * (s - ((F ∩ G).card + M.card)) := by omega
  calc (n : ℝ) ^ ((F ∪ G).card - (F ∩ G).card - 2 * M.card) * (1 / (n : ℝ) ^ (2 *
    (s - ((F ∩ G).card + M.card))))
      = (n : ℝ) ^ ((F ∪ G).card - (F ∩ G).card - 2 * M.card) / ((n : ℝ) ^ (2 *
        s - F.card - G.card) *
          (n : ℝ) ^ ((F ∪ G).card - (F ∩ G).card - 2 * M.card)) := by rw [← pow_add, hexp]; ring
    _ = 1 / (n : ℝ) ^ (2 * s - F.card - G.card) := by field_simp [hn0]

private lemma sum_inj_avgOp_eq {n s : ℕ} (hn : 0 < n) (hsn : s ≤ n) {F G : Finset (Fin s)}
    {ξ : (Fin s → Fin n) → (Fin s → Fin n) → ℝ} (hA5 : IsDoubleTensorA5 ξ)
    (hA6 : IsDoubleTensorA6 ξ) (π : Equiv.Perm (Fin n)) :
    (∑ i ∈ injTupleSet n s,
      doubleTensorAvgOp F G ξ (restrictSubset F i) (restrictSubset G (π ∘ i))) =
      (((n - (F ∪ G).card).factorial : ℝ) / ((n - s).factorial : ℝ)) *
        ∑ M ∈ ((F \ G) ×ˢ (G \ F)).powerset.filter IsPartialMatching, (-1 : ℝ) ^ M.card *
          if hts : (F ∩ G).card + M.card ≤ s then
            (n : ℝ) ^ ((F ∪ G).card - (F ∩ G).card - 2 * M.card) *
              permZStat (doubleTensorAvgPrefix hts ξ) π else 0 := by
  classical
  let E := (F \ G) ×ˢ (G \ F)
  simp_rw [doubleTensorAvgOp_apply, ← mul_sum, sum_filter_double_eq_prod]; rw [sum_comm]
  have hpt (jq : (Fin s → Fin n) × (Fin s → Fin n)) :
      (∑ i ∈ injTupleSet n s, if ExtendsSubset (restrictSubset F i) jq.1 ∧
          ExtendsSubset (restrictSubset G (π ∘ i)) jq.2 then ξ jq.1 jq.2 else 0) =
      (((n - (F ∪ G).card).factorial : ℝ) / ((n - s).factorial : ℝ)) *
        ∑ M ∈ E.powerset.filter IsPartialMatching, (-1 : ℝ) ^ M.card *
          if (∀ x ∈ F ∩ G, jq.2 x = π (jq.1 x)) ∧ ∀ p ∈ M, jq.2 p.2 = π (jq.1 p.1)
          then ξ jq.1 jq.2 else 0 := by
    rcases jq with ⟨j, q⟩
    by_cases hinj : Function.Injective j ∧ Function.Injective q
    · rcases hinj with ⟨hj, hq⟩
      let good : Prop := (∀ x ∈ F ∩ G, q x = π (j x)) ∧ ∀ p ∈ E, ¬(q p.2 = π (j p.1))
      have hcnt : (∑ i ∈ injTupleSet n s, if ExtendsSubset (restrictSubset F i) j ∧
            ExtendsSubset (restrictSubset G (π ∘ i)) q then ξ j q else 0) =
          (((n - (F ∪ G).card).factorial : ℝ) / ((n - s).factorial : ℝ)) *
            ((if good then 1 else 0) * ξ j q) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        by_cases hg : good
        · rw [ite_eq_left hg, one_mul]; congr 1
          let i₀ : ↥(F ∪ G) → Fin n := fun u ↦ if u.1 ∈ F then j u.1 else π.symm (q u.1)
          have hcross {a b : Fin s} (haF : a ∈ F) (hbG : b ∈ G) (hbF : b ∉ F) (h : j a =
            π.symm (q b)) : False := by
            have hqb : q b = π (j a) := by simpa using (congrArg π h).symm
            by_cases haG : a ∈ G
            · exact hbF (hq (hqb.trans (hg.1 a (mem_inter.mpr ⟨haF, haG⟩)).symm) ▸ haF)
            · exact hg.2 (a, b) (mem_product.mpr ⟨mem_sdiff.mpr ⟨haF, haG⟩, mem_sdiff.mpr ⟨hbG,
              hbF⟩⟩) hqb
          have hi₀ : Function.Injective i₀ := fun u₁ u₂ hEq ↦ Subtype.ext <| by
            dsimp only [i₀] at hEq; split_ifs at hEq with h1F h2F h2F
            · exact hj hEq
            · exact (hcross h1F ((mem_union.mp u₂.2).resolve_left h2F) h2F hEq).elim
            · exact (hcross h2F ((mem_union.mp u₁.2).resolve_left h1F) h1F hEq.symm).elim
            · exact hq (π.symm.injective hEq)
          have hfil : (injTupleSet n s).filter (fun i ↦ ExtendsSubset (restrictSubset F i) j ∧
              ExtendsSubset (restrictSubset G (π ∘ i)) q) =
                (injTupleSet n s).filter (ExtendsSubset i₀) := by
            ext i; simp only [mem_filter, extendsSubset_iff, restrictSubset_def,
              Function.comp_apply,
              and_congr_right_iff]; intro _
            refine ⟨fun ⟨hF, hG⟩ u ↦ ?_, fun hU ↦ ⟨fun u ↦ by
                simpa [i₀, u.2] using (hU ⟨u.1, mem_union_left G u.2⟩).symm, fun v ↦ by
                have hv := hU ⟨v.1,
                  mem_union_right F v.2⟩; dsimp only [i₀] at hv; split_ifs at hv with hvF
                · rw [hv, hg.1 v.1 (mem_inter.mpr ⟨hvF, v.2⟩)]
                · simpa using congrArg π hv.symm⟩⟩
            dsimp only [i₀]; split_ifs with huF
            · exact (hF ⟨u.1, huF⟩).symm
            · exact π.injective (by simpa using (hG ⟨u.1,
              (mem_union.mp u.2).resolve_left huF⟩).symm)
          rw [hfil, eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
          exact_mod_cast card_inj_ext_subset hsn (F ∪ G) i₀ hi₀
        · rw [ite_eq_right hg, zero_mul, mul_zero]
          have hempty : ((injTupleSet n s).filter fun i ↦ ExtendsSubset (restrictSubset F i) j ∧
              ExtendsSubset (restrictSubset G (π ∘ i)) q) = ∅ := by
            rw [filter_eq_empty_iff]; intro i hi ⟨hF, hG⟩; refine hg ⟨fun x hx ↦ ?_,
              fun p hp hqp ↦ ?_⟩
            · have h1 := hF ⟨x, (mem_inter.mp hx).1⟩; have h2 := hG ⟨x, (mem_inter.mp hx).2⟩
              simp only [restrictSubset_def, Function.comp_apply] at h1 h2; rw [h2, ← h1]
            · have hp' := mem_product.mp hp
              have hi1 : i p.1 = j p.1 := (hF ⟨p.1, (mem_sdiff.mp hp'.1).1⟩).symm
              have hi2 : π (i p.2) = q p.2 := (hG ⟨p.2, (mem_sdiff.mp hp'.2).1⟩).symm
              have h12 : p.2 = p.1 :=
                mem_injTupleSet.mp hi (π.injective (hi2.trans (hqp.trans (congrArg π hi1.symm))))
              exact (mem_sdiff.mp hp'.2).2 (h12 ▸ (mem_sdiff.mp hp'.1).1)
          rw [hempty, card_empty, Nat.cast_zero, zero_mul]
      rw [hcnt]; congr 1
      have hIE : (if good then (1 : ℝ) else 0) * ξ j q = (if ∀ x ∈ F ∩ G,
        q x = π (j x) then 1 else 0) *
            (if ∀ p ∈ E, ¬(q p.2 = π (j p.1)) then (1 : ℝ) else 0) * ξ j q := by
        simpa [good, one_mul] using
          (ite_and_mul (∀ x ∈ F ∩ G, q x = π (j x)) (∀ p ∈ E, ¬(q p.2 = π (j p.1))) 1 (ξ j q)).symm
      rw [hIE, indicator_forall_not_eq_sum_powerset E fun p ↦ q p.2 = π (j p.1), mul_sum, sum_mul,
        ← sum_subset (filter_subset IsPartialMatching _)]
      · exact sum_congr rfl fun M _ ↦
          ite_and_mul (∀ x ∈ F ∩ G, q x = π (j x)) (∀ p ∈ M,
            q p.2 = π (j p.1)) ((-1 : ℝ) ^ M.card) (ξ j q)
      · intro M hM hnotM
        by_cases hall : ∀ p ∈ M, q p.2 = π (j p.1)
        · exact absurd (mem_filter.mpr ⟨hM,
            fun _ ha _ hb h1 ↦ Prod.ext h1 (hq ((hall _ ha).trans (h1 ▸ (hall _ hb).symm))),
            fun _ ha _ hb h2 ↦
              Prod.ext (hj (π.injective ((hall _ ha).symm.trans (h2 ▸ hall _ hb)))) h2⟩) hnotM
        · simp only [hall, ↓reduceIte, mul_zero, zero_mul]
    · have hz : ξ j q = 0 := hA6 j q (not_and_or.mp hinj); simp [hz]
  simp_rw [hpt, ← mul_sum]; rw [mul_left_comm, sum_comm]; congr 1
  rw [mul_sum]; refine sum_congr rfl fun M hM ↦ ?_
  rcases mem_filter.mp hM with ⟨hMp, hMi⟩
  have h2m := card_inter_add_two_mul_matching_le (mem_powerset.mp hMp) hMi
  have hU_le : (F ∪ G).card ≤ s := by simpa using card_le_univ (F ∪ G)
  have hts : (F ∩ G).card + M.card ≤ s := by omega
  rw [dite_eq_left hts, ← mul_sum, mul_left_comm,
    sum_condJ_eq_permZStat hn hA5 π (mem_powerset.mp hMp) hMi hts]

private lemma sum_powerset_card {α : Type*} (S : Finset α) (φ : ℕ → ℝ) :
    ∑ T ∈ S.powerset, φ T.card = ∑ k ∈ range (S.card + 1), (Nat.choose S.card k : ℝ) * φ k := by
  classical
  rw [← sum_fiberwise_of_maps_to fun _ hT ↦
    mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp hT)))]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_congr rfl fun _ hT ↦ by rw [(mem_filter.mp hT).2], sum_const, nsmul_eq_mul,
    show S.powerset.filter (fun T ↦ T.card = k) = S.powersetCard k by ext; simp [mem_powersetCard],
      card_powersetCard]

private lemma sum_powerset_pair_card {α : Type*} [DecidableEq α] (U : Finset α) (w : ℕ → ℕ → ℝ) :
    ∑ F ∈ U.powerset, ∑ G ∈ U.powerset, w (F ∩ G).card (U \ (F ∪ G)).card =
      ∑ h ∈ range (U.card + 1), ∑ f ∈ range (U.card - h + 1),
        (Nat.choose U.card h : ℝ) * (Nat.choose (U.card - h) f : ℝ) * (2 : ℝ) ^ (U.card - h - f) *
          w h f := by
  rw [← sum_product']
  let S := U.powerset.sigma fun H ↦ (U \ H).powerset.sigma fun D ↦ ((U \ H) \ D).powerset
  have hbij : (∑ p ∈ U.powerset ×ˢ U.powerset, w (p.1 ∩ p.2).card (U \ (p.1 ∪ p.2)).card) =
      ∑ x ∈ S, w x.1.card x.2.1.card := by
    refine sum_bij' (fun p _ ↦ ⟨p.1 ∩ p.2, U \ (p.1 ∪ p.2), p.1 \ p.2⟩)
      (fun x _ ↦ (x.1 ∪ x.2.2, x.1 ∪ (((U \ x.1) \ x.2.1) \ x.2.2))) (fun ⟨F, G⟩ hp ↦ ?_)
      (fun ⟨H, D, R₁⟩ hx ↦ ?_) (fun ⟨F, G⟩ hp ↦ ?_) (fun ⟨H, D, R₁⟩ hx ↦ ?_) (fun _ _ ↦ rfl)
    · rcases mem_product.mp hp with ⟨hF, _⟩; simp only [S, mem_sigma, mem_powerset]
      exact ⟨inter_subset_left.trans (mem_powerset.mp hF),
        fun _ h ↦ by simp only [mem_sdiff, mem_union, mem_inter] at h ⊢; tauto,
        fun _ h ↦ by have := mem_powerset.mp hF (mem_sdiff.mp h).1; simp only [mem_sdiff,
          mem_inter, mem_union] at h ⊢; tauto⟩
    · simp only [S, mem_sigma, mem_powerset] at hx
      exact mem_product.mpr ⟨mem_powerset.mpr (union_subset hx.1 (hx.2.2.trans (sdiff_subset.trans
        sdiff_subset))),
        mem_powerset.mpr (union_subset hx.1 (sdiff_subset.trans (sdiff_subset.trans sdiff_subset)))⟩
    · rcases mem_product.mp hp with ⟨_, hG⟩; refine Prod.ext (by ext; simp) ?_
      ext y; have hy : y ∈ G → y ∈ U := fun h ↦ mem_powerset.mp hG h
      simp only [mem_union, mem_inter, mem_sdiff]; tauto
    · simp only [S, mem_sigma, mem_powerset] at hx
      have h1 : (H ∪ R₁) ∩ (H ∪ (((U \ H) \ D) \ R₁)) = H := by
        ext y; simp only [mem_inter, mem_union, mem_sdiff]; tauto
      have h2 : U \ ((H ∪ R₁) ∪ (H ∪ (((U \ H) \ D) \ R₁))) = D := by
        ext y; have hD' : y ∈ D → y ∈ U \ H := fun h ↦ hx.2.1 h
        have hR' : y ∈ R₁ → y ∈ (U \ H) \ D := fun h ↦ hx.2.2 h
        simp only [mem_sdiff, mem_union] at hD' hR' ⊢; tauto
      have h3 : (H ∪ R₁) \ (H ∪ (((U \ H) \ D) \ R₁)) = R₁ := by
        ext y; have hR' : y ∈ R₁ → y ∈ (U \ H) \ D := fun h ↦ hx.2.2 h
        simp only [mem_sdiff, mem_union] at hR' ⊢; tauto
      exact Sigma.ext h1 (heq_of_eq (Sigma.ext h2 (heq_of_eq h3)))
  rw [hbij]; dsimp only [S]; simp_rw [sum_sigma, sum_const, nsmul_eq_mul, card_powerset]
  have hinner (H : Finset α) (hH : H ∈ U.powerset) :
      (∑ D ∈ (U \ H).powerset, ((2 ^ ((U \ H) \ D).card : ℕ) : ℝ) * w H.card D.card) =
        ∑ f ∈ range (U.card - H.card + 1), (Nat.choose (U.card - H.card) f : ℝ) *
          (2 : ℝ) ^ (U.card - H.card - f) * w H.card f := by
    have hU_H : (U \ H).card = U.card - H.card := card_sdiff_of_subset (mem_powerset.mp hH)
    rw [sum_congr rfl fun D hD ↦ by rw [card_sdiff_of_subset (mem_powerset.mp hD), hU_H,
      Nat.cast_pow, Nat.cast_ofNat],
      sum_powerset_card (U \ H) fun f ↦ (2 : ℝ) ^ (U.card - H.card - f) * w H.card f, hU_H]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [sum_congr rfl hinner, sum_powerset_card U fun h ↦ ∑ f ∈ range (U.card - h + 1),
    (Nat.choose (U.card - h) f : ℝ) * (2 : ℝ) ^ (U.card - h - f) * w h f]
  refine sum_congr rfl fun _ _ ↦ ?_; rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring

private lemma card_disjoint_matchings (s m : ℕ) :
    (((univ : Finset (Fin s × Fin s)).powersetCard m).filter fun M ↦
      IsPartialMatching M ∧ Disjoint (M.image Prod.fst) (M.image Prod.snd)).card =
    Nat.choose s m * Nat.choose (s - m) m * m.factorial := by
  classical
  let S := ((univ : Finset (Fin s)).powersetCard m).sigma fun K₁ ↦ (univ : Finset (↥K₁ ↪ ↥K₁ᶜ))
  have hcardS : S.card = Nat.choose s m * Nat.choose (s - m) m * m.factorial := by
    dsimp only [S]
    rw [card_sigma, sum_congr rfl fun K₁ hK1 ↦ by
        rw [card_univ, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe, card_compl,
          Fintype.card_fin, (mem_powersetCard.mp hK1).2, Nat.descFactorial_eq_factorial_mul_choose],
      sum_const, smul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]; ring
  rw [← hcardS]; symm
  let imgOf (x : Σ K₁ : Finset (Fin s), ↥K₁ ↪ ↥K₁ᶜ) : Finset (Fin s × Fin s) :=
    (univ : Finset ↥x.1).image fun u ↦ (u.1, (x.2 u).1)
  have hfst (x : Σ K₁ : Finset (Fin s), ↥K₁ ↪ ↥K₁ᶜ) : (imgOf x).image Prod.fst = x.1 := by
    ext a; simp only [imgOf, mem_image, mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨u, rfl⟩, h⟩ ↦ h ▸ u.2, fun ha ↦ ⟨_, ⟨⟨a, ha⟩, rfl⟩, rfl⟩⟩
  refine card_bij (fun x _ ↦ imgOf x) (fun x hx ↦ ?_) (fun x₁ _ x₂ _ hEq ↦ ?_) (fun M hM ↦ ?_)
  · refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_image_of_injective _ fun _ _ h ↦ Subtype.ext (Prod.mk.inj h).1, card_univ,
        Fintype.card_coe,
        (mem_powersetCard.mp (mem_sigma.mp hx).1).2]⟩,
      ⟨fun _ h₁ _ h₂ h1 ↦ by
        rcases mem_image.mp h₁ with ⟨_, _, rfl⟩; rcases mem_image.mp h₂ with ⟨_, _, rfl⟩
        obtain rfl := Subtype.ext h1; rfl,
       fun _ h₁ _ h₂ h2 ↦ by
        rcases mem_image.mp h₁ with ⟨_, _, rfl⟩; rcases mem_image.mp h₂ with ⟨_, _, rfl⟩
        obtain rfl := x.2.injective (Subtype.ext h2); rfl⟩,
      disjoint_left.mpr fun y h1 h2 ↦ by
        rw [hfst x] at h1; rcases mem_image.mp h2 with ⟨_, hp, rfl⟩
        rcases mem_image.mp hp with ⟨u, _, rfl⟩; exact mem_compl.mp (x.2 u).2 h1⟩
  · have hK : x₁.1 = x₂.1 := by rw [← hfst x₁, ← hfst x₂, hEq]
    rcases x₁ with ⟨K₁, e₁⟩; rcases x₂ with ⟨K₂, e₂⟩; dsimp only at hK; subst hK
    refine Sigma.ext rfl (heq_of_eq (DFunLike.ext _ _ fun u ↦ ?_))
    rcases mem_image.mp (hEq ▸ mem_image_of_mem _ (mem_univ u) : (u.1, (e₁ u).1) ∈ imgOf ⟨K₁,
      e₂⟩) with ⟨v, _, hv⟩
    obtain rfl : v = u := Subtype.ext (Prod.mk.inj hv).1; exact Subtype.ext (Prod.mk.inj hv).2.symm
  · rcases mem_filter.mp hM with ⟨hMc, ⟨hM1, hM2⟩, hdisj⟩; let K₁ := M.image Prod.fst
    have hex (u : ↥K₁) : ∃ y : ↥K₁ᶜ, (u.1, y.1) ∈ M := by
      rcases mem_image.mp u.2 with ⟨⟨_, y⟩, hp, rfl⟩
      exact ⟨⟨y, mem_compl.mpr fun hm ↦ disjoint_left.mp hdisj hm (mem_image_of_mem Prod.snd hp)⟩,
        hp⟩
    choose f hf using hex
    refine ⟨⟨K₁, ⟨f,
      fun _ _ h ↦ Subtype.ext (Prod.mk.inj (hM2 _ (hf _) _ (hf _) (congrArg Subtype.val h))).1⟩⟩,
      mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
        (card_image_of_injOn fun _ h₁ _ h₂ h ↦ hM1 _ h₁ _ h₂ h).trans
        (mem_powersetCard.mp hMc).2⟩, mem_univ _⟩, ?_⟩
    ext ⟨a, b⟩; simp only [imgOf, mem_image, mem_univ, true_and]
    exact ⟨fun ⟨u, hu⟩ ↦ (Prod.mk.inj hu).1 ▸ (Prod.mk.inj hu).2 ▸ hf u,
      fun hp ↦ ⟨⟨a, mem_image_of_mem Prod.fst hp⟩, Prod.ext rfl
        (Prod.mk.inj (hM1 _ (hf ⟨a, mem_image_of_mem Prod.fst hp⟩) _ hp rfl)).2⟩⟩

private lemma choose_disjoint_matching_eq {s h' m : ℕ} (hh' : h' ≤ s) (hm1 : m ≤ h')
    (hm2 : m ≤ s - h') : Nat.choose s m * Nat.choose (s - m) m * Nat.choose (s - 2 * m) (h' - m) =
      Nat.choose s h' * Nat.choose h' m * Nat.choose (s - h') m := by
  refine Nat.eq_of_mul_eq_mul_right (by positivity :
      0 < m.factorial * m.factorial * (h' - m).factorial * (s - h' - m).factorial) ?_
  have c1 := Nat.choose_mul_factorial_mul_factorial (show m ≤ s by omega)
  have c2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ s - m by omega)
  rw [show s - m - m = s - 2 * m by omega] at c2
  have c3 := Nat.choose_mul_factorial_mul_factorial (show h' - m ≤ s - 2 * m by omega)
  rw [show s - 2 * m - (h' - m) = s - h' - m by omega] at c3
  have d1 := Nat.choose_mul_factorial_mul_factorial hh'
  have d2 := Nat.choose_mul_factorial_mul_factorial hm1; have d3 :=
    Nat.choose_mul_factorial_mul_factorial hm2
  calc _ = (s.choose m * m.factorial) * ((s - m).choose m * m.factorial *
            ((s - 2 * m).choose (h' - m) * (h' - m).factorial * (s - h' - m).factorial)) := by ring
    _ = s.factorial := by rw [c3, c2, c1]
    _ = (s.choose h' * (h'.choose m * m.factorial * (h' - m).factorial)) *
          ((s - h').choose m * m.factorial * (s - h' - m).factorial) := by rw [d3, d2, d1]
    _ = _ := by ring

private lemma sum_matching_FG_val {n s : ℕ} (hn : 0 < n) (hsn : s ≤ n) (Z : ℕ → ℝ)
    {M : Finset (Fin s × Fin s)} (hMi : IsPartialMatching M)
    (hdisj : Disjoint (M.image Prod.fst) (M.image Prod.snd)) :
    (∑ FG ∈ (univ : Finset (Finset (Fin s) × Finset (Fin s))).filter
        (fun FG ↦ M ⊆ (FG.1 \ FG.2) ×ˢ (FG.2 \ FG.1)),
      (-1 : ℝ) ^ (FG.1.card + FG.2.card + M.card) *
        (((n - (FG.1 ∪ FG.2).card).factorial : ℝ) / ((n - s).factorial : ℝ)) *
        (n : ℝ) ^ ((FG.1 ∪ FG.2).card - (FG.1 ∩ FG.2).card - 2 * M.card) *
        Z ((FG.1 ∩ FG.2).card + M.card)) =
    ∑ h ∈ range (s - 2 * M.card + 1), ∑ f ∈ range (s - 2 * M.card - h + 1),
      (Nat.choose (s - 2 * M.card) h : ℝ) * (Nat.choose (s - 2 * M.card - h) f : ℝ) *
        (2 : ℝ) ^ (s - 2 * M.card - h - f) * ((-1 : ℝ) ^ (s - (h + M.card) + f) *
          (((n - s + f).factorial : ℝ) / (((n - s).factorial : ℝ) * (n : ℝ) ^ (M.card + f))) *
          (n : ℝ) ^ (s - (h + M.card)) * Z (h + M.card)) := by
  classical
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let K₁ := M.image Prod.fst; let K₂ := M.image Prod.snd; let U₀ := (K₁ ∪ K₂)ᶜ
  have hK1c : K₁.card = M.card := card_image_of_injOn fun _ ha _ hb h ↦ hMi.1 _ ha _ hb h
  have hK2c : K₂.card = M.card := card_image_of_injOn fun _ ha _ hb h ↦ hMi.2 _ ha _ hb h
  have hU0c : U₀.card = s - 2 * M.card := by
    rw [card_compl, Fintype.card_fin, card_union_of_disjoint hdisj, hK1c, hK2c, two_mul]
  have h2m_le : 2 * M.card ≤ s := by
    have hc : (K₁ ∪ K₂).card ≤ s := by simpa using card_le_univ (K₁ ∪ K₂)
    rw [card_union_of_disjoint hdisj, hK1c, hK2c] at hc; omega
  let w (h f : ℕ) : ℝ := (-1 : ℝ) ^ (s - (h + M.card) + f) *
    (((n - s + f).factorial : ℝ) / (((n - s).factorial : ℝ) * (n : ℝ) ^ (M.card + f))) *
    (n : ℝ) ^ (s - (h + M.card)) * Z (h + M.card)
  rw [← hU0c, ← sum_powerset_pair_card U₀ w, ← sum_product']; symm
  refine sum_bij' (fun p _ ↦ (K₁ ∪ p.1, K₂ ∪ p.2)) (fun FG _ ↦ (FG.1 ∩ U₀, FG.2 ∩ U₀))
    (fun ⟨F₀, G₀⟩ hp ↦ ?_) (fun _ _ ↦ mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩) (fun ⟨F₀, G₀⟩ hp ↦ ?_) (fun ⟨F, G⟩ hFG ↦ ?_) (fun ⟨F₀,
        G₀⟩ hp ↦ ?_)
  · rcases mem_product.mp hp with ⟨hF0, hG0⟩; refine mem_filter.mpr ⟨mem_univ _, fun ⟨a,
    b⟩ hab ↦ ?_⟩
    have ha : a ∈ K₁ := mem_image_of_mem Prod.fst hab; have hb : b ∈ K₂ :=
      mem_image_of_mem Prod.snd hab
    exact mem_product.mpr
      ⟨mem_sdiff.mpr ⟨mem_union_left _ ha, fun h ↦ (mem_union.mp h).elim (disjoint_left.mp hdisj ha)
        (fun hm ↦ mem_compl.mp (mem_powerset.mp hG0 hm) (mem_union_left _ ha))⟩,
       mem_sdiff.mpr ⟨mem_union_left _ hb,
         fun h ↦ (mem_union.mp h).elim (disjoint_right.mp hdisj hb)
        (fun hm ↦ mem_compl.mp (mem_powerset.mp hF0 hm) (mem_union_right _ hb))⟩⟩
  · rcases mem_product.mp hp with ⟨hF0, hG0⟩
    refine Prod.ext ?_ ?_
    · ext x; have h : x ∈ F₀ → x ∈ U₀ := fun hx ↦ mem_powerset.mp hF0 hx
      simp only [U₀, mem_inter, mem_union, mem_compl] at h ⊢; tauto
    · ext x; have h : x ∈ G₀ → x ∈ U₀ := fun hx ↦ mem_powerset.mp hG0 hx
      simp only [U₀, mem_inter, mem_union, mem_compl] at h ⊢; tauto
  · have hsub := (mem_filter.mp hFG).2
    have hK1F : K₁ ⊆ F \ G := fun _ hx ↦ by
      rcases mem_image.mp hx with ⟨p, hp, rfl⟩; exact (mem_product.mp (hsub hp)).1
    have hK2G : K₂ ⊆ G \ F := fun _ hx ↦ by
      rcases mem_image.mp hx with ⟨p, hp, rfl⟩; exact (mem_product.mp (hsub hp)).2
    refine Prod.ext ?_ ?_
    · ext x; have h1 : x ∈ K₁ → x ∈ F \ G := fun h ↦ hK1F h; have h2 : x ∈ K₂ → x ∈ G \ F :=
      fun h ↦ hK2G h
      simp only [U₀, mem_union, mem_inter, mem_compl, mem_sdiff] at h1 h2 ⊢; tauto
    · ext x; have h1 : x ∈ K₁ → x ∈ F \ G := fun h ↦ hK1F h; have h2 : x ∈ K₂ → x ∈ G \ F :=
      fun h ↦ hK2G h
      simp only [U₀, mem_union, mem_inter, mem_compl, mem_sdiff] at h1 h2 ⊢; tauto
  · rcases mem_product.mp hp with ⟨hF0, hG0⟩
    have hF0s := mem_powerset.mp hF0; have hG0s := mem_powerset.mp hG0
    have hint : (K₁ ∪ F₀) ∩ (K₂ ∪ G₀) = F₀ ∩ G₀ := by
      ext x; simp only [mem_inter, mem_union]
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, Or.inr h2⟩⟩
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact (disjoint_left.mp hdisj h1 h2).elim
      · exact (mem_compl.mp (hG0s h2) (mem_union_left _ h1)).elim
      · exact (mem_compl.mp (hF0s h1) (mem_union_right _ h2)).elim
      · exact ⟨h1, h2⟩
    have huni : (K₁ ∪ F₀) ∪ (K₂ ∪ G₀) = (U₀ \ (F₀ ∪ G₀))ᶜ := by
      ext x; simp only [U₀, mem_union, mem_compl, mem_sdiff]
      by_cases h1 : x ∈ K₁ <;> by_cases h2 : x ∈ K₂ <;> by_cases h3 : x ∈ F₀ <;> by_cases h4 : x ∈
        G₀ <;>
        simp [h1, h2, h3, h4]
    have hUc : ((K₁ ∪ F₀) ∪ (K₂ ∪ G₀)).card = s - (U₀ \ (F₀ ∪ G₀)).card := by rw [huni, card_compl,
      Fintype.card_fin]
    have hFGc := card_union_add_card_inter (K₁ ∪ F₀) (K₂ ∪ G₀); rw [hint, hUc] at hFGc
    have hhf : (F₀ ∩ G₀).card + (U₀ \ (F₀ ∪ G₀)).card ≤ s - 2 * M.card := by
      have hd : Disjoint (F₀ ∩ G₀) (U₀ \ (F₀ ∪ G₀)) := disjoint_left.mpr fun _ h1 h2 ↦
        (mem_sdiff.mp h2).2 (mem_union_left _ (mem_inter.mp h1).1)
      have hsub : (F₀ ∩ G₀) ∪ (U₀ \ (F₀ ∪ G₀)) ⊆ U₀ :=
        union_subset (inter_subset_left.trans hF0s) sdiff_subset
      have hc := card_le_card hsub; rw [card_union_of_disjoint hd, hU0c] at hc; omega
    have hpar : (-1 : ℝ) ^ ((K₁ ∪ F₀).card + (K₂ ∪ G₀).card + M.card) =
        (-1 : ℝ) ^ (s - ((F₀ ∩ G₀).card + M.card) + (U₀ \ (F₀ ∪ G₀)).card) :=
      neg_one_pow_eq_of_add_two_mul (k := (U₀ \ (F₀ ∪ G₀)).card) (l :=
        (F₀ ∩ G₀).card + M.card) (by omega)
    have hnp : (n : ℝ) ^ (((K₁ ∪ F₀) ∪ (K₂ ∪ G₀)).card - ((K₁ ∪ F₀) ∩ (K₂ ∪ G₀)).card - 2 *
      M.card) =
        (n : ℝ) ^ (s - ((F₀ ∩ G₀).card + M.card)) / (n : ℝ) ^ (M.card + (U₀ \ (F₀ ∪ G₀)).card) := by
      rw [eq_div_iff (pow_ne_zero _ hn0), ← pow_add]; congr 1; rw [hint, hUc]; omega
    have hns : n - ((K₁ ∪ F₀) ∪ (K₂ ∪ G₀)).card = n - s + (U₀ \ (F₀ ∪ G₀)).card :=
      by rw [hUc]; omega
    dsimp only [w]; rw [hpar, hnp, hint, hns]; ring

private lemma doubleTensorAvgPrefix_self_eq {n s : ℕ} (ξ : (Fin s → Fin n) → (Fin s → Fin n) → ℝ) :
    doubleTensorAvgPrefix (le_refl s) ξ = ξ := by
  funext a b; rw [doubleTensorAvgPrefix_apply]; simp only [Nat.sub_self, mul_zero, pow_zero,
    div_one, one_mul]
  have hfilt (y : Fin s → Fin n) : univ.filter (ExtendsPrefix (le_refl s) y) = {y} := by
    ext j; simp [extendsPrefix_iff, funext_iff]
  rw [hfilt a, hfilt b, sum_singleton, sum_singleton]

/-- One-step recursion `(e9.16)` expressing `Z_s(π)` in terms of `R_s(π)` and lower-order
`Z_h(π)` (`0 ≤ h < s`) with the exact inclusion-exclusion weights `muWeight n h s`. -/
theorem permZStat_oneStep {n s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n)
    {ξ : (Fin s → Fin n) → (Fin s → Fin n) → ℝ}
    (hA5 : IsDoubleTensorA5 ξ) (hA6 : IsDoubleTensorA6 ξ) (π : Equiv.Perm (Fin n)) :
    permZStat ξ π = permWStatTerm (doubleTensorHoeffdingOp ξ) π +
      ∑ h ∈ range s,
        if hhs : h ≤ s then muWeight n h s * (n : ℝ) ^ (s - h) * (-1 : ℝ) ^ (s - h - 1) *
          permZStat (doubleTensorAvgPrefix hhs ξ) π else 0 := by
  classical
  have hn : 0 < n := lt_of_lt_of_le (by omega) hsn
  let Z (k : ℕ) : ℝ := if hk : k ≤ s then permZStat (doubleTensorAvgPrefix hk ξ) π else 0
  let AllM : Finset (Finset (Fin s × Fin s)) :=
    univ.filter fun M ↦ IsPartialMatching M ∧ Disjoint (M.image Prod.fst) (M.image Prod.snd)
  let wTerm (m h f : ℕ) : ℝ := (-1 : ℝ) ^ (s - (h + m) + f) *
    (((n - s + f).factorial : ℝ) / (((n - s).factorial : ℝ) * (n : ℝ) ^ (m + f))) *
    (n : ℝ) ^ (s - (h + m)) * Z (h + m)
  let innerM (m : ℕ) : ℝ := ∑ h ∈ range (s - 2 * m + 1), ∑ f ∈ range (s - 2 * m - h + 1),
    (Nat.choose (s - 2 * m) h : ℝ) * (Nat.choose (s - 2 * m - h) f : ℝ) * (2 : ℝ) ^ (s - 2 *
      m - h - f) * wTerm m h f
  have hW_expand : permWStatTerm (doubleTensorHoeffdingOp ξ) π = ∑ M ∈ AllM, innerM M.card := by
    rw [permWStatTerm_def]; simp_rw [doubleTensorHoeffdingOp_apply]
    rw [sum_comm]; simp_rw [sum_comm (s := injTupleSet n s), ← mul_sum]; rw [← sum_product',
      univ_product_univ]
    have hinner (FG : Finset (Fin s) × Finset (Fin s)) :
        ((-1 : ℝ) ^ (FG.1.card + FG.2.card) * ∑ i ∈ injTupleSet n s,
          doubleTensorAvgOp FG.1 FG.2 ξ (restrictSubset FG.1 i) (restrictSubset FG.2 (π ∘ i))) =
        ∑ M ∈ AllM,
          if M ⊆ (FG.1 \ FG.2) ×ˢ (FG.2 \ FG.1) then (-1 : ℝ) ^ (FG.1.card + FG.2.card + M.card) *
            (((n - (FG.1 ∪ FG.2).card).factorial : ℝ) / ((n - s).factorial : ℝ)) *
            (n : ℝ) ^ ((FG.1 ∪ FG.2).card - (FG.1 ∩ FG.2).card - 2 * M.card) *
            Z ((FG.1 ∩ FG.2).card + M.card) else 0 := by
      rw [sum_inj_avgOp_eq hn hsn hA5 hA6 π, ← mul_assoc, mul_sum, ← sum_filter]
      refine sum_congr (Finset.ext fun M ↦ ?_) fun M hM ↦ ?_
      · simp only [AllM, mem_filter, mem_powerset, mem_univ, true_and]
        refine ⟨fun ⟨hsub, hMi⟩ ↦ ⟨⟨hMi, disjoint_left.mpr fun x h1 h2 ↦ by
          rcases mem_image.mp h1 with ⟨p, hp, rfl⟩; rcases mem_image.mp h2 with ⟨q, hq, hEq⟩
          exact (mem_sdiff.mp (mem_product.mp (hsub hp)).1).2
            (hEq ▸ (mem_sdiff.mp (mem_product.mp (hsub hq)).2).1)⟩, hsub⟩, fun ⟨⟨hMi, _⟩,
              hsub⟩ ↦ ⟨hsub, hMi⟩⟩
      · rcases mem_filter.mp hM with ⟨hMAll, hMsub⟩
        have h2m := card_inter_add_two_mul_matching_le hMsub (mem_filter.mp hMAll).2.1
        have hU_le : (FG.1 ∪ FG.2).card ≤ s := by simpa using card_le_univ (FG.1 ∪ FG.2)
        have hts : (FG.1 ∩ FG.2).card + M.card ≤ s := by omega
        dsimp only [Z]; rw [dite_eq_left hts, dite_eq_left hts, pow_add]; ring
    simp_rw [hinner]; rw [sum_comm]; simp_rw [← sum_filter]
    exact sum_congr rfl fun M hM ↦
      sum_matching_FG_val hn hsn Z (mem_filter.mp hM).2.1 (mem_filter.mp hM).2.2
  have hmapsM : ∀ M ∈ AllM, M.card ∈ range (s + 1) := fun M hM ↦ by
    have hc : (M.image Prod.fst).card ≤ s := by simpa using card_le_univ (M.image Prod.fst)
    rw [card_image_of_injOn fun _ ha _ hb h ↦ (mem_filter.mp hM).2.1.1 _ ha _ hb h] at hc
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to hmapsM] at hW_expand
  have hfibM (m : ℕ) : (AllM.filter fun M ↦
    M.card = m).card = s.choose m * (s - m).choose m * m.factorial := by
    rw [← card_disjoint_matchings s m]; congr 1; ext M
    simp only [AllM, mem_filter, mem_powersetCard, mem_univ, true_and, subset_univ]; tauto
  let Fterm (m h' : ℕ) : ℝ := (s.choose h' : ℝ) * (h'.choose m : ℝ) * ((s - h').choose m : ℝ) *
    (m.factorial : ℝ) * ∑ f ∈ range (s - h' - m + 1),
      ((s - h' - m).choose f : ℝ) * (2 : ℝ) ^ (s - h' - m - f) * wTerm m (h' - m) f
  have hQ_eq : permWStatTerm (doubleTensorHoeffdingOp ξ) π =
      ∑ h' ∈ range (s + 1), muWeight n h' s * (n : ℝ) ^ (s - h') * (-1 : ℝ) ^ (s - h') * Z h' := by
    have h1 : permWStatTerm (doubleTensorHoeffdingOp ξ) π = ∑ m ∈ range (s + 1),
      ∑ h' ∈ range (s + 1),
        if m ≤ h' ∧ h' + m ≤ s then Fterm m h' else 0 := by
      rw [hW_expand]; refine sum_congr rfl fun m _ ↦ ?_
      rw [sum_congr rfl fun M hM ↦ by rw [(mem_filter.mp hM).2], sum_const, nsmul_eq_mul,
        hfibM]; push_cast
      by_cases h2m : 2 * m ≤ s
      · rw [mul_sum, ← sum_filter]
        refine sum_bij (fun h _ ↦ h + m) (fun h hh ↦ mem_filter.mpr
          ⟨mem_range.mpr (by have := mem_range.mp hh; omega), by have := mem_range.mp hh; omega⟩)
          (fun _ _ _ _ hEq ↦ by omega) (fun h' hh' ↦ ⟨h' - m, mem_range.mpr (by
            rcases mem_filter.mp hh' with ⟨_, h1', h2'⟩; omega),
              by rcases mem_filter.mp hh' with ⟨_, h1', _⟩; omega⟩)
          (fun h hh ↦ ?_)
        have hh_le := Nat.lt_succ_iff.mp (mem_range.mp hh)
        have hch_nat : s.choose m * (s - m).choose m * (s - 2 * m).choose h =
            s.choose (h + m) * (h + m).choose m * (s - (h + m)).choose m := by
          simpa [Nat.add_sub_cancel] using choose_disjoint_matching_eq (s := s) (h' := h + m) (m :=
            m)
            (by omega) (by omega) (by omega)
        have hch : (s.choose m : ℝ) * ((s - m).choose m : ℝ) * ((s - 2 * m).choose h : ℝ) =
            (s.choose (h + m) : ℝ) * ((h + m).choose m : ℝ) * ((s - (h + m)).choose m : ℝ) :=
              by exact_mod_cast hch_nat
        dsimp only [Fterm]; rw [Nat.add_sub_cancel, show s - (h + m) - m = s - 2 * m - h by omega]
        simp_rw [mul_sum]; refine sum_congr rfl fun f _ ↦ ?_
        calc _ = ((s.choose m : ℝ) * ((s - m).choose m : ℝ) * ((s - 2 * m).choose h : ℝ)) *
          (m.factorial : ℝ) *
                ((s - 2 * m - h).choose f : ℝ) * (2 : ℝ) ^ (s - 2 * m - h - f) * wTerm m h f :=
                  by ring
          _ = _ := by rw [hch]; ring
      · rw [Nat.choose_eq_zero_of_lt (show s - m < m by omega)]; simp only [Nat.cast_zero,
        mul_zero, zero_mul]
        exact (sum_eq_zero fun h' _ ↦ by rw [ite_eq_right (by omega)]).symm
    rw [h1, sum_comm]; refine sum_congr rfl fun h' hh' ↦ ?_
    have hh'_le := Nat.lt_succ_iff.mp (mem_range.mp hh')
    rw [← sum_filter,
      show (range (s + 1)).filter (fun m ↦ m ≤ h' ∧ h' + m ≤ s) = range (min h' (s - h') + 1) by
        ext m; simp only [mem_filter, mem_range]; omega, muWeight_def, mul_sum, sum_mul, sum_mul,
          sum_mul]
    refine sum_congr rfl fun m hm ↦ ?_; have hm_le := Nat.lt_succ_iff.mp (mem_range.mp hm)
    dsimp only [Fterm]; simp_rw [mul_sum, sum_mul]; refine sum_congr rfl fun f _ ↦ ?_
    dsimp only [wTerm]; rw [show h' - m + m = h' by omega, pow_add]; ring
  rw [hQ_eq, sum_range_succ, show Z s = permZStat ξ π by
      dsimp only [Z]; rw [dite_eq_left (le_refl s), doubleTensorAvgPrefix_self_eq],
    show muWeight n s s = 1 by simp [muWeight, Nat.factorial_ne_zero]]
  simp only [Nat.sub_self, pow_zero, one_mul, mul_one]
  have hflip : (∑ h ∈ range s, muWeight n h s * (n : ℝ) ^ (s - h) * (-1 : ℝ) ^ (s - h) * Z h) =
      - ∑ h ∈ range s,
        if hhs : h ≤ s then muWeight n h s * (n : ℝ) ^ (s - h) * (-1 : ℝ) ^ (s - h - 1) *
        permZStat (doubleTensorAvgPrefix hhs ξ) π else 0 := by
    rw [← sum_neg_distrib]; refine sum_congr rfl fun h hh ↦ ?_; have hlt := mem_range.mp hh
    have hpow : (-1 : ℝ) ^ (s - h) = -(-1 : ℝ) ^ (s - h - 1) := by
      conv_lhs => rw [show s - h = (s - h - 1) + 1 by omega, pow_succ]; ring
    simp only [Z, dite_eq_left (le_of_lt hlt), hpow]; ring
  rw [hflip]; ring

private lemma doubleTensorAvgPrefix_trans {n q p r : ℕ} (hqp : q ≤ p) (hpr : p ≤ r)
    (ζ : (Fin r → Fin n) → (Fin r → Fin n) → ℝ) :
    doubleTensorAvgPrefix hqp (doubleTensorAvgPrefix hpr ζ) =
      doubleTensorAvgPrefix (hqp.trans hpr) ζ := by
  have hpart (y : Fin q → Fin n) (g : (Fin r → Fin n) → ℝ) :
      (∑ j₁ ∈ univ.filter (ExtendsPrefix hqp y), ∑ j₂ ∈ univ.filter (ExtendsPrefix hpr j₁), g j₂) =
      ∑ j₂ ∈ univ.filter (ExtendsPrefix (hqp.trans hpr) y), g j₂ := by
    rw [← sum_biUnion]
    · congr 1; ext j₂; simp only [mem_biUnion, mem_filter, mem_univ, true_and, extendsPrefix_iff]
      exact ⟨fun ⟨_, h1, h2⟩ k ↦ by simpa [h1 k] using h2 (Fin.castLE hqp k),
        fun h ↦ ⟨fun k ↦ j₂ (Fin.castLE hpr k), fun k ↦ by simpa using h k, fun _ ↦ rfl⟩⟩
    · intro _ _ _ _ hne; exact disjoint_left.mpr fun _ h1 h2 ↦ hne (funext fun k ↦
        ((mem_filter.mp h1).2 k).symm.trans ((mem_filter.mp h2).2 k))
  funext a b; simp only [doubleTensorAvgPrefix_apply]; simp_rw [← mul_sum]
  rw [show (∑ i ∈ univ.filter (ExtendsPrefix hqp a), ∑ i₁ ∈ univ.filter (ExtendsPrefix hqp b),
          ∑ j ∈ univ.filter (ExtendsPrefix hpr i), ∑ q₂ ∈ univ.filter (ExtendsPrefix hpr i₁),
            ζ j q₂) =
      ∑ j ∈ univ.filter (ExtendsPrefix (hqp.trans hpr) a),
        ∑ q₂ ∈ univ.filter (ExtendsPrefix (hqp.trans hpr) b), ζ j q₂ from
      ((sum_congr rfl fun _ _ ↦ sum_comm).trans (hpart a _)).trans (sum_congr rfl fun j _ ↦
        hpart b (ζ j)),
    ← mul_assoc]
  congr 1; rw [one_div_mul_one_div, ← pow_add]; congr 2; omega

/-- Proposition `p9.4` (`(e9.12)`): exact Hoeffding decomposition of `Z(π)` into order-`s`
`W`-statistics `R_s(π)` (`1 ≤ s ≤ r`) plus the constant `s = 0` average term, using `decompWeight`.
-/
theorem permZStat_eq_sum_decompWeight_mul_permWStatTerm {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n)
    {ζ : (Fin r → Fin n) → (Fin r → Fin n) → ℝ}
    (hA5 : IsDoubleTensorA5 ζ) (hA6 : IsDoubleTensorA6 ζ) (π : Equiv.Perm (Fin n)) :
    permZStat ζ π =
      (∑ s ∈ Icc 1 r, if hsr : s ≤ r then (n : ℝ) ^ (r - s) * decompWeight n s r *
          permWStatTerm (doubleTensorHoeffdingOp (doubleTensorAvgPrefix hsr ζ)) π else 0) +
      (n : ℝ) ^ r * decompWeight n 0 r *
        doubleTensorAvgPrefix (Nat.zero_le r) ζ Fin.elim0 Fin.elim0 := by
  let wTerm (s : ℕ) : ℝ := if hs : s ≤ r then (n : ℝ) ^ (r - s) * decompWeight n s r *
    permWStatTerm (doubleTensorHoeffdingOp (doubleTensorAvgPrefix hs ζ)) π else 0
  let tailTerm (m q : ℕ) : ℝ := if hq : q ≤ r then (-1 : ℝ) ^ (r - q - 1) * (n : ℝ) ^ (r - q) *
    tailWeightSum n q m r * permZStat (doubleTensorAvgPrefix hq ζ) π else 0
  have hind : ∀ k : ℕ, k < r → permZStat ζ π = (∑ s ∈ Icc (r - k) r, wTerm s) +
      ∑ q ∈ range (r - k), tailTerm (r - k) q := by
    intro k; induction k with
    | zero =>
      intro _; simp only [Nat.sub_zero, Icc_self, sum_singleton, wTerm, dite_eq_left (le_refl r),
        decompWeight_self, doubleTensorAvgPrefix_self_eq, mul_one]
      rw [Nat.sub_self, pow_zero, one_mul, permZStat_oneStep hr1 hrn hA5 hA6 π]; congr 1
      refine sum_congr rfl fun q hq ↦ ?_; have hqr := mem_range.mp hq
      simp only [tailTerm, dite_eq_left (le_of_lt hqr), tailWeightSum_self_right hqr]; ring
    | succ k ih =>
      intro hk; have ih' := ih (by omega); set p := r - (k + 1)
      have hp1 : 1 ≤ p := by omega
      have hpr : p < r := by omega
      rw [show r - k = p + 1 by omega] at ih'; rw [ih']
      rw [show Icc p r = insert p (Icc (p + 1) r) by ext x; simp only [mem_Icc, mem_insert]; omega,
        sum_insert (by simp), sum_range_succ]
      have hstep := permZStat_oneStep hp1 ((le_of_lt hpr).trans hrn)
        (isDoubleTensorA5_doubleTensorAvgPrefix (le_of_lt hpr) hA5)
        (isDoubleTensorA6_doubleTensorAvgPrefix (le_of_lt hpr) hA6) π
      have hw_p : (-1 : ℝ) ^ (r - p - 1) * (n : ℝ) ^ (r - p) * tailWeightSum n p (p + 1) r =
          (n : ℝ) ^ (r - p) * decompWeight n p r := by
        rw [decompWeight_eq_tailWeightSum hpr, neg_one_pow_eq_of_add_two_mul (k := 0) (l := 1)
          (show r - p + 1 + 2 * 0 = r - p - 1 + 2 * 1 by omega)]; ring
      have htail : (∑ q ∈ range p,
        tailTerm (p + 1) q) + (-1 : ℝ) ^ (r - p - 1) * (n : ℝ) ^ (r - p) *
            tailWeightSum n p (p + 1) r * (∑ q ∈ range p, if hqp : q ≤ p then muWeight n q p *
                (n : ℝ) ^ (p - q) * (-1 : ℝ) ^ (p - q - 1) *
                permZStat (doubleTensorAvgPrefix hqp (doubleTensorAvgPrefix (le_of_lt hpr) ζ)) π
              else 0) = ∑ q ∈ range p, tailTerm p q := by
        rw [mul_sum,
          ← sum_add_distrib]; refine sum_congr rfl fun q hq ↦ ?_; have hq_lt := mem_range.mp hq
        simp only [tailTerm, dite_eq_left (le_of_lt hq_lt), dite_eq_left (by omega : q ≤ r),
          doubleTensorAvgPrefix_trans, tailWeightSum_rec hq_lt hpr]
        have hpow : (-1 : ℝ) ^ (r - p - 1) * (-1 : ℝ) ^ (p - q - 1) = -(-1 : ℝ) ^ (r - q - 1) := by
          rw [← pow_add, show (r - p - 1) + (p - q - 1) = (r - q - 1) - 1 by omega]
          conv_rhs => rw [show r - q - 1 = (r - q - 1 - 1) + 1 by omega, pow_succ]; ring
        have hnpow : (n : ℝ) ^ (r - p) * (n : ℝ) ^ (p - q) = (n : ℝ) ^ (r - q) := by
          rw [← pow_add]; congr 1; omega
        calc _ = (-1 : ℝ) ^ (r - q - 1) * (n : ℝ) ^ (r - q) * tailWeightSum n q (p + 1) r *
              permZStat (doubleTensorAvgPrefix _ ζ) π +
                ((-1 : ℝ) ^ (r - p - 1) * (-1 : ℝ) ^ (p - q - 1)) *
              ((n : ℝ) ^ (r - p) * (n : ℝ) ^ (p - q)) * (tailWeightSum n p (p +
                1) r * muWeight n q p) *
              permZStat (doubleTensorAvgPrefix _ ζ) π := by ring
          _ = _ := by rw [hpow, hnpow]; ring
      have htp : tailTerm (p + 1) p = wTerm p + (-1 : ℝ) ^ (r - p - 1) * (n : ℝ) ^ (r - p) *
          tailWeightSum n p (p + 1) r * (∑ q ∈ range p,
            if hqp : q ≤ p then muWeight n q p * (n : ℝ) ^ (p - q) *
            (-1 : ℝ) ^ (p - q - 1) *
              permZStat (doubleTensorAvgPrefix hqp (doubleTensorAvgPrefix (le_of_lt hpr) ζ)) π else
                0) := by
        dsimp only [tailTerm, wTerm]; rw [dite_eq_left (le_of_lt hpr), dite_eq_left (le_of_lt hpr),
          hstep, mul_add, hw_p]
      rw [htp]; linarith
  have h1 := hind (r - 1) (by omega)
  rw [show r - (r - 1) = 1 by omega, range_one, sum_singleton] at h1; rw [h1]; congr 1
  simp only [tailTerm, dite_eq_left (Nat.zero_le r), decompWeight_eq_tailWeightSum hr1,
    Nat.sub_zero]
  have hZ0 : permZStat (doubleTensorAvgPrefix (Nat.zero_le r) ζ) π =
      doubleTensorAvgPrefix (Nat.zero_le r) ζ Fin.elim0 Fin.elim0 := by
    rw [permZStat_def, show (univ : Finset (Fin 0 → Fin n)) = {Fin.elim0} by ext; simp [funext_iff],
      sum_singleton]; congr 1; funext x; exact x.elim0
  rw [neg_one_pow_eq_of_add_two_mul (k := 1) (l :=
    0) (show r - 1 + 2 * 1 = r + 1 + 2 * 0 by omega), hZ0]; ring

private noncomputable def offDiagProdTensor (n : ℕ) : (Fin 2 → Fin n) → (Fin 2 → Fin n) → ℝ :=
  fun i p ↦ offDiagConstTensor (1 : ℝ) i * offDiagConstTensor (1 : ℝ) p
private lemma isDoubleTensorA5_offDiagProdTensor (n : ℕ) : IsDoubleTensorA5 (offDiagProdTensor n) :=
  fun i p τ₁ τ₂ ↦
    by dsimp only [offDiagProdTensor]; rw [isSymmetricTensor_offDiagConstTensor 1 i τ₁,
    isSymmetricTensor_offDiagConstTensor 1 p τ₂]
private lemma isDoubleTensorA6_offDiagProdTensor (n : ℕ) : IsDoubleTensorA6 (offDiagProdTensor n) :=
  fun i p h ↦ by rcases h with hi | hp <;> simp [offDiagProdTensor,
    offDiagConstTensor_apply_of_not_injective, *]

/-- Concrete refutation showing that verbatim Proposition `p9.4` (`(e9.12)`) with the paper's
`(e9.7)` weights (`paperDecompWeight`) fails for every `n ≥ 2` at `r = 2` on `offDiagProdTensor`,
with strictly positive discrepancy `2 * (n - 1)^2 / n > 0`. -/
theorem counterexample_paper_p94 {n : ℕ} (hn2 : 2 ≤ n) :
    ∃ (ζ : (Fin 2 → Fin n) → (Fin 2 → Fin n) → ℝ) (π : Equiv.Perm (Fin n)),
      IsDoubleTensorA5 ζ ∧ IsDoubleTensorA6 ζ ∧ permZStat ζ π ≠
        (∑ s ∈ Icc 1 2, if hsr : s ≤ 2 then (n : ℝ) ^ (2 - s) * paperDecompWeight n s 2 *
            permWStatTerm (doubleTensorHoeffdingOp (doubleTensorAvgPrefix hsr ζ)) π else 0) +
        (n : ℝ) ^ 2 * paperDecompWeight n 0 2 *
          doubleTensorAvgPrefix (Nat.zero_le 2) ζ Fin.elim0 Fin.elim0 := by
  classical
  let ζ := offDiagProdTensor n
  have hA5 : IsDoubleTensorA5 ζ := isDoubleTensorA5_offDiagProdTensor n
  have hA6 : IsDoubleTensorA6 ζ := isDoubleTensorA6_offDiagProdTensor n
  refine ⟨ζ, 1, hA5, hA6, ?_⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [permZStat_eq_sum_decompWeight_mul_permWStatTerm (by omega : 1 ≤ 2) hn2 hA5 hA6 1]
  have hrow (x : Fin 1 → Fin n) :
      (∑ j ∈ univ.filter (ExtendsPrefix (by omega : 1 ≤ 2) x),
        offDiagConstTensor (1 : ℝ) j) = (n : ℝ) - 1 := by
    have hbij : (∑ j ∈ univ.filter (ExtendsPrefix (by omega : 1 ≤ 2) x),
      offDiagConstTensor (1 : ℝ) j) =
        ∑ y : Fin n, if y = x 0 then (0 : ℝ) else 1 := by
      refine (sum_bij (fun y _ ↦ ![x 0, y]) (fun _ _ ↦ mem_filter.mpr ⟨mem_univ _,
        fun r ↦ by fin_cases r; rfl⟩)
        (fun _ _ _ _ h ↦ congrFun h 1) (fun j hj ↦ ⟨j 1, mem_univ _, funext fun k ↦ by
          fin_cases k
          · exact ((mem_filter.mp hj).2 0).symm
          · rfl⟩) (fun y _ ↦ ?_)).symm
      by_cases h1 : y = x 0
      · rw [ite_eq_left h1, offDiagConstTensor_apply_of_not_injective 1 fun hi ↦
          by have := hi (show (![x 0, y] : Fin 2 → Fin n) 1 = ![x 0, y] 0 from h1); omega]
      · rw [ite_eq_right h1, offDiagConstTensor_apply_of_injective 1 fun a b hab ↦ by
          fin_cases a <;> fin_cases b <;> first | rfl | exact absurd (by simp_all) h1]
    rw [hbij, show (∑ y : Fin n, if y = x 0 then (0 : ℝ) else 1) = ∑ y : Fin n,
      ((1 : ℝ) - if y = x 0 then 1 else 0)
      from sum_congr rfl fun _ _ ↦ by split_ifs <;> ring, sum_sub_distrib, sum_ite_eq']; simp
  have hconst : ∀ a b : Fin 1 → Fin n,
      doubleTensorAvgPrefix (by omega : 1 ≤ 2) ζ a b = (((n : ℝ) - 1) / n) ^ 2 := fun a b ↦ by
    rw [doubleTensorAvgPrefix_apply]; dsimp only [ζ, offDiagProdTensor]
    simp_rw [← mul_sum, ← sum_mul, hrow]; field_simp [hn0]
  have hzeta0 : doubleTensorAvgPrefix (Nat.zero_le 2) ζ Fin.elim0 Fin.elim0 =
    (((n : ℝ) - 1) / n) ^ 2 := by
    rw [← doubleTensorAvgPrefix_trans (Nat.zero_le 1) (by omega : 1 ≤ 2) ζ,
      doubleTensorAvgPrefix_apply]
    simp_rw [hconst, sum_const, nsmul_eq_mul]
    rw [show univ.filter (ExtendsPrefix (Nat.zero_le 1) (Fin.elim0 : Fin 0 → Fin n)) = univ by
      ext; simp [extendsPrefix_iff]]
    simp only [card_univ, Fintype.card_fun, Fintype.card_fin, pow_one]; field_simp [hn0]
  have hR1_zero : permWStatTerm (doubleTensorHoeffdingOp (doubleTensorAvgPrefix (by omega : 1 ≤
    2) ζ)) 1 = 0 := by
    have hH0 : doubleTensorHoeffdingOp (doubleTensorAvgPrefix (by omega : 1 ≤ 2) ζ) = 0 := by
      funext i p; rw [doubleTensorHoeffdingOp_apply]
      have hce (U : Finset (Fin 1)) (x : ↥U → Fin n) : (univ.filter (ExtendsSubset x)).card =
        n ^ (1 - U.card) := by
        by_cases h0 : (0 : Fin 1) ∈ U
        · have hU : U = univ := by ext a; fin_cases a; simpa using h0
          subst hU; rw [show univ.filter (ExtendsSubset x) = {fun k ↦ x ⟨k, mem_univ k⟩} by
            ext; simp [extendsSubset_iff, funext_iff]]; simp
        · have hU : U = ∅ := by ext a; fin_cases a; simpa using h0
          subst hU; rw [show univ.filter (ExtendsSubset x) =
            univ by ext; simp [extendsSubset_iff]]; simp
      have havg (F G : Finset (Fin 1)) : doubleTensorAvgOp F G (doubleTensorAvgPrefix (by omega : 1
        ≤ 2) ζ)
          (restrictSubset F i) (restrictSubset G p) = (((n : ℝ) - 1) / n) ^ 2 := by
        simp only [doubleTensorAvgOp_apply, hconst, sum_const, nsmul_eq_mul, hce]
        have hF : F.card ≤ 1 := by simpa using card_le_univ F
        have hG : G.card ≤ 1 := by simpa using card_le_univ G
        push_cast; rw [show 2 * 1 - F.card - G.card = (1 - F.card) + (1 - G.card) by omega,
          pow_add]; field_simp [hn0]
      simp_rw [havg]; rw [show (univ : Finset (Finset (Fin 1))) = {∅, univ} by decide,
        sum_pair (by decide), sum_pair (by decide)]; simp
    simp [hH0]
  have hm0_eq (s : ℕ) : muWeight n 0 s = paperMuWeight n 0 s := by simp [muWeight, paperMuWeight]
  have hm01 : muWeight n 0 1 = 1 := by
    have hfn0 : (n.factorial : ℝ) = n * ((n - 1).factorial : ℝ) := by
      exact_mod_cast (match n, hn2 with | m + 1, _ => by simp [Nat.factorial_succ] :
        n.factorial = n * (n - 1).factorial)
    have hf1 : (((n - 1).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp [muWeight, sum_range_succ, show n - 1 + 1 = n by omega, hfn0]; field_simp [hn0, hf1]; ring
  have hdiff12 : muWeight n 1 2 - paperMuWeight n 1 2 = 2 / n := by
    have hf2 : (((n - 2).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp [muWeight, paperMuWeight, sum_range_succ]; field_simp [hn0, hf2]; ring
  have hcs02 : chainSet 0 2 = {[0, 2], [0, 1, 2]} := by
    rw [chainSet_of_lt (by decide : 0 < 2), show (Ioo 0 2).powerset = {∅, {1}} by decide]
    simp [image_insert, sort_singleton]
  have hdiff_w : decompWeight n 0 2 - paperDecompWeight n 0 2 = 2 / n := by
    rw [decompWeight_of_lt (by omega : 0 < 2), paperDecompWeight_of_lt (by omega : 0 < 2),
      hcs02, sum_pair (by decide), sum_pair (by decide)]
    simp only [List.length_cons, List.length_nil, chainMuProd_apply, chainProd_cons_cons,
      chainProd_singleton, ← hm0_eq, hm01]; linarith
  rw [show Icc 1 2 = {1, 2} by decide, sum_pair (by decide), sum_pair (by decide)]
  simp only [show (1 : ℕ) ≤ 2 by omega, le_refl, ↓reduceDIte, hR1_zero, mul_zero, zero_add,
    decompWeight_self, paperDecompWeight_self, hzeta0]
  intro hEq
  have h0 : (n : ℝ) ^ 2 * (decompWeight n 0 2 - paperDecompWeight n 0 2) *
    (((n : ℝ) - 1) / n) ^ 2 = 0 := by linarith
  rw [hdiff_w] at h0
  have hpos : (0 : ℝ) < (n : ℝ) ^ 2 * (2 / n) * (((n : ℝ) - 1) / n) ^ 2 := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have : (0 : ℝ) < (n : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn2]
    positivity
  linarith

/-- Non-vacuity witness for `permZStat_eq_sum_decompWeight_mul_permWStatTerm` (`r = 2, n = 4`)
and Lemma `l9.3` (`r = 2, n = 144`). -/
theorem exists_zToWDecomposition_witness :
    (∃ (ζ : (Fin 2 → Fin 4) → (Fin 2 → Fin 4) → ℝ) (π : Equiv.Perm (Fin 4)),
      ζ ≠ 0 ∧ IsDoubleTensorA5 ζ ∧ IsDoubleTensorA6 ζ ∧ permZStat ζ π ≠ 0 ∧ permZStat ζ π =
        (∑ s ∈ Icc 1 2, if hsr : s ≤ 2 then (4 : ℝ) ^ (2 - s) * decompWeight 4 s 2 *
            permWStatTerm (doubleTensorHoeffdingOp (doubleTensorAvgPrefix hsr ζ)) π else 0) +
        (4 : ℝ) ^ 2 * decompWeight 4 0 2 *
          doubleTensorAvgPrefix (Nat.zero_le 2) ζ Fin.elim0 Fin.elim0) ∧
    |decompWeight 144 0 2 - (Nat.choose 2 0 : ℝ)| ≤
      (2 : ℝ) ^ 3 * (18 : ℝ) ^ 2 * ((2 : ℕ).factorial : ℝ) / 144 := by
  let ζ := offDiagProdTensor 4
  have hA5 := isDoubleTensorA5_offDiagProdTensor 4; have hA6 := isDoubleTensorA6_offDiagProdTensor 4
  have hinj1 : Function.Injective (![0, 1] : Fin 2 → Fin 4) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
  refine ⟨⟨ζ, Equiv.swap 0 1, fun h0 ↦ by
      have h1 := congrFun (congrFun h0 (![0, 1] : Fin 2 → Fin 4)) (![0, 1] : Fin 2 → Fin 4)
      simp [ζ, offDiagProdTensor, hinj1] at h1, hA5, hA6, ?_,
    permZStat_eq_sum_decompWeight_mul_permWStatTerm (by omega : 1 ≤ 2) (by omega : 2 ≤ 4)
      hA5 hA6 (Equiv.swap 0 1)⟩,
    abs_decompWeight_sub_choose_le (by omega : 1 ≤ 2) (by norm_num : 6 ^ 2 *
      2 ^ 2 ≤ 144) (by omega : 0 ≤ 2)⟩
  rw [permZStat_def]
  exact ne_of_gt (sum_pos' (fun i _ ↦ mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
    ⟨![0, 1], mem_univ _, by simp [ζ, offDiagProdTensor, hinj1,
      (Equiv.swap (0 : Fin 4) 1).injective.comp hinj1]⟩)

end ZToWDecomposition

end Papers.arxiv_2205_00708
