module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser, "Tur\'an
   Inequalities for Infinite Product Generating Functions", arXiv:2207.09409,
   https://arxiv.org/abs/2207.09409, DOI: https://doi.org/10.1007/s11139-023-00763-9. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.MaxPartProduct
public import Papers.arxiv_2207_09409.AssocPoly
public import Papers.arxiv_2207_09409.Defs

/-!
# Lower Bounds, Strongly Dominated Upper Bounds, Universal Decompositions, and Counterexamples

Residue-class lower and upper bounds for the associated polynomials $P_n^{g_d}(x)$ over the class
$\mathbb{D}$ (`MemClassD`) and under strong domination (`HasStrongDomination`), together with
universal decomposition upper bounds for arbitrary $g \in \mathbb{D}$ and explicit counterexamples
showing that the printed upper bounds fail on `extremalClassDSeq ∈ MemClassD` without
`HasStrongDomination`, for Bernhard Heim and Markus Neuhauser, *Turán Inequalities for Infinite
Product Generating Functions* (`arXiv:2207.09409`).

## Main declarations

* Unconditional lower bounds for `MemClassD g`:
  `Papers.arxiv_2207_09409.lt_eval_assocPoly_of_mod_three_eq_zero`,
  `Papers.arxiv_2207_09409.lt_eval_assocPoly_of_mod_three_eq_one`,
  `Papers.arxiv_2207_09409.lt_eval_assocPoly_of_mod_three_eq_two`.
* Upper bounds under `HasStrongDomination g` (plus `psiSeq` and `sigmaSeq` corollaries):
  `Papers.arxiv_2207_09409.eval_assocPoly_le_maxPartProduct_mul_of_strong`,
  `Papers.arxiv_2207_09409.eval_assocPoly_le_of_mod_three_eq_zero_of_strong`,
  `Papers.arxiv_2207_09409.eval_assocPoly_le_of_mod_three_eq_one_of_strong`,
  `Papers.arxiv_2207_09409.eval_assocPoly_le_of_mod_three_eq_two_of_strong`,
  `Papers.arxiv_2207_09409.eval_assocPoly_le_improve_of_strong`.
* Universal upper bounds for arbitrary `MemClassD g`:
  `Papers.arxiv_2207_09409.eval_assocPoly_le_psiSeq_add_decomp`,
  `Papers.arxiv_2207_09409.eval_assocPoly_le_one_add_pow_half_mul_maxPartProduct`,
  `Papers.arxiv_2207_09409.eval_assocPoly_le_pow_half_mul_maxPartProduct`,
  `Papers.arxiv_2207_09409.eval_assocPoly_le_two_pow_mul_maxPartProduct`,
  `Papers.arxiv_2207_09409.eval_assocPoly_le_psiSeq_add_decomp_mod_two`,
  `Papers.arxiv_2207_09409.eval_assocPoly_le_improve_universal`.
* Concrete counterexamples on `extremalClassDSeq`:
  `Papers.arxiv_2207_09409.counterexample_mod_three_eq_zero_at_three`,
  `Papers.arxiv_2207_09409.counterexample_mod_three_eq_one_at_four`,
  `Papers.arxiv_2207_09409.counterexample_mod_three_eq_two_at_five`,
  `Papers.arxiv_2207_09409.counterexample_improve_at_eight_d_two`,
  `Papers.arxiv_2207_09409.counterexample_improve_at_eight_d_three`,
  `Papers.arxiv_2207_09409.counterexample_mod_three_eq_zero_at_three_forall_d`.

## Source correspondence

* `HN_Turan_19072022.tex` (`arXiv:2207.09409`):
  Section 4.1, Proposition 4.1 (`\label{prop:1}`, `lines 626-666`) and the refined $n \equiv 2
  \pmod{3}$ upper bound (`\label{improve}`, `lines 659-665`).

## Formalization Notes

See `README.md#formalization-notes`: the printed upper bounds of Proposition 4.1 and
`\label{improve}` fail for `extremalClassDSeq ∈ MemClassD` without `HasStrongDomination`; both
the strongly dominated exact bounds and sharp universal `MemClassD` replacements are proved here.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_09409

open Finset Combinatorics
open scoped BigOperators

/-! ### Helper lemmas on list products and Kostant sums -/

private lemma prod_map_nonneg {f : ℕ → ℝ} {M : List ℕ} (hf : ∀ m ∈ M, 0 ≤ f m) :
    0 ≤ (M.map f).prod := by
  induction M with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_nonneg (hf a List.mem_cons_self) (ih fun m hm ↦ hf m (List.mem_cons_of_mem a hm))

private lemma prod_map_le_prod_map {f₁ f₂ : ℕ → ℝ} {M : List ℕ}
    (hf : ∀ m ∈ M, 0 ≤ f₁ m ∧ f₁ m ≤ f₂ m) :
    (M.map f₁).prod ≤ (M.map f₂).prod := by
  induction M with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons]
    have ha := hf a List.mem_cons_self
    have hL : ∀ m ∈ L, 0 ≤ f₁ m ∧ f₁ m ≤ f₂ m :=
      fun m hm ↦ hf m (List.mem_cons_of_mem a hm)
    exact mul_le_mul ha.2 (ih hL) (prod_map_nonneg fun m hm ↦ (hL m hm).1) (ha.1.trans ha.2)

private lemma prod_map_natCast_pow (e : ℕ) (M : List ℕ) :
    (M.map fun m : ℕ ↦ (m : ℝ) ^ e).prod = ((M.prod : ℕ) : ℝ) ^ e := by
  induction M with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul, mul_pow, ih]

private lemma prod_map_mul (f₁ f₂ : ℕ → ℝ) (M : List ℕ) :
    (M.map fun m : ℕ ↦ f₁ m * f₂ m).prod = (M.map f₁).prod * (M.map f₂).prod := by
  induction M with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    ring

private lemma prod_map_psiSeq_div {d : ℕ} (hd : 1 ≤ d) {M : List ℕ}
    (hpos : ∀ m ∈ M, 1 ≤ m) :
    (M.map fun m : ℕ ↦ psiSeq d m / (m : ℝ)).prod = ((M.prod : ℕ) : ℝ) ^ (d - 1) := by
  rw [← prod_map_natCast_pow]
  congr 1
  refine List.map_congr_left fun m hm ↦ ?_
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hpos m hm; omega)
  rw [psiSeq_apply]
  conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
  exact mul_div_cancel_right₀ _ hm0

private lemma prod_pow_le_prod_map_div {g : ℕ → ℕ → ℝ} (hg : MemClassD g) {d : ℕ}
    (hd : 1 ≤ d) {M : List ℕ} (hpos : ∀ m ∈ M, 1 ≤ m) :
    ((M.prod : ℕ) : ℝ) ^ (d - 1) ≤ (M.map fun m : ℕ ↦ g d m / (m : ℝ)).prod := by
  rw [← prod_map_psiSeq_div hd hpos]
  refine prod_map_le_prod_map fun m hm ↦ ?_
  have hm1 : 1 ≤ m := hpos m hm
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  refine ⟨by rw [psiSeq_apply]; positivity, ?_⟩
  rw [psiSeq_apply]
  exact div_le_div_of_nonneg_right (hg.pow_le hd hm1) hm0.le

private lemma eval_assocPoly_le_add_of_comp_bound {f h₁ h₂ : ℕ → ℝ} {n : ℕ} {C x : ℝ}
    (hx : 0 ≤ x)
    (hcomp : ∀ k M, M ∈ posCompositionsOfLength k n →
      (M.map fun m : ℕ ↦ f m / (m : ℝ)).prod ≤
        (M.map fun m : ℕ ↦ h₁ m / (m : ℝ)).prod + C * (M.map fun m : ℕ ↦ h₂ m / (m : ℝ)).prod) :
    (assocPoly f n).eval x ≤ (assocPoly h₁ n).eval x + C * (assocPoly h₂ n).eval x := by
  rw [eval_assocPoly_eq_sum_posCompositionsOfLength f n x,
    eval_assocPoly_eq_sum_posCompositionsOfLength h₁ n x,
    eval_assocPoly_eq_sum_posCompositionsOfLength h₂ n x,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hinner :
      ∑ M ∈ posCompositionsOfLength k n, (M.map fun m : ℕ ↦ f m / (m : ℝ)).prod ≤
        (∑ M ∈ posCompositionsOfLength k n, (M.map fun m : ℕ ↦ h₁ m / (m : ℝ)).prod) +
          C * ∑ M ∈ posCompositionsOfLength k n, (M.map fun m : ℕ ↦ h₂ m / (m : ℝ)).prod := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun M hM ↦ hcomp k M hM
  have hfac : (0 : ℝ) ≤ 1 / (k.factorial : ℝ) := by positivity
  calc (1 / (k.factorial : ℝ)) *
          (∑ M ∈ posCompositionsOfLength k n, (M.map fun m : ℕ ↦ f m / (m : ℝ)).prod) * x ^ k
      ≤ (1 / (k.factorial : ℝ)) *
          ((∑ M ∈ posCompositionsOfLength k n, (M.map fun m : ℕ ↦ h₁ m / (m : ℝ)).prod) +
            C * ∑ M ∈ posCompositionsOfLength k n,
              (M.map fun m : ℕ ↦ h₂ m / (m : ℝ)).prod) * x ^ k := by
        gcongr
    _ = (1 / (k.factorial : ℝ)) *
          (∑ M ∈ posCompositionsOfLength k n, (M.map fun m : ℕ ↦ h₁ m / (m : ℝ)).prod) * x ^ k +
          C * ((1 / (k.factorial : ℝ)) *
            (∑ M ∈ posCompositionsOfLength k n, (M.map fun m : ℕ ↦ h₂ m / (m : ℝ)).prod) *
              x ^ k) := by
        ring

private lemma kostantTerm_nonneg {g : ℕ → ℕ → ℝ} (hg : MemClassD g) {d n k : ℕ}
    (hd : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (1 / (k.factorial : ℝ)) *
      (∑ M ∈ posCompositionsOfLength k n, (M.map fun m : ℕ ↦ g d m / (m : ℝ)).prod) * x ^ k := by
  refine mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun M hM ↦ ?_)) (by positivity)
  have hpos := (mem_posCompositionsOfLength_iff.mp hM).2.1
  exact prod_map_nonneg fun m hm ↦ div_nonneg (hg.nonneg hd (hpos m hm)) (Nat.cast_nonneg m)

private lemma kostantTerm_self_pos {g : ℕ → ℕ → ℝ} (hg : MemClassD g) {d n : ℕ}
    (hd : 1 ≤ d) {x : ℝ} (hx : 0 < x) :
    0 < (1 / (n.factorial : ℝ)) *
      (∑ M ∈ posCompositionsOfLength n n, (M.map fun m : ℕ ↦ g d m / (m : ℝ)).prod) * x ^ n := by
  have hrep : List.replicate n 1 ∈ posCompositionsOfLength n n :=
    mem_posCompositionsOfLength_iff.mpr ⟨by simp,
      fun m hm ↦ by rw [(List.mem_replicate.mp hm).2], by simp⟩
  have hval : ((List.replicate n 1).map fun m : ℕ ↦ g d m / (m : ℝ)).prod = 1 := by
    rw [List.map_replicate, List.prod_replicate, hg.apply_one hd]; norm_num
  have hsum_pos :
      (0 : ℝ) < ∑ M ∈ posCompositionsOfLength n n, (M.map fun m : ℕ ↦ g d m / (m : ℝ)).prod := by
    refine lt_of_lt_of_le (by rw [hval]; norm_num : (0 : ℝ) < _)
      (Finset.single_le_sum (fun M hM ↦ ?_) hrep)
    have hpos := (mem_posCompositionsOfLength_iff.mp hM).2.1
    exact prod_map_nonneg fun m hm ↦ div_nonneg (hg.nonneg hd (hpos m hm)) (Nat.cast_nonneg m)
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  positivity

private lemma sum_filter_le_sum_posComp {g : ℕ → ℕ → ℝ} (hg : MemClassD g) {d k n p : ℕ}
    (hd : 1 ≤ d) :
    (#((posCompositionsOfLength k n).filter fun M ↦ M.prod = p) : ℝ) * (p : ℝ) ^ (d - 1) ≤
      ∑ M ∈ posCompositionsOfLength k n, (M.map fun m : ℕ ↦ g d m / (m : ℝ)).prod := by
  let S := (posCompositionsOfLength k n).filter fun M ↦ M.prod = p
  calc (#S : ℝ) * (p : ℝ) ^ (d - 1)
      = ∑ _M ∈ S, (p : ℝ) ^ (d - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ M ∈ S, (M.map fun m : ℕ ↦ g d m / (m : ℝ)).prod := by
        refine Finset.sum_le_sum fun M hM ↦ ?_
        have hpos := (mem_posCompositionsOfLength_iff.mp (Finset.mem_filter.mp hM).1).2.1
        rw [← (Finset.mem_filter.mp hM).2]
        exact prod_pow_le_prod_map_div hg hd hpos
    _ ≤ ∑ M ∈ posCompositionsOfLength k n, (M.map fun m : ℕ ↦ g d m / (m : ℝ)).prod := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun M hM _ ↦ ?_
        have hpos := (mem_posCompositionsOfLength_iff.mp hM).2.1
        exact prod_map_nonneg fun m hm ↦ div_nonneg (hg.nonneg hd (hpos m hm)) (Nat.cast_nonneg m)

/-! ### Part 1: Unconditional lower bounds for `MemClassD g` -/

/-- Strict lower bound for $P_n^{g_d}(x)$ when $n \ge 3$, $n \equiv 0 \pmod{3}$, $g \in \mathbb{D}$,
$d \ge 1$, and $x > 0$. -/
theorem lt_eval_assocPoly_of_mod_three_eq_zero {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    {d n : ℕ} (hd : 1 ≤ d) (hn : 3 ≤ n) (hmod : n % 3 = 0) {x : ℝ} (hx : 0 < x) :
    (3 : ℝ) ^ ((d - 1) * (n / 3)) / ((n / 3).factorial : ℝ) * x ^ (n / 3) <
      (assocPoly (g d) n).eval x := by
  set n' := n / 3
  have hn_eq : n = 3 * n' := by omega
  have h1n : 1 ≤ n := by omega
  let T : ℕ → ℝ := fun k ↦
    (1 / (k.factorial : ℝ)) *
      (∑ M ∈ posCompositionsOfLength k n, (M.map fun m : ℕ ↦ g d m / (m : ℝ)).prod) * x ^ k
  have hTn'_ge : (3 : ℝ) ^ ((d - 1) * n') / (n'.factorial : ℝ) * x ^ n' ≤ T n' := by
    have hcard : #((posCompositionsOfLength n' n).filter fun M ↦ M.prod = 3 ^ n') = 1 := by
      rw [hn_eq]; exact card_filter_prod_eq_three_pow n'
    have hsum := sum_filter_le_sum_posComp hg hd (k := n') (n := n) (p := 3 ^ n')
    rw [hcard] at hsum
    simp only [Nat.cast_one, one_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum
    rw [← pow_mul, Nat.mul_comm n' (d - 1)] at hsum
    have hfac : (0 : ℝ) ≤ 1 / (n'.factorial : ℝ) := by positivity
    calc (3 : ℝ) ^ ((d - 1) * n') / (n'.factorial : ℝ) * x ^ n'
        = (1 / (n'.factorial : ℝ)) * (3 : ℝ) ^ ((d - 1) * n') * x ^ n' := by ring
      _ ≤ T n' := by dsimp only [T]; gcongr
  have hsub : ({n', n} : Finset ℕ) ⊆ Finset.Icc 1 n := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [eval_assocPoly_eq_sum_Icc_posCompositionsOfLength (g d) h1n x]
  have hsum_le : T n' + T n ≤ ∑ k ∈ Finset.Icc 1 n, T k := by
    rw [← Finset.sum_pair (by omega : n' ≠ n)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ kostantTerm_nonneg hg hd hx.le
  linarith [kostantTerm_self_pos hg hd hx (n := n)]

/-- Strict lower bound for $P_n^{g_d}(x)$ when $n \ge 4$, $n \equiv 1 \pmod{3}$, $g \in \mathbb{D}$,
$d \ge 1$, and $x > 0$. -/
theorem lt_eval_assocPoly_of_mod_three_eq_one {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    {d n : ℕ} (hd : 1 ≤ d) (hn : 4 ≤ n) (hmod : n % 3 = 1) {x : ℝ} (hx : 0 < x) :
    (4 * (3 : ℝ) ^ ((n - 4) / 3)) ^ (d - 1) / (((n - 4) / 3).factorial : ℝ) *
        (x ^ ((n - 4) / 3 + 1) + x ^ ((n - 4) / 3 + 2) / 2) <
      (assocPoly (g d) n).eval x := by
  set n' := (n - 4) / 3
  have hn_eq : n = 3 * n' + 4 := by omega
  have h1n : 1 ≤ n := by omega
  let T : ℕ → ℝ := fun k ↦
    (1 / (k.factorial : ℝ)) *
      (∑ M ∈ posCompositionsOfLength k n, (M.map fun m : ℕ ↦ g d m / (m : ℝ)).prod) * x ^ k
  have hfac_pos : (0 : ℝ) < (n'.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n'
  have hT1_ge :
      (4 * (3 : ℝ) ^ n') ^ (d - 1) / (n'.factorial : ℝ) * x ^ (n' + 1) ≤ T (n' + 1) := by
    have hcard :
        #((posCompositionsOfLength (n' + 1) n).filter fun M ↦ M.prod = 4 * 3 ^ n') = n' + 1 := by
      rw [hn_eq]; exact card_filter_prod_eq_four_mul_three_pow_succ n'
    have hsum := sum_filter_le_sum_posComp hg hd (k := n' + 1) (n := n) (p := 4 * 3 ^ n')
    rw [hcard] at hsum
    push_cast at hsum
    have hratio : (1 / ((n' + 1).factorial : ℝ)) * ((n' : ℝ) + 1) = 1 / (n'.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      have h1 : (n' : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    calc (4 * (3 : ℝ) ^ n') ^ (d - 1) / (n'.factorial : ℝ) * x ^ (n' + 1)
        = (1 / ((n' + 1).factorial : ℝ)) *
            (((n' : ℝ) + 1) * (4 * (3 : ℝ) ^ n') ^ (d - 1)) * x ^ (n' + 1) := by
          rw [← mul_assoc (1 / ((n' + 1).factorial : ℝ)), hratio]; ring
      _ ≤ T (n' + 1) := by dsimp only [T]; gcongr
  have hT2_ge :
      (4 * (3 : ℝ) ^ n') ^ (d - 1) / (n'.factorial : ℝ) * (x ^ (n' + 2) / 2) ≤ T (n' + 2) := by
    have hcard :
        #((posCompositionsOfLength (n' + 2) n).filter fun M ↦ M.prod = 4 * 3 ^ n') =
          (n' + 2).choose 2 := by
      rw [hn_eq]; exact card_filter_prod_eq_four_mul_three_pow_add_two n'
    have hsum := sum_filter_le_sum_posComp hg hd (k := n' + 2) (n := n) (p := 4 * 3 ^ n')
    rw [hcard] at hsum
    have hchoose_nat : 2 * (n' + 2).choose 2 = (n' + 2) * (n' + 1) := by
      rw [Nat.choose_two_right, show n' + 2 - 1 = n' + 1 by omega]
      have hdvd : 2 ∣ (n' + 2) * (n' + 1) := by
        simpa [Nat.mul_comm] using (Nat.even_mul_succ_self (n' + 1)).two_dvd
      exact Nat.mul_div_cancel' hdvd
    have hchoose : ((n' + 2).choose 2 : ℝ) = ((n' : ℝ) + 2) * ((n' : ℝ) + 1) / 2 := by
      have hcast : (2 : ℝ) * ((n' + 2).choose 2 : ℝ) = ((n' : ℝ) + 2) * ((n' : ℝ) + 1) := by
        exact_mod_cast hchoose_nat
      linarith
    have hratio : (1 / ((n' + 2).factorial : ℝ)) * ((n' + 2).choose 2 : ℝ) =
        1 / (2 * (n'.factorial : ℝ)) := by
      rw [hchoose, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      have h1 : (n' : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (n' : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      ring
    have hcast_p : ((4 * 3 ^ n' : ℕ) : ℝ) = 4 * (3 : ℝ) ^ n' := by push_cast; rfl
    rw [hcast_p] at hsum
    calc (4 * (3 : ℝ) ^ n') ^ (d - 1) / (n'.factorial : ℝ) * (x ^ (n' + 2) / 2)
        = (1 / ((n' + 2).factorial : ℝ)) *
            (((n' + 2).choose 2 : ℝ) * (4 * (3 : ℝ) ^ n') ^ (d - 1)) * x ^ (n' + 2) := by
          rw [← mul_assoc (1 / ((n' + 2).factorial : ℝ)), hratio]; ring
      _ ≤ T (n' + 2) := by dsimp only [T]; gcongr
  have hsub : ({n' + 1, n' + 2, n} : Finset ℕ) ⊆ Finset.Icc 1 n := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsum_triple : ∑ k ∈ ({n' + 1, n' + 2, n} : Finset ℕ), T k =
      T (n' + 1) + T (n' + 2) + T n := by
    rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]; ring
  rw [eval_assocPoly_eq_sum_Icc_posCompositionsOfLength (g d) h1n x]
  have hsum_le : T (n' + 1) + T (n' + 2) + T n ≤ ∑ k ∈ Finset.Icc 1 n, T k := by
    rw [← hsum_triple]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ kostantTerm_nonneg hg hd hx.le
  linarith [kostantTerm_self_pos hg hd hx (n := n)]

/-- Strict lower bound for $P_n^{g_d}(x)$ when $n \ge 2$, $n \equiv 2 \pmod{3}$, $g \in \mathbb{D}$,
$d \ge 1$, and $x > 0$. -/
theorem lt_eval_assocPoly_of_mod_three_eq_two {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n) (hmod : n % 3 = 2) {x : ℝ} (hx : 0 < x) :
    (2 * (3 : ℝ) ^ ((n - 2) / 3)) ^ (d - 1) / (((n - 2) / 3).factorial : ℝ) *
        x ^ ((n - 2) / 3 + 1) <
      (assocPoly (g d) n).eval x := by
  set n' := (n - 2) / 3
  have hn_eq : n = 3 * n' + 2 := by omega
  have h1n : 1 ≤ n := by omega
  let T : ℕ → ℝ := fun k ↦
    (1 / (k.factorial : ℝ)) *
      (∑ M ∈ posCompositionsOfLength k n, (M.map fun m : ℕ ↦ g d m / (m : ℝ)).prod) * x ^ k
  have hfac_pos : (0 : ℝ) < (n'.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n'
  have hT1_ge :
      (2 * (3 : ℝ) ^ n') ^ (d - 1) / (n'.factorial : ℝ) * x ^ (n' + 1) ≤ T (n' + 1) := by
    have hcard :
        #((posCompositionsOfLength (n' + 1) n).filter fun M ↦ M.prod = 2 * 3 ^ n') = n' + 1 := by
      rw [hn_eq]; exact card_filter_prod_eq_two_mul_three_pow n'
    have hsum := sum_filter_le_sum_posComp hg hd (k := n' + 1) (n := n) (p := 2 * 3 ^ n')
    rw [hcard] at hsum
    push_cast at hsum
    have hratio : (1 / ((n' + 1).factorial : ℝ)) * ((n' : ℝ) + 1) = 1 / (n'.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      have h1 : (n' : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    calc (2 * (3 : ℝ) ^ n') ^ (d - 1) / (n'.factorial : ℝ) * x ^ (n' + 1)
        = (1 / ((n' + 1).factorial : ℝ)) *
            (((n' : ℝ) + 1) * (2 * (3 : ℝ) ^ n') ^ (d - 1)) * x ^ (n' + 1) := by
          rw [← mul_assoc (1 / ((n' + 1).factorial : ℝ)), hratio]; ring
      _ ≤ T (n' + 1) := by dsimp only [T]; gcongr
  have hsub : ({n' + 1, n} : Finset ℕ) ⊆ Finset.Icc 1 n := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [eval_assocPoly_eq_sum_Icc_posCompositionsOfLength (g d) h1n x]
  have hsum_le : T (n' + 1) + T n ≤ ∑ k ∈ Finset.Icc 1 n, T k := by
    rw [← Finset.sum_pair (by omega : n' + 1 ≠ n)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ kostantTerm_nonneg hg hd hx.le
  linarith [kostantTerm_self_pos hg hd hx (n := n)]

/-! ### Part 2: Exact upper bounds under `HasStrongDomination g` -/

private lemma prod_map_div_le_of_strong {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    (hstrong : HasStrongDomination g) {d : ℕ} (hd : 1 ≤ d) {M : List ℕ}
    (hpos : ∀ m ∈ M, 1 ≤ m) :
    (M.map fun m : ℕ ↦ g d m / (m : ℝ)).prod ≤
      ((M.prod : ℕ) : ℝ) ^ (d - 1) * (M.map fun m : ℕ ↦ g 1 m / (m : ℝ)).prod := by
  rw [← prod_map_natCast_pow, ← prod_map_mul]
  refine prod_map_le_prod_map fun m hm ↦ ?_
  have hm1 : 1 ≤ m := hpos m hm
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  refine ⟨div_nonneg (hg.nonneg hd hm1) hm0.le, ?_⟩
  calc g d m / (m : ℝ)
      ≤ (g 1 m * (m : ℝ) ^ (d - 1)) / (m : ℝ) :=
        div_le_div_of_nonneg_right (hstrong.le_mul_pow hg hd hm1) hm0.le
    _ = (m : ℝ) ^ (d - 1) * (g 1 m / (m : ℝ)) := by ring

/-- Unified upper bound under `HasStrongDomination`: for all $n \in \mathbb{N}$, $d \ge 1$, and
$x \ge 0$, $P_n^{g_d}(x) \le (\mathrm{maxPartProduct}(n))^{d - 1} P_n^{g_1}(x)$. -/
theorem eval_assocPoly_le_maxPartProduct_mul_of_strong {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    (hstrong : HasStrongDomination g) {d : ℕ} (hd : 1 ≤ d) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (assocPoly (g d) n).eval x ≤
      (maxPartProduct n : ℝ) ^ (d - 1) * (assocPoly (g 1) n).eval x := by
  rw [eval_assocPoly_eq_sum_posCompositionsOfLength (g d) n x,
    eval_assocPoly_eq_sum_posCompositionsOfLength (g 1) n x, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hinner :
      ∑ M ∈ posCompositionsOfLength k n, (M.map fun m : ℕ ↦ g d m / (m : ℝ)).prod ≤
        (maxPartProduct n : ℝ) ^ (d - 1) *
          ∑ M ∈ posCompositionsOfLength k n, (M.map fun m : ℕ ↦ g 1 m / (m : ℝ)).prod := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun M hM ↦ ?_
    have hM' := mem_posCompositionsOfLength_iff.mp hM
    have hprod_le : ((M.prod : ℕ) : ℝ) ≤ (maxPartProduct n : ℝ) := by
      exact_mod_cast prod_le_maxPartProduct_of_mem_posCompositions
        (mem_posCompositions_iff.mpr hM'.2)
    have hg1_nn : 0 ≤ (M.map fun m : ℕ ↦ g 1 m / (m : ℝ)).prod :=
      prod_map_nonneg fun m hm ↦ div_nonneg (hg.nonneg le_rfl (hM'.2.1 m hm)) (Nat.cast_nonneg m)
    exact (prod_map_div_le_of_strong hg hstrong hd hM'.2.1).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hprod_le (d - 1)) hg1_nn)
  have hfac : (0 : ℝ) ≤ 1 / (k.factorial : ℝ) := by positivity
  calc (1 / (k.factorial : ℝ)) *
          (∑ M ∈ posCompositionsOfLength k n, (M.map fun m : ℕ ↦ g d m / (m : ℝ)).prod) * x ^ k
      ≤ (1 / (k.factorial : ℝ)) * ((maxPartProduct n : ℝ) ^ (d - 1) *
          ∑ M ∈ posCompositionsOfLength k n,
            (M.map fun m : ℕ ↦ g 1 m / (m : ℝ)).prod) * x ^ k := by
        gcongr
    _ = (maxPartProduct n : ℝ) ^ (d - 1) * ((1 / (k.factorial : ℝ)) *
          (∑ M ∈ posCompositionsOfLength k n,
            (M.map fun m : ℕ ↦ g 1 m / (m : ℝ)).prod) * x ^ k) := by
        ring

/-- Upper bound for $P_n^{g_d}(x)$ when $n \equiv 0 \pmod{3}$ under `HasStrongDomination`. -/
theorem eval_assocPoly_le_of_mod_three_eq_zero_of_strong {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    (hstrong : HasStrongDomination g) {d n : ℕ} (hd : 1 ≤ d) (hmod : n % 3 = 0)
    {x : ℝ} (hx : 0 ≤ x) :
    (assocPoly (g d) n).eval x ≤
      (3 : ℝ) ^ ((d - 1) * (n / 3)) * (assocPoly (g 1) n).eval x := by
  have h := eval_assocPoly_le_maxPartProduct_mul_of_strong hg hstrong hd n hx
  rw [maxPartProduct_of_mod_three_eq_zero hmod] at h
  push_cast at h
  rwa [← pow_mul, Nat.mul_comm] at h

/-- Upper bound for $P_n^{g_d}(x)$ when $n \ge 4$, $n \equiv 1 \pmod{3}$ under
`HasStrongDomination`. -/
theorem eval_assocPoly_le_of_mod_three_eq_one_of_strong {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    (hstrong : HasStrongDomination g) {d n : ℕ} (hd : 1 ≤ d) (hn : 4 ≤ n) (hmod : n % 3 = 1)
    {x : ℝ} (hx : 0 ≤ x) :
    (assocPoly (g d) n).eval x ≤
      (4 * (3 : ℝ) ^ ((n - 4) / 3)) ^ (d - 1) * (assocPoly (g 1) n).eval x := by
  have h := eval_assocPoly_le_maxPartProduct_mul_of_strong hg hstrong hd n hx
  rw [maxPartProduct_of_mod_three_eq_one hn hmod] at h
  simpa using h

/-- Upper bound for $P_n^{g_d}(x)$ when $n \ge 2$, $n \equiv 2 \pmod{3}$ under
`HasStrongDomination`. -/
theorem eval_assocPoly_le_of_mod_three_eq_two_of_strong {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    (hstrong : HasStrongDomination g) {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n) (hmod : n % 3 = 2)
    {x : ℝ} (hx : 0 ≤ x) :
    (assocPoly (g d) n).eval x ≤
      (2 * (3 : ℝ) ^ ((n - 2) / 3)) ^ (d - 1) * (assocPoly (g 1) n).eval x := by
  have h := eval_assocPoly_le_maxPartProduct_mul_of_strong hg hstrong hd n hx
  rw [maxPartProduct_of_mod_three_eq_two hn hmod] at h
  simpa using h

private lemma one_add_mul_pow_sub_one_le {r a : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ha : 0 ≤ a)
    (k : ℕ) :
    (1 + r * a) ^ k - 1 ≤ r * ((1 + a) ^ k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow_le : (1 + r * a) ^ k ≤ (1 + a) ^ k :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) k
    have hmul : r * a * (1 + r * a) ^ k ≤ r * a * (1 + a) ^ k :=
      mul_le_mul_of_nonneg_left hpow_le (by positivity)
    calc (1 + r * a) ^ (k + 1) - 1
        = ((1 + r * a) ^ k - 1) + r * a * (1 + r * a) ^ k := by rw [pow_succ]; ring
      _ ≤ r * ((1 + a) ^ k - 1) + r * a * (1 + a) ^ k := add_le_add ih hmul
      _ = r * ((1 + a) ^ (k + 1) - 1) := by rw [pow_succ]; ring

private lemma strong_maxComp_mod_two_bound {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    (hstrong : HasStrongDomination g) {d n' : ℕ} (hd : 1 ≤ d) (hn' : 2 ≤ n')
    {M : List ℕ} (hperm : M.Perm (2 :: List.replicate n' 3)) :
    (M.map fun m : ℕ ↦ g d m / (m : ℝ)).prod ≤
      (2 * (3 : ℝ) ^ n') ^ (d - 1) +
        (16 * (3 : ℝ) ^ (n' - 2)) ^ (d - 1) * (M.map fun m : ℕ ↦ g 1 m / (m : ℝ)).prod := by
  rw [hasStrongDomination_def] at hstrong
  rw [(hperm.map fun m : ℕ ↦ g d m / (m : ℝ)).prod_eq,
    (hperm.map fun m : ℕ ↦ g 1 m / (m : ℝ)).prod_eq]
  simp only [List.map_cons, List.map_replicate, List.prod_cons, List.prod_replicate,
    Nat.cast_ofNat]
  set e := d - 1
  set a₂ : ℝ := g 1 2 / 2 - 1
  set a₃ : ℝ := g 1 3 / 3 - 1
  have ha₂ : 0 ≤ a₂ := by
    have h2 : (2 : ℝ) ≤ g 1 2 := by simpa using hg.natCast_le_one (n := 2) (by decide)
    dsimp only [a₂]; linarith
  have ha₃ : 0 ≤ a₃ := by
    have h3 : (3 : ℝ) ≤ g 1 3 := by simpa using hg.natCast_le_one (n := 3) (by decide)
    dsimp only [a₃]; linarith
  have h1a₂ : 1 + a₂ = g 1 2 / 2 := by dsimp only [a₂]; ring
  have h1a₃ : 1 + a₃ = g 1 3 / 3 := by dsimp only [a₃]; ring
  have hgd2 : g d 2 / 2 ≤ (2 : ℝ) ^ e * (1 + (1 / 2 : ℝ) ^ e * a₂) := by
    have hs := hstrong d 2 hd (by decide)
    have hpow2 : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ e := by
      conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
    have hcalc : (2 : ℝ) ^ e * (1 + (1 / 2 : ℝ) ^ e * a₂) = (2 : ℝ) ^ e + a₂ := by
      rw [mul_add, mul_one, ← mul_assoc, ← mul_pow]; norm_num
    rw [hcalc]
    have hs' : g d 2 - 2 * (2 : ℝ) ^ e ≤ g 1 2 - 2 := by
      rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, hpow2] at hs
      norm_num at hs
      linarith
    dsimp only [a₂]; linarith
  have hgd3 : g d 3 / 3 ≤ (3 : ℝ) ^ e * (1 + (2 / 3 : ℝ) ^ e * a₃) := by
    have hs := hstrong d 3 hd (by decide)
    have hpow3 : (3 : ℝ) ^ d = 3 * (3 : ℝ) ^ e := by
      conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
    have hcalc : (3 : ℝ) ^ e * (1 + (2 / 3 : ℝ) ^ e * a₃) = (3 : ℝ) ^ e + (2 : ℝ) ^ e * a₃ := by
      rw [mul_add, mul_one, ← mul_assoc, ← mul_pow]
      have h3 : (3 : ℝ) * (2 / 3) = 2 := by norm_num
      rw [h3]
    rw [hcalc]
    have hs' : g d 3 - 3 * (3 : ℝ) ^ e ≤ (g 1 3 - 3) * (2 : ℝ) ^ e := by
      rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, hpow3] at hs
      norm_num at hs
      linarith
    dsimp only [a₃]; linarith
  set r : ℝ := (8 / 9 : ℝ) ^ e
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h12_le : (1 / 2 : ℝ) ^ e ≤ r := pow_le_pow_left₀ (by norm_num) (by norm_num) e
  have h23_le : (2 / 3 : ℝ) ^ e ≤ r := pow_le_pow_left₀ (by norm_num) (by norm_num) e
  have hcore :
      (1 + (1 / 2 : ℝ) ^ e * a₂) * (1 + (2 / 3 : ℝ) ^ e * a₃) ^ n' - 1 ≤
        r * ((1 + a₂) * (1 + a₃) ^ n') := by
    have hstep1 : (1 + (1 / 2 : ℝ) ^ e * a₂) * (1 + (2 / 3 : ℝ) ^ e * a₃) ^ n' ≤
        (1 + r * a₂) * (1 + r * a₃) ^ n' := by gcongr
    have hstep2 := one_add_mul_pow_sub_one_le hr0 hr1 ha₃ n'
    have hstep3 : (1 + r * a₃) ^ n' ≤ (1 + a₃) ^ n' :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) n'
    have hmul : r * a₂ * (1 + r * a₃) ^ n' ≤ r * a₂ * (1 + a₃) ^ n' :=
      mul_le_mul_of_nonneg_left hstep3 (by positivity)
    have hstep4 : (1 + r * a₂) * (1 + r * a₃) ^ n' - 1 ≤
        r * ((1 + a₂) * (1 + a₃) ^ n' - 1) := by
      calc (1 + r * a₂) * (1 + r * a₃) ^ n' - 1
          = ((1 + r * a₃) ^ n' - 1) + r * a₂ * (1 + r * a₃) ^ n' := by ring
        _ ≤ r * ((1 + a₃) ^ n' - 1) + r * a₂ * (1 + a₃) ^ n' := add_le_add hstep2 hmul
        _ = r * ((1 + a₂) * (1 + a₃) ^ n' - 1) := by ring
    linarith [hr0]
  have hscale : (2 * (3 : ℝ) ^ n') ^ e * r = (16 * (3 : ℝ) ^ (n' - 2)) ^ e := by
    dsimp only [r]
    rw [← mul_pow]
    congr 1
    have h3 : (3 : ℝ) ^ n' = 9 * (3 : ℝ) ^ (n' - 2) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn', pow_add]
      ring
    rw [h3]; ring
  have hnn3 : 0 ≤ g d 3 / 3 := div_nonneg (hg.nonneg hd (by decide)) (by norm_num)
  have hprod_le :
      (g d 2 / 2) * (g d 3 / 3) ^ n' ≤
        (2 * (3 : ℝ) ^ n') ^ e *
          ((1 + (1 / 2 : ℝ) ^ e * a₂) * (1 + (2 / 3 : ℝ) ^ e * a₃) ^ n') := by
    calc (g d 2 / 2) * (g d 3 / 3) ^ n'
        ≤ ((2 : ℝ) ^ e * (1 + (1 / 2 : ℝ) ^ e * a₂)) *
            ((3 : ℝ) ^ e * (1 + (2 / 3 : ℝ) ^ e * a₃)) ^ n' :=
          mul_le_mul hgd2 (pow_le_pow_left₀ hnn3 hgd3 n') (by positivity) (by positivity)
      _ = (2 * (3 : ℝ) ^ n') ^ e *
            ((1 + (1 / 2 : ℝ) ^ e * a₂) * (1 + (2 / 3 : ℝ) ^ e * a₃) ^ n') := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm e n']; ring
  have hcore_mul := mul_le_mul_of_nonneg_left hcore
    (show 0 ≤ (2 * (3 : ℝ) ^ n') ^ e by positivity)
  have hrhs_eq :
      (2 * (3 : ℝ) ^ n') ^ e * (r * ((1 + a₂) * (1 + a₃) ^ n')) =
        (16 * (3 : ℝ) ^ (n' - 2)) ^ e * (g 1 2 / 2 * (g 1 3 / 3) ^ n') := by
    rw [← mul_assoc, hscale, h1a₂, h1a₃]
  rw [mul_sub, mul_one, hrhs_eq] at hcore_mul
  linarith

/-- Refined upper bound for $P_n^{g_d}(x)$ when $n \ge 8$, $n \equiv 2 \pmod{3}$ under
`HasStrongDomination`. -/
theorem eval_assocPoly_le_improve_of_strong {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    (hstrong : HasStrongDomination g) {d n : ℕ} (hd : 1 ≤ d) (hn : 8 ≤ n) (hmod : n % 3 = 2)
    {x : ℝ} (hx : 0 ≤ x) :
    (assocPoly (g d) n).eval x ≤
      (2 * (3 : ℝ) ^ ((n - 2) / 3)) ^ (d - 1) / (((n - 2) / 3).factorial : ℝ) *
          x ^ ((n - 2) / 3 + 1) +
        (16 * (3 : ℝ) ^ ((n - 2) / 3 - 2)) ^ (d - 1) * (assocPoly (g 1) n).eval x := by
  set n' := (n - 2) / 3
  have hn'2 : 2 ≤ n' := by omega
  have hn_eq : n = 3 * n' + 2 := by omega
  have hn_eq8 : n = 3 * (n' - 2) + 8 := by omega
  have hlead_eq :
      (2 * (3 : ℝ) ^ n') ^ (d - 1) / (n'.factorial : ℝ) * x ^ (n' + 1) =
        (1 / ((n' + 1).factorial : ℝ)) *
          (#((posCompositionsOfLength (n' + 1) n).filter fun M ↦ M.prod = 2 * 3 ^ n') : ℝ) *
          (2 * (3 : ℝ) ^ n') ^ (d - 1) * x ^ (n' + 1) := by
    have hcard :
        #((posCompositionsOfLength (n' + 1) n).filter fun M ↦ M.prod = 2 * 3 ^ n') = n' + 1 := by
      rw [hn_eq]; exact card_filter_prod_eq_two_mul_three_pow n'
    rw [hcard, Nat.factorial_succ]; push_cast
    have hfac : (n'.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n').ne'
    have h1 : (n' : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [eval_assocPoly_eq_sum_posCompositionsOfLength (g d) n x,
    eval_assocPoly_eq_sum_posCompositionsOfLength (g 1) n x, Finset.mul_sum]
  let leadTerm : ℕ → ℝ := fun k ↦
    if k = n' + 1 then (2 * (3 : ℝ) ^ n') ^ (d - 1) / (n'.factorial : ℝ) * x ^ (n' + 1) else 0
  have hlead_sum :
      (2 * (3 : ℝ) ^ n') ^ (d - 1) / (n'.factorial : ℝ) * x ^ (n' + 1) =
        ∑ k ∈ Finset.range (n + 1), leadTerm k := by
    rw [Finset.sum_ite_eq' (Finset.range (n + 1)) (n' + 1)]
    have hmem : n' + 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    simp [hmem]
  rw [hlead_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hnonmax : ∀ M ∈ posCompositionsOfLength k n, M.prod ≠ 2 * 3 ^ n' →
      (M.map fun m : ℕ ↦ g d m / (m : ℝ)).prod ≤
        (16 * (3 : ℝ) ^ (n' - 2)) ^ (d - 1) * (M.map fun m : ℕ ↦ g 1 m / (m : ℝ)).prod := by
    intro M hM hne
    have hM' := mem_posCompositionsOfLength_iff.mp hM
    have hprod_le : M.prod ≤ 16 * 3 ^ (n' - 2) := by
      have hmax_eq : maxPartProduct (3 * (n' - 2) + 8) = 2 * 3 ^ n' := by
        rw [show 3 * (n' - 2) + 8 = 3 * n' + 2 by omega, maxPartProduct_three_mul_add_two]
      simpa [secondMaxPartProductModTwo_def] using prod_le_secondMaxPartProductModTwo_of_ne
        (k := n' - 2) (by rw [hM'.2.2, hn_eq8]) (by rw [hmax_eq]; exact hne)
    have hg1_nn : 0 ≤ (M.map fun m : ℕ ↦ g 1 m / (m : ℝ)).prod :=
      prod_map_nonneg fun m hm ↦ div_nonneg (hg.nonneg le_rfl (hM'.2.1 m hm)) (Nat.cast_nonneg m)
    exact (prod_map_div_le_of_strong hg hstrong hd hM'.2.1).trans
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hprod_le) (d - 1)) hg1_nn)
  by_cases hk : k = n' + 1
  · subst hk
    dsimp only [leadTerm]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hlead_eq]
    let S := (posCompositionsOfLength (n' + 1) n).filter fun M ↦ M.prod = 2 * 3 ^ n'
    have hinner :
        ∑ M ∈ posCompositionsOfLength (n' + 1) n, (M.map fun m : ℕ ↦ g d m / (m : ℝ)).prod ≤
          (#S : ℝ) * (2 * (3 : ℝ) ^ n') ^ (d - 1) +
            (16 * (3 : ℝ) ^ (n' - 2)) ^ (d - 1) *
              ∑ M ∈ posCompositionsOfLength (n' + 1) n,
                (M.map fun m : ℕ ↦ g 1 m / (m : ℝ)).prod := by
      rw [← Finset.sum_filter_add_sum_filter_not (posCompositionsOfLength (n' + 1) n)
        (fun M ↦ M.prod = 2 * 3 ^ n'), Finset.mul_sum,
        ← Finset.sum_filter_add_sum_filter_not (posCompositionsOfLength (n' + 1) n)
          (fun M ↦ M.prod = 2 * 3 ^ n')]
      have hS_bound :
          ∑ M ∈ S, (M.map fun m : ℕ ↦ g d m / (m : ℝ)).prod ≤
            (#S : ℝ) * (2 * (3 : ℝ) ^ n') ^ (d - 1) +
              ∑ M ∈ S, (16 * (3 : ℝ) ^ (n' - 2)) ^ (d - 1) *
                (M.map fun m : ℕ ↦ g 1 m / (m : ℝ)).prod := by
        rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun M hM ↦ ?_
        have hM_pos : M ∈ posCompositions (3 * n' + 2) := by
          rw [← hn_eq]
          exact mem_posCompositions_iff.mpr
            (mem_posCompositionsOfLength_iff.mp (Finset.mem_filter.mp hM).1).2
        exact strong_maxComp_mod_two_bound hg hstrong hd hn'2
          ((prod_eq_two_mul_three_pow_iff_of_mem_posCompositions hM_pos).mp
            (Finset.mem_filter.mp hM).2)
      have hSc_bound :
          ∑ M ∈ (posCompositionsOfLength (n' + 1) n).filter (fun M ↦ ¬M.prod = 2 * 3 ^ n'),
              (M.map fun m : ℕ ↦ g d m / (m : ℝ)).prod ≤
            ∑ M ∈ (posCompositionsOfLength (n' + 1) n).filter (fun M ↦ ¬M.prod = 2 * 3 ^ n'),
              (16 * (3 : ℝ) ^ (n' - 2)) ^ (d - 1) * (M.map fun m : ℕ ↦ g 1 m / (m : ℝ)).prod :=
        Finset.sum_le_sum fun M hM ↦
          hnonmax M (Finset.mem_filter.mp hM).1 (Finset.mem_filter.mp hM).2
      linarith
    have hfac : (0 : ℝ) ≤ 1 / ((n' + 1).factorial : ℝ) := by positivity
    calc (1 / ((n' + 1).factorial : ℝ)) *
            (∑ M ∈ posCompositionsOfLength (n' + 1) n,
              (M.map fun m : ℕ ↦ g d m / (m : ℝ)).prod) * x ^ (n' + 1)
        ≤ (1 / ((n' + 1).factorial : ℝ)) *
            ((#S : ℝ) * (2 * (3 : ℝ) ^ n') ^ (d - 1) +
              (16 * (3 : ℝ) ^ (n' - 2)) ^ (d - 1) *
                ∑ M ∈ posCompositionsOfLength (n' + 1) n,
                  (M.map fun m : ℕ ↦ g 1 m / (m : ℝ)).prod) * x ^ (n' + 1) := by
          gcongr
      _ = (1 / ((n' + 1).factorial : ℝ)) * (#S : ℝ) * (2 * (3 : ℝ) ^ n') ^ (d - 1) *
            x ^ (n' + 1) +
            (16 * (3 : ℝ) ^ (n' - 2)) ^ (d - 1) * ((1 / ((n' + 1).factorial : ℝ)) *
              (∑ M ∈ posCompositionsOfLength (n' + 1) n,
                (M.map fun m : ℕ ↦ g 1 m / (m : ℝ)).prod) * x ^ (n' + 1)) := by
          ring
  · dsimp only [leadTerm]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, zero_add]
    have hempty : ((posCompositionsOfLength k n).filter fun M ↦ M.prod = 2 * 3 ^ n') = ∅ := by
      rw [hn_eq]; exact filter_prod_eq_two_mul_three_pow_of_ne hk
    have hinner :
        ∑ M ∈ posCompositionsOfLength k n, (M.map fun m : ℕ ↦ g d m / (m : ℝ)).prod ≤
          (16 * (3 : ℝ) ^ (n' - 2)) ^ (d - 1) *
            ∑ M ∈ posCompositionsOfLength k n, (M.map fun m : ℕ ↦ g 1 m / (m : ℝ)).prod := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun M hM ↦ hnonmax M hM fun hprod ↦ ?_
      have hmem : M ∈ (posCompositionsOfLength k n).filter fun M ↦ M.prod = 2 * 3 ^ n' :=
        Finset.mem_filter.mpr ⟨hM, hprod⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty M hmem
    have hfac : (0 : ℝ) ≤ 1 / (k.factorial : ℝ) := by positivity
    calc (1 / (k.factorial : ℝ)) *
            (∑ M ∈ posCompositionsOfLength k n, (M.map fun m : ℕ ↦ g d m / (m : ℝ)).prod) * x ^ k
        ≤ (1 / (k.factorial : ℝ)) * ((16 * (3 : ℝ) ^ (n' - 2)) ^ (d - 1) *
            ∑ M ∈ posCompositionsOfLength k n,
              (M.map fun m : ℕ ↦ g 1 m / (m : ℝ)).prod) * x ^ k := by
          gcongr
      _ = (16 * (3 : ℝ) ^ (n' - 2)) ^ (d - 1) * ((1 / (k.factorial : ℝ)) *
            (∑ M ∈ posCompositionsOfLength k n,
              (M.map fun m : ℕ ↦ g 1 m / (m : ℝ)).prod) * x ^ k) := by
          ring

/-- Unified upper bound for $\psi_d(n) = n^d$. -/
theorem eval_assocPoly_psiSeq_le_maxPartProduct_mul {d : ℕ} (hd : 1 ≤ d) (n : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    (assocPoly (psiSeq d) n).eval x ≤
      (maxPartProduct n : ℝ) ^ (d - 1) * (assocPoly (psiSeq 1) n).eval x :=
  eval_assocPoly_le_maxPartProduct_mul_of_strong memClassD_psiSeq hasStrongDomination_psiSeq
    hd n hx

/-- Upper bound for $\psi_d$ when $n \equiv 0 \pmod{3}$. -/
theorem eval_assocPoly_psiSeq_le_of_mod_three_eq_zero {d n : ℕ} (hd : 1 ≤ d) (hmod : n % 3 = 0)
    {x : ℝ} (hx : 0 ≤ x) :
    (assocPoly (psiSeq d) n).eval x ≤
      (3 : ℝ) ^ ((d - 1) * (n / 3)) * (assocPoly (psiSeq 1) n).eval x :=
  eval_assocPoly_le_of_mod_three_eq_zero_of_strong memClassD_psiSeq hasStrongDomination_psiSeq
    hd hmod hx

/-- Upper bound for $\psi_d$ when $n \ge 4$ and $n \equiv 1 \pmod{3}$. -/
theorem eval_assocPoly_psiSeq_le_of_mod_three_eq_one {d n : ℕ} (hd : 1 ≤ d) (hn : 4 ≤ n)
    (hmod : n % 3 = 1) {x : ℝ} (hx : 0 ≤ x) :
    (assocPoly (psiSeq d) n).eval x ≤
      (4 * (3 : ℝ) ^ ((n - 4) / 3)) ^ (d - 1) * (assocPoly (psiSeq 1) n).eval x :=
  eval_assocPoly_le_of_mod_three_eq_one_of_strong memClassD_psiSeq hasStrongDomination_psiSeq
    hd hn hmod hx

/-- Upper bound for $\psi_d$ when $n \ge 2$ and $n \equiv 2 \pmod{3}$. -/
theorem eval_assocPoly_psiSeq_le_of_mod_three_eq_two {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n)
    (hmod : n % 3 = 2) {x : ℝ} (hx : 0 ≤ x) :
    (assocPoly (psiSeq d) n).eval x ≤
      (2 * (3 : ℝ) ^ ((n - 2) / 3)) ^ (d - 1) * (assocPoly (psiSeq 1) n).eval x :=
  eval_assocPoly_le_of_mod_three_eq_two_of_strong memClassD_psiSeq hasStrongDomination_psiSeq
    hd hn hmod hx

/-- Refined upper bound for $\psi_d$ when $n \ge 8$ and $n \equiv 2 \pmod{3}$. -/
theorem eval_assocPoly_psiSeq_le_improve {d n : ℕ} (hd : 1 ≤ d) (hn : 8 ≤ n) (hmod : n % 3 = 2)
    {x : ℝ} (hx : 0 ≤ x) :
    (assocPoly (psiSeq d) n).eval x ≤
      (2 * (3 : ℝ) ^ ((n - 2) / 3)) ^ (d - 1) / (((n - 2) / 3).factorial : ℝ) *
          x ^ ((n - 2) / 3 + 1) +
        (16 * (3 : ℝ) ^ ((n - 2) / 3 - 2)) ^ (d - 1) * (assocPoly (psiSeq 1) n).eval x :=
  eval_assocPoly_le_improve_of_strong memClassD_psiSeq hasStrongDomination_psiSeq hd hn hmod hx

/-- Unified upper bound for $\sigma_d$. -/
theorem eval_assocPoly_sigmaSeq_le_maxPartProduct_mul {d : ℕ} (hd : 1 ≤ d) (n : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    (assocPoly (sigmaSeq d) n).eval x ≤
      (maxPartProduct n : ℝ) ^ (d - 1) * (assocPoly (sigmaSeq 1) n).eval x :=
  eval_assocPoly_le_maxPartProduct_mul_of_strong memClassD_sigmaSeq hasStrongDomination_sigmaSeq
    hd n hx

/-- Upper bound for $\sigma_d$ when $n \equiv 0 \pmod{3}$. -/
theorem eval_assocPoly_sigmaSeq_le_of_mod_three_eq_zero {d n : ℕ} (hd : 1 ≤ d) (hmod : n % 3 = 0)
    {x : ℝ} (hx : 0 ≤ x) :
    (assocPoly (sigmaSeq d) n).eval x ≤
      (3 : ℝ) ^ ((d - 1) * (n / 3)) * (assocPoly (sigmaSeq 1) n).eval x :=
  eval_assocPoly_le_of_mod_three_eq_zero_of_strong memClassD_sigmaSeq hasStrongDomination_sigmaSeq
    hd hmod hx

/-- Upper bound for $\sigma_d$ when $n \ge 4$ and $n \equiv 1 \pmod{3}$. -/
theorem eval_assocPoly_sigmaSeq_le_of_mod_three_eq_one {d n : ℕ} (hd : 1 ≤ d) (hn : 4 ≤ n)
    (hmod : n % 3 = 1) {x : ℝ} (hx : 0 ≤ x) :
    (assocPoly (sigmaSeq d) n).eval x ≤
      (4 * (3 : ℝ) ^ ((n - 4) / 3)) ^ (d - 1) * (assocPoly (sigmaSeq 1) n).eval x :=
  eval_assocPoly_le_of_mod_three_eq_one_of_strong memClassD_sigmaSeq hasStrongDomination_sigmaSeq
    hd hn hmod hx

/-- Upper bound for $\sigma_d$ when $n \ge 2$ and $n \equiv 2 \pmod{3}$. -/
theorem eval_assocPoly_sigmaSeq_le_of_mod_three_eq_two {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n)
    (hmod : n % 3 = 2) {x : ℝ} (hx : 0 ≤ x) :
    (assocPoly (sigmaSeq d) n).eval x ≤
      (2 * (3 : ℝ) ^ ((n - 2) / 3)) ^ (d - 1) * (assocPoly (sigmaSeq 1) n).eval x :=
  eval_assocPoly_le_of_mod_three_eq_two_of_strong memClassD_sigmaSeq hasStrongDomination_sigmaSeq
    hd hn hmod hx

/-- Refined upper bound for $\sigma_d$ when $n \ge 8$ and $n \equiv 2 \pmod{3}$. -/
theorem eval_assocPoly_sigmaSeq_le_improve {d n : ℕ} (hd : 1 ≤ d) (hn : 8 ≤ n) (hmod : n % 3 = 2)
    {x : ℝ} (hx : 0 ≤ x) :
    (assocPoly (sigmaSeq d) n).eval x ≤
      (2 * (3 : ℝ) ^ ((n - 2) / 3)) ^ (d - 1) / (((n - 2) / 3).factorial : ℝ) *
          x ^ ((n - 2) / 3 + 1) +
        (16 * (3 : ℝ) ^ ((n - 2) / 3 - 2)) ^ (d - 1) * (assocPoly (sigmaSeq 1) n).eval x :=
  eval_assocPoly_le_improve_of_strong memClassD_sigmaSeq hasStrongDomination_sigmaSeq hd hn hmod hx

/-! ### Part 3: Universal decomposition and exponential upper bounds for all `MemClassD g` -/

private lemma one_le_list_prod : ∀ L : List ℝ, (∀ u ∈ L, 1 ≤ u) → 1 ≤ L.prod
  | [], _ => by simp
  | a :: t, h => by
    simp only [List.prod_cons]
    have ha : 1 ≤ a := h a List.mem_cons_self
    have ht : 1 ≤ t.prod := one_le_list_prod t fun v hv ↦ h v (List.mem_cons_of_mem a hv)
    nlinarith

private lemma prod_one_add_mul_le {r : ℝ} (hr : 0 ≤ r) :
    ∀ L : List ℝ, (∀ u ∈ L, 1 ≤ u) →
      (L.map fun u ↦ 1 + r * u).prod ≤ 1 + ((1 + r) ^ L.length - 1) * L.prod
  | [], _ => by simp
  | u :: L, hL => by
    have hu : 1 ≤ u := hL u List.mem_cons_self
    have hL' : ∀ v ∈ L, 1 ≤ v := fun v hv ↦ hL v (List.mem_cons_of_mem u hv)
    have ih := prod_one_add_mul_le hr L hL'
    have hQ : 1 ≤ L.prod := one_le_list_prod L hL'
    have hpow : 0 ≤ (1 + r) ^ L.length - 1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have hstep1 : (1 + r * u) * (L.map fun v ↦ 1 + r * v).prod ≤
        (1 + r * u) * (1 + ((1 + r) ^ L.length - 1) * L.prod) :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    have h1 : r * u ≤ r * u * L.prod := by
      have := mul_le_mul_of_nonneg_left hQ (show 0 ≤ r * u by positivity)
      linarith
    have h2 : ((1 + r) ^ L.length - 1) * L.prod ≤ ((1 + r) ^ L.length - 1) * (u * L.prod) := by
      have hQ_le : L.prod ≤ u * L.prod := by
        have := mul_le_mul_of_nonneg_right hu (show 0 ≤ L.prod by linarith)
        linarith
      exact mul_le_mul_of_nonneg_left hQ_le hpow
    calc (1 + r * u) * (L.map fun v ↦ 1 + r * v).prod
        ≤ (1 + r * u) * (1 + ((1 + r) ^ L.length - 1) * L.prod) := hstep1
      _ = 1 + r * u + ((1 + r) ^ L.length - 1) * L.prod +
            r * ((1 + r) ^ L.length - 1) * (u * L.prod) := by ring
      _ ≤ 1 + r * u * L.prod + ((1 + r) ^ L.length - 1) * (u * L.prod) +
            r * ((1 + r) ^ L.length - 1) * (u * L.prod) := by linarith
      _ = 1 + ((1 + r) ^ (L.length + 1) - 1) * (u * L.prod) := by rw [pow_succ]; ring

private lemma prod_map_eq_filter_ge_two {f : ℕ → ℝ} (hf1 : f 1 = 1) {M : List ℕ}
    (hpos : ∀ m ∈ M, 1 ≤ m) :
    (M.map f).prod = ((M.filter fun m ↦ decide (2 ≤ m)).map f).prod := by
  induction M with
  | nil => simp
  | cons a L ih =>
    have ha : 1 ≤ a := hpos a List.mem_cons_self
    have hL : ∀ m ∈ L, 1 ≤ m := fun m hm ↦ hpos m (List.mem_cons_of_mem a hm)
    by_cases h2 : 2 ≤ a
    · simp only [List.filter_cons, decide_eq_true h2, ↓reduceIte, List.map_cons, List.prod_cons,
        ih hL]
    · have ha1 : a = 1 := by omega
      subst ha1
      simp only [List.filter_cons, decide_eq_false h2, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.prod_cons, hf1, one_mul, ih hL]

private lemma prod_eq_filter_ge_two {M : List ℕ} (hpos : ∀ m ∈ M, 1 ≤ m) :
    M.prod = (M.filter fun m ↦ decide (2 ≤ m)).prod := by
  induction M with
  | nil => simp
  | cons a L ih =>
    have ha : 1 ≤ a := hpos a List.mem_cons_self
    have hL : ∀ m ∈ L, 1 ≤ m := fun m hm ↦ hpos m (List.mem_cons_of_mem a hm)
    by_cases h2 : 2 ≤ a
    · simp only [List.filter_cons, decide_eq_true h2, ↓reduceIte, List.prod_cons, ih hL]
    · have ha1 : a = 1 := by omega
      subst ha1
      simp only [List.filter_cons, decide_eq_false h2, Bool.false_eq_true, ↓reduceIte,
        List.prod_cons, one_mul, ih hL]

private lemma two_mul_length_filter_ge_two_le_sum (M : List ℕ) :
    2 * (M.filter fun m ↦ decide (2 ≤ m)).length ≤ M.sum := by
  induction M with
  | nil => simp
  | cons a L ih =>
    by_cases h2 : 2 ≤ a
    · simp only [List.filter_cons, decide_eq_true h2, ↓reduceIte, List.length_cons, List.sum_cons]
      omega
    · simp only [List.filter_cons, decide_eq_false h2, Bool.false_eq_true, ↓reduceIte,
        List.sum_cons]
      omega

private lemma prod_map_div_decomp_bound {g : ℕ → ℕ → ℝ} (hg : MemClassD g) {d : ℕ} (hd : 1 ≤ d)
    {M : List ℕ} (hpos : ∀ m ∈ M, 1 ≤ m) {r : ℝ} (hr0 : 0 ≤ r)
    (hr_bound : ∀ m ∈ M, 2 ≤ m → (((m : ℝ) - 1) / (m : ℝ)) ^ (d - 1) ≤ r) :
    (M.map fun m : ℕ ↦ g d m / (m : ℝ)).prod ≤
      (M.map fun m : ℕ ↦ psiSeq d m / (m : ℝ)).prod +
        ((1 + r) ^ (M.filter fun m ↦ decide (2 ≤ m)).length - 1) *
          ((M.prod : ℕ) : ℝ) ^ (d - 1) * (M.map fun m : ℕ ↦ g 1 m / (m : ℝ)).prod := by
  set M' := M.filter fun m ↦ decide (2 ≤ m)
  have hgd1 : g d 1 / ((1 : ℕ) : ℝ) = 1 := by rw [hg.apply_one hd]; norm_num
  have hg11 : g 1 1 / ((1 : ℕ) : ℝ) = 1 := by rw [hg.apply_one le_rfl]; norm_num
  have hM'pos : ∀ m ∈ M', 2 ≤ m := fun m hm ↦ of_decide_eq_true (List.mem_filter.mp hm).2
  have hM'mem : ∀ m ∈ M', m ∈ M := fun m hm ↦ (List.mem_filter.mp hm).1
  rw [prod_map_psiSeq_div hd hpos, prod_map_eq_filter_ge_two hgd1 hpos,
    prod_map_eq_filter_ge_two hg11 hpos, prod_eq_filter_ge_two hpos]
  have hstep1 :
      (M'.map fun m : ℕ ↦ g d m / (m : ℝ)).prod ≤
        ((M'.prod : ℕ) : ℝ) ^ (d - 1) *
          (M'.map fun m : ℕ ↦ 1 + r * (g 1 m / (m : ℝ))).prod := by
    rw [← prod_map_natCast_pow, ← prod_map_mul]
    refine prod_map_le_prod_map fun m hm ↦ ?_
    have hm2 : 2 ≤ m := hM'pos m hm
    have hm1 : 1 ≤ m := by omega
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hg1m : 0 ≤ g 1 m / (m : ℝ) := div_nonneg (hg.nonneg le_rfl hm1) hm0.le
    refine ⟨div_nonneg (hg.nonneg hd hm1) hm0.le, ?_⟩
    have hmd : (m : ℝ) ^ d / (m : ℝ) = (m : ℝ) ^ (d - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
      exact mul_div_cancel_right₀ _ hm0.ne'
    have hsub_pow : ((m : ℝ) - 1) ^ (d - 1) =
        (m : ℝ) ^ (d - 1) * (((m : ℝ) - 1) / (m : ℝ)) ^ (d - 1) := by
      rw [← mul_pow, mul_div_cancel₀ _ hm0.ne']
    have hrm := hr_bound m (hM'mem m hm) hm2
    calc g d m / (m : ℝ)
        ≤ ((m : ℝ) ^ d + g 1 m * ((m : ℝ) - 1) ^ (d - 1)) / (m : ℝ) :=
          div_le_div_of_nonneg_right (hg.le_pow_add hd hm1) hm0.le
      _ = (m : ℝ) ^ (d - 1) + (g 1 m / (m : ℝ)) * ((m : ℝ) - 1) ^ (d - 1) := by
          rw [add_div, hmd]; ring
      _ = (m : ℝ) ^ (d - 1) *
            (1 + (((m : ℝ) - 1) / (m : ℝ)) ^ (d - 1) * (g 1 m / (m : ℝ))) := by
          rw [hsub_pow]; ring
      _ ≤ (m : ℝ) ^ (d - 1) * (1 + r * (g 1 m / (m : ℝ))) := by gcongr
  have hstep2 :
      (M'.map fun m : ℕ ↦ 1 + r * (g 1 m / (m : ℝ))).prod ≤
        1 + ((1 + r) ^ M'.length - 1) * (M'.map fun m : ℕ ↦ g 1 m / (m : ℝ)).prod := by
    have hmap : (M'.map fun m : ℕ ↦ 1 + r * (g 1 m / (m : ℝ))) =
        (M'.map fun m : ℕ ↦ g 1 m / (m : ℝ)).map (fun u ↦ 1 + r * u) := by
      rw [List.map_map]; rfl
    rw [hmap]
    have hge1 : ∀ u ∈ M'.map fun m : ℕ ↦ g 1 m / (m : ℝ), 1 ≤ u := by
      intro u hu
      rcases List.mem_map.mp hu with ⟨m, hm, rfl⟩
      have hm1 : 1 ≤ m := by have := hM'pos m hm; omega
      have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      exact (one_le_div hm0).mpr (hg.natCast_le_one hm1)
    simpa [List.length_map] using
      prod_one_add_mul_le hr0 (M'.map fun m : ℕ ↦ g 1 m / (m : ℝ)) hge1
  have hmul := mul_le_mul_of_nonneg_left hstep2
    (show 0 ≤ ((M'.prod : ℕ) : ℝ) ^ (d - 1) by positivity)
  calc (M'.map fun m : ℕ ↦ g d m / (m : ℝ)).prod
      ≤ ((M'.prod : ℕ) : ℝ) ^ (d - 1) *
          (M'.map fun m : ℕ ↦ 1 + r * (g 1 m / (m : ℝ))).prod := hstep1
    _ ≤ ((M'.prod : ℕ) : ℝ) ^ (d - 1) *
          (1 + ((1 + r) ^ M'.length - 1) * (M'.map fun m : ℕ ↦ g 1 m / (m : ℝ)).prod) := hmul
    _ = ((M'.prod : ℕ) : ℝ) ^ (d - 1) +
          ((1 + r) ^ M'.length - 1) * ((M'.prod : ℕ) : ℝ) ^ (d - 1) *
            (M'.map fun m : ℕ ↦ g 1 m / (m : ℝ)).prod := by ring

private lemma prod_map_div_decomp_of_sum_eq {g : ℕ → ℕ → ℝ} (hg : MemClassD g) {d n : ℕ}
    (hd : 1 ≤ d) (hn : 1 ≤ n) {M : List ℕ} (hpos : ∀ m ∈ M, 1 ≤ m) (hsum : M.sum = n)
    {P : ℝ} (hP : ((M.prod : ℕ) : ℝ) ≤ P) :
    (M.map fun m : ℕ ↦ g d m / (m : ℝ)).prod ≤
      (M.map fun m : ℕ ↦ psiSeq d m / (m : ℝ)).prod +
        (((1 + (((n : ℝ) - 1) / (n : ℝ)) ^ (d - 1)) ^ (n / 2) - 1) * P ^ (d - 1)) *
          (M.map fun m : ℕ ↦ g 1 m / (m : ℝ)).prod := by
  set r : ℝ := (((n : ℝ) - 1) / (n : ℝ)) ^ (d - 1)
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hr0 : 0 ≤ r := by positivity
  have hlen_le : (M.filter fun m ↦ decide (2 ≤ m)).length ≤ n / 2 := by
    have := two_mul_length_filter_ge_two_le_sum M; omega
  have hdecomp := prod_map_div_decomp_bound hg hd hpos hr0 fun m hm hm2 ↦ by
    have hm_le_n : m ≤ n := by have := List.le_sum_of_mem hm; omega
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      linarith
    have hfrac : ((m : ℝ) - 1) / (m : ℝ) ≤ ((n : ℝ) - 1) / (n : ℝ) := by
      rw [div_le_div_iff₀ hm0 hn0]
      have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_le_n
      linarith
    exact pow_le_pow_left₀ (div_nonneg hm1 hm0.le) hfrac (d - 1)
  have hpow_len : (1 + r) ^ (M.filter fun m ↦ decide (2 ≤ m)).length - 1 ≤
      (1 + r) ^ (n / 2) - 1 :=
    sub_le_sub_right (pow_le_pow_right₀ (by linarith) hlen_le) 1
  have hprod_le : ((M.prod : ℕ) : ℝ) ^ (d - 1) ≤ P ^ (d - 1) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hP (d - 1)
  have hpow_nn : 0 ≤ (1 + r) ^ (M.filter fun m ↦ decide (2 ≤ m)).length - 1 :=
    sub_nonneg.mpr (one_le_pow₀ (by linarith))
  have hg1_nn : 0 ≤ (M.map fun m : ℕ ↦ g 1 m / (m : ℝ)).prod :=
    prod_map_nonneg fun m hm ↦ div_nonneg (hg.nonneg le_rfl (hpos m hm)) (Nat.cast_nonneg m)
  have hcoeff_le :
      ((1 + r) ^ (M.filter fun m ↦ decide (2 ≤ m)).length - 1) * ((M.prod : ℕ) : ℝ) ^ (d - 1) ≤
        ((1 + r) ^ (n / 2) - 1) * P ^ (d - 1) :=
    mul_le_mul hpow_len hprod_le (by positivity) (hpow_nn.trans hpow_len)
  exact hdecomp.trans (add_le_add_right (mul_le_mul_of_nonneg_right hcoeff_le hg1_nn) _)

/-- Universal decomposition upper bound for every $g \in \mathbb{D}$, $d \ge 1$, $n \ge 1$, and
$x \ge 0$, separating the exact $\psi_d$ leading polynomial from an asymptotically vanishing
excess proportional to $(\mathrm{maxPartProduct}(n))^{d - 1} P_n^{g_1}(x)$. -/
theorem eval_assocPoly_le_psiSeq_add_decomp {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    (assocPoly (g d) n).eval x ≤
      (assocPoly (psiSeq d) n).eval x +
        ((1 + (((n : ℝ) - 1) / (n : ℝ)) ^ (d - 1)) ^ (n / 2) - 1) *
          (maxPartProduct n : ℝ) ^ (d - 1) * (assocPoly (g 1) n).eval x := by
  refine eval_assocPoly_le_add_of_comp_bound hx fun k M hM ↦ ?_
  have hM' := mem_posCompositionsOfLength_iff.mp hM
  have hle : M.prod ≤ maxPartProduct n :=
    prod_le_maxPartProduct_of_mem_posCompositions (mem_posCompositions_iff.mpr hM'.2)
  exact prod_map_div_decomp_of_sum_eq hg hd hn hM'.2.1 hM'.2.2 (by exact_mod_cast hle)

/-- Universal multiplicative upper bound with asymptotically optimal factor
$(1 + ((n - 1) / n)^{d - 1})^{\lfloor n / 2 \rfloor}$ for every $g \in \mathbb{D}$, $d \ge 1$,
$n \ge 1$, and $x \ge 0$. -/
theorem eval_assocPoly_le_one_add_pow_half_mul_maxPartProduct {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    (assocPoly (g d) n).eval x ≤
      (1 + (((n : ℝ) - 1) / (n : ℝ)) ^ (d - 1)) ^ (n / 2) *
        (maxPartProduct n : ℝ) ^ (d - 1) * (assocPoly (g 1) n).eval x := by
  have hdecomp := eval_assocPoly_le_psiSeq_add_decomp hg hd hn hx
  have hpsi := eval_assocPoly_psiSeq_le_maxPartProduct_mul hd n hx
  have hmono : (assocPoly (psiSeq 1) n).eval x ≤ (assocPoly (g 1) n).eval x :=
    eval_assocPoly_mono (fun m hm1 _ ↦ ⟨by rw [psiSeq_apply]; positivity, by
      simpa [psiSeq_apply] using hg.natCast_le_one hm1⟩) hx
  have hpsi_le : (assocPoly (psiSeq d) n).eval x ≤
      (maxPartProduct n : ℝ) ^ (d - 1) * (assocPoly (g 1) n).eval x :=
    hpsi.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
  linarith

/-- Universal upper bound $P_n^{g_d}(x) \le 2^{\lfloor n / 2 \rfloor}
(\mathrm{maxPartProduct}(n))^{d - 1} P_n^{g_1}(x)$ for every $g \in \mathbb{D}$, $d \ge 1$,
$n \in \mathbb{N}$, and $x \ge 0$. -/
theorem eval_assocPoly_le_pow_half_mul_maxPartProduct {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    {d : ℕ} (hd : 1 ≤ d) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (assocPoly (g d) n).eval x ≤
      (2 : ℝ) ^ (n / 2) * (maxPartProduct n : ℝ) ^ (d - 1) * (assocPoly (g 1) n).eval x := by
  cases n with
  | zero => simp
  | succ m =>
    have hn : 1 ≤ m + 1 := Nat.succ_pos m
    have h := eval_assocPoly_le_one_add_pow_half_mul_maxPartProduct hg hd hn hx
    have hn0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hn
    have hfrac_nn : (0 : ℝ) ≤ (((m + 1 : ℕ) : ℝ) - 1) / ((m + 1 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hn
      exact div_nonneg (by linarith) hn0.le
    have hfrac_le : (((m + 1 : ℕ) : ℝ) - 1) / ((m + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hn0]; linarith
    have hr_le : ((((m + 1 : ℕ) : ℝ) - 1) / ((m + 1 : ℕ) : ℝ)) ^ (d - 1) ≤ 1 :=
      pow_le_one₀ hfrac_nn hfrac_le
    have hpow : (1 + ((((m + 1 : ℕ) : ℝ) - 1) / ((m + 1 : ℕ) : ℝ)) ^ (d - 1)) ^ ((m + 1) / 2) ≤
        (2 : ℝ) ^ ((m + 1) / 2) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have hg1_nn : 0 ≤ (assocPoly (g 1) (m + 1)).eval x :=
      eval_assocPoly_nonneg (fun j hj _ ↦ hg.nonneg le_rfl hj) hx
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpow (by positivity)) hg1_nn)

/-- Universal upper bound $P_n^{g_d}(x) \le 2^n (\mathrm{maxPartProduct}(n))^{d - 1} P_n^{g_1}(x)$
for every $g \in \mathbb{D}$, $d \ge 1$, $n \in \mathbb{N}$, and $x \ge 0$. -/
theorem eval_assocPoly_le_two_pow_mul_maxPartProduct {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    {d : ℕ} (hd : 1 ≤ d) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (assocPoly (g d) n).eval x ≤
      (2 : ℝ) ^ n * (maxPartProduct n : ℝ) ^ (d - 1) * (assocPoly (g 1) n).eval x := by
  have h := eval_assocPoly_le_pow_half_mul_maxPartProduct hg hd n hx
  have hpow : (2 : ℝ) ^ (n / 2) ≤ (2 : ℝ) ^ n :=
    pow_le_pow_right₀ (by norm_num) (Nat.div_le_self n 2)
  have hg1_nn : 0 ≤ (assocPoly (g 1) n).eval x :=
    eval_assocPoly_nonneg (fun j hj _ ↦ hg.nonneg le_rfl hj) hx
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hpow (by positivity)) hg1_nn)

private lemma mul_one_add_pow_sub_one_le {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hca : c * a ≤ b) (k : ℕ) :
    c * ((1 + a) ^ k - 1) ≤ (1 + b) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow_le : (1 + a) ^ k ≤ (1 + b) ^ k :=
      pow_le_pow_left₀ (by linarith) (by linarith) k
    have hterm : (c * a) * (1 + a) ^ k ≤ b * (1 + b) ^ k :=
      mul_le_mul hca hpow_le (by positivity) (ha.trans hab)
    calc c * ((1 + a) ^ (k + 1) - 1)
        = c * ((1 + a) ^ k - 1) + (c * a) * (1 + a) ^ k := by rw [pow_succ]; ring
      _ ≤ ((1 + b) ^ k - 1) + b * (1 + b) ^ k := add_le_add ih hterm
      _ = (1 + b) ^ (k + 1) - 1 := by rw [pow_succ]; ring

/-- Universal refined decomposition upper bound for $n \ge 8$, $n \equiv 2 \pmod{3}$, and every
$g \in \mathbb{D}$, $d \ge 1$, $x \ge 0$: the excess over $P_n^{\psi_d}(x)$ is controlled by the
second-largest product $16 \cdot 3^{n' - 2}$ rather than $2 \cdot 3^{n'}$. -/
theorem eval_assocPoly_le_psiSeq_add_decomp_mod_two {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    {d n : ℕ} (hd : 1 ≤ d) (hn : 8 ≤ n) (hmod : n % 3 = 2) {x : ℝ} (hx : 0 ≤ x) :
    (assocPoly (g d) n).eval x ≤
      (assocPoly (psiSeq d) n).eval x +
        ((1 + (((n : ℝ) - 1) / (n : ℝ)) ^ (d - 1)) ^ (n / 2) - 1) *
          (16 * (3 : ℝ) ^ ((n - 2) / 3 - 2)) ^ (d - 1) * (assocPoly (g 1) n).eval x := by
  set n' := (n - 2) / 3
  have hn'2 : 2 ≤ n' := by omega
  have hn_eq : n = 3 * n' + 2 := by omega
  have hn_eq8 : n = 3 * (n' - 2) + 8 := by omega
  have h1n : 1 ≤ n := by omega
  set r : ℝ := (((n : ℝ) - 1) / (n : ℝ)) ^ (d - 1)
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h1n
  have h78_le : (7 / 8 : ℝ) ≤ ((n : ℝ) - 1) / (n : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hn0]
    have hn8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hmax_excess :
      ((1 + (2 / 3 : ℝ) ^ (d - 1)) ^ (n' + 1) - 1) * (2 * (3 : ℝ) ^ n') ^ (d - 1) ≤
        ((1 + r) ^ (n / 2) - 1) * (16 * (3 : ℝ) ^ (n' - 2)) ^ (d - 1) := by
    have h23_le_r : (2 / 3 : ℝ) ^ (d - 1) ≤ r :=
      pow_le_pow_left₀ (by norm_num) (by linarith) (d - 1)
    have hprod_le_r : (9 / 8 : ℝ) ^ (d - 1) * (2 / 3 : ℝ) ^ (d - 1) ≤ r := by
      rw [← mul_pow]
      have h34 : (9 / 8 : ℝ) * (2 / 3) = 3 / 4 := by norm_num
      rw [h34]
      exact pow_le_pow_left₀ (by norm_num) (by linarith) (d - 1)
    have hcomb : (9 / 8 : ℝ) ^ (d - 1) * ((1 + (2 / 3 : ℝ) ^ (d - 1)) ^ (n' + 1) - 1) ≤
        (1 + r) ^ (n / 2) - 1 :=
      (mul_one_add_pow_sub_one_le (by positivity) h23_le_r hprod_le_r (n' + 1)).trans
        (sub_le_sub_right (pow_le_pow_right₀ (by linarith [show 0 ≤ r by positivity]) (by omega)) 1)
    have hscale : (16 * (3 : ℝ) ^ (n' - 2)) ^ (d - 1) * (9 / 8 : ℝ) ^ (d - 1) =
        (2 * (3 : ℝ) ^ n') ^ (d - 1) := by
      rw [← mul_pow]
      congr 1
      have h3 : (3 : ℝ) ^ n' = 9 * (3 : ℝ) ^ (n' - 2) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn'2, pow_add]
        ring
      rw [h3]; ring
    have hmul := mul_le_mul_of_nonneg_left hcomb
      (show 0 ≤ (16 * (3 : ℝ) ^ (n' - 2)) ^ (d - 1) by positivity)
    calc ((1 + (2 / 3 : ℝ) ^ (d - 1)) ^ (n' + 1) - 1) * (2 * (3 : ℝ) ^ n') ^ (d - 1)
        = (16 * (3 : ℝ) ^ (n' - 2)) ^ (d - 1) *
            ((9 / 8 : ℝ) ^ (d - 1) * ((1 + (2 / 3 : ℝ) ^ (d - 1)) ^ (n' + 1) - 1)) := by
          rw [← mul_assoc, hscale]; ring
      _ ≤ (16 * (3 : ℝ) ^ (n' - 2)) ^ (d - 1) * ((1 + r) ^ (n / 2) - 1) := hmul
      _ = ((1 + r) ^ (n / 2) - 1) * (16 * (3 : ℝ) ^ (n' - 2)) ^ (d - 1) := by ring
  refine eval_assocPoly_le_add_of_comp_bound hx fun k M hM ↦ ?_
  have hM' := mem_posCompositionsOfLength_iff.mp hM
  have hg1_nn : 0 ≤ (M.map fun m : ℕ ↦ g 1 m / (m : ℝ)).prod :=
    prod_map_nonneg fun m hm ↦ div_nonneg (hg.nonneg le_rfl (hM'.2.1 m hm)) (Nat.cast_nonneg m)
  by_cases hprod_eq : M.prod = 2 * 3 ^ n'
  · have hM_pos : M ∈ posCompositions (3 * n' + 2) := by
      rw [← hn_eq]; exact mem_posCompositions_iff.mpr hM'.2
    have hperm := (prod_eq_two_mul_three_pow_iff_of_mem_posCompositions hM_pos).mp hprod_eq
    have hparts : ∀ m ∈ M, m = 2 ∨ m = 3 := fun m hm ↦ by
      rcases List.mem_cons.mp (hperm.mem_iff.mp hm) with rfl | hrep
      · exact Or.inl rfl
      · exact Or.inr (List.mem_replicate.mp hrep).2
    have hdecomp := prod_map_div_decomp_bound hg hd hM'.2.1
      (r := (2 / 3 : ℝ) ^ (d - 1)) (by positivity) fun m hm _ ↦ by
        rcases hparts m hm with rfl | rfl <;>
          exact pow_le_pow_left₀ (by norm_num) (by norm_num) (d - 1)
    have hfilt_len : (M.filter fun m ↦ decide (2 ≤ m)).length = n' + 1 := by
      have hfilt_eq : M.filter (fun m ↦ decide (2 ≤ m)) = M :=
        List.filter_eq_self.mpr fun m hm ↦
          decide_eq_true (by rcases hparts m hm with rfl | rfl <;> omega)
      rw [hfilt_eq, hperm.length_eq]; simp
    rw [hfilt_len, hprod_eq] at hdecomp
    have hcast_prod : ((2 * 3 ^ n' : ℕ) : ℝ) = 2 * (3 : ℝ) ^ n' := by push_cast; rfl
    rw [hcast_prod] at hdecomp
    exact hdecomp.trans (add_le_add_right (mul_le_mul_of_nonneg_right hmax_excess hg1_nn) _)
  · have hprod_nat : M.prod ≤ 16 * 3 ^ (n' - 2) := by
      have hmax_eq : maxPartProduct (3 * (n' - 2) + 8) = 2 * 3 ^ n' := by
        rw [show 3 * (n' - 2) + 8 = 3 * n' + 2 by omega, maxPartProduct_three_mul_add_two]
      simpa [secondMaxPartProductModTwo_def] using prod_le_secondMaxPartProductModTwo_of_ne
        (k := n' - 2) (by rw [hM'.2.2, hn_eq8]) (by rw [hmax_eq]; exact hprod_eq)
    exact prod_map_div_decomp_of_sum_eq hg hd h1n hM'.2.1 hM'.2.2 (by exact_mod_cast hprod_nat)

/-- Universal refined $n \equiv 2 \pmod{3}$ ($n \ge 8$) upper bound for every $g \in \mathbb{D}$,
combining `eval_assocPoly_le_psiSeq_add_decomp_mod_two` with `eval_assocPoly_psiSeq_le_improve`. -/
theorem eval_assocPoly_le_improve_universal {g : ℕ → ℕ → ℝ} (hg : MemClassD g)
    {d n : ℕ} (hd : 1 ≤ d) (hn : 8 ≤ n) (hmod : n % 3 = 2) {x : ℝ} (hx : 0 ≤ x) :
    (assocPoly (g d) n).eval x ≤
      (2 * (3 : ℝ) ^ ((n - 2) / 3)) ^ (d - 1) / (((n - 2) / 3).factorial : ℝ) *
          x ^ ((n - 2) / 3 + 1) +
        (1 + (((n : ℝ) - 1) / (n : ℝ)) ^ (d - 1)) ^ (n / 2) *
          (16 * (3 : ℝ) ^ ((n - 2) / 3 - 2)) ^ (d - 1) * (assocPoly (g 1) n).eval x := by
  have hdecomp := eval_assocPoly_le_psiSeq_add_decomp_mod_two hg hd hn hmod hx
  have hpsi := eval_assocPoly_psiSeq_le_improve hd hn hmod hx
  have hmono : (assocPoly (psiSeq 1) n).eval x ≤ (assocPoly (g 1) n).eval x :=
    eval_assocPoly_mono (fun m hm1 _ ↦ ⟨by rw [psiSeq_apply]; positivity, by
      simpa [psiSeq_apply] using hg.natCast_le_one hm1⟩) hx
  have hpsi_le :
      (assocPoly (psiSeq d) n).eval x ≤
        (2 * (3 : ℝ) ^ ((n - 2) / 3)) ^ (d - 1) / (((n - 2) / 3).factorial : ℝ) *
            x ^ ((n - 2) / 3 + 1) +
          (16 * (3 : ℝ) ^ ((n - 2) / 3 - 2)) ^ (d - 1) * (assocPoly (g 1) n).eval x :=
    hpsi.trans (add_le_add_right (mul_le_mul_of_nonneg_left hmono (by positivity)) _)
  linarith

/-! ### Part 4: Concrete counterexamples on `extremalClassDSeq ∈ MemClassD` -/

private lemma sum_Icc_one_succ (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (n + 1), f k = (∑ k ∈ Finset.Icc 1 n, f k) + f (n + 1) :=
  Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1) f

private lemma eval_assocPoly_one_eq (f : ℕ → ℝ) (x : ℝ) :
    (assocPoly f 1).eval x = x * f 1 := by
  rw [eval_assocPoly_succ]; simp

private lemma eval_assocPoly_two_eq (f : ℕ → ℝ) (x : ℝ) :
    (assocPoly f 2).eval x = x / 2 * (f 1 * (x * f 1) + f 2) := by
  rw [eval_assocPoly_succ, sum_Icc_one_succ, Finset.Icc_self, Finset.sum_singleton]
  have h1 : 1 + 1 - 1 = 1 := rfl
  have h2 : 1 + 1 - 2 = 0 := rfl
  rw [h1, h2, eval_assocPoly_one_eq, eval_assocPoly_zero, mul_one]
  ring

private lemma eval_assocPoly_three_eq (f : ℕ → ℝ) (x : ℝ) :
    (assocPoly f 3).eval x =
      x / 3 * (f 1 * (x / 2 * (f 1 * (x * f 1) + f 2)) + f 2 * (x * f 1) + f 3) := by
  rw [eval_assocPoly_succ, sum_Icc_one_succ, sum_Icc_one_succ, Finset.Icc_self,
    Finset.sum_singleton]
  have h1 : 2 + 1 - 1 = 2 := rfl
  have h2 : 2 + 1 - 2 = 1 := rfl
  have h3 : 2 + 1 - 3 = 0 := rfl
  rw [h1, h2, h3, eval_assocPoly_two_eq, eval_assocPoly_one_eq, eval_assocPoly_zero, mul_one]
  ring

private lemma eval_assocPoly_at_one_step {f : ℕ → ℝ} (n : ℕ) :
    (assocPoly f (n + 1)).eval 1 =
      (1 / ((n : ℝ) + 1)) * ∑ k ∈ Finset.Icc 1 (n + 1), f k * (assocPoly f (n + 1 - k)).eval 1 :=
  eval_assocPoly_succ f n 1

private lemma eval_extremalClassDSeq_one_values :
    (assocPoly (extremalClassDSeq 1) 3).eval 1 = 13 / 6 ∧
    (assocPoly (extremalClassDSeq 1) 4).eval 1 = 73 / 24 ∧
    (assocPoly (extremalClassDSeq 1) 5).eval 1 = 167 / 40 ∧
    (assocPoly (extremalClassDSeq 1) 8).eval 1 = 43817 / 4480 := by
  have h1 : (assocPoly (extremalClassDSeq 1) 1).eval 1 = 1 := by
    rw [eval_assocPoly_one_eq, extremalClassDSeq_one_left]; norm_num
  have h2 : (assocPoly (extremalClassDSeq 1) 2).eval 1 = 3 / 2 := by
    rw [eval_assocPoly_two_eq]; simp only [extremalClassDSeq_one_left]; norm_num
  have h3 : (assocPoly (extremalClassDSeq 1) 3).eval 1 = 13 / 6 := by
    rw [eval_assocPoly_three_eq]; simp only [extremalClassDSeq_one_left]; norm_num
  have h4 : (assocPoly (extremalClassDSeq 1) 4).eval 1 = 73 / 24 := by
    rw [eval_assocPoly_at_one_step 3]
    simp only [sum_Icc_one_succ, Finset.Icc_self, Finset.sum_singleton, Nat.reduceAdd,
      Nat.reduceSub, eval_assocPoly_zero, h1, h2, h3, extremalClassDSeq_one_left]
    norm_num
  have h5 : (assocPoly (extremalClassDSeq 1) 5).eval 1 = 167 / 40 := by
    rw [eval_assocPoly_at_one_step 4]
    simp only [sum_Icc_one_succ, Finset.Icc_self, Finset.sum_singleton, Nat.reduceAdd,
      Nat.reduceSub, eval_assocPoly_zero, h1, h2, h3, h4, extremalClassDSeq_one_left]
    norm_num
  have h6 : (assocPoly (extremalClassDSeq 1) 6).eval 1 = 4051 / 720 := by
    rw [eval_assocPoly_at_one_step 5]
    simp only [sum_Icc_one_succ, Finset.Icc_self, Finset.sum_singleton, Nat.reduceAdd,
      Nat.reduceSub, eval_assocPoly_zero, h1, h2, h3, h4, h5, extremalClassDSeq_one_left]
    norm_num
  have h7 : (assocPoly (extremalClassDSeq 1) 7).eval 1 = 37633 / 5040 := by
    rw [eval_assocPoly_at_one_step 6]
    simp only [sum_Icc_one_succ, Finset.Icc_self, Finset.sum_singleton, Nat.reduceAdd,
      Nat.reduceSub, eval_assocPoly_zero, h1, h2, h3, h4, h5, h6, extremalClassDSeq_one_left]
    norm_num
  have h8 : (assocPoly (extremalClassDSeq 1) 8).eval 1 = 43817 / 4480 := by
    rw [eval_assocPoly_at_one_step 7]
    simp only [sum_Icc_one_succ, Finset.Icc_self, Finset.sum_singleton, Nat.reduceAdd,
      Nat.reduceSub, eval_assocPoly_zero, h1, h2, h3, h4, h5, h6, h7, extremalClassDSeq_one_left]
    norm_num
  exact ⟨h3, h4, h5, h8⟩

private lemma eval_extremalClassDSeq_two_values :
    (assocPoly (extremalClassDSeq 2) 3).eval 1 = 49 / 6 ∧
    (assocPoly (extremalClassDSeq 2) 4).eval 1 = 433 / 24 ∧
    (assocPoly (extremalClassDSeq 2) 5).eval 1 = 4621 / 120 ∧
    (assocPoly (extremalClassDSeq 2) 8).eval 1 = 12757249 / 40320 := by
  have hg : ∀ m : ℕ, extremalClassDSeq 2 m = (m : ℝ) ^ 2 + (m : ℝ) * ((m : ℝ) - 1) := fun m ↦ by
    rw [extremalClassDSeq_of_two_le le_rfl]; simp
  have h1 : (assocPoly (extremalClassDSeq 2) 1).eval 1 = 1 := by
    rw [eval_assocPoly_one_eq, hg]; norm_num
  have h2 : (assocPoly (extremalClassDSeq 2) 2).eval 1 = 7 / 2 := by
    rw [eval_assocPoly_two_eq]; simp only [hg]; norm_num
  have h3 : (assocPoly (extremalClassDSeq 2) 3).eval 1 = 49 / 6 := by
    rw [eval_assocPoly_three_eq]; simp only [hg]; norm_num
  have h4 : (assocPoly (extremalClassDSeq 2) 4).eval 1 = 433 / 24 := by
    rw [eval_assocPoly_at_one_step 3]
    simp only [sum_Icc_one_succ, Finset.Icc_self, Finset.sum_singleton, Nat.reduceAdd,
      Nat.reduceSub, eval_assocPoly_zero, h1, h2, h3, hg]
    norm_num
  have h5 : (assocPoly (extremalClassDSeq 2) 5).eval 1 = 4621 / 120 := by
    rw [eval_assocPoly_at_one_step 4]
    simp only [sum_Icc_one_succ, Finset.Icc_self, Finset.sum_singleton, Nat.reduceAdd,
      Nat.reduceSub, eval_assocPoly_zero, h1, h2, h3, h4, hg]
    norm_num
  have h6 : (assocPoly (extremalClassDSeq 2) 6).eval 1 = 57391 / 720 := by
    rw [eval_assocPoly_at_one_step 5]
    simp only [sum_Icc_one_succ, Finset.Icc_self, Finset.sum_singleton, Nat.reduceAdd,
      Nat.reduceSub, eval_assocPoly_zero, h1, h2, h3, h4, h5, hg]
    norm_num
  have h7 : (assocPoly (extremalClassDSeq 2) 7).eval 1 = 809677 / 5040 := by
    rw [eval_assocPoly_at_one_step 6]
    simp only [sum_Icc_one_succ, Finset.Icc_self, Finset.sum_singleton, Nat.reduceAdd,
      Nat.reduceSub, eval_assocPoly_zero, h1, h2, h3, h4, h5, h6, hg]
    norm_num
  have h8 : (assocPoly (extremalClassDSeq 2) 8).eval 1 = 12757249 / 40320 := by
    rw [eval_assocPoly_at_one_step 7]
    simp only [sum_Icc_one_succ, Finset.Icc_self, Finset.sum_singleton, Nat.reduceAdd,
      Nat.reduceSub, eval_assocPoly_zero, h1, h2, h3, h4, h5, h6, h7, hg]
    norm_num
  exact ⟨h3, h4, h5, h8⟩

private lemma eval_extremalClassDSeq_three_eight :
    (assocPoly (extremalClassDSeq 3) 8).eval 1 = 119631569 / 40320 := by
  have hg : ∀ m : ℕ, extremalClassDSeq 3 m = (m : ℝ) ^ 3 + (m : ℝ) * ((m : ℝ) - 1) ^ 2 :=
    fun m ↦ extremalClassDSeq_of_two_le (by decide) m
  have h1 : (assocPoly (extremalClassDSeq 3) 1).eval 1 = 1 := by
    rw [eval_assocPoly_one_eq, hg]; norm_num
  have h2 : (assocPoly (extremalClassDSeq 3) 2).eval 1 = 11 / 2 := by
    rw [eval_assocPoly_two_eq]; simp only [hg]; norm_num
  have h3 : (assocPoly (extremalClassDSeq 3) 3).eval 1 = 109 / 6 := by
    rw [eval_assocPoly_three_eq]; simp only [hg]; norm_num
  have h4 : (assocPoly (extremalClassDSeq 3) 4).eval 1 = 1273 / 24 := by
    rw [eval_assocPoly_at_one_step 3]
    simp only [sum_Icc_one_succ, Finset.Icc_self, Finset.sum_singleton, Nat.reduceAdd,
      Nat.reduceSub, eval_assocPoly_zero, h1, h2, h3, hg]
    norm_num
  have h5 : (assocPoly (extremalClassDSeq 3) 5).eval 1 = 18101 / 120 := by
    rw [eval_assocPoly_at_one_step 4]
    simp only [sum_Icc_one_succ, Finset.Icc_self, Finset.sum_singleton, Nat.reduceAdd,
      Nat.reduceSub, eval_assocPoly_zero, h1, h2, h3, h4, hg]
    norm_num
  have h6 : (assocPoly (extremalClassDSeq 3) 6).eval 1 = 301291 / 720 := by
    rw [eval_assocPoly_at_one_step 5]
    simp only [sum_Icc_one_succ, Finset.Icc_self, Finset.sum_singleton, Nat.reduceAdd,
      Nat.reduceSub, eval_assocPoly_zero, h1, h2, h3, h4, h5, hg]
    norm_num
  have h7 : (assocPoly (extremalClassDSeq 3) 7).eval 1 = 5688481 / 5040 := by
    rw [eval_assocPoly_at_one_step 6]
    simp only [sum_Icc_one_succ, Finset.Icc_self, Finset.sum_singleton, Nat.reduceAdd,
      Nat.reduceSub, eval_assocPoly_zero, h1, h2, h3, h4, h5, h6, hg]
    norm_num
  rw [eval_assocPoly_at_one_step 7]
  simp only [sum_Icc_one_succ, Finset.Icc_self, Finset.sum_singleton, Nat.reduceAdd,
    Nat.reduceSub, eval_assocPoly_zero, h1, h2, h3, h4, h5, h6, h7, hg]
  norm_num

/-- Concrete counterexample at $n = 3$ ($n \equiv 0 \pmod{3}$), $d = 2$, $x = 1$:
`extremalClassDSeq ∈ MemClassD` strictly violates the bound $P_3^{g_2}(1) \le 3 P_3^{g_1}(1)$
($49 / 6 > 39 / 6$). -/
theorem counterexample_mod_three_eq_zero_at_three :
    (3 : ℝ) ^ ((2 - 1) * (3 / 3)) * (assocPoly (extremalClassDSeq 1) 3).eval 1 <
      (assocPoly (extremalClassDSeq 2) 3).eval 1 := by
  rw [eval_extremalClassDSeq_one_values.1, eval_extremalClassDSeq_two_values.1]
  norm_num

/-- Concrete counterexample at $n = 4$ ($n \equiv 1 \pmod{3}$), $d = 2$, $x = 1$:
`extremalClassDSeq ∈ MemClassD` strictly violates the bound $P_4^{g_2}(1) \le 4 P_4^{g_1}(1)$
($433 / 24 > 292 / 24$). -/
theorem counterexample_mod_three_eq_one_at_four :
    (4 * (3 : ℝ) ^ ((4 - 4) / 3)) ^ (2 - 1) * (assocPoly (extremalClassDSeq 1) 4).eval 1 <
      (assocPoly (extremalClassDSeq 2) 4).eval 1 := by
  rw [eval_extremalClassDSeq_one_values.2.1, eval_extremalClassDSeq_two_values.2.1]
  norm_num

/-- Concrete counterexample at $n = 5$ ($n \equiv 2 \pmod{3}$), $d = 2$, $x = 1$:
`extremalClassDSeq ∈ MemClassD` strictly violates the bound $P_5^{g_2}(1) \le 6 P_5^{g_1}(1)$
($4621 / 120 > 3006 / 120$). -/
theorem counterexample_mod_three_eq_two_at_five :
    (2 * (3 : ℝ) ^ ((5 - 2) / 3)) ^ (2 - 1) * (assocPoly (extremalClassDSeq 1) 5).eval 1 <
      (assocPoly (extremalClassDSeq 2) 5).eval 1 := by
  rw [eval_extremalClassDSeq_one_values.2.2.1, eval_extremalClassDSeq_two_values.2.2.1]
  norm_num

/-- Concrete counterexample to the refined $n \equiv 2 \pmod{3}$ bound at $n = 8$, $d = 2$,
$x = 1$ on `extremalClassDSeq ∈ MemClassD` ($12757249 / 40320 > 46337 / 280$). -/
theorem counterexample_improve_at_eight_d_two :
    (2 * (3 : ℝ) ^ ((8 - 2) / 3)) ^ (2 - 1) / (((8 - 2) / 3).factorial : ℝ) *
        (1 : ℝ) ^ ((8 - 2) / 3 + 1) +
      (16 * (3 : ℝ) ^ ((8 - 2) / 3 - 2)) ^ (2 - 1) *
        (assocPoly (extremalClassDSeq 1) 8).eval 1 <
      (assocPoly (extremalClassDSeq 2) 8).eval 1 := by
  rw [eval_extremalClassDSeq_one_values.2.2.2, eval_extremalClassDSeq_two_values.2.2.2]
  norm_num [Nat.factorial]

/-- Concrete counterexample to the refined $n \equiv 2 \pmod{3}$ bound at $n = 8$, $d = 3$,
$x = 1$ on `extremalClassDSeq ∈ MemClassD` ($119631569 / 40320 > 93304 / 35$). -/
theorem counterexample_improve_at_eight_d_three :
    (2 * (3 : ℝ) ^ ((8 - 2) / 3)) ^ (3 - 1) / (((8 - 2) / 3).factorial : ℝ) *
        (1 : ℝ) ^ ((8 - 2) / 3 + 1) +
      (16 * (3 : ℝ) ^ ((8 - 2) / 3 - 2)) ^ (3 - 1) *
        (assocPoly (extremalClassDSeq 1) 8).eval 1 <
      (assocPoly (extremalClassDSeq 3) 8).eval 1 := by
  rw [eval_extremalClassDSeq_one_values.2.2.2, eval_extremalClassDSeq_three_eight]
  norm_num [Nat.factorial]

/-- Infinite family of counterexamples at $n = 3$ for every $d \ge 2$ at $x = 2^{-(d + 1)}$:
`extremalClassDSeq ∈ MemClassD` strictly violates the bound $P_3^{g_d}(x) \le 3^{d - 1}
P_3^{g_1}(x)$ for arbitrarily large $d$. -/
theorem counterexample_mod_three_eq_zero_at_three_forall_d {d : ℕ} (hd : 2 ≤ d) :
    (3 : ℝ) ^ ((d - 1) * (3 / 3)) *
        (assocPoly (extremalClassDSeq 1) 3).eval ((2 : ℝ) ^ (-(d + 1 : ℤ))) <
      (assocPoly (extremalClassDSeq d) 3).eval ((2 : ℝ) ^ (-(d + 1 : ℤ))) := by
  set x : ℝ := (2 : ℝ) ^ (-(d + 1 : ℤ))
  have hx_eq : x = 1 / (2 : ℝ) ^ (d + 1) := by
    dsimp only [x]
    have hcast : -((d : ℤ) + 1) = -((d + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast, zpow_neg, zpow_natCast, one_div]
  have hx_pos : 0 < x := by rw [hx_eq]; positivity
  have hx_le_one : x ≤ 1 := by
    rw [hx_eq, div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have hp1 : (assocPoly (extremalClassDSeq 1) 3).eval x = x + x ^ 2 + x ^ 3 / 6 := by
    rw [eval_assocPoly_three_eq]; simp only [extremalClassDSeq_one_left]; ring
  have hgd1 : extremalClassDSeq d 1 = 1 := memClassD_extremalClassDSeq.apply_one (by omega)
  have hgd2 : extremalClassDSeq d 2 = (2 : ℝ) ^ d + 2 := by
    rw [extremalClassDSeq_of_two_le hd]; norm_num
  have hgd3 : extremalClassDSeq d 3 = (3 : ℝ) ^ d + 3 * (2 : ℝ) ^ (d - 1) := by
    rw [extremalClassDSeq_of_two_le hd]; norm_num
  have hpow3 : (3 : ℝ) ^ d = 3 * (3 : ℝ) ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), pow_succ']
  have hpow2 : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), pow_succ']
  have hpd : (assocPoly (extremalClassDSeq d) 3).eval x =
      ((3 : ℝ) ^ (d - 1) + (2 : ℝ) ^ (d - 1)) * x +
        ((2 : ℝ) ^ (d - 1) + 1) * x ^ 2 + x ^ 3 / 6 := by
    rw [eval_assocPoly_three_eq, hgd1, hgd2, hgd3, hpow3, hpow2]; ring
  have h3_lt : (3 : ℝ) ^ (d - 1) < (2 : ℝ) ^ d * (2 : ℝ) ^ (d - 1) := by
    have h4 : (3 : ℝ) ^ (d - 1) ≤ (4 : ℝ) ^ (d - 1) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) (d - 1)
    have h24 : (2 : ℝ) ^ d * (2 : ℝ) ^ (d - 1) = 2 * (4 : ℝ) ^ (d - 1) := by
      rw [hpow2]
      calc 2 * (2 : ℝ) ^ (d - 1) * (2 : ℝ) ^ (d - 1)
          = 2 * ((2 : ℝ) * 2) ^ (d - 1) := by rw [mul_pow]; ring
        _ = 2 * (4 : ℝ) ^ (d - 1) := by norm_num
    rw [h24]
    have hpos4 : (0 : ℝ) < (4 : ℝ) ^ (d - 1) := by positivity
    linarith
  have h2x : 2 * (3 : ℝ) ^ (d - 1) * x < (2 : ℝ) ^ (d - 1) := by
    rw [hx_eq, pow_succ]
    have hden : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have hsimp : 2 * (3 : ℝ) ^ (d - 1) * (1 / ((2 : ℝ) ^ d * 2)) =
        (3 : ℝ) ^ (d - 1) / (2 : ℝ) ^ d := by field_simp
    rw [hsimp, div_lt_iff₀ hden]
    linarith
  have hquad : (3 : ℝ) ^ (d - 1) * (x ^ 2 + x ^ 3 / 6) ≤ 2 * (3 : ℝ) ^ (d - 1) * x ^ 2 := by
    have hx3 : x ^ 3 / 6 ≤ x ^ 2 := by nlinarith
    have h3nn : (0 : ℝ) ≤ (3 : ℝ) ^ (d - 1) := by positivity
    nlinarith
  have hmain : (3 : ℝ) ^ (d - 1) * (x ^ 2 + x ^ 3 / 6) < (2 : ℝ) ^ (d - 1) * x := by
    have := mul_lt_mul_of_pos_right h2x hx_pos
    linarith
  have hpos_extra : 0 ≤ ((2 : ℝ) ^ (d - 1) + 1) * x ^ 2 + x ^ 3 / 6 := by positivity
  simp only [Nat.div_self (by decide : 0 < 3), mul_one]
  rw [hp1, hpd]
  linarith

end Papers.arxiv_2207_09409
