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
public import Papers.arxiv_2207_00832.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Substitution Channel and Ball Intersections for Balanced Words

Formalizes Section 2.1 of Wu and Zhang (`arXiv:2207.00832v1`), covering central binomial bounds,
single-substitution ball intersections, Graham–Sloane and Johnson single-read bounds, and optimal
redundancy under $B^{\mathrm{S}}$.

## Main declarations

- `Papers.arxiv_2207_00832.centralBinom_lower_bound`, `centralBinom_upper_bound`:
  $\frac{2^n}{\sqrt{2n}} \le \binom{n}{n/2} \le \frac{2^n}{\sqrt{n}}$ for even $n \ge 2$.
- `Papers.arxiv_2207_00832.card_ballS_inter_eq_two`, `card_ballS_inter_eq_zero`:
  $|B^{\mathrm{S}}(\mathbf{x}) \cap B^{\mathrm{S}}(\mathbf{y})|$ for distinct $\mathbf{x},
  \mathbf{y} \in U_n$.
- `Papers.arxiv_2207_00832.grahamSloane_real_lower_bound`, `johnson_real_upper_bound`:
  bounds on $\max\{|\mathcal{C}| : \mathcal{C} \subseteq U_n,\ \nu(\mathcal{C}; B^{\mathrm{S}})
  < 1\}$.
- `Papers.arxiv_2207_00832.optBalancedRedundancy_S_isBigO`,
  `optBalancedRedundancy_S_eq_balancedSpaceRedundancy`: optimal redundancy $\rho_b(n, N;
  B^{\mathrm{S}})$.

## Source correspondence

- `main.tex:228-231`: central binomial coefficient estimates.
- `main.tex:236-254`: Graham–Sloane lower bound and Agrell–Vardy–Zeger
  upper bound for $N = 1$ under $B^{\mathrm{S}}$.
- `main.tex:258-266`: intersection size of $B^{\mathrm{S}}$ balls.
- `main.tex:271-279`: optimal redundancy $\rho_b(n, N; B^{\mathrm{S}})$.
-/

public section

namespace Papers.arxiv_2207_00832

open Finset

/-! ### Central binomial estimates -/

private theorem choose_two_mul_succ (k : ℕ) :
    (2 * (k + 1)).choose (k + 1) * (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
  have h1 : (2 * k).choose (k + 1) * (k + 1) = (2 * k).choose k * k := by
    have h := Nat.choose_succ_right_eq (2 * k) k
    rwa [show 2 * k - k = k by omega] at h
  have h2 : (2 * k + 1).choose (k + 1) = (2 * k).choose k + (2 * k).choose (k + 1) :=
    Nat.choose_succ_succ (2 * k) k
  have h3 : (2 * k + 1).choose (k + 1) * (k + 1) = (2 * k + 1).choose k * (k + 1) := by
    have h := Nat.choose_succ_right_eq (2 * k + 1) k
    rwa [show 2 * k + 1 - k = k + 1 by omega] at h
  have h4 : (2 * k + 2).choose (k + 1) = (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) :=
    Nat.choose_succ_succ (2 * k + 1) k
  have h5 : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [h5]
  nlinarith

private theorem centralBinom_induction (k : ℕ) (hk : 1 ≤ k) :
    (2 : ℝ) ^ (2 * k) / Real.sqrt (4 * (k : ℝ)) ≤ ((2 * k).choose k : ℝ) ∧
      ((2 * k).choose k : ℝ) ≤ (2 : ℝ) ^ (2 * k) / Real.sqrt (2 * (k : ℝ) + 1) := by
  induction k, hk using Nat.le_induction with
  | base =>
    constructor
    · norm_num [Nat.choose_two_right]
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    · norm_num [Nat.choose_two_right]
      rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      have hsq : Real.sqrt 3 ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hrec : ((2 * (k + 1)).choose (k + 1) : ℝ) =
        2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) / ((k : ℝ) + 1) := by
      have hnat : (((2 * (k + 1)).choose (k + 1) * (k + 1) : ℕ) : ℝ) =
          ((2 * (2 * k + 1) * (2 * k).choose k : ℕ) : ℝ) := by
        exact_mod_cast choose_two_mul_succ k
      push_cast at hnat
      rw [eq_div_iff (by linarith)]
      linarith
    have hpow : (2 : ℝ) ^ (2 * (k + 1)) = 4 * (2 : ℝ) ^ (2 * k) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      ring
    constructor
    · rw [hrec]
      have hmul :
          2 * (2 * (k : ℝ) + 1) * ((2 : ℝ) ^ (2 * k) / Real.sqrt (4 * (k : ℝ))) /
              ((k : ℝ) + 1) ≤
            2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) / ((k : ℝ) + 1) := by
        gcongr
        exact ih.1
      refine le_trans ?_ hmul
      have hs1 : (0 : ℝ) < Real.sqrt (4 * (k : ℝ)) := Real.sqrt_pos.mpr (by linarith)
      have hs2 : (0 : ℝ) < Real.sqrt (4 * ((k + 1 : ℕ) : ℝ)) := by
        refine Real.sqrt_pos.mpr ?_
        push_cast; linarith
      rw [div_le_div_iff₀ hs2 hk1_pos, hpow]
      suffices hcore :
          2 * ((k : ℝ) + 1) * Real.sqrt (4 * (k : ℝ)) ≤
            (2 * (k : ℝ) + 1) * Real.sqrt (4 * ((k + 1 : ℕ) : ℝ)) by
        have h2k_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by positivity
        have hstep :
            (2 : ℝ) ^ (2 * k) * (2 * ((k : ℝ) + 1) * Real.sqrt (4 * (k : ℝ))) ≤
              (2 : ℝ) ^ (2 * k) * ((2 * (k : ℝ) + 1) * Real.sqrt (4 * ((k + 1 : ℕ) : ℝ))) := by
          gcongr
        calc
          4 * (2 : ℝ) ^ (2 * k) * ((k : ℝ) + 1) =
              2 * ((2 : ℝ) ^ (2 * k) * (2 * ((k : ℝ) + 1)) * Real.sqrt (4 * (k : ℝ)) /
                Real.sqrt (4 * (k : ℝ))) := by
            rw [mul_div_cancel_right₀ _ hs1.ne']
            ring
          _ = 2 * ((2 : ℝ) ^ (2 * k) * (2 * ((k : ℝ) + 1) * Real.sqrt (4 * (k : ℝ)))) /
                Real.sqrt (4 * (k : ℝ)) := by
            ring
          _ ≤ 2 * ((2 : ℝ) ^ (2 * k) *
                ((2 * (k : ℝ) + 1) * Real.sqrt (4 * ((k + 1 : ℕ) : ℝ)))) /
                Real.sqrt (4 * (k : ℝ)) := by
            gcongr
          _ = 2 * (2 * (k : ℝ) + 1) * ((2 : ℝ) ^ (2 * k) / Real.sqrt (4 * (k : ℝ))) *
                Real.sqrt (4 * ((k + 1 : ℕ) : ℝ)) := by
            ring
      have hsq1 : 2 * ((k : ℝ) + 1) = Real.sqrt ((2 * ((k : ℝ) + 1)) ^ 2) :=
        (Real.sqrt_sq (by linarith)).symm
      have hsq2 : 2 * (k : ℝ) + 1 = Real.sqrt ((2 * (k : ℝ) + 1) ^ 2) :=
        (Real.sqrt_sq (by linarith)).symm
      rw [hsq1, hsq2, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      push_cast
      nlinarith
    · rw [hrec]
      have hmul :
          2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) / ((k : ℝ) + 1) ≤
            2 * (2 * (k : ℝ) + 1) * ((2 : ℝ) ^ (2 * k) / Real.sqrt (2 * (k : ℝ) + 1)) /
              ((k : ℝ) + 1) := by
        gcongr
        exact ih.2
      refine le_trans hmul ?_
      have hs1 : (0 : ℝ) < Real.sqrt (2 * (k : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
      have hs2 : (0 : ℝ) < Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) + 1) := by
        refine Real.sqrt_pos.mpr ?_
        push_cast; linarith
      rw [div_le_div_iff₀ hk1_pos hs2, hpow]
      suffices hcore :
          (2 * (k : ℝ) + 1) * Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) + 1) ≤
            2 * ((k : ℝ) + 1) * Real.sqrt (2 * (k : ℝ) + 1) by
        have h2k_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by positivity
        have hstep :
            (2 : ℝ) ^ (2 * k) * ((2 * (k : ℝ) + 1) * Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) + 1)) ≤
              (2 : ℝ) ^ (2 * k) * (2 * ((k : ℝ) + 1) * Real.sqrt (2 * (k : ℝ) + 1)) := by
          gcongr
        calc
          2 * (2 * (k : ℝ) + 1) * ((2 : ℝ) ^ (2 * k) / Real.sqrt (2 * (k : ℝ) + 1)) *
              Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) + 1) =
            2 * ((2 : ℝ) ^ (2 * k) *
              ((2 * (k : ℝ) + 1) * Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) + 1))) /
              Real.sqrt (2 * (k : ℝ) + 1) := by
            ring
          _ ≤ 2 * ((2 : ℝ) ^ (2 * k) * (2 * ((k : ℝ) + 1) * Real.sqrt (2 * (k : ℝ) + 1))) /
                Real.sqrt (2 * (k : ℝ) + 1) := by
            gcongr
          _ = 2 * ((2 : ℝ) ^ (2 * k) * (2 * ((k : ℝ) + 1)) * Real.sqrt (2 * (k : ℝ) + 1) /
                Real.sqrt (2 * (k : ℝ) + 1)) := by
            ring
          _ = 4 * (2 : ℝ) ^ (2 * k) * ((k : ℝ) + 1) := by
            rw [mul_div_cancel_right₀ _ hs1.ne']
            ring
      have hsq1 : 2 * (k : ℝ) + 1 = Real.sqrt ((2 * (k : ℝ) + 1) ^ 2) :=
        (Real.sqrt_sq (by linarith)).symm
      have hsq2 : 2 * ((k : ℝ) + 1) = Real.sqrt ((2 * ((k : ℝ) + 1)) ^ 2) :=
        (Real.sqrt_sq (by linarith)).symm
      rw [hsq1, hsq2, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      push_cast
      nlinarith

/-- Lower bound $\frac{2^n}{\sqrt{2n}} \le \binom{n}{n/2}$ for all even $n \ge 2$. -/
theorem centralBinom_lower_bound {n : ℕ} (heven : Even n) (hn : 2 ≤ n) :
    (2 : ℝ) ^ n / Real.sqrt (2 * (n : ℝ)) ≤ (n.choose (n / 2) : ℝ) := by
  obtain ⟨k, rfl⟩ := heven
  have hk : 1 ≤ k := by omega
  have hdiv : (k + k) / 2 = k := by omega
  have h2k : k + k = 2 * k := by omega
  rw [hdiv, h2k]
  have hcast : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
  rw [hcast, show 2 * (2 * (k : ℝ)) = 4 * (k : ℝ) by ring]
  exact (centralBinom_induction k hk).1

/-- Upper bound $\binom{n}{n/2} \le \frac{2^n}{\sqrt{n}}$ for all even $n \ge 2$. -/
theorem centralBinom_upper_bound {n : ℕ} (heven : Even n) (hn : 2 ≤ n) :
    (n.choose (n / 2) : ℝ) ≤ (2 : ℝ) ^ n / Real.sqrt (n : ℝ) := by
  obtain ⟨k, rfl⟩ := heven
  have hk : 1 ≤ k := by omega
  have hdiv : (k + k) / 2 = k := by omega
  have h2k : k + k = 2 * k := by omega
  rw [hdiv, h2k]
  have hcast : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
  rw [hcast]
  refine le_trans (centralBinom_induction k hk).2 ?_
  gcongr
  linarith

/-- Central binomial bounds $\frac{2^n}{\sqrt{2n}} \le \binom{n}{n/2} \le \frac{2^n}{\sqrt{n}}$
for all even $n \ge 2$. -/
theorem centralBinom_bounds {n : ℕ} (heven : Even n) (hn : 2 ≤ n) :
    (2 : ℝ) ^ n / Real.sqrt (2 * (n : ℝ)) ≤ (n.choose (n / 2) : ℝ) ∧
      (n.choose (n / 2) : ℝ) ≤ (2 : ℝ) ^ n / Real.sqrt (n : ℝ) :=
  ⟨centralBinom_lower_bound heven hn, centralBinom_upper_bound heven hn⟩

/-! ### Single-substitution error-ball intersection -/

private theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hlt : a.val < 2 := ZMod.val_lt a
  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
  · left
    exact (ZMod.val_eq_zero a).mp (by omega)
  · right
    have hcast : a = ((a.val : ℕ) : ZMod 2) := (ZMod.natCast_zmod_val a).symm
    rw [hcast, h1]
    norm_num

private theorem hammingNorm_add_hammingNorm_eq {n : ℕ} (x y : Fin n → ZMod 2) :
    hammingNorm x + hammingNorm y =
      hammingDist x y + 2 * (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0 ∧ y i ≠ 0).card := by
  simp only [hammingNorm, hammingDist, Finset.card_filter, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases zmod2_cases (x i) with hx | hx <;> rcases zmod2_cases (y i) with hy | hy <;>
    simp [hx, hy]

/-- Any two balanced binary words of length $n$ have even Hamming distance. -/
theorem even_hammingDist_of_mem_balancedWords {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) : Even (hammingDist x y) := by
  rw [mem_balancedWords] at hx hy
  have hsum := hammingNorm_add_hammingNorm_eq x y
  rw [hx, hy] at hsum
  exact ⟨n / 2 - (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0 ∧ y i ≠ 0).card, by omega⟩

/-- Any two distinct balanced binary words of length $n$ have Hamming distance at least $2$. -/
theorem two_le_hammingDist_of_mem_balancedWords {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ balancedWords n) (hy : y ∈ balancedWords n) (hxy : x ≠ y) :
    2 ≤ hammingDist x y := by
  have hpos : 0 < hammingDist x y := hammingDist_pos.mpr hxy
  obtain ⟨k, hk⟩ := even_hammingDist_of_mem_balancedWords hx hy
  omega

private theorem hammingDist_update_ne {n : ℕ} (x : Fin n → ZMod 2) {i : Fin n} {b : ZMod 2}
    (hb : x i ≠ b) : hammingDist x (Function.update x i b) = 1 := by
  have hset : (Finset.univ.filter fun k : Fin n ↦ x k ≠ Function.update x i b k) = {i} := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_singleton, Function.update_apply]
    split_ifs with h
    · subst h
      simp [hb]
    · simp [h]
  rw [hammingDist, hset, card_singleton]

private theorem hammingDist_eq_one_of_two_diff {n : ℕ} {x y : Fin n → ZMod 2} {i j : Fin n}
    (hij : i ≠ j) (hdiff : (Finset.univ.filter fun k : Fin n ↦ x k ≠ y k) = {i, j}) :
    hammingDist y (Function.update x i (y i)) = 1 := by
  have hset :
      (Finset.univ.filter fun k : Fin n ↦ y k ≠ Function.update x i (y i) k) = {j} := by
    ext k
    have hk_iff : x k ≠ y k ↔ k = i ∨ k = j := by
      have := Finset.ext_iff.mp hdiff k
      simpa using this
    simp only [mem_filter, mem_univ, true_and, mem_singleton, Function.update_apply]
    split_ifs with hki
    · simp [hki, hij]
    · by_cases hkj : k = j
      · have hxj : x j ≠ y j := by
          have := hk_iff.mpr (Or.inr hkj)
          rwa [hkj] at this
        simp [hkj, hxj.symm]
      · have hxyk : x k = y k := by
          by_contra hne
          rcases hk_iff.mp hne with h1 | h2
          · exact hki h1
          · exact hkj h2
        simp [hkj, hxyk]
  rw [hammingDist, hset, card_singleton]

/-- If $d_{\mathrm{H}}(\mathbf{x}, \mathbf{y}) = 2$, then
$|B^{\mathrm{S}}(\mathbf{x}) \cap B^{\mathrm{S}}(\mathbf{y})| = 2$. -/
theorem card_ballS_inter_eq_two {n : ℕ} {x y : Fin n → ZMod 2} (hdist : hammingDist x y = 2) :
    (ballS x ∩ ballS y).card = 2 := by
  have hcard2 : (Finset.univ.filter fun k : Fin n ↦ x k ≠ y k).card = 2 := hdist
  obtain ⟨i, j, hij, hdiff⟩ := Finset.card_eq_two.mp hcard2
  have hdiff_swap : (Finset.univ.filter fun k : Fin n ↦ x k ≠ y k) = {j, i} := by
    rw [Finset.pair_comm]; exact hdiff
  have hxi : x i ≠ y i := by
    have hmem := Finset.ext_iff.mp hdiff i
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, true_or,
      iff_true] at hmem
    exact hmem
  have hxj : x j ≠ y j := by
    have hmem := Finset.ext_iff.mp hdiff j
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, or_true,
      iff_true] at hmem
    exact hmem
  have hset : ballS x ∩ ballS y = {Function.update x i (y i), Function.update x j (y j)} := by
    ext z
    simp only [mem_inter, mem_ballS, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hxz, hyz⟩
      have hxy : x ≠ y := fun h ↦ by simp [h] at hdist
      have hxz1 : hammingDist x z = 1 := by
        have hpos : 0 < hammingDist x z := by
          rw [hammingDist_pos]
          rintro rfl
          linarith [hammingDist_comm y x]
        omega
      have hyz1 : hammingDist y z = 1 := by
        have hpos : 0 < hammingDist y z := by
          rw [hammingDist_pos]
          rintro rfl
          linarith
        omega
      have hzk_eq : ∀ k : Fin n, k ≠ i → k ≠ j → z k = x k := by
        intro k hki hkj
        by_contra hne
        have hsubx :
            ({k, i, j} : Finset (Fin n)) ⊆
              Finset.univ.filter fun m : Fin n ↦ x m ≠ z m ∨ y m ≠ z m := by
          intro m hm
          simp only [mem_insert, mem_singleton] at hm
          simp only [mem_filter, mem_univ, true_and]
          rcases hm with hmk | hmi | hmj
          · rw [hmk]; exact Or.inl (Ne.symm hne)
          · rw [hmi]
            by_cases hzi : x i = z i
            · exact Or.inr (fun h ↦ hxi (hzi.trans h.symm))
            · exact Or.inl hzi
          · rw [hmj]
            by_cases hzj : x j = z j
            · exact Or.inr (fun h ↦ hxj (hzj.trans h.symm))
            · exact Or.inl hzj
        have hcard_union :
            (Finset.univ.filter fun m : Fin n ↦ x m ≠ z m ∨ y m ≠ z m).card ≤
              hammingDist x z + hammingDist y z := by
          calc
            (Finset.univ.filter fun m : Fin n ↦ x m ≠ z m ∨ y m ≠ z m).card =
                ((Finset.univ.filter fun m : Fin n ↦ x m ≠ z m) ∪
                  (Finset.univ.filter fun m : Fin n ↦ y m ≠ z m)).card := by
              congr 1; ext m; simp
            _ ≤ hammingDist x z + hammingDist y z := Finset.card_union_le _ _
        have hcard3 : ({k, i, j} : Finset (Fin n)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hij]
          simp [hki, hkj]
        have hle := Finset.card_le_card hsubx
        omega
      by_cases hzi : z i = x i
      · right
        ext k
        simp only [Function.update_apply]
        split_ifs with hkj
        · rw [hkj]
          by_cases hzj : z j = y j
          · exact hzj
          · exfalso
            have hzx : z = x := by
              ext m
              by_cases hmi : m = i
              · rw [hmi]; exact hzi
              · by_cases hmj : m = j
                · rw [hmj]
                  rcases zmod2_cases (z j) with h | h <;> rcases zmod2_cases (x j) with hx | hx <;>
                    rcases zmod2_cases (y j) with hy | hy <;> simp_all
                · exact hzk_eq m hmi hmj
            rw [hzx] at hxz1
            simp at hxz1
        · by_cases hki : k = i
          · rw [hki]; exact hzi
          · exact hzk_eq k hki hkj
      · left
        have hzi_y : z i = y i := by
          rcases zmod2_cases (z i) with h | h <;> rcases zmod2_cases (x i) with hx | hx <;>
            rcases zmod2_cases (y i) with hy | hy <;> simp_all
        ext k
        simp only [Function.update_apply]
        split_ifs with hki
        · rw [hki]; exact hzi_y
        · by_cases hkj : k = j
          · rw [hkj]
            by_cases hzj : z j = x j
            · exact hzj
            · exfalso
              have hzy : z = y := by
                ext m
                by_cases hmi : m = i
                · rw [hmi]; exact hzi_y
                · by_cases hmj : m = j
                  · rw [hmj]
                    rcases zmod2_cases (z j) with h | h <;>
                      rcases zmod2_cases (x j) with hx | hx <;>
                      rcases zmod2_cases (y j) with hy | hy <;> simp_all
                  · rw [hzk_eq m hmi hmj]
                    have hmem := Finset.ext_iff.mp hdiff m
                    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, hmi,
                      hmj, or_self, iff_false, not_not] at hmem
                    exact hmem
              rw [hzy] at hyz1
              simp at hyz1
          · exact hzk_eq k hki hkj
    · rintro (rfl | rfl)
      · exact ⟨by rw [hammingDist_update_ne x hxi],
          by rw [hammingDist_eq_one_of_two_diff hij hdiff]⟩
      · exact ⟨by rw [hammingDist_update_ne x hxj],
          by rw [hammingDist_eq_one_of_two_diff hij.symm hdiff_swap]⟩
  rw [hset, Finset.card_pair]
  intro heq
  have hval := congr_fun heq i
  simp [hij] at hval
  exact hxi hval.symm

/-- If $d_{\mathrm{H}}(\mathbf{x}, \mathbf{y}) \ge 4$, then
$|B^{\mathrm{S}}(\mathbf{x}) \cap B^{\mathrm{S}}(\mathbf{y})| = 0$. -/
theorem card_ballS_inter_eq_zero {n : ℕ} {x y : Fin n → ZMod 2} (hdist : 4 ≤ hammingDist x y) :
    (ballS x ∩ ballS y).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro z hz
  simp only [mem_inter, mem_ballS] at hz
  have htri := hammingDist_triangle x z y
  rw [hammingDist_comm z y] at htri
  omega

/-- For any two distinct balanced words $\mathbf{x}, \mathbf{y} \in U_n$,
$|B^{\mathrm{S}}(\mathbf{x}) \cap B^{\mathrm{S}}(\mathbf{y})| \le 2$. -/
theorem card_ballS_inter_le_two {n : ℕ} {x y : Fin n → ZMod 2} (hx : x ∈ balancedWords n)
    (hy : y ∈ balancedWords n) (hxy : x ≠ y) : (ballS x ∩ ballS y).card ≤ 2 := by
  have h2 := two_le_hammingDist_of_mem_balancedWords hx hy hxy
  obtain ⟨k, hk⟩ := even_hammingDist_of_mem_balancedWords hx hy
  rcases Nat.eq_or_lt_of_le h2 with hdist2 | hdist_gt
  · rw [card_ballS_inter_eq_two hdist2.symm]
  · rw [card_ballS_inter_eq_zero (by omega)]
    omega

/-! ### Single-substitution single-read bounds -/

private def gsSyndrome {n : ℕ} (x : Fin n → ZMod 2) : ℕ :=
  ∑ i : Fin n, i.val * (x i).val

private def gsResidueClass (n : ℕ) (a : Fin n) : Finset (Fin n → ZMod 2) :=
  (balancedWords n).filter fun x ↦ gsSyndrome x % n = a.val

private theorem gsResidueClass_isCode {n : ℕ} (a : Fin n) :
    IsBalancedReconstructionCode n 1 .S (gsResidueClass n a) := by
  rw [isBalancedReconstructionCode_iff (by omega)]
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro x hx y hy hxy
  simp only [gsResidueClass, mem_filter] at hx hy
  simp only [EditChannel.ballInterCard_S]
  have h2 := two_le_hammingDist_of_mem_balancedWords hx.1 hy.1 hxy
  obtain ⟨k, hk⟩ := even_hammingDist_of_mem_balancedWords hx.1 hy.1
  suffices hne2 : hammingDist x y ≠ 2 by
    rw [card_ballS_inter_eq_zero (by omega)]
    omega
  intro hdist2
  have hcard2 : (Finset.univ.filter fun m : Fin n ↦ x m ≠ y m).card = 2 := hdist2
  obtain ⟨i, j, hij, hdiff⟩ := Finset.card_eq_two.mp hcard2
  have hxy_eq : ∀ m : Fin n, m ≠ i → m ≠ j → x m = y m := by
    intro m hmi hmj
    have hmem := Finset.ext_iff.mp hdiff m
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, hmi, hmj, or_self,
      iff_false, not_not] at hmem
    exact hmem
  have hsum_x : gsSyndrome x =
      i.val * (x i).val + j.val * (x j).val +
        ∑ m ∈ (Finset.univ.erase i).erase j, m.val * (x m).val := by
    unfold gsSyndrome
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    ring
  have hsum_y : gsSyndrome y =
      i.val * (y i).val + j.val * (y j).val +
        ∑ m ∈ (Finset.univ.erase i).erase j, m.val * (y m).val := by
    unfold gsSyndrome
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    ring
  have htail_eq :
      (∑ m ∈ (Finset.univ.erase i).erase j, m.val * (x m).val) =
        ∑ m ∈ (Finset.univ.erase i).erase j, m.val * (y m).val := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp only [mem_erase] at hm
    rw [hxy_eq m hm.2.1 hm.1]
  have hwt_x : hammingNorm x =
      (if x i ≠ 0 then 1 else 0) + (if x j ≠ 0 then 1 else 0) +
        (((Finset.univ.erase i).erase j).filter fun m ↦ x m ≠ 0).card := by
    simp only [hammingNorm, Finset.card_filter]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    ring
  have hwt_y : hammingNorm y =
      (if y i ≠ 0 then 1 else 0) + (if y j ≠ 0 then 1 else 0) +
        (((Finset.univ.erase i).erase j).filter fun m ↦ y m ≠ 0).card := by
    simp only [hammingNorm, Finset.card_filter]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    ring
  have htail_wt :
      (((Finset.univ.erase i).erase j).filter fun m ↦ x m ≠ 0) =
        (((Finset.univ.erase i).erase j).filter fun m ↦ y m ≠ 0) := by
    ext m
    simp only [mem_filter, mem_erase]
    constructor <;> rintro ⟨⟨hmj, hmi, _⟩, hm⟩ <;>
      exact ⟨⟨hmj, hmi, mem_univ m⟩, by rw [hxy_eq m hmi hmj] at *; exact hm⟩
  have hxi : x i ≠ y i := by
    have hmem := Finset.ext_iff.mp hdiff i
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, true_or, iff_true] at hmem
    exact hmem
  have hxj : x j ≠ y j := by
    have hmem := Finset.ext_iff.mp hdiff j
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, or_true, iff_true] at hmem
    exact hmem
  have hwt_eq : hammingNorm x = hammingNorm y := by
    rw [mem_balancedWords] at hx hy; exact hx.1.trans hy.1.symm
  have hmod_eq : gsSyndrome x % n = gsSyndrome y % n := hx.2.trans hy.2.symm
  rw [hsum_x] at hmod_eq
  rw [hsum_y] at hmod_eq
  rw [htail_eq] at hmod_eq
  rw [hwt_x, hwt_y, htail_wt] at hwt_eq
  have hij_val : i.val ≠ j.val := Fin.val_ne_of_ne hij
  have hi_lt : i.val < n := i.isLt
  have hj_lt : j.val < n := j.isLt
  have hmod_contra :
      (i.val + ∑ m ∈ (Finset.univ.erase i).erase j, m.val * (y m).val) % n =
        (j.val + ∑ m ∈ (Finset.univ.erase i).erase j, m.val * (y m).val) % n → False := by
    intro h
    have hzmod : ((i.val + ∑ m ∈ (Finset.univ.erase i).erase j, m.val * (y m).val : ℕ) : ZMod n) =
        ((j.val + ∑ m ∈ (Finset.univ.erase i).erase j, m.val * (y m).val : ℕ) : ZMod n) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h
    push_cast at hzmod
    have heq_ij : (i.val : ZMod n) = (j.val : ZMod n) := add_right_cancel hzmod
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at heq_ij
    exact hij_val heq_ij
  rcases zmod2_cases (x i) with hxi0 | hxi0 <;> rw [hxi0] at hxi hmod_eq hwt_eq <;>
    rcases zmod2_cases (y i) with hyi0 | hyi0 <;> rw [hyi0] at hxi hmod_eq hwt_eq <;>
    rcases zmod2_cases (x j) with hxj0 | hxj0 <;> rw [hxj0] at hxj hmod_eq hwt_eq <;>
    rcases zmod2_cases (y j) with hyj0 | hyj0 <;> rw [hyj0] at hxj hmod_eq hwt_eq <;>
    simp only [ZMod.val_one, ZMod.val_zero, mul_zero, mul_one, zero_add, add_zero, ne_eq,
      not_true_eq_false, not_false_eq_true, ↓reduceIte, zero_ne_one, one_ne_zero]
      at hxi hxj hmod_eq hwt_eq <;>
    first
    | omega
    | exact hmod_contra hmod_eq
    | exact hmod_contra hmod_eq.symm

private theorem grahamSloane_choose_le_mul {n : ℕ} (hn : 2 ≤ n) :
    n.choose (n / 2) ≤ n * maxBalancedReconSize n 1 .S := by
  have hpos : 0 < n := by omega
  have hpart : (balancedWords n).card = ∑ a : Fin n, (gsResidueClass n a).card := by
    have hf : ∀ x ∈ balancedWords n, (⟨gsSyndrome x % n, Nat.mod_lt _ hpos⟩ : Fin n) ∈
        (Finset.univ : Finset (Fin n)) := fun _ _ ↦ Finset.mem_univ _
    rw [Finset.card_eq_sum_card_fiberwise hf]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
  rw [card_balancedWords] at hpart
  calc
    n.choose (n / 2) = ∑ a : Fin n, (gsResidueClass n a).card := hpart
    _ ≤ ∑ _ : Fin n, maxBalancedReconSize n 1 .S :=
        Finset.sum_le_sum fun a _ ↦ card_le_maxBalancedReconSize (gsResidueClass_isCode a)
    _ = n * maxBalancedReconSize n 1 .S := by simp

/-- Graham–Sloane natural-number lower bound $\binom{n}{n/2} / n \le A^{\mathrm{S}}(n, 1)$. -/
theorem grahamSloane_nat_lower_bound {n : ℕ} (hn : 2 ≤ n) :
    n.choose (n / 2) / n ≤ maxBalancedReconSize n 1 .S :=
  Nat.div_le_of_le_mul (grahamSloane_choose_le_mul hn)

/-- Graham–Sloane asymptotic lower bound $\frac{2^{n - 1/2}}{n^{3/2}} \le A^{\mathrm{S}}(n, 1)$
for even $n \ge 2$. -/
theorem grahamSloane_real_lower_bound {n : ℕ} (heven : Even n) (hn : 2 ≤ n) :
    (2 : ℝ) ^ ((n : ℝ) - 1 / 2) / (n : ℝ) ^ ((3 : ℝ) / 2) ≤
      (maxBalancedReconSize n 1 .S : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul_real : (n.choose (n / 2) : ℝ) ≤ (n : ℝ) * (maxBalancedReconSize n 1 .S : ℝ) := by
    exact_mod_cast grahamSloane_choose_le_mul hn
  have hbin := centralBinom_lower_bound heven hn
  have hsqrt2n : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt (n : ℝ) :=
    Real.sqrt_mul (by norm_num) (n : ℝ)
  have hsqrt2_rpow : Real.sqrt 2 = (2 : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow 2
  have hsqrtn_rpow : Real.sqrt (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow (n : ℝ)
  have h2pow : (2 : ℝ) ^ (n : ℝ) = (2 : ℝ) ^ ((n : ℝ) - 1 / 2) * (2 : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  have hnpow : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
    conv_lhs => rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num]
    rw [Real.rpow_add hn_pos, Real.rpow_one]
  rw [div_le_iff₀ (by positivity)]
  calc
    (2 : ℝ) ^ ((n : ℝ) - 1 / 2) =
        (2 : ℝ) ^ (n : ℝ) / (2 : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [h2pow, mul_div_cancel_right₀ _ (by positivity)]
    _ = ((2 : ℝ) ^ n / Real.sqrt (2 * (n : ℝ))) * Real.sqrt (n : ℝ) := by
      rw [Real.rpow_natCast, hsqrt2n, hsqrt2_rpow]
      field_simp [hn_pos.ne']
    _ ≤ (n.choose (n / 2) : ℝ) * Real.sqrt (n : ℝ) := by gcongr
    _ ≤ ((n : ℝ) * (maxBalancedReconSize n 1 .S : ℝ)) * Real.sqrt (n : ℝ) := by gcongr
    _ = (maxBalancedReconSize n 1 .S : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [hnpow, hsqrtn_rpow]
      ring

private def downNeighbors {n : ℕ} (x : Fin n → ZMod 2) : Finset (Fin n → ZMod 2) :=
  (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).image fun i ↦ Function.update x i 0

private theorem card_downNeighbors {n : ℕ} (x : Fin n → ZMod 2) :
    (downNeighbors x).card = hammingNorm x := by
  unfold downNeighbors hammingNorm
  refine Finset.card_image_of_injOn ?_
  intro i hi j hj hij
  simp only [mem_coe, mem_filter, mem_univ, true_and] at hi hj
  by_contra hne
  have hval : Function.update x i 0 j = Function.update x j 0 j := congr_fun hij j
  simp only [Function.update_apply, Ne.symm hne, ↓reduceIte] at hval
  exact hj hval

private theorem downNeighbors_subset_ballS {n : ℕ} (x : Fin n → ZMod 2) :
    downNeighbors x ⊆ ballS x := by
  intro z hz
  simp only [downNeighbors, mem_image, mem_filter, mem_univ, true_and] at hz
  obtain ⟨i, hxi, rfl⟩ := hz
  rw [mem_ballS, hammingDist_update_ne x hxi]

private theorem hammingNorm_update_zero {n : ℕ} (x : Fin n → ZMod 2) {i : Fin n} (hxi : x i ≠ 0) :
    hammingNorm (Function.update x i 0) = hammingNorm x - 1 := by
  have hset : (Finset.univ.filter fun k : Fin n ↦ Function.update x i 0 k ≠ 0) =
      (Finset.univ.filter fun k : Fin n ↦ x k ≠ 0).erase i := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_erase, Function.update_apply]
    split_ifs with h
    · subst h; simp
    · simp [h]
  have herase := Finset.card_erase_add_one
    (s := Finset.univ.filter fun k : Fin n ↦ x k ≠ 0)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩)
  simp only [hammingNorm] at herase ⊢
  rw [hset]
  omega

/-- Agrell–Vardy–Zeger / Johnson double-counting upper bound
$A^{\mathrm{S}}(n, 1) \cdot (n / 2) \le \binom{n}{n/2 - 1}$. -/
theorem johnson_nat_upper_bound {n : ℕ} :
    maxBalancedReconSize n 1 .S * (n / 2) ≤ n.choose (n / 2 - 1) := by
  obtain ⟨C, hC, hcard⟩ :=
    exists_isBalancedReconstructionCode_card_eq (n := n) (N := 1) (by omega) .S
  rw [isBalancedReconstructionCode_iff (by omega)] at hC
  have hdisj : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → Disjoint (downNeighbors x) (downNeighbors y) := by
    intro x hx y hy hxy
    rw [Finset.disjoint_left]
    intro z hzx hzy
    have hmem : z ∈ ballS x ∩ ballS y :=
      mem_inter.mpr ⟨downNeighbors_subset_ballS x hzx, downNeighbors_subset_ballS y hzy⟩
    have hlt := hC.2 x hx y hy hxy
    simp only [EditChannel.ballInterCard_S] at hlt
    have hpos : 0 < (ballS x ∩ ballS y).card := Finset.card_pos.mpr ⟨z, hmem⟩
    omega
  have hsub : C.biUnion downNeighbors ⊆
      Finset.univ.filter fun z : Fin n → ZMod 2 ↦ hammingNorm z = n / 2 - 1 := by
    intro z hz
    rw [mem_biUnion] at hz
    obtain ⟨x, hxC, hzx⟩ := hz
    simp only [downNeighbors, mem_image, mem_filter, mem_univ, true_and] at hzx
    obtain ⟨i, hxi, rfl⟩ := hzx
    have hxbal : hammingNorm x = n / 2 := (mem_balancedWords.mp (hC.1 hxC))
    simp only [mem_filter, mem_univ, true_and]
    rw [hammingNorm_update_zero x hxi, hxbal]
  have hsum : (C.biUnion downNeighbors).card = C.card * (n / 2) := by
    rw [Finset.card_biUnion hdisj]
    calc
      ∑ x ∈ C, (downNeighbors x).card = ∑ x ∈ C, (n / 2) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [card_downNeighbors, mem_balancedWords.mp (hC.1 hx)]
      _ = C.card * (n / 2) := by simp
  rw [← hcard, ← hsum, ← card_filter_hammingNorm_eq n (n / 2 - 1)]
  exact Finset.card_le_card hsub

/-- Agrell–Vardy–Zeger asymptotic upper bound
$A^{\mathrm{S}}(n, 1) \le \frac{2^{n + 1}}{n^{3/2}}$ for even $n \ge 2$. -/
theorem johnson_real_upper_bound {n : ℕ} (heven : Even n) (hn : 2 ≤ n) :
    (maxBalancedReconSize n 1 .S : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) + 1) / (n : ℝ) ^ ((3 : ℝ) / 2) := by
  obtain ⟨k, rfl⟩ := heven
  have hk : 1 ≤ k := by omega
  have h2k : k + k = 2 * k := by omega
  have hdiv : (2 * k) / 2 = k := by omega
  rw [h2k]
  have hnat := johnson_nat_upper_bound (n := 2 * k)
  rw [hdiv] at hnat
  have hchoose_rel : (2 * k).choose (k - 1) * (k + 1) = (2 * k).choose k * k := by
    have h := (Nat.choose_succ_right_eq (2 * k) (k - 1)).symm
    have hsub1 : k - 1 + 1 = k := by omega
    have hsub2 : 2 * k - (k - 1) = k + 1 := by omega
    rwa [hsub1, hsub2] at h
  have hnat' : maxBalancedReconSize (2 * k) 1 .S * (k + 1) ≤ (2 * k).choose k := by
    nlinarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2k_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by push_cast; linarith
  have hreal' :
      (maxBalancedReconSize (2 * k) 1 .S : ℝ) * ((k : ℝ) + 1) ≤ ((2 * k).choose k : ℝ) := by
    exact_mod_cast hnat'
  have hbin := centralBinom_upper_bound ⟨k, h2k.symm⟩ (by omega : 2 ≤ 2 * k)
  rw [hdiv] at hbin
  have hcast2k : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
  have hnpow : ((2 * k : ℕ) : ℝ) ^ ((3 : ℝ) / 2) =
      ((2 * k : ℕ) : ℝ) * Real.sqrt ((2 * k : ℕ) : ℝ) := by
    conv_lhs => rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num]
    rw [Real.rpow_add h2k_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have h2pow : (2 : ℝ) ^ (((2 * k : ℕ) : ℝ) + 1) = 2 * (2 : ℝ) ^ (2 * k) := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, Real.rpow_natCast]
    ring
  rw [le_div_iff₀ (by positivity)]
  calc
    (maxBalancedReconSize (2 * k) 1 .S : ℝ) * ((2 * k : ℕ) : ℝ) ^ ((3 : ℝ) / 2) =
        (maxBalancedReconSize (2 * k) 1 .S : ℝ) * (2 * (k : ℝ)) *
          Real.sqrt ((2 * k : ℕ) : ℝ) := by
      rw [hnpow, hcast2k]; ring
    _ ≤ (maxBalancedReconSize (2 * k) 1 .S : ℝ) * (2 * ((k : ℝ) + 1)) *
          Real.sqrt ((2 * k : ℕ) : ℝ) := by
      gcongr; linarith
    _ = 2 * ((maxBalancedReconSize (2 * k) 1 .S : ℝ) * ((k : ℝ) + 1)) *
          Real.sqrt ((2 * k : ℕ) : ℝ) := by ring
    _ ≤ 2 * ((2 * k).choose k : ℝ) * Real.sqrt ((2 * k : ℕ) : ℝ) := by gcongr
    _ ≤ 2 * ((2 : ℝ) ^ (2 * k) / Real.sqrt ((2 * k : ℕ) : ℝ)) *
          Real.sqrt ((2 * k : ℕ) : ℝ) := by gcongr
    _ = (2 : ℝ) ^ (((2 * k : ℕ) : ℝ) + 1) := by
      rw [mul_assoc, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr h2k_pos), h2pow]

/-! ### Optimal redundancy under $B^{\mathrm{S}}$ -/

/-- For the single-substitution channel, $A^{\mathrm{S}}(n, 2) = A^{\mathrm{S}}(n, 1)$. -/
theorem maxBalancedReconSize_S_two_eq_one (n : ℕ) :
    maxBalancedReconSize n 2 .S = maxBalancedReconSize n 1 .S := by
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hC, hcard⟩ :=
      exists_isBalancedReconstructionCode_card_eq (n := n) (N := 2) (by omega) .S
    rw [← hcard]
    refine card_le_maxBalancedReconSize ?_
    rw [isBalancedReconstructionCode_iff (by omega)] at hC ⊢
    refine ⟨hC.1, fun x hx y hy hxy ↦ ?_⟩
    have hlt := hC.2 x hx y hy hxy
    simp only [EditChannel.ballInterCard_S] at hlt ⊢
    have h2 := two_le_hammingDist_of_mem_balancedWords (hC.1 hx) (hC.1 hy) hxy
    obtain ⟨k, hk⟩ := even_hammingDist_of_mem_balancedWords (hC.1 hx) (hC.1 hy)
    rcases Nat.eq_or_lt_of_le h2 with hdist2 | hdist_gt
    · rw [card_ballS_inter_eq_two hdist2.symm] at hlt
      omega
    · rw [card_ballS_inter_eq_zero (by omega)]
      omega
  · obtain ⟨C, hC, hcard⟩ :=
      exists_isBalancedReconstructionCode_card_eq (n := n) (N := 1) (by omega) .S
    rw [← hcard]
    refine card_le_maxBalancedReconSize ?_
    rw [isBalancedReconstructionCode_iff (by omega)] at hC ⊢
    exact ⟨hC.1, fun x hx y hy hxy ↦ lt_of_lt_of_le (hC.2 x hx y hy hxy) (by omega)⟩

private theorem logb_two_rpow_three_halves {x : ℝ} (hx : 0 < x) :
    Real.logb 2 (x ^ ((3 : ℝ) / 2)) = 3 / 2 * Real.logb 2 x := by
  rw [Real.logb, Real.log_rpow hx, mul_div_assoc]
  rfl

/-- Lower bound $n - \log_2 A^{\mathrm{S}}(n, N) \ge \frac{3}{2} \log_2 n - 1$ for
$N \in \{1, 2\}$ and even $n \ge 2$. -/
theorem optBalancedRedundancy_S_lower_bound {n N : ℕ} (hN : N ∈ ({1, 2} : Finset ℕ))
    (heven : Even n) (hn : 2 ≤ n) :
    3 / 2 * Real.logb 2 (n : ℝ) - 1 ≤
      (n : ℝ) - Real.logb 2 (maxBalancedReconSize n N .S : ℝ) := by
  have hmax : maxBalancedReconSize n N .S = maxBalancedReconSize n 1 .S := by
    simp only [mem_insert, mem_singleton] at hN
    rcases hN with rfl | rfl
    · rfl
    · exact maxBalancedReconSize_S_two_eq_one n
  rw [hmax]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : (0 : ℝ) < (maxBalancedReconSize n 1 .S : ℝ) :=
    Nat.cast_pos.mpr (one_le_maxBalancedReconSize n (by omega) .S)
  have hub := johnson_real_upper_bound heven hn
  have hlog_le : Real.logb 2 (maxBalancedReconSize n 1 .S : ℝ) ≤
      Real.logb 2 ((2 : ℝ) ^ ((n : ℝ) + 1) / (n : ℝ) ^ ((3 : ℝ) / 2)) :=
    (Real.logb_le_logb (by norm_num) hM_pos (by positivity)).mpr hub
  have hlog_rhs :
      Real.logb 2 ((2 : ℝ) ^ ((n : ℝ) + 1) / (n : ℝ) ^ ((3 : ℝ) / 2)) =
        (n : ℝ) + 1 - 3 / 2 * Real.logb 2 (n : ℝ) := by
    rw [Real.logb_div (by positivity) (by positivity),
      Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1),
      logb_two_rpow_three_halves hn_pos]
  linarith

/-- Upper bound $n - \log_2 A^{\mathrm{S}}(n, N) \le \frac{3}{2} \log_2 n + \frac{1}{2}$ for
$N \in \{1, 2\}$ and even $n \ge 2$. -/
theorem optBalancedRedundancy_S_upper_bound {n N : ℕ} (hN : N ∈ ({1, 2} : Finset ℕ))
    (heven : Even n) (hn : 2 ≤ n) :
    (n : ℝ) - Real.logb 2 (maxBalancedReconSize n N .S : ℝ) ≤
      3 / 2 * Real.logb 2 (n : ℝ) + 1 / 2 := by
  have hmax : maxBalancedReconSize n N .S = maxBalancedReconSize n 1 .S := by
    simp only [mem_insert, mem_singleton] at hN
    rcases hN with rfl | rfl
    · rfl
    · exact maxBalancedReconSize_S_two_eq_one n
  rw [hmax]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : (0 : ℝ) < (maxBalancedReconSize n 1 .S : ℝ) :=
    Nat.cast_pos.mpr (one_le_maxBalancedReconSize n (by omega) .S)
  have hlb := grahamSloane_real_lower_bound heven hn
  have hlog_le :
      Real.logb 2 ((2 : ℝ) ^ ((n : ℝ) - 1 / 2) / (n : ℝ) ^ ((3 : ℝ) / 2)) ≤
        Real.logb 2 (maxBalancedReconSize n 1 .S : ℝ) :=
    (Real.logb_le_logb (by norm_num) (by positivity) hM_pos).mpr hlb
  have hlog_lhs :
      Real.logb 2 ((2 : ℝ) ^ ((n : ℝ) - 1 / 2) / (n : ℝ) ^ ((3 : ℝ) / 2)) =
        (n : ℝ) - 1 / 2 - 3 / 2 * Real.logb 2 (n : ℝ) := by
    rw [Real.logb_div (by positivity) (by positivity),
      Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1),
      logb_two_rpow_three_halves hn_pos]
  linarith

/-- Asymptotic characterization $2k - \log_2 A^{\mathrm{S}}(2k, N) = \frac{3}{2} \log_2 (2k) +
\Theta(1)$ for $N \in \{1, 2\}$. -/
theorem optBalancedRedundancy_S_isBigO {N : ℕ} (hN : N ∈ ({1, 2} : Finset ℕ)) :
    (fun k : ℕ ↦
        ((2 * k : ℕ) : ℝ) - Real.logb 2 (maxBalancedReconSize (2 * k) N .S : ℝ) -
          3 / 2 * Real.logb 2 ((2 * k : ℕ) : ℝ))
      =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩⟩
  have heven : Even (2 * k) := ⟨k, by omega⟩
  have hlb := optBalancedRedundancy_S_lower_bound hN heven (by omega : 2 ≤ 2 * k)
  have hub := optBalancedRedundancy_S_upper_bound hN heven (by omega : 2 ≤ 2 * k)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1), mul_one, abs_le]
  constructor <;> linarith

/-- For $N \ge 3$, $\rho_b(n, N; B^{\mathrm{S}}) = \Delta$. -/
theorem optBalancedRedundancy_S_eq_balancedSpaceRedundancy {n N : ℕ} (hN : 3 ≤ N) :
    optBalancedRedundancy n N .S = balancedSpaceRedundancy n := by
  refine optBalancedRedundancy_eq_balancedSpaceRedundancy_of_readCoverage_lt ?_
  rw [readCoverage_lt_iff .S (balancedWords n) (by omega)]
  intro x hx y hy hxy
  simp only [EditChannel.ballInterCard_S]
  have hle := card_ballS_inter_le_two hx hy hxy
  omega

end Papers.arxiv_2207_00832
