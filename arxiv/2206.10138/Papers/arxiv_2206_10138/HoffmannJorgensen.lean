module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armine Bagyan, Donald Richards,
   "Hoffmann-J{\o}rgensen Inequalities for Random Walks on the Cone of Positive Definite
   Matrices", arXiv:2206.10138, https://arxiv.org/abs/2206.10138. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10138.HoffmannJorgensenPeeling

/-!
# Hoffmann–Jørgensen Inequalities on the Cone of Positive Definite Matrices

This module proves the Hoffmann–Jørgensen maximal tail inequalities on the cone
`TauCeti.PosDefMatrix m` of real `m × m` symmetric positive definite matrices from Section 3 of
Bagyan and Richards (`arXiv:2206.10138`), proved under standard Lean axioms:

* `Papers.arxiv_2206_10138.hoffmann_jorgensen_orderStatistic`: the strengthened order-statistics
  Hoffmann–Jørgensen inequality on `𝒫_m`.
* `Papers.arxiv_2206_10138.hoffmann_jorgensen_posDef`: the Hoffmann–Jørgensen inequality for
  running walk maxima `U_n` and step maxima `M_n`.
* `Papers.arxiv_2206_10138.hoffmann_jorgensen_posDef_div`: the quotient reformulation.
* `Papers.arxiv_2206_10138.hoffmann_jorgensen_example_two`: the two-group quadratic tail bound
  `Pr(U_n > t₀ + 3t) ≤ Pr(M_n > t₀) + [Pr(U_n > t)]^2`.

## Source correspondence

* `main.tex`, Section 3, lines 352–393:
  - Theorem 3.1 (`\label{thm_HJ1}`, Eq. `\label{HJ1}`, and the order-statistics strengthening,
    lines 352–370);
  - Remark 3.2 (Eq. `\label{HJ2}`, lines 374–381);
  - Example 3.3 (lines 385–393).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_2206_10138

variable {m : ℕ}

/-- **Theorem 3.1 (order-statistics strengthening)** (`\label{thm_HJ1}`, lines 366–369):
for i.i.d. orthogonally invariant random matrices `{X_k}` in `TauCeti.PosDefMatrix m`,
nonnegative `t₀, t₁, …, t_l`, positive integers `n₁, …, n_l` with `∑ i, n_i ≤ n + 2`
(corresponding to `n_• ≤ N + 1` where `N = n + 1` is the walk horizon),
```
Pr(U_N > (n_• - 1) t₀ + (2n₁ - 1) t₁ + 2 ∑_{j=2}^l n_j t_j)
  ≤ Pr(∑_{j = N - n_• + 2}^N Y_{(j)} > (n_• - 1) t₀)
    + [Pr(U_N ≤ t₁)]^{χ(1 ∉ ℐ₀)} ∏_{j ∈ ℐ₀} [Pr(U_N > t_j)]^{n_j}
      ∏_{j ∉ ℐ₀} (1 / n_j!) (Pr(U_N > t_j) / Pr(U_N ≤ t_j))^{n_j}.
``` -/
theorem hoffmann_jorgensen_orderStatistic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → TauCeti.PosDefMatrix m}
    (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hinv : ∀ k, IsOrthogonallyInvariant P (X k))
    (n : ℕ) {l : ℕ} (hl : 1 ≤ l)
    {t₀ : ℝ} (_ht₀ : 0 ≤ t₀) {t : Fin l → ℝ} (ht : ∀ i, 0 ≤ t i)
    {n_grp : Fin l → ℕ} (hn_pos : ∀ i, 1 ≤ n_grp i)
    (hn_sum : ∑ i : Fin l, n_grp i ≤ n + 2) :
    let p_le := fun i ↦ P.real {ω | maxWalkDist (fun k ↦ X k ω) n ≤ t i}
    let p_gt := fun i ↦ P.real {ω | t i < maxWalkDist (fun k ↦ X k ω) n}
    let I₀ := hjIndexSet p_le n_grp
    P.real {ω | hjThreshold t₀ t n_grp < maxWalkDist (fun k ↦ X k ω) n} ≤
      P.real {ω | ((∑ i : Fin l, (n_grp i : ℝ)) - 1) * t₀ <
          topOrderStatSum (fun k ↦ X k ω) n (∑ i : Fin l, n_grp i - 1)} +
        (p_le ⟨0, hl⟩) ^ (if (⟨0, hl⟩ : Fin l) ∉ I₀ then 1 else 0) *
          hjProdHJ1 p_le p_gt n_grp := by
  intro p_le p_gt I₀
  let r := (∑ i : Fin l, n_grp i) - 1
  have hr_le : r ≤ n + 1 := by omega
  let A_ord : Set Ω := {ω | ((∑ i : Fin l, (n_grp i : ℝ)) - 1) * t₀ <
      topOrderStatSum (fun k ↦ X k ω) n r}
  let B_psi : Set Ω :=
    {ω | ((2 * (n_grp ⟨0, hl⟩ : ℝ) - 1) * t ⟨0, hl⟩ +
        ∑ idx : Fin l with 1 ≤ idx.val, (2 * (n_grp idx : ℝ)) * t idx) <
      walkMaxPrefix (fun i ↦ X i ω) (n + 1) -
        maxSubsetStepSum (fun i ↦ X i ω) (n + 1) r}
  have hsub_union : {ω | hjThreshold t₀ t n_grp < maxWalkDist (fun k ↦ X k ω) n} ⊆
      A_ord ∪ B_psi := by
    intro ω hω
    by_cases hA : ω ∈ A_ord
    · exact Or.inl hA
    · right
      have hA_le : topOrderStatSum (fun k ↦ X k ω) n r ≤
          ((∑ i : Fin l, (n_grp i : ℝ)) - 1) * t₀ := not_lt.mp hA
      rw [topOrderStatSum_eq_maxSubsetStepSum _ hr_le] at hA_le
      have hthresh : hjThreshold t₀ t n_grp =
          ((∑ i : Fin l, (n_grp i : ℝ)) - 1) * t₀ +
          ((2 * (n_grp ⟨0, hl⟩ : ℝ) - 1) * t ⟨0, hl⟩ +
            ∑ idx : Fin l with 1 ≤ idx.val, (2 * (n_grp idx : ℝ)) * t idx) := by
        let j₀ : Fin l := ⟨0, hl⟩
        let S₁ : Finset (Fin l) := Finset.univ.filter fun idx : Fin l ↦ 1 ≤ idx.val
        have hS_univ : (Finset.univ : Finset (Fin l)) = insert j₀ S₁ := by
          ext idx
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
            Fin.ext_iff, j₀, S₁, true_iff]
          omega
        have hj₀_not_S₁ : j₀ ∉ S₁ := by simp [j₀, S₁]
        have hsum_eq :
            (∑ i : Fin l, (if i.val = 0 then 2 * (n_grp i : ℝ) - 1 else 2 * (n_grp i : ℝ)) * t i) =
              (2 * (n_grp ⟨0, hl⟩ : ℝ) - 1) * t ⟨0, hl⟩ +
                ∑ idx : Fin l with 1 ≤ idx.val, (2 * (n_grp idx : ℝ)) * t idx := by
          conv_lhs => rw [hS_univ, Finset.sum_insert hj₀_not_S₁, ite_eq_left rfl]
          congr 1
          change ∑ idx ∈ S₁,
              (if idx.val = 0 then 2 * (n_grp idx : ℝ) - 1 else 2 * (n_grp idx : ℝ)) * t idx =
            ∑ idx ∈ S₁, (2 * (n_grp idx : ℝ)) * t idx
          refine Finset.sum_congr rfl fun idx hidx ↦ ?_
          have hidx1 : 1 ≤ idx.val := (Finset.mem_filter.mp hidx).2
          rw [ite_eq_right (Nat.ne_of_gt hidx1)]
        rw [hjThreshold_def, hsum_eq]
      have hU : hjThreshold t₀ t n_grp < maxWalkDist (fun k ↦ X k ω) n := hω
      rw [← walkMaxPrefix_succ_eq_maxWalkDist, hthresh] at hU
      change ((2 * (n_grp ⟨0, hl⟩ : ℝ) - 1) * t ⟨0, hl⟩ +
          ∑ idx : Fin l with 1 ≤ idx.val, (2 * (n_grp idx : ℝ)) * t idx) <
        walkMaxPrefix (fun i ↦ X i ω) (n + 1) -
          maxSubsetStepSum (fun i ↦ X i ω) (n + 1) r
      linarith
  have hpeel := peel_group_zero_of_lt_threshold hX hindep hident hinv n hl ht hn_pos
  calc
    P.real {ω | hjThreshold t₀ t n_grp < maxWalkDist (fun k ↦ X k ω) n}
      ≤ P.real (A_ord ∪ B_psi) := MeasureTheory.measureReal_mono hsub_union (measure_ne_top P _)
    _ ≤ P.real A_ord + P.real B_psi := MeasureTheory.measureReal_union_le A_ord B_psi
    _ ≤ P.real A_ord +
          ((p_le ⟨0, hl⟩) ^ (if (⟨0, hl⟩ : Fin l) ∉ I₀ then 1 else 0) *
            hjProdHJ1 p_le p_gt n_grp) := by
        refine add_le_add_right ?_ _
        rw [← psi_def] at *
        refine hpeel.trans_eq ?_
        rw [hjProdHJ1_def]
        ring

/-- **Theorem 3.1 (main maximal inequality)** (`\label{thm_HJ1}`, Eq. `\label{HJ1}`, lines 352–364):
for i.i.d. orthogonally invariant random matrices `{X_k}` in `TauCeti.PosDefMatrix m`,
nonnegative `t₀, t₁, …, t_l`, and `n₁, …, n_l ≥ 1` with `∑ i, n_i ≤ n + 2`,
```
Pr(U_N > (n_• - 1) t₀ + (2n₁ - 1) t₁ + 2 ∑_{j=2}^l n_j t_j)
  ≤ Pr(M_N > t₀)
    + [Pr(U_N ≤ t₁)]^{χ(1 ∉ ℐ₀)} ∏_{j ∈ ℐ₀} [Pr(U_N > t_j)]^{n_j}
      ∏_{j ∉ ℐ₀} (1 / n_j!) (Pr(U_N > t_j) / Pr(U_N ≤ t_j))^{n_j}.
``` -/
theorem hoffmann_jorgensen_posDef {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → TauCeti.PosDefMatrix m}
    (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hinv : ∀ k, IsOrthogonallyInvariant P (X k))
    (n : ℕ) {l : ℕ} (hl : 1 ≤ l)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {t : Fin l → ℝ} (ht : ∀ i, 0 ≤ t i)
    {n_grp : Fin l → ℕ} (hn_pos : ∀ i, 1 ≤ n_grp i)
    (hn_sum : ∑ i : Fin l, n_grp i ≤ n + 2) :
    let p_le := fun i ↦ P.real {ω | maxWalkDist (fun k ↦ X k ω) n ≤ t i}
    let p_gt := fun i ↦ P.real {ω | t i < maxWalkDist (fun k ↦ X k ω) n}
    let I₀ := hjIndexSet p_le n_grp
    P.real {ω | hjThreshold t₀ t n_grp < maxWalkDist (fun k ↦ X k ω) n} ≤
      P.real {ω | t₀ < maxStepDist (fun k ↦ X k ω) n} +
        (p_le ⟨0, hl⟩) ^ (if (⟨0, hl⟩ : Fin l) ∉ I₀ then 1 else 0) *
          hjProdHJ1 p_le p_gt n_grp := by
  intro p_le p_gt I₀
  have hord := hoffmann_jorgensen_orderStatistic hX hindep hident hinv n hl ht₀ ht hn_pos hn_sum
  have hsum_ge1 : 1 ≤ ∑ i : Fin l, n_grp i := by
    calc
      1 ≤ n_grp ⟨0, hl⟩ := hn_pos _
      _ ≤ ∑ i : Fin l, n_grp i :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
  have hsub : {ω | ((∑ i : Fin l, (n_grp i : ℝ)) - 1) * t₀ <
        topOrderStatSum (fun k ↦ X k ω) n (∑ i : Fin l, n_grp i - 1)} ⊆
      {ω | t₀ < maxStepDist (fun k ↦ X k ω) n} := by
    intro ω hω
    have htop := topOrderStatSum_le_mul_maxStepDist (fun k ↦ X k ω) n
      (∑ i : Fin l, n_grp i - 1)
    have hcast : ((∑ i : Fin l, n_grp i - 1 : ℕ) : ℝ) = (∑ i : Fin l, (n_grp i : ℝ)) - 1 := by
      have hsum_cast : ((∑ i : Fin l, n_grp i : ℕ) : ℝ) = ∑ i : Fin l, (n_grp i : ℝ) := by
        push_cast
        rfl
      rw [Nat.cast_sub hsum_ge1, Nat.cast_one, hsum_cast]
    rw [hcast] at htop
    have hlt : ((∑ i : Fin l, (n_grp i : ℝ)) - 1) * t₀ <
        ((∑ i : Fin l, (n_grp i : ℝ)) - 1) * maxStepDist (fun k ↦ X k ω) n :=
      lt_of_lt_of_le hω htop
    rcases eq_or_lt_of_le (by exact_mod_cast hsum_ge1 : (1 : ℝ) ≤ ∑ i : Fin l, (n_grp i : ℝ)) with
      h1 | hgt1
    · exfalso
      rw [← h1, sub_self, zero_mul, zero_mul] at hlt
      exact lt_irrefl (0 : ℝ) hlt
    · have hpos : (0 : ℝ) < (∑ i : Fin l, (n_grp i : ℝ)) - 1 := sub_pos.mpr hgt1
      exact lt_of_mul_lt_mul_left hlt hpos.le
  exact hord.trans (add_le_add_left (MeasureTheory.measureReal_mono hsub (measure_ne_top P _)) _)

/-- **Remark 3.2** (Eq. `\label{HJ2}`, lines 374–381): quotient reformulation of Theorem 3.1. -/
theorem hoffmann_jorgensen_posDef_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → TauCeti.PosDefMatrix m}
    (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hinv : ∀ k, IsOrthogonallyInvariant P (X k))
    (n : ℕ) {l : ℕ} (hl : 1 ≤ l)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {t : Fin l → ℝ} (ht : ∀ i, 0 ≤ t i)
    {n_grp : Fin l → ℕ} (hn_pos : ∀ i, 1 ≤ n_grp i)
    (hn_sum : ∑ i : Fin l, n_grp i ≤ n + 2) :
    let p_le := fun i ↦ P.real {ω | maxWalkDist (fun k ↦ X k ω) n ≤ t i}
    let p_gt := fun i ↦ P.real {ω | t i < maxWalkDist (fun k ↦ X k ω) n}
    let I₀ := hjIndexSet p_le n_grp
    P.real {ω | hjThreshold t₀ t n_grp < maxWalkDist (fun k ↦ X k ω) n} ≤
      P.real {ω | t₀ < maxStepDist (fun k ↦ X k ω) n} +
        (p_le ⟨0, hl⟩) ^ (if (⟨0, hl⟩ : Fin l) ∉ I₀ then 1 else 0) *
          hjProdHJ2 p_le p_gt n_grp := by
  intro p_le p_gt I₀
  rw [← hjProdHJ1_eq_hjProdHJ2 p_le p_gt n_grp]
  exact hoffmann_jorgensen_posDef hX hindep hident hinv n hl ht₀ ht hn_pos hn_sum

/-- **Example 3.3** (lines 385–393): specializing Theorem 3.1 to `l = 2`, `n₁ = n₂ = 1`,
`t₁ = t₂ = t` gives `Pr(U_N > t₀ + 3t) ≤ Pr(M_N > t₀) + [Pr(U_N > t)]^2` for all `n : ℕ`. -/
theorem hoffmann_jorgensen_example_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → TauCeti.PosDefMatrix m}
    (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hinv : ∀ k, IsOrthogonallyInvariant P (X k))
    (n : ℕ) {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (ht : 0 ≤ t) :
    P.real {ω | t₀ + 3 * t < maxWalkDist (fun k ↦ X k ω) n} ≤
      P.real {ω | t₀ < maxStepDist (fun k ↦ X k ω) n} +
        (P.real {ω | t < maxWalkDist (fun k ↦ X k ω) n}) ^ 2 := by
  let tvec : Fin 2 → ℝ := ![t, t]
  let nvec : Fin 2 → ℕ := ![1, 1]
  have htvec : ∀ i : Fin 2, 0 ≤ tvec i := fun i ↦ by fin_cases i <;> exact ht
  have hnvec : ∀ i : Fin 2, 1 ≤ nvec i := fun i ↦ by fin_cases i <;> exact le_rfl
  have hsum : ∑ i : Fin 2, nvec i ≤ n + 2 := by
    simp only [Fin.sum_univ_two, nvec, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega
  have hthm := hoffmann_jorgensen_posDef hX hindep hident hinv n (by decide : 1 ≤ 2) ht₀ htvec hnvec
    hsum
  let p_le_val : ℝ := P.real {ω | maxWalkDist (fun k ↦ X k ω) n ≤ t}
  let p_gt_val : ℝ := P.real {ω | t < maxWalkDist (fun k ↦ X k ω) n}
  have hp_le_eq : (fun i : Fin 2 ↦ P.real {ω | maxWalkDist (fun k ↦ X k ω) n ≤ tvec i}) =
      ![p_le_val, p_le_val] := by
    ext i
    fin_cases i <;> rfl
  have hp_gt_eq : (fun i : Fin 2 ↦ P.real {ω | tvec i < maxWalkDist (fun k ↦ X k ω) n}) =
      ![p_gt_val, p_gt_val] := by
    ext i
    fin_cases i <;> rfl
  have hex := hj1_example_l2 t₀ t p_le_val p_gt_val MeasureTheory.measureReal_le_one
  have hmem0 : (⟨0, by decide⟩ : Fin 2) ∈ hjIndexSet ![p_le_val, p_le_val] ![1, 1] := by
    rw [hex.1]
    exact Finset.mem_univ _
  have hnot0 : ¬ (⟨0, by decide⟩ : Fin 2) ∉ hjIndexSet ![p_le_val, p_le_val] ![1, 1] :=
    not_not.mpr hmem0
  rw [hp_le_eq, hp_gt_eq] at hthm
  change P.real {ω | hjThreshold t₀ tvec nvec < maxWalkDist (fun k ↦ X k ω) n} ≤
      P.real {ω | t₀ < maxStepDist (fun k ↦ X k ω) n} +
        p_le_val ^ (if (⟨0, by decide⟩ : Fin 2) ∉ hjIndexSet ![p_le_val, p_le_val] ![1, 1] then 1
          else 0) *
          hjProdHJ1 ![p_le_val, p_le_val] ![p_gt_val, p_gt_val] nvec at hthm
  rw [ite_eq_right hnot0, pow_zero, one_mul] at hthm
  simpa only [tvec, nvec, hex.2.1, hex.2.2] using hthm

end Papers.arxiv_2206_10138
