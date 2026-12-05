module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teeradej Kittipassorn, Thanaporn Sumalroj,
   "Multithreshold multipartite graphs with small parts", arXiv:2212.00745,
   https://arxiv.org/abs/2212.00745, DOI: https://doi.org/10.1016/j.disc.2024.113979. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00745.K3Theorem
public import Papers.arxiv_2212_00745.K4Bounds
public import Papers.arxiv_2212_00745.K4Constructions

/-!
# Exact Threshold Numbers of 4-Part Equipartite Graphs and Disjoint Copies of `K_4`

Exact multithreshold numbers of `K_{n×4} = completeEquipartiteGraph n 4` (`n ≥ 2`) and
`nK_4 = (completeEquipartiteGraph n 4)ᶜ` (`n ≥ 1`), together with concrete small-`n` evaluations
and Jamison--Sprague pair realizations from `{K_{n×4}, nK_4}` and `{K_{n×3}, nK_3, K_{n×4}, nK_4}`,
proved under standard Lean axioms for Kittipassorn and Sumalroj, *Multithreshold multipartite
graphs with small parts* (`arXiv:2212.00745`, `main.tex`).

## Main declarations

* `Papers.arxiv_2212_00745.k4EquipartiteThresholdSeq`,
  `Papers.arxiv_2212_00745.k4ComplThresholdSeq`,
  `Papers.arxiv_2212_00745.strictMono_k4EquipartiteThresholdSeq`,
  `Papers.arxiv_2212_00745.strictMono_k4ComplThresholdSeq`
* `Papers.arxiv_2212_00745.thresholdNumber_compl_four_eq`,
  `Papers.arxiv_2212_00745.mainTheoremK4_ii`
* `Papers.arxiv_2212_00745.thresholdNumber_four_eq`,
  `Papers.arxiv_2212_00745.mainTheoremK4_i`
* `Papers.arxiv_2212_00745.thresholdNumber_compl_four_one`,
  `Papers.arxiv_2212_00745.thresholdNumber_four_two_pair`,
  `Papers.arxiv_2212_00745.thresholdNumber_four_three_pair`,
  `Papers.arxiv_2212_00745.thresholdNumber_four_four_pair`,
  `Papers.arxiv_2212_00745.thresholdNumber_four_five_pair`,
  `Papers.arxiv_2212_00745.thresholdNumber_four_six_pair`,
  `Papers.arxiv_2212_00745.thresholdNumber_four_seven_pair`,
  `Papers.arxiv_2212_00745.jamisonSprague_of_k4`,
  `Papers.arxiv_2212_00745.jamisonSprague_of_k3_and_k4`

## Source correspondence

* `main.tex` (`arXiv:2212.00745`):
  - Threshold sequences `s_m` and `t_m` and Theorem `\label{Main theorem K4}` `(i)` & `(ii)`
    (L189–216, L1445–1720) —
    `Papers.arxiv_2212_00745.k4EquipartiteThresholdSeq`,
    `Papers.arxiv_2212_00745.k4ComplThresholdSeq`,
    `Papers.arxiv_2212_00745.thresholdNumber_compl_four_eq`,
    `Papers.arxiv_2212_00745.mainTheoremK4_ii`,
    `Papers.arxiv_2212_00745.thresholdNumber_four_eq`,
    `Papers.arxiv_2212_00745.mainTheoremK4_i`.
  - Concrete evaluations including `K_{4×4}` / `4K_4` and Jamison--Sprague pairs (L143–153) —
    `Papers.arxiv_2212_00745.thresholdNumber_four_four_pair`,
    `Papers.arxiv_2212_00745.jamisonSprague_of_k4`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_00745

open SimpleGraph

section ThresholdSequences

/-- The threshold sequence `s_m = m + ⌊m / 2⌋.choose 3 + ⌈m / 2⌉.choose 3 + 2` governing the
threshold number of `K_{n×4}`. -/
def k4EquipartiteThresholdSeq (m : ℕ) : ℕ :=
  k4Bound m + 2

theorem k4EquipartiteThresholdSeq_def (m : ℕ) :
    k4EquipartiteThresholdSeq m = k4Bound m + 2 := by rfl

/-- The threshold sequence `t_m = m + ⌊m / 2⌋.choose 3 + ⌈m / 2⌉.choose 3 + 1` governing the
threshold number of `nK_4`. -/
def k4ComplThresholdSeq (m : ℕ) : ℕ :=
  k4Bound m + 1

theorem k4ComplThresholdSeq_def (m : ℕ) :
    k4ComplThresholdSeq m = k4Bound m + 1 := by rfl

/-- One-step difference `k4Bound (m + 1) = k4Bound m + 1 + (m / 2).choose 2`. -/
theorem k4Bound_succ (m : ℕ) :
    k4Bound (m + 1) = k4Bound m + 1 + (m / 2).choose 2 := by
  have hdiv : (m + 2) / 2 = m / 2 + 1 := by omega
  have hch : (m / 2 + 1).choose 3 = (m / 2).choose 2 + (m / 2).choose 3 :=
    Nat.choose_succ_succ (m / 2) 2
  rw [k4Bound_def, k4Bound_def, show m + 1 + 1 = m + 2 by omega, hdiv, hch]
  omega

/-- Strict monotonicity of `k4Bound`. -/
theorem strictMono_k4Bound : StrictMono k4Bound := by
  intro m₁ m₂ hm
  have h1 : (m₁ / 2).choose 3 ≤ (m₂ / 2).choose 3 := Nat.choose_le_choose 3 (by omega)
  have h2 : ((m₁ + 1) / 2).choose 3 ≤ ((m₂ + 1) / 2).choose 3 :=
    Nat.choose_le_choose 3 (by omega)
  rw [k4Bound_def, k4Bound_def]
  omega

/-- Strict monotonicity of `k4EquipartiteThresholdSeq`. -/
theorem strictMono_k4EquipartiteThresholdSeq : StrictMono k4EquipartiteThresholdSeq := by
  intro m₁ m₂ hm
  have h := strictMono_k4Bound hm
  rw [k4EquipartiteThresholdSeq_def, k4EquipartiteThresholdSeq_def]
  omega

/-- Strict monotonicity of `k4ComplThresholdSeq`. -/
theorem strictMono_k4ComplThresholdSeq : StrictMono k4ComplThresholdSeq := by
  intro m₁ m₂ hm
  have h := strictMono_k4Bound hm
  rw [k4ComplThresholdSeq_def, k4ComplThresholdSeq_def]
  omega

private lemma exists_unique_interval_idx {f : ℕ → ℕ} (hf : StrictMono f) {n : ℕ} (h0 : f 0 ≤ n) :
    ∃! m : ℕ, 1 ≤ m ∧ f (m - 1) ≤ n ∧ n < f m := by
  classical
  have hex : ∃ m : ℕ, n < f m := ⟨n + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (hf.id_le _)⟩
  let m := Nat.find hex
  have hm_spec : n < f m := Nat.find_spec hex
  have hm_pos : 1 ≤ m := by
    by_contra hlt
    have hm0 : m = 0 := by omega
    rw [hm0] at hm_spec
    omega
  have hm_lo : f (m - 1) ≤ n := Nat.le_of_not_gt (Nat.find_min hex (by omega))
  refine ⟨m, ⟨hm_pos, hm_lo, hm_spec⟩, ?_⟩
  rintro m' ⟨hm'_pos, hm'_lo, hm'_hi⟩
  rcases lt_trichotomy m' m with hlt | rfl | hgt
  · have hle : f m' ≤ f (m - 1) := hf.monotone (by omega)
    omega
  · rfl
  · have hle : f m ≤ f (m' - 1) := hf.monotone (by omega)
    omega

/-- Existence and uniqueness of `m ≥ 1` with `t_{m-1} ≤ n < t_m` for every `n ≥ 1`. -/
theorem exists_unique_k4ComplThresholdIdx {n : ℕ} (hn : 1 ≤ n) :
    ∃! m : ℕ, 1 ≤ m ∧ k4ComplThresholdSeq (m - 1) ≤ n ∧ n < k4ComplThresholdSeq m :=
  exists_unique_interval_idx strictMono_k4ComplThresholdSeq
    (by simpa [k4ComplThresholdSeq_def, k4Bound_def] using hn)

/-- Existence and uniqueness of `m ≥ 1` with `s_{m-1} ≤ n < s_m` for every `n ≥ 2`. -/
theorem exists_unique_k4EquipartiteThresholdIdx {n : ℕ} (hn : 2 ≤ n) :
    ∃! m : ℕ, 1 ≤ m ∧ k4EquipartiteThresholdSeq (m - 1) ≤ n ∧ n < k4EquipartiteThresholdSeq m :=
  exists_unique_interval_idx strictMono_k4EquipartiteThresholdSeq
    (by simpa [k4EquipartiteThresholdSeq_def, k4Bound_def] using hn)

end ThresholdSequences

section MainTheoremK4

/-- Exact threshold number of `nK_4 = (completeEquipartiteGraph n 4)ᶜ` for `n ≥ 1` and
`t_{m-1} ≤ n < t_m` (`m ≥ 1`). -/
theorem thresholdNumber_compl_four_eq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hlo : k4ComplThresholdSeq (m - 1) ≤ n) (hhi : n < k4ComplThresholdSeq m) :
    ((completeEquipartiteGraph n 4)ᶜ).thresholdNumber =
      if n = k4ComplThresholdSeq (m - 1) then 2 * m - 1 else 2 * m := by
  have hge_odd : 2 * m - 1 ≤ ((completeEquipartiteGraph n 4)ᶜ).thresholdNumber := by
    rcases Nat.eq_or_lt_of_le hm with rfl | hm2
    · by_contra hlt
      have hz : ((completeEquipartiteGraph n 4)ᶜ).thresholdNumber = 0 := by omega
      rw [thresholdNumber_eq_zero_iff] at hz
      have hadj : ((completeEquipartiteGraph n 4)ᶜ).Adj (⟨0, hn⟩, 0) (⟨0, hn⟩, 1) := by
        simp [compl_adj]
      rw [hz] at hadj
      exact hadj
    · by_contra hlt
      let k := ((completeEquipartiteGraph n 4)ᶜ).thresholdNumber
      have hk_bound := lemK4_compl
        (isKThresholdGraph_thresholdNumber (G := (completeEquipartiteGraph n 4)ᶜ))
      have hdiv1 : ((k + 1) / 2) / 2 = (k + 1) / 4 := by omega
      have hdiv2 : ((k + 1) / 2 + 1) / 2 = (k + 3) / 4 := by omega
      have hle_kb : n ≤ k4Bound ((k + 1) / 2) := by
        rw [k4Bound_def, hdiv1, hdiv2]
        exact hk_bound
      have hmono : k4Bound ((k + 1) / 2) ≤ k4Bound (m - 1) :=
        k4Bound_mono (by dsimp [k]; omega)
      rw [k4ComplThresholdSeq_def] at hlo
      omega
  have hle_even : ((completeEquipartiteGraph n 4)ᶜ).thresholdNumber ≤ 2 * m :=
    thresholdNumber_le_of_isKThresholdGraph
      (isKThresholdGraph_compl_four_even_of_le
        (by rw [k4ComplThresholdSeq_def] at hhi; omega))
  split_ifs with heq
  · subst heq
    rw [k4ComplThresholdSeq_def]
    have hodd := thresholdNumber_le_of_isKThresholdGraph (isKThresholdGraph_compl_four_odd hm)
    rw [k4ComplThresholdSeq_def] at hge_odd
    omega
  · have hge_even : 2 * m ≤ ((completeEquipartiteGraph n 4)ᶜ).thresholdNumber := by
      by_contra hlt
      have hk : ((completeEquipartiteGraph n 4)ᶜ).IsKThresholdGraph (2 * m - 1) :=
        thresholdNumber_le_iff.mp (by omega)
      have hcard := card_compl_k4_le_of_rep_odd hm hk
      rw [k4ComplThresholdSeq_def] at hlo heq
      omega
    omega

/-- Exact threshold number formula for `nK_4 = (completeEquipartiteGraph n 4)ᶜ` (`n ≥ 1`),
stating existence and uniqueness of the threshold index `m ≥ 1` with `t_{m-1} ≤ n < t_m`. -/
theorem mainTheoremK4_ii {n : ℕ} (hn : 1 ≤ n) :
    ∃! m : ℕ, 1 ≤ m ∧ k4ComplThresholdSeq (m - 1) ≤ n ∧ n < k4ComplThresholdSeq m ∧
      ((completeEquipartiteGraph n 4)ᶜ).thresholdNumber =
        if n = k4ComplThresholdSeq (m - 1) then 2 * m - 1 else 2 * m := by
  obtain ⟨m, ⟨hm, hlo, hhi⟩, huniq⟩ := exists_unique_k4ComplThresholdIdx hn
  refine ⟨m, ⟨hm, hlo, hhi, thresholdNumber_compl_four_eq hn hm hlo hhi⟩, ?_⟩
  rintro m' ⟨hm', hlo', hhi', -⟩
  exact huniq m' ⟨hm', hlo', hhi'⟩

/-- Exact threshold number of `K_{n×4} = completeEquipartiteGraph n 4` for `n ≥ 2` and
`s_{m-1} ≤ n < s_m` (`m ≥ 1`). -/
theorem thresholdNumber_four_eq {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hlo : k4EquipartiteThresholdSeq (m - 1) ≤ n) (hhi : n < k4EquipartiteThresholdSeq m) :
    (completeEquipartiteGraph n 4).thresholdNumber =
      if n = k4EquipartiteThresholdSeq (m - 1) then 2 * m else 2 * m + 1 := by
  have hcompl_div : ((completeEquipartiteGraph n 4)ᶜ).thresholdNumber / 2 = m := by
    have ht_lo : k4ComplThresholdSeq (m - 1) < n := by
      rw [k4ComplThresholdSeq_def]; rw [k4EquipartiteThresholdSeq_def] at hlo; omega
    have ht_le : n ≤ k4ComplThresholdSeq m := by
      rw [k4ComplThresholdSeq_def]; rw [k4EquipartiteThresholdSeq_def] at hhi; omega
    rcases ht_le.eq_or_lt with ht_eq | ht_lt
    · have hlt_next : n < k4ComplThresholdSeq (m + 1) :=
        ht_eq ▸ strictMono_k4ComplThresholdSeq (Nat.lt_succ_self m)
      have hc := thresholdNumber_compl_four_eq (by omega) (by omega : 1 ≤ m + 1)
        (by simpa [Nat.succ_sub_one] using ht_eq.ge) hlt_next
      simp only [Nat.succ_sub_one, ht_eq, ↓reduceIte] at hc
      rw [hc]; omega
    · have hc := thresholdNumber_compl_four_eq (by omega) hm ht_lo.le ht_lt
      simp only [ht_lo.ne', ↓reduceIte] at hc
      rw [hc]; omega
  have hdiv := thresholdNumber_compl_div_two (completeEquipartiteGraph n 4)
  rw [hcompl_div] at hdiv
  split_ifs with heq
  · subst heq
    rw [k4EquipartiteThresholdSeq_def]
    have hle := thresholdNumber_le_of_isKThresholdGraph
      (isKThresholdGraph_completeEquipartite_four_even hm)
    rw [k4EquipartiteThresholdSeq_def] at hdiv
    omega
  · have hge : 2 * m + 1 ≤ (completeEquipartiteGraph n 4).thresholdNumber := by
      by_contra hlt
      have hk : (completeEquipartiteGraph n 4).IsKThresholdGraph (2 * m) :=
        thresholdNumber_le_iff.mp (by omega)
      have hcard := card_completeEquipartite_k4_le_of_rep_even hm hk
      rw [k4EquipartiteThresholdSeq_def] at hlo heq
      omega
    omega

/-- Exact threshold number formula for `K_{n×4} = completeEquipartiteGraph n 4` (`n ≥ 2`),
stating existence and uniqueness of the threshold index `m ≥ 1` with `s_{m-1} ≤ n < s_m`. -/
theorem mainTheoremK4_i {n : ℕ} (hn : 2 ≤ n) :
    ∃! m : ℕ, 1 ≤ m ∧ k4EquipartiteThresholdSeq (m - 1) ≤ n ∧
      n < k4EquipartiteThresholdSeq m ∧
      (completeEquipartiteGraph n 4).thresholdNumber =
        if n = k4EquipartiteThresholdSeq (m - 1) then 2 * m else 2 * m + 1 := by
  obtain ⟨m, ⟨hm, hlo, hhi⟩, huniq⟩ := exists_unique_k4EquipartiteThresholdIdx hn
  refine ⟨m, ⟨hm, hlo, hhi, thresholdNumber_four_eq hn hm hlo hhi⟩, ?_⟩
  rintro m' ⟨hm', hlo', hhi', -⟩
  exact huniq m' ⟨hm', hlo', hhi'⟩

end MainTheoremK4

section WitnessesAndJamisonSprague

/-- Concrete evaluation at `n = 1`: `Θ(1K_4) = 1`. -/
theorem thresholdNumber_compl_four_one :
    ((completeEquipartiteGraph 1 4)ᶜ).thresholdNumber = 1 := by
  simpa [k4ComplThresholdSeq_def, k4Bound_def] using
    thresholdNumber_compl_four_eq (n := 1) (m := 1) (by decide) (by decide)
      (by rw [k4ComplThresholdSeq_def, k4Bound_def]; decide)
      (by rw [k4ComplThresholdSeq_def, k4Bound_def]; decide)

/-- Concrete evaluation at `n = 2`: `Θ(K_{2×4}) = 2` and `Θ(2K_4) = 3`. -/
theorem thresholdNumber_four_two_pair :
    (completeEquipartiteGraph 2 4).thresholdNumber = 2 ∧
      ((completeEquipartiteGraph 2 4)ᶜ).thresholdNumber = 3 := by
  refine ⟨?_, ?_⟩
  · simpa [k4EquipartiteThresholdSeq_def, k4Bound_def] using
      thresholdNumber_four_eq (n := 2) (m := 1) (by decide) (by decide)
        (by rw [k4EquipartiteThresholdSeq_def, k4Bound_def]; decide)
        (by rw [k4EquipartiteThresholdSeq_def, k4Bound_def]; decide)
  · simpa [k4ComplThresholdSeq_def, k4Bound_def, Nat.choose_eq_zero_of_lt] using
      thresholdNumber_compl_four_eq (n := 2) (m := 2) (by decide) (by decide)
        (by rw [k4ComplThresholdSeq_def, k4Bound_def]; decide)
        (by rw [k4ComplThresholdSeq_def, k4Bound_def]; decide)

/-- Concrete evaluation at `n = 3`: `Θ(K_{3×4}) = 4` and `Θ(3K_4) = 5`. -/
theorem thresholdNumber_four_three_pair :
    (completeEquipartiteGraph 3 4).thresholdNumber = 4 ∧
      ((completeEquipartiteGraph 3 4)ᶜ).thresholdNumber = 5 := by
  refine ⟨?_, ?_⟩
  · simpa [k4EquipartiteThresholdSeq_def, k4Bound_def, Nat.choose_eq_zero_of_lt] using
      thresholdNumber_four_eq (n := 3) (m := 2) (by decide) (by decide)
        (by rw [k4EquipartiteThresholdSeq_def, k4Bound_def]; decide)
        (by rw [k4EquipartiteThresholdSeq_def, k4Bound_def]; decide)
  · simpa [k4ComplThresholdSeq_def, k4Bound_def, Nat.choose_eq_zero_of_lt] using
      thresholdNumber_compl_four_eq (n := 3) (m := 3) (by decide) (by decide)
        (by rw [k4ComplThresholdSeq_def, k4Bound_def]; decide)
        (by rw [k4ComplThresholdSeq_def, k4Bound_def]; decide)

/-- Concrete evaluation at `n = 4`: `Θ(K_{4×4}) = 6` and `Θ(4K_4) = 7`, realizing the `k = 3`
Jamison--Sprague pair `(6, 7)`. -/
theorem thresholdNumber_four_four_pair :
    (completeEquipartiteGraph 4 4).thresholdNumber = 6 ∧
      ((completeEquipartiteGraph 4 4)ᶜ).thresholdNumber = 7 := by
  refine ⟨?_, ?_⟩
  · simpa [k4EquipartiteThresholdSeq_def, k4Bound_def, Nat.choose_eq_zero_of_lt] using
      thresholdNumber_four_eq (n := 4) (m := 3) (by decide) (by decide)
        (by rw [k4EquipartiteThresholdSeq_def, k4Bound_def]; decide)
        (by rw [k4EquipartiteThresholdSeq_def, k4Bound_def]; decide)
  · simpa [k4ComplThresholdSeq_def, k4Bound_def, Nat.choose_eq_zero_of_lt] using
      thresholdNumber_compl_four_eq (n := 4) (m := 4) (by decide) (by decide)
        (by rw [k4ComplThresholdSeq_def, k4Bound_def]; decide)
        (by rw [k4ComplThresholdSeq_def, k4Bound_def]; decide)

/-- Concrete evaluation at `n = 5`: `Θ(K_{5×4}) = 8` and `Θ(5K_4) = 9`, realizing the `k = 4`
Jamison--Sprague pair `(8, 9)`. -/
theorem thresholdNumber_four_five_pair :
    (completeEquipartiteGraph 5 4).thresholdNumber = 8 ∧
      ((completeEquipartiteGraph 5 4)ᶜ).thresholdNumber = 9 := by
  refine ⟨?_, ?_⟩
  · simpa [k4EquipartiteThresholdSeq_def, k4Bound_def, Nat.choose_eq_zero_of_lt] using
      thresholdNumber_four_eq (n := 5) (m := 4) (by decide) (by decide)
        (by rw [k4EquipartiteThresholdSeq_def, k4Bound_def]; decide)
        (by rw [k4EquipartiteThresholdSeq_def, k4Bound_def]; decide)
  · simpa [k4ComplThresholdSeq_def, k4Bound_def] using
      thresholdNumber_compl_four_eq (n := 5) (m := 5) (by decide) (by decide)
        (by rw [k4ComplThresholdSeq_def, k4Bound_def]; decide)
        (by rw [k4ComplThresholdSeq_def, k4Bound_def]; decide)

/-- Concrete evaluation at `n = 6`: `Θ(K_{6×4}) = 10` and `Θ(6K_4) = 10`. -/
theorem thresholdNumber_four_six_pair :
    (completeEquipartiteGraph 6 4).thresholdNumber = 10 ∧
      ((completeEquipartiteGraph 6 4)ᶜ).thresholdNumber = 10 := by
  refine ⟨?_, ?_⟩
  · simpa [k4EquipartiteThresholdSeq_def, k4Bound_def] using
      thresholdNumber_four_eq (n := 6) (m := 5) (by decide) (by decide)
        (by rw [k4EquipartiteThresholdSeq_def, k4Bound_def]; decide)
        (by rw [k4EquipartiteThresholdSeq_def, k4Bound_def]; decide)
  · simpa [k4ComplThresholdSeq_def, k4Bound_def] using
      thresholdNumber_compl_four_eq (n := 6) (m := 5) (by decide) (by decide)
        (by rw [k4ComplThresholdSeq_def, k4Bound_def]; decide)
        (by rw [k4ComplThresholdSeq_def, k4Bound_def]; decide)

/-- Concrete evaluation at `n = 7` (`t_5 = 7`, exercising nontrivial Type II and Type IV blocks):
`Θ(K_{7×4}) = 11` and `Θ(7K_4) = 11`. -/
theorem thresholdNumber_four_seven_pair :
    (completeEquipartiteGraph 7 4).thresholdNumber = 11 ∧
      ((completeEquipartiteGraph 7 4)ᶜ).thresholdNumber = 11 := by
  refine ⟨?_, ?_⟩
  · simpa [k4EquipartiteThresholdSeq_def, k4Bound_def] using
      thresholdNumber_four_eq (n := 7) (m := 5) (by decide) (by decide)
        (by rw [k4EquipartiteThresholdSeq_def, k4Bound_def]; decide)
        (by rw [k4EquipartiteThresholdSeq_def, k4Bound_def]; decide)
  · simpa [k4ComplThresholdSeq_def, k4Bound_def] using
      thresholdNumber_compl_four_eq (n := 7) (m := 6) (by decide) (by decide)
        (by rw [k4ComplThresholdSeq_def, k4Bound_def]; decide)
        (by rw [k4ComplThresholdSeq_def, k4Bound_def]; decide)

/-- Realization of the Jamison--Sprague pairs strictly within `{K_{n×4}, nK_4}`: for
`k ∈ {1, 2, 3, 4}` (via `G = K_{t_k × 4}`) and all `7 ≤ k` (via `G = (s_{k-1} + 1) K_4`),
there exist `2 ≤ n` and `G ∈ {K_{n×4}, nK_4}` with `Θ(G) = 2 * k` and `Θ(Gᶜ) = 2 * k + 1`. -/
theorem jamisonSprague_of_k4 {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ 7 ≤ k) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n × Fin 4)),
      2 ≤ n ∧
      (G = completeEquipartiteGraph n 4 ∨ G = (completeEquipartiteGraph n 4)ᶜ) ∧
      G.thresholdNumber = 2 * k ∧ Gᶜ.thresholdNumber = 2 * k + 1 := by
  rcases hk with rfl | rfl | rfl | rfl | hk7
  · exact ⟨2, completeEquipartiteGraph 2 4, by decide, Or.inl rfl, thresholdNumber_four_two_pair⟩
  · exact ⟨3, completeEquipartiteGraph 3 4, by decide, Or.inl rfl, thresholdNumber_four_three_pair⟩
  · exact ⟨4, completeEquipartiteGraph 4 4, by decide, Or.inl rfl, thresholdNumber_four_four_pair⟩
  · exact ⟨5, completeEquipartiteGraph 5 4, by decide, Or.inl rfl, thresholdNumber_four_five_pair⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 7 := ⟨k - 7, by omega⟩
    let n := k4EquipartiteThresholdSeq (j + 6) + 1
    have hch : 3 ≤ ((j + 6) / 2).choose 2 := by
      have hle := Nat.choose_le_choose 2 (by omega : 3 ≤ (j + 6) / 2)
      have h3 : (3 : ℕ).choose 2 = 3 := by decide
      omega
    have hstep : k4Bound (j + 7) = k4Bound (j + 6) + 1 + ((j + 6) / 2).choose 2 :=
      k4Bound_succ (j + 6)
    have hn2 : 2 ≤ n := by
      dsimp [n]; rw [k4EquipartiteThresholdSeq_def]; omega
    refine ⟨n, (completeEquipartiteGraph n 4)ᶜ, hn2, Or.inr rfl, ?_, ?_⟩
    · have ht_lo : k4ComplThresholdSeq (j + 6) < n := by
        dsimp [n]; rw [k4ComplThresholdSeq_def, k4EquipartiteThresholdSeq_def]; omega
      have ht_hi : n < k4ComplThresholdSeq (j + 7) := by
        dsimp [n]; rw [k4EquipartiteThresholdSeq_def, k4ComplThresholdSeq_def]; omega
      have h1 := thresholdNumber_compl_four_eq (n := n) (m := j + 7)
        (by omega) (by omega) ht_lo.le ht_hi
      simpa [ht_lo.ne'] using h1
    · rw [compl_compl]
      have hs_lo : k4EquipartiteThresholdSeq (j + 6) < n := by dsimp [n]; omega
      have hs_hi : n < k4EquipartiteThresholdSeq (j + 7) := by
        dsimp [n]; rw [k4EquipartiteThresholdSeq_def, k4EquipartiteThresholdSeq_def]; omega
      have h2 := thresholdNumber_four_eq (n := n) (m := j + 7)
        hn2 (by omega) hs_lo.le hs_hi
      simpa [hs_lo.ne'] using h2

/-- Combined small-part resolution of the Jamison--Sprague conjecture: for every `1 ≤ k`, there
exist `2 ≤ n`, `t ∈ {3, 4}`, and `G ∈ {K_{n×t}, nK_t}` satisfying `Θ(G) = 2 * k` and
`Θ(Gᶜ) = 2 * k + 1` (using `K_{4×4}` at `k = 3` and `{K_{n×3}, nK_3}` for all `k ≠ 3`). -/
theorem jamisonSprague_of_k3_and_k4 {k : ℕ} (hk : 1 ≤ k) :
    ∃ (n t : ℕ) (G : SimpleGraph (Fin n × Fin t)),
      2 ≤ n ∧ (t = 3 ∨ t = 4) ∧
      (G = completeEquipartiteGraph n t ∨ G = (completeEquipartiteGraph n t)ᶜ) ∧
      G.thresholdNumber = 2 * k ∧ Gᶜ.thresholdNumber = 2 * k + 1 := by
  by_cases hk3 : k = 3
  · subst hk3
    exact ⟨4, 4, completeEquipartiteGraph 4 4, by decide, Or.inr rfl, Or.inl rfl,
      thresholdNumber_four_four_pair⟩
  · have hk_cases : k = 1 ∨ k = 2 ∨ 4 ≤ k := by omega
    obtain ⟨n, G, hn, hG, hpair⟩ := jamisonSprague_of_k3 hk_cases
    exact ⟨n, 3, G, hn, Or.inl rfl, hG, hpair⟩

end WitnessesAndJamisonSprague

end Papers.arxiv_2212_00745
