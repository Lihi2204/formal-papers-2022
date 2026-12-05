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

public import PaperLib.LinearAlgebra.LinearIndependent.RealInterval
public import Papers.arxiv_2212_00745.IntervalSeparation
public import Papers.arxiv_2212_00745.K3Assign
public import Papers.arxiv_2212_00745.K3Bounds

import Mathlib.Data.Rat.Encodable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Exact Threshold Numbers of `K_{n×3}` and `nK_3` and Jamison--Sprague Cases

Threshold-jump sequences `p_m` and `q_m`, upper-bound threshold constructions, exact threshold
numbers `Θ(K_{n×3})` (`2 ≤ n`) and `Θ(nK_3)` (`1 ≤ n`), concrete small-`n` evaluations
(`n = 1..6`), and the exact `{K_{n×3}, nK_3}` realization (`k = 1, 2` and `4 ≤ k`, with sharpness
at `k = 3`) of the Jamison--Sprague conjecture from Kittipassorn and Sumalroj, *Multithreshold
multipartite graphs with small parts* (`arXiv:2212.00745`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_00745.k3EquipartiteThresholdSeq`,
  `Papers.arxiv_2212_00745.k3ComplThresholdSeq`,
  `Papers.arxiv_2212_00745.strictMono_k3EquipartiteThresholdSeq`,
  `Papers.arxiv_2212_00745.strictMono_k3ComplThresholdSeq`,
  `Papers.arxiv_2212_00745.exists_unique_k3EquipartiteThresholdIdx`,
  `Papers.arxiv_2212_00745.exists_unique_k3ComplThresholdIdx`
* `Papers.arxiv_2212_00745.isKThresholdGraph_compl_three_even_of_lt`,
  `Papers.arxiv_2212_00745.isKThresholdGraph_compl_three_odd`,
  `Papers.arxiv_2212_00745.isKThresholdGraph_completeEquipartite_three_even`
* `Papers.arxiv_2212_00745.thresholdNumber_compl_three_eq`,
  `Papers.arxiv_2212_00745.mainTheoremK3_ii`,
  `Papers.arxiv_2212_00745.thresholdNumber_three_eq`,
  `Papers.arxiv_2212_00745.mainTheoremK3_i`
* `Papers.arxiv_2212_00745.thresholdNumber_three_one_pair` through
  `Papers.arxiv_2212_00745.thresholdNumber_three_six_pair`,
  `Papers.arxiv_2212_00745.jamisonSprague_of_k3`,
  `Papers.arxiv_2212_00745.not_jamisonSprague_of_k3_three`

## Source correspondence

* `main.tex` (`arXiv:2212.00745`):
  - Theorem `\label{Main theorem K3}` `(i)` & `(ii)` (L161–187, L467–518, L679–710) —
    `Papers.arxiv_2212_00745.k3EquipartiteThresholdSeq`,
    `Papers.arxiv_2212_00745.k3ComplThresholdSeq`,
    `Papers.arxiv_2212_00745.isKThresholdGraph_compl_three_even_of_lt`,
    `Papers.arxiv_2212_00745.isKThresholdGraph_compl_three_odd`,
    `Papers.arxiv_2212_00745.isKThresholdGraph_completeEquipartite_three_even`,
    `Papers.arxiv_2212_00745.thresholdNumber_three_eq`,
    `Papers.arxiv_2212_00745.mainTheoremK3_i`,
    `Papers.arxiv_2212_00745.thresholdNumber_compl_three_eq`,
    `Papers.arxiv_2212_00745.mainTheoremK3_ii`.
    Note: `main.tex` L467 and L679 swap `(i)` and `(ii)` in their proof headings, whereas the
    theorem statement L161–187 defines `(i)` for `K_{n×3}` and `(ii)` for `nK_3`; our naming
    follows the theorem statement L161–187.
  - Conjecture `\label{conj}` (`K_3` family instances, L128–131, L159) —
    `Papers.arxiv_2212_00745.jamisonSprague_of_k3`,
    `Papers.arxiv_2212_00745.not_jamisonSprague_of_k3_three`, and concrete evaluations
    `Papers.arxiv_2212_00745.thresholdNumber_three_one_pair` through
    `Papers.arxiv_2212_00745.thresholdNumber_three_six_pair`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_00745

open SimpleGraph

section ThresholdSequences

/-- Threshold-jump sequence `p_m = m + m.choose 3 + 2` governing `Θ(K_{n×3})`. -/
def k3EquipartiteThresholdSeq (m : ℕ) : ℕ :=
  m + m.choose 3 + 2

theorem k3EquipartiteThresholdSeq_def (m : ℕ) :
    k3EquipartiteThresholdSeq m = m + m.choose 3 + 2 := by rfl

/-- Threshold-jump sequence `q_m = m + m.choose 3 + 1` governing `Θ(nK_3)`. -/
def k3ComplThresholdSeq (m : ℕ) : ℕ :=
  m + m.choose 3 + 1

theorem k3ComplThresholdSeq_def (m : ℕ) :
    k3ComplThresholdSeq m = m + m.choose 3 + 1 := by rfl

/-- Strict monotonicity of `k3ComplThresholdSeq`. -/
theorem strictMono_k3ComplThresholdSeq : StrictMono k3ComplThresholdSeq := by
  intro a b hab
  have hch : a.choose 3 ≤ b.choose 3 := Nat.choose_le_choose 3 hab.le
  rw [k3ComplThresholdSeq_def, k3ComplThresholdSeq_def]
  omega

/-- Strict monotonicity of `k3EquipartiteThresholdSeq`. -/
theorem strictMono_k3EquipartiteThresholdSeq : StrictMono k3EquipartiteThresholdSeq := by
  intro a b hab
  have hch : a.choose 3 ≤ b.choose 3 := Nat.choose_le_choose 3 hab.le
  rw [k3EquipartiteThresholdSeq_def, k3EquipartiteThresholdSeq_def]
  omega

private lemma exists_unique_thresholdIdx {f : ℕ → ℕ} (hf : StrictMono f)
    (hunb : ∀ k, k < f k) {n : ℕ} (h0 : f 0 ≤ n) :
    ∃! m : ℕ, 1 ≤ m ∧ f (m - 1) ≤ n ∧ n < f m := by
  classical
  have hex : ∃ k, n < f k := ⟨n + 1, lt_of_le_of_lt (Nat.le_succ n) (hunb (n + 1))⟩
  let m := Nat.find hex
  have hm_lt : n < f m := Nat.find_spec hex
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hz : m = 0 := by omega
    rw [hz] at hm_lt
    omega
  have hm_lo : f (m - 1) ≤ n := by
    have hnot := Nat.find_min hex (m := m - 1) (by omega)
    omega
  refine ⟨m, ⟨hm_pos, hm_lo, hm_lt⟩, fun m' ⟨hm'_pos, hm'_lo, hm'_lt⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : f m' ≤ f (m - 1) := hf.monotone (by omega)
    omega
  · have hle : f m ≤ f (m' - 1) := hf.monotone (by omega)
    omega

/-- For every `1 ≤ n`, there is a unique `1 ≤ m` with `q_{m-1} ≤ n < q_m`. -/
theorem exists_unique_k3ComplThresholdIdx {n : ℕ} (hn : 1 ≤ n) :
    ∃! m : ℕ, 1 ≤ m ∧ k3ComplThresholdSeq (m - 1) ≤ n ∧ n < k3ComplThresholdSeq m :=
  exists_unique_thresholdIdx strictMono_k3ComplThresholdSeq
    (fun k ↦ by rw [k3ComplThresholdSeq_def]; omega)
    (by rw [k3ComplThresholdSeq_def]; simpa using hn)

/-- For every `2 ≤ n`, there is a unique `1 ≤ m` with `p_{m-1} ≤ n < p_m`. -/
theorem exists_unique_k3EquipartiteThresholdIdx {n : ℕ} (hn : 2 ≤ n) :
    ∃! m : ℕ, 1 ≤ m ∧
      k3EquipartiteThresholdSeq (m - 1) ≤ n ∧ n < k3EquipartiteThresholdSeq m :=
  exists_unique_thresholdIdx strictMono_k3EquipartiteThresholdSeq
    (fun k ↦ by rw [k3EquipartiteThresholdSeq_def]; omega)
    (by rw [k3EquipartiteThresholdSeq_def]; simpa using hn)

end ThresholdSequences

section UpperBoundConstructions

private lemma compl_adj_three_eq {n m : ℕ} {a : Fin m → ℝ} {r : Fin n × Fin 3 → ℝ}
    (hr : IsThreeSetAssignment a r) {u v : Fin n × Fin 3}
    (hadj : ((completeEquipartiteGraph n 3)ᶜ).Adj u v) :
    ∃ i : Fin m, a i ≤ r u + r v ∧ r u + r v ≤ a i + 0 := by
  rw [compl_adj, completeEquipartiteGraph_adj, not_not] at hadj
  obtain ⟨l, hl⟩ := exists_eq_of_isThreeSetAssignment hr u.1 fun h ↦ hadj.1 (Prod.ext hadj.2 h)
  rcases u with ⟨p, x⟩
  rcases v with ⟨q, y⟩
  rcases hadj with ⟨-, hpq⟩
  dsimp only at hpq hl
  subst hpq
  exact ⟨l, by linarith, by linarith⟩

private lemma compl_nadj_three_avoid {n m : ℕ} {a : Fin m → ℝ} {r : Fin n × Fin 3 → ℝ}
    (ha_li : LinearIndependent ℚ a) (hr : IsThreeSetAssignment a r)
    {u v : Fin n × Fin 3} (huv : u ≠ v)
    (hna : ¬ ((completeEquipartiteGraph n 3)ᶜ).Adj u v) (i : Fin m) :
    r u + r v < a i ∨ a i + 0 < r u + r v := by
  rw [compl_adj, completeEquipartiteGraph_adj, not_and, not_not] at hna
  simpa using lt_or_gt_of_ne (rankSum_ne_of_isThreeSetAssignment ha_li hr (hna huv) u.2 v.2 i)

private lemma exists_linIndep_of_step_Ioo {M : ℕ} {l u : Fin M → ℝ}
    (hlu : ∀ i : Fin M, l i < u i) (hul : ∀ i j : Fin M, i < j → u i ≤ l j) :
    ∃ a : Fin M → ℝ, LinearIndependent ℚ a ∧ StrictMono a ∧ ∀ i, a i ∈ Set.Ioo (l i) (u i) := by
  obtain ⟨a, ha_li, ha_mem⟩ := Real.exists_linearIndependent_mem_Ioo_fin ℚ hlu
  exact ⟨a, ha_li, fun i j hij ↦ (ha_mem i).2.trans_le ((hul i j hij).trans (ha_mem j).1.le),
    ha_mem⟩

private lemma threeSetRanks_piecewise_Ioo {n n₀ m M : ℕ} (hn₀ : n₀ = (m - 1) + (m - 1).choose 3)
    {a : Fin M → ℝ} (ha_li : LinearIndependent ℚ a) (f : Fin (m - 1) ↪ Fin M) (d : Fin n → Fin M)
    (hf : ∀ (p : Fin n) (i : Fin (m - 1)), n₀ ≤ p.1 → f i ≠ d p)
    (hd : ∀ ⦃p q : Fin n⦄, p ≠ q → n₀ ≤ p.1 → n₀ ≤ q.1 → d p ≠ d q)
    (h01 : ∀ i : Fin (m - 1), a (f i) ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ r : Fin n × Fin 3 → ℝ, IsThreeSetAssignment a r ∧
      (∀ (p : Fin n) (v : Fin 3), p.1 < n₀ → r (p, v) ∈ Set.Ioo (-1 / 2 : ℝ) 1) ∧
      (∀ (p : Fin n) (v : Fin 3), n₀ ≤ p.1 → r (p, v) = a (d p) / 2) := by
  obtain ⟨r, hr, hr_lo, hr_hi⟩ :=
    exists_threeSetAssignment_piecewise hn₀ ha_li.injective f d hf hd
  refine ⟨r, hr, ?_, hr_hi⟩
  intro p v hp
  obtain ⟨i, j, l, hrv⟩ := hr_lo p v hp
  obtain ⟨hi0, hi1⟩ := h01 i
  obtain ⟨hj0, hj1⟩ := h01 j
  obtain ⟨hl0, hl1⟩ := h01 l
  rw [hrv]
  exact ⟨by linarith, by linarith⟩

/-- Even-threshold upper-bound construction for `nK_3`: whenever `n < q_m`, the graph
`nK_3 = (completeEquipartiteGraph n 3)ᶜ` is a `(2 * m)`-threshold graph. -/
theorem isKThresholdGraph_compl_three_even_of_lt {n m : ℕ} (hhi : n < k3ComplThresholdSeq m) :
    ((completeEquipartiteGraph n 3)ᶜ).IsKThresholdGraph (2 * m) := by
  obtain ⟨a, ha_mono, ha_li, -⟩ :=
    Real.exists_strictMono_linearIndependent_mem_Ioo ℚ m zero_lt_one
  obtain ⟨r, hr⟩ := exists_threeSetAssignment_of_le ha_li.injective
    (by rw [k3ComplThresholdSeq_def] at hhi; omega : n ≤ m + m.choose 3)
  exact isKThresholdGraph_even_of_interval_avoiding (c := a) (δ := 0)
    (fun _ ↦ le_rfl) (fun i j hij ↦ by simpa using ha_mono hij)
    (fun u v hadj ↦ compl_adj_three_eq hr hadj)
    fun u v huv hna i ↦ compl_nadj_three_avoid ha_li hr huv hna i

/-- Odd-threshold upper-bound construction for `nK_3` at the jump value `n = q_{m-1}` (`1 ≤ m`):
`(q_{m-1})K_3` is a `(2 * m - 1)`-threshold graph. -/
theorem isKThresholdGraph_compl_three_odd {m : ℕ} (hm : 1 ≤ m) :
    ((completeEquipartiteGraph (k3ComplThresholdSeq (m - 1)) 3)ᶜ).IsKThresholdGraph
      (2 * m - 1) := by
  let n := k3ComplThresholdSeq (m - 1)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  let l : Fin m → ℝ := fun i ↦ if i.1 < m - 1 then (i.1 : ℝ) / m else 2
  let u : Fin m → ℝ := fun i ↦ if i.1 < m - 1 then ((i.1 : ℝ) + 1) / m else 3
  obtain ⟨a, ha_li, ha_mono, ha_mem⟩ := exists_linIndep_of_step_Ioo
    (l := l) (u := u)
    (fun i ↦ by
      dsimp only [l, u]
      split_ifs
      · exact div_lt_div_of_pos_right (lt_add_one _) hm_pos
      · norm_num)
    (fun i j hij ↦ by
      have hi_lt : i.1 < m - 1 := by
        have := Fin.lt_def.mp hij
        have := j.isLt
        omega
      dsimp only [u, l]
      simp only [hi_lt, ↓reduceIte]
      split_ifs
      · have hij' : (i.1 : ℝ) + 1 ≤ j.1 := by exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.mp hij)
        gcongr
      · have hdiv : ((i.1 : ℝ) + 1) / m < 1 :=
          (div_lt_one hm_pos).mpr (by exact_mod_cast (by omega : i.1 + 1 < m))
        linarith)
  let lastM : Fin m := ⟨m - 1, by omega⟩
  let emb : Fin (m - 1) ↪ Fin m :=
    ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  obtain ⟨r, hr, hr_lo, hr_hi⟩ := threeSetRanks_piecewise_Ioo (n := n) (n₀ := n - 1)
    (by dsimp only [n]; rw [k3ComplThresholdSeq_def]; omega) ha_li emb (fun _ ↦ lastM)
    (fun _ i _ h ↦ by
      have := i.isLt
      have hv : i.1 = m - 1 := congrArg Fin.val h
      omega)
    (fun p q hpq hp hq ↦ absurd (Fin.ext (by omega)) hpq)
    (fun y ↦ by
      have hy := ha_mem (emb y)
      have hy_lt : (emb y).1 < m - 1 := y.isLt
      dsimp only [l, u] at hy
      simp only [hy_lt, ↓reduceIte] at hy
      have h0 : (0 : ℝ) ≤ (y.1 : ℝ) / m := by positivity
      have h1 : ((y.1 : ℝ) + 1) / m ≤ 1 :=
        (div_le_one hm_pos).mpr (by exact_mod_cast (by omega : y.1 + 1 ≤ m))
      exact ⟨h0.trans_lt hy.1, hy.2.trans_le h1⟩)
  have hrank : ∀ w : Fin n × Fin 3, r w ≤ a lastM / 2 := by
    rintro ⟨p, v⟩
    by_cases hp : p.1 < n - 1
    · have hlast : 2 < a lastM := by simpa [l, lastM] using (ha_mem lastM).1
      linarith [(hr_lo p v hp).2]
    · exact (hr_hi p v (by omega)).le
  refine isKThresholdGraph_odd_of_interval_avoiding hm (c := a) (δ := fun _ ↦ 0)
    (fun _ ↦ le_rfl) (fun i j hij ↦ by simpa using ha_mono hij)
    (fun u v hadj ↦ compl_adj_three_eq hr hadj)
    (fun u v huv hna i ↦ compl_nadj_three_avoid ha_li hr huv hna i)
    fun u v _ ↦ by simpa using add_le_add (hrank u) (hrank v)

/-- Even-threshold upper-bound construction for `K_{n×3}` at the jump value `n = p_{m-1}`
(`1 ≤ m`): `K_{p_{m-1}×3}` is a `(2 * m)`-threshold graph. -/
theorem isKThresholdGraph_completeEquipartite_three_even {m : ℕ} (hm : 1 ≤ m) :
    (completeEquipartiteGraph (k3EquipartiteThresholdSeq (m - 1)) 3).IsKThresholdGraph
      (2 * m) := by
  let n := k3EquipartiteThresholdSeq (m - 1)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  let l : Fin (m + 1) → ℝ := fun i ↦
    if i.1 = 0 then -4 else if i.1 < m then ((i.1 : ℝ) - 1) / m else 3
  let u : Fin (m + 1) → ℝ := fun i ↦
    if i.1 = 0 then -3 else if i.1 < m then (i.1 : ℝ) / m else 4
  obtain ⟨a, ha_li, ha_mono, ha_mem⟩ := exists_linIndep_of_step_Ioo
    (l := l) (u := u)
    (fun i ↦ by
      dsimp only [l, u]
      split_ifs
      · norm_num
      · exact div_lt_div_of_pos_right (by linarith) hm_pos
      · norm_num)
    (fun i j hij ↦ by
      have hij_nat : i.1 < j.1 := Fin.lt_def.mp hij
      dsimp only [u, l]
      split_ifs with hi0 hj0 hjm hi_m hj0' hjm'
      · omega
      · have : (1 : ℝ) ≤ j.1 := by exact_mod_cast (by omega : 1 ≤ j.1)
        have : (0 : ℝ) ≤ ((j.1 : ℝ) - 1) / m := div_nonneg (by linarith) hm_pos.le
        linarith
      · norm_num
      · omega
      · have : (i.1 : ℝ) + 1 ≤ j.1 := by exact_mod_cast hij_nat
        have : (i.1 : ℝ) ≤ j.1 - 1 := by linarith
        gcongr
      · have hdiv : (i.1 : ℝ) / m ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hi_m.le)
        linarith
      · omega
      · omega
      · have := j.isLt
        omega)
  let lastM : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  let shift : Fin (m - 1) ↪ Fin (m + 1) :=
    ⟨fun i ↦ ⟨i.1 + 1, by omega⟩, fun _ _ h ↦
      Fin.ext (by have hval := congrArg Fin.val h; dsimp at hval; omega)⟩
  let d : Fin n → Fin (m + 1) := fun p ↦ if p.1 = n - 2 then 0 else lastM
  obtain ⟨r, hr, hr_lo, hr_hi⟩ := threeSetRanks_piecewise_Ioo (n := n) (n₀ := n - 2)
    (by dsimp only [n]; rw [k3EquipartiteThresholdSeq_def]; omega) ha_li shift d
    (fun p i _ h ↦ by
      have hi := i.isLt
      have hval : i.1 + 1 = (d p).1 := congrArg Fin.val h
      dsimp only [d] at hval
      split_ifs at hval <;> dsimp [lastM] at hval <;> omega)
    (fun p q hpq hp hq ↦ by
      have hn2 : 2 ≤ n := by dsimp only [n]; rw [k3EquipartiteThresholdSeq_def]; omega
      dsimp only [d]
      split_ifs with h1 h2 h2
      · exact absurd (Fin.ext (by omega)) hpq
      · exact fun h ↦ by have hval : (0 : ℕ) = m := congrArg Fin.val h; omega
      · exact fun h ↦ by have hval : m = 0 := congrArg Fin.val h; omega
      · exact absurd (Fin.ext (by omega)) hpq)
    (fun y ↦ by
      have hy_pos : (shift y).1 ≠ 0 := by change y.1 + 1 ≠ 0; omega
      have hy_lt : (shift y).1 < m := by have := y.isLt; change y.1 + 1 < m; omega
      have hy := ha_mem (shift y)
      dsimp only [l, u] at hy
      simp only [hy_pos, hy_lt, ↓reduceIte] at hy
      have h0 : (0 : ℝ) ≤ (((shift y).1 : ℝ) - 1) / m :=
        div_nonneg (by
          have : (1 : ℝ) ≤ (shift y).1 := by exact_mod_cast (by omega : 1 ≤ y.1 + 1)
          linarith) hm_pos.le
      have h1 : ((shift y).1 : ℝ) / m ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hy_lt.le)
      exact ⟨h0.trans_lt hy.1, hy.2.trans_le h1⟩)
  have hrank : ∀ w : Fin n × Fin 3, a 0 / 2 ≤ r w ∧ r w ≤ a lastM / 2 := by
    rintro ⟨p, v⟩
    have ha0 : a 0 < -3 := by simpa [l, u] using (ha_mem 0).2
    have haM : 3 < a lastM := by
      have hx := (ha_mem lastM).1
      dsimp [l, lastM] at hx
      simp only [Nat.ne_zero_of_lt hm, ↓reduceIte, lt_irrefl] at hx
      exact hx
    by_cases hp : p.1 < n - 2
    · obtain ⟨h1, h2⟩ := hr_lo p v hp
      exact ⟨by linarith, by linarith⟩
    · rw [hr_hi p v (by omega)]
      dsimp only [d]
      split_ifs
      · exact ⟨le_rfl, by linarith⟩
      · exact ⟨by linarith, le_rfl⟩
  refine isKThresholdGraph_compl_even_of_interval_avoiding hm (c := a) (δ := fun _ ↦ 0)
    (fun _ ↦ le_rfl) (fun i j hij ↦ by simpa using ha_mono hij)
    (fun u v huv hna ↦ by
      rw [completeEquipartiteGraph_adj, not_not] at hna
      obtain ⟨l, hl⟩ := exists_eq_of_isThreeSetAssignment hr u.1 fun h ↦ huv (Prod.ext hna h)
      rcases u with ⟨p, x⟩
      rcases v with ⟨q, y⟩
      dsimp only at hna hl
      subst hna
      exact ⟨l, by linarith, by linarith⟩)
    (fun u v hadj i ↦ by
      rw [completeEquipartiteGraph_adj] at hadj
      simpa using lt_or_gt_of_ne (rankSum_ne_of_isThreeSetAssignment ha_li hr hadj u.2 v.2 i))
    (fun u v _ ↦ by linarith [(hrank u).1, (hrank v).1])
    fun u v _ ↦ by simpa using add_le_add (hrank u).2 (hrank v).2

end UpperBoundConstructions

section MainTheorems

private lemma triColorMultiset_subset_of_pairs {n k : ℕ} {r : Fin n × Fin 3 → ℝ}
    {θ : Fin k → ℝ} {C : Finset ℕ} {p : Fin n}
    (hC : ∀ a b : Fin 3, a ≠ b → pairThresholdColor θ r (p, a) (p, b) ∈ C)
    {c : ℕ} (hc : c ∈ triColorMultiset θ r fun i ↦ (p, i)) : c ∈ C := by
  rw [triColorMultiset_def] at hc
  rcases (by simpa using hc :
    c = pairThresholdColor θ r (p, 0) (p, 1) ∨
    c = pairThresholdColor θ r (p, 0) (p, 2) ∨
    c = pairThresholdColor θ r (p, 1) (p, 2)) with rfl | rfl | rfl
  · exact hC 0 1 (by decide)
  · exact hC 0 2 (by decide)
  · exact hC 1 2 (by decide)

/-- Exact threshold number of `nK_3 = (completeEquipartiteGraph n 3)ᶜ` for `1 ≤ n` and
`q_{m-1} ≤ n < q_m` (`1 ≤ m`). -/
theorem thresholdNumber_compl_three_eq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hlo : k3ComplThresholdSeq (m - 1) ≤ n) (hhi : n < k3ComplThresholdSeq m) :
    ((completeEquipartiteGraph n 3)ᶜ).thresholdNumber =
      if n = k3ComplThresholdSeq (m - 1) then 2 * m - 1 else 2 * m := by
  have hge_odd : 2 * m - 1 ≤ ((completeEquipartiteGraph n 3)ᶜ).thresholdNumber := by
    rcases Nat.eq_or_lt_of_le hm with rfl | _
    · by_contra hlt
      have hz : ((completeEquipartiteGraph n 3)ᶜ).thresholdNumber = 0 := by omega
      rw [thresholdNumber_eq_zero_iff] at hz
      have hadj : ((completeEquipartiteGraph n 3)ᶜ).Adj (⟨0, hn⟩, 0) (⟨0, hn⟩, 1) := by
        simp [compl_adj]
      rw [hz] at hadj
      exact hadj
    · by_contra hlt
      have hk := maxOfN_compl
        (isKThresholdGraph_thresholdNumber (G := (completeEquipartiteGraph n 3)ᶜ))
      have hch := Nat.choose_le_choose 3
        (by omega : (((completeEquipartiteGraph n 3)ᶜ).thresholdNumber + 1) / 2 ≤ m - 1)
      rw [k3ComplThresholdSeq_def] at hlo
      omega
  have hle_even : ((completeEquipartiteGraph n 3)ᶜ).thresholdNumber ≤ 2 * m :=
    thresholdNumber_le_of_isKThresholdGraph (isKThresholdGraph_compl_three_even_of_lt hhi)
  split_ifs with heq
  · subst heq
    have hodd := thresholdNumber_le_of_isKThresholdGraph (isKThresholdGraph_compl_three_odd hm)
    omega
  · have hge_even : 2 * m ≤ ((completeEquipartiteGraph n 3)ᶜ).thresholdNumber := by
      by_contra hlt
      obtain ⟨r, θ, hrep⟩ := thresholdNumber_le_iff.mp
        (by omega : ((completeEquipartiteGraph n 3)ᶜ).thresholdNumber ≤ 2 * m - 1)
      have hcard := card_compl_without_last hm hrep
      let P := Finset.univ.filter fun p : Fin n ↦
        ∀ a b : Fin 3, a ≠ b → pairThresholdColor θ r (p, a) (p, b) ∈ Finset.range (m - 1)
      have hP := card_le_add_choose_three_of_palette
        (fun _ _ hpq f g ↦ noTwoSameColor_compl_of_inj hrep hpq f g)
        (fun _ _ hpq f g _ _ _ hp hq ↦ keyLowerBound_compl_of_inj hrep hpq f g hp hq)
        P (fun _ ↦ Function.Embedding.refl _) (Finset.range (m - 1))
        fun p hp _ hc ↦ triColorMultiset_subset_of_pairs (Finset.mem_filter.mp hp).2 hc
      rw [Finset.card_range] at hP
      rw [k3ComplThresholdSeq_def] at hlo heq
      dsimp only [P] at hP
      omega
    omega

/-- Exact threshold number formula for `nK_3 = (completeEquipartiteGraph n 3)ᶜ` (`1 ≤ n`),
stating existence and uniqueness of the threshold index `1 ≤ m` with `q_{m-1} ≤ n < q_m`. -/
theorem mainTheoremK3_ii {n : ℕ} (hn : 1 ≤ n) :
    ∃! m : ℕ, 1 ≤ m ∧ k3ComplThresholdSeq (m - 1) ≤ n ∧ n < k3ComplThresholdSeq m ∧
      ((completeEquipartiteGraph n 3)ᶜ).thresholdNumber =
        if n = k3ComplThresholdSeq (m - 1) then 2 * m - 1 else 2 * m := by
  obtain ⟨m, ⟨hm, hlo, hhi⟩, huniq⟩ := exists_unique_k3ComplThresholdIdx hn
  refine ⟨m, ⟨hm, hlo, hhi, thresholdNumber_compl_three_eq hn hm hlo hhi⟩, ?_⟩
  rintro m' ⟨hm', hlo', hhi', -⟩
  exact huniq m' ⟨hm', hlo', hhi'⟩

/-- Exact threshold number of `K_{n×3} = completeEquipartiteGraph n 3` for `2 ≤ n` and
`p_{m-1} ≤ n < p_m` (`1 ≤ m`). -/
theorem thresholdNumber_three_eq {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hlo : k3EquipartiteThresholdSeq (m - 1) ≤ n) (hhi : n < k3EquipartiteThresholdSeq m) :
    (completeEquipartiteGraph n 3).thresholdNumber =
      if n = k3EquipartiteThresholdSeq (m - 1) then 2 * m else 2 * m + 1 := by
  have hcompl_div : ((completeEquipartiteGraph n 3)ᶜ).thresholdNumber / 2 = m := by
    have hq_lo : k3ComplThresholdSeq (m - 1) < n := by
      rw [k3ComplThresholdSeq_def]
      rw [k3EquipartiteThresholdSeq_def] at hlo
      omega
    have hq_le : n ≤ k3ComplThresholdSeq m := by
      rw [k3ComplThresholdSeq_def]
      rw [k3EquipartiteThresholdSeq_def] at hhi
      omega
    rcases hq_le.eq_or_lt with hq_eq | hq_lt
    · have hlt_next : n < k3ComplThresholdSeq (m + 1) :=
        hq_eq ▸ strictMono_k3ComplThresholdSeq (Nat.lt_succ_self m)
      have hc := thresholdNumber_compl_three_eq (by omega) (by omega : 1 ≤ m + 1)
        (by simpa [Nat.succ_sub_one] using hq_eq.ge) hlt_next
      simp only [Nat.succ_sub_one, hq_eq, ↓reduceIte] at hc
      rw [hc]
      omega
    · have hc := thresholdNumber_compl_three_eq (by omega) hm hq_lo.le hq_lt
      simp only [hq_lo.ne', ↓reduceIte] at hc
      rw [hc]
      omega
  have hdiv := thresholdNumber_compl_div_two (completeEquipartiteGraph n 3)
  rw [hcompl_div] at hdiv
  split_ifs with heq
  · subst heq
    have hle := thresholdNumber_le_of_isKThresholdGraph
      (isKThresholdGraph_completeEquipartite_three_even hm)
    omega
  · have hge : 2 * m + 1 ≤ (completeEquipartiteGraph n 3).thresholdNumber := by
      by_contra hlt
      obtain ⟨r, θ, hrep⟩ := thresholdNumber_le_iff.mp
        (by omega : (completeEquipartiteGraph n 3).thresholdNumber ≤ 2 * m)
      have hcard := card_completeEquipartite_without_first_last hm hrep
      let P := Finset.univ.filter fun p : Fin n ↦
        ∀ a b : Fin 3, a ≠ b → pairThresholdColor θ r (p, a) (p, b) ∈ Finset.Ico 1 m
      have hP := card_le_add_choose_three_of_palette
        (fun _ _ hpq f g ↦ noTwoSameColor_completeEquipartite_of_inj hrep hpq f g)
        (fun _ _ hpq f g _ _ _ hp hq ↦
          keyLowerBound_completeEquipartite_of_inj hrep hpq f g hp hq)
        P (fun _ ↦ Function.Embedding.refl _) (Finset.Ico 1 m)
        fun p hp _ hc ↦ triColorMultiset_subset_of_pairs (Finset.mem_filter.mp hp).2 hc
      rw [Nat.card_Ico] at hP
      rw [k3EquipartiteThresholdSeq_def] at hlo heq
      dsimp only [P] at hP
      omega
    omega

/-- Exact threshold number formula for `K_{n×3} = completeEquipartiteGraph n 3` (`2 ≤ n`),
stating existence and uniqueness of the threshold index `1 ≤ m` with `p_{m-1} ≤ n < p_m`. -/
theorem mainTheoremK3_i {n : ℕ} (hn : 2 ≤ n) :
    ∃! m : ℕ, 1 ≤ m ∧ k3EquipartiteThresholdSeq (m - 1) ≤ n ∧ n < k3EquipartiteThresholdSeq m ∧
      (completeEquipartiteGraph n 3).thresholdNumber =
        if n = k3EquipartiteThresholdSeq (m - 1) then 2 * m else 2 * m + 1 := by
  obtain ⟨m, ⟨hm, hlo, hhi⟩, huniq⟩ := exists_unique_k3EquipartiteThresholdIdx hn
  refine ⟨m, ⟨hm, hlo, hhi, thresholdNumber_three_eq hn hm hlo hhi⟩, ?_⟩
  rintro m' ⟨hm', hlo', hhi', -⟩
  exact huniq m' ⟨hm', hlo', hhi'⟩

end MainTheorems

section WitnessesAndJamisonSprague

/-- Concrete evaluation at `n = 1`: `Θ(K_{1×3}) = 0` and `Θ(1K_3) = 1`. -/
theorem thresholdNumber_three_one_pair :
    (completeEquipartiteGraph 1 3).thresholdNumber = 0 ∧
      ((completeEquipartiteGraph 1 3)ᶜ).thresholdNumber = 1 := by
  refine ⟨?_, ?_⟩
  · rw [thresholdNumber_eq_zero_iff]
    ext ⟨p, u⟩ ⟨q, v⟩
    simp [Subsingleton.elim p q]
  · simpa [k3ComplThresholdSeq_def] using
      thresholdNumber_compl_three_eq (n := 1) (m := 1) (by decide) (by decide) (by decide)
        (by decide)

/-- Concrete evaluation at `n = 2`: `Θ(K_{2×3}) = 2` and `Θ(2K_3) = 3`. -/
theorem thresholdNumber_three_two_pair :
    (completeEquipartiteGraph 2 3).thresholdNumber = 2 ∧
      ((completeEquipartiteGraph 2 3)ᶜ).thresholdNumber = 3 := by
  refine ⟨?_, ?_⟩
  · simpa [k3EquipartiteThresholdSeq_def] using
      thresholdNumber_three_eq (n := 2) (m := 1) (by decide) (by decide) (by decide) (by decide)
  · simpa [k3ComplThresholdSeq_def, Nat.choose_eq_zero_of_lt] using
      thresholdNumber_compl_three_eq (n := 2) (m := 2) (by decide) (by decide) (by decide)
        (by decide)

/-- Concrete evaluation at `n = 3`: `Θ(K_{3×3}) = 4` and `Θ(3K_3) = 5`. -/
theorem thresholdNumber_three_three_pair :
    (completeEquipartiteGraph 3 3).thresholdNumber = 4 ∧
      ((completeEquipartiteGraph 3 3)ᶜ).thresholdNumber = 5 := by
  refine ⟨?_, ?_⟩
  · simpa [k3EquipartiteThresholdSeq_def, Nat.choose_eq_zero_of_lt] using
      thresholdNumber_three_eq (n := 3) (m := 2) (by decide) (by decide) (by decide) (by decide)
  · simpa [k3ComplThresholdSeq_def] using
      thresholdNumber_compl_three_eq (n := 3) (m := 3) (by decide) (by decide) (by decide)
        (by decide)

/-- Concrete evaluation at `n = 4`: `Θ(K_{4×3}) = 6` and `Θ(4K_3) = 6`. -/
theorem thresholdNumber_three_four_pair :
    (completeEquipartiteGraph 4 3).thresholdNumber = 6 ∧
      ((completeEquipartiteGraph 4 3)ᶜ).thresholdNumber = 6 := by
  refine ⟨?_, ?_⟩
  · simpa [k3EquipartiteThresholdSeq_def] using
      thresholdNumber_three_eq (n := 4) (m := 3) (by decide) (by decide) (by decide) (by decide)
  · simpa [k3ComplThresholdSeq_def] using
      thresholdNumber_compl_three_eq (n := 4) (m := 3) (by decide) (by decide) (by decide)
        (by decide)

/-- Concrete evaluation at `n = 5`: `Θ(K_{5×3}) = 7` and `Θ(5K_3) = 7`. -/
theorem thresholdNumber_three_five_pair :
    (completeEquipartiteGraph 5 3).thresholdNumber = 7 ∧
      ((completeEquipartiteGraph 5 3)ᶜ).thresholdNumber = 7 := by
  refine ⟨?_, ?_⟩
  · simpa [k3EquipartiteThresholdSeq_def] using
      thresholdNumber_three_eq (n := 5) (m := 3) (by decide) (by decide) (by decide) (by decide)
  · simpa [k3ComplThresholdSeq_def] using
      thresholdNumber_compl_three_eq (n := 5) (m := 4) (by decide) (by decide) (by decide)
        (by decide)

/-- Concrete evaluation at `n = 6`: `Θ(K_{6×3}) = 8` and `Θ(6K_3) = 8`. -/
theorem thresholdNumber_three_six_pair :
    (completeEquipartiteGraph 6 3).thresholdNumber = 8 ∧
      ((completeEquipartiteGraph 6 3)ᶜ).thresholdNumber = 8 := by
  refine ⟨?_, ?_⟩
  · simpa [k3EquipartiteThresholdSeq_def] using
      thresholdNumber_three_eq (n := 6) (m := 4) (by decide) (by decide) (by decide) (by decide)
  · simpa [k3ComplThresholdSeq_def] using
      thresholdNumber_compl_three_eq (n := 6) (m := 4) (by decide) (by decide) (by decide)
        (by decide)

/-- Realization of the Jamison--Sprague conjecture within `{K_{n×3}, nK_3}`: for `k = 1` (via
`K_{2×3}`), `k = 2` (via `K_{3×3}`), and all `4 ≤ k` (via `(p_{k-1} + 1)K_3`), there exist `2 ≤ n`
and `G ∈ {K_{n×3}, nK_3}` with `Θ(G) = 2 * k` and `Θ(Gᶜ) = 2 * k + 1`. -/
theorem jamisonSprague_of_k3 {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ 4 ≤ k) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n × Fin 3)),
      2 ≤ n ∧
      (G = completeEquipartiteGraph n 3 ∨ G = (completeEquipartiteGraph n 3)ᶜ) ∧
      G.thresholdNumber = 2 * k ∧ Gᶜ.thresholdNumber = 2 * k + 1 := by
  rcases hk with rfl | rfl | hk4
  · exact ⟨2, completeEquipartiteGraph 2 3, by decide, Or.inl rfl, thresholdNumber_three_two_pair⟩
  · exact ⟨3, completeEquipartiteGraph 3 3, by decide, Or.inl rfl,
      thresholdNumber_three_three_pair⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
    let n := k3EquipartiteThresholdSeq (j + 3) + 1
    have hch : (j + 4).choose 3 = (j + 3).choose 3 + (j + 3).choose 2 := by
      rw [Nat.choose_succ_succ (j + 3) 2, add_comm]
    have h3 : 3 ≤ (j + 3).choose 2 := by
      have hle := Nat.choose_le_choose 2 (by omega : 3 ≤ j + 3)
      norm_num at hle
      exact hle
    have hq_lo : k3ComplThresholdSeq (j + 3) < n := by
      dsimp only [n]
      rw [k3ComplThresholdSeq_def, k3EquipartiteThresholdSeq_def]
      omega
    have hq_hi : n < k3ComplThresholdSeq (j + 4) := by
      dsimp only [n]
      rw [k3ComplThresholdSeq_def, k3EquipartiteThresholdSeq_def, hch]
      omega
    have hp_lo : k3EquipartiteThresholdSeq (j + 3) < n := by
      dsimp only [n]
      omega
    have hp_hi : n < k3EquipartiteThresholdSeq (j + 4) := by
      rw [k3EquipartiteThresholdSeq_def]
      rw [k3ComplThresholdSeq_def] at hq_hi
      omega
    have hn2 : 2 ≤ n := by
      dsimp only [n]
      rw [k3EquipartiteThresholdSeq_def]
      omega
    refine ⟨n, (completeEquipartiteGraph n 3)ᶜ, hn2, Or.inr rfl, ?_, ?_⟩
    · have h1 := thresholdNumber_compl_three_eq (n := n) (m := j + 4)
        (by omega) (by omega) hq_lo.le hq_hi
      simpa [hq_lo.ne'] using h1
    · rw [compl_compl]
      have h2 := thresholdNumber_three_eq (n := n) (m := j + 4)
        hn2 (by omega) hp_lo.le hp_hi
      simpa [hp_lo.ne'] using h2

/-- Sharpness of the index hypothesis `k ≠ 3` in `jamisonSprague_of_k3`: no graph in the family
`{K_{n×3}, nK_3}` realizes `(Θ(G), Θ(Gᶜ)) = (6, 7)`. -/
theorem not_jamisonSprague_of_k3_three (n : ℕ) (G : SimpleGraph (Fin n × Fin 3))
    (hG : G = completeEquipartiteGraph n 3 ∨ G = (completeEquipartiteGraph n 3)ᶜ) :
    ¬ (G.thresholdNumber = 6 ∧ Gᶜ.thresholdNumber = 7) := by
  rintro ⟨h6, h7⟩
  by_cases hn6 : 6 ≤ n
  · have h_inj : Function.Injective (fun x : Fin 6 × Fin 3 ↦ (Fin.castLE hn6 x.1, x.2)) := by
      rintro ⟨p₁, u₁⟩ ⟨p₂, u₂⟩ h
      exact Prod.ext (Fin.castLE_injective hn6 (Prod.mk.inj h).1) (Prod.mk.inj h).2
    let f : Fin 6 × Fin 3 ↪ Fin n × Fin 3 := ⟨fun x ↦ (Fin.castLE hn6 x.1, x.2), h_inj⟩
    have hf1 : ∀ x : Fin 6 × Fin 3, (f x).1 = Fin.castLE hn6 x.1 := fun _ ↦ rfl
    rcases hG with rfl | rfl
    · have emb : completeEquipartiteGraph 6 3 ↪g completeEquipartiteGraph n 3 :=
        ⟨f, by
          intro x y
          simp [hf1, (Fin.castLE_injective hn6).eq_iff]⟩
      have hle := thresholdNumber_anti_of_finite emb
      rw [thresholdNumber_three_six_pair.1, h6] at hle
      omega
    · have emb : (completeEquipartiteGraph 6 3)ᶜ ↪g (completeEquipartiteGraph n 3)ᶜ :=
        ⟨f, by
          intro x y
          simp [compl_adj, f.injective.eq_iff, hf1, (Fin.castLE_injective hn6).eq_iff]⟩
      have hle := thresholdNumber_anti_of_finite emb
      rw [thresholdNumber_three_six_pair.2, h6] at hle
      omega
  · rcases n with _ | _ | _ | _ | _ | _ | n
    · have h0 : G = ⊥ := Subsingleton.elim _ _
      rw [h0, thresholdNumber_bot] at h6
      omega
    · rcases hG with rfl | rfl
      · rw [thresholdNumber_three_one_pair.1] at h6; omega
      · rw [thresholdNumber_three_one_pair.2] at h6; omega
    · rcases hG with rfl | rfl
      · rw [thresholdNumber_three_two_pair.1] at h6; omega
      · rw [thresholdNumber_three_two_pair.2] at h6; omega
    · rcases hG with rfl | rfl
      · rw [thresholdNumber_three_three_pair.1] at h6; omega
      · rw [thresholdNumber_three_three_pair.2] at h6; omega
    · rcases hG with rfl | rfl
      · rw [thresholdNumber_three_four_pair.2] at h7; omega
      · rw [compl_compl, thresholdNumber_three_four_pair.1] at h7; omega
    · rcases hG with rfl | rfl
      · rw [thresholdNumber_three_five_pair.1] at h6; omega
      · rw [thresholdNumber_three_five_pair.2] at h6; omega
    · omega

end WitnessesAndJamisonSprague

end Papers.arxiv_2212_00745
