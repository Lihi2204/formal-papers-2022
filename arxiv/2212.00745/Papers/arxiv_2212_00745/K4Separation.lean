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

public import Papers.arxiv_2212_00745.K4ZeroShift

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interval Separation for `(A, B)` and `(A, B, ε)` Rank Assignments

Full `ε > 0` interval-separation theorem (`0 < ε < 1`) and the four rank-sum separation statements
on `nK_4` and `K_{n×4}` from Kittipassorn and Sumalroj, *Multithreshold multipartite graphs with
small parts* (`arXiv:2212.00745`, `main.tex`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_00745.exists_abEpsRanks_separated`
* `Papers.arxiv_2212_00745.enotNEK4_i`, `Papers.arxiv_2212_00745.enotNEK4_ii`,
  `Papers.arxiv_2212_00745.enotNEK4_iii`, `Papers.arxiv_2212_00745.enotNEK4_iv`

## Source correspondence

* `main.tex` (`arXiv:2212.00745`):
  - Interval separation for `0 < ε < 1` (L1350–1421) —
    `Papers.arxiv_2212_00745.exists_abEpsRanks_separated`.
  - Lemma `\label{EnotNEK4}` `(i)`–`(iv)` (L1015–1039) —
    `Papers.arxiv_2212_00745.enotNEK4_i`, `Papers.arxiv_2212_00745.enotNEK4_ii`,
    `Papers.arxiv_2212_00745.enotNEK4_iii`, `Papers.arxiv_2212_00745.enotNEK4_iv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_00745

open SimpleGraph

section IntervalSeparationAndEnotNEK4

private lemma disjoint_Icc_of_two_mul_le_abs_sub {x y ε : ℝ} (hε : 0 < ε)
    (hdist : 2 * ε ≤ |x - y|) :
    Disjoint (Set.Icc x (x + ε)) (Set.Icc y (y + ε)) := by
  refine Set.disjoint_left.mpr fun z hzx hzy ↦ ?_
  rcases hzx with ⟨hx1, hx2⟩
  rcases hzy with ⟨hy1, hy2⟩
  have habs : |x - y| ≤ ε := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

private lemma notMem_Icc_of_between_of_two_mul_le_abs_sub {c s₀ sε ε : ℝ} (hε : 0 < ε)
    (hlo : s₀ ≤ sε) (hhi : sε ≤ s₀ + ε) (hdist : 2 * ε ≤ |s₀ - c|) :
    sε ∉ Set.Icc c (c + ε) := by
  rintro ⟨h1, h2⟩
  rcases lt_or_ge s₀ c with hlt | hge
  · have hle : s₀ + 2 * ε ≤ c := by
      have : |s₀ - c| = -(s₀ - c) := abs_of_neg (sub_neg.mpr hlt)
      linarith
    linarith
  · have hle : c + 2 * ε ≤ s₀ := by
      have : |s₀ - c| = s₀ - c := abs_of_nonneg (sub_nonneg.mpr hge)
      linarith
    linarith

private lemma abEpsRanks_shift_cases {M : ℕ} (N : ℝ) (a b : Fin M → ℝ) (ε : ℝ)
    (p q : Fin (abEpsSize M)) (u v : Fin 4) :
    (abEpsRanks N a b ε (p, u) + abEpsRanks N a b ε (q, v) =
      abEpsRanks N a b 0 (p, u) + abEpsRanks N a b 0 (q, v) ∧
      (IsAbEpsTypeI p ∨ IsAbEpsTypeII p) ∧ (IsAbEpsTypeI q ∨ IsAbEpsTypeII q)) ∨
    (abEpsRanks N a b ε (p, u) + abEpsRanks N a b ε (q, v) =
      abEpsRanks N a b 0 (p, u) + abEpsRanks N a b 0 (q, v) + ε / 2 ∧
      ((IsAbEpsTypeI p ∨ IsAbEpsTypeII p) ∧ (IsAbEpsTypeIII q ∨ IsAbEpsTypeIV q) ∨
       (IsAbEpsTypeIII p ∨ IsAbEpsTypeIV p) ∧ (IsAbEpsTypeI q ∨ IsAbEpsTypeII q))) ∨
    (abEpsRanks N a b ε (p, u) + abEpsRanks N a b ε (q, v) =
      abEpsRanks N a b 0 (p, u) + abEpsRanks N a b 0 (q, v) + ε ∧
      (IsAbEpsTypeIII p ∨ IsAbEpsTypeIV p) ∧ (IsAbEpsTypeIII q ∨ IsAbEpsTypeIV q)) := by
  have hp_cases : (IsAbEpsTypeI p ∨ IsAbEpsTypeII p) ∨ (IsAbEpsTypeIII p ∨ IsAbEpsTypeIV p) := by
    rcases abEpsBlock_cases p with hp | hp | hp | hp
    · exact Or.inl (Or.inl hp)
    · exact Or.inl (Or.inr hp)
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr hp)
  have hq_cases : (IsAbEpsTypeI q ∨ IsAbEpsTypeII q) ∨ (IsAbEpsTypeIII q ∨ IsAbEpsTypeIV q) := by
    rcases abEpsBlock_cases q with hq | hq | hq | hq
    · exact Or.inl (Or.inl hq)
    · exact Or.inl (Or.inr hq)
    · exact Or.inr (Or.inl hq)
    · exact Or.inr (Or.inr hq)
  rcases hp_cases with hp12 | hp34 <;> rcases hq_cases with hq12 | hq34
  · refine Or.inl ⟨?_, hp12, hq12⟩
    rw [abEpsRanks_eq_zero_of_typeI_II N a b ε hp12 u,
      abEpsRanks_eq_zero_of_typeI_II N a b ε hq12 v]
  · refine Or.inr (Or.inl ⟨?_, Or.inl ⟨hp12, hq34⟩⟩)
    rw [abEpsRanks_eq_zero_of_typeI_II N a b ε hp12 u,
      abEpsRanks_eq_zero_add_of_typeIII_IV N a b ε hq34 v]; ring
  · refine Or.inr (Or.inl ⟨?_, Or.inr ⟨hp34, hq12⟩⟩)
    rw [abEpsRanks_eq_zero_add_of_typeIII_IV N a b ε hp34 u,
      abEpsRanks_eq_zero_of_typeI_II N a b ε hq12 v]; ring
  · refine Or.inr (Or.inr ⟨?_, hp34, hq34⟩)
    rw [abEpsRanks_eq_zero_add_of_typeIII_IV N a b ε hp34 u,
      abEpsRanks_eq_zero_add_of_typeIII_IV N a b ε hq34 v]; ring

/-- Full `(A, B, ε)` interval-separation theorem with bounded `0 < ε < 1`: for any `M : ℕ` and
`ℚ`-linearly independent `{N, a₀, ..., a_{M-1}}` with `bᵢ = N - aᵢ`, there exists `0 < ε < 1`
such that all intervals `[aᵢ, aᵢ + ε]`, `[bᵢ, bᵢ + ε]`, and `{N / 2 + ε}` are pairwise
disjoint and avoided by every cross-block pair sum of `abEpsRanks N a b ε`. -/
theorem exists_abEpsRanks_separated {M : ℕ} {N : ℝ} {a b : Fin M → ℝ}
    (hli : LinearIndependent ℚ (Fin.cons N a : Fin (M + 1) → ℝ))
    (hb : ∀ i, b i = N - a i) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      (Pairwise fun i j : Fin M ↦
        Disjoint (Set.Icc (a i) (a i + ε)) (Set.Icc (a j) (a j + ε))) ∧
      (Pairwise fun i j : Fin M ↦
        Disjoint (Set.Icc (b i) (b i + ε)) (Set.Icc (b j) (b j + ε))) ∧
      (∀ i j : Fin M, Disjoint (Set.Icc (a i) (a i + ε)) (Set.Icc (b j) (b j + ε))) ∧
      (∀ i : Fin M, N / 2 + ε ∉ Set.Icc (a i) (a i + ε) ∧
        N / 2 + ε ∉ Set.Icc (b i) (b i + ε)) ∧
      (∀ {p q : Fin (abEpsSize M)}, p ≠ q → ∀ u v : Fin 4, ∀ i : Fin M,
        abEpsRanks N a b ε (p, u) + abEpsRanks N a b ε (q, v) ∉ Set.Icc (a i) (a i + ε) ∧
        abEpsRanks N a b ε (p, u) + abEpsRanks N a b ε (q, v) ∉ Set.Icc (b i) (b i + ε) ∧
        abEpsRanks N a b ε (p, u) + abEpsRanks N a b ε (q, v) ≠ N / 2 + ε) := by
  classical
  let crossSums : Finset ℝ :=
    (Finset.univ : Finset (Fin (abEpsSize M) × Fin 4 × Fin (abEpsSize M) × Fin 4)).image
      fun z ↦ abEpsRanks N a b 0 (z.1, z.2.1) + abEpsRanks N a b 0 (z.2.2.1, z.2.2.2)
  let vals : Finset ℝ :=
    insert (N / 2) ((Finset.univ.image a ∪ Finset.univ.image b) ∪ crossSums)
  let diffs : Finset ℝ :=
    insert 1 (((vals ×ˢ vals).image fun xy ↦ |xy.1 - xy.2|).filter (0 < ·))
  have hdiffs_ne : diffs.Nonempty := Finset.insert_nonempty _ _
  let d : ℝ := diffs.min' hdiffs_ne
  have hd_pos : 0 < d := by
    have hd_mem := Finset.min'_mem diffs hdiffs_ne
    rcases Finset.mem_insert.mp hd_mem with h1 | hf
    · linarith
    · exact (Finset.mem_filter.mp hf).2
  have hd_le_one : d ≤ 1 := Finset.min'_le diffs 1 (Finset.mem_insert_self 1 _)
  let ε : ℝ := d / 2
  have hε_pos : 0 < ε := by positivity
  have hε_lt_one : ε < 1 := by dsimp [ε]; linarith
  have hdist : ∀ {x y : ℝ}, x ∈ vals → y ∈ vals → x ≠ y → 2 * ε ≤ |x - y| := by
    intro x y hx hy hne
    have hpos : 0 < |x - y| := abs_sub_pos.mpr hne
    have hmem : |x - y| ∈ diffs := Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩, hpos⟩)
    have hle : d ≤ |x - y| := Finset.min'_le diffs _ hmem
    dsimp [ε]; linarith
  have hhalf_mem : N / 2 ∈ vals := Finset.mem_insert_self _ _
  have ha_mem : ∀ i : Fin M, a i ∈ vals := fun i ↦ Finset.mem_insert_of_mem
    (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ i))))
  have hb_mem : ∀ i : Fin M, b i ∈ vals := fun i ↦ Finset.mem_insert_of_mem
    (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ i))))
  have hcross_mem : ∀ (p q : Fin (abEpsSize M)) (u v : Fin 4),
      abEpsRanks N a b 0 (p, u) + abEpsRanks N a b 0 (q, v) ∈ vals := fun p q u v ↦
    Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(p, u, q, v), Finset.mem_univ _, rfl⟩))
  refine ⟨ε, hε_pos, hε_lt_one, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact disjoint_Icc_of_two_mul_le_abs_sub hε_pos
      (hdist (ha_mem i) (ha_mem j) (fun h ↦ hij (a_inj hli hb h)))
  · intro i j hij
    exact disjoint_Icc_of_two_mul_le_abs_sub hε_pos
      (hdist (hb_mem i) (hb_mem j) (fun h ↦ hij (b_inj hli hb h)))
  · intro i j
    exact disjoint_Icc_of_two_mul_le_abs_sub hε_pos
      (hdist (ha_mem i) (hb_mem j) (a_ne_b hli hb i j))
  · intro i
    refine ⟨?_, ?_⟩
    · exact notMem_Icc_of_between_of_two_mul_le_abs_sub hε_pos (by linarith) le_rfl
        (hdist hhalf_mem (ha_mem i) (mem_range_ab_ne_half_N hli hb (Or.inl ⟨i, rfl⟩)).symm)
    · exact notMem_Icc_of_between_of_two_mul_le_abs_sub hε_pos (by linarith) le_rfl
        (hdist hhalf_mem (hb_mem i) (mem_range_ab_ne_half_N hli hb (Or.inr ⟨i, rfl⟩)).symm)
  · intro p q hpq u v i
    let s₀ := abEpsRanks N a b 0 (p, u) + abEpsRanks N a b 0 (q, v)
    let sε := abEpsRanks N a b ε (p, u) + abEpsRanks N a b ε (q, v)
    have hs_bounds : s₀ ≤ sε ∧ sε ≤ s₀ + ε := by
      rcases abEpsRanks_shift_cases N a b ε p q u v with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _, _⟩
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    refine ⟨?_, ?_, ?_⟩
    · exact notMem_Icc_of_between_of_two_mul_le_abs_sub hε_pos hs_bounds.1 hs_bounds.2
        (hdist (hcross_mem p q u v) (ha_mem i)
          (abEpsRanks_cross_notMem_zero hli hb hpq u v (Or.inl ⟨i, rfl⟩)))
    · exact notMem_Icc_of_between_of_two_mul_le_abs_sub hε_pos hs_bounds.1 hs_bounds.2
        (hdist (hcross_mem p q u v) (hb_mem i)
          (abEpsRanks_cross_notMem_zero hli hb hpq u v (Or.inr ⟨i, rfl⟩)))
    · intro heq
      rcases abEpsRanks_shift_cases N a b ε p q u v with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, hp34, hq34⟩
      · have hd := hdist (hcross_mem p q u v) hhalf_mem (by linarith)
        have : |s₀ - N / 2| = ε := by rw [show s₀ - N / 2 = ε by linarith, abs_of_pos hε_pos]
        linarith
      · have hd := hdist (hcross_mem p q u v) hhalf_mem (by linarith)
        have : |s₀ - N / 2| = ε / 2 := by
          rw [show s₀ - N / 2 = ε / 2 by linarith, abs_of_pos (by positivity)]
        linarith
      · exact abEpsRanks_cross_ne_half_N_zero_III_IV hli hb hpq hp34 hq34 u v (by linarith)

/-- Under `ℚ`-linear independence of `{N, a₀, ..., a_{M-1}}` and `bᵢ = N - aᵢ`, no edge rank sum
and nonedge rank sum coincide in the `(A, B)`-assignment of `nK_4` (`n = abSize M`). -/
theorem enotNEK4_i {M : ℕ} {N : ℝ} {a b : Fin M → ℝ}
    (hli : LinearIndependent ℚ (Fin.cons N a : Fin (M + 1) → ℝ))
    (hb : ∀ i, b i = N - a i) {u₁ v₁ u₂ v₂ : Fin (abSize M) × Fin 4}
    (huv₂ : u₂ ≠ v₂)
    (hadj : ((completeEquipartiteGraph (abSize M) 4)ᶜ).Adj u₁ v₁)
    (hnadj : ¬ ((completeEquipartiteGraph (abSize M) 4)ᶜ).Adj u₂ v₂) :
    abRanks N a b u₁ + abRanks N a b v₁ ≠ abRanks N a b u₂ + abRanks N a b v₂ := by
  simp only [compl_adj, ne_eq, completeEquipartiteGraph_adj, not_and, not_not] at hadj hnadj
  have h1_snd : u₁.2 ≠ v₁.2 := fun h ↦ hadj.1 (Prod.ext hadj.2 h)
  have h1_mem : abRanks N a b u₁ + abRanks N a b v₁ ∈ Set.range a ∪ Set.range b := by
    rcases u₁ with ⟨p₁, x₁⟩
    rcases v₁ with ⟨q₁, y₁⟩
    rcases hadj with ⟨-, hp1⟩
    dsimp only at hp1 h1_snd
    subst hp1
    exact abRanks_pairSum_mem hb p₁ h1_snd
  have hpq : abToAbEpsEmbed M u₂.1 ≠ abToAbEpsEmbed M v₂.1 :=
    (abToAbEpsEmbed_injective M).ne (hnadj huv₂)
  rw [show abRanks N a b u₂ = abEpsRanks N a b 0 (abToAbEpsEmbed M u₂.1, u₂.2) from
      (abEpsRanks_abToAbEpsEmbed N a b 0 u₂.1 u₂.2).symm,
    show abRanks N a b v₂ = abEpsRanks N a b 0 (abToAbEpsEmbed M v₂.1, v₂.2) from
      (abEpsRanks_abToAbEpsEmbed N a b 0 v₂.1 v₂.2).symm]
  exact (abEpsRanks_cross_notMem_zero hli hb hpq u₂.2 v₂.2 h1_mem).symm

/-- Under `ℚ`-linear independence of `{N, a₀, ..., a_{M-1}}` and `bᵢ = N - aᵢ`, there exists
`ε > 0` such that in the `(A, B, ε)`-assignment of `nK_4` (`n = abEpsSize M`), the sets
`[aᵢ, aᵢ + ε]`, `[bᵢ, bᵢ + ε]`, and `{N / 2 + ε}` are pairwise disjoint and avoided by every
nonedge rank sum. -/
theorem enotNEK4_ii {M : ℕ} {N : ℝ} {a b : Fin M → ℝ}
    (hli : LinearIndependent ℚ (Fin.cons N a : Fin (M + 1) → ℝ))
    (hb : ∀ i, b i = N - a i) :
    ∃ ε : ℝ, 0 < ε ∧
      (Pairwise fun i j : Fin M ↦
        Disjoint (Set.Icc (a i) (a i + ε)) (Set.Icc (a j) (a j + ε))) ∧
      (Pairwise fun i j : Fin M ↦
        Disjoint (Set.Icc (b i) (b i + ε)) (Set.Icc (b j) (b j + ε))) ∧
      (∀ i j : Fin M, Disjoint (Set.Icc (a i) (a i + ε)) (Set.Icc (b j) (b j + ε))) ∧
      (∀ i : Fin M, N / 2 + ε ∉ Set.Icc (a i) (a i + ε) ∧
        N / 2 + ε ∉ Set.Icc (b i) (b i + ε)) ∧
      ∀ {u v : Fin (abEpsSize M) × Fin 4}, u ≠ v →
        ¬ ((completeEquipartiteGraph (abEpsSize M) 4)ᶜ).Adj u v →
        ∀ i : Fin M,
          abEpsRanks N a b ε u + abEpsRanks N a b ε v ∉ Set.Icc (a i) (a i + ε) ∧
          abEpsRanks N a b ε u + abEpsRanks N a b ε v ∉ Set.Icc (b i) (b i + ε) ∧
          abEpsRanks N a b ε u + abEpsRanks N a b ε v ≠ N / 2 + ε := by
  obtain ⟨ε, hε, _, haa, hbb, hab, hhalf, hcross⟩ := exists_abEpsRanks_separated hli hb
  refine ⟨ε, hε, haa, hbb, hab, hhalf, fun {u v} huv hnadj i ↦ ?_⟩
  simp only [compl_adj, ne_eq, completeEquipartiteGraph_adj, not_and, not_not] at hnadj
  exact hcross (hnadj huv) u.2 v.2 i

/-- Under `ℚ`-linear independence of `{N, a₀, ..., a_{M-1}}` and `bᵢ = N - aᵢ`, no edge rank sum
and nonedge rank sum coincide in the `(A, B)`-assignment of `K_{n×4}` (`n = abSize M`). -/
theorem enotNEK4_iii {M : ℕ} {N : ℝ} {a b : Fin M → ℝ}
    (hli : LinearIndependent ℚ (Fin.cons N a : Fin (M + 1) → ℝ))
    (hb : ∀ i, b i = N - a i) {u₁ v₁ u₂ v₂ : Fin (abSize M) × Fin 4}
    (huv₂ : u₂ ≠ v₂)
    (hadj : (completeEquipartiteGraph (abSize M) 4).Adj u₁ v₁)
    (hnadj : ¬ (completeEquipartiteGraph (abSize M) 4).Adj u₂ v₂) :
    abRanks N a b u₁ + abRanks N a b v₁ ≠ abRanks N a b u₂ + abRanks N a b v₂ := by
  have h2adj : ((completeEquipartiteGraph (abSize M) 4)ᶜ).Adj u₂ v₂ := by
    rw [compl_adj]; exact ⟨huv₂, hnadj⟩
  have h1nadj : ¬ ((completeEquipartiteGraph (abSize M) 4)ᶜ).Adj u₁ v₁ := by
    rw [compl_adj]; exact fun h ↦ h.2 hadj
  exact (enotNEK4_i hli hb hadj.ne h2adj h1nadj).symm

/-- Under `ℚ`-linear independence of `{N, a₀, ..., a_{M-1}}` and `bᵢ = N - aᵢ`, there exists
`ε > 0` such that in the `(A, B, ε)`-assignment of `K_{n×4}` (`n = abEpsSize M`), the sets
`[aᵢ, aᵢ + ε]`, `[bᵢ, bᵢ + ε]`, and `{N / 2 + ε}` are pairwise disjoint and avoided by every
edge rank sum. -/
theorem enotNEK4_iv {M : ℕ} {N : ℝ} {a b : Fin M → ℝ}
    (hli : LinearIndependent ℚ (Fin.cons N a : Fin (M + 1) → ℝ))
    (hb : ∀ i, b i = N - a i) :
    ∃ ε : ℝ, 0 < ε ∧
      (Pairwise fun i j : Fin M ↦
        Disjoint (Set.Icc (a i) (a i + ε)) (Set.Icc (a j) (a j + ε))) ∧
      (Pairwise fun i j : Fin M ↦
        Disjoint (Set.Icc (b i) (b i + ε)) (Set.Icc (b j) (b j + ε))) ∧
      (∀ i j : Fin M, Disjoint (Set.Icc (a i) (a i + ε)) (Set.Icc (b j) (b j + ε))) ∧
      (∀ i : Fin M, N / 2 + ε ∉ Set.Icc (a i) (a i + ε) ∧
        N / 2 + ε ∉ Set.Icc (b i) (b i + ε)) ∧
      ∀ {u v : Fin (abEpsSize M) × Fin 4},
        (completeEquipartiteGraph (abEpsSize M) 4).Adj u v →
        ∀ i : Fin M,
          abEpsRanks N a b ε u + abEpsRanks N a b ε v ∉ Set.Icc (a i) (a i + ε) ∧
          abEpsRanks N a b ε u + abEpsRanks N a b ε v ∉ Set.Icc (b i) (b i + ε) ∧
          abEpsRanks N a b ε u + abEpsRanks N a b ε v ≠ N / 2 + ε := by
  obtain ⟨ε, hε, haa, hbb, hab, hhalf, hnonedge⟩ := enotNEK4_ii hli hb
  refine ⟨ε, hε, haa, hbb, hab, hhalf, fun {u v} hadj i ↦ ?_⟩
  exact hnonedge hadj.ne (fun h ↦ by rw [compl_adj] at h; exact h.2 hadj) i

end IntervalSeparationAndEnotNEK4

end Papers.arxiv_2212_00745
