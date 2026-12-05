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

public import Papers.arxiv_2212_00745.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Palette Counting Bounds and Extreme-Color Uniqueness for 3-Part Graphs

Palette counting bounds, maximum component/part bounds for `nK_3` and `K_{n×3}`, Puleo's cubic
lower bound, and extreme-color uniqueness lemmas from Kittipassorn and Sumalroj,
*Multithreshold multipartite graphs with small parts* (`arXiv:2212.00745`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_00745.multiset_three_nodup_or_double`,
  `Papers.arxiv_2212_00745.card_le_of_double_palette`,
  `Papers.arxiv_2212_00745.card_le_choose_three_of_nodup_palette`,
  `Papers.arxiv_2212_00745.card_le_add_choose_three_of_palette`
* `Papers.arxiv_2212_00745.maxOfN_compl_of_palette`,
  `Papers.arxiv_2212_00745.maxOfN_compl_of_colors`,
  `Papers.arxiv_2212_00745.maxOfN_compl`,
  `Papers.arxiv_2212_00745.maxOfN_completeEquipartite_of_palette`,
  `Papers.arxiv_2212_00745.maxOfN_completeEquipartite_of_colors`,
  `Papers.arxiv_2212_00745.maxOfN_completeEquipartite`,
  `Papers.arxiv_2212_00745.puleo_compl_three_cube_bound`
* `Papers.arxiv_2212_00745.nocolor_compl_last`,
  `Papers.arxiv_2212_00745.nocolor_completeEquipartite_first`,
  `Papers.arxiv_2212_00745.nocolor_completeEquipartite_last`,
  `Papers.arxiv_2212_00745.nocolorK3_compl`,
  `Papers.arxiv_2212_00745.nocolorK3_completeEquipartite_first`,
  `Papers.arxiv_2212_00745.nocolorK3_completeEquipartite_last`
* `Papers.arxiv_2212_00745.card_compl_without_last`,
  `Papers.arxiv_2212_00745.card_completeEquipartite_without_first_last`

## Source correspondence

* `main.tex` (`arXiv:2212.00745`):
  - Puleo's bound `Θ(nK_3) ≥ n^{1/3}` (L154) —
    `Papers.arxiv_2212_00745.puleo_compl_three_cube_bound`.
  - Lemma `\label{Max.of.n}` `(i)` & `(ii)` (L372–390) —
    `Papers.arxiv_2212_00745.maxOfN_compl_of_palette`,
    `Papers.arxiv_2212_00745.maxOfN_compl_of_colors`,
    `Papers.arxiv_2212_00745.maxOfN_compl`,
    `Papers.arxiv_2212_00745.maxOfN_completeEquipartite_of_palette`,
    `Papers.arxiv_2212_00745.maxOfN_completeEquipartite_of_colors`,
    `Papers.arxiv_2212_00745.maxOfN_completeEquipartite`.
  - Lemma `\label{nocolorK3}` `(i)`–`(iii)` (L394–410) —
    `Papers.arxiv_2212_00745.nocolorK3_compl`,
    `Papers.arxiv_2212_00745.nocolorK3_completeEquipartite_first`,
    `Papers.arxiv_2212_00745.nocolorK3_completeEquipartite_last`,
    `Papers.arxiv_2212_00745.nocolor_compl_last`,
    `Papers.arxiv_2212_00745.nocolor_completeEquipartite_first`,
    `Papers.arxiv_2212_00745.nocolor_completeEquipartite_last`,
    `Papers.arxiv_2212_00745.card_compl_without_last`,
    `Papers.arxiv_2212_00745.card_completeEquipartite_without_first_last`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_00745

open SimpleGraph

section PaletteCountingAndMaxOfN

/-- Every 3-element multiset of natural numbers either has no duplicates or has the form
`{i, j, j}` for some `i, j : ℕ`. -/
theorem multiset_three_nodup_or_double {a b c : ℕ} :
    (({a, b, c} : Multiset ℕ).Nodup) ∨ ∃ i j : ℕ, ({a, b, c} : Multiset ℕ) = {i, j, j} := by
  by_cases hab : a = b
  · subst hab
    exact Or.inr ⟨c, a,
      (congrArg (a ::ₘ ·) (Multiset.pair_comm a c)).trans (Multiset.cons_swap a c {a})⟩
  · by_cases hac : a = c
    · subst hac; exact Or.inr ⟨b, a, Multiset.cons_swap a b {a}⟩
    · by_cases hbc : b = c
      · subst hbc; exact Or.inr ⟨a, b, rfl⟩
      · exact Or.inl (by simp [Multiset.nodup_cons, hab, hac, hbc])

private theorem multiset_toFinset_inj_on_nodup {s t : Multiset ℕ} (hs : s.Nodup) (ht : t.Nodup)
    (h : s.toFinset = t.toFinset) : s = t := by
  ext x
  by_cases hxs : x ∈ s
  · have hxt : x ∈ t := by rw [← Multiset.mem_toFinset, ← h, Multiset.mem_toFinset]; exact hxs
    rw [Multiset.count_eq_one_of_mem hs hxs, Multiset.count_eq_one_of_mem ht hxt]
  · have hxt : x ∉ t := by
      rw [← Multiset.mem_toFinset, ← h, Multiset.mem_toFinset]
      exact hxs
    rw [Multiset.count_eq_zero_of_notMem hxs, Multiset.count_eq_zero_of_notMem hxt]

/-- Upper bound on a subset of blocks whose chosen triangles use at most two distinct colors
from a finite palette `C`. -/
theorem card_le_of_double_palette {n t k : ℕ} {r : Fin n × Fin t → ℝ} {θ : Fin k → ℝ}
    (hkey : ∀ ⦃p q : Fin n⦄, p ≠ q → ∀ (f g : Fin 3 ↪ Fin t) {i j l : ℕ},
      triColorMultiset θ r (fun a ↦ (p, f a)) = {i, j, j} →
      triColorMultiset θ r (fun a ↦ (q, g a)) = {i, l, l} → False)
    (P : Finset (Fin n)) (f : Fin n → Fin 3 ↪ Fin t) (C : Finset ℕ)
    (hC : ∀ p ∈ P, ∃ i ∈ C, ∃ j, triColorMultiset θ r (fun a ↦ (p, f p a)) = {i, j, j}) :
    P.card ≤ C.card := by
  classical
  let col : Fin n → ℕ := fun p ↦
    if h : ∃ i ∈ C, ∃ j, triColorMultiset θ r (fun a ↦ (p, f p a)) = {i, j, j}
    then h.choose else 0
  refine Finset.card_le_card_of_injOn col (fun p hp ↦ ?_) fun p hp q hq heq ↦ ?_
  · have h := hC p hp
    simp only [col, h, ↓reduceDIte]
    exact h.choose_spec.1
  · by_contra hpq
    have hp' := hC p hp
    have hq' := hC q hq
    simp only [col, hp', hq', ↓reduceDIte] at heq
    obtain ⟨_, jp, hpe⟩ := hp'.choose_spec
    obtain ⟨_, jq, hqe⟩ := hq'.choose_spec
    rw [heq] at hpe
    exact hkey hpq (f p) (f q) hpe hqe

/-- Upper bound on a subset of blocks whose chosen triangles have three distinct colors in `C`. -/
theorem card_le_choose_three_of_nodup_palette {n t k : ℕ} {r : Fin n × Fin t → ℝ} {θ : Fin k → ℝ}
    (hnodup : ∀ ⦃p q : Fin n⦄, p ≠ q → ∀ (f g : Fin 3 ↪ Fin t),
      triColorMultiset θ r (fun a ↦ (p, f a)) ≠ triColorMultiset θ r (fun i ↦ (q, g i)))
    (P : Finset (Fin n)) (f : Fin n → Fin 3 ↪ Fin t) (C : Finset ℕ)
    (hsub : ∀ p ∈ P, ∀ c ∈ triColorMultiset θ r (fun a ↦ (p, f p a)), c ∈ C)
    (hnd : ∀ p ∈ P, (triColorMultiset θ r (fun a ↦ (p, f p a))).Nodup) :
    P.card ≤ C.card.choose 3 := by
  classical
  rw [← Finset.card_powersetCard 3 C]
  let φ : Fin n → Finset ℕ := fun p ↦ (triColorMultiset θ r (fun a ↦ (p, f p a))).toFinset
  refine Finset.card_le_card_of_injOn φ (fun p hp ↦ ?_) fun p hp q hq heq ↦ ?_
  · refine Finset.mem_powersetCard.mpr ⟨fun c hc ↦ hsub p hp c (Multiset.mem_toFinset.mp hc), ?_⟩
    rw [Multiset.toFinset_card_of_nodup (hnd p hp), card_triColorMultiset]
  · by_contra hpq
    exact hnodup hpq (f p) (f q) (multiset_toFinset_inj_on_nodup (hnd p hp) (hnd q hq) heq)

/-- General palette counting bound `P.card ≤ C.card + C.card.choose 3` for any subset `P` of
blocks whose chosen triangles take colors in `C`. -/
theorem card_le_add_choose_three_of_palette {n t k : ℕ} {r : Fin n × Fin t → ℝ} {θ : Fin k → ℝ}
    (hnodup : ∀ ⦃p q : Fin n⦄, p ≠ q → ∀ (f g : Fin 3 ↪ Fin t),
      triColorMultiset θ r (fun a ↦ (p, f a)) ≠ triColorMultiset θ r (fun a ↦ (q, g a)))
    (hkey : ∀ ⦃p q : Fin n⦄, p ≠ q → ∀ (f g : Fin 3 ↪ Fin t) {i j l : ℕ},
      triColorMultiset θ r (fun a ↦ (p, f a)) = {i, j, j} →
      triColorMultiset θ r (fun a ↦ (q, g a)) = {i, l, l} → False)
    (P : Finset (Fin n)) (f : Fin n → Fin 3 ↪ Fin t) (C : Finset ℕ)
    (hsub : ∀ p ∈ P, ∀ c ∈ triColorMultiset θ r (fun a ↦ (p, f p a)), c ∈ C) :
    P.card ≤ C.card + C.card.choose 3 := by
  classical
  let P₁ := P.filter fun p ↦ ¬ (triColorMultiset θ r (fun a ↦ (p, f p a))).Nodup
  let P₂ := P.filter fun p ↦ (triColorMultiset θ r (fun a ↦ (p, f p a))).Nodup
  have hpart : P₂.card + P₁.card = P.card :=
    Finset.card_filter_add_card_filter_not (s := P)
      fun p ↦ (triColorMultiset θ r (fun a ↦ (p, f p a))).Nodup
  have h1 : P₁.card ≤ C.card := by
    refine card_le_of_double_palette hkey P₁ f C fun p hp ↦ ?_
    obtain ⟨hpP, hpnot⟩ := Finset.mem_filter.mp hp
    rw [triColorMultiset_def] at hpnot
    rcases multiset_three_nodup_or_double
        (a := pairThresholdColor θ r (p, f p 0) (p, f p 1))
        (b := pairThresholdColor θ r (p, f p 0) (p, f p 2))
        (c := pairThresholdColor θ r (p, f p 1) (p, f p 2)) with hnd | ⟨i, j, heq⟩
    · exact absurd hnd hpnot
    · refine ⟨i, hsub p hpP i ?_, j, ?_⟩
      · rw [triColorMultiset_def, heq]
        simp
      · rw [triColorMultiset_def]
        exact heq
  have h2 : P₂.card ≤ C.card.choose 3 :=
    card_le_choose_three_of_nodup_palette hnodup P₂ f C
      (fun p hp ↦ hsub p (Finset.mem_filter.mp hp).1)
      (fun p hp ↦ (Finset.mem_filter.mp hp).2)
  omega

private lemma triColorMultiset_subset_of_pairs {n k : ℕ} {r : Fin n × Fin 3 → ℝ}
    {θ : Fin k → ℝ} {C : Finset ℕ}
    (hC : ∀ p : Fin n, ∀ a b : Fin 3, a ≠ b → pairThresholdColor θ r (p, a) (p, b) ∈ C)
    (p : Fin n) {c : ℕ} (hc : c ∈ triColorMultiset θ r (fun i ↦ (p, i))) : c ∈ C := by
  rw [triColorMultiset_def] at hc
  rcases (by simpa using hc :
    c = pairThresholdColor θ r (p, 0) (p, 1) ∨
    c = pairThresholdColor θ r (p, 0) (p, 2) ∨
    c = pairThresholdColor θ r (p, 1) (p, 2)) with rfl | rfl | rfl
  · exact hC p 0 1 (by decide)
  · exact hC p 0 2 (by decide)
  · exact hC p 1 2 (by decide)

/-- If every edge color in a threshold representation of `nK_3` belongs to a palette `C` with
`C.card ≤ m`, then `n ≤ m + m.choose 3`. -/
theorem maxOfN_compl_of_palette {n m k : ℕ} {r : Fin n × Fin 3 → ℝ} {θ : Fin k → ℝ}
    (hrep : ((completeEquipartiteGraph n 3)ᶜ).IsKThresholdRep k r θ)
    (C : Finset ℕ) (hC_card : C.card ≤ m)
    (hC : ∀ p : Fin n, ∀ a b : Fin 3, a ≠ b → pairThresholdColor θ r (p, a) (p, b) ∈ C) :
    n ≤ m + m.choose 3 := by
  have hcard := card_le_add_choose_three_of_palette
    (fun _ _ hpq f g ↦ noTwoSameColor_compl_of_inj hrep hpq f g)
    (fun _ _ hpq f g _ _ _ hp hq ↦ keyLowerBound_compl_of_inj hrep hpq f g hp hq)
    (Finset.univ : Finset (Fin n)) (fun _ ↦ Function.Embedding.refl _) C
    fun p _ _ hc ↦ triColorMultiset_subset_of_pairs hC p hc
  have hch : C.card.choose 3 ≤ m.choose 3 := Nat.choose_le_choose 3 hC_card
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- If at most `m` edge colors appear in a threshold representation of `nK_3`, then
`n ≤ m + m.choose 3`. -/
theorem maxOfN_compl_of_colors {n m k : ℕ} {r : Fin n × Fin 3 → ℝ} {θ : Fin k → ℝ}
    (hrep : ((completeEquipartiteGraph n 3)ᶜ).IsKThresholdRep k r θ)
    (hm : ∀ p : Fin n, ∀ a b : Fin 3, a ≠ b → pairThresholdColor θ r (p, a) (p, b) < m) :
    n ≤ m + m.choose 3 :=
  maxOfN_compl_of_palette hrep (Finset.range m) (Finset.card_range m).le
    fun p a b hab ↦ Finset.mem_range.mpr (hm p a b hab)

/-- If `nK_3` is a `k`-threshold graph, then `n ≤ (k + 1) / 2 + ((k + 1) / 2).choose 3`. -/
theorem maxOfN_compl {n k : ℕ} (hk : ((completeEquipartiteGraph n 3)ᶜ).IsKThresholdGraph k) :
    n ≤ (k + 1) / 2 + ((k + 1) / 2).choose 3 := by
  rcases hk with ⟨r, θ, hrep⟩
  exact maxOfN_compl_of_colors hrep fun _ _ _ hab ↦ pairThresholdColor_lt_of_compl hrep hab

/-- If every nonedge color in a threshold representation of `K_{n×3}` belongs to a palette `C`
with `C.card ≤ m`, then `n ≤ m + m.choose 3`. -/
theorem maxOfN_completeEquipartite_of_palette {n m k : ℕ} {r : Fin n × Fin 3 → ℝ}
    {θ : Fin k → ℝ} (hrep : (completeEquipartiteGraph n 3).IsKThresholdRep k r θ)
    (C : Finset ℕ) (hC_card : C.card ≤ m)
    (hC : ∀ p : Fin n, ∀ a b : Fin 3, a ≠ b → pairThresholdColor θ r (p, a) (p, b) ∈ C) :
    n ≤ m + m.choose 3 := by
  have hcard := card_le_add_choose_three_of_palette
    (fun _ _ hpq f g ↦ noTwoSameColor_completeEquipartite_of_inj hrep hpq f g)
    (fun _ _ hpq f g _ _ _ hp hq ↦
      keyLowerBound_completeEquipartite_of_inj hrep hpq f g hp hq)
    (Finset.univ : Finset (Fin n)) (fun _ ↦ Function.Embedding.refl _) C
    fun p _ _ hc ↦ triColorMultiset_subset_of_pairs hC p hc
  have hch : C.card.choose 3 ≤ m.choose 3 := Nat.choose_le_choose 3 hC_card
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- If at most `m` nonedge colors appear in a threshold representation of `K_{n×3}`, then
`n ≤ m + m.choose 3`. -/
theorem maxOfN_completeEquipartite_of_colors {n m k : ℕ} {r : Fin n × Fin 3 → ℝ} {θ : Fin k → ℝ}
    (hrep : (completeEquipartiteGraph n 3).IsKThresholdRep k r θ)
    (hm : ∀ p : Fin n, ∀ a b : Fin 3, a ≠ b → pairThresholdColor θ r (p, a) (p, b) < m) :
    n ≤ m + m.choose 3 :=
  maxOfN_completeEquipartite_of_palette hrep (Finset.range m) (Finset.card_range m).le
    fun p a b hab ↦ Finset.mem_range.mpr (hm p a b hab)

/-- If `K_{n×3}` is a `k`-threshold graph, then `n ≤ (k + 2) / 2 + ((k + 2) / 2).choose 3`. -/
theorem maxOfN_completeEquipartite {n k : ℕ}
    (hk : (completeEquipartiteGraph n 3).IsKThresholdGraph k) :
    n ≤ (k + 2) / 2 + ((k + 2) / 2).choose 3 := by
  rcases hk with ⟨r, θ, hrep⟩
  exact maxOfN_completeEquipartite_of_colors hrep fun _ _ _ hab ↦
    pairThresholdColor_lt_of_completeEquipartite hrep hab

private lemma add_choose_three_le_cube (m : ℕ) : m + m.choose 3 ≤ m ^ 3 := by
  rcases m with _ | _ | _ | r
  · decide
  · decide
  · decide
  · have hdesc := Nat.choose_eq_descFactorial_div_factorial (r + 3) 3
    have hdiv : Nat.factorial 3 ∣ (r + 3).descFactorial 3 :=
      Nat.factorial_dvd_descFactorial (r + 3) 3
    have hexp : (r + 3).descFactorial 3 = (r + 3) * (r + 2) * (r + 1) := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
      ring
    have hfac : Nat.factorial 3 = 6 := by decide
    rw [hfac, hexp] at hdesc hdiv
    have h6 : 6 * (r + 3).choose 3 = (r + 3) * (r + 2) * (r + 1) := by
      rw [hdesc, Nat.mul_div_cancel' hdiv]
    have hle : 6 * (r + 3 + (r + 3).choose 3) ≤ 6 * (r + 3) ^ 3 := by nlinarith
    exact Nat.le_of_mul_le_mul_left hle (by decide)

/-- Puleo's cubic lower bound on the threshold number of `nK_3`: for every `n : ℕ`,
`n ≤ ((completeEquipartiteGraph n 3)ᶜ).thresholdNumber ^ 3`. -/
theorem puleo_compl_three_cube_bound (n : ℕ) :
    n ≤ ((completeEquipartiteGraph n 3)ᶜ).thresholdNumber ^ 3 := by
  set k := ((completeEquipartiteGraph n 3)ᶜ).thresholdNumber
  have hbound : n ≤ (k + 1) / 2 + ((k + 1) / 2).choose 3 :=
    maxOfN_compl (completeEquipartiteGraph n 3)ᶜ.isKThresholdGraph_thresholdNumber
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · rw [hk0] at hbound ⊢
    exact hbound.trans (by decide)
  · have hm_le : (k + 1) / 2 ≤ k := by omega
    exact hbound.trans
      ((add_choose_three_le_cube ((k + 1) / 2)).trans (Nat.pow_le_pow_left hm_le 3))

end PaletteCountingAndMaxOfN

section ExtremeColorUniqueness

/-- In any `(2m - 1)`-threshold representation of `nK_t` with `1 ≤ m`, an edge of the last color
`m - 1` appears in at most one component. -/
theorem nocolor_compl_last {n t m : ℕ} (hm : 1 ≤ m) {r : Fin n × Fin t → ℝ}
    {θ : Fin (2 * m - 1) → ℝ}
    (hrep : ((completeEquipartiteGraph n t)ᶜ).IsKThresholdRep (2 * m - 1) r θ)
    {p q : Fin n} {x₁ x₂ y₁ y₂ : Fin t} (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂)
    (hpx : pairThresholdColor θ r (p, x₁) (p, x₂) = m - 1)
    (hqy : pairThresholdColor θ r (q, y₁) (q, y₂) = m - 1) : p = q := by
  by_contra hpq
  let lastIdx : Fin (2 * m - 1) := ⟨2 * m - 2, by omega⟩
  have hcx := thresholdCount_eq_pair_compl hrep p hx
  have hcy := thresholdCount_eq_pair_compl hrep q hy
  have hle_last : ∀ {a b : Fin t} {c : Fin n},
      thresholdCount θ (r (c, a) + r (c, b)) = 2 * (m - 1) + 1 →
      θ lastIdx ≤ r (c, a) + r (c, b) := by
    intro a b c hc
    refine (lt_thresholdCount_iff_apply_le hrep.strictMono.monotone).mp ?_
    change 2 * m - 2 < thresholdCount θ (r (c, a) + r (c, b))
    omega
  have hx_ge : θ lastIdx ≤ r (p, x₁) + r (p, x₂) := hle_last (by omega)
  have hy_ge : θ lastIdx ≤ r (q, y₁) + r (q, y₂) := hle_last (by omega)
  have hmax : ∀ {u v : Fin n × Fin t}, θ lastIdx ≤ r u + r v →
      ∃ w ∈ ({u, v} : Set (Fin n × Fin t)), θ lastIdx / 2 ≤ r w := by
    intro u v huv
    rcases le_total (θ lastIdx / 2) (r u) with hu | hu
    · exact ⟨u, Or.inl rfl, hu⟩
    · exact ⟨v, Or.inr rfl, by linarith⟩
  obtain ⟨u, hu, hu_ge⟩ := hmax hx_ge
  obtain ⟨v, hv, hv_ge⟩ := hmax hy_ge
  have hu_fst : u.1 = p := by rcases hu with rfl | rfl <;> rfl
  have hv_fst : v.1 = q := by rcases hv with rfl | rfl <;> rfl
  have huv_ne : u ≠ v := fun h ↦ hpq (hu_fst ▸ hv_fst ▸ congrArg Prod.fst h)
  have hcount : thresholdCount θ (r u + r v) = 2 * m - 1 :=
    thresholdCount_eq_card_iff.mpr fun i ↦
      (hrep.strictMono.monotone (b := lastIdx)
        (Fin.le_def.mpr (by have := i.isLt; dsimp [lastIdx]; omega))).trans (by linarith)
  have hod : Odd (thresholdCount θ (r u + r v)) := ⟨m - 1, by omega⟩
  have hadj : ((completeEquipartiteGraph n t)ᶜ).Adj u v := (hrep.adj_iff huv_ne).mpr hod
  simp [compl_adj, hu_fst, hv_fst, hpq] at hadj

/-- In any `k`-threshold representation of `K_{n×t}`, a nonedge of the first color `0` appears in
at most one part. -/
theorem nocolor_completeEquipartite_first {n t k : ℕ} {r : Fin n × Fin t → ℝ} {θ : Fin k → ℝ}
    (hrep : (completeEquipartiteGraph n t).IsKThresholdRep k r θ)
    {p q : Fin n} {x₁ x₂ y₁ y₂ : Fin t} (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂)
    (hpx : pairThresholdColor θ r (p, x₁) (p, x₂) = 0)
    (hqy : pairThresholdColor θ r (q, y₁) (q, y₂) = 0) : p = q := by
  by_contra hpq
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hadj : (completeEquipartiteGraph n t).Adj (p, x₁) (q, y₁) := by simp [hpq]
    have hod := (hrep.adj_iff (fun h ↦ hpq (congrArg Prod.fst h))).mp hadj
    rw [thresholdCount_zero] at hod
    exact Nat.not_odd_zero hod
  · let z : Fin k := ⟨0, hk_pos⟩
    have hcx := thresholdCount_eq_pair_completeEquipartite hrep p hx
    have hcy := thresholdCount_eq_pair_completeEquipartite hrep q hy
    have hx_lt : r (p, x₁) + r (p, x₂) < θ z :=
      (thresholdCount_le_iff_lt_apply hrep.strictMono.monotone).mp (by change _ ≤ 0; omega)
    have hy_lt : r (q, y₁) + r (q, y₂) < θ z :=
      (thresholdCount_le_iff_lt_apply hrep.strictMono.monotone).mp (by change _ ≤ 0; omega)
    have hpick : ∀ {u v : Fin n × Fin t}, r u + r v < θ z →
        ∃ w ∈ ({u, v} : Set (Fin n × Fin t)), r w < θ z / 2 := by
      intro u v huv
      rcases lt_or_ge (r u) (θ z / 2) with hu | hu
      · exact ⟨u, Or.inl rfl, hu⟩
      · exact ⟨v, Or.inr rfl, by linarith⟩
    obtain ⟨u, hu, hu_lt⟩ := hpick hx_lt
    obtain ⟨v, hv, hv_lt⟩ := hpick hy_lt
    have hu_fst : u.1 = p := by rcases hu with rfl | rfl <;> rfl
    have hv_fst : v.1 = q := by rcases hv with rfl | rfl <;> rfl
    have huv_ne : u ≠ v := fun h ↦ hpq (hu_fst ▸ hv_fst ▸ congrArg Prod.fst h)
    have hzero : thresholdCount θ (r u + r v) = 0 :=
      thresholdCount_eq_zero_iff.mpr fun i ↦
        lt_of_lt_of_le (by linarith)
          (hrep.strictMono.monotone (Fin.le_def.mpr (Nat.zero_le i.1) : z ≤ i))
    have hadj : (completeEquipartiteGraph n t).Adj u v := by simp [hu_fst, hv_fst, hpq]
    have hod := (hrep.adj_iff huv_ne).mp hadj
    rw [hzero] at hod
    exact Nat.not_odd_zero hod

/-- In any `(2m)`-threshold representation of `K_{n×t}` with `1 ≤ m`, a nonedge of the last color
`m` appears in at most one part. -/
theorem nocolor_completeEquipartite_last {n t m : ℕ} (hm : 1 ≤ m) {r : Fin n × Fin t → ℝ}
    {θ : Fin (2 * m) → ℝ} (hrep : (completeEquipartiteGraph n t).IsKThresholdRep (2 * m) r θ)
    {p q : Fin n} {x₁ x₂ y₁ y₂ : Fin t} (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂)
    (hpx : pairThresholdColor θ r (p, x₁) (p, x₂) = m)
    (hqy : pairThresholdColor θ r (q, y₁) (q, y₂) = m) : p = q := by
  by_contra hpq
  let lastIdx : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
  have hcx := thresholdCount_eq_pair_completeEquipartite hrep p hx
  have hcy := thresholdCount_eq_pair_completeEquipartite hrep q hy
  have hle_last : ∀ {a b : Fin t} {c : Fin n},
      thresholdCount θ (r (c, a) + r (c, b)) = 2 * m →
      θ lastIdx ≤ r (c, a) + r (c, b) := by
    intro a b c hc
    refine (lt_thresholdCount_iff_apply_le hrep.strictMono.monotone).mp ?_
    change 2 * m - 1 < thresholdCount θ (r (c, a) + r (c, b))
    omega
  have hx_ge : θ lastIdx ≤ r (p, x₁) + r (p, x₂) := hle_last (by omega)
  have hy_ge : θ lastIdx ≤ r (q, y₁) + r (q, y₂) := hle_last (by omega)
  have hpick : ∀ {u v : Fin n × Fin t}, θ lastIdx ≤ r u + r v →
      ∃ w ∈ ({u, v} : Set (Fin n × Fin t)), θ lastIdx / 2 ≤ r w := by
    intro u v huv
    rcases le_total (θ lastIdx / 2) (r u) with hu | hu
    · exact ⟨u, Or.inl rfl, hu⟩
    · exact ⟨v, Or.inr rfl, by linarith⟩
  obtain ⟨u, hu, hu_ge⟩ := hpick hx_ge
  obtain ⟨v, hv, hv_ge⟩ := hpick hy_ge
  have hu_fst : u.1 = p := by rcases hu with rfl | rfl <;> rfl
  have hv_fst : v.1 = q := by rcases hv with rfl | rfl <;> rfl
  have huv_ne : u ≠ v := fun h ↦ hpq (hu_fst ▸ hv_fst ▸ congrArg Prod.fst h)
  have hfull : thresholdCount θ (r u + r v) = 2 * m :=
    thresholdCount_eq_card_iff.mpr fun i ↦
      (hrep.strictMono.monotone (b := lastIdx)
        (Fin.le_def.mpr (by have := i.isLt; dsimp [lastIdx]; omega))).trans (by linarith)
  have hadj : (completeEquipartiteGraph n t).Adj u v := by simp [hu_fst, hv_fst, hpq]
  have hod := (hrep.adj_iff huv_ne).mp hadj
  rw [hfull] at hod
  exact Nat.not_odd_iff_even.mpr ⟨m, by omega⟩ hod

/-- In any `(2m - 1)`-threshold representation of `nK_3` with `1 ≤ m`, an edge of color `m - 1`
appears in at most one triangle. -/
theorem nocolorK3_compl {n m : ℕ} (hm : 1 ≤ m) {r : Fin n × Fin 3 → ℝ} {θ : Fin (2 * m - 1) → ℝ}
    (hrep : ((completeEquipartiteGraph n 3)ᶜ).IsKThresholdRep (2 * m - 1) r θ)
    {p q : Fin n} {x₁ x₂ y₁ y₂ : Fin 3} (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂)
    (hpx : pairThresholdColor θ r (p, x₁) (p, x₂) = m - 1)
    (hqy : pairThresholdColor θ r (q, y₁) (q, y₂) = m - 1) : p = q :=
  nocolor_compl_last hm hrep hx hy hpx hqy

/-- In any `k`-threshold representation of `K_{n×3}`, a nonedge of color `0` appears in at most
one part. -/
theorem nocolorK3_completeEquipartite_first {n k : ℕ} {r : Fin n × Fin 3 → ℝ} {θ : Fin k → ℝ}
    (hrep : (completeEquipartiteGraph n 3).IsKThresholdRep k r θ)
    {p q : Fin n} {x₁ x₂ y₁ y₂ : Fin 3} (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂)
    (hpx : pairThresholdColor θ r (p, x₁) (p, x₂) = 0)
    (hqy : pairThresholdColor θ r (q, y₁) (q, y₂) = 0) : p = q :=
  nocolor_completeEquipartite_first hrep hx hy hpx hqy

/-- In any `(2m)`-threshold representation of `K_{n×3}` with `1 ≤ m`, a nonedge of color `m`
appears in at most one part. -/
theorem nocolorK3_completeEquipartite_last {n m : ℕ} (hm : 1 ≤ m) {r : Fin n × Fin 3 → ℝ}
    {θ : Fin (2 * m) → ℝ} (hrep : (completeEquipartiteGraph n 3).IsKThresholdRep (2 * m) r θ)
    {p q : Fin n} {x₁ x₂ y₁ y₂ : Fin 3} (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂)
    (hpx : pairThresholdColor θ r (p, x₁) (p, x₂) = m)
    (hqy : pairThresholdColor θ r (q, y₁) (q, y₂) = m) : p = q :=
  nocolor_completeEquipartite_last hm hrep hx hy hpx hqy

/-- In a `(2m - 1)`-threshold representation of `nK_t`, at most one component uses color `m - 1`,
so the remaining blocks have all edge colors in `Finset.range (m - 1)`. -/
theorem card_compl_without_last {n t m : ℕ} (hm : 1 ≤ m) {r : Fin n × Fin t → ℝ}
    {θ : Fin (2 * m - 1) → ℝ}
    (hrep : ((completeEquipartiteGraph n t)ᶜ).IsKThresholdRep (2 * m - 1) r θ) :
    n ≤ (Finset.univ.filter fun p : Fin n ↦
      ∀ a b : Fin t, a ≠ b →
        pairThresholdColor θ r (p, a) (p, b) ∈ Finset.range (m - 1)).card + 1 := by
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    fun p ↦ ∀ a b : Fin t, a ≠ b →
      pairThresholdColor θ r (p, a) (p, b) ∈ Finset.range (m - 1)
  have hbad : (Finset.univ.filter fun p : Fin n ↦ ¬ ∀ a b : Fin t, a ≠ b →
      pairThresholdColor θ r (p, a) (p, b) ∈ Finset.range (m - 1)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun p hp q hq ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
      Finset.mem_range] at hp hq
    rcases hp with ⟨a₁, b₁, hab₁, hp_ge⟩
    rcases hq with ⟨a₂, b₂, hab₂, hq_ge⟩
    have hp_lt : pairThresholdColor θ r (p, a₁) (p, b₁) < (2 * m - 1 + 1) / 2 :=
      pairThresholdColor_lt_of_compl hrep hab₁
    have hq_lt : pairThresholdColor θ r (q, a₂) (q, b₂) < (2 * m - 1 + 1) / 2 :=
      pairThresholdColor_lt_of_compl hrep hab₂
    exact nocolor_compl_last hm hrep hab₁ hab₂ (by omega) (by omega)
  simp only [Finset.card_univ, Fintype.card_fin] at hpart
  omega

/-- In a `(2m)`-threshold representation of `K_{n×t}`, at most one part uses color `0` and at
most one part uses color `m`, so the remaining parts have all nonedge colors in
`Finset.Ico 1 m`. -/
theorem card_completeEquipartite_without_first_last {n t m : ℕ} (hm : 1 ≤ m)
    {r : Fin n × Fin t → ℝ} {θ : Fin (2 * m) → ℝ}
    (hrep : (completeEquipartiteGraph n t).IsKThresholdRep (2 * m) r θ) :
    n ≤ (Finset.univ.filter fun p : Fin n ↦
      ∀ a b : Fin t, a ≠ b →
        pairThresholdColor θ r (p, a) (p, b) ∈ Finset.Ico 1 m).card + 2 := by
  let S : Finset (Fin n) := Finset.univ.filter fun p : Fin n ↦
    ∀ a b : Fin t, a ≠ b → pairThresholdColor θ r (p, a) (p, b) ∈ Finset.Ico 1 m
  let S₀ : Finset (Fin n) := Finset.univ.filter fun p : Fin n ↦
    ∃ a b : Fin t, a ≠ b ∧ pairThresholdColor θ r (p, a) (p, b) = 0
  let Sₘ : Finset (Fin n) := Finset.univ.filter fun p : Fin n ↦
    ∃ a b : Fin t, a ≠ b ∧ pairThresholdColor θ r (p, a) (p, b) = m
  have h0 : S₀.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun p hp q hq ↦ ?_
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    rcases hp with ⟨a₁, b₁, hab₁, hp0⟩
    rcases hq with ⟨a₂, b₂, hab₂, hq0⟩
    exact nocolor_completeEquipartite_first hrep hab₁ hab₂ hp0 hq0
  have hm_card : Sₘ.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun p hp q hq ↦ ?_
    simp only [Sₘ, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    rcases hp with ⟨a₁, b₁, hab₁, hpm⟩
    rcases hq with ⟨a₂, b₂, hab₂, hqm⟩
    exact nocolor_completeEquipartite_last hm hrep hab₁ hab₂ hpm hqm
  have hcov : (Finset.univ : Finset (Fin n)) ⊆ S ∪ (S₀ ∪ Sₘ) := by
    intro p _
    by_cases hp : p ∈ S
    · exact Finset.mem_union_left _ hp
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
        Finset.mem_Ico] at hp
      rcases hp with ⟨a, b, hab, hnot⟩
      have hlt : pairThresholdColor θ r (p, a) (p, b) < (2 * m + 2) / 2 :=
        pairThresholdColor_lt_of_completeEquipartite hrep hab
      have hcases : pairThresholdColor θ r (p, a) (p, b) = 0 ∨
          pairThresholdColor θ r (p, a) (p, b) = m := by omega
      rcases hcases with hc0 | hcm
      · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, a, b, hab, hc0⟩
      · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, a, b, hab, hcm⟩
  have hle := Finset.card_le_card hcov
  have hu1 := Finset.card_union_le S (S₀ ∪ Sₘ)
  dsimp only [S] at hle hu1
  have hu2 := Finset.card_union_le S₀ Sₘ
  simp only [Finset.card_univ, Fintype.card_fin] at hle
  omega

end ExtremeColorUniqueness

end Papers.arxiv_2212_00745
