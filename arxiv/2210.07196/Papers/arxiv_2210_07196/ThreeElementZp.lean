module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Fox, Sammy Luo, Huy Tuan Pham, Yunkun
   Zhou, "Small subsets with large sumset: Beyond the Cauchy–Davenport bound", arXiv:2210.07196,
   https://arxiv.org/abs/2210.07196, DOI: https://doi.org/10.1017/s0963548324000014. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2210_07196.Defs
public import Papers.arxiv_2210_07196.RectificationBounds
public import PaperLib.Combinatorics.Additive.SumsetWalks
public import PaperLib.Combinatorics.Additive.ProgressionSumset

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Cauchy–Davenport Bound in $\mathbb{Z}_p$ from Three Elements

This module formalizes the main three-element Cauchy–Davenport proof in Section 3
(, lines 354–440) of Jacob Fox, Sammy Luo, Huy Tuan Pham, and Yunkun Zhou,
*Small subsets with large sumset: Beyond the Cauchy–Davenport bound* (`arXiv:2210.07196`), resolving
Conjecture 1 of Bollobás, Leader, and Tiba:

* `Papers.arxiv_2210_07196.card_inter_add_sdiff_le` (Claim 3.9 / ):
  progression-intersection upper bound for elements of $A''$ under a small-step $x$-gap condition.
* `Papers.arxiv_2210_07196.card_inter_add_union_translate_le` (Claim 3.10 /
  ): progression-intersection upper bound for $A \cup (A + b)$.
* `Papers.arxiv_2210_07196.exists_subset_card_le_three_card_add_ge_zmod` (Theorem 1.3 /
  Theorem 3.1 / ): there exists $\alpha > 0$ such that any nonempty subsets
  $A, B \subseteq \mathbb{Z}_p$ of equal size $n \le \alpha p$ admit $B_{(3)} \subseteq B$ of
  size at most $3$ with $|A + B_{(3)}| \ge 2n - 1$.

## Main declarations

* `Papers.arxiv_2210_07196.card_inter_add_sdiff_le`
* `Papers.arxiv_2210_07196.card_inter_add_union_translate_le`
* `Papers.arxiv_2210_07196.exists_subset_card_le_three_card_add_ge_zmod`

## Source correspondence

From Section 3 (, lines 354–440) of `main.tex`
(`arXiv:2210.07196`):
* Claim 3.9 /  (line 396): `card_inter_add_sdiff_le`.
* Claim 3.10 /  (line 417): `card_inter_add_union_translate_le`.
* Theorem 1.3 / Theorem 3.1 /  (lines 89, 303, 354):
  `exists_subset_card_le_three_card_add_ge_zmod`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset Pointwise

namespace Papers.arxiv_2210_07196

/-! ### Translate and Fiber Helpers -/

section Helpers

private lemma card_image_sub_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    (X Y : Finset G) (d : G) : #(X.image (· - d) + Y.image (· - d)) = #(X + Y) := by
  have himg : X.image (· - d) + Y.image (· - d) = (X + Y).image (· - (d + d)) := by
    ext y; constructor
    · intro hy; rcases Finset.mem_add.mp hy with ⟨x, hx, z, hz, rfl⟩
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hz with ⟨b, hb, rfl⟩
      exact Finset.mem_image.mpr ⟨a + b, Finset.add_mem_add ha hb, by abel⟩
    · intro hy; rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
      rcases Finset.mem_add.mp hw with ⟨a, ha, b, hb, rfl⟩
      have hmem := Finset.add_mem_add (Finset.mem_image_of_mem (· - d) ha)
        (Finset.mem_image_of_mem (· - d) hb)
      exact (by abel : (a - d) + (b - d) = a + b - (d + d)) ▸ hmem
  rw [himg, Finset.card_image_of_injective _ sub_left_injective]

private lemma sum_fibers_card_ge {α β : Type*} [DecidableEq β]
    (S : Finset α) (π : α → β) (T : Finset β) (w : β → ℕ)
    (hw : ∀ b ∈ T, w b ≤ #(S.filter fun a ↦ π a = b)) : ∑ b ∈ T, w b ≤ #S := by
  classical
  have hdisj : Set.PairwiseDisjoint (T : Set β) (fun b ↦ S.filter fun a ↦ π a = b) := by
    intro b₁ _ b₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    exact hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
  calc ∑ b ∈ T, w b ≤ ∑ b ∈ T, #(S.filter fun a ↦ π a = b) := Finset.sum_le_sum hw
    _ = #(T.biUnion fun b ↦ S.filter fun a ↦ π a = b) := (Finset.card_biUnion hdisj).symm
    _ ≤ #S := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)


end Helpers

/-! ### Claims 3.9–3.10 and Theorem 1.3 (Three-Element Cauchy–Davenport Bound in $\mathbb{Z}_p$) -/

section Claims_and_MainTheorem

/-- **Claim 3.9** ( in `arXiv:2210.07196`): under the small-step `x`-gap
condition on `B'`, cycle-freeness of `x` up to `|A ∪ (A + {x})|`, and progression-density bound
`4 * k' ≤ s` for `A''`, every translate `a + B'` intersects `A ∪ (A + {x})` in at most
`|((A + {x}) \ A)| + 4 * |A \ A''| / s` elements. -/
theorem card_inter_add_sdiff_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A A'' B' : Finset G} {x : G} {s k' : ℕ}
    (hs : 1 ≤ s) (hk' : 4 * k' ≤ s)
    (hx : ∀ m : ℕ, 0 < m → m ≤ #(A ∪ (A + ({x} : Finset G))) → m • x ≠ 0)
    (hgap : ∀ b₁ ∈ B', ∀ b₂ ∈ B', ∀ t : ℤ, 1 ≤ |t| → |t| ≤ (s : ℤ) → b₂ - b₁ ≠ t • x)
    (hdense : ∀ u₀ : G, #{j ∈ Finset.range s | u₀ + j • x ∈ A''} ≤ k')
    (a : G) :
    (#((({a} : Finset G) + B') ∩ (A ∪ (A + ({x} : Finset G)))) : ℝ) ≤
      (#((A + ({x} : Finset G)) \ A) : ℝ) + 4 * (#(A \ A'') : ℝ) / (s : ℝ) :=
  Finset.card_inter_add_translate_le_of_gap hs hk' hx hgap hdense a

/-- **Claim 3.10** ( in `arXiv:2210.07196`): under the small-step `x`-gap
condition on `B.erase x` and cycle-freeness of `x` up to `|A ∪ (A + {b})|`, every translate `a + B`
intersects `A ∪ (A + {b})` in at most `2 * |((A + {x}) \ A)| + 2 * |A| / s + 1` elements. -/
theorem card_inter_add_union_translate_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} {x b : G} {s : ℕ}
    (hs : 1 ≤ s)
    (hx : ∀ m : ℕ, 0 < m → m ≤ #(A ∪ (A + ({b} : Finset G))) → m • x ≠ 0)
    (hgap : ∀ b₁ ∈ B.erase x, ∀ b₂ ∈ B.erase x,
      ∀ t : ℤ, 1 ≤ |t| → |t| ≤ (s : ℤ) → b₂ - b₁ ≠ t • x)
    (a : G) :
    (#((({a} : Finset G) + B) ∩ (A ∪ (A + ({b} : Finset G)))) : ℝ) ≤
      2 * (#((A + ({x} : Finset G)) \ A) : ℝ) + 2 * (#A : ℝ) / (s : ℝ) + 1 :=
  Finset.card_inter_add_union_translate_le_of_gap hs hx hgap a

private lemma isAddFreimanIso_translate_sub {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [DecidableEq G] [DecidableEq H]
    {k : ℕ} {U : Finset G} {R : Finset H} {φ : G → H}
    (hφ : IsAddFreimanIso k (U : Set G) (R : Set H) φ) (a : G) (r : H) :
    IsAddFreimanIso k ((U.image (· - a) : Finset G) : Set G)
      ((R.image (· - r) : Finset H) : Set H) (fun u ↦ φ (u + a) - r) := by
  refine ⟨⟨fun u hu ↦ ?_, fun u₁ hu₁ u₂ hu₂ heq ↦ ?_, fun y hy ↦ ?_⟩,
    fun {s₁ s₂} hs₁ hs₂ h1 h2 ↦ ?_⟩
  · rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    exact Finset.mem_image.mpr ⟨φ x, hφ.bijOn.mapsTo hx, by simp⟩
  · rcases Finset.mem_image.mp hu₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hu₂ with ⟨x₂, hx₂, rfl⟩
    simp only [sub_add_cancel] at heq
    exact congrArg (· - a) (hφ.bijOn.injOn hx₁ hx₂ (sub_left_inj.mp heq))
  · rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hφ.bijOn.surjOn hz
    exact ⟨x - a, Finset.mem_image_of_mem _ hx, by simp⟩
  · let t₁ : Multiset G := s₁.map (· + a)
    let t₂ : Multiset G := s₂.map (· + a)
    have ht₁ : ∀ ⦃x⦄, x ∈ t₁ → x ∈ (U : Set G) := fun x hx ↦ by
      rcases Multiset.mem_map.mp hx with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp (hs₁ hu) with ⟨y, hy, rfl⟩; simpa using hy
    have ht₂ : ∀ ⦃x⦄, x ∈ t₂ → x ∈ (U : Set G) := fun x hx ↦ by
      rcases Multiset.mem_map.mp hx with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp (hs₂ hu) with ⟨y, hy, rfl⟩; simpa using hy
    have hiff := hφ.map_sum_eq_map_sum ht₁ ht₂ (by simpa [t₁] using h1) (by simpa [t₂] using h2)
    have hmap1 : (s₁.map fun u ↦ φ (u + a) - r).sum = (t₁.map φ).sum - (s₁.card : ℤ) • r := by
      dsimp only [t₁]; rw [Multiset.map_map]; simp [Multiset.sum_map_sub]
    have hmap2 : (s₂.map fun u ↦ φ (u + a) - r).sum = (t₂.map φ).sum - (s₂.card : ℤ) • r := by
      dsimp only [t₂]; rw [Multiset.map_map]; simp [Multiset.sum_map_sub]
    have hsum_eq : s₁.sum = s₂.sum ↔ t₁.sum = t₂.sum := by
      dsimp only [t₁, t₂]
      simp only [Multiset.sum_map_add, Multiset.map_id', Multiset.map_const',
        Multiset.sum_replicate, h1, h2, add_left_inj]
    rw [hsum_eq, ← hiff, hmap1, hmap2, h1, h2, sub_left_inj]

private lemma exists_subset_card_le_three_of_dense_sumset_pair
    {p : ℕ} [Fact p.Prime]
    {c₁ c₂ K₁ K₂ c_rect : ℝ} {k' s : ℕ}
    (hc₁_pos : 0 < c₁) (hK₁_def : K₁ = 108 / c₁ ^ 2 + 2)
    (hc₂_pos : 0 < c₂) (hc₂_100 : c₂ ≤ 1 / 100)
    (hK₂_def : K₂ = 2 * K₁ ^ 3 / (c₂ * c₁))
    (hs_pos1 : 1 ≤ s) (hk'_le : 4 * k' ≤ s)
    (hk'_ge : 2 * K₂ ≤ (k' : ℝ)) (hs_ge : 16 / c₂ ≤ (s : ℝ))
    (hRect_inst : ∀ (U : Finset (ZMod p)), (#U : ℝ) < c_rect * (p : ℝ) →
      (#(U + U) : ℝ) ≤ (5 * K₁ ^ 2 + 2 * K₁) * (#U : ℝ) →
      ∃ (Z : Finset ℤ) (φ : ZMod p → ℤ), IsAddFreimanIso (s + 1) (U : Set (ZMod p)) (Z : Set ℤ) φ)
    (A B A' : Finset (ZMod p))
    (hB : B.Nonempty) (hAB : #A = #B) (hn2 : 2 ≤ #A)
    (h2n_lt_p : 2 * #A < p) (hs_lt_p : s < p)
    (hAp_r : (#A : ℝ) ≤ (c_rect / 4) * (p : ℝ))
    (hA'_sub : A' ⊆ A)
    (hA'_card : (1 / 2 + c₁ / 4) * (#A : ℝ) ≤ (#A' : ℝ))
    (hA'B_le : (#(A' + B) : ℝ) ≤ (108 / c₁ ^ 2) * (#A : ℝ)) :
    ∃ B_s ⊆ B, #B_s ≤ 3 ∧ 2 * #A - 1 ≤ #(A + B_s) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hn_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK₁_pos : 0 < K₁ := by rw [hK₁_def]; positivity
  have hK₂_pos : 0 < K₂ := by rw [hK₂_def]; positivity
  have hBr : (#B : ℝ) = (#A : ℝ) := congrArg (Nat.cast : ℕ → ℝ) hAB.symm
  have hA'_ne : A'.Nonempty := Finset.card_pos.mp (by
    have : (0 : ℝ) < (#A' : ℝ) := lt_of_lt_of_le (by positivity) hA'_card
    exact_mod_cast this)
  have hA'B_leK : (#(A' + B) : ℝ) ≤ K₁ * (#A : ℝ) := by
    have : 108 / c₁ ^ 2 ≤ K₁ := by rw [hK₁_def]; linarith
    exact hA'B_le.trans (mul_le_mul_of_nonneg_right this hn_pos.le)
  let U : Finset (ZMod p) := A' ∪ B
  have hUU_le : (#(U + U) : ℝ) ≤ (5 * K₁ ^ 2 + 2 * K₁) * (#U : ℝ) := by
    have hhalf_le : (1 / 2 : ℝ) * (#A : ℝ) ≤ (#A' : ℝ) := by linarith [mul_pos hc₁_pos hn_pos]
    have hA'B_A' : (#(A' + B) : ℝ) ≤ (2 * K₁) * (#A' : ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hhalf_le hK₁_pos.le]
    have hBB : (#(B + B) : ℝ) ≤ 4 * K₁ ^ 2 * (#A : ℝ) := by
      have htri := Finset.ruzsa_triangle_inequality_add_sub_sub B (-A') B
      rw [Finset.card_neg, sub_neg_eq_add, neg_sub_left, ← Finset.card_neg (B + A'),
        Finset.card_neg, add_comm B A'] at htri
      have htrir : (#(B + B) : ℝ) * (#A' : ℝ) ≤ (#(A' + B) : ℝ) * (#(A' + B) : ℝ) := by
        exact_mod_cast htri
      have hsq := mul_self_le_mul_self (Nat.cast_nonneg _) hA'B_A'
      have hBB' : (#(B + B) : ℝ) ≤ (2 * K₁) ^ 2 * (#A' : ℝ) :=
        le_of_mul_le_mul_right (htrir.trans (hsq.trans_eq (by ring)))
          (Nat.cast_pos.mpr hA'_ne.card_pos)
      have hA'le : (#A' : ℝ) ≤ (#A : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hA'_sub)
      calc (#(B + B) : ℝ) ≤ (2 * K₁) ^ 2 * (#A' : ℝ) := hBB'
        _ = 4 * K₁ ^ 2 * (#A' : ℝ) := by ring
        _ ≤ 4 * K₁ ^ 2 * (#A : ℝ) := mul_le_mul_of_nonneg_left hA'le (by positivity)
    have hA'A' : (#(A' + A') : ℝ) ≤ K₁ ^ 2 * (#A : ℝ) := by
      have htri := Finset.ruzsa_triangle_inequality_add_sub_sub A' (-B) A'
      rw [Finset.card_neg, sub_neg_eq_add, neg_sub_left, ← Finset.card_neg (A' + B),
        Finset.card_neg, ← hAB] at htri
      have htrir : (#(A' + A') : ℝ) * (#A : ℝ) ≤ (#(A' + B) : ℝ) * (#(A' + B) : ℝ) := by
        exact_mod_cast htri
      have hsq := mul_self_le_mul_self (Nat.cast_nonneg _) hA'B_leK
      exact le_of_mul_le_mul_right (htrir.trans (hsq.trans_eq (by ring))) hn_pos
    have hunion_sub : U + U ⊆ (A' + A') ∪ ((A' + B) ∪ ((B + A') ∪ (B + B))) := by
      intro z hz; rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
      rcases Finset.mem_union.mp hx with hx | hx <;>
        rcases Finset.mem_union.mp hy with hy | hy
      · exact Finset.mem_union_left _ (Finset.add_mem_add hx hy)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.add_mem_add hx hy))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.add_mem_add hx hy)))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.add_mem_add hx hy)))
    have hcard_uu : #(U + U) ≤ #(A' + A') + #(A' + B) + #(B + A') + #(B + B) := by
      have h1 := Finset.card_le_card hunion_sub
      have h2 := Finset.card_union_le (A' + A') ((A' + B) ∪ ((B + A') ∪ (B + B)))
      have h3 := Finset.card_union_le (A' + B) ((B + A') ∪ (B + B))
      have h4 := Finset.card_union_le (B + A') (B + B)
      omega
    have hcard_uur : (#(U + U) : ℝ) ≤
        (#(A' + A') : ℝ) + (#(A' + B) : ℝ) + (#(B + A') : ℝ) + (#(B + B) : ℝ) := by
      exact_mod_cast hcard_uu
    rw [add_comm B A'] at hcard_uur; have hB_le_U : (#A : ℝ) ≤ (#U : ℝ) := by
      rw [← hBr]; exact Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_right)
    have hmul_u := mul_le_mul_of_nonneg_left hB_le_U
      (by positivity : (0 : ℝ) ≤ 5 * K₁ ^ 2 + 2 * K₁)
    linarith
  have hUp : (#U : ℝ) < c_rect * (p : ℝ) := by
    have := Finset.card_union_le A' B; have := Finset.card_le_card hA'_sub
    have hU_le : (#U : ℝ) ≤ 2 * (#A : ℝ) := by
      exact_mod_cast (show #U ≤ 2 * #A by dsimp only [U]; omega)
    linarith
  obtain ⟨R₀, φ₀, hφ₀⟩ := hRect_inst U hUp hUU_le
  have hR₀_ne : R₀.Nonempty := by
    obtain ⟨b₀, hb₀⟩ := hB; exact ⟨φ₀ b₀, hφ₀.bijOn.mapsTo (Finset.mem_union_right A' hb₀)⟩
  let r₀ : ℤ := R₀.min' hR₀_ne
  obtain ⟨a₀, ha₀U, hφ₀a₀⟩ := hφ₀.bijOn.surjOn (Finset.min'_mem R₀ hR₀_ne)
  let U₁ : Finset (ZMod p) := U.image (· - a₀); let R₁ : Finset ℤ := R₀.image (· - r₀)
  let φ₁ : ZMod p → ℤ := fun u ↦ φ₀ (u + a₀) - r₀
  have hφ₁ : IsAddFreimanIso (s + 1) (U₁ : Set (ZMod p)) (R₁ : Set ℤ) φ₁ :=
    isAddFreimanIso_translate_sub hφ₀ a₀ r₀
  have hφ₁0 : φ₁ 0 = 0 := by dsimp only [φ₁]; rw [zero_add, hφ₀a₀, sub_self]
  let B₁ : Finset (ZMod p) := B.image (· - a₀)
  have hB₁_sub : B₁ ⊆ U₁ := Finset.image_subset_image Finset.subset_union_right
  obtain ⟨x₁, hx₁B₁, hx₁_max⟩ := Finset.exists_max_image B₁ φ₁ (hB.image _)
  obtain ⟨b₀, hb₀B₁, hb₀_min⟩ := Finset.exists_min_image B₁ φ₁ (hB.image _)
  have hb₀_lt_x₁ : φ₁ b₀ < φ₁ x₁ := by
    have hle := hb₀_min x₁ hx₁B₁; have hne : b₀ ≠ x₁ := by
      rintro rfl; have hsub1 : B₁ ⊆ {b₀} := fun b hb ↦ Finset.mem_singleton.mpr
        (hφ₁.bijOn.injOn (hB₁_sub hb) (hB₁_sub hb₀B₁)
          (le_antisymm (hx₁_max b hb) (hb₀_min b hb)))
      have hcardB₁ : #B₁ = #A :=
        (Finset.card_image_of_injective _ sub_left_injective).trans hAB.symm
      have := (Finset.card_le_card hsub1).trans_eq (Finset.card_singleton _); omega
    exact lt_of_le_of_ne hle fun heq ↦
      hne (hφ₁.bijOn.injOn (hB₁_sub hb₀B₁) (hB₁_sub hx₁B₁) heq)
  let d_shift : ZMod p := a₀ + b₀; let A₂ : Finset (ZMod p) := A.image (· - d_shift)
  let B₂_tr : Finset (ZMod p) := B.image (· - d_shift); let x : ZMod p := x₁ - b₀
  have hA₂_card : #A₂ = #A := Finset.card_image_of_injective _ sub_left_injective
  have hB₂_tr_card : #B₂_tr = #A :=
    (Finset.card_image_of_injective _ sub_left_injective).trans hAB.symm
  have hB₂_tr_eq : B₂_tr = B₁.image (· - b₀) := by
    dsimp only [B₂_tr, B₁]
    rw [Finset.image_image]
    refine Finset.image_congr fun b _ ↦ ?_
    dsimp only [Function.comp_apply, d_shift]; abel
  have h0B₂_tr : (0 : ZMod p) ∈ B₂_tr := by
    rw [hB₂_tr_eq]; exact Finset.mem_image.mpr ⟨b₀, hb₀B₁, sub_self b₀⟩
  have hxB₂_tr : x ∈ B₂_tr := by rw [hB₂_tr_eq]; exact Finset.mem_image_of_mem _ hx₁B₁
  have hx0 : x ≠ 0 := fun hx0' ↦ by
    have : b₀ = x₁ := (sub_eq_zero.mp hx0').symm; subst this; omega
  have hx_ord : ∀ m : ℕ, 0 < m → m ≤ 2 * #A₂ → m • x ≠ 0 := by
    intro m hm1 hm2 h0; rw [nsmul_eq_mul, mul_eq_zero] at h0; rcases h0 with hm0 | hx0'
    · have := Nat.le_of_dvd hm1 ((ZMod.natCast_eq_zero_iff m p).mp hm0); omega
    · exact hx0 hx0'
  have hgap : ∀ b₁ ∈ B₂_tr.erase x, ∀ b₂ ∈ B₂_tr.erase x,
      ∀ t : ℤ, 1 ≤ |t| → |t| ≤ (s : ℤ) → b₂ - b₁ ≠ t • x := by
    have hgap_pos : ∀ b₁ ∈ B₂_tr.erase x, ∀ b₂ ∈ B₂_tr.erase x,
        ∀ k : ℕ, 1 ≤ k → k ≤ s → b₂ - b₁ ≠ k • x := by
      intro b₁ hb₁ b₂ hb₂ k hk1 hks heq; rw [hB₂_tr_eq] at hb₁ hb₂
      rcases Finset.mem_image.mp (Finset.mem_erase.mp hb₁).2 with ⟨u₁, hu₁B₁, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_erase.mp hb₂).2 with ⟨u₂, hu₂B₁, rfl⟩
      have hu₁_ne : u₁ ≠ x₁ := fun h ↦ (Finset.mem_erase.mp hb₁).1 (by simp [x, h])
      have hu₂_ne : u₂ ≠ x₁ := fun h ↦ (Finset.mem_erase.mp hb₂).1 (by simp [x, h])
      have hφ_lt1 : φ₁ u₁ < φ₁ x₁ := lt_of_le_of_ne (hx₁_max u₁ hu₁B₁) fun h ↦
        hu₁_ne (hφ₁.bijOn.injOn (hB₁_sub hu₁B₁) (hB₁_sub hx₁B₁) h)
      have hφ_lt2 : φ₁ u₂ < φ₁ x₁ := lt_of_le_of_ne (hx₁_max u₂ hu₂B₁) fun h ↦
        hu₂_ne (hφ₁.bijOn.injOn (hB₁_sub hu₂B₁) (hB₁_sub hx₁B₁) h)
      have hφ_ge1 : φ₁ b₀ ≤ φ₁ u₁ := hb₀_min u₁ hu₁B₁
      let m₁ : Multiset (ZMod p) := u₂ ::ₘ Multiset.replicate k b₀
      let m₂ : Multiset (ZMod p) := u₁ ::ₘ Multiset.replicate k x₁
      have hm₁ : ∀ ⦃u⦄, u ∈ m₁ → u ∈ (U₁ : Set (ZMod p)) := fun u hu ↦ by
        simp only [m₁, Multiset.mem_cons, Multiset.mem_replicate] at hu
        rcases hu with rfl | ⟨_, rfl⟩
        · exact hB₁_sub hu₂B₁
        · exact hB₁_sub hb₀B₁
      have hm₂ : ∀ ⦃u⦄, u ∈ m₂ → u ∈ (U₁ : Set (ZMod p)) := fun u hu ↦ by
        simp only [m₂, Multiset.mem_cons, Multiset.mem_replicate] at hu
        rcases hu with rfl | ⟨_, rfl⟩
        · exact hB₁_sub hu₁B₁
        · exact hB₁_sub hx₁B₁
      have hφ₁k : IsAddFreimanIso (k + 1) (U₁ : Set (ZMod p)) (R₁ : Set ℤ) φ₁ :=
        hφ₁.mono (hmn := by omega)
      have hiff := hφ₁k.map_sum_eq_map_sum hm₁ hm₂ (by simp [m₁]) (by simp [m₂])
      have hsum_eq : m₁.sum = m₂.sum := by
        simp only [m₁, m₂, Multiset.sum_cons, Multiset.sum_replicate]
        have h1 : (u₂ - b₀) - (u₁ - b₀) = k • (x₁ - b₀) := heq
        rw [nsmul_sub] at h1; linear_combination h1
      have hf_eq := hiff.mpr hsum_eq
      simp only [m₁, m₂, Multiset.map_cons, Multiset.map_replicate, Multiset.sum_cons,
        Multiset.sum_replicate, nsmul_eq_mul] at hf_eq
      have hstep_ge : φ₁ x₁ - φ₁ b₀ ≤ (k : ℤ) * (φ₁ x₁ - φ₁ b₀) :=
        le_mul_of_one_le_left (sub_nonneg.mpr hb₀_lt_x₁.le) (Int.ofNat_le.mpr hk1)
      linarith
    intro b₁ hb₁ b₂ hb₂ t ht1 hts heq; rcases le_or_gt 0 t with hnn | hneg
    · rw [abs_of_nonneg hnn] at ht1 hts
      have ht_eq : t • x = t.toNat • x := by rw [← natCast_zsmul, Int.toNat_of_nonneg hnn]
      exact hgap_pos b₁ hb₁ b₂ hb₂ t.toNat (by omega) (by omega) (heq.trans ht_eq)
    · rw [abs_of_neg hneg] at ht1 hts
      have ht_eq : (-t).toNat • x = (-t) • x := by
        rw [← natCast_zsmul, Int.toNat_of_nonneg (by omega)]
      have hswap : b₁ - b₂ = (-t).toNat • x := by
        rw [ht_eq, neg_zsmul]; linear_combination -heq
      exact hgap_pos b₂ hb₂ b₁ hb₁ (-t).toNat (by omega) (by omega) hswap
  let A₂' : Finset (ZMod p) := A'.image (· - d_shift)
  have hA₂'_sub : A₂' ⊆ A₂ := Finset.image_subset_image hA'_sub
  have hA₂'_card : (1 / 2 + c₁ / 4) * (#A₂ : ℝ) ≤ (#A₂' : ℝ) := by
    dsimp only [A₂', A₂]
    rw [Finset.card_image_of_injective _ sub_left_injective,
      Finset.card_image_of_injective _ sub_left_injective]
    exact hA'_card
  have hA₂'B₂_le : (#(A₂' + B₂_tr) : ℝ) ≤ (108 / c₁ ^ 2) * (#A₂ : ℝ) := by
    rw [card_image_sub_add, hA₂_card]; exact hA'B_le
  let S₂ : Finset (ZMod p) := (A₂' + B₂_tr) ∪ (A₂ ∪ (A₂ + ({x} : Finset (ZMod p))))
  have hS₂_le : (#S₂ : ℝ) ≤ K₁ * (#A₂ : ℝ) := by
    have h1 : #S₂ ≤ #(A₂' + B₂_tr) + (#A₂ + #(A₂ + ({x} : Finset (ZMod p)))) :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
    rw [Finset.card_add_singleton] at h1
    have h1r : (#S₂ : ℝ) ≤ (#(A₂' + B₂_tr) : ℝ) + 2 * (#A₂ : ℝ) := by
      exact_mod_cast (by omega : #S₂ ≤ #(A₂' + B₂_tr) + 2 * #A₂)
    rw [hK₁_def, add_mul]; linarith
  let A₂'' : Finset (ZMod p) := A₂.filter fun a ↦
    c₂ * (#A₂ : ℝ) ≤ (#((({a} : Finset (ZMod p)) + B₂_tr) ∩ S₂) : ℝ)
  have hA₂''_sub : A₂'' ⊆ A₂ := Finset.filter_subset _ _
  have hdegB_S₂ : ∀ b : ↥B₂_tr,
      (1 / 2 + c₁ / 4) * (#A₂ : ℝ) ≤
        ((Finset.sumsetBipartiteGraph A₂ B₂_tr S₂).degree (Sum.inr b) : ℝ) := by
    intro b; rw [Finset.degree_sumsetBipartiteGraph_inr_eq_card_inter]
    have hsub : A₂'.image (· + (b : ZMod p)) ⊆
        (A₂ + ({(b : ZMod p)} : Finset (ZMod p))) ∩ S₂ := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩; exact Finset.mem_inter.mpr
        ⟨Finset.add_mem_add (hA₂'_sub ha) (Finset.mem_singleton_self _),
          Finset.mem_union_left _ (Finset.add_mem_add ha b.2)⟩
    have h1 : (#A₂' : ℝ) ≤ (#((A₂ + ({(b : ZMod p)} : Finset (ZMod p))) ∩ S₂) : ℝ) := by
      rw [← Finset.card_image_of_injective A₂' (fun _ _ h ↦ add_right_cancel h)]
      exact Nat.cast_le.mpr (Finset.card_le_card hsub)
    linarith
  have hA₂''B₂_le : (#(A₂'' + B₂_tr) : ℝ) ≤ K₂ * (#A₂ : ℝ) := by
    have hw_pos : 0 < (c₂ * (#A₂ : ℝ)) * ((c₁ / 2) * (#A₂ : ℝ)) := by
      rw [hA₂_card]; positivity
    have hwalk := Finset.card_add_subset_le_pow_div_of_odd_walks (C := S₂) hA₂''_sub
      Finset.Subset.rfl (by decide : Odd 3) hw_pos fun a ha b hb ↦ by
        have ha_deg : c₂ * (#A₂ : ℝ) ≤
            ((Finset.sumsetBipartiteGraph A₂ B₂_tr S₂).degree
              (Sum.inl ⟨a, hA₂''_sub ha⟩) : ℝ) := by
          rw [Finset.degree_sumsetBipartiteGraph_inl_eq_card_inter]
          exact (Finset.mem_filter.mp ha).2
        have h3 := Finset.mul_two_mul_sub_le_card_finsetWalkLength_three (A := A₂)
          (B := B₂_tr) (C := S₂) (a := ⟨a, hA₂''_sub ha⟩) (b := ⟨b, hb⟩)
          (by rw [hA₂_card]; positivity) ha_deg hdegB_S₂
        have hdeg2 : (c₁ / 2) * (#A₂ : ℝ) ≤
            2 * ((Finset.sumsetBipartiteGraph A₂ B₂_tr S₂).degree (Sum.inr ⟨b, hb⟩) : ℝ) -
              (#A₂ : ℝ) := by linarith [hdegB_S₂ ⟨b, hb⟩]
        have hmul := mul_le_mul_of_nonneg_left hdeg2
          (by rw [hA₂_card]; positivity : (0 : ℝ) ≤ c₂ * (#A₂ : ℝ))
        linarith
    have hS3 : (#S₂ : ℝ) ^ 3 ≤ (K₁ * (#A₂ : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hS₂_le 3
    have hdiv : (K₁ * (#A₂ : ℝ)) ^ 3 / ((c₂ * (#A₂ : ℝ)) * ((c₁ / 2) * (#A₂ : ℝ))) =
        K₂ * (#A₂ : ℝ) := by
      have hc₁_ne : c₁ ≠ 0 := hc₁_pos.ne'; have hc₂_ne : c₂ ≠ 0 := hc₂_pos.ne'
      have hn_ne : (#A₂ : ℝ) ≠ 0 := by rw [hA₂_card]; exact hn_pos.ne'
      rw [hK₂_def]; field_simp
    exact hwalk.trans ((div_le_div_of_nonneg_right hS3 hw_pos.le).trans_eq hdiv)
  have hdense : ∀ u₀ : ZMod p, #{j ∈ Finset.range s | u₀ + j • x ∈ A₂''} ≤ k' := by
    intro u₀; let J : Finset ℕ := (Finset.range s).filter fun j ↦ u₀ + j • x ∈ A₂''
    let P : Finset (ZMod p) := J.image fun j ↦ u₀ + j • x
    have hP_inj : Set.InjOn (fun j : ℕ ↦ u₀ + j • x) (J : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ heq; have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
      have hsmul : ((j₁ : ZMod p) - (j₂ : ZMod p)) * x = 0 := by
        have h3 : (j₁ : ℕ) • x = (j₂ : ℕ) • x := add_left_cancel heq
        rw [nsmul_eq_mul, nsmul_eq_mul] at h3; linear_combination h3
      rcases mul_eq_zero.mp hsmul with hdiff | hx0'
      · by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hdvd : p ∣ j₂ - j₁ := (ZMod.natCast_eq_zero_iff (j₂ - j₁) p).mp (by
            push_cast [Nat.cast_sub hlt.le]
            exact neg_eq_zero.mp (by linear_combination hdiff))
          have := Nat.le_of_dvd (by omega) hdvd; omega
        · have hdvd : p ∣ j₁ - j₂ := (ZMod.natCast_eq_zero_iff (j₁ - j₂) p).mp (by
            push_cast [Nat.cast_sub hgt.le]
            exact sub_eq_zero.mpr (by linear_combination hdiff))
          have := Nat.le_of_dvd (by omega) hdvd; omega
      · exact absurd hx0' hx0
    have hPB'_le : #P * #(B₂_tr.erase x) ≤ #(A₂'' + B₂_tr) := by
      rw [← Finset.card_product]
      refine Finset.card_le_card_of_injOn (fun qb : ZMod p × ZMod p ↦ qb.1 + qb.2) ?_ ?_
      · intro qb hqb; rcases Finset.mem_product.mp hqb with ⟨hq, hb⟩
        rcases Finset.mem_image.mp hq with ⟨j, hj, hq_eq⟩
        dsimp only; rw [← hq_eq]
        exact Finset.mem_coe.mpr (Finset.add_mem_add
          (Finset.mem_filter.mp hj).2 (Finset.erase_subset _ _ hb))
      · intro qb₁ hqb₁ qb₂ hqb₂ heq
        rcases Finset.mem_product.mp hqb₁ with ⟨hq₁, hb₁⟩
        rcases Finset.mem_product.mp hqb₂ with ⟨hq₂, hb₂⟩
        rcases Finset.mem_image.mp hq₁ with ⟨j₁, hj₁, hq₁_eq⟩
        rcases Finset.mem_image.mp hq₂ with ⟨j₂, hj₂, hq₂_eq⟩
        dsimp only at heq
        have hj₁_lt := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
        have hj₂_lt := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
        have hj_eq : j₁ = j₂ := by
          by_contra hne; have hdiff : qb₂.2 - qb₁.2 = ((j₁ : ℤ) - (j₂ : ℤ)) • x := by
            rw [sub_zsmul, natCast_zsmul, natCast_zsmul]
            calc qb₂.2 - qb₁.2 = (qb₂.1 + qb₂.2) - (qb₁.1 + qb₁.2) + (qb₁.1 - qb₂.1) := by ring
              _ = (u₀ + j₁ • x) - (u₀ + j₂ • x) := by
                  rw [← heq, ← hq₁_eq, ← hq₂_eq, sub_self, zero_add]
              _ = j₁ • x - j₂ • x := by abel
              _ = j₁ • x + -(j₂ • x) := sub_eq_add_neg _ _
          have habs1 : 1 ≤ |(j₁ : ℤ) - (j₂ : ℤ)| := by rw [le_abs]; omega
          have habs2 : |(j₁ : ℤ) - (j₂ : ℤ)| ≤ (s : ℤ) := by rw [abs_le]; omega
          exact hgap qb₁.2 hb₁ qb₂.2 hb₂ ((j₁ : ℤ) - (j₂ : ℤ)) habs1 habs2 hdiff
        subst hj_eq
        have hq12 : qb₁.1 = qb₂.1 := hq₁_eq.symm.trans hq₂_eq
        rw [hq12] at heq
        exact Prod.ext hq12 (add_left_cancel heq)
    have hB'_card : #(B₂_tr.erase x) = #A₂ - 1 := by
      rw [Finset.card_erase_of_mem hxB₂_tr, hB₂_tr_card, hA₂_card]
    have hJr : (#J : ℝ) * ((#A₂ : ℝ) - 1) ≤ K₂ * (#A₂ : ℝ) := by
      have h1 : (#J * (#A₂ - 1) : ℕ) ≤ #(A₂'' + B₂_tr) := by
        rw [← Finset.card_image_of_injOn hP_inj, ← hB'_card]; exact hPB'_le
      have h1r : ((#J * (#A₂ - 1) : ℕ) : ℝ) ≤ (#(A₂'' + B₂_tr) : ℝ) := Nat.cast_le.mpr h1
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ #A₂), Nat.cast_one] at h1r
      exact h1r.trans hA₂''B₂_le
    have hA2r : (2 : ℝ) ≤ (#A₂ : ℝ) := Nat.ofNat_le_cast.mpr (by omega : 2 ≤ #A₂)
    have hmul_k2 := mul_le_mul_of_nonneg_left
      (by linarith : (#A₂ : ℝ) ≤ 2 * ((#A₂ : ℝ) - 1)) hK₂_pos.le
    have h1 : (#J : ℝ) ≤ 2 * K₂ :=
      le_of_mul_le_mul_right (by linarith) (by linarith : (0 : ℝ) < (#A₂ : ℝ) - 1)
    exact_mod_cast h1.trans hk'_ge
  have hdeg_out : ∀ a ∈ A₂ \ A₂'',
      (#((({a} : Finset (ZMod p)) + B₂_tr.erase x) ∩
        (A₂ ∪ (A₂ + ({x} : Finset (ZMod p))))) : ℝ) ≤ c₂ * (#A₂ : ℝ) := by
    intro a ha
    have haA₂ := (Finset.mem_sdiff.mp ha).1; have ha_not := (Finset.mem_sdiff.mp ha).2
    have hdeg_lt : (#((({a} : Finset (ZMod p)) + B₂_tr) ∩ S₂) : ℝ) < c₂ * (#A₂ : ℝ) :=
      lt_of_not_ge fun hge ↦ ha_not (Finset.mem_filter.mpr ⟨haA₂, hge⟩)
    have hsub : (({a} : Finset (ZMod p)) + B₂_tr.erase x) ∩
        (A₂ ∪ (A₂ + ({x} : Finset (ZMod p)))) ⊆ (({a} : Finset (ZMod p)) + B₂_tr) ∩ S₂ :=
      Finset.inter_subset_inter (Finset.add_subset_add_left (Finset.erase_subset _ _))
        Finset.subset_union_right
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hdeg_lt.le
  obtain ⟨B₃, hB₃_sub, hB₃_card, hB₃_ge⟩ :=
    Finset.exists_subset_card_le_three_card_add_ge_of_gap
      (hA₂_card.trans hB₂_tr_card.symm) (by omega) h0B₂_tr hxB₂_tr hx0
      hA₂''_sub hc₂_pos hc₂_100 hs_pos1 hk'_le hs_ge hx_ord hgap hdense hdeg_out
  let B_s : Finset (ZMod p) := B.filter fun b ↦ b - d_shift ∈ B₃
  have hB_s_img : B_s.image (· - d_shift) = B₃ := by
    ext u; simp only [B_s, Finset.mem_image, Finset.mem_filter]
    refine ⟨fun ⟨b, ⟨_, hb⟩, hdb⟩ ↦ hdb ▸ hb, fun hu ↦ ?_⟩
    rcases Finset.mem_image.mp (hB₃_sub hu) with ⟨b, hbB, rfl⟩; exact ⟨b, ⟨hbB, hu⟩, rfl⟩
  have hB_s_card : #B_s ≤ 3 := by
    rw [← Finset.card_image_of_injective B_s sub_left_injective, hB_s_img]; exact hB₃_card
  refine ⟨B_s, Finset.filter_subset _ _, hB_s_card, ?_⟩
  have hsum_eq : #(A + B_s) = #(A₂ + B₃) := by
    rw [← hB_s_img]; exact (card_image_sub_add A B_s d_shift).symm
  omega

/-- **Theorem 1.3 / Theorem 3.1** ( in `arXiv:2210.07196`): via Freiman's
rectification principle (`PaperLib.ZMod.freiman_rectification`), there exists `α > 0` such that
for any prime `p` and nonempty subsets `A, B ⊆ ZMod p` with `#A = #B ≤ α * p`, there exists a
subset `B_s ⊆ B` of size at most `3` such that `#(A + B_s) ≥ 2 * #A - 1`. -/
theorem exists_subset_card_le_three_card_add_ge_zmod :
    ∃ α : ℝ, 0 < α ∧
      ∀ {p : ℕ} [Fact p.Prime] (A B : Finset (ZMod p)),
        A.Nonempty → B.Nonempty → #A = #B → (#A : ℝ) ≤ α * (p : ℝ) →
        ∃ B_s ⊆ B, #B_s ≤ 3 ∧ 2 * #A - 1 ≤ #(A + B_s) := by
  obtain ⟨c_ap, hc_ap_pos, hClose⟩ := exists_subset_card_le_three_card_add_ge_of_close_interval
  obtain ⟨c_diff_max, hc_diff_max_pos, hDiff⟩ := isContainedInAP_of_card_sub_lt_param
  let c : ℝ := min c_ap c_diff_max
  have hc_pos : 0 < c := lt_min hc_ap_pos hc_diff_max_pos
  have hc_ap : c ≤ c_ap := min_le_left _ _; have hc_diff : c ≤ c_diff_max := min_le_right _ _
  let c₁ : ℝ := min (1 / 4) (c / (4 * (2 + c))); have hc₁_pos : 0 < c₁ := by positivity
  have hc₁_quarter : c₁ ≤ 1 / 4 := min_le_left _ _
  have hc₁_small : c₁ ≤ c / (4 * (2 + c)) := min_le_right _ _
  let K₁ : ℝ := 108 / c₁ ^ 2 + 2; have hK₁_pos : 0 < K₁ := by positivity
  let c₂ : ℝ := min (1 / 100) (c₁ / 16); have hc₂_pos : 0 < c₂ := by positivity
  have hc₂_100 : c₂ ≤ 1 / 100 := min_le_left _ _; have hc₂_c₁ : c₂ ≤ c₁ / 16 := min_le_right _ _
  let K₂ : ℝ := 2 * K₁ ^ 3 / (c₂ * c₁); have hK₂_pos : 0 < K₂ := by positivity
  let k' : ℕ := Nat.ceil (2 * K₂); let s : ℕ := max (4 * k') (Nat.ceil (16 / c₂))
  have hs_pos1 : 1 ≤ s := le_trans (Nat.one_le_iff_ne_zero.mpr (by
    have : 0 < Nat.ceil (16 / c₂) := Nat.ceil_pos.mpr (by positivity); omega)) (le_max_right _ _)
  have hk'_le : 4 * k' ≤ s := le_max_left _ _
  have hs_ge : 16 / c₂ ≤ (s : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  obtain ⟨c_rect, hc_rect_pos, hRect_inst⟩ :=
    PaperLib.ZMod.freiman_rectification (5 * K₁ ^ 2 + 2 * K₁) (s + 1) (by positivity)
  let α : ℝ := min (min c_ap (c / 2)) (min (c_rect / 4) (min (1 / 4) (1 / ((s : ℝ) + 2))))
  refine ⟨α, by positivity, fun {p} hp A B hA hB hAB hAp ↦ ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hα_ap : α ≤ c_ap := (min_le_left _ _).trans (min_le_left _ _)
  have hα_c : α ≤ c / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hα_rect : α ≤ c_rect / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hα_quarter : α ≤ 1 / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα_s : α ≤ 1 / ((s : ℝ) + 2) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  by_cases hn2 : #A < 2
  · have hA1 : #A = 1 := by have := hA.card_pos; omega
    refine ⟨B, Finset.Subset.rfl, by omega, ?_⟩; have := (hA.add hB).card_pos; omega
  · push Not at hn2
    have hn_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr (by omega)
    have hBr : (#B : ℝ) = (#A : ℝ) := congrArg (Nat.cast : ℕ → ℝ) hAB.symm
    have h2n_lt_p : 2 * #A < p := by
      have h1 : (#A : ℝ) ≤ (1 / 4) * (p : ℝ) :=
        hAp.trans (mul_le_mul_of_nonneg_right hα_quarter hp_pos.le)
      exact_mod_cast (by linarith : (2 : ℝ) * (#A : ℝ) < (p : ℝ))
    have hs_lt_p : s < p := by
      have h1 : (1 : ℝ) ≤ (#A : ℝ) := Nat.one_le_cast.mpr (by omega)
      have h2 : (#A : ℝ) ≤ 1 / ((s : ℝ) + 2) * (p : ℝ) :=
        hAp.trans (mul_le_mul_of_nonneg_right hα_s hp_pos.le)
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < (s : ℝ) + 2)] at h2
      exact_mod_cast (by nlinarith : (s : ℝ) < (p : ℝ))
    by_cases hAP : ZMod.IsContainedInAP B ((1 + c) * (#B : ℝ))
    · obtain ⟨a₀, d₀, hd₀, hcov⟩ := hAP
      refine hClose A B hA hB hAB (hAp.trans (mul_le_mul_of_nonneg_right hα_ap hp_pos.le))
        ⟨a₀, d₀, hd₀, fun b hb ↦ ?_⟩
      rcases hcov b hb with ⟨i, hi, rfl⟩
      exact ⟨i, hi.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)), rfl⟩
    · have hBB_ge : (2 + c) * (#B : ℝ) ≤ (#(B - B) : ℝ) := by
        by_contra hlt; push Not at hlt
        have hBp : (2 + c) * (#B : ℝ) < 4 * c * (p : ℝ) := by
          have h1 : (#B : ℝ) ≤ (c / 2) * (p : ℝ) := by
            rw [hBr]; exact hAp.trans (mul_le_mul_of_nonneg_right hα_c hp_pos.le)
          nlinarith
        exact hAP (hDiff hc_pos hc_diff B hlt hBp)
      -- Step 1: find B₂ ⊆ B with #B₂ ≤ 2 and #(A + B₂) ≥ (3/2 + c₁) * #A
      have hex_B₂ : ∃ B₂ ⊆ B, #B₂ ≤ 2 ∧ (3 / 2 + c₁) * (#A : ℝ) ≤ (#(A + B₂) : ℝ) := by
        by_contra hnone; push Not at hnone
        have hfib_ge : ∀ d ∈ B - B,
            (1 / 2 - c₁) * (#A : ℝ) ≤ (#((A ×ˢ A).filter fun q ↦ q.1 - q.2 = d) : ℝ) := by
          intro d hd; rcases Finset.mem_sub.mp hd with ⟨b₂, hb₂, b₁, hb₁, rfl⟩
          have hB₁₂_sub : ({b₁, b₂} : Finset (ZMod p)) ⊆ B := Finset.insert_subset hb₁
            (Finset.singleton_subset_iff.mpr hb₂)
          have hsum_lt := hnone {b₁, b₂} hB₁₂_sub ((Finset.card_insert_le _ _).trans (by simp))
          have hunion_eq : A + ({b₁, b₂} : Finset (ZMod p)) =
              (A + ({b₁} : Finset (ZMod p))) ∪ (A + ({b₂} : Finset (ZMod p))) := by
            ext x; rw [Finset.mem_union]
            simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨a, ha, z, hz, haz⟩ ↦ hz.elim (fun h ↦ Or.inl ⟨a, ha, z, h, haz⟩)
              (fun h ↦ Or.inr ⟨a, ha, z, h, haz⟩),
              fun h ↦ h.elim (fun ⟨a, ha, z, hz, haz⟩ ↦ ⟨a, ha, z, Or.inl hz, haz⟩)
                (fun ⟨a, ha, z, hz, haz⟩ ↦ ⟨a, ha, z, Or.inr hz, haz⟩)⟩
          have hie := Finset.card_union_add_card_inter
            (A + ({b₁} : Finset (ZMod p))) (A + ({b₂} : Finset (ZMod p)))
          rw [← hunion_eq, Finset.card_add_singleton, Finset.card_add_singleton] at hie
          have hinj_inter : #((A + ({b₁} : Finset (ZMod p))) ∩ (A + ({b₂} : Finset (ZMod p)))) ≤
              #((A ×ˢ A).filter fun q ↦ q.1 - q.2 = b₂ - b₁) := by
            have hrep : ∀ y : ↥((A + ({b₁} : Finset (ZMod p))) ∩ (A + ({b₂} : Finset (ZMod p)))),
                ∃ a₂ ∈ A, ((y : ZMod p) - b₁) - a₂ = b₂ - b₁ := by
              rintro ⟨y, hy⟩
              rcases Finset.mem_add.mp (Finset.mem_inter.mp hy).2 with ⟨a₂, ha₂, z, hz, hy₂⟩
              rw [Finset.mem_singleton] at hz; subst hz; exact ⟨a₂, ha₂, by linear_combination -hy₂⟩
            choose a₂ ha₂_mem ha₂_eq using hrep
            refine (Finset.card_bij (fun y hy ↦ (y - b₁, a₂ ⟨y, hy⟩)) ?_ ?_ ?_).le
            · intro y hy
              rcases Finset.mem_add.mp (Finset.mem_inter.mp hy).1 with ⟨a₁, ha₁, z, hz, rfl⟩
              rw [Finset.mem_singleton] at hz; subst hz
              rw [Finset.mem_filter, Finset.mem_product]
              exact ⟨⟨by simpa using ha₁, ha₂_mem ⟨a₁ + z, hy⟩⟩, ha₂_eq ⟨a₁ + z, hy⟩⟩
            · intro y₁ _ y₂ _ h; exact sub_left_inj.mp (Prod.ext_iff.mp h).1
            · intro q hq
              have hq1 := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
              have hq2 := (Finset.mem_filter.mp hq).2
              have hymem : q.1 + b₁ ∈
                  (A + ({b₁} : Finset (ZMod p))) ∩ (A + ({b₂} : Finset (ZMod p))) :=
                Finset.mem_inter.mpr ⟨Finset.add_mem_add hq1.1 (Finset.mem_singleton_self b₁),
                  Finset.mem_add.mpr ⟨q.2, hq1.2, b₂, Finset.mem_singleton_self b₂,
                    by linear_combination -hq2⟩⟩
              refine ⟨q.1 + b₁, hymem, Prod.ext (add_sub_cancel_right q.1 b₁) ?_⟩
              have heq2 := ha₂_eq ⟨q.1 + b₁, hymem⟩
              rw [add_sub_cancel_right] at heq2; linear_combination -heq2 + hq2
          have hier : (#(A + ({b₁, b₂} : Finset (ZMod p))) : ℝ) +
              (#((A ×ˢ A).filter fun q ↦ q.1 - q.2 = b₂ - b₁) : ℝ) ≥ 2 * (#A : ℝ) := by
            exact_mod_cast (by omega : #(A + {b₁, b₂}) +
              #((A ×ˢ A).filter fun q ↦ q.1 - q.2 = b₂ - b₁) ≥ 2 * #A)
          linarith
        have hsum_fib := sum_fibers_card_ge (A ×ˢ A) (fun q ↦ q.1 - q.2) (B - B)
          (fun d ↦ #((A ×ˢ A).filter fun q ↦ q.1 - q.2 = d)) (fun _ _ ↦ le_rfl)
        rw [Finset.card_product] at hsum_fib
        have hsum_r : (∑ d ∈ B - B, (#((A ×ˢ A).filter fun q ↦ q.1 - q.2 = d) : ℝ)) ≤
            (#A : ℝ) * (#A : ℝ) := by exact_mod_cast hsum_fib
        have hlow_sum : (#(B - B) : ℝ) * ((1 / 2 - c₁) * (#A : ℝ)) ≤
            ∑ d ∈ B - B, (#((A ×ˢ A).filter fun q ↦ q.1 - q.2 = d) : ℝ) :=
          (by rw [Finset.sum_const, nsmul_eq_mul] :
            (#(B - B) : ℝ) * ((1 / 2 - c₁) * (#A : ℝ)) = _).trans_le (Finset.sum_le_sum hfib_ge)
        have hcc1 : (2 + c) * c₁ ≤ c / 4 := by
          have hmul := mul_le_mul_of_nonneg_left hc₁_small (by linarith : (0 : ℝ) < 2 + c).le
          have heq : (2 + c) * (c / (4 * (2 + c))) = c / 4 := by field_simp
          linarith
        have hprod1 : 1 < (2 + c) * (1 / 2 - c₁) := by linarith
        have hprod2 : (#A : ℝ) * (#A : ℝ) < ((2 + c) * (#A : ℝ)) * ((1 / 2 - c₁) * (#A : ℝ)) := by
          have := mul_lt_mul_of_pos_right hprod1 (mul_pos hn_pos hn_pos); linarith
        have hmul_bb := mul_le_mul_of_nonneg_right (hBr ▸ hBB_ge)
          (by nlinarith [hc₁_quarter, hn_pos] : (0 : ℝ) ≤ (1 / 2 - c₁) * (#A : ℝ))
        linarith
      rcases hex_B₂ with ⟨B₂, hB₂_sub, hB₂_card, hB₂_ge⟩
      -- Step 2: assume all B₃ ⊆ B of size ≤ 3 satisfy #(A + B₃) ≤ (2 + c₁/2) * #A
      by_cases hex_B₃ : ∃ B₃ ⊆ B, #B₃ ≤ 3 ∧ (2 + c₁ / 2) * (#A : ℝ) < (#(A + B₃) : ℝ)
      · rcases hex_B₃ with ⟨B₃, hB₃_sub, hB₃_card, hB₃_gt⟩
        refine ⟨B₃, hB₃_sub, hB₃_card, ?_⟩
        have h1 : 2 * #A < #(A + B₃) := by
          exact_mod_cast (by linarith [mul_pos (half_pos hc₁_pos) hn_pos] :
            2 * (#A : ℝ) < (#(A + B₃) : ℝ))
        omega
      · push Not at hex_B₃
        let C : Finset (ZMod p) := A + B₂
        have hC_le : (#C : ℝ) ≤ 3 * (#A : ℝ) := by
          have h1 := hex_B₃ B₂ hB₂_sub (by omega)
          dsimp only [C]; nlinarith [hc₁_quarter, hn_pos]
        have hdegB_C : ∀ b : ↥B,
            (1 / 2 + c₁ / 2) * (#A : ℝ) ≤
              ((Finset.sumsetBipartiteGraph A B C).degree (Sum.inr b) : ℝ) := by
          intro b; rw [Finset.degree_sumsetBipartiteGraph_inr_eq_card_inter]
          let B₂b : Finset (ZMod p) := insert (b : ZMod p) B₂
          have h1 : #(A + ({(b : ZMod p)} : Finset (ZMod p))) + #C ≤
              #(A + B₂b) + #((A + ({(b : ZMod p)} : Finset (ZMod p))) ∩ C) := by
            calc #(A + ({(b : ZMod p)} : Finset (ZMod p))) + #C
                = #((A + ({(b : ZMod p)} : Finset (ZMod p))) ∪ C) +
                    #((A + ({(b : ZMod p)} : Finset (ZMod p))) ∩ C) :=
                  (Finset.card_union_add_card_inter _ _).symm
              _ ≤ #(A + B₂b) + #((A + ({(b : ZMod p)} : Finset (ZMod p))) ∩ C) :=
                  Nat.add_le_add_right (Finset.card_le_card (Finset.union_subset
                    (Finset.add_subset_add_left (Finset.singleton_subset_iff.mpr
                      (Finset.mem_insert_self _ _)))
                    (Finset.add_subset_add_left (Finset.subset_insert _ _)))) _
          rw [Finset.card_add_singleton] at h1
          have h1r : (#A : ℝ) + (#C : ℝ) ≤
              (#(A + B₂b) : ℝ) + (#((A + ({(b : ZMod p)} : Finset (ZMod p))) ∩ C) : ℝ) := by
            exact_mod_cast h1
          have hAb_le := hex_B₃ B₂b (Finset.insert_subset b.2 hB₂_sub)
            ((Finset.card_insert_le _ _).trans (by omega))
          linarith
        let A' : Finset (ZMod p) := A.filter fun a ↦
          (c₁ / 4) * (#A : ℝ) ≤ (#((({a} : Finset (ZMod p)) + B) ∩ C) : ℝ)
        have hA'_sub : A' ⊆ A := Finset.filter_subset _ _
        have hA'_card : (1 / 2 + c₁ / 4) * (#A : ℝ) ≤ (#A' : ℝ) := by
          have hedge : ∑ b ∈ B, #{a ∈ A | a + b ∈ C} = ∑ a ∈ A, #{b ∈ B | a + b ∈ C} := by
            simp only [Finset.card_filter]; exact Finset.sum_comm
          have hlow : (1 / 2 + c₁ / 2) * ((#A : ℝ) * (#A : ℝ)) ≤
              ∑ b ∈ B, (#{a ∈ A | a + b ∈ C} : ℝ) := by
            calc (1 / 2 + c₁ / 2) * ((#A : ℝ) * (#A : ℝ))
                = ∑ _b ∈ B, ((1 / 2 + c₁ / 2) * (#A : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul, hBr]; ring
              _ ≤ ∑ b ∈ B, (#{a ∈ A | a + b ∈ C} : ℝ) := Finset.sum_le_sum fun b hb ↦ by
                  have h1 := hdegB_C ⟨b, hb⟩; rwa [Finset.degree_sumsetBipartiteGraph_inr] at h1
          have hs1 : ∑ a ∈ A', (#{b ∈ B | a + b ∈ C} : ℝ) ≤ (#A' : ℝ) * (#A : ℝ) :=
            (Finset.sum_le_sum fun a _ ↦
              (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans_eq hBr).trans
              (by rw [Finset.sum_const, nsmul_eq_mul])
          have hs2 : ∑ a ∈ A \ A', (#{b ∈ B | a + b ∈ C} : ℝ) ≤
              ((#A : ℝ) - (#A' : ℝ)) * ((c₁ / 4) * (#A : ℝ)) := by
            calc ∑ a ∈ A \ A', (#{b ∈ B | a + b ∈ C} : ℝ)
                ≤ ∑ _a ∈ A \ A', ((c₁ / 4) * (#A : ℝ)) :=
                  Finset.sum_le_sum fun a ha ↦ by
                    have haA := (Finset.mem_sdiff.mp ha).1; have hnot : ¬((c₁ / 4) * (#A : ℝ) ≤
                        (#((({a} : Finset (ZMod p)) + B) ∩ C) : ℝ)) :=
                      fun h ↦ (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨haA, h⟩)
                    have heq_deg : #{b ∈ B | a + b ∈ C} = #((({a} : Finset (ZMod p)) + B) ∩ C) := by
                      have h1 := Finset.degree_sumsetBipartiteGraph_inl_eq_card_inter A B C ⟨a, haA⟩
                      rwa [Finset.degree_sumsetBipartiteGraph_inl] at h1
                    rw [heq_deg]; linarith
              _ = ((#A : ℝ) - (#A' : ℝ)) * ((c₁ / 4) * (#A : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hA'_sub,
                    Nat.cast_sub (Finset.card_le_card hA'_sub)]
          have hhi : ∑ a ∈ A, (#{b ∈ B | a + b ∈ C} : ℝ) ≤
              (#A' : ℝ) * (#A : ℝ) + ((#A : ℝ) - (#A' : ℝ)) * ((c₁ / 4) * (#A : ℝ)) := by
            rw [← Finset.sum_sdiff hA'_sub, add_comm]; exact add_le_add hs1 hs2
          have heq_r : ∑ b ∈ B, (#{a ∈ A | a + b ∈ C} : ℝ) =
              ∑ a ∈ A, (#{b ∈ B | a + b ∈ C} : ℝ) := by exact_mod_cast hedge
          have hnonneg : (0 : ℝ) ≤ (#A' : ℝ) * ((c₁ / 4) * (#A : ℝ)) := by positivity
          have h1 : (1 / 2 + c₁ / 4) * ((#A : ℝ) * (#A : ℝ)) ≤ (#A' : ℝ) * (#A : ℝ) := by linarith
          exact le_of_mul_le_mul_right (by linarith :
            ((1 / 2 + c₁ / 4) * (#A : ℝ)) * (#A : ℝ) ≤ (#A' : ℝ) * (#A : ℝ)) hn_pos
        have hA'_ne : A'.Nonempty := Finset.card_pos.mp (by
          have : (0 : ℝ) < (#A' : ℝ) := lt_of_lt_of_le (by positivity) hA'_card
          exact_mod_cast this)
        have hA'B_le : (#(A' + B) : ℝ) ≤ (108 / c₁ ^ 2) * (#A : ℝ) := by
          have hw_pos : 0 < ((c₁ / 4) * (#A : ℝ)) * (c₁ * (#A : ℝ)) := by positivity
          have hwalk := Finset.card_add_subset_le_pow_div_of_odd_walks (C := C) hA'_sub
            Finset.Subset.rfl (by decide : Odd 3) hw_pos fun a ha b hb ↦ by
              have ha_deg : (c₁ / 4) * (#A : ℝ) ≤
                  ((Finset.sumsetBipartiteGraph A B C).degree (Sum.inl ⟨a, hA'_sub ha⟩) : ℝ) := by
                rw [Finset.degree_sumsetBipartiteGraph_inl_eq_card_inter]
                exact (Finset.mem_filter.mp ha).2
              have h3 := Finset.mul_two_mul_sub_le_card_finsetWalkLength_three (A := A) (B := B)
                (C := C) (a := ⟨a, hA'_sub ha⟩) (b := ⟨b, hb⟩) (by positivity) ha_deg hdegB_C
              have hdeg2 : c₁ * (#A : ℝ) ≤
                  2 * ((Finset.sumsetBipartiteGraph A B C).degree (Sum.inr ⟨b, hb⟩) : ℝ) -
                    (#A : ℝ) := by linarith [hdegB_C ⟨b, hb⟩]
              have hmul := mul_le_mul_of_nonneg_left hdeg2
                (by positivity : (0 : ℝ) ≤ (c₁ / 4) * (#A : ℝ))
              linarith
          have hC3 : (#C : ℝ) ^ 3 ≤ (3 * (#A : ℝ)) ^ 3 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hC_le 3
          have hdiv : (3 * (#A : ℝ)) ^ 3 / (((c₁ / 4) * (#A : ℝ)) * (c₁ * (#A : ℝ))) =
              (108 / c₁ ^ 2) * (#A : ℝ) := by
            have hc₁_ne : c₁ ≠ 0 := hc₁_pos.ne'; have hn_ne : (#A : ℝ) ≠ 0 := hn_pos.ne'
            field_simp; norm_num
          exact hwalk.trans ((div_le_div_of_nonneg_right hC3 hw_pos.le).trans_eq hdiv)
        have hAp_r : (#A : ℝ) ≤ (c_rect / 4) * (p : ℝ) :=
          hAp.trans (mul_le_mul_of_nonneg_right hα_rect hp_pos.le)
        exact exists_subset_card_le_three_of_dense_sumset_pair
          hc₁_pos rfl hc₂_pos hc₂_100 rfl hs_pos1 hk'_le (Nat.le_ceil _) hs_ge
          hRect_inst A B A' hB hAB hn2 h2n_lt_p hs_lt_p hAp_r hA'_sub hA'_card hA'B_le

end Claims_and_MainTheorem

end Papers.arxiv_2210_07196
