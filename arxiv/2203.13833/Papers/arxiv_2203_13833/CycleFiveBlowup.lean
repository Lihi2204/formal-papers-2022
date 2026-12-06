module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, John Haslegrave, Ross J.
   Kang, "When removing an independent set is optimal for reducing the chromatic number",
   arXiv:2203.13833, https://arxiv.org/abs/2203.13833, DOI:
   https://doi.org/10.1016/j.ejc.2023.103781. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.VertexStability.King

import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Clique Blow-Up of the Five-Cycle and Sharpness of King's Theorem

Formalization under standard Lean axioms of the opening discussion, King's theorem reference
(Theorem 11), and the $C_5$ clique blow-up sharpness family $G_k$ in Section 4 (lines 275–289) of
Stijn Cambie, John Haslegrave, and Ross J. Kang, *When removing an independent set is optimal for
reducing the chromatic number* (*European J. Combin.* **115** (2024), 103781, `arXiv:2203.13833v2`,
source `ivs5.tex`):

1. **Opening remark and King's theorem (Theorem 11, lines 276–283)**: finiteness of
   $\mathrm{ivs}_\omega(G)$ under $\omega(G) = \chi(G)$ is
   `SimpleGraph.indepCliqueVertexStability_ne_top_of_cliqueNum_eq`
   (`PaperLib.Combinatorics.SimpleGraph.VertexStability.Defs`), and King's theorem
   ($\omega(G) > \frac{2}{3}(\Delta(G) + 1) \implies
   \mathrm{ivs}_\omega(G) = \mathrm{vs}_\omega(G) < \infty$) is
   `SimpleGraph.indepCliqueVertexStability_eq_cliqueVertexStability_of_div_lt` and
   `SimpleGraph.indepCliqueVertexStability_eq_cliqueVertexStability_of_two_mul_lt`
   (`PaperLib.Combinatorics.SimpleGraph.VertexStability.King`), publicly re-exported here.
2. **Sharpness clique blow-up $G_k$ of $C_5$ (lines 285–288)**:
   `Papers.arxiv_2203_13833.cycleFiveBlowup` constructs $G_k$ on `Fin 5 × Fin k` and proves for
   every $k \ge 1$ that $\omega(G_k) = 2k$, $\Delta(G_k) = 3k - 1$,
   $\chi(G_k) = \lceil 5k / 2 \rceil$, $\mathrm{ivs}_\omega(G_k) = \infty$,
   $\mathrm{vs}_\omega(G_k) = 3$, and $\mathrm{vs}_\chi(G_k) = \mathrm{ivs}_\chi(G_k) \in \{1, 2\}$
   according to the parity of $k$.

## Main declarations

- **$C_5$ clique blow-up $G_k$ and exact invariants**:
  `Papers.arxiv_2203_13833.cycleFiveBlowup`,
  `Papers.arxiv_2203_13833.instDecidableRelCycleFiveBlowup`,
  `Papers.arxiv_2203_13833.cycleFiveBlowup_def`,
  `Papers.arxiv_2203_13833.cycleFiveBlowup_adj`,
  `Papers.arxiv_2203_13833.cliqueNum_cycleFiveBlowup`,
  `Papers.arxiv_2203_13833.isRegularOfDegree_cycleFiveBlowup`,
  `Papers.arxiv_2203_13833.maxDegree_cycleFiveBlowup`,
  `Papers.arxiv_2203_13833.ceil_five_mul_div_two`,
  `Papers.arxiv_2203_13833.chromaticNumber_cycleFiveBlowup`,
  `Papers.arxiv_2203_13833.indepCliqueVertexStability_cycleFiveBlowup`,
  `Papers.arxiv_2203_13833.cliqueVertexStability_cycleFiveBlowup`,
  `Papers.arxiv_2203_13833.chromaticVertexStability_cycleFiveBlowup`,
  `Papers.arxiv_2203_13833.indepChromaticVertexStability_cycleFiveBlowup`,
  `Papers.arxiv_2203_13833.king_sharp_cycleFiveBlowup`.

## Source correspondence

Corresponds to `ivs5.tex` (`arXiv:2203.13833v2`), Section 4 (lines 275–289):
- Opening remark (line 276): `SimpleGraph.indepCliqueVertexStability_ne_top_of_cliqueNum_eq`.
- Theorem 11 (King's theorem, lines 280–283):
  `SimpleGraph.indepCliqueVertexStability_eq_cliqueVertexStability_of_div_lt`,
  `SimpleGraph.indepCliqueVertexStability_eq_cliqueVertexStability_of_two_mul_lt`.
- Sharpness remark on $G_k$ (lines 285–288):
  `Papers.arxiv_2203_13833.cycleFiveBlowup`,
  `Papers.arxiv_2203_13833.cliqueNum_cycleFiveBlowup`,
  `Papers.arxiv_2203_13833.isRegularOfDegree_cycleFiveBlowup`,
  `Papers.arxiv_2203_13833.maxDegree_cycleFiveBlowup`,
  `Papers.arxiv_2203_13833.ceil_five_mul_div_two`,
  `Papers.arxiv_2203_13833.chromaticNumber_cycleFiveBlowup`,
  `Papers.arxiv_2203_13833.indepCliqueVertexStability_cycleFiveBlowup`,
  `Papers.arxiv_2203_13833.cliqueVertexStability_cycleFiveBlowup`,
  `Papers.arxiv_2203_13833.chromaticVertexStability_cycleFiveBlowup`,
  `Papers.arxiv_2203_13833.indepChromaticVertexStability_cycleFiveBlowup`,
  `Papers.arxiv_2203_13833.king_sharp_cycleFiveBlowup`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2203_13833

open SimpleGraph
open scoped Finset

section CycleFiveBlowup

/-- The clique blow-up $G_k$ of the `5`-cycle $C_5$ on `Fin 5 × Fin k`, obtained by substituting
each vertex of `cycleGraph 5` with a clique of size `k` and joining all vertices in adjacent
fibers. -/
def cycleFiveBlowup (k : ℕ) : SimpleGraph (Fin 5 × Fin k) where
  Adj u v := u ≠ v ∧ (u.1 = v.1 ∨ (cycleGraph 5).Adj u.1 v.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp Eq.symm SimpleGraph.Adj.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `cycleFiveBlowup`. -/
lemma cycleFiveBlowup_def (k : ℕ) :
    cycleFiveBlowup k =
      { Adj := fun u v ↦ u ≠ v ∧ (u.1 = v.1 ∨ (cycleGraph 5).Adj u.1 v.1)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp Eq.symm SimpleGraph.Adj.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

@[simp, grind =]
theorem cycleFiveBlowup_adj {k : ℕ} {u v : Fin 5 × Fin k} :
    (cycleFiveBlowup k).Adj u v ↔ u ≠ v ∧ (u.1 = v.1 ∨ (cycleGraph 5).Adj u.1 v.1) := by rfl

/-- Decidable adjacency instance for `cycleFiveBlowup`. -/
scoped instance instDecidableRelCycleFiveBlowup (k : ℕ) : DecidableRel (cycleFiveBlowup k).Adj :=
  fun u v ↦
    decidable_of_iff' (u ≠ v ∧ (u.1 = v.1 ∨ (cycleGraph 5).Adj u.1 v.1)) cycleFiveBlowup_adj

private lemma c5_indep_card_le_two :
    ∀ J : Finset (Fin 5), (cycleGraph 5).IsIndepSet (J : Set (Fin 5)) → #J ≤ 2 := by decide

private lemma c5_exists_adj_disjoint_of_isIndepSet :
    ∀ J : Finset (Fin 5), (cycleGraph 5).IsIndepSet (J : Set (Fin 5)) →
      ∃ a b : Fin 5, (cycleGraph 5).Adj a b ∧ a ∉ J ∧ b ∉ J := by decide

private lemma c5_exists_adj_disjoint_of_card_lt_three :
    ∀ J : Finset (Fin 5), #J < 3 →
      ∃ a b : Fin 5, (cycleGraph 5).Adj a b ∧ a ∉ J ∧ b ∉ J := by decide

private lemma c5_adj_mem_cover :
    ∀ a b : Fin 5, (cycleGraph 5).Adj a b →
      a ∈ ({0, 2, 4} : Finset (Fin 5)) ∨ b ∈ ({0, 2, 4} : Finset (Fin 5)) := by decide

private lemma isClique_fst_image_of_cycleFiveBlowup {k : ℕ} {Q : Finset (Fin 5 × Fin k)}
    (hQ : (cycleFiveBlowup k).IsClique (Q : Set (Fin 5 × Fin k))) :
    (cycleGraph 5).IsClique ((Q.image Prod.fst : Finset (Fin 5)) : Set (Fin 5)) := by
  intro a ha b hb hab
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
  exact (hQ hu hv (fun h ↦ hab (congrArg Prod.fst h))).2.resolve_left hab

private lemma isIndepSet_fst_image_of_cycleFiveBlowup {k : ℕ} {I : Finset (Fin 5 × Fin k)}
    (hI : (cycleFiveBlowup k).IsIndepSet (I : Set (Fin 5 × Fin k))) :
    (cycleGraph 5).IsIndepSet ((I.image Prod.fst : Finset (Fin 5)) : Set (Fin 5)) := by
  intro a ha b hb hab hadj
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
  have huv : u ≠ v := fun h ↦ hab (congrArg Prod.fst h)
  exact hI hu hv huv ⟨huv, Or.inr hadj⟩

private lemma two_mul_le_cliqueNum_induce_compl_of_adj_notMem {k : ℕ}
    {S : Finset (Fin 5 × Fin k)} {a b : Fin 5} (hadj : (cycleGraph 5).Adj a b)
    (ha : a ∉ S.image Prod.fst) (hb : b ∉ S.image Prod.fst) :
    2 * k ≤ ((cycleFiveBlowup k).induce (S : Set (Fin 5 × Fin k))ᶜ).cliqueNum := by
  let K : Finset (Fin 5 × Fin k) := ({a, b} : Finset (Fin 5)) ×ˢ Finset.univ
  have hK_cl : (cycleFiveBlowup k).IsClique (K : Set (Fin 5 × Fin k)) := fun u hu v hv huv ↦ by
    refine ⟨huv, ?_⟩
    rcases Finset.mem_insert.mp (Finset.mem_product.mp (Finset.mem_coe.mp hu)).1 with h1 | h1 <;>
    rcases Finset.mem_insert.mp (Finset.mem_product.mp (Finset.mem_coe.mp hv)).1 with h2 | h2
    · exact Or.inl (h1.trans h2.symm)
    · rw [Finset.mem_singleton] at h2; exact Or.inr (h1 ▸ h2 ▸ hadj)
    · rw [Finset.mem_singleton] at h1; exact Or.inr (h1 ▸ h2 ▸ hadj.symm)
    · rw [Finset.mem_singleton] at h1 h2; exact Or.inl (h1.trans h2.symm)
  have hK_card : #K = 2 * k := by
    rw [Finset.card_product, Finset.card_pair ((cycleGraph 5).ne_of_adj hadj),
      Finset.card_univ, Fintype.card_fin]
  have hsub : ∀ x ∈ K, x ∈ (S : Set (Fin 5 × Fin k))ᶜ := fun x hx hxS ↦ by
    have hmem : x.1 ∈ S.image Prod.fst := Finset.mem_image_of_mem _ (Finset.mem_coe.mp hxS)
    rcases Finset.mem_insert.mp (Finset.mem_product.mp hx).1 with h1 | h1
    · exact ha (h1 ▸ hmem)
    · exact hb (Finset.mem_singleton.mp h1 ▸ hmem)
  let K' : Finset ((S : Set (Fin 5 × Fin k))ᶜ : Set (Fin 5 × Fin k)) :=
    K.subtype (· ∈ (S : Set (Fin 5 × Fin k))ᶜ)
  have hmap : K'.map (.subtype _) = K := Finset.ext fun x ↦ by
    simp only [K', Finset.subtype_map, Finset.mem_filter]
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, hsub x hx⟩⟩
  have hK'_cl : ((cycleFiveBlowup k).induce (S : Set (Fin 5 × Fin k))ᶜ).IsNClique (2 * k) K' :=
    ((cycleFiveBlowup k).isNClique_induce_iff _ K' (2 * k)).mpr (hmap ▸ ⟨hK_cl, hK_card⟩)
  exact hK'_cl.2 ▸ hK'_cl.1.card_le_cliqueNum

/-- The clique number of `cycleFiveBlowup k` is `2 * k`. -/
theorem cliqueNum_cycleFiveBlowup (k : ℕ) : (cycleFiveBlowup k).cliqueNum = 2 * k := by
  refine le_antisymm ?_ ?_
  · obtain ⟨Q, hQ⟩ := (cycleFiveBlowup k).exists_isNClique_cliqueNum
    have hJ : #(Q.image Prod.fst) ≤ 2 :=
      (isClique_fst_image_of_cycleFiveBlowup hQ.1).card_le_cliqueNum.trans_eq
        cliqueNum_cycleGraph_five
    have hsub : Q ⊆ (Q.image Prod.fst) ×ˢ Finset.univ := fun u hu ↦
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hu, Finset.mem_univ _⟩
    calc (cycleFiveBlowup k).cliqueNum = #Q := hQ.2.symm
      _ ≤ #((Q.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin k))) := Finset.card_le_card hsub
      _ = #(Q.image Prod.fst) * k := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      _ ≤ 2 * k := Nat.mul_le_mul_right k hJ
  · exact (two_mul_le_cliqueNum_induce_compl_of_adj_notMem (k := k) (S := ∅)
      (by decide : (cycleGraph 5).Adj 0 1) (by simp) (by simp)).trans
      ((cycleFiveBlowup k).cliqueNum_induce_le _)

/-- For `1 ≤ k`, every vertex of `cycleFiveBlowup k` has degree `3 * k - 1`. -/
theorem isRegularOfDegree_cycleFiveBlowup {k : ℕ} (hk : 1 ≤ k) :
    (cycleFiveBlowup k).IsRegularOfDegree (3 * k - 1) := by
  rintro ⟨i, j⟩
  rw [← card_neighborFinset_eq_degree]
  let A : Finset (Fin 5 × Fin k) := ({i} : Finset (Fin 5)) ×ˢ (Finset.univ.erase j)
  let B : Finset (Fin 5 × Fin k) := ((cycleGraph 5).neighborFinset i) ×ˢ Finset.univ
  have heq : (cycleFiveBlowup k).neighborFinset (i, j) = A ∪ B := by
    ext ⟨i', j'⟩
    simp only [mem_neighborFinset, cycleFiveBlowup_adj, ne_eq, Prod.mk.injEq, not_and,
      A, B, Finset.mem_union, Finset.mem_product, Finset.mem_singleton, Finset.mem_erase,
      Finset.mem_univ, and_true]
    by_cases hij : i = i'
    · subst hij; simp [ne_comm]
    · simp [hij, Ne.symm hij]
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun ⟨i', _⟩ ha hb ↦
    (cycleGraph 5).loopless.irrefl i <|
      Finset.mem_singleton.mp (Finset.mem_product.mp ha).1 ▸
        (mem_neighborFinset (cycleGraph 5) i i').mp (Finset.mem_product.mp hb).1
  have hdeg5 : #((cycleGraph 5).neighborFinset i) = 2 := by
    rw [card_neighborFinset_eq_degree]; exact cycleGraph_degree_three_le (n := 2) (v := i)
  rw [heq, Finset.card_union_of_disjoint hdisj]
  simp only [A, B, Finset.card_product, Finset.card_singleton, one_mul,
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin, hdeg5]
  omega

/-- For `1 ≤ k`, the maximum degree of `cycleFiveBlowup k` is `3 * k - 1`. -/
theorem maxDegree_cycleFiveBlowup {k : ℕ} (hk : 1 ≤ k) :
    (cycleFiveBlowup k).maxDegree = 3 * k - 1 := by
  have : Nonempty (Fin 5 × Fin k) := ⟨(0, ⟨0, hk⟩)⟩
  exact (isRegularOfDegree_cycleFiveBlowup hk).maxDegree_eq

/-- Real-ceiling identity `⌈(5 * (k : ℝ)) / 2⌉₊ = (5 * k + 1) / 2` for every natural number `k`. -/
theorem ceil_five_mul_div_two (k : ℕ) : ⌈(5 * (k : ℝ)) / 2⌉₊ = (5 * k + 1) / 2 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [Nat.ceil_eq_iff (by omega)]
    set n := (5 * k + 1) / 2
    have h1 : (2 * ((n - 1 : ℕ) : ℝ)) < 5 * (k : ℝ) := by
      exact_mod_cast (by omega : 2 * (n - 1) < 5 * k)
    have h2 : 5 * (k : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast (by omega : 5 * k ≤ 2 * n)
    constructor <;> linarith

private def c5BaseColor : Fin 5 → Fin 2 → Fin 5
  | 0, 0 | 2, 0 => 0
  | 1, 0 | 3, 0 => 1
  | 4, 0 | 2, 1 => 2
  | 0, 1 | 3, 1 => 3
  | 1, 1 | 4, 1 => 4

private lemma c5BaseColor_valid :
    ∀ u v : Fin 5 × Fin 2, u ≠ v → (u.1 = v.1 ∨ (cycleGraph 5).Adj u.1 v.1) →
      c5BaseColor u.1 u.2 ≠ c5BaseColor v.1 v.2 := by decide

private lemma c5BaseColor_zero_le : ∀ i : Fin 5, (c5BaseColor i 0).val ≤ 2 := by decide

private lemma c5BaseColor_zero_eq_two_iff :
    ∀ i : Fin 5, (c5BaseColor i 0).val = 2 ↔ i = 4 := by decide

private lemma c5BaseColor_eq_four_iff :
    ∀ (i : Fin 5) (r : Fin 2), (c5BaseColor i r).val = 4 ↔ r = 1 ∧ (i = 1 ∨ i = 4) := by decide

private def c5BlowupColorNat (i : Fin 5) (y : ℕ) : ℕ :=
  5 * (y / 2) + (c5BaseColor i ⟨y % 2, Nat.mod_lt y Nat.zero_lt_two⟩).val

private lemma c5BlowupColorNat_ne_of_adj {k : ℕ} {u v : Fin 5 × Fin k}
    (hadj : (cycleFiveBlowup k).Adj u v) :
    c5BlowupColorNat u.1 u.2.val ≠ c5BlowupColorNat v.1 v.2.val := by
  intro heq
  set b₁ := c5BaseColor u.1 ⟨u.2.val % 2, Nat.mod_lt _ Nat.zero_lt_two⟩
  set b₂ := c5BaseColor v.1 ⟨v.2.val % 2, Nat.mod_lt _ Nat.zero_lt_two⟩
  have hb₁ : b₁.val < 5 := b₁.isLt; have hb₂ : b₂.val < 5 := b₂.isLt
  have hsum : 5 * (u.2.val / 2) + b₁.val = 5 * (v.2.val / 2) + b₂.val := heq
  have hq : u.2.val / 2 = v.2.val / 2 := by omega
  have hb : b₁ = b₂ := Fin.ext (by omega)
  have hne_mod : (u.1, (⟨u.2.val % 2, Nat.mod_lt _ Nat.zero_lt_two⟩ : Fin 2)) ≠
      (v.1, ⟨v.2.val % 2, Nat.mod_lt _ Nat.zero_lt_two⟩) := fun hmod ↦ by
    have hr : u.2.val % 2 = v.2.val % 2 := congrArg Fin.val (Prod.mk.inj hmod).2
    exact hadj.1 (Prod.ext (Prod.mk.inj hmod).1 (Fin.ext (by omega)))
  exact c5BaseColor_valid _ _ hne_mod hadj.2 hb

private lemma c5BlowupColorNat_lt {k : ℕ} (u : Fin 5 × Fin k) :
    c5BlowupColorNat u.1 u.2.val < (5 * k + 1) / 2 := by
  dsimp only [c5BlowupColorNat]
  have hj : u.2.val < k := u.2.isLt
  rcases Nat.mod_two_eq_zero_or_one u.2.val with h0 | h1
  · rw [show (⟨u.2.val % 2, Nat.mod_lt _ Nat.zero_lt_two⟩ : Fin 2) = 0 from Fin.ext h0]
    have := c5BaseColor_zero_le u.1; omega
  · have := (c5BaseColor u.1 ⟨u.2.val % 2, Nat.mod_lt _ Nat.zero_lt_two⟩).isLt; omega

private lemma isIndepSet_card_le_two_cycleFiveBlowup {k : ℕ} {I : Finset (Fin 5 × Fin k)}
    (hI : (cycleFiveBlowup k).IsIndepSet (I : Set (Fin 5 × Fin k))) : #I ≤ 2 := by
  have hinj : Set.InjOn Prod.fst (I : Set (Fin 5 × Fin k)) := fun u hu v hv hf ↦ by
    by_contra huv; exact hI hu hv huv ⟨huv, Or.inl hf⟩
  rw [← Finset.card_image_of_injOn hinj]
  exact c5_indep_card_le_two _ (isIndepSet_fst_image_of_cycleFiveBlowup hI)

private lemma card_compl_le_two_mul_of_colorable_cycleFiveBlowup {k c : ℕ}
    {S : Finset (Fin 5 × Fin k)}
    (hcol : ((cycleFiveBlowup k).induce (S : Set (Fin 5 × Fin k))ᶜ).Colorable c) :
    5 * k - #S ≤ 2 * c := by
  obtain ⟨C⟩ := hcol
  set W := ((S : Set (Fin 5 × Fin k))ᶜ : Set (Fin 5 × Fin k))
  have hpart : Fintype.card W = ∑ col : Fin c, #(Finset.univ.filter fun u : W ↦ C u = col) := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := C) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  have hcl : ∀ col : Fin c, #(Finset.univ.filter fun u : W ↦ C u = col) ≤ 2 := fun col ↦ by
    let F : Finset W := Finset.univ.filter fun u : W ↦ C u = col
    have hI : (cycleFiveBlowup k).IsIndepSet ((F.map (.subtype _) : Finset _) : Set _) := by
      intro x hx y hy _ hadj
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
      exact C.valid hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
    simpa using isIndepSet_card_le_two_cycleFiveBlowup hI
  have hW_le : Fintype.card W ≤ 2 * c :=
    hpart.trans_le ((Finset.sum_le_sum fun col _ ↦ hcl col).trans_eq (by simp [Nat.mul_comm]))
  have hW_card : Fintype.card W = 5 * k - #S := by
    rw [← Set.toFinset_card, Set.toFinset_compl, Finset.toFinset_coe, Finset.card_compl,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  omega

/-- The chromatic number of `cycleFiveBlowup k` is `⌈(5 * (k : ℝ)) / 2⌉₊`. -/
theorem chromaticNumber_cycleFiveBlowup (k : ℕ) :
    (cycleFiveBlowup k).chromaticNumber = (⌈(5 * (k : ℝ)) / 2⌉₊ : ℕ) := by
  rw [ceil_five_mul_div_two]
  set c := (5 * k + 1) / 2
  have hcol : (cycleFiveBlowup k).Colorable c :=
    ⟨Coloring.mk (fun u ↦ ⟨c5BlowupColorNat u.1 u.2.val, c5BlowupColorNat_lt u⟩)
      fun hadj heq ↦ c5BlowupColorNat_ne_of_adj hadj (congrArg Fin.val heq)⟩
  refine le_antisymm hcol.chromaticNumber_le ?_
  rcases eq_or_ne c 0 with hc0 | hc0
  · simp [hc0]
  · by_contra! hlt
    have hlt' : (cycleFiveBlowup k).chromaticNumber < ((c - 1) + 1 : ℕ) := by
      rwa [Nat.sub_add_cancel (by omega)]
    obtain ⟨C₀⟩ := chromaticNumber_le_iff_colorable.mp (Order.le_of_lt_add_one hlt')
    have hcard := card_compl_le_two_mul_of_colorable_cycleFiveBlowup (S := ∅)
      ⟨Coloring.mk (fun u ↦ C₀ u.1) fun hadj ↦ C₀.valid hadj⟩
    simp only [Finset.card_empty, Nat.sub_zero] at hcard
    omega

/-- The independent clique vertex stability of `cycleFiveBlowup k` is `⊤` (no independent vertex
set intersects every maximum clique of `cycleFiveBlowup k`). -/
theorem indepCliqueVertexStability_cycleFiveBlowup (k : ℕ) :
    (cycleFiveBlowup k).indepCliqueVertexStability = ⊤ := by
  rw [indepCliqueVertexStability_eq_top_iff]
  intro S hS
  obtain ⟨a, b, hadj, ha, hb⟩ :=
    c5_exists_adj_disjoint_of_isIndepSet _ (isIndepSet_fst_image_of_cycleFiveBlowup hS)
  rw [cliqueNum_cycleFiveBlowup]
  exact two_mul_le_cliqueNum_induce_compl_of_adj_notMem hadj ha hb

/-- For `1 ≤ k`, the clique vertex stability of `cycleFiveBlowup k` is `3`. -/
theorem cliqueVertexStability_cycleFiveBlowup {k : ℕ} (hk : 1 ≤ k) :
    (cycleFiveBlowup k).cliqueVertexStability = 3 := by
  rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, cliqueVertexStability_eq_natCast_iff]
  let j₀ : Fin k := ⟨0, hk⟩
  let S₀ : Finset (Fin 5 × Fin k) := {(0, j₀), (2, j₀), (4, j₀)}
  have hS₀_card : #S₀ = 3 := by
    simp only [S₀]
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.card_singleton]
  refine ⟨⟨S₀, ?_, hS₀_card⟩, fun S hlt ↦ ?_⟩
  · rw [cliqueNum_cycleFiveBlowup]
    obtain ⟨Q', hQ'⟩ := ((cycleFiveBlowup k).induce (S₀ : Set _)ᶜ).exists_isNClique_cliqueNum
    set m := ((cycleFiveBlowup k).induce (S₀ : Set _)ᶜ).cliqueNum
    obtain ⟨hQ_cl, hQ_card⟩ :=
      ((cycleFiveBlowup k).isNClique_induce_iff (S₀ : Set _)ᶜ Q' m).mp hQ'
    set Q : Finset (Fin 5 × Fin k) := Q'.map (.subtype _)
    have hQ_disj : ∀ x ∈ Q, x ∉ S₀ := fun x hx hxS ↦ by
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx; exact y.2 (Finset.mem_coe.mpr hxS)
    set J := Q.image Prod.fst
    have hJ_cl : (cycleGraph 5).IsClique (J : Set (Fin 5)) :=
      isClique_fst_image_of_cycleFiveBlowup hQ_cl
    have hJ_le : #J ≤ 2 := hJ_cl.card_le_cliqueNum.trans_eq cliqueNum_cycleGraph_five
    have hpart : #Q = ∑ i ∈ J, #(Q.filter fun u ↦ u.1 = i) :=
      Finset.card_eq_sum_card_image Prod.fst Q
    have hinj_fib : ∀ i : Fin 5,
        Set.InjOn Prod.snd ((Q.filter fun u ↦ u.1 = i) : Set (Fin 5 × Fin k)) :=
      fun i u hu v hv hs ↦ Prod.ext
        ((Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2.trans
          (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2.symm) hs
    have hfib_le : ∀ i : Fin 5, #(Q.filter fun u ↦ u.1 = i) ≤ k := fun i ↦ by
      rw [← Finset.card_image_of_injOn (hinj_fib i)]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
    have hfib_cov : ∀ i ∈ ({0, 2, 4} : Finset (Fin 5)),
        #(Q.filter fun u ↦ u.1 = i) ≤ k - 1 := fun i hi ↦ by
      have hiS₀ : (i, j₀) ∈ S₀ := by
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · simp [S₀]
        · rcases Finset.mem_insert.mp hi' with rfl | hi''
          · simp [S₀]
          · rw [Finset.mem_singleton.mp hi'']; simp [S₀]
      have hsub : (Q.filter fun u ↦ u.1 = i).image Prod.snd ⊆ Finset.univ.erase j₀ := by
        intro j hj
        obtain ⟨⟨i', j'⟩, hu, rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨huQ, rfl⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_erase.mpr ⟨fun heq ↦ by subst heq; exact hQ_disj _ huQ hiS₀,
          Finset.mem_univ _⟩
      rw [← Finset.card_image_of_injOn (hinj_fib i)]
      exact (Finset.card_le_card hsub).trans_eq <| by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
    rw [← hQ_card]
    rcases (by omega : #J = 0 ∨ #J = 1 ∨ #J = 2) with hJc | hJc | hJc
    · rw [Finset.card_eq_zero.mp hJc, Finset.sum_empty] at hpart; omega
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hJc
      rw [hi, Finset.sum_singleton] at hpart; have := hfib_le i; omega
    · obtain ⟨a, b, hab, hJ_eq⟩ := Finset.card_eq_two.mp hJc
      have hadj : (cycleGraph 5).Adj a b :=
        hJ_cl (hJ_eq ▸ Finset.mem_coe.mpr (Finset.mem_insert_self a {b}))
          (hJ_eq ▸ Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))) hab
      rw [hJ_eq, Finset.sum_pair hab] at hpart
      rcases c5_adj_mem_cover a b hadj with ha | hb
      · have := hfib_cov a ha; have := hfib_le b; omega
      · have := hfib_le a; have := hfib_cov b hb; omega
  · by_contra! hcard
    obtain ⟨a, b, hadj, ha, hb⟩ :=
      c5_exists_adj_disjoint_of_card_lt_three _ (Finset.card_image_le.trans_lt hcard)
    have hge := two_mul_le_cliqueNum_induce_compl_of_adj_notMem hadj ha hb
    rw [cliqueNum_cycleFiveBlowup] at hlt; omega

private lemma two_le_chromaticVertexStability_cycleFiveBlowup_two_mul {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℕ∞) ≤ (cycleFiveBlowup (2 * m)).chromaticVertexStability := by
  have hchi' : (cycleFiveBlowup (2 * m)).chromaticNumber = (5 * m : ℕ) := by
    rw [chromaticNumber_cycleFiveBlowup, ceil_five_mul_div_two]; congr 1; omega
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, natCast_le_chromaticVertexStability_iff]
  intro S hlt
  rw [chromaticNumber_induce_compl_lt_iff_colorable hchi' (by omega)] at hlt
  have hcard := card_compl_le_two_mul_of_colorable_cycleFiveBlowup hlt
  omega

/-- For `1 ≤ k`, the independent chromatic vertex stability of `cycleFiveBlowup k` is `1` if `k`
is odd and `2` if `k` is even. -/
theorem indepChromaticVertexStability_cycleFiveBlowup {k : ℕ} (hk : 1 ≤ k) :
    (cycleFiveBlowup k).indepChromaticVertexStability = if Odd k then 1 else 2 := by
  have hchi : (cycleFiveBlowup k).chromaticNumber = ((5 * k + 1) / 2 : ℕ) := by
    rw [chromaticNumber_cycleFiveBlowup, ceil_five_mul_div_two]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | hodd
  · have hnot : ¬ Odd (m + m) := by rintro ⟨t, ht⟩; omega
    simp only [hnot, ↓reduceIte]
    have hm : 1 ≤ m := by omega
    rw [show m + m = 2 * m by ring] at hchi ⊢
    have hchi' : (cycleFiveBlowup (2 * m)).chromaticNumber = (5 * m : ℕ) := by
      rw [hchi]; congr 1; omega
    refine le_antisymm ?_
      ((two_le_chromaticVertexStability_cycleFiveBlowup_two_mul hm).trans
        (cycleFiveBlowup (2 * m)).chromaticVertexStability_le_indepChromaticVertexStability)
    let j₁ : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
    let S₀ : Finset (Fin 5 × Fin (2 * m)) := {(1, j₁), (4, j₁)}
    have hS₀_ind : (cycleFiveBlowup (2 * m)).IsIndepSet (S₀ : Set _) := by
      have h14 : ¬ ((1 : Fin 5) = 4 ∨ (cycleGraph 5).Adj 1 4) := by decide
      intro u hu v hv huv hadj
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu) with rfl | hu' <;>
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hv) with rfl | hv'
      · exact huv rfl
      · rw [Finset.mem_singleton] at hv'; subst hv'; exact h14 hadj.2
      · rw [Finset.mem_singleton] at hu'; subst hu'
        exact h14 (hadj.2.imp Eq.symm SimpleGraph.Adj.symm)
      · rw [Finset.mem_singleton] at hu' hv'; exact huv (hu'.trans hv'.symm)
    have hlt : ((cycleFiveBlowup (2 * m)).induce (S₀ : Set _)ᶜ).chromaticNumber <
        (cycleFiveBlowup (2 * m)).chromaticNumber := by
      rw [chromaticNumber_induce_compl_lt_iff_colorable hchi' (by omega)]
      refine ⟨Coloring.mk (fun u ↦ ⟨c5BlowupColorNat u.1.1 u.1.2.val, ?_⟩)
        fun hadj heq ↦ c5BlowupColorNat_ne_of_adj hadj (congrArg Fin.val heq)⟩
      have hlt_all := c5BlowupColorNat_lt u.1
      have hne_top : c5BlowupColorNat u.1.1 u.1.2.val ≠ 5 * m - 1 := fun heq ↦ by
        dsimp only [c5BlowupColorNat] at heq
        set r : Fin 2 := ⟨u.1.2.val % 2, Nat.mod_lt _ Nat.zero_lt_two⟩
        have hb_lt : (c5BaseColor u.1.1 r).val < 5 := (c5BaseColor u.1.1 r).isLt
        obtain ⟨hr1, hi14⟩ := (c5BaseColor_eq_four_iff u.1.1 r).mp (by omega)
        have hr_val : u.1.2.val % 2 = 1 := congrArg Fin.val hr1
        have hj_eq : u.1.2 = j₁ := Fin.ext (by dsimp [j₁]; omega)
        have hu_mem : u.1 ∈ S₀ := by
          rcases hi14 with hi1 | hi4 <;>
            { rw [show u.1 = (_, j₁) from Prod.ext ‹_› hj_eq]; simp [S₀] }
        exact u.2 (Finset.mem_coe.mpr hu_mem)
      omega
    exact ((cycleFiveBlowup (2 * m)).indepChromaticVertexStability_le_card_of_lt hS₀_ind
      hlt).trans_eq (by simp [S₀])
  · simp only [hodd, ↓reduceIte, indepChromaticVertexStability_eq_one_iff]
    obtain ⟨m, rfl⟩ := hodd
    have hchi' : (cycleFiveBlowup (2 * m + 1)).chromaticNumber = (5 * m + 3 : ℕ) := by
      rw [hchi]; congr 1; omega
    refine ⟨(4, ⟨2 * m, by omega⟩),
      (chromaticNumber_induce_compl_lt_iff_colorable hchi' (by omega)).mpr ?_⟩
    refine ⟨Coloring.mk (fun u ↦ ⟨c5BlowupColorNat u.1.1 u.1.2.val, ?_⟩)
      fun hadj heq ↦ c5BlowupColorNat_ne_of_adj hadj (congrArg Fin.val heq)⟩
    have hlt_all := c5BlowupColorNat_lt u.1
    have hne_top : c5BlowupColorNat u.1.1 u.1.2.val ≠ 5 * m + 2 := fun heq ↦ by
      dsimp only [c5BlowupColorNat] at heq
      set r : Fin 2 := ⟨u.1.2.val % 2, Nat.mod_lt _ Nat.zero_lt_two⟩
      have hb_lt : (c5BaseColor u.1.1 r).val < 5 := (c5BaseColor u.1.1 r).isLt
      have hj_lt : u.1.2.val < 2 * m + 1 := u.1.2.isLt
      have hj_eq : u.1.2.val = 2 * m := by omega
      have hr0 : r = 0 := Fin.ext (by simp [r, hj_eq])
      have hb_eq : (c5BaseColor u.1.1 0).val = 2 :=
        hr0 ▸ (by omega : (c5BaseColor u.1.1 r).val = 2)
      exact u.2 (Prod.ext ((c5BaseColor_zero_eq_two_iff u.1.1).mp hb_eq) (Fin.ext hj_eq))
    omega

/-- For `1 ≤ k`, the chromatic vertex stability of `cycleFiveBlowup k` equals its independent
chromatic vertex stability: `1` if `k` is odd and `2` if `k` is even. -/
theorem chromaticVertexStability_cycleFiveBlowup {k : ℕ} (hk : 1 ≤ k) :
    (cycleFiveBlowup k).chromaticVertexStability = if Odd k then 1 else 2 := by
  refine le_antisymm
    ((cycleFiveBlowup k).chromaticVertexStability_le_indepChromaticVertexStability.trans_eq
      (indepChromaticVertexStability_cycleFiveBlowup hk)) ?_
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | hodd
  · have hnot : ¬ Odd (m + m) := by rintro ⟨t, ht⟩; omega
    simp only [hnot, ↓reduceIte]
    rw [show m + m = 2 * m by ring]
    exact two_le_chromaticVertexStability_cycleFiveBlowup_two_mul (by omega)
  · simp only [hodd, ↓reduceIte]
    exact (cycleFiveBlowup k).one_le_chromaticVertexStability

/-- Sharpness summary for King's clique-hitting theorem on the `C₅` clique blow-up family: for
every `1 ≤ k`, `cycleFiveBlowup k` lies on the exact threshold
`2 * (maxDegree + 1) = 3 * cliqueNum`, with `cliqueVertexStability = 3`,
`indepCliqueVertexStability = ⊤`, and `chromaticVertexStability = indepChromaticVertexStability`. -/
theorem king_sharp_cycleFiveBlowup {k : ℕ} (hk : 1 ≤ k) :
    2 * ((cycleFiveBlowup k).maxDegree + 1) = 3 * (cycleFiveBlowup k).cliqueNum ∧
      (cycleFiveBlowup k).cliqueVertexStability = 3 ∧
      (cycleFiveBlowup k).indepCliqueVertexStability = ⊤ ∧
      (cycleFiveBlowup k).chromaticVertexStability =
        (cycleFiveBlowup k).indepChromaticVertexStability := by
  rw [maxDegree_cycleFiveBlowup hk, cliqueNum_cycleFiveBlowup,
    cliqueVertexStability_cycleFiveBlowup hk, indepCliqueVertexStability_cycleFiveBlowup,
    chromaticVertexStability_cycleFiveBlowup hk, indepChromaticVertexStability_cycleFiveBlowup hk]
  exact ⟨by omega, rfl, rfl, rfl⟩

end CycleFiveBlowup

end Papers.arxiv_2203_13833
