module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simona Boyadzhiyska, Dennis Clemens,
   Pranshu Gupta, Jonathan Rollin, "Ramsey Equivalence for Asymmetric Pairs of Graphs",
   arXiv:2206.03898, https://arxiv.org/abs/2206.03898, DOI: https://doi.org/10.1137/23m1558239.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03898.Defs

import PaperLib.Combinatorics.GirthRamseyTheory.ForestRamsey
import PaperLib.Combinatorics.ExtremalGraphTheory.WeakSaturation.EndStar

/-!
# Greedy Tree Embeddings and Well-Behaved Tree Determiners

Formalization of greedy tree embedding under minimum degree and the construction of well-behaved
tree determiners (Section 4, Proposition `prop:treeDeterminer`) in Boyadzhiyska, Clemens, Gupta,
and Rollin, *Ramsey equivalence for asymmetric pairs of graphs* (`arXiv:2206.03898`,
DOI `10.1137/23m1558239`, CC BY 4.0):

## Main declarations

- `Papers.«arxiv-2206.03898».greedy_tree_embedding_of_minDegree`,
  `Papers.«arxiv-2206.03898».greedy_tree_isContained_of_minDegree`: greedy embedding of any
  finite `n`-vertex tree into any finite graph of minimum degree at least `n - 1`.
- `Papers.«arxiv-2206.03898».exists_wellBehaved_tree_determiner`: construction of a finite
  well-behaved `(T, K_t, uv)`-determiner whose closed edge neighborhood `N[u] ∪ N[v]` induces
  `K_t`, for every integer `t ≥ 3` and every finite tree `T` with `|V(T)| ≥ 3`.

## Source correspondence

- `paper.tex:829-832` (`\label{prop:treeDeterminer}`): `exists_wellBehaved_tree_determiner`.

-/

public section

namespace Papers.arxiv_2206_03898

open SimpleGraph

private lemma fin2_ne_zero {x : Fin 2} (h : x ≠ 0) : x = 1 := by fin_cases x <;> simp_all

private lemma labelGraph_adj_iff_get {V K : Type*} {G : SimpleGraph V} {C : G.EdgeLabeling K}
    {k : K} {x y : V} : (C.labelGraph k).Adj x y ↔ ∃ H : G.Adj x y, C.get x y H = k :=
  EdgeLabeling.labelGraph_adj x y

private lemma exists_top_isContained_of_pred_and_adj {V : Type*} {G : SimpleGraph V} {t : ℕ}
    (ht : 1 ≤ t) (f : Fin (t - 1) → V) (hf_inj : Function.Injective f)
    (hf_adj : ∀ {a b : Fin (t - 1)}, a ≠ b → G.Adj (f a) (f b))
    (z : V) (hz : ∀ k : Fin (t - 1), G.Adj (f k) z) : (⊤ : SimpleGraph (Fin t)) ⊑ G := by
  let K : Fin t → V := fun m ↦ if hm : m.1 < t - 1 then f ⟨m.1, hm⟩ else z
  have hK_inj : Function.Injective K := fun m₁ m₂ hm ↦ by
    by_cases h₁ : m₁.1 < t - 1 <;> by_cases h₂ : m₂.1 < t - 1
    · simp only [K, h₁, h₂, ↓reduceDIte] at hm
      exact Fin.ext (congrArg (@Fin.val (t - 1)) (hf_inj hm))
    · simp only [K, h₁, h₂, ↓reduceDIte] at hm; exact absurd hm (hz _).ne
    · simp only [K, h₁, h₂, ↓reduceDIte] at hm; exact absurd hm.symm (hz _).ne
    · exact Fin.ext (by omega)
  refine ⟨⟨⟨K, fun {m₁ m₂} hmm ↦ ?_⟩, hK_inj⟩⟩
  by_cases h₁ : m₁.1 < t - 1 <;> by_cases h₂ : m₂.1 < t - 1
  · simp only [K, h₁, h₂, ↓reduceDIte]
    exact hf_adj (fun h ↦ hmm (Fin.ext (congrArg (@Fin.val (t - 1)) h)))
  · simp only [K, h₁, h₂, ↓reduceDIte]; exact hz ⟨m₁.1, h₁⟩
  · simp only [K, h₁, h₂, ↓reduceDIte]; exact (hz ⟨m₂.1, h₂⟩).symm
  · exact absurd (Fin.ext (by omega) : m₁ = m₂) hmm

/-! ### Greedy Tree Embedding and Well-Behaved Determiners (`prop:treeDeterminer`) -/

section Determiners

private lemma tree_copy_extend_leaf {W V : Type*} {T : SimpleGraph W} {H : SimpleGraph V}
    {ℓ q : W} (huniq : ∀ a, T.Adj ℓ a → a = q) (hqℓ : q ≠ ℓ)
    (f' : (T.induce ({ℓ}ᶜ : Set W)).Copy H) {y : V}
    (hy_adj : H.Adj (f' ⟨q, hqℓ⟩) y) (hy_not : ∀ w : ({ℓ}ᶜ : Set W), f' w ≠ y) :
    ∃ f : T.Copy H, f ℓ = y ∧ ∀ (x : W) (hx : x ≠ ℓ), f x = f' ⟨x, hx⟩ := by
  classical
  let f : W → V := fun x ↦ if hx : x = ℓ then y else f' ⟨x, hx⟩
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    by_cases ha : a = ℓ <;> by_cases hb : b = ℓ
    · exact ha.trans hb.symm
    · simp only [f, ha, hb, ↓reduceDIte] at hab; exact (hy_not ⟨b, hb⟩ hab.symm).elim
    · simp only [f, ha, hb, ↓reduceDIte] at hab; exact (hy_not ⟨a, ha⟩ hab).elim
    · simp only [f, ha, hb, ↓reduceDIte] at hab; exact congrArg Subtype.val (f'.injective hab)
  refine ⟨⟨⟨f, fun {a b} hab ↦ ?_⟩, hf_inj⟩, by simp [f], fun x hx ↦ by simp [f, hx]⟩
  by_cases ha : a = ℓ
  · subst ha; have hbq := huniq b hab; subst hbq
    simp only [f, ↓reduceDIte, hqℓ]; exact hy_adj.symm
  · by_cases hb : b = ℓ
    · subst hb; have haq := huniq a hab.symm; subst haq
      simp only [f, ↓reduceDIte, hqℓ]; exact hy_adj
    · simp only [f, ha, hb, ↓reduceDIte]
      exact f'.toHom.map_adj (v := ⟨a, ha⟩) (w := ⟨b, hb⟩) hab

private lemma greedy_tree_embedding_aux :
    ∀ (n : ℕ) {W V : Type*} [Finite W] [Fintype V] {T : SimpleGraph W}, T.IsTree →
      (p : W) → {H : SimpleGraph V} → [DecidableRel H.Adj] →
      Nat.card W = n → (∀ z : V, n - 1 ≤ H.degree z) → (z₀ : V) →
      ∃ f : T.Copy H, f p = z₀ := by
  intro n; induction n with
  | zero =>
    intro W _ _ _ T hT _ _ _ hn _ _
    have := hT.connected.nonempty; have hpos : 0 < Nat.card W := Nat.card_pos; omega
  | succ n ih =>
    intro W V _ _ T hT p H _ hn hdeg z₀
    classical
    by_cases hn0 : n = 0
    · subst hn0; have : Subsingleton W := (Nat.card_eq_one_iff_unique.mp hn).1
      exact ⟨⟨⟨fun _ ↦ z₀, fun {a b} hab ↦ absurd (Subsingleton.elim a b) hab.ne⟩,
        fun _ _ _ ↦ Subsingleton.elim _ _⟩, rfl⟩
    · have : Nontrivial W := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      have : Fintype W := Fintype.ofFinite W
      obtain ⟨u, v, huv, hdu, hdv⟩ := hT.exists_ne_and_degree_eq_one
      obtain ⟨ℓ, hℓp, hdeg_ℓ⟩ : ∃ ℓ : W, ℓ ≠ p ∧ T.degree ℓ = 1 := by
        by_cases hup : u = p
        exacts [⟨v, fun h ↦ huv (hup.trans h.symm), hdv⟩, ⟨u, hup, hdu⟩]
      obtain ⟨q, hℓq, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg_ℓ
      have hqℓ : q ≠ ℓ := (T.ne_of_adj hℓq).symm; let W' := ({ℓ}ᶜ : Set W)
      have hW'_card : Nat.card W' = n := by
        rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton, hn]; omega
      obtain ⟨f', hf'p⟩ := ih ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg_ℓ,
        hT.isAcyclic.induce W'⟩ ⟨p, hℓp.symm⟩ hW'_card
        (fun z ↦ (by omega : n - 1 ≤ n) |>.trans (hdeg z)) z₀
      let q' : W' := ⟨q, hqℓ⟩; let used : Finset V := (Finset.univ.erase q').image f'
      have hused_card : used.card < (H.neighborFinset (f' q')).card := by
        have hF : Fintype.card W' = n := by rw [← Nat.card_eq_fintype_card, hW'_card]
        have h1 : used.card ≤ (Finset.univ.erase q').card := Finset.card_image_le
        have h2 : (Finset.univ.erase q').card = n - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hF]
        have h3 : n ≤ (H.neighborFinset (f' q')).card := by
          rw [card_neighborFinset_eq_degree]; exact hdeg (f' q')
        omega
      obtain ⟨y, hyN, hy_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_card
      have hy_adj : H.Adj (f' q') y := (mem_neighborFinset _ _ _).mp hyN
      have hy_not_range : ∀ w : W', f' w ≠ y := fun w hwy ↦ by
        by_cases hwq : w = q'
        · subst hwq; exact hy_adj.ne hwy
        · exact hy_not (Finset.mem_image.mpr
            ⟨w, Finset.mem_erase.mpr ⟨hwq, Finset.mem_univ _⟩, hwy⟩)
      obtain ⟨f, -, hfp⟩ := tree_copy_extend_leaf huniq hqℓ f' hy_adj hy_not_range
      exact ⟨f, (hfp p hℓp.symm).trans hf'p⟩

/-- **Greedy tree embedding under a minimum-degree bound**. -/
theorem greedy_tree_embedding_of_minDegree {W V : Type*} [Finite W] [Fintype V]
    {T : SimpleGraph W} (hT : T.IsTree) (p : W) {H : SimpleGraph V} [DecidableRel H.Adj]
    (hdeg : ∀ z : V, Nat.card W - 1 ≤ H.degree z) (z₀ : V) : ∃ f : T.Copy H, f p = z₀ :=
  greedy_tree_embedding_aux (Nat.card W) hT p rfl hdeg z₀

/-- Unrooted form of `greedy_tree_embedding_of_minDegree`. -/
theorem greedy_tree_isContained_of_minDegree {W V : Type*} [Finite W] [Fintype V] [Nonempty V]
    {T : SimpleGraph W} (hT : T.IsTree) {H : SimpleGraph V} [DecidableRel H.Adj]
    (hdeg : ∀ z : V, Nat.card W - 1 ≤ H.degree z) : T ⊑ H := by
  obtain ⟨f, _⟩ := greedy_tree_embedding_of_minDegree hT hT.connected.nonempty.some hdeg
    (Classical.arbitrary V)
  exact ⟨f⟩

private abbrev DetV (t m : ℕ) : Type :=
  Fin t ⊕ (Fin (t - 2) × Fin ((m - 1) * (t - 1) - 1))

private def detGraph (t m : ℕ) : SimpleGraph (DetV t m) where
  Adj a b := match a, b with
    | .inl i, .inl j => i ≠ j
    | .inl i, .inr (k, _) => i.1 = k.1 + 2
    | .inr (k, _), .inl j => k.1 + 2 = j.1
    | .inr (k₁, x₁), .inr (k₂, x₂) => k₁ = k₂ ∧ x₁ ≠ x₂
  symm := ⟨fun {a b} h ↦ by
    rcases a with _ | _ <;> rcases b with _ | _
    exacts [h.symm, h.symm, h.symm, ⟨h.1.symm, h.2.symm⟩]⟩
  loopless := ⟨fun a h ↦ by rcases a with _ | _; exacts [h rfl, h.2 rfl]⟩

@[simp] private lemma detGraph_adj_inl_inl {t m : ℕ} {i j : Fin t} :
    (detGraph t m).Adj (.inl i) (.inl j) ↔ i ≠ j := by rfl
@[simp] private lemma detGraph_adj_inl_inr {t m : ℕ} {i : Fin t}
    {p : Fin (t - 2) × Fin ((m - 1) * (t - 1) - 1)} :
    (detGraph t m).Adj (.inl i) (.inr p) ↔ i.1 = p.1.1 + 2 := by rfl
@[simp] private lemma detGraph_adj_inr_inl {t m : ℕ}
    {p : Fin (t - 2) × Fin ((m - 1) * (t - 1) - 1)} {j : Fin t} :
    (detGraph t m).Adj (.inr p) (.inl j) ↔ p.1.1 + 2 = j.1 := by rfl
@[simp] private lemma detGraph_adj_inr_inr {t m : ℕ}
    {p q : Fin (t - 2) × Fin ((m - 1) * (t - 1) - 1)} :
    (detGraph t m).Adj (.inr p) (.inr q) ↔ p.1 = q.1 ∧ p.2 ≠ q.2 := by rfl

private def detBlockOf {t m : ℕ} (ht : 3 ≤ t) (hm : 3 ≤ m)
    (x : Fin ((m - 1) * (t - 1) - 1)) : Fin (t - 1) :=
  ⟨(x.1 + 1) / (m - 1), by
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < m - 1)]
    have hpos : 1 ≤ (m - 1) * (t - 1) := Nat.mul_pos (by omega) (by omega)
    have hlt : x.1 + 1 < (m - 1) * (t - 1) := by have := x.isLt; omega
    exact hlt.trans_eq (Nat.mul_comm _ _)⟩

private def detCwbVal {t m : ℕ} (ht : 3 ≤ t) (hm : 3 ≤ m) : DetV t m → DetV t m → Fin 2
  | .inl i, .inl j => if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) then 0 else 1
  | .inl _, .inr p => if detBlockOf ht hm p.2 = ⟨0, by omega⟩ then 0 else 1
  | .inr p, .inl _ => if detBlockOf ht hm p.2 = ⟨0, by omega⟩ then 0 else 1
  | .inr p, .inr q => if detBlockOf ht hm p.2 = detBlockOf ht hm q.2 then 0 else 1

private def detCwb {t m : ℕ} (ht : 3 ≤ t) (hm : 3 ≤ m) :
    (detGraph t m).EdgeLabeling (Fin 2) :=
  EdgeLabeling.mk (fun a b _ ↦ detCwbVal ht hm a b) (fun a b _ ↦ by
    rcases a with i | p <;> rcases b with j | q
    exacts [if_congr (by tauto) rfl rfl, rfl, rfl, if_congr eq_comm rfl rfl])

private lemma detCwb_get_eq {t m : ℕ} (ht : 3 ≤ t) (hm : 3 ≤ m) {a b : DetV t m}
    (h : (detGraph t m).Adj a b) : (detCwb ht hm).get a b h = detCwbVal ht hm a b := by
  unfold detCwb; exact EdgeLabeling.get_mk _ _ _ _ _

private lemma detCwb_no_K {t m : ℕ} (ht : 3 ≤ t) (hm : 3 ≤ m) :
    ¬ (⊤ : SimpleGraph (Fin t)) ⊑ (detCwb ht hm).labelGraph 1 := by
  rintro ⟨g⟩
  let col : DetV t m → Fin (t - 1) := fun z ↦ match z with
    | .inl i => if i.1 < 2 then ⟨0, by omega⟩ else ⟨i.1 - 1, by omega⟩
    | .inr (k, x) => Equiv.swap ⟨0, by omega⟩ ⟨k.1 + 1, by omega⟩ (detBlockOf ht hm x)
  have hcol_adj : ∀ {a b : DetV t m}, ((detCwb ht hm).labelGraph 1).Adj a b → col a ≠ col b := by
    intro a b hab heq; obtain ⟨hadj, hget⟩ := labelGraph_adj_iff_get.mp hab
    rw [detCwb_get_eq] at hget
    rcases a with i | ⟨k₁, x₁⟩ <;> rcases b with j | ⟨k₂, x₂⟩
    · dsimp only [detCwbVal] at hget; rw [ite_eq_right_iff] at hget
      have hne : i ≠ j := detGraph_adj_inl_inl.mp hadj
      dsimp only [col] at heq; by_cases hi : i.1 < 2 <;> by_cases hj : j.1 < 2
      · exact zero_ne_one (hget (by omega))
      · simp only [hi, hj, ↓reduceIte, Fin.ext_iff] at heq; omega
      · simp only [hi, hj, ↓reduceIte, Fin.ext_iff] at heq; omega
      · simp only [hi, hj, ↓reduceIte, Fin.ext_iff] at heq; exact hne (Fin.ext (by omega))
    · rw [detGraph_adj_inl_inr] at hadj; dsimp only at hadj
      dsimp only [detCwbVal] at hget; rw [ite_eq_right_iff] at hget
      have hi2 : ¬ i.1 < 2 := by omega
      have hcol_i : col (.inl i) = ⟨k₂.1 + 1, by omega⟩ := by
        change (if i.1 < 2 then (⟨0, by omega⟩ : Fin (t - 1)) else ⟨i.1 - 1, by omega⟩) = _
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi2]
        exact Fin.ext (by dsimp only; omega)
      have hsw : Equiv.swap (⟨0, by omega⟩ : Fin (t - 1)) ⟨k₂.1 + 1, by omega⟩
          (detBlockOf ht hm x₂) =
          Equiv.swap (⟨0, by omega⟩ : Fin (t - 1)) ⟨k₂.1 + 1, by omega⟩ ⟨0, by omega⟩ := by
        rw [Equiv.swap_apply_left]; exact heq.symm.trans hcol_i
      exact zero_ne_one (hget ((Equiv.swap _ _).injective hsw))
    · rw [detGraph_adj_inr_inl] at hadj; dsimp only at hadj
      dsimp only [detCwbVal] at hget; rw [ite_eq_right_iff] at hget
      have hj2 : ¬ j.1 < 2 := by omega
      have hcol_j : col (.inl j) = ⟨k₁.1 + 1, by omega⟩ := by
        change (if j.1 < 2 then (⟨0, by omega⟩ : Fin (t - 1)) else ⟨j.1 - 1, by omega⟩) = _
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj2]
        exact Fin.ext (by dsimp only; omega)
      have hsw : Equiv.swap (⟨0, by omega⟩ : Fin (t - 1)) ⟨k₁.1 + 1, by omega⟩
          (detBlockOf ht hm x₁) =
          Equiv.swap (⟨0, by omega⟩ : Fin (t - 1)) ⟨k₁.1 + 1, by omega⟩ ⟨0, by omega⟩ := by
        rw [Equiv.swap_apply_left]; exact heq.trans hcol_j
      exact zero_ne_one (hget ((Equiv.swap _ _).injective hsw))
    · obtain ⟨rfl, -⟩ := detGraph_adj_inr_inr.mp hadj; dsimp only [detCwbVal] at hget
      rw [ite_eq_right_iff] at hget; exact zero_ne_one (hget ((Equiv.swap _ _).injective heq))
  have hcard := Fintype.card_le_of_injective (col ∘ g) fun i j hij ↦ by
    by_contra hne; exact hcol_adj (g.toHom.map_adj hne) hij
  simp only [Fintype.card_fin] at hcard; omega

private lemma detCwb_no_T {t : ℕ} (ht : 3 ≤ t) {W : Type*} [Finite W]
    {T : SimpleGraph W} (hT : T.IsTree) (hm : 3 ≤ Nat.card W) :
    ¬ T ⊑ (detCwb ht hm).labelGraph 0 := by
  rintro ⟨f⟩
  let tag : DetV t (Nat.card W) → Option (Fin (t - 2) × Fin (t - 1)) := fun z ↦ match z with
    | .inl i => if i.1 < 2 then none else some (⟨i.1 - 2, by omega⟩, ⟨0, by omega⟩)
    | .inr (k, x) => some (k, detBlockOf ht hm x)
  have htag_adj : ∀ {a b : DetV t (Nat.card W)},
      ((detCwb ht hm).labelGraph 0).Adj a b → tag a = tag b := by
    intro a b hab; obtain ⟨hadj, hget⟩ := labelGraph_adj_iff_get.mp hab
    rw [detCwb_get_eq] at hget
    rcases a with i | ⟨k₁, x₁⟩ <;> rcases b with j | ⟨k₂, x₂⟩
    · dsimp only [detCwbVal] at hget; rw [ite_eq_left_iff] at hget
      by_cases hij : (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0)
      · rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [tag, h1, h2]
      · exact absurd (hget hij) one_ne_zero
    · rw [detGraph_adj_inl_inr] at hadj; dsimp only at hadj
      dsimp only [detCwbVal] at hget; rw [ite_eq_left_iff] at hget
      have hb : detBlockOf ht hm x₂ = ⟨0, by omega⟩ := by
        by_contra h; exact one_ne_zero (hget h)
      have hi : ¬ i.1 < 2 := by omega
      dsimp only [tag]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      exact congrArg some (Prod.ext (Fin.ext (by dsimp only; omega)) hb.symm)
    · rw [detGraph_adj_inr_inl] at hadj; dsimp only at hadj
      dsimp only [detCwbVal] at hget; rw [ite_eq_left_iff] at hget
      have hb : detBlockOf ht hm x₁ = ⟨0, by omega⟩ := by
        by_contra h; exact one_ne_zero (hget h)
      have hj : ¬ j.1 < 2 := by omega
      dsimp only [tag]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      exact congrArg some (Prod.ext (Fin.ext (by dsimp only; omega)) hb)
    · obtain ⟨rfl, -⟩ := detGraph_adj_inr_inr.mp hadj
      dsimp only [detCwbVal] at hget; rw [ite_eq_left_iff] at hget
      have hb : detBlockOf ht hm x₁ = detBlockOf ht hm x₂ := by
        by_contra h; exact one_ne_zero (hget h)
      simp [tag, hb]
  have htag_walk : ∀ {x y : W}, T.Walk x y → tag (f x) = tag (f y) := fun p ↦ by
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (htag_adj (f.toHom.map_adj hadj)).trans ih
  let w₀ : W := hT.connected.nonempty.some
  have hconst : ∀ w : W, tag (f w) = tag (f w₀) := fun w ↦ htag_walk (hT.connected w w₀).some
  have : Fintype W := Fintype.ofFinite W
  cases htag0 : tag (f w₀) with
  | none =>
    let toF2 : DetV t (Nat.card W) → Fin 2 := fun z ↦ match z with
      | .inl i => ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩ | .inr _ => 0
    have hle := Fintype.card_le_of_injective (fun w ↦ toF2 (f w)) fun w₁ w₂ h12 ↦ by
      have hw₁ := (hconst w₁).trans htag0; have hw₂ := (hconst w₂).trans htag0
      apply f.injective
      rcases hf₁ : f w₁ with i₁ | _ <;> rcases hf₂ : f w₂ with i₂ | _
      · rw [hf₁] at hw₁; rw [hf₂] at hw₂; dsimp only [tag] at hw₁ hw₂
        split_ifs at hw₁; split_ifs at hw₂
        have hmod : i₁.1 % 2 = i₂.1 % 2 := by simpa [toF2, hf₁, hf₂, Fin.ext_iff] using h12
        exact congrArg Sum.inl (Fin.ext (by omega))
      exacts [by rw [hf₂] at hw₂; simp [tag] at hw₂,
        by rw [hf₁] at hw₁; simp [tag] at hw₁, by rw [hf₁] at hw₁; simp [tag] at hw₁]
    rw [← Nat.card_eq_fintype_card, Fintype.card_fin] at hle; omega
  | some kb =>
    rcases kb with ⟨k₀, b₀⟩
    let valOf : DetV t (Nat.card W) → ℕ
      | .inl _ => 0
      | .inr (_, x) => x.1 + 1
    let idxOf : W → Fin (Nat.card W - 1) :=
      fun w ↦ ⟨valOf (f w) % (Nat.card W - 1), Nat.mod_lt _ (by omega)⟩
    have hdiv_eq : ∀ z : DetV t (Nat.card W), tag z = some (k₀, b₀) →
        valOf z / (Nat.card W - 1) = b₀.1 := fun z hz ↦ by
      rcases z with i | ⟨k, x⟩
      · dsimp only [tag] at hz; split_ifs at hz
        simp only [Option.some.injEq, Prod.mk.injEq] at hz; simp [valOf, ← hz.2, Nat.zero_div]
      · simp only [tag, Option.some.injEq, Prod.mk.injEq] at hz
        simpa [valOf, detBlockOf] using Fin.ext_iff.mp hz.2
    have hidx_inj : Function.Injective idxOf := fun w₁ w₂ h12 ↦ by
      have ht1 := (hconst w₁).trans htag0; have ht2 := (hconst w₂).trans htag0
      have hv : valOf (f w₁) = valOf (f w₂) := by
        have hd1 := hdiv_eq (f w₁) ht1; have hd2 := hdiv_eq (f w₂) ht2
        have hm12 : valOf (f w₁) % (Nat.card W - 1) = valOf (f w₂) % (Nat.card W - 1) :=
          Fin.ext_iff.mp h12
        rw [← Nat.div_add_mod (valOf (f w₁)) (Nat.card W - 1),
          ← Nat.div_add_mod (valOf (f w₂)) (Nat.card W - 1), hd1, hd2, hm12]
      apply f.injective
      rcases hf₁ : f w₁ with i₁ | ⟨k₁, x₁⟩ <;> rcases hf₂ : f w₂ with i₂ | ⟨k₂, x₂⟩
      · rw [hf₁] at ht1; rw [hf₂] at ht2; dsimp only [tag] at ht1 ht2
        split_ifs at ht1; split_ifs at ht2
        simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at ht1 ht2
        exact congrArg Sum.inl (Fin.ext (by omega))
      · simp [hf₁, hf₂, valOf] at hv
      · simp [hf₁, hf₂, valOf] at hv
      · rw [hf₁] at ht1; rw [hf₂] at ht2
        simp only [tag, Option.some.injEq, Prod.mk.injEq] at ht1 ht2
        simp only [hf₁, hf₂, valOf] at hv
        rw [ht1.1.trans ht2.1.symm, Fin.ext (by omega : x₁.1 = x₂.1)]
    have hle := Fintype.card_le_of_injective idxOf hidx_inj
    rw [← Nat.card_eq_fintype_card, Fintype.card_fin] at hle; omega

private lemma detGraph_determined {t : ℕ} (ht : 3 ≤ t) {W : Type*} [Finite W]
    {T : SimpleGraph W} (hT : T.IsTree) (hm : 3 ≤ Nat.card W)
    (C : (detGraph t (Nat.card W)).EdgeLabeling (Fin 2))
    (hNoT : ¬ T ⊑ C.labelGraph 0) (hNoK : ¬ (⊤ : SimpleGraph (Fin t)) ⊑ C.labelGraph 1) :
    C.get (.inl ⟨0, by omega⟩) (.inl ⟨1, by omega⟩)
      (detGraph_adj_inl_inl.mpr (Fin.ne_of_val_ne Nat.zero_ne_one)) = 0 := by
  classical
  let m := Nat.card W
  let u : DetV t m := .inl ⟨0, by omega⟩; let v : DetV t m := .inl ⟨1, by omega⟩
  have hw_blue : ∀ (k : Fin (t - 2)) (y : DetV t m)
      (hy : (detGraph t m).Adj (.inl ⟨k.1 + 2, by omega⟩) y),
      y = u ∨ y = v ∨ (∃ k' : Fin (t - 2), k' ≠ k ∧ y = .inl ⟨k'.1 + 2, by omega⟩) →
      C.get (.inl ⟨k.1 + 2, by omega⟩) y hy = 1 := by
    intro k y hy hy_out
    let KVert := Option (Fin ((m - 1) * (t - 1) - 1))
    let ι : KVert → DetV t m | none => .inl ⟨k.1 + 2, by omega⟩ | some x => .inr (k, x)
    have hι_inj : Function.Injective ι := fun a b h ↦ by
      rcases a with _ | x₁ <;> rcases b with _ | x₂
      exacts [rfl, absurd h (by simp [ι]), absurd h (by simp [ι]),
        congrArg some (Prod.mk.inj (Sum.inr.inj h)).2]
    let embK : (⊤ : SimpleGraph KVert) ↪g detGraph t m :=
      ⟨⟨ι, hι_inj⟩, fun {a b} ↦ by
        rcases a with _ | x₁ <;> rcases b with _ | x₂
        · simp [ι]
        · simp [ι]
        · simp [ι]
        · simp only [Function.Embedding.coeFn_mk, detGraph_adj_inr_inr, ne_eq, true_and,
            top_adj, ι]
          rw [Option.some.injEq]⟩
    let CK := C.pullback embK.toHom
    have hNoT_K : ¬ T ⊑ CK.labelGraph 0 :=
      fun h ↦ hNoT (h.trans (embK.toCopy.isContained_labelGraph_pullback C 0))
    have hNoK_K : ¬ (⊤ : SimpleGraph (Fin t)) ⊑ CK.labelGraph 1 :=
      fun h ↦ hNoK (h.trans (embK.toCopy.isContained_labelGraph_pullback C 1))
    have hRdeg : ∀ z : KVert, m - 2 ≤ (CK.labelGraph 0).degree z := by
      intro z; by_contra! hlt; let N := (CK.labelGraph 1).neighborFinset z
      have hdisj : Disjoint ((CK.labelGraph 0).neighborFinset z) N :=
        Finset.disjoint_left.mpr fun w h0 h1 ↦ by
          rw [mem_neighborFinset, labelGraph_adj_iff_get] at h0 h1
          exact zero_ne_one (h0.2.symm.trans h1.2)
      have hunion : (CK.labelGraph 0).neighborFinset z ∪ N = Finset.univ.erase z := by
        ext w; simp only [N, Finset.mem_union, mem_neighborFinset, Finset.mem_erase,
          Finset.mem_univ, and_true, labelGraph_adj_iff_get, top_adj]
        refine ⟨fun h ↦ h.elim (fun h ↦ h.1.symm) (fun h ↦ h.1.symm), fun hne ↦ ?_⟩
        by_cases h0 : CK.get z w hne.symm = 0
        exacts [Or.inl ⟨hne.symm, h0⟩, Or.inr ⟨hne.symm, fin2_ne_zero h0⟩]
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ,
        card_neighborFinset_eq_degree] at hsum
      have hKcard : Fintype.card KVert = (m - 1) * (t - 1) := by
        have hpos : 1 ≤ (m - 1) * (t - 1) := Nat.mul_pos (by omega) (by omega)
        simp only [KVert, Fintype.card_option, Fintype.card_fin]; omega
      have hBdeg : (m - 1) * (t - 2) + 1 ≤ N.card := by
        have hmul : (m - 1) * (t - 1) = (m - 1) * (t - 2) + (m - 1) := by
          rw [show t - 1 = (t - 2) + 1 by omega, Nat.mul_add, Nat.mul_one]
        omega
      have hRamN : (⊤ : SimpleGraph (Fin N.card)).IsEdgeRamsey₂
          T (⊤ : SimpleGraph (Fin (t - 1))) := by
        rw [← edgeRamseyNumber₂_le_iff, hT.edgeRamseyNumber₂_completeGraph (by omega)]
        exact hBdeg
      let eN : Fin N.card ≃ N := N.equivFin.symm
      let embN : (⊤ : SimpleGraph (Fin N.card)) ↪g (⊤ : SimpleGraph KVert) :=
        ⟨⟨fun i ↦ (eN i).1, fun _ _ h ↦ eN.injective (Subtype.ext h)⟩, fun {_ _} ↦ by simp⟩
      rcases isEdgeRamsey₂_iff.mp hRamN (CK.pullback embN.toHom) with hT_N | hK_N
      · exact hNoT_K (hT_N.trans (embN.toCopy.isContained_labelGraph_pullback CK 0))
      · obtain ⟨κ⟩ := hK_N
        exact hNoK_K (exists_top_isContained_of_pred_and_adj (by omega) (fun q ↦ (eN (κ q)).1)
          (fun _ _ h ↦ κ.injective (eN.injective (Subtype.ext h)))
          (fun {q₁ q₂} hqq ↦ by
            have h1 := labelGraph_adj_iff_get.mp (κ.toHom.map_adj hqq)
            exact labelGraph_adj_iff_get.mpr ⟨embN.toHom.map_adj h1.1, h1.2⟩)
          z fun q ↦ ((mem_neighborFinset _ _ _).mp (eN (κ q)).2).symm)
    have : Fintype W := Fintype.ofFinite W
    have : Nontrivial W := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨ℓ, -, -, hdeg_ℓ, -⟩ := hT.exists_ne_and_degree_eq_one
    obtain ⟨p, hℓp, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg_ℓ
    let W' := ({ℓ}ᶜ : Set W)
    have hW'_card : Nat.card W' = m - 1 := by
      rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton]
    obtain ⟨fk, hfk⟩ := greedy_tree_embedding_of_minDegree
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg_ℓ, hT.isAcyclic.induce W'⟩
      ⟨p, (T.ne_of_adj hℓp).symm⟩ (fun z ↦ by rw [hW'_card]; exact hRdeg z) none
    by_contra hnot1
    have h0 : C.get (.inl ⟨k.1 + 2, by omega⟩) y hy = 0 := by
      have hlt := (C.get (.inl ⟨k.1 + 2, by omega⟩) y hy).isLt
      have hne := Fin.val_ne_of_ne hnot1; exact Fin.ext (by omega)
    apply hNoT
    have hy_not_K : ∀ z : KVert, ι z ≠ y := fun z hzy ↦ by
      rcases z with _ | x
      · exact hy.ne hzy
      · rcases hy_out with hyu | hyv | ⟨_, _, hyk⟩
        exacts [by rw [hyu] at hzy; simp [ι, u] at hzy,
          by rw [hyv] at hzy; simp [ι, v] at hzy, by rw [hyk] at hzy; simp [ι] at hzy]
    let fkC : (T.induce W').Copy (C.labelGraph 0) :=
      ⟨⟨fun w ↦ ι (fk w), fun {a b} hab ↦ by
        have hs := labelGraph_adj_iff_get.mp (fk.toHom.map_adj hab)
        exact labelGraph_adj_iff_get.mpr ⟨embK.toHom.map_adj hs.1, hs.2⟩⟩,
        fun _ _ h ↦ fk.injective (hι_inj h)⟩
    have hy_adjC : (C.labelGraph 0).Adj (fkC ⟨p, (T.ne_of_adj hℓp).symm⟩) y := by
      change (C.labelGraph 0).Adj (ι (fk ⟨p, _⟩)) y
      rw [hfk]; exact labelGraph_adj_iff_get.mpr ⟨hy, h0⟩
    obtain ⟨fT, -⟩ := tree_copy_extend_leaf huniq (T.ne_of_adj hℓp).symm fkC hy_adjC
      fun w h ↦ hy_not_K (fk w) h
    exact ⟨fT⟩
  by_contra hnot0
  have h1 : C.get u v (detGraph_adj_inl_inl.mpr (Fin.ne_of_val_ne Nat.zero_ne_one)) = 1 :=
    fin2_ne_zero hnot0
  have hge_k : ∀ (k : Fin (t - 2)) (b : Fin t), (⟨k.1 + 2, by omega⟩ : Fin t) ≠ b →
      (C.labelGraph 1).Adj (.inl ⟨k.1 + 2, by omega⟩) (.inl b) := fun k b hkb ↦ by
    refine labelGraph_adj_iff_get.mpr ⟨detGraph_adj_inl_inl.mpr hkb, hw_blue k (.inl b) _ ?_⟩
    by_cases hb0 : b.1 = 0
    · exact Or.inl (congrArg Sum.inl (Fin.ext hb0))
    · by_cases hb1 : b.1 = 1
      · exact Or.inr (Or.inl (congrArg Sum.inl (Fin.ext hb1)))
      · exact Or.inr (Or.inr ⟨⟨b.1 - 2, by omega⟩, fun h ↦ by
          have hk := congrArg Fin.val h; dsimp at hk
          exact hkb (Fin.ext (by dsimp only; omega)),
          congrArg Sum.inl (Fin.ext (by dsimp only; omega))⟩)
  have hge2 : ∀ {a b : Fin t}, a ≠ b → 2 ≤ a.1 →
      (C.labelGraph 1).Adj (.inl a) (.inl b) := fun {a b} hab ha2 ↦ by
    have ha_eq : a = ⟨(⟨a.1 - 2, by omega⟩ : Fin (t - 2)).1 + 2, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [ha_eq]; exact hge_k ⟨a.1 - 2, by omega⟩ b (ha_eq ▸ hab)
  refine hNoK ⟨⟨⟨Sum.inl, fun {i j} hij ↦ ?_⟩, Sum.inl_injective⟩⟩
  by_cases hi2 : 2 ≤ i.1
  · exact hge2 hij hi2
  · by_cases hj2 : 2 ≤ j.1
    · exact (hge2 hij.symm hj2).symm
    · have hne := Fin.val_ne_of_ne hij
      rcases (by omega : (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0)) with
        ⟨hi0, hj1⟩ | ⟨hi1, hj0⟩
      · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, show j = ⟨1, by omega⟩ from Fin.ext hj1]
        exact labelGraph_adj_iff_get.mpr
          ⟨detGraph_adj_inl_inl.mpr (Fin.ne_of_val_ne Nat.zero_ne_one), h1⟩
      · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1, show j = ⟨0, by omega⟩ from Fin.ext hj0]
        exact (labelGraph_adj_iff_get.mpr
          ⟨detGraph_adj_inl_inl.mpr (Fin.ne_of_val_ne Nat.zero_ne_one), h1⟩).symm

/-- **Well-behaved tree determiners** (`prop:treeDeterminer`, `paper.tex:829-832`). -/
theorem exists_wellBehaved_tree_determiner {t : ℕ} (ht : 3 ≤ t)
    {W : Type*} [Finite W] {T : SimpleGraph W} (hT : T.IsTree) (hW : 3 ≤ Nat.card W) :
    ∃ (V : Type) (_ : Fintype V) (D : SimpleGraph V) (u v : V),
      IsWellBehavedDeterminer D u v T (⊤ : SimpleGraph (Fin t)) ∧
        Nonempty (D.induce ({u, v} ∪ D.neighborSet u ∪ D.neighborSet v) ≃g
          (⊤ : SimpleGraph (Fin t))) := by
  classical
  let m := Nat.card W; let D := detGraph t m
  let u : DetV t m := .inl ⟨0, by omega⟩; let v : DetV t m := .inl ⟨1, by omega⟩
  have huv : D.Adj u v := detGraph_adj_inl_inl.mpr (Fin.ne_of_val_ne Nat.zero_ne_one)
  have hnb_mem : ∀ z : DetV t m,
      z ∈ ({u, v} ∪ D.neighborSet u ∪ D.neighborSet v : Set (DetV t m)) ↔
        Sum.isLeft z = true := fun z ↦ by
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, mem_neighborSet]
    rcases z with i | p
    · by_cases hi0 : i.1 = 0
      · exact iff_of_true (Or.inl (Or.inl (Or.inl (congrArg Sum.inl (Fin.ext hi0))))) rfl
      · exact iff_of_true (Or.inl (Or.inr (detGraph_adj_inl_inl.mpr
          fun h ↦ hi0 (Fin.ext_iff.mp h).symm))) rfl
    · refine iff_of_false ?_ (by simp)
      rintro (((h | h) | hnu) | hnv)
      exacts [by simp [u] at h, by simp [v] at h, by simp [D, u] at hnu, by simp [D, v] at hnv]
  have hiso : Nonempty (D.induce ({u, v} ∪ D.neighborSet u ∪ D.neighborSet v) ≃g
      (⊤ : SimpleGraph (Fin t))) := by
    let toF : ↑({u, v} ∪ D.neighborSet u ∪ D.neighborSet v : Set (DetV t m)) → Fin t :=
      fun z ↦ Sum.elim id (fun _ ↦ ⟨0, by omega⟩) z.1
    refine ⟨{ toFun := toF
              invFun := fun i ↦ ⟨.inl i, (hnb_mem (.inl i)).mpr rfl⟩
              left_inv := fun z ↦ Subtype.ext (by
                rcases hz : z.1 with i | p
                · simp [toF, hz]
                · have := (hnb_mem z.1).mp z.2; simp [hz] at this)
              right_inv := fun _ ↦ rfl
              map_rel_iff' := fun {a b} ↦ ?_ }⟩
    rcases ha : a.1 with i | p
    · rcases hb : b.1 with j | q
      · change (Sum.elim id (fun _ ↦ ⟨0, by omega⟩) a.1 ≠
          Sum.elim id (fun _ ↦ ⟨0, by omega⟩) b.1) ↔ D.Adj a.1 b.1
        rw [ha, hb]; exact detGraph_adj_inl_inl.symm
      · have := (hnb_mem b.1).mp b.2; simp [hb] at this
    · have := (hnb_mem a.1).mp a.2; simp [ha] at this
  let C_wb := detCwb (t := t) ht hW
  have hCwb_noK := detCwb_no_K ht hW; have hCwb_noT := detCwb_no_T ht hT hW
  have hnotRam : ¬ D.IsEdgeRamsey₂ T (⊤ : SimpleGraph (Fin t)) := fun hR ↦
    (isEdgeRamsey₂_iff.mp hR C_wb).elim hCwb_noT hCwb_noK
  have hCwb_inc : ∀ x y : DetV t m, (hxy : D.Adj x y) → s(x, y) ≠ s(u, v) →
      (x = u ∨ x = v ∨ y = u ∨ y = v) → C_wb.get x y hxy = 1 := by
    intro x y hxy hs hinc; rw [detCwb_get_eq]
    rcases x with i | p <;> rcases y with j | q
    · dsimp only [detCwbVal]; rw [ite_eq_right_iff]; rintro (⟨hi0, hj1⟩ | ⟨hi1, hj0⟩)
      · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
        have hj : j = ⟨1, by omega⟩ := Fin.ext hj1
        exact absurd (by simp [u, v, hi, hj]) hs
      · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
        have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
        exact absurd (by rw [Sym2.eq_swap]; simp [u, v, hi, hj]) hs
    · rw [detGraph_adj_inl_inr] at hxy; rcases hinc with hx | hx | hy | hy
      · have : i.1 = 0 := Fin.ext_iff.mp (Sum.inl.inj hx); omega
      · have : i.1 = 1 := Fin.ext_iff.mp (Sum.inl.inj hx); omega
      · simp [u] at hy
      · simp [v] at hy
    · rw [detGraph_adj_inr_inl] at hxy; rcases hinc with hx | hx | hy | hy
      · simp [u] at hx
      · simp [v] at hx
      · have : j.1 = 0 := Fin.ext_iff.mp (Sum.inl.inj hy); omega
      · have : j.1 = 1 := Fin.ext_iff.mp (Sum.inl.inj hy); omega
    · rcases hinc with h | h | h | h <;> simp [u, v] at h
  refine ⟨DetV t m, inferInstance, D, u, v, ?_, hiso⟩
  rw [isWellBehavedDeterminer_def, isDeterminer_def]
  exact ⟨⟨huv, hnotRam, detGraph_determined ht hT hW⟩, C_wb, hCwb_noT, hCwb_noK, hCwb_inc⟩

end Determiners

end Papers.arxiv_2206_03898
