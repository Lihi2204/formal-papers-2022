module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinbu Cheng and Zixiang Xu, "Local Rainbow Colorings for Various Graphs", arXiv:2207.07532,
https://arxiv.org/abs/2207.07532 (published in Electron. J. Combin., 2024,
https://doi.org/10.37236/11911). Original paper copyright (c) 2022-2024 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2207_07532.Preliminaries

/-!
# Local Rainbow Lower Bounds for Matchings and Long Paths

This file formalizes the polynomial lower bounds on the local rainbow number $C(n, I_t)$ for
matchings $I_t$ ($t \ge 4$), the isolated-vertex extension of $I_4$, the mixed graph
$P_2 \sqcup K_2 \sqcup K_2 \sqcup K_2$ (with arbitrary isolated vertices), and paths $P_t$ of
length $t \ge 8$.

## Main declarations

* `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_matchingGraph_four_sum_bot`:
  $n^{1/5} = O(C(n, I_4 \sqcup r K_1))$ for every $r \in \mathbb{N}$.
* `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_matchingGraph_four`:
  $n^{1/5} = O(C(n, I_4))$.
* `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_matchingGraph_five`:
  $n^{1/3} = O(C(n, I_5))$.
* `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_matchingGraph_six`:
  $n^{1/3} = O(C(n, I_6))$.
* `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_matchingGraph_of_mem_five_six`:
  $n^{1/3} = O(C(n, I_t))$ for $t \in \{5, 6\}$.
* `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_matchingGraph`:
  $n^{1/2} = O(C(n, I_t))$ for every $t \ge 7$.
* `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_pathTwoSumMatchingThree_sum_bot`:
  $n^{1/2} = O(C(n, (P_2 \sqcup K_2 \sqcup K_2 \sqcup K_2) \sqcup r K_1))$ for every
  $r \in \mathbb{N}$.
* `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_pathTwoSumMatchingThree`:
  $n^{1/2} = O(C(n, P_2 \sqcup K_2 \sqcup K_2 \sqcup K_2))$.
* `Papers.arxiv_2207_07532.isBigO_rpow_localRainbowNumber_pathGraph`:
  $n^{1/2} = O(C(n, P_t))$ for every $t \ge 8$ (`pathGraph (t + 1)`).

## Source correspondence

Formalizes Theorem 1.8, Sections 4.3 & 4.4 (,
, , Remark 4.4, Section 4.4.1, Remark 4.5), Remark 4.6, and Theorem 1.6 item 3 of Cheng and Xu,
*Local Rainbow Colorings for Various Graphs*, `arXiv:2207.07532`
(`main.tex`, lines 169–195 and 356–415).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_07532

open SimpleGraph

section Helpers

private lemma mul_pow_le_of_le_inv_mul_rpow {n k d p : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p)
    (h : (k : ℝ) ≤ (1 / (d : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / (p : ℝ))) :
    (d * k) ^ p ≤ n := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hmul : (d : ℝ) * (k : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / (p : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left h hd_pos.le
    have h2 : (d : ℝ) * ((1 / (d : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / (p : ℝ))) =
        (n : ℝ) ^ ((1 : ℝ) / (p : ℝ)) := by
      field_simp [hd_pos.ne']
    exact h1.trans_eq h2
  have hpow := pow_le_pow_left₀ (by positivity) hmul p
  have hrhs : ((n : ℝ) ^ ((1 : ℝ) / (p : ℝ))) ^ p = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  rw [hrhs] at hpow
  exact_mod_cast hpow

private def sumBotZeroIso {W : Type*} (H : SimpleGraph W) :
    H ≃g (H ⊕g (⊥ : SimpleGraph (Fin 0))) where
  toEquiv := (Equiv.sumEmpty W (Fin 0)).symm
  map_rel_iff' := by simp

private lemma exists_pair_and_matching_of_lemma_matching {n k m r : ℕ}
    (hk : 1 ≤ k) (hn : 3 * k ≤ n) (hm : 3 * k * (2 * (m + r)) ≤ n)
    (f : Fin (3 * n) → TopEdgeLabeling (Fin (3 * n)) (Fin k)) :
    ∃ (v₁ u₁ v₂ u₂ : Fin (3 * n)) (A : Finset (Fin (3 * n)))
      (emb : Fin (m + r) × Fin 2 ↪ Fin (3 * n)),
      v₁ ≠ u₁ ∧ v₂ ≠ u₂ ∧ v₁ ≠ v₂ ∧ v₁ ≠ u₂ ∧ u₁ ≠ v₂ ∧ u₁ ≠ u₂ ∧
      (∀ a ∈ A, a ≠ v₁ ∧ a ≠ u₁ ∧ a ≠ v₂ ∧ a ≠ u₂) ∧
      (∀ a ∈ A, ∀ (h₁ : v₁ ≠ u₁) (h₂ : v₂ ≠ u₂),
        (f a).get v₁ u₁ h₁ = (f a).get v₂ u₂ h₂) ∧
      (∀ p, emb p ∈ A) := by
  classical
  obtain ⟨Y, M, _, hMY, hM_disj, htriples⟩ := lemma_matching hk hn f
  let I : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n)).offDiag
  have hn3 : 3 ≤ n := by omega
  have hI_ne : I.Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [I, Fin.ext_iff]⟩
  have hI_pos : (0 : ℝ) < (I.card : ℝ) := by exact_mod_cast hI_ne.card_pos
  have hI_le : (I.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hnat : I.card ≤ n ^ 2 := by
      rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
      exact (Nat.sub_le _ _).trans (by rw [sq])
    exact_mod_cast hnat
  let R : Fin n × Fin n → Fin (3 * n) → Prop := fun q p ↦
    ∃ (h₁ : (M q.1).1 ≠ (M q.1).2) (h₂ : (M q.2).1 ≠ (M q.2).2),
      (f p).get (M q.1).1 (M q.1).2 h₁ = (f p).get (M q.2).1 (M q.2).2 h₂
  obtain ⟨⟨i₁, i₂⟩, hi_mem, hfiber⟩ := exists_fst_fiber_card_ge_real I Y R hI_ne htriples
  have hi_ne : i₁ ≠ i₂ := (Finset.mem_offDiag.mp hi_mem).2.2
  let A : Finset (Fin (3 * n)) := Y.filter fun p ↦ R (i₁, i₂) p
  have hA_real : (n : ℝ) / (3 * (k : ℝ)) ≤ (A.card : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hdiv :
        ((n : ℝ) ^ 3 / (3 * (k : ℝ))) / (n : ℝ) ^ 2 ≤
          ((n : ℝ) ^ 3 / (3 * (k : ℝ))) / (I.card : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hI_pos hI_le
    have heq : ((n : ℝ) ^ 3 / (3 * (k : ℝ))) / (n : ℝ) ^ 2 = (n : ℝ) / (3 * (k : ℝ)) := by
      field_simp [hn_pos.ne', hk_pos.ne']
    exact heq ▸ hdiv.trans hfiber
  have hn_le : n ≤ 3 * k * A.card := by
    have hk_pos : (0 : ℝ) < 3 * (k : ℝ) := by positivity
    have hr : (n : ℝ) ≤ (3 * (k : ℝ)) * (A.card : ℝ) := (div_le_iff₀' hk_pos).mp hA_real
    exact_mod_cast hr
  have hmr : 2 * (m + r) ≤ A.card :=
    Nat.le_of_mul_le_mul_left (hm.trans hn_le) (by omega)
  obtain ⟨emb, hemb⟩ := exists_matching_in_finset A hmr
  obtain ⟨hv₁Y, hu₁Y, hv₁u₁⟩ := hMY i₁
  obtain ⟨hv₂Y, hu₂Y, hv₂u₂⟩ := hMY i₂
  obtain ⟨hv₁v₂, hv₁u₂, hu₁v₂, hu₁u₂⟩ := hM_disj i₁ i₂ hi_ne
  refine ⟨(M i₁).1, (M i₁).2, (M i₂).1, (M i₂).2, A, emb,
    hv₁u₁, hv₂u₂, hv₁v₂, hv₁u₂, hu₁v₂, hu₁u₂, ?_, ?_, hemb⟩
  · intro a ha
    have haY : a ∈ Y := (Finset.mem_filter.mp ha).1
    exact ⟨fun h ↦ hv₁Y (h ▸ haY), fun h ↦ hu₁Y (h ▸ haY),
      fun h ↦ hv₂Y (h ▸ haY), fun h ↦ hu₂Y (h ▸ haY)⟩
  · intro a ha h₁ h₂
    obtain ⟨_, _, hget⟩ := (Finset.mem_filter.mp ha).2
    exact hget

private lemma not_isLocalRainbowColoring_matching_of_slot {n k m r t' : ℕ}
    {f : Fin (3 * n) → TopEdgeLabeling (Fin (3 * n)) (Fin k)}
    {v₁ u₁ v₂ u₂ : Fin (3 * n)}
    (hv₁u₁ : v₁ ≠ u₁) (hv₂u₂ : v₂ ≠ u₂)
    (hv₁v₂ : v₁ ≠ v₂) (hv₁u₂ : v₁ ≠ u₂) (hu₁v₂ : u₁ ≠ v₂) (hu₁u₂ : u₁ ≠ u₂)
    {A : Finset (Fin (3 * n))}
    (hA_disj : ∀ a ∈ A, a ≠ v₁ ∧ a ≠ u₁ ∧ a ≠ v₂ ∧ a ≠ u₂)
    (hA_eq : ∀ a ∈ A, ∀ (h₁ : v₁ ≠ u₁) (h₂ : v₂ ≠ u₂),
      (f a).get v₁ u₁ h₁ = (f a).get v₂ u₂ h₂)
    {emb : Fin (m + r) × Fin 2 ↪ Fin (3 * n)}
    (hemb : ∀ p, emb p ∈ A)
    (slot : Fin t' ↪ Fin m)
    (hv₁_eq : ∃ i₁ i₂ : Fin t', i₁ ≠ i₂ ∧
      ∀ (h₁ : emb (Fin.castAdd r (slot i₁), 0) ≠ emb (Fin.castAdd r (slot i₁), 1))
        (h₂ : emb (Fin.castAdd r (slot i₂), 0) ≠ emb (Fin.castAdd r (slot i₂), 1)),
        (f v₁).get _ _ h₁ = (f v₁).get _ _ h₂)
    (hu₁_eq : ∃ i₁ i₂ : Fin t', i₁ ≠ i₂ ∧
      ∀ (h₁ : emb (Fin.castAdd r (slot i₁), 0) ≠ emb (Fin.castAdd r (slot i₁), 1))
        (h₂ : emb (Fin.castAdd r (slot i₂), 0) ≠ emb (Fin.castAdd r (slot i₂), 1)),
        (f u₁).get _ _ h₁ = (f u₁).get _ _ h₂)
    (hv₂_eq : ∃ i₁ i₂ : Fin t', i₁ ≠ i₂ ∧
      ∀ (h₁ : emb (Fin.castAdd r (slot i₁), 0) ≠ emb (Fin.castAdd r (slot i₁), 1))
        (h₂ : emb (Fin.castAdd r (slot i₂), 0) ≠ emb (Fin.castAdd r (slot i₂), 1)),
        (f v₂).get _ _ h₁ = (f v₂).get _ _ h₂)
    (hu₂_eq : ∃ i₁ i₂ : Fin t', i₁ ≠ i₂ ∧
      ∀ (h₁ : emb (Fin.castAdd r (slot i₁), 0) ≠ emb (Fin.castAdd r (slot i₁), 1))
        (h₂ : emb (Fin.castAdd r (slot i₂), 0) ≠ emb (Fin.castAdd r (slot i₂), 1)),
        (f u₂).get _ _ h₁ = (f u₂).get _ _ h₂) :
    ¬ IsLocalRainbowColoring (3 * n)
        (matchingGraph (t' + 2) ⊕g (⊥ : SimpleGraph (Fin r))) f := by
  let toSlot : (Fin (t' + 2) × Fin 2) ⊕ Fin r → Fin 4 ⊕ (Fin (m + r) × Fin 2)
    | .inl (⟨0, _⟩, b) => .inl ⟨b.1, by omega⟩
    | .inl (⟨1, _⟩, b) => .inl ⟨2 + b.1, by omega⟩
    | .inl (⟨j + 2, _⟩, b) => .inr (Fin.castAdd r (slot ⟨j, by omega⟩), b)
    | .inr l => .inr (Fin.natAdd m l, 0)
  have hslot_inj : Function.Injective toSlot := by
    rintro (⟨⟨i₁, hi₁⟩, b₁⟩ | l₁) (⟨⟨i₂, hi₂⟩, b₂⟩ | l₂) heq
    · rcases i₁ with _ | _ | j₁ <;> rcases i₂ with _ | _ | j₂
      · have hval := congrArg (Fin.val : Fin 4 → ℕ) (Sum.inl.inj heq)
        have hb : b₁ = b₂ := Fin.ext hval
        subst hb
        rfl
      · exfalso
        have hval := congrArg (Fin.val : Fin 4 → ℕ) (Sum.inl.inj heq)
        dsimp only at hval
        omega
      · exact (Sum.inl_ne_inr heq).elim
      · exfalso
        have hval := congrArg (Fin.val : Fin 4 → ℕ) (Sum.inl.inj heq)
        dsimp only at hval
        omega
      · have hval := congrArg (Fin.val : Fin 4 → ℕ) (Sum.inl.inj heq)
        dsimp only at hval
        have hb : b₁ = b₂ := Fin.ext (by omega)
        subst hb
        rfl
      · exact (Sum.inl_ne_inr heq).elim
      · exact (Sum.inr_ne_inl heq).elim
      · exact (Sum.inr_ne_inl heq).elim
      · have hp := Sum.inr.inj heq
        have hq := slot.injective (Fin.castAdd_injective m r (congrArg Prod.fst hp))
        have hj : j₁ = j₂ := congrArg Fin.val hq
        subst hj
        have hb : b₁ = b₂ := congrArg Prod.snd hp
        subst hb
        rfl
    · rcases i₁ with _ | _ | j₁
      · exact (Sum.inl_ne_inr heq).elim
      · exact (Sum.inl_ne_inr heq).elim
      · exfalso
        have hfst := congrArg Fin.val (congrArg Prod.fst (Sum.inr.inj heq))
        rw [Fin.val_castAdd, Fin.val_natAdd] at hfst
        have hlt := (slot ⟨j₁, by omega⟩).2
        omega
    · rcases i₂ with _ | _ | j₂
      · exact (Sum.inr_ne_inl heq).elim
      · exact (Sum.inr_ne_inl heq).elim
      · exfalso
        have hfst := congrArg Fin.val (congrArg Prod.fst (Sum.inr.inj heq))
        rw [Fin.val_natAdd, Fin.val_castAdd] at hfst
        have hlt := (slot ⟨j₂, by omega⟩).2
        omega
    · exact congrArg Sum.inr (Fin.natAdd_injective r m (congrArg Prod.fst (Sum.inr.inj heq)))
  let base : Fin 4 → Fin (3 * n) := ![v₁, u₁, v₂, u₂]
  have hbase_inj : Function.Injective base := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only [base] at hab <;>
      first
      | rfl
      | exact (hv₁u₁ hab).elim | exact (hv₁u₁ hab.symm).elim
      | exact (hv₂u₂ hab).elim | exact (hv₂u₂ hab.symm).elim
      | exact (hv₁v₂ hab).elim | exact (hv₁v₂ hab.symm).elim
      | exact (hv₁u₂ hab).elim | exact (hv₁u₂ hab.symm).elim
      | exact (hu₁v₂ hab).elim | exact (hu₁v₂ hab.symm).elim
      | exact (hu₁u₂ hab).elim | exact (hu₁u₂ hab.symm).elim
  have hsum_inj : Function.Injective (Sum.elim base emb) := by
    rintro (a | p) (b | q) hab
    · exact congrArg Sum.inl (hbase_inj hab)
    · exfalso
      have hdisj := hA_disj (emb q) (hemb q)
      fin_cases a <;> dsimp only [base] at hab <;> simp_all
    · exfalso
      have hdisj := hA_disj (emb p) (hemb p)
      fin_cases b <;> dsimp only [base] at hab <;> simp_all
    · exact congrArg Sum.inr (emb.injective hab)
  let toVert : (Fin (t' + 2) × Fin 2) ⊕ Fin r → Fin (3 * n) :=
    (Sum.elim base emb) ∘ toSlot
  have htoVert_inj : Function.Injective toVert := hsum_inj.comp hslot_inj
  let T : (matchingGraph (t' + 2) ⊕g (⊥ : SimpleGraph (Fin r))).Copy
      (⊤ : SimpleGraph (Fin (3 * n))) :=
    { toHom :=
        { toFun := toVert
          map_rel' := fun hadj ↦ htoVert_inj.ne hadj.ne }
      injective' := htoVert_inj }
  have h01_adj : ∀ j : Fin (t' + 2),
      (matchingGraph (t' + 2) ⊕g (⊥ : SimpleGraph (Fin r))).Adj
        (.inl (j, 0)) (.inl (j, 1)) :=
    fun j ↦ sum_adj_inl.mpr ⟨rfl, by simp⟩
  have hmatch_color : ∀ (w : (Fin (t' + 2) × Fin 2) ⊕ Fin r)
      (hmono : ∃ i₁ i₂ : Fin t', i₁ ≠ i₂ ∧
        ∀ (h₁ : emb (Fin.castAdd r (slot i₁), 0) ≠ emb (Fin.castAdd r (slot i₁), 1))
          (h₂ : emb (Fin.castAdd r (slot i₂), 0) ≠ emb (Fin.castAdd r (slot i₂), 1)),
          (f (T w)).get _ _ h₁ = (f (T w)).get _ _ h₂),
      ∃ a b c d : (Fin (t' + 2) × Fin 2) ⊕ Fin r,
        ∃ hab : (matchingGraph (t' + 2) ⊕g (⊥ : SimpleGraph (Fin r))).Adj a b,
        ∃ hcd : (matchingGraph (t' + 2) ⊕g (⊥ : SimpleGraph (Fin r))).Adj c d,
        s(a, b) ≠ s(c, d) ∧
        (f (T w)).get (T a) (T b) (T.toHom.map_adj hab) =
          (f (T w)).get (T c) (T d) (T.toHom.map_adj hcd) := by
    intro w hmono
    obtain ⟨i₁, i₂, hi_ne, hi_eq⟩ := hmono
    let j₁ : Fin (t' + 2) := ⟨i₁.1 + 2, by omega⟩
    let j₂ : Fin (t' + 2) := ⟨i₂.1 + 2, by omega⟩
    refine ⟨.inl (j₁, 0), .inl (j₁, 1), .inl (j₂, 0), .inl (j₂, 1),
      h01_adj j₁, h01_adj j₂, ?_, ?_⟩
    · intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;>
        exact hi_ne (Fin.ext (by
          have := congrArg Fin.val (congrArg Prod.fst (Sum.inl.inj h))
          dsimp only [j₁, j₂] at this
          omega))
    · have h1 : T (.inl (j₁, 0)) = emb (Fin.castAdd r (slot i₁), 0) := rfl
      have h2 : T (.inl (j₁, 1)) = emb (Fin.castAdd r (slot i₁), 1) := rfl
      have h3 : T (.inl (j₂, 0)) = emb (Fin.castAdd r (slot i₂), 0) := rfl
      have h4 : T (.inl (j₂, 1)) = emb (Fin.castAdd r (slot i₂), 1) := rfl
      have he1 : emb (Fin.castAdd r (slot i₁), 0) ≠ emb (Fin.castAdd r (slot i₁), 1) :=
        h1 ▸ h2 ▸ (T.toHom.map_adj (h01_adj j₁))
      have he2 : emb (Fin.castAdd r (slot i₂), 0) ≠ emb (Fin.castAdd r (slot i₂), 1) :=
        h3 ▸ h4 ▸ (T.toHom.map_adj (h01_adj j₂))
      simpa only [h1, h2, h3, h4] using hi_eq he1 he2
  have ha_pair : ∀ (w : (Fin (t' + 2) × Fin 2) ⊕ Fin r) (p : Fin (m + r) × Fin 2),
      T w = emb p →
      ∃ a b c d : (Fin (t' + 2) × Fin 2) ⊕ Fin r,
        ∃ hab : (matchingGraph (t' + 2) ⊕g (⊥ : SimpleGraph (Fin r))).Adj a b,
        ∃ hcd : (matchingGraph (t' + 2) ⊕g (⊥ : SimpleGraph (Fin r))).Adj c d,
        s(a, b) ≠ s(c, d) ∧
        (f (T w)).get (T a) (T b) (T.toHom.map_adj hab) =
          (f (T w)).get (T c) (T d) (T.toHom.map_adj hcd) := by
    intro w p hw
    let z₀ : Fin (t' + 2) := ⟨0, by omega⟩
    let z₁ : Fin (t' + 2) := ⟨1, by omega⟩
    refine ⟨.inl (z₀, 0), .inl (z₀, 1), .inl (z₁, 0), .inl (z₁, 1),
      h01_adj z₀, h01_adj z₁, ?_, ?_⟩
    · intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;>
        exact (by
          have hval := congrArg Fin.val (congrArg Prod.fst (Sum.inl.inj h))
          dsimp only [z₀, z₁] at hval
          omega)
    · have ht00 : T (.inl (z₀, 0)) = v₁ := rfl
      have ht01 : T (.inl (z₀, 1)) = u₁ := rfl
      have ht10 : T (.inl (z₁, 0)) = v₂ := rfl
      have ht11 : T (.inl (z₁, 1)) = u₂ := rfl
      simpa only [hw, ht00, ht01, ht10, ht11] using hA_eq (emb p) (hemb p) hv₁u₁ hv₂u₂
  refine not_isLocalRainbowColoring_of_copy_adj T fun w ↦ ?_
  rcases w with (⟨⟨i, hi⟩, b⟩ | l)
  · rcases i with _ | _ | j
    · fin_cases b
      · exact hmatch_color (.inl (⟨0, hi⟩, 0)) hv₁_eq
      · exact hmatch_color (.inl (⟨0, hi⟩, 1)) hu₁_eq
    · fin_cases b
      · exact hmatch_color (.inl (⟨1, hi⟩, 0)) hv₂_eq
      · exact hmatch_color (.inl (⟨1, hi⟩, 1)) hu₂_eq
    · exact ha_pair (.inl (⟨j + 2, hi⟩, b)) (Fin.castAdd r (slot ⟨j, by omega⟩), b) rfl
  · exact ha_pair (.inr l) (Fin.natAdd m l, 0) rfl

end Helpers

section MatchingsFour

/-- Asymptotic lower bound $n^{1/5} = O(C(n, I_4 \sqcup r K_1))$ for the matching of size $4$
together with $r$ isolated vertices. -/
theorem isBigO_rpow_localRainbowNumber_matchingGraph_four_sum_bot (r : ℕ) :
    (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 5)) =O[Filter.atTop]
      (fun n : ℕ ↦
        (localRainbowNumber n (matchingGraph 4 ⊕g (⊥ : SimpleGraph (Fin r))) : ℝ)) := by
  refine isBigO_rpow_localRainbowNumber_of_scaled (m := 3) (N₀ := 16 * (r + 1) ^ 2)
    (α := (1 : ℝ) / 5) (c := (1 : ℝ) / 2) (by decide) (by norm_num) (by norm_num) ?_
  intro n hn k hk hkn ⟨f, hf⟩
  have hk5 : 32 * k ^ 5 ≤ n := by
    have hpow := mul_pow_le_of_le_inv_mul_rpow (d := 2) (p := 5) (by decide) (by decide) hkn
    linarith [show (2 * k) ^ 5 = 32 * k ^ 5 by ring]
  have h3k : 3 * k ≤ n := by
    have h1 : k ≤ k ^ 5 := Nat.le_self_pow (by decide) k
    omega
  let m : ℕ := k ^ 4 + 1
  have hm_bound : 3 * k * (2 * (m + r)) ≤ n := by
    have hpow5 : (8 * (r + 1) * k) ^ 5 ≤ n ^ 5 := by
      have hn4 : 1024 * (r + 1) ^ 5 ≤ n ^ 4 := by
        have hsq : 16 * (r + 1) ^ 2 ≤ n := hn
        have hr5 : (r + 1) ^ 5 ≤ (r + 1) ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
        calc 1024 * (r + 1) ^ 5
            ≤ 65536 * (r + 1) ^ 8 := Nat.mul_le_mul (by decide) hr5
          _ = (16 * (r + 1) ^ 2) ^ 4 := by ring
          _ ≤ n ^ 4 := Nat.pow_le_pow_left hsq 4
      calc (8 * (r + 1) * k) ^ 5
          = 1024 * (r + 1) ^ 5 * (32 * k ^ 5) := by ring
        _ ≤ n ^ 4 * n := Nat.mul_le_mul hn4 hk5
        _ = n ^ 5 := by ring
    have h8 : 8 * (r + 1) * k ≤ n := (Nat.pow_le_pow_iff_left (by decide)).mp hpow5
    have h24 : 4 * (6 * k ^ 5) ≤ n := by
      have h1 : 4 * (6 * k ^ 5) = 24 * k ^ 5 := by ring
      omega
    have h6 : 4 * (6 * (r + 1) * k) ≤ 3 * n := by
      have h1 : 4 * (6 * (r + 1) * k) = 3 * (8 * (r + 1) * k) := by ring
      omega
    have hmul : 3 * k * (2 * (m + r)) = 6 * k ^ 5 + 6 * (r + 1) * k := by
      dsimp only [m]
      ring
    rw [hmul]
    omega
  obtain ⟨v₁, u₁, v₂, u₂, A, emb, hv₁u₁, hv₂u₂, hv₁v₂, hv₁u₂, hu₁v₂, hu₁u₂,
    hA_disj, hA_eq, hemb⟩ := exists_pair_and_matching_of_lemma_matching hk h3k hm_bound f
  have hedge_ne : ∀ q : Fin m,
      emb (Fin.castAdd r q, 0) ≠ emb (Fin.castAdd r q, 1) := fun q h ↦
    (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd (emb.injective h))
  let g : Fin m → Fin k × Fin k × Fin k × Fin k := fun q ↦
    ((f v₁).get _ _ (hedge_ne q), (f u₁).get _ _ (hedge_ne q),
     (f v₂).get _ _ (hedge_ne q), (f u₂).get _ _ (hedge_ne q))
  have hcard_lt : Fintype.card (Fin k × Fin k × Fin k × Fin k) < Fintype.card (Fin m) := by
    simp only [Fintype.card_prod, Fintype.card_fin, m]
    nlinarith
  obtain ⟨q₁, q₂, hq_ne, hq_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard_lt
  let slot : Fin 2 ↪ Fin m :=
    ⟨fun i ↦ if i = 0 then q₁ else q₂, fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> dsimp only at h <;>
        first | rfl | exact (hq_ne h).elim | exact (hq_ne h.symm).elim⟩
  have htuple := hq_eq
  simp only [g, Prod.mk.injEq] at htuple
  refine not_isLocalRainbowColoring_matching_of_slot (t' := 2)
    hv₁u₁ hv₂u₂ hv₁v₂ hv₁u₂ hu₁v₂ hu₁u₂ hA_disj hA_eq hemb slot ?_ ?_ ?_ ?_ hf
  · exact ⟨0, 1, by decide, fun _ _ ↦ htuple.1⟩
  · exact ⟨0, 1, by decide, fun _ _ ↦ htuple.2.1⟩
  · exact ⟨0, 1, by decide, fun _ _ ↦ htuple.2.2.1⟩
  · exact ⟨0, 1, by decide, fun _ _ ↦ htuple.2.2.2⟩

/-- Asymptotic lower bound $n^{1/5} = O(C(n, I_4))$ for the matching of size $4$. -/
theorem isBigO_rpow_localRainbowNumber_matchingGraph_four :
    (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 5)) =O[Filter.atTop]
      (fun n : ℕ ↦ (localRainbowNumber n (matchingGraph 4) : ℝ)) :=
  (isBigO_rpow_localRainbowNumber_congr (sumBotZeroIso (matchingGraph 4))).mpr
    (isBigO_rpow_localRainbowNumber_matchingGraph_four_sum_bot 0)

end MatchingsFour

section MatchingsFiveSix

private lemma not_hasLocalRainbowColoring_matchingGraph_five_six {t n k : ℕ}
    (ht : t = 5 ∨ t = 6) (hk : 1 ≤ k)
    (hkn : (k : ℝ) ≤ (1 : ℝ) / 4 * (n : ℝ) ^ ((1 : ℝ) / 3)) :
    ¬ HasLocalRainbowColoring (3 * n) (matchingGraph t) k := by
  rw [hasLocalRainbowColoring_congr (sumBotZeroIso (matchingGraph t))]
  rintro ⟨f, hf⟩
  have hk3 : 64 * k ^ 3 ≤ n := by
    have hpow := mul_pow_le_of_le_inv_mul_rpow (d := 4) (p := 3) (by decide) (by decide) hkn
    linarith [show (4 * k) ^ 3 = 64 * k ^ 3 by ring]
  have hk_le : k ≤ k ^ 3 := Nat.le_self_pow (by decide) k
  have h3k : 3 * k ≤ n := by omega
  let m : ℕ := 4 * k ^ 2 + 4
  have hm_bound : 3 * k * (2 * (m + 0)) ≤ n := by
    calc 3 * k * (2 * (m + 0))
        = 24 * k ^ 3 + 24 * k := by dsimp only [m]; ring
      _ ≤ 24 * k ^ 3 + 24 * k ^ 3 := by gcongr
      _ ≤ 64 * k ^ 3 := by omega
      _ ≤ n := hk3
  obtain ⟨v₁, u₁, v₂, u₂, A, emb, hv₁u₁, hv₂u₂, hv₁v₂, hv₁u₂, hu₁v₂, hu₁u₂,
    hA_disj, hA_eq, hemb⟩ := exists_pair_and_matching_of_lemma_matching hk h3k hm_bound f
  have hedge_ne : ∀ q : Fin m,
      emb (Fin.castAdd 0 q, 0) ≠ emb (Fin.castAdd 0 q, 1) := fun q h ↦
    (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd (emb.injective h))
  let g : Fin 2 → Fin m → Fin k × Fin k
    | 0, q => ((f v₁).get _ _ (hedge_ne q), (f u₁).get _ _ (hedge_ne q))
    | 1, q => ((f v₂).get _ _ (hedge_ne q), (f u₂).get _ _ (hedge_ne q))
  have hfam : (∑ i : Fin 2, 2 * Fintype.card (Fin k × Fin k)) <
      (Finset.univ : Finset (Fin m)).card := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_prod,
      smul_eq_mul, m, ← sq]
    omega
  obtain ⟨q₀, _, y, _, hy_ne, hy_inj, hy_eq⟩ :=
    exists_distinct_monochromatic_family (Finset.univ : Finset (Fin m)) g hfam
  have hy01 : y 0 ≠ y 1 := hy_inj.ne (by decide)
  have hfam0 := hy_eq 0
  have hfam1 := hy_eq 1
  simp only [g, Prod.mk.injEq] at hfam0 hfam1
  rcases ht with rfl | rfl
  · let slot : Fin 3 ↪ Fin m :=
      ⟨![q₀, y 0, y 1], fun i j h ↦ by
        fin_cases i <;> fin_cases j <;> dsimp only at h <;>
          first
          | rfl
          | exact (hy_ne 0 h).elim | exact (hy_ne 0 h.symm).elim
          | exact (hy_ne 1 h).elim | exact (hy_ne 1 h.symm).elim
          | exact (hy01 h).elim | exact (hy01 h.symm).elim⟩
    refine not_isLocalRainbowColoring_matching_of_slot (t' := 3)
      hv₁u₁ hv₂u₂ hv₁v₂ hv₁u₂ hu₁v₂ hu₁u₂ hA_disj hA_eq hemb slot ?_ ?_ ?_ ?_ hf
    · exact ⟨0, 1, by decide, fun _ _ ↦ hfam0.1.symm⟩
    · exact ⟨0, 1, by decide, fun _ _ ↦ hfam0.2.symm⟩
    · exact ⟨0, 2, by decide, fun _ _ ↦ hfam1.1.symm⟩
    · exact ⟨0, 2, by decide, fun _ _ ↦ hfam1.2.symm⟩
  · let used : Finset (Fin m) := {q₀, y 0, y 1}
    have hused_le : used.card ≤ 3 := by
      refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
      exact Finset.card_le_two
    have hdiff_ne : (Finset.univ \ used).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]
      have hm_ge : 8 ≤ m := by
        dsimp only [m]
        nlinarith
      omega
    obtain ⟨q₃, hq₃⟩ := hdiff_ne
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hq₃
    have hq₃_ne : q₃ ≠ q₀ ∧ q₃ ≠ y 0 ∧ q₃ ≠ y 1 := by tauto
    let slot : Fin 4 ↪ Fin m :=
      ⟨![q₀, y 0, y 1, q₃], fun i j h ↦ by
        fin_cases i <;> fin_cases j <;> dsimp only at h <;>
          first
          | rfl
          | exact (hy_ne 0 h).elim | exact (hy_ne 0 h.symm).elim
          | exact (hy_ne 1 h).elim | exact (hy_ne 1 h.symm).elim
          | exact (hy01 h).elim | exact (hy01 h.symm).elim
          | exact (hq₃_ne.1 h).elim | exact (hq₃_ne.1 h.symm).elim
          | exact (hq₃_ne.2.1 h).elim | exact (hq₃_ne.2.1 h.symm).elim
          | exact (hq₃_ne.2.2 h).elim | exact (hq₃_ne.2.2 h.symm).elim⟩
    refine not_isLocalRainbowColoring_matching_of_slot (t' := 4)
      hv₁u₁ hv₂u₂ hv₁v₂ hv₁u₂ hu₁v₂ hu₁u₂ hA_disj hA_eq hemb slot ?_ ?_ ?_ ?_ hf
    · exact ⟨0, 1, by decide, fun _ _ ↦ hfam0.1.symm⟩
    · exact ⟨0, 1, by decide, fun _ _ ↦ hfam0.2.symm⟩
    · exact ⟨0, 2, by decide, fun _ _ ↦ hfam1.1.symm⟩
    · exact ⟨0, 2, by decide, fun _ _ ↦ hfam1.2.symm⟩

/-- Asymptotic lower bound $n^{1/3} = O(C(n, I_t))$ for matchings $I_t$ with $t \in \{5, 6\}$. -/
theorem isBigO_rpow_localRainbowNumber_matchingGraph_of_mem_five_six {t : ℕ}
    (ht : t = 5 ∨ t = 6) :
    (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 3)) =O[Filter.atTop]
      (fun n : ℕ ↦ (localRainbowNumber n (matchingGraph t) : ℝ)) := by
  have : Nonempty (Fin t × Fin 2) := ⟨⟨⟨0, by rcases ht with rfl | rfl <;> omega⟩, 0⟩⟩
  exact isBigO_rpow_localRainbowNumber_of_scaled (m := 3) (N₀ := 0)
    (α := (1 : ℝ) / 3) (c := (1 : ℝ) / 4) (by decide) (by norm_num) (by norm_num)
    fun _ _ _ hk hkn ↦ not_hasLocalRainbowColoring_matchingGraph_five_six ht hk hkn

/-- Asymptotic lower bound $n^{1/3} = O(C(n, I_5))$ for the matching of size $5$. -/
theorem isBigO_rpow_localRainbowNumber_matchingGraph_five :
    (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 3)) =O[Filter.atTop]
      (fun n : ℕ ↦ (localRainbowNumber n (matchingGraph 5) : ℝ)) :=
  isBigO_rpow_localRainbowNumber_matchingGraph_of_mem_five_six (Or.inl rfl)

/-- Asymptotic lower bound $n^{1/3} = O(C(n, I_6))$ for the matching of size $6$. -/
theorem isBigO_rpow_localRainbowNumber_matchingGraph_six :
    (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 3)) =O[Filter.atTop]
      (fun n : ℕ ↦ (localRainbowNumber n (matchingGraph 6) : ℝ)) :=
  isBigO_rpow_localRainbowNumber_matchingGraph_of_mem_five_six (Or.inr rfl)

end MatchingsFiveSix

section MatchingsSevenPlus

/-- Asymptotic lower bound $n^{1/2} = O(C(n, I_t))$ for every matching $I_t$ of size
$t \ge 7$. -/
theorem isBigO_rpow_localRainbowNumber_matchingGraph {t : ℕ} (ht : 7 ≤ t) :
    (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 2)) =O[Filter.atTop]
      (fun n : ℕ ↦ (localRainbowNumber n (matchingGraph t) : ℝ)) := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 2 := ⟨t - 2, by omega⟩
  refine isBigO_rpow_localRainbowNumber_of_scaled (m := 3) (N₀ := 3 * (t' + 2) ^ 2)
    (α := (1 : ℝ) / 2) (c := (1 : ℝ) / 12) (by decide) (by norm_num) (by norm_num) ?_
  intro n hn k hk hkn
  rw [hasLocalRainbowColoring_congr (sumBotZeroIso (matchingGraph (t' + 2)))]
  rintro ⟨f, hf⟩
  have hk2 : 144 * k ^ 2 ≤ n := by
    have hpow := mul_pow_le_of_le_inv_mul_rpow (d := 12) (p := 2) (by decide) (by decide) hkn
    linarith [show (12 * k) ^ 2 = 144 * k ^ 2 by ring]
  have h3k : 3 * k ≤ n := by
    have h1 : k ≤ k ^ 2 := Nat.le_self_pow (by decide) k
    omega
  let m : ℕ := 16 * k + (t' + 2)
  have hm_bound : 3 * k * (2 * (m + 0)) ≤ n := by
    have hpow2 : 144 * (18 * (t' + 2) * k) ^ 2 ≤ 144 * n ^ 2 := by
      calc 144 * (18 * (t' + 2) * k) ^ 2
          = 324 * (t' + 2) ^ 2 * (144 * k ^ 2) := by ring
        _ ≤ 324 * (t' + 2) ^ 2 * n := Nat.mul_le_mul_left _ hk2
        _ = 108 * (3 * (t' + 2) ^ 2) * n := by ring
        _ ≤ 108 * n * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 108 hn)
        _ ≤ 144 * n ^ 2 := by nlinarith
    have h18sq : (18 * (t' + 2) * k) ^ 2 ≤ n ^ 2 :=
      Nat.le_of_mul_le_mul_left hpow2 (by decide)
    have h18 : 18 * (t' + 2) * k ≤ n := (Nat.pow_le_pow_iff_left (by decide)).mp h18sq
    have hmul : 3 * (3 * k * (2 * (m + 0))) = 2 * (144 * k ^ 2) + 18 * (t' + 2) * k := by
      dsimp only [m]
      ring
    omega
  obtain ⟨v₁, u₁, v₂, u₂, A, emb, hv₁u₁, hv₂u₂, hv₁v₂, hv₁u₂, hu₁v₂, hu₁u₂,
    hA_disj, hA_eq, hemb⟩ := exists_pair_and_matching_of_lemma_matching hk h3k hm_bound f
  have hedge_ne : ∀ q : Fin m,
      emb (Fin.castAdd 0 q, 0) ≠ emb (Fin.castAdd 0 q, 1) := fun q h ↦
    (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd (emb.injective h))
  let g : Fin 4 → Fin m → Fin k
    | 0, q => (f v₁).get _ _ (hedge_ne q)
    | 1, q => (f u₁).get _ _ (hedge_ne q)
    | 2, q => (f v₂).get _ _ (hedge_ne q)
    | 3, q => (f u₂).get _ _ (hedge_ne q)
  have hfam : (∑ i : Fin 4, 4 * Fintype.card (Fin k)) <
      (Finset.univ : Finset (Fin m)).card := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, m]
    omega
  obtain ⟨q₀, _, y, _, hy_ne, hy_inj, hy_eq⟩ :=
    exists_distinct_monochromatic_family (Finset.univ : Finset (Fin m)) g hfam
  let used : Finset (Fin m) := insert q₀ (Finset.univ.image y)
  have hused_le : used.card ≤ 5 := by
    refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    exact (Finset.card_image_le).trans (by simp)
  have hdiff_ge : t' - 5 ≤ (Finset.univ \ used).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    dsimp only [m]
    omega
  obtain ⟨extra, hextra_sub, hextra_card⟩ := Finset.exists_subset_card_eq hdiff_ge
  let eExtra : Fin (t' - 5) ≃ extra := (Finset.equivFinOfCardEq hextra_card).symm
  let head5 : Fin 5 → Fin m := ![q₀, y 0, y 1, y 2, y 3]
  have hhead_inj : Function.Injective head5 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only [head5] at hab <;>
      first
      | rfl
      | exact absurd hab (hy_ne _).symm | exact absurd hab (hy_ne _)
      | exact absurd (hy_inj hab) (by decide)
  have hhead_mem : ∀ a : Fin 5, head5 a ∈ used := by
    intro a
    fin_cases a
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ 0))
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ 1))
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ 2))
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ 3))
  let slotFun : Fin t' → Fin m := fun i ↦
    if hi : i.1 < 5 then head5 ⟨i.1, hi⟩ else (eExtra ⟨i.1 - 5, by omega⟩).1
  have hslot_inj : Function.Injective slotFun := by
    intro i₁ i₂ heq
    have not_mem : ∀ j (hj : j < t' - 5), (eExtra ⟨j, hj⟩).1 ∉ used := fun j hj hmem ↦
      (Finset.mem_sdiff.mp (hextra_sub (eExtra ⟨j, hj⟩).2)).2 hmem
    dsimp only [slotFun] at heq
    by_cases h1 : i₁.1 < 5 <;> by_cases h2 : i₂.1 < 5
    · simp only [h1, h2, ↓reduceDIte] at heq
      exact Fin.ext (congrArg (Fin.val : Fin 5 → ℕ) (hhead_inj heq))
    · simp only [h1, h2, ↓reduceDIte] at heq
      exact (not_mem (i₂.1 - 5) (by omega) (heq ▸ hhead_mem ⟨i₁.1, h1⟩)).elim
    · simp only [h1, h2, ↓reduceDIte] at heq
      exact (not_mem (i₁.1 - 5) (by omega) (heq.symm ▸ hhead_mem ⟨i₂.1, h2⟩)).elim
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hj := congrArg (Fin.val : Fin (t' - 5) → ℕ) (eExtra.injective (Subtype.ext heq))
      exact Fin.ext (by dsimp only at hj; omega)
  let slot : Fin t' ↪ Fin m := ⟨slotFun, hslot_inj⟩
  have hs0 : slot ⟨0, by omega⟩ = q₀ := by simp [slot, slotFun, head5]
  have hs1 : slot ⟨1, by omega⟩ = y 0 := by simp [slot, slotFun, head5]
  have hs2 : slot ⟨2, by omega⟩ = y 1 := by simp [slot, slotFun, head5]
  have hs3 : slot ⟨3, by omega⟩ = y 2 := by simp [slot, slotFun, head5]
  have hs4 : slot ⟨4, by omega⟩ = y 3 := by simp [slot, slotFun, head5]
  refine not_isLocalRainbowColoring_matching_of_slot (t' := t')
    hv₁u₁ hv₂u₂ hv₁v₂ hv₁u₂ hu₁v₂ hu₁u₂ hA_disj hA_eq hemb slot ?_ ?_ ?_ ?_ hf
  · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], fun _ _ ↦ ?_⟩
    simpa only [hs0, hs1] using (hy_eq 0).symm
  · refine ⟨⟨0, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff], fun _ _ ↦ ?_⟩
    simpa only [hs0, hs2] using (hy_eq 1).symm
  · refine ⟨⟨0, by omega⟩, ⟨3, by omega⟩, by simp [Fin.ext_iff], fun _ _ ↦ ?_⟩
    simpa only [hs0, hs3] using (hy_eq 2).symm
  · refine ⟨⟨0, by omega⟩, ⟨4, by omega⟩, by simp [Fin.ext_iff], fun _ _ ↦ ?_⟩
    simpa only [hs0, hs4] using (hy_eq 3).symm

end MatchingsSevenPlus

section Remark46AndLongPaths

private lemma not_hasLocalRainbowColoring_pathTwoSumMatchingThree_sum_bot_of_three_le
    {r n k : ℕ} (hn : max 9000000 ((r + 1) ^ 2) ≤ n) (hk : 3 ≤ k)
    (hkn : (k : ℝ) ≤ (1 : ℝ) / 1000 * (n : ℝ) ^ ((1 : ℝ) / 2)) :
    ¬ HasLocalRainbowColoring n
      ((pathGraph 3 ⊕g matchingGraph 3) ⊕g (⊥ : SimpleGraph (Fin r))) k := by
  classical
  rintro ⟨f, hf⟩
  have hn9 : 9000000 ≤ n := le_trans (le_max_left _ _) hn
  have hk2 : 1000000 * k ^ 2 ≤ n := by
    have hpow := mul_pow_le_of_le_inv_mul_rpow (d := 1000) (p := 2) (by decide) (by decide) hkn
    linarith [show (1000 * k) ^ 2 = 1000000 * k ^ 2 by ring]
  have h2k2 : 2 * k ^ 2 ≤ n := by omega
  obtain ⟨x, S, P, hxS, hP, hS_ge, hS_le, hmono, htriples⟩ := lemma_star hk h2k2 f
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk_le_sq : k ≤ k ^ 2 := Nat.le_self_pow (by decide) k
  have hS_ge2 : 2 ≤ S.card := by
    have h1 : (2 : ℝ) ≤ ((n : ℝ) - 1) / (k : ℝ) := by
      rw [le_div_iff₀' hk_pos]
      have hnat : 2 * k + 1 ≤ n := by omega
      have hr : (2 * (k : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hnat
      linarith
    exact_mod_cast (show (2 : ℝ) ≤ (S.card : ℝ) from h1.trans hS_ge)
  have hSoff_ne : S.offDiag.Nonempty := by
    rw [← Finset.card_pos, Finset.offDiag_card]
    have hmul : S.card * (S.card - 1) = S.card * S.card - S.card := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    rw [← hmul]
    exact Nat.mul_pos (by omega) (by omega)
  have hSoff_pos : (0 : ℝ) < (S.offDiag.card : ℝ) := by exact_mod_cast hSoff_ne.card_pos
  have hSoff_le : (S.offDiag.card : ℝ) ≤ 4 * (n : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
    have hkn_nat : k ≤ n := by omega
    have h1le : (1 : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
      rw [one_le_div hk_pos]
      exact_mod_cast hkn_nat
    have hS_upper : (S.card : ℝ) ≤ 2 * ((n : ℝ) / (k : ℝ)) := by linarith
    have hcard_sq : (S.offDiag.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
      have hnat : S.offDiag.card ≤ S.card ^ 2 := by
        rw [Finset.offDiag_card, sq]
        exact Nat.sub_le _ _
      exact_mod_cast hnat
    have hsq_le : (S.card : ℝ) ^ 2 ≤ (2 * ((n : ℝ) / (k : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hS_upper 2
    linarith [show (2 * ((n : ℝ) / (k : ℝ))) ^ 2 = 4 * (n : ℝ) ^ 2 / (k : ℝ) ^ 2 by ring]
  let R : Fin n × Fin n → Fin n → Prop := fun q p ↦
    ∃ (h₁ : x ≠ q.1) (h₂ : x ≠ q.2), (f p).get x q.1 h₁ = (f p).get x q.2 h₂
  obtain ⟨⟨s, s'⟩, hss_mem, hfiber⟩ := exists_fst_fiber_card_ge_real S.offDiag P R hSoff_ne htriples
  rw [Finset.mem_offDiag] at hss_mem
  rcases hss_mem with ⟨hsS, hs'S, hss'⟩
  have hxs : x ≠ s := fun h ↦ hxS (h ▸ hsS)
  have hxs' : x ≠ s' := fun h ↦ hxS (h ▸ hs'S)
  let A : Finset (Fin n) := P.filter fun p ↦ R (s, s') p
  have hA_real : (n : ℝ) / (96 * (k : ℝ)) ≤ (A.card : ℝ) := by
    have hdiv :
        ((n : ℝ) ^ 3 / (24 * (k : ℝ) ^ 3)) / (4 * (n : ℝ) ^ 2 / (k : ℝ) ^ 2) ≤
          ((n : ℝ) ^ 3 / (24 * (k : ℝ) ^ 3)) / (S.offDiag.card : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hSoff_pos hSoff_le
    have heq :
        ((n : ℝ) ^ 3 / (24 * (k : ℝ) ^ 3)) / (4 * (n : ℝ) ^ 2 / (k : ℝ) ^ 2) =
          (n : ℝ) / (96 * (k : ℝ)) := by
      field_simp [hn_pos.ne', hk_pos.ne']
      norm_num
    exact heq ▸ hdiv.trans hfiber
  have hn_le : n ≤ 96 * k * A.card := by
    have hden : (0 : ℝ) < 96 * (k : ℝ) := by positivity
    have hr : (n : ℝ) ≤ (96 * (k : ℝ)) * (A.card : ℝ) := (div_le_iff₀' hden).mp hA_real
    exact_mod_cast hr
  let m : ℕ := 4 * k + 1
  have hmr : 2 * (m + r) ≤ A.card := by
    have hr_le : (r + 1) ^ 2 ≤ n := le_trans (le_max_right _ _) hn
    have hpow2 : (384 * (r + 1) * k) ^ 2 ≤ n ^ 2 := by
      calc (384 * (r + 1) * k) ^ 2
          = 147456 * (r + 1) ^ 2 * k ^ 2 := by ring
        _ ≤ (r + 1) ^ 2 * (1000000 * k ^ 2) := by nlinarith
        _ ≤ (r + 1) ^ 2 * n := Nat.mul_le_mul_left _ hk2
        _ ≤ n * n := Nat.mul_le_mul_right n hr_le
        _ = n ^ 2 := by ring
    have h384 : 384 * (r + 1) * k ≤ n := (Nat.pow_le_pow_iff_left (by decide)).mp hpow2
    have h192 : 2 * (192 * (r + 1) * k) ≤ n := by
      have h1 : 2 * (192 * (r + 1) * k) = 384 * (r + 1) * k := by ring
      omega
    have h768 : 2 * (768 * k ^ 2) ≤ n := by omega
    have hmul : 96 * k * (2 * (m + r)) = 768 * k ^ 2 + 192 * (r + 1) * k := by
      dsimp only [m]
      ring
    have h96 : 96 * k * (2 * (m + r)) ≤ 96 * k * A.card := by
      rw [hmul]
      exact (by omega : 768 * k ^ 2 + 192 * (r + 1) * k ≤ n).trans hn_le
    exact Nat.le_of_mul_le_mul_left h96 (by omega)
  obtain ⟨emb, hemb⟩ := exists_matching_in_finset A hmr
  have hedge_ne : ∀ q : Fin m,
      emb (Fin.castAdd r q, 0) ≠ emb (Fin.castAdd r q, 1) := fun q h ↦
    (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd (emb.injective h))
  let g : Fin 2 → Fin m → Fin k
    | 0, q => (f s).get _ _ (hedge_ne q)
    | 1, q => (f s').get _ _ (hedge_ne q)
  have hfam : (∑ i : Fin 2, 2 * Fintype.card (Fin k)) <
      (Finset.univ : Finset (Fin m)).card := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, m]
    omega
  obtain ⟨q₀, _, y, _, hy_ne, hy_inj, hy_eq⟩ :=
    exists_distinct_monochromatic_family (Finset.univ : Finset (Fin m)) g hfam
  have hy01 : y 0 ≠ y 1 := hy_inj.ne (by decide)
  let edgeSlot : Fin 3 ↪ Fin m :=
    ⟨![q₀, y 0, y 1], fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> dsimp only at h <;>
        first
        | rfl
        | exact (hy_ne 0 h).elim | exact (hy_ne 0 h.symm).elim
        | exact (hy_ne 1 h).elim | exact (hy_ne 1 h.symm).elim
        | exact (hy01 h).elim | exact (hy01 h.symm).elim⟩
  let toSlot : ((Fin 3 ⊕ (Fin 3 × Fin 2)) ⊕ Fin r) → Fin 3 ⊕ (Fin (m + r) × Fin 2)
    | .inl (.inl i) => .inl i
    | .inl (.inr (j, b)) => .inr (Fin.castAdd r (edgeSlot j), b)
    | .inr l => .inr (Fin.natAdd m l, 0)
  have hslot_inj : Function.Injective toSlot := by
    rintro ((i₁ | ⟨j₁, b₁⟩) | l₁) ((i₂ | ⟨j₂, b₂⟩) | l₂) heq
    · exact congrArg (Sum.inl ∘ Sum.inl) (Sum.inl.inj heq)
    · exact (Sum.inl_ne_inr heq).elim
    · exact (Sum.inl_ne_inr heq).elim
    · exact (Sum.inr_ne_inl heq).elim
    · have hp := Sum.inr.inj heq
      have hj := edgeSlot.injective (Fin.castAdd_injective m r (congrArg Prod.fst hp))
      have hb : b₁ = b₂ := congrArg (Prod.snd : Fin (m + r) × Fin 2 → Fin 2) hp
      exact congrArg (Sum.inl ∘ Sum.inr) (Prod.ext hj hb)
    · have hfst := congrArg Fin.val (congrArg Prod.fst (Sum.inr.inj heq))
      rw [Fin.val_castAdd, Fin.val_natAdd] at hfst
      have hlt := (edgeSlot j₁).2
      omega
    · exact (Sum.inr_ne_inl heq).elim
    · have hfst := congrArg Fin.val (congrArg Prod.fst (Sum.inr.inj heq))
      rw [Fin.val_natAdd, Fin.val_castAdd] at hfst
      have hlt := (edgeSlot j₂).2
      omega
    · exact congrArg Sum.inr (Fin.natAdd_injective r m (congrArg Prod.fst (Sum.inr.inj heq)))
  let base : Fin 3 → Fin n := ![s, x, s']
  have hbase_inj : Function.Injective base := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only [base] at hab <;>
      first
      | rfl
      | exact (hxs hab).elim | exact (hxs hab.symm).elim
      | exact (hxs' hab).elim | exact (hxs' hab.symm).elim
      | exact (hss' hab).elim | exact (hss' hab.symm).elim
  have hA_not_ins : ∀ p, emb p ∉ insert x S := by
    intro p
    have hpP : emb p ∈ P := (Finset.mem_filter.mp (hemb p)).1
    rw [hP] at hpP
    exact (Finset.mem_sdiff.mp hpP).2
  have hsum_inj : Function.Injective (Sum.elim base emb) := by
    rintro (a | p) (b | q) hab
    · exact congrArg Sum.inl (hbase_inj hab)
    · exfalso
      have hmem : base a ∈ insert x S := by
        fin_cases a
        · exact Finset.mem_insert_of_mem hsS
        · exact Finset.mem_insert_self x S
        · exact Finset.mem_insert_of_mem hs'S
      dsimp only [Sum.elim] at hab
      rw [hab] at hmem
      exact hA_not_ins q hmem
    · exfalso
      have hmem : base b ∈ insert x S := by
        fin_cases b
        · exact Finset.mem_insert_of_mem hsS
        · exact Finset.mem_insert_self x S
        · exact Finset.mem_insert_of_mem hs'S
      dsimp only [Sum.elim] at hab
      rw [← hab] at hmem
      exact hA_not_ins p hmem
    · exact congrArg Sum.inr (emb.injective hab)
  let toVert : (Fin 3 ⊕ (Fin 3 × Fin 2)) ⊕ Fin r → Fin n := (Sum.elim base emb) ∘ toSlot
  have htoVert_inj : Function.Injective toVert := hsum_inj.comp hslot_inj
  let T : ((pathGraph 3 ⊕g matchingGraph 3) ⊕g (⊥ : SimpleGraph (Fin r))).Copy
      (⊤ : SimpleGraph (Fin n)) :=
    { toHom :=
        { toFun := toVert
          map_rel' := fun hadj ↦ htoVert_inj.ne hadj.ne }
      injective' := htoVert_inj }
  have hp01 : ((pathGraph 3 ⊕g matchingGraph 3) ⊕g (⊥ : SimpleGraph (Fin r))).Adj
      (.inl (.inl 1)) (.inl (.inl 0)) :=
    sum_adj_inl.mpr (sum_adj_inl.mpr (by simp [pathGraph_adj]))
  have hp12 : ((pathGraph 3 ⊕g matchingGraph 3) ⊕g (⊥ : SimpleGraph (Fin r))).Adj
      (.inl (.inl 1)) (.inl (.inl 2)) :=
    sum_adj_inl.mpr (sum_adj_inl.mpr (by simp [pathGraph_adj]))
  have hm_adj : ∀ j : Fin 3,
      ((pathGraph 3 ⊕g matchingGraph 3) ⊕g (⊥ : SimpleGraph (Fin r))).Adj
        (.inl (.inr (j, 0))) (.inl (.inr (j, 1))) :=
    fun j ↦ sum_adj_inl.mpr (sum_adj_inr.mpr ⟨rfl, by simp⟩)
  have hp_star_ne :
      s(((.inl (.inl 1) : (Fin 3 ⊕ (Fin 3 × Fin 2)) ⊕ Fin r)), .inl (.inl 0)) ≠
        s(.inl (.inl 1), .inl (.inl 2)) := by
    intro heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨h, _⟩
    · exact (by decide : (0 : Fin 3) ≠ 2) (Sum.inl.inj (Sum.inl.inj h))
    · exact (by decide : (1 : Fin 3) ≠ 2) (Sum.inl.inj (Sum.inl.inj h))
  have ha_pair : ∀ (w : (Fin 3 ⊕ (Fin 3 × Fin 2)) ⊕ Fin r) (p : Fin (m + r) × Fin 2),
      T w = emb p →
      ∃ a b c d : (Fin 3 ⊕ (Fin 3 × Fin 2)) ⊕ Fin r,
        ∃ hab : ((pathGraph 3 ⊕g matchingGraph 3) ⊕g (⊥ : SimpleGraph (Fin r))).Adj a b,
        ∃ hcd : ((pathGraph 3 ⊕g matchingGraph 3) ⊕g (⊥ : SimpleGraph (Fin r))).Adj c d,
        s(a, b) ≠ s(c, d) ∧
        (f (T w)).get (T a) (T b) (T.toHom.map_adj hab) =
          (f (T w)).get (T c) (T d) (T.toHom.map_adj hcd) := by
    intro w p hw
    refine ⟨.inl (.inl 1), .inl (.inl 0), .inl (.inl 1), .inl (.inl 2),
      hp01, hp12, hp_star_ne, ?_⟩
    have ht1 : T (.inl (.inl 1)) = x := rfl
    have ht0 : T (.inl (.inl 0)) = s := rfl
    have ht2 : T (.inl (.inl 2)) = s' := rfl
    obtain ⟨_, _, hget⟩ := (Finset.mem_filter.mp (hemb p)).2
    simpa only [hw, ht1, ht0, ht2] using hget
  refine not_isLocalRainbowColoring_of_copy_adj T (fun w ↦ ?_) hf
  rcases w with (i | ⟨j, b⟩) | l
  · fin_cases i
    · refine ⟨.inl (.inr (0, 0)), .inl (.inr (0, 1)), .inl (.inr (1, 0)), .inl (.inr (1, 1)),
        hm_adj 0, hm_adj 1, ?_, ?_⟩
      · intro heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;>
          exact (by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.fst (Sum.inr.inj (Sum.inl.inj h)))
      · change (f s).get (emb (Fin.castAdd r q₀, 0)) (emb (Fin.castAdd r q₀, 1)) _ =
          (f s).get (emb (Fin.castAdd r (y 0), 0)) (emb (Fin.castAdd r (y 0), 1)) _
        exact (hy_eq 0).symm
    · refine ⟨.inl (.inl 1), .inl (.inl 0), .inl (.inl 1), .inl (.inl 2),
        hp01, hp12, hp_star_ne, ?_⟩
      exact hmono s hsS s' hs'S hxs hxs'
    · refine ⟨.inl (.inr (0, 0)), .inl (.inr (0, 1)), .inl (.inr (2, 0)), .inl (.inr (2, 1)),
        hm_adj 0, hm_adj 2, ?_, ?_⟩
      · intro heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;>
          exact (by decide : (0 : Fin 3) ≠ 2) (congrArg Prod.fst (Sum.inr.inj (Sum.inl.inj h)))
      · change (f s').get (emb (Fin.castAdd r q₀, 0)) (emb (Fin.castAdd r q₀, 1)) _ =
          (f s').get (emb (Fin.castAdd r (y 1), 0)) (emb (Fin.castAdd r (y 1), 1)) _
        exact (hy_eq 1).symm
  · exact ha_pair (.inl (.inr (j, b))) (Fin.castAdd r (edgeSlot j), b) rfl
  · exact ha_pair (.inr l) (Fin.natAdd m l, 0) rfl

private lemma not_hasLocalRainbowColoring_pathTwoSumMatchingThree_sum_bot
    {r n k : ℕ} (hn : max 9000000 ((r + 1) ^ 2) ≤ n) (hk : 1 ≤ k)
    (hkn : (k : ℝ) ≤ (1 : ℝ) / 1000 * (n : ℝ) ^ ((1 : ℝ) / 2)) :
    ¬ HasLocalRainbowColoring n
      ((pathGraph 3 ⊕g matchingGraph 3) ⊕g (⊥ : SimpleGraph (Fin r))) k := by
  by_cases hk3 : 3 ≤ k
  · exact not_hasLocalRainbowColoring_pathTwoSumMatchingThree_sum_bot_of_three_le hn hk3 hkn
  · intro h
    have h3n : (3 : ℝ) ≤ (1 : ℝ) / 1000 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have hn9 : (9000000 : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (le_max_left _ _) hn
      have hsqrt : (3000 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
        have hle := Real.rpow_le_rpow (by positivity) hn9 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have hval : (9000000 : ℝ) ^ ((1 : ℝ) / 2) = 3000 := by
          rw [show (9000000 : ℝ) = (3000 : ℝ) ^ (2 : ℕ) by norm_num,
            ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        linarith
      linarith
    exact not_hasLocalRainbowColoring_pathTwoSumMatchingThree_sum_bot_of_three_le hn le_rfl h3n
      (h.mono_colors (by omega))

/-- Asymptotic lower bound $n^{1/2} = O(C(n, (P_2 \sqcup K_2 \sqcup K_2 \sqcup K_2) \sqcup r K_1))$
for the mixed graph $P_2 \sqcup K_2 \sqcup K_2 \sqcup K_2$ augmented with $r$ isolated vertices. -/
theorem isBigO_rpow_localRainbowNumber_pathTwoSumMatchingThree_sum_bot (r : ℕ) :
    (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 2)) =O[Filter.atTop]
      (fun n : ℕ ↦
        (localRainbowNumber n
          ((pathGraph 3 ⊕g matchingGraph 3) ⊕g (⊥ : SimpleGraph (Fin r))) : ℝ)) :=
  isBigO_rpow_localRainbowNumber (N₀ := max 9000000 ((r + 1) ^ 2))
    (α := (1 : ℝ) / 2) (c := (1 : ℝ) / 1000) (by norm_num) (by norm_num)
    fun _ hn _ hk hkn ↦
      not_hasLocalRainbowColoring_pathTwoSumMatchingThree_sum_bot hn hk hkn

/-- Asymptotic lower bound $n^{1/2} = O(C(n, P_2 \sqcup K_2 \sqcup K_2 \sqcup K_2))$ for the
disjoint union of $P_2$ and three edges. -/
theorem isBigO_rpow_localRainbowNumber_pathTwoSumMatchingThree :
    (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 2)) =O[Filter.atTop]
      (fun n : ℕ ↦ (localRainbowNumber n (pathGraph 3 ⊕g matchingGraph 3) : ℝ)) :=
  (isBigO_rpow_localRainbowNumber_congr
    (sumBotZeroIso (pathGraph 3 ⊕g matchingGraph 3))).mpr
      (isBigO_rpow_localRainbowNumber_pathTwoSumMatchingThree_sum_bot 0)

private def pathLongerMap {t : ℕ} (ht : 8 ≤ t) :
    (Fin 3 ⊕ (Fin 3 × Fin 2)) ⊕ Fin (t - 8) → Fin (t + 1)
  | .inl (.inl i) => ⟨i.1, by omega⟩
  | .inl (.inr (j, b)) => ⟨3 + 2 * j.1 + b.1, by omega⟩
  | .inr l => ⟨9 + l.1, by omega⟩

private lemma pathLongerMap_injective {t : ℕ} (ht : 8 ≤ t) :
    Function.Injective (pathLongerMap ht) := by
  rintro ((i₁ | ⟨j₁, b₁⟩) | l₁) ((i₂ | ⟨j₂, b₂⟩) | l₂) heq <;>
    have hval := congrArg (Fin.val : Fin (t + 1) → ℕ) heq <;>
    dsimp only [pathLongerMap] at hval
  · exact congrArg (Sum.inl ∘ Sum.inl) (Fin.ext hval)
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · have hj : j₁ = j₂ := Fin.ext (by omega)
    have hb : b₁ = b₂ := Fin.ext (by omega)
    subst hj; subst hb; rfl
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

private def copyPathTwoSumMatchingThreeSumBotOfLe {t : ℕ} (ht : 8 ≤ t) :
    ((pathGraph 3 ⊕g matchingGraph 3) ⊕g (⊥ : SimpleGraph (Fin (t - 8)))).Copy
      (pathGraph (t + 1)) where
  toHom :=
    { toFun := pathLongerMap ht
      map_rel' := by
        rintro ((i₁ | ⟨j₁, b₁⟩) | l₁) ((i₂ | ⟨j₂, b₂⟩) | l₂) hadj
        · have hadj' : (pathGraph 3).Adj i₁ i₂ := sum_adj_inl.mp (sum_adj_inl.mp hadj)
          rw [pathGraph_adj] at hadj' ⊢
          exact hadj'
        · simp at hadj
        · simp at hadj
        · simp at hadj
        · have hadj' : (matchingGraph 3).Adj (j₁, b₁) (j₂, b₂) :=
            sum_adj_inr.mp (sum_adj_inl.mp hadj)
          rw [matchingGraph_adj] at hadj'
          rcases hadj' with ⟨rfl, hb⟩
          rw [pathGraph_adj]
          fin_cases b₁ <;> fin_cases b₂ <;> simp_all [pathLongerMap]
        · simp at hadj
        · simp at hadj
        · simp at hadj
        · simp at hadj }
  injective' := pathLongerMap_injective ht

private lemma copyPathTwoSumMatchingThreeSumBotOfLe_bijective {t : ℕ} (ht : 8 ≤ t) :
    Function.Bijective (copyPathTwoSumMatchingThreeSumBotOfLe ht) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨(copyPathTwoSumMatchingThreeSumBotOfLe ht).injective, ?_⟩
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

/-- Asymptotic lower bound $n^{1/2} = O(C(n, P_t))$ for every path $P_t$ of length $t \ge 8$
(modeled on $t + 1$ vertices as `pathGraph (t + 1)`). -/
theorem isBigO_rpow_localRainbowNumber_pathGraph {t : ℕ} (ht : 8 ≤ t) :
    (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 2)) =O[Filter.atTop]
      (fun n : ℕ ↦ (localRainbowNumber n (pathGraph (t + 1)) : ℝ)) :=
  isBigO_rpow_localRainbowNumber_of_bijective_copy
    (copyPathTwoSumMatchingThreeSumBotOfLe ht)
    (copyPathTwoSumMatchingThreeSumBotOfLe_bijective ht)
    (isBigO_rpow_localRainbowNumber_pathTwoSumMatchingThree_sum_bot (t - 8))

end Remark46AndLongPaths

end Papers.arxiv_2207_07532
