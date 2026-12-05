module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoin Long, Laurentiu Ploscaru, "A bipartite
   version of the Erd\H{o}s $-$ McKay conjecture", arXiv:2207.12874,
   https://arxiv.org/abs/2207.12874v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12874.IntervalOfSizes

/-!
# Main Theorem: Bipartite Analogue of the Erdős–McKay Conjecture

This module completes the proof of Theorem `\ref{main-theorem}` from Sections 1 and 3.4 of
Eoin Long and Laurențiu Ploscaru (`main.tex`, `arXiv:2207.12874v2`),
under standard Lean axioms.

Given `C > 0`, we establish the dyadic covering for sufficiently large `C`-bipartite-Ramsey
graphs (`main_theorem_large`), the balanced theorem (`main_theorem_balanced`, valid for all part
sizes `|V₁| = |V₂|`), the lower-part-thresholded general theorem (`main_theorem`), and joint
non-vacuity checks on `bipartiteRamseyWitness` (`Fin 4 ⊕ Fin 4`).

## Main declarations

- `Papers.arxiv_2207_12874.main_theorem_large`: edge-size interval `[0, α |V₁| |V₂|]` for
  `C`-bipartite-Ramsey graphs with `|V₁|, |V₂| ≥ N₀`.
- `Papers.arxiv_2207_12874.main_theorem_balanced`: full balanced theorem (`|V₁| = |V₂|`) with no
  small-part exception.
- `Papers.arxiv_2207_12874.main_theorem`: general theorem for `C`-bipartite-Ramsey graphs above
  the small-part threshold `min |V₁| |V₂| ≥ n₀`.
- `Papers.arxiv_2207_12874.main_theorem_witness_check`: joint satisfiability check on the
  non-degenerate `1`-bipartite-Ramsey graph `bipartiteRamseyWitness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2207.12874v2`):
- Theorem `\ref{main-theorem}` (lines 189–191) and Proof of Theorem `\ref{main-theorem}`
  (lines 677–689): `main_theorem_large`, `main_theorem_balanced`, `main_theorem`.

## Formalization notes

In `Theorem \ref{main-theorem}` (lines 189–191), the unbalanced small-part regime with one vertex
part of bounded size (such as `Fin N ⊕ Fin 3` with empty graph `⊥` and `C = 2`) has
`2 * log₂ 3 > 3`, so `⊥` is `2`-bipartite-Ramsey for every `N` while `inducedEdgeSizes ⊥ = {0}`
(`erratum_main_theorem_counterexample` in `Papers.arxiv_2207_12874.Errata`). The balanced
formulation (`|V₁| = |V₂|`) requires no size threshold (`main_theorem_balanced`), and the general
unbalanced theorem holds once `N₀ ≤ |V₁|` and `N₀ ≤ |V₂|` (`main_theorem`, `main_theorem_large`).
See `Papers/arxiv_2207_12874/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2207_12874

open Finset SimpleGraph

/-! ### 1. Dyadic Covering and Thresholded Main Theorem (`\ref{main-theorem}`) -/

section MainTheorem

private lemma exists_subset_card_eq_of_le {V : Type*} [Fintype V] {k : ℕ}
    (hk : k ≤ Fintype.card V) :
    ∃ W : Finset V, W.card = k := by
  have hk' : k ≤ (Finset.univ : Finset V).card := by simpa using hk
  obtain ⟨W, _, hW⟩ := Finset.exists_subset_card_eq hk'
  exact ⟨W, hW⟩

private lemma exists_rpow_third_ge {N : ℕ} (hN : 8 ≤ N) :
    1 ≤ ⌈(N : ℝ) ^ ((1 : ℝ) / 3)⌉₊ ∧
      ⌈(N : ℝ) ^ ((1 : ℝ) / 3)⌉₊ ≤ N ∧
      2 * (⌈(N : ℝ) ^ ((1 : ℝ) / 3)⌉₊ : ℝ) ≤ (N : ℝ) ∧
      (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (⌈(N : ℝ) ^ ((1 : ℝ) / 3)⌉₊ : ℝ) ∧
      (⌈(N : ℝ) ^ ((1 : ℝ) / 3)⌉₊ : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 3) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hN8 : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hcube : (2 : ℝ) ^ (3 : ℕ) ≤ (N : ℝ) := by norm_num; linarith
  have hrpow_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 := Real.rpow_le_rpow (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3) hcube
      (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hlhs : ((2 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rwa [hlhs] at h1
  have hrpow_pos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  have hm_ge1 : 1 ≤ ⌈(N : ℝ) ^ ((1 : ℝ) / 3)⌉₊ := Nat.ceil_pos.mpr hrpow_pos
  have hm_ceil : (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (⌈(N : ℝ) ^ ((1 : ℝ) / 3)⌉₊ : ℝ) := Nat.le_ceil _
  have hm_lt : (⌈(N : ℝ) ^ ((1 : ℝ) / 3)⌉₊ : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) + 1 :=
    Nat.ceil_lt_add_one hrpow_pos.le
  have hm_two : (⌈(N : ℝ) ^ ((1 : ℝ) / 3)⌉₊ : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 3) := by linarith
  have hrpow_le_N : (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (N : ℝ) / 4 := by
    have hmul : (4 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (N : ℝ) := by
      have hsq : (4 : ℝ) ≤ ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) := by nlinarith
      calc (4 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 3)
          ≤ ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) * (N : ℝ) ^ ((1 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right hsq hrpow_pos.le
        _ = ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) := by ring
        _ = (N : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
            norm_num
    linarith
  have hm_half : 2 * (⌈(N : ℝ) ^ ((1 : ℝ) / 3)⌉₊ : ℝ) ≤ (N : ℝ) := by linarith
  have hm_le_N : ⌈(N : ℝ) ^ ((1 : ℝ) / 3)⌉₊ ≤ N := by
    exact_mod_cast (by linarith : (⌈(N : ℝ) ^ ((1 : ℝ) / 3)⌉₊ : ℝ) ≤ (N : ℝ))
  exact ⟨hm_ge1, hm_le_N, hm_half, hm_ceil, hm_two⟩

private lemma le_ceil_rpow_third {n N : ℕ} (hpow : n ^ 3 ≤ N) :
    n ≤ ⌈(N : ℝ) ^ ((1 : ℝ) / 3)⌉₊ := by
  have hreal : (n : ℝ) ^ (3 : ℕ) ≤ (N : ℝ) := by exact_mod_cast hpow
  have hnn : (0 : ℝ) ≤ (n : ℝ) ^ (3 : ℕ) := pow_nonneg (Nat.cast_nonneg n) 3
  have hr := Real.rpow_le_rpow hnn hreal (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hlhs : ((n : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = (n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  rw [hlhs] at hr
  exact_mod_cast hr.trans (Nat.le_ceil _)

private lemma comap_equiv_transfer_main {V₁ V₂ W₁ W₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype W₁] [Fintype W₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} {C : ℝ}
    (e₁ : W₁ ≃ V₁) (e₂ : W₂ ≃ V₂)
    (hG_le : G ≤ completeBipartiteGraph V₁ V₂)
    (hG_ram : IsBipartiteRamsey G C) :
    let G' : SimpleGraph (W₁ ⊕ W₂) := G.comap (Equiv.sumCongr e₁ e₂)
    G' ≤ completeBipartiteGraph W₁ W₂ ∧
      IsBipartiteRamsey G' C ∧
      inducedEdgeSizes G' ⊆ inducedEdgeSizes G := by
  classical
  intro G'
  refine ⟨?_, ?_, ?_⟩
  · rintro (u | v) (u' | v') h
    · have := hG_le h; simp [completeBipartiteGraph_adj] at this
    · simp [completeBipartiteGraph_adj]
    · simp [completeBipartiteGraph_adj]
    · have := hG_le h; simp [completeBipartiteGraph_adj] at this
  · rw [isBipartiteRamsey_iff] at hG_ram ⊢
    intro t₁ t₂ ht₁ ht₂ hlog₁ hlog₂
    rw [Fintype.card_congr e₁] at hlog₁
    rw [Fintype.card_congr e₂] at hlog₂
    have hfree := hG_ram t₁ t₂ ht₁ ht₂ hlog₁ hlog₂
    rw [isBipartiteHomoFree_def] at hfree ⊢
    refine ⟨fun ⟨A₁, A₂, c₁, c₂, hadj⟩ ↦
      hfree.1 ⟨A₁.map e₁.toEmbedding, A₂.map e₂.toEmbedding, by simpa using c₁, by simpa using c₂,
        fun u hu v hv ↦ ?_⟩,
      fun ⟨A₁, A₂, c₁, c₂, hnadj⟩ ↦
      hfree.2 ⟨A₁.map e₁.toEmbedding, A₂.map e₂.toEmbedding, by simpa using c₁, by simpa using c₂,
        fun u hu v hv ↦ ?_⟩⟩
    · obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
      exact hadj u' hu' v' hv'
    · obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
      exact hnadj u' hu' v' hv'
  · rintro m ⟨S, rfl⟩
    let esum : W₁ ⊕ W₂ ≃ V₁ ⊕ V₂ := Equiv.sumCongr e₁ e₂
    let S' : Finset (V₁ ⊕ V₂) := S.map esum.toEmbedding
    let eqv : (S : Set (W₁ ⊕ W₂)) ≃ (S' : Set (V₁ ⊕ V₂)) :=
      { toFun := fun x ↦ ⟨esum x.1, Finset.mem_map_of_mem _ x.2⟩
        invFun := fun y ↦ ⟨esum.symm y.1, by
          obtain ⟨z, hz, hze⟩ := Finset.mem_map.mp y.2
          have : esum.symm y.1 = z := by simpa using congrArg esum.symm hze.symm
          rwa [this]⟩
        left_inv := fun ⟨x, _⟩ ↦ by ext; simp
        right_inv := fun ⟨y, _⟩ ↦ by ext; simp }
    let iso : G'.induce (S : Set (W₁ ⊕ W₂)) ≃g G.induce (S' : Set (V₁ ⊕ V₂)) :=
      { toEquiv := eqv
        map_rel_iff' := fun {x y} ↦ by simp [G', esum, eqv] }
    refine ⟨S', ?_⟩
    rw [← Set.fintypeCard_eq_ncard, ← Set.fintypeCard_eq_ncard]
    exact Fintype.card_congr iso.symm.mapEdgeSet

private lemma exists_small_edgeCount_interval {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} (hG_le : G ≤ completeBipartiteGraph V₁ V₂)
    {C : ℝ} (hG_ram : IsBipartiteRamsey G C)
    (n_inc : ℕ)
    (hinc : ∀ {A₁ : Type} {A₂ : Type} [Fintype A₁] [Fintype A₂] (H : SimpleGraph (A₁ ⊕ A₂)),
      H ≤ completeBipartiteGraph A₁ A₂ → IsBipartiteRamsey H C →
      n_inc ≤ Fintype.card A₁ → n_inc ≤ Fintype.card A₂ →
      ∃ S : Finset A₁, (2 / 3 : ℝ) * (Fintype.card A₁ : ℝ) ≤ (S.card : ℝ) ∧
        ∀ u ∈ S, (32 * C)⁻¹ * (Fintype.card A₂ : ℝ) ≤ (bipDeg H Finset.univ u : ℝ) ∧
          (bipDeg H Finset.univ u : ℝ) ≤ (1 - (32 * C)⁻¹) * (Fintype.card A₂ : ℝ))
    (hV₁_inc : n_inc ≤ Fintype.card V₁) (hV₂_inc : n_inc ≤ Fintype.card V₂)
    (hV₂_pos : 1 ≤ Fintype.card V₂) :
    ∀ m : ℕ, (m : ℝ) ≤ (32 * C)⁻¹ * (Fintype.card V₁ : ℝ) →
      m ∈ inducedEdgeSizes G := by
  classical
  let e₁ : Fin (Fintype.card V₁) ≃ V₁ := (Fintype.equivFin V₁).symm
  let e₂ : Fin (Fintype.card V₂) ≃ V₂ := (Fintype.equivFin V₂).symm
  let G' : SimpleGraph (Fin (Fintype.card V₁) ⊕ Fin (Fintype.card V₂)) :=
    G.comap (Equiv.sumCongr e₁ e₂)
  obtain ⟨hG'_le, hG'_ram, hG'_sub⟩ := comap_equiv_transfer_main e₁ e₂ hG_le hG_ram
  obtain ⟨S, hS_card, hS_deg⟩ := hinc (bipartiteSwap G')
    (bipartiteSwap_le_completeBipartiteGraph hG'_le) hG'_ram.bipartiteSwap
    (by simpa using hV₂_inc) (by simpa using hV₁_inc)
  have hS_ne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero, Fintype.card_fin] at hS_card
    have : (1 : ℝ) ≤ (Fintype.card V₂ : ℝ) := by exact_mod_cast hV₂_pos
    linarith
  obtain ⟨v, hv⟩ := hS_ne
  have hv_deg := (hS_deg v hv).1
  rw [Fintype.card_fin] at hv_deg
  intro m hm
  have hm_le_deg : m ≤ bipDeg (bipartiteSwap G') Finset.univ v :=
    Nat.cast_le.mp (hm.trans hv_deg)
  have hm_le_nbr : m ≤ (bipNbr (bipartiteSwap G') Finset.univ v).card := by
    simpa [bipDeg_def] using hm_le_deg
  obtain ⟨W, hW_sub, hW_card⟩ := Finset.exists_subset_card_eq hm_le_nbr
  refine hG'_sub ?_
  have hcount : bipartiteEdgeCount G' W {v} = m := by
    rw [bipartiteEdgeCount_singleton_right, bipDeg_def]
    have hinter : bipNbr (bipartiteSwap G') W v = W := by
      ext u
      simp only [mem_bipNbr, and_iff_left_iff_imp]
      intro hu
      exact ((mem_bipNbr (bipartiteSwap G') Finset.univ v u).mp (hW_sub hu)).2
    rw [hinter, hW_card]
  rw [← hcount]
  exact bipartiteEdgeCount_mem_inducedEdgeSizes hG'_le W {v}

private lemma exists_dyadic_pair_rect {a_lo a_hi : ℝ} (ha_lo : 0 ≤ a_lo) (hle : a_lo ≤ a_hi)
    (L N : ℕ) (hL : 1 ≤ L) (hLN : L ≤ N)
    {P : ℕ → Prop} (hP : ∀ k : ℕ, L ≤ k → k ≤ N → ∀ m : ℕ,
      a_lo * (k : ℝ) ≤ (m : ℝ) → (m : ℝ) ≤ 2 * a_hi * (k : ℝ) → P m) :
    ∀ m : ℕ, a_lo * (L : ℝ) ≤ (m : ℝ) → (m : ℝ) ≤ 2 * a_hi * (N : ℝ) → P m := by
  have hrow : ∀ n k : ℕ, L ≤ k → k ≤ N → k ≤ L + n →
      ∀ m : ℕ, a_lo * (L : ℝ) ≤ (m : ℝ) → (m : ℝ) ≤ 2 * a_hi * (k : ℝ) → P m := by
    intro n
    induction n with
    | zero =>
      intro k hk_lo _ hk_top m hm_lo hm_hi
      have hkeq : k = L := by omega
      rw [hkeq] at hm_hi
      exact hP L le_rfl hLN m hm_lo hm_hi
    | succ n ih =>
      intro k hk_lo hk_hi hk_top m hm_lo hm_hi
      by_cases hle_n : k ≤ L + n
      · exact ih k hk_lo hk_hi hle_n m hm_lo hm_hi
      · have hprev_lo : L ≤ k - 1 := by omega
        have hprev_hi : k - 1 ≤ N := by omega
        have hprev_top : k - 1 ≤ L + n := by omega
        by_cases hm_lo' : a_lo * (k : ℝ) ≤ (m : ℝ)
        · exact hP k hk_lo hk_hi m hm_lo' hm_hi
        · push Not at hm_lo'
          have hk_cast : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by
            have hk_ge2 : 2 ≤ k := by omega
            have : k ≤ 2 * (k - 1) := by omega
            exact_mod_cast this
          have hk1_nn : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          have hm_hi' : (m : ℝ) ≤ 2 * a_hi * ((k - 1 : ℕ) : ℝ) := by
            calc (m : ℝ) ≤ a_lo * (k : ℝ) := hm_lo'.le
              _ ≤ a_lo * (2 * ((k - 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hk_cast ha_lo
              _ = (2 * a_lo) * ((k - 1 : ℕ) : ℝ) := by ring
              _ ≤ (2 * a_hi) * ((k - 1 : ℕ) : ℝ) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num)) hk1_nn
              _ = 2 * a_hi * ((k - 1 : ℕ) : ℝ) := by ring
          exact ih (k - 1) hprev_lo hprev_hi hprev_top m hm_lo hm_hi'
  exact hrow (N - L) N hLN le_rfl (by omega)

private lemma inducedEdgeSizes_bipartiteInduce_pair {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} (hG_le : G ≤ completeBipartiteGraph V₁ V₂)
    {C a₃ : ℝ} (hC : 0 < C) (hG_ram : IsBipartiteRamsey G C) (n₃ : ℕ)
    (hlem : ∀ {A₁ : Type} {A₂ : Type} [Fintype A₁] [Fintype A₂] (H : SimpleGraph (A₁ ⊕ A₂)),
      H ≤ completeBipartiteGraph A₁ A₂ → IsBipartiteRamsey H (3 * C) →
      n₃ ≤ Fintype.card A₁ → n₃ ≤ Fintype.card A₂ →
      ∀ m : ℕ,
        a₃ * (Fintype.card A₁ : ℝ) * (Fintype.card A₂ : ℝ) ≤ (m : ℝ) →
        (m : ℝ) ≤ 2 * a₃ * (Fintype.card A₁ : ℝ) * (Fintype.card A₂ : ℝ) →
        m ∈ inducedEdgeSizes H)
    {L₁ L₂ : ℕ}
    (hL₁_ceil : (Fintype.card V₁ : ℝ) ^ ((1 : ℝ) / 3) ≤ (L₁ : ℝ))
    (hL₂_ceil : (Fintype.card V₂ : ℝ) ^ ((1 : ℝ) / 3) ≤ (L₂ : ℝ))
    (hL₁_n₃ : n₃ ≤ L₁) (hL₂_n₃ : n₃ ≤ L₂)
    {m₁ m₂ : ℕ} (hm₁_lo : L₁ ≤ m₁) (hm₁_hi : m₁ ≤ Fintype.card V₁)
    (hm₂_lo : L₂ ≤ m₂) (hm₂_hi : m₂ ≤ Fintype.card V₂)
    {m : ℕ} (hm_lo : a₃ * (m₁ : ℝ) * (m₂ : ℝ) ≤ (m : ℝ))
    (hm_hi : (m : ℝ) ≤ 2 * a₃ * (m₁ : ℝ) * (m₂ : ℝ)) :
    m ∈ inducedEdgeSizes G := by
  classical
  obtain ⟨W₁, hW₁⟩ := exists_subset_card_eq_of_le hm₁_hi
  obtain ⟨W₂, hW₂⟩ := exists_subset_card_eq_of_le hm₂_hi
  have hW₁_rpow : (Fintype.card V₁ : ℝ) ^ ((1 : ℝ) / 3) ≤ (W₁.card : ℝ) := by
    rw [hW₁]
    exact hL₁_ceil.trans (by exact_mod_cast hm₁_lo)
  have hW₂_rpow : (Fintype.card V₂ : ℝ) ^ ((1 : ℝ) / 3) ≤ (W₂.card : ℝ) := by
    rw [hW₂]
    exact hL₂_ceil.trans (by exact_mod_cast hm₂_lo)
  have hram : IsBipartiteRamsey (bipartiteInduce G W₁ W₂) (3 * C) := by
    have h := hG_ram.bipartiteInduce_rpow hC (by norm_num : (0 : ℝ) < 1 / 3) hW₁_rpow hW₂_rpow
    rwa [show C / ((1 : ℝ) / 3) = 3 * C by ring] at h
  refine inducedEdgeSizes_bipartiteInduce_subset G W₁ W₂ ?_
  let e₁ : Fin m₁ ≃ W₁ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hW₁])).symm
  let e₂ : Fin m₂ ≃ W₂ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hW₂])).symm
  obtain ⟨hH_le, hH_ram, hH_sub⟩ := comap_equiv_transfer_main e₁ e₂
    (bipartiteInduce_le_completeBipartiteGraph hG_le W₁ W₂) hram
  refine hH_sub ?_
  refine hlem _ hH_le hH_ram (by rw [Fintype.card_fin]; exact hL₁_n₃.trans hm₁_lo)
    (by rw [Fintype.card_fin]; exact hL₂_n₃.trans hm₂_lo) m ?_ ?_
  · rwa [Fintype.card_fin, Fintype.card_fin]
  · rwa [Fintype.card_fin, Fintype.card_fin]

private lemma exists_dyadic_cover_interval {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph (V₁ ⊕ V₂)} (hG_le : G ≤ completeBipartiteGraph V₁ V₂)
    {C a₃ : ℝ} (hC : 0 < C) (ha₃ : 0 < a₃) (hG_ram : IsBipartiteRamsey G C) (n₃ : ℕ)
    (hlem : ∀ {A₁ : Type} {A₂ : Type} [Fintype A₁] [Fintype A₂] (H : SimpleGraph (A₁ ⊕ A₂)),
      H ≤ completeBipartiteGraph A₁ A₂ → IsBipartiteRamsey H (3 * C) →
      n₃ ≤ Fintype.card A₁ → n₃ ≤ Fintype.card A₂ →
      ∀ m : ℕ,
        a₃ * (Fintype.card A₁ : ℝ) * (Fintype.card A₂ : ℝ) ≤ (m : ℝ) →
        (m : ℝ) ≤ 2 * a₃ * (Fintype.card A₁ : ℝ) * (Fintype.card A₂ : ℝ) →
        m ∈ inducedEdgeSizes H)
    (hV₁_ge : max 8 (n₃ ^ 3) ≤ Fintype.card V₁)
    (hV₂_ge : max 8 (n₃ ^ 3) ≤ Fintype.card V₂) :
    ∀ m : ℕ,
      a₃ * (Fintype.card V₁ : ℝ) ^ ((1 : ℝ) / 3) * (Fintype.card V₂ : ℝ) ^ ((1 : ℝ) / 3) * 4 ≤
        (m : ℝ) →
      (m : ℝ) ≤ 2 * a₃ * (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) →
      m ∈ inducedEdgeSizes G := by
  set N₁ := Fintype.card V₁
  set N₂ := Fintype.card V₂
  set L₁ := ⌈(N₁ : ℝ) ^ ((1 : ℝ) / 3)⌉₊
  set L₂ := ⌈(N₂ : ℝ) ^ ((1 : ℝ) / 3)⌉₊
  obtain ⟨hL₁_ge1, hL₁_le, _, hL₁_ceil, hL₁_two⟩ :=
    exists_rpow_third_ge ((le_max_left 8 _).trans hV₁_ge)
  obtain ⟨hL₂_ge1, hL₂_le, _, hL₂_ceil, hL₂_two⟩ :=
    exists_rpow_third_ge ((le_max_left 8 _).trans hV₂_ge)
  have hL₁_n₃ : n₃ ≤ L₁ := le_ceil_rpow_third ((le_max_right 8 _).trans hV₁_ge)
  have hL₂_n₃ : n₃ ≤ L₂ := le_ceil_rpow_third ((le_max_right 8 _).trans hV₂_ge)
  have h1D : ∀ m₁ : ℕ, L₁ ≤ m₁ → m₁ ≤ N₁ →
      ∀ m : ℕ, a₃ * (m₁ : ℝ) * (L₂ : ℝ) ≤ (m : ℝ) → (m : ℝ) ≤ 2 * a₃ * (m₁ : ℝ) * (N₂ : ℝ) →
      m ∈ inducedEdgeSizes G := by
    intro m₁ hm₁_lo hm₁_hi m hm_lo hm_hi
    have hm₁_nn : (0 : ℝ) ≤ a₃ * (m₁ : ℝ) := mul_nonneg ha₃.le (Nat.cast_nonneg _)
    refine exists_dyadic_pair_rect hm₁_nn le_rfl L₂ N₂ hL₂_ge1 hL₂_le
      (fun m₂ hm₂_lo hm₂_hi m' hm'_lo hm'_hi ↦ ?_) m ?_ ?_
    · refine inducedEdgeSizes_bipartiteInduce_pair hG_le hC hG_ram n₃ hlem
        hL₁_ceil hL₂_ceil hL₁_n₃ hL₂_n₃ hm₁_lo hm₁_hi hm₂_lo hm₂_hi ?_ ?_
      · linarith
      · linarith
    · linarith
    · linarith
  have h2D : ∀ m : ℕ,
      a₃ * (L₁ : ℝ) * (L₂ : ℝ) ≤ (m : ℝ) → (m : ℝ) ≤ 2 * a₃ * (N₁ : ℝ) * (N₂ : ℝ) →
      m ∈ inducedEdgeSizes G := by
    intro m hm_lo hm_hi
    have hL₂_le_N₂ : (L₂ : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast hL₂_le
    have haL₂_nn : (0 : ℝ) ≤ a₃ * (L₂ : ℝ) := mul_nonneg ha₃.le (Nat.cast_nonneg _)
    have ha_le : a₃ * (L₂ : ℝ) ≤ a₃ * (N₂ : ℝ) := mul_le_mul_of_nonneg_left hL₂_le_N₂ ha₃.le
    refine exists_dyadic_pair_rect haL₂_nn ha_le L₁ N₁ hL₁_ge1 hL₁_le
      (fun m₁ hm₁_lo hm₁_hi m' hm'_lo hm'_hi ↦ ?_) m ?_ ?_
    · refine h1D m₁ hm₁_lo hm₁_hi m' ?_ ?_
      · linarith
      · linarith
    · linarith
    · linarith
  intro m hm_lo hm_hi
  have hm_lo' : a₃ * (L₁ : ℝ) * (L₂ : ℝ) ≤ (m : ℝ) := by
    have hprod : (L₁ : ℝ) * (L₂ : ℝ) ≤
        (2 * (N₁ : ℝ) ^ ((1 : ℝ) / 3)) * (2 * (N₂ : ℝ) ^ ((1 : ℝ) / 3)) :=
      mul_le_mul hL₁_two hL₂_two (Nat.cast_nonneg _)
        (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have hcalc : a₃ * ((L₁ : ℝ) * (L₂ : ℝ)) ≤
        a₃ * (N₁ : ℝ) ^ ((1 : ℝ) / 3) * (N₂ : ℝ) ^ ((1 : ℝ) / 3) * 4 := by
      calc a₃ * ((L₁ : ℝ) * (L₂ : ℝ))
          ≤ a₃ * ((2 * (N₁ : ℝ) ^ ((1 : ℝ) / 3)) * (2 * (N₂ : ℝ) ^ ((1 : ℝ) / 3))) :=
            mul_le_mul_of_nonneg_left hprod ha₃.le
        _ = a₃ * (N₁ : ℝ) ^ ((1 : ℝ) / 3) * (N₂ : ℝ) ^ ((1 : ℝ) / 3) * 4 := by ring
    linarith
  exact h2D m hm_lo' hm_hi

private lemma main_theorem_large_ordered {C : ℝ} (hC : 1 < C) :
    ∃ (α : ℝ) (N₀ : ℕ), 0 < α ∧
      ∀ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂)),
        G ≤ completeBipartiteGraph V₁ V₂ → IsBipartiteRamsey G C →
        Fintype.card V₂ ≤ Fintype.card V₁ →
        N₀ ≤ Fintype.card V₁ → N₀ ≤ Fintype.card V₂ →
        ∀ m : ℕ, (m : ℝ) ≤ α * (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) →
          m ∈ inducedEdgeSizes G := by
  have h3C : 1 < 3 * C := by linarith
  obtain ⟨a₃, ha₃, n₃, hlem⟩ := lem_interval_of_sizes.{0, 0} h3C
  obtain ⟨n_inc, hinc⟩ := increasing_set_corr.{0, 0} hC
  let M_bridge : ℕ := ⌈(128 * C * a₃) ^ (3 : ℕ)⌉₊
  let N₀ : ℕ := max (max 8 (n₃ ^ 3)) (max (max n_inc 1) M_bridge)
  refine ⟨2 * a₃, N₀, mul_pos (by norm_num) ha₃,
    fun {V₁ V₂} _ _ G hG_le hG_ram hV₂_le_V₁ hV₁ hV₂ m hm ↦ ?_⟩
  have hV₁_cov : max 8 (n₃ ^ 3) ≤ Fintype.card V₁ := (le_max_left _ _).trans hV₁
  have hV₂_cov : max 8 (n₃ ^ 3) ≤ Fintype.card V₂ := (le_max_left _ _).trans hV₂
  have hV₁_inc : n_inc ≤ Fintype.card V₁ :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hV₁)
  have hV₂_inc : n_inc ≤ Fintype.card V₂ :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hV₂)
  have hV₂_pos : 1 ≤ Fintype.card V₂ :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hV₂)
  have hV₂_bridge : (128 * C * a₃) ^ (3 : ℕ) ≤ (Fintype.card V₂ : ℝ) :=
    (Nat.le_ceil _).trans (by
      exact_mod_cast ((le_max_right _ _).trans ((le_max_right _ _).trans hV₂)))
  have hbridge :
      a₃ * (Fintype.card V₁ : ℝ) ^ ((1 : ℝ) / 3) * (Fintype.card V₂ : ℝ) ^ ((1 : ℝ) / 3) * 4 ≤
        (32 * C)⁻¹ * (Fintype.card V₁ : ℝ) := by
    have hC_pos : 0 < C := zero_lt_one.trans hC
    have hV₁_nn : (0 : ℝ) ≤ (Fintype.card V₁ : ℝ) := Nat.cast_nonneg _
    have hV₂_nn : (0 : ℝ) ≤ (Fintype.card V₂ : ℝ) := Nat.cast_nonneg _
    have hV₁_ge1 : (1 : ℝ) ≤ (Fintype.card V₁ : ℝ) := by
      have : 1 ≤ Fintype.card V₁ := hV₂_pos.trans hV₂_le_V₁
      exact_mod_cast this
    have hV₁_pos : (0 : ℝ) < (Fintype.card V₁ : ℝ) := lt_of_lt_of_le one_pos hV₁_ge1
    have hV₁_split : (Fintype.card V₁ : ℝ) ^ ((2 : ℝ) / 3) * (Fintype.card V₁ : ℝ) ^ ((1 : ℝ) / 3) =
        (Fintype.card V₁ : ℝ) := by
      rw [← Real.rpow_add hV₁_pos]
      norm_num
    have h128_pos : 0 < 128 * C * a₃ := mul_pos (mul_pos (by norm_num) hC_pos) ha₃
    have h128 : 128 * C * a₃ ≤ (Fintype.card V₂ : ℝ) ^ ((1 : ℝ) / 3) := by
      have hr := Real.rpow_le_rpow (pow_nonneg h128_pos.le 3) hV₂_bridge
        (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have hlhs : ((128 * C * a₃) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = 128 * C * a₃ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h128_pos.le]
        norm_num
      rwa [hlhs] at hr
    have hrpow_V₁ : (128 * C * a₃) * (Fintype.card V₁ : ℝ) ^ ((1 : ℝ) / 3) *
        (Fintype.card V₂ : ℝ) ^ ((1 : ℝ) / 3) ≤
        (Fintype.card V₁ : ℝ) ^ ((1 : ℝ) / 3) * (Fintype.card V₂ : ℝ) ^ ((2 : ℝ) / 3) := by
      have hsq : (Fintype.card V₂ : ℝ) ^ ((1 : ℝ) / 3) * (Fintype.card V₂ : ℝ) ^ ((1 : ℝ) / 3) =
          (Fintype.card V₂ : ℝ) ^ ((2 : ℝ) / 3) := by
        have hpos : (0 : ℝ) < (Fintype.card V₂ : ℝ) := by exact_mod_cast hV₂_pos
        rw [← Real.rpow_add hpos]
        norm_num
      calc (128 * C * a₃) * (Fintype.card V₁ : ℝ) ^ ((1 : ℝ) / 3) *
              (Fintype.card V₂ : ℝ) ^ ((1 : ℝ) / 3)
          ≤ (Fintype.card V₂ : ℝ) ^ ((1 : ℝ) / 3) * (Fintype.card V₁ : ℝ) ^ ((1 : ℝ) / 3) *
              (Fintype.card V₂ : ℝ) ^ ((1 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h128 (Real.rpow_nonneg hV₁_nn _))
              (Real.rpow_nonneg hV₂_nn _)
        _ = (Fintype.card V₁ : ℝ) ^ ((1 : ℝ) / 3) *
              ((Fintype.card V₂ : ℝ) ^ ((1 : ℝ) / 3) * (Fintype.card V₂ : ℝ) ^ ((1 : ℝ) / 3)) := by
            ring
        _ = (Fintype.card V₁ : ℝ) ^ ((1 : ℝ) / 3) * (Fintype.card V₂ : ℝ) ^ ((2 : ℝ) / 3) := by
            rw [hsq]
    have hV₂_V₁_23 :
        (Fintype.card V₂ : ℝ) ^ ((2 : ℝ) / 3) ≤ (Fintype.card V₁ : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow hV₂_nn (by exact_mod_cast hV₂_le_V₁) (by norm_num)
    have h128_V₁ : 128 * C * a₃ * (Fintype.card V₁ : ℝ) ^ ((1 : ℝ) / 3) *
        (Fintype.card V₂ : ℝ) ^ ((1 : ℝ) / 3) ≤ (Fintype.card V₁ : ℝ) := by
      calc 128 * C * a₃ * (Fintype.card V₁ : ℝ) ^ ((1 : ℝ) / 3) *
              (Fintype.card V₂ : ℝ) ^ ((1 : ℝ) / 3)
          ≤ (Fintype.card V₁ : ℝ) ^ ((1 : ℝ) / 3) * (Fintype.card V₂ : ℝ) ^ ((2 : ℝ) / 3) :=
            hrpow_V₁
        _ ≤ (Fintype.card V₁ : ℝ) ^ ((1 : ℝ) / 3) * (Fintype.card V₁ : ℝ) ^ ((2 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_left hV₂_V₁_23 (Real.rpow_nonneg hV₁_nn _)
        _ = (Fintype.card V₁ : ℝ) ^ ((2 : ℝ) / 3) * (Fintype.card V₁ : ℝ) ^ ((1 : ℝ) / 3) := by
            ring
        _ = (Fintype.card V₁ : ℝ) := hV₁_split
    have h32C : 0 < 32 * C := mul_pos (by norm_num) hC_pos
    rw [inv_mul_eq_div, le_div_iff₀ h32C]
    linarith
  by_cases hm_small : (m : ℝ) ≤ (32 * C)⁻¹ * (Fintype.card V₁ : ℝ)
  · exact exists_small_edgeCount_interval hG_le hG_ram n_inc hinc hV₁_inc hV₂_inc hV₂_pos m
      hm_small
  · push Not at hm_small
    exact exists_dyadic_cover_interval hG_le (zero_lt_one.trans hC) ha₃ hG_ram n₃ hlem
      hV₁_cov hV₂_cov m (hbridge.trans hm_small.le) hm

/-- **Large-graph bipartite Erdős–McKay theorem**: for every `C > 0`, there exist `α > 0` and
`N₀ : ℕ` such that every `C`-bipartite-Ramsey graph `G` on `V₁ ⊕ V₂` with `|V₁|, |V₂| ≥ N₀`
realizes every natural number `m ≤ α * |V₁| * |V₂|` as the edge count of an induced subgraph. -/
theorem main_theorem_large.{u, v} {C : ℝ} (hC : 0 < C) :
    ∃ (α : ℝ) (N₀ : ℕ), 0 < α ∧
      ∀ {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂)),
        G ≤ completeBipartiteGraph V₁ V₂ → IsBipartiteRamsey G C →
        N₀ ≤ Fintype.card V₁ → N₀ ≤ Fintype.card V₂ →
        ∀ m : ℕ, (m : ℝ) ≤ α * (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) →
          m ∈ inducedEdgeSizes G := by
  let C' : ℝ := C + 1
  have hC' : 1 < C' := by linarith
  have hC_le : C ≤ C' := by linarith
  obtain ⟨α, N₀, hα, hord⟩ := main_theorem_large_ordered.{0, 0} hC'
  refine ⟨α, N₀, hα, fun {V₁ V₂} _ _ G hG_le hG_ram hV₁ hV₂ m hm ↦ ?_⟩
  let e₁ : Fin (Fintype.card V₁) ≃ V₁ := (Fintype.equivFin V₁).symm
  let e₂ : Fin (Fintype.card V₂) ≃ V₂ := (Fintype.equivFin V₂).symm
  obtain ⟨hG'_le, hG'_ram, hG'_sub⟩ :=
    comap_equiv_transfer_main e₁ e₂ hG_le (hG_ram.mono_const hC_le)
  refine hG'_sub ?_
  rcases le_total (Fintype.card V₂) (Fintype.card V₁) with hle | hle
  · refine hord _ hG'_le hG'_ram (by simpa using hle) (by simpa using hV₁)
      (by simpa using hV₂) m ?_
    simpa [Fintype.card_fin] using hm
  · rw [← inducedEdgeSizes_bipartiteSwap]
    refine hord _ (bipartiteSwap_le_completeBipartiteGraph hG'_le)
      hG'_ram.bipartiteSwap (by simpa using hle) (by simpa using hV₂)
      (by simpa using hV₁) m ?_
    simp only [Fintype.card_fin]
    linarith

/-- **Balanced bipartite Erdős–McKay theorem**: for every `C > 0`, there exists `α > 0` such that
every balanced (`|V₁| = |V₂|`) `C`-bipartite-Ramsey graph `G` on `V₁ ⊕ V₂` realizes every natural
number `m ≤ α * |V₁| * |V₂|` as the edge count of an induced subgraph, with no minimum vertex
bound. -/
theorem main_theorem_balanced {C : ℝ} (hC : 0 < C) :
    ∃ α > 0, ∀ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂)),
      G ≤ completeBipartiteGraph V₁ V₂ → IsBipartiteRamsey G C →
      Fintype.card V₁ = Fintype.card V₂ →
      ∀ m : ℕ, (m : ℝ) ≤ α * (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) →
        m ∈ inducedEdgeSizes G := by
  obtain ⟨α₀, N₀, hα₀, hlarge⟩ := main_theorem_large hC
  let M : ℕ := max N₀ 2
  let α : ℝ := min α₀ (1 / (M : ℝ) ^ 2)
  have hM_pos : (0 : ℝ) < (M : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  have hM_sq_pos : (0 : ℝ) < (M : ℝ) ^ 2 := sq_pos_of_pos hM_pos
  have hα_pos : 0 < α := lt_min hα₀ (div_pos one_pos hM_sq_pos)
  refine ⟨α, hα_pos, fun {V₁ V₂} _ _ G hG_le hG_ram hbal m hm ↦ ?_⟩
  by_cases hN₀ : N₀ ≤ Fintype.card V₂
  · refine hlarge G hG_le hG_ram (hbal.symm ▸ hN₀) hN₀ m ?_
    have hα_le : α ≤ α₀ := min_le_left _ _
    have hmul : α * (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) ≤
        α₀ * (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) := by
      have h1 : α * (Fintype.card V₁ : ℝ) ≤ α₀ * (Fintype.card V₁ : ℝ) :=
        mul_le_mul_of_nonneg_right hα_le (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
    exact hm.trans hmul
  · push Not at hN₀
    have hlt_max : Fintype.card V₂ < M := lt_of_lt_of_le hN₀ (le_max_left _ _)
    have hm_lt1 : (m : ℝ) < 1 := by
      have hα_le : α ≤ 1 / (M : ℝ) ^ 2 := min_le_right _ _
      have hsq : (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) < (M : ℝ) ^ 2 := by
        rw [hbal, ← sq]
        have hcast : (Fintype.card V₂ : ℝ) < (M : ℝ) := by exact_mod_cast hlt_max
        have : (Fintype.card V₂ : ℝ) * (Fintype.card V₂ : ℝ) < (M : ℝ) * (M : ℝ) :=
          mul_lt_mul'' hcast hcast (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        simpa [sq] using this
      have hinv_pos : (0 : ℝ) < 1 / (M : ℝ) ^ 2 := div_pos one_pos hM_sq_pos
      calc (m : ℝ) ≤ α * (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) := hm
        _ = α * ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ)) := mul_assoc _ _ _
        _ ≤ (1 / (M : ℝ) ^ 2) * ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ)) :=
            mul_le_mul_of_nonneg_right hα_le (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        _ < (1 / (M : ℝ) ^ 2) * (M : ℝ) ^ 2 :=
            mul_lt_mul_of_pos_left hsq hinv_pos
        _ = 1 := by field_simp
    have hm0 : m = 0 := by
      have hm_lt1' : m < 1 := by exact_mod_cast hm_lt1
      omega
    subst hm0
    exact zero_mem_inducedEdgeSizes G

/-- **Main Theorem (`\ref{main-theorem}`, repaired with lower-part size threshold)**: for every
`C > 0`, there exist `α > 0` and `n₀ : ℕ` such that every `C`-bipartite-Ramsey graph `G` on
`V₁ ⊕ V₂` with `n₀ ≤ Fintype.card V₁` and `n₀ ≤ Fintype.card V₂` realizes every natural number
`m ≤ α * |V₁| * |V₂|` as the number of edges of an induced subgraph of `G`. -/
theorem main_theorem {C : ℝ} (hC : 0 < C) :
    ∃ (α : ℝ) (n₀ : ℕ), 0 < α ∧
      ∀ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂)),
        G ≤ completeBipartiteGraph V₁ V₂ → IsBipartiteRamsey G C →
        n₀ ≤ Fintype.card V₁ → n₀ ≤ Fintype.card V₂ →
        ∀ m : ℕ, (m : ℝ) ≤ α * (Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) →
          m ∈ inducedEdgeSizes G :=
  main_theorem_large hC

end MainTheorem

/-! ### 2. Joint Intended-Domain Satisfiability Check -/

section NonVacuity

/-- Joint satisfiability check on the concrete `1`-bipartite-Ramsey graph
`bipartiteRamseyWitness` on `Fin 4 ⊕ Fin 4`: it satisfies `G ≤ completeBipartiteGraph`,
`IsBipartiteRamsey G 1`, `|Fin 4| = |Fin 4|`, and realizes edge counts `8` and `0` in
`inducedEdgeSizes bipartiteRamseyWitness`. -/
theorem main_theorem_witness_check :
    bipartiteRamseyWitness ≤ completeBipartiteGraph (Fin 4) (Fin 4) ∧
      IsBipartiteRamsey bipartiteRamseyWitness 1 ∧
      Fintype.card (Fin 4) = Fintype.card (Fin 4) ∧
      8 ∈ inducedEdgeSizes bipartiteRamseyWitness ∧
      0 ∈ inducedEdgeSizes bipartiteRamseyWitness :=
  ⟨bipartiteRamseyWitness_le_completeBipartiteGraph,
    bipartiteRamseyWitness_isBipartiteRamsey,
    rfl,
    bipartiteRamseyWitness_edgeCount_and_density.2.2,
    zero_mem_inducedEdgeSizes bipartiteRamseyWitness⟩

end NonVacuity

end Papers.arxiv_2207_12874
