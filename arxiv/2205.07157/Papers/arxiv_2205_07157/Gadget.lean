module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bradshaw, "Separating the Online and
   Offline DP-Chromatic Numbers", arXiv:2205.07157, https://arxiv.org/abs/2205.07157, DOI:
   https://doi.org/10.37236/11548. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Paintability

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Pigeonhole

/-!
# Parameter $k$, Non-Choosable $K_{t, k^t}$, Gadget $H_t$, and Main Graph $G_t$

Defines the main parameters and graph constructions from Peter Bradshaw, *Separating the Online
and Offline DP-Chromatic Numbers*, and establishes the non-choosability of $K_{t, k^t}$ and the
non-paintability of the gadget $H_t$ under standard Lean axioms:

1. **Parameter `kVal`**: `kVal t = 2 ^ (8 * t ^ 3)` and basic inequalities for `1 ≤ t`.
2. **Bipartite obstruction**: `bipartiteTokens t k` on
   `completeBipartiteGraph (Fin t) (Fin (k ^ t))`, vertex degree formulas, and
   non-`bipartiteTokens`-choosability of $K_{t, k^t}$.
3. **Gadget `gadgetGraph` ($H_t$) and `gadgetSizes` ($h$)**: the $(t + 1) k^t$ cliques $K^\ell$
   of size $t + 1$ joined to $t(t + 1)$ independent vertices $X$, together with the specialization
   `hGraph t` and `hSizes t` at `k = kVal t`.
4. **Non-paintability of $H_t$**: `not_isPaintable_gadgetGraph` and `not_isPaintable_hGraph`,
   showing that Lister forces an uncolored $K_{t, k^t}$ subgraph in $t$ rounds when each vertex
   $v \in V(H_t)$ begins with $h(v) + t - 1$ tokens.
5. **Main graph `mainGraph` ($G_t$)**: $k^{k - 2t}$ copies of $H_t$ indexed by `CopyTuple t`
   together with $k - 2t$ global neighbors adjacent to every clique vertex in every copy, and the
   canonical induced embedding `copyEmbedding t τ : hGraph t ↪g mainGraph t`.

## Main declarations

* `kVal`, `kVal_def`, `two_mul_lt_kVal`, `le_kVal`.
* `bipartiteTokens`, `degree_completeBipartiteGraph_inl`, `degree_completeBipartiteGraph_inr`,
  `not_isFuncChoosable_completeBipartiteGraph`, `not_isFuncChoosable_completeBipartiteGraph_kVal`.
* `GadgetCliqueIdx`, `GadgetU`, `GadgetX`, `GadgetVertex`, `gadgetGraph`, `gadgetSizes`,
  `hGraph`, `hSizes`, `hSizes_inl`, `hSizes_inr`, `hSizes_add_sub_one_inl`,
  `hSizes_add_sub_one_inr`.
* `not_isPaintable_gadgetGraph`, `not_isPaintable_hGraph`.
* `CopyTuple`, `MainVertex`, `mainGraph`, `copyEmbedding`, `copyEmbedding_apply`.

## Source correspondence

Formalized from `arXiv:2205.07157` (`DP_DPP_9-19.tex`):
* `DP_DPP_9-19.tex:119-120` — `kVal`, `bipartiteTokens`.
*  (`DP_DPP_9-19.tex:122-128`) — `not_isFuncChoosable_completeBipartiteGraph`,
  `not_isFuncChoosable_completeBipartiteGraph_kVal`.
* `DP_DPP_9-19.tex:133` — `gadgetGraph`, `gadgetSizes`, `hGraph`, `hSizes`.
*  (`DP_DPP_9-19.tex:136-144`) — `not_isPaintable_gadgetGraph`,
  `not_isPaintable_hGraph`.
* `DP_DPP_9-19.tex:183` — `CopyTuple`, `MainVertex`, `mainGraph`, `copyEmbedding`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_07157

open SimpleGraph

/-! ### 1. Parameter $k = 2^{8t^3}$ and Arithmetic Bounds -/

section Parameter

/-- The scale parameter $k(t) = 2^{8 t^3}$ used in the construction of $H_t$ and $G_t$. -/
def kVal (t : ℕ) : ℕ :=
  2 ^ (8 * t ^ 3)

/-- Definitional expansion of `kVal`. -/
theorem kVal_def (t : ℕ) : kVal t = 2 ^ (8 * t ^ 3) := by
  rfl

/-- `kVal t` is strictly positive for all `t`. -/
theorem kVal_pos (t : ℕ) : 0 < kVal t := by
  rw [kVal_def]
  exact Nat.pow_pos (by decide)

/-- `1 ≤ kVal t` for all `t`. -/
theorem one_le_kVal (t : ℕ) : 1 ≤ kVal t :=
  kVal_pos t

/-- For every `t : ℕ`, `2 * t < kVal t`. -/
theorem two_mul_lt_kVal (t : ℕ) : 2 * t < kVal t := by
  rw [kVal_def]
  rcases Nat.eq_zero_or_pos t with rfl | _
  · decide
  · have hpow : t ≤ t ^ 3 := Nat.le_self_pow (by decide) t
    have hle : 2 * t ≤ 8 * t ^ 3 := by omega
    exact (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_right (by decide) hle)

/-- For every `t : ℕ`, `t ≤ kVal t`. -/
theorem le_kVal (t : ℕ) : t ≤ kVal t := by
  have hlt := two_mul_lt_kVal t
  omega

/-- For every `t : ℕ`, `0 < kVal t - 2 * t`. -/
theorem kVal_sub_two_mul_pos (t : ℕ) : 0 < kVal t - 2 * t := by
  have hlt := two_mul_lt_kVal t
  omega

/-- For every `t : ℕ`, `0 < kVal t - t + 1`. -/
theorem kVal_sub_add_one_pos (t : ℕ) : 0 < kVal t - t + 1 := by
  have hlt := two_mul_lt_kVal t
  omega

/-- For every `t : ℕ`, `(kVal t - t + 1) - (kVal t - 2 * t) = t + 1`. -/
theorem kVal_sub_add_one_sub_eq (t : ℕ) :
    (kVal t - t + 1) - (kVal t - 2 * t) = t + 1 := by
  have hlt := two_mul_lt_kVal t
  omega

/-- For every `t : ℕ`, `(kVal t - t + 1) + t - 1 = kVal t`. -/
theorem kVal_sub_add_one_add_sub_one_eq (t : ℕ) :
    (kVal t - t + 1) + t - 1 = kVal t := by
  have hle := le_kVal t
  omega

end Parameter

/-! ### 2. Bipartite Obstruction $K_{t, k^t}$ -/

section BipartiteObstruction

/-- Token assignment $g : V(K_{t, k^t}) \to \mathbb{N}$ giving $k$ tokens to each of the $t$
left vertices (of degree $k^t$) and $t$ tokens to each of the $k^t$ right vertices (of degree
$t$). -/
def bipartiteTokens (t k : ℕ) : Fin t ⊕ Fin (k ^ t) → ℕ
  | .inl _ => k
  | .inr _ => t

/-- Definitional expansion of `bipartiteTokens`. -/
theorem bipartiteTokens_def (t k : ℕ) :
    bipartiteTokens t k = Sum.elim (fun _ ↦ k) (fun _ ↦ t) := by
  funext v
  cases v <;> rfl

@[simp, grind =]
theorem bipartiteTokens_inl (t k : ℕ) (i : Fin t) : bipartiteTokens t k (.inl i) = k := by
  rfl

@[simp, grind =]
theorem bipartiteTokens_inr (t k : ℕ) (u : Fin (k ^ t)) : bipartiteTokens t k (.inr u) = t := by
  rfl

/-- Each left vertex of `completeBipartiteGraph (Fin t) (Fin (k ^ t))` has degree `k ^ t`. -/
theorem degree_completeBipartiteGraph_inl (t k : ℕ) (i : Fin t)
    [Fintype ((completeBipartiteGraph (Fin t) (Fin (k ^ t))).neighborSet (.inl i))] :
    (completeBipartiteGraph (Fin t) (Fin (k ^ t))).degree (.inl i) = k ^ t := by
  rw [← card_neighborSet_eq_degree]
  let e : ((completeBipartiteGraph (Fin t) (Fin (k ^ t))).neighborSet (.inl i)) ≃ Fin (k ^ t) :=
    { toFun := fun ⟨x, hx⟩ ↦ match x with
        | .inl _ => False.elim (by simp [mem_neighborSet, completeBipartiteGraph_adj] at hx)
        | .inr u => u
      invFun := fun u ↦ ⟨.inr u, by simp [mem_neighborSet, completeBipartiteGraph_adj]⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        cases x with
        | inl _ => simp [mem_neighborSet, completeBipartiteGraph_adj] at hx
        | inr _ => rfl
      right_inv := fun _ ↦ rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_fin (k ^ t))

/-- Each right vertex of `completeBipartiteGraph (Fin t) (Fin (k ^ t))` has degree `t`. -/
theorem degree_completeBipartiteGraph_inr (t k : ℕ) (u : Fin (k ^ t))
    [Fintype ((completeBipartiteGraph (Fin t) (Fin (k ^ t))).neighborSet (.inr u))] :
    (completeBipartiteGraph (Fin t) (Fin (k ^ t))).degree (.inr u) = t := by
  rw [← card_neighborSet_eq_degree]
  let e : ((completeBipartiteGraph (Fin t) (Fin (k ^ t))).neighborSet (.inr u)) ≃ Fin t :=
    { toFun := fun ⟨x, hx⟩ ↦ match x with
        | .inl i => i
        | .inr _ => False.elim (by simp [mem_neighborSet, completeBipartiteGraph_adj] at hx)
      invFun := fun i ↦ ⟨.inl i, by simp [mem_neighborSet, completeBipartiteGraph_adj]⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        cases x with
        | inl _ => rfl
        | inr _ => simp [mem_neighborSet, completeBipartiteGraph_adj] at hx
      right_inv := fun _ ↦ rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_fin t)

/-- The complete bipartite graph $K_{t, k^t}$ is not `bipartiteTokens t k`-choosable. -/
theorem not_isFuncChoosable_completeBipartiteGraph (t k : ℕ) :
    ¬ (completeBipartiteGraph (Fin t) (Fin (k ^ t))).IsFuncChoosable (bipartiteTokens t k) := by
  classical
  intro hfc
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hpos : 1 ≤ bipartiteTokens 0 k (.inr ⟨0, by simp⟩) :=
      hfc.one_le (.inr ⟨0, by simp⟩)
    rw [bipartiteTokens_inr] at hpos
    omega
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hpos : 1 ≤ bipartiteTokens t 0 (.inl ⟨0, ht⟩) :=
        hfc.one_le (.inl ⟨0, ht⟩)
      rw [bipartiteTokens_inl] at hpos
      omega
    · let e : Fin (k ^ t) ≃ (Fin t → Fin k) := finFunctionFinEquiv.symm
      let L : Fin t ⊕ Fin (k ^ t) → Finset ℕ
        | .inl i => Finset.univ.image (fun a : Fin k ↦ k * i.val + a.val)
        | .inr u => Finset.univ.image (fun i : Fin t ↦ k * i.val + (e u i).val)
      have hL : ∀ v, bipartiteTokens t k v ≤ (L v).card := by
        rintro (i | u)
        · have hinj : Function.Injective (fun a : Fin k ↦ k * i.val + a.val) := by
            intro a₁ a₂ ha
            dsimp only at ha
            exact Fin.ext (by omega)
          rw [bipartiteTokens_inl, Finset.card_image_of_injective _ hinj, Finset.card_univ,
            Fintype.card_fin]
        · have hinj : Function.Injective (fun i : Fin t ↦ k * i.val + (e u i).val) := by
            intro i₁ i₂ hi
            dsimp only at hi
            have h1 : (k * i₁.val + (e u i₁).val) / k = i₁.val := by
              rw [Nat.mul_add_div hk, Nat.div_eq_of_lt (e u i₁).isLt, add_zero]
            have h2 : (k * i₂.val + (e u i₂).val) / k = i₂.val := by
              rw [Nat.mul_add_div hk, Nat.div_eq_of_lt (e u i₂).isLt, add_zero]
            exact Fin.ext (by rw [← h1, ← h2, congrArg (· / k) hi])
          rw [bipartiteTokens_inr, Finset.card_image_of_injective _ hinj, Finset.card_univ,
            Fintype.card_fin]
      obtain ⟨c, hcL, hcAdj⟩ := (isFuncChoosable_iff.mp hfc) L hL
      have hpick : ∀ i : Fin t, ∃ a : Fin k, k * i.val + a.val = c (.inl i) := by
        intro i
        simpa [L] using hcL (.inl i)
      let f : Fin t → Fin k := fun i ↦ (hpick i).choose
      have hf : ∀ i : Fin t, k * i.val + (f i).val = c (.inl i) :=
        fun i ↦ (hpick i).choose_spec
      let u : Fin (k ^ t) := e.symm f
      have hu : ∃ i : Fin t, k * i.val + (e u i).val = c (.inr u) := by
        simpa [L] using hcL (.inr u)
      obtain ⟨i, hi⟩ := hu
      have heu : e u i = f i := by
        simp [u]
      have hcol : c (.inl i) = c (.inr u) := by
        rw [← hf i, ← hi, heu]
      have hadj : (completeBipartiteGraph (Fin t) (Fin (k ^ t))).Adj (.inl i) (.inr u) := by
        simp [completeBipartiteGraph_adj]
      exact hcAdj hadj hcol

/-- Specialization of `not_isFuncChoosable_completeBipartiteGraph` at `k = kVal t`. -/
theorem not_isFuncChoosable_completeBipartiteGraph_kVal (t : ℕ) :
    ¬ (completeBipartiteGraph (Fin t) (Fin ((kVal t) ^ t))).IsFuncChoosable
      (bipartiteTokens t (kVal t)) :=
  not_isFuncChoosable_completeBipartiteGraph t (kVal t)

end BipartiteObstruction

/-! ### 3. Gadget Graph $H_t$ and Size Function $h$ -/

section Gadget

/-- Index type for the `(t + 1) * k ^ t` cliques $K^\ell \cong K_{t+1}$ in the gadget $H_t$. -/
abbrev GadgetCliqueIdx (t k : ℕ) : Type :=
  Fin ((t + 1) * k ^ t)

/-- Vertex type of the union $U$ of the cliques $K^\ell$ in $H_t$. -/
abbrev GadgetU (t k : ℕ) : Type :=
  GadgetCliqueIdx t k × Fin (t + 1)

/-- Vertex type of the independent set $X$ of vertices $x_j^i$ in $H_t$. -/
abbrev GadgetX (t : ℕ) : Type :=
  Fin (t + 1) × Fin t

/-- Vertex type $V(H_t) = U \sqcup X$ of the gadget graph $H_t$. -/
abbrev GadgetVertex (t k : ℕ) : Type :=
  GadgetU t k ⊕ GadgetX t

/-- The gadget graph $H_t$ with parameters `(t, k)`: consists of `(t + 1) * k ^ t` disjoint
cliques of size `t + 1` on `GadgetU t k` and an independent set `GadgetX t`, where `(j, i)` in
`GadgetX t` is adjacent to every `(ℓ, j)` in `GadgetU t k`. -/
def gadgetGraph (t k : ℕ) : SimpleGraph (GadgetVertex t k) where
  Adj v w := match v, w with
    | .inl u₁, .inl u₂ => u₁.1 = u₂.1 ∧ u₁.2 ≠ u₂.2
    | .inl u, .inr x => u.2 = x.1
    | .inr x, .inl u => x.1 = u.2
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (u₁ | x₁) (u₂ | x₂) h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h.symm
    · exact h.symm
    · exact h⟩
  loopless := ⟨by
    rintro (u | x) h
    · exact h.2 rfl
    · exact h⟩

@[simp, grind =]
theorem gadgetGraph_adj_inl_inl (t k : ℕ) (u₁ u₂ : GadgetU t k) :
    (gadgetGraph t k).Adj (.inl u₁) (.inl u₂) ↔ u₁.1 = u₂.1 ∧ u₁.2 ≠ u₂.2 :=
  Iff.rfl

@[simp, grind =]
theorem gadgetGraph_adj_inl_inr (t k : ℕ) (u : GadgetU t k) (x : GadgetX t) :
    (gadgetGraph t k).Adj (.inl u) (.inr x) ↔ u.2 = x.1 :=
  Iff.rfl

@[simp, grind =]
theorem gadgetGraph_adj_inr_inl (t k : ℕ) (x : GadgetX t) (u : GadgetU t k) :
    (gadgetGraph t k).Adj (.inr x) (.inl u) ↔ x.1 = u.2 :=
  Iff.rfl

@[simp, grind =]
theorem gadgetGraph_adj_inr_inr (t k : ℕ) (x₁ x₂ : GadgetX t) :
    (gadgetGraph t k).Adj (.inr x₁) (.inr x₂) ↔ False :=
  Iff.rfl

/-- Decidable adjacency relation for `gadgetGraph`. -/
local instance instDecidableRelGadgetGraphAdj (t k : ℕ) :
    DecidableRel (gadgetGraph t k).Adj
  | .inl u₁, .inl u₂ =>
      decidable_of_iff (u₁.1 = u₂.1 ∧ u₁.2 ≠ u₂.2) (gadgetGraph_adj_inl_inl t k u₁ u₂).symm
  | .inl u, .inr x =>
      decidable_of_iff (u.2 = x.1) (gadgetGraph_adj_inl_inr t k u x).symm
  | .inr x, .inl u =>
      decidable_of_iff (x.1 = u.2) (gadgetGraph_adj_inr_inl t k x u).symm
  | .inr _, .inr _ => isFalse (by simp)

/-- The DP-cover size function $h : V(H_t) \to \mathbb{N}$ assigning $t + 1$ on $U$ and
$k - t + 1$ on $X$. -/
def gadgetSizes (t k : ℕ) : GadgetVertex t k → ℕ
  | .inl _ => t + 1
  | .inr _ => k - t + 1

/-- Definitional expansion of `gadgetSizes`. -/
theorem gadgetSizes_def (t k : ℕ) :
    gadgetSizes t k = Sum.elim (fun _ ↦ t + 1) (fun _ ↦ k - t + 1) := by
  funext v
  cases v <;> rfl

@[simp, grind =]
theorem gadgetSizes_inl (t k : ℕ) (u : GadgetU t k) : gadgetSizes t k (.inl u) = t + 1 := by
  rfl

@[simp, grind =]
theorem gadgetSizes_inr (t k : ℕ) (x : GadgetX t) : gadgetSizes t k (.inr x) = k - t + 1 := by
  rfl

/-- The paper's gadget graph $H_t$ specialized at `k = kVal t`. -/
abbrev hGraph (t : ℕ) : SimpleGraph (GadgetVertex t (kVal t)) :=
  gadgetGraph t (kVal t)

/-- The paper's list-size function $h : V(H_t) \to \mathbb{N}$ specialized at `k = kVal t`. -/
abbrev hSizes (t : ℕ) : GadgetVertex t (kVal t) → ℕ :=
  gadgetSizes t (kVal t)

/-- Value of `hSizes t` on a clique vertex `.inl u`. -/
theorem hSizes_inl (t : ℕ) (u : GadgetU t (kVal t)) : hSizes t (.inl u) = t + 1 := by
  rfl

/-- Value of `hSizes t` on a vertex `.inr x`. -/
theorem hSizes_inr (t : ℕ) (x : GadgetX t) : hSizes t (.inr x) = kVal t - t + 1 := by
  rfl

/-- For any clique vertex `.inl u`, `hSizes t (.inl u) + t - 1 = 2 * t`. -/
theorem hSizes_add_sub_one_inl (t : ℕ) (u : GadgetU t (kVal t)) :
    hSizes t (.inl u) + t - 1 = 2 * t := by
  rw [hSizes_inl]
  omega

/-- For every `t : ℕ` and any vertex `.inr x`, `hSizes t (.inr x) + t - 1 = kVal t`. -/
theorem hSizes_add_sub_one_inr (t : ℕ) (x : GadgetX t) :
    hSizes t (.inr x) + t - 1 = kVal t := by
  rw [hSizes_inr]
  exact kVal_sub_add_one_add_sub_one_eq t

end Gadget

/-! ### 4. Non-Paintability of $H_t$ -/

section GadgetNonPaintable

private lemma not_isPaintable_gadgetGraph_aux {t k : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) :
    ∀ (r m : ℕ) (W : Set (GadgetVertex t k)) (f : GadgetVertex t k → ℕ),
      m + r = t →
      (∀ x : GadgetX t, (.inr x : GadgetVertex t k) ∈ W) →
      (∀ x : GadgetX t, f (.inr x) = k) →
      (∀ u : GadgetU t k, (.inl u : GadgetVertex t k) ∈ W → f (.inl u) = 2 * t - m) →
      (∀ ℓ : GadgetCliqueIdx t k, ∃ S : Finset (Fin (t + 1)),
        (t + 1) - m ≤ S.card ∧ ∀ j ∈ S, (.inl (ℓ, j) : GadgetVertex t k) ∈ W) →
      ¬ ((gadgetGraph t k).induce W).IsPaintable (fun v : W ↦ f v.1) := by
  classical
  intro r
  induction r with
  | zero =>
    intro m W f hm hX_mem hX_tok hU_tok hClique hp
    have hm_eq : m = t := by omega
    have hExists : ∀ ℓ : GadgetCliqueIdx t k,
        ∃ j : Fin (t + 1), (.inl (ℓ, j) : GadgetVertex t k) ∈ W := by
      intro ℓ
      obtain ⟨S, hScard, hSmem⟩ := hClique ℓ
      have hpos : 0 < S.card := by omega
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
      exact ⟨j, hSmem j hj⟩
    let pickJ : GadgetCliqueIdx t k → Fin (t + 1) := fun ℓ ↦ (hExists ℓ).choose
    have hpickJ : ∀ ℓ : GadgetCliqueIdx t k, (.inl (ℓ, pickJ ℓ) : GadgetVertex t k) ∈ W :=
      fun ℓ ↦ (hExists ℓ).choose_spec
    have hmul : Fintype.card (Fin (t + 1)) * k ^ t ≤ Fintype.card (GadgetCliqueIdx t k) := by
      simp
    obtain ⟨jStar, hjStar⟩ :=
      Fintype.exists_le_card_fiber_of_mul_le_card pickJ hmul
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hjStar
    have hcard_S : Fintype.card (Fin (k ^ t)) = Fintype.card S := by
      simp [Fintype.card_coe, hScard]
    let eS : Fin (k ^ t) ≃ S := Fintype.equivOfCardEq hcard_S
    let embIdx : Fin (k ^ t) → GadgetCliqueIdx t k := fun u ↦ (eS u).1
    have hembIdx_inj : Function.Injective embIdx :=
      Subtype.val_injective.comp eS.injective
    have hembIdx_mem : ∀ u : Fin (k ^ t),
        (.inl (embIdx u, jStar) : GadgetVertex t k) ∈ W := by
      intro u
      have hmem : embIdx u ∈ S := (eS u).2
      have hfilt := hSsub hmem
      have hpick_eq : pickJ (embIdx u) = jStar := (Finset.mem_filter.mp hfilt).2
      rw [← hpick_eq]
      exact hpickJ (embIdx u)
    let embFun : Fin t ⊕ Fin (k ^ t) → W
      | .inl i => ⟨.inr (jStar, i), hX_mem (jStar, i)⟩
      | .inr u => ⟨.inl (embIdx u, jStar), hembIdx_mem u⟩
    have hembFun_inj : Function.Injective embFun := by
      rintro (i₁ | u₁) (i₂ | u₂) h
      · have h2 := Sum.inr.inj (Subtype.ext_iff.mp h)
        exact congrArg Sum.inl (congrArg Prod.snd h2)
      · exact False.elim (Sum.inl_ne_inr (Subtype.ext_iff.mp h).symm)
      · exact False.elim (Sum.inl_ne_inr (Subtype.ext_iff.mp h))
      · have h2 := Sum.inl.inj (Subtype.ext_iff.mp h)
        exact congrArg Sum.inr (hembIdx_inj (congrArg Prod.fst h2))
    have hembFun_adj : ∀ a b : Fin t ⊕ Fin (k ^ t),
        ((gadgetGraph t k).induce W).Adj (embFun a) (embFun b) ↔
          (completeBipartiteGraph (Fin t) (Fin (k ^ t))).Adj a b := by
      rintro (i₁ | u₁) (i₂ | u₂)
      · simp [embFun, completeBipartiteGraph_adj]
      · simp [embFun, completeBipartiteGraph_adj]
      · simp [embFun, completeBipartiteGraph_adj]
      · simp [embFun, completeBipartiteGraph_adj, hembIdx_inj.eq_iff]
    let emb : completeBipartiteGraph (Fin t) (Fin (k ^ t)) ↪g (gadgetGraph t k).induce W :=
      { toFun := embFun
        inj' := hembFun_inj
        map_rel_iff' := hembFun_adj _ _ }
    have hfc : (completeBipartiteGraph (Fin t) (Fin (k ^ t))).IsFuncChoosable
        ((fun v : W ↦ f v.1) ∘ emb) :=
      emb.isFuncChoosable_comp hp.isFuncChoosable
    have htok : ((fun v : W ↦ f v.1) ∘ emb) = bipartiteTokens t k := by
      funext w
      cases w with
      | inl i => exact hX_tok (jStar, i)
      | inr u =>
        change f (.inl (embIdx u, jStar)) = t
        rw [hU_tok (embIdx u, jStar) (hembIdx_mem u), hm_eq]
        omega
    rw [htok] at hfc
    exact not_isFuncChoosable_completeBipartiteGraph t k hfc
  | succ r' ih =>
    intro m W f hm hX_mem hX_tok hU_tok hClique
    let U : Set (GadgetVertex t k) :=
      {v : GadgetVertex t k | v ∈ W ∧ ∃ u : GadgetU t k, v = .inl u}
    have hUW : U ⊆ W := fun _ hv ↦ hv.1
    have hk_pos : 0 < k := by omega
    have hidx_pos : 0 < (t + 1) * k ^ t :=
      Nat.mul_pos (Nat.succ_pos t) (Nat.pow_pos hk_pos)
    let ℓ₀ : GadgetCliqueIdx t k := ⟨0, hidx_pos⟩
    have hU_ne : U.Nonempty := by
      obtain ⟨S, hScard, hSmem⟩ := hClique ℓ₀
      have hpos : 0 < S.card := by omega
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hpos
      exact ⟨.inl (ℓ₀, j₀), hSmem j₀ hj₀, ⟨(ℓ₀, j₀), rfl⟩⟩
    refine not_isPaintable_induce_of_exists_move U hUW hU_ne fun I hIU hI_indep ↦ ?_
    refine ih (m + 1) (W \ I) (paintNextTokens U f) (by omega) ?_ ?_ ?_ ?_
    · intro x
      refine ⟨hX_mem x, fun hxI ↦ ?_⟩
      obtain ⟨_, u, hu⟩ := hIU hxI
      exact Sum.inl_ne_inr hu.symm
    · intro x
      have hxU : (.inr x : GadgetVertex t k) ∉ U := by
        rintro ⟨_, u, hu⟩
        exact Sum.inl_ne_inr hu.symm
      rw [paintNextTokens_of_not_mem hxU, hX_tok x]
    · intro u hu
      have huU : (.inl u : GadgetVertex t k) ∈ U := ⟨hu.1, u, rfl⟩
      rw [paintNextTokens_of_mem huU, hU_tok u hu.1]
      omega
    · intro ℓ
      obtain ⟨S, hScard, hSmem⟩ := hClique ℓ
      let S' : Finset (Fin (t + 1)) :=
        S.filter (fun j : Fin (t + 1) ↦ (.inl (ℓ, j) : GadgetVertex t k) ∉ I)
      let C : Finset (Fin (t + 1)) :=
        S.filter (fun j : Fin (t + 1) ↦ (.inl (ℓ, j) : GadgetVertex t k) ∈ I)
      have hsub : S ⊆ S' ∪ C := by
        intro j hj
        by_cases hjI : (.inl (ℓ, j) : GadgetVertex t k) ∈ I
        · exact Finset.mem_union_right S' (Finset.mem_filter.mpr ⟨hj, hjI⟩)
        · exact Finset.mem_union_left C (Finset.mem_filter.mpr ⟨hj, hjI⟩)
      have hC_le : C.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ ?_
        by_contra hne
        have h₁I : (.inl (ℓ, j₁) : GadgetVertex t k) ∈ I := (Finset.mem_filter.mp hj₁).2
        have h₂I : (.inl (ℓ, j₂) : GadgetVertex t k) ∈ I := (Finset.mem_filter.mp hj₂).2
        have hne_v : (.inl (ℓ, j₁) : GadgetVertex t k) ≠ .inl (ℓ, j₂) := by
          intro heq
          exact hne (congrArg Prod.snd (Sum.inl.inj heq))
        have hadj : (gadgetGraph t k).Adj (.inl (ℓ, j₁)) (.inl (ℓ, j₂)) := ⟨rfl, hne⟩
        exact hI_indep h₁I h₂I hne_v hadj
      have hcard_le : S.card ≤ S'.card + C.card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le S' C)
      refine ⟨S', by omega, fun j hj ↦ ?_⟩
      have hj' := Finset.mem_filter.mp hj
      exact ⟨hSmem j hj'.1, hj'.2⟩

/-- For `1 ≤ t` and `t ≤ k`, the gadget graph `gadgetGraph t k` is not
`(fun v ↦ gadgetSizes t k v + t - 1)`-paintable. -/
theorem not_isPaintable_gadgetGraph {t k : ℕ} (ht : 1 ≤ t) (htk : t ≤ k) :
    ¬ (gadgetGraph t k).IsPaintable (fun v ↦ gadgetSizes t k v + t - 1) := by
  intro hp
  have h1 := isPaintable_induce_univ_iff.mpr hp
  refine not_isPaintable_gadgetGraph_aux ht htk t 0 Set.univ
    (fun v ↦ gadgetSizes t k v + t - 1) (zero_add t)
    (fun _ ↦ trivial)
    (fun x ↦ by rw [gadgetSizes_inr]; omega)
    (fun u _ ↦ by rw [gadgetSizes_inl]; omega)
    (fun ℓ ↦ ⟨Finset.univ, by simp, fun _ _ ↦ trivial⟩)
    h1

/-- For `1 ≤ t`, the gadget graph `hGraph t` is not `(fun v ↦ hSizes t v + t - 1)`-paintable. -/
theorem not_isPaintable_hGraph {t : ℕ} (ht : 1 ≤ t) :
    ¬ (hGraph t).IsPaintable (fun v ↦ hSizes t v + t - 1) :=
  not_isPaintable_gadgetGraph ht (le_kVal t)

end GadgetNonPaintable

/-! ### 5. Main Graph $G_t$ and Copy Embeddings -/

section MainGraph

/-- Indexing type `[k]^(k - 2t)` for the `k ^ (k - 2t)` copies of $H_t$ in $G_t$. -/
abbrev CopyTuple (t : ℕ) : Type :=
  Fin (kVal t - 2 * t) → Fin (kVal t)

/-- Vertex type of the main graph $G_t$, consisting of `k ^ (k - 2t)` disjoint copies of $H_t$
together with `k - 2t` global vertices $y_1, \dots, y_{k - 2t}$. -/
abbrev MainVertex (t : ℕ) : Type :=
  (CopyTuple t × GadgetVertex t (kVal t)) ⊕ Fin (kVal t - 2 * t)

/-- The main graph $G_t$: consists of `k ^ (k - 2t)` disjoint copies of $H_t$ indexed by
`CopyTuple t`, together with `k - 2t` vertices adjacent to all `.inl`-vertices (the union
$\tilde{U}$) across every copy of $H_t$. -/
def mainGraph (t : ℕ) : SimpleGraph (MainVertex t) where
  Adj a b := match a, b with
    | .inl (τ₁, v₁), .inl (τ₂, v₂) => τ₁ = τ₂ ∧ (hGraph t).Adj v₁ v₂
    | .inl (_, v), .inr _ => v.isLeft = true
    | .inr _, .inl (_, v) => v.isLeft = true
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (⟨τ₁, v₁⟩ | y₁) (⟨τ₂, v₂⟩ | y₂) h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (⟨τ, v⟩ | y) h
    · exact (hGraph t).loopless.irrefl v h.2
    · exact h⟩

@[simp, grind =]
theorem mainGraph_adj_inl_inl (t : ℕ) (p₁ p₂ : CopyTuple t × GadgetVertex t (kVal t)) :
    (mainGraph t).Adj (.inl p₁) (.inl p₂) ↔ p₁.1 = p₂.1 ∧ (hGraph t).Adj p₁.2 p₂.2 :=
  Iff.rfl

theorem mainGraph_adj_inl_inr (t : ℕ) (p : CopyTuple t × GadgetVertex t (kVal t))
    (y : Fin (kVal t - 2 * t)) :
    (mainGraph t).Adj (.inl p) (.inr y) ↔ p.2.isLeft = true :=
  Iff.rfl

theorem mainGraph_adj_inr_inl (t : ℕ) (y : Fin (kVal t - 2 * t))
    (p : CopyTuple t × GadgetVertex t (kVal t)) :
    (mainGraph t).Adj (.inr y) (.inl p) ↔ p.2.isLeft = true :=
  Iff.rfl

@[simp, grind =]
theorem mainGraph_adj_inl_inl_inr (t : ℕ) (τ : CopyTuple t) (u : GadgetU t (kVal t))
    (y : Fin (kVal t - 2 * t)) :
    (mainGraph t).Adj (.inl (τ, .inl u)) (.inr y) ↔ True :=
  iff_true_intro rfl

@[simp, grind =]
theorem mainGraph_adj_inl_inr_inr (t : ℕ) (τ : CopyTuple t) (x : GadgetX t)
    (y : Fin (kVal t - 2 * t)) :
    (mainGraph t).Adj (.inl (τ, .inr x)) (.inr y) ↔ False :=
  iff_false_intro Bool.false_ne_true

@[simp, grind =]
theorem mainGraph_adj_inr_inl_inl (t : ℕ) (y : Fin (kVal t - 2 * t)) (τ : CopyTuple t)
    (u : GadgetU t (kVal t)) :
    (mainGraph t).Adj (.inr y) (.inl (τ, .inl u)) ↔ True :=
  iff_true_intro rfl

@[simp, grind =]
theorem mainGraph_adj_inr_inl_inr (t : ℕ) (y : Fin (kVal t - 2 * t)) (τ : CopyTuple t)
    (x : GadgetX t) :
    (mainGraph t).Adj (.inr y) (.inl (τ, .inr x)) ↔ False :=
  iff_false_intro Bool.false_ne_true

@[simp, grind =]
theorem mainGraph_adj_inr_inr (t : ℕ) (y₁ y₂ : Fin (kVal t - 2 * t)) :
    (mainGraph t).Adj (.inr y₁) (.inr y₂) ↔ False :=
  Iff.rfl

/-- Decidable adjacency relation for `mainGraph`. -/
local instance instDecidableRelMainGraphAdj (t : ℕ) :
    DecidableRel (mainGraph t).Adj
  | .inl (τ₁, v₁), .inl (τ₂, v₂) =>
      let _ := instDecidableRelGadgetGraphAdj t (kVal t)
      decidable_of_iff (τ₁ = τ₂ ∧ (hGraph t).Adj v₁ v₂)
        (mainGraph_adj_inl_inl t (τ₁, v₁) (τ₂, v₂)).symm
  | .inl p, .inr y =>
      decidable_of_iff (p.2.isLeft = true) (mainGraph_adj_inl_inr t p y).symm
  | .inr y, .inl p =>
      decidable_of_iff (p.2.isLeft = true) (mainGraph_adj_inr_inl t y p).symm
  | .inr _, .inr _ => isFalse (by simp)

/-- The canonical induced subgraph embedding of `hGraph t` ($H_t$) into `mainGraph t` ($G_t$)
at copy index `τ : CopyTuple t`. -/
def copyEmbedding (t : ℕ) (τ : CopyTuple t) : hGraph t ↪g mainGraph t where
  toFun v := .inl (τ, v)
  inj' _ _ h := (Prod.mk.inj (Sum.inl.inj h)).2
  map_rel_iff' := by
    intro v₁ v₂
    change (mainGraph t).Adj (.inl (τ, v₁)) (.inl (τ, v₂)) ↔ (hGraph t).Adj v₁ v₂
    rw [mainGraph_adj_inl_inl]
    simp

@[simp, grind =]
theorem copyEmbedding_apply (t : ℕ) (τ : CopyTuple t) (v : GadgetVertex t (kVal t)) :
    copyEmbedding t τ v = .inl (τ, v) := by
  rfl

end MainGraph

end Papers.arxiv_2205_07157
