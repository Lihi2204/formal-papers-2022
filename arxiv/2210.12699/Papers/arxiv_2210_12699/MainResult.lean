module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphael Steiner, "Subdigraphs of prescribed
   size and out‐degree", arXiv:2210.12699, https://arxiv.org/abs/2210.12699v1, DOI:
   https://doi.org/10.1002/jgt.23016. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2210_12699.IteratedTournament

/-!
# Vertex-Deleted Tournaments, Asymptotic Out-Degree Upper Bound, and Alon's Splitting Problem

This module completes the formalization of Raphael Steiner's note on subdigraphs of prescribed
size and out-degree under standard Lean axioms, deducing the main asymptotic tournament theorem,
the negative resolution of Alon's digraph-splitting problem, and the logarithmic lower bound on
the gap `s / 2 - d(s)` for Alon's extremal function from the iterated tournament bound established
in `Papers.arxiv_2210_12699.IteratedTournament`:

1. **Subdigraph monotonicity and vertex-deleted tournaments (`steinerDeletedTournament`)**:
   - `subgraph_le_induceSubgraph` and `subgraph_minOutDegree_le_induceSubgraph`: for any finite
     digraph `D` and subdigraph `H : D.Subgraph`, `H.minOutDegree` is bounded above by the minimum
     out-degree of `D.induceSubgraph H.verts`.
   - `steinerDeletedTournament k` (`D_k` on `Fin (2 * ((3 ^ k - 1) / 2))`), obtained by deleting
     `fun _ ↦ 0` from `steinerTournament k` and transporting along `Fintype.equivOfCardEq`.
   - `isTournament_steinerDeletedTournament`, `minOutDegree_steinerDeletedTournament` (exact
     minimum out-degree `(3 ^ k - 1) / 2 - 1` for `1 ≤ k`), the subdigraph minimum out-degree
     bounds `subdigraph_minOutDegree_steinerDeletedTournament_le`,
     `subdigraph_minOutDegree_steinerDeletedTournament_le_real`, and
     `subdigraph_minOutDegree_steinerDeletedTournament_le_real_of_vertCard_eq`, exact tightness
     `exists_induced_subdigraph_steinerDeletedTournament_eq` via `steinerTightSet k`, and the
     `26`-vertex benchmark `steinerDeletedTournament_three_benchmark`.
2. **Asymptotic `o(1)` error function and main tournament sequence theorem**:
   - `steinerLittleO` (`o(1)` sequence in base-`3` logarithm), explicit sandwich inequalities
     `-1 / (2 * Real.logb 3 s) ≤ steinerLittleO s ≤ 0` for `3 ≤ s`, convergence
     `tendsto_steinerLittleO`, and Landau bound `isLittleO_steinerLittleO`.
   - Exact finite-level algebraic identity `steinerBound_eq_sub_steinerLittleO` at
     `s = (3 ^ k - 1) / 2 - 1` (`2 ≤ k`), main theorem
     `exists_infinite_seq_tournament_subdigraph_minOutDegree_le`, and quantifier-unrolled corollary
     `frequently_exists_tournament_subdigraph_minOutDegree_le`.
3. **Negative resolution of Alon's problem and extremal function `d(s)`**:
   - `AlonSubdigraphProblem`, arbitrary-constant counterexamples
     `exists_tournament_subdigraph_minOutDegree_lt_sub`, and refutation
     `not_alonSubdigraphProblem`.
   - Alon's extremal function `maxGuaranteedSubdigraphOutDegree` (`d(s)`), nonemptiness and upper
     boundedness of its defining set, greatest-integer characterization
     `le_maxGuaranteedSubdigraphOutDegree_iff`, exact values at `s = 0` and `s = 1`, explicit
     benchmark `maxGuaranteedSubdigraphOutDegree 12 ≤ 5`, sequence gap bound
     `steinerLittleO_mul_logb_le_sub_maxGuaranteedSubdigraphOutDegree`, logarithmic `∃ᶠ` gap bound
     `frequently_logb_le_sub_maxGuaranteedSubdigraphOutDegree`, and unboundedness
     `frequently_le_sub_maxGuaranteedSubdigraphOutDegree`.

## Main declarations

- `Papers.arxiv_2210_12699.subgraph_minOutDegree_le_induceSubgraph`,
  `Papers.arxiv_2210_12699.steinerDeletedTournament`,
  `Papers.arxiv_2210_12699.isTournament_steinerDeletedTournament`,
  `Papers.arxiv_2210_12699.minOutDegree_steinerDeletedTournament`,
  `Papers.arxiv_2210_12699.subdigraph_minOutDegree_steinerDeletedTournament_le_real`
- `Papers.arxiv_2210_12699.steinerLittleO`,
  `Papers.arxiv_2210_12699.tendsto_steinerLittleO`,
  `Papers.arxiv_2210_12699.isLittleO_steinerLittleO`,
  `Papers.arxiv_2210_12699.steinerBound_eq_sub_steinerLittleO`,
  `Papers.arxiv_2210_12699.exists_infinite_seq_tournament_subdigraph_minOutDegree_le`,
  `Papers.arxiv_2210_12699.frequently_exists_tournament_subdigraph_minOutDegree_le`
- `Papers.arxiv_2210_12699.AlonSubdigraphProblem`,
  `Papers.arxiv_2210_12699.exists_tournament_subdigraph_minOutDegree_lt_sub`,
  `Papers.arxiv_2210_12699.not_alonSubdigraphProblem`,
  `Papers.arxiv_2210_12699.maxGuaranteedSubdigraphOutDegree`,
  `Papers.arxiv_2210_12699.le_maxGuaranteedSubdigraphOutDegree_iff`,
  `Papers.arxiv_2210_12699.steinerLittleO_mul_logb_le_sub_maxGuaranteedSubdigraphOutDegree`,
  `Papers.arxiv_2210_12699.frequently_le_sub_maxGuaranteedSubdigraphOutDegree`

## Source correspondence

- `main.tex` (`arXiv:2210.12699v1`):
  - Section 1, Problem 1 and negative resolution (lines 79–85, 89):
    `AlonSubdigraphProblem`, `alonSubdigraphProblem_def`, `alonSubdigraphProblem_iff`,
    `exists_tournament_subdigraph_minOutDegree_lt_sub`, `not_alonSubdigraphProblem`.
  - Section 1, `\label{statement}` (lines 91–93): `steinerLittleO`, `tendsto_steinerLittleO`,
    `isLittleO_steinerLittleO`, `exists_infinite_seq_tournament_subdigraph_minOutDegree_le`,
    `frequently_exists_tournament_subdigraph_minOutDegree_le`.
  - Section 1, extremal function `d(s)` and `\Omega(\log s) < s / 2 - d(s)` (line 95):
    `maxGuaranteedSubdigraphOutDegree`, `le_maxGuaranteedSubdigraphOutDegree_iff`,
    `steinerLittleO_mul_logb_le_sub_maxGuaranteedSubdigraphOutDegree`,
    `frequently_logb_le_sub_maxGuaranteedSubdigraphOutDegree`,
    `frequently_le_sub_maxGuaranteedSubdigraphOutDegree`.
  - Section 2, vertex-deletion deduction of `\label{statement}` from `\label{thm:main}`
    (lines 107–108): `subgraph_minOutDegree_le_induceSubgraph`, `steinerDeletedTournament`,
    `isTournament_steinerDeletedTournament`, `minOutDegree_steinerDeletedTournament`,
    `subdigraph_minOutDegree_steinerDeletedTournament_le_real`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_12699

open Filter Finset Function

/-! ### 1. Subdigraph Monotonicity and Vertex-Deleted Tournaments -/

section VertexDeletedTournament

/-- Every subdigraph `H : D.Subgraph` is contained in the ambient induced subdigraph
`D.induceSubgraph H.verts` on the same vertex set. -/
theorem subgraph_le_induceSubgraph {V : Type*} {D : Digraph V} (H : D.Subgraph) :
    H ≤ D.induceSubgraph H.verts := by
  rw [Digraph.Subgraph.le_iff, Digraph.induceSubgraph_verts]
  exact ⟨Set.Subset.rfl, fun _ _ h ↦
    (Digraph.induceSubgraph_adj D H.verts _ _).mpr ⟨H.head_vert h, H.tail_vert h, H.adj_sub h⟩⟩

/-- For any finite digraph `D` and any subdigraph `H : D.Subgraph`, the minimum out-degree of `H`
is at most the minimum out-degree of the induced subdigraph `D.induceSubgraph H.verts`. -/
theorem subgraph_minOutDegree_le_induceSubgraph {V : Type*} [Finite V] {D : Digraph V}
    (H : D.Subgraph) :
    H.minOutDegree ≤ (D.induceSubgraph H.verts).minOutDegree := by
  rcases H.verts.eq_empty_or_nonempty with hemp | hne
  · rw [(Digraph.Subgraph.eq_bot_iff_verts_eq_empty H).mpr hemp,
      Digraph.Subgraph.minOutDegree_bot]
    exact Nat.zero_le _
  · have hne' : (D.induceSubgraph H.verts).verts.Nonempty := by
      rwa [Digraph.induceSubgraph_verts]
    rw [Digraph.Subgraph.le_minOutDegree_iff hne']
    intro v hv
    rw [Digraph.induceSubgraph_verts] at hv
    have hfin : (D.induceSubgraph H.verts).verts.Finite := Set.toFinite _
    exact (H.minOutDegree_le hv).trans
      (Digraph.Subgraph.outDegree_mono (subgraph_le_induceSubgraph H) hfin v)

private lemma two_mul_half_three_pow_sub_one (k : ℕ) :
    2 * ((3 ^ k - 1) / 2) = 3 ^ k - 1 := by
  induction k with
  | zero => rfl
  | succ k ih => have := @Nat.pow_succ' 3 k; omega

/-- The vertex set `{v : Fin k → Fin 3 | v ≠ fun _ ↦ 0}` obtained by deleting `fun _ ↦ 0` from
`Fin k → Fin 3` has cardinality equal to `Fintype.card (Fin (2 * ((3 ^ k - 1) / 2)))`. -/
theorem card_steinerDeletedVerts (k : ℕ) :
    Fintype.card {v : Fin k → Fin 3 | v ≠ fun _ ↦ 0} =
      Fintype.card (Fin (2 * ((3 ^ k - 1) / 2))) := by
  let S : Set (Fin k → Fin 3) := {v : Fin k → Fin 3 | v ≠ fun _ ↦ 0}
  have hS_eq : S = Set.univ \ {fun _ ↦ 0} := by
    ext v; simp [S]
  have hins : insert (fun _ : Fin k ↦ (0 : Fin 3)) (Set.univ \ {fun _ ↦ 0}) = Set.univ :=
    Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem (Set.mem_univ _))
  have hc := congrArg Set.ncard hins
  rw [Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin] at hc
  have hncard : S.ncard = 3 ^ k - 1 := by rw [hS_eq]; omega
  calc
    Fintype.card S = Nat.card S := Nat.card_eq_fintype_card.symm
    _ = S.ncard := Nat.card_coe_set_eq S
    _ = 3 ^ k - 1 := hncard
    _ = 2 * ((3 ^ k - 1) / 2) := (two_mul_half_three_pow_sub_one k).symm
    _ = Fintype.card (Fin (2 * ((3 ^ k - 1) / 2))) := (Fintype.card_fin _).symm

/-- The `2 * ((3 ^ k - 1) / 2)`-vertex tournament `D_k` obtained by deleting the base vertex
`fun _ ↦ 0` from `steinerTournament k` and transporting along `Fintype.equivOfCardEq`. -/
noncomputable def steinerDeletedTournament (k : ℕ) :
    Digraph (Fin (2 * ((3 ^ k - 1) / 2))) where
  Adj x y :=
    let e := Fintype.equivOfCardEq (card_steinerDeletedVerts k)
    ((steinerTournament k).induce {v : Fin k → Fin 3 | v ≠ fun _ ↦ 0}).Adj (e.symm x) (e.symm y)

/-- Definitional unfolding of `steinerDeletedTournament`. -/
lemma steinerDeletedTournament_def (k : ℕ) :
    steinerDeletedTournament k =
      { Adj := fun x y ↦
          let e := Fintype.equivOfCardEq (card_steinerDeletedVerts k)
          ((steinerTournament k).induce {v : Fin k → Fin 3 | v ≠ fun _ ↦ 0}).Adj
            (e.symm x) (e.symm y) } := by rfl

@[simp, grind =] theorem steinerDeletedTournament_adj (k : ℕ)
    (x y : Fin (2 * ((3 ^ k - 1) / 2))) :
    (steinerDeletedTournament k).Adj x y ↔
      ((steinerTournament k).induce {v : Fin k → Fin 3 | v ≠ fun _ ↦ 0}).Adj
        ((Fintype.equivOfCardEq (card_steinerDeletedVerts k)).symm x)
        ((Fintype.equivOfCardEq (card_steinerDeletedVerts k)).symm y) := by rfl

private noncomputable def steinerDeletedIso (k : ℕ) :
    ((steinerTournament k).induce {v : Fin k → Fin 3 | v ≠ fun _ ↦ 0}).Iso
      (steinerDeletedTournament k) where
  toEquiv := Fintype.equivOfCardEq (card_steinerDeletedVerts k)
  map_rel_iff' := by intro a b; simp [steinerDeletedTournament_adj]

/-- For every `k : ℕ`, `steinerDeletedTournament k` is a tournament. -/
theorem isTournament_steinerDeletedTournament (k : ℕ) :
    (steinerDeletedTournament k).IsTournament :=
  (steinerDeletedIso k).isTournament_iff.mp ((isTournament_steinerTournament k).induce _)

/-- For every `k ≥ 1`, the minimum out-degree of `steinerDeletedTournament k` equals
`(3 ^ k - 1) / 2 - 1`: deleting `fun _ ↦ 0` lowers each out-degree by at most `1`, and at least
one vertex has an arc to `fun _ ↦ 0` in `steinerTournament k`. -/
theorem minOutDegree_steinerDeletedTournament {k : ℕ} (hk : 1 ≤ k) :
    (steinerDeletedTournament k).minOutDegree = (3 ^ k - 1) / 2 - 1 := by
  classical
  rw [(steinerDeletedIso k).minOutDegree_eq]
  let v₀ : Fin k → Fin 3 := fun _ ↦ 0
  let S : Set (Fin k → Fin 3) := {v : Fin k → Fin 3 | v ≠ v₀}
  change ((steinerTournament k).induce S).minOutDegree = (3 ^ k - 1) / 2 - 1
  have hpow : 3 ≤ 3 ^ k := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) hk
  have hin_pos : 0 < (steinerTournament k).inDegree v₀ := by rw [inDegree_steinerTournament]; omega
  obtain ⟨u, huv₀⟩ := Digraph.inDegree_pos_iff.mp hin_pos
  have huS : u ∈ S := (isTournament_steinerTournament k).isLoopless.ne_of_adj huv₀
  have : Nonempty S := ⟨⟨u, huS⟩⟩
  have hinter : ∀ x : S, (steinerTournament k).outNeighborSet x.1 ∩ S =
      (steinerTournament k).outNeighborSet x.1 \ {v₀} := fun x ↦ by
    ext w; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff, S, Set.mem_ofPred_eq]
  have hout_u : ((steinerTournament k).induce S).outDegree ⟨u, huS⟩ = (3 ^ k - 1) / 2 - 1 := by
    rw [outDegree_induce_eq_ncard_inter, hinter]; dsimp only
    have hv₀_mem : v₀ ∈ (steinerTournament k).outNeighborSet u :=
      Digraph.mem_outNeighborSet_iff.mpr huv₀
    have hins : insert v₀ ((steinerTournament k).outNeighborSet u \ {v₀}) =
        (steinerTournament k).outNeighborSet u :=
      Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem hv₀_mem)
    have hncard := congrArg Set.ncard hins
    rw [Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
      ← Digraph.outDegree_def, outDegree_steinerTournament] at hncard
    omega
  refine le_antisymm
    ((((steinerTournament k).induce S).minOutDegree_le ⟨u, huS⟩).trans_eq hout_u) ?_
  rw [Digraph.le_minOutDegree_iff]; intro x
  rw [outDegree_induce_eq_ncard_inter, hinter]
  by_cases hv₀_mem : v₀ ∈ (steinerTournament k).outNeighborSet x.1
  · have hins : insert v₀ ((steinerTournament k).outNeighborSet x.1 \ {v₀}) =
        (steinerTournament k).outNeighborSet x.1 :=
      Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem hv₀_mem)
    have hncard := congrArg Set.ncard hins
    rw [Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
      ← Digraph.outDegree_def, outDegree_steinerTournament] at hncard
    omega
  · rw [Set.sdiff_singleton_eq_self hv₀_mem, ← Digraph.outDegree_def, outDegree_steinerTournament]
    omega

private noncomputable def steinerDeletedInduceIso (k : ℕ)
    (W : Set (Fin (2 * ((3 ^ k - 1) / 2)))) :
    ((steinerDeletedTournament k).induce W).Iso
      ((steinerTournament k).induce
        ((Subtype.val ∘ (steinerDeletedIso k).symm) '' W)) where
  toEquiv :=
    Equiv.Set.image (Subtype.val ∘ (steinerDeletedIso k).symm) W
      (Subtype.val_injective.comp (steinerDeletedIso k).symm.injective)
  map_rel_iff' := by
    intro a b
    simp only [Equiv.Set.image_apply, Function.comp_apply, Digraph.induce_adj]
    exact (Digraph.induce_adj.symm.trans (steinerDeletedIso k).symm.map_rel_iff.symm)

/-- **Subdigraph minimum out-degree bound for `steinerDeletedTournament k` (natural-number
form)**: every subdigraph `H` of `steinerDeletedTournament k` on at most `(3 ^ k - 1) / 2` vertices
has minimum out-degree at most `((3 ^ k - 1) / 2 - k) / 2`. -/
theorem subdigraph_minOutDegree_steinerDeletedTournament_le (k : ℕ)
    {H : (steinerDeletedTournament k).Subgraph} (hH : H.vertCard ≤ (3 ^ k - 1) / 2) :
    H.minOutDegree ≤ ((3 ^ k - 1) / 2 - k) / 2 := by
  classical
  let f : Fin (2 * ((3 ^ k - 1) / 2)) → Fin k → Fin 3 :=
    Subtype.val ∘ (steinerDeletedIso k).symm
  have hf : Injective f := Subtype.val_injective.comp (steinerDeletedIso k).symm.injective
  have hcard : (f '' H.verts).ncard ≤ (3 ^ k - 1) / 2 := by
    rwa [Set.ncard_image_of_injective H.verts hf, ← Digraph.Subgraph.vertCard_def]
  calc
    H.minOutDegree ≤ ((steinerDeletedTournament k).induceSubgraph H.verts).minOutDegree :=
      subgraph_minOutDegree_le_induceSubgraph H
    _ = ((steinerDeletedTournament k).induce H.verts).minOutDegree :=
      Digraph.induceSubgraph_minOutDegree _ _
    _ = ((steinerTournament k).induce (f '' H.verts)).minOutDegree :=
      (Digraph.Iso.minOutDegree_eq (steinerDeletedInduceIso k H.verts)).symm
    _ ≤ ((3 ^ k - 1) / 2 - k) / 2 :=
      induce_minOutDegree_steinerTournament_le k hcard

/-- **Subdigraph minimum out-degree bound for `steinerDeletedTournament k` (real-valued form)**:
every subdigraph `H` of `steinerDeletedTournament k` with `(H.vertCard : ℝ) ≤ ((3 : ℝ) ^ k - 1) / 2`
has real-valued minimum out-degree at most `(((3 : ℝ) ^ k - 1) / 2 - k) / 2`. -/
theorem subdigraph_minOutDegree_steinerDeletedTournament_le_real (k : ℕ)
    {H : (steinerDeletedTournament k).Subgraph}
    (hH : (H.vertCard : ℝ) ≤ ((3 : ℝ) ^ k - 1) / 2) :
    (H.minOutDegree : ℝ) ≤ (((3 : ℝ) ^ k - 1) / 2 - (k : ℝ)) / 2 := by
  rw [← cast_half_three_pow_sub_one k] at hH
  rw [← cast_steinerBound k]
  exact Nat.cast_le.mpr
    (subdigraph_minOutDegree_steinerDeletedTournament_le k (Nat.cast_le.mp hH))

/-- Exact-size specialization: every subdigraph `H` of `steinerDeletedTournament k` on
`(3 ^ k - 1) / 2` vertices has `(H.minOutDegree : ℝ) ≤ (((3 : ℝ) ^ k - 1) / 2 - k) / 2`. -/
theorem subdigraph_minOutDegree_steinerDeletedTournament_le_real_of_vertCard_eq (k : ℕ)
    {H : (steinerDeletedTournament k).Subgraph} (hH : H.vertCard = (3 ^ k - 1) / 2) :
    (H.minOutDegree : ℝ) ≤ (((3 : ℝ) ^ k - 1) / 2 - (k : ℝ)) / 2 := by
  refine subdigraph_minOutDegree_steinerDeletedTournament_le_real k ?_
  rw [hH, cast_half_three_pow_sub_one]

private lemma zero_notMem_steinerTightSet (k : ℕ) :
    (fun _ : Fin k ↦ (0 : Fin 3)) ∉ steinerTightSet k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [steinerTightSet_succ_def]
    rintro (⟨_, htail⟩ | ⟨h1, _⟩ | ⟨h2, _⟩)
    · exact ih htail
    · simp at h1
    · simp at h2

/-- **Exactness of the subdigraph bound on `steinerDeletedTournament k`**: for every `k : ℕ`,
`steinerDeletedTournament k` contains an induced subdigraph on `(3 ^ k - 1) / 2` vertices whose
minimum out-degree equals `((3 ^ k - 1) / 2 - k) / 2`. -/
theorem exists_induced_subdigraph_steinerDeletedTournament_eq (k : ℕ) :
    ∃ H : (steinerDeletedTournament k).Subgraph,
      H.IsInduced ∧
      H.vertCard = (3 ^ k - 1) / 2 ∧
      H.minOutDegree = ((3 ^ k - 1) / 2 - k) / 2 := by
  classical
  let S : Set (Fin k → Fin 3) := {v : Fin k → Fin 3 | v ≠ fun _ ↦ 0}
  have hsub : steinerTightSet k ⊆ S := fun v hv h0 ↦ zero_notMem_steinerTightSet k (h0 ▸ hv)
  let T_sub : Set S := {x : S | x.1 ∈ steinerTightSet k}
  let W : Set (Fin (2 * ((3 ^ k - 1) / 2))) := (steinerDeletedIso k) '' T_sub
  let f : Fin (2 * ((3 ^ k - 1) / 2)) → Fin k → Fin 3 :=
    Subtype.val ∘ (steinerDeletedIso k).symm
  have hfW : f '' W = steinerTightSet k := by
    ext v
    simp only [Set.mem_image, Function.comp_apply, Subtype.exists, W, T_sub, f]
    refine ⟨?_, fun hv ↦ ⟨steinerDeletedIso k ⟨v, hsub hv⟩,
      ⟨v, hsub hv, hv, rfl⟩, by simp⟩⟩
    rintro ⟨y, ⟨u, huS, huT, rfl⟩, rfl⟩
    rw [RelIso.symm_apply_apply]
    exact huT
  refine ⟨(steinerDeletedTournament k).induceSubgraph W,
    Digraph.isInduced_induceSubgraph _ _, ?_, ?_⟩
  · have hf_inj : Injective f :=
      Subtype.val_injective.comp (steinerDeletedIso k).symm.injective
    rw [Digraph.Subgraph.vertCard_def, Digraph.induceSubgraph_verts,
      ← Set.ncard_image_of_injective W hf_inj, hfW, ncard_steinerTightSet]
  · rw [Digraph.induceSubgraph_minOutDegree,
      ← Digraph.Iso.minOutDegree_eq (steinerDeletedInduceIso k W)]
    have hcongr :
        ((steinerTournament k).induce (f '' W)).minOutDegree =
          ((steinerTournament k).induce (steinerTightSet k)).minOutDegree := by
      let φ : ((steinerTournament k).induce (f '' W)).Iso
          ((steinerTournament k).induce (steinerTightSet k)) :=
        { toFun := fun x ↦ ⟨x.1, hfW ▸ x.2⟩
          invFun := fun y ↦ ⟨y.1, hfW.symm ▸ y.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := by intro _ _; simp only [Equiv.coe_fn_mk, Digraph.induce_adj] }
      exact (Digraph.Iso.minOutDegree_eq φ).symm
    rw [hcongr, induce_minOutDegree_steinerTightSet]

/-- Concrete intended-domain benchmark at `k = 3`: `steinerDeletedTournament 3` is a `26`-vertex
tournament of minimum out-degree `12` in which every `13`-vertex subdigraph has minimum out-degree
at most `5`, and an explicit `13`-vertex induced subdigraph achieves minimum out-degree `5`. -/
theorem steinerDeletedTournament_three_benchmark :
    2 * ((3 ^ 3 - 1) / 2) = 26 ∧
    (steinerDeletedTournament 3).IsTournament ∧
    (steinerDeletedTournament 3).minOutDegree = 12 ∧
    (∀ H : (steinerDeletedTournament 3).Subgraph, H.vertCard = 13 → H.minOutDegree ≤ 5) ∧
    ∃ H : (steinerDeletedTournament 3).Subgraph,
      H.IsInduced ∧ H.vertCard = 13 ∧ H.minOutDegree = 5 := by
  refine ⟨by decide, isTournament_steinerDeletedTournament 3,
    by simpa using minOutDegree_steinerDeletedTournament (by decide : 1 ≤ 3),
    fun H hH ↦ by
      simpa using subdigraph_minOutDegree_steinerDeletedTournament_le 3
        (H := H) (by omega),
    ?_⟩
  obtain ⟨H, hInd, hCard, hMin⟩ := exists_induced_subdigraph_steinerDeletedTournament_eq 3
  exact ⟨H, hInd, by simpa using hCard, by simpa using hMin⟩

end VertexDeletedTournament

/-! ### 2. Asymptotic `o(1)` Error Function and Main Tournament Sequence Theorem -/

section AsymptoticBound

/-- The explicit asymptotic error sequence `ε(s)` in base-`3` logarithm such that at
`s = (3 ^ k - 1) / 2 - 1` (`k ≥ 2`), `(((3 : ℝ) ^ k - 1) / 2 - k) / 2` equals
`s / 2 - (1 / 2 + steinerLittleO s) * Real.logb 3 s`. -/
noncomputable def steinerLittleO (s : ℕ) : ℝ :=
  if s ≤ 1 then 0
  else (Real.logb 3 (2 * (s : ℝ) + 3) - 1 - Real.logb 3 (s : ℝ)) /
    (2 * Real.logb 3 (s : ℝ))

/-- Definitional unfolding of `steinerLittleO`. -/
lemma steinerLittleO_def (s : ℕ) :
    steinerLittleO s =
      if s ≤ 1 then 0
      else (Real.logb 3 (2 * (s : ℝ) + 3) - 1 - Real.logb 3 (s : ℝ)) /
        (2 * Real.logb 3 (s : ℝ)) := by
  rfl

@[simp] theorem steinerLittleO_of_le_one {s : ℕ} (hs : s ≤ 1) : steinerLittleO s = 0 := by
  rw [steinerLittleO_def]; split_ifs; rfl

theorem steinerLittleO_of_one_lt {s : ℕ} (hs : 1 < s) :
    steinerLittleO s =
      (Real.logb 3 (2 * (s : ℝ) + 3) - 1 - Real.logb 3 (s : ℝ)) /
        (2 * Real.logb 3 (s : ℝ)) := by
  rw [steinerLittleO_def]; split_ifs with h
  · omega
  · rfl

private lemma logb_three_self : Real.logb 3 3 = 1 :=
  Real.logb_self_eq_one (by norm_num)

private lemma logb_three_pow_nat (m : ℕ) : Real.logb 3 ((3 : ℝ) ^ m) = (m : ℝ) := by
  rw [Real.logb_pow, logb_three_self, mul_one]

private lemma logb_three_le_of_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.logb 3 x ≤ Real.logb 3 y :=
  (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 3)).monotoneOn hx (hx.trans_le hxy) hxy

private lemma one_le_logb_three_of_three_le {s : ℕ} (hs : 3 ≤ s) :
    1 ≤ Real.logb 3 (s : ℝ) := by
  rw [← logb_three_self]
  exact logb_three_le_of_le (by norm_num) (by exact_mod_cast hs)

/-- For every `s ≥ 3`, the numerator `Real.logb 3 (2 * s + 3) - 1 - Real.logb 3 s` is at least
`-1`. -/
theorem neg_one_le_logb_two_mul_add_three_sub {s : ℕ} (hs : 3 ≤ s) :
    -1 ≤ Real.logb 3 (2 * (s : ℝ) + 3) - 1 - Real.logb 3 (s : ℝ) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by
    have : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  have hmono : Real.logb 3 (s : ℝ) ≤ Real.logb 3 (2 * (s : ℝ) + 3) :=
    logb_three_le_of_le hs_pos (by linarith)
  linarith

/-- For every `s ≥ 3`, the numerator `Real.logb 3 (2 * s + 3) - 1 - Real.logb 3 s` is at most
`0`. -/
theorem logb_two_mul_add_three_sub_nonpos {s : ℕ} (hs : 3 ≤ s) :
    Real.logb 3 (2 * (s : ℝ) + 3) - 1 - Real.logb 3 (s : ℝ) ≤ 0 := by
  have hs3 : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hmono : Real.logb 3 (2 * (s : ℝ) + 3) ≤ Real.logb 3 (3 * (s : ℝ)) :=
    logb_three_le_of_le (by linarith) (by linarith)
  rw [Real.logb_mul (by norm_num) (by linarith), logb_three_self] at hmono
  linarith

/-- For every `s ≥ 3`, `steinerLittleO s` is bounded below by `-1 / (2 * Real.logb 3 s)`. -/
theorem neg_one_div_two_mul_logb_le_steinerLittleO {s : ℕ} (hs : 3 ≤ s) :
    -1 / (2 * Real.logb 3 (s : ℝ)) ≤ steinerLittleO s := by
  rw [steinerLittleO_of_one_lt (by omega)]
  have hlog : 1 ≤ Real.logb 3 (s : ℝ) := one_le_logb_three_of_three_le hs
  exact div_le_div_of_nonneg_right (neg_one_le_logb_two_mul_add_three_sub hs) (by linarith)

/-- For every `s ≥ 3`, `steinerLittleO s ≤ 0`. -/
theorem steinerLittleO_nonpos {s : ℕ} (hs : 3 ≤ s) : steinerLittleO s ≤ 0 := by
  rw [steinerLittleO_of_one_lt (by omega)]
  have hlog : 1 ≤ Real.logb 3 (s : ℝ) := one_le_logb_three_of_three_le hs
  exact div_nonpos_of_nonpos_of_nonneg (logb_two_mul_add_three_sub_nonpos hs) (by linarith)

/-- The sequence `steinerLittleO` converges to `0` as `s → ∞`. -/
theorem tendsto_steinerLittleO : Filter.Tendsto steinerLittleO Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / (2 * ε))
  let m : ℕ := m₀ + 1
  refine ⟨3 ^ m, fun s hs ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_gt : 1 / (2 * ε) < (m : ℝ) := hm₀.trans (by exact_mod_cast Nat.lt_succ_self m₀)
  have hs3 : 3 ≤ s := by
    have : 3 ≤ 3 ^ m := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) (Nat.succ_pos m₀)
    omega
  have hlow := neg_one_div_two_mul_logb_le_steinerLittleO hs3
  rw [neg_div] at hlow
  have hhigh := steinerLittleO_nonpos hs3
  have hlog_ge : (m : ℝ) ≤ Real.logb 3 (s : ℝ) := by
    rw [← logb_three_pow_nat m]
    exact logb_three_le_of_le (by positivity) (by exact_mod_cast hs)
  have hdiv_le : 1 / (2 * Real.logb 3 (s : ℝ)) ≤ 1 / (2 * (m : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hdiv_lt : 1 / (2 * (m : ℝ)) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp hm_gt
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonpos hhigh]
  linarith

/-- `steinerLittleO` is `o(1)` along `Filter.atTop`. -/
theorem isLittleO_steinerLittleO : steinerLittleO =o[Filter.atTop] (1 : ℕ → ℝ) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp tendsto_steinerLittleO c hc
  refine Filter.eventually_atTop.mpr ⟨N, fun s hs ↦ ?_⟩
  have hdist := hN s hs
  rw [dist_zero_right] at hdist
  simpa only [Pi.one_apply, norm_one, mul_one] using hdist.le

/-- Exact algebraic identity at `s = (3 ^ k - 1) / 2 - 1` (`k ≥ 2`): the finite-level tournament
bound `(((3 : ℝ) ^ k - 1) / 2 - k) / 2` equals `s / 2 - (1 / 2 + steinerLittleO s) * Real.logb 3 s`.
-/
theorem steinerBound_eq_sub_steinerLittleO {k s : ℕ} (hk : 2 ≤ k)
    (hs : s = (3 ^ k - 1) / 2 - 1) :
    (((3 : ℝ) ^ k - 1) / 2 - (k : ℝ)) / 2 =
      (s : ℝ) / 2 - (1 / 2 + steinerLittleO s) * Real.logb 3 (s : ℝ) := by
  have hpow9 : 9 ≤ 3 ^ k := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) hk
  have hs3 : 3 ≤ s := by omega
  have hn_pos : 1 ≤ (3 ^ k - 1) / 2 := by omega
  have hs_cast : (s : ℝ) = ((3 : ℝ) ^ k - 1) / 2 - 1 := by
    rw [hs, Nat.cast_sub hn_pos, cast_half_three_pow_sub_one, Nat.cast_one]
  have h2s3 : 2 * (s : ℝ) + 3 = (3 : ℝ) ^ k := by linarith
  have hlog_pos : 0 < Real.logb 3 (s : ℝ) :=
    lt_of_lt_of_le zero_lt_one (one_le_logb_three_of_three_le hs3)
  rw [steinerLittleO_of_one_lt (by omega), h2s3, logb_three_pow_nat]
  have hlog_ne : Real.logb 3 (s : ℝ) ≠ 0 := hlog_pos.ne'
  field_simp [hlog_ne]
  linarith

/-- **Existence of an infinite sequence of tournaments with logarithmic subdigraph out-degree
deficit**: there exist a strictly increasing sequence `n : ℕ → ℕ` and an asymptotic error function
`ε =o[Filter.atTop] 1` such that for every `j : ℕ`, `1 < n j - 1` and there is a `2 * n j`-vertex
tournament `D` of minimum out-degree `n j - 1` in which every `n j`-vertex subdigraph has minimum
out-degree at most `D.minOutDegree / 2 - (1 / 2 + ε D.minOutDegree) * Real.logb 3 D.minOutDegree`.
-/
theorem exists_infinite_seq_tournament_subdigraph_minOutDegree_le :
    ∃ (n : ℕ → ℕ) (ε : ℕ → ℝ),
      StrictMono n ∧
      ε =o[Filter.atTop] (1 : ℕ → ℝ) ∧
      ∀ j : ℕ,
        1 < n j - 1 ∧
        ∃ D : Digraph (Fin (2 * n j)),
          D.IsTournament ∧
          D.minOutDegree = n j - 1 ∧
          ∀ H : D.Subgraph, H.vertCard = n j →
            (H.minOutDegree : ℝ) ≤
              (D.minOutDegree : ℝ) / 2 -
                (1 / 2 + ε D.minOutDegree) * Real.logb 3 (D.minOutDegree : ℝ) := by
  refine ⟨fun j ↦ (3 ^ (j + 2) - 1) / 2, steinerLittleO, ?_, isLittleO_steinerLittleO, fun j ↦ ?_⟩
  · intro i j hij
    dsimp only
    have hpow : 3 ^ (i + 2) < 3 ^ (j + 2) :=
      Nat.pow_lt_pow_right (by decide : 1 < 3) (Nat.add_lt_add_right hij 2)
    have hi := two_mul_half_three_pow_sub_one (i + 2)
    have hj := two_mul_half_three_pow_sub_one (j + 2)
    have hpos_i : 1 ≤ 3 ^ (i + 2) := Nat.one_le_pow _ 3 (by decide)
    omega
  · dsimp only
    have hpow9 : 9 ≤ 3 ^ (j + 2) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 2 ≤ j + 2)
    have hmin := minOutDegree_steinerDeletedTournament (by omega : 1 ≤ j + 2)
    refine ⟨by omega, steinerDeletedTournament (j + 2),
      isTournament_steinerDeletedTournament (j + 2), hmin, fun H hH ↦ ?_⟩
    exact (subdigraph_minOutDegree_steinerDeletedTournament_le_real_of_vertCard_eq (j + 2)
      hH).trans_eq (steinerBound_eq_sub_steinerLittleO (by omega : 2 ≤ j + 2) hmin)

/-- **Quantifier-unrolled asymptotic tournament bound**: for every `δ > 0`, frequently many `n : ℕ`
yield a `2 * n`-vertex tournament `D` of minimum out-degree `n - 1 > 1` in which every `n`-vertex
subdigraph has minimum out-degree at most
`D.minOutDegree / 2 - (1 / 2 - δ) * Real.logb 3 D.minOutDegree`. -/
theorem frequently_exists_tournament_subdigraph_minOutDegree_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ᶠ n : ℕ in Filter.atTop,
      1 < n - 1 ∧
      ∃ D : Digraph (Fin (2 * n)),
        D.IsTournament ∧
        D.minOutDegree = n - 1 ∧
        ∀ H : D.Subgraph, H.vertCard = n →
          (H.minOutDegree : ℝ) ≤
            (D.minOutDegree : ℝ) / 2 -
              (1 / 2 - δ) * Real.logb 3 (D.minOutDegree : ℝ) := by
  obtain ⟨n, ε, hmono, hε, hseq⟩ := exists_infinite_seq_tournament_subdigraph_minOutDegree_le
  obtain ⟨S₀, hS₀⟩ := Filter.eventually_atTop.mp (Asymptotics.isLittleO_iff.mp hε hδ)
  rw [Filter.frequently_atTop]; intro N
  let j : ℕ := max N (S₀ + 1)
  have hj_le_nj : j ≤ n j := hmono.id_le j
  obtain ⟨h1lt, D, hD_tour, hD_min, hD_sub⟩ := hseq j
  refine ⟨n j, le_trans (le_max_left _ _) hj_le_nj, h1lt, D, hD_tour, hD_min, fun H hH ↦ ?_⟩
  have hs_ge : S₀ ≤ D.minOutDegree := by
    have : S₀ + 1 ≤ n j := le_trans (le_max_right _ _) hj_le_nj
    omega
  have hnorm : ‖ε D.minOutDegree‖ ≤ δ := by
    simpa only [Pi.one_apply, norm_one, mul_one] using hS₀ D.minOutDegree hs_ge
  have hε_low : -δ ≤ ε D.minOutDegree := neg_le_of_abs_le hnorm
  have hlog_nonneg : 0 ≤ Real.logb 3 (D.minOutDegree : ℝ) := by
    refine Real.logb_nonneg (by norm_num : (1 : ℝ) < 3) ?_
    exact_mod_cast (by omega : 1 ≤ D.minOutDegree)
  have hmul :
      (1 / 2 - δ) * Real.logb 3 (D.minOutDegree : ℝ) ≤
        (1 / 2 + ε D.minOutDegree) * Real.logb 3 (D.minOutDegree : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hlog_nonneg
  linarith [hD_sub H hH]

end AsymptoticBound

/-! ### 3. Negative Resolution of Alon's Problem and Extremal Function `d(s)` -/

section AlonProblemAndExtremalFunction

/-- **Alon's digraph-splitting problem** (2006): existence of an absolute constant `c > 0` such
that every `2 * n`-vertex loopless digraph of minimum out-degree at least `s` contains an
`n`-vertex subdigraph of minimum out-degree at least `s / 2 - c`. -/
def AlonSubdigraphProblem : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (n s : ℕ) (D : Digraph (Fin (2 * n))),
    D.IsLoopless → s ≤ D.minOutDegree →
      ∃ H : D.Subgraph, H.vertCard = n ∧ (s : ℝ) / 2 - c ≤ (H.minOutDegree : ℝ)

/-- Definitional unfolding of `AlonSubdigraphProblem`. -/
lemma alonSubdigraphProblem_def :
    AlonSubdigraphProblem =
      ∃ c : ℝ, 0 < c ∧ ∀ (n s : ℕ) (D : Digraph (Fin (2 * n))),
        D.IsLoopless → s ≤ D.minOutDegree →
          ∃ H : D.Subgraph, H.vertCard = n ∧ (s : ℝ) / 2 - c ≤ (H.minOutDegree : ℝ) := by rfl

/-- Equivalence characterization of `AlonSubdigraphProblem`. -/
theorem alonSubdigraphProblem_iff :
    AlonSubdigraphProblem ↔
      ∃ c : ℝ, 0 < c ∧ ∀ (n s : ℕ) (D : Digraph (Fin (2 * n))),
        D.IsLoopless → s ≤ D.minOutDegree →
          ∃ H : D.Subgraph, H.vertCard = n ∧ (s : ℝ) / 2 - c ≤ (H.minOutDegree : ℝ) := by rfl

/-- For every real number `c`, there exist `n ≥ 1`, `s = n - 1`, and a `2 * n`-vertex tournament
`D` of minimum out-degree `s` in which every `n`-vertex subdigraph has minimum out-degree strictly
less than `s / 2 - c`. -/
theorem exists_tournament_subdigraph_minOutDegree_lt_sub (c : ℝ) :
    ∃ (n s : ℕ) (D : Digraph (Fin (2 * n))),
      1 ≤ n ∧ s = n - 1 ∧ D.IsTournament ∧ D.minOutDegree = s ∧
      ∀ H : D.Subgraph, H.vertCard = n → (H.minOutDegree : ℝ) < (s : ℝ) / 2 - c := by
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (2 * c + 1)
  let k : ℕ := k₀ + 2
  let n : ℕ := (3 ^ k - 1) / 2
  let s : ℕ := n - 1
  have hpow9 : 9 ≤ 3 ^ k := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 2 ≤ k)
  have hn1 : 1 ≤ n := by omega
  have hmin : (steinerDeletedTournament k).minOutDegree = s :=
    minOutDegree_steinerDeletedTournament (by omega : 1 ≤ k)
  refine ⟨n, s, steinerDeletedTournament k, hn1, rfl,
    isTournament_steinerDeletedTournament k, hmin, fun H hH ↦ ?_⟩
  have hle := subdigraph_minOutDegree_steinerDeletedTournament_le_real_of_vertCard_eq k hH
  have hs_cast : (s : ℝ) = ((3 : ℝ) ^ k - 1) / 2 - 1 := by
    change ((n - 1 : ℕ) : ℝ) = _
    rw [Nat.cast_sub hn1, cast_half_three_pow_sub_one, Nat.cast_one]
  have hk_gt : 2 * c + 1 < (k : ℝ) := by
    have : (k₀ : ℝ) + 2 = (k : ℝ) := by exact_mod_cast rfl
    linarith
  linarith

/-- **Negative resolution of Alon's digraph-splitting problem**: no absolute constant `c > 0`
guarantees an `n`-vertex subdigraph of minimum out-degree at least `s / 2 - c` in every
`2 * n`-vertex loopless digraph of minimum out-degree at least `s`. -/
theorem not_alonSubdigraphProblem : ¬ AlonSubdigraphProblem := by
  rw [alonSubdigraphProblem_iff]
  rintro ⟨c, _, hc⟩
  obtain ⟨n, s, D, _, _, hD_tour, hD_min, hlt⟩ :=
    exists_tournament_subdigraph_minOutDegree_lt_sub c
  obtain ⟨H, hH_card, hH_ge⟩ := hc n s D hD_tour.isLoopless hD_min.ge
  exact (hlt H hH_card).not_ge hH_ge

/-- **Alon's extremal subdigraph out-degree function** `d(s)`: for each `s : ℕ`, the supremum
(and greatest element) of the set of natural numbers `d` such that every `2 * n`-vertex loopless
digraph of minimum out-degree at least `s` contains an `n`-vertex subdigraph of minimum out-degree
at least `d`. -/
noncomputable def maxGuaranteedSubdigraphOutDegree (s : ℕ) : ℕ :=
  sSup {d : ℕ | ∀ (n : ℕ) (D : Digraph (Fin (2 * n))),
    D.IsLoopless → s ≤ D.minOutDegree →
      ∃ H : D.Subgraph, H.vertCard = n ∧ d ≤ H.minOutDegree}

/-- Definitional unfolding of `maxGuaranteedSubdigraphOutDegree`. -/
lemma maxGuaranteedSubdigraphOutDegree_def (s : ℕ) :
    maxGuaranteedSubdigraphOutDegree s =
      sSup {d : ℕ | ∀ (n : ℕ) (D : Digraph (Fin (2 * n))),
        D.IsLoopless → s ≤ D.minOutDegree →
          ∃ H : D.Subgraph, H.vertCard = n ∧ d ≤ H.minOutDegree} := by rfl

/-- Every `2 * n`-vertex digraph contains an `n`-vertex induced subdigraph (namely on the first `n`
indices), showing `0` belongs to the defining set of `maxGuaranteedSubdigraphOutDegree s`. -/
theorem zero_mem_guaranteedSubdigraphOutDegreeSet (s : ℕ) :
    0 ∈ {d : ℕ | ∀ (n : ℕ) (D : Digraph (Fin (2 * n))),
      D.IsLoopless → s ≤ D.minOutDegree →
        ∃ H : D.Subgraph, H.vertCard = n ∧ d ≤ H.minOutDegree} := by
  intro n D _ _
  let emb : Fin n → Fin (2 * n) := Fin.castLE (by omega)
  have hemb_inj : Injective emb := Fin.castLE_injective (by omega)
  refine ⟨D.induceSubgraph (Set.range emb), ?_, Nat.zero_le _⟩
  rw [Digraph.Subgraph.vertCard_def, Digraph.induceSubgraph_verts, ← Set.image_univ,
    Set.ncard_image_of_injective _ hemb_inj, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- The defining set of `maxGuaranteedSubdigraphOutDegree s` is nonempty for every `s : ℕ`. -/
theorem nonempty_guaranteedSubdigraphOutDegreeSet (s : ℕ) :
    {d : ℕ | ∀ (n : ℕ) (D : Digraph (Fin (2 * n))),
      D.IsLoopless → s ≤ D.minOutDegree →
        ∃ H : D.Subgraph, H.vertCard = n ∧ d ≤ H.minOutDegree}.Nonempty :=
  ⟨0, zero_mem_guaranteedSubdigraphOutDegreeSet s⟩

private lemma add_three_le_half_three_pow_add_two_sub_one (s : ℕ) :
    s + 3 ≤ (3 ^ (s + 2) - 1) / 2 - 1 := by
  have hpow : 2 * s + 9 ≤ 3 ^ (s + 2) := by
    induction s with
    | zero => decide
    | succ s ih =>
      have : 3 ^ (s + 1 + 2) = 3 * 3 ^ (s + 2) := Nat.pow_succ'
      omega
  omega

/-- The defining set of `maxGuaranteedSubdigraphOutDegree s` is bounded above by
`(3 ^ (s + 2) - 1) / 2` for every `s : ℕ`, witnessed by `steinerDeletedTournament (s + 2)`. -/
theorem bddAbove_guaranteedSubdigraphOutDegreeSet (s : ℕ) :
    BddAbove {d : ℕ | ∀ (n : ℕ) (D : Digraph (Fin (2 * n))),
      D.IsLoopless → s ≤ D.minOutDegree →
        ∃ H : D.Subgraph, H.vertCard = n ∧ d ≤ H.minOutDegree} := by
  refine ⟨(3 ^ (s + 2) - 1) / 2, fun d hd ↦ ?_⟩
  let n : ℕ := (3 ^ (s + 2) - 1) / 2
  let D : Digraph (Fin (2 * n)) := steinerDeletedTournament (s + 2)
  have hs_le : s ≤ D.minOutDegree := by
    rw [minOutDegree_steinerDeletedTournament (by omega : 1 ≤ s + 2)]
    exact (Nat.le_add_right s 3).trans (add_three_le_half_three_pow_add_two_sub_one s)
  obtain ⟨H, hH_card, hd_le⟩ :=
    hd n D (isTournament_steinerDeletedTournament (s + 2)).isLoopless hs_le
  have hH_bound :=
    subdigraph_minOutDegree_steinerDeletedTournament_le (s + 2) (H := H) hH_card.le
  omega

/-- `maxGuaranteedSubdigraphOutDegree s` attains the defining property: every `2 * n`-vertex
loopless digraph of minimum out-degree at least `s` contains an `n`-vertex subdigraph of minimum
out-degree at least `maxGuaranteedSubdigraphOutDegree s`. -/
theorem maxGuaranteedSubdigraphOutDegree_spec {s n : ℕ} (D : Digraph (Fin (2 * n)))
    (hD : D.IsLoopless) (hs : s ≤ D.minOutDegree) :
    ∃ H : D.Subgraph, H.vertCard = n ∧ maxGuaranteedSubdigraphOutDegree s ≤ H.minOutDegree := by
  have hmem := Nat.sSup_mem (nonempty_guaranteedSubdigraphOutDegreeSet s)
    (bddAbove_guaranteedSubdigraphOutDegreeSet s)
  rw [← maxGuaranteedSubdigraphOutDegree_def] at hmem
  exact hmem n D hD hs

/-- **Greatest-integer characterization of `maxGuaranteedSubdigraphOutDegree s`**: a natural number
`d` is at most `maxGuaranteedSubdigraphOutDegree s` if and only if every `2 * n`-vertex loopless
digraph of minimum out-degree at least `s` contains an `n`-vertex subdigraph of minimum out-degree
at least `d`. -/
theorem le_maxGuaranteedSubdigraphOutDegree_iff {s d : ℕ} :
    d ≤ maxGuaranteedSubdigraphOutDegree s ↔
      ∀ (n : ℕ) (D : Digraph (Fin (2 * n))),
        D.IsLoopless → s ≤ D.minOutDegree →
          ∃ H : D.Subgraph, H.vertCard = n ∧ d ≤ H.minOutDegree := by
  refine ⟨fun hd n D hD hs ↦ ?_, fun hd ↦ ?_⟩
  · obtain ⟨H, hcard, hmin⟩ := maxGuaranteedSubdigraphOutDegree_spec D hD hs
    exact ⟨H, hcard, hd.trans hmin⟩
  · rw [maxGuaranteedSubdigraphOutDegree_def]
    exact le_csSup (bddAbove_guaranteedSubdigraphOutDegreeSet s) hd

/-- At `s = 0`, `maxGuaranteedSubdigraphOutDegree 0 = 0`, witnessed by `(⊥ : Digraph (Fin 2))`. -/
@[simp] theorem maxGuaranteedSubdigraphOutDegree_zero :
    maxGuaranteedSubdigraphOutDegree 0 = 0 := by
  refine Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (lt_of_not_ge fun h1 ↦ ?_))
  obtain ⟨H, hcard, hmin⟩ :=
    (le_maxGuaranteedSubdigraphOutDegree_iff.mp h1) 1 (⊥ : Digraph (Fin 2))
      Digraph.isLoopless_bot (Nat.zero_le _)
  have hne : H.verts.Nonempty :=
    (H.vertCard_pos_iff (Set.toFinite _)).mp (by omega)
  obtain ⟨v, hv⟩ := hne
  have hout0 : H.outDegree v = 0 :=
    Nat.eq_zero_of_le_zero ((H.outDegree_le_amb v).trans_eq (Digraph.outDegree_bot v))
  have := (H.minOutDegree_le hv).trans_eq hout0
  omega

/-- At `s = 1`, `maxGuaranteedSubdigraphOutDegree 1 = 0`, witnessed by the bidirected edge
`(⊤ : SimpleGraph (Fin 2)).toDigraph` of minimum out-degree `1` whose `1`-vertex subdigraphs all
have minimum out-degree `0`. -/
@[simp] theorem maxGuaranteedSubdigraphOutDegree_one :
    maxGuaranteedSubdigraphOutDegree 1 = 0 := by
  refine Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (lt_of_not_ge fun h1 ↦ ?_))
  let D : Digraph (Fin 2) := (⊤ : SimpleGraph (Fin 2)).toDigraph
  have hloop : D.IsLoopless := SimpleGraph.isLoopless_toDigraph ⊤
  have hminD : 1 ≤ D.minOutDegree := by
    rw [Digraph.le_minOutDegree_iff]
    intro v
    refine Nat.succ_le_of_lt (Digraph.outDegree_pos_iff.mpr ?_)
    fin_cases v
    · exact ⟨1, by simp [D]⟩
    · exact ⟨0, by simp [D]⟩
  obtain ⟨H, hcard, hmin⟩ := (le_maxGuaranteedSubdigraphOutDegree_iff.mp h1) 1 D hloop hminD
  have hne : H.verts.Nonempty :=
    (H.vertCard_pos_iff (Set.toFinite _)).mp (by omega)
  obtain ⟨v, hv⟩ := hne
  have hsub : H.outNeighborSet v ⊆ H.verts \ {v} := fun w hw ↦ by
    have hadj : H.Adj v w := Digraph.Subgraph.mem_outNeighborSet_iff.mp hw
    exact ⟨H.tail_vert hadj, fun heq ↦ hloop v (H.adj_sub (heq ▸ hadj))⟩
  have hout0 : H.outDegree v = 0 := by
    have hle : H.outDegree v ≤ (H.verts \ {v}).ncard := by
      rw [Digraph.Subgraph.outDegree_def]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    have hins : insert v (H.verts \ {v}) = H.verts :=
      Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem hv)
    have hncard := congrArg Set.ncard hins
    rw [Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
      ← Digraph.Subgraph.vertCard_def, hcard] at hncard
    omega
  have := (H.minOutDegree_le hv).trans_eq hout0
  omega

/-- Concrete upper bound at `s = 12` (`k = 3`, `2n = 26`): `maxGuaranteedSubdigraphOutDegree 12` is
at most `5`, strictly below `12 / 2 = 6`. -/
theorem maxGuaranteedSubdigraphOutDegree_twelve_le :
    maxGuaranteedSubdigraphOutDegree 12 ≤ 5 := by
  obtain ⟨H, hcard, hmin⟩ :=
    maxGuaranteedSubdigraphOutDegree_spec (steinerDeletedTournament 3)
      (isTournament_steinerDeletedTournament 3).isLoopless
      (by simpa using (minOutDegree_steinerDeletedTournament (by decide : 1 ≤ 3)).ge)
  exact hmin.trans (by
    simpa using subdigraph_minOutDegree_steinerDeletedTournament_le 3
      (H := H) (by simpa using hcard.le))

/-- **Logarithmic gap bound along `s_k = (3 ^ (k + 2) - 1) / 2 - 1`**: for every `k : ℕ`,
`(1 / 2 + steinerLittleO s_k) * Real.logb 3 s_k ≤ s_k / 2 - maxGuaranteedSubdigraphOutDegree s_k`.
-/
theorem steinerLittleO_mul_logb_le_sub_maxGuaranteedSubdigraphOutDegree (k : ℕ) :
    let s := (3 ^ (k + 2) - 1) / 2 - 1
    (1 / 2 + steinerLittleO s) * Real.logb 3 (s : ℝ) ≤
      (s : ℝ) / 2 - (maxGuaranteedSubdigraphOutDegree s : ℝ) := by
  intro s
  let n : ℕ := (3 ^ (k + 2) - 1) / 2
  have hmin : (steinerDeletedTournament (k + 2)).minOutDegree = s :=
    minOutDegree_steinerDeletedTournament (by omega : 1 ≤ k + 2)
  obtain ⟨H, hH_card, hd_le⟩ :=
    maxGuaranteedSubdigraphOutDegree_spec (steinerDeletedTournament (k + 2))
      (isTournament_steinerDeletedTournament (k + 2)).isLoopless hmin.ge
  have hH_real : (H.minOutDegree : ℝ) ≤
      (s : ℝ) / 2 - (1 / 2 + steinerLittleO s) * Real.logb 3 (s : ℝ) :=
    (subdigraph_minOutDegree_steinerDeletedTournament_le_real_of_vertCard_eq (k + 2)
      hH_card).trans_eq (steinerBound_eq_sub_steinerLittleO (by omega : 2 ≤ k + 2) rfl)
  have hd_real : (maxGuaranteedSubdigraphOutDegree s : ℝ) ≤ (H.minOutDegree : ℝ) :=
    Nat.cast_le.mpr hd_le
  linarith

/-- **Logarithmic `Ω(log s)` gap bound for `maxGuaranteedSubdigraphOutDegree`**: for every `δ > 0`,
frequently many `s : ℕ` satisfy
`(1 / 2 - δ) * Real.logb 3 s ≤ s / 2 - maxGuaranteedSubdigraphOutDegree s`. -/
theorem frequently_logb_le_sub_maxGuaranteedSubdigraphOutDegree {δ : ℝ} (hδ : 0 < δ) :
    ∃ᶠ s : ℕ in Filter.atTop,
      (1 / 2 - δ) * Real.logb 3 (s : ℝ) ≤
        (s : ℝ) / 2 - (maxGuaranteedSubdigraphOutDegree s : ℝ) := by
  obtain ⟨S₀, hS₀⟩ :=
    Filter.eventually_atTop.mp (Asymptotics.isLittleO_iff.mp isLittleO_steinerLittleO hδ)
  rw [Filter.frequently_atTop]
  intro N
  let k : ℕ := max N S₀
  let s : ℕ := (3 ^ (k + 2) - 1) / 2 - 1
  have hs_ge_k : k + 3 ≤ s := add_three_le_half_three_pow_add_two_sub_one k
  have hk_le_s : k ≤ s := (Nat.le_add_right k 3).trans hs_ge_k
  have hs3 : 3 ≤ s := (Nat.le_add_left 3 k).trans hs_ge_k
  have hs_N : N ≤ s := le_trans (le_max_left _ _) hk_le_s
  have hs_S₀ : S₀ ≤ s := le_trans (le_max_right _ _) hk_le_s
  have hnorm : ‖steinerLittleO s‖ ≤ δ := by
    simpa only [Pi.one_apply, norm_one, mul_one] using hS₀ s hs_S₀
  have hε_low : -δ ≤ steinerLittleO s := neg_le_of_abs_le hnorm
  have hlog_nonneg : 0 ≤ Real.logb 3 (s : ℝ) :=
    le_trans zero_le_one (one_le_logb_three_of_three_le hs3)
  have hmul :
      (1 / 2 - δ) * Real.logb 3 (s : ℝ) ≤
        (1 / 2 + steinerLittleO s) * Real.logb 3 (s : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hlog_nonneg
  exact ⟨s, hs_N, hmul.trans (steinerLittleO_mul_logb_le_sub_maxGuaranteedSubdigraphOutDegree k)⟩

/-- **Unboundedness of the gap `s / 2 - maxGuaranteedSubdigraphOutDegree s`**: for every `C : ℝ`,
frequently many `s : ℕ` satisfy `C ≤ s / 2 - maxGuaranteedSubdigraphOutDegree s`. -/
theorem frequently_le_sub_maxGuaranteedSubdigraphOutDegree (C : ℝ) :
    ∃ᶠ s : ℕ in Filter.atTop,
      C ≤ (s : ℝ) / 2 - (maxGuaranteedSubdigraphOutDegree s : ℝ) := by
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (2 * C)
  let k : ℕ := max N k₀
  let s : ℕ := (3 ^ (k + 2) - 1) / 2 - 1
  have hpow9 : 9 ≤ 3 ^ (k + 2) := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 2 ≤ k + 2)
  have hs_ge_k : k ≤ s :=
    (Nat.le_add_right k 3).trans (add_three_le_half_three_pow_add_two_sub_one k)
  have hs_N : N ≤ s := le_trans (le_max_left _ _) hs_ge_k
  have hgap := steinerLittleO_mul_logb_le_sub_maxGuaranteedSubdigraphOutDegree k
  have hid := steinerBound_eq_sub_steinerLittleO (k := k + 2) (s := s) (by omega) rfl
  have hn_pos : 1 ≤ (3 ^ (k + 2) - 1) / 2 := by omega
  have hs_cast : (s : ℝ) = ((3 : ℝ) ^ (k + 2) - 1) / 2 - 1 := by
    change (((3 ^ (k + 2) - 1) / 2 - 1 : ℕ) : ℝ) = _
    rw [Nat.cast_sub hn_pos, cast_half_three_pow_sub_one, Nat.cast_one]
  have hk_cast : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by exact_mod_cast rfl
  have hk_gt : 2 * C < (k : ℝ) := lt_of_lt_of_le hk₀ (Nat.cast_le.mpr (le_max_right N k₀))
  refine ⟨s, hs_N, ?_⟩
  linarith

end AlonProblemAndExtremalFunction

end Papers.arxiv_2210_12699
