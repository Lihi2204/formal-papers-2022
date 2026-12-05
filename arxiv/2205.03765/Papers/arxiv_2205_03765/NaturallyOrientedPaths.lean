module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mousumi Mandal, Dipak Kumar Pradhan,
   "Properties of symbolic powers of edge ideals of weighted oriented graphs", arXiv:2205.03765,
   https://arxiv.org/abs/2205.03765v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_03765.LeafContraction
public import Papers.arxiv_2205_03765.InducedPaths
public import Papers.arxiv_2205_03765.RootedTrees

import Mathlib.Data.Fin.VecNotation

/-!
# Symbolic and Ordinary Powers of Naturally Oriented Paths

Necessary and sufficient condition (`\label{kanoy2}` repaired) for the equality of symbolic and
ordinary powers of edge ideals of weighted naturally oriented paths `Digraph.orientedPath n`,
proven via sink-weight trivialization, the rooted-tree theorem,
leaf-edge contraction (`assocSymbolicPow_eq_pow_of_contract_source_leaf`), and the length-3 path
obstruction, together with the compiling `Digraph.orientedPath 4` counterexample
refuting the literal unamended `"some"` wording.

## Main declarations

- `IsNaturallyOrientedPathSuffixWeight`, `assocSymbolicPow_orientedPath_eq_pow_iff`,
  `assocSymbolicPow_eq_pow_of_isNaturallyOrientedPath`,
  `literal_kanoy2_some_false_orientedPath_four`.

## Source correspondence

Formalizes Theorem 2.16 (`\label{kanoy2}` of Banerjee–Das–Selvaraja cited in Section 2,
with the quantified suffix typo corrected from `"some j ≤ i ≤ n-1"` to `"all j ≤ i ≤ n-1"`)
from Mousumi Mandal and Dipak Kumar Pradhan, *Properties of symbolic powers of edge ideals of
weighted oriented graphs*, `arXiv:2205.03765v1`.

## Source formalization notes

- Unamended `\label{kanoy2}` states `"if w(x_j) ≥ 2 for some 1 < j < n then w(x_i) ≥ 2 for some
  j ≤ i ≤ n-1"`, which holds vacuously with `i = j` on `Digraph.orientedPath 4` with weights
  `![1, 2, 1, 1]`, even though `I^{(3)} ≠ I^3` (`literal_kanoy2_some_false_orientedPath_four`);
  repaired to `"for all j ≤ i ≤ n-1"` (`IsNaturallyOrientedPathSuffixWeight`).
-/

public section

namespace Papers.arxiv_2205_03765
/-! ### 1. Naturally oriented paths: Theorem 2.16 (`\label{kanoy2}` repaired) and counterexample -/

section NaturallyOrientedPaths

/-- Suffix nontrivial-weight condition for `Digraph.orientedPath n`: whenever an interior vertex
`j` (`0 < j.val`, `j.val + 1 < n`) carries `2 ≤ w j`, every subsequent interior vertex `i`
(`j.val ≤ i.val`, `i.val + 1 < n`) also carries `2 ≤ w i`. -/
def IsNaturallyOrientedPathSuffixWeight {n : ℕ} (w : Fin n → ℕ) : Prop :=
  ∀ j i : Fin n, 0 < j.val → j.val ≤ i.val → i.val + 1 < n → 2 ≤ w j → 2 ≤ w i

lemma isNaturallyOrientedPathSuffixWeight_def {n : ℕ} (w : Fin n → ℕ) :
    IsNaturallyOrientedPathSuffixWeight w =
      ∀ j i : Fin n, 0 < j.val → j.val ≤ i.val → i.val + 1 < n → 2 ≤ w j → 2 ≤ w i :=
  Eq.refl _

@[simp, grind =] theorem isNaturallyOrientedPathSuffixWeight_iff {n : ℕ} {w : Fin n → ℕ} :
    IsNaturallyOrientedPathSuffixWeight w ↔
      ∀ j i : Fin n, 0 < j.val → j.val ≤ i.val → i.val + 1 < n → 2 ≤ w j → 2 ≤ w i :=
  .rfl

private lemma undirectedDegree_orientedPath_zero_eq_one {n : ℕ} (hn : 2 ≤ n) :
    undirectedDegree (Digraph.orientedPath n) ⟨0, by omega⟩ = 1 := by
  rw [undirectedDegree_def]
  have hset : undirectedNeighborSet (Digraph.orientedPath n) ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
    ext v; simp only [mem_undirectedNeighborSet_iff, Digraph.orientedPath_adj,
      Set.mem_singleton_iff, Fin.ext_iff]
    omega
  rw [hset, Set.ncard_singleton]

private lemma undirectedDegree_orientedPath_last_eq_one {n : ℕ} (hn : 2 ≤ n) :
    undirectedDegree (Digraph.orientedPath n) ⟨n - 1, by omega⟩ = 1 := by
  rw [undirectedDegree_def]
  have hset : undirectedNeighborSet (Digraph.orientedPath n) ⟨n - 1, by omega⟩ =
      {⟨n - 2, by omega⟩} := by
    ext v; simp only [mem_undirectedNeighborSet_iff, Digraph.orientedPath_adj,
      Set.mem_singleton_iff, Fin.ext_iff]
    omega
  rw [hset, Set.ncard_singleton]

private lemma interior_of_two_le_undirectedDegree_orientedPath {n : ℕ} (hn : 2 ≤ n)
    {v : Fin n} (hdeg : 2 ≤ undirectedDegree (Digraph.orientedPath n) v) :
    0 < v.val ∧ v.val + 1 < n := by
  refine ⟨Nat.pos_of_ne_zero fun hv0 ↦ ?_, Nat.lt_of_not_ge fun hvn ↦ ?_⟩
  · have hv : v = ⟨0, by omega⟩ := Fin.ext hv0
    rw [hv, undirectedDegree_orientedPath_zero_eq_one hn] at hdeg; omega
  · have hv : v = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; have := v.isLt; omega)
    rw [hv, undirectedDegree_orientedPath_last_eq_one hn] at hdeg; omega

private lemma orientedPath_eq_pow_all_s {R : Type*} [CommRing R] [IsDomain R] :
    ∀ n : ℕ, ∀ (w : Fin n → ℕ), IsWeightedOrientedGraph (Digraph.orientedPath n) w →
      IsNaturallyOrientedPathSuffixWeight w → ∀ s : ℕ,
        assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R (Digraph.orientedPath n) w) s =
          MvPolynomial.weightedEdgeIdeal R (Digraph.orientedPath n) w ^ s := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hD hsuf s
    rcases eq_or_ne s 0 with rfl | hs0
    · simp [assocSymbolicPow_zero]
    rcases eq_or_ne s 1 with rfl | hs1
    · rw [assocSymbolicPow_weightedEdgeIdeal_one R hD, pow_one]
    by_cases hn2 : n < 2
    · have hbot : MvPolynomial.weightedEdgeIdeal R (Digraph.orientedPath n) w = ⊥ := by
        rw [MvPolynomial.weightedEdgeIdeal_def, Ideal.span_eq_bot]
        rintro _ ⟨u, v, huv, rfl⟩
        rw [Digraph.orientedPath_adj] at huv
        have := u.isLt; have := v.isLt; omega
      have h_empty : IsStrongVertexCover (Digraph.orientedPath n) w ∅ :=
        isStrongVertexCover_iff.mpr ⟨isVertexCover_iff.mpr fun u v huv ↦ by
          rw [Digraph.orientedPath_adj] at huv; have := u.isLt; have := v.isLt; omega,
          fun x hx ↦ (Set.notMem_empty x (coverL3_subset _ ∅ hx)).elim⟩
      obtain ⟨Cmax, _, hCmax⟩ := h_empty.exists_subset_isMaximalStrongVertexCover
      have hsub_bot : coverSubIdeal R (Digraph.orientedPath n) w Cmax = ⊥ := by
        refine le_antisymm ?_ bot_le
        refine (coverSubIdeal_def R _ w Cmax ▸
          iInf₂_le_of_le ∅ h_empty (iInf_le _ (Set.empty_subset Cmax))).trans ?_
        rw [coverIrreducibleIdeal_def, Ideal.span_le]
        rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        · exact (Set.notMem_empty x (coverL1_subset _ ∅ hx)).elim
        · exact (Set.notMem_empty x (hx.elim (coverL2_subset _ ∅ ·) (coverL3_subset _ ∅ ·))).elim
      refine le_antisymm ?_ (pow_le_assocSymbolicPow _ s)
      rw [assocSymbolicPow_weightedEdgeIdeal_eq_iInf_isMaximalStrongVertexCover R hD s]
      exact (iInf₂_le Cmax hCmax).trans (hsub_bot ▸ Ideal.pow_right_mono bot_le s)
    · have hn : 2 ≤ n := not_lt.mp hn2
      rw [assocSymbolicPow_eq_pow_sinkTrivialWeight_iff R hD s]
      let w' := sinkTrivialWeight (Digraph.orientedPath n) w
      have hD' : IsWeightedOrientedGraph (Digraph.orientedPath n) w' := hD.sinkTrivialWeight
      have hnot_sink_int : ∀ v : Fin n, v.val + 1 < n → ¬ (Digraph.orientedPath n).IsSink v :=
        fun v hv hs ↦ hs ⟨v.val + 1, hv⟩ (by rw [Digraph.orientedPath_adj])
      have hsuf' : IsNaturallyOrientedPathSuffixWeight w' := fun j i hj hji hi hwj ↦ by
        dsimp [w'] at hwj ⊢
        rw [sinkTrivialWeight_of_not_isSink (hnot_sink_int j (by omega))] at hwj
        rw [sinkTrivialWeight_of_not_isSink (hnot_sink_int i hi)]
        exact hsuf j i hj hji hi hwj
      by_cases hn3 : n < 3
      · have hn_eq : n = 2 := by omega
        subst hn_eq
        refine assocSymbolicPow_weightedEdgeIdeal_eq_pow_of_isRootedTree R hD'
          (Digraph.isRootedTree_orientedPath (by omega)) (x₀ := ⟨0, by omega⟩)
          (Digraph.isSource_iff.mpr fun u hu ↦ by
            rw [Digraph.orientedPath_adj] at hu; dsimp at hu; omega)
          (undirectedDegree_orientedPath_zero_eq_one le_rfl) (fun v hdeg ↦ ?_) s
        obtain ⟨h1, h2⟩ := interior_of_two_le_undirectedDegree_orientedPath le_rfl hdeg
        omega
      · have hn3' : 3 ≤ n := not_lt.mp hn3
        by_cases hw1 : 2 ≤ w' ⟨1, by omega⟩
        · refine assocSymbolicPow_weightedEdgeIdeal_eq_pow_of_isRootedTree R hD'
            (Digraph.isRootedTree_orientedPath (by omega)) (x₀ := ⟨0, by omega⟩)
            (Digraph.isSource_iff.mpr fun u hu ↦ by
              rw [Digraph.orientedPath_adj] at hu; dsimp at hu; omega)
            (undirectedDegree_orientedPath_zero_eq_one hn) (fun v hdeg ↦ ?_) s
          obtain ⟨h1, h2⟩ := interior_of_two_le_undirectedDegree_orientedPath hn hdeg
          exact hsuf' ⟨1, by omega⟩ v (by simp) h1 h2 hw1
        · have hw1_eq : w' ⟨1, by omega⟩ = 1 := by
            have := hD'.one_le_weight ⟨1, by omega⟩; omega
          let x₀ : Fin n := ⟨0, by omega⟩
          let x₁ : Fin n := ⟨1, by omega⟩
          refine assocSymbolicPow_eq_pow_of_contract_source_leaf R hD' (x₀ := x₀) (x₁ := x₁)
            (Digraph.isSource_iff.mpr fun u hu ↦ by
              rw [Digraph.orientedPath_adj] at hu; dsimp [x₀] at hu; omega)
            (by rw [Digraph.orientedPath_adj])
            (fun y hy ↦ by
              rw [Digraph.orientedPath_adj] at hy; exact Fin.ext (by dsimp [x₀, x₁] at hy ⊢; omega))
            (fun u hu ↦ by
              rw [Digraph.orientedPath_adj] at hu; exact Fin.ext (by dsimp [x₀, x₁] at hu ⊢; omega))
            hw1_eq s (fun k _ ↦ ?_) (fun k _ ↦ ?_)
          · let T₁ : Set (Fin n) := {v : Fin n | v ≠ x₀}
            let φ₁ : ((Digraph.orientedPath n).induce T₁).Iso (Digraph.orientedPath (n - 1)) :=
              { toFun := fun v ↦ ⟨v.1.val - 1, by
                  have hne : v.1.val ≠ 0 := fun h ↦ v.2 (Fin.ext h)
                  have := v.1.isLt; omega⟩
                invFun := fun i ↦ ⟨⟨i.val + 1, by omega⟩, fun h ↦ by
                  have := congrArg Fin.val h; dsimp [x₀] at this; omega⟩
                left_inv := fun v ↦ Subtype.ext (Fin.ext (by
                  have hne : v.1.val ≠ 0 := fun h ↦ v.2 (Fin.ext h); dsimp; omega))
                right_inv := fun i ↦ Fin.ext (by simp)
                map_rel_iff' := by
                  intro a b; simp only [Digraph.induce_adj, Digraph.orientedPath_adj]
                  have ha : a.1.val ≠ 0 := fun h ↦ a.2 (Fin.ext h)
                  have hb : b.1.val ≠ 0 := fun h ↦ b.2 (Fin.ext h)
                  dsimp; omega }
            let w₁ : Fin (n - 1) → ℕ := fun i ↦ w' ⟨i.val + 1, by omega⟩
            have hD₁_ok : IsWeightedOrientedGraph (Digraph.orientedPath (n - 1)) w₁ := by
              rw [isWeightedOrientedGraph_iff]
              refine ⟨Digraph.isOriented_orientedPath _, fun i ↦ hD'.one_le_weight _, fun i hi ↦ ?_⟩
              have hi0 : i.val = 0 := by_contra fun hne ↦ hi.not_adj ⟨i.val - 1, by omega⟩
                (by rw [Digraph.orientedPath_adj]; dsimp; omega)
              have hi1 : (⟨i.val + 1, by omega⟩ : Fin n) = x₁ := Fin.ext (by simp [x₁, hi0])
              dsimp [w₁]; rw [hi1, hw1_eq]
            have hwφ₁ : ∀ u : T₁, inducedWeight (Digraph.orientedPath n) w' T₁ u = w₁ (φ₁ u) := by
              intro u
              have hu_eq : (⟨(φ₁ u).val + 1, by omega⟩ : Fin n) = u.1 := Fin.ext (by
                have hne : u.1.val ≠ 0 := fun h ↦ u.2 (Fin.ext h); dsimp [φ₁]; omega)
              dsimp [w₁]; rw [hu_eq]
              by_cases hs : ((Digraph.orientedPath n).induce T₁).IsSource u
              · have hu1 : u.1 = x₁ := by
                  by_contra hne
                  have hu0 : u.1.val ≠ 0 := fun h ↦ u.2 (Fin.ext h)
                  have hge : 2 ≤ u.1.val := by
                    have : u.1.val ≠ 1 := fun h ↦ hne (Fin.ext h); omega
                  exact hs.not_adj ⟨⟨u.1.val - 1, by omega⟩, fun h ↦ by
                      have := congrArg Fin.val h; dsimp [x₀] at this; omega⟩
                    (Digraph.induce_adj.mpr (by rw [Digraph.orientedPath_adj]; dsimp; omega))
                rw [inducedWeight_of_isSource hs, hu1, hw1_eq]
              · exact inducedWeight_of_not_isSource hs
            have hsuf₁ : IsNaturallyOrientedPathSuffixWeight w₁ := fun j i hj hji hi hwj ↦ by
              dsimp [w₁] at hwj ⊢
              exact hsuf' ⟨j.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩
                (by simp) (by dsimp; omega) (by dsimp; omega) hwj
            exact (assocSymbolicPow_eq_pow_iff_of_iso R φ₁ (hD'.induce T₁) hD₁_ok hwφ₁ k).mpr
              (ih (n - 1) (by omega) w₁ hD₁_ok hsuf₁ k)
          · let T₂ : Set (Fin n) := {v : Fin n | v ≠ x₀ ∧ v ≠ x₁}
            let φ₂ : ((Digraph.orientedPath n).induce T₂).Iso (Digraph.orientedPath (n - 2)) :=
              { toFun := fun v ↦ ⟨v.1.val - 2, by
                  have h0 : v.1.val ≠ 0 := fun h ↦ v.2.1 (Fin.ext h)
                  have h1 : v.1.val ≠ 1 := fun h ↦ v.2.2 (Fin.ext h)
                  have := v.1.isLt; omega⟩
                invFun := fun i ↦ ⟨⟨i.val + 2, by omega⟩,
                  fun h ↦ by have := congrArg Fin.val h; dsimp [x₀] at this; omega,
                  fun h ↦ by have := congrArg Fin.val h; dsimp [x₁] at this; omega⟩
                left_inv := fun v ↦ Subtype.ext (Fin.ext (by
                  have h0 : v.1.val ≠ 0 := fun h ↦ v.2.1 (Fin.ext h)
                  have h1 : v.1.val ≠ 1 := fun h ↦ v.2.2 (Fin.ext h)
                  dsimp; omega))
                right_inv := fun i ↦ Fin.ext (by simp)
                map_rel_iff' := by
                  intro a b; simp only [Digraph.induce_adj, Digraph.orientedPath_adj]
                  have ha0 : a.1.val ≠ 0 := fun h ↦ a.2.1 (Fin.ext h)
                  have ha1 : a.1.val ≠ 1 := fun h ↦ a.2.2 (Fin.ext h)
                  have hb0 : b.1.val ≠ 0 := fun h ↦ b.2.1 (Fin.ext h)
                  have hb1 : b.1.val ≠ 1 := fun h ↦ b.2.2 (Fin.ext h)
                  dsimp; omega }
            let w₂ : Fin (n - 2) → ℕ := fun i ↦ if i.val = 0 then 1 else w' ⟨i.val + 2, by omega⟩
            have hD₂_ok : IsWeightedOrientedGraph (Digraph.orientedPath (n - 2)) w₂ := by
              rw [isWeightedOrientedGraph_iff]
              refine ⟨Digraph.isOriented_orientedPath _, fun i ↦ ?_, fun i hi ↦ ?_⟩
              · by_cases hi0 : i.val = 0
                · simp [w₂, hi0]
                · simp [w₂, hi0, hD'.one_le_weight]
              · have hi0 : i.val = 0 := by_contra fun hne ↦ hi.not_adj ⟨i.val - 1, by omega⟩
                  (by rw [Digraph.orientedPath_adj]; dsimp; omega)
                simp [w₂, hi0]
            have hwφ₂ : ∀ u : T₂, inducedWeight (Digraph.orientedPath n) w' T₂ u = w₂ (φ₂ u) := by
              intro u
              have hsrc_iff : ((Digraph.orientedPath n).induce T₂).IsSource u ↔ (φ₂ u).val = 0 := by
                rw [← Digraph.Iso.isSource_iff φ₂]
                refine ⟨fun hs ↦ by_contra fun hne ↦ hs.not_adj ⟨(φ₂ u).val - 1, by omega⟩
                    (by rw [Digraph.orientedPath_adj]; dsimp; omega),
                  fun hz ↦ Digraph.isSource_iff.mpr fun v hv ↦ by
                    rw [Digraph.orientedPath_adj] at hv; omega⟩
              by_cases hs : ((Digraph.orientedPath n).induce T₂).IsSource u
              · rw [inducedWeight_of_isSource hs]
                simp [w₂, hsrc_iff.mp hs]
              · have hne : (φ₂ u).val ≠ 0 := mt hsrc_iff.mpr hs
                rw [inducedWeight_of_not_isSource hs]
                simp only [w₂, hne, ↓reduceIte]
                congr 1; exact Fin.ext (by
                  have h0 : u.1.val ≠ 0 := fun h ↦ u.2.1 (Fin.ext h)
                  have h1 : u.1.val ≠ 1 := fun h ↦ u.2.2 (Fin.ext h)
                  dsimp [φ₂]; omega)
            have hsuf₂ : IsNaturallyOrientedPathSuffixWeight w₂ := fun j i hj hji hi hwj ↦ by
              have hj0 : j.val ≠ 0 := by omega
              have hi0 : i.val ≠ 0 := by omega
              simp only [w₂, hj0, hi0, ↓reduceIte] at hwj ⊢
              exact hsuf' ⟨j.val + 2, by omega⟩ ⟨i.val + 2, by omega⟩
                (by simp) (by dsimp; omega) (by dsimp; omega) hwj
            exact (assocSymbolicPow_eq_pow_iff_of_iso R φ₂ (hD'.induce T₂) hD₂_ok hwφ₂ k).mpr
              (ih (n - 2) (by omega) w₂ hD₂_ok hsuf₂ k)

/-- **Theorem 2.16 (`\label{kanoy2}` repaired)**: for a weighted naturally oriented path
`Digraph.orientedPath n` on `n` vertices over an integral domain `R`, all symbolic powers `s ≥ 2`
equal ordinary powers if and only if `IsNaturallyOrientedPathSuffixWeight w` holds (i.e., once an
interior vertex has weight `≥ 2`, **all** subsequent interior vertices also have weight `≥ 2`). -/
theorem assocSymbolicPow_orientedPath_eq_pow_iff (R : Type*) [CommRing R] [IsDomain R] {n : ℕ}
    {w : Fin n → ℕ} (hD : IsWeightedOrientedGraph (Digraph.orientedPath n) w) :
    (∀ s : ℕ, 2 ≤ s →
        assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R (Digraph.orientedPath n) w) s =
          MvPolynomial.weightedEdgeIdeal R (Digraph.orientedPath n) w ^ s) ↔
      IsNaturallyOrientedPathSuffixWeight w := by
  refine ⟨fun heq ↦ fun j i hj hji hi hwj ↦ ?_,
    fun hsuf s _ ↦ orientedPath_eq_pow_all_s n w hD hsuf s⟩
  by_contra hlt
  have hnot_w : w i = 1 := by have := hD.one_le_weight i; omega
  have hex : ∃ m : ℕ, j.val ≤ m ∧ m ≤ i.val ∧ ∃ hm : m < n, w ⟨m, hm⟩ = 1 :=
    ⟨i.val, hji, le_rfl, i.isLt, hnot_w⟩
  let m₀ : ℕ := Nat.find hex
  have hm₀_spec := Nat.find_spec hex
  have hm₀_lt : m₀ < n := hm₀_spec.2.2.1
  have hm₀_w : w ⟨m₀, hm₀_lt⟩ = 1 := hm₀_spec.2.2.2
  have hm₀_gt : j.val < m₀ := by
    refine lt_of_le_of_ne hm₀_spec.1 fun heq_jm ↦ ?_
    have hwm : w ⟨m₀, hm₀_lt⟩ = w j := by congr 1; exact Fin.ext heq_jm.symm
    omega
  have hm₀_prev : 2 ≤ w ⟨m₀ - 1, by omega⟩ := by
    by_contra hlt_prev
    have hprev_eq : w ⟨m₀ - 1, by omega⟩ = 1 := by
      have := hD.one_le_weight ⟨m₀ - 1, by omega⟩; omega
    have hm₀_min := Nat.find_min hex (m := m₀ - 1) (by omega)
    exact hm₀_min ⟨by omega, by omega, by omega, hprev_eq⟩
  let v₀ : Fin n := ⟨m₀ - 2, by omega⟩
  let v₁ : Fin n := ⟨m₀ - 1, by omega⟩
  let v₂ : Fin n := ⟨m₀, hm₀_lt⟩
  let v₃ : Fin n := ⟨m₀ + 1, by omega⟩
  have hin : ∀ v : Fin n, (Digraph.orientedPath n).inNeighborSet v |>.Subsingleton := by
    intro v x hx y hy
    rw [Digraph.mem_inNeighborSet_iff, Digraph.orientedPath_adj] at hx hy
    exact Fin.ext (by omega)
  exact (assocSymbolicPow_three_ne_pow_of_induced_path_three R hD hin
      (v₀ := v₀) (v₁ := v₁) (v₂ := v₂) (v₃ := v₃)
      (by intro h; have := congrArg Fin.val h; dsimp [v₀, v₂] at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp [v₀, v₃] at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp [v₁, v₃] at this; omega)
      (by rw [Digraph.orientedPath_adj]; dsimp [v₀, v₁]; omega)
      (by rw [Digraph.orientedPath_adj]; dsimp [v₁, v₂]; omega)
      (by rw [Digraph.orientedPath_adj])
      (fun u v hu hv huv ↦ by
        rw [Digraph.orientedPath_adj] at huv
        rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
          first | exact .inl ⟨rfl, rfl⟩ | exact .inr (.inl ⟨rfl, rfl⟩) |
            exact .inr (.inr ⟨rfl, rfl⟩) | exfalso; dsimp [v₀, v₁, v₂, v₃] at huv; omega)
      hm₀_prev hm₀_w)
    (heq 3 (by omega))

/-- Isomorphism-invariant form of Theorem 2.16 (`\label{kanoy2}` repaired) for any weighted
naturally oriented path `(D, w)` on finite `V`. -/
theorem assocSymbolicPow_eq_pow_of_isNaturallyOrientedPath (R : Type*) [CommRing R] [IsDomain R]
    {V : Type*} [Finite V] {n : ℕ} {D : Digraph V} {w : V → ℕ}
    (hD : IsWeightedOrientedGraph D w) (φ : D.Iso (Digraph.orientedPath n))
    (hsuf : IsNaturallyOrientedPathSuffixWeight (fun i : Fin n ↦ w (φ.symm i))) (s : ℕ) :
    assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R D w) s =
      MvPolynomial.weightedEdgeIdeal R D w ^ s := by
  let w' : Fin n → ℕ := fun i ↦ w (φ.symm i)
  have hD' : IsWeightedOrientedGraph (Digraph.orientedPath n) w' := by
    rw [isWeightedOrientedGraph_iff]
    refine ⟨Digraph.isOriented_orientedPath n, fun i ↦ hD.one_le_weight _, fun i hi ↦ ?_⟩
    exact hD.weight_eq_one_of_isSource ((Digraph.Iso.isSource_iff φ.symm).mpr hi)
  have hwφ : ∀ u : V, w u = w' (φ u) := fun u ↦ by dsimp [w']; simp
  exact (assocSymbolicPow_eq_pow_iff_of_iso R φ hD hD' hwφ s).mpr
    (orientedPath_eq_pow_all_s n w' hD' hsuf s)

/-- Compiling counterexample to the literal unamended wording of `\label{kanoy2}` (`"if w(x_j) ≥ 2
for some 1 < j < n then w(x_i) ≥ 2 for some j ≤ i ≤ n - 1"`): on `Digraph.orientedPath 4` with
weights `![1, 2, 1, 1]`, taking `i = j` satisfies the literal existential condition, yet
`assocSymbolicPow (weightedEdgeIdeal R (orientedPath 4) w) 3 ≠ ... ^ 3`. -/
theorem literal_kanoy2_some_false_orientedPath_four (R : Type*) [CommRing R] [IsDomain R] :
    ∃ w : Fin 4 → ℕ,
      IsWeightedOrientedGraph (Digraph.orientedPath 4) w ∧
      (∀ j : Fin 4, 0 < j.val → j.val + 1 < 4 → 2 ≤ w j →
        ∃ i : Fin 4, j.val ≤ i.val ∧ i.val + 1 < 4 ∧ 2 ≤ w i) ∧
      assocSymbolicPow (MvPolynomial.weightedEdgeIdeal R (Digraph.orientedPath 4) w) 3 ≠
        MvPolynomial.weightedEdgeIdeal R (Digraph.orientedPath 4) w ^ 3 := by
  let w : Fin 4 → ℕ := ![1, 2, 1, 1]
  have hD : IsWeightedOrientedGraph (Digraph.orientedPath 4) w := by
    rw [isWeightedOrientedGraph_iff]
    refine ⟨Digraph.isOriented_orientedPath 4, fun i ↦ ?_, fun i hi ↦ ?_⟩
    · fin_cases i <;> decide
    · rcases i with ⟨_ | k, hk⟩
      · rfl
      · exact (hi.not_adj ⟨k, by omega⟩ (by rw [Digraph.orientedPath_adj])).elim
  refine ⟨w, hD, fun j _ hj4 hwj ↦ ⟨j, le_rfl, hj4, hwj⟩, ?_⟩
  have hin : ∀ v : Fin 4, ((Digraph.orientedPath 4).inNeighborSet v).Subsingleton := by
    intro v x hx y hy
    rw [Digraph.mem_inNeighborSet_iff, Digraph.orientedPath_adj] at hx hy
    exact Fin.ext (by omega)
  refine assocSymbolicPow_three_ne_pow_of_induced_path_three R hD hin
    (v₀ := 0) (v₁ := 1) (v₂ := 2) (v₃ := 3)
    (by decide) (by decide) (by decide)
    (by simp [Digraph.orientedPath_adj])
    (by simp [Digraph.orientedPath_adj])
    (by simp [Digraph.orientedPath_adj])
    (fun u v _ _ huv ↦ ?_) (by decide) rfl
  rw [Digraph.orientedPath_adj] at huv
  fin_cases u <;> fin_cases v <;> simp_all

end NaturallyOrientedPaths

end Papers.arxiv_2205_03765
