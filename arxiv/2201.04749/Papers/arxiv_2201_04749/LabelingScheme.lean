module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avah Banerjee, "An adjacency labeling
   scheme based on a tree-decomposition", arXiv:2201.04749, https://arxiv.org/abs/2201.04749.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_04749.SuperBush
public import Papers.arxiv_2201_04749.CaterpillarDecomp
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

/-!
# Adjacency Labeling Schemes for Clique-Width and `w`-Probe `𝒞_k`-Graphs

This module formalizes the main theorems of Avah Banerjee, *"An adjacency labeling scheme based
on a tree-decomposition"* (`arXiv:2201.04749`, `main.tex`):

## Main definitions

- `cliqueWidthLabelBits`: explicit bit budget `if k ≤ 1 then 0 else (2 * k + 2) * Nat.log 2 n`
  for `n`-vertex graphs of clique-width at most `k`.

## Main results

- **Theorem 1 (`thm: clique width tree`, `main.tex:234-237, 464-550`)**:
  - `exists_adjacencyLabeling_cliqueWidth`: every finite graph family `cliqueWidthFamily V k`
    admits an adjacency labeling scheme of `cliqueWidthLabelBits k (Fintype.card V)` bits.
  - `cliqueWidthLabelBits_le_three_mul_log` and `cliqueWidthLabelBits_le_three_mul_log_k_log`:
    explicit real upper bounds `≤ 3 * k * log₂ n` and `≤ 3 * k * log₂ k * log₂ n` for all
    `k ≥ 1`, `n ≥ 1`.
  - `isEfficient_cliqueWidthFamily`: for fixed `k`, graphs of clique-width at most `k` admit an
    efficient (`O(log n)`-bit) adjacency labeling scheme (`main.tex:166`).
  - `adjacencyLabeling_cliqueWidth_lower_bound` and
    `adjacencyLabeling_cliqueWidth_log_lower_bound`: matching-graph information-theoretic
    optimality lower bound `(n / 2)! ≤ 2^(n * L)` and `(1 / 15) * log₂ n ≤ L` for all `k ≥ 2`,
    `n ≥ 16` (`main.tex:236`).
- **Corollary 1 (`cor: gen tree`, `main.tex:241-249`) & Probe Bounds (`main.tex:220-223`)**:
  - `probe_adj_iff`: exact adjacency characterization for `IsProbeGraph`.
  - `exists_adjacencyLabeling_probe_cliqueWidth`: `(cliqueWidthLabelBits k n + w)`-bit adjacency
    labeling scheme for `w`-probe `𝒞_k`-graphs (`probeCliqueWidthFamily V k w`), with real upper
    bound `probeCliqueWidthLabelBits_bound`.
  - `IsProbeGraph.hasCliqueWidth_mul_two_pow`: every `w`-probe `𝒞_k`-graph has clique-width at
    most `k * 2 ^ w` (`main.tex:223`).
- **Induced universal graphs (`main.tex:164`)**:
  - `exists_poly_inducedUniversal_of_efficient_labeling`: any hereditary graph property with an
    efficient adjacency labeling scheme admits polynomial-size induced universal graphs.
- **Non-degenerate witnesses**: `witness_probe_cliqueWidth` and
  `witness_nonCaterpillar_inCaterpillarClass`.
-/

public section

namespace Papers.arxiv_2201_04749

open SimpleGraph

/-! ### 1. Bit-Packing Helpers and Recursive `d`-Level Tree Labeling -/

section BitPacking

private def splitHead (m n : ℕ) (b : Cslib.BitString (m + n)) : Cslib.BitString m :=
  fun i ↦ b ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩

private def splitTail (m n : ℕ) (b : Cslib.BitString (m + n)) : Cslib.BitString n :=
  fun i ↦ b ⟨m + i.1, Nat.add_lt_add_left i.2 m⟩

private def concatBits (m n : ℕ) (a : Cslib.BitString m) (b : Cslib.BitString n) :
    Cslib.BitString (m + n) :=
  fun i ↦ if h : i.1 < m then a ⟨i.1, h⟩ else b ⟨i.1 - m, by omega⟩

private theorem splitHead_concatBits (m n : ℕ) (a : Cslib.BitString m) (b : Cslib.BitString n) :
    splitHead m n (concatBits m n a b) = a := by
  funext i
  simp [splitHead, concatBits, i.2]

private theorem splitTail_concatBits (m n : ℕ) (a : Cslib.BitString m) (b : Cslib.BitString n) :
    splitTail m n (concatBits m n a b) = b := by
  funext i
  have hnot : ¬ (m + i.1 < m) := by omega
  simp [splitTail, concatBits, hnot]

private def encodeFin3 : Fin 3 → Cslib.BitString 2
  | ⟨0, _⟩ => fun _ ↦ false
  | ⟨1, _⟩ => fun i ↦ decide (i.1 = 1)
  | ⟨2, _⟩ => fun i ↦ decide (i.1 = 0)

private def decodeFin3 (b : Cslib.BitString 2) : Fin 3 :=
  if b ⟨0, by decide⟩ then ⟨2, by decide⟩
  else if b ⟨1, by decide⟩ then ⟨1, by decide⟩
  else ⟨0, by decide⟩

private theorem decodeFin3_encodeFin3 (p : Fin 3) : decodeFin3 (encodeFin3 p) = p := by
  fin_cases p <;> rfl

private abbrev levelWidth (k : ℕ) : ℕ := 2 + (k + k)

private def encodeLevel (k : ℕ) (p : Fin 3) (s₁ s₂ : Cslib.BitString k) :
    Cslib.BitString (levelWidth k) :=
  concatBits 2 (k + k) (encodeFin3 p) (concatBits k k s₁ s₂)

private def levelPart (k : ℕ) (f : Cslib.BitString (levelWidth k)) : Fin 3 :=
  decodeFin3 (splitHead 2 (k + k) f)

private def levelSlot1 (k : ℕ) (f : Cslib.BitString (levelWidth k)) : Cslib.BitString k :=
  splitHead k k (splitTail 2 (k + k) f)

private def levelSlot2 (k : ℕ) (f : Cslib.BitString (levelWidth k)) : Cslib.BitString k :=
  splitTail k k (splitTail 2 (k + k) f)

private theorem levelPart_encodeLevel (k : ℕ) (p : Fin 3) (s₁ s₂ : Cslib.BitString k) :
    levelPart k (encodeLevel k p s₁ s₂) = p := by
  simp [levelPart, encodeLevel, splitHead_concatBits, decodeFin3_encodeFin3]

private theorem levelSlot1_encodeLevel (k : ℕ) (p : Fin 3) (s₁ s₂ : Cslib.BitString k) :
    levelSlot1 k (encodeLevel k p s₁ s₂) = s₁ := by
  simp [levelSlot1, encodeLevel, splitTail_concatBits, splitHead_concatBits]

private theorem levelSlot2_encodeLevel (k : ℕ) (p : Fin 3) (s₁ s₂ : Cslib.BitString k) :
    levelSlot2 k (encodeLevel k p s₁ s₂) = s₂ := by
  simp [levelSlot2, encodeLevel, splitTail_concatBits]

private def oneHot {k : ℕ} (c : Fin k) : Cslib.BitString k :=
  fun i ↦ i == c

private def bitDot {k : ℕ} (a b : Cslib.BitString k) : Bool :=
  (List.finRange k).any (fun c ↦ a c && b c)

private theorem bitDot_oneHot_right {k : ℕ} (a : Cslib.BitString k) (c : Fin k) :
    bitDot a (oneHot c) = a c := by
  apply Bool.eq_iff_iff.mpr
  simp only [bitDot, oneHot, List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨x, hax, hxc⟩ ↦ hxc ▸ hax, fun hac ↦ ⟨c, hac, rfl⟩⟩

private def recLen (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => levelWidth k + recLen k d

private theorem recLen_eq_mul (k d : ℕ) : recLen k d = (2 * k + 2) * d := by
  induction d with
  | zero => simp [recLen]
  | succ d ih =>
      simp only [recLen, ih]
      dsimp only [levelWidth]
      ring

private def decodeTree (k : ℕ) :
    (d : ℕ) → Cslib.BitString (recLen k d) → Cslib.BitString (recLen k d) → Bool
  | 0, _, _ => false
  | d + 1, lu, lv =>
      let fu := splitHead (levelWidth k) (recLen k d) lu
      let fv := splitHead (levelWidth k) (recLen k d) lv
      let pu := levelPart k fu
      let pv := levelPart k fv
      if pu = pv then
        decodeTree k d (splitTail (levelWidth k) (recLen k d) lu)
          (splitTail (levelWidth k) (recLen k d) lv)
      else if pu < pv then
        if pu.1 = 0 ∧ pv.1 = 1 then bitDot (levelSlot1 k fu) (levelSlot2 k fv)
        else if pu.1 = 0 ∧ pv.1 = 2 then bitDot (levelSlot2 k fu) (levelSlot1 k fv)
        else bitDot (levelSlot1 k fu) (levelSlot1 k fv)
      else
        if pv.1 = 0 ∧ pu.1 = 1 then bitDot (levelSlot1 k fv) (levelSlot2 k fu)
        else if pv.1 = 0 ∧ pu.1 = 2 then bitDot (levelSlot2 k fv) (levelSlot1 k fu)
        else bitDot (levelSlot1 k fv) (levelSlot1 k fu)

private theorem decodeTree_all_false (k : ℕ) :
    ∀ d : ℕ, decodeTree k d (fun _ ↦ false) (fun _ ↦ false) = false
  | 0 => rfl
  | d + 1 => by
      simp only [decodeTree, ↓reduceIte]
      exact decodeTree_all_false k d

private theorem exists_properUnionTree_labeling (k : ℕ) :
    ∀ (d : ℕ) (T : UnionTree k), T.IsProper → Nat.log 2 T.numLeaves ≤ d →
      ∃ enc : T.Leaf → Cslib.BitString (recLen k d),
        ∀ u v : T.Leaf, decodeTree k d (enc u) (enc v) = true ↔ T.graph.Adj u v
  | 0, T, _, hd => by
      have hlt : T.numLeaves < 2 := by
        have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) T.numLeaves
        have hlog0 : Nat.log 2 T.numLeaves = 0 := Nat.le_zero.mp hd
        rw [hlog0] at h1
        simpa using h1
      have hcard : Fintype.card T.Leaf ≤ 1 := by rw [T.card_leaf]; omega
      refine ⟨fun _ _ ↦ false, fun u v ↦ ?_⟩
      have huv : u = v := Fintype.card_le_one_iff.mp hcard u v
      subst huv
      simp [decodeTree]
  | d + 1, T, hT, hd => by
      by_cases h1 : T.numLeaves ≤ 1
      · have hcard : Fintype.card T.Leaf ≤ 1 := by rw [T.card_leaf]; exact h1
        refine ⟨fun _ _ ↦ false, fun u v ↦ ?_⟩
        have huv : u = v := Fintype.card_le_one_iff.mp hcard u v
        subst huv
        simp [decodeTree_all_false]
      · have h2 : 2 ≤ T.numLeaves := by omega
        obtain ⟨sp⟩ := exists_superBushSplit T hT h2
        have hTlt : T.numLeaves < 2 ^ (d + 2) := by
          have hlog := Nat.lt_pow_succ_log_self (by decide : 1 < 2) T.numLeaves
          exact lt_of_lt_of_le hlog (Nat.pow_le_pow_right (by decide) (by omega))
        have hblock_log : ∀ i : Fin 3, Nat.log 2 (sp.block i).numLeaves ≤ d := by
          intro i
          have hpos : (sp.block i).numLeaves ≠ 0 := Nat.ne_of_gt (sp.block i).numLeaves_pos
          have hle : (sp.block i).numLeaves ≤ T.numLeaves / 2 := sp.leaves_le_half i
          have hlt' : (sp.block i).numLeaves < 2 ^ (d + 1) := by
            have : T.numLeaves / 2 < 2 ^ (d + 1) := by
              rw [Nat.pow_succ] at hTlt
              omega
            omega
          exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow hpos hlt')
        have hexB : ∀ i : Fin 3, ∃ encB : (sp.block i).Leaf → Cslib.BitString (recLen k d),
            ∀ u v, decodeTree k d (encB u) (encB v) = true ↔ (sp.block i).graph.Adj u v :=
          fun i ↦ exists_properUnionTree_labeling k d (sp.block i) (sp.proper i) (hblock_log i)
        choose encB hencB using hexB
        let slot1 : T.Leaf → Cslib.BitString k := fun u ↦
          match sp.part u with
          | ⟨0, _⟩ => sp.cross u ⟨1, by decide⟩
          | ⟨1, _⟩ => sp.cross u ⟨2, by decide⟩
          | ⟨2, _⟩ => oneHot ((sp.block (sp.part u)).color (sp.toBlock (sp.part u) u rfl))
        let slot2 : T.Leaf → Cslib.BitString k := fun u ↦
          match sp.part u with
          | ⟨0, _⟩ => sp.cross u ⟨2, by decide⟩
          | ⟨1, _⟩ => oneHot ((sp.block (sp.part u)).color (sp.toBlock (sp.part u) u rfl))
          | ⟨2, _⟩ => fun _ ↦ false
        let frame : T.Leaf → Cslib.BitString (levelWidth k) := fun u ↦
          encodeLevel k (sp.part u) (slot1 u) (slot2 u)
        let enc : T.Leaf → Cslib.BitString (recLen k (d + 1)) := fun u ↦
          concatBits (levelWidth k) (recLen k d) (frame u)
            (encB (sp.part u) (sp.toBlock (sp.part u) u rfl))
        have hcross_lt : ∀ u v : T.Leaf, sp.part u < sp.part v →
            ((if (sp.part u).1 = 0 ∧ (sp.part v).1 = 1 then bitDot (slot1 u) (slot2 v)
              else if (sp.part u).1 = 0 ∧ (sp.part v).1 = 2 then bitDot (slot2 u) (slot1 v)
              else bitDot (slot1 u) (slot1 v)) = true ↔ T.graph.Adj u v) := by
          intro u v hlt
          have hcolv : ∀ (j : Fin 3) (hj : sp.part v = j),
              (sp.block (sp.part v)).color (sp.toBlock (sp.part v) v rfl) =
                (sp.block j).color (sp.toBlock j v hj) := by
            intro j hj; subst hj; rfl
          rcases hu : sp.part u with ⟨_ | _ | _ | _, hpu⟩ <;>
            rcases hv : sp.part v with ⟨_ | _ | _ | _, hpv⟩
          · rw [hu, hv, Fin.lt_def] at hlt; simp at hlt
          · have hs1 : slot1 u = sp.cross u ⟨1, by decide⟩ := by simp [slot1, hu]
            have hs2 : slot2 v =
                oneHot ((sp.block (sp.part v)).color (sp.toBlock (sp.part v) v rfl)) := by
              simp [slot2, hv]
            simp only [and_self, ↓reduceIte, hs1, hs2, bitDot_oneHot_right]
            rw [hcolv ⟨1, by decide⟩ hv]
            exact sp.cross_adj u v ⟨1, by decide⟩ hv (by rw [hu, Fin.lt_def]; simp)
          · have hs2 : slot2 u = sp.cross u ⟨2, by decide⟩ := by simp [slot2, hu]
            have hs1 : slot1 v =
                oneHot ((sp.block (sp.part v)).color (sp.toBlock (sp.part v) v rfl)) := by
              simp [slot1, hv]
            simp only [and_self, ↓reduceIte, Nat.reduceEqDiff, and_false, hs2, hs1,
              bitDot_oneHot_right]
            rw [hcolv ⟨2, by decide⟩ hv]
            exact sp.cross_adj u v ⟨2, by decide⟩ hv (by rw [hu, Fin.lt_def]; simp)
          · omega
          · rw [hu, hv, Fin.lt_def] at hlt; simp at hlt
          · rw [hu, hv, Fin.lt_def] at hlt; simp at hlt
          · have hs1u : slot1 u = sp.cross u ⟨2, by decide⟩ := by simp [slot1, hu]
            have hs1v : slot1 v =
                oneHot ((sp.block (sp.part v)).color (sp.toBlock (sp.part v) v rfl)) := by
              simp [slot1, hv]
            have hcond1 : ¬ ((0 + 1 : ℕ) = 0 ∧ (0 + 1 + 1 : ℕ) = 1) := by decide
            simp only [hcond1, ↓reduceIte, hs1u, hs1v, bitDot_oneHot_right]
            rw [hcolv ⟨2, by decide⟩ hv]
            exact sp.cross_adj u v ⟨2, by decide⟩ hv (by rw [hu, Fin.lt_def]; simp)
          · omega
          · rw [hu, hv, Fin.lt_def] at hlt; simp at hlt
          · rw [hu, hv, Fin.lt_def] at hlt; simp at hlt
          · rw [hu, hv, Fin.lt_def] at hlt; simp at hlt
          · omega
          · omega
          · omega
          · omega
          · omega
        refine ⟨enc, fun u v ↦ ?_⟩
        dsimp only [decodeTree, enc]
        rw [splitHead_concatBits, splitHead_concatBits, splitTail_concatBits, splitTail_concatBits]
        simp only [frame, levelPart_encodeLevel, levelSlot1_encodeLevel, levelSlot2_encodeLevel]
        by_cases heq : sp.part u = sp.part v
        · simp only [heq, ↓reduceIte]
          have hstep : ∀ (j₁ j₂ : Fin 3) (h₁ : sp.part u = j₁) (h₂ : sp.part v = j₂)
              (hj : j₁ = j₂),
              decodeTree k d (encB j₁ (sp.toBlock j₁ u h₁)) (encB j₂ (sp.toBlock j₂ v h₂)) =
                true ↔
              (sp.block j₁).graph.Adj (sp.toBlock j₁ u h₁)
                (sp.toBlock j₁ v (h₂.trans hj.symm)) := by
            intro j₁ j₂ h₁ h₂ hj; subst hj; exact hencB j₁ _ _
          have henc_eq := hstep (sp.part u) (sp.part v) rfl rfl heq
          rw [henc_eq, ← sp.same_block_adj (sp.part u) u v rfl heq.symm]
        · by_cases hlt : sp.part u < sp.part v
          · simp only [heq, hlt, ↓reduceIte]
            exact hcross_lt u v hlt
          · simp only [heq, hlt, ↓reduceIte]
            have hgt : sp.part v < sp.part u := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
            exact (hcross_lt v u hgt).trans (T.graph.adj_comm v u)

end BitPacking

/-! ### 2. Theorem 1 (`thm: clique width tree`): Upper Bound and Optimality Lower Bound -/

section TheoremOne

/-- Explicit bit length `if k ≤ 1 then 0 else (2 * k + 2) * Nat.log 2 n` achieved by our
clique-width adjacency labeling scheme on `n`-vertex graphs of clique-width at most `k`. -/
def cliqueWidthLabelBits (k n : ℕ) : ℕ :=
  if k ≤ 1 then 0 else (2 * k + 2) * Nat.log 2 n

private theorem not_adj_of_cwExpr_le_one {k : ℕ} (hk : k ≤ 1) :
    ∀ (e : CwExpr k) (a b : e.Vertex), ¬ e.graph.Adj a b
  | .empty, a, _, _ => a.elim
  | .vertex _, _, _, h => h
  | .union e₁ _, .inl a, .inl b, h => not_adj_of_cwExpr_le_one hk e₁ a b h
  | .union _ _, .inl _, .inr _, h => h
  | .union _ _, .inr _, .inl _, h => h
  | .union _ e₂, .inr a, .inr b, h => not_adj_of_cwExpr_le_one hk e₂ a b h
  | .join s d hne _, _, _, _ => False.elim (hne (Fin.ext (by omega)))
  | .relabel _ _ _ e, a, b, h => not_adj_of_cwExpr_le_one hk e a b h

private theorem not_adj_of_hasCliqueWidth_le_one {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : k ≤ 1) (hG : G.HasCliqueWidth k) (u v : V) : ¬ G.Adj u v := by
  obtain ⟨e, ⟨iso⟩⟩ := hG
  intro h
  exact not_adj_of_cwExpr_le_one hk e (iso.symm u) (iso.symm v) (iso.symm.map_adj_iff.mpr h)

/-- **Theorem 1 (`thm: clique width tree`, `main.tex:234-237, 464-550`)**: For every finite
vertex type `V` and width bound `k : ℕ`, the family `cliqueWidthFamily V k` of graphs on `V`
having clique-width at most `k` admits an adjacency labeling scheme of
`cliqueWidthLabelBits k (Fintype.card V)` bits. -/
theorem exists_adjacencyLabeling_cliqueWidth {V : Type*} [Fintype V] (k : ℕ) :
    HasAdjacencyLabeling (cliqueWidthFamily V k) (cliqueWidthLabelBits k (Fintype.card V)) := by
  by_cases hk : k ≤ 1
  · have hlen : cliqueWidthLabelBits k (Fintype.card V) = 0 := by
      simp [cliqueWidthLabelBits, hk]
    rw [hlen, hasAdjacencyLabeling_iff]
    refine ⟨{
      enc := fun _ _ ↦ Fin.elim0
      dec := fun _ _ ↦ false
      dec_enc_iff := fun G u v ↦ by
        simp [not_adj_of_hasCliqueWidth_le_one hk (mem_cliqueWidthFamily_iff.mp G.2) u v]
    }⟩
  · let d := Nat.log 2 (Fintype.card V)
    have hlen : cliqueWidthLabelBits k (Fintype.card V) = recLen k d := by
      simp only [cliqueWidthLabelBits, hk, ↓reduceIte, recLen_eq_mul, d]
    rw [hlen, hasAdjacencyLabeling_iff]
    have hscheme : ∀ G : ↥(cliqueWidthFamily V k),
        ∃ enc : V → Cslib.BitString (recLen k d),
          ∀ u v : V, decodeTree k d (enc u) (enc v) = true ↔ G.1.Adj u v := by
      intro G
      by_cases hne : Nonempty V
      · obtain ⟨T, hT, ⟨iso⟩⟩ :=
          exists_properUnionTree_of_hasCliqueWidth (mem_cliqueWidthFamily_iff.mp G.2)
        have hleaves : T.numLeaves = Fintype.card V := by
          rw [← T.card_leaf]
          exact Fintype.card_congr iso.toEquiv
        have hd : Nat.log 2 T.numLeaves ≤ d := by rw [hleaves]
        obtain ⟨encT, hencT⟩ := exists_properUnionTree_labeling k d T hT hd
        refine ⟨fun u ↦ encT (iso.symm u), fun u v ↦ ?_⟩
        rw [hencT, iso.symm.map_adj_iff]
      · have hE : IsEmpty V := not_nonempty_iff.mp hne
        exact ⟨fun u ↦ isEmptyElim u, fun u ↦ isEmptyElim u⟩
    choose enc henc using hscheme
    exact ⟨{ enc := enc, dec := decodeTree k d, dec_enc_iff := henc }⟩

private theorem nat_log_two_le_real_logb {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by
  have hpow : (2 : ℕ) ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hpowR : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by exact_mod_cast hpow
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpowR
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  exact hlog

/-- Sharper `O(k log n)` real upper bound on `cliqueWidthLabelBits k n` for all `k ≥ 1`,
`n ≥ 1`. -/
theorem cliqueWidthLabelBits_le_three_mul_log {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (cliqueWidthLabelBits k n : ℝ) ≤ 3 * (k : ℝ) * Real.logb 2 n := by
  have hlog : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := nat_log_two_le_real_logb hn
  have hlog_nonneg : 0 ≤ Real.logb 2 n :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hn)
  by_cases hk1 : k ≤ 1
  · simp only [cliqueWidthLabelBits, hk1, ↓reduceIte, Nat.cast_zero]
    positivity
  · simp only [cliqueWidthLabelBits, hk1, ↓reduceIte, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    have hk2 : (2 * (k : ℝ) + 2) ≤ 3 * (k : ℝ) := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
      linarith
    calc
      (2 * (k : ℝ) + 2) * (Nat.log 2 n : ℝ)
          ≤ (3 * (k : ℝ)) * (Nat.log 2 n : ℝ) := by gcongr
      _ ≤ 3 * (k : ℝ) * Real.logb 2 n := mul_le_mul_of_nonneg_left hlog (by positivity)

/-- Explicit `O(k log k log n)` real upper bound matching the stated bound of Theorem 1
(`main.tex:236`) for all `k ≥ 1`, `n ≥ 1`. -/
theorem cliqueWidthLabelBits_le_three_mul_log_k_log {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (cliqueWidthLabelBits k n : ℝ) ≤ 3 * (k : ℝ) * Real.logb 2 k * Real.logb 2 n := by
  by_cases hk1 : k ≤ 1
  · have hk_eq : k = 1 := by omega
    subst hk_eq
    simp [cliqueWidthLabelBits]
  · have hk2 : 2 ≤ k := by omega
    have hlogk : 1 ≤ Real.logb 2 k := by
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
        (by exact_mod_cast hk2 : (2 : ℝ) ≤ (k : ℝ))
      rwa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h
    have hlogn : 0 ≤ Real.logb 2 n :=
      Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by exact_mod_cast hn)
    have hbase := cliqueWidthLabelBits_le_three_mul_log hk hn
    calc
      (cliqueWidthLabelBits k n : ℝ)
          ≤ 3 * (k : ℝ) * Real.logb 2 n := hbase
      _ = 3 * (k : ℝ) * 1 * Real.logb 2 n := by ring
      _ ≤ 3 * (k : ℝ) * Real.logb 2 k * Real.logb 2 n := by
          have hk0 : (0 : ℝ) ≤ 3 * (k : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogk hk0) hlogn

/-- For every fixed `k : ℕ`, the class of graphs of clique-width at most `k` admits an efficient
(`O(log n)`-bit) adjacency labeling scheme (`main.tex:166`). -/
theorem isEfficient_cliqueWidthFamily.{u} (k : ℕ) :
    HasEfficientAdjacencyLabeling (fun {V : Type u} (G : SimpleGraph V) ↦ G.HasCliqueWidth k) := by
  rw [hasEfficientAdjacencyLabeling_iff]
  refine ⟨2 * k + 2, 0, fun V _ ↦ ?_⟩
  have hle : cliqueWidthLabelBits k (Fintype.card V) ≤
      (2 * k + 2) * Nat.log 2 (Fintype.card V) + 0 := by
    by_cases hk : k ≤ 1 <;> simp [cliqueWidthLabelBits, hk]
  have hset : {G : SimpleGraph V | G.HasCliqueWidth k} = cliqueWidthFamily V k := by
    ext G; exact mem_cliqueWidthFamily_iff.symm
  rw [hset]
  exact (exists_adjacencyLabeling_cliqueWidth (V := V) k).mono hle

/-! #### Information-Theoretic Lower Bound (Optimality for Bounded `k ≥ 2`) -/

private def matchingGraph (n : ℕ) (σ : Equiv.Perm (Fin (n / 2))) : SimpleGraph (Fin n) where
  Adj u v :=
    (∃ (hu : u.1 < n / 2) (hv : n / 2 ≤ v.1) (hv' : v.1 - n / 2 < n / 2),
      σ ⟨u.1, hu⟩ = ⟨v.1 - n / 2, hv'⟩) ∨
    (∃ (hv : v.1 < n / 2) (hu : n / 2 ≤ u.1) (hu' : u.1 - n / 2 < n / 2),
      σ ⟨v.1, hv⟩ = ⟨u.1 - n / 2, hu'⟩)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega⟩

private theorem matchingGraph_injective (n : ℕ) : Function.Injective (matchingGraph n) := by
  intro σ₁ σ₂ h
  ext i
  let u : Fin n := ⟨i.1, by omega⟩
  let v : Fin n := ⟨n / 2 + (σ₁ i).1, by omega⟩
  have hadj1 : (matchingGraph n σ₁).Adj u v := by
    left
    refine ⟨i.2, by dsimp [v]; omega, by dsimp [v]; omega, ?_⟩
    ext; simp [u, v]
  have hadj2 : (matchingGraph n σ₂).Adj u v := h ▸ hadj1
  rcases hadj2 with ⟨_, _, _, heq⟩ | ⟨hv, hu, _, _⟩
  · have hval := congrArg Fin.val heq
    dsimp [u, v] at hval
    have hsub : n / 2 + (σ₁ i).1 - n / 2 = (σ₁ i).1 := by omega
    rw [hsub] at hval
    exact hval.symm
  · dsimp [u, v] at hv hu; omega

private def matchingPermFun (n : ℕ) (σ : Equiv.Perm (Fin (n / 2))) (u : Fin n) : Fin n :=
  if h : n / 2 ≤ u.1 ∧ u.1 - n / 2 < n / 2 then
    ⟨n / 2 + (σ ⟨u.1 - n / 2, h.2⟩).1, by omega⟩
  else u

private theorem matchingPermFun_inv (n : ℕ) (σ : Equiv.Perm (Fin (n / 2))) (u : Fin n) :
    matchingPermFun n σ.symm (matchingPermFun n σ u) = u := by
  unfold matchingPermFun
  by_cases h : n / 2 ≤ u.1 ∧ u.1 - n / 2 < n / 2
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    have h' : n / 2 ≤ (⟨n / 2 + (σ ⟨u.1 - n / 2, h.2⟩).1, by omega⟩ : Fin n).1 ∧
        (⟨n / 2 + (σ ⟨u.1 - n / 2, h.2⟩).1, by omega⟩ : Fin n).1 - n / 2 < n / 2 :=
      ⟨by dsimp only; omega, by dsimp only; omega⟩
    rw [dite_eq_left_of_eq_true (eq_true h')]
    ext
    have hsub : (⟨(⟨n / 2 + (σ ⟨u.1 - n / 2, h.2⟩).1, by omega⟩ : Fin n).1 - n / 2,
        h'.2⟩ : Fin (n / 2)) = σ ⟨u.1 - n / 2, h.2⟩ := by
      ext; dsimp only; omega
    change n / 2 + (σ.symm _).1 = u.1
    rw [hsub, σ.symm_apply_apply]
    dsimp only; omega
  · rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h)]

private def matchingPermEquiv (n : ℕ) (σ : Equiv.Perm (Fin (n / 2))) : Equiv.Perm (Fin n) where
  toFun := matchingPermFun n σ
  invFun := matchingPermFun n σ.symm
  left_inv := matchingPermFun_inv n σ
  right_inv u := by
    have h := matchingPermFun_inv n σ.symm u
    simpa only [Equiv.symm_symm] using h

private def matchingIso (n : ℕ) (σ : Equiv.Perm (Fin (n / 2))) :
    matchingGraph n 1 ≃g matchingGraph n σ where
  toEquiv := matchingPermEquiv n σ
  map_rel_iff' {u v} := by
    have hdir : ∀ (a b : Fin n),
        (∃ (ha : a.1 < n / 2) (hb : n / 2 ≤ b.1) (hb' : b.1 - n / 2 < n / 2),
          (1 : Equiv.Perm (Fin (n / 2))) ⟨a.1, ha⟩ = ⟨b.1 - n / 2, hb'⟩) ↔
        (∃ (ha : (matchingPermEquiv n σ a).1 < n / 2)
           (hb : n / 2 ≤ (matchingPermEquiv n σ b).1)
           (hb' : (matchingPermEquiv n σ b).1 - n / 2 < n / 2),
          σ ⟨(matchingPermEquiv n σ a).1, ha⟩ = ⟨(matchingPermEquiv n σ b).1 - n / 2, hb'⟩) := by
      intro a b
      constructor
      · rintro ⟨ha, hb, hb', heq⟩
        have hna : ¬ (n / 2 ≤ a.1 ∧ a.1 - n / 2 < n / 2) := by omega
        have hba : n / 2 ≤ b.1 ∧ b.1 - n / 2 < n / 2 := ⟨hb, hb'⟩
        have hea : (matchingPermEquiv n σ a).1 = a.1 := by
          simp [matchingPermEquiv, matchingPermFun, hna]
        have heb : (matchingPermEquiv n σ b).1 = n / 2 + (σ ⟨b.1 - n / 2, hb'⟩).1 := by
          simp [matchingPermEquiv, matchingPermFun, hba]
        refine ⟨by omega, by omega, by omega, ?_⟩
        apply Fin.ext
        have h1 : (⟨(matchingPermEquiv n σ a).1, by omega⟩ : Fin (n / 2)) =
            ⟨b.1 - n / 2, hb'⟩ := by
          apply Fin.ext
          change (matchingPermEquiv n σ a).1 = b.1 - n / 2
          rw [hea]
          exact congrArg Fin.val heq
        rw [h1]
        change (σ ⟨b.1 - n / 2, hb'⟩).1 = (matchingPermEquiv n σ b).1 - n / 2
        omega
      · rintro ⟨ha, hb, hb', heq⟩
        have hna : ¬ (n / 2 ≤ a.1 ∧ a.1 - n / 2 < n / 2) := by
          intro h
          have : (matchingPermEquiv n σ a).1 = n / 2 + (σ ⟨a.1 - n / 2, h.2⟩).1 := by
            simp [matchingPermEquiv, matchingPermFun, h]
          omega
        have hea : (matchingPermEquiv n σ a).1 = a.1 := by
          simp [matchingPermEquiv, matchingPermFun, hna]
        have hba : n / 2 ≤ b.1 ∧ b.1 - n / 2 < n / 2 := by
          by_contra hnb
          have heb : matchingPermEquiv n σ b = b := by
            simp [matchingPermEquiv, matchingPermFun, hnb]
          rw [heb] at hb hb'
          exact hnb ⟨hb, hb'⟩
        have heb : (matchingPermEquiv n σ b).1 = n / 2 + (σ ⟨b.1 - n / 2, hba.2⟩).1 := by
          simp [matchingPermEquiv, matchingPermFun, hba]
        refine ⟨by omega, hba.1, hba.2, ?_⟩
        apply σ.injective
        have h2 : (⟨(matchingPermEquiv n σ b).1 - n / 2, hb'⟩ : Fin (n / 2)) =
            σ ⟨b.1 - n / 2, hba.2⟩ := by
          apply Fin.ext
          change (matchingPermEquiv n σ b).1 - n / 2 = (σ ⟨b.1 - n / 2, hba.2⟩).1
          omega
        have h3 : (⟨(matchingPermEquiv n σ a).1, ha⟩ : Fin (n / 2)) = ⟨a.1, by omega⟩ := by
          apply Fin.ext
          change (matchingPermEquiv n σ a).1 = a.1
          exact hea
        rw [h3, h2] at heq
        simpa using heq
    exact (or_congr (hdir u v) (hdir v u)).symm

private def pairsGraph (m : ℕ) : SimpleGraph (Fin m × Bool) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h2⟩ ↦ h2 rfl⟩

private theorem hasCliqueWidth_matchingOne :
    ∀ n : ℕ, (matchingGraph n 1).HasCliqueWidth 2 := by
  intro n
  have hpairs_cw : ∀ m : ℕ, (pairsGraph m).HasCliqueWidth 2 := by
    intro m
    induction m with
    | zero =>
        refine ⟨.empty, ⟨{
          toFun := fun x ↦ x.elim
          invFun := fun x ↦ x.1.elim0
          left_inv := fun x ↦ x.elim
          right_inv := fun x ↦ x.1.elim0
          map_rel_iff' := fun {a _} ↦ a.elim
        }⟩⟩
    | succ m ih =>
        have hk2 : (⊤ : SimpleGraph Bool).HasCliqueWidth 2 := by
          let T2 : UnionTree 2 := .node (.leaf 0) (.leaf 1) [.join 0 1 (by decide)]
          have hT2_cw : T2.graph.HasCliqueWidth 2 := T2.hasCliqueWidth
          obtain ⟨e, ⟨iso⟩⟩ := hT2_cw
          let isoB : T2.graph ≃g (⊤ : SimpleGraph Bool) :=
            { toFun := Sum.elim (fun _ ↦ false) (fun _ ↦ true)
              invFun := fun b ↦ if b then .inr () else .inl ()
              left_inv := fun x ↦ by rcases x with ⟨⟩ | ⟨⟩ <;> rfl
              right_inv := fun b ↦ by cases b <;> rfl
              map_rel_iff' := fun {a b} ↦ by
                rcases a with a | a <;> rcases b with b | b
                · change false ≠ false ↔ T2.graph.Adj (.inl a) (.inl b)
                  rw [UnionTree.graph_adj_iff, UnionTree.adjBool_node_inl_inl,
                    UnionTree.adjBool_leaf, UnionTree.color_leaf]
                  simp
                · change false ≠ true ↔ T2.graph.Adj (.inl a) (.inr b)
                  rw [UnionTree.graph_adj_iff, UnionTree.adjBool_node_inl_inr,
                    UnionTree.color_leaf, UnionTree.color_leaf]
                  simp
                · change true ≠ false ↔ T2.graph.Adj (.inr a) (.inl b)
                  rw [UnionTree.graph_adj_iff, UnionTree.adjBool_node_inr_inl,
                    UnionTree.color_leaf, UnionTree.color_leaf]
                  simp
                · change true ≠ true ↔ T2.graph.Adj (.inr a) (.inr b)
                  rw [UnionTree.graph_adj_iff, UnionTree.adjBool_node_inr_inr,
                    UnionTree.adjBool_leaf, UnionTree.color_leaf]
                  simp }
          exact ⟨e, ⟨iso.trans isoB⟩⟩
        obtain ⟨e, ⟨iso⟩⟩ := hk2.sum ih
        let eqVert : (Bool ⊕ (Fin m × Bool)) ≃ (Fin (m + 1) × Bool) :=
          { toFun := Sum.elim (fun b ↦ (⟨0, Nat.zero_lt_succ m⟩, b))
              (fun p ↦ (p.1.succ, p.2))
            invFun := fun p ↦ if h : p.1.1 = 0 then .inl p.2
              else .inr (⟨p.1.1 - 1, by omega⟩, p.2)
            left_inv := fun x ↦ by
              rcases x with b | ⟨i, b⟩ <;> simp
            right_inv := fun ⟨i, b⟩ ↦ by
              rcases i with ⟨_ | k, hk⟩ <;> simp }
        let isoStep : ((⊤ : SimpleGraph Bool) ⊕g pairsGraph m) ≃g pairsGraph (m + 1) :=
          { toEquiv := eqVert
            map_rel_iff' := fun {x y} ↦ by
              rcases x with a | ⟨i, a⟩ <;> rcases y with b | ⟨j, b⟩
              · simp [eqVert, pairsGraph, SimpleGraph.sum_adj]
              · simp [eqVert, pairsGraph, SimpleGraph.sum_adj, (Fin.succ_ne_zero j).symm]
              · simp [eqVert, pairsGraph, SimpleGraph.sum_adj, Fin.succ_ne_zero i]
              · simp [eqVert, pairsGraph, SimpleGraph.sum_adj] }
        exact ⟨e, ⟨iso.trans isoStep⟩⟩
  have hrem_cw : (⊥ : SimpleGraph (Fin (n % 2))).HasCliqueWidth 2 := by
    have hrem : ∀ r : ℕ, (⊥ : SimpleGraph (Fin r)).HasCliqueWidth 2 := by
      intro r
      induction r with
      | zero =>
          exact ⟨.empty, ⟨{
            toFun := fun x ↦ x.elim
            invFun := fun x ↦ x.elim0
            left_inv := fun x ↦ x.elim
            right_inv := fun x ↦ x.elim0
            map_rel_iff' := fun {a _} ↦ a.elim
          }⟩⟩
      | succ r ih =>
          have h1 : (⊥ : SimpleGraph Unit).HasCliqueWidth 2 :=
            ⟨.vertex 0, ⟨{
              toEquiv := Equiv.refl _
              map_rel_iff' := fun {a b} ↦ by cases a; cases b; simp
            }⟩⟩
          obtain ⟨e, ⟨iso⟩⟩ := h1.sum ih
          let eqR : (Unit ⊕ Fin r) ≃ Fin (r + 1) :=
            { toFun := Sum.elim (fun _ ↦ ⟨0, Nat.zero_lt_succ r⟩) Fin.succ
              invFun := fun i ↦ if h : i.1 = 0 then .inl () else .inr ⟨i.1 - 1, by omega⟩
              left_inv := fun x ↦ by rcases x with ⟨⟩ | i <;> simp
              right_inv := fun ⟨i, hi⟩ ↦ by rcases i with _ | k <;> simp }
          refine ⟨e, ⟨iso.trans { toEquiv := eqR, map_rel_iff' := fun {a b} ↦ ?_ }⟩⟩
          rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j <;> simp [SimpleGraph.sum_adj]
    exact hrem (n % 2)
  obtain ⟨e, ⟨iso⟩⟩ := (hpairs_cw (n / 2)).sum hrem_cw
  let eqN : ((Fin (n / 2) × Bool) ⊕ Fin (n % 2)) ≃ Fin n :=
    { toFun := Sum.elim
        (fun p ↦ if p.2 then ⟨n / 2 + p.1.1, by omega⟩ else ⟨p.1.1, by omega⟩)
        (fun r ↦ ⟨2 * (n / 2) + r.1, by omega⟩)
      invFun := fun u ↦
        if h1 : u.1 < n / 2 then .inl (⟨u.1, h1⟩, false)
        else if h2 : u.1 < 2 * (n / 2) then .inl (⟨u.1 - n / 2, by omega⟩, true)
        else .inr ⟨u.1 - 2 * (n / 2), by omega⟩
      left_inv := fun x ↦ by
        rcases x with ⟨⟨i, hi⟩, b⟩ | ⟨r, hr⟩
        · cases b
          · simp [hi]
          · have h1 : ¬ (n / 2 + i < n / 2) := by omega
            have h2 : n / 2 + i < 2 * (n / 2) := by omega
            simp [h1, h2]
        · have h1 : ¬ (2 * (n / 2) + r < n / 2) := by omega
          have h2 : ¬ (2 * (n / 2) + r < 2 * (n / 2)) := by omega
          simp [h1, h2]
      right_inv := fun ⟨u, hu⟩ ↦ by
        by_cases h1 : u < n / 2
        · simp [h1]
        · by_cases h2 : u < 2 * (n / 2)
          · simp [h1, h2]; omega
          · simp [h1, h2]; omega }
  let isoN : (pairsGraph (n / 2) ⊕g (⊥ : SimpleGraph (Fin (n % 2)))) ≃g matchingGraph n 1 :=
    { toEquiv := eqN
      map_rel_iff' := fun {x y} ↦ by
        rcases x with ⟨⟨i, hi⟩, bx⟩ | ⟨rx, hrx⟩ <;> rcases y with ⟨⟨j, hj⟩, by_⟩ | ⟨ry, hry⟩
        · cases bx <;> cases by_
          · simp only [eqN, SimpleGraph.sum_adj, pairsGraph, matchingGraph, ne_eq,
              not_true_eq_false, and_false, iff_false]
            rintro (⟨_, h2, _⟩ | ⟨_, h2, _⟩) <;> dsimp at h2 <;> omega
          · simp only [eqN, SimpleGraph.sum_adj, pairsGraph, matchingGraph, ne_eq,
              Bool.false_eq_true, not_false_eq_true, and_true, Equiv.coe_fn_mk, Sum.elim_inl,
              ↓reduceIte, Fin.ext_iff]
            constructor
            · rintro (⟨_, _, _, heq⟩ | ⟨h1, _, _⟩)
              · simp at heq; omega
              · omega
            · intro hij
              left
              refine ⟨hi, by omega, by omega, ?_⟩
              simp; omega
          · simp only [eqN, SimpleGraph.sum_adj, pairsGraph, matchingGraph, ne_eq,
              Bool.true_eq_false, not_false_eq_true, and_true, Equiv.coe_fn_mk, Sum.elim_inl,
              ↓reduceIte, Fin.ext_iff]
            constructor
            · rintro (⟨h1, _, _⟩ | ⟨_, _, _, heq⟩)
              · omega
              · simp at heq; omega
            · intro hij
              right
              refine ⟨hj, by omega, by omega, ?_⟩
              simp; omega
          · simp only [eqN, SimpleGraph.sum_adj, pairsGraph, matchingGraph, ne_eq,
              not_true_eq_false, and_false, iff_false, Equiv.coe_fn_mk, Sum.elim_inl, ↓reduceIte]
            rintro (⟨h1, _, _⟩ | ⟨h1, _, _⟩) <;> omega
        · cases bx <;> simp only [eqN, SimpleGraph.sum_adj, matchingGraph, iff_false,
            Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte]
          · rintro (⟨_, _, h3, _⟩ | ⟨h1, _, _⟩) <;> omega
          · rintro (⟨h1, _, _⟩ | ⟨h1, _, _⟩) <;> omega
        · cases by_ <;> simp only [eqN, SimpleGraph.sum_adj, matchingGraph, iff_false,
            Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte]
          · rintro (⟨h1, _, _⟩ | ⟨_, _, h3, _⟩) <;> omega
          · rintro (⟨h1, _, _⟩ | ⟨h1, _, _⟩) <;> omega
        · simp only [eqN, SimpleGraph.sum_adj, SimpleGraph.bot_adj, matchingGraph, iff_false,
            Equiv.coe_fn_mk, Sum.elim_inr]
          rintro (⟨h1, _, _⟩ | ⟨h1, _, _⟩) <;> omega }
  exact ⟨e, ⟨iso.trans isoN⟩⟩

private theorem hasCliqueWidth_matchingGraph {n k : ℕ} (hk : 2 ≤ k)
    (σ : Equiv.Perm (Fin (n / 2))) : (matchingGraph n σ).HasCliqueWidth k := by
  obtain ⟨e, ⟨iso⟩⟩ := hasCliqueWidth_matchingOne n
  exact HasCliqueWidth.mono hk ⟨e, ⟨iso.trans (matchingIso n σ)⟩⟩

/-- **Counting lower bound for Theorem 1 (`main.tex:236`)**: Every `L`-bit adjacency labeling
scheme for `cliqueWidthFamily (Fin n) k` with `k ≥ 2` satisfies `(n / 2)! ≤ 2 ^ (n * L)`. -/
theorem adjacencyLabeling_cliqueWidth_lower_bound {n k L : ℕ} (hk : 2 ≤ k)
    (h : HasAdjacencyLabeling (cliqueWidthFamily (Fin n) k) L) :
    (n / 2).factorial ≤ 2 ^ (n * L) := by
  obtain ⟨S⟩ := hasAdjacencyLabeling_iff.mp h
  let f : Equiv.Perm (Fin (n / 2)) → (Fin n → Cslib.BitString L) := fun σ ↦
    S.enc ⟨matchingGraph n σ, mem_cliqueWidthFamily_iff.mpr (hasCliqueWidth_matchingGraph hk σ)⟩
  have hfinj : Function.Injective f := fun σ₁ σ₂ hEq ↦
    matchingGraph_injective n (congrArg Subtype.val (S.enc_injective hEq))
  have hcard := Fintype.card_le_of_injective f hfinj
  rw [Fintype.card_perm, Fintype.card_fin] at hcard
  have hcardBit : Fintype.card (Cslib.BitString L) = 2 ^ L := by
    change Fintype.card (Fin L → Bool) = 2 ^ L
    simp
  have hrhs : Fintype.card (Fin n → Cslib.BitString L) = 2 ^ (n * L) := by
    rw [Fintype.card_fun, hcardBit, Fintype.card_fin, ← pow_mul, mul_comm]
  rwa [hrhs] at hcard

private theorem pow_le_factorial_add (a b : ℕ) : a ^ b ≤ (a + b).factorial := by
  induction b with
  | zero => exact Nat.factorial_pos a
  | succ b ih =>
      rw [pow_succ, ← Nat.add_assoc, Nat.factorial_succ, mul_comm (a + b + 1)]
      exact Nat.mul_le_mul ih (by omega)

/-- **Logarithmic optimality lower bound for Theorem 1 (`main.tex:236`)**: For every `k ≥ 2`
and `n ≥ 16`, any `L`-bit adjacency labeling scheme for `cliqueWidthFamily (Fin n) k` requires
at least `(1 / 15) * log₂ n` bits per vertex (showing the `O(log n)` upper bound for bounded
`k` is optimal up to a constant factor). -/
theorem adjacencyLabeling_cliqueWidth_log_lower_bound {n k L : ℕ} (hk : 2 ≤ k) (hn : 16 ≤ n)
    (h : HasAdjacencyLabeling (cliqueWidthFamily (Fin n) k) L) :
    (1 / 15 : ℝ) * Real.logb 2 n ≤ (L : ℝ) := by
  have hfac := adjacencyLabeling_cliqueWidth_lower_bound hk h
  let r := n / 4
  have hr4 : 4 ≤ r := by dsimp [r]; omega
  have hr_add : r + r ≤ n / 2 := by dsimp [r]; omega
  have hpow_fac : r ^ r ≤ (n / 2).factorial :=
    le_trans (pow_le_factorial_add r r) (Nat.factorial_le hr_add)
  have hrr : r ^ r ≤ 2 ^ (n * L) := le_trans hpow_fac hfac
  have hn_le_5r : n ≤ 5 * r := by dsimp [r]; omega
  have hn_le_r3 : n ≤ r ^ 3 := by
    have h5 : 5 ≤ r * r := by nlinarith
    have hmul : 5 * r ≤ r * r * r := Nat.mul_le_mul_right r h5
    have hpow3 : r ^ 3 = r * r * r := by ring
    omega
  have hnr : n ^ r ≤ 2 ^ (15 * r * L) := by
    calc
      n ^ r ≤ (r ^ 3) ^ r := Nat.pow_le_pow_left hn_le_r3 r
      _ = (r ^ r) ^ 3 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (2 ^ (n * L)) ^ 3 := Nat.pow_le_pow_left hrr 3
      _ = 2 ^ (3 * n * L) := by rw [← pow_mul]; ring_nf
      _ ≤ 2 ^ (15 * r * L) := Nat.pow_le_pow_right (by decide) (by
          have : 3 * n ≤ 15 * r := by omega
          exact Nat.mul_le_mul_right L this)
  have hnrR : (n : ℝ) ^ r ≤ (2 : ℝ) ^ (15 * r * L) := by exact_mod_cast hnr
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hnrR
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
    mul_one] at hlog
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hcast : ((15 * r * L : ℕ) : ℝ) = (r : ℝ) * (15 * (L : ℝ)) := by push_cast; ring
  rw [hcast] at hlog
  have hdiv : Real.logb 2 n ≤ 15 * (L : ℝ) := le_of_mul_le_mul_left hlog hr_pos
  linarith

end TheoremOne

/-! ### 3. Corollary 1 (`cor: gen tree`) and Probe Clique-Width Bound (`main.tex:223`) -/

section ProbeGraphs

/-- Exact adjacency characterization for `w`-probe `ℱ`-graphs (`main.tex:220-222`):
`G.Adj u v ↔ H.Adj u v ∧ ∀ i, ¬ (u ∈ N i ∧ v ∈ N i)`. -/
theorem probe_adj_iff {V : Type*} {G H : SimpleGraph V} {w : ℕ} {N : Fin w → Set V}
    (hind : ∀ i, G.IsIndepSet (N i)) (hle : G ≤ H)
    (hmiss : ∀ u v, H.Adj u v → ¬ G.Adj u v → ∃ i, u ∈ N i ∧ v ∈ N i)
    (u v : V) :
    G.Adj u v ↔ H.Adj u v ∧ ∀ i : Fin w, ¬ (u ∈ N i ∧ v ∈ N i) := by
  constructor
  · intro huv
    refine ⟨hle huv, fun i ⟨hu, hv⟩ ↦ ?_⟩
    exact hind i hu hv (G.ne_of_adj huv) huv
  · rintro ⟨hH, hno⟩
    by_contra hG
    obtain ⟨i, hi⟩ := hmiss u v hH hG
    exact hno i hi

/-- **Corollary 1 (`cor: gen tree`, `main.tex:241-249`)**: Every family of `w`-probe `𝒞_k`-graphs
on a finite vertex set `V` admits an adjacency labeling scheme of
`cliqueWidthLabelBits k (Fintype.card V) + w` bits. -/
theorem exists_adjacencyLabeling_probe_cliqueWidth {V : Type*} [Fintype V] (k w : ℕ) :
    HasAdjacencyLabeling (probeCliqueWidthFamily V k w)
      (cliqueWidthLabelBits k (Fintype.card V) + w) := by
  classical
  obtain ⟨S⟩ := hasAdjacencyLabeling_iff.mp (exists_adjacencyLabeling_cliqueWidth (V := V) k)
  let L := cliqueWidthLabelBits k (Fintype.card V)
  have hprobe : ∀ G : ↥(probeCliqueWidthFamily V k w),
      ∃ (H : SimpleGraph V) (N : Fin w → Set V),
        H ∈ cliqueWidthFamily V k ∧ G.1 ≤ H ∧ (∀ i, G.1.IsIndepSet (N i)) ∧
        (∀ u v, H.Adj u v → ¬ G.1.Adj u v → ∃ i, u ∈ N i ∧ v ∈ N i) :=
    fun G ↦ isProbeGraph_iff.mp (mem_probeCliqueWidthFamily_iff.mp G.2)
  choose H N hH hle hind hmiss using hprobe
  rw [hasAdjacencyLabeling_iff]
  refine ⟨{
    enc := fun G u ↦ concatBits L w (S.enc ⟨H G, hH G⟩ u) (fun i ↦ decide (u ∈ N G i))
    dec := fun a b ↦
      S.dec (splitHead L w a) (splitHead L w b) &&
        !(List.finRange w).any (fun i ↦ splitTail L w a i && splitTail L w b i)
    dec_enc_iff := fun G u v ↦ ?_
  }⟩
  simp only [splitHead_concatBits, splitTail_concatBits, Bool.and_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq,
    not_exists]
  rw [S.dec_enc_iff ⟨H G, hH G⟩ u v, probe_adj_iff (hind G) (hle G) (hmiss G)]

/-- Explicit real upper bound `3 * k * log₂ k * log₂ n + w` for Corollary 1 (`main.tex:242`). -/
theorem probeCliqueWidthLabelBits_bound {k n w : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ((cliqueWidthLabelBits k n + w : ℕ) : ℝ) ≤
      3 * (k : ℝ) * Real.logb 2 k * Real.logb 2 n + (w : ℝ) := by
  push_cast
  linarith [cliqueWidthLabelBits_le_three_mul_log_k_log hk hn]

private theorem exists_applyProbeJoins {k w : ℕ} (eEquiv : (Fin w → Bool) ≃ Fin (2 ^ w))
    (s d : Fin k) (hne : s ≠ d) :
    ∀ (pairs : List (Fin (2 ^ w) × Fin (2 ^ w))) (e : CwExpr (k * 2 ^ w)),
      ∃ (e' : CwExpr (k * 2 ^ w)) (eq : e'.Vertex ≃ e.Vertex),
        (∀ x, e'.label x = e.label (eq.toFun x)) ∧
        (∀ x y, e'.graph.Adj x y ↔
          e.graph.Adj (eq.toFun x) (eq.toFun y) ∨
          ∃ p ∈ pairs,
            (∀ i : Fin w, ¬ (eEquiv.symm p.1 i = true ∧ eEquiv.symm p.2 i = true)) ∧
            ((e.label (eq.toFun x) = finProdFinEquiv (s, p.1) ∧
              e.label (eq.toFun y) = finProdFinEquiv (d, p.2)) ∨
             (e.label (eq.toFun x) = finProdFinEquiv (d, p.2) ∧
              e.label (eq.toFun y) = finProdFinEquiv (s, p.1))))
  | [], e => ⟨e, Equiv.refl _, fun _ ↦ rfl, fun _ _ ↦ by simp⟩
  | (m₁, m₂) :: rest, e => by
      obtain ⟨e', eq, hlab, hadj⟩ := exists_applyProbeJoins eEquiv s d hne rest e
      by_cases hdisj : ∀ i : Fin w, ¬ (eEquiv.symm m₁ i = true ∧ eEquiv.symm m₂ i = true)
      · refine ⟨.join (finProdFinEquiv (s, m₁)) (finProdFinEquiv (d, m₂))
            (fun h ↦ hne (congrArg Prod.fst (finProdFinEquiv.injective h))) e',
          eq, fun x ↦ by simpa [CwExpr.label_join] using hlab x, fun x y ↦ ?_⟩
        rw [CwExpr.graph_join_adj, hadj x y, hlab x, hlab y]
        constructor
        · rintro ((hE | ⟨p, hp, hdp, hlp⟩) | hnow)
          · exact Or.inl hE
          · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hdp, hlp⟩
          · exact Or.inr ⟨(m₁, m₂), List.mem_cons_self, hdisj, hnow⟩
        · rintro (hE | ⟨p, hp, hdp, hlp⟩)
          · exact Or.inl (Or.inl hE)
          · rcases List.mem_cons.mp hp with rfl | hmem
            · exact Or.inr hlp
            · exact Or.inl (Or.inr ⟨p, hmem, hdp, hlp⟩)
      · refine ⟨e', eq, hlab, fun x y ↦ ?_⟩
        rw [hadj x y]
        refine or_congr_right ⟨fun ⟨p, hp, hdp, hlp⟩ ↦ ⟨p, List.mem_cons_of_mem _ hp, hdp, hlp⟩,
          fun ⟨p, hp, hdp, hlp⟩ ↦ ?_⟩
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact False.elim (hdisj hdp)
        · exact ⟨p, hmem, hdp, hlp⟩

private theorem exists_applyProbeRelabels {k w : ℕ} (s d : Fin k) (hne : s ≠ d) :
    ∀ (ms : List (Fin (2 ^ w))) (e : CwExpr (k * 2 ^ w)),
      ∃ (e' : CwExpr (k * 2 ^ w)) (eq : e'.Vertex ≃ e.Vertex),
        (∀ x y, e'.graph.Adj x y ↔ e.graph.Adj (eq x) (eq y)) ∧
        (∀ (x : e'.Vertex) (c : Fin k) (m₀ : Fin (2 ^ w)),
          e.label (eq.toFun x) = finProdFinEquiv (c, m₀) →
          e'.label x = finProdFinEquiv (if m₀ ∈ ms ∧ c = s then d else c, m₀))
  | [], e => ⟨e, Equiv.refl _, fun _ _ ↦ Iff.rfl, fun _ _ _ h ↦ by simpa using h⟩
  | m :: rest, e => by
      obtain ⟨e', eq, hadj, hlab⟩ := exists_applyProbeRelabels s d hne rest e
      refine ⟨.relabel (finProdFinEquiv (s, m)) (finProdFinEquiv (d, m))
          (fun h ↦ hne (congrArg Prod.fst (finProdFinEquiv.injective h))) e',
        eq, fun x y ↦ by simpa [CwExpr.graph_relabel] using hadj x y,
        fun x c m₀ hx ↦ ?_⟩
      rw [CwExpr.label_relabel, hlab x c m₀ hx]
      by_cases hm : m₀ = m
      · subst hm
        by_cases hcs : c = s
        · subst hcs
          by_cases hmem : m₀ ∈ rest
          · simp [hmem, hne.symm]
          · simp [hmem]
        · simp [hcs]
      · have hne' : finProdFinEquiv (if m₀ ∈ rest ∧ c = s then d else c, m₀) ≠
            finProdFinEquiv (s, m) := by
          intro h
          exact hm (congrArg Prod.snd (finProdFinEquiv.injective h))
        simp [hne', hm]

private theorem exists_probeCwExpr {k w : ℕ} (eEquiv : (Fin w → Bool) ≃ Fin (2 ^ w)) :
    ∀ (e : CwExpr k) (mask : e.Vertex → (Fin w → Bool)),
      ∃ (e' : CwExpr (k * 2 ^ w)) (eq : e'.Vertex ≃ e.Vertex),
        (∀ x : e'.Vertex,
          e'.label x = finProdFinEquiv (e.label (eq.toFun x), eEquiv (mask (eq.toFun x)))) ∧
        (∀ x y : e'.Vertex, e'.graph.Adj x y ↔
          e.graph.Adj (eq.toFun x) (eq.toFun y) ∧
            ∀ i : Fin w, ¬ (mask (eq.toFun x) i = true ∧ mask (eq.toFun y) i = true))
  | .empty, _ =>
      ⟨.empty, Equiv.refl _, fun x ↦ x.elim, fun x _ ↦ x.elim⟩
  | .vertex c, mask =>
      ⟨.vertex (finProdFinEquiv (c, eEquiv (mask ()))), Equiv.refl _,
        fun _ ↦ rfl, fun a b ↦ by cases a; cases b; simp⟩
  | .union e₁ e₂, mask => by
      obtain ⟨e₁', eq₁, hl₁, ha₁⟩ := exists_probeCwExpr eEquiv e₁ (fun x ↦ mask (.inl x))
      obtain ⟨e₂', eq₂, hl₂, ha₂⟩ := exists_probeCwExpr eEquiv e₂ (fun y ↦ mask (.inr y))
      refine ⟨.union e₁' e₂', eq₁.sumCongr eq₂, fun x ↦ ?_, fun x y ↦ ?_⟩
      · rcases x with x | y
        · simpa using hl₁ x
        · simpa using hl₂ y
      · rcases x with x | x <;> rcases y with y | y
        · simpa [CwExpr.graph_union] using ha₁ x y
        · simp [CwExpr.graph_union, SimpleGraph.sum_adj]
        · simp [CwExpr.graph_union, SimpleGraph.sum_adj]
        · simpa [CwExpr.graph_union] using ha₂ x y
  | .join s d hne e, mask => by
      obtain ⟨e', eq, hl, ha⟩ := exists_probeCwExpr eEquiv e mask
      let allPairs : List (Fin (2 ^ w) × Fin (2 ^ w)) :=
        (List.finRange (2 ^ w)).flatMap (fun m₁ ↦ (List.finRange (2 ^ w)).map (m₁, ·))
      have hmem_all : ∀ m₁ m₂ : Fin (2 ^ w), (m₁, m₂) ∈ allPairs := by
        intro m₁ m₂
        simp [allPairs]
      obtain ⟨eJ, eqJ, hlJ, haJ⟩ := exists_applyProbeJoins eEquiv s d hne allPairs e'
      refine ⟨eJ, eqJ.trans eq,
        fun x ↦ by simpa [CwExpr.label_join] using (hlJ x).trans (hl (eqJ x)), fun x y ↦ ?_⟩
      rw [haJ x y, ha (eqJ.toFun x) (eqJ.toFun y), CwExpr.graph_join_adj]
      constructor
      · rintro (⟨hE, hdisj⟩ | ⟨⟨m₁, m₂⟩, _, hdp, hlp⟩)
        · exact ⟨Or.inl hE, hdisj⟩
        · rw [hl (eqJ.toFun x), hl (eqJ.toFun y)] at hlp
          rcases hlp with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hp1 := finProdFinEquiv.injective h1
            have hp2 := finProdFinEquiv.injective h2
            have hcs : e.label (eq.toFun (eqJ.toFun x)) = s := congrArg Prod.fst hp1
            have hcd : e.label (eq.toFun (eqJ.toFun y)) = d := congrArg Prod.fst hp2
            have hm1 : eEquiv (mask (eq.toFun (eqJ.toFun x))) = m₁ := congrArg Prod.snd hp1
            have hm2 : eEquiv (mask (eq.toFun (eqJ.toFun y))) = m₂ := congrArg Prod.snd hp2
            refine ⟨Or.inr (Or.inl ⟨hcs, hcd⟩), fun i ⟨hx, hy⟩ ↦ ?_⟩
            apply hdp i
            change eEquiv.symm m₁ i = true ∧ eEquiv.symm m₂ i = true
            rw [← hm1, ← hm2, eEquiv.symm_apply_apply, eEquiv.symm_apply_apply]
            exact ⟨hx, hy⟩
          · have hp1 := finProdFinEquiv.injective h1
            have hp2 := finProdFinEquiv.injective h2
            have hcd : e.label (eq.toFun (eqJ.toFun x)) = d := congrArg Prod.fst hp1
            have hcs : e.label (eq.toFun (eqJ.toFun y)) = s := congrArg Prod.fst hp2
            have hm2 : eEquiv (mask (eq.toFun (eqJ.toFun x))) = m₂ := congrArg Prod.snd hp1
            have hm1 : eEquiv (mask (eq.toFun (eqJ.toFun y))) = m₁ := congrArg Prod.snd hp2
            refine ⟨Or.inr (Or.inr ⟨hcd, hcs⟩), fun i ⟨hx, hy⟩ ↦ ?_⟩
            apply hdp i
            change eEquiv.symm m₁ i = true ∧ eEquiv.symm m₂ i = true
            rw [← hm1, ← hm2, eEquiv.symm_apply_apply, eEquiv.symm_apply_apply]
            exact ⟨hy, hx⟩
      · rintro ⟨hE | (⟨h1, h2⟩ | ⟨h1, h2⟩), hdisj⟩
        · exact Or.inl ⟨hE, hdisj⟩
        · right
          refine ⟨(eEquiv (mask (eq.toFun (eqJ.toFun x))),
              eEquiv (mask (eq.toFun (eqJ.toFun y)))), hmem_all _ _,
            fun i ↦ by simpa [eEquiv.symm_apply_apply] using hdisj i, Or.inl ?_⟩
          change e.label (eq.toFun (eqJ.toFun x)) = s at h1
          change e.label (eq.toFun (eqJ.toFun y)) = d at h2
          rw [hl (eqJ.toFun x), hl (eqJ.toFun y), h1, h2]
          exact ⟨rfl, rfl⟩
        · right
          refine ⟨(eEquiv (mask (eq.toFun (eqJ.toFun y))),
              eEquiv (mask (eq.toFun (eqJ.toFun x)))), hmem_all _ _,
            fun i ⟨hy, hx⟩ ↦ ?_, Or.inr ?_⟩
          · change eEquiv.symm (eEquiv (mask (eq.toFun (eqJ.toFun y)))) i = true at hy
            change eEquiv.symm (eEquiv (mask (eq.toFun (eqJ.toFun x)))) i = true at hx
            rw [eEquiv.symm_apply_apply] at hy hx
            exact hdisj i ⟨hx, hy⟩
          · change e.label (eq.toFun (eqJ.toFun x)) = d at h1
            change e.label (eq.toFun (eqJ.toFun y)) = s at h2
            rw [hl (eqJ.toFun x), hl (eqJ.toFun y), h1, h2]
            exact ⟨rfl, rfl⟩
  | .relabel s d hne e, mask => by
      obtain ⟨e', eq, hl, ha⟩ := exists_probeCwExpr eEquiv e mask
      obtain ⟨eR, eqR, haR, hlR⟩ := exists_applyProbeRelabels s d hne (List.finRange (2 ^ w)) e'
      refine ⟨eR, eqR.trans eq,
        fun x ↦ ?_, fun x y ↦ by simpa [CwExpr.graph_relabel] using (haR x y).trans (ha _ _)⟩
      have hlab := hlR x (e.label (eq (eqR x))) (eEquiv (mask (eq (eqR x)))) (hl (eqR x))
      simpa [CwExpr.label_relabel] using hlab

/-- **Prose bound (`main.tex:223`)**: Every `w`-probe `𝒞_k`-graph has clique-width at most
`k * 2 ^ w`. -/
theorem IsProbeGraph.hasCliqueWidth_mul_two_pow {V : Type*} {G : SimpleGraph V} {k w : ℕ}
    (h : IsProbeGraph (cliqueWidthFamily V k) G w) : G.HasCliqueWidth (k * 2 ^ w) := by
  classical
  obtain ⟨H, N, hH, hle, hind, hmiss⟩ := isProbeGraph_iff.mp h
  obtain ⟨e, ⟨iso⟩⟩ := mem_cliqueWidthFamily_iff.mp hH
  have hcard : Fintype.card (Fin w → Bool) = 2 ^ w := by simp
  let eEquiv : (Fin w → Bool) ≃ Fin (2 ^ w) := Fintype.equivFinOfCardEq hcard
  let mask : e.Vertex → (Fin w → Bool) := fun x i ↦ decide (iso x ∈ N i)
  obtain ⟨e', eq, _, ha⟩ := exists_probeCwExpr eEquiv e mask
  refine ⟨e', ⟨{
    toEquiv := eq.trans iso.toEquiv
    map_rel_iff' := fun {x y} ↦ ?_
  }⟩⟩
  change G.Adj (iso (eq x)) (iso (eq y)) ↔ e'.graph.Adj x y
  rw [ha x y, probe_adj_iff hind hle hmiss, iso.map_adj_iff]
  simp [mask]

end ProbeGraphs

/-! ### 4. Polynomial-Size Induced Universal Graphs (`main.tex:164`) -/

section InducedUniversal

/-- **Induced universal graph consequence (`main.tex:164`)**: If a hereditary graph property `P`
admits an efficient (`O(log n)`-bit) adjacency labeling scheme, then there exist constants
`C d : ℕ` such that for every `n : ℕ` there is an induced universal graph `U` for `P` at size `n`
on at most `C * (n + 1) ^ d` vertices. -/
theorem exists_poly_inducedUniversal_of_efficient_labeling.{u}
    {P : ∀ {V : Type u}, SimpleGraph V → Prop}
    (hP : IsHereditary P) (heff : HasEfficientAdjacencyLabeling P) :
    ∃ C deg : ℕ, ∀ n : ℕ,
      ∃ (W : Type u) (_ : Fintype W) (U : SimpleGraph W),
        Fintype.card W ≤ C * (n + 1) ^ deg ∧ IsInducedUniversal P n U := by
  obtain ⟨c, d, hS⟩ := hasEfficientAdjacencyLabeling_iff.mp heff
  refine ⟨2 ^ d, c + 2, fun n ↦ ?_⟩
  let L : Fin (n + 1) → ℕ := fun m ↦ c * Nat.log 2 m.1 + d
  have hscheme : ∀ m : Fin (n + 1),
      Nonempty (AdjacencyLabelingScheme
        {G : SimpleGraph (ULift.{u} (Fin m.1)) | P G} (L m)) := by
    intro m
    have hcard : Fintype.card (ULift.{u} (Fin m.1)) = m.1 := by simp
    have hm := hasAdjacencyLabeling_iff.mp (hS (ULift.{u} (Fin m.1)))
    rwa [hcard] at hm
  let S : (m : Fin (n + 1)) →
      AdjacencyLabelingScheme {G : SimpleGraph (ULift.{u} (Fin m.1)) | P G} (L m) :=
    fun m ↦ Classical.choice (hscheme m)
  let WBase : Type := (m : Fin (n + 1)) × (Fin m.1 × Cslib.BitString (L m))
  let W : Type u := ULift.{u} WBase
  let U : SimpleGraph W :=
    { Adj := fun x y ↦
        ∃ h : x.down.1 = y.down.1,
          x.down.2.1.1 ≠ y.down.2.1.1 ∧
          (S x.down.1).dec x.down.2.2 (cast (by rw [h]) y.down.2.2) = true ∧
          (S x.down.1).dec (cast (by rw [h]) y.down.2.2) x.down.2.2 = true
      symm := ⟨by
        rintro ⟨⟨m₁, i₁, b₁⟩⟩ ⟨⟨m₂, i₂, b₂⟩⟩ ⟨hm, hne, h1, h2⟩
        dsimp at hm hne h1 h2
        subst hm
        exact ⟨rfl, Ne.symm hne, h2, h1⟩⟩
      loopless := ⟨by
        rintro ⟨⟨m, i, b⟩⟩ ⟨_, hne, _⟩
        exact hne rfl⟩ }
  refine ⟨W, inferInstance, U, ?_, ?_⟩
  · have hcardBit : ∀ m : Fin (n + 1), Fintype.card (Cslib.BitString (L m)) = 2 ^ (L m) := by
      intro m
      change Fintype.card (Fin (L m) → Bool) = 2 ^ (L m)
      simp
    have hWcard : Fintype.card W = ∑ m : Fin (n + 1), m.1 * 2 ^ (L m) := by
      rw [Fintype.card_ulift, Fintype.card_sigma]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Fintype.card_prod, Fintype.card_fin, hcardBit m]
    rw [hWcard]
    have hterm : ∀ m : Fin (n + 1), m.1 * 2 ^ (L m) ≤ (n + 1) * (2 ^ d * (n + 1) ^ c) := by
      intro m
      have hlogpow : 2 ^ Nat.log 2 m.1 ≤ n + 1 := by
        by_cases hm0 : m.1 = 0
        · simp [hm0]
        · exact le_trans (Nat.pow_log_le_self 2 hm0) (by omega)
      have hpow : 2 ^ (L m) ≤ 2 ^ d * (n + 1) ^ c := by
        dsimp [L]
        rw [pow_add, mul_comm (2 ^ (c * Nat.log 2 m.1)), mul_comm c, pow_mul]
        exact Nat.mul_le_mul_left (2 ^ d) (Nat.pow_le_pow_left hlogpow c)
      exact Nat.mul_le_mul (by omega) hpow
    calc
      ∑ m : Fin (n + 1), m.1 * 2 ^ (L m)
          ≤ ∑ _m : Fin (n + 1), (n + 1) * (2 ^ d * (n + 1) ^ c) :=
        Finset.sum_le_sum fun m _ ↦ hterm m
      _ = (n + 1) * ((n + 1) * (2 ^ d * (n + 1) ^ c)) := by simp
      _ = 2 ^ d * (n + 1) ^ (c + 2) := by ring
  · rw [isInducedUniversal_iff]
    intro V _ G hcard hG
    let m : Fin (n + 1) := ⟨Nat.card V, Nat.lt_succ_of_le hcard⟩
    let e : V ≃ ULift.{u} (Fin m.1) := (Finite.equivFin V).trans Equiv.ulift.symm
    let G' : SimpleGraph (ULift.{u} (Fin m.1)) := G.map e.toEmbedding
    have hiso : G' ≃g G :=
      { toEquiv := e.symm
        map_rel_iff' := fun {a b} ↦ by
          simp only [G', SimpleGraph.map_adj, Equiv.toEmbedding_apply]
          exact ⟨fun h ↦ ⟨e.symm a, e.symm b, h, e.apply_symm_apply a, e.apply_symm_apply b⟩,
            fun ⟨x, y, hxy, hx, hy⟩ ↦ by
              have hx' : e.symm a = x := e.injective (by rw [e.apply_symm_apply, hx])
              have hy' : e.symm b = y := e.injective (by rw [e.apply_symm_apply, hy])
              rwa [hx', hy']⟩ }
    have hG' : P G' := (isHereditary_iff.mp hP) hG ⟨hiso.toEmbedding⟩
    refine ⟨{
      toFun := fun v ↦ ULift.up ⟨m, (e v).down, (S m).enc ⟨G', hG'⟩ (e v)⟩
      inj' := fun u v huv ↦ by
        have hdown : (e u).down.1 = (e v).down.1 :=
          congrArg (fun z : W ↦ z.down.2.1.1) huv
        exact e.injective (ULift.down_injective (Fin.ext hdown))
      map_rel_iff' := fun {u v} ↦ ?_
    }⟩
    change (∃ h : m = m, (e u).down.1 ≠ (e v).down.1 ∧
        (S m).dec ((S m).enc ⟨G', hG'⟩ (e u)) ((S m).enc ⟨G', hG'⟩ (e v)) = true ∧
        (S m).dec ((S m).enc ⟨G', hG'⟩ (e v)) ((S m).enc ⟨G', hG'⟩ (e u)) = true) ↔
      G.Adj u v
    rw [(S m).dec_enc_iff ⟨G', hG'⟩ (e u) (e v), (S m).dec_enc_iff ⟨G', hG'⟩ (e v) (e u)]
    have hG'adj : ∀ a b : V, G'.Adj (e a) (e b) ↔ G.Adj a b := by
      intro a b
      simp only [G', SimpleGraph.map_adj, Equiv.toEmbedding_apply]
      exact ⟨fun ⟨x, y, hxy, hx, hy⟩ ↦ by rw [← e.injective hx, ← e.injective hy]; exact hxy,
        fun h ↦ ⟨a, b, h, rfl, rfl⟩⟩
    rw [hG'adj u v, hG'adj v u]
    constructor
    · rintro ⟨_, _, huv, _⟩; exact huv
    · intro huv
      refine ⟨rfl, ?_, huv, huv.symm⟩
      intro heq
      exact G.ne_of_adj huv (e.injective (ULift.down_injective (Fin.ext heq)))

end InducedUniversal

/-! ### 5. Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

section Witnesses

/-- Unconditional non-degenerate witness for `IsProbeGraph` (`probeCliqueWidthFamily`):
`K₄ - {0, 1}` is a nonempty, non-complete `1`-probe `𝒞₂`-graph (`G ≠ ⊥`, `G ≠ H`,
`H ∈ cliqueWidthFamily (Fin 4) 2`, and `fWidth ≤ 1`). -/
theorem witness_probe_cliqueWidth :
    ∃ G : SimpleGraph (Fin 4),
      G ≠ ⊥ ∧ G ≠ ⊤ ∧ G ∈ probeCliqueWidthFamily (Fin 4) 2 1 ∧
      fWidth (cliqueWidthFamily (Fin 4) 2) G ≤ 1 := by
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun u v ↦ u ≠ v ∧ ¬ (u.1 ≤ 1 ∧ v.1 ≤ 1)
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, fun ⟨hv, hu⟩ ↦ h ⟨hu, hv⟩⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hK4_cw : (⊤ : SimpleGraph (Fin 4)).HasCliqueWidth 2 := by
    let T1 : UnionTree 2 := .node (.leaf 0) (.leaf 1) [.join 0 1 (by decide), .relabel 0 1]
    let T2 : UnionTree 2 := .node (.leaf 0) T1 [.join 0 1 (by decide), .relabel 0 1]
    let T4 : UnionTree 2 := .node (.leaf 0) T2 [.join 0 1 (by decide)]
    have hT1_col : ∀ u : T1.Leaf, T1.color u = 1 := by
      rintro (a | a)
      · rw [UnionTree.color_node_inl, UnionTree.color_leaf]; simp
      · rw [UnionTree.color_node_inr, UnionTree.color_leaf]; simp
    have hT2_col : ∀ u : T2.Leaf, T2.color u = 1 := by
      rintro (a | a)
      · rw [UnionTree.color_node_inl, UnionTree.color_leaf]; simp
      · rw [UnionTree.color_node_inr, hT1_col a]; simp
    have hT1_adj : ∀ u v : T1.Leaf, T1.adjBool u v = true ↔ u ≠ v := by
      rintro (a | a) (b | b) <;> cases a <;> cases b
      · rw [UnionTree.adjBool_node_inl_inl, UnionTree.adjBool_leaf, UnionTree.color_leaf]; simp
      · rw [UnionTree.adjBool_node_inl_inr, UnionTree.color_leaf, UnionTree.color_leaf]; simp
      · rw [UnionTree.adjBool_node_inr_inl, UnionTree.color_leaf, UnionTree.color_leaf]; simp
      · rw [UnionTree.adjBool_node_inr_inr, UnionTree.adjBool_leaf, UnionTree.color_leaf]; simp
    have hT2_adj : ∀ u v : T2.Leaf, T2.adjBool u v = true ↔ u ≠ v := by
      rintro (a | a) (b | b)
      · cases a; cases b
        rw [UnionTree.adjBool_node_inl_inl, UnionTree.adjBool_leaf, UnionTree.color_leaf]; simp
      · rw [UnionTree.adjBool_node_inl_inr, UnionTree.color_leaf, hT1_col b]; simp
      · rw [UnionTree.adjBool_node_inr_inl, hT1_col a, UnionTree.color_leaf]; simp
      · rw [UnionTree.adjBool_node_inr_inr, hT1_col a, hT1_col b, opsJoins_self, Bool.or_false,
          hT1_adj a b]
        exact not_congr ⟨congrArg Sum.inr, Sum.inr.inj⟩
    have hT4_adj : ∀ u v : T4.Leaf, T4.adjBool u v = true ↔ u ≠ v := by
      rintro (a | a) (b | b)
      · cases a; cases b
        rw [UnionTree.adjBool_node_inl_inl, UnionTree.adjBool_leaf, UnionTree.color_leaf]; simp
      · rw [UnionTree.adjBool_node_inl_inr, UnionTree.color_leaf, hT2_col b]; simp
      · rw [UnionTree.adjBool_node_inr_inl, hT2_col a, UnionTree.color_leaf]; simp
      · rw [UnionTree.adjBool_node_inr_inr, hT2_col a, hT2_col b, opsJoins_self, Bool.or_false,
          hT2_adj a b]
        exact not_congr ⟨congrArg Sum.inr, Sum.inr.inj⟩
    obtain ⟨e, ⟨iso⟩⟩ := T4.hasCliqueWidth
    let eq4 : T4.Leaf ≃ Fin 4 :=
      { toFun := fun x ↦ match x with
          | .inl () => ⟨0, by decide⟩
          | .inr (.inl ()) => ⟨1, by decide⟩
          | .inr (.inr (.inl ())) => ⟨2, by decide⟩
          | .inr (.inr (.inr ())) => ⟨3, by decide⟩
        invFun := fun i ↦ match i with
          | ⟨0, _⟩ => .inl ()
          | ⟨1, _⟩ => .inr (.inl ())
          | ⟨2, _⟩ => .inr (.inr (.inl ()))
          | ⟨3, _⟩ => .inr (.inr (.inr ()))
        left_inv := fun x ↦ by rcases x with ⟨⟩ | (⟨⟩ | (⟨⟩ | ⟨⟩)) <;> rfl
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    let iso4 : T4.graph ≃g (⊤ : SimpleGraph (Fin 4)) :=
      { toEquiv := eq4
        map_rel_iff' := fun {a b} ↦ by
          change eq4 a ≠ eq4 b ↔ T4.graph.Adj a b
          rw [UnionTree.graph_adj_iff, hT4_adj a b, eq4.injective.ne_iff] }
    exact ⟨e, ⟨iso.trans iso4⟩⟩
  have hprobe : IsProbeGraph (cliqueWidthFamily (Fin 4) 2) G 1 := by
    rw [isProbeGraph_iff]
    refine ⟨⊤, fun _ ↦ {u : Fin 4 | u.1 ≤ 1}, mem_cliqueWidthFamily_iff.mpr hK4_cw, ?_, ?_, ?_⟩
    · intro u v hadj; exact hadj.1
    · intro _ u hu v hv _ hadj
      exact hadj.2 ⟨hu, hv⟩
    · intro u v htop hng
      refine ⟨0, ?_⟩
      by_contra hnot
      exact hng ⟨htop, hnot⟩
  refine ⟨G, ?_, ?_, mem_probeCliqueWidthFamily_iff.mpr hprobe, fWidth_le_coe_iff.mpr hprobe⟩
  · intro hbot
    have hadj : G.Adj 0 2 := ⟨by decide, by decide⟩
    rw [hbot] at hadj
    exact hadj
  · intro htop
    have hnot : ¬ G.Adj 0 1 := fun h ↦ h.2 ⟨by decide, by decide⟩
    exact hnot (htop.symm ▸ (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 1))

/-- Unconditional non-degenerate sharp witness for Section 2 (`NoUnaryNonRoot`, `InLeafClass`,
`¬ IsCaterpillar`, and `InCaterpillarClass`): the `7`-vertex depth-2 complete binary tree rooted
at `0` (with children `1, 2` of `0`, leaves `3, 4` of `1`, and leaves `5, 6` of `2`) satisfies
`NoUnaryNonRoot`, lies in `ℒ_4` (`4` leaves), is NOT a rooted caterpillar (`∉ 𝒞_0`, witnessing
sharpness of `ℒ_3 ⊆ 𝒞_0`), and lies in `𝒞_2` by Theorem 2. -/
theorem witness_nonCaterpillar_inCaterpillarClass :
    ∃ (T : SimpleGraph (Fin 7)) (hT : T.IsTree),
      NoUnaryNonRoot hT 0 ∧ InLeafClass 4 hT 0 ∧ ¬ IsCaterpillar hT 0 ∧
      InCaterpillarClass 2 hT 0 := by
  let par : Fin 7 → Fin 7
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 0
    | ⟨3, _⟩ => 1
    | ⟨4, _⟩ => 1
    | ⟨5, _⟩ => 2
    | ⟨6, _⟩ => 2
  let T : SimpleGraph (Fin 7) :=
    { Adj := fun u v ↦ (u ≠ 0 ∧ par u = v) ∨ (v ≠ 0 ∧ par v = u)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u h ↦ by fin_cases u <;> simp [par] at h⟩ }
  let : DecidableRel T.Adj := fun u v ↦ by dsimp [T]; infer_instance
  have hconn : T.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have hreach0 : ∀ w : Fin 7, T.Reachable w 0 := by
      intro w
      fin_cases w
      · exact SimpleGraph.Reachable.refl 0
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact (SimpleGraph.Adj.reachable (by decide : T.Adj 3 1)).trans
          (SimpleGraph.Adj.reachable (by decide : T.Adj 1 0))
      · exact (SimpleGraph.Adj.reachable (by decide : T.Adj 4 1)).trans
          (SimpleGraph.Adj.reachable (by decide : T.Adj 1 0))
      · exact (SimpleGraph.Adj.reachable (by decide : T.Adj 5 2)).trans
          (SimpleGraph.Adj.reachable (by decide : T.Adj 2 0))
      · exact (SimpleGraph.Adj.reachable (by decide : T.Adj 6 2)).trans
          (SimpleGraph.Adj.reachable (by decide : T.Adj 2 0))
    exact (hreach0 u).trans (hreach0 v).symm
  have hedge : Fintype.card T.edgeSet = 6 := by decide
  have hT : T.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    have := hedge
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  have hdist0 : T.dist 0 0 = 0 := SimpleGraph.dist_self
  have hdist1 : T.dist 0 1 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  have hdist2 : T.dist 0 2 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  have hdist_leaf : ∀ x : Fin 7, 3 ≤ x.1 → T.dist 0 x = 2 := by
    intro x hx
    have hne0 : x ≠ 0 := by intro h; subst h; omega
    have hnadj0 : ¬ T.Adj 0 x := by fin_cases x <;> simp [T, par] at hx ⊢
    have hle2 : T.dist 0 x ≤ 2 := by
      rcases x with ⟨_ | _ | _ | _ | _ | _ | _ | _, hx'⟩
      · dsimp at hx; omega
      · dsimp at hx; omega
      · dsimp at hx; omega
      · exact SimpleGraph.dist_le (.cons (by decide : T.Adj 0 1)
          (.cons (by decide : T.Adj 1 3) .nil))
      · exact SimpleGraph.dist_le (.cons (by decide : T.Adj 0 1)
          (.cons (by decide : T.Adj 1 4) .nil))
      · exact SimpleGraph.dist_le (.cons (by decide : T.Adj 0 2)
          (.cons (by decide : T.Adj 2 5) .nil))
      · exact SimpleGraph.dist_le (.cons (by decide : T.Adj 0 2)
          (.cons (by decide : T.Adj 2 6) .nil))
      · omega
    have hge2 : 2 ≤ T.dist 0 x := by
      by_contra hlt
      have h01 : T.dist 0 x = 0 ∨ T.dist 0 x = 1 := by omega
      rcases h01 with h0 | h1
      · exact hne0 ((hconn.dist_eq_zero_iff).mp h0).symm
      · exact hnadj0 (SimpleGraph.dist_eq_one_iff_adj.mp h1)
    omega
  have hdist_val : ∀ x : Fin 7, T.dist 0 x = if x = 0 then 0 else if x.1 ≤ 2 then 1 else 2 := by
    intro x
    rcases x with ⟨_ | _ | _ | _ | _ | _ | _ | _, hx'⟩
    · exact hdist0
    · exact hdist1
    · exact hdist2
    · exact hdist_leaf 3 (by decide)
    · exact hdist_leaf 4 (by decide)
    · exact hdist_leaf 5 (by decide)
    · exact hdist_leaf 6 (by decide)
    · omega
  have hisChild : ∀ u v : Fin 7, hT.IsChild 0 u v ↔ v ≠ 0 ∧ par v = u := by
    intro u v
    rw [hT.isChild_iff_adj_and_dist_eq, hdist_val u, hdist_val v]
    fin_cases u <;> fin_cases v <;> decide
  have hleaf : ∀ v : Fin 7, hT.IsLeaf 0 v ↔ 3 ≤ v.1 := by
    intro v
    rw [hT.isLeaf_iff]
    simp only [hisChild]
    fin_cases v <;> decide
  have hnoU : NoUnaryNonRoot hT 0 := by
    rw [noUnaryNonRoot_iff]
    intro v hv0
    rcases v with ⟨_ | _ | _ | _ | _ | _ | _ | _, hv'⟩
    · exact absurd rfl hv0
    · right
      exact ⟨3, (hisChild 1 3).mpr ⟨by decide, rfl⟩, 4, (hisChild 1 4).mpr ⟨by decide, rfl⟩,
        by decide⟩
    · right
      exact ⟨5, (hisChild 2 5).mpr ⟨by decide, rfl⟩, 6, (hisChild 2 6).mpr ⟨by decide, rfl⟩,
        by decide⟩
    · exact Or.inl ((hleaf 3).mpr (by decide))
    · exact Or.inl ((hleaf 4).mpr (by decide))
    · exact Or.inl ((hleaf 5).mpr (by decide))
    · exact Or.inl ((hleaf 6).mpr (by decide))
    · omega
  have hL4 : InLeafClass 4 hT 0 := by
    rw [inLeafClass_iff]
    refine ⟨hnoU, ?_⟩
    rw [numLeaves_eq_card]
    have hset : leafSet hT 0 = {v : Fin 7 | 3 ≤ v.1} := by
      ext v; simp [mem_leafSet_iff, hleaf]
    rw [hset, Nat.card_eq_fintype_card]
    have hcard : Fintype.card {v : Fin 7 // 3 ≤ v.1} = 4 := by decide
    exact le_of_eq hcard
  have hnotCat : ¬ IsCaterpillar hT 0 := by
    rw [isCaterpillar_iff]
    rintro ⟨w, hw, hcov⟩
    have hw3 : 3 ≤ w.1 := (hleaf w).mp hw
    have hnot1 : ¬ hT.IsLeaf 0 1 := by rw [hleaf]; decide
    have hnot2 : ¬ hT.IsLeaf 0 2 := by rw [hleaf]; decide
    rcases w with ⟨_ | _ | _ | _ | _ | _ | _ | _, hw'⟩
    · dsimp at hw3; omega
    · dsimp at hw3; omega
    · dsimp at hw3; omega
    · let p : T.Walk 0 3 := .cons (by decide : T.Adj 0 1) (.cons (by decide : T.Adj 1 3) .nil)
      have hp : p.IsPath := by rw [SimpleGraph.Walk.isPath_def]; decide
      have heq : p = hT.uniquePath 0 3 := hT.uniquePath_eq_of_isPath hp
      have h2m : (2 : Fin 7) ∉ (hT.uniquePath 0 3).support := by rw [← heq]; decide
      exact hnot2 (hcov 2 h2m)
    · let p : T.Walk 0 4 := .cons (by decide : T.Adj 0 1) (.cons (by decide : T.Adj 1 4) .nil)
      have hp : p.IsPath := by rw [SimpleGraph.Walk.isPath_def]; decide
      have heq : p = hT.uniquePath 0 4 := hT.uniquePath_eq_of_isPath hp
      have h2m : (2 : Fin 7) ∉ (hT.uniquePath 0 4).support := by rw [← heq]; decide
      exact hnot2 (hcov 2 h2m)
    · let p : T.Walk 0 5 := .cons (by decide : T.Adj 0 2) (.cons (by decide : T.Adj 2 5) .nil)
      have hp : p.IsPath := by rw [SimpleGraph.Walk.isPath_def]; decide
      have heq : p = hT.uniquePath 0 5 := hT.uniquePath_eq_of_isPath hp
      have h1m : (1 : Fin 7) ∉ (hT.uniquePath 0 5).support := by rw [← heq]; decide
      exact hnot1 (hcov 1 h1m)
    · let p : T.Walk 0 6 := .cons (by decide : T.Adj 0 2) (.cons (by decide : T.Adj 2 6) .nil)
      have hp : p.IsPath := by rw [SimpleGraph.Walk.isPath_def]; decide
      have heq : p = hT.uniquePath 0 6 := hT.uniquePath_eq_of_isPath hp
      have h1m : (1 : Fin 7) ∉ (hT.uniquePath 0 6).support := by rw [← heq]; decide
      exact hnot1 (hcov 1 h1m)
    · omega
  have hcat2 : InCaterpillarClass 2 hT 0 := by
    have hlog := inCaterpillarClass_of_inLeafClass (by decide : 1 ≤ 4) hL4
    have hle : Nat.log 2 4 ≤ 2 := by decide
    exact inCaterpillarClass_mono hle hlog
  exact ⟨T, hT, hnoU, hL4, hnotCat, hcat2⟩

end Witnesses

end Papers.arxiv_2201_04749
