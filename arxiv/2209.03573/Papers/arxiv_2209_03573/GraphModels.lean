module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Chung, Nicholas Sieger, "Quasi-Random
   Influences of Boolean Functions", arXiv:2209.03573 (v1), https://arxiv.org/abs/2209.03573v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.HereditaryGraph.BipartitePart
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2209_03573.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Graph Models Associated to Boolean Functions

This module formalizes the bipartite Cayley graph $BC(f)$, injective and all-maps bipartite graph
homomorphism densities, edge-colored multigraphs, the rainbow Hamming graph $RHG(k, f)$, rainbow
embeddings, and the concrete figure examples from `arXiv:2209.03573v1` (*Quasi-Random Influences
of Boolean Functions* by Fan Chung and Nicholas Sieger), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_03573.bipartiteCayleyGraph`,
  `Papers.arxiv_2209_03573.bipartiteCayleyGraph_swapIso`,
  `Papers.arxiv_2209_03573.card_edgeFinset_bipartiteCayleyGraph`,
  `Papers.arxiv_2209_03573.commonNeighbors_bipartiteCayleyGraph_inl_card`: the bipartite Cayley
  simple graph $BC(f)$, its part-swapping automorphism, edge count, and common-neighbor counts.
- `Papers.arxiv_2209_03573.bipRightNeighbors`, `Papers.arxiv_2209_03573.bipRightDeg`,
  `Papers.arxiv_2209_03573.HasMaxRightDegLE`, `Papers.arxiv_2209_03573.bipRightDegFinset`,
  `Papers.arxiv_2209_03573.bipartiteCayleyBip`, `Papers.arxiv_2209_03573.IsBipartiteHom`,
  `Papers.arxiv_2209_03573.bhom`, `Papers.arxiv_2209_03573.bhomFixedLeft`,
  `Papers.arxiv_2209_03573.homFixedLeft`: degree helpers on `BipartiteGraph` and normalized
  bipartite homomorphism densities.
- `Papers.arxiv_2209_03573.ColoredMultigraph`,
  `Papers.arxiv_2209_03573.rainbowHammingGraph`,
  `Papers.arxiv_2209_03573.IsRainbowEmbedding`, `Papers.arxiv_2209_03573.rainbowEmb`,
  `Papers.arxiv_2209_03573.rainbowEmbFixedVert`,
  `Papers.arxiv_2209_03573.homRainbowEmbFixedVert`: edge-colored multigraphs, $RHG(k, f)$, and
  normalized rainbow embedding densities.
- `Papers.arxiv_2209_03573.nandBoolTwo`, `Papers.arxiv_2209_03573.starOneTwoGraph`,
  `Papers.arxiv_2209_03573.rainbowEmbFixedVert_starOneTwo_nandBoolTwo`: exact evaluation on
  $RHG(1, h)$ for $h(z) = (-1)^{1 - z_0 z_1}$ and $K_{1, 2}$.

## Source correspondence

`booleanqr-v1.tex` (`arXiv:2209.03573v1`):

- `\label{defn bipartite Cayley graph}` and `\label{figure double cover example}` (L239–281):
  `bipartiteCayleyGraph`, `bipartiteCayleyGraph_swapIso`,
  `card_edgeFinset_bipartiteCayleyGraph`, `card_edgeFinset_bipartiteCayleyGraph_xorTwo`.
- `\label{defn bipartite graph homomorphism}` (L285–300): `bipRightNeighbors`, `bipRightDeg`,
  `HasMaxRightDegLE`, `bipRightDegFinset`, `IsBipartiteHom`, `bhom`, `bhomFixedLeft`,
  `homFixedLeft`.
- `\label{defn colored multigraph}`, and
  `\label{figure rainbow Hamming graph example}` (L303–338): `ColoredMultigraph`,
  `rainbowHammingGraph`, `nandBoolTwo`, `rainbowHammingGraph_nandBoolTwo_edges`.
- `\label{defn rainbow embedding}` (L343–358) and Remark 3.1 (L478–480): `IsRainbowEmbedding`,
  `rainbowEmb`, `rainbowEmbFixedVert`, `homRainbowEmbFixedVert`, `starOneTwoGraph`,
  `rainbowEmbFixedVert_starOneTwo_nandBoolTwo`.

## Formalization Notes

- Remark 3.1 (L478–480): in `RHG(1, h)` for $h(z) = (-1)^{1 - z_0 z_1}$, the valid colors for
  edge $\{00, 01\}$ are $\{00, 01\}$ and for $\{00, 10\}$ are $\{00, 10\}$ (note Figure 3 also
  draws color `11` on `{00, 01}` and `{00, 10}`, whereas $h(11) = 1 \ne -1 = h(01 + 11)$), so `3`
  of the `12` injective edge-colorings of $K_{1,2}$ are rainbow embeddings (`1 / 4`, rather than
  `4` of `12`; see `rainbowEmbFixedVert_starOneTwo_nandBoolTwo`).
-/

public section

namespace Papers.arxiv_2209_03573

open scoped BigOperators SimpleGraph

/-- Bipartite Cayley simple graph $BC(f)$ on `(Fin n → ZMod 2) ⊕ (Fin n → ZMod 2)`. -/
def bipartiteCayleyGraph {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) :
    SimpleGraph ((Fin n → ZMod 2) ⊕ (Fin n → ZMod 2)) where
  Adj
    | Sum.inl u, Sum.inr v | Sum.inr v, Sum.inl u => f (u + v) = -1
    | _, _ => False
  symm := ⟨fun a b h ↦ by cases a <;> cases b <;> exact h⟩
  loopless := ⟨fun a h ↦ by cases a <;> exact h⟩

/-- Scoped classical decidability of adjacency in `bipartiteCayleyGraph f`. -/
noncomputable scoped instance instDecidableRelBipartiteCayleyGraphAdj {n : ℕ}
    (f : (Fin n → ZMod 2) → ℝ) : DecidableRel (bipartiteCayleyGraph f).Adj :=
  fun _ _ ↦ Classical.propDecidable _

@[simp, grind =] theorem bipartiteCayleyGraph_adj_inl_inr {n : ℕ} (f : (Fin n → ZMod 2) → ℝ)
    (u v : Fin n → ZMod 2) :
    (bipartiteCayleyGraph f).Adj (Sum.inl u) (Sum.inr v) ↔ f (u + v) = -1 := by exact Iff.rfl
@[simp, grind =] theorem bipartiteCayleyGraph_adj_inr_inl {n : ℕ} (f : (Fin n → ZMod 2) → ℝ)
    (u v : Fin n → ZMod 2) :
    (bipartiteCayleyGraph f).Adj (Sum.inr v) (Sum.inl u) ↔ f (u + v) = -1 := by exact Iff.rfl
@[simp] theorem bipartiteCayleyGraph_adj_inl_inl {n : ℕ} (f : (Fin n → ZMod 2) → ℝ)
    (u v : Fin n → ZMod 2) : ¬ (bipartiteCayleyGraph f).Adj (Sum.inl u) (Sum.inl v) := id
@[simp] theorem bipartiteCayleyGraph_adj_inr_inr {n : ℕ} (f : (Fin n → ZMod 2) → ℝ)
    (u v : Fin n → ZMod 2) : ¬ (bipartiteCayleyGraph f).Adj (Sum.inr u) (Sum.inr v) := id

/-- Left-right part-swapping automorphism of `bipartiteCayleyGraph f`. -/
def bipartiteCayleyGraph_swapIso {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) :
    bipartiteCayleyGraph f ≃g bipartiteCayleyGraph f where
  toEquiv := Equiv.sumComm (Fin n → ZMod 2) (Fin n → ZMod 2)
  map_rel_iff' {a b} := by cases a <;> cases b <;> simp [add_comm]

/-- Common right-neighbor cardinality for two left vertices `u, v` in `bipartiteCayleyGraph f`. -/
theorem commonNeighbors_bipartiteCayleyGraph_inl_card {n : ℕ} (f : (Fin n → ZMod 2) → ℝ)
    (u v : Fin n → ZMod 2) :
    ((bipartiteCayleyGraph f).neighborFinset (Sum.inl u) ∩
        (bipartiteCayleyGraph f).neighborFinset (Sum.inl v)).card =
      (@Finset.filter (Fin n → ZMod 2) (fun c ↦ f (u + c) = -1 ∧ f (v + c) = -1)
        (Classical.decPred _) Finset.univ).card := by
  classical symm
  refine Finset.card_bij (fun c _ ↦ Sum.inr c)
    (fun c hc ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc; simp [hc])
    (fun _ _ _ _ h ↦ Sum.inr.inj h) fun w hw ↦ ?_
  simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
  cases w with | inl _ => simp at hw | inr c => exact ⟨c, by simp at hw; simp [hw], rfl⟩

/-- The number of edges in `bipartiteCayleyGraph f` equals $2^{2n} \mathbb{P}_x[f(x) = -1]$. -/
theorem card_edgeFinset_bipartiteCayleyGraph {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) :
    ((bipartiteCayleyGraph f).edgeFinset.card : ℝ) =
      (2 : ℝ) ^ (2 * n) * (𝔼 x : Fin n → ZMod 2, if f x = -1 then (1 : ℝ) else 0) := by
  classical
  have hbij : (bipartiteCayleyGraph f).edgeFinset.card =
      ((Finset.univ : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))).filter
        (fun p ↦ f (p.1 + p.2) = -1)).card := by
    symm
    refine Finset.card_bij (fun p _ ↦ s(Sum.inl p.1, Sum.inr p.2))
      (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun e he ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [SimpleGraph.mem_edgeFinset, hp]
    · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
      · exact (Sum.inl_ne_inr h1).elim
    · rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with | _ a b =>
        rw [SimpleGraph.mem_edgeSet] at he
        cases a with
        | inl u =>
          cases b with
          | inl _ => simp at he
          | inr v => exact ⟨(u, v), by simpa using he, rfl⟩
        | inr v =>
          cases b with
          | inl u => exact ⟨(u, v), by simpa [add_comm] using he, Sym2.eq_swap⟩
          | inr _ => simp at he
  rw [hbij, ← Finset.sum_boole (p := fun p : (Fin n → ZMod 2) × (Fin n → ZMod 2) ↦
    f (p.1 + p.2) = -1), Fintype.sum_prod_type]
  have hshift : ∀ u : Fin n → ZMod 2,
      (∑ v : Fin n → ZMod 2, if f (u + v) = -1 then (1 : ℝ) else 0) =
        ∑ x : Fin n → ZMod 2, if f x = -1 then (1 : ℝ) else 0 := fun u ↦
    Fintype.sum_equiv (Equiv.addLeft u) _ _ fun _ ↦ rfl
  simp_rw [hshift, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.expect_eq_sum_div_card]
  have hc : (Fintype.card (Fin n → ZMod 2) : ℝ) = (2 : ℝ) ^ n := by simp [ZMod.card]
  rw [hc, pow_mul']
  have hne : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  field_simp

/-- Concrete verification of Figure 2: for $g(z) = (-1)^{z_0 + z_1}$ on $\mathbb{F}_2^2$,
`bipartiteCayleyGraph` has `8` edges. -/
theorem card_edgeFinset_bipartiteCayleyGraph_xorTwo :
    (bipartiteCayleyGraph (fourierChar (allOnesVec (Fin 2)))).edgeFinset.card = 8 := by
  have h := card_edgeFinset_bipartiteCayleyGraph (fourierChar (allOnesVec (Fin 2)))
  have hexp : (𝔼 x : Fin 2 → ZMod 2,
      if fourierChar (allOnesVec (Fin 2)) x = -1 then (1 : ℝ) else 0) = 1 / 2 := by
    have hsum : (𝔼 x : Fin 2 → ZMod 2, fourierChar (allOnesVec (Fin 2)) x) = 0 := by
      rw [expect_fourierChar, ite_eq_right_iff.mpr]
      intro h0; have := congrFun h0 0; simp at this
    have hrel : ∀ x : Fin 2 → ZMod 2,
        (if fourierChar (allOnesVec (Fin 2)) x = -1 then (1 : ℝ) else 0) =
          (1 - fourierChar (allOnesVec (Fin 2)) x) / 2 := fun x ↦ by
      rcases isBoolPM_iff.mp (isBoolPM_fourierChar (allOnesVec (Fin 2))) x with hx | hx <;>
        (rw [hx]; norm_num)
    simp_rw [hrel, div_eq_mul_inv, ← Finset.expect_mul, Finset.expect_sub_distrib,
      Fintype.expect_one, hsum]
    norm_num
  rw [hexp] at h; norm_num at h; exact_mod_cast h

/-- Finset of left neighbors of a right vertex `v` in a `BipartiteGraph`. -/
noncomputable def bipRightNeighbors {U V : Type*} [Fintype U]
    (G : BipartiteGraph U V) (v : V) : Finset U := by
  classical exact Finset.univ.filter (fun u ↦ G.Adj u v)
theorem bipRightNeighbors_def {U V : Type*} [Fintype U] (G : BipartiteGraph U V)
    (v : V) : bipRightNeighbors G v =
      (by classical exact Finset.univ.filter (fun u ↦ G.Adj u v)) := by rfl
@[simp, grind =] theorem mem_bipRightNeighbors_iff {U V : Type*} [Fintype U]
    {G : BipartiteGraph U V} {u : U} {v : V} : u ∈ bipRightNeighbors G v ↔ G.Adj u v := by
  classical simp [bipRightNeighbors_def]

/-- Degree of a right vertex `v` in `G`. -/
noncomputable def bipRightDeg {U V : Type*} [Fintype U] (G : BipartiteGraph U V)
    (v : V) : ℕ := (bipRightNeighbors G v).card
theorem bipRightDeg_def {U V : Type*} [Fintype U] (G : BipartiteGraph U V) (v : V) :
    bipRightDeg G v = (bipRightNeighbors G v).card := by rfl

/-- Predicate asserting that every right vertex of `G` has degree at most `d`. -/
def HasMaxRightDegLE {U V : Type*} [Fintype U] (d : ℕ) (G : BipartiteGraph U V) :
    Prop := ∀ v : V, bipRightDeg G v ≤ d
theorem hasMaxRightDegLE_def {U V : Type*} [Fintype U] (d : ℕ)
    (G : BipartiteGraph U V) : HasMaxRightDegLE d G = ∀ v : V, bipRightDeg G v ≤ d := by rfl
@[simp, grind =] theorem hasMaxRightDegLE_iff {U V : Type*} [Fintype U] {d : ℕ}
    {G : BipartiteGraph U V} : HasMaxRightDegLE d G ↔ ∀ v : V, bipRightDeg G v ≤ d := by
  exact Iff.rfl

/-- Finset of right vertices in `G` having degree `d`. -/
noncomputable def bipRightDegFinset {U V : Type*} [Fintype U] [Fintype V]
    (G : BipartiteGraph U V) (d : ℕ) : Finset V :=
  Finset.univ.filter (fun v ↦ bipRightDeg G v = d)
theorem bipRightDegFinset_def {U V : Type*} [Fintype U] [Fintype V]
    (G : BipartiteGraph U V) (d : ℕ) :
    bipRightDegFinset G d = Finset.univ.filter (fun v ↦ bipRightDeg G v = d) := by rfl
@[simp, grind =] theorem mem_bipRightDegFinset_iff {U V : Type*}
    [Fintype U] [Fintype V] {G : BipartiteGraph U V} {d : ℕ} {v : V} :
    v ∈ bipRightDegFinset G d ↔ bipRightDeg G v = d := by simp [bipRightDegFinset]

@[simp] theorem bipRightDeg_comap {U V U' V' : Type*} [Fintype U] [Fintype U']
    (eU : U' ≃ U) (eV : V' ≃ V) (G : BipartiteGraph U V) (v' : V') :
    bipRightDeg (G.comap (⇑eU) (⇑eV)) v' = bipRightDeg G (eV v') :=
  Finset.card_bij (fun u' _ ↦ eU u') (fun _ h ↦ by simpa using h) (fun _ _ _ _ h ↦ eU.injective h)
    fun u h ↦ ⟨eU.symm u, by simpa using h, eU.apply_symm_apply u⟩

/-- `HasMaxRightDegLE` is invariant under vertex relabelings of `G`. -/
theorem hasMaxRightDegLE_comap_iff {U V U' V' : Type*}
    [Fintype U] [Fintype U'] (eU : U' ≃ U) (eV : V' ≃ V) (G : BipartiteGraph U V) (d : ℕ) :
    HasMaxRightDegLE d (G.comap (⇑eU) (⇑eV)) ↔ HasMaxRightDegLE d G := by
  simp only [hasMaxRightDegLE_iff, bipRightDeg_comap]
  exact eV.forall_congr fun _ ↦ Iff.rfl

@[simp] theorem card_bipRightDegFinset_comap {U V U' V' : Type*}
    [Fintype U] [Fintype V] [Fintype U'] [Fintype V']
    (eU : U' ≃ U) (eV : V' ≃ V) (G : BipartiteGraph U V) (d : ℕ) :
    (bipRightDegFinset (G.comap (⇑eU) (⇑eV)) d).card = (bipRightDegFinset G d).card :=
  Finset.card_bij (fun v' _ ↦ eV v') (fun _ h ↦ by simpa using h) (fun _ _ _ _ h ↦ eV.injective h)
    fun v h ↦ ⟨eV.symm v, by simpa using h, eV.apply_symm_apply v⟩

/-- Bipartite Cayley graph $BC(f)$ as a `BipartiteGraph`. -/
def bipartiteCayleyBip {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) :
    BipartiteGraph (Fin n → ZMod 2) (Fin n → ZMod 2) :=
  BipartiteGraph.ofAdj (fun u v ↦ f (u + v) = -1)
theorem bipartiteCayleyBip_def {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) :
    bipartiteCayleyBip f = BipartiteGraph.ofAdj (fun u v ↦ f (u + v) = -1) := by rfl
@[simp, grind =] theorem bipartiteCayleyBip_adj {n : ℕ} (f : (Fin n → ZMod 2) → ℝ)
    (u v : Fin n → ZMod 2) : (bipartiteCayleyBip f).Adj u v ↔ f (u + v) = -1 := by
  rw [bipartiteCayleyBip, BipartiteGraph.ofAdj_adj]

/-- `bipartiteCayleyBip f` converts to `bipartiteCayleyGraph f`. -/
theorem bipartiteCayleyBip_toSimpleGraph {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) :
    (bipartiteCayleyBip f).toSimpleGraph = bipartiteCayleyGraph f := by
  ext a b; cases a <;> cases b <;> simp

/-- Injective bipartite graph homomorphism $(\psi, \varphi)$ from `H` to `G`. -/
def IsBipartiteHom {U V A B : Type*} (H : BipartiteGraph U V) (G : BipartiteGraph A B)
    (ψ : U ↪ A) (φ : V ↪ B) : Prop := ∀ u v, H.Adj u v → G.Adj (ψ u) (φ v)
theorem isBipartiteHom_def {U V A B : Type*} (H : BipartiteGraph U V) (G : BipartiteGraph A B)
    (ψ : U ↪ A) (φ : V ↪ B) :
    IsBipartiteHom H G ψ φ = ∀ u v, H.Adj u v → G.Adj (ψ u) (φ v) := by rfl
@[simp, grind =] theorem isBipartiteHom_iff {U V A B : Type*} {H : BipartiteGraph U V}
    {G : BipartiteGraph A B} {ψ : U ↪ A} {φ : V ↪ B} :
    IsBipartiteHom H G ψ φ ↔ ∀ u v, H.Adj u v → G.Adj (ψ u) (φ v) := by exact Iff.rfl

/-- Normalized density $\mathrm{bhom}(H, G)$ of injective bipartite graph homomorphisms. -/
noncomputable def bhom {U V A B : Type*} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    (H : BipartiteGraph U V) (G : BipartiteGraph A B) : ℝ := by
  classical exact 𝔼 ψ : U ↪ A, 𝔼 φ : V ↪ B, if IsBipartiteHom H G ψ φ then (1 : ℝ) else 0
theorem bhom_def {U V A B : Type*} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
    (H : BipartiteGraph U V) (G : BipartiteGraph A B) : bhom H G = (by classical
      exact 𝔼 ψ : U ↪ A, 𝔼 φ : V ↪ B, if IsBipartiteHom H G ψ φ then (1 : ℝ) else 0) := by rfl

/-- Normalized density $\mathrm{bhom}_\psi(H, G)$ extending a fixed left injection `ψ`. -/
noncomputable def bhomFixedLeft {U V A B : Type*} [Fintype V] [Fintype B]
    (H : BipartiteGraph U V) (G : BipartiteGraph A B) (ψ : U ↪ A) : ℝ := by
  classical exact 𝔼 φ : V ↪ B, if IsBipartiteHom H G ψ φ then (1 : ℝ) else 0
theorem bhomFixedLeft_def {U V A B : Type*} [Fintype V] [Fintype B]
    (H : BipartiteGraph U V) (G : BipartiteGraph A B) (ψ : U ↪ A) : bhomFixedLeft H G ψ =
      (by classical exact 𝔼 φ : V ↪ B, if IsBipartiteHom H G ψ φ then (1 : ℝ) else 0) := by rfl

/-- Normalized density over all right maps `φ : V → B` extending a fixed left injection `ψ`. -/
noncomputable def homFixedLeft {U V A B : Type*} [Fintype V] [Fintype B]
    (H : BipartiteGraph U V) (G : BipartiteGraph A B) (ψ : U ↪ A) : ℝ := by
  classical exact 𝔼 φ : V → B, if (∀ u v, H.Adj u v → G.Adj (ψ u) (φ v)) then (1 : ℝ) else 0
theorem homFixedLeft_def {U V A B : Type*} [Fintype V] [Fintype B]
    (H : BipartiteGraph U V) (G : BipartiteGraph A B) (ψ : U ↪ A) : homFixedLeft H G ψ = (by
      classical
      exact 𝔼 φ : V → B, if (∀ u v, H.Adj u v → G.Adj (ψ u) (φ v)) then (1 : ℝ) else 0) := by rfl

private lemma comap_left_adj_iff {U V U' V' A B : Type*} (eU : U' ≃ U) (eV : V' ≃ V)
    (H : BipartiteGraph U V) (G : BipartiteGraph A B) (ψ : U ↪ A) (f : V → B) :
    (∀ u' v', (H.comap (⇑eU) (⇑eV)).Adj u' v' →
        G.Adj ((eU.toEmbedding.trans ψ) u') (f (eV v'))) ↔
      ∀ u v, H.Adj u v → G.Adj (ψ u) (f v) :=
  ⟨fun h u v huv ↦ by simpa using h (eU.symm u) (eV.symm v) (by simpa using huv),
   fun h u' v' huv ↦ by simpa using h (eU u') (eV v') huv⟩

/-- Invariance of `bhomFixedLeft` under vertex relabelings of `H`. -/
theorem bhomFixedLeft_comap_left {U V U' V' A B : Type*} [Fintype V] [Fintype V'] [Fintype B]
    (eU : U' ≃ U) (eV : V' ≃ V) (H : BipartiteGraph U V) (G : BipartiteGraph A B) (ψ : U ↪ A) :
    bhomFixedLeft (H.comap (⇑eU) (⇑eV)) G (eU.toEmbedding.trans ψ) = bhomFixedLeft H G ψ := by
  classical
  rw [bhomFixedLeft_def, bhomFixedLeft_def]
  refine Fintype.expect_equiv (Equiv.embeddingCongr eV (Equiv.refl B)) _ _ fun φ' ↦
    if_ctx_congr ?_ (fun _ ↦ rfl) (fun _ ↦ rfl)
  simpa [Equiv.embeddingCongr_apply] using comap_left_adj_iff eU eV H G ψ (fun v ↦ φ' (eV.symm v))

/-- Invariance of `homFixedLeft` under vertex relabelings of `H`. -/
theorem homFixedLeft_comap_left {U V U' V' A B : Type*} [Fintype V] [Fintype V'] [Fintype B]
    (eU : U' ≃ U) (eV : V' ≃ V) (H : BipartiteGraph U V) (G : BipartiteGraph A B) (ψ : U ↪ A) :
    homFixedLeft (H.comap (⇑eU) (⇑eV)) G (eU.toEmbedding.trans ψ) = homFixedLeft H G ψ := by
  classical
  rw [homFixedLeft_def, homFixedLeft_def]
  refine Fintype.expect_equiv (Equiv.arrowCongr eV (Equiv.refl B)) _ _ fun φ' ↦
    if_ctx_congr ?_ (fun _ ↦ rfl) (fun _ ↦ rfl)
  simpa [Equiv.arrowCongr_apply] using comap_left_adj_iff eU eV H G ψ (fun v ↦ φ' (eV.symm v))

/-- Edge-colored multigraph on vertex set `V` with color set `K`. -/
@[ext] structure ColoredMultigraph (V K : Type*) where
  /-- Colored edge relation `(u, v, c) ∈ E(M)`. -/
  hasEdge : V → V → K → Prop
  /-- Symmetry of colored edges in the two endpoints. -/
  hasEdge_symm : ∀ ⦃u v c⦄, hasEdge u v c → hasEdge v u c

/-- Colored edge membership on unordered pairs `e : Sym2 V`. -/
def ColoredMultigraph.evalSym2 {V K : Type*} (M : ColoredMultigraph V K) (e : Sym2 V)
    (c : K) : Prop := Sym2.lift ⟨fun u v ↦ M.hasEdge u v c,
    fun _ _ ↦ propext ⟨fun h ↦ M.hasEdge_symm h, fun h ↦ M.hasEdge_symm h⟩⟩ e
@[simp, grind =] theorem ColoredMultigraph.evalSym2_mk {V K : Type*} (M : ColoredMultigraph V K)
    (u v : V) (c : K) : M.evalSym2 s(u, v) c ↔ M.hasEdge u v c := by exact Iff.rfl

/-- Rainbow Hamming colored multigraph $RHG(k, f)$ on `TauCeti.hammingBall 0 k`. -/
def rainbowHammingGraph {n : ℕ} (k : ℕ) (f : (Fin n → ZMod 2) → ℝ) :
    ColoredMultigraph ↥(TauCeti.hammingBall (0 : Fin n → ZMod 2) k) (Fin n → ZMod 2) where
  hasEdge u v c := f (u.1 + c) = f (v.1 + c)
  hasEdge_symm _ _ _ h := h.symm
@[simp, grind =] theorem rainbowHammingGraph_hasEdge {n : ℕ} (k : ℕ) (f : (Fin n → ZMod 2) → ℝ)
    (u v : ↥(TauCeti.hammingBall (0 : Fin n → ZMod 2) k)) (c : Fin n → ZMod 2) :
    (rainbowHammingGraph k f).hasEdge u v c ↔ f (u.1 + c) = f (v.1 + c) := by exact Iff.rfl

/-- Rainbow embedding of a simple graph `G` into a colored multigraph `M`. -/
def IsRainbowEmbedding {W V K : Type*} (G : SimpleGraph W) (M : ColoredMultigraph V K)
    (φ : W ↪ V) (χ : ↥G.edgeSet ↪ K) : Prop :=
  ∀ e : ↥G.edgeSet, M.evalSym2 (Sym2.map φ e.1) (χ e)
theorem isRainbowEmbedding_def {W V K : Type*} (G : SimpleGraph W) (M : ColoredMultigraph V K)
    (φ : W ↪ V) (χ : ↥G.edgeSet ↪ K) :
    IsRainbowEmbedding G M φ χ = ∀ e : ↥G.edgeSet, M.evalSym2 (Sym2.map φ e.1) (χ e) := by rfl
@[simp, grind =] theorem isRainbowEmbedding_iff {W V K : Type*} {G : SimpleGraph W}
    {M : ColoredMultigraph V K} {φ : W ↪ V} {χ : ↥G.edgeSet ↪ K} :
    IsRainbowEmbedding G M φ χ ↔ ∀ e : ↥G.edgeSet, M.evalSym2 (Sym2.map φ e.1) (χ e) :=
  by exact Iff.rfl

/-- Endpoint-pair characterization of `IsRainbowEmbedding`. -/
theorem isRainbowEmbedding_iff_forall_adj {W V K : Type*} (G : SimpleGraph W)
    (M : ColoredMultigraph V K) (φ : W ↪ V) (χ : ↥G.edgeSet ↪ K) : IsRainbowEmbedding G M φ χ ↔
      ∀ (u v : W) (h : G.Adj u v), M.hasEdge (φ u) (φ v) (χ ⟨s(u, v), G.mem_edgeSet.mpr h⟩) := by
  rw [isRainbowEmbedding_iff]
  refine ⟨fun h u v huv ↦ by simpa using h ⟨s(u, v), G.mem_edgeSet.mpr huv⟩, fun h ⟨e, he⟩ ↦ ?_⟩
  induction e using Sym2.ind with | _ u v => exact h u v (G.mem_edgeSet.mp he)

/-- Normalized count $\mathrm{emb}(G, M)$ of rainbow embeddings of `G` into `M`. -/
noncomputable def rainbowEmb {W V K : Type*} [Fintype W] [Fintype V] [Fintype K]
    (G : SimpleGraph W) (M : ColoredMultigraph V K) : ℝ := by
  classical
  exact 𝔼 φ : W ↪ V, 𝔼 χ : ↥G.edgeSet ↪ K, if IsRainbowEmbedding G M φ χ then (1 : ℝ) else 0
theorem rainbowEmb_def {W V K : Type*} [Fintype W] [Fintype V] [Fintype K]
    (G : SimpleGraph W) (M : ColoredMultigraph V K) : rainbowEmb G M = (by classical
      exact 𝔼 φ : W ↪ V, 𝔼 χ : ↥G.edgeSet ↪ K,
        if IsRainbowEmbedding G M φ χ then (1 : ℝ) else 0) := by rfl

/-- Normalized count $\mathrm{emb}_\varphi(G, M)$ of injective rainbow colorings for fixed `φ`. -/
noncomputable def rainbowEmbFixedVert {W V K : Type*} [Fintype W] [Fintype K]
    (G : SimpleGraph W) (M : ColoredMultigraph V K) (φ : W ↪ V) : ℝ := by
  classical exact 𝔼 χ : ↥G.edgeSet ↪ K, if IsRainbowEmbedding G M φ χ then (1 : ℝ) else 0
theorem rainbowEmbFixedVert_def {W V K : Type*} [Fintype W] [Fintype K]
    (G : SimpleGraph W) (M : ColoredMultigraph V K) (φ : W ↪ V) :
    rainbowEmbFixedVert G M φ = (by classical
      exact 𝔼 χ : ↥G.edgeSet ↪ K, if IsRainbowEmbedding G M φ χ then (1 : ℝ) else 0) := by rfl

/-- Normalized count of all edge-colorings `χ : ↥G.edgeSet → K` compatible with `M` along `φ`. -/
noncomputable def homRainbowEmbFixedVert {W V K : Type*} [Fintype W] [Fintype K]
    (G : SimpleGraph W) (M : ColoredMultigraph V K) (φ : W ↪ V) : ℝ := by
  classical exact 𝔼 χ : ↥G.edgeSet → K,
    if (∀ e : ↥G.edgeSet, M.evalSym2 (Sym2.map φ e.1) (χ e)) then (1 : ℝ) else 0
theorem homRainbowEmbFixedVert_def {W V K : Type*} [Fintype W] [Fintype K]
    (G : SimpleGraph W) (M : ColoredMultigraph V K) (φ : W ↪ V) :
    homRainbowEmbFixedVert G M φ = (by classical exact 𝔼 χ : ↥G.edgeSet → K,
        if (∀ e : ↥G.edgeSet, M.evalSym2 (Sym2.map φ e.1) (χ e)) then (1 : ℝ) else 0) := by rfl

/-- Two-bit Boolean function $h(z) = (-1)^{1 - z_0 z_1}$ on `Fin 2 → ZMod 2`. -/
def nandBoolTwo : (Fin 2 → ZMod 2) → ℝ := fun z ↦ (-1 : ℝ) ^ (1 - (z 0 * z 1).val)
theorem nandBoolTwo_def :
    nandBoolTwo = fun z : Fin 2 → ZMod 2 ↦ (-1 : ℝ) ^ (1 - (z 0 * z 1).val) := by rfl
@[simp, grind =] theorem nandBoolTwo_apply (z : Fin 2 → ZMod 2) :
    nandBoolTwo z = (-1 : ℝ) ^ (1 - (z 0 * z 1).val) := by rfl

/-- `nandBoolTwo` is `{1, -1}`-valued. -/
theorem isBoolPM_nandBoolTwo : IsBoolPM nandBoolTwo := isBoolPM_iff.mpr fun z ↦ by
  rw [nandBoolTwo_apply]; rcases zmod2_eq_zero_or_one (z 0 * z 1) with h | h <;> simp [h]

/-- Exact zero-frequency Walsh–Fourier coefficient of `nandBoolTwo`. -/
theorem fourierCoeff_nandBoolTwo_zero : fourierCoeff nandBoolTwo 0 = -1 / 2 := by
  rw [fourierCoeff_zero_right, Fintype.expect_eq_sum_div_card]
  let e : (ZMod 2 × ZMod 2) ≃ (Fin 2 → ZMod 2) :=
    ⟨fun p i ↦ if i = 0 then p.1 else p.2, fun x ↦ (x 0, x 1), fun ⟨_, _⟩ ↦ rfl,
      fun x ↦ by ext i; fin_cases i <;> rfl⟩
  have h01 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [← e.sum_comp nandBoolTwo, Fintype.sum_prod_type]
  simp [h01, e, nandBoolTwo_apply, ZMod.card]; norm_num

/-- `|fourierCoeff nandBoolTwo 0| = 1 / 2`. -/
theorem abs_fourierCoeff_nandBoolTwo_zero : |fourierCoeff nandBoolTwo 0| = 1 / 2 := by
  rw [fourierCoeff_nandBoolTwo_zero]; norm_num

/-- Complete bipartite star graph $K_{1,2}$ on `Fin 3` with center `0` and leaves `1, 2`. -/
def starOneTwoGraph : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩

/-- Vertex injection sending `0 ↦ 00`, `1 ↦ 01`, `2 ↦ 10` in `TauCeti.hammingBall 0 1`. -/
def starOneTwoEmb : Fin 3 ↪ ↥(TauCeti.hammingBall (0 : Fin 2 → ZMod 2) 1) where
  toFun
    | ⟨0, _⟩ => ⟨0, TauCeti.self_mem_hammingBall 0 1⟩
    | ⟨1, _⟩ => ⟨![0, 1], by rw [mem_hammingBall_zero_iff, hammingNorm]; decide⟩
    | ⟨2, _⟩ => ⟨![1, 0], by rw [mem_hammingBall_zero_iff, hammingNorm]; decide⟩
  inj' a b h := by
    have h0 := congrArg (fun x ↦ x.1 0) h; have h1 := congrArg (fun x ↦ x.1 1) h
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; simp at h0 h1)

/-- Verification of the colored edges on `{00, 01}` and `{00, 10}` in
`rainbowHammingGraph 1 nandBoolTwo`. -/
theorem rainbowHammingGraph_nandBoolTwo_edges (c : Fin 2 → ZMod 2) :
    ((rainbowHammingGraph 1 nandBoolTwo).hasEdge (starOneTwoEmb 0) (starOneTwoEmb 1) c ↔
      c 0 = 0) ∧
    ((rainbowHammingGraph 1 nandBoolTwo).hasEdge (starOneTwoEmb 0) (starOneTwoEmb 2) c ↔
      c 1 = 0) := by
  have h0 : (starOneTwoEmb 0 : Fin 2 → ZMod 2) = 0 := rfl
  have h1 : (starOneTwoEmb 1 : Fin 2 → ZMod 2) = ![0, 1] := rfl
  have h2 : (starOneTwoEmb 2 : Fin 2 → ZMod 2) = ![1, 0] := rfl
  rw [rainbowHammingGraph_hasEdge, rainbowHammingGraph_hasEdge, h0, h1, h2]
  simp only [zero_add, nandBoolTwo_apply, Pi.add_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rcases zmod2_eq_zero_or_one (c 0) with hc0 | hc0 <;>
    rcases zmod2_eq_zero_or_one (c 1) with hc1 | hc1 <;>
    (rw [hc0, hc1]; simp only [zmod2_one_add_one, add_zero, mul_zero, mul_one, ZMod.val_zero,
      zmod2_val_one]; norm_num)

private def starOneTwoEdgeEquiv : Bool ≃ ↥starOneTwoGraph.edgeSet where
  toFun b :=
    if b then ⟨s(0, 2), by simp [starOneTwoGraph]⟩ else ⟨s(0, 1), by simp [starOneTwoGraph]⟩
  invFun e := decide (e.1 = s(0, 2))
  left_inv b := by cases b <;> decide
  right_inv := by
    rintro ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      fin_cases u <;> fin_cases v <;> simp [starOneTwoGraph] at he ⊢

private def fin4EquivBitVec2 : Fin 4 ≃ (Fin 2 → ZMod 2) where
  toFun k i := if i = 0 then (k.val / 2 : ℕ) else (k.val % 2 : ℕ)
  invFun z := ⟨2 * (z 0).val + (z 1).val, by
    have h0 := (z 0).val_lt; have h1 := (z 1).val_lt; omega⟩
  left_inv k := by fin_cases k <;> decide
  right_inv z := by
    ext i; rcases zmod2_eq_zero_or_one (z 0) with h0 | h0 <;>
      rcases zmod2_eq_zero_or_one (z 1) with h1 | h1 <;> fin_cases i <;> simp [h0, h1]

private lemma fin4EquivBitVec2_val (k : Fin 4) :
    fin4EquivBitVec2 k = ![((k.val / 2 : ℕ) : ZMod 2), ((k.val % 2 : ℕ) : ZMod 2)] := by
  ext i; fin_cases i <;> rfl

/-- Exact evaluation on $K_{1,2}$: `3` of the `12` injective edge-colorings in
`rainbowHammingGraph 1 nandBoolTwo` under `starOneTwoEmb` are rainbow embeddings (`1 / 4`). -/
theorem rainbowEmbFixedVert_starOneTwo_nandBoolTwo :
    rainbowEmbFixedVert starOneTwoGraph (rainbowHammingGraph 1 nandBoolTwo) starOneTwoEmb =
      1 / 4 := by
  classical
  rw [rainbowEmbFixedVert_def]
  let E := Equiv.embeddingCongr starOneTwoEdgeEquiv fin4EquivBitVec2
  rw [← Fintype.expect_equiv E (fun χ₀ : Bool ↪ Fin 4 ↦
      if IsRainbowEmbedding starOneTwoGraph (rainbowHammingGraph 1 nandBoolTwo)
        starOneTwoEmb (E χ₀) then (1 : ℝ) else 0) _ (fun _ ↦ rfl),
    Fintype.expect_eq_sum_div_card]
  have hcard : Fintype.card (Bool ↪ Fin 4) = 12 := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_bool]; rfl
  let validPair : Fin 4 → Fin 4 → Bool := fun a b ↦ (a == 0 || a == 1) && (b == 0 || b == 2)
  have hiff : ∀ χ₀ : Bool ↪ Fin 4,
      IsRainbowEmbedding starOneTwoGraph (rainbowHammingGraph 1 nandBoolTwo)
        starOneTwoEmb (E χ₀) ↔ validPair (χ₀ false) (χ₀ true) = true := by
    intro χ₀
    rw [isRainbowEmbedding_iff, ← starOneTwoEdgeEquiv.forall_congr_right, Bool.forall_bool]
    have h0 : (rainbowHammingGraph 1 nandBoolTwo).evalSym2
        (Sym2.map starOneTwoEmb (starOneTwoEdgeEquiv false).1)
        (E χ₀ (starOneTwoEdgeEquiv false)) ↔ (χ₀ false == 0 || χ₀ false == 1) = true := by
      have heq : E χ₀ (starOneTwoEdgeEquiv false) = fin4EquivBitVec2 (χ₀ false) := by simp [E]
      change (rainbowHammingGraph 1 nandBoolTwo).hasEdge (starOneTwoEmb 0) (starOneTwoEmb 1)
        (E χ₀ (starOneTwoEdgeEquiv false)) ↔ _
      rw [heq, (rainbowHammingGraph_nandBoolTwo_edges _).1]
      generalize χ₀ false = k
      fin_cases k <;> (simp only [fin4EquivBitVec2_val]; decide)
    have h1 : (rainbowHammingGraph 1 nandBoolTwo).evalSym2
        (Sym2.map starOneTwoEmb (starOneTwoEdgeEquiv true).1)
        (E χ₀ (starOneTwoEdgeEquiv true)) ↔ (χ₀ true == 0 || χ₀ true == 2) = true := by
      have heq : E χ₀ (starOneTwoEdgeEquiv true) = fin4EquivBitVec2 (χ₀ true) := by simp [E]
      change (rainbowHammingGraph 1 nandBoolTwo).hasEdge (starOneTwoEmb 0) (starOneTwoEmb 2)
        (E χ₀ (starOneTwoEdgeEquiv true)) ↔ _
      rw [heq, (rainbowHammingGraph_nandBoolTwo_edges _).2]
      generalize χ₀ true = k
      fin_cases k <;> (simp only [fin4EquivBitVec2_val]; decide)
    rw [h0, h1]; simp [validPair]
  simp_rw [hiff]
  let pairEmb : (Bool ↪ Fin 4) ↪ Fin 4 × Fin 4 := ⟨fun χ₀ ↦ (χ₀ false, χ₀ true), fun χ₁ χ₂ h ↦
      DFunLike.ext χ₁ χ₂ fun b ↦ by cases b <;> [exact (Prod.mk.inj h).1; exact (Prod.mk.inj h).2]⟩
  have himg : Finset.image pairEmb
      (Finset.univ.filter (fun χ₀ : Bool ↪ Fin 4 ↦ validPair (χ₀ false) (χ₀ true) = true)) =
      Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ p.1 ≠ p.2 ∧ validPair p.1 p.2 = true) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, pairEmb]
    refine ⟨?_, fun ⟨hne, hv⟩ ↦ ⟨⟨fun x ↦ if x then b else a, fun x y hxy ↦ ?_⟩, hv, rfl⟩⟩
    · rintro ⟨χ₀, hv, hpair⟩; cases (Prod.mk.inj hpair).1; cases (Prod.mk.inj hpair).2
      exact ⟨fun h ↦ Bool.false_ne_true (χ₀.injective h), hv⟩
    · cases x <;> cases y <;> simp_all [Ne.symm hne]
  have hcnt : (Finset.univ.filter (fun χ₀ : Bool ↪ Fin 4 ↦
      validPair (χ₀ false) (χ₀ true) = true)).card = 3 := by
    rw [← Finset.card_image_of_injective _ pairEmb.injective, himg]; decide
  rw [Finset.sum_boole, hcnt, hcard]; norm_num

end Papers.arxiv_2209_03573
