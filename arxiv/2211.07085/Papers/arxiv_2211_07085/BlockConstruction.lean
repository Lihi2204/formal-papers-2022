module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsiao-Wen Yu, Cheng-En Lee, Ruhui Zhang,
   Cheng-Shang Chang, Duan-Shin Lee, "Degree-degree Correlated Low-density Parity-check Codes
   Over a Binary Erasure Channel", arXiv:2211.07085 (v1), https://arxiv.org/abs/2211.07085.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2211_07085.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block Stub-Matching Construction for Correlated LDPC Ensembles (`arXiv:2211.07085v1`)

Finite combinatorial block stub-matching Tanner graphs, exact uniform-average derivation of joint
and conditional edge-endpoint degree laws, and ensemble-level block-correlated LDPC ensembles for
Hsiao-Wen Yu, Cheng-En Lee, Ruhui Zhang, Cheng-Shang Chang, and Duan-Shin Lee, *Degree-degree
Correlated Low-density Parity-check Codes Over a Binary Erasure Channel* (`arXiv:2211.07085v1`),
formalized under standard Lean axioms.

## Source correspondence

Anchored to `arXiv2023.tex` (`arXiv:2211.07085v1`):
- Section II-A, `\label{eq:joint}`: `BlockStubPartition`,
  `BlockStubPartition.expectedEdgeDegFreq_of_not_mem`,
  `BlockStubPartition.expectedEdgeDegFreq_of_mem`, `BlockLDPCEnsemble`.
- Section IV-A, lines 1291–1296:
  `BlockLDPCEnsemble.toBivariateEdgeEnsemble_zero`,
  `BlockLDPCEnsemble.jointProb_eq_zero_of_corrParam_one`.
-/

public section
namespace Papers.arxiv_2211_07085
open scoped BigOperators
open Finset ProbabilityTheory.ConfigurationModel

/-! ### 1. Finite Combinatorial Block Stub-Matching Model and Expectation Derivation -/

private lemma avg_perm_apply {α : Type*} [Fintype α] [DecidableEq α] (hα : 0 < Fintype.card α)
    (u : α) (f : α → ℝ) : (∑ τ : Equiv.Perm α, f (τ u)) / (Fintype.card (Equiv.Perm α) : ℝ) =
      (∑ v : α, f v) / (Fintype.card α : ℝ) := by
  have hswap : ∀ w : α, ∑ τ : Equiv.Perm α, f (τ w) = ∑ τ : Equiv.Perm α, f (τ u) := fun w ↦
    (Equiv.sum_comp (Equiv.mulRight (Equiv.swap u w)) fun τ ↦ f (τ w)).symm.trans <|
      Finset.sum_congr rfl fun τ _ ↦ by simp [Equiv.Perm.mul_apply]
  have lhs_eq : ∑ w : α, ∑ τ : Equiv.Perm α, f (τ w) =
      (Fintype.card α : ℝ) * ∑ τ : Equiv.Perm α, f (τ u) := by simp [hswap]
  have rhs_eq : ∑ w : α, ∑ τ : Equiv.Perm α, f (τ w) =
      (Fintype.card (Equiv.Perm α) : ℝ) * ∑ v : α, f v := by
    rw [Finset.sum_comm]; simp [Equiv.sum_comp]
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') (Nat.cast_ne_zero.mpr hα.ne')]
  linarith

private lemma avg_pi_eval {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β]
    (i : ι) (g : β → ℝ) : (∑ φ : ι → β, g (φ i)) / (Fintype.card (ι → β) : ℝ) =
      (∑ x : β, g x) / (Fintype.card β : ℝ) := by
  let e := Equiv.piSplitAt i (fun _ : ι ↦ β)
  have hsum : ∑ φ : ι → β, g (φ i) =
      (∑ x : β, g x) * (Fintype.card ({j : ι // j ≠ i} → β) : ℝ) := by
    rw [← Equiv.sum_comp e.symm (fun φ : ι → β ↦ g (φ i))]
    simp_rw [show ∀ p, g (e.symm p i) = g p.1 from fun p ↦
      congrArg g (congrArg Prod.fst (e.apply_symm_apply p)),
      Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, mul_comm]
  have hcard : (Fintype.card (ι → β) : ℝ) =
      (Fintype.card β : ℝ) * (Fintype.card ({j : ι // j ≠ i} → β) : ℝ) := by
    exact_mod_cast (Fintype.card_congr e).trans (Fintype.card_prod _ _)
  rw [hsum, hcard, mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]

private lemma avg_prod {α β : Type*} [Fintype α] [Fintype β] (F : α → β → ℝ) :
    (∑ p : α × β, F p.1 p.2) / (Fintype.card (α × β) : ℝ) =
      (∑ a : α, (∑ b : β, F a b) / (Fintype.card β : ℝ)) / (Fintype.card α : ℝ) := by
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div, mul_comm]

private lemma avg_snd {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] (f : β → ℝ) :
    (∑ p : α × β, f p.2) / (Fintype.card (α × β) : ℝ) = (∑ b : β, f b) / (Fintype.card β : ℝ) := by
  rw [avg_prod (F := fun _ b ↦ f b), ← Finset.sum_div]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [div_right_comm, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Fintype.card_pos (α := α)).ne')]

/-- Finite block-partitioned stub configuration with `n` variable nodes, `m` check nodes, and `b`
blocks on each side of `m₁ + m₂` stubs each, with pairwise-disjoint block degree sets. -/
structure BlockStubPartition (n m b m₁ m₂ : ℕ) where
  /-- Degree of each variable node `v : Fin n`. -/
  varDeg : Fin n → ℕ
  /-- Degree of each check node `c : Fin m`. -/
  checkDeg : Fin m → ℕ
  /-- Partition of variable-node stubs into `b` blocks of size `m₁ + m₂`. -/
  varBlockEquiv : Stub varDeg ≃ Fin b × Fin (m₁ + m₂)
  /-- Partition of check-node stubs into `b` blocks of size `m₁ + m₂`. -/
  checkBlockEquiv : Stub checkDeg ≃ Fin b × Fin (m₁ + m₂)
  /-- Variable-node degree set $S_X(i)$ of variable block `i : Fin b`. -/
  varBlockDegs : Fin b → Finset ℕ
  /-- Check-node degree set $S_Y(j)$ of check block `j : Fin b`. -/
  checkBlockDegs : Fin b → Finset ℕ
  /-- Every stub in variable block `i` has variable-endpoint degree in `varBlockDegs i`. -/
  varDeg_mem_block : ∀ s : Stub varDeg, varDeg s.1 ∈ varBlockDegs (varBlockEquiv s).1
  /-- Every stub in check block `j` has check-endpoint degree in `checkBlockDegs j`. -/
  checkDeg_mem_block : ∀ t : Stub checkDeg, checkDeg t.1 ∈ checkBlockDegs (checkBlockEquiv t).1
  /-- Distinct variable blocks have disjoint degree sets. -/
  pairwiseDisjoint_varBlockDegs : Set.PairwiseDisjoint (Set.univ : Set (Fin b)) varBlockDegs
  /-- Distinct check blocks have disjoint degree sets. -/
  pairwiseDisjoint_checkBlockDegs : Set.PairwiseDisjoint (Set.univ : Set (Fin b)) checkBlockDegs

/-- Space of random choices `(τX, τY, σ₁, σ₂)` in the finite block stub-matching model. -/
abbrev BlockStubRealization (b m₁ m₂ : ℕ) :=
  (Fin b → Equiv.Perm (Fin (m₁ + m₂))) × (Fin b → Equiv.Perm (Fin (m₁ + m₂))) ×
    (Fin b → Equiv.Perm (Fin m₁)) × Equiv.Perm (Fin b × Fin m₂)

private def blockClassifyFun {b m₁ m₂ : ℕ} (τ : Fin b → Equiv.Perm (Fin (m₁ + m₂)))
    (p : Fin b × Fin (m₁ + m₂)) : (Fin b × Fin m₁) ⊕ (Fin b × Fin m₂) :=
  match finSumFinEquiv.symm (τ p.1 p.2) with
  | Sum.inl r => Sum.inl (p.1, r) | Sum.inr r => Sum.inr (p.1, r)

private def blockClassifyState {b m₁ m₂ : ℕ}
    (w : (Fin b × Fin m₁) ⊕ (Fin b × Fin m₂)) : Fin b × Fin (m₁ + m₂) :=
  match w with
  | Sum.inl (j, r) => (j, finSumFinEquiv (Sum.inl r))
  | Sum.inr (j, r) => (j, finSumFinEquiv (Sum.inr r))

private def blockClassifyEquiv {b m₁ m₂ : ℕ} (τ : Fin b → Equiv.Perm (Fin (m₁ + m₂))) :
    Fin b × Fin (m₁ + m₂) ≃ (Fin b × Fin m₁) ⊕ (Fin b × Fin m₂) where
  toFun := blockClassifyFun τ
  invFun w := ((blockClassifyState w).1, (τ (blockClassifyState w).1).symm (blockClassifyState w).2)
  left_inv := fun ⟨i, u⟩ ↦ by
    dsimp only [blockClassifyFun, blockClassifyState]
    rcases h : finSumFinEquiv.symm (τ i u) with r | r <;>
      { have h' := Equiv.apply_symm_apply finSumFinEquiv (τ i u); rw [h] at h'; simp [h'] }
  right_inv := fun w ↦ by
    rcases w with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [blockClassifyFun, blockClassifyState]

private def blockTypeMatchEquiv {b m₁ m₂ : ℕ} (π : Equiv.Perm (Fin b))
    (σ₁ : Fin b → Equiv.Perm (Fin m₁)) (σ₂ : Equiv.Perm (Fin b × Fin m₂)) :
    (Fin b × Fin m₁) ⊕ (Fin b × Fin m₂) ≃ (Fin b × Fin m₁) ⊕ (Fin b × Fin m₂) :=
  Equiv.sumCongr
    { toFun := fun ⟨i, r⟩ ↦ (π i, σ₁ i r)
      invFun := fun ⟨j, r'⟩ ↦ (π.symm j, (σ₁ (π.symm j)).symm r')
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp } σ₂

namespace BlockStubPartition
variable {n m b m₁ m₂ : ℕ}
local notation "BPerm" => Fin b → Equiv.Perm (Fin (m₁ + m₂))
local notation "MPerm" => (Fin b → Equiv.Perm (Fin m₁)) × Equiv.Perm (Fin b × Fin m₂)

private def blockMatching (P : BlockStubPartition n m b m₁ m₂) (π : Equiv.Perm (Fin b))
    (ω : BlockStubRealization b m₁ m₂) : Stub P.varDeg ≃ Stub P.checkDeg :=
  P.varBlockEquiv.trans <| (blockClassifyEquiv ω.1).trans <|
    (blockTypeMatchEquiv π ω.2.2.1 ω.2.2.2).trans <|
      (blockClassifyEquiv ω.2.1).symm.trans P.checkBlockEquiv.symm

/-- Finite `TannerBipartiteGraph` generated by `P`, block permutation `π`, and realization `ω`. -/
def toTannerGraph (P : BlockStubPartition n m b m₁ m₂) (π : Equiv.Perm (Fin b))
    (ω : BlockStubRealization b m₁ m₂) : TannerBipartiteGraph n m :=
  ⟨P.varDeg, P.checkDeg, P.blockMatching π ω⟩

/-- Variable-node degree function of `P.toTannerGraph π ω`. -/
@[simp, grind =] theorem varDeg_toTannerGraph (P : BlockStubPartition n m b m₁ m₂)
    (π : Equiv.Perm (Fin b)) (ω : BlockStubRealization b m₁ m₂) :
    (P.toTannerGraph π ω).varDeg = P.varDeg := by rfl

/-- Check-node degree function of `P.toTannerGraph π ω`. -/
@[simp, grind =] theorem checkDeg_toTannerGraph (P : BlockStubPartition n m b m₁ m₂)
    (π : Equiv.Perm (Fin b)) (ω : BlockStubRealization b m₁ m₂) :
    (P.toTannerGraph π ω).checkDeg = P.checkDeg := by rfl

private lemma blockMatching_one (P : BlockStubPartition n m b m₁ m₂) (π : Equiv.Perm (Fin b))
    (u : Stub P.varDeg) : P.blockMatching π (1, 1, 1, 1) u =
      P.checkBlockEquiv.symm (match finSumFinEquiv.symm (P.varBlockEquiv u).2 with
        | Sum.inl r => (π (P.varBlockEquiv u).1, finSumFinEquiv (Sum.inl r))
        | Sum.inr r => ((P.varBlockEquiv u).1, finSumFinEquiv (Sum.inr r))) := by
  let w := blockTypeMatchEquiv π 1 1 (blockClassifyFun 1 (P.varBlockEquiv u))
  change P.checkBlockEquiv.symm
    ((blockClassifyState w).1, ((1 : BPerm) (blockClassifyState w).1).symm (blockClassifyState w).2)
    = _
  rcases h : finSumFinEquiv.symm (P.varBlockEquiv u).2 with r | r <;>
    simp [w, blockClassifyFun, blockTypeMatchEquiv, blockClassifyState, h] <;> rfl

/-- Parity-check matrix entry of `P.toTannerGraph π (1, 1, 1, 1)` at `(c, v)`. -/
theorem parityCheckMatrix_toTannerGraph_one (P : BlockStubPartition n m b m₁ m₂)
    (π : Equiv.Perm (Fin b)) (c : Fin m) (v : Fin n) :
    (P.toTannerGraph π (1, 1, 1, 1)).parityCheckMatrix c v =
      ((Finset.univ.filter (fun s : Fin (P.varDeg v) ↦
        (P.checkBlockEquiv.symm (match finSumFinEquiv.symm (P.varBlockEquiv ⟨v, s⟩).2 with
          | Sum.inl r => (π (P.varBlockEquiv ⟨v, s⟩).1, finSumFinEquiv (Sum.inl r))
          | Sum.inr r => ((P.varBlockEquiv ⟨v, s⟩).1, finSumFinEquiv (Sum.inr r)))).1 =
          c)).card : ZMod 2) := by
  rw [TannerBipartiteGraph.parityCheckMatrix_apply]
  change ((Finset.univ.filter (fun s : Fin (P.varDeg v) ↦
    (P.blockMatching π (1, 1, 1, 1) ⟨v, s⟩).1 = c)).card : ZMod 2) = _
  simp_rw [P.blockMatching_one π]; rfl

/-- Fraction $q = \frac{m_1}{m_1 + m_2}$ of stubs in each block classified as type 1. -/
noncomputable def corrParam (_P : BlockStubPartition n m b m₁ m₂) : ℝ :=
  (m₁ : ℝ) / ((m₁ + m₂ : ℕ) : ℝ)
/-- Definitional unfolding of `BlockStubPartition.corrParam`. -/
lemma corrParam_def (P : BlockStubPartition n m b m₁ m₂) :
    P.corrParam = (m₁ : ℝ) / ((m₁ + m₂ : ℕ) : ℝ) := by rfl
/-- Empirical variable-end edge degree frequency $p_{X_e}(x)$ of `P`. -/
noncomputable def varEdgeFreq (P : BlockStubPartition n m b m₁ m₂) (x : ℕ) : ℝ :=
  ((Finset.univ.filter (fun s : Stub P.varDeg ↦ P.varDeg s.1 = x)).card : ℝ) /
    ((b * (m₁ + m₂) : ℕ) : ℝ)
/-- Empirical check-end edge degree frequency $p_{Y_e}(y)$ of `P`. -/
noncomputable def checkEdgeFreq (P : BlockStubPartition n m b m₁ m₂) (y : ℕ) : ℝ :=
  ((Finset.univ.filter (fun t : Stub P.checkDeg ↦ P.checkDeg t.1 = y)).card : ℝ) /
    ((b * (m₁ + m₂) : ℕ) : ℝ)
/-- Uniform expectation over `ω : BlockStubRealization b m₁ m₂` of the fraction of edges in
`P.toTannerGraph π ω` with variable degree `x` and check degree `y`. -/
noncomputable def expectedEdgeDegFreq (P : BlockStubPartition n m b m₁ m₂)
    (π : Equiv.Perm (Fin b)) (x y : ℕ) : ℝ :=
  (∑ ω : BlockStubRealization b m₁ m₂,
      (((P.toTannerGraph π ω).edgeDegCount x y : ℝ) / ((b * (m₁ + m₂) : ℕ) : ℝ))) /
    (Fintype.card (BlockStubRealization b m₁ m₂) : ℝ)

private def checkBlockStubCount (P : BlockStubPartition n m b m₁ m₂) (j : Fin b) (y : ℕ) : ℕ :=
  (Finset.univ.filter (fun z : Fin (m₁ + m₂) ↦
    P.checkDeg (P.checkBlockEquiv.symm (j, z)).1 = y)).card

private lemma avg_checkBlock_symm (P : BlockStubPartition n m b m₁ m₂) (hm₀ : 0 < m₁ + m₂)
    (w : (Fin b × Fin m₁) ⊕ (Fin b × Fin m₂)) (y : ℕ) :
    (∑ τY : BPerm, if P.checkDeg (P.checkBlockEquiv.symm ((blockClassifyEquiv τY).symm w)).1 = y
        then (1 : ℝ) else 0) / (Fintype.card BPerm : ℝ) =
    (P.checkBlockStubCount (blockClassifyState w).1 y : ℝ) / ((m₁ + m₂ : ℕ) : ℝ) := by
  have hne : Nonempty (Equiv.Perm (Fin (m₁ + m₂))) := ⟨1⟩
  let j := (blockClassifyState w).1; let z₀ := (blockClassifyState w).2
  simp_rw [show ∀ τY : BPerm, (blockClassifyEquiv τY).symm w = (j, (τY j).symm z₀) from fun _ ↦ rfl]
  rw [avg_pi_eval j (fun τ : Equiv.Perm (Fin (m₁ + m₂)) ↦
    if P.checkDeg (P.checkBlockEquiv.symm (j, τ.symm z₀)).1 = y then (1 : ℝ) else 0)]
  have hinv : (∑ τ : Equiv.Perm (Fin (m₁ + m₂)),
      if P.checkDeg (P.checkBlockEquiv.symm (j, τ.symm z₀)).1 = y then (1 : ℝ) else 0) =
    ∑ τ : Equiv.Perm (Fin (m₁ + m₂)),
      if P.checkDeg (P.checkBlockEquiv.symm (j, τ z₀)).1 = y then (1 : ℝ) else 0 :=
    Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin (m₁ + m₂)))) (fun τ : Equiv.Perm (Fin (m₁ + m₂)) ↦
      if P.checkDeg (P.checkBlockEquiv.symm (j, τ z₀)).1 = y then (1 : ℝ) else 0)
  rw [hinv, avg_perm_apply (by simpa using hm₀) z₀
    (fun z ↦ if P.checkDeg (P.checkBlockEquiv.symm (j, z)).1 = y then (1 : ℝ) else 0)]
  simp [checkBlockStubCount, j]

private lemma sum_checkBlockStubCount (P : BlockStubPartition n m b m₁ m₂) (y : ℕ) :
    ∑ j : Fin b, P.checkBlockStubCount j y =
      (Finset.univ.filter (fun t : Stub P.checkDeg ↦ P.checkDeg t.1 = y)).card := by
  classical
  have hsum : (∑ j : Fin b, (P.checkBlockStubCount j y : ℝ)) =
      ((Finset.univ.filter (fun t : Stub P.checkDeg ↦ P.checkDeg t.1 = y)).card : ℝ) := by
    simp_rw [show ∀ j : Fin b, (P.checkBlockStubCount j y : ℝ) = ∑ z : Fin (m₁ + m₂),
      if P.checkDeg (P.checkBlockEquiv.symm (j, z)).1 = y then (1 : ℝ) else 0 from
      fun _ ↦ by simp [checkBlockStubCount]]
    rw [← Fintype.sum_prod_type', Equiv.sum_comp P.checkBlockEquiv.symm
      (fun t : Stub P.checkDeg ↦ if P.checkDeg t.1 = y then (1 : ℝ) else 0)]; simp
  exact_mod_cast hsum

private lemma checkBlockStubCount_eq_zero_of_not_mem (P : BlockStubPartition n m b m₁ m₂)
    {j : Fin b} {y : ℕ} (hy : y ∉ P.checkBlockDegs j) : P.checkBlockStubCount j y = 0 := by
  rw [checkBlockStubCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro z _ heq; have hmem := P.checkDeg_mem_block (P.checkBlockEquiv.symm (j, z))
  rw [P.checkBlockEquiv.apply_symm_apply, heq] at hmem; exact hy hmem

private lemma checkBlockStubCount_eq_of_mem (P : BlockStubPartition n m b m₁ m₂) {j : Fin b} {y : ℕ}
    (hy : y ∈ P.checkBlockDegs j) : P.checkBlockStubCount j y =
      (Finset.univ.filter (fun t : Stub P.checkDeg ↦ P.checkDeg t.1 = y)).card := by
  rw [← P.sum_checkBlockStubCount y, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  intro j' _ hj'; refine P.checkBlockStubCount_eq_zero_of_not_mem fun hy' ↦ ?_
  exact Finset.disjoint_left.mp
    (P.pairwiseDisjoint_checkBlockDegs (Set.mem_univ j) (Set.mem_univ j') hj'.symm) hy hy'

private lemma avg_stub_hit (P : BlockStubPartition n m b m₁ m₂) (hb : 0 < b) (hm₀ : 0 < m₁ + m₂)
    (π : Equiv.Perm (Fin b)) (s : Stub P.varDeg) (y : ℕ) :
    (∑ ω : BlockStubRealization b m₁ m₂,
        if P.checkDeg (P.blockMatching π ω s).1 = y then (1 : ℝ) else 0) /
      (Fintype.card (BlockStubRealization b m₁ m₂) : ℝ) =
      P.corrParam * ((P.checkBlockStubCount (π (P.varBlockEquiv s).1) y : ℝ) /
        ((m₁ + m₂ : ℕ) : ℝ)) + (1 - P.corrParam) * P.checkEdgeFreq y := by
  have hne0 : Nonempty (Equiv.Perm (Fin (m₁ + m₂))) := ⟨1⟩
  have hne1 : Nonempty (Equiv.Perm (Fin m₁)) := ⟨1⟩
  have hne2 : Nonempty (Equiv.Perm (Fin b × Fin m₂)) := ⟨1⟩
  have hm₀_ne : ((m₁ + m₂ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm₀.ne'
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  let ind : Stub P.checkDeg → ℝ := fun t ↦ if P.checkDeg t.1 = y then 1 else 0
  rw [avg_prod (F := fun τX rest ↦ ind (P.blockMatching π (τX, rest) s))]
  have hinner : ∀ τX : BPerm, (∑ rest : BPerm × MPerm, ind (P.blockMatching π (τX, rest) s)) /
      (Fintype.card (BPerm × MPerm) : ℝ) =
      match finSumFinEquiv.symm (τX (P.varBlockEquiv s).1 (P.varBlockEquiv s).2) with
      | Sum.inl _ => (P.checkBlockStubCount (π (P.varBlockEquiv s).1) y : ℝ) / ((m₁ + m₂ : ℕ) : ℝ)
      | Sum.inr _ => P.checkEdgeFreq y := fun τX ↦ by
    rw [avg_prod (F := fun τY p ↦ ind (P.blockMatching π (τX, τY, p) s)),
      ← Finset.sum_div, Finset.sum_comm, div_right_comm, Finset.sum_div]
    have hp : ∀ p : MPerm,
        (∑ τY, ind (P.blockMatching π (τX, τY, p) s)) / (Fintype.card BPerm : ℝ) =
        (P.checkBlockStubCount (blockClassifyState (blockTypeMatchEquiv π p.1 p.2
          (blockClassifyFun τX (P.varBlockEquiv s)))).1 y : ℝ) / ((m₁ + m₂ : ℕ) : ℝ) := fun p ↦ by
      let w := blockTypeMatchEquiv π p.1 p.2 (blockClassifyFun τX (P.varBlockEquiv s))
      simp_rw [show ∀ τY, ind (P.blockMatching π (τX, τY, p) s) =
        if P.checkDeg (P.checkBlockEquiv.symm ((blockClassifyEquiv τY).symm w)).1 = y
        then (1 : ℝ) else 0 from fun _ ↦ rfl]
      exact P.avg_checkBlock_symm hm₀ w y
    rw [Finset.sum_congr rfl fun p _ ↦ hp p]
    rcases hw : finSumFinEquiv.symm (τX (P.varBlockEquiv s).1 (P.varBlockEquiv s).2) with r | r
    · simp_rw [show ∀ p : MPerm, (blockClassifyState (blockTypeMatchEquiv π p.1 p.2
        (blockClassifyFun τX (P.varBlockEquiv s)))).1 = π (P.varBlockEquiv s).1 from fun _ ↦ by
        dsimp [blockClassifyFun, blockTypeMatchEquiv, blockClassifyState]; rw [hw]; rfl]; simp
    · have hm₂_pos : 0 < m₂ := r.pos
      simp_rw [show ∀ p : MPerm, (blockClassifyState (blockTypeMatchEquiv π p.1 p.2
        (blockClassifyFun τX (P.varBlockEquiv s)))).1 = (p.2 ((P.varBlockEquiv s).1, r)).1 from
        fun _ ↦ by dsimp [blockClassifyFun, blockTypeMatchEquiv, blockClassifyState]; rw [hw]; rfl]
      rw [avg_snd (α := Fin b → Equiv.Perm (Fin m₁)) (β := Equiv.Perm (Fin b × Fin m₂))
          (fun σ₂ ↦ (P.checkBlockStubCount (σ₂ ((P.varBlockEquiv s).1, r)).1 y : ℝ) /
            ((m₁ + m₂ : ℕ) : ℝ)),
        avg_perm_apply (by simp [Nat.mul_pos hb hm₂_pos]) ((P.varBlockEquiv s).1, r)
          (fun q : Fin b × Fin m₂ ↦ (P.checkBlockStubCount q.1 y : ℝ) / ((m₁ + m₂ : ℕ) : ℝ)),
        Fintype.sum_prod_type, Fintype.card_prod]
      have htot : (∑ j : Fin b, (P.checkBlockStubCount j y : ℝ)) =
          ((Finset.univ.filter (fun t : Stub P.checkDeg ↦ P.checkDeg t.1 = y)).card : ℝ) := by
        exact_mod_cast P.sum_checkBlockStubCount y
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum, ← Finset.sum_div, htot]; dsimp only [checkEdgeFreq]; push_cast
      field_simp [Nat.cast_ne_zero.mpr hm₂_pos.ne', hb_ne, hm₀_ne]
  simp_rw [hinner]
  let g : Fin (m₁ + m₂) → ℝ := fun v ↦ match finSumFinEquiv.symm v with
    | Sum.inl _ => (P.checkBlockStubCount (π (P.varBlockEquiv s).1) y : ℝ) / ((m₁ + m₂ : ℕ) : ℝ)
    | Sum.inr _ => P.checkEdgeFreq y
  change (∑ τX : BPerm, g (τX (P.varBlockEquiv s).1 (P.varBlockEquiv s).2)) /
    (Fintype.card BPerm : ℝ) = _
  rw [avg_pi_eval (P.varBlockEquiv s).1
      (fun τ : Equiv.Perm (Fin (m₁ + m₂)) ↦ g (τ (P.varBlockEquiv s).2)),
    avg_perm_apply (by simpa using hm₀) (P.varBlockEquiv s).2 g,
    ← Equiv.sum_comp finSumFinEquiv g, Fintype.sum_sum_type]
  simp only [g, Equiv.symm_apply_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, corrParam]
  rw [show 1 - (m₁ : ℝ) / ((m₁ + m₂ : ℕ) : ℝ) = (m₂ : ℝ) / ((m₁ + m₂ : ℕ) : ℝ) by
    rw [one_sub_div hm₀_ne]; push_cast; ring]; ring

private lemma expectedEdgeDegFreq_eq_aux (P : BlockStubPartition n m b m₁ m₂) (hb : 0 < b)
    (hm₀ : 0 < m₁ + m₂) (π : Equiv.Perm (Fin b)) {i : Fin b} {x : ℕ} (hx : x ∈ P.varBlockDegs i)
    (y : ℕ) : P.expectedEdgeDegFreq π x y = P.varEdgeFreq x *
      (P.corrParam * ((P.checkBlockStubCount (π i) y : ℝ) / ((m₁ + m₂ : ℕ) : ℝ)) +
        (1 - P.corrParam) * P.checkEdgeFreq y) := by
  dsimp only [expectedEdgeDegFreq]; rw [← Finset.sum_div, div_right_comm]
  simp_rw [show ∀ ω : BlockStubRealization b m₁ m₂, ((P.toTannerGraph π ω).edgeDegCount x y : ℝ) =
    ∑ s ∈ Finset.univ.filter (fun s : Stub P.varDeg ↦ P.varDeg s.1 = x),
      if P.checkDeg (P.blockMatching π ω s).1 = y then (1 : ℝ) else 0 from fun ω ↦ by
    rw [TannerBipartiteGraph.edgeDegCount_apply]
    change ((Finset.univ.filter (fun s : Stub P.varDeg ↦
      P.varDeg s.1 = x ∧ P.checkDeg (P.blockMatching π ω s).1 = y)).card : ℝ) = _
    rw [← Finset.filter_filter]; simp]
  rw [Finset.sum_comm, Finset.sum_div]
  have hterm : ∀ s ∈ Finset.univ.filter (fun s : Stub P.varDeg ↦ P.varDeg s.1 = x),
      (∑ ω : BlockStubRealization b m₁ m₂,
          if P.checkDeg (P.blockMatching π ω s).1 = y then (1 : ℝ) else 0) /
        (Fintype.card (BlockStubRealization b m₁ m₂) : ℝ) =
      P.corrParam * ((P.checkBlockStubCount (π i) y : ℝ) / ((m₁ + m₂ : ℕ) : ℝ)) +
        (1 - P.corrParam) * P.checkEdgeFreq y := fun s hs ↦ by
    have hblk : (P.varBlockEquiv s).1 = i := by
      by_contra hne; exact Finset.disjoint_left.mp
        (P.pairwiseDisjoint_varBlockDegs (Set.mem_univ _) (Set.mem_univ i) hne)
        ((Finset.mem_filter.mp hs).2 ▸ P.varDeg_mem_block s) hx
    rw [P.avg_stub_hit hb hm₀ π s y, hblk]
  rw [Finset.sum_congr rfl hterm]; simp only [Finset.sum_const, nsmul_eq_mul, varEdgeFreq]; ring

/-- Uniform-expectation edge-degree law for unmatched blocks ($x \in S_X(i)$,
$y \notin S_Y(\pi(i))$): expected edge fraction equals $(1 - q)\, p_{X_e}(x)\, p_{Y_e}(y)$. -/
theorem expectedEdgeDegFreq_of_not_mem (P : BlockStubPartition n m b m₁ m₂) (hb : 0 < b)
    (hm₀ : 0 < m₁ + m₂) (π : Equiv.Perm (Fin b)) {i : Fin b} {x y : ℕ}
    (hx : x ∈ P.varBlockDegs i) (hy : y ∉ P.checkBlockDegs (π i)) :
    P.expectedEdgeDegFreq π x y = (1 - P.corrParam) * P.varEdgeFreq x * P.checkEdgeFreq y := by
  rw [P.expectedEdgeDegFreq_eq_aux hb hm₀ π hx y, P.checkBlockStubCount_eq_zero_of_not_mem hy]
  simp [mul_assoc, mul_left_comm]

/-- Uniform-expectation edge-degree law for matched blocks ($x \in S_X(i)$,
$y \in S_Y(\pi(i))$): expected edge fraction equals $(b q + (1 - q))\, p_{X_e}(x)\, p_{Y_e}(y)$. -/
theorem expectedEdgeDegFreq_of_mem (P : BlockStubPartition n m b m₁ m₂) (hb : 0 < b)
    (hm₀ : 0 < m₁ + m₂) (π : Equiv.Perm (Fin b)) {i : Fin b} {x y : ℕ}
    (hx : x ∈ P.varBlockDegs i) (hy : y ∈ P.checkBlockDegs (π i)) :
    P.expectedEdgeDegFreq π x y =
      ((b : ℝ) * P.corrParam + (1 - P.corrParam)) * P.varEdgeFreq x * P.checkEdgeFreq y := by
  rw [P.expectedEdgeDegFreq_eq_aux hb hm₀ π hx y, P.checkBlockStubCount_eq_of_mem hy]
  dsimp only [checkEdgeFreq]; push_cast
  field_simp [Nat.cast_ne_zero.mpr hb.ne', Nat.cast_ne_zero.mpr hm₀.ne']

end BlockStubPartition

/-! ### 2. Ensemble-Level Block LDPC Construction -/

/-- Degree-degree correlated LDPC ensemble partitioning `base : BipartiteLDPCEnsemble` into
`numBlocks` equal-stub-mass blocks on both sides with parameter `corrParam` ($q \in [0, 1]$)
and block permutation `perm`. -/
structure BlockLDPCEnsemble where
  /-- Underlying node-degree bipartite LDPC ensemble. -/
  base : BipartiteLDPCEnsemble
  /-- Number $b > 0$ of blocks on each side. -/
  numBlocks : ℕ
  /-- Correlation parameter $q \in [0, 1]$ (type-1 stub fraction). -/
  corrParam : ℝ
  /-- Block permutation $\pi$ matching variable block `i` to check block `perm i`. -/
  perm : Equiv.Perm (Fin numBlocks)
  /-- Variable-node degree sets $S_X(i)$ per block. -/
  varBlock : Fin numBlocks → Finset ℕ
  /-- Check-node degree sets $S_Y(j)$ per block. -/
  checkBlock : Fin numBlocks → Finset ℕ
  /-- Positive block count $b > 0$. -/
  numBlocks_pos : 0 < numBlocks
  /-- Nonnegativity $0 \le q$. -/
  corrParam_nonneg : 0 ≤ corrParam
  /-- Upper bound $q \le 1$. -/
  corrParam_le_one : corrParam ≤ 1
  /-- Distinct variable blocks have disjoint degree sets. -/
  pairwiseDisjoint_varBlock : Set.PairwiseDisjoint (Set.univ : Set (Fin numBlocks)) varBlock
  /-- Distinct check blocks have disjoint degree sets. -/
  pairwiseDisjoint_checkBlock : Set.PairwiseDisjoint (Set.univ : Set (Fin numBlocks)) checkBlock
  /-- The variable blocks cover `base.varDegs`. -/
  biUnion_varBlock : Finset.univ.biUnion varBlock = base.varDegs
  /-- The check blocks cover `base.checkDegs`. -/
  biUnion_checkBlock : Finset.univ.biUnion checkBlock = base.checkDegs
  /-- Each variable block carries edge-stub probability mass $1 / b$. -/
  sum_varBlock : ∀ i, ∑ x ∈ varBlock i, base.varEdgeDegDist x = 1 / (numBlocks : ℝ)
  /-- Each check block carries edge-stub probability mass $1 / b$. -/
  sum_checkBlock : ∀ j, ∑ y ∈ checkBlock j, base.checkEdgeDegDist y = 1 / (numBlocks : ℝ)

namespace BlockLDPCEnsemble

/-- Multiplicative correlation factor $(b q + (1 - q))$ on $\pi$-matched blocks and $(1 - q)$
otherwise. -/
noncomputable def blockFactor (E : BlockLDPCEnsemble) (x y : ℕ) : ℝ :=
  if ∃ i : Fin E.numBlocks, x ∈ E.varBlock i ∧ y ∈ E.checkBlock (E.perm i) then
    (E.numBlocks : ℝ) * E.corrParam + (1 - E.corrParam) else 1 - E.corrParam
/-- Pointwise evaluation of `BlockLDPCEnsemble.blockFactor`. -/
theorem blockFactor_apply (E : BlockLDPCEnsemble) (x y : ℕ) : E.blockFactor x y =
    if ∃ i : Fin E.numBlocks, x ∈ E.varBlock i ∧ y ∈ E.checkBlock (E.perm i) then
      (E.numBlocks : ℝ) * E.corrParam + (1 - E.corrParam) else 1 - E.corrParam := by rfl
/-- Joint edge-endpoint degree probability $\Pr(X_e = x, Y_e = y)$ of `E`. -/
noncomputable def jointProb (E : BlockLDPCEnsemble) (x y : ℕ) : ℝ :=
  E.blockFactor x y * E.base.varEdgeDegDist x * E.base.checkEdgeDegDist y
/-- Definitional unfolding of `BlockLDPCEnsemble.jointProb`. -/
lemma jointProb_def (E : BlockLDPCEnsemble) : E.jointProb = fun x y ↦
    E.blockFactor x y * E.base.varEdgeDegDist x * E.base.checkEdgeDegDist y := by rfl

private lemma matched_iff_of_mem_varBlock (E : BlockLDPCEnsemble) {i : Fin E.numBlocks}
    {x : ℕ} (hx : x ∈ E.varBlock i) (y : ℕ) :
    (∃ i' : Fin E.numBlocks, x ∈ E.varBlock i' ∧ y ∈ E.checkBlock (E.perm i')) ↔
      y ∈ E.checkBlock (E.perm i) :=
  ⟨fun ⟨i', hxi', hyi'⟩ ↦ (show i' = i by
    by_contra hne; exact Finset.disjoint_left.mp
      (E.pairwiseDisjoint_varBlock (Set.mem_univ i') (Set.mem_univ i) hne) hxi' hx) ▸ hyi',
    fun hy ↦ ⟨i, hx, hy⟩⟩

private lemma matched_iff_of_mem_checkBlock (E : BlockLDPCEnsemble) {j : Fin E.numBlocks}
    {y : ℕ} (hy : y ∈ E.checkBlock j) (x : ℕ) :
    (∃ i' : Fin E.numBlocks, x ∈ E.varBlock i' ∧ y ∈ E.checkBlock (E.perm i')) ↔
      x ∈ E.varBlock (E.perm.symm j) :=
  ⟨fun ⟨i', hxi', hyi'⟩ ↦ by
    have hperm : E.perm i' = j := by
      by_contra hne; exact Finset.disjoint_left.mp
        (E.pairwiseDisjoint_checkBlock (Set.mem_univ (E.perm i')) (Set.mem_univ j) hne) hyi' hy
    exact (show i' = E.perm.symm j by rw [← hperm, E.perm.symm_apply_apply]) ▸ hxi',
    fun hx ↦ ⟨E.perm.symm j, hx, by simpa using hy⟩⟩

/-- Joint probability when $x \in S_X(i)$ and $y \notin S_Y(\pi(i))$. -/
theorem jointProb_of_not_mem (E : BlockLDPCEnsemble) {i : Fin E.numBlocks} {x y : ℕ}
    (hx : x ∈ E.varBlock i) (hy : y ∉ E.checkBlock (E.perm i)) :
    E.jointProb x y = (1 - E.corrParam) * E.base.varEdgeDegDist x * E.base.checkEdgeDegDist y := by
  classical
  have hnot : ¬ ∃ i', x ∈ E.varBlock i' ∧ y ∈ E.checkBlock (E.perm i') := by
    rwa [E.matched_iff_of_mem_varBlock hx y]
  simp [jointProb_def, blockFactor, hnot]
/-- Joint probability when $x \in S_X(i)$ and $y \in S_Y(\pi(i))$. -/
theorem jointProb_of_mem (E : BlockLDPCEnsemble) {i : Fin E.numBlocks} {x y : ℕ}
    (hx : x ∈ E.varBlock i) (hy : y ∈ E.checkBlock (E.perm i)) :
    E.jointProb x y = ((E.numBlocks : ℝ) * E.corrParam + (1 - E.corrParam)) *
      E.base.varEdgeDegDist x * E.base.checkEdgeDegDist y := by
  classical
  simp [jointProb_def, blockFactor, show ∃ i', x ∈ E.varBlock i' ∧ y ∈ E.checkBlock (E.perm i')
    from ⟨i, hx, hy⟩]

private lemma sum_jointProb_checkDegs (E : BlockLDPCEnsemble) (x : ℕ) :
    ∑ y ∈ E.base.checkDegs, E.jointProb x y = E.base.varEdgeDegDist x := by
  classical
  by_cases hx : x ∈ E.base.varDegs
  · rw [← E.biUnion_varBlock, Finset.mem_biUnion] at hx; obtain ⟨i, _, hxi⟩ := hx
    have hsub : E.checkBlock (E.perm i) ⊆ E.base.checkDegs :=
      E.biUnion_checkBlock ▸ Finset.subset_biUnion_of_mem E.checkBlock (Finset.mem_univ _)
    have hsplit : ∀ y ∈ E.base.checkDegs, E.jointProb x y =
        E.base.varEdgeDegDist x * ((1 - E.corrParam) * E.base.checkEdgeDegDist y +
          if y ∈ E.checkBlock (E.perm i) then
            (E.numBlocks : ℝ) * E.corrParam * E.base.checkEdgeDegDist y else 0) := fun y _ ↦ by
      by_cases hy : y ∈ E.checkBlock (E.perm i)
      · rw [E.jointProb_of_mem hxi hy, ite_eq_left_iff.mpr fun h ↦ absurd hy h]; ring
      · rw [E.jointProb_of_not_mem hxi hy, ite_eq_right_iff.mpr fun h ↦ absurd h hy]; ring
    rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      E.base.sum_checkEdgeDegDist, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hsub, ← Finset.mul_sum, E.sum_checkBlock (E.perm i)]
    field_simp [Nat.cast_ne_zero.mpr E.numBlocks_pos.ne']; ring
  · rw [E.base.varEdgeDegDist_eq_zero_of_not_mem hx]
    exact Finset.sum_eq_zero fun _ _ ↦ by
      dsimp only [jointProb]; rw [E.base.varEdgeDegDist_eq_zero_of_not_mem hx]; ring

private lemma sum_jointProb_varDegs (E : BlockLDPCEnsemble) (y : ℕ) :
    ∑ x ∈ E.base.varDegs, E.jointProb x y = E.base.checkEdgeDegDist y := by
  classical
  by_cases hy : y ∈ E.base.checkDegs
  · rw [← E.biUnion_checkBlock, Finset.mem_biUnion] at hy; obtain ⟨j, _, hyj⟩ := hy
    have hsub : E.varBlock (E.perm.symm j) ⊆ E.base.varDegs :=
      E.biUnion_varBlock ▸ Finset.subset_biUnion_of_mem E.varBlock (Finset.mem_univ _)
    have hsplit : ∀ x ∈ E.base.varDegs, E.jointProb x y =
        E.base.checkEdgeDegDist y * ((1 - E.corrParam) * E.base.varEdgeDegDist x +
          if x ∈ E.varBlock (E.perm.symm j) then
            (E.numBlocks : ℝ) * E.corrParam * E.base.varEdgeDegDist x else 0) := fun x _ ↦ by
      have hiff := E.matched_iff_of_mem_checkBlock hyj x
      by_cases hx : x ∈ E.varBlock (E.perm.symm j)
      · simp only [jointProb_def, blockFactor, hiff.mpr hx, ↓reduceIte, hx]; ring
      · simp only [jointProb_def, blockFactor, show ¬ ∃ i', x ∈ E.varBlock i' ∧
          y ∈ E.checkBlock (E.perm i') from fun h ↦ hx (hiff.mp h), ↓reduceIte, hx]; ring
    rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      E.base.sum_varEdgeDegDist, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hsub, ← Finset.mul_sum, E.sum_varBlock (E.perm.symm j)]
    field_simp [Nat.cast_ne_zero.mpr E.numBlocks_pos.ne']; ring
  · rw [E.base.checkEdgeDegDist_eq_zero_of_not_mem hy]
    exact Finset.sum_eq_zero fun _ _ ↦ by
      dsimp only [jointProb]; rw [E.base.checkEdgeDegDist_eq_zero_of_not_mem hy]; ring

/-- Bivariate degree-degree edge ensemble induced by `E : BlockLDPCEnsemble`. -/
noncomputable def toBivariateEdgeEnsemble (E : BlockLDPCEnsemble) : BivariateEdgeEnsemble where
  varDegs := E.base.varDegs
  checkDegs := E.base.checkDegs
  jointProb := E.jointProb
  varDegs_pos := E.base.varDegs_pos
  checkDegs_pos := E.base.checkDegs_pos
  jointProb_nonneg := fun x y ↦ by
    classical
    have hbf : 0 ≤ E.blockFactor x y := by
      have hq0 := E.corrParam_nonneg; have hq1 := E.corrParam_le_one
      have hb0 : (0 : ℝ) ≤ E.numBlocks := Nat.cast_nonneg E.numBlocks
      dsimp [blockFactor]; split_ifs <;> nlinarith
    exact mul_nonneg (mul_nonneg hbf (E.base.varEdgeDegDist_nonneg x))
      (E.base.checkEdgeDegDist_nonneg y)
  jointProb_support := fun x y hxy ↦ by
    rcases hxy with hx | hy
    · dsimp only [jointProb]; rw [E.base.varEdgeDegDist_eq_zero_of_not_mem hx]; ring
    · dsimp only [jointProb]; rw [E.base.checkEdgeDegDist_eq_zero_of_not_mem hy]; ring
  sum_jointProb := by simp_rw [E.sum_jointProb_checkDegs, E.base.sum_varEdgeDegDist]

/-- Variable-degree support of `E.toBivariateEdgeEnsemble`. -/
@[simp, grind =] theorem varDegs_toBivariateEdgeEnsemble (E : BlockLDPCEnsemble) :
    E.toBivariateEdgeEnsemble.varDegs = E.base.varDegs := by rfl
/-- Check-degree support of `E.toBivariateEdgeEnsemble`. -/
@[simp, grind =] theorem checkDegs_toBivariateEdgeEnsemble (E : BlockLDPCEnsemble) :
    E.toBivariateEdgeEnsemble.checkDegs = E.base.checkDegs := by rfl
/-- Joint probability evaluation of `E.toBivariateEdgeEnsemble`. -/
@[simp, grind =] theorem jointProb_toBivariateEdgeEnsemble (E : BlockLDPCEnsemble) (x y : ℕ) :
    E.toBivariateEdgeEnsemble.jointProb x y = E.jointProb x y := by rfl
/-- Variable-end edge marginal of `E.toBivariateEdgeEnsemble` matches `E.base.varEdgeDegDist`. -/
theorem varEdgeMarginal_toBivariateEdgeEnsemble (E : BlockLDPCEnsemble) (x : ℕ) :
    E.toBivariateEdgeEnsemble.varEdgeMarginal x = E.base.varEdgeDegDist x :=
  (BivariateEdgeEnsemble.varEdgeMarginal_apply _ x).trans (E.sum_jointProb_checkDegs x)
/-- Check-end edge marginal of `E.toBivariateEdgeEnsemble` matches `E.base.checkEdgeDegDist`. -/
theorem checkEdgeMarginal_toBivariateEdgeEnsemble (E : BlockLDPCEnsemble) (y : ℕ) :
    E.toBivariateEdgeEnsemble.checkEdgeMarginal y = E.base.checkEdgeDegDist y :=
  (BivariateEdgeEnsemble.checkEdgeMarginal_apply _ y).trans (E.sum_jointProb_varDegs y)

private lemma invAvgVarDeg_toBivariate (E : BlockLDPCEnsemble) :
    E.toBivariateEdgeEnsemble.invAvgVarDeg = 1 / E.base.avgVarDeg := by
  rw [BivariateEdgeEnsemble.invAvgVarDeg_def, varDegs_toBivariateEdgeEnsemble]
  have h : ∀ x ∈ E.base.varDegs, E.toBivariateEdgeEnsemble.varEdgeMarginal x / (x : ℝ) =
      E.base.varDegDist x / E.base.avgVarDeg := fun x hx ↦ by
    rw [varEdgeMarginal_toBivariateEdgeEnsemble, BipartiteLDPCEnsemble.varEdgeDegDist_apply]
    field_simp [Nat.cast_ne_zero.mpr (E.base.varDegs_pos x hx).ne', E.base.avgVarDeg_pos.ne']
  rw [Finset.sum_congr rfl h, ← Finset.sum_div, E.base.sum_varDegDist]

private lemma invAvgCheckDeg_toBivariate (E : BlockLDPCEnsemble) :
    E.toBivariateEdgeEnsemble.invAvgCheckDeg = 1 / E.base.avgCheckDeg := by
  rw [BivariateEdgeEnsemble.invAvgCheckDeg_def, checkDegs_toBivariateEdgeEnsemble]
  have h : ∀ y ∈ E.base.checkDegs, E.toBivariateEdgeEnsemble.checkEdgeMarginal y / (y : ℝ) =
      E.base.checkDegDist y / E.base.avgCheckDeg := fun y hy ↦ by
    rw [checkEdgeMarginal_toBivariateEdgeEnsemble, BipartiteLDPCEnsemble.checkEdgeDegDist_apply]
    field_simp [Nat.cast_ne_zero.mpr (E.base.checkDegs_pos y hy).ne', E.base.avgCheckDeg_pos.ne']
  rw [Finset.sum_congr rfl h, ← Finset.sum_div, E.base.sum_checkDegDist]

/-- Induced average variable-node degree equals `E.base.avgVarDeg`. -/
@[simp, grind =] theorem avgVarDeg_toBivariateEdgeEnsemble (E : BlockLDPCEnsemble) :
    E.toBivariateEdgeEnsemble.avgVarDeg = E.base.avgVarDeg := by
  rw [BivariateEdgeEnsemble.avgVarDeg_def, invAvgVarDeg_toBivariate, one_div_one_div]
/-- Induced average check-node degree equals `E.base.avgCheckDeg`. -/
@[simp, grind =] theorem avgCheckDeg_toBivariateEdgeEnsemble (E : BlockLDPCEnsemble) :
    E.toBivariateEdgeEnsemble.avgCheckDeg = E.base.avgCheckDeg := by
  rw [BivariateEdgeEnsemble.avgCheckDeg_def, invAvgCheckDeg_toBivariate, one_div_one_div]
/-- Induced normalized load equals `E.base.normalizedLoad`. -/
@[simp, grind =] theorem normalizedLoad_toBivariateEdgeEnsemble (E : BlockLDPCEnsemble) :
    E.toBivariateEdgeEnsemble.normalizedLoad = E.base.normalizedLoad := by
  rw [BivariateEdgeEnsemble.normalizedLoad_def, avgVarDeg_toBivariateEdgeEnsemble,
    avgCheckDeg_toBivariateEdgeEnsemble, E.base.normalizedLoad_eq_div_avgDeg]
/-- Induced variable-node degree distribution equals `E.base.varDegDist`. -/
theorem varNodeDist_toBivariateEdgeEnsemble (E : BlockLDPCEnsemble) (x : ℕ) :
    E.toBivariateEdgeEnsemble.varNodeDist x = E.base.varDegDist x := by
  by_cases hx : x ∈ E.base.varDegs
  · rw [E.toBivariateEdgeEnsemble.varNodeDist_of_mem hx, varEdgeMarginal_toBivariateEdgeEnsemble,
      invAvgVarDeg_toBivariate, BipartiteLDPCEnsemble.varEdgeDegDist_apply]
    field_simp [Nat.cast_ne_zero.mpr (E.base.varDegs_pos x hx).ne', E.base.avgVarDeg_pos.ne']
  · rw [E.toBivariateEdgeEnsemble.varNodeDist_eq_zero_of_not_mem hx, E.base.varDegDist_support x hx]
/-- Induced check-node degree distribution equals `E.base.checkDegDist`. -/
theorem checkNodeDist_toBivariateEdgeEnsemble (E : BlockLDPCEnsemble) (y : ℕ) :
    E.toBivariateEdgeEnsemble.checkNodeDist y = E.base.checkDegDist y := by
  by_cases hy : y ∈ E.base.checkDegs
  · rw [E.toBivariateEdgeEnsemble.checkNodeDist_of_mem hy,
      checkEdgeMarginal_toBivariateEdgeEnsemble, invAvgCheckDeg_toBivariate,
      BipartiteLDPCEnsemble.checkEdgeDegDist_apply]
    field_simp [Nat.cast_ne_zero.mpr (E.base.checkDegs_pos y hy).ne', E.base.avgCheckDeg_pos.ne']
  · rw [E.toBivariateEdgeEnsemble.checkNodeDist_eq_zero_of_not_mem hy,
      E.base.checkDegDist_support y hy]
/-- Conditional probability $\Pr(Y_e = y \mid X_e = x)$ for $x \in S_X(i)$, $y \notin S_Y(\pi(i))$
when $p_{X_e}(x) > 0$. -/
theorem condCheckGivenVar_of_not_mem (E : BlockLDPCEnsemble) {i : Fin E.numBlocks} {x y : ℕ}
    (hx : x ∈ E.varBlock i) (hy : y ∉ E.checkBlock (E.perm i))
    (hpx : 0 < E.base.varEdgeDegDist x) : E.toBivariateEdgeEnsemble.condCheckGivenVar x y =
      (1 - E.corrParam) * (y : ℝ) * E.base.checkDegDist y / E.base.avgCheckDeg := by
  rw [BivariateEdgeEnsemble.condCheckGivenVar_apply, jointProb_toBivariateEdgeEnsemble,
    varEdgeMarginal_toBivariateEdgeEnsemble, E.jointProb_of_not_mem hx hy,
    BipartiteLDPCEnsemble.checkEdgeDegDist_apply]; field_simp [hpx.ne', E.base.avgCheckDeg_pos.ne']
/-- Conditional probability $\Pr(Y_e = y \mid X_e = x)$ for $x \in S_X(i)$, $y \in S_Y(\pi(i))$
when $p_{X_e}(x) > 0$. -/
theorem condCheckGivenVar_of_mem (E : BlockLDPCEnsemble) {i : Fin E.numBlocks} {x y : ℕ}
    (hx : x ∈ E.varBlock i) (hy : y ∈ E.checkBlock (E.perm i))
    (hpx : 0 < E.base.varEdgeDegDist x) : E.toBivariateEdgeEnsemble.condCheckGivenVar x y =
      ((E.numBlocks : ℝ) * E.corrParam + (1 - E.corrParam)) *
        (y : ℝ) * E.base.checkDegDist y / E.base.avgCheckDeg := by
  rw [BivariateEdgeEnsemble.condCheckGivenVar_apply, jointProb_toBivariateEdgeEnsemble,
    varEdgeMarginal_toBivariateEdgeEnsemble, E.jointProb_of_mem hx hy,
    BipartiteLDPCEnsemble.checkEdgeDegDist_apply]; field_simp [hpx.ne', E.base.avgCheckDeg_pos.ne']
/-- At `corrParam = 0`, `E.toBivariateEdgeEnsemble` reduces to `independentProduct E.base`. -/
theorem toBivariateEdgeEnsemble_zero (E : BlockLDPCEnsemble) (hq : E.corrParam = 0) :
    E.toBivariateEdgeEnsemble = BivariateEdgeEnsemble.independentProduct E.base := by
  refine BivariateEdgeEnsemble.ext (by simp) (by simp) (funext fun x ↦ funext fun y ↦ ?_)
  classical simp [jointProb_def, blockFactor, hq]
/-- At `corrParam = 1`, joint edge mass vanishes between unmatched blocks ($x \in S_X(i)$,
$y \notin S_Y(\pi(i))$). -/
theorem jointProb_eq_zero_of_corrParam_one (E : BlockLDPCEnsemble) (hq : E.corrParam = 1)
    {i : Fin E.numBlocks} {x y : ℕ} (hx : x ∈ E.varBlock i) (hy : y ∉ E.checkBlock (E.perm i)) :
    E.toBivariateEdgeEnsemble.jointProb x y = 0 := by
  rw [jointProb_toBivariateEdgeEnsemble, E.jointProb_of_not_mem hx hy, hq]; ring

end BlockLDPCEnsemble

end Papers.arxiv_2211_07085
end
