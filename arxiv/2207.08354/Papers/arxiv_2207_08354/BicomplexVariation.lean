module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinmay Ghosh, Soumen Mondal, "Integration
   of Bicomplex Valued Function along Hyperbolic Curve", arXiv:2207.08354,
   https://arxiv.org/abs/2207.08354v1, DOI: https://doi.org/10.11568/kjm.2023.31.3.323. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08354.Bicomplex
public import Papers.arxiv_2207_08354.ComplexStieltjes

/-!
# Bicomplex Bounded Variation

This module formalizes hyperbolic-valued polygonal variation `v(Γ; P)`, total $\mathbb{D}$-variation
`V(Γ)`, refinement monotonicity, sublinearity, and idempotent decomposition of
$\mathbb{D}$-bounded variation from Section 3 (Definition 13, Propositions 1–2) of Chinmay Ghosh and
Soumen Mondal, *Integration of Bicomplex Valued Function along Hyperbolic Curve*
(`arXiv:2207.08354v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_08354.dPartVar`, `Papers.arxiv_2207_08354.IsDBoundedVariation`,
  `Papers.arxiv_2207_08354.dTotalVariation`: hyperbolic-valued partition variation and total
  $\mathbb{D}$-variation on closed $\mathbb{D}$-intervals.
* `Papers.arxiv_2207_08354.dPartVar_mono`,
  `Papers.arxiv_2207_08354.isDBoundedVariation_add_smul`,
  `Papers.arxiv_2207_08354.dTotalVariation_add_smul_le`: refinement monotonicity and
  sublinearity of total $\mathbb{D}$-variation (Proposition 1).
* `Papers.arxiv_2207_08354.isDBoundedVariation_iff_components`,
  `Papers.arxiv_2207_08354.dTotalVariation_eq_components`: idempotent decomposition of
  $\mathbb{D}$-bounded variation (Proposition 2).

## Source correspondence

* Section 3, Definition 13 (`arXiv:2207.08354v1`, p. 6): `dPartVar`, `IsDBoundedVariation`,
  `dTotalVariation`.
* Section 3, Proposition 1 (`arXiv:2207.08354v1`, pp. 6–8): `dPartVar_mono`,
  `isDBoundedVariation_add_smul`, `dTotalVariation_add_smul_le`.
* Section 3, Proposition 2 (`arXiv:2207.08354v1`, p. 9): `isDBoundedVariation_iff_components`,
  `dTotalVariation_eq_components`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_08354

open Filter MeasureTheory Set Topology
open scoped ENNReal ContDiff

private lemma hypCoord₁_smul_dE₁_add_smul_dE₂ (x y : ℝ) :
    hypCoord₁ (x • dE₁ + y • dE₂) = x := by simp

private lemma hypCoord₂_smul_dE₁_add_smul_dE₂ (x y : ℝ) :
    hypCoord₂ (x • dE₁ + y • dE₂) = y := by simp

private lemma bcCoord₁_smul_bcE₁_add_smul_bcE₂ (z₁ z₂ : ℂ) :
    bcCoord₁ (z₁ • bcE₁ + z₂ • bcE₂) = z₁ := by simp

private lemma bcCoord₂_smul_bcE₁_add_smul_bcE₂ (z₁ z₂ : ℂ) :
    bcCoord₂ (z₁ • bcE₁ + z₂ • bcE₂) = z₂ := by simp

/-! ### 1. Coordinate partitions and hyperbolic polygonal variation (Definition 14, Props 1–2) -/

namespace DPartition

variable {α β : Hyperbolic}

/-- First idempotent coordinate projection of a hyperbolic partition `P : DPartition α β`. -/
@[expose] def coordPartition₁ (P : DPartition α β) :
    RealPartition (hypCoord₁ α) (hypCoord₁ β) where
  n := P.n
  hn := P.hn
  pts i := hypCoord₁ (P.pts i)
  pts_zero := congrArg hypCoord₁ P.pts_zero
  pts_last := congrArg hypCoord₁ P.pts_last
  strictMono := P.strictMono_coord₁

/-- Subinterval count of `DPartition.coordPartition₁`. -/
@[simp] theorem coordPartition₁_n (P : DPartition α β) : P.coordPartition₁.n = P.n := rfl

/-- Point evaluation of `DPartition.coordPartition₁`. -/
theorem coordPartition₁_pts (P : DPartition α β) (i : Fin (P.n + 1)) :
    P.coordPartition₁.pts i = hypCoord₁ (P.pts i) := rfl

/-- Second idempotent coordinate projection of a hyperbolic partition `P : DPartition α β`. -/
@[expose] def coordPartition₂ (P : DPartition α β) :
    RealPartition (hypCoord₂ α) (hypCoord₂ β) where
  n := P.n
  hn := P.hn
  pts i := hypCoord₂ (P.pts i)
  pts_zero := congrArg hypCoord₂ P.pts_zero
  pts_last := congrArg hypCoord₂ P.pts_last
  strictMono := P.strictMono_coord₂

/-- Subinterval count of `DPartition.coordPartition₂`. -/
@[simp] theorem coordPartition₂_n (P : DPartition α β) : P.coordPartition₂.n = P.n := rfl

/-- Point evaluation of `DPartition.coordPartition₂`. -/
theorem coordPartition₂_pts (P : DPartition α β) (i : Fin (P.n + 1)) :
    P.coordPartition₂.pts i = hypCoord₂ (P.pts i) := rfl

/-- Pair two real partitions of equal subinterval count into a hyperbolic partition. -/
@[expose] def ofRealPartitions (P₁ : RealPartition (hypCoord₁ α) (hypCoord₁ β))
    (P₂ : RealPartition (hypCoord₂ α) (hypCoord₂ β)) (hn : P₁.n = P₂.n) :
    DPartition α β where
  n := P₁.n
  hn := P₁.hn
  pts i := P₁.pts i • dE₁ + P₂.pts (i.cast (congrArg (· + 1) hn)) • dE₂
  pts_zero := by
    rw [P₁.pts_zero]
    have h0 : (0 : Fin (P₁.n + 1)).cast (congrArg (· + 1) hn) = 0 := rfl
    rw [h0, P₂.pts_zero, hypCoord_decomp]
  pts_last := by
    rw [P₁.pts_last]
    have hl : (Fin.last P₁.n).cast (congrArg (· + 1) hn) = Fin.last P₂.n := Fin.ext hn
    rw [hl, P₂.pts_last, hypCoord_decomp]
  step_mem_dStrongPos k := by
    rw [mem_dStrongPos_iff]
    refine ⟨?_, ?_⟩
    · simp only [hypCoord₁_sub, hypCoord₁_add, hypCoord₁_smul, hypCoord₁_dE₁, hypCoord₁_dE₂,
        mul_one, mul_zero, add_zero, sub_pos]
      exact P₁.pts_castSucc_lt_succ k
    · simp only [hypCoord₂_sub, hypCoord₂_add, hypCoord₂_smul, hypCoord₂_dE₁, hypCoord₂_dE₂,
        mul_one, mul_zero, zero_add, sub_pos]
      have hcast : (k.succ.cast (congrArg (· + 1) hn)) = (k.cast hn).succ := Fin.ext rfl
      have hcast0 : (k.castSucc.cast (congrArg (· + 1) hn)) = (k.cast hn).castSucc := Fin.ext rfl
      rw [hcast, hcast0]
      exact P₂.pts_castSucc_lt_succ (k.cast hn)

/-- Subinterval count of `DPartition.ofRealPartitions`. -/
@[simp] theorem ofRealPartitions_n (P₁ : RealPartition (hypCoord₁ α) (hypCoord₁ β))
    (P₂ : RealPartition (hypCoord₂ α) (hypCoord₂ β)) (hn : P₁.n = P₂.n) :
    (ofRealPartitions P₁ P₂ hn).n = P₁.n := rfl

/-- Point evaluation of `DPartition.ofRealPartitions`. -/
theorem ofRealPartitions_pts (P₁ : RealPartition (hypCoord₁ α) (hypCoord₁ β))
    (P₂ : RealPartition (hypCoord₂ α) (hypCoord₂ β)) (hn : P₁.n = P₂.n)
    (i : Fin (P₁.n + 1)) :
    (ofRealPartitions P₁ P₂ hn).pts i =
      P₁.pts i • dE₁ + P₂.pts (i.cast (congrArg (· + 1) hn)) • dE₂ := rfl

private theorem realPartition_mesh_eq_of_pts_eq {a b : ℝ} (P Q : RealPartition a b)
    (hn : P.n = Q.n) (hpts : ∀ i : Fin (P.n + 1), P.pts i = Q.pts (i.cast (congrArg (· + 1) hn))) :
    P.mesh = Q.mesh := by
  rw [RealPartition.mesh_def, RealPartition.mesh_def]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun k _ ↦ ?_
    have h1 := hpts k.succ
    have h2 := hpts k.castSucc
    have hc1 : (k.succ.cast (congrArg (· + 1) hn)) = (k.cast hn).succ := Fin.ext rfl
    have hc2 : (k.castSucc.cast (congrArg (· + 1) hn)) = (k.cast hn).castSucc := Fin.ext rfl
    rw [h1, h2, hc1, hc2]
    exact Finset.le_sup' (f := fun j : Fin Q.n ↦ Q.pts j.succ - Q.pts j.castSucc)
      (Finset.mem_univ (k.cast hn))
  · refine Finset.sup'_le _ _ fun j _ ↦ ?_
    have h1 := hpts (j.cast hn.symm).succ
    have h2 := hpts (j.cast hn.symm).castSucc
    have hc1 : ((j.cast hn.symm).succ.cast (congrArg (· + 1) hn)) = j.succ := Fin.ext rfl
    have hc2 : ((j.cast hn.symm).castSucc.cast (congrArg (· + 1) hn)) = j.castSucc := Fin.ext rfl
    rw [hc1] at h1; rw [hc2] at h2
    rw [← h1, ← h2]
    exact Finset.le_sup' (f := fun k : Fin P.n ↦ P.pts k.succ - P.pts k.castSucc)
      (Finset.mem_univ (j.cast hn.symm))

/-- First coordinate mesh of `DPartition.ofRealPartitions`. -/
theorem ofRealPartitions_coordPartition₁_mesh (P₁ : RealPartition (hypCoord₁ α) (hypCoord₁ β))
    (P₂ : RealPartition (hypCoord₂ α) (hypCoord₂ β)) (hn : P₁.n = P₂.n) :
    (ofRealPartitions P₁ P₂ hn).coordPartition₁.mesh = P₁.mesh := by
  have hn1 : (ofRealPartitions P₁ P₂ hn).coordPartition₁.n = P₁.n := rfl
  exact realPartition_mesh_eq_of_pts_eq _ _ hn1 fun i ↦ by
    dsimp only [coordPartition₁, ofRealPartitions]
    simp only [hypCoord₁_add, hypCoord₁_smul, hypCoord₁_dE₁, mul_one, hypCoord₁_dE₂, mul_zero,
      add_zero]
    rfl

/-- Second coordinate mesh of `DPartition.ofRealPartitions`. -/
theorem ofRealPartitions_coordPartition₂_mesh (P₁ : RealPartition (hypCoord₁ α) (hypCoord₁ β))
    (P₂ : RealPartition (hypCoord₂ α) (hypCoord₂ β)) (hn : P₁.n = P₂.n) :
    (ofRealPartitions P₁ P₂ hn).coordPartition₂.mesh = P₂.mesh := by
  have hn2 : (ofRealPartitions P₁ P₂ hn).coordPartition₂.n = P₂.n := hn
  exact realPartition_mesh_eq_of_pts_eq _ _ hn2 fun i ↦ by
    dsimp only [coordPartition₂, ofRealPartitions]
    simp only [hypCoord₂_add, hypCoord₂_smul, hypCoord₂_dE₁, mul_zero, hypCoord₂_dE₂, mul_one,
      zero_add]

/-- First coordinate of `dMesh P` equals the real mesh of `P.coordPartition₁`. -/
theorem hypCoord₁_dMesh_eq_mesh (P : DPartition α β) :
    hypCoord₁ (dMesh P) = P.coordPartition₁.mesh := by
  rw [hypCoord₁_dMesh, RealPartition.mesh_def]
  have hne : Nonempty (Fin P.n) := ⟨⟨0, P.hn⟩⟩
  apply le_antisymm
  · refine ciSup_le fun k ↦ ?_
    exact Finset.le_sup' (f := fun k : Fin P.n ↦
      P.coordPartition₁.pts k.succ - P.coordPartition₁.pts k.castSucc) (Finset.mem_univ k)
  · refine Finset.sup'_le _ _ fun k _ ↦ ?_
    exact le_ciSup
      (f := fun k : Fin P.n ↦ P.coordPartition₁.pts k.succ - P.coordPartition₁.pts k.castSucc)
      (Set.finite_range _).bddAbove k

/-- Second coordinate of `dMesh P` equals the real mesh of `P.coordPartition₂`. -/
theorem hypCoord₂_dMesh_eq_mesh (P : DPartition α β) :
    hypCoord₂ (dMesh P) = P.coordPartition₂.mesh := by
  rw [hypCoord₂_dMesh, RealPartition.mesh_def]
  have hne : Nonempty (Fin P.n) := ⟨⟨0, P.hn⟩⟩
  apply le_antisymm
  · refine ciSup_le fun k ↦ ?_
    exact Finset.le_sup' (f := fun k : Fin P.n ↦
      P.coordPartition₂.pts k.succ - P.coordPartition₂.pts k.castSucc) (Finset.mem_univ k)
  · refine Finset.sup'_le _ _ fun k _ ↦ ?_
    exact le_ciSup
      (f := fun k : Fin P.n ↦ P.coordPartition₂.pts k.succ - P.coordPartition₂.pts k.castSucc)
      (Set.finite_range _).bddAbove k

/-- Index embedding of `P` into a refinement `Q` (`P.support ⊆ Q.support`). -/
def embedIdx {P Q : DPartition α β} (h : P.support ⊆ Q.support)
    (i : Fin (P.n + 1)) : Fin (Q.n + 1) :=
  (Finset.mem_image.mp (h (Finset.mem_image_of_mem P.pts (Finset.mem_univ i)))).choose

/-- Point compatibility of `DPartition.embedIdx`. -/
theorem pts_embedIdx {P Q : DPartition α β} (h : P.support ⊆ Q.support)
    (i : Fin (P.n + 1)) : Q.pts (embedIdx h i) = P.pts i :=
  (Finset.mem_image.mp (h (Finset.mem_image_of_mem P.pts (Finset.mem_univ i)))).choose_spec.2

/-- Strict monotonicity of `DPartition.embedIdx`. -/
theorem strictMono_embedIdx {P Q : DPartition α β} (h : P.support ⊆ Q.support) :
    StrictMono (embedIdx h) := fun _ _ hij ↦
  Q.strictMono_coord₁.lt_iff_lt.mp (by
    rw [pts_embedIdx, pts_embedIdx]
    exact P.strictMono_coord₁ hij)

/-- `DPartition.embedIdx` maps `0` to `0`. -/
theorem embedIdx_zero {P Q : DPartition α β} (h : P.support ⊆ Q.support) :
    embedIdx h 0 = 0 :=
  Q.pts_injective (by rw [pts_embedIdx, P.pts_zero, Q.pts_zero])

/-- `DPartition.embedIdx` maps `Fin.last P.n` to `Fin.last Q.n`. -/
theorem embedIdx_last {P Q : DPartition α β} (h : P.support ⊆ Q.support) :
    embedIdx h (Fin.last P.n) = Fin.last Q.n :=
  Q.pts_injective (by rw [pts_embedIdx, P.pts_last, Q.pts_last])

end DPartition

/-- Hyperbolic polygonal variation `v(Γ; P) = ∑ k, |Γ(ζ_{k+1}) - Γ(ζ_k)|_𝔻`. -/
@[expose] def dPartVar (Γ : Hyperbolic → Bicomplex) {α β : Hyperbolic}
    (P : DPartition α β) : Hyperbolic :=
  ∑ k : Fin P.n, dModulus (Γ (P.pts k.succ) - Γ (P.pts k.castSucc))

/-- Unfolding formula for `dPartVar`. -/
theorem dPartVar_def (Γ : Hyperbolic → Bicomplex) {α β : Hyperbolic} (P : DPartition α β) :
    dPartVar Γ P = ∑ k : Fin P.n, dModulus (Γ (P.pts k.succ) - Γ (P.pts k.castSucc)) := rfl

/-- `dPartVar Γ P` is `𝔻`-nonnegative (`0 ≤ dPartVar Γ P`). -/
theorem dPartVar_nonneg (Γ : Hyperbolic → Bicomplex) {α β : Hyperbolic} (P : DPartition α β) :
    0 ≤ dPartVar Γ P :=
  Finset.sum_nonneg fun _ _ ↦ dModulus_nonneg _

/-- `dPartVar Γ P` belongs to `𝔻⁺`. -/
theorem dPartVar_mem_dNonneg (Γ : Hyperbolic → Bicomplex) {α β : Hyperbolic} (P : DPartition α β) :
    dPartVar Γ P ∈ dNonneg :=
  (zero_le_iff_mem_dNonneg _).mp (dPartVar_nonneg Γ P)

/-- Idempotent coordinate decomposition of `dPartVar` for product-type functions. -/
theorem dPartVar_mkProductHypFun (γ₁ γ₂ : ℝ → ℂ) {α β : Hyperbolic} (P : DPartition α β) :
    dPartVar (mkProductHypFun γ₁ γ₂) P =
      realPartVar γ₁ P.coordPartition₁ • dE₁ + realPartVar γ₂ P.coordPartition₂ • dE₂ := by
  apply ext_hypCoord
  · simp [dPartVar_def, realPartVar_def, DPartition.coordPartition₁]
  · simp [dPartVar_def, realPartVar_def, DPartition.coordPartition₂]

/-- `dPartVar` on `DPartition.ofRealPartitions P₁ P₂ hn`. -/
theorem dPartVar_ofRealPartitions (γ₁ γ₂ : ℝ → ℂ) {α β : Hyperbolic}
    (P₁ : RealPartition (hypCoord₁ α) (hypCoord₁ β))
    (P₂ : RealPartition (hypCoord₂ α) (hypCoord₂ β)) (hn : P₁.n = P₂.n) :
    dPartVar (mkProductHypFun γ₁ γ₂) (DPartition.ofRealPartitions P₁ P₂ hn) =
      realPartVar γ₁ P₁ • dE₁ + realPartVar γ₂ P₂ • dE₂ := by
  apply ext_hypCoord
  · simp [dPartVar_def, realPartVar_def, DPartition.ofRealPartitions]
  · simp only [dPartVar_def, hypCoord₂_sum, hypCoord₂_dModulus, bcCoord₂_sub,
      bcCoord₂_mkProductHypFun, DPartition.ofRealPartitions, hypCoord₂_add, hypCoord₂_smul,
      hypCoord₂_dE₁, mul_zero, hypCoord₂_dE₂, mul_one, zero_add, realPartVar_def]
    refine Finset.sum_bij (fun (k : Fin P₁.n) _ ↦ k.cast hn)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a₁ _ a₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin P₂.n → ℕ) h))
      (fun b _ ↦ ⟨b.cast hn.symm, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun k _ ↦ ?_)
    have h1 : (k.succ.cast (congrArg (· + 1) hn)) = (k.cast hn).succ := Fin.ext rfl
    have h0 : (k.castSucc.cast (congrArg (· + 1) hn)) = (k.cast hn).castSucc := Fin.ext rfl
    rw [h1, h0]

/-- Predicate asserting that `Γ : Hyperbolic → Bicomplex` is of `𝔻`-bounded variation on
`[α, β]_𝔻`. -/
@[expose] def IsDBoundedVariation (Γ : Hyperbolic → Bicomplex) (α β : Hyperbolic) : Prop :=
  ∃ M ∈ dNonneg, ∀ P : DPartition α β, dPartVar Γ P ≤ M

/-- Total `𝔻`-variation `V(Γ) = sup_𝔻 {v(Γ; P) | P}` of `Γ` on `[α, β]_𝔻`. -/
@[expose] def dTotalVariation (Γ : Hyperbolic → Bicomplex) (α β : Hyperbolic) : Hyperbolic :=
  dSup (Set.range (dPartVar Γ : DPartition α β → Hyperbolic))

/-- Unfolding formula for `dTotalVariation`. -/
theorem dTotalVariation_def (Γ : Hyperbolic → Bicomplex) (α β : Hyperbolic) :
    dTotalVariation Γ α β =
      dSup (Set.range (dPartVar Γ : DPartition α β → Hyperbolic)) := rfl

/-- Every partition variation is bounded above by `dTotalVariation Γ α β`. -/
theorem dPartVar_le_dTotalVariation {Γ : Hyperbolic → Bicomplex} {α β : Hyperbolic}
    (hΓ : IsDBoundedVariation Γ α β) (P : DPartition α β) :
    dPartVar Γ P ≤ dTotalVariation Γ α β := by
  rcases hΓ with ⟨M, _, hM⟩
  refine le_dSup ⟨hypCoord₁ M, ?_⟩ ⟨hypCoord₂ M, ?_⟩ (Set.mem_range_self P)
  · intro x hx
    rw [hypSetProj₁_eq_image] at hx
    rcases hx with ⟨_, ⟨Q, rfl⟩, rfl⟩
    exact ((le_iff_hypCoord _ _).mp (hM Q)).1
  · intro x hx
    rw [hypSetProj₂_eq_image] at hx
    rcases hx with ⟨_, ⟨Q, rfl⟩, rfl⟩
    exact ((le_iff_hypCoord _ _).mp (hM Q)).2

/-- `dTotalVariation Γ α β ≤ M` whenever `M` bounds `dPartVar Γ P` for all partitions `P`. -/
theorem dTotalVariation_le {Γ : Hyperbolic → Bicomplex} {α β M : Hyperbolic}
    (hαβ : IsNondegenerateDInterval α β) (hM : ∀ P : DPartition α β, dPartVar Γ P ≤ M) :
    dTotalVariation Γ α β ≤ M :=
  dSup_le ⟨dPartVar Γ (DPartition.twoPoint hαβ), Set.mem_range_self _⟩
    (Set.forall_mem_range.mpr hM)

/-- `0 ≤ dTotalVariation Γ α β` on nondegenerate `[α, β]_𝔻` for functions of `𝔻`-bounded
variation. -/
theorem dTotalVariation_nonneg {Γ : Hyperbolic → Bicomplex} {α β : Hyperbolic}
    (hαβ : IsNondegenerateDInterval α β) (hΓ : IsDBoundedVariation Γ α β) :
    0 ≤ dTotalVariation Γ α β :=
  (dPartVar_nonneg Γ (DPartition.twoPoint hαβ)).trans (dPartVar_le_dTotalVariation hΓ _)

/-- Refining a hyperbolic partition `P ⊆ Q` increases or preserves polygonal variation `v(Γ; P)`. -/
theorem dPartVar_mono (Γ : Hyperbolic → Bicomplex) {α β : Hyperbolic}
    {P Q : DPartition α β} (h : P.support ⊆ Q.support) :
    dPartVar Γ P ≤ dPartVar Γ Q := by
  let emb := DPartition.embedIdx h
  have hemb_mono : StrictMono emb := DPartition.strictMono_embedIdx h
  let ψ : ℕ → Hyperbolic := fun m ↦
    if hm : m < Q.n then dModulus (Γ (Q.pts ⟨m + 1, Nat.succ_lt_succ hm⟩) -
      Γ (Q.pts ⟨m, Nat.lt_succ_of_lt hm⟩)) else 0
  have hQ_eq : dPartVar Γ Q = ∑ m ∈ Finset.Ico 0 Q.n, ψ m := by
    rw [dPartVar_def, Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [ψ, j.2, ↓reduceDIte]; rfl
  let idx : ℕ → ℕ := fun r ↦ if hr : r < P.n + 1 then (emb ⟨r, hr⟩).1 else Q.n
  have hidx_eq : ∀ i : Fin (P.n + 1), idx i.1 = (emb i).1 := fun i ↦ by
    simp only [idx, i.2, ↓reduceDIte]
  have hidx_mono : ∀ r < P.n, idx r ≤ idx (r + 1) := fun r hr ↦ by
    have e0 : idx r = (emb (⟨r, hr⟩ : Fin P.n).castSucc).1 := hidx_eq (⟨r, hr⟩ : Fin P.n).castSucc
    have e1 : idx (r + 1) = (emb (⟨r, hr⟩ : Fin P.n).succ).1 := hidx_eq (⟨r, hr⟩ : Fin P.n).succ
    rw [e0, e1]; exact le_of_lt (hemb_mono Fin.castSucc_lt_succ)
  have hchain : ∀ r ≤ P.n, ∑ m ∈ Finset.Ico 0 (idx r), ψ m =
      ∑ s ∈ Finset.range r, ∑ m ∈ Finset.Ico (idx s) (idx (s + 1)), ψ m := fun r hr ↦ by
    induction r with
    | zero =>
      have hz : idx 0 = 0 := (hidx_eq 0).trans (congrArg Fin.val (DPartition.embedIdx_zero h))
      simp [hz]
    | succ r ih =>
      rw [Finset.sum_range_succ, ← ih (le_of_lt hr),
        Finset.sum_Ico_consecutive ψ (Nat.zero_le _) (hidx_mono r hr)]
  have hmain := hchain P.n le_rfl
  have hlast : idx P.n = Q.n :=
    (hidx_eq (Fin.last P.n)).trans (congrArg Fin.val (DPartition.embedIdx_last h))
  rw [hlast] at hmain
  rw [dPartVar_def, hQ_eq, hmain, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hk0 : idx k.1 = (emb k.castSucc).1 := hidx_eq k.castSucc
  have hk1 : idx (k.1 + 1) = (emb k.succ).1 := hidx_eq k.succ
  rw [hk0, hk1]
  let u : ℕ → Bicomplex := fun m ↦ if hm : m < Q.n + 1 then Γ (Q.pts ⟨m, hm⟩) else 0
  have hu : ∀ i : Fin (Q.n + 1), u i.1 = Γ (Q.pts i) := fun i ↦ by
    simp only [u, i.2, ↓reduceDIte]
  have hle : (emb k.castSucc).1 ≤ (emb k.succ).1 :=
    le_of_lt (hemb_mono Fin.castSucc_lt_succ)
  have htel : Γ (P.pts k.succ) - Γ (P.pts k.castSucc) =
      ∑ m ∈ Finset.Ico (emb k.castSucc).1 (emb k.succ).1, (u (m + 1) - u m) := by
    rw [Finset.sum_Ico_eq_sub _ hle, Finset.sum_range_sub, Finset.sum_range_sub,
      hu (emb k.succ), hu (emb k.castSucc), DPartition.pts_embedIdx, DPartition.pts_embedIdx]
    abel
  rw [htel]
  refine (dModulus_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  have hmQ : m < Q.n := lt_of_lt_of_le (Finset.mem_Ico.mp hm).2
    (Nat.le_of_lt_succ (emb k.succ).2)
  have hψm : ψ m = dModulus (Γ (Q.pts ⟨m + 1, Nat.succ_lt_succ hmQ⟩) -
      Γ (Q.pts ⟨m, Nat.lt_succ_of_lt hmQ⟩)) := by simp only [ψ, hmQ, ↓reduceDIte]
  have hu1 : u (m + 1) = Γ (Q.pts ⟨m + 1, Nat.succ_lt_succ hmQ⟩) := hu ⟨m + 1, Nat.succ_lt_succ hmQ⟩
  have hu0 : u m = Γ (Q.pts ⟨m, Nat.lt_succ_of_lt hmQ⟩) := hu ⟨m, Nat.lt_succ_of_lt hmQ⟩
  rw [hψm, hu1, hu0]

/-- Bicomplex linear combinations `a * Γ + b * Λ` preserve `𝔻`-bounded variation. -/
theorem isDBoundedVariation_add_smul {Γ Λ : Hyperbolic → Bicomplex} {α β : Hyperbolic}
    (hαβ : IsNondegenerateDInterval α β)
    (hΓ : IsDBoundedVariation Γ α β) (hΛ : IsDBoundedVariation Λ α β) (a b : Bicomplex) :
    IsDBoundedVariation (fun τ ↦ a * Γ τ + b * Λ τ) α β := by
  refine ⟨dModulus a * dTotalVariation Γ α β + dModulus b * dTotalVariation Λ α β,
    (zero_le_iff_mem_dNonneg _).mp
      (add_nonneg (mul_nonneg (dModulus_nonneg a) (dTotalVariation_nonneg hαβ hΓ))
        (mul_nonneg (dModulus_nonneg b) (dTotalVariation_nonneg hαβ hΛ))), fun P ↦ ?_⟩
  calc
    dPartVar (fun τ ↦ a * Γ τ + b * Λ τ) P =
        ∑ k : Fin P.n, dModulus (a * (Γ (P.pts k.succ) - Γ (P.pts k.castSucc)) +
          b * (Λ (P.pts k.succ) - Λ (P.pts k.castSucc))) := by
      refine Finset.sum_congr rfl fun k _ ↦ congrArg dModulus (by ring)
    _ ≤ ∑ k : Fin P.n, (dModulus a * dModulus (Γ (P.pts k.succ) - Γ (P.pts k.castSucc)) +
          dModulus b * dModulus (Λ (P.pts k.succ) - Λ (P.pts k.castSucc))) :=
      Finset.sum_le_sum fun k _ ↦ (dModulus_add_le _ _).trans
        (Hyperbolic.add_le_add (by rw [dModulus_mul]) (by rw [dModulus_mul]))
    _ = dModulus a * dPartVar Γ P + dModulus b * dPartVar Λ P := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, dPartVar_def, dPartVar_def]
    _ ≤ dModulus a * dTotalVariation Γ α β + dModulus b * dTotalVariation Λ α β :=
      Hyperbolic.add_le_add
        (Hyperbolic.mul_le_mul_of_nonneg_left
          (dPartVar_le_dTotalVariation hΓ P) (dModulus_nonneg a))
        (Hyperbolic.mul_le_mul_of_nonneg_left
          (dPartVar_le_dTotalVariation hΛ P) (dModulus_nonneg b))

/-- Sublinearity of total `𝔻`-variation: `V(a * Γ + b * Λ) ≤_𝔻 |a|_𝔻 V(Γ) + |b|_𝔻 V(Λ)`. -/
theorem dTotalVariation_add_smul_le {Γ Λ : Hyperbolic → Bicomplex} {α β : Hyperbolic}
    (hαβ : IsNondegenerateDInterval α β)
    (hΓ : IsDBoundedVariation Γ α β) (hΛ : IsDBoundedVariation Λ α β) (a b : Bicomplex) :
    dTotalVariation (fun τ ↦ a * Γ τ + b * Λ τ) α β ≤
      dModulus a * dTotalVariation Γ α β + dModulus b * dTotalVariation Λ α β := by
  refine dTotalVariation_le hαβ fun P ↦ ?_
  calc
    dPartVar (fun τ ↦ a * Γ τ + b * Λ τ) P =
        ∑ k : Fin P.n, dModulus (a * (Γ (P.pts k.succ) - Γ (P.pts k.castSucc)) +
          b * (Λ (P.pts k.succ) - Λ (P.pts k.castSucc))) := by
      refine Finset.sum_congr rfl fun k _ ↦ congrArg dModulus (by ring)
    _ ≤ ∑ k : Fin P.n, (dModulus a * dModulus (Γ (P.pts k.succ) - Γ (P.pts k.castSucc)) +
          dModulus b * dModulus (Λ (P.pts k.succ) - Λ (P.pts k.castSucc))) :=
      Finset.sum_le_sum fun k _ ↦ (dModulus_add_le _ _).trans
        (Hyperbolic.add_le_add (by rw [dModulus_mul]) (by rw [dModulus_mul]))
    _ = dModulus a * dPartVar Γ P + dModulus b * dPartVar Λ P := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, dPartVar_def, dPartVar_def]
    _ ≤ dModulus a * dTotalVariation Γ α β + dModulus b * dTotalVariation Λ α β :=
      Hyperbolic.add_le_add
        (Hyperbolic.mul_le_mul_of_nonneg_left
          (dPartVar_le_dTotalVariation hΓ P) (dModulus_nonneg a))
        (Hyperbolic.mul_le_mul_of_nonneg_left
          (dPartVar_le_dTotalVariation hΛ P) (dModulus_nonneg b))

/-- A product-type function `γ₁ e₁ + γ₂ e₂` on `[α, β]_𝔻` has `𝔻`-bounded variation iff `γ₁, γ₂`
have bounded variation on `[α₁, β₁]` and `[α₂, β₂]`. -/
theorem isDBoundedVariation_iff_components (γ₁ γ₂ : ℝ → ℂ) {α β : Hyperbolic}
    (hαβ : IsNondegenerateDInterval α β) :
    IsDBoundedVariation (mkProductHypFun γ₁ γ₂) α β ↔
      BoundedVariationOn γ₁ (Set.Icc (hypCoord₁ α) (hypCoord₁ β)) ∧
        BoundedVariationOn γ₂ (Set.Icc (hypCoord₂ α) (hypCoord₂ β)) := by
  have hlt := (isNondegenerateDInterval_iff α β).mp hαβ
  rw [← bddAbove_range_realPartVar_iff hlt.1, ← bddAbove_range_realPartVar_iff hlt.2]
  constructor
  · rintro ⟨M, _, hM⟩
    refine ⟨⟨hypCoord₁ M, ?_⟩, ⟨hypCoord₂ M, ?_⟩⟩
    · rintro _ ⟨P₁, rfl⟩
      let P₂₀ := RealPartition.uniform hlt.2 1 le_rfl
      obtain ⟨P₁', hP₁'n, hP₁'sub⟩ := P₁.refineToLength (le_max_left P₁.n P₂₀.n)
      obtain ⟨P₂', hP₂'n, _⟩ := P₂₀.refineToLength (le_max_right P₁.n P₂₀.n)
      let P := DPartition.ofRealPartitions P₁' P₂' (hP₁'n.trans hP₂'n.symm)
      have hle := ((le_iff_hypCoord _ _).mp (hM P)).1
      rw [dPartVar_ofRealPartitions] at hle
      simp only [hypCoord₁_add, hypCoord₁_smul, hypCoord₁_dE₁, mul_one, hypCoord₁_dE₂, mul_zero,
        add_zero] at hle
      exact (realPartVar_mono hP₁'sub).trans hle
    · rintro _ ⟨P₂, rfl⟩
      let P₁₀ := RealPartition.uniform hlt.1 1 le_rfl
      obtain ⟨P₁', hP₁'n, _⟩ := P₁₀.refineToLength (le_max_left P₁₀.n P₂.n)
      obtain ⟨P₂', hP₂'n, hP₂'sub⟩ := P₂.refineToLength (le_max_right P₁₀.n P₂.n)
      let P := DPartition.ofRealPartitions P₁' P₂' (hP₁'n.trans hP₂'n.symm)
      have hle := ((le_iff_hypCoord _ _).mp (hM P)).2
      rw [dPartVar_ofRealPartitions] at hle
      simp only [hypCoord₂_add, hypCoord₂_smul, hypCoord₂_dE₁, mul_zero, hypCoord₂_dE₂, mul_one,
        zero_add] at hle
      exact (realPartVar_mono hP₂'sub).trans hle
  · rintro ⟨⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩⟩
    let P₁₀ := RealPartition.uniform hlt.1 1 le_rfl
    let P₂₀ := RealPartition.uniform hlt.2 1 le_rfl
    have hM₁_nn : 0 ≤ M₁ := (realPartVar_nonneg γ₁ P₁₀).trans (hM₁ (Set.mem_range_self P₁₀))
    have hM₂_nn : 0 ≤ M₂ := (realPartVar_nonneg γ₂ P₂₀).trans (hM₂ (Set.mem_range_self P₂₀))
    refine ⟨M₁ • dE₁ + M₂ • dE₂, by simp [hM₁_nn, hM₂_nn], fun P ↦ ?_⟩
    rw [dPartVar_mkProductHypFun, le_iff_hypCoord]
    simp only [hypCoord₁_add, hypCoord₁_smul, hypCoord₁_dE₁, mul_one, hypCoord₁_dE₂, mul_zero,
      add_zero, hypCoord₂_add, hypCoord₂_smul, hypCoord₂_dE₁, hypCoord₂_dE₂, zero_add]
    exact ⟨hM₁ (Set.mem_range_self P.coordPartition₁), hM₂ (Set.mem_range_self P.coordPartition₂)⟩

/-- Idempotent decomposition of total `𝔻`-variation:
`V(γ₁ e₁ + γ₂ e₂) = V(γ₁) e₁ + V(γ₂) e₂`. -/
theorem dTotalVariation_eq_components (γ₁ γ₂ : ℝ → ℂ) {α β : Hyperbolic}
    (hαβ : IsNondegenerateDInterval α β)
    (hγ₁ : BoundedVariationOn γ₁ (Set.Icc (hypCoord₁ α) (hypCoord₁ β)))
    (hγ₂ : BoundedVariationOn γ₂ (Set.Icc (hypCoord₂ α) (hypCoord₂ β))) :
    dTotalVariation (mkProductHypFun γ₁ γ₂) α β =
      (eVariationOn γ₁ (Set.Icc (hypCoord₁ α) (hypCoord₁ β))).toReal • dE₁ +
        (eVariationOn γ₂ (Set.Icc (hypCoord₂ α) (hypCoord₂ β))).toReal • dE₂ := by
  have hlt := (isNondegenerateDInterval_iff α β).mp hαβ
  have hbv : IsDBoundedVariation (mkProductHypFun γ₁ γ₂) α β :=
    (isDBoundedVariation_iff_components γ₁ γ₂ hαβ).mpr ⟨hγ₁, hγ₂⟩
  apply le_antisymm
  · refine dTotalVariation_le hαβ fun P ↦ ?_
    rw [dPartVar_mkProductHypFun, le_iff_hypCoord]
    simp only [hypCoord₁_add, hypCoord₁_smul, hypCoord₁_dE₁, mul_one, hypCoord₁_dE₂, mul_zero,
      add_zero, hypCoord₂_add, hypCoord₂_smul, hypCoord₂_dE₁, hypCoord₂_dE₂, zero_add]
    exact ⟨realPartVar_le_toReal_eVariationOn hγ₁ P.coordPartition₁,
      realPartVar_le_toReal_eVariationOn hγ₂ P.coordPartition₂⟩
  · rw [← sSup_range_realPartVar_eq hlt.1 hγ₁, ← sSup_range_realPartVar_eq hlt.2 hγ₂,
      le_iff_hypCoord]
    simp only [hypCoord₁_add, hypCoord₁_smul, hypCoord₁_dE₁, mul_one, hypCoord₁_dE₂, mul_zero,
      add_zero, hypCoord₂_add, hypCoord₂_smul, hypCoord₂_dE₁, hypCoord₂_dE₂, zero_add]
    refine ⟨csSup_le ⟨_, Set.mem_range_self (RealPartition.uniform hlt.1 1 le_rfl)⟩ ?_,
      csSup_le ⟨_, Set.mem_range_self (RealPartition.uniform hlt.2 1 le_rfl)⟩ ?_⟩
    · rintro _ ⟨P₁, rfl⟩
      let P₂₀ := RealPartition.uniform hlt.2 1 le_rfl
      obtain ⟨P₁', hP₁'n, hP₁'sub⟩ := P₁.refineToLength (le_max_left P₁.n P₂₀.n)
      obtain ⟨P₂', hP₂'n, _⟩ := P₂₀.refineToLength (le_max_right P₁.n P₂₀.n)
      let P := DPartition.ofRealPartitions P₁' P₂' (hP₁'n.trans hP₂'n.symm)
      have hle := ((le_iff_hypCoord _ _).mp (dPartVar_le_dTotalVariation hbv P)).1
      rw [dPartVar_ofRealPartitions] at hle
      simp only [hypCoord₁_add, hypCoord₁_smul, hypCoord₁_dE₁, mul_one, hypCoord₁_dE₂, mul_zero,
        add_zero] at hle
      exact (realPartVar_mono hP₁'sub).trans hle
    · rintro _ ⟨P₂, rfl⟩
      let P₁₀ := RealPartition.uniform hlt.1 1 le_rfl
      obtain ⟨P₁', hP₁'n, _⟩ := P₁₀.refineToLength (le_max_left P₁₀.n P₂.n)
      obtain ⟨P₂', hP₂'n, hP₂'sub⟩ := P₂.refineToLength (le_max_right P₁₀.n P₂.n)
      let P := DPartition.ofRealPartitions P₁' P₂' (hP₁'n.trans hP₂'n.symm)
      have hle := ((le_iff_hypCoord _ _).mp (dPartVar_le_dTotalVariation hbv P)).2
      rw [dPartVar_ofRealPartitions] at hle
      simp only [hypCoord₂_add, hypCoord₂_smul, hypCoord₂_dE₁, mul_zero, hypCoord₂_dE₂, mul_one,
        zero_add] at hle
      exact (realPartVar_mono hP₂'sub).trans hle

attribute [nolint defsWithUnderscore] DPartition.coordPartition₁ DPartition.coordPartition₂
  DPartition.ofRealPartitions DPartition.embedIdx dPartVar IsDBoundedVariation dTotalVariation

end Papers.arxiv_2207_08354

end
