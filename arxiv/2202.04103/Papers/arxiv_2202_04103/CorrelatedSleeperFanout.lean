module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Gitton, "Outer approximations of
   classical multi-network correlations", arXiv:2202.04103 (v1),
   https://arxiv.org/abs/2202.04103. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2202_04103.NetworkDefs
public import Papers.arxiv_2202_04103.PostselectedInflationDefs
public import Papers.arxiv_2202_04103.PostselectedInflationMain
public import Papers.arxiv_2202_04103.CorrelatedSleeperOuterDefs

/-!
# Correlated Sleeper Problem: Fanout Inflation Equivalence

Formalizes the fanout inflation outer approximation $\mathcal{I}^{(s)}_{\mathrm{alt}}$ for the
Correlated Sleeper problem (`arXiv:2202.04103v1`, Section 8.2) and proves its equality with the
postselected inflation outer approximation $\mathcal{I}^{(s)}$ (`sleeperInfOuterSet`) under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_04103.sleeperFanoutAltSet`: the $S_4 \times S_4$-symmetric fanout
  inflation set $\mathcal{I}^{(s)}_{\mathrm{alt}}$ over `PMF BinaryMatrix4`.
- `Papers.arxiv_2202_04103.uniformPermute_map_proj1`–
  `Papers.arxiv_2202_04103.uniformPermute_map_proj4`: bridge identities showing that averaging
  `permuteMatrix σ π M` over `Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4)` and marginalizing onto
  each of the four hyperedges yields `scInfPMF1 M`–`scInfPMF4 M`.
- `Papers.arxiv_2202_04103.sleeperFanoutAltSet_eq_sleeperInfOuterSet`: equality
  $\mathcal{I}^{(s)}_{\mathrm{alt}} = \mathcal{I}^{(s)}$.

## Source correspondence

In `general_convex_out_approx.tex` (`arXiv:2202.04103v1`):
- Section 8.2 (, –
  ): `sleeperFanoutAltSet`,
  `sleeperFanoutAltSet_eq_sleeperInfOuterSet`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_04103

open scoped ENNReal
open Set

section FanoutInflationSet

/-- Alternative fanout inflation outer approximation $\mathcal{I}^{(s)}_{\mathrm{alt}}$ for the
Correlated Sleeper problem (, –
). -/
def sleeperFanoutAltSet : Set (PMF (Fin 2 × Fin 2) × PMF (Fin 2 × Fin 2)) :=
  {p | ∃ q : PMF BinaryMatrix4,
    (∀ σ π : Equiv.Perm (Fin 4), q.map (permuteMatrix σ π) = q) ∧
    q.map (fun a ↦ (a 0 0, a 0 1, a 1 2, a 1 3)) = targetInf1 p.1 ∧
    q.map (fun a ↦ (a 0 0, a 1 0, a 2 1, a 3 1)) = targetInf2 p.2 ∧
    q.map (fun a ↦ (a 0 0, a 1 1, a 2 2, a 3 3)) = targetInf3 ∧
    q.map (fun a ↦ (a 0 0, a 0 1, a 1 2, a 2 2, a 3 3)) = targetInf4 p.1 p.2}

/-- Definitional unfolding of `sleeperFanoutAltSet`. -/
theorem sleeperFanoutAltSet_def :
    sleeperFanoutAltSet =
      {p | ∃ q : PMF BinaryMatrix4,
        (∀ σ π : Equiv.Perm (Fin 4), q.map (permuteMatrix σ π) = q) ∧
        q.map (fun a ↦ (a 0 0, a 0 1, a 1 2, a 1 3)) = targetInf1 p.1 ∧
        q.map (fun a ↦ (a 0 0, a 1 0, a 2 1, a 3 1)) = targetInf2 p.2 ∧
        q.map (fun a ↦ (a 0 0, a 1 1, a 2 2, a 3 3)) = targetInf3 ∧
        q.map (fun a ↦ (a 0 0, a 0 1, a 1 2, a 2 2, a 3 3)) = targetInf4 p.1 p.2} := by
  rfl

/-- Characterization of membership in `sleeperFanoutAltSet`. -/
@[simp, grind =] theorem mem_sleeperFanoutAltSet_iff
    (p : PMF (Fin 2 × Fin 2) × PMF (Fin 2 × Fin 2)) :
    p ∈ sleeperFanoutAltSet ↔
      ∃ q : PMF BinaryMatrix4,
        (∀ σ π : Equiv.Perm (Fin 4), q.map (permuteMatrix σ π) = q) ∧
        q.map (fun a ↦ (a 0 0, a 0 1, a 1 2, a 1 3)) = targetInf1 p.1 ∧
        q.map (fun a ↦ (a 0 0, a 1 0, a 2 1, a 3 1)) = targetInf2 p.2 ∧
        q.map (fun a ↦ (a 0 0, a 1 1, a 2 2, a 3 3)) = targetInf3 ∧
        q.map (fun a ↦ (a 0 0, a 0 1, a 1 2, a 2 2, a 3 3)) = targetInf4 p.1 p.2 :=
  Iff.rfl

private lemma pmf_map_equiv_apply {α β : Type*} (q : PMF α) (e : α ≃ β) (b : β) :
    (q.map e) b = q (e.symm b) := by
  classical
  rw [PMF.map_apply]
  exact (tsum_eq_single (e.symm b) fun a ha ↦ by
    have hne : b ≠ e a := fun h ↦ ha (e.injective (by simp [h])); simp [hne]).trans (by simp)

private def permuteMatrixEquiv (σ π : Equiv.Perm (Fin 4)) : BinaryMatrix4 ≃ BinaryMatrix4 where
  toFun := permuteMatrix σ π
  invFun := permuteMatrix σ⁻¹ π⁻¹
  left_inv M := permuteMatrix_inv_cancel σ π M
  right_inv M := by simpa using permuteMatrix_inv_cancel σ⁻¹ π⁻¹ M

/-- Equivalence between pushforward $S_4 \times S_4$-invariance and the pointwise symmetry
`q (permuteMatrix σ π a) = q a`. -/
theorem pmf_map_permuteMatrix_eq_iff (q : PMF BinaryMatrix4) :
    (∀ σ π : Equiv.Perm (Fin 4), q.map (permuteMatrix σ π) = q) ↔
      ∀ σ π : Equiv.Perm (Fin 4), ∀ a : BinaryMatrix4, q (permuteMatrix σ π a) = q a := by
  constructor
  · intro h σ π a
    have hinv := congrArg (fun μ : PMF BinaryMatrix4 ↦ μ a) (h σ⁻¹ π⁻¹)
    change (q.map (permuteMatrixEquiv σ⁻¹ π⁻¹)) a = q a at hinv
    rw [pmf_map_equiv_apply] at hinv
    simpa [permuteMatrixEquiv] using hinv
  · intro h σ π
    ext a
    change (q.map (permuteMatrixEquiv σ π)) a = q a
    rw [pmf_map_equiv_apply]
    exact h σ⁻¹ π⁻¹ a

end FanoutInflationSet

section PermuteAveragingBridge

private lemma uniformFintype_map_equiv {α : Type*} [Fintype α] [Nonempty α] (e : α ≃ α) :
    (PMF.uniformFintype α).map e = PMF.uniformFintype α := by
  ext a
  rw [pmf_map_equiv_apply, PMF.uniformFintype_apply, PMF.uniformFintype_apply]

private lemma uniformFintype_prod {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] :
    PMF.uniformFintype (α × β) =
      (PMF.uniformFintype α).prod (PMF.uniformFintype β) := by
  ext ⟨a, b⟩
  rw [PMF.uniformFintype_apply, PMF.prod_apply, PMF.uniformFintype_apply,
    PMF.uniformFintype_apply, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))
      (Or.inl (ENNReal.natCast_ne_top _))]

private lemma prod_eq_bind_map {α β : Type*} (p : PMF α) (q : PMF β) :
    p.prod q = p.bind fun a ↦ q.map (Prod.mk a) := by
  classical
  ext ⟨a, b⟩
  rw [PMF.prod_apply, PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single b]
    · simp
    · intro b' hb'; simp [hb'.symm]
  · intro a' ha'
    have h0 : (q.map (Prod.mk a')) (a, b) = 0 := by
      rw [PMF.map_apply]
      have hne : ∀ b' : β, (a, b) ≠ (a', b') := fun b' h ↦ ha' (Prod.mk.inj h).1.symm
      simp [hne]
    rw [h0, mul_zero]

private lemma prod_map_pair {I J I' J' A : Type*} (μ : PMF I) (ν : PMF J)
    (g₁ : I → I') (g₂ : J → J') (f : I' → J' → A) :
    (μ.prod ν).map (fun p ↦ f (g₁ p.1) (g₂ p.2)) =
      (μ.map g₁).bind fun a ↦ (ν.map g₂).map fun b ↦ f a b := by
  rw [prod_eq_bind_map, PMF.map_bind, PMF.bind_map]
  refine congrArg (μ.bind ·) (funext fun x ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [PMF.map_comp, PMF.map_comp]
  rfl

private lemma uniformPermPair_map_embedding {k₁ k₂ : ℕ} {A : Type*}
    (α₀ : Fin k₁ ↪ Fin 4) (β₀ : Fin k₂ ↪ Fin 4)
    (f : (Fin k₁ ↪ Fin 4) → (Fin k₂ ↪ Fin 4) → A) :
    have : Nonempty (Fin k₁ ↪ Fin 4) := ⟨α₀⟩
    have : Nonempty (Fin k₂ ↪ Fin 4) := ⟨β₀⟩
    (PMF.uniformFintype (Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4))).map
        (fun p ↦ f (α₀.trans p.1.toEmbedding) (β₀.trans p.2.toEmbedding)) =
      (PMF.uniformFintype (Fin k₁ ↪ Fin 4)).bind fun α ↦
        (PMF.uniformFintype (Fin k₂ ↪ Fin 4)).map fun β ↦ f α β := by
  dsimp only
  rw [uniformFintype_prod,
    prod_map_pair _ _ (fun σ : Equiv.Perm (Fin 4) ↦ α₀.trans σ.toEmbedding)
      (fun π : Equiv.Perm (Fin 4) ↦ β₀.trans π.toEmbedding) f,
    uniformFintype_perm_map_embedding α₀, uniformFintype_perm_map_embedding β₀]

/-- Bridge identity for the first inflation hyperedge: averaging `permuteMatrix` over
`Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4)` and projecting onto `(a 0 0, a 0 1, a 1 2, a 1 3)`
equals `scInfPMF1 M`. -/
theorem uniformPermute_map_proj1 (M : BinaryMatrix4) :
    ((PMF.uniformFintype (Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4))).map
      (fun p ↦ permuteMatrix p.1 p.2 M)).map
        (fun a ↦ (a 0 0, a 0 1, a 1 2, a 1 3)) = scInfPMF1 M := by
  rw [PMF.map_comp]
  let α₀ : Fin 2 ↪ Fin 4 := Fin.castLEEmb (by decide)
  let β₀ : Fin 4 ↪ Fin 4 := Function.Embedding.refl (Fin 4)
  have hcomp :
      ((fun a : BinaryMatrix4 ↦ (a 0 0, a 0 1, a 1 2, a 1 3)) ∘
        fun p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) ↦ permuteMatrix p.1 p.2 M) =
      fun p ↦ (M ((α₀.trans p.1.toEmbedding) 0) ((β₀.trans p.2.toEmbedding) 0),
               M ((α₀.trans p.1.toEmbedding) 0) ((β₀.trans p.2.toEmbedding) 1),
               M ((α₀.trans p.1.toEmbedding) 1) ((β₀.trans p.2.toEmbedding) 2),
               M ((α₀.trans p.1.toEmbedding) 1) ((β₀.trans p.2.toEmbedding) 3)) := by
    funext p
    simp only [Function.comp_apply, permuteMatrix_apply, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding]
    rfl
  rw [hcomp, uniformPermPair_map_embedding α₀ β₀
    (fun α β ↦ (M (α 0) (β 0), M (α 0) (β 1), M (α 1) (β 2), M (α 1) (β 3))),
    ← scInfPMF1_def]

/-- Bridge identity for the second inflation hyperedge: averaging `permuteMatrix` over
`Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4)` and projecting onto `(a 0 0, a 1 0, a 2 1, a 3 1)`
equals `scInfPMF2 M`. -/
theorem uniformPermute_map_proj2 (M : BinaryMatrix4) :
    ((PMF.uniformFintype (Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4))).map
      (fun p ↦ permuteMatrix p.1 p.2 M)).map
        (fun a ↦ (a 0 0, a 1 0, a 2 1, a 3 1)) = scInfPMF2 M := by
  rw [PMF.map_comp]
  let α₀ : Fin 4 ↪ Fin 4 := Function.Embedding.refl (Fin 4)
  let β₀ : Fin 2 ↪ Fin 4 := Fin.castLEEmb (by decide)
  have hcomp :
      ((fun a : BinaryMatrix4 ↦ (a 0 0, a 1 0, a 2 1, a 3 1)) ∘
        fun p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) ↦ permuteMatrix p.1 p.2 M) =
      fun p ↦ (M ((α₀.trans p.1.toEmbedding) 0) ((β₀.trans p.2.toEmbedding) 0),
               M ((α₀.trans p.1.toEmbedding) 1) ((β₀.trans p.2.toEmbedding) 0),
               M ((α₀.trans p.1.toEmbedding) 2) ((β₀.trans p.2.toEmbedding) 1),
               M ((α₀.trans p.1.toEmbedding) 3) ((β₀.trans p.2.toEmbedding) 1)) := by
    funext p
    simp only [Function.comp_apply, permuteMatrix_apply, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding]
    rfl
  rw [hcomp, uniformPermPair_map_embedding α₀ β₀
    (fun α β ↦ (M (α 0) (β 0), M (α 1) (β 0), M (α 2) (β 1), M (α 3) (β 1))),
    ← scInfPMF2_def]

/-- Bridge identity for the third inflation hyperedge: averaging `permuteMatrix` over
`Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4)` and projecting onto `(a 0 0, a 1 1, a 2 2, a 3 3)`
equals `scInfPMF3 M`. -/
theorem uniformPermute_map_proj3 (M : BinaryMatrix4) :
    ((PMF.uniformFintype (Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4))).map
      (fun p ↦ permuteMatrix p.1 p.2 M)).map
        (fun a ↦ (a 0 0, a 1 1, a 2 2, a 3 3)) = scInfPMF3 M := by
  rw [PMF.map_comp]
  let α₀ : Fin 4 ↪ Fin 4 := Function.Embedding.refl (Fin 4)
  let β₀ : Fin 4 ↪ Fin 4 := Function.Embedding.refl (Fin 4)
  have hcomp :
      ((fun a : BinaryMatrix4 ↦ (a 0 0, a 1 1, a 2 2, a 3 3)) ∘
        fun p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) ↦ permuteMatrix p.1 p.2 M) =
      fun p ↦ (M ((α₀.trans p.1.toEmbedding) 0) ((β₀.trans p.2.toEmbedding) 0),
               M ((α₀.trans p.1.toEmbedding) 1) ((β₀.trans p.2.toEmbedding) 1),
               M ((α₀.trans p.1.toEmbedding) 2) ((β₀.trans p.2.toEmbedding) 2),
               M ((α₀.trans p.1.toEmbedding) 3) ((β₀.trans p.2.toEmbedding) 3)) := by
    funext p
    simp only [Function.comp_apply, permuteMatrix_apply, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding]
    rfl
  rw [hcomp, uniformPermPair_map_embedding α₀ β₀
    (fun α β ↦ (M (α 0) (β 0), M (α 1) (β 1), M (α 2) (β 2), M (α 3) (β 3))),
    ← scInfPMF3_def]

/-- Bridge identity for the fourth inflation hyperedge: averaging `permuteMatrix` over
`Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4)` and projecting onto
`(a 0 0, a 0 1, a 1 2, a 2 2, a 3 3)` equals `scInfPMF4 M`. -/
theorem uniformPermute_map_proj4 (M : BinaryMatrix4) :
    ((PMF.uniformFintype (Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4))).map
      (fun p ↦ permuteMatrix p.1 p.2 M)).map
        (fun a ↦ (a 0 0, a 0 1, a 1 2, a 2 2, a 3 3)) = scInfPMF4 M := by
  rw [PMF.map_comp]
  let α₀ : Fin 4 ↪ Fin 4 := Function.Embedding.refl (Fin 4)
  let β₀ : Fin 4 ↪ Fin 4 := Function.Embedding.refl (Fin 4)
  have hcomp :
      ((fun a : BinaryMatrix4 ↦ (a 0 0, a 0 1, a 1 2, a 2 2, a 3 3)) ∘
        fun p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) ↦ permuteMatrix p.1 p.2 M) =
      fun p ↦ (M ((α₀.trans p.1.toEmbedding) 0) ((β₀.trans p.2.toEmbedding) 0),
               M ((α₀.trans p.1.toEmbedding) 0) ((β₀.trans p.2.toEmbedding) 1),
               M ((α₀.trans p.1.toEmbedding) 1) ((β₀.trans p.2.toEmbedding) 2),
               M ((α₀.trans p.1.toEmbedding) 2) ((β₀.trans p.2.toEmbedding) 2),
               M ((α₀.trans p.1.toEmbedding) 3) ((β₀.trans p.2.toEmbedding) 3)) := by
    funext p
    simp only [Function.comp_apply, permuteMatrix_apply, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding]
    rfl
  rw [hcomp, uniformPermPair_map_embedding α₀ β₀
    (fun α β ↦ (M (α 0) (β 0), M (α 0) (β 1), M (α 1) (β 2), M (α 2) (β 2), M (α 3) (β 3))),
    ← scInfPMF4_def]

end PermuteAveragingBridge

section EquivalenceWithOuterSet

private def symmetrizeMatrix (M : BinaryMatrix4) : PMF BinaryMatrix4 :=
  (PMF.uniformFintype (Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4))).map
    fun p ↦ permuteMatrix p.1 p.2 M

private lemma symmetrizeMatrix_permuteMatrix (σ π : Equiv.Perm (Fin 4)) (M : BinaryMatrix4) :
    (symmetrizeMatrix M).map (permuteMatrix σ π) = symmetrizeMatrix M := by
  rw [symmetrizeMatrix, PMF.map_comp]
  have hcomp :
      (permuteMatrix σ π ∘
        fun p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) ↦ permuteMatrix p.1 p.2 M) =
      (fun p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) ↦ permuteMatrix p.1 p.2 M) ∘
        ((Equiv.mulRight σ).prodCongr (Equiv.mulRight π)) := by
    funext ⟨σ', π'⟩
    simp [Function.comp_apply, permuteMatrix_mul]
  rw [hcomp, ← PMF.map_comp,
    uniformFintype_map_equiv ((Equiv.mulRight σ).prodCongr (Equiv.mulRight π))]

private lemma bind_symmetrizeMatrix_eq_self (q : PMF BinaryMatrix4)
    (hq : ∀ σ π : Equiv.Perm (Fin 4), q.map (permuteMatrix σ π) = q) :
    q.bind symmetrizeMatrix = q := by
  have hbind : q.bind symmetrizeMatrix =
      q.bind fun M ↦ (PMF.uniformFintype (Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4))).bind
        fun p ↦ PMF.pure (permuteMatrix p.1 p.2 M) := by
    refine congrArg (q.bind ·) (funext fun M ↦ ?_)
    exact (PMF.bind_pure_comp (fun p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) ↦
      permuteMatrix p.1 p.2 M) _).symm
  rw [hbind, PMF.bind_comm]
  have hinner : (fun p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) ↦
      q.bind fun M ↦ PMF.pure (permuteMatrix p.1 p.2 M)) = fun _ ↦ q := by
    funext p
    exact (PMF.bind_pure_comp (permuteMatrix p.1 p.2) q).trans (hq p.1 p.2)
  rw [hinner, PMF.bind_const]

/-- **Lemma `lem:connection sc`**: the $S_4 \times S_4$-symmetric fanout inflation set
`sleeperFanoutAltSet` ($\mathcal{I}^{(s)}_{\mathrm{alt}}$) equals the postselected inflation outer
approximation `sleeperInfOuterSet` ($\mathcal{I}^{(s)}$). -/
theorem sleeperFanoutAltSet_eq_sleeperInfOuterSet :
    sleeperFanoutAltSet = sleeperInfOuterSet := by
  ext p
  rw [mem_sleeperFanoutAltSet_iff, mem_sleeperInfOuterSet_iff_LP]
  constructor
  · rintro ⟨q, hsym, hq1, hq2, hq3, hq4⟩
    have hq_self : q.bind symmetrizeMatrix = q := bind_symmetrizeMatrix_eq_self q hsym
    refine ⟨q, ?_, ?_, ?_, ?_⟩
    · calc q.bind scInfPMF1
          = q.bind fun M ↦ (symmetrizeMatrix M).map (fun a ↦ (a 0 0, a 0 1, a 1 2, a 1 3)) :=
            congrArg (q.bind ·) (funext fun M ↦ (uniformPermute_map_proj1 M).symm)
        _ = (q.bind symmetrizeMatrix).map (fun a ↦ (a 0 0, a 0 1, a 1 2, a 1 3)) :=
            (PMF.map_bind _ _ _).symm
        _ = targetInf1 p.1 := by rw [hq_self, hq1]
    · calc q.bind scInfPMF2
          = q.bind fun M ↦ (symmetrizeMatrix M).map (fun a ↦ (a 0 0, a 1 0, a 2 1, a 3 1)) :=
            congrArg (q.bind ·) (funext fun M ↦ (uniformPermute_map_proj2 M).symm)
        _ = (q.bind symmetrizeMatrix).map (fun a ↦ (a 0 0, a 1 0, a 2 1, a 3 1)) :=
            (PMF.map_bind _ _ _).symm
        _ = targetInf2 p.2 := by rw [hq_self, hq2]
    · calc q.bind scInfPMF3
          = q.bind fun M ↦ (symmetrizeMatrix M).map (fun a ↦ (a 0 0, a 1 1, a 2 2, a 3 3)) :=
            congrArg (q.bind ·) (funext fun M ↦ (uniformPermute_map_proj3 M).symm)
        _ = (q.bind symmetrizeMatrix).map (fun a ↦ (a 0 0, a 1 1, a 2 2, a 3 3)) :=
            (PMF.map_bind _ _ _).symm
        _ = targetInf3 := by rw [hq_self, hq3]
    · calc q.bind scInfPMF4
          = q.bind fun M ↦
              (symmetrizeMatrix M).map (fun a ↦ (a 0 0, a 0 1, a 1 2, a 2 2, a 3 3)) :=
            congrArg (q.bind ·) (funext fun M ↦ (uniformPermute_map_proj4 M).symm)
        _ = (q.bind symmetrizeMatrix).map (fun a ↦ (a 0 0, a 0 1, a 1 2, a 2 2, a 3 3)) :=
            (PMF.map_bind _ _ _).symm
        _ = targetInf4 p.1 p.2 := by rw [hq_self, hq4]
  · rintro ⟨Λ, h1, h2, h3, h4⟩
    refine ⟨Λ.bind symmetrizeMatrix, ?_, ?_, ?_, ?_, ?_⟩
    · intro σ π
      rw [PMF.map_bind]
      exact congrArg (Λ.bind ·) (funext fun M ↦ symmetrizeMatrix_permuteMatrix σ π M)
    · rw [PMF.map_bind, ← h1]
      exact congrArg (Λ.bind ·) (funext fun M ↦ uniformPermute_map_proj1 M)
    · rw [PMF.map_bind, ← h2]
      exact congrArg (Λ.bind ·) (funext fun M ↦ uniformPermute_map_proj2 M)
    · rw [PMF.map_bind, ← h3]
      exact congrArg (Λ.bind ·) (funext fun M ↦ uniformPermute_map_proj3 M)
    · rw [PMF.map_bind, ← h4]
      exact congrArg (Λ.bind ·) (funext fun M ↦ uniformPermute_map_proj4 M)

/-- Equivalence between `sleeperFanoutAltSet` and the finite linear-program characterization
`sleeperInfOuterLPSet`. -/
theorem sleeperFanoutAltSet_eq_sleeperInfOuterLPSet :
    sleeperFanoutAltSet = sleeperInfOuterLPSet :=
  sleeperFanoutAltSet_eq_sleeperInfOuterSet.trans sleeperInfOuterSet_eq_LP

/-- Every deterministic feasible pair lies in `sleeperFanoutAltSet`
($\mathcal{L} \subseteq \mathcal{I}^{(s)}_{\mathrm{alt}}$). -/
theorem sleeperDetFeasible_subset_sleeperFanoutAltSet :
    sleeperDetFeasible ⊆ sleeperFanoutAltSet := by
  rw [sleeperFanoutAltSet_eq_sleeperInfOuterSet]
  exact sleeperDetFeasible_subset_sleeperInfOuterSet

/-- Non-vacuity check: the example deterministic strategy pair lies in `sleeperFanoutAltSet`. -/
theorem exampleSleeperPair_mem_sleeperFanoutAltSet :
    (sleeperDist1 (fun x ↦ PMF.pure (exampleSleeperStrategy x))
        isMeasurableFiber_exampleSleeperStrategy.isMeasurableSleeperStrategy,
      sleeperDist2 (fun x ↦ PMF.pure (exampleSleeperStrategy x))
        isMeasurableFiber_exampleSleeperStrategy.isMeasurableSleeperStrategy) ∈
      sleeperFanoutAltSet := by
  rw [sleeperFanoutAltSet_eq_sleeperInfOuterSet]
  exact exampleSleeperPair_mem_sleeperInfOuterSet

end EquivalenceWithOuterSet

end Papers.arxiv_2202_04103
