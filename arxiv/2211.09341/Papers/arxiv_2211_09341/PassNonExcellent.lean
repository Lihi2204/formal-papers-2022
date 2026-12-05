module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dor Minzer, Kai Zheng, "Approaching the
   Soundness Barrier: A Near Optimal Analysis of the Cube versus Cube Test", arXiv:2211.09341,
   https://arxiv.org/abs/2211.09341. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09341.DistD
public import Papers.arxiv_2211_09341.LocalPoly

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pruning Non-Excellent Pairs (`lm: pass nonexcellent`)

Formalizes Lemma `lm: pass nonexcellent` (`main4.tex:611-648`) of `arXiv:2211.09341`
unconditionally under standard Lean axioms: the contribution of non-excellent pairs
$(x, \sigma) \notin X$ to the cube-versus-cube pass probability is at most $\varepsilon / 4$.

## Main results

- `Papers.arxiv_2211_09341.pass_nonexcellent` (Lemma `lm: pass nonexcellent`)
-/

public section

namespace Papers.arxiv_2211_09341

open Finset Module

section PassNonExcellent

variable {F : Type*} [Field F]


/-- Helper: for fixed `x`, simplify `∑ σ, μ_x(C_{x,σ}) * lineDisagreeProb T x σ` by swapping
sums over cubes and lines through `x`. -/
private lemma avg_lineDisagreeProb_fixed_x [Fintype F] [DecidableEq F] {n d : ℕ} (hn : 4 ≤ n)
    (T : CubesTable F n d) (x : Fin n → F) [Fintype (linesThrough F x)]
    [∀ L : linesThrough F x, Fintype {C : AffSubspace F (Fin n → F) 3 // L.1.carrier ≤ C.carrier}]
    [∀ (L : linesThrough F x)
      (p : {C : AffSubspace F (Fin n → F) 3 // L.1.carrier ≤ C.carrier} ×
        {C : AffSubspace F (Fin n → F) 3 // L.1.carrier ≤ C.carrier}),
      Decidable (∃ (y : Fin n → F) (hy : y ∈ L.1.carrier),
        T.fn p.1.1 ⟨y, p.1.2 hy⟩ ≠ T.fn p.2.1 ⟨y, p.2.2 hy⟩)] :
    ∑ σ : F, muThrough x (cubesWithVal T x σ) * lineDisagreeProb T x σ =
      (∑ L : linesThrough F x,
        (#(Finset.univ.filter fun p :
            {C : AffSubspace F (Fin n → F) 3 // L.1.carrier ≤ C.carrier} ×
            {C : AffSubspace F (Fin n → F) 3 // L.1.carrier ≤ C.carrier} ↦
            T.fn p.1.1 ⟨x, p.1.2 L.2⟩ = T.fn p.2.1 ⟨x, p.2.2 L.2⟩ ∧
            ∃ (y : Fin n → F) (hy : y ∈ L.1.carrier),
              T.fn p.1.1 ⟨y, p.1.2 hy⟩ ≠ T.fn p.2.1 ⟨y, p.2.2 hy⟩) : ℝ)) /
        ((Fintype.card (LinSubspace F (Fin n → F) 3) : ℝ) *
          (qNum (Fintype.card F) 3 : ℝ) *
          (Fintype.card (LinSubspace F (Fin (n - 1) → F) 2) : ℝ)) := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  set dA := Fintype.card (LinSubspace F (Fin (n - 1) → F) 2)
  set dB := qNum q 3
  set NC := Fintype.card (LinSubspace F (Fin n → F) 3)
  have hdA_pos : 0 < dA := card_linSubspace_pos (by rw [Module.finrank_fin_fun]; omega)
  have hdB_pos : 0 < dB := qNum_pos (by omega)
  have hNC_pos : 0 < NC := card_linSubspace_pos (by rw [Module.finrank_fin_fun]; omega)
  have hcard_above : ∀ L : linesThrough F x,
      Fintype.card {C : cubesThrough F x // L.1.carrier ≤ C.1.carrier} = dA := fun L ↦ by
    obtain ⟨hreg2, _⟩ := secondSingularValue_G2 (F := F) (m := n) hn
    let eL := affThroughEquivLin (F := F) (V := Fin n → F) x 1
    let eC := affThroughEquivLin (F := F) (V := Fin n → F) x 3
    dsimp only [dA]
    rw [← hreg2.left_deg (eL L), ← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun C ↦ ⟨eC C.1, (affThrough_le_iff L C.1).mp C.2⟩
        invFun := fun W ↦ ⟨eC.symm W.1, (affThrough_le_iff L (eC.symm W.1)).mpr (by
          change (eL L).carrier ≤ (eC (eC.symm W.1)).carrier
          rw [eC.apply_symm_apply]; exact W.2)⟩
        left_inv := fun C ↦ Subtype.ext (eC.symm_apply_apply C.1)
        right_inv := fun W ↦ Subtype.ext (eC.apply_symm_apply W.1) }
  have hNCx : Fintype.card (cubesThrough F x) = NC := card_cubesThrough x
  have hσ_term : ∀ σ : F,
      muThrough x (cubesWithVal T x σ) * lineDisagreeProb T x σ =
      (∑ L : linesThrough F x,
        (#(Finset.univ.filter fun p :
            {C : AffSubspace F (Fin n → F) 3 // L.1.carrier ≤ C.carrier} ×
            {C : AffSubspace F (Fin n → F) 3 // L.1.carrier ≤ C.carrier} ↦
            T.fn p.1.1 ⟨x, p.1.2 L.2⟩ = σ ∧ T.fn p.2.1 ⟨x, p.2.2 L.2⟩ = σ ∧
            ∃ (y : Fin n → F) (hy : y ∈ L.1.carrier),
              T.fn p.1.1 ⟨y, p.1.2 hy⟩ ≠ T.fn p.2.1 ⟨y, p.2.2 hy⟩) : ℝ)) /
        ((NC : ℝ) * (dB : ℝ) * (dA : ℝ)) := fun σ ↦ by
    set S := cubesWithVal T x σ
    by_cases hS0 : S.card = 0
    · have hμ0 : muThrough x S = 0 := by rw [muThrough_eq, hS0, Nat.cast_zero, zero_div]
      rw [hμ0, zero_mul]
      symm; refine div_eq_zero_iff.mpr (Or.inl ?_)
      refine Finset.sum_eq_zero fun L _ ↦ ?_
      have hemp : (Finset.univ.filter fun p :
          {C : AffSubspace F (Fin n → F) 3 // L.1.carrier ≤ C.carrier} ×
          {C : AffSubspace F (Fin n → F) 3 // L.1.carrier ≤ C.carrier} ↦
          T.fn p.1.1 ⟨x, p.1.2 L.2⟩ = σ ∧ T.fn p.2.1 ⟨x, p.2.2 L.2⟩ = σ ∧
          ∃ (y : Fin n → F) (hy : y ∈ L.1.carrier),
            T.fn p.1.1 ⟨y, p.1.2 hy⟩ ≠ T.fn p.2.1 ⟨y, p.2.2 hy⟩) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        have h1 := (Finset.mem_filter.mp hp).2.1
        have hmem : (⟨p.1.1, p.1.2 L.2⟩ : cubesThrough F x) ∈ S :=
          (mem_cubesWithVal T x σ _).mpr h1
        have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
        omega
      rw [hemp, Finset.card_empty, Nat.cast_zero]
    · rw [muThrough_eq, hNCx, lineDisagreeProb_eq]
      have hS0' : (cubesWithVal T x σ).card ≠ 0 := hS0
      simp only [hS0', ↓reduceIte]
      have hSposR : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS0
      set SUM : ℝ := ∑ L : linesThrough F x,
        (#(Finset.univ.filter fun p :
            {C : AffSubspace F (Fin n → F) 3 // L.1.carrier ≤ C.carrier} ×
            {C : AffSubspace F (Fin n → F) 3 // L.1.carrier ≤ C.carrier} ↦
            T.fn p.1.1 ⟨x, p.1.2 L.2⟩ = σ ∧ T.fn p.2.1 ⟨x, p.2.2 L.2⟩ = σ ∧
            ∃ (y : Fin n → F) (hy : y ∈ L.1.carrier),
              T.fn p.1.1 ⟨y, p.1.2 hy⟩ ≠ T.fn p.2.1 ⟨y, p.2.2 hy⟩) : ℝ)
      have hswap : (∑ C₁ ∈ S, (∑ L : linesThrough F x with L.1.carrier ≤ C₁.1.carrier,
            (#(S.filter fun C₂ ↦ L.1.carrier ≤ C₂.1.carrier ∧
                ∃ (y : Fin n → F) (h₁ : y ∈ C₁.1.carrier) (h₂ : y ∈ C₂.1.carrier),
                  y ∈ L.1.carrier ∧ T.fn C₁.1 ⟨y, h₁⟩ ≠ T.fn C₂.1 ⟨y, h₂⟩) : ℝ) /
              (Fintype.card {C : cubesThrough F x // L.1.carrier ≤ C.1.carrier} : ℝ)) /
            (qNum q 3 : ℝ)) = SUM / ((dB : ℝ) * (dA : ℝ)) := by
        simp_rw [hcard_above, ← Finset.sum_div, div_div, mul_comm (dA : ℝ)]
        congr 1
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun L _ ↦ ?_
        rw [← Finset.sum_filter]
        have hnat : ∑ C₁ ∈ S with L.1.carrier ≤ C₁.1.carrier,
            #(S.filter fun C₂ ↦ L.1.carrier ≤ C₂.1.carrier ∧
              ∃ (y : Fin n → F) (h₁ : y ∈ C₁.1.carrier) (h₂ : y ∈ C₂.1.carrier),
                y ∈ L.1.carrier ∧ T.fn C₁.1 ⟨y, h₁⟩ ≠ T.fn C₂.1 ⟨y, h₂⟩) =
            #(Finset.univ.filter fun p :
              {C : AffSubspace F (Fin n → F) 3 // L.1.carrier ≤ C.carrier} ×
              {C : AffSubspace F (Fin n → F) 3 // L.1.carrier ≤ C.carrier} ↦
              T.fn p.1.1 ⟨x, p.1.2 L.2⟩ = σ ∧ T.fn p.2.1 ⟨x, p.2.2 L.2⟩ = σ ∧
              ∃ (y : Fin n → F) (hy : y ∈ L.1.carrier),
                T.fn p.1.1 ⟨y, p.1.2 hy⟩ ≠ T.fn p.2.1 ⟨y, p.2.2 hy⟩) := by
          rw [Finset.card_filter, Fintype.sum_prod_type]
          have h1 : ∀ C₁ : {C : AffSubspace F (Fin n → F) 3 // L.1.carrier ≤ C.carrier},
              (∑ C₂ : {C : AffSubspace F (Fin n → F) 3 // L.1.carrier ≤ C.carrier},
                if T.fn C₁.1 ⟨x, C₁.2 L.2⟩ = σ ∧ T.fn C₂.1 ⟨x, C₂.2 L.2⟩ = σ ∧
                  ∃ (y : Fin n → F) (hy : y ∈ L.1.carrier),
                    T.fn C₁.1 ⟨y, C₁.2 hy⟩ ≠ T.fn C₂.1 ⟨y, C₂.2 hy⟩ then 1 else 0) =
              if T.fn C₁.1 ⟨x, C₁.2 L.2⟩ = σ then
                #(S.filter fun C₂ ↦ L.1.carrier ≤ C₂.1.carrier ∧
                  ∃ (y : Fin n → F) (h₁ : y ∈ C₁.1.carrier) (h₂ : y ∈ C₂.1.carrier),
                    y ∈ L.1.carrier ∧ T.fn C₁.1 ⟨y, h₁⟩ ≠ T.fn C₂.1 ⟨y, h₂⟩)
              else 0 := fun C₁ ↦ by
            by_cases hσ1 : T.fn C₁.1 ⟨x, C₁.2 L.2⟩ = σ
            · simp only [hσ1, true_and, ↓reduceIte]
              rw [← Finset.card_filter]
              refine Finset.card_bij (fun C₂ _ ↦ ⟨C₂.1, C₂.2 L.2⟩)
                (fun C₂ hC₂ ↦ by
                  obtain ⟨hσ2, y, hyL, hneq⟩ := (Finset.mem_filter.mp hC₂).2
                  exact Finset.mem_filter.mpr ⟨(mem_cubesWithVal T x σ _).mpr hσ2, C₂.2,
                    y, C₁.2 hyL, C₂.2 hyL, hyL, hneq⟩)
                (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun C : cubesThrough F x ↦ C.1) h))
                (fun C₂ hC₂ ↦ by
                  obtain ⟨hC₂S, hLC₂, y, _, _, hyL, hneq⟩ := Finset.mem_filter.mp hC₂
                  exact ⟨⟨C₂.1, hLC₂⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    (mem_cubesWithVal T x σ C₂).mp hC₂S, y, hyL, hneq⟩, Subtype.ext rfl⟩)
            · simp [hσ1]
          simp_rw [h1]
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun C₁ hC₁ ↦ ⟨C₁.1, (Finset.mem_filter.mp hC₁).2⟩)
            (fun C₁ hC₁ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (mem_cubesWithVal T x σ C₁).mp (Finset.mem_filter.mp hC₁).1⟩)
            (fun _ _ _ _ h ↦ Subtype.ext (congrArg
              (fun C : {C : AffSubspace F (Fin n → F) 3 // L.1.carrier ≤ C.carrier} ↦ C.1) h))
            (fun C₁ hC₁ ↦ ⟨⟨C₁.1, C₁.2 L.2⟩, Finset.mem_filter.mpr
              ⟨(mem_cubesWithVal T x σ _).mpr (Finset.mem_filter.mp hC₁).2, C₁.2⟩,
              Subtype.ext rfl⟩)
            (fun _ _ ↦ rfl)
        exact_mod_cast hnat
      have hswap' : (∑ C₁ ∈ cubesWithVal T x σ,
          (∑ L : linesThrough F x with L.1.carrier ≤ C₁.1.carrier,
            (#((cubesWithVal T x σ).filter fun C₂ ↦ L.1.carrier ≤ C₂.1.carrier ∧
                ∃ (y : Fin n → F) (h₁ : y ∈ C₁.1.carrier) (h₂ : y ∈ C₂.1.carrier),
                  y ∈ L.1.carrier ∧ T.fn C₁.1 ⟨y, h₁⟩ ≠ T.fn C₂.1 ⟨y, h₂⟩) : ℝ) /
              (Fintype.card {C : cubesThrough F x // L.1.carrier ≤ C.1.carrier} : ℝ)) /
            (qNum (Fintype.card F) 3 : ℝ)) = SUM / ((dB : ℝ) * (dA : ℝ)) := by
        convert hswap using 3
      rw [hswap']
      have hNC_ne : (NC : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hNC_pos
      have hdB_ne : (dB : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hdB_pos
      have hdA_ne : (dA : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hdA_pos
      change ((S.card : ℝ) / (NC : ℝ)) * ((SUM / ((dB : ℝ) * (dA : ℝ))) / (S.card : ℝ)) =
        SUM / ((NC : ℝ) * (dB : ℝ) * (dA : ℝ))
      generalize SUM = X
      field_simp
  simp_rw [hσ_term, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  have hnat : ∑ σ : F,
      #(Finset.univ.filter fun p :
          {C : AffSubspace F (Fin n → F) 3 // L.1.carrier ≤ C.carrier} ×
          {C : AffSubspace F (Fin n → F) 3 // L.1.carrier ≤ C.carrier} ↦
          T.fn p.1.1 ⟨x, p.1.2 L.2⟩ = σ ∧ T.fn p.2.1 ⟨x, p.2.2 L.2⟩ = σ ∧
          ∃ (y : Fin n → F) (hy : y ∈ L.1.carrier),
            T.fn p.1.1 ⟨y, p.1.2 hy⟩ ≠ T.fn p.2.1 ⟨y, p.2.2 hy⟩) =
      #(Finset.univ.filter fun p :
          {C : AffSubspace F (Fin n → F) 3 // L.1.carrier ≤ C.carrier} ×
          {C : AffSubspace F (Fin n → F) 3 // L.1.carrier ≤ C.carrier} ↦
          T.fn p.1.1 ⟨x, p.1.2 L.2⟩ = T.fn p.2.1 ⟨x, p.2.2 L.2⟩ ∧
          ∃ (y : Fin n → F) (hy : y ∈ L.1.carrier),
            T.fn p.1.1 ⟨y, p.1.2 hy⟩ ≠ T.fn p.2.1 ⟨y, p.2.2 hy⟩) := by
    rw [← Finset.card_biUnion]
    · congr 1; ext p
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨σ, h1, h2, h3⟩ ↦ ⟨h1.trans h2.symm, h3⟩,
        fun ⟨heq, h3⟩ ↦ ⟨T.fn p.1.1 ⟨x, p.1.2 L.2⟩, rfl, heq.symm, h3⟩⟩
    · intro σ₁ _ σ₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
  exact_mod_cast hnat

/-- Helper: average of `μ_x(C_{x,σ}) * lineDisagreeProb T x σ` over `x` and `σ` is at most
`d / q` by Schwartz–Zippel on affine lines (`main4.tex:640-642`). -/
private lemma avg_lineDisagreeProb_le [Fintype F] {n d : ℕ} (hn : 4 ≤ n) (T : CubesTable F n d) :
    (∑ x : Fin n → F, ∑ σ : F,
      muThrough x (cubesWithVal T x σ) * lineDisagreeProb T x σ) /
      (Fintype.card F : ℝ) ^ n ≤ (d : ℝ) / (Fintype.card F : ℝ) := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  set dA := Fintype.card (LinSubspace F (Fin (n - 1) → F) 2)
  set dB := qNum q 3
  set NC := Fintype.card (LinSubspace F (Fin n → F) 3)
  set NL := Fintype.card (AffSubspace F (Fin n → F) 1)
  have hdA_pos : 0 < dA := card_linSubspace_pos (by rw [Module.finrank_fin_fun]; omega)
  have hdB_pos : 0 < dB := qNum_pos (by omega)
  have hNC_pos : 0 < NC := card_linSubspace_pos (by rw [Module.finrank_fin_fun]; omega)
  have hcard_above : ∀ (x : Fin n → F) (L : linesThrough F x),
      Fintype.card {C : cubesThrough F x // L.1.carrier ≤ C.1.carrier} = dA := fun x L ↦ by
    obtain ⟨hreg2, _⟩ := secondSingularValue_G2 (F := F) (m := n) hn
    let eL := affThroughEquivLin (F := F) (V := Fin n → F) x 1
    let eC := affThroughEquivLin (F := F) (V := Fin n → F) x 3
    dsimp only [dA]
    rw [← hreg2.left_deg (eL L), ← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun C ↦ ⟨eC C.1, (affThrough_le_iff L C.1).mp C.2⟩
        invFun := fun W ↦ ⟨eC.symm W.1, (affThrough_le_iff L (eC.symm W.1)).mpr (by
          change (eL L).carrier ≤ (eC (eC.symm W.1)).carrier
          rw [eC.apply_symm_apply]; exact W.2)⟩
        left_inv := fun C ↦ Subtype.ext (eC.symm_apply_apply C.1)
        right_inv := fun W ↦ Subtype.ext (eC.apply_symm_apply W.1) }
  have hx_eq : ∀ x : Fin n → F,
      ∑ σ : F, muThrough x (cubesWithVal T x σ) * lineDisagreeProb T x σ =
      (∑ L : linesThrough F x,
        (#(Finset.univ.filter fun p : {C : AffSubspace F (Fin n → F) 3 // L.1.carrier ≤ C.carrier} ×
            {C : AffSubspace F (Fin n → F) 3 // L.1.carrier ≤ C.carrier} ↦
            T.fn p.1.1 ⟨x, p.1.2 L.2⟩ = T.fn p.2.1 ⟨x, p.2.2 L.2⟩ ∧
            ∃ (y : Fin n → F) (hy : y ∈ L.1.carrier),
              T.fn p.1.1 ⟨y, p.1.2 hy⟩ ≠ T.fn p.2.1 ⟨y, p.2.2 hy⟩) : ℝ)) /
        ((NC : ℝ) * (dB : ℝ) * (dA : ℝ)) := fun x ↦ by
    convert avg_lineDisagreeProb_fixed_x hn T x using 3
  -- Sum over `x`, swap `(x, L)` to `(L, x ∈ L)`, and apply Schwartz–Zippel on each line `L`!
  simp_rw [hx_eq, ← Finset.sum_div, div_div]
  have hswap_xL : (∑ x : Fin n → F, ∑ L : linesThrough F x,
        (#(Finset.univ.filter fun p :
            {C : AffSubspace F (Fin n → F) 3 // L.1.carrier ≤ C.carrier} ×
            {C : AffSubspace F (Fin n → F) 3 // L.1.carrier ≤ C.carrier} ↦
            T.fn p.1.1 ⟨x, p.1.2 L.2⟩ = T.fn p.2.1 ⟨x, p.2.2 L.2⟩ ∧
            ∃ (y : Fin n → F) (hy : y ∈ L.1.carrier),
              T.fn p.1.1 ⟨y, p.1.2 hy⟩ ≠ T.fn p.2.1 ⟨y, p.2.2 hy⟩) : ℝ)) ≤
      (NL : ℝ) * (dA : ℝ) ^ 2 * (d : ℝ) := by
    have hnat : ∑ x : Fin n → F, ∑ L : linesThrough F x,
          #(Finset.univ.filter fun p :
              {C : AffSubspace F (Fin n → F) 3 // L.1.carrier ≤ C.carrier} ×
              {C : AffSubspace F (Fin n → F) 3 // L.1.carrier ≤ C.carrier} ↦
              T.fn p.1.1 ⟨x, p.1.2 L.2⟩ = T.fn p.2.1 ⟨x, p.2.2 L.2⟩ ∧
              ∃ (y : Fin n → F) (hy : y ∈ L.1.carrier),
                T.fn p.1.1 ⟨y, p.1.2 hy⟩ ≠ T.fn p.2.1 ⟨y, p.2.2 hy⟩) =
        ∑ L : AffSubspace F (Fin n → F) 1,
          ∑ p : {C : AffSubspace F (Fin n → F) 3 // L.carrier ≤ C.carrier} ×
              {C : AffSubspace F (Fin n → F) 3 // L.carrier ≤ C.carrier},
            if ∃ (y : Fin n → F) (hy : y ∈ L.carrier),
                T.fn p.1.1 ⟨y, p.1.2 hy⟩ ≠ T.fn p.2.1 ⟨y, p.2.2 hy⟩
            then #(Finset.univ.filter fun x : L.carrier ↦
              T.fn p.1.1 ⟨x.1, p.1.2 x.2⟩ = T.fn p.2.1 ⟨x.1, p.2.2 x.2⟩)
            else 0 := by
      -- Reindex `∑ x, ∑ L ∈ L_x` as `∑ L, ∑ x ∈ L`
      have h1 : ∀ x : Fin n → F, ∑ L : linesThrough F x,
            #(Finset.univ.filter fun p :
                {C : AffSubspace F (Fin n → F) 3 // L.1.carrier ≤ C.carrier} ×
                {C : AffSubspace F (Fin n → F) 3 // L.1.carrier ≤ C.carrier} ↦
                T.fn p.1.1 ⟨x, p.1.2 L.2⟩ = T.fn p.2.1 ⟨x, p.2.2 L.2⟩ ∧
                ∃ (y : Fin n → F) (hy : y ∈ L.1.carrier),
                  T.fn p.1.1 ⟨y, p.1.2 hy⟩ ≠ T.fn p.2.1 ⟨y, p.2.2 hy⟩) =
          ∑ L : AffSubspace F (Fin n → F) 1,
            if hxL : x ∈ L.carrier then
              #(Finset.univ.filter fun p :
                {C : AffSubspace F (Fin n → F) 3 // L.carrier ≤ C.carrier} ×
                {C : AffSubspace F (Fin n → F) 3 // L.carrier ≤ C.carrier} ↦
                T.fn p.1.1 ⟨x, p.1.2 hxL⟩ = T.fn p.2.1 ⟨x, p.2.2 hxL⟩ ∧
                ∃ (y : Fin n → F) (hy : y ∈ L.carrier),
                  T.fn p.1.1 ⟨y, p.1.2 hy⟩ ≠ T.fn p.2.1 ⟨y, p.2.2 hy⟩)
            else 0 := fun x ↦ by
        symm
        rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
        exact Fintype.sum_equiv
          { toFun := fun L ↦ ⟨L.1, (Finset.mem_filter.mp L.2).2⟩
            invFun := fun L ↦ ⟨L.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, L.2⟩⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ Subtype.ext rfl }
          _ _ (fun _ ↦ rfl)
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun L _ ↦ ?_
      rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
      refine Eq.trans (Fintype.sum_equiv
        ({ toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
           invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
           left_inv := fun _ ↦ Subtype.ext rfl
           right_inv := fun _ ↦ Subtype.ext rfl } :
          {x : Fin n → F // x ∈ Finset.univ.filter (fun x ↦ x ∈ L.carrier)} ≃ L.carrier)
        _
        (fun x : L.carrier ↦
          #(Finset.univ.filter fun p :
              {C : AffSubspace F (Fin n → F) 3 // L.carrier ≤ C.carrier} ×
              {C : AffSubspace F (Fin n → F) 3 // L.carrier ≤ C.carrier} ↦
              T.fn p.1.1 ⟨x.1, p.1.2 x.2⟩ = T.fn p.2.1 ⟨x.1, p.2.2 x.2⟩ ∧
              ∃ (y : Fin n → F) (hy : y ∈ L.carrier),
                T.fn p.1.1 ⟨y, p.1.2 hy⟩ ≠ T.fn p.2.1 ⟨y, p.2.2 hy⟩))
        (fun _ ↦ rfl)) ?_
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hne : ∃ (y : Fin n → F) (hy : y ∈ L.carrier),
          T.fn p.1.1 ⟨y, p.1.2 hy⟩ ≠ T.fn p.2.1 ⟨y, p.2.2 hy⟩
      · simp only [hne, and_true, ↓reduceIte]
      · simp [hne]
    have hnat_le : ∑ L : AffSubspace F (Fin n → F) 1,
          ∑ p : {C : AffSubspace F (Fin n → F) 3 // L.carrier ≤ C.carrier} ×
              {C : AffSubspace F (Fin n → F) 3 // L.carrier ≤ C.carrier},
            (if ∃ (y : Fin n → F) (hy : y ∈ L.carrier),
                T.fn p.1.1 ⟨y, p.1.2 hy⟩ ≠ T.fn p.2.1 ⟨y, p.2.2 hy⟩
            then #(Finset.univ.filter fun x : L.carrier ↦
              T.fn p.1.1 ⟨x.1, p.1.2 x.2⟩ = T.fn p.2.1 ⟨x.1, p.2.2 x.2⟩)
            else 0) ≤ NL * (dA ^ 2 * d) := by
      have hcardL_above : ∀ L : AffSubspace F (Fin n → F) 1,
          Fintype.card {C : AffSubspace F (Fin n → F) 3 // L.carrier ≤ C.carrier} = dA := fun L ↦ by
        obtain ⟨x₀, hx₀⟩ := L.nonempty
        rw [← hcard_above x₀ ⟨L, hx₀⟩]
        exact Fintype.card_congr
          { toFun := fun C ↦ ⟨⟨C.1, C.2 hx₀⟩, C.2⟩
            invFun := fun C ↦ ⟨C.1.1, C.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      calc
        _ ≤ ∑ L : AffSubspace F (Fin n → F) 1,
              ∑ _p : {C : AffSubspace F (Fin n → F) 3 // L.carrier ≤ C.carrier} ×
                  {C : AffSubspace F (Fin n → F) 3 // L.carrier ≤ C.carrier}, d := by
              refine Finset.sum_le_sum fun L _ ↦ Finset.sum_le_sum fun p _ ↦ ?_
              split_ifs with hne
              · obtain ⟨y, hy, hneq⟩ := hne
                have hsz := schwartz_zippel_affSubspace L
                  ((T.isDegLe p.1.1).mono_subspace p.1.2)
                  ((T.isDegLe p.2.1).mono_subspace p.2.2)
                  (fun h ↦ hneq (congrFun h ⟨y, hy⟩))
                rw [pow_one] at hsz
                have hsz' : #(Finset.univ.filter fun x : L.carrier ↦
                    T.fn p.1.1 ⟨x.1, p.1.2 x.2⟩ = T.fn p.2.1 ⟨x.1, p.2.2 x.2⟩) * q ≤ d * q := by
                  convert hsz using 3
                exact Nat.le_of_mul_le_mul_right hsz' (by omega)
              · exact Nat.zero_le d
        _ = NL * (dA ^ 2 * d) := by
              simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, hcardL_above,
                smul_eq_mul, sq]
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hcast : ((∑ x : Fin n → F, ∑ L : linesThrough F x,
          #(Finset.univ.filter fun p :
              {C : AffSubspace F (Fin n → F) 3 // L.1.carrier ≤ C.carrier} ×
              {C : AffSubspace F (Fin n → F) 3 // L.1.carrier ≤ C.carrier} ↦
              T.fn p.1.1 ⟨x, p.1.2 L.2⟩ = T.fn p.2.1 ⟨x, p.2.2 L.2⟩ ∧
              ∃ (y : Fin n → F) (hy : y ∈ L.1.carrier),
                T.fn p.1.1 ⟨y, p.1.2 hy⟩ ≠ T.fn p.2.1 ⟨y, p.2.2 hy⟩) : ℕ) : ℝ) ≤
        ((NL * (dA ^ 2 * d) : ℕ) : ℝ) := by
      rw [hnat]; exact_mod_cast hnat_le
    simpa [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, mul_assoc] using hcast
  -- Denominator identity: `NL * dA^2 * q = q^n * NC * dB * dA`
  have hden_id : (NL : ℝ) * (dA : ℝ) ^ 2 * (q : ℝ) =
      (NC : ℝ) * (dB : ℝ) * (dA : ℝ) * (q : ℝ) ^ n := by
    obtain ⟨hreg2, _⟩ := secondSingularValue_G2 (F := F) (m := n) hn
    have hcard2 : (Fintype.card (LinSubspace F (Fin n → F) 1) : ℝ) * (dA : ℝ) =
        (NC : ℝ) * (dB : ℝ) := by exact_mod_cast hreg2.card_mul_eq
    have hNL_eq : (NL : ℝ) * (q : ℝ) =
        (q : ℝ) ^ n * (Fintype.card (LinSubspace F (Fin n → F) 1) : ℝ) := by
      have h1 : NL = q ^ (n - 1) * Fintype.card (LinSubspace F (Fin n → F) 1) := by
        dsimp only [NL]; rw [card_affSubspace, Module.finrank_fin_fun]
      rw [h1]; push_cast
      have hpow : (q : ℝ) ^ (n - 1) * (q : ℝ) = (q : ℝ) ^ n := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      calc
        (q : ℝ) ^ (n - 1) * (Fintype.card (LinSubspace F (Fin n → F) 1) : ℝ) * (q : ℝ)
            = ((q : ℝ) ^ (n - 1) * (q : ℝ)) * (Fintype.card (LinSubspace F (Fin n → F) 1) : ℝ) := by
              ring
        _ = (q : ℝ) ^ n * (Fintype.card (LinSubspace F (Fin n → F) 1) : ℝ) := by rw [hpow]
    calc
      (NL : ℝ) * (dA : ℝ) ^ 2 * (q : ℝ)
          = ((NL : ℝ) * (q : ℝ)) * (dA : ℝ) ^ 2 := by ring
      _ = ((q : ℝ) ^ n * (Fintype.card (LinSubspace F (Fin n → F) 1) : ℝ)) * (dA : ℝ) ^ 2 := by
            rw [hNL_eq]
      _ = ((Fintype.card (LinSubspace F (Fin n →
        F) 1) : ℝ) * (dA : ℝ)) * (dA : ℝ) * (q : ℝ) ^ n := by
            ring
      _ = (NC : ℝ) * (dB : ℝ) * (dA : ℝ) * (q : ℝ) ^ n := by rw [hcard2]
  have hden_pos : (0 : ℝ) < (NC : ℝ) * (dB : ℝ) * (dA : ℝ) * (q : ℝ) ^ n := by positivity
  rw [div_le_div_iff₀ hden_pos hqposR]
  calc
    (∑ x : Fin n → F, ∑ L : linesThrough F x,
          (#(Finset.univ.filter fun p :
              {C : AffSubspace F (Fin n → F) 3 // L.1.carrier ≤ C.carrier} ×
              {C : AffSubspace F (Fin n → F) 3 // L.1.carrier ≤ C.carrier} ↦
              T.fn p.1.1 ⟨x, p.1.2 L.2⟩ = T.fn p.2.1 ⟨x, p.2.2 L.2⟩ ∧
              ∃ (y : Fin n → F) (hy : y ∈ L.1.carrier),
                T.fn p.1.1 ⟨y, p.1.2 hy⟩ ≠ T.fn p.2.1 ⟨y, p.2.2 hy⟩) : ℝ)) * (q : ℝ)
        ≤ ((NL : ℝ) * (dA : ℝ) ^ 2 * (d : ℝ)) * (q : ℝ) :=
          mul_le_mul_of_nonneg_right hswap_xL (le_of_lt hqposR)
    _ = (d : ℝ) * ((NL : ℝ) * (dA : ℝ) ^ 2 * (q : ℝ)) := by ring
    _ = (d : ℝ) * ((NC : ℝ) * (dB : ℝ) * (dA : ℝ) * (q : ℝ) ^ n) := by rw [hden_id]

/-- **Lemma `lm: pass nonexcellent` (`main4.tex:611-648`)**:
for `6 ≤ n`, `1 ≤ d`, `(11 * d) ^ 9 < q`, `10^7 * d^6 / q ≤ ε`, the probability under $\mathcal{D}$
that `(C₁, C₂)` passes the test and `(x, σ)` is not excellent is at most `ε / 4`. -/
theorem pass_nonexcellent [Fintype F] {n d : ℕ} (hn : 6 ≤ n) (hd : 1 ≤ d)
    (hq : (11 * d) ^ 9 < Fintype.card F) (T : CubesTable F n d) {ε : ℝ}
    (hε : 10 ^ 7 * (d : ℝ) ^ 6 / (Fintype.card F : ℝ) ≤ ε) :
    distDProb (fun t : ValidTuple F n ↦ t.passes T ∧ ¬ IsExcellent T ε t.x (t.sigma T)) ≤
      ε / 4 := by
  classical
  set q := Fintype.card F
  have hq_ge : 2 * 10 ^ 9 < q := by
    have h11 : (11 * d) ^ 9 = 2357947691 * d ^ 9 := by rw [mul_pow]; norm_num
    have : 1 ≤ d ^ 9 := Nat.one_le_pow 9 d (by omega)
    omega
  have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hγpos : 0 < gamma d := gamma_pos hd
  have hεpos : 0 < ε := lt_of_lt_of_le (by positivity) hε
  set D3 := q * qNum q 3 * qNum q (n - 3)
  have hD3_pos : 0 < D3 :=
    Nat.mul_pos (Nat.mul_pos (by omega) (qNum_pos (by omega))) (qNum_pos (by omega))
  have hD3_posR : (0 : ℝ) < (D3 : ℝ) := by exact_mod_cast hD3_pos
  -- Rewrite via `distDProb_eq_avg_x`
  have hm := distDProb_eq_avg_x (F := F) (by omega)
    (fun x C₁ C₂ ↦ T.agreeOn C₁.1 C₂.1 ∧ ¬ IsExcellent T ε x (T.fn C₁.1 ⟨x, C₁.2⟩))
  have hlhs_eq : distDProb (fun t : ValidTuple F n ↦ t.passes T ∧
    ¬ IsExcellent T ε t.x (t.sigma T)) =
      distDProb (fun t : ValidTuple F n ↦
        T.agreeOn t.C₁ t.C₂ ∧ ¬ IsExcellent T ε t.x (T.fn t.C₁ ⟨t.x, t.hx₁⟩)) := by
    simp only [ValidTuple.passes_iff, ValidTuple.sigma_eq]
  rw [hlhs_eq, hm]
  -- Bound the inner `x`-term by `ε / 5 + 1 / q + (1 / gamma d) * ∑_σ μ_x(C_{x,σ}) * p_{x,σ} +
  -- (1 / (q * gamma d) + 1 / q)`
  have hx_bound : ∀ x : Fin n → F,
      (#(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
          (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧
          T.agreeOn p.1.1 p.2.1 ∧ ¬ IsExcellent T ε x (T.fn p.1.1 ⟨x, p.1.2⟩)) : ℝ) /
        ((Fintype.card (cubesThrough F x) : ℝ) * (D3 : ℝ)) ≤
      (ε / 5 + 2 / (q : ℝ) + 1 / ((q : ℝ) * gamma d)) +
        (∑ σ : F, muThrough x (cubesWithVal T x σ) * lineDisagreeProb T x σ) / gamma d := by
    intro x
    let eC := affThroughEquivLin (F := F) (V := Fin n → F) x 3
    have hNCpos : (0 : ℝ) < (Fintype.card (cubesThrough F x) : ℝ) := by
      rw [card_cubesThrough]
      exact_mod_cast card_linSubspace_pos (by rw [Module.finrank_fin_fun]; omega)
    -- Partition passing pairs by `σ = T(C₁)(x)`
    have hpart_σ : (#(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
          (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧
          T.agreeOn p.1.1 p.2.1 ∧ ¬ IsExcellent T ε x (T.fn p.1.1 ⟨x, p.1.2⟩)) : ℝ) ≤
        ∑ σ : F, if ¬ IsExcellent T ε x σ then
          (#(((cubesWithVal T x σ).image eC ×ˢ (cubesWithVal T x σ).image eC).filter fun p ↦
            (grassmannGraph F (Fin n → F) 3 2).Adj p.1 p.2) : ℝ)
        else 0 := by
      have hnat : #(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
            (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧
            T.agreeOn p.1.1 p.2.1 ∧ ¬ IsExcellent T ε x (T.fn p.1.1 ⟨x, p.1.2⟩)) ≤
          ∑ σ : F, if ¬ IsExcellent T ε x σ then
            #(((cubesWithVal T x σ).image eC ×ˢ (cubesWithVal T x σ).image eC).filter fun p ↦
              (grassmannGraph F (Fin n → F) 3 2).Adj p.1 p.2)
          else 0 := by
        have hsub : (Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
              (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧
              T.agreeOn p.1.1 p.2.1 ∧ ¬ IsExcellent T ε x (T.fn p.1.1 ⟨x, p.1.2⟩)) ⊆
            Finset.univ.biUnion fun σ : F ↦
              if ¬ IsExcellent T ε x σ then
                (cubesWithVal T x σ ×ˢ cubesWithVal T x σ).filter fun p ↦
                  (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1
              else ∅ := by
          intro p hp
          obtain ⟨hadj, hag, hnot⟩ := (Finset.mem_filter.mp hp).2
          refine Finset.mem_biUnion.mpr ⟨T.fn p.1.1 ⟨x, p.1.2⟩, Finset.mem_univ _, ?_⟩
          simp only [eq_true hnot, ↓reduceIte, Finset.mem_filter, Finset.mem_product,
            mem_cubesWithVal]
          exact ⟨⟨trivial, ((agreeOn_iff T p.1.1 p.2.1).mp hag x p.1.2 p.2.2).symm⟩, hadj⟩
        calc
          _ ≤ (Finset.univ.biUnion fun σ : F ↦
                if ¬ IsExcellent T ε x σ then
                  (cubesWithVal T x σ ×ˢ cubesWithVal T x σ).filter fun p ↦
                    (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1
                else ∅).card := Finset.card_le_card hsub
          _ ≤ ∑ σ : F, (if ¬ IsExcellent T ε x σ then
                (cubesWithVal T x σ ×ˢ cubesWithVal T x σ).filter fun p ↦
                  (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1
              else ∅).card := Finset.card_biUnion_le
          _ = ∑ σ : F, if ¬ IsExcellent T ε x σ then
                #(((cubesWithVal T x σ).image eC ×ˢ (cubesWithVal T x σ).image eC).filter fun p ↦
                  (grassmannGraph F (Fin n → F) 3 2).Adj p.1 p.2)
              else 0 := by
                refine Finset.sum_congr rfl fun σ _ ↦ ?_
                by_cases hnot : ¬ IsExcellent T ε x σ
                · simp only [eq_true hnot, ↓reduceIte]
                  refine Finset.card_bij (fun p _ ↦ (eC p.1, eC p.2))
                    (fun p hp ↦ by
                      obtain ⟨hmem, hadj⟩ := Finset.mem_filter.mp hp
                      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
                      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                        ⟨Finset.mem_image_of_mem eC h1, Finset.mem_image_of_mem eC h2⟩,
                        (affineGrassmannGraph_through_adj_iff p.1 p.2).mp hadj⟩)
                    (fun _ _ _ _ h ↦ Prod.ext (eC.injective (congrArg Prod.fst h))
                      (eC.injective (congrArg Prod.snd h)))
                    (fun p hp ↦ by
                      obtain ⟨hmem, hadj⟩ := Finset.mem_filter.mp hp
                      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
                      obtain ⟨C₁, hC₁, hC₁eq⟩ := Finset.mem_image.mp h1
                      obtain ⟨C₂, hC₂, hC₂eq⟩ := Finset.mem_image.mp h2
                      exact ⟨(C₁, C₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hC₁, hC₂⟩,
                        (affineGrassmannGraph_through_adj_iff C₁ C₂).mpr (by rwa [hC₁eq, hC₂eq])⟩,
                        Prod.ext hC₁eq hC₂eq⟩)
                · simp only [eq_false hnot, ↓reduceIte, Finset.card_empty]
      have hcast : ((#(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
            (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧
            T.agreeOn p.1.1 p.2.1 ∧ ¬ IsExcellent T ε x (T.fn p.1.1 ⟨x, p.1.2⟩)) : ℕ) : ℝ) ≤
          ((∑ σ : F, if ¬ IsExcellent T ε x σ then
            #(((cubesWithVal T x σ).image eC ×ˢ (cubesWithVal T x σ).image eC).filter fun p ↦
              (grassmannGraph F (Fin n → F) 3 2).Adj p.1 p.2)
          else 0 : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa [Nat.cast_sum, apply_ite Nat.cast] using hcast
    -- For each `σ`, bound the divided term via `grassmann_expansion` and `pxsig_of_not_excellent`
    have hσ_bound : ∀ σ : F,
        (if ¬ IsExcellent T ε x σ then
          (#(((cubesWithVal T x σ).image eC ×ˢ (cubesWithVal T x σ).image eC).filter fun p ↦
            (grassmannGraph F (Fin n → F) 3 2).Adj p.1 p.2) : ℝ)
        else 0) / ((Fintype.card (cubesThrough F x) : ℝ) * (D3 : ℝ)) ≤
        muThrough x (cubesWithVal T x σ) * (ε / 5 + 2 / (q : ℝ) + 1 / ((q : ℝ) * gamma d)) +
        (muThrough x (cubesWithVal T x σ) * lineDisagreeProb T x σ) / gamma d := by
      intro σ
      have hline_nn : 0 ≤ lineDisagreeProb T x σ := by
        rw [lineDisagreeProb_eq]; split_ifs
        · exact le_rfl
        · exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ div_nonneg
            (Finset.sum_nonneg fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      have hμ_nn : 0 ≤ muThrough x (cubesWithVal T x σ) := by rw [muThrough_eq]; positivity
      by_cases hnot : ¬ IsExcellent T ε x σ
      · simp only [eq_true hnot, ↓reduceIte]
        set S := cubesWithVal T x σ
        set A := S.image eC
        by_cases hA : A.Nonempty
        · have hAcard : A.card = S.card := Finset.card_image_of_injective S eC.injective
          have hμA : (A.card : ℝ) / (Fintype.card (LinSubspace F (Fin n → F) 3) : ℝ) =
              muThrough x S := by
            rw [hAcard, muThrough_eq, card_cubesThrough]
          have hreg : ∀ W : LinSubspace F (Fin n → F) 3,
              (Finset.univ.filter fun W' ↦ (grassmannGraph F (Fin n → F) 3 2).Adj W W').card =
                D3 := fun W ↦ by
            simpa [D3, Module.finrank_fin_fun] using grassmannGraph_pred_degree (F := F)
              (V := Fin n → F) (k := 3) (by omega) (by rw [Module.finrank_fin_fun]; omega) W
          have h1sub := one_sub_edgeExpansion_eq hreg hD3_pos hA
          have hexp := (grassmann_expansion (F := F) (V := Fin n → F) (k := 3) (by omega)
            (by rw [Module.finrank_fin_fun]; omega) A hA).2
          rw [Module.finrank_fin_fun] at hexp
          have hrew : (#((A ×ˢ A).filter fun p ↦ (grassmannGraph F (Fin n → F) 3 2).Adj p.1 p.2) :
                ℝ) / ((Fintype.card (cubesThrough F x) : ℝ) * (D3 : ℝ)) =
              muThrough x S * (1 - edgeExpansion (grassmannGraph F (Fin n → F) 3 2) D3 A) := by
            have hAposR : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
            rw [h1sub, muThrough_eq, ← hAcard]
            field_simp
          rw [hrew]
          have hle_exp : 1 - edgeExpansion (grassmannGraph F (Fin n → F) 3 2) D3 A ≤
              muThrough x S + 1 / (q : ℝ) := by
            rw [← hμA]; convert hexp using 2
          by_cases hsmall : muThrough x S < ε / 5
          · have h1 : muThrough x S * (1 - edgeExpansion (grassmannGraph F (Fin n → F) 3 2) D3 A) ≤
                muThrough x S * (ε / 5 + 1 / (q : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) hμ_nn
            have h2 : 0 ≤ muThrough x S * (1 / (q : ℝ) + 1 / ((q : ℝ) * gamma d)) +
                (muThrough x S * lineDisagreeProb T x σ) / gamma d := by positivity
            have hdist : muThrough x S * (ε / 5 + 2 / (q : ℝ) + 1 / ((q : ℝ) * gamma d)) =
                muThrough x S * (ε / 5 + 1 / (q : ℝ)) +
                muThrough x S * (1 / (q : ℝ) + 1 / ((q : ℝ) * gamma d)) := by ring
            linarith only [h1, h2, hdist]
          · push Not at hsmall
            have hpx := pxsig_of_not_excellent (by omega) T hεpos x σ hnot hsmall
            have hμ_ub : muThrough x S ≤ (lineDisagreeProb T x σ + 1 / (q : ℝ)) / gamma d := by
              rw [le_div_iff₀ hγpos]; linarith
            calc
              muThrough x S * (1 - edgeExpansion (grassmannGraph F (Fin n → F) 3 2) D3 A)
                  ≤ muThrough x S * ((lineDisagreeProb T x σ + 1 / (q : ℝ)) / gamma d +
                    1 / (q : ℝ)) :=
                    mul_le_mul_of_nonneg_left (by linarith) hμ_nn
              _ = muThrough x S * (1 / (q : ℝ) + 1 / ((q : ℝ) * gamma d)) +
                    (muThrough x S * lineDisagreeProb T x σ) / gamma d := by
                    field_simp; ring
              _ ≤ muThrough x S * (ε / 5 + 2 / (q : ℝ) + 1 / ((q : ℝ) * gamma d)) +
                    (muThrough x S * lineDisagreeProb T x σ) / gamma d := by
                    have h0 : 0 ≤ muThrough x S * (ε / 5 + 1 / (q : ℝ)) := by positivity
                    have hdist : muThrough x S * (ε / 5 + 2 / (q : ℝ) + 1 / ((q : ℝ) * gamma d)) =
                        muThrough x S * (1 / (q : ℝ) + 1 / ((q : ℝ) * gamma d)) +
                        muThrough x S * (ε / 5 + 1 / (q : ℝ)) := by ring
                    linarith only [h0, hdist]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
          simp only [Finset.empty_product, Finset.filter_empty, Finset.card_empty, Nat.cast_zero,
            zero_div]
          positivity
      · simp only [eq_false hnot, ↓reduceIte, zero_div]; positivity
    have hsum_μ : ∑ σ : F, muThrough x (cubesWithVal T x σ) = 1 := by
      simp_rw [muThrough_eq, ← Finset.sum_div]
      rw [div_eq_one_iff_eq (ne_of_gt hNCpos)]
      have hpart : ∑ σ : F, (cubesWithVal T x σ).card = Fintype.card (cubesThrough F x) := by
        rw [← Finset.card_biUnion]
        · rw [show (Finset.univ.biUnion fun σ : F ↦ cubesWithVal T x σ) = Finset.univ from by
            ext C; simp [mem_cubesWithVal], Finset.card_univ]
        · intro σ₁ _ σ₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro C h1 h2
          exact hne (((mem_cubesWithVal T x σ₁ C).mp h1).symm.trans
            ((mem_cubesWithVal T x σ₂ C).mp h2))
      exact_mod_cast hpart
    calc
      (#(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
            (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧
            T.agreeOn p.1.1 p.2.1 ∧ ¬ IsExcellent T ε x (T.fn p.1.1 ⟨x, p.1.2⟩)) : ℝ) /
          ((Fintype.card (cubesThrough F x) : ℝ) * (D3 : ℝ))
          ≤ (∑ σ : F, if ¬ IsExcellent T ε x σ then
              (#(((cubesWithVal T x σ).image eC ×ˢ (cubesWithVal T x σ).image eC).filter fun p ↦
                (grassmannGraph F (Fin n → F) 3 2).Adj p.1 p.2) : ℝ)
            else 0) / ((Fintype.card (cubesThrough F x) : ℝ) * (D3 : ℝ)) :=
              div_le_div_of_nonneg_right hpart_σ (by positivity)
      _ = ∑ σ : F, (if ¬ IsExcellent T ε x σ then
              (#(((cubesWithVal T x σ).image eC ×ˢ (cubesWithVal T x σ).image eC).filter fun p ↦
                (grassmannGraph F (Fin n → F) 3 2).Adj p.1 p.2) : ℝ)
            else 0) / ((Fintype.card (cubesThrough F x) : ℝ) * (D3 : ℝ)) := Finset.sum_div _ _ _
      _ ≤ ∑ σ : F, (muThrough x (cubesWithVal T x σ) *
              (ε / 5 + 2 / (q : ℝ) + 1 / ((q : ℝ) * gamma d)) +
            (muThrough x (cubesWithVal T x σ) * lineDisagreeProb T x σ) / gamma d) :=
              Finset.sum_le_sum fun σ _ ↦ hσ_bound σ
      _ = (ε / 5 + 2 / (q : ℝ) + 1 / ((q : ℝ) * gamma d)) +
            (∑ σ : F, muThrough x (cubesWithVal T x σ) * lineDisagreeProb T x σ) / gamma d := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum_μ, one_mul, ← Finset.sum_div]
  have havg := avg_lineDisagreeProb_le (by omega) T
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  have hstep : (∑ x : Fin n → F,
        (#(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
          (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧
          T.agreeOn p.1.1 p.2.1 ∧ ¬ IsExcellent T ε x (T.fn p.1.1 ⟨x, p.1.2⟩)) : ℝ) /
        ((Fintype.card (cubesThrough F x) : ℝ) * (D3 : ℝ))) / (q : ℝ) ^ n ≤
      (ε / 5 + 2 / (q : ℝ) + 1 / ((q : ℝ) * gamma d)) + ((d : ℝ) / (q : ℝ)) / gamma d := by
    calc
      _ ≤ (∑ x : Fin n → F, ((ε / 5 + 2 / (q : ℝ) + 1 / ((q : ℝ) * gamma d)) +
            (∑ σ : F, muThrough x (cubesWithVal T x σ) * lineDisagreeProb T x σ) / gamma d)) /
            (q : ℝ) ^ n :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ ↦ hx_bound x) (le_of_lt hqn_pos)
      _ = (ε / 5 + 2 / (q : ℝ) + 1 / ((q : ℝ) * gamma d)) +
            ((∑ x : Fin n → F, ∑ σ : F,
              muThrough x (cubesWithVal T x σ) * lineDisagreeProb T x σ) / (q : ℝ) ^ n) /
              gamma d := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, add_div,
              mul_div_cancel_left₀ _ (ne_of_gt hqn_pos), ← Finset.sum_div]
            ring
      _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_right havg (le_of_lt hγpos))
  refine hstep.trans ?_
  have htail : 2 / (q : ℝ) + 1 / ((q : ℝ) * gamma d) + ((d : ℝ) / (q : ℝ)) / gamma d ≤ ε / 20 := by
    rw [gamma_eq]
    have hrew : 2 / (q : ℝ) + 1 / ((q : ℝ) * (1 / (1000 * (d : ℝ) ^ 3))) +
        ((d : ℝ) / (q : ℝ)) / (1 / (1000 * (d : ℝ) ^ 3)) =
        (2 + 1000 * (d : ℝ) ^ 3 + 1000 * (d : ℝ) ^ 4) / (q : ℝ) := by
      field_simp
    rw [hrew]
    have hd3 : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 6 := pow_le_pow_right₀ hdR (by omega)
    have hd4 : (d : ℝ) ^ 4 ≤ (d : ℝ) ^ 6 := pow_le_pow_right₀ hdR (by omega)
    have hd6 : (1 : ℝ) ≤ (d : ℝ) ^ 6 := one_le_pow₀ hdR
    have hnum : (2 + 1000 * (d : ℝ) ^ 3 + 1000 * (d : ℝ) ^ 4) / (q : ℝ) ≤
        (500000 * (d : ℝ) ^ 6) / (q : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hqposR)
    have h20 : (500000 * (d : ℝ) ^ 6) / (q : ℝ) =
        (10 ^ 7 * (d : ℝ) ^ 6 / (q : ℝ)) / 20 := by ring
    linarith
  linarith

end PassNonExcellent

end Papers.arxiv_2211_09341
