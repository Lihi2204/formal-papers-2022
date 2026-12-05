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

public import Papers.arxiv_2211_09341.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Line Disagreement, Repaired `lm: pxsig`, and Local Plurality Agreement

Formalizes the positive results in the first half of Section 3.1 of `arXiv:2211.09341`
unconditionally under standard Lean axioms:

1. **Repaired Lemma `lm: pxsig`** (`pxsig_repair`, `pxsig_of_not_excellent`): using the second
   singular value `< 1 / q` of the bipartite inclusion graph $G_2 = G(\mathcal{L}_x, \mathcal{C}_x)$
   and proving unconditionally for $n \ge 4$ that
   $\mu_x(\mathcal{C}_{x,\sigma}) \cdot \Pr_{\text{seq}}[T(C_1)|_\ell \ne T(C_2)|_\ell]
   \le p_{x,\sigma} + 1/q$, so any non-excellent pair $(x, \sigma)$ with
   $\mu_x(\mathcal{C}_{x,\sigma}) \ge \varepsilon / 5$ satisfies
   $\gamma \mu_x(\mathcal{C}_{x,\sigma}) < p_{x,\sigma} + 1 / q$.
2. **Lemma `lm: local agree`** (`local_agree_of_nonempty`, `local_agree`): for an excellent pair
   $(x, \sigma)$, the plurality function $f_{x,\sigma}$ agrees with $T(C)$ on at least a
   $1 - \gamma$ fraction of pairs $(C, y)$ with $C \in \mathcal{C}_{x,\sigma}$ and $y \in C$.

See `Papers/arxiv_2211_09341/PxsigCounterexample.lean` for the literal counterexample showing why
the $G_2$ spectral repair of Lemma `lm: pxsig` is necessary.

## Main results

- `Papers.arxiv_2211_09341.affThrough_le_iff`
- `Papers.arxiv_2211_09341.pxsig_repair`
- `Papers.arxiv_2211_09341.pxsig_of_not_excellent`
- `Papers.arxiv_2211_09341.pluralityFun_self`
- `Papers.arxiv_2211_09341.local_agree_of_nonempty`
- `Papers.arxiv_2211_09341.local_agree`
-/

public section

namespace Papers.arxiv_2211_09341

open Finset Module

/-! ### 1. Repaired Lemma `lm: pxsig` via `G₂` Spectral Transfer -/

section PxsigRepair

variable {F : Type*} [Field F]

/-- Containment of affine subspaces through `x` coincides with containment of their linear
directions under `affThroughEquivLin`. -/
theorem affThrough_le_iff {V : Type*} [AddCommGroup V] [Module F V] {x : V} {k₁ k₂ : ℕ}
    (W₁ : {W : AffSubspace F V k₁ // x ∈ W.carrier})
    (W₂ : {W : AffSubspace F V k₂ // x ∈ W.carrier}) :
    W₁.1.carrier ≤ W₂.1.carrier ↔
      (affThroughEquivLin x k₁ W₁).carrier ≤ (affThroughEquivLin x k₂ W₂).carrier := by
  rw [affThroughEquivLin_carrier, affThroughEquivLin_carrier]
  constructor
  · exact AffineSubspace.direction_le
  · intro hdir y hy
    rw [← AffineSubspace.mk'_eq W₁.2, AffineSubspace.mem_mk'] at hy
    rw [← AffineSubspace.mk'_eq W₂.2, AffineSubspace.mem_mk']
    exact hdir hy

/-- **Repaired Lemma `lm: pxsig` (`main4.tex:422-424`)**: for any `4 ≤ n`, cube table `T`, point
`x`, and value `σ`, the sequential and unconditional line-disagreement probabilities satisfy
`μ_x(C_{x,σ}) * seqLineDisagreeProb T x σ ≤ lineDisagreeProb T x σ + 1 / q`. -/
theorem pxsig_repair [Fintype F] {n d : ℕ} (hn : 4 ≤ n) (T : CubesTable F n d)
    (x : Fin n → F) (σ : F) :
    muThrough x (cubesWithVal T x σ) * seqLineDisagreeProb T x σ ≤
      lineDisagreeProb T x σ + 1 / (Fintype.card F : ℝ) := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  set S := cubesWithVal T x σ
  by_cases hS0 : S.card = 0
  · have hμ0 : muThrough x S = 0 := by rw [muThrough_eq, hS0, Nat.cast_zero, zero_div]
    have hseq0 : seqLineDisagreeProb T x σ = 0 := by
      rw [seqLineDisagreeProb_eq]; simp [S, hS0]
    have hline0 : lineDisagreeProb T x σ = 0 := by
      rw [lineDisagreeProb_eq]; simp [S, hS0]
    rw [hμ0, hseq0, hline0, mul_zero, zero_add]
    positivity
  have hSpos : 0 < S.card := Nat.pos_of_ne_zero hS0
  have hSposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  let eL : linesThrough F x ≃ LinSubspace F (Fin n → F) 1 := affThroughEquivLin x 1
  let eC : cubesThrough F x ≃ LinSubspace F (Fin n → F) 3 := affThroughEquivLin x 3
  obtain ⟨hreg2, hsv2⟩ := secondSingularValue_G2 (F := F) (m := n) hn
  let E : LinSubspace F (Fin n → F) 1 → LinSubspace F (Fin n → F) 3 → Prop :=
    fun L C ↦ L.carrier ≤ C.carrier
  set dA := Fintype.card (LinSubspace F (Fin (n - 1) → F) 2)
  set dB := qNum q 3
  have hdA_pos : 0 < dA :=
    card_linSubspace_pos (F := F) (V := Fin (n - 1) → F) (k := 2)
      (by rw [Module.finrank_fin_fun]; omega)
  have hdB_pos : 0 < dB := qNum_pos (by omega)
  have hdA_posR : (0 : ℝ) < (dA : ℝ) := by exact_mod_cast hdA_pos
  have hdB_posR : (0 : ℝ) < (dB : ℝ) := by exact_mod_cast hdB_pos
  set NL := Fintype.card (linesThrough F x)
  set NC := Fintype.card (cubesThrough F x)
  have hNL_eq : NL = Fintype.card (LinSubspace F (Fin n → F) 1) := Fintype.card_congr eL
  have hNC_eq : NC = Fintype.card (LinSubspace F (Fin n → F) 3) := Fintype.card_congr eC
  have hNL_pos : 0 < NL := by
    rw [hNL_eq]; exact card_linSubspace_pos (by rw [Module.finrank_fin_fun]; omega)
  have hNC_pos : 0 < NC := by
    rw [hNC_eq]; exact card_linSubspace_pos (by rw [Module.finrank_fin_fun]; omega)
  have hNL_posR : (0 : ℝ) < (NL : ℝ) := by exact_mod_cast hNL_pos
  have hNC_posR : (0 : ℝ) < (NC : ℝ) := by exact_mod_cast hNC_pos
  have hcard_mul : (NL : ℝ) * (dA : ℝ) = (NC : ℝ) * (dB : ℝ) := by
    rw [hNL_eq, hNC_eq]; exact_mod_cast hreg2.card_mul_eq
  have hcard_above : ∀ L : linesThrough F x,
      Fintype.card {C : cubesThrough F x // L.1.carrier ≤ C.1.carrier} = dA := fun L ↦ by
    have h1 : Fintype.card {C : cubesThrough F x // L.1.carrier ≤ C.1.carrier} =
        #(Finset.univ.filter fun C : LinSubspace F (Fin n → F) 3 ↦ E (eL L) C) := by
      rw [← Fintype.card_subtype]
      refine Fintype.card_congr
        { toFun := fun C ↦ ⟨eC C.1, (affThrough_le_iff L C.1).mp C.2⟩
          invFun := fun W ↦ ⟨eC.symm W.1, (affThrough_le_iff L (eC.symm W.1)).mpr (by
            change (eL L).carrier ≤ (eC (eC.symm W.1)).carrier
            rw [eC.apply_symm_apply]; exact W.2)⟩
          left_inv := fun C ↦ Subtype.ext (eC.symm_apply_apply C.1)
          right_inv := fun W ↦ Subtype.ext (eC.apply_symm_apply W.1) }
    rw [h1]
    exact hreg2.left_deg (eL L)
  set μ : ℝ := muThrough x S
  have hμ_eq : μ = (S.card : ℝ) / (NC : ℝ) := muThrough_eq x S
  have hμ_pos : 0 < μ := by rw [hμ_eq]; positivity
  let k : linesThrough F x → ℕ := fun L ↦ #(S.filter fun C ↦ L.1.carrier ≤ C.1.carrier)
  let dis : linesThrough F x → ℝ := fun L ↦
    ∑ C₁ ∈ S with L.1.carrier ≤ C₁.1.carrier,
      (#(S.filter fun C₂ ↦ L.1.carrier ≤ C₂.1.carrier ∧
          ∃ (y : Fin n → F) (h₁ : y ∈ C₁.1.carrier) (h₂ : y ∈ C₂.1.carrier),
            y ∈ L.1.carrier ∧ T.fn C₁.1 ⟨y, h₁⟩ ≠ T.fn C₂.1 ⟨y, h₂⟩) : ℝ)
  let δ : linesThrough F x → ℝ := fun L ↦ (k L : ℝ) / (dA : ℝ)
  let h : linesThrough F x → ℝ := fun L ↦ if k L = 0 then 0 else dis L / ((k L : ℝ) ^ 2)
  have hk_le_dA : ∀ L, k L ≤ dA := fun L ↦ by
    rw [← hcard_above L, Fintype.card_subtype]
    exact Finset.card_le_card fun C hC ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ C, (Finset.mem_filter.mp hC).2⟩
  have hδ0 : ∀ L, 0 ≤ δ L := fun _ ↦ by positivity
  have hδ1 : ∀ L, δ L ≤ 1 := fun L ↦ by
    dsimp only [δ]; rw [div_le_one hdA_posR]; exact_mod_cast hk_le_dA L
  have hdis_nn : ∀ L, 0 ≤ dis L := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hdis_le : ∀ L, dis L ≤ (k L : ℝ) ^ 2 := fun L ↦ by
    dsimp only [dis, k]
    calc
      ∑ C₁ ∈ S with L.1.carrier ≤ C₁.1.carrier,
          (#(S.filter fun C₂ ↦ L.1.carrier ≤ C₂.1.carrier ∧
            ∃ (y : Fin n → F) (h₁ : y ∈ C₁.1.carrier) (h₂ : y ∈ C₂.1.carrier),
              y ∈ L.1.carrier ∧ T.fn C₁.1 ⟨y, h₁⟩ ≠ T.fn C₂.1 ⟨y, h₂⟩) : ℝ)
          ≤ ∑ _C₁ ∈ S with L.1.carrier ≤ _C₁.1.carrier,
              (#(S.filter fun C₂ ↦ L.1.carrier ≤ C₂.1.carrier) : ℝ) := by
            refine Finset.sum_le_sum fun C₁ _ ↦ ?_
            exact_mod_cast Finset.card_le_card fun C₂ hC₂ ↦ by
              simp only [Finset.mem_filter] at hC₂ ⊢
              exact ⟨hC₂.1, hC₂.2.1⟩
      _ = (#(S.filter fun C₂ ↦ L.1.carrier ≤ C₂.1.carrier) : ℝ) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, sq]
  have hh0 : ∀ L, 0 ≤ h L := fun L ↦ by
    dsimp only [h]; split_ifs
    · exact le_rfl
    · exact div_nonneg (hdis_nn L) (sq_nonneg _)
  have hh1 : ∀ L, h L ≤ 1 := fun L ↦ by
    dsimp only [h]; split_ifs with hk0
    · exact zero_le_one
    · have hkpos : (0 : ℝ) < (k L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
      rw [div_le_one (sq_pos_of_pos hkpos)]
      exact hdis_le L
  have hdis_zero : ∀ L, k L = 0 → dis L = 0 := fun L hk0 ↦ by
    have hemp : (S.filter fun C ↦ L.1.carrier ≤ C.1.carrier) = ∅ := Finset.card_eq_zero.mp hk0
    dsimp only [dis]; rw [hemp, Finset.sum_empty]
  have hseq_term : ∀ L, dis L / (k L : ℝ) = (dA : ℝ) * δ L * h L := fun L ↦ by
    dsimp only [δ, h]
    by_cases hk0 : k L = 0
    · simp [hk0, hdis_zero L hk0]
    · simp only [hk0, ↓reduceIte]
      have hkR : (k L : ℝ) ≠ 0 := by exact_mod_cast hk0
      have hdA' : (dA : ℝ) ≠ 0 := ne_of_gt hdA_posR
      field_simp
  have hline_term : ∀ L, dis L / (dA : ℝ) = (dA : ℝ) * (δ L) ^ 2 * h L := fun L ↦ by
    dsimp only [δ, h]
    by_cases hk0 : k L = 0
    · simp [hk0, hdis_zero L hk0]
    · simp only [hk0, ↓reduceIte]
      have hkR : (k L : ℝ) ≠ 0 := by exact_mod_cast hk0
      have hdA' : (dA : ℝ) ≠ 0 := ne_of_gt hdA_posR
      field_simp
  have hratio_d : (dA : ℝ) / ((dB : ℝ) * (S.card : ℝ)) = 1 / (μ * (NL : ℝ)) := by
    rw [hμ_eq]
    have hNC' : (NC : ℝ) ≠ 0 := ne_of_gt hNC_posR
    have hNL' : (NL : ℝ) ≠ 0 := ne_of_gt hNL_posR
    have hS' : (S.card : ℝ) ≠ 0 := ne_of_gt hSposR
    have hdB' : (dB : ℝ) ≠ 0 := ne_of_gt hdB_posR
    rw [div_eq_div_iff (by positivity) (by positivity)]
    field_simp
    linarith only [hcard_mul]
  have hμseq_eq : μ * seqLineDisagreeProb T x σ =
    (∑ L : linesThrough F x, δ L * h L) / (NL : ℝ) := by
    rw [seqLineDisagreeProb_eq]
    have hS0' : (cubesWithVal T x σ).card ≠ 0 := hS0
    simp only [hS0', ↓reduceIte]
    have hswap : (∑ C₁ ∈ S, ∑ L : linesThrough F x with L.1.carrier ≤ C₁.1.carrier,
        (#(S.filter fun C₂ ↦ L.1.carrier ≤ C₂.1.carrier ∧
            ∃ (y : Fin n → F) (h₁ : y ∈ C₁.1.carrier) (h₂ : y ∈ C₂.1.carrier),
              y ∈ L.1.carrier ∧ T.fn C₁.1 ⟨y, h₁⟩ ≠ T.fn C₂.1 ⟨y, h₂⟩) : ℝ) / (k L : ℝ)) =
        ∑ L : linesThrough F x, dis L / (k L : ℝ) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun L _ ↦ ?_
      rw [← Finset.sum_filter, ← Finset.sum_div]
    have hsum1 : (∑ C₁ ∈ S, (∑ L : linesThrough F x with L.1.carrier ≤ C₁.1.carrier,
          (#(S.filter fun C₂ ↦ L.1.carrier ≤ C₂.1.carrier ∧
              ∃ (y : Fin n → F) (h₁ : y ∈ C₁.1.carrier) (h₂ : y ∈ C₂.1.carrier),
                y ∈ L.1.carrier ∧ T.fn C₁.1 ⟨y, h₁⟩ ≠ T.fn C₂.1 ⟨y, h₂⟩) : ℝ) /
            (k L : ℝ)) / (dB : ℝ)) / (S.card : ℝ) =
        (∑ L : linesThrough F x, (dA : ℝ) * δ L * h L) / ((dB : ℝ) * (S.card : ℝ)) := by
      rw [← Finset.sum_div, div_div, hswap]
      congr 1
      exact Finset.sum_congr rfl fun L _ ↦ hseq_term L
    have hcongr : (∑ C₁ ∈ S, (∑ L : linesThrough F x with L.1.carrier ≤ C₁.1.carrier,
          (#(S.filter fun C₂ ↦ L.1.carrier ≤ C₂.1.carrier ∧
              ∃ (y : Fin n → F) (h₁ : y ∈ C₁.1.carrier) (h₂ : y ∈ C₂.1.carrier),
                y ∈ L.1.carrier ∧ T.fn C₁.1 ⟨y, h₁⟩ ≠ T.fn C₂.1 ⟨y, h₂⟩) : ℝ) /
            (#(S.filter fun C₂ ↦ L.1.carrier ≤ C₂.1.carrier) : ℝ)) / (qNum q 3 : ℝ)) /
          (S.card : ℝ) =
        (∑ L : linesThrough F x, (dA : ℝ) * δ L * h L) / ((dB : ℝ) * (S.card : ℝ)) := by
      convert hsum1 using 2
    rw [hcongr]
    have hpull : ∑ L : linesThrough F x, (dA : ℝ) * δ L * h L =
        (dA : ℝ) * ∑ L : linesThrough F x, δ L * h L := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull,
      show μ * (((dA : ℝ) * ∑ L : linesThrough F x, δ L * h L) / ((dB : ℝ) * (S.card : ℝ))) =
        μ * ((dA : ℝ) / ((dB : ℝ) * (S.card : ℝ))) * ∑ L : linesThrough F x, δ L * h L by ring,
      hratio_d]
    have hμ' : μ ≠ 0 := ne_of_gt hμ_pos
    field_simp
  have hline_eq : lineDisagreeProb T x σ =
      ((∑ L : linesThrough F x, (δ L) ^ 2 * h L) / (NL : ℝ)) / μ := by
    rw [lineDisagreeProb_eq]
    have hS0' : (cubesWithVal T x σ).card ≠ 0 := hS0
    simp only [hS0', ↓reduceIte]
    have hswap : (∑ C₁ ∈ S, ∑ L : linesThrough F x with L.1.carrier ≤ C₁.1.carrier,
        (#(S.filter fun C₂ ↦ L.1.carrier ≤ C₂.1.carrier ∧
            ∃ (y : Fin n → F) (h₁ : y ∈ C₁.1.carrier) (h₂ : y ∈ C₂.1.carrier),
              y ∈ L.1.carrier ∧ T.fn C₁.1 ⟨y, h₁⟩ ≠ T.fn C₂.1 ⟨y, h₂⟩) : ℝ) / (dA : ℝ)) =
        ∑ L : linesThrough F x, dis L / (dA : ℝ) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun L _ ↦ ?_
      rw [← Finset.sum_filter, ← Finset.sum_div]
    have hsum1 : (∑ C₁ ∈ S, (∑ L : linesThrough F x with L.1.carrier ≤ C₁.1.carrier,
          (#(S.filter fun C₂ ↦ L.1.carrier ≤ C₂.1.carrier ∧
              ∃ (y : Fin n → F) (h₁ : y ∈ C₁.1.carrier) (h₂ : y ∈ C₂.1.carrier),
                y ∈ L.1.carrier ∧ T.fn C₁.1 ⟨y, h₁⟩ ≠ T.fn C₂.1 ⟨y, h₂⟩) : ℝ) /
            (Fintype.card {C : cubesThrough F x // L.1.carrier ≤ C.1.carrier} : ℝ)) /
          (dB : ℝ)) / (S.card : ℝ) =
        (∑ L : linesThrough F x, (dA : ℝ) * (δ L) ^ 2 * h L) / ((dB : ℝ) * (S.card : ℝ)) := by
      simp_rw [hcard_above]
      rw [← Finset.sum_div, div_div, hswap]
      congr 1
      exact Finset.sum_congr rfl fun L _ ↦ hline_term L
    have hcongr : (∑ C₁ ∈ S, (∑ L : linesThrough F x with L.1.carrier ≤ C₁.1.carrier,
          (#(S.filter fun C₂ ↦ L.1.carrier ≤ C₂.1.carrier ∧
              ∃ (y : Fin n → F) (h₁ : y ∈ C₁.1.carrier) (h₂ : y ∈ C₂.1.carrier),
                y ∈ L.1.carrier ∧ T.fn C₁.1 ⟨y, h₁⟩ ≠ T.fn C₂.1 ⟨y, h₂⟩) : ℝ) /
            (Fintype.card {C : cubesThrough F x // L.1.carrier ≤ C.1.carrier} : ℝ)) /
          (qNum q 3 : ℝ)) / (S.card : ℝ) =
        (∑ L : linesThrough F x, (dA : ℝ) * (δ L) ^ 2 * h L) / ((dB : ℝ) * (S.card : ℝ)) := by
      convert hsum1 using 2
    rw [hcongr]
    have hpull : ∑ L : linesThrough F x, (dA : ℝ) * (δ L) ^ 2 * h L =
        (dA : ℝ) * ∑ L : linesThrough F x, (δ L) ^ 2 * h L := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull,
      show ((dA : ℝ) * ∑ L : linesThrough F x, (δ L) ^ 2 * h L) / ((dB : ℝ) * (S.card : ℝ)) =
        ((dA : ℝ) / ((dB : ℝ) * (S.card : ℝ))) * ∑ L : linesThrough F x, (δ L) ^ 2 * h L by ring,
      hratio_d]
    have hμ' : μ ≠ 0 := ne_of_gt hμ_pos
    field_simp
  let f : LinSubspace F (Fin n → F) 3 → ℝ := fun W ↦
    (if eC.symm W ∈ S then (1 : ℝ) else 0) - μ
  have hf0 : ∑ W : LinSubspace F (Fin n → F) 3, f W = 0 := by
    simp only [f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Equiv.sum_comp eC (fun W ↦ if eC.symm W ∈ S then (1 : ℝ) else 0)]
    simp only [Equiv.symm_apply_apply, Finset.sum_boole]
    have hfilt : (Finset.univ.filter fun C : cubesThrough F x ↦ C ∈ S) = S := by ext C; simp
    rw [hfilt, ← hNC_eq, hμ_eq, mul_div_cancel₀ _ (ne_of_gt hNC_posR), sub_self]
  have hf_sq : (∑ W : LinSubspace F (Fin n → F) 3, (f W) ^ 2) /
      (Fintype.card (LinSubspace F (Fin n → F) 3) : ℝ) ≤ μ := by
    rw [← hNC_eq]
    have hsq : ∀ W, (f W) ^ 2 =
        (if eC.symm W ∈ S then (1 : ℝ) else 0) * (1 - 2 * μ) + μ ^ 2 := fun W ↦ by
      by_cases hW : eC.symm W ∈ S
      · simp [f, hW]; ring
      · simp [f, hW]
    simp_rw [hsq, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    rw [← Equiv.sum_comp eC (fun W ↦ if eC.symm W ∈ S then (1 : ℝ) else 0)]
    simp only [Equiv.symm_apply_apply, Finset.sum_boole]
    have hfilt : (Finset.univ.filter fun C : cubesThrough F x ↦ C ∈ S) = S := by ext C; simp
    rw [hfilt, ← hNC_eq]
    have hμNC : (NC : ℝ) * μ = (S.card : ℝ) := by rw [hμ_eq]; field_simp
    have heq : ((S.card : ℝ) * (1 - 2 * μ) + (NC : ℝ) * μ ^ 2) / (NC : ℝ) = μ * (1 - μ) := by
      rw [← hμNC]; field_simp; ring
    rw [heq]; nlinarith only [hμ_pos]
  have hMf : ∀ L : linesThrough F x, biadjMean E dA f (eL L) = δ L - μ := fun L ↦ by
    have hlin : biadjMean E dA f (eL L) =
        biadjMean E dA (fun W ↦ if eC.symm W ∈ S then 1 else 0) (eL L) -
          biadjMean E dA (fun _ ↦ μ) (eL L) := by
      simp only [biadjMean_eq_sum, f, Finset.sum_sub_distrib, sub_div]
    rw [hlin, biadjMean_const hreg2 hdA_pos μ (eL L)]
    congr 1
    rw [biadjMean_eq_sum]
    dsimp only [δ, k]
    congr 1
    rw [Finset.sum_boole]
    congr 1
    refine Finset.card_bij (fun W _ ↦ eC.symm W) (fun W hW ↦ ?_)
      (fun _ _ _ _ heq ↦ eC.symm.injective heq)
      (fun C hC ↦ ⟨eC C, ?_, eC.symm_apply_apply C⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW ⊢
      refine ⟨hW.2, (affThrough_le_iff L (eC.symm W)).mpr ?_⟩
      change (eL L).carrier ≤ (eC (eC.symm W)).carrier
      rw [eC.apply_symm_apply]; exact hW.1
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
      exact ⟨(affThrough_le_iff L C).mp hC.2, by simpa only [Equiv.symm_apply_apply] using hC.1⟩
  have hvar_δ : (∑ L : linesThrough F x, (δ L - μ) ^ 2) / (NL : ℝ) ≤ (1 / (q : ℝ)) ^ 2 * μ := by
    have hcon := biadjMean_sq_le_secondSingularValue_sq hreg2 hdA_pos hdB_pos hf0
    have hsum_eq : ∑ L : linesThrough F x, (δ L - μ) ^ 2 =
        ∑ L : LinSubspace F (Fin n → F) 1, (biadjMean E dA f L) ^ 2 := by
      rw [← Equiv.sum_comp eL (fun L ↦ (biadjMean E dA f L) ^ 2)]
      refine Finset.sum_congr rfl fun L _ ↦ by rw [hMf L]
    rw [hsum_eq, hNL_eq]
    have hsv_sq : (secondSingularValue E dA) ^ 2 ≤ (1 / (q : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (secondSingularValue_nonneg E dA) (le_of_lt hsv2) 2
    calc
      (∑ L : LinSubspace F (Fin n → F) 1, (biadjMean E dA f L) ^ 2) /
          (Fintype.card (LinSubspace F (Fin n → F) 1) : ℝ)
          ≤ (secondSingularValue E dA) ^ 2 *
              ((∑ W : LinSubspace F (Fin n → F) 3, (f W) ^ 2) /
                (Fintype.card (LinSubspace F (Fin n → F) 3) : ℝ)) := hcon
      _ ≤ (1 / (q : ℝ)) ^ 2 * μ :=
            mul_le_mul hsv_sq hf_sq
              (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _))
              (by positivity)
  have havg_δ : (∑ L : linesThrough F x, δ L) / (NL : ℝ) = μ := by
    have hsum_k : (∑ L : linesThrough F x, (k L : ℝ)) = (S.card : ℝ) * (dB : ℝ) := by
      have h1 : ∑ L : linesThrough F x, k L = ∑ _C ∈ S, dB := by
        simp_rw [k, Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun C _ ↦ ?_
        rw [← Finset.card_filter, ← hreg2.right_deg (eC C)]
        refine Finset.card_bij (fun L _ ↦ eL L) (fun L hL ↦ ?_)
          (fun _ _ _ _ heq ↦ eL.injective heq)
          (fun L hL ↦ ⟨eL.symm L, ?_, eL.apply_symm_apply L⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL ⊢
          exact (affThrough_le_iff L C).mp hL
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL ⊢
          refine (affThrough_le_iff (eL.symm L) C).mpr ?_
          change (eL (eL.symm L)).carrier ≤ (eC C).carrier
          rw [eL.apply_symm_apply]; exact hL
      rw [Finset.sum_const, smul_eq_mul] at h1
      exact_mod_cast h1
    simp only [δ]
    rw [← Finset.sum_div, div_div, mul_comm (dA : ℝ), hsum_k, hcard_mul, hμ_eq]
    have hdB' : (dB : ℝ) ≠ 0 := ne_of_gt hdB_posR
    have hNC' : (NC : ℝ) ≠ 0 := ne_of_gt hNC_posR
    field_simp
  have hδh_sq : (∑ L : linesThrough F x, (δ L * h L) ^ 2) / (NL : ℝ) ≤ μ := by
    rw [← havg_δ]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun L _ ↦ ?_) (le_of_lt hNL_posR)
    have h0d := hδ0 L; have h1d := hδ1 L; have h0h := hh0 L; have h1h := hh1 L
    have hmul : δ L * h L ≤ δ L := mul_le_of_le_one_right h0d h1h
    have hmul2 : (δ L * h L) ^ 2 ≤ (δ L) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg h0d h0h) hmul 2
    have hsq_le : (δ L) ^ 2 ≤ δ L := by nlinarith only [h0d, h1d]
    exact hmul2.trans hsq_le
  have hcs : ((∑ L : linesThrough F x, (δ L * h L) * (μ - δ L)) / (NL : ℝ)) ^ 2 ≤
      (μ / (q : ℝ)) ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (linesThrough F x))
      (fun L ↦ δ L * h L) (fun L ↦ μ - δ L)
    have hdiv : ((∑ L : linesThrough F x, (δ L * h L) * (μ - δ L)) / (NL : ℝ)) ^ 2 ≤
        ((∑ L : linesThrough F x, (δ L * h L) ^ 2) / (NL : ℝ)) *
          ((∑ L : linesThrough F x, (δ L - μ) ^ 2) / (NL : ℝ)) := by
      rw [div_pow, div_mul_div_comm, ← sq, div_le_div_iff_of_pos_right (sq_pos_of_pos hNL_posR)]
      have heq_sq : ∑ L : linesThrough F x, (μ - δ L) ^ 2 =
          ∑ L : linesThrough F x, (δ L - μ) ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [← heq_sq]
      exact h1
    calc
      ((∑ L : linesThrough F x, (δ L * h L) * (μ - δ L)) / (NL : ℝ)) ^ 2
          ≤ ((∑ L : linesThrough F x, (δ L * h L) ^ 2) / (NL : ℝ)) *
              ((∑ L : linesThrough F x, (δ L - μ) ^ 2) / (NL : ℝ)) := hdiv
      _ ≤ μ * ((1 / (q : ℝ)) ^ 2 * μ) :=
            mul_le_mul hδh_sq hvar_δ
              (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (le_of_lt hNL_posR))
              (le_of_lt hμ_pos)
      _ = (μ / (q : ℝ)) ^ 2 := by ring
  have hdiff_le : (∑ L : linesThrough F x, (δ L * h L) * (μ - δ L)) / (NL : ℝ) ≤ μ / (q : ℝ) := by
    have habs : |(∑ L : linesThrough F x, (δ L * h L) * (μ - δ L)) / (NL : ℝ)| ≤ μ / (q : ℝ) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt hcs).trans_eq (Real.sqrt_sq (by positivity))
    exact (le_abs_self _).trans habs
  have hident : μ * seqLineDisagreeProb T x σ - lineDisagreeProb T x σ =
      ((∑ L : linesThrough F x, (δ L * h L) * (μ - δ L)) / (NL : ℝ)) / μ := by
    rw [hμseq_eq, hline_eq]
    have hsum_sub : ∑ L : linesThrough F x, (δ L * h L) * (μ - δ L) =
        μ * (∑ L : linesThrough F x, δ L * h L) - ∑ L : linesThrough F x, (δ L) ^ 2 * h L := by
      have hexp : ∀ L, (δ L * h L) * (μ - δ L) = μ * (δ L * h L) - (δ L) ^ 2 * h L :=
        fun _ ↦ by ring
      simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum_sub, sub_div, mul_div_assoc, sub_div, mul_div_cancel_left₀ _ (ne_of_gt hμ_pos)]
  have hbound : μ * seqLineDisagreeProb T x σ - lineDisagreeProb T x σ ≤ 1 / (q : ℝ) := by
    rw [hident]
    calc
      ((∑ L : linesThrough F x, (δ L * h L) * (μ - δ L)) / (NL : ℝ)) / μ
          ≤ (μ / (q : ℝ)) / μ := div_le_div_of_nonneg_right hdiff_le (le_of_lt hμ_pos)
      _ = 1 / (q : ℝ) := by field_simp
  linarith only [hbound]

/-- Non-excellent corollary of `pxsig_repair`: if `(x, σ)` is not excellent and
`μ_x(C_{x,σ}) ≥ ε / 5`, then `gamma d * μ_x(C_{x,σ}) < lineDisagreeProb T x σ + 1 / q`. -/
theorem pxsig_of_not_excellent [Fintype F] {n d : ℕ} (hn : 4 ≤ n) (T : CubesTable F n d)
    {ε : ℝ} (hε : 0 < ε) (x : Fin n → F) (σ : F)
    (hnot : ¬ IsExcellent T ε x σ) (hμ : ε / 5 ≤ muThrough x (cubesWithVal T x σ)) :
    gamma d * muThrough x (cubesWithVal T x σ) <
      lineDisagreeProb T x σ + 1 / (Fintype.card F : ℝ) := by
  have hseq : gamma d < seqLineDisagreeProb T x σ := by
    by_contra hle
    push Not at hle
    exact hnot ((isExcellent_iff T ε x σ).mpr ⟨hμ, hle⟩)
  have hμpos : 0 < muThrough x (cubesWithVal T x σ) := by linarith
  have h1 : gamma d * muThrough x (cubesWithVal T x σ) <
      muThrough x (cubesWithVal T x σ) * seqLineDisagreeProb T x σ := by
    rw [mul_comm (muThrough x _)]
    exact mul_lt_mul_of_pos_right hseq hμpos
  exact lt_of_lt_of_le h1 (pxsig_repair hn T x σ)

end PxsigRepair

/-! ### 2. Local Plurality Agreement (Lemma `lm: local agree`) -/

section LocalAgree

variable {F : Type*} [Field F]

/-- Plurality vote `pluralityFun T x σ x` at the basepoint `x` equals `σ` whenever
`C_{x,σ}` is nonempty. -/
theorem pluralityFun_self [Fintype F] {n d : ℕ} (T : CubesTable F n d)
    (x : Fin n → F) (σ : F) (hS : (cubesWithVal T x σ).Nonempty) :
    pluralityFun T x σ x = σ := by
  classical
  rw [pluralityFun_eq]
  have hfilt : ((cubesWithVal T x σ).filter fun C ↦ x ∈ C.1.carrier) = cubesWithVal T x σ := by
    ext C; simp [C.2]
  have hne : ((cubesWithVal T x σ).filter fun C ↦ x ∈ C.1.carrier).Nonempty := by
    rw [hfilt]; exact hS
  simp only [hne, ↓reduceDIte]
  let φ : {C : cubesThrough F x // C ∈ (cubesWithVal T x σ).filter fun C ↦ x ∈ C.1.carrier} → F :=
    fun C ↦ T.fn C.1.1 ⟨x, (Finset.mem_filter.mp C.2).2⟩
  have hconst : ∀ C, φ C = σ := fun C ↦ (mem_cubesWithVal T x σ C.1).mp (Finset.mem_filter.mp C.2).1
  by_contra hne_val
  have hle := card_le_card_pluralityVal φ σ
  have hL : #(Finset.univ.filter fun C ↦ φ C = σ) =
      Fintype.card {C : cubesThrough F x //
        C ∈ (cubesWithVal T x σ).filter fun C ↦ x ∈ C.1.carrier} := by
    rw [show (Finset.univ.filter fun C ↦ φ C = σ) = Finset.univ from by ext C; simp [hconst C],
      Finset.card_univ]
  have hR : #(Finset.univ.filter fun C ↦ φ C = pluralityVal φ) = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro C hC
    have hval := (Finset.mem_filter.mp hC).2
    rw [hconst C] at hval
    exact hne_val hval.symm
  have hpos : 0 < Fintype.card {C : cubesThrough F x //
      C ∈ (cubesWithVal T x σ).filter fun C ↦ x ∈ C.1.carrier} := by
    rw [Fintype.card_coe]; exact Finset.card_pos.mpr hne
  omega

/-- The unique affine line through `x` and `y` (`y ≠ x`). -/
private noncomputable def lineThroughPt {n : ℕ} (x y : Fin n → F) (hy : y ≠ x) :
    linesThrough F x :=
  ⟨⟨AffineSubspace.mk' x (Submodule.span F {y - x}),
      ⟨x, AffineSubspace.self_mem_mk' _ _⟩,
      by rw [AffineSubspace.direction_mk', finrank_span_singleton (sub_ne_zero.mpr hy)]⟩,
    AffineSubspace.self_mem_mk' _ _⟩

private lemma lineThroughPt_le_iff {n : ℕ} (x y : Fin n → F) (hy : y ≠ x) (C : cubesThrough F x) :
    (lineThroughPt x y hy).1.carrier ≤ C.1.carrier ↔ y ∈ C.1.carrier := by
  rw [affThrough_le_iff]
  simp only [lineThroughPt, affThroughEquivLin_carrier, AffineSubspace.direction_mk',
    Submodule.span_singleton_le_iff_mem]
  rw [← AffineSubspace.mk'_eq C.2, AffineSubspace.mem_mk', AffineSubspace.direction_mk',
    vsub_eq_sub]

private lemma mem_lineThroughPt {n : ℕ} (x y : Fin n → F) (hy : y ≠ x) :
    y ∈ (lineThroughPt x y hy).1.carrier := by
  change y ∈ AffineSubspace.mk' x (Submodule.span F {y - x})
  rw [AffineSubspace.mem_mk', vsub_eq_sub]
  exact Submodule.subset_span (Set.mem_singleton _)

/-- Count of ordered cube pairs `(C₁, C₂)` in `cubesWithVal T x σ` containing `L` that disagree on
some point of `L`. -/
private noncomputable def lineDisagreePairCount [Fintype F] {n d : ℕ} (T : CubesTable F n d)
    (x : Fin n → F) (σ : F) (L : linesThrough F x) : ℝ := by
  classical
  let S := cubesWithVal T x σ
  exact ∑ C₁ ∈ S with L.1.carrier ≤ C₁.1.carrier,
    (#(S.filter fun C₂ ↦ L.1.carrier ≤ C₂.1.carrier ∧
        ∃ (z : Fin n → F) (h₁ : z ∈ C₁.1.carrier) (h₂ : z ∈ C₂.1.carrier),
          z ∈ L.1.carrier ∧ T.fn C₁.1 ⟨z, h₁⟩ ≠ T.fn C₂.1 ⟨z, h₂⟩) : ℝ)

/-- Pointwise plurality-collision bound at a point `y ≠ x`: the number of cubes in `C_{x,σ}`
through `y` disagreeing with `pluralityFun T x σ y` is bounded by the normalized line disagreement
pair count along `lineThroughPt x y hy`. -/
private lemma local_agree_pt_bound [Fintype F] {n d : ℕ} (T : CubesTable F n d)
    (x : Fin n → F) (σ : F) (y : Fin n → F) (hy : y ≠ x)
    [DecidablePred fun C : cubesThrough F x ↦
      ∃ h : y ∈ C.1.carrier, pluralityFun T x σ y ≠ T.fn C.1 ⟨y, h⟩]
    [DecidablePred fun C : cubesThrough F x ↦ (lineThroughPt x y hy).1.carrier ≤ C.1.carrier] :
    let S := cubesWithVal T x σ
    let L := lineThroughPt x y hy
    (#(S.filter fun C ↦ ∃ h : y ∈ C.1.carrier, pluralityFun T x σ y ≠ T.fn C.1 ⟨y, h⟩) : ℝ) ≤
      lineDisagreePairCount T x σ L /
        (#(S.filter fun C ↦ L.1.carrier ≤ C.1.carrier) : ℝ) := by
  classical
  dsimp only
  set S := cubesWithVal T x σ
  set L := lineThroughPt x y hy
  set Sy := S.filter fun C ↦ y ∈ C.1.carrier
  set kL := #(S.filter fun C ↦ L.1.carrier ≤ C.1.carrier)
  have hSy_eq : Sy = S.filter fun C ↦ L.1.carrier ≤ C.1.carrier := by
    ext C; simp only [Sy, Finset.mem_filter, L, lineThroughPt_le_iff x y hy C]
  have hSy_card : Sy.card = kL := by rw [hSy_eq]
  by_cases hSy0 : Sy.card = 0
  · have hemp : Sy = ∅ := Finset.card_eq_zero.mp hSy0
    have hzero : (S.filter fun C ↦ ∃ h : y ∈ C.1.carrier,
        pluralityFun T x σ y ≠ T.fn C.1 ⟨y, h⟩) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro C hC
      obtain ⟨hCS, hyC, _⟩ := Finset.mem_filter.mp hC
      have : C ∈ Sy := Finset.mem_filter.mpr ⟨hCS, hyC⟩
      rw [hemp] at this; exact Finset.notMem_empty C this
    rw [hzero, Finset.card_empty, Nat.cast_zero]
    unfold lineDisagreePairCount
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hSy_ne : Sy.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hSy0)
  have hSy_posR : (0 : ℝ) < (kL : ℝ) := by
    rw [← hSy_card]; exact_mod_cast Nat.pos_of_ne_zero hSy0
  let φ : {C : cubesThrough F x // C ∈ Sy} → F := fun C ↦
    T.fn C.1.1 ⟨y, (Finset.mem_filter.mp C.2).2⟩
  have hfy_eq : pluralityFun T x σ y = pluralityVal φ := by
    rw [pluralityFun_eq]
    have hSy_ne' : ((cubesWithVal T x σ).filter fun C ↦ y ∈ C.1.carrier).Nonempty := hSy_ne
    simp only [hSy_ne', ↓reduceDIte]
    rfl
  have hcoll := card_collision_le_mul_card_pluralityVal φ
  have hcard_idx : Fintype.card {C : cubesThrough F x // C ∈ Sy} = kL := by
    rw [Fintype.card_coe, hSy_card]
  have htot_pair : #(Finset.univ.filter fun p : {C // C ∈ Sy} × {C // C ∈ Sy} ↦ φ p.1 = φ p.2) +
      #(Finset.univ.filter fun p : {C // C ∈ Sy} × {C // C ∈ Sy} ↦ φ p.1 ≠ φ p.2) =
      kL * kL := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_prod, hcard_idx]
  have htot_single : #(Finset.univ.filter fun C : {C // C ∈ Sy} ↦ φ C = pluralityVal φ) +
      #(Finset.univ.filter fun C : {C // C ∈ Sy} ↦ pluralityVal φ ≠ φ C) = kL := by
    have heq : (Finset.univ.filter fun C : {C // C ∈ Sy} ↦ pluralityVal φ ≠ φ C) =
        Finset.univ.filter fun C : {C // C ∈ Sy} ↦ ¬ (φ C = pluralityVal φ) := by
      ext C
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ne_comm
    rw [heq, Finset.card_filter_add_card_filter_not, Finset.card_univ, hcard_idx]
  have hnat_ineq : kL * #(Finset.univ.filter fun C : {C // C ∈ Sy} ↦ pluralityVal φ ≠ φ C) ≤
      #(Finset.univ.filter fun p : {C // C ∈ Sy} × {C // C ∈ Sy} ↦ φ p.1 ≠ φ p.2) := by
    rw [hcard_idx] at hcoll
    have hmul : kL * #(Finset.univ.filter fun C : {C // C ∈ Sy} ↦ φ C = pluralityVal φ) +
        kL * #(Finset.univ.filter fun C : {C // C ∈ Sy} ↦ pluralityVal φ ≠ φ C) = kL * kL := by
      rw [← mul_add, htot_single]
    omega
  have hleft_eq : #(S.filter fun C ↦ ∃ h : y ∈ C.1.carrier,
      pluralityFun T x σ y ≠ T.fn C.1 ⟨y, h⟩) =
      #(Finset.univ.filter fun C : {C // C ∈ Sy} ↦ pluralityVal φ ≠ φ C) := by
    refine Finset.card_bij
      (fun C hC ↦ ⟨C, Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hC).1, (Finset.mem_filter.mp hC).2.choose⟩⟩)
      (fun C hC ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← hfy_eq]; exact (Finset.mem_filter.mp hC).2.choose_spec⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun C hC ↦ ⟨C.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp C.2).1,
        (Finset.mem_filter.mp C.2).2, by
          rw [hfy_eq]; exact (Finset.mem_filter.mp hC).2⟩, Subtype.ext rfl⟩)
  have hright_le : (#(Finset.univ.filter fun p : {C // C ∈ Sy} × {C // C ∈ Sy} ↦ φ p.1 ≠ φ p.2) :
      ℝ) ≤ lineDisagreePairCount T x σ L := by
    have hnat : #(Finset.univ.filter fun p : {C // C ∈ Sy} × {C // C ∈ Sy} ↦ φ p.1 ≠ φ p.2) ≤
        ∑ C₁ ∈ S with L.1.carrier ≤ C₁.1.carrier,
          #(S.filter fun C₂ ↦ L.1.carrier ≤ C₂.1.carrier ∧
            ∃ (z : Fin n → F) (h₁ : z ∈ C₁.1.carrier) (h₂ : z ∈ C₂.1.carrier),
              z ∈ L.1.carrier ∧ T.fn C₁.1 ⟨z, h₁⟩ ≠ T.fn C₂.1 ⟨z, h₂⟩) := by
      rw [← hSy_eq]
      have hsum_pair : #(Finset.univ.filter fun p : {C // C ∈ Sy} × {C // C ∈ Sy} ↦
          φ p.1 ≠ φ p.2) =
          ∑ C₁ ∈ Sy, #(Sy.filter fun C₂ ↦ ∃ (h₁ : y ∈ C₁.1.carrier) (h₂ : y ∈ C₂.1.carrier),
            T.fn C₁.1 ⟨y, h₁⟩ ≠ T.fn C₂.1 ⟨y, h₂⟩) := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        have h1 : ∀ C₁ : {C // C ∈ Sy},
            (∑ C₂ : {C // C ∈ Sy}, if φ C₁ ≠ φ C₂ then 1 else 0) =
            #(Sy.filter fun C₂ ↦ ∃ (h₁ : y ∈ C₁.1.1.carrier) (h₂ : y ∈ C₂.1.carrier),
              T.fn C₁.1.1 ⟨y, h₁⟩ ≠ T.fn C₂.1 ⟨y, h₂⟩) := fun C₁ ↦ by
          rw [← Finset.card_filter]
          refine Finset.card_bij (fun C₂ _ ↦ C₂.1)
            (fun C₂ hC₂ ↦ Finset.mem_filter.mpr ⟨C₂.2, (Finset.mem_filter.mp C₁.2).2,
              (Finset.mem_filter.mp C₂.2).2, (Finset.mem_filter.mp hC₂).2⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun C₂ hC₂ ↦ ⟨⟨C₂, (Finset.mem_filter.mp hC₂).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                obtain ⟨h₁, h₂, hneq⟩ := (Finset.mem_filter.mp hC₂).2
                exact hneq⟩, rfl⟩)
        simp_rw [h1]
        exact Finset.sum_coe_sort Sy (fun C₁ ↦
          #(Sy.filter fun C₂ ↦ ∃ (h₁ : y ∈ C₁.1.carrier) (h₂ : y ∈ C₂.1.carrier),
            T.fn C₁.1 ⟨y, h₁⟩ ≠ T.fn C₂.1 ⟨y, h₂⟩))
      rw [hsum_pair]
      refine Finset.sum_le_sum fun C₁ _ ↦ Finset.card_le_card fun C₂ hC₂ ↦ ?_
      obtain ⟨hC₂Sy, h₁, h₂, hneq⟩ := Finset.mem_filter.mp hC₂
      have hC₂L := Finset.mem_filter.mp (hSy_eq ▸ hC₂Sy)
      exact Finset.mem_filter.mpr ⟨hC₂L.1, hC₂L.2, y, h₁, h₂, mem_lineThroughPt x y hy, hneq⟩
    have hcast : (#(Finset.univ.filter fun p : {C // C ∈ Sy} × {C // C ∈ Sy} ↦ φ p.1 ≠ φ p.2) :
        ℝ) ≤ (∑ C₁ ∈ S with L.1.carrier ≤ C₁.1.carrier,
          #(S.filter fun C₂ ↦ L.1.carrier ≤ C₂.1.carrier ∧
            ∃ (z : Fin n → F) (h₁ : z ∈ C₁.1.carrier) (h₂ : z ∈ C₂.1.carrier),
              z ∈ L.1.carrier ∧ T.fn C₁.1 ⟨z, h₁⟩ ≠ T.fn C₂.1 ⟨z, h₂⟩) : ℕ) := by
      exact_mod_cast hnat
    unfold lineDisagreePairCount
    have hcast' : (#(Finset.univ.filter fun p : {C // C ∈ Sy} × {C // C ∈ Sy} ↦ φ p.1 ≠ φ p.2) :
        ℝ) ≤ ∑ C₁ ∈ S with L.1.carrier ≤ C₁.1.carrier,
          (#(S.filter fun C₂ ↦ L.1.carrier ≤ C₂.1.carrier ∧
            ∃ (z : Fin n → F) (h₁ : z ∈ C₁.1.carrier) (h₂ : z ∈ C₂.1.carrier),
              z ∈ L.1.carrier ∧ T.fn C₁.1 ⟨z, h₁⟩ ≠ T.fn C₂.1 ⟨z, h₂⟩) : ℝ) := by
      simpa only [Nat.cast_sum] using hcast
    convert hcast'
  have hgoal : (#(S.filter fun C ↦ ∃ h : y ∈ C.1.carrier,
        pluralityFun T x σ y ≠ T.fn C.1 ⟨y, h⟩) : ℝ) ≤
      lineDisagreePairCount T x σ L / (kL : ℝ) := by
    rw [le_div_iff₀ hSy_posR, mul_comm, hleft_eq]
    have hnatR : (kL : ℝ) * (#(Finset.univ.filter fun C : {C // C ∈ Sy} ↦ pluralityVal φ ≠ φ C) :
        ℝ) ≤ (#(Finset.univ.filter fun p : {C // C ∈ Sy} × {C // C ∈ Sy} ↦ φ p.1 ≠ φ p.2) : ℝ) :=
      by exact_mod_cast hnat_ineq
    exact hnatR.trans hright_le
  convert hgoal

/-- Double-summation identity relating the line-normalized disagreement sum to
`seqLineDisagreeProb T x σ`. -/
private lemma local_agree_seq_sum [Fintype F] {n d : ℕ} (T : CubesTable F n d)
    (x : Fin n → F) (σ : F) (hS : (cubesWithVal T x σ).Nonempty)
    [Fintype (linesThrough F x)]
    [∀ L : linesThrough F x, DecidablePred fun C : cubesThrough F x ↦ L.1.carrier ≤ C.1.carrier] :
    let S := cubesWithVal T x σ
    ∑ L : linesThrough F x,
        lineDisagreePairCount T x σ L / (#(S.filter fun C ↦ L.1.carrier ≤ C.1.carrier) : ℝ) =
      (S.card : ℝ) * (qNum (Fintype.card F) 3 : ℝ) * seqLineDisagreeProb T x σ := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  set S := cubesWithVal T x σ
  have hSpos : 0 < S.card := Finset.card_pos.mpr hS
  have hSposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  rw [seqLineDisagreeProb_eq]
  have hS0 : (cubesWithVal T x σ).card ≠ 0 := Nat.ne_of_gt hSpos
  simp only [hS0, ↓reduceIte]
  have hswap : (∑ C₁ ∈ S, ∑ L : linesThrough F x with L.1.carrier ≤ C₁.1.carrier,
      (#(S.filter fun C₂ ↦ L.1.carrier ≤ C₂.1.carrier ∧
          ∃ (z : Fin n → F) (h₁ : z ∈ C₁.1.carrier) (h₂ : z ∈ C₂.1.carrier),
            z ∈ L.1.carrier ∧ T.fn C₁.1 ⟨z, h₁⟩ ≠ T.fn C₂.1 ⟨z, h₂⟩) : ℝ) /
        (#(S.filter fun C ↦ L.1.carrier ≤ C.1.carrier) : ℝ)) =
      ∑ L : linesThrough F x,
        lineDisagreePairCount T x σ L / (#(S.filter fun C ↦ L.1.carrier ≤ C.1.carrier) : ℝ) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    unfold lineDisagreePairCount
    rw [← Finset.sum_filter, ← Finset.sum_div]
    convert rfl
  have hq3_pos : (0 : ℝ) < (qNum q 3 : ℝ) := by
    exact_mod_cast qNum_pos (q := q) (m := 3) (by omega)
  have hcongr : (∑ C₁ ∈ S, (∑ L : linesThrough F x with L.1.carrier ≤ C₁.1.carrier,
        (#(S.filter fun C₂ ↦ L.1.carrier ≤ C₂.1.carrier ∧
            ∃ (z : Fin n → F) (h₁ : z ∈ C₁.1.carrier) (h₂ : z ∈ C₂.1.carrier),
              z ∈ L.1.carrier ∧ T.fn C₁.1 ⟨z, h₁⟩ ≠ T.fn C₂.1 ⟨z, h₂⟩) : ℝ) /
          (#(S.filter fun C₂ ↦ L.1.carrier ≤ C₂.1.carrier) : ℝ)) / (qNum q 3 : ℝ)) /
        (S.card : ℝ) =
      (∑ L : linesThrough F x,
        lineDisagreePairCount T x σ L / (#(S.filter fun C ↦ L.1.carrier ≤ C.1.carrier) : ℝ)) /
        ((S.card : ℝ) * (qNum q 3 : ℝ)) := by
    rw [← Finset.sum_div, div_div, mul_comm (qNum q 3 : ℝ), hswap]
  rw [hcongr]
  exact (mul_div_cancel₀ _ (mul_ne_zero (ne_of_gt hSposR) (ne_of_gt hq3_pos))).symm

/-- **Lemma `lm: local agree` (`main4.tex:434-467`)** (nonempty-set form):
if `C_{x,σ}` is nonempty and `seqLineDisagreeProb T x σ ≤ gamma d`, then the plurality function
`pluralityFun T x σ` agrees with `T(C)` on at least a `1 - gamma d` fraction of pairs
`(C, y)` with `C ∈ C_{x,σ}` and `y ∈ C`. -/
theorem local_agree_of_nonempty [Fintype F] [DecidableEq F] {n d : ℕ} (T : CubesTable F n d)
    (x : Fin n → F) (σ : F) (hS : (cubesWithVal T x σ).Nonempty)
    (hseq : seqLineDisagreeProb T x σ ≤ gamma d)
    [∀ C : cubesThrough F x, Fintype C.1.carrier] :
    let S := cubesWithVal T x σ
    1 - gamma d ≤
      (∑ C ∈ S, (#(Finset.univ.filter fun y : C.1.carrier ↦
          pluralityFun T x σ y.1 = T.fn C.1 y) : ℝ) / (Fintype.card C.1.carrier : ℝ)) /
        (S.card : ℝ) := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  set S := cubesWithVal T x σ
  have hSpos : 0 < S.card := Finset.card_pos.mpr hS
  have hSposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hq3_pos : 0 < q ^ 3 := pow_pos (by omega) 3
  have hq3_posR : (0 : ℝ) < (q : ℝ) ^ 3 := by exact_mod_cast hq3_pos
  have hcardC : ∀ C : cubesThrough F x, Fintype.card C.1.carrier = q ^ 3 := fun C ↦ by
    simpa [Nat.card_eq_fintype_card] using natCard_affSubspace_points C.1
  let f := pluralityFun T x σ
  have hcomp_eq : (∑ C ∈ S, (#(Finset.univ.filter fun y : C.1.carrier ↦
        f y.1 = T.fn C.1 y) : ℝ) / (Fintype.card C.1.carrier : ℝ)) / (S.card : ℝ) =
      1 - (∑ C ∈ S, (#(Finset.univ.filter fun y : C.1.carrier ↦
        f y.1 ≠ T.fn C.1 y) : ℝ)) / ((S.card : ℝ) * (q : ℝ) ^ 3) := by
    have hsplit : ∀ C ∈ S,
        (#(Finset.univ.filter fun y : C.1.carrier ↦ f y.1 = T.fn C.1 y) : ℝ) /
            (Fintype.card C.1.carrier : ℝ) =
          1 - (#(Finset.univ.filter fun y : C.1.carrier ↦ f y.1 ≠ T.fn C.1 y) : ℝ) /
            (q : ℝ) ^ 3 := fun C _ ↦ by
      have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset C.1.carrier))
        (fun y ↦ f y.1 = T.fn C.1 y)
      rw [Finset.card_univ, hcardC C] at hadd
      have haddR : (#(Finset.univ.filter fun y : C.1.carrier ↦ f y.1 = T.fn C.1 y) : ℝ) +
          (#(Finset.univ.filter fun y : C.1.carrier ↦ f y.1 ≠ T.fn C.1 y) : ℝ) = (q : ℝ) ^ 3 := by
        exact_mod_cast hadd
      rw [hcardC C, Nat.cast_pow]
      field_simp
      linarith only [haddR]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, ← Finset.sum_div, sub_div, div_self (ne_of_gt hSposR), div_div,
        mul_comm ((q : ℝ) ^ 3)]
  have hfx : f x = σ := pluralityFun_self T x σ hS
  have hsum_dis_eq : (∑ C ∈ S, (#(Finset.univ.filter fun y : C.1.carrier ↦
        f y.1 ≠ T.fn C.1 y) : ℝ)) =
      ∑ y ∈ Finset.univ.erase x,
        (#(S.filter fun C ↦ ∃ h : y ∈ C.1.carrier, f y ≠ T.fn C.1 ⟨y, h⟩) : ℝ) := by
    have hC_eq : ∀ C ∈ S, #(Finset.univ.filter fun y : C.1.carrier ↦ f y.1 ≠ T.fn C.1 y) =
        #((Finset.univ.erase x).filter fun y ↦ ∃ h : y ∈ C.1.carrier, f y ≠ T.fn C.1 ⟨y, h⟩) := by
      intro C hCS
      refine Finset.card_bij (fun y _ ↦ y.1) (fun y hy ↦ ?_)
        (fun _ _ _ _ heq ↦ Subtype.ext heq)
        (fun y hy ↦ ?_)
      · have hneq : f y.1 ≠ T.fn C.1 y := (Finset.mem_filter.mp hy).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, y.2, hneq⟩
        intro hxy
        apply hneq
        have hyx : y = ⟨x, C.2⟩ := Subtype.ext hxy
        rw [hyx, hfx, (mem_cubesWithVal T x σ C).mp hCS]
      · obtain ⟨_, hyC, hneq⟩ := Finset.mem_filter.mp hy
        exact ⟨⟨y, hyC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneq⟩, rfl⟩
    have hnat : ∑ C ∈ S, #(Finset.univ.filter fun y : C.1.carrier ↦ f y.1 ≠ T.fn C.1 y) =
        ∑ y ∈ Finset.univ.erase x,
          #(S.filter fun C ↦ ∃ h : y ∈ C.1.carrier, f y ≠ T.fn C.1 ⟨y, h⟩) := by
      rw [Finset.sum_congr rfl hC_eq]
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    exact_mod_cast hnat
  have hfib_card : ∀ L : linesThrough F x,
      #((Finset.univ.erase x).filter fun y ↦ y ∈ L.1.carrier) = q - 1 := fun L ↦ by
    have hcardL : Fintype.card L.1.carrier = q := by
      simpa [Nat.card_eq_fintype_card, pow_one] using natCard_affSubspace_points L.1
    have h1 : #((Finset.univ.erase x).filter fun y ↦ y ∈ L.1.carrier) =
        Fintype.card {y : L.1.carrier // y.1 ≠ x} := by
      rw [Fintype.card_subtype]
      refine Finset.card_bij (fun y hy ↦ ⟨y, (Finset.mem_filter.mp hy).2⟩)
        (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_erase.mp (Finset.mem_filter.mp hy).1).1⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun y hy ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨(Finset.mem_filter.mp hy).2, Finset.mem_univ _⟩, y.2⟩, rfl⟩)
    rw [h1]
    have hcompl := Fintype.card_subtype_compl (fun y : L.1.carrier ↦ y.1 = x)
    have hsing : Fintype.card {y : L.1.carrier // y.1 = x} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨⟨x, L.2⟩, rfl⟩, fun ⟨⟨_, _⟩, hy⟩ ↦ Subtype.ext (Subtype.ext hy)⟩
    rw [hcompl, hcardL, hsing]
  let lineTerm : linesThrough F x → ℝ := fun L ↦
    lineDisagreePairCount T x σ L / (#(S.filter fun C ↦ L.1.carrier ≤ C.1.carrier) : ℝ)
  have hdis_sum_le : (∑ y ∈ Finset.univ.erase x,
        (#(S.filter fun C ↦ ∃ h : y ∈ C.1.carrier, f y ≠ T.fn C.1 ⟨y, h⟩) : ℝ)) ≤
      ((q - 1 : ℕ) : ℝ) * ∑ L : linesThrough F x, lineTerm L := by
    have hstep1 : (∑ y ∈ Finset.univ.erase x,
          (#(S.filter fun C ↦ ∃ h : y ∈ C.1.carrier, f y ≠ T.fn C.1 ⟨y, h⟩) : ℝ)) ≤
        ∑ y ∈ Finset.univ.erase x,
          ∑ L : linesThrough F x, if y ∈ L.1.carrier then lineTerm L else 0 := by
      refine Finset.sum_le_sum fun y hy ↦ ?_
      have hne : y ≠ x := (Finset.mem_erase.mp hy).1
      have huniq : ∀ L : linesThrough F x,
          y ∈ L.1.carrier ↔ L = lineThroughPt x y hne := fun L ↦ by
        constructor
        · intro hyL
          refine Subtype.ext (AffSubspace.ext ?_)
          rw [← AffineSubspace.mk'_eq L.2]
          change AffineSubspace.mk' x L.1.carrier.direction =
            AffineSubspace.mk' x (Submodule.span F {y - x})
          congr 1
          have hle : Submodule.span F {y - x} ≤ L.1.carrier.direction :=
            (Submodule.span_singleton_le_iff_mem _ _).mpr
              (AffineSubspace.vsub_mem_direction hyL L.2)
          exact (Submodule.eq_of_le_of_finrank_eq hle
            (by rw [finrank_span_singleton (sub_ne_zero.mpr hne), L.1.direction_finrank_eq])).symm
        · rintro rfl; exact mem_lineThroughPt x y hne
      simp only [huniq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact local_agree_pt_bound T x σ y hne
    refine hstep1.trans_eq ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hfib_card L]
  have hseq_sum : ∑ L : linesThrough F x, lineTerm L =
      (S.card : ℝ) * (qNum q 3 : ℝ) * seqLineDisagreeProb T x σ :=
    local_agree_seq_sum T x σ hS
  have hmul_q3 : ((q - 1 : ℕ) : ℝ) * (qNum q 3 : ℝ) ≤ (q : ℝ) ^ 3 := by
    have hnat : (q - 1) * qNum q 3 ≤ q ^ 3 := by
      rw [mul_comm, qNum_mul_sub_one q 3 (by omega)]; exact Nat.sub_le _ _
    exact_mod_cast hnat
  have hseq_nn : 0 ≤ seqLineDisagreeProb T x σ := by
    rw [seqLineDisagreeProb_eq]
    have hS0 : (cubesWithVal T x σ).card ≠ 0 := Nat.ne_of_gt hSpos
    simp only [hS0, ↓reduceIte]
    refine div_nonneg (Finset.sum_nonneg fun C₁ _ ↦
      div_nonneg (Finset.sum_nonneg fun L _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hdis_frac : (∑ C ∈ S, (#(Finset.univ.filter fun y : C.1.carrier ↦
        f y.1 ≠ T.fn C.1 y) : ℝ)) / ((S.card : ℝ) * (q : ℝ) ^ 3) ≤ gamma d := by
    rw [hsum_dis_eq]
    calc
      (∑ y ∈ Finset.univ.erase x,
            (#(S.filter fun C ↦ ∃ h : y ∈ C.1.carrier, f y ≠ T.fn C.1 ⟨y, h⟩) : ℝ)) /
          ((S.card : ℝ) * (q : ℝ) ^ 3)
          ≤ (((q - 1 : ℕ) : ℝ) * ∑ L : linesThrough F x, lineTerm L) /
              ((S.card : ℝ) * (q : ℝ) ^ 3) :=
            div_le_div_of_nonneg_right hdis_sum_le (by positivity)
      _ = (((q - 1 : ℕ) : ℝ) * (qNum q 3 : ℝ) / (q : ℝ) ^ 3) * seqLineDisagreeProb T x σ := by
            rw [hseq_sum]
            have hS' : (S.card : ℝ) ≠ 0 := ne_of_gt hSposR
            calc
              ((q - 1 : ℕ) : ℝ) *
                    ((S.card : ℝ) * (qNum q 3 : ℝ) * seqLineDisagreeProb T x σ) /
                  ((S.card : ℝ) * (q : ℝ) ^ 3)
                  = ((S.card : ℝ) * (((q - 1 : ℕ) : ℝ) * (qNum q 3 : ℝ) *
                      seqLineDisagreeProb T x σ)) / ((S.card : ℝ) * (q : ℝ) ^ 3) := by ring
              _ = (((q - 1 : ℕ) : ℝ) * (qNum q 3 : ℝ) * seqLineDisagreeProb T x σ) /
                    (q : ℝ) ^ 3 := mul_div_mul_left _ _ hS'
              _ = (((q - 1 : ℕ) : ℝ) * (qNum q 3 : ℝ) / (q : ℝ) ^ 3) *
                    seqLineDisagreeProb T x σ := by ring
      _ ≤ 1 * seqLineDisagreeProb T x σ :=
            mul_le_mul_of_nonneg_right ((div_le_one hq3_posR).mpr hmul_q3) hseq_nn
      _ = seqLineDisagreeProb T x σ := one_mul _
      _ ≤ gamma d := hseq
  dsimp only
  change 1 - gamma d ≤ (∑ C ∈ S, (#(Finset.univ.filter fun y : C.1.carrier ↦
        f y.1 = T.fn C.1 y) : ℝ) / (Fintype.card C.1.carrier : ℝ)) / (S.card : ℝ)
  rw [hcomp_eq]
  linarith only [hdis_frac]

/-- **Lemma `lm: local agree` (`main4.tex:434-467`)** for any excellent pair `(x, σ)` with
`0 < ε`. -/
theorem local_agree [Fintype F] [DecidableEq F] {n d : ℕ} (T : CubesTable F n d) {ε : ℝ}
    (hε : 0 < ε) (x : Fin n → F) (σ : F) (hex : IsExcellent T ε x σ)
    [∀ C : cubesThrough F x, Fintype C.1.carrier] :
    let S := cubesWithVal T x σ
    1 - gamma d ≤
      (∑ C ∈ S, (#(Finset.univ.filter fun y : C.1.carrier ↦
          pluralityFun T x σ y.1 = T.fn C.1 y) : ℝ) / (Fintype.card C.1.carrier : ℝ)) /
        (S.card : ℝ) := by
  have ⟨hμ, hseq⟩ := (isExcellent_iff T ε x σ).mp hex
  have hS : (cubesWithVal T x σ).Nonempty := by
    classical
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 : muThrough x (cubesWithVal T x σ) = 0 := by rw [muThrough_eq, hemp]; simp
    linarith
  exact local_agree_of_nonempty T x σ hS hseq

end LocalAgree

end Papers.arxiv_2211_09341
