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

public import Papers.arxiv_2211_09341.PassNonExcellent
public import Papers.arxiv_2211_09341.MeasureBumps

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
# Pruning Disagreeing Cubes (`lm: pass dxsig`, `lm: pass fxsig`)

Formalizes Lemmas `lm: pass dxsig` (`main4.tex:656-693`) and `lm: pass fxsig`
(`main4.tex:601-605, 705-737`) of `arXiv:2211.09341` unconditionally under standard Lean axioms:

1. **Lemma `lm: pass dxsig`** (`pass_dxsig`): the contribution of excellent pairs $(x, \sigma)$
   in $X$ with $C_1 \in \mathcal{D}_{x,\sigma}$ is at most $7 \gamma \varepsilon$.
2. **Lemma `lm: pass fxsig`** (`pass_fxsig`): at least $\varepsilon / 4$ of the pass probability
   comes from excellent pairs $(x, \sigma), (y, \tau) \in X$ with
   $C_1, C_2 \in \mathcal{F}_{x,\sigma} \cap \mathcal{F}_{y,\tau}$.

## Main results

- `Papers.arxiv_2211_09341.pass_dxsig` (Lemma `lm: pass dxsig`)
- `Papers.arxiv_2211_09341.pass_fxsig` (Lemma `lm: pass fxsig`)
-/

public section

namespace Papers.arxiv_2211_09341

open Finset Module

section PruningLemmas

variable {F : Type*} [Field F]

/-- Helper 1 for `pass_dxsig`: for fixed excellent `(x, σ)` and `C₁ ∈ D_{x,σ}`, at most a `d / q`
fraction of adjacent cubes `C₂` through `x` agree with `C₁` while lying outside `D_{x,σ}`. -/
private lemma pass_dxsig_bad_plane [Fintype F] {n d : ℕ} (hn : 6 ≤ n) (hd : 1 ≤ d)
    (hq : (11 * d) ^ 9 < Fintype.card F) (T : CubesTable F n d) {ε : ℝ}
    (hε : 10 ^ 7 * (d : ℝ) ^ 6 / (Fintype.card F : ℝ) ≤ ε)
    (x : Fin n → F) (σ : F) (hex : IsExcellent T ε x σ)
    (C₁ : cubesThrough F x) (hC₁ : C₁ ∈ disagreeCubes T x σ)
    [Fintype (cubesThrough F x)]
    [DecidableRel (affineGrassmannGraph F (Fin n → F) 3 2).Adj] [DecidableRel T.agreeOn]
    [DecidablePred fun C₂ : cubesThrough F x ↦ C₂ ∈ disagreeCubes T x σ] :
    (#(Finset.univ.filter fun C₂ : cubesThrough F x ↦
        (affineGrassmannGraph F (Fin n → F) 3 2).Adj C₁.1 C₂.1 ∧
        T.agreeOn C₁.1 C₂.1 ∧ C₂ ∉ disagreeCubes T x σ) : ℝ) ≤
      ((d : ℝ) / (Fintype.card F : ℝ)) *
        ((Fintype.card F * qNum (Fintype.card F) 3 * qNum (Fintype.card F) (n - 3) : ℕ) : ℝ) := by
  classical
  set q := Fintype.card F
  have hd_le_q : d ≤ q := by
    have h11 : (11 * d) ^ 9 = 2357947691 * d ^ 9 := by rw [mul_pow]; norm_num
    have : d ≤ d ^ 9 := Nat.le_self_pow (by omega) d
    omega
  have hq_ge : 2 * 10 ^ 9 < q := by
    have h11 : (11 * d) ^ 9 = 2357947691 * d ^ 9 := by rw [mul_pow]; norm_num
    have : 1 ≤ d ^ 9 := Nat.one_le_pow 9 d (by omega)
    omega
  set D3 := q * qNum q 3 * qNum q (n - 3)
  let eC := affThroughEquivLin (F := F) (V := Fin n → F) x 3
  set g := localPoly T x σ
  have hg_rm := (localPoly_spec hn hd hq T hε x σ hex).1
  set Dxs := disagreeCubes T x σ
  have hC₁_mem := (mem_disagreeCubes T x σ C₁).mp hC₁
  have hne_g : T.fn C₁.1 ≠ fun y : C₁.1.carrier ↦ g y.1 := by
    intro heq
    exact hC₁_mem.2 ((mem_agreeCubes T x σ C₁).mpr ⟨hC₁_mem.1, fun y ↦ congrFun heq y⟩)
  have hsz := schwartz_zippel_plane_through_point hd_le_q C₁.1 x C₁.2
    (T.isDegLe C₁.1) (IsDegLeOnAffSubspace.of_reedMuller hg_rm C₁.1.carrier) hne_g
  let GoodP := Finset.univ.filter fun
    P : {P : AffSubspace F (Fin n → F) 2 // x ∈ P.carrier ∧ P.carrier ≤ C₁.1.carrier} ↦
      ∀ (y : Fin n → F) (hy : y ∈ P.1.carrier), T.fn C₁.1 ⟨y, P.2.2 hy⟩ = g y
  have hcardP_tot : Fintype.card {P : AffSubspace F (Fin n → F) 2 //
      x ∈ P.carrier ∧ P.carrier ≤ C₁.1.carrier} = qNum q 3 := by
    let eP : {P : AffSubspace F (Fin n → F) 2 // x ∈ P.carrier ∧ P.carrier ≤ C₁.1.carrier} ≃
        {L : LinSubspace F (Fin n → F) 2 // L.carrier ≤ (eC C₁).carrier} :=
      { toFun := fun P ↦ ⟨affThroughEquivLin x 2 ⟨P.1, P.2.1⟩,
          (affThrough_le_iff ⟨P.1, P.2.1⟩ C₁).mp P.2.2⟩
        invFun := fun L ↦
          let P := (affThroughEquivLin x 2).symm L.1
          ⟨P.1, P.2, (affThrough_le_iff P C₁).mpr (by
            change ((affThroughEquivLin x 2) ((affThroughEquivLin x 2).symm L.1)).carrier ≤
              (eC C₁).carrier
            rw [(affThroughEquivLin x 2).apply_symm_apply]; exact L.2)⟩
        left_inv := fun P ↦ Subtype.ext <|
          congrArg (fun Q : {P : AffSubspace F (Fin n → F) 2 // x ∈ P.carrier} ↦ Q.1)
            ((affThroughEquivLin x 2).symm_apply_apply ⟨P.1, P.2.1⟩)
        right_inv := fun L ↦ Subtype.ext ((affThroughEquivLin x 2).apply_symm_apply L.1) }
    rw [Fintype.card_congr eP, Fintype.card_subtype]
    simpa [(eC C₁).finrank_eq] using card_linSubspace_below_pred (F := F) (V := Fin n → F)
      (k := 3) (by omega) (eC C₁)
  have hcard_above_P : ∀ P : AffSubspace F (Fin n → F) 2, x ∈ P.carrier →
      P.carrier ≤ C₁.1.carrier →
      #(Finset.univ.filter fun C₂ : cubesThrough F x ↦
        C₂.1 ≠ C₁.1 ∧ P.carrier ≤ C₂.1.carrier) = q * qNum q (n - 3) := by
    intro P hxP hPC₁
    have htotP : Fintype.card {C : AffSubspace F (Fin n → F) 3 // P.carrier ≤ C.carrier} =
        qNum q (n - 2) := by
      rw [Fintype.card_congr (affAboveEquivQuot (by omega : 2 ≤ 3) P)]
      have hdim : Module.finrank F ((Fin n → F) ⧸ P.carrier.direction) = n - 2 := by
        have h1 := Submodule.finrank_quotient_add_finrank P.carrier.direction
        rw [P.direction_finrank_eq, Module.finrank_fin_fun] at h1; omega
      simpa [hdim] using card_linSubspace_one (F := F) (V := (Fin n → F) ⧸ P.carrier.direction)
    have h1 : #(Finset.univ.filter fun C₂ : cubesThrough F x ↦
          C₂.1 ≠ C₁.1 ∧ P.carrier ≤ C₂.1.carrier) =
        Fintype.card {C : {C : AffSubspace F (Fin n → F) 3 // P.carrier ≤ C.carrier} //
          C.1 ≠ C₁.1} := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr
        { toFun := fun C₂ ↦ ⟨⟨C₂.1.1, C₂.2.2⟩, C₂.2.1⟩
          invFun := fun C₂ ↦ ⟨⟨C₂.1.1, C₂.1.2 hxP⟩, C₂.2, C₂.1.2⟩
          left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
    rw [h1]
    have hc := Fintype.card_subtype_compl
      (fun C : {C : AffSubspace F (Fin n → F) 3 // P.carrier ≤ C.carrier} ↦ C.1 = C₁.1)
    have hsing : Fintype.card {C : {C : AffSubspace F (Fin n → F) 3 // P.carrier ≤ C.carrier} //
        C.1 = C₁.1} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨⟨C₁.1, hPC₁⟩, rfl⟩,
        fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Subtype.ext h)⟩
    have hqsub : qNum q (n - 2) - 1 = q * qNum q (n - 3) := by
      rw [show n - 2 = (n - 3) + 1 by omega, qNum_succ']; omega
    rw [hc, htotP, hsing, hqsub]
  have hcount_le : #(Finset.univ.filter fun C₂ : cubesThrough F x ↦
        (affineGrassmannGraph F (Fin n → F) 3 2).Adj C₁.1 C₂.1 ∧
        T.agreeOn C₁.1 C₂.1 ∧ C₂ ∉ Dxs) ≤ GoodP.card * (q * qNum q (n - 3)) := by
    have hsub : (Finset.univ.filter fun C₂ : cubesThrough F x ↦
          (affineGrassmannGraph F (Fin n → F) 3 2).Adj C₁.1 C₂.1 ∧
          T.agreeOn C₁.1 C₂.1 ∧ C₂ ∉ Dxs) ⊆
        GoodP.biUnion fun P ↦ Finset.univ.filter fun C₂ : cubesThrough F x ↦
          C₂.1 ≠ C₁.1 ∧ P.1.carrier ≤ C₂.1.carrier := by
      intro C₂ hC₂
      obtain ⟨hadj, hag, hnotD⟩ := (Finset.mem_filter.mp hC₂).2
      have hC₂S : C₂ ∈ cubesWithVal T x σ := by
        rw [mem_cubesWithVal]
        have h1 := ((agreeOn_iff T C₁.1 C₂.1).mp hag) x C₁.2 C₂.2
        rw [← h1]
        exact (mem_cubesWithVal T x σ C₁).mp hC₁_mem.1
      have hC₂F : C₂ ∈ agreeCubes T x σ := by
        by_contra hnotF
        exact hnotD ((mem_disagreeCubes T x σ C₂).mpr ⟨hC₂S, hnotF⟩)
      have hC₂g := ((mem_agreeCubes T x σ C₂).mp hC₂F).2
      have hadj' := (affineGrassmannGraph_adj C₁.1 C₂.1).mp hadj
      let P : {P : AffSubspace F (Fin n → F) 2 // x ∈ P.carrier ∧ P.carrier ≤ C₁.1.carrier} :=
        ⟨⟨C₁.1.carrier ⊓ C₂.1.carrier, hadj'.2.1, hadj'.2.2⟩, ⟨C₁.2, C₂.2⟩, inf_le_left⟩
      refine Finset.mem_biUnion.mpr ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_univ P, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ C₂, hadj'.1.symm, inf_le_right⟩⟩
      intro y hy
      have h1 := ((agreeOn_iff T C₁.1 C₂.1).mp hag) y hy.1 hy.2
      exact h1.trans (hC₂g ⟨y, hy.2⟩)
    calc
      _ ≤ (GoodP.biUnion fun P ↦ Finset.univ.filter fun C₂ : cubesThrough F x ↦
            C₂.1 ≠ C₁.1 ∧ P.1.carrier ≤ C₂.1.carrier).card := Finset.card_le_card hsub
      _ ≤ ∑ P ∈ GoodP, #(Finset.univ.filter fun C₂ : cubesThrough F x ↦
            C₂.1 ≠ C₁.1 ∧ P.1.carrier ≤ C₂.1.carrier) := Finset.card_biUnion_le
      _ = GoodP.card * (q * qNum q (n - 3)) := by
            rw [Finset.sum_congr rfl fun P _ ↦ hcard_above_P P.1 P.2.1 P.2.2,
              Finset.sum_const, smul_eq_mul]
  have hGoodP_le : (GoodP.card : ℝ) ≤ ((d : ℝ) / (q : ℝ)) * (qNum q 3 : ℝ) := by
    have hq3pos : (0 : ℝ) < (qNum q 3 : ℝ) := by
      exact_mod_cast qNum_pos (q := q) (m := 3) (by omega)
    have hsz' : (GoodP.card : ℝ) / (qNum q 3 : ℝ) ≤ (d : ℝ) / (q : ℝ) := by
      rw [← hcardP_tot]; convert hsz using 2
    exact (div_le_iff₀ hq3pos).mp hsz'
  have hres : (#(Finset.univ.filter fun C₂ : cubesThrough F x ↦
        (affineGrassmannGraph F (Fin n → F) 3 2).Adj C₁.1 C₂.1 ∧
        T.agreeOn C₁.1 C₂.1 ∧ C₂ ∉ Dxs) : ℝ) ≤ ((d : ℝ) / (q : ℝ)) * (D3 : ℝ) := by
    calc
      (#(Finset.univ.filter fun C₂ : cubesThrough F x ↦
          (affineGrassmannGraph F (Fin n → F) 3 2).Adj C₁.1 C₂.1 ∧
          T.agreeOn C₁.1 C₂.1 ∧ C₂ ∉ Dxs) : ℝ)
          ≤ (GoodP.card : ℝ) * ((q * qNum q (n - 3) : ℕ) : ℝ) := by exact_mod_cast hcount_le
      _ ≤ (((d : ℝ) / (q : ℝ)) * (qNum q 3 : ℝ)) * ((q * qNum q (n - 3) : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hGoodP_le (Nat.cast_nonneg _)
      _ = ((d : ℝ) / (q : ℝ)) * (D3 : ℝ) := by dsimp only [D3]; push_cast; ring
  dsimp only [Dxs, D3, q] at hres
  convert hres

/-- Helper 2 for `pass_dxsig`: for fixed excellent `(x, σ)`, passing edges from `D_{x,σ}` have
density at most `((d + 1) / q) * μ_x(D_{x,σ}) + 5 * γ * μ_x(F_{x,σ})^2`. -/
private lemma pass_dxsig_sigma_bound [Fintype F] {n d : ℕ} (hn : 6 ≤ n) (hd : 1 ≤ d)
    (hq : (11 * d) ^ 9 < Fintype.card F) (T : CubesTable F n d) {ε : ℝ}
    (hε : 10 ^ 7 * (d : ℝ) ^ 6 / (Fintype.card F : ℝ) ≤ ε)
    (x : Fin n → F) (σ : F) (hex : IsExcellent T ε x σ)
    [Fintype (cubesThrough F x)]
    [DecidableRel (affineGrassmannGraph F (Fin n → F) 3 2).Adj] [DecidableRel T.agreeOn]
    [DecidablePred fun C : cubesThrough F x ↦ C ∈ disagreeCubes T x σ] :
    (#(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
        (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧
        T.agreeOn p.1.1 p.2.1 ∧ p.1 ∈ disagreeCubes T x σ) : ℝ) /
      ((Fintype.card (cubesThrough F x) : ℝ) *
        ((Fintype.card F * qNum (Fintype.card F) 3 * qNum (Fintype.card F) (n - 3) : ℕ) : ℝ)) ≤
      (((d : ℝ) + 1) / (Fintype.card F : ℝ)) * muThrough x (disagreeCubes T x σ) +
      5 * gamma d * (muThrough x (agreeCubes T x σ)) ^ 2 := by
  classical
  set q := Fintype.card F
  have hq_ge : 2 * 10 ^ 9 < q := by
    have h11 : (11 * d) ^ 9 = 2357947691 * d ^ 9 := by rw [mul_pow]; norm_num
    have : 1 ≤ d ^ 9 := Nat.one_le_pow 9 d (by omega)
    omega
  set D3 := q * qNum q 3 * qNum q (n - 3)
  have hD3_pos : 0 < D3 :=
    Nat.mul_pos (Nat.mul_pos (by omega) (qNum_pos (by omega))) (qNum_pos (by omega))
  let eC := affThroughEquivLin (F := F) (V := Fin n → F) x 3
  have hreg : ∀ W : LinSubspace F (Fin n → F) 3,
      (Finset.univ.filter fun W' ↦ (grassmannGraph F (Fin n → F) 3 2).Adj W W').card = D3 :=
    fun W ↦ by
      simpa [D3, Module.finrank_fin_fun] using grassmannGraph_pred_degree (F := F)
        (V := Fin n → F) (k := 3) (by omega) (by rw [Module.finrank_fin_fun]; omega) W
  set Dxs := disagreeCubes T x σ
  set AD := Dxs.image eC
  have hbad_plane : ∀ C₁ ∈ Dxs,
      (#(Finset.univ.filter fun C₂ : cubesThrough F x ↦
          (affineGrassmannGraph F (Fin n → F) 3 2).Adj C₁.1 C₂.1 ∧
          T.agreeOn C₁.1 C₂.1 ∧ C₂ ∉ Dxs) : ℝ) ≤ ((d : ℝ) / (q : ℝ)) * (D3 : ℝ) := fun C₁ hC₁ ↦ by
    have h := pass_dxsig_bad_plane hn hd hq T hε x σ hex C₁ hC₁
    convert h using 3
  have hsplit : (#(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
        (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧
        T.agreeOn p.1.1 p.2.1 ∧ p.1 ∈ Dxs) : ℝ) ≤
      (#((AD ×ˢ AD).filter fun p ↦ (grassmannGraph F (Fin n → F) 3 2).Adj p.1 p.2) : ℝ) +
      (Dxs.card : ℝ) * (((d : ℝ) / (q : ℝ)) * (D3 : ℝ)) := by
    have hpart : #(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
          (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧
          T.agreeOn p.1.1 p.2.1 ∧ p.1 ∈ Dxs) ≤
        #((AD ×ˢ AD).filter fun p ↦ (grassmannGraph F (Fin n → F) 3 2).Adj p.1 p.2) +
        ∑ C₁ ∈ Dxs, #(Finset.univ.filter fun C₂ : cubesThrough F x ↦
          (affineGrassmannGraph F (Fin n → F) 3 2).Adj C₁.1 C₂.1 ∧
          T.agreeOn C₁.1 C₂.1 ∧ C₂ ∉ Dxs) := by
      have hsub : (Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
            (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧
            T.agreeOn p.1.1 p.2.1 ∧ p.1 ∈ Dxs) ⊆
          ((Dxs ×ˢ Dxs).filter fun p ↦
            (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1) ∪
          (Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
            p.1 ∈ Dxs ∧ (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧
            T.agreeOn p.1.1 p.2.1 ∧ p.2 ∉ Dxs) := by
        intro p hp
        obtain ⟨hadj, hag, h1⟩ := (Finset.mem_filter.mp hp).2
        by_cases h2 : p.2 ∈ Dxs
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩,
            hadj⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hadj,
            hag, h2⟩)
      have h1eq : #((Dxs ×ˢ Dxs).filter fun p ↦
            (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1) =
          #((AD ×ˢ AD).filter fun p ↦ (grassmannGraph F (Fin n → F) 3 2).Adj p.1 p.2) := by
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
      have h2eq : #(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
            p.1 ∈ Dxs ∧ (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧
            T.agreeOn p.1.1 p.2.1 ∧ p.2 ∉ Dxs) =
          ∑ C₁ ∈ Dxs, #(Finset.univ.filter fun C₂ : cubesThrough F x ↦
            (affineGrassmannGraph F (Fin n → F) 3 2).Adj C₁.1 C₂.1 ∧
            T.agreeOn C₁.1 C₂.1 ∧ C₂ ∉ Dxs) := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        have hinner : ∀ C₁ : cubesThrough F x,
            (∑ C₂ : cubesThrough F x, if C₁ ∈ Dxs ∧
                (affineGrassmannGraph F (Fin n → F) 3 2).Adj C₁.1 C₂.1 ∧
                T.agreeOn C₁.1 C₂.1 ∧ C₂ ∉ Dxs then 1 else 0) =
            if C₁ ∈ Dxs then #(Finset.univ.filter fun C₂ : cubesThrough F x ↦
              (affineGrassmannGraph F (Fin n → F) 3 2).Adj C₁.1 C₂.1 ∧
              T.agreeOn C₁.1 C₂.1 ∧ C₂ ∉ Dxs) else 0 := fun C₁ ↦ by
          by_cases h1 : C₁ ∈ Dxs
          · simp only [h1, true_and, ↓reduceIte, Finset.card_filter]
          · simp [h1]
        simp_rw [hinner, ← Finset.sum_filter]
        have hfilt : (Finset.univ.filter fun C₁ : cubesThrough F x ↦ C₁ ∈ Dxs) = Dxs := by
          ext C; simp
        rw [hfilt]
      calc
        _ ≤ _ := Finset.card_le_card hsub
        _ ≤ _ := Finset.card_union_le _ _
        _ = _ := by rw [h1eq, h2eq]
    have hpartR : (#(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
          (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧
          T.agreeOn p.1.1 p.2.1 ∧ p.1 ∈ Dxs) : ℝ) ≤
        (#((AD ×ˢ AD).filter fun p ↦ (grassmannGraph F (Fin n → F) 3 2).Adj p.1 p.2) : ℝ) +
        ∑ C₁ ∈ Dxs, (#(Finset.univ.filter fun C₂ : cubesThrough F x ↦
          (affineGrassmannGraph F (Fin n → F) 3 2).Adj C₁.1 C₂.1 ∧
          T.agreeOn C₁.1 C₂.1 ∧ C₂ ∉ Dxs) : ℝ) := by
      have hcast : ((#(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
          (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧
          T.agreeOn p.1.1 p.2.1 ∧ p.1 ∈ Dxs) : ℕ) : ℝ) ≤
        ((#((AD ×ˢ AD).filter fun p ↦ (grassmannGraph F (Fin n → F) 3 2).Adj p.1 p.2) +
          ∑ C₁ ∈ Dxs, #(Finset.univ.filter fun C₂ : cubesThrough F x ↦
            (affineGrassmannGraph F (Fin n → F) 3 2).Adj C₁.1 C₂.1 ∧
            T.agreeOn C₁.1 C₂.1 ∧ C₂ ∉ Dxs) : ℕ) : ℝ) := by exact_mod_cast hpart
      simpa [Nat.cast_add, Nat.cast_sum] using hcast
    refine hpartR.trans (add_le_add le_rfl ?_)
    calc
      ∑ C₁ ∈ Dxs, (#(Finset.univ.filter fun C₂ : cubesThrough F x ↦
            (affineGrassmannGraph F (Fin n → F) 3 2).Adj C₁.1 C₂.1 ∧
            T.agreeOn C₁.1 C₂.1 ∧ C₂ ∉ Dxs) : ℝ)
          ≤ ∑ _C₁ ∈ Dxs, ((d : ℝ) / (q : ℝ)) * (D3 : ℝ) := Finset.sum_le_sum hbad_plane
      _ = (Dxs.card : ℝ) * (((d : ℝ) / (q : ℝ)) * (D3 : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hAD_bound : (#((AD ×ˢ AD).filter fun p ↦
        (grassmannGraph F (Fin n → F) 3 2).Adj p.1 p.2) : ℝ) /
      ((Fintype.card (cubesThrough F x) : ℝ) * (D3 : ℝ)) ≤
      (muThrough x Dxs) ^ 2 + (1 / (q : ℝ)) * muThrough x Dxs := by
    by_cases hAD : AD.Nonempty
    · have hADcard : AD.card = Dxs.card := Finset.card_image_of_injective Dxs eC.injective
      have h1sub := one_sub_edgeExpansion_eq hreg hD3_pos hAD
      have hexp := (grassmann_expansion (F := F) (V := Fin n → F) (k := 3) (by omega)
        (by rw [Module.finrank_fin_fun]; omega) AD hAD).2
      rw [Module.finrank_fin_fun] at hexp
      have hμAD : (AD.card : ℝ) / (Fintype.card (LinSubspace F (Fin n → F) 3) : ℝ) =
          muThrough x Dxs := by rw [hADcard, muThrough_eq, card_cubesThrough]
      have hrew : (#((AD ×ˢ AD).filter fun p ↦ (grassmannGraph F (Fin n → F) 3 2).Adj p.1 p.2) :
            ℝ) / ((Fintype.card (cubesThrough F x) : ℝ) * (D3 : ℝ)) =
          muThrough x Dxs * (1 - edgeExpansion (grassmannGraph F (Fin n → F) 3 2) D3 AD) := by
        have hADposR : (0 : ℝ) < (AD.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hAD
        rw [h1sub, muThrough_eq, ← hADcard]; field_simp
      rw [hrew]
      have hle : 1 - edgeExpansion (grassmannGraph F (Fin n → F) 3 2) D3 AD ≤
          muThrough x Dxs + 1 / (q : ℝ) := by rw [← hμAD]; convert hexp using 2
      have hμ_nn : 0 ≤ muThrough x Dxs := by rw [muThrough_eq]; positivity
      nlinarith only [hle, hμ_nn]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hAD]
      simp only [Finset.empty_product, Finset.filter_empty, Finset.card_empty, Nat.cast_zero,
        zero_div]
      have : 0 ≤ muThrough x Dxs := by rw [muThrough_eq]; positivity
      positivity
  have hμD_sq : (muThrough x Dxs) ^ 2 ≤ 5 * gamma d * (muThrough x (agreeCubes T x σ)) ^ 2 := by
    have h1 := mu_disagreeCubes_le hn hd hq T hε x σ hex
    have hsq := pow_le_pow_left₀ (by rw [muThrough_eq]; positivity) h1 2
    rw [mul_pow, Real.sq_sqrt (by have := gamma_pos hd; positivity)] at hsq
    exact hsq
  have hres : (#(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
        (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧
        T.agreeOn p.1.1 p.2.1 ∧ p.1 ∈ Dxs) : ℝ) /
      ((Fintype.card (cubesThrough F x) : ℝ) * (D3 : ℝ)) ≤
      (((d : ℝ) + 1) / (q : ℝ)) * muThrough x Dxs +
        5 * gamma d * (muThrough x (agreeCubes T x σ)) ^ 2 := by
    calc
      (#(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
            (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧
            T.agreeOn p.1.1 p.2.1 ∧ p.1 ∈ Dxs) : ℝ) /
          ((Fintype.card (cubesThrough F x) : ℝ) * (D3 : ℝ))
          ≤ ((#((AD ×ˢ AD).filter fun p ↦ (grassmannGraph F (Fin n → F) 3 2).Adj p.1 p.2) : ℝ) +
              (Dxs.card : ℝ) * (((d : ℝ) / (q : ℝ)) * (D3 : ℝ))) /
              ((Fintype.card (cubesThrough F x) : ℝ) * (D3 : ℝ)) :=
            div_le_div_of_nonneg_right hsplit (by positivity)
      _ = (#((AD ×ˢ AD).filter fun p ↦ (grassmannGraph F (Fin n → F) 3 2).Adj p.1 p.2) : ℝ) /
            ((Fintype.card (cubesThrough F x) : ℝ) * (D3 : ℝ)) +
          ((d : ℝ) / (q : ℝ)) * muThrough x Dxs := by
            rw [add_div, muThrough_eq]; field_simp
      _ ≤ (((d : ℝ) + 1) / (q : ℝ)) * muThrough x Dxs +
            5 * gamma d * (muThrough x (agreeCubes T x σ)) ^ 2 := by
            have hadd : ((d : ℝ) + 1) / (q : ℝ) = (d : ℝ) / (q : ℝ) + 1 / (q : ℝ) := add_div _ _ _
            rw [hadd]; linarith only [hAD_bound, hμD_sq]
  dsimp only [Dxs, D3, q] at hres
  convert hres

/-- Helper 3 for `pass_dxsig`: at fixed `x`, `∑_{σ excellent} μ_x(F_{x,σ})^2` is bounded by
`1 / (q * [n - 3]_q)` plus the local passing-edge density at `x`. -/
private lemma pass_dxsig_sum_F_sq [Fintype F] {n d : ℕ} (hn : 6 ≤ n) (T : CubesTable F n d)
    (ε : ℝ) (x : Fin n → F) [Fintype (cubesThrough F x)]
    [DecidablePred fun σ : F ↦ IsExcellent T ε x σ]
    [DecidableRel (affineGrassmannGraph F (Fin n → F) 3 2).Adj] [DecidableRel T.agreeOn] :
    ∑ σ : F, (if IsExcellent T ε x σ then (muThrough x (agreeCubes T x σ)) ^ 2 else 0) ≤
      1 / ((Fintype.card F : ℝ) * (qNum (Fintype.card F) (n - 3) : ℝ)) +
      (#(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
          (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧ T.agreeOn p.1.1 p.2.1) : ℝ) /
        ((Fintype.card (cubesThrough F x) : ℝ) *
          ((Fintype.card F * qNum (Fintype.card F) 3 *
            qNum (Fintype.card F) (n - 3) : ℕ) : ℝ)) := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  set D3 := q * qNum q 3 * qNum q (n - 3)
  have hD3_pos : 0 < D3 :=
    Nat.mul_pos (Nat.mul_pos (by omega) (qNum_pos (by omega))) (qNum_pos (by omega))
  let eC := affThroughEquivLin (F := F) (V := Fin n → F) x 3
  have hNCpos : (0 : ℝ) < (Fintype.card (cubesThrough F x) : ℝ) := by
    rw [card_cubesThrough]
    exact_mod_cast card_linSubspace_pos (by rw [Module.finrank_fin_fun]; omega)
  have hreg : ∀ W : LinSubspace F (Fin n → F) 3,
      (Finset.univ.filter fun W' ↦ (grassmannGraph F (Fin n → F) 3 2).Adj W W').card = D3 :=
    fun W ↦ by
      simpa [D3, Module.finrank_fin_fun] using grassmannGraph_pred_degree (F := F)
        (V := Fin n → F) (k := 3) (by omega) (by rw [Module.finrank_fin_fun]; omega) W
  have hterm_F : ∀ σ : F,
      (if IsExcellent T ε x σ then (muThrough x (agreeCubes T x σ)) ^ 2 else 0) ≤
      muThrough x (agreeCubes T x σ) / ((q : ℝ) * (qNum q (n - 3) : ℝ)) +
      (#((agreeCubes T x σ ×ˢ agreeCubes T x σ).filter fun p ↦
          (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1) : ℝ) /
        ((Fintype.card (cubesThrough F x) : ℝ) * (D3 : ℝ)) := fun σ ↦ by
    by_cases hex : IsExcellent T ε x σ
    · simp only [hex, ↓reduceIte]
      set Fxs := agreeCubes T x σ
      set AF := Fxs.image eC
      by_cases hAF : AF.Nonempty
      · have hAFcard : AF.card = Fxs.card := Finset.card_image_of_injective Fxs eC.injective
        have h1sub := one_sub_edgeExpansion_eq hreg hD3_pos hAF
        have hexp := (grassmann_expansion (F := F) (V := Fin n → F) (k := 3) (by omega)
          (by rw [Module.finrank_fin_fun]; omega) AF hAF).1
        rw [Module.finrank_fin_fun] at hexp
        have hμAF : (AF.card : ℝ) / (Fintype.card (LinSubspace F (Fin n → F) 3) : ℝ) =
            muThrough x Fxs := by rw [hAFcard, muThrough_eq, card_cubesThrough]
        have hle : muThrough x Fxs - 1 / ((q : ℝ) * (qNum q (n - 3) : ℝ)) ≤
            1 - edgeExpansion (grassmannGraph F (Fin n → F) 3 2) D3 AF := by
          rw [← hμAF]; convert hexp using 2
        have hbij : #((Fxs ×ˢ Fxs).filter fun p ↦
              (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1) =
            #((AF ×ˢ AF).filter fun p ↦ (grassmannGraph F (Fin n → F) 3 2).Adj p.1 p.2) := by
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
        have hrew : (#((Fxs ×ˢ Fxs).filter fun p ↦
              (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1) : ℝ) /
            ((Fintype.card (cubesThrough F x) : ℝ) * (D3 : ℝ)) =
            muThrough x Fxs * (1 - edgeExpansion (grassmannGraph F (Fin n → F) 3 2) D3 AF) := by
          have hAFposR : (0 : ℝ) < (AF.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hAF
          rw [hbij, h1sub, muThrough_eq, ← hAFcard]; field_simp
        rw [hrew]
        have hμ_nn : 0 ≤ muThrough x Fxs := by rw [muThrough_eq]; positivity
        have hmul := mul_le_mul_of_nonneg_left hle hμ_nn
        have hring : muThrough x Fxs * (muThrough x Fxs - 1 / ((q : ℝ) * (qNum q (n - 3) : ℝ))) =
          (muThrough x Fxs) ^ 2 - muThrough x Fxs / ((q : ℝ) * (qNum q (n - 3) : ℝ)) := by ring
        linarith only [hmul, hring]
      · have hemp : Fxs = ∅ :=
          Finset.image_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hAF)
        rw [hemp, muThrough_eq, Finset.card_empty, Nat.cast_zero, zero_div]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
    · simp only [hex, ↓reduceIte]
      have : 0 ≤ muThrough x (agreeCubes T x σ) := by rw [muThrough_eq]; positivity
      positivity
  have hsum_μF : ∑ σ : F, muThrough x (agreeCubes T x σ) ≤ 1 := by
    simp_rw [muThrough_eq, ← Finset.sum_div]
    rw [div_le_one hNCpos]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset F)) (fun σ ↦ agreeCubes T x σ) := by
      intro σ₁ _ σ₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro C h1 h2
      exact hne (((mem_cubesWithVal T x σ₁ C).mp (agreeCubes_subset T x σ₁ h1)).symm.trans
        ((mem_cubesWithVal T x σ₂ C).mp (agreeCubes_subset T x σ₂ h2)))
    have hnat : ∑ σ : F, (agreeCubes T x σ).card ≤ Fintype.card (cubesThrough F x) := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_univ _
    exact_mod_cast hnat
  have hsum_edges_F : ∑ σ : F,
        (#((agreeCubes T x σ ×ˢ agreeCubes T x σ).filter fun p ↦
          (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1) : ℝ) ≤
      (#(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
        (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧ T.agreeOn p.1.1 p.2.1) :
        ℝ) := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset F))
        (fun σ ↦ (agreeCubes T x σ ×ˢ agreeCubes T x σ).filter fun p ↦
          (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1) := by
      intro σ₁ _ σ₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p h1 h2
      have hC₁1 := agreeCubes_subset T x σ₁ (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
      have hC₁2 := agreeCubes_subset T x σ₂ (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
      exact hne (((mem_cubesWithVal T x σ₁ p.1).mp hC₁1).symm.trans
        ((mem_cubesWithVal T x σ₂ p.1).mp hC₁2))
    have hsub : (Finset.univ.biUnion fun σ : F ↦
          (agreeCubes T x σ ×ˢ agreeCubes T x σ).filter fun p ↦
            (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1) ⊆
        Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
          (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧ T.agreeOn p.1.1 p.2.1 := by
      intro p hp
      obtain ⟨σ, _, hpσ⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨hmem, hadj⟩ := Finset.mem_filter.mp hpσ
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, (agreeOn_iff T p.1.1 p.2.1).mpr ?_⟩
      intro y hy1 hy2
      rw [((mem_agreeCubes T x σ p.1).mp h1).2 ⟨y, hy1⟩,
        ((mem_agreeCubes T x σ p.2).mp h2).2 ⟨y, hy2⟩]
    have hnat : ∑ σ : F, #((agreeCubes T x σ ×ˢ agreeCubes T x σ).filter fun p ↦
          (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1) ≤
        #(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
          (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧ T.agreeOn p.1.1 p.2.1) := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card hsub
    exact_mod_cast hnat
  have hres : ∑ σ : F, (if IsExcellent T ε x σ then (muThrough x (agreeCubes T x σ)) ^ 2 else 0) ≤
      1 / ((q : ℝ) * (qNum q (n - 3) : ℝ)) +
      (#(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
          (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧ T.agreeOn p.1.1 p.2.1) : ℝ) /
        ((Fintype.card (cubesThrough F x) : ℝ) * (D3 : ℝ)) := by
    calc
      ∑ σ : F, (if IsExcellent T ε x σ then (muThrough x (agreeCubes T x σ)) ^ 2 else 0)
          ≤ ∑ σ : F, (muThrough x (agreeCubes T x σ) / ((q : ℝ) * (qNum q (n - 3) : ℝ)) +
              (#((agreeCubes T x σ ×ˢ agreeCubes T x σ).filter fun p ↦
                (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1) : ℝ) /
                ((Fintype.card (cubesThrough F x) : ℝ) * (D3 : ℝ))) :=
            Finset.sum_le_sum fun σ _ ↦ hterm_F σ
      _ = (∑ σ : F, muThrough x (agreeCubes T x σ)) / ((q : ℝ) * (qNum q (n - 3) : ℝ)) +
            (∑ σ : F, (#((agreeCubes T x σ ×ˢ agreeCubes T x σ).filter fun p ↦
              (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1) : ℝ)) /
              ((Fintype.card (cubesThrough F x) : ℝ) * (D3 : ℝ)) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
      _ ≤ 1 / ((q : ℝ) * (qNum q (n - 3) : ℝ)) +
            (#(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
              (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧ T.agreeOn p.1.1 p.2.1) :
              ℝ) / ((Fintype.card (cubesThrough F x) : ℝ) * (D3 : ℝ)) :=
            add_le_add
              (div_le_div_of_nonneg_right hsum_μF (by
                have : 0 < qNum q (n - 3) := qNum_pos (by omega)
                positivity))
              (div_le_div_of_nonneg_right hsum_edges_F (by positivity))
  dsimp only [D3, q] at hres
  convert hres

/-- **Lemma `lm: pass dxsig` (`main4.tex:656-693`)**:
for `6 ≤ n`, `1 ≤ d`, `(11 * d) ^ 9 < q`, `10^7 * d^6 / q ≤ ε`, and `cubeTestPassProb T ≤ ε`,
the probability under $\mathcal{D}$ that `(C₁, C₂)` passes, `(x, σ)` is excellent, and
`C₁ ∈ D_{x,σ}` is at most `7 * gamma d * ε`. -/
theorem pass_dxsig [Fintype F] {n d : ℕ} (hn : 6 ≤ n) (hd : 1 ≤ d)
    (hq : (11 * d) ^ 9 < Fintype.card F) (T : CubesTable F n d) {ε : ℝ}
    (hε : 10 ^ 7 * (d : ℝ) ^ 6 / (Fintype.card F : ℝ) ≤ ε)
    (hpass_le : cubeTestPassProb T ≤ ε) :
    distDProb (fun t : ValidTuple F n ↦
      t.passes T ∧ IsExcellent T ε t.x (t.sigma T) ∧
      ⟨t.C₁, t.hx₁⟩ ∈ disagreeCubes T t.x (t.sigma T)) ≤ 7 * gamma d * ε := by
  classical
  set q := Fintype.card F
  have hq_ge : 2 * 10 ^ 9 < q := by
    have h11 : (11 * d) ^ 9 = 2357947691 * d ^ 9 := by rw [mul_pow]; norm_num
    have : 1 ≤ d ^ 9 := Nat.one_le_pow 9 d (by omega)
    omega
  have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hγpos : 0 < gamma d := gamma_pos hd
  set D3 := q * qNum q 3 * qNum q (n - 3)
  have hD3_pos : 0 < D3 :=
    Nat.mul_pos (Nat.mul_pos (by omega) (qNum_pos (by omega))) (qNum_pos (by omega))
  have hm := distDProb_eq_avg_x (F := F) (by omega)
    (fun x C₁ C₂ ↦ T.agreeOn C₁.1 C₂.1 ∧ IsExcellent T ε x (T.fn C₁.1 ⟨x, C₁.2⟩) ∧
      C₁ ∈ disagreeCubes T x (T.fn C₁.1 ⟨x, C₁.2⟩))
  have hlhs_eq : distDProb (fun t : ValidTuple F n ↦
        t.passes T ∧ IsExcellent T ε t.x (t.sigma T) ∧
        ⟨t.C₁, t.hx₁⟩ ∈ disagreeCubes T t.x (t.sigma T)) =
      distDProb (fun t : ValidTuple F n ↦
        T.agreeOn t.C₁ t.C₂ ∧ IsExcellent T ε t.x (T.fn t.C₁ ⟨t.x, t.hx₁⟩) ∧
        ⟨t.C₁, t.hx₁⟩ ∈ disagreeCubes T t.x (T.fn t.C₁ ⟨t.x, t.hx₁⟩)) := by
    simp only [ValidTuple.passes_iff, ValidTuple.sigma_eq]
  rw [hlhs_eq, hm]
  have hx_bound : ∀ x : Fin n → F,
      (#(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
          (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧
          T.agreeOn p.1.1 p.2.1 ∧ IsExcellent T ε x (T.fn p.1.1 ⟨x, p.1.2⟩) ∧
          p.1 ∈ disagreeCubes T x (T.fn p.1.1 ⟨x, p.1.2⟩)) : ℝ) /
        ((Fintype.card (cubesThrough F x) : ℝ) * (D3 : ℝ)) ≤
      ((d : ℝ) + 1) / (q : ℝ) +
      5 * gamma d * (1 / ((q : ℝ) * (qNum q (n - 3) : ℝ))) +
      5 * gamma d *
        ((#(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
            (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧ T.agreeOn p.1.1 p.2.1) : ℝ) /
          ((Fintype.card (cubesThrough F x) : ℝ) * (D3 : ℝ))) := by
    intro x
    have hNCpos : (0 : ℝ) < (Fintype.card (cubesThrough F x) : ℝ) := by
      rw [card_cubesThrough]
      exact_mod_cast card_linSubspace_pos (by rw [Module.finrank_fin_fun]; omega)
    have hσ_D_bound : ∀ σ : F, IsExcellent T ε x σ →
        (#(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
            (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧
            T.agreeOn p.1.1 p.2.1 ∧ p.1 ∈ disagreeCubes T x σ) : ℝ) /
          ((Fintype.card (cubesThrough F x) : ℝ) * (D3 : ℝ)) ≤
        (((d : ℝ) + 1) / (q : ℝ)) * muThrough x (disagreeCubes T x σ) +
        5 * gamma d * (muThrough x (agreeCubes T x σ)) ^ 2 := fun σ hex ↦ by
      have h := pass_dxsig_sigma_bound hn hd hq T hε x σ hex
      convert h using 3
    have hsum_F_sq : ∑ σ : F,
      (if IsExcellent T ε x σ then (muThrough x (agreeCubes T x σ)) ^ 2 else 0) ≤
        1 / ((q : ℝ) * (qNum q (n - 3) : ℝ)) +
        (#(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
            (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧ T.agreeOn p.1.1 p.2.1) : ℝ) /
          ((Fintype.card (cubesThrough F x) : ℝ) * (D3 : ℝ)) := by
      have h := pass_dxsig_sum_F_sq hn T ε x
      convert h using 3
    -- Sum `hσ_D_bound` over `σ : F`
    have hpart_σ : (#(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
          (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧
          T.agreeOn p.1.1 p.2.1 ∧ IsExcellent T ε x (T.fn p.1.1 ⟨x, p.1.2⟩) ∧
          p.1 ∈ disagreeCubes T x (T.fn p.1.1 ⟨x, p.1.2⟩)) : ℝ) ≤
        ∑ σ : F, if IsExcellent T ε x σ then
          (#(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
            (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧
            T.agreeOn p.1.1 p.2.1 ∧ p.1 ∈ disagreeCubes T x σ) : ℝ)
        else 0 := by
      have hnat : #(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
            (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧
            T.agreeOn p.1.1 p.2.1 ∧ IsExcellent T ε x (T.fn p.1.1 ⟨x, p.1.2⟩) ∧
            p.1 ∈ disagreeCubes T x (T.fn p.1.1 ⟨x, p.1.2⟩)) ≤
          ∑ σ : F, (if IsExcellent T ε x σ then
            Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
              (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧
              T.agreeOn p.1.1 p.2.1 ∧ p.1 ∈ disagreeCubes T x σ
          else ∅).card := by
        have hsub : (Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
              (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧
              T.agreeOn p.1.1 p.2.1 ∧ IsExcellent T ε x (T.fn p.1.1 ⟨x, p.1.2⟩) ∧
              p.1 ∈ disagreeCubes T x (T.fn p.1.1 ⟨x, p.1.2⟩)) ⊆
            Finset.univ.biUnion fun σ : F ↦
              if IsExcellent T ε x σ then
                Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
                  (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧
                  T.agreeOn p.1.1 p.2.1 ∧ p.1 ∈ disagreeCubes T x σ
              else ∅ := by
          intro p hp
          obtain ⟨hadj, hag, hex, hD⟩ := (Finset.mem_filter.mp hp).2
          refine Finset.mem_biUnion.mpr ⟨T.fn p.1.1 ⟨x, p.1.2⟩, Finset.mem_univ _, ?_⟩
          simp only [hex, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hadj, hag, hD⟩
        exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have hcast : ((#(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
            (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧
            T.agreeOn p.1.1 p.2.1 ∧ IsExcellent T ε x (T.fn p.1.1 ⟨x, p.1.2⟩) ∧
            p.1 ∈ disagreeCubes T x (T.fn p.1.1 ⟨x, p.1.2⟩)) : ℕ) : ℝ) ≤
          ((∑ σ : F, (if IsExcellent T ε x σ then
            Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
              (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧
              T.agreeOn p.1.1 p.2.1 ∧ p.1 ∈ disagreeCubes T x σ
          else ∅).card : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa [Nat.cast_sum, apply_ite Finset.card, apply_ite Nat.cast] using hcast
    have hsum_μD : ∑ σ : F, muThrough x (disagreeCubes T x σ) ≤ 1 := by
      simp_rw [muThrough_eq, ← Finset.sum_div]
      rw [div_le_one hNCpos]
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset F)) (fun σ ↦ disagreeCubes T x σ)
        := by
        intro σ₁ _ σ₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro C h1 h2
        exact hne (((mem_cubesWithVal T x σ₁ C).mp (disagreeCubes_subset T x σ₁ h1)).symm.trans
          ((mem_cubesWithVal T x σ₂ C).mp (disagreeCubes_subset T x σ₂ h2)))
      have hnat : ∑ σ : F, (disagreeCubes T x σ).card ≤ Fintype.card (cubesThrough F x) := by
        rw [← Finset.card_biUnion hdisj]
        exact Finset.card_le_univ _
      exact_mod_cast hnat
    calc
      (#(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
            (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧
            T.agreeOn p.1.1 p.2.1 ∧ IsExcellent T ε x (T.fn p.1.1 ⟨x, p.1.2⟩) ∧
            p.1 ∈ disagreeCubes T x (T.fn p.1.1 ⟨x, p.1.2⟩)) : ℝ) /
          ((Fintype.card (cubesThrough F x) : ℝ) * (D3 : ℝ))
          ≤ (∑ σ : F, if IsExcellent T ε x σ then
              (#(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
                (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧
                T.agreeOn p.1.1 p.2.1 ∧ p.1 ∈ disagreeCubes T x σ) : ℝ)
            else 0) / ((Fintype.card (cubesThrough F x) : ℝ) * (D3 : ℝ)) :=
              div_le_div_of_nonneg_right hpart_σ (by positivity)
      _ = ∑ σ : F, (if IsExcellent T ε x σ then
              (#(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
                (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧
                T.agreeOn p.1.1 p.2.1 ∧ p.1 ∈ disagreeCubes T x σ) : ℝ)
            else 0) / ((Fintype.card (cubesThrough F x) : ℝ) * (D3 : ℝ)) := Finset.sum_div _ _ _
      _ ≤ ∑ σ : F, ((((d : ℝ) + 1) / (q : ℝ)) * muThrough x (disagreeCubes T x σ) +
            5 * gamma d * (if IsExcellent T ε x σ then (muThrough x (agreeCubes T x σ)) ^ 2 else 0))
              := by
              refine Finset.sum_le_sum fun σ _ ↦ ?_
              by_cases hex : IsExcellent T ε x σ
              · simp only [hex, ↓reduceIte]; exact hσ_D_bound σ hex
              · simp only [hex, ↓reduceIte, zero_div, mul_zero, add_zero]
                have : 0 ≤ muThrough x (disagreeCubes T x σ) := by rw [muThrough_eq]; positivity
                positivity
      _ = (((d : ℝ) + 1) / (q : ℝ)) * (∑ σ : F, muThrough x (disagreeCubes T x σ)) +
            5 * gamma d * ∑ σ : F, (if IsExcellent T ε x σ then
              (muThrough x (agreeCubes T x σ)) ^ 2 else 0) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ ((d : ℝ) + 1) / (q : ℝ) +
            5 * gamma d * (1 / ((q : ℝ) * (qNum q (n - 3) : ℝ)) +
              (#(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
                (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧ T.agreeOn p.1.1 p.2.1) :
                ℝ) / ((Fintype.card (cubesThrough F x) : ℝ) * (D3 : ℝ))) := by
              have h1 : (((d : ℝ) + 1) / (q : ℝ)) * (∑ σ : F, muThrough x (disagreeCubes T x σ)) ≤
                  ((d : ℝ) + 1) / (q : ℝ) := by
                have := mul_le_mul_of_nonneg_left hsum_μD (by positivity : 0 ≤
                  ((d : ℝ) + 1) / (q : ℝ))
                linarith
              exact add_le_add h1 (mul_le_mul_of_nonneg_left hsum_F_sq (by positivity))
      _ = _ := by ring
  -- Average `hx_bound` over `x : Fin n → F`
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  have hpass_avg : (∑ x : Fin n → F,
        (#(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
          (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧ T.agreeOn p.1.1 p.2.1) : ℝ) /
        ((Fintype.card (cubesThrough F x) : ℝ) * (D3 : ℝ))) / (q : ℝ) ^ n = cubeTestPassProb T := by
    rw [← distDProb_passes T]
    have hpeq : (fun t : ValidTuple F n ↦ t.passes T) =
        (fun t : ValidTuple F n ↦ T.agreeOn t.C₁ t.C₂) := by
      funext t; exact propext (ValidTuple.passes_iff T t)
    rw [hpeq, distDProb_eq_avg_x (F := F) (by omega) (fun _ C₁ C₂ ↦ T.agreeOn C₁.1 C₂.1)]
  have hcomb : (∑ x : Fin n → F,
        (#(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
          (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧
          T.agreeOn p.1.1 p.2.1 ∧ IsExcellent T ε x (T.fn p.1.1 ⟨x, p.1.2⟩) ∧
          p.1 ∈ disagreeCubes T x (T.fn p.1.1 ⟨x, p.1.2⟩)) : ℝ) /
        ((Fintype.card (cubesThrough F x) : ℝ) * (D3 : ℝ))) / (q : ℝ) ^ n ≤
      ((d : ℝ) + 1) / (q : ℝ) + 5 * gamma d * (1 / ((q : ℝ) * (qNum q (n - 3) : ℝ))) +
      5 * gamma d * cubeTestPassProb T := by
    calc
      _ ≤ (∑ x : Fin n → F,
            (((d : ℝ) + 1) / (q : ℝ) + 5 * gamma d * (1 / ((q : ℝ) * (qNum q (n - 3) : ℝ))) +
            5 * gamma d * ((#(Finset.univ.filter fun p : cubesThrough F x × cubesThrough F x ↦
              (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1.1 p.2.1 ∧ T.agreeOn p.1.1 p.2.1) :
              ℝ) / ((Fintype.card (cubesThrough F x) : ℝ) * (D3 : ℝ))))) / (q : ℝ) ^ n :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ ↦ hx_bound x) (le_of_lt hqn_pos)
      _ = ((d : ℝ) + 1) / (q : ℝ) + 5 * gamma d * (1 / ((q : ℝ) * (qNum q (n - 3) : ℝ))) +
            5 * gamma d * cubeTestPassProb T := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum, add_div,
              mul_div_cancel_left₀ _ (ne_of_gt hqn_pos), mul_div_assoc, hpass_avg]
  refine hcomb.trans ?_
  have h1 : ((d : ℝ) + 1) / (q : ℝ) ≤ gamma d * ε := by
    have hge : 10000 * (d : ℝ) ^ 3 / (q : ℝ) ≤ gamma d * ε := by
      have hmul := mul_le_mul_of_nonneg_left hε (le_of_lt hγpos)
      have hrew : gamma d * (10 ^ 7 * (d : ℝ) ^ 6 / (q : ℝ)) = 10000 * (d : ℝ) ^ 3 / (q : ℝ) := by
        rw [gamma_eq]; field_simp; ring
      linarith
    have hd3 : (d : ℝ) ≤ (d : ℝ) ^ 3 := le_self_pow₀ hdR (by omega)
    have h2 : ((d : ℝ) + 1) / (q : ℝ) ≤ 10000 * (d : ℝ) ^ 3 / (q : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hqposR)
    linarith
  have h2 : 5 * (1 / ((q : ℝ) * (qNum q (n - 3) : ℝ))) ≤ ε := by
    have hq3pos : (0 : ℝ) < (qNum q (n - 3) : ℝ) := by
      exact_mod_cast qNum_pos (q := q) (m := n - 3) (by omega)
    have hq3_ge : (1 : ℝ) ≤ (qNum q (n - 3) : ℝ) := by
      exact_mod_cast qNum_pos (q := q) (m := n - 3) (by omega)
    have hden : 5 / ((q : ℝ) * (qNum q (n - 3) : ℝ)) ≤ 10 ^ 7 * (d : ℝ) ^ 6 / (q : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hqposR]
      have hd6 : (1 : ℝ) ≤ (d : ℝ) ^ 6 := one_le_pow₀ hdR
      have h5 : (5 : ℝ) ≤ 10 ^ 7 * (d : ℝ) ^ 6 * (qNum q (n - 3) : ℝ) := by
        nlinarith only [hd6, hq3_ge]
      nlinarith only [h5, hqposR]
    have hrew : 5 * (1 / ((q : ℝ) * (qNum q (n - 3) : ℝ))) =
      5 / ((q : ℝ) * (qNum q (n - 3) : ℝ)) := by
      ring
    linarith
  have h3 : 5 * gamma d * (1 / ((q : ℝ) * (qNum q (n - 3) : ℝ))) ≤ gamma d * ε := by
    nlinarith
  have h4 : 5 * gamma d * cubeTestPassProb T ≤ 5 * gamma d * ε :=
    mul_le_mul_of_nonneg_left hpass_le (by positivity)
  linarith

/-- **Lemma `lm: pass fxsig` (`main4.tex:601-605, 705-737`)**:
if `cubeTestPassProb T = ε ≥ 10^7 * d^6 / q` (`6 ≤ n`, `1 ≤ d`, `(11 * d) ^ 9 < q`), then
under $\mathcal{D}$ with probability at least `ε / 4`, the pair `(C₁, C₂)` passes, both
`(x, σ)` and `(y, τ)` are excellent, and both cubes `C₁, C₂` lie in
`agreeCubes T x σ ∩ agreeCubes T y τ`. -/
theorem pass_fxsig [Fintype F] {n d : ℕ} (hn : 6 ≤ n) (hd : 1 ≤ d)
    (hq : (11 * d) ^ 9 < Fintype.card F) (T : CubesTable F n d) {ε : ℝ}
    (hε : 10 ^ 7 * (d : ℝ) ^ 6 / (Fintype.card F : ℝ) ≤ ε)
    (hpass : cubeTestPassProb T = ε) :
    ε / 4 ≤ distDProb (fun t : ValidTuple F n ↦
      t.passes T ∧
      IsExcellent T ε t.x (t.sigma T) ∧ IsExcellent T ε t.y (t.tau T) ∧
      ⟨t.C₁, t.hx₁⟩ ∈ agreeCubes T t.x (t.sigma T) ∧
      ⟨t.C₂, t.hx₂⟩ ∈ agreeCubes T t.x (t.sigma T) ∧
      ⟨t.C₁, t.hy₁⟩ ∈ agreeCubes T t.y (t.tau T) ∧
      ⟨t.C₂, t.hy₂⟩ ∈ agreeCubes T t.y (t.tau T)) := by
  classical
  have hsymm := distD_symmetry T
  have hne_x : distDProb (fun t : ValidTuple F n ↦ t.passes T ∧ ¬ IsExcellent T ε t.x (t.sigma T)) ≤
      ε / 4 := pass_nonexcellent hn hd hq T hε
  have hne_y : distDProb (fun t : ValidTuple F n ↦ t.passes T ∧ ¬ IsExcellent T ε t.y (t.tau T)) ≤
      ε / 4 := by
    have h1 := (hsymm (fun t ↦ t.passes T ∧ ¬ IsExcellent T ε t.x (t.sigma T))).2.2.1
    rw [← h1] at hne_x
    refine (distDProb_mono fun t ht ↦ ?_).trans hne_x
    have hsw := (hsymm (fun _ ↦ True)).2.2.2 t ht.1
    exact ⟨hsw.2.2.1, by rw [hsw.2.2.2.2.2.2.2.1]; exact ht.2⟩
  have hd_1x := pass_dxsig hn hd hq T hε (le_of_eq hpass)
  have hd_2x : distDProb (fun t : ValidTuple F n ↦
      t.passes T ∧ IsExcellent T ε t.x (t.sigma T) ∧
      ⟨t.C₂, t.hx₂⟩ ∈ disagreeCubes T t.x (t.sigma T)) ≤ 7 * gamma d * ε := by
    have h1 := (hsymm (fun t ↦ t.passes T ∧ IsExcellent T ε t.x (t.sigma T) ∧
      ⟨t.C₁, t.hx₁⟩ ∈ disagreeCubes T t.x (t.sigma T))).1
    rw [← h1] at hd_1x
    refine (distDProb_mono fun t ht ↦ ?_).trans hd_1x
    have hsw := (hsymm (fun _ ↦ True)).2.2.2 t ht.1
    exact ⟨hsw.1, by rw [hsw.2.2.2.1]; exact ht.2.1, by rw [hsw.2.2.2.1]; exact ht.2.2⟩
  have hd_1y : distDProb (fun t : ValidTuple F n ↦
      t.passes T ∧ IsExcellent T ε t.y (t.tau T) ∧
      ⟨t.C₁, t.hy₁⟩ ∈ disagreeCubes T t.y (t.tau T)) ≤ 7 * gamma d * ε := by
    have h1 := (hsymm (fun t ↦ t.passes T ∧ IsExcellent T ε t.x (t.sigma T) ∧
      ⟨t.C₁, t.hx₁⟩ ∈ disagreeCubes T t.x (t.sigma T))).2.1
    rw [← h1] at hd_1x
    refine (distDProb_mono fun t ht ↦ ?_).trans hd_1x
    have hsw := (hsymm (fun _ ↦ True)).2.2.2 t ht.1
    exact ⟨hsw.2.1, by rw [hsw.2.2.2.2.2.1]; exact ht.2.1, by rw [hsw.2.2.2.2.2.1]; exact ht.2.2⟩
  have hd_2y : distDProb (fun t : ValidTuple F n ↦
      t.passes T ∧ IsExcellent T ε t.y (t.tau T) ∧
      ⟨t.C₂, t.hy₂⟩ ∈ disagreeCubes T t.y (t.tau T)) ≤ 7 * gamma d * ε := by
    have h1 := (hsymm (fun t ↦ t.passes T ∧ IsExcellent T ε t.x (t.sigma T) ∧
      ⟨t.C₁, t.hx₁⟩ ∈ disagreeCubes T t.x (t.sigma T))).2.2.1
    rw [← h1] at hd_1x
    refine (distDProb_mono fun t ht ↦ ?_).trans hd_1x
    have hsw := (hsymm (fun _ ↦ True)).2.2.2 t ht.1
    exact ⟨hsw.2.2.1, by rw [hsw.2.2.2.2.2.2.2.1]; exact ht.2.1,
      by rw [hsw.2.2.2.2.2.2.2.1]; exact ht.2.2⟩
  -- Union cover of `t.passes T` by the good event + 6 bad events
  set Good : ValidTuple F n → Prop := fun t ↦
    t.passes T ∧
    IsExcellent T ε t.x (t.sigma T) ∧ IsExcellent T ε t.y (t.tau T) ∧
    ⟨t.C₁, t.hx₁⟩ ∈ agreeCubes T t.x (t.sigma T) ∧
    ⟨t.C₂, t.hx₂⟩ ∈ agreeCubes T t.x (t.sigma T) ∧
    ⟨t.C₁, t.hy₁⟩ ∈ agreeCubes T t.y (t.tau T) ∧
    ⟨t.C₂, t.hy₂⟩ ∈ agreeCubes T t.y (t.tau T)
  have hcover : ∀ t : ValidTuple F n, t.passes T →
      Good t ∨
      (t.passes T ∧ ¬ IsExcellent T ε t.x (t.sigma T)) ∨
      (t.passes T ∧ ¬ IsExcellent T ε t.y (t.tau T)) ∨
      (t.passes T ∧ IsExcellent T ε t.x (t.sigma T) ∧
        ⟨t.C₁, t.hx₁⟩ ∈ disagreeCubes T t.x (t.sigma T)) ∨
      (t.passes T ∧ IsExcellent T ε t.x (t.sigma T) ∧
        ⟨t.C₂, t.hx₂⟩ ∈ disagreeCubes T t.x (t.sigma T)) ∨
      (t.passes T ∧ IsExcellent T ε t.y (t.tau T) ∧ ⟨t.C₁, t.hy₁⟩ ∈ disagreeCubes T t.y (t.tau T)) ∨
      (t.passes T ∧ IsExcellent T ε t.y (t.tau T) ∧
        ⟨t.C₂, t.hy₂⟩ ∈ disagreeCubes T t.y (t.tau T)) := by
    intro t ht
    by_cases hx : IsExcellent T ε t.x (t.sigma T)
    · by_cases hy : IsExcellent T ε t.y (t.tau T)
      · have hag := (agreeOn_iff T t.C₁ t.C₂).mp ((ValidTuple.passes_iff T t).mp ht)
        have h1xS : (⟨t.C₁, t.hx₁⟩ : cubesThrough F t.x) ∈ cubesWithVal T t.x (t.sigma T) :=
          (mem_cubesWithVal T _ _ _).mpr (ValidTuple.sigma_eq T t).symm
        have h2xS : (⟨t.C₂, t.hx₂⟩ : cubesThrough F t.x) ∈ cubesWithVal T t.x (t.sigma T) :=
          (mem_cubesWithVal T _ _ _).mpr
            ((hag t.x t.hx₁ t.hx₂).symm.trans (ValidTuple.sigma_eq T t).symm)
        have h1yS : (⟨t.C₁, t.hy₁⟩ : cubesThrough F t.y) ∈ cubesWithVal T t.y (t.tau T) :=
          (mem_cubesWithVal T _ _ _).mpr
            ((hag t.y t.hy₁ t.hy₂).trans (ValidTuple.tau_eq T t).symm)
        have h2yS : (⟨t.C₂, t.hy₂⟩ : cubesThrough F t.y) ∈ cubesWithVal T t.y (t.tau T) :=
          (mem_cubesWithVal T _ _ _).mpr (ValidTuple.tau_eq T t).symm
        by_cases h1x : ⟨t.C₁, t.hx₁⟩ ∈ agreeCubes T t.x (t.sigma T)
        · by_cases h2x : ⟨t.C₂, t.hx₂⟩ ∈ agreeCubes T t.x (t.sigma T)
          · by_cases h1y : ⟨t.C₁, t.hy₁⟩ ∈ agreeCubes T t.y (t.tau T)
            · by_cases h2y : ⟨t.C₂, t.hy₂⟩ ∈ agreeCubes T t.y (t.tau T)
              · exact Or.inl ⟨ht, hx, hy, h1x, h2x, h1y, h2y⟩
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨ht, hy, (mem_disagreeCubes T _ _ _).mpr ⟨h2yS, h2y⟩⟩)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨ht, hy, (mem_disagreeCubes T _ _ _).mpr ⟨h1yS, h1y⟩⟩)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨ht, hx, (mem_disagreeCubes T _ _ _).mpr ⟨h2xS, h2x⟩⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl
            ⟨ht, hx, (mem_disagreeCubes T _ _ _).mpr ⟨h1xS, h1x⟩⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨ht, hy⟩))
    · exact Or.inr (Or.inl ⟨ht, hx⟩)
  have htot : ε ≤ distDProb Good + ε / 4 + ε / 4 + 28 * gamma d * ε := by
    have h0 : ε = distDProb (fun t : ValidTuple F n ↦ t.passes T) := by
      rw [distDProb_passes T, hpass]
    refine (h0.le.trans (distDProb_mono hcover)).trans ?_
    refine (distDProb_or_le _ _).trans ?_
    refine (add_le_add le_rfl (distDProb_or_le _ _)).trans ?_
    refine (add_le_add le_rfl (add_le_add le_rfl (distDProb_or_le _ _))).trans ?_
    refine (add_le_add le_rfl (add_le_add le_rfl
      (add_le_add le_rfl (distDProb_or_le _ _)))).trans ?_
    refine (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl
      (add_le_add le_rfl (distDProb_or_le _ _))))).trans ?_
    refine (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl
      (add_le_add le_rfl (add_le_add le_rfl (distDProb_or_le _ _)))))).trans ?_
    linarith only [hne_x, hne_y, hd_1x, hd_2x, hd_1y, hd_2y]
  have h28 : 28 * gamma d * ε ≤ ε / 4 := by
    have hγ_le : gamma d ≤ 1 / 1000 := by
      rw [gamma_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hd)
      linarith
    have hεpos : 0 < ε := by
      have : 0 < Fintype.card F := Fintype.card_pos
      have : 0 < d := by omega
      exact lt_of_lt_of_le (by positivity) hε
    nlinarith
  linarith

end PruningLemmas

end Papers.arxiv_2211_09341
