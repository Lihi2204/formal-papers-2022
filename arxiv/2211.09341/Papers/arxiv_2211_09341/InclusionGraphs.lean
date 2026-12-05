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

public import Papers.arxiv_2211_09341.BipartiteSampling
public import Papers.arxiv_2211_09341.Grassmann

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Singular Values of the Six Subspace Inclusion Graphs

Formalizes Lemma `lm: singular value` (`main4.tex:381-392`) of `arXiv:2211.09341` unconditionally
under standard Lean axioms, establishing biregularity and strict upper bounds on the second
singular value for all six subspace inclusion graphs:

1. `secondSingularValue_G1`: $G_1 = G(\mathcal{L} \setminus \mathcal{L}_x, \mathcal{C}_x)$ has
   $\lambda(G_1) < 1 / \sqrt{q}$.
2. `secondSingularValue_G2`: $G_2 = G(\mathcal{L}_x, \mathcal{C}_x)$ has
   $\lambda(G_2) < 1 / q$.
3. `secondSingularValue_G3`: $G_3 = G(\mathbb{F}_q^m \setminus \{x\}, \mathcal{C}_x)$ has
   $\lambda(G_3) < 1 / q$.
4. `secondSingularValue_G4`: $G_4 = G(\mathbb{F}_q^m \setminus \ell, \mathcal{C}_\ell)$ has
   $\lambda(G_4) < 1 / \sqrt{q}$.
5. `secondSingularValue_G5`: $G_5 = G(\mathbb{F}_q^m, \mathcal{C})$ has
   $\lambda(G_5) < 1 / (q \sqrt{q})$.
6. `secondSingularValue_G6`: $G_6 = G(\mathbb{F}_q^3, \mathcal{L})$ has
   $\lambda(G_6) < 1 / \sqrt{q}$.

## Main results

- `Papers.arxiv_2211_09341.secondSingularValue_G1`
- `Papers.arxiv_2211_09341.secondSingularValue_G2`
- `Papers.arxiv_2211_09341.secondSingularValue_G3`
- `Papers.arxiv_2211_09341.secondSingularValue_G4`
- `Papers.arxiv_2211_09341.secondSingularValue_G5`
- `Papers.arxiv_2211_09341.secondSingularValue_G6`
-/

public section

namespace Papers.arxiv_2211_09341

open Finset Module

section InclusionGraphs

variable {F : Type*} [Field F] [Fintype F]

/-- **`G₂ = G(ℒ_x, 𝒞_x)`** (linear lines vs linear cubes in `Fin m → F`):
biregular with `secondSingularValue < 1 / q`. -/
theorem secondSingularValue_G2 {m : ℕ} (hm : 4 ≤ m) :
    let E : LinSubspace F (Fin m → F) 1 → LinSubspace F (Fin m → F) 3 → Prop :=
      fun L C ↦ L.carrier ≤ C.carrier
    let dA := Fintype.card (LinSubspace F (Fin (m - 1) → F) 2)
    let dB := qNum (Fintype.card F) 3
    IsBiregular E dA dB ∧
    secondSingularValue E dA < 1 / (Fintype.card F : ℝ) := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  let E : LinSubspace F (Fin m → F) 1 → LinSubspace F (Fin m → F) 3 → Prop :=
    fun L C ↦ L.carrier ≤ C.carrier
  let dA := Fintype.card (LinSubspace F (Fin (m - 1) → F) 2)
  let dB := qNum q 3
  have hdA_pos : 0 < dA :=
    card_linSubspace_pos (F := F) (V := Fin (m - 1) → F) (k := 2)
      (by rw [Module.finrank_fin_fun]; omega)
  have hdB_pos : 0 < dB := qNum_pos (by omega)
  have hreg : IsBiregular E dA dB := by
    refine isBiregular_of_deg (fun L ↦ ?_) (fun C ↦ ?_)
    · rw [show #(Finset.univ.filter fun C : LinSubspace F (Fin m → F) 3 ↦ L.carrier ≤ C.carrier) =
          Fintype.card {C : LinSubspace F (Fin m → F) 3 // L.carrier ≤ C.carrier} from
          (Fintype.card_subtype _).symm,
        Fintype.card_congr (linAboveEquivQuot (by omega : 1 ≤ 3) L)]
      exact card_linSubspace_eq_of_finrank_eq (by
        have h1 := Submodule.finrank_quotient_add_finrank L.carrier
        rw [L.finrank_eq, Module.finrank_fin_fun] at h1
        rw [Module.finrank_fin_fun]; omega) 2
    · rw [show #(Finset.univ.filter fun L : LinSubspace F (Fin m → F) 1 ↦ L.carrier ≤ C.carrier) =
          Fintype.card {L : LinSubspace F (Fin m → F) 1 // L.carrier ≤ C.carrier} from
          (Fintype.card_subtype _).symm,
        Fintype.card_congr (linBelowEquiv C.carrier 1), card_linSubspace_one, C.finrank_eq]
  let c₁ := qNum q (m - 2)
  have hcodeg : ∀ L₁ L₂ : LinSubspace F (Fin m → F) 1, L₁ ≠ L₂ →
      #(Finset.univ.filter fun C : LinSubspace F (Fin m → F) 3 ↦ E L₁ C ∧ E L₂ C) = c₁ := by
    intro L₁ L₂ hne
    have hinf0 : Module.finrank F ↥(L₁.carrier ⊓ L₂.carrier) = 0 := by
      have hle : Module.finrank F ↥(L₁.carrier ⊓ L₂.carrier) ≤ 1 :=
        (Submodule.finrank_mono inf_le_left).trans_eq L₁.finrank_eq
      have hne1 : Module.finrank F ↥(L₁.carrier ⊓ L₂.carrier) ≠ 1 := fun hdim ↦ by
        have h1 := Submodule.eq_of_le_of_finrank_eq
          (inf_le_left : L₁.carrier ⊓ L₂.carrier ≤ L₁.carrier) (hdim.trans L₁.finrank_eq.symm)
        have h2 := Submodule.eq_of_le_of_finrank_eq
          (inf_le_right : L₁.carrier ⊓ L₂.carrier ≤ L₂.carrier) (hdim.trans L₂.finrank_eq.symm)
        exact hne (LinSubspace.ext (h1.symm.trans h2))
      omega
    have hsup_dim : Module.finrank F ↥(L₁.carrier ⊔ L₂.carrier) = 2 := by
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq L₁.carrier L₂.carrier
      rw [L₁.finrank_eq, L₂.finrank_eq, hinf0] at hmod; omega
    let P : LinSubspace F (Fin m → F) 2 := ⟨L₁.carrier ⊔ L₂.carrier, hsup_dim⟩
    have hfilt : (Finset.univ.filter fun C : LinSubspace F (Fin m → F) 3 ↦ E L₁ C ∧ E L₂ C) =
        Finset.univ.filter fun C : LinSubspace F (Fin m → F) 3 ↦ P.carrier ≤ C.carrier := by
      ext C; simp [E, P, sup_le_iff]
    rw [hfilt]
    simpa [c₁, Module.finrank_fin_fun] using card_linSubspace_above_pred (k := 3) (by omega) P
  have hcard1 : 1 < Fintype.card (LinSubspace F (Fin m → F) 1) := by
    rw [card_linSubspace_one, Module.finrank_fin_fun]
    have hpow := pow_pred_le_qNum (q := q) (m := m) (by omega)
    have : 2 ≤ q ^ (m - 1) := by
      calc 2 ≤ q ^ 1 := by simpa using hq
        _ ≤ q ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    change 1 < qNum q m
    omega
  have hratio : dA * (q ^ 2 - 1) = c₁ * (q ^ (m - 1) - 1) := by
    have h := card_linSubspace_mul_pow_sub_one (F := F) (n := m - 1) (k := 2) (by omega) (by omega)
    have hsub : m - 1 - 1 = m - 2 := by omega
    rw [hsub, card_linSubspace_one, Module.finrank_fin_fun] at h
    exact h
  have hc₁_le : c₁ ≤ dA := by
    have hlt : q ^ 2 - 1 ≤ q ^ (m - 1) - 1 :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) (by omega)) 1
    have h1 : c₁ * (q ^ 2 - 1) ≤ dA * (q ^ 2 - 1) := by
      rw [hratio]; exact Nat.mul_le_mul_left c₁ hlt
    have hq2pos : 0 < q ^ 2 - 1 := by
      have : 4 ≤ q ^ 2 := by nlinarith
      omega
    exact Nat.le_of_mul_le_mul_right h1 hq2pos
  refine ⟨hreg, ?_⟩
  rw [secondSingularValue_of_const_codegree hreg hdA_pos hdB_pos hc₁_le hcard1 hcodeg]
  have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  rw [Real.sqrt_lt' (by positivity), div_pow, one_pow,
    div_lt_div_iff₀ (by positivity) (sq_pos_of_pos hqposR)]
  have hdB_val : (dB : ℝ) = (q : ℝ) ^ 2 + (q : ℝ) + 1 := by
    dsimp only [dB]; rw [qNum_three]; push_cast; ring
  rw [hdB_val, Nat.cast_sub hc₁_le]
  have hc₁_pos : (0 : ℝ) < (c₁ : ℝ) := by exact_mod_cast qNum_pos (by omega : 1 ≤ m - 2)
  have hdA_posR : (0 : ℝ) < (dA : ℝ) := by exact_mod_cast hdA_pos
  nlinarith

/-- **`G₃ = G(𝔽_q^m \ {x}, 𝒞_x)`** (points `y ≠ x` vs affine cubes containing `x`):
uniform `(q - 1)`-fold blow-up of `G₂`, so `secondSingularValue < 1 / q`. -/
theorem secondSingularValue_G3 {m : ℕ} (hm : 4 ≤ m) (x : Fin m → F)
    [Fintype {y : Fin m → F // y ≠ x}]
    [Fintype {C : AffSubspace F (Fin m → F) 3 // x ∈ C.carrier}] :
    let E : {y : Fin m → F // y ≠ x} →
        {C : AffSubspace F (Fin m → F) 3 // x ∈ C.carrier} → Prop :=
      fun y C ↦ y.1 ∈ C.1.carrier
    let dA := Fintype.card (LinSubspace F (Fin (m - 1) → F) 2)
    let dB := Fintype.card F ^ 3 - 1
    IsBiregular E dA dB ∧
    secondSingularValue E dA < 1 / (Fintype.card F : ℝ) := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨hreg2, hsv2⟩ := secondSingularValue_G2 (F := F) hm
  let π : {y : Fin m → F // y ≠ x} → LinSubspace F (Fin m → F) 1 := fun y ↦
    ⟨Submodule.span F {y.1 - x}, finrank_span_singleton (sub_ne_zero.mpr y.2)⟩
  have hfib : ∀ L : LinSubspace F (Fin m → F) 1,
      #(Finset.univ.filter fun y : {y : Fin m → F // y ≠ x} ↦ π y = L) = q - 1 := by
    intro L
    have hcardL : Fintype.card L.carrier = q := by
      simpa [Nat.card_eq_fintype_card, L.finrank_eq, pow_one] using
        Module.natCard_eq_pow_finrank (K := F) (V := L.carrier)
    let e : {y : {y : Fin m → F // y ≠ x} // π y = L} ≃ {v : L.carrier // v ≠ 0} :=
      { toFun := fun y ↦
          ⟨⟨y.1.1 - x, by
            rw [← congrArg LinSubspace.carrier y.2]
            exact Submodule.subset_span (Set.mem_singleton _)⟩,
            fun h0 ↦ y.1.2 (sub_eq_zero.mp (congrArg Subtype.val h0))⟩
        invFun := fun v ↦
          ⟨⟨v.1.1 + x, fun heq ↦ v.2 (Subtype.ext (by
            have : v.1.1 + x - x = 0 := by rw [heq, sub_self]
            simpa using this))⟩,
            LinSubspace.ext <| by
              simp only [π, add_sub_cancel_right]
              have hle : Submodule.span F {v.1.1} ≤ L.carrier :=
                Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v.1.2)
              have hvne : v.1.1 ≠ 0 := fun h0 ↦ v.2 (Subtype.ext h0)
              exact Submodule.eq_of_le_of_finrank_eq hle
                (by rw [finrank_span_singleton hvne, L.finrank_eq])⟩
        left_inv := fun y ↦ Subtype.ext <| Subtype.ext (sub_add_cancel y.1.1 x)
        right_inv := fun v ↦ Subtype.ext <| Subtype.ext (add_sub_cancel_right v.1.1 x) }
    rw [show #(Finset.univ.filter fun y : {y : Fin m → F // y ≠ x} ↦ π y = L) =
        Fintype.card {y : {y : Fin m → F // y ≠ x} // π y = L} from (Fintype.card_subtype _).symm,
      Fintype.card_congr e]
    have hcompl := Fintype.card_subtype_compl (fun v : L.carrier ↦ v = 0)
    have hzero : Fintype.card {v : L.carrier // v = 0} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun ⟨v, hv⟩ ↦ Subtype.ext hv⟩
    rw [hcompl, hcardL, hzero]
  have hblow := secondSingularValue_blowup hreg2 (by omega : 0 < q - 1) π hfib
  have hmul_q : (q - 1) * qNum q 3 = q ^ 3 - 1 := by
    rw [mul_comm]; exact qNum_mul_sub_one q 3 (by omega)
  rw [hmul_q] at hblow
  let eC := affThroughEquivLin (F := F) (V := Fin m → F) x 3
  have hiff : ∀ (y : {y : Fin m → F // y ≠ x})
      (C : {C : AffSubspace F (Fin m → F) 3 // x ∈ C.carrier}),
      y.1 ∈ C.1.carrier ↔ (π y).carrier ≤ (eC C).carrier := fun y C ↦ by
    rw [← AffineSubspace.mk'_eq C.2, AffineSubspace.mem_mk']
    simp only [π, eC, affThroughEquivLin_carrier, Submodule.span_le,
      Set.singleton_subset_iff, SetLike.mem_coe]
    rfl
  have htr := isBiregular_congr_right eC hiff hblow.1
  exact ⟨htr.1, by rw [htr.2, hblow.2]; exact hsv2⟩

/-- **`G₅ = G(𝔽_q^m, 𝒞)`** (points vs all affine cubes in `Fin m → F`):
biregular with `secondSingularValue < 1 / (q * √q)`. -/
theorem secondSingularValue_G5 {m : ℕ} (hm : 4 ≤ m) :
    let E : (Fin m → F) → AffSubspace F (Fin m → F) 3 → Prop := fun x C ↦ x ∈ C.carrier
    let dA := Fintype.card (LinSubspace F (Fin m → F) 3)
    let dB := Fintype.card F ^ 3
    IsBiregular E dA dB ∧
    secondSingularValue E dA < 1 / ((Fintype.card F : ℝ) * Real.sqrt (Fintype.card F : ℝ)) := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  let E : (Fin m → F) → AffSubspace F (Fin m → F) 3 → Prop := fun x C ↦ x ∈ C.carrier
  let dA := Fintype.card (LinSubspace F (Fin m → F) 3)
  let dB := q ^ 3
  have hdA_pos : 0 < dA := card_linSubspace_pos (by rw [Module.finrank_fin_fun]; omega)
  have hdB_pos : 0 < dB := pow_pos (by omega) 3
  have hreg : IsBiregular E dA dB := by
    refine isBiregular_of_deg (fun x ↦ ?_) (fun C ↦ ?_)
    · rw [show #(Finset.univ.filter fun C : AffSubspace F (Fin m → F) 3 ↦ x ∈ C.carrier) =
          Fintype.card {C : AffSubspace F (Fin m → F) 3 // x ∈ C.carrier} from
          (Fintype.card_subtype _).symm,
        Fintype.card_congr (affThroughEquivLin x 3)]
    · rw [show #(Finset.univ.filter fun x : Fin m → F ↦ x ∈ C.carrier) =
          Fintype.card C.carrier from (Fintype.card_subtype _).symm]
      simpa [dB, Nat.card_eq_fintype_card] using natCard_affSubspace_points C
  let c₁ := Fintype.card (LinSubspace F (Fin (m - 1) → F) 2)
  have hcodeg : ∀ x₁ x₂ : Fin m → F, x₁ ≠ x₂ →
      #(Finset.univ.filter fun C : AffSubspace F (Fin m → F) 3 ↦ E x₁ C ∧ E x₂ C) = c₁ := by
    intro x₁ x₂ hne
    let L : LinSubspace F (Fin m → F) 1 :=
      ⟨Submodule.span F {x₂ - x₁}, finrank_span_singleton (sub_ne_zero.mpr hne.symm)⟩
    let e1 : {C : AffSubspace F (Fin m → F) 3 // x₁ ∈ C.carrier ∧ x₂ ∈ C.carrier} ≃
        {W : LinSubspace F (Fin m → F) 3 // L.carrier ≤ W.carrier} :=
      { toFun := fun C ↦
          ⟨⟨C.1.carrier.direction, C.1.direction_finrank_eq⟩,
            Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
              (AffineSubspace.vsub_mem_direction C.2.2 C.2.1))⟩
        invFun := fun W ↦
          ⟨⟨AffineSubspace.mk' x₁ W.1.carrier,
              ⟨x₁, AffineSubspace.self_mem_mk' x₁ W.1.carrier⟩, by
                rw [AffineSubspace.direction_mk', W.1.finrank_eq]⟩,
            ⟨AffineSubspace.self_mem_mk' x₁ W.1.carrier, by
              rw [AffineSubspace.mem_mk']
              exact W.2 (Submodule.subset_span (Set.mem_singleton _))⟩⟩
        left_inv := fun C ↦ Subtype.ext <| AffSubspace.ext (AffineSubspace.mk'_eq C.2.1)
        right_inv := fun W ↦ Subtype.ext <|
          LinSubspace.ext (AffineSubspace.direction_mk' x₁ W.1.carrier) }
    rw [show #(Finset.univ.filter fun C : AffSubspace F (Fin m → F) 3 ↦ E x₁ C ∧ E x₂ C) =
        Fintype.card {C : AffSubspace F (Fin m → F) 3 // x₁ ∈ C.carrier ∧ x₂ ∈ C.carrier} from
        (Fintype.card_subtype _).symm,
      Fintype.card_congr e1, Fintype.card_congr (linAboveEquivQuot (by omega : 1 ≤ 3) L)]
    exact card_linSubspace_eq_of_finrank_eq (by
      have h1 := Submodule.finrank_quotient_add_finrank L.carrier
      rw [L.finrank_eq, Module.finrank_fin_fun] at h1
      rw [Module.finrank_fin_fun]; omega) 2
  have hcardA : 1 < Fintype.card (Fin m → F) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    calc 1 < 2 ^ 4 := by norm_num
      _ ≤ q ^ m := (Nat.pow_le_pow_left hq 4).trans (Nat.pow_le_pow_right (by omega) hm)
  have hratio : dA * (q ^ 3 - 1) = c₁ * (q ^ m - 1) :=
    card_linSubspace_mul_pow_sub_one (F := F) (n := m) (k := 3) (by omega) (by omega)
  have hc₁_le : c₁ ≤ dA := by
    have hlt : q ^ 3 - 1 ≤ q ^ m - 1 :=
      Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega : 0 < q) (by omega : 3 ≤ m)) 1
    have h1 : c₁ * (q ^ 3 - 1) ≤ dA * (q ^ 3 - 1) := by
      rw [hratio]; exact Nat.mul_le_mul_left c₁ hlt
    have hq3pos : 0 < q ^ 3 - 1 := by
      have : 2 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hq 3
      omega
    exact Nat.le_of_mul_le_mul_right h1 hq3pos
  refine ⟨hreg, ?_⟩
  rw [secondSingularValue_of_const_codegree hreg hdA_pos hdB_pos hc₁_le hcardA hcodeg]
  have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  rw [Real.sqrt_lt' (by positivity), div_pow, one_pow, mul_pow, Real.sq_sqrt (le_of_lt hqposR)]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hdB_cast : (dB : ℝ) = (q : ℝ) ^ 3 := by dsimp only [dB]; push_cast; rfl
  rw [hdB_cast, Nat.cast_sub hc₁_le]
  have hc₁_pos : (0 : ℝ) < (c₁ : ℝ) := by
    exact_mod_cast card_linSubspace_pos (F := F) (V := Fin (m - 1) → F) (k := 2)
      (by rw [Module.finrank_fin_fun]; omega)
  have hq3 : (q : ℝ) ^ 2 * (q : ℝ) = (q : ℝ) ^ 3 := by ring
  rw [hq3]
  have hq3pos : (0 : ℝ) < (q : ℝ) ^ 3 := pow_pos hqposR 3
  nlinarith

/-- **`G₆ = G(𝔽_q^3, ℒ)`** (points vs affine lines in `Fin 3 → F`):
biregular with `secondSingularValue < 1 / √q`. -/
theorem secondSingularValue_G6 :
    let E : (Fin 3 → F) → AffSubspace F (Fin 3 → F) 1 → Prop := fun x L ↦ x ∈ L.carrier
    let dA := qNum (Fintype.card F) 3
    let dB := Fintype.card F
    IsBiregular E dA dB ∧
    secondSingularValue E dA < 1 / Real.sqrt (Fintype.card F : ℝ) := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  let E : (Fin 3 → F) → AffSubspace F (Fin 3 → F) 1 → Prop := fun x L ↦ x ∈ L.carrier
  let dA := qNum q 3
  let dB := q
  have hdA_pos : 0 < dA := qNum_pos (by omega)
  have hdB_pos : 0 < dB := by omega
  have hreg : IsBiregular E dA dB := by
    refine isBiregular_of_deg (fun x ↦ ?_) (fun L ↦ ?_)
    · rw [show #(Finset.univ.filter fun L : AffSubspace F (Fin 3 → F) 1 ↦ x ∈ L.carrier) =
          Fintype.card {L : AffSubspace F (Fin 3 → F) 1 // x ∈ L.carrier} from
          (Fintype.card_subtype _).symm,
        Fintype.card_congr (affThroughEquivLin x 1), card_linSubspace_one, Module.finrank_fin_fun]
    · rw [show #(Finset.univ.filter fun x : Fin 3 → F ↦ x ∈ L.carrier) = Fintype.card L.carrier from
          (Fintype.card_subtype _).symm]
      simpa [dB, Nat.card_eq_fintype_card] using natCard_affSubspace_points L
  have hcodeg : ∀ x₁ x₂ : Fin 3 → F, x₁ ≠ x₂ →
      #(Finset.univ.filter fun L : AffSubspace F (Fin 3 → F) 1 ↦ E x₁ L ∧ E x₂ L) = 1 := by
    intro x₁ x₂ hne
    let L₀ : AffSubspace F (Fin 3 → F) 1 :=
      ⟨AffineSubspace.mk' x₁ (Submodule.span F {x₂ - x₁}),
        ⟨x₁, AffineSubspace.self_mem_mk' _ _⟩, by
          rw [AffineSubspace.direction_mk', finrank_span_singleton (sub_ne_zero.mpr hne.symm)]⟩
    have hsing : (Finset.univ.filter fun L : AffSubspace F (Fin 3 → F) 1 ↦ E x₁ L ∧ E x₂ L) =
        {L₀} := by
      ext L
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, E]
      constructor
      · intro ⟨h1, h2⟩
        apply AffSubspace.ext
        rw [← AffineSubspace.mk'_eq h1]
        have hle : Submodule.span F {x₂ - x₁} ≤ L.carrier.direction :=
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
            (AffineSubspace.vsub_mem_direction h2 h1))
        have hdir : Submodule.span F {x₂ - x₁} = L.carrier.direction :=
          Submodule.eq_of_le_of_finrank_eq hle
            (by rw [finrank_span_singleton (sub_ne_zero.mpr hne.symm), L.direction_finrank_eq])
        rw [← hdir]
      · rintro rfl
        exact ⟨AffineSubspace.self_mem_mk' _ _, by
          rw [AffineSubspace.mem_mk']; exact Submodule.subset_span (Set.mem_singleton _)⟩
    rw [hsing, Finset.card_singleton]
  have hcardA : 1 < Fintype.card (Fin 3 → F) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    have hq3 : 2 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hq 3
    change 1 < q ^ 3
    omega
  have hc₁_le : 1 ≤ dA := hdA_pos
  refine ⟨hreg, ?_⟩
  rw [secondSingularValue_of_const_codegree hreg hdA_pos hdB_pos hc₁_le hcardA hcodeg]
  have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  rw [Real.sqrt_lt' (by positivity), div_pow, one_pow, Real.sq_sqrt (le_of_lt hqposR)]
  rw [div_lt_div_iff₀ (by positivity) hqposR]
  have hdA_val : (dA : ℝ) = (q : ℝ) ^ 2 + (q : ℝ) + 1 := by
    dsimp only [dA]; rw [qNum_three]; push_cast; ring
  rw [Nat.cast_sub hc₁_le, Nat.cast_one, hdA_val]
  nlinarith

/-- **`G₁ = G(ℒ \ ℒ_x, 𝒞_x)`** (affine lines not containing `x` vs affine cubes containing `x`):
uniform `(q^2 - 1)`-fold blow-up of `G(Gr(m, 2), Gr(m, 3))`, giving
`secondSingularValue < 1 / √q` via `grassmann_downOp_sq_le`. -/
theorem secondSingularValue_G1 {m : ℕ} (hm : 4 ≤ m) (x : Fin m → F)
    [Fintype {L : AffSubspace F (Fin m → F) 1 // x ∉ L.carrier}]
    [Fintype {C : AffSubspace F (Fin m → F) 3 // x ∈ C.carrier}] :
    let E : {L : AffSubspace F (Fin m → F) 1 // x ∉ L.carrier} →
        {C : AffSubspace F (Fin m → F) 3 // x ∈ C.carrier} → Prop :=
      fun L C ↦ L.1.carrier ≤ C.1.carrier
    let dA := qNum (Fintype.card F) (m - 2)
    let dB := (Fintype.card F ^ 2 - 1) * qNum (Fintype.card F) 3
    IsBiregular E dA dB ∧
    secondSingularValue E dA < 1 / Real.sqrt (Fintype.card F : ℝ) := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  let E23 : LinSubspace F (Fin m → F) 2 → LinSubspace F (Fin m → F) 3 → Prop :=
    fun P C ↦ P.carrier ≤ C.carrier
  let d2 := qNum q (m - 2)
  let d3 := qNum q 3
  have hd2_pos : 0 < d2 := qNum_pos (by omega)
  have hd3_pos : 0 < d3 := qNum_pos (by omega)
  have hreg23 : IsBiregular E23 d2 d3 := by
    refine isBiregular_of_deg (fun P ↦ ?_) (fun C ↦ ?_)
    · simpa [d2, Module.finrank_fin_fun] using card_linSubspace_above_pred (k := 3) (by omega) P
    · simpa [d3] using card_linSubspace_below_pred (k := 3) (by omega) C
  have hsv23 : secondSingularValue E23 d2 < 1 / Real.sqrt (q : ℝ) := by
    have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    let c : ℝ := Real.sqrt (((q : ℝ) * (qNum q 2 : ℝ) * (qNum q (m - 3) : ℝ)) /
      ((d2 : ℝ) * (d3 : ℝ)))
    have hle_c : secondSingularValue E23 d2 ≤ c := by
      rw [secondSingularValue_le_iff hreg23 hd2_pos hd3_pos (Real.sqrt_nonneg _)]
      intro f hf
      rw [Real.sq_sqrt (by positivity)]
      have hdown := grassmann_downOp_sq_le (F := F) (V := Fin m → F) (k := 3)
        (by omega) (by rw [Module.finrank_fin_fun]; omega) f hf
      rw [Module.finrank_fin_fun] at hdown
      have hbiadj : ∀ P : LinSubspace F (Fin m → F) 2,
          biadjMean E23 d2 f P = downOp f P / (d2 : ℝ) := fun P ↦ by
        rw [biadjMean_eq_sum, downOp_eq_sum]
      simp_rw [hbiadj, div_pow, ← Finset.sum_div, div_div]
      have hcard : (Fintype.card (LinSubspace F (Fin m → F) 2) : ℝ) * (d2 : ℝ) =
          (Fintype.card (LinSubspace F (Fin m → F) 3) : ℝ) * (d3 : ℝ) := by
        exact_mod_cast hreg23.card_mul_eq
      have hN3pos : (0 : ℝ) < (Fintype.card (LinSubspace F (Fin m → F) 3) : ℝ) := by
        exact_mod_cast card_linSubspace_pos (F := F) (V := Fin m → F) (k := 3)
          (by rw [Module.finrank_fin_fun]; omega)
      have hden_eq : (d2 : ℝ) ^ 2 * (Fintype.card (LinSubspace F (Fin m → F) 2) : ℝ) =
          (d2 : ℝ) * (d3 : ℝ) * (Fintype.card (LinSubspace F (Fin m → F) 3) : ℝ) := by
        calc
          (d2 : ℝ) ^ 2 * (Fintype.card (LinSubspace F (Fin m → F) 2) : ℝ)
              = (d2 : ℝ) * ((Fintype.card (LinSubspace F (Fin m → F) 2) : ℝ) * (d2 : ℝ)) := by
                ring
          _ = (d2 : ℝ) * ((Fintype.card (LinSubspace F (Fin m → F) 3) : ℝ) * (d3 : ℝ)) := by
                rw [hcard]
          _ = (d2 : ℝ) * (d3 : ℝ) * (Fintype.card (LinSubspace F (Fin m → F) 3) : ℝ) := by ring
      rw [hden_eq]
      calc
        (∑ P : LinSubspace F (Fin m → F) 2, (downOp f P) ^ 2) /
            ((d2 : ℝ) * (d3 : ℝ) * (Fintype.card (LinSubspace F (Fin m → F) 3) : ℝ))
          ≤ (((q : ℝ) * (qNum q 2 : ℝ) * (qNum q (m - 3) : ℝ)) *
              ∑ W : LinSubspace F (Fin m → F) 3, (f W) ^ 2) /
              ((d2 : ℝ) * (d3 : ℝ) * (Fintype.card (LinSubspace F (Fin m → F) 3) : ℝ)) := by
              gcongr
        _ = ((q : ℝ) * (qNum q 2 : ℝ) * (qNum q (m - 3) : ℝ)) / ((d2 : ℝ) * (d3 : ℝ)) *
              ((∑ W : LinSubspace F (Fin m → F) 3, (f W) ^ 2) /
                (Fintype.card (LinSubspace F (Fin m → F) 3) : ℝ)) := by
              field_simp
    refine lt_of_le_of_lt hle_c ?_
    dsimp only [c]
    rw [Real.sqrt_lt' (by positivity), div_pow, one_pow, Real.sq_sqrt (le_of_lt hqposR)]
    rw [div_lt_div_iff₀ (by positivity) hqposR]
    have hd2_eq : (d2 : ℝ) = 1 + (q : ℝ) * (qNum q (m - 3) : ℝ) := by
      dsimp only [d2]
      rw [show m - 2 = (m - 3) + 1 by omega, qNum_succ']
      push_cast; ring
    have hd3_eq : (d3 : ℝ) = (q : ℝ) ^ 2 + (q : ℝ) + 1 := by
      dsimp only [d3]; rw [qNum_three]; push_cast; ring
    have hq2_eq : (qNum q 2 : ℝ) = (q : ℝ) + 1 := by rw [qNum_two]; push_cast; ring
    rw [hd2_eq, hd3_eq, hq2_eq]
    have hnn : (0 : ℝ) < (qNum q (m - 3) : ℝ) := by
      exact_mod_cast qNum_pos (q := q) (m := m - 3) (by omega)
    nlinarith
  let π : {L : AffSubspace F (Fin m → F) 1 // x ∉ L.carrier} →
      LinSubspace F (Fin m → F) 2 := fun L ↦
    ⟨L.1.carrier.direction ⊔ Submodule.span F {L.1.nonempty.choose - x}, by
      have hnotmem : L.1.nonempty.choose - x ∉ L.1.carrier.direction := by
        intro hmem
        apply L.2
        have hneg : -(L.1.nonempty.choose - x) ∈ L.1.carrier.direction :=
          L.1.carrier.direction.neg_mem hmem
        have hadd := AffineSubspace.vadd_mem_of_mem_direction hneg L.1.nonempty.choose_spec
        simpa using hadd
      rw [Submodule.finrank_sup_span_singleton hnotmem, L.1.direction_finrank_eq]⟩
  have hπ_le : ∀ (L : {L : AffSubspace F (Fin m → F) 1 // x ∉ L.carrier})
      (C : {C : AffSubspace F (Fin m → F) 3 // x ∈ C.carrier}),
      L.1.carrier ≤ C.1.carrier ↔ (π L).carrier ≤ (affThroughEquivLin x 3 C).carrier := fun L C ↦ by
    simp only [π, affThroughEquivLin_carrier, sup_le_iff, Submodule.span_le,
      Set.singleton_subset_iff, SetLike.mem_coe]
    constructor
    · intro hle
      exact ⟨AffineSubspace.direction_le hle,
        AffineSubspace.vsub_mem_direction (hle L.1.nonempty.choose_spec) C.2⟩
    · rintro ⟨hdir, hpt⟩
      rw [← AffineSubspace.mk'_eq L.1.nonempty.choose_spec, ← AffineSubspace.mk'_eq C.2]
      intro y hy
      rw [AffineSubspace.mem_mk'] at hy ⊢
      have hsum := C.1.carrier.direction.add_mem (hdir hy) hpt
      simpa [sub_add_sub_cancel] using hsum
  have hfib : ∀ P : LinSubspace F (Fin m → F) 2,
      #(Finset.univ.filter fun L : {L : AffSubspace F (Fin m → F) 1 // x ∉ L.carrier} ↦
        π L = P) = q ^ 2 - 1 := by
    intro P
    let φ : P.carrier →ᵃ[F] (Fin m → F) :=
      { toFun := fun v ↦ v.1 + x
        linear := P.carrier.subtype
        map_vadd' := fun p v ↦ by simp [add_comm, add_left_comm] }
    let eP : {L : {L : AffSubspace F (Fin m → F) 1 // x ∉ L.carrier} // π L = P} ≃
        {L : AffSubspace F P.carrier 1 // (0 : P.carrier) ∉ L.carrier} :=
      { toFun := fun L ↦
          have hmemP : L.1.1.nonempty.choose - x ∈ P.carrier := by
            rw [← congrArg LinSubspace.carrier L.2]
            exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
          have hne : ((L.1.1.carrier.comap φ : AffineSubspace F P.carrier) :
              Set P.carrier).Nonempty :=
            ⟨⟨L.1.1.nonempty.choose - x, hmemP⟩, by
              change φ ⟨L.1.1.nonempty.choose - x, hmemP⟩ ∈ L.1.1.carrier
              simpa [φ, sub_add_cancel] using L.1.1.nonempty.choose_spec⟩
          ⟨⟨L.1.1.carrier.comap φ, hne, by
              have hleP : L.1.1.carrier.direction ≤ P.carrier := by
                rw [← congrArg LinSubspace.carrier L.2]; exact le_sup_left
              rw [direction_comap_of_nonempty hne,
                (Submodule.comapSubtypeEquivOfLe hleP).finrank_eq, L.1.1.direction_finrank_eq]⟩,
            by
              intro h0
              simp only [AffineSubspace.mem_comap, φ, AffineMap.coe_mk, ZeroMemClass.coe_zero,
                zero_add] at h0
              exact L.1.2 h0⟩
        invFun := fun L ↦
          let L' : AffSubspace F (Fin m → F) 1 :=
            ⟨L.1.carrier.map φ,
              by
                obtain ⟨v, hv⟩ := L.1.nonempty
                exact ⟨φ v, AffineSubspace.mem_map.mpr ⟨v, hv, rfl⟩⟩,
              by
                rw [AffineSubspace.map_direction]
                exact ((Submodule.equivMapOfInjective P.carrier.subtype
                  P.carrier.injective_subtype L.1.carrier.direction).symm.finrank_eq).trans
                  L.1.direction_finrank_eq⟩
          have hxnot : x ∉ L'.carrier := by
            intro hx
            obtain ⟨v, hv, hvx⟩ := AffineSubspace.mem_map.mp hx
            have hv0 : v = 0 := Subtype.ext (by
              have : v.1 + x = 0 + x := by simpa [φ] using hvx
              exact add_right_cancel this)
            exact L.2 (hv0 ▸ hv)
          ⟨⟨L', hxnot⟩, LinSubspace.ext <| by
            have hle1 : L'.carrier.direction ≤ P.carrier := by
              rw [AffineSubspace.map_direction]; exact Submodule.map_subtype_le P.carrier _
            have hmem2 : L'.nonempty.choose - x ∈ P.carrier := by
              obtain ⟨v, _, hvx⟩ := AffineSubspace.mem_map.mp L'.nonempty.choose_spec
              have hv : L'.nonempty.choose - x = v.1 := sub_eq_of_eq_add hvx.symm
              exact hv.symm ▸ v.2
            have hle : (π ⟨L', hxnot⟩).carrier ≤ P.carrier :=
              sup_le hle1 (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem2))
            exact Submodule.eq_of_le_of_finrank_eq hle
              ((π ⟨L', hxnot⟩).finrank_eq.trans P.finrank_eq.symm)⟩
        left_inv := fun L ↦ Subtype.ext <| Subtype.ext <| AffSubspace.ext <| by
          ext y
          simp only [AffineSubspace.mem_map, AffineSubspace.mem_comap, φ, AffineMap.coe_mk]
          constructor
          · rintro ⟨v, hv, rfl⟩; exact hv
          · intro hy
            have hyP : y - x ∈ P.carrier := by
              rw [← congrArg LinSubspace.carrier L.2]
              have h1 : y - L.1.1.nonempty.choose ∈ L.1.1.carrier.direction :=
                AffineSubspace.vsub_mem_direction hy L.1.1.nonempty.choose_spec
              have h2 : L.1.1.nonempty.choose - x ∈
                  Submodule.span F {L.1.1.nonempty.choose - x} :=
                Submodule.subset_span (Set.mem_singleton _)
              have hsum := Submodule.add_mem _ (Submodule.mem_sup_left h1)
                (Submodule.mem_sup_right h2)
              simpa [sub_add_sub_cancel] using hsum
            exact ⟨⟨y - x, hyP⟩, by simpa [sub_add_cancel] using hy, sub_add_cancel y x⟩
        right_inv := fun L ↦ Subtype.ext <| AffSubspace.ext <| by
          ext v
          simp only [AffineSubspace.mem_comap, AffineSubspace.mem_map, φ, AffineMap.coe_mk]
          constructor
          · rintro ⟨w, hw, hEq⟩
            have : w = v := Subtype.ext (add_right_cancel hEq)
            exact this ▸ hw
          · intro hv; exact ⟨v, hv, rfl⟩ }
    rw [show #(Finset.univ.filter fun L : {L : AffSubspace F (Fin m → F) 1 // x ∉ L.carrier} ↦
        π L = P) =
        Fintype.card {L : {L : AffSubspace F (Fin m → F) 1 // x ∉ L.carrier} // π L = P} from
        (Fintype.card_subtype _).symm,
      Fintype.card_congr eP]
    have hcompl := Fintype.card_subtype_compl
      (fun L : AffSubspace F P.carrier 1 ↦ (0 : P.carrier) ∈ L.carrier)
    have htot : Fintype.card (AffSubspace F P.carrier 1) = q * (q + 1) := by
      rw [card_affSubspace, card_linSubspace_one, P.finrank_eq, qNum_two]
      simp [pow_one]; ring
    have h0 : Fintype.card {L : AffSubspace F P.carrier 1 // (0 : P.carrier) ∈ L.carrier} =
        q + 1 := by
      rw [Fintype.card_congr (affThroughEquivLin (0 : P.carrier) 1), card_linSubspace_one,
        P.finrank_eq, qNum_two]
      ring
    have hq2 : q * (q + 1) - (q + 1) = q ^ 2 - 1 := by
      have : q * (q + 1) = q ^ 2 + q := by ring
      omega
    omega
  have hq2pos : 0 < q ^ 2 - 1 := by
    have : 4 ≤ q ^ 2 := by nlinarith
    omega
  have hblow := secondSingularValue_blowup hreg23 hq2pos π hfib
  have htr := isBiregular_congr_right (affThroughEquivLin (F := F) (V := Fin m → F) x 3)
    hπ_le hblow.1
  exact ⟨htr.1, by rw [htr.2, hblow.2]; exact hsv23⟩

/-- **`G₄ = G(𝔽_q^m \ ℓ, 𝒞_ℓ)`** (points off a fixed affine line `ℓ` vs affine cubes containing
`ℓ`): uniform `q(q - 1)`-fold blow-up of `G(Gr(m-1, 1), Gr(m-1, 2))`, giving
`secondSingularValue < 1 / √q`. -/
theorem secondSingularValue_G4 {m : ℕ} (hm : 4 ≤ m) (ℓ : AffSubspace F (Fin m → F) 1)
    [Fintype {y : Fin m → F // y ∉ ℓ.carrier}]
    [Fintype {C : AffSubspace F (Fin m → F) 3 // ℓ.carrier ≤ C.carrier}] :
    let E : {y : Fin m → F // y ∉ ℓ.carrier} →
        {C : AffSubspace F (Fin m → F) 3 // ℓ.carrier ≤ C.carrier} → Prop :=
      fun y C ↦ y.1 ∈ C.1.carrier
    let dA := qNum (Fintype.card F) (m - 2)
    let dB := Fintype.card F ^ 3 - Fintype.card F
    IsBiregular E dA dB ∧
    secondSingularValue E dA < 1 / Real.sqrt (Fintype.card F : ℝ) := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  set Vq := (Fin m → F) ⧸ ℓ.carrier.direction
  have hdimVq : Module.finrank F Vq = m - 1 := by
    dsimp only [Vq]
    have h1 := Submodule.finrank_quotient_add_finrank ℓ.carrier.direction
    rw [ℓ.direction_finrank_eq, Module.finrank_fin_fun] at h1; omega
  let E12 : LinSubspace F Vq 1 → LinSubspace F Vq 2 → Prop := fun L P ↦ L.carrier ≤ P.carrier
  let d1 := qNum q (m - 2)
  let d2 := qNum q 2
  have hd1_pos : 0 < d1 := qNum_pos (by omega)
  have hd2_pos : 0 < d2 := qNum_pos (by omega)
  have hreg12 : IsBiregular E12 d1 d2 := by
    refine isBiregular_of_deg (fun L ↦ ?_) (fun P ↦ ?_)
    · have h := card_linSubspace_above_pred (F := F) (V := Vq) (k := 2) (by omega) L
      rw [hdimVq, show m - 1 - 1 = m - 2 by omega] at h
      exact h
    · simpa [d2] using card_linSubspace_below_pred (F := F) (V := Vq) (k := 2) (by omega) P
  have hcodeg12 : ∀ L₁ L₂ : LinSubspace F Vq 1, L₁ ≠ L₂ →
      #(Finset.univ.filter fun P : LinSubspace F Vq 2 ↦ E12 L₁ P ∧ E12 L₂ P) = 1 := by
    intro L₁ L₂ hne
    have hinf0 : Module.finrank F ↥(L₁.carrier ⊓ L₂.carrier) = 0 := by
      have hle : Module.finrank F ↥(L₁.carrier ⊓ L₂.carrier) ≤ 1 :=
        (Submodule.finrank_mono inf_le_left).trans_eq L₁.finrank_eq
      have hne1 : Module.finrank F ↥(L₁.carrier ⊓ L₂.carrier) ≠ 1 := fun hdim ↦ by
        have h1 := Submodule.eq_of_le_of_finrank_eq
          (inf_le_left : L₁.carrier ⊓ L₂.carrier ≤ L₁.carrier) (hdim.trans L₁.finrank_eq.symm)
        have h2 := Submodule.eq_of_le_of_finrank_eq
          (inf_le_right : L₁.carrier ⊓ L₂.carrier ≤ L₂.carrier) (hdim.trans L₂.finrank_eq.symm)
        exact hne (LinSubspace.ext (h1.symm.trans h2))
      omega
    have hsup_dim : Module.finrank F ↥(L₁.carrier ⊔ L₂.carrier) = 2 := by
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq L₁.carrier L₂.carrier
      rw [L₁.finrank_eq, L₂.finrank_eq, hinf0] at hmod; omega
    have hsing : (Finset.univ.filter fun P : LinSubspace F Vq 2 ↦ E12 L₁ P ∧ E12 L₂ P) =
        {⟨L₁.carrier ⊔ L₂.carrier, hsup_dim⟩} := by
      ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, E12]
      constructor
      · intro ⟨h1, h2⟩
        exact LinSubspace.ext (Submodule.eq_of_le_of_finrank_eq (sup_le h1 h2)
          (hsup_dim.trans P.finrank_eq.symm)).symm
      · rintro rfl; exact ⟨le_sup_left, le_sup_right⟩
    rw [hsing, Finset.card_singleton]
  have hcard1 : 1 < Fintype.card (LinSubspace F Vq 1) := by
    rw [card_linSubspace_one, hdimVq]
    have hpow := pow_pred_le_qNum (q := q) (m := m - 1) (by omega)
    have : 2 ≤ q ^ (m - 1 - 1) := by
      calc 2 ≤ q ^ 1 := by simpa using hq
        _ ≤ q ^ (m - 1 - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    change 1 < qNum q (m - 1)
    omega
  have hsv12 : secondSingularValue E12 d1 < 1 / Real.sqrt (q : ℝ) := by
    rw [secondSingularValue_of_const_codegree hreg12 hd1_pos hd2_pos hd1_pos hcard1 hcodeg12]
    have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    rw [Real.sqrt_lt' (by positivity), div_pow, one_pow, Real.sq_sqrt (le_of_lt hqposR)]
    rw [div_lt_div_iff₀ (by positivity) hqposR]
    have hd2_val : (d2 : ℝ) = (q : ℝ) + 1 := by dsimp only [d2]; rw [qNum_two]; push_cast; ring
    rw [Nat.cast_sub hd1_pos, Nat.cast_one, hd2_val]
    have hd1_posR : (0 : ℝ) < (d1 : ℝ) := by exact_mod_cast hd1_pos
    nlinarith
  let x₀ := ℓ.nonempty.choose
  have hx₀ : x₀ ∈ ℓ.carrier := ℓ.nonempty.choose_spec
  let π : {y : Fin m → F // y ∉ ℓ.carrier} → LinSubspace F Vq 1 := fun y ↦
    ⟨Submodule.span F {Submodule.Quotient.mk (y.1 - x₀)},
      finrank_span_singleton (fun h0 ↦ y.2 (by
        have hmem : y.1 - x₀ ∈ ℓ.carrier.direction := (Submodule.Quotient.mk_eq_zero _).mp h0
        simpa using AffineSubspace.vadd_mem_of_mem_direction hmem hx₀))⟩
  let eC := affAboveEquivQuot (F := F) (V := Fin m → F) (by omega : 1 ≤ 3) ℓ
  have hiff : ∀ (y : {y : Fin m → F // y ∉ ℓ.carrier})
      (C : {C : AffSubspace F (Fin m → F) 3 // ℓ.carrier ≤ C.carrier}),
      y.1 ∈ C.1.carrier ↔ (π y).carrier ≤ (eC C).carrier := fun y C ↦ by
    simp only [π, eC, Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    rw [← AffineSubspace.mk'_eq (C.2 hx₀), AffineSubspace.mem_mk']
    exact (mem_affAboveEquivQuot_carrier_iff _ ℓ C (y.1 - x₀)).symm
  have hfib : ∀ L : LinSubspace F Vq 1,
      #(Finset.univ.filter fun y : {y : Fin m → F // y ∉ ℓ.carrier} ↦ π y = L) =
        q * (q - 1) := by
    intro L
    let eL : {y : {y : Fin m → F // y ∉ ℓ.carrier} // π y = L} ≃
        {v : L.carrier // v ≠ 0} × ℓ.carrier.direction :=
      { toFun := fun y ↦
          let qy : L.carrier := ⟨Submodule.Quotient.mk (y.1.1 - x₀), by
            rw [← congrArg LinSubspace.carrier y.2]
            exact Submodule.subset_span (Set.mem_singleton _)⟩
          have hqy_ne : qy ≠ 0 := fun h0 ↦ y.1.2 (by
            have hmem : y.1.1 - x₀ ∈ ℓ.carrier.direction :=
              (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val h0)
            simpa using AffineSubspace.vadd_mem_of_mem_direction hmem hx₀)
          ⟨⟨qy, hqy_ne⟩,
            ⟨(y.1.1 - x₀) - Quotient.out qy.1, by
              rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
              exact (Submodule.Quotient.mk_out qy.1).symm⟩⟩
        invFun := fun ⟨v, u⟩ ↦
          have hv_ne : v.1.1 ≠ 0 := fun h0 ↦ v.2 (Subtype.ext h0)
          let y : Fin m → F := Quotient.out v.1.1 + u.1 + x₀
          have hqu : Submodule.Quotient.mk (p := ℓ.carrier.direction) u.1 = 0 :=
            (Submodule.Quotient.mk_eq_zero _).mpr u.2
          have hy' : y - x₀ = Quotient.out v.1.1 + u.1 := by simp [y]
          have hmk : Submodule.Quotient.mk (p := ℓ.carrier.direction) (y - x₀) = v.1.1 := by
            rw [hy', Submodule.Quotient.mk_add, Submodule.Quotient.mk_out, hqu, add_zero]
          have hy_not : y ∉ ℓ.carrier := by
            intro hy
            have hmem : y - x₀ ∈ ℓ.carrier.direction := AffineSubspace.vsub_mem_direction hy hx₀
            have hq0 : Submodule.Quotient.mk (p := ℓ.carrier.direction) (y - x₀) = 0 :=
              (Submodule.Quotient.mk_eq_zero _).mpr hmem
            exact hv_ne (hmk.symm.trans hq0)
          ⟨⟨y, hy_not⟩, LinSubspace.ext <| by
            simp only [π, hmk]
            have hle : Submodule.span F {v.1.1} ≤ L.carrier :=
              Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v.1.2)
            exact Submodule.eq_of_le_of_finrank_eq hle
              (by rw [finrank_span_singleton hv_ne, L.finrank_eq])⟩
        left_inv := fun y ↦ Subtype.ext <| Subtype.ext <| by
          simp only [add_sub_cancel, sub_add_cancel]
        right_inv := fun ⟨v, u⟩ ↦ by
          have hqu : Submodule.Quotient.mk (p := ℓ.carrier.direction) u.1 = 0 :=
            (Submodule.Quotient.mk_eq_zero _).mpr u.2
          have hmk : Submodule.Quotient.mk (p := ℓ.carrier.direction)
              (Quotient.out v.1.1 + u.1 + x₀ - x₀) = v.1.1 := by
            rw [add_sub_cancel_right, Submodule.Quotient.mk_add, Submodule.Quotient.mk_out,
              hqu, add_zero]
          refine Prod.ext (Subtype.ext (Subtype.ext hmk)) (Subtype.ext ?_)
          change (Quotient.out v.1.1 + u.1 + x₀ - x₀) -
            Quotient.out (Submodule.Quotient.mk (p := ℓ.carrier.direction)
              (Quotient.out v.1.1 + u.1 + x₀ - x₀)) = u.1
          rw [hmk, add_sub_cancel_right, add_sub_cancel_left] }
    rw [show #(Finset.univ.filter fun y : {y : Fin m → F // y ∉ ℓ.carrier} ↦ π y = L) =
        Fintype.card {y : {y : Fin m → F // y ∉ ℓ.carrier} // π y = L} from
        (Fintype.card_subtype _).symm,
      Fintype.card_congr eL, Fintype.card_prod]
    have hcardL : Fintype.card L.carrier = q := by
      simpa [Nat.card_eq_fintype_card, L.finrank_eq, pow_one] using
        Module.natCard_eq_pow_finrank (K := F) (V := L.carrier)
    have hcardNz : Fintype.card {v : L.carrier // v ≠ 0} = q - 1 := by
      have hcompl := Fintype.card_subtype_compl (fun v : L.carrier ↦ v = 0)
      have hzero : Fintype.card {v : L.carrier // v = 0} = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun ⟨v, hv⟩ ↦ Subtype.ext hv⟩
      rw [hcompl, hcardL, hzero]
    have hcardDir : Fintype.card ℓ.carrier.direction = q := by
      simpa [Nat.card_eq_fintype_card, ℓ.direction_finrank_eq, pow_one] using
        Module.natCard_eq_pow_finrank (K := F) (V := ℓ.carrier.direction)
    rw [hcardNz, hcardDir, mul_comm]
  have hblow := secondSingularValue_blowup hreg12
    (Nat.mul_pos (by omega) (by omega) : 0 < q * (q - 1)) π hfib
  have hmul_q : q * (q - 1) * d2 = q ^ 3 - q := by
    have : d2 = q + 1 := by dsimp only [d2]; rw [qNum_two]; ring
    have hq_le : q ≤ q ^ 3 := Nat.le_self_pow (by omega) q
    rw [this]
    zify [show 1 ≤ q by omega, hq_le]
    ring
  rw [hmul_q] at hblow
  have htr := isBiregular_congr_right eC hiff hblow.1
  exact ⟨htr.1, by rw [htr.2, hblow.2]; exact hsv12⟩

end InclusionGraphs

end Papers.arxiv_2211_09341
