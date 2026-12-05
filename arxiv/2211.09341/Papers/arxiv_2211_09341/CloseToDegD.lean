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

public import Papers.arxiv_2211_09341.LineSampling

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-Degree Proximity of Cube-Supported Functions (`lm: close to d`)

Formalizes Lemma `lm: close to d` (`main4.tex:480-534`) of `arXiv:2211.09341` unconditionally under
standard Lean axioms: if a function $f : \mathbb{F}_q^n \to \mathbb{F}_q$ is $2\gamma$-close to
$T(C)$ on at least an $\varepsilon / 10$ fraction of cubes $C \in \mathcal{C}_x$ ($n \ge 6$,
$d \ge 1$, $q > (11 d)^9$, $\varepsilon \ge 10^7 d^6 / q$), then $f$ is $4 d \gamma$-close to a
global degree-$\le d$ polynomial $g \in \mathrm{RM}_q(n, d)$.

## Main results

- `Papers.arxiv_2211_09341.close_to_deg_d` (Lemma `lm: close to d`)
-/

public section

namespace Papers.arxiv_2211_09341

open Finset Module

section CloseToDegD

variable {F : Type*} [Field F]

/-- Arithmetic consequence of `(11 * d) ^ 9 < q`: `2357947691 * d ^ 9 < q`. -/
private lemma card_field_gt_two_e9 {d q : ℕ} (hq : (11 * d) ^ 9 < q) :
    2357947691 * d ^ 9 < q := by
  have h11 : (11 * d) ^ 9 = 2357947691 * d ^ 9 := by rw [mul_pow]; norm_num
  omega

/-- Bundled parameter inequalities from `1 ≤ d`, `(11 * d)^9 < q`, and `10^7 d^6 / q ≤ ε`. -/
private lemma close_to_deg_d_params {d q : ℕ} (hd : 1 ≤ d) (hq : (11 * d) ^ 9 < q) {ε : ℝ}
    (hε : 10 ^ 7 * (d : ℝ) ^ 6 / (q : ℝ) ≤ ε) :
    2 * 10 ^ 9 < q ∧ (2 * 10 ^ 9 : ℝ) < (q : ℝ) ∧ (0 : ℝ) < (q : ℝ) ∧
    (1 : ℝ) ≤ (d : ℝ) ∧ 0 < gamma d ∧ 0 < ε ∧ (2357947691 : ℝ) * (d : ℝ) ^ 9 < (q : ℝ) := by
  have hq_big := card_field_gt_two_e9 hq
  have hd_pos : 0 < d := by omega
  have hq_ge : 2 * 10 ^ 9 < q := by
    have : 1 ≤ d ^ 9 := Nat.one_le_pow 9 d hd_pos
    omega
  have hqR : (2 * 10 ^ 9 : ℝ) < (q : ℝ) := by exact_mod_cast hq_ge
  have hqposR : (0 : ℝ) < (q : ℝ) := by linarith
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hγpos : 0 < gamma d := gamma_pos hd
  have hεpos : 0 < ε := lt_of_lt_of_le (by positivity) hε
  have hqbigR : (2357947691 : ℝ) * (d : ℝ) ^ 9 < (q : ℝ) := by
    have hcast : ((2357947691 * d ^ 9 : ℕ) : ℝ) < (q : ℝ) := by exact_mod_cast hq_big
    simpa [Nat.cast_mul, Nat.cast_pow] using hcast
  exact ⟨hq_ge, hqR, hqposR, hdR, hγpos, hεpos, hqbigR⟩

/-- Step 1 of `close_to_deg_d`: `G₁` sampling shows at most a `3 * gamma d` fraction of affine
lines fail to be `3 * gamma d`-close to some degree-`≤ d` polynomial. -/
private lemma close_to_deg_d_good_lines [Fintype F] [DecidableEq F] {n d : ℕ} (hn : 6 ≤ n)
    (hd : 1 ≤ d) (hq : (11 * d) ^ 9 < Fintype.card F) (T : CubesTable F n d) {ε : ℝ}
    (hε : 10 ^ 7 * (d : ℝ) ^ 6 / (Fintype.card F : ℝ) ≤ ε)
    (f : (Fin n → F) → F) (x : Fin n → F) (ℱ : Finset (cubesThrough F x))
    (hℱ_cl : ∀ C ∈ ℱ, cubeRelClose C.1 (T.fn C.1) (fun y ↦ f y.1) (2 * gamma d))
    (hμℱ : ε / 10 ≤ muThrough x ℱ)
    [∀ L : AffSubspace F (Fin n → F) 1, Fintype L.carrier]
    [DecidablePred fun L : AffSubspace F (Fin n → F) 1 ↦
      ¬ ∃ u : L.carrier → F, IsDegLeOnAffSubspace L.carrier d u ∧
        (#(Finset.univ.filter fun y : L.carrier ↦ f y.1 ≠ u y) : ℝ) /
          (Fintype.card F : ℝ) ≤ 3 * gamma d] :
    (#(Finset.univ.filter fun L : AffSubspace F (Fin n → F) 1 ↦
        ¬ ∃ u : L.carrier → F, IsDegLeOnAffSubspace L.carrier d u ∧
          (#(Finset.univ.filter fun y : L.carrier ↦ f y.1 ≠ u y) : ℝ) /
            (Fintype.card F : ℝ) ≤ 3 * gamma d) : ℝ) /
      (Fintype.card (AffSubspace F (Fin n → F) 1) : ℝ) ≤ 3 * gamma d := by
  classical
  set q := Fintype.card F
  obtain ⟨hq_ge, hqR, hqposR, hdR, hγpos, hεpos, hqbigR⟩ := close_to_deg_d_params hd hq hε
  have hℱne : ℱ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 : muThrough x ℱ = 0 := by rw [muThrough_eq, hemp]; simp
    linarith
  have hℱposR : (0 : ℝ) < (ℱ.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hℱne
  have hεq : 10 ^ 7 * (d : ℝ) ^ 6 / (q : ℝ) ≤ ε := hε
  have hμℱ_lb : 10 ^ 6 * (d : ℝ) ^ 6 / (q : ℝ) ≤ muThrough x ℱ := by
    have h10 : 10 ^ 6 * (d : ℝ) ^ 6 / (q : ℝ) = (10 ^ 7 * (d : ℝ) ^ 6 / (q : ℝ)) / 10 := by ring
    linarith
  have hμℱ_pos : 0 < muThrough x ℱ := by linarith
  let Egood : {L : AffSubspace F (Fin n → F) 1 // x ∉ L.carrier} → cubesThrough F x → Prop :=
    fun L C ↦ ∃ h : L.1.carrier ≤ C.1.carrier,
      (#(Finset.univ.filter fun y : L.1.carrier ↦ T.fn C.1 ⟨y.1, h y.2⟩ ≠ f y.1) : ℝ) / (q : ℝ) ≤
        3 * gamma d
  obtain ⟨hreg1, hsv1⟩ := secondSingularValue_G1 (F := F) (m := n) (by omega) x
  have hdA1 : 0 < qNum q (n - 2) := qNum_pos (by omega)
  have hq2_gt1 : 1 < q ^ 2 := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) q)
  have hdB1 : 0 < (q ^ 2 - 1) * qNum q 3 :=
    Nat.mul_pos (Nat.sub_pos_of_lt hq2_gt1) (qNum_pos (by omega))
  have hp1_G1 : 1 - gamma d * ((q : ℝ) ^ 2 / ((q : ℝ) ^ 2 - 1)) ≤
      (∑ C ∈ ℱ, (#(Finset.univ.filter fun L : {L : AffSubspace F (Fin n → F) 1 // x ∉ L.carrier} ↦
          L.1.carrier ≤ C.1.carrier ∧ Egood L C) : ℝ)) /
        ((ℱ.card : ℝ) * (((q ^ 2 - 1) * qNum q 3 : ℕ) : ℝ)) := by
    have hq2ge1 : 1 ≤ q ^ 2 := by omega
    have hq2pos : (0 : ℝ) < (q : ℝ) ^ 2 - 1 := by nlinarith
    have hq3pos : (0 : ℝ) < (qNum q 3 : ℝ) := by
      exact_mod_cast qNum_pos (q := q) (m := 3) (by omega)
    have hden_cast : (((q ^ 2 - 1) * qNum q 3 : ℕ) : ℝ) = ((q : ℝ) ^ 2 - 1) * (qNum q 3 : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub hq2ge1, Nat.cast_pow, Nat.cast_one]
    have hC_good : ∀ C ∈ ℱ,
        (((q ^ 2 - 1) * qNum q 3 : ℕ) : ℝ) - gamma d * ((q : ℝ) ^ 2 * (qNum q 3 : ℝ)) ≤
          (#(Finset.univ.filter fun L : {L : AffSubspace F (Fin n → F) 1 // x ∉ L.carrier} ↦
            L.1.carrier ≤ C.1.carrier ∧ Egood L C) : ℝ) := by
      intro C hC
      have hbad := bad_lines_in_cube_le hd hq T f C.1 (hℱ_cl C hC)
      have htot_C : #(Finset.univ.filter fun L : {L : AffSubspace F (Fin n → F) 1 //
            x ∉ L.carrier} ↦ L.1.carrier ≤ C.1.carrier) = (q ^ 2 - 1) * qNum q 3 :=
        hreg1.right_deg C
      have hsplit : #(Finset.univ.filter fun L : {L : AffSubspace F (Fin n → F) 1 //
            x ∉ L.carrier} ↦ L.1.carrier ≤ C.1.carrier ∧ Egood L C) +
          #(Finset.univ.filter fun L : {L : AffSubspace F (Fin n → F) 1 //
            x ∉ L.carrier} ↦ L.1.carrier ≤ C.1.carrier ∧ ¬ Egood L C) =
          (q ^ 2 - 1) * qNum q 3 := by
        rw [← htot_C]
        have h1 := Finset.card_filter_add_card_filter_not
          (s := Finset.univ.filter fun L : {L : AffSubspace F (Fin n → F) 1 //
            x ∉ L.carrier} ↦ L.1.carrier ≤ C.1.carrier)
          (fun L ↦ Egood L C)
        simpa [Finset.filter_filter] using h1
      have hbad_sub : #(Finset.univ.filter fun L : {L : AffSubspace F (Fin n → F) 1 //
            x ∉ L.carrier} ↦ L.1.carrier ≤ C.1.carrier ∧ ¬ Egood L C) ≤
          #(Finset.univ.filter fun L : AffSubspace F (Fin n → F) 1 ↦
            ∃ h : L.carrier ≤ C.1.carrier,
              3 * gamma d <
                (#(Finset.univ.filter fun y : L.carrier ↦ T.fn C.1 ⟨y.1, h y.2⟩ ≠ f y.1) : ℝ) /
                  (q : ℝ)) := by
        refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h ↦ Subtype.ext h)
        intro L hL
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hL ⊢
        refine ⟨hL.1, ?_⟩
        by_contra hle
        push Not at hle
        exact hL.2 ⟨hL.1, hle⟩
      have hsplitR : (#(Finset.univ.filter fun L : {L : AffSubspace F (Fin n → F) 1 //
            x ∉ L.carrier} ↦ L.1.carrier ≤ C.1.carrier ∧ Egood L C) : ℝ) +
          (#(Finset.univ.filter fun L : {L : AffSubspace F (Fin n → F) 1 //
            x ∉ L.carrier} ↦ L.1.carrier ≤ C.1.carrier ∧ ¬ Egood L C) : ℝ) =
          (((q ^ 2 - 1) * qNum q 3 : ℕ) : ℝ) := by exact_mod_cast hsplit
      have hbad_subR : (#(Finset.univ.filter fun L : {L : AffSubspace F (Fin n → F) 1 //
            x ∉ L.carrier} ↦ L.1.carrier ≤ C.1.carrier ∧ ¬ Egood L C) : ℝ) ≤
          gamma d * ((q : ℝ) ^ 2 * (qNum q 3 : ℝ)) := by
        have h1 : (#(Finset.univ.filter fun L : {L : AffSubspace F (Fin n → F) 1 //
              x ∉ L.carrier} ↦ L.1.carrier ≤ C.1.carrier ∧ ¬ Egood L C) : ℝ) ≤
            (#(Finset.univ.filter fun L : AffSubspace F (Fin n → F) 1 ↦
              ∃ h : L.carrier ≤ C.1.carrier,
                3 * gamma d <
                  (#(Finset.univ.filter fun y : L.carrier ↦ T.fn C.1 ⟨y.1, h y.2⟩ ≠ f y.1) : ℝ) /
                    (q : ℝ)) : ℝ) := by exact_mod_cast hbad_sub
        have hbad' : (#(Finset.univ.filter fun L : AffSubspace F (Fin n → F) 1 ↦
              ∃ h : L.carrier ≤ C.1.carrier,
                3 * gamma d <
                  (#(Finset.univ.filter fun y : L.carrier ↦ T.fn C.1 ⟨y.1, h y.2⟩ ≠ f y.1) : ℝ) /
                    (q : ℝ)) : ℝ) ≤ gamma d * ((q : ℝ) ^ 2 * (qNum q 3 : ℝ)) := by
          simpa [q] using hbad
        exact h1.trans hbad'
      linarith
    rw [le_div_iff₀ (by positivity)]
    calc
      (1 - gamma d * ((q : ℝ) ^ 2 / ((q : ℝ) ^ 2 - 1))) *
          ((ℱ.card : ℝ) * (((q ^ 2 - 1) * qNum q 3 : ℕ) : ℝ))
          = (ℱ.card : ℝ) * ((((q ^ 2 - 1) * qNum q 3 : ℕ) : ℝ) -
              gamma d * ((q : ℝ) ^ 2 * (qNum q 3 : ℝ))) := by
            rw [hden_cast]; field_simp
      _ = ∑ _C ∈ ℱ, ((((q ^ 2 - 1) * qNum q 3 : ℕ) : ℝ) -
              gamma d * ((q : ℝ) ^ 2 * (qNum q 3 : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ C ∈ ℱ, (#(Finset.univ.filter fun L : {L : AffSubspace F (Fin n → F) 1 //
            x ∉ L.carrier} ↦ L.1.carrier ≤ C.1.carrier ∧ Egood L C) : ℝ) :=
            Finset.sum_le_sum hC_good
  have hsamp1 := bipartite_edge_sampling hreg1 hdA1 hdB1 ℱ hℱne Egood
  have hlam1_le : (1 / Real.sqrt (q : ℝ)) / Real.sqrt (muThrough x ℱ) ≤ gamma d := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hμℱ_pos)]
    have h1 : (1 / Real.sqrt (q : ℝ)) ^ 2 ≤ (gamma d * Real.sqrt (muThrough x ℱ)) ^ 2 := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (le_of_lt hqposR),
        Real.sq_sqrt (le_of_lt hμℱ_pos), gamma_eq]
      have hmul : (1 / (1000 * (d : ℝ) ^ 3)) ^ 2 * (10 ^ 6 * (d : ℝ) ^ 6 / (q : ℝ)) =
        1 / (q : ℝ) := by
        field_simp; ring
      calc
        1 / (q : ℝ) = (1 / (1000 * (d : ℝ) ^ 3)) ^ 2 * (10 ^ 6 * (d : ℝ) ^ 6 / (q : ℝ)) := hmul.symm
        _ ≤ (1 / (1000 * (d : ℝ) ^ 3)) ^ 2 * muThrough x ℱ :=
              mul_le_mul_of_nonneg_left hμℱ_lb (by positivity)
    nlinarith [mul_nonneg (le_of_lt hγpos) (Real.sqrt_nonneg (muThrough x ℱ)),
      div_nonneg zero_le_one (Real.sqrt_nonneg (q : ℝ))]
  have hμℱ_cast : (ℱ.card : ℝ) / (Fintype.card (cubesThrough F x) : ℝ) = muThrough x ℱ :=
    (muThrough_eq x ℱ).symm
  have hp2_G1 : 1 - gamma d * ((q : ℝ) ^ 2 / ((q : ℝ) ^ 2 - 1)) - gamma d ≤
      (∑ L : {L : AffSubspace F (Fin n → F) 1 // x ∉ L.carrier},
        if #(ℱ.filter fun C ↦ L.1.carrier ≤ C.1.carrier) = 0 then (0 : ℝ)
        else (#(ℱ.filter fun C ↦ L.1.carrier ≤ C.1.carrier ∧ Egood L C) : ℝ) /
          (#(ℱ.filter fun C ↦ L.1.carrier ≤ C.1.carrier) : ℝ)) /
        (Fintype.card {L : AffSubspace F (Fin n → F) 1 // x ∉ L.carrier} : ℝ) := by
    have h1 := (le_abs_self _).trans hsamp1
    rw [hμℱ_cast] at h1
    have h2 : secondSingularValue (fun (L : {L : AffSubspace F (Fin n → F) 1 // x ∉ L.carrier})
          (C : cubesThrough F x) ↦ L.1.carrier ≤ C.1.carrier) (qNum q (n - 2)) /
          Real.sqrt (muThrough x ℱ) ≤ gamma d :=
      le_trans (div_le_div_of_nonneg_right (le_of_lt hsv1) (Real.sqrt_nonneg _)) hlam1_le
    linarith
  let GoodPred : AffSubspace F (Fin n → F) 1 → Prop := fun L ↦
    ∃ u : L.carrier → F, IsDegLeOnAffSubspace L.carrier d u ∧
      (#(Finset.univ.filter fun y : L.carrier ↦ f y.1 ≠ u y) : ℝ) / (q : ℝ) ≤ 3 * gamma d
  set NL := Fintype.card (AffSubspace F (Fin n → F) 1)
  set NL0 := Fintype.card {L : AffSubspace F (Fin n → F) 1 // x ∉ L.carrier}
  set NLx := Fintype.card (linesThrough F x)
  have hNL_eq : NL = q ^ (n - 1) * qNum q n := by
    dsimp only [NL]; rw [card_affSubspace, card_linSubspace_one, Module.finrank_fin_fun]
  have hNLx_eq : NLx = qNum q n := by
    dsimp only [NLx]; rw [Fintype.card_congr (affThroughEquivLin x 1), card_linSubspace_one,
      Module.finrank_fin_fun]
  have hNL0_add : NL0 + NLx = NL := by
    have hc := Fintype.card_subtype_compl (fun L : AffSubspace F (Fin n → F) 1 ↦ x ∈ L.carrier)
    change NL0 = NL - NLx at hc
    have hle : NLx ≤ NL := by
      rw [hNLx_eq, hNL_eq]; exact Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
    omega
  have hNL_posR : (0 : ℝ) < (NL : ℝ) := by
    rw [hNL_eq]; exact_mod_cast Nat.mul_pos (pow_pos (by omega) _) (qNum_pos (by omega))
  have hNL_ne : (NL : ℝ) ≠ 0 := ne_of_gt hNL_posR
  have hNL0_posR : (0 : ℝ) < (NL0 : ℝ) := by
    have hq1 : 2 ≤ q ^ (n - 1) := by
      calc 2 ≤ q ^ 1 := by rw [pow_one]; omega
        _ ≤ q ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpos : 0 < qNum q n := qNum_pos (by omega)
    have : NLx < NL := by rw [hNLx_eq, hNL_eq]; nlinarith
    exact_mod_cast (by omega : 0 < NL0)
  have hsum_le_good : (∑ L : {L : AffSubspace F (Fin n → F) 1 // x ∉ L.carrier},
        if #(ℱ.filter fun C ↦ L.1.carrier ≤ C.1.carrier) = 0 then (0 : ℝ)
        else (#(ℱ.filter fun C ↦ L.1.carrier ≤ C.1.carrier ∧ Egood L C) : ℝ) /
          (#(ℱ.filter fun C ↦ L.1.carrier ≤ C.1.carrier) : ℝ)) ≤
      (#(Finset.univ.filter fun L : AffSubspace F (Fin n → F) 1 ↦ GoodPred L) : ℝ) := by
    calc
      _ ≤ ∑ L : {L : AffSubspace F (Fin n → F) 1 // x ∉ L.carrier},
            if GoodPred L.1 then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun L _ ↦ ?_
            by_cases hG : GoodPred L.1
            · simp only [hG, ↓reduceIte]
              split_ifs with h0
              · exact zero_le_one
              · have hpos : (0 : ℝ) < (#(ℱ.filter fun C ↦ L.1.carrier ≤ C.1.carrier) : ℝ) := by
                  exact_mod_cast Nat.pos_of_ne_zero h0
                rw [div_le_one hpos]
                exact_mod_cast Finset.card_le_card fun C hC ↦ by
                  simp only [Finset.mem_filter] at hC ⊢; exact ⟨hC.1, hC.2.1⟩
            · simp only [hG, ↓reduceIte]
              split_ifs with h0
              · exact le_rfl
              · have hemp : (ℱ.filter fun C ↦ L.1.carrier ≤ C.1.carrier ∧ Egood L C) = ∅ := by
                  rw [Finset.eq_empty_iff_forall_notMem]
                  intro C hC
                  obtain ⟨_, _, hLC, hcl⟩ := Finset.mem_filter.mp hC
                  apply hG
                  refine ⟨fun y ↦ T.fn C.1 ⟨y.1, hLC y.2⟩, (T.isDegLe C.1).mono_subspace hLC, ?_⟩
                  have hsym : (Finset.univ.filter fun y : L.1.carrier ↦
                        f y.1 ≠ T.fn C.1 ⟨y.1, hLC y.2⟩) =
                      Finset.univ.filter fun y : L.1.carrier ↦
                        T.fn C.1 ⟨y.1, hLC y.2⟩ ≠ f y.1 := by ext y; simp [ne_comm]
                  rw [hsym]; exact hcl
                rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
      _ = (#(Finset.univ.filter fun L : {L : AffSubspace F (Fin n → F) 1 // x ∉ L.carrier} ↦
            GoodPred L.1) : ℝ) := by rw [Finset.sum_boole]
      _ ≤ (#(Finset.univ.filter fun L : AffSubspace F (Fin n → F) 1 ↦ GoodPred L) : ℝ) := by
            exact_mod_cast Finset.card_le_card_of_injOn Subtype.val
              (fun L hL ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hL).2⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h)
  have hgood_frac : (NL0 : ℝ) / (NL : ℝ) *
        (1 - gamma d * ((q : ℝ) ^ 2 / ((q : ℝ) ^ 2 - 1)) - gamma d) ≤
      (#(Finset.univ.filter fun L : AffSubspace F (Fin n →
        F) 1 ↦ GoodPred L) : ℝ) / (NL : ℝ) := by
    have hp2' := (le_div_iff₀ hNL0_posR).mp hp2_G1
    have h1 : (1 - gamma d * ((q : ℝ) ^ 2 / ((q : ℝ) ^ 2 - 1)) - gamma d) * (NL0 : ℝ) ≤
        (#(Finset.univ.filter fun L : AffSubspace F (Fin n → F) 1 ↦ GoodPred L) : ℝ) :=
      hp2'.trans hsum_le_good
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hNL_posR]
    linarith
  have hNLx_div : (NLx : ℝ) / (NL : ℝ) = 1 / (q : ℝ) ^ (n - 1) := by
    rw [hNLx_eq, hNL_eq]; push_cast
    have hqn_pos : (0 : ℝ) < (qNum q n : ℝ) := by
      exact_mod_cast qNum_pos (q := q) (m := n) (by omega)
    field_simp
  have hNL0_div : (NL0 : ℝ) / (NL : ℝ) = 1 - 1 / (q : ℝ) ^ (n - 1) := by
    have haddR : (NL0 : ℝ) + (NLx : ℝ) = (NL : ℝ) := by exact_mod_cast hNL0_add
    rw [← hNLx_div]; field_simp [hNL_ne]; linarith
  have hcomp_L : (#(Finset.univ.filter fun L : AffSubspace F (Fin n → F) 1 ↦ ¬ GoodPred L) : ℝ) /
        (NL : ℝ) =
      1 - (#(Finset.univ.filter fun L : AffSubspace F (Fin n → F) 1 ↦ GoodPred L) : ℝ) /
        (NL : ℝ) := by
    have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) GoodPred
    rw [Finset.card_univ] at hc
    have hcR : (#(Finset.univ.filter GoodPred) : ℝ) +
        (#(Finset.univ.filter fun L ↦ ¬ GoodPred L) : ℝ) = (NL : ℝ) := by exact_mod_cast hc
    field_simp [hNL_ne]; linarith
  suffices h : (#(Finset.univ.filter fun L : AffSubspace F (Fin n → F) 1 ↦ ¬ GoodPred L) : ℝ) /
      (NL : ℝ) ≤ 3 * gamma d by
    dsimp only [GoodPred] at h
    convert h
  rw [hcomp_L]
  have hq2_ratio : (q : ℝ) ^ 2 / ((q : ℝ) ^ 2 - 1) ≤ 3 / 2 := by
    rw [div_le_div_iff₀ (by nlinarith only [hqR]) (by norm_num)]; nlinarith only [hqR]
  have hinv_qn : 1 / (q : ℝ) ^ (n - 1) ≤ gamma d / 2 := by
    rw [gamma_eq, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (q : ℝ) ^ 1 ≤ (q : ℝ) ^ (n - 1) :=
      pow_le_pow_right₀ (by linarith only [hqR]) (by omega)
    rw [pow_one] at h1
    have hd3_le : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 9 := pow_le_pow_right₀ hdR (by omega)
    nlinarith only [hqbigR, h1, hd3_le, hdR]
  rw [hNL0_div] at hgood_frac
  have hγ_le : gamma d ≤ 1 / 1000 := by
    rw [gamma_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ (d : ℝ) ^ 3 := one_le_pow₀ hdR
    linarith only [this]
  have hstep1 : 1 - 5 / 2 * gamma d ≤
      1 - gamma d * ((q : ℝ) ^ 2 / ((q : ℝ) ^ 2 - 1)) - gamma d := by
    nlinarith only [hq2_ratio, hγpos]
  have hstep2 : (1 - 1 / (q : ℝ) ^ (n - 1)) * (1 - 5 / 2 * gamma d) ≤
      (1 - 1 / (q : ℝ) ^ (n - 1)) *
        (1 - gamma d * ((q : ℝ) ^ 2 / ((q : ℝ) ^ 2 - 1)) - gamma d) :=
    mul_le_mul_of_nonneg_left hstep1 (by linarith only [hinv_qn, hγ_le])
  have hstep3 : 1 - 3 * gamma d ≤ (1 - 1 / (q : ℝ) ^ (n - 1)) * (1 - 5 / 2 * gamma d) := by
    nlinarith only [hinv_qn, hγpos, hγ_le]
  linarith only [hgood_frac, hstep2, hstep3]

/-- Step 3a of `close_to_deg_d`: first `G₃` sampling + Schwartz–Zippel yields a subfamily `ℱ' ⊆ ℱ`
of measure `≥ ε / 20` on which `T.fn C` agrees identically with `g`. -/
private lemma close_to_deg_d_boost_cubes [Fintype F] [DecidableEq F] {n d : ℕ} (hn : 6 ≤ n)
    (hd : 1 ≤ d) (hq : (11 * d) ^ 9 < Fintype.card F) (T : CubesTable F n d) {ε : ℝ}
    (hε : 10 ^ 7 * (d : ℝ) ^ 6 / (Fintype.card F : ℝ) ≤ ε)
    (f g : (Fin n → F) → F) (hg_rm : g ∈ Cslib.Code.reedMuller F n d) (x : Fin n → F)
    (ℱ : Finset (cubesThrough F x))
    (hℱ_cl : ∀ C ∈ ℱ, cubeRelClose C.1 (T.fn C.1) (fun y ↦ f y.1) (2 * gamma d))
    (hμℱ : ε / 10 ≤ muThrough x ℱ)
    (hdist24 :
      (#(Finset.univ.filter fun z : Fin n → F ↦ f z ≠ g z) : ℝ) /
        (Fintype.card (Fin n → F) : ℝ) ≤ 24 * (d : ℝ) * gamma d) :
    ∃ ℱ' : Finset (cubesThrough F x), ℱ' ⊆ ℱ ∧ ε / 20 ≤ muThrough x ℱ' ∧
      ∀ C ∈ ℱ', ∀ y : C.1.carrier, T.fn C.1 y = g y.1 := by
  classical
  set q := Fintype.card F
  obtain ⟨hq_ge, hqR, hqposR, hdR, hγpos, hεpos, hqbigR⟩ := close_to_deg_d_params hd hq hε
  have hℱne : ℱ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 : muThrough x ℱ = 0 := by rw [muThrough_eq, hemp]; simp
    linarith
  have hℱposR : (0 : ℝ) < (ℱ.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hℱne
  have hμℱ_lb : 10 ^ 6 * (d : ℝ) ^ 6 / (q : ℝ) ≤ muThrough x ℱ := by
    have h10 : 10 ^ 6 * (d : ℝ) ^ 6 / (q : ℝ) = (10 ^ 7 * (d : ℝ) ^ 6 / (q : ℝ)) / 10 := by ring
    linarith
  have hμℱ_pos : 0 < muThrough x ℱ := by linarith
  have hμℱ_cast : (ℱ.card : ℝ) / (Fintype.card (cubesThrough F x) : ℝ) = muThrough x ℱ :=
    (muThrough_eq x ℱ).symm
  obtain ⟨hreg3, hsv3⟩ := secondSingularValue_G3 (F := F) (m := n) (by omega) x
  have hdA3 : 0 < Fintype.card (LinSubspace F (Fin (n - 1) → F) 2) :=
    card_linSubspace_pos (by rw [Module.finrank_fin_fun]; omega)
  have hq3_gt1 : 1 < q ^ 3 := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) q)
  have hdB3 : 0 < q ^ 3 - 1 := Nat.sub_pos_of_lt hq3_gt1
  have hqn_card : Fintype.card (Fin n → F) = q ^ n := by rw [Fintype.card_fun, Fintype.card_fin]
  have hcard_punc : Fintype.card {y : Fin n → F // y ≠ x} = q ^ n - 1 := by
    have hc := Fintype.card_subtype_compl (fun y : Fin n → F ↦ y = x)
    have h1 : Fintype.card {y : Fin n → F // y = x} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨x, rfl⟩, fun ⟨_, hy⟩ ↦ Subtype.ext hy⟩
    rw [hc, hqn_card, h1]
  have hqn_ge : 2 * 10 ^ 9 < q ^ n := lt_of_lt_of_le hq_ge (Nat.le_self_pow (by omega) q)
  have hqn_posR : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  have hAerr_le : (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦ f y.1 ≠ g y.1) : ℝ) /
      (Fintype.card {y : Fin n → F // y ≠ x} : ℝ) ≤ 48 * (d : ℝ) * gamma d := by
    have hsub : #(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦ f y.1 ≠ g y.1) ≤
        #(Finset.univ.filter fun z : Fin n → F ↦ f z ≠ g z) :=
      Finset.card_le_card_of_injOn Subtype.val
        (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
    have hdist24' : (#(Finset.univ.filter fun z : Fin n → F ↦ f z ≠ g z) : ℝ) / (q : ℝ) ^ n ≤
        24 * (d : ℝ) * gamma d := by
      have hcast : (Fintype.card (Fin n → F) : ℝ) = (q : ℝ) ^ n := by rw [hqn_card]; push_cast; rfl
      rw [← hcast]; convert hdist24 using 2
    have hden_ratio : (q : ℝ) ^ n ≤ 2 * (Fintype.card {y : Fin n → F // y ≠ x} : ℝ) := by
      rw [hcard_punc, Nat.cast_sub (by omega : 1 ≤ q ^ n), Nat.cast_pow, Nat.cast_one]
      have : (2 : ℝ) ≤ (q : ℝ) ^ n := by exact_mod_cast (by omega : 2 ≤ q ^ n)
      linarith
    have hnum_le : (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦ f y.1 ≠ g y.1) : ℝ) ≤
        24 * (d : ℝ) * gamma d * (q : ℝ) ^ n := by
      have hsubR : (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦ f y.1 ≠ g y.1) : ℝ) ≤
          (#(Finset.univ.filter fun z : Fin n → F ↦ f z ≠ g z) : ℝ) := by exact_mod_cast hsub
      exact hsubR.trans ((div_le_iff₀ hqn_posR).mp hdist24')
    have hpunc_pos : (0 : ℝ) < (Fintype.card {y : Fin n → F // y ≠ x} : ℝ) := by
      rw [hcard_punc]; exact_mod_cast (by omega : 0 < q ^ n - 1)
    rw [div_le_iff₀ hpunc_pos]
    calc
      (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦ f y.1 ≠ g y.1) : ℝ)
          ≤ 24 * (d : ℝ) * gamma d * (q : ℝ) ^ n := hnum_le
      _ ≤ 24 * (d : ℝ) * gamma d * (2 * (Fintype.card {y : Fin n → F // y ≠ x} : ℝ)) :=
            mul_le_mul_of_nonneg_left hden_ratio (by positivity)
      _ = 48 * (d : ℝ) * gamma d * (Fintype.card {y : Fin n → F // y ≠ x} : ℝ) := by ring
  have hsamp3_1 := bipartite_edge_sampling hreg3 hdA3 hdB3 ℱ hℱne
    (fun (y : {y : Fin n → F // y ≠ x}) (_ : cubesThrough F x) ↦ f y.1 ≠ g y.1)
  have hlam3_1 : (1 / (q : ℝ)) / Real.sqrt (muThrough x ℱ) ≤ gamma d := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hμℱ_pos)]
    have h1 : (1 / (q : ℝ)) ^ 2 ≤ (gamma d * Real.sqrt (muThrough x ℱ)) ^ 2 := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (le_of_lt hμℱ_pos), gamma_eq]
      have hmul : (1 / (1000 * (d : ℝ) ^ 3)) ^ 2 * (10 ^ 6 * (d : ℝ) ^ 6 / (q : ℝ)) =
          1 / (q : ℝ) := by field_simp; ring
      have hqle : 1 / (q : ℝ) ^ 2 ≤ 1 / (q : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hqposR]; nlinarith
      calc
        1 / (q : ℝ) ^ 2 ≤ 1 / (q : ℝ) := hqle
        _ = (1 / (1000 * (d : ℝ) ^ 3)) ^ 2 * (10 ^ 6 * (d : ℝ) ^ 6 / (q : ℝ)) := hmul.symm
        _ ≤ (1 / (1000 * (d : ℝ) ^ 3)) ^ 2 * muThrough x ℱ :=
              mul_le_mul_of_nonneg_left hμℱ_lb (by positivity)
    nlinarith [mul_nonneg (le_of_lt hγpos) (Real.sqrt_nonneg (muThrough x ℱ)),
      div_nonneg zero_le_one (le_of_lt hqposR)]
  have hp1_3_1 : (∑ C ∈ ℱ, (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦
        y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) : ℝ)) /
      ((ℱ.card : ℝ) * ((q ^ 3 - 1 : ℕ) : ℝ)) ≤ 49 * (d : ℝ) * gamma d := by
    have habs := (le_abs_self _).trans hsamp3_1
    rw [hμℱ_cast] at habs
    have hp2_le : (∑ y : {y : Fin n → F // y ≠ x},
          if #(ℱ.filter fun C ↦ y.1 ∈ C.1.carrier) = 0 then (0 : ℝ)
          else (#(ℱ.filter fun C ↦ y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) : ℝ) /
            (#(ℱ.filter fun C ↦ y.1 ∈ C.1.carrier) : ℝ)) /
        (Fintype.card {y : Fin n → F // y ≠ x} : ℝ) ≤ 48 * (d : ℝ) * gamma d := by
      refine le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) hAerr_le
      calc
        _ ≤ ∑ y : {y : Fin n → F // y ≠ x}, if f y.1 ≠ g y.1 then (1 : ℝ) else 0 := by
              refine Finset.sum_le_sum fun y _ ↦ ?_
              by_cases hy : f y.1 ≠ g y.1
              · simp only [eq_true hy, ↓reduceIte]
                split_ifs with h0
                · exact zero_le_one
                · have hpos : (0 : ℝ) < (#(ℱ.filter fun C ↦ y.1 ∈ C.1.carrier) : ℝ) := by
                    exact_mod_cast Nat.pos_of_ne_zero h0
                  rw [div_le_one hpos]
                  exact_mod_cast Finset.card_le_card fun C hC ↦ by
                    simp only [Finset.mem_filter] at hC ⊢; exact ⟨hC.1, hC.2.1⟩
              · simp only [eq_false hy, ↓reduceIte]
                split_ifs
                · exact le_rfl
                · simp
        _ = _ := by rw [Finset.sum_boole]
    have hlam_le : secondSingularValue (fun (y : {y : Fin n → F // y ≠ x}) (C : cubesThrough F x) ↦
          y.1 ∈ C.1.carrier) (Fintype.card (LinSubspace F (Fin (n - 1) → F) 2)) /
          Real.sqrt (muThrough x ℱ) ≤ gamma d :=
      le_trans (div_le_div_of_nonneg_right (le_of_lt hsv3) (Real.sqrt_nonneg _)) hlam3_1
    have hγ_le_dγ : gamma d ≤ (d : ℝ) * gamma d := by nlinarith
    linarith
  let ℱ' : Finset (cubesThrough F x) := ℱ.filter fun C ↦
    (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦
      y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) : ℝ) / ((q ^ 3 - 1 : ℕ) : ℝ) ≤ 98 * (d : ℝ) * gamma d
  have hℱ'_card : (ℱ.card : ℝ) / 2 ≤ (ℱ'.card : ℝ) := by
    set ℱbad := ℱ.filter fun C ↦
      98 * (d : ℝ) * gamma d <
        (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦
          y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) : ℝ) / ((q ^ 3 - 1 : ℕ) : ℝ)
    have hpart : ℱ'.card + ℱbad.card = ℱ.card := by
      have h := Finset.card_filter_add_card_filter_not (s := ℱ) (fun C ↦
        (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦
          y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) : ℝ) / ((q ^ 3 - 1 : ℕ) : ℝ) ≤ 98 * (d : ℝ) * gamma d)
      simpa only [not_le, ℱ', ℱbad] using h
    have hmarkov : (ℱbad.card : ℝ) * (98 * (d : ℝ) * gamma d) ≤
      (ℱ.card : ℝ) * (49 * (d : ℝ) * gamma d) := by
      have hq3pos : (0 : ℝ) < ((q ^ 3 - 1 : ℕ) : ℝ) := by exact_mod_cast hdB3
      calc
        (ℱbad.card : ℝ) * (98 * (d : ℝ) * gamma d)
            = ∑ _C ∈ ℱbad, 98 * (d : ℝ) * gamma d := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ C ∈ ℱbad, (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦
              y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) : ℝ) / ((q ^ 3 - 1 : ℕ) : ℝ) :=
              Finset.sum_le_sum fun C hC ↦ le_of_lt (Finset.mem_filter.mp hC).2
        _ ≤ ∑ C ∈ ℱ, (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦
              y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) : ℝ) / ((q ^ 3 - 1 : ℕ) : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ ℱ) fun _ _ _ ↦ by
                positivity
        _ = (∑ C ∈ ℱ, (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦
              y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) : ℝ)) / ((q ^ 3 - 1 : ℕ) : ℝ) :=
              (Finset.sum_div _ _ _).symm
        _ ≤ (ℱ.card : ℝ) * (49 * (d : ℝ) * gamma d) := by
              have h1 := (div_le_iff₀ (mul_pos hℱposR hq3pos)).mp hp1_3_1
              rw [div_le_iff₀ hq3pos]; linarith
    have hpos_dγ : 0 < (d : ℝ) * gamma d := by positivity
    have hbad_le : (ℱbad.card : ℝ) ≤ (ℱ.card : ℝ) / 2 := by nlinarith
    have hpartR : (ℱ'.card : ℝ) + (ℱbad.card : ℝ) = (ℱ.card : ℝ) := by exact_mod_cast hpart
    linarith
  have hμℱ'_lb : ε / 20 ≤ muThrough x ℱ' := by
    rw [muThrough_eq]
    have hNCpos : (0 : ℝ) < (Fintype.card (cubesThrough F x) : ℝ) := by
      rw [Fintype.card_congr (affThroughEquivLin x 3)]
      exact_mod_cast card_linSubspace_pos (F := F) (V := Fin n → F) (k := 3)
        (by rw [Module.finrank_fin_fun]; omega)
    calc
      ε / 20 = (ε / 10) / 2 := by ring
      _ ≤ muThrough x ℱ / 2 := by linarith
      _ = ((ℱ.card : ℝ) / 2) / (Fintype.card (cubesThrough F x) : ℝ) := by rw [← hμℱ_cast]; ring
      _ ≤ (ℱ'.card : ℝ) / (Fintype.card (cubesThrough F x) : ℝ) :=
            div_le_div_of_nonneg_right hℱ'_card (le_of_lt hNCpos)
  refine ⟨ℱ', Finset.filter_subset _ ℱ, hμℱ'_lb, ?_⟩
  intro C hC
  have hCℱ : C ∈ ℱ := (Finset.mem_filter.mp hC).1
  have hCcl := (cubeRelClose_iff C.1 (T.fn C.1) (fun y ↦ f y.1) (2 * gamma d)).mp (hℱ_cl C hCℱ)
  have hCfg := (Finset.mem_filter.mp hC).2
  have hcardC : Fintype.card C.1.carrier = q ^ 3 := by
    simpa [Nat.card_eq_fintype_card] using natCard_affSubspace_points C.1
  by_contra hne_fun
  have hne : T.fn C.1 ≠ (fun y : C.1.carrier ↦ g y.1) := fun h ↦ hne_fun (congrFun h)
  have hsz := schwartz_zippel_affSubspace_frac C.1 (T.isDegLe C.1)
    (IsDegLeOnAffSubspace.of_reedMuller hg_rm C.1.carrier) hne
  have hdis_le : #(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ g y.1) ≤
      #(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ f y.1) +
      #(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦
        y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) + 1 := by
    let S1 := Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ f y.1
    let S2 := Finset.univ.filter fun y : C.1.carrier ↦ y.1 ≠ x ∧ f y.1 ≠ g y.1
    let S3 : Finset C.1.carrier := {⟨x, C.2⟩}
    have hsub : (Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ g y.1) ⊆ S1 ∪ S2 ∪ S3 := by
      intro y hy
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, S1, S2, S3] at hy ⊢
      by_cases h1 : T.fn C.1 y ≠ f y.1
      · exact Or.inl (Or.inl h1)
      · push Not at h1
        by_cases h2 : y.1 = x
        · exact Or.inr (Subtype.ext h2)
        · exact Or.inl (Or.inr ⟨h2, fun hfg ↦ hy (h1.trans hfg)⟩)
    have hS2_eq : S2.card = #(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦
        y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) := by
      refine Finset.card_bij (fun y hy ↦ ⟨y.1, (Finset.mem_filter.mp hy).2.1⟩)
        (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2, (Finset.mem_filter.mp hy).2.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z : {y : Fin n → F // y ≠ x} ↦ z.1) h))
        (fun y hy ↦ ⟨⟨y.1, (Finset.mem_filter.mp hy).2.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2, (Finset.mem_filter.mp hy).2.2⟩, rfl⟩)
    calc
      #(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ g y.1)
          ≤ (S1 ∪ S2 ∪ S3).card := Finset.card_le_card hsub
      _ ≤ (S1 ∪ S2).card + S3.card := Finset.card_union_le _ _
      _ ≤ S1.card + S2.card + 1 := by
            have := Finset.card_union_le S1 S2
            simp only [S3, Finset.card_singleton]; omega
      _ = _ := by rw [hS2_eq]
  have htotC := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset C.1.carrier))
    (fun y ↦ T.fn C.1 y = g y.1)
  rw [Finset.card_univ] at htotC
  have hCpos : (0 : ℝ) < (Fintype.card C.1.carrier : ℝ) := by rw [hcardC]; positivity
  have hdis_frac : (#(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ g y.1) : ℝ) /
      (Fintype.card C.1.carrier : ℝ) ≤
        2 * gamma d + 98 * (d : ℝ) * gamma d + 1 / (q : ℝ) ^ 3 := by
    have hcast : (Fintype.card C.1.carrier : ℝ) = (q : ℝ) ^ 3 := by rw [hcardC]; push_cast; rfl
    have h1 : (#(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ f y.1) : ℝ) /
        (Fintype.card C.1.carrier : ℝ) ≤ 2 * gamma d := by convert hCcl using 2
    have h2 : (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦
          y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) : ℝ) / (Fintype.card C.1.carrier : ℝ) ≤
        98 * (d : ℝ) * gamma d := by
      have hq3le : ((q ^ 3 - 1 : ℕ) : ℝ) ≤ (Fintype.card C.1.carrier : ℝ) := by
        rw [hcardC]; exact_mod_cast Nat.sub_le (q ^ 3) 1
      exact le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
        (by exact_mod_cast hdB3) hq3le) hCfg
    have hdisR : (#(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ g y.1) : ℝ) ≤
        (#(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ f y.1) : ℝ) +
        (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦
          y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) : ℝ) + 1 := by exact_mod_cast hdis_le
    calc
      (#(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ g y.1) : ℝ) /
          (Fintype.card C.1.carrier : ℝ)
          ≤ ((#(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ f y.1) : ℝ) +
              (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦
                y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) : ℝ) + 1) /
              (Fintype.card C.1.carrier : ℝ) := div_le_div_of_nonneg_right hdisR (le_of_lt hCpos)
      _ = (#(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ f y.1) : ℝ) /
            (Fintype.card C.1.carrier : ℝ) +
          (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦
            y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) : ℝ) / (Fintype.card C.1.carrier : ℝ) +
          1 / (q : ℝ) ^ 3 := by rw [add_div, add_div, hcast]
      _ ≤ 2 * gamma d + 98 * (d : ℝ) * gamma d + 1 / (q : ℝ) ^ 3 := by linarith
  have hsum1 : (#(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y = g y.1) : ℝ) /
        (Fintype.card C.1.carrier : ℝ) +
      (#(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ g y.1) : ℝ) /
        (Fintype.card C.1.carrier : ℝ) = 1 := by
    have htotR : (#(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y = g y.1) : ℝ) +
        (#(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ g y.1) : ℝ) =
        (Fintype.card C.1.carrier : ℝ) := by exact_mod_cast htotC
    rw [← add_div, htotR, div_self (ne_of_gt hCpos)]
  have h100 : 2 * gamma d + 98 * (d : ℝ) * gamma d ≤ 1 / 10 := by
    have h1 : 2 * gamma d + 98 * (d : ℝ) * gamma d ≤ 100 * (d : ℝ) * gamma d := by
      nlinarith only [hdR, hγpos]
    have h2 : 100 * (d : ℝ) * gamma d ≤ 1 / 10 := by
      rw [gamma_eq]
      have : 100 * (d : ℝ) * (1 / (1000 * (d : ℝ) ^ 3)) = 1 / (10 * (d : ℝ) ^ 2) := by
        field_simp; ring
      rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hdR
      linarith only [this]
    linarith only [h1, h2]
  have hdq_small : (d : ℝ) / (q : ℝ) ≤ 1 / 10 := by
    rw [div_le_div_iff₀ hqposR (by norm_num)]
    have : (d : ℝ) ≤ (d : ℝ) ^ 9 := le_self_pow₀ hdR (by omega)
    linarith only [hqbigR, this]
  have hq3_small : 1 / (q : ℝ) ^ 3 ≤ 1 / 10 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (q : ℝ) ≤ (q : ℝ) ^ 3 := le_self_pow₀ (by linarith only [hqR]) (by omega)
    linarith only [hqR, this]
  have hsz' : (#(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y = g y.1) : ℝ) /
      (Fintype.card C.1.carrier : ℝ) ≤ (d : ℝ) / (q : ℝ) := by convert hsz using 2
  linarith only [hdis_frac, hsum1, h100, hdq_small, hq3_small, hsz']

/-- Step 3b of `close_to_deg_d`: second `G₃` sampling on `ℱ'` boosts the global distance from
`f` to `g` down to `4 * gamma d`. -/
private lemma close_to_deg_d_boost_points [Fintype F] [DecidableEq F] {n d : ℕ} (hn : 6 ≤ n)
    (hd : 1 ≤ d) (hq : (11 * d) ^ 9 < Fintype.card F) (T : CubesTable F n d) {ε : ℝ}
    (hε : 10 ^ 7 * (d : ℝ) ^ 6 / (Fintype.card F : ℝ) ≤ ε)
    (f g : (Fin n → F) → F) (x : Fin n → F) (ℱ' : Finset (cubesThrough F x))
    (hℱ'_cl : ∀ C ∈ ℱ', cubeRelClose C.1 (T.fn C.1) (fun y ↦ f y.1) (2 * gamma d))
    (hμℱ'_lb : ε / 20 ≤ muThrough x ℱ')
    (hℱ'_eq : ∀ C ∈ ℱ', ∀ y : C.1.carrier, T.fn C.1 y = g y.1) :
    (#(Finset.univ.filter fun z : Fin n → F ↦ f z ≠ g z) : ℝ) /
      (Fintype.card (Fin n → F) : ℝ) ≤ 4 * gamma d := by
  classical
  set q := Fintype.card F
  obtain ⟨hq_ge, hqR, hqposR, hdR, hγpos, hεpos, hqbigR⟩ := close_to_deg_d_params hd hq hε
  have hμℱ'_pos : 0 < muThrough x ℱ' := by linarith
  have hℱ'ne : ℱ'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have h0 : muThrough x ℱ' = 0 := by rw [muThrough_eq, hemp]; simp
    linarith
  have hℱ'posR : (0 : ℝ) < (ℱ'.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hℱ'ne
  obtain ⟨hreg3, hsv3⟩ := secondSingularValue_G3 (F := F) (m := n) (by omega) x
  have hdA3 : 0 < Fintype.card (LinSubspace F (Fin (n - 1) → F) 2) :=
    card_linSubspace_pos (by rw [Module.finrank_fin_fun]; omega)
  have hq3_ge : 2 * 10 ^ 9 < q ^ 3 := lt_of_lt_of_le hq_ge (Nat.le_self_pow (by omega) q)
  have hdB3 : 0 < q ^ 3 - 1 := Nat.sub_pos_of_lt (by omega)
  have hqn_card : Fintype.card (Fin n → F) = q ^ n := by rw [Fintype.card_fun, Fintype.card_fin]
  have hcard_punc : Fintype.card {y : Fin n → F // y ≠ x} = q ^ n - 1 := by
    have hc := Fintype.card_subtype_compl (fun y : Fin n → F ↦ y = x)
    have h1 : Fintype.card {y : Fin n → F // y = x} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨x, rfl⟩, fun ⟨_, hy⟩ ↦ Subtype.ext hy⟩
    rw [hc, hqn_card, h1]
  have hqn_ge : 2 * 10 ^ 9 < q ^ n := lt_of_lt_of_le hq_ge (Nat.le_self_pow (by omega) q)
  have hqn_posR : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  have hsamp3_2a := bipartite_edge_sampling hreg3 hdA3 hdB3 ℱ' hℱ'ne
    (fun (y : {y : Fin n → F // y ≠ x}) (_ : cubesThrough F x) ↦ f y.1 ≠ g y.1)
  have hsamp3_2b := bipartite_edge_sampling hreg3 hdA3 hdB3 ℱ' hℱ'ne
    (fun (_ : {y : Fin n → F // y ≠ x}) (_ : cubesThrough F x) ↦ True)
  have hlam3_2 : (1 / (q : ℝ)) / Real.sqrt (muThrough x ℱ') ≤ gamma d / 4 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hμℱ'_pos)]
    have hsq : (1 / (q : ℝ)) ^ 2 ≤ (gamma d / 4 * Real.sqrt (muThrough x ℱ')) ^ 2 := by
      rw [div_pow, one_pow, mul_pow, div_pow, Real.sq_sqrt (le_of_lt hμℱ'_pos), gamma_eq]
      have hμlb : 10 ^ 7 * (d : ℝ) ^ 6 / (20 * (q : ℝ)) ≤ muThrough x ℱ' := by
        have h20 : 10 ^ 7 * (d : ℝ) ^ 6 / (20 * (q : ℝ)) =
            (10 ^ 7 * (d : ℝ) ^ 6 / (q : ℝ)) / 20 := by ring
        linarith
      have h1 : (1 / (1000 * (d : ℝ) ^ 3)) ^ 2 / 4 ^ 2 * (10 ^ 7 * (d : ℝ) ^ 6 / (20 * (q : ℝ))) =
          1 / (32 * (q : ℝ)) := by field_simp; ring
      have h2 : 1 / (q : ℝ) ^ 2 ≤ 1 / (32 * (q : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      calc
        1 / (q : ℝ) ^ 2 ≤ 1 / (32 * (q : ℝ)) := h2
        _ = (1 / (1000 * (d : ℝ) ^ 3)) ^ 2 / 4 ^ 2 * (10 ^ 7 * (d : ℝ) ^ 6 / (20 * (q : ℝ))) :=
          h1.symm
        _ ≤ (1 / (1000 * (d : ℝ) ^ 3)) ^ 2 / 4 ^ 2 * muThrough x ℱ' :=
              mul_le_mul_of_nonneg_left hμlb (by positivity)
    nlinarith [mul_nonneg (div_nonneg (le_of_lt hγpos) (by norm_num : (0 : ℝ) ≤ 4))
      (Real.sqrt_nonneg (muThrough x ℱ')), div_nonneg zero_le_one (le_of_lt hqposR)]
  have hμℱ'_cast : (ℱ'.card : ℝ) / (Fintype.card (cubesThrough F x) : ℝ) = muThrough x ℱ' :=
    (muThrough_eq x ℱ').symm
  have hlam3_2' : secondSingularValue (fun (y : {y : Fin n → F // y ≠ x}) (C : cubesThrough F x) ↦
        y.1 ∈ C.1.carrier) (Fintype.card (LinSubspace F (Fin (n - 1) → F) 2)) /
      Real.sqrt (muThrough x ℱ') ≤ gamma d / 4 :=
    le_trans (div_le_div_of_nonneg_right (le_of_lt hsv3) (Real.sqrt_nonneg _)) hlam3_2
  have hp1_3_2 : (∑ C ∈ ℱ', (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦
        y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) : ℝ)) /
      ((ℱ'.card : ℝ) * ((q ^ 3 - 1 : ℕ) : ℝ)) ≤ 3 * gamma d := by
    have hq3pos : (0 : ℝ) < ((q ^ 3 - 1 : ℕ) : ℝ) := by exact_mod_cast hdB3
    rw [div_le_iff₀ (mul_pos hℱ'posR hq3pos)]
    calc
      ∑ C ∈ ℱ', (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦
            y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) : ℝ)
          ≤ ∑ _C ∈ ℱ', 3 * gamma d * ((q ^ 3 - 1 : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun C hC ↦ ?_
            have hCcl := (cubeRelClose_iff C.1 (T.fn C.1) (fun y ↦ f y.1) (2 * gamma d)).mp
              (hℱ'_cl C hC)
            have hcardC : Fintype.card C.1.carrier = q ^ 3 := by
              simpa [Nat.card_eq_fintype_card] using natCard_affSubspace_points C.1
            have hinj : #(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦
                  y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) ≤
                #(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ f y.1) := by
              refine Finset.card_le_card_of_injOn
                (fun y ↦ if h : y.1 ∈ C.1.carrier then (⟨y.1, h⟩ : C.1.carrier) else ⟨x, C.2⟩) ?_ ?_
              · intro y hy
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
                simp only [hy.1, ↓reduceDIte]
                rw [hℱ'_eq C hC ⟨y.1, hy.1⟩]
                exact hy.2.symm
              · intro y₁ hy₁ y₂ hy₂ heq
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
                simp only [hy₁.1, hy₂.1, ↓reduceDIte] at heq
                exact Subtype.ext (congrArg (fun z : C.1.carrier ↦ z.1) heq)
            have hle1 : (#(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ f y.1) : ℝ) ≤
                2 * gamma d * (q : ℝ) ^ 3 := by
              have hcast : (Fintype.card C.1.carrier : ℝ) = (q : ℝ) ^ 3 := by
                rw [hcardC]; push_cast; rfl
              have hcl' : (#(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ f y.1) : ℝ) /
                  (q : ℝ) ^ 3 ≤ 2 * gamma d := by rw [← hcast]; convert hCcl using 2
              exact (div_le_iff₀ (by positivity)).mp hcl'
            have hle2 : 2 * (q : ℝ) ^ 3 ≤ 3 * ((q ^ 3 - 1 : ℕ) : ℝ) := by
              rw [Nat.cast_sub (by omega : 1 ≤ q ^ 3), Nat.cast_pow, Nat.cast_one]
              have : (3 : ℝ) ≤ (q : ℝ) ^ 3 := by exact_mod_cast (by omega : 3 ≤ q ^ 3)
              linarith only [this]
            have hinjR : (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦
                  y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) : ℝ) ≤ 2 * gamma d * (q : ℝ) ^ 3 := by
              have h1 : (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦
                    y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) : ℝ) ≤
                  (#(Finset.univ.filter fun y : C.1.carrier ↦ T.fn C.1 y ≠ f y.1) : ℝ) := by
                exact_mod_cast hinj
              exact h1.trans hle1
            nlinarith only [hinjR, hle2, hγpos]
      _ = 3 * gamma d * ((ℱ'.card : ℝ) * ((q ^ 3 - 1 : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hp2_3_2a : (∑ y : {y : Fin n → F // y ≠ x},
        if #(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier) = 0 then (0 : ℝ)
        else (#(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) : ℝ) /
          (#(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier) : ℝ)) /
      (Fintype.card {y : Fin n → F // y ≠ x} : ℝ) ≤ 3 * gamma d + gamma d / 4 := by
    have habs := (neg_le_abs _).trans hsamp3_2a
    rw [hμℱ'_cast] at habs
    linarith
  have hp1_3_2b : (∑ C ∈ ℱ', (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦
        y.1 ∈ C.1.carrier ∧ True) : ℝ)) / ((ℱ'.card : ℝ) * ((q ^ 3 - 1 : ℕ) : ℝ)) = 1 := by
    have hdeg : ∀ C ∈ ℱ', #(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦
        y.1 ∈ C.1.carrier ∧ True) = q ^ 3 - 1 := fun C _ ↦ by
      simpa only [and_true] using hreg3.right_deg C
    rw [Finset.sum_congr rfl fun C hC ↦ by rw [hdeg C hC], Finset.sum_const, nsmul_eq_mul,
      div_self (mul_ne_zero (ne_of_gt hℱ'posR) (by exact_mod_cast Nat.ne_of_gt hdB3))]
  have hp2_3_2b : 1 - gamma d / 4 ≤
      (∑ y : {y : Fin n → F // y ≠ x},
        if #(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier) = 0 then (0 : ℝ)
        else (#(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier ∧ True) : ℝ) /
          (#(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier) : ℝ)) /
      (Fintype.card {y : Fin n → F // y ≠ x} : ℝ) := by
    have habs := (le_abs_self _).trans hsamp3_2b
    rw [hp1_3_2b, hμℱ'_cast] at habs
    linarith
  have hpointwise : (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦ f y.1 ≠ g y.1) : ℝ) /
      (Fintype.card {y : Fin n → F // y ≠ x} : ℝ) ≤ 3 * gamma d + gamma d / 2 := by
    have hpt_le : ∀ y : {y : Fin n → F // y ≠ x},
        (if f y.1 ≠ g y.1 then (1 : ℝ) else 0) ≤
        (if #(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier) = 0 then (0 : ℝ)
          else (#(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) : ℝ) /
            (#(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier) : ℝ)) +
        (1 - if #(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier) = 0 then (0 : ℝ)
          else (#(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier ∧ True) : ℝ) /
            (#(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier) : ℝ)) := fun y ↦ by
      by_cases h0 : #(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier) = 0
      · simp only [h0, ↓reduceIte, zero_add, sub_zero]
        split_ifs <;> norm_num
      · simp only [h0, ↓reduceIte]
        have hpos : (#(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier) : ℝ) ≠ 0 := by exact_mod_cast h0
        have htr : #(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier ∧ True) =
            #(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier) := by congr 1; ext C; simp
        rw [htr, div_self hpos, sub_self, add_zero]
        by_cases hfg : f y.1 ≠ g y.1
        · have heq : #(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) =
              #(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier) := by congr 1; ext C; simp [hfg]
          rw [heq, div_self hpos]
          simp only [eq_true hfg, ↓reduceIte, le_refl]
        · simp only [eq_false hfg, ↓reduceIte]; positivity
    have hsum_le : (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦ f y.1 ≠ g y.1) : ℝ) ≤
        (∑ y : {y : Fin n → F // y ≠ x},
          if #(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier) = 0 then (0 : ℝ)
          else (#(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) : ℝ) /
            (#(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier) : ℝ)) +
        ((Fintype.card {y : Fin n → F // y ≠ x} : ℝ) -
          ∑ y : {y : Fin n → F // y ≠ x},
            if #(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier) = 0 then (0 : ℝ)
            else (#(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier ∧ True) : ℝ) /
              (#(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier) : ℝ)) := by
      rw [← Finset.sum_boole]
      calc
        _ ≤ ∑ y : {y : Fin n → F // y ≠ x},
              ((if #(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier) = 0 then (0 : ℝ)
                else (#(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) : ℝ) /
                  (#(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier) : ℝ)) +
              (1 - if #(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier) = 0 then (0 : ℝ)
                else (#(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier ∧ True) : ℝ) /
                  (#(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier) : ℝ))) :=
              Finset.sum_le_sum fun y _ ↦ hpt_le y
        _ = _ := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
                Finset.card_univ, nsmul_eq_mul, mul_one]
    have hpunc_pos : (0 : ℝ) < (Fintype.card {y : Fin n → F // y ≠ x} : ℝ) := by
      rw [hcard_punc]; exact_mod_cast (by omega : 0 < q ^ n - 1)
    calc
      (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦ f y.1 ≠ g y.1) : ℝ) /
          (Fintype.card {y : Fin n → F // y ≠ x} : ℝ)
          ≤ ((∑ y : {y : Fin n → F // y ≠ x},
                if #(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier) = 0 then (0 : ℝ)
                else (#(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) : ℝ) /
                  (#(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier) : ℝ)) +
              ((Fintype.card {y : Fin n → F // y ≠ x} : ℝ) -
                ∑ y : {y : Fin n → F // y ≠ x},
                  if #(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier) = 0 then (0 : ℝ)
                  else (#(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier ∧ True) : ℝ) /
                    (#(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier) : ℝ))) /
            (Fintype.card {y : Fin n → F // y ≠ x} : ℝ) :=
              div_le_div_of_nonneg_right hsum_le (le_of_lt hpunc_pos)
      _ = (∑ y : {y : Fin n → F // y ≠ x},
              if #(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier) = 0 then (0 : ℝ)
              else (#(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier ∧ f y.1 ≠ g y.1) : ℝ) /
                (#(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier) : ℝ)) /
            (Fintype.card {y : Fin n → F // y ≠ x} : ℝ) +
          (1 - (∑ y : {y : Fin n → F // y ≠ x},
              if #(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier) = 0 then (0 : ℝ)
              else (#(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier ∧ True) : ℝ) /
                (#(ℱ'.filter fun C ↦ y.1 ∈ C.1.carrier) : ℝ)) /
            (Fintype.card {y : Fin n → F // y ≠ x} : ℝ)) := by
            rw [add_div, sub_div, div_self (ne_of_gt hpunc_pos)]
      _ ≤ 3 * gamma d + gamma d / 2 := by linarith
  have hadd_x : #(Finset.univ.filter fun z : Fin n → F ↦ f z ≠ g z) ≤
      #(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦ f y.1 ≠ g y.1) + 1 := by
    have hsub : (Finset.univ.filter fun z : Fin n → F ↦ f z ≠ g z) ⊆
        (Finset.univ.filter fun z : Fin n → F ↦ z ≠ x ∧ f z ≠ g z) ∪ {x} := by
      intro z hz
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hz ⊢
      by_cases hzx : z = x
      · exact Or.inr hzx
      · exact Or.inl ⟨hzx, hz⟩
    have heq : #(Finset.univ.filter fun z : Fin n → F ↦ z ≠ x ∧ f z ≠ g z) =
        #(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦ f y.1 ≠ g y.1) := by
      refine Finset.card_bij (fun z hz ↦ ⟨z, (Finset.mem_filter.mp hz).2.1⟩)
        (fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.2⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun y hy ↦ ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2,
          (Finset.mem_filter.mp hy).2⟩, rfl⟩)
    calc
      #(Finset.univ.filter fun z : Fin n → F ↦ f z ≠ g z)
          ≤ ((Finset.univ.filter fun z : Fin n → F ↦ z ≠ x ∧ f z ≠ g z) ∪ {x}).card :=
            Finset.card_le_card hsub
      _ ≤ #(Finset.univ.filter fun z : Fin n → F ↦ z ≠ x ∧ f z ≠ g z) + 1 :=
            (Finset.card_union_le _ ({x} : Finset (Fin n → F))).trans_eq (by simp)
      _ = _ := by rw [heq]
  have hinv_qn : 1 / (Fintype.card (Fin n → F) : ℝ) ≤ gamma d / 2 := by
    rw [hqn_card, Nat.cast_pow, gamma_eq, div_div, div_le_div_iff₀ hqn_posR (by positivity)]
    have h1 : (q : ℝ) ^ 1 ≤ (q : ℝ) ^ n := pow_le_pow_right₀ (by linarith) (by omega)
    rw [pow_one] at h1
    have hd3_le : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 9 := pow_le_pow_right₀ hdR (by omega)
    nlinarith
  have hpunc_le_tot : (Fintype.card {y : Fin n → F // y ≠ x} : ℝ) ≤
      (Fintype.card (Fin n → F) : ℝ) := by
    rw [hcard_punc, hqn_card]; exact_mod_cast Nat.sub_le (q ^ n) 1
  have htot_pos : (0 : ℝ) < (Fintype.card (Fin n → F) : ℝ) := by rw [hqn_card]; positivity
  have hpunc_pos : (0 : ℝ) < (Fintype.card {y : Fin n → F // y ≠ x} : ℝ) := by
    rw [hcard_punc]; exact_mod_cast (by omega : 0 < q ^ n - 1)
  have hadd_xR : (#(Finset.univ.filter fun z : Fin n → F ↦ f z ≠ g z) : ℝ) ≤
      (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦ f y.1 ≠ g y.1) : ℝ) + 1 := by
    exact_mod_cast hadd_x
  calc
    (#(Finset.univ.filter fun z : Fin n → F ↦ f z ≠ g z) : ℝ) / (Fintype.card (Fin n → F) : ℝ)
        ≤ ((#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦ f y.1 ≠ g y.1) : ℝ) + 1) /
            (Fintype.card (Fin n → F) : ℝ) :=
              div_le_div_of_nonneg_right hadd_xR (le_of_lt htot_pos)
    _ = (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦ f y.1 ≠ g y.1) : ℝ) /
          (Fintype.card (Fin n → F) : ℝ) + 1 / (Fintype.card (Fin n → F) : ℝ) := add_div _ _ _
    _ ≤ (#(Finset.univ.filter fun y : {y : Fin n → F // y ≠ x} ↦ f y.1 ≠ g y.1) : ℝ) /
          (Fintype.card {y : Fin n → F // y ≠ x} : ℝ) + 1 / (Fintype.card (Fin n → F) : ℝ) := by
          gcongr
    _ ≤ (3 * gamma d + gamma d / 2) + gamma d / 2 := add_le_add hpointwise hinv_qn
    _ = 4 * gamma d := by ring

/-- **Lemma `lm: close to d` (`main4.tex:480-534`)**:
for `6 ≤ n`, `1 ≤ d`, `(11 * d) ^ 9 < |F|`, `10^7 * d^6 / |F| ≤ ε`, if `f` is `2 * gamma d`-close
to `T(C)` on at least an `ε / 10` fraction of cubes `C ∈ C_x`, then `f` is `4 * d * gamma d`-close
to a global degree-`≤ d` polynomial `g ∈ Cslib.Code.reedMuller F n d`. -/
theorem close_to_deg_d [Fintype F] [DecidableEq F] {n d : ℕ} (hn : 6 ≤ n) (hd : 1 ≤ d)
    (hq : (11 * d) ^ 9 < Fintype.card F) (T : CubesTable F n d) {ε : ℝ}
    (hε : 10 ^ 7 * (d : ℝ) ^ 6 / (Fintype.card F : ℝ) ≤ ε)
    (f : (Fin n → F) → F) (x : Fin n → F) [Fintype (cubesThrough F x)]
    [DecidablePred fun C : cubesThrough F x ↦
      cubeRelClose C.1 (T.fn C.1) (fun y ↦ f y.1) (2 * gamma d)]
    (hclose :
      ε / 10 ≤ muThrough x (Finset.univ.filter fun C : cubesThrough F x ↦
        cubeRelClose C.1 (T.fn C.1) (fun y ↦ f y.1) (2 * gamma d))) :
    ∃ g : (Fin n → F) → F, g ∈ Cslib.Code.reedMuller F n d ∧
      (#(Finset.univ.filter fun z : Fin n → F ↦ f z ≠ g z) : ℝ) /
        (Fintype.card (Fin n → F) : ℝ) ≤ 4 * (d : ℝ) * gamma d := by
  classical
  set q := Fintype.card F
  have hq_big := card_field_gt_two_e9 hq
  have hd_pos : 0 < d := by omega
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hγpos : 0 < gamma d := gamma_pos hd
  set ℱ : Finset (cubesThrough F x) := Finset.univ.filter fun C : cubesThrough F x ↦
    cubeRelClose C.1 (T.fn C.1) (fun y ↦ f y.1) (2 * gamma d)
  have hμℱ : ε / 10 ≤ muThrough x ℱ := by convert hclose using 2
  have hℱ_cl : ∀ C ∈ ℱ, cubeRelClose C.1 (T.fn C.1) (fun y ↦ f y.1) (2 * gamma d) :=
    fun _ hC ↦ (Finset.mem_filter.mp hC).2
  have hgood_lines_ge := close_to_deg_d_good_lines hn hd hq T hε f x ℱ hℱ_cl hμℱ
  have hd_rs : d < q - q / ringChar F := by
    have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
    have h2 : 2 ≤ ringChar F := hp.two_le
    have hdiv : q / ringChar F ≤ q / 2 := Nat.div_le_div_left h2 (by omega)
    have hdq : 2 * d + 2 < q := by
      have : d ≤ d ^ 9 := Nat.le_self_pow (by omega) d
      omega
    omega
  set δ : ℝ := 3 * ((d : ℝ) + 3) * gamma d
  have hδle : δ ≤ 1 / (2 * ((d + 2 : ℝ) ^ 2)) := by
    dsimp only [δ]; rw [gamma_eq]
    have h1 : 3 * ((d : ℝ) + 3) * (1 / (1000 * (d : ℝ) ^ 3)) =
        (3 * ((d : ℝ) + 3)) / (1000 * (d : ℝ) ^ 3) := by ring
    rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
    have hcub : 6 * ((d : ℝ) + 3) * ((d : ℝ) + 2) ^ 2 ≤ 1000 * (d : ℝ) ^ 3 := by
      have h1' : (d : ℝ) + 3 ≤ 4 * (d : ℝ) := by linarith
      have h2' : (d : ℝ) + 2 ≤ 3 * (d : ℝ) := by linarith
      have h2sq : ((d : ℝ) + 2) ^ 2 ≤ (3 * (d : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2' 2
      have hprod : ((d : ℝ) + 3) * ((d : ℝ) + 2) ^ 2 ≤ (4 * (d : ℝ)) * (3 * (d : ℝ)) ^ 2 :=
        mul_le_mul h1' h2sq (by positivity) (by positivity)
      nlinarith
    linarith
  obtain ⟨g, hg_rm, -, hdist_rs⟩ := rubinfeld_sudan_general (F := F) (m := n) (d := d) (f := f)
    hd_rs hδle (fun β hβ_inj _ ↦ interpFailProb_le_of_good_lines (by omega) f hgood_lines_ge
      hβ_inj)
  have hdist24 : (#(Finset.univ.filter fun z : Fin n → F ↦ f z ≠ g z) : ℝ) /
      (Fintype.card (Fin n → F) : ℝ) ≤ 24 * (d : ℝ) * gamma d := by
    have h2δ : 2 * δ ≤ 24 * (d : ℝ) * gamma d := by dsimp only [δ]; nlinarith
    exact (by convert hdist_rs using 2 : _ ≤ 2 * δ).trans h2δ
  obtain ⟨ℱ', hℱ'_sub, hμℱ'_lb, hℱ'_eq⟩ :=
    close_to_deg_d_boost_cubes hn hd hq T hε f g hg_rm x ℱ hℱ_cl hμℱ hdist24
  have hfinal4 := close_to_deg_d_boost_points hn hd hq T hε f g x ℱ'
    (fun C hC ↦ hℱ_cl C (hℱ'_sub hC)) hμℱ'_lb hℱ'_eq
  have hfinal4' : (#(Finset.univ.filter fun z : Fin n → F ↦ f z ≠ g z) : ℝ) /
      (Fintype.card (Fin n → F) : ℝ) ≤ 4 * gamma d := by convert hfinal4 using 2
  exact ⟨g, hg_rm, hfinal4'.trans (by nlinarith only [hdR, hγpos])⟩

end CloseToDegD

end Papers.arxiv_2211_09341
