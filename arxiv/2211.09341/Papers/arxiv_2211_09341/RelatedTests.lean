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
public import Papers.arxiv_2211_09341.Grassmann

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
# Relations Between Subspace Agreement Tests (`th: related tests`)

Formalizes Theorem `th: related tests` (`main4.tex:187-192`) of `arXiv:2211.09341` unconditionally
under standard Lean axioms:

1. **Multi-step Grassmann inclusion contraction** (`grassmann_avgDown_sq_le`): iterating the
   single-step spectral bound `grassmann_downOp_sq_le` shows that averaging a zero-mean function
   `f : LinSubspace F V k → ℝ` down to `r`-subspaces contracts the `L²` norm squared by at least
   `(1 / q) ^ (k - r)` for all `0 ≤ r ≤ k < finrank F V`.
2. **Repaired Theorem `th: related tests`** (`related_tests`): for any finite field `F`,
   `0 ≤ r < r' < k < n`, and degree-`≤ d` subspace table `T : SubspaceTable F n k d`,
   `agreementTestProb T r - (d : ℝ) / q ≤ agreementTestProb T r'` and
   `agreementTestProb T r' ≤ agreementTestProb T r + (1 / q) ^ (k - r')`.
   The upper bound improves the paper's `q ^ (-(k - 2 * r' + r + 1))` to `q ^ (-(k - r'))` without
   requiring `2 * r' ≤ k + r`, and the lower bound includes the necessary `- d / q` Schwartz–Zippel
   additive correction. (See `RelatedTestsCounterexample.lean` for the accompanying counterexample
   to the literal multiplicative lower bound.)

## Main results

- `Papers.arxiv_2211_09341.grassmann_avgDown_sq_le`
- `Papers.arxiv_2211_09341.related_tests`
-/

public section

namespace Papers.arxiv_2211_09341

open Finset Module

/-! ### 1. Multi-Step Grassmann Inclusion Contraction -/

section GrassmannContraction

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/-- Normalized downward averaging operator from `k`-subspaces to `r`-subspaces:
for `R : LinSubspace F V r`, the average of `f W` over all `k`-subspaces `W ≥ R`. -/
noncomputable def avgDown [Fintype F] [Finite V] {k r : ℕ}
    (f : LinSubspace F V k → ℝ) (R : LinSubspace F V r) : ℝ := by
  classical
  exact (∑ W : LinSubspace F V k with R.carrier ≤ W.carrier, f W) /
    (Fintype.card {W : LinSubspace F V k // R.carrier ≤ W.carrier} : ℝ)

/-- Formula for `avgDown`. -/
theorem avgDown_eq [Fintype F] [Finite V] {k r : ℕ}
    (f : LinSubspace F V k → ℝ) (R : LinSubspace F V r)
    [DecidablePred fun W : LinSubspace F V k ↦ R.carrier ≤ W.carrier]
    [Fintype {W : LinSubspace F V k // R.carrier ≤ W.carrier}] :
    avgDown f R =
      (∑ W : LinSubspace F V k with R.carrier ≤ W.carrier, f W) /
        (Fintype.card {W : LinSubspace F V k // R.carrier ≤ W.carrier} : ℝ) := by
  classical
  unfold avgDown
  convert rfl

/-- Helper: the number of `k`-subspaces containing a fixed `r`-subspace `R` is independent of `R`
and equals `Fintype.card (LinSubspace F (Fin (finrank F V - r) → F) (k - r))`. -/
private lemma card_linAbove_eq [Finite F] [Finite V] {r k : ℕ} (hrk : r ≤ k)
    (R : LinSubspace F V r) [Fintype {W : LinSubspace F V k // R.carrier ≤ W.carrier}] :
    Fintype.card {W : LinSubspace F V k // R.carrier ≤ W.carrier} =
      Fintype.card (LinSubspace F (Fin (Module.finrank F V - r) → F) (k - r)) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  rw [Fintype.card_congr (linAboveEquivQuot hrk R)]
  refine card_linSubspace_eq_of_finrank_eq ?_ (k - r)
  have h1 := Submodule.finrank_quotient_add_finrank R.carrier
  rw [R.finrank_eq] at h1
  rw [Module.finrank_fin_fun]
  omega

/-- Single-step normalized contraction: averaging `f : LinSubspace F V (m + 1) → ℝ` (`∑ f = 0`)
down to `LinSubspace F V m` contracts the average squared norm by at most `1 / q`. -/
private lemma avgDown_step_sq_le [Fintype F] [Finite V] {m : ℕ}
    (hmn : m + 1 < Module.finrank F V) (f : LinSubspace F V (m + 1) → ℝ)
    (hf : ∑ W : LinSubspace F V (m + 1), f W = 0) :
    (∑ H : LinSubspace F V m, (avgDown f H) ^ 2) / (Fintype.card (LinSubspace F V m) : ℝ) ≤
      (1 / (Fintype.card F : ℝ)) *
        ((∑ W : LinSubspace F V (m + 1), (f W) ^ 2) /
          (Fintype.card (LinSubspace F V (m + 1)) : ℝ)) := by
  classical
  set q := Fintype.card F
  set n := Module.finrank F V
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  set Nm := Fintype.card (LinSubspace F V m)
  set Nm1 := Fintype.card (LinSubspace F V (m + 1))
  have hNm_pos : 0 < Nm := card_linSubspace_pos (by omega)
  have hNm1_pos : 0 < Nm1 := card_linSubspace_pos (by omega)
  have hNm_posR : (0 : ℝ) < (Nm : ℝ) := by exact_mod_cast hNm_pos
  have hNm1_posR : (0 : ℝ) < (Nm1 : ℝ) := by exact_mod_cast hNm1_pos
  have habove : ∀ H : LinSubspace F V m,
      Fintype.card {W : LinSubspace F V (m + 1) // H.carrier ≤ W.carrier} = qNum q (n - m) := by
    intro H
    rw [Fintype.card_subtype]
    simpa [Nat.add_sub_cancel] using card_linSubspace_above_pred (F := F) (V := V) (k := m + 1)
      (by omega) H
  have hcard_rel : (Nm : ℝ) * (qNum q (n - m) : ℝ) = (Nm1 : ℝ) * (qNum q (m + 1) : ℝ) := by
    have hnat : Nm * qNum q (n - m) = Nm1 * qNum q (m + 1) := by
      have h1 : ∑ H : LinSubspace F V m,
            #(Finset.univ.filter fun W : LinSubspace F V (m + 1) ↦ H.carrier ≤ W.carrier) =
          Nm * qNum q (n - m) := by
        have hd : ∀ H : LinSubspace F V m,
            #(Finset.univ.filter fun W : LinSubspace F V (m + 1) ↦ H.carrier ≤ W.carrier) =
              qNum q (n - m) := fun H ↦ by rw [← Fintype.card_subtype, habove H]
        rw [Finset.sum_congr rfl fun H _ ↦ hd H, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have h2 : ∑ W : LinSubspace F V (m + 1),
            #(Finset.univ.filter fun H : LinSubspace F V m ↦ H.carrier ≤ W.carrier) =
          Nm1 * qNum q (m + 1) := by
        have hd : ∀ W : LinSubspace F V (m + 1),
            #(Finset.univ.filter fun H : LinSubspace F V m ↦ H.carrier ≤ W.carrier) =
              qNum q (m + 1) := fun W ↦ by
          simpa [Nat.add_sub_cancel] using card_linSubspace_below_pred (F := F) (V := V)
            (k := m + 1) (by omega) W
        rw [Finset.sum_congr rfl fun W _ ↦ hd W, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      rw [← h1, ← h2]
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    exact_mod_cast hnat
  have hdown_eq : ∀ H : LinSubspace F V m,
      avgDown f H = downOp f H / (qNum q (n - m) : ℝ) := fun H ↦ by
    rw [avgDown_eq, downOp_eq_sum, habove H]
  have hspec := grassmann_downOp_sq_le (F := F) (V := V) (k := m + 1) (by omega) hmn f hf
  simp only [Nat.add_sub_cancel] at hspec
  have hqnm_pos : (0 : ℝ) < (qNum q (n - m) : ℝ) := by
    exact_mod_cast qNum_pos (by omega : 1 ≤ n - m)
  have hqm1_pos : (0 : ℝ) < (qNum q (m + 1) : ℝ) := by
    exact_mod_cast qNum_pos (by omega : 1 ≤ m + 1)
  have hsum_avg : (∑ H : LinSubspace F V m, (avgDown f H) ^ 2) / (Nm : ℝ) =
      (∑ H : LinSubspace F V m, (downOp f H) ^ 2) / ((Nm : ℝ) * (qNum q (n - m) : ℝ) ^ 2) := by
    simp_rw [hdown_eq, div_pow, ← Finset.sum_div, div_div, mul_comm ((qNum q (n - m) : ℝ) ^ 2)]
  rw [hsum_avg]
  have hfactor : ((q : ℝ) * (qNum q m : ℝ) * (qNum q (n - (m + 1)) : ℝ)) /
      ((qNum q (m + 1) : ℝ) * (qNum q (n - m) : ℝ)) ≤ 1 / (q : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hqposR]
    have h1 : (q : ℝ) * (qNum q m : ℝ) ≤ (qNum q (m + 1) : ℝ) := by
      have : q * qNum q m ≤ qNum q (m + 1) := by rw [qNum_succ']; omega
      exact_mod_cast this
    have h2 : (q : ℝ) * (qNum q (n - (m + 1)) : ℝ) ≤ (qNum q (n - m) : ℝ) := by
      have : q * qNum q (n - (m + 1)) ≤ qNum q (n - m) := by
        rw [show n - m = (n - (m + 1)) + 1 by omega, qNum_succ']; omega
      exact_mod_cast this
    have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith [show ((q : ℝ) * (qNum q m : ℝ)) * ((q : ℝ) * (qNum q (n - (m + 1)) : ℝ)) =
      (q : ℝ) * (qNum q m : ℝ) * (qNum q (n - (m + 1)) : ℝ) * (q : ℝ) by ring]
  have hf2_nn : 0 ≤ ∑ W : LinSubspace F V (m + 1), (f W) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc
    (∑ H : LinSubspace F V m, (downOp f H) ^ 2) / ((Nm : ℝ) * (qNum q (n - m) : ℝ) ^ 2)
        ≤ (((q : ℝ) * (qNum q m : ℝ) * (qNum q (n - (m + 1)) : ℝ)) *
            ∑ W : LinSubspace F V (m + 1), (f W) ^ 2) /
            ((Nm : ℝ) * (qNum q (n - m) : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hspec (by positivity)
    _ = (((q : ℝ) * (qNum q m : ℝ) * (qNum q (n - (m + 1)) : ℝ)) /
          ((qNum q (m + 1) : ℝ) * (qNum q (n - m) : ℝ))) *
          ((∑ W : LinSubspace F V (m + 1), (f W) ^ 2) / (Nm1 : ℝ)) := by
          have hden : (Nm : ℝ) * (qNum q (n - m) : ℝ) ^ 2 =
              ((qNum q (m + 1) : ℝ) * (qNum q (n - m) : ℝ)) * (Nm1 : ℝ) := by
            calc
              (Nm : ℝ) * (qNum q (n - m) : ℝ) ^ 2
                  = ((Nm : ℝ) * (qNum q (n - m) : ℝ)) * (qNum q (n - m) : ℝ) := by ring
              _ = ((Nm1 : ℝ) * (qNum q (m + 1) : ℝ)) * (qNum q (n - m) : ℝ) := by rw [hcard_rel]
              _ = ((qNum q (m + 1) : ℝ) * (qNum q (n - m) : ℝ)) * (Nm1 : ℝ) := by ring
          rw [hden]; field_simp
    _ ≤ (1 / (q : ℝ)) * ((∑ W : LinSubspace F V (m + 1), (f W) ^ 2) / (Nm1 : ℝ)) :=
          mul_le_mul_of_nonneg_right hfactor (div_nonneg hf2_nn (le_of_lt hNm1_posR))

/-- Tower property of `avgDown`: for `r ≤ m < m + 1 ≤ finrank F V`, averaging `f` from `m + 1`
down to `m` and then to `r` coincides with averaging `f` directly from `m + 1` to `r`. -/
private lemma avgDown_comp_step [Fintype F] [Finite V] {r m : ℕ}
    (hrm : r ≤ m) (hmn : m + 1 ≤ Module.finrank F V)
    (f : LinSubspace F V (m + 1) → ℝ) (R : LinSubspace F V r) :
    avgDown (avgDown f : LinSubspace F V m → ℝ) R = avgDown f R := by
  classical
  set q := Fintype.card F
  set n := Module.finrank F V
  have hq : 2 ≤ q := Fintype.one_lt_card
  have habove_H : ∀ H : LinSubspace F V m,
      Fintype.card {W : LinSubspace F V (m + 1) // H.carrier ≤ W.carrier} = qNum q (n - m) :=
        fun H ↦ by
    rw [Fintype.card_subtype]
    simpa [Nat.add_sub_cancel] using card_linSubspace_above_pred (F := F) (V := V) (k := m + 1)
      (by omega) H
  have hbetween : ∀ W : LinSubspace F V (m + 1), R.carrier ≤ W.carrier →
      #(Finset.univ.filter fun H : LinSubspace F V m ↦
          R.carrier ≤ H.carrier ∧ H.carrier ≤ W.carrier) =
        qNum q (m + 1 - r) := fun W hRW ↦ by
    let mkQ := R.carrier.mkQ
    have hmap_dim : ∀ (k' : ℕ) (S : LinSubspace F V k'), R.carrier ≤ S.carrier →
        Module.finrank F (S.carrier.map mkQ) = k' - r := fun k' S hRS ↦ by
      have hker : LinearMap.ker (mkQ.domRestrict S.carrier) =
        R.carrier.comap S.carrier.subtype := by
        ext ⟨v, hv⟩
        simp [mkQ, Submodule.Quotient.mk_eq_zero]
      have hrange : LinearMap.range (mkQ.domRestrict S.carrier) = S.carrier.map mkQ := by
        ext z; simp [mkQ]
      have hrn := LinearMap.finrank_range_add_finrank_ker (mkQ.domRestrict S.carrier)
      rw [hrange, hker, (Submodule.comapSubtypeEquivOfLe hRS).finrank_eq, R.finrank_eq,
        S.finrank_eq] at hrn
      omega
    have hcomap_dim : ∀ (k' : ℕ) (Sq : LinSubspace F (V ⧸ R.carrier) k'),
        Module.finrank F (Sq.carrier.comap mkQ) = k' + r := fun k' Sq ↦ by
      have hRS : R.carrier ≤ Sq.carrier.comap mkQ := by
        intro v hv
        change Submodule.Quotient.mk (p := R.carrier) v ∈ Sq.carrier
        rw [(Submodule.Quotient.mk_eq_zero _).mpr hv]; exact Sq.carrier.zero_mem
      have hker : LinearMap.ker (mkQ.domRestrict (Sq.carrier.comap mkQ)) =
          R.carrier.comap (Sq.carrier.comap mkQ).subtype := by
        ext ⟨v, hv⟩; simp [mkQ, Submodule.Quotient.mk_eq_zero]
      have hrange : LinearMap.range (mkQ.domRestrict (Sq.carrier.comap mkQ)) = Sq.carrier := by
        have h1 : LinearMap.range (mkQ.domRestrict (Sq.carrier.comap mkQ)) =
            (Sq.carrier.comap mkQ).map mkQ := by ext z; simp [mkQ]
        rw [h1]
        exact Submodule.map_comap_eq_self (by
          rw [LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _)]; exact le_top)
      have hrn := LinearMap.finrank_range_add_finrank_ker (mkQ.domRestrict (Sq.carrier.comap mkQ))
      rw [hrange, hker, (Submodule.comapSubtypeEquivOfLe hRS).finrank_eq, R.finrank_eq,
        Sq.finrank_eq] at hrn
      omega
    have hdimW : Module.finrank F (W.carrier.map mkQ) = (m - r) + 1 := by
      rw [hmap_dim (m + 1) W hRW]; omega
    let Wq : LinSubspace F (V ⧸ R.carrier) ((m - r) + 1) := ⟨W.carrier.map mkQ, hdimW⟩
    have hbij : #(Finset.univ.filter fun H : LinSubspace F V m ↦
            R.carrier ≤ H.carrier ∧ H.carrier ≤ W.carrier) =
        #(Finset.univ.filter fun Hq : LinSubspace F (V ⧸ R.carrier) (m - r) ↦
            Hq.carrier ≤ Wq.carrier) := by
      refine Finset.card_bij
        (fun H hH ↦ ⟨H.carrier.map mkQ, hmap_dim m H (Finset.mem_filter.mp hH).2.1⟩)
        (fun H hH ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Submodule.map_mono (Finset.mem_filter.mp hH).2.2⟩)
        (fun H₁ h₁ H₂ h₂ h ↦ by
          have heq : H₁.carrier.map mkQ = H₂.carrier.map mkQ := congrArg LinSubspace.carrier h
          have h1 := Submodule.comap_map_eq_self
            (by rw [Submodule.ker_mkQ]; exact (Finset.mem_filter.mp h₁).2.1 :
              LinearMap.ker mkQ ≤ H₁.carrier)
          have h2 := Submodule.comap_map_eq_self
            (by rw [Submodule.ker_mkQ]; exact (Finset.mem_filter.mp h₂).2.1 :
              LinearMap.ker mkQ ≤ H₂.carrier)
          exact LinSubspace.ext (h1.symm.trans (congrArg (Submodule.comap mkQ) heq |>.trans h2)))
        (fun Hq hHq ↦ by
          have hRS : R.carrier ≤ Hq.carrier.comap mkQ := by
            intro v hv
            change Submodule.Quotient.mk (p := R.carrier) v ∈ Hq.carrier
            rw [(Submodule.Quotient.mk_eq_zero _).mpr hv]; exact Hq.carrier.zero_mem
          have hHW : Hq.carrier.comap mkQ ≤ W.carrier := by
            have h1 := Submodule.comap_mono (f := mkQ) (Finset.mem_filter.mp hHq).2
            rwa [show Wq.carrier.comap mkQ = W.carrier from Submodule.comap_map_eq_self
              (by rw [Submodule.ker_mkQ]; exact hRW)] at h1
          refine ⟨⟨Hq.carrier.comap mkQ, by rw [hcomap_dim (m - r) Hq]; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRS, hHW⟩, LinSubspace.ext ?_⟩
          exact Submodule.map_comap_eq_self (by
            rw [LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _)]; exact le_top))
    rw [hbij]
    have hcard := card_linSubspace_below_pred (F := F) (V := V ⧸ R.carrier) (k := (m - r) + 1)
      (by omega) Wq
    rw [show m + 1 - r = (m - r) + 1 by omega]
    exact hcard
  have hcount : Fintype.card {H : LinSubspace F V m // R.carrier ≤ H.carrier} * qNum q (n - m) =
      Fintype.card {W : LinSubspace F V (m + 1) // R.carrier ≤ W.carrier} * qNum q (m + 1 - r) := by
    have h1 : ∑ H : LinSubspace F V m with R.carrier ≤ H.carrier,
          #(Finset.univ.filter fun W : LinSubspace F V (m + 1) ↦ H.carrier ≤ W.carrier) =
        Fintype.card {H : LinSubspace F V m // R.carrier ≤ H.carrier} * qNum q (n - m) := by
      have hd : ∀ H : LinSubspace F V m,
          #(Finset.univ.filter fun W : LinSubspace F V (m + 1) ↦ H.carrier ≤ W.carrier) =
            qNum q (n - m) := fun H ↦ by rw [← Fintype.card_subtype, habove_H H]
      rw [Finset.sum_congr rfl fun H _ ↦ hd H, Finset.sum_const, ← Fintype.card_subtype,
        smul_eq_mul]
    have h2 : ∑ W : LinSubspace F V (m + 1) with R.carrier ≤ W.carrier,
          #(Finset.univ.filter fun H : LinSubspace F V m ↦
            R.carrier ≤ H.carrier ∧ H.carrier ≤ W.carrier) =
        Fintype.card {W : LinSubspace F V (m + 1) // R.carrier ≤
          W.carrier} * qNum q (m + 1 - r) := by
      rw [Finset.sum_congr rfl fun W hW ↦ hbetween W (Finset.mem_filter.mp hW).2,
        Finset.sum_const, ← Fintype.card_subtype, smul_eq_mul]
    rw [← h1, ← h2]
    simp_rw [Finset.card_filter, Finset.sum_filter]
    have hpushL : ∀ H : LinSubspace F V m,
        (if R.carrier ≤ H.carrier then
          ∑ W : LinSubspace F V (m + 1), if H.carrier ≤ W.carrier then (1 : ℕ) else 0 else 0) =
        ∑ W : LinSubspace F V (m + 1),
          if R.carrier ≤ H.carrier ∧ H.carrier ≤ W.carrier then 1 else 0 := fun H ↦ by
      by_cases hRH : R.carrier ≤ H.carrier <;> simp [hRH]
    have hpushR : ∀ W : LinSubspace F V (m + 1),
        (if R.carrier ≤ W.carrier then
          ∑ H : LinSubspace F V m, if R.carrier ≤ H.carrier ∧
            H.carrier ≤ W.carrier then (1 : ℕ) else 0
        else 0) =
        ∑ H : LinSubspace F V m,
          if R.carrier ≤ H.carrier ∧ H.carrier ≤ W.carrier then 1 else 0 := fun W ↦ by
      by_cases hRW : R.carrier ≤ W.carrier
      · simp [hRW]
      · simp only [hRW, ↓reduceIte]
        symm; refine Finset.sum_eq_zero fun H _ ↦ ?_
        split_ifs with h
        · exact (hRW (h.1.trans h.2)).elim
        · rfl
    simp_rw [hpushL, hpushR]
    exact Finset.sum_comm
  have hsum_eq : (∑ H : LinSubspace F V m with R.carrier ≤ H.carrier,
        ∑ W : LinSubspace F V (m + 1) with H.carrier ≤ W.carrier, f W) =
      (qNum q (m + 1 - r) : ℝ) * ∑ W : LinSubspace F V (m + 1) with R.carrier ≤ W.carrier, f W := by
    simp_rw [Finset.sum_filter]
    have hpush : ∀ H : LinSubspace F V m,
        (if R.carrier ≤ H.carrier then
          ∑ W : LinSubspace F V (m + 1), if H.carrier ≤ W.carrier then f W else 0 else 0) =
        ∑ W : LinSubspace F V (m + 1),
          if R.carrier ≤ H.carrier ∧ H.carrier ≤ W.carrier then f W else 0 := fun H ↦ by
      by_cases hRH : R.carrier ≤ H.carrier <;> simp [hRH]
    simp_rw [hpush]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun W _ ↦ ?_
    by_cases hRW : R.carrier ≤ W.carrier
    · simp only [hRW, ↓reduceIte]
      rw [← Finset.sum_filter, Finset.sum_const, hbetween W hRW, nsmul_eq_mul]
    · simp only [hRW, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun H _ ↦ ?_
      split_ifs with h
      · exact (hRW (h.1.trans h.2)).elim
      · rfl
  have hNm_pos : (0 : ℝ) < (Fintype.card {H : LinSubspace F V m // R.carrier ≤ H.carrier} : ℝ) := by
    rw [card_linAbove_eq hrm R]
    exact_mod_cast card_linSubspace_pos (F := F) (V := Fin (n - r) → F) (k := m - r)
      (by rw [Module.finrank_fin_fun]; omega)
  have hNw_pos : (0 : ℝ) < (Fintype.card {W : LinSubspace F V (m + 1) // R.carrier ≤
    W.carrier} : ℝ) := by
    rw [card_linAbove_eq (by omega : r ≤ m + 1) R]
    exact_mod_cast card_linSubspace_pos (F := F) (V := Fin (n - r) → F) (k := m + 1 - r)
      (by rw [Module.finrank_fin_fun]; omega)
  have hqnm_pos : (0 : ℝ) < (qNum q (n - m) : ℝ) := by
    exact_mod_cast qNum_pos (by omega : 1 ≤ n - m)
  have hqmr_pos : (0 : ℝ) < (qNum q (m + 1 - r) : ℝ) := by
    exact_mod_cast qNum_pos (by omega : 1 ≤ m + 1 - r)
  have hcountR : (Fintype.card {H : LinSubspace F V m // R.carrier ≤ H.carrier} : ℝ) *
        (qNum q (n - m) : ℝ) =
      (Fintype.card {W : LinSubspace F V (m + 1) // R.carrier ≤ W.carrier} : ℝ) *
        (qNum q (m + 1 - r) : ℝ) := by exact_mod_cast hcount
  rw [avgDown_eq, avgDown_eq]
  simp_rw [avgDown_eq, habove_H, ← Finset.sum_div, div_div, hsum_eq,
    mul_comm (qNum q (n - m) : ℝ), hcountR]
  field_simp

/-- **Multi-step Grassmann inclusion contraction**:
for `0 ≤ r ≤ k < finrank F V` and any zero-sum function `f : LinSubspace F V k → ℝ`,
`E_R[(avgDown f R)^2] ≤ (1 / q) ^ (k - r) * E_W[(f W)^2]`. -/
theorem grassmann_avgDown_sq_le [Fintype F] [Finite V] {r k : ℕ}
    (hrk : r ≤ k) (hkn : k < Module.finrank F V)
    (f : LinSubspace F V k → ℝ) (hf : ∑ W : LinSubspace F V k, f W = 0) :
    (∑ R : LinSubspace F V r, (avgDown f R) ^ 2) / (Fintype.card (LinSubspace F V r) : ℝ) ≤
      (1 / (Fintype.card F : ℝ)) ^ (k - r) *
        ((∑ W : LinSubspace F V k, (f W) ^ 2) / (Fintype.card (LinSubspace F V k) : ℝ)) := by
  classical
  induction hd : k - r generalizing k with
  | zero =>
    have hkr : k = r := by omega
    subst hkr
    simp only [pow_zero, one_mul]
    have havg : ∀ R : LinSubspace F V k, avgDown f R = f R := fun R ↦ by
      rw [avgDown_eq]
      have hsing : (Finset.univ.filter fun W : LinSubspace F V k ↦ R.carrier ≤ W.carrier) =
        {R} := by
        ext W; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ LinSubspace.ext (Submodule.eq_of_le_of_finrank_eq h
          (R.finrank_eq.trans W.finrank_eq.symm)).symm, fun h ↦ h ▸ le_rfl⟩
      rw [hsing, Finset.sum_singleton, Fintype.card_subtype, hsing, Finset.card_singleton,
        Nat.cast_one, div_one]
    simp_rw [havg]
    exact le_rfl
  | succ m ih =>
    have hk_succ : k = (r + m) + 1 := by omega
    subst hk_succ
    set f' : LinSubspace F V (r + m) → ℝ := avgDown f
    have hf'_zero : ∑ H : LinSubspace F V (r + m), f' H = 0 := by
      have habove : ∀ H : LinSubspace F V (r + m),
          Fintype.card {W : LinSubspace F V (r + m + 1) // H.carrier ≤ W.carrier} =
            qNum (Fintype.card F) (Module.finrank F V - (r + m)) := fun H ↦ by
        rw [Fintype.card_subtype]
        simpa [Nat.add_sub_cancel] using card_linSubspace_above_pred (F := F) (V := V)
          (k := r + m + 1) (by omega) H
      simp_rw [f', avgDown_eq, habove, ← Finset.sum_div]
      rw [div_eq_zero_iff]
      left
      simpa [downOp_eq_sum] using sum_downOp_eq_zero (F := F) (V := V) (k :=
        r + m + 1) (by omega) hf
    have hcomp : ∀ R : LinSubspace F V r, avgDown f' R = avgDown f R := fun R ↦
      avgDown_comp_step (by omega) (by omega) f R
    have hstep1 := ih (by omega : r ≤ r + m) (by omega) f' hf'_zero (by omega)
    have hstep2 := avgDown_step_sq_le (F := F) (V := V) (m := r + m) hkn f hf
    simp_rw [hcomp] at hstep1
    rw [pow_succ]
    calc
      (∑ R : LinSubspace F V r, (avgDown f R) ^ 2) / (Fintype.card (LinSubspace F V r) : ℝ)
          ≤ (1 / (Fintype.card F : ℝ)) ^ m *
              ((∑ H : LinSubspace F V (r + m), (f' H) ^ 2) /
                (Fintype.card (LinSubspace F V (r + m)) : ℝ)) := hstep1
      _ ≤ (1 / (Fintype.card F : ℝ)) ^ m *
            ((1 / (Fintype.card F : ℝ)) *
              ((∑ W : LinSubspace F V (r + m + 1), (f W) ^ 2) /
                (Fintype.card (LinSubspace F V (r + m + 1)) : ℝ))) :=
            mul_le_mul_of_nonneg_left hstep2 (by positivity)
      _ = (1 / (Fintype.card F : ℝ)) ^ m * (1 / (Fintype.card F : ℝ)) *
            ((∑ W : LinSubspace F V (r + m + 1), (f W) ^ 2) /
              (Fintype.card (LinSubspace F V (r + m + 1)) : ℝ)) := by ring

end GrassmannContraction

/-! ### 2. Repaired Theorem `th: related tests` -/

section RelatedTestsSection

variable {F : Type*} [Field F]

/-- The number of `k`-dimensional affine subspaces containing a fixed `r`-dimensional affine
subspace `R` is independent of `R` and equals the number of `(k - r)`-dimensional linear
subspaces of `Fin (n - r) → F`. -/
theorem card_affAbove_eq [Finite F] {n r k : ℕ} (hrk : r ≤ k)
    (R : AffSubspace F (Fin n → F) r)
    [Fintype {W : AffSubspace F (Fin n → F) k // R.carrier ≤ W.carrier}] :
    Fintype.card {W : AffSubspace F (Fin n → F) k // R.carrier ≤ W.carrier} =
      Fintype.card (LinSubspace F (Fin (n - r) → F) (k - r)) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  rw [Fintype.card_congr (affAboveEquivQuot hrk R)]
  refine card_linSubspace_eq_of_finrank_eq ?_ (k - r)
  have h1 := Submodule.finrank_quotient_add_finrank R.carrier.direction
  rw [R.direction_finrank_eq, Module.finrank_fin_fun] at h1
  rw [Module.finrank_fin_fun]
  omega

/-- Helper: count of `r`-dimensional affine subspaces contained in a fixed `r'`-dimensional affine
subspace `R'` is independent of `R'`. -/
private lemma card_affBelow_eq [Finite F] {n r r' : ℕ}
    (R' : AffSubspace F (Fin n → F) r')
    [Fintype {R : AffSubspace F (Fin n → F) r // R.carrier ≤ R'.carrier}] :
    Fintype.card {R : AffSubspace F (Fin n → F) r // R.carrier ≤ R'.carrier} =
      Fintype.card (AffSubspace F (Fin r' → F) r) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  rw [Fintype.card_congr (affBelowEquiv R'), card_affSubspace, card_affSubspace,
    R'.direction_finrank_eq, Module.finrank_fin_fun]
  congr 1
  exact card_linSubspace_eq_of_finrank_eq (by rw [R'.direction_finrank_eq,
    Module.finrank_fin_fun]) r

/-- Fraction of ordered pairs `(W₁, W₂)` of `k`-subspaces containing `R'` whose entries in `T`
agree on the smaller subspace `R ≤ R'`. -/
private noncomputable def flagPairProb [Fintype F] {n k d r r' : ℕ} (T : SubspaceTable F n k d)
    (R : AffSubspace F (Fin n → F) r) (R' : AffSubspace F (Fin n → F) r')
    (hRR' : R.carrier ≤ R'.carrier) : ℝ := by
  classical
  exact (#(Finset.univ.filter fun p :
      {W : AffSubspace F (Fin n → F) k // R'.carrier ≤ W.carrier} ×
      {W : AffSubspace F (Fin n → F) k // R'.carrier ≤ W.carrier} ↦
        T.agreeOnSub R.carrier p.1.1 p.2.1 (hRR'.trans p.1.2) (hRR'.trans p.2.2)) : ℝ) /
    ((Fintype.card (LinSubspace F (Fin (n - r') → F) (k - r')) : ℝ) ^ 2)

/-- Part A of `related_tests`: for a fixed `r`-subspace `R`, averaging `flagPairProb T R R'` over
all `r'`-subspaces `R' ≥ R` stays between the `R`-term of `agreementTestProb T r` and that term
plus `(1 / q) ^ (k - r')`. -/
private lemma related_tests_partA [Fintype F] {n k d r r' : ℕ} (hrr' : r < r') (hr'k : r' < k)
    (hkn : k < n) (T : SubspaceTable F n k d) (R : AffSubspace F (Fin n → F) r)
    [Fintype {W : AffSubspace F (Fin n → F) k // R.carrier ≤ W.carrier}]
    [Fintype {R' : AffSubspace F (Fin n → F) r' // R.carrier ≤ R'.carrier}]
    [DecidablePred fun p :
        {W : AffSubspace F (Fin n → F) k // R.carrier ≤ W.carrier} ×
        {W : AffSubspace F (Fin n → F) k // R.carrier ≤ W.carrier} ↦
        T.agreeOnSub R.carrier p.1.1 p.2.1 p.1.2 p.2.2] :
    let q := Fintype.card F
    let N_r'_above_r := Fintype.card (LinSubspace F (Fin (n - r) → F) (r' - r))
    let N_k_above_r := Fintype.card (LinSubspace F (Fin (n - r) → F) (k - r))
    let tR := (#(Finset.univ.filter fun p :
        {W : AffSubspace F (Fin n → F) k // R.carrier ≤ W.carrier} ×
        {W : AffSubspace F (Fin n → F) k // R.carrier ≤ W.carrier} ↦
          T.agreeOnSub R.carrier p.1.1 p.2.1 p.1.2 p.2.2) : ℝ) / ((N_k_above_r : ℝ) ^ 2)
    tR ≤ (∑ R' : {R' : AffSubspace F (Fin n → F) r' // R.carrier ≤ R'.carrier},
        flagPairProb T R R'.1 R'.2) / (N_r'_above_r : ℝ) ∧
    (∑ R' : {R' : AffSubspace F (Fin n → F) r' // R.carrier ≤ R'.carrier},
        flagPairProb T R R'.1 R'.2) / (N_r'_above_r : ℝ) ≤
      tR + (1 / (q : ℝ)) ^ (k - r') := by
  classical
  set q := Fintype.card F
  set N_r'_above_r := Fintype.card (LinSubspace F (Fin (n - r) → F) (r' - r))
  set N_k_above_r := Fintype.card (LinSubspace F (Fin (n - r) → F) (k - r))
  set N_k_above_r' := Fintype.card (LinSubspace F (Fin (n - r') → F) (k - r'))
  have hNr'r_pos : 0 < N_r'_above_r :=
    card_linSubspace_pos (by rw [Module.finrank_fin_fun]; omega)
  have hNkr_pos : 0 < N_k_above_r :=
    card_linSubspace_pos (by rw [Module.finrank_fin_fun]; omega)
  dsimp only
  set Vq := (Fin n → F) ⧸ R.carrier.direction
  have hdimVq : Module.finrank F Vq = n - r := by
    dsimp only [Vq]
    have h1 := Submodule.finrank_quotient_add_finrank R.carrier.direction
    rw [R.direction_finrank_eq, Module.finrank_fin_fun] at h1; omega
  let eW := affAboveEquivQuot (by omega : r ≤ k) R
  let eR' := affAboveEquivQuot (by omega : r ≤ r') R
  have hle_quot : ∀ (R' : {R' : AffSubspace F (Fin n → F) r' // R.carrier ≤ R'.carrier})
      (W : {W : AffSubspace F (Fin n → F) k // R.carrier ≤ W.carrier}),
      R'.1.carrier ≤ W.1.carrier ↔ (eR' R').carrier ≤ (eW W).carrier := fun R' W ↦ by
    obtain ⟨x₀, hx₀⟩ := R.nonempty
    constructor
    · intro hRW z hz
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective R.carrier.direction z
      have hv : v ∈ R'.1.carrier.direction :=
        (mem_affAboveEquivQuot_carrier_iff (by omega) R R' v).mp hz
      exact (mem_affAboveEquivQuot_carrier_iff (by omega) R W v).mpr
        (AffineSubspace.direction_le hRW hv)
    · intro hq_le y hy
      have hv : y - x₀ ∈ R'.1.carrier.direction :=
        AffineSubspace.vsub_mem_direction hy (R'.2 hx₀)
      have hmq : Submodule.Quotient.mk (p := R.carrier.direction) (y - x₀) ∈ (eW W).carrier :=
        hq_le ((mem_affAboveEquivQuot_carrier_iff (by omega) R R' (y - x₀)).mpr hv)
      have hvW : y - x₀ ∈ W.1.carrier.direction :=
        (mem_affAboveEquivQuot_carrier_iff (by omega) R W (y - x₀)).mp hmq
      rw [← AffineSubspace.mk'_eq (W.2 hx₀), AffineSubspace.mem_mk', vsub_eq_sub]
      exact hvW
  let restr : LinSubspace F Vq (k - r) → (R.carrier → F) := fun Wq x ↦
    T.fn (eW.symm Wq).1 ⟨x.1, (eW.symm Wq).2 x.2⟩
  let μ : (R.carrier → F) → ℝ := fun g ↦
    (#(Finset.univ.filter fun Wq : LinSubspace F Vq (k - r) ↦ restr Wq = g) : ℝ) /
      (N_k_above_r : ℝ)
  have hcard_Vq_k : Fintype.card (LinSubspace F Vq (k - r)) = N_k_above_r :=
    card_linSubspace_eq_of_finrank_eq (by rw [hdimVq, Module.finrank_fin_fun]) (k - r)
  have hcard_Vq_r' : Fintype.card (LinSubspace F Vq (r' - r)) = N_r'_above_r :=
    card_linSubspace_eq_of_finrank_eq (by rw [hdimVq, Module.finrank_fin_fun]) (r' - r)
  have hsum_μ : ∑ g : R.carrier → F, μ g = 1 := by
    simp_rw [μ, ← Finset.sum_div]
    rw [div_eq_one_iff_eq (by exact_mod_cast Nat.ne_of_gt hNkr_pos)]
    have hpart : ∑ g : R.carrier → F,
          #(Finset.univ.filter fun Wq : LinSubspace F Vq (k - r) ↦ restr Wq = g) =
        Fintype.card (LinSubspace F Vq (k - r)) := by
      rw [← Finset.card_biUnion]
      · rw [show (Finset.univ.biUnion fun g : R.carrier → F ↦
            Finset.univ.filter fun Wq : LinSubspace F Vq (k - r) ↦ restr Wq = g) = Finset.univ
          from by ext Wq; simp, Finset.card_univ]
      · intro g₁ _ g₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro Wq h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← hcard_Vq_k]; exact_mod_cast hpart
  have htR_eq : (#(Finset.univ.filter fun p :
        {W : AffSubspace F (Fin n → F) k // R.carrier ≤ W.carrier} ×
        {W : AffSubspace F (Fin n → F) k // R.carrier ≤ W.carrier} ↦
          T.agreeOnSub R.carrier p.1.1 p.2.1 p.1.2 p.2.2) : ℝ) / ((N_k_above_r : ℝ) ^ 2) =
      ∑ g : R.carrier → F, (μ g) ^ 2 := by
    simp_rw [μ, div_pow, ← Finset.sum_div]
    congr 1
    have hnat : #(Finset.univ.filter fun p :
          {W : AffSubspace F (Fin n → F) k // R.carrier ≤ W.carrier} ×
          {W : AffSubspace F (Fin n → F) k // R.carrier ≤ W.carrier} ↦
            T.agreeOnSub R.carrier p.1.1 p.2.1 p.1.2 p.2.2) =
        ∑ g : R.carrier → F,
          (#(Finset.univ.filter fun Wq : LinSubspace F Vq (k - r) ↦ restr Wq = g)) ^ 2 := by
      have hbij : #(Finset.univ.filter fun p :
            {W : AffSubspace F (Fin n → F) k // R.carrier ≤ W.carrier} ×
            {W : AffSubspace F (Fin n → F) k // R.carrier ≤ W.carrier} ↦
              T.agreeOnSub R.carrier p.1.1 p.2.1 p.1.2 p.2.2) =
          #(Finset.univ.filter fun p :
            LinSubspace F Vq (k - r) × LinSubspace F Vq (k - r) ↦ restr p.1 = restr p.2) := by
        refine Finset.card_bij (fun p _ ↦ (eW p.1, eW p.2))
          (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun x ↦ by
            dsimp only [restr]
            rw [eW.symm_apply_apply, eW.symm_apply_apply]
            exact (agreeOnSub_iff T R.carrier p.1.1 p.2.1 p.1.2 p.2.2).mp
              (Finset.mem_filter.mp hp).2 x.1 x.2⟩)
          (fun _ _ _ _ h ↦ Prod.ext (eW.injective (congrArg Prod.fst h))
            (eW.injective (congrArg Prod.snd h)))
          (fun p hp ↦ ⟨(eW.symm p.1, eW.symm p.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (agreeOnSub_iff T R.carrier _ _ _ _).mpr fun x hx ↦
              congrFun (Finset.mem_filter.mp hp).2 ⟨x, hx⟩⟩,
            Prod.ext (eW.apply_symm_apply p.1) (eW.apply_symm_apply p.2)⟩)
      rw [hbij]
      have hpart : (Finset.univ.filter fun p :
            LinSubspace F Vq (k - r) × LinSubspace F Vq (k - r) ↦ restr p.1 = restr p.2) =
          Finset.univ.biUnion fun g : R.carrier → F ↦
            (Finset.univ.filter fun Wq : LinSubspace F Vq (k - r) ↦ restr Wq = g) ×ˢ
            (Finset.univ.filter fun Wq : LinSubspace F Vq (k - r) ↦ restr Wq = g) := by
        ext ⟨W₁, W₂⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_product]
        exact ⟨fun h ↦ ⟨restr W₁, rfl, h.symm⟩, fun ⟨_, h1, h2⟩ ↦ h1.trans h2.symm⟩
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun g _ ↦ by rw [Finset.card_product, sq]
      · intro g₁ _ g₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p h1 h2
        have h1' := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
        have h2' := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
        exact hne (h1'.symm.trans h2')
    have hcast : ((#(Finset.univ.filter fun p :
          {W : AffSubspace F (Fin n → F) k // R.carrier ≤ W.carrier} ×
          {W : AffSubspace F (Fin n → F) k // R.carrier ≤ W.carrier} ↦
            T.agreeOnSub R.carrier p.1.1 p.2.1 p.1.2 p.2.2) : ℕ) : ℝ) =
        ((∑ g : R.carrier → F,
          (#(Finset.univ.filter fun Wq : LinSubspace F Vq (k - r) ↦ restr Wq =
            g)) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa [Nat.cast_sum, Nat.cast_pow] using hcast
  let ind : (R.carrier → F) → LinSubspace F Vq (k - r) → ℝ := fun g Wq ↦
    if restr Wq = g then 1 else 0
  have hmidR_eq : (∑ R' : {R' : AffSubspace F (Fin n → F) r' // R.carrier ≤ R'.carrier},
        flagPairProb T R R'.1 R'.2) / (N_r'_above_r : ℝ) =
      ∑ g : R.carrier → F,
        (∑ Rq : LinSubspace F Vq (r' - r), (avgDown (ind g) Rq) ^ 2) /
          (Fintype.card (LinSubspace F Vq (r' - r)) : ℝ) := by
    rw [hcard_Vq_r']
    symm
    rw [← Finset.sum_div]
    symm
    congr 1
    rw [Finset.sum_comm, ← Equiv.sum_comp eR' (fun Rq ↦ ∑ g : R.carrier →
      F, (avgDown (ind g) Rq) ^ 2)]
    refine Finset.sum_congr rfl fun R' _ ↦ ?_
    dsimp only [flagPairProb]
    have hcard_above_Rq : Fintype.card {Wq : LinSubspace F Vq (k - r) // (eR' R').carrier ≤
      Wq.carrier} =
        N_k_above_r' := by
      rw [card_linAbove_eq (by omega : r' - r ≤ k - r) (eR' R'), hdimVq,
        show n - r - (r' - r) = n - r' by omega, show k - r - (r' - r) = k - r' by omega]
    have havg_eq : ∀ g : R.carrier → F, avgDown (ind g) (eR' R') =
        (#(Finset.univ.filter fun Wq : {Wq : LinSubspace F Vq (k - r) // (eR' R').carrier ≤
          Wq.carrier} ↦
            restr Wq.1 = g) : ℝ) / (N_k_above_r' : ℝ) := fun g ↦ by
      rw [avgDown_eq, hcard_above_Rq]
      congr 1
      simp_rw [ind, Finset.sum_boole]
      congr 1
      refine Finset.card_bij (fun Wq hWq ↦ ⟨Wq,
        (Finset.mem_filter.mp (Finset.mem_filter.mp hWq).1).2⟩)
        (fun Wq hWq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hWq).2⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun Wq hWq ↦ ⟨Wq.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Wq.2⟩,
          (Finset.mem_filter.mp hWq).2⟩, Subtype.ext rfl⟩)
    simp_rw [havg_eq, div_pow, ← Finset.sum_div]
    congr 1
    let eSub : {W : AffSubspace F (Fin n → F) k // R'.1.carrier ≤ W.carrier} ≃
        {Wq : LinSubspace F Vq (k - r) // (eR' R').carrier ≤ Wq.carrier} :=
      { toFun := fun W ↦ ⟨eW ⟨W.1, R'.2.trans W.2⟩, (hle_quot R' ⟨W.1, R'.2.trans W.2⟩).mp W.2⟩
        invFun := fun Wq ↦
          let W := eW.symm Wq.1
          ⟨W.1, (hle_quot R' W).mpr (by
            change (eR' R').carrier ≤ (eW (eW.symm Wq.1)).carrier
            rw [eW.apply_symm_apply]; exact Wq.2)⟩
        left_inv := fun W ↦ Subtype.ext (congrArg
          (fun D : {W' : AffSubspace F (Fin n → F) k // R.carrier ≤ W'.carrier} ↦ D.1)
          (eW.symm_apply_apply ⟨W.1, R'.2.trans W.2⟩))
        right_inv := fun Wq ↦ Subtype.ext (eW.apply_symm_apply Wq.1) }
    have hnat : #(Finset.univ.filter fun p :
          {W : AffSubspace F (Fin n → F) k // R'.1.carrier ≤ W.carrier} ×
          {W : AffSubspace F (Fin n → F) k // R'.1.carrier ≤ W.carrier} ↦
            T.agreeOnSub R.carrier p.1.1 p.2.1 (R'.2.trans p.1.2) (R'.2.trans p.2.2)) =
        ∑ g : R.carrier → F,
          (#(Finset.univ.filter fun Wq : {Wq : LinSubspace F Vq (k - r) // (eR' R').carrier ≤
            Wq.carrier} ↦
            restr Wq.1 = g)) ^ 2 := by
      have hbij : #(Finset.univ.filter fun p :
            {W : AffSubspace F (Fin n → F) k // R'.1.carrier ≤ W.carrier} ×
            {W : AffSubspace F (Fin n → F) k // R'.1.carrier ≤ W.carrier} ↦
              T.agreeOnSub R.carrier p.1.1 p.2.1 (R'.2.trans p.1.2) (R'.2.trans p.2.2)) =
          #(Finset.univ.filter fun p :
            {Wq : LinSubspace F Vq (k - r) // (eR' R').carrier ≤ Wq.carrier} ×
            {Wq : LinSubspace F Vq (k - r) // (eR' R').carrier ≤ Wq.carrier} ↦
              restr p.1.1 = restr p.2.1) := by
        refine Finset.card_bij (fun p _ ↦ (eSub p.1, eSub p.2))
          (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun x ↦ by
            dsimp only [restr, eSub, Equiv.coe_fn_mk]
            rw [eW.symm_apply_apply, eW.symm_apply_apply]
            exact (agreeOnSub_iff T R.carrier _ _ _ _).mp (Finset.mem_filter.mp hp).2 x.1 x.2⟩)
          (fun _ _ _ _ h ↦ Prod.ext (eSub.injective (congrArg Prod.fst h))
            (eSub.injective (congrArg Prod.snd h)))
          (fun p hp ↦ ⟨(eSub.symm p.1, eSub.symm p.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (agreeOnSub_iff T R.carrier _ _ _ _).mpr fun x hx ↦ by
              have := congrFun (Finset.mem_filter.mp hp).2 ⟨x, hx⟩
              exact this⟩,
            Prod.ext (eSub.apply_symm_apply p.1) (eSub.apply_symm_apply p.2)⟩)
      rw [hbij]
      have hpart : (Finset.univ.filter fun p :
            {Wq : LinSubspace F Vq (k - r) // (eR' R').carrier ≤ Wq.carrier} ×
            {Wq : LinSubspace F Vq (k - r) // (eR' R').carrier ≤ Wq.carrier} ↦
              restr p.1.1 = restr p.2.1) =
          Finset.univ.biUnion fun g : R.carrier → F ↦
            (Finset.univ.filter fun Wq : {Wq : LinSubspace F Vq (k - r) // (eR' R').carrier ≤
              Wq.carrier} ↦
              restr Wq.1 = g) ×ˢ
            (Finset.univ.filter fun Wq : {Wq : LinSubspace F Vq (k - r) // (eR' R').carrier ≤
              Wq.carrier} ↦
              restr Wq.1 = g) := by
        ext ⟨W₁, W₂⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_product]
        exact ⟨fun h ↦ ⟨restr W₁.1, rfl, h.symm⟩, fun ⟨_, h1, h2⟩ ↦ h1.trans h2.symm⟩
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun g _ ↦ by rw [Finset.card_product, sq]
      · intro g₁ _ g₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p h1 h2
        have h1' := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
        have h2' := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
        exact hne (h1'.symm.trans h2')
    have hcast : ((#(Finset.univ.filter fun p :
          {W : AffSubspace F (Fin n → F) k // R'.1.carrier ≤ W.carrier} ×
          {W : AffSubspace F (Fin n → F) k // R'.1.carrier ≤ W.carrier} ↦
            T.agreeOnSub R.carrier p.1.1 p.2.1 (R'.2.trans p.1.2) (R'.2.trans p.2.2)) : ℕ) : ℝ) =
        ((∑ g : R.carrier → F,
          (#(Finset.univ.filter fun Wq : {Wq : LinSubspace F Vq (k - r) // (eR' R').carrier ≤
            Wq.carrier} ↦
            restr Wq.1 = g)) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [Nat.cast_sum, Nat.cast_pow] using hcast
  have hvar_id : ∀ g : R.carrier → F,
      (∑ Rq : LinSubspace F Vq (r' - r), (avgDown (ind g) Rq) ^ 2) /
        (Fintype.card (LinSubspace F Vq (r' - r)) : ℝ) =
      (μ g) ^ 2 +
        (∑ Rq : LinSubspace F Vq (r' - r), (avgDown (fun Wq ↦ ind g Wq - μ g) Rq) ^ 2) /
          (Fintype.card (LinSubspace F Vq (r' - r)) : ℝ) := fun g ↦ by
    have hshift : ∀ Rq : LinSubspace F Vq (r' - r),
        avgDown (fun Wq ↦ ind g Wq - μ g) Rq = avgDown (ind g) Rq - μ g := fun Rq ↦ by
      rw [avgDown_eq, avgDown_eq, Finset.sum_sub_distrib, Finset.sum_const,
        ← Fintype.card_subtype,
        nsmul_eq_mul, sub_div]
      have hpos : (Fintype.card {W : LinSubspace F Vq (k - r) // Rq.carrier ≤
        W.carrier} : ℝ) ≠ 0 := by
        rw [card_linAbove_eq (by omega) Rq, hdimVq]
        exact_mod_cast Nat.ne_of_gt (card_linSubspace_pos (by rw [Module.finrank_fin_fun]; omega))
      rw [mul_div_cancel_left₀ _ hpos]
    have hmean : ∑ Rq : LinSubspace F Vq (r' - r), avgDown (fun Wq ↦ ind g Wq - μ g) Rq = 0 := by
      have hzero : ∑ Wq : LinSubspace F Vq (k - r), (ind g Wq - μ g) = 0 := by
        simp only [ind, μ, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, hcard_Vq_k]
        rw [mul_div_cancel₀ _ (by exact_mod_cast Nat.ne_of_gt hNkr_pos), sub_self]
      have habove_const : ∀ Rq : LinSubspace F Vq (r' - r),
          Fintype.card {Wq : LinSubspace F Vq (k - r) // Rq.carrier ≤ Wq.carrier} =
            N_k_above_r' := fun Rq ↦ by
        rw [card_linAbove_eq (by omega) Rq, hdimVq, show n - r - (r' - r) = n - r' by omega,
          show k - r - (r' - r) = k - r' by omega]
      simp_rw [avgDown_eq, habove_const, ← Finset.sum_div]
      rw [div_eq_zero_iff]; left
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      have hbelow_const : ∀ Wq : LinSubspace F Vq (k - r),
          #(Finset.univ.filter fun Rq : LinSubspace F Vq (r' - r) ↦ Rq.carrier ≤ Wq.carrier) =
            Fintype.card (LinSubspace F (Fin (k - r) → F) (r' - r)) := fun Wq ↦ by
        rw [← Fintype.card_subtype, Fintype.card_congr (linBelowEquiv Wq.carrier (r' - r))]
        exact card_linSubspace_eq_of_finrank_eq (by rw [Wq.finrank_eq, Module.finrank_fin_fun]) _
      have hinner : ∀ Wq : LinSubspace F Vq (k - r),
          (∑ Rq : LinSubspace F Vq (r' - r), if Rq.carrier ≤
            Wq.carrier then ind g Wq - μ g else 0) =
          (Fintype.card (LinSubspace F (Fin (k - r) → F) (r' - r)) : ℝ) * (ind g Wq - μ g) :=
            fun Wq ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, hbelow_const Wq, nsmul_eq_mul]
      simp_rw [hinner, ← Finset.mul_sum, hzero, mul_zero]
    have hexp : ∑ Rq : LinSubspace F Vq (r' - r), (avgDown (ind g) Rq) ^ 2 =
        (Fintype.card (LinSubspace F Vq (r' - r)) : ℝ) * (μ g) ^ 2 +
        ∑ Rq : LinSubspace F Vq (r' - r), (avgDown (fun Wq ↦ ind g Wq - μ g) Rq) ^ 2 := by
      have hpt : ∀ Rq : LinSubspace F Vq (r' - r),
          (avgDown (ind g) Rq) ^ 2 =
            (μ g) ^ 2 + 2 * μ g * avgDown (fun Wq ↦ ind g Wq - μ g) Rq +
              (avgDown (fun Wq ↦ ind g Wq - μ g) Rq) ^ 2 := fun Rq ↦ by
        rw [hshift Rq]; ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum, hmean, mul_zero, add_zero]
    rw [hexp, add_div,
      mul_div_cancel_left₀ _ (by rw [hcard_Vq_r']; exact_mod_cast Nat.ne_of_gt hNr'r_pos)]
  rw [htR_eq, hmidR_eq]
  constructor
  · refine Finset.sum_le_sum fun g _ ↦ ?_
    rw [hvar_id g]
    have : 0 ≤ (∑ Rq : LinSubspace F Vq (r' - r), (avgDown (fun Wq ↦ ind g Wq - μ g) Rq) ^ 2) /
        (Fintype.card (LinSubspace F Vq (r' - r)) : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
    linarith
  · calc
      ∑ g : R.carrier → F,
          (∑ Rq : LinSubspace F Vq (r' - r), (avgDown (ind g) Rq) ^ 2) /
            (Fintype.card (LinSubspace F Vq (r' - r)) : ℝ)
          = ∑ g : R.carrier → F, ((μ g) ^ 2 +
              (∑ Rq : LinSubspace F Vq (r' - r), (avgDown (fun Wq ↦ ind g Wq - μ g) Rq) ^ 2) /
                (Fintype.card (LinSubspace F Vq (r' - r)) : ℝ)) :=
            Finset.sum_congr rfl fun g _ ↦ hvar_id g
      _ ≤ ∑ g : R.carrier → F, ((μ g) ^ 2 + (1 / (q : ℝ)) ^ (k - r') * μ g) := by
            refine Finset.sum_le_sum fun g _ ↦ add_le_add le_rfl ?_
            have hzero : ∑ Wq : LinSubspace F Vq (k - r), (ind g Wq - μ g) = 0 := by
              simp only [ind, μ, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const,
                Finset.card_univ, nsmul_eq_mul, hcard_Vq_k]
              rw [mul_div_cancel₀ _ (by exact_mod_cast Nat.ne_of_gt hNkr_pos), sub_self]
            have hcon := grassmann_avgDown_sq_le (F := F) (V := Vq) (r := r' - r) (k := k - r)
              (by omega) (by rw [hdimVq]; omega) (fun Wq ↦ ind g Wq - μ g) hzero
            rw [show k - r - (r' - r) = k - r' by omega] at hcon
            have hvar_W : (∑ Wq : LinSubspace F Vq (k - r), (ind g Wq - μ g) ^ 2) /
                (Fintype.card (LinSubspace F Vq (k - r)) : ℝ) ≤ μ g := by
              have hpt : ∀ Wq : LinSubspace F Vq (k - r),
                  (ind g Wq - μ g) ^ 2 = ind g Wq * (1 - 2 * μ g) + (μ g) ^ 2 := fun Wq ↦ by
                dsimp only [ind]; split_ifs <;> ring
              simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
                Finset.card_univ, nsmul_eq_mul]
              have hind_sum : ∑ Wq : LinSubspace F Vq (k - r), ind g Wq =
                  (Fintype.card (LinSubspace F Vq (k - r)) : ℝ) * μ g := by
                simp only [ind, μ, Finset.sum_boole, hcard_Vq_k]
                rw [mul_div_cancel₀ _ (by exact_mod_cast Nat.ne_of_gt hNkr_pos)]
              rw [hind_sum, hcard_Vq_k]
              have hμnn : 0 ≤ (μ g) ^ 2 := sq_nonneg _
              have hrew : ((N_k_above_r : ℝ) * μ g * (1 - 2 * μ g) +
                    (N_k_above_r : ℝ) * (μ g) ^ 2) / (N_k_above_r : ℝ) =
                  μ g - (μ g) ^ 2 := by
                have hpos : (N_k_above_r : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hNkr_pos
                field_simp; ring
              linarith
            exact hcon.trans (mul_le_mul_of_nonneg_left hvar_W (by positivity))
      _ = (∑ g : R.carrier → F, (μ g) ^ 2) + (1 / (q : ℝ)) ^ (k - r') := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_μ, mul_one]

/-- Part B of `related_tests`: for a fixed `r'`-subspace `R'`, averaging `flagPairProb T R R'`
over all `r`-subspaces `R ≤ R'` stays between the `R'`-term of `agreementTestProb T r'` and that
term plus `d / q`. -/
private lemma related_tests_partB [Fintype F] {n k d r r' : ℕ} (hrr' : r < r') (hr'k : r' < k)
    (hkn : k < n) (T : SubspaceTable F n k d) (R' : AffSubspace F (Fin n → F) r')
    [Fintype {W : AffSubspace F (Fin n → F) k // R'.carrier ≤ W.carrier}]
    [Fintype {R : AffSubspace F (Fin n → F) r // R.carrier ≤ R'.carrier}]
    [DecidablePred fun p :
        {W : AffSubspace F (Fin n → F) k // R'.carrier ≤ W.carrier} ×
        {W : AffSubspace F (Fin n → F) k // R'.carrier ≤ W.carrier} ↦
        T.agreeOnSub R'.carrier p.1.1 p.2.1 p.1.2 p.2.2] :
    let q := Fintype.card F
    let N_r_below_r' := Fintype.card (AffSubspace F (Fin r' → F) r)
    let N_k_above_r' := Fintype.card (LinSubspace F (Fin (n - r') → F) (k - r'))
    let tR' := (#(Finset.univ.filter fun p :
        {W : AffSubspace F (Fin n → F) k // R'.carrier ≤ W.carrier} ×
        {W : AffSubspace F (Fin n → F) k // R'.carrier ≤ W.carrier} ↦
          T.agreeOnSub R'.carrier p.1.1 p.2.1 p.1.2 p.2.2) : ℝ) / ((N_k_above_r' : ℝ) ^ 2)
    tR' ≤ (∑ R : {R : AffSubspace F (Fin n → F) r // R.carrier ≤ R'.carrier},
        flagPairProb T R.1 R' R.2) / (N_r_below_r' : ℝ) ∧
    (∑ R : {R : AffSubspace F (Fin n → F) r // R.carrier ≤ R'.carrier},
        flagPairProb T R.1 R' R.2) / (N_r_below_r' : ℝ) ≤
      tR' + (d : ℝ) / (q : ℝ) := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  set N_r_below_r' := Fintype.card (AffSubspace F (Fin r' → F) r)
  set N_k_above_r' := Fintype.card (LinSubspace F (Fin (n - r') → F) (k - r'))
  have hNrr'_pos : 0 < N_r_below_r' := by
    dsimp only [N_r_below_r']; rw [card_affSubspace, Module.finrank_fin_fun]
    exact Nat.mul_pos (pow_pos (by omega) _)
      (card_linSubspace_pos (by rw [Module.finrank_fin_fun]; omega))
  have hNkr'_pos : 0 < N_k_above_r' :=
    card_linSubspace_pos (by rw [Module.finrank_fin_fun]; omega)
  dsimp only
  have hcardR' : Fintype.card {R : AffSubspace F (Fin n → F) r // R.carrier ≤ R'.carrier} =
      N_r_below_r' := card_affBelow_eq R'
  have hswap : (∑ R : {R : AffSubspace F (Fin n → F) r // R.carrier ≤ R'.carrier},
        flagPairProb T R.1 R' R.2) / (N_r_below_r' : ℝ) =
      (∑ p : {W : AffSubspace F (Fin n → F) k // R'.carrier ≤ W.carrier} ×
          {W : AffSubspace F (Fin n → F) k // R'.carrier ≤ W.carrier},
        (#(Finset.univ.filter fun R : {R : AffSubspace F (Fin n →
          F) r // R.carrier ≤ R'.carrier} ↦
            T.agreeOnSub R.1.carrier p.1.1 p.2.1 (R.2.trans p.1.2) (R.2.trans p.2.2)) : ℝ) /
          (N_r_below_r' : ℝ)) / ((N_k_above_r' : ℝ) ^ 2) := by
    unfold flagPairProb
    rw [← Finset.sum_div, div_div, mul_comm ((N_k_above_r' : ℝ) ^ 2), ← div_div]
    congr 1
    simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_comm, Finset.sum_div]
    convert rfl
  rw [hswap]
  have hpair_lo : ∀ p : {W : AffSubspace F (Fin n → F) k // R'.carrier ≤ W.carrier} ×
      {W : AffSubspace F (Fin n → F) k // R'.carrier ≤ W.carrier},
      (if T.agreeOnSub R'.carrier p.1.1 p.2.1 p.1.2 p.2.2 then (1 : ℝ) else 0) ≤
      (#(Finset.univ.filter fun R : {R : AffSubspace F (Fin n → F) r // R.carrier ≤ R'.carrier} ↦
          T.agreeOnSub R.1.carrier p.1.1 p.2.1 (R.2.trans p.1.2) (R.2.trans p.2.2)) : ℝ) /
        (N_r_below_r' : ℝ) := fun p ↦ by
    split_ifs with hag
    · have hall : (Finset.univ.filter fun R : {R : AffSubspace F (Fin n →
      F) r // R.carrier ≤ R'.carrier} ↦
          T.agreeOnSub R.1.carrier p.1.1 p.2.1 (R.2.trans p.1.2) (R.2.trans p.2.2)) =
            Finset.univ := by
        ext R; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact (agreeOnSub_iff T R.1.carrier _ _ _ _).mpr fun x hx ↦
          (agreeOnSub_iff T R'.carrier _ _ _ _).mp hag x (R.2 hx)
      rw [hall, Finset.card_univ, hcardR', div_self (by exact_mod_cast Nat.ne_of_gt hNrr'_pos)]
    · positivity
  have hpair_hi : ∀ p : {W : AffSubspace F (Fin n → F) k // R'.carrier ≤ W.carrier} ×
      {W : AffSubspace F (Fin n → F) k // R'.carrier ≤ W.carrier},
      (#(Finset.univ.filter fun R : {R : AffSubspace F (Fin n → F) r // R.carrier ≤ R'.carrier} ↦
          T.agreeOnSub R.1.carrier p.1.1 p.2.1 (R.2.trans p.1.2) (R.2.trans p.2.2)) : ℝ) /
        (N_r_below_r' : ℝ) ≤
      (if T.agreeOnSub R'.carrier p.1.1 p.2.1 p.1.2 p.2.2 then (1 : ℝ) else 0) +
        (d : ℝ) / (q : ℝ) := fun p ↦ by
    by_cases hag : T.agreeOnSub R'.carrier p.1.1 p.2.1 p.1.2 p.2.2
    · simp only [hag, ↓reduceIte]
      have hle1 : (#(Finset.univ.filter fun R : {R : AffSubspace F (Fin n →
        F) r // R.carrier ≤ R'.carrier} ↦
          T.agreeOnSub R.1.carrier p.1.1 p.2.1 (R.2.trans p.1.2) (R.2.trans p.2.2)) : ℝ) /
          (N_r_below_r' : ℝ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hNrr'_pos), ← hcardR']
        exact_mod_cast Finset.card_le_univ _
      linarith [show (0 : ℝ) ≤ (d : ℝ) / (q : ℝ) by positivity]
    · simp only [hag, ↓reduceIte, zero_add]
      set GoodR := Finset.univ.filter fun R : {R : AffSubspace F (Fin n →
        F) r // R.carrier ≤ R'.carrier} ↦
        T.agreeOnSub R.1.carrier p.1.1 p.2.1 (R.2.trans p.1.2) (R.2.trans p.2.2)
      set AgreeX := Finset.univ.filter fun x : R'.carrier ↦
        T.fn p.1.1 ⟨x.1, p.1.2 x.2⟩ = T.fn p.2.1 ⟨x.1, p.2.2 x.2⟩
      set degX := Fintype.card (LinSubspace F (Fin r' → F) r)
      have hdeg_x : ∀ x : R'.carrier,
          #(Finset.univ.filter fun R : {R : AffSubspace F (Fin n →
            F) r // R.carrier ≤ R'.carrier} ↦
            x.1 ∈ R.1.carrier) = degX := fun x ↦ by
        let eX : {R : {R : AffSubspace F (Fin n →
          F) r // R.carrier ≤ R'.carrier} // x.1 ∈ R.1.carrier} ≃
            {W : LinSubspace F (Fin n → F) r // W.carrier ≤ R'.carrier.direction} :=
          { toFun := fun R ↦ ⟨affThroughEquivLin x.1 r ⟨R.1.1, R.2⟩, by
              rw [affThroughEquivLin_carrier]; exact AffineSubspace.direction_le R.1.2⟩
            invFun := fun W ↦
              let R := (affThroughEquivLin x.1 r).symm W.1
              ⟨⟨R.1, by
                have hdir : R.1.carrier.direction = W.1.carrier := by
                  rw [← affThroughEquivLin_carrier R]
                  exact congrArg LinSubspace.carrier
                    ((affThroughEquivLin x.1 r).apply_symm_apply W.1)
                intro z hz
                rw [← AffineSubspace.mk'_eq R.2, AffineSubspace.mem_mk', hdir] at hz
                rw [← AffineSubspace.mk'_eq x.2, AffineSubspace.mem_mk']
                exact W.2 hz⟩, R.2⟩
            left_inv := fun R ↦ Subtype.ext (Subtype.ext (congrArg
              (fun D : {R' : AffSubspace F (Fin n → F) r // x.1 ∈ R'.carrier} ↦ D.1)
              ((affThroughEquivLin x.1 r).symm_apply_apply ⟨R.1.1, R.2⟩)))
            right_inv := fun W ↦ Subtype.ext ((affThroughEquivLin x.1 r).apply_symm_apply W.1) }
        rw [← Fintype.card_subtype, Fintype.card_congr eX,
          Fintype.card_congr (linBelowEquiv R'.carrier.direction r)]
        exact card_linSubspace_eq_of_finrank_eq
          (by rw [R'.direction_finrank_eq, Module.finrank_fin_fun]) r
      have htot_inc : N_r_below_r' * q ^ r = q ^ r' * degX := by
        dsimp only [N_r_below_r', degX]
        rw [card_affSubspace, Module.finrank_fin_fun]
        have hpow : q ^ (r' - r) * q ^ r = q ^ r' := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        calc
          q ^ (r' - r) * Fintype.card (LinSubspace F (Fin r' → F) r) * q ^ r
              = (q ^ (r' - r) * q ^ r) * Fintype.card (LinSubspace F (Fin r' → F) r) := by ring
          _ = q ^ r' * Fintype.card (LinSubspace F (Fin r' → F) r) := by rw [hpow]
      have hdouble : GoodR.card * q ^ r ≤ AgreeX.card * degX := by
        have h1 : GoodR.card * q ^ r =
            ∑ R ∈ GoodR, #(Finset.univ.filter fun x : R'.carrier ↦ x.1 ∈ R.1.carrier) := by
          have hpts : ∀ R ∈ GoodR,
              #(Finset.univ.filter fun x : R'.carrier ↦ x.1 ∈ R.1.carrier) = q ^ r := fun R _ ↦ by
            let ePts : {x : R'.carrier // x.1 ∈ R.1.carrier} ≃ R.1.carrier :=
              { toFun := fun x ↦ ⟨x.1.1, x.2⟩
                invFun := fun x ↦ ⟨⟨x.1, R.2 x.2⟩, x.2⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
            rw [← Fintype.card_subtype, Fintype.card_congr ePts]
            simpa [Nat.card_eq_fintype_card] using natCard_affSubspace_points R.1
          rw [Finset.sum_congr rfl hpts, Finset.sum_const, smul_eq_mul]
        have h2 : ∑ R ∈ GoodR, #(Finset.univ.filter fun x : R'.carrier ↦ x.1 ∈ R.1.carrier) =
            ∑ x ∈ AgreeX, #(GoodR.filter fun R ↦ x.1 ∈ R.1.carrier) := by
          have hsub : ∀ R ∈ GoodR,
              (Finset.univ.filter fun x : R'.carrier ↦ x.1 ∈ R.1.carrier) =
              AgreeX.filter fun x ↦ x.1 ∈ R.1.carrier := fun R hR ↦ by
            ext x; simp only [AgreeX, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun hx ↦ ⟨(agreeOnSub_iff T R.1.carrier _ _ _ _).mp
              (Finset.mem_filter.mp hR).2 x.1 hx, hx⟩, fun h ↦ h.2⟩
          rw [Finset.sum_congr rfl fun R hR ↦ congrArg Finset.card (hsub R hR)]
          simp_rw [Finset.card_filter]
          rw [Finset.sum_comm]
        have h3 : ∑ x ∈ AgreeX, #(GoodR.filter fun R ↦ x.1 ∈ R.1.carrier) ≤
          AgreeX.card * degX := by
          calc
            _ ≤ ∑ _x ∈ AgreeX, degX := Finset.sum_le_sum fun x _ ↦ by
                  rw [← hdeg_x x]
                  exact Finset.card_le_card fun R hR ↦ Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hR).2⟩
            _ = AgreeX.card * degX := by rw [Finset.sum_const, smul_eq_mul]
        omega
      have hsz : AgreeX.card * q ≤ d * q ^ r' := by
        have hne_fn : (fun x : R'.carrier ↦ T.fn p.1.1 ⟨x.1, p.1.2 x.2⟩) ≠
            (fun x : R'.carrier ↦ T.fn p.2.1 ⟨x.1, p.2.2 x.2⟩) := fun h ↦
          hag ((agreeOnSub_iff T R'.carrier _ _ _ _).mpr fun x hx ↦ congrFun h ⟨x, hx⟩)
        exact schwartz_zippel_affSubspace R' ((T.isDegLe p.1.1).mono_subspace p.1.2)
          ((T.isDegLe p.2.1).mono_subspace p.2.2) hne_fn
      rw [div_le_div_iff₀ (by exact_mod_cast hNrr'_pos) hqposR]
      have hnat : GoodR.card * q * (q ^ r * q ^ r') ≤ d * N_r_below_r' * (q ^ r * q ^ r') := by
        calc
          GoodR.card * q * (q ^ r * q ^ r')
              = (GoodR.card * q ^ r) * q * q ^ r' := by ring
          _ ≤ (AgreeX.card * degX) * q * q ^ r' :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hdouble)
          _ = (AgreeX.card * q) * (q ^ r' * degX) := by ring
          _ ≤ (d * q ^ r') * (N_r_below_r' * q ^ r) := by
                rw [← htot_inc]; exact Nat.mul_le_mul_right _ hsz
          _ = d * N_r_below_r' * (q ^ r * q ^ r') := by ring
      have hmul_pos : 0 < q ^ r * q ^ r' :=
        Nat.mul_pos (pow_pos (by omega) r) (pow_pos (by omega) r')
      exact_mod_cast Nat.le_of_mul_le_mul_right hnat hmul_pos
  have hcard_prod : Fintype.card ({W : AffSubspace F (Fin n → F) k // R'.carrier ≤ W.carrier} ×
      {W : AffSubspace F (Fin n → F) k // R'.carrier ≤ W.carrier}) = N_k_above_r' ^ 2 := by
    rw [Fintype.card_prod, card_affAbove_eq (by omega) R', sq]
  have hfilt_eq : (#(Finset.univ.filter fun p :
        {W : AffSubspace F (Fin n → F) k // R'.carrier ≤ W.carrier} ×
        {W : AffSubspace F (Fin n → F) k // R'.carrier ≤ W.carrier} ↦
          T.agreeOnSub R'.carrier p.1.1 p.2.1 p.1.2 p.2.2) : ℝ) =
      ∑ p : {W : AffSubspace F (Fin n → F) k // R'.carrier ≤ W.carrier} ×
          {W : AffSubspace F (Fin n → F) k // R'.carrier ≤ W.carrier},
        if T.agreeOnSub R'.carrier p.1.1 p.2.1 p.1.2 p.2.2 then (1 : ℝ) else 0 := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  constructor
  · refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    rw [hfilt_eq]
    exact Finset.sum_le_sum fun p _ ↦ hpair_lo p
  · calc
      _ ≤ (∑ p : {W : AffSubspace F (Fin n → F) k // R'.carrier ≤ W.carrier} ×
            {W : AffSubspace F (Fin n → F) k // R'.carrier ≤ W.carrier},
            ((if T.agreeOnSub R'.carrier p.1.1 p.2.1 p.1.2 p.2.2 then (1 : ℝ) else 0) +
              (d : ℝ) / (q : ℝ))) / ((N_k_above_r' : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ ↦ hpair_hi p) (sq_nonneg _)
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard_prod,
            nsmul_eq_mul, Nat.cast_pow, add_div,
            mul_div_cancel_left₀ _ (by exact_mod_cast pow_ne_zero 2 (Nat.ne_of_gt hNkr'_pos)),
            ← hfilt_eq]

/-- **Repaired Theorem `th: related tests` (`main4.tex:187-192`)**:
for any finite field `F`, `0 ≤ r < r' < k < n`, and degree-`≤ d` subspace table
`T : SubspaceTable F n k d`:
`agreementTestProb T r - (d : ℝ) / q ≤ agreementTestProb T r' ≤
  agreementTestProb T r + (1 / q) ^ (k - r')`. -/
theorem related_tests [Fintype F] {n k d r r' : ℕ} (hrr' : r < r') (hr'k : r' < k) (hkn : k < n)
    (T : SubspaceTable F n k d) :
    agreementTestProb T r - (d : ℝ) / (Fintype.card F : ℝ) ≤ agreementTestProb T r' ∧
    agreementTestProb T r' ≤
      agreementTestProb T r + (1 / (Fintype.card F : ℝ)) ^ (k - r') := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  set Nr := Fintype.card (AffSubspace F (Fin n → F) r)
  set Nr' := Fintype.card (AffSubspace F (Fin n → F) r')
  set N_r'_above_r := Fintype.card (LinSubspace F (Fin (n - r) → F) (r' - r))
  set N_r_below_r' := Fintype.card (AffSubspace F (Fin r' → F) r)
  have hNr_pos : 0 < Nr := by
    dsimp only [Nr]; rw [card_affSubspace, Module.finrank_fin_fun]
    exact Nat.mul_pos (pow_pos (by omega) _)
      (card_linSubspace_pos (by rw [Module.finrank_fin_fun]; omega))
  have hNr'_pos : 0 < Nr' := by
    dsimp only [Nr']; rw [card_affSubspace, Module.finrank_fin_fun]
    exact Nat.mul_pos (pow_pos (by omega) _)
      (card_linSubspace_pos (by rw [Module.finrank_fin_fun]; omega))
  have hflag_card : (Nr : ℝ) * (N_r'_above_r : ℝ) = (Nr' : ℝ) * (N_r_below_r' : ℝ) := by
    have hnat : Nr * N_r'_above_r = Nr' * N_r_below_r' := by
      have h1 : ∑ R : AffSubspace F (Fin n → F) r,
            #(Finset.univ.filter fun R' : AffSubspace F (Fin n → F) r' ↦ R.carrier ≤ R'.carrier) =
          Nr * N_r'_above_r := by
        have hd : ∀ R : AffSubspace F (Fin n → F) r,
            #(Finset.univ.filter fun R' : AffSubspace F (Fin n → F) r' ↦ R.carrier ≤ R'.carrier) =
              N_r'_above_r := fun R ↦ by
          rw [← Fintype.card_subtype]; exact card_affAbove_eq (by omega) R
        rw [Finset.sum_congr rfl fun R _ ↦ hd R, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have h2 : ∑ R' : AffSubspace F (Fin n → F) r',
            #(Finset.univ.filter fun R : AffSubspace F (Fin n → F) r ↦ R.carrier ≤ R'.carrier) =
          Nr' * N_r_below_r' := by
        have hd : ∀ R' : AffSubspace F (Fin n → F) r',
            #(Finset.univ.filter fun R : AffSubspace F (Fin n → F) r ↦ R.carrier ≤ R'.carrier) =
              N_r_below_r' := fun R' ↦ by
          rw [← Fintype.card_subtype]; exact card_affBelow_eq R'
        rw [Finset.sum_congr rfl fun R' _ ↦ hd R', Finset.sum_const, Finset.card_univ, smul_eq_mul]
      rw [← h1, ← h2]; simp_rw [Finset.card_filter]; exact Finset.sum_comm
    exact_mod_cast hnat
  set midProb : ℝ :=
    (∑ R : AffSubspace F (Fin n → F) r,
      (∑ R' : {R' : AffSubspace F (Fin n → F) r' // R.carrier ≤ R'.carrier},
        flagPairProb T R R'.1 R'.2) / (N_r'_above_r : ℝ)) / (Nr : ℝ)
  have hmid_R' : midProb =
      (∑ R' : AffSubspace F (Fin n → F) r',
        (∑ R : {R : AffSubspace F (Fin n → F) r // R.carrier ≤ R'.carrier},
          flagPairProb T R.1 R' R.2) / (N_r_below_r' : ℝ)) / (Nr' : ℝ) := by
    dsimp only [midProb]
    rw [← Finset.sum_div, div_div, ← Finset.sum_div, div_div, mul_comm (N_r'_above_r : ℝ),
      mul_comm (N_r_below_r' : ℝ), hflag_card]
    congr 1
    have hL : (∑ R : AffSubspace F (Fin n → F) r,
          ∑ R' : {R' : AffSubspace F (Fin n → F) r' // R.carrier ≤ R'.carrier},
            flagPairProb T R R'.1 R'.2) =
        ∑ R : AffSubspace F (Fin n → F) r, ∑ R' : AffSubspace F (Fin n → F) r',
          if h : R.carrier ≤ R'.carrier then flagPairProb T R R' h else 0 := by
      refine Finset.sum_congr rfl fun R _ ↦ ?_
      rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_bij (fun R' _ ↦ ⟨R'.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, R'.2⟩⟩)
        (fun _ _ ↦ Finset.mem_attach _ _)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg
          (fun x : {x // x ∈ Finset.univ.filter fun R' : AffSubspace F (Fin n → F) r' ↦
            R.carrier ≤ R'.carrier} ↦ x.1) h))
        (fun R' _ ↦ ⟨⟨R'.1, (Finset.mem_filter.mp R'.2).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
        (fun _ _ ↦ rfl)
    have hR : (∑ R' : AffSubspace F (Fin n → F) r',
          ∑ R : {R : AffSubspace F (Fin n → F) r // R.carrier ≤ R'.carrier},
            flagPairProb T R.1 R' R.2) =
        ∑ R' : AffSubspace F (Fin n → F) r', ∑ R : AffSubspace F (Fin n → F) r,
          if h : R.carrier ≤ R'.carrier then flagPairProb T R R' h else 0 := by
      refine Finset.sum_congr rfl fun R' _ ↦ ?_
      rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_bij (fun R _ ↦ ⟨R.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, R.2⟩⟩)
        (fun _ _ ↦ Finset.mem_attach _ _)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg
          (fun x : {x // x ∈ Finset.univ.filter fun R : AffSubspace F (Fin n → F) r ↦
            R.carrier ≤ R'.carrier} ↦ x.1) h))
        (fun R _ ↦ ⟨⟨R.1, (Finset.mem_filter.mp R.2).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hL, hR, Finset.sum_comm]
  have hmid_ge_r : agreementTestProb T r ≤ midProb := by
    rw [agreementTestProb_eq]
    dsimp only [midProb]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun R _ ↦ ?_) (Nat.cast_nonneg _)
    rw [card_affAbove_eq (by omega) R]
    exact (related_tests_partA hrr' hr'k hkn T R).1
  have hmid_le_r : midProb ≤ agreementTestProb T r + (1 / (q : ℝ)) ^ (k - r') := by
    rw [agreementTestProb_eq]
    dsimp only [midProb]
    calc
      _ ≤ (∑ R : AffSubspace F (Fin n → F) r,
            ((#(Finset.univ.filter fun p :
                {W : AffSubspace F (Fin n → F) k // R.carrier ≤ W.carrier} ×
                {W : AffSubspace F (Fin n → F) k // R.carrier ≤ W.carrier} ↦
                  T.agreeOnSub R.carrier p.1.1 p.2.1 p.1.2 p.2.2) : ℝ) /
                ((Fintype.card {W : AffSubspace F (Fin n →
                  F) k // R.carrier ≤ W.carrier} : ℝ) ^ 2) +
              (1 / (q : ℝ)) ^ (k - r'))) / (Nr : ℝ) := by
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun R _ ↦ ?_) (Nat.cast_nonneg _)
          rw [card_affAbove_eq (by omega) R]
          exact (related_tests_partA hrr' hr'k hkn T R).2
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_div,
            mul_div_cancel_left₀ _ (by exact_mod_cast Nat.ne_of_gt hNr_pos)]
  have hmid_ge_r' : agreementTestProb T r' ≤ midProb := by
    rw [agreementTestProb_eq, hmid_R']
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun R' _ ↦ ?_) (Nat.cast_nonneg _)
    rw [card_affAbove_eq (by omega) R']
    exact (related_tests_partB hrr' hr'k hkn T R').1
  have hmid_le_r' : midProb ≤ agreementTestProb T r' + (d : ℝ) / (q : ℝ) := by
    rw [agreementTestProb_eq, hmid_R']
    calc
      _ ≤ (∑ R' : AffSubspace F (Fin n → F) r',
            ((#(Finset.univ.filter fun p :
                {W : AffSubspace F (Fin n → F) k // R'.carrier ≤ W.carrier} ×
                {W : AffSubspace F (Fin n → F) k // R'.carrier ≤ W.carrier} ↦
                  T.agreeOnSub R'.carrier p.1.1 p.2.1 p.1.2 p.2.2) : ℝ) /
                ((Fintype.card {W : AffSubspace F (Fin n →
                  F) k // R'.carrier ≤ W.carrier} : ℝ) ^ 2) +
              (d : ℝ) / (q : ℝ))) / (Nr' : ℝ) := by
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun R' _ ↦ ?_) (Nat.cast_nonneg _)
          rw [card_affAbove_eq (by omega) R']
          exact (related_tests_partB hrr' hr'k hkn T R').2
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_div,
            mul_div_cancel_left₀ _ (by exact_mod_cast Nat.ne_of_gt hNr'_pos)]
  exact ⟨by linarith, hmid_ge_r'.trans hmid_le_r⟩

end RelatedTestsSection

end Papers.arxiv_2211_09341
