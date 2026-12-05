module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhibhav Garg, Rafael Oliveira, Akash
   Sengupta, "Robust Radical Sylvester-Gallai Theorem for Quadratics", arXiv:2203.05532,
   https://arxiv.org/abs/2203.05532. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05532.Partition

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Controlling `F_deg` (`fdeg.tex`, §5.3)

Formalizes Subsection 5.3 (`fdeg.tex`) of `arXiv:2203.05532` entirely on standard Lean axioms (`0`
megatheorems):

* **Proposition**: `fdeg_same_lin_control`.
* **Proposition**: `fdeg_non_radical_control`.
* **Remark**: `tauSet`, `Gdeg`, `FdegRel`, and
  `Gdeg_spec`.
* **Lemma**: `aux_control_FDeg`.
* **Lemma**: `control_FDeg`.
-/

public section

noncomputable section

universe u v

namespace Papers.arxiv_2203_05532

open MvPolynomial PaperLib Module

section DegSubsets

/-- Forms `Q ∈ FDeg F ε` sharing `linSpace Q` with at least `ε^2 m / 100` other forms in `F`
(`\cN` in `fdeg.tex:7`). -/
@[expose]
def FDegSameLin {σ K : Type*} [Field K] (F : Finset (MvPolynomial σ K)) (ε : ℝ) :
    Finset (MvPolynomial σ K) := by
  classical
  exact (FDeg F ε).filter fun Q ↦
    ε ^ 2 * (F.card : ℝ) / 100 ≤ (((F.erase Q).filter fun P ↦ linSpace P = linSpace Q).card : ℝ)

/-- Forms `Q ∈ FDeg F ε` for which `(Q, x)` fails to be radical for at least `ε m / 3` linear
forms `x ∈ F1Rel F Q` (`\cM` in `fdeg.tex:28`). -/
@[expose]
def FDegNonRad {σ K : Type*} [Field K] (F : Finset (MvPolynomial σ K)) (ε : ℝ) :
    Finset (MvPolynomial σ K) := by
  classical
  exact (FDeg F ε).filter fun Q ↦
    ε * (F.card : ℝ) / 3 ≤
      (((F1Rel F Q).filter fun x ↦ ¬ (Ideal.span ({Q,
        x} : Set (MvPolynomial σ K))).IsRadical).card :
        ℝ)

/-- Remainder subset `\cR = FDeg \ (M ∪ N)` (`fdeg.tex:49-54`). -/
@[expose]
def FDegRem {σ K : Type*} [Field K] (F : Finset (MvPolynomial σ K)) (ε : ℝ) :
    Finset (MvPolynomial σ K) := by
  classical
  exact FDeg F ε \ (FDegNonRad F ε ∪ FDegSameLin F ε)

/-- Every element of `FDegRem F ε` belongs to `F2 F`. -/
theorem mem_F2_of_mem_FDegRem {σ K : Type*} [Field K] {F : Finset (MvPolynomial σ K)}
    {ε : ℝ} {P : MvPolynomial σ K} (hP : P ∈ FDegRem F ε) : P ∈ F2 F := by
  classical
  simp only [FDegRem, Finset.mem_sdiff] at hP
  exact mem_F2_of_mem_FDeg hP.1

/-- Set `\tau(P)` of pairs `(Q, x) ∈ F_2 × F_1(P)` with `Q ∈ (P, x)` and `(P, x)` radical
(`fdeg.tex:61`). -/
@[expose]
def tauSet {σ K : Type*} [CommRing K] (F : Finset (MvPolynomial σ K)) (P : MvPolynomial σ K) :
    Finset (MvPolynomial σ K × MvPolynomial σ K) := by
  classical
  exact (F2 F ×ˢ F1Rel F P).filter fun qx ↦
    qx.1 ∈ Ideal.span ({P, qx.2} : Set (MvPolynomial σ K)) ∧
      (Ideal.span ({P, qx.2} : Set (MvPolynomial σ K))).IsRadical

/-- Helper: if `P, Q ∈ F` (`P ≠ Q`) with `Q ∈ F_2` satisfy `linSpace P = linSpace Q`, then
`quadRank Q ≤ 4` (so `linSpace Q = linSpaceOld Q ≤ S_1` and `finrank (linSpace Q) ≤ 8`). -/
theorem quadRank_le_four_of_linSpace_eq_other {σ K : Type*} [Field K] {δ : ℝ}
    {F : Finset (MvPolynomial σ K)} (hcfg : IsDeltaRadSG2Config δ F)
    {P Q : MvPolynomial σ K} (hPF : P ∈ F) (hQF : Q ∈ F) (hPQ : P ≠ Q)
    (hQq : Q ∈ quadForms σ K) (heq : linSpace P = linSpace Q) :
    quadRank Q ≤ 4 ∧ linSpace Q = linSpaceOld Q ∧ linSpace Q ≤ linearForms σ K ∧
      Module.Finite K (linSpace Q) ∧ Module.finrank K (linSpace Q) ≤ 8 := by
  have hQ0 : Q ≠ 0 := ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 Q hQF).ne_zero
  have hP0 : P ≠ 0 := ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 P hPF).ne_zero
  have hrk : quadRank Q ≤ 4 := by
    by_contra hgt
    have hLQ : linSpace Q = K ∙ Q := by
      rw [linSpace_of_mem_quadForms hQq]
      simp only [show 5 ≤ quadRank Q by omega, ↓reduceIte]
    rcases (isDeltaRadSG2Config_iff.mp hcfg).2.2.2.1 P hPF with hP1 | hP2
    · have hLP : linSpace P = K ∙ P := linSpace_of_mem_linearForms hP1
      have hPQ_sp : P ∈ K ∙ Q := by
        rw [← hLQ, ← heq, hLP]; exact Submodule.mem_span_singleton_self P
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hPQ_sp
      have hP2' : P ∈ quadForms σ K := hc ▸ Submodule.smul_mem _ c hQq
      have hm : P ∈ linearForms σ K ⊓ quadForms σ K := ⟨hP1, hP2'⟩
      rw [linearForms_inf_quadForms, Submodule.mem_bot] at hm
      exact hP0 hm
    · by_cases hrkP : quadRank P ≤ 4
      · have hLP : linSpace P = linSpaceOld P := by
          rw [linSpace_of_mem_quadForms hP2]
          simp only [show ¬ 5 ≤ quadRank P by omega, ↓reduceIte]
        have hQ_lin : Q ∈ linearForms σ K :=
          linSpaceOld_le_linearForms hP2 (hLP ▸ heq ▸ hLQ ▸ Submodule.mem_span_singleton_self Q)
        have hm : Q ∈ linearForms σ K ⊓ quadForms σ K := ⟨hQ_lin, hQq⟩
        rw [linearForms_inf_quadForms, Submodule.mem_bot] at hm
        exact hQ0 hm
      · have hLP : linSpace P = K ∙ P := by
          rw [linSpace_of_mem_quadForms hP2]
          simp only [show 5 ≤ quadRank P by omega, ↓reduceIte]
        have hPQ_sp : P ∈ K ∙ Q := by
          rw [← hLQ, ← heq, hLP]; exact Submodule.mem_span_singleton_self P
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hPQ_sp
        have hind := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg hQF hPF hPQ.symm
        exact (linearIndependent_pair_iff_not_proportional hQ0).mp hind c hc.symm
  have hLQ : linSpace Q = linSpaceOld Q := by
    rw [linSpace_of_mem_quadForms hQq]
    simp only [show ¬ 5 ≤ quadRank Q by omega, ↓reduceIte]
  have hlin : linSpace Q ≤ linearForms σ K := hLQ ▸ linSpaceOld_le_linearForms hQq
  have hfin : Module.Finite K (linSpace Q) := hLQ ▸ finiteDimensional_linSpaceOld hQq
  have hdim : Module.finrank K (linSpace Q) ≤ 8 := by
    rw [hLQ]; exact (finrank_linSpaceOld_le hQq).trans (by omega)
  exact ⟨hrk, hLQ, hlin, hfin, hdim⟩

/-- **Proposition (, `fdeg.tex:6-25`)**:
there exists a finite-dimensional subspace `W ≤ S_1` of dimension at most `80000 / δ ^ 2` such that
`FDegSameLin F (δ / 10) ⊆ Algebra.adjoin K W`. -/
theorem fdeg_same_lin_control {σ K : Type*} [Field K] {δ : ℝ} {F : Finset (MvPolynomial σ K)}
    (hcfg : IsDeltaRadSG2Config δ F) :
    ∃ W : Submodule K (MvPolynomial σ K),
      W ≤ linearForms σ K ∧ Module.Finite K W ∧
      (Module.finrank K W : ℝ) ≤ 80000 / δ ^ 2 ∧
      ∀ Q ∈ FDegSameLin F (δ / 10), Q ∈ Algebra.adjoin K (W : Set (MvPolynomial σ K)) := by
  classical
  set ε := δ / 10
  have hδ0 : 0 < δ := (isDeltaRadSG2Config_iff.mp hcfg).1
  have hε0 : 0 < ε := by positivity
  let N := FDegSameLin F ε
  let Nset : MvPolynomial σ K → Finset (MvPolynomial σ K) := fun Q ↦
    F.filter fun P ↦ linSpace P = linSpace Q
  by_cases hF0 : F.card = 0
  · refine ⟨⊥, bot_le, inferInstance,
      by simp only [finrank_bot, CharP.cast_eq_zero]; positivity, fun Q hQ ↦ ?_⟩
    have hQF : Q ∈ F :=
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hQ).1).1).1).1
    rw [Finset.card_eq_zero.mp hF0] at hQF
    exact (Finset.notMem_empty _ hQF).elim
  · have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hF0)
    have hN_info : ∀ Q ∈ N,
        linSpace Q ≤ linearForms σ K ∧ Module.Finite K (linSpace Q) ∧
          Module.finrank K (linSpace Q) ≤ 8 ∧
          ε ^ 2 * (F.card : ℝ) / 100 ≤ ((Nset Q).card : ℝ) := by
      intro Q hQ
      have hQF2 : Q ∈ F2 F :=
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1).1
      have hQF : Q ∈ F := (Finset.mem_filter.mp hQF2).1
      have hQq : Q ∈ quadForms σ K := (Finset.mem_filter.mp hQF2).2
      have hcard_ge : ε ^ 2 * (F.card : ℝ) / 100 ≤
          (((F.erase Q).filter fun P ↦ linSpace P = linSpace Q).card : ℝ) :=
        (Finset.mem_filter.mp hQ).2
      have hpos : (0 : ℝ) < (((F.erase Q).filter fun P ↦ linSpace P = linSpace Q).card : ℝ) :=
        lt_of_lt_of_le (by positivity) hcard_ge
      obtain ⟨P, hP⟩ := Finset.card_pos.mp (by exact_mod_cast hpos)
      have hP1 := Finset.mem_filter.mp hP
      have hP2 := Finset.mem_erase.mp hP1.1
      have hi := quadRank_le_four_of_linSpace_eq_other hcfg hP2.2 hQF hP2.1 hQq hP1.2
      have hsub : (F.erase Q).filter (fun P ↦ linSpace P = linSpace Q) ⊆ Nset Q := by
        intro R hR
        have hR' := Finset.mem_filter.mp hR
        exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hR'.1).2, hR'.2⟩
      exact ⟨hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2,
        hcard_ge.trans (by exact_mod_cast Finset.card_le_card hsub)⟩
    have hstep : ∀ k : ℕ, ∃ (A : Finset (MvPolynomial σ K)),
        A ⊆ N ∧ A.card ≤ k ∧
        (∀ Q₁ ∈ A, ∀ Q₂ ∈ A, Q₁ ≠ Q₂ → Disjoint (Nset Q₁) (Nset Q₂)) ∧
        (A.card = k ∨
          ∀ Q ∈ N, Q ∈ Algebra.adjoin K
            ((A.sup fun R ↦ linSpace R : Submodule K (MvPolynomial σ K)) : Set _)) := by
      intro k
      induction k with
      | zero => exact ⟨∅, Finset.empty_subset _, by simp, by simp, Or.inl rfl⟩
      | succ k ih =>
        obtain ⟨A, hAN, hAcard, hdisj, hdone⟩ := ih
        rcases hdone with hAk | hall
        · let W := A.sup fun R ↦ linSpace R
          by_cases hcov : ∀ Q ∈ N, Q ∈ Algebra.adjoin K (W : Set (MvPolynomial σ K))
          · exact ⟨A, hAN, by omega, hdisj, Or.inr hcov⟩
          · push Not at hcov
            obtain ⟨Q, hQN, hQ_not⟩ := hcov
            have hQ_notA : Q ∉ A := by
              intro hQA
              have hQF2 : Q ∈ F2 F :=
                (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hQN).1).1).1
              have hle : linSpace Q ≤ W := Finset.le_sup (f := fun R ↦ linSpace R) hQA
              exact hQ_not (Algebra.adjoin_mono hle
                (mem_adjoin_linSpace (Finset.mem_filter.mp hQF2).2))
            have hQ_disj : ∀ R ∈ A, Disjoint (Nset Q) (Nset R) := by
              intro R hRA
              rw [Finset.disjoint_left]
              intro P hPQ hPR
              have h1 := (Finset.mem_filter.mp hPQ).2
              have h2 := (Finset.mem_filter.mp hPR).2
              have hleq : linSpace Q = linSpace R := h1.symm.trans h2
              have hQF2 : Q ∈ F2 F :=
                (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hQN).1).1).1
              have hle : linSpace Q ≤ W := hleq ▸ Finset.le_sup (f := fun S ↦ linSpace S) hRA
              exact hQ_not (Algebra.adjoin_mono hle
                (mem_adjoin_linSpace (Finset.mem_filter.mp hQF2).2))
            refine ⟨insert Q A, Finset.insert_subset hQN hAN,
              by rw [Finset.card_insert_of_notMem hQ_notA]; omega, ?_,
              Or.inl (by rw [Finset.card_insert_of_notMem hQ_notA, hAk])⟩
            intro Q₁ hQ₁ Q₂ hQ₂ h12
            rcases Finset.mem_insert.mp hQ₁ with rfl | h1A <;>
              rcases Finset.mem_insert.mp hQ₂ with rfl | h2A
            · exact (h12 rfl).elim
            · exact hQ_disj Q₂ h2A
            · exact (hQ_disj Q₁ h1A).symm
            · exact hdisj Q₁ h1A Q₂ h2A h12
        · exact ⟨A, hAN, by omega, hdisj, Or.inr hall⟩
    let K_lim : ℕ := Nat.floor (100 / ε ^ 2) + 1
    obtain ⟨A, hAN, hAcard, hdisj, hdone⟩ := hstep K_lim
    have hA_le_floor : (A.card : ℝ) ≤ 100 / ε ^ 2 := by
      have hbi_sub : A.biUnion Nset ⊆ F := by
        intro P hP
        obtain ⟨Q, -, hPQ⟩ := Finset.mem_biUnion.mp hP
        exact (Finset.mem_filter.mp hPQ).1
      have hcard_eq : (A.biUnion Nset).card = ∑ Q ∈ A, (Nset Q).card :=
        Finset.card_biUnion (fun Q₁ h1 Q₂ h2 h12 ↦ hdisj Q₁ h1 Q₂ h2 h12)
      have hsum_le : (∑ Q ∈ A, ((Nset Q).card : ℝ)) ≤ (F.card : ℝ) := by
        have h1 : (∑ Q ∈ A, (Nset Q).card) ≤ F.card := hcard_eq ▸ Finset.card_le_card hbi_sub
        exact_mod_cast h1
      have hsum_ge : (A.card : ℝ) * (ε ^ 2 * (F.card : ℝ) / 100) ≤
          ∑ Q ∈ A, ((Nset Q).card : ℝ) := by
        calc
          (A.card : ℝ) * (ε ^ 2 * (F.card : ℝ) / 100) =
              ∑ _Q ∈ A, (ε ^ 2 * (F.card : ℝ) / 100) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ Q ∈ A, ((Nset Q).card : ℝ) :=
            Finset.sum_le_sum fun Q hQ ↦ (hN_info Q (hAN hQ)).2.2.2
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < ε ^ 2)]
      nlinarith
    have hall : ∀ Q ∈ N, Q ∈ Algebra.adjoin K
        ((A.sup fun R ↦ linSpace R : Submodule K (MvPolynomial σ K)) : Set _) := by
      rcases hdone with hAk | hall
      · exfalso
        have hgt : 100 / ε ^ 2 < (K_lim : ℝ) := by
          dsimp only [K_lim]; push_cast; exact Nat.lt_floor_add_one (100 / ε ^ 2)
        have : (A.card : ℝ) = (K_lim : ℝ) := by exact_mod_cast hAk
        linarith
      · exact hall
    let W := A.sup fun R ↦ linSpace R
    have hW_lin : W ≤ linearForms σ K := Finset.sup_le fun Q hQ ↦ (hN_info Q (hAN hQ)).1
    have hW_fin_dim : Module.Finite K W ∧ Module.finrank K W ≤ 8 * A.card := by
      have h := fin_sup_finite_and_finrank_le A (fun R ↦ linSpace R) 8
        (fun Q hQ ↦ ⟨(hN_info Q (hAN hQ)).2.1, (hN_info Q (hAN hQ)).2.2.1⟩)
      exact ⟨h.1, h.2.trans (by rw [mul_comm])⟩
    refine ⟨W, hW_lin, hW_fin_dim.1, ?_, hall⟩
    have hdim_r : (Module.finrank K W : ℝ) ≤ 8 * (A.card : ℝ) := by exact_mod_cast hW_fin_dim.2
    have h80000 : 8 * (100 / ε ^ 2) = 80000 / δ ^ 2 := by dsimp only [ε]; field_simp; ring
    linarith

/-- **Proposition (, `fdeg.tex:27-47`)**:
assuming `72 < (δ / 10) ^ 2 * F.card`, there exists a finite-dimensional subspace `U ≤ S_1` of
dimension at most `180 / δ` (in particular `≤ 480 / δ`) such that
`FDegNonRad F (δ / 10) ⊆ Algebra.adjoin K U`. -/
theorem fdeg_non_radical_control {σ K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {δ : ℝ} {F : Finset (MvPolynomial σ K)} (hcfg : IsDeltaRadSG2Config δ F)
    (hm : 72 < (δ / 10) ^ 2 * (F.card : ℝ)) :
    ∃ U : Submodule K (MvPolynomial σ K),
      U ≤ linearForms σ K ∧ Module.Finite K U ∧
      (Module.finrank K U : ℝ) ≤ 180 / δ ∧
      ∀ Q ∈ FDegNonRad F (δ / 10), Q ∈ Algebra.adjoin K (U : Set (MvPolynomial σ K)) := by
  classical
  set ε := δ / 10
  have hδ0 : 0 < δ := (isDeltaRadSG2Config_iff.mp hcfg).1
  have hδ1 : δ ≤ 1 := (isDeltaRadSG2Config_iff.mp hcfg).2.1
  have hε0 : 0 < ε := by positivity
  let M := FDegNonRad F ε
  let e := M.equivFin.symm
  let S : Fin M.card → Finset (MvPolynomial σ K) := fun i ↦
    (F1Rel F (e i).1).filter fun x ↦ ¬ (Ideal.span ({(e i).1,
      x} : Set (MvPolynomial σ K))).IsRadical
  have hU_le : (F1 F).card ≤ F.card := Finset.card_filter_le _ _
  have hSU : ∀ i, S i ⊆ F1 F := fun i x hx ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  have hS_ge : ∀ i, (ε / 3) * (F.card : ℝ) ≤ ((S i).card : ℝ) := fun i ↦ by
    have h1 := (Finset.mem_filter.mp (e i).2).2
    dsimp only [S]
    linarith
  obtain ⟨H, hHcard, -, hHpair⟩ := exists_basic_cover (F1 F) hU_le (by positivity)
    (by dsimp only [ε]; linarith) S hSU hS_ge
  have hM_info : ∀ i : Fin M.card,
      quadRank (e i).1 = 2 ∧ Module.finrank K (linSpace (e i).1) = 3 ∧
        linSpace (e i).1 ≤ linearForms σ K ∧ Module.Finite K (linSpace (e i).1) := by
    intro i
    have hQF2 : (e i).1 ∈ F2 F :=
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (e i).2).1).1).1
    have hQF : (e i).1 ∈ F := (Finset.mem_filter.mp hQF2).1
    have hQq : (e i).1 ∈ quadForms σ K := (Finset.mem_filter.mp hQF2).2
    have hQirr : Irreducible (e i).1 := (isDeltaRadSG2Config_iff.mp hcfg).2.2.1 (e i).1 hQF
    have hFpos : (0 : ℝ) < (F.card : ℝ) := by
      by_contra hle; push Not at hle
      have h0 : (F.card : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
      rw [h0, mul_zero] at hm; linarith
    have hpos : (0 : ℝ) < ((S i).card : ℝ) := lt_of_lt_of_le (by positivity) (hS_ge i)
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by exact_mod_cast hpos)
    have hx_lin : x ∈ linearForms σ K := (Finset.mem_filter.mp (hSU i hx)).2
    have hx_nr := (Finset.mem_filter.mp hx).2
    have h1 := (irreducible_quad_not_isRadical_span_pair hQq hQirr).1 ⟨x, hx_lin, hx_nr⟩
    have hLQ : linSpace (e i).1 = linSpaceOld (e i).1 := by
      rw [linSpace_of_mem_quadForms hQq, h1.1]; simp
    exact ⟨h1.1, h1.2.1, hLQ ▸ linSpaceOld_le_linearForms hQq,
      hLQ ▸ finiteDimensional_linSpaceOld hQq⟩
  let U := H.sup fun j ↦ linSpace (e j).1
  have hU_lin : U ≤ linearForms σ K := Finset.sup_le fun j _ ↦ (hM_info j).2.2.1
  have hU_fin_dim : Module.Finite K U ∧ Module.finrank K U ≤ 3 * H.card := by
    have h := fin_sup_finite_and_finrank_le H (fun j ↦ linSpace (e j).1) 3
      (fun j _ ↦ ⟨(hM_info j).2.2.2, (hM_info j).2.1.le⟩)
    exact ⟨h.1, h.2.trans (by rw [mul_comm])⟩
  refine ⟨U, hU_lin, hU_fin_dim.1, ?_, fun Q hQ ↦ ?_⟩
  · have hdim_r : (Module.finrank K U : ℝ) ≤ 3 * (H.card : ℝ) := by exact_mod_cast hU_fin_dim.2
    have h180 : 3 * (2 / (ε / 3)) = 180 / δ := by dsimp only [ε]; field_simp; ring
    linarith
  · let i : Fin M.card := M.equivFin ⟨Q, hQ⟩
    have hi_eq : (e i).1 = Q := congrArg Subtype.val (M.equivFin.symm_apply_apply ⟨Q, hQ⟩)
    obtain ⟨j, hjH, hcard_ge⟩ := hHpair i
    have hgt2 : (2 : ℝ) < ((S i ∩ S j).card : ℝ) := by
      have h1 : (2 : ℝ) < (ε / 3) ^ 2 * (F.card : ℝ) / 4 := by
        dsimp only [ε] at hm ⊢; linarith
      linarith
    have hge3 : 3 ≤ (S i ∩ S j).card := by
      have h2 : 2 < (S i ∩ S j).card := by exact_mod_cast hgt2
      omega
    obtain ⟨x₁, hx₁, hx1_card⟩ : ∃ x₁ ∈ S i ∩ S j, 2 ≤ ((S i ∩ S j).erase x₁).card := by
      obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < (S i ∩ S j).card)
      exact ⟨x₁, hx₁, by rw [Finset.card_erase_of_mem hx₁]; omega⟩
    obtain ⟨x₂, hx₂, x₃, hx₃, h23⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < ((S i ∩ S j).erase x₁).card)
    have h12 : x₁ ≠ x₂ := (Finset.mem_erase.mp hx₂).1.symm
    have h13 : x₁ ≠ x₃ := (Finset.mem_erase.mp hx₃).1.symm
    have hx₂' : x₂ ∈ S i ∩ S j := (Finset.mem_erase.mp hx₂).2
    have hx₃' : x₃ ∈ S i ∩ S j := (Finset.mem_erase.mp hx₃).2
    have hxF : ∀ x ∈ S i ∩ S j, x ∈ F ∧ x ∈ linearForms σ K := fun x hx ↦
      Finset.mem_filter.mp (hSU i (Finset.mem_inter.mp hx).1)
    have hnot_col : ∀ {x y : MvPolynomial σ K}, x ∈ F → y ∈ F → x ≠ y → x ∉ K ∙ y := by
      intro x y hxF' hyF' hxy hmem
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      have hind := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg hyF' hxF' hxy.symm
      exact (linearIndependent_pair_iff_not_proportional
        ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 y hyF').ne_zero).mp hind c hc.symm
    have hQF2 : (e i).1 ∈ F2 F :=
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (e i).2).1).1).1
    have hjF2 : (e j).1 ∈ F2 F :=
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (e j).2).1).1).1
    have hsp_i := (irreducible_quad_not_isRadical_span_pair (Finset.mem_filter.mp hQF2).2
      ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 _ (Finset.mem_filter.mp hQF2).1)).2
      x₁ (hxF x₁ hx₁).2 x₂ (hxF x₂ hx₂').2 x₃ (hxF x₃ hx₃').2
      (Finset.mem_filter.mp (Finset.mem_inter.mp hx₁).1).2
      (Finset.mem_filter.mp (Finset.mem_inter.mp hx₂').1).2
      (Finset.mem_filter.mp (Finset.mem_inter.mp hx₃').1).2
      (hnot_col (hxF x₁ hx₁).1 (hxF x₂ hx₂').1 h12)
      (hnot_col (hxF x₁ hx₁).1 (hxF x₃ hx₃').1 h13)
      (hnot_col (hxF x₂ hx₂').1 (hxF x₃ hx₃').1 h23)
    have hsp_j := (irreducible_quad_not_isRadical_span_pair (Finset.mem_filter.mp hjF2).2
      ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 _ (Finset.mem_filter.mp hjF2).1)).2
      x₁ (hxF x₁ hx₁).2 x₂ (hxF x₂ hx₂').2 x₃ (hxF x₃ hx₃').2
      (Finset.mem_filter.mp (Finset.mem_inter.mp hx₁).2).2
      (Finset.mem_filter.mp (Finset.mem_inter.mp hx₂').2).2
      (Finset.mem_filter.mp (Finset.mem_inter.mp hx₃').2).2
      (hnot_col (hxF x₁ hx₁).1 (hxF x₂ hx₂').1 h12)
      (hnot_col (hxF x₁ hx₁).1 (hxF x₃ hx₃').1 h13)
      (hnot_col (hxF x₂ hx₂').1 (hxF x₃ hx₃').1 h23)
    have hleq : linSpace Q = linSpace (e j).1 := by
      rw [← hi_eq, ← hsp_i, hsp_j]
    have hle : linSpace Q ≤ U := hleq ▸ Finset.le_sup (f := fun k ↦ linSpace (e k).1) hjH
    exact Algebra.adjoin_mono hle (mem_adjoin_linSpace (hi_eq ▸ (Finset.mem_filter.mp hQF2).2))

/-- Helper: if `P, Q ∈ S_2` are linearly independent, `Q` is irreducible, `x ∈ S_1`, and
`Q ∈ Ideal.span {P, x}`, then there exist `α : K` (`α ≠ 0`) and `y ∈ S_1` (`y ≠ 0`) such that
`Q = α • P - x * y`. -/
theorem quad_eq_smul_sub_mul_of_mem_span_pair {σ K : Type*} [Field K]
    {P Q x : MvPolynomial σ K} (hP : P ∈ quadForms σ K) (hQ : Q ∈ quadForms σ K)
    (hx : x ∈ linearForms σ K) (hQirr : Irreducible Q)
    (hind : LinearIndependent K ![P, Q])
    (hmem : Q ∈ Ideal.span ({P, x} : Set (MvPolynomial σ K))) :
    ∃ (α : K) (y : MvPolynomial σ K), α ≠ 0 ∧ y ∈ linearForms σ K ∧ y ≠ 0 ∧
      Q = α • P - x * y := by
  obtain ⟨r₁, r₂, hr⟩ := Ideal.mem_span_pair.mp hmem
  have h2 := congrArg (homogeneousComponent 2) hr
  rw [map_add, (hP : P.IsHomogeneous 2).homogeneousComponent_mul_right r₁ 2,
    (hx : x.IsHomogeneous 1).homogeneousComponent_mul_right r₂ 2,
    homogeneousComponent_eq_self (hQ : Q.IsHomogeneous 2)] at h2
  simp only [le_refl, ↓reduceIte, Nat.sub_self, show 1 ≤ 2 by omega,
    homogeneousComponent_zero] at h2
  let α := constantCoeff r₁
  let y := -homogeneousComponent 1 r₂
  have hy_lin : y ∈ linearForms σ K :=
    Submodule.neg_mem _ (homogeneousComponent_isHomogeneous 1 r₂)
  have hQ_eq : Q = α • P - x * y := by
    rw [← h2]; dsimp only [y, α]
    rw [MvPolynomial.smul_eq_C_mul, ← MvPolynomial.constantCoeff_eq]
    ring
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0, zero_smul, zero_sub] at hQ_eq
    exact (not_irreducible_quadForm_iff_exists_mul hQ hQirr.ne_zero).mpr
      ⟨x, -y, hx, Submodule.neg_mem _ hy_lin, by rw [hQ_eq]; ring⟩ hQirr
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, mul_zero, sub_zero] at hQ_eq
    have hP0 : P ≠ 0 := by simpa using hind.ne_zero 0
    exact (linearIndependent_pair_iff_not_proportional hP0).mp hind α hQ_eq
  exact ⟨α, y, hα0, hy_lin, hy0, hQ_eq⟩

/-- Helper: given `P, Q ∈ F_2` (`P ≠ Q`), at most `6` distinct `x ∈ F_1(P)` satisfy
`Q ∈ Ideal.span {P, x}` (`fdeg.tex:59`, via `[factor-in-pencil]`). -/
private lemma card_linear_in_span_pair_le_six {σ K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {δ : ℝ} {F : Finset (MvPolynomial σ K)} (hcfg : IsDeltaRadSG2Config δ F)
    {P Q : MvPolynomial σ K} (hP : P ∈ F2 F) (hQ : Q ∈ F2 F) (hPQ : P ≠ Q)
    [DecidablePred fun x ↦ Q ∈ Ideal.span ({P, x} : Set (MvPolynomial σ K))] :
    ((F1Rel F P).filter fun x ↦ Q ∈ Ideal.span ({P, x} : Set (MvPolynomial σ K))).card ≤ 6 := by
  classical
  have hPF : P ∈ F := (Finset.mem_filter.mp hP).1
  have hQF : Q ∈ F := (Finset.mem_filter.mp hQ).1
  have hPq : P ∈ quadForms σ K := (Finset.mem_filter.mp hP).2
  have hQq : Q ∈ quadForms σ K := (Finset.mem_filter.mp hQ).2
  have hQirr : Irreducible Q := (isDeltaRadSG2Config_iff.mp hcfg).2.2.1 Q hQF
  have hindPQ : LinearIndependent K ![P, Q] :=
    pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg hPF hQF hPQ
  have hQrk : 2 ≤ quadRank Q := two_le_quadRank_of_irreducible hQq hQirr
  obtain ⟨T, hTcard, hTmem⟩ := card_pencil_quadRank_lt_le hQq hPq (d := 2) hQrk
  -- Each `x` in the filter yields a scalar `t ∈ T` with `x ∣ Q + t • P` (`Q + t • P ≠ 0` of rank
  -- 1).
  let S := (F1Rel F P).filter fun x ↦ Q ∈ Ideal.span ({P, x} : Set (MvPolynomial σ K))
  have hmap_ex : ∀ x ∈ S, ∃ t ∈ T, x ∣ Q + t • P ∧ Q + t • P ≠ 0 := by
    intro x hx
    have hxF1 : x ∈ F1 F := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
    have hx_lin : x ∈ linearForms σ K := (Finset.mem_filter.mp hxF1).2
    have hmem := (Finset.mem_filter.mp hx).2
    obtain ⟨α, y, hα0, hy_lin, hy0, hQ_eq⟩ :=
      quad_eq_smul_sub_mul_of_mem_span_pair hPq hQq hx_lin hQirr hindPQ hmem
    have heq : Q + (-α) • P = (-x) * y := by rw [hQ_eq, neg_smul]; ring
    have hne : Q + (-α) • P ≠ 0 := by
      rw [heq]
      exact mul_ne_zero (neg_ne_zero.mpr
        ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 x (Finset.mem_filter.mp hxF1).1).ne_zero) hy0
    have hrk1 : quadRank (Q + (-α) • P) ≤ 1 := by
      rw [heq]; exact quadRank_mul_le_one (Submodule.neg_mem _ hx_lin) hy_lin
    exact ⟨-α, hTmem (-α) (by omega), ⟨-y, by rw [heq]; ring⟩, hne⟩
  -- For each `t ∈ T`, at most `2` elements of `S` divide `Q + t • P` (since `Q + t • P` has degree
  -- 2
  -- and elements of `S` are pairwise non-proportional irreducible linear forms!).
  have hfiber_le2 : ∀ t ∈ T, (S.filter fun x ↦ x ∣ Q + t • P ∧ Q + t • P ≠ 0).card ≤ 2 := by
    intro t _
    let Ft := S.filter fun x ↦ x ∣ Q + t • P ∧ Q + t • P ≠ 0
    change Ft.card ≤ 2
    by_contra hgt
    have hge3 : 3 ≤ Ft.card := by omega
    obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < Ft.card)
    obtain ⟨x₂, hx₂, x₃, hx₃, h23⟩ := Finset.one_lt_card.mp (by
      rw [Finset.card_erase_of_mem hx₁]; omega : 1 < (Ft.erase x₁).card)
    have h12 : x₁ ≠ x₂ := (Finset.mem_erase.mp hx₂).1.symm
    have h13 : x₁ ≠ x₃ := (Finset.mem_erase.mp hx₃).1.symm
    have hx₂' : x₂ ∈ Ft := (Finset.mem_erase.mp hx₂).2
    have hx₃' : x₃ ∈ Ft := (Finset.mem_erase.mp hx₃).2
    have hinfo : ∀ x ∈ Ft, x ∈ F ∧ x ∈ linearForms σ K ∧ x ∣ Q + t • P ∧ Q + t • P ≠ 0 := by
      intro x hx
      have h1 := Finset.mem_filter.mp hx
      have h2 := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1.1).1).1
      exact ⟨h2.1, h2.2, h1.2.1, h1.2.2⟩
    have hi1 := hinfo x₁ hx₁
    have hi2 := hinfo x₂ hx₂'
    have hi3 := hinfo x₃ hx₃'
    -- Write `Q + t • P = x₁ * q₁` where `q₁ ∈ linearForms` and `q₁ ≠ 0`!
    obtain ⟨q₁, hq₁⟩ := hi1.2.2.1
    have hx₁0 : x₁ ≠ 0 := ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 x₁ hi1.1).ne_zero
    have hQt_q : Q + t • P ∈ quadForms σ K := Submodule.add_mem _ hQq (Submodule.smul_mem _ t hPq)
    have hq₁_hom : q₁.IsHomogeneous q₁.totalDegree :=
      (hq₁ ▸ (hQt_q : (Q + t • P).IsHomogeneous 2)).of_mul_right hx₁0
    have hq₁_deg : q₁.totalDegree = 1 := by
      have hsum := MvPolynomial.IsHomogeneous.inj_right
        (hq₁ ▸ (hi1.2.1 : x₁.IsHomogeneous 1).mul hq₁_hom) hQt_q hi1.2.2.2
      omega
    have hq₁_lin : q₁ ∈ linearForms σ K := show q₁.IsHomogeneous 1 from hq₁_deg ▸ hq₁_hom
    have hprop_of_dvd : ∀ {a b : MvPolynomial σ K}, a ∈ linearForms σ K → b ∈ linearForms σ K →
        a ≠ 0 → a ∣ b → ∃ c : K, b = c • a := by
      intro a b ha hb ha0 ⟨u, hu⟩
      by_cases hb0 : b = 0
      · exact ⟨0, by simp [hb0]⟩
      · have hdu : u.IsHomogeneous u.totalDegree := (hu ▸ (hb : b.IsHomogeneous 1)).of_mul_right ha0
        have hsum := MvPolynomial.IsHomogeneous.inj_right
          (hu ▸ (ha : a.IsHomogeneous 1).mul hdu) hb hb0
        have huC : u = C (constantCoeff u) :=
          (homogeneousComponent_eq_self ((show u.totalDegree = 0 by omega) ▸ hdu :
            u.IsHomogeneous 0)).symm.trans (homogeneousComponent_zero u)
        exact ⟨constantCoeff u, by
          rw [hu, huC, MvPolynomial.constantCoeff_C, mul_comm, ← MvPolynomial.smul_eq_C_mul]⟩
    -- Since `x₂ ∣ x₁ * q₁` and `x₂` is prime and non-proportional to `x₁`, `x₂` is proportional to
    -- `q₁`.
    -- Same for `x₃`, so `x₂` and `x₃` are proportional, contradicting `h23`!
    have hdvd_q1 : ∀ {x : MvPolynomial σ K}, x ∈ F → x ∈ linearForms σ K → x ≠ x₁ →
        x ∣ x₁ * q₁ → ∃ c : K, c ≠ 0 ∧ q₁ = c • x := by
      intro x hxF hx_lin hxx1 hd
      have hx0 : x ≠ 0 := ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 x hxF).ne_zero
      have hxp : Prime x := UniqueFactorizationMonoid.irreducible_iff_prime.mp
        (irreducible_of_mem_linearForms hx_lin hx0)
      rcases hxp.dvd_or_dvd hd with hd1 | hd2
      · obtain ⟨c, hc⟩ := hprop_of_dvd hx_lin hi1.2.1 hx0 hd1
        have hind := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg hxF hi1.1 hxx1
        exact ((linearIndependent_pair_iff_not_proportional hx0).mp hind c hc).elim
      · obtain ⟨c, hc⟩ := hprop_of_dvd hx_lin hq₁_lin hx0 hd2
        have hc0 : c ≠ 0 := fun h0 ↦ hi1.2.2.2 (by rw [hq₁, hc, h0, zero_smul, mul_zero])
        exact ⟨c, hc0, hc⟩
    obtain ⟨c₂, hc₂0, hc₂⟩ := hdvd_q1 hi2.1 hi2.2.1 h12.symm (hq₁ ▸ hi2.2.2.1)
    obtain ⟨c₃, hc₃0, hc₃⟩ := hdvd_q1 hi3.1 hi3.2.1 h13.symm (hq₁ ▸ hi3.2.2.1)
    have h23_prop : x₃ = (c₃⁻¹ * c₂) • x₂ := by
      have h1 : c₃ • x₃ = c₂ • x₂ := hc₃.symm.trans hc₂
      calc
        x₃ = c₃⁻¹ • (c₃ • x₃) := (inv_smul_smul₀ hc₃0 _).symm
        _ = (c₃⁻¹ * c₂) • x₂ := by rw [h1, smul_smul]
    have hind23 := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg hi2.1 hi3.1 h23
    exact (linearIndependent_pair_iff_not_proportional
      ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 x₂ hi2.1).ne_zero).mp
      hind23 (c₃⁻¹ * c₂) h23_prop
  have hS_sub : S ⊆ T.biUnion fun t ↦ S.filter fun x ↦ x ∣ Q + t • P ∧ Q + t • P ≠ 0 := by
    intro x hx
    obtain ⟨t, htT, hd, hne⟩ := hmap_ex x hx
    exact Finset.mem_biUnion.mpr ⟨t, htT, Finset.mem_filter.mpr ⟨hx, hd, hne⟩⟩
  calc
    S.card ≤ (T.biUnion fun t ↦ S.filter fun x ↦ x ∣ Q + t • P ∧ Q + t • P ≠ 0).card :=
      Finset.card_le_card hS_sub
    _ ≤ ∑ t ∈ T, (S.filter fun x ↦ x ∣ Q + t • P ∧ Q + t • P ≠ 0).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ T, 2 := Finset.sum_le_sum hfiber_le2
    _ = T.card * 2 := by simp
    _ ≤ 3 * 2 := Nat.mul_le_mul_right 2 (by omega)
    _ = 6 := by norm_num

/-- **Remark (, `fdeg.tex:57-69`)**:
for every `P ∈ FDegRem F (δ / 10)` (`ε = δ / 10`), there exists a subset `G ⊆ tauSet F P` of size
at least `ε * F.card / 10` such that every `(Q, x) ∈ G` satisfies `linSpace Q ≠ linSpace P` and
`Q ≠ P`, and distinct pairs `(Q₁, x₁), (Q₂, x₂) ∈ G` satisfy `Q₁ ≠ Q₂` and `x₁ ≠ x₂`. -/
theorem exists_Gdeg_of_mem_FDegRem {σ K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {δ : ℝ} {F : Finset (MvPolynomial σ K)} (hcfg : IsDeltaRadSG2Config δ F)
    {P : MvPolynomial σ K} (hP : P ∈ FDegRem F (δ / 10)) :
    ∃ G : Finset (MvPolynomial σ K × MvPolynomial σ K),
      G ⊆ tauSet F P ∧
      (∀ qx ∈ G, linSpace qx.1 ≠ linSpace P ∧ qx.1 ≠ P) ∧
      (∀ qx₁ ∈ G, ∀ qx₂ ∈ G, qx₁ ≠ qx₂ → qx₁.1 ≠ qx₂.1 ∧ qx₁.2 ≠ qx₂.2) ∧
      (δ / 10) * (F.card : ℝ) / 10 ≤ (G.card : ℝ) := by
  classical
  set ε := δ / 10
  have hδ0 : 0 < δ := (isDeltaRadSG2Config_iff.mp hcfg).1
  have hδ1 : δ ≤ 1 := (isDeltaRadSG2Config_iff.mp hcfg).2.1
  have hε0 : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 10 := by dsimp only [ε]; linarith
  have hP_deg : P ∈ FDeg F ε := (Finset.mem_sdiff.mp hP).1
  have hP_notM : P ∉ FDegNonRad F ε :=
    fun h ↦ (Finset.mem_sdiff.mp hP).2 (Finset.mem_union_left _ h)
  have hP_notN : P ∉ FDegSameLin F ε :=
    fun h ↦ (Finset.mem_sdiff.mp hP).2 (Finset.mem_union_right _ h)
  have hPF2 : P ∈ F2 F := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hP_deg).1).1
  have hPF : P ∈ F := (Finset.mem_filter.mp hPF2).1
  have hPq : P ∈ quadForms σ K := (Finset.mem_filter.mp hPF2).2
  have hF1_ge : ε * (F.card : ℝ) ≤ ((F1Rel F P).card : ℝ) := (Finset.mem_filter.mp hP_deg).2
  let Xrad := (F1Rel F P).filter fun x ↦ (Ideal.span ({P, x} : Set (MvPolynomial σ K))).IsRadical
  let Xnrad := (F1Rel F P).filter fun x ↦ ¬ (Ideal.span ({P, x} : Set (MvPolynomial σ K))).IsRadical
  have hXnrad_lt : (Xnrad.card : ℝ) < ε * (F.card : ℝ) / 3 := by
    by_contra hge; push Not at hge
    exact hP_notM (Finset.mem_filter.mpr ⟨hP_deg, hge⟩)
  have hXrad_ge : 2 * ε * (F.card : ℝ) / 3 ≤ (Xrad.card : ℝ) := by
    have hsum : Xrad.card + Xnrad.card = (F1Rel F P).card :=
      card_filter_add_card_filter_not _ _
    have hsum_r : (Xrad.card : ℝ) + (Xnrad.card : ℝ) = ((F1Rel F P).card : ℝ) := by
      exact_mod_cast hsum
    linarith
  -- For every `x ∈ Xrad`, pick `Q_of x ∈ F2 F` with `Q_of x ≠ P` and `(Q_of x, x) ∈ tauSet F P`.
  have hex_Q : ∀ x ∈ Xrad, ∃ Q ∈ F2 F, Q ≠ P ∧
    Q ∈ Ideal.span ({P, x} : Set (MvPolynomial σ K)) := by
    intro x hx
    have hx_rel : x ∈ F1Rel F P := (Finset.mem_filter.mp hx).1
    have hx_rad : (Ideal.span ({P, x} : Set (MvPolynomial σ K))).IsRadical :=
      (Finset.mem_filter.mp hx).2
    have hxF1 : x ∈ F1 F := (Finset.mem_filter.mp hx_rel).1
    have hxF : x ∈ F := (Finset.mem_filter.mp hxF1).1
    have hx_lin : x ∈ linearForms σ K := (Finset.mem_filter.mp hxF1).2
    obtain ⟨-, R, hRF, hRP, hRx, hRrad⟩ := (Finset.mem_filter.mp hx_rel).2
    rw [hx_rad.radical] at hRrad
    rcases (isDeltaRadSG2Config_iff.mp hcfg).2.2.2.1 R hRF with hR1 | hR2
    · exfalso
      obtain ⟨r₁, r₂, hr⟩ := Ideal.mem_span_pair.mp hRrad
      have h1 := congrArg (homogeneousComponent 1) hr
      rw [map_add, (hPq : P.IsHomogeneous 2).homogeneousComponent_mul_right r₁ 1,
        (hx_lin : x.IsHomogeneous 1).homogeneousComponent_mul_right r₂ 1,
        homogeneousComponent_eq_self (hR1 : R.IsHomogeneous 1)] at h1
      simp only [show ¬ 2 ≤ 1 by omega, ↓reduceIte, le_refl, Nat.sub_self, zero_add,
        homogeneousComponent_zero] at h1
      have hRx_prop : R = constantCoeff r₂ • x := by
        rw [← h1, ← MvPolynomial.constantCoeff_eq, MvPolynomial.smul_eq_C_mul]
      have hind := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg hxF hRF hRx.symm
      exact (linearIndependent_pair_iff_not_proportional
        ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 x hxF).ne_zero).mp
        hind (constantCoeff r₂) hRx_prop
    · exact ⟨R, Finset.mem_filter.mpr ⟨hRF, hR2⟩, hRP, hRrad⟩
  let Qof : MvPolynomial σ K → MvPolynomial σ K := fun x ↦
    if hx : x ∈ Xrad then Classical.choose (hex_Q x hx) else 0
  have hQof_spec : ∀ x ∈ Xrad, Qof x ∈ F2 F ∧ Qof x ≠ P ∧
      Qof x ∈ Ideal.span ({P, x} : Set (MvPolynomial σ K)) := fun x hx ↦ by
    simpa [Qof, hx] using Classical.choose_spec (hex_Q x hx)
  -- Discard `x ∈ Xrad` whose `Qof x` has `linSpace (Qof x) = linSpace P`.
  let Xgood := Xrad.filter fun x ↦ linSpace (Qof x) ≠ linSpace P
  let Xbad := Xrad.filter fun x ↦ linSpace (Qof x) = linSpace P
  let Qsame := (F.erase P).filter fun Q ↦ linSpace Q = linSpace P
  have hQsame_lt : (Qsame.card : ℝ) < ε ^ 2 * (F.card : ℝ) / 100 := by
    by_contra hge; push Not at hge
    exact hP_notN (Finset.mem_filter.mpr ⟨hP_deg, hge⟩)
  have hXbad_le : Xbad.card ≤ 6 * Qsame.card := by
    have hsub : Xbad ⊆ Qsame.biUnion fun Q ↦
        (F1Rel F P).filter fun x ↦ Q ∈ Ideal.span ({P, x} : Set (MvPolynomial σ K)) := by
      intro x hx
      have hx_rad : x ∈ Xrad := (Finset.mem_filter.mp hx).1
      have hleq : linSpace (Qof x) = linSpace P := (Finset.mem_filter.mp hx).2
      have hQs := hQof_spec x hx_rad
      refine Finset.mem_biUnion.mpr ⟨Qof x,
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hQs.2.1, (Finset.mem_filter.mp hQs.1).1⟩,
          hleq⟩,
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx_rad).1, hQs.2.2⟩⟩
    calc
      Xbad.card ≤ (Qsame.biUnion fun Q ↦
          (F1Rel F P).filter fun x ↦ Q ∈ Ideal.span ({P, x} : Set (MvPolynomial σ K))).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ Q ∈ Qsame, ((F1Rel F P).filter fun x ↦
          Q ∈ Ideal.span ({P, x} : Set (MvPolynomial σ K))).card := Finset.card_biUnion_le
      _ ≤ ∑ Q ∈ Qsame, 6 := by
        refine Finset.sum_le_sum fun Q hQ ↦ ?_
        have hQF : Q ∈ F := (Finset.mem_erase.mp (Finset.mem_filter.mp hQ).1).2
        have hQP : Q ≠ P := (Finset.mem_erase.mp (Finset.mem_filter.mp hQ).1).1
        rcases (isDeltaRadSG2Config_iff.mp hcfg).2.2.2.1 Q hQF with hQ1 | hQ2
        · -- Linear `Q`: cannot have `Q ∈ F_2`, wait — `Q` can still be in `Qsame`,
          -- and if `Q` is linear then `Q ∈ Ideal.span {P, x}` -> `Q` proportional to `x`, so ≤ 1 ≤
          -- 6!
          have hle1 : ((F1Rel F P).filter fun x ↦
              Q ∈ Ideal.span ({P, x} : Set (MvPolynomial σ K))).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro x₁ hx₁ x₂ hx₂
            have hmem1 := (Finset.mem_filter.mp hx₁).2
            have hmem2 := (Finset.mem_filter.mp hx₂).2
            have hx₁F1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).1
            have hx₂F1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1).1
            have heq_Q : ∀ x ∈ F1 F, Q ∈ Ideal.span ({P, x} : Set _) → x = Q := by
              intro x hxF1' hmx
              obtain ⟨r₁, r₂, hr⟩ := Ideal.mem_span_pair.mp hmx
              have h1 := congrArg (homogeneousComponent 1) hr
              rw [map_add, (hPq : P.IsHomogeneous 2).homogeneousComponent_mul_right r₁ 1,
                ((Finset.mem_filter.mp hxF1').2 :
                  x.IsHomogeneous 1).homogeneousComponent_mul_right r₂ 1,
                homogeneousComponent_eq_self (hQ1 : Q.IsHomogeneous 1)] at h1
              simp only [show ¬ 2 ≤ 1 by omega, ↓reduceIte, le_refl, Nat.sub_self, zero_add,
                homogeneousComponent_zero] at h1
              by_contra hne
              have hind := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg
                (Finset.mem_filter.mp hxF1').1 hQF hne
              exact (linearIndependent_pair_iff_not_proportional
                ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 x
                  (Finset.mem_filter.mp hxF1').1).ne_zero).mp hind (constantCoeff r₂)
                (by rw [← h1, ← MvPolynomial.constantCoeff_eq, MvPolynomial.smul_eq_C_mul])
            exact (heq_Q x₁ hx₁F1 hmem1).trans (heq_Q x₂ hx₂F1 hmem2).symm
          omega
        · exact card_linear_in_span_pair_le_six hcfg hPF2 (Finset.mem_filter.mpr ⟨hQF,
          hQ2⟩) hQP.symm
      _ = 6 * Qsame.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- Now map `Xgood` via `Qof`: each image `Q ∈ Qimg := Xgood.image Qof` has fiber size `≤ 6`!
  let Qimg := Xgood.image Qof
  have hXgood_le : Xgood.card ≤ 6 * Qimg.card := by
    have hsub : Xgood ⊆ Qimg.biUnion fun Q ↦
        (F1Rel F P).filter fun x ↦ Q ∈ Ideal.span ({P, x} : Set (MvPolynomial σ K)) := by
      intro x hx
      have hx_rad : x ∈ Xrad := (Finset.mem_filter.mp hx).1
      exact Finset.mem_biUnion.mpr ⟨Qof x, Finset.mem_image_of_mem Qof hx,
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx_rad).1, (hQof_spec x hx_rad).2.2⟩⟩
    calc
      Xgood.card ≤ (Qimg.biUnion fun Q ↦
          (F1Rel F P).filter fun x ↦ Q ∈ Ideal.span ({P, x} : Set (MvPolynomial σ K))).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ Q ∈ Qimg, ((F1Rel F P).filter fun x ↦
          Q ∈ Ideal.span ({P, x} : Set (MvPolynomial σ K))).card := Finset.card_biUnion_le
      _ ≤ ∑ _Q ∈ Qimg, 6 := by
        refine Finset.sum_le_sum fun Q hQ ↦ ?_
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hQ
        have hQs := hQof_spec x (Finset.mem_filter.mp hx).1
        exact card_linear_in_span_pair_le_six hcfg hPF2 hQs.1 hQs.2.1.symm
      _ = 6 * Qimg.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- Pick one witness `x_of Q ∈ Xgood` for each `Q ∈ Qimg` to form `G`.
  let xOf : MvPolynomial σ K → MvPolynomial σ K := fun Q ↦
    if hQ : Q ∈ Qimg then Classical.choose (Finset.mem_image.mp hQ) else 0
  have hxOf_spec : ∀ Q ∈ Qimg, xOf Q ∈ Xgood ∧ Qof (xOf Q) = Q := fun Q hQ ↦ by
    simpa [xOf, hQ] using Classical.choose_spec (Finset.mem_image.mp hQ)
  let G : Finset (MvPolynomial σ K × MvPolynomial σ K) := Qimg.image fun Q ↦ (Q, xOf Q)
  have hG_card : G.card = Qimg.card :=
    Finset.card_image_of_injective Qimg (fun Q₁ Q₂ h ↦ congrArg Prod.fst h)
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · intro qx hqx
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hqx
    have h1 := hxOf_spec Q hQ
    have hrad : xOf Q ∈ Xrad := (Finset.mem_filter.mp h1.1).1
    have hQs := hQof_spec (xOf Q) hrad
    rw [h1.2] at hQs
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hQs.1, (Finset.mem_filter.mp hrad).1⟩,
      hQs.2.2, (Finset.mem_filter.mp hrad).2⟩
  · intro qx hqx
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hqx
    have h1 := hxOf_spec Q hQ
    have hrad : xOf Q ∈ Xrad := (Finset.mem_filter.mp h1.1).1
    have hQs := hQof_spec (xOf Q) hrad
    have hneq := (Finset.mem_filter.mp h1.1).2
    rw [h1.2] at hQs hneq
    exact ⟨hneq, hQs.2.1⟩
  · intro qx₁ h1 qx₂ h2 hne
    obtain ⟨Q₁, hQ₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨Q₂, hQ₂, rfl⟩ := Finset.mem_image.mp h2
    have hQ12 : Q₁ ≠ Q₂ := fun heq ↦ hne (by subst heq; rfl)
    refine ⟨hQ12, fun hx_eq ↦ hQ12 ?_⟩
    have s1 := (hxOf_spec Q₁ hQ₁).2
    have s2 := (hxOf_spec Q₂ hQ₂).2
    dsimp only at hx_eq
    rw [← s1, ← s2, hx_eq]
  · rw [hG_card]
    have hsum : Xbad.card + Xgood.card = Xrad.card :=
      card_filter_add_card_filter_not Xrad (fun x ↦ linSpace (Qof x) = linSpace P)
    have hsum_r : (Xbad.card : ℝ) + (Xgood.card : ℝ) = (Xrad.card : ℝ) := by exact_mod_cast hsum
    have hbad_r : (Xbad.card : ℝ) ≤ 6 * (Qsame.card : ℝ) := by exact_mod_cast hXbad_le
    have hgood_r : (Xgood.card : ℝ) ≤ 6 * (Qimg.card : ℝ) := by exact_mod_cast hXgood_le
    have hε2_le : ε ^ 2 ≤ ε / 10 := by nlinarith
    have hFnn : (0 : ℝ) ≤ (F.card : ℝ) := Nat.cast_nonneg _
    nlinarith

/-- Chosen subset `\Gdeg[P] ⊆ \tau(P)` from `exists_Gdeg_of_mem_FDegRem` (`fdeg.tex:64`). -/
def Gdeg {σ K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (δ : ℝ) (F : Finset (MvPolynomial σ K)) (P : MvPolynomial σ K) :
    Finset (MvPolynomial σ K × MvPolynomial σ K) := by
  classical
  exact if h : IsDeltaRadSG2Config δ F ∧ P ∈ FDegRem F (δ / 10) then
    Classical.choose (exists_Gdeg_of_mem_FDegRem h.1 h.2)
  else ∅

/-- Chosen quadratic-dependency set `\Fdeg[P]` (`fdeg.tex:67`). -/
@[expose]
def FdegRel {σ K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (δ : ℝ) (F : Finset (MvPolynomial σ K)) (P : MvPolynomial σ K) :
    Finset (MvPolynomial σ K) := by
  classical
  exact (Gdeg δ F P).image Prod.fst

/-- Specification of `Gdeg` and `FdegRel`. -/
theorem Gdeg_spec {σ K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {δ : ℝ} {F : Finset (MvPolynomial σ K)} (hcfg : IsDeltaRadSG2Config δ F)
    {P : MvPolynomial σ K} (hP : P ∈ FDegRem F (δ / 10)) :
    Gdeg δ F P ⊆ tauSet F P ∧
      (∀ qx ∈ Gdeg δ F P, linSpace qx.1 ≠ linSpace P ∧ qx.1 ≠ P) ∧
      (∀ qx₁ ∈ Gdeg δ F P, ∀ qx₂ ∈ Gdeg δ F P, qx₁ ≠ qx₂ → qx₁.1 ≠ qx₂.1 ∧ qx₁.2 ≠ qx₂.2) ∧
      (δ / 10) * (F.card : ℝ) / 10 ≤ ((Gdeg δ F P).card : ℝ) ∧
      (FdegRel δ F P).card = (Gdeg δ F P).card ∧
      FdegRel δ F P ⊆ F2 F := by
  classical
  have h : IsDeltaRadSG2Config δ F ∧ P ∈ FDegRem F (δ / 10) := ⟨hcfg, hP⟩
  have hG_eq : Gdeg δ F P = Classical.choose (exists_Gdeg_of_mem_FDegRem h.1 h.2) := by
    simp only [Gdeg, h, and_self, ↓reduceDIte]
  have hsp := Classical.choose_spec (exists_Gdeg_of_mem_FDegRem h.1 h.2)
  rw [← hG_eq] at hsp
  refine ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2, ?_, ?_⟩
  · dsimp only [FdegRel]
    exact Finset.card_image_of_injOn fun qx₁ h1 qx₂ h2 heq ↦ by
      by_contra hne; exact (hsp.2.2.1 qx₁ h1 qx₂ h2 hne).1 heq
  · intro Q hQ
    obtain ⟨qx, hqx, rfl⟩ := Finset.mem_image.mp hQ
    exact (Finset.mem_product.mp (Finset.mem_filter.mp (hsp.1 hqx)).1).1

end DegSubsets

end Papers.arxiv_2203_05532

end
