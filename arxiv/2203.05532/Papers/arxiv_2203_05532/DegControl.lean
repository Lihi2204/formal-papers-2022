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

public import Papers.arxiv_2203_05532.DegAux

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
# Controlling `F_deg`: Case (b), Item 2, and Main Control (`fdeg.tex`, §5.3)

Completes **Lemma (, `fdeg.tex:77-228`)** (`aux_control_FDeg_item2`)
and **Lemma (, `fdeg.tex:230-258`)** (`control_FDeg`) of
`arXiv:2203.05532` on standard Lean axioms (`0` megatheorems).
-/

public section

noncomputable section

universe u v

namespace Papers.arxiv_2203_05532

open MvPolynomial PaperLib Module

section DegControlSec

/-- Helper: two vectors `u, v` (`u ≠ 0`) in any `K`-vector space are linearly independent iff `v`
is not a scalar multiple of `u`. -/
private lemma linearIndependent_pair_vec_iff_not_proportional {K E : Type*} [Field K]
    [AddCommGroup E] [Module K E] {u v : E} (hu : u ≠ 0) :
    LinearIndependent K ![u, v] ↔ ∀ c : K, v ≠ c • u := by
  constructor
  · intro hind c hc
    have h := Fintype.linearIndependent_iff.mp hind ![c, -1] (by
      rw [Fin.sum_univ_two]; simp [hc])
    exact one_ne_zero (neg_eq_zero.mp (h 1))
  · intro hnot
    rw [Fintype.linearIndependent_iff]; intro w hw
    rw [Fin.sum_univ_two] at hw
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hw
    have hw1 : w 1 = 0 := by
      by_contra h10
      apply hnot (-(w 1)⁻¹ * w 0)
      have h1 : w 1 • v = (-w 0) • u := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hw
      calc
        v = (w 1)⁻¹ • (w 1 • v) := (inv_smul_smul₀ h10 v).symm
        _ = (-(w 1)⁻¹ * w 0) • u := by rw [h1, smul_smul]; congr 1; ring
    rw [hw1, zero_smul, add_zero, smul_eq_zero] at hw
    have hw0 : w 0 = 0 := hw.resolve_right hu
    intro i; fin_cases i <;> assumption

/-- Helper: `{u, v, w} = Set.range ![u, v, w]`. -/
private lemma set_triple_eq_range {M : Type*} (u v w : M) :
    ({u, v, w} : Set M) = Set.range ![u, v, w] := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_succ,
    IsEmpty.exists_iff, Matrix.cons_val_zero, Matrix.cons_val_succ, or_false]
  tauto

/-- Helper: the span of three elements in any `K`-vector space has finrank at most `3`. -/
private lemma finrank_span_triple_le_three {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (u v w : M) : Module.finrank K (Submodule.span K ({u, v, w} : Set M)) ≤ 3 := by
  classical
  rw [set_triple_eq_range]
  have h' := finrank_span_le_card (R := K) (Set.range ![u, v, w])
  have h2 : (Set.range ![u, v, w]).toFinset.card ≤ 3 := by
    rw [Set.toFinset_range]
    exact Finset.card_image_le.trans (by simp)
  exact h'.trans h2

/-- Helper for `aux_control_FDeg_caseB`: proves `V.toLinearQuot hp₀` and `V.toLinearQuot hq₀`
are linearly dependent (`fdeg.tex:208-218`). -/
private lemma aux_control_FDeg_caseB_dep {σ K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [DecidableEq (MvPolynomial σ K)]
    {δ γ : ℝ} {F : Finset (MvPolynomial σ K)} (hcfg : IsDeltaRadSG2Config δ F)
    {V : GradedPair σ K} (hcl : IsCleanSpace 17 γ F V)
    {P₁ P₂ P₃ : MvPolynomial σ K}
    (hP₁q : P₁ ∈ quadForms σ K) (hP₃ : P₃ ∈ FDegRem F (δ / 10))
    (hP₁_alg : P₁ ∈ V.subalgebra) (hFne : F.Nonempty)
    {B₂ B₃ : Finset (MvPolynomial σ K)} {α : K} {p₀ q₀ : MvPolynomial σ K}
    {cR : MvPolynomial σ K → K} {xOf yOf aOf bOf zOf : MvPolynomial σ K → MvPolynomial σ K}
    (hB₂_sub : B₂ ⊆ FdegRel δ F P₁ ∩ FdegRel δ F P₂ ∩ FdegRel δ F P₃)
    (hB₃_sub : B₃ ⊆ B₂) (hB₃_gt_γ : γ * (F.card : ℝ) < (B₃.card : ℝ))
    (hp₀ : p₀ ∈ linearForms σ K) (hq₀ : q₀ ∈ linearForms σ K)
    (hdiff_ne : P₃ - α • P₁ ≠ 0) (hP₃_pq : P₃ - α • P₁ = p₀ * q₀)
    (hB₂_spec : ∀ R ∈ B₂,
      R ∉ V.subalgebra ∧ cR R ≠ 0 ∧
      (R, xOf R) ∈ Gdeg δ F P₁ ∧ (R, aOf R) ∈ Gdeg δ F P₃ ∧
      xOf R ∈ F1Rel F P₁ ∧ aOf R ∈ F1Rel F P₃ ∧ xOf R ∈ F1 F ∧ aOf R ∈ F1 F ∧
      xOf R ∈ linearForms σ K ∧ yOf R ∈ linearForms σ K ∧
      aOf R ∈ linearForms σ K ∧ bOf R ∈ linearForms σ K ∧
      xOf R ≠ 0 ∧ yOf R ≠ 0 ∧ aOf R ≠ 0 ∧ bOf R ≠ 0 ∧
      cR R • R = α • P₁ - xOf R * yOf R ∧ cR R • R = P₃ - aOf R * bOf R ∧
      zOf R ∈ linearForms σ K ∧ zOf R ∉ V.V₁ ∧
      xOf R ∈ V.V₁ ⊔ (K ∙ zOf R) ∧ yOf R ∈ V.V₁ ⊔ (K ∙ zOf R))
    (hB₃_outside : ∀ R ∈ B₃,
      zOf R ∉ V.V₁ ⊔ Submodule.span K ({p₀, q₀} : Set (MvPolynomial σ K))) :
    ¬ LinearIndependent K ![V.toLinearQuot hp₀, V.toLinearQuot hq₀] := by
  classical
  intro hpq_ind
  have hsp3 := Gdeg_spec hcfg hP₃
  let Wpq : Submodule K (MvPolynomial σ K) := Submodule.span K ({p₀, q₀} : Set _)
  have hB₃_ne : B₃.Nonempty := by
    have hγnn : 0 ≤ γ * (F.card : ℝ) := by
      by_contra hlt; push Not at hlt
      have hbot : (⊥ : Submodule K (MvPolynomial σ K)) ≤ linearForms σ K := bot_le
      have hbad := hcl.card_cleanBadSet_lt hFne hbot (by simp)
      have hnn : (0 : ℝ) ≤ ((cleanBadSet V hbot F).card : ℝ) := Nat.cast_nonneg _
      linarith
    exact Finset.card_pos.mp (by exact_mod_cast (by linarith : (0 : ℝ) < (B₃.card : ℝ)))
  obtain ⟨R₁, hR₁B₃⟩ := hB₃_ne
  have hR₁B₂ := hB₃_sub hR₁B₃
  obtain ⟨-, hcR10, -, -, -, -, -, -, -, -, ha1_lin, hb1_lin, -, -, ha10, hb10, h1_1, h3_1,
    hz1_lin, -, hx1_z, hy1_z⟩ := hB₂_spec R₁ hR₁B₂
  let U₃ : Submodule K (MvPolynomial σ K) := Submodule.span K ({p₀, q₀, zOf R₁} : Set _)
  have : Module.Finite K U₃ := FiniteDimensional.span_of_finite K (Set.toFinite _)
  have hU₃_lin : U₃ ≤ linearForms σ K := by
    rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl)
    · exact hp₀
    · exact hq₀
    · exact hz1_lin
  have hU₃_dim : Module.finrank K U₃ ≤ 8 :=
    (finrank_span_triple_le_three p₀ q₀ (zOf R₁)).trans (by norm_num : 3 ≤ 8)
  have hdim3_R : ∀ {R : MvPolynomial σ K}, R ∈ B₃ →
      ∀ (ha_lin : aOf R ∈ linearForms σ K) (hb_lin : bOf R ∈ linearForms σ K)
        (hz_lin : zOf R ∈ linearForms σ K),
      LinearIndependent K ![V.toLinearQuot hp₀, V.toLinearQuot hq₀, V.toLinearQuot hz_lin] ∧
      Submodule.span K ({V.toLinearQuot hp₀, V.toLinearQuot hq₀, V.toLinearQuot hz_lin} :
          Set (LinearQuot V)) =
        Submodule.span K ({V.toLinearQuot ha_lin, V.toLinearQuot hb_lin, V.toLinearQuot hz_lin} :
          Set (LinearQuot V)) := by
    intro R hR ha_lin hb_lin hz_lin
    have hRB₂ := hB₃_sub hR
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h1, h3, -, -, hx_z, hy_z⟩ :=
      hB₂_spec R hRB₂
    have hzR_out := hB₃_outside R hR
    have hind3 : LinearIndependent K ![V.toLinearQuot hp₀, V.toLinearQuot hq₀,
        V.toLinearQuot hz_lin] := by
      rw [Fintype.linearIndependent_iff]; intro w hw
      rw [Fin.sum_univ_three] at hw
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hw
      have hw2 : w 2 = 0 := by
        by_contra h20
        apply hzR_out
        have hcomb_V : w 0 • p₀ + w 1 • q₀ + w 2 • zOf R ∈ V.V₁ := by
          have hlin : w 0 • p₀ + w 1 • q₀ + w 2 • zOf R ∈ linearForms σ K :=
            Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hp₀)
              (Submodule.smul_mem _ _ hq₀)) (Submodule.smul_mem _ _ hz_lin)
          have h0 : V.toLinearQuot hlin = 0 := by
            change V.mkLinearQuot (w 0 • ⟨p₀, hp₀⟩ + w 1 • ⟨q₀, hq₀⟩ + w 2 • ⟨zOf R, hz_lin⟩) = 0
            rw [map_add, map_add, map_smul, map_smul, map_smul]; exact hw
          exact (V.toLinearQuot_eq_zero_iff hlin).mp h0
        have hz_eq : zOf R = (w 2)⁻¹ • ((w 0 • p₀ + w 1 • q₀ + w 2 • zOf R) -
            (w 0 • p₀ + w 1 • q₀)) := by
          have h' : (w 0 • p₀ + w 1 • q₀ + w 2 • zOf R) - (w 0 • p₀ + w 1 • q₀) =
              w 2 • zOf R := by abel
          rw [h', inv_smul_smul₀ h20]
        rw [hz_eq]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.mem_sup_left hcomb_V)
          (Submodule.mem_sup_right (Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
            (Submodule.smul_mem _ _ (Submodule.subset_span
              (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))))
      rw [hw2, zero_smul, add_zero] at hw
      have h2 := Fintype.linearIndependent_iff.mp hpq_ind ![w 0, w 1] (by
        simpa [Fin.sum_univ_two] using hw)
      intro i; fin_cases i
      · exact h2 0
      · exact h2 1
      · exact hw2
    refine ⟨hind3, ?_⟩
    let Sabz : Submodule K (MvPolynomial σ K) :=
      V.V₁ ⊔ Submodule.span K ({aOf R, bOf R, zOf R} : Set _)
    have hSabz_lin : Sabz ≤ linearForms σ K := sup_le V.hV₁ (by
      rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl) <;> assumption)
    have hle_z : V.V₁ ⊔ (K ∙ zOf R) ≤ Sabz :=
      sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr
        (Submodule.mem_sup_right (Submodule.subset_span (by simp))))
    have hpq_in : p₀ * q₀ ∈ Algebra.adjoin K (Sabz : Set _) := by
      have hab_eq : p₀ * q₀ = aOf R * bOf R - xOf R * yOf R := by
        linear_combination -h3 + h1 - hP₃_pq
      rw [hab_eq]
      exact Subalgebra.sub_mem _
        (Subalgebra.mul_mem _
          (Algebra.subset_adjoin (Submodule.mem_sup_right (Submodule.subset_span (by simp))))
          (Algebra.subset_adjoin (Submodule.mem_sup_right (Submodule.subset_span (by simp)))))
        (Subalgebra.mul_mem _ (Algebra.subset_adjoin (hle_z hx_z))
          (Algebra.subset_adjoin (hle_z hy_z)))
    have hpq_rk1 : quadRank (p₀ * q₀) = 1 :=
      (quadRank_eq_one_iff (mul_mem_quadForms hp₀ hq₀)).mpr
        ⟨by rwa [← hP₃_pq], p₀, hp₀, q₀, hq₀, rfl⟩
    have hdec_pq : IsQuadDecomp (p₀ * q₀) 1 ![p₀] ![q₀] :=
      ⟨fun i ↦ by fin_cases i; exact hp₀, fun i ↦ by fin_cases i; exact hq₀, by simp⟩
    have hle_Sabz := linSpaceOld_le_of_mem_adjoin hSabz_lin hpq_in
    have hp_in : p₀ ∈ Sabz := hle_Sabz (minimal_repr_span_eq_linSpaceOld_of_eq hdec_pq hpq_rk1 ▸
      Submodule.subset_span (Or.inl ⟨0, rfl⟩))
    have hq_in : q₀ ∈ Sabz := hle_Sabz (minimal_repr_span_eq_linSpaceOld_of_eq hdec_pq hpq_rk1 ▸
      Submodule.subset_span (Or.inr ⟨0, rfl⟩))
    have hsub_q : ∀ {u : MvPolynomial σ K} (hu : u ∈ linearForms σ K), u ∈ Sabz →
        V.toLinearQuot hu ∈ Submodule.span K
          ({V.toLinearQuot ha_lin, V.toLinearQuot hb_lin, V.toLinearQuot hz_lin} :
            Set (LinearQuot V)) := by
      intro u hu huS
      rcases Submodule.mem_sup.mp huS with ⟨v, hvV, w, hwS, rfl⟩
      have hw_lin : w ∈ linearForms σ K := by
        have := Submodule.sub_mem _ hu (V.hV₁ hvV); simpa using this
      have hmk : V.toLinearQuot hu = V.toLinearQuot hw_lin := by
        have h' : (⟨v + w, hu⟩ : linearForms σ K) = ⟨v, V.hV₁ hvV⟩ + ⟨w, hw_lin⟩ := rfl
        have hv0 : V.mkLinearQuot ⟨v, V.hV₁ hvV⟩ = 0 :=
          (V.toLinearQuot_eq_zero_iff (V.hV₁ hvV)).mpr hvV
        change V.mkLinearQuot _ = _
        rw [h', map_add, hv0, zero_add]; rfl
      rw [hmk]
      have hwS' : w ∈ (K ∙ aOf R) ⊔ ((K ∙ bOf R) ⊔ (K ∙ zOf R)) := by
        simpa [Submodule.span_insert] using hwS
      rcases Submodule.mem_sup.mp hwS' with ⟨w₁, hw₁, w₂₃, hw₂₃, rfl⟩
      rcases Submodule.mem_sup.mp hw₂₃ with ⟨w₂, hw₂, w₃, hw₃, rfl⟩
      obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
      obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hw₂
      obtain ⟨c₃, rfl⟩ := Submodule.mem_span_singleton.mp hw₃
      have h2 : V.toLinearQuot hw_lin =
          c₁ • V.toLinearQuot ha_lin + c₂ • V.toLinearQuot hb_lin +
            c₃ • V.toLinearQuot hz_lin := by
        have h' : (⟨c₁ • aOf R + (c₂ • bOf R + c₃ • zOf R), hw_lin⟩ : linearForms σ K) =
            c₁ • ⟨aOf R, ha_lin⟩ + c₂ • ⟨bOf R, hb_lin⟩ + c₃ • ⟨zOf R, hz_lin⟩ := by
          apply Subtype.ext; simp [add_assoc]
        change V.mkLinearQuot _ = _
        rw [h', map_add, map_add, map_smul, map_smul, map_smul]; rfl
      rw [h2]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span
          (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
        (Submodule.smul_mem _ _ (Submodule.subset_span
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
    have hle_quot : Submodule.span K ({V.toLinearQuot hp₀, V.toLinearQuot hq₀,
        V.toLinearQuot hz_lin} : Set (LinearQuot V)) ≤
        Submodule.span K ({V.toLinearQuot ha_lin, V.toLinearQuot hb_lin,
          V.toLinearQuot hz_lin} : Set (LinearQuot V)) := by
      rw [Submodule.span_le]
      rintro _ (rfl | rfl | rfl)
      · exact hsub_q hp₀ hp_in
      · exact hsub_q hq₀ hq_in
      · exact Submodule.subset_span (by simp)
    have hfin_lhs : Module.finrank K (Submodule.span K ({V.toLinearQuot hp₀, V.toLinearQuot hq₀,
        V.toLinearQuot hz_lin} : Set (LinearQuot V))) = 3 := by
      rw [set_triple_eq_range, finrank_span_eq_card hind3, Fintype.card_fin]
    have hfin_rhs : Module.finrank K (Submodule.span K
        ({V.toLinearQuot ha_lin, V.toLinearQuot hb_lin, V.toLinearQuot hz_lin} :
          Set (LinearQuot V))) ≤ 3 := finrank_span_triple_le_three _ _ _
    have : FiniteDimensional K (Submodule.span K
        ({V.toLinearQuot ha_lin, V.toLinearQuot hb_lin, V.toLinearQuot hz_lin} :
          Set (LinearQuot V))) :=
      FiniteDimensional.span_of_finite K (Set.toFinite _)
    exact Submodule.eq_of_le_of_finrank_le hle_quot (by omega)
  have hsub_bad : B₃ ⊆ cleanBadSet V hU₃_lin F := by
    intro R hR
    have hRB₂ := hB₃_sub hR
    obtain ⟨hR_not, hcR0, -, -, -, -, -, -, hx_lin, hy_lin, ha_lin, hb_lin,
      -, -, ha0, hb0, h1, h3, hz_lin, -, hx_z, hy_z⟩ := hB₂_spec R hRB₂
    have hzR_in_U₃ : zOf R ∈ V.V₁ ⊔ U₃ := by
      by_cases hRR₁ : R = R₁
      · subst hRR₁
        exact Submodule.mem_sup_right (Submodule.subset_span (by simp))
      · let Szz : Submodule K (MvPolynomial σ K) :=
          V.V₁ ⊔ Submodule.span K ({zOf R₁, zOf R} : Set _)
        have hSzz_lin : Szz ≤ linearForms σ K := sup_le V.hV₁ (by
          rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption)
        have hab_diff : aOf R₁ * bOf R₁ - aOf R * bOf R ∈ Algebra.adjoin K (Szz : Set _) := by
          have heq : aOf R₁ * bOf R₁ - aOf R * bOf R = xOf R₁ * yOf R₁ - xOf R * yOf R := by
            have e1 : aOf R₁ * bOf R₁ - xOf R₁ * yOf R₁ = p₀ * q₀ := by
              linear_combination h3_1 - h1_1 + hP₃_pq
            have e2 : aOf R * bOf R - xOf R * yOf R = p₀ * q₀ := by
              linear_combination h3 - h1 + hP₃_pq
            linear_combination e1 - e2
          rw [heq]
          have hle1 : V.V₁ ⊔ (K ∙ zOf R₁) ≤ Szz :=
            sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr
              (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_insert _ _))))
          have hle2 : V.V₁ ⊔ (K ∙ zOf R) ≤ Szz :=
            sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr
              (Submodule.mem_sup_right (Submodule.subset_span
                (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
          exact Subalgebra.sub_mem _
            (Subalgebra.mul_mem _ (Algebra.subset_adjoin (hle1 hx1_z))
              (Algebra.subset_adjoin (hle1 hy1_z)))
            (Subalgebra.mul_mem _ (Algebra.subset_adjoin (hle2 hx_z))
              (Algebra.subset_adjoin (hle2 hy_z)))
        have hneq_ab : aOf R₁ * bOf R₁ ≠ aOf R * bOf R := by
          intro heq
          have hR_prop : R = ((cR R)⁻¹ * cR R₁) • R₁ := by
            have h' : cR R • R = cR R₁ • R₁ := by rw [h3, h3_1, heq]
            calc
              R = (cR R)⁻¹ • (cR R • R) := (inv_smul_smul₀ hcR0 _).symm
              _ = ((cR R)⁻¹ * cR R₁) • R₁ := by rw [h', smul_smul]
          have hR₁B := hB₂_sub hR₁B₂
          have hRB := hB₂_sub hRB₂
          have hind := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg
            (Finset.mem_filter.mp (hsp3.2.2.2.2.2 (Finset.mem_inter.mp hR₁B).2)).1
            (Finset.mem_filter.mp (hsp3.2.2.2.2.2 (Finset.mem_inter.mp hRB).2)).1 (Ne.symm hRR₁)
          exact (linearIndependent_pair_iff_not_proportional
            ((isDeltaRadSG2Config_iff.mp hcfg).2.2.1 R₁ (Finset.mem_filter.mp (hsp3.2.2.2.2.2
              (Finset.mem_inter.mp hR₁B).2)).1).ne_zero).mp hind _ hR_prop
        have hcoll := almost_minimal_collapse_poly_ring hSzz_lin ha1_lin hb1_lin ha_lin hb_lin
          ha10 hb10 ha0 hb0 hneq_ab hab_diff
        have hquot_eq_both : ∃ M : Submodule K (LinearQuot V),
            Module.Finite K M ∧ Module.finrank K M ≤ 3 ∧
            Submodule.span K ({V.toLinearQuot hp₀, V.toLinearQuot hq₀,
                V.toLinearQuot hz1_lin} : Set (LinearQuot V)) ≤ M ∧
            Submodule.span K ({V.toLinearQuot hp₀, V.toLinearQuot hq₀,
                V.toLinearQuot hz_lin} : Set (LinearQuot V)) ≤ M := by
          have hlift : ∀ (ℓ : MvPolynomial σ K) (hℓ : ℓ ∈ linearForms σ K),
              (aOf R₁ ∈ Szz ⊔ (K ∙ ℓ) ∧ bOf R₁ ∈ Szz ⊔ (K ∙ ℓ) ∧
                aOf R ∈ Szz ⊔ (K ∙ ℓ) ∧ bOf R ∈ Szz ⊔ (K ∙ ℓ)) →
              ∃ M : Submodule K (LinearQuot V), Module.Finite K M ∧ Module.finrank K M ≤ 3 ∧
                Submodule.span K ({V.toLinearQuot hp₀, V.toLinearQuot hq₀,
                    V.toLinearQuot hz1_lin} : Set (LinearQuot V)) ≤ M ∧
                Submodule.span K ({V.toLinearQuot hp₀, V.toLinearQuot hq₀,
                    V.toLinearQuot hz_lin} : Set (LinearQuot V)) ≤ M := by
            intro ℓ hℓ ⟨ha1_in, hb1_in, ha_in, hb_in⟩
            let M := Submodule.span K ({V.toLinearQuot hz1_lin, V.toLinearQuot hz_lin,
              V.toLinearQuot hℓ} : Set (LinearQuot V))
            have hM_fin : Module.Finite K M :=
              FiniteDimensional.span_of_finite K (Set.toFinite _)
            have hM_dim : Module.finrank K M ≤ 3 := finrank_span_triple_le_three _ _ _
            have hmemM : ∀ {u : MvPolynomial σ K} (hu : u ∈ linearForms σ K),
                u ∈ Szz ⊔ (K ∙ ℓ) → V.toLinearQuot hu ∈ M := by
              intro u hu huM
              rcases Submodule.mem_sup.mp huM with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
              rcases Submodule.mem_sup.mp hu₁ with ⟨v, hvV, w, hw, rfl⟩
              obtain ⟨c₁, c₂, hcw⟩ := Submodule.mem_span_pair.mp hw
              obtain ⟨c₃, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
              have h' : (⟨v + w + c₃ • ℓ, hu⟩ : linearForms σ K) =
                  ⟨v, V.hV₁ hvV⟩ + c₁ • ⟨zOf R₁, hz1_lin⟩ + c₂ • ⟨zOf R, hz_lin⟩ +
                    c₃ • ⟨ℓ, hℓ⟩ := by
                apply Subtype.ext; simp [← hcw, add_assoc]
              have hv0 : V.mkLinearQuot ⟨v, V.hV₁ hvV⟩ = 0 :=
                (V.toLinearQuot_eq_zero_iff (V.hV₁ hvV)).mpr hvV
              change V.mkLinearQuot _ ∈ M
              rw [h', map_add, map_add, map_add, map_smul, map_smul, map_smul, hv0, zero_add]
              exact Submodule.add_mem _ (Submodule.add_mem _
                (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
                (Submodule.smul_mem _ _ (Submodule.subset_span
                  (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))
                (Submodule.smul_mem _ _ (Submodule.subset_span
                  (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
            refine ⟨M, hM_fin, hM_dim, ?_, ?_⟩
            · rw [(hdim3_R hR₁B₃ ha1_lin hb1_lin hz1_lin).2, Submodule.span_le]
              rintro _ (rfl | rfl | rfl)
              · exact hmemM _ ha1_in
              · exact hmemM _ hb1_in
              · exact Submodule.subset_span (Set.mem_insert _ _)
            · rw [(hdim3_R hR ha_lin hb_lin hz_lin).2, Submodule.span_le]
              rintro _ (rfl | rfl | rfl)
              · exact hmemM _ ha_in
              · exact hmemM _ hb_in
              · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
          rcases hcoll with ⟨h1', h2', h3', h4'⟩ | ⟨ℓ, hℓ, -, h1', h2', h3', h4'⟩
          · exact hlift 0 (Submodule.zero_mem _)
              ⟨Submodule.mem_sup_left h1', Submodule.mem_sup_left h2',
               Submodule.mem_sup_left h3', Submodule.mem_sup_left h4'⟩
          · exact hlift ℓ hℓ ⟨h1', h2', h3', h4'⟩
        obtain ⟨M, hM_fin, hM_dim, hle1, hle2⟩ := hquot_eq_both
        have hfin1 : Module.finrank K (Submodule.span K ({V.toLinearQuot hp₀, V.toLinearQuot hq₀,
            V.toLinearQuot hz1_lin} : Set (LinearQuot V))) = 3 := by
          rw [set_triple_eq_range, finrank_span_eq_card (hdim3_R hR₁B₃ ha1_lin hb1_lin hz1_lin).1,
            Fintype.card_fin]
        have : FiniteDimensional K M := hM_fin
        have hMeq : Submodule.span K ({V.toLinearQuot hp₀, V.toLinearQuot hq₀,
            V.toLinearQuot hz1_lin} : Set (LinearQuot V)) = M :=
          Submodule.eq_of_le_of_finrank_le hle1 (by omega)
        have hzR_qmem : V.toLinearQuot hz_lin ∈ Submodule.span K
            ({V.toLinearQuot hp₀, V.toLinearQuot hq₀, V.toLinearQuot hz1_lin} :
              Set (LinearQuot V)) :=
          hMeq.symm ▸ hle2 (Submodule.subset_span (by simp))
        have hzR_qmem' : V.toLinearQuot hz_lin ∈
            (K ∙ V.toLinearQuot hp₀) ⊔ ((K ∙ V.toLinearQuot hq₀) ⊔
              (K ∙ V.toLinearQuot hz1_lin)) := by
          simpa [Submodule.span_insert] using hzR_qmem
        rcases Submodule.mem_sup.mp hzR_qmem' with ⟨w₁, hw₁, w₂₃, hw₂₃, hqeq⟩
        rcases Submodule.mem_sup.mp hw₂₃ with ⟨w₂, hw₂, w₃, hw₃, rfl⟩
        obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
        obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hw₂
        obtain ⟨c₃, rfl⟩ := Submodule.mem_span_singleton.mp hw₃
        have hdiff_lin : zOf R - (c₁ • p₀ + c₂ • q₀ + c₃ • zOf R₁) ∈ linearForms σ K :=
          Submodule.sub_mem _ hz_lin (Submodule.add_mem _ (Submodule.add_mem _
            (Submodule.smul_mem _ _ hp₀) (Submodule.smul_mem _ _ hq₀))
            (Submodule.smul_mem _ _ hz1_lin))
        have hdiffV : zOf R - (c₁ • p₀ + c₂ • q₀ + c₃ • zOf R₁) ∈ V.V₁ := by
          rw [← V.toLinearQuot_eq_zero_iff hdiff_lin]
          have h' : (⟨zOf R - (c₁ • p₀ + c₂ • q₀ + c₃ • zOf R₁), hdiff_lin⟩ : linearForms σ K) =
              ⟨zOf R, hz_lin⟩ - (c₁ • ⟨p₀, hp₀⟩ + (c₂ • ⟨q₀, hq₀⟩ + c₃ • ⟨zOf R₁, hz1_lin⟩)) := by
            apply Subtype.ext; simp [add_assoc]
          change V.mkLinearQuot _ = 0
          rw [h', map_sub, map_add, map_add, map_smul, map_smul, map_smul]
          change V.toLinearQuot hz_lin - (c₁ • V.toLinearQuot hp₀ +
            (c₂ • V.toLinearQuot hq₀ + c₃ • V.toLinearQuot hz1_lin)) = 0
          rw [hqeq, sub_self]
        have heq : zOf R = (zOf R - (c₁ • p₀ + c₂ • q₀ + c₃ • zOf R₁)) +
            (c₁ • p₀ + c₂ • q₀ + c₃ • zOf R₁) := by abel
        rw [heq]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hdiffV) (Submodule.mem_sup_right
          (Submodule.add_mem _ (Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))))
    have hle_U : V.V₁ ⊔ (K ∙ zOf R) ≤ V.V₁ ⊔ U₃ :=
      sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hzR_in_U₃)
    have hR_aug : R ∈ (V.addLinear hU₃_lin).subalgebra := by
      have hR_eq' : R = (cR R)⁻¹ • (α • P₁ - xOf R * yOf R) := by
        rw [← h1, inv_smul_smul₀ hcR0]
      rw [hR_eq']
      exact Subalgebra.smul_mem _ (Subalgebra.sub_mem _
        (V.subalgebra_le_addLinear hU₃_lin (Subalgebra.smul_mem _ hP₁_alg _))
        ((V.addLinear hU₃_lin).adjoin_V₁_le_subalgebra (Subalgebra.mul_mem _
          (Algebra.subset_adjoin (hle_U hx_z))
          (Algebra.subset_adjoin (hle_U hy_z))))) _
    exact mem_cleanBadSet_of_rank_one_aug hcfg hP₁q hP₁_alg hP₃
      (Finset.mem_inter.mp (hB₂_sub hRB₂)).2 hR_not hcR0 hx_lin hy_lin h1 hU₃_lin hR_aug
  have hlt := hcl.card_cleanBadSet_lt hFne hU₃_lin hU₃_dim
  have hle : (B₃.card : ℝ) ≤ ((cleanBadSet V hU₃_lin F).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub_bad
  linarith

/-- Case (b) (`P₃ ∉ V.ideal`) of **Lemma (, Item 2,
`fdeg.tex:188-228`)**. -/
theorem aux_control_FDeg_caseB {σ K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [DecidableEq (MvPolynomial σ K)]
    {δ γ : ℝ} {F : Finset (MvPolynomial σ K)} (hcfg : IsDeltaRadSG2Config δ F)
    {V : GradedPair σ K} (hcl : IsCleanSpace 17 γ F V)
    {P₁ P₂ P₃ : MvPolynomial σ K}
    (hP₁ : P₁ ∈ FDegRem F (δ / 10)) (hP₃ : P₃ ∈ FDegRem F (δ / 10))
    (hP₁_alg : P₁ ∈ V.subalgebra) (hP₃_not : P₃ ∉ V.subalgebra) (hP₃_not_id : P₃ ∉ V.ideal)
    (hB : 4 * γ * (F.card : ℝ) + 2 <
      ((FdegRel δ F P₁ ∩ FdegRel δ F P₂ ∩ FdegRel δ F P₃).card : ℝ))
    {B₂ : Finset (MvPolynomial σ K)} {α : K} {p₀ q₀ : MvPolynomial σ K}
    {cR : MvPolynomial σ K → K} {xOf yOf aOf bOf zOf : MvPolynomial σ K → MvPolynomial σ K}
    (hB₂_sub : B₂ ⊆ FdegRel δ F P₁ ∩ FdegRel δ F P₂ ∩ FdegRel δ F P₃)
    (hB₂_ge : ((FdegRel δ F P₁ ∩ FdegRel δ F P₂ ∩ FdegRel δ F P₃).card : ℝ) -
        2 * γ * (F.card : ℝ) ≤ (B₂.card : ℝ))
    (hp₀ : p₀ ∈ linearForms σ K) (hq₀ : q₀ ∈ linearForms σ K)
    (hdiff_ne : P₃ - α • P₁ ≠ 0) (hP₃_pq : P₃ - α • P₁ = p₀ * q₀)
    (hB₂_spec : ∀ R ∈ B₂,
      R ∉ V.subalgebra ∧ cR R ≠ 0 ∧
      (R, xOf R) ∈ Gdeg δ F P₁ ∧ (R, aOf R) ∈ Gdeg δ F P₃ ∧
      xOf R ∈ F1Rel F P₁ ∧ aOf R ∈ F1Rel F P₃ ∧ xOf R ∈ F1 F ∧ aOf R ∈ F1 F ∧
      xOf R ∈ linearForms σ K ∧ yOf R ∈ linearForms σ K ∧
      aOf R ∈ linearForms σ K ∧ bOf R ∈ linearForms σ K ∧
      xOf R ≠ 0 ∧ yOf R ≠ 0 ∧ aOf R ≠ 0 ∧ bOf R ≠ 0 ∧
      cR R • R = α • P₁ - xOf R * yOf R ∧ cR R • R = P₃ - aOf R * bOf R ∧
      zOf R ∈ linearForms σ K ∧ zOf R ∉ V.V₁ ∧
      xOf R ∈ V.V₁ ⊔ (K ∙ zOf R) ∧ yOf R ∈ V.V₁ ⊔ (K ∙ zOf R)) :
    IsUnivariateOver V P₃ ∧
      ∃ (z : MvPolynomial σ K) (hz : z ∈ linearForms σ K),
        z ∉ V.V₁ ∧ relLinQuot V P₃ = K ∙ V.toLinearQuot hz ∧
        ∃ (t : ℕ) (x a : Fin t → MvPolynomial σ K),
          ((FdegRel δ F P₁ ∩ FdegRel δ F P₂ ∩ FdegRel δ F P₃).card : ℝ) -
              3 * γ * (F.card : ℝ) - 2 ≤ (t : ℝ) ∧
          Function.Injective x ∧ Function.Injective a ∧
          ∀ i : Fin t,
            x i ∈ F1Rel F P₁ ∧ a i ∈ F1Rel F P₃ ∧
            x i ∈ F1 F ∧ a i ∈ F1 F ∧ x i ∉ V.V₁ ∧ a i ∉ V.V₁ ∧
            ∃ (hx : x i ∈ linearForms σ K) (ha : a i ∈ linearForms σ K),
              LinearIndependent K ![V.toLinearQuot hz, V.toLinearQuot hx] ∧
              LinearIndependent K ![V.toLinearQuot hz, V.toLinearQuot ha] ∧
              LinearIndependent K ![V.toLinearQuot hx, V.toLinearQuot ha] ∧
              V.toLinearQuot hz ∈ Submodule.span K
                ({V.toLinearQuot hx, V.toLinearQuot ha} : Set (LinearQuot V)) := by
  classical
  have hrob : IsRobustSpace 17 V := (isCleanSpace_iff.mp hcl).2.2.2.1
  have hP₁F2 : P₁ ∈ F2 F := mem_F2_of_mem_FDegRem hP₁
  have hP₃F2 : P₃ ∈ F2 F := mem_F2_of_mem_FDegRem hP₃
  have hP₁q : P₁ ∈ quadForms σ K := (Finset.mem_filter.mp hP₁F2).2
  have hP₃F : P₃ ∈ F := (Finset.mem_filter.mp hP₃F2).1
  have hP₃q : P₃ ∈ quadForms σ K := (Finset.mem_filter.mp hP₃F2).2
  have hFne : F.Nonempty := ⟨P₃, hP₃F⟩
  have hsp1 := Gdeg_spec hcfg hP₁
  have hsp3 := Gdeg_spec hcfg hP₃
  have hp₀_notV : p₀ ∉ V.V₁ := fun hpV ↦ hP₃_not_id (by
    have heq : P₃ = α • P₁ + p₀ * q₀ := by rw [← hP₃_pq]; abel
    rw [heq]
    exact Ideal.add_mem _
      (mem_ideal_of_mem_subalgebra_quadForms V (Submodule.smul_mem _ α hP₁q)
        (Subalgebra.smul_mem _ hP₁_alg α))
      (Ideal.mul_mem_right q₀ _ (Ideal.subset_span (Submodule.mem_sup_left hpV))))
  have hq₀_notV : q₀ ∉ V.V₁ := fun hqV ↦ hP₃_not_id (by
    have heq : P₃ = α • P₁ + p₀ * q₀ := by rw [← hP₃_pq]; abel
    rw [heq]
    exact Ideal.add_mem _
      (mem_ideal_of_mem_subalgebra_quadForms V (Submodule.smul_mem _ α hP₁q)
        (Subalgebra.smul_mem _ hP₁_alg α))
      (Ideal.mul_mem_left _ p₀ (Ideal.subset_span (Submodule.mem_sup_left hqV))))
  let Wpq : Submodule K (MvPolynomial σ K) := Submodule.span K ({p₀, q₀} : Set _)
  have : Module.Finite K Wpq := FiniteDimensional.span_of_finite K (Set.toFinite _)
  have hWpq_lin : Wpq ≤ linearForms σ K := by
    rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption
  have hWpq_dim : Module.finrank K Wpq ≤ 8 := by
    have h1 := finrank_span_le_card (R := K) ({p₀, q₀} : Set (MvPolynomial σ K))
    have h2 : (({p₀, q₀} : Set (MvPolynomial σ K)).toFinset).card ≤ 2 := by
      simpa using Finset.card_insert_le p₀ {q₀}
    exact (h1.trans h2).trans (by omega)
  let L₁ := B₂.filter fun R ↦ zOf R ∈ V.V₁ ⊔ Wpq
  have hL₁_le : (L₁.card : ℝ) ≤ γ * (F.card : ℝ) := by
    have hsub : L₁ ⊆ cleanBadSet V hWpq_lin F := by
      intro R hRL₁
      have hRB₂ := (Finset.mem_filter.mp hRL₁).1
      have hz_in := (Finset.mem_filter.mp hRL₁).2
      obtain ⟨hR_not, hcR0, -, -, -, -, -, -, hx_lin, hy_lin, -, -, -, -, -, -, h1, -,
        -, -, hx_z, hy_z⟩ := hB₂_spec R hRB₂
      have hle_sup : V.V₁ ⊔ (K ∙ zOf R) ≤ V.V₁ ⊔ Wpq :=
        sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hz_in)
      have hR_aug : R ∈ (V.addLinear hWpq_lin).subalgebra := by
        have hR_eq' : R = (cR R)⁻¹ • (α • P₁ - xOf R * yOf R) := by
          rw [← h1, inv_smul_smul₀ hcR0]
        rw [hR_eq']
        exact Subalgebra.smul_mem _ (Subalgebra.sub_mem _
          (V.subalgebra_le_addLinear hWpq_lin (Subalgebra.smul_mem _ hP₁_alg _))
          ((V.addLinear hWpq_lin).adjoin_V₁_le_subalgebra (Subalgebra.mul_mem _
            (Algebra.subset_adjoin (hle_sup hx_z))
            (Algebra.subset_adjoin (hle_sup hy_z))))) _
      exact mem_cleanBadSet_of_rank_one_aug hcfg hP₁q hP₁_alg hP₃
        (Finset.mem_inter.mp (hB₂_sub hRB₂)).2 hR_not hcR0 hx_lin hy_lin h1 hWpq_lin hR_aug
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
      (hcl.card_cleanBadSet_lt hFne hWpq_lin hWpq_dim).le
  let B₃ := B₂ \ L₁
  have hB₃_ge : ((FdegRel δ F P₁ ∩ FdegRel δ F P₂ ∩ FdegRel δ F P₃).card : ℝ) -
      3 * γ * (F.card : ℝ) ≤ (B₃.card : ℝ) := by
    have hcard : B₃.card + L₁.card = B₂.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hcard_r : (B₃.card : ℝ) + (L₁.card : ℝ) = (B₂.card : ℝ) := by exact_mod_cast hcard
    linarith
  have hB₃_gt_γ : γ * (F.card : ℝ) < (B₃.card : ℝ) := by linarith
  obtain ⟨φV, hφV_0, -, hφV_lin, -, -, -⟩ := exists_modSubspaceEnd V.hV₁
  obtain ⟨φW, hφW_0, -, hφW_lin, -, -, -⟩ := exists_modSubspaceEnd (sup_le V.hV₁ hWpq_lin)
  have hB₃_outside : ∀ R ∈ B₃,
      zOf R ∉ V.V₁ ⊔ Wpq ∧ xOf R ∉ V.V₁ ⊔ Wpq ∧ yOf R ∉ V.V₁ ⊔ Wpq ∧
      aOf R ∉ V.V₁ ⊔ Wpq ∧ bOf R ∉ V.V₁ ⊔ Wpq := by
    intro R hR
    have hRB₂ := (Finset.mem_sdiff.mp hR).1
    have hnotL₁ := (Finset.mem_sdiff.mp hR).2
    obtain ⟨hR_notV, hcR0, -, -, -, -, -, -, hx_lin, hy_lin, ha_lin, hb_lin,
      hx0, hy0, -, -, h1, h3, hz_lin, -, hx_z, hy_z⟩ := hB₂_spec R hRB₂
    have hzR_not : zOf R ∉ V.V₁ ⊔ Wpq := fun h ↦ hnotL₁ (Finset.mem_filter.mpr ⟨hRB₂, h⟩)
    have hab_eq : aOf R * bOf R - xOf R * yOf R = p₀ * q₀ := by
      linear_combination h3 - h1 + hP₃_pq
    rcases Submodule.mem_sup.mp hx_z with ⟨x', hx'V, ux, hux, hxeq⟩
    obtain ⟨μ, rfl⟩ := Submodule.mem_span_singleton.mp hux
    rcases Submodule.mem_sup.mp hy_z with ⟨y', hy'V, uy, huy, hyeq⟩
    obtain ⟨ν, rfl⟩ := Submodule.mem_span_singleton.mp huy
    have hφW_z0 : φW (zOf R) ≠ 0 := by
      intro h0
      have hm := (hφW_lin _ hz_lin).2; rw [h0, sub_zero] at hm; exact hzR_not hm
    have hφW_eq : φW (aOf R) * φW (bOf R) = (μ * ν) • (φW (zOf R)) ^ 2 := by
      have h := congrArg φW hab_eq
      have hpW : φW p₀ = 0 :=
        hφW_0 p₀ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_insert _ _)))
      have hqW : φW q₀ = 0 := hφW_0 q₀ (Submodule.mem_sup_right
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      have hxW : φW (xOf R) = μ • φW (zOf R) := by
        rw [← hxeq, map_add, map_smul, hφW_0 x' (Submodule.mem_sup_left hx'V), zero_add]
      have hyW : φW (yOf R) = ν • φW (zOf R) := by
        rw [← hyeq, map_add, map_smul, hφW_0 y' (Submodule.mem_sup_left hy'V), zero_add]
      rw [map_sub, map_mul, map_mul, map_mul, hpW, zero_mul, hxW, hyW] at h
      simp only [MvPolynomial.smul_eq_C_mul, map_mul] at h ⊢
      linear_combination h
    have hμν_ne : μ * ν ≠ 0 := by
      intro h0
      have hφV_xy : φV (xOf R) * φV (yOf R) = 0 := by
        have hxV : φV (xOf R) = μ • φV (zOf R) := by
          rw [← hxeq, map_add, map_smul, hφV_0 x' hx'V, zero_add]
        have hyV : φV (yOf R) = ν • φV (zOf R) := by
          rw [← hyeq, map_add, map_smul, hφV_0 y' hy'V, zero_add]
        rw [hxV, hyV, smul_mul_smul_comm, h0, zero_smul]
      have hφV_ab : φV (aOf R) * φV (bOf R) = φV p₀ * φV q₀ := by
        have h := congrArg φV hab_eq
        rw [map_sub, map_mul, map_mul, map_mul, hφV_xy, sub_zero] at h
        exact h
      have hφp0 : φV p₀ ≠ 0 := fun h ↦ hp₀_notV (by
        have := (hφV_lin p₀ hp₀).2; rwa [h, sub_zero] at this)
      have hφq0 : φV q₀ ≠ 0 := fun h ↦ hq₀_notV (by
        have := (hφV_lin q₀ hq₀).2; rwa [h, sub_zero] at this)
      have ha_inW : aOf R ∈ V.V₁ ⊔ Wpq ∧ bOf R ∈ V.V₁ ⊔ Wpq := by
        have hφa0 : φV (aOf R) ≠ 0 := fun h ↦ mul_ne_zero hφp0 hφq0 (by
          rw [← hφV_ab, h, zero_mul])
        have hap : Prime (φV (aOf R)) := UniqueFactorizationMonoid.irreducible_iff_prime.mp
          (irreducible_of_mem_linearForms (hφV_lin _ ha_lin).1 hφa0)
        have hpair : ∀ {u₁ u₂ : MvPolynomial σ K}, u₁ ∈ Wpq → u₂ ∈ Wpq →
            u₁ ∈ linearForms σ K → u₂ ∈ linearForms σ K →
            φV (aOf R) * φV (bOf R) = φV u₁ * φV u₂ → φV (aOf R) ∣ φV u₁ →
            aOf R ∈ V.V₁ ⊔ Wpq ∧ bOf R ∈ V.V₁ ⊔ Wpq := by
          intro u₁ u₂ hu₁W hu₂W hu₁_lin hu₂_lin hmul hd
          obtain ⟨t, ht⟩ := exists_smul_eq_of_dvd_linearForms
            (hφV_lin _ ha_lin).1 (hφV_lin u₁ hu₁_lin).1 hφa0 hd
          have ht0 : t ≠ 0 := fun h0 ↦ mul_ne_zero hφp0 hφq0 (by
            rw [← hφV_ab, hmul, ht, h0, zero_smul, zero_mul])
          have ha_mem : aOf R ∈ V.V₁ ⊔ Wpq := by
            have h' : φV (aOf R - t⁻¹ • u₁) = 0 := by
              rw [map_sub, map_smul, ht, inv_smul_smul₀ ht0, sub_self]
            have h2 := (hφV_lin (aOf R - t⁻¹ • u₁)
              (Submodule.sub_mem _ ha_lin (Submodule.smul_mem _ t⁻¹ hu₁_lin))).2
            rw [h', sub_zero] at h2
            have heq : aOf R = (aOf R - t⁻¹ • u₁) + t⁻¹ • u₁ := by abel
            rw [heq]; exact Submodule.add_mem _ (Submodule.mem_sup_left h2)
              (Submodule.mem_sup_right (Wpq.smul_mem _ hu₁W))
          have hφb : φV (bOf R) = t • φV u₂ := by
            apply mul_left_cancel₀ hφa0
            rw [hmul, ht]; simp only [MvPolynomial.smul_eq_C_mul]; ring
          have hb_mem : bOf R ∈ V.V₁ ⊔ Wpq := by
            have h' : φV (bOf R - t • u₂) = 0 := by rw [map_sub, map_smul, hφb, sub_self]
            have h2 := (hφV_lin (bOf R - t • u₂)
              (Submodule.sub_mem _ hb_lin (Submodule.smul_mem _ t hu₂_lin))).2
            rw [h', sub_zero] at h2
            have heq : bOf R = (bOf R - t • u₂) + t • u₂ := by abel
            rw [heq]; exact Submodule.add_mem _ (Submodule.mem_sup_left h2)
              (Submodule.mem_sup_right (Wpq.smul_mem _ hu₂W))
          exact ⟨ha_mem, hb_mem⟩
        rcases hap.dvd_or_dvd ⟨φV (bOf R), hφV_ab.symm⟩ with hd1 | hd2
        · exact hpair (Submodule.subset_span (Set.mem_insert _ _))
            (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
            hp₀ hq₀ hφV_ab hd1
        · exact hpair (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
            (Submodule.subset_span (Set.mem_insert _ _))
            hq₀ hp₀ (hφV_ab.trans (mul_comm _ _)) hd2
      have hxy_inW : xOf R * yOf R ∈ Algebra.adjoin K ((V.V₁ ⊔ Wpq : Submodule K _) : Set _) := by
        have heq : xOf R * yOf R = aOf R * bOf R - p₀ * q₀ := by linear_combination -hab_eq
        rw [heq]
        exact Subalgebra.sub_mem _
          (Subalgebra.mul_mem _ (Algebra.subset_adjoin ha_inW.1) (Algebra.subset_adjoin ha_inW.2))
          (Subalgebra.mul_mem _
            (Algebra.subset_adjoin (Submodule.mem_sup_right
              (Submodule.subset_span (Set.mem_insert _ _))))
            (Algebra.subset_adjoin (Submodule.mem_sup_right
              (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))))
      have hxy_rk1 : quadRank (xOf R * yOf R) = 1 :=
        (quadRank_eq_one_iff (mul_mem_quadForms hx_lin hy_lin)).mpr
          ⟨mul_ne_zero hx0 hy0, _, hx_lin, _, hy_lin, rfl⟩
      have hdec_xy : IsQuadDecomp (xOf R * yOf R) 1 ![xOf R] ![yOf R] :=
        ⟨fun i ↦ by fin_cases i; exact hx_lin, fun i ↦ by fin_cases i; exact hy_lin, by simp⟩
      have hle_W := linSpaceOld_le_of_mem_adjoin (sup_le V.hV₁ hWpq_lin) hxy_inW
      have hxW : xOf R ∈ V.V₁ ⊔ Wpq :=
        hle_W (minimal_repr_span_eq_linSpaceOld_of_eq hdec_xy hxy_rk1 ▸
        Submodule.subset_span (Or.inl ⟨0, rfl⟩))
      have hyW : yOf R ∈ V.V₁ ⊔ Wpq :=
        hle_W (minimal_repr_span_eq_linSpaceOld_of_eq hdec_xy hxy_rk1 ▸
        Submodule.subset_span (Or.inr ⟨0, rfl⟩))
      rcases mul_eq_zero.mp h0 with rfl | rfl
      · have hν0 : ν ≠ 0 := by
          rintro rfl; apply hR_notV
          have hR_eq' : R = (cR R)⁻¹ • (α • P₁ - xOf R * yOf R) := by
            rw [← h1, inv_smul_smul₀ hcR0]
          rw [hR_eq', ← hxeq, ← hyeq]
          simp only [zero_smul, add_zero]
          exact Subalgebra.smul_mem _ (Subalgebra.sub_mem _ (Subalgebra.smul_mem _ hP₁_alg _)
            (V.adjoin_V₁_le_subalgebra (Subalgebra.mul_mem _ (Algebra.subset_adjoin hx'V)
              (Algebra.subset_adjoin hy'V)))) _
        apply hzR_not
        have heq : zOf R = ν⁻¹ • (yOf R - y') := by
          rw [← inv_smul_smul₀ hν0 (zOf R), eq_sub_of_add_eq' hyeq]
        rw [heq]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hyW (Submodule.mem_sup_left hy'V))
      · have hμ0 : μ ≠ 0 := by
          rintro rfl; apply hR_notV
          have hR_eq' : R = (cR R)⁻¹ • (α • P₁ - xOf R * yOf R) := by
            rw [← h1, inv_smul_smul₀ hcR0]
          rw [hR_eq', ← hxeq, ← hyeq]
          simp only [zero_smul, add_zero]
          exact Subalgebra.smul_mem _ (Subalgebra.sub_mem _ (Subalgebra.smul_mem _ hP₁_alg _)
            (V.adjoin_V₁_le_subalgebra (Subalgebra.mul_mem _ (Algebra.subset_adjoin hx'V)
              (Algebra.subset_adjoin hy'V)))) _
        apply hzR_not
        have heq : zOf R = μ⁻¹ • (xOf R - x') := by
          rw [← inv_smul_smul₀ hμ0 (zOf R), eq_sub_of_add_eq' hxeq]
        rw [heq]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hxW (Submodule.mem_sup_left hx'V))
    have hμ0 : μ ≠ 0 := left_ne_zero_of_mul hμν_ne
    have hν0 : ν ≠ 0 := right_ne_zero_of_mul hμν_ne
    have hx_notW : xOf R ∉ V.V₁ ⊔ Wpq := fun hxW ↦ hzR_not (by
      have heq : zOf R = μ⁻¹ • (xOf R - x') := by
        rw [← inv_smul_smul₀ hμ0 (zOf R), eq_sub_of_add_eq' hxeq]
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hxW (Submodule.mem_sup_left hx'V)))
    have hy_notW : yOf R ∉ V.V₁ ⊔ Wpq := fun hyW ↦ hzR_not (by
      have heq : zOf R = ν⁻¹ • (yOf R - y') := by
        rw [← inv_smul_smul₀ hν0 (zOf R), eq_sub_of_add_eq' hyeq]
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hyW (Submodule.mem_sup_left hy'V)))
    have hrhs_ne : (μ * ν) • (φW (zOf R)) ^ 2 ≠ 0 := smul_ne_zero hμν_ne (pow_ne_zero 2 hφW_z0)
    have ha_notW : aOf R ∉ V.V₁ ⊔ Wpq := fun haW ↦ hrhs_ne (by rw [← hφW_eq, hφW_0 _ haW, zero_mul])
    have hb_notW : bOf R ∉ V.V₁ ⊔ Wpq := fun hbW ↦ hrhs_ne (by rw [← hφW_eq, hφW_0 _ hbW, mul_zero])
    exact ⟨hzR_not, hx_notW, hy_notW, ha_notW, hb_notW⟩
  -- Prove `V.toLinearQuot hp₀` and `V.toLinearQuot hq₀` are linearly dependent
  -- (`fdeg.tex:208-218`).
  have hpq_dep : ¬ LinearIndependent K ![V.toLinearQuot hp₀, V.toLinearQuot hq₀] :=
    aux_control_FDeg_caseB_dep hcfg hcl hP₁q hP₃ hP₁_alg hFne hB₂_sub
      Finset.sdiff_subset hB₃_gt_γ hp₀ hq₀ hdiff_ne hP₃_pq hB₂_spec
      (fun R hR ↦ (hB₃_outside R hR).1)
  have hp₀q_ne : V.toLinearQuot hp₀ ≠ 0 :=
    fun h0 ↦ hp₀_notV ((V.toLinearQuot_eq_zero_iff hp₀).mp h0)
  rw [linearIndependent_pair_vec_iff_not_proportional hp₀q_ne] at hpq_dep
  push Not at hpq_dep
  obtain ⟨c₀, hc₀⟩ := hpq_dep
  have hc₀0 : c₀ ≠ 0 := by
    rintro rfl; rw [zero_smul] at hc₀
    exact hq₀_notV ((V.toLinearQuot_eq_zero_iff hq₀).mp hc₀)
  have ha'_V : q₀ - c₀ • p₀ ∈ V.V₁ := by
    have hlin := Submodule.sub_mem _ hq₀ (Submodule.smul_mem _ c₀ hp₀)
    rw [← V.toLinearQuot_eq_zero_iff hlin]
    change V.mkLinearQuot (⟨q₀, hq₀⟩ - c₀ • ⟨p₀, hp₀⟩) = 0
    rw [map_sub, map_smul]; exact sub_eq_zero.mpr hc₀
  obtain ⟨s₀, hs₀⟩ := IsAlgClosed.exists_pow_nat_eq c₀ two_pos
  have hs₀0 : s₀ ≠ 0 := fun h0 ↦ hc₀0 (by rw [← hs₀, h0, zero_pow two_ne_zero])
  let z := s₀ • p₀
  let a := s₀⁻¹ • (q₀ - c₀ • p₀)
  have hz : z ∈ linearForms σ K := Submodule.smul_mem _ _ hp₀
  have hz_not : z ∉ V.V₁ := fun hzV ↦ hp₀_notV (by
    have := V.V₁.smul_mem s₀⁻¹ hzV; rwa [inv_smul_smul₀ hs₀0] at this)
  have haV : a ∈ V.V₁ := V.V₁.smul_mem _ ha'_V
  have ha_lin : a ∈ linearForms σ K := V.hV₁ haV
  have hpq_za : p₀ * q₀ = z * (z + a) := by
    dsimp only [z, a]
    have hq_eq : q₀ = c₀ • p₀ + (q₀ - c₀ • p₀) := by abel
    conv_lhs => rw [hq_eq]
    simp only [MvPolynomial.smul_eq_C_mul, ← hs₀, C_pow]
    have hinv : (C s₀ : MvPolynomial σ K) * C s₀⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hs₀0, map_one]
    linear_combination (p₀ * (q₀ - C s₀ ^ 2 * p₀)) * (-hinv)
  have hP₃_za : P₃ = α • P₁ + z * (z + a) := by rw [← hpq_za, ← hP₃_pq]; abel
  have huniv := isUnivariateOver_of_rank_one_diff hrob hP₁_alg hP₁q hP₃q hP₃_not hz hz_not
    (Submodule.add_mem _ hz ha_lin)
    (Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z))
      (Submodule.mem_sup_left haV)) hP₃_za
  have hWpq_eq_z : V.V₁ ⊔ Wpq = V.V₁ ⊔ (K ∙ z) := by
    apply le_antisymm
    · refine sup_le le_sup_left ?_
      rw [Submodule.span_le]; rintro u (hu | hu)
      · rw [hu]
        have hp_eq : p₀ = s₀⁻¹ • z := by dsimp only [z]; rw [inv_smul_smul₀ hs₀0]
        rw [hp_eq]
        exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z))
      · rw [hu]
        have hq_eq : q₀ = (q₀ - c₀ • p₀) + (c₀ * s₀⁻¹) • z := by
          dsimp only [z]; rw [smul_smul, mul_assoc, inv_mul_cancel₀ hs₀0, mul_one]; abel
        rw [hq_eq]
        exact Submodule.add_mem _ (Submodule.mem_sup_left ha'_V)
          (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z)))
    · refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
      exact Submodule.mem_sup_right (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert _ _)))
  have hB₃_prop : ∀ R ∈ B₃,
      xOf R ∈ F1Rel F P₁ ∧ aOf R ∈ F1Rel F P₃ ∧
      xOf R ∈ F1 F ∧ aOf R ∈ F1 F ∧ xOf R ∉ V.V₁ ∧ aOf R ∉ V.V₁ ∧
      ∃ (hx : xOf R ∈ linearForms σ K) (ha : aOf R ∈ linearForms σ K),
        LinearIndependent K ![V.toLinearQuot hz, V.toLinearQuot hx] ∧
        LinearIndependent K ![V.toLinearQuot hz, V.toLinearQuot ha] ∧
        LinearIndependent K ![V.toLinearQuot hx, V.toLinearQuot ha] ∧
        V.toLinearQuot hz ∈ Submodule.span K
          ({V.toLinearQuot hx, V.toLinearQuot ha} : Set (LinearQuot V)) := by
    intro R hR
    have hRB₂ := (Finset.mem_sdiff.mp hR).1
    obtain ⟨-, -, -, -, hxRel, haRel, hxF1, haF1, hx_lin, -, ha_linR, -,
      -, -, -, -, h1, h3, -, -, hx_z, hy_z⟩ := hB₂_spec R hRB₂
    have hout := hB₃_outside R hR
    have hx_notVz : xOf R ∉ V.V₁ ⊔ (K ∙ z) := hWpq_eq_z ▸ hout.2.1
    have hx_notV : xOf R ∉ V.V₁ := fun h ↦ hx_notVz (Submodule.mem_sup_left h)
    have hy_notV : yOf R ∉ V.V₁ := fun h ↦ hout.2.2.1 (Submodule.mem_sup_left h)
    have hzx_ind : LinearIndependent K ![V.toLinearQuot hz, V.toLinearQuot hx_lin] := by
      rw [linearIndependent_pair_vec_iff_not_proportional
        (fun h0 ↦ hz_not ((V.toLinearQuot_eq_zero_iff hz).mp h0))]
      intro c hc
      apply hx_notVz
      have hsub0 : V.toLinearQuot (Submodule.sub_mem _ hx_lin (Submodule.smul_mem _ c hz)) = 0 := by
        change V.mkLinearQuot (⟨xOf R, hx_lin⟩ - c • ⟨z, hz⟩) = 0
        rw [map_sub, map_smul]; exact sub_eq_zero.mpr hc
      have hmemV := (V.toLinearQuot_eq_zero_iff _).mp hsub0
      have heq : xOf R = (xOf R - c • z) + c • z := by abel
      rw [heq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hmemV)
        (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self z)))
    rcases Submodule.mem_sup.mp hx_z with ⟨x', hx'V, ux, hux, hxeq⟩
    obtain ⟨μ, rfl⟩ := Submodule.mem_span_singleton.mp hux
    rcases Submodule.mem_sup.mp hy_z with ⟨y', hy'V, uy, huy, hyeq⟩
    obtain ⟨ν, rfl⟩ := Submodule.mem_span_singleton.mp huy
    have hμ0 : μ ≠ 0 := by rintro rfl; rw [zero_smul, add_zero] at hxeq; exact hx_notV (hxeq ▸ hx'V)
    have hν0 : ν ≠ 0 := by rintro rfl; rw [zero_smul, add_zero] at hyeq; exact hy_notV (hyeq ▸ hy'V)
    set cy := ν * μ⁻¹
    have hcy0 : cy ≠ 0 := mul_ne_zero hν0 (inv_ne_zero hμ0)
    have hφy_eq : φV (yOf R) = cy • φV (xOf R) := by
      have hxV : φV (xOf R) = μ • φV (zOf R) := by
        rw [← hxeq, map_add, map_smul, hφV_0 x' hx'V, zero_add]
      have hyV : φV (yOf R) = ν • φV (zOf R) := by
        rw [← hyeq, map_add, map_smul, hφV_0 y' hy'V, zero_add]
      rw [hxV, hyV, smul_smul]; dsimp only [cy]; rw [mul_assoc, inv_mul_cancel₀ hμ0, mul_one]
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (-cy) two_pos
    have ht0 : t ≠ 0 := fun h0 ↦ neg_ne_zero.mpr hcy0 (by rw [← ht, h0, zero_pow two_ne_zero])
    have hφ_fac : φV (aOf R) * φV (bOf R) =
        (φV z - t • φV (xOf R)) * (φV z + t • φV (xOf R)) := by
      have hab_eq : aOf R * bOf R - xOf R * yOf R = z * (z + a) := by
        linear_combination h3 - h1 + hP₃_za
      have h := congrArg φV hab_eq
      rw [map_sub, map_mul, map_mul, map_mul, map_add, hφV_0 a haV, add_zero, hφy_eq] at h
      simp only [MvPolynomial.smul_eq_C_mul] at h ⊢
      have htC : (C t : MvPolynomial σ K) ^ 2 = -C cy := by rw [← C_pow, ht, map_neg]
      linear_combination h + (φV (xOf R)) ^ 2 * htC
    have hφa0 : φV (aOf R) ≠ 0 := fun h0 ↦ hout.2.2.2.1 (Submodule.mem_sup_left (by
      have := (hφV_lin _ ha_linR).2; rwa [h0, sub_zero] at this))
    have hap : Prime (φV (aOf R)) := UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (irreducible_of_mem_linearForms (hφV_lin _ ha_linR).1 hφa0)
    have hfinish : ∀ s : K, s ≠ 0 → φV (aOf R) ∣ φV z + s • φV (xOf R) →
        ∃ c₁ c₂ : K, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧
          V.toLinearQuot ha_linR = c₁ • V.toLinearQuot hz + c₂ • V.toLinearQuot hx_lin := by
      intro s hs0 hd
      obtain ⟨β, hβ⟩ := exists_smul_eq_of_dvd_linearForms
        (hφV_lin _ ha_linR).1
        (Submodule.add_mem _ (hφV_lin z hz).1 (Submodule.smul_mem _ _ (hφV_lin _ hx_lin).1))
        hφa0 hd
      have hβ0 : β ≠ 0 := by
        rintro rfl; rw [zero_smul] at hβ
        have hlin := Submodule.add_mem _ hz (Submodule.smul_mem _ s hx_lin)
        have hmemV : z + s • xOf R ∈ V.V₁ := by
          have := (hφV_lin _ hlin).2
          rw [map_add, map_smul φV s (xOf R), hβ, sub_zero] at this
          exact this
        have hq0 : V.toLinearQuot hz + s • V.toLinearQuot hx_lin = 0 := by
          have h' := (V.toLinearQuot_eq_zero_iff hlin).mpr hmemV
          change V.mkLinearQuot (⟨z, hz⟩ + s • ⟨xOf R, hx_lin⟩) = 0 at h'
          rwa [map_add, map_smul] at h'
        have h2 := Fintype.linearIndependent_iff.mp hzx_ind ![1, s] (by
          simpa [Fin.sum_univ_two] using hq0)
        exact one_ne_zero (h2 0)
      refine ⟨β⁻¹, β⁻¹ * s, inv_ne_zero hβ0, mul_ne_zero (inv_ne_zero hβ0) hs0, ?_⟩
      have hlin := Submodule.sub_mem _ ha_linR
        (Submodule.add_mem _ (Submodule.smul_mem _ β⁻¹ hz) (Submodule.smul_mem _ (β⁻¹ * s) hx_lin))
      have hmemV : aOf R - (β⁻¹ • z + (β⁻¹ * s) • xOf R) ∈ V.V₁ := by
        have := (hφV_lin _ hlin).2
        have hφ0 : φV (aOf R - (β⁻¹ • z + (β⁻¹ * s) • xOf R)) = 0 := by
          rw [map_sub, map_add, map_smul φV β⁻¹, map_smul φV (β⁻¹ * s)]
          have h' : β⁻¹ • φV z + (β⁻¹ * s) • φV (xOf R) = β⁻¹ • (φV z + s • φV (xOf R)) := by
            rw [smul_add, smul_smul]
          rw [h', hβ, inv_smul_smul₀ hβ0, sub_self]
        rwa [hφ0, sub_zero] at this
      have hq0 := (V.toLinearQuot_eq_zero_iff hlin).mpr hmemV
      have h' : (⟨aOf R - (β⁻¹ • z + (β⁻¹ * s) • xOf R), hlin⟩ : linearForms σ K) =
          ⟨aOf R, ha_linR⟩ - (β⁻¹ • ⟨z, hz⟩ + (β⁻¹ * s) • ⟨xOf R, hx_lin⟩) := rfl
      change V.mkLinearQuot _ = 0 at hq0
      rw [h', map_sub, map_add, map_smul, map_smul] at hq0
      exact sub_eq_zero.mp hq0
    obtain ⟨c₁, c₂, hc₁, hc₂, ha_qcomb⟩ : ∃ c₁ c₂ : K, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧
        V.toLinearQuot ha_linR = c₁ • V.toLinearQuot hz + c₂ • V.toLinearQuot hx_lin := by
      rcases hap.dvd_or_dvd
        (show φV (aOf R) ∣ (φV z - t • φV (xOf R)) * (φV z + t • φV (xOf R)) from
          ⟨φV (bOf R), hφ_fac.symm⟩) with hd1 | hd2
      · exact hfinish (-t) (neg_ne_zero.mpr ht0) (by simpa [sub_eq_add_neg, neg_smul] using hd1)
      · exact hfinish t ht0 hd2
    have htri := build_quot_triple_of_comb hz hx_lin ha_linR hc₁ hc₂ hzx_ind ha_qcomb
    exact ⟨hxRel, haRel, hxF1, haF1, hx_notV, htri.1, hx_lin, ha_linR, htri.2⟩
  let e3 := B₃.equivFin.symm
  refine ⟨huniv.1, z, hz, hz_not, huniv.2, B₃.card, fun i ↦ xOf (e3 i).1, fun i ↦ aOf (e3 i).1,
    by linarith, ?_, ?_, fun i ↦ hB₃_prop (e3 i).1 (e3 i).2⟩
  · intro i j hij
    by_contra hne
    have hRne : (e3 i).1 ≠ (e3 j).1 := fun h ↦ hne (e3.injective (Subtype.ext h))
    have hi := hB₂_spec _ (Finset.mem_sdiff.mp (e3 i).2).1
    have hj := hB₂_spec _ (Finset.mem_sdiff.mp (e3 j).2).1
    exact (hsp1.2.2.1 _ hi.2.2.1 _ hj.2.2.1 (fun h ↦ hRne (congrArg Prod.fst h))).2 hij
  · intro i j hij
    by_contra hne
    have hRne : (e3 i).1 ≠ (e3 j).1 := fun h ↦ hne (e3.injective (Subtype.ext h))
    have hi := hB₂_spec _ (Finset.mem_sdiff.mp (e3 i).2).1
    have hj := hB₂_spec _ (Finset.mem_sdiff.mp (e3 j).2).1
    exact (hsp3.2.2.1 _ hi.2.2.2.1 _ hj.2.2.2.1 (fun h ↦ hRne (congrArg Prod.fst h))).2 hij

/-- **Lemma (, Item 2, `fdeg.tex:82-99, 125-228`)**:
let `P₁, P₂, P₃ ∈ FDegRem F (δ / 10)` with `P₁ ≠ P₂`, `linSpace P₁ ≠ linSpace P₃`,
`V` `(17, γ)`-clean over `F`, `P₁, P₂ ∈ V.subalgebra`, `P₃ ∉ V.subalgebra`, and
`4 * γ * F.card + 2 < |(FdegRel δ F P₁ ∩ FdegRel δ F P₂ ∩ FdegRel δ F P₃)|`. Then `P₃` is
univariate over `V` and yields at least `B - 3 * γ * F.card - 2` linear-dependence triples in
`LinearQuot V`. -/
theorem aux_control_FDeg_item2 {σ K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [DecidableEq (MvPolynomial σ K)]
    {δ γ : ℝ} {F : Finset (MvPolynomial σ K)} (hcfg : IsDeltaRadSG2Config δ F)
    {V : GradedPair σ K} (hcl : IsCleanSpace 17 γ F V)
    {P₁ P₂ P₃ : MvPolynomial σ K}
    (hP₁ : P₁ ∈ FDegRem F (δ / 10)) (hP₂ : P₂ ∈ FDegRem F (δ / 10)) (hP₃ : P₃ ∈ FDegRem F (δ / 10))
    (hP12 : P₁ ≠ P₂) (hlin13 : linSpace P₁ ≠ linSpace P₃)
    (hP₁_alg : P₁ ∈ V.subalgebra) (hP₂_alg : P₂ ∈ V.subalgebra) (hP₃_not : P₃ ∉ V.subalgebra)
    (hB : 4 * γ * (F.card : ℝ) + 2 <
      ((FdegRel δ F P₁ ∩ FdegRel δ F P₂ ∩ FdegRel δ F P₃).card : ℝ)) :
    IsUnivariateOver V P₃ ∧
      ∃ (z : MvPolynomial σ K) (hz : z ∈ linearForms σ K),
        z ∉ V.V₁ ∧ relLinQuot V P₃ = K ∙ V.toLinearQuot hz ∧
        ∃ (t : ℕ) (x a : Fin t → MvPolynomial σ K),
          ((FdegRel δ F P₁ ∩ FdegRel δ F P₂ ∩ FdegRel δ F P₃).card : ℝ) -
              3 * γ * (F.card : ℝ) - 2 ≤ (t : ℝ) ∧
          Function.Injective x ∧ Function.Injective a ∧
          ∀ i : Fin t,
            x i ∈ F1Rel F P₁ ∧ a i ∈ F1Rel F P₃ ∧
            x i ∈ F1 F ∧ a i ∈ F1 F ∧ x i ∉ V.V₁ ∧ a i ∉ V.V₁ ∧
            ∃ (hx : x i ∈ linearForms σ K) (ha : a i ∈ linearForms σ K),
              LinearIndependent K ![V.toLinearQuot hz, V.toLinearQuot hx] ∧
              LinearIndependent K ![V.toLinearQuot hz, V.toLinearQuot ha] ∧
              LinearIndependent K ![V.toLinearQuot hx, V.toLinearQuot ha] ∧
              V.toLinearQuot hz ∈ Submodule.span K
                ({V.toLinearQuot hx, V.toLinearQuot ha} : Set (LinearQuot V)) := by
  obtain ⟨B₂, α, p₀, q₀, cR, xOf, yOf, aOf, bOf, zOf, hB₂_sub, hB₂_ge, hp₀, hq₀, hdiff_ne,
    hP₃_pq, hB₂_spec⟩ :=
    aux_control_FDeg_setup hcfg hcl hP₁ hP₂ hP₃ hP12 hlin13 hP₁_alg hP₂_alg hP₃_not hB
  by_cases hP₃_id : P₃ ∈ V.ideal
  · exact aux_control_FDeg_caseA hcfg hcl hP₁ hP₃ hP₁_alg hP₃_not hP₃_id
      hB₂_sub hB₂_ge hp₀ hq₀ hdiff_ne hP₃_pq hB₂_spec
  · exact aux_control_FDeg_caseB hcfg hcl hP₁ hP₃ hP₁_alg hP₃_not hP₃_id hB
      hB₂_sub hB₂_ge hp₀ hq₀ hdiff_ne hP₃_pq hB₂_spec

/-- **Lemma (, `fdeg.tex:230-258`)**:
for a `(δ, 2)`-rad-SG configuration `F` (`ε = δ / 10`, `γ = (ε / 100) ^ 3 = (δ / 1000) ^ 3`) with
`1 < γ * F.card`, there exists a `(17, γ)`-clean finite-dimensional graded pair `V` of dimension
`dim V₁ ≤ 128 / γ + 180 / δ + 11640000 / δ ^ 2` and `dim V₂ ≤ 170000 / δ ^ 2` such that for
**every** `(17, γ)`-clean graded pair `W` with `V.subalgebra ≤ W.subalgebra` (including `W = V`),
every `P ∈ FDeg F (δ / 10)` either belongs to `W.subalgebra` or is univariate over `W` and
satisfies the linear-triple LCC property (Item 1 & 2). -/
theorem control_FDeg {σ K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {δ : ℝ} {F : Finset (MvPolynomial σ K)} (hcfg : IsDeltaRadSG2Config δ F)
    (hm : 1 < (δ / 1000) ^ 3 * (F.card : ℝ)) :
    ∃ V : GradedPair σ K,
      IsCleanSpace 17 ((δ / 1000) ^ 3) F V ∧
      Module.Finite K V.V₁ ∧ Module.Finite K V.V₂ ∧
      (Module.finrank K V.V₁ : ℝ) ≤ 128 / (δ / 1000) ^ 3 + 180 / δ + 11640000 / δ ^ 2 ∧
      (Module.finrank K V.V₂ : ℝ) ≤ 170000 / δ ^ 2 ∧
      ∀ (W : GradedPair σ K), IsCleanSpace 17 ((δ / 1000) ^ 3) F W →
        V.subalgebra ≤ W.subalgebra →
        ∀ P ∈ FDeg F (δ / 10),
          P ∈ W.subalgebra ∨
            (IsUnivariateOver W P ∧
              ∀ (zP : LinearQuot W), relLinQuot W P = K ∙ zP →
                ∃ (t : ℕ) (x a : Fin t → MvPolynomial σ K),
                  (δ / 1000) ^ 3 * (F.card : ℝ) ≤ (t : ℝ) ∧
                  Function.Injective x ∧ Function.Injective a ∧
                  ∀ i : Fin t,
                    x i ∈ F1 F ∧ a i ∈ F1 F ∧ x i ∉ W.V₁ ∧ a i ∉ W.V₁ ∧
                    ∃ (hx : x i ∈ linearForms σ K) (ha : a i ∈ linearForms σ K),
                      LinearIndependent K ![zP, W.toLinearQuot hx] ∧
                      LinearIndependent K ![zP, W.toLinearQuot ha] ∧
                      LinearIndependent K ![W.toLinearQuot hx, W.toLinearQuot ha] ∧
                      zP ∈ Submodule.span K
                        ({W.toLinearQuot hx, W.toLinearQuot ha} : Set (LinearQuot W))) := by
  classical
  have hcfg' := isDeltaRadSG2Config_iff.mp hcfg
  set ε := δ / 10
  set γ := (δ / 1000) ^ 3
  have hδ0 : 0 < δ := hcfg'.1
  have hδ1 : δ ≤ 1 := hcfg'.2.1
  have hε0 : 0 < ε := by positivity
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ < 1 := by
    have h1 : δ / 1000 ≤ 1 / 1000 := by linarith
    have h2 : (δ / 1000) ^ 3 ≤ (1 / 1000 : ℝ) ^ 3 := by nlinarith [sq_nonneg (δ / 1000)]
    dsimp only [γ]
    linarith [show ((1 / 1000 : ℝ) ^ 3) < 1 by norm_num]
  have hm72 : 72 < ε ^ 2 * (F.card : ℝ) := by
    have hFpos : 0 < (F.card : ℝ) := by
      by_contra hle; push Not at hle
      have h0 : (F.card : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
      rw [h0, mul_zero] at hm; linarith
    have h1 : 10000 * γ ≤ ε ^ 2 := by
      dsimp only [γ, ε]
      have : δ ^ 3 ≤ δ ^ 2 := by nlinarith
      nlinarith
    nlinarith
  obtain ⟨U, hU_lin, hU_fin, hU_dim, hM_cov⟩ := fdeg_non_radical_control hcfg hm72
  obtain ⟨Ws, hWs_lin, hWs_fin, hWs_dim, hN_cov⟩ := fdeg_same_lin_control hcfg
  let Rset := FDegRem F ε
  let e := Rset.equivFin.symm
  let S : Fin Rset.card → Finset (MvPolynomial σ K) := fun i ↦ FdegRel δ F (e i).1
  have hU_le : (F2 F).card ≤ F.card := Finset.card_filter_le _ _
  have hSU : ∀ i, S i ⊆ F2 F := fun i ↦ (Gdeg_spec hcfg (e i).2).2.2.2.2.2
  have hS_ge : ∀ i, (ε / 10) * (F.card : ℝ) ≤ ((S i).card : ℝ) := fun i ↦ by
    have hsp := Gdeg_spec hcfg (e i).2
    rw [show (S i).card = (Gdeg δ F (e i).1).card from hsp.2.2.2.2.1]
    have h1 := hsp.2.2.2.1
    dsimp only [ε]; linarith
  obtain ⟨H, H_sub, hHcard, -, -, hHsub_card, hdisj, htriple⟩ :=
    exists_double_cover (F2 F) hU_le (by positivity) (by dsimp only [ε]; linarith) S hSU hS_ge
  let Gidx := H ∪ H.biUnion H_sub
  let Gset : Finset (MvPolynomial σ K) := Gidx.image fun i ↦ (e i).1
  have hGcard : (Gset.card : ℝ) ≤ 170000 / δ ^ 2 := by
    have h1 : Gset.card ≤ Gidx.card := Finset.card_image_le
    have h2 : Gidx.card ≤ H.card + (H.biUnion H_sub).card := Finset.card_union_le _ _
    have h3 : (H.biUnion H_sub).card ≤ ∑ i ∈ H, (H_sub i).card := Finset.card_biUnion_le
    have h3r : ((H.biUnion H_sub).card : ℝ) ≤ (H.card : ℝ) * (8 / (ε / 10)) := by
      calc
        ((H.biUnion H_sub).card : ℝ) ≤ ∑ i ∈ H, ((H_sub i).card : ℝ) := by exact_mod_cast h3
        _ ≤ ∑ _i ∈ H, (8 / (ε / 10)) := Finset.sum_le_sum fun i hi ↦ hHsub_card i hi
        _ = (H.card : ℝ) * (8 / (ε / 10)) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2r : (Gset.card : ℝ) ≤ (H.card : ℝ) + (H.card : ℝ) * (8 / (ε / 10)) := by
      have : (Gset.card : ℝ) ≤ (H.card : ℝ) + ((H.biUnion H_sub).card : ℝ) := by
        exact_mod_cast h1.trans h2
      linarith
    have hH_le : (H.card : ℝ) ≤ 200 / δ := by
      have : 2 / (ε / 10) = 200 / δ := by dsimp only [ε]; field_simp; ring
      linarith
    have h8_eq : 8 / (ε / 10) = 800 / δ := by dsimp only [ε]; field_simp; ring
    have hmul : (H.card : ℝ) * (800 / δ) ≤ (200 / δ) * (800 / δ) :=
      mul_le_mul_of_nonneg_right hH_le (by positivity)
    have h200 : 200 / δ ≤ 10000 / δ ^ 2 := by
      rw [div_le_div_iff₀ hδ0 (by positivity)]; nlinarith
    have h160 : (200 / δ) * (800 / δ) = 160000 / δ ^ 2 := by field_simp; ring
    have h170 : 10000 / δ ^ 2 + 160000 / δ ^ 2 = 170000 / δ ^ 2 := by ring
    rw [h8_eq] at h2r
    linarith
  let J : GradedPair σ K :=
    ⟨U ⊔ Ws, Submodule.span K (Gset : Set (MvPolynomial σ K)), sup_le hU_lin hWs_lin, by
      rw [Submodule.span_le]
      intro Q hQ
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hQ
      exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp
        (Finset.mem_sdiff.mp (e i).2).1).1).1).2⟩
  have : Module.Finite K U := hU_fin
  have : Module.Finite K Ws := hWs_fin
  have hJV₁_fin : Module.Finite K J.V₁ := inferInstance
  have hJV₂_fin : Module.Finite K J.V₂ := FiniteDimensional.span_of_finite K (Finset.finite_toSet _)
  have hJV₁_dim : (Module.finrank K J.V₁ : ℝ) ≤ 180 / δ + 80000 / δ ^ 2 := by
    have h1 : Module.finrank K J.V₁ ≤ Module.finrank K U + Module.finrank K Ws :=
      Submodule.finrank_add_le_finrank_add_finrank U Ws
    have h1r : (Module.finrank K J.V₁ : ℝ) ≤ (Module.finrank K U : ℝ) + (Module.finrank K Ws : ℝ) :=
      by exact_mod_cast h1
    linarith
  have hJV₂_dim : (Module.finrank K J.V₂ : ℝ) ≤ 170000 / δ ^ 2 := by
    have h1 : Module.finrank K J.V₂ ≤ Gset.card := by
      simpa [J] using finrank_span_le_card (R := K) (Gset : Set (MvPolynomial σ K))
    exact (Nat.cast_le.mpr h1).trans hGcard
  obtain ⟨V, hVcl, hVf1, hVf2, hJ_alg, -, hV₂_le, -, hV₁_dim⟩ :=
    ideal_cleanup F J (r := 17) le_rfl hγ0 hγ1
  have hV₂_dim : (Module.finrank K V.V₂ : ℝ) ≤ 170000 / δ ^ 2 := by
    have : FiniteDimensional K J.V₂ := hJV₂_fin
    exact (Nat.cast_le.mpr (Submodule.finrank_mono hV₂_le)).trans hJV₂_dim
  have hV₁_dim' : (Module.finrank K V.V₁ : ℝ) ≤ 128 / γ + 180 / δ + 11640000 / δ ^ 2 := by
    have h68 : 4 * (170000 / δ ^ 2) * (17 : ℝ) = 11560000 / δ ^ 2 := by ring
    have hsum : 80000 / δ ^ 2 + 11560000 / δ ^ 2 = 11640000 / δ ^ 2 := by ring
    push_cast at hV₁_dim
    nlinarith
  refine ⟨V, hVcl, hVf1, hVf2, hV₁_dim', hV₂_dim, fun W hWcl hVW P hP ↦ ?_⟩
  by_cases hPW : P ∈ W.subalgebra
  · exact Or.inl hPW
  · have hJ_le_W : J.subalgebra ≤ W.subalgebra := hJ_alg.trans hVW
    have hP_rem : P ∈ Rset := by
      refine Finset.mem_sdiff.mpr ⟨hP, fun hMN ↦ hPW ?_⟩
      rcases Finset.mem_union.mp hMN with hM | hN
      · exact hJ_le_W (J.adjoin_V₁_le_subalgebra
          (Algebra.adjoin_mono (fun _ hx ↦ Submodule.mem_sup_left hx) (hM_cov P hM)))
      · exact hJ_le_W (J.adjoin_V₁_le_subalgebra
          (Algebra.adjoin_mono (fun _ hx ↦ Submodule.mem_sup_right hx) (hN_cov P hN)))
    let k : Fin Rset.card := Rset.equivFin ⟨P, hP_rem⟩
    have hk_eq : (e k).1 = P := congrArg Subtype.val (Rset.equivFin.symm_apply_apply ⟨P, hP_rem⟩)
    have hk_notG : k ∉ Gidx := by
      intro hkG; apply hPW
      exact hJ_le_W (J.V₂_le_subalgebra (Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨k, hkG, hk_eq⟩))))
    obtain ⟨i, hiH, j, hjHi, hB_ge⟩ := htriple k hk_notG
    have hij : i ≠ j := fun heq ↦
      Finset.disjoint_left.mp hdisj hiH (Finset.mem_biUnion.mpr ⟨i, hiH, heq ▸ hjHi⟩)
    have hP12 : (e i).1 ≠ (e j).1 := fun h ↦ hij (e.injective (Subtype.ext h))
    have hik : i ≠ k := fun heq ↦ hk_notG (heq ▸ Finset.mem_union_left _ hiH)
    have hP13 : (e i).1 ≠ P := fun h ↦ hik (e.injective (Subtype.ext (h.trans hk_eq.symm)))
    have hP₁_alg : (e i).1 ∈ W.subalgebra :=
      hJ_le_W (J.V₂_le_subalgebra (Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨i, Finset.mem_union_left _ hiH, rfl⟩))))
    have hP₂_alg : (e j).1 ∈ W.subalgebra :=
      hJ_le_W (J.V₂_le_subalgebra (Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨j, Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, hiH, hjHi⟩), rfl⟩))))
    have hlin13 : linSpace (e i).1 ≠ linSpace P := by
      intro heq
      have hiF2 : (e i).1 ∈ F2 F :=
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (e i).2).1).1).1
      have hPF2 : P ∈ F2 F := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hP).1).1
      have hinfo := quadRank_le_four_of_linSpace_eq_other hcfg
        (Finset.mem_filter.mp hPF2).1 (Finset.mem_filter.mp hiF2).1 hP13.symm
        (Finset.mem_filter.mp hiF2).2 heq.symm
      have hi_V₁ : (e i).1 ∈ Algebra.adjoin K (W.V₁ : Set _) :=
        lowRank_quad_in_robust_subalgebra (isCleanSpace_iff.mp hWcl).2.2.2.1
          (Finset.mem_filter.mp hiF2).2 hP₁_alg (by omega)
      have hle_W : linSpace P ≤ W.V₁ := by
        rw [← heq, hinfo.2.1]
        exact linSpaceOld_le_of_mem_adjoin W.hV₁ hi_V₁
      exact hPW (W.adjoin_V₁_le_subalgebra
        (Algebra.adjoin_mono hle_W (mem_adjoin_linSpace (Finset.mem_filter.mp hPF2).2)))
    have hB_eq : S i ∩ S j ∩ S k =
        FdegRel δ F (e i).1 ∩ FdegRel δ F (e j).1 ∩ FdegRel δ F P := by
      simp only [S, hk_eq]
    rw [hB_eq] at hB_ge
    have hB_gt : 4 * γ * (F.card : ℝ) + 2 <
        ((FdegRel δ F (e i).1 ∩ FdegRel δ F (e j).1 ∩ FdegRel δ F P).card : ℝ) := by
      have h1 : (ε / 10) ^ 3 * (F.card : ℝ) / 64 = (1000 / 64 : ℝ) * (γ * (F.card : ℝ)) := by
        dsimp only [ε, γ]; ring
      linarith
    obtain ⟨huniv, z, hz, hz_not, hP_quot, t, x, a, ht_ge, hx_inj, ha_inj, htri⟩ :=
      aux_control_FDeg_item2 hcfg hWcl (e i).2 (e j).2 hP_rem hP12 hlin13 hP₁_alg hP₂_alg hPW hB_gt
    refine Or.inr ⟨huniv, fun zP hzP_span ↦ ⟨t, x, a, ?_, hx_inj, ha_inj, fun r ↦ ?_⟩⟩
    · have h1 : (ε / 10) ^ 3 * (F.card : ℝ) / 64 = (1000 / 64 : ℝ) * (γ * (F.card : ℝ)) := by
        dsimp only [ε, γ]; ring
      linarith
    · obtain ⟨-, -, hxF1, haF1, hx_not, ha_not, hx, ha, hind_zx, hind_za, hind_xa, hz_sp⟩ := htri r
      have hz_qne : W.toLinearQuot hz ≠ 0 :=
        fun h0 ↦ hz_not ((W.toLinearQuot_eq_zero_iff hz).mp h0)
      have hzP_mem : zP ∈ K ∙ W.toLinearQuot hz := by
        rw [← hP_quot, hzP_span]; exact Submodule.mem_span_singleton_self zP
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hzP_mem
      have hc0 : c ≠ 0 := by
        rintro rfl; rw [zero_smul] at hc
        rw [← hc, Submodule.span_zero_singleton] at hzP_span
        have hmem : W.toLinearQuot hz ∈ (⊥ : Submodule K (LinearQuot W)) := by
          rw [← hzP_span, hP_quot]; exact Submodule.mem_span_singleton_self _
        exact hz_qne ((Submodule.mem_bot K).mp hmem)
      refine ⟨hxF1, haF1, hx_not, ha_not, hx, ha, ?_, ?_, hind_xa, ?_⟩
      · rw [← hc, Fintype.linearIndependent_iff]; intro w hw
        rw [Fin.sum_univ_two] at hw
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_smul] at hw
        have h2 := Fintype.linearIndependent_iff.mp hind_zx ![w 0 * c, w 1] (by
          simpa [Fin.sum_univ_two] using hw)
        intro i; fin_cases i
        · exact (mul_eq_zero.mp (h2 0)).resolve_right hc0
        · exact h2 1
      · rw [← hc, Fintype.linearIndependent_iff]; intro w hw
        rw [Fin.sum_univ_two] at hw
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_smul] at hw
        have h2 := Fintype.linearIndependent_iff.mp hind_za ![w 0 * c, w 1] (by
          simpa [Fin.sum_univ_two] using hw)
        intro i; fin_cases i
        · exact (mul_eq_zero.mp (h2 0)).resolve_right hc0
        · exact h2 1
      · rw [← hc]; exact Submodule.smul_mem _ c hz_sp

end DegControlSec

end Papers.arxiv_2203_05532

end
