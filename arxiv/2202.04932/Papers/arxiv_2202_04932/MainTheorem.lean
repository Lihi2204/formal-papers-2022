module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shir Peleg, Amir Shpilka, "Robust
   Sylvester-Gallai type theorem for quadratic polynomials", arXiv:2202.04932,
   https://arxiv.org/abs/2202.04932. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04932.DecreaseCIdeal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Main Theorem: Robust Sylvester–Gallai Type Theorem for Quadratic Polynomials

This module completes Section 5 of Peleg–Shpilka (arXiv:2202.04932), proving Claim 5.13
(`cla:decreaseJideal`) and the main theorem (Theorem 1.12 / Theorem 5.1, `thm:psg-robust`):
every `δ`-PSG configuration `𝒬` of irreducible homogeneous quadratic polynomials over `ℂ` has
linear span of dimension `O(1 / δ¹⁶)` (in fact `O(1 / δ¹²)`), together with a concrete
non-degenerate joint-hypothesis witness.

## Main results

* `Papers.arxiv_2202_04932.claim_decrease_J_ideal`: Claim 5.13 (`cla:decreaseJideal`),
  bounding `dim(span (𝒬 \ ℬ_rem))` via `𝒯'₁` and `robust_sg_mod_subspace`.
* `Papers.arxiv_2202_04932.robust_psg_quadratic`: Theorem 1.12 (`thm:psg-robust`), the main
  `O(1 / δ¹⁶)` dimension bound for `δ`-PSG configurations of quadratic polynomials.
* `Papers.arxiv_2202_04932.robust_psg_quadratic_nonvacuous`: unconditional non-degenerate
  joint-hypothesis witness inhabiting `IsDeltaPSGConfig` on 4 irreducible quadratics in 3 variables.
-/

public section

namespace Papers.arxiv_2202_04932

open Finset MvPolynomial

/-! ### Claim 5.13 (`cla:decreaseJideal`): bounding `HRIdealV` and `𝒬 \ ℬ_rem` -/

/-- Removing a finite subset `ℬ` not containing `Q` removes at most `2 * |ℬ|` elements from
`psgNeighborsI 𝒬 Q` (iterated Claim 5.2, `cla:edge-removal`). -/
private lemma card_psgNeighborsI_sdiff_finset_le {n : ℕ}
    {𝒬 ℬ : Finset (MvPolynomial (Fin n) ℂ)} (h𝒬_pw : PairwiseLinIndep 𝒬)
    {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ∈ 𝒬) (hQB : Q ∉ ℬ) :
    (psgNeighborsI 𝒬 Q).ncard ≤ (psgNeighborsI (𝒬 \ ℬ) Q).ncard + 2 * ℬ.card := by
  classical
  induction ℬ using Finset.induction_on with
  | empty => simp
  | @insert T S hTS ih =>
    have hQS : Q ∉ S := fun h => hQB (Finset.mem_insert_of_mem h)
    have hih := ih hQS
    have hQS_pw : PairwiseLinIndep (𝒬 \ S) :=
      ⟨fun v hv => h𝒬_pw.1 v (Finset.sdiff_subset hv),
       fun u hu v hv huv => h𝒬_pw.2 u (Finset.sdiff_subset hu) v (Finset.sdiff_subset hv) huv⟩
    have hQ_in : Q ∈ 𝒬 \ S := Finset.mem_sdiff.mpr ⟨hQ, hQS⟩
    have hstep := card_psgNeighborsI_sdiff_le hQS_pw (T := T) hQ_in
    have heq : (𝒬 \ S).erase T = 𝒬 \ insert T S := by
      ext x; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]; tauto
    rw [heq] at hstep
    have hsub : psgNeighborsI (𝒬 \ S) Q ⊆
        psgNeighborsI (𝒬 \ insert T S) Q ∪
          (psgNeighborsI (𝒬 \ S) Q \ psgNeighborsI (𝒬 \ insert T S) Q) := fun _ hx =>
      if h : _ then Or.inl h else Or.inr ⟨hx, h⟩
    have hfin1 : (psgNeighborsI (𝒬 \ insert T S) Q).Finite :=
      𝒬.finite_toSet.subset fun _ h => Finset.sdiff_subset h.1
    have hfin2 : (psgNeighborsI (𝒬 \ S) Q \ psgNeighborsI (𝒬 \ insert T S) Q).Finite :=
      𝒬.finite_toSet.subset fun _ h => Finset.sdiff_subset h.1.1
    have hnc : (psgNeighborsI (𝒬 \ S) Q).ncard ≤
        (psgNeighborsI (𝒬 \ insert T S) Q).ncard +
          (psgNeighborsI (𝒬 \ S) Q \ psgNeighborsI (𝒬 \ insert T S) Q).ncard :=
      (Set.ncard_le_ncard hsub (hfin1.union hfin2)).trans (Set.ncard_union_le _ _)
    rw [Finset.card_insert_of_notMem hTS]
    omega

/-- Claim 5.13 (`cla:decreaseJideal`): given `(V, 𝒥)` covering `𝒬` with rank-distance `> 2`,
a small exceptional subset `ℬ_rem ⊆ LRIdealV 𝒬 V` with `|ℬ_rem| ≤ (δ / 10) |𝒬|`, and a finite-
dimensional subspace `W_base` covering `LRV ∪ HRV ∪ (LRIdealV \ ℬ_rem)`, there exists `𝒯'₁ ⊆ 𝒬`
of size at most `10 / δ` such that
`dim(span (𝒬 \ ℬ_rem)) ≤ dim(W_base) + 10 / δ + dim(V)² + 36 / δ + 1`. -/
theorem claim_decrease_J_ideal {n : ℕ} {𝒬 𝒥 : Finset (MvPolynomial (Fin n) ℂ)}
    {V : Submodule ℂ (MvPolynomial (Fin n) ℂ)} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hV : V ≤ LinearForms n) (h𝒬 : IsDeltaPSGConfig 𝒬 δ)
    (hcov : ∀ Q ∈ 𝒬, Q ∈ Submodule.span ℂ (𝒥 : Set (MvPolynomial (Fin n) ℂ)) ⊔
      (idealOf V).restrictScalars ℂ)
    (hrank : ∀ R ∈ Submodule.span ℂ (𝒥 : Set (MvPolynomial (Fin n) ℂ)), R ≠ 0 →
      2 < sRank (restrictPerp V hV R))
    (ℬ_rem : Finset (MvPolynomial (Fin n) ℂ))
    (hrem_card : (ℬ_rem.card : ℝ) ≤ (δ / 10) * (𝒬.card : ℝ))
    (W_base : Submodule ℂ (MvPolynomial (Fin n) ℂ)) [Module.Finite ℂ W_base]
    (hW_cov : ∀ Q ∈ 𝒬 \ ℬ_rem, Q ∉ HRIdealV 𝒬 𝒥 V → Q ∈ W_base) :
    ∃ 𝒯'₁ ⊆ 𝒬, (𝒯'₁.card : ℝ) ≤ 10 / δ ∧
      (Module.finrank ℂ (Submodule.span ℂ
        ((𝒬 \ ℬ_rem : Finset _) : Set (MvPolynomial (Fin n) ℂ))) : ℝ) ≤
        (Module.finrank ℂ W_base : ℝ) + (Module.finrank ℂ V : ℝ) ^ 2 + 46 / δ + 1 := by
  classical
  have := finiteDimensional_linearForms n
  have := finiteDimensional_of_le_linearForms hV
  let 𝒯₁ : Finset (MvPolynomial (Fin n) ℂ) := 𝒬.filter fun Q =>
    Q ∈ HRIdealV 𝒬 𝒥 V ∧ (δ / 10) * (𝒬.card : ℝ) ≤ ((psgNeighborsII 𝒬 Q).ncard : ℝ)
  -- Key property of `𝒯₁`: if `Q₁, Q₂ ∈ 𝒯₁` share a `Γ_{(ii)}`-neighbor `P`, then
  -- `Q₂ ∈ span {Q₁} ⊔ quadInSubspace V`.
  have hT1_share : ∀ Q₁ ∈ 𝒯₁, ∀ Q₂ ∈ 𝒯₁,
      (psgNeighborsII 𝒬 Q₁ ∩ psgNeighborsII 𝒬 Q₂).Nonempty →
      Q₂ ∈ Submodule.span ℂ ({Q₁} : Set (MvPolynomial (Fin n) ℂ)) ⊔ quadInSubspace V := by
    intro Q₁ hQ₁ Q₂ hQ₂ ⟨P, hPQ₁, hPQ₂⟩
    have hQ₁H : Q₁ ∈ HRIdealV 𝒬 𝒥 V := (Finset.mem_filter.mp hQ₁).2.1
    have hQ₂H : Q₂ ∈ HRIdealV 𝒬 𝒥 V := (Finset.mem_filter.mp hQ₂).2.1
    have hPm : P ∈ 𝒬 := hPQ₁.1
    obtain ⟨c₁, ℓ₁, hc₁0, hℓ₁, hPeq1⟩ := structureCaseII_eq_smul_add_sq (h𝒬.1 Q₁ hQ₁H.1).1
      (h𝒬.1 P hPm).1 (h𝒬.1 Q₁ hQ₁H.1).2 (h𝒬.1 P hPm).2 hPQ₁.2.2.2
    obtain ⟨c₂, ℓ₂, hc₂0, hℓ₂, hPeq2⟩ := structureCaseII_eq_smul_add_sq (h𝒬.1 Q₂ hQ₂H.1).1
      (h𝒬.1 P hPm).1 (h𝒬.1 Q₂ hQ₂H.1).2 (h𝒬.1 P hPm).2 hPQ₂.2.2.2
    -- Show `ℓ₁, ℓ₂ ∈ V` using the rank-distance guarantee on `(V, 𝒥)`.
    have hℓ_in_V : ∀ {Q ℓ : MvPolynomial (Fin n) ℂ} {c : ℂ},
        Q ∈ 𝒬 → ℓ ∈ LinearForms n → P = c • Q + ℓ ^ 2 → ℓ ∈ V := by
      intro Q ℓ c hQm hℓ hPeq
      rcases Submodule.mem_sup.mp (hcov P hPm) with ⟨RP, hRP, IP, hIP, hPe⟩
      rcases Submodule.mem_sup.mp (hcov Q hQm) with ⟨RQ, hRQ, IQ, hIQ, hQe⟩
      let Rdiff := RP - c • RQ
      have hRdiff_sp : Rdiff ∈ Submodule.span ℂ (𝒥 : Set _) :=
        sub_mem hRP (Submodule.smul_mem _ c hRQ)
      have hrp : restrictPerp V hV Rdiff = (restrictPerp V hV ℓ) ^ 2 := by
        have h1 := congrArg (restrictPerp V hV) hPeq
        rw [← hPe, ← hQe] at h1
        simp only [map_add, map_smul, map_pow, (restrictPerp_eq_zero_iff hV IP).mpr hIP,
          (restrictPerp_eq_zero_iff hV IQ).mpr hIQ, add_zero] at h1
        simp only [Rdiff, map_sub, map_smul]
        linear_combination h1
      have hR0 : Rdiff = 0 := by
        by_contra hne
        have hgt := hrank Rdiff hRdiff_sp hne
        rw [hrp, sq] at hgt
        have hle := sRank_mul_le_one (restrictPerp_isHomogeneous hV hℓ)
          (restrictPerp_isHomogeneous hV hℓ)
        omega
      rw [hR0, map_zero] at hrp
      exact mem_of_mem_idealOf_of_linear hV hℓ
        ((restrictPerp_eq_zero_iff hV ℓ).mp (eq_zero_of_pow_eq_zero hrp.symm))
    have hℓ₁_V : ℓ₁ ∈ V := hℓ_in_V hQ₁H.1 hℓ₁ hPeq1
    have hℓ₂_V : ℓ₂ ∈ V := hℓ_in_V hQ₂H.1 hℓ₂ hPeq2
    have hQ₂_eq : Q₂ = (c₂⁻¹ * c₁) • Q₁ + c₂⁻¹ • (ℓ₁ ^ 2 - ℓ₂ ^ 2) := by
      have h1 : c₂ • Q₂ = c₁ • Q₁ + (ℓ₁ ^ 2 - ℓ₂ ^ 2) := by linear_combination hPeq1 - hPeq2
      have h2 := congrArg (c₂⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ hc₂0, one_smul, smul_add, smul_smul] at h2
      exact h2
    rw [hQ₂_eq]
    refine Submodule.add_mem_sup
      (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      (Submodule.smul_mem _ _ (sub_mem
        ⟨Subalgebra.pow_mem _ (Algebra.subset_adjoin hℓ₁_V) 2, hℓ₁.pow 2⟩
        ⟨Subalgebra.pow_mem _ (Algebra.subset_adjoin hℓ₂_V) 2, hℓ₂.pow 2⟩))
  -- Choose a maximal pairwise-`Γ_{(ii)}`-disjoint subset `𝒯'₁ ⊆ 𝒯₁`.
  let goodT : Finset (Finset (MvPolynomial (Fin n) ℂ)) :=
    𝒯₁.powerset.filter fun S => Set.Pairwise (S : Set _) fun Q₁ Q₂ =>
      Disjoint (psgNeighborsII 𝒬 Q₁) (psgNeighborsII 𝒬 Q₂)
  have hgoodT_ne : goodT.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by
    simp⟩⟩
  obtain ⟨𝒯'₁, hT'1_mem, hT'1_max⟩ := Finset.exists_max_image goodT Finset.card hgoodT_ne
  have hT'1_sub : 𝒯'₁ ⊆ 𝒯₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hT'1_mem).1
  have hT'1_pw : Set.Pairwise (𝒯'₁ : Set _) fun Q₁ Q₂ =>
      Disjoint (psgNeighborsII 𝒬 Q₁) (psgNeighborsII 𝒬 Q₂) :=
    (Finset.mem_filter.mp hT'1_mem).2
  have hT'1_card : (𝒯'₁.card : ℝ) ≤ 10 / δ := by
    by_cases hQ0 : 𝒬.card = 0
    · have h0 : 𝒯'₁ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero
        ((Finset.card_le_card (hT'1_sub.trans (Finset.filter_subset _ _))).trans (le_of_eq hQ0)))
      rw [h0, Finset.card_empty, Nat.cast_zero]; positivity
    have hQpos : (0 : ℝ) < (𝒬.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hQ0
    let nbF : MvPolynomial (Fin n) ℂ → Finset (MvPolynomial (Fin n) ℂ) := fun Q =>
      𝒬.filter fun P => P ∈ psgNeighborsII 𝒬 Q
    have hdisj_un : (𝒯'₁.biUnion nbF).card = ∑ Q ∈ 𝒯'₁, (nbF Q).card := by
      refine Finset.card_biUnion fun Q₁ hQ₁ Q₂ hQ₂ hne => Finset.disjoint_left.mpr fun P h1 h2 => ?_
      exact Set.disjoint_left.mp (hT'1_pw hQ₁ hQ₂ hne)
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hsub_Q : 𝒯'₁.biUnion nbF ⊆ 𝒬 := fun P hP => by
      rcases Finset.mem_biUnion.mp hP with ⟨_, _, h2⟩
      exact (Finset.mem_filter.mp h2).1
    have hsum_ge : (𝒯'₁.card : ℝ) * ((δ / 10) * (𝒬.card : ℝ)) ≤ (𝒬.card : ℝ) := by
      have h1 : (𝒯'₁.card : ℝ) * ((δ / 10) * (𝒬.card : ℝ)) ≤ ∑ Q ∈ 𝒯'₁, ((nbF Q).card : ℝ) := by
        calc (𝒯'₁.card : ℝ) * ((δ / 10) * (𝒬.card : ℝ))
            = ∑ _Q ∈ 𝒯'₁, ((δ / 10) * (𝒬.card : ℝ)) := by simp
          _ ≤ _ := Finset.sum_le_sum fun Q hQ => by
              have hcoe : (nbF Q : Set _) = psgNeighborsII 𝒬 Q := by
                ext P; simp only [nbF, Finset.mem_coe, Finset.mem_filter, and_iff_right_iff_imp]
                exact fun h => h.1
              rw [← Set.ncard_coe_finset (nbF Q), hcoe]
              exact (Finset.mem_filter.mp (hT'1_sub hQ)).2.2
      have h2 : (∑ Q ∈ 𝒯'₁, ((nbF Q).card : ℝ)) ≤ (𝒬.card : ℝ) := by
        rw [← Nat.cast_sum, ← hdisj_un]
        exact_mod_cast Finset.card_le_card hsub_Q
      exact h1.trans h2
    rw [le_div_iff₀ hδ0]
    have h3 : (𝒯'₁.card : ℝ) * δ * (𝒬.card : ℝ) ≤ 10 * (𝒬.card : ℝ) := by linarith
    exact le_of_mul_le_mul_right h3 hQpos
  have hT1_cov : ∀ Q ∈ 𝒯₁, Q ∈ Submodule.span ℂ (𝒯'₁ : Set _) ⊔ quadInSubspace V := by
    intro Q hQ
    by_cases hQS : Q ∈ 𝒯'₁
    · exact Submodule.mem_sup_left (Submodule.subset_span hQS)
    · have hnot_good : insert Q 𝒯'₁ ∉ goodT := fun hmem => by
        have hle := hT'1_max (insert Q 𝒯'₁) hmem
        rw [Finset.card_insert_of_notMem hQS] at hle; omega
      have hnot_pw : ¬ Set.Pairwise ((insert Q 𝒯'₁ : Finset _) : Set (MvPolynomial (Fin n) ℂ))
          (fun Q₁ Q₂ => Disjoint (psgNeighborsII 𝒬 Q₁) (psgNeighborsII 𝒬 Q₂)) := fun hpw =>
        hnot_good (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.insert_subset hQ hT'1_sub), hpw⟩)
      have hex : ∃ Q₁ ∈ 𝒯'₁, ¬ Disjoint (psgNeighborsII 𝒬 Q₁) (psgNeighborsII 𝒬 Q) := by
        by_contra hall; push Not at hall
        apply hnot_pw
        intro x hx y hy hxy
        rw [Finset.coe_insert, Set.mem_insert_iff] at hx hy
        rcases hx with rfl | hxS <;> rcases hy with rfl | hyS
        · exact absurd rfl hxy
        · exact (hall y hyS).symm
        · exact hall x hxS
        · exact hT'1_pw hxS hyS hxy
      rcases hex with ⟨Q₁, hQ₁S, hnd⟩
      have hne : (psgNeighborsII 𝒬 Q₁ ∩ psgNeighborsII 𝒬 Q).Nonempty :=
        Set.not_disjoint_iff_nonempty_inter.mp hnd
      have hmem := hT1_share Q₁ (hT'1_sub hQ₁S) Q hQ hne
      exact (sup_le_sup (a := Submodule.span ℂ ({Q₁} : Set (MvPolynomial (Fin n) ℂ)))
        (b := Submodule.span ℂ (𝒯'₁ : Set (MvPolynomial (Fin n) ℂ)))
        (Submodule.span_mono fun x hx => by rw [Set.mem_singleton_iff.mp hx]; exact hQ₁S)
        (le_refl (quadInSubspace V))) hmem
  -- Apply `robust_sg_mod_subspace` to `𝒬' := 𝒬 \ ℬ_rem` modulo `W := W_base ⊔ span 𝒯'₁ ⊔ ℂ[V]₂`.
  let W : Submodule ℂ (MvPolynomial (Fin n) ℂ) :=
    W_base ⊔ Submodule.span ℂ (𝒯'₁ : Set _) ⊔ quadInSubspace V
  have : Module.Finite ℂ (Submodule.span ℂ (𝒯'₁ : Set (MvPolynomial (Fin n) ℂ))) :=
    Module.Finite.span_of_finite ℂ 𝒯'₁.finite_toSet
  have hqV_fin : Module.Finite ℂ (quadInSubspace V) := by
    let b := Module.finBasisOfFinrankEq ℂ V rfl
    let S : Finset (MvPolynomial (Fin n) ℂ) :=
      (univ ×ˢ univ : Finset (Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ V))).image
        fun p => (b p.1).1 * (b p.2).1
    have hle : quadInSubspace V ≤ Submodule.span ℂ (S : Set (MvPolynomial (Fin n) ℂ)) := by
      intro Q hQ
      have hms : minSpace Q ≤ V := (mem_quadInSubspace_iff_minSpace_le hV hQ.2).mp hQ
      obtain ⟨f, g, hf, hg, hrep⟩ := hasQuadRep_sRank hQ.2
      have hsp := minimal_rep_span_eq_minSpace hQ.2 hf hg hrep
      rw [hrep]
      refine Submodule.sum_mem _ fun k _ => ?_
      have hfk : f k ∈ V := hms (hsp ▸ Submodule.subset_span (Or.inl ⟨k, rfl⟩))
      have hgk : g k ∈ V := hms (hsp ▸ Submodule.subset_span (Or.inr ⟨k, rfl⟩))
      have hf_exp : f k = ∑ i, b.repr ⟨f k, hfk⟩ i • (b i).1 := by
        have h1 : (∑ i, b.repr ⟨f k, hfk⟩ i • b i : V) = ⟨f k, hfk⟩ := b.sum_repr ⟨f k, hfk⟩
        simpa only [Submodule.coe_sum, SetLike.val_smul] using (congrArg Subtype.val h1).symm
      have hg_exp : g k = ∑ j, b.repr ⟨g k, hgk⟩ j • (b j).1 := by
        have h1 : (∑ j, b.repr ⟨g k, hgk⟩ j • b j : V) = ⟨g k, hgk⟩ := b.sum_repr ⟨g k, hgk⟩
        simpa only [Submodule.coe_sum, SetLike.val_smul] using (congrArg Subtype.val h1).symm
      rw [hf_exp, hg_exp, Finset.sum_mul]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [Finset.mul_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨mem_univ i, mem_univ j⟩, rfl⟩)))
    have : Module.Finite ℂ (Submodule.span ℂ (S : Set (MvPolynomial (Fin n) ℂ))) :=
      Module.Finite.span_of_finite ℂ S.finite_toSet
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have : Module.Finite ℂ (W_base ⊔ Submodule.span ℂ (𝒯'₁ : Set _) : Submodule ℂ _) :=
    Submodule.finite_sup _ _
  have : Module.Finite ℂ W := Submodule.finite_sup _ _
  let 𝒬' : Finset (MvPolynomial (Fin n) ℂ) := 𝒬 \ ℬ_rem
  have hQ'_pw : PairwiseLinIndep 𝒬' :=
    ⟨fun v hv => h𝒬.2.1.1 v (Finset.sdiff_subset hv),
     fun u hu v hv huv => h𝒬.2.1.2 u (Finset.sdiff_subset hu) v (Finset.sdiff_subset hv) huv⟩
  have hQ'_deg : ∀ Q ∈ 𝒬', Q ∉ W → (7 * δ / 10) * (𝒬'.card : ℝ) ≤
      (({P : MvPolynomial (Fin n) ℂ | P ∈ 𝒬' ∧ P ≠ Q ∧
        ∃ T ∈ 𝒬', T ≠ Q ∧ T ≠ P ∧ T ∈ Submodule.span ℂ ({Q, P} : Set _)}).ncard : ℝ) := by
    intro Q hQ' hQW
    have hQm : Q ∈ 𝒬 := (Finset.mem_sdiff.mp hQ').1
    have hQH : Q ∈ HRIdealV 𝒬 𝒥 V := by
      by_contra hnot
      exact hQW (Submodule.mem_sup_left (Submodule.mem_sup_left (hW_cov Q hQ' hnot)))
    have hQ_notT1 : Q ∉ 𝒯₁ := fun h1 =>
      hQW (by
        have hmem := hT1_cov Q h1
        exact (sup_le_sup
          (a := Submodule.span ℂ (𝒯'₁ : Set (MvPolynomial (Fin n) ℂ)))
          (b := W_base ⊔ Submodule.span ℂ (𝒯'₁ : Set (MvPolynomial (Fin n) ℂ)))
          le_sup_right (le_refl (quadInSubspace V))) hmem)
    have hII_lt : ((psgNeighborsII 𝒬 Q).ncard : ℝ) < (δ / 10) * (𝒬.card : ℝ) := by
      by_contra hge; push Not at hge
      exact hQ_notT1 (Finset.mem_filter.mpr ⟨hQm, hQH, hge⟩)
    have hIII_emp : psgNeighborsIII 𝒬 Q = ∅ := by
      ext P
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, _, T, _, _, _, _, hIII⟩
      have hgt := sRank_restrictPerp_gt_two_of_mem_hr hV hrank (Or.inr hQH)
      have hle1 := sRank_restrictPerp_le hV (h𝒬.1 Q hQm).1
      have hle2 := sRank_le_two_of_structureCaseIII_left (h𝒬.1 Q hQm).1 hIII
      omega
    have hpart : psgNeighbors 𝒬 Q ⊆ psgNeighborsI 𝒬 Q ∪ psgNeighborsII 𝒬 Q := by
      intro P hP
      rcases hP.2.2 with ⟨T, hTm, hTQ, hTP, hTrad⟩
      rcases shpilka_structure_theorem (h𝒬.1 Q hQm).1 (h𝒬.1 P hP.1).1 (h𝒬.1 T hTm).1 hTrad with
          h1 | h2 | h3
      · exact Or.inl ⟨hP.1, hP.2.1, T, hTm, hTQ, hTP, h1⟩
      · exact Or.inr ⟨hP.1, hP.2.1, hP.2.2, h2⟩
      · exfalso
        have hmem : P ∈ psgNeighborsIII 𝒬 Q := ⟨hP.1, hP.2.1, T, hTm, hTQ, hTP, hTrad, h3⟩
        rw [hIII_emp] at hmem; exact hmem
    have hfinI : (psgNeighborsI 𝒬 Q).Finite := 𝒬.finite_toSet.subset fun _ h => h.1
    have hfinII : (psgNeighborsII 𝒬 Q).Finite := 𝒬.finite_toSet.subset fun _ h => h.1
    have hI_ge : (9 * δ / 10) * (𝒬.card : ℝ) ≤ ((psgNeighborsI 𝒬 Q).ncard : ℝ) := by
      have h1 : (psgNeighbors 𝒬 Q).ncard ≤
          (psgNeighborsI 𝒬 Q).ncard + (psgNeighborsII 𝒬 Q).ncard :=
        (Set.ncard_le_ncard hpart (hfinI.union hfinII)).trans (Set.ncard_union_le _ _)
      have h1R : ((psgNeighbors 𝒬 Q).ncard : ℝ) ≤
          ((psgNeighborsI 𝒬 Q).ncard : ℝ) + ((psgNeighborsII 𝒬 Q).ncard : ℝ) := by
        exact_mod_cast h1
      have hdeg : δ * (𝒬.card : ℝ) ≤ ((psgNeighbors 𝒬 Q).ncard : ℝ) := h𝒬.2.2 Q hQm
      linarith
    have hrem_loss := card_psgNeighborsI_sdiff_finset_le h𝒬.2.1 hQm (Finset.mem_sdiff.mp hQ').2
    have hrem_R : ((psgNeighborsI 𝒬 Q).ncard : ℝ) ≤
        ((psgNeighborsI 𝒬' Q).ncard : ℝ) + 2 * (ℬ_rem.card : ℝ) := by exact_mod_cast hrem_loss
    have hQ'_le : (𝒬'.card : ℝ) ≤ (𝒬.card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.sdiff_subset
    have hδ7 : (0 : ℝ) ≤ 7 * δ / 10 := by positivity
    have hgoal_eq : psgNeighborsI 𝒬' Q = {P : MvPolynomial (Fin n) ℂ | P ∈ 𝒬' ∧ P ≠ Q ∧
        ∃ T ∈ 𝒬', T ≠ Q ∧ T ≠ P ∧ T ∈ Submodule.span ℂ ({Q, P} : Set _)} := rfl
    rw [← hgoal_eq]
    calc (7 * δ / 10) * (𝒬'.card : ℝ)
        ≤ (7 * δ / 10) * (𝒬.card : ℝ) := mul_le_mul_of_nonneg_left hQ'_le hδ7
      _ ≤ ((psgNeighborsI 𝒬' Q).ncard : ℝ) := by linarith
  have hQ'_dim := robust_sg_mod_subspace W 𝒬' (by positivity : 0 < 7 * δ / 10)
    (by linarith : 7 * δ / 10 ≤ 1) hQ'_pw hQ'_deg
  have hW_dim : (Module.finrank ℂ W : ℝ) ≤
      (Module.finrank ℂ W_base : ℝ) + 10 / δ + (Module.finrank ℂ V : ℝ) ^ 2 := by
    have h1 : Module.finrank ℂ W ≤
        Module.finrank ℂ
          (W_base ⊔ Submodule.span ℂ (𝒯'₁ : Set (MvPolynomial (Fin n) ℂ)) : Submodule ℂ _) +
          Module.finrank ℂ (quadInSubspace V) := by
      have hsup_eq := Submodule.finrank_sup_add_finrank_inf_eq
        (W_base ⊔ Submodule.span ℂ (𝒯'₁ : Set (MvPolynomial (Fin n) ℂ))) (quadInSubspace V)
      change Module.finrank ℂ W + _ = _ at hsup_eq
      omega
    have h2 : Module.finrank ℂ
        (W_base ⊔ Submodule.span ℂ (𝒯'₁ : Set (MvPolynomial (Fin n) ℂ)) : Submodule ℂ _) ≤
        Module.finrank ℂ W_base +
          Module.finrank ℂ (Submodule.span ℂ (𝒯'₁ : Set (MvPolynomial (Fin n) ℂ))) := by
      have := Submodule.finrank_sup_add_finrank_inf_eq W_base
        (Submodule.span ℂ (𝒯'₁ : Set (MvPolynomial (Fin n) ℂ)))
      omega
    have h3 : Module.finrank ℂ (Submodule.span ℂ (𝒯'₁ : Set (MvPolynomial (Fin n) ℂ))) ≤
        𝒯'₁.card := finrank_span_finset_le_card 𝒯'₁
    have h4 : Module.finrank ℂ (quadInSubspace V) ≤ Module.finrank ℂ V ^ 2 :=
      finrank_quadInSubspace_le hV
    have h5 : (Module.finrank ℂ W : ℝ) ≤
        (Module.finrank ℂ W_base : ℝ) + (𝒯'₁.card : ℝ) + (Module.finrank ℂ V : ℝ) ^ 2 := by
      exact_mod_cast (show Module.finrank ℂ W ≤ _ by omega)
    linarith
  have h25 : 25 / (7 * δ / 10) ≤ 36 / δ := by
    have h1 : 25 / (7 * δ / 10) = (250 / 7) / δ := by field_simp; ring
    rw [h1]
    exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hδ0)
  refine ⟨𝒯'₁, hT'1_sub.trans (Finset.filter_subset _ _), hT'1_card, ?_⟩
  change (Module.finrank ℂ
    (Submodule.span ℂ ((𝒬 \ ℬ_rem : Finset _) : Set (MvPolynomial (Fin n) ℂ))) : ℝ) ≤ _ at hQ'_dim
  have h46 : (10 : ℝ) / δ + 36 / δ = 46 / δ := by ring
  linarith

/-! ### Main Theorem (`thm:psg-robust`): Robust Sylvester–Gallai Theorem for Quadratics -/

/-- **Main Theorem (Theorem 1.12 / Theorem 5.1, `thm:psg-robust`)**: there exists a universal
constant `C > 0` such that for every `n : ℕ`, every `δ ∈ (0, 1]`, and every finite `δ`-PSG
configuration `𝒬` of pairwise linearly independent irreducible homogeneous quadratic polynomials
over `ℂ`, the linear span of `𝒬` satisfies `dim(span 𝒬) ≤ C / δ¹⁶`. -/
theorem robust_psg_quadratic :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (𝒬 : Finset (MvPolynomial (Fin n) ℂ)) {δ : ℝ},
      0 < δ → δ ≤ 1 → IsDeltaPSGConfig 𝒬 δ →
      (Module.finrank ℂ (Submodule.span ℂ (𝒬 : Set (MvPolynomial (Fin n) ℂ))) : ℝ) ≤
        C / δ ^ 16 := by
  classical
  refine ⟨(10 : ℝ) ^ 25, by positivity, ?_⟩
  intro n 𝒬 δ hδ0 hδ1 h𝒬
  have := finiteDimensional_linearForms n
  -- Step 1: Claim 5.5 (`cla:Iexists`) gives `(V, 𝒥)` with `dim V ≤ 3010000 / δ²`, `|𝒥| ≤ 1000 / δ`,
  -- `𝒬 ⊆ span 𝒥 ⊔ idealOf V`, and `∀ 0 ≠ R ∈ span 𝒥, 2 < sRank (restrictPerp V R)`.
  obtain ⟨V, hV, 𝒥, _, hV_dim, hJ_card, hcov, hrank⟩ :=
    exists_subspace_and_high_rank_basis hδ0 hδ1 h𝒬
  have := finiteDimensional_of_le_linearForms hV
  -- Step 2: Claims 5.11–5.12 (`cla:decreaseCideal`, `cla:B2`) give `ℬ'₁, ℬ₂, V'` covering
  -- `LRIdealV \ ℬ_rem` inside `quadInSubspace V'`.
  obtain ⟨ℬ'₁, ℬ₂, V', hun_LR, hV_le_V', hV'_le, hV'_dim, hun_V', hrem_card, hrem_deg⟩ :=
    claim_decrease_C_ideal hδ0 hδ1 hV h𝒬 hcov hrank
  have := finiteDimensional_of_le_linearForms hV'_le
  let ℬ_rem : Finset (MvPolynomial (Fin n) ℂ) :=
    𝒬.filter fun Q => Q ∈ LRIdealV 𝒬 V \ ((ℬ'₁ ∪ ℬ₂ : Finset _) : Set (MvPolynomial (Fin n) ℂ))
  have hrem_coe : (ℬ_rem : Set (MvPolynomial (Fin n) ℂ)) =
      LRIdealV 𝒬 V \ ((ℬ'₁ ∪ ℬ₂ : Finset _) : Set (MvPolynomial (Fin n) ℂ)) := by
    ext Q; simp only [ℬ_rem, Finset.mem_coe, Finset.mem_filter, and_iff_right_iff_imp]
    exact fun h => h.1.1
  have hrem_card' : (ℬ_rem.card : ℝ) ≤ (δ / 10) * (𝒬.card : ℝ) := by
    rw [← Set.ncard_coe_finset, hrem_coe]; exact hrem_card
  -- Step 3: Apply Claim 5.13 (`cla:decreaseJideal`) with `W_base := span 𝒥 ⊔ quadInSubspace V'`.
  let W_base : Submodule ℂ (MvPolynomial (Fin n) ℂ) :=
    Submodule.span ℂ (𝒥 : Set _) ⊔ quadInSubspace V'
  have : Module.Finite ℂ (Submodule.span ℂ (𝒥 : Set (MvPolynomial (Fin n) ℂ))) :=
    Module.Finite.span_of_finite ℂ 𝒥.finite_toSet
  have hqV'_fin : Module.Finite ℂ (quadInSubspace V') := by
    let b := Module.finBasisOfFinrankEq ℂ V' rfl
    let S : Finset (MvPolynomial (Fin n) ℂ) :=
      (univ ×ˢ univ : Finset (Fin (Module.finrank ℂ V') × Fin (Module.finrank ℂ V'))).image
        fun p => (b p.1).1 * (b p.2).1
    have hle : quadInSubspace V' ≤ Submodule.span ℂ (S : Set _) := by
      intro Q hQ
      have hms : minSpace Q ≤ V' := (mem_quadInSubspace_iff_minSpace_le hV'_le hQ.2).mp hQ
      obtain ⟨f, g, hf, hg, hrep⟩ := hasQuadRep_sRank hQ.2
      have hsp := minimal_rep_span_eq_minSpace hQ.2 hf hg hrep
      rw [hrep]
      refine Submodule.sum_mem _ fun k _ => ?_
      have hfk : f k ∈ V' := hms (hsp ▸ Submodule.subset_span (Or.inl ⟨k, rfl⟩))
      have hgk : g k ∈ V' := hms (hsp ▸ Submodule.subset_span (Or.inr ⟨k, rfl⟩))
      have hf_exp : f k = ∑ i, b.repr ⟨f k, hfk⟩ i • (b i).1 := by
        have h1 : (∑ i, b.repr ⟨f k, hfk⟩ i • b i : V') = ⟨f k, hfk⟩ := b.sum_repr ⟨f k, hfk⟩
        simpa only [Submodule.coe_sum, SetLike.val_smul] using (congrArg Subtype.val h1).symm
      have hg_exp : g k = ∑ j, b.repr ⟨g k, hgk⟩ j • (b j).1 := by
        have h1 : (∑ j, b.repr ⟨g k, hgk⟩ j • b j : V') = ⟨g k, hgk⟩ := b.sum_repr ⟨g k, hgk⟩
        simpa only [Submodule.coe_sum, SetLike.val_smul] using (congrArg Subtype.val h1).symm
      rw [hf_exp, hg_exp, Finset.sum_mul]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [Finset.mul_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨mem_univ i, mem_univ j⟩, rfl⟩)))
    have : Module.Finite ℂ (Submodule.span ℂ (S : Set (MvPolynomial (Fin n) ℂ))) :=
      Module.Finite.span_of_finite ℂ S.finite_toSet
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have : Module.Finite ℂ W_base := Submodule.finite_sup _ _
  have hW_cov : ∀ Q ∈ 𝒬 \ ℬ_rem, Q ∉ HRIdealV 𝒬 𝒥 V → Q ∈ W_base := by
    intro Q hQ hnotH
    have hQm : Q ∈ 𝒬 := (Finset.mem_sdiff.mp hQ).1
    have hQnotRem : Q ∉ ℬ_rem := (Finset.mem_sdiff.mp hQ).2
    have hqV_le_qV' : quadInSubspace V ≤ quadInSubspace V' := fun F hF =>
      ⟨Algebra.adjoin_mono (fun _ h => hV_le_V' h) hF.1, hF.2⟩
    rcases mem_four_way_partition hcov hQm with h1 | h2 | h3 | h4
    · exact Submodule.mem_sup_right (hqV_le_qV' h1.2)
    · have hQu : Q ∈ ℬ'₁ ∪ ℬ₂ := by
        by_contra hnot
        exact hQnotRem (Finset.mem_filter.mpr ⟨hQm, h2, by simpa using hnot⟩)
      exact Submodule.mem_sup_right (hun_V' Q hQu)
    · exact (sup_le_sup le_rfl hqV_le_qV') h3.2.1
    · exact absurd h4 hnotH
  obtain ⟨_, _, _, hQ'_dim⟩ :=
    claim_decrease_J_ideal hδ0 hδ1 hV h𝒬 hcov hrank ℬ_rem hrem_card' W_base hW_cov
  -- Step 4: Every `P ∈ ℬ_rem` lies in `span (𝒬 \ ℬ_rem)` via `obs:cut-case-1`!
  have hspan_eq : Submodule.span ℂ (𝒬 : Set (MvPolynomial (Fin n) ℂ)) =
      Submodule.span ℂ ((𝒬 \ ℬ_rem : Finset _) : Set (MvPolynomial (Fin n) ℂ)) := by
    refine le_antisymm ?_ (Submodule.span_mono (Finset.coe_subset.mpr Finset.sdiff_subset))
    rw [Submodule.span_le]
    intro P hPm
    by_cases hPrem : P ∈ ℬ_rem
    · have hPmem : P ∈ LRIdealV 𝒬 V \ ((ℬ'₁ ∪ ℬ₂ : Finset _) : Set _) :=
        (Finset.mem_filter.mp hPrem).2
      have hQpos : (0 : ℝ) < (𝒬.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨P, hPm⟩
      have hdeg_pos : 0 < (psgNeighbors 𝒬 P ∩ (HRIdealV 𝒬 𝒥 V ∪ HRV 𝒬 𝒥 V)).ncard := by
        have h1 : 0 < (δ / 10) * (𝒬.card : ℝ) := by positivity
        exact_mod_cast lt_of_lt_of_le h1 (hrem_deg P hPmem)
      obtain ⟨Q, hQpsg, hQhr⟩ := (Set.ncard_pos
        (s := psgNeighbors 𝒬 P ∩ (HRIdealV 𝒬 𝒥 V ∪ HRV 𝒬 𝒥 V))
        (𝒬.finite_toSet.subset fun _ h => h.1.1)).mp hdeg_pos
      rcases hQpsg.2.2 with ⟨T, hTm, hTP, hTQ, hTrad⟩
      have hI : StructureCaseI P Q T :=
        obs_cut_case_1_part1 hV h𝒬.1 hrank (Or.inl hPmem.1) hQhr (h𝒬.1 T hTm).1 hTrad
      have hQ_notId : Q ∉ idealOf V := by
        rcases hQhr with h | h
        · exact h.2.2.1
        · exact hrv_not_mem_idealOf hV hrank h
      have hQ_in : Q ∈ 𝒬 \ ℬ_rem := Finset.mem_sdiff.mpr ⟨hQpsg.1, fun h =>
        hQ_notId (Finset.mem_filter.mp h).2.1.2.1⟩
      have hQ_sp : Q ∈ Submodule.span ℂ ({P, T} : Set _) :=
        mem_span_pair_swap (h𝒬.2.1.2 P hPm T hTm hTP.symm) hI
      have hT_notId : T ∉ idealOf V := by
        intro hTid
        have hle : Submodule.span ℂ ({P, T} : Set _) ≤ (idealOf V).restrictScalars ℂ := by
          rw [Submodule.span_le]; rintro _ (rfl | rfl)
          · exact hPmem.1.2.1
          · exact hTid
        exact hQ_notId (hle hQ_sp)
      have hT_in : T ∈ 𝒬 \ ℬ_rem := Finset.mem_sdiff.mpr ⟨hTm, fun h =>
        hT_notId (Finset.mem_filter.mp h).2.1.2.1⟩
      have hP_sp : P ∈ Submodule.span ℂ ({Q, T} : Set _) :=
        mem_span_pair_swap (h𝒬.2.1.2 Q hQpsg.1 T hTm hTQ.symm) (structureCaseI_symm hI)
      have hle : Submodule.span ℂ ({Q, T} : Set _) ≤
          Submodule.span ℂ ((𝒬 \ ℬ_rem : Finset _) : Set _) := by
        rw [Submodule.span_le]; rintro _ (rfl | rfl)
        · exact Submodule.subset_span (Finset.mem_coe.mpr hQ_in)
        · exact Submodule.subset_span (Finset.mem_coe.mpr hT_in)
      exact hle hP_sp
    · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hPm, hPrem⟩))
  -- Step 5: Assemble the numeric bound `≤ 10²⁵ / δ¹⁶`.
  rw [hspan_eq]
  have hWbase_dim : (Module.finrank ℂ W_base : ℝ) ≤
      1000 / δ + (Module.finrank ℂ V' : ℝ) ^ 2 := by
    have hsup : Module.finrank ℂ W_base ≤
        Module.finrank ℂ (Submodule.span ℂ (𝒥 : Set (MvPolynomial (Fin n) ℂ))) +
          Module.finrank ℂ (quadInSubspace V') := by
      have hsup_eq := Submodule.finrank_sup_add_finrank_inf_eq
        (Submodule.span ℂ (𝒥 : Set (MvPolynomial (Fin n) ℂ))) (quadInSubspace V')
      change Module.finrank ℂ W_base + _ = _ at hsup_eq
      omega
    have hJle : Module.finrank ℂ (Submodule.span ℂ (𝒥 : Set (MvPolynomial (Fin n) ℂ))) ≤
        𝒥.card := finrank_span_finset_le_card 𝒥
    have hqle : Module.finrank ℂ (quadInSubspace V') ≤ Module.finrank ℂ V' ^ 2 :=
      finrank_quadInSubspace_le hV'_le
    have hR : (Module.finrank ℂ W_base : ℝ) ≤
        (𝒥.card : ℝ) + (Module.finrank ℂ V' : ℝ) ^ 2 := by
      exact_mod_cast (show Module.finrank ℂ W_base ≤ 𝒥.card + Module.finrank ℂ V' ^ 2 by omega)
    linarith
  -- Monotonicity of `1 / δ^k` on `0 < δ ≤ 1`.
  have hinv_mono : ∀ {a b : ℕ}, a ≤ b → (1 : ℝ) / δ ^ a ≤ 1 / δ ^ b := fun {a b} hab => by
    rw [div_le_div_iff₀ (pow_pos hδ0 a) (pow_pos hδ0 b), one_mul, one_mul]
    exact pow_le_pow_of_le_one (le_of_lt hδ0) hδ1 hab
  have h1_4 : (1 : ℝ) ≤ 1 / δ ^ 4 := by simpa using hinv_mono (show 0 ≤ 4 by omega)
  have hV'_bound : (Module.finrank ℂ V' : ℝ) ≤ (2 * 10 ^ 12 : ℝ) / δ ^ 6 := by
    have hfac1 : 480100 / δ ^ 4 + 2 ≤ 500000 / δ ^ 4 := by
      have h2eq : (2 : ℝ) / δ ^ 4 = 2 * (1 / δ ^ 4) := by ring
      have : (2 : ℝ) ≤ 2 / δ ^ 4 := by linarith
      have : 480100 / δ ^ 4 + 2 / δ ^ 4 ≤ 500000 / δ ^ 4 := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt (pow_pos hδ0 4))
      linarith
    have hprod : (480100 / δ ^ 4 + 2) * (Module.finrank ℂ V : ℝ) ≤
        (500000 / δ ^ 4) * (3010000 / δ ^ 2) :=
      mul_le_mul hfac1 hV_dim (Nat.cast_nonneg _) (by positivity)
    have heq : (500000 / δ ^ 4) * (3010000 / δ ^ 2) = (1505000000000 : ℝ) / δ ^ 6 := by
      field_simp; ring
    have hle : (1505000000000 : ℝ) / δ ^ 6 ≤ (2 * 10 ^ 12 : ℝ) / δ ^ 6 :=
      div_le_div_of_nonneg_right (by norm_num) (le_of_lt (pow_pos hδ0 6))
    linarith
  have hV'_sq : (Module.finrank ℂ V' : ℝ) ^ 2 ≤ (4 * 10 ^ 24 : ℝ) / δ ^ 12 := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hV'_bound 2
    have heq : ((2 * 10 ^ 12 : ℝ) / δ ^ 6) ^ 2 = (4 * 10 ^ 24 : ℝ) / δ ^ 12 := by
      field_simp; ring
    rwa [heq] at h1
  have hV_sq : (Module.finrank ℂ V : ℝ) ^ 2 ≤ (10 ^ 14 : ℝ) / δ ^ 4 := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hV_dim 2
    have heq : ((3010000 : ℝ) / δ ^ 2) ^ 2 = (9060100000000 : ℝ) / δ ^ 4 := by field_simp; ring
    rw [heq] at h1
    exact h1.trans (div_le_div_of_nonneg_right (by norm_num) (le_of_lt (pow_pos hδ0 4)))
  have h_12_16 : (1 : ℝ) / δ ^ 12 ≤ 1 / δ ^ 16 := hinv_mono (by omega)
  have h_4_16 : (1 : ℝ) / δ ^ 4 ≤ 1 / δ ^ 16 := hinv_mono (by omega)
  have h_1_16 : (1 : ℝ) / δ ≤ 1 / δ ^ 16 := by simpa using hinv_mono (show 1 ≤ 16 by omega)
  have h_0_16 : (1 : ℝ) ≤ 1 / δ ^ 16 := by simpa using hinv_mono (show 0 ≤ 16 by omega)
  have h12 : (4 * 10 ^ 24 : ℝ) / δ ^ 12 ≤ (4 * 10 ^ 24 : ℝ) / δ ^ 16 := by
    have h := mul_le_mul_of_nonneg_left h_12_16 (by positivity : (0 : ℝ) ≤ 4 * 10 ^ 24)
    rwa [mul_one_div, mul_one_div] at h
  have h4 : (10 ^ 14 : ℝ) / δ ^ 4 ≤ (10 ^ 14 : ℝ) / δ ^ 16 := by
    have h := mul_le_mul_of_nonneg_left h_4_16 (by positivity : (0 : ℝ) ≤ 10 ^ 14)
    rwa [mul_one_div, mul_one_div] at h
  have h1046 : (1046 : ℝ) / δ ≤ (1046 : ℝ) / δ ^ 16 := by
    have h := mul_le_mul_of_nonneg_left h_1_16 (by positivity : (0 : ℝ) ≤ 1046)
    rwa [mul_one_div, mul_one_div] at h
  have hsum_top : (4 * 10 ^ 24 : ℝ) / δ ^ 16 + (10 ^ 14 : ℝ) / δ ^ 16 +
      (1046 : ℝ) / δ ^ 16 + (1 : ℝ) / δ ^ 16 ≤ (10 : ℝ) ^ 25 / δ ^ 16 := by
    have : (4 * 10 ^ 24 : ℝ) / δ ^ 16 + (10 ^ 14 : ℝ) / δ ^ 16 +
        (1046 : ℝ) / δ ^ 16 + (1 : ℝ) / δ ^ 16 =
        (4 * 10 ^ 24 + 10 ^ 14 + 1047 : ℝ) / δ ^ 16 := by ring
    rw [this]
    exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt (pow_pos hδ0 16))
  have h1000 : (1000 : ℝ) / δ + 46 / δ = 1046 / δ := by ring
  linarith

/-! ### Unconditional non-degenerate joint-hypothesis witness -/

/-- Non-degenerate joint-hypothesis witness for `robust_psg_quadratic` (`thm:psg-robust`):
in `ℂ[x₀, x₁, x₂]`, the four quadratics `x₀ x₁ + (k + 1) x₂²` (`k = 0, 1, 2, 3`) form a
`(3 / 4)`-PSG configuration of 4 pairwise linearly independent irreducible homogeneous quadratics
whose linear span has dimension `2`. -/
theorem robust_psg_quadratic_nonvacuous :
    ∃ (𝒬 : Finset (MvPolynomial (Fin 3) ℂ)),
      𝒬.card = 4 ∧
      IsDeltaPSGConfig 𝒬 (3 / 4) ∧
      Module.finrank ℂ (Submodule.span ℂ (𝒬 : Set (MvPolynomial (Fin 3) ℂ))) = 2 := by
  classical
  let Q : Fin 4 → MvPolynomial (Fin 3) ℂ := fun k =>
    X 0 * X 1 + C ((k.val + 1 : ℕ) : ℂ) * X 2 ^ 2
  have hQ_hom : ∀ k : Fin 4, (Q k).IsHomogeneous 2 := fun k =>
    ((isHomogeneous_X ℂ (0 : Fin 3)).mul (isHomogeneous_X ℂ 1)).add
      (((isHomogeneous_X ℂ (2 : Fin 3)).pow 2).C_mul _)
  have hQ_irr : ∀ k : Fin 4, Irreducible (Q k) := fun k => by
    rw [irreducible_iff_two_le_sRank (hQ_hom k)]
    have hc0 : ((k.val + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k.val)
    have hms_top : minSpace (Q k) = LinearForms 3 := by
      refine le_antisymm (minSpace_le_linearForms (hQ_hom k)) ?_
      intro f hf
      rw [← mkLinearForm_linearVec hf, mkLinearForm_apply]
      refine Submodule.sum_mem _ fun i _ => ?_
      have hXi : (X i : MvPolynomial (Fin 3) ℂ) ∈ minSpace (Q k) := by
        fin_cases i <;> dsimp only
        · have : pderiv (1 : Fin 3) (Q k) = X 0 := by simp [Q, sq, pderiv_X]
          change (X 0 : MvPolynomial (Fin 3) ℂ) ∈ minSpace (Q k)
          rw [← this]; exact Submodule.subset_span ⟨1, rfl⟩
        · have : pderiv (0 : Fin 3) (Q k) = X 1 := by simp [Q, sq, pderiv_X]
          change (X 1 : MvPolynomial (Fin 3) ℂ) ∈ minSpace (Q k)
          rw [← this]; exact Submodule.subset_span ⟨0, rfl⟩
        · have h2 : pderiv (2 : Fin 3) (Q k) = (2 * ((k.val + 1 : ℕ) : ℂ)) • X 2 := by
            simp only [Q, sq, map_add, pderiv_mul, pderiv_C, pderiv_X, Pi.single_apply,
              Fin.reduceEq, ↓reduceIte, Algebra.smul_def, MvPolynomial.algebraMap_eq,
              map_mul, map_ofNat]
            ring
          have h2c : (2 : ℂ) * ((k.val + 1 : ℕ) : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hc0
          have hX2 : (X 2 : MvPolynomial (Fin 3) ℂ) =
              (2 * ((k.val + 1 : ℕ) : ℂ))⁻¹ • pderiv 2 (Q k) := by
            rw [h2, smul_smul, inv_mul_cancel₀ h2c, one_smul]
          change (X 2 : MvPolynomial (Fin 3) ℂ) ∈ minSpace (Q k)
          rw [hX2]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)
      rw [C_mul']; exact Submodule.smul_mem _ _ hXi
    have hdim3 : Module.finrank ℂ (minSpace (Q k)) = 3 := by rw [hms_top, linearForms_finrank]
    have hle := finrank_minSpace_le_two_mul_sRank (hQ_hom k)
    omega
  -- `X 0 * X 1` and `X 2 ^ 2` are linearly independent.
  have hbase_li : LinearIndependent ℂ ![(X 0 * X 1 : MvPolynomial (Fin 3) ℂ), X 2 ^ 2] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h01 := congrArg (eval ![1, 1, 0]) hc
    have h22 := congrArg (eval ![0, 0, 1]) hc
    fin_cases i
    · simpa [Fin.sum_univ_two, Algebra.smul_def] using h01
    · simpa [Fin.sum_univ_two, Algebra.smul_def] using h22
  have hQ_li : ∀ i j : Fin 4, i ≠ j → LinearIndependent ℂ ![Q i, Q j] := by
    intro i j hij
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h01 := congrArg (eval ![1, 1, 0]) hc
    have h22 := congrArg (eval ![0, 0, 1]) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Q, Algebra.smul_def,
      MvPolynomial.algebraMap_eq, map_add, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val,
      mul_zero, zero_add, add_zero, mul_one, one_pow, zero_pow two_ne_zero, map_zero] at h01 h22
    have hne : ((i.val + 1 : ℕ) : ℂ) ≠ ((j.val + 1 : ℕ) : ℂ) := by
      intro heq
      have := Nat.cast_injective (R := ℂ) heq
      exact hij (Fin.ext (by omega))
    have hc1 : c 1 = 0 := by
      have hdiff : c 1 * (((j.val + 1 : ℕ) : ℂ) - ((i.val + 1 : ℕ) : ℂ)) = 0 := by
        linear_combination h22 - ((i.val + 1 : ℕ) : ℂ) * h01
      exact (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hne.symm)
    have hc0 : c 0 = 0 := by linear_combination h01 - hc1
    intro t; fin_cases t <;> assumption
  have hQ_inj : Function.Injective Q := by
    intro i j heq
    by_contra hij
    have h0 := (Fintype.linearIndependent_iff.mp (hQ_li i j hij)) ![1, -1]
      (by simp [Fin.sum_univ_two, heq]) 0
    simp at h0
  let 𝒬 : Finset (MvPolynomial (Fin 3) ℂ) := univ.image Q
  have hcard : 𝒬.card = 4 := by rw [Finset.card_image_of_injective _ hQ_inj]; simp
  have hspan_base : ∀ i j k : Fin 4, i ≠ j →
      Q k ∈ Submodule.span ℂ ({Q i, Q j} : Set (MvPolynomial (Fin 3) ℂ)) := by
    intro i j k hij
    have hne : ((j.val + 1 : ℕ) : ℂ) - ((i.val + 1 : ℕ) : ℂ) ≠ 0 :=
      sub_ne_zero.mpr fun heq => hij (Fin.ext (by have := Nat.cast_injective (R := ℂ) heq; omega))
    let β : ℂ := (((k.val + 1 : ℕ) : ℂ) - ((i.val + 1 : ℕ) : ℂ)) /
      (((j.val + 1 : ℕ) : ℂ) - ((i.val + 1 : ℕ) : ℂ))
    let α : ℂ := 1 - β
    have heq : Q k = α • Q i + β • Q j := by
      have h1 : α + β = 1 := by simp [α]
      have h2 : α * ((i.val + 1 : ℕ) : ℂ) + β * ((j.val + 1 : ℕ) : ℂ) =
          ((k.val + 1 : ℕ) : ℂ) := by
        simp only [α, β]; field_simp; ring
      simp only [Q, Algebra.smul_def, MvPolynomial.algebraMap_eq]
      calc (X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ) * X 1 +
              C ((k.val + 1 : ℕ) : ℂ) * X 2 ^ 2
          = C (α + β) * (X 0 * X 1) +
              C (α * ((i.val + 1 : ℕ) : ℂ) + β * ((j.val + 1 : ℕ) : ℂ)) * X 2 ^ 2 := by
            rw [h1, h2, map_one, one_mul]
        _ = C α * (X 0 * X 1 + C ((i.val + 1 : ℕ) : ℂ) * X 2 ^ 2) +
              C β * (X 0 * X 1 + C ((j.val + 1 : ℕ) : ℂ) * X 2 ^ 2) := by
            simp only [map_add, map_mul]; ring
    rw [heq]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  refine ⟨𝒬, hcard, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro P hP; rcases Finset.mem_image.mp hP with ⟨k, _, rfl⟩; exact ⟨hQ_hom k, hQ_irr k⟩
  · refine ⟨fun P hP => ?_, fun P hP R hR hPR => ?_⟩
    · rcases Finset.mem_image.mp hP with ⟨k, _, rfl⟩; exact (hQ_irr k).ne_zero
    · rcases Finset.mem_image.mp hP with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hR with ⟨j, _, rfl⟩
      exact hQ_li i j fun h => hPR (congrArg Q h)
  · intro P hP
    rcases Finset.mem_image.mp hP with ⟨i, _, rfl⟩
    have hsub : ((𝒬.erase (Q i) : Finset _) : Set (MvPolynomial (Fin 3) ℂ)) ⊆
        {R : MvPolynomial (Fin 3) ℂ | R ∈ 𝒬 ∧ R ≠ Q i ∧ SatisfiesPSG 𝒬 (Q i) R} := by
      intro R hR
      rcases Finset.mem_erase.mp (Finset.mem_coe.mp hR) with ⟨hRne, hRm⟩
      rcases Finset.mem_image.mp hRm with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun h => hRne (congrArg Q h.symm)
      -- Pick a third index `k ∉ {i, j}` in `Fin 4`.
      have hex : ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by
        have hlt : ({i, j} : Finset (Fin 4)).card < (univ : Finset (Fin 4)).card := by
          rw [Finset.card_pair hij]; simp
        obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨k, by simp_all⟩
      rcases hex with ⟨k, hki, hkj⟩
      refine ⟨hRm, hRne, Q k, Finset.mem_image_of_mem Q (mem_univ k),
        fun h => hki (hQ_inj h), fun h => hkj (hQ_inj h), Ideal.le_radical ?_⟩
      rcases Submodule.mem_span_pair.mp (hspan_base i j k hij) with ⟨α, β, hab⟩
      rw [← hab]
      exact Ideal.add_mem _
        (by rw [← C_mul']
            exact Ideal.mul_mem_left _ (C α) (Ideal.subset_span (Set.mem_insert _ _)))
        (by rw [← C_mul']
            exact Ideal.mul_mem_left _ (C β) (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    have hcard_er : (𝒬.erase (Q i)).card = 3 := by
      rw [Finset.card_erase_of_mem hP, hcard]
    have hle := Set.ncard_le_ncard hsub (𝒬.finite_toSet.subset fun _ h => h.1)
    rw [Set.ncard_coe_finset, hcard_er] at hle
    rw [hcard]
    have hleR : (3 : ℝ) ≤
        (({R : MvPolynomial (Fin 3) ℂ | R ∈ 𝒬 ∧ R ≠ Q i ∧ SatisfiesPSG 𝒬 (Q i) R}.ncard : ℕ) :
          ℝ) := by exact_mod_cast hle
    linarith
  · have hsp_eq : Submodule.span ℂ (𝒬 : Set (MvPolynomial (Fin 3) ℂ)) =
        Submodule.span ℂ (Set.range ![(X 0 * X 1 : MvPolynomial (Fin 3) ℂ), X 2 ^ 2]) := by
      refine le_antisymm ?_ ?_
      · rw [Submodule.span_le]
        intro P hP
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hP) with ⟨k, _, rfl⟩
        exact add_mem (Submodule.subset_span ⟨0, rfl⟩)
          (by rw [C_mul']; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        have h0_mem : Q 0 ∈ Submodule.span ℂ (𝒬 : Set _) :=
          Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem Q (mem_univ 0)))
        have h1_mem : Q 1 ∈ Submodule.span ℂ (𝒬 : Set _) :=
          Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem Q (mem_univ 1)))
        fin_cases i
        · have heq : (X 0 * X 1 : MvPolynomial (Fin 3) ℂ) = (2 : ℂ) • Q 0 - Q 1 := by
            simp only [Q, Fin.val_zero, Fin.val_one, Nat.zero_add, Nat.reduceAdd, Nat.cast_one,
              Nat.cast_ofNat, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_one, map_ofNat]
            ring
          simpa [heq] using sub_mem (Submodule.smul_mem _ (2 : ℂ) h0_mem) h1_mem
        · have heq : (X 2 ^ 2 : MvPolynomial (Fin 3) ℂ) = Q 1 - Q 0 := by
            simp only [Q, Fin.val_zero, Fin.val_one, Nat.zero_add, Nat.reduceAdd, Nat.cast_one,
              Nat.cast_ofNat, map_one, map_ofNat]
            ring
          simpa [heq] using sub_mem h1_mem h0_mem
    rw [hsp_eq, finrank_span_eq_card hbase_li, Fintype.card_fin]

end Papers.arxiv_2202_04932

end
