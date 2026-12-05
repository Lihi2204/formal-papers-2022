module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter G. Casazza, Ian Campbell, Tin T.
   Tran, "The core of a Grassmannian frame", arXiv:2202.07062v1, https://arxiv.org/abs/2202.07062,
   DOI: https://doi.org/10.1007/s00041-023-09998-y. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07062.OneGrassmannian
public import Papers.arxiv_2202_07062.Properties

/-!
# Grassmannian Frames of `n + 2` Vectors in `ℝ^n`

Formalization of Section 6 (`Grassmannian frames of n+2 vectors in ℝ^n`) of Casazza, Campbell,
and Tran, *The core of a Grassmannian frame* (`main.tex`,
`arXiv:2202.07062v1`, lines 489–520): the dichotomy between possessing an equiangular
`(n + 1)`-subset and having full core `frameCore X = X`, nonexistence of tight `(n + 2, n)`
Grassmannian frames for `n > 2`, and the tight `(4, 2)` MUB union witness showing sharpness at
`n = 2`.

## Main declarations

* Codimension-two core dichotomy (`Papers.arxiv_2202_07062`):
  `frameCore_eq_self_or_exists_equiangular_subset`,
  `exists_equiangular_subset_or_frameCore_eq_self`.
* Nonexistence of tight `(n + 2, n)` Grassmannian frames for `n > 2` (`Papers.arxiv_2202_07062`):
  `not_isUnitNormTight_of_isGrassmannian_finrank_add_two_set`,
  `not_isTight_of_isGrassmannian_finrank_add_two_set`,
  `not_isUnitNormTight_of_isGrassmannian_finrank_add_two`,
  `not_isTight_of_isGrassmannian_finrank_add_two`.
* Sharpness at `(4, 2)` (`Papers.arxiv_2202_07062`):
  `isTight_and_isGrassmannian_mubUnionFrame`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.07062v1`, Section 6,
lines 489–520):
*  (lines 491–500): `frameCore_eq_self_or_exists_equiangular_subset`,
  `exists_equiangular_subset_or_frameCore_eq_self`.
* Nonexistence of tight `(n + 2, n)` Grassmannian frames for `n > 2` (lines 504–516):
  `not_isUnitNormTight_of_isGrassmannian_finrank_add_two_set`,
  `not_isTight_of_isGrassmannian_finrank_add_two_set`,
  `not_isUnitNormTight_of_isGrassmannian_finrank_add_two`,
  `not_isTight_of_isGrassmannian_finrank_add_two`.
* Tight `(4, 2)` Grassmannian Remark (lines 518–519):
  `isTight_and_isGrassmannian_mubUnionFrame`.

## Formalization Notes

None (the finite-set formulation of  automatically forces `2 ≤ finrank ℝ E`, while
the family formulation also covers `finrank ℝ E = 1` where every `2`-subset is equiangular at
coherence `1`).
-/

@[expose] public section
noncomputable section

open Module (finrank)
open scoped InnerProductSpace

namespace Papers.arxiv_2202_07062

open FiniteFrame PaperLib.FiniteFrame

/-! ### Codimension-Two Core Dichotomy (`thm3`) -/

section CoreDichotomy

private lemma two_le_finrank_of_finset_card_eq_finrank_add_two {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Finset E}
    (hX_unit : ∀ y ∈ X, ‖y‖ = 1) (hcard : X.card = finrank ℝ E + 2) :
    2 ≤ finrank ℝ E := by
  classical
  by_contra hlt
  have hle1 : finrank ℝ E ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with hd0 | hd1
  · have hsub : Subsingleton E := (Module.finrank_zero_iff (R := ℝ) (M := E)).mp hd0
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
    have hnorm := hX_unit x hx
    rw [Subsingleton.elim x 0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  · let b := (stdOrthonormalBasis ℝ E).reindex (finCongr hd1)
    let u : E := b 0
    have hu_norm : ‖u‖ = 1 := b.orthonormal.norm_eq_one 0
    have hrepr : ∀ v : E, v = ⟪u, v⟫_ℝ • u := fun v ↦ by
      have hsum := b.sum_repr' v
      rw [Fin.sum_univ_one] at hsum
      simpa only [u, b.repr_apply_apply] using hsum.symm
    have hX_sub : X ⊆ ({u, -u} : Finset E) := fun v hv ↦ by
      have hv_norm := hX_unit v hv
      have huv_abs : |⟪u, v⟫_ℝ| = 1 := by
        have h := congrArg norm (hrepr v)
        rw [hv_norm, norm_smul, Real.norm_eq_abs, hu_norm, mul_one] at h
        exact h.symm
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases abs_eq zero_le_one |>.mp huv_abs with h1 | hm1
      · left; conv_lhs => rw [hrepr v, h1, one_smul]
      · right; conv_lhs => rw [hrepr v, hm1, neg_one_smul]
    have hle2 : X.card ≤ 2 := (Finset.card_le_card hX_sub).trans (Finset.card_le_two)
    omega

private lemma not_orthonormal_of_card_eq_finrank_add_two {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Finset E}
    (hcard : X.card = finrank ℝ E + 2) :
    ¬ Orthonormal ℝ (Subtype.val : X → E) := by
  intro horth
  have hle : Fintype.card X ≤ finrank ℝ E := horth.linearIndependent.fintype_card_le_finrank
  rw [Fintype.card_coe] at hle
  omega

/-- **Codimension-two core dichotomy (finite-set form).** Let `X : Finset E` be a Grassmannian
frame with `X.card = finrank ℝ E + 2`. Then either `X` contains an equiangular subset `Y ⊆ X` of
cardinality `finrank ℝ E + 1` at angle `setCoherence X`, or `frameCore X = X`. -/
theorem frameCore_eq_self_or_exists_equiangular_subset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Finset E}
    (hX : IsGrassmannian ℝ (Subtype.val : X → E)) (hcard : X.card = finrank ℝ E + 2) :
    (∃ Y : Finset E, Y ⊆ X ∧ Y.card = finrank ℝ E + 1 ∧
        IsEquiangular ℝ (Subtype.val : Y → E) ∧
        ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ‖⟪x, y⟫_ℝ‖ = setCoherence X) ∨
      frameCore X = X := by
  by_cases hcore : frameCore X = X
  · exact Or.inr hcore
  · refine Or.inl ?_
    have hX_unit : ∀ y ∈ X, ‖y‖ = 1 := fun y hy ↦ hX.isUnitNormFrame.isUnitNorm.norm_eq ⟨y, hy⟩
    have hd2 : 2 ≤ finrank ℝ E := two_le_finrank_of_finset_card_eq_finrank_add_two hX_unit hcard
    have hnorth : ¬ Orthonormal ℝ (Subtype.val : X → E) :=
      not_orthonormal_of_card_eq_finrank_add_two hcard
    have hsub : frameCore X ⊂ X := ssubset_iff_subset_ne.mpr ⟨frameCore_subset X, hcore⟩
    have hlt_card : (frameCore X).card < X.card := Finset.card_lt_card hsub
    have hle_card : finrank ℝ E + 1 ≤ (frameCore X).card :=
      finrank_add_one_le_card_frameCore hX hnorth
    have hcore_card : (frameCore X).card = finrank ℝ E + 1 := by omega
    have hcoh_lt : setCoherence X < 1 := setCoherence_lt_one_of_isGrassmannian hd2 hX
    have hspan_top := (span_alphaNeighbors_frameCore_eq_top hX hnorth).2
    have hpair : ∀ x ∈ frameCore X, ∀ y ∈ frameCore X, x ≠ y →
        ‖⟪x, y⟫_ℝ‖ = setCoherence X := by
      classical
      intro x hx y hy hxy
      have hnb_sub : alphaNeighbors (frameCore X) (setCoherence X) x ⊆ (frameCore X).erase x :=
        Finset.subset_erase.mpr ⟨alphaNeighbors_subset,
          not_mem_alphaNeighbors_self_of_lt_one (hX_unit x (frameCore_subset X hx)) hcoh_lt⟩
      have hfin_le : finrank ℝ E ≤ (alphaNeighbors (frameCore X) (setCoherence X) x).card := by
        calc finrank ℝ E
            = finrank ℝ (⊤ : Submodule ℝ E) := (finrank_top ℝ E).symm
          _ = finrank ℝ (Submodule.span ℝ
              (alphaNeighbors (frameCore X) (setCoherence X) x : Set E)) := by
              rw [hspan_top x hx]
          _ ≤ (alphaNeighbors (frameCore X) (setCoherence X) x).card :=
              finrank_span_finset_le_card _
      have her_card : ((frameCore X).erase x).card = finrank ℝ E := by
        rw [Finset.card_erase_of_mem hx, hcore_card]
        omega
      have hnb_eq : alphaNeighbors (frameCore X) (setCoherence X) x = (frameCore X).erase x :=
        Finset.eq_of_subset_of_card_le hnb_sub (by omega)
      have hy_er : y ∈ (frameCore X).erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
      rw [← hnb_eq] at hy_er
      exact (mem_alphaNeighbors_iff.mp hy_er).2
    have hequi : IsEquiangular ℝ (Subtype.val : ↥(frameCore X) → E) :=
      isEquiangular_iff.mpr
        ⟨isUnitNorm_iff.mpr fun x ↦ hX_unit x.1 (frameCore_subset X x.2),
         setCoherence X, setCoherence_nonneg X, fun i j hij ↦
          hpair i.1 i.2 j.1 j.2 (fun h ↦ hij (Subtype.ext h))⟩
    exact ⟨frameCore X, frameCore_subset X, hcore_card, hequi, hpair⟩

/-- **Codimension-two core dichotomy (indexed-family form).** Let `Φ : ι → E` be a Grassmannian
frame with `Fintype.card ι = finrank ℝ E + 2`. Then either `Φ` contains a `(finrank ℝ E + 1)`-subset
that is equiangular at `coherence ℝ Φ`, or `frameCore (Finset.univ.image Φ) = Finset.univ.image Φ`.
-/
theorem exists_equiangular_subset_or_frameCore_eq_self {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq E]
    {Φ : ι → E} (hΦ : IsGrassmannian ℝ Φ) (hcard : Fintype.card ι = finrank ℝ E + 2) :
    (∃ S : Finset ι, S.card = finrank ℝ E + 1 ∧
        IsEquiangular ℝ (fun i : S ↦ Φ i.1) ∧
        ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ‖⟪Φ i, Φ j⟫_ℝ‖ = coherence ℝ Φ) ∨
      frameCore (Finset.univ.image Φ) = Finset.univ.image Φ := by
  classical
  have hd_pos : 0 < finrank ℝ E := by
    by_contra hd0
    have hsub : Subsingleton E := (Module.finrank_zero_iff (R := ℝ) (M := E)).mp (by omega)
    have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨i₀⟩ := hne
    have hnorm := hΦ.isUnitNormFrame.isUnitNorm.norm_eq i₀
    rw [Subsingleton.elim (Φ i₀) 0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  by_cases hd2 : 2 ≤ finrank ℝ E
  · have hinj : Function.Injective Φ := hΦ.injective hd2
    let X : Finset E := Finset.univ.image Φ
    let e : ι ≃ X :=
      { toFun := fun i ↦ ⟨Φ i, Finset.mem_image_of_mem Φ (Finset.mem_univ i)⟩
        invFun := fun x ↦ Classical.choose (Finset.mem_image.mp x.2)
        left_inv := fun i ↦ hinj (Classical.choose_spec
          (Finset.mem_image.mp (Finset.mem_image_of_mem Φ (Finset.mem_univ i)))).2
        right_inv := fun x ↦ Subtype.ext (Classical.choose_spec (Finset.mem_image.mp x.2)).2 }
    have hX : IsGrassmannian ℝ (Subtype.val : X → E) :=
      (isGrassmannian_comp_equiv_iff e (Subtype.val : X → E)).mp
        ((show (Subtype.val : X → E) ∘ e = Φ from funext fun _ ↦ rfl).symm ▸ hΦ)
    have hX_card : X.card = finrank ℝ E + 2 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard]
    have hcoh_eq : setCoherence X = coherence ℝ Φ := setCoherence_image_univ_eq_of_injective hinj
    rcases frameCore_eq_self_or_exists_equiangular_subset hX hX_card with
        ⟨Y, hYX, hY_card, _, hY_pair⟩ | hcore
    · refine Or.inl ?_
      let S : Finset ι := Finset.univ.filter fun i ↦ Φ i ∈ Y
      have hS_img : S.image Φ = Y := by
        ext y
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S]
        refine ⟨fun ⟨i, hiY, hy⟩ ↦ hy ▸ hiY, fun hyY ↦ ?_⟩
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hYX hyY)
        exact ⟨i, hi.symm ▸ hyY, hi⟩
      have hS_card : S.card = finrank ℝ E + 1 := by
        rw [← Finset.card_image_of_injective S hinj, hS_img, hY_card]
      have hS_pair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ‖⟪Φ i, Φ j⟫_ℝ‖ = coherence ℝ Φ := by
        intro i hi j hj hij
        have hiY : Φ i ∈ Y := (Finset.mem_filter.mp hi).2
        have hjY : Φ j ∈ Y := (Finset.mem_filter.mp hj).2
        rw [← hcoh_eq]
        exact hY_pair (Φ i) hiY (Φ j) hjY (hinj.ne hij)
      have hequi : IsEquiangular ℝ (fun i : S ↦ Φ i.1) :=
        isEquiangular_iff.mpr
          ⟨isUnitNorm_iff.mpr fun i ↦ hΦ.isUnitNormFrame.isUnitNorm.norm_eq i.1,
           coherence ℝ Φ, coherence_nonneg Φ, fun i j hij ↦
            hS_pair i.1 i.2 j.1 j.2 (fun h ↦ hij (Subtype.ext h))⟩
      exact ⟨S, hS_card, hequi, hS_pair⟩
    · exact Or.inr hcore
  · refine Or.inl ?_
    have hd1 : finrank ℝ E = 1 := by omega
    let b := (stdOrthonormalBasis ℝ E).reindex (finCongr hd1)
    let u : E := b 0
    have hu_norm : ‖u‖ = 1 := b.orthonormal.norm_eq_one 0
    have hrepr : ∀ v : E, v = ⟪u, v⟫_ℝ • u := fun v ↦ by
      have hsum := b.sum_repr' v
      rw [Fin.sum_univ_one] at hsum
      simpa only [u, b.repr_apply_apply] using hsum.symm
    have hinner_one : ∀ i j : ι, ‖⟪Φ i, Φ j⟫_ℝ‖ = 1 := fun i j ↦ by
      have hnorm_ip : ∀ k : ι, ‖⟪u, Φ k⟫_ℝ‖ = 1 := fun k ↦ by
        have hk := congrArg norm (hrepr (Φ k))
        rw [hΦ.isUnitNormFrame.isUnitNorm.norm_eq k, norm_smul, hu_norm, mul_one] at hk
        exact hk.symm
      have hip : ⟪Φ i, Φ j⟫_ℝ = ⟪u, Φ i⟫_ℝ * ⟪u, Φ j⟫_ℝ := by
        conv_lhs => rw [hrepr (Φ i), hrepr (Φ j)]
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
      rw [hip, norm_mul, hnorm_ip i, hnorm_ip j, one_mul]
    have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hcoh_one : coherence ℝ Φ = 1 := by
      refine le_antisymm ((coherence_le_iff zero_le_one).mpr fun i j _ ↦ (hinner_one i j).le) ?_
      obtain ⟨i, j, hij⟩ := exists_pair_ne ι
      exact (hinner_one i j).symm.trans_le (norm_inner_le_coherence Φ hij)
    obtain ⟨S, -, hS_card⟩ :=
      Finset.exists_subset_card_eq (by rw [Finset.card_univ, hcard]; omega :
        finrank ℝ E + 1 ≤ (Finset.univ : Finset ι).card)
    refine ⟨S, hS_card, isEquiangular_iff.mpr
      ⟨isUnitNorm_iff.mpr fun i ↦ hΦ.isUnitNormFrame.isUnitNorm.norm_eq i.1,
       1, zero_le_one, fun i j _ ↦ hinner_one i.1 j.1⟩,
      fun i _ j _ _ ↦ by rw [hcoh_one, hinner_one i j]⟩

end CoreDichotomy

/-! ### Nonexistence of Tight `(n + 2, n)` Grassmannian Frames for `n > 2` -/

section CodimTwoNotTight

private lemma two_div_lt_finrank_mul_sq_oneGrassmannian {n : ℕ} (hn : 2 < n) :
    (2 : ℝ) / (n : ℝ) <
      (n : ℝ) * ((2 : ℝ) / (n : ℝ) * Real.cos (Real.pi / ((n : ℝ) + 2))) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hn_ge5 : (5 : ℝ) ≤ (n : ℝ) + 2 := by
    have : (3 : ℕ) ≤ n := hn
    exact_mod_cast Nat.add_le_add_right this 2
  have harg_lt : Real.pi / ((n : ℝ) + 2) < Real.pi / 4 :=
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
  have harg_mem1 : Real.pi / ((n : ℝ) + 2) ∈ Set.Icc 0 Real.pi :=
    ⟨(div_pos Real.pi_pos hn2_pos).le, div_le_self Real.pi_pos.le (by linarith)⟩
  have harg_mem2 : Real.pi / 4 ∈ Set.Icc 0 Real.pi :=
    ⟨(div_pos Real.pi_pos (by norm_num)).le, div_le_self Real.pi_pos.le (by norm_num)⟩
  have hcos_gt : Real.cos (Real.pi / 4) < Real.cos (Real.pi / ((n : ℝ) + 2)) :=
    Real.strictAntiOn_cos harg_mem1 harg_mem2 harg_lt
  rw [Real.cos_pi_div_four] at hcos_gt
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcos_sq : (1 / 2 : ℝ) < Real.cos (Real.pi / ((n : ℝ) + 2)) ^ 2 := by
    have hs_pos : (0 : ℝ) < Real.sqrt 2 / 2 :=
      div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
    have hsq_lt : (Real.sqrt 2 / 2) ^ 2 < Real.cos (Real.pi / ((n : ℝ) + 2)) ^ 2 :=
      sq_lt_sq' (by linarith) hcos_gt
    have hhalf : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, hs2]; norm_num
    linarith
  have hmul : (2 : ℝ) / (n : ℝ) = (n : ℝ) * ((2 : ℝ) / (n : ℝ)) ^ 2 * (1 / 2 : ℝ) := by
    field_simp [hn_pos.ne']
  have hcoeff_pos : 0 < (n : ℝ) * ((2 : ℝ) / (n : ℝ)) ^ 2 := by positivity
  calc (2 : ℝ) / (n : ℝ)
      = (n : ℝ) * ((2 : ℝ) / (n : ℝ)) ^ 2 * (1 / 2 : ℝ) := hmul
    _ < (n : ℝ) * ((2 : ℝ) / (n : ℝ)) ^ 2 * Real.cos (Real.pi / ((n : ℝ) + 2)) ^ 2 :=
        mul_lt_mul_of_pos_left hcos_sq hcoeff_pos
    _ = (n : ℝ) * ((2 : ℝ) / (n : ℝ) * Real.cos (Real.pi / ((n : ℝ) + 2))) ^ 2 := by ring

/-- **Nonexistence of tight `(n + 2, n)` Grassmannian frames for `n > 2` (finite-set form).**
If `2 < finrank ℝ E` and `X : Finset E` is a Grassmannian frame of cardinality
`finrank ℝ E + 2`, then `X` cannot be a unit-norm tight frame. -/
theorem not_isUnitNormTight_of_isGrassmannian_finrank_add_two_set {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hd : 2 < finrank ℝ E) {X : Finset E}
    (hXg : IsGrassmannian ℝ (Subtype.val : X → E)) (hcard : X.card = finrank ℝ E + 2) :
    ¬ IsUnitNormTight ℝ (Subtype.val : X → E) := by
  classical
  intro hXt
  set n : ℕ := finrank ℝ E
  have hd_pos : 0 < n := by omega
  have hd2 : 2 ≤ n := by omega
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hd_pos
  have hnot_etf : ¬ IsETF ℝ (Subtype.val : X → E) :=
    not_isETF_of_card_eq_finrank_add_two hd2 (by rw [Fintype.card_coe, hcard]) _
  let α : ℝ := setCoherence X
  have hα_nn : 0 ≤ α := setCoherence_nonneg X
  have hX_unit : ∀ y ∈ X, ‖y‖ = 1 := fun y hy ↦ hXt.isUnitNorm.norm_eq ⟨y, hy⟩
  rcases frameCore_eq_self_or_exists_equiangular_subset hXg hcard with
      ⟨Y, hYX, hY_card, _, hY_pair⟩ | hcore
  · have hsdiff_card : (X \ Y).card = 1 := by
      rw [Finset.card_sdiff_of_subset hYX, hcard, hY_card]
      omega
    obtain ⟨x₀, hx₀_eq⟩ := Finset.card_eq_one.mp hsdiff_card
    have hx₀_sdiff : x₀ ∈ X \ Y := hx₀_eq ▸ Finset.mem_singleton_self x₀
    obtain ⟨hx₀X, hx₀Y⟩ := Finset.mem_sdiff.mp hx₀_sdiff
    have hX_eq : insert x₀ Y = X := by
      ext z
      rw [Finset.mem_insert]
      constructor
      · rintro (rfl | hzY)
        · exact hx₀X
        · exact hYX hzY
      · intro hzX
        by_cases hzY : z ∈ Y
        · exact Or.inr hzY
        · have hzs : z ∈ ({x₀} : Finset E) := by
            rw [← hx₀_eq]
            exact Finset.mem_sdiff.mpr ⟨hzX, hzY⟩
          exact Or.inl (Finset.mem_singleton.mp hzs)
    let c : ℝ := ((n : ℝ) + 2) / (n : ℝ) - (1 + (n : ℝ) * α ^ 2)
    have hc_eq : ∀ y ∈ Y, ‖⟪y, x₀⟫_ℝ‖ ^ 2 = c := fun y hyY ↦ by
      have hyX : y ∈ X := hYX hyY
      have hsum_raw := hXt.sum_norm_inner_sq_eq_card_div_finrank hd_pos ⟨y, hyX⟩
      rw [Fintype.card_coe, hcard] at hsum_raw
      have hsum_X : ∑ z ∈ X, ‖⟪y, z⟫_ℝ‖ ^ 2 = ((n : ℝ) + 2) / (n : ℝ) := by
        rw [← Finset.sum_coe_sort X (fun z ↦ ‖⟪y, z⟫_ℝ‖ ^ 2)]
        exact_mod_cast hsum_raw
      rw [← hX_eq, Finset.sum_insert hx₀Y] at hsum_X
      have hsum_Y : ∑ z ∈ Y, ‖⟪y, z⟫_ℝ‖ ^ 2 = 1 + (n : ℝ) * α ^ 2 := by
        rw [← Finset.add_sum_erase Y (fun z ↦ ‖⟪y, z⟫_ℝ‖ ^ 2) hyY]
        have hyy : ‖⟪y, y⟫_ℝ‖ ^ 2 = 1 := by
          rw [real_inner_self_eq_norm_sq, hX_unit y hyX, one_pow, norm_one, one_pow]
        have hconst : ∀ z ∈ Y.erase y, ‖⟪y, z⟫_ℝ‖ ^ 2 = α ^ 2 := fun z hz ↦ by
          obtain ⟨hzy, hzY⟩ := Finset.mem_erase.mp hz
          rw [hY_pair y hyY z hzY hzy.symm]
        rw [hyy, Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem hyY,
          hY_card, Nat.add_sub_cancel, nsmul_eq_mul]
      rw [hsum_Y] at hsum_X
      exact eq_sub_iff_add_eq.mpr hsum_X
    have hx₀_sum : 1 + ((n : ℝ) + 1) * c = ((n : ℝ) + 2) / (n : ℝ) := by
      have hsum_raw := hXt.sum_norm_inner_sq_eq_card_div_finrank hd_pos ⟨x₀, hx₀X⟩
      rw [Fintype.card_coe, hcard] at hsum_raw
      have hsum_X : ∑ z ∈ X, ‖⟪x₀, z⟫_ℝ‖ ^ 2 = ((n : ℝ) + 2) / (n : ℝ) := by
        rw [← Finset.sum_coe_sort X (fun z ↦ ‖⟪x₀, z⟫_ℝ‖ ^ 2)]
        exact_mod_cast hsum_raw
      rw [← hX_eq, Finset.sum_insert hx₀Y] at hsum_X
      have hx₀x₀ : ‖⟪x₀, x₀⟫_ℝ‖ ^ 2 = 1 := by
        rw [real_inner_self_eq_norm_sq, hX_unit x₀ hx₀X, one_pow, norm_one, one_pow]
      have hconst : ∀ y ∈ Y, ‖⟪x₀, y⟫_ℝ‖ ^ 2 = c := fun y hyY ↦ by
        rw [norm_inner_symm]
        exact hc_eq y hyY
      rw [hx₀x₀, Finset.sum_congr rfl hconst, Finset.sum_const, hY_card, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one] at hsum_X
      exact hsum_X
    have hc_eq_α_sq : c = α ^ 2 := by
      have h1 : 1 + (n : ℝ) * α ^ 2 + c = ((n : ℝ) + 2) / (n : ℝ) := by dsimp [c]; ring
      have hmul : (n : ℝ) * c = (n : ℝ) * α ^ 2 := by linarith
      exact mul_left_cancel₀ hn_pos_r.ne' hmul
    have hyx₀_eq_α : ∀ y ∈ Y, ‖⟪y, x₀⟫_ℝ‖ = α := fun y hyY ↦ by
      have hsq : ‖⟪y, x₀⟫_ℝ‖ ^ 2 = α ^ 2 := (hc_eq y hyY).trans hc_eq_α_sq
      exact (sq_eq_sq₀ (norm_nonneg _) hα_nn).mp hsq
    have hequi : IsEquiangular ℝ (Subtype.val : X → E) := by
      refine isEquiangular_iff.mpr ⟨hXt.isUnitNorm, α, hα_nn, fun i j hij ↦ ?_⟩
      have hij_val : (i : E) ≠ (j : E) := fun h ↦ hij (Subtype.ext h)
      have hi : (i : E) ∈ insert x₀ Y := hX_eq.symm ▸ i.2
      have hj : (j : E) ∈ insert x₀ Y := hX_eq.symm ▸ j.2
      rcases Finset.mem_insert.mp hi with hi0 | hiY <;>
        rcases Finset.mem_insert.mp hj with hj0 | hjY
      · exact False.elim (hij_val (hi0.trans hj0.symm))
      · rw [hi0, norm_inner_symm]
        exact hyx₀_eq_α j.1 hjY
      · rw [hj0]
        exact hyx₀_eq_α i.1 hiY
      · exact hY_pair i.1 hiY j.1 hjY hij_val
    exact hnot_etf (isETF_iff.mpr ⟨hXt, hequi⟩)
  · have hnorth : ¬ Orthonormal ℝ (Subtype.val : X → E) :=
      not_orthonormal_of_card_eq_finrank_add_two hcard
    have hspan_top := (span_alphaNeighbors_frameCore_eq_top hXg hnorth).2
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
    have hx_core : x ∈ frameCore X := hcore.symm ▸ hx
    have hspan_x : Submodule.span ℝ (alphaNeighbors X α x : Set E) = ⊤ := by
      simpa only [hcore] using hspan_top x hx_core
    have hnb_card : n ≤ (alphaNeighbors X α x).card := by
      calc n = finrank ℝ (⊤ : Submodule ℝ E) := (finrank_top ℝ E).symm
        _ = finrank ℝ (Submodule.span ℝ (alphaNeighbors X α x : Set E)) := by rw [hspan_x]
        _ ≤ (alphaNeighbors X α x).card := finrank_span_finset_le_card _
    have hcoh_lt : α < 1 := setCoherence_lt_one_of_isGrassmannian hd2 hXg
    have hnb_sub : alphaNeighbors X α x ⊆ X.erase x :=
      Finset.subset_erase.mpr ⟨alphaNeighbors_subset,
        not_mem_alphaNeighbors_self_of_lt_one (hX_unit x hx) hcoh_lt⟩
    have hsum_raw := hXt.sum_norm_inner_sq_eq_card_div_finrank hd_pos ⟨x, hx⟩
    rw [Fintype.card_coe, hcard] at hsum_raw
    have hsum_X : ∑ y ∈ X, ‖⟪x, y⟫_ℝ‖ ^ 2 = ((n : ℝ) + 2) / (n : ℝ) := by
      rw [← Finset.sum_coe_sort X (fun y ↦ ‖⟪x, y⟫_ℝ‖ ^ 2)]
      exact_mod_cast hsum_raw
    have hsum_er : ∑ y ∈ X.erase x, ‖⟪x, y⟫_ℝ‖ ^ 2 = 2 / (n : ℝ) := by
      rw [← Finset.add_sum_erase X (fun y ↦ ‖⟪x, y⟫_ℝ‖ ^ 2) hx] at hsum_X
      have hxx : ‖⟪x, x⟫_ℝ‖ ^ 2 = 1 := by
        rw [real_inner_self_eq_norm_sq, hX_unit x hx, one_pow, norm_one, one_pow]
      have hdiv : ((n : ℝ) + 2) / (n : ℝ) = 1 + 2 / (n : ℝ) := by
        field_simp [hn_pos_r.ne']
      linarith
    have hnb_sum : (alphaNeighbors X α x).card * α ^ 2 =
        ∑ y ∈ alphaNeighbors X α x, ‖⟪x, y⟫_ℝ‖ ^ 2 := by
      have hconst : ∀ y ∈ alphaNeighbors X α x, ‖⟪x, y⟫_ℝ‖ ^ 2 = α ^ 2 := fun y hy ↦ by
        rw [(mem_alphaNeighbors_iff.mp hy).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hnb_le : (n : ℝ) * α ^ 2 ≤ 2 / (n : ℝ) := by
      have h1 : (n : ℝ) * α ^ 2 ≤ ((alphaNeighbors X α x).card : ℝ) * α ^ 2 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnb_card) (sq_nonneg α)
      have h2 : ∑ y ∈ alphaNeighbors X α x, ‖⟪x, y⟫_ℝ‖ ^ 2 ≤ ∑ y ∈ X.erase x, ‖⟪x, y⟫_ℝ‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hnb_sub fun _ _ _ ↦ sq_nonneg _
      linarith
    have hα_eq : α = (2 : ℝ) / (n : ℝ) * Real.cos (Real.pi / ((n : ℝ) + 2)) := by
      have hα_gr : α = grassmannianAngle ℝ (n + 2) n := by
        rw [show α = setCoherence X from rfl, setCoherence_eq_grassmannianAngle hd_pos hXg, hcard]
      have hle_mu : α ≤ oneGrassmannianCoherence ℝ (n + 2) n :=
        hα_gr.trans_le (grassmannianAngle_le_oneGrassmannianCoherence ℝ hd_pos (by omega))
      have hmu_le : oneGrassmannianCoherence ℝ (n + 2) n ≤ α := by
        have h := oneGrassmannianCoherence_le_coherence hXt
        rwa [Fintype.card_coe, hcard, ← setCoherence_def] at h
      exact (le_antisymm hle_mu hmu_le).trans (oneGrassmannianCoherence_real_add_two hd2)
    have hlt := two_div_lt_finrank_mul_sq_oneGrassmannian hd
    rw [← hα_eq] at hlt
    linarith

/-- **Nonexistence of tight `(n + 2, n)` Grassmannian frames for `n > 2` (set form, explicit
tight bound).** -/
theorem not_isTight_of_isGrassmannian_finrank_add_two_set {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hd : 2 < finrank ℝ E) {X : Finset E}
    (hXg : IsGrassmannian ℝ (Subtype.val : X → E)) (hcard : X.card = finrank ℝ E + 2) (A : ℝ) :
    ¬ IsTight ℝ A (Subtype.val : X → E) := fun hA ↦
  not_isUnitNormTight_of_isGrassmannian_finrank_add_two_set hd hXg hcard
    (isUnitNormTight_iff.mpr ⟨⟨A, hA⟩, hXg.isUnitNormFrame.isUnitNorm⟩)

/-- **Nonexistence of tight `(n + 2, n)` Grassmannian frames for `n > 2` (indexed-family form).**
If `2 < finrank ℝ E` and `Φ : ι → E` is a Grassmannian frame with
`Fintype.card ι = finrank ℝ E + 2`, then `Φ` cannot be a unit-norm tight frame. -/
theorem not_isUnitNormTight_of_isGrassmannian_finrank_add_two {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    (hd : 2 < finrank ℝ E) {Φ : ι → E} (hΦ : IsGrassmannian ℝ Φ)
    (hcard : Fintype.card ι = finrank ℝ E + 2) :
    ¬ IsUnitNormTight ℝ Φ := by
  classical
  intro hΦt
  have hd2 : 2 ≤ finrank ℝ E := by omega
  have hinj : Function.Injective Φ := hΦ.injective hd2
  let X : Finset E := Finset.univ.image Φ
  let e : ι ≃ X :=
    { toFun := fun i ↦ ⟨Φ i, Finset.mem_image_of_mem Φ (Finset.mem_univ i)⟩
      invFun := fun x ↦ Classical.choose (Finset.mem_image.mp x.2)
      left_inv := fun i ↦ hinj (Classical.choose_spec
        (Finset.mem_image.mp (Finset.mem_image_of_mem Φ (Finset.mem_univ i)))).2
      right_inv := fun x ↦ Subtype.ext (Classical.choose_spec (Finset.mem_image.mp x.2)).2 }
  have hcomp : (Subtype.val : X → E) ∘ e = Φ := funext fun _ ↦ rfl
  have hXg : IsGrassmannian ℝ (Subtype.val : X → E) :=
    (isGrassmannian_comp_equiv_iff e (Subtype.val : X → E)).mp (hcomp.symm ▸ hΦ)
  have hXt : IsUnitNormTight ℝ (Subtype.val : X → E) :=
    (isUnitNormTight_comp_equiv_iff e (Subtype.val : X → E)).mp (hcomp.symm ▸ hΦt)
  have hX_card : X.card = finrank ℝ E + 2 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard]
  exact not_isUnitNormTight_of_isGrassmannian_finrank_add_two_set hd hXg hX_card hXt

/-- **Nonexistence of tight `(n + 2, n)` Grassmannian frames for `n > 2` (indexed-family form,
explicit tight bound).** -/
theorem not_isTight_of_isGrassmannian_finrank_add_two {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    (hd : 2 < finrank ℝ E) {Φ : ι → E} (hΦ : IsGrassmannian ℝ Φ)
    (hcard : Fintype.card ι = finrank ℝ E + 2) (A : ℝ) :
    ¬ IsTight ℝ A Φ := fun hA ↦
  not_isUnitNormTight_of_isGrassmannian_finrank_add_two hd hΦ hcard
    (isUnitNormTight_iff.mpr ⟨⟨A, hA⟩, hΦ.isUnitNormFrame.isUnitNorm⟩)

end CodimTwoNotTight

/-! ### Tight `(4, 2)` Grassmannian Remark (`mubUnionFrame`) -/

section TightFourTwoRemark

/-- **Sharpness at `n = 2`.** The union `mubUnionFrame` of two mutually unbiased bases for
`EuclideanSpace ℝ (Fin 2)` is a `2`-tight Grassmannian frame of `4` vectors in `ℝ^2`. -/
theorem isTight_and_isGrassmannian_mubUnionFrame :
    IsTight ℝ 2 mubUnionFrame ∧ IsUnitNormTight ℝ mubUnionFrame ∧
      IsGrassmannian ℝ mubUnionFrame := by
  refine ⟨isTight_mubUnionFrame, isUnitNormTight_mubUnionFrame, ?_⟩
  refine (isGrassmannian_iff_coherence_eq_grassmannianAngle
    (by simp) (by simp) mubUnionFrame).mpr ⟨isUnitNormTight_mubUnionFrame.isUnitNormFrame, ?_⟩
  rw [Fintype.card_fin, finrank_euclideanSpace_fin, coherence_mubUnionFrame,
    grassmannianAngle_real_two (by decide)]
  push_cast
  rw [Real.cos_pi_div_four]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hs2_ne]
  linarith [hs2]

end TightFourTwoRemark

end Papers.arxiv_2202_07062
