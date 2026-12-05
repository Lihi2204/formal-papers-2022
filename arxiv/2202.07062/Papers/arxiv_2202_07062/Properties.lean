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

public import Papers.arxiv_2202_07062.CoreTheory
public import Papers.arxiv_2202_07062.StaircaseSixFour

/-!
# Structural and Angle-Comparison Properties of Grassmannian Frames

Formalization of the first half of Section 4 (`Some other properties of Grassmannian frames`) of
Casazza, Campbell, and Tran, *The core of a Grassmannian frame*
(`main.tex`, `arXiv:2202.07062v1`, lines 297–374): neighbor
characterization of equiangular tight frames, neighbor-count bounds for tight non-ETF Grassmannian
frames (including odd-cardinality sharpening), single-vector removal spanning with two-vector
removal counterexamples, and strict monotonicity of Grassmannian angles.

## Main declarations

* ETF neighbor characterization (`Papers.arxiv_2202_07062`):
  `exists_alphaNeighbors_eq_erase_iff_isETF`, `exists_alphaNeighbors_eq_erase_iff_isETF_of_two_le`.
* Tight non-ETF Grassmannian neighbor bounds (`Papers.arxiv_2202_07062`):
  `card_alphaNeighbors_le_card_sub_two_of_not_isETF`,
  `exists_card_alphaNeighbors_le_card_sub_three_of_odd`.
* Single-vector removal spanning and sharpness (`Papers.arxiv_2202_07062`):
  `span_erase_eq_top_of_isGrassmannian_set`, `span_ne_eq_top_of_isGrassmannian`,
  `span_drop_two_mercedesBenzFrame_ne_top`, `exists_isGrassmannian_span_drop_two_ne_top_finFour`.
* Grassmannian angle comparison (`Papers.arxiv_2202_07062`):
  `grassmannianAngle_le_grassmannianAngle_succ`, `grassmannianAngle_succ_succ_lt`,
  `grassmannianAngle_succ_lt`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.07062v1`, Section 4,
lines 297–374):
*  (lines 300–310): `exists_alphaNeighbors_eq_erase_iff_isETF`,
  `exists_alphaNeighbors_eq_erase_iff_isETF_of_two_le`.
*  (lines 312–321):
  `card_alphaNeighbors_le_card_sub_two_of_not_isETF`,
  `exists_card_alphaNeighbors_le_card_sub_three_of_odd`.
*  and Remark/Example (lines 327–345):
  `span_erase_eq_top_of_isGrassmannian_set`, `span_ne_eq_top_of_isGrassmannian`,
  `span_drop_two_mercedesBenzFrame_ne_top`, `exists_isGrassmannian_span_drop_two_ne_top_finFour`.
* Grassmannian angle comparison Proposition and Remark (lines 356–373):
  `grassmannianAngle_le_grassmannianAngle_succ`, `grassmannianAngle_succ_succ_lt`,
  `grassmannianAngle_succ_lt`.

## Formalization Notes

* In `main.tex` (`arXiv:2202.07062v1`),  (lines
  300–310) omits the side condition excluding `1`-dimensional frames of at least `2` vectors
  (specifically `{u, -u}` in `ℝ^1`, which is an ETF with `setCoherence X = 1`, so
  `x ∈ alphaNeighbors X 1 x ≠ X.erase x`, witnessed separately in `ErrataWitnesses.lean`). We
  include the sharp hypothesis `X.card = 1 ∨ 2 ≤ finrank ℝ E`.
-/

@[expose] public section
noncomputable section

open Module (finrank)
open scoped InnerProductSpace

namespace Papers.arxiv_2202_07062

open FiniteFrame PaperLib.FiniteFrame

/-! ### ETF Neighbor Characterization (`lem2`) -/

section NeighborETF

/-- A finite unit-norm tight frame `X` with `X.card = 1` or `2 ≤ finrank ℝ E` is an equiangular
tight frame if and only if some `x ∈ X` has all remaining elements of `X` as
`(setCoherence X)`-neighbors. -/
theorem exists_alphaNeighbors_eq_erase_iff_isETF {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E] {X : Finset E}
    (hX : IsUnitNormTight ℝ (Subtype.val : X → E))
    (hdim : X.card = 1 ∨ 2 ≤ finrank ℝ E) :
    (∃ x ∈ X, alphaNeighbors X (setCoherence X) x = X.erase x) ↔
      IsETF ℝ (Subtype.val : X → E) := by
  rcases hdim with hcard1 | hd2
  · have hcoh0 : setCoherence X = 0 := setCoherence_eq_zero_of_card_le_one (by omega)
    rcases Finset.card_eq_one.mp hcard1 with ⟨x, rfl⟩
    have hnb : alphaNeighbors ({x} : Finset E) (setCoherence ({x} : Finset E)) x =
        ({x} : Finset E).erase x := by
      rw [hcoh0, Finset.erase_singleton, Finset.eq_empty_iff_forall_notMem]
      intro y hy
      obtain ⟨hy_mem, hy_ip⟩ := mem_alphaNeighbors_iff.mp hy
      obtain rfl := Finset.mem_singleton.mp hy_mem
      have hnorm : ‖y‖ = 1 := hX.isUnitNorm.norm_eq ⟨y, Finset.mem_singleton_self y⟩
      rw [real_inner_self_eq_norm_sq, hnorm, one_pow, norm_one] at hy_ip
      exact one_ne_zero hy_ip
    have hsub : Subsingleton ({x} : Finset E) :=
      Fintype.card_le_one_iff_subsingleton.mp (by simp)
    have hetf : IsETF ℝ (Subtype.val : ({x} : Finset E) → E) :=
      isETF_iff.mpr ⟨hX, isEquiangular_iff.mpr
        ⟨hX.isUnitNorm, 0, le_rfl, fun i j hij ↦ False.elim (hij (Subsingleton.elim i j))⟩⟩
    exact ⟨fun _ ↦ hetf, fun _ ↦ ⟨x, Finset.mem_singleton_self x, hnb⟩⟩
  · have hd : 0 < finrank ℝ E := by omega
    have hcard_le : 2 ≤ X.card := by rw [← Fintype.card_coe]; exact hd2.trans hX.finrank_le_card
    constructor
    · rintro ⟨x, hx, heq⟩
      have hsum := hX.sum_norm_inner_sq_eq_card_div_finrank hd ⟨x, hx⟩
      rw [Fintype.card_coe] at hsum
      have hsum_set : ∑ y ∈ X, ‖⟪x, y⟫_ℝ‖ ^ 2 = (X.card : ℝ) / (finrank ℝ E : ℝ) := by
        rw [← Finset.sum_coe_sort X (fun y ↦ ‖⟪x, y⟫_ℝ‖ ^ 2)]; exact hsum
      rw [← Finset.add_sum_erase X (fun y ↦ ‖⟪x, y⟫_ℝ‖ ^ 2) hx] at hsum_set
      have hxx : ‖⟪x, x⟫_ℝ‖ ^ 2 = 1 := by
        rw [real_inner_self_eq_norm_sq, hX.isUnitNorm.norm_eq ⟨x, hx⟩, one_pow, norm_one, one_pow]
      have herase_sum : ∑ y ∈ X.erase x, ‖⟪x, y⟫_ℝ‖ ^ 2 =
          ((X.card : ℝ) - 1) * setCoherence X ^ 2 := by
        have hconst : ∀ y ∈ X.erase x, ‖⟪x, y⟫_ℝ‖ ^ 2 = setCoherence X ^ 2 := fun y hy ↦ by
          rw [← heq] at hy; rw [(mem_alphaNeighbors_iff.mp hy).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem hx,
          nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ X.card), Nat.cast_one]
      rw [hxx, herase_sum] at hsum_set
      have hd_pos : (0 : ℝ) < (finrank ℝ E : ℝ) := Nat.cast_pos.mpr hd
      have hm1_pos : (0 : ℝ) < (X.card : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hcard_le
        linarith
      have hmul : (finrank ℝ E : ℝ) * (1 + ((X.card : ℝ) - 1) * setCoherence X ^ 2) =
          (X.card : ℝ) := by rw [hsum_set]; field_simp [hd_pos.ne']
      have hsq : setCoherence X ^ 2 =
          ((X.card : ℝ) - (finrank ℝ E : ℝ)) / ((finrank ℝ E : ℝ) * ((X.card : ℝ) - 1)) := by
        rw [eq_div_iff (mul_pos hd_pos hm1_pos).ne']; linarith
      have hwelch : coherence ℝ (Subtype.val : X → E) =
          welchBound (Fintype.card X) (finrank ℝ E) := by
        rw [← setCoherence_def, Fintype.card_coe, welchBound_eq_sqrt hd hcard_le, ← hsq,
          Real.sqrt_sq (setCoherence_nonneg X)]
      exact (coherence_eq_welchBound_iff_isETF hX.isUnitNormFrame).mp hwelch
    · intro hETF
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
      have hcoh_lt : setCoherence X < 1 :=
        setCoherence_lt_one_of_isGrassmannian hd2 hETF.isGrassmannian
      refine ⟨x, hx, ?_⟩
      ext y
      rw [mem_alphaNeighbors_iff, Finset.mem_erase]
      constructor
      · rintro ⟨hyX, heq⟩
        refine ⟨fun hyx ↦ ?_, hyX⟩
        subst hyx
        rw [real_inner_self_eq_norm_sq, hX.isUnitNorm.norm_eq ⟨y, hx⟩, one_pow, norm_one] at heq
        linarith
      · rintro ⟨hyx, hyX⟩
        refine ⟨hyX, ?_⟩
        rw [setCoherence_def]
        exact hETF.isEquiangular.forall_norm_inner_eq_coherence
          (i := ⟨x, hx⟩) (j := ⟨y, hyX⟩) (fun h ↦ hyx (congrArg Subtype.val h).symm)

/-- Specialization of `exists_alphaNeighbors_eq_erase_iff_isETF` for `2 ≤ finrank ℝ E`. -/
theorem exists_alphaNeighbors_eq_erase_iff_isETF_of_two_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E] {X : Finset E}
    (hX : IsUnitNormTight ℝ (Subtype.val : X → E)) (hd : 2 ≤ finrank ℝ E) :
    (∃ x ∈ X, alphaNeighbors X (setCoherence X) x = X.erase x) ↔
      IsETF ℝ (Subtype.val : X → E) :=
  exists_alphaNeighbors_eq_erase_iff_isETF hX (Or.inr hd)

end NeighborETF

/-! ### Tight Non-ETF Grassmannian Neighbor Bounds (`Prop_tight Grass`) -/

section TightNonETF

private lemma two_le_finrank_of_isUnitNormTight_not_isETF {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Finset E}
    (hXt : IsUnitNormTight ℝ (Subtype.val : X → E))
    (hnot : ¬ IsETF ℝ (Subtype.val : X → E)) :
    2 ≤ finrank ℝ E := by
  by_contra hlt
  have hle : finrank ℝ E ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with hd0 | hd1
  · have hsubE : Subsingleton E := Module.finrank_zero_iff.mp hd0
    have hemp : IsEmpty X := ⟨fun x ↦ hXt.isUnitNorm.ne_zero x (Subsingleton.elim x.1 0)⟩
    exact hnot (isETF_iff.mpr ⟨hXt, isEquiangular_iff.mpr
      ⟨hXt.isUnitNorm, 0, le_rfl, fun i ↦ hemp.elim i⟩⟩)
  · let b := (stdOrthonormalBasis ℝ E).reindex (finCongr hd1)
    let u : E := b 0
    have hu_norm : ‖u‖ = 1 := b.orthonormal.norm_eq_one 0
    have hcoeff : ∀ v : E, v = ⟪u, v⟫_ℝ • u := fun v ↦ by
      have hsum := b.sum_repr' v
      rw [Fin.sum_univ_one] at hsum
      simpa only [u, b.repr_apply_apply] using hsum.symm
    have heq : IsEquiangular ℝ (Subtype.val : X → E) := by
      refine isEquiangular_iff.mpr ⟨hXt.isUnitNorm, 1, zero_le_one, fun i j _ ↦ ?_⟩
      have hnorm1 : ∀ k : X, ‖⟪u, k.1⟫_ℝ‖ = 1 := fun k ↦ by
        have hk := congrArg norm (hcoeff k.1)
        rw [hXt.isUnitNorm.norm_eq k, norm_smul, hu_norm, mul_one] at hk
        exact hk.symm
      have hip : ⟪i.1, j.1⟫_ℝ = ⟪u, i.1⟫_ℝ * ⟪u, j.1⟫_ℝ := by
        conv_lhs => rw [hcoeff i.1, hcoeff j.1]
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
          hu_norm, one_pow, mul_one]
      rw [hip, norm_mul, hnorm1 i, hnorm1 j, one_mul]
    exact hnot (isETF_iff.mpr ⟨hXt, heq⟩)

private lemma even_card_of_involutive {α : Type*} (f : α → α)
    (hf_inv : Function.Involutive f) :
    ∀ n : ℕ, ∀ S : Finset α, S.card = n → (∀ a ∈ S, f a ∈ S ∧ f a ≠ a) → Even S.card := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · obtain ⟨hfa_mem, hfa_ne⟩ := hS a ha
      let S' : Finset α := (S.erase a).erase (f a)
      have hfa_er : f a ∈ S.erase a := Finset.mem_erase.mpr ⟨hfa_ne, hfa_mem⟩
      have hcard' : S'.card + 2 = S.card := by
        rw [Finset.card_erase_of_mem hfa_er, Finset.card_erase_of_mem ha]
        have h2 : 2 ≤ S.card := by
          have hsub : ({a, f a} : Finset α) ⊆ S := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact ha
            · rwa [Finset.mem_singleton.mp hx']
          simpa [Finset.card_pair hfa_ne.symm] using Finset.card_le_card hsub
        omega
      have hS' : ∀ b ∈ S', f b ∈ S' ∧ f b ≠ b := fun b hb ↦ by
        obtain ⟨hb_ne_fa, hb_er⟩ := Finset.mem_erase.mp hb
        obtain ⟨hb_ne_a, hb_S⟩ := Finset.mem_erase.mp hb_er
        obtain ⟨hfb_S, hfb_ne⟩ := hS b hb_S
        refine ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hfb_S⟩⟩, hfb_ne⟩
        · intro h; exact hb_ne_a (hf_inv.injective h)
        · intro h; exact hb_ne_fa ((hf_inv b).symm.trans (congrArg f h))
      rw [← hcard']
      exact (ih S'.card (by omega) S' rfl hS').add (by decide)

/-- If a finite tight Grassmannian frame `X` is not an ETF, then every `x ∈ X` has at most
`X.card - 2` coherence neighbors in `X`. -/
theorem card_alphaNeighbors_le_card_sub_two_of_not_isETF {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Finset E}
    (hXt : IsUnitNormTight ℝ (Subtype.val : X → E))
    (hXg : IsGrassmannian ℝ (Subtype.val : X → E))
    (hnot : ¬ IsETF ℝ (Subtype.val : X → E)) :
    ∀ x ∈ X, (alphaNeighbors X (setCoherence X) x).card ≤ X.card - 2 := by
  classical
  have hd2 : 2 ≤ finrank ℝ E := two_le_finrank_of_isUnitNormTight_not_isETF hXt hnot
  have hcoh_lt : setCoherence X < 1 := setCoherence_lt_one_of_isGrassmannian hd2 hXg
  have hcard2 : 2 ≤ X.card := by rw [← Fintype.card_coe]; exact hd2.trans hXt.finrank_le_card
  intro x hx
  have hsub : alphaNeighbors X (setCoherence X) x ⊆ X.erase x :=
    Finset.subset_erase.mpr ⟨alphaNeighbors_subset,
      not_mem_alphaNeighbors_self_of_lt_one (hXt.isUnitNorm.norm_eq ⟨x, hx⟩) hcoh_lt⟩
  have hle_er := Finset.card_le_card hsub
  have hne_er : (alphaNeighbors X (setCoherence X) x).card ≠ (X.erase x).card := fun heq ↦
    hnot ((exists_alphaNeighbors_eq_erase_iff_isETF_of_two_le hXt hd2).mp
      ⟨x, hx, Finset.eq_of_subset_of_card_le hsub (le_of_eq heq.symm)⟩)
  rw [Finset.card_erase_of_mem hx] at hle_er hne_er
  omega

/-- If a finite tight Grassmannian frame `X` of odd cardinality is not an ETF, then some `x ∈ X`
has at most `X.card - 3` coherence neighbors in `X`. -/
theorem exists_card_alphaNeighbors_le_card_sub_three_of_odd {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {X : Finset E}
    (hXt : IsUnitNormTight ℝ (Subtype.val : X → E))
    (hXg : IsGrassmannian ℝ (Subtype.val : X → E))
    (hnot : ¬ IsETF ℝ (Subtype.val : X → E)) (hodd : Odd X.card) :
    ∃ x ∈ X, (alphaNeighbors X (setCoherence X) x).card ≤ X.card - 3 := by
  classical
  have hd2 : 2 ≤ finrank ℝ E := two_le_finrank_of_isUnitNormTight_not_isETF hXt hnot
  have hcoh_lt : setCoherence X < 1 := setCoherence_lt_one_of_isGrassmannian hd2 hXg
  have hcard2 : 2 ≤ X.card := by rw [← Fintype.card_coe]; exact hd2.trans hXt.finrank_le_card
  have hcard3 : 3 ≤ X.card := by rcases hodd with ⟨k, hk⟩; omega
  have hle2 := card_alphaNeighbors_le_card_sub_two_of_not_isETF hXt hXg hnot
  by_contra hno
  push Not at hno
  have heq2 : ∀ x ∈ X, (alphaNeighbors X (setCoherence X) x).card = X.card - 2 := fun x hx ↦
    le_antisymm (hle2 x hx) (by have := hno x hx; omega)
  let S : Finset (E × E) := X.offDiag.filter fun p ↦ ‖⟪p.1, p.2⟫_ℝ‖ < setCoherence X
  have hS_fst : ∀ p ∈ S, p.1 ∈ X := fun p hp ↦ (Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1).1
  have hfib : ∀ x ∈ X, (S.filter fun p ↦ p.1 = x).card = 1 := fun x hx ↦ by
    let F : Finset E := X.erase x \ alphaNeighbors X (setCoherence X) x
    have hsub_er : alphaNeighbors X (setCoherence X) x ⊆ X.erase x :=
      Finset.subset_erase.mpr ⟨alphaNeighbors_subset,
        not_mem_alphaNeighbors_self_of_lt_one (hXt.isUnitNorm.norm_eq ⟨x, hx⟩) hcoh_lt⟩
    have hF_card : F.card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub_er, Finset.card_erase_of_mem hx, heq2 x hx]; omega
    have hbij : (S.filter fun p ↦ p.1 = x).card = F.card := by
      refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hpS, hp1⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp_off, hp_lt⟩ := Finset.mem_filter.mp hpS
        obtain ⟨_, hp2X, hp12⟩ := Finset.mem_offDiag.mp hp_off
        rw [hp1] at hp12 hp_lt
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hp12.symm, hp2X⟩, fun hmem ↦
          hp_lt.ne (mem_alphaNeighbors_iff.mp hmem).2⟩
      · intro p hp q hq hpq
        exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) hpq
      · intro y hy
        obtain ⟨hy_er, hy_nb⟩ := Finset.mem_sdiff.mp hy
        obtain ⟨hyx, hyX⟩ := Finset.mem_erase.mp hy_er
        refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_offDiag.mpr ⟨hx, hyX, hyx.symm⟩, ?_⟩, rfl⟩, rfl⟩
        exact lt_of_le_of_ne (norm_inner_le_setCoherence hx hyX hyx.symm)
          fun heq ↦ hy_nb (mem_alphaNeighbors_iff.mpr ⟨hyX, heq⟩)
    exact hbij.trans hF_card
  have hS_card : S.card = X.card := by
    rw [Finset.card_eq_sum_card_fiberwise hS_fst]
    calc ∑ x ∈ X, (S.filter fun p ↦ p.1 = x).card = ∑ _ ∈ X, 1 := Finset.sum_congr rfl hfib
      _ = X.card := by simp
  have hS_even : Even S.card := by
    refine even_card_of_involutive Prod.swap (fun ⟨_, _⟩ ↦ rfl) S.card S rfl fun p hp ↦ ?_
    obtain ⟨hp_off, hp_lt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2, hp12⟩ := Finset.mem_offDiag.mp hp_off
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hp2, hp1, hp12.symm⟩, ?_⟩,
      fun hswap ↦ hp12 (congrArg Prod.fst hswap).symm⟩
    rwa [Prod.fst_swap, Prod.snd_swap, norm_inner_symm]
  rw [hS_card] at hS_even
  exact (Nat.not_odd_iff_even.mpr hS_even) hodd

end TightNonETF

/-! ### Single-Vector Removal Spanning (`thm-span`) and Two-Vector Removal Witnesses -/

section RemovalSpanning

/-- If `X : Finset E` is a Grassmannian frame with `finrank ℝ E < X.card`, then removing any
single vector `j ∈ X` leaves a spanning set for `E`. -/
theorem span_erase_eq_top_of_isGrassmannian_set {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E] {X : Finset E}
    (hX : IsGrassmannian ℝ (Subtype.val : X → E)) (hcard : finrank ℝ E < X.card)
    {j : E} (hj : j ∈ X) :
    Submodule.span ℝ (X.erase j : Set E) = ⊤ := by
  have hd0 : 0 < finrank ℝ E := by
    by_contra hle
    have hsub : Subsingleton E := (Module.finrank_zero_iff (R := ℝ) (M := E)).mp (by omega)
    have hnorm : ‖j‖ = 1 := hX.isUnitNormFrame.isUnitNorm.norm_eq ⟨j, hj⟩
    rw [Subsingleton.elim j 0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  by_cases hd2 : 2 ≤ finrank ℝ E
  · by_contra hne
    set S : Submodule ℝ E := Submodule.span ℝ (X.erase j : Set E)
    have hcomp : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    obtain ⟨z₀, hz₀_mem, hz₀_ne⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (mt Submodule.orthogonal_eq_bot_iff.mp hne)
    have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀_ne
    let z : E := ‖z₀‖⁻¹ • z₀
    have hz_norm : ‖z‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz₀_pos),
        inv_mul_cancel₀ hz₀_pos.ne']
    have hz_orth : ∀ y ∈ X.erase j, ⟪z, y⟫_ℝ = 0 := fun y hy ↦ by
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm,
        (S.mem_orthogonal z₀).mp hz₀_mem y (Submodule.subset_span hy), mul_zero]
    have hz_not : z ∉ X.erase j := fun hz_mem ↦ by
      have h0 := hz_orth z hz_mem
      rw [real_inner_self_eq_norm_sq, hz_norm, one_pow] at h0
      exact one_ne_zero h0
    let X' : Finset E := insert z (X.erase j)
    have hX'_card : X'.card = X.card := by
      rw [Finset.card_insert_of_notMem hz_not, Finset.card_erase_of_mem hj]
      exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨j, hj⟩)
    have hX_unit : ∀ y ∈ X, ‖y‖ = 1 := fun y hy ↦ hX.isUnitNormFrame.isUnitNorm.norm_eq ⟨y, hy⟩
    have hX'_unit : ∀ y ∈ X', ‖y‖ = 1 := fun y hy ↦ by
      rcases Finset.mem_insert.mp hy with rfl | hy_er
      · exact hz_norm
      · exact hX_unit y (Finset.erase_subset j X hy_er)
    have hX'_coh_le : setCoherence X' ≤ setCoherence X := by
      refine (setCoherence_le_iff (setCoherence_nonneg X)).mpr fun a ha b hb hab ↦ ?_
      rcases Finset.mem_insert.mp ha with rfl | ha_er
      · rw [hz_orth b ((Finset.mem_insert.mp hb).resolve_left hab.symm), norm_zero]
        exact setCoherence_nonneg X
      · rcases Finset.mem_insert.mp hb with rfl | hb_er
        · rw [real_inner_comm, hz_orth a ha_er, norm_zero]
          exact setCoherence_nonneg X
        · exact norm_inner_le_setCoherence (Finset.erase_subset j X ha_er)
            (Finset.erase_subset j X hb_er) hab
    obtain ⟨hX'_grass, hX'_coh⟩ :=
      isGrassmannian_subtype_of_card_eq_of_setCoherence_le hX hX'_unit hX'_card hX'_coh_le
    have hcoh_pos : 0 < setCoherence X := by
      rw [setCoherence_eq_grassmannianAngle hd0 hX]
      exact (grassmannianAngle_pos_iff ℝ hd0 hcard.le).mpr hcard
    have hz_iso : z ∈ isolableVectors X' := by
      refine isolatedVectors_subset_isolableVectors hX'_unit
        (mem_isolatedVectors_iff.mpr ⟨Finset.mem_insert_self z _,
          isIsolated_iff.mpr fun y hy hyz ↦ ?_⟩)
      rw [hz_orth y ((Finset.mem_insert.mp hy).resolve_left hyz), norm_zero, hX'_coh]
      exact hcoh_pos
    obtain ⟨y, hy⟩ := frameCore_nonempty_of_isGrassmannian hX'_grass (by omega : 2 ≤ X'.card)
    have hcore_sub : frameCore X' ⊆ X.erase j := fun w hw ↦ by
      have hw1 := mem_frameCore_iff.mp hw 1
      rw [mem_coreIter_succ_iff, coreIter_zero] at hw1
      exact (Finset.mem_insert.mp hw1.1).resolve_left (fun heq ↦ hw1.2 (heq ▸ hz_iso))
    have hnorth' : ¬ Orthonormal ℝ (Subtype.val : X' → E) :=
      (setCoherence_pos_iff_not_orthonormal hX'_unit).mp (hX'_coh.symm ▸ hcoh_pos)
    have hspan_top := (span_alphaNeighbors_frameCore_eq_top hX'_grass hnorth').2 y hy
    exact hne (top_unique (hspan_top ▸ Submodule.span_mono
      fun w hw ↦ hcore_sub (alphaNeighbors_subset hw)))
  · have hd1 : finrank ℝ E = 1 := by omega
    have her_pos : 0 < (X.erase j).card := by rw [Finset.card_erase_of_mem hj]; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp her_pos
    have hu_norm : ‖u‖ = 1 := hX.isUnitNormFrame.isUnitNorm.norm_eq ⟨u, Finset.erase_subset j X hu⟩
    have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
    have hspan1 : Submodule.span ℝ {u} = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hu_ne, hd1])
    exact top_unique (hspan1.symm.trans_le (Submodule.span_mono (Set.singleton_subset_iff.mpr hu)))

/-- **Single-vector removal spanning for Grassmannian frames.** If `Φ : ι → E` is a
Grassmannian frame with `finrank ℝ E < Fintype.card ι`, then for any `j : ι` the remaining
vectors `{Φ i | i ≠ j}` span `E`. -/
theorem span_ne_eq_top_of_isGrassmannian {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] {Φ : ι → E}
    (hΦ : IsGrassmannian ℝ Φ) (hcard : finrank ℝ E < Fintype.card ι) (j : ι) :
    Submodule.span ℝ (Φ '' {i : ι | i ≠ j}) = ⊤ := by
  classical
  have hd0 : 0 < finrank ℝ E := by
    by_contra hle
    have hsub : Subsingleton E := (Module.finrank_zero_iff (R := ℝ) (M := E)).mp (by omega)
    have hnorm : ‖Φ j‖ = 1 := hΦ.isUnitNormFrame.isUnitNorm.norm_eq j
    rw [Subsingleton.elim (Φ j) 0, norm_zero] at hnorm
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
    have hX_card : X.card = Fintype.card ι := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    have hspan := span_erase_eq_top_of_isGrassmannian_set hX (hX_card.symm ▸ hcard)
      (Finset.mem_image_of_mem Φ (Finset.mem_univ j))
    have himg : (X.erase (Φ j) : Set E) = Φ '' {i : ι | i ≠ j} := by
      ext y
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and,
        Set.mem_image, Set.mem_ofPred_eq, X]
      exact ⟨fun ⟨hyj, i, hi⟩ ↦ ⟨i, fun hij ↦ hyj (hi ▸ congrArg Φ hij), hi⟩,
        fun ⟨i, hij, hi⟩ ↦ ⟨hi ▸ hinj.ne hij, i, hi⟩⟩
    rwa [← himg]
  · have hd1 : finrank ℝ E = 1 := by omega
    have hex : ∃ i : ι, i ≠ j := by
      by_contra hno
      push Not at hno
      have hsub : Subsingleton ι := ⟨fun a b ↦ (hno a).trans (hno b).symm⟩
      have hle1 : Fintype.card ι ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
      omega
    obtain ⟨i, hij⟩ := hex
    have hi_norm : ‖Φ i‖ = 1 := hΦ.isUnitNormFrame.isUnitNorm.norm_eq i
    have hi_ne : Φ i ≠ 0 := norm_ne_zero_iff.mp (by rw [hi_norm]; exact one_ne_zero)
    have hspan1 : Submodule.span ℝ {Φ i} = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hi_ne, hd1])
    exact top_unique (hspan1.symm.trans_le
      (Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨i, hij, rfl⟩)))

/-- Dropping two vectors from the `(3, 2)` Grassmannian ETF `mercedesBenzFrame` leaves a
one-dimensional subspace that does not span `EuclideanSpace ℝ (Fin 2)`. -/
theorem span_drop_two_mercedesBenzFrame_ne_top :
    Submodule.span ℝ (mercedesBenzFrame '' {i : Fin 3 | i ≠ 0 ∧ i ≠ 1}) ≠ ⊤ := by
  have hsub : mercedesBenzFrame '' {i : Fin 3 | i ≠ 0 ∧ i ≠ 1} ⊆ {mercedesBenzFrame 2} := by
    rintro _ ⟨i, ⟨hi0, hi1⟩, rfl⟩
    fin_cases i
    · exact False.elim (hi0 rfl)
    · exact False.elim (hi1 rfl)
    · exact Set.mem_singleton _
  intro htop
  have hle : finrank ℝ (Submodule.span ℝ (mercedesBenzFrame '' {i : Fin 3 | i ≠ 0 ∧ i ≠ 1})) ≤
      finrank ℝ (Submodule.span ℝ ({mercedesBenzFrame 2} : Set (EuclideanSpace ℝ (Fin 2)))) :=
    Submodule.finrank_mono (Submodule.span_mono hsub)
  rw [htop, finrank_top, finrank_euclideanSpace_fin,
    finrank_span_singleton (isUnitNormTight_mercedesBenzFrame.isUnitNorm.ne_zero 2)] at hle
  omega

/-- Sharpness witness in dimension `4`: `staircaseSixFourFrame` is a non-tight Grassmannian
frame for which dropping the first two vectors leaves a proper subspace. -/
theorem exists_isGrassmannian_span_drop_two_ne_top_finFour :
    ∃ Φ : Fin 6 → EuclideanSpace ℝ (Fin 4),
      IsGrassmannian ℝ Φ ∧ (∀ A : ℝ, ¬ IsTight ℝ A Φ) ∧
        ∃ j k : Fin 6, j ≠ k ∧ Submodule.span ℝ (Φ '' {i : Fin 6 | i ≠ j ∧ i ≠ k}) ≠ ⊤ :=
  ⟨staircaseSixFourFrame, isGrassmannian_staircaseSixFourFrame, not_isTight_staircaseSixFourFrame,
    0, 1, by decide, span_drop_first_two_staircaseSixFourFrame_ne_top⟩

end RemovalSpanning

/-! ### Grassmannian Angle Comparison -/

section AngleComparison

/-- Monotonicity of Grassmannian angles in the number of vectors: for `1 ≤ n ≤ m`,
`grassmannianAngle ℝ m n ≤ grassmannianAngle ℝ (m + 1) n`. -/
theorem grassmannianAngle_le_grassmannianAngle_succ {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    grassmannianAngle ℝ m n ≤ grassmannianAngle ℝ (m + 1) n := by
  obtain ⟨Φ, hΦ⟩ := exists_isGrassmannian_euclideanSpace ℝ hn (by omega : n ≤ m + 1)
  have hcoh := ((isGrassmannian_iff_coherence_eq_grassmannianAngle
    (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) (ι := Fin (m + 1))
    (by simpa using hn) (by simpa using (by omega : n ≤ m + 1)) Φ).mp hΦ).2
  simp only [Fintype.card_fin, finrank_euclideanSpace_fin] at hcoh
  let Ψ : Fin m → EuclideanSpace ℝ (Fin n) := Φ ∘ Fin.castSucc
  have hΨ_unit : IsUnitNorm Ψ :=
    isUnitNorm_iff.mpr fun i ↦ hΦ.isUnitNormFrame.isUnitNorm.norm_eq i.castSucc
  have hΨ_coh : coherence ℝ Ψ ≤ coherence ℝ Φ :=
    (coherence_le_iff (coherence_nonneg Φ)).mpr fun i j hij ↦
      norm_inner_le_coherence Φ (Fin.castSucc_injective m |>.ne hij)
  have hsInf : grassmannianAngle ℝ m n ≤ coherence ℝ Ψ := by
    rw [grassmannianAngle_eq_sInf_isUnitNorm ℝ hn hnm]
    exact csInf_le ⟨0, fun _ ⟨Θ, _, hΘ⟩ ↦ hΘ ▸ coherence_nonneg Θ⟩ ⟨Ψ, hΨ_unit, rfl⟩
  exact hsInf.trans (hΨ_coh.trans_eq hcoh)

/-- Strict decrease of Grassmannian angles when increasing both vector count and dimension: for
`2 ≤ n < m`, `grassmannianAngle ℝ (m + 1) (n + 1) < grassmannianAngle ℝ m n`. -/
theorem grassmannianAngle_succ_succ_lt {m n : ℕ} (hn : 2 ≤ n) (hnm : n < m) :
    grassmannianAngle ℝ (m + 1) (n + 1) < grassmannianAngle ℝ m n := by
  obtain ⟨Φ, hΦ⟩ := exists_isGrassmannian_euclideanSpace ℝ (by omega : 1 ≤ n) hnm.le
  have hcoh := ((isGrassmannian_iff_coherence_eq_grassmannianAngle
    (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) (ι := Fin m)
    (by simpa using (by omega : 1 ≤ n)) (by simpa using hnm.le) Φ).mp hΦ).2
  simp only [Fintype.card_fin, finrank_euclideanSpace_fin] at hcoh
  let embed : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun v ↦ WithLp.toLp 2 (Fin.snoc v 0)
  have hembed_inner : ∀ u v : EuclideanSpace ℝ (Fin n), ⟪embed u, embed v⟫_ℝ = ⟪u, v⟫_ℝ := by
    intro u v
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp only [embed, Fin.snoc_castSucc, Fin.snoc_last, RCLike.inner_apply, starRingEnd_apply,
      star_trivial, mul_zero, add_zero]
  have hembed_norm : ∀ u : EuclideanSpace ℝ (Fin n), ‖embed u‖ = ‖u‖ := fun u ↦ by
    have hsq : ‖embed u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hembed_inner, real_inner_self_eq_norm_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  let en : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (Fin.last n) (1 : ℝ)
  have hen_norm : ‖en‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (n + 1))).norm_eq_one (Fin.last n)
  have hembed_orth : ∀ u : EuclideanSpace ℝ (Fin n), ⟪embed u, en⟫_ℝ = 0 := fun u ↦ by
    rw [EuclideanSpace.inner_single_right]; simp [embed]
  let Φ' : Fin (m + 1) → EuclideanSpace ℝ (Fin (n + 1)) :=
    Fin.lastCases en (fun i ↦ embed (Φ i))
  have hΦ'_unit : IsUnitNorm Φ' := isUnitNorm_iff.mpr fun k ↦ by
    induction k using Fin.lastCases with
    | last => simpa [Φ'] using hen_norm
    | cast i =>
        simp only [Φ', Fin.lastCases_castSucc]
        rw [hembed_norm, hΦ.isUnitNormFrame.isUnitNorm.norm_eq i]
  have hΦ'_frame : IsFrame ℝ Φ' := by
    obtain ⟨A, B, hAB⟩ := hΦ.isUnitNormFrame.isFrame
    refine isFrame_iff.mpr ⟨min A 1, max B 1, hasBounds_iff.mpr
      ⟨lt_min hAB.pos_lower zero_lt_one,
        le_trans (min_le_right _ _) (le_max_right _ _), fun x ↦ ?_⟩⟩
    let x' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Fin.init x)
    have hx_norm : ‖x‖ ^ 2 = ‖x'‖ ^ 2 + x (Fin.last n) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      simp only [Real.norm_eq_abs, sq_abs]; rfl
    have hinner_cast : ∀ i : Fin m, ⟪embed (Φ i), x⟫_ℝ = ⟪Φ i, x'⟫_ℝ := fun i ↦ by
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
      simp only [embed, Fin.snoc_castSucc, Fin.snoc_last, RCLike.inner_apply, starRingEnd_apply,
        star_trivial, mul_zero, add_zero]; rfl
    have hinner_last : ⟪en, x⟫_ℝ = x (Fin.last n) := by
      rw [EuclideanSpace.inner_single_left]; simp
    have hsum : ∑ k : Fin (m + 1), ‖⟪Φ' k, x⟫_ℝ‖ ^ 2 =
        (∑ i : Fin m, ‖⟪Φ i, x'⟫_ℝ‖ ^ 2) + x (Fin.last n) ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      simp only [Φ', Fin.lastCases_castSucc, Fin.lastCases_last, hinner_last, Real.norm_eq_abs,
        sq_abs]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hinner_cast i]
    rw [hsum, hx_norm]
    have hlo := hAB.lower_bound x'
    have hhi := hAB.upper_bound x'
    constructor
    · nlinarith [min_le_left A 1, min_le_right A 1, sq_nonneg ‖x'‖, sq_nonneg (x (Fin.last n))]
    · nlinarith [le_max_left B 1, le_max_right B 1, sq_nonneg ‖x'‖, sq_nonneg (x (Fin.last n))]
  have hΦ'_coh : coherence ℝ Φ' = coherence ℝ Φ := by
    refine le_antisymm ?_ ?_
    · refine (coherence_le_iff (coherence_nonneg Φ)).mpr fun i j hij ↦ ?_
      induction i using Fin.lastCases with
      | last =>
          induction j using Fin.lastCases with
          | last => exact False.elim (hij rfl)
          | cast j' =>
              simp only [Φ', Fin.lastCases_last, Fin.lastCases_castSucc]
              rw [real_inner_comm, hembed_orth, norm_zero]; exact coherence_nonneg Φ
      | cast i' =>
          induction j using Fin.lastCases with
          | last =>
              simp only [Φ', Fin.lastCases_last, Fin.lastCases_castSucc]
              rw [hembed_orth, norm_zero]; exact coherence_nonneg Φ
          | cast j' =>
              simp only [Φ', Fin.lastCases_castSucc]; rw [hembed_inner]
              exact norm_inner_le_coherence Φ (fun h ↦ hij (congrArg Fin.castSucc h))
    · refine (coherence_le_iff (coherence_nonneg Φ')).mpr fun i j hij ↦ ?_
      simpa only [Φ', Fin.lastCases_castSucc, hembed_inner] using
        norm_inner_le_coherence (𝕜 := ℝ) Φ' (Fin.castSucc_injective m |>.ne hij)
  have hle : grassmannianAngle ℝ (m + 1) (n + 1) ≤ coherence ℝ Φ' := by
    simpa only [Fintype.card_fin, finrank_euclideanSpace_fin] using
      grassmannianAngle_le_coherence (isUnitNormFrame_iff.mpr ⟨hΦ'_frame, hΦ'_unit⟩)
  refine lt_of_le_of_ne (hle.trans_eq (hΦ'_coh.trans hcoh)) fun heq ↦ ?_
  have hΦ'_grass : IsGrassmannian ℝ Φ' :=
    (isGrassmannian_iff_coherence_eq_grassmannianAngle
      (by simp) (by simpa using (by omega : n + 1 ≤ m + 1)) Φ').mpr
      ⟨isUnitNormFrame_iff.mpr ⟨hΦ'_frame, hΦ'_unit⟩,
        by simpa only [Fintype.card_fin, finrank_euclideanSpace_fin] using
          (hΦ'_coh.trans hcoh).trans heq.symm⟩
  have hspan := span_ne_eq_top_of_isGrassmannian hΦ'_grass
    (by simpa only [finrank_euclideanSpace_fin, Fintype.card_fin] using
      (by omega : n + 1 < m + 1)) (Fin.last m)
  have hzero : ∀ v ∈ Submodule.span ℝ (Φ' '' {i : Fin (m + 1) | i ≠ Fin.last m}),
      v (Fin.last n) = 0 := by
    intro v hv
    refine Submodule.span_induction (p := fun w _ ↦ w (Fin.last n) = 0) ?_ rfl
      (fun a b _ _ ha hb ↦ by simp [ha, hb]) (fun c a _ ha ↦ by simp [ha]) hv
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi
    simp [Φ', embed]
  have hmem : en ∈ Submodule.span ℝ (Φ' '' {i : Fin (m + 1) | i ≠ Fin.last m}) := by
    rw [hspan]; trivial
  have hbad := hzero en hmem
  simp [en] at hbad

/-- Strict decrease of Grassmannian angles in the ambient dimension: for `2 ≤ n < m`,
`grassmannianAngle ℝ m (n + 1) < grassmannianAngle ℝ m n`. -/
theorem grassmannianAngle_succ_lt {m n : ℕ} (hn : 2 ≤ n) (hnm : n < m) :
    grassmannianAngle ℝ m (n + 1) < grassmannianAngle ℝ m n :=
  (grassmannianAngle_le_grassmannianAngle_succ (by omega) hnm).trans_lt
    (grassmannianAngle_succ_succ_lt hn hnm)

end AngleComparison

end Papers.arxiv_2202_07062
