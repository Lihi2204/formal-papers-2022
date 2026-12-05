module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanmin Guo, Ruihu Li, Yang Liu, Hao Song,
   "Duality of generalized twisted Reed-Solomon codes and Hermitian self-dual MDS or NMDS
   codes", arXiv:2202.11457 (v1), https://arxiv.org/abs/2202.11457. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_11457.Defs
public import PaperLib.InformationTheory.Coding.SingletonBound
public import PaperLib.InformationTheory.Coding.AlmostMDS
public import PaperLib.InformationTheory.Coding.ReedSolomon

import PaperLib.InformationTheory.Coding.ExtendedReedSolomon
import Mathlib.FieldTheory.Finite.Basic

/-!
# Duality and Hermitian Self-Duality of `(+)`-GTRS Codes

Formalizes Sections 3.2 and 3.3 (Lemmas 1–3, Remarks 1–2, repaired Corollary 3, and repaired
Theorem 4) of Guo, Li, Liu, and Song, *"Duality of generalized twisted Reed-Solomon codes and
Hermitian self-dual MDS or NMDS codes"* (`arXiv:2202.11457v1`), under standard Lean axioms:

1. **MDS, NMDS, and dichotomy for `(+)`-GTRS codes (Lemmas 1–2, Remark 1)**:
   * `isMDS_gtrsPlusCode_iff`: MDS characterization `∀ s, s.card = k → η * ∑ i ∈ s, α i ≠ -1`.
   * `isNMDS_gtrsPlusCode_iff`: NMDS characterization `∃ s, s.card = k ∧ η * ∑ i ∈ s, α i = -1`.
   * `isMDS_or_isNMDS_gtrsPlusCode` and `isMDS_xor_isNMDS_gtrsPlusCode`: every `(+)`-GTRS code
     with `1 ≤ k < Fintype.card ι` is either MDS or NMDS (exclusively).
2. **Nodal sum identities and Euclidean dual of `(+)`-GTRS codes (Lemma 3, Remark 2)**:
   * `sum_grsNodalUnit_mul_pow_card_pred` and `sum_grsNodalUnit_mul_pow_card`: evaluation sums of
     nodal weights against `α_i^(n - 1)` and `α_i^n`.
   * `euclideanDual_gtrsPlusCode`: when `1 + (∑ i, α i) * η ≠ 0` (equivalently
     `η ≠ -(∑ i, α i)⁻¹`), `(gtrsPlusCode α v k η).euclideanDual` equals
     `gtrsPlusCode α (grsDualMultiplier hα v) (n - k) (-η / (1 + (∑ i, α i) * η))`.
   * `euclideanDual_gtrsPlusCode_of_subgroup`: when `α` enumerates a multiplicative subgroup
     `H ≤ Fˣ`, `∑ i, α i = 0` and `(grsNodalUnit hα i : F) = α i / n`, so the dual specializes to
     `gtrsPlusCode α (grsDualMultiplier hα v) (n - k) (-η)`.
3. **Repaired unweighted dual and Hermitian self-duality criterion (Corollary 3, Theorem 4)**:
   * `euclideanDual_gtrsPlusCode_one` and `mem_euclideanDual_gtrsPlusCode_one`: full polynomial
     membership over `Polynomial.degreeLT F (Fintype.card ι - k)`, dropping the paper's
     `g_{n-k-1} ≠ 0` restriction.
   * `isHermitianSelfDual_gtrsPlusCode_iff`: repaired characterization quantifying over all
     `f ∈ Polynomial.degreeLT F k` and `g ∈ Polynomial.degreeLT F k` (dropping `g_{k-1} ≠ 0`).
-/

public section

namespace Papers.arxiv_2202_11457

noncomputable section

open Polynomial TauCeti

/-! ### MDS, NMDS, and dichotomy for `(+)`-GTRS codes -/

section MDSAndNMDS

private lemma euclideanDual_ne_bot_of_ne_top {F ι : Type*} [Field F] [Fintype ι]
    {C : LinearCode F ι} (htop : C ≠ ⊤) : C.euclideanDual ≠ ⊥ := by
  intro h
  apply htop
  simpa only [Submodule.euclideanDual_euclideanDual, Submodule.euclideanDual_bot_eq_top] using
    congrArg Submodule.euclideanDual h

private lemma card_sub_le_hammingMinDist_gtrsPlusCode {F ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k < Fintype.card ι) (η : Fˣ) :
    Fintype.card ι - k ≤ (gtrsPlusCode α v k η : Set (ι → F)).hammingMinDist := by
  classical
  have hne : gtrsPlusCode α v k η ≠ ⊥ := gtrsPlusCode_ne_bot hα v hk1 hk η
  have hne_add : (gtrsPlusCode α v k η).toAddSubgroup ≠ ⊥ :=
    fun h ↦ hne (Submodule.toAddSubgroup_injective h)
  have hlb :
      Fintype.card ι - k ≤
        ((gtrsPlusCode α v k η).toAddSubgroup : Set (ι → F)).hammingMinDist := by
    rw [Set.le_hammingMinDist_iff_hammingNorm hne_add]
    intro x hx hx0
    rw [Submodule.mem_toAddSubgroup, mem_gtrsPlusCode hk1] at hx
    obtain ⟨f, hf, hfx⟩ := hx
    let p : F[X] := f + C ((η : F) * f.coeff (k - 1)) * X ^ k
    have hp0 : p ≠ 0 := by
      intro hp
      apply hx0
      ext i
      rw [← hfx i]
      change (v i : F) * p.eval (α i) = 0
      rw [hp, Polynomial.eval_zero, mul_zero]
    have hp_deg : p.natDegree ≤ k :=
      (Polynomial.natDegree_add_le _ _).trans (max_le
        (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLT.mp hf).le)
        (Polynomial.natDegree_C_mul_X_pow_le _ _))
    let Z : Finset ι := Finset.univ.filter fun i ↦ x i = 0
    have hZ_img : Finset.image α Z ⊆ p.roots.toFinset := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def]
      exact (Units.mul_right_eq_zero (v i)).mp ((hfx i).trans hi)
    have hZ_le : Z.card ≤ k :=
      calc Z.card = (Finset.image α Z).card := (Finset.card_image_of_injective Z hα).symm
        _ ≤ p.roots.toFinset.card := Finset.card_le_card hZ_img
        _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
        _ ≤ p.natDegree := Polynomial.card_roots' p
        _ ≤ k := hp_deg
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ι)) (fun i ↦ x i = 0)
    rw [Finset.card_univ] at hpart
    change Z.card + hammingNorm x = Fintype.card ι at hpart
    omega
  simpa only [Submodule.coe_toAddSubgroup] using hlb

private lemma le_hammingMinDist_euclideanDual_gtrsPlusCode {F ι : Type*} [Field F]
    [DecidableEq F] [Fintype ι] {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Fintype.card ι) (η : Fˣ) :
    k ≤ ((gtrsPlusCode α v k η).euclideanDual : Set (ι → F)).hammingMinDist := by
  have htop : gtrsPlusCode α v k η ≠ ⊤ := gtrsPlusCode_ne_top hα v hk1 hk η
  have hdual_ne : (gtrsPlusCode α v k η).euclideanDual ≠ ⊥ := euclideanDual_ne_bot_of_ne_top htop
  have hdual_sub :
      (gtrsPlusCode α v k η).euclideanDual ≤ (grsCode α v (k - 1)).euclideanDual :=
    Submodule.euclideanDual_antitone (grsCode_pred_le_gtrsPlusCode α v hk1 η)
  have hdist : ((grsCode α v (k - 1)).euclideanDual : Set (ι → F)).hammingMinDist = k := by
    rw [euclideanDual_grsCode hα v (by omega),
      hammingMinDist_grsCode hα (grsDualMultiplier hα v) (by omega) (by omega)]
    omega
  calc k = ((grsCode α v (k - 1)).euclideanDual : Set (ι → F)).hammingMinDist := hdist.symm
    _ ≤ ((gtrsPlusCode α v k η).euclideanDual : Set (ι → F)).hammingMinDist :=
        Set.hammingMinDist_le_of_subcode hdual_ne hdual_sub

/-- MDS criterion for `(+)`-GTRS codes: for `1 ≤ k < Fintype.card ι` and injective `α`,
`gtrsPlusCode α v k η` is MDS if and only if `(η : F) * ∑ i ∈ s, α i ≠ -1` for every
`k`-element subset `s : Finset ι`. -/
theorem isMDS_gtrsPlusCode_iff {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k < Fintype.card ι) (η : Fˣ) :
    IsMDS (gtrsPlusCode α v k η) ↔
      ∀ s : Finset ι, s.card = k → (η : F) * ∑ i ∈ s, α i ≠ -1 := by
  classical
  have hne : gtrsPlusCode α v k η ≠ ⊥ := gtrsPlusCode_ne_bot hα v hk1 hk η
  have hdim : Module.finrank F (gtrsPlusCode α v k η) = k := finrank_gtrsPlusCode hα v hk1 hk η
  have hcard_sum : ∀ x : ι → F,
      (Finset.univ.filter fun i ↦ x i = 0).card + hammingNorm x = Fintype.card ι := fun x ↦ by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ι)) (fun i ↦ x i = 0)
    rwa [Finset.card_univ] at h
  have hmds_red : IsMDS (gtrsPlusCode α v k η) ↔
      ∀ s : Finset ι, s.card = k →
        ¬ ∃ x ∈ gtrsPlusCode α v k η, x ≠ 0 ∧ ∀ i ∈ s, x i = 0 := by
    rw [isMDS_iff_forall_ncard_support_gt hne, hdim]
    constructor
    · rintro hmds s hscard ⟨x, hx, hx0, hxs⟩
      have hgt := (hammingNorm_eq_ncard_support x) ▸ hmds x hx hx0
      have hsub : s ⊆ Finset.univ.filter fun i ↦ x i = 0 :=
        fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxs i hi⟩
      have hcard_le : k ≤ (Finset.univ.filter fun i ↦ x i = 0).card :=
        hscard ▸ Finset.card_le_card hsub
      have := hcard_sum x; omega
    · intro hno x hx hx0
      rw [← hammingNorm_eq_ncard_support]
      have hne_add : (gtrsPlusCode α v k η).toAddSubgroup ≠ ⊥ :=
        fun h ↦ hne (Submodule.toAddSubgroup_injective h)
      have hlb := (Set.le_hammingMinDist_iff_hammingNorm hne_add).mp
        ((Submodule.coe_toAddSubgroup (gtrsPlusCode α v k η)).symm ▸
          card_sub_le_hammingMinDist_gtrsPlusCode hα v hk1 hk η) x hx hx0
      have hZ_ne : (Finset.univ.filter fun i ↦ x i = 0).card ≠ k := fun hZk ↦
        hno (Finset.univ.filter fun i ↦ x i = 0) hZk
          ⟨x, hx, hx0, fun i hi ↦ (Finset.mem_filter.mp hi).2⟩
      have := hcard_sum x; omega
  rw [hmds_red]
  refine forall_congr' fun s ↦ forall_congr' fun hs ↦ ?_
  let N : F[X] := ∏ i ∈ s, (X - C (α i))
  have hN_monic : N.Monic := Polynomial.monic_prod_X_sub_C α s
  have hN_deg : N.natDegree = k := by rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, hs]
  have hN_coeff_k : N.coeff k = 1 := hN_deg ▸ hN_monic.leadingCoeff
  have hN_coeff_pred : N.coeff (k - 1) = -∑ i ∈ s, α i := by
    simpa [N, hs] using Polynomial.prod_X_sub_C_coeff_card_pred s α (by omega)
  constructor
  · intro hno heq
    apply hno
    let p : F[X] := C (η : F) * N
    let f : F[X] := p - C (η : F) * X ^ k
    have hf_mem : f ∈ Polynomial.degreeLT F k := by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul_X_pow]
      by_cases hmk : m = k
      · subst hmk
        simp [hN_coeff_k]
      · have hm_gt : k < m := lt_of_le_of_ne hm (Ne.symm hmk)
        have hNm : N.coeff m = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (hN_deg ▸ hm_gt)
        simp [hNm, hmk]
    have hf_coeff : f.coeff (k - 1) = 1 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul_X_pow,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), sub_zero, hN_coeff_pred]
      linear_combination -heq
    let x : ι → F := fun i ↦ (v i : F) * p.eval (α i)
    refine ⟨x, (mem_gtrsPlusCode hk1).mpr ⟨f, hf_mem, fun i ↦ ?_⟩, ?_, ?_⟩
    · simp only [x, hf_coeff, mul_one, f, sub_add_cancel]
    · intro hx0
      have hp0 : p ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr η.ne_zero) hN_monic.ne_zero
      have hp_deg : p.natDegree ≤ k := by
        rw [Polynomial.natDegree_C_mul η.ne_zero, hN_deg]
      have himg : Finset.image α Finset.univ ⊆ p.roots.toFinset := by
        intro a ha
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def]
        exact (Units.mul_right_eq_zero (v i)).mp (congrFun hx0 i)
      have hcard_le : Fintype.card ι ≤ k :=
        calc Fintype.card ι = (Finset.image α Finset.univ).card := by
              rw [Finset.card_image_of_injective _ hα, Finset.card_univ]
          _ ≤ p.roots.toFinset.card := Finset.card_le_card himg
          _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
          _ ≤ p.natDegree := Polynomial.card_roots' p
          _ ≤ k := hp_deg
      omega
    · intro i hi
      simp only [x, p, Polynomial.eval_mul, Polynomial.eval_C, N, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X]
      rw [Finset.prod_eq_zero hi (sub_self _), mul_zero, mul_zero]
  · rintro hne ⟨x, hx, hx0, hxs⟩
    obtain ⟨f, hf, hfx⟩ := (mem_gtrsPlusCode hk1).mp hx
    let p : F[X] := f + C ((η : F) * f.coeff (k - 1)) * X ^ k
    have hp_deg : p.natDegree ≤ k :=
      (Polynomial.natDegree_add_le _ _).trans (max_le
        (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLT.mp hf).le)
        (Polynomial.natDegree_C_mul_X_pow_le _ _))
    have hdvd : N ∣ p := by
      refine Finset.prod_dvd_of_coprime ?_ fun i hi ↦ ?_
      · intro i _ j _ hij
        have hne_ij : α j - α i ≠ 0 := sub_ne_zero.mpr (hα.ne hij.symm)
        refine ⟨C (α j - α i)⁻¹, -C (α j - α i)⁻¹, ?_⟩
        calc C (α j - α i)⁻¹ * (X - C (α i)) + (-C (α j - α i)⁻¹) * (X - C (α j))
            = C (α j - α i)⁻¹ * C (α j - α i) := by rw [map_sub]; ring
          _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hne_ij, map_one]
      · exact Polynomial.dvd_iff_isRoot.mpr
          ((Units.mul_right_eq_zero (v i)).mp ((hfx i).trans (hxs i hi)))
    obtain ⟨q, hq⟩ := hdvd
    have hq_deg : q.natDegree = 0 := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · have hdeg_mul : (N * q).natDegree = N.natDegree + q.natDegree :=
          hN_monic.natDegree_mul' hq0
        rw [← hq, hN_deg] at hdeg_mul
        omega
    let c : F := q.coeff 0
    have hpc : p = C c * N := by
      rw [hq, Polynomial.eq_C_of_natDegree_eq_zero hq_deg, mul_comm]
    have hc0 : c ≠ 0 := by
      intro hc
      apply hx0
      ext i
      rw [← hfx i]
      change (v i : F) * p.eval (α i) = 0
      rw [hpc, hc, map_zero, zero_mul, Polynomial.eval_zero, mul_zero]
    have hf_coeff_k : f.coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt (Polynomial.mem_degreeLT.mp hf)
    have hck : c = (η : F) * f.coeff (k - 1) := by
      have h1 : p.coeff k = (η : F) * f.coeff (k - 1) := by
        rw [Polynomial.coeff_add, hf_coeff_k, zero_add, Polynomial.coeff_C_mul_X_pow,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have h2 : (C c * N).coeff k = c := by
        rw [Polynomial.coeff_C_mul, hN_coeff_k, mul_one]
      rw [← h2, ← hpc, h1]
    have hf_pred_ne : f.coeff (k - 1) ≠ 0 := by
      intro hf0
      apply hc0
      rw [hck, hf0, mul_zero]
    have hpred : f.coeff (k - 1) = c * (-∑ i ∈ s, α i) := by
      have h1 : p.coeff (k - 1) = f.coeff (k - 1) := by
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), add_zero]
      have h2 : (C c * N).coeff (k - 1) = c * (-∑ i ∈ s, α i) := by
        rw [Polynomial.coeff_C_mul, hN_coeff_pred]
      rw [← h1, hpc, h2]
    rw [hck] at hpred
    apply hne
    have hmul : f.coeff (k - 1) * ((η : F) * ∑ i ∈ s, α i) = f.coeff (k - 1) * (-1) := by
      linear_combination hpred
    exact mul_left_cancel₀ hf_pred_ne hmul

/-- For `1 ≤ k < Fintype.card ι` and injective `α`, `gtrsPlusCode α v k η` is Near-MDS if and
only if it is not MDS. -/
theorem isNMDS_gtrsPlusCode_iff_not_isMDS {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k < Fintype.card ι) (η : Fˣ) :
    IsNMDS (gtrsPlusCode α v k η) ↔ ¬ IsMDS (gtrsPlusCode α v k η) := by
  constructor
  · exact IsNMDS.not_isMDS
  · intro hnot
    let codeC := gtrsPlusCode α v k η
    have hC_ne : codeC ≠ ⊥ := gtrsPlusCode_ne_bot hα v hk1 hk η
    have hC_top : codeC ≠ ⊤ := gtrsPlusCode_ne_top hα v hk1 hk η
    have hdual_ne : codeC.euclideanDual ≠ ⊥ := euclideanDual_ne_bot_of_ne_top hC_top
    have hdim : Module.finrank F codeC = k := finrank_gtrsPlusCode hα v hk1 hk η
    have hdim_sum := Submodule.finrank_add_finrank_euclideanDual codeC
    have hlb1 : Fintype.card ι - k ≤ (codeC : Set (ι → F)).hammingMinDist :=
      card_sub_le_hammingMinDist_gtrsPlusCode hα v hk1 hk η
    have hlb2 : k ≤ (codeC.euclideanDual : Set (ι → F)).hammingMinDist :=
      le_hammingMinDist_euclideanDual_gtrsPlusCode hα v hk1 hk η
    have hub1 := finrank_add_hammingMinDist_le_card_of_not_isMDS hC_ne hnot
    have hnot_dual : ¬ IsMDS codeC.euclideanDual :=
      fun hd ↦ hnot ((isMDS_iff_isMDS_euclideanDual hC_ne hC_top).mpr hd)
    have hub2 := finrank_add_hammingMinDist_le_card_of_not_isMDS hdual_ne hnot_dual
    exact (isNMDS_def codeC).mpr ⟨(isAMDS_iff_of_ne_bot hC_ne).mpr (by omega),
      (isAMDS_iff_of_ne_bot hdual_ne).mpr (by omega)⟩

/-- NMDS criterion for `(+)`-GTRS codes: for `1 ≤ k < Fintype.card ι` and injective `α`,
`gtrsPlusCode α v k η` is NMDS if and only if there exists a `k`-element subset `s : Finset ι`
with `(η : F) * ∑ i ∈ s, α i = -1`. -/
theorem isNMDS_gtrsPlusCode_iff {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k < Fintype.card ι) (η : Fˣ) :
    IsNMDS (gtrsPlusCode α v k η) ↔
      ∃ s : Finset ι, s.card = k ∧ (η : F) * ∑ i ∈ s, α i = -1 := by
  rw [isNMDS_gtrsPlusCode_iff_not_isMDS hα v hk1 hk η,
    isMDS_gtrsPlusCode_iff hα v hk1 hk η]
  push Not
  rfl

/-- Every `(+)`-GTRS code with `1 ≤ k < Fintype.card ι` and injective `α` is either MDS or
NMDS. -/
theorem isMDS_or_isNMDS_gtrsPlusCode {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k < Fintype.card ι) (η : Fˣ) :
    IsMDS (gtrsPlusCode α v k η) ∨ IsNMDS (gtrsPlusCode α v k η) := by
  by_cases h : IsMDS (gtrsPlusCode α v k η)
  · exact Or.inl h
  · exact Or.inr ((isNMDS_gtrsPlusCode_iff_not_isMDS hα v hk1 hk η).mpr h)

/-- Exclusive MDS/NMDS dichotomy for `(+)`-GTRS codes with `1 ≤ k < Fintype.card ι` and
injective `α`. -/
theorem isMDS_xor_isNMDS_gtrsPlusCode {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k < Fintype.card ι) (η : Fˣ) :
    Xor (IsMDS (gtrsPlusCode α v k η)) (IsNMDS (gtrsPlusCode α v k η)) := by
  by_cases h : IsMDS (gtrsPlusCode α v k η)
  · exact Or.inl ⟨h, fun hn ↦ hn.not_isMDS h⟩
  · exact Or.inr ⟨(isNMDS_gtrsPlusCode_iff_not_isMDS hα v hk1 hk η).mpr h, h⟩

end MDSAndNMDS

/-! ### Nodal sum identities and Euclidean dual of `(+)`-GTRS codes -/

section NodalSumsAndDual

/-- Sum of nodal weights multiplied by `α i ^ (Fintype.card ι - 1)` equals `1` for any nonempty
injective locus `α : ι → F`. -/
theorem sum_grsNodalUnit_mul_pow_card_pred {F ι : Type*} [Field F] [Fintype ι] [Nonempty ι]
    {α : ι → F} (hα : Function.Injective α) :
    ∑ i : ι, (grsNodalUnit hα i : F) * α i ^ (Fintype.card ι - 1) = 1 := by
  classical
  let p : F[X] := X ^ (Fintype.card ι - 1)
  have hlt : p.degree < ↑(Finset.univ : Finset ι).card := by
    rw [Finset.card_univ, Polynomial.degree_X_pow]
    exact Nat.cast_lt.mpr (Nat.sub_lt Fintype.card_pos Nat.zero_lt_one)
  have hsum := Lagrange.coeff_eq_sum (s := Finset.univ) hα.injOn hlt
  have hcoeff1 : p.coeff ((Finset.univ : Finset ι).card - 1) = 1 := by
    rw [Finset.card_univ]; simp [p]
  rw [hcoeff1] at hsum
  refine Eq.trans ?_ hsum.symm
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coe_grsNodalUnit, div_eq_mul_inv, mul_comm, Finset.prod_inv_distrib]
  simp [p]

/-- Sum of nodal weights multiplied by `α i ^ (Fintype.card ι)` equals `∑ i : ι, α i` for any
injective locus `α : ι → F`. -/
theorem sum_grsNodalUnit_mul_pow_card {F ι : Type*} [Field F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) :
    ∑ i : ι, (grsNodalUnit hα i : F) * α i ^ Fintype.card ι = ∑ i : ι, α i := by
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · simp
  · let n : ℕ := Fintype.card ι
    have hn_pos : 0 < n := Fintype.card_pos
    let a : F := ∑ i : ι, α i
    let N : F[X] := ∏ i : ι, (X - C (α i))
    have hN_monic : N.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
    have hN_deg : N.natDegree = n := by simp [N, n]
    have hN_coeff_n : N.coeff n = 1 := by rw [← hN_deg]; exact hN_monic.coeff_natDegree
    have hN_coeff_pred : N.coeff (n - 1) = -a := by
      have hpred :=
        Polynomial.prod_X_sub_C_coeff_card_pred Finset.univ α (by simpa [n] using hn_pos)
      simpa [N, a, n] using hpred
    have hN_eval : ∀ i : ι, N.eval (α i) = 0 := fun i ↦ by
      simp only [N, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    let r : F[X] := N - X ^ n + C a * X ^ (n - 1)
    have hr_deg : r.degree < ↑(Fintype.card ι - 1) := by
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      change n - 1 ≤ m at hm
      simp only [r, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul_X_pow]
      rcases lt_trichotomy m n with hmn | rfl | hnm
      · have hm_eq : m = n - 1 := by omega
        subst hm_eq
        simp [hN_coeff_pred, show n - 1 ≠ n by omega]
      · simp [hN_coeff_n, show n ≠ n - 1 by omega]
      · have hN0 : N.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hN_deg ▸ hnm)
        simp [hN0, hnm.ne', show m ≠ n - 1 by omega]
    have hsplit :
        -(∑ i : ι, (grsNodalUnit hα i : F) * α i ^ n) +
            a * (∑ i : ι, (grsNodalUnit hα i : F) * α i ^ (n - 1)) = 0 := by
      rw [← sum_grsNodalUnit_mul_eval_eq_zero hα hr_deg, Finset.mul_sum,
        ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [r, hN_eval i]; ring
    have hpred := sum_grsNodalUnit_mul_pow_card_pred hα
    change ∑ i : ι, (grsNodalUnit hα i : F) * α i ^ (n - 1) = 1 at hpred
    rw [hpred, mul_one] at hsplit
    change ∑ i : ι, (grsNodalUnit hα i : F) * α i ^ n = a
    exact eq_of_sub_eq_zero (by linear_combination -hsplit)

/-- Equivalence between the paper's dual-parameter side condition `η ≠ -(∑ i, α i)⁻¹` and
`1 + (∑ i, α i) * η ≠ 0` for any unit `η : Fˣ` (valid even when `∑ i, α i = 0`). -/
theorem ne_neg_sum_inv_iff {F ι : Type*} [Field F] [Fintype ι] (α : ι → F) (η : Fˣ) :
    (η : F) ≠ -(∑ i : ι, α i)⁻¹ ↔ 1 + (∑ i : ι, α i) * (η : F) ≠ 0 := by
  set a : F := ∑ i : ι, α i
  by_cases ha : a = 0
  · simp [ha, η.ne_zero]
  · constructor
    · intro hne hsum
      apply hne
      have hmul : a * (η : F) = -1 := eq_neg_of_add_eq_zero_right hsum
      calc (η : F) = a⁻¹ * (a * (η : F)) := by rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
        _ = -a⁻¹ := by rw [hmul]; ring
    · intro hne heq
      apply hne
      rw [heq, mul_neg, mul_inv_cancel₀ ha, add_neg_cancel]

private lemma sub_coeff_pred_mem_degreeLT {F : Type*} [CommRing F] {m : ℕ}
    {h : F[X]} (hh : h ∈ Polynomial.degreeLT F m) :
    h - C (h.coeff (m - 1)) * X ^ (m - 1) ∈ Polynomial.degreeLT F (m - 1) := by
  rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
  intro j hj
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow]
  by_cases hjm : j = m - 1
  · subst hjm; simp
  · have hjm' : m ≤ j := by omega
    have hj0 : h.coeff j = 0 := Polynomial.coeff_eq_zero_of_degree_lt
      ((Polynomial.mem_degreeLT.mp hh).trans_le (Nat.cast_le.mpr hjm'))
    simp [hjm, hj0]

private lemma degree_sub_coeff_pred_mul_lt {F : Type*} [CommRing F] {m n : ℕ}
    (hm : m ≤ n) (hn : 2 ≤ n) {A B : F[X]} (hA : A ∈ Polynomial.degreeLT F m)
    (hB : B.degree ≤ ↑(n - m)) :
    ((A - C (A.coeff (m - 1)) * X ^ (m - 1)) * B).degree < ↑(n - 1) := by
  let A₀ := A - C (A.coeff (m - 1)) * X ^ (m - 1)
  have hA₀ : A₀.degree < ↑(m - 1) := Polynomial.mem_degreeLT.mp (sub_coeff_pred_mem_degreeLT hA)
  by_cases hA0 : A₀ = 0
  · rw [show (A - C (A.coeff (m - 1)) * X ^ (m - 1)) = A₀ from rfl, hA0, zero_mul,
      Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · by_cases hB0 : B = 0
    · rw [hB0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have hAnat : A₀.natDegree < m - 1 := (Polynomial.natDegree_lt_iff_degree_lt hA0).mpr hA₀
      have hBnat : B.natDegree ≤ n - m := Polynomial.natDegree_le_of_degree_le hB
      have hAB_le : (A₀ * B).natDegree ≤ A₀.natDegree + B.natDegree := Polynomial.natDegree_mul_le
      by_cases hAB0 : A₀ * B = 0
      · change (A₀ * B).degree < ↑(n - 1)
        rw [hAB0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      · exact (Polynomial.natDegree_lt_iff_degree_lt hAB0).mp (by omega)

/-- Explicit Euclidean dual of a `(+)`-GTRS code: when `1 ≤ k < Fintype.card ι`, `α` is
injective, and `1 + (∑ i, α i) * η ≠ 0`, `(gtrsPlusCode α v k η).euclideanDual` equals
`gtrsPlusCode α (grsDualMultiplier hα v) (Fintype.card ι - k) (-η * (1 + (∑ i, α i) * η)⁻¹)`. -/
theorem euclideanDual_gtrsPlusCode {F ι : Type*} [Field F] [Fintype ι]
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Fintype.card ι) {α : ι → F} (hα : Function.Injective α)
    (v : ι → Fˣ) (η : Fˣ) (hne : 1 + (∑ i : ι, α i) * (η : F) ≠ 0) :
    (gtrsPlusCode α v k η).euclideanDual =
      gtrsPlusCode α (grsDualMultiplier hα v) (Fintype.card ι - k)
        (-η * (Units.mk0 (1 + (∑ i : ι, α i) * (η : F)) hne)⁻¹) := by
  let n : ℕ := Fintype.card ι
  have _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hn2 : 2 ≤ n := by omega
  have hnk1 : 1 ≤ n - k := by omega
  have hnk : n - k < n := by omega
  let a : F := ∑ i : ι, α i
  let den : Fˣ := Units.mk0 (1 + a * (η : F)) hne
  let η' : Fˣ := -η * den⁻¹
  let codeC := gtrsPlusCode α v k η
  let codeD := gtrsPlusCode α (grsDualMultiplier hα v) (n - k) η'
  have hle : codeD ≤ codeC.euclideanDual := by
    intro y hy
    rw [Submodule.mem_euclideanDual]
    intro x hx
    obtain ⟨f, hf, hfx⟩ := (mem_gtrsPlusCode hk1).mp hx
    obtain ⟨g, hg, hgy⟩ := (mem_gtrsPlusCode hnk1).mp hy
    let f₁ : F := f.coeff (k - 1)
    let g₁ : F := g.coeff (n - k - 1)
    let f₀ : F[X] := f - C f₁ * X ^ (k - 1)
    let g₀ : F[X] := g - C g₁ * X ^ (n - k - 1)
    let P₀ : F[X] := X ^ (k - 1) + C (η : F) * X ^ k
    let Q₀ : F[X] := X ^ (n - k - 1) + C (η' : F) * X ^ (n - k)
    let p : F[X] := f + C ((η : F) * f₁) * X ^ k
    let q : F[X] := g + C ((η' : F) * g₁) * X ^ (n - k)
    have hp_eq : p = f₀ + C f₁ * P₀ := by simp only [p, f₀, P₀, map_mul]; ring
    have hq_eq : q = g₀ + C g₁ * Q₀ := by simp only [q, g₀, Q₀, map_mul]; ring
    have hPQ :
        P₀ * Q₀ =
          X ^ (n - 2) + C ((η : F) + (η' : F)) * X ^ (n - 1) +
            C ((η : F) * (η' : F)) * X ^ n := by
      have h1 : X ^ (k - 1) * X ^ (n - k - 1) = (X ^ (n - 2) : F[X]) := by
        rw [← pow_add]; congr 1; omega
      have h2 : X ^ (k - 1) * X ^ (n - k) = (X ^ (n - 1) : F[X]) := by
        rw [← pow_add]; congr 1; omega
      have h3 : X ^ k * X ^ (n - k - 1) = (X ^ (n - 1) : F[X]) := by
        rw [← pow_add]; congr 1; omega
      have h4 : X ^ k * X ^ (n - k) = (X ^ n : F[X]) := by
        rw [← pow_add]; congr 1; omega
      calc P₀ * Q₀
          = X ^ (k - 1) * X ^ (n - k - 1) + C (η' : F) * (X ^ (k - 1) * X ^ (n - k)) +
              C (η : F) * (X ^ k * X ^ (n - k - 1)) +
              C ((η : F) * (η' : F)) * (X ^ k * X ^ (n - k)) := by
            simp only [P₀, Q₀, map_mul]; ring
        _ = _ := by rw [h1, h2, h3, h4, map_add]; ring
    let rem : F[X] := f₀ * q + g₀ * (C f₁ * P₀) + C (f₁ * g₁) * X ^ (n - 2)
    have hpq :
        p * q =
          rem + C (f₁ * g₁ * ((η : F) + (η' : F))) * X ^ (n - 1) +
            C (f₁ * g₁ * ((η : F) * (η' : F))) * X ^ n := by
      rw [hp_eq]
      calc (f₀ + C f₁ * P₀) * q
          = f₀ * q + g₀ * (C f₁ * P₀) + C (f₁ * g₁) * (P₀ * Q₀) := by
            rw [hq_eq, map_mul]; ring
        _ = _ := by rw [hPQ]; simp only [rem, map_mul]; ring
    have hq_le : q.degree ≤ ↑(n - k) := (Polynomial.degree_add_le _ _).trans
      (max_le (Polynomial.mem_degreeLT.mp hg).le (Polynomial.degree_C_mul_X_pow_le _ _))
    have hP₀_le : (C f₁ * P₀).degree ≤ ↑(n - (n - k)) := by
      rw [Nat.sub_sub_self hk.le]
      refine (Polynomial.degree_mul_le _ _).trans (by
        have h1 : (C f₁).degree ≤ 0 := Polynomial.degree_C_le
        have h2 : P₀.degree ≤ ↑k := (Polynomial.degree_add_le _ _).trans (max_le
          ((Polynomial.degree_X_pow_le (k - 1)).trans (Nat.cast_le.mpr (by omega)))
          (Polynomial.degree_C_mul_X_pow_le _ _))
        simpa using add_le_add h1 h2)
    have hrem_deg : rem.degree < ↑(Fintype.card ι - 1) :=
      (Polynomial.degree_add_le _ _).trans_lt (max_lt
        ((Polynomial.degree_add_le _ _).trans_lt (max_lt
          (degree_sub_coeff_pred_mul_lt hk.le hn2 hf hq_le)
          (degree_sub_coeff_pred_mul_lt (by omega) hn2 hg hP₀_le)))
        ((Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.mpr (by omega))))
    have hdot : x ⬝ᵥ y = ∑ i : ι, (grsNodalUnit hα i : F) * (p * q).eval (α i) := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hfx i, ← hgy i, coe_grsDualMultiplier, Polynomial.eval_mul]
      have hv : (v i : F) * (↑(v i)⁻¹ : F) = 1 := Units.mul_inv (v i)
      calc ((v i : F) * p.eval (α i)) *
            (((↑(v i)⁻¹ : F) * (grsNodalUnit hα i : F)) * q.eval (α i))
          = ((v i : F) * (↑(v i)⁻¹ : F)) *
              ((grsNodalUnit hα i : F) * (p.eval (α i) * q.eval (α i))) := by ring
        _ = (grsNodalUnit hα i : F) * (p.eval (α i) * q.eval (α i)) := by rw [hv, one_mul]
    have hη_cancel : (η : F) + (η' : F) + (η : F) * (η' : F) * a = 0 := by
      have hden_val : ((den⁻¹ : Fˣ) : F) * (1 + a * (η : F)) = 1 := by
        simpa [den] using Units.inv_mul den
      have hη'_val : (η' : F) = -(η : F) * ((den⁻¹ : Fˣ) : F) := by simp [η']
      rw [hη'_val]
      linear_combination -(η : F) * hden_val
    have hsum_eval :
        (∑ i : ι, (grsNodalUnit hα i : F) * (p * q).eval (α i)) =
          (∑ i : ι, (grsNodalUnit hα i : F) * rem.eval (α i)) +
            f₁ * g₁ * ((η : F) + (η' : F)) *
              (∑ i : ι, (grsNodalUnit hα i : F) * α i ^ (n - 1)) +
            f₁ * g₁ * ((η : F) * (η' : F)) *
              (∑ i : ι, (grsNodalUnit hα i : F) * α i ^ n) := by
      rw [hpq]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X_pow, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; · congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdot, hsum_eval, sum_grsNodalUnit_mul_eval_eq_zero hα hrem_deg,
      sum_grsNodalUnit_mul_pow_card_pred hα, sum_grsNodalUnit_mul_pow_card hα, zero_add, mul_one]
    linear_combination f₁ * g₁ * hη_cancel
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have hdim := Submodule.finrank_add_finrank_euclideanDual codeC
  rw [finrank_gtrsPlusCode hα v hk1 hk η] at hdim
  rw [finrank_gtrsPlusCode hα (grsDualMultiplier hα v) hnk1 hnk η']
  omega

private noncomputable def subgroupEquiv {F : Type*} [Field F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (H : Subgroup Fˣ)
    (hH : Set.range α = Units.val '' (H : Set Fˣ)) : H ≃ Fin n :=
  let f : H → Fin n := fun u ↦
    (Equiv.ofInjective α hα).symm ⟨((u : Fˣ) : F), hH.symm ▸ ⟨u.1, u.2, rfl⟩⟩
  have hαf : ∀ u : H, α (f u) = ((u : Fˣ) : F) := fun u ↦
    congrArg Subtype.val ((Equiv.ofInjective α hα).apply_symm_apply _)
  Equiv.ofBijective f
    ⟨fun u₁ u₂ hu ↦ Subtype.ext (Units.ext (by rw [← hαf u₁, ← hαf u₂, hu])),
     fun j ↦ by
       obtain ⟨u, huH, hua⟩ := hH ▸ Set.mem_range_self j
       exact ⟨⟨u, huH⟩, hα ((hαf ⟨u, huH⟩).trans hua)⟩⟩

private lemma subgroupEquiv_apply {F : Type*} [Field F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (H : Subgroup Fˣ)
    (hH : Set.range α = Units.val '' (H : Set Fˣ)) (u : H) :
    α (subgroupEquiv hα H hH u) = ((u : Fˣ) : F) :=
  congrArg Subtype.val ((Equiv.ofInjective α hα).apply_symm_apply _)

/-- When `α : Fin n → F` (`2 ≤ n`) enumerates a multiplicative subgroup `H ≤ Fˣ`, the sum of all
evaluation points vanishes: `∑ i : Fin n, α i = 0`. -/
theorem sum_eq_zero_of_range_eq_subgroup {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n)
    {α : Fin n → F} (hα : Function.Injective α) (H : Subgroup Fˣ)
    (hH : Set.range α = Units.val '' (H : Set Fˣ)) :
    ∑ i : Fin n, α i = 0 := by
  let e := subgroupEquiv hα H hH
  let _ : Fintype H := Fintype.ofEquiv (Fin n) e.symm
  have hcard : 2 ≤ Fintype.card H := by rw [Fintype.card_congr e, Fintype.card_fin]; exact hn
  have hH_ne : H ≠ ⊥ := by
    intro hbot
    subst hbot
    simp at hcard
  refine (Equiv.sum_comp e α).symm.trans ?_
  exact (Finset.sum_congr rfl fun u _ ↦ subgroupEquiv_apply hα H hH u).trans
    (FiniteField.sum_subgroup_units_eq_zero hH_ne)

/-- When `α : Fin n → F` enumerates a multiplicative subgroup `H ≤ Fˣ`, each nodal weight equals
`α i / (n : F)`. -/
theorem coe_grsNodalUnit_of_range_eq_subgroup {F : Type*} [Field F] {n : ℕ}
    {α : Fin n → F} (hα : Function.Injective α) (H : Subgroup Fˣ)
    (hH : Set.range α = Units.val '' (H : Set Fˣ)) (i : Fin n) :
    (grsNodalUnit hα i : F) = α i / (n : F) := by
  classical
  let e := subgroupEquiv hα H hH
  let _ : Fintype H := Fintype.ofEquiv (Fin n) e.symm
  have hcard : Fintype.card H = n := (Fintype.card_congr e).trans (Fintype.card_fin n)
  let u : H := e.symm i
  have hαu : α i = ((u.1 : Fˣ) : F) := by
    rw [← e.apply_symm_apply i]; exact subgroupEquiv_apply hα H hH u
  have himg :
      Finset.image α Finset.univ = (H : Set Fˣ).toFinset.image Units.val := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_toFinset, SetLike.mem_coe]
    constructor
    · rintro ⟨j, rfl⟩; obtain ⟨w, hwH, hwα⟩ := hH ▸ Set.mem_range_self j; exact ⟨w, hwH, hwα⟩
    · rintro ⟨w, hwH, rfl⟩
      have hw_img : (w : F) ∈ Units.val '' (H : Set Fˣ) := ⟨w, hwH, rfl⟩
      rw [← hH] at hw_img; exact hw_img
  rw [grsNodalUnit_eq_nodalDeriv_inv hα i, himg, hαu, nodalDeriv_subgroup H u.2, hcard,
    mul_inv, inv_inv, div_eq_mul_inv, mul_comm]

/-- Euclidean dual of a `(+)`-GTRS code whose evaluation locus enumerates a multiplicative
subgroup `H ≤ Fˣ`: since `∑ i, α i = 0`, the dual twist parameter simplifies to `-η`. -/
theorem euclideanDual_gtrsPlusCode_of_subgroup {F : Type*} [Field F] {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k < n) {α : Fin n → F} (hα : Function.Injective α)
    (H : Subgroup Fˣ) (hH : Set.range α = Units.val '' (H : Set Fˣ))
    (v : Fin n → Fˣ) (η : Fˣ) :
    (gtrsPlusCode α v k η).euclideanDual =
      gtrsPlusCode α (grsDualMultiplier hα v) (n - k) (-η) := by
  have hsum : ∑ i : Fin n, α i = 0 := sum_eq_zero_of_range_eq_subgroup (by omega) hα H hH
  have hne : 1 + (∑ i : Fin n, α i) * (η : F) ≠ 0 := by simp [hsum]
  have heq := euclideanDual_gtrsPlusCode hk1 (by simpa using hkn) hα v η hne
  have hη : -η * (Units.mk0 (1 + (∑ i : Fin n, α i) * (η : F)) hne)⁻¹ = -η := by
    ext; simp [hsum]
  simpa [Fintype.card_fin, hη] using heq

end NodalSumsAndDual

/-! ### Unweighted dual and Hermitian self-duality characterization -/

section UnweightedDualAndHermitian

/-- Unweighted Euclidean dual of a `(+)`-GTRS code: when `v = 1` and
`1 + (∑ i, α i) * η ≠ 0`, `(gtrsPlusCode α 1 k η).euclideanDual` equals
`gtrsPlusCode α (grsNodalUnit hα) (Fintype.card ι - k) (-η * (1 + (∑ i, α i) * η)⁻¹)`. -/
theorem euclideanDual_gtrsPlusCode_one {F ι : Type*} [Field F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k < Fintype.card ι) (η : Fˣ) (hne : 1 + (∑ i : ι, α i) * (η : F) ≠ 0) :
    (gtrsPlusCode α 1 k η).euclideanDual =
      gtrsPlusCode α (grsNodalUnit hα) (Fintype.card ι - k)
        (-η * (Units.mk0 (1 + (∑ i : ι, α i) * (η : F)) hne)⁻¹) := by
  have hmult : grsDualMultiplier hα (1 : ι → Fˣ) = grsNodalUnit hα := by
    ext i; simp [grsDualMultiplier_def]
  rw [euclideanDual_gtrsPlusCode hk1 hk hα 1 η hne, hmult]

/-- Membership characterization for `(gtrsPlusCode α 1 k η).euclideanDual` over all polynomials
`g ∈ Polynomial.degreeLT F (Fintype.card ι - k)` (without any nonzero top-coefficient restriction).
-/
theorem mem_euclideanDual_gtrsPlusCode_one {F ι : Type*} [Field F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k < Fintype.card ι) (η : Fˣ) (hne : 1 + (∑ i : ι, α i) * (η : F) ≠ 0)
    (x : ι → F) :
    x ∈ (gtrsPlusCode α 1 k η).euclideanDual ↔
      let η' : F := -(η : F) / (1 + (∑ i : ι, α i) * (η : F))
      ∃ g ∈ Polynomial.degreeLT F (Fintype.card ι - k),
        ∀ i : ι, (grsNodalUnit hα i : F) *
          (g + C (η' * g.coeff (Fintype.card ι - k - 1)) *
            X ^ (Fintype.card ι - k)).eval (α i) = x i := by
  rw [euclideanDual_gtrsPlusCode_one hα hk1 hk η hne,
    mem_gtrsPlusCode (by omega : 1 ≤ Fintype.card ι - k)]
  have hη' :
      ((-η * (Units.mk0 (1 + (∑ i : ι, α i) * (η : F)) hne)⁻¹ : Fˣ) : F) =
        -(η : F) / (1 + (∑ i : ι, α i) * (η : F)) := by
    simp [div_eq_mul_inv, neg_mul]
  dsimp only
  simp_rw [hη']

/-- Characterization of Hermitian self-duality for length-`2 * k`, dimension-`k` `(+)`-GTRS codes
over `𝔽_{q^2}` when `1 + (∑ i, α i) * η ≠ 0`, quantifying over all
`f ∈ Polynomial.degreeLT F k` and `g ∈ Polynomial.degreeLT F k`. -/
theorem isHermitianSelfDual_gtrsPlusCode_iff {F ι : Type*} [Field F] [Finite F] [Fintype ι]
    {q : ℕ} (hq : Nat.card F = q ^ 2) {k : ℕ} (hk1 : 1 ≤ k)
    (hcard : Fintype.card ι = 2 * k) {α : ι → F} (hα : Function.Injective α)
    (v : ι → Fˣ) (η : Fˣ) (hne : 1 + (∑ i : ι, α i) * (η : F) ≠ 0) :
    Submodule.IsHermitianSelfDual q hq (gtrsPlusCode α v k η) ↔
      ∀ f ∈ Polynomial.degreeLT F k, ∃ g ∈ Polynomial.degreeLT F k,
        let η' : F := -(η : F) / (1 + (∑ i : ι, α i) * (η : F))
        ∀ i : ι, (v i : F) ^ (q + 1) *
            ((f + C ((η : F) * f.coeff (k - 1)) * X ^ k).eval (α i)) ^ q =
          (grsNodalUnit hα i : F) *
            (g + C (η' * g.coeff (k - 1)) * X ^ k).eval (α i) := by
  have hk : k < Fintype.card ι := by omega
  have hnk : Fintype.card ι - k = k := by omega
  rw [Submodule.isHermitianSelfDual_iff_isHermitianSelfOrthogonal_and_two_mul_finrank_eq hq,
    finrank_gtrsPlusCode hα v hk1 hk η, hcard, and_iff_left rfl,
    Submodule.isHermitianSelfOrthogonal_iff hq]
  constructor
  · intro hSO f hf
    let pf : F[X] := f + C ((η : F) * f.coeff (k - 1)) * X ^ k
    let z : ι → F := fun i ↦ (v i : F) ^ (q + 1) * (pf.eval (α i)) ^ q
    have hz_dual : z ∈ (gtrsPlusCode α 1 k η).euclideanDual := by
      rw [Submodule.mem_euclideanDual]
      intro y hy
      obtain ⟨h, hh, hhy⟩ := (mem_gtrsPlusCode hk1).mp hy
      let ph : F[X] := h + C ((η : F) * h.coeff (k - 1)) * X ^ k
      have hinner := hSO (fun i ↦ (v i : F) * pf.eval (α i))
        ((mem_gtrsPlusCode hk1).mpr ⟨f, hf, fun _ ↦ rfl⟩)
        (fun i ↦ (v i : F) * ph.eval (α i))
        ((mem_gtrsPlusCode hk1).mpr ⟨h, hh, fun _ ↦ rfl⟩)
      rw [← hinner, dotProduct, CodingTheory.hermitianInner_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hyi : ph.eval (α i) = y i := by simpa [ph] using hhy i
      rw [← hyi]; dsimp only [z]; rw [mul_pow, pow_succ]; ring
    have hz_mem := (mem_euclideanDual_gtrsPlusCode_one hα hk1 hk η hne z).mp hz_dual
    rw [hnk] at hz_mem
    obtain ⟨g, hg, hgz⟩ := hz_mem
    exact ⟨g, hg, fun i ↦ (hgz i).symm⟩
  · intro h x hx y hy
    obtain ⟨f, hf, hfx⟩ := (mem_gtrsPlusCode hk1).mp hx
    obtain ⟨h', hh', hhy⟩ := (mem_gtrsPlusCode hk1).mp hy
    obtain ⟨g, hg, hfg⟩ := h f hf
    let pf : F[X] := f + C ((η : F) * f.coeff (k - 1)) * X ^ k
    let ph' : F[X] := h' + C ((η : F) * h'.coeff (k - 1)) * X ^ k
    let pg : F[X] := g + C ((-(η : F) / (1 + (∑ i : ι, α i) * (η : F))) *
      g.coeff (k - 1)) * X ^ k
    let z : ι → F := fun i ↦ (grsNodalUnit hα i : F) * pg.eval (α i)
    have hz_dual : z ∈ (gtrsPlusCode α 1 k η).euclideanDual := by
      refine (mem_euclideanDual_gtrsPlusCode_one hα hk1 hk η hne z).mpr ?_
      rw [hnk]; exact ⟨g, hg, fun _ ↦ rfl⟩
    have hdot := (Submodule.mem_euclideanDual.mp hz_dual) (fun i ↦ ph'.eval (α i))
      ((mem_gtrsPlusCode hk1).mpr ⟨h', hh', fun i ↦ by simp [ph']⟩)
    rw [← hdot, CodingTheory.hermitianInner_def, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hfx i, ← hhy i]
    have hfg_i : (v i : F) ^ (q + 1) * (pf.eval (α i)) ^ q = z i := by
      simpa [pf, pg, z] using hfg i
    calc ((v i : F) * pf.eval (α i)) ^ q * ((v i : F) * ph'.eval (α i))
        = ((v i : F) ^ (q + 1) * (pf.eval (α i)) ^ q) * ph'.eval (α i) := by
          rw [mul_pow, pow_succ]; ring
      _ = ph'.eval (α i) * z i := by rw [hfg_i, mul_comm]

end UnweightedDualAndHermitian

end

end Papers.arxiv_2202_11457
