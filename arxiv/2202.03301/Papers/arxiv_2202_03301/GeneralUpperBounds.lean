module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Chen, Weijun Fang, Yueqi Chen, Shu-Tao
   Xia, Fang-Wei Fu, Xiangyu Chen, "Some Results on the Improved Bound and Construction of
   Optimal $(r,\delta)$ LRCs", arXiv:2202.03301 (v1), https://arxiv.org/abs/2202.03301. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_03301.StandardPCM
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# General Improved Upper Bounds on Optimal `(r, δ)` LRCs

Section III.A (`main.tex`, lines 215–336):
`IsAchievableOptimalDisjointLRCLength`, `maxOptimalDisjointLRCLength`, Lemma 3 (`lemma3_*`),
repaired Theorem 1 (`theorem1_part1`..`part3`, `_floor`), Remark 1 (`remark1_*`,
`theorem1_le_cai_bound*`), and Corollary 1 (`corollary1_part1_*`, `corollary1_part2_*`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2202_03301

/-! ### 1. Achievable Lengths and Maximum Code Length `n_max(q, d, r, δ)` -/

section MaxCodeLength

/-- A length `n` is achievable by a `q`-ary Singleton-optimal `(n, k, d; r, δ)` LRC with disjoint
MDS local repair groups. -/
def IsAchievableOptimalDisjointLRCLength (q n d r δ : ℕ) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
    (C : TauCeti.LinearCode F (Fin n)),
      Fintype.card F = q ∧ C ≠ ⊥ ∧ HasDisjointMdsRepairGroups C r δ ∧
        (C : Set (Fin n → F)).hammingMinDist = d ∧
        d = TauCeti.localityBound n (Module.finrank F C) r δ

/-- Defining equivalence for `IsAchievableOptimalDisjointLRCLength`. -/
theorem isAchievableOptimalDisjointLRCLength_def (q n d r δ : ℕ) :
    IsAchievableOptimalDisjointLRCLength q n d r δ ↔
      ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
        (C : TauCeti.LinearCode F (Fin n)),
          Fintype.card F = q ∧ C ≠ ⊥ ∧ HasDisjointMdsRepairGroups C r δ ∧
            (C : Set (Fin n → F)).hammingMinDist = d ∧
            d = TauCeti.localityBound n (Module.finrank F C) r δ :=
  Iff.rfl

/-- Simp characterization of `IsAchievableOptimalDisjointLRCLength`. -/
@[simp, grind =]
theorem isAchievableOptimalDisjointLRCLength_iff {q n d r δ : ℕ} :
    IsAchievableOptimalDisjointLRCLength q n d r δ ↔
      ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
        (C : TauCeti.LinearCode F (Fin n)),
          Fintype.card F = q ∧ C ≠ ⊥ ∧ HasDisjointMdsRepairGroups C r δ ∧
            (C : Set (Fin n → F)).hammingMinDist = d ∧
            d = TauCeti.localityBound n (Module.finrank F C) r δ :=
  Iff.rfl

/-- Maximum length `n_max(q, d, r, δ)` of a `q`-ary Singleton-optimal `(n, k, d; r, δ)` LRC
with disjoint MDS local repair groups (`0` if empty or unbounded). -/
noncomputable def maxOptimalDisjointLRCLength (q d r δ : ℕ) : ℕ :=
  sSup {n : ℕ | IsAchievableOptimalDisjointLRCLength q n d r δ}

/-- Defining equation for `maxOptimalDisjointLRCLength`. -/
theorem maxOptimalDisjointLRCLength_def (q d r δ : ℕ) :
    maxOptimalDisjointLRCLength q d r δ =
      sSup {n : ℕ | IsAchievableOptimalDisjointLRCLength q n d r δ} := by
  unfold maxOptimalDisjointLRCLength; rfl

/-- If every achievable length is at most `B`, then `maxOptimalDisjointLRCLength q d r δ ≤ B`. -/
theorem maxOptimalDisjointLRCLength_le_of_forall_le {q d r δ B : ℕ}
    (h : ∀ n, IsAchievableOptimalDisjointLRCLength q n d r δ → n ≤ B) :
    maxOptimalDisjointLRCLength q d r δ ≤ B :=
  maxOptimalDisjointLRCLength_def q d r δ ▸ csSup_le' h

/-- If `n` is achievable and the achievable set is bounded above, then
`n ≤ maxOptimalDisjointLRCLength q d r δ`. -/
theorem le_maxOptimalDisjointLRCLength_of_isAchievable {q n d r δ : ℕ}
    (hn : IsAchievableOptimalDisjointLRCLength q n d r δ)
    (hbdd : BddAbove {m : ℕ | IsAchievableOptimalDisjointLRCLength q m d r δ}) :
    n ≤ maxOptimalDisjointLRCLength q d r δ :=
  maxOptimalDisjointLRCLength_def q d r δ ▸ le_csSup hbdd hn

private lemma reindex_ne_bot {F ι κ : Type*} [Field F] {C : TauCeti.LinearCode F ι}
    (hC : C ≠ ⊥) (e : κ ≃ ι) : TauCeti.reindex C e ≠ ⊥ := fun hbot ↦ hC <| by
  have hre := congrArg (fun D ↦ TauCeti.reindex D e.symm) hbot
  rwa [TauCeti.reindex_reindex, Equiv.symm_trans_self, TauCeti.reindex_refl,
    TauCeti.reindex_bot] at hre

/-- Any optimal disjoint LRC on an arbitrary finite coordinate type `ι` over `F : Type` yields
`IsAchievableOptimalDisjointLRCLength q (Fintype.card ι) d r δ`. -/
theorem isAchievableOptimalDisjointLRCLength_of_fintype {F : Type} {ι : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Fintype ι] {C : TauCeti.LinearCode F ι} {q d r δ : ℕ}
    (hq : Fintype.card F = q) (hC : C ≠ ⊥) (hdisj : HasDisjointMdsRepairGroups C r δ)
    (hd : (C : Set (ι → F)).hammingMinDist = d)
    (hopt : d = TauCeti.localityBound (Fintype.card ι) (Module.finrank F C) r δ) :
    IsAchievableOptimalDisjointLRCLength q (Fintype.card ι) d r δ := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨F, inferInstance, inferInstance, inferInstance, TauCeti.reindex C e, hq,
    reindex_ne_bot hC e, (hasDisjointMdsRepairGroups_reindex_iff e).mpr hdisj, ?_, ?_⟩
  · rw [TauCeti.hammingMinDist_reindex]; exact hd
  · rw [TauCeti.finrank_reindex]; exact hopt

end MaxCodeLength

private def blkEmb {ι α : Type*} (i : ι) : α ↪ ι × α :=
  ⟨fun a ↦ (i, a), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩

@[simp] private lemma blkEmb_apply {ι α : Type*} (i : ι) (a : α) : blkEmb i a = (i, a) := rfl

private def blkVec {ℓ : ℕ} {α F : Type*} [Zero F] (i : Fin ℓ) (x : α → F) :
    Fin ℓ × α → F :=
  fun p ↦ if p.1 = i then x p.2 else 0

private lemma hammingNorm_sub_le {α F : Type*} [Fintype α] [DecidableEq F] [AddGroup F]
    (u v : α → F) : hammingNorm (u - v) ≤ hammingNorm u + hammingNorm v := by
  classical
  refine (Finset.card_le_card (t := Finset.univ.filter (u · ≠ 0) ∪
      Finset.univ.filter (v · ≠ 0)) fun q hq ↦ ?_).trans (Finset.card_union_le _ _)
  rw [Finset.mem_filter] at hq
  by_contra h; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    not_or, not_not, Pi.sub_apply] at h hq
  exact hq (by rw [h.1, h.2, sub_zero])

/-! ### 2. Lemma 3: Upper Bound on Block Count `ℓ` -/

section Lemma3

private lemma exists_local_codeword_exact_support {F : Type*} [Field F] [DecidableEq F]
    {δ r : ℕ} (hr : 1 ≤ r) (hδ : 2 ≤ δ) (Q : Matrix (Fin (δ - 1)) (Fin r) F)
    (hmds : TauCeti.IsMDS (localCheckBlock Q).checkedBy)
    (T : Finset (Fin (δ - 1) ⊕ Fin r)) (hT : T.card = δ) :
    ∃ x ∈ (localCheckBlock Q).checkedBy, x ≠ 0 ∧ ∀ s, x s ≠ 0 ↔ s ∈ T := by
  classical
  have hdim : Module.finrank F (localCheckBlock Q).checkedBy = r := by
    rw [Matrix.finrank_checkedBy, (linearIndependent_row_localCheckBlock Q).rank_matrix,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have hd_eq : ((localCheckBlock Q).checkedBy : Set (Fin (δ - 1) ⊕ Fin r → F)).hammingMinDist =
      δ := by
    have heq := hmds.hammingMinDist_eq
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hdim] at heq; omega
  let extT : (T → F) →ₗ[F] (Fin (δ - 1) ⊕ Fin r → F) :=
    ⟨⟨fun z s ↦ if h : s ∈ T then z ⟨s, h⟩ else 0,
        fun _ _ ↦ funext fun s ↦ by by_cases hs : s ∈ T <;> simp [hs]⟩,
      fun _ _ ↦ funext fun s ↦ by by_cases hs : s ∈ T <;> simp [hs]⟩
  let ψ : (T → F) →ₗ[F] (Fin (δ - 1) → F) := (localCheckBlock Q).mulVecLin.comp extT
  have hker_pos : 0 < Module.finrank F (LinearMap.ker ψ) := by
    have hrn := ψ.finrank_range_add_finrank_ker
    have hcod := Submodule.finrank_le (LinearMap.range ψ)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hT] at hrn
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hcod; omega
  have _ : Nontrivial (LinearMap.ker ψ) := Module.finrank_pos_iff.mp hker_pos
  obtain ⟨z, hz0⟩ := exists_ne (0 : LinearMap.ker ψ)
  let x : Fin (δ - 1) ⊕ Fin r → F := extT z
  have hx_mem : x ∈ (localCheckBlock Q).checkedBy :=
    Matrix.mem_checkedBy_iff.mpr (LinearMap.mem_ker.mp z.2)
  have hx_ne : x ≠ 0 := by
    obtain ⟨s, hs⟩ := Function.ne_iff.mp (Subtype.coe_ne_coe.mpr hz0)
    exact fun h0 ↦ hs (by simpa [x, extT, s.2] using congrFun h0 s.1)
  have hx_sub : Finset.univ.filter (fun s ↦ x s ≠ 0) ⊆ T := fun s hs ↦ by
    rw [Finset.mem_filter] at hs; by_contra hns; exact hs.2 (by simp [x, extT, hns])
  have hnorm_ge : δ ≤ hammingNorm x := le_of_eq_of_le hd_eq.symm
    (Set.hammingMinDist_le_hammingNorm (localCheckBlock Q).checkedBy.zero_mem hx_mem hx_ne)
  have hsupp_eq : Finset.univ.filter (fun s ↦ x s ≠ 0) = T :=
    Finset.eq_of_subset_of_card_le hx_sub (by simpa [hammingNorm, hT] using hnorm_ge)
  exact ⟨x, hx_mem, hx_ne, fun s ↦ by simpa using Finset.ext_iff.mp hsupp_eq s⟩

private lemma floor_sub_one_div_eq (q u c : ℕ) (hq : 1 ≤ q) :
    Nat.floor (((q : ℝ) ^ u - 1) / (((q : ℝ) - 1) * (c : ℝ))) =
      (q ^ u - 1) / ((q - 1) * c) := by
  rw [← Nat.floor_div_eq_div (K := ℝ) (q ^ u - 1) ((q - 1) * c)]
  congr 2 <;> [rw [Nat.cast_sub (Nat.one_le_pow u q hq), Nat.cast_pow, Nat.cast_one];
    rw [Nat.cast_mul, Nat.cast_sub hq, Nat.cast_one]]

/-- **Lemma 3 (, matrix-level)**: for `standardPCM Q V` with `[r + δ - 1, r, δ]`
MDS local blocks (`1 ≤ r`, `2 ≤ δ`) and global distance `≥ 2 * δ + 1`,
`ℓ * choose (r + δ - 1) δ ≤ (q ^ u - 1) / (q - 1)` and
`ℓ ≤ (q ^ u - 1) / ((q - 1) * choose (r + δ - 1) δ)`. -/
theorem lemma3_standardPCM_mul_choose_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ℓ δ r u : ℕ} (hr : 1 ≤ r) (hδ : 2 ≤ δ)
    (Q : Fin ℓ → Matrix (Fin (δ - 1)) (Fin r) F)
    (V : Fin ℓ → Matrix (Fin u) (Fin r) F)
    (hmds : ∀ i, TauCeti.IsMDS (localCheckBlock (Q i)).checkedBy)
    (hd : 2 * δ + 1 ≤
      ((standardPCM Q V).checkedBy : Set (Fin ℓ × (Fin (δ - 1) ⊕ Fin r) → F)).hammingMinDist) :
    ℓ * Nat.choose (r + δ - 1) δ ≤ (Fintype.card F ^ u - 1) / (Fintype.card F - 1) ∧
      ℓ ≤ (Fintype.card F ^ u - 1) /
        ((Fintype.card F - 1) * Nat.choose (r + δ - 1) δ) := by
  classical
  let α := Fin (δ - 1) ⊕ Fin r
  let SubT := {T : Finset α // T.card = δ}
  choose xOf hx_mem hx_ne hx_supp using
    fun (i : Fin ℓ) (T : SubT) ↦ exists_local_codeword_exact_support hr hδ (Q i) (hmds i) T.1 T.2
  let v : Fin ℓ × SubT → (Fin u → F) := fun p ↦ V p.1 *ᵥ (fun b ↦ xOf p.1 p.2 (Sum.inr b))
  have hblk_loc : ∀ i₀ T₀ (c₀ : F) j,
      localCheckBlock (Q j) *ᵥ (fun s ↦ (c₀ • blkVec i₀ (xOf i₀ T₀)) (j, s)) = 0 := by
    intro i₀ T₀ c₀ j; by_cases hj : j = i₀
    · subst hj; rw [show (fun s ↦ (c₀ • blkVec j (xOf j T₀)) (j, s)) = c₀ • xOf j T₀ from
        funext fun _ ↦ by simp [blkVec], Matrix.mulVec_smul,
        Matrix.mem_checkedBy_iff.mp (hx_mem j T₀), smul_zero]
    · rw [show (fun s ↦ (c₀ • blkVec i₀ (xOf i₀ T₀)) (j, s)) = 0 from
        funext fun _ ↦ by simp [blkVec, hj], Matrix.mulVec_zero]
  have hglob_sum : ∀ i₀ T₀ (c₀ : F), (∑ j : Fin ℓ, V j *ᵥ
      (fun b ↦ (c₀ • blkVec i₀ (xOf i₀ T₀)) (j, Sum.inr b))) = c₀ • v (i₀, T₀) := by
    intro i₀ T₀ c₀; rw [Finset.sum_eq_single i₀]
    · rw [show (fun b ↦ (c₀ • blkVec i₀ (xOf i₀ T₀)) (i₀, Sum.inr b)) = c₀ •
        (fun b ↦ xOf i₀ T₀ (Sum.inr b)) from funext fun _ ↦ by simp [blkVec], Matrix.mulVec_smul]
    · intro j _ hji; rw [show (fun b ↦ (c₀ • blkVec i₀ (xOf i₀ T₀)) (j, Sum.inr b)) = 0 from
        funext fun _ ↦ by simp [blkVec, hji], Matrix.mulVec_zero]
    · exact fun hi ↦ absurd (Finset.mem_univ i₀) hi
  have hcomb_mem : ∀ i₁ T₁ (c₁ : F) i₂ T₂ (c₂ : F), c₁ • v (i₁, T₁) = c₂ • v (i₂, T₂) →
      (c₁ • blkVec i₁ (xOf i₁ T₁) - c₂ • blkVec i₂ (xOf i₂ T₂)) ∈
        (standardPCM Q V).checkedBy := by
    intro i₁ T₁ c₁ i₂ T₂ c₂ hc
    rw [Matrix.mem_checkedBy_iff, mulVec_standardPCM_eq_zero_iff]
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [show (fun s ↦ (c₁ • blkVec i₁ (xOf i₁ T₁) - c₂ • blkVec i₂ (xOf i₂ T₂)) (j, s)) =
          (fun s ↦ (c₁ • blkVec i₁ (xOf i₁ T₁)) (j, s)) -
            (fun s ↦ (c₂ • blkVec i₂ (xOf i₂ T₂)) (j, s)) from rfl,
        Matrix.mulVec_sub, hblk_loc, hblk_loc, sub_zero]
    · rw [show (fun j ↦ V j *ᵥ (fun b ↦ (c₁ • blkVec i₁ (xOf i₁ T₁) -
          c₂ • blkVec i₂ (xOf i₂ T₂)) (j, Sum.inr b))) =
          fun j ↦ V j *ᵥ (fun b ↦ (c₁ • blkVec i₁ (xOf i₁ T₁)) (j, Sum.inr b)) -
            V j *ᵥ (fun b ↦ (c₂ • blkVec i₂ (xOf i₂ T₂)) (j, Sum.inr b)) from
          funext fun j ↦ Matrix.mulVec_sub _ _ _,
        Finset.sum_sub_distrib, hglob_sum, hglob_sum, hc, sub_self]
  have hnorm_smul_blk : ∀ (i : Fin ℓ) (T : SubT) (a : F),
      hammingNorm (a • blkVec i (xOf i T)) ≤ δ := fun i T a ↦ by
    have hsub : Finset.univ.filter (fun q : Fin ℓ × α ↦ (a • blkVec i (xOf i T)) q ≠ 0) ⊆
        T.1.map (blkEmb i) := by
      rintro ⟨j, s⟩ hjs; rw [Finset.mem_filter] at hjs
      by_cases hj : j = i
      · subst hj; exact Finset.mem_map.mpr
          ⟨s, (hx_supp _ _ _).mp (right_ne_zero_of_mul (by simpa [blkVec] using hjs.2)), rfl⟩
      · exact absurd (by simp [blkVec, hj]) hjs.2
    exact (Finset.card_le_card hsub).trans (by simp [T.2])
  have hv_ne : ∀ p : Fin ℓ × SubT, v p ≠ 0 := fun p hv0 ↦ by
    have hmem : blkVec p.1 (xOf p.1 p.2) ∈ (standardPCM Q V).checkedBy := by
      simpa using hcomb_mem p.1 p.2 1 p.1 p.2 0 (by simp [hv0])
    have hne : blkVec p.1 (xOf p.1 p.2) ≠ 0 := by
      obtain ⟨s, hs⟩ := Function.ne_iff.mp (hx_ne p.1 p.2)
      exact fun h0 ↦ hs (by simpa [blkVec] using congrFun h0 (p.1, s))
    have := by simpa using hnorm_smul_blk p.1 p.2 1
    have := Set.hammingMinDist_le_hammingNorm (standardPCM Q V).checkedBy.zero_mem hmem hne
    omega
  let f : (Fin ℓ × SubT) × Fˣ → {y : Fin u → F // y ≠ 0} :=
    fun q ↦ ⟨q.2.1 • v q.1, smul_ne_zero q.2.ne_zero (hv_ne q.1)⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨i₁, T₁⟩, a₁⟩ ⟨⟨i₂, T₂⟩, a₂⟩ hfa
    have hsmul : a₁.1 • v (i₁, T₁) = a₂.1 • v (i₂, T₂) := congrArg Subtype.val hfa
    have hp_eq : (i₁, T₁) = (i₂, T₂) := by
      by_contra hpne
      let w := a₁.1 • blkVec i₁ (xOf i₁ T₁) - a₂.1 • blkVec i₂ (xOf i₂ T₂)
      have hw_mem : w ∈ (standardPCM Q V).checkedBy := hcomb_mem i₁ T₁ a₁.1 i₂ T₂ a₂.1 hsmul
      have hw_ne : w ≠ 0 := by
        obtain ⟨s, hs1, hz2⟩ : ∃ s ∈ T₁.1, blkVec i₂ (xOf i₂ T₂) (i₁, s) = 0 := by
          by_cases hi : i₁ = i₂
          · subst hi
            have hTne : T₁.1 ≠ T₂.1 := fun h ↦ hpne (Prod.ext rfl (Subtype.ext h))
            obtain ⟨s, hs1, hs2⟩ := Finset.not_subset.mp fun hsub ↦
              hTne (Finset.eq_of_subset_of_card_le hsub (by rw [T₁.2, T₂.2]))
            exact ⟨s, hs1, by
              simp only [blkVec, ↓reduceIte]; by_contra hnz; exact hs2 ((hx_supp _ _ _).mp hnz)⟩
          · obtain ⟨s, hs1⟩ := Finset.card_pos.mp (by rw [T₁.2]; omega)
            exact ⟨s, hs1, by simp [blkVec, hi]⟩
        intro h0; have hw0 := congrFun h0 (i₁, s)
        dsimp only [w, Pi.sub_apply, Pi.smul_apply] at hw0; rw [hz2, smul_zero, sub_zero] at hw0
        simp only [blkVec, ↓reduceIte, smul_eq_mul, Pi.zero_apply] at hw0
        exact mul_ne_zero a₁.ne_zero ((hx_supp i₁ T₁ s).mpr hs1) hw0
      have hw_norm : hammingNorm w ≤ 2 * δ := (hammingNorm_sub_le _ _).trans
        (by have := hnorm_smul_blk i₁ T₁ a₁.1; have := hnorm_smul_blk i₂ T₂ a₂.1; omega)
      have hle := Set.hammingMinDist_le_hammingNorm
        (standardPCM Q V).checkedBy.zero_mem hw_mem hw_ne
      omega
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hp_eq
    have hsub0 : (a₁.1 - a₂.1) • v (i₁, T₁) = 0 := by rw [sub_smul, hsmul, sub_self]
    exact Prod.ext rfl <| Units.ext <| sub_eq_zero.mp <|
      (smul_eq_zero.mp hsub0).resolve_right (hv_ne _)
  have hcard_le := Fintype.card_le_of_injective f hf_inj
  have hcard_subT : Fintype.card SubT = Nat.choose (r + δ - 1) δ := by
    let eSub : SubT ≃ (Finset.univ : Finset α).powersetCard δ :=
      ⟨fun T ↦ ⟨T.1, Finset.mem_powersetCard_univ.mpr T.2⟩,
       fun T ↦ ⟨T.1, Finset.mem_powersetCard_univ.mp T.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.card_congr eSub, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; congr 1; omega
  have hcard_rhs : Fintype.card {y : Fin u → F // y ≠ 0} = Fintype.card F ^ u - 1 := by
    rw [Fintype.card_subtype_compl]; simp [Fintype.card_fin]
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, hcard_subT, Fintype.card_units,
    hcard_rhs] at hcard_le
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq1_pos : 0 < Fintype.card F - 1 := by omega
  have hch_pos : 0 < Nat.choose (r + δ - 1) δ := Nat.choose_pos (by omega)
  exact ⟨(Nat.le_div_iff_mul_le hq1_pos).mpr hcard_le,
    (Nat.le_div_iff_mul_le (Nat.mul_pos hq1_pos hch_pos)).mpr (by
      rw [mul_left_comm, mul_comm (Fintype.card F - 1)]; exact hcard_le)⟩

/-- **Lemma 3 (, code-level, `ℕ` division)**: for `C` with disjoint `(r, δ)` MDS
repair groups (`1 ≤ r`, `2 ≤ δ`) and distance `≥ 2 * δ + 1`,
`ℓ ≤ (q ^ u - 1) / ((q - 1) * choose (r + δ - 1) δ)` with `ℓ = n / (r + δ - 1)` and
`u = n - k - ℓ * (δ - 1)`. -/
theorem lemma3_card_le {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : TauCeti.LinearCode F ι} {r δ : ℕ} (hr : 1 ≤ r) (hδ : 2 ≤ δ)
    (hdisj : HasDisjointMdsRepairGroups C r δ)
    (hd : 2 * δ + 1 ≤ (C : Set (ι → F)).hammingMinDist) :
    let ℓ := Fintype.card ι / (r + δ - 1)
    let u := Fintype.card ι - Module.finrank F C - ℓ * (δ - 1)
    ℓ ≤ (Fintype.card F ^ u - 1) /
      ((Fintype.card F - 1) * Nat.choose (r + δ - 1) δ) := by
  obtain ⟨-, e, Q, V, -, hmds, hpc, -⟩ :=
    exists_standardPCM_of_hasDisjointMdsRepairGroups hr hδ hdisj
  rw [TauCeti.LinearCode.isParityCheckMatrix_def] at hpc
  exact (lemma3_standardPCM_mul_choose_le hr hδ Q V (fun i ↦ (hmds i).1)
    (by rw [hpc, TauCeti.hammingMinDist_reindex]; exact hd)).2

/-- **Lemma 3 (, code-level, `Nat.floor` over `ℝ`)**. -/
theorem lemma3_floor_le {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : TauCeti.LinearCode F ι} {r δ : ℕ} (hr : 1 ≤ r) (hδ : 2 ≤ δ)
    (hdisj : HasDisjointMdsRepairGroups C r δ)
    (hd : 2 * δ + 1 ≤ (C : Set (ι → F)).hammingMinDist) :
    let ℓ := Fintype.card ι / (r + δ - 1)
    let u := Fintype.card ι - Module.finrank F C - ℓ * (δ - 1)
    ℓ ≤ Nat.floor (((Fintype.card F : ℝ) ^ u - 1) /
      (((Fintype.card F : ℝ) - 1) * (Nat.choose (r + δ - 1) δ : ℝ))) := by
  dsimp only; rw [floor_sub_one_div_eq _ _ _ Fintype.card_pos]
  exact lemma3_card_le hr hδ hdisj hd

end Lemma3

/-! ### 3. Repaired Theorem 1 and Remark 1 -/

section Theorem1AndRemark1

private lemma length_le_of_lowerRowsParam_eq {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] {C : TauCeti.LinearCode F ι} {r δ u : ℕ} (hr : 1 ≤ r) (hδ : 2 ≤ δ) (hC : C ≠ ⊥)
    (hdisj : HasDisjointMdsRepairGroups C r δ)
    (hopt : (C : Set (ι → F)).hammingMinDist =
      TauCeti.localityBound (Fintype.card ι) (Module.finrank F C) r δ)
    (hd_ge : 2 * δ + 1 ≤ (C : Set (ι → F)).hammingMinDist)
    (hu : lowerRowsParam (C : Set (ι → F)).hammingMinDist r δ = u) :
    Fintype.card ι ≤ (r + δ - 1) * ((Fintype.card F ^ u - 1) /
      ((Fintype.card F - 1) * Nat.choose (r + δ - 1) δ)) := by
  have hlem1 := finrank_dual_eq_of_isOptimalInfoLocalCode hr (by omega : 1 ≤ δ) hdisj.dvd_card
    (TauCeti.isOptimalInfoLocalCode_iff.mpr
      ⟨hC, (hdisj.hasAllSymbolLocality (by omega)).hasInfoLocality, hopt⟩)
  have hℓ := lemma3_card_le hr hδ hdisj hd_ge; dsimp only at hℓ
  rw [show Fintype.card ι - Module.finrank F C - (Fintype.card ι / (r + δ - 1)) * (δ - 1) = u
    by omega] at hℓ
  obtain ⟨m, hm⟩ := hdisj.dvd_card
  exact (by rw [hm, Nat.mul_div_cancel_left _ (by omega)] :
    (r + δ - 1) * (Fintype.card ι / (r + δ - 1)) = Fintype.card ι) ▸ Nat.mul_le_mul_left _ hℓ

/-- **Repaired Theorem 1(i) (, `d = 2δ + 1`, `ℕ` division)**. -/
theorem theorem1_part1 {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : TauCeti.LinearCode F ι} {r δ : ℕ} (hr : 1 ≤ r) (hδ : 2 ≤ δ) (hC : C ≠ ⊥)
    (hdisj : HasDisjointMdsRepairGroups C r δ)
    (hopt : (C : Set (ι → F)).hammingMinDist =
      TauCeti.localityBound (Fintype.card ι) (Module.finrank F C) r δ)
    (hd : (C : Set (ι → F)).hammingMinDist = 2 * δ + 1) :
    let u := 2 * δ - ((δ + 1) / (r + δ - 1) + 1) * (δ - 1)
    Fintype.card ι ≤ (r + δ - 1) * ((Fintype.card F ^ u - 1) /
      ((Fintype.card F - 1) * Nat.choose (r + δ - 1) δ)) :=
  length_le_of_lowerRowsParam_eq hr hδ hC hdisj hopt (by omega)
    (hd ▸ lowerRowsParam_two_mul_add_one r δ (by omega))

/-- **Repaired Theorem 1(i) (, `d = 2δ + 1`, `Nat.floor` over `ℝ`)**. -/
theorem theorem1_part1_floor {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : TauCeti.LinearCode F ι} {r δ : ℕ} (hr : 1 ≤ r) (hδ : 2 ≤ δ) (hC : C ≠ ⊥)
    (hdisj : HasDisjointMdsRepairGroups C r δ)
    (hopt : (C : Set (ι → F)).hammingMinDist =
      TauCeti.localityBound (Fintype.card ι) (Module.finrank F C) r δ)
    (hd : (C : Set (ι → F)).hammingMinDist = 2 * δ + 1) :
    let u := 2 * δ - ((δ + 1) / (r + δ - 1) + 1) * (δ - 1)
    Fintype.card ι ≤ (r + δ - 1) * Nat.floor (((Fintype.card F : ℝ) ^ u - 1) /
      (((Fintype.card F : ℝ) - 1) * (Nat.choose (r + δ - 1) δ : ℝ))) := by
  dsimp only; rw [floor_sub_one_div_eq _ _ _ Fintype.card_pos]
  exact theorem1_part1 hr hδ hC hdisj hopt hd

/-- **Repaired Theorem 1(ii) (, `d = 2δ + 2`, `ℕ` division)**. -/
theorem theorem1_part2 {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : TauCeti.LinearCode F ι} {r δ : ℕ} (hr : 1 ≤ r) (hδ : 2 ≤ δ) (hC : C ≠ ⊥)
    (hdisj : HasDisjointMdsRepairGroups C r δ)
    (hopt : (C : Set (ι → F)).hammingMinDist =
      TauCeti.localityBound (Fintype.card ι) (Module.finrank F C) r δ)
    (hd : (C : Set (ι → F)).hammingMinDist = 2 * δ + 2) :
    let u := 2 * δ + 1 - ((δ + 2) / (r + δ - 1) + 1) * (δ - 1)
    Fintype.card ι ≤ (r + δ - 1) * ((Fintype.card F ^ u - 1) /
      ((Fintype.card F - 1) * Nat.choose (r + δ - 1) δ)) :=
  length_le_of_lowerRowsParam_eq hr hδ hC hdisj hopt (by omega)
    (hd ▸ lowerRowsParam_two_mul_add_two r δ (by omega))

/-- **Repaired Theorem 1(ii) (, `d = 2δ + 2`, `Nat.floor` over `ℝ`)**. -/
theorem theorem1_part2_floor {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : TauCeti.LinearCode F ι} {r δ : ℕ} (hr : 1 ≤ r) (hδ : 2 ≤ δ) (hC : C ≠ ⊥)
    (hdisj : HasDisjointMdsRepairGroups C r δ)
    (hopt : (C : Set (ι → F)).hammingMinDist =
      TauCeti.localityBound (Fintype.card ι) (Module.finrank F C) r δ)
    (hd : (C : Set (ι → F)).hammingMinDist = 2 * δ + 2) :
    let u := 2 * δ + 1 - ((δ + 2) / (r + δ - 1) + 1) * (δ - 1)
    Fintype.card ι ≤ (r + δ - 1) * Nat.floor (((Fintype.card F : ℝ) ^ u - 1) /
      (((Fintype.card F : ℝ) - 1) * (Nat.choose (r + δ - 1) δ : ℝ))) := by
  dsimp only; rw [floor_sub_one_div_eq _ _ _ Fintype.card_pos]
  exact theorem1_part2 hr hδ hC hdisj hopt hd

/-- **Repaired Theorem 1(iii) (, `d = 3δ`, `ℕ` division)**. -/
theorem theorem1_part3 {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : TauCeti.LinearCode F ι} {r δ : ℕ} (hr : 1 ≤ r) (hδ : 2 ≤ δ) (hC : C ≠ ⊥)
    (hdisj : HasDisjointMdsRepairGroups C r δ)
    (hopt : (C : Set (ι → F)).hammingMinDist =
      TauCeti.localityBound (Fintype.card ι) (Module.finrank F C) r δ)
    (hd : (C : Set (ι → F)).hammingMinDist = 3 * δ) :
    let u := 3 * δ - 1 - ((2 * δ) / (r + δ - 1) + 1) * (δ - 1)
    Fintype.card ι ≤ (r + δ - 1) * ((Fintype.card F ^ u - 1) /
      ((Fintype.card F - 1) * Nat.choose (r + δ - 1) δ)) :=
  length_le_of_lowerRowsParam_eq hr hδ hC hdisj hopt (by omega)
    (hd ▸ lowerRowsParam_three_mul r δ (by omega))

/-- **Repaired Theorem 1(iii) (, `d = 3δ`, `Nat.floor` over `ℝ`)**. -/
theorem theorem1_part3_floor {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : TauCeti.LinearCode F ι} {r δ : ℕ} (hr : 1 ≤ r) (hδ : 2 ≤ δ) (hC : C ≠ ⊥)
    (hdisj : HasDisjointMdsRepairGroups C r δ)
    (hopt : (C : Set (ι → F)).hammingMinDist =
      TauCeti.localityBound (Fintype.card ι) (Module.finrank F C) r δ)
    (hd : (C : Set (ι → F)).hammingMinDist = 3 * δ) :
    let u := 3 * δ - 1 - ((2 * δ) / (r + δ - 1) + 1) * (δ - 1)
    Fintype.card ι ≤ (r + δ - 1) * Nat.floor (((Fintype.card F : ℝ) ^ u - 1) /
      (((Fintype.card F : ℝ) - 1) * (Nat.choose (r + δ - 1) δ : ℝ))) := by
  dsimp only; rw [floor_sub_one_div_eq _ _ _ Fintype.card_pos]
  exact theorem1_part3 hr hδ hC hdisj hopt hd

/-- **Remark 1 (floor criterion)**: for `1 ≤ δ` and `1 ≤ d`, `2 * δ + 1 ≤ d ∧ d ≤ 3 * δ` holds
iff `(d - 1) / δ = 2`. -/
theorem remark1_floor_div_eq_two {d δ : ℕ} (hδ : 1 ≤ δ) (hd : 1 ≤ d) :
    (2 * δ + 1 ≤ d ∧ d ≤ 3 * δ) ↔ (d - 1) / δ = 2 :=
  ⟨fun ⟨h1, h2⟩ ↦ by
    have := (Nat.le_div_iff_mul_le hδ).mpr (by omega : 2 * δ ≤ d - 1)
    have := (Nat.div_lt_iff_lt_mul hδ).mpr (by omega : d - 1 < 3 * δ); omega,
   fun hdiv ↦ by
    have := (Nat.le_div_iff_mul_le hδ).mp (by omega : 2 ≤ (d - 1) / δ)
    have := (Nat.div_lt_iff_lt_mul hδ).mp (by omega : (d - 1) / δ < 3); omega⟩

/-- **Remark 1 (, `ℕ` division)**: Theorem 1's bound is always at least as tight as
`(r + δ - 1) * ⌊q ^ u / (r * (q - 1))⌋`, using `r ≤ Nat.choose (r + δ - 1) δ`. -/
theorem theorem1_le_cai_bound {q r δ u : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r) (hδ : 1 ≤ δ) :
    (r + δ - 1) * ((q ^ u - 1) / ((q - 1) * Nat.choose (r + δ - 1) δ)) ≤
      (r + δ - 1) * (q ^ u / (r * (q - 1))) := by
  have hr_le : r ≤ Nat.choose (r + δ - 1) δ := by
    have h1 : Nat.choose r (r - 1) = r := by rw [Nat.choose_symm hr, Nat.choose_one_right]
    have h2 := Nat.choose_le_choose (r - 1) (by omega : r ≤ r + δ - 1)
    rw [← Nat.choose_symm (by omega : r - 1 ≤ r + δ - 1),
      show r + δ - 1 - (r - 1) = δ by omega] at h2
    omega
  exact Nat.mul_le_mul_left _ <| (Nat.div_le_div_right (Nat.sub_le _ _)).trans
    (Nat.div_le_div_left (by rw [mul_comm r]; exact Nat.mul_le_mul_left _ hr_le)
      (Nat.mul_pos hr (by omega)))

/-- **Remark 1 (, `Nat.floor` over `ℝ`)**. -/
theorem theorem1_le_cai_bound_floor {q r δ u : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r) (hδ : 1 ≤ δ) :
    (r + δ - 1) * Nat.floor (((q : ℝ) ^ u - 1) /
      (((q : ℝ) - 1) * (Nat.choose (r + δ - 1) δ : ℝ))) ≤
      (r + δ - 1) * Nat.floor ((q : ℝ) ^ u / ((r : ℝ) * ((q : ℝ) - 1))) := by
  rw [floor_sub_one_div_eq _ _ _ (by omega : 1 ≤ q),
    show Nat.floor ((q : ℝ) ^ u / ((r : ℝ) * ((q : ℝ) - 1))) = q ^ u / (r * (q - 1)) by
      rw [← Nat.floor_div_eq_div (K := ℝ) (q ^ u) (r * (q - 1))]; congr 2
      · rw [Nat.cast_pow]
      · rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]]
  exact theorem1_le_cai_bound hq hr hδ

end Theorem1AndRemark1

/-! ### 4. Corollary 1: `r = 2` Bounds and Tightness -/

section Corollary1

/-- **Corollary 1(i) (upper bound, )**: when `r = 2`, `2 ≤ δ`, and `d = 2 * δ + 1`,
`n ≤ (δ + 1) * ((q + 1) / (δ + 1))` and `n ≤ q + 1`. -/
theorem corollary1_part1_upper {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : TauCeti.LinearCode F ι} {δ : ℕ} (hδ : 2 ≤ δ) (hC : C ≠ ⊥)
    (hdisj : HasDisjointMdsRepairGroups C 2 δ)
    (hopt : (C : Set (ι → F)).hammingMinDist =
      TauCeti.localityBound (Fintype.card ι) (Module.finrank F C) 2 δ)
    (hd : (C : Set (ι → F)).hammingMinDist = 2 * δ + 1) :
    Fintype.card ι ≤ (δ + 1) * ((Fintype.card F + 1) / (δ + 1)) ∧
      Fintype.card ι ≤ Fintype.card F + 1 := by
  have hthm := theorem1_part1 (hr := by omega) hδ hC hdisj hopt hd
  dsimp only at hthm
  have h2d : 2 + δ - 1 = δ + 1 := by omega
  have hu : 2 * δ - ((δ + 1) / (2 + δ - 1) + 1) * (δ - 1) = 2 := by
    rw [h2d, Nat.div_self (by omega)]; omega
  rw [hu, h2d, Nat.choose_succ_self_right] at hthm
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hqsq : Fintype.card F ^ 2 - 1 = (Fintype.card F - 1) * (Fintype.card F + 1) := by
    zify [show 1 ≤ Fintype.card F by omega, Nat.one_le_pow 2 _ (by omega : 1 ≤ Fintype.card F)]
    ring
  rw [hqsq, Nat.mul_div_mul_left (Fintype.card F + 1) (δ + 1)
    (by omega : 0 < Fintype.card F - 1)] at hthm
  exact ⟨hthm, hthm.trans (Nat.mul_div_le (Fintype.card F + 1) (δ + 1))⟩

private def projLineVec {F : Type*} [Field F] : Option F → (Fin 2 → F)
  | some a => ![a, 1]
  | none => ![1, 0]

private lemma projLineVec_dot_eq_zero_unique {F : Type*} [Field F] {u : Fin 2 → F}
    {p₁ p₂ : Option F} (hne : p₁ ≠ p₂) (h1 : u ⬝ᵥ projLineVec p₁ = 0)
    (h2 : u ⬝ᵥ projLineVec p₂ = 0) : u = 0 := by
  have hds : ∀ a, u ⬝ᵥ projLineVec (some a) = u 0 * a + u 1 := fun a ↦ by
    simp [projLineVec, dotProduct, Fin.sum_univ_two]
  have hdn : u ⬝ᵥ projLineVec none = u 0 := by simp [projLineVec, dotProduct, Fin.sum_univ_two]
  have hu01 : u 0 = 0 → u 1 = 0 → u = 0 := fun h0 h1' ↦ by ext i; fin_cases i <;> simp [h0, h1']
  rcases p₁ with _ | a <;> rcases p₂ with _ | b
  · exact absurd rfl hne
  · rw [hdn] at h1; rw [hds, h1, zero_mul, zero_add] at h2; exact hu01 h1 h2
  · rw [hdn] at h2; rw [hds, h2, zero_mul, zero_add] at h1; exact hu01 h2 h1
  · rw [hds] at h1 h2
    have hu0 : u 0 = 0 := (mul_eq_zero.mp (calc u 0 * (a - b)
        = (u 0 * a + u 1) - (u 0 * b + u 1) := by ring
      _ = 0 := by rw [h1, h2, sub_zero])).resolve_right
      (sub_ne_zero.mpr (fun h ↦ hne (congrArg some h)))
    exact hu01 hu0 (by simpa [hu0] using h1)

private lemma card_dot_projLineVec_ne_zero {F β : Type*} [Field F] [DecidableEq F] [Fintype β]
    {u : Fin 2 → F} (hu : u ≠ 0) {f : β → Option F} (hf : Function.Injective f) :
    Fintype.card β - 1 ≤ (Finset.univ.filter fun b : β ↦ u ⬝ᵥ projLineVec (f b) ≠ 0).card := by
  classical
  have hle1 : (Finset.univ.filter fun b : β ↦ u ⬝ᵥ projLineVec (f b) = 0).card ≤ 1 :=
    Finset.card_le_one.mpr fun b₁ hb₁ b₂ hb₂ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
      by_contra hne; exact hu (projLineVec_dot_eq_zero_unique (hf.ne hne) hb₁ hb₂)
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset β))
    (fun b ↦ u ⬝ᵥ projLineVec (f b) = 0)
  simp only [Finset.card_univ, ne_eq] at hpart ⊢; omega

private lemma le_hammingMinDist_of_linearCode {F ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] {C : TauCeti.LinearCode F ι} (hC : C ≠ ⊥) {d : ℕ}
    (hd : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x) :
    d ≤ (C : Set (ι → F)).hammingMinDist :=
  (Set.le_hammingMinDist_iff_hammingNorm
    (fun (h : C.toAddSubgroup = ⊥) ↦ hC (by ext x; exact AddSubgroup.ext_iff.mp h x))).mpr hd

private lemma injective_pairBlk {ℓ δ : ℕ} {i j : Fin ℓ} (hij : i ≠ j) :
    Function.Injective (fun p : Bool × Fin (δ + 1) ↦ (if p.1 then i else j, p.2)) := by
  rintro ⟨b₁, s₁⟩ ⟨b₂, s₂⟩ hge
  have hp := Prod.ext_iff.mp hge; cases b₁ <;> cases b₂ <;> simp_all [hij.symm]

/-- **Corollary 1(i) (explicit `q + 1` construction, )**: for any finite field `F` of
size `q`, `2 ≤ δ`, `(δ + 1) ∣ (q + 1)`, and `2 * (δ + 1) ≤ q + 1`, there exists an explicit
Singleton-optimal `(q + 1, 2 * ((q + 1) / (δ + 1) - 1), 2 * δ + 1; 2, δ)` LRC with disjoint
MDS local repair groups. -/
theorem corollary1_part1_achievable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {q δ : ℕ}
    (hq : Fintype.card F = q) (hδ : 2 ≤ δ) (hdvd : δ + 1 ∣ q + 1)
    (hle : 2 * (δ + 1) ≤ q + 1) :
    ∃ C : TauCeti.LinearCode F (Fin (q + 1)),
      C ≠ ⊥ ∧
      Module.finrank F C = 2 * ((q + 1) / (δ + 1) - 1) ∧
      HasDisjointMdsRepairGroups C 2 δ ∧
      (C : Set (Fin (q + 1) → F)).hammingMinDist = 2 * δ + 1 ∧
      2 * δ + 1 = TauCeti.localityBound (q + 1) (Module.finrank F C) 2 δ := by
  classical
  let ℓ : ℕ := (q + 1) / (δ + 1)
  have hq_mul : ℓ * (δ + 1) = q + 1 := Nat.div_mul_cancel hdvd
  have hℓ2 : 2 ≤ ℓ := Nat.le_of_mul_le_mul_right (hq_mul.symm ▸ hle) (by omega)
  let e : Fin ℓ × Fin (δ + 1) ≃ Option F := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_option, hq, hq_mul])
  let sumMap : (Fin ℓ → Fin 2 → F) →ₗ[F] (Fin 2 → F) :=
    ⟨⟨fun u ↦ ∑ i : Fin ℓ, u i, fun _ _ ↦ Finset.sum_add_distrib⟩,
      fun _ _ ↦ by simp [Finset.smul_sum]⟩
  let U : Submodule F (Fin ℓ → Fin 2 → F) := LinearMap.ker sumMap
  have hU_dim : Module.finrank F U = 2 * (ℓ - 1) := by
    have htop : LinearMap.range sumMap = ⊤ := eq_top_iff.mpr fun v _ ↦ ⟨Pi.single ⟨0, by omega⟩ v,
      by change ∑ i : Fin ℓ, Pi.single (⟨0, by omega⟩ : Fin ℓ) v i = v; simp⟩
    have hrn := sumMap.finrank_range_add_finrank_ker
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, smul_eq_mul] at hrn
    change 2 + Module.finrank F U = ℓ * 2 at hrn; omega
  let φ : (Fin ℓ → Fin 2 → F) →ₗ[F] (Fin ℓ × Fin (δ + 1) → F) :=
    ⟨⟨fun u p ↦ u p.1 ⬝ᵥ projLineVec (e p),
        fun u₁ u₂ ↦ funext fun p ↦ add_dotProduct (u₁ p.1) (u₂ p.1) _⟩,
      fun c u ↦ funext fun p ↦ by simp [smul_dotProduct]⟩
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    exact fun u hu ↦ funext fun i ↦ projLineVec_dot_eq_zero_unique
      (e.injective.ne (fun h ↦ by cases h))
      (congrFun hu (i, ⟨0, by omega⟩)) (congrFun hu (i, ⟨1, by omega⟩))
  let C₀ : TauCeti.LinearCode F (Fin ℓ × Fin (δ + 1)) := U.map φ
  have hC₀_dim : Module.finrank F C₀ = 2 * (ℓ - 1) := by
    rw [← (U.equivMapOfInjective φ hφ_inj).finrank_eq, hU_dim]
  have hC₀_ne : C₀ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hC₀_dim; omega
  let S : Fin ℓ → Finset (Fin ℓ × Fin (δ + 1)) := fun i ↦ Finset.univ.map (blkEmb i)
  have hS_mds : ∀ i : Fin ℓ,
      TauCeti.IsMDS (TauCeti.puncture C₀ (S i : Set (Fin ℓ × Fin (δ + 1)))) ∧
      Module.finrank F (TauCeti.puncture C₀ (S i : Set (Fin ℓ × Fin (δ + 1)))) = 2 := by
    intro i
    let eBlk : Fin (δ + 1) ≃ ↥(S i : Set (Fin ℓ × Fin (δ + 1))) :=
      ⟨fun s ↦ ⟨(i, s), Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨s, Finset.mem_univ s, rfl⟩)⟩,
       fun p ↦ p.1.2, fun _ ↦ rfl, fun p ↦ by
         rcases Finset.mem_map.mp (Finset.mem_coe.mp p.2) with ⟨s, _, hs⟩
         exact Subtype.ext (Prod.ext (by rw [← hs]; rfl) rfl)⟩
    let ψ : (Fin 2 → F) →ₗ[F] (Fin (δ + 1) → F) :=
      ⟨⟨fun v s ↦ v ⬝ᵥ projLineVec (e (i, s)), fun _ _ ↦ funext fun _ ↦ add_dotProduct _ _ _⟩,
        fun _ _ ↦ funext fun _ ↦ by simp [smul_dotProduct]⟩
    let D : TauCeti.LinearCode F (Fin (δ + 1)) := LinearMap.range ψ
    have hψ_inj : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]
      exact fun v hv ↦ projLineVec_dot_eq_zero_unique (e.injective.ne (fun h ↦ by cases h))
        (congrFun hv ⟨0, by omega⟩) (congrFun hv ⟨1, by omega⟩)
    have hre_eq :
        TauCeti.reindex (TauCeti.puncture C₀ (S i : Set (Fin ℓ × Fin (δ + 1)))) eBlk = D := by
      ext y; simp only [TauCeti.mem_reindex, TauCeti.mem_puncture]
      dsimp only [D]; rw [LinearMap.mem_range]
      constructor
      · rintro ⟨w, ⟨c, ⟨u, -, rfl⟩, hcw⟩, hwy⟩
        exact ⟨u i, funext fun s ↦ by rw [← hwy s, ← hcw (eBlk s)]; rfl⟩
      · rintro ⟨v, rfl⟩
        let j : Fin ℓ := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hij : j ≠ i := fun h ↦ by by_cases hi0 : i.1 = 0 <;> simp_all [j, Fin.ext_iff]
        let u : Fin ℓ → Fin 2 → F := fun k ↦ if k = i then v else if k = j then -v else 0
        refine ⟨(S i : Set _).domRestrict (φ u), ⟨φ u, ⟨u, ?_, rfl⟩, fun _ ↦ rfl⟩,
          fun s ↦ by simp [Set.domRestrict, eBlk, φ, ψ, u]⟩
        change u ∈ LinearMap.ker sumMap; rw [LinearMap.mem_ker]; change ∑ k : Fin ℓ, u k = 0
        rw [← Finset.sum_subset (Finset.subset_univ {i, j})
          (fun k _ hk ↦ by simp_all [u]), Finset.sum_pair hij.symm]; simp [u, hij]
    have hD_dim : Module.finrank F D = 2 := by
      rw [← (LinearEquiv.ofInjective ψ hψ_inj).finrank_eq, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin]
    have hD_ne : D ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hD_dim; omega
    have hD_dist_ge : δ ≤ (D : Set (Fin (δ + 1) → F)).hammingMinDist := by
      refine le_hammingMinDist_of_linearCode hD_ne fun y hy hy0 ↦ ?_
      rcases hy with ⟨v, rfl⟩
      have hv0 : v ≠ 0 := fun h ↦ hy0 (by rw [h, map_zero])
      have hcard := card_dot_projLineVec_ne_zero hv0
        (e.injective.comp (blkEmb (α := Fin (δ + 1)) i).injective)
      rw [Fintype.card_fin] at hcard; simpa [hammingNorm, ψ] using hcard
    have hD_dist_le := TauCeti.finrank_add_hammingMinDist_le_card_add_one hD_ne
    rw [hD_dim, Fintype.card_fin] at hD_dist_le
    exact ⟨(TauCeti.isMDS_reindex_iff _ eBlk).mp (hre_eq ▸
        (TauCeti.isMDS_iff_of_ne_bot hD_ne).mpr (by rw [hD_dim, Fintype.card_fin]; omega)),
      by rw [← TauCeti.finrank_reindex _ eBlk, hre_eq]; exact hD_dim⟩
  have hC₀_disj : HasDisjointMdsRepairGroups C₀ 2 δ := by
    rw [hasDisjointMdsRepairGroups_iff]
    refine ⟨ℓ, S, fun _ ↦ (by simp [S]; omega),
      fun i j hij ↦ Finset.disjoint_left.mpr fun p hpi hpj ↦ ?_,
      fun ⟨i, s⟩ ↦ ⟨i, Finset.mem_map.mpr ⟨s, Finset.mem_univ s, rfl⟩⟩, hS_mds⟩
    rcases Finset.mem_map.mp hpi with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hpj with ⟨_, _, hs₂⟩
    exact hij (Prod.ext_iff.mp hs₂).1.symm
  have hC₀_dist_ge : 2 * δ + 1 ≤ (C₀ : Set (Fin ℓ × Fin (δ + 1) → F)).hammingMinDist := by
    refine le_hammingMinDist_of_linearCode hC₀_ne fun c hc hc0 ↦ ?_
    rcases hc with ⟨u, huU, rfl⟩
    have hu0 : u ≠ 0 := fun h ↦ hc0 (by simp [h])
    let B : Finset (Fin ℓ) := Finset.univ.filter fun i ↦ u i ≠ 0
    have hsum_B : ∑ i ∈ B, u i = 0 := by
      rw [Finset.sum_subset (Finset.subset_univ B) fun k _ hk ↦ by simpa [B] using hk]
      exact LinearMap.mem_ker.mp huU
    have hB_ge2 : 2 ≤ B.card := by
      by_contra hlt
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : B.card ≤ 1) with h0 | h1
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
        exact hu0 (funext fun i ↦ not_not.mp (h0 (Finset.mem_univ i)))
      · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
        have hi0_mem : i₀ ∈ B := hi₀ ▸ Finset.mem_singleton_self i₀
        rw [hi₀, Finset.sum_singleton] at hsum_B
        exact (Finset.mem_filter.mp hi0_mem).2 hsum_B
    by_cases hB2 : B.card = 2
    · obtain ⟨i, j, hij, hBij⟩ := Finset.card_eq_two.mp hB2
      rw [hBij, Finset.sum_pair hij] at hsum_B
      have hi_mem : i ∈ B := hBij ▸ Finset.mem_insert_self i {j}
      have hui : u i ≠ 0 := (Finset.mem_filter.mp hi_mem).2
      have huj : u j = -u i := eq_neg_of_add_eq_zero_right hsum_B
      let g : Bool × Fin (δ + 1) → Fin ℓ × Fin (δ + 1) := fun (b, s) ↦ (if b then i else j, s)
      have hg_inj : Function.Injective g := injective_pairBlk hij
      have hcard := card_dot_projLineVec_ne_zero hui (e.injective.comp hg_inj)
      rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hcard
      let Tg := Finset.univ.filter fun p : Bool × Fin (δ + 1) ↦ u i ⬝ᵥ projLineVec (e (g p)) ≠ 0
      have hsub_img : Tg.image g ⊆
          Finset.univ.filter fun q : Fin ℓ × Fin (δ + 1) ↦ φ u q ≠ 0 := by
        intro q hq_mem; rcases Finset.mem_image.mp hq_mem with ⟨⟨b, s⟩, hbs, rfl⟩
        rw [Finset.mem_filter] at hbs ⊢; refine ⟨Finset.mem_univ _, ?_⟩
        cases b
        · change u j ⬝ᵥ projLineVec (e (j, s)) ≠ 0
          rw [huj, neg_dotProduct, neg_ne_zero]; exact hbs.2
        · exact hbs.2
      have hle_norm : Tg.card ≤ hammingNorm (φ u) :=
        (Finset.card_image_of_injective Tg hg_inj).symm.trans_le (Finset.card_le_card hsub_img)
      change 2 * (δ + 1) - 1 ≤ Tg.card at hcard; omega
    · have hB_ge3 : 3 ≤ B.card := by omega
      have hsum_wt : B.card * δ ≤ hammingNorm (φ u) := calc
        B.card * δ = ∑ _ ∈ B, δ := by simp
        _ ≤ ∑ i ∈ B, (Finset.univ.filter fun s : Fin (δ + 1) ↦ φ u (i, s) ≠ 0).card :=
            Finset.sum_le_sum fun i hiB ↦ by
              have hcard := card_dot_projLineVec_ne_zero (Finset.mem_filter.mp hiB).2
                (e.injective.comp (blkEmb (α := Fin (δ + 1)) i).injective)
              rw [Fintype.card_fin] at hcard; simpa [φ] using hcard
        _ ≤ ∑ i : Fin ℓ, (Finset.univ.filter fun s : Fin (δ + 1) ↦ φ u (i, s) ≠ 0).card :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ B)
        _ = hammingNorm (φ u) := by
            simp_rw [hammingNorm, Finset.card_filter, Fintype.sum_prod_type]
      have h3d : 3 * δ ≤ B.card * δ := Nat.mul_le_mul_right δ hB_ge3; omega
  have hloc_bound : TauCeti.localityBound (Fintype.card (Fin ℓ × Fin (δ + 1)))
      (Module.finrank F C₀) 2 δ = 2 * δ + 1 := by
    rw [TauCeti.localityBound_eq_nat_div _ _ (by omega : 1 ≤ 2), hC₀_dim, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, show (2 * (ℓ - 1) + 2 - 1) / 2 = ℓ - 1 by omega]
    obtain ⟨m, hm⟩ : ∃ m, ℓ = m + 2 := ⟨ℓ - 2, by omega⟩
    rw [hm, show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega]
    have h1 : 2 * (m + 1) ≤ (m + 2) * (δ + 1) := by nlinarith
    have h2 : m * (δ - 1) ≤ (m + 2) * (δ + 1) - 2 * (m + 1) + 1 := by
      have : m * (δ - 1) + 2 * (m + 1) ≤ (m + 2) * (δ + 1) + 1 := by
        zify [show 1 ≤ δ by omega]; nlinarith
      omega
    zify [show 1 ≤ δ by omega, h1, h2]; ring
  have hC₀_dist : (C₀ : Set (Fin ℓ × Fin (δ + 1) → F)).hammingMinDist = 2 * δ + 1 :=
    le_antisymm (hloc_bound ▸ TauCeti.hammingMinDist_le_localityBound_of_hasAllSymbolLocality
      hC₀_ne (by omega) (by omega) (hC₀_disj.hasAllSymbolLocality (by omega))) hC₀_dist_ge
  let eFin : Fin (q + 1) ≃ Fin ℓ × Fin (δ + 1) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hq_mul])
  let C : TauCeti.LinearCode F (Fin (q + 1)) := TauCeti.reindex C₀ eFin
  refine ⟨C, reindex_ne_bot hC₀_ne eFin, ?_, (hasDisjointMdsRepairGroups_reindex_iff eFin).mpr
    hC₀_disj, ?_, ?_⟩
  · rw [TauCeti.finrank_reindex, hC₀_dim]
  · rw [TauCeti.hammingMinDist_reindex, hC₀_dist]
  · rw [TauCeti.finrank_reindex, ← hloc_bound, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, hq_mul]

/-- `IsAchievableOptimalDisjointLRCLength` version of `corollary1_part1_achievable` for
`F : Type`. -/
theorem corollary1_part1_isAchievable {F : Type} [Field F] [Fintype F] {q δ : ℕ}
    (hq : Fintype.card F = q) (hδ : 2 ≤ δ) (hdvd : δ + 1 ∣ q + 1)
    (hle : 2 * (δ + 1) ≤ q + 1) :
    IsAchievableOptimalDisjointLRCLength q (q + 1) (2 * δ + 1) 2 δ := by
  classical
  obtain ⟨C, hC, -, hdisj, hd, hopt⟩ := corollary1_part1_achievable hq hδ hdvd hle
  simpa using isAchievableOptimalDisjointLRCLength_of_fintype hq hC hdisj hd (by simpa using hopt)

/-- **Corollary 1(i) (maximum length, )**: for any prime power `q`, `2 ≤ δ`,
`(δ + 1) ∣ (q + 1)`, and `2 * (δ + 1) ≤ q + 1`,
`maxOptimalDisjointLRCLength q (2 * δ + 1) 2 δ = q + 1`. -/
theorem corollary1_part1_max_eq {q δ : ℕ}
    (hq : ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = q) (hδ : 2 ≤ δ)
    (hdvd : δ + 1 ∣ q + 1) (hle : 2 * (δ + 1) ≤ q + 1) :
    maxOptimalDisjointLRCLength q (2 * δ + 1) 2 δ = q + 1 := by
  have hupper : ∀ n, IsAchievableOptimalDisjointLRCLength q n (2 * δ + 1) 2 δ → n ≤ q + 1 := by
    rintro n ⟨F, _, _, _, C, hFq, hC, hdisj, hd, hopt⟩
    simpa [hFq] using (corollary1_part1_upper hδ hC hdisj (hd.trans (by simpa using hopt)) hd).2
  obtain ⟨F, _, _, hFq⟩ := hq
  exact le_antisymm (maxOptimalDisjointLRCLength_le_of_forall_le hupper)
    (le_maxOptimalDisjointLRCLength_of_isAchievable
      (corollary1_part1_isAchievable hFq hδ hdvd hle) ⟨q + 1, hupper⟩)

/-- **Corollary 1(ii) (upper bound, , `ℕ` division)**: when `r = 2`, `2 ≤ δ`, and
`d = 2 * δ + 2`, `n ≤ (δ + 1) * ((q ^ 2 + q + 1) / (δ + 1))`. -/
theorem corollary1_part2_upper {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : TauCeti.LinearCode F ι} {δ : ℕ} (hδ : 2 ≤ δ) (hC : C ≠ ⊥)
    (hdisj : HasDisjointMdsRepairGroups C 2 δ)
    (hopt : (C : Set (ι → F)).hammingMinDist =
      TauCeti.localityBound (Fintype.card ι) (Module.finrank F C) 2 δ)
    (hd : (C : Set (ι → F)).hammingMinDist = 2 * δ + 2) :
    Fintype.card ι ≤ (δ + 1) * ((Fintype.card F ^ 2 + Fintype.card F + 1) / (δ + 1)) := by
  have hthm := theorem1_part2 (hr := by omega) hδ hC hdisj hopt hd; dsimp only at hthm
  have h2d : 2 + δ - 1 = δ + 1 := by omega
  have hdiv : (δ + 2) / (2 + δ - 1) = 1 := h2d ▸ Nat.div_eq_of_lt_le (by omega) (by omega)
  have hu : 2 * δ + 1 - ((δ + 2) / (2 + δ - 1) + 1) * (δ - 1) = 3 := by rw [hdiv]; omega
  rw [hu, h2d, Nat.choose_succ_self_right] at hthm
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hqcube : Fintype.card F ^ 3 - 1 =
      (Fintype.card F - 1) * (Fintype.card F ^ 2 + Fintype.card F + 1) := by
    zify [show 1 ≤ Fintype.card F by omega, Nat.one_le_pow 3 _ (by omega : 1 ≤ Fintype.card F)]
    ring
  rwa [hqcube, Nat.mul_div_mul_left _ (δ + 1) (by omega : 0 < Fintype.card F - 1)] at hthm

/-- **Corollary 1(ii) (upper bound, , `Nat.floor` over `ℝ`)**. -/
theorem corollary1_part2_upper_floor {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] {C : TauCeti.LinearCode F ι} {δ : ℕ} (hδ : 2 ≤ δ) (hC : C ≠ ⊥)
    (hdisj : HasDisjointMdsRepairGroups C 2 δ)
    (hopt : (C : Set (ι → F)).hammingMinDist =
      TauCeti.localityBound (Fintype.card ι) (Module.finrank F C) 2 δ)
    (hd : (C : Set (ι → F)).hammingMinDist = 2 * δ + 2) :
    Fintype.card ι ≤ (δ + 1) *
      Nat.floor (((Fintype.card F : ℝ) ^ 2 + (Fintype.card F : ℝ) + 1) / ((δ : ℝ) + 1)) := by
  rw [show Nat.floor (((Fintype.card F : ℝ) ^ 2 + (Fintype.card F : ℝ) + 1) / ((δ : ℝ) + 1)) =
      (Fintype.card F ^ 2 + Fintype.card F + 1) / (δ + 1) by
    rw [← Nat.floor_div_eq_div (K := ℝ)]; push_cast; rfl]
  exact corollary1_part2_upper hδ hC hdisj hopt hd

end Corollary1

end Papers.arxiv_2202_03301
