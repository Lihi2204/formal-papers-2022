module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magdalena Nowak, "Pointwise attractors
   which are not strict", arXiv:2206.03244, https://arxiv.org/abs/2206.03244. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03244.CantorFractal

/-!
# Commuting Cantor ALR-Map (`\label{aff}`, Theorem 5.1 `\label{thm_cantor}`, and Example 5.2)

This module formalizes the commuting Cantor ALR-map `cantorCommutingALR : C(ℝ, ℝ)` from
Section 5 of Magdalena Nowak, *Pointwise attractors which are not strict* (`arXiv:2206.03244v3`):

1. **Word maps and complementary middle-third intervals**:
   - `cantorWordMap n u` (`u : Fin n → Bool`) and affine formula `cantorWordMap_apply`.
   - `cantorGapInterval p = cantorWordMap p.1 p.2 '' Ioo (1 / 3) (2 / 3)`, pairwise disjointness
     (`pairwise_disjoint_cantorGapInterval`), disjointness from `cantorSet`, and finiteness of
     `{w ∈ ifsWordFamily W | ((w '' Icc 0 1) ∩ cantorGapInterval p).Nonempty}`.
2. **Piecewise-conjugated quadratic ALR-map `cantorCommutingALR`**:
   - Equals `x` on `cantorSet`, `w_p ∘ φ₀ ∘ w_p⁻¹` on each complementary interval
     `cantorGapInterval p`, `0` on `(-∞, 0]`, and `1` on `[1, ∞)`.
   - `fixedPoints_cantorCommutingALR`, `isALRMap_cantorCommutingALR`, and commutation on `[0, 1]`
     with both `cantorLeftMap` and `cantorRightMap` (`cantorCommutingALR_comm_left`,
     `cantorCommutingALR_comm_right`, equation `\label{aff}`).
3. **Theorem 5.1 and Example 5.2 on `[0, 1]` and `ℝ`**:
   - `subset_pointwiseBasin_insert_cantorCommutingALR_Icc`: for the unmodified `cantorIFS` on `ℝ`,
     `[0, 1] ⊆ pointwiseBasin (insert cantorCommutingALR cantorIFS) cantorSetCompact` and
     `cantorSetCompact` is not a strict attractor.
   - `exists_ifs_cantorSet_commuting_real`: for the clamped Cantor IFS
     `W_cl = cantorIFS.image (fun w ↦ w.comp unitIntervalClamp)`, `cantorSetCompact` is a
     pointwise, non-strict attractor of `(ℝ, insert cantorCommutingALR W_cl)` with global basin
     `Set.univ`.

## Main declarations

- `Papers.arxiv_2206_03244.cantorWordMap`,
  `Papers.arxiv_2206_03244.cantorGapInterval`,
  `Papers.arxiv_2206_03244.cantorGapMap`,
  `Papers.arxiv_2206_03244.cantorCommutingALR`,
  `Papers.arxiv_2206_03244.fixedPoints_cantorCommutingALR`,
  `Papers.arxiv_2206_03244.isALRMap_cantorCommutingALR`,
  `Papers.arxiv_2206_03244.subset_pointwiseBasin_insert_cantorCommutingALR_Icc`,
  `Papers.arxiv_2206_03244.exists_ifs_cantorSet_commuting_real`

## Source correspondence

- `arXiv:2206.03244v3`, Section 5, Equation `\label{aff}`, Theorem 5.1,
  and Example 5.2 on `\R`:
  - `cantorWordMap`, `cantorGapInterval`, `cantorCommutingALR`.
  - `subset_pointwiseBasin_insert_cantorCommutingALR_Icc`, `exists_ifs_cantorSet_commuting_real`.
-/

@[expose] public section

open Filter Function Metric Set Topology TopologicalSpace
open scoped NNReal OnePoint Topology

namespace Papers.arxiv_2206_03244

section CantorCommuting

/-- Composition word map `w_u` of length `n` indexed by `u : Fin n → Bool`, sending `false` to
`cantorLeftMap` and `true` to `cantorRightMap`. -/
noncomputable def cantorWordMap : (n : ℕ) → (Fin n → Bool) → C(ℝ, ℝ)
  | 0, _ => ContinuousMap.id ℝ
  | n + 1, u =>
    (if u 0 then cantorRightMap else cantorLeftMap).comp (cantorWordMap n (Fin.tail u))

@[simp] lemma cantorWordMap_zero (u : Fin 0 → Bool) :
    cantorWordMap 0 u = ContinuousMap.id ℝ := rfl

@[simp] lemma cantorWordMap_succ (n : ℕ) (u : Fin (n + 1) → Bool) :
    cantorWordMap (n + 1) u =
      (if u 0 then cantorRightMap else cantorLeftMap).comp (cantorWordMap n (Fin.tail u)) := rfl

/-- Affine formula `w_u(x) = w_u(0) + x / 3^n` for Cantor word maps. -/
lemma cantorWordMap_apply (n : ℕ) (u : Fin n → Bool) (x : ℝ) :
    cantorWordMap n u x = cantorWordMap n u 0 + x / (3 : ℝ) ^ n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [cantorWordMap_succ, ContinuousMap.comp_apply, ContinuousMap.comp_apply,
      ih (Fin.tail u) x, ih (Fin.tail u) 0]
    cases u 0 <;> simp only [Bool.false_eq_true, ↓reduceIte, cantorLeftMap_apply,
      cantorRightMap_apply, zero_div, add_zero, pow_succ] <;> ring

lemma cantorWordMap_zero_nonneg (n : ℕ) (u : Fin n → Bool) : 0 ≤ cantorWordMap n u 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 := ih (Fin.tail u); rw [cantorWordMap_succ, ContinuousMap.comp_apply]
    cases u 0 <;> simp only [Bool.false_eq_true, ↓reduceIte, cantorLeftMap_apply,
      cantorRightMap_apply] <;> linarith

lemma cantorWordMap_zero_add_pow_le_one (n : ℕ) (u : Fin n → Bool) :
    cantorWordMap n u 0 + 1 / (3 : ℝ) ^ n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih (Fin.tail u); rw [cantorWordMap_succ, ContinuousMap.comp_apply]
    cases u 0 <;> simp only [Bool.false_eq_true, ↓reduceIte, cantorLeftMap_apply,
      cantorRightMap_apply, pow_succ] <;> [skip; skip] <;> { ring_nf at h1 ⊢; linarith }

lemma cantorWordMap_mapsTo_Icc (n : ℕ) (u : Fin n → Bool) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    cantorWordMap n u x ∈ Icc (0 : ℝ) 1 := by
  rw [cantorWordMap_apply, mem_Icc]
  have h0 := cantorWordMap_zero_nonneg n u; have h1 := cantorWordMap_zero_add_pow_le_one n u
  have hpow : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hdiv0 := div_nonneg hx.1 hpow.le
  have hdiv1 := div_le_div_of_nonneg_right hx.2 hpow.le
  exact ⟨by linarith, by linarith⟩

lemma cantorWordMap_mem_cantorSet_of_mem (n : ℕ) (u : Fin n → Bool) {x : ℝ}
    (hx : x ∈ cantorSet) : cantorWordMap n u x ∈ cantorSet := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [cantorWordMap_succ, ContinuousMap.comp_apply]
    cases u 0
    · exact cantorLeftMap_mem_cantorSet (ih (Fin.tail u))
    · exact cantorRightMap_mem_cantorSet (ih (Fin.tail u))

/-- Equation `\label{aff}` (left contraction): `w_L ∘ w_u = w_{0 u}`. -/
lemma cantorLeftMap_comp_cantorWordMap (n : ℕ) (u : Fin n → Bool) :
    cantorLeftMap.comp (cantorWordMap n u) = cantorWordMap (n + 1) (Fin.cons false u) := rfl

/-- Equation `\label{aff}` (right contraction): `w_R ∘ w_u = w_{1 u}`. -/
lemma cantorRightMap_comp_cantorWordMap (n : ℕ) (u : Fin n → Bool) :
    cantorRightMap.comp (cantorWordMap n u) = cantorWordMap (n + 1) (Fin.cons true u) := rfl

/-- Complementary open middle-third interval `I_p = w_u((1/3, 2/3))` indexed by
`p = ⟨n, u⟩ : Σ n : ℕ, (Fin n → Bool)`. -/
noncomputable def cantorGapInterval (p : Σ n : ℕ, (Fin n → Bool)) : Set ℝ :=
  cantorWordMap p.1 p.2 '' Ioo (1 / 3 : ℝ) (2 / 3)

lemma cantorGapInterval_eq_Ioo (p : Σ n : ℕ, (Fin n → Bool)) :
    cantorGapInterval p =
      Ioo (cantorWordMap p.1 p.2 0 + 1 / (3 : ℝ) ^ (p.1 + 1))
        (cantorWordMap p.1 p.2 0 + 2 / (3 : ℝ) ^ (p.1 + 1)) := by
  have hpow : (0 : ℝ) < (3 : ℝ) ^ p.1 := by positivity
  ext y; simp only [cantorGapInterval, mem_image, mem_Ioo]
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    rw [cantorWordMap_apply p.1 p.2 t, pow_succ]
    have h1 : 1 / ((3 : ℝ) ^ p.1 * 3) < t / (3 : ℝ) ^ p.1 := by
      rw [div_lt_div_iff₀ (by positivity) hpow]; nlinarith
    have h2 : t / (3 : ℝ) ^ p.1 < 2 / ((3 : ℝ) ^ p.1 * 3) := by
      rw [div_lt_div_iff₀ hpow (by positivity)]; nlinarith
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hy1, hy2⟩
    refine ⟨(y - cantorWordMap p.1 p.2 0) * (3 : ℝ) ^ p.1, ⟨?_, ?_⟩, ?_⟩
    · rw [pow_succ] at hy1
      have h1 : 1 / ((3 : ℝ) ^ p.1 * 3) < y - cantorWordMap p.1 p.2 0 := by linarith
      rw [div_lt_iff₀ (by positivity)] at h1; linarith
    · rw [pow_succ] at hy2
      have h2 : y - cantorWordMap p.1 p.2 0 < 2 / ((3 : ℝ) ^ p.1 * 3) := by linarith
      rw [lt_div_iff₀ (by positivity)] at h2; linarith
    · rw [cantorWordMap_apply p.1 p.2, mul_div_cancel_right₀ _ hpow.ne']; ring

lemma isOpen_cantorGapInterval (p : Σ n : ℕ, (Fin n → Bool)) :
    IsOpen (cantorGapInterval p) := by
  rw [cantorGapInterval_eq_Ioo]; exact isOpen_Ioo

lemma cantorGapInterval_subset_Ioo_zero_one (p : Σ n : ℕ, (Fin n → Bool)) :
    cantorGapInterval p ⊆ Ioo (0 : ℝ) 1 := by
  rw [cantorGapInterval_eq_Ioo]; intro y hy; rw [mem_Ioo] at hy ⊢
  have h0 := cantorWordMap_zero_nonneg p.1 p.2; have h1 := cantorWordMap_zero_add_pow_le_one p.1 p.2
  have hpos1 : (0 : ℝ) < 1 / (3 : ℝ) ^ (p.1 + 1) := by positivity
  have hlt_pow : 2 / (3 : ℝ) ^ (p.1 + 1) < 1 / (3 : ℝ) ^ p.1 := by
    rw [pow_succ, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hpow : (0 : ℝ) < (3 : ℝ) ^ p.1 := by positivity
    linarith
  exact ⟨by linarith, by linarith⟩

lemma cantorGapInterval_subset_Icc_zero_one (p : Σ n : ℕ, (Fin n → Bool)) :
    cantorGapInterval p ⊆ Icc (0 : ℝ) 1 :=
  (cantorGapInterval_subset_Ioo_zero_one p).trans Ioo_subset_Icc_self

lemma cantorGapInterval_disjoint_cantorSet (p : Σ n : ℕ, (Fin n → Bool)) :
    Disjoint (cantorGapInterval p) cantorSet := by
  rcases p with ⟨n, u⟩
  induction n with
  | zero => simpa [cantorGapInterval] using cantorSet_disjoint_Ioo
  | succ n ih =>
    rw [Set.disjoint_left]; intro y hyG hyC
    rw [cantorGapInterval, cantorWordMap_succ, ContinuousMap.coe_comp, image_comp] at hyG
    obtain ⟨z, hzG, rfl⟩ := hyG
    have hz01 := cantorGapInterval_subset_Ioo_zero_one ⟨n, Fin.tail u⟩ hzG; rw [mem_Ioo] at hz01
    rw [← ifsSetOp_cantorIFS_cantorSet, mem_ifsSetOp_iff] at hyC
    classical
    obtain ⟨g, hg, c, hcC, hgc⟩ := hyC
    have hc01 := cantorSet_subset_Icc hcC; rw [mem_Icc] at hc01
    rw [mem_cantorIFS_iff] at hg
    cases hu0 : u 0 <;> rcases hg with rfl | rfl <;>
      simp only [hu0, Bool.false_eq_true, ↓reduceIte, cantorLeftMap_apply,
        cantorRightMap_apply] at hgc <;>
      first
      | linarith
      | exact (Set.disjoint_left.mp (ih (Fin.tail u))) hzG ((by linarith : z = c) ▸ hcC)

private lemma cantor_step_eq_imp {b₁ b₂ : Bool} {z₁ z₂ : ℝ} (hz₁ : z₁ ∈ Icc (0 : ℝ) 1)
    (hz₂ : z₂ ∈ Ioo (0 : ℝ) 1)
    (heq : (if b₂ then cantorRightMap else cantorLeftMap) z₂ =
      (if b₁ then cantorRightMap else cantorLeftMap) z₁) : b₁ = b₂ ∧ z₁ = z₂ := by
  rw [mem_Icc] at hz₁; rw [mem_Ioo] at hz₂
  cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte,
    cantorLeftMap_apply, cantorRightMap_apply] at heq <;>
    constructor <;> first | rfl | linarith

lemma pairwise_disjoint_cantorGapInterval : Pairwise (Disjoint on cantorGapInterval) := by
  intro p q hpq; rw [Function.onFun, Set.disjoint_left]; intro y hyp hyq; apply hpq
  rcases p with ⟨n, u⟩; rcases q with ⟨m, v⟩
  induction n generalizing y m v with
  | zero =>
    have hy0 : y ∈ Ioo (1 / 3 : ℝ) (2 / 3) := by simpa [cantorGapInterval] using hyp
    rw [mem_Ioo] at hy0
    cases m with
    | zero => exact congrArg (Sigma.mk 0) (Subsingleton.elim u v)
    | succ m =>
      rw [cantorGapInterval, cantorWordMap_succ, ContinuousMap.coe_comp, image_comp] at hyq
      obtain ⟨z, hz, rfl⟩ := hyq
      have hz01 := cantorGapInterval_subset_Ioo_zero_one ⟨m, Fin.tail v⟩ hz; rw [mem_Ioo] at hz01
      cases hv0 : v 0 <;> simp only [hv0, Bool.false_eq_true, ↓reduceIte,
        cantorLeftMap_apply, cantorRightMap_apply] at hy0 <;> linarith
  | succ n ih =>
    cases m with
    | zero =>
      have hy0 : y ∈ Ioo (1 / 3 : ℝ) (2 / 3) := by simpa [cantorGapInterval] using hyq
      rw [mem_Ioo] at hy0
      rw [cantorGapInterval, cantorWordMap_succ, ContinuousMap.coe_comp, image_comp] at hyp
      obtain ⟨z, hz, rfl⟩ := hyp
      have hz01 := cantorGapInterval_subset_Ioo_zero_one ⟨n, Fin.tail u⟩ hz; rw [mem_Ioo] at hz01
      cases hu0 : u 0 <;> simp only [hu0, Bool.false_eq_true, ↓reduceIte,
        cantorLeftMap_apply, cantorRightMap_apply] at hy0 <;> linarith
    | succ m =>
      rw [cantorGapInterval, cantorWordMap_succ, ContinuousMap.coe_comp, image_comp] at hyp hyq
      obtain ⟨z₁, hz₁, rfl⟩ := hyp; obtain ⟨z₂, hz₂, h_eq⟩ := hyq
      obtain ⟨hb, hz_eq⟩ := cantor_step_eq_imp
        (cantorGapInterval_subset_Icc_zero_one ⟨n, Fin.tail u⟩ hz₁)
        (cantorGapInterval_subset_Ioo_zero_one ⟨m, Fin.tail v⟩ hz₂) h_eq
      have hrec := ih (Fin.tail u) (m := m) (v := Fin.tail v) hz₁ (hz_eq ▸ hz₂)
      by_cases htail : (⟨n, Fin.tail u⟩ : Σ k, Fin k → Bool) = ⟨m, Fin.tail v⟩
      · obtain ⟨rfl, htail'⟩ := Sigma.mk.inj_iff.mp htail
        have htail_eq : Fin.tail u = Fin.tail v := eq_of_heq htail'
        change u 0 = v 0 at hb
        rw [← Fin.cons_self_tail u, ← Fin.cons_self_tail v, hb, htail_eq]
      · exact absurd (hrec htail) htail

private lemma Icc_subset_iUnion_cantorWordMap_or_gap (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (∃ u : Fin n → Bool, x ∈ cantorWordMap n u '' Icc (0 : ℝ) 1) ∨
      ∃ (k : ℕ) (v : Fin k → Bool), k < n ∧ x ∈ cantorGapInterval ⟨k, v⟩ := by
  induction n generalizing x with
  | zero => exact Or.inl ⟨Fin.elim0, ⟨x, hx, rfl⟩⟩
  | succ n ih =>
    rw [mem_Icc] at hx
    by_cases hle : x ≤ 1 / 3
    · rcases @ih (3 * x) ⟨by linarith, by linarith⟩ with ⟨u, t, ht, htu⟩ | ⟨k, v, hk, hkv⟩
      · refine Or.inl ⟨Fin.cons false u, t, ht, ?_⟩
        rw [← cantorLeftMap_comp_cantorWordMap, ContinuousMap.comp_apply,
          cantorLeftMap_apply, htu]; ring
      · refine Or.inr ⟨k + 1, Fin.cons false v, Nat.succ_lt_succ hk, ?_⟩
        rw [cantorGapInterval, ← cantorLeftMap_comp_cantorWordMap, ContinuousMap.coe_comp,
          image_comp]
        exact ⟨3 * x, hkv, by simp [cantorLeftMap_apply]⟩
    · by_cases hge : 2 / 3 ≤ x
      · rcases @ih (3 * x - 2) ⟨by linarith, by linarith⟩ with ⟨u, t, ht, htu⟩ | ⟨k, v, hk, hkv⟩
        · refine Or.inl ⟨Fin.cons true u, t, ht, ?_⟩
          rw [← cantorRightMap_comp_cantorWordMap, ContinuousMap.comp_apply,
            cantorRightMap_apply, htu]; ring
        · refine Or.inr ⟨k + 1, Fin.cons true v, Nat.succ_lt_succ hk, ?_⟩
          rw [cantorGapInterval, ← cantorRightMap_comp_cantorWordMap, ContinuousMap.coe_comp,
            image_comp]
          exact ⟨3 * x - 2, hkv, by simp [cantorRightMap_apply]⟩
      · refine Or.inr ⟨0, Fin.elim0, Nat.zero_lt_succ n, ?_⟩
        rw [cantorGapInterval, cantorWordMap_zero, ContinuousMap.coe_id, image_id, mem_Ioo]
        exact ⟨not_le.mp hle, not_le.mp hge⟩

lemma Icc_sdiff_cantorSet_subset_iUnion_cantorGapInterval :
    Icc (0 : ℝ) 1 \ cantorSet ⊆ ⋃ p, cantorGapInterval p := by
  intro x ⟨hx01, hxC⟩
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp cantorSetCompact.isCompact.isClosed.isOpen_compl x hxC
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 3 : ℝ) < 1)
  rcases Icc_subset_iUnion_cantorWordMap_or_gap n hx01 with ⟨u, t, ht, rfl⟩ | ⟨k, v, _, hkv⟩
  · exfalso
    have hcC := cantorWordMap_mem_cantorSet_of_mem n u zero_mem_cantorSet
    have hdist : dist (cantorWordMap n u t) (cantorWordMap n u 0) < ε := by
      rw [Real.dist_eq, cantorWordMap_apply, cantorWordMap_apply, zero_div, add_zero,
        add_sub_cancel_left]
      have hpow : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
      rw [abs_of_nonneg (div_nonneg ht.1 hpow.le)]
      have hle := div_le_div_of_nonneg_right ht.2 hpow.le
      rw [← one_div_pow] at hle; linarith
    exact hball (by rwa [Metric.mem_ball, dist_comm]) hcC
  · exact mem_iUnion.mpr ⟨⟨k, v⟩, hkv⟩

private lemma cantorWordMap_Icc_disjoint_cantorGapInterval_of_lt {n k : ℕ} (hnk : n < k)
    (u : Fin k → Bool) (v : Fin n → Bool) :
    Disjoint (cantorWordMap k u '' Icc (0 : ℝ) 1) (cantorGapInterval ⟨n, v⟩) := by
  induction n generalizing k u with
  | zero =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Set.disjoint_left]; intro y hyw hyg
    have hyg0 : 1 / 3 < y ∧ y < 2 / 3 := by simpa [cantorGapInterval] using hyg
    rw [cantorWordMap_succ, ContinuousMap.coe_comp, image_comp] at hyw
    obtain ⟨z, ⟨t, ht, rfl⟩, rfl⟩ := hyw
    have hz01 := cantorWordMap_mapsTo_Icc k' (Fin.tail u) ht; rw [mem_Icc] at hz01
    cases hu0 : u 0 <;> rw [hu0] at hyg0 <;> simp only [Bool.false_eq_true, ↓reduceIte,
      cantorLeftMap_apply, cantorRightMap_apply] at hyg0 <;> linarith
  | succ n ih =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Set.disjoint_left]; intro y hyw hyg
    rw [cantorWordMap_succ, ContinuousMap.coe_comp, image_comp] at hyw
    rw [cantorGapInterval, cantorWordMap_succ, ContinuousMap.coe_comp, image_comp] at hyg
    obtain ⟨z₁, ⟨t, ht, rfl⟩, rfl⟩ := hyw; obtain ⟨z₂, hz₂, h_eq⟩ := hyg
    obtain ⟨_, hz_eq⟩ := cantor_step_eq_imp (cantorWordMap_mapsTo_Icc k' (Fin.tail u) ht)
      (cantorGapInterval_subset_Ioo_zero_one ⟨n, Fin.tail v⟩ hz₂) h_eq
    exact (Set.disjoint_left.mp (ih (by omega) (Fin.tail u) (Fin.tail v)))
      ⟨t, ht, rfl⟩ (hz_eq ▸ hz₂)

private lemma finite_ifsWordFamily_inter_gap_of_agree {W : Finset C(ℝ, ℝ)}
    (hW : ∀ f ∈ W, (∀ x ∈ Icc (0 : ℝ) 1, f x = cantorLeftMap x) ∨
      (∀ x ∈ Icc (0 : ℝ) 1, f x = cantorRightMap x))
    (p : Σ n : ℕ, (Fin n → Bool)) :
    let _ := Classical.decEq C(ℝ, ℝ)
    {w ∈ ifsWordFamily W | ((w '' Icc 0 1) ∩ cantorGapInterval p).Nonempty}.Finite := by
  classical
  intro _
  have hsub_word : ∀ (k : ℕ) (w : C(ℝ, ℝ)), w ∈ ifsComposePow W k →
      ∃ u : Fin k → Bool, w '' Icc (0 : ℝ) 1 ⊆ cantorWordMap k u '' Icc (0 : ℝ) 1 := by
    intro k; induction k with
    | zero =>
      intro w hw; rw [ifsComposePow_zero, Finset.mem_singleton] at hw; subst hw
      exact ⟨Fin.elim0, by simp⟩
    | succ k ih =>
      intro w hw; rw [mem_ifsComposePow_succ_left_iff] at hw
      obtain ⟨f, hf, g, hg, rfl⟩ := hw; obtain ⟨u, hu⟩ := ih g hg
      have hg01 : g '' Icc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := hu.trans (by
        rintro _ ⟨t, ht, rfl⟩; exact cantorWordMap_mapsTo_Icc k u ht)
      rcases hW f hf with hfl | hfr
      · refine ⟨Fin.cons false u, ?_⟩
        rw [← cantorLeftMap_comp_cantorWordMap, ContinuousMap.coe_comp,
          ContinuousMap.coe_comp, image_comp, image_comp]
        rintro _ ⟨z, hz, rfl⟩; rw [hfl z (hg01 hz)]; exact mem_image_of_mem _ (hu hz)
      · refine ⟨Fin.cons true u, ?_⟩
        rw [← cantorRightMap_comp_cantorWordMap, ContinuousMap.coe_comp,
          ContinuousMap.coe_comp, image_comp, image_comp]
        rintro _ ⟨z, hz, rfl⟩; rw [hfr z (hg01 hz)]; exact mem_image_of_mem _ (hu hz)
  refine ((Finset.finite_toSet (Finset.range (p.1 + 1))).biUnion fun k _ ↦
    Finset.finite_toSet (ifsComposePow W k)).subset ?_
  rintro w ⟨hw_fam, y, hyw, hyp⟩
  obtain ⟨k, hwk⟩ := mem_ifsWordFamily_iff.mp hw_fam
  refine mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr ?_, hwk⟩
  by_contra hnot
  obtain ⟨u, hu⟩ := hsub_word k w hwk
  exact (Set.disjoint_left.mp
    (cantorWordMap_Icc_disjoint_cantorGapInterval_of_lt (by omega) u p.2)) (hu hyw) hyp

lemma finite_ifsWordFamily_cantorIFS_inter_gap (p : Σ n : ℕ, (Fin n → Bool)) :
    let _ := Classical.decEq C(ℝ, ℝ)
    {w ∈ ifsWordFamily cantorIFS | ((w '' Icc 0 1) ∩ cantorGapInterval p).Nonempty}.Finite := by
  classical
  refine finite_ifsWordFamily_inter_gap_of_agree (fun f hf ↦ ?_) p
  rw [mem_cantorIFS_iff] at hf
  rcases hf with rfl | rfl
  · exact Or.inl fun _ _ ↦ rfl
  · exact Or.inr fun _ _ ↦ rfl

lemma finite_ifsWordFamily_clamped_inter_gap (p : Σ n : ℕ, (Fin n → Bool)) :
    let _ := Classical.decEq C(ℝ, ℝ)
    let W_cl : Finset C(ℝ, ℝ) := cantorIFS.image (fun w ↦ w.comp unitIntervalClamp)
    {w ∈ ifsWordFamily W_cl | ((w '' Icc 0 1) ∩ cantorGapInterval p).Nonempty}.Finite := by
  classical
  refine finite_ifsWordFamily_inter_gap_of_agree (fun f hf ↦ ?_) p
  rw [Finset.mem_image] at hf; obtain ⟨w, hw, rfl⟩ := hf
  rw [mem_cantorIFS_iff] at hw
  rcases hw with rfl | rfl
  · exact Or.inl fun _ hx ↦ by simp [unitIntervalClamp_eq_self hx]
  · exact Or.inr fun _ hx ↦ by simp [unitIntervalClamp_eq_self hx]

/-- Quadratic gap map `w_p ∘ φ₀ ∘ w_p⁻¹` on `ℝ` for the complementary interval `p = ⟨n, u⟩`. -/
noncomputable def cantorGapMap (p : Σ n : ℕ, (Fin n → Bool)) (x : ℝ) : ℝ :=
  cantorWordMap p.1 p.2 0 + 1 / (3 : ℝ) ^ (p.1 + 1) +
    (3 : ℝ) ^ (p.1 + 1) * (x - (cantorWordMap p.1 p.2 0 + 1 / (3 : ℝ) ^ (p.1 + 1))) ^ 2

private lemma continuousAt_cantorGapMap (p : Σ n : ℕ, (Fin n → Bool)) (x : ℝ) :
    ContinuousAt (cantorGapMap p) x := by
  change ContinuousAt (fun z ↦ cantorWordMap p.1 p.2 0 + 1 / (3 : ℝ) ^ (p.1 + 1) +
    (3 : ℝ) ^ (p.1 + 1) * (z - (cantorWordMap p.1 p.2 0 + 1 / (3 : ℝ) ^ (p.1 + 1))) ^ 2) x
  fun_prop

private lemma cantorGapMap_conj (p : Σ n : ℕ, (Fin n → Bool)) (t : ℝ) :
    cantorGapMap p (cantorWordMap p.1 p.2 t) =
      cantorWordMap p.1 p.2 (3 * (t - 1 / 3) ^ 2 + 1 / 3) := by
  have hpow : (3 : ℝ) ^ p.1 ≠ 0 := by positivity
  rw [cantorWordMap_apply p.1 p.2 t, cantorWordMap_apply p.1 p.2 (3 * (t - 1 / 3) ^ 2 + 1 / 3)]
  dsimp only [cantorGapMap]; rw [pow_succ]; field_simp [hpow]; ring

private lemma cantorGapMap_mem_gap {p : Σ n : ℕ, (Fin n → Bool)} {x : ℝ}
    (hx : x ∈ cantorGapInterval p) : cantorGapMap p x ∈ cantorGapInterval p := by
  obtain ⟨t, ht, rfl⟩ := hx
  rw [cantorGapMap_conj]; rw [mem_Ioo] at ht
  exact ⟨3 * (t - 1 / 3) ^ 2 + 1 / 3, ⟨by nlinarith, by nlinarith⟩, rfl⟩

private lemma cantorGapMap_image_gap (p : Σ n : ℕ, (Fin n → Bool)) :
    cantorGapMap p '' cantorGapInterval p = cantorGapInterval p := by
  ext y; refine ⟨by rintro ⟨x, hx, rfl⟩; exact cantorGapMap_mem_gap hx, ?_⟩
  rintro ⟨s, hs, rfl⟩; rw [mem_Ioo] at hs
  have hs1 : 0 < (s - 1 / 3) / 3 := by linarith
  let t : ℝ := 1 / 3 + Real.sqrt ((s - 1 / 3) / 3)
  have ht_mem : t ∈ Ioo (1 / 3 : ℝ) (2 / 3) := by
    have hsq : Real.sqrt ((s - 1 / 3) / 3) < 1 / 3 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
    exact ⟨by dsimp [t]; linarith [Real.sqrt_pos.mpr hs1], by dsimp [t]; linarith⟩
  refine ⟨cantorWordMap p.1 p.2 t, ⟨t, ht_mem, rfl⟩, ?_⟩
  rw [cantorGapMap_conj]; congr 1; dsimp [t]
  rw [add_sub_cancel_left, Real.sq_sqrt (le_of_lt hs1)]; ring

private lemma cantorGapMap_comm_left (p : Σ n : ℕ, (Fin n → Bool)) (x : ℝ) :
    cantorGapMap ⟨p.1 + 1, Fin.cons false p.2⟩ (cantorLeftMap x) =
      cantorLeftMap (cantorGapMap p x) := by
  have h0 : cantorWordMap (p.1 + 1) (Fin.cons false p.2) 0 = cantorWordMap p.1 p.2 0 / 3 := rfl
  simp only [cantorGapMap, h0, cantorLeftMap_apply, pow_succ]; ring

private lemma cantorGapMap_comm_right (p : Σ n : ℕ, (Fin n → Bool)) (x : ℝ) :
    cantorGapMap ⟨p.1 + 1, Fin.cons true p.2⟩ (cantorRightMap x) =
      cantorRightMap (cantorGapMap p x) := by
  have h0 : cantorWordMap (p.1 + 1) (Fin.cons true p.2) 0 =
      (cantorWordMap p.1 p.2 0 + 2) / 3 := rfl
  simp only [cantorGapMap, h0, cantorRightMap_apply, pow_succ]; ring

private lemma unitIntervalClamp_dist_le (x y : ℝ) :
    dist (unitIntervalClamp x) (unitIntervalClamp y) ≤ dist x y := by
  rw [Real.dist_eq, Real.dist_eq, unitIntervalClamp_apply, unitIntervalClamp_apply, abs_le]
  have step : ∀ a b : ℝ, max 0 (min 1 b) - max 0 (min 1 a) ≤ |a - b| := by
    intro a b
    rcases le_total b 0 with hb0 | hb0
    · rw [max_eq_left ((min_le_right 1 b).trans hb0)]
      linarith [le_max_left (0 : ℝ) (min 1 a), abs_nonneg (a - b)]
    · by_cases hb1 : b ≤ 1
      · rw [min_eq_right hb1, max_eq_right hb0]
        rcases le_total a 1 with ha1 | ha1
        · have := (min_eq_right ha1).symm.le.trans (le_max_right (0 : ℝ) (min 1 a))
          linarith [neg_abs_le (a - b)]
        · have := (min_eq_left ha1).symm.le.trans (le_max_right (0 : ℝ) (min 1 a))
          linarith [abs_nonneg (a - b)]
      · rw [min_eq_left (not_le.mp hb1).le, max_eq_right zero_le_one]
        rcases le_total a 1 with ha1 | ha1
        · have := (min_eq_right ha1).symm.le.trans (le_max_right (0 : ℝ) (min 1 a))
          linarith [neg_abs_le (a - b)]
        · have := (min_eq_left ha1).symm.le.trans (le_max_right (0 : ℝ) (min 1 a))
          linarith [abs_nonneg (a - b)]
  exact ⟨by linarith [step x y], by linarith [step y x, abs_sub_comm y x]⟩

/-- Commuting Cantor ALR-map `φ : C(ℝ, ℝ)` (Example 5.2 & Theorem 5.1): equals `x` on `cantorSet`,
`w_p ∘ φ₀ ∘ w_p⁻¹` on each complementary open gap `cantorGapInterval p`, `0` on `(-∞, 0]`, and `1`
on `[1, ∞)`. -/
noncomputable def cantorCommutingALR : C(ℝ, ℝ) where
  toFun x :=
    let _ := Classical.propDecidable
    if hx : ∃ p : Σ n : ℕ, (Fin n → Bool), x ∈ cantorGapInterval p then
      cantorGapMap hx.choose x
    else
      unitIntervalClamp x
  continuous_toFun := by
    classical
    rw [continuous_iff_continuousAt]; intro x
    have of_gap : ∀ {p : Σ n : ℕ, (Fin n → Bool)} {z : ℝ}, z ∈ cantorGapInterval p →
        (let _ := Classical.propDecidable
          if hz : ∃ q : Σ n : ℕ, (Fin n → Bool), z ∈ cantorGapInterval q then
            cantorGapMap hz.choose z else unitIntervalClamp z) = cantorGapMap p z := by
      intro p z hz
      have hex : ∃ q : Σ n : ℕ, (Fin n → Bool), z ∈ cantorGapInterval q := ⟨p, hz⟩
      rw [dite_eq_left]
      · congr 1; by_contra hne
        exact (Set.disjoint_left.mp (pairwise_disjoint_cantorGapInterval hne)) hex.choose_spec hz
      · exact hex
    have of_not_gap : ∀ {z : ℝ}, (∀ p : Σ n : ℕ, (Fin n → Bool), z ∉ cantorGapInterval p) →
        (let _ := Classical.propDecidable
          if hz : ∃ q : Σ n : ℕ, (Fin n → Bool), z ∈ cantorGapInterval q then
            cantorGapMap hz.choose z else unitIntervalClamp z) = unitIntervalClamp z :=
      fun hz ↦ dite_eq_right fun hex ↦ absurd hex.choose_spec (hz _)
    by_cases hx_lt : x < 0
    · refine (unitIntervalClamp.continuous.continuousAt).congr ?_
      filter_upwards [Iio_mem_nhds hx_lt] with y hy
      exact (of_not_gap fun p hyp ↦
        not_lt.mpr (le_of_lt hy) (cantorGapInterval_subset_Ioo_zero_one p hyp).1).symm
    by_cases hx_gt : 1 < x
    · refine (unitIntervalClamp.continuous.continuousAt).congr ?_
      filter_upwards [Ioi_mem_nhds hx_gt] with y hy
      exact (of_not_gap fun p hyp ↦
        not_lt.mpr (le_of_lt hy) (cantorGapInterval_subset_Ioo_zero_one p hyp).2).symm
    have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨not_lt.mp hx_lt, not_lt.mp hx_gt⟩
    by_cases hxC : x ∈ cantorSet
    · rw [Metric.continuousAt_iff]; intro ε hε
      have hx_eq : (let _ := Classical.propDecidable
          if hz : ∃ q : Σ n : ℕ, (Fin n → Bool), x ∈ cantorGapInterval q then
            cantorGapMap hz.choose x else unitIntervalClamp x) = x := by
        rw [of_not_gap (fun p hyp ↦
          (Set.disjoint_left.mp (cantorGapInterval_disjoint_cantorSet p)) hyp hxC),
          unitIntervalClamp_eq_self hx01]
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 3 : ℝ) < 1)
      let S : Set (Σ n : ℕ, (Fin n → Bool)) := {p | p.1 < N + 1}
      have hS_fin : S.Finite := by
        have heq : S = range (fun q : Σ k : Fin (N + 1), (Fin k.1 → Bool) ↦ ⟨q.1.1, q.2⟩) := by
          ext ⟨n, u⟩; simp only [S, mem_ofPred_eq, mem_range, Sigma.mk.inj_iff]
          exact ⟨fun hn ↦ ⟨⟨⟨n, hn⟩, u⟩, rfl, heq_of_eq rfl⟩, fun ⟨⟨⟨_, hk⟩, _⟩, h1, _⟩ ↦ h1 ▸ hk⟩
        rw [heq]; exact finite_range _
      have h_delta_p : ∀ p ∈ S, ∃ δ > 0, ∀ y : ℝ, dist y x < δ →
          y ∈ cantorGapInterval p → dist (cantorGapMap p y) x < ε := by
        intro p _
        by_cases hxK : x ∈ closure (cantorGapInterval p)
        · have hfix_end : cantorGapMap p x = x := by
            have hpow : (3 : ℝ) ^ (p.1 + 1) ≠ 0 := by positivity
            rw [cantorGapInterval_eq_Ioo, closure_Ioo (fun heq ↦ by
              have h1 := congrArg (fun z ↦ (z - cantorWordMap p.1 p.2 0) * (3 : ℝ) ^ (p.1 + 1)) heq
              simp only [add_sub_cancel_left, one_div, inv_mul_cancel₀ hpow,
                div_mul_cancel₀ _ hpow] at h1; norm_num at h1), mem_Icc] at hxK
            have hnotIoo : x ∉ cantorGapInterval p :=
              fun h ↦ (Set.disjoint_left.mp (cantorGapInterval_disjoint_cantorSet p)) h hxC
            rw [cantorGapInterval_eq_Ioo, mem_Ioo, not_and_or, not_lt, not_lt] at hnotIoo
            rcases hnotIoo with hle | hge
            · have hxeq : x = cantorWordMap p.1 p.2 0 + 1 / (3 : ℝ) ^ (p.1 + 1) := by linarith
              simp [cantorGapMap, hxeq]
            · have hxeq : x = cantorWordMap p.1 p.2 0 + 2 / (3 : ℝ) ^ (p.1 + 1) := by linarith
              simp only [cantorGapMap, hxeq]; field_simp [hpow]; ring
          obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousAt_iff.mp (continuousAt_cantorGapMap p x) ε hε
          exact ⟨δ, hδ, fun y hy _ ↦ by simpa [hfix_end] using hδ_spec hy⟩
        · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x hxK
          exact ⟨δ, hδ, fun y hy hyp ↦ absurd (subset_closure hyp) (hball hy)⟩
      choose δ_p hδ_pos hδ_spec using h_delta_p
      let t_fin := hS_fin.toFinset
      let f_δ : (Σ n : ℕ, (Fin n → Bool)) → ℝ := fun p ↦ if hp : p ∈ S then δ_p p hp else 1
      have ht_ne : t_fin.Nonempty := ⟨⟨0, Fin.elim0⟩, hS_fin.mem_toFinset.mpr (Nat.zero_lt_succ N)⟩
      let δ : ℝ := min (ε / 2) (t_fin.inf' ht_ne f_δ)
      have hδ : 0 < δ := lt_min (half_pos hε) ((Finset.lt_inf'_iff _).mpr fun p _ ↦ by
        dsimp only [f_δ]; split_ifs with hp
        · exact hδ_pos p hp
        · exact zero_lt_one)
      refine ⟨δ, hδ, fun y hy ↦ ?_⟩; rw [hx_eq]
      by_cases hy_gap : ∃ p : Σ n : ℕ, (Fin n → Bool), y ∈ cantorGapInterval p
      · obtain ⟨p, hyp⟩ := hy_gap; rw [of_gap hyp]
        by_cases hpN : p.1 < N + 1
        · have hle1 : δ ≤ t_fin.inf' ht_ne f_δ := min_le_right _ _
          have hle2 : t_fin.inf' ht_ne f_δ ≤ f_δ p :=
            Finset.inf'_le f_δ (hS_fin.mem_toFinset.mpr hpN)
          have hfp : f_δ p = δ_p p hpN := dite_eq_left hpN
          exact hδ_spec p hpN y (by linarith) hyp
        · have hgeN : N ≤ p.1 := by omega
          have hypIoo := hyp; rw [cantorGapInterval_eq_Ioo, mem_Ioo] at hypIoo
          have hgap_Ioo := cantorGapMap_mem_gap hyp
          rw [cantorGapInterval_eq_Ioo, mem_Ioo] at hgap_Ioo
          have hdiff : 2 / (3 : ℝ) ^ (p.1 + 1) - 1 / (3 : ℝ) ^ (p.1 + 1) =
              1 / (3 : ℝ) ^ (p.1 + 1) := by ring
          have hlen : |cantorGapMap p y - y| ≤ 1 / (3 : ℝ) ^ (p.1 + 1) := by
            rw [abs_le]; constructor <;> linarith
          have hpow_le : 1 / (3 : ℝ) ^ (p.1 + 1) ≤ 1 / (3 : ℝ) ^ N := by
            gcongr <;> [norm_num; omega]
          rw [one_div_pow] at hN
          have hdist1 : dist (cantorGapMap p y) y < ε / 2 := by rw [Real.dist_eq]; linarith
          have hdist2 : dist y x < ε / 2 := lt_of_lt_of_le hy (min_le_left _ _)
          exact lt_of_le_of_lt (dist_triangle _ y _) (by linarith)
      · push Not at hy_gap; rw [of_not_gap hy_gap]
        have hlip : dist (unitIntervalClamp y) x ≤ dist y x := by
          simpa only [unitIntervalClamp_eq_self hx01] using unitIntervalClamp_dist_le y x
        exact lt_of_le_of_lt hlip (lt_of_lt_of_le hy ((min_le_left _ _).trans (half_lt_self hε).le))
    · obtain ⟨p, hyp⟩ := mem_iUnion.mp
        (Icc_sdiff_cantorSet_subset_iUnion_cantorGapInterval ⟨hx01, hxC⟩)
      refine (continuousAt_cantorGapMap p x).congr ?_
      filter_upwards [(isOpen_cantorGapInterval p).mem_nhds hyp] with y hy; exact (of_gap hy).symm

lemma cantorCommutingALR_of_mem_gap {p : Σ n : ℕ, (Fin n → Bool)} {x : ℝ}
    (hx : x ∈ cantorGapInterval p) : cantorCommutingALR x = cantorGapMap p x := by
  have hex : ∃ q : Σ n : ℕ, (Fin n → Bool), x ∈ cantorGapInterval q := ⟨p, hx⟩
  dsimp only [cantorCommutingALR, ContinuousMap.coe_mk]
  rw [dite_eq_left hex]; congr 1; by_contra hne
  exact (Set.disjoint_left.mp (pairwise_disjoint_cantorGapInterval hne)) hex.choose_spec hx

private lemma cantorCommutingALR_of_not_gap {x : ℝ}
    (hx : ∀ p : Σ n : ℕ, (Fin n → Bool), x ∉ cantorGapInterval p) :
    cantorCommutingALR x = unitIntervalClamp x := by
  dsimp only [cantorCommutingALR, ContinuousMap.coe_mk]
  exact dite_eq_right fun hex ↦ absurd hex.choose_spec (hx _)

lemma cantorCommutingALR_of_mem_cantorSet {x : ℝ} (hx : x ∈ cantorSet) :
    cantorCommutingALR x = x := by
  rw [cantorCommutingALR_of_not_gap (fun p hyp ↦
    (Set.disjoint_left.mp (cantorGapInterval_disjoint_cantorSet p)) hyp hx),
    unitIntervalClamp_eq_self (cantorSet_subset_Icc hx)]

lemma cantorCommutingALR_of_le_zero {x : ℝ} (hx : x ≤ 0) : cantorCommutingALR x = 0 := by
  rw [cantorCommutingALR_of_not_gap (fun p hyp ↦
    not_lt.mpr hx (cantorGapInterval_subset_Ioo_zero_one p hyp).1),
    unitIntervalClamp_apply, min_eq_right (hx.trans zero_le_one), max_eq_left hx]

lemma cantorCommutingALR_of_one_le {x : ℝ} (hx : 1 ≤ x) : cantorCommutingALR x = 1 := by
  rw [cantorCommutingALR_of_not_gap (fun p hyp ↦
    not_lt.mpr hx (cantorGapInterval_subset_Ioo_zero_one p hyp).2),
    unitIntervalClamp_apply, min_eq_left hx, max_eq_right zero_le_one]

lemma cantorCommutingALR_mapsTo_Icc (x : ℝ) : cantorCommutingALR x ∈ Icc (0 : ℝ) 1 := by
  classical
  by_cases hex : ∃ p : Σ n : ℕ, (Fin n → Bool), x ∈ cantorGapInterval p
  · obtain ⟨p, hp⟩ := hex; rw [cantorCommutingALR_of_mem_gap hp]
    exact cantorGapInterval_subset_Icc_zero_one p (cantorGapMap_mem_gap hp)
  · push Not at hex; rw [cantorCommutingALR_of_not_gap hex]; exact unitIntervalClamp_mem_Icc x

lemma cantorCommutingALR_image_gap (p : Σ n : ℕ, (Fin n → Bool)) :
    (⇑cantorCommutingALR) '' cantorGapInterval p = cantorGapInterval p := by
  rw [image_congr (fun _ hx ↦ cantorCommutingALR_of_mem_gap hx), cantorGapMap_image_gap]

theorem fixedPoints_cantorCommutingALR :
    fixedPoints (⇑cantorCommutingALR) = cantorSet := by
  ext x; simp only [mem_fixedPoints_iff]
  refine ⟨fun hfix ↦ ?_, cantorCommutingALR_of_mem_cantorSet⟩
  by_cases hx_lt : x < 0
  · rw [cantorCommutingALR_of_le_zero hx_lt.le] at hfix; linarith
  by_cases hx_gt : 1 < x
  · rw [cantorCommutingALR_of_one_le hx_gt.le] at hfix; linarith
  by_contra hxC
  obtain ⟨p, hyp⟩ := mem_iUnion.mp
    (Icc_sdiff_cantorSet_subset_iUnion_cantorGapInterval ⟨⟨not_lt.mp hx_lt, not_lt.mp hx_gt⟩, hxC⟩)
  rw [cantorCommutingALR_of_mem_gap hyp] at hfix
  obtain ⟨t, ht, rfl⟩ := hyp
  rw [cantorGapMap_conj, cantorWordMap_apply (x := 3 * (t - 1 / 3) ^ 2 + 1 / 3),
    cantorWordMap_apply (x := t)] at hfix
  have hpow : (0 : ℝ) < (3 : ℝ) ^ p.1 := by positivity
  have ht_eq : 3 * (t - 1 / 3) ^ 2 + 1 / 3 = t := (div_left_inj₀ hpow.ne').mp (by linarith)
  rw [mem_Ioo] at ht; nlinarith

theorem isALRMap_cantorCommutingALR : IsALRMap (⇑cantorCommutingALR) := by
  rw [isALRMap_continuousMap_iff]; refine ⟨fun x ↦ ?_, ?_⟩
  · have hfix_tend : ∀ {y : ℝ}, y ∈ cantorSet →
        ∃ a ∈ fixedPoints (⇑cantorCommutingALR),
          Tendsto (fun n ↦ (⇑cantorCommutingALR)^[n] y) atTop (𝓝 a) := by
      intro y hy; refine ⟨y, fixedPoints_cantorCommutingALR ▸ hy, ?_⟩
      have hiter : ∀ n : ℕ, (⇑cantorCommutingALR)^[n] y = y := fun n ↦ by
        induction n with
        | zero => rfl
        | succ n ih => rw [iterate_succ_apply', ih]; exact cantorCommutingALR_of_mem_cantorSet hy
      simp_rw [hiter]; exact tendsto_const_nhds
    by_cases hx_le : x ≤ 0
    · obtain ⟨a, ha, ht⟩ := hfix_tend zero_mem_cantorSet
      refine ⟨a, ha, (tendsto_add_atTop_iff_nat 1).mp ?_⟩
      simpa only [iterate_succ_apply, cantorCommutingALR_of_le_zero hx_le] using ht
    by_cases hx_ge : 1 ≤ x
    · obtain ⟨a, ha, ht⟩ := hfix_tend one_mem_cantorSet
      refine ⟨a, ha, (tendsto_add_atTop_iff_nat 1).mp ?_⟩
      simpa only [iterate_succ_apply, cantorCommutingALR_of_one_le hx_ge] using ht
    by_cases hxC : x ∈ cantorSet
    · exact hfix_tend hxC
    · obtain ⟨p, hyp⟩ := mem_iUnion.mp
        (Icc_sdiff_cantorSet_subset_iUnion_cantorGapInterval
          ⟨⟨le_of_lt (not_le.mp hx_le), le_of_lt (not_le.mp hx_ge)⟩, hxC⟩)
      obtain ⟨t, ht, rfl⟩ := hyp
      let g₀ := intervalQuadALR (1 / 3) (2 / 3) (by norm_num)
      have hg₀_mem : ∀ n : ℕ, (g₀^[n] ⟨t, Ioo_subset_Icc_self ht⟩ : ℝ) ∈ Ioo (1 / 3 : ℝ) (2 / 3) :=
        fun n ↦ by
          induction n with
          | zero => exact ht
          | succ n ih =>
            rw [iterate_succ_apply', intervalQuadALR_apply_coe, mem_Ioo]; rw [mem_Ioo] at ih
            have hdiv : ((g₀^[n] ⟨t, Ioo_subset_Icc_self ht⟩ : ℝ) - 1 / 3) ^ 2 / (2 / 3 - 1 / 3) =
                3 * ((g₀^[n] ⟨t, Ioo_subset_Icc_self ht⟩ : ℝ) - 1 / 3) ^ 2 := by ring
            rw [hdiv]; exact ⟨by nlinarith, by nlinarith⟩
      have hiter : ∀ n : ℕ, (⇑cantorCommutingALR)^[n] (cantorWordMap p.1 p.2 t) =
          cantorWordMap p.1 p.2 (g₀^[n] ⟨t, Ioo_subset_Icc_self ht⟩ : ℝ) := fun n ↦ by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [iterate_succ_apply', ih, cantorCommutingALR_of_mem_gap ⟨_, hg₀_mem n, rfl⟩,
            cantorGapMap_conj, iterate_succ_apply', intervalQuadALR_apply_coe]
          congr 1; ring
      obtain ⟨z, hz_fix, hz_tend⟩ :=
        (isALRMap_intervalQuadALR (1 / 3) (2 / 3) (by norm_num)).isAttractingMap.2
          ⟨t, Ioo_subset_Icc_self ht⟩
      have hzC : cantorWordMap p.1 p.2 (z : ℝ) ∈ cantorSet := by
        rw [fixedPoints_intervalQuadALR] at hz_fix
        rcases hz_fix with h13 | h23
        · rw [congrArg Subtype.val h13]
          exact cantorWordMap_mem_cantorSet_of_mem p.1 p.2 one_third_mem_cantorSet
        · rw [congrArg Subtype.val h23]
          exact cantorWordMap_mem_cantorSet_of_mem p.1 p.2 two_thirds_mem_cantorSet
      refine ⟨cantorWordMap p.1 p.2 (z : ℝ), fixedPoints_cantorCommutingALR ▸ hzC, ?_⟩
      simp_rw [hiter]
      exact (cantorWordMap p.1 p.2).continuous.continuousAt.tendsto.comp
        (continuous_subtype_val.continuousAt.tendsto.comp hz_tend)
  · obtain ⟨u, _, hu_tend, hu0, hu_step⟩ :=
      isLocalRepellor_right_intervalQuadALR (1 / 3) (2 / 3) (by norm_num)
    have hmid_eq : ∀ z : Icc (1 / 3 : ℝ) (2 / 3),
        cantorCommutingALR (z : ℝ) = (intervalQuadALR (1 / 3) (2 / 3) (by norm_num) z : ℝ) := by
      intro z
      by_cases hz13 : (z : ℝ) = 1 / 3
      · rw [hz13, cantorCommutingALR_of_mem_cantorSet one_third_mem_cantorSet,
          intervalQuadALR_apply_coe, hz13]; ring
      by_cases hz23 : (z : ℝ) = 2 / 3
      · rw [hz23, cantorCommutingALR_of_mem_cantorSet two_thirds_mem_cantorSet,
          intervalQuadALR_apply_coe, hz23]; ring
      have hgap : (z : ℝ) ∈ cantorGapInterval ⟨0, Fin.elim0⟩ := by
        simpa [cantorGapInterval] using
          (⟨lt_of_le_of_ne z.2.1 (Ne.symm hz13), lt_of_le_of_ne z.2.2 hz23⟩ :
            (z : ℝ) ∈ Ioo (1 / 3 : ℝ) (2 / 3))
      rw [cantorCommutingALR_of_mem_gap hgap, intervalQuadALR_apply_coe]
      simp only [cantorGapMap, cantorWordMap_zero, ContinuousMap.id_apply, zero_add, pow_one]; ring
    refine ⟨2 / 3, fun n ↦ (u n : ℝ), fixedPoints_cantorCommutingALR ▸ two_thirds_mem_cantorSet,
      continuous_subtype_val.continuousAt.tendsto.comp hu_tend, ?_, fun n ↦ ?_⟩
    · intro hfix0; have heq0 := hfix0.eq; rw [hmid_eq (u 0)] at heq0; exact hu0 (Subtype.ext heq0)
    · rw [hmid_eq (u (n + 1)), hu_step n]

/-- Commutation of `cantorCommutingALR` with `cantorLeftMap` on `[0, 1]`. -/
lemma cantorCommutingALR_comm_left {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    cantorCommutingALR (cantorLeftMap x) = cantorLeftMap (cantorCommutingALR x) := by
  by_cases hxC : x ∈ cantorSet
  · rw [cantorCommutingALR_of_mem_cantorSet (by simpa using cantorLeftMap_mem_cantorSet hxC),
      cantorCommutingALR_of_mem_cantorSet hxC]
  · obtain ⟨p, hyp⟩ := mem_iUnion.mp (Icc_sdiff_cantorSet_subset_iUnion_cantorGapInterval ⟨hx, hxC⟩)
    have hLgap : cantorLeftMap x ∈ cantorGapInterval ⟨p.1 + 1, Fin.cons false p.2⟩ := by
      rw [cantorGapInterval, ← cantorLeftMap_comp_cantorWordMap, ContinuousMap.coe_comp,
        image_comp]; exact mem_image_of_mem _ hyp
    rw [cantorCommutingALR_of_mem_gap hLgap, cantorCommutingALR_of_mem_gap hyp,
      cantorGapMap_comm_left]

/-- Commutation of `cantorCommutingALR` with `cantorRightMap` on `[0, 1]`. -/
lemma cantorCommutingALR_comm_right {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    cantorCommutingALR (cantorRightMap x) = cantorRightMap (cantorCommutingALR x) := by
  by_cases hxC : x ∈ cantorSet
  · rw [cantorCommutingALR_of_mem_cantorSet (by simpa using cantorRightMap_mem_cantorSet hxC),
      cantorCommutingALR_of_mem_cantorSet hxC]
  · obtain ⟨p, hyp⟩ := mem_iUnion.mp (Icc_sdiff_cantorSet_subset_iUnion_cantorGapInterval ⟨hx, hxC⟩)
    have hRgap : cantorRightMap x ∈ cantorGapInterval ⟨p.1 + 1, Fin.cons true p.2⟩ := by
      rw [cantorGapInterval, ← cantorRightMap_comp_cantorWordMap, ContinuousMap.coe_comp,
        image_comp]; exact mem_image_of_mem _ hyp
    rw [cantorCommutingALR_of_mem_gap hRgap, cantorCommutingALR_of_mem_gap hyp,
      cantorGapMap_comm_right]

/-- **Theorem 5.1 on `D = [0, 1]` for the unmodified Cantor IFS**:
`[0, 1] ⊆ pointwiseBasin (insert cantorCommutingALR cantorIFS) cantorSetCompact`, and
`cantorSetCompact` is not a strict attractor of `(ℝ, insert cantorCommutingALR cantorIFS)`. -/
theorem subset_pointwiseBasin_insert_cantorCommutingALR_Icc :
    let _ := Classical.decEq C(ℝ, ℝ)
    Icc (0 : ℝ) 1 ⊆ pointwiseBasin (insert cantorCommutingALR cantorIFS) cantorSetCompact ∧
      ¬ IsStrictAttractor (insert cantorCommutingALR cantorIFS) cantorSetCompact := by
  classical
  intro _
  refine ⟨?_, not_isStrictAttractor_fixedPoints_of_hasLocalRepellor
    (Finset.mem_insert_self _ _) fixedPoints_cantorCommutingALR.symm
    isALRMap_cantorCommutingALR.hasLocalRepellor⟩
  refine subset_pointwiseBasin_insert_of_commuting_alr cantorIFS_nonempty isCompact_Icc
    ⟨?_, ?_, ?_⟩ isOpen_cantorGapInterval pairwise_disjoint_cantorGapInterval
    Icc_sdiff_cantorSet_subset_iUnion_cantorGapInterval
    finite_ifsWordFamily_cantorIFS_inter_gap isALRMap_cantorCommutingALR
    fixedPoints_cantorCommutingALR cantorCommutingALR_mapsTo_Icc cantorCommutingALR_image_gap ?_
  · change cantorSet ⊆ ifsSetOp cantorIFS (Icc 0 1)
    rw [← ifsSetOp_cantorIFS_cantorSet]; exact ifsSetOp_mono cantorSet_subset_Icc
  · intro y hy; rw [mem_ifsSetOp_iff] at hy
    obtain ⟨w, hw, x, hx, rfl⟩ := hy; rw [mem_Icc] at hx ⊢
    rw [mem_cantorIFS_iff] at hw
    rcases hw with rfl | rfl <;>
      simp only [cantorLeftMap_apply, cantorRightMap_apply] <;> exact ⟨by linarith, by linarith⟩
  · rw [isStrictAttractor_cantorIFS.2.2.1]; exact subset_univ _
  · intro z hz w hw
    rw [mem_cantorIFS_iff] at hw
    rcases hw with rfl | rfl
    · exact cantorCommutingALR_comm_left hz
    · exact cantorCommutingALR_comm_right hz

/-- **Theorem 5.1 & Example 5.2 on `ℝ` with global basin `Set.univ`**:
for the clamped Cantor IFS `W_cl := cantorIFS.image (fun w ↦ w.comp unitIntervalClamp)` and
`F := insert cantorCommutingALR W_cl`, `cantorSetCompact` is a pointwise, non-strict attractor
of `(ℝ, F)` with `pointwiseBasin F cantorSetCompact = Set.univ`. -/
theorem exists_ifs_cantorSet_commuting_real :
    let _ := Classical.decEq C(ℝ, ℝ)
    let W_cl : Finset C(ℝ, ℝ) := cantorIFS.image (fun w ↦ w.comp unitIntervalClamp)
    let F : Finset C(ℝ, ℝ) := insert cantorCommutingALR W_cl
    pointwiseBasin F cantorSetCompact = univ ∧
      IsPointwiseAttractor F cantorSetCompact ∧
      ¬ IsStrictAttractor F cantorSetCompact := by
  classical
  intro _ W_cl F
  obtain ⟨hW_cl_ne, hW_cl_mem_Icc, hW_cl_A, _⟩ :=
    clamped_cantorIFS_props unitIntervalClamp unitIntervalClamp_mem_Icc
      (fun _ hx ↦ unitIntervalClamp_eq_self hx)
  have hW_cl_contr : ∀ u ∈ W_cl, ∃ r : ℝ≥0, ContractingWith r u := by
    intro u hu
    rw [Finset.mem_image] at hu; obtain ⟨w, hw, rfl⟩ := hu
    have hclamp_lip : LipschitzWith 1 unitIntervalClamp :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by simpa using unitIntervalClamp_dist_le x y
    rw [mem_cantorIFS_iff] at hw
    rcases hw with rfl | rfl
    · exact ⟨1 / 3, ⟨by norm_num, by
        have h : LipschitzWith (1 / 3 * 1) (cantorLeftMap.comp unitIntervalClamp) :=
          contractingWith_cantorLeftMap.2.comp hclamp_lip
        simpa only [mul_one] using h⟩⟩
    · exact ⟨1 / 3, ⟨by norm_num, by
        have h : LipschitzWith (1 / 3 * 1) (cantorRightMap.comp unitIntervalClamp) :=
          contractingWith_cantorRightMap.2.comp hclamp_lip
        simpa only [mul_one] using h⟩⟩
  refine commuting_alr_attractor_of_mapsTo_domain hW_cl_ne isCompact_Icc hW_cl_mem_Icc
    ⟨?_, ?_, ?_⟩ isOpen_cantorGapInterval pairwise_disjoint_cantorGapInterval
    Icc_sdiff_cantorSet_subset_iUnion_cantorGapInterval
    finite_ifsWordFamily_clamped_inter_gap isALRMap_cantorCommutingALR
    fixedPoints_cantorCommutingALR cantorCommutingALR_mapsTo_Icc cantorCommutingALR_image_gap ?_
  · change cantorSet ⊆ ifsSetOp W_cl (Icc 0 1)
    rw [← hW_cl_A]; exact ifsSetOp_mono cantorSet_subset_Icc
  · intro y hy; rw [mem_ifsSetOp_iff] at hy
    obtain ⟨u, hu, x, _, rfl⟩ := hy; exact hW_cl_mem_Icc u hu x
  · rw [(isStrictAttractor_of_contracting_of_ifsSetOp_eq hW_cl_ne hW_cl_contr hW_cl_A).2.2.1]
    exact subset_univ _
  · intro z hz u hu
    rw [Finset.mem_image] at hu; obtain ⟨w, hw, rfl⟩ := hu
    have hz_clamp : unitIntervalClamp z = z := unitIntervalClamp_eq_self hz
    have hφz_clamp : unitIntervalClamp (cantorCommutingALR z) = cantorCommutingALR z :=
      unitIntervalClamp_eq_self (cantorCommutingALR_mapsTo_Icc z)
    simp only [ContinuousMap.comp_apply, hz_clamp, hφz_clamp]
    rw [mem_cantorIFS_iff] at hw
    rcases hw with rfl | rfl
    · exact cantorCommutingALR_comm_left hz
    · exact cantorCommutingALR_comm_right hz

end CantorCommuting

end Papers.arxiv_2206_03244
