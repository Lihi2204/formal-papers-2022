module

/- Source paper attribution (adapted work): Taras Radul, "Some remarks on characterization of
t-normed integrals on compacta", arXiv:2208.07152 (https://arxiv.org/abs/2208.07152).
Copyright © 2022 Taras Radul, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties (Section 5 of
CC BY 4.0). Modified/adapted as an AI-generated Lean 4 formalization; no endorsement by the
author or arXiv is implied. -/

public import Papers.arxiv_2208_07152.Basic

import Mathlib.Topology.UrysohnsLemma

/-!
# Characterization of t-Normed Integrals on General Compacta

This module proves the Section 4 Riesz-type representation and uniqueness theorems for t-normed
integrals on general compact Hausdorff spaces, deduces global monotonicity of functionals in class
$\mathcal{B}$ (yielding $\mathcal{B} = \mathcal{T}^\ast(X)$), witnesses the line-304 threshold
erratum in the source preprint, and exhibits a concrete non-vacuity witness on `unitInterval`.

## Main declarations

- `Papers.«arxiv-2208.07152».tNormIntegral_unique`: uniqueness of the representing
  upper-semicontinuous capacity for `tNormIntegral` on a compact $T_2$ space via Urysohn's lemma.
- `Papers.«arxiv-2208.07152».inClassB_iff_existsUnique_tNormIntegral`: characterization of the class
  $\mathcal{B}$ of normed, comonotonically maxitive, $T$-homogeneous functionals on $C(X, I)$ as
  those admitting a unique representing upper-semicontinuous capacity.
- `Papers.«arxiv-2208.07152».erratum_line304_min_le_counterexample`: counterexample showing that
  replacing $\eta \ast m = m$ by $\eta \ast m \le m$ yields minimum $0$ with $0 \ast m \neq m$.
- `Papers.«arxiv-2208.07152».inClassB_monotone`,
  `Papers.«arxiv-2208.07152».inClassB_iff_inClassT`,
  `Papers.«arxiv-2208.07152».inClassT_iff_existsUnique_tNormIntegral`: deduction of global
  monotonicity and equivalence of the classes $\mathcal{B}$ and $\mathcal{T}^\ast(X)$.
- `Papers.«arxiv-2208.07152».inClassB_characterization_witness_unitInterval`: concrete non-vacuity
  witness on `unitInterval` applying
  `Papers.«arxiv-2208.07152».inClassB_iff_existsUnique_tNormIntegral` with `TNorm.product` to
  `possibilityUSCCapacity` and `diracUSCCapacity 0`.

## Source correspondence

From `main.tex` (`arXiv:2208.07152`):

- `\label{general}` (`lines 286–308`):
  `Papers.«arxiv-2208.07152».tNormIntegral_unique`,
  `Papers.«arxiv-2208.07152».inClassB_iff_existsUnique_tNormIntegral`,
  `Papers.«arxiv-2208.07152».inClassB_monotone`,
  `Papers.«arxiv-2208.07152».inClassB_iff_inClassT`,
  `Papers.«arxiv-2208.07152».inClassT_iff_existsUnique_tNormIntegral`
-/

public section

namespace Papers.arxiv_2208_07152

open Set TopologicalSpace unitInterval
open scoped Topology unitInterval

/-! ### Auxiliary unit-interval helpers and cutoff ramps -/

private noncomputable def midI (a b : I) : I :=
  ⟨((a : ℝ) + (b : ℝ)) / 2, div_nonneg (add_nonneg (nonneg a) (nonneg b)) zero_le_two,
    div_le_one_of_le₀ (by linarith [le_one a, le_one b]) zero_le_two⟩

private lemma lt_midI {a b : I} (h : a < b) : a < midI a b := by
  rw [← Subtype.coe_lt_coe]; dsimp [midI]; linarith [Subtype.coe_lt_coe.mpr h]

private lemma midI_lt {a b : I} (h : a < b) : midI a b < b := by
  rw [← Subtype.coe_lt_coe]; dsimp [midI]; linarith [Subtype.coe_lt_coe.mpr h]

private lemma exists_gt_of_continuous_lt {f : I → I} (hf : Continuous f) {x a : I}
    (hx : x < 1) (hfx : f x < a) : ∃ y : I, x < y ∧ f y < a := by
  obtain ⟨u, hxu, hsub⟩ :=
    exists_Ico_subset_of_mem_nhds (hf.continuousAt (Iio_mem_nhds hfx)) ⟨1, hx⟩
  exact ⟨midI x u, lt_midI hxu, hsub ⟨(lt_midI hxu).le, midI_lt hxu⟩⟩

private lemma exists_lt_of_continuous_gt {f : I → I} (hf : Continuous f) {x b : I}
    (hx : 0 < x) (hfx : b < f x) : ∃ y : I, y < x ∧ b < f y := by
  obtain ⟨l, hlx, hsub⟩ :=
    exists_Ioc_subset_of_mem_nhds (hf.continuousAt (Ioi_mem_nhds hfx)) ⟨0, hx⟩
  exact ⟨midI l x, midI_lt hlx, hsub ⟨lt_midI hlx, (midI_lt hlx).le⟩⟩

private noncomputable def zeroOneRamp (s t : ℝ) : C(I, I) where
  toFun u :=
    ⟨min 1 (max 0 (((u : ℝ) - s) / (t - s))),
      le_min zero_le_one (le_max_left 0 _), min_le_left 1 _⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_const.min (continuous_const.max
      ((continuous_subtype_val.sub continuous_const).div_const _))) _

private lemma coe_zeroOneRamp (s t : ℝ) (u : I) :
    (zeroOneRamp s t u : ℝ) = min 1 (max 0 (((u : ℝ) - s) / (t - s))) := rfl

private lemma monotone_zeroOneRamp {s t : ℝ} (hst : s < t) : Monotone (zeroOneRamp s t) := by
  intro u₁ u₂ hu
  rw [← Subtype.coe_le_coe, coe_zeroOneRamp, coe_zeroOneRamp]
  have hsub : 0 < t - s := sub_pos.mpr hst
  exact min_le_min le_rfl (max_le_max le_rfl
    (div_le_div_of_nonneg_right (sub_le_sub_right (Subtype.coe_le_coe.mpr hu) s) hsub.le))

private lemma zeroOneRamp_of_le {s t : ℝ} (hst : s < t) {u : I} (hu : (u : ℝ) ≤ s) :
    zeroOneRamp s t u = 0 := by
  apply Subtype.ext; rw [coe_zeroOneRamp]
  have hdiv : ((u : ℝ) - s) / (t - s) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (sub_pos.mpr hst).le
  rw [max_eq_left hdiv, min_eq_right zero_le_one]; rfl

private lemma zeroOneRamp_of_ge {s t : ℝ} (hst : s < t) {u : I} (hu : t ≤ (u : ℝ)) :
    zeroOneRamp s t u = 1 := by
  apply Subtype.ext; rw [coe_zeroOneRamp]
  have hsub : 0 < t - s := sub_pos.mpr hst
  have hge : 1 ≤ ((u : ℝ) - s) / (t - s) := by
    rw [one_le_div hsub]; linarith
  exact min_eq_left (hge.trans (le_max_right 0 _))

private lemma zeroOneRamp_comp_le_and_comonotone {X : Type*} [TopologicalSpace X]
    (φ : C(X, I)) {s t : I} (hst : s < t) {ψ : C(X, I)}
    (hψ : ψ ∈ Upsilon (levelSet φ s : Set X)) :
    (zeroOneRamp s t).comp φ ≤ ψ ∧ Comonotone ((zeroOneRamp s t).comp φ) ψ := by
  have hst' : (s : ℝ) < (t : ℝ) := hst
  refine ⟨ContinuousMap.le_def.mpr fun x ↦ ?_, ?_⟩
  · rcases le_or_gt (φ x) s with hle | hlt
    · rw [ContinuousMap.comp_apply, zeroOneRamp_of_le hst' (Subtype.coe_le_coe.mpr hle)]
      exact nonneg'
    · have hx : x ∈ (levelSet φ s : Set X) := by
        rw [coe_levelSet, mem_preimage, mem_Ici]
        exact hlt.le
      rw [mem_Upsilon_iff] at hψ
      rw [ContinuousMap.comp_apply, hψ x hx]
      exact le_one'
  · rw [comonotone_def, FunComonotone.iff_lt_imp_le]
    intro x₁ x₂ hlt
    simp only [ContinuousMap.comp_apply] at hlt
    have hs_lt : s < φ x₂ := by
      by_contra! hle
      rw [zeroOneRamp_of_le hst' (Subtype.coe_le_coe.mpr hle)] at hlt
      exact not_lt_of_ge nonneg' hlt
    exact (mem_Upsilon_iff.mp hψ x₂ hs_lt.le) ▸ le_one'

/-! ### Uniqueness and characterization of t-normed integrals on compacta -/

section GeneralCharacterization

private lemma capacity_le_of_tNormIntegral_eq {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (T : TNorm) {ν₁ ν₂ : USCCapacity X}
    (h : ∀ φ : C(X, I), tNormIntegral T ν₁ φ = tNormIntegral T ν₂ φ) (F : Closeds X) :
    ν₁ F ≤ ν₂ F := by
  by_contra! hlt
  let a : I := midI (ν₂ F) (ν₁ F)
  obtain ⟨O, hFO, hOB⟩ := ν₂.upperSemicontinuous F a (lt_midI hlt)
  obtain ⟨f, hfO, hfF, hfrng⟩ := exists_continuous_zero_one_of_isClosed
    O.isOpen.isClosed_compl F.isClosed (disjoint_compl_left_iff_subset.mpr hFO)
  let ψ : C(X, I) := ⟨fun x ↦ ⟨f x, hfrng x⟩, Continuous.subtype_mk f.continuous _⟩
  have hψ_upper : tNormIntegral T ν₂ ψ ≤ a := by
    rw [tNormIntegral_le_iff]
    intro t
    rcases eq_or_lt_of_le (nonneg' (t := t)) with rfl | ht_pos
    · rw [T.zero_right]; exact nonneg'
    · have hsub : (levelSet ψ t : Set X) ⊆ (O : Set X) := fun x hx ↦ by
        by_contra hxO
        exact (Subtype.coe_lt_coe.mpr ht_pos).not_ge
          ((Subtype.coe_le_coe.mpr hx).trans_eq (hfO hxO))
      exact (T.le_left _ _).trans
        (hOB ⟨levelSet ψ t, (levelSet ψ t).isClosed.isCompact⟩ hsub).le
  have hF_le : F ≤ levelSet ψ 1 := fun x hxF ↦ Subtype.coe_le_coe.mp (le_of_eq (hfF hxF).symm)
  have hψ_lower : ν₁ F ≤ tNormIntegral T ν₁ ψ :=
    (T.one_right _).symm.le.trans
      ((T.mono (ν₁.mono hF_le) le_rfl).trans (le_tNormIntegral T ν₁ ψ 1))
  exact (midI_lt hlt).not_ge (hψ_lower.trans ((h ψ).le.trans hψ_upper))

/-- Uniqueness of the representing upper-semicontinuous capacity: if two upper-semicontinuous
capacities on a compact $T_2$ space yield identical t-normed integrals on $C(X, I)$ for a
triangular norm $T$, then the capacities are equal. -/
theorem tNormIntegral_unique {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (T : TNorm) {ν₁ ν₂ : USCCapacity X}
    (h : ∀ φ : C(X, I), tNormIntegral T ν₁ φ = tNormIntegral T ν₂ φ) : ν₁ = ν₂ :=
  USCCapacity.ext fun F ↦
    le_antisymm (capacity_le_of_tNormIntegral_eq T h F)
      (capacity_le_of_tNormIntegral_eq T (fun φ ↦ (h φ).symm) F)

private lemma exists_mem_Upsilon_lt {X : Type*} [TopologicalSpace X] (F : C(X, I) → I)
    {A : Set X} {η : I} (h : sInf (F '' Upsilon A) < η) :
    ∃ ψ ∈ Upsilon A, F ψ < η := by
  have hne : (F '' Upsilon A).Nonempty := ⟨F 1, 1, one_mem_Upsilon A, rfl⟩
  obtain ⟨_, ⟨ψ, hψ, rfl⟩, hlt⟩ := (csInf_lt_iff (OrderBot.bddBelow _) hne).mp h
  exact ⟨ψ, hψ, hlt⟩

private lemma tNormConstMul_le_of_eq_on_le {X : Type*} [TopologicalSpace X] (T : TNorm)
    (hT : Continuous fun p : I × I ↦ T p.1 p.2) {φ ψ : C(X, I)} {δ : I}
    (h_eq : ∀ x : X, φ x ≤ δ → ψ x = φ x) : tNormConstMul T hT δ ψ ≤ φ := by
  rw [ContinuousMap.le_def]
  intro x
  rw [tNormConstMul_apply]
  rcases le_or_gt (φ x) δ with hxδ | hδx
  · rw [h_eq x hxδ]; exact T.le_right δ (φ x)
  · exact (T.le_left δ (ψ x)).trans hδx.le

private noncomputable def capacityOfInClassB {X : Type*} [TopologicalSpace X]
    [T2Space X] [Nonempty X] (T : TNorm) (hT : Continuous fun p : I × I ↦ T p.1 p.2)
    (F : C(X, I) → I) (hB : InClassB T hT F) : USCCapacity X where
  toFun A := @ite I (A = ⊥) (Classical.propDecidable _) 0 (sInf (F '' Upsilon (A : Set X)))
  map_top' := by
    classical
    have htop : (⊤ : Closeds X) ≠ ⊥ := fun h ↦ univ_nonempty.ne_empty (congrArg SetLike.coe h)
    have hne : (F '' Upsilon ((⊤ : Closeds X) : Set X)).Nonempty :=
      ⟨F 1, 1, one_mem_Upsilon _, rfl⟩
    change (@ite I ((⊤ : Closeds X) = ⊥) (Classical.propDecidable _) 0
      (sInf (F '' Upsilon ((⊤ : Closeds X) : Set X)))) = 1
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h htop)]
    refine le_antisymm le_one' (le_csInf hne ?_)
    rintro _ ⟨φ, hφ, rfl⟩
    have hφ1 : φ = 1 := ContinuousMap.ext fun x ↦ mem_Upsilon_iff.mp hφ x trivial
    rw [hφ1, hB.1]
  map_bot' := by classical simp
  mono' A B hAB := by
    classical
    change (@ite I (A = ⊥) (Classical.propDecidable _) 0 (sInf (F '' Upsilon (A : Set X)))) ≤
      @ite I (B = ⊥) (Classical.propDecidable _) 0 (sInf (F '' Upsilon (B : Set X)))
    split_ifs with hA hB_bot hB_bot
    · exact le_rfl
    · exact nonneg'
    · subst hB_bot; exact absurd (le_bot_iff.mp hAB) hA
    · exact csInf_le_csInf (OrderBot.bddBelow _) ⟨F 1, 1, one_mem_Upsilon _, rfl⟩
        (image_mono (Upsilon_antitone hAB))
  upperSemicontinuous' A η hA := by
    classical
    change (@ite I (A = ⊥) (Classical.propDecidable _) 0
      (sInf (F '' Upsilon (A : Set X)))) < η at hA
    split_ifs at hA with hA_bot
    · subst hA_bot
      refine ⟨⊥, subset_rfl, fun B hB ↦ ?_⟩
      have hB_bot : B.toCloseds = ⊥ := by
        ext x; simp only [Compacts.coe_toCloseds, Closeds.coe_bot, mem_empty_iff_false, iff_false]
        exact fun hx ↦ hB hx
      simpa [hB_bot] using hA
    · obtain ⟨φ, hφ_ups, hφ_lt⟩ := exists_mem_Upsilon_lt F hA
      let β : I := midI (F φ) η
      have hk : Continuous (fun t : I ↦ T η t) := hT.comp (continuous_const.prodMk continuous_id)
      obtain ⟨δ, -, hηδ⟩ := intermediate_value_Icc (nonneg' (t := (1 : I))) hk.continuousOn
        ⟨by simp, by simpa using (midI_lt hφ_lt).le⟩
      dsimp only at hηδ
      have hδ_lt_one : δ < 1 := lt_of_le_of_ne le_one' fun h ↦ by
        rw [h, T.one_right] at hηδ; exact (midI_lt hφ_lt).ne hηδ.symm
      let ζ : I := midI δ 1
      obtain ⟨ψ, hψ_ups, hψ_eq, hψ_com⟩ :=
        exists_comonotone_mem_Upsilon_levelSet φ (lt_midI hδ_lt_one) (midI_lt hδ_lt_one)
      have hTδ_lt : T δ (F ψ) < T δ η := calc
        T δ (F ψ) = F (tNormConstMul T hT δ ψ) := (hB.2.2 δ ψ).symm
        _ ≤ F φ := hB.2.1.mono_of_comonotone (tNormConstMul_le_of_eq_on_le T hT hψ_eq)
          (hψ_com.tNormConstMul_left T hT δ)
        _ < β := lt_midI hφ_lt
        _ = T δ η := by rw [T.comm, hηδ]
      have hFψ_lt : F ψ < η := by
        by_contra! hη_le; exact hTδ_lt.not_ge (T.mono le_rfl hη_le)
      refine ⟨⟨φ ⁻¹' Ioi ζ, isOpen_Ioi.preimage φ.continuous⟩, fun a ha ↦ ?_, fun B hB ↦ ?_⟩
      · change ζ < φ a; rw [mem_Upsilon_iff.mp hφ_ups a ha]; exact midI_lt hδ_lt_one
      · by_cases hB_bot : B.toCloseds = ⊥
        · simp only [hB_bot, ↓reduceIte]; exact nonneg'.trans_lt hFψ_lt
        · simp only [hB_bot, ↓reduceIte]
          have hmem : F ψ ∈ F '' Upsilon (B.toCloseds : Set X) :=
            ⟨ψ, fun x hxB ↦ mem_Upsilon_iff.mp hψ_ups x (hB hxB).le, rfl⟩
          exact (csInf_le (OrderBot.bddBelow _) hmem).trans_lt hFψ_lt

private lemma capacityOfInClassB_apply_of_ne_bot {X : Type*} [TopologicalSpace X]
    [T2Space X] [Nonempty X] (T : TNorm) (hT : Continuous fun p : I × I ↦ T p.1 p.2)
    (F : C(X, I) → I) (hB : InClassB T hT F) {A : Closeds X} (hA : A ≠ ⊥) :
    capacityOfInClassB T hT F hB A = sInf (F '' Upsilon (A : Set X)) := by
  classical
  change (@ite I (A = ⊥) (Classical.propDecidable _) 0 (sInf (F '' Upsilon (A : Set X)))) = _
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hA

private lemma tNormIntegral_capacityOfInClassB_le {X : Type*} [TopologicalSpace X]
    [T2Space X] [Nonempty X] (T : TNorm) (hT : Continuous fun p : I × I ↦ T p.1 p.2)
    (F : C(X, I) → I) (hB : InClassB T hT F) (φ : C(X, I)) :
    tNormIntegral T (capacityOfInClassB T hT F hB) φ ≤ F φ := by
  let ν := capacityOfInClassB T hT F hB
  rw [tNormIntegral_le_iff]
  intro t
  rcases le_or_gt t (F φ) with htle | hlt
  · exact (T.le_right _ t).trans htle
  · by_cases hlev : levelSet φ t = ⊥
    · rw [hlev, ν.map_bot, T.zero_left]; exact nonneg'
    · have ht_pos : 0 < t := nonneg'.trans_lt hlt
      have hk : Continuous (fun δ : I ↦ T (ν (levelSet φ t)) δ) :=
        hT.comp (continuous_const.prodMk continuous_id)
      let u : ℕ → I := fun n ↦
        ⟨(1 - 1 / ((n : ℝ) + 2)) * (t : ℝ),
          mul_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))) (nonneg t),
          (mul_le_mul_of_nonneg_right (sub_le_self 1 (by positivity)) (nonneg t)).trans
            (by simpa using le_one t)⟩
      have hu_lt : ∀ n : ℕ, u n < t := fun n ↦ by
        rw [← Subtype.coe_lt_coe]; dsimp [u]
        have hpos_t : (0 : ℝ) < (t : ℝ) := ht_pos
        have hinv : 0 < 1 / ((n : ℝ) + 2) := by positivity
        nlinarith
      have hu_le : ∀ n : ℕ, T (ν (levelSet φ t)) (u n) ≤ F φ := fun n ↦ by
        let δ : I := u n
        let ζ : I := if h : t < 1 then t else midI δ 1
        have hδζ : δ < ζ := by
          dsimp [ζ]; split_ifs
          · exact hu_lt n
          · exact lt_midI (lt_of_lt_of_le (hu_lt n) le_one')
        have hζ1 : ζ < 1 := by
          dsimp [ζ]; split_ifs with ht1
          · exact ht1
          · exact midI_lt (lt_of_lt_of_le (hu_lt n) le_one')
        have hζt : ζ ≤ t := by
          dsimp [ζ]; split_ifs with ht1
          · exact le_rfl
          · have ht1_eq : t = 1 := le_antisymm le_one' (not_lt.mp ht1); rw [ht1_eq]; exact le_one'
        obtain ⟨χ, hχ_ups, hχ_eq, hχ_com⟩ := exists_comonotone_mem_Upsilon_levelSet φ hδζ hζ1
        have hν_le : ν (levelSet φ t) ≤ F χ := by
          dsimp [ν]; rw [capacityOfInClassB_apply_of_ne_bot T hT F hB hlev]
          exact csInf_le (OrderBot.bddBelow _)
            ⟨χ, Upsilon_antitone (levelSet_antitone φ hζt) hχ_ups, rfl⟩
        calc
          T (ν (levelSet φ t)) δ ≤ T (F χ) δ := T.mono hν_le le_rfl
          _ = T δ (F χ) := T.comm _ _
          _ = F (tNormConstMul T hT δ χ) := (hB.2.2 δ χ).symm
          _ ≤ F φ := hB.2.1.mono_of_comonotone (tNormConstMul_le_of_eq_on_le T hT hχ_eq)
            (hχ_com.tNormConstMul_left T hT δ)
      have h_inv : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp
          (Filter.tendsto_add_atTop_nat 1)).congr fun n ↦ by dsimp; push_cast; ring
      have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) * (t : ℝ))
          Filter.atTop (𝓝 ((1 - 0) * (t : ℝ))) :=
        (tendsto_const_nhds.sub h_inv).mul tendsto_const_nhds
      have hu_tendsto : Filter.Tendsto u Filter.atTop (𝓝 t) :=
        tendsto_subtype_rng.mpr (by simpa [u] using h1)
      exact le_of_tendsto (hk.continuousAt.tendsto.comp hu_tendsto)
        (Filter.Eventually.of_forall hu_le)

private lemma foldl_sup_monotone_spec {X : Type*} [TopologicalSpace X] (T : TNorm)
    (hT : Continuous fun p : I × I ↦ T p.1 p.2) (F : C(X, I) → I) (hB : InClassB T hT F)
    (φ : C(X, I)) (a : I) {ι : Type*} (h : ι → C(I, I))
    (h_mono : ∀ i, Monotone (h i)) (h_lt : ∀ i, F ((h i).comp φ) < a) :
    ∀ (L : List ι) (acc : C(I, I)), Monotone acc → F (acc.comp φ) < a →
      Monotone ⇑(L.foldl (fun g i ↦ g ⊔ h i) acc) ∧
        F ((L.foldl (fun g i ↦ g ⊔ h i) acc).comp φ) < a ∧
        ∀ y : X, (φ y ≤ (acc.comp φ) y ∨ ∃ i ∈ L, φ y ≤ ((h i).comp φ) y) →
          φ y ≤ ((L.foldl (fun g i ↦ g ⊔ h i) acc).comp φ) y := by
  intro L
  induction L with
  | nil =>
    intro acc hacc_mono hacc_lt
    exact ⟨hacc_mono, hacc_lt,
      fun y hy ↦ hy.elim id fun ⟨_, hmem, _⟩ ↦ absurd hmem List.not_mem_nil⟩
  | cons i rest ih =>
    intro acc hacc_mono hacc_lt
    have hcom : Comonotone (acc.comp φ) ((h i).comp φ) :=
      Comonotone.comp_monotone_both φ hacc_mono (h_mono i)
    have hcomp_sup : (acc ⊔ h i).comp φ = acc.comp φ ⊔ (h i).comp φ := rfl
    have hstep_lt : F ((acc ⊔ h i).comp φ) < a := by
      rw [hcomp_sup, hB.2.1 hcom]; exact sup_lt_iff.mpr ⟨hacc_lt, h_lt i⟩
    obtain ⟨hres_mono, hres_lt, hres_le⟩ := ih (acc ⊔ h i) (hacc_mono.sup (h_mono i)) hstep_lt
    refine ⟨hres_mono, hres_lt, fun y hy ↦ hres_le y ?_⟩
    rcases hy with hy | ⟨j, hj, hy⟩
    · exact Or.inl (hy.trans (by rw [hcomp_sup]; exact le_sup_left))
    · rcases List.mem_cons.mp hj with rfl | hj_rest
      · exact Or.inl (hy.trans (by rw [hcomp_sup]; exact le_sup_right))
      · exact Or.inr ⟨j, hj_rest, hy⟩

private lemma exists_local_cover_ramp {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [Nonempty X] (T : TNorm) (hT : Continuous fun p : I × I ↦ T p.1 p.2)
    (F : C(X, I) → I) (hB : InClassB T hT F) (φ : C(X, I)) {t'₀ : I} {xₘ : X}
    (hxₘ_gt : t'₀ < φ xₘ) (hlt : tNormIntegral T (capacityOfInClassB T hT F hB) φ < F φ)
    (t : Icc (0 : I) t'₀) :
    ∃ h_t : C(I, I), Monotone h_t ∧ F (h_t.comp φ) < F φ ∧
      ∀ x : X, φ x = t.1 → φ x < (h_t.comp φ) x := by
  let ν := capacityOfInClassB T hT F hB
  let b : I := tNormIntegral T ν φ
  let a : I := F φ
  have ha_pos : 0 < a := nonneg'.trans_lt hlt
  have ht'₀_lt_one : t'₀ < 1 := hxₘ_gt.trans_le le_one'
  rcases t with ⟨t, -, ht_le⟩
  rcases eq_or_lt_of_le (nonneg' (t := t)) with rfl | ht_pos
  · let t' : I := midI 0 a
    refine ⟨ContinuousMap.const I t', fun _ _ _ ↦ le_rfl, ?_, fun x hx ↦ ?_⟩
    · have hconst : (ContinuousMap.const I t').comp φ = ContinuousMap.const X t' := by ext x; rfl
      rw [hconst, hB.map_const t']
      exact midI_lt ha_pos
    · simpa [hx] using lt_midI ha_pos
  · have ht_lt_one : t < 1 := ht_le.trans_lt ht'₀_lt_one
    have hνt_le : T (ν (levelSet φ t)) t ≤ b := le_tNormIntegral T ν φ t
    by_cases hνt_one : ν (levelSet φ t) = 1
    · have ht_lt_a : t < a := by
        have h1 := hνt_le
        rw [hνt_one, T.one_left] at h1
        exact h1.trans_lt hlt
      let t' : I := midI t a
      refine ⟨ContinuousMap.const I t', fun _ _ _ ↦ le_rfl, ?_, fun x hx ↦ ?_⟩
      · have hconst : (ContinuousMap.const I t').comp φ = ContinuousMap.const X t' := by
          ext x; rfl
        rw [hconst, hB.map_const t']
        exact midI_lt ht_lt_a
      · simpa [hx] using lt_midI ht_lt_a
    · have hνt_lt_one : ν (levelSet φ t) < 1 := lt_of_le_of_ne le_one' hνt_one
      obtain ⟨η_t, hη_t_gt, hTηt_lt⟩ := exists_gt_of_continuous_lt
        (hT.comp (continuous_id.prodMk continuous_const)) hνt_lt_one (hνt_le.trans_lt hlt)
      obtain ⟨s₀, hs₀_lt, hs₀_sub⟩ := exists_Ioc_subset_of_mem_nhds
        (upperSemicontinuous_capacity_levelSet ν φ t η_t hη_t_gt) ⟨0, ht_pos⟩
      let s : I := midI s₀ t
      have hs_lt : s < t := midI_lt hs₀_lt
      have hνs_lt : ν (levelSet φ s) < η_t := hs₀_sub ⟨lt_midI hs₀_lt, hs_lt.le⟩
      have hlev_s_ne : levelSet φ s ≠ ⊥ := by
        rw [← Closeds.coe_nonempty]
        exact ⟨xₘ, by
          rw [coe_levelSet, mem_preimage, mem_Ici]
          exact (hs_lt.trans (ht_le.trans_lt hxₘ_gt)).le⟩
      rw [capacityOfInClassB_apply_of_ne_bot T hT F hB hlev_s_ne] at hνs_lt
      obtain ⟨ψ, hψ_ups, hψ_lt⟩ := exists_mem_Upsilon_lt F hνs_lt
      let η_fun : C(X, I) := (zeroOneRamp s t).comp φ
      obtain ⟨hη_le, hη_com⟩ := zeroOneRamp_comp_le_and_comonotone φ hs_lt hψ_ups
      have hFη_lt : F η_fun < η_t := (hB.2.1.mono_of_comonotone hη_le hη_com).trans_lt hψ_lt
      obtain ⟨t', ht_lt_t', hTηt'_lt⟩ := exists_gt_of_continuous_lt
        (hT.comp (continuous_const.prodMk continuous_id)) ht_lt_one hTηt_lt
      refine ⟨tNormConstMul T hT t' (zeroOneRamp s t), ?_, ?_, fun x hx ↦ ?_⟩
      · intro y₁ y₂ hy
        rw [tNormConstMul_apply, tNormConstMul_apply]
        exact T.mono le_rfl (monotone_zeroOneRamp hs_lt hy)
      · have heq : (tNormConstMul T hT t' (zeroOneRamp s t)).comp φ =
            tNormConstMul T hT t' η_fun := by ext x; rfl
        rw [heq, hB.2.2 t' η_fun, T.comm]
        exact (T.mono hFη_lt.le le_rfl).trans_lt hTηt'_lt
      · simp only [ContinuousMap.comp_apply, tNormConstMul_apply, hx]
        rw [zeroOneRamp_of_ge hs_lt le_rfl, T.one_right]; exact ht_lt_t'

private lemma le_tNormIntegral_capacityOfInClassB {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [Nonempty X] (T : TNorm) (hT : Continuous fun p : I × I ↦ T p.1 p.2)
    (F : C(X, I) → I) (hB : InClassB T hT F) (φ : C(X, I)) :
    F φ ≤ tNormIntegral T (capacityOfInClassB T hT F hB) φ := by
  let ν := capacityOfInClassB T hT F hB
  by_contra! hlt
  set b : I := tNormIntegral T ν φ
  set a : I := F φ
  obtain ⟨xₘ, -, hxₘ⟩ := isCompact_univ.exists_isMaxOn univ_nonempty φ.continuous.continuousOn
  set m : I := φ xₘ
  have ha_le_m : a ≤ m :=
    (hB.2.1.mono_of_comonotone (fun x ↦ hxₘ (mem_univ x))
      (Comonotone.const_right φ m)).trans_eq (hB.map_const m)
  have hm_pos : 0 < m := (nonneg'.trans_lt hlt).trans_le ha_le_m
  let Sξ : Set I := {η : I | T η m = m}
  let ξ : I := sInf Sξ
  have hTξm : T ξ m = m :=
    (isClosed_singleton.preimage (hT.comp (continuous_id.prodMk continuous_const))).csInf_mem
      (⟨1, T.one_left m⟩ : Sξ.Nonempty) (OrderBot.bddBelow Sξ)
  have hξ_min : ∀ r : I, r < ξ → T r m < m := fun r hr ↦
    lt_of_le_of_ne (T.le_right r m) fun heq ↦ hr.not_ge (csInf_le (OrderBot.bddBelow Sξ) heq)
  have hξ_pos : 0 < ξ := pos_iff_ne_zero.mpr fun h0 ↦
    hm_pos.ne (by have h := hTξm; rw [h0, T.zero_left] at h; exact h)
  obtain ⟨γ, hmγ, -⟩ := tNorm_exists_eq_of_le_left T hT ha_le_m
  have hTξa : T ξ a = a := by
    calc T ξ a = T ξ (T m γ) := by rw [hmγ]
      _ = T (T ξ m) γ := (T.assoc ξ m γ).symm
      _ = a := by rw [hTξm, hmγ]
  obtain ⟨lam, hlam_lt, hb_lt_lam⟩ := exists_lt_of_continuous_gt
    (hT.comp (continuous_id.prodMk continuous_const)) hξ_pos (by dsimp; rw [hTξa]; exact hlt)
  let t₀ : I := T m lam
  have ht₀_lt_m : t₀ < m := by dsimp [t₀]; rw [T.comm m lam]; exact hξ_min lam hlam_lt
  have hb_lt_t₀ : b < t₀ :=
    hb_lt_lam.trans_le (by dsimp [t₀]; rw [T.comm m lam]; exact T.mono le_rfl ha_le_m)
  let t'₀ : I := midI t₀ m
  have ht₀_lt_t'₀ : t₀ < t'₀ := lt_midI ht₀_lt_m
  have ht'₀_lt_m : t'₀ < m := midI_lt ht₀_lt_m
  have hν_t₀_le : T (ν (levelSet φ t₀)) t₀ ≤ b := le_tNormIntegral T ν φ t₀
  have hν_t₀_lt_one : ν (levelSet φ t₀) < 1 := lt_of_le_of_ne le_one' fun heq ↦ by
    have h1 := hν_t₀_le; rw [heq, T.one_left] at h1; exact hb_lt_t₀.not_ge h1
  obtain ⟨η₁, hη₁_gt, hTη₁_lt⟩ := exists_gt_of_continuous_lt
    (hT.comp (continuous_id.prodMk continuous_const)) hν_t₀_lt_one (hν_t₀_le.trans_lt hb_lt_lam)
  have hlev_t₀_ne : levelSet φ t₀ ≠ ⊥ := by
    rw [← Closeds.coe_nonempty]
    exact ⟨xₘ, by rw [coe_levelSet, mem_preimage, mem_Ici]; exact ht₀_lt_m.le⟩
  rw [capacityOfInClassB_apply_of_ne_bot T hT F hB hlev_t₀_ne] at hη₁_gt
  obtain ⟨ψ₀, hψ₀_ups, hψ₀_lt⟩ := exists_mem_Upsilon_lt F hη₁_gt
  let ω : C(X, I) := (zeroOneRamp t₀ t'₀).comp φ
  obtain ⟨hω_le, hω_com⟩ := zeroOneRamp_comp_le_and_comonotone φ ht₀_lt_t'₀ hψ₀_ups
  have hFω_lt : F ω < η₁ := (hB.2.1.mono_of_comonotone hω_le hω_com).trans_lt hψ₀_lt
  have hTlam_mω : T lam (T m (F ω)) < T lam a := by
    calc T lam (T m (F ω)) = T (F ω) t₀ := by rw [← T.assoc, T.comm lam m, T.comm t₀]
      _ ≤ T η₁ t₀ := T.mono hFω_lt.le le_rfl
      _ < T lam a := hTη₁_lt
  have hTmω_lt : T m (F ω) < a := by
    by_contra! hge; exact hTlam_mω.not_ge (T.mono le_rfl hge)
  let h_ω : C(I, I) := tNormConstMul T hT m (zeroOneRamp t₀ t'₀)
  have h_ω_mono : Monotone h_ω := fun u₁ u₂ hu ↦ by
    rw [tNormConstMul_apply, tNormConstMul_apply]
    exact T.mono le_rfl (monotone_zeroOneRamp ht₀_lt_t'₀ hu)
  have h_ω_comp_lt : F (h_ω.comp φ) < a := by
    have heq : h_ω.comp φ = tNormConstMul T hT m ω := by ext x; rfl
    rw [heq, hB.2.2 m ω]; exact hTmω_lt
  choose h_t h_t_mono h_t_lt h_t_gt using exists_local_cover_ramp T hT F hB φ ht'₀_lt_m hlt
  let U : Icc (0 : I) t'₀ → Set X :=
    fun t ↦ {y : X | t'₀ < φ y} ∪ {y : X | φ y < ((h_t t).comp φ) y}
  have hU_open : ∀ t, IsOpen (U t) := fun t ↦
    (isOpen_Ioi.preimage φ.continuous).union (isOpen_lt φ.continuous ((h_t t).comp φ).continuous)
  have hU_cover : (univ : Set X) ⊆ ⋃ t : Icc (0 : I) t'₀, U t := fun x _ ↦ by
    rcases lt_or_ge t'₀ (φ x) with hgt | hle
    · exact mem_iUnion.mpr ⟨⟨0, le_rfl, nonneg'⟩, Or.inl hgt⟩
    · exact mem_iUnion.mpr ⟨⟨φ x, nonneg', hle⟩, Or.inr (h_t_gt ⟨φ x, nonneg', hle⟩ x rfl)⟩
  obtain ⟨S, hS_cover⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cover
  let h_sup : C(I, I) := S.toList.foldl (fun g t ↦ g ⊔ h_t t) h_ω
  obtain ⟨h_sup_mono, h_sup_lt, h_sup_le⟩ :=
    foldl_sup_monotone_spec T hT F hB φ a h_t h_t_mono h_t_lt S.toList h_ω h_ω_mono h_ω_comp_lt
  have hφ_le_sup : φ ≤ h_sup.comp φ := ContinuousMap.le_def.mpr fun y ↦ h_sup_le y <| by
    have hy_mem := hS_cover (mem_univ y)
    simp only [mem_iUnion, exists_prop] at hy_mem
    obtain ⟨t, htS, hy_gt | hy_lt⟩ := hy_mem
    · refine Or.inl ?_
      simp only [ContinuousMap.comp_apply, tNormConstMul_apply, h_ω]
      rw [zeroOneRamp_of_ge ht₀_lt_t'₀ (Subtype.coe_le_coe.mpr hy_gt.le), T.one_right]
      exact hxₘ (mem_univ y)
    · exact Or.inr ⟨t, Finset.mem_toList.mpr htS, hy_lt.le⟩
  exact lt_irrefl a ((hB.2.1.mono_of_comonotone hφ_le_sup
    (Comonotone.comp_monotone φ h_sup_mono).symm).trans_lt h_sup_lt)

/-- Characterization of class $\mathcal{B}$ on compact $T_2$ spaces: a functional
$F : C(X, I) \to I$ is normed, comonotonically maxitive, and $T$-homogeneous for a continuous
t-norm $T$ if and only if there exists a unique upper-semicontinuous capacity $\nu$ representing
$F$ via `tNormIntegral T ν`. -/
theorem inClassB_iff_existsUnique_tNormIntegral {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (T : TNorm) (hT : Continuous fun p : I × I ↦ T p.1 p.2) (F : C(X, I) → I) :
    InClassB T hT F ↔ ∃! ν : USCCapacity X, ∀ φ : C(X, I), F φ = tNormIntegral T ν φ := by
  rcases isEmpty_or_nonempty X with hEmpty | hNonempty
  · refine ⟨fun hB ↦ ?_, fun ⟨ν, _, _⟩ ↦ ?_⟩
    · have h01 : ContinuousMap.const X 0 = (1 : C(X, I)) :=
        ContinuousMap.ext fun x ↦ IsEmpty.elim hEmpty x
      have hconst := hB.map_const 0
      rw [h01, hB.1] at hconst
      exact absurd hconst.symm zero_ne_one
    · have htop : (⊤ : Closeds X) = ⊥ := Closeds.ext (Subsingleton.elim _ _)
      have h1 := ν.map_top
      rw [htop, ν.map_bot] at h1
      exact absurd h1 zero_ne_one
  · refine ⟨fun hB ↦ ?_, fun ⟨ν, hν, _⟩ ↦ ?_⟩
    · have hrep : ∀ φ : C(X, I), F φ = tNormIntegral T (capacityOfInClassB T hT F hB) φ :=
        fun φ ↦ le_antisymm (le_tNormIntegral_capacityOfInClassB T hT F hB φ)
          (tNormIntegral_capacityOfInClassB_le T hT F hB φ)
      exact ⟨capacityOfInClassB T hT F hB, hrep, fun ν' hν' ↦
        tNormIntegral_unique T fun φ ↦ (hν' φ).symm.trans (hrep φ)⟩
    · rw [show F = tNormIntegral T ν from funext hν]
      exact tNormIntegral_inClassB T hT ν

/-- Counterexample witnessing the erratum in `main.tex` (`line 304`):
for $m = 1$ and $T = T_{\mathrm{P}}$, the set $\{\eta \in [0, 1] \mid T(\eta, m) \le m\}$ equals
$[0, 1]$, so its infimum is $0$ and $T(0, m) = 0 \neq m$. -/
theorem erratum_line304_min_le_counterexample :
    {η : I | TNorm.product η 1 ≤ 1} = univ ∧
      sInf {η : I | TNorm.product η 1 ≤ 1} = 0 ∧
      TNorm.product (sInf {η : I | TNorm.product η 1 ≤ 1}) 1 ≠ 1 := by
  have hS : {η : I | TNorm.product η 1 ≤ 1} = univ := by ext η; simp [le_one']
  have hsInf : sInf {η : I | TNorm.product η 1 ≤ 1} = 0 := by
    rw [hS]; exact le_antisymm (csInf_le (OrderBot.bddBelow _) (mem_univ 0)) nonneg'
  refine ⟨hS, hsInf, ?_⟩
  rw [hsInf, TNorm.zero_left]; exact zero_ne_one

/-- Every functional in class $\mathcal{B}$ on a compact $T_2$ space is monotone. -/
theorem inClassB_monotone {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {T : TNorm} {hT : Continuous fun p : I × I ↦ T p.1 p.2} {F : C(X, I) → I}
    (hB : InClassB T hT F) : Monotone F := by
  obtain ⟨ν, hν, -⟩ := (inClassB_iff_existsUnique_tNormIntegral T hT F).mp hB
  intro φ ψ hφψ; rw [hν φ, hν ψ]; exact tNormIntegral_monotone T ν hφψ

/-- On a compact $T_2$ space, classes $\mathcal{B}$ and $\mathcal{T}^\ast(X)$ coincide: global
monotonicity follows from normalization, comonotone maxitivity, and $T$-homogeneity. -/
theorem inClassB_iff_inClassT {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {T : TNorm} {hT : Continuous fun p : I × I ↦ T p.1 p.2} {F : C(X, I) → I} :
    InClassB T hT F ↔ InClassT T hT F :=
  ⟨fun hB ↦ ⟨hB.1, inClassB_monotone hB, hB.2.1, hB.2.2⟩, InClassT.inClassB⟩

/-- Characterization of class $\mathcal{T}^\ast(X)$ on compact $T_2$ spaces via unique
representation as a t-normed integral. -/
theorem inClassT_iff_existsUnique_tNormIntegral {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (T : TNorm) (hT : Continuous fun p : I × I ↦ T p.1 p.2) (F : C(X, I) → I) :
    InClassT T hT F ↔ ∃! ν : USCCapacity X, ∀ φ : C(X, I), F φ = tNormIntegral T ν φ :=
  inClassB_iff_inClassT.symm.trans (inClassB_iff_existsUnique_tNormIntegral T hT F)

end GeneralCharacterization

/-! ### Non-vacuity witness on the unit interval -/

section NonVacuity

/-- Concrete non-vacuity witness on `unitInterval`: applying
`inClassB_iff_existsUnique_tNormIntegral` with `TNorm.product` to the t-normed integrals of
`possibilityUSCCapacity` and `diracUSCCapacity 0` yields two distinct functionals in class
$\mathcal{B}$, each represented by a unique upper-semicontinuous capacity. -/
theorem inClassB_characterization_witness_unitInterval :
    InClassB TNorm.product TNorm.continuous_product
      (tNormIntegral TNorm.product (possibilityUSCCapacity (X := I))) ∧
    (∃! ν : USCCapacity I, ∀ φ : C(I, I),
      tNormIntegral TNorm.product (possibilityUSCCapacity (X := I)) φ =
        tNormIntegral TNorm.product ν φ) ∧
    InClassB TNorm.product TNorm.continuous_product
      (tNormIntegral TNorm.product (diracUSCCapacity (0 : I))) ∧
    (∃! ν : USCCapacity I, ∀ φ : C(I, I),
      tNormIntegral TNorm.product (diracUSCCapacity (0 : I)) φ =
        tNormIntegral TNorm.product ν φ) ∧
    tNormIntegral TNorm.product (possibilityUSCCapacity (X := I)) ≠
      tNormIntegral TNorm.product (diracUSCCapacity (0 : I)) := by
  have hposs :=
    tNormIntegral_inClassB TNorm.product TNorm.continuous_product (possibilityUSCCapacity (X := I))
  have hdirac :=
    tNormIntegral_inClassB TNorm.product TNorm.continuous_product (diracUSCCapacity (0 : I))
  refine ⟨hposs,
    (inClassB_iff_existsUnique_tNormIntegral TNorm.product TNorm.continuous_product _).mp hposs,
    hdirac,
    (inClassB_iff_existsUnique_tNormIntegral TNorm.product TNorm.continuous_product _).mp hdirac,
    fun h ↦ ?_⟩
  have heval := congrFun h (ContinuousMap.id I)
  rw [tNormIntegral_diracUSCCapacity] at heval
  have hne_bot : levelSet (ContinuousMap.id I) (1 : I) ≠ ⊥ := by
    rw [← Closeds.coe_nonempty]
    exact ⟨(1 : I), le_rfl⟩
  have hge_one : (1 : I) ≤
      tNormIntegral TNorm.product (possibilityUSCCapacity (X := I)) (ContinuousMap.id I) := by
    calc (1 : I) = TNorm.product
          (possibilityUSCCapacity (levelSet (ContinuousMap.id I) (1 : I))) (1 : I) := by
          rw [possibilityUSCCapacity_apply_of_ne_bot hne_bot, TNorm.one_left]
      _ ≤ tNormIntegral TNorm.product (possibilityUSCCapacity (X := I)) (ContinuousMap.id I) :=
          le_tNormIntegral TNorm.product (possibilityUSCCapacity (X := I)) (ContinuousMap.id I) 1
  rw [heval, ContinuousMap.id_apply] at hge_one
  exact zero_ne_one (le_antisymm nonneg' hge_one)

end NonVacuity

end Papers.arxiv_2208_07152
