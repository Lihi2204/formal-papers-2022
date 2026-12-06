module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoin Long, Laurentiu Ploscaru, "A bipartite
   version of the Erd\H{o}s $-$ McKay conjecture", arXiv:2207.12874,
   https://arxiv.org/abs/2207.12874v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12874.Neighborhoods
public import PaperLib.Probability.Combinatorics.LittlewoodOfford

import Papers.arxiv_2207_12874.MarkovModular
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Breaking Modular Obstructions in Random Vertex Subsets

This module formalizes Lemma 3.5 from Section 3.3 ("Breaking modular
obstructions") of Eoin Long and Laurențiu Ploscaru (`main.tex`,
`arXiv:2207.12874v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_12874.modular_lem`: given `d > 1` and `ε > 0`, there exist `L, D > 0`
  such that whenever `u : Fin L → V₁` has pairwise private neighborhoods `S_i` of size at least
  `D`, a uniformly random subset `W ⊆ V₂` hits every residue class `k (mod m)` (`2 ≤ m ≤ d`,
  `0 ≤ k ≤ m`) among the degrees `{bipDeg G W (u i) : i : Fin L}` with probability at least
  `1 - ε`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2207.12874v2`), Section 3.3:
- Lemma 3.5 (lines 566–584): `modular_lem`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_12874

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Finset NNReal Topology

private lemma nat_add_modEq_iff {m N c k : ℕ} (hm : 0 < m) :
    N + c ≡ k [MOD m] ↔ N % m = (m - c % m + k % m) % m := by
  have hcm : c % m < m := Nat.mod_lt c hm
  have hkm : k % m < m := Nat.mod_lt k hm
  constructor
  · intro h
    change (N + c) % m = k % m at h
    have h1 : ((N + c) % m + (m - c % m)) % m = (k % m + (m - c % m)) % m := by rw [h]
    rw [Nat.add_mod N c m, Nat.mod_add_mod, add_assoc, Nat.add_sub_cancel' hcm.le,
      Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt N hm)] at h1
    rw [h1, add_comm]
  · intro h
    change (N + c) % m = k % m
    rw [Nat.add_mod, h, Nat.mod_add_mod, add_right_comm, Nat.sub_add_cancel hcm.le,
      add_comm m (k % m), Nat.add_mod_right, Nat.mod_eq_of_lt hkm]

private lemma measureReal_boolCount_mod_eq_fin {α : Type*} [Fintype α] (m r : ℕ) :
    (uniformBoolCubeMeasure α).real {x | #{i | x i = true} % m = r} =
      (uniformBoolCubeMeasure (Fin (Fintype.card α))).real
        {y | #{i | y i = true} % m = r} := by
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  let eqv := MeasurableEquiv.piCongrLeft (fun _ : α ↦ Bool) e
  have heqv : MeasurePreserving eqv (uniformBoolCubeMeasure (Fin (Fintype.card α)))
      (uniformBoolCubeMeasure α) := by
    have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) :=
      ⟨by simp [Measure.uniformOfFinset_apply, ENNReal.div_self]⟩
    rw [uniformBoolCubeMeasure_def, uniformBoolCubeMeasure_def]
    exact measurePreserving_piCongrLeft
      (fun _ : α ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)) e
  have hpre : eqv ⁻¹' {x : α → Bool | #{i | x i = true} % m = r} =
      {y : Fin (Fintype.card α) → Bool | #{i | y i = true} % m = r} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hcard : #{i : α | eqv y i = true} = #{j : Fin (Fintype.card α) | y j = true} := by
      rw [Finset.card_filter, Finset.card_filter]
      refine (e.sum_comp (fun i : α ↦ if eqv y i = true then 1 else 0)).symm.trans ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hevj : eqv y (e j) = y j := by
        simp [eqv, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
      simp [hevj]
    rw [hcard]
  rw [← heqv.measureReal_preimage MeasurableSet.of_discrete.nullMeasurableSet, hpre]

private lemma bipDeg_piEquiv_eq_of_disjoint {V₁ V₂ : Type*} [Fintype V₂] [DecidableEq V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) {T : Finset V₂} {u₀ : V₁}
    (hdisj : Disjoint (bipNbr G Finset.univ u₀) T)
    (x : {v : V₂ // v ∈ T} → Bool) (y : {v : V₂ // v ∉ T} → Bool) :
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V₂ ↦ Bool) (· ∈ T)
    bipDeg G (Finset.univ.filter fun v ↦ e.symm (x, y) v = true) u₀ =
      bipDeg G (Finset.univ.filter fun v ↦ e.symm (fun _ ↦ false, y) v = true) u₀ := by
  intro e
  rw [bipDeg_def, bipDeg_def]
  congr 1
  ext v
  simp only [mem_bipNbr, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨hv, hadj⟩ <;> refine ⟨?_, hadj⟩
  · have hv' : v ∈ bipNbr G Finset.univ u₀ :=
      (mem_bipNbr G Finset.univ u₀ v).mpr ⟨Finset.mem_univ v, hadj⟩
    have hvT : v ∉ T := Finset.disjoint_left.mp hdisj hv'
    simpa [e, MeasurableEquiv.piEquivPiSubtypeProd, hvT] using hv
  · have hv' : v ∈ bipNbr G Finset.univ u₀ :=
      (mem_bipNbr G Finset.univ u₀ v).mpr ⟨Finset.mem_univ v, hadj⟩
    have hvT : v ∉ T := Finset.disjoint_left.mp hdisj hv'
    simpa [e, MeasurableEquiv.piEquivPiSubtypeProd, hvT] using hv

private lemma bipDeg_piEquiv_add_of_subset {V₁ V₂ : Type*} [Fintype V₂] [DecidableEq V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) {T : Finset V₂} {u₀ : V₁}
    (hsub : T ⊆ bipNbr G Finset.univ u₀)
    (x : {v : V₂ // v ∈ T} → Bool) (y : {v : V₂ // v ∉ T} → Bool) :
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V₂ ↦ Bool) (· ∈ T)
    bipDeg G (Finset.univ.filter fun v ↦ e.symm (x, y) v = true) u₀ =
      #{v : {v : V₂ // v ∈ T} | x v = true} +
        bipDeg G (Finset.univ.filter fun v ↦ e.symm (fun _ ↦ false, y) v = true) u₀ := by
  intro e
  let W := Finset.univ.filter fun v ↦ e.symm (x, y) v = true
  let W₀ := Finset.univ.filter fun v ↦ e.symm (fun _ ↦ false, y) v = true
  have hsplit : (W ∩ T) ∪ (W \ T) = W := by
    ext v
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hdisj : Disjoint (W ∩ T) (W \ T) := disjoint_inf_sdiff
  rw [show bipDeg G W u₀ = bipDeg G (W ∩ T) u₀ + bipDeg G (W \ T) u₀ by
    rw [← bipDeg_union G hdisj u₀, hsplit]]
  have hW₀ : W \ T = W₀ := by
    ext v
    simp only [W, W₀, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hv : v ∈ T
    · simp [e, MeasurableEquiv.piEquivPiSubtypeProd, hv]
    · simp [e, MeasurableEquiv.piEquivPiSubtypeProd, hv]
  have hWT : bipNbr G (W ∩ T) u₀ = W ∩ T := by
    ext v
    simp only [mem_bipNbr, and_iff_left_iff_imp]
    intro hv
    exact ((mem_bipNbr G Finset.univ u₀ v).mp (hsub (Finset.mem_inter.mp hv).2)).2
  have hcard : (W ∩ T).card = #{v : {v : V₂ // v ∈ T} | x v = true} := by
    refine Finset.card_bij (fun v hv ↦ ⟨v, (Finset.mem_inter.mp hv).2⟩) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hvW : v ∈ W := (Finset.mem_inter.mp hv).1
      have hvT : v ∈ T := (Finset.mem_inter.mp hv).2
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hvW
      simpa [e, MeasurableEquiv.piEquivPiSubtypeProd, hvT] using hvW
    · intro v₁ _ v₂ _ h
      exact congrArg Subtype.val h
    · rintro ⟨v, hvT⟩ hvx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvx
      refine ⟨v, Finset.mem_inter.mpr ⟨?_, hvT⟩, rfl⟩
      simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [e, MeasurableEquiv.piEquivPiSubtypeProd, hvT] using hvx
  rw [bipDeg_def, hWT, hcard, hW₀]

private noncomputable def avoidSet {V₁ V₂ : Type*} [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) {L : ℕ} (u : Fin L → V₁) (m k l : ℕ) : Set (V₂ → Bool) :=
  {b : V₂ → Bool | ∀ i : Fin L, i.1 < l →
    ¬ (bipDeg G (Finset.univ.filter fun v ↦ b v = true) (u i) ≡ k [MOD m])}

private noncomputable def privNbr {V₁ V₂ : Type*} [Fintype V₂] [DecidableEq V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) {L : ℕ} (u : Fin L → V₁) (i : Fin L) : Finset V₂ :=
  bipNbr G Finset.univ (u i) \
    (Finset.univ.filter (fun j : Fin L ↦ j < i)).biUnion (fun j ↦ bipNbr G Finset.univ (u j))

private lemma measureReal_avoidSet_step {d m k n₀ L l : ℕ} (hm : 2 ≤ m) (hmd : m ≤ d)
    (hl : l < L) {V₁ V₂ : Type*} [Fintype V₂] [DecidableEq V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (u : Fin L → V₁)
    (hcard : n₀ ≤ (privNbr G u ⟨l, hl⟩).card)
    (hmod : ∀ n : ℕ, n₀ ≤ n → ∀ r < m,
      (1 : ℝ) / ((m : ℝ) + 1) ≤
        (uniformBoolCubeMeasure (Fin n)).real {x | #{i | x i = true} % m = r}) :
    (uniformBoolCubeMeasure V₂).real (avoidSet G u m k (l + 1)) ≤
      (1 - (1 : ℝ) / ((d : ℝ) + 1)) * (uniformBoolCubeMeasure V₂).real (avoidSet G u m k l) := by
  let i₀ : Fin L := ⟨l, hl⟩
  let T : Finset V₂ := privNbr G u i₀
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V₂ ↦ Bool) (· ∈ T)
  let μT := uniformBoolCubeMeasure {v : V₂ // v ∈ T}
  let μTc := uniformBoolCubeMeasure {v : V₂ // v ∉ T}
  have he : MeasurePreserving e (uniformBoolCubeMeasure V₂) (μT.prod μTc) := by
    have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Bool)) :=
      ⟨by simp [Measure.uniformOfFinset_apply, ENNReal.div_self]⟩
    dsimp only [μT, μTc]
    rw [uniformBoolCubeMeasure_def, uniformBoolCubeMeasure_def, uniformBoolCubeMeasure_def]
    convert measurePreserving_piEquivPiSubtypeProd
      (fun _ : V₂ ↦ Measure.uniformOfFinset (Finset.univ : Finset Bool)) (· ∈ T)
  have he_symm : MeasurePreserving e.symm (μT.prod μTc) (uniformBoolCubeMeasure V₂) := he.symm
  let E_prev : Set ({v : V₂ // v ∉ T} → Bool) :=
    {y | e.symm (fun _ ↦ false, y) ∈ avoidSet G u m k l}
  have hdisj : ∀ i : Fin L, i.1 < l → Disjoint (bipNbr G Finset.univ (u i)) T := by
    intro i hi
    refine Finset.disjoint_left.mpr fun v hv hvT ↦ ?_
    have hi₀ : i < i₀ := hi
    have hmem : v ∈ (Finset.univ.filter (fun j : Fin L ↦ j < i₀)).biUnion
        (fun j ↦ bipNbr G Finset.univ (u j)) :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi₀⟩, hv⟩
    exact (Finset.mem_sdiff.mp hvT).2 hmem
  have hsub : T ⊆ bipNbr G Finset.univ (u i₀) := Finset.sdiff_subset
  have hpre_l : e.symm ⁻¹' avoidSet G u m k l = Set.univ ×ˢ E_prev := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, E_prev, avoidSet,
      Set.mem_ofPred_eq]
    constructor <;> intro h i hi
    · rw [← bipDeg_piEquiv_eq_of_disjoint G (hdisj i hi) x y]
      exact h i hi
    · rw [bipDeg_piEquiv_eq_of_disjoint G (hdisj i hi) x y]
      exact h i hi
  have hmeas_l : uniformBoolCubeMeasure V₂ (avoidSet G u m k l) = μTc E_prev := by
    rw [← he_symm.measure_preimage (MeasurableSet.of_discrete.nullMeasurableSet), hpre_l,
      Measure.prod_prod, measure_univ, one_mul]
  let c : ({v : V₂ // v ∉ T} → Bool) → ℕ := fun y ↦
    bipDeg G (Finset.univ.filter fun v ↦ e.symm (fun _ ↦ false, y) v = true) (u i₀)
  let target : ({v : V₂ // v ∉ T} → Bool) → ℕ := fun y ↦ (m - c y % m + k % m) % m
  have hm_pos : 0 < m := by omega
  have hpre_succ : ∀ x y, (x, y) ∈ e.symm ⁻¹' avoidSet G u m k (l + 1) ↔
      y ∈ E_prev ∧ #{v : {v : V₂ // v ∈ T} | x v = true} % m ≠ target y := by
    intro x y
    simp only [Set.mem_preimage, avoidSet, Set.mem_ofPred_eq, E_prev]
    constructor
    · intro h
      refine ⟨fun i hi ↦ ?_, ?_⟩
      · rw [← bipDeg_piEquiv_eq_of_disjoint G (hdisj i hi) x y]
        exact h i (Nat.lt_succ_of_lt hi)
      · have h0 := h i₀ (Nat.lt_succ_self l)
        rw [bipDeg_piEquiv_add_of_subset G hsub x y, nat_add_modEq_iff hm_pos] at h0
        exact h0
    · rintro ⟨hy, hne⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | hi_eq
      · rw [bipDeg_piEquiv_eq_of_disjoint G (hdisj i hi_lt) x y]
        exact hy i hi_lt
      · have hi₀ : i = i₀ := Fin.ext hi_eq
        subst hi₀
        rw [bipDeg_piEquiv_add_of_subset G hsub x y, nat_add_modEq_iff hm_pos]
        exact hne
  let p : ℝ := 1 - (1 : ℝ) / ((d : ℝ) + 1)
  have hp0 : 0 ≤ p := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ d + 1)
    have hdiv : (1 : ℝ) / ((d : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hd1 (by linarith)
    linarith
  have hstep_y : ∀ y, μT ((Prod.mk · y) ⁻¹' (e.symm ⁻¹' avoidSet G u m k (l + 1))) ≤
      Set.indicator E_prev (fun _ ↦ ENNReal.ofReal p) y := by
    intro y
    by_cases hy : y ∈ E_prev
    · have hslice : (Prod.mk · y) ⁻¹' (e.symm ⁻¹' avoidSet G u m k (l + 1)) =
          {x : {v : V₂ // v ∈ T} → Bool | #{v | x v = true} % m = target y}ᶜ := by
        ext x
        simp [hpre_succ, hy]
      rw [hslice, Set.indicator_of_mem hy]
      have hTcard : n₀ ≤ Fintype.card {v : V₂ // v ∈ T} := by simpa [Fintype.card_coe] using hcard
      have hbound := hmod (Fintype.card {v : V₂ // v ∈ T}) hTcard (target y) (Nat.mod_lt _ hm_pos)
      rw [← measureReal_boolCount_mod_eq_fin] at hbound
      have hmd_real : (m : ℝ) + 1 ≤ (d : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmd 1
      have hm_pos_real : (0 : ℝ) < (m : ℝ) + 1 := by exact_mod_cast (by omega : 0 < m + 1)
      have hinv : (1 : ℝ) / ((d : ℝ) + 1) ≤ (1 : ℝ) / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le hm_pos_real hmd_real
      have hreal_le : μT.real
          {x : {v : V₂ // v ∈ T} → Bool | #{v | x v = true} % m = target y}ᶜ ≤ p := by
        rw [measureReal_compl MeasurableSet.of_discrete, measureReal_def, measure_univ,
          ENNReal.toReal_one]
        linarith
      rw [measureReal_def] at hreal_le
      rw [← ENNReal.ofReal_toReal (measure_ne_top μT
        {x : {v : V₂ // v ∈ T} → Bool | #{v | x v = true} % m = target y}ᶜ)]
      exact ENNReal.ofReal_le_ofReal hreal_le
    · have hslice : (Prod.mk · y) ⁻¹' (e.symm ⁻¹' avoidSet G u m k (l + 1)) = ∅ := by
        ext x
        simp [hpre_succ, hy]
      simp [hslice, hy]
  have hmeas_succ : uniformBoolCubeMeasure V₂ (avoidSet G u m k (l + 1)) ≤
      ENNReal.ofReal p * uniformBoolCubeMeasure V₂ (avoidSet G u m k l) := by
    rw [← he_symm.measure_preimage (MeasurableSet.of_discrete.nullMeasurableSet),
      Measure.prod_apply_symm MeasurableSet.of_discrete]
    refine (lintegral_mono hstep_y).trans ?_
    rw [lintegral_indicator MeasurableSet.of_discrete, setLIntegral_const, hmeas_l]
  have hreal_succ := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top _ _)) hmeas_succ
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp0] at hreal_succ
  exact hreal_succ

private lemma measureReal_avoidSet_le_pow {d m k n₀ L : ℕ} (hm : 2 ≤ m) (hmd : m ≤ d)
    {V₁ V₂ : Type*} [Fintype V₂] [DecidableEq V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (u : Fin L → V₁)
    (hcard : ∀ i : Fin L, n₀ ≤ (privNbr G u i).card)
    (hmod : ∀ n : ℕ, n₀ ≤ n → ∀ r < m,
      (1 : ℝ) / ((m : ℝ) + 1) ≤
        (uniformBoolCubeMeasure (Fin n)).real {x | #{i | x i = true} % m = r}) :
    ∀ l : ℕ, l ≤ L →
      (uniformBoolCubeMeasure V₂).real (avoidSet G u m k l) ≤
        (1 - (1 : ℝ) / ((d : ℝ) + 1)) ^ l := by
  intro l hl
  induction l with
  | zero =>
    have h0 : avoidSet G u m k 0 = Set.univ := by
      ext b; simp [avoidSet]
    simp [h0, measureReal_def]
  | succ l ih =>
    have hlL : l < L := hl
    have hstep := measureReal_avoidSet_step (k := k) hm hmd hlL G u (hcard ⟨l, hlL⟩) hmod
    have ih' := ih (Nat.le_of_lt hlL)
    have hp0 : 0 ≤ 1 - (1 : ℝ) / ((d : ℝ) + 1) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ d + 1)
      have hdiv : (1 : ℝ) / ((d : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hd1 (by linarith)
      linarith
    calc (uniformBoolCubeMeasure V₂).real (avoidSet G u m k (l + 1))
        ≤ (1 - (1 : ℝ) / ((d : ℝ) + 1)) *
            (uniformBoolCubeMeasure V₂).real (avoidSet G u m k l) := hstep
      _ ≤ (1 - (1 : ℝ) / ((d : ℝ) + 1)) * (1 - (1 : ℝ) / ((d : ℝ) + 1)) ^ l :=
          mul_le_mul_of_nonneg_left ih' hp0
      _ = (1 - (1 : ℝ) / ((d : ℝ) + 1)) ^ (l + 1) := by rw [pow_succ']

/-- Lemma 3.5: given `d > 1` and `ε > 0`, there exist `L, D > 0` such that
for any bipartite graph `G` on `V₁ ⊕ V₂` and vertices `u : Fin L → V₁` whose disjoint private
neighborhoods `N_G(u i) \ ⋃_{j < i} N_G(u j)` each have size at least `D`, a uniformly random
subset `W ⊆ V₂` hits every congruence class `k (mod m)` (`2 ≤ m ≤ d`, `0 ≤ k ≤ m`) among the
degrees `bipDeg G W (u i)` with probability at least `1 - ε`. -/
theorem modular_lem {d : ℕ} (hd : 1 < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ L D : ℕ, 0 < L ∧ 0 < D ∧
      ∀ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₂]
        (G : SimpleGraph (V₁ ⊕ V₂)) (u : Fin L → V₁),
        (∀ i : Fin L,
          D ≤ (bipNbr G Finset.univ (u i) \
            (Finset.univ.filter (fun j : Fin L ↦ j < i)).biUnion
              (fun j ↦ bipNbr G Finset.univ (u j))).card) →
        1 - ε ≤ (uniformBoolCubeMeasure V₂).real
          {b : V₂ → Bool | ∀ m k : ℕ, 2 ≤ m → m ≤ d → k ≤ m →
            ∃ i : Fin L, bipDeg G (Finset.univ.filter fun v ↦ b v = true) (u i) ≡ k [MOD m]} := by
  have hmod_all : ∀ m ∈ Finset.Icc 2 d, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ r < m,
      (1 : ℝ) / ((m : ℝ) + 1) ≤
        (uniformBoolCubeMeasure (Fin n)).real {x | #{i | x i = true} % m = r} := by
    intro m hm
    obtain ⟨n₀, hn₀⟩ := exists_card_uniformSubset_modEq_bounds.{0} (Finset.mem_Icc.mp hm).1
    exact ⟨n₀, fun n hn r hr ↦ (hn₀ (α := Fin n) (by simpa using hn) r hr).1⟩
  choose! n₀ hn₀ using hmod_all
  let D : ℕ := max 1 ((Finset.Icc 2 d).sup n₀)
  have hD_pos : 0 < D := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  let p : ℝ := 1 - (1 : ℝ) / ((d : ℝ) + 1)
  have hp0 : 0 ≤ p := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ d + 1)
    have hdiv : (1 : ℝ) / ((d : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hd1 (by linarith)
    linarith
  have hp1 : p < 1 := by
    have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by exact_mod_cast (by omega : 0 < d + 1)
    have hdiv : (0 : ℝ) < 1 / ((d : ℝ) + 1) := one_div_pos.mpr hd1
    linarith
  have htend : Tendsto (fun n : ℕ ↦ ((d : ℝ) + 1) ^ 2 * p ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ((d : ℝ) + 1) ^ 2)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hp0 hp1)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  let L : ℕ := max 1 L₀
  have hL_pos : 0 < L := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  have hL_bound : ((d : ℝ) + 1) ^ 2 * p ^ L ≤ ε := (hL₀ L (le_max_right 1 L₀)).le
  refine ⟨L, D, hL_pos, hD_pos, fun {V₁ V₂} _ _ _ G u hu ↦ ?_⟩
  let good : Set (V₂ → Bool) :=
    {b : V₂ → Bool | ∀ m k : ℕ, 2 ≤ m → m ≤ d → k ≤ m →
      ∃ i : Fin L, bipDeg G (Finset.univ.filter fun v ↦ b v = true) (u i) ≡ k [MOD m]}
  let pairs : Finset (ℕ × ℕ) := Finset.Icc 2 d ×ˢ Finset.Icc 0 d
  have hcompl_sub : goodᶜ ⊆ ⋃ q ∈ pairs, avoidSet G u q.1 q.2 L := by
    intro b hb
    simp only [Set.mem_compl_iff, good, Set.mem_ofPred_eq, not_forall, not_exists] at hb
    rcases hb with ⟨m, k, hm2, hmd, hkm, hno⟩
    refine Set.mem_iUnion₂.mpr ⟨(m, k), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hm2, hmd⟩, Finset.mem_Icc.mpr ⟨Nat.zero_le k, hkm.trans hmd⟩⟩, ?_⟩
    simp only [avoidSet, Set.mem_ofPred_eq]
    intro i _
    exact hno i
  have hpairs_card : (pairs.card : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by
    have h1 : (Finset.Icc 2 d).card ≤ d + 1 := by simp [Nat.card_Icc]; omega
    have h2 : (Finset.Icc 0 d).card ≤ d + 1 := by simp [Nat.card_Icc]
    have hmul : pairs.card ≤ (d + 1) ^ 2 := by
      rw [Finset.card_product, sq]
      exact Nat.mul_le_mul h1 h2
    exact_mod_cast hmul
  have hpair_bound : ∀ q ∈ pairs,
      (uniformBoolCubeMeasure V₂).real (avoidSet G u q.1 q.2 L) ≤ p ^ L := by
    intro ⟨m, k⟩ hq
    have hmem : m ∈ Finset.Icc 2 d := (Finset.mem_product.mp hq).1
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hmem).1
    have hmd : m ≤ d := (Finset.mem_Icc.mp hmem).2
    have hn₀m : n₀ m ≤ D := le_trans (Finset.le_sup hmem) (le_max_right 1 _)
    have hcard : ∀ i : Fin L, n₀ m ≤ (privNbr G u i).card := fun i ↦ by
      refine le_trans hn₀m ?_
      simpa [privNbr] using hu i
    exact measureReal_avoidSet_le_pow hm2 hmd G u hcard (hn₀ m hmem) L le_rfl
  have hbad_le : (uniformBoolCubeMeasure V₂).real goodᶜ ≤ ε := by
    calc (uniformBoolCubeMeasure V₂).real goodᶜ
        ≤ (uniformBoolCubeMeasure V₂).real (⋃ q ∈ pairs, avoidSet G u q.1 q.2 L) :=
          measureReal_mono hcompl_sub (measure_ne_top _ _)
      _ ≤ ∑ q ∈ pairs, (uniformBoolCubeMeasure V₂).real (avoidSet G u q.1 q.2 L) :=
          measureReal_biUnion_finset_le pairs _
      _ ≤ ∑ _ ∈ pairs, p ^ L := Finset.sum_le_sum hpair_bound
      _ = (pairs.card : ℝ) * p ^ L := by simp
      _ ≤ ((d : ℝ) + 1) ^ 2 * p ^ L := mul_le_mul_of_nonneg_right hpairs_card (pow_nonneg hp0 L)
      _ ≤ ε := hL_bound
  rw [measureReal_compl MeasurableSet.of_discrete, measureReal_def, measure_univ,
    ENNReal.toReal_one] at hbad_le
  linarith

end Papers.arxiv_2207_12874
