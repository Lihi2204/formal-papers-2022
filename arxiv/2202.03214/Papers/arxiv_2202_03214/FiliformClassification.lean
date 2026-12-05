module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ceballos, David A. Towers, "Abelian
   subalgebras and ideals of maximal dimension in Zinbiel algebras", arXiv:2202.03214,
   https://arxiv.org/abs/2202.03214, DOI: https://doi.org/10.1080/00927872.2022.2134409.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2202_03214.FiliformModelIdeals

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classification of Complex Filiform Zinbiel Algebras ($n \ge 5$)

Direct proof of the Adashev–Khudoyberdiyev–Omirov classification theorem for $n$-dimensional
complex filiform ($1$-filiform) Zinbiel algebras with $n \ge 5$ (`filiform_classification_ge_five`)
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_03214.filiform_classification_ge_five`

## Source correspondence

- `main.tex` (`arXiv:2202.03214`):
  - Section 4, classification of $n$-dimensional complex filiform Zinbiel algebras for $n \ge 5$
    citing `[AKO]` Theorem 2.2 (L219–222).
-/

public section

namespace Papers.arxiv_2202_03214

section FiliformClassification

variable {A : Type*} [AddCommGroup A] [Module ℂ A] [Module.Finite ℂ A]

private theorem exists_sq_not_mem_lowerSeries_three {Z : ZinbielAlgebra ℂ A}
    (hZ : IsPFiliform Z 1) (hn : 5 ≤ Module.finrank ℂ A) :
    ∃ u : A, Z.prec u u ∉ lowerSeries Z 3 := by
  by_contra h
  push Not at h
  have hsym : ∀ x y : A, Z.prec x y + Z.prec y x ∈ lowerSeries Z 3 := fun x y ↦ by
    have heq : Z.prec x y + Z.prec y x =
        Z.prec (x + y) (x + y) - Z.prec x x - Z.prec y y := by
      simp only [map_add, LinearMap.add_apply]; abel
    rw [heq]
    exact (lowerSeries Z 3).sub_mem ((lowerSeries Z 3).sub_mem (h (x + y)) (h x)) (h y)
  obtain ⟨b, _, hb_ls, hb_step⟩ := hZ.exists_basis_prec_eq_succ
  let e₀ := b ⟨0, by omega⟩; let e₁ := b ⟨1, by omega⟩; let e₂ := b ⟨2, by omega⟩
  let e₃ := b ⟨3, by omega⟩; let e₄ := b ⟨4, by omega⟩
  have he₂_2 : e₂ ∈ lowerSeries Z 2 := (hb_ls 2 (by omega) (by omega) (by omega)).1
  have he₄_not_5 : e₄ ∉ lowerSeries Z 5 := (hb_ls 4 (by omega) (by omega) (by omega)).2
  have hs_1 : Z.prec e₀ e₁ = e₂ := hb_step 1 (by omega) (by omega)
  have hs_2 : Z.prec e₀ e₂ = e₃ := hb_step 2 (by omega) (by omega)
  have hs_3 : Z.prec e₀ e₃ = e₄ := hb_step 3 (by omega) (by omega)
  have hLHS : Z.prec (Z.prec e₀ e₀) e₂ ∈ lowerSeries Z 5 :=
    prec_mem_lowerSeries (Z := Z) (i := 3) (j := 2) (by omega) (by omega) (h e₀) he₂_2
  rw [Z.prec_prec e₀ e₀ e₂, map_add, hs_2, hs_3] at hLHS
  have he₂e₀_4 : Z.prec e₂ e₀ ∈ lowerSeries Z 4 := by
    rw [show e₂ = Z.prec e₀ e₁ from hs_1.symm, Z.prec_prec e₀ e₁ e₀]
    exact prec_left_mem_lowerSeries_succ (by omega) e₀ (hsym e₁ e₀)
  have hdiff := (lowerSeries Z 5).sub_mem hLHS
    (prec_left_mem_lowerSeries_succ (by omega) e₀ he₂e₀_4)
  rw [add_sub_cancel_right] at hdiff; exact he₄_not_5 hdiff

private theorem exists_gen_e1 {Z : ZinbielAlgebra ℂ A} (hZ : IsPFiliform Z 1)
    (hn : 5 ≤ Module.finrank ℂ A) :
    ∃ e₁ : A, e₁ ∉ hypStep Z 2 ∧ e₁ ∉ hypStep Z (Module.finrank ℂ A - 2) ∧
      Z.prec e₁ e₁ ∉ lowerSeries Z 3 := by
  classical
  have hH2 : hypStep Z 2 ≠ ⊤ := hypStep_ne_top hZ (k := 2) (by omega) (by omega)
  have hHm : hypStep Z (Module.finrank ℂ A - 2) ≠ ⊤ :=
    hypStep_ne_top hZ (k := Module.finrank ℂ A - 2) (by omega) (by omega)
  obtain ⟨v, hv2, hvm⟩ := submodule_union_avoidance hH2 hHm
  obtain ⟨u, hu3⟩ := exists_sq_not_mem_lowerSeries_three hZ hn
  let a : A := Z.prec u u
  let b : A := Z.prec u v + Z.prec v u
  let c : A := Z.prec v v
  have hw_exp : ∀ t : ℂ, Z.prec (u + t • v) (u + t • v) = a + t • b + (t * t) • c := fun t ↦ by
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_add, smul_smul,
      a, b, c]; abel
  have hsub_avoid : ∀ S : Submodule ℂ A, v ∉ S →
      ∀ s t : ℂ, s ≠ t → u + s • v ∈ S → u + t • v ∈ S → False := fun S hvS s t hst hs ht ↦ by
    have hsub : (s - t) • v = (u + s • v) - (u + t • v) := by rw [sub_smul]; abel
    exact hvS ((Submodule.smul_mem_iff S (sub_ne_zero.mpr hst)).mp (hsub ▸ S.sub_mem hs ht))
  have hquad_avoid : ∀ t₁ t₂ t₃ : ℂ, t₁ ≠ t₂ → t₁ ≠ t₃ → t₂ ≠ t₃ →
      Z.prec (u + t₁ • v) (u + t₁ • v) ∈ lowerSeries Z 3 →
      Z.prec (u + t₂ • v) (u + t₂ • v) ∈ lowerSeries Z 3 →
      Z.prec (u + t₃ • v) (u + t₃ • v) ∈ lowerSeries Z 3 → False := by
    intro t₁ t₂ t₃ h12 h13 h23 hm1 hm2 hm3
    rw [hw_exp t₁] at hm1; rw [hw_exp t₂] at hm2; rw [hw_exp t₃] at hm3
    let L := lowerSeries Z 3
    let k₁ := t₂ * t₃ * (t₃ - t₂)
    let k₂ := t₁ * t₃ * (t₁ - t₃)
    let k₃ := t₁ * t₂ * (t₂ - t₁)
    have ha_id : (t₂ - t₁) * (t₃ - t₁) * (t₃ - t₂) = k₁ + k₂ + k₃ := by dsimp [k₁, k₂, k₃]; ring
    have hb_id : k₁ * t₁ + k₂ * t₂ + k₃ * t₃ = 0 := by dsimp [k₁, k₂, k₃]; ring
    have hc_id : k₁ * (t₁ * t₁) + k₂ * (t₂ * t₂) + k₃ * (t₃ * t₃) = 0 := by
      dsimp [k₁, k₂, k₃]; ring
    have hcoeff : ((t₂ - t₁) * (t₃ - t₁) * (t₃ - t₂)) • a =
        k₁ • (a + t₁ • b + (t₁ * t₁) • c) +
        k₂ • (a + t₂ • b + (t₂ * t₂) • c) +
        k₃ • (a + t₃ • b + (t₃ * t₃) • c) := by
      simp only [smul_add, smul_smul]
      have h1 : (k₁ * t₁ + k₂ * t₂ + k₃ * t₃) • b = 0 := by rw [hb_id, zero_smul]
      have h2 : (k₁ * (t₁ * t₁) + k₂ * (t₂ * t₂) + k₃ * (t₃ * t₃)) • c = 0 := by
        rw [hc_id, zero_smul]
      rw [ha_id, ← add_zero ((k₁ + k₂ + k₃) • a), ← h1, ← add_zero ((k₁ + k₂ + k₃) • a + _), ← h2]
      simp only [add_smul]; abel
    have hmem : ((t₂ - t₁) * (t₃ - t₁) * (t₃ - t₂)) • a ∈ L := by
      rw [hcoeff]
      exact L.add_mem (L.add_mem (L.smul_mem _ hm1) (L.smul_mem _ hm2)) (L.smul_mem _ hm3)
    exact hu3 ((L.smul_mem_iff (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h12.symm)
      (sub_ne_zero.mpr h13.symm)) (sub_ne_zero.mpr h23.symm))).mp hmem)
  let pts : Finset ℕ := Finset.range 5
  have hcast_inj : ∀ s t : ℕ, (s : ℂ) = (t : ℂ) → s = t := fun s t h ↦ Nat.cast_injective h
  let S1 := pts.filter (fun t : ℕ ↦ u + (t : ℂ) • v ∈ hypStep Z 2)
  let S2 := pts.filter (fun t : ℕ ↦ u + (t : ℂ) • v ∈ hypStep Z (Module.finrank ℂ A - 2))
  let S3 := pts.filter (fun t : ℕ ↦ Z.prec (u + (t : ℂ) • v) (u + (t : ℂ) • v) ∈ lowerSeries Z 3)
  have hc1 : S1.card ≤ 1 := Finset.card_le_one.mpr fun s hs t ht ↦ by_contra fun hst ↦
    hsub_avoid _ hv2 s t (fun h ↦ hst (hcast_inj s t h))
      (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp ht).2
  have hc2 : S2.card ≤ 1 := Finset.card_le_one.mpr fun s hs t ht ↦ by_contra fun hst ↦
    hsub_avoid _ hvm s t (fun h ↦ hst (hcast_inj s t h))
      (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp ht).2
  have hc3 : S3.card ≤ 2 := by
    by_contra hgt
    obtain ⟨t₁, t₂, t₃, ht₁, ht₂, ht₃, h12, h13, h23⟩ :=
      Finset.two_lt_card_iff.mp (by omega : 2 < S3.card)
    exact hquad_avoid t₁ t₂ t₃ (fun h ↦ h12 (hcast_inj t₁ t₂ h)) (fun h ↦ h13 (hcast_inj t₁ t₃ h))
      (fun h ↦ h23 (hcast_inj t₂ t₃ h)) (Finset.mem_filter.mp ht₁).2
      (Finset.mem_filter.mp ht₂).2 (Finset.mem_filter.mp ht₃).2
  have hbad_lt : (S1 ∪ S2 ∪ S3).card < pts.card := by
    have h1 := (Finset.card_union_le (S1 ∪ S2) S3).trans
      (Nat.add_le_add_right (Finset.card_union_le S1 S2) _)
    have h5 : pts.card = 5 := Finset.card_range 5
    omega
  obtain ⟨t, ht_pts, ht_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
  simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter, not_or] at ht_not
  exact ⟨u + (t : ℂ) • v, fun h ↦ ht_not.1.1 ⟨ht_pts, h⟩,
    fun h ↦ ht_not.1.2 ⟨ht_pts, h⟩, fun h ↦ ht_not.2 ⟨ht_pts, h⟩⟩

private theorem exists_filiform_chain {Z : ZinbielAlgebra ℂ A} (hZ : IsPFiliform Z 1)
    (hn : 5 ≤ Module.finrank ℂ A) :
    ∃ g : Fin (Module.finrank ℂ A - 1) → A,
      (∀ (k : ℕ) (hk : k + 1 < Module.finrank ℂ A - 1),
        Z.prec (g ⟨0, by omega⟩) (g ⟨k, by omega⟩) = g ⟨k + 1, hk⟩) ∧
      Z.prec (g ⟨0, by omega⟩) (g ⟨Module.finrank ℂ A - 2, by omega⟩) = 0 ∧
      (∀ i j : Fin (Module.finrank ℂ A - 1),
        Z.prec (g i) (g j) =
          if hlt : i.1 + j.1 + 1 < Module.finrank ℂ A - 1 then
            ((Nat.choose (i.1 + j.1 + 1) (j.1 + 1) : ℕ) : ℂ) •
              g ⟨i.1 + j.1 + 1, hlt⟩
          else 0) ∧
      LinearIndependent ℂ g ∧
      lowerSeries Z 2 =
        Submodule.span ℂ
          {x : A | ∃ j : Fin (Module.finrank ℂ A - 1), 1 ≤ j.1 ∧ x = g j} := by
  obtain ⟨e₁, he₁_2, he₁_m, he₁_sq⟩ := exists_gen_e1 hZ hn
  have hconst : ∀ k : ℕ, 2 ≤ k → k + 2 ≤ Module.finrank ℂ A - 1 →
      hypStep Z k = hypStep Z 2 := by
    intro k hk2 hk2m
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hk2 with heq | hk3
      · rw [← heq]
      · exact (hypStep_eq_of_add_three_le hZ k (by omega) (by omega)).trans
          (ih (by omega) (by omega))
  have he₁_Hk : ∀ k : ℕ, 2 ≤ k → k + 1 ≤ Module.finrank ℂ A - 1 → e₁ ∉ hypStep Z k := by
    intro k hk2 hk1m
    rcases eq_or_lt_of_le hk1m with heq | hlt
    · rw [show k = Module.finrank ℂ A - 2 by omega]; exact he₁_m
    · rw [hconst k hk2 (by omega)]; exact he₁_2
  have he₁_not_Z2 : e₁ ∉ lowerSeries Z 2 := fun h2 ↦
    he₁_sq (prec_right_mem_lowerSeries_succ (by omega) h2 e₁)
  let g : Fin (Module.finrank ℂ A - 1) → A := fun k ↦ iterLeft Z e₁ e₁ k.1
  have hg_zero : g ⟨0, by omega⟩ = e₁ := by simp [g]
  have hg_succ : ∀ (k : ℕ) (hk : k + 1 < Module.finrank ℂ A - 1),
      Z.prec e₁ (g ⟨k, by omega⟩) = g ⟨k + 1, hk⟩ := fun k _ ↦ by simp [g, iterLeft_succ]
  have hg_mem : ∀ k : ℕ, 1 ≤ k → ∀ hkn : k < Module.finrank ℂ A - 1,
      g ⟨k, hkn⟩ ∈ lowerSeries Z (k + 1) ∧ g ⟨k, hkn⟩ ∉ lowerSeries Z (k + 2) := by
    intro k hk1 hkn
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · refine ⟨?_, by simp only [g, iterLeft_succ, iterLeft_zero]; exact he₁_sq⟩
        simp only [g, iterLeft_succ, iterLeft_zero, show (0 : ℕ) + 1 + 1 = 2 by rfl,
          lowerSeries_two]
        exact prec_mem_mulSubmodule Submodule.mem_top Submodule.mem_top
      · obtain ⟨hk_in, hk_out⟩ := ih hk_pos (by omega)
        rw [← hg_succ k hkn]
        exact ⟨prec_left_mem_lowerSeries_succ (by omega) e₁ hk_in, fun hmem ↦
          he₁_Hk (k + 1) (by omega) (by omega)
            ((mem_hypStep_iff_of_gen hZ (by omega) (by omega) hk_in hk_out e₁).mpr hmem)⟩
  have hg_ls : ∀ j : Fin (Module.finrank ℂ A - 1), g j ∈ lowerSeries Z (j.1 + 1) := fun j ↦ by
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
    · rw [show j.1 + 1 = 1 by omega, lowerSeries_one]; exact Submodule.mem_top
    · exact (hg_mem j.1 hj_pos j.2).1
  have hbot : lowerSeries Z (Module.finrank ℂ A) = ⊥ := by
    have h0 := hZ.lowerSeries_eq_bot
    rwa [show Module.finrank ℂ A - 1 + 1 = Module.finrank ℂ A by omega] at h0
  have hg_last_zero : Z.prec (g ⟨0, by omega⟩) (g ⟨Module.finrank ℂ A - 2, by omega⟩) = 0 := by
    rw [hg_zero]
    have h0 := lowerSeries_antitone Z
      (by omega : Module.finrank ℂ A ≤ Module.finrank ℂ A - 2 + 1 + 1)
      (prec_left_mem_lowerSeries_succ (by omega) e₁ (hg_ls ⟨Module.finrank ℂ A - 2, by omega⟩))
    rwa [hbot, Submodule.mem_bot] at h0
  have hmul : ∀ s : ℕ, ∀ i j : Fin (Module.finrank ℂ A - 1), i.1 + j.1 = s →
      Z.prec (g i) (g j) =
        if hlt : i.1 + j.1 + 1 < Module.finrank ℂ A - 1 then
          ((Nat.choose (i.1 + j.1 + 1) (j.1 + 1) : ℕ) : ℂ) • g ⟨i.1 + j.1 + 1, hlt⟩
        else 0 := by
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro ⟨i, hi⟩ ⟨j, hj⟩ hs
      dsimp only at hs ⊢
      rcases i with _ | i
      · split_ifs with hlt
        · simp only [zero_add] at hlt ⊢
          rw [show (⟨0, hi⟩ : Fin (Module.finrank ℂ A - 1)) = ⟨0, by omega⟩ from rfl,
            hg_zero, hg_succ j hlt, Nat.choose_self, Nat.cast_one, one_smul]
        · have h0 := lowerSeries_antitone Z (by omega : Module.finrank ℂ A ≤ j + 1 + 1)
            (prec_left_mem_lowerSeries_succ (by omega) e₁ (hg_ls ⟨j, hj⟩))
          rw [show (⟨0, hi⟩ : Fin (Module.finrank ℂ A - 1)) = ⟨0, by omega⟩ from rfl, hg_zero]
          rwa [hbot, Submodule.mem_bot] at h0
      · split_ifs with hlt
        · have hstep0 : Z.prec (g ⟨0, by omega⟩) (g ⟨i, by omega⟩) = g ⟨i + 1, hi⟩ := by
            rw [hg_zero]; exact hg_succ i hi
          rw [← hstep0, Z.prec_prec]
          have hlt1 : i + j + 1 < Module.finrank ℂ A - 1 := by omega
          have hlt2 : j + i + 1 < Module.finrank ℂ A - 1 := by omega
          have ih1 := ih (i + j) (by omega) ⟨i, by omega⟩ ⟨j, hj⟩ rfl
          have ih2 := ih (j + i) (by omega) ⟨j, hj⟩ ⟨i, by omega⟩ rfl
          dsimp only at ih1 ih2; simp only [hlt1, hlt2, ↓reduceDIte] at ih1 ih2
          have hfin_eq : (⟨j + i + 1, hlt2⟩ : Fin (Module.finrank ℂ A - 1)) =
              ⟨i + j + 1, hlt1⟩ := Fin.ext (by simp [Nat.add_comm])
          have hstep1 : Z.prec (g ⟨0, by omega⟩) (g ⟨i + j + 1, hlt1⟩) =
              g ⟨i + j + 1 + 1, by omega⟩ := by
            rw [hg_zero]; exact hg_succ (i + j + 1) (by omega)
          rw [ih1, ih2, hfin_eq, ← add_smul, map_smul, hstep1,
            show (⟨i + j + 1 + 1, by omega⟩ : Fin (Module.finrank ℂ A - 1)) =
              ⟨i + 1 + j + 1, hlt⟩ from Fin.ext (by simp; omega)]
          congr 1
          have hsymm : Nat.choose (i + j + 1) (i + 1) = Nat.choose (i + j + 1) j := by
            have := Nat.choose_symm_add (a := i + 1) (b := j)
            rwa [show i + 1 + j = i + j + 1 by omega] at this
          rw [← Nat.cast_add, show j + i + 1 = i + j + 1 by omega,
            Nat.add_comm (Nat.choose (i + j + 1) (j + 1)) (Nat.choose (i + j + 1) (i + 1)),
            hsymm, ← Nat.choose_succ_succ' (i + j + 1) j,
            show i + 1 + j + 1 = i + j + 1 + 1 by omega]
        · have h0 := lowerSeries_antitone Z (by omega : Module.finrank ℂ A ≤ _)
            (prec_mem_lowerSeries (Z := Z) (i := i + 1 + 1) (j := j + 1)
              (by omega) (by omega) (hg_ls ⟨i + 1, hi⟩) (hg_ls ⟨j, hj⟩))
          rwa [hbot, Submodule.mem_bot] at h0
  have hli : LinearIndependent ℂ g := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hall : ∀ m : ℕ, ∀ j : Fin (Module.finrank ℂ A - 1), j.1 = m → c j = 0 := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ihm =>
        intro j hjm; subst hjm; by_contra hcj
        have hsplit : c j • g j + ∑ k ∈ Finset.univ.erase j, c k • g k = 0 := by
          rw [Finset.add_sum_erase _ (fun k ↦ c k • g k) (Finset.mem_univ j), hc]
        have hmem_next : c j • g j ∈ lowerSeries Z (j.1 + 2) := by
          rw [eq_neg_of_add_eq_zero_left hsplit]
          refine (lowerSeries Z (j.1 + 2)).neg_mem (Submodule.sum_mem _ fun k hk ↦ ?_)
          have hkj : k.1 ≠ j.1 := fun heq ↦ (Finset.mem_erase.mp hk).1 (Fin.ext heq)
          rcases lt_or_gt_of_ne hkj with hlt | hgt
          · rw [ihm k.1 hlt k rfl, zero_smul]; exact (lowerSeries Z (j.1 + 2)).zero_mem
          · exact (lowerSeries Z (j.1 + 2)).smul_mem (c k)
              (lowerSeries_antitone Z (by omega) (hg_ls k))
        have hgj_mem := (Submodule.smul_mem_iff _ hcj).mp hmem_next
        rcases Nat.eq_or_lt_of_le (Nat.zero_le j.1) with hj0 | hj_pos
        · rw [show j.1 + 2 = 2 by omega, show j = ⟨0, by omega⟩ from Fin.ext hj0.symm, hg_zero]
            at hgj_mem
          exact he₁_not_Z2 hgj_mem
        · exact (hg_mem j.1 hj_pos j.2).2 hgj_mem
    exact hall i.1 i rfl
  have hls2 : lowerSeries Z 2 =
      Submodule.span ℂ {x : A | ∃ j : Fin (Module.finrank ℂ A - 1), 1 ≤ j.1 ∧ x = g j} := by
    let S := Submodule.span ℂ {x : A | ∃ j : Fin (Module.finrank ℂ A - 1), 1 ≤ j.1 ∧ x = g j}
    have hS_le : S ≤ lowerSeries Z 2 := Submodule.span_le.mpr fun _ ⟨j, hj1, hj⟩ ↦
      hj ▸ lowerSeries_antitone Z (by omega : 2 ≤ j.1 + 1) (hg_ls j)
    let idx : Fin (Module.finrank ℂ A - 2) → Fin (Module.finrank ℂ A - 1) :=
      fun t ↦ ⟨t.1 + 1, by omega⟩
    have hinj : Function.Injective idx := fun a b hab ↦
      Fin.ext (by have := Fin.ext_iff.mp hab; dsimp [idx] at this; omega)
    have hrng : Set.range (g ∘ idx) =
        {x : A | ∃ j : Fin (Module.finrank ℂ A - 1), 1 ≤ j.1 ∧ x = g j} := by
      ext x; simp only [Set.mem_range, Function.comp_apply]
      exact ⟨fun ⟨t, ht⟩ ↦ ⟨idx t, by dsimp [idx]; omega, ht.symm⟩,
        fun ⟨j, hj1, hj⟩ ↦ ⟨⟨j.1 - 1, by omega⟩, by rw [hj]; congr 1; ext; dsimp [idx]; omega⟩⟩
    have hdim_S : Module.finrank ℂ S = Module.finrank ℂ A - 2 := by
      change Module.finrank ℂ (Submodule.span ℂ _) = _
      rw [← hrng, finrank_span_eq_card (hli.comp idx hinj), Fintype.card_fin]
    obtain ⟨_, _, hdim⟩ := isPFiliform_iff.mp hZ
    have hdim_Z2 : Module.finrank ℂ (lowerSeries Z 2) = Module.finrank ℂ A - 2 := by
      have hd := hdim 2 le_rfl (by omega); omega
    exact (Submodule.eq_of_le_of_finrank_eq hS_le (hdim_S.trans hdim_Z2.symm)).symm
  exact ⟨g, fun k hk ↦ hg_zero ▸ hg_succ k hk, hg_last_zero, fun i j ↦ hmul _ i j rfl,
    hli, hls2⟩

private theorem exists_filiform_normal_form {Z : ZinbielAlgebra ℂ A} (hZ : IsPFiliform Z 1)
    (hn : 5 ≤ Module.finrank ℂ A) :
    ∃ (g : Fin (Module.finrank ℂ A - 1) → A) (u : A) (β γ : ℂ),
      (∀ i j : Fin (Module.finrank ℂ A - 1),
        Z.prec (g i) (g j) =
          if hlt : i.1 + j.1 + 1 < Module.finrank ℂ A - 1 then
            ((Nat.choose (i.1 + j.1 + 1) (j.1 + 1) : ℕ) : ℂ) •
              g ⟨i.1 + j.1 + 1, hlt⟩
          else 0) ∧
      LinearIndependent ℂ g ∧
      u ∉ Submodule.span ℂ (Set.range g) ∧
      Z.prec (g ⟨0, by omega⟩) u = 0 ∧
      (∀ i : Fin (Module.finrank ℂ A - 1), 1 ≤ i.1 → Z.prec (g i) u = 0) ∧
      Z.prec u (g ⟨0, by omega⟩) = β • g ⟨Module.finrank ℂ A - 2, by omega⟩ ∧
      (∀ i : Fin (Module.finrank ℂ A - 1), 1 ≤ i.1 → Z.prec u (g i) = 0) ∧
      Z.prec u u = γ • g ⟨Module.finrank ℂ A - 2, by omega⟩ := by
  classical
  obtain ⟨g, hg_succ, hg_last, hg_mul, hli, hls2⟩ := exists_filiform_chain hZ hn
  have hspan_ne_top : Submodule.span ℂ (Set.range g) ≠ ⊤ := fun htop ↦ by
    have hdim : Module.finrank ℂ (Submodule.span ℂ (Set.range g)) = Module.finrank ℂ A - 1 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    rw [htop, finrank_top] at hdim; omega
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : A, w₀ ∉ Submodule.span ℂ (Set.range g) := by
    by_contra h; push Not at h; exact hspan_ne_top (eq_top_iff.mpr fun x _ ↦ h x)
  have hw₀_Z2 : Z.prec (g ⟨0, by omega⟩) w₀ ∈ lowerSeries Z 2 := by
    rw [lowerSeries_two]; exact prec_mem_mulSubmodule Submodule.mem_top Submodule.mem_top
  rw [hls2] at hw₀_Z2
  let S2 := Submodule.span ℂ
    {x : A | ∃ j : Fin (Module.finrank ℂ A - 1), 1 ≤ j.1 ∧ x = g j}
  let idx0 : Fin (Module.finrank ℂ A - 2) → Fin (Module.finrank ℂ A - 1) :=
    fun t ↦ ⟨t.1, by omega⟩
  have hpre : ∃ y ∈ Submodule.span ℂ (Set.range (g ∘ idx0)),
      Z.prec (g ⟨0, by omega⟩) y = Z.prec (g ⟨0, by omega⟩) w₀ := by
    have hle : S2 ≤ (Submodule.span ℂ (Set.range (g ∘ idx0))).map (Z.prec (g ⟨0, by omega⟩)) := by
      rw [Submodule.span_le]; rintro _ ⟨j, hj1, rfl⟩
      refine Submodule.mem_map.mpr ⟨g ⟨j.1 - 1, by omega⟩, Submodule.subset_span ⟨⟨j.1 - 1,
        by omega⟩, rfl⟩, ?_⟩
      have h1 := hg_succ (j.1 - 1) (by omega)
      rwa [show (⟨j.1 - 1 + 1, by omega⟩ : Fin (Module.finrank ℂ A - 1)) = j from
        Fin.ext (by simp; omega)] at h1
    exact Submodule.mem_map.mp (hle hw₀_Z2)
  obtain ⟨y, hy_span, hy_eq⟩ := hpre
  let u : A := w₀ - y
  have hy_in_g : y ∈ Submodule.span ℂ (Set.range g) :=
    Submodule.span_mono (by rintro _ ⟨t, rfl⟩; exact ⟨idx0 t, rfl⟩) hy_span
  have hu_not_span : u ∉ Submodule.span ℂ (Set.range g) := fun hmem ↦ by
    have hsum := (Submodule.span ℂ (Set.range g)).add_mem hmem hy_in_g
    rw [sub_add_cancel] at hsum; exact hw₀ hsum
  have hgu0 : Z.prec (g ⟨0, by omega⟩) u = 0 := by dsimp [u]; rw [map_sub, hy_eq, sub_self]
  have hg_ker : ∀ z ∈ lowerSeries Z 2,
      Z.prec (g ⟨0, by omega⟩) z = 0 →
      z ∈ Submodule.span ℂ {g ⟨Module.finrank ℂ A - 2, by omega⟩} := by
    intro z hz hz0
    rw [hls2] at hz
    let idx1 : Fin (Module.finrank ℂ A - 2) → Fin (Module.finrank ℂ A - 1) :=
      fun t ↦ ⟨t.1 + 1, by omega⟩
    have hrng : Set.range (g ∘ idx1) =
        {x : A | ∃ j : Fin (Module.finrank ℂ A - 1), 1 ≤ j.1 ∧ x = g j} := by
      ext x; simp only [Set.mem_range, Function.comp_apply]
      exact ⟨fun ⟨t, ht⟩ ↦ ⟨idx1 t, by dsimp [idx1]; omega, ht.symm⟩,
        fun ⟨j, hj1, hxj⟩ ↦ ⟨⟨j.1 - 1, by omega⟩, by rw [hxj]; congr 1; ext; dsimp [idx1]; omega⟩⟩
    have hinj1 : Function.Injective idx1 := fun a b hab ↦
      Fin.ext (by have := Fin.ext_iff.mp hab; dsimp [idx1] at this; omega)
    let b2 := Module.Basis.span (hli.comp idx1 hinj1)
    have hb2_coe : ∀ t : Fin (Module.finrank ℂ A - 2), (b2 t : A) = g (idx1 t) := fun t ↦ by
      change ((Module.Basis.span (hli.comp idx1 hinj1) t :
        ↥(Submodule.span ℂ (Set.range (g ∘ idx1)))) : A) = (g ∘ idx1) t
      rw [Module.Basis.span_apply]
    let z' : Submodule.span ℂ (Set.range (g ∘ idx1)) := ⟨z, hrng ▸ hz⟩
    have hz_sum : z = ∑ t : Fin (Module.finrank ℂ A - 2), b2.equivFun z' t • g (idx1 t) := by
      have hval := congrArg Subtype.val (b2.sum_equivFun z')
      simp only [Submodule.coe_sum, SetLike.val_smul, hb2_coe] at hval; exact hval.symm
    have hcoeff0 : ∀ t : Fin (Module.finrank ℂ A - 2),
        t.1 < Module.finrank ℂ A - 3 → b2.equivFun z' t = 0 := by
      intro t ht
      have hact0 : ∑ s : Fin (Module.finrank ℂ A - 2),
          b2.equivFun z' s • Z.prec (g ⟨0, by omega⟩) (g (idx1 s)) = 0 := by
        calc _ = Z.prec (g ⟨0, by omega⟩) z := by
                conv_rhs => rw [hz_sum]
                simp only [map_sum, map_smul]
          _ = 0 := hz0
      let cfun : Fin (Module.finrank ℂ A - 1) → ℂ := fun k ↦
        if hk : 2 ≤ k.1 then b2.equivFun z' ⟨k.1 - 2, by have := k.2; omega⟩ else 0
      have hsplit : (∑ s : Fin (Module.finrank ℂ A - 2), b2.equivFun z' s •
            Z.prec (g ⟨0, by omega⟩) (g (idx1 s))) =
          ∑ k : Fin (Module.finrank ℂ A - 1), cfun k • g k := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨Module.finrank ℂ A - 3, by omega⟩)]
        have hidx : idx1 ⟨Module.finrank ℂ A - 3, by omega⟩ =
            ⟨Module.finrank ℂ A - 2, by omega⟩ := Fin.ext (by simp [idx1]; omega)
        rw [hidx, hg_last, smul_zero, zero_add]
        trans ∑ k ∈ Finset.univ.filter (fun k : Fin (Module.finrank ℂ A - 1) ↦ 2 ≤ k.1),
            cfun k • g k
        · refine Finset.sum_bij
            (fun s hs ↦ ⟨s.1 + 2, by
              have hne : s.1 ≠ Module.finrank ℂ A - 3 :=
                fun h ↦ (Finset.mem_erase.mp hs).1 (Fin.ext h)
              have hs2 := s.2; omega⟩)
            (fun s _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
            (fun a _ b _ hab ↦ Fin.ext (by simpa using Fin.ext_iff.mp hab))
            (fun k hk ↦ by
              have hk2 : 2 ≤ k.1 := (Finset.mem_filter.mp hk).2
              refine ⟨⟨k.1 - 2, by have := k.2; omega⟩, ?_, Fin.ext (by simp; omega)⟩
              simp only [Finset.mem_erase, Finset.mem_univ, and_true]
              intro h; exact absurd (congrArg Fin.val h) (by have := k.2; simp; omega))
            (fun s hs ↦ by
              have hne : s.1 ≠ Module.finrank ℂ A - 3 :=
                fun h ↦ (Finset.mem_erase.mp hs).1 (Fin.ext h)
              have hs2 := s.2
              have hlt : s.1 + 2 < Module.finrank ℂ A - 1 := by omega
              have hstep : Z.prec (g ⟨0, by omega⟩) (g (idx1 s)) = g ⟨s.1 + 2, hlt⟩ := by
                simpa [idx1] using hg_succ (s.1 + 1) hlt
              rw [hstep]; simp only [cfun, show 2 ≤ s.1 + 2 by omega, ↓reduceDIte]; congr 2)
        · refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk_not ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk_not
          simp [cfun, hk_not]
      simpa [cfun] using Fintype.linearIndependent_iff.mp hli cfun
        (hsplit.symm.trans hact0) ⟨t.1 + 2, by omega⟩
    have hz_single : z = b2.equivFun z' ⟨Module.finrank ℂ A - 3, by omega⟩ •
        g ⟨Module.finrank ℂ A - 2, by omega⟩ := by
      conv_lhs => rw [hz_sum]
      rw [Finset.sum_eq_single ⟨Module.finrank ℂ A - 3, by omega⟩]
      · congr 2; ext; simp [idx1]; omega
      · intro s _ hs
        have hs2 := s.2; have hsne : s.1 ≠ Module.finrank ℂ A - 3 := fun h ↦ hs (Fin.ext h)
        rw [hcoeff0 s (by omega), zero_smul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hz_single]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hsym_last : ∀ w : A,
      Z.prec u w + Z.prec w u ∈ Submodule.span ℂ {g ⟨Module.finrank ℂ A - 2, by omega⟩} := by
    intro w
    refine hg_ker _ ?_ (by rw [← Z.prec_prec (g ⟨0, by omega⟩) u w, hgu0, map_zero,
      LinearMap.zero_apply])
    rw [lowerSeries_two]
    exact (mulSubmodule Z ⊤ ⊤).add_mem
      (prec_mem_mulSubmodule Submodule.mem_top Submodule.mem_top)
      (prec_mem_mulSubmodule Submodule.mem_top Submodule.mem_top)
  have hgu_all : ∀ i : Fin (Module.finrank ℂ A - 1), 1 ≤ i.1 → Z.prec (g i) u = 0 := by
    rintro ⟨_ | k, hi⟩ hk1
    · omega
    · rw [← hg_succ k hi, Z.prec_prec]
      have hmem : Z.prec (g ⟨k, by omega⟩) u + Z.prec u (g ⟨k, by omega⟩) ∈
          Submodule.span ℂ {g ⟨Module.finrank ℂ A - 2, by omega⟩} := by
        rw [add_comm]; exact hsym_last (g ⟨k, by omega⟩)
      rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
      rw [← hc, map_smul, hg_last, smul_zero]
  obtain ⟨β, hβ⟩ : ∃ c : ℂ,
      Z.prec u (g ⟨0, by omega⟩) = c • g ⟨Module.finrank ℂ A - 2, by omega⟩ := by
    have h1 := hsym_last (g ⟨0, by omega⟩)
    rw [hgu0, add_zero] at h1
    rcases Submodule.mem_span_singleton.mp h1 with ⟨c, hc⟩
    exact ⟨c, hc.symm⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℂ, Z.prec u u = γ • g ⟨Module.finrank ℂ A - 2, by omega⟩ := by
    rcases Submodule.mem_span_singleton.mp (hsym_last u) with ⟨c, hc⟩
    refine ⟨c / 2, ?_⟩
    have h1 : (2 : ℂ) • Z.prec u u = c • g ⟨Module.finrank ℂ A - 2, by omega⟩ := by
      rw [two_smul]; exact hc.symm
    have h2 : Z.prec u u = (2 : ℂ)⁻¹ • ((2 : ℂ) • Z.prec u u) := by
      rw [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
    rw [h2, h1, smul_smul]; congr 1; ring
  have hug_1_n3 : ∀ (k : ℕ) (hk : k < Module.finrank ℂ A - 1), 1 ≤ k →
      k ≤ Module.finrank ℂ A - 3 → Z.prec u (g ⟨k, hk⟩) = 0 := by
    intro k hk hk1 hkn3
    have hLHS : Z.prec (Z.prec u (g ⟨0, by omega⟩)) (g ⟨k - 1, by omega⟩) = 0 := by
      rw [hβ, map_smul, LinearMap.smul_apply,
        hg_mul ⟨Module.finrank ℂ A - 2, by omega⟩ ⟨k - 1, by omega⟩]
      split_ifs with hlt
      · exfalso; dsimp at hlt; omega
      · rw [smul_zero]
    rw [Z.prec_prec] at hLHS
    have hsum : Z.prec (g ⟨0, by omega⟩) (g ⟨k - 1, by omega⟩) +
        Z.prec (g ⟨k - 1, by omega⟩) (g ⟨0, by omega⟩) = ((k + 1 : ℕ) : ℂ) • g ⟨k, hk⟩ := by
      rw [hg_mul ⟨0, by omega⟩ ⟨k - 1, by omega⟩, hg_mul ⟨k - 1, by omega⟩ ⟨0, by omega⟩]
      dsimp only
      simp only [show 0 + (k - 1) + 1 < Module.finrank ℂ A - 1 by omega,
        show (k - 1) + 0 + 1 < Module.finrank ℂ A - 1 by omega, ↓reduceDIte]
      have hf1 : (⟨0 + (k - 1) + 1, by omega⟩ : Fin (Module.finrank ℂ A - 1)) = ⟨k, hk⟩ :=
        Fin.ext (by dsimp only; omega)
      have hf2 : (⟨(k - 1) + 0 + 1, by omega⟩ : Fin (Module.finrank ℂ A - 1)) = ⟨k, hk⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hf1, hf2, ← add_smul]
      congr 1
      rw [show 0 + (k - 1) + 1 = k - 1 + 1 by omega, Nat.choose_self,
        show (k - 1) + 0 + 1 = k by omega, show (0 : ℕ) + 1 = 1 by rfl, Nat.choose_one_right]
      push_cast; ring
    rw [hsum, map_smul] at hLHS
    exact (smul_eq_zero.mp hLHS).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  have hug_last : Z.prec u (g ⟨Module.finrank ℂ A - 2, by omega⟩) = 0 := by
    have h1_lt : 1 < Module.finrank ℂ A - 1 := by omega
    have hLHS : Z.prec (Z.prec u (g ⟨1, h1_lt⟩)) (g ⟨Module.finrank ℂ A - 4, by omega⟩) = 0 := by
      rw [hug_1_n3 1 h1_lt le_rfl (by omega), map_zero, LinearMap.zero_apply]
    rw [Z.prec_prec] at hLHS
    have hsum : Z.prec (g ⟨1, h1_lt⟩) (g ⟨Module.finrank ℂ A - 4, by omega⟩) +
        Z.prec (g ⟨Module.finrank ℂ A - 4, by omega⟩) (g ⟨1, h1_lt⟩) =
        ((Nat.choose (Module.finrank ℂ A - 2) 2 +
          Nat.choose (Module.finrank ℂ A - 2) (Module.finrank ℂ A - 3) : ℕ) : ℂ) •
          g ⟨Module.finrank ℂ A - 2, by omega⟩ := by
      rw [hg_mul ⟨1, h1_lt⟩ ⟨Module.finrank ℂ A - 4, by omega⟩,
        hg_mul ⟨Module.finrank ℂ A - 4, by omega⟩ ⟨1, h1_lt⟩]
      dsimp only
      simp only [show 1 + (Module.finrank ℂ A - 4) + 1 < Module.finrank ℂ A - 1 by omega,
        show (Module.finrank ℂ A - 4) + 1 + 1 < Module.finrank ℂ A - 1 by omega, ↓reduceDIte]
      have hf1 : (⟨1 + (Module.finrank ℂ A - 4) + 1, by omega⟩ :
          Fin (Module.finrank ℂ A - 1)) = ⟨Module.finrank ℂ A - 2, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hf2 : (⟨(Module.finrank ℂ A - 4) + 1 + 1, by omega⟩ :
          Fin (Module.finrank ℂ A - 1)) = ⟨Module.finrank ℂ A - 2, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hf1, hf2, ← add_smul, ← Nat.cast_add,
        show 1 + (Module.finrank ℂ A - 4) + 1 = Module.finrank ℂ A - 2 by omega,
        show (Module.finrank ℂ A - 4) + 1 + 1 = Module.finrank ℂ A - 2 by omega,
        show Module.finrank ℂ A - 4 + 1 = Module.finrank ℂ A - 3 by omega,
        show (1 : ℕ) + 1 = 2 by rfl, Nat.add_comm]
    rw [hsum, map_smul] at hLHS
    have hpos : 0 < Nat.choose (Module.finrank ℂ A - 2) 2 := Nat.choose_pos (by omega)
    exact (smul_eq_zero.mp hLHS).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  have hug_all : ∀ i : Fin (Module.finrank ℂ A - 1), 1 ≤ i.1 → Z.prec u (g i) = 0 := by
    intro ⟨i, hi⟩ hi1
    rcases eq_or_lt_of_le (show i ≤ Module.finrank ℂ A - 2 by omega) with rfl | hlt
    · exact hug_last
    · exact hug_1_n3 i hi hi1 (by omega)
  exact ⟨g, u, β, γ, hg_mul, hli, hu_not_span, hgu0, hgu_all, hβ, hug_all, hγ⟩

omit [Module.Finite ℂ A] in
private theorem mk_filiform_param_iso {Z : ZinbielAlgebra ℂ A} (hn : 5 ≤ Module.finrank ℂ A)
    (f : Fin (Module.finrank ℂ A) → A) (hli_f : LinearIndependent ℂ f) (a b : ℂ)
    (hmul_f : ∀ i j : Fin (Module.finrank ℂ A),
      Z.prec (f i) (f j) =
        if hlt : i.1 + j.1 + 1 < Module.finrank ℂ A - 1 then
          ((Nat.choose (i.1 + j.1 + 1) (j.1 + 1) : ℕ) : ℂ) • f ⟨i.1 + j.1 + 1, by omega⟩
        else if i.1 = Module.finrank ℂ A - 1 ∧ j.1 = 0 then
          a • f ⟨Module.finrank ℂ A - 2, by omega⟩
        else if i.1 = Module.finrank ℂ A - 1 ∧ j.1 = Module.finrank ℂ A - 1 then
          b • f ⟨Module.finrank ℂ A - 2, by omega⟩
        else 0) :
    ∃ e : A ≃ₗ[ℂ] (Fin (Module.finrank ℂ A) → ℂ),
      IsZinbielHom Z.prec
        (ofStruct (filiformParamStruct ℂ (Module.finrank ℂ A) a b)
          (isZinbielOp_filiformParamStruct (by omega) a b)).prec
        e.toLinearMap := by
  have : Nonempty (Fin (Module.finrank ℂ A)) := ⟨⟨0, by omega⟩⟩
  let bf : Module.Basis (Fin (Module.finrank ℂ A)) ℂ A :=
    basisOfLinearIndependentOfCardEqFinrank hli_f (Fintype.card_fin _)
  have hbf : ∀ j : Fin (Module.finrank ℂ A), bf j = f j :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli_f (Fintype.card_fin _))
  let e : A ≃ₗ[ℂ] (Fin (Module.finrank ℂ A) → ℂ) := bf.equivFun
  let P := ofStruct (filiformParamStruct ℂ (Module.finrank ℂ A) a b)
    (isZinbielOp_filiformParamStruct (by omega) a b)
  refine ⟨e, fun x y ↦ ?_⟩
  have hx_sum : ∑ i : Fin (Module.finrank ℂ A), e x i • f i = x := by
    simpa [e, hbf] using bf.sum_equivFun x
  have hy_sum : ∑ j : Fin (Module.finrank ℂ A), e y j • f j = y := by
    simpa [e, hbf] using bf.sum_equivFun y
  have he_f : ∀ k m : Fin (Module.finrank ℂ A), e (f k) m = if m.1 = k.1 then 1 else 0 :=
    fun k m ↦ by
      have h1 : e (f k) = Pi.single k 1 := by
        ext r; change bf.equivFun (f k) r = _
        rw [← hbf k, bf.equivFun_apply, bf.repr_self, Finsupp.single_apply]
        by_cases h : k = r <;> simp [h, eq_comm]
      rw [h1, Pi.single_apply]
      by_cases h : m = k
      · simp [h]
      · simp [h, Fin.ext_iff.not.mp h]
  have hbasis_mul : ∀ i j : Fin (Module.finrank ℂ A),
      e (Z.prec (f i) (f j)) = P.prec (Pi.single i 1) (Pi.single j 1) := by
    intro i j
    ext m
    rw [ofStruct_prec_single, filiformParamStruct_def]
    by_cases h1 : i.1 + j.1 + 1 < Module.finrank ℂ A - 1
    · have hL : Z.prec (f i) (f j) =
          ((Nat.choose (i.1 + j.1 + 1) (j.1 + 1) : ℕ) : ℂ) • f ⟨i.1 + j.1 + 1, by omega⟩ := by
        rw [hmul_f i j]; split_ifs; rfl
      rw [hL, map_smul, Pi.smul_apply, smul_eq_mul, he_f]
      by_cases hm : m.1 = i.1 + j.1 + 1 <;>
        simp [h1, hm, show i.1 ≠ Module.finrank ℂ A - 1 by omega]
    · by_cases h2 : i.1 = Module.finrank ℂ A - 1 ∧ j.1 = 0
      · have hL : Z.prec (f i) (f j) = a • f ⟨Module.finrank ℂ A - 2, by omega⟩ := by
          rw [hmul_f i j]; split_ifs; rfl
        rw [hL, map_smul, Pi.smul_apply, smul_eq_mul, he_f]
        by_cases hm : m.1 = Module.finrank ℂ A - 2 <;> simp [h2.1, h2.2, hm]
      · by_cases h3 : i.1 = Module.finrank ℂ A - 1 ∧ j.1 = Module.finrank ℂ A - 1
        · have hL : Z.prec (f i) (f j) = b • f ⟨Module.finrank ℂ A - 2, by omega⟩ := by
            rw [hmul_f i j]; split_ifs; rfl
          rw [hL, map_smul, Pi.smul_apply, smul_eq_mul, he_f]
          by_cases hm : m.1 = Module.finrank ℂ A - 2 <;>
            simp [h3.1, h3.2, hm, show Module.finrank ℂ A - 1 ≠ 0 by omega,
              show ¬ (Module.finrank ℂ A - 1 + (Module.finrank ℂ A - 1) + 1 <
                Module.finrank ℂ A - 1) by omega]
        · have hL : Z.prec (f i) (f j) = 0 := by
            rw [hmul_f i j]; split_ifs; rfl
          rw [hL, map_zero, Pi.zero_apply]
          simp [show ¬ (i.1 + j.1 + 1 < Module.finrank ℂ A - 1 ∧ m.1 = i.1 + j.1 + 1) by tauto,
            show ¬ (i.1 = Module.finrank ℂ A - 1 ∧ j.1 = 0 ∧ m.1 = Module.finrank ℂ A - 2) by
              exact fun h ↦ h2 ⟨h.1, h.2.1⟩,
            show ¬ (i.1 = Module.finrank ℂ A - 1 ∧ j.1 = Module.finrank ℂ A - 1 ∧
              m.1 = Module.finrank ℂ A - 2) by exact fun h ↦ h3 ⟨h.1, h.2.1⟩]
  have he_sum : ∀ z : A,
      ∑ i : Fin (Module.finrank ℂ A), e z i • Pi.single i (1 : ℂ) = e.toLinearMap z := fun z ↦ by
    ext m; simp [Finset.sum_apply, Pi.single_apply]
  calc e.toLinearMap (Z.prec x y)
      = e (Z.prec (∑ i, e x i • f i) (∑ j, e y j • f j)) := by rw [hx_sum, hy_sum]; rfl
    _ = ∑ j, ∑ i, (e y j * e x i) • e (Z.prec (f i) (f j)) := by
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
          Finset.smul_sum, smul_smul]
    _ = ∑ j, ∑ i, (e y j * e x i) • P.prec (Pi.single i 1) (Pi.single j 1) := by
        simp_rw [hbasis_mul]
    _ = P.prec (e.toLinearMap x) (e.toLinearMap y) := by
        conv_rhs => rw [← he_sum x, ← he_sum y]
        simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
          Finset.smul_sum, smul_smul]

omit [Module.Finite ℂ A] in
private theorem linearIndependent_append_last {n : ℕ} (hn : 2 ≤ n)
    {g : Fin (n - 1) → A} (hli : LinearIndependent ℂ g)
    {u : A} (hu : u ∉ Submodule.span ℂ (Set.range g)) :
    LinearIndependent ℂ (fun i : Fin n ↦ if hi : i.1 < n - 1 then g ⟨i.1, hi⟩ else u) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let last : Fin n := ⟨n - 1, by omega⟩
  have hsum_part : ∑ k : Fin n, c k • (if hk : k.1 < n - 1 then g ⟨k.1, hk⟩ else u) =
      c last • u + ∑ k : Fin (n - 1), c ⟨k.1, by omega⟩ • g k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
    congr 1
    · simp only [show ¬ (last.1 < n - 1) by dsimp [last]; omega, ↓reduceDIte]
    · refine (Finset.sum_bij (fun k _ ↦ (⟨k.1, by have := k.2; omega⟩ : Fin n))
        (fun k _ ↦ by simp [last, Fin.ext_iff]; have := k.2; omega)
        (fun a _ b _ hab ↦ Fin.ext (by simpa using Fin.ext_iff.mp hab))
        (fun m hm ↦ by
          have hm_ne : m.1 ≠ n - 1 := fun h ↦ (Finset.mem_erase.mp hm).1 (Fin.ext h)
          have hm2 := m.2
          exact ⟨⟨m.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun k _ ↦ by simp only [k.2, ↓reduceDIte])).symm
  have hlast0 : c last = 0 := by
    by_contra hne
    have hmem : c last • u ∈ Submodule.span ℂ (Set.range g) := by
      rw [eq_neg_of_add_eq_zero_left (hsum_part.symm.trans hc)]
      exact (Submodule.span ℂ (Set.range g)).neg_mem
        (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
    exact hu ((Submodule.smul_mem_iff _ hne).mp hmem)
  have hsum_g : ∑ k : Fin (n - 1), c ⟨k.1, by omega⟩ • g k = 0 := by
    have h0 := hsum_part.symm.trans hc; rwa [hlast0, zero_smul, zero_add] at h0
  have hg0 := Fintype.linearIndependent_iff.mp hli _ hsum_g
  by_cases hi : i.1 < n - 1
  · exact (Fin.ext rfl : i = ⟨i.1, by omega⟩) ▸ hg0 ⟨i.1, hi⟩
  · have hi2 := i.2; have hieq : i = last := Fin.ext (by dsimp [last]; omega); rwa [hieq]

omit [Module.Finite ℂ A] in
private theorem linearIndependent_model3_change {n : ℕ} (hn : 5 ≤ n)
    {g : Fin (n - 1) → A} (hli : LinearIndependent ℂ g)
    {u₁ : A} (hu₁ : u₁ ∉ Submodule.span ℂ (Set.range g)) (c β₁ : ℂ) :
    LinearIndependent ℂ (fun i : Fin n ↦
      if hi0 : i.1 = 0 then g ⟨0, by omega⟩ + c • u₁
      else if hi1 : i.1 = 1 then g ⟨1, by omega⟩ + (c * β₁ + c ^ 2) • g ⟨n - 2, by omega⟩
      else if hin : i.1 < n - 1 then g ⟨i.1, hin⟩
      else u₁ - c • g ⟨n - 3, by omega⟩) := by
  let f : Fin n → A := fun i ↦
    if hi0 : i.1 = 0 then g ⟨0, by omega⟩ + c • u₁
    else if hi1 : i.1 = 1 then g ⟨1, by omega⟩ + (c * β₁ + c ^ 2) • g ⟨n - 2, by omega⟩
    else if hin : i.1 < n - 1 then g ⟨i.1, hin⟩
    else u₁ - c • g ⟨n - 3, by omega⟩
  let base : Fin n → A := fun k ↦ if hk : k.1 < n - 1 then g ⟨k.1, hk⟩ else u₁
  have hgu_base := linearIndependent_append_last (by omega) hli hu₁
  let k₀ : Fin n := ⟨0, by omega⟩; let k₁ : Fin n := ⟨1, by omega⟩
  let k₃ : Fin n := ⟨n - 3, by omega⟩; let k₂ : Fin n := ⟨n - 2, by omega⟩
  let kn : Fin n := ⟨n - 1, by omega⟩
  have hne : k₀ ≠ k₁ ∧ k₀ ≠ kn ∧ k₀ ≠ k₂ ∧ k₀ ≠ k₃ ∧
      k₁ ≠ kn ∧ k₁ ≠ k₂ ∧ k₁ ≠ k₃ ∧ kn ≠ k₂ ∧ kn ≠ k₃ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      intro h <;> have := congrArg Fin.val h <;> dsimp [k₀, k₁, k₃, k₂, kn] at this <;> omega
  rcases hne with ⟨h01, h0n, h02, h03, h1n, h12, h13, hn2, hn3⟩
  have hf_dec : ∀ k : Fin n,
      f k = base k + (if k = k₀ then c • base kn else 0) +
        (if k = k₁ then (c * β₁ + c ^ 2) • base k₂ else 0) +
        (if k = kn then (-c) • base k₃ else 0) := by
    intro ⟨k, hk⟩
    by_cases h0 : k = 0
    · subst h0; rw [show (⟨0, hk⟩ : Fin n) = k₀ from rfl]
      simp [f, base, k₀, kn, h01, h0n, show (0 : ℕ) < n - 1 by omega]
    · by_cases h1 : k = 1
      · subst h1; rw [show (⟨1, hk⟩ : Fin n) = k₁ from rfl]
        simp [f, base, k₁, k₂, h01.symm, h1n, show (1 : ℕ) < n - 1 by omega,
          show n - 2 < n - 1 by omega]
      · by_cases hkn : k < n - 1
        · have hne' : (⟨k, hk⟩ : Fin n) ≠ k₀ ∧ (⟨k, hk⟩ : Fin n) ≠ k₁ ∧
              (⟨k, hk⟩ : Fin n) ≠ kn := by
            refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have := congrArg Fin.val h <;>
              dsimp [k₀, k₁, kn] at this <;> omega
          simp [f, base, h0, h1, hkn, hne'.1, hne'.2.1, hne'.2.2]
        · rw [show (⟨k, hk⟩ : Fin n) = kn from Fin.ext (by dsimp [kn]; omega)]
          simp [f, base, kn, k₃, h0n.symm, h1n.symm, show n - 3 < n - 1 by omega,
            show n - 1 ≠ 0 by omega, show n - 1 ≠ 1 by omega, sub_eq_add_neg, neg_smul]
  rw [Fintype.linearIndependent_iff]
  intro d hd i
  let d' : Fin n → ℂ := fun k ↦
    d k + (if k = kn then c * d k₀ else 0) +
      (if k = k₂ then (c * β₁ + c ^ 2) * d k₁ else 0) +
      (if k = k₃ then -c * d kn else 0)
  have hite1 : ∀ (a : Fin n) (v : A),
      ∑ k : Fin n, d k • (if k = a then v else 0) = d a • v := fun a v ↦ by
    simp only [smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hite2 : ∀ (a : Fin n) (r : ℂ),
      ∑ k : Fin n, (if k = a then r else 0) • base k = r • base a := fun a r ↦ by
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsum_eq : ∑ k : Fin n, d k • f k = ∑ k : Fin n, d' k • base k := calc
    ∑ k : Fin n, d k • f k = (∑ k : Fin n, d k • base k) + d k₀ • (c • base kn) +
        d k₁ • ((c * β₁ + c ^ 2) • base k₂) + d kn • ((-c) • base k₃) := by
      simp_rw [hf_dec, smul_add, Finset.sum_add_distrib]; rw [hite1 k₀, hite1 k₁, hite1 kn]
    _ = (∑ k : Fin n, d k • base k) + (c * d k₀) • base kn +
        ((c * β₁ + c ^ 2) * d k₁) • base k₂ + (-c * d kn) • base k₃ := by
      simp only [smul_smul, mul_comm]
    _ = ∑ k : Fin n, d' k • base k := by
      simp_rw [d', add_smul, Finset.sum_add_distrib]; rw [hite2 kn, hite2 k₂, hite2 k₃]
  rw [hsum_eq] at hd
  have hd'0 := Fintype.linearIndependent_iff.mp hgu_base d' hd
  have h0 : d k₀ = 0 := by simpa [d', h0n, h02, h03] using hd'0 k₀
  have h1 : d k₁ = 0 := by simpa [d', h1n, h12, h13] using hd'0 k₁
  have hne_kn : d kn = 0 := by simpa [d', h0, hn2, hn3] using hd'0 kn
  simpa [d', h0, h1, hne_kn] using hd'0 i

omit [Module.Finite ℂ A] in
private theorem filiform_model3_mul {Z : ZinbielAlgebra ℂ A} (hn : 5 ≤ Module.finrank ℂ A)
    {g : Fin (Module.finrank ℂ A - 1) → A} {u₁ : A} {β₁ c : ℂ}
    (hg_mul : ∀ i j : Fin (Module.finrank ℂ A - 1),
      Z.prec (g i) (g j) =
        if hlt : i.1 + j.1 + 1 < Module.finrank ℂ A - 1 then
          ((Nat.choose (i.1 + j.1 + 1) (j.1 + 1) : ℕ) : ℂ) • g ⟨i.1 + j.1 + 1, hlt⟩
        else 0)
    (hgu₁ : ∀ i : Fin (Module.finrank ℂ A - 1), Z.prec (g i) u₁ = 0)
    (hu₁g_pos : ∀ i : Fin (Module.finrank ℂ A - 1), 1 ≤ i.1 → Z.prec u₁ (g i) = 0)
    (hu₁_g0 : Z.prec u₁ (g ⟨0, by omega⟩) = β₁ • g ⟨Module.finrank ℂ A - 2, by omega⟩)
    (hu₁_sq : Z.prec u₁ u₁ = g ⟨Module.finrank ℂ A - 2, by omega⟩)
    (hc_id : β₁ - ((Module.finrank ℂ A - 2 : ℕ) : ℂ) * c + c = 0) :
    let f : Fin (Module.finrank ℂ A) → A := fun i ↦
      if hi0 : i.1 = 0 then g ⟨0, by omega⟩ + c • u₁
      else if hi1 : i.1 = 1 then
        g ⟨1, by omega⟩ + (c * β₁ + c ^ 2) • g ⟨Module.finrank ℂ A - 2, by omega⟩
      else if hin : i.1 < Module.finrank ℂ A - 1 then g ⟨i.1, hin⟩
      else u₁ - c • g ⟨Module.finrank ℂ A - 3, by omega⟩
    ∀ i j : Fin (Module.finrank ℂ A),
      Z.prec (f i) (f j) =
        if hlt : i.1 + j.1 + 1 < Module.finrank ℂ A - 1 then
          ((Nat.choose (i.1 + j.1 + 1) (j.1 + 1) : ℕ) : ℂ) • f ⟨i.1 + j.1 + 1, by omega⟩
        else if i.1 = Module.finrank ℂ A - 1 ∧ j.1 = 0 then
          (0 : ℂ) • f ⟨Module.finrank ℂ A - 2, by omega⟩
        else if i.1 = Module.finrank ℂ A - 1 ∧ j.1 = Module.finrank ℂ A - 1 then
          (1 : ℂ) • f ⟨Module.finrank ℂ A - 2, by omega⟩
        else 0 := by
  intro f
  have hf0 : f ⟨0, by omega⟩ = g ⟨0, by omega⟩ + c • u₁ := by simp [f]
  have hf1 : f ⟨1, by omega⟩ =
      g ⟨1, by omega⟩ + (c * β₁ + c ^ 2) • g ⟨Module.finrank ℂ A - 2, by omega⟩ := by
    simp [f]
  have hf_mid : ∀ (k : ℕ), 2 ≤ k → ∀ hk : k < Module.finrank ℂ A - 1,
      f ⟨k, by omega⟩ = g ⟨k, hk⟩ := fun k hk2 hk ↦ by
    simp [f, show k ≠ 0 by omega, show k ≠ 1 by omega, hk]
  have hf_last : f ⟨Module.finrank ℂ A - 1, by omega⟩ =
      u₁ - c • g ⟨Module.finrank ℂ A - 3, by omega⟩ := by
    simp [f, show Module.finrank ℂ A - 1 ≠ 0 by omega, show Module.finrank ℂ A - 1 ≠ 1 by omega]
  have hgn2_c : ∀ j : Fin (Module.finrank ℂ A - 1),
      Z.prec (g ⟨Module.finrank ℂ A - 2, by omega⟩) (g j) = 0 ∧
      Z.prec (g j) (g ⟨Module.finrank ℂ A - 2, by omega⟩) = 0 := fun ⟨j, hj⟩ ↦ by
    rw [hg_mul ⟨Module.finrank ℂ A - 2, by omega⟩ ⟨j, hj⟩,
      hg_mul ⟨j, hj⟩ ⟨Module.finrank ℂ A - 2, by omega⟩]
    dsimp only
    simp [show ¬ (Module.finrank ℂ A - 2 + j + 1 < Module.finrank ℂ A - 1) by omega,
      show ¬ (j + (Module.finrank ℂ A - 2) + 1 < Module.finrank ℂ A - 1) by omega]
  have hgn2_u : Z.prec (g ⟨Module.finrank ℂ A - 2, by omega⟩) u₁ = 0 ∧
      Z.prec u₁ (g ⟨Module.finrank ℂ A - 2, by omega⟩) = 0 :=
    ⟨hgu₁ ⟨Module.finrank ℂ A - 2, by omega⟩,
      hu₁g_pos ⟨Module.finrank ℂ A - 2, by omega⟩ (by dsimp only; omega)⟩
  have hf_dec : ∀ k : ℕ, ∀ hk : k < Module.finrank ℂ A - 1,
      f ⟨k, by omega⟩ = g ⟨k, hk⟩ + (if k = 0 then c • u₁ else 0) +
        (if k = 1 then (c * β₁ + c ^ 2) • g ⟨Module.finrank ℂ A - 2, by omega⟩ else 0) :=
    fun k hk ↦ by
      rcases eq_or_ne k 0 with rfl | h0
      · simp [hf0]
      · rcases eq_or_ne k 1 with rfl | h1
        · simp [hf1]
        · rw [hf_mid k (by omega) hk]; simp [h0, h1]
  have hmul_lt : ∀ i j : ℕ, (hi : i < Module.finrank ℂ A - 1) →
      (hj : j < Module.finrank ℂ A - 1) →
      Z.prec (f ⟨i, by omega⟩) (f ⟨j, by omega⟩) =
        if hlt : i + j + 1 < Module.finrank ℂ A - 1 then
          ((Nat.choose (i + j + 1) (j + 1) : ℕ) : ℂ) • f ⟨i + j + 1, by omega⟩
        else 0 := by
    intro i j hi hj
    rcases eq_or_ne i 0 with rfl | hi0 <;> rcases eq_or_ne j 0 with rfl | hj0
    · have hlt0 : 0 + 0 + 1 < Module.finrank ℂ A - 1 := by omega
      simp only [hlt0, ↓reduceDIte, zero_add, Nat.choose_self, Nat.cast_one, one_smul]
      rw [show (⟨0, by omega⟩ : Fin (Module.finrank ℂ A)) = ⟨0, by omega⟩ from rfl, hf0]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        hgu₁ ⟨0, by omega⟩, hu₁_g0, hu₁_sq, add_zero, smul_smul,
        hg_mul ⟨0, by omega⟩ ⟨0, by omega⟩, zero_add, hlt0, ↓reduceDIte,
        Nat.choose_self, Nat.cast_one, one_smul]
      have hfin1 : (⟨1, hlt0⟩ : Fin (Module.finrank ℂ A - 1)) = ⟨1, by omega⟩ := rfl
      have hfin1' : (⟨1, by omega⟩ : Fin (Module.finrank ℂ A)) = ⟨1, by omega⟩ := rfl
      rw [hfin1, hfin1', hf1]
      have hcc : (c * β₁) • g ⟨Module.finrank ℂ A - 2, by omega⟩ +
          (c * c) • g ⟨Module.finrank ℂ A - 2, by omega⟩ =
          (c * β₁ + c ^ 2) • g ⟨Module.finrank ℂ A - 2, by omega⟩ := by
        rw [← add_smul]; congr 1; ring
      rw [add_assoc, hcc]
    · have hfg : Z.prec (f ⟨0, by omega⟩) (f ⟨j, by omega⟩) =
          Z.prec (g ⟨0, by omega⟩) (g ⟨j, hj⟩) := by
        rw [hf0, hf_dec j hj]
        simp only [hj0, ↓reduceIte, add_zero, map_add, LinearMap.add_apply, map_smul,
          LinearMap.smul_apply, hu₁g_pos ⟨j, hj⟩ (by dsimp only; omega), smul_zero, add_zero]
        split_ifs <;> simp [(hgn2_c ⟨0, by omega⟩).2, hgn2_u.2]
      rw [hfg, hg_mul ⟨0, by omega⟩ ⟨j, hj⟩]; dsimp only
      split_ifs with hlt <;> [rw [hf_mid (0 + j + 1) (by omega) hlt]; rfl]
    · have hfg : Z.prec (f ⟨i, by omega⟩) (f ⟨0, by omega⟩) =
          Z.prec (g ⟨i, hi⟩) (g ⟨0, by omega⟩) := by
        rw [hf_dec i hi, hf0]
        simp only [hi0, ↓reduceIte, add_zero, map_add, LinearMap.add_apply, map_smul,
          hgu₁ ⟨i, hi⟩, add_zero]
        split_ifs <;> simp [(hgn2_c ⟨0, by omega⟩).1, hgn2_u.1]
      rw [hfg, hg_mul ⟨i, hi⟩ ⟨0, by omega⟩]; dsimp only
      split_ifs with hlt <;> [rw [hf_mid (i + 0 + 1) (by omega) hlt]; rfl]
    · have hfg : Z.prec (f ⟨i, by omega⟩) (f ⟨j, by omega⟩) =
          Z.prec (g ⟨i, hi⟩) (g ⟨j, hj⟩) := by
        rw [hf_dec i hi, hf_dec j hj]
        simp only [hi0, hj0, ↓reduceIte, add_zero, map_add, LinearMap.add_apply]
        have h1 : Z.prec (if i = 1 then
              (c * β₁ + c ^ 2) • g ⟨Module.finrank ℂ A - 2, by omega⟩ else 0)
            (g ⟨j, hj⟩) = 0 := by split_ifs <;> simp [(hgn2_c ⟨j, hj⟩).1]
        have h2 : Z.prec (g ⟨i, hi⟩) (if j = 1 then
              (c * β₁ + c ^ 2) • g ⟨Module.finrank ℂ A - 2, by omega⟩ else 0) = 0 := by
          split_ifs <;> simp [(hgn2_c ⟨i, hi⟩).2]
        have h3 : Z.prec (if i = 1 then
              (c * β₁ + c ^ 2) • g ⟨Module.finrank ℂ A - 2, by omega⟩ else 0)
            (if j = 1 then
              (c * β₁ + c ^ 2) • g ⟨Module.finrank ℂ A - 2, by omega⟩ else 0) = 0 := by
          split_ifs <;> simp [(hgn2_c _).1]
        rw [h1, h2, h3, add_zero, add_zero, add_zero]
      rw [hfg, hg_mul ⟨i, hi⟩ ⟨j, hj⟩]; dsimp only
      split_ifs with hlt <;> [rw [hf_mid (i + j + 1) (by omega) hlt]; rfl]
  intro ⟨i, hi⟩ ⟨j, hj⟩
  dsimp only
  by_cases hi_lt : i < Module.finrank ℂ A - 1
  · by_cases hj_lt : j < Module.finrank ℂ A - 1
    · rw [hmul_lt i j hi_lt hj_lt]
      simp [show i ≠ Module.finrank ℂ A - 1 by omega]
    · have hjeq : (⟨j, hj⟩ : Fin (Module.finrank ℂ A)) =
          ⟨Module.finrank ℂ A - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      conv_lhs => rw [hjeq, hf_last, hf_dec i hi_lt]
      simp only [show ¬ (i + j + 1 < Module.finrank ℂ A - 1) by omega, ↓reduceDIte,
        show i ≠ Module.finrank ℂ A - 1 by omega, false_and, ↓reduceIte]
      by_cases hi0 : i = 0
      · subst hi0
        have hg03 : Z.prec (g ⟨0, by omega⟩) (g ⟨Module.finrank ℂ A - 3, by omega⟩) =
            g ⟨Module.finrank ℂ A - 2, by omega⟩ := by
          rw [hg_mul ⟨0, by omega⟩ ⟨Module.finrank ℂ A - 3, by omega⟩]
          dsimp only
          split_ifs with hlt3
          · have hc1 : Nat.choose (0 + (Module.finrank ℂ A - 3) + 1)
                (Module.finrank ℂ A - 3 + 1) = 1 := by
              rw [show 0 + (Module.finrank ℂ A - 3) + 1 = Module.finrank ℂ A - 3 + 1 by omega,
                Nat.choose_self]
            rw [hc1, Nat.cast_one, one_smul]
            exact congrArg g (Fin.ext (by dsimp only; omega))
          · exfalso; omega
        simp [hgu₁ ⟨0, by omega⟩, hu₁_sq, hg03,
          hu₁g_pos ⟨Module.finrank ℂ A - 3, by omega⟩ (by dsimp only; omega)]
      · have hgg0 : Z.prec (g ⟨i, hi_lt⟩) (g ⟨Module.finrank ℂ A - 3, by omega⟩) = 0 := by
          rw [hg_mul ⟨i, hi_lt⟩ ⟨Module.finrank ℂ A - 3, by omega⟩]
          dsimp only
          simp [show ¬ (i + (Module.finrank ℂ A - 3) + 1 < Module.finrank ℂ A - 1) by omega]
        simp only [hi0, ↓reduceIte, add_zero, map_sub, map_add, LinearMap.add_apply,
          map_smul, hgu₁ ⟨i, hi_lt⟩, hgg0]
        split_ifs <;> simp [hgn2_u.1, (hgn2_c _).1]
  · have hieq_fin : (⟨i, hi⟩ : Fin (Module.finrank ℂ A)) =
        ⟨Module.finrank ℂ A - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hieq : i = Module.finrank ℂ A - 1 := by omega
    by_cases hj_lt : j < Module.finrank ℂ A - 1
    · by_cases hj0 : j = 0
      · subst hj0
        conv_lhs => rw [hieq_fin, hf_last, hf0]
        simp only [hieq, and_self, ↓reduceIte, zero_smul,
          show ¬ (Module.finrank ℂ A - 1 + 0 + 1 < Module.finrank ℂ A - 1) by omega, ↓reduceDIte]
        have hg30 : Z.prec (g ⟨Module.finrank ℂ A - 3, by omega⟩) (g ⟨0, by omega⟩) =
            ((Module.finrank ℂ A - 2 : ℕ) : ℂ) • g ⟨Module.finrank ℂ A - 2, by omega⟩ := by
          rw [hg_mul ⟨Module.finrank ℂ A - 3, by omega⟩ ⟨0, by omega⟩]
          dsimp only
          simp only [show (Module.finrank ℂ A - 3) + 0 + 1 < Module.finrank ℂ A - 1 by omega,
            ↓reduceDIte, add_zero, show (0 : ℕ) + 1 = 1 by rfl, Nat.choose_one_right]
          congr 1
          · congr 1; omega
          · exact congrArg g (Fin.ext (by dsimp only; omega))
        simp only [map_sub, LinearMap.sub_apply, map_add, map_smul, LinearMap.smul_apply,
          hu₁_g0, hu₁_sq, hgu₁ ⟨Module.finrank ℂ A - 3, by omega⟩, hg30, smul_zero, sub_zero,
          smul_smul, ← sub_smul, ← add_smul]
        have hcoe : β₁ - c * ((Module.finrank ℂ A - 2 : ℕ) : ℂ) + c = 0 := by
          linear_combination hc_id
        rw [hcoe, zero_smul]
      · conv_lhs => rw [hieq_fin, hf_last, hf_dec j hj_lt]
        simp only [show ¬ (i + j + 1 < Module.finrank ℂ A - 1) by omega, ↓reduceDIte,
          show ¬ (i = Module.finrank ℂ A - 1 ∧ j = 0) by omega,
          show ¬ (i = Module.finrank ℂ A - 1 ∧ j = Module.finrank ℂ A - 1) by omega, ↓reduceIte]
        have hg3j : Z.prec (g ⟨Module.finrank ℂ A - 3, by omega⟩) (g ⟨j, hj_lt⟩) = 0 := by
          rw [hg_mul ⟨Module.finrank ℂ A - 3, by omega⟩ ⟨j, hj_lt⟩]
          dsimp only
          simp [show ¬ ((Module.finrank ℂ A - 3) + j + 1 < Module.finrank ℂ A - 1) by omega]
        simp only [hj0, ↓reduceIte, add_zero, map_sub, LinearMap.sub_apply, map_add, map_smul,
          LinearMap.smul_apply, hu₁g_pos ⟨j, hj_lt⟩ (by dsimp only; omega), hg3j]
        split_ifs <;> simp [hgn2_u.2, (hgn2_c _).2]
    · have hjeq_fin : (⟨j, hj⟩ : Fin (Module.finrank ℂ A)) =
          ⟨Module.finrank ℂ A - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hjeq : j = Module.finrank ℂ A - 1 := by omega
      conv_lhs => rw [hieq_fin, hjeq_fin, hf_last]
      simp only [hieq, hjeq, show ¬ (Module.finrank ℂ A - 1 + (Module.finrank ℂ A - 1) + 1 <
          Module.finrank ℂ A - 1) by omega, ↓reduceDIte, show Module.finrank ℂ A - 1 ≠ 0 by omega,
        and_false, ↓reduceIte, and_self, one_smul,
        hf_mid (Module.finrank ℂ A - 2) (by omega) (by omega)]
      have hg33 : Z.prec (g ⟨Module.finrank ℂ A - 3, by omega⟩)
          (g ⟨Module.finrank ℂ A - 3, by omega⟩) = 0 := by
        rw [hg_mul ⟨Module.finrank ℂ A - 3, by omega⟩ ⟨Module.finrank ℂ A - 3, by omega⟩]
        dsimp only
        simp [show ¬ ((Module.finrank ℂ A - 3) + (Module.finrank ℂ A - 3) + 1 <
          Module.finrank ℂ A - 1) by omega]
      simp [hu₁_sq, hu₁g_pos ⟨Module.finrank ℂ A - 3, by omega⟩ (by dsimp only; omega),
        hgu₁ ⟨Module.finrank ℂ A - 3, by omega⟩, hg33]

/-- Over `ℂ`, every `n`-dimensional (`5 ≤ n`) $1$-filiform Zinbiel algebra is isomorphic to one of
the three canonical filiform models `filiformModel1 ℂ n`, `filiformModel2 ℂ n`, or
`filiformModel3 ℂ n`. -/
theorem filiform_classification_ge_five {Z : ZinbielAlgebra ℂ A} (hZ : IsPFiliform Z 1)
    (hn : 5 ≤ Module.finrank ℂ A) :
    ∃ e : A ≃ₗ[ℂ] (Fin (Module.finrank ℂ A) → ℂ),
      IsZinbielHom Z.prec (filiformModel1 ℂ (Module.finrank ℂ A) (by omega)).prec e.toLinearMap ∨
      IsZinbielHom Z.prec (filiformModel2 ℂ (Module.finrank ℂ A) (by omega)).prec e.toLinearMap ∨
      IsZinbielHom Z.prec
        (filiformModel3 ℂ (Module.finrank ℂ A) (by omega)).prec e.toLinearMap := by
  classical
  obtain ⟨g, u, β, γ, hg_mul, hli, hu_not_span, hgu0, hgu_all, hβ, hug_all, hγ⟩ :=
    exists_filiform_normal_form hZ hn
  have hgu_zero_all : ∀ i : Fin (Module.finrank ℂ A - 1), Z.prec (g i) u = 0 := fun i ↦ by
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hi1
    · exact (Fin.ext hi0 : i = ⟨0, by omega⟩) ▸ hgu0
    · exact hgu_all i hi1
  have hmul_append : ∀ (u' : A) (β' γ' : ℂ),
      (∀ i : Fin (Module.finrank ℂ A - 1), Z.prec (g i) u' = 0) →
      Z.prec u' (g ⟨0, by omega⟩) = β' • g ⟨Module.finrank ℂ A - 2, by omega⟩ →
      (∀ i : Fin (Module.finrank ℂ A - 1), 1 ≤ i.1 → Z.prec u' (g i) = 0) →
      Z.prec u' u' = γ' • g ⟨Module.finrank ℂ A - 2, by omega⟩ →
      ∀ i j : Fin (Module.finrank ℂ A),
        let f : Fin (Module.finrank ℂ A) → A := fun k ↦
          if hk : k.1 < Module.finrank ℂ A - 1 then g ⟨k.1, hk⟩ else u'
        Z.prec (f i) (f j) =
          if hlt : i.1 + j.1 + 1 < Module.finrank ℂ A - 1 then
            ((Nat.choose (i.1 + j.1 + 1) (j.1 + 1) : ℕ) : ℂ) • f ⟨i.1 + j.1 + 1, by omega⟩
          else if i.1 = Module.finrank ℂ A - 1 ∧ j.1 = 0 then
            β' • f ⟨Module.finrank ℂ A - 2, by omega⟩
          else if i.1 = Module.finrank ℂ A - 1 ∧ j.1 = Module.finrank ℂ A - 1 then
            γ' • f ⟨Module.finrank ℂ A - 2, by omega⟩
          else 0 := by
    intro u' β' γ' hgu' hβ' hug' hγ' ⟨i, hi⟩ ⟨j, hj⟩ f
    dsimp only [f]
    by_cases hi_lt : i < Module.finrank ℂ A - 1 <;> by_cases hj_lt : j < Module.finrank ℂ A - 1
    · simp only [hi_lt, hj_lt, ↓reduceDIte, show i ≠ Module.finrank ℂ A - 1 by omega,
        false_and, ↓reduceIte]
      rw [hg_mul ⟨i, hi_lt⟩ ⟨j, hj_lt⟩]; dsimp only; split_ifs <;> rfl
    · simp only [hi_lt, hj_lt, ↓reduceDIte, hgu' ⟨i, hi_lt⟩,
        show ¬ (i + j + 1 < Module.finrank ℂ A - 1) by omega,
        show i ≠ Module.finrank ℂ A - 1 by omega, false_and, ↓reduceIte]
    · have hieq : i = Module.finrank ℂ A - 1 := by omega
      have hnot : ¬ (i + j + 1 < Module.finrank ℂ A - 1) := by omega
      by_cases hj0 : j = 0
      · subst hj0
        split_ifs <;> first | (exfalso; omega) | (exact hβ')
      · split_ifs <;> first | (exfalso; omega) | (exact hug' ⟨j, hj_lt⟩ (by dsimp only; omega))
    · have hieq : i = Module.finrank ℂ A - 1 := by omega
      have hjeq : j = Module.finrank ℂ A - 1 := by omega
      split_ifs <;> first | (exfalso; omega) | (exact hγ')
  by_cases hγ0 : γ = 0
  · by_cases hβ0 : β = 0
    · let f : Fin (Module.finrank ℂ A) → A := fun i ↦
        if hi : i.1 < Module.finrank ℂ A - 1 then g ⟨i.1, hi⟩ else u
      obtain ⟨e, he⟩ := mk_filiform_param_iso hn f
        (linearIndependent_append_last (by omega) hli hu_not_span) 0 0
        (hmul_append u 0 0 hgu_zero_all (by rw [hβ, hβ0, zero_smul])
          hug_all (by rw [hγ, hγ0, zero_smul]))
      rw [← filiformModel1_eq_param (by omega)] at he
      exact ⟨e, Or.inl he⟩
    · let u' : A := β⁻¹ • u
      have hu'_not : u' ∉ Submodule.span ℂ (Set.range g) := fun hmem ↦
        hu_not_span (by
          have h1 : u = β • u' := by dsimp [u']; rw [smul_smul, mul_inv_cancel₀ hβ0, one_smul]
          rw [h1]; exact (Submodule.span ℂ (Set.range g)).smul_mem β hmem)
      let f : Fin (Module.finrank ℂ A) → A := fun i ↦
        if hi : i.1 < Module.finrank ℂ A - 1 then g ⟨i.1, hi⟩ else u'
      obtain ⟨e, he⟩ := mk_filiform_param_iso hn f
        (linearIndependent_append_last (by omega) hli hu'_not) 1 0
        (hmul_append u' 1 0
          (fun i ↦ by dsimp [u']; rw [map_smul, hgu_zero_all i, smul_zero])
          (by simp only [u', map_smul, LinearMap.smul_apply, hβ, smul_smul,
            inv_mul_cancel₀ hβ0, one_smul])
          (fun i hi ↦ by dsimp [u']; rw [map_smul, LinearMap.smul_apply, hug_all i hi, smul_zero])
          (by simp only [u', map_smul, LinearMap.smul_apply, hγ, hγ0, zero_smul, smul_zero]))
      rw [← filiformModel2_eq_param (by omega)] at he
      exact ⟨e, Or.inr (Or.inl he)⟩
  · have hdeg : ((Polynomial.X : Polynomial ℂ) ^ 2 - Polynomial.C γ⁻¹).degree ≠ 0 := by
      rw [sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.degree_X_pow_add_C (by omega : 0 < 2)]
      decide
    obtain ⟨s, hs_root⟩ := IsAlgClosed.exists_root _ hdeg
    have hs2 : s * s = γ⁻¹ := by
      have hs' : s ^ 2 - γ⁻¹ = 0 := by simpa using hs_root
      linear_combination hs'
    let u₁ : A := s • u; let β₁ : ℂ := s * β
    have hu₁_not : u₁ ∉ Submodule.span ℂ (Set.range g) := fun hmem ↦ by
      have hs0 : s ≠ 0 := by rintro rfl; rw [zero_mul] at hs2; exact inv_ne_zero hγ0 hs2.symm
      have hu_eq : u = s⁻¹ • u₁ := by dsimp [u₁]; rw [smul_smul, inv_mul_cancel₀ hs0, one_smul]
      exact hu_not_span (hu_eq ▸ (Submodule.span ℂ (Set.range g)).smul_mem _ hmem)
    have hu₁_sq : Z.prec u₁ u₁ = g ⟨Module.finrank ℂ A - 2, by omega⟩ := by
      simp only [u₁, map_smul, LinearMap.smul_apply, hγ, smul_smul]
      rw [← mul_assoc, hs2, inv_mul_cancel₀ hγ0, one_smul]
    have hu₁_g0 : Z.prec u₁ (g ⟨0, by omega⟩) = β₁ • g ⟨Module.finrank ℂ A - 2, by omega⟩ := by
      dsimp [u₁, β₁]; rw [map_smul, LinearMap.smul_apply, hβ, smul_smul]
    have hgu₁ : ∀ i : Fin (Module.finrank ℂ A - 1), Z.prec (g i) u₁ = 0 := fun i ↦ by
      dsimp [u₁]; rw [map_smul, hgu_zero_all i, smul_zero]
    have hu₁g_pos : ∀ i : Fin (Module.finrank ℂ A - 1), 1 ≤ i.1 → Z.prec u₁ (g i) = 0 :=
      fun i hi ↦ by dsimp [u₁]; rw [map_smul, LinearMap.smul_apply, hug_all i hi, smul_zero]
    let c : ℂ := β₁ / ((Module.finrank ℂ A - 3 : ℕ) : ℂ)
    have hc_id : β₁ - ((Module.finrank ℂ A - 2 : ℕ) : ℂ) * c + c = 0 := by
      have hn3_ne : ((Module.finrank ℂ A - 3 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcast : ((Module.finrank ℂ A - 2 : ℕ) : ℂ) - 1 =
          ((Module.finrank ℂ A - 3 : ℕ) : ℂ) := by
        rw [show Module.finrank ℂ A - 2 = (Module.finrank ℂ A - 3) + 1 by omega,
          Nat.cast_add, Nat.cast_one]; ring
      dsimp [c]
      rw [show β₁ - ((Module.finrank ℂ A - 2 : ℕ) : ℂ) *
            (β₁ / ((Module.finrank ℂ A - 3 : ℕ) : ℂ)) +
            β₁ / ((Module.finrank ℂ A - 3 : ℕ) : ℂ) =
          β₁ - (((Module.finrank ℂ A - 2 : ℕ) : ℂ) - 1) *
            (β₁ / ((Module.finrank ℂ A - 3 : ℕ) : ℂ)) by ring,
        hcast, mul_div_cancel₀ _ hn3_ne, sub_self]
    let f : Fin (Module.finrank ℂ A) → A := fun i ↦
      if hi0 : i.1 = 0 then g ⟨0, by omega⟩ + c • u₁
      else if hi1 : i.1 = 1 then
        g ⟨1, by omega⟩ + (c * β₁ + c ^ 2) • g ⟨Module.finrank ℂ A - 2, by omega⟩
      else if hin : i.1 < Module.finrank ℂ A - 1 then g ⟨i.1, hin⟩
      else u₁ - c • g ⟨Module.finrank ℂ A - 3, by omega⟩
    obtain ⟨e, he⟩ := mk_filiform_param_iso hn f
      (linearIndependent_model3_change hn hli hu₁_not c β₁) 0 1
      (filiform_model3_mul hn hg_mul hgu₁ hu₁g_pos hu₁_g0 hu₁_sq hc_id)
    rw [← filiformModel3_eq_param (by omega)] at he
    exact ⟨e, Or.inr (Or.inr he)⟩

end FiliformClassification

end Papers.arxiv_2202_03214
