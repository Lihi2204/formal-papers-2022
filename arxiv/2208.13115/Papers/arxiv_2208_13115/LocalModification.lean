module

/- Source paper attribution (adapted work):
Mark Holmes and Thomas S. Salisbury, "Percolation of terraces, and enhancements for the orthant
model", Transactions of the American Mathematical Society, Series B (2025), arXiv:2208.13115,
https://arxiv.org/abs/2208.13115, https://doi.org/10.1090/btran/220.
Copyright © 2022–2025 Mark Holmes and Thomas S. Salisbury.
Source licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranty (see Section 5
of CC BY 4.0). This Lean 4 file is an AI-generated formalization adapted from the source preprint.
No endorsement by the authors is implied. -/

public import Papers.arxiv_2208_13115.LocalModificationHelpers

/-!
# Local Modification of Pivotal Configurations (`prop:modification`)

Formalizes Section 3.2 (`prop:modification`) of Holmes and Salisbury, *Percolation of terraces,
and enhancements for the orthant model* (`arXiv:2208.13115`): given a pivotal site
$u \in \mathcal{P}_M(\omega_R) \setminus V_d$ on a box $R = Q_N$ with $N > M > n > \rho_d + 4$
and $d \ge 2$, $\omega_R$ can be modified on $Q_{n, u, N} = (u + Q_n) \cap R$ to obtain a
configuration $\bar{\omega}_R$ having a pivotal site $\bar{u} \in V_d \cap Q_{n, u, N}$.

## Main declarations

- `Papers.«arxiv-2208.13115».exists_localModification_pivotal_mem_sublatticeVd`: Proposition
  `prop:modification`.

## Source correspondence

- `Enhancements_Final.tex` (`arXiv:2208.13115`, Section 3.2):
  - `\label{prop:modification}`: `exists_localModification_pivotal_mem_sublatticeVd`.

## Formalization notes

Two intermediate claims in the proof of Proposition 42 (`prop:modification`) in
`Enhancements_Final.tex` (`arXiv:2208.13115`, Section 3.2) do not hold unconditionally under its
hypotheses and are formally disproved in `LocalModificationCounterexamples.lean`
(`propModification_line1407_counterexample` and `propModification_line1434_counterexample`);
see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2208_13115

open Combinatorics.Grid ProbabilityTheory SimpleGraph

/-! ### Proof of Proposition `prop:modification` -/

section PropModification

private lemma mem_cubeBox_add_smul {d N : ℕ} {u : Fin d → ℤ} (hu : u ∈ cubeBox d N)
    (k : Fin d) (c : ℤ) (hc : -(N : ℤ) ≤ u k + c ∧ u k + c ≤ N) :
    u + c • stdBasis k ∈ cubeBox d N := mem_cubeBox.mpr fun m ↦ by
  have hm := mem_cubeBox.mp hu m
  by_cases hmk : m = k
  · subst hmk; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply, ↓reduceIte,
      mul_one]; exact hc
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply, hmk, ↓reduceIte,
      mul_zero, add_zero]; exact hm

private lemma exists_axis_indices_of_cubeBox {d n M N : ℕ} (hd : 2 ≤ d) (hn : n < M)
    (hMN : M < N) {u : Fin d → ℤ} (huR : u ∈ cubeBox d N) (hu_not0 : u ∉ upperCone 0)
    (hu_notS : ¬ u ≤ -(M : ℤ) • onesVec d) :
    ∃ i j : Fin d, i ≠ j ∧
      u + (n : ℤ) • stdBasis i ∈ cubeBox d N ∧
      u - (2 : ℤ) • stdBasis j ∈ cubeBox d N := by
  have hi_ex : ∃ i₀ : Fin d, u + (n : ℤ) • stdBasis i₀ ∈ cubeBox d N := by
    simp only [mem_upperCone, Pi.le_def, Pi.zero_apply] at hu_not0; push Not at hu_not0
    obtain ⟨i₀, hi₀⟩ := hu_not0; have hR := mem_cubeBox.mp huR i₀
    exact ⟨i₀, mem_cubeBox_add_smul huR i₀ n (by omega)⟩
  have hj_ex : ∃ j₀ : Fin d, u - (2 : ℤ) • stdBasis j₀ ∈ cubeBox d N := by
    rw [Pi.le_def] at hu_notS; push Not at hu_notS
    obtain ⟨j₀, hj₀⟩ := hu_notS
    simp only [Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one] at hj₀
    have hR := mem_cubeBox.mp huR j₀
    refine ⟨j₀, ?_⟩; rw [sub_eq_add_neg, ← neg_smul]
    exact mem_cubeBox_add_smul huR j₀ (-2) (by omega)
  have hcover : ∀ k : Fin d,
      u + (n : ℤ) • stdBasis k ∈ cubeBox d N ∨ u - (2 : ℤ) • stdBasis k ∈ cubeBox d N := fun k ↦ by
    have hk := mem_cubeBox.mp huR k
    by_cases hle : u k + (n : ℤ) ≤ (N : ℤ)
    · exact Or.inl (mem_cubeBox_add_smul huR k n (by omega))
    · right; rw [sub_eq_add_neg, ← neg_smul]; exact mem_cubeBox_add_smul huR k (-2) (by omega)
  obtain ⟨i₀, hi₀⟩ := hi_ex
  obtain ⟨j₀, hj₀⟩ := hj_ex
  by_cases hij : i₀ = j₀
  · subst hij
    have hk_ex : ∃ k : Fin d, k ≠ i₀ := by
      refine ⟨⟨(i₀.val + 1) % d, Nat.mod_lt _ (by omega)⟩, fun h ↦ ?_⟩
      have hv := congrArg Fin.val h; dsimp only at hv
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt i₀.isLt) with hlt | heq
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [← Nat.succ_eq_add_one, heq, Nat.mod_self] at hv; omega
    obtain ⟨k, hki⟩ := hk_ex
    rcases hcover k with hkI | hkJ
    · exact ⟨k, i₀, hki, hkI, hj₀⟩
    · exact ⟨i₀, k, hki.symm, hi₀, hkJ⟩
  · exact ⟨i₀, j₀, hij, hi₀, hj₀⟩

private lemma exists_good_pushUp_state {d n M N : ℕ} [NeZero d] (hn : 2 ≤ n) (hMN : M < N)
    {u : Fin d → ℤ} {ω : SiteConfig d}
    (hpiv : IsPivotalFor (cubeBox d N) 0 (-(M : ℤ) • onesVec d) u ω)
    (i₁ : Fin d) (hi₁R : u + stdBasis i₁ ∈ cubeBox d N \
      boxTerraceOf (cubeBox d N) (halfOrthantClusterIn (cubeBox d N) (setCoord ω u true) 0)) :
    let R := cubeBox d N
    let Q := localCubeBox d n u N
    let Qbar := localCubeBox d (n - 2) u N
    let C := halfOrthantClusterIn R (setCoord ω u true) 0
    let Δ := boxTerraceOf R C
    let A : Set (Fin d → ℤ) :=
      {w | ∃ k : Fin d, u + stdBasis i₁ - stdBasis k ∈ C ∧ w = u + stdBasis i₁ - stdBasis k}
    ∃ (U : Set (Fin d → ℤ)) (u_bar_opt : Option (Fin d → ℤ)),
      IsBoxSolidAbove R U ∧ U ⊆ C ∧ A ⊆ U ∧ (0 : Fin d → ℤ) ∈ U ∧
      U \ relInterior R Q = C \ relInterior R Q ∧
      boxTerraceOf R U \ Qbar ⊆ Δ \ Qbar ∧
      ((∃ w, u_bar_opt = some w ∧ w = 0 ∧
          (0 : Fin d → ℤ) ∈ boxTerraceOf R U ∩ sublatticeVd d ∩ Qbar) ∨
       (u_bar_opt = none ∧
          (∀ z ∈ relInterior R Qbar \ A,
            ¬(z ∈ boxTerraceOf R U ∧ ∀ m : Fin d, z - stdBasis m ∉ boxTerraceOf R U)) ∧
          boxTerraceInterior R (boxTerraceOf R U) ⊆ upperCone 0)) := by
  classical
  intro R Q Qbar C Δ A
  let s := -(M : ℤ) • onesVec d
  have hsR : s ∈ R := neg_M_onesVec_mem_cubeBox hMN.le
  have hC_ne : C ≠ R := fun heq ↦ by
    dsimp only [C, R] at heq
    exact Set.disjoint_left.mp hpiv.2.1 (by rw [heq]; exact hsR) (Set.mem_Iic.mpr le_rfl)
  obtain ⟨hC_solid, hΔ_T, _, _⟩ := localCoStructure (setCoord ω u true) (zero_mem_cubeBox d N)
  have hH_sub : boxTerraceInterior R Δ ⊆ upperCone 0 := by
    rcases boxTerraceInterior_localCoStructure (setCoord ω u true) (zero_mem_cubeBox d N) with
      hE | hIn | hEq
    · change boxTerraceInterior R Δ = ∅ at hE; rw [hE]; exact Set.empty_subset _
    · exact hIn.2
    · exact absurd hEq.symm hC_ne
  have hA_sub_C : A ⊆ C := fun _ ⟨_, hkC, heq⟩ ↦ heq ▸ hkC
  have h0_mem_C : (0 : Fin d → ℤ) ∈ C := self_mem_halfOrthantClusterIn R _ 0
  let Good : Set (Fin d → ℤ) → Prop := fun U ↦
    IsBoxSolidAbove R U ∧ U ⊆ C ∧ A ⊆ U ∧ (0 : Fin d → ℤ) ∈ U ∧
    U \ relInterior R Q = C \ relInterior R Q ∧ boxTerraceOf R U \ Qbar ⊆ Δ \ Qbar
  suffices hloop : ∀ k : ℕ, ∀ U : Set (Fin d → ℤ), Good U → U.ncard ≤ k →
      ∃ (U' : Set (Fin d → ℤ)) (u_bar_opt : Option (Fin d → ℤ)), Good U' ∧
        ((∃ w, u_bar_opt = some w ∧ w = 0 ∧
            (0 : Fin d → ℤ) ∈ boxTerraceOf R U' ∩ sublatticeVd d ∩ Qbar) ∨
         (u_bar_opt = none ∧
            (∀ z ∈ relInterior R Qbar \ A,
              ¬(z ∈ boxTerraceOf R U' ∧ ∀ m : Fin d, z - stdBasis m ∉ boxTerraceOf R U')) ∧
            boxTerraceInterior R (boxTerraceOf R U') ⊆ upperCone 0)) by
    obtain ⟨U', u_bar_opt, ⟨h1, h2, h3, h4, h5, h6⟩, hrest⟩ :=
      hloop C.ncard C ⟨hC_solid, Set.Subset.rfl, hA_sub_C, h0_mem_C, rfl, Set.Subset.rfl⟩ le_rfl
    exact ⟨U', u_bar_opt, h1, h2, h3, h4, h5, h6, hrest⟩
  intro k; induction k with
  | zero =>
    intro U hU hcard
    have hfin : U.Finite := (finite_cubeBox d N).subset hU.1.1
    have hUempty : U = ∅ := (Set.ncard_eq_zero hfin).mp (Nat.le_zero.mp hcard)
    exact absurd (hUempty ▸ hU.2.2.2.1) (Set.notMem_empty 0)
  | succ k ih =>
    intro U hU hcard
    obtain ⟨hUs, hUC, hAU, h0U, hUagree, hU_sdiff⟩ := hU
    let Δ_U := boxTerraceOf R U
    have hUNe : U ≠ R := fun heq ↦ hC_ne (Set.Subset.antisymm hC_solid.1 (heq ▸ hUC))
    have hΔ_U_T : IsBoxTerrace R Δ_U := isBoxTerrace_boxTerraceOf hUs
    by_cases h0_stop : (0 : Fin d → ℤ) ∈ relInterior R Qbar \ A ∧
        ((0 : Fin d → ℤ) ∈ Δ_U ∧ ∀ m : Fin d, (0 : Fin d → ℤ) - stdBasis m ∉ Δ_U)
    · exact ⟨U, some 0, ⟨hUs, hUC, hAU, h0U, hUagree, hU_sdiff⟩, Or.inl
        ⟨0, rfl, rfl, ⟨⟨h0_stop.2.1, zero_mem_sublatticeVd d⟩,
          relInterior_subset R Qbar h0_stop.1.1⟩⟩⟩
    · by_cases hstep : ∃ z ∈ (relInterior R Qbar \ A) ∪ (boxTerraceInterior R Δ_U \ upperCone 0),
          z ∈ Δ_U ∧ ∀ m : Fin d, z - stdBasis m ∉ Δ_U
      · obtain ⟨z, hzS, hzcor⟩ := hstep
        have hzU : z ∈ U ∧ ∀ m : Fin d, z - stdBasis m ∉ U :=
          corner_of_boxTerraceOf_is_corner hUs hzcor
        have hz_ne_0 : z ≠ 0 := fun h ↦ by
          subst h; rcases hzS with hzQb | hzInt
          · exact h0_stop ⟨hzQb, hzcor⟩
          · exact hzInt.2 (le_rfl : (0 : Fin d → ℤ) ≤ 0)
        have hnotA_U : ∀ a ∈ A, a ∉ boxTerraceInterior R Δ_U := by
          rintro a ⟨m, hmC, rfl⟩ haInt
          have hplus_eq : u + stdBasis i₁ - stdBasis m + stdBasis m = u + stdBasis i₁ := by abel
          have hi₁_not_ΔU : u + stdBasis i₁ ∉ Δ_U := fun hi₁ΔU ↦ by
            obtain ⟨r, hrR, hrNotU⟩ := hi₁ΔU.2
            have hrC : u + stdBasis i₁ - stdBasis r ∈ C := by
              by_contra hrNotC; apply hi₁R.2
              have hi₁C : u + stdBasis i₁ ∈ C := (isBoxSolidAbove_iff.mp hC_solid).2 u
                (exists_pivotal_mem_boxTerrace hpiv).1 _ hi₁R.1 (le_add_stdBasis u i₁)
              exact ⟨hi₁C, r, hrR, hrNotC⟩
            exact hrNotU (hAU ⟨r, hrC, rfl⟩)
          rcases haInt.2 m with hmem | hnotR <;> rw [hplus_eq] at *
          exacts [hi₁_not_ΔU hmem, hnotR hi₁R.1]
        have hzNotA : z ∉ A := by
          rcases hzS with hz1 | hz2 <;> [exact hz1.2; exact fun hzA ↦ hnotA_U z hzA hz2.1]
        have hzIntQ : z ∈ relInterior R Q := by
          rcases hzS with hz1 | hz2
          · exact localCubeBox_subset_relInterior hn (relInterior_subset R Qbar hz1.1)
          · by_contra hzNotQ
            have hzNotQbar : z ∉ Qbar := fun h ↦ hzNotQ (localCubeBox_subset_relInterior hn h)
            have hzHΔ : z ∈ boxTerraceInterior R Δ := by
              refine ⟨(hU_sdiff ⟨hzcor.1, hzNotQbar⟩).1, fun m ↦ ?_⟩
              by_cases hmR : z + stdBasis m ∈ R
              · exact Or.inl (hU_sdiff ⟨(hz2.1.2 m).resolve_right (not_not.mpr hmR),
                  add_stdBasis_notMem_localCubeBox_of_notMem_relInterior hn
                    (hUs.1 hzU.1) hzNotQ m⟩).1
              · exact Or.inr hmR
            exact hz2.2 (hH_sub hzHΔ)
        let U' := U \ {z}
        have hU's : IsBoxSolidAbove R U' := hUs.sdiff_singleton_of_corner hzU
        have hU'C : U' ⊆ C := Set.sdiff_subset.trans hUC
        have hAU' : A ⊆ U' := fun a ha ↦ ⟨hAU ha, fun heq ↦ hzNotA (heq ▸ ha)⟩
        have h0U' : (0 : Fin d → ℤ) ∈ U' := ⟨h0U, hz_ne_0.symm⟩
        have hU'agree : U' \ relInterior R Q = C \ relInterior R Q := by
          rw [← hUagree]; ext w; simp only [U', Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨fun ⟨⟨hwU, _⟩, hwNot⟩ ↦ ⟨hwU, hwNot⟩,
            fun ⟨hwU, hwNot⟩ ↦ ⟨⟨hwU, fun h ↦ hwNot (h ▸ hzIntQ)⟩, hwNot⟩⟩
        have hU'sdiff : boxTerraceOf R U' \ Qbar ⊆ Δ \ Qbar := by
          have hpush_eq : boxPushUp R Δ_U z = boxTerraceOf R U' :=
            boxPushUp_boxTerraceOf_eq hUs hUNe z
          rcases hzS with ⟨hzIntQbar, _⟩ | hzInt
          · have hsand := boxPushUp_sandwich hUs hzcor
            intro w ⟨hwΔ', hwNotQbar⟩; rw [← hpush_eq] at hwΔ'
            rcases (hsand.2.1 hwΔ').2 with ⟨hwΔU, _⟩ | ⟨m, rfl⟩
            · exact hU_sdiff ⟨hwΔU, hwNotQbar⟩
            · exact False.elim (hwNotQbar (((mem_relInterior.mp hzIntQbar).2 m).1
                (hsand.2.1 hwΔ').1))
          · have heq := boxPushUp_eq_sdiff_singleton_of_mem_boxTerraceInterior hUs hzcor hzInt.1
            change boxPushUp R Δ_U z = Δ_U \ {z} at heq; rw [hpush_eq] at heq
            intro w ⟨hwΔ', hwNotQbar⟩; rw [heq] at hwΔ'; exact hU_sdiff ⟨hwΔ'.1, hwNotQbar⟩
        have hlt : U'.ncard < U.ncard := by
          rw [Set.ncard_sdiff_singleton_of_mem hzU.1]
          have hpos : 0 < U.ncard :=
            (Set.ncard_pos ((finite_cubeBox d N).subset hUs.1)).mpr ⟨z, hzU.1⟩
          omega
        exact ih U' ⟨hU's, hU'C, hAU', h0U', hU'agree, hU'sdiff⟩ (by omega)
      · have hno_Qbar : ∀ z ∈ relInterior R Qbar \ A,
            ¬(z ∈ Δ_U ∧ ∀ m : Fin d, z - stdBasis m ∉ Δ_U) :=
          fun z hz hcor ↦ hstep ⟨z, Or.inl hz, hcor⟩
        have hH_U : boxTerraceInterior R Δ_U ⊆ upperCone 0 := by
          intro w hw; by_contra hw_not
          let S_w : Set (Fin d → ℤ) := {y ∈ boxTerraceInterior R Δ_U | y ≤ w}
          have hS_fin : S_w.Finite := (finite_cubeBox d N).subset fun _ hy ↦ hΔ_U_T.subset hy.1.1
          obtain ⟨y, ⟨hy_int, hy_le⟩, hy_min⟩ :=
            Set.exists_min_image S_w (fun v ↦ ∑ m : Fin d, v m) hS_fin ⟨w, hw, le_rfl⟩
          have hy_not0 : y ∉ upperCone 0 := fun hy0 ↦ hw_not (hy0.trans hy_le)
          rcases hΔ_U_T.corner_or_exists_sub_mem_boxTerraceInterior hy_int with hcor | ⟨m, hm⟩
          · exact hstep ⟨y, Or.inr ⟨hy_int, hy_not0⟩, hcor⟩
          · have hsum_le := hy_min (y - stdBasis m) ⟨hm, (sub_stdBasis_le y m).trans hy_le⟩
            have hsum_eq : ∑ r : Fin d, (y - stdBasis m) r = (∑ r : Fin d, y r) - 1 := by
              simp only [Pi.sub_apply, Finset.sum_sub_distrib, stdBasis_apply, Finset.sum_ite_eq',
                Finset.mem_univ, ↓reduceIte]
            omega
        exact ⟨U, none, ⟨hUs, hUC, hAU, h0U, hUagree, hU_sdiff⟩, Or.inr ⟨rfl, hno_Qbar, hH_U⟩⟩

private lemma find_sublatticeVd_along_ray_to_relBoundary {d n N : ℕ} [NeZero d]
    (hn : sublatticePrime d + 4 < n) {u y : Fin d → ℤ} {Δbar : Set (Fin d → ℤ)}
    (hΔbar_T : IsBoxTerrace (cubeBox d N) Δbar) (hy : y ∈ Δbar ∩ localCubeBox d (n - 2) u N)
    (hno : ∀ w ∈ relInterior (cubeBox d N) (localCubeBox d (n - 2) u N) ∩ lowerCone y,
      ¬(w ∈ Δbar ∧ ∀ m : Fin d, w - stdBasis m ∉ Δbar))
    (hbound_coord : ∀ k : Fin d, y k < u k + ((n - 2 : ℕ) : ℤ))
    (hlower_coord : ∃ c : ℤ, (c : ℤ) ≤ 2 ∧ ∀ k : Fin d, u k - c ≤ y k) :
    ∃ u_bar ∈ Δbar ∩ sublatticeVd d ∩ localCubeBox d (n - 2) u N, u_bar ∈ Δbar := by
  let Qbar := localCubeBox d (n - 2) u N
  obtain ⟨z, _, _, _, ⟨hzΔ, hzbd⟩, hzy, _, _, _, _, _, _, _, _, _⟩ :=
    hΔbar_T.exists_decreasing_axis_path_to_relBoundary hy hno
  obtain ⟨k, hzk | hzk⟩ := exists_coord_eq_boundary_of_mem_relBoundary hzbd
  · exfalso; have h1 : z k ≤ y k := hzy k; have h2 := hbound_coord k; rw [hzk] at h1; omega
  · obtain ⟨c, hc_le, hlow⟩ := hlower_coord
    have hz_le : z k ≤ y k - ((n - 4 : ℕ) : ℤ) := by have hyk := hlow k; omega
    obtain ⟨ℓ, hℓ, hvd⟩ := exists_mem_sublatticeVd_on_negAxisSegment y k (L := n - 3) (by omega)
    let u_bar := y - (ℓ : ℤ) • stdBasis k
    have hzu : z ≤ u_bar := fun m ↦ by
      have := hzy m; by_cases hmk : m = k <;> simp only [u_bar, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, stdBasis_apply, hmk, ↓reduceIte, mul_one, mul_zero, sub_zero] <;> omega
    have huy : u_bar ≤ y := fun m ↦ by
      by_cases hmk : m = k <;> simp only [u_bar, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        stdBasis_apply, hmk, ↓reduceIte, mul_one, mul_zero, sub_zero] <;> omega
    have hu_bar_Δ := mem_boxTerrace_of_Icc hΔbar_T (subset_upperClosureZ Δbar hzΔ) hy.1 ⟨hzu, huy⟩
    exact ⟨u_bar, ⟨⟨hu_bar_Δ, hvd⟩,
      ⟨(Set.mem_Icc.mp hzbd.1).1.trans hzu, huy.trans (Set.mem_Icc.mp hy.2).2⟩⟩, hu_bar_Δ⟩

private lemma find_sublatticeVd_from_ray {d n N L : ℕ} [NeZero d]
    (hn : sublatticePrime d + 4 < n) (hL : sublatticePrime d ≤ L + 1)
    {u p : Fin d → ℤ} {i j : Fin d} {Δbar A : Set (Fin d → ℤ)}
    (hΔbar_T : IsBoxTerrace (cubeBox d N) Δbar)
    (hΔbar_eq : Δbar = boxTerraceOf (cubeBox d N) (cubeBox d N ∩ upperClosureZ Δbar))
    (hpΔ : p ∈ Δbar)
    (hp_step_Qbar : ∀ q : ℕ, q ≤ L → p + (q : ℤ) • stdBasis i ∈ localCubeBox d (n - 2) u N)
    (hp_sub_Qbar : ∀ q : ℕ, q ≤ L →
      p + (q : ℤ) • stdBasis i - stdBasis j ∈ localCubeBox d (n - 2) u N)
    (hno_Qbar : ∀ w ∈ relInterior (cubeBox d N) (localCubeBox d (n - 2) u N) \ A,
      ¬(w ∈ Δbar ∧ ∀ r : Fin d, w - stdBasis r ∉ Δbar))
    (hy_notA : ∀ (y : Fin d → ℤ) (q : ℕ), 1 ≤ q → q ≤ L →
      (y = p + (q : ℤ) • stdBasis i - stdBasis j ∨
        y = p + ((q - 1 : ℕ) : ℤ) • stdBasis i - stdBasis j) → y ∉ upperClosureZ A)
    (hy_bounds : ∀ (y : Fin d → ℤ) (q : ℕ), 1 ≤ q → q ≤ L →
      (y = p + (q : ℤ) • stdBasis i - stdBasis j ∨
        y = p + ((q - 1 : ℕ) : ℤ) • stdBasis i - stdBasis j) →
      (∀ k : Fin d, y k < u k + ((n - 2 : ℕ) : ℤ)) ∧
        ∃ c : ℤ, c ≤ 2 ∧ ∀ k : Fin d, u k - c ≤ y k) :
    ∃ u_bar ∈ Δbar ∩ sublatticeVd d ∩ localCubeBox d (n - 2) u N, u_bar ∈ Δbar := by
  classical
  let Qbar := localCubeBox d (n - 2) u N
  by_cases htop : p + (L : ℤ) • stdBasis i ∈ Δbar
  · obtain ⟨k, hk, hvd⟩ := exists_mem_sublatticeVd_on_axisSegment p i (L := L + 1) hL
    let u_bar := p + (k : ℤ) • stdBasis i
    have hu_bar_Icc : u_bar ∈ Set.Icc p (p + (L : ℤ) • stdBasis i) :=
      ⟨fun m ↦ by by_cases hmi : m = i <;> simp only [u_bar, Pi.add_apply, Pi.smul_apply,
         smul_eq_mul, stdBasis_apply, hmi, ↓reduceIte, mul_one, mul_zero, add_zero] <;> omega,
       fun m ↦ by by_cases hmi : m = i <;> simp only [u_bar, Pi.add_apply, Pi.smul_apply,
         smul_eq_mul, stdBasis_apply, hmi, ↓reduceIte, mul_one, mul_zero, add_zero] <;> omega⟩
    have hu_bar_Δ := mem_boxTerrace_of_Icc hΔbar_T (subset_upperClosureZ Δbar hpΔ) htop hu_bar_Icc
    exact ⟨u_bar, ⟨⟨hu_bar_Δ, hvd⟩, hp_step_Qbar k (by omega)⟩, hu_bar_Δ⟩
  · have hL_pos : 1 ≤ L := by
      have := NeZero.pos d; have := two_mul_ceil_half_lt_sublatticePrime d; omega
    have hex_q : ∃ q : ℕ, 1 ≤ q ∧ q ≤ L ∧ p + (q : ℤ) • stdBasis i ∉ Δbar :=
      ⟨L, hL_pos, le_rfl, htop⟩
    let q := Nat.find hex_q
    obtain ⟨hq1, hqn, hq_not⟩ := Nat.find_spec hex_q
    have hq_prev : p + ((q - 1 : ℕ) : ℤ) • stdBasis i ∈ Δbar := by
      by_cases hqeq : q = 1
      · simpa [hqeq] using hpΔ
      · by_contra hnot; have hle := Nat.find_min' hex_q ⟨by omega, by omega, hnot⟩; omega
    let y0 := p + ((q - 1 : ℕ) : ℤ) • stdBasis i - stdBasis j
    let y1 := p + (q : ℤ) • stdBasis i - stdBasis j
    have hy0_Qbar : y0 ∈ Qbar := hp_sub_Qbar (q - 1) (by omega)
    have hy1_Qbar : y1 ∈ Qbar := hp_sub_Qbar q hqn
    have hy1_pos : y1 ∈ upperClosureZ Δbar := by
      have hq_pos : p + (q : ℤ) • stdBasis i ∈ upperClosureZ Δbar :=
        isSolidAbove_iff.mp (isSolidAbove_upperClosureZ Δbar) p (subset_upperClosureZ Δbar hpΔ)
          _ (fun m ↦ by by_cases hmi : m = i <;> simp [hmi])
      by_contra hnot; change p + (q : ℤ) • stdBasis i ∉ Δbar at hq_not; rw [hΔbar_eq] at hq_not
      exact hq_not ⟨⟨localCubeBox_subset_cubeBox d (n - 2) u N (hp_step_Qbar q hqn), hq_pos⟩,
        j, localCubeBox_subset_cubeBox d (n - 2) u N hy1_Qbar, fun h ↦ hnot h.2⟩
    have hy_mem : ∃ y ∈ Δbar ∩ Qbar, (y = y1 ∨ y = y0) := by
      by_cases hy1Δ : y1 ∈ Δbar
      · exact ⟨y1, ⟨hy1Δ, hy1_Qbar⟩, Or.inl rfl⟩
      · have hy0_pos : y0 ∈ upperClosureZ Δbar := by
          have hsub_eq : y1 - stdBasis i = y0 := by
            simp only [y1, y0, show (q : ℤ) = ((q - 1 : ℕ) : ℤ) + 1 by omega,
              add_zsmul, one_zsmul]; abel
          by_contra hnot; apply hy1Δ
          rw [hΔbar_eq]; refine ⟨⟨localCubeBox_subset_cubeBox d (n - 2) u N hy1_Qbar,
            hy1_pos⟩, i, ?_, fun h ↦ hnot (hsub_eq ▸ h.2)⟩
          rw [hsub_eq]; exact localCubeBox_subset_cubeBox d (n - 2) u N hy0_Qbar
        have hy0Δ : y0 ∈ Δbar := by
          by_contra hnot
          have hy0_add := isSolidAbove_iff.mp hΔbar_T.isSolidAbove_upperClosureZ_diff _
            ⟨hy0_pos, hnot⟩ (y0 + stdBasis j) (le_add_stdBasis y0 j)
          rw [show y0 + stdBasis j = p + ((q - 1 : ℕ) : ℤ) • stdBasis i by simp only [y0]; abel]
            at hy0_add
          exact hy0_add.2 hq_prev
        exact ⟨y0, ⟨hy0Δ, hy0_Qbar⟩, Or.inr rfl⟩
    obtain ⟨y, hy, hy_eq⟩ := hy_mem
    obtain ⟨hbound, hlow⟩ := hy_bounds y q hq1 hqn hy_eq
    exact find_sublatticeVd_along_ray_to_relBoundary hn hΔbar_T hy
      (fun w ⟨hwint, hwy⟩ hcor ↦
        hno_Qbar w ⟨hwint, fun hwA ↦ hy_notA y q hq1 hqn hy_eq ⟨w, hwA, hwy⟩⟩ hcor)
      hbound hlow

/-- **Proposition `prop:modification`**: in dimension $d \ge 2$, let $n > \rho_d + 4$ and
$N > M > n$. If $u \in \mathcal{P}_M(\omega_R)$ is pivotal for $o \to -M \mathbf{1}$ in $\omega_R$
(with $R = Q_N$, generalizing the paper's $u \in \mathcal{P}_M(\omega_R) \setminus V_d$ hypothesis),
then $\omega$ can be modified on $Q_{n, u, N} = (u + Q_n) \cap R$ to obtain a configuration
$\bar{\omega}$ with a pivotal site
$\bar{u} \in V_d \cap Q_{n, u, N} \cap \mathcal{P}_M(\bar{\omega}_R)$. -/
theorem exists_localModification_pivotal_mem_sublatticeVd {d n M N : ℕ} (hd : 2 ≤ d)
    (hn : sublatticePrime d + 4 < n) (hnM : n < M) (hMN : M < N)
    {ω : SiteConfig d} {u : Fin d → ℤ}
    (hpiv : IsPivotalFor (cubeBox d N) 0 (-(M : ℤ) • onesVec d) u ω) :
    ∃ ωbar : SiteConfig d,
      (∀ z ∉ localCubeBox d n u N, ωbar z = ω z) ∧
      ∃ u_bar ∈ sublatticeVd d ∩ localCubeBox d n u N,
        IsPivotalFor (cubeBox d N) 0 (-(M : ℤ) • onesVec d) u_bar ωbar := by
  have : NeZero d := ⟨by omega⟩
  let R := cubeBox d N
  let Q := localCubeBox d n u N
  let Qbar := localCubeBox d (n - 2) u N
  let s := -(M : ℤ) • onesVec d
  let ω1 := setCoord ω u true
  let C := halfOrthantClusterIn R ω1 0
  let Δ := boxTerraceOf R C
  have hsR : s ∈ R := neg_M_onesVec_mem_cubeBox hMN.le
  have hC_ne : C ≠ R := fun heq ↦ by
    dsimp only [C, R] at heq
    exact Set.disjoint_left.mp hpiv.2.1 (by rw [heq]; exact hsR) (Set.mem_Iic.mpr le_rfl)
  obtain ⟨hC_solid, hΔ_T, hΔ_sub, hcases⟩ := localCoStructure ω1 (zero_mem_cubeBox d N)
  have hC_ne' : Set.Icc (-(N : ℤ) • onesVec d) ((N : ℤ) • onesVec d) ≠
      halfOrthantClusterIn (Set.Icc (-(N : ℤ) • onesVec d) ((N : ℤ) • onesVec d)) ω1 0 :=
    fun h ↦ hC_ne h.symm
  have hΔ_pos_R : upperClosureZ Δ ∩ R = C := (hcases.resolve_left hC_ne').2
  have hΔ_eq : Δ = boxTerraceOf R (R ∩ upperClosureZ Δ) := by
    rw [Set.inter_comm, hΔ_pos_R]
  have h0_pos : (0 : Fin d → ℤ) ∈ upperClosureZ Δ := by
    have h0C : (0 : Fin d → ℤ) ∈ C := self_mem_halfOrthantClusterIn R ω1 0
    rw [← hΔ_pos_R] at h0C
    exact h0C.1
  have hρ_ge3 : 3 ≤ sublatticePrime d := by
    have h1 := two_mul_ceil_half_lt_sublatticePrime d
    have h2 : 2 * ((d + 1) / 2) ≥ 2 := by omega
    omega
  have hn_ge2 : 2 ≤ n := by omega
  have hu_mem := exists_pivotal_mem_boxTerrace hpiv
  have huΔ : u ∈ Δ := ⟨hu_mem.1, hu_mem.2⟩
  by_cases hu0 : u ∈ upperCone 0
  · have hIcc_sub : Set.Icc 0 u ⊆ Δ := fun w hw ↦
      mem_boxTerrace_of_Icc hΔ_T h0_pos huΔ hw
    by_cases h0_Qbar : (0 : Fin d → ℤ) ∈ Qbar
    · obtain ⟨ωbar, hωbar_off, hu_bar, hpiv_bar⟩ := pivotal_of_modified_boxTerrace hn_ge2 hMN hpiv
        hΔ_T hΔ_eq rfl rfl Set.Subset.rfl h0_pos
        (u_bar := 0) ⟨⟨hIcc_sub ⟨le_rfl, hu0⟩, zero_mem_sublatticeVd d⟩, h0_Qbar⟩
        (Or.inr (le_rfl : (0 : Fin d → ℤ) ≤ 0))
      exact ⟨ωbar, hωbar_off, 0, hu_bar, hpiv_bar⟩
    · have h0_not : ∃ j : Fin d, ((n - 2 : ℕ) : ℤ) < u j := by
        by_contra! hle; apply h0_Qbar
        exact mem_localCubeBox.mpr ⟨zero_mem_cubeBox d N, fun j ↦ by
          have hj0 : (0 : ℤ) ≤ u j := hu0 j; have hj_le := hle j
          have h0j : (0 : Fin d → ℤ) j = 0 := rfl; omega⟩
      obtain ⟨j, hj_gt⟩ := h0_not
      obtain ⟨k, hk, hvd⟩ := exists_mem_sublatticeVd_on_negAxisSegment u j (L := n - 1) (by omega)
      let u_bar := u - (k : ℤ) • stdBasis j
      have hu_bar_Icc : u_bar ∈ Set.Icc 0 u :=
        ⟨fun m ↦ by
           have hm0 : (0 : ℤ) ≤ u m := hu0 m
           by_cases hmj : m = j <;> simp only [u_bar, Pi.zero_apply, Pi.sub_apply, Pi.smul_apply,
             smul_eq_mul, stdBasis_apply, hmj, ↓reduceIte, mul_one, mul_zero, sub_zero] <;> omega,
         fun m ↦ by
           by_cases hmj : m = j <;> simp only [u_bar, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
             stdBasis_apply, hmj, ↓reduceIte, mul_one, mul_zero, sub_zero] <;> omega⟩
      have hu_bar_Qbar : u_bar ∈ Qbar := by
        refine mem_localCubeBox.mpr ⟨⟨(zero_mem_cubeBox d N).1.trans hu_bar_Icc.1,
            hu_bar_Icc.2.trans hpiv.1.2⟩, fun m ↦ ?_⟩
        by_cases hmj : m = j <;> simp only [u_bar, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          stdBasis_apply, hmj, ↓reduceIte, mul_one, mul_zero, sub_zero] <;> omega
      obtain ⟨ωbar, hωbar_off, hu_bar, hpiv_bar⟩ := pivotal_of_modified_boxTerrace hn_ge2 hMN hpiv
        hΔ_T hΔ_eq rfl rfl Set.Subset.rfl h0_pos
        (u_bar := u_bar) ⟨⟨hIcc_sub hu_bar_Icc, hvd⟩, hu_bar_Qbar⟩ (Or.inr hu_bar_Icc.1)
      exact ⟨ωbar, hωbar_off, u_bar, hu_bar, hpiv_bar⟩
  · have hs_notPos : s ∉ upperClosureZ Δ := fun hspos ↦
      Set.disjoint_left.mp hpiv.2.1 (by change s ∈ C; rw [← hΔ_pos_R]; exact ⟨hspos, hsR⟩)
        (Set.mem_Iic.mpr le_rfl)
    have hpiv1 : IsPivotalFor R 0 s u ω1 :=
      ⟨hpiv.1, by simpa only [ω1, setCoord_idem] using hpiv.2.1,
        by simpa only [ω1, setCoord_idem] using hpiv.2.2⟩
    obtain ⟨_, ⟨i₁, hi₁R, hi₁NotΔ⟩, ⟨r₀, hr₀R, hr₀NotPos⟩⟩ :=
      pivotalSite_mem_boxTerrace_and_nbrs hΔ_T (fun z hz ↦ (hΔ_sub hz).2)
        (zero_mem_cubeBox d N) h0_pos hs_notPos hu0 hpiv1
    let A : Set (Fin d → ℤ) :=
      {w | ∃ k : Fin d, u + stdBasis i₁ - stdBasis k ∈ C ∧ w = u + stdBasis i₁ - stdBasis k}
    obtain ⟨U, u_bar_opt, hUs, hUC, hAU, h0U, hUagree, _, hstop⟩ :=
      exists_good_pushUp_state hn_ge2 hMN hpiv i₁ ⟨hi₁R, hi₁NotΔ⟩
    let Δbar := boxTerraceOf R U
    have hUNe : U ≠ R := fun heq ↦ hC_ne (Set.Subset.antisymm hC_solid.1 (heq ▸ hUC))
    have hUs' : IsBoxSolidAbove (Set.Icc (-(N : ℤ) • onesVec d) ((N : ℤ) • onesVec d)) U := hUs
    have hUNe' : U ≠ Set.Icc (-(N : ℤ) • onesVec d) ((N : ℤ) • onesVec d) := hUNe
    have hΔbar_T : IsBoxTerrace R Δbar := isBoxTerrace_boxTerraceOf hUs
    have hΔbar_pos_R : R ∩ upperClosureZ Δbar = U := by
      change R ∩ upperClosureZ (boxTerraceOf R U) = U
      dsimp only [R]; rw [cubeBox_def]
      rw [upperClosureZ_boxTerraceOf hUs' hUNe', Set.inter_comm, hUs'.2]
    have hΔbar_eq : Δbar = boxTerraceOf R (R ∩ upperClosureZ Δbar) := by rw [hΔbar_pos_R]
    have hagree_R : ∀ z ∈ R \ relInterior R Q, z ∈ U ↔ z ∈ C := fun z hz ↦
      ⟨fun h ↦ ((Set.ext_iff.mp hUagree z).mp ⟨h, hz.2⟩).1,
       fun h ↦ ((Set.ext_iff.mp hUagree z).mpr ⟨h, hz.2⟩).1⟩
    have hΔbar_sdiff : Δbar ∩ (R \ Q) = Δ ∩ (R \ Q) := by
      have hsub : ∀ {A₁ A₂ : Set (Fin d → ℤ)}, (∀ z ∈ R \ relInterior R Q, z ∈ A₁ ↔ z ∈ A₂) →
          boxTerraceOf R A₁ ∩ (R \ Q) ⊆ boxTerraceOf R A₂ ∩ (R \ Q) := by
        rintro A₁ A₂ hAG w ⟨⟨hw1, k, hkR, hkNot⟩, hwR, hwNotQ⟩
        have hwNotInt : w ∉ relInterior R Q := fun h ↦ hwNotQ (relInterior_subset R Q h)
        have hkNotInt : w - stdBasis k ∉ relInterior R Q := fun hkInt ↦ by
          have hkadd := ((mem_relInterior.mp hkInt).2 k).1 (by rwa [sub_add_cancel])
          rw [sub_add_cancel] at hkadd; exact hwNotQ hkadd
        exact ⟨⟨(hAG w ⟨hwR, hwNotInt⟩).mp hw1, k, hkR,
          fun hk2 ↦ hkNot ((hAG _ ⟨hkR, hkNotInt⟩).mpr hk2)⟩, hwR, hwNotQ⟩
      exact Set.Subset.antisymm (hsub hagree_R) (hsub fun z hz ↦ (hagree_R z hz).symm)
    have hΔbar_pos_sdiff :
        upperClosureZ Δbar ∩ (R \ relInterior R Q) = upperClosureZ Δ ∩ (R \ relInterior R Q) := by
      ext w; simp only [Set.mem_inter_iff, Set.mem_sdiff]
      exact ⟨fun ⟨hwpos, hwR, hwNot⟩ ↦ ⟨(hΔ_pos_R ▸ (hagree_R w ⟨hwR, hwNot⟩).mp
          (hΔbar_pos_R ▸ ⟨hwR, hwpos⟩)).1, hwR, hwNot⟩,
        fun ⟨hwpos, hwR, hwNot⟩ ↦ ⟨(hΔbar_pos_R ▸ (hagree_R w ⟨hwR, hwNot⟩).mpr
          (hΔ_pos_R ▸ ⟨hwpos, hwR⟩)).2, hwR, hwNot⟩⟩
    have hΔbar_sub : upperClosureZ Δbar ⊆ upperClosureZ Δ := by
      change upperClosureZ (boxTerraceOf R U) ⊆ upperClosureZ (boxTerraceOf R C)
      dsimp only [R, C]; rw [cubeBox_def]
      rw [upperClosureZ_boxTerraceOf hUs' hUNe', upperClosureZ_boxTerraceOf hC_solid hC_ne'.symm]
      exact upperClosureZ_mono hUC
    have h0_mem : (0 : Fin d → ℤ) ∈ upperClosureZ Δbar := (hΔbar_pos_R ▸ h0U).2
    rcases hstop with ⟨w, _, rfl, h0_spec⟩ | ⟨_, hno_Qbar, hH_U⟩
    · obtain ⟨ωbar, hωbar_off, hu_bar, hpiv_bar⟩ := pivotal_of_modified_boxTerrace hn_ge2 hMN hpiv
        hΔbar_T hΔbar_eq hΔbar_sdiff hΔbar_pos_sdiff hΔbar_sub h0_mem h0_spec
        (Or.inr (le_rfl : (0 : Fin d → ℤ) ≤ 0))
      exact ⟨ωbar, hωbar_off, 0, hu_bar, hpiv_bar⟩
    · have hu_notS : ¬ u ≤ s := fun hle ↦
        Set.disjoint_left.mp hpiv.2.1
          ((isBoxSolidAbove_iff.mp hC_solid).2 u hu_mem.1 s hsR hle) (Set.mem_Iic.mpr le_rfl)
      obtain ⟨i, j, hij, hi_n_R, hj_2_R⟩ :=
        exists_axis_indices_of_cubeBox hd (n := n) (by omega) hMN hpiv.1 hu0 hu_notS
      have hu_in_A : u ∈ A :=
        ⟨i₁, by simpa only [C, R, cubeBox_def, add_sub_cancel_right] using hu_mem.1, by abel⟩
      have hu_in_Δbar : u ∈ Δbar := ⟨hAU hu_in_A, r₀, hr₀R, fun hrU ↦ by
        have hrC : u - stdBasis r₀ ∈ C := hUC hrU; rw [← hΔ_pos_R] at hrC; exact hr₀NotPos hrC.1⟩
      have hA_desc : ∀ {w : Fin d → ℤ}, w ∈ A →
          ∃ m : Fin d, w = u + stdBasis i₁ - stdBasis m := fun ⟨m, _, hm⟩ ↦ ⟨m, hm⟩
      have hu_step_R : ∀ (q t : ℕ), q ≤ n → t ≤ 2 →
          u + (q : ℤ) • stdBasis i - (t : ℤ) • stdBasis j ∈ R := fun q t hqn ht2 ↦
        mem_cubeBox.mpr fun m ↦ by
          have hR := mem_cubeBox.mp hpiv.1 m
          have hiR := mem_cubeBox.mp hi_n_R m; have hjR := mem_cubeBox.mp hj_2_R m
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply]
            at hiR hjR ⊢
          split_ifs at hiR hjR ⊢ <;> omega
      have hu_step_Qbar : ∀ (q t : ℕ), q ≤ n - 2 → t ≤ 2 →
          u + (q : ℤ) • stdBasis i - (t : ℤ) • stdBasis j ∈ Qbar := fun q t hqn ht2 ↦
        mem_localCubeBox.mpr ⟨hu_step_R q t (by omega) ht2, fun m ↦ by
          simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasis_apply]
          split_ifs <;> omega⟩
      have hnot_i₁_eq_build : ∀ {y : Fin d → ℤ},
          (∀ m ∈ relInterior R Qbar \ A, ¬(m ∈ Δbar ∧ ∀ r : Fin d, m - stdBasis r ∉ Δbar)) →
          ∀ w ∈ relInterior R Qbar ∩ lowerCone y,
          y ∉ upperClosureZ A → ¬(w ∈ Δbar ∧ ∀ r : Fin d, w - stdBasis r ∉ Δbar) :=
        fun hno w ⟨hwint, hwy⟩ hyA ↦ hno w ⟨hwint, fun hwA ↦ hyA ⟨w, hwA, hwy⟩⟩
      have hu_bar_exists : ∃ u_bar ∈ Δbar ∩ sublatticeVd d ∩ Qbar, u_bar ∈ Δbar := by
        by_cases hii₁ : i ≠ i₁
        · have hnotA : ∀ (q' : ℕ), (u + (q' : ℤ) • stdBasis i - stdBasis j) ∉ upperClosureZ A := by
            rintro q' ⟨a, haA, hay⟩; obtain ⟨m, rfl⟩ := hA_desc haA
            have hi₁_le := hay i₁; have hj_le := hay j
            have h₁ : (u + stdBasis i₁ - stdBasis m) i₁ = u i₁ + 1 - (if i₁ = m then 1 else 0) := by
              by_cases h : i₁ = m <;> simp [h]
            have h₂ : (u + stdBasis i₁ - stdBasis m) j =
                u j + (if j = i₁ then 1 else 0) - (if j = m then 1 else 0) := by
              by_cases h1 : j = i₁ <;> by_cases h2 : j = m <;> simp [h1, h2]
            have h₃ : (u + (q' : ℤ) • stdBasis i - stdBasis j) i₁ =
                u i₁ - (if i₁ = j then 1 else 0) := by
              by_cases h1 : i₁ = j
              · subst h1; simp [show (i₁ = i) ↔ False from iff_false_intro hii₁.symm]
              · simp [h1, show (i₁ = i) ↔ False from iff_false_intro hii₁.symm]
            have h₄ : (u + (q' : ℤ) • stdBasis i - stdBasis j) j = u j - 1 := by simp [hij.symm]
            rw [h₁, h₃] at hi₁_le; rw [h₂, h₄] at hj_le
            by_cases hji : j = i₁
            · subst hji; by_cases hmi : m = j
              · simp [hmi] at hi₁_le
              · simp [show j = m ↔ False from iff_false_intro (Ne.symm hmi)] at hi₁_le
            · by_cases hmi : m = i₁
              · subst hmi; simp [show (j = m) ↔ False from iff_false_intro hji] at hj_le
              · simp [show i₁ = m ↔ False from iff_false_intro (Ne.symm hmi),
                  show i₁ = j ↔ False from iff_false_intro (Ne.symm hji)] at hi₁_le
          refine find_sublatticeVd_from_ray hn (L := n - 3) (by omega) (u := u) (i := i) (j := j)
            (A := A) hΔbar_T hΔbar_eq hu_in_Δbar
            (fun q _ ↦ by simpa only [Nat.cast_zero, zero_smul, sub_zero] using
              hu_step_Qbar q 0 (by omega) (by omega))
            (fun q _ ↦ by simpa only [Nat.cast_one, one_smul] using
              hu_step_Qbar q 1 (by omega) (by omega))
            hno_Qbar (fun y q hq1 hqn hy_eq ↦ by
              rcases hy_eq with rfl | rfl
              · exact hnotA q
              · exact hnotA (q - 1))
            (fun y q hq1 hqn hy_eq ↦
              ⟨fun k ↦ by
                 rcases hy_eq with rfl | rfl <;> by_cases hki : k = i <;> by_cases hkj : k = j <;>
                   simp [hki, hkj] <;> omega,
               1, by omega, fun k ↦ by
                 rcases hy_eq with rfl | rfl <;> by_cases hki : k = i <;> by_cases hkj : k = j <;>
                   simp [hki, hkj] <;> omega⟩)
        · have hii₁' : i = i₁ := not_ne_iff.mp hii₁; subst hii₁'
          let v := u + stdBasis i - stdBasis j
          have hvR : v ∈ R := by
            have h := hu_step_R 1 1 (by omega) (by omega); simpa [v] using h
          have hvQbar : v ∈ Qbar := by
            have h := hu_step_Qbar 1 1 (by omega) (by omega); simpa [v] using h
          have hv_in_A : v ∈ A := ⟨j, by
            have hi₁C : u + stdBasis i ∈ C :=
              (isBoxSolidAbove_iff.mp hC_solid).2 u hu_mem.1 _ hi₁R (le_add_stdBasis u i)
            by_contra hj_notC; exact hi₁NotΔ ⟨hi₁C, j, hvR, hj_notC⟩, rfl⟩
          by_cases hvΔ : v ∈ Δbar
          · refine find_sublatticeVd_from_ray hn (L := n - 4) (by omega) (u := u) (i := i) (j := j)
              (A := A) hΔbar_T hΔbar_eq hvΔ
              (fun q hq ↦ by
                have h := hu_step_Qbar (q + 1) 1 (by omega) (by omega)
                have heq : u + ((q + 1 : ℕ) : ℤ) • stdBasis i - ((1 : ℕ) : ℤ) • stdBasis j =
                    v + (q : ℤ) • stdBasis i := by
                  simp only [v, Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]; abel
                rwa [heq] at h)
              (fun q hq ↦ by
                have h := hu_step_Qbar (q + 1) 2 (by omega) le_rfl
                have heq : u + ((q + 1 : ℕ) : ℤ) • stdBasis i - ((2 : ℕ) : ℤ) • stdBasis j =
                    v + (q : ℤ) • stdBasis i - stdBasis j := by
                  simp only [v, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_zsmul, one_zsmul,
                    two_zsmul]; abel
                rwa [heq] at h)
              hno_Qbar (fun y q hq1 hqn hy_eq ↦ by
                rintro ⟨a, haA, hay⟩; obtain ⟨m, rfl⟩ := hA_desc haA; have hj_le := hay j
                rcases hy_eq with rfl | rfl <;> by_cases hjm : j = m <;>
                  simp [v, hij.symm, hjm] at hj_le <;> omega)
              (fun y q hq1 hqn hy_eq ↦
                ⟨fun k ↦ by
                   rcases hy_eq with rfl | rfl <;> by_cases hki : k = i <;> by_cases hkj : k = j <;>
                     simp [v, hki, hkj] <;> omega,
                 2, le_rfl, fun k ↦ by
                   rcases hy_eq with rfl | rfl <;> by_cases hki : k = i <;> by_cases hkj : k = j <;>
                     simp [v, hki, hkj] <;> omega⟩)
          · let w := u - stdBasis j
            have hw_eq : v - stdBasis i = w := by simp [v, w]; abel
            have hwR : w ∈ R := by simpa only [w, Nat.cast_zero, zero_smul, add_zero, Nat.cast_one,
              one_smul] using hu_step_R 0 1 (by omega) (by omega)
            have hwQbar : w ∈ Qbar := by simpa only [w, Nat.cast_zero, zero_smul, add_zero,
              Nat.cast_one, one_smul] using hu_step_Qbar 0 1 (by omega) (by omega)
            have hwU : w ∈ U := by
              by_contra hwNotU; apply hvΔ; rw [hΔbar_eq]
              exact ⟨⟨hvR, (hΔbar_pos_R ▸ hAU hv_in_A).2⟩, i, hw_eq ▸ hwR,
                fun h ↦ hwNotU (hΔbar_pos_R ▸ hw_eq ▸ h)⟩
            have hwΔ : w ∈ Δbar := by
              by_contra hwNotΔ
              have hu_diff := isSolidAbove_iff.mp hΔbar_T.isSolidAbove_upperClosureZ_diff _
                ⟨(hΔbar_pos_R ▸ hwU).2, hwNotΔ⟩ u (sub_stdBasis_le u j)
              exact hu_diff.2 hu_in_Δbar
            have hw_notA : w ∉ upperClosureZ A := by
              rintro ⟨a, haA, haw⟩; obtain ⟨m, rfl⟩ := hA_desc haA
              have hi_le := haw i; have hj_le := haw j
              by_cases him : i = m
              · by_cases hjm : j = m
                · exact hij (him.trans hjm.symm)
                · simp [w, him, hjm] at hi_le hj_le
              · by_cases hjm : j = m
                · subst hjm; simp [w] at hi_le
                · simp [w, him, hjm] at hi_le hj_le; omega
            have hbound : ∀ k : Fin d, w k < u k + ((n - 2 : ℕ) : ℤ) := fun k ↦ by
              by_cases hkj : k = j
              · subst hkj; simp only [w, Pi.sub_apply, stdBasis_apply, ↓reduceIte]; omega
              · simp only [w, Pi.sub_apply, stdBasis_apply, hkj, ↓reduceIte, sub_zero]; omega
            have hlow : ∃ c : ℤ, c ≤ 2 ∧ ∀ k : Fin d, u k - c ≤ w k := ⟨1, by omega, fun k ↦ by
              by_cases hkj : k = j
              · subst hkj; simp only [w, Pi.sub_apply, stdBasis_apply, ↓reduceIte, le_rfl]
              · simp only [w, Pi.sub_apply, stdBasis_apply, hkj, ↓reduceIte, sub_zero]; omega⟩
            exact find_sublatticeVd_along_ray_to_relBoundary hn hΔbar_T ⟨hwΔ, hwQbar⟩
              (fun z hz ↦ hnot_i₁_eq_build hno_Qbar z hz hw_notA) hbound hlow
      obtain ⟨u_bar, hu_bar, _⟩ := hu_bar_exists
      have hu_bar_int : u_bar ∉ boxTerraceInterior R Δbar ∨ u_bar ∈ upperCone 0 := by
        by_cases hmem : u_bar ∈ boxTerraceInterior R Δbar
        · exact Or.inr (hH_U hmem)
        · exact Or.inl hmem
      obtain ⟨ωbar, hωbar_off, hu_bar_spec, hpiv_bar⟩ := pivotal_of_modified_boxTerrace hn_ge2 hMN
        hpiv hΔbar_T hΔbar_eq hΔbar_sdiff hΔbar_pos_sdiff hΔbar_sub h0_mem hu_bar hu_bar_int
      exact ⟨ωbar, hωbar_off, u_bar, hu_bar_spec, hpiv_bar⟩

end PropModification

end Papers.arxiv_2208_13115
