module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Meyerovitch, Shrey Sanadhya, Yaar
   Solomon, "A note on reduction of tiling problems", arXiv:2211.07140,
   https://arxiv.org/abs/2211.07140. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07140.RigidTileSystem

import Papers.arxiv_2211_07140.BoxesAndFrames
import Papers.arxiv_2211_07140.JigsawTiles
import Papers.arxiv_2211_07140.RigidTiles1D
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rigid Tile Systems in All Dimensions (Lemma 2.1)

Constructs `RigidTileSystem (d' + 2) s L` via `JigsawData` (equations `\eqref{eq:T}` and
`\eqref{eq:Tj}` of Meyerovitch, Sanadhya, and Solomon, *A note on reduction of tiling problems*,
`arXiv:2211.07140`), and combines $d = 0$, $d = 1$, and $d \ge 2$ into `exists_rigidTileSystem`.

## Main declarations

- `Papers.arxiv_2211_07140.rigidTileSystemSuccSucc`: explicit rigid tile system in dimension
  $d + 2 \ge 2$.
- `Papers.arxiv_2211_07140.exists_rigidTileSystem`: Lemma 2.1 for
  all $d, s \in \mathbb{N}$ and all subgroups $L \le \mathbb{Z}^d$.

## Source correspondence

- `reduction_paper.tex` (`arXiv:2211.07140`):
  -  (lines 208–220) and proof `\eqref{eq:T}`–`\eqref{eq:Tj}`
    (lines 232–299): `rigidTileSystemSuccSucc`, `exists_rigidTileSystem`.

## Formalization Notes

None.
-/

public section

open Function Set
open scoped Pointwise

namespace Papers.arxiv_2211_07140

/-- Explicit rigid tile system in dimension $d + 2 \ge 2$ (, equations
`\eqref{eq:T}`–`\eqref{eq:Tj}`). -/
noncomputable def rigidTileSystemSuccSucc (d' s : ℕ) (L : AddSubgroup (Fin (d' + 2) → ℤ)) :
    RigidTileSystem (d' + 2) s L := by
  classical
  let d : ℕ := d' + 2
  let M : Submodule ℤ (Fin d → ℤ) := L.toIntSubmodule
  have : Module.Free ℤ M := Module.free_of_finite_type_torsion_free'
  let r : ℕ := Module.finrank ℤ M
  have hr : r ≤ d := (Submodule.finrank_le M).trans_eq (Module.finrank_fin_fun ℤ)
  let b : Module.Basis (Fin r) ℤ M := Module.finBasis ℤ M
  let P : JigsawData d s r :=
    { hd := by dsimp [d]; omega
      hr := hr
      L := L
      w := fun l ↦ (b l).1
      hw_mem := fun l ↦ (b l).2
      hw_indep := b.linearIndependent.map' M.subtype (Submodule.ker_subtype M)
      hw_span := fun x hx ↦ by
        refine ⟨fun l ↦ b.repr ⟨x, hx⟩ l, ?_⟩
        have hsum := b.sum_repr ⟨x, hx⟩
        have hval : M.subtype ⟨x, hx⟩ = ∑ l, b.repr ⟨x, hx⟩ l • M.subtype (b l) := by
          simpa only [map_sum, map_smul] using (congrArg M.subtype hsum).symm
        exact hval }
  let T : Finset (Fin d → ℤ) := P.activeSet P.baseActive
  let T_tuple : Fin s → Finset (Fin d → ℤ) := fun j ↦ P.activeSet (P.tileActive j)
  have hfd_T : IsDirectSum (T : Set (Fin d → ℤ))
      (scaleSubgroup P.N (⊤ : AddSubgroup (Fin d → ℤ)) : Set (Fin d → ℤ)) Set.univ :=
    P.activeSet_isFundamentalDomain P.baseActive
  have htile0_T :
      TileZero (fun _ : Fin 1 ↦ (T : Set (Fin d → ℤ))) Set.univ =
        {fun _ : Fin 1 ↦
          (scaleSubgroup P.N (⊤ : AddSubgroup (Fin d → ℤ)) : Set (Fin d → ℤ))} := by
    ext C
    constructor
    · intro hC
      rw [mem_tileZero_iff, mem_tile_iff] at hC
      obtain ⟨⟨hds, _, hunion⟩, _, h0mem⟩ := hC
      let C0 : Set (Fin d → ℤ) := C 0
      have h0_C0 : (0 : Fin d → ℤ) ∈ C0 := by
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h0mem
        fin_cases j; exact hj
      have hC0_disj : ∀ {c₁ c₂ : Fin d → ℤ}, c₁ ∈ C0 → c₂ ∈ C0 → c₁ ≠ c₂ →
          Disjoint (T : Set (Fin d → ℤ)) ((c₂ - c₁) +ᵥ (T : Set (Fin d → ℤ))) := by
        intro c₁ c₂ hc₁ hc₂ hne
        rw [Set.disjoint_left]
        rintro t ht ⟨t', ht', heq⟩
        have hsum : t + c₁ = t' + c₂ := by
          ext α; have hα := congrFun heq α
          simp only [vadd_eq_add, Pi.add_apply, Pi.sub_apply] at hα ⊢; linarith
        exact hne ((isDirectSum_add_iff.mp (hds 0)) t ht c₁ hc₁ t' ht' c₂ hc₂ hsum).2
      have hC0_step : ∀ {c : Fin d → ℤ} (hc : c ∈ C0) (α : Fin d),
          c + (P.N : ℤ) • Pi.single α 1 ∈ C0 ∧ c - (P.N : ℤ) • Pi.single α 1 ∈ C0 := by
        intro c hc α
        let i : Fin P.K := ⟨α.1, by have := α.2; rw [P.K_def]; omega⟩
        have hi_base : i ∈ P.baseActive := (P.mem_baseActive_iff i).mpr α.2
        have hsh_eq : P.shift i = (P.N : ℤ) • Pi.single α 1 := P.shift_lt α.2
        constructor
        · have hx_miss : c + P.shift i + P.center i ∉ c +ᵥ (T : Set (Fin d → ℤ)) := by
            rintro ⟨t, ht, heq⟩
            have hteq : t = P.shift i + P.center i := by
              ext β; have hβ := congrFun heq β; simp at hβ ⊢; linarith
            rw [hteq, Finset.mem_coe, P.mem_activeSet_iff] at ht
            rcases ht with ⟨htb, _⟩ | ⟨i', _, htbump⟩
            · have hp :
                  P.shift i + P.center i ∈ P.shift i +ᵥ (boxFinset d P.m : Set (Fin d → ℤ)) :=
                ⟨P.center i, P.pocket_subset_box i (by
                  rw [P.mem_pocket_iff]
                  exact ⟨0, zero_mem_boxFinset d (4 * P.K), add_zero _⟩), rfl⟩
              exact Set.disjoint_left.mp (P.coset_box_disjoint (P.shift_mem_scaleTop i)
                (scaleSubgroup P.N _).zero_mem (P.shift_ne_zero i)) hp (by simpa using htb)
            · rw [P.mem_bump_iff] at htbump
              obtain ⟨y, hy, hyeq⟩ := htbump
              have hy_p := P.dent_subset_pocket i' hy
              rw [P.mem_pocket_iff] at hy_p
              obtain ⟨py, hpy, hpy_eq⟩ := hy_p
              have hq_eq : P.shift i = P.shift i' := by
                have hfd := isDirectSum_iff.mp (boxFinset_isFundamentalDomain d P.m)
                have h1 : P.center i ∈ boxFinset d P.m := P.pocket_subset_box i (by
                  rw [P.mem_pocket_iff]; exact ⟨0, zero_mem_boxFinset d (4 * P.K), add_zero _⟩)
                have h2 : P.center i' + py ∈ boxFinset d P.m := by
                  rw [hpy_eq]; exact P.pocket_subset_box i' (P.dent_subset_pocket i' hy)
                have hsum : P.center i + P.shift i = (P.center i' + py) + P.shift i' := by
                  rw [hpy_eq, add_comm (P.center i) (P.shift i),
                    add_comm y (P.shift i'), hyeq]
                exact (hfd.2.1 _ h1 _ (P.shift_mem_scaleTop i) _ h2
                  _ (P.shift_mem_scaleTop i') hsum).2
              have hce : P.center i = P.center i' + py := by
                ext β; have h1 := congrFun hyeq β; have h2 := congrFun hpy_eq β
                have h3 := congrFun hq_eq β; simp at h1 h2 h3 ⊢; linarith
              have hi_eq : i = i' := by
                by_contra hne
                exact Finset.disjoint_left.mp (P.pocket_disjoint hne)
                  (by rw [P.mem_pocket_iff]; exact ⟨0, zero_mem_boxFinset d (4 * P.K), add_zero _⟩)
                  (by rw [P.mem_pocket_iff]; exact ⟨py, hpy, hce.symm⟩)
              subst hi_eq
              have hy_eq : y = P.center i := add_left_cancel hyeq
              rw [P.mem_dent_iff, hy_eq] at hy
              obtain ⟨z, hz, hzeq⟩ := hy
              have hz0 : z = 0 := add_left_cancel (hzeq.trans (add_zero _).symm)
              have hri1 : 1 ≤ P.rad i := by have := (P.rad_bounds i).1; omega
              exact zero_notMem_frameFinset hri1 (hz0 ▸ hz)
          have hcov :
              c + P.shift i + P.center i ∈ ⋃ j : Fin 1, (T : Set (Fin d → ℤ)) + C j :=
            hunion ▸ Set.mem_univ _
          simp only [Set.mem_iUnion, Fin.exists_fin_one, Set.mem_add] at hcov
          obtain ⟨t', ht', c', hc', heq⟩ := hcov
          have hne : c ≠ c' := by
            rintro rfl
            exact hx_miss ⟨t', ht', by simp only [vadd_eq_add]; rw [add_comm c t']; exact heq⟩
          have hv'_disj :
              Disjoint (t' +ᵥ (frameFinset d (P.rad i) : Set (Fin d → ℤ)))
                (T : Set (Fin d → ℤ)) := by
            rw [Set.disjoint_left]
            rintro _ ⟨y, hy, rfl⟩ hmemT
            have hbump_mem : P.shift i + (P.center i + y) ∈ (T : Set (Fin d → ℤ)) := by
              rw [Finset.mem_coe, P.mem_activeSet_iff]
              right; refine ⟨i, hi_base, ?_⟩
              rw [P.mem_bump_iff]; refine ⟨P.center i + y, ?_, rfl⟩
              rw [P.mem_dent_iff]; exact ⟨y, hy, rfl⟩
            have hother :
                P.shift i + (P.center i + y) ∈ (c' - c) +ᵥ (T : Set (Fin d → ℤ)) := by
              refine ⟨t' + y, hmemT, ?_⟩
              ext β; have hβ := congrFun heq β; simp at hβ ⊢; linarith
            exact Set.disjoint_left.mp (hC0_disj hc hc' hne) hbump_mem hother
          obtain ⟨hv'_eq, _⟩ :=
            P.eq_center_of_vadd_frame_disjoint P.baseActive i ht' hv'_disj
          have hc'_eq : c' = c + P.shift i := by
            ext β; have h1 := congrFun hv'_eq β; have h2 := congrFun heq β; simp at h1 h2 ⊢
            linarith
          rwa [← hsh_eq, ← hc'_eq]
        · have hx_miss : c + P.center i + Pi.single P.α₀ (P.rad i : ℤ) ∉
              c +ᵥ (T : Set (Fin d → ℤ)) := by
            rintro ⟨t, ht, heq⟩
            have hteq : t = P.center i + Pi.single P.α₀ (P.rad i : ℤ) := by
              ext β; have hβ := congrFun heq β; simp at hβ ⊢; linarith
            rw [hteq, Finset.mem_coe, P.mem_activeSet_iff] at ht
            rcases ht with ⟨_, hnd⟩ | ⟨i', _, htbump⟩
            · apply hnd i hi_base
              rw [P.mem_dent_iff]
              refine ⟨Pi.single P.α₀ (P.rad i : ℤ), ?_, rfl⟩
              have hri1 : 1 ≤ P.rad i := by have := (P.rad_bounds i).1; omega
              exact single_mem_frameFinset hri1 P.α₀ _ (Or.inl rfl)
            · have hp_in : P.center i + Pi.single P.α₀ (P.rad i : ℤ) ∈ boxFinset d P.m :=
                P.pocket_subset_box i (by
                  rw [P.mem_pocket_iff]
                  refine ⟨Pi.single P.α₀ (P.rad i : ℤ), ?_, rfl⟩
                  rw [mem_boxFinset_iff]; intro β
                  have hri := P.rad_bounds i
                  by_cases hβ : β = P.α₀
                  · subst hβ; simp; omega
                  · simp [Pi.single_eq_of_ne hβ])
              exact Set.disjoint_left.mp (P.bump_disjoint_box i') htbump hp_in
          have hcov : c + P.center i + Pi.single P.α₀ (P.rad i : ℤ) ∈
              ⋃ j : Fin 1, (T : Set (Fin d → ℤ)) + C j :=
            hunion ▸ Set.mem_univ _
          simp only [Set.mem_iUnion, Fin.exists_fin_one, Set.mem_add] at hcov
          obtain ⟨t', ht', c', hc', heq⟩ := hcov
          have hne : c ≠ c' := by
            rintro rfl
            exact hx_miss ⟨t', ht', by simp only [vadd_eq_add]; rw [add_comm c t']; exact heq⟩
          have hcov_u : P.center i + Pi.single P.α₀ (P.rad i : ℤ) ∈
              (c' - c) +ᵥ (T : Set (Fin d → ℤ)) := by
            refine ⟨t', ht', ?_⟩
            ext β; have hβ := congrFun heq β; simp at hβ ⊢; linarith
          obtain ⟨hu'_eq, _⟩ := P.eq_bump_center_of_dent_cover
            P.baseActive P.baseActive (hC0_disj hc hc' hne) hcov_u
          have hc'_eq : c' = c - P.shift i := by
            ext β; have hβ := congrFun hu'_eq β; simp at hβ ⊢; linarith
          rwa [← hsh_eq, ← hc'_eq]
      have hscale_sub :
          (scaleSubgroup P.N (⊤ : AddSubgroup (Fin d → ℤ)) : Set (Fin d → ℤ)) ⊆ C0 := by
        rintro _ ⟨q, _, rfl⟩
        suffices hgen : ∀ (k : Fin (d + 1)) (q : Fin d → ℤ),
            (∀ α : Fin d, k.1 ≤ α.1 → q α = 0) → (P.N : ℤ) • q ∈ C0 by
          exact hgen ⟨d, Nat.lt_succ_self d⟩ q (fun α hα ↦ absurd α.2 (Nat.not_lt.mpr hα))
        intro k
        induction k using Fin.induction with
        | zero =>
          intro q hq
          have hq0 : q = 0 := funext fun α ↦ hq α (Nat.zero_le _)
          simpa [hq0] using h0_C0
        | succ k ih =>
          intro q hq
          let αk : Fin d := ⟨k.1, k.2⟩
          let q' : Fin d → ℤ := Function.update q αk 0
          have hq'_mem : (P.N : ℤ) • q' ∈ C0 := by
            refine ih q' fun α hα ↦ ?_
            by_cases hαk : α = αk
            · simp [q', hαk]
            · rw [Fin.val_castSucc] at hα
              have : k.1 + 1 ≤ α.1 := by
                have : α.1 ≠ k.1 := fun h ↦ hαk (Fin.ext h)
                omega
              simp [q', Function.update_of_ne hαk, hq α this]
          have hq_decomp :
              (P.N : ℤ) • q = (P.N : ℤ) • q' + q αk • ((P.N : ℤ) • Pi.single αk 1) := by
            ext β
            by_cases hβ : β = αk
            · subst hβ; simp [q', zsmul_eq_mul]; ring
            · simp [q', Function.update_of_ne hβ, Pi.single_eq_of_ne hβ]
          rw [hq_decomp]
          generalize q αk = cα
          induction cα using Int.induction_on with
          | zero => simpa using hq'_mem
          | succ n ihn =>
            have h1 : (P.N : ℤ) • q' + ((n : ℤ) + 1) • ((P.N : ℤ) • Pi.single αk 1) =
                ((P.N : ℤ) • q' + (n : ℤ) • ((P.N : ℤ) • Pi.single αk 1)) +
                  (P.N : ℤ) • Pi.single αk 1 := by
              rw [add_zsmul, one_zsmul, add_assoc]
            rw [h1]; exact (hC0_step ihn αk).1
          | pred n ihn =>
            have h1 : (P.N : ℤ) • q' + (-(n : ℤ) - 1) • ((P.N : ℤ) • Pi.single αk 1) =
                ((P.N : ℤ) • q' + (-(n : ℤ)) • ((P.N : ℤ) • Pi.single αk 1)) -
                  (P.N : ℤ) • Pi.single αk 1 := by
              rw [sub_zsmul, one_zsmul, sub_eq_add_neg, add_assoc, ← sub_eq_add_neg]
            rw [h1]; exact (hC0_step ihn αk).2
      have hC0_eq :
          C0 = (scaleSubgroup P.N (⊤ : AddSubgroup (Fin d → ℤ)) : Set (Fin d → ℤ)) := by
        refine Set.Subset.antisymm ?_ hscale_sub
        intro c hc
        obtain ⟨t, ht, q, hq, htc⟩ := (isDirectSum_iff.mp hfd_T).2.2 c (Set.mem_univ c)
        have ht0 : t = 0 := ((isDirectSum_add_iff.mp (hds 0))
          t ht q (hscale_sub hq) 0 (P.zero_mem_activeSet _) c hc (by rw [zero_add, htc])).1
        rw [← htc, ht0, zero_add]; exact hq
      rw [Set.mem_singleton_iff]
      ext j x; fin_cases j; exact Set.ext_iff.mp hC0_eq x
    · rintro rfl
      rw [mem_tileZero_iff, mem_tile_iff]
      refine ⟨⟨fun j ↦ ?_, fun i j hij ↦ absurd (Subsingleton.elim i j) hij, ?_⟩,
        fun i j hij ↦ absurd (Subsingleton.elim i j) hij, ?_⟩
      · fin_cases j; rw [hfd_T.add_eq]; exact hfd_T
      · ext x; simp only [Set.mem_iUnion, Fin.exists_fin_one, Set.mem_univ, iff_true]
        rw [hfd_T.add_eq]; exact Set.mem_univ x
      · simp only [Set.mem_iUnion, Fin.exists_fin_one]
        exact (scaleSubgroup P.N (⊤ : AddSubgroup (Fin d → ℤ))).zero_mem
  have hprop_b : ∀ j : Fin s,
      IsDirectSum (T_tuple j : Set (Fin d → ℤ)) (scaleSubgroup P.N L : Set (Fin d → ℤ))
        ((T : Set (Fin d → ℤ)) + (scaleSubgroup P.N L : Set (Fin d → ℤ))) := by
    intro j
    have hfd_j := P.activeSet_isFundamentalDomain (P.tileActive j)
    have hNL_le : (scaleSubgroup P.N L : Set (Fin d → ℤ)) ⊆
        (scaleSubgroup P.N (⊤ : AddSubgroup (Fin d → ℤ)) : Set (Fin d → ℤ)) := by
      intro x hx; rw [coe_scaleSubgroup] at hx ⊢; obtain ⟨y, _, rfl⟩ := hx; exact ⟨y, trivial, rfl⟩
    have hds_add :
        IsDirectSum (T_tuple j : Set (Fin d → ℤ)) (scaleSubgroup P.N L : Set (Fin d → ℤ))
          ((T_tuple j : Set (Fin d → ℤ)) + (scaleSubgroup P.N L : Set (Fin d → ℤ))) := by
      rw [isDirectSum_add_iff]
      intro t₁ ht₁ u₁ hu₁ t₂ ht₂ u₂ hu₂ heq
      exact (isDirectSum_iff.mp hfd_j).2.1 t₁ ht₁ u₁ (hNL_le hu₁) t₂ ht₂ u₂ (hNL_le hu₂) heq
    rw [← P.activeSet_tileActive_add_scaleL_eq j]
    exact hds_add
  have hfd_T_NL : IsDirectSum (T : Set (Fin d → ℤ)) (scaleSubgroup P.N L : Set (Fin d → ℤ))
      ((T : Set (Fin d → ℤ)) + (scaleSubgroup P.N L : Set (Fin d → ℤ))) := by
    rw [isDirectSum_add_iff]
    intro t₁ ht₁ u₁ hu₁ t₂ ht₂ u₂ hu₂ heq
    have hNL_le : (scaleSubgroup P.N L : Set (Fin d → ℤ)) ⊆
        (scaleSubgroup P.N (⊤ : AddSubgroup (Fin d → ℤ)) : Set (Fin d → ℤ)) := by
      intro x hx; rw [coe_scaleSubgroup] at hx ⊢; obtain ⟨y, _, rfl⟩ := hx; exact ⟨y, trivial, rfl⟩
    exact (isDirectSum_iff.mp hfd_T).2.1 t₁ ht₁ u₁ (hNL_le hu₁) t₂ ht₂ u₂ (hNL_le hu₂) heq
  refine
    { N := P.N
      N_pos := P.N_pos
      T := T
      zero_mem_T := P.zero_mem_activeSet P.baseActive
      T_tuple := T_tuple
      zero_mem_T_tuple := fun j ↦ P.zero_mem_activeSet (P.tileActive j)
      tileZero_T_eq := htile0_T
      directSum_T_tuple_eq := hprop_b
      mem_tileZero_T_tuple_iff := fun C_tilde ↦ ?_ }
  rw [mem_tileZero_iff, mem_tile_iff]
  constructor
  · rintro ⟨⟨hds, hdisj, hunion⟩, _, h0mem⟩
    let U : Set (Fin d → ℤ) := ⋃ j, C_tilde j
    have hpair_disj : ∀ {j₁ j₂ : Fin s} {c₁ c₂ : Fin d → ℤ},
        c₁ ∈ C_tilde j₁ → c₂ ∈ C_tilde j₂ → ¬(j₁ = j₂ ∧ c₁ = c₂) →
        Disjoint (T_tuple j₁ : Set (Fin d → ℤ))
          ((c₂ - c₁) +ᵥ (T_tuple j₂ : Set (Fin d → ℤ))) := by
      intro j₁ j₂ c₁ c₂ hc₁ hc₂ hne
      rw [Set.disjoint_left]
      rintro t₁ ht₁ ⟨t₂, ht₂, heq⟩
      have hsum : t₁ + c₁ = t₂ + c₂ := by
        ext α; have hα := congrFun heq α; simp at hα ⊢; linarith
      by_cases hj : j₁ = j₂
      · subst hj
        exact hne ⟨rfl, ((isDirectSum_add_iff.mp (hds j₁)) t₁ ht₁ c₁ hc₁ t₂ ht₂ c₂ hc₂ hsum).2⟩
      · exact Set.disjoint_left.mp (hdisj hj)
          (Set.add_mem_add ht₁ hc₁) (hsum ▸ Set.add_mem_add ht₂ hc₂)
    have hgen_fwd : ∀ {j : Fin s} {c : Fin d → ℤ} (hc : c ∈ C_tilde j)
        {i : Fin P.K} (hi : i ∈ P.tileActive j),
        ∃ j' : Fin s, c + P.shift i ∈ C_tilde j' ∧ i ∈ P.tileActive j' := by
      intro j c hc i hi
      have hx_miss : c + P.shift i + P.center i ∉ c +ᵥ (T_tuple j : Set (Fin d → ℤ)) := by
        rintro ⟨t, ht, heq⟩
        have hteq : t = P.shift i + P.center i := by
          ext β; have hβ := congrFun heq β; simp at hβ ⊢; linarith
        rw [hteq, Finset.mem_coe, P.mem_activeSet_iff] at ht
        rcases ht with ⟨htb, _⟩ | ⟨i', _, htbump⟩
        · have hp :
              P.shift i + P.center i ∈ P.shift i +ᵥ (boxFinset d P.m : Set (Fin d → ℤ)) :=
            ⟨P.center i, P.pocket_subset_box i (by
              rw [P.mem_pocket_iff]; exact ⟨0, zero_mem_boxFinset d (4 * P.K), add_zero _⟩), rfl⟩
          exact Set.disjoint_left.mp (P.coset_box_disjoint (P.shift_mem_scaleTop i)
            (scaleSubgroup P.N _).zero_mem (P.shift_ne_zero i)) hp (by simpa using htb)
        · rw [P.mem_bump_iff] at htbump
          obtain ⟨y, hy, hyeq⟩ := htbump
          have hy_p := P.dent_subset_pocket i' hy
          rw [P.mem_pocket_iff] at hy_p
          obtain ⟨py, hpy, hpy_eq⟩ := hy_p
          have hq_eq : P.shift i = P.shift i' := by
            have hfd := isDirectSum_iff.mp (boxFinset_isFundamentalDomain d P.m)
            have h1 : P.center i ∈ boxFinset d P.m := P.pocket_subset_box i (by
              rw [P.mem_pocket_iff]; exact ⟨0, zero_mem_boxFinset d (4 * P.K), add_zero _⟩)
            have h2 : P.center i' + py ∈ boxFinset d P.m := by
              rw [hpy_eq]; exact P.pocket_subset_box i' (P.dent_subset_pocket i' hy)
            have hsum : P.center i + P.shift i = (P.center i' + py) + P.shift i' := by
              rw [hpy_eq, add_comm (P.center i) (P.shift i),
                add_comm y (P.shift i'), hyeq]
            exact (hfd.2.1 _ h1 _ (P.shift_mem_scaleTop i) _ h2
              _ (P.shift_mem_scaleTop i') hsum).2
          have hce : P.center i = P.center i' + py := by
            ext β; have h1 := congrFun hyeq β; have h2 := congrFun hpy_eq β
            have h3 := congrFun hq_eq β; simp at h1 h2 h3 ⊢; linarith
          have hi_eq : i = i' := by
            by_contra hne
            exact Finset.disjoint_left.mp (P.pocket_disjoint hne)
              (by rw [P.mem_pocket_iff]; exact ⟨0, zero_mem_boxFinset d (4 * P.K), add_zero _⟩)
              (by rw [P.mem_pocket_iff]; exact ⟨py, hpy, hce.symm⟩)
          subst hi_eq
          have hy_eq : y = P.center i := add_left_cancel hyeq
          rw [P.mem_dent_iff, hy_eq] at hy
          obtain ⟨z, hz, hzeq⟩ := hy
          have hz0 : z = 0 := add_left_cancel (hzeq.trans (add_zero _).symm)
          have hri1 : 1 ≤ P.rad i := by have := (P.rad_bounds i).1; omega
          exact zero_notMem_frameFinset hri1 (hz0 ▸ hz)
      have hcov :
          c + P.shift i + P.center i ∈ ⋃ j', (T_tuple j' : Set (Fin d → ℤ)) + C_tilde j' := by
        rw [hunion]; exact Set.mem_univ _
      simp only [Set.mem_iUnion, Set.mem_add] at hcov
      obtain ⟨j', t', ht', c', hc', heq⟩ := hcov
      have hne : ¬(j = j' ∧ c = c') := by
        rintro ⟨rfl, rfl⟩
        exact hx_miss ⟨t', ht', by simp only [vadd_eq_add]; rw [add_comm c t']; exact heq⟩
      have hv'_disj :
          Disjoint (t' +ᵥ (frameFinset d (P.rad i) : Set (Fin d → ℤ)))
            (T_tuple j' : Set (Fin d → ℤ)) := by
        rw [Set.disjoint_left]
        rintro _ ⟨y, hy, rfl⟩ hmemT
        have hbump_mem : P.shift i + (P.center i + y) ∈ (T_tuple j : Set (Fin d → ℤ)) := by
          rw [Finset.mem_coe, P.mem_activeSet_iff]
          right; refine ⟨i, hi, ?_⟩
          rw [P.mem_bump_iff]; refine ⟨P.center i + y, ?_, rfl⟩
          rw [P.mem_dent_iff]; exact ⟨y, hy, rfl⟩
        have hother :
            P.shift i + (P.center i + y) ∈ (c' - c) +ᵥ (T_tuple j' : Set (Fin d → ℤ)) := by
          refine ⟨t' + y, hmemT, ?_⟩
          ext β; have hβ := congrFun heq β; simp at hβ ⊢; linarith
        exact Set.disjoint_left.mp (hpair_disj hc hc' hne) hbump_mem hother
      obtain ⟨hv'_eq, hi'⟩ :=
        P.eq_center_of_vadd_frame_disjoint (P.tileActive j') i ht' hv'_disj
      have hc'_eq : c' = c + P.shift i := by
        ext β; have h1 := congrFun hv'_eq β; have h2 := congrFun heq β; simp at h1 h2 ⊢
        linarith
      exact ⟨j', hc'_eq ▸ hc', hi'⟩
    have hgen_back : ∀ {j : Fin s} {c : Fin d → ℤ} (hc : c ∈ C_tilde j)
        {i : Fin P.K} (hi : i ∈ P.tileActive j),
        ∃ j' : Fin s, c - P.shift i ∈ C_tilde j' ∧ i ∈ P.tileActive j' := by
      intro j c hc i hi
      have hx_miss : c + P.center i + Pi.single P.α₀ (P.rad i : ℤ) ∉
          c +ᵥ (T_tuple j : Set (Fin d → ℤ)) := by
        rintro ⟨t, ht, heq⟩
        have hteq : t = P.center i + Pi.single P.α₀ (P.rad i : ℤ) := by
          ext β; have hβ := congrFun heq β; simp at hβ ⊢; linarith
        rw [hteq, Finset.mem_coe, P.mem_activeSet_iff] at ht
        rcases ht with ⟨_, hnd⟩ | ⟨i', _, htbump⟩
        · apply hnd i hi
          rw [P.mem_dent_iff]
          refine ⟨Pi.single P.α₀ (P.rad i : ℤ), ?_, rfl⟩
          have hri1 : 1 ≤ P.rad i := by have := (P.rad_bounds i).1; omega
          exact single_mem_frameFinset hri1 P.α₀ _ (Or.inl rfl)
        · have hp_in : P.center i + Pi.single P.α₀ (P.rad i : ℤ) ∈ boxFinset d P.m :=
            P.pocket_subset_box i (by
              rw [P.mem_pocket_iff]
              refine ⟨Pi.single P.α₀ (P.rad i : ℤ), ?_, rfl⟩
              rw [mem_boxFinset_iff]; intro β
              have hri := P.rad_bounds i
              by_cases hβ : β = P.α₀
              · subst hβ; simp; omega
              · simp [Pi.single_eq_of_ne hβ])
          exact Set.disjoint_left.mp (P.bump_disjoint_box i') htbump hp_in
      have hcov : c + P.center i + Pi.single P.α₀ (P.rad i : ℤ) ∈
          ⋃ j', (T_tuple j' : Set (Fin d → ℤ)) + C_tilde j' := by
        rw [hunion]; exact Set.mem_univ _
      simp only [Set.mem_iUnion, Set.mem_add] at hcov
      obtain ⟨j', t', ht', c', hc', heq⟩ := hcov
      have hne : ¬(j = j' ∧ c = c') := by
        rintro ⟨rfl, rfl⟩
        exact hx_miss ⟨t', ht', by simp only [vadd_eq_add]; rw [add_comm c t']; exact heq⟩
      have hcov_u : P.center i + Pi.single P.α₀ (P.rad i : ℤ) ∈
          (c' - c) +ᵥ (T_tuple j' : Set (Fin d → ℤ)) := by
        refine ⟨t', ht', ?_⟩
        ext β; have hβ := congrFun heq β; simp at hβ ⊢; linarith
      obtain ⟨hu'_eq, hi'⟩ :=
        P.eq_bump_center_of_dent_cover (P.tileActive j) (P.tileActive j')
          (hpair_disj hc hc' hne) hcov_u
      have hc'_eq : c' = c - P.shift i := by
        ext β; have hβ := congrFun hu'_eq β; simp at hβ ⊢; linarith
      exact ⟨j', hc'_eq ▸ hc', hi'⟩
    have hper : ∀ j : Fin s, IsSubgroupPeriodic (scaleSubgroup P.N L) (C_tilde j) := by
      intro j h hh c hc
      rw [mem_scaleSubgroup_iff] at hh
      obtain ⟨u, huL, rfl⟩ := hh
      rw [← natCast_zsmul]
      obtain ⟨coeffs, rfl⟩ := P.hw_span u huL
      have hL_step : ∀ (l : Fin r) (c : Fin d → ℤ), c ∈ C_tilde j →
          c + (P.N : ℤ) • P.w l ∈ C_tilde j ∧ c - (P.N : ℤ) • P.w l ∈ C_tilde j := by
        intro l c hcj
        let i : Fin P.K := ⟨d + j.1 * r + l.1, by
          have hl := l.2; have hj := j.2; rw [P.K_def]; nlinarith⟩
        have hi : i ∈ P.tileActive j :=
          (P.mem_tileActive_iff j i).mpr (Or.inr ⟨l, rfl⟩)
        have hge : ¬ i.1 < d := by dsimp [i]; omega
        have hr0 : 0 < r := Nat.pos_of_ne_zero (fun h0 ↦ Fin.elim0 (Fin.cast h0 l))
        have hmod : (⟨(i.1 - d) % r, Nat.mod_lt _ hr0⟩ : Fin r) = l := by
          ext; dsimp [i]
          have : d + j.1 * r + l.1 - d = l.1 + j.1 * r := by omega
          rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt l.2]
        have hsh : P.shift i = (P.N : ℤ) • P.w l := by
          rw [P.shift_not_lt hge hr0, hmod]
        have huniq_j : ∀ j' : Fin s, i ∈ P.tileActive j' → j' = j := by
          intro j' hi'
          rw [P.mem_tileActive_iff] at hi'
          rcases hi' with hlt | ⟨l', hl'⟩
          · omega
          · dsimp [i] at hl'
            have hl1 := l.2; have hl2 := l'.2
            have hj_eq : j'.1 = j.1 := by nlinarith
            exact Fin.ext hj_eq
        obtain ⟨j₁, hj₁, hi₁⟩ := hgen_fwd hcj hi
        obtain ⟨j₂, hj₂, hi₂⟩ := hgen_back hcj hi
        rw [huniq_j j₁ hi₁] at hj₁
        rw [huniq_j j₂ hi₂] at hj₂
        exact ⟨hsh ▸ hj₁, hsh ▸ hj₂⟩
      suffices hsum_gen : ∀ (k : Fin (r + 1)) (coeffs : Fin r → ℤ),
          (∀ l : Fin r, k.1 ≤ l.1 → coeffs l = 0) →
          (P.N : ℤ) • (∑ l : Fin r, coeffs l • P.w l) + c ∈ C_tilde j by
        have hres :=
          hsum_gen ⟨r, Nat.lt_succ_self r⟩ coeffs (fun l hl ↦ absurd l.2 (Nat.not_lt.mpr hl))
        rwa [add_comm c _]
      intro k
      induction k using Fin.induction with
      | zero =>
        intro coeffs h0
        have hc0 : (∑ l : Fin r, coeffs l • P.w l) = 0 :=
          Finset.sum_eq_zero fun l _ ↦ by rw [h0 l (Nat.zero_le _), zero_smul]
        rw [hc0, smul_zero, zero_add]; exact hc
      | succ k ih =>
        intro coeffs h0
        let lk : Fin r := ⟨k.1, k.2⟩
        let coeffs' : Fin r → ℤ := Function.update coeffs lk 0
        have hprev : (P.N : ℤ) • (∑ l : Fin r, coeffs' l • P.w l) + c ∈ C_tilde j := by
          refine ih coeffs' fun l hl ↦ ?_
          by_cases hlk : l = lk
          · simp [coeffs', hlk]
          · rw [Fin.val_castSucc] at hl
            have : k.1 + 1 ≤ l.1 := by
              have : l.1 ≠ k.1 := fun h ↦ hlk (Fin.ext h); omega
            simp [coeffs', Function.update_of_ne hlk, h0 l this]
        have hsplit : (P.N : ℤ) • (∑ l : Fin r, coeffs l • P.w l) + c =
            ((P.N : ℤ) • (∑ l : Fin r, coeffs' l • P.w l) + c) +
              coeffs lk • ((P.N : ℤ) • P.w lk) := by
          have hsum_eq : (∑ l : Fin r, coeffs l • P.w l) =
              (∑ l : Fin r, coeffs' l • P.w l) + coeffs lk • P.w lk := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lk),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ lk)]
            simp only [coeffs', Function.update_self, zero_smul, zero_add]
            rw [add_comm]
            congr 1
            refine Finset.sum_congr rfl fun l hl ↦ ?_
            have hne : l ≠ lk := (Finset.mem_erase.mp hl).1
            simp [Function.update_of_ne hne]
          rw [hsum_eq, smul_add, smul_comm (P.N : ℤ) (coeffs lk) (P.w lk)]
          abel
        rw [hsplit]
        generalize coeffs lk = ck
        induction ck using Int.induction_on with
        | zero => simpa using hprev
        | succ n ihn =>
          have h1 : ((P.N : ℤ) • (∑ l : Fin r, coeffs' l • P.w l) + c) +
              ((n : ℤ) + 1) • ((P.N : ℤ) • P.w lk) =
              (((P.N : ℤ) • (∑ l : Fin r, coeffs' l • P.w l) + c) +
                (n : ℤ) • ((P.N : ℤ) • P.w lk)) + (P.N : ℤ) • P.w lk := by
            rw [add_zsmul, one_zsmul]; abel
          rw [h1]; exact (hL_step lk _ ihn).1
        | pred n ihn =>
          have h1 : ((P.N : ℤ) • (∑ l : Fin r, coeffs' l • P.w l) + c) +
              (-(n : ℤ) - 1) • ((P.N : ℤ) • P.w lk) =
              (((P.N : ℤ) • (∑ l : Fin r, coeffs' l • P.w l) + c) +
                (-(n : ℤ)) • ((P.N : ℤ) • P.w lk)) - (P.N : ℤ) • P.w lk := by
            rw [sub_zsmul, one_zsmul]; abel
          rw [h1]; exact (hL_step lk _ ihn).2
    have hrep := fun j ↦ (hprop_b j).replace_of_periodic hfd_T_NL (hper j)
    have hU_tile0 : (fun _ : Fin 1 ↦ U) ∈
        TileZero (fun _ : Fin 1 ↦ (T : Set (Fin d → ℤ))) Set.univ := by
      rw [mem_tileZero_iff, mem_tile_iff]
      refine ⟨⟨fun i ↦ ?_, fun i j hij ↦ absurd (Subsingleton.elim i j) hij, ?_⟩,
        fun i j hij ↦ absurd (Subsingleton.elim i j) hij, ?_⟩
      · fin_cases i
        rw [isDirectSum_add_iff]
        intro t₁ ht₁ u₁ hu₁ t₂ ht₂ u₂ hu₂ heq
        obtain ⟨_, ⟨j₁, rfl⟩, hu₁j⟩ := hu₁
        obtain ⟨_, ⟨j₂, rfl⟩, hu₂j⟩ := hu₂
        by_cases hj12 : j₁ = j₂
        · subst hj12
          exact (isDirectSum_add_iff.mp ((hrep j₁).1.mp (hds j₁)))
            t₁ ht₁ u₁ hu₁j t₂ ht₂ u₂ hu₂j heq
        · exfalso
          have h1 : t₁ + u₁ ∈ (T_tuple j₁ : Set (Fin d → ℤ)) + C_tilde j₁ := by
            rw [(hrep j₁).2]; exact ⟨t₁, ht₁, u₁, hu₁j, rfl⟩
          have h2 : t₂ + u₂ ∈ (T_tuple j₂ : Set (Fin d → ℤ)) + C_tilde j₂ := by
            rw [(hrep j₂).2]; exact ⟨t₂, ht₂, u₂, hu₂j, rfl⟩
          exact Set.disjoint_left.mp (hdisj hj12) h1 (heq ▸ h2)
      · ext x
        simp only [Set.mem_iUnion, Fin.exists_fin_one, Set.mem_add, Set.mem_univ, iff_true]
        have hx : x ∈ ⋃ j, (T_tuple j : Set (Fin d → ℤ)) + C_tilde j := hunion ▸ Set.mem_univ x
        obtain ⟨_, ⟨j, rfl⟩, hxj⟩ := hx
        dsimp only at hxj
        rw [(hrep j).2] at hxj
        obtain ⟨t, ht, c, hc, rfl⟩ := hxj
        exact ⟨t, ht, c, Set.mem_iUnion.mpr ⟨j, hc⟩, rfl⟩
      · simp only [Set.mem_iUnion, Fin.exists_fin_one]; exact h0mem
    rw [htile0_T, Set.mem_singleton_iff] at hU_tile0
    have hU_eq :
        U = (scaleSubgroup P.N (⊤ : AddSubgroup (Fin d → ℤ)) : Set (Fin d → ℤ)) :=
      congrFun hU_tile0 0
    refine ⟨fun j₁ j₂ hij ↦ ?_, hU_eq, hper⟩
    rw [Function.onFun, Set.disjoint_left]
    intro c hc₁ hc₂
    exact Set.disjoint_left.mp (hpair_disj hc₁ hc₂ fun h ↦ hij h.1)
      (P.zero_mem_activeSet _) ⟨0, P.zero_mem_activeSet _, by simp⟩
  · rintro ⟨hdisj, hunion, hper⟩
    have hrep : ∀ j : Fin s,
        (IsDirectSum (T_tuple j : Set (Fin d → ℤ)) (C_tilde j)
            ((T_tuple j : Set (Fin d → ℤ)) + C_tilde j) ↔
          IsDirectSum (T : Set (Fin d → ℤ)) (C_tilde j)
            ((T : Set (Fin d → ℤ)) + C_tilde j)) ∧
        ((T_tuple j : Set (Fin d → ℤ)) + C_tilde j =
          (T : Set (Fin d → ℤ)) + C_tilde j) := fun j ↦
      (hprop_b j).replace_of_periodic hfd_T_NL (hper j)
    have hU_mem : (fun _ : Fin 1 ↦ (⋃ j, C_tilde j)) ∈
        TileZero (fun _ : Fin 1 ↦ (T : Set (Fin d → ℤ))) Set.univ := by
      rw [htile0_T, Set.mem_singleton_iff]
      ext i x; fin_cases i; exact Set.ext_iff.mp hunion x
    rw [mem_tileZero_iff, mem_tile_iff] at hU_mem
    have hdisj_add :
        Pairwise (Disjoint on fun j ↦ (T_tuple j : Set (Fin d → ℤ)) + C_tilde j) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      rintro x hxi hxj
      rw [(hrep i).2] at hxi
      rw [(hrep j).2] at hxj
      obtain ⟨ti, hti, ci, hci, rfl⟩ := hxi
      obtain ⟨tj, htj, cj, hcj, heq⟩ := hxj
      have hui : ci ∈ ⋃ l, C_tilde l := Set.mem_iUnion.mpr ⟨i, hci⟩
      have huj : cj ∈ ⋃ l, C_tilde l := Set.mem_iUnion.mpr ⟨j, hcj⟩
      obtain ⟨_, rfl⟩ := (isDirectSum_iff.mp hfd_T).2.1 ti hti ci (hunion ▸ hui)
        tj htj cj (hunion ▸ huj) heq.symm
      exact Set.disjoint_left.mp (hdisj hij) hci hcj
    refine ⟨⟨fun j ↦ ?_, hdisj_add, ?_⟩, hdisj, ?_⟩
    · refine (hrep j).1.mpr ?_
      rw [isDirectSum_add_iff]
      intro t₁ ht₁ c₁ hc₁ t₂ ht₂ c₂ hc₂ heq
      exact (isDirectSum_add_iff.mp (hU_mem.1.1 0)) t₁ ht₁ c₁ (Set.mem_iUnion.mpr ⟨j, hc₁⟩)
        t₂ ht₂ c₂ (Set.mem_iUnion.mpr ⟨j, hc₂⟩) heq
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hx : x ∈ ⋃ _ : Fin 1, (T : Set (Fin d → ℤ)) + ⋃ j, C_tilde j :=
        hU_mem.1.2.2 ▸ Set.mem_univ x
      simp only [Set.mem_iUnion, Fin.exists_fin_one, Set.mem_add] at hx
      obtain ⟨t, ht, _, ⟨j, hcj⟩, rfl⟩ := hx
      refine ⟨j, ?_⟩
      rw [(hrep j).2]
      exact ⟨t, ht, _, hcj, rfl⟩
    · rw [hunion]; exact (scaleSubgroup P.N _).zero_mem

/-- **Lemma 2.1**: for every $d, s \in \mathbb{N}$ and every subgroup
$L \le \mathbb{Z}^d$, there exists a rigid tile system $(N, T, T_1, \dots, T_s)$ in
$\mathbb{Z}^d$. -/
theorem exists_rigidTileSystem (d s : ℕ) (L : AddSubgroup (Fin d → ℤ)) :
    Nonempty (RigidTileSystem d s L) := by
  rcases d with _ | _ | d'
  · exact ⟨rigidTileSystemZero s L⟩
  · exact ⟨rigidTileSystemOne s L⟩
  · exact ⟨rigidTileSystemSuccSucc d' s L⟩

end Papers.arxiv_2211_07140
