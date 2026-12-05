module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roy Gotlib, Tali Kaufman, "List Agreement
   Expansion from Coboundary Expansion", arXiv:2210.15714, https://arxiv.org/abs/2210.15714.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2210_15714.CycleLowerBound

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spherical Buildings and Query Lower Bounds Without the `2`-Differing Assumption

Formalizes Section 6.2
(`subsec:spherical-buildings-and-list-agreement-testing-without-the-2-differing-assumption`,
`main.tex:1853-1983`) of Gotlib and Kaufman, *List Agreement Expansion from Coboundary Expansion*
(`arXiv:2210.15714`).

## Main definitions

* `sphericalBuilding`: the `d`-dimensional spherical building `𝕊_p^d` of flags of nontrivial proper
  subspaces of `𝔽_p^{d+2}` (`main.tex:1860-1870`).
* `sbVecV`, `sbVecU`, `sbSubV`, `sbSubU`, `sbSubW`: the explicit `1`- and `2`-dimensional subspaces
  `V_i, U_i, W_{i, j}` (`main.tex:1876-1886`).

## Main results

* `sbSubV_le_sbSubW_iff`, `sbSubU_le_sbSubW_iff`: exact containment criteria, specializing to
  Lemmas `lem:w-i-i-is-only-directly-connected-to-v-i-and-u-i` (`main.tex:1898`),
  `lem:w-i-i+1-is-only-directly-connected-to-v-i+1-and-u-i` (`main.tex:1916`), and
  `lem:w-p-1-1-is-only-connected-to-u-p-1-and-v-1` (`main.tex:1946`).
* `sphericalBuilding_chordless_cycle_odd_prime` & `sphericalBuilding_chordless_cycle_two`:
  explicit `1`-non-skipping (chordless) cycles of length `4 * (p - 1)` for every prime `p ≥ 3`
  (realizing the paper's explicit cycle `γ`) and of length `6` for `p = 2` (for all `d ≥ 1`).
* `sphericalBuilding_literal_length_false`: disproof of the literal cycle length `2 * (p - 1)` in
  Lemma `lem:1-non-skipping-cycle-in-spherical-building` (`main.tex:1873`) at `p = 2` (`2 < 3`) and
  at `p = 3, d = 1` (`𝕊_3^1` has girth `≥ 6`, hence no `4`-cycle).
* `cor_lower_bound_on_spherical_buildings`: unconditional Corollary
  `cor:lower-bound-on-spherical-buildings` (`main.tex:1978-1983`) for every prime `p` and `d ≥ 1`.
-/

public section

open Finset

namespace Papers.arxiv_2210_15714

/-! ### The `d`-Dimensional Spherical Building `𝕊_p^d` -/

/-- Helper: every chain of nontrivial proper subspaces of `𝔽_p^{d+2}` has cardinality `≤ d + 1`. -/
private theorem card_subspace_chain_le (p d : ℕ) [Fact p.Prime]
    (σ : Finset (Submodule (ZMod p) (Fin (d + 2) → ZMod p)))
    (hprop : ∀ U ∈ σ, U ≠ ⊥ ∧ U ≠ ⊤)
    (hchain : ∀ U ∈ σ, ∀ W ∈ σ, U ≤ W ∨ W ≤ U) :
    σ.card ≤ d + 1 := by
  classical
  let rk : Submodule (ZMod p) (Fin (d + 2) → ZMod p) → ℕ := fun U => Module.finrank (ZMod p) U
  have hinj : Set.InjOn rk (σ : Set _) := by
    intro U hU W hW heq
    rcases hchain U hU W hW with hle | hle
    · exact Submodule.eq_of_le_of_finrank_eq hle heq
    · exact (Submodule.eq_of_le_of_finrank_eq hle heq.symm).symm
  have hsub : σ.image rk ⊆ Finset.Icc 1 (d + 1) := by
    intro r hr
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hr
    obtain ⟨hbot, htop⟩ := hprop U hU
    have hpos : 1 ≤ rk U := by
      by_contra h0
      have hz : Module.finrank (ZMod p) U = 0 := by dsimp only [rk] at h0; omega
      exact hbot (Submodule.finrank_eq_zero.mp hz)
    have hle_amb : rk U ≤ d + 2 := by
      have h1 := Submodule.finrank_le U
      rwa [Module.finrank_fin_fun] at h1
    have hlt_amb : rk U < d + 2 := by
      by_contra hge
      have heq : Module.finrank (ZMod p) U = Module.finrank (ZMod p) (Fin (d + 2) → ZMod p) := by
        rw [Module.finrank_fin_fun]; dsimp only [rk] at hle_amb hge; omega
      exact htop (Submodule.eq_top_of_finrank_eq heq)
    exact Finset.mem_Icc.mpr ⟨hpos, by omega⟩
  calc σ.card = (σ.image rk).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 (d + 1)).card := Finset.card_le_card hsub
    _ = d + 1 := by simp

/-- Helper: every chain of nontrivial proper subspaces of `𝔽_p^{d+2}` extends to a complete flag
of cardinality `d + 1`. -/
private theorem exists_complete_flag_superset (p d : ℕ) [Fact p.Prime]
    (σ : Finset (Submodule (ZMod p) (Fin (d + 2) → ZMod p)))
    (hprop : ∀ U ∈ σ, U ≠ ⊥ ∧ U ≠ ⊤)
    (hchain : ∀ U ∈ σ, ∀ W ∈ σ, U ≤ W ∨ W ≤ U) :
    ∃ τ : Finset (Submodule (ZMod p) (Fin (d + 2) → ZMod p)),
      (∀ U ∈ τ, U ≠ ⊥ ∧ U ≠ ⊤) ∧
      (∀ U ∈ τ, ∀ W ∈ τ, U ≤ W ∨ W ≤ U) ∧
      τ.card = d + 1 ∧ σ ⊆ τ := by
  classical
  let rk : Submodule (ZMod p) (Fin (d + 2) → ZMod p) → ℕ := fun U => Module.finrank (ZMod p) U
  have hrec : ∀ r : ℕ, ∀ σ : Finset (Submodule (ZMod p) (Fin (d + 2) → ZMod p)),
      (∀ U ∈ σ, U ≠ ⊥ ∧ U ≠ ⊤) →
      (∀ U ∈ σ, ∀ W ∈ σ, U ≤ W ∨ W ≤ U) →
      d + 1 - σ.card = r →
      ∃ τ, (∀ U ∈ τ, U ≠ ⊥ ∧ U ≠ ⊤) ∧ (∀ U ∈ τ, ∀ W ∈ τ, U ≤ W ∨ W ≤ U) ∧
        τ.card = d + 1 ∧ σ ⊆ τ := by
    intro r
    induction r with
    | zero =>
      intro σ hprop hchain hr
      have hle := card_subspace_chain_le p d σ hprop hchain
      exact ⟨σ, hprop, hchain, by omega, Subset.refl _⟩
    | succ r ih =>
      intro σ hprop hchain hr
      have hle := card_subspace_chain_le p d σ hprop hchain
      have hlt : σ.card < d + 1 := by omega
      -- Find a missing dimension `m ∈ [1, d + 1]` not attained by any `U ∈ σ`.
      have hex_m : ∃ m ∈ Finset.Icc 1 (d + 1), m ∉ σ.image rk := by
        by_contra hall
        push Not at hall
        have hsub : Finset.Icc 1 (d + 1) ⊆ σ.image rk := fun m hm => hall m hm
        have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
        simp only [Nat.card_Icc] at hc
        omega
      obtain ⟨m, hmIcc, hm_not⟩ := hex_m
      obtain ⟨hm1, hmd⟩ := Finset.mem_Icc.mp hmIcc
      let Slo := σ.filter (fun U => rk U < m)
      let Shi := σ.filter (fun U => m < rk U)
      -- Pick the largest subspace `L` in `Slo` (or `⊥`) and smallest `H` in `Shi` (or `⊤`).
      have hexL : ∃ L : Submodule (ZMod p) (Fin (d + 2) → ZMod p),
          (L = ⊥ ∨ L ∈ Slo) ∧ rk L < m ∧ ∀ U ∈ Slo, U ≤ L := by
        by_cases hne : Slo.Nonempty
        · obtain ⟨L, hL, hmax⟩ := Finset.exists_max_image Slo rk hne
          refine ⟨L, Or.inr hL, (mem_filter.mp hL).2, fun U hU => ?_⟩
          rcases hchain U (mem_filter.mp hU).1 L (mem_filter.mp hL).1 with h | h
          · exact h
          · have hge := Submodule.finrank_mono h
            have hle' := hmax U hU
            dsimp only [rk] at hle'
            exact (Submodule.eq_of_le_of_finrank_eq h (by omega)).ge
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          refine ⟨⊥, Or.inl rfl, ?_, fun U hU => by simp [hne] at hU⟩
          change Module.finrank (ZMod p) (⊥ : Submodule (ZMod p) (Fin (d + 2) → ZMod p)) < m
          rw [finrank_bot]; omega
      have hexH : ∃ H : Submodule (ZMod p) (Fin (d + 2) → ZMod p),
          (H = ⊤ ∨ H ∈ Shi) ∧ m < rk H ∧ ∀ U ∈ Shi, H ≤ U := by
        by_cases hne : Shi.Nonempty
        · obtain ⟨H, hH, hmin⟩ := Finset.exists_min_image Shi rk hne
          refine ⟨H, Or.inr hH, (mem_filter.mp hH).2, fun U hU => ?_⟩
          rcases hchain H (mem_filter.mp hH).1 U (mem_filter.mp hU).1 with h | h
          · exact h
          · have hge := Submodule.finrank_mono h
            have hle' := hmin U hU
            dsimp only [rk] at hle'
            exact (Submodule.eq_of_le_of_finrank_eq h (by omega)).ge
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          refine ⟨⊤, Or.inl rfl, ?_, fun U hU => by simp [hne] at hU⟩
          change m < Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (Fin (d + 2) → ZMod p))
          rw [finrank_top, Module.finrank_fin_fun]; omega
      obtain ⟨L, hL_cases, hL_dim, hL_max⟩ := hexL
      obtain ⟨H, hH_cases, hH_dim, hH_min⟩ := hexH
      dsimp only [rk] at hL_dim hH_dim
      have hLH : L ≤ H := by
        rcases hL_cases with rfl | hL
        · exact bot_le
        · rcases hH_cases with rfl | hH
          · exact le_top
          · rcases hchain L (mem_filter.mp hL).1 H (mem_filter.mp hH).1 with h | h
            · exact h
            · have := Submodule.finrank_mono h; omega
      have hne_LH : L ≠ H := fun h => by rw [h] at hL_dim; omega
      have hex_x : ∃ x ∈ H, x ∉ L := by
        by_contra hall
        push Not at hall
        exact hne_LH (le_antisymm hLH fun x hx => hall x hx)
      obtain ⟨x, hxH, hxL⟩ := hex_x
      have hx0 : x ≠ 0 := fun h => hxL (h ▸ L.zero_mem)
      let M : Submodule (ZMod p) (Fin (d + 2) → ZMod p) := L ⊔ Submodule.span (ZMod p) {x}
      have hLM : L ≤ M := le_sup_left
      have hMH : M ≤ H := sup_le hLH (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxH))
      have hinf : L ⊓ Submodule.span (ZMod p) {x} = ⊥ := by
        rw [eq_bot_iff]
        intro y hy
        obtain ⟨hyL, hyspan⟩ := Submodule.mem_inf.mp hy
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hyspan
        by_cases hc : c = 0
        · simp [hc]
        · exfalso
          have hxm : x ∈ L := by
            have := L.smul_mem c⁻¹ hyL
            rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
          exact hxL hxm
      have hM_dim : Module.finrank (ZMod p) M = Module.finrank (ZMod p) L + 1 := by
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq L (Submodule.span (ZMod p) {x})
        rw [hinf, finrank_bot, add_zero, finrank_span_singleton hx0] at hadd
        exact hadd
      have hM_prop : M ≠ ⊥ ∧ M ≠ ⊤ := by
        constructor
        · intro hbot; rw [hbot, finrank_bot] at hM_dim; omega
        · intro htop
          rw [htop, finrank_top, Module.finrank_fin_fun] at hM_dim
          have hH_le : Module.finrank (ZMod p) H ≤ d + 2 := by
            have := Submodule.finrank_le H; rwa [Module.finrank_fin_fun] at this
          omega
      have hU_split : ∀ U ∈ σ, U ∈ Slo ∨ U ∈ Shi := by
        intro U hU
        have hne_m : Module.finrank (ZMod p) U ≠ m := fun h =>
          hm_not (mem_image.mpr ⟨U, hU, h⟩)
        rcases lt_or_gt_of_ne hne_m with h | h
        · exact Or.inl (mem_filter.mpr ⟨hU, h⟩)
        · exact Or.inr (mem_filter.mpr ⟨hU, h⟩)
      have hM_not : M ∉ σ := by
        intro hM
        rcases hU_split M hM with hlo | hhi
        · have := Submodule.finrank_mono (hL_max M hlo); omega
        · have := Submodule.finrank_mono (hH_min M hhi); omega
      have hprop' : ∀ U ∈ insert M σ, U ≠ ⊥ ∧ U ≠ ⊤ := by
        intro U hU
        rcases mem_insert.mp hU with rfl | hU'
        · exact hM_prop
        · exact hprop U hU'
      have hchain' : ∀ U ∈ insert M σ, ∀ W ∈ insert M σ, U ≤ W ∨ W ≤ U := by
        intro U hU W hW
        rcases mem_insert.mp hU with rfl | hU' <;> rcases mem_insert.mp hW with rfl | hW'
        · exact Or.inl le_rfl
        · rcases hU_split W hW' with hlo | hhi
          · exact Or.inr ((hL_max W hlo).trans hLM)
          · exact Or.inl (hMH.trans (hH_min W hhi))
        · rcases hU_split U hU' with hlo | hhi
          · exact Or.inl ((hL_max U hlo).trans hLM)
          · exact Or.inr (hMH.trans (hH_min U hhi))
        · exact hchain U hU' W hW'
      obtain ⟨τ, hτp, hτc, hτcard, hsub⟩ :=
        ih (insert M σ) hprop' hchain' (by rw [card_insert_of_notMem hM_not]; omega)
      exact ⟨τ, hτp, hτc, hτcard, (subset_insert M σ).trans hsub⟩
  exact hrec (d + 1 - σ.card) σ hprop hchain rfl

/-- Definition (Spherical Building, Section 6.2 `main.tex:1860-1870`):
for a prime `p` and dimension `d`, the `d`-dimensional spherical building `𝕊_p^d` is the pure
simplicial complex whose vertices are nontrivial proper subspaces of `𝔽_p^{d+2}` and whose faces
are nonempty chains (flags) of nontrivial proper subspaces. -/
noncomputable def sphericalBuilding (p d : ℕ) [Fact p.Prime] :
    PureComplex (Submodule (ZMod p) (Fin (d + 2) → ZMod p)) d where
  toComplex :=
    { faces := {σ | σ.Nonempty ∧ (∀ U ∈ σ, U ≠ ⊥ ∧ U ≠ ⊤) ∧
        (∀ U ∈ σ, ∀ W ∈ σ, U ≤ W ∨ W ≤ U)}
      isRelLowerSet_faces := fun σ hσ =>
        ⟨hσ.1, fun τ hτσ hne =>
          ⟨hne, fun U hU => hσ.2.1 U (hτσ hU),
            fun U hU W hW => hσ.2.2 U (hτσ hU) W (hτσ hW)⟩⟩ }
  finite_faces := by
    have : Finite (Submodule (ZMod p) (Fin (d + 2) → ZMod p)) :=
      Finite.of_injective SetLike.coe SetLike.coe_injective
    exact Set.toFinite _
  card_le σ hσ := card_subspace_chain_le p d σ hσ.2.1 hσ.2.2
  exists_top_superset σ hσ := by
    obtain ⟨τ, hτp, hτc, hτcard, hsub⟩ :=
      exists_complete_flag_superset p d σ hσ.2.1 hσ.2.2
    exact ⟨τ, ⟨Finset.card_pos.mp (by omega), hτp, hτc⟩, hτcard, hsub⟩
  exists_top := by
    let e0 : Fin (d + 2) → ZMod p := Pi.single ⟨0, by omega⟩ 1
    have he0 : e0 ≠ 0 := by
      intro h
      have h0 := congrFun h ⟨0, by omega⟩
      simp [e0] at h0
    let L0 : Submodule (ZMod p) (Fin (d + 2) → ZMod p) := Submodule.span (ZMod p) {e0}
    have hL0_dim : Module.finrank (ZMod p) L0 = 1 := finrank_span_singleton he0
    have hL0_prop : L0 ≠ ⊥ ∧ L0 ≠ ⊤ := by
      constructor
      · intro h; rw [h, finrank_bot] at hL0_dim; omega
      · intro h; rw [h, finrank_top, Module.finrank_fin_fun] at hL0_dim; omega
    obtain ⟨τ, hτp, hτc, hτcard, _⟩ := exists_complete_flag_superset p d {L0}
      (fun U hU => by rwa [mem_singleton.mp hU])
      (fun U hU W hW => by rw [mem_singleton.mp hU, mem_singleton.mp hW]; exact Or.inl le_rfl)
    exact ⟨τ, ⟨Finset.card_pos.mp (by omega), hτp, hτc⟩, hτcard⟩

/-- Edge membership characterization for `sphericalBuilding p d`. -/
theorem mem_sphericalBuilding_edges_iff (p d : ℕ) [Fact p.Prime]
    [DecidableEq (Submodule (ZMod p) (Fin (d + 2) → ZMod p))]
    {U W : Submodule (ZMod p) (Fin (d + 2) → ZMod p)} :
    ({U, W} : Finset _) ∈ (sphericalBuilding p d).facesOfDim 1 ↔
      U ≠ W ∧ (U ≠ ⊥ ∧ U ≠ ⊤) ∧ (W ≠ ⊥ ∧ W ≠ ⊤) ∧ (U ≤ W ∨ W ≤ U) := by
  rw [(sphericalBuilding p d).mem_facesOfDim 1]
  change (({U, W} : Finset _).Nonempty ∧
      (∀ X ∈ ({U, W} : Finset _), X ≠ ⊥ ∧ X ≠ ⊤) ∧
      (∀ X ∈ ({U, W} : Finset _), ∀ Y ∈ ({U, W} : Finset _), X ≤ Y ∨ Y ≤ X)) ∧
      ({U, W} : Finset _).card = 2 ↔ _
  constructor
  · rintro ⟨⟨_, hprop, hch⟩, h2⟩
    have hne : U ≠ W := by
      intro h; subst h; rw [Finset.pair_eq_singleton, card_singleton] at h2; omega
    exact ⟨hne, hprop U (by simp), hprop W (by simp), hch U (by simp) W (by simp)⟩
  · rintro ⟨hne, hU, hW, hcmp⟩
    refine ⟨⟨insert_nonempty U {W}, ?_, ?_⟩, Finset.card_pair hne⟩
    · intro X hX
      rcases mem_insert.mp hX with rfl | hX'
      · exact hU
      · rwa [mem_singleton.mp hX']
    · intro X hX Y hY
      rcases mem_insert.mp hX with rfl | hX' <;> rcases mem_insert.mp hY with rfl | hY'
      · exact Or.inl le_rfl
      · rw [mem_singleton.mp hY']; exact hcmp
      · rw [mem_singleton.mp hX']; exact hcmp.symm
      · rw [mem_singleton.mp hX', mem_singleton.mp hY']; exact Or.inl le_rfl

/-! ### Explicit Subspaces `V_i`, `U_i`, `W_{i, j}` and Containment Lemmas -/

/-- The vector `v_i = (1, i, 0, ..., 0) ∈ 𝔽_p^{d+2}` (`main.tex:1880`). -/
def sbVecV {p d : ℕ} (i : ZMod p) : Fin (d + 2) → ZMod p :=
  fun r => if r.val = 0 then 1 else if r.val = 1 then i else 0

/-- The vector `u_i = (1, 0, i, 0, ..., 0) ∈ 𝔽_p^{d+2}` (`main.tex:1880`). -/
def sbVecU {p d : ℕ} (i : ZMod p) : Fin (d + 2) → ZMod p :=
  fun r => if r.val = 0 then 1 else if r.val = 2 then i else 0

/-- The `1`-dimensional subspace `V_i = span {v_i}` (`main.tex:1884`). -/
def sbSubV {p d : ℕ} (i : ZMod p) : Submodule (ZMod p) (Fin (d + 2) → ZMod p) :=
  Submodule.span (ZMod p) {sbVecV i}

/-- The `1`-dimensional subspace `U_i = span {u_i}` (`main.tex:1884`). -/
def sbSubU {p d : ℕ} (i : ZMod p) : Submodule (ZMod p) (Fin (d + 2) → ZMod p) :=
  Submodule.span (ZMod p) {sbVecU i}

/-- The `2`-dimensional subspace `W_{i, j} = span {u_i, v_j}` (`main.tex:1884`). -/
def sbSubW {p d : ℕ} (i j : ZMod p) : Submodule (ZMod p) (Fin (d + 2) → ZMod p) :=
  Submodule.span (ZMod p) {sbVecU i, sbVecV j}

private theorem mem_span_pair_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (x y z : M) :
    z ∈ Submodule.span R ({x, y} : Set M) ↔ ∃ α β : R, α • x + β • y = z := by
  rw [Submodule.mem_span_pair]

theorem sbSubV_nontrivial_proper {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d) (i : ZMod p) :
    sbSubV (d := d) i ≠ ⊥ ∧ sbSubV (d := d) i ≠ ⊤ := by
  constructor
  · intro hbot
    have hmem : sbVecV (d := d) i ∈ (⊥ : Submodule (ZMod p) (Fin (d + 2) → ZMod p)) :=
      hbot ▸ Submodule.subset_span (Set.mem_singleton _)
    have h0 := congrFun ((Submodule.mem_bot (ZMod p)).mp hmem) ⟨0, by omega⟩
    simp [sbVecV] at h0
  · intro htop
    let e2 : Fin (d + 2) → ZMod p := Pi.single ⟨2, by omega⟩ 1
    have hmem : e2 ∈ sbSubV (d := d) i := by rw [htop]; trivial
    obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hmem
    have h0 := congrFun hα ⟨0, by omega⟩
    have h2 := congrFun hα ⟨2, by omega⟩
    simp [e2, sbVecV] at h0 h2

theorem sbSubU_nontrivial_proper {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d) (i : ZMod p) :
    sbSubU (d := d) i ≠ ⊥ ∧ sbSubU (d := d) i ≠ ⊤ := by
  constructor
  · intro hbot
    have hmem : sbVecU (d := d) i ∈ (⊥ : Submodule (ZMod p) (Fin (d + 2) → ZMod p)) :=
      hbot ▸ Submodule.subset_span (Set.mem_singleton _)
    have h0 := congrFun ((Submodule.mem_bot (ZMod p)).mp hmem) ⟨0, by omega⟩
    simp [sbVecU] at h0
  · intro htop
    let e1 : Fin (d + 2) → ZMod p := Pi.single ⟨1, by omega⟩ 1
    have hmem : e1 ∈ sbSubU (d := d) i := by rw [htop]; trivial
    obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hmem
    have h0 := congrFun hα ⟨0, by omega⟩
    have h1 := congrFun hα ⟨1, by omega⟩
    simp [e1, sbVecU] at h0 h1

theorem sbSubW_nontrivial_proper {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d) {i j : ZMod p}
    (hi : i ≠ 0) (hj : j ≠ 0) :
    sbSubW (d := d) i j ≠ ⊥ ∧ sbSubW (d := d) i j ≠ ⊤ := by
  constructor
  · intro hbot
    have hmem : sbVecU (d := d) i ∈ (⊥ : Submodule (ZMod p) (Fin (d + 2) → ZMod p)) :=
      hbot ▸ Submodule.subset_span (by simp)
    have h0 := congrFun ((Submodule.mem_bot (ZMod p)).mp hmem) ⟨0, by omega⟩
    simp [sbVecU] at h0
  · intro htop
    let e0 : Fin (d + 2) → ZMod p := Pi.single ⟨0, by omega⟩ 1
    have hmem : e0 ∈ sbSubW (d := d) i j := by rw [htop]; trivial
    obtain ⟨α, β, hαβ⟩ := (mem_span_pair_iff _ _ _).mp hmem
    have h0 := congrFun hαβ ⟨0, by omega⟩
    have h1 := congrFun hαβ ⟨1, by omega⟩
    have h2 := congrFun hαβ ⟨2, by omega⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0, sbVecU, sbVecV, Pi.single_apply,
      Fin.mk.injEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
      show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
      show (1 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 1 by decide] at h0 h1 h2
    have hβ0 : β = 0 := (mul_eq_zero.mp h1).resolve_right hj
    have hα0 : α = 0 := (mul_eq_zero.mp h2).resolve_right hi
    rw [hα0, hβ0, zero_add] at h0
    exact zero_ne_one h0

/-- Exact containment criterion: for `i ≠ 0`, `V_b ≤ W_{i, j} ↔ b = j`. -/
theorem sbSubV_le_sbSubW_iff {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d) {i j b : ZMod p}
    (hi : i ≠ 0) :
    sbSubV (d := d) b ≤ sbSubW (d := d) i j ↔ b = j := by
  constructor
  · intro hle
    have hmem : sbVecV (d := d) b ∈ sbSubW (d := d) i j :=
      hle (Submodule.subset_span (Set.mem_singleton _))
    obtain ⟨α, β, hαβ⟩ := (mem_span_pair_iff _ _ _).mp hmem
    have h0 := congrFun hαβ ⟨0, by omega⟩
    have h1 := congrFun hαβ ⟨1, by omega⟩
    have h2 := congrFun hαβ ⟨2, by omega⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sbVecU, sbVecV, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add,
      show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
      show (1 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 1 by decide] at h0 h1 h2
    have hα0 : α = 0 := (mul_eq_zero.mp h2).resolve_right hi
    rw [hα0, zero_add] at h0
    rw [h0, one_mul] at h1
    exact h1.symm
  · rintro rfl
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span (by simp)))

/-- Exact containment criterion: for `j ≠ 0`, `U_a ≤ W_{i, j} ↔ a = i`. -/
theorem sbSubU_le_sbSubW_iff {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d) {i j a : ZMod p}
    (hj : j ≠ 0) :
    sbSubU (d := d) a ≤ sbSubW (d := d) i j ↔ a = i := by
  constructor
  · intro hle
    have hmem : sbVecU (d := d) a ∈ sbSubW (d := d) i j :=
      hle (Submodule.subset_span (Set.mem_singleton _))
    obtain ⟨α, β, hαβ⟩ := (mem_span_pair_iff _ _ _).mp hmem
    have h0 := congrFun hαβ ⟨0, by omega⟩
    have h1 := congrFun hαβ ⟨1, by omega⟩
    have h2 := congrFun hαβ ⟨2, by omega⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sbVecU, sbVecV, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add,
      show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
      show (1 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 1 by decide] at h0 h1 h2
    have hβ0 : β = 0 := (mul_eq_zero.mp h1).resolve_right hj
    rw [hβ0, add_zero] at h0
    rw [h0, one_mul] at h2
    exact h2.symm
  · rintro rfl
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span (by simp)))

theorem sbSubV_le_sbSubV_iff {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d) {a b : ZMod p} :
    sbSubV (d := d) a ≤ sbSubV (d := d) b ↔ a = b := by
  constructor
  · intro hle
    obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp
      (hle (Submodule.subset_span (Set.mem_singleton _)))
    have h0 := congrFun hα ⟨0, by omega⟩
    have h1 := congrFun hα ⟨1, by omega⟩
    simp only [Pi.smul_apply, smul_eq_mul, sbVecV, ↓reduceIte, mul_one,
      show (1 : ℕ) ≠ 0 by decide] at h0 h1
    rw [h0, one_mul] at h1
    exact h1.symm
  · rintro rfl; exact le_rfl

theorem sbSubU_le_sbSubU_iff {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d) {a b : ZMod p} :
    sbSubU (d := d) a ≤ sbSubU (d := d) b ↔ a = b := by
  constructor
  · intro hle
    obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp
      (hle (Submodule.subset_span (Set.mem_singleton _)))
    have h0 := congrFun hα ⟨0, by omega⟩
    have h2 := congrFun hα ⟨2, by omega⟩
    simp only [Pi.smul_apply, smul_eq_mul, sbVecU, ↓reduceIte, mul_one,
      show (2 : ℕ) ≠ 0 by decide] at h0 h2
    rw [h0, one_mul] at h2
    exact h2.symm
  · rintro rfl; exact le_rfl

theorem not_sbSubV_le_sbSubU {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d) {a b : ZMod p} (ha : a ≠ 0) :
    ¬ sbSubV (d := d) a ≤ sbSubU (d := d) b := by
  intro hle
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp
    (hle (Submodule.subset_span (Set.mem_singleton _)))
  have h1 := congrFun hα ⟨1, by omega⟩
  simp [sbVecU, sbVecV] at h1
  exact ha h1.symm

theorem not_sbSubU_le_sbSubV {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d) {a b : ZMod p} (ha : a ≠ 0) :
    ¬ sbSubU (d := d) a ≤ sbSubV (d := d) b := by
  intro hle
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp
    (hle (Submodule.subset_span (Set.mem_singleton _)))
  have h2 := congrFun hα ⟨2, by omega⟩
  simp [sbVecU, sbVecV] at h2
  exact ha h2.symm

theorem sbSubW_le_sbSubW_iff {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d) {i₁ j₁ i₂ j₂ : ZMod p}
    (hi₂ : i₂ ≠ 0) (hj₂ : j₂ ≠ 0) :
    sbSubW (d := d) i₁ j₁ ≤ sbSubW (d := d) i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  constructor
  · intro hle
    have hu : sbSubU (d := d) i₁ ≤ sbSubW (d := d) i₂ j₂ :=
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.subset_span (by simp)))).trans hle
    have hv : sbSubV (d := d) j₁ ≤ sbSubW (d := d) i₂ j₂ :=
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.subset_span (by simp)))).trans hle
    exact ⟨(sbSubU_le_sbSubW_iff hd hj₂).mp hu, (sbSubV_le_sbSubW_iff hd hi₂).mp hv⟩
  · rintro ⟨rfl, rfl⟩; exact le_rfl

theorem not_sbSubW_le_sbSubV {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d) {i j b : ZMod p} (hi : i ≠ 0) :
    ¬ sbSubW (d := d) i j ≤ sbSubV (d := d) b := fun hle =>
  not_sbSubU_le_sbSubV hd hi ((Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    (Submodule.subset_span (by simp)))).trans hle)

theorem not_sbSubW_le_sbSubU {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d) {i j a : ZMod p} (hj : j ≠ 0) :
    ¬ sbSubW (d := d) i j ≤ sbSubU (d := d) a := fun hle =>
  not_sbSubV_le_sbSubU hd hj ((Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    (Submodule.subset_span (by simp)))).trans hle)

/-- Lemma `lem:w-i-i-is-only-directly-connected-to-v-i-and-u-i` (`main.tex:1898-1915`):
for every nonzero `i : ZMod p` and `j ≠ i`, `V_j ≰ W_{i, i}` and `U_j ≰ W_{i, i}`. -/
theorem lem_w_ii {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d) {i j : ZMod p} (hi : i ≠ 0) (hij : i ≠ j) :
    ¬ sbSubV (d := d) j ≤ sbSubW (d := d) i i ∧ ¬ sbSubU (d := d) j ≤ sbSubW (d := d) i i :=
  ⟨mt (sbSubV_le_sbSubW_iff hd hi).mp hij.symm, mt (sbSubU_le_sbSubW_iff hd hi).mp hij.symm⟩

/-- Lemma `lem:w-i-i+1-is-only-directly-connected-to-v-i+1-and-u-i` (`main.tex:1916-1945`):
for `i ≠ 0`, `i + 1 ≠ 0`, and `j ≠ i`, `V_{j+1} ≰ W_{i, i+1}` and `U_j ≰ W_{i, i+1}`. -/
theorem lem_w_i_succ {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d) {i j : ZMod p}
    (hi : i ≠ 0) (hi1 : i + 1 ≠ 0) (hij : i ≠ j) :
    ¬ sbSubV (d := d) (j + 1) ≤ sbSubW (d := d) i (i + 1) ∧
    ¬ sbSubU (d := d) j ≤ sbSubW (d := d) i (i + 1) :=
  ⟨mt (sbSubV_le_sbSubW_iff hd hi).mp (fun h => hij (add_right_cancel h).symm),
    mt (sbSubU_le_sbSubW_iff hd hi1).mp hij.symm⟩

/-- Lemma `lem:w-p-1-1-is-only-connected-to-u-p-1-and-v-1` (`main.tex:1946-1973`):
for prime `p`, `i ≠ 1`, and `j ≠ -1` (i.e., `j ≠ p - 1` in `ZMod p`), `V_i ≰ W_{p-1, 1}` and
`U_j ≰ W_{p-1, 1}`. -/
theorem lem_w_pred_one {p d : ℕ} [Fact p.Prime] (hd : 1 ≤ d) {i j : ZMod p}
    (hi : i ≠ 1) (hj : j ≠ -1) :
    ¬ sbSubV (d := d) i ≤ sbSubW (d := d) (-1) 1 ∧
    ¬ sbSubU (d := d) j ≤ sbSubW (d := d) (-1) 1 := by
  have hm1 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  exact ⟨mt (sbSubV_le_sbSubW_iff hd hm1).mp hi, mt (sbSubU_le_sbSubW_iff hd one_ne_zero).mp hj⟩

/-! ### Chordless Cycles in `𝕊_p^d` and Corollary `cor:lower-bound-on-spherical-buildings` -/

/-- Helper: casting `q + 1` (`0 ≤ q < p - 1`) into `ZMod p` is nonzero and injective. -/
private theorem zmod_succ_ne_zero {p q : ℕ} [Fact p.Prime] (hq : q < p - 1) :
    ((q + 1 : ℕ) : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ q + 1 := (ZMod.natCast_eq_zero_iff (q + 1) p).mp h
  have hle := Nat.le_of_dvd (by omega) hdvd
  omega

private theorem zmod_succ_inj {p q₁ q₂ : ℕ} [Fact p.Prime] (h1 : q₁ < p - 1) (h2 : q₂ < p - 1)
    (heq : ((q₁ + 1 : ℕ) : ZMod p) = ((q₂ + 1 : ℕ) : ZMod p)) : q₁ = q₂ := by
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
  omega

/-- Repaired Lemma `lem:1-non-skipping-cycle-in-spherical-building` (`main.tex:1872-1977`) for
every odd prime `p ≥ 3` and every `d ≥ 1`: the explicit cycle
`γ = (V_1, W_{1,1}, U_1, W_{1,2}, V_2, ..., U_{p-1}, W_{p-1,1})` is a `1`-non-skipping
(chordless) simple cycle of length `4 * (p - 1)` in `sphericalBuilding p d`. -/
theorem sphericalBuilding_chordless_cycle_odd_prime (p d : ℕ) [Fact p.Prime]
    [DecidableEq (Submodule (ZMod p) (Fin (d + 2) → ZMod p))]
    (hp3 : 3 ≤ p) (hd : 1 ≤ d) :
    ∃ γ : SimpleCycle (sphericalBuilding p d), γ.len = 4 * (p - 1) ∧ γ.IsNonSkipping 1 := by
  let N := 4 * (p - 1)
  have hN : 3 ≤ N := by omega
  let nextQ : ℕ → ℕ := fun q => (q + 1) % (p - 1)
  have hnextQ_lt : ∀ q, nextQ q < p - 1 := fun q => Nat.mod_lt _ (by omega)
  have hnextQ_ne : ∀ q, q < p - 1 → nextQ q ≠ q := by
    intro q hq heq
    by_cases hlt : q + 1 < p - 1
    · rw [show nextQ q = q + 1 from Nat.mod_eq_of_lt hlt] at heq; omega
    · have hqeq : q + 1 = p - 1 := by omega
      have : nextQ q = 0 := by simp [nextQ, hqeq]
      rw [this] at heq; omega
  let vert : Fin N → Submodule (ZMod p) (Fin (d + 2) → ZMod p) := fun m =>
    let q := m.val / 4
    let r := m.val % 4
    if r = 0 then sbSubV (d := d) ((q + 1 : ℕ) : ZMod p)
    else if r = 1 then sbSubW (d := d) ((q + 1 : ℕ) : ZMod p) ((q + 1 : ℕ) : ZMod p)
    else if r = 2 then sbSubU (d := d) ((q + 1 : ℕ) : ZMod p)
    else sbSubW (d := d) ((q + 1 : ℕ) : ZMod p) ((nextQ q + 1 : ℕ) : ZMod p)
  have hq_lt : ∀ m : Fin N, m.val / 4 < p - 1 := fun m => by omega
  have hvert_prop : ∀ m : Fin N, vert m ≠ ⊥ ∧ vert m ≠ ⊤ := by
    intro m
    have hq := hq_lt m
    have hqnz := zmod_succ_ne_zero (p := p) hq
    have hnqnz := zmod_succ_ne_zero (p := p) (hnextQ_lt (m.val / 4))
    dsimp only [vert]
    split_ifs
    · exact sbSubV_nontrivial_proper hd _
    · exact sbSubW_nontrivial_proper hd hqnz hqnz
    · exact sbSubU_nontrivial_proper hd _
    · exact sbSubW_nontrivial_proper hd hqnz hnqnz
  -- Complete comparability classification: `vert a ≤ vert b` iff `a = b` or `{a, b}` is a cycle
  -- edge!
  have hle_iff : ∀ a b : Fin N, vert a ≤ vert b →
      a = b ∨ b = cycNext (by omega) a ∨ a = cycNext (by omega) b := by
    intro a b hle
    have hqa := hq_lt a
    have hqb := hq_lt b
    have hqanz := zmod_succ_ne_zero (p := p) hqa
    have hqbnz := zmod_succ_ne_zero (p := p) hqb
    have hnqanz := zmod_succ_ne_zero (p := p) (hnextQ_lt (a.val / 4))
    have hnqbnz := zmod_succ_ne_zero (p := p) (hnextQ_lt (b.val / 4))
    have hra : a.val % 4 = 0 ∨ a.val % 4 = 1 ∨ a.val % 4 = 2 ∨ a.val % 4 = 3 := by omega
    have hrb : b.val % 4 = 0 ∨ b.val % 4 = 1 ∨ b.val % 4 = 2 ∨ b.val % 4 = 3 := by omega
    have hda : a.val = 4 * (a.val / 4) + a.val % 4 := (Nat.div_add_mod a.val 4).symm
    have hdb : b.val = 4 * (b.val / 4) + b.val % 4 := (Nat.div_add_mod b.val 4).symm
    have hfin_next : ∀ x y : Fin N, (x.val + 1) % N = y.val → y = cycNext (by omega) x := by
      intro x y h; ext; exact h.symm
    unfold vert at hle
    rcases hra with ha | ha | ha | ha <;> rcases hrb with hb | hb | hb | hb <;>
      simp only [ha, hb, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 2 by decide] at hle
    · -- (0, 0): V ≤ V
      have hqeq := zmod_succ_inj hqa hqb ((sbSubV_le_sbSubV_iff hd).mp hle)
      left; ext; omega
    · -- (0, 1): V_{qa+1} ≤ W_{qb+1, qb+1} => qa = qb, b = next a
      have hqeq := zmod_succ_inj hqa hqb ((sbSubV_le_sbSubW_iff hd hqbnz).mp hle)
      right; left; apply hfin_next; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · -- (0, 2): V ≤ U impossible
      exact absurd hle (not_sbSubV_le_sbSubU hd hqanz)
    · -- (0, 3): V_{qa+1} ≤ W_{qb+1, next(qb)+1} => qa = next(qb), a = next b
      have hqeq := zmod_succ_inj hqa (hnextQ_lt (b.val / 4))
        ((sbSubV_le_sbSubW_iff hd hqbnz).mp hle)
      right; right; apply hfin_next
      by_cases hlast : b.val / 4 + 1 < p - 1
      · have hnq : nextQ (b.val / 4) = b.val / 4 + 1 := Nat.mod_eq_of_lt hlast
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · have hqend : b.val / 4 + 1 = p - 1 := by omega
        have hnq : nextQ (b.val / 4) = 0 := by simp [nextQ, hqend]
        have hbN : b.val + 1 = N := by omega
        rw [hbN, Nat.mod_self]; omega
    · -- (1, 0): W ≤ V impossible
      exact absurd hle (not_sbSubW_le_sbSubV hd hqanz)
    · -- (1, 1): W ≤ W
      have hqeq := zmod_succ_inj hqa hqb ((sbSubW_le_sbSubW_iff hd hqbnz hqbnz).mp hle).1
      left; ext; omega
    · -- (1, 2): W ≤ U impossible
      exact absurd hle (not_sbSubW_le_sbSubU hd hqanz)
    · -- (1, 3): W_{qa+1, qa+1} ≤ W_{qb+1, next(qb)+1} impossible
      have ⟨h1, h2⟩ := (sbSubW_le_sbSubW_iff hd hqbnz hnqbnz).mp hle
      have hq1 := zmod_succ_inj hqa hqb h1
      have hq2 := zmod_succ_inj hqa (hnextQ_lt (b.val / 4)) h2
      exact absurd (hq2.symm.trans hq1) (hnextQ_ne (b.val / 4) hqb)
    · -- (2, 0): U ≤ V impossible
      exact absurd hle (not_sbSubU_le_sbSubV hd hqanz)
    · -- (2, 1): U_{qa+1} ≤ W_{qb+1, qb+1} => qa = qb, a = next b
      have hqeq := zmod_succ_inj hqa hqb ((sbSubU_le_sbSubW_iff hd hqbnz).mp hle)
      right; right; apply hfin_next; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · -- (2, 2): U ≤ U
      have hqeq := zmod_succ_inj hqa hqb ((sbSubU_le_sbSubU_iff hd).mp hle)
      left; ext; omega
    · -- (2, 3): U_{qa+1} ≤ W_{qb+1, next(qb)+1} => qa = qb, b = next a
      have hqeq := zmod_succ_inj hqa hqb ((sbSubU_le_sbSubW_iff hd hnqbnz).mp hle)
      right; left; apply hfin_next; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · -- (3, 0): W ≤ V impossible
      exact absurd hle (not_sbSubW_le_sbSubV hd hqanz)
    · -- (3, 1): W_{qa+1, next(qa)+1} ≤ W_{qb+1, qb+1} impossible
      have ⟨h1, h2⟩ := (sbSubW_le_sbSubW_iff hd hqbnz hqbnz).mp hle
      have hq1 := zmod_succ_inj hqa hqb h1
      have hq2 := zmod_succ_inj (hnextQ_lt (a.val / 4)) hqb h2
      exact absurd (hq2.trans hq1.symm) (hnextQ_ne (a.val / 4) hqa)
    · -- (3, 2): W ≤ U impossible
      exact absurd hle (not_sbSubW_le_sbSubU hd hnqanz)
    · -- (3, 3): W ≤ W
      have hqeq := zmod_succ_inj hqa hqb ((sbSubW_le_sbSubW_iff hd hqbnz hnqbnz).mp hle).1
      left; ext; omega
  have hinj : Function.Injective vert := by
    intro a b heq
    have h1 := hle_iff a b heq.le
    have h2 := hle_iff b a heq.symm.le
    rcases h1 with rfl | hnext | hprev
    · rfl
    · exfalso
      -- `vert a = vert (next a)` is impossible because `a % 4 ≠ (next a) % 4` so one is 1-dim
      -- and the other is 2-dim!
      have hqa := hq_lt a
      have hqanz := zmod_succ_ne_zero (p := p) hqa
      have hnqanz := zmod_succ_ne_zero (p := p) (hnextQ_lt (a.val / 4))
      have hra : a.val % 4 = 0 ∨ a.val % 4 = 1 ∨ a.val % 4 = 2 ∨ a.val % 4 = 3 := by omega
      have hbn : b.val = (a.val + 1) % N := by rw [hnext]; rfl
      have hqb := hq_lt b
      have hqbnz := zmod_succ_ne_zero (p := p) hqb
      have hda : a.val = 4 * (a.val / 4) + a.val % 4 := (Nat.div_add_mod a.val 4).symm
      have hlt_a : a.val + 1 < N ∨ a.val + 1 = N := by omega
      rcases hra with ha | ha | ha | ha
      · have hb1 : b.val % 4 = 1 := by
          have : a.val + 1 < N := by omega
          rw [hbn, Nat.mod_eq_of_lt this]; omega
        have hle_ba : vert b ≤ vert a := heq.symm.le
        unfold vert at hle_ba
        simp only [ha, hb1, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide] at hle_ba
        exact not_sbSubW_le_sbSubV hd hqbnz hle_ba
      · have hb2 : b.val % 4 = 2 := by
          have : a.val + 1 < N := by omega
          rw [hbn, Nat.mod_eq_of_lt this]; omega
        have hle_ab : vert a ≤ vert b := heq.le
        unfold vert at hle_ab
        simp only [ha, hb2, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
          show (2 : ℕ) ≠ 1 by decide] at hle_ab
        exact not_sbSubW_le_sbSubU hd hqanz hle_ab
      · have hb3 : b.val % 4 = 3 := by
          have : a.val + 1 < N := by omega
          rw [hbn, Nat.mod_eq_of_lt this]; omega
        have hle_ba : vert b ≤ vert a := heq.symm.le
        unfold vert at hle_ba
        simp only [ha, hb3, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
          show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
          show (3 : ℕ) ≠ 2 by decide] at hle_ba
        exact not_sbSubW_le_sbSubU hd (zmod_succ_ne_zero (p := p) (hnextQ_lt (b.val / 4))) hle_ba
      · have hb0 : b.val % 4 = 0 := by
          rcases hlt_a with h | h
          · rw [hbn, Nat.mod_eq_of_lt h]; omega
          · rw [hbn, h, Nat.mod_self]
        have hle_ab : vert a ≤ vert b := heq.le
        unfold vert at hle_ab
        simp only [ha, hb0, ↓reduceIte, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
          show (3 : ℕ) ≠ 2 by decide] at hle_ab
        exact not_sbSubW_le_sbSubV hd hqanz hle_ab
    · exfalso
      have hqb := hq_lt b
      have hqbnz := zmod_succ_ne_zero (p := p) hqb
      have hnqbnz := zmod_succ_ne_zero (p := p) (hnextQ_lt (b.val / 4))
      have hrb : b.val % 4 = 0 ∨ b.val % 4 = 1 ∨ b.val % 4 = 2 ∨ b.val % 4 = 3 := by omega
      have han : a.val = (b.val + 1) % N := by rw [hprev]; rfl
      have hqa := hq_lt a
      have hqanz := zmod_succ_ne_zero (p := p) hqa
      have hdb : b.val = 4 * (b.val / 4) + b.val % 4 := (Nat.div_add_mod b.val 4).symm
      have hlt_b : b.val + 1 < N ∨ b.val + 1 = N := by omega
      rcases hrb with hb | hb | hb | hb
      · have ha1 : a.val % 4 = 1 := by
          have : b.val + 1 < N := by omega
          rw [han, Nat.mod_eq_of_lt this]; omega
        have hle_ab : vert a ≤ vert b := heq.le
        unfold vert at hle_ab
        simp only [hb, ha1, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide] at hle_ab
        exact not_sbSubW_le_sbSubV hd hqanz hle_ab
      · have ha2 : a.val % 4 = 2 := by
          have : b.val + 1 < N := by omega
          rw [han, Nat.mod_eq_of_lt this]; omega
        have hle_ba : vert b ≤ vert a := heq.symm.le
        unfold vert at hle_ba
        simp only [hb, ha2, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
          show (2 : ℕ) ≠ 1 by decide] at hle_ba
        exact not_sbSubW_le_sbSubU hd hqbnz hle_ba
      · have ha3 : a.val % 4 = 3 := by
          have : b.val + 1 < N := by omega
          rw [han, Nat.mod_eq_of_lt this]; omega
        have hle_ab : vert a ≤ vert b := heq.le
        unfold vert at hle_ab
        simp only [hb, ha3, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
          show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
          show (3 : ℕ) ≠ 2 by decide] at hle_ab
        exact not_sbSubW_le_sbSubU hd (zmod_succ_ne_zero (p := p) (hnextQ_lt (a.val / 4))) hle_ab
      · have ha0 : a.val % 4 = 0 := by
          rcases hlt_b with h | h
          · rw [han, Nat.mod_eq_of_lt h]; omega
          · rw [han, h, Nat.mod_self]
        have hle_ba : vert b ≤ vert a := heq.symm.le
        unfold vert at hle_ba
        simp only [hb, ha0, ↓reduceIte, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
          show (3 : ℕ) ≠ 2 by decide] at hle_ba
        exact not_sbSubW_le_sbSubV hd hqbnz hle_ba
  have hedge : ∀ i : Fin N,
      ({vert i, vert (cycNext (by omega) i)} : Finset _) ∈
        (sphericalBuilding p d).facesOfDim 1 := by
    intro i
    rw [mem_sphericalBuilding_edges_iff]
    refine ⟨fun h => cycNext_ne_self (by omega : 2 ≤ N) i (hinj h).symm,
      hvert_prop i, hvert_prop _, ?_⟩
    have hq := hq_lt i
    have hqnz := zmod_succ_ne_zero (p := p) hq
    have hnqnz := zmod_succ_ne_zero (p := p) (hnextQ_lt (i.val / 4))
    have hri : i.val % 4 = 0 ∨ i.val % 4 = 1 ∨ i.val % 4 = 2 ∨ i.val % 4 = 3 := by omega
    have hdi : i.val = 4 * (i.val / 4) + i.val % 4 := (Nat.div_add_mod i.val 4).symm
    let j := cycNext (by omega : 0 < N) i
    change vert i ≤ vert j ∨ vert j ≤ vert i
    rcases hri with hi | hi | hi | hi
    · have hjv : j.val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hjr : j.val % 4 = 1 := by omega
      have hjq : j.val / 4 = i.val / 4 := by omega
      left; unfold vert
      simp only [hi, hjr, hjq, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
      exact (sbSubV_le_sbSubW_iff hd hqnz).mpr rfl
    · have hjv : j.val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hjr : j.val % 4 = 2 := by omega
      have hjq : j.val / 4 = i.val / 4 := by omega
      right; unfold vert
      simp only [hi, hjr, hjq, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
        show (2 : ℕ) ≠ 1 by decide]
      exact (sbSubU_le_sbSubW_iff hd hqnz).mpr rfl
    · have hjv : j.val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hjr : j.val % 4 = 3 := by omega
      have hjq : j.val / 4 = i.val / 4 := by omega
      left; unfold vert
      simp only [hi, hjr, hjq, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide]
      exact (sbSubU_le_sbSubW_iff hd hnqnz).mpr rfl
    · have hjq : j.val / 4 = nextQ (i.val / 4) ∧ j.val % 4 = 0 := by
        by_cases hlast : i.val / 4 + 1 < p - 1
        · have hjv : j.val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hnq : nextQ (i.val / 4) = i.val / 4 + 1 := Nat.mod_eq_of_lt hlast
          omega
        · have hiend : i.val + 1 = N := by omega
          have hjv : j.val = 0 := by simp [j, cycNext_val, hiend]
          have hnq : nextQ (i.val / 4) = 0 := by simp [nextQ, show i.val / 4 + 1 = p - 1 by omega]
          omega
      right; unfold vert
      simp only [hi, hjq.1, hjq.2, ↓reduceIte, show (3 : ℕ) ≠ 0 by decide,
        show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide]
      exact (sbSubV_le_sbSubW_iff hd hqnz).mpr rfl
  let γ : SimpleCycle (sphericalBuilding p d) :=
    { len := N
      hlen := hN
      vertex := vert
      injective := hinj
      edge_mem := hedge }
  refine ⟨γ, rfl, (γ.isNonSkipping_one_iff_chordless).mpr fun a b he => ?_⟩
  obtain ⟨hne, _, _, hcmp⟩ := (mem_sphericalBuilding_edges_iff p d).mp he
  have hab : a ≠ b := fun h => hne (congrArg vert h)
  rcases hcmp with hle | hle
  · rcases hle_iff a b hle with rfl | h | h
    · exact absurd rfl hab
    · rw [h]; exact cycDist_next hN a
    · rw [h, cycDist_comm]; exact cycDist_next hN b
  · rcases hle_iff b a hle with rfl | h | h
    · exact absurd rfl hab
    · rw [h, cycDist_comm]; exact cycDist_next hN b
    · rw [h]; exact cycDist_next hN a

/-- For `p = 2` and every `d ≥ 1`, the spherical building `𝕊_2^d` contains an explicit
`1`-non-skipping (chordless) `6`-cycle of alternating lines and planes of `𝔽_2^3 ⊆ 𝔽_2^{d+2}`:
`⟨e₀⟩ < ⟨e₀, e₁⟩ > ⟨e₁⟩ < ⟨e₁, e₂⟩ > ⟨e₂⟩ < ⟨e₂, e₀⟩ > ⟨e₀⟩`. -/
theorem sphericalBuilding_chordless_cycle_two (d : ℕ)
    [DecidableEq (Submodule (ZMod 2) (Fin (d + 2) → ZMod 2))] (hd : 1 ≤ d) :
    ∃ γ : SimpleCycle (sphericalBuilding 2 d), γ.len = 6 ∧ γ.IsNonSkipping 1 := by
  let e : Fin 3 → (Fin (d + 2) → ZMod 2) := fun t => Pi.single ⟨t.val, by omega⟩ 1
  have he_apply : ∀ (t s : Fin 3), e t ⟨s.val, by omega⟩ = if t = s then 1 else 0 := by
    intro t s
    simp only [e, Pi.single_apply]
    by_cases h : t = s
    · subst h; simp
    · have hne : (⟨s.val, by omega⟩ : Fin (d + 2)) ≠ ⟨t.val, by omega⟩ := by
        intro heq; apply h; ext; exact (congrArg Fin.val heq).symm
      simp [h, hne]
  let L : Fin 3 → Submodule (ZMod 2) (Fin (d + 2) → ZMod 2) := fun t =>
    Submodule.span (ZMod 2) {e t}
  let P : Fin 3 → Submodule (ZMod 2) (Fin (d + 2) → ZMod 2) := fun t =>
    Submodule.span (ZMod 2) {e t, e ⟨(t.val + 1) % 3, Nat.mod_lt _ (by decide)⟩}
  have hL_not_P : ∀ t s : Fin 3, L t ≤ P s ↔
      t = s ∨ t = ⟨(s.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ := by
    intro t s
    constructor
    · intro hle
      obtain ⟨α, β, hαβ⟩ := (mem_span_pair_iff _ _ _).mp
        (hle (Submodule.subset_span (Set.mem_singleton _)))
      by_contra hnot
      push Not at hnot
      have ht := congrFun hαβ ⟨t.val, by omega⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he_apply] at ht
      have h1 : s ≠ t := hnot.1.symm
      have h2 : (⟨(s.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) ≠ t := hnot.2.symm
      simp [h1, h2] at ht
    · rintro (rfl | rfl) <;>
        exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span (by simp)))
  have hL_le_L : ∀ t s : Fin 3, L t ≤ L s ↔ t = s := by
    intro t s
    constructor
    · intro hle
      obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp
        (hle (Submodule.subset_span (Set.mem_singleton _)))
      by_contra hne
      have ht := congrFun hα ⟨t.val, by omega⟩
      simp [he_apply, Ne.symm hne] at ht
    · rintro rfl; exact le_rfl
  have hP_not_L : ∀ s t : Fin 3, ¬ P s ≤ L t := by
    intro s t hle
    have h1 : L s ≤ L t := (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (Submodule.subset_span (by simp)))).trans hle
    have h2 : L ⟨(s.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ ≤ L t :=
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.subset_span (by simp)))).trans hle
    have heq1 := (hL_le_L s t).mp h1
    have heq2 := (hL_le_L _ t).mp h2
    have heq := heq1.trans heq2.symm
    fin_cases s <;> simp at heq
  have hP_le_P : ∀ s₁ s₂ : Fin 3, P s₁ ≤ P s₂ ↔ s₁ = s₂ := by
    intro s₁ s₂
    constructor
    · intro hle
      have h1 := (hL_not_P s₁ s₂).mp ((Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.subset_span (by simp)))).trans hle)
      have h2 := (hL_not_P ⟨(s₁.val + 1) % 3, Nat.mod_lt _ (by decide)⟩ s₂).mp
        ((Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          (Submodule.subset_span (by simp)))).trans hle)
      fin_cases s₁ <;> fin_cases s₂ <;> simp_all
    · rintro rfl; exact le_rfl
  have hL_prop : ∀ t : Fin 3, L t ≠ ⊥ ∧ L t ≠ ⊤ := by
    intro t
    constructor
    · intro hbot
      have hmem : e t ∈ (⊥ : Submodule (ZMod 2) (Fin (d + 2) → ZMod 2)) :=
        hbot ▸ Submodule.subset_span (Set.mem_singleton _)
      have h0 := congrFun ((Submodule.mem_bot (ZMod 2)).mp hmem) ⟨t.val, by omega⟩
      simp [he_apply] at h0
    · intro htop
      let s : Fin 3 := ⟨(t.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
      have hst : s ≠ t := by fin_cases t <;> decide
      have hmem : e s ∈ L t := by rw [htop]; trivial
      obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hmem
      have hs := congrFun hα ⟨s.val, by omega⟩
      simp [he_apply, hst.symm] at hs
  have hP_prop : ∀ s : Fin 3, P s ≠ ⊥ ∧ P s ≠ ⊤ := by
    intro s
    constructor
    · intro hbot
      have hmem : e s ∈ (⊥ : Submodule (ZMod 2) (Fin (d + 2) → ZMod 2)) :=
        hbot ▸ Submodule.subset_span (by simp)
      have h0 := congrFun ((Submodule.mem_bot (ZMod 2)).mp hmem) ⟨s.val, by omega⟩
      simp [he_apply] at h0
    · intro htop
      let t : Fin 3 := ⟨(s.val + 2) % 3, Nat.mod_lt _ (by decide)⟩
      have htnot : ¬ (t = s ∨ t = ⟨(s.val + 1) % 3, Nat.mod_lt _ (by decide)⟩) := by
        fin_cases s <;> decide
      have hle : L t ≤ P s := by rw [htop]; exact le_top
      exact htnot ((hL_not_P t s).mp hle)
  -- Abstract away `L` and `P` so Lean never unfolds `Submodule.span` inside `fin_cases`!
  suffices hgen : ∀ (L' P' : Fin 3 → Submodule (ZMod 2) (Fin (d + 2) → ZMod 2)),
      (∀ t s, L' t ≤ P' s ↔ t = s ∨ t = ⟨(s.val + 1) % 3, Nat.mod_lt _ (by decide)⟩) →
      (∀ t s, L' t ≤ L' s ↔ t = s) →
      (∀ s t, ¬ P' s ≤ L' t) →
      (∀ s₁ s₂, P' s₁ ≤ P' s₂ ↔ s₁ = s₂) →
      (∀ t, L' t ≠ ⊥ ∧ L' t ≠ ⊤) →
      (∀ s, P' s ≠ ⊥ ∧ P' s ≠ ⊤) →
      ∃ γ : SimpleCycle (sphericalBuilding 2 d), γ.len = 6 ∧ γ.IsNonSkipping 1 from
    hgen L P hL_not_P hL_le_L hP_not_L hP_le_P hL_prop hP_prop
  intro L' P' hLP hLL hPL hPP hLp hPp
  let vert : Fin 6 → Submodule (ZMod 2) (Fin (d + 2) → ZMod 2) := fun m =>
    if m.val % 2 = 0 then L' ⟨m.val / 2, by omega⟩ else P' ⟨m.val / 2, by omega⟩
  have hle_iff : ∀ a b : Fin 6, vert a ≤ vert b →
      a = b ∨ b = cycNext (by decide) a ∨ a = cycNext (by decide) b := by
    intro a b hle
    have ha2 : a.val % 2 = 0 ∨ a.val % 2 = 1 := by omega
    have hb2 : b.val % 2 = 0 ∨ b.val % 2 = 1 := by omega
    rcases ha2 with ha | ha <;> rcases hb2 with hb | hb <;>
      simp only [vert, ha, hb, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide] at hle
    · have hq := congrArg Fin.val ((hLL _ _).mp hle); dsimp only at hq; left; ext; omega
    · have hq := (hLP _ _).mp hle
      rcases hq with hq | hq
      · have hv := congrArg Fin.val hq; dsimp only at hv
        right; left; ext; simp only [cycNext_val]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      · have hv := congrArg Fin.val hq; dsimp only at hv
        right; right; ext; simp only [cycNext_val]
        by_cases hlast : b.val / 2 = 2
        · have : b.val = 5 := by omega
          rw [this]; simp only [hlast] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega)]
          have : (b.val / 2 + 1) % 3 = b.val / 2 + 1 := Nat.mod_eq_of_lt (by omega)
          omega
    · exact absurd hle (hPL _ _)
    · have hq := congrArg Fin.val ((hPP _ _).mp hle); dsimp only at hq; left; ext; omega
  have hinj : Function.Injective vert := by
    intro a b hab
    have h1 := hle_iff a b hab.le
    rcases h1 with rfl | hnext | hprev
    · rfl
    · exfalso
      have ha2 : a.val % 2 = 0 ∨ a.val % 2 = 1 := by omega
      have hbn : b.val = (a.val + 1) % 6 := congrArg Fin.val hnext
      rcases ha2 with ha | ha
      · have hlt : a.val + 1 < 6 := by omega
        have hb1 : b.val % 2 = 1 := by rw [hbn, Nat.mod_eq_of_lt hlt]; omega
        have hba : vert b ≤ vert a := hab.symm.le
        simp only [vert, ha, hb1, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide] at hba
        exact hPL _ _ hba
      · have hb0 : b.val % 2 = 0 := by
          by_cases h5 : a.val = 5
          · rw [hbn, h5]
          · have hlt : a.val + 1 < 6 := by omega
            rw [hbn, Nat.mod_eq_of_lt hlt]; omega
        have hab' : vert a ≤ vert b := hab.le
        simp only [vert, ha, hb0, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide] at hab'
        exact hPL _ _ hab'
    · exfalso
      have hb2 : b.val % 2 = 0 ∨ b.val % 2 = 1 := by omega
      have han : a.val = (b.val + 1) % 6 := congrArg Fin.val hprev
      rcases hb2 with hb | hb
      · have hlt : b.val + 1 < 6 := by omega
        have ha1 : a.val % 2 = 1 := by rw [han, Nat.mod_eq_of_lt hlt]; omega
        have hab' : vert a ≤ vert b := hab.le
        simp only [vert, ha1, hb, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide] at hab'
        exact hPL _ _ hab'
      · have ha0 : a.val % 2 = 0 := by
          by_cases h5 : b.val = 5
          · rw [han, h5]
          · have hlt : b.val + 1 < 6 := by omega
            rw [han, Nat.mod_eq_of_lt hlt]; omega
        have hba : vert b ≤ vert a := hab.symm.le
        simp only [vert, ha0, hb, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide] at hba
        exact hPL _ _ hba
  have hedge : ∀ i : Fin 6,
      ({vert i, vert (cycNext (by decide) i)} : Finset _) ∈
        (sphericalBuilding 2 d).facesOfDim 1 := by
    intro i
    rw [mem_sphericalBuilding_edges_iff]
    refine ⟨fun h => cycNext_ne_self (by decide) i (hinj h).symm,
      by dsimp only [vert]; split_ifs <;> [exact hLp _; exact hPp _],
      by dsimp only [vert]; split_ifs <;> [exact hLp _; exact hPp _], ?_⟩
    fin_cases i
    · left; exact (hLP 0 0).mpr (by decide)
    · right; exact (hLP 1 0).mpr (by decide)
    · left; exact (hLP 1 1).mpr (by decide)
    · right; exact (hLP 2 1).mpr (by decide)
    · left; exact (hLP 2 2).mpr (by decide)
    · right; exact (hLP 0 2).mpr (by decide)
  let γ : SimpleCycle (sphericalBuilding 2 d) :=
    { len := 6
      hlen := by decide
      vertex := vert
      injective := hinj
      edge_mem := hedge }
  refine ⟨γ, rfl, (γ.isNonSkipping_one_iff_chordless).mpr fun a b he => ?_⟩
  obtain ⟨hne, _, _, hcmp⟩ := (mem_sphericalBuilding_edges_iff 2 d).mp he
  have hab : a ≠ b := fun h => hne (congrArg vert h)
  rcases hcmp with hle | hle
  · rcases hle_iff a b hle with rfl | h | h
    · exact absurd rfl hab
    · rw [h]; exact cycDist_next γ.hlen a
    · rw [h, cycDist_comm]; exact cycDist_next γ.hlen b
  · rcases hle_iff b a hle with rfl | h | h
    · exact absurd rfl hab
    · rw [h, cycDist_comm]; exact cycDist_next γ.hlen b
    · rw [h]; exact cycDist_next γ.hlen a

/-- Counterexample refuting the literal cycle length `2 * (p - 1)` stated in Lemma
`lem:1-non-skipping-cycle-in-spherical-building` (`main.tex:1873`):
1. At `p = 2`, `2 * (2 - 1) = 2 < 3`, so no simple cycle has length `2 * (2 - 1)`.
2. At `p = 3, d = 1`, `2 * (3 - 1) = 4`, yet `sphericalBuilding 3 1` (the point-line incidence
   graph of the projective plane `PG(2, 3)`) has girth `≥ 6` and contains NO simple `4`-cycle! -/
theorem sphericalBuilding_literal_length_false
    [DecidableEq (Submodule (ZMod 2) (Fin 3 → ZMod 2))]
    [DecidableEq (Submodule (ZMod 3) (Fin 3 → ZMod 3))] :
    (¬ ∃ γ : SimpleCycle (sphericalBuilding 2 1), γ.len = 2 * (2 - 1)) ∧
    (¬ ∃ γ : SimpleCycle (sphericalBuilding 3 1), γ.len = 2 * (3 - 1)) := by
  constructor
  · rintro ⟨γ, hlen⟩
    have := γ.hlen; omega
  · rintro ⟨γ, hlen⟩
    have hdim12 : ∀ U : Submodule (ZMod 3) (Fin 3 → ZMod 3),
        U ≠ ⊥ → U ≠ ⊤ → Module.finrank (ZMod 3) U = 1 ∨ Module.finrank (ZMod 3) U = 2 := by
      intro U hbot htop
      have hpos : 1 ≤ Module.finrank (ZMod 3) U := by
        by_contra h0
        exact hbot (Submodule.finrank_eq_zero.mp (by omega))
      have hlt : Module.finrank (ZMod 3) U < 3 := by
        have hle := Submodule.finrank_le U
        rw [Module.finrank_fin_fun] at hle
        by_contra hge
        have heq : Module.finrank (ZMod 3) U = Module.finrank (ZMod 3) (Fin 3 → ZMod 3) := by
          rw [Module.finrank_fin_fun]; omega
        exact htop (Submodule.eq_top_of_finrank_eq heq)
      omega
    have hstep : ∀ i : Fin γ.len,
        (Module.finrank (ZMod 3) (γ.vertex i) = 1 ∧
          Module.finrank (ZMod 3) (γ.vertex (cycNext (by omega) i)) = 2) ∨
        (Module.finrank (ZMod 3) (γ.vertex i) = 2 ∧
          Module.finrank (ZMod 3) (γ.vertex (cycNext (by omega) i)) = 1) := by
      intro i
      obtain ⟨hne, h1, h2, hcmp⟩ := (mem_sphericalBuilding_edges_iff 3 1).mp (γ.edge_mem i)
      rcases hdim12 _ h1.1 h1.2 with d1 | d1 <;> rcases hdim12 _ h2.1 h2.2 with d2 | d2
      · exfalso
        rcases hcmp with h | h
        · exact hne (Submodule.eq_of_le_of_finrank_eq h (d1.trans d2.symm))
        · exact hne (Submodule.eq_of_le_of_finrank_eq h (d2.trans d1.symm)).symm
      · exact Or.inl ⟨d1, d2⟩
      · exact Or.inr ⟨d1, d2⟩
      · exfalso
        rcases hcmp with h | h
        · exact hne (Submodule.eq_of_le_of_finrank_eq h (d1.trans d2.symm))
        · exact hne (Submodule.eq_of_le_of_finrank_eq h (d2.trans d1.symm)).symm
    -- Four vertices `v0, v1, v2, v3` around the 4-cycle:
    let i0 : Fin γ.len := ⟨0, by omega⟩
    let i1 : Fin γ.len := ⟨1, by omega⟩
    let i2 : Fin γ.len := ⟨2, by omega⟩
    let i3 : Fin γ.len := ⟨3, by omega⟩
    have hn0 : cycNext (by omega) i0 = i1 := by ext; simp [cycNext_val, i0, i1, hlen]
    have hn1 : cycNext (by omega) i1 = i2 := by ext; simp [cycNext_val, i1, i2, hlen]
    have hn2 : cycNext (by omega) i2 = i3 := by ext; simp [cycNext_val, i2, i3, hlen]
    have hn3 : cycNext (by omega) i3 = i0 := by ext; simp [cycNext_val, i3, i0, hlen]
    have h4cycle : ∀ (A B C D : Submodule (ZMod 3) (Fin 3 → ZMod 3)),
        A ≠ C → B ≠ D →
        Module.finrank (ZMod 3) A = 1 → Module.finrank (ZMod 3) C = 1 →
        Module.finrank (ZMod 3) B = 2 → Module.finrank (ZMod 3) D = 2 →
        (A ≤ B ∨ B ≤ A) → (C ≤ B ∨ B ≤ C) → (C ≤ D ∨ D ≤ C) → (A ≤ D ∨ D ≤ A) → False := by
      intro A B C D hAC hBD dA dC dB dD hAB hCB hCD hAD
      have hAB' : A ≤ B := hAB.resolve_right fun h => by
        have := Submodule.finrank_mono h; omega
      have hCB' : C ≤ B := hCB.resolve_right fun h => by
        have := Submodule.finrank_mono h; omega
      have hCD' : C ≤ D := hCD.resolve_right fun h => by
        have := Submodule.finrank_mono h; omega
      have hAD' : A ≤ D := hAD.resolve_right fun h => by
        have := Submodule.finrank_mono h; omega
      have hinf : A ⊓ C = ⊥ := by
        by_contra hne
        have hpos : 1 ≤ Module.finrank (ZMod 3) ↥(A ⊓ C) := by
          by_contra h0; exact hne (Submodule.finrank_eq_zero.mp (by omega))
        have hleA : Module.finrank (ZMod 3) ↥(A ⊓ C) ≤ 1 := by
          have := Submodule.finrank_mono (inf_le_left : A ⊓ C ≤ A); omega
        have hAeq : A ⊓ C = A := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
        have hCeq : A ⊓ C = C := Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
        exact hAC (hAeq.symm.trans hCeq)
      have hsup_dim : Module.finrank (ZMod 3) ↥(A ⊔ C) = 2 := by
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq A C
        rw [hinf, finrank_bot, add_zero, dA, dC] at hadd; exact hadd
      have hB_eq : A ⊔ C = B := Submodule.eq_of_le_of_finrank_eq (sup_le hAB' hCB') (by omega)
      have hD_eq : A ⊔ C = D := Submodule.eq_of_le_of_finrank_eq (sup_le hAD' hCD') (by omega)
      exact hBD (hB_eq.symm.trans hD_eq)
    have e0 := (mem_sphericalBuilding_edges_iff 3 1).mp (γ.edge_mem i0)
    have e1 := (mem_sphericalBuilding_edges_iff 3 1).mp (γ.edge_mem i1)
    have e2 := (mem_sphericalBuilding_edges_iff 3 1).mp (γ.edge_mem i2)
    have e3 := (mem_sphericalBuilding_edges_iff 3 1).mp (γ.edge_mem i3)
    rw [hn0] at e0; rw [hn1] at e1; rw [hn2] at e2; rw [hn3] at e3
    have s0 := hstep i0; rw [hn0] at s0
    have s1 := hstep i1; rw [hn1] at s1
    have s2 := hstep i2; rw [hn2] at s2
    have h02 : γ.vertex i0 ≠ γ.vertex i2 := fun h => by
      have := congrArg Fin.val (γ.injective h); simp [i0, i2] at this
    have h13 : γ.vertex i1 ≠ γ.vertex i3 := fun h => by
      have := congrArg Fin.val (γ.injective h); simp [i1, i3] at this
    rcases s0 with ⟨d0, d1⟩ | ⟨d0, d1⟩
    · have d2 : Module.finrank (ZMod 3) (γ.vertex i2) = 1 := by omega
      have d3 : Module.finrank (ZMod 3) (γ.vertex i3) = 2 := by omega
      exact h4cycle (γ.vertex i0) (γ.vertex i1) (γ.vertex i2) (γ.vertex i3)
        h02 h13 d0 d2 d1 d3 e0.2.2.2 e1.2.2.2.symm e2.2.2.2 e3.2.2.2.symm
    · have d2 : Module.finrank (ZMod 3) (γ.vertex i2) = 2 := by omega
      have d3 : Module.finrank (ZMod 3) (γ.vertex i3) = 1 := by omega
      exact h4cycle (γ.vertex i1) (γ.vertex i2) (γ.vertex i3) (γ.vertex i0)
        h13 h02.symm d1 d3 d2 d0 e1.2.2.2 e2.2.2.2.symm e3.2.2.2 e0.2.2.2.symm

/-- **Corollary `cor:lower-bound-on-spherical-buildings`** (Section 6.2, `main.tex:1978-1983`):
for EVERY prime `p` and EVERY dimension `d ≥ 1`, testing `2`-agreement on the `1`-skeleton of the
spherical building `sphericalBuilding p d` requires at least `2 * (p - 1)` queries: for every
`q < 2 * (p - 1)` (in fact every `q < 4 * (p - 1)` for `p ≥ 3`, and every `q < 6` for `p = 2`),
there exists a non-agreeing `2`-assignment `F_bad` such that NO `q`-query adaptive randomized
tester (in either the face-query or single-slice model) has completeness `1` and positive
rejection probability on `F_bad`. -/
theorem cor_lower_bound_on_spherical_buildings {R : Type*} [Fintype R] [Nonempty R]
    (p d : ℕ) [hp : Fact p.Prime]
    [DecidableEq (Submodule (ZMod p) (Fin (d + 2) → ZMod p))]
    (hd : 1 ≤ d) {q : ℕ} (hq : q < 2 * (p - 1)) :
    let K := sphericalBuilding p d
    ∃ F_bad : ListAssignment (Submodule (ZMod p) (Fin (d + 2) → ZMod p)) 2,
      ¬ IsAgreeingListAssignment K 1 2 F_bad ∧
      (¬ ∃ T : RandomizedQueryTester
          (Finset (Submodule (ZMod p) (Fin (d + 2) → ZMod p)))
          (Fin 2 → Submodule (ZMod p) (Fin (d + 2) → ZMod p) → ZMod 2) R q,
        (∀ G : ListAssignment (Submodule (ZMod p) (Fin (d + 2) → ZMod p)) 2,
          IsAgreeingListAssignment K 1 2 G → T.acceptProb (faceOracle G) = 1) ∧
        T.acceptProb (faceOracle F_bad) < 1) ∧
      (¬ ∃ T : RandomizedQueryTester
          (Finset (Submodule (ZMod p) (Fin (d + 2) → ZMod p)) × Fin 2)
          (Submodule (ZMod p) (Fin (d + 2) → ZMod p) → ZMod 2) R q,
        (∀ G : ListAssignment (Submodule (ZMod p) (Fin (d + 2) → ZMod p)) 2,
          IsAgreeingListAssignment K 1 2 G → T.acceptProb (sliceOracle G) = 1) ∧
        T.acceptProb (sliceOracle F_bad) < 1) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  by_cases hp_eq2 : p = 2
  · subst hp_eq2
    obtain ⟨γ, hlen, hch⟩ := sphericalBuilding_chordless_cycle_two d hd
    refine γ.cycle_lower_bound (R := R) le_rfl hch ?_
    rw [hlen]; simp only [Nat.cast_one, div_one]; exact_mod_cast (by omega : q < 6)
  · have hp3 : 3 ≤ p := by omega
    obtain ⟨γ, hlen, hch⟩ := sphericalBuilding_chordless_cycle_odd_prime p d hp3 hd
    refine γ.cycle_lower_bound (R := R) le_rfl hch ?_
    rw [hlen]; simp only [Nat.cast_one, div_one]; exact_mod_cast (by omega : q < 4 * (p - 1))

end Papers.arxiv_2210_15714
