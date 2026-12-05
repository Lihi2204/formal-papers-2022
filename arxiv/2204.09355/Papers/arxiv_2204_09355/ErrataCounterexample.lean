module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Ihringer, "Non-Geometric
   Cospectral Mates of Line Graphs with a Linear Representation", arXiv:2204.09355,
   https://arxiv.org/abs/2204.09355. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09355.ErrataSpectrum
public import Mathlib.LinearAlgebra.Projectivization.Subspace

import TauCeti.LinearAlgebra.RootSystem.ClassicalTypeD

/-!
# Counterexample to Proposition `prop:switching` at `n = 3, q = 2`

Formalization of the complete counterexample to the un-repaired statement and Section 2 proof
step of Proposition `prop:switching` in Ferdinand Ihringer, *"Non-Geometric Cospectral Mates of
Line Graphs with a Linear Representation"* (`arXiv:2204.09355`), proved under standard Lean
axioms:

1. **Hypotheses of `prop:switching` at `n = 3, q = 2`**: over `F = ZMod 2` and `V = Fin 4 →
   ZMod 2`, `K_n3` (`40` lines, incomplete `(1, 4, 1)`-geometry) and the projective line
   `K_line_n3 = ⟨[e₀], [e₁]⟩` satisfy every stated hypothesis (`t = 4 > 2 * (1 - 1)`,
   `|K_line_n3 ∩ K_n3| = 2 ≥ 2`, and `Q₁ = [e₂]`, `Q₂ = [e₀ + e₁ + e₂]` in `K_n3 \ K_line_n3`
   with `⟨Q₁, Q₂⟩ ∩ K_line_n3 = {[e₀ + e₁]} ∉ K_n3`).
2. **Failure of Section 2's proof step (`main.tex`, line 226)**: for every pair of distinct
   parallel affine planes `M₁ ≠ M₂` with direction `K_line_n3.submodule` and every
   `P ∈ K_line_n3 ∩ K_n3`, there exists a line `L ∉ C₁ ∪ C₂` meeting `M₁` in one point and
   missing `M₂` completely, so `(Γ.neighborSet L ∩ C₁).ncard = 1 ≠ 0 = (Γ.neighborSet L ∩
   C₂).ncard` and `Γ.neighborSet L ∩ (C₁ ∪ C₂)` equals neither `C₁` nor `C₂`.
3. **Spectral determination as a line graph (`propSwitching_false_n3`)**: using the `15`-dimensional
   even root-lattice embedding of `cospectral_K_n3_rootLattice_embedding`, `reducible_or_ade`
   and degree-variance parity rule out reducible lattices, `D₁₅`, and `E₆/E₇/E₈`, forcing every
   cospectral mate of `lineGraph (Fin 4 → ZMod 2) (TStarLine K_n3)` to be isomorphic to the line
   graph of a `5`-regular bipartite graph on `16` vertices (an incomplete `(1, 4, 1)`-geometry).

## Main declarations

- `Papers.«arxiv-2204.09355».K_line_n3`, `Papers.«arxiv-2204.09355».finrank_K_line_n3`,
  `Papers.«arxiv-2204.09355».card_K_line_n3_inter_K_n3`,
  `Papers.«arxiv-2204.09355».e01_mem_K_line_n3_inter_span_not_mem_K_n3`,
  `Papers.«arxiv-2204.09355».existsUnique_K_line_n3_inter_span`,
  `Papers.«arxiv-2204.09355».hypotheses_propSwitching_n3`.
- `Papers.«arxiv-2204.09355».section2_wqh_condition_fails_n3`.
- `Papers.«arxiv-2204.09355».propSwitching_false_n3`,
  `Papers.«arxiv-2204.09355».propSwitching_unrepaired_refuted`.

## Source correspondence

Corresponds to `main.tex`, Proposition `prop:switching` (lines
139–149) and its Section 2 proof (lines 207–230).

## Formalization notes

Documents and refutes Proposition `prop:switching` for `n ≥ 3` (`n = 3, q = 2`) without the
ambient dimension restriction `n = 2` (or projective-planarity assumption on `K`).
-/

@[expose] public section

namespace Papers.arxiv_2204_09355

open scoped LinearAlgebra.Projectivization Matrix InnerProductSpace

universe u

/-! ### 1. The Switching Line `K_line_n3` and Verification of `prop:switching` Hypotheses -/

section CounterexampleSwitchingLine

private lemma units_zmod2_eq_one (a : (ZMod 2)ˣ) : (a : ZMod 2) = 1 := by revert a; decide

private lemma mk_zmod2_eq_mk_iff {v w : Fin 4 → ZMod 2} (hv : v ≠ 0) (hw : w ≠ 0) :
    Projectivization.mk (ZMod 2) v hv = Projectivization.mk (ZMod 2) w hw ↔ v = w := by
  rw [Projectivization.mk_eq_mk_iff]
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun h ↦ ⟨1, by simp [h]⟩⟩
  rw [Units.smul_def, units_zmod2_eq_one a, one_smul] at ha
  exact ha.symm

/-- The projective line `K_line_n3 = ⟨[e₀], [e₁]⟩` in `PG(3, 2)`. -/
def K_line_n3 : Projectivization.Subspace (ZMod 2) (Fin 4 → ZMod 2) :=
  (Submodule.span (ZMod 2) {![1, 0, 0, 0], ![0, 1, 0, 0]}).projectivization

private lemma K_line_n3_submodule_eq :
    K_line_n3.submodule = Submodule.span (ZMod 2) {![1, 0, 0, 0], ![0, 1, 0, 0]} := by
  rw [K_line_n3, Submodule.projectivization, OrderIso.apply_symm_apply]

private lemma mem_K_line_n3_submodule_iff (v : Fin 4 → ZMod 2) :
    v ∈ K_line_n3.submodule ↔ v 2 = 0 ∧ v 3 = 0 := by
  rw [K_line_n3_submodule_eq]
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · decide
      · rw [Set.mem_singleton_iff] at hx; subst hx; decide
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  · rintro ⟨hv2, hv3⟩
    have hveq : v = v 0 • ![1, 0, 0, 0] + v 1 • ![0, 1, 0, 0] := by
      ext i; fin_cases i <;> simp [hv2, hv3]
    rw [hveq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

private lemma mem_span_e2_e012_iff (v : Fin 4 → ZMod 2) :
    v ∈ Submodule.span (ZMod 2) {![0, 0, 1, 0], ![1, 1, 1, 0]} ↔ v 0 = v 1 ∧ v 3 = 0 := by
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · decide
      · rw [Set.mem_singleton_iff] at hx; subst hx; decide
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  · rintro ⟨hv01, hv3⟩
    have hveq : v = (v 0 + v 2) • ![0, 0, 1, 0] + v 0 • ![1, 1, 1, 0] := by
      have hadd_self : ∀ a b : ZMod 2, a + b + a = b := by decide
      ext i; fin_cases i
      · simp
      · simp [hv01]
      · simp [hadd_self]
      · simp [hv3]
    rw [hveq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

/-- The projective subspace `K_line_n3` is a projective line (`finrank = 2` on its direction
submodule). -/
theorem finrank_K_line_n3 : Module.finrank (ZMod 2) K_line_n3.submodule = 2 := by
  have hcard : Nat.card K_line_n3.submodule = 4 := by
    let e : K_line_n3.submodule ≃ {v : Fin 4 → ZMod 2 // v 2 = 0 ∧ v 3 = 0} :=
      ⟨fun x ↦ ⟨x.1, (mem_K_line_n3_submodule_iff x.1).mp x.2⟩,
        fun y ↦ ⟨y.1, (mem_K_line_n3_submodule_iff y.1).mpr y.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide
  have hpow := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K_line_n3.submodule)
  rw [hcard, Nat.card_eq_fintype_card, ZMod.card] at hpow
  have hlt : Module.finrank (ZMod 2) K_line_n3.submodule < 3 := by
    by_contra hge
    have h8 : 2 ^ 3 ≤ 2 ^ Module.finrank (ZMod 2) K_line_n3.submodule :=
      Nat.pow_le_pow_right (by decide) (not_lt.mp hge)
    omega
  interval_cases Module.finrank (ZMod 2) K_line_n3.submodule <;> simp_all

/-- `K_line_n3 ∩ K_n3` has cardinality `2` (consisting of `[e₀]` and `[e₁]`). -/
theorem card_K_line_n3_inter_K_n3 :
    Nat.card ↥((K_line_n3 : Set (ℙ (ZMod 2) (Fin 4 → ZMod 2))) ∩ K_n3) = 2 := by
  let S : Finset (Fin 4 → ZMod 2) := {![1, 0, 0, 0], ![0, 1, 0, 0]}
  have hne0 : ∀ v ∈ S, v ≠ 0 := by decide
  have hmem : ∀ v ∈ S,
      (v = ![1, 0, 0, 0] ∨ v = ![0, 1, 0, 0] ∨ v = ![0, 0, 1, 0] ∨
        v = ![1, 1, 1, 0] ∨ v = ![0, 0, 0, 1]) ∧ v 2 = 0 ∧ v 3 = 0 := by decide
  let e : S ≃ ↥((K_line_n3 : Set (ℙ (ZMod 2) (Fin 4 → ZMod 2))) ∩ K_n3) :=
    ⟨fun v ↦
        let hv0 : v.1 ≠ 0 := hne0 v.1 v.2
        ⟨Projectivization.mk (ZMod 2) v.1 hv0,
          (Projectivization.Subspace.mem_submodule_iff _ hv0).mp
            ((mem_K_line_n3_submodule_iff v.1).mpr (hmem v.1 v.2).2),
          (mk_mem_K_n3_iff hv0).mpr (hmem v.1 v.2).1⟩,
      fun Q ↦ ⟨Q.1.rep, by
        have hKl : Q.1.rep 2 = 0 ∧ Q.1.rep 3 = 0 :=
          (mem_K_line_n3_submodule_iff Q.1.rep).mp
            ((Projectivization.Subspace.mem_submodule_iff _ Q.1.rep_ne_zero).mpr
              (by simpa using Q.2.1))
        have hKn : Projectivization.mk (ZMod 2) Q.1.rep Q.1.rep_ne_zero ∈ K_n3 := by
          simpa using Q.2.2
        rw [mk_mem_K_n3_iff] at hKn
        rcases hKn with h | h | h | h | h <;> (rw [h] at hKl ⊢; revert hKl; decide)⟩,
      fun v ↦ Subtype.ext ((mk_zmod2_eq_mk_iff _ _).mp (Projectivization.mk_rep _)),
      fun Q ↦ Subtype.ext (Projectivization.mk_rep Q.1)⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]; decide

/-- The projective point `[e₀ + e₁]` lies in `⟨[e₂], [e₀ + e₁ + e₂]⟩ ∩ K_line_n3` and outside
`K_n3`, witnessing that the intersection `⟨Q₁, Q₂⟩ ∩ K_line_n3` is nonempty. -/
theorem e01_mem_K_line_n3_inter_span_not_mem_K_n3 :
    let Q₁ : ℙ (ZMod 2) (Fin 4 → ZMod 2) :=
      Projectivization.mk (ZMod 2) (![0, 0, 1, 0] : Fin 4 → ZMod 2) (by decide)
    let Q₂ : ℙ (ZMod 2) (Fin 4 → ZMod 2) :=
      Projectivization.mk (ZMod 2) (![1, 1, 1, 0] : Fin 4 → ZMod 2) (by decide)
    let R_pt : ℙ (ZMod 2) (Fin 4 → ZMod 2) :=
      Projectivization.mk (ZMod 2) (![1, 1, 0, 0] : Fin 4 → ZMod 2) (by decide)
    R_pt ∈ K_line_n3 ∧ R_pt ∈ Projectivization.Subspace.span {Q₁, Q₂} ∧ R_pt ∉ K_n3 := by
  intro Q₁ Q₂ R_pt
  refine ⟨?_, ?_, ?_⟩
  · exact (Projectivization.Subspace.mem_submodule_iff _ _).mp
      ((mem_K_line_n3_submodule_iff _).mpr (by decide))
  · have hQ₁_sub : (![0, 0, 1, 0] : Fin 4 → ZMod 2) ∈
        (Projectivization.Subspace.span {Q₁, Q₂}).submodule :=
      (Projectivization.Subspace.mem_submodule_iff _ _).mpr
        (Projectivization.Subspace.subset_span _ (Set.mem_insert _ _))
    have hQ₂_sub : (![1, 1, 1, 0] : Fin 4 → ZMod 2) ∈
        (Projectivization.Subspace.span {Q₁, Q₂}).submodule :=
      (Projectivization.Subspace.mem_submodule_iff _ _).mpr
        (Projectivization.Subspace.subset_span _ (Set.mem_insert_of_mem _ rfl))
    have hsum : (![1, 1, 0, 0] : Fin 4 → ZMod 2) =
        ![0, 0, 1, 0] + ![1, 1, 1, 0] := by decide
    exact (Projectivization.Subspace.mem_submodule_iff _ _).mp
      (hsum ▸ (Projectivization.Subspace.span {Q₁, Q₂}).submodule.add_mem hQ₁_sub hQ₂_sub)
  · rw [mk_mem_K_n3_iff]; decide

/-- `[e₀ + e₁]` is the unique projective point in `⟨[e₂], [e₀ + e₁ + e₂]⟩ ∩ K_line_n3`. -/
theorem existsUnique_K_line_n3_inter_span :
    let Q₁ : ℙ (ZMod 2) (Fin 4 → ZMod 2) :=
      Projectivization.mk (ZMod 2) (![0, 0, 1, 0] : Fin 4 → ZMod 2) (by decide)
    let Q₂ : ℙ (ZMod 2) (Fin 4 → ZMod 2) :=
      Projectivization.mk (ZMod 2) (![1, 1, 1, 0] : Fin 4 → ZMod 2) (by decide)
    ∃! R_pt : ℙ (ZMod 2) (Fin 4 → ZMod 2),
      R_pt ∈ K_line_n3 ∧ R_pt ∈ Projectivization.Subspace.span {Q₁, Q₂} := by
  intro Q₁ Q₂
  refine ⟨Projectivization.mk (ZMod 2) (![1, 1, 0, 0] : Fin 4 → ZMod 2) (by decide),
    ⟨e01_mem_K_line_n3_inter_span_not_mem_K_n3.1,
      e01_mem_K_line_n3_inter_span_not_mem_K_n3.2.1⟩, ?_⟩
  rintro R_pt ⟨hRK, hRspan⟩
  have hsub_le : Projectivization.Subspace.span {Q₁, Q₂} ≤
      (Submodule.span (ZMod 2)
        {(![0, 0, 1, 0] : Fin 4 → ZMod 2), ![1, 1, 1, 0]}).projectivization := by
    rw [Projectivization.Subspace.span_le_subspace_iff]
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · rw [Set.mem_singleton_iff] at hx; subst hx
      exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  have hRrep_mem : R_pt.rep ∈ R_pt.submodule := by
    rw [Projectivization.submodule_eq]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hRspan' : R_pt.rep ∈ Submodule.span (ZMod 2) {![0, 0, 1, 0], ![1, 1, 1, 0]} :=
    (Submodule.mem_projectivization_iff_submodule_le _ R_pt).mp (hsub_le hRspan) hRrep_mem
  have hv1 := (mem_K_line_n3_submodule_iff R_pt.rep).mp
    ((Projectivization.Subspace.mem_submodule_iff _ R_pt.rep_ne_zero).mpr
      (by simpa using hRK))
  have hv2 := (mem_span_e2_e012_iff R_pt.rep).mp hRspan'
  have hrep_eq : R_pt.rep = ![1, 1, 0, 0] := by
    have huniq : ∀ x : Fin 4 → ZMod 2,
        x ≠ 0 → (x 2 = 0 ∧ x 3 = 0) → (x 0 = x 1 ∧ x 3 = 0) → x = ![1, 1, 0, 0] := by
      decide
    exact huniq R_pt.rep R_pt.rep_ne_zero hv1 hv2
  rw [← Projectivization.mk_rep R_pt, mk_zmod2_eq_mk_iff]
  exact hrep_eq

/-- `K_n3` and `K_line_n3` satisfy all hypotheses of Proposition `prop:switching`
(`t = 4 > q * (α - 1)`, `K_line_n3` is a projective line with `|K_line_n3 ∩ K_n3| ≥ 2`, and
`Q₁ = [e₂]`, `Q₂ = [e₀ + e₁ + e₂]` lie in `K_n3 \ K_line_n3` with `⟨Q₁, Q₂⟩ ∩ K_line_n3 =
{[e₀ + e₁]} ∉ K_n3`). -/
theorem hypotheses_propSwitching_n3 :
    4 > 2 * (1 - 1) ∧
    Module.finrank (ZMod 2) K_line_n3.submodule = 2 ∧
    2 ≤ Nat.card ↥((K_line_n3 : Set (ℙ (ZMod 2) (Fin 4 → ZMod 2))) ∩ K_n3) ∧
    ∃ Q₁ Q₂ : ℙ (ZMod 2) (Fin 4 → ZMod 2),
      Q₁ ∈ K_n3 ∧ Q₂ ∈ K_n3 ∧ Q₁ ≠ Q₂ ∧ Q₁ ∉ K_line_n3 ∧ Q₂ ∉ K_line_n3 ∧
      (∃ R_pt : ℙ (ZMod 2) (Fin 4 → ZMod 2),
        R_pt ∈ K_line_n3 ∧ R_pt ∈ Projectivization.Subspace.span {Q₁, Q₂} ∧ R_pt ∉ K_n3) ∧
      ∀ R_pt ∈ K_line_n3, R_pt ∈ Projectivization.Subspace.span {Q₁, Q₂} → R_pt ∉ K_n3 := by
  refine ⟨by decide, finrank_K_line_n3, card_K_line_n3_inter_K_n3.ge,
    Projectivization.mk (ZMod 2) (![0, 0, 1, 0] : Fin 4 → ZMod 2) (by decide),
    Projectivization.mk (ZMod 2) (![1, 1, 1, 0] : Fin 4 → ZMod 2) (by decide),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mk_mem_K_n3_iff]; decide
  · rw [mk_mem_K_n3_iff]; decide
  · intro h
    have heq := (mk_zmod2_eq_mk_iff _ _).mp h
    revert heq; decide
  · intro h
    have hv := (mem_K_line_n3_submodule_iff _).mp
      ((Projectivization.Subspace.mem_submodule_iff _ _).mpr h)
    revert hv; decide
  · intro h
    have hv := (mem_K_line_n3_submodule_iff _).mp
      ((Projectivization.Subspace.mem_submodule_iff _ _).mpr h)
    revert hv; decide
  · exact ⟨_, e01_mem_K_line_n3_inter_span_not_mem_K_n3⟩
  · intro R_pt hRK hRspan hRKn3
    have hsub_le : Projectivization.Subspace.span
        {Projectivization.mk (ZMod 2) (![0, 0, 1, 0] : Fin 4 → ZMod 2) (by decide),
         Projectivization.mk (ZMod 2) (![1, 1, 1, 0] : Fin 4 → ZMod 2) (by decide)} ≤
        (Submodule.span (ZMod 2)
          {(![0, 0, 1, 0] : Fin 4 → ZMod 2), ![1, 1, 1, 0]}).projectivization := by
      rw [Projectivization.Subspace.span_le_subspace_iff]
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · rw [Set.mem_singleton_iff] at hx; subst hx
        exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
    have hRrep_mem : R_pt.rep ∈ R_pt.submodule := by
      rw [Projectivization.submodule_eq]
      exact Submodule.subset_span (Set.mem_singleton _)
    have hRspan' : R_pt.rep ∈ Submodule.span (ZMod 2) {![0, 0, 1, 0], ![1, 1, 1, 0]} :=
      (Submodule.mem_projectivization_iff_submodule_le _ R_pt).mp (hsub_le hRspan) hRrep_mem
    have hv1 := (mem_K_line_n3_submodule_iff R_pt.rep).mp
      ((Projectivization.Subspace.mem_submodule_iff _ R_pt.rep_ne_zero).mpr
        (by simpa using hRK))
    have hv2 := (mem_span_e2_e012_iff R_pt.rep).mp hRspan'
    have hvsum := sum_eq_one_of_mem_K_n3 hRKn3
    have hcontra : ∀ x : Fin 4 → ZMod 2,
        (x 2 = 0 ∧ x 3 = 0) → (x 0 = x 1 ∧ x 3 = 0) →
        x 0 + x 1 + x 2 + x 3 = 1 → False := by decide
    exact hcontra R_pt.rep hv1 hv2 hvsum

end CounterexampleSwitchingLine

/-! ### 2. Disproof of Section 2's Proof Step (`main.tex`, line 226) -/

section DisproofSection2

/-- **Disproof of Section 2's proof step (`main.tex`, line 226) at `n = 3, q = 2`**: for every pair
of distinct parallel affine planes `M₁ ≠ M₂` parallel to `K_line_n3` and every
`P ∈ K_line_n3 ∩ K_n3`, there exists a line `L ∉ C₁ ∪ C₂` having `1` neighbor in `C₁` and `0`
neighbors in `C₂`, so Section 2's WQH exterior-neighborhood condition fails unconditionally. -/
theorem section2_wqh_condition_fails_n3
    {M₁ M₂ : AffineSubspace (ZMod 2) (Fin 4 → ZMod 2)} (hMne : M₁ ≠ M₂)
    (hM₁ : M₁.direction = K_line_n3.submodule) (hM₂ : M₂.direction = K_line_n3.submodule)
    {P : ℙ (ZMod 2) (Fin 4 → ZMod 2)} (hPK : P ∈ K_line_n3) (hPKn3 : P ∈ K_n3) :
    let C₁ : Set (TStarLine K_n3) :=
      {L : TStarLine K_n3 | L.toAffineSubspace ≤ M₁ ∧ L.directionPoint = P}
    let C₂ : Set (TStarLine K_n3) :=
      {L : TStarLine K_n3 | L.toAffineSubspace ≤ M₂ ∧ L.directionPoint = P}
    let Γ := lineGraph (Fin 4 → ZMod 2) (TStarLine K_n3)
    ∃ L : TStarLine K_n3, L ∉ C₁ ∪ C₂ ∧
      (Γ.neighborSet L ∩ C₁).ncard ≠ (Γ.neighborSet L ∩ C₂).ncard ∧
      Γ.neighborSet L ∩ (C₁ ∪ C₂) ≠ C₁ ∧
      Γ.neighborSet L ∩ (C₁ ∪ C₂) ≠ C₂ := by
  intro C₁ C₂ Γ
  have hM₁_ne_bot : M₁ ≠ ⊥ := by
    intro hbot
    have hfr := finrank_K_line_n3
    rw [← hM₁, hbot, AffineSubspace.direction_bot, finrank_bot] at hfr
    exact absurd hfr (by decide)
  obtain ⟨p₁, hp₁⟩ := (AffineSubspace.nonempty_iff_ne_bot M₁).mpr hM₁_ne_bot
  have hp₁_not_M₂ : p₁ ∉ M₂ := fun hp₁₂ ↦
    hMne (AffineSubspace.ext_of_direction_eq (hM₁.trans hM₂.symm) ⟨p₁, hp₁, hp₁₂⟩)
  have hnot_both : ¬ (p₁ + ![0, 0, 1, 0] ∈ M₂ ∧ p₁ + ![0, 0, 0, 1] ∈ M₂) := by
    rintro ⟨ha, hb⟩
    have hdiff : (p₁ + ![0, 0, 1, 0]) - (p₁ + ![0, 0, 0, 1]) ∈ M₂.direction :=
      AffineSubspace.vsub_mem_direction ha hb
    rw [hM₂, mem_K_line_n3_submodule_iff] at hdiff
    have hdiff2 : ((p₁ + ![0, 0, 1, 0] - (p₁ + ![0, 0, 0, 1]) : Fin 4 → ZMod 2) 2) = 0 :=
      hdiff.1
    have hval : ((p₁ + ![0, 0, 1, 0] - (p₁ + ![0, 0, 0, 1]) : Fin 4 → ZMod 2) 2) = 1 := by
      simp only [Pi.sub_apply, Pi.add_apply, Matrix.cons_val]
      have h : ∀ x : ZMod 2, (x + 1) - (x + 0) = 1 := by decide
      exact h (p₁ 2)
    rw [hval] at hdiff2
    exact one_ne_zero hdiff2
  have hpick : ∃ d : Fin 4 → ZMod 2, ∃ hd : d ≠ 0,
      Projectivization.mk (ZMod 2) d hd ∈ K_n3 ∧
      Projectivization.mk (ZMod 2) d hd ∉ K_line_n3 ∧
      p₁ + d ∉ M₁ ∧ p₁ + d ∉ M₂ := by
    by_cases h2 : p₁ + ![0, 0, 1, 0] ∈ M₂
    · have h3 : p₁ + ![0, 0, 0, 1] ∉ M₂ := fun h ↦ hnot_both ⟨h2, h⟩
      refine ⟨![0, 0, 0, 1], by decide, e3_mem_K_n3, ?_, ?_, h3⟩
      · intro h
        have hv := (mem_K_line_n3_submodule_iff _).mp
          ((Projectivization.Subspace.mem_submodule_iff _ _).mpr h)
        revert hv; decide
      · intro h
        have hsub : (p₁ + ![0, 0, 0, 1]) - p₁ ∈ M₁.direction :=
          AffineSubspace.vsub_mem_direction h hp₁
        rw [add_sub_cancel_left, hM₁, mem_K_line_n3_submodule_iff] at hsub
        revert hsub; decide
    · refine ⟨![0, 0, 1, 0], by decide, e2_mem_K_n3, ?_, ?_, h2⟩
      · intro h
        have hv := (mem_K_line_n3_submodule_iff _).mp
          ((Projectivization.Subspace.mem_submodule_iff _ _).mpr h)
        revert hv; decide
      · intro h
        have hsub : (p₁ + ![0, 0, 1, 0]) - p₁ ∈ M₁.direction :=
          AffineSubspace.vsub_mem_direction h hp₁
        rw [add_sub_cancel_left, hM₁, mem_K_line_n3_submodule_iff] at hsub
        revert hsub; decide
  obtain ⟨d, hd, hdK, hd_notK, hpd_not₁, hpd_not₂⟩ := hpick
  let L : TStarLine K_n3 := TStarLine.mkLine p₁ hd hdK
  have hLP : L.directionPoint ≠ P := by
    intro h
    rw [TStarLine.directionPoint_mkLine] at h
    exact hd_notK (h ▸ hPK)
  have hL_not_union : L ∉ C₁ ∪ C₂ := by
    rintro (h1 | h2)
    · exact hLP h1.2
    · exact hLP h2.2
  have hL_pts : ∀ q : Fin 4 → ZMod 2, q ∈ L → q = p₁ ∨ q = p₁ + d := fun q hq ↦ by
    rw [TStarLine.mem_mkLine_iff hd hdK] at hq
    obtain ⟨c, rfl⟩ := hq
    have hc01 : c = 0 ∨ c = 1 := by revert c; decide
    rcases hc01 with rfl | rfl
    · left; simp
    · right; simp
  have hL_not_M₂ : ∀ q : Fin 4 → ZMod 2, q ∈ L → q ∉ M₂ := fun q hq ↦ by
    rcases hL_pts q hq with rfl | rfl <;> assumption
  have hinter_C₂ : Γ.neighborSet L ∩ C₂ = ∅ := by
    ext L'
    simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Γ, lineGraph_adj,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨_, q, hqL, hqL'⟩ hC₂
    exact hL_not_M₂ q hqL (hC₂.1 hqL')
  have hPsub : P.submodule ≤ K_line_n3.submodule := by
    rw [Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem,
      Projectivization.Subspace.mem_submodule_iff _ P.rep_ne_zero, Projectivization.mk_rep]
    exact hPK
  let L₀ : TStarLine K_n3 := TStarLine.mkLineProj p₁ P hPKn3
  have hL₀_C₁ : L₀ ∈ C₁ := by
    refine ⟨?_, TStarLine.directionPoint_mkLineProj p₁ P hPKn3⟩
    rw [TStarLine.toAffineSubspace_le_iff]
    refine ⟨⟨p₁, TStarLine.self_mem_mkLineProj p₁ P hPKn3, hp₁⟩, ?_⟩
    rw [TStarLine.directionPoint_mkLineProj, hM₁]
    exact hPsub
  have hL_ne_L₀ : L ≠ L₀ := fun h ↦ hLP (by rw [h, TStarLine.directionPoint_mkLineProj])
  have hinter_C₁ : Γ.neighborSet L ∩ C₁ = {L₀} := by
    ext L'
    simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Γ, lineGraph_adj,
      Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨_, q, hqL, hqL'⟩, hL'C₁⟩
      have hqp₁ : q = p₁ := by
        rcases hL_pts q hqL with rfl | rfl
        · rfl
        · exact absurd (hL'C₁.1 hqL') hpd_not₁
      rw [hqp₁] at hqL'
      exact (TStarLine.eq_iff_directionPoint_eq_of_mem hqL'
        (TStarLine.self_mem_mkLineProj p₁ P hPKn3)).mpr
        (hL'C₁.2.trans (TStarLine.directionPoint_mkLineProj p₁ P hPKn3).symm)
    · rintro rfl
      exact ⟨⟨hL_ne_L₀, p₁, TStarLine.self_mem_mkLine p₁ hd hdK,
        TStarLine.self_mem_mkLineProj p₁ P hPKn3⟩, hL₀_C₁⟩
  have hncard_ne : (Γ.neighborSet L ∩ C₁).ncard ≠ (Γ.neighborSet L ∩ C₂).ncard := by
    rw [hinter_C₁, hinter_C₂, Set.ncard_singleton, Set.ncard_empty]
    decide
  have hne_C₁ : Γ.neighborSet L ∩ (C₁ ∪ C₂) ≠ C₁ := by
    have hex_v : ∃ v ∈ K_line_n3.submodule, v ∉ P.submodule := by
      by_contra hle
      push Not at hle
      have hsub : K_line_n3.submodule ≤ P.submodule := fun v hv ↦ hle v hv
      have hfr := Submodule.finrank_mono hsub
      rw [finrank_K_line_n3, P.finrank_submodule] at hfr
      omega
    obtain ⟨v, hvK, hvP⟩ := hex_v
    let L₁ : TStarLine K_n3 := TStarLine.mkLineProj (p₁ + v) P hPKn3
    have hpv_M₁ : p₁ + v ∈ M₁ := by
      rw [← hM₁] at hvK
      simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hvK hp₁
    have hL₁_C₁ : L₁ ∈ C₁ := by
      refine ⟨?_, TStarLine.directionPoint_mkLineProj _ P hPKn3⟩
      rw [TStarLine.toAffineSubspace_le_iff]
      refine ⟨⟨p₁ + v, TStarLine.self_mem_mkLineProj _ P hPKn3, hpv_M₁⟩, ?_⟩
      rw [TStarLine.directionPoint_mkLineProj, hM₁]
      exact hPsub
    have hL₁_ne_L₀ : L₁ ≠ L₀ := by
      intro h
      have hpv_L₀ : p₁ + v ∈ L₀ := h ▸ TStarLine.self_mem_mkLineProj (p₁ + v) P hPKn3
      rw [TStarLine.mem_mkLineProj_iff, add_sub_cancel_left] at hpv_L₀
      exact hvP hpv_L₀
    intro heq
    have hL₁_inter : L₁ ∈ Γ.neighborSet L ∩ (C₁ ∪ C₂) := heq.symm ▸ hL₁_C₁
    have hL₁_C₁' : L₁ ∈ Γ.neighborSet L ∩ C₁ := ⟨hL₁_inter.1, hL₁_C₁⟩
    rw [hinter_C₁, Set.mem_singleton_iff] at hL₁_C₁'
    exact hL₁_ne_L₀ hL₁_C₁'
  have hne_C₂ : Γ.neighborSet L ∩ (C₁ ∪ C₂) ≠ C₂ := by
    intro heq
    have hL₀_inter : L₀ ∈ Γ.neighborSet L ∩ (C₁ ∪ C₂) := by
      have hL₀_mem : L₀ ∈ Γ.neighborSet L ∩ C₁ := hinter_C₁.symm ▸ Set.mem_singleton L₀
      exact ⟨hL₀_mem.1, Or.inl hL₀_mem.2⟩
    rw [heq] at hL₀_inter
    exact hp₁_not_M₂ (hL₀_inter.1 (TStarLine.self_mem_mkLineProj p₁ P hPKn3))
  exact ⟨L, hL_not_union, hncard_ne, hne_C₁, hne_C₂⟩

end DisproofSection2

/-! ### 3. Refutation of Un-Repaired `prop:switching` via ADE Root Lattices -/

section DisproofPropSwitching

private lemma typeD_not_exists_embedding {W E : Type} [Fintype W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Γ' : SimpleGraph W} [DecidableRel Γ'.Adj]
    (hcardW : Fintype.card W = 40) (hregΓ' : Γ'.IsRegularOfDegree 8) (hconn : Γ'.Connected)
    {x : W → E} (hx2 : ∀ u : W, ‖x u‖ ^ 2 = 2)
    (hx_adj : ∀ u v : W, u ≠ v → ⟪x u, x v⟫_ℝ = if Γ'.Adj u v then 1 else 0)
    (hd15 : Module.finrank ℝ E = 15)
    (φ : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (hφ : ∀ z : E, z ∈ Submodule.span ℤ (Set.range x) ↔
      (∀ i : Fin (Module.finrank ℝ E), ∃ m : ℤ, (φ z) i = m) ∧
        ∃ k : ℤ, ∑ i : Fin (Module.finrank ℝ E), (φ z) i = 2 * k) :
    False := by
  classical
  let d := Module.finrank ℝ E
  have hm_ex : ∀ w : W, ∃ m : Fin d → ℤ, ∀ i : Fin d, (φ (x w)) i = m i := fun w ↦ by
    have hz := (hφ (x w)).mp (Submodule.subset_span ⟨w, rfl⟩)
    choose m hm using hz.1
    exact ⟨m, hm⟩
  choose m hm using hm_ex
  have hm_dot : ∀ u v : W,
      m u ⬝ᵥ m v = if u = v then 2 else if Γ'.Adj u v then 1 else 0 := fun u v ↦ by
    have hR : ((m u ⬝ᵥ m v : ℤ) : ℝ) = ⟪φ (x u), φ (x v)⟫_ℝ := by
      rw [PiLp.inner_apply, dotProduct, Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, hm u i, hm v i, Int.cast_mul]
      ring
    rw [φ.inner_map_map] at hR
    by_cases huv : u = v
    · subst huv
      rw [real_inner_self_eq_norm_sq, hx2 u] at hR
      simp only [↓reduceIte]
      exact_mod_cast hR
    · rw [hx_adj u v huv] at hR
      simp only [huv, ↓reduceIte]
      split_ifs at hR ⊢ <;> exact_mod_cast hR
  have hsupp_ex : ∀ w : W, ∃ a b : Fin d, ∃ s₁ s₂ : ℤ,
      a ≠ b ∧ (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧
        m w = Pi.single a s₁ + Pi.single b s₂ := fun w ↦ by
    have hsq : m w ⬝ᵥ m w = 2 := by simpa using hm_dot w w
    obtain ⟨a, b, hab, hshape⟩ :=
      TauCeti.DynkinType.TypeDRoot.exists_eq_single_sub_or_add_or_neg_add ⟨m w, hsq⟩
    rcases hshape with h | h | h
    · refine ⟨a, b, 1, -1, hab, Or.inl rfl, Or.inr rfl, ?_⟩
      change m w = Pi.single a 1 - Pi.single b 1 at h
      rw [h]; ext i; simp [Pi.single_apply]; split_ifs <;> ring
    · exact ⟨a, b, 1, 1, hab, Or.inl rfl, Or.inl rfl, h⟩
    · refine ⟨a, b, -1, -1, hab, Or.inr rfl, Or.inr rfl, ?_⟩
      change m w = -(Pi.single a 1 + Pi.single b 1) at h
      rw [h]; ext i; simp [Pi.single_apply]; split_ifs <;> ring
  choose a b s₁ s₂ hab hs₁ hs₂ hm_eq using hsupp_ex
  have hm_coord : ∀ (w : W) (k : Fin d),
      (k = a w → m w k = s₁ w) ∧ (k = b w → m w k = s₂ w) ∧
        (k ≠ a w → k ≠ b w → m w k = 0) := fun w k ↦ by
    have hk := congrFun (hm_eq w) k
    simp only [Pi.add_apply] at hk
    refine ⟨fun hka ↦ ?_, fun hkb ↦ ?_, fun hka hkb ↦ ?_⟩
    · have hkb : a w ≠ b w := hab w
      rw [hk, hka, Pi.single_eq_same, Pi.single_eq_of_ne hkb, add_zero]
    · have hka : b w ≠ a w := (hab w).symm
      rw [hk, hkb, Pi.single_eq_same, Pi.single_eq_of_ne hka, zero_add]
    · rw [hk, Pi.single_eq_of_ne hka, Pi.single_eq_of_ne hkb, add_zero]
  have hm_cases : ∀ (w : W) (k : Fin d), m w k = 1 ∨ m w k = -1 ∨ m w k = 0 := fun w k ↦ by
    by_cases hka : k = a w
    · rw [(hm_coord w k).1 hka]
      rcases hs₁ w with h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h)]
    · by_cases hkb : k = b w
      · rw [(hm_coord w k).2.1 hkb]
        rcases hs₂ w with h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h)]
      · exact Or.inr (Or.inr ((hm_coord w k).2.2 hka hkb))
  have hno_same_pair : ∀ {u v : W}, u ≠ v → s(a u, b u) ≠ s(a v, b v) := by
    intro u v huv hpair
    have hdot_uv : m u ⬝ᵥ m v = 0 ∨ m u ⬝ᵥ m v = 1 := by
      rw [hm_dot u v, ite_eq_right huv]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    have hcases : (a u = a v ∧ b u = b v) ∨ (a u = b v ∧ b u = a v) := Sym2.eq_iff.mp hpair
    have hsum2 : ∀ {c₁ c₂ : Fin d} {p₁ p₂ q₁ q₂ : ℤ}, c₁ ≠ c₂ →
        (p₁ = 1 ∨ p₁ = -1) → (p₂ = 1 ∨ p₂ = -1) → (q₁ = 1 ∨ q₁ = -1) → (q₂ = 1 ∨ q₂ = -1) →
        ((Pi.single c₁ p₁ + Pi.single c₂ p₂ : Fin d → ℤ) ⬝ᵥ
          (Pi.single c₁ q₁ + Pi.single c₂ q₂) = 0 ∨
         (Pi.single c₁ p₁ + Pi.single c₂ p₂ : Fin d → ℤ) ⬝ᵥ
          (Pi.single c₁ q₁ + Pi.single c₂ q₂) = 1) →
        (p₁ = q₁ ∧ p₂ = -q₂) ∨ (p₁ = -q₁ ∧ p₂ = q₂) := by
      intro c₁ c₂ p₁ p₂ q₁ q₂ hc hp₁ hp₂ hq₁ hq₂ hdot
      have heval : (Pi.single c₁ p₁ + Pi.single c₂ p₂ : Fin d → ℤ) ⬝ᵥ
          (Pi.single c₁ q₁ + Pi.single c₂ q₂) = p₁ * q₁ + p₂ * q₂ := by
        simp [dotProduct_add, hc, hc.symm]
      rw [heval] at hdot
      rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl <;>
        rcases hq₁ with rfl | rfl <;> rcases hq₂ with rfl | rfl <;> omega
    have halign : ∃ i₀ j₀ : Fin d, ∃ s₀ t₀ : ℤ, i₀ ≠ j₀ ∧ (s₀ = 1 ∨ s₀ = -1) ∧
        (t₀ = 1 ∨ t₀ = -1) ∧ m u = Pi.single i₀ s₀ + Pi.single j₀ t₀ ∧
        m v = Pi.single i₀ s₀ + Pi.single j₀ (-t₀) := by
      rcases hcases with ⟨ha_eq, hb_eq⟩ | ⟨hab_eq, hba_eq⟩
      · have hmv : m v = Pi.single (a u) (s₁ v) + Pi.single (b u) (s₂ v) := by
          rw [hm_eq v, ha_eq, hb_eq]
        have hdot' := hdot_uv
        rw [hm_eq u, hmv] at hdot'
        rcases hsum2 (hab u) (hs₁ u) (hs₂ u) (hs₁ v) (hs₂ v) hdot' with
          ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨a u, b u, s₁ u, s₂ u, hab u, hs₁ u, hs₂ u, hm_eq u,
            by rw [hmv, ← h1, h2, neg_neg]⟩
        · exact ⟨b u, a u, s₂ u, s₁ u, (hab u).symm, hs₂ u, hs₁ u,
            by rw [hm_eq u, add_comm],
            by rw [hmv, add_comm, ← h2, h1, neg_neg]⟩
      · have hmv : m v = Pi.single (a u) (s₂ v) + Pi.single (b u) (s₁ v) := by
          rw [hm_eq v, hab_eq, hba_eq, add_comm]
        have hdot' := hdot_uv
        rw [hm_eq u, hmv] at hdot'
        rcases hsum2 (hab u) (hs₁ u) (hs₂ u) (hs₂ v) (hs₁ v) hdot' with
          ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨a u, b u, s₁ u, s₂ u, hab u, hs₁ u, hs₂ u, hm_eq u,
            by rw [hmv, ← h1, h2, neg_neg]⟩
        · exact ⟨b u, a u, s₂ u, s₁ u, (hab u).symm, hs₂ u, hs₁ u,
            by rw [hm_eq u, add_comm],
            by rw [hmv, add_comm, ← h2, h1, neg_neg]⟩
    obtain ⟨i₀, j₀, s₀, t₀, hij₀, hs₀, ht₀, hmu_eq, hmv_eq⟩ := halign
    have hw_prop : ∀ w : W, w ≠ u → w ≠ v →
        m w j₀ = 0 ∧ (Γ'.Adj u w ↔ m w i₀ = s₀) := fun w hwu hwv ↦ by
      have heu : m u ⬝ᵥ m w = s₀ * m w i₀ + t₀ * m w j₀ := by
        rw [hmu_eq, add_dotProduct, single_dotProduct, single_dotProduct]
      have hev : m v ⬝ᵥ m w = s₀ * m w i₀ - t₀ * m w j₀ := by
        rw [hmv_eq, add_dotProduct, single_dotProduct, single_dotProduct]; ring
      have hdu : m u ⬝ᵥ m w = 0 ∨ m u ⬝ᵥ m w = 1 := by
        rw [hm_dot u w, ite_eq_right hwu.symm]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
      have hdv : m v ⬝ᵥ m w = 0 ∨ m v ⬝ᵥ m w = 1 := by
        rw [hm_dot v w, ite_eq_right hwv.symm]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
      have hadj_iff : Γ'.Adj u w ↔ m u ⬝ᵥ m w = 1 := by
        rw [hm_dot u w, ite_eq_right hwu.symm]; split_ifs with h <;> simp [h]
      have hmw_j : m w j₀ = 0 := by
        have hbw : -1 ≤ m w j₀ ∧ m w j₀ ≤ 1 := by
          rcases hm_cases w j₀ with h | h | h <;> omega
        rcases hs₀ with rfl | rfl <;> rcases ht₀ with rfl | rfl <;> omega
      have hmw_i : Γ'.Adj u w ↔ m w i₀ = s₀ := by
        rw [hadj_iff, heu, hmw_j, mul_zero, add_zero]
        rcases hs₀ with rfl | rfl <;> omega
      exact ⟨hmw_j, hmw_i⟩
    let N := Γ'.neighborFinset u
    have hnuv : ¬ Γ'.Adj u v := by
      have h0 : m u ⬝ᵥ m v = 0 := by
        rw [hmu_eq, hmv_eq, add_dotProduct, dotProduct_add, dotProduct_add]
        simp only [single_dotProduct, Pi.single_apply, hij₀, hij₀.symm, ↓reduceIte,
          mul_zero, add_zero, zero_add]
        rcases hs₀ with rfl | rfl <;> rcases ht₀ with rfl | rfl <;> ring
      rw [hm_dot u v, ite_eq_right huv] at h0
      split_ifs at h0 with h
      · exact absurd h0 (by norm_num)
      · exact h
    have hw_not_uv : ∀ w ∈ N, w ≠ u ∧ w ≠ v := fun w hw ↦ by
      have hadj := (Γ'.mem_neighborFinset u w).mp hw
      exact ⟨(Γ'.ne_of_adj hadj).symm, fun h ↦ hnuv (h ▸ hadj)⟩
    have hc_ex : ∀ w : N, ∃ c : Fin d, ∃ t : ℤ,
        c ≠ i₀ ∧ c ≠ j₀ ∧ (t = 1 ∨ t = -1) ∧ m w.1 = Pi.single i₀ s₀ + Pi.single c t := by
      rintro ⟨w, hw⟩
      obtain ⟨hwu, hwv⟩ := hw_not_uv w hw
      obtain ⟨hwj, hwi_iff⟩ := hw_prop w hwu hwv
      have hwi : m w i₀ = s₀ := hwi_iff.mp ((Γ'.mem_neighborFinset u w).mp hw)
      have hne0 : m w i₀ ≠ 0 := by rcases hs₀ with rfl | rfl <;> omega
      have hsupp_i : i₀ = a w ∨ i₀ = b w := by
        by_contra hnot
        push Not at hnot
        exact hne0 ((hm_coord w i₀).2.2 hnot.1 hnot.2)
      rcases hsupp_i with hia | hib
      · have hs1_eq : s₁ w = s₀ := ((hm_coord w i₀).1 hia).symm.trans hwi
        have hbj : b w ≠ j₀ := fun h ↦ by
          have h0 := (hm_coord w j₀).2.1 h.symm
          rw [hwj] at h0
          rcases hs₂ w with h2 | h2 <;> omega
        refine ⟨b w, s₂ w, hia ▸ (hab w).symm, hbj, hs₂ w, ?_⟩
        rw [hm_eq w, hia, hs1_eq]
      · have hs2_eq : s₂ w = s₀ := ((hm_coord w i₀).2.1 hib).symm.trans hwi
        have haj : a w ≠ j₀ := fun h ↦ by
          have h0 := (hm_coord w j₀).1 h.symm
          rw [hwj] at h0
          rcases hs₁ w with h1 | h1 <;> omega
        refine ⟨a w, s₁ w, hib ▸ hab w, haj, hs₁ w, ?_⟩
        rw [hm_eq w, add_comm, hib, hs2_eq]
    choose cw tw hci hcj htw hmw_eq using hc_ex
    have hadj_w : ∀ w₁ w₂ : N, w₁ ≠ w₂ →
        (Γ'.Adj w₁.1 w₂.1 ↔ cw w₁ ≠ cw w₂) := fun w₁ w₂ hw₁₂ ↦ by
      have hne_val : w₁.1 ≠ w₂.1 := fun h ↦ hw₁₂ (Subtype.ext h)
      have hdot12 : m w₁.1 ⬝ᵥ m w₂.1 = if Γ'.Adj w₁.1 w₂.1 then 1 else 0 := by
        rw [hm_dot w₁.1 w₂.1, ite_eq_right hne_val]
      have heval12 : m w₁.1 ⬝ᵥ m w₂.1 =
          1 + (if cw w₁ = cw w₂ then tw w₁ * tw w₂ else 0) := by
        rw [hmw_eq w₁, hmw_eq w₂, add_dotProduct, dotProduct_add, dotProduct_add]
        have hs02 : s₀ * s₀ = 1 := by rcases hs₀ with rfl | rfl <;> ring
        simp only [single_dotProduct, Pi.single_apply, hci w₁, (hci w₂).symm,
          ↓reduceIte, mul_zero, add_zero, zero_add, hs02]
        by_cases hcw : cw w₁ = cw w₂ <;> simp [hcw]
      by_cases hcw : cw w₁ = cw w₂
      · simp only [hcw, ↓reduceIte, ne_eq, not_true_eq_false, iff_false] at heval12 ⊢
        have hne_1 : m w₁.1 ⬝ᵥ m w₂.1 ≠ 1 := by
          rw [heval12]
          rcases htw w₁ with h1 | h1 <;> rcases htw w₂ with h2 | h2 <;> simp [h1, h2]
        intro hadj
        rw [ite_eq_left hadj] at hdot12
        exact hne_1 hdot12
      · simp only [hcw, ↓reduceIte, ne_eq, not_false_eq_true, iff_true] at heval12 ⊢
        rw [heval12, add_zero] at hdot12
        split_ifs at hdot12 with hadj
        · exact hadj
        · norm_num at hdot12
    by_cases huniq : ∃ w₀ : N, ∀ w : N, w ≠ w₀ → cw w ≠ cw w₀
    · obtain ⟨w₀, hw₀_uniq⟩ := huniq
      have hcardN : N.card = 8 := by rw [Γ'.card_neighborFinset_eq_degree, hregΓ' u]
      have hdeg_ge : 9 ≤ Γ'.degree w₀.1 := by
        rw [← Γ'.card_neighborFinset_eq_degree]
        let S₀ : Finset W := insert u (insert v (N.erase w₀.1))
        have hsub_S₀ : S₀ ⊆ Γ'.neighborFinset w₀.1 := by
          intro z hz
          rw [Γ'.mem_neighborFinset]
          rcases Finset.mem_insert.mp hz with hzu | hz
          · rw [hzu]
            exact ((Γ'.mem_neighborFinset u w₀.1).mp w₀.2).symm
          · rcases Finset.mem_insert.mp hz with hzv | hz
            · rw [hzv]
              have hv_adj : Γ'.Adj v w₀.1 := by
                obtain ⟨hwu, hwv⟩ := hw_not_uv w₀.1 w₀.2
                have hmv_dot : m v ⬝ᵥ m w₀.1 = 1 := by
                  have hmw :=
                    (hw_prop w₀.1 hwu hwv).2.mp ((Γ'.mem_neighborFinset u w₀.1).mp w₀.2)
                  have hwj := (hw_prop w₀.1 hwu hwv).1
                  rw [hmv_eq, add_dotProduct, single_dotProduct, single_dotProduct, hmw, hwj]
                  rcases hs₀ with rfl | rfl <;> ring
                rw [hm_dot v w₀.1, ite_eq_right hwv.symm] at hmv_dot
                split_ifs at hmv_dot with h
                · exact h
                · norm_num at hmv_dot
              exact hv_adj.symm
            · obtain ⟨hz_ne, hzN⟩ := Finset.mem_erase.mp hz
              have hadj := (hadj_w ⟨z, hzN⟩ w₀ (fun h ↦ hz_ne (congrArg Subtype.val h))).mpr
                (hw₀_uniq ⟨z, hzN⟩ (fun h ↦ hz_ne (congrArg Subtype.val h)))
              exact hadj.symm
        have hu_not : u ∉ insert v (N.erase w₀.1) := by
          rw [Finset.mem_insert, Finset.mem_erase, not_or]
          exact ⟨fun h ↦ huv h,
            fun ⟨_, huN⟩ ↦ (Γ'.ne_of_adj ((Γ'.mem_neighborFinset u u).mp huN)) rfl⟩
        have hv_not : v ∉ N.erase w₀.1 := fun hvN ↦
          hnuv ((Γ'.mem_neighborFinset u v).mp (Finset.mem_erase.mp hvN).2)
        have hS₀_card : S₀.card = 9 := by
          rw [Finset.card_insert_of_notMem hu_not, Finset.card_insert_of_notMem hv_not,
            Finset.card_erase_of_mem w₀.2, hcardN]
        calc 9 = S₀.card := hS₀_card.symm
          _ ≤ (Γ'.neighborFinset w₀.1).card := Finset.card_le_card hsub_S₀
      rw [hregΓ' w₀.1] at hdeg_ge; omega
    · push Not at huniq
      have hpair : ∀ w : N, ∃ w' : N, w' ≠ w ∧ cw w' = cw w ∧ tw w' = -tw w := fun w ↦ by
        obtain ⟨w', hwne, hcw⟩ := huniq w
        refine ⟨w', hwne, hcw, ?_⟩
        have hnadj : ¬ Γ'.Adj w.1 w'.1 := by
          rw [hadj_w w w' hwne.symm]; exact not_not.mpr hcw.symm
        have hdot := hm_dot w.1 w'.1
        rw [ite_eq_right (fun h ↦ hwne (Subtype.ext h.symm)), ite_eq_right hnadj] at hdot
        rw [hmw_eq w, hmw_eq w', hcw, add_dotProduct, dotProduct_add, dotProduct_add] at hdot
        have hs02 : s₀ * s₀ = 1 := by rcases hs₀ with rfl | rfl <;> ring
        simp only [single_dotProduct, Pi.single_apply, hci w, (hci w).symm, ↓reduceIte,
          mul_zero, add_zero, zero_add, hs02] at hdot
        rcases htw w with h1 | h1 <;> rcases htw w' with h2 | h2 <;> simp [h1, h2] at hdot ⊢
      let Ccomp : Finset W := insert u (insert v N)
      have hclosed : ∀ w ∈ Ccomp, ∀ z : W, Γ'.Adj w z → z ∈ Ccomp := by
        intro w hw z hadj
        by_cases hzu : z = u
        · subst hzu; exact Finset.mem_insert_self _ _
        by_cases hzv : z = v
        · subst hzv; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        by_cases hzN : z ∈ N
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzN)
        exfalso
        have hzi : m z i₀ = 0 := by
          by_contra h0
          have := (hw_prop z hzu hzv).2.mpr
          have hmzn : m z i₀ ≠ s₀ := fun hs ↦ hzN ((Γ'.mem_neighborFinset u z).mpr (this hs))
          have hmz_val : m z i₀ = 1 ∨ m z i₀ = -1 := by
            rcases hm_cases z i₀ with h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact absurd h h0
          rcases hs₀ with rfl | rfl <;> rcases hmz_val with hval | hval
          · exact hmzn hval
          · have hdz : m u ⬝ᵥ m z = -1 := by
              have hzj := (hw_prop z hzu hzv).1
              rw [hmu_eq, add_dotProduct, single_dotProduct, single_dotProduct, hzj, hval]
              ring
            have h01 : m u ⬝ᵥ m z = 0 ∨ m u ⬝ᵥ m z = 1 := by
              rw [hm_dot u z, ite_eq_right (Ne.symm hzu)]
              split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
            omega
          · have hdz : m u ⬝ᵥ m z = -1 := by
              have hzj := (hw_prop z hzu hzv).1
              rw [hmu_eq, add_dotProduct, single_dotProduct, single_dotProduct, hzj, hval]
              ring
            have h01 : m u ⬝ᵥ m z = 0 ∨ m u ⬝ᵥ m z = 1 := by
              rw [hm_dot u z, ite_eq_right (Ne.symm hzu)]
              split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
            omega
          · exact hmzn hval
        rcases Finset.mem_insert.mp hw with hwu | hw
        · rw [hwu] at hadj
          exact hzN ((Γ'.mem_neighborFinset u z).mpr hadj)
        rcases Finset.mem_insert.mp hw with hwv | hw
        · rw [hwv] at hadj
          have hmz_j := (hw_prop z hzu hzv).1
          have hdotvz : m v ⬝ᵥ m z = 1 := by
            rw [hm_dot v z, ite_eq_right (Ne.symm hzv), ite_eq_left hadj]
          rw [hmv_eq, add_dotProduct, single_dotProduct, single_dotProduct, hzi, hmz_j] at hdotvz
          norm_num at hdotvz
        · let wN : N := ⟨w, hw⟩
          obtain ⟨w', _, hcw', htw'⟩ := hpair wN
          have hzw : z ≠ wN.1 := fun h ↦ hzN (h ▸ hw)
          have hzw' : z ≠ w'.1 := fun h ↦ hzN (h ▸ w'.2)
          have hdot_wz : m wN.1 ⬝ᵥ m z = 1 := by
            rw [hm_dot wN.1 z, ite_eq_right hzw.symm, ite_eq_left hadj]
          have hdot_w'z : m w'.1 ⬝ᵥ m z = 0 ∨ m w'.1 ⬝ᵥ m z = 1 := by
            rw [hm_dot w'.1 z, ite_eq_right hzw'.symm]
            split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
          rw [hmw_eq wN, add_dotProduct, single_dotProduct, single_dotProduct, hzi,
            mul_zero, zero_add] at hdot_wz
          rw [hmw_eq w', hcw', htw', add_dotProduct, single_dotProduct, single_dotProduct, hzi,
            mul_zero, zero_add, neg_mul] at hdot_w'z
          omega
      have hwalk_C : ∀ {z : W}, Γ'.Walk u z → z ∈ Ccomp := by
        intro z p
        suffices ∀ {a b : W}, Γ'.Walk a b → a ∈ Ccomp → b ∈ Ccomp from
          this p (Finset.mem_insert_self _ _)
        intro a b q ha
        induction q with
        | nil => exact ha
        | @cons a c b hadj _ ih => exact ih (hclosed a ha c hadj)
      have hall_C : Finset.univ ⊆ Ccomp := fun z _ ↦ by
        obtain ⟨p⟩ := hconn u z
        exact hwalk_C p
      have hcard_C : Ccomp.card ≤ 10 := by
        have hN : N.card = 8 := by rw [Γ'.card_neighborFinset_eq_degree, hregΓ' u]
        calc Ccomp.card ≤ (insert v N).card + 1 := Finset.card_insert_le _ _
          _ ≤ (N.card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ = 10 := by omega
      have h40 : 40 ≤ 10 := by
        calc 40 = Fintype.card W := hcardW.symm
          _ = Finset.univ.card := Finset.card_univ.symm
          _ ≤ Ccomp.card := Finset.card_le_card hall_C
          _ ≤ 10 := hcard_C
      omega
  let H₀ : SimpleGraph (Fin d) :=
    { Adj := fun i j ↦ ∃ w : W, s(i, j) = s(a w, b w)
      symm := ⟨fun i j ⟨w, hw⟩ ↦ ⟨w, by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun i ⟨w, hw⟩ ↦ by
        have h : i = a w ∧ i = b w := by
          rcases Sym2.eq_iff.mp hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact ⟨h1, h2⟩; exact ⟨h2, h1⟩]
        exact hab w (h.1.symm.trans h.2)⟩ }
  classical
  let e : W ≃ H₀.edgeSet :=
    Equiv.ofBijective (fun w ↦ ⟨s(a w, b w), w, rfl⟩)
      ⟨fun u v h ↦ by
          by_contra hne
          exact hno_same_pair hne (congrArg Subtype.val h),
        fun ⟨x, hx⟩ ↦ by
          induction x using Sym2.ind with | _ i j =>
          obtain ⟨w, hw⟩ := hx
          exact ⟨w, Subtype.ext hw.symm⟩⟩
  have hmem_nz : ∀ w : W, ∀ k : Fin d, (k = a w ∨ k = b w) ↔ m w k ≠ 0 := fun w k ↦ by
    constructor
    · rintro (hka | hkb)
      · rw [(hm_coord w k).1 hka]; rcases hs₁ w with h1 | h1 <;> omega
      · rw [(hm_coord w k).2.1 hkb]; rcases hs₂ w with h2 | h2 <;> omega
    · intro hnz
      by_contra hnot
      push Not at hnot
      exact hnz ((hm_coord w k).2.2 hnot.1 hnot.2)
  have hpair_eq : ∀ {k l : Fin d} {c₁ c₂ d₁ d₂ : Fin d}, l ≠ k →
      (k = c₁ ∨ k = c₂) → (k = d₁ ∨ k = d₂) →
      (l = c₁ ∨ l = c₂) → (l = d₁ ∨ l = d₂) → s(c₁, c₂) = s(d₁, d₂) := by
    intro k l c₁ c₂ d₁ d₂ hlk hkc hkd hlc hld
    rcases hkc with hk1 | hk1 <;> rcases hlc with hl1 | hl1 <;>
      rcases hkd with hk2 | hk2 <;> rcases hld with hl2 | hl2
    all_goals first
      | exact absurd (hl1.trans hk1.symm) hlk
      | exact absurd (hl2.trans hk2.symm) hlk
      | exact congrArg₂ (fun x y ↦ s(x, y)) (hk1.symm.trans hk2) (hl1.symm.trans hl2)
      | exact congrArg₂ (fun x y ↦ s(x, y)) (hl1.symm.trans hl2) (hk1.symm.trans hk2)
      | exact Sym2.eq_swap.trans
          (congrArg₂ (fun x y ↦ s(x, y)) (hl1.symm.trans hl2) (hk1.symm.trans hk2))
      | exact Sym2.eq_swap.trans
          (congrArg₂ (fun x y ↦ s(x, y)) (hk1.symm.trans hk2) (hl1.symm.trans hl2))
  have hsame_sign : ∀ u v : W, ∀ k : Fin d, m u k ≠ 0 → m v k ≠ 0 → m u k = m v k := by
    intro u v k hku hkv
    by_cases huv : u = v
    · subst huv; rfl
    · have hne_pair : s(a u, b u) ≠ s(a v, b v) := hno_same_pair huv
      have hdisj : ∀ l : Fin d, l ≠ k → ¬ (m u l ≠ 0 ∧ m v l ≠ 0) :=
        fun l hlk ⟨hlu, hlv⟩ ↦ hne_pair <| hpair_eq hlk
          ((hmem_nz u k).mpr hku) ((hmem_nz v k).mpr hkv)
          ((hmem_nz u l).mpr hlu) ((hmem_nz v l).mpr hlv)
      have hdot_eq : m u ⬝ᵥ m v = m u k * m v k := by
        rw [dotProduct, Finset.sum_eq_single k]
        · intro l _ hlk
          by_cases hlu : m u l = 0
          · simp [hlu]
          · have hlv : m v l = 0 := by
              by_contra hlv
              exact hdisj l hlk ⟨hlu, hlv⟩
            simp [hlv]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      have h01 : m u ⬝ᵥ m v = 0 ∨ m u ⬝ᵥ m v = 1 := by
        rw [hm_dot u v, ite_eq_right huv]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
      have hval_of : ∀ w : W, m w k ≠ 0 → m w k = 1 ∨ m w k = -1 := fun w hw ↦ by
        rcases hm_cases w k with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h hw
      rw [hdot_eq] at h01
      rcases hval_of u hku with h1 | h1 <;> rcases hval_of v hkv with h2 | h2
      · rw [h1, h2]
      · norm_num [h1, h2] at h01
      · norm_num [h1, h2] at h01
      · rw [h1, h2]
  have hadj_iff : ∀ u v : W, Γ'.Adj u v ↔
      u ≠ v ∧ ∃ k : Fin d, k ∈ (e u).1 ∧ k ∈ (e v).1 := fun u v ↦ by
    by_cases huv : u = v
    · subst huv; simp
    · have he_val : ∀ w : W, (e w).1 = s(a w, b w) := fun _ ↦ rfl
      simp only [huv, ne_eq, not_false_eq_true, true_and, he_val, Sym2.mem_iff]
      have hdot_iff : Γ'.Adj u v ↔ m u ⬝ᵥ m v = 1 := by
        rw [hm_dot u v, ite_eq_right huv]; split_ifs with h <;> simp [h]
      rw [hdot_iff]
      constructor
      · intro hdot
        by_contra hnone
        push Not at hnone
        have h0 : m u ⬝ᵥ m v = 0 := Finset.sum_eq_zero fun k _ ↦ by
          by_cases hku : m u k = 0
          · simp [hku]
          · have hkv : m v k = 0 := by
              by_contra hkv
              have hnot := hnone k ((hmem_nz u k).mpr hku)
              rcases (hmem_nz v k).mpr hkv with h | h
              · exact hnot.1 h
              · exact hnot.2 h
            simp [hkv]
        omega
      · rintro ⟨k, hku, hkv⟩
        have hku_nz : m u k ≠ 0 := (hmem_nz u k).mp hku
        have hkv_nz : m v k ≠ 0 := (hmem_nz v k).mp hkv
        have hsame := hsame_sign u v k hku_nz hkv_nz
        have hdisj : ∀ l : Fin d, l ≠ k → m u l * m v l = 0 := fun l hlk ↦ by
          by_cases hlu : m u l = 0
          · simp [hlu]
          · have hlv : m v l = 0 := by
              by_contra hlv
              exact hno_same_pair huv <| hpair_eq hlk hku hkv
                ((hmem_nz u l).mpr hlu) ((hmem_nz v l).mpr hlv)
            simp [hlv]
        rw [dotProduct, Finset.sum_eq_single k (fun l _ hlk ↦ hdisj l hlk)
          (fun hk ↦ absurd (Finset.mem_univ k) hk), ← hsame]
        have hval1 : m u k = 1 ∨ m u k = -1 := by
          rcases hm_cases u k with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd h hku_nz
        rcases hval1 with h1 | h1 <;> simp [h1]
  have ⟨_, hvar⟩ := edge_degree_variance_of_lineGraph_iso hcardW hregΓ' H₀ e hadj_iff
  have hnonneg : (0 : ℤ) ≤ ∑ i : Fin d, ((H₀.degree i : ℤ) - 5) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hd : d = 15 := hd15
  rw [hvar, hd] at hnonneg
  omega

private lemma typeA_lineGraph_incompleteGeometry {W E : Type} [Fintype W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Γ' : SimpleGraph W} [DecidableRel Γ'.Adj]
    (hcardW : Fintype.card W = 40) (hregΓ' : Γ'.IsRegularOfDegree 8)
    {x : W → E} (hx2 : ∀ u : W, ‖x u‖ ^ 2 = 2)
    (hx_adj : ∀ u v : W, u ≠ v → ⟪x u, x v⟫_ℝ = if Γ'.Adj u v then 1 else 0)
    (hd15 : Module.finrank ℝ E = 15)
    (φ : E ≃ₗᵢ[ℝ] EuclideanSpace.zeroSumHyperplane (Module.finrank ℝ E + 1))
    (hφ : ∀ z : E, z ∈ Submodule.span ℤ (Set.range x) ↔
      ∀ i : Fin (Module.finrank ℝ E + 1),
        ∃ m : ℤ, (φ z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) i = m) :
    ∃ (P' L' : Type) (_ : Membership P' L') (s' α' : ℕ),
      IsIncompleteGeometry P' L' s' 4 α' ∧ Nonempty (Γ' ≃g lineGraph P' L') := by
  classical
  let d := Module.finrank ℝ E
  have hn_ex : ∀ w : W, ∃ n : Fin (d + 1) → ℤ,
      (∀ i : Fin (d + 1), ((φ (x w) : EuclideanSpace ℝ (Fin (d + 1))) i) = n i) ∧
      ∑ i : Fin (d + 1), n i = 0 := fun w ↦ by
    have hz := (hφ (x w)).mp (Submodule.subset_span ⟨w, rfl⟩)
    choose n hn using hz
    refine ⟨n, hn, ?_⟩
    have hsumR : ((∑ i : Fin (d + 1), n i : ℤ) : ℝ) = 0 := by
      push_cast
      simp_rw [← hn]
      exact (EuclideanSpace.mem_zeroSumHyperplane_iff _).mp (φ (x w)).2
    exact_mod_cast hsumR
  choose n hn hnsum using hn_ex
  have hn_dot : ∀ u v : W,
      n u ⬝ᵥ n v = if u = v then 2 else if Γ'.Adj u v then 1 else 0 := fun u v ↦ by
    have hR : ((n u ⬝ᵥ n v : ℤ) : ℝ) = ⟪φ (x u), φ (x v)⟫_ℝ := by
      change _ = ⟪(φ (x u) : EuclideanSpace ℝ (Fin (d + 1))),
        (φ (x v) : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ
      rw [PiLp.inner_apply, dotProduct, Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, hn u i, hn v i, Int.cast_mul]
      ring
    rw [φ.inner_map_map] at hR
    by_cases huv : u = v
    · subst huv
      rw [real_inner_self_eq_norm_sq, hx2 u] at hR
      simp only [↓reduceIte]
      exact_mod_cast hR
    · rw [hx_adj u v huv] at hR
      simp only [huv, ↓reduceIte]
      split_ifs at hR ⊢ <;> exact_mod_cast hR
  have hshape_ex : ∀ w : W, ∃ a b : Fin (d + 1),
      a ≠ b ∧ n w = Pi.single a 1 - Pi.single b 1 := fun w ↦ by
    have hsq : n w ⬝ᵥ n w = 2 := by simpa using hn_dot w w
    obtain ⟨a, b, hab, hshape⟩ :=
      TauCeti.DynkinType.TypeDRoot.exists_eq_single_sub_or_add_or_neg_add ⟨n w, hsq⟩
    rcases hshape with h | h | h
    · exact ⟨a, b, hab, h⟩
    · exfalso
      have hs := hnsum w
      change n w = Pi.single a 1 + Pi.single b 1 at h
      rw [h] at hs
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
        ↓reduceIte] at hs
      omega
    · exfalso
      have hs := hnsum w
      change n w = -(Pi.single a 1 + Pi.single b 1) at h
      rw [h] at hs
      simp only [Pi.neg_apply, Pi.add_apply, Finset.sum_neg_distrib, Finset.sum_add_distrib,
        Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte] at hs
      omega
  choose a b hab hn_eq using hshape_ex
  have hno_same_pair : ∀ {u v : W}, u ≠ v → s(a u, b u) ≠ s(a v, b v) := by
    intro u v huv hpair
    have hdot_uv : n u ⬝ᵥ n v = 0 ∨ n u ⬝ᵥ n v = 1 := by
      rw [hn_dot u v, ite_eq_right huv]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    rcases Sym2.eq_iff.mp hpair with ⟨ha_eq, hb_eq⟩ | ⟨hab_eq, hba_eq⟩
    · have hnuv : n u = n v := by rw [hn_eq u, hn_eq v, ha_eq, hb_eq]
      have h2 : n u ⬝ᵥ n u = 2 := by simpa using hn_dot u u
      rw [← hnuv, h2] at hdot_uv; omega
    · have hnuv : n u = -n v := by rw [hn_eq u, hn_eq v, hab_eq, hba_eq]; abel
      have h2 : n v ⬝ᵥ n v = 2 := by simpa using hn_dot v v
      rw [hnuv, neg_dotProduct, h2] at hdot_uv; omega
  have ha_ne_b : ∀ u v : W, a u ≠ b v := fun u v h ↦ by
    by_cases huv : u = v
    · subst huv; exact hab u h
    · have hne := hno_same_pair huv
      have hba : b u ≠ a v := fun h' ↦ hne (by rw [h, h', Sym2.eq_swap])
      have hdot : n u ⬝ᵥ n v = -1 := by
        rw [hn_eq u, hn_eq v, sub_dotProduct, dotProduct_sub, dotProduct_sub]
        have hbb : b u ≠ b v := fun h' ↦ hab u (h.trans h'.symm)
        simp only [single_dotProduct, Pi.single_apply, h, (hab v).symm, hba, hbb, ↓reduceIte]
        norm_num
      have h01 : n u ⬝ᵥ n v = 0 ∨ n u ⬝ᵥ n v = 1 := by
        rw [hn_dot u v, ite_eq_right huv]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
      omega
  let H₀ : SimpleGraph (Fin (d + 1)) :=
    { Adj := fun i j ↦ ∃ w : W, s(i, j) = s(a w, b w)
      symm := ⟨fun i j ⟨w, hw⟩ ↦ ⟨w, by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun i ⟨w, hw⟩ ↦ by
        have h : i = a w ∧ i = b w := by
          rcases Sym2.eq_iff.mp hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact ⟨h1, h2⟩; exact ⟨h2, h1⟩]
        exact hab w (h.1.symm.trans h.2)⟩ }
  classical
  let e : W ≃ H₀.edgeSet :=
    Equiv.ofBijective (fun w ↦ ⟨s(a w, b w), w, rfl⟩)
      ⟨fun u v h ↦ by
          by_contra hne
          exact hno_same_pair hne (congrArg Subtype.val h),
        fun ⟨x, hx⟩ ↦ by
          induction x using Sym2.ind with | _ i j =>
          obtain ⟨w, hw⟩ := hx
          exact ⟨w, Subtype.ext hw.symm⟩⟩
  have hadj_iff : ∀ u v : W, Γ'.Adj u v ↔
      u ≠ v ∧ ∃ k : Fin (d + 1), k ∈ (e u).1 ∧ k ∈ (e v).1 := fun u v ↦ by
    by_cases huv : u = v
    · subst huv; simp
    · have he_val : ∀ w : W, (e w).1 = s(a w, b w) := fun _ ↦ rfl
      simp only [huv, ne_eq, not_false_eq_true, true_and, he_val, Sym2.mem_iff]
      have hdot_iff : Γ'.Adj u v ↔ n u ⬝ᵥ n v = 1 := by
        rw [hn_dot u v, ite_eq_right huv]; split_ifs with h <;> simp [h]
      have heval : n u ⬝ᵥ n v =
          (if a u = a v then (1 : ℤ) else 0) + (if b u = b v then 1 else 0) := by
        rw [hn_eq u, hn_eq v, sub_dotProduct, dotProduct_sub, dotProduct_sub]
        simp only [single_dotProduct, Pi.single_apply, one_mul, ha_ne_b u v, (ha_ne_b v u).symm,
          ↓reduceIte, sub_zero, zero_sub, sub_neg_eq_add]
      rw [hdot_iff, heval]
      have hnot_both : ¬ (a u = a v ∧ b u = b v) := fun ⟨h1, h2⟩ ↦
        hno_same_pair huv (by rw [h1, h2])
      constructor
      · intro h1
        by_cases haa : a u = a v
        · exact ⟨a u, Or.inl rfl, Or.inl haa⟩
        · by_cases hbb : b u = b v
          · exact ⟨b u, Or.inr rfl, Or.inr hbb⟩
          · simp [haa, hbb] at h1
      · rintro ⟨k, hku, hkv⟩
        rcases hku with hku | hku <;> rcases hkv with hkv | hkv
        · have hbb : b u ≠ b v := fun h ↦ hnot_both ⟨hku.symm.trans hkv, h⟩
          simp [hku.symm.trans hkv, hbb]
        · exact absurd (hku.symm.trans hkv) (ha_ne_b u v)
        · exact absurd (hku.symm.trans hkv).symm (ha_ne_b v u)
        · have haa : a u ≠ a v := fun h ↦ hnot_both ⟨h, hku.symm.trans hkv⟩
          simp [haa, hku.symm.trans hkv]
  have ⟨_, hvar⟩ := edge_degree_variance_of_lineGraph_iso hcardW hregΓ' H₀ e hadj_iff
  have hsum0 : ∑ i : Fin (d + 1), ((H₀.degree i : ℤ) - 5) ^ 2 = 0 := by
    have hd : d = 15 := hd15
    rw [hvar, hd]; norm_num
  have hdeg5 : ∀ i : Fin (d + 1), H₀.degree i = 5 := fun i ↦ by
    have hzero := Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg ((H₀.degree j : ℤ) - 5))
      |>.mp hsum0 i (Finset.mem_univ i)
    have hsub0 := sq_eq_zero_iff.mp hzero
    omega
  have hcol2 : H₀.Colorable 2 := by
    refine ⟨SimpleGraph.Coloring.mk (fun i ↦ if i ∈ Set.range a then 0 else 1) ?_⟩
    intro i j ⟨w, hw⟩
    rcases Sym2.eq_iff.mp hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have ha_mem : a w ∈ Set.range a := ⟨w, rfl⟩
      have hb_not : b w ∉ Set.range a := fun ⟨u, hu⟩ ↦ ha_ne_b u w hu
      simp [ha_mem, hb_not]
    · have ha_mem : a w ∈ Set.range a := ⟨w, rfl⟩
      have hb_not : b w ∉ Set.range a := fun ⟨u, hu⟩ ↦ ha_ne_b u w hu
      simp [ha_mem, hb_not]
  let memEdge : Membership (Fin (d + 1)) H₀.edgeSet := ⟨fun l p ↦ p ∈ l.1⟩
  let _ : Membership (Fin (d + 1)) H₀.edgeSet := memEdge
  have hgeom : IsIncompleteGeometry (Fin (d + 1)) H₀.edgeSet 1 4 1 := by
    refine
      { eq_or_eq := fun {p₁ p₂ l₁ l₂} h₁₁ h₂₁ h₁₂ h₂₂ ↦ ?_
        finite_linesThrough := fun _ ↦ inferInstance
        lineCount_eq := fun p ↦ ?_
        finite_pointsOn := fun _ ↦ inferInstance
        pointCount_eq := fun l ↦ ?_
        card_collinear_on_line_le := fun p l hp ↦ ?_ }
    · by_cases hp : p₁ = p₂
      · exact Or.inl hp
      · exact Or.inr (Subtype.ext (Sym2.eq_of_ne_mem hp h₁₁ h₂₁ h₁₂ h₂₂))
    · rw [Configuration.lineCount]
      let fp : {l : H₀.edgeSet // p ∈ l} ≃ H₀.neighborFinset p :=
        ⟨fun l ↦ ⟨Sym2.Mem.other l.2, (H₀.mem_neighborFinset p _).mpr <| by
            change s(p, Sym2.Mem.other l.2) ∈ H₀.edgeSet
            rw [Sym2.other_spec l.2]; exact l.1.2⟩,
          fun q ↦ ⟨⟨s(p, q.1), (H₀.mem_neighborFinset p q.1).mp q.2⟩, Sym2.mem_mk_left p q.1⟩,
          fun l ↦ Subtype.ext (Subtype.ext (Sym2.other_spec l.2)),
          fun q ↦ Subtype.ext (Sym2.congr_right.mp (Sym2.other_spec (Sym2.mem_mk_left p q.1)))⟩
      rw [Nat.card_congr fp, Nat.card_eq_fintype_card, Fintype.card_coe,
        H₀.card_neighborFinset_eq_degree, hdeg5 p]
    · rw [Configuration.pointCount]
      obtain ⟨lval, hl⟩ := l
      induction lval using Sym2.ind with | _ i j =>
      have hij : i ≠ j := H₀.ne_of_adj hl
      let fl : {p : Fin (d + 1) // p ∈ (⟨s(i, j), hl⟩ : H₀.edgeSet)} ≃ Fin 2 :=
        ⟨fun p ↦ if p.1 = i then 0 else 1,
          fun k ↦ if k = 0 then ⟨i, Sym2.mem_mk_left i j⟩ else ⟨j, Sym2.mem_mk_right i j⟩,
          fun ⟨p, hp⟩ ↦ Subtype.ext <| by
            change p ∈ s(i, j) at hp
            rw [Sym2.mem_iff] at hp
            rcases hp with rfl | rfl <;> simp [hij.symm],
          fun k ↦ by fin_cases k <;> simp [hij.symm]⟩
      rw [Nat.card_congr fl, Nat.card_eq_fintype_card, Fintype.card_fin]
    · obtain ⟨lval, hl⟩ := l
      induction lval using Sym2.ind with | _ i j =>
      have hij : H₀.Adj i j := hl
      have hnot_both : ¬ (Configuration.Collinear H₀.edgeSet p i ∧
          Configuration.Collinear H₀.edgeSet p j) := by
        rintro ⟨⟨l₁, hpl₁, hil₁⟩, ⟨l₂, hpl₂, hjl₂⟩⟩
        have hpi : p ≠ i := fun h ↦ hp (h ▸ Sym2.mem_mk_left i j)
        have hpj : p ≠ j := fun h ↦ hp (h ▸ Sym2.mem_mk_right i j)
        have hadj_pi : H₀.Adj p i := by
          have hl₁' : l₁.1 = s(p, i) := Sym2.eq_of_ne_mem hpi hpl₁ hil₁
            (Sym2.mem_mk_left p i) (Sym2.mem_mk_right p i)
          exact (SimpleGraph.mem_edgeSet _).mp (hl₁' ▸ l₁.2)
        have hadj_pj : H₀.Adj p j := by
          have hl₂' : l₂.1 = s(p, j) := Sym2.eq_of_ne_mem hpj hpl₂ hjl₂
            (Sym2.mem_mk_left p j) (Sym2.mem_mk_right p j)
          exact (SimpleGraph.mem_edgeSet _).mp (hl₂' ▸ l₂.2)
        obtain ⟨c⟩ := hcol2
        have c1 := c.valid hadj_pi
        have c2 := c.valid hadj_pj
        have c3 := c.valid hij
        omega
      rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton]
      refine ⟨fun ⟨q₁, hq₁, hc₁⟩ ⟨q₂, hq₂, hc₂⟩ ↦ Subtype.ext ?_⟩
      change q₁ ∈ s(i, j) at hq₁
      change q₂ ∈ s(i, j) at hq₂
      rw [Sym2.mem_iff] at hq₁ hq₂
      rcases hq₁ with rfl | rfl <;> rcases hq₂ with rfl | rfl
      · rfl
      · exfalso; exact hnot_both ⟨hc₁, hc₂⟩
      · exfalso; exact hnot_both ⟨hc₂, hc₁⟩
      · rfl
  have hiso : Γ' ≃g lineGraph (Fin (d + 1)) H₀.edgeSet :=
    { toEquiv := e
      map_rel_iff' := fun {u v} ↦ by
        rw [lineGraph_adj]
        refine Iff.trans ?_ (hadj_iff u v).symm
        exact and_congr e.injective.ne_iff Iff.rfl }
  exact ⟨Fin (d + 1), H₀.edgeSet, memEdge, 1, 1, hgeom, ⟨hiso⟩⟩

/-- **Refutation of Proposition `prop:switching` at `n = 3, q = 2`**: every finite simple graph
`Γ'` cospectral with `Γ = lineGraph (Fin 4 → ZMod 2) (TStarLine K_n3)` is isomorphic to the line
graph of an incomplete `(s', 4, α')`-geometry (specifically a `5`-regular bipartite graph on `16`
vertices, with `s' = 1` and `α' = 1`). Thus no cospectral mate of `Γ` fails to be the line graph
of an incomplete `(s', 4, α')`-geometry. -/
theorem propSwitching_false_n3
    [DecidableEq (TStarLine K_n3)]
    [DecidableRel (lineGraph (Fin 4 → ZMod 2) (TStarLine K_n3)).Adj] :
    ∀ (W : Type u) [Fintype W] [DecidableEq W] (Γ' : SimpleGraph W) [DecidableRel Γ'.Adj],
      (lineGraph (Fin 4 → ZMod 2) (TStarLine K_n3)).AreCospectral Γ' →
        ∃ (P' L' : Type) (_ : Membership P' L') (s' α' : ℕ),
          IsIncompleteGeometry P' L' s' 4 α' ∧
            Nonempty (Γ' ≃g lineGraph P' L') := by
  intro W _ _ Γ' _ hcos
  let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let Γ₀ : SimpleGraph (Fin (Fintype.card W)) :=
    { Adj := fun i j ↦ Γ'.Adj (eW.symm i) (eW.symm j)
      symm := ⟨fun _ _ h ↦ Γ'.symm.symm _ _ h⟩
      loopless := ⟨fun i h ↦ Γ'.loopless.irrefl (eW.symm i) h⟩ }
  let _ : DecidableRel Γ₀.Adj := fun i j ↦
    inferInstanceAs (Decidable (Γ'.Adj (eW.symm i) (eW.symm j)))
  let eIso : Γ' ≃g Γ₀ :=
    { toEquiv := eW
      map_rel_iff' := fun {u v} ↦ by
        change Γ'.Adj (eW.symm (eW u)) (eW.symm (eW v)) ↔ Γ'.Adj u v
        simp only [Equiv.symm_apply_apply] }
  have hcos₀ : (lineGraph (Fin 4 → ZMod 2) (TStarLine K_n3)).AreCospectral Γ₀ :=
    hcos.trans eIso.areCospectral
  obtain ⟨hcardW, hregΓ', hconn, Ipos, _, _, x, hcardIpos, hlat, hx_span, hx2, hx_adj⟩ :=
    cospectral_K_n3_rootLattice_embedding Γ₀ hcos₀
  have hd15 : Module.finrank ℝ (EuclideanSpace ℝ Ipos) = 15 := by
    rw [finrank_euclideanSpace, hcardIpos]
  rcases hlat.reducible_or_ade (by rw [hd15]; norm_num) with
    hred | ⟨φ, hφ⟩ | ⟨_, φ, hφ⟩ | hE
  · exact absurd hred (not_reducible_of_embedding hconn hx_span hx2 hx_adj hlat)
  · obtain ⟨P', L', mem, s', α', hgeom, ⟨hiso⟩⟩ :=
      typeA_lineGraph_incompleteGeometry hcardW hregΓ' hx2 hx_adj hd15 φ hφ
    exact ⟨P', L', mem, s', α', hgeom, ⟨eIso.trans hiso⟩⟩
  · exact False.elim (typeD_not_exists_embedding hcardW hregΓ' hconn hx2 hx_adj hd15 φ hφ)
  · rw [hd15] at hE; omega

/-- Explicit negation of the un-repaired Proposition `prop:switching` (`main.tex`, lines 139–149)
for `n ≥ 2` (`3 ≤ Module.finrank F V`): the statement without the planarity / `n = 2` hypothesis is
false under standard Lean axioms, witnessed at `n = 3, q = 2` by `K_n3` and `K_line_n3`. -/
theorem propSwitching_unrepaired_refuted :
    ¬ (∀ {F V : Type} [Field F] [AddCommGroup V] [Module F V] [Finite F]
        (K_set : Set (ℙ F V)) {t α : ℕ}
        [IsIncompleteGeometry V (TStarLine K_set) (Nat.card F - 1) t α]
        [Fintype (TStarLine K_set)] [DecidableEq (TStarLine K_set)]
        [DecidableRel (lineGraph V (TStarLine K_set)).Adj],
        3 ≤ Module.finrank F V →
        Nat.card F * (α - 1) < t →
        ∀ (K_line : Projectivization.Subspace F V),
          Module.finrank F K_line.submodule = 2 →
          2 ≤ Nat.card ((K_line : Set (ℙ F V)) ∩ K_set : Set (ℙ F V)) →
          ∀ {Q₁ Q₂ : ℙ F V}, Q₁ ∈ K_set → Q₂ ∈ K_set → Q₁ ≠ Q₂ →
            Q₁ ∉ K_line → Q₂ ∉ K_line →
            (∃ R_pt : ℙ F V, R_pt ∈ K_line ∧
              R_pt ∈ Projectivization.Subspace.span {Q₁, Q₂}) →
            (∀ R_pt : ℙ F V, R_pt ∈ K_line →
              R_pt ∈ Projectivization.Subspace.span {Q₁, Q₂} → R_pt ∉ K_set) →
            ∃ (W : Type u) (_ : Fintype W) (_ : DecidableEq W)
              (Γ' : SimpleGraph W) (dΓ' : DecidableRel Γ'.Adj),
              @SimpleGraph.AreCospectral (TStarLine K_set) W _ _ _ _
                (lineGraph V (TStarLine K_set)) Γ' _ dΓ' ∧
              ∀ {P' L' : Type} [Membership P' L'] (s' α' : ℕ),
                [IsIncompleteGeometry P' L' s' t α'] → IsEmpty (Γ' ≃g lineGraph P' L')) := by
  classical
  intro hprop
  have hdimV : 3 ≤ Module.finrank (ZMod 2) (Fin 4 → ZMod 2) := by
    rw [Module.finrank_fin_fun]; decide
  have hcardF : Nat.card (ZMod 2) - 1 = 1 := by simp
  let instGeom : IsIncompleteGeometry (Fin 4 → ZMod 2) (TStarLine K_n3)
      (Nat.card (ZMod 2) - 1) 4 1 := by
    rw [hcardF]
    exact instIsIncompleteGeometry_n3
  obtain ⟨_, hKl_dim, hKl_card, Q₁, Q₂, hQ₁, hQ₂, hQne, hQ₁n, hQ₂n, ⟨R_pt, hRK, hRspan, _⟩,
      hspan⟩ := hypotheses_propSwitching_n3
  have ht' : Nat.card (ZMod 2) * (1 - 1) < 4 := by simp
  obtain ⟨W, instFW, instDecW, Γ', dΓ', hcos, hnon⟩ :=
    @hprop (ZMod 2) (Fin 4 → ZMod 2) _ _ _ _ K_n3 4 1 instGeom
      instFintypeTStarLineKn3 (Classical.decEq _) (Classical.decRel _) hdimV ht'
      K_line_n3 hKl_dim hKl_card Q₁ Q₂ hQ₁ hQ₂ hQne hQ₁n hQ₂n ⟨R_pt, hRK, hRspan⟩ hspan
  let _ : Fintype W := instFW
  let _ : DecidableEq W := instDecW
  let _ : DecidableRel Γ'.Adj := dΓ'
  obtain ⟨P', L', _, s', α', hgeom, ⟨hiso⟩⟩ := propSwitching_false_n3.{u} W Γ' hcos
  exact (hnon s' α').false hiso

end DisproofPropSwitching

end Papers.arxiv_2204_09355
end
