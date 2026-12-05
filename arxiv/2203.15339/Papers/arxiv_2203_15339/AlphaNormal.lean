module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang-Chao Wan, Yi Wang, Fu-Tao Hu,
   "Spectra of Weighted Uniform Hypertrees", arXiv:2203.15339, https://arxiv.org/abs/2203.15339,
   DOI: https://doi.org/10.37236/10942. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Papers.arxiv_2203_15339.AlphaNormalDefs

import Mathlib.Tactic.LinearCombination

/-!
# Full-Support Eigenvector Characterizations via Normality

Full-support eigenvector characterizations for weighted uniform hypergraphs and uniform hypertrees
via consistent and root-consistent `λ`-normality, together with the `K_4^(3)` cyclic monodromy
counterexample showing that consistent `λ`-normality alone does not suffice on uniform hypergraphs
with Berge cycles (`arXiv:2203.15339`, Section 3, proved under standard Lean axioms).

## Main declarations
- **General uniform hypergraph characterizations**:
  `isRootConsistentlyLambdaNormal_of_isEigenvector`,
  `isConsistentlyLambdaNormal_of_isEigenvector`,
  `exists_fullSupport_isEigenvector_iff_isRootConsistentlyLambdaNormal`.
- **Cyclic monodromy counterexample on `Fin 4`**: `completeThreeFinFour`, `cubeRootOmega`,
  `completeThreeFinFourWeighting`, `not_lemma_3_3_sufficiency_complete_three_fin_four`.
- **Unconditional hypertree characterizations**:
  `isRootConsistentlyLambdaNormal_of_isHypertree_of_isLambdaNormal`,
  `exists_fullSupport_isEigenvector_iff_isConsistentlyLambdaNormal`,
  `exists_fullSupport_isEigenvector_iff_isLambdaNormal`.

## Source correspondence
`main.tex`, Section 3,  (lines 479–538):
`isConsistentlyLambdaNormal_of_isEigenvector`,
`exists_fullSupport_isEigenvector_iff_isRootConsistentlyLambdaNormal`,
`not_lemma_3_3_sufficiency_complete_three_fin_four`,
`isRootConsistentlyLambdaNormal_of_isHypertree_of_isLambdaNormal`,
`exists_fullSupport_isEigenvector_iff_isConsistentlyLambdaNormal`,
`exists_fullSupport_isEigenvector_iff_isLambdaNormal`.

## Formalization Notes
- ** (`main.tex`, lines 479–538)**: On general
  connected `k`-uniform hypergraphs with Berge cycles, consistent `λ`-normality does not suffice
  for the existence of a full-support eigenvector for `λ`, because extracting `k`-th roots along
  paths (, lines 521–525) can introduce `k`-th-root-of-unity
  monodromy across non-tree hyperedges. On `completeThreeFinFour` (`K_4^(3)` on `Fin 4`) with
  vertex weights `0`, hyperedge `{1, 2, 3}` weighted by a primitive cube root `cubeRootOmega`, the
  remaining three hyperedges weighted by `1`, and `λ = 3`, all standing hypotheses hold and
  `B(v, e) = 1 / 3` witnesses consistent `3`-normality, while `3` admits no full-support
  eigenvector (`not_lemma_3_3_sufficiency_complete_three_fin_four`). On general `k`-uniform
  hypergraphs, full-support eigenvectors are characterized sharply by
  `IsRootConsistentlyLambdaNormal`; on `k`-uniform hypertrees over an algebraically closed field,
  sufficiency holds unconditionally
  (`exists_fullSupport_isEigenvector_iff_isConsistentlyLambdaNormal`,
  `exists_fullSupport_isEigenvector_iff_isLambdaNormal`).
-/

public section
open scoped Finset

namespace Papers.arxiv_2203_15339

open Hypergraph

section EigenvectorCharacterization
variable {V R : Type*} [Field R] [CharZero R] {H : Hypergraph V} {k : ℕ}

/-- Every full-support eigenvector `x` of `weightedAdjTensor H k w` for an eigenvalue `lam`
avoiding all vertex weights witnesses root-consistent `λ`-normality of `(H, w)`. -/
theorem isRootConsistentlyLambdaNormal_of_isEigenvector (hk : 1 ≤ k) [Fintype V(H)]
    (hu : H.IsUniform k) {w : Weighting V R} (hw_edge : ∀ e ∈ E(H), w.edge e ≠ 0) {lam : R}
    (hlam : ∀ v ∈ V(H), lam ≠ w.vertex v) {x : V(H) → R} (hx_nz : ∀ v : V(H), x v ≠ 0)
    (hx : (weightedAdjTensor H k w).IsEigenvector lam x) :
    IsRootConsistentlyLambdaNormal H k w lam := by
  classical
  let B : Matrix V(H) E(H) R := fun v e ↦ if v.1 ∈ e.1 then
    (w.edge e.1 * ∏ u ∈ vertFinsetOf H e.1, x u) / ((lam - w.vertex v.1) * x v ^ k) else 0
  have hprod_nz : ∀ e : E(H), (∏ u ∈ vertFinsetOf H e.1, x u) ≠ 0 :=
    fun _ ↦ Finset.prod_ne_zero_iff.mpr fun u _ ↦ hx_nz u
  have hden_nz : ∀ v : V(H), (lam - w.vertex v.1) * x v ^ k ≠ 0 :=
    fun v ↦ mul_ne_zero (sub_ne_zero.mpr (hlam v.1 v.2)) (pow_ne_zero k (hx_nz v))
  have hpow_pred : ∀ v : V(H), x v ^ (k - 1) * x v = x v ^ k := fun v ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [Nat.add_sub_cancel, pow_succ]
  have hx_eq := ((isEigenvector_weightedAdjTensor_iff hk hu w lam x).mp hx).2
  rw [isRootConsistentlyLambdaNormal_iff]
  refine ⟨B, isRootConsistentlyLambdaNormalWith_iff.mpr
    ⟨isLambdaNormalWith_iff_finset.mpr ⟨fun _ v _ ↦ hlam v.1 v.2,
      isWeightedIncidenceMatrix_iff.mpr fun v e ↦ ?_, fun v ↦ ?_, fun e ↦ ?_⟩,
      x, hx_nz, fun e v hve ↦ ?_⟩⟩
  · dsimp only [B]; split_ifs with hve
    · exact iff_of_true (div_ne_zero (mul_ne_zero (hw_edge e.1 e.2) (hprod_nz e)) (hden_nz v)) hve
    · exact iff_of_false (by simp) hve
  · have hsum_attach :
        (∑ e ∈ (incEdgesFinset H v.1).attach, B v ⟨e.1, (mem_incEdgesFinset.mp e.2).1⟩) =
          (∑ e ∈ incEdgesFinset H v.1, w.edge e * ∏ u ∈ vertFinsetOf H e, x u) /
            ((lam - w.vertex v.1) * x v ^ k) := by
      rw [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_attach (incEdgesFinset H v.1)]
      exact Finset.sum_congr rfl fun e _ ↦ by
        simp [B, (mem_incEdgesFinset.mp e.2).2, div_eq_mul_inv]
    have hnum : (∑ e ∈ incEdgesFinset H v.1, w.edge e * ∏ u ∈ vertFinsetOf H e, x u) =
        (lam - w.vertex v.1) * x v ^ k := by
      calc (∑ e ∈ incEdgesFinset H v.1, w.edge e * ∏ u ∈ vertFinsetOf H e, x u)
          = ∑ e ∈ incEdgesFinset H v.1,
              (w.edge e * ∏ u ∈ vertFinsetOf H (e \ {v.1}), x u) * x v :=
            Finset.sum_congr rfl fun e he ↦ by
              rw [← mul_prod_vertFinsetOf_sdiff_singleton (mem_incEdgesFinset.mp he).2 x]; ring
        _ = (lam - w.vertex v.1) * x v ^ (k - 1) * x v := by rw [← Finset.sum_mul, ← hx_eq v]
        _ = (lam - w.vertex v.1) * x v ^ k := by rw [mul_assoc, hpow_pred v]
    rw [hsum_attach, hnum, div_self (hden_nz v)]
  · set P : R := ∏ u ∈ vertFinsetOf H e.1, x u
    have hcongr : ∀ v ∈ vertFinsetOf H e.1,
        B v e = (w.edge e.1 / (lam - w.vertex v.1)) * (P / x v ^ k) := fun v hv ↦ by
      dsimp only [B]
      rw [ite_eq_left_iff.mpr fun h ↦ (h (mem_vertFinsetOf.mp hv)).elim, div_mul_div_comm]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_mul_distrib]
    suffices hcancel : (∏ v ∈ vertFinsetOf H e.1, P / x v ^ k) = 1 by rw [hcancel, mul_one]
    rw [Finset.prod_div_distrib, Finset.prod_const, card_vertFinsetOf_of_isUniform hu e.2,
      Finset.prod_pow]
    exact div_self (pow_ne_zero k (hprod_nz e))
  · rw [finprod_mem_eq_prod_vertFinsetOf H e.1]
    dsimp only [B]
    rw [ite_eq_left_iff.mpr fun h ↦ (h hve).elim, mul_assoc, div_mul_cancel₀ _ (hden_nz v)]

/-- If `x` is a full-support eigenvector of `weightedAdjTensor H k w` for an eigenvalue `lam`
avoiding all vertex weights on a `k`-uniform hypergraph (`1 ≤ k`) with nonzero edge weights, then
`(H, w)` is consistently `λ`-normal. -/
theorem isConsistentlyLambdaNormal_of_isEigenvector (hk : 1 ≤ k) [Fintype V(H)]
    (hu : H.IsUniform k) {w : Weighting V R} (hw_edge : ∀ e ∈ E(H), w.edge e ≠ 0) {lam : R}
    (hlam : ∀ v ∈ V(H), lam ≠ w.vertex v) {x : V(H) → R} (hx_nz : ∀ v : V(H), x v ≠ 0)
    (hx : (weightedAdjTensor H k w).IsEigenvector lam x) :
    IsConsistentlyLambdaNormal H w lam :=
  (isRootConsistentlyLambdaNormal_of_isEigenvector hk hu hw_edge hlam hx_nz
    hx).isConsistentlyLambdaNormal

/-- On any nonempty finite `k`-uniform hypergraph (`1 ≤ k`) with nonzero hyperedge weights and
`lam ≠ w.vertex v` on `V(H)`, `weightedAdjTensor H k w` admits a full-support eigenvector for
`lam` if and only if `(H, w)` is root-consistently `λ`-normal of order `k`. -/
theorem exists_fullSupport_isEigenvector_iff_isRootConsistentlyLambdaNormal (hk : 1 ≤ k)
    [Fintype V(H)] (hu : H.IsUniform k) (hne : V(H).Nonempty) {w : Weighting V R}
    (hw_edge : ∀ e ∈ E(H), w.edge e ≠ 0) {lam : R} (hlam : ∀ v ∈ V(H), lam ≠ w.vertex v) :
    (∃ x : V(H) → R, (∀ v : V(H), x v ≠ 0) ∧ (weightedAdjTensor H k w).IsEigenvector lam x) ↔
      IsRootConsistentlyLambdaNormal H k w lam := by
  refine ⟨fun ⟨x, hx_nz, hx⟩ ↦
    isRootConsistentlyLambdaNormal_of_isEigenvector hk hu hw_edge hlam hx_nz hx, ?_⟩
  rw [isRootConsistentlyLambdaNormal_iff]
  rintro ⟨B, hBroot⟩
  rcases isRootConsistentlyLambdaNormalWith_iff.mp hBroot with ⟨hB, y, hy_nz, hy_eq⟩
  obtain ⟨v₀, hv₀⟩ := hne
  have hy_ne_zero : y ≠ 0 := fun h0 ↦ hy_nz ⟨v₀, hv₀⟩ (congrFun h0 ⟨v₀, hv₀⟩)
  refine ⟨y, hy_nz, (isEigenvector_weightedAdjTensor_iff hk hu w lam y).mpr ⟨hy_ne_zero,
    fun v ↦ mul_right_cancel₀ (hy_nz v) ?_⟩⟩
  have hrow := (isLambdaNormalWith_iff_finset.mp hB).2.2.1 v
  have hpow_pred : y v ^ (k - 1) * y v = y v ^ k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [Nat.add_sub_cancel, pow_succ]
  calc (lam - w.vertex v.1) * y v ^ (k - 1) * y v
      = (∑ e ∈ (incEdgesFinset H v.1).attach, B v ⟨e.1, (mem_incEdgesFinset.mp e.2).1⟩) *
          ((lam - w.vertex v.1) * y v ^ k) := by rw [mul_assoc, hpow_pred, hrow, one_mul]
    _ = ∑ e ∈ (incEdgesFinset H v.1).attach,
          B v ⟨e.1, (mem_incEdgesFinset.mp e.2).1⟩ * (lam - w.vertex v.1) * y v ^ k := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ e ∈ (incEdgesFinset H v.1).attach, w.edge e.1 * ∏ u ∈ vertFinsetOf H e.1, y u := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        have h := hy_eq ⟨e.1, (mem_incEdgesFinset.mp e.2).1⟩ v (mem_incEdgesFinset.mp e.2).2
        rw [finprod_mem_eq_prod_vertFinsetOf H e.1] at h; exact h.symm
    _ = ∑ e ∈ incEdgesFinset H v.1, w.edge e * ∏ u ∈ vertFinsetOf H e, y u :=
        Finset.sum_attach (incEdgesFinset H v.1) (fun e ↦ w.edge e * ∏ u ∈ vertFinsetOf H e, y u)
    _ = (∑ e ∈ incEdgesFinset H v.1, w.edge e * ∏ u ∈ vertFinsetOf H (e \ {v.1}), y u) * y v := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [← mul_prod_vertFinsetOf_sdiff_singleton (mem_incEdgesFinset.mp he).2 y]; ring

end EigenvectorCharacterization

section CyclicCounterexample

/-- The complete `3`-uniform hypergraph `K_4^(3)` on `Fin 4`. -/
def completeThreeFinFour : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {e : Set (Fin 4) | e.ncard = 3}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma completeThreeFinFour_def :
    completeThreeFinFour =
      ⟨Set.univ, {e : Set (Fin 4) | e.ncard = 3}, fun _ _ ↦ Set.subset_univ _⟩ := by rfl

@[simp, grind =] theorem completeThreeFinFour_vertexSet :
    V(completeThreeFinFour) = Set.univ := by rfl

/-- Canonical `Fintype` instance on `V(completeThreeFinFour)`. -/
local instance instFintypeCompleteThreeFinFour : Fintype V(completeThreeFinFour) :=
  Fintype.ofEquiv (Fin 4)
    ((Equiv.Set.univ (Fin 4)).symm.trans (Set.equivOfEq completeThreeFinFour_vertexSet).symm)

@[simp, grind =] theorem mem_completeThreeFinFour_edgeSet_iff {e : Set (Fin 4)} :
    e ∈ E(completeThreeFinFour) ↔ e.ncard = 3 := by rfl

/-- The primitive complex cube root of unity `ω = (-1 + i √3) / 2`. -/
noncomputable def cubeRootOmega : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2

lemma cubeRootOmega_def : cubeRootOmega = (-1 + Complex.I * Real.sqrt 3) / 2 := by rfl

/-- `cubeRootOmega` satisfies the cyclotomic relation `ω ^ 2 + ω + 1 = 0`. -/
theorem cubeRootOmega_sq_add_add_one : cubeRootOmega ^ 2 + cubeRootOmega + 1 = 0 := by
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  rw [cubeRootOmega_def]
  linear_combination ((Real.sqrt 3 : ℂ) ^ 2 / 4) * Complex.I_sq + (-1 / 4 : ℂ) * hs

/-- `cubeRootOmega` is a cube root of unity: `ω ^ 3 = 1`. -/
theorem cubeRootOmega_pow_three : cubeRootOmega ^ 3 = 1 := by
  linear_combination (cubeRootOmega - 1) * cubeRootOmega_sq_add_add_one

/-- `cubeRootOmega` is distinct from `1`. -/
theorem cubeRootOmega_ne_one : cubeRootOmega ≠ 1 := fun h ↦ by
  have h0 := cubeRootOmega_sq_add_add_one; rw [h] at h0; norm_num at h0

/-- `cubeRootOmega` is nonzero. -/
theorem cubeRootOmega_ne_zero : cubeRootOmega ≠ 0 := fun h ↦ by
  have h1 := cubeRootOmega_pow_three; rw [h] at h1; norm_num at h1

/-- Complex weighting on `Fin 4`: vertex weight `0`, edge weight `cubeRootOmega` on `{1, 2, 3}`,
and `1` elsewhere. -/
noncomputable def completeThreeFinFourWeighting : Weighting (Fin 4) ℂ :=
  ⟨fun _ ↦ 0,
   fun e ↦ by classical exact if e = ({1, 2, 3} : Set (Fin 4)) then cubeRootOmega else 1⟩

lemma completeThreeFinFourWeighting_def : completeThreeFinFourWeighting =
    ⟨fun _ ↦ 0,
     fun e ↦ by classical exact if e = ({1, 2, 3} : Set (Fin 4)) then cubeRootOmega else 1⟩ := by
  rfl

@[simp, grind =] theorem completeThreeFinFourWeighting_vertex (v : Fin 4) :
    completeThreeFinFourWeighting.vertex v = 0 := by rfl

@[simp, grind =] theorem completeThreeFinFourWeighting_edge (e : Set (Fin 4)) :
    completeThreeFinFourWeighting.edge e =
      (by classical exact if e = ({1, 2, 3} : Set (Fin 4)) then cubeRootOmega else 1) := by rfl

private def omitVertEdge (u : Fin 4) : Set (Fin 4) := ({u} : Set (Fin 4))ᶜ
private lemma omitVertEdge_inj : Function.Injective omitVertEdge := fun _ _ h ↦
  Set.singleton_injective (compl_inj_iff.mp h)

private lemma mem_completeThreeFinFour_iff_omitVertEdge {e : Set (Fin 4)} :
    e ∈ E(completeThreeFinFour) ↔ ∃ u : Fin 4, e = omitVertEdge u := by
  rw [mem_completeThreeFinFour_edgeSet_iff]
  have hu := Set.ncard_union_eq (disjoint_compl_right (a := e)) (Set.toFinite e) (Set.toFinite eᶜ)
  rw [Set.union_compl_self] at hu; have huniv : (Set.univ : Set (Fin 4)).ncard = 4 := by simp
  rw [show (e.ncard = 3 ↔ eᶜ.ncard = 1) by omega, Set.ncard_eq_one]
  exact exists_congr fun _ ↦ ⟨fun h ↦ compl_inj_iff.mp (by simpa [omitVertEdge] using h),
    fun h ↦ by simp [h, omitVertEdge]⟩

private lemma omitVertEdge_zero_eq : omitVertEdge 0 = ({1, 2, 3} : Set (Fin 4)) := by
  ext x; fin_cases x <;> simp [omitVertEdge]

private lemma isUniform_completeThreeFinFour : completeThreeFinFour.IsUniform 3 :=
  fun e he ↦ ⟨Set.toFinite e, mem_completeThreeFinFour_edgeSet_iff.mp he⟩

private lemma isConnected_completeThreeFinFour : completeThreeFinFour.IsConnected := by
  have hmem0 : (0 : Fin 4) ∈ V(completeThreeFinFour) := by simp
  refine ⟨⟨0, hmem0⟩, fun u _ v _ ↦ ?_⟩
  have he₃ : omitVertEdge 3 ∈ E(completeThreeFinFour) :=
    mem_completeThreeFinFour_iff_omitVertEdge.mpr ⟨3, rfl⟩
  have he₂ : omitVertEdge 2 ∈ E(completeThreeFinFour) :=
    mem_completeThreeFinFour_iff_omitVertEdge.mpr ⟨2, rfl⟩
  have h0 : ∀ x : Fin 4, completeThreeFinFour.VertReachable 0 x := fun x ↦ by
    fin_cases x
    exacts [VertReachable.refl hmem0,
      VertReachable.of_mem_edgeSet he₃ (by simp [omitVertEdge]) (by simp [omitVertEdge]),
      VertReachable.of_mem_edgeSet he₃ (by simp [omitVertEdge]) (by simp [omitVertEdge]),
      VertReachable.of_mem_edgeSet he₂ (by simp [omitVertEdge]) (by simp [omitVertEdge])]
  exact (h0 u).symm.trans (h0 v)

private lemma incEdgesFinset_completeThreeFinFour (v : Fin 4) :
    incEdgesFinset completeThreeFinFour v = (Finset.univ.erase v).image omitVertEdge := by
  ext e; rw [mem_incEdgesFinset, mem_completeThreeFinFour_iff_omitVertEdge, Finset.mem_image]
  exact ⟨fun ⟨⟨u, he⟩, hve⟩ ↦ ⟨u, Finset.mem_erase.mpr
      ⟨Ne.symm (by simpa [he, omitVertEdge] using hve), Finset.mem_univ u⟩, he.symm⟩,
    fun ⟨u, hu, he⟩ ↦ ⟨⟨u, he.symm⟩,
      by simpa [← he, omitVertEdge, eq_comm] using (Finset.mem_erase.mp hu).1⟩⟩

private lemma isConsistentlyLambdaNormal_completeThreeFinFour :
    IsConsistentlyLambdaNormal completeThreeFinFour completeThreeFinFourWeighting 3 := by
  classical
  let H := completeThreeFinFour; let w := completeThreeFinFourWeighting
  let B : Matrix V(H) E(H) ℂ := fun v e ↦ if v.1 ∈ e.1 then (1 / 3 : ℂ) else 0
  rw [isConsistentlyLambdaNormal_iff]
  refine ⟨B, isConsistentlyLambdaNormalWith_iff.mpr
    ⟨isLambdaNormalWith_iff_finset.mpr ⟨fun _ _ _ ↦ by norm_num [w],
      isWeightedIncidenceMatrix_iff.mpr fun v e ↦ by
        dsimp only [B]; split_ifs with hve <;> simp [hve],
      fun v ↦ ?_, fun e ↦ ?_⟩, ?_⟩⟩
  · rw [Finset.sum_congr rfl fun e _ ↦
        (by simp [B, (mem_incEdgesFinset.mp e.2).2] : B v ⟨e.1, _⟩ = (1 / 3 : ℂ)),
      Finset.sum_const, Finset.card_attach, incEdgesFinset_completeThreeFinFour,
      Finset.card_image_of_injective _ omitVertEdge_inj,
      Finset.card_erase_of_mem (Finset.mem_univ v.1)]
    norm_num [show #(Finset.univ : Finset (Fin 4)) = 4 from rfl]
  · have hw3 : w.edge e.1 ^ 3 = 1 := by
      simp only [w, completeThreeFinFourWeighting_edge]
      split_ifs <;> [exact cubeRootOmega_pow_three; norm_num]
    rw [Finset.prod_congr rfl fun v hv ↦ (by simp [B, mem_vertFinsetOf.mp hv] : B v e = 1 / 3),
      Finset.prod_const, Finset.prod_congr rfl fun v _ ↦
        (by simp [w] : w.edge e.1 / (3 - w.vertex v.1) = w.edge e.1 / 3),
      Finset.prod_const, card_vertFinsetOf_of_isUniform isUniform_completeThreeFinFour e.2,
      div_pow (w.edge e.1), hw3]; norm_num
  · suffices hwalk : ∀ {u v : Fin 4} (p : H.Walk u v), walkRatio H w 3 B p = 1 from
      fun _ c _ ↦ hwalk c
    intro _ _ p; induction p with
    | nil _ => simp
    | cons _ _ hv₀ hv₁ _ _ ih =>
      rw [walkRatio_cons, ih]; dsimp only [B, w]
      rw [ite_eq_left_iff.mpr fun h ↦ (h hv₀).elim, ite_eq_left_iff.mpr fun h ↦ (h hv₁).elim]
      norm_num [completeThreeFinFourWeighting_vertex]

private lemma no_cubic_omega_two_eq {t s : ℂ} (hts : t ≠ s) (he0 : t * t + t * s + t * s = 3)
    (het : 3 * t ^ 2 = cubeRootOmega * t * s + t + s)
    (hes : 3 * s ^ 2 = cubeRootOmega * t * t + t + t) : False := by
  have hd : 3 * (t + s) + cubeRootOmega * t + 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination het - hes :
      (t - s) * (3 * (t + s) + cubeRootOmega * t + 1) = 0)).resolve_left (sub_ne_zero.mpr hts)
  have h2w : 2 * cubeRootOmega * t ^ 2 = -(3 * t ^ 2 + 2 * t + 9) := by
    linear_combination 2 * t * hd - 3 * he0
  have hf1 : 9 * t ^ 4 - 4 * t ^ 3 + 27 = 0 := by
    linear_combination 3 * (t ^ 2 - 2 * t * s - 3) * he0 + 4 * t ^ 2 * hes + 2 * t ^ 2 * h2w
  have hf2 : 7 * t ^ 4 + 8 * t ^ 3 + 40 * t ^ 2 + 36 * t + 81 = 0 := by
    linear_combination 4 * t ^ 4 * cubeRootOmega_sq_add_add_one -
      (2 * cubeRootOmega * t ^ 2 - t ^ 2 - 2 * t - 9) * h2w
  exact absurd (show (2132676 : ℂ) = 0 by
    linear_combination (-3767 - 16245 * t - 396 * t ^ 2 - 5369 * t ^ 3) * hf1 +
      (27585 - 6845 * t - 10448 * t ^ 2 + 6903 * t ^ 3) * hf2) (by norm_num)

private lemma no_cubic_omega_system {a b c : ℂ} (he0 : a * b + a * c + b * c = 3)
    (he1 : 3 * a ^ 2 = cubeRootOmega * b * c + b + c)
    (he2 : 3 * b ^ 2 = cubeRootOmega * a * c + a + c)
    (he3 : 3 * c ^ 2 = cubeRootOmega * a * b + a + b) : False := by
  by_cases hab : a = b
  · subst hab; by_cases hac : a = c
    · subst hac
      have ha2 : a ^ 2 = 1 := by linear_combination (1 / 3 : ℂ) * he0
      have h2a : 2 * a = 3 - cubeRootOmega := by linear_combination (3 - cubeRootOmega) * ha2 - he1
      have hw1 : 7 * cubeRootOmega - 4 = 0 := by
        linear_combination
          cubeRootOmega_sq_add_add_one - 4 * ha2 + (2 * a + 3 - cubeRootOmega) * h2a
      exact absurd (show (93 : ℂ) = 0 by
        linear_combination 49 * cubeRootOmega_sq_add_add_one - (7 * cubeRootOmega + 11) * hw1)
        (by norm_num)
    · exact no_cubic_omega_two_eq hac he0 he1 he3
  · by_cases hac : a = c
    · subst hac; exact no_cubic_omega_two_eq hab (by linear_combination he0)
        (by linear_combination he1) (by linear_combination he2)
    · by_cases hbc : b = c
      · subst hbc; exact no_cubic_omega_two_eq (Ne.symm hab) (by linear_combination he0)
          (by linear_combination he2) (by linear_combination he1)
      · have hd12 : 3 * (a + b) + cubeRootOmega * c + 1 = 0 :=
          (mul_eq_zero.mp (by linear_combination he1 - he2 :
            (a - b) * (3 * (a + b) + cubeRootOmega * c + 1) = 0)).resolve_left (sub_ne_zero.mpr hab)
        have hd13 : 3 * (a + c) + cubeRootOmega * b + 1 = 0 :=
          (mul_eq_zero.mp (by linear_combination he1 - he3 :
            (a - c) * (3 * (a + c) + cubeRootOmega * b + 1) = 0)).resolve_left (sub_ne_zero.mpr hac)
        have hw3 : 3 - cubeRootOmega = 0 :=
          (mul_eq_zero.mp (by linear_combination hd12 - hd13 :
            (3 - cubeRootOmega) * (b - c) = 0)).resolve_right (sub_ne_zero.mpr hbc)
        exact absurd (show (13 : ℂ) = 0 by
          linear_combination cubeRootOmega_sq_add_add_one + (cubeRootOmega + 4) * hw3) (by norm_num)

private def finFourVert (z : Fin 4) : V(completeThreeFinFour) := ⟨z, by simp⟩

private lemma prod_sdiff_omitVertEdge (x : V(completeThreeFinFour) → ℂ) {u v p q : Fin 4}
    (hpq : p ≠ q) (heq_mem : ∀ z : Fin 4, (z ≠ u ∧ z ≠ v) ↔ (z = p ∨ z = q)) :
    (∏ z ∈ vertFinsetOf completeThreeFinFour (omitVertEdge u \ {v}), x z) =
      x (finFourVert p) * x (finFourVert q) := by
  have hset : vertFinsetOf completeThreeFinFour (omitVertEdge u \ {v}) =
      {finFourVert p, finFourVert q} := by
    ext ⟨z, _⟩; simp only [mem_vertFinsetOf, Set.mem_sdiff, Set.mem_singleton_iff, omitVertEdge,
      Set.mem_compl_iff, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, finFourVert]
    exact heq_mem z
  exact (congrArg (fun s ↦ ∏ z ∈ s, x z) hset).trans
    (Finset.prod_pair fun h ↦ hpq (congrArg Subtype.val h))

private lemma eig_eq_fin4 {x : V(completeThreeFinFour) → ℂ}
    (heq : ∀ v : V(completeThreeFinFour),
      (3 - completeThreeFinFourWeighting.vertex v.1) * x v ^ (3 - 1) =
        ∑ e ∈ incEdgesFinset completeThreeFinFour v.1,
          completeThreeFinFourWeighting.edge e *
            ∏ u ∈ vertFinsetOf completeThreeFinFour (e \ {v.1}), x u)
    (i u₁ u₂ u₃ : Fin 4) (herase : Finset.univ.erase i = {u₁, u₂, u₃} := by decide)
    (h123 : u₁ ∉ ({u₂, u₃} : Finset (Fin 4)) := by decide) (h23 : u₂ ≠ u₃ := by decide)
    (h13 : u₁ ≠ u₃ := by decide) (h12 : u₁ ≠ u₂ := by decide)
    (hm₁ : ∀ z : Fin 4, (z ≠ u₁ ∧ z ≠ i) ↔ (z = u₂ ∨ z = u₃) := by decide)
    (hm₂ : ∀ z : Fin 4, (z ≠ u₂ ∧ z ≠ i) ↔ (z = u₁ ∨ z = u₃) := by decide)
    (hm₃ : ∀ z : Fin 4, (z ≠ u₃ ∧ z ≠ i) ↔ (z = u₁ ∨ z = u₂) := by decide) :
    3 * x (finFourVert i) ^ 2 =
      (if u₁ = 0 then cubeRootOmega else 1) * (x (finFourVert u₂) * x (finFourVert u₃)) +
        ((if u₂ = 0 then cubeRootOmega else 1) * (x (finFourVert u₁) * x (finFourVert u₃)) +
          (if u₃ = 0 then cubeRootOmega else 1) * (x (finFourVert u₁) * x (finFourVert u₂))) := by
  have hw_omit : ∀ u : Fin 4, completeThreeFinFourWeighting.edge (omitVertEdge u) =
      if u = 0 then cubeRootOmega else 1 := fun u ↦ by
    classical rw [completeThreeFinFourWeighting_edge, ← omitVertEdge_zero_eq]
    simp [omitVertEdge_inj.eq_iff]
  have hi := heq (finFourVert i)
  simp only [completeThreeFinFourWeighting_vertex, sub_zero, finFourVert] at hi
  change 3 * x (finFourVert i) ^ 2 = _ at hi
  rw [hi, incEdgesFinset_completeThreeFinFour,
    Finset.sum_image (fun _ _ _ _ h ↦ omitVertEdge_inj h),
    Finset.sum_congr rfl fun u _ ↦ by rw [hw_omit u], herase, Finset.sum_insert h123,
    Finset.sum_pair h23, prod_sdiff_omitVertEdge x h23 hm₁, prod_sdiff_omitVertEdge x h13 hm₂,
    prod_sdiff_omitVertEdge x h12 hm₃]

/-- Counterexample showing that consistent `λ`-normality does not suffice for full-support
eigenvectors on cyclic uniform hypergraphs: the complete `3`-uniform hypergraph
`completeThreeFinFour` (`K_4^(3)` on `Fin 4`) equipped with `completeThreeFinFourWeighting` and
`lam = 3` is connected and `3`-uniform, has nonzero edge weights, avoids all vertex weights, and is
consistently `3`-normal, yet admits no full-support eigenvector for `3`. -/
theorem not_lemma_3_3_sufficiency_complete_three_fin_four :
    completeThreeFinFour.IsConnected ∧
      completeThreeFinFour.IsUniform 3 ∧
      (∀ e ∈ E(completeThreeFinFour), completeThreeFinFourWeighting.edge e ≠ 0) ∧
      (∀ v ∈ V(completeThreeFinFour), (3 : ℂ) ≠ completeThreeFinFourWeighting.vertex v) ∧
      IsConsistentlyLambdaNormal completeThreeFinFour completeThreeFinFourWeighting 3 ∧
      ¬ ∃ x : V(completeThreeFinFour) → ℂ,
        (∀ v, x v ≠ 0) ∧
          (weightedAdjTensor completeThreeFinFour 3 completeThreeFinFourWeighting).IsEigenvector
            3 x := by
  refine ⟨isConnected_completeThreeFinFour, isUniform_completeThreeFinFour,
    fun e _ ↦ by simp only [completeThreeFinFourWeighting_edge]; split_ifs <;>
      [exact cubeRootOmega_ne_zero; exact one_ne_zero],
    fun _ _ ↦ by norm_num, isConsistentlyLambdaNormal_completeThreeFinFour, ?_⟩
  rintro ⟨x, hx_nz, hx⟩
  have heq := ((isEigenvector_weightedAdjTensor_iff (by decide)
    isUniform_completeThreeFinFour completeThreeFinFourWeighting 3 x).mp hx).2
  have hx0 : x (finFourVert 0) ≠ 0 := hx_nz _
  have hx0_sq : x (finFourVert 0) ^ 2 ≠ 0 := pow_ne_zero 2 hx0
  let a : ℂ := x (finFourVert 1) / x (finFourVert 0)
  let b : ℂ := x (finFourVert 2) / x (finFourVert 0)
  let c : ℂ := x (finFourVert 3) / x (finFourVert 0)
  have hxa : x (finFourVert 1) = a * x (finFourVert 0) := (div_mul_cancel₀ _ hx0).symm
  have hxb : x (finFourVert 2) = b * x (finFourVert 0) := (div_mul_cancel₀ _ hx0).symm
  have hxc : x (finFourVert 3) = c * x (finFourVert 0) := (div_mul_cancel₀ _ hx0).symm
  have h0 := eig_eq_fin4 heq 0 1 2 3; have h1 := eig_eq_fin4 heq 1 0 2 3
  have h2 := eig_eq_fin4 heq 2 0 1 3; have h3 := eig_eq_fin4 heq 3 0 1 2
  simp only [show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
    show (3 : Fin 4) ≠ 0 by decide, ↓reduceIte, one_mul] at h0 h1 h2 h3
  rw [hxa, hxb, hxc] at h0 h1 h2 h3
  have he0 : a * b + a * c + b * c = 3 := mul_right_cancel₀ hx0_sq (by linear_combination -h0)
  have he1 : 3 * a ^ 2 = cubeRootOmega * b * c + b + c :=
    mul_right_cancel₀ hx0_sq (by linear_combination h1)
  have he2 : 3 * b ^ 2 = cubeRootOmega * a * c + a + c :=
    mul_right_cancel₀ hx0_sq (by linear_combination h2)
  have he3 : 3 * c ^ 2 = cubeRootOmega * a * b + a + b :=
    mul_right_cancel₀ hx0_sq (by linear_combination h3)
  exact no_cubic_omega_system he0 he1 he2 he3

end CyclicCounterexample

section HypertreeSufficiency
variable {V R : Type*} {T : Hypergraph V}

private lemma vertReachable_deleteEdge_of_notMem_edges {e : Set V} :
    ∀ {a b : V} (q : T.Walk a b), e ∉ q.edges →
      (T.deleteEdge e).VertReachable a b ∧ ∀ z ∈ q.vertices, (T.deleteEdge e).VertReachable a z
  | _, _, .nil ha, _ => ⟨VertReachable.refl (H := T.deleteEdge e) ha, fun z hz ↦ by
      rw [Walk.vertices_nil, List.mem_singleton] at hz
      subst hz; exact VertReachable.refl (H := T.deleteEdge e) ha⟩
  | a, _, .cons (v := c) f hf ha hc _ r, hnot => by
    have step : (T.deleteEdge e).VertReachable a c := VertReachable.of_mem_edgeSet
      (H := T.deleteEdge e) ⟨hf, fun h ↦ hnot (h ▸ List.mem_cons_self)⟩ ha hc
    obtain ⟨hr_end, hr_vert⟩ := vertReachable_deleteEdge_of_notMem_edges r
      (fun hm ↦ hnot (List.mem_cons_of_mem _ hm))
    exact ⟨step.trans hr_end, fun z hz ↦ (List.mem_cons.mp hz).elim
      (fun h ↦ h ▸ (VertReachable.refl (H := T.deleteEdge e)
        (T.mem_vertexSet_of_mem_edgeSet hf ha) : (T.deleteEdge e).VertReachable a a))
      (fun hz' ↦ step.trans (hr_vert z hz'))⟩

private lemma existsUnique_parent_of_edge (hT : T.IsHypertree) {v₀ : V} (hv₀ : v₀ ∈ V(T))
    (e : E(T)) : ∃! p : V(T), p.1 ∈ e.1 ∧ (T.deleteEdge e.1).VertReachable v₀ p.1 := by
  obtain ⟨p₀, hp₀_e, hp₀_comp⟩ :
      (T.deleteEdge e.1).componentOf v₀ ∈ (T.deleteEdge e.1).componentOf '' e.1 :=
    (hT.deleteEdge_components_eq_image e.2).1 ▸ (T.deleteEdge e.1).componentOf_mem_components hv₀
  have hp₀_V : p₀ ∈ V(T) := T.mem_vertexSet_of_mem_edgeSet e.2 hp₀_e
  have hr₀ : (T.deleteEdge e.1).VertReachable v₀ p₀ :=
    ((T.deleteEdge e.1).componentOf_eq_componentOf_iff hp₀_V).mp hp₀_comp |>.symm
  exact ⟨⟨p₀, hp₀_V⟩, ⟨hp₀_e, hr₀⟩, fun q ⟨hq_e, hrq⟩ ↦ Subtype.ext (by_contra fun hne ↦
    hT.isAcyclic.not_vertReachable_deleteEdge_of_mem e.2 hq_e hp₀_e hne (hrq.symm.trans hr₀))⟩

private lemma isPath_append_single_of_child (hT : T.IsHypertree) {v₀ : V} {e : E(T)} {p u : V(T)}
    (hp : p.1 ∈ e.1) (hrp : (T.deleteEdge e.1).VertReachable v₀ p.1) (hu : u.1 ∈ e.1)
    (hpu : p ≠ u) {w₁ : T.Walk v₀ p.1} (hw₁ : w₁.IsPath) :
    (w₁.append (Walk.single e.1 e.2 hp hu (Subtype.coe_ne_coe.mpr hpu))).IsPath := by
  have he_not : e.1 ∉ w₁.edges :=
    (hT.mem_edges_iff_not_vertReachable_deleteEdge hw₁).not.mpr (not_not.mpr hrp)
  have hu_not : u.1 ∉ w₁.vertices := fun hu_mem ↦
    hT.isAcyclic.not_vertReachable_deleteEdge_of_mem e.2 hp hu (Subtype.coe_ne_coe.mpr hpu)
      (hrp.symm.trans ((vertReachable_deleteEdge_of_notMem_edges w₁ he_not).2 u.1 hu_mem))
  exact hw₁.append (Walk.isPath_single e.1 e.2 hp hu (Subtype.coe_ne_coe.mpr hpu))
    (fun _ hx₁ hx₂ ↦ hu_not ((List.mem_singleton.mp (by simpa using hx₂)) ▸ hx₁))
    (fun _ hf₁ hf₂ ↦ he_not ((List.mem_singleton.mp (by simpa using hf₂)) ▸ hf₁))

private lemma dist_eq_add_one_of_child (hT : T.IsHypertree) {v₀ : V} (hv₀ : v₀ ∈ V(T)) {e : E(T)}
    {p u : V(T)} (hp : p.1 ∈ e.1) (hrp : (T.deleteEdge e.1).VertReachable v₀ p.1) (hu : u.1 ∈ e.1)
    (hpu : p ≠ u) : T.dist v₀ u.1 = T.dist v₀ p.1 + 1 := by
  obtain ⟨w₁, hw₁, hw₁_len⟩ := hT.isConnected.exists_isPath_length_eq_dist hv₀ p.2
  have hlen := hT.isPath_eq_dist (isPath_append_single_of_child hT hp hrp hu hpu hw₁)
  rw [Walk.length_append, Walk.length_single, hw₁_len] at hlen; exact hlen.symm

private lemma existsUnique_parentEdge (hT : T.IsHypertree) {v₀ : V} (hv₀ : v₀ ∈ V(T)) {u : V(T)}
    (hu_ne : u.1 ≠ v₀) : ∃! e : E(T), u.1 ∈ e.1 ∧ ¬ (T.deleteEdge e.1).VertReachable v₀ u.1 := by
  obtain ⟨q, hq, _⟩ := hT.isConnected.exists_isPath_length_eq_dist u.2 hv₀
  cases q with
  | nil _ => exact (hu_ne rfl).elim
  | @cons _ v₁ _ e₀ he₀ hu_e₀ hv₁_e₀ hne_uv₁ r =>
    have hnot_ru : ¬ (T.deleteEdge e₀).VertReachable v₀ u.1 := fun hru ↦
      hT.isAcyclic.not_vertReachable_deleteEdge_of_mem he₀ hu_e₀ hv₁_e₀ hne_uv₁ (hru.symm.trans
        (vertReachable_deleteEdge_of_notMem_edges r (List.nodup_cons.mp hq.2).1).1.symm)
    refine ⟨⟨e₀, he₀⟩, ⟨hu_e₀, hnot_ru⟩, fun e' ⟨hu_e', hnot_ru'⟩ ↦ Subtype.ext ?_⟩
    obtain ⟨p₁, ⟨hp₁_e, hrp₁⟩, _⟩ := existsUnique_parent_of_edge hT hv₀ e'
    obtain ⟨p₂, ⟨hp₂_e, hrp₂⟩, _⟩ := existsUnique_parent_of_edge hT hv₀ ⟨e₀, he₀⟩
    obtain ⟨w₁, hw₁, _⟩ := hT.isConnected.exists_isPath_length_eq_dist hv₀ p₁.2
    obtain ⟨w₂, hw₂, _⟩ := hT.isConnected.exists_isPath_length_eq_dist hv₀ p₂.2
    simpa using congrArg (fun w ↦ w.edges.reverse.head?) (hT.unique_isPath
      (isPath_append_single_of_child hT hp₁_e hrp₁ hu_e' (fun h ↦ hnot_ru' (h ▸ hrp₁)) hw₁)
      (isPath_append_single_of_child hT hp₂_e hrp₂ hu_e₀ (fun h ↦ hnot_ru (h ▸ hrp₂)) hw₂))

private lemma exists_child_vals_of_edge [Field R] [IsAlgClosed R] [Finite V(T)] {k : ℕ}
    (hk : 2 ≤ k) (hu : T.IsUniform k) {w : Weighting V R} {lam : R} {B : Matrix V(T) E(T) R}
    (hB : IsLambdaNormalWith T w lam B) (e : E(T)) {p : V(T)} (hp : p.1 ∈ e.1) {yp : R}
    (hyp : yp ≠ 0) :
    ∃ z : V(T) → R, z p = yp ∧ (∀ u : V(T), z u ≠ 0) ∧ ∀ v : V(T), v.1 ∈ e.1 →
      w.edge e.1 * (∏ u ∈ vertFinsetOf T e.1, z u) = B v e * (lam - w.vertex v.1) * z v ^ k := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  let S : Finset V(T) := vertFinsetOf T e.1
  have hpS : p ∈ S := mem_vertFinsetOf.mpr hp
  have hcardS : #S = 2 + m := card_vertFinsetOf_of_isUniform hu e.2
  have hcard_erase : #(S.erase p) = m + 1 := by rw [Finset.card_erase_of_mem hpS, hcardS]; omega
  have hne_erase : (S.erase p).Nonempty := Finset.card_pos.mp (by omega)
  let c : V(T) := hne_erase.choose
  have hc_erase : c ∈ S.erase p := hne_erase.choose_spec
  let O : Finset V(T) := (S.erase p).erase c
  have hcardO : #O = m := by rw [Finset.card_erase_of_mem hc_erase, hcard_erase]; omega
  have hS_decomp : S = insert p (insert c O) := by
    rw [Finset.insert_erase hc_erase, Finset.insert_erase hpS]
  have hp_not_insert : p ∉ insert c O := by
    rw [Finset.insert_erase hc_erase]; exact Finset.notMem_erase p S
  have hc_not_O : c ∉ O := Finset.notMem_erase c (S.erase p)
  let α : V(T) → R := fun v ↦ B v e * (lam - w.vertex v.1)
  have hα_nz : ∀ v ∈ S, α v ≠ 0 := fun v hv ↦ mul_ne_zero
    (hB.isSeqNormalWith.isWeightedIncidenceMatrix.ne_zero_of_mem (mem_vertFinsetOf.mp hv))
    (sub_ne_zero.mpr (hB.isSeqNormalWith.lam_ne_vertex (mem_vertFinsetOf.mp hv)))
  have hprod_α : (∏ v ∈ S, α v) = w.edge e.1 ^ (2 + m) := by
    rw [show (∏ v ∈ S, α v) = (∏ v ∈ S, B v e) * ∏ v ∈ S, (lam - w.vertex v.1) from
      Finset.prod_mul_distrib, (isLambdaNormalWith_iff_finset.mp hB).2.2.2 e,
      ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun v hv ↦ div_mul_cancel₀ _
        (sub_ne_zero.mpr (hB.isSeqNormalWith.lam_ne_vertex (mem_vertFinsetOf.mp hv))),
      Finset.prod_const, hcardS]
  let Q : R := α p * yp ^ (2 + m)
  have hQ_nz : Q ≠ 0 := mul_ne_zero (hα_nz p hpS) (pow_ne_zero (2 + m) hyp)
  let r : V(T) → R :=
    fun u ↦ (IsAlgClosed.exists_pow_nat_eq (Q / α u) (Nat.add_pos_left zero_lt_two m)).choose
  have hr_eq : ∀ u ∈ O, α u * r u ^ (2 + m) = Q := fun u huO ↦ by
    rw [(IsAlgClosed.exists_pow_nat_eq (Q / α u) (Nat.add_pos_left zero_lt_two m)).choose_spec,
      mul_div_cancel₀ _ (hα_nz u (by rw [hS_decomp]; simp [huO]))]
  have hr_nz : ∀ u ∈ O, r u ≠ 0 := fun u huO h0 ↦ by
    have h1 := hr_eq u huO; rw [h0, zero_pow (by omega), mul_zero] at h1; exact hQ_nz h1.symm
  let P : R := ∏ u ∈ O, r u
  have hden_zc : w.edge e.1 * yp * P ≠ 0 := mul_ne_zero
    (mul_ne_zero (hB.isSeqNormalWith.edge_ne_zero (by omega) hu e.2) hyp)
    (Finset.prod_ne_zero_iff.mpr hr_nz)
  let zc : R := Q / (w.edge e.1 * yp * P)
  have hzc_mul : w.edge e.1 * yp * P * zc = Q := mul_div_cancel₀ Q hden_zc
  let z : V(T) → R := fun u ↦ if u = p then yp else if u = c then zc else if u ∈ O then r u else 1
  have hzp : z p = yp := by simp [z]
  have hzc : z c = zc := by simp [z, (Finset.mem_erase.mp hc_erase).1]
  have hzO : ∀ u ∈ O, z u = r u := fun u huO ↦ by
    simp [z, show u ≠ p from fun h ↦ hp_not_insert (Finset.mem_insert_of_mem (h ▸ huO)),
      show u ≠ c from fun h ↦ hc_not_O (h ▸ huO), huO]
  have hz_nz : ∀ u : V(T), z u ≠ 0 := fun u ↦ by
    dsimp only [z]; split_ifs with h1 h2 h3
    exacts [hyp, div_ne_zero hQ_nz hden_zc, hr_nz u h3, one_ne_zero]
  have hprod_z : w.edge e.1 * (∏ u ∈ S, z u) = Q := by
    rw [hS_decomp, Finset.prod_insert hp_not_insert, Finset.prod_insert hc_not_O, hzp, hzc,
      Finset.prod_congr rfl hzO]; linear_combination hzc_mul
  have hαc_zc : α c * zc ^ (2 + m) = Q := by
    have hO_prod : (∏ u ∈ O, α u) * P ^ (2 + m) = Q ^ m := by
      dsimp only [P]; rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, Finset.prod_congr rfl hr_eq,
        Finset.prod_const, hcardO]
    refine mul_left_cancel₀ (pow_ne_zero (m + 1) hQ_nz) ?_
    calc Q ^ (m + 1) * (α c * zc ^ (2 + m))
        = α p * yp ^ (2 + m) * ((∏ u ∈ O, α u) * P ^ (2 + m)) * (α c * zc ^ (2 + m)) := by
          rw [pow_succ', ← hO_prod]
      _ = (α p * (α c * ∏ u ∈ O, α u)) * yp ^ (2 + m) * P ^ (2 + m) * zc ^ (2 + m) := by ring
      _ = (w.edge e.1 * yp * P * zc) ^ (2 + m) := by
          repeat rw [mul_pow]
          rw [← hprod_α, hS_decomp, Finset.prod_insert hp_not_insert, Finset.prod_insert hc_not_O]
      _ = Q ^ (m + 1) * Q := by rw [hzc_mul, show 2 + m = (m + 1) + 1 by omega, pow_succ]
  refine ⟨z, hzp, hz_nz, fun v hve ↦ ?_⟩
  rw [hprod_z]; have hvS : v ∈ S := mem_vertFinsetOf.mpr hve; rw [hS_decomp] at hvS
  rcases Finset.mem_insert.mp hvS with rfl | hv'
  · rw [hzp]
  · rcases Finset.mem_insert.mp hv' with rfl | hvO
    · rw [hzc]; exact hαc_zc.symm
    · rw [hzO v hvO]; exact (hr_eq v hvO).symm

/-- On any vertex-finite `k`-uniform hypertree (`1 ≤ k`) over an algebraically closed field,
`λ`-normality implies root-consistent `λ`-normality of order `k`. -/
theorem isRootConsistentlyLambdaNormal_of_isHypertree_of_isLambdaNormal [Field R] [IsAlgClosed R]
    [Finite V(T)] {k : ℕ} (hk : 1 ≤ k) (hu : T.IsUniform k) (hT : T.IsHypertree)
    {w : Weighting V R} {lam : R} (h : IsLambdaNormal T w lam) :
    IsRootConsistentlyLambdaNormal T k w lam := by
  classical
  cases nonempty_fintype V(T)
  rcases E(T).eq_empty_or_nonempty with hemp | _
  · exact (not_isLambdaNormal_of_edgeSet_eq_empty hT.isConnected.1 hemp w lam h).elim
  obtain ⟨B, hB⟩ := isLambdaNormal_iff.mp h
  rcases eq_or_lt_of_le hk with rfl | hk2
  · refine isRootConsistentlyLambdaNormal_iff.mpr
      ⟨B, isRootConsistentlyLambdaNormalWith_iff.mpr ⟨hB, fun _ ↦ 1, fun _ ↦ one_ne_zero,
        fun e v hve ↦ ?_⟩⟩
    obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp (card_vertFinsetOf_of_isUniform hu e.2)
    have hset : vertFinsetOf T e.1 = {v} :=
      (Finset.mem_singleton.mp (hu₀ ▸ mem_vertFinsetOf.mpr hve)) ▸ hu₀
    have hcol := (isLambdaNormalWith_iff_finset.mp hB).2.2.2 e
    rw [hset, Finset.prod_singleton, Finset.prod_singleton] at hcol
    rw [finprod_mem_eq_prod_vertFinsetOf T e.1, hset, Finset.prod_singleton, mul_one, pow_one,
      mul_one, hcol, div_mul_cancel₀ _ (sub_ne_zero.mpr (hB.isSeqNormalWith.lam_ne_vertex hve))]
  · obtain ⟨v₀, hv₀⟩ := hT.isConnected.1
    let hpar := fun e : E(T) ↦ existsUnique_parent_of_edge hT hv₀ e
    let par : E(T) → V(T) := fun e ↦ (hpar e).choose
    have hpar_mem : ∀ e : E(T), (par e).1 ∈ e.1 := fun e ↦ (hpar e).choose_spec.1.1
    have hpar_reach : ∀ e : E(T), (T.deleteEdge e.1).VertReachable v₀ (par e).1 :=
      fun e ↦ (hpar e).choose_spec.1.2
    have hpar_uniq : ∀ (e : E(T)) (u : V(T)),
        u.1 ∈ e.1 → (T.deleteEdge e.1).VertReachable v₀ u.1 → u = par e :=
      fun e u hue hr ↦ (hpar e).choose_spec.2 u ⟨hue, hr⟩
    have hlevel : ∀ N : ℕ, ∃ y : V(T) → R, (∀ v : V(T), y v ≠ 0) ∧
        ∀ e : E(T), T.dist v₀ (par e).1 < N → ∀ v : V(T), v.1 ∈ e.1 →
          w.edge e.1 * (∏ u ∈ vertFinsetOf T e.1, y u) =
            B v e * (lam - w.vertex v.1) * y v ^ k := fun N ↦ by
      induction N with
      | zero => exact ⟨fun _ ↦ 1, fun _ ↦ one_ne_zero, fun _ hlt ↦ (Nat.not_lt_zero _ hlt).elim⟩
      | succ N ih =>
        obtain ⟨y, hy_nz, hy_eq⟩ := ih
        let hchild (e : E(T)) := exists_child_vals_of_edge hk2 hu hB e (hpar_mem e) (hy_nz (par e))
        let zOf : E(T) → V(T) → R := fun e ↦ (hchild e).choose
        have hz_par : ∀ e : E(T), zOf e (par e) = y (par e) := fun e ↦ (hchild e).choose_spec.1
        have hz_nz : ∀ (e : E(T)) (u : V(T)), zOf e u ≠ 0 := fun e u ↦ (hchild e).choose_spec.2.1 u
        have hz_eq : ∀ (e : E(T)) (v : V(T)), v.1 ∈ e.1 →
            w.edge e.1 * (∏ u ∈ vertFinsetOf T e.1, zOf e u) =
              B v e * (lam - w.vertex v.1) * zOf e v ^ k :=
          fun e v hve ↦ (hchild e).choose_spec.2.2 v hve
        let pEdge : ∀ (u : V(T)), u.1 ≠ v₀ → E(T) :=
          fun u hu_ne ↦ (existsUnique_parentEdge hT hv₀ hu_ne).choose
        let y' : V(T) → R := fun u ↦ if hd : T.dist v₀ u.1 = N + 1 then
          zOf (pEdge u (fun h0 ↦ by rw [h0, T.dist_self] at hd; omega)) u else y u
        have hy'_nz : ∀ u : V(T), y' u ≠ 0 := fun u ↦ by
          dsimp only [y']; split_ifs <;> [exact hz_nz _ u; exact hy_nz u]
        refine ⟨y', hy'_nz, fun e hlt v hve ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hltN | heqN
        · have hagrees : ∀ u ∈ vertFinsetOf T e.1, y' u = y u := fun u huS ↦ by
            have hne_succ : T.dist v₀ u.1 ≠ N + 1 := by
              by_cases hup : u = par e
              · rw [hup]; omega
              · have hd := dist_eq_add_one_of_child hT hv₀ (hpar_mem e) (hpar_reach e)
                  (mem_vertFinsetOf.mp huS) (Ne.symm hup); omega
            simp [y', hne_succ]
          rw [Finset.prod_congr rfl hagrees, hagrees v (mem_vertFinsetOf.mpr hve)]
          exact hy_eq e hltN v hve
        · have hagrees : ∀ u ∈ vertFinsetOf T e.1, y' u = zOf e u := fun u huS ↦ by
            have hue : u.1 ∈ e.1 := mem_vertFinsetOf.mp huS
            by_cases hup : u = par e
            · subst hup; have hne_succ : T.dist v₀ (par e).1 ≠ N + 1 := by omega
              simp [y', hne_succ, hz_par e]
            · have hd : T.dist v₀ u.1 = N + 1 := by
                rw [dist_eq_add_one_of_child hT hv₀ (hpar_mem e) (hpar_reach e) hue
                  (Ne.symm hup), heqN]
              have hu_ne_v₀ : u.1 ≠ v₀ := fun h0 ↦ by rw [h0, T.dist_self] at hd; omega
              have hpEdge_eq : pEdge u hu_ne_v₀ = e := ((existsUnique_parentEdge hT hv₀
                hu_ne_v₀).choose_spec.2 e ⟨hue, fun hr ↦ hup (hpar_uniq e u hue hr)⟩).symm
              simp only [y', hd, ↓reduceDIte, hpEdge_eq]
          rw [Finset.prod_congr rfl hagrees, hagrees v (mem_vertFinsetOf.mpr hve)]
          exact hz_eq e v hve
    let N₀ : ℕ := (Finset.univ.image fun v : V(T) ↦ T.dist v₀ v.1).sup id + 1
    obtain ⟨y, hy_nz, hy_eq⟩ := hlevel N₀
    refine isRootConsistentlyLambdaNormal_iff.mpr
      ⟨B, isRootConsistentlyLambdaNormalWith_iff.mpr ⟨hB, y, hy_nz, fun e v hve ↦ ?_⟩⟩
    rw [finprod_mem_eq_prod_vertFinsetOf T e.1]; refine hy_eq e ?_ v hve
    have hle := Finset.le_sup (f := id)
      (Finset.mem_image_of_mem (fun v : V(T) ↦ T.dist v₀ v.1) (Finset.mem_univ (par e)))
    dsimp only [N₀, id_eq] at hle ⊢; omega

/-- On any finite `k`-uniform hypertree (`1 ≤ k`) over an algebraically closed field of
characteristic zero, with nonzero hyperedge weights and `lam ≠ w.vertex v` on `V(T)`,
`weightedAdjTensor T k w` admits a full-support eigenvector for `lam` if and only if `(T, w)` is
consistently `λ`-normal. -/
theorem exists_fullSupport_isEigenvector_iff_isConsistentlyLambdaNormal
    [Field R] [CharZero R] [IsAlgClosed R] {k : ℕ} (hk : 1 ≤ k) [Fintype V(T)] (hu : T.IsUniform k)
    (hT : T.IsHypertree) {w : Weighting V R} (hw_edge : ∀ e ∈ E(T), w.edge e ≠ 0) {lam : R}
    (hlam : ∀ v ∈ V(T), lam ≠ w.vertex v) :
    (∃ x : V(T) → R, (∀ v : V(T), x v ≠ 0) ∧ (weightedAdjTensor T k w).IsEigenvector lam x) ↔
      IsConsistentlyLambdaNormal T w lam := by
  rw [exists_fullSupport_isEigenvector_iff_isRootConsistentlyLambdaNormal hk hu
    hT.isConnected.1 hw_edge hlam]
  exact ⟨IsRootConsistentlyLambdaNormal.isConsistentlyLambdaNormal,
    fun h ↦ isRootConsistentlyLambdaNormal_of_isHypertree_of_isLambdaNormal hk hu hT
      h.isLambdaNormal⟩

/-- On any finite `k`-uniform hypertree (`1 ≤ k`) over an algebraically closed field of
characteristic zero, with nonzero hyperedge weights and `lam ≠ w.vertex v` on `V(T)`,
`weightedAdjTensor T k w` admits a full-support eigenvector for `lam` if and only if `(T, w)` is
`λ`-normal. -/
theorem exists_fullSupport_isEigenvector_iff_isLambdaNormal
    [Field R] [CharZero R] [IsAlgClosed R] {k : ℕ} (hk : 1 ≤ k) [Fintype V(T)] (hu : T.IsUniform k)
    (hT : T.IsHypertree) {w : Weighting V R} (hw_edge : ∀ e ∈ E(T), w.edge e ≠ 0) {lam : R}
    (hlam : ∀ v ∈ V(T), lam ≠ w.vertex v) :
    (∃ x : V(T) → R, (∀ v : V(T), x v ≠ 0) ∧ (weightedAdjTensor T k w).IsEigenvector lam x) ↔
      IsLambdaNormal T w lam := by
  rw [exists_fullSupport_isEigenvector_iff_isConsistentlyLambdaNormal hk hu hT hw_edge hlam,
    isConsistentlyLambdaNormal_iff_isLambdaNormal_of_isAcyclic hT.isAcyclic]

end HypertreeSufficiency

end Papers.arxiv_2203_15339
