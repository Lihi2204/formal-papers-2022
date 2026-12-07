module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lei Zhang, Yaoping Hou, "Nodal domain theorems of signed hypergraphs", arXiv:2207.02664 (v2),
https://arxiv.org/abs/2207.02664. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_02664.SupportInertia

import Mathlib.Tactic.Linarith
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Strong Nodal Domain Lower Bounds for Signed Hypergraphs

This module completes the main proofs of Section 5 of Zhang–Hou (`arXiv:2207.02664v2`): Fiedler
zero-complement elimination via Lemma 5.7, the `2`-uniform lower bounds of Lemma 5.11, Lemma 5.12,
and Theorem 5.6, and an orthogonal eigenbasis eigenvalue identification lemma for concrete
counterexamples and sharpness witnesses.

## Main declarations

- `SignedHypergraph.posInertia_submatrix_eq_add_sdiff_support`: Fiedler inertia step eliminating
  tree-like zeros in `fiedlerZeroComplement`.
- `SignedHypergraph.twoUniform_strongDomainCount_ge`: `2`-uniform Theorem 5.6 lower bound
  `k + r - l' + l_+ - |ℱ| ≤ S(f)`.
- `SignedHypergraph.twoUniform_strongDomainCount_ge_of_zeros_subset_fiedlerComplement`,
  `SignedHypergraph.twoUniform_strongDomainCount_ge_cyclomaticNum_of_fiedlerCompl`: `2`-uniform
  Lemma 5.12 and its sharp `l(Γ[Ω]) = l(Γ)` corollary via Proposition 5.3(ii).
- `SignedHypergraph.twoUniform_strongDomainCount_ge_of_ne_zero`: `2`-uniform Lemma 5.11.
- `SignedHypergraph.eigenvalues_eq_of_weighted_orthog_basis`: ascending eigenvalue identification
  from an explicit `weightedInner`-orthogonal eigenbasis.

## Source correspondence

- `111.tex` (`arXiv:2207.02664v2`):
  - Lemma 5.11: `SignedHypergraph.twoUniform_strongDomainCount_ge_of_ne_zero`.
  - Lemma 5.12:
    `SignedHypergraph.twoUniform_strongDomainCount_ge_of_zeros_subset_fiedlerComplement`,
    `SignedHypergraph.twoUniform_strongDomainCount_ge_cyclomaticNum_of_fiedlerCompl`.
  - Theorem 5.6: `SignedHypergraph.twoUniform_strongDomainCount_ge`.

## Formalization Notes

Lemma 5.11, Lemma 5.12, and Theorem 5.6 are stated in `arXiv:2207.02664v2` for general signed
hypergraphs without `2`-uniformity, and the Remark after Lemma 5.12 cites Proposition 5.3(ii)'s
`l(H') = l(H) + ∑_{y ∈ Y} d_y`. Both fail in general (see `StrongLowerBoundWitnesses.lean` and
`HypergraphCyclomatic.lean`); under `2`-uniformity, all three lower bounds hold with `l(H') = l(H)`
under Lemma 5.12 (`twoUniform_strongDomainCount_ge_cyclomaticNum_of_fiedlerCompl`).
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2207_02664

open scoped BigOperators Finset InnerProductSpace Matrix

namespace SignedHypergraph

/-! ### 1. Fiedler Zero-Complement Elimination (Lemma 5.7 Induction) -/

section FiedlerElimination

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma induceErase_adj_of_symmNormLaplacian_ne (Γ : SignedHypergraph V)
    {y a b : V} (hay : a ≠ y) (hby : b ≠ y) (hab : a ≠ b)
    (hM : Γ.symmNormLaplacian a b ≠ 0) :
    (Γ.induceHypergraph (Finset.univ.erase y)).Adj a b := by
  rw [symmNormLaplacian_def, ite_eq_right_iff.mpr fun h ↦ (hab h).elim] at hM
  have hadj0 : Γ.adjMatrix a b ≠ 0 := fun h0 ↦ hM (by simp [h0])
  rw [Γ.adjMatrix_apply_of_ne hab] at hadj0
  obtain ⟨e, he, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hadj0
  rw [Finset.mem_filter] at he
  refine ⟨((e ∩ Finset.univ.erase y : Finset V) : Set V), ⟨e ∩ Finset.univ.erase y, ?_, rfl⟩,
    ?_, ?_⟩
  · rw [induceEdges_def, Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨e, he.1, rfl⟩, ⟨a, Finset.mem_inter.mpr ⟨he.2.1, Finset.mem_erase.mpr ⟨hay, by simp⟩⟩⟩⟩
  · simp [he.2.1, hay]
  · simp [he.2.2, hby]

/-- **Fiedler zero-complement elimination**: starting from `Ω = {v | f v ≠ 0}` and adding any set
`A ⊇ Ω` whose additional zeros all lie in `Γ.fiedlerZeroComplement f`, each vertex of `A \ Ω`
increases the positive inertia of `(symmNormLaplacian - μ • 1)_A` by exactly `1`. -/
theorem posInertia_submatrix_eq_add_sdiff_support (Γ : SignedHypergraph V)
    (hdeg : ∀ v : V, 0 < Γ.degree v) (h2 : ∀ e ∈ Γ.edges, e.card = 2) {f : V → ℝ} {μ : ℝ}
    (hf : Γ.normLaplacian *ᵥ f = μ • f) :
    let Ω : Finset V := Finset.univ.filter (fun v ↦ f v ≠ 0)
    ∀ (m : ℕ) (A : Finset V), (A \ Ω).card = m → Ω ⊆ A →
      (∀ y ∈ A, f y = 0 → y ∈ Γ.fiedlerZeroComplement f) →
      posInertia ((Γ.isHermitian_symmNormLaplacian.sub
        (Matrix.isHermitian_one.smul (IsSelfAdjoint.all μ))).submatrix
          (Function.Embedding.subtype (· ∈ A))) =
        posInertia ((Γ.isHermitian_symmNormLaplacian.sub
          (Matrix.isHermitian_one.smul (IsSelfAdjoint.all μ))).submatrix
            (Function.Embedding.subtype (· ∈ Ω))) + m := by
  classical
  intro Ω m
  let M : Matrix V V ℝ := Γ.symmNormLaplacian - μ • (1 : Matrix V V ℝ)
  let hM : M.IsHermitian :=
    Γ.isHermitian_symmNormLaplacian.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all μ))
  induction m with
  | zero =>
    intro A hcard hsub _
    have hdiff : A \ Ω = ∅ := Finset.card_eq_zero.mp hcard
    have hAΩ : A = Ω := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hdiff) hsub
    subst hAΩ; rfl
  | succ m ih =>
    intro A hcard hsub hzero
    obtain ⟨y, hy_diff⟩ := Finset.card_pos.mp (by omega : 0 < (A \ Ω).card)
    have hyA : y ∈ A := (Finset.mem_sdiff.mp hy_diff).1
    have hyΩ : y ∉ Ω := (Finset.mem_sdiff.mp hy_diff).2
    have hfy : f y = 0 := by simpa [Ω] using hyΩ
    let A' : Finset V := A.erase y
    have hsub' : Ω ⊆ A' := fun v hv ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hyΩ (h ▸ hv), hsub hv⟩
    have hdiff_eq : A' \ Ω = (A \ Ω).erase y := by
      ext v; simp only [Finset.mem_sdiff, Finset.mem_erase, A']; tauto
    have hcard' : (A' \ Ω).card = m := by
      rw [hdiff_eq, Finset.card_erase_of_mem hy_diff]; omega
    have hzero' : ∀ v ∈ A', f v = 0 → v ∈ Γ.fiedlerZeroComplement f := fun v hv ↦
      hzero v (Finset.erase_subset _ _ hv)
    have hih := ih A' hcard' hsub' hzero'
    have hy_fc := hzero y hyA hfy
    rw [fiedlerZeroComplement_def] at hy_fc
    obtain ⟨-, hy_tree, e, heΓ, hye, z, hze, hfz⟩ := hy_fc
    have hzy : z ≠ y := fun h ↦ hfz (h ▸ hfy)
    have hzΩ : z ∈ Ω := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfz⟩
    have hzA' : z ∈ A' := hsub' hzΩ
    have he_pair : e = {y, z} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hye, Finset.singleton_subset_iff.mpr hze⟩)
      (by rw [h2 e heΓ, Finset.card_pair hzy.symm])).symm
    let C₀ : Set V := (Γ.induceHypergraph (Finset.univ.erase y)).componentOf z
    let g : V → ℝ := Γ.scaleToSymm f
    have hMg : M *ᵥ g = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        show Γ.symmNormLaplacian *ᵥ g = μ • g from
          (Γ.normLaplacian_mulVec_eq_smul_iff hdeg f μ).mp hf,
        sub_self]
    let B : Matrix {v : V // v ∈ A'} {v : V // v ∈ A'} ℝ :=
      M.submatrix (Function.Embedding.subtype (· ∈ A')) (Function.Embedding.subtype (· ∈ A'))
    let hB : B.IsHermitian := hM.submatrix (Function.Embedding.subtype (· ∈ A'))
    let a : {v : V // v ∈ A'} → ℝ := fun x ↦ M x.1 y
    let u : {v : V // v ∈ A'} → ℝ := fun x ↦ if x.1 ∈ C₀ then g x.1 else 0
    have hadj_C₀ : ∀ x w : {v : V // v ∈ A'}, x.1 ≠ w.1 → M x.1 w.1 ≠ 0 →
        (x.1 ∈ C₀ ↔ w.1 ∈ C₀) := fun x w hxw hMxw ↦ by
      have hM' : Γ.symmNormLaplacian x.1 w.1 ≠ 0 := by
        simpa [M, Matrix.sub_apply, Matrix.one_apply, hxw] using hMxw
      have hadj := induceErase_adj_of_symmNormLaplacian_ne Γ (Finset.mem_erase.mp x.2).1
        (Finset.mem_erase.mp w.2).1 hxw hM'
      rw [Hypergraph.mem_componentOf_iff, Hypergraph.mem_componentOf_iff]
      exact ⟨fun ⟨hz, _, hr⟩ ↦ ⟨hz, by simp [induceHypergraph_def,
          (Finset.mem_erase.mp w.2).1], hr.tail hadj⟩,
        fun ⟨hz, _, hr⟩ ↦ ⟨hz, by simp [induceHypergraph_def,
          (Finset.mem_erase.mp x.2).1], hr.tail hadj.symm⟩⟩
    have hBu : B *ᵥ u = 0 := by
      ext x
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, B, Matrix.submatrix_apply,
        Function.Embedding.coe_subtype]
      by_cases hxC : x.1 ∈ C₀
      · have hsum_V : ∑ v : V, M x.1 v * g v = ∑ v ∈ A', M x.1 v * g v := by
          refine (Finset.sum_subset (Finset.subset_univ A') fun v _ hvA' ↦ ?_).symm
          have hfv : f v = 0 := by
            by_cases hvy : v = y
            · exact hvy ▸ hfy
            · by_contra hfnz
              exact hvA' (hsub' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfnz⟩))
          simp [g, scaleToSymm_def, hfv]
        have hgx := congrFun hMg x.1
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hgx
        rw [hsum_V, ← Finset.sum_coe_sort A'] at hgx
        rw [← hgx]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        by_cases hwC : w.1 ∈ C₀
        · simp [u, hwC]
        · have hxw : x.1 ≠ w.1 := fun h ↦ hwC (h ▸ hxC)
          have hM0 : M x.1 w.1 = 0 := by
            by_contra hne
            exact hwC ((hadj_C₀ x w hxw hne).mp hxC)
          simp [u, hwC, hM0]
      · refine Finset.sum_eq_zero fun w _ ↦ ?_
        by_cases hwC : w.1 ∈ C₀
        · have hxw : x.1 ≠ w.1 := fun h ↦ hxC (h ▸ hwC)
          have hM0 : M x.1 w.1 = 0 := by
            by_contra hne
            exact hxC ((hadj_C₀ x w hxw hne).mpr hwC)
          simp [u, hwC, hM0]
        · simp [u, hwC]
    have hau : u ⬝ᵥ a ≠ 0 := by
      let zA' : {v : V // v ∈ A'} := ⟨z, hzA'⟩
      have hzC : z ∈ C₀ := (Γ.induceHypergraph (Finset.univ.erase y)).mem_componentOf_self
        (by simp [induceHypergraph_def, hzy])
      have hsum_single : u ⬝ᵥ a = u zA' * a zA' := by
        rw [dotProduct]
        refine Finset.sum_eq_single zA' (fun w _ hwz ↦ ?_) (fun h ↦ absurd (Finset.mem_univ zA') h)
        by_cases hwC : w.1 ∈ C₀
        · have hwy : w.1 ≠ y := (Finset.mem_erase.mp w.2).1
          have hM0 : M w.1 y = 0 := by
            by_contra hne
            have hM' : Γ.symmNormLaplacian w.1 y ≠ 0 := by
              simpa [M, Matrix.sub_apply, Matrix.one_apply, hwy] using hne
            rw [symmNormLaplacian_def, ite_eq_right_iff.mpr fun h ↦ (hwy h).elim] at hM'
            have hadj0 : Γ.adjMatrix w.1 y ≠ 0 := fun h0 ↦ hM' (by simp [h0])
            rw [Γ.adjMatrix_apply_of_ne hwy] at hadj0
            obtain ⟨e₁, he₁, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hadj0
            rw [Finset.mem_filter] at he₁
            have hne_e : e₁ ≠ e := by
              intro hEq
              have hmem : w.1 ∈ ({y, z} : Finset V) := by
                rw [← he_pair, ← hEq]; exact he₁.2.1
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              exact hwz (Subtype.ext (hmem.resolve_left hwy))
            have hr := (Γ.isTreeLikeVertex_iff y).mp hy_tree |>.2 e₁ he₁.1 e heΓ he₁.2.2 hye hne_e
              w.1 (Finset.mem_erase.mpr ⟨hwy, he₁.2.1⟩) z (Finset.mem_erase.mpr ⟨hzy, hze⟩)
            exact hr (Hypergraph.mem_componentOf_iff.mp hwC).symm
          simp [a, hM0]
        · simp [u, hwC]
      rw [hsum_single]
      have hu_z : u zA' = Real.sqrt (Γ.degree z) * f z := by simp [u, zA', hzC, g, scaleToSymm_def]
      have ha_z :
          a zA' = -(Γ.edgeSign e) / (Real.sqrt (Γ.degree z) * Real.sqrt (Γ.degree y)) := by
        simp only [a, zA', M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hzy,
          ↓reduceIte, smul_zero, sub_zero, symmNormLaplacian_def]
        rw [Γ.adjMatrix_eq_ite_edgeSign_of_twoUniform h2 hzy, Finset.pair_comm z y, ← he_pair,
          ite_eq_left_iff.mpr fun h ↦ (h heΓ).elim]
      rw [hu_z, ha_z]
      have hsqz : Real.sqrt (Γ.degree z) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg z))).ne'
      have hsqy : Real.sqrt (Γ.degree y) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg y))).ne'
      have hprod : (Real.sqrt (Γ.degree z) * f z) *
          (-(Γ.edgeSign e) / (Real.sqrt (Γ.degree z) * Real.sqrt (Γ.degree y))) =
          -(f z * Γ.edgeSign e) / Real.sqrt (Γ.degree y) := by
        field_simp [hsqz, hsqy]
      rw [hprod]
      exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hfz (Γ.edgeSign_ne_zero heΓ))) hsqy
    have hfied := fiedler_partitioned_inertia hB a (M y y) hBu hau
    let eSplit : {v : V // v ∈ A'} ⊕ Fin 1 ≃ {v : V // v ∈ A} :=
      { toFun := Sum.elim (fun x ↦ ⟨x.1, Finset.erase_subset _ _ x.2⟩) (fun _ ↦ ⟨y, hyA⟩)
        invFun := fun v ↦ if hv : v.1 = y then Sum.inr 0
          else Sum.inl ⟨v.1, Finset.mem_erase.mpr ⟨hv, v.2⟩⟩
        left_inv := by
          rintro (⟨x, hx⟩ | i)
          · have hxy : x ≠ y := (Finset.mem_erase.mp hx).1
            simp [hxy]
          · fin_cases i; simp
        right_inv := by
          rintro ⟨v, hv⟩
          by_cases hvy : v = y
          · subst hvy; simp
          · simp [hvy] }
    let hMA := hM.submatrix (Function.Embedding.subtype (· ∈ A))
    let Ablk : Matrix ({v : V // v ∈ A'} ⊕ Fin 1) ({v : V // v ∈ A'} ⊕ Fin 1) ℝ :=
      Matrix.fromBlocks B (Matrix.replicateCol (Fin 1) a) (Matrix.replicateRow (Fin 1) a)
        (Matrix.of fun _ _ ↦ M y y)
    have hAblk_herm : Ablk.IsHermitian := by
      refine Matrix.IsHermitian.fromBlocks hB ?_ (by ext _ _; simp)
      ext i j; simp
    have hAblk_eq :
        Ablk = (M.submatrix (Function.Embedding.subtype (· ∈ A))
          (Function.Embedding.subtype (· ∈ A))).submatrix eSplit.symm.symm eSplit.symm.symm := by
      ext (x₁ | i₁) (x₂ | i₂)
      · rfl
      · simp [Ablk, a, eSplit, Matrix.submatrix_apply]
      · simp only [Ablk, Matrix.fromBlocks_apply₂₁, Matrix.replicateRow_apply, a, eSplit,
          Matrix.submatrix_apply, Function.Embedding.coe_subtype, Equiv.symm_symm]
        have hsym := congrFun (congrFun (Matrix.conjTranspose_eq_transpose_of_trivial M ▸ hM.eq)
          x₂.1) y
        exact hsym.symm
      · simp [Ablk, eSplit, Matrix.submatrix_apply]
    have hp_step : posInertia hMA = posInertia hB + 1 := by
      rw [← posInertia_submatrix_equiv eSplit.symm hMA]
      have heq := posInertia_congr_eq hAblk_eq hAblk_herm (hMA.submatrix eSplit.symm.symm)
      rw [← heq]
      exact hfied
    have hih' : posInertia hB =
        posInertia (hM.submatrix (Function.Embedding.subtype (· ∈ Ω))) + m := hih
    change posInertia hMA = posInertia (hM.submatrix (Function.Embedding.subtype (· ∈ Ω))) +
      (m + 1)
    omega

end FiedlerElimination

/-! ### 2. Main Strong Nodal Domain Lower Bounds (Theorem 5.6, Lemmas 5.11–5.12) -/

section MainTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Theorem 5.6 (`2`-uniform)**: for an eigenfunction `f` of `Γ.normLaplacian` corresponding to
`λ_k = ⋯ = λ_{k+r-1}` (`1 ≤ r`, `k + r ≤ |V|`) on a `2`-uniform signed hypergraph with positive
vertex degrees, `k + r - l' + l_+ - |ℱ| ≤ S(f)`, where `l' = l(Γ[Ω])` on `Ω = {v | f v ≠ 0}`,
`l_+ = Γ.strongCyclomaticNum f`, and `|ℱ| = (Γ.fiedlerZeroSet f).ncard`. -/
theorem twoUniform_strongDomainCount_ge (Γ : SignedHypergraph V)
    (hdeg : ∀ v : V, 0 < Γ.degree v) (h2 : ∀ e ∈ Γ.edges, e.card = 2)
    (k : Fin (Fintype.card V)) {r : ℕ} (hr : 1 ≤ r) (hkr : k.1 + r ≤ Fintype.card V)
    (heig_eq : Γ.eigenvalues ⟨k.1 + r - 1, by omega⟩ = Γ.eigenvalues k) {f : V → ℝ}
    (hf : Γ.normLaplacian *ᵥ f = Γ.eigenvalues k • f) :
    (k.1 + r : ℤ) - (Γ.induceSub (Finset.univ.filter (fun v ↦ f v ≠ 0))).cyclomaticNum +
        (Γ.strongCyclomaticNum f : ℤ) - ((Γ.fiedlerZeroSet f).ncard : ℤ) ≤
      (Γ.strongDomainCount f : ℤ) := by
  classical
  let Ω : Finset V := Finset.univ.filter (fun v ↦ f v ≠ 0)
  let A : Finset V := Finset.univ.filter (fun v ↦ v ∉ Γ.fiedlerZeroSet f)
  have hΩA : Ω ⊆ A := fun v hv ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun hmem ↦ (Finset.mem_filter.mp hv).2 hmem.1⟩
  have hzeroA : ∀ y ∈ A, f y = 0 → y ∈ Γ.fiedlerZeroComplement f := fun y hyA hfy ↦ by
    have hnot : y ∉ Γ.fiedlerZeroSet f := (Finset.mem_filter.mp hyA).2
    have hmem : y ∈ Γ.fiedlerZeroSet f ∪ Γ.fiedlerZeroComplement f := by
      rw [Γ.fiedlerZeroSet_union_compl f]; exact hfy
    exact hmem.resolve_left hnot
  have hle : ∀ i : Fin (Fintype.card V), i.1 < k.1 + r → Γ.eigenvalues i ≤ Γ.eigenvalues k :=
    fun i hi ↦ by
      rw [← heig_eq]
      exact Γ.eigenvalues_mono (show i ≤ ⟨k.1 + r - 1, by omega⟩ by change i.1 ≤ k.1 + r - 1; omega)
  have hinter := Γ.le_card_sub_posInertia_submatrix A (Γ.eigenvalues k) hkr hle
  have hfied := Γ.posInertia_submatrix_eq_add_sdiff_support hdeg h2 hf (A \ Ω).card A rfl hΩA hzeroA
  have hcard_sdiff : (A \ Ω).card + Ω.card = A.card := Finset.card_sdiff_add_card_eq_card hΩA
  have hquad := Γ.supportSub_card_sub_posInertia_le hdeg h2 hf
  have hF_card : Fintype.card V - A.card = (Γ.fiedlerZeroSet f).ncard := by
    have hcompl : (Finset.univ.filter (fun v : V ↦ v ∈ Γ.fiedlerZeroSet f) : Set V) =
        Γ.fiedlerZeroSet f := by
      ext v; simp
    rw [← hcompl, Set.ncard_coe_finset]
    have hpart := (Finset.univ : Finset V).card_filter_add_card_filter_not
      (fun v : V ↦ v ∈ Γ.fiedlerZeroSet f)
    rw [Finset.card_univ] at hpart
    change Fintype.card V - (Finset.univ.filter (fun v : V ↦ v ∉ Γ.fiedlerZeroSet f)).card = _
    omega
  have hA_le : A.card ≤ Fintype.card V := by
    simpa [Finset.card_univ] using Finset.card_filter_le (Finset.univ : Finset V)
      (fun v ↦ v ∉ Γ.fiedlerZeroSet f)
  have hΩ_eq : Ω.card = (Finset.univ.filter (fun v ↦ f v ≠ 0)).card := rfl
  dsimp only at hinter hfied hquad
  omega

/-- **Lemma 5.12 (`2`-uniform)**: if all zeros of `f` lie in `Γ.fiedlerZeroComplement f`, then
`k + r - l(Γ[Ω]) + l_+(Γ, f) ≤ S(f)`. -/
theorem twoUniform_strongDomainCount_ge_of_zeros_subset_fiedlerComplement
    (Γ : SignedHypergraph V) (hdeg : ∀ v : V, 0 < Γ.degree v) (h2 : ∀ e ∈ Γ.edges, e.card = 2)
    (k : Fin (Fintype.card V)) {r : ℕ} (hr : 1 ≤ r) (hkr : k.1 + r ≤ Fintype.card V)
    (heig_eq : Γ.eigenvalues ⟨k.1 + r - 1, by omega⟩ = Γ.eigenvalues k) {f : V → ℝ}
    (hf : Γ.normLaplacian *ᵥ f = Γ.eigenvalues k • f)
    (hzero : ∀ v : V, f v = 0 → v ∈ Γ.fiedlerZeroComplement f) :
    (k.1 + r : ℤ) - (Γ.induceSub (Finset.univ.filter (fun v ↦ f v ≠ 0))).cyclomaticNum +
        (Γ.strongCyclomaticNum f : ℤ) ≤
      (Γ.strongDomainCount f : ℤ) := by
  have hF_empty : Γ.fiedlerZeroSet f = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦
    Set.disjoint_left.mp (Γ.disjoint_fiedlerZeroSet_compl f) hv (hzero v hv.1)
  have hmain := Γ.twoUniform_strongDomainCount_ge hdeg h2 k hr hkr heig_eq hf
  rwa [hF_empty, Set.ncard_empty, Nat.cast_zero, sub_zero] at hmain

/-- Sharp `2`-uniform Corollary of Lemma 5.12 (correcting the Remark's `+ ∑ d_y` via Proposition
5.3(ii)): when all zeros of `f` lie in `Γ.fiedlerZeroComplement f`, `l(Γ[Ω]) = l(Γ)`, so
`k + r - l(Γ) + l_+(Γ, f) ≤ S(f)`. -/
theorem twoUniform_strongDomainCount_ge_cyclomaticNum_of_fiedlerCompl
    (Γ : SignedHypergraph V) (hdeg : ∀ v : V, 0 < Γ.degree v) (h2 : ∀ e ∈ Γ.edges, e.card = 2)
    (k : Fin (Fintype.card V)) {r : ℕ} (hr : 1 ≤ r) (hkr : k.1 + r ≤ Fintype.card V)
    (heig_eq : Γ.eigenvalues ⟨k.1 + r - 1, by omega⟩ = Γ.eigenvalues k) {f : V → ℝ}
    (hf : Γ.normLaplacian *ᵥ f = Γ.eigenvalues k • f)
    (hzero : ∀ v : V, f v = 0 → v ∈ Γ.fiedlerZeroComplement f) :
    (k.1 + r : ℤ) - Γ.cyclomaticNum + (Γ.strongCyclomaticNum f : ℤ) ≤
      (Γ.strongDomainCount f : ℤ) := by
  have hmain := Γ.twoUniform_strongDomainCount_ge_of_zeros_subset_fiedlerComplement hdeg h2 k hr hkr
    heig_eq hf hzero
  have hcyc : (Γ.induceSub (Finset.univ.filter (fun v ↦ f v ≠ 0))).cyclomaticNum =
      Γ.cyclomaticNum := by
    refine Γ.twoUniform_induceSub_cyclomaticNum_eq_of_isTreeLikeVertex_compl h2 _ fun y hy ↦ ?_
    have hfy : f y = 0 := by simpa using hy
    exact (hzero y hfy).2.1
  rwa [hcyc] at hmain

/-- **Lemma 5.11 (`2`-uniform)**: if `f v ≠ 0` at every vertex `v : V`, then
`k + r - l(Γ) + l_+(Γ, f) ≤ S(f)`. -/
theorem twoUniform_strongDomainCount_ge_of_ne_zero (Γ : SignedHypergraph V)
    (hdeg : ∀ v : V, 0 < Γ.degree v) (h2 : ∀ e ∈ Γ.edges, e.card = 2)
    (k : Fin (Fintype.card V)) {r : ℕ} (hr : 1 ≤ r) (hkr : k.1 + r ≤ Fintype.card V)
    (heig_eq : Γ.eigenvalues ⟨k.1 + r - 1, by omega⟩ = Γ.eigenvalues k) {f : V → ℝ}
    (hf : Γ.normLaplacian *ᵥ f = Γ.eigenvalues k • f) (hf_nz : ∀ v : V, f v ≠ 0) :
    (k.1 + r : ℤ) - Γ.cyclomaticNum + (Γ.strongCyclomaticNum f : ℤ) ≤
      (Γ.strongDomainCount f : ℤ) :=
  Γ.twoUniform_strongDomainCount_ge_cyclomaticNum_of_fiedlerCompl hdeg h2 k hr
    hkr heig_eq hf fun v hv ↦ absurd hv (hf_nz v)

end MainTheorems

section ExplicitEigenbasis

/-- Identify ascending eigenvalues `Γ.eigenvalues i` on `Fin n` from an explicit antitone family
of eigenvalues `μ` and a `weightedInner`-orthogonal eigenbasis `v`. -/
theorem eigenvalues_eq_of_weighted_orthog_basis {n : ℕ} (Γ : SignedHypergraph (Fin n))
    (hdeg : ∀ v : Fin n, 0 < Γ.degree v) (μ : Fin n → ℝ) (hμ : Antitone μ)
    (v : Fin n → (Fin n → ℝ)) (hEig : ∀ i, Γ.normLaplacian *ᵥ v i = μ i • v i)
    (hNZ : ∀ i, 0 < Γ.weightedInner (v i) (v i))
    (hOrth : ∀ i j, i ≠ j → Γ.weightedInner (v i) (v j) = 0)
    (i : Fin (Fintype.card (Fin n))) :
    Γ.eigenvalues i = μ (Fin.cast (Fintype.card_fin n) i).rev := by
  let u : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦
    WithLp.toLp 2 ((Real.sqrt (Γ.weightedInner (v j) (v j)))⁻¹ • Γ.scaleToSymm (v j))
  have hu_on : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro a b
    have hdot : ⟪u a, u b⟫_ℝ =
        (Real.sqrt (Γ.weightedInner (v a) (v a)))⁻¹ *
          (Real.sqrt (Γ.weightedInner (v b) (v b)))⁻¹ * Γ.weightedInner (v b) (v a) := by
      simp only [u, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, Γ.dotProduct_scaleToSymm]
      ring
    rw [hdot]
    by_cases hab : a = b
    · subst hab
      have hd : 0 < Γ.weightedInner (v a) (v a) := hNZ a
      have hsq : Real.sqrt (Γ.weightedInner (v a) (v a)) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
      have hmul := Real.mul_self_sqrt hd.le
      simp only [↓reduceIte]
      calc (Real.sqrt (Γ.weightedInner (v a) (v a)))⁻¹ *
            (Real.sqrt (Γ.weightedInner (v a) (v a)))⁻¹ * Γ.weightedInner (v a) (v a)
          = (Real.sqrt (Γ.weightedInner (v a) (v a)))⁻¹ *
              (Real.sqrt (Γ.weightedInner (v a) (v a)))⁻¹ *
              (Real.sqrt (Γ.weightedInner (v a) (v a)) *
                Real.sqrt (Γ.weightedInner (v a) (v a))) := by rw [hmul]
        _ = 1 := by field_simp [hsq]
    · simp only [hab, ↓reduceIte, hOrth b a (Ne.symm hab), mul_zero]
  let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  let ob : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hu_on (by
      have htop : Submodule.span ℝ (Set.range u) = ⊤ := Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_eq_card hu_on.linearIndependent, Fintype.card_fin, hn])
      rw [htop, Submodule.top_orthogonal_eq_bot])
  let eFin : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  let ob' : OrthonormalBasis (Fin (Fintype.card (Fin n))) ℝ (EuclideanSpace ℝ (Fin n)) :=
    ob.reindex eFin
  let μ' : Fin (Fintype.card (Fin n)) → ℝ := fun j ↦ μ (eFin.symm j)
  have hμ' : Antitone μ' := fun a b hab ↦ hμ (show (eFin.symm a).1 ≤ (eFin.symm b).1 from hab)
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr Γ.isHermitian_symmNormLaplacian
  have hw_ev : ∀ j : Fin (Fintype.card (Fin n)),
      Γ.symmNormLaplacian.toEuclideanLin (ob' j) = μ' j • ob' j := by
    intro j
    have hob : ob' j = u (eFin.symm j) := by simp [ob', ob]
    rw [hob]
    apply WithLp.ofLp_injective 2
    change Γ.symmNormLaplacian *ᵥ (u (eFin.symm j)).ofLp = μ' j • (u (eFin.symm j)).ofLp
    dsimp only [u, μ']
    rw [Matrix.mulVec_smul, Γ.symmNormLaplacian_mulVec_scaleToSymm hdeg, hEig (eFin.symm j),
      Γ.scaleToSymm_smul, smul_comm]
  have heq := hT.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace ob' hμ' hw_ev
  have h1 : Γ.eigenvalues i = hT.eigenvalues finrank_euclideanSpace i.rev := rfl
  rw [h1, heq]
  have hrev : eFin.symm i.rev = (Fin.cast (Fintype.card_fin n) i).rev := by
    ext
    simp [eFin, Fin.val_rev, Fintype.card_fin]
  exact congrArg μ hrev

end ExplicitEigenbasis

end SignedHypergraph

end Papers.arxiv_2207_02664
