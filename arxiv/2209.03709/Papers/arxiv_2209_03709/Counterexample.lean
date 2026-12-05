module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lixiang Chen, Edwin R. van Dam, Changjiang
   Bu, "All eigenvalues of the power hypergraph and signed subgraphs of a graph",
   arXiv:2209.03709 (v2), https://arxiv.org/abs/2209.03709, DOI:
   https://doi.org/10.1016/j.laa.2023.07.012. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03709.Forward

/-!
# Counterexample to the Unsigned-Subgraph Characterization for Power Hypergraphs

This module formalizes the Cardoso–Hoppen–Trevisan unsigned-subgraph spectral claim for
`k`-power hypergraphs (`k ≥ 3`) and gives its complete disproof on `K₄` with `k = 3` from
`arXiv:2209.03709v2`.

Specifically, signing one edge `{0, 1}` of `K₄` negative produces the signed graph `k4Minus` with
eigenvalue `√5`, whence the forward spectral map yields the eigenvalue `5^{1/3}` for `K₄^{(3)}`.
Because every induced subgraph of `K₄` is complete and every eigenvalue of a complete graph is `-1`
or `|W| - 1` (hence an integer), no induced unsigned subgraph of `K₄` has an eigenvalue `β` with
`β² = 5`.

## Main declarations

- **Signed counterexample `K₄⁻`**:
  `Papers.arxiv_2209_03709.k4MinusSign`, `Papers.arxiv_2209_03709.k4MinusSign_def`,
  `Papers.arxiv_2209_03709.k4Minus`, `Papers.arxiv_2209_03709.k4Minus_def`,
  `Papers.arxiv_2209_03709.isEigenvalue_k4Minus_sqrt_five`.
- **Power-hypergraph eigenvalue `5^{1/3}` of `K₄^{(3)}`**:
  `Papers.arxiv_2209_03709.isEigenvalue_powerHypergraph_top_fin_four_three_cbrt_five`.
- **Integrality of complete-graph eigenvalues**:
  `Papers.arxiv_2209_03709.eq_neg_one_or_card_sub_one_of_isEigenvalue_ofSimpleGraph_top`,
  `Papers.arxiv_2209_03709.exists_int_of_isEigenvalue_ofSimpleGraph_top`,
  `Papers.arxiv_2209_03709.isInduced_top_coe_eq_top`,
  `Papers.arxiv_2209_03709.exists_int_of_isEigenvalue_induced_subgraph_top`.
- **Statement  and its disproof**:
  `Papers.arxiv_2209_03709.CardosoHoppenTrevisanClaim`,
  `Papers.arxiv_2209_03709.cardosoHoppenTrevisanClaim_def`,
  `Papers.arxiv_2209_03709.cardosoHoppenTrevisanClaim_iff`,
  `Papers.arxiv_2209_03709.not_cardosoHoppenTrevisanClaim_top_fin_four_three`,
  `Papers.arxiv_2209_03709.not_forall_cardosoHoppenTrevisanClaim`.

## Source correspondence

Corresponds to Statement  (Section 1, lines 126–130) and its counterexample
in Section 3.1 (, lines 261–263) of
`powergraphsignedR.tex` (`arXiv:2209.03709v2`):
- **Statement  (lines 126–130)**:
  `Papers.arxiv_2209_03709.CardosoHoppenTrevisanClaim`.
- **Signed graph `K₄⁻` with eigenvalue `√5` (line 261)**:
  `Papers.arxiv_2209_03709.k4MinusSign`,
  `Papers.arxiv_2209_03709.k4Minus`,
  `Papers.arxiv_2209_03709.isEigenvalue_k4Minus_sqrt_five`.
- **Eigenvalue `5^{1/3}` of `K₄^{(3)}` via the forward map (line 261)**:
  `Papers.arxiv_2209_03709.isEigenvalue_powerHypergraph_top_fin_four_three_cbrt_five`.
- **Induced subgraphs of `K₄` are complete and have integer eigenvalues (lines 262–263)**:
  `Papers.arxiv_2209_03709.eq_neg_one_or_card_sub_one_of_isEigenvalue_ofSimpleGraph_top`,
  `Papers.arxiv_2209_03709.exists_int_of_isEigenvalue_ofSimpleGraph_top`,
  `Papers.arxiv_2209_03709.isInduced_top_coe_eq_top`,
  `Papers.arxiv_2209_03709.exists_int_of_isEigenvalue_induced_subgraph_top`.
- **Refutation of Statement  (lines 261–263)**:
  `Papers.arxiv_2209_03709.not_cardosoHoppenTrevisanClaim_top_fin_four_three`,
  `Papers.arxiv_2209_03709.not_forall_cardosoHoppenTrevisanClaim`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2209_03709

open SimpleGraph

section K4Minus

/-- Edge signature of `K₄⁻` on `(⊤ : SimpleGraph (Fin 4))`, assigning `-1` to edge `{0, 1}`
and `1` to all remaining edges. -/
noncomputable def k4MinusSign : (⊤ : SimpleGraph (Fin 4)).edgeSet → ℤˣ :=
  fun e ↦ by classical exact if e.1 = s(0, 1) then -1 else 1

/-- Definitional expansion of `k4MinusSign`. -/
theorem k4MinusSign_def :
    k4MinusSign = fun e ↦ by classical exact if e.1 = s(0, 1) then -1 else 1 := rfl

/-- The signed complete graph `K₄⁻` obtained by signing edge `{0, 1}` of `K₄` negative. -/
noncomputable def k4Minus : SimpleGraph.SignedGraph (Fin 4) where
  ground := ⊤
  sign := k4MinusSign

/-- Definitional expansion of `k4Minus`. -/
theorem k4Minus_def : k4Minus = { ground := ⊤, sign := k4MinusSign } := rfl

private lemma k4Minus_adjMatrix_apply {R : Type*} [Ring R] (i j : Fin 4) :
    k4Minus.adjMatrix R i j = if i = j then 0 else if s(i, j) = s(0, 1) then -1 else 1 := by
  classical
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, SimpleGraph.SignedGraph.adjMatrix_apply_self]
  · have hadj : k4Minus.ground.Adj i j := hij
    rw [ite_eq_right hij, SimpleGraph.SignedGraph.adjMatrix_apply_of_adj _ R hadj]
    change ((k4MinusSign ⟨s(i, j), _⟩ : ℤ) : R) = _
    rw [k4MinusSign_def]
    by_cases h01 : s(i, j) = s(0, 1)
    · simp [h01]
    · simp [h01]

/-- `Real.sqrt 5` is a real eigenvalue of `k4Minus.adjMatrix ℝ`, witnessed by the eigenvector
`(√5 - 1, √5 - 1, 2, 2)`. -/
theorem isEigenvalue_k4Minus_sqrt_five :
    IsMatrixEigenvalue (k4Minus.adjMatrix ℝ) (Real.sqrt 5) := by
  let y : Fin 4 → ℝ := fun i ↦ if i = 0 ∨ i = 1 then Real.sqrt 5 - 1 else 2
  refine (isMatrixEigenvalue_iff (k4Minus.adjMatrix ℝ) (Real.sqrt 5)).mpr
    ⟨y, (isMatrixEigenvector_iff (k4Minus.adjMatrix ℝ) (Real.sqrt 5) y).mpr ⟨?_, fun i ↦ ?_⟩⟩
  · exact Function.ne_iff.mpr ⟨2, by simp [y]⟩
  · rw [finsum_eq_sum_of_fintype, Fin.sum_univ_four]
    have hsq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
    fin_cases i <;> simp [y, k4Minus_adjMatrix_apply] <;> nlinarith [hsq]

end K4Minus

section HypergraphWitness

/-- `5^{1/3}` is a complex adjacency eigenvalue of the `3`-power hypergraph of `K₄`, obtained from
the signed subgraph `(K₄, k4MinusSign)` via `isEigenvalue_powerHypergraph_of_signedSubgraph`. -/
theorem isEigenvalue_powerHypergraph_top_fin_four_three_cbrt_five :
    Hypermatrix.IsEigenvalue (R := ℂ)
      (((⊤ : SimpleGraph (Fin 4)).powerHypergraph 3).adjTensor 3).toComplex
      ((5 : ℝ) ^ ((1 : ℝ) / 3) : ℝ) := by
  let G : SimpleGraph (Fin 4) := ⊤
  let H : G.Subgraph := ⊤
  let SH : SimpleGraph.SignedGraph H.verts := signedSubgraph k4Minus H
  obtain ⟨y, hy⟩ := (isMatrixEigenvalue_iff _ _).mp isEigenvalue_k4Minus_sqrt_five.toComplex
  have hmap : (k4Minus.adjMatrix ℝ).map Complex.ofReal = k4Minus.adjMatrix ℂ :=
    k4Minus.map_adjMatrix Complex.ofRealHom
  rw [hmap, isMatrixEigenvector_iff] at hy
  obtain ⟨hy_ne, hy_eq⟩ := hy
  have hS_eig : IsMatrixEigenvalue
      (({ ground := H.coe, sign := SH.sign } : SimpleGraph.SignedGraph H.verts).adjMatrix ℂ)
      (Real.sqrt 5 : ℝ) := by
    let yH : H.verts → ℂ := fun v ↦ y v.1
    refine (isMatrixEigenvalue_iff _ _).mpr
      ⟨yH, (isMatrixEigenvector_iff _ ((Real.sqrt 5 : ℝ) : ℂ) yH).mpr ⟨?_, fun u ↦ ?_⟩⟩
    · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy_ne
      exact Function.ne_iff.mpr ⟨⟨i₀, Subgraph.verts_top ▸ Set.mem_univ i₀⟩, hi₀⟩
    · have hw : ∀ v : H.verts,
          ({ ground := H.coe, sign := SH.sign } : SimpleGraph.SignedGraph H.verts).adjMatrix ℂ u
            v = k4Minus.adjMatrix ℂ u.1 v.1 := by
        intro v
        by_cases huv : u = v
        · subst huv
          simp
        · have huv' : u.1 ≠ v.1 := Subtype.coe_ne_coe.mpr huv
          have hadjH : H.coe.Adj u v := by
            change H.Adj u.1 v.1
            rw [Subgraph.top_adj]
            exact huv'
          have hadjG : k4Minus.ground.Adj u.1 v.1 := huv'
          rw [SimpleGraph.SignedGraph.adjMatrix_apply_of_adj _ ℂ
              (show ({ ground := H.coe, sign := SH.sign } :
                SimpleGraph.SignedGraph H.verts).ground.Adj u v from hadjH),
            k4Minus.adjMatrix_apply_of_adj ℂ hadjG]
          rfl
      let e : H.verts ≃ Fin 4 :=
        { toFun := Subtype.val
          invFun := fun i ↦ ⟨i, Subgraph.verts_top ▸ Set.mem_univ i⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun _ ↦ rfl }
      simp_rw [hw]
      rw [← finsum_comp_equiv e.symm]
      exact hy_eq u.1
  have hInd : 3 = 3 → H.IsInduced := fun _ _ _ _ _ huv ↦ Subgraph.top_adj.mpr huv
  have hβ : ((Real.sqrt 5 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  have hlam : (((5 : ℝ) ^ ((1 : ℝ) / 3) : ℝ) : ℂ) ^ 3 = ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow]
    congr 1
    rw [← Real.rpow_natCast ((5 : ℝ) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul (by norm_num),
      Real.sq_sqrt (by norm_num)]
    norm_num
  exact isEigenvalue_powerHypergraph_of_signedSubgraph (G := G) (H := H) (π := SH.sign) (k := 3)
    (by decide) hInd hβ hS_eig hlam

end HypergraphWitness

section CompleteGraphSpectrum

/-- Every complex eigenvalue `β` of the complete graph `(⊤ : SimpleGraph W)` on a finite type
`W` is either `-1` or `Nat.card W - 1`. -/
theorem eq_neg_one_or_card_sub_one_of_isEigenvalue_ofSimpleGraph_top
    {W : Type*} [Finite W] [DecidableEq W] {β : ℂ}
    (hβ : IsMatrixEigenvalue ((⊤ : SimpleGraph W).adjMatrix ℂ) β) :
    β = -1 ∨ β = (Nat.card W : ℂ) - 1 := by
  cases nonempty_fintype W
  classical
  obtain ⟨y, hy⟩ := (isMatrixEigenvalue_iff _ _).mp hβ
  rw [isMatrixEigenvector_iff] at hy
  obtain ⟨hy_ne, hy_eq⟩ := hy
  let S : ℂ := ∑ j : W, y j
  have hcoord : ∀ i : W, (β + 1) * y i = S := fun i ↦ by
    have hrow := hy_eq i
    rw [finsum_eq_sum_of_fintype] at hrow
    have hsum : (∑ j : W, (⊤ : SimpleGraph W).adjMatrix ℂ i j * y j) + y i = S := by
      have hterm : ∀ j : W,
          (⊤ : SimpleGraph W).adjMatrix ℂ i j * y j = if i = j then 0 else y j := fun j ↦ by
        simp only [SimpleGraph.adjMatrix_apply, top_adj, ne_eq]
        by_cases hij : i = j <;> simp [hij]
      simp_rw [hterm]
      have hyi : y i = ∑ j : W, if i = j then y j else 0 := by simp
      rw [hyi, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j <;> simp [hij]
    linear_combination -hrow + hsum
  by_cases hβ1 : β = -1
  · exact Or.inl hβ1
  · right
    have hβ1_ne : β + 1 ≠ 0 := fun h ↦ hβ1 (eq_neg_of_add_eq_zero_left h)
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy_ne
    have hS_ne : S ≠ 0 := by
      rw [← hcoord i₀]
      exact mul_ne_zero hβ1_ne hi₀
    have hsum_eq : (β + 1) * S = (Fintype.card W : ℂ) * S := by
      calc
        (β + 1) * S = ∑ i : W, (β + 1) * y i := by rw [Finset.mul_sum]
        _ = ∑ _i : W, S := Finset.sum_congr rfl fun i _ ↦ hcoord i
        _ = (Fintype.card W : ℂ) * S := by simp
    have hcard : β + 1 = (Fintype.card W : ℂ) := mul_right_cancel₀ hS_ne hsum_eq
    rw [Nat.card_eq_fintype_card]
    linear_combination hcard

/-- Every complex eigenvalue of a finite complete graph `(⊤ : SimpleGraph W)` is an integer. -/
theorem exists_int_of_isEigenvalue_ofSimpleGraph_top
    {W : Type*} [Finite W] [DecidableEq W] {β : ℂ}
    (hβ : IsMatrixEigenvalue ((⊤ : SimpleGraph W).adjMatrix ℂ) β) :
    ∃ n : ℤ, β = n := by
  rcases eq_neg_one_or_card_sub_one_of_isEigenvalue_ofSimpleGraph_top hβ with rfl | rfl
  · exact ⟨-1, by norm_num⟩
  · exact ⟨(Nat.card W : ℤ) - 1, by push_cast; rfl⟩

/-- Every induced subgraph `H` of a complete graph `(⊤ : SimpleGraph V)` has underlying coerced
graph `H.coe = ⊤`. -/
theorem isInduced_top_coe_eq_top {V : Type*} {H : (⊤ : SimpleGraph V).Subgraph}
    (hH : H.IsInduced) : H.coe = ⊤ := by
  ext u v
  constructor
  · intro huv
    exact H.coe.ne_of_adj huv
  · intro huv
    exact hH u.2 v.2 (Subtype.coe_ne_coe.mpr huv)

/-- Every complex eigenvalue of an induced subgraph of a finite complete graph
`(⊤ : SimpleGraph V)` is an integer. -/
theorem exists_int_of_isEigenvalue_induced_subgraph_top {V : Type*} [Finite V]
    {H : (⊤ : SimpleGraph V).Subgraph} (hH : H.IsInduced) {β : ℂ}
    (hβ : IsMatrixEigenvalue (H.coe.toAllPos.adjMatrix ℂ) β) :
    ∃ n : ℤ, β = n := by
  classical
  have hcoe := isInduced_top_coe_eq_top hH
  have hmat : H.coe.toAllPos.adjMatrix ℂ = (⊤ : SimpleGraph H.verts).adjMatrix ℂ := by
    ext i j
    by_cases hij : H.coe.Adj i j
    · have hij' : (⊤ : SimpleGraph H.verts).Adj i j := H.coe.ne_of_adj hij
      rw [SimpleGraph.SignedGraph.adjMatrix_apply_of_adj _ ℂ hij, SimpleGraph.adjMatrix_apply,
        ite_eq_left hij', SimpleGraph.SignedGraph.edgeSign_toAllPos, Units.val_one, Int.cast_one]
    · have hij' : ¬ (⊤ : SimpleGraph H.verts).Adj i j := by rwa [← hcoe]
      rw [SimpleGraph.SignedGraph.adjMatrix_apply_of_not_adj _ ℂ hij, SimpleGraph.adjMatrix_apply,
        ite_eq_right hij']
  rw [hmat] at hβ
  exact exists_int_of_isEigenvalue_ofSimpleGraph_top hβ

end CompleteGraphSpectrum

section CounterexampleStatement

/-- The Cardoso–Hoppen–Trevisan unsigned-subgraph spectral claim for `G` and `k`:
`lam : ℂ` is an eigenvalue of `G.powerHypergraph k` iff some subgraph `H` of `G` (required to be
induced when `k = 3`) has a complex eigenvalue `β` satisfying `β ^ 2 = lam ^ k`. -/
def CardosoHoppenTrevisanClaim {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∀ lam : ℂ,
    Hypermatrix.IsEigenvalue (R := ℂ) ((G.powerHypergraph k).adjTensor k).toComplex lam ↔
      ∃ (H : G.Subgraph), (k = 3 → H.IsInduced) ∧
        ∃ β : ℂ, IsMatrixEigenvalue (H.coe.toAllPos.adjMatrix ℂ) β ∧
          β ^ 2 = lam ^ k

/-- Definitional expansion of `CardosoHoppenTrevisanClaim`. -/
theorem cardosoHoppenTrevisanClaim_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    CardosoHoppenTrevisanClaim G k =
      ∀ lam : ℂ,
        Hypermatrix.IsEigenvalue (R := ℂ) ((G.powerHypergraph k).adjTensor k).toComplex lam ↔
          ∃ (H : G.Subgraph), (k = 3 → H.IsInduced) ∧
            ∃ β : ℂ, IsMatrixEigenvalue (H.coe.toAllPos.adjMatrix ℂ) β ∧
              β ^ 2 = lam ^ k :=
  rfl

/-- Characterization of `CardosoHoppenTrevisanClaim`. -/
@[simp, grind =]
theorem cardosoHoppenTrevisanClaim_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    CardosoHoppenTrevisanClaim G k ↔
      ∀ lam : ℂ,
        Hypermatrix.IsEigenvalue (R := ℂ) ((G.powerHypergraph k).adjTensor k).toComplex lam ↔
          ∃ (H : G.Subgraph), (k = 3 → H.IsInduced) ∧
            ∃ β : ℂ, IsMatrixEigenvalue (H.coe.toAllPos.adjMatrix ℂ) β ∧
              β ^ 2 = lam ^ k :=
  Iff.rfl

/-- Counterexample refuting `CardosoHoppenTrevisanClaim` on `K₄` with `k = 3`:
`K₄^{(3)}` has eigenvalue `5^{1/3}`, whereas every induced subgraph of `K₄` only has integer
eigenvalues, none of which can square to `5`. -/
theorem not_cardosoHoppenTrevisanClaim_top_fin_four_three :
    ¬ CardosoHoppenTrevisanClaim (⊤ : SimpleGraph (Fin 4)) 3 := by
  intro h
  rw [cardosoHoppenTrevisanClaim_iff] at h
  obtain ⟨H, hInd, β, hβ, hpow⟩ :=
    (h ((5 : ℝ) ^ ((1 : ℝ) / 3) : ℝ)).mp
      isEigenvalue_powerHypergraph_top_fin_four_three_cbrt_five
  obtain ⟨n, rfl⟩ := exists_int_of_isEigenvalue_induced_subgraph_top (hInd rfl) hβ
  have h5 : (((5 : ℝ) ^ ((1 : ℝ) / 3) : ℝ) : ℂ) ^ 3 = (5 : ℂ) := by
    rw [← Complex.ofReal_pow]
    congr 1
    rw [← Real.rpow_natCast ((5 : ℝ) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h5] at hpow
  have hn : n ^ 2 = 5 := Int.cast_injective (α := ℂ) (by simpa using hpow)
  rcases (by omega : |n| ≤ 2 ∨ 3 ≤ |n|) with hle | hge <;> nlinarith [sq_abs n, abs_nonneg n]

/-- Universal refutation of `CardosoHoppenTrevisanClaim` for complete graphs `K_n` and orders
`k ≥ 3`. -/
theorem not_forall_cardosoHoppenTrevisanClaim :
    ¬ ∀ (n k : ℕ), 3 ≤ k → CardosoHoppenTrevisanClaim (⊤ : SimpleGraph (Fin n)) k :=
  fun h ↦ not_cardosoHoppenTrevisanClaim_top_fin_four_three (h 4 3 (le_refl 3))

end CounterexampleStatement

end Papers.arxiv_2209_03709
