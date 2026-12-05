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
# Characterization of All Eigenvalues of Power Hypergraphs

This module completes the spectral characterization of `k`-power hypergraphs `G.powerHypergraph k`
(`k ≥ 3`) for an arbitrary finite simple graph `G` in `arXiv:2209.03709v2`: a complex number `lam`
is a complex adjacency eigenvalue of `G.powerHypergraph k` if and only if there exists a signed
subgraph `(H, π)` of `G` (induced when `k = 3`) admitting a complex (equivalently, real) eigenvalue
`β` with `β ^ 2 = lam ^ k`.

It also formalizes the Zhou–Sun–Wang–Bu corollaries for unsigned graphs and subgraphs, reality and
nonnegativity of `lam ^ k`, the global-sign-extension form, the explicit `(k = 3)` vs. `(k ≥ 4)`
two-branch formulation, the square-root and sign-negation remark of Section 1, a concrete `K₃`
witness separating individual signed subgraphs for `2` and `-2`, and a sharp intended-domain
witness on `K₃^{(4)}` demonstrating that the `H.IsInduced` condition must be dropped for `k ≥ 4`.

## Main declarations

- **Auxiliary vertex products and eigenvector algebra**:
  `Papers.arxiv_2209_03709.auxProd`, `Papers.arxiv_2209_03709.auxProd_def`,
  `Papers.arxiv_2209_03709.auxProd_apply`,
  `Papers.arxiv_2209_03709.exists_inl_ne_zero_of_powerHypergraph_isEigenvector`,
  `Papers.arxiv_2209_03709.pow_auxProd_sub_eq_zero_of_isEigenvector`,
  `Papers.arxiv_2209_03709.exists_signedSubgraph_isEigenvalue_of_powerHypergraph_ne_zero`.
- **Main characterization theorems**:
  `Papers.arxiv_2209_03709.isEigenvalue_powerHypergraph_iff`,
  `Papers.arxiv_2209_03709.isEigenvalue_powerHypergraph_iff_cases`,
  `Papers.arxiv_2209_03709.isEigenvalue_powerHypergraph_iff_real`,
  `Papers.arxiv_2209_03709.isEigenvalue_powerHypergraph_iff_globalSign`,
  `Papers.arxiv_2209_03709.exists_signedSubgraph_isEigenvalue_eq_of_sq_eq`.
- **Zhou–Sun–Wang–Bu and spectral reality corollaries**:
  `Papers.arxiv_2209_03709.lam_pow_im_eq_zero_and_re_nonneg_of_isEigenvalue_powerHypergraph`,
  `Papers.arxiv_2209_03709.isEigenvalue_powerHypergraph_of_simpleGraph`,
  `Papers.arxiv_2209_03709.isEigenvalue_powerHypergraph_of_subgraph`.
- **Sharpness and sign-negation witnesses on `K₃`**:
  `Papers.arxiv_2209_03709.p3SubgraphFin3`, `Papers.arxiv_2209_03709.p3SubgraphFin3_verts`,
  `Papers.arxiv_2209_03709.p3SubgraphFin3_adj`,
  `Papers.arxiv_2209_03709.isEigenvalue_powerHypergraph_top_fin_three_four_fourth_root_two`,
  `Papers.arxiv_2209_03709.not_exists_induced_signedSubgraph_top_fin_three_sq_eq_two`,
  `Papers.arxiv_2209_03709.isMatrixEigenvalue_toAllPos_top_fin_three_two`,
  `Papers.arxiv_2209_03709.isMatrixEigenvalue_neg_toAllPos_top_fin_three_neg_two`,
  `Papers.arxiv_2209_03709.isEigenvalue_powerHypergraph_top_fin_three_three_cbrt_four`,
  `Papers.arxiv_2209_03709.not_exists_induced_signedSubgraph_both_two_and_neg_two_fin_three`.

## Source correspondence

Corresponds to `powergraphsignedR.tex` (`arXiv:2209.03709v2`):
- **Theorem  (lines 151–156) and backward proof (lines 270–305)**:
  `Papers.arxiv_2209_03709.auxProd`,
  `Papers.arxiv_2209_03709.exists_inl_ne_zero_of_powerHypergraph_isEigenvector`,
  `Papers.arxiv_2209_03709.pow_auxProd_sub_eq_zero_of_isEigenvector`,
  `Papers.arxiv_2209_03709.exists_signedSubgraph_isEigenvalue_of_powerHypergraph_ne_zero`,
  `Papers.arxiv_2209_03709.isEigenvalue_powerHypergraph_iff`,
  `Papers.arxiv_2209_03709.isEigenvalue_powerHypergraph_iff_cases`,
  `Papers.arxiv_2209_03709.isEigenvalue_powerHypergraph_iff_real`,
  `Papers.arxiv_2209_03709.isEigenvalue_powerHypergraph_iff_globalSign` (matching line 147 and
  `signedSubgraph`).
- **Square-root and sign-negation remark (line 159)**:
  `Papers.arxiv_2209_03709.exists_signedSubgraph_isEigenvalue_eq_of_sq_eq`,
  `Papers.arxiv_2209_03709.isMatrixEigenvalue_toAllPos_top_fin_three_two`,
  `Papers.arxiv_2209_03709.isMatrixEigenvalue_neg_toAllPos_top_fin_three_neg_two`,
  `Papers.arxiv_2209_03709.isEigenvalue_powerHypergraph_top_fin_three_three_cbrt_four`,
  `Papers.arxiv_2209_03709.not_exists_induced_signedSubgraph_both_two_and_neg_two_fin_three`.
- **Zhou–Sun–Wang–Bu corollaries (`\cite[Thm.~16]{Zhou2014Some}`, line 120)**:
  `Papers.arxiv_2209_03709.lam_pow_im_eq_zero_and_re_nonneg_of_isEigenvalue_powerHypergraph`,
  `Papers.arxiv_2209_03709.isEigenvalue_powerHypergraph_of_simpleGraph`,
  `Papers.arxiv_2209_03709.isEigenvalue_powerHypergraph_of_subgraph`.
- **Sharpness of dropping `H.IsInduced` for `k ≥ 4` on `K₃^{(4)}`**:
  `Papers.arxiv_2209_03709.p3SubgraphFin3`,
  `Papers.arxiv_2209_03709.isEigenvalue_powerHypergraph_top_fin_three_four_fourth_root_two`,
  `Papers.arxiv_2209_03709.not_exists_induced_signedSubgraph_top_fin_three_sq_eq_two`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2209_03709

open SimpleGraph

section AuxEquations

/-- Product of the coordinates of `x` on the `k - 2` auxiliary vertices attached to an edge
`e : G.edgeSet` in `G.powerHypergraph k`. -/
def auxProd {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (x : (V ⊕ (G.edgeSet × Fin (k - 2))) → ℂ) (e : G.edgeSet) : ℂ :=
  ∏ t : Fin (k - 2), x (Sum.inr (e, t))

/-- Definitional expansion of `auxProd`. -/
theorem auxProd_def {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (x : (V ⊕ (G.edgeSet × Fin (k - 2))) → ℂ) :
    auxProd G k x = fun e ↦ ∏ t : Fin (k - 2), x (Sum.inr (e, t)) :=
  rfl

@[simp, grind =]
theorem auxProd_apply {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (x : (V ⊕ (G.edgeSet × Fin (k - 2))) → ℂ) (e : G.edgeSet) :
    auxProd G k x e = ∏ t : Fin (k - 2), x (Sum.inr (e, t)) :=
  rfl

/-- Any eigenvector `x` of `G.powerHypergraph k` (`3 ≤ k`) corresponding to a nonzero complex
eigenvalue `lam ≠ 0` is nonzero at some original graph vertex `Sum.inl i`. -/
theorem exists_inl_ne_zero_of_powerHypergraph_isEigenvector {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) {lam : ℂ} (hlam : lam ≠ 0)
    {x : (V ⊕ (G.edgeSet × Fin (k - 2))) → ℂ}
    (hx : Hypermatrix.IsEigenvector (R := ℂ)
      ((G.powerHypergraph k).adjTensor k).toComplex lam x) :
    ∃ i : V, x (Sum.inl i) ≠ 0 := by
  classical
  obtain ⟨hx_ne, _, hinr⟩ := (G.powerHypergraph_isEigenvector_iff (by omega) lam x).mp hx
  by_contra hall
  push Not at hall
  apply hx_ne
  funext v
  rcases v with i | ⟨e, t⟩
  · exact hall i
  · rcases e with ⟨e₀, he₀⟩
    induction e₀ using Sym2.ind with
    | _ i j =>
      have heq := hinr ⟨s(i, j), he₀⟩ i j rfl t
      rw [hall i, zero_mul, zero_mul] at heq
      have hpow : x (Sum.inr (⟨s(i, j), he₀⟩, t)) ^ (k - 1) = 0 :=
        (mul_eq_zero.mp heq).resolve_left hlam
      exact eq_zero_of_pow_eq_zero hpow

/-- For any eigenpair `(lam, x)` of `G.powerHypergraph k` (`3 ≤ k`) and any graph edge
`e = {i, j}`, the auxiliary vertex product satisfies
`auxProd ^ (k - 3) * (lam ^ (k - 2) * auxProd ^ 2 - (x_i * x_j) ^ (k - 2)) = 0`. -/
theorem pow_auxProd_sub_eq_zero_of_isEigenvector {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) {lam : ℂ}
    {x : (V ⊕ (G.edgeSet × Fin (k - 2))) → ℂ}
    (hx : Hypermatrix.IsEigenvector (R := ℂ)
      ((G.powerHypergraph k).adjTensor k).toComplex lam x)
    (e : G.edgeSet) {i j : V} (he : e.1 = s(i, j)) :
    auxProd G k x e ^ (k - 3) *
      (lam ^ (k - 2) * auxProd G k x e ^ 2 - (x (Sum.inl i) * x (Sum.inl j)) ^ (k - 2)) = 0 := by
  classical
  obtain ⟨_, _, hinr⟩ := (G.powerHypergraph_isEigenvector_iff (by omega) lam x).mp hx
  let f : Fin (k - 2) → ℂ := fun t ↦ x (Sum.inr (e, t))
  have hprod_eq :
      (∏ t : Fin (k - 2), (lam * f t ^ (k - 1))) =
        ∏ t : Fin (k - 2), (x (Sum.inl i) * x (Sum.inl j) * ∏ s ∈ Finset.univ.erase t, f s) :=
    Finset.prod_congr rfl fun t _ ↦ hinr e i j he t
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hprod_eq
  have hinner : ∀ t : Fin (k - 2),
      (∏ s ∈ Finset.univ.erase t, f s) = ∏ s : Fin (k - 2), if s = t then 1 else f s := by
    intro t
    rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin (k - 2)))
      (fun s ↦ if s = t then (1 : ℂ) else f s) (Finset.mem_univ t),
      ite_eq_left rfl, one_mul]
    exact Finset.prod_congr rfl fun s hs ↦ (ite_eq_right (Finset.mem_erase.mp hs).1).symm
  have hdouble :
      (∏ t : Fin (k - 2), ∏ s ∈ Finset.univ.erase t, f s) =
        (∏ s : Fin (k - 2), f s) ^ (k - 3) := by
    simp_rw [hinner]
    rw [Finset.prod_comm]
    have hcol : ∀ s : Fin (k - 2),
        (∏ t : Fin (k - 2), if s = t then (1 : ℂ) else f s) = f s ^ (k - 3) := fun s ↦ by
      rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin (k - 2)))
        (fun t ↦ if s = t then (1 : ℂ) else f s) (Finset.mem_univ s),
        ite_eq_left rfl, one_mul]
      rw [Finset.prod_congr rfl fun t ht ↦ ite_eq_right (Finset.mem_erase.mp ht).1.symm,
        Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ,
        Fintype.card_fin, show k - 2 - 1 = k - 3 by omega]
    simp_rw [hcol, Finset.prod_pow]
  rw [hdouble, ← auxProd_apply G k x e] at hprod_eq
  have hpow : auxProd G k x e ^ (k - 1) = auxProd G k x e ^ (k - 3) * auxProd G k x e ^ 2 := by
    rw [← pow_add, show (k - 3) + 2 = k - 1 by omega]
  rw [hpow] at hprod_eq
  linear_combination hprod_eq

private lemma exists_sq_eq_complex (z : ℂ) : ∃ r : ℂ, r ^ 2 = z := by
  by_cases hz : z = 0
  · exact ⟨0, by rw [hz, zero_pow (by decide)]⟩
  · refine ⟨Complex.exp (Complex.log z / 2), ?_⟩
    rw [← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, Complex.exp_log hz]

/-- Every nonzero complex eigenvalue `lam` of `G.powerHypergraph k` (`3 ≤ k`) arises from a
signed subgraph `(H, π)` of `G` (induced when `k = 3`) with complex eigenvalue `β` satisfying
`β ^ 2 = lam ^ k`. -/
theorem exists_signedSubgraph_isEigenvalue_of_powerHypergraph_ne_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) {lam : ℂ} (hlam : lam ≠ 0)
    (hEig : Hypermatrix.IsEigenvalue (R := ℂ)
      ((G.powerHypergraph k).adjTensor k).toComplex lam) :
    ∃ (H : G.Subgraph) (π : H.coe.edgeSet → ℤˣ),
      (k = 3 → H.IsInduced) ∧
      ∃ β : ℂ, IsMatrixEigenvalue
          (({ ground := H.coe, sign := π } : SimpleGraph.SignedGraph H.verts).adjMatrix ℂ) β ∧
        β ^ 2 = lam ^ k := by
  classical
  obtain ⟨x, hx⟩ := hEig
  obtain ⟨_, hinl, _⟩ := (G.powerHypergraph_isEigenvector_iff (by omega) lam x).mp hx
  obtain ⟨i₀, hi₀⟩ := exists_inl_ne_zero_of_powerHypergraph_isEigenvector hk hlam hx
  obtain ⟨sLam, hsLam⟩ := exists_sq_eq_complex lam
  have hsLam_ne : sLam ≠ 0 := fun h0 ↦ hlam (by rw [← hsLam, h0]; norm_num)
  let H : G.Subgraph :=
    { verts := {i : V | x (Sum.inl i) ≠ 0}
      Adj i j := x (Sum.inl i) ≠ 0 ∧ x (Sum.inl j) ≠ 0 ∧
        ∃ h : G.Adj i j, auxProd G k x ⟨s(i, j), h⟩ ≠ 0
      adj_sub := fun ⟨_, _, h, _⟩ ↦ h
      edge_vert := fun ⟨hi, _, _⟩ ↦ hi
      symm.symm i j huv := by
        rcases huv with ⟨hi, hj, h, hne⟩
        refine ⟨hj, hi, h.symm, ?_⟩
        have he : (⟨s(j, i), h.symm⟩ : G.edgeSet) = ⟨s(i, j), h⟩ := Subtype.ext Sym2.eq_swap
        rwa [he] }
  have hInd : k = 3 → H.IsInduced := fun hk3 u hu v hv hadj ↦ by
    refine ⟨hu, hv, hadj, fun hprod0 ↦ ?_⟩
    have heq := pow_auxProd_sub_eq_zero_of_isEigenvector hk hx ⟨s(u, v), hadj⟩ rfl
    have hk3_sub3 : k - 3 = 0 := by omega
    rw [hk3_sub3, hprod0] at heq
    simp only [pow_zero, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_sub, neg_eq_zero] at heq
    exact (mul_eq_zero.mp (eq_zero_of_pow_eq_zero heq)).elim hu hv
  let r : H.verts → ℂ := fun a ↦ (exists_sq_eq_complex (x (Sum.inl a.1))).choose
  have hr : ∀ a : H.verts, r a ^ 2 = x (Sum.inl a.1) := fun a ↦
    (exists_sq_eq_complex (x (Sum.inl a.1))).choose_spec
  have hr_ne : ∀ a : H.verts, r a ≠ 0 := fun a h0 ↦ by
    have ha : x (Sum.inl a.1) ≠ 0 := a.2
    rw [← hr a, h0] at ha
    exact ha (by norm_num)
  let eG : H.coe.edgeSet → G.edgeSet := fun eH ↦
    ⟨Sym2.map Subtype.val eH.1, H.edgeSet_subset (Subgraph.edgeSet_coe.subset eH.2)⟩
  let ratio : H.coe.edgeSet → ℂ := fun eH ↦
    sLam ^ (k - 2) * auxProd G k x (eG eH) / edgeEndProd r eH.1 ^ (k - 2)
  have hratio_sq : ∀ eH : H.coe.edgeSet, ratio eH ^ 2 = 1 := fun eH ↦ by
    rcases eH with ⟨e₀, he₀⟩
    induction e₀ using Sym2.ind with
    | _ a c =>
      have hadjH : H.Adj a.1 c.1 := he₀
      obtain ⟨_, _, hG, hprod_ne⟩ := hadjH
      have heG_eq : eG ⟨s(a, c), he₀⟩ = ⟨s(a.1, c.1), hG⟩ := Subtype.ext rfl
      have haux_ne : auxProd G k x (eG ⟨s(a, c), he₀⟩) ≠ 0 := by rwa [heG_eq]
      have heq := pow_auxProd_sub_eq_zero_of_isEigenvector hk hx (eG ⟨s(a, c), he₀⟩) rfl
      have hfactor : lam ^ (k - 2) * auxProd G k x (eG ⟨s(a, c), he₀⟩) ^ 2 =
          (x (Sum.inl a.1) * x (Sum.inl c.1)) ^ (k - 2) :=
        sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left (pow_ne_zero _ haux_ne))
      have hden_ne : (edgeEndProd r s(a, c) ^ (k - 2)) ^ 2 ≠ 0 := by
        rw [edgeEndProd_mk]
        exact pow_ne_zero _ (pow_ne_zero _ (mul_ne_zero (hr_ne a) (hr_ne c)))
      dsimp only [ratio]
      rw [div_pow, div_eq_one_iff_eq hden_ne, mul_pow, ← pow_mul, ← pow_mul, mul_comm (k - 2) 2,
        pow_mul, hsLam, hfactor, edgeEndProd_mk, ← hr a, ← hr c]
      ring
  let π : H.coe.edgeSet → ℤˣ := fun eH ↦ if ratio eH = 1 then 1 else -1
  have hπ : ∀ eH : H.coe.edgeSet, ((π eH : ℤ) : ℂ) = ratio eH := fun eH ↦ by
    rcases sq_eq_one_iff.mp (hratio_sq eH) with h1 | h1
    · simp [π, h1]
    · dsimp only [π]
      rw [h1]
      norm_num
  let S : SimpleGraph.SignedGraph H.verts := { ground := H.coe, sign := π }
  let β : ℂ := sLam ^ k
  let y : H.verts → ℂ := fun a ↦ r a ^ k
  refine ⟨H, π, hInd, β,
    (isMatrixEigenvalue_iff _ _).mpr
      ⟨y, (isMatrixEigenvector_iff (S.adjMatrix ℂ) β y).mpr ⟨?_, ?_⟩⟩,
    ?_⟩
  · refine Function.ne_iff.mpr ⟨⟨i₀, hi₀⟩, ?_⟩
    exact pow_ne_zero k (hr_ne ⟨i₀, hi₀⟩)
  · intro a
    let i : V := a.1
    have hrowG := hinl i
    have hterm : ∀ j : V,
        (if h : G.Adj i j then
          x (Sum.inl j) * ∏ t : Fin (k - 2), x (Sum.inr (⟨s(i, j), h⟩, t))
        else 0) =
        if hj : j ∈ H.verts then
          (r a ^ (k - 2) / sLam ^ (k - 2)) * (S.adjMatrix ℂ a ⟨j, hj⟩ * y ⟨j, hj⟩)
        else 0 := fun j ↦ by
      by_cases hj : j ∈ H.verts
      · rw [dite_eq_left hj]
        let c : H.verts := ⟨j, hj⟩
        by_cases hadjH : H.Adj i j
        · have hadjG : G.Adj i j := H.adj_sub hadjH
          rw [dite_eq_left hadjG, ← auxProd_apply G]
          let eH : H.coe.edgeSet := ⟨s(a, c), hadjH⟩
          have heG_eq : eG eH = ⟨s(i, j), hadjG⟩ := Subtype.ext rfl
          have hweight : S.adjMatrix ℂ a c = ratio eH := by
            rw [S.adjMatrix_apply_of_adj ℂ (show S.ground.Adj a c from hadjH)]
            exact hπ eH
          rw [hweight]
          dsimp only [ratio]
          rw [heG_eq, edgeEndProd_mk, mul_pow, ← hr c]
          have hrc_k : y c = r c ^ 2 * r c ^ (k - 2) := by
            dsimp only [y]
            rw [← pow_add, show 2 + (k - 2) = k by omega]
          rw [hrc_k]
          have hs_ne : sLam ^ (k - 2) ≠ 0 := pow_ne_zero _ hsLam_ne
          have hra_ne : r a ^ (k - 2) ≠ 0 := pow_ne_zero _ (hr_ne a)
          have hrc_ne : r c ^ (k - 2) ≠ 0 := pow_ne_zero _ (hr_ne c)
          field_simp [hs_ne, hra_ne, hrc_ne]
        · have hnotS : ¬ S.ground.Adj a c := hadjH
          rw [S.adjMatrix_apply_of_not_adj ℂ hnotS, zero_mul, mul_zero]
          split_ifs with hadjG
          · rw [← auxProd_apply G]
            have hprod0 : auxProd G k x ⟨s(i, j), hadjG⟩ = 0 := by
              by_contra hne
              exact hadjH ⟨a.2, hj, hadjG, hne⟩
            rw [hprod0, mul_zero]
          · rfl
      · rw [dite_eq_right hj]
        split_ifs with hadjG
        · have hxj : x (Sum.inl j) = 0 := by
            by_contra hne
            exact hj hne
          rw [hxj, zero_mul]
        · rfl
    simp_rw [hterm] at hrowG
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j : V ↦ j ∈ H.verts)] at hrowG
    have hsecond :
        ∑ j : {v : V // v ∉ H.verts},
          (if hj : j.1 ∈ H.verts then
            (r a ^ (k - 2) / sLam ^ (k - 2)) * (S.adjMatrix ℂ a ⟨j.1, hj⟩ * y ⟨j.1, hj⟩)
          else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ dite_eq_right j.2
    have hfirst :
        ∑ j : H.verts,
          (if hj : j.1 ∈ H.verts then
            (r a ^ (k - 2) / sLam ^ (k - 2)) * (S.adjMatrix ℂ a ⟨j.1, hj⟩ * y ⟨j.1, hj⟩)
          else 0) =
        ∑ c : H.verts,
          (r a ^ (k - 2) / sLam ^ (k - 2)) * (S.adjMatrix ℂ a c * y c) :=
      Finset.sum_congr rfl fun c _ ↦ dite_eq_left c.2
    rw [hsecond, add_zero, hfirst, ← Finset.mul_sum] at hrowG
    have hlhs : lam * x (Sum.inl i) ^ (k - 1) =
        (r a ^ (k - 2) / sLam ^ (k - 2)) * (β * y a) := by
      rw [← hsLam, ← hr a, ← pow_mul, show 2 * (k - 1) = (k - 2) + k by omega, pow_add]
      have hsLam_k : sLam ^ k = sLam ^ 2 * sLam ^ (k - 2) := by
        rw [← pow_add, show 2 + (k - 2) = k by omega]
      have hs_ne : sLam ^ (k - 2) ≠ 0 := pow_ne_zero _ hsLam_ne
      dsimp only [β, y]
      rw [hsLam_k]
      field_simp [hs_ne]
    rw [hlhs] at hrowG
    have hcoeff_ne : r a ^ (k - 2) / sLam ^ (k - 2) ≠ 0 :=
      div_ne_zero (pow_ne_zero _ (hr_ne a)) (pow_ne_zero _ hsLam_ne)
    rw [finsum_eq_sum_of_fintype]
    exact (mul_left_cancel₀ hcoeff_ne hrowG).symm
  · dsimp only [β]
    rw [← pow_mul, mul_comm k 2, pow_mul, hsLam]

end AuxEquations

section MainTheorem

/-- **Main spectral characterization (`k ≥ 3`)**: a complex number `lam` is a complex adjacency
eigenvalue of `G.powerHypergraph k` if and only if some signed subgraph `(H, π)` of `G` (induced
when `k = 3`) has a complex eigenvalue `β` such that `β ^ 2 = lam ^ k`. -/
theorem isEigenvalue_powerHypergraph_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) (lam : ℂ) :
    Hypermatrix.IsEigenvalue (R := ℂ) ((G.powerHypergraph k).adjTensor k).toComplex lam ↔
      ∃ (H : G.Subgraph) (π : H.coe.edgeSet → ℤˣ), (k = 3 → H.IsInduced) ∧
        ∃ β : ℂ, IsMatrixEigenvalue
            (({ ground := H.coe, sign := π } : SimpleGraph.SignedGraph H.verts).adjMatrix ℂ) β ∧
          β ^ 2 = lam ^ k := by
  classical
  by_cases hlam : lam = 0
  · subst hlam
    constructor
    · rintro ⟨x, hx_ne, _⟩
      obtain ⟨v, _⟩ := Function.ne_iff.mp hx_ne
      have hv₀ : Nonempty V := by
        rcases v with i | ⟨e, _⟩
        · exact ⟨i⟩
        · rcases e with ⟨e₀, _⟩
          induction e₀ using Sym2.ind with
          | _ i _ => exact ⟨i⟩
      obtain ⟨v₀⟩ := hv₀
      let H : G.Subgraph := (⊤ : G.Subgraph).induce {v₀}
      have hInd : H.IsInduced := fun _ hu _ hv huv ↦ by
        simpa [H, Subgraph.induce_adj] using ⟨hu, hv, huv⟩
      let S : SimpleGraph.SignedGraph H.verts := { ground := H.coe, sign := fun _ ↦ 1 }
      have hv₀_mem : v₀ ∈ H.verts := Set.mem_singleton v₀
      have hEig0 : IsMatrixEigenvalue (S.adjMatrix ℂ) 0 := by
        refine (isMatrixEigenvalue_iff _ _).mpr
          ⟨fun _ ↦ 1, (isMatrixEigenvector_iff (S.adjMatrix ℂ) 0 _).mpr ?_⟩
        refine ⟨Function.ne_iff.mpr ⟨⟨v₀, hv₀_mem⟩, one_ne_zero⟩, fun u ↦ ?_⟩
        rw [zero_mul]
        refine finsum_eq_zero_of_forall_eq_zero fun w ↦ ?_
        have hwu : w = u := Subtype.ext (by
          have hu_eq : u.1 = v₀ := u.2
          have hw_eq : w.1 = v₀ := w.2
          exact hw_eq.trans hu_eq.symm)
        rw [hwu, S.adjMatrix_apply_self, zero_mul]
      exact ⟨H, fun _ ↦ 1, fun _ ↦ hInd, 0, hEig0, by simp [show k ≠ 0 by omega]⟩
    · rintro ⟨H, _, _, _, hEig, _⟩
      obtain ⟨y, hy⟩ := (isMatrixEigenvalue_iff _ _).mp hEig
      obtain ⟨hy_ne, _⟩ := (isMatrixEigenvector_iff _ _ _).mp hy
      obtain ⟨⟨v₀, _⟩, _⟩ := Function.ne_iff.mp hy_ne
      have hnonempty : Nonempty (V ⊕ (G.edgeSet × Fin (k - 2))) := ⟨Sum.inl v₀⟩
      exact Hypergraph.zero_isEigenvalue_toComplex_adjTensor hk
        (G.isUniform_powerHypergraph (by omega))
  · constructor
    · exact exists_signedSubgraph_isEigenvalue_of_powerHypergraph_ne_zero G hk hlam
    · rintro ⟨H, π, hInd, β, hEig, hsq⟩
      have hβ : β ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow (by decide)] at hsq
        exact pow_ne_zero k hlam hsq.symm
      exact isEigenvalue_powerHypergraph_of_signedSubgraph hk hInd hβ hEig hsq.symm

/-- **Two-branch spectral characterization (`k = 3` vs. `k ≥ 4`)**: a complex number `lam` is a
complex adjacency eigenvalue of `G.powerHypergraph k` (`3 ≤ k`) if and only if either `k = 3` and
some signed induced subgraph of `G` has a complex eigenvalue `β` with `β ^ 2 = lam ^ 3`, or
`4 ≤ k` and some signed subgraph of `G` has a complex eigenvalue `β` with `β ^ 2 = lam ^ k`. -/
theorem isEigenvalue_powerHypergraph_iff_cases {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) (lam : ℂ) :
    Hypermatrix.IsEigenvalue (R := ℂ) ((G.powerHypergraph k).adjTensor k).toComplex lam ↔
      (k = 3 ∧ ∃ (H : G.Subgraph) (π : H.coe.edgeSet → ℤˣ), H.IsInduced ∧
        ∃ β : ℂ, IsMatrixEigenvalue
            (({ ground := H.coe, sign := π } : SimpleGraph.SignedGraph H.verts).adjMatrix ℂ) β ∧
          β ^ 2 = lam ^ 3) ∨
      (4 ≤ k ∧ ∃ (H : G.Subgraph) (π : H.coe.edgeSet → ℤˣ),
        ∃ β : ℂ, IsMatrixEigenvalue
            (({ ground := H.coe, sign := π } : SimpleGraph.SignedGraph H.verts).adjMatrix ℂ) β ∧
          β ^ 2 = lam ^ k) := by
  rw [isEigenvalue_powerHypergraph_iff G hk lam]
  by_cases hk3 : k = 3
  · subst hk3
    simp
  · have hk4 : 4 ≤ k := by omega
    simp [hk3, hk4]

/-- **Real-eigenvalue characterization (`k ≥ 3`)**: a complex number `lam` is a complex adjacency
eigenvalue of `G.powerHypergraph k` if and only if some signed subgraph `(H, π)` of `G` (induced
when `k = 3`) has a real eigenvalue `β` such that `(β : ℂ) ^ 2 = lam ^ k`. -/
theorem isEigenvalue_powerHypergraph_iff_real {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) (lam : ℂ) :
    Hypermatrix.IsEigenvalue (R := ℂ) ((G.powerHypergraph k).adjTensor k).toComplex lam ↔
      ∃ (H : G.Subgraph) (π : H.coe.edgeSet → ℤˣ), (k = 3 → H.IsInduced) ∧
        ∃ β : ℝ, IsMatrixEigenvalue
            (({ ground := H.coe, sign := π } : SimpleGraph.SignedGraph H.verts).adjMatrix ℝ) β ∧
          (β : ℂ) ^ 2 = lam ^ k := by
  rw [isEigenvalue_powerHypergraph_iff G hk lam]
  refine exists₂_congr fun H π ↦ and_congr_right fun _ ↦ ?_
  let S : SimpleGraph.SignedGraph H.verts := { ground := H.coe, sign := π }
  constructor
  · rintro ⟨β, hβ, hsq⟩
    have him : β.im = 0 := isReal_of_isMatrixEigenvalue_signedGraph S hβ
    have hcoe : (β.re : ℂ) = β := Complex.ext rfl him.symm
    refine ⟨β.re, (isMatrixEigenvalue_signedGraph_complex_coe_iff_real S β.re).mp ?_, ?_⟩
    · rwa [hcoe]
    · rw [hcoe, hsq]
  · rintro ⟨b, hb, hsq⟩
    exact ⟨(b : ℂ), (isMatrixEigenvalue_signedGraph_complex_coe_iff_real S b).mpr hb, hsq⟩

/-- **Global-sign characterization (`k ≥ 3`)**: a complex number `lam` is a complex adjacency
eigenvalue of `G.powerHypergraph k` if and only if there exist a global edge signing
`πG : G.edgeSet → ℤˣ` and a subgraph `H : G.Subgraph` (induced when `k = 3`) such that the
restricted signed graph `signedSubgraph ({ ground := G, sign := πG }) H` has a real eigenvalue `β`
with `(β : ℂ) ^ 2 = lam ^ k`. -/
theorem isEigenvalue_powerHypergraph_iff_globalSign {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) (lam : ℂ) :
    Hypermatrix.IsEigenvalue (R := ℂ) ((G.powerHypergraph k).adjTensor k).toComplex lam ↔
      ∃ (πG : G.edgeSet → ℤˣ) (H : G.Subgraph), (k = 3 → H.IsInduced) ∧
        ∃ β : ℝ, IsMatrixEigenvalue
            ((signedSubgraph ({ ground := G, sign := πG } : SimpleGraph.SignedGraph V) H).adjMatrix
              ℝ) β ∧
          (β : ℂ) ^ 2 = lam ^ k := by
  rw [isEigenvalue_powerHypergraph_iff_real G hk lam]
  constructor
  · rintro ⟨H, π, hInd, β, hβ, hsq⟩
    obtain ⟨πG, hπG⟩ := exists_extend_sign H π
    exact ⟨πG, H, hInd, β, by rwa [hπG], hsq⟩
  · rintro ⟨πG, H, hInd, β, hβ, hsq⟩
    let S : SimpleGraph.SignedGraph V := { ground := G, sign := πG }
    let SH := signedSubgraph S H
    exact ⟨H, SH.sign, hInd, β, hβ, hsq⟩

/-- Given a complex eigenvalue `lam` of `G.powerHypergraph k` (`3 ≤ k`) and any chosen square root
`β` satisfying `β ^ 2 = lam ^ k`, there exists a signed subgraph `(H, π)` of `G` (induced when
`k = 3`) having `β` as a complex eigenvalue. -/
theorem exists_signedSubgraph_isEigenvalue_eq_of_sq_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) {lam β : ℂ}
    (hEig : Hypermatrix.IsEigenvalue (R := ℂ) ((G.powerHypergraph k).adjTensor k).toComplex
      lam)
    (hsq : β ^ 2 = lam ^ k) :
    ∃ (H : G.Subgraph) (π : H.coe.edgeSet → ℤˣ), (k = 3 → H.IsInduced) ∧
      IsMatrixEigenvalue
        (({ ground := H.coe, sign := π } : SimpleGraph.SignedGraph H.verts).adjMatrix ℂ)
        β := by
  obtain ⟨H, π, hInd, β₀, hβ₀, hsq₀⟩ := (isEigenvalue_powerHypergraph_iff G hk lam).mp hEig
  have hprod : (β - β₀) * (β + β₀) = 0 := by linear_combination hsq - hsq₀
  rcases mul_eq_zero.mp hprod with h | h
  · exact ⟨H, π, hInd, sub_eq_zero.mp h ▸ hβ₀⟩
  · refine ⟨H, -π, hInd, ?_⟩
    rw [eq_neg_of_add_eq_zero_left h]
    exact (isMatrixEigenvalue_neg_signedGraph_iff
      ({ ground := H.coe, sign := π } : SimpleGraph.SignedGraph H.verts) β₀).mpr hβ₀

end MainTheorem

section Corollaries

private lemma top_isInduced {V : Type*} (G : SimpleGraph V) :
    (⊤ : G.Subgraph).IsInduced :=
  fun _ _ _ _ huv ↦ Subgraph.top_adj.mpr huv

/-- For any complex adjacency eigenvalue `lam` of `G.powerHypergraph k` (`3 ≤ k`), the `k`-th
power `lam ^ k` is a nonnegative real number. -/
theorem lam_pow_im_eq_zero_and_re_nonneg_of_isEigenvalue_powerHypergraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) {lam : ℂ}
    (h : Hypermatrix.IsEigenvalue (R := ℂ) ((G.powerHypergraph k).adjTensor k).toComplex lam) :
    (lam ^ k).im = 0 ∧ 0 ≤ (lam ^ k).re := by
  obtain ⟨_, _, _, β, _, hsq⟩ := (isEigenvalue_powerHypergraph_iff_real G hk lam).mp h
  have hreal : lam ^ k = ((β ^ 2 : ℝ) : ℂ) := by
    rw [← hsq]
    push_cast
    rfl
  rw [hreal, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, sq_nonneg β⟩

/-- **Subgraph lifting corollary**: for `3 ≤ k`, if `β` is a complex eigenvalue of the unsigned
subgraph `H` of `G` (induced when `k = 3`), then every complex root `lam` of `lam ^ k = β ^ 2` is
a complex adjacency eigenvalue of `G.powerHypergraph k`. -/
theorem isEigenvalue_powerHypergraph_of_subgraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {H : G.Subgraph} {k : ℕ} (hk : 3 ≤ k) (hInd : k = 3 → H.IsInduced)
    {β lam : ℂ} (hβ : IsMatrixEigenvalue (H.coe.toAllPos.adjMatrix ℂ) β)
    (hlam : lam ^ k = β ^ 2) :
    Hypermatrix.IsEigenvalue (R := ℂ) ((G.powerHypergraph k).adjTensor k).toComplex lam := by
  rw [isEigenvalue_powerHypergraph_iff G hk lam]
  exact ⟨H, fun _ ↦ 1, hInd, β, hβ, hlam.symm⟩

/-- **Zhou–Sun–Wang–Bu graph lifting corollary**: for `3 ≤ k`, if `β` is a complex eigenvalue of
`G`, then every complex root `lam` of `lam ^ k = β ^ 2` is a complex adjacency eigenvalue of
`G.powerHypergraph k`. -/
theorem isEigenvalue_powerHypergraph_of_simpleGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) {β lam : ℂ}
    (hβ : IsMatrixEigenvalue (G.toAllPos.adjMatrix ℂ) β) (hlam : lam ^ k = β ^ 2) :
    Hypermatrix.IsEigenvalue (R := ℂ) ((G.powerHypergraph k).adjTensor k).toComplex lam := by
  classical
  obtain ⟨y, hy⟩ := (isMatrixEigenvalue_iff _ _).mp hβ
  rw [isMatrixEigenvector_iff] at hy
  obtain ⟨hy_ne, hy_eq⟩ := hy
  let H : G.Subgraph := ⊤
  let e : H.verts ≃ V :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, Subgraph.verts_top ▸ Set.mem_univ v⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hEigH : IsMatrixEigenvalue (H.coe.toAllPos.adjMatrix ℂ) β := by
    refine (isMatrixEigenvalue_iff _ _).mpr
      ⟨y ∘ e, (isMatrixEigenvector_iff (H.coe.toAllPos.adjMatrix ℂ) β _).mpr ⟨?_, ?_⟩⟩
    · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy_ne
      exact Function.ne_iff.mpr ⟨e.symm i₀, by simpa [e] using hi₀⟩
    · intro u
      rw [finsum_eq_sum_of_fintype, ← Equiv.sum_comp e.symm]
      have hsum :
          ∑ j : V, H.coe.toAllPos.adjMatrix ℂ u (e.symm j) * (y ∘ e) (e.symm j) =
            ∑ j : V, G.toAllPos.adjMatrix ℂ u.1 j * y j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Function.comp_apply, e.apply_symm_apply]
        by_cases hadj : G.Adj u.1 j
        · have hadjH : H.coe.Adj u (e.symm j) := Subgraph.top_adj.mpr hadj
          rw [H.coe.toAllPos.adjMatrix_apply_of_adj ℂ hadjH,
            G.toAllPos.adjMatrix_apply_of_adj ℂ hadj,
            SimpleGraph.SignedGraph.edgeSign_toAllPos,
            SimpleGraph.SignedGraph.edgeSign_toAllPos]
        · have hnotH : ¬ H.coe.Adj u (e.symm j) := fun h ↦ hadj (H.adj_sub h)
          rw [H.coe.toAllPos.adjMatrix_apply_of_not_adj ℂ hnotH,
            G.toAllPos.adjMatrix_apply_of_not_adj ℂ hadj]
      rw [hsum]
      simpa [finsum_eq_sum_of_fintype, e] using hy_eq u.1
  exact isEigenvalue_powerHypergraph_of_subgraph (G := G) (H := H) hk
    (fun _ ↦ top_isInduced G) hEigH hlam

end Corollaries

section SharpnessWitnesses

/-- Spanning `P₃` subgraph on `Fin 3` obtained by deleting edge `{0, 1}` from `K₃`. -/
def p3SubgraphFin3 : (⊤ : SimpleGraph (Fin 3)).Subgraph where
  verts := Set.univ
  Adj u v := (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  adj_sub {u v} huv := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  edge_vert _ := Set.mem_univ _
  symm.symm u v huv := by
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- Vertex set of `p3SubgraphFin3`. -/
@[simp, grind =]
theorem p3SubgraphFin3_verts : p3SubgraphFin3.verts = Set.univ := rfl

/-- Adjacency characterization of `p3SubgraphFin3`. -/
@[simp, grind =]
theorem p3SubgraphFin3_adj (u v : Fin 3) :
    p3SubgraphFin3.Adj u v ↔
      (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) :=
  Iff.rfl

private lemma fourth_root_two_pow_four : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = 2 := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 4)) 4,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Positive `K₃^{(4)}` witness: `2 ^ (1 / 4)` is a complex adjacency eigenvalue of the `4`-power
hypergraph of `K₃`, lifted from the non-induced spanning subgraph `p3SubgraphFin3` (`P₃`). -/
theorem isEigenvalue_powerHypergraph_top_fin_three_four_fourth_root_two :
    Hypermatrix.IsEigenvalue (R := ℂ)
      (((⊤ : SimpleGraph (Fin 3)).powerHypergraph 4).adjTensor 4).toComplex
      ((2 : ℝ) ^ ((1 : ℝ) / 4) : ℝ) := by
  classical
  let e : p3SubgraphFin3.verts ≃ Fin 3 :=
    { toFun := Subtype.val
      invFun := fun i ↦ ⟨i, p3SubgraphFin3_verts ▸ Set.mem_univ i⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hEigReal : IsMatrixEigenvalue (p3SubgraphFin3.coe.toAllPos.adjMatrix ℝ) (Real.sqrt 2) := by
    let y : p3SubgraphFin3.verts → ℝ := fun v ↦ if v.1 = 2 then Real.sqrt 2 else 1
    refine (isMatrixEigenvalue_iff _ _).mpr ⟨y, (isMatrixEigenvector_iff _ _ _).mpr ⟨?_, ?_⟩⟩
    · exact Function.ne_iff.mpr ⟨⟨0, p3SubgraphFin3_verts ▸ Set.mem_univ 0⟩, by simp [y]⟩
    · intro ⟨i, hi⟩
      rw [finsum_eq_sum_of_fintype, ← Equiv.sum_comp e.symm, Fin.sum_univ_three]
      dsimp only [e, Equiv.coe_fn_symm_mk]
      rw [SimpleGraph.SignedGraph.adjMatrix_toAllPos]
      have hterm : ∀ j : Fin 3,
          p3SubgraphFin3.coe.adjMatrix ℝ ⟨i, hi⟩ ⟨j, p3SubgraphFin3_verts ▸ Set.mem_univ j⟩ =
            if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then
              1
            else 0 := fun j ↦ by
        simp only [SimpleGraph.adjMatrix_apply, Subgraph.coe_adj, p3SubgraphFin3_adj]
      simp_rw [hterm]
      fin_cases i
      · simp [y]
      · simp [y]
      · have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        simp [y, hsq, one_add_one_eq_two]
  have hEigC : IsMatrixEigenvalue (p3SubgraphFin3.coe.toAllPos.adjMatrix ℂ) (Real.sqrt 2 : ℝ) := by
    rw [isMatrixEigenvalue_signedGraph_complex_coe_iff_real]
    exact hEigReal
  have hlam : (((2 : ℝ) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) ^ 4 = (Real.sqrt 2 : ℂ) ^ 2 := by
    calc
      (((2 : ℝ) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) ^ 4
          = ((((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 : ℝ) : ℂ) := by push_cast; rfl
      _ = ((2 : ℝ) : ℂ) := by rw [fourth_root_two_pow_four]
      _ = (((Real.sqrt 2) ^ 2 : ℝ) : ℂ) := by rw [Real.sq_sqrt (by norm_num)]
      _ = (Real.sqrt 2 : ℂ) ^ 2 := by push_cast; rfl
  exact isEigenvalue_powerHypergraph_of_subgraph (G := (⊤ : SimpleGraph (Fin 3)))
    (H := p3SubgraphFin3) (k := 4) (by decide) (fun h ↦ absurd h (by decide))
    hEigC hlam

private lemma signedTriangle_cubic {b s₁₂ s₁₃ s₂₃ z₁ z₂ z₃ : ℝ}
    (hs₁₂ : s₁₂ ^ 2 = 1) (hs₁₃ : s₁₃ ^ 2 = 1) (hs₂₃ : s₂₃ ^ 2 = 1)
    (h₁ : s₁₂ * z₂ + s₁₃ * z₃ = b * z₁)
    (h₂ : s₁₂ * z₁ + s₂₃ * z₃ = b * z₂)
    (h₃ : s₁₃ * z₁ + s₂₃ * z₂ = b * z₃) :
    (b ^ 3 - 3 * b - 2 * s₁₂ * s₁₃ * s₂₃) * z₁ = 0 := by
  have hstep1 : (b ^ 2 - 2) * z₁ = s₂₃ * (s₁₂ * z₃ + s₁₃ * z₂) := by
    calc
      (b ^ 2 - 2) * z₁ = b * (b * z₁) - (s₁₂ ^ 2 + s₁₃ ^ 2) * z₁ := by rw [hs₁₂, hs₁₃]; ring
      _ = b * (s₁₂ * z₂ + s₁₃ * z₃) - (s₁₂ ^ 2 + s₁₃ ^ 2) * z₁ := by rw [h₁]
      _ = s₁₂ * (b * z₂) + s₁₃ * (b * z₃) - (s₁₂ ^ 2 + s₁₃ ^ 2) * z₁ := by ring
      _ = s₁₂ * (s₁₂ * z₁ + s₂₃ * z₃) + s₁₃ * (s₁₃ * z₁ + s₂₃ * z₂) -
            (s₁₂ ^ 2 + s₁₃ ^ 2) * z₁ := by rw [h₂, h₃]
      _ = s₂₃ * (s₁₂ * z₃ + s₁₃ * z₂) := by ring
  have hstep2 : b * (b ^ 2 - 2) * z₁ = 2 * s₁₂ * s₁₃ * s₂₃ * z₁ + b * z₁ := by
    calc
      b * (b ^ 2 - 2) * z₁ = b * ((b ^ 2 - 2) * z₁) := by ring
      _ = s₂₃ * (s₁₂ * (b * z₃) + s₁₃ * (b * z₂)) := by rw [hstep1]; ring
      _ = s₂₃ * (s₁₂ * (s₁₃ * z₁ + s₂₃ * z₂) + s₁₃ * (s₁₂ * z₁ + s₂₃ * z₃)) := by rw [h₂, h₃]
      _ = 2 * s₁₂ * s₁₃ * s₂₃ * z₁ + s₂₃ ^ 2 * (s₁₂ * z₂ + s₁₃ * z₃) := by ring
      _ = 2 * s₁₂ * s₁₃ * s₂₃ * z₁ + b * z₁ := by rw [h₁, hs₂₃, one_mul]
  linear_combination hstep2

private lemma induced_fin_three_card_two_sq_eq_one
    {H : (⊤ : SimpleGraph (Fin 3)).Subgraph} [Fintype H.verts] (π : H.coe.edgeSet → ℤˣ)
    (hInd : H.IsInduced) (hc2 : Fintype.card H.verts = 2) {b : ℝ}
    (hEig : IsMatrixEigenvalue
      (({ ground := H.coe, sign := π } : SimpleGraph.SignedGraph H.verts).adjMatrix ℝ) b) :
    b ^ 2 = 1 := by
  classical
  let S : SimpleGraph.SignedGraph H.verts := { ground := H.coe, sign := π }
  obtain ⟨y, hy⟩ := (isMatrixEigenvalue_iff _ _).mp hEig
  obtain ⟨hy_ne, hy_eq⟩ := (isMatrixEigenvector_iff (S.adjMatrix ℝ) b y).mp hy
  let e : H.verts ≃ Fin 2 := Fintype.equivFinOfCardEq hc2
  let u : H.verts := e.symm 0
  let v : H.verts := e.symm 1
  have huv_ne : u.1 ≠ v.1 := Subtype.val_injective.ne (e.symm.injective.ne (by decide))
  have hadjS : S.ground.Adj u v := hInd u.2 v.2 huv_ne
  let s : ℝ := ((S.edgeSign hadjS : ℤ) : ℝ)
  have hs_sq : s ^ 2 = 1 := by
    dsimp only [s]
    rcases Int.units_eq_one_or (S.edgeSign hadjS) with h1 | h1 <;> simp [h1]
  have huv_adj : S.adjMatrix ℝ u v = s := S.adjMatrix_apply_of_adj ℝ hadjS
  have hvu_adj : S.adjMatrix ℝ v u = s := by
    rw [S.adjMatrix_apply_of_adj ℝ hadjS.symm, S.edgeSign_symm]
  have hu_eq : s * y v = b * y u := by
    have h := hy_eq u
    rw [finsum_eq_sum_of_fintype, ← Equiv.sum_comp e.symm, Fin.sum_univ_two] at h
    simpa [u, v, huv_adj, S.adjMatrix_apply_self] using h
  have hv_eq : s * y u = b * y v := by
    have h := hy_eq v
    rw [finsum_eq_sum_of_fintype, ← Equiv.sum_comp e.symm, Fin.sum_univ_two] at h
    simpa [u, v, hvu_adj, S.adjMatrix_apply_self] using h
  have hyu_eq : (b ^ 2 - 1) * y u = 0 := by
    linear_combination -b * hu_eq - s * hv_eq + y u * hs_sq
  have hyv_eq : (b ^ 2 - 1) * y v = 0 := by
    linear_combination -b * hv_eq - s * hu_eq + y v * hs_sq
  obtain ⟨w, hw_ne⟩ := Function.ne_iff.mp hy_ne
  have hw : e.symm (e w) = w := e.symm_apply_apply w
  obtain ⟨k, hew⟩ : ∃ k : Fin 2, e w = k := ⟨e w, rfl⟩
  fin_cases k
  · have hwu : w = u := by rw [← hw, hew]; rfl
    exact sub_eq_zero.mp ((mul_eq_zero.mp hyu_eq).resolve_right (hwu ▸ hw_ne))
  · have hwv : w = v := by rw [← hw, hew]; rfl
    exact sub_eq_zero.mp ((mul_eq_zero.mp hyv_eq).resolve_right (hwv ▸ hw_ne))

private lemma induced_fin_three_card_three_cubic
    {H : (⊤ : SimpleGraph (Fin 3)).Subgraph} (π : H.coe.edgeSet → ℤˣ) (e : H.verts ≃ Fin 3)
    (hac : H.coe.Adj (e.symm 0) (e.symm 1))
    (had : H.coe.Adj (e.symm 0) (e.symm 2))
    (hcd : H.coe.Adj (e.symm 1) (e.symm 2))
    {b : ℝ}
    (hEig : IsMatrixEigenvalue
      (({ ground := H.coe, sign := π } : SimpleGraph.SignedGraph H.verts).adjMatrix ℝ) b) :
    let S : SimpleGraph.SignedGraph H.verts := { ground := H.coe, sign := π }
    b ^ 3 - 3 * b - 2 * ((S.edgeSign hac : ℤ) : ℝ) *
      ((S.edgeSign had : ℤ) : ℝ) * ((S.edgeSign hcd : ℤ) : ℝ) = 0 := by
  classical
  let S : SimpleGraph.SignedGraph H.verts := { ground := H.coe, sign := π }
  obtain ⟨y, hy⟩ := (isMatrixEigenvalue_iff _ _).mp hEig
  obtain ⟨hy_ne, hy_eq⟩ := (isMatrixEigenvector_iff (S.adjMatrix ℝ) b y).mp hy
  let a : H.verts := e.symm 0
  let c : H.verts := e.symm 1
  let d : H.verts := e.symm 2
  let s₁₂ : ℝ := ((S.edgeSign hac : ℤ) : ℝ)
  let s₁₃ : ℝ := ((S.edgeSign had : ℤ) : ℝ)
  let s₂₃ : ℝ := ((S.edgeSign hcd : ℤ) : ℝ)
  have hs₁₂ : s₁₂ ^ 2 = 1 := by
    dsimp only [s₁₂]
    rcases Int.units_eq_one_or (S.edgeSign hac) with h1 | h1 <;> simp [h1]
  have hs₁₃ : s₁₃ ^ 2 = 1 := by
    dsimp only [s₁₃]
    rcases Int.units_eq_one_or (S.edgeSign had) with h1 | h1 <;> simp [h1]
  have hs₂₃ : s₂₃ ^ 2 = 1 := by
    dsimp only [s₂₃]
    rcases Int.units_eq_one_or (S.edgeSign hcd) with h1 | h1 <;> simp [h1]
  have hac_w : S.adjMatrix ℝ a c = s₁₂ := S.adjMatrix_apply_of_adj ℝ hac
  have had_w : S.adjMatrix ℝ a d = s₁₃ := S.adjMatrix_apply_of_adj ℝ had
  have hcd_w : S.adjMatrix ℝ c d = s₂₃ := S.adjMatrix_apply_of_adj ℝ hcd
  have hca_w : S.adjMatrix ℝ c a = s₁₂ := by
    rw [S.adjMatrix_apply_of_adj ℝ hac.symm, S.edgeSign_symm]
  have hda_w : S.adjMatrix ℝ d a = s₁₃ := by
    rw [S.adjMatrix_apply_of_adj ℝ had.symm, S.edgeSign_symm]
  have hdc_w : S.adjMatrix ℝ d c = s₂₃ := by
    rw [S.adjMatrix_apply_of_adj ℝ hcd.symm, S.edgeSign_symm]
  have ha_eq : s₁₂ * y c + s₁₃ * y d = b * y a := by
    have h := hy_eq a
    rw [finsum_eq_sum_of_fintype, ← Equiv.sum_comp e.symm, Fin.sum_univ_three] at h
    simpa [a, c, d, hac_w, had_w, S.adjMatrix_apply_self] using h
  have hc_eq : s₁₂ * y a + s₂₃ * y d = b * y c := by
    have h := hy_eq c
    rw [finsum_eq_sum_of_fintype, ← Equiv.sum_comp e.symm, Fin.sum_univ_three] at h
    simpa [a, c, d, hca_w, hcd_w, S.adjMatrix_apply_self] using h
  have hd_eq : s₁₃ * y a + s₂₃ * y c = b * y d := by
    have h := hy_eq d
    rw [finsum_eq_sum_of_fintype, ← Equiv.sum_comp e.symm, Fin.sum_univ_three] at h
    simpa [a, c, d, hda_w, hdc_w, S.adjMatrix_apply_self] using h
  have hya : (b ^ 3 - 3 * b - 2 * s₁₂ * s₁₃ * s₂₃) * y a = 0 :=
    signedTriangle_cubic hs₁₂ hs₁₃ hs₂₃ ha_eq hc_eq hd_eq
  have hyc : (b ^ 3 - 3 * b - 2 * s₁₂ * s₁₃ * s₂₃) * y c = 0 := by
    have h := signedTriangle_cubic hs₁₂ hs₂₃ hs₁₃ hc_eq ha_eq (by linarith [hd_eq])
    linear_combination h
  have hyd : (b ^ 3 - 3 * b - 2 * s₁₂ * s₁₃ * s₂₃) * y d = 0 := by
    have h := signedTriangle_cubic hs₁₃ hs₂₃ hs₁₂ hd_eq (by linarith [ha_eq]) (by linarith [hc_eq])
    linear_combination h
  obtain ⟨w, hw_ne⟩ := Function.ne_iff.mp hy_ne
  have hw : e.symm (e w) = w := e.symm_apply_apply w
  obtain ⟨k, hew⟩ : ∃ k : Fin 3, e w = k := ⟨e w, rfl⟩
  fin_cases k
  · have hwa : w = a := by rw [← hw, hew]; rfl
    exact (mul_eq_zero.mp hya).resolve_right (hwa ▸ hw_ne)
  · have hwc : w = c := by rw [← hw, hew]; rfl
    exact (mul_eq_zero.mp hyc).resolve_right (hwc ▸ hw_ne)
  · have hwd : w = d := by rw [← hw, hew]; rfl
    exact (mul_eq_zero.mp hyd).resolve_right (hwd ▸ hw_ne)

/-- Sharpness of dropping `H.IsInduced` for `k ≥ 4`: no induced signed subgraph of `K₃` admits an
eigenvalue `β` satisfying `β ^ 2 = (2 ^ (1 / 4)) ^ 4 = 2`. -/
theorem not_exists_induced_signedSubgraph_top_fin_three_sq_eq_two :
    ¬ ∃ (H : (⊤ : SimpleGraph (Fin 3)).Subgraph) (π : H.coe.edgeSet → ℤˣ) (β : ℂ),
      H.IsInduced ∧
        IsMatrixEigenvalue
          (({ ground := H.coe, sign := π } : SimpleGraph.SignedGraph H.verts).adjMatrix ℂ) β ∧
        β ^ 2 = (((2 : ℝ) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) ^ 4 := by
  classical
  rintro ⟨H, π, β, hInd, hEig, hsq⟩
  let S : SimpleGraph.SignedGraph H.verts := { ground := H.coe, sign := π }
  have him : β.im = 0 := isReal_of_isMatrixEigenvalue_signedGraph S hEig
  let b : ℝ := β.re
  have hb_coe : (b : ℂ) = β := Complex.ext rfl him.symm
  have hEig_real : IsMatrixEigenvalue (S.adjMatrix ℝ) b :=
    (isMatrixEigenvalue_signedGraph_complex_coe_iff_real S b).mp (hb_coe ▸ hEig)
  have hb_sq_coe : ((b ^ 2 : ℝ) : ℂ) = ((2 : ℝ) : ℂ) := by
    calc
      ((b ^ 2 : ℝ) : ℂ) = (b : ℂ) ^ 2 := by push_cast; rfl
      _ = β ^ 2 := by rw [hb_coe]
      _ = (((2 : ℝ) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) ^ 4 := hsq
      _ = ((((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 : ℝ) : ℂ) := by push_cast; rfl
      _ = ((2 : ℝ) : ℂ) := by rw [fourth_root_two_pow_four]
  have hb_sq : b ^ 2 = 2 := Complex.ofReal_injective hb_sq_coe
  have hcard_le : Fintype.card H.verts ≤ 3 := by
    simpa using Fintype.card_le_of_injective (Subtype.val : H.verts → Fin 3) Subtype.val_injective
  by_cases hle1 : Fintype.card H.verts ≤ 1
  · have : Subsingleton H.verts := Fintype.card_le_one_iff_subsingleton.mp hle1
    have hb0 : b = 0 := eq_zero_of_isMatrixEigenvalue_signedGraph_of_subsingleton S hEig_real
    rw [hb0] at hb_sq
    norm_num at hb_sq
  · have hcases : Fintype.card H.verts = 2 ∨ Fintype.card H.verts = 3 := by omega
    rcases hcases with hc2 | hc3
    · have hb1 := induced_fin_three_card_two_sq_eq_one π hInd hc2 hEig_real
      linarith
    · let e : H.verts ≃ Fin 3 := Fintype.equivFinOfCardEq hc3
      have hac : H.coe.Adj (e.symm 0) (e.symm 1) :=
        hInd (e.symm 0).2 (e.symm 1).2
          (Subtype.val_injective.ne (e.symm.injective.ne (by decide)))
      have had : H.coe.Adj (e.symm 0) (e.symm 2) :=
        hInd (e.symm 0).2 (e.symm 2).2
          (Subtype.val_injective.ne (e.symm.injective.ne (by decide)))
      have hcd : H.coe.Adj (e.symm 1) (e.symm 2) :=
        hInd (e.symm 1).2 (e.symm 2).2
          (Subtype.val_injective.ne (e.symm.injective.ne (by decide)))
      have hcubic := induced_fin_three_card_three_cubic π e hac had hcd hEig_real
      dsimp only at hcubic
      let s₁₂ : ℝ := ((S.edgeSign hac : ℤ) : ℝ)
      let s₁₃ : ℝ := ((S.edgeSign had : ℤ) : ℝ)
      let s₂₃ : ℝ := ((S.edgeSign hcd : ℤ) : ℝ)
      have hs₁₂ : s₁₂ ^ 2 = 1 := by
        dsimp only [s₁₂]
        rcases Int.units_eq_one_or (S.edgeSign hac) with h1 | h1 <;> simp [h1]
      have hs₁₃ : s₁₃ ^ 2 = 1 := by
        dsimp only [s₁₃]
        rcases Int.units_eq_one_or (S.edgeSign had) with h1 | h1 <;> simp [h1]
      have hs₂₃ : s₂₃ ^ 2 = 1 := by
        dsimp only [s₂₃]
        rcases Int.units_eq_one_or (S.edgeSign hcd) with h1 | h1 <;> simp [h1]
      have hcontra : (2 : ℝ) = 4 := by
        calc
          (2 : ℝ) = b ^ 2 := hb_sq.symm
          _ = (-b) ^ 2 := by ring
          _ = (b ^ 3 - 3 * b) ^ 2 := by rw [show b ^ 3 - 3 * b = -b by linear_combination b * hb_sq]
          _ = (2 * s₁₂ * s₁₃ * s₂₃) ^ 2 := by rw [sub_eq_zero.mp hcubic]
          _ = 4 * s₁₂ ^ 2 * s₁₃ ^ 2 * s₂₃ ^ 2 := by ring
          _ = 4 := by rw [hs₁₂, hs₁₃, hs₂₃]; ring
      norm_num at hcontra

/-- `2` is a complex eigenvalue of `(⊤ : SimpleGraph (Fin 3)).toAllPos.adjMatrix ℂ`. -/
theorem isMatrixEigenvalue_toAllPos_top_fin_three_two :
    IsMatrixEigenvalue ((⊤ : SimpleGraph (Fin 3)).toAllPos.adjMatrix ℂ) 2 := by
  refine (isMatrixEigenvalue_iff _ _).mpr
    ⟨fun _ ↦ 1, (isMatrixEigenvector_iff _ _ _).mpr ⟨?_, fun i ↦ ?_⟩⟩
  · exact Function.ne_iff.mpr ⟨0, one_ne_zero⟩
  · rw [finsum_eq_sum_of_fintype, Fin.sum_univ_three]
    have hoff : ∀ {a b : Fin 3}, a ≠ b →
        (⊤ : SimpleGraph (Fin 3)).toAllPos.adjMatrix ℂ a b = 1 := fun hab ↦ by
      rw [SimpleGraph.SignedGraph.adjMatrix_apply_of_adj _ ℂ hab,
        SimpleGraph.SignedGraph.edgeSign_toAllPos]
      norm_num
    fin_cases i <;> simp [hoff, one_add_one_eq_two]

/-- By global sign negation, `-2` is a complex eigenvalue of
`-(⊤ : SimpleGraph (Fin 3)).toAllPos`. -/
theorem isMatrixEigenvalue_neg_toAllPos_top_fin_three_neg_two :
    IsMatrixEigenvalue ((-(⊤ : SimpleGraph (Fin 3)).toAllPos).adjMatrix ℂ) (-2) :=
  (isMatrixEigenvalue_neg_signedGraph_iff (⊤ : SimpleGraph (Fin 3)).toAllPos 2).mpr
    isMatrixEigenvalue_toAllPos_top_fin_three_two

/-- `4 ^ (1 / 3)` is a complex adjacency eigenvalue of
`(⊤ : SimpleGraph (Fin 3)).powerHypergraph 3`, lifted from the eigenvalue `2` of `K₃`. -/
theorem isEigenvalue_powerHypergraph_top_fin_three_three_cbrt_four :
    Hypermatrix.IsEigenvalue (R := ℂ)
      (((⊤ : SimpleGraph (Fin 3)).powerHypergraph 3).adjTensor 3).toComplex
      ((4 : ℝ) ^ ((1 : ℝ) / 3) : ℝ) := by
  have hlam : (((4 : ℝ) ^ ((1 : ℝ) / 3) : ℝ) : ℂ) ^ 3 = (2 : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, ← Real.rpow_natCast ((4 : ℝ) ^ ((1 : ℝ) / 3)) 3,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  exact isEigenvalue_powerHypergraph_of_simpleGraph (by decide)
    isMatrixEigenvalue_toAllPos_top_fin_three_two hlam

/-- No single induced signed subgraph `(H, π)` of `K₃` admits both `2` and `-2` as complex
eigenvalues. -/
theorem not_exists_induced_signedSubgraph_both_two_and_neg_two_fin_three :
    ¬ ∃ (H : (⊤ : SimpleGraph (Fin 3)).Subgraph) (π : H.coe.edgeSet → ℤˣ),
      H.IsInduced ∧
        IsMatrixEigenvalue
          (({ ground := H.coe, sign := π } : SimpleGraph.SignedGraph H.verts).adjMatrix ℂ) 2 ∧
        IsMatrixEigenvalue
          (({ ground := H.coe, sign := π } : SimpleGraph.SignedGraph H.verts).adjMatrix ℂ)
            (-2) := by
  classical
  rintro ⟨H, π, hInd, h2, hneg2⟩
  let S : SimpleGraph.SignedGraph H.verts := { ground := H.coe, sign := π }
  have h2R : IsMatrixEigenvalue (S.adjMatrix ℝ) 2 :=
    (isMatrixEigenvalue_signedGraph_complex_coe_iff_real S 2).mp (by norm_num; exact h2)
  have hneg2R : IsMatrixEigenvalue (S.adjMatrix ℝ) (-2) :=
    (isMatrixEigenvalue_signedGraph_complex_coe_iff_real S (-2)).mp (by norm_num; exact hneg2)
  have hcard_le : Fintype.card H.verts ≤ 3 := by
    simpa using Fintype.card_le_of_injective (Subtype.val : H.verts → Fin 3) Subtype.val_injective
  by_cases hle1 : Fintype.card H.verts ≤ 1
  · have : Subsingleton H.verts := Fintype.card_le_one_iff_subsingleton.mp hle1
    have h0 : (2 : ℝ) = 0 := eq_zero_of_isMatrixEigenvalue_signedGraph_of_subsingleton S h2R
    norm_num at h0
  · have hcases : Fintype.card H.verts = 2 ∨ Fintype.card H.verts = 3 := by omega
    rcases hcases with hc2 | hc3
    · have hb1 := induced_fin_three_card_two_sq_eq_one π hInd hc2 h2R
      norm_num at hb1
    · let e : H.verts ≃ Fin 3 := Fintype.equivFinOfCardEq hc3
      have hac : H.coe.Adj (e.symm 0) (e.symm 1) :=
        hInd (e.symm 0).2 (e.symm 1).2
          (Subtype.val_injective.ne (e.symm.injective.ne (by decide)))
      have had : H.coe.Adj (e.symm 0) (e.symm 2) :=
        hInd (e.symm 0).2 (e.symm 2).2
          (Subtype.val_injective.ne (e.symm.injective.ne (by decide)))
      have hcd : H.coe.Adj (e.symm 1) (e.symm 2) :=
        hInd (e.symm 1).2 (e.symm 2).2
          (Subtype.val_injective.ne (e.symm.injective.ne (by decide)))
      have hcubic_pos := induced_fin_three_card_three_cubic π e hac had hcd h2R
      have hcubic_neg := induced_fin_three_card_three_cubic π e hac had hcd hneg2R
      linarith

end SharpnessWitnesses

end Papers.arxiv_2209_03709
