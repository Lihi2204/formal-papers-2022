module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Xiong, Gui-Xian Tian, Shu-Yu Cui, "More
   on minors of Hermitian (quasi-)Laplacian matrix of the second kind for mixed graphs",
   arXiv:2207.07214, https://arxiv.org/abs/2207.07214. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07214.ErrataMatchingsMinors

/-!
# Case-1 Counterexamples for Non-Principal Minors (Erratum 5, Theorems 3.5–3.6)

Formalizes the finite connected counterexamples proving Erratum 5 documented in
`README.md#formalization-notes`:

- **Swapped `b - a` and missing `(-1)^(m - 1)`**: on `dirP3` (`0 → 1 → 2`) with `V₁ = {0, 1}` and
  `V₂ = {1, 2}`, the literal expressions in Theorems 3.5 and 3.6 disagree with `det L[V₁, V₂]` and
  `det Q[V₁, V₂]` for every vertex ordering `e₁ : Fin 2 ≃ V₁`, `e₂ : Fin 2 ≃ V₂`.
- **Omitted relative matching permutation sign `ε(Γ)`**: on the pure-digon 4-cycle `digC4`
  (`0 ↔ 1 ↔ 2 ↔ 3 ↔ 0`) with `V₁ = {0, 2}` and `V₂ = {1, 3}`, every matching tree has
  `a = b = 0` and path length `m = 1` (so neither swapped `a/b` nor `(-1)^(m - 1)` is active),
  yet `det L[V₁, V₂] = 0 ≠ 2` and `det Q[V₁, V₂] = 0 ≠ 2` for every `e₁`, `e₂`.

## Main declarations

- `litThm35Sum`, `litThm36Sum`
- `erratum5_thm35_swap_ne`, `erratum5_thm36_swap_ne`
- `digC4`, `digC4_connected`
- `erratum5_thm35_permSign_ne`, `erratum5_thm36_permSign_ne`

## Source correspondence

- `Hermitian__quasi-_Laplacian_matrix_of_the_second_kind.tex`:
  - Theorem 3.5 (lines 507–513): `litThm35Sum`, `erratum5_thm35_swap_ne`,
    `erratum5_thm35_permSign_ne`.
  - Theorem 3.6 (lines 515–521): `litThm36Sum`, `erratum5_thm36_swap_ne`,
    `erratum5_thm36_permSign_ne`.
-/

public section

open Finset SimpleGraph
open scoped BigOperators Matrix

namespace Papers.arxiv_2207_07214

/-! ### 1. Literal Paper Statements for Theorems 3.5 and 3.6 -/

section LiteralStatements

/-- Literal right-hand side of Theorem 3.5 (line 509), using swapped exponent `∑ (b - a)` and
omitting both `(-1)^(m - 1)` and the matching permutation sign `ε(Γ)`. -/
noncomputable def litThm35Sum {V : Type*} [Fintype V] [DecidableEq V]
    (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V₁ V₂ : Finset V) : ℂ :=
  ∑ E₁ ∈ generalizedMatchingIFinset X V₁ V₂,
    let Tcomps := matchingTreeComps X V₁ V₂ E₁
    (-omega2) ^ (-(∑ c ∈ Tcomps, matchingTreeArcDiff X V₁ V₂ E₁ c)) *
      (-1 : ℂ) ^ (∑ c ∈ Tcomps, matchingTreeDigonCount X V₁ V₂ E₁ c) *
      ((3 : ℂ) ^ countPhiComps X (V₁ ∩ V₂) E₁ .phi2 *
        (4 : ℂ) ^ countPhiComps X (V₁ ∩ V₂) E₁ .phi3)

/-- Literal right-hand side of Theorem 3.6 (line 517), using swapped exponent `∑ (b - a)` and
omitting both `(-1)^(m - 1)` and the matching permutation sign `ε(Γ)`. -/
noncomputable def litThm36Sum {V : Type*} [Fintype V] [DecidableEq V]
    (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V₁ V₂ : Finset V) : ℂ :=
  ∑ E₁ ∈ generalizedMatchingIIFinset X V₁ V₂,
    let Tcomps := matchingTreeComps X V₁ V₂ E₁
    omega2 ^ (-(∑ c ∈ Tcomps, matchingTreeArcDiff X V₁ V₂ E₁ c)) *
      ((3 : ℂ) ^ countPsiComps X (V₁ ∩ V₂) E₁ .psi2 *
        (4 : ℂ) ^ countPsiComps X (V₁ ∩ V₂) E₁ .psi3)

end LiteralStatements

/-! ### 2. Shared Algebraic, Submatrix, and Component Helpers -/

section Helpers

private lemma sign_mul_omega2_sq_ne_inv_sq (s : ℤˣ) :
    (s : ℂ) * omega2 ^ 2 ≠ omega2 ^ (-2 : ℤ) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using omega2_sq_ne_inv_sq
  · intro heq
    have hre := congrArg Complex.re heq
    have hl : ((-1 : ℤˣ) : ℂ) * omega2 ^ 2 = star omega2 := by
      rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
        omega2_sq, neg_neg]
    have hr : omega2 ^ (-2 : ℤ) = -omega2 := by
      have hsq : (star omega2) ^ 2 = -omega2 := by
        rw [← star_pow, omega2_sq, star_neg, star_star]
      rw [zpow_neg, zpow_ofNat, ← inv_pow, inv_omega2, hsq]
    rw [hl, hr] at hre
    simp at hre
    norm_num at hre

private def pairFin2Equiv {α : Type*} [DecidableEq α] (a b : α) (hab : a ≠ b) :
    Fin 2 ≃ ({a, b} : Finset α) where
  toFun
    | 0 => ⟨a, by simp⟩
    | 1 => ⟨b, by simp⟩
  invFun v := if v.1 = a then 0 else 1
  left_inv i := by fin_cases i <;> simp [hab.symm]
  right_inv v := by
    rcases Finset.mem_insert.mp v.2 with h | h
    · apply Subtype.ext; simp [h]
    · apply Subtype.ext; simp [Finset.mem_singleton.mp h, hab.symm]

private lemma det_of_isolated_row {V : Type*} [Fintype V]
    (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {V' : Finset V} {E' : Finset (Sym2 V)} (hcard : V'.card = E'.card)
    (hsub : E' ⊆ X.underlyingGraph.edgeFinset)
    (M : Matrix V X.underlyingGraph.edgeFinset ℂ) (hzero : ∀ v e, v ∉ e.1 → M v e = 0)
    {v₀ : V} (hv₀ : v₀ ∈ V') (hnot : ∀ e ∈ E', v₀ ∉ e) :
    ∃ (eV : Fin V'.card ≃ V') (eE : Fin V'.card ≃ E'),
      (Matrix.of fun i j : Fin V'.card ↦ M (eV i).1 ⟨(eE j).1, hsub (eE j).2⟩).det = 0 := by
  classical
  let eV : Fin V'.card ≃ V' := (Fintype.equivFinOfCardEq (Fintype.card_coe V')).symm
  let eE : Fin V'.card ≃ E' :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe E').trans hcard.symm)).symm
  refine ⟨eV, eE, Matrix.det_eq_zero_of_row_eq_zero (eV.symm ⟨v₀, hv₀⟩) fun j ↦ ?_⟩
  simp only [Matrix.of_apply, eV.apply_symm_apply]
  exact hzero v₀ ⟨(eE j).1, hsub (eE j).2⟩ (hnot (eE j).1 (eE j).2)

private lemma not_isSubstructureI_of_isolated {V : Type*} [Fintype V]
    (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {V' : Finset V} {E' : Finset (Sym2 V)} {v₀ : V} (hv₀ : v₀ ∈ V') (hnot : ∀ e ∈ E', v₀ ∉ e) :
    ¬ IsSubstructureI X V' E' := by
  classical
  intro hSI
  have hsub := ((isSubstructureI_iff X V' E').mp hSI).1
  have hcard := isSubstructureI_card_eq X hSI
  obtain ⟨o⟩ := DigonOrientation.nonempty X
  obtain ⟨eV, eE, h0⟩ := det_of_isolated_row X hcard hsub (incidenceS X o)
    (fun _ _ h ↦ (isIncidenceS_incidenceS X o).eq_zero_of_notMem h) hv₀ hnot
  have hnorm := norm_det_isIncidenceS_substructure X (isIncidenceS_incidenceS X o) V' E' hsub eV eE
  simp only [hSI, ↓reduceIte, h0, norm_zero] at hnorm
  have hpos : (0 : ℝ) < (Real.sqrt 3) ^ countPhiComps X V' E' .phi2 *
      (2 : ℝ) ^ countPhiComps X V' E' .phi3 :=
    mul_pos (pow_pos (Real.sqrt_pos.mpr (by norm_num)) _) (pow_pos (by norm_num) _)
  exact hpos.ne hnorm

private lemma not_isSubstructureII_of_isolated {V : Type*} [Fintype V]
    (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {V' : Finset V} {E' : Finset (Sym2 V)} {v₀ : V} (hv₀ : v₀ ∈ V') (hnot : ∀ e ∈ E', v₀ ∉ e) :
    ¬ IsSubstructureII X V' E' := by
  classical
  intro hSII
  have hsub := ((isSubstructureII_iff X V' E').mp hSII).1
  have hcard := isSubstructureII_card_eq X hSII
  obtain ⟨eV, eE, h0⟩ := det_of_isolated_row X hcard hsub (incidenceT X)
    (fun _ _ h ↦ (isIncidenceT_incidenceT X).eq_zero_of_notMem h) hv₀ hnot
  have hnorm := norm_det_isIncidenceT_substructure X (isIncidenceT_incidenceT X) V' E' hsub eV eE
  simp only [hSII, ↓reduceIte, h0, norm_zero] at hnorm
  have hpos : (0 : ℝ) < (Real.sqrt 3) ^ countPsiComps X V' E' .psi2 *
      (2 : ℝ) ^ countPsiComps X V' E' .psi3 :=
    mul_pos (pow_pos (Real.sqrt_pos.mpr (by norm_num)) _) (pow_pos (by norm_num) _)
  exact hpos.ne hnorm

private lemma det_two_fin2_ne_zero {V : Type*} [Fintype V]
    (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (M : Matrix V X.underlyingGraph.edgeFinset ℂ)
    (hnorm : ∀ v e, v ∈ e.1 → ‖M v e‖ = 1)
    (hzero : ∀ v e, v ∉ e.1 → M v e = 0)
    {V' : Finset V} {E' : Finset (Sym2 V)} (hsub : E' ⊆ X.underlyingGraph.edgeFinset)
    (eV : Fin 2 ≃ V') (eE : Fin 2 ≃ E')
    (h00 : (eV 0).1 ∈ (eE 0).1) (h11 : (eV 1).1 ∈ (eE 1).1)
    (hoff : (eV 0).1 ∉ (eE 1).1 ∨ (eV 1).1 ∉ (eE 0).1) :
    (Matrix.of fun i j : Fin 2 ↦ M (eV i).1 ⟨(eE j).1, hsub (eE j).2⟩).det ≠ 0 := by
  let A : Matrix V' E' ℂ := Matrix.of fun v e ↦ M v.1 ⟨e.1, hsub e.2⟩
  have hm00 : A (eV 0) (eE 0) ≠ 0 := fun h ↦ by
    have hn := hnorm (eV 0).1 ⟨(eE 0).1, hsub (eE 0).2⟩ h00
    dsimp only [A] at h
    rw [Matrix.of_apply] at h
    rw [h, norm_zero] at hn
    norm_num at hn
  have hm11 : A (eV 1) (eE 1) ≠ 0 := fun h ↦ by
    have hn := hnorm (eV 1).1 ⟨(eE 1).1, hsub (eE 1).2⟩ h11
    dsimp only [A] at h
    rw [Matrix.of_apply] at h
    rw [h, norm_zero] at hn
    norm_num at hn
  have hm0 : A (eV 0) (eE 1) = 0 ∨ A (eV 1) (eE 0) = 0 := hoff.imp
    (fun h ↦ hzero _ ⟨_, hsub (eE 1).2⟩ h) (fun h ↦ hzero _ ⟨_, hsub (eE 0).2⟩ h)
  exact det_submatrix_two_of_entry_zero eV eE A hm00 hm11 hm0 eV eE

private lemma isSubstructurePair_of_two {V : Type*} [Fintype V]
    (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {V' : Finset V} {E' : Finset (Sym2 V)} (hsub : E' ⊆ X.underlyingGraph.edgeFinset)
    (eV : Fin 2 ≃ V') (eE : Fin 2 ≃ E')
    (h00 : (eV 0).1 ∈ (eE 0).1) (h11 : (eV 1).1 ∈ (eE 1).1)
    (hoff : (eV 0).1 ∉ (eE 1).1 ∨ (eV 1).1 ∉ (eE 0).1) :
    IsSubstructureI X V' E' ∧ IsSubstructureII X V' E' := by
  classical
  obtain ⟨o⟩ := DigonOrientation.nonempty X
  refine ⟨?_, ?_⟩
  · have hnz : (Matrix.of fun i j : Fin 2 ↦
        incidenceS X o (eV i).1 ⟨(eE j).1, hsub (eE j).2⟩).det ≠ 0 :=
      det_two_fin2_ne_zero X (incidenceS X o)
        (fun _ _ hv ↦ (isIncidenceS_incidenceS X o).norm_eq_one hv)
        (fun _ _ hv ↦ (isIncidenceS_incidenceS X o).eq_zero_of_notMem hv) hsub eV eE h00 h11 hoff
    have hnorm :=
      norm_det_isIncidenceS_substructure X (isIncidenceS_incidenceS X o) V' E' hsub eV eE
    by_contra hnot
    simp only [hnot, ↓reduceIte, norm_eq_zero] at hnorm
    exact hnz hnorm
  · have hnz : (Matrix.of fun i j : Fin 2 ↦
        incidenceT X (eV i).1 ⟨(eE j).1, hsub (eE j).2⟩).det ≠ 0 :=
      det_two_fin2_ne_zero X (incidenceT X)
        (fun _ _ hv ↦ (isIncidenceT_incidenceT X).norm_eq_one hv)
        (fun _ _ hv ↦ (isIncidenceT_incidenceT X).eq_zero_of_notMem hv) hsub eV eE h00 h11 hoff
    have hnorm := norm_det_isIncidenceT_substructure X (isIncidenceT_incidenceT X) V' E' hsub eV eE
    by_contra hnot
    simp only [hnot, ↓reduceIte, norm_eq_zero] at hnorm
    exact hnz hnorm

private lemma walkForwardCount_eq_zero_of_no_arc {V : Type*} (X : MixedGraph V)
    [DecidableRel X.arc] (hno : ∀ u v, ¬ X.arc u v) {a b : V} (p : X.underlyingGraph.Walk a b) :
    walkForwardCount X p = 0 := by
  induction p with
  | nil => simp
  | @cons x y _ _ q ih => simp [walkForwardCount_cons, hno x y, ih]

private lemma walkBackwardCount_eq_zero_of_no_arc {V : Type*} (X : MixedGraph V)
    [DecidableRel X.arc] (hno : ∀ u v, ¬ X.arc u v) {a b : V} (p : X.underlyingGraph.Walk a b) :
    walkBackwardCount X p = 0 := by
  induction p with
  | nil => simp
  | @cons x y _ _ q ih => simp [walkBackwardCount_cons, hno y x, ih]

private lemma not_isUnicyclicComp_empty {V : Type*} [Fintype V] (X : MixedGraph V)
    (E₁ : Finset (Sym2 V)) (c : (edgeSubgraph X E₁).ConnectedComponent) :
    ¬ IsUnicyclicComp X ∅ E₁ c := by
  intro h
  classical
  rw [isUnicyclicComp_iff] at h
  obtain ⟨w, hw⟩ := c.exists_rep
  exact Finset.notMem_empty w (h.2 ⟨w, hw⟩)

private lemma countPhiComps_empty {V : Type*} [Fintype V] (X : MixedGraph V) [DecidableRel X.arc]
    (E₁ : Finset (Sym2 V)) (k : PhiClass) : countPhiComps X ∅ E₁ k = 0 := by
  classical
  rw [countPhiComps_eq_card X ∅ E₁ k _ (fun _ ↦ Iff.rfl), Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  rintro c hc
  exact not_isUnicyclicComp_empty X E₁ c (Finset.mem_filter.mp hc).2.1

private lemma countPsiComps_empty {V : Type*} [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (E₁ : Finset (Sym2 V)) (k : PsiClass) :
    countPsiComps X ∅ E₁ k = 0 := by
  classical
  rw [countPsiComps_eq_card X ∅ E₁ k _ (fun _ ↦ Iff.rfl), Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  rintro c hc
  exact not_isUnicyclicComp_empty X E₁ c (Finset.mem_filter.mp hc).2.1

end Helpers

/-! ### 3. Erratum 5a: Swapped `b - a` and Missing `(-1)^(m - 1)` on `dirP3` -/

section Erratum5Swap

/-- Decidable digon adjacency for `dirP3`. -/
local instance instDecDirP3Dig' : DecidableRel dirP3.digon.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable False)

/-- Decidable arc relation for `dirP3`. -/
local instance instDecDirP3Arc' : DecidableRel dirP3.arc :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

private lemma dirP3_arc_iff' (u v : Fin 3) :
    dirP3.arc u v ↔ ((u == 0 && v == 1) || (u == 1 && v == 2)) = true := Iff.rfl

private lemma dirP3_edgeFinset_eq' :
    dirP3.underlyingGraph.edgeFinset = {s((0 : Fin 3), 1), s((1 : Fin 3), 2)} := by
  convert dirP3_edgeFinset_eq

private def dirP3EdgeEquiv : Fin 2 ≃ dirP3.underlyingGraph.edgeFinset :=
  (pairFin2Equiv s((0 : Fin 3), 1) s((1 : Fin 3), 2) (by decide)).trans
    (Equiv.subtypeEquivRight fun _ ↦ by rw [dirP3_edgeFinset_eq'])

private lemma dirP3_gm_finset :
    generalizedMatchingIFinset dirP3 {0, 1} {1, 2} = {dirP3.underlyingGraph.edgeFinset} ∧
    generalizedMatchingIIFinset dirP3 {0, 1} {1, 2} = {dirP3.underlyingGraph.edgeFinset} := by
  let e01 := pairFin2Equiv (0 : Fin 3) 1 (by decide)
  let e12 := pairFin2Equiv (1 : Fin 3) 2 (by decide)
  have he0 : (dirP3EdgeEquiv 0).1 = s(0, 1) := rfl
  have he1 : (dirP3EdgeEquiv 1).1 = s(1, 2) := rfl
  have h1 := isSubstructurePair_of_two dirP3 (Subset.refl dirP3.underlyingGraph.edgeFinset)
    e01 dirP3EdgeEquiv (by rw [he0]; decide) (by rw [he1]; decide)
    (Or.inl (by rw [he1]; decide))
  have h2 := isSubstructurePair_of_two dirP3 (Subset.refl dirP3.underlyingGraph.edgeFinset)
    e12 dirP3EdgeEquiv (by rw [he0]; decide) (by rw [he1]; decide)
    (Or.inr (by rw [he0]; decide))
  have hmI : IsGeneralizedMatchingI dirP3 {0, 1} {1, 2} dirP3.underlyingGraph.edgeFinset :=
    (isGeneralizedMatchingI_iff_isSubstructureI dirP3 _ _ _).mpr ⟨h1.1, h2.1⟩
  have hmII : IsGeneralizedMatchingII dirP3 {0, 1} {1, 2} dirP3.underlyingGraph.edgeFinset :=
    (isGeneralizedMatchingII_iff_isSubstructureII dirP3 _ _ _).mpr ⟨h1.2, h2.2⟩
  have hcard : dirP3.underlyingGraph.edgeFinset.card = 2 := by
    rw [dirP3_edgeFinset_eq']; decide
  have h01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  refine ⟨?_, ?_⟩
  · ext E₁
    rw [mem_generalizedMatchingIFinset, Finset.mem_singleton]
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hmI⟩
    have hSI := ((isGeneralizedMatchingI_iff_isSubstructureI dirP3 _ _ E₁).mp h).1
    have hsub := ((isSubstructureI_iff dirP3 _ E₁).mp hSI).1
    have hc := isSubstructureI_card_eq dirP3 hSI
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  · ext E₁
    rw [mem_generalizedMatchingIIFinset, Finset.mem_singleton]
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hmII⟩
    have hSII := ((isGeneralizedMatchingII_iff_isSubstructureII dirP3 _ _ E₁).mp h).1
    have hsub := ((isSubstructureII_iff dirP3 _ E₁).mp hSII).1
    have hc := isSubstructureII_card_eq dirP3 hSII
    exact Finset.eq_of_subset_of_card_le hsub (by omega)

private lemma dirP3_adj01' : dirP3.underlyingGraph.Adj 0 1 :=
  Or.inr (Or.inl ((dirP3_arc_iff' 0 1).mpr rfl))

private lemma dirP3_adj12' : dirP3.underlyingGraph.Adj 1 2 :=
  Or.inr (Or.inl ((dirP3_arc_iff' 1 2).mpr rfl))

private lemma dirP3_matching_eval :
    let E₁ := dirP3.underlyingGraph.edgeFinset
    let Tcomps := matchingTreeComps dirP3 {0, 1} {1, 2} E₁
    (∀ c : (edgeSubgraph dirP3 E₁).ConnectedComponent, (compGraph dirP3 E₁ c).IsTree) ∧
    (∑ c ∈ Tcomps, matchingTreeArcDiff dirP3 {0, 1} {1, 2} E₁ c) = 2 ∧
    (∑ c ∈ Tcomps, matchingTreeDigonCount dirP3 {0, 1} {1, 2} E₁ c) = 0 := by
  intro E₁ Tcomps
  have hedge : edgeSubgraph dirP3 E₁ = dirP3.underlyingGraph := by
    ext u v
    rw [edgeSubgraph_adj]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, SimpleGraph.mem_edgeFinset.mpr h⟩⟩
  have htree : ∀ c : (edgeSubgraph dirP3 E₁).ConnectedComponent,
      (compGraph dirP3 E₁ c).IsTree := fun c ↦ by
    refine ⟨compGraph_connected dirP3 E₁ c, fun u p hp ↦ ?_⟩
    exact dirP3_isTree.isAcyclic _ (hp.map (compHom_injective dirP3 E₁ c))
  let c₀ : (edgeSubgraph dirP3 E₁).ConnectedComponent :=
    (edgeSubgraph dirP3 E₁).connectedComponentMk 0
  have hc_eq : ∀ c : (edgeSubgraph dirP3 E₁).ConnectedComponent, c = c₀ := fun c ↦ by
    obtain ⟨w, rfl⟩ := c.exists_rep
    refine (SimpleGraph.ConnectedComponent.sound ?_).symm
    rw [hedge]
    exact dirP3_connected 0 w
  have hc2 : (2 : Fin 3) ∈ c₀.supp := by
    change (edgeSubgraph dirP3 E₁).connectedComponentMk 2 = c₀
    exact hc_eq _
  have hm0 : IsMatchingTreeComp dirP3 {0, 1} {1, 2} E₁ c₀ := by
    rw [isMatchingTreeComp_iff]
    refine ⟨htree c₀, fun w ↦ by rcases w with ⟨w, _⟩; fin_cases w <;> simp,
      ⟨⟨0, rfl⟩, by dsimp only; decide, fun y hy ↦ Subtype.ext ?_⟩,
      ⟨⟨2, hc2⟩, by dsimp only; decide, fun y hy ↦ Subtype.ext ?_⟩⟩
    · rcases y with ⟨y, _⟩; fin_cases y <;> first | rfl | exact absurd hy (by dsimp only; decide)
    · rcases y with ⟨y, _⟩; fin_cases y <;> first | rfl | exact absurd hy (by dsimp only; decide)
  have hT_eq : Tcomps = {c₀} := by
    ext c
    rw [mem_matchingTreeComps, Finset.mem_singleton]
    exact ⟨fun _ ↦ hc_eq c, fun h ↦ h ▸ hm0⟩
  have hu : (matchingTreeVertexU dirP3 {0, 1} {1, 2} E₁ hm0).1 = 0 := by
    have hm := matchingTreeVertexU_mem dirP3 {0, 1} {1, 2} E₁ hm0
    rcases Finset.mem_sdiff.mp hm with ⟨hu01, hu12⟩
    rcases Finset.mem_insert.mp hu01 with h0 | h1
    · exact h0
    · have h1eq := Finset.mem_singleton.mp h1
      rw [h1eq] at hu12
      exact absurd (by decide) hu12
  have hv : (matchingTreeVertexV dirP3 {0, 1} {1, 2} E₁ hm0).1 = 2 := by
    have hm := matchingTreeVertexV_mem dirP3 {0, 1} {1, 2} E₁ hm0
    rcases Finset.mem_sdiff.mp hm with ⟨hv12, hv01⟩
    rcases Finset.mem_insert.mp hv12 with h1 | h2
    · rw [h1] at hv01
      exact absurd (by decide) hv01
    · exact Finset.mem_singleton.mp h2
  let q := matchingTreePath dirP3 {0, 1} {1, 2} E₁ c₀ hm0
  let p := (treePath (htree c₀) (matchingTreeVertexU dirP3 {0, 1} {1, 2} E₁ hm0)
    (matchingTreeVertexV dirP3 {0, 1} {1, 2} E₁ hm0)).1
  have hq_copy : q = (p.map (compHom dirP3 E₁ c₀)).copy
      (compHom_apply dirP3 E₁ c₀ _) (compHom_apply dirP3 E₁ c₀ _) := by
    dsimp only [q, p]
    rw [matchingTreePath_def]
    rfl
  let p₀ : dirP3.underlyingGraph.Walk 0 2 := .cons dirP3_adj01' (.cons dirP3_adj12' .nil)
  have hq_path : (q.copy hu hv).IsPath := by
    rw [Walk.isPath_copy, hq_copy, Walk.isPath_copy]
    exact (treePath _ _ _).2.map (compHom_injective dirP3 E₁ c₀)
  have hp₀_path : p₀.IsPath := by rw [Walk.isPath_def]; simp [p₀]
  have hq_eq : q.copy hu hv = p₀ :=
    congrArg Subtype.val ((dirP3_isTree.isAcyclic.subsingleton_path 0 2).elim
      ⟨q.copy hu hv, hq_path⟩ ⟨p₀, hp₀_path⟩)
  have ha : walkForwardCount dirP3 q = 2 := by
    rw [← walkForwardCount_copy dirP3 q hu hv, hq_eq, walkForwardCount_cons, walkForwardCount_cons,
      walkForwardCount_nil]
    simp only [dirP3_arc_iff']; decide
  have hb : walkBackwardCount dirP3 q = 0 := by
    rw [← walkBackwardCount_copy dirP3 q hu hv, hq_eq, walkBackwardCount_cons,
      walkBackwardCount_cons, walkBackwardCount_nil]
    simp only [dirP3_arc_iff']; decide
  have hc : walkDigonCount dirP3 q = 0 := by
    rw [← walkDigonCount_copy dirP3 q hu hv, hq_eq, walkDigonCount_cons, walkDigonCount_cons,
      walkDigonCount_nil]
    have hnd01 : ¬ dirP3.digon.Adj 0 1 :=
      dirP3.not_digon_of_arc ((dirP3_arc_iff' 0 1).mpr rfl)
    have hnd12 : ¬ dirP3.digon.Adj 1 2 :=
      dirP3.not_digon_of_arc ((dirP3_arc_iff' 1 2).mpr rfl)
    simp [hnd01, hnd12]
  refine ⟨htree, ?_, ?_⟩
  · rw [hT_eq, Finset.sum_singleton, matchingTreeArcDiff_of_isMatchingTree _ _ _ _ hm0]
    change (walkForwardCount dirP3 q : ℤ) - (walkBackwardCount dirP3 q : ℤ) = 2
    rw [ha, hb]; norm_num
  · rw [hT_eq, Finset.sum_singleton, matchingTreeDigonCount_of_isMatchingTree _ _ _ _ hm0]
    exact hc

private lemma det_submatrix_dirP3_pair (M : Matrix (Fin 3) (Fin 3) ℂ) (a : ℂ)
    (h01 : M 0 1 = a) (h12 : M 1 2 = a) (h02 : M 0 2 = 0)
    (e₁ : Fin 2 ≃ ({0, 1} : Finset (Fin 3))) (e₂ : Fin 2 ≃ ({1, 2} : Finset (Fin 3))) :
    ∃ s : ℤˣ, (M.submatrix (fun i ↦ (e₁ i).1) (fun j ↦ (e₂ j).1)).det = (s : ℂ) * a ^ 2 := by
  let e01 := pairFin2Equiv (0 : Fin 3) 1 (by decide)
  let e12 := pairFin2Equiv (1 : Fin 3) 2 (by decide)
  let σ : Equiv.Perm (Fin 2) := e₁.trans e01.symm
  let τ : Equiv.Perm (Fin 2) := e₂.trans e12.symm
  let M₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ M (e01 i).1 (e12 j).1
  have hsub : M.submatrix (fun i ↦ (e₁ i).1) (fun j ↦ (e₂ j).1) =
      (M₀.submatrix id τ).submatrix σ id := by
    ext i j; simp [M₀, σ, τ]
  refine ⟨Equiv.Perm.sign σ * Equiv.Perm.sign τ, ?_⟩
  rw [hsub, Matrix.det_permute, Matrix.det_permute', Matrix.det_fin_two]
  simp only [M₀, Matrix.of_apply, e01, e12, pairFin2Equiv, Equiv.coe_fn_mk, h01, h12, h02,
    zero_mul, sub_zero, Units.val_mul, Int.cast_mul]
  ring

/-- **Erratum 5a (Theorem 3.5, lines 507–513)**: on `dirP3` (`0 → 1 → 2`) with `V₁ = {0, 1}` and
`V₂ = {1, 2}`, for every vertex ordering `e₁`, `e₂`, `det L[V₁, V₂]` equals `± omega2 ^ 2`,
disagreeing with `litThm35Sum dirP3 V₁ V₂ = omega2 ^ (-2)`. -/
theorem erratum5_thm35_swap_ne
    (e₁ : Fin 2 ≃ ({0, 1} : Finset (Fin 3))) (e₂ : Fin 2 ≃ ({1, 2} : Finset (Fin 3))) :
    ((hermitianLapSecond dirP3).submatrix (fun i ↦ (e₁ i).1) (fun j ↦ (e₂ j).1)).det ≠
      litThm35Sum dirP3 {0, 1} {1, 2} := by
  obtain ⟨htree, harc, hdig⟩ := dirP3_matching_eval
  have hlit : litThm35Sum dirP3 {0, 1} {1, 2} = omega2 ^ (-2 : ℤ) := by
    rw [litThm35Sum, dirP3_gm_finset.1, Finset.sum_singleton]
    dsimp only
    rw [harc, hdig, countPhiComps_eq_zero_of_forall_tree dirP3 _ _ htree,
      countPhiComps_eq_zero_of_forall_tree dirP3 _ _ htree]
    simp only [pow_zero, mul_one]
    rw [show (-omega2 : ℂ) = (-1 : ℂ) * omega2 by ring, mul_zpow]
    norm_num
  have h01 : hermitianLapSecond dirP3 0 1 = -omega2 := by
    have ha : dirP3.arc 0 1 := by decide
    have hnd : ¬ dirP3.digon.Adj 0 1 := dirP3.not_digon_of_arc ha
    rw [hermitianLapSecond_apply_of_ne dirP3 (by decide), hermitianAdjSecond_apply]
    simp [hnd, ha]
  have h12 : hermitianLapSecond dirP3 1 2 = -omega2 := by
    have ha : dirP3.arc 1 2 := by decide
    have hnd : ¬ dirP3.digon.Adj 1 2 := dirP3.not_digon_of_arc ha
    rw [hermitianLapSecond_apply_of_ne dirP3 (by decide), hermitianAdjSecond_apply]
    simp [hnd, ha]
  have h02 : hermitianLapSecond dirP3 0 2 = 0 := by
    rw [hermitianLapSecond_apply_of_ne dirP3 (by decide), hermitianAdjSecond_apply]
    have hnd : ¬ dirP3.digon.Adj 0 2 := by decide
    have ha1 : ¬ dirP3.arc 0 2 := by decide
    have ha2 : ¬ dirP3.arc 2 0 := by decide
    simp [hnd, ha1, ha2]
  obtain ⟨s, hs⟩ := det_submatrix_dirP3_pair (hermitianLapSecond dirP3) (-omega2) h01 h12 h02 e₁ e₂
  rw [hlit, hs, neg_sq]
  exact sign_mul_omega2_sq_ne_inv_sq s

/-- **Erratum 5b (Theorem 3.6, lines 515–521)**: on `dirP3` (`0 → 1 → 2`) with `V₁ = {0, 1}` and
`V₂ = {1, 2}`, for every vertex ordering `e₁`, `e₂`, `det Q[V₁, V₂]` equals `± omega2 ^ 2`,
disagreeing with `litThm36Sum dirP3 V₁ V₂ = omega2 ^ (-2)`. -/
theorem erratum5_thm36_swap_ne
    (e₁ : Fin 2 ≃ ({0, 1} : Finset (Fin 3))) (e₂ : Fin 2 ≃ ({1, 2} : Finset (Fin 3))) :
    ((hermitianQuasiLapSecond dirP3).submatrix (fun i ↦ (e₁ i).1) (fun j ↦ (e₂ j).1)).det ≠
      litThm36Sum dirP3 {0, 1} {1, 2} := by
  obtain ⟨htree, harc, _⟩ := dirP3_matching_eval
  have hlit : litThm36Sum dirP3 {0, 1} {1, 2} = omega2 ^ (-2 : ℤ) := by
    rw [litThm36Sum, dirP3_gm_finset.2, Finset.sum_singleton]
    dsimp only
    rw [harc, countPsiComps_eq_zero_of_forall_tree dirP3 _ _ htree,
      countPsiComps_eq_zero_of_forall_tree dirP3 _ _ htree]
    simp
  have h01 : hermitianQuasiLapSecond dirP3 0 1 = omega2 := by
    have ha : dirP3.arc 0 1 := by decide
    have hnd : ¬ dirP3.digon.Adj 0 1 := dirP3.not_digon_of_arc ha
    rw [hermitianQuasiLapSecond_apply_of_ne dirP3 (by decide), hermitianAdjSecond_apply]
    simp [hnd, ha]
  have h12 : hermitianQuasiLapSecond dirP3 1 2 = omega2 := by
    have ha : dirP3.arc 1 2 := by decide
    have hnd : ¬ dirP3.digon.Adj 1 2 := dirP3.not_digon_of_arc ha
    rw [hermitianQuasiLapSecond_apply_of_ne dirP3 (by decide), hermitianAdjSecond_apply]
    simp [hnd, ha]
  have h02 : hermitianQuasiLapSecond dirP3 0 2 = 0 := by
    rw [hermitianQuasiLapSecond_apply_of_ne dirP3 (by decide), hermitianAdjSecond_apply]
    have hnd : ¬ dirP3.digon.Adj 0 2 := by decide
    have ha1 : ¬ dirP3.arc 0 2 := by decide
    have ha2 : ¬ dirP3.arc 2 0 := by decide
    simp [hnd, ha1, ha2]
  obtain ⟨s, hs⟩ :=
    det_submatrix_dirP3_pair (hermitianQuasiLapSecond dirP3) omega2 h01 h12 h02 e₁ e₂
  rw [hlit, hs]
  exact sign_mul_omega2_sq_ne_inv_sq s

end Erratum5Swap

/-! ### 4. Erratum 5b: Omitted Matching Permutation Sign `ε(Γ)` on `digC4` -/

section Erratum5PermSign

/-- Pure-digon 4-cycle `0 ↔ 1 ↔ 2 ↔ 3 ↔ 0`, isolating the omitted matching permutation sign
`ε(Γ)` in Theorems 3.5–3.6 (since `a = b = 0` and every matching tree has path length `m = 1`). -/
@[expose] def digC4 : MixedGraph (Fin 4) where
  digon :=
    { Adj := fun u v ↦
        ((u == 0 && v == 1) || (u == 1 && v == 0) ||
         (u == 1 && v == 2) || (u == 2 && v == 1) ||
         (u == 2 && v == 3) || (u == 3 && v == 2) ||
         (u == 3 && v == 0) || (u == 0 && v == 3)) = true
      symm := ⟨by decide⟩
      loopless := ⟨by decide⟩ }
  arc _ _ := False
  arc_asymm _ _ h _ := h
  disjoint_digon_arc _ _ _ h := h

/-- Decidable digon adjacency for `digC4`. -/
local instance instDecDigC4Dig : DecidableRel digC4.digon.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

/-- Decidable arc relation for `digC4`. -/
local instance instDecDigC4Arc : DecidableRel digC4.arc :=
  fun _ _ ↦ inferInstanceAs (Decidable False)

private lemma digC4_digon_iff (u v : Fin 4) :
    digC4.digon.Adj u v ↔
      ((u == 0 && v == 1) || (u == 1 && v == 0) ||
       (u == 1 && v == 2) || (u == 2 && v == 1) ||
       (u == 2 && v == 3) || (u == 3 && v == 2) ||
       (u == 3 && v == 0) || (u == 0 && v == 3)) = true := Iff.rfl

theorem digC4_connected : digC4.underlyingGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h01 : digC4.underlyingGraph.Adj 0 1 := Or.inl (by decide)
  have h12 : digC4.underlyingGraph.Adj 1 2 := Or.inl (by decide)
  have h03 : digC4.underlyingGraph.Adj 0 3 := Or.inl (by decide)
  have h0 : ∀ w : Fin 4, digC4.underlyingGraph.Reachable 0 w := fun w ↦ by
    fin_cases w
    · exact Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h03.reachable
  exact (h0 u).symm.trans (h0 v)

private lemma digC4_edgeFinset_eq :
    digC4.underlyingGraph.edgeFinset =
      {s((0 : Fin 4), 1), s(1, 2), s(2, 3), s(3, 0)} := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    fin_cases u <;> fin_cases v <;> decide

private lemma compGraph_isTree_of_two_verts {V : Type*} (X : MixedGraph V) (E₁ : Finset (Sym2 V))
    (c : (edgeSubgraph X E₁).ConnectedComponent) (a b : V)
    (hsub : ∀ w : c.supp, w.1 = a ∨ w.1 = b) : (compGraph X E₁ c).IsTree := by
  classical
  refine ⟨compGraph_connected X E₁ c, fun u p hp ↦ ?_⟩
  have h3 : 3 ≤ p.length := hp.three_le_length
  have hcard : p.support.tail.length ≤ 2 := by
    have hnd := hp.support_nodup
    have hsub_s : p.support.tail.toFinset ⊆
        (if ha : a ∈ c.supp then ({⟨a, ha⟩} : Finset c.supp) else ∅) ∪
        (if hb : b ∈ c.supp then ({⟨b, hb⟩} : Finset c.supp) else ∅) := by
      intro x _
      rcases hsub x with hxa | hxb
      · refine Finset.mem_union_left _ ?_
        have ha : a ∈ c.supp := hxa ▸ x.2
        have hxeq : x = ⟨a, ha⟩ := Subtype.ext hxa
        simp [ha, hxeq]
      · refine Finset.mem_union_right _ ?_
        have hb : b ∈ c.supp := hxb ▸ x.2
        have hxeq : x = ⟨b, hb⟩ := Subtype.ext hxb
        simp [hb, hxeq]
    have hle := Finset.card_le_card hsub_s
    rw [List.toFinset_card_of_nodup hnd] at hle
    have h1 : (if ha : a ∈ c.supp then ({⟨a, ha⟩} : Finset c.supp) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    have h2 : (if hb : b ∈ c.supp then ({⟨b, hb⟩} : Finset c.supp) else ∅).card ≤ 1 := by
      split_ifs <;> simp
    have hu := Finset.card_union_le
      (if ha : a ∈ c.supp then ({⟨a, ha⟩} : Finset c.supp) else ∅)
      (if hb : b ∈ c.supp then ({⟨b, hb⟩} : Finset c.supp) else ∅)
    omega
  rw [List.length_tail, Walk.length_support] at hcard
  omega

private lemma isMatchingTreeComp_digC4_pair (E₁ : Finset (Sym2 (Fin 4)))
    (k : (edgeSubgraph digC4 E₁).ConnectedComponent)
    (a b : Fin 4) (ha : a = 0 ∨ a = 2) (hb : b = 1 ∨ b = 3)
    (ha_mem : a ∈ k.supp) (hb_mem : b ∈ k.supp) (hsupp : ∀ w : k.supp, w.1 = a ∨ w.1 = b) :
    IsMatchingTreeComp digC4 {0, 2} {1, 3} E₁ k := by
  rw [isMatchingTreeComp_iff]
  refine ⟨compGraph_isTree_of_two_verts digC4 E₁ k a b hsupp, fun w ↦ ?_,
    ⟨⟨a, ha_mem⟩, by dsimp only; rcases ha with rfl | rfl <;> decide, fun y hy ↦ Subtype.ext ?_⟩,
    ⟨⟨b, hb_mem⟩, by dsimp only; rcases hb with rfl | rfl <;> decide, fun y hy ↦ Subtype.ext ?_⟩⟩
  · rcases hsupp w with hwa | hwb
    · rw [hwa]; rcases ha with rfl | rfl <;> decide
    · rw [hwb]; rcases hb with rfl | rfl <;> decide
  · dsimp only at hy
    rcases hsupp y with hya | hyb
    · exact hya
    · exfalso; rw [hyb, Finset.mem_sdiff] at hy; rcases hb with rfl | rfl <;> simp_all
  · dsimp only at hy
    rcases hsupp y with hya | hyb
    · exfalso; rw [hya, Finset.mem_sdiff] at hy; rcases ha with rfl | rfl <;> simp_all
    · exact hyb

private lemma digC4_matching_pair (b₁ b₂ : Fin 4) (hb₁ : b₁ = 1 ∨ b₁ = 3) (hb₂ : b₂ = 1 ∨ b₂ = 3)
    (hne : b₁ ≠ b₂) (hadj1 : digC4.digon.Adj 0 b₁) (hadj2 : digC4.digon.Adj 2 b₂) :
    let E₁ : Finset (Sym2 (Fin 4)) := {s(0, b₁), s(2, b₂)}
    IsGeneralizedMatchingI digC4 {0, 2} {1, 3} E₁ ∧
    IsGeneralizedMatchingII digC4 {0, 2} {1, 3} E₁ ∧
    (∑ c ∈ matchingTreeComps digC4 {0, 2} {1, 3} E₁,
      matchingTreeDigonCount digC4 {0, 2} {1, 3} E₁ c) = 2 := by
  classical
  intro E₁
  have h13 : ({b₁, b₂} : Finset (Fin 4)) = {1, 3} := by
    rcases hb₁ with rfl | rfl <;> rcases hb₂ with rfl | rfl
    · exact absurd rfl hne
    · rfl
    · ext x; simp [Finset.mem_insert, Finset.mem_singleton, or_comm]
    · exact absurd rfl hne
  have hb₁_n0 : b₁ ≠ 0 := by rcases hb₁ with rfl | rfl <;> decide
  have hb₁_n2 : b₁ ≠ 2 := by rcases hb₁ with rfl | rfl <;> decide
  have hb₂_n0 : b₂ ≠ 0 := by rcases hb₂ with rfl | rfl <;> decide
  have hb₂_n2 : b₂ ≠ 2 := by rcases hb₂ with rfl | rfl <;> decide
  have hedge_ne : s((0 : Fin 4), b₁) ≠ s((2 : Fin 4), b₂) := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h02, _⟩ | ⟨h0b, _⟩
    · exact absurd h02 (by decide)
    · exact hb₂_n0 h0b.symm
  have hsubE : E₁ ⊆ digC4.underlyingGraph.edgeFinset := by
    intro e he
    rw [Finset.mem_insert, Finset.mem_singleton] at he
    rw [SimpleGraph.mem_edgeFinset]
    rcases he with rfl | rfl
    · exact Or.inl hadj1
    · exact Or.inl hadj2
  let e02 := pairFin2Equiv (0 : Fin 4) 2 (by decide)
  let eb12 := (pairFin2Equiv b₁ b₂ hne).trans (Equiv.subtypeEquivRight fun _ ↦ by rw [h13])
  let eE := pairFin2Equiv s((0 : Fin 4), b₁) s((2 : Fin 4), b₂) hedge_ne
  have heE0 : (eE 0).1 = s(0, b₁) := rfl
  have heE1 : (eE 1).1 = s(2, b₂) := rfl
  have he02_0 : (e02 0).1 = 0 := rfl
  have he02_1 : (e02 1).1 = 2 := rfl
  have heb_0 : (eb12 0).1 = b₁ := rfl
  have heb_1 : (eb12 1).1 = b₂ := rfl
  have h0b₂ : (0 : Fin 4) ∉ s((2 : Fin 4), b₂) := by simp [Sym2.mem_iff, hb₂_n0.symm]
  have hb₁_not : b₁ ∉ s((2 : Fin 4), b₂) := by simp [Sym2.mem_iff, hb₁_n2, hne]
  have hn1 := isSubstructurePair_of_two digC4 hsubE e02 eE
    (by rw [he02_0, heE0]; simp) (by rw [he02_1, heE1]; simp)
    (Or.inl (by rw [he02_0, heE1]; exact h0b₂))
  have hn2 := isSubstructurePair_of_two digC4 hsubE eb12 eE
    (by rw [heb_0, heE0]; simp) (by rw [heb_1, heE1]; simp)
    (Or.inl (by rw [heb_0, heE1]; exact hb₁_not))
  have hgm1 : IsGeneralizedMatchingI digC4 {0, 2} {1, 3} E₁ :=
    (isGeneralizedMatchingI_iff_isSubstructureI digC4 _ _ _).mpr ⟨hn1.1, hn2.1⟩
  have hgm2 : IsGeneralizedMatchingII digC4 {0, 2} {1, 3} E₁ :=
    (isGeneralizedMatchingII_iff_isSubstructureII digC4 _ _ _).mpr ⟨hn1.2, hn2.2⟩
  let P : Fin 4 → Prop := fun x ↦ x = 0 ∨ x = b₁
  have hP_step : ∀ {u v : Fin 4}, (edgeSubgraph digC4 E₁).Adj u v → (P u ↔ P v) := by
    intro u v huv
    have hm := ((edgeSubgraph_adj digC4 E₁ u v).mp huv).2
    rw [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Sym2.eq_iff] at hm
    rcases hm with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp [P]
    · simp [P]
    · simp [P, hb₁_n2.symm, hb₂_n0, hne.symm]
    · simp [P, hb₁_n2.symm, hb₂_n0, hne.symm]
  have hP_reach : ∀ {u v : Fin 4}, (edgeSubgraph digC4 E₁).Reachable u v → (P u ↔ P v) := by
    rintro u v ⟨w⟩
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hP_step h).trans ih
  let c0 := (edgeSubgraph digC4 E₁).connectedComponentMk 0
  let c2 := (edgeSubgraph digC4 E₁).connectedComponentMk 2
  have hc02 : c0 ≠ c2 := fun h ↦ by
    have hr := SimpleGraph.ConnectedComponent.exact h
    have hP02 := (hP_reach hr).mp (Or.inl rfl)
    rcases hP02 with h20 | h2b
    · exact absurd h20 (by decide)
    · exact hb₁_n2 h2b.symm
  have h0b₁_adj : (edgeSubgraph digC4 E₁).Adj 0 b₁ :=
    (edgeSubgraph_adj digC4 E₁ 0 b₁).mpr ⟨Or.inl hadj1, Finset.mem_insert_self _ _⟩
  have h2b₂_adj : (edgeSubgraph digC4 E₁).Adj 2 b₂ :=
    (edgeSubgraph_adj digC4 E₁ 2 b₂).mpr ⟨Or.inl hadj2,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hb₁_c0 : b₁ ∈ c0.supp :=
    (SimpleGraph.ConnectedComponent.sound h0b₁_adj.reachable).symm
  have hb₂_c2 : b₂ ∈ c2.supp :=
    (SimpleGraph.ConnectedComponent.sound h2b₂_adj.reachable).symm
  have hc0_supp : ∀ w : c0.supp, w.1 = 0 ∨ w.1 = b₁ := fun w ↦
    (hP_reach (SimpleGraph.ConnectedComponent.exact w.2.symm)).mp (Or.inl rfl)
  have hc2_supp : ∀ w : c2.supp, w.1 = 2 ∨ w.1 = b₂ := fun w ↦ by
    have hnw : ¬ P w.1 := fun hw ↦ by
      have hp2 := (hP_reach (SimpleGraph.ConnectedComponent.exact w.2.symm)).mpr hw
      rcases hp2 with h20 | h2b
      · exact absurd h20 (by decide)
      · exact hb₁_n2 h2b.symm
    rcases w with ⟨x, _⟩
    fin_cases x
    · exact absurd (Or.inl rfl) hnw
    · rcases hb₁ with rfl | rfl
      · exact absurd (Or.inr rfl) hnw
      · rcases hb₂ with rfl | rfl
        · exact Or.inr rfl
        · exact absurd rfl hne
    · exact Or.inl rfl
    · rcases hb₁ with rfl | rfl
      · rcases hb₂ with rfl | rfl
        · exact absurd rfl hne
        · exact Or.inr rfl
      · exact absurd (Or.inr rfl) hnw
  have hT_c0 : IsMatchingTreeComp digC4 {0, 2} {1, 3} E₁ c0 :=
    isMatchingTreeComp_digC4_pair E₁ c0 0 b₁ (Or.inl rfl) hb₁ rfl hb₁_c0 hc0_supp
  have hT_c2 : IsMatchingTreeComp digC4 {0, 2} {1, 3} E₁ c2 :=
    isMatchingTreeComp_digC4_pair E₁ c2 2 b₂ (Or.inr rfl) hb₂ rfl hb₂_c2 hc2_supp
  have hT_eq : matchingTreeComps digC4 {0, 2} {1, 3} E₁ = {c0, c2} := by
    ext k
    rw [mem_matchingTreeComps, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun _ ↦ ?_, fun hk ↦ ?_⟩
    · obtain ⟨w, rfl⟩ := k.exists_rep
      fin_cases w
      · exact Or.inl rfl
      · rcases hb₁ with rfl | rfl
        · exact Or.inl (SimpleGraph.ConnectedComponent.sound h0b₁_adj.reachable).symm
        · rcases hb₂ with rfl | rfl
          · exact Or.inr (SimpleGraph.ConnectedComponent.sound h2b₂_adj.reachable).symm
          · exact absurd rfl hne
      · exact Or.inr rfl
      · rcases hb₁ with rfl | rfl
        · rcases hb₂ with rfl | rfl
          · exact absurd rfl hne
          · exact Or.inr (SimpleGraph.ConnectedComponent.sound h2b₂_adj.reachable).symm
        · exact Or.inl (SimpleGraph.ConnectedComponent.sound h0b₁_adj.reachable).symm
    · rcases hk with rfl | rfl
      · exact hT_c0
      · exact hT_c2
  have hdig_one : ∀ (k : (edgeSubgraph digC4 E₁).ConnectedComponent)
      (hk : IsMatchingTreeComp digC4 {0, 2} {1, 3} E₁ k) (a b : Fin 4)
      (hsupp : ∀ w : k.supp, w.1 = a ∨ w.1 = b),
      matchingTreeDigonCount digC4 {0, 2} {1, 3} E₁ k = 1 := fun k hk a b hsupp ↦ by
    rw [matchingTreeDigonCount_of_isMatchingTree _ _ _ _ hk]
    let q := matchingTreePath digC4 {0, 2} {1, 3} E₁ k hk
    let p := (treePath hk.isTree (matchingTreeVertexU digC4 {0, 2} {1, 3} E₁ hk)
      (matchingTreeVertexV digC4 {0, 2} {1, 3} E₁ hk)).1
    have hq_copy : q = (p.map (compHom digC4 E₁ k)).copy
        (compHom_apply digC4 E₁ k _) (compHom_apply digC4 E₁ k _) := by
      dsimp only [q, p]
      rw [matchingTreePath_def]
      rfl
    have hq_path : q.IsPath := by
      rw [hq_copy, Walk.isPath_copy]
      exact (treePath _ _ _).2.map (compHom_injective digC4 E₁ k)
    have hq_pos : 0 < q.length := by
      by_contra h0
      have hl : q.length = 0 := by omega
      exact matchingTreeVertexU_ne_V digC4 {0, 2} {1, 3} E₁ hk
        (Subtype.ext (Walk.eq_of_length_eq_zero hl))
    have hq_le : q.length ≤ 1 := by
      have hsupp_q : q.support = p.support.map (compHom digC4 E₁ k) := by
        rw [hq_copy, Walk.support_copy, Walk.support_map]
      have hsub_s : q.support.toFinset ⊆ {a, b} := by
        intro x hx
        rw [List.mem_toFinset, hsupp_q, List.mem_map] at hx
        obtain ⟨y, _, rfl⟩ := hx
        rw [compHom_apply]
        rcases hsupp y with h | h <;> simp [h]
      have hcard := Finset.card_le_card hsub_s
      rw [List.toFinset_card_of_nodup hq_path.support_nodup, Walk.length_support] at hcard
      have h2 : ({a, b} : Finset (Fin 4)).card ≤ 2 := Finset.card_le_two
      omega
    have hsum := walkForwardCount_add_walkBackwardCount_add_walkDigonCount digC4 q
    rw [walkForwardCount_eq_zero_of_no_arc digC4 (fun _ _ h ↦ h) q,
      walkBackwardCount_eq_zero_of_no_arc digC4 (fun _ _ h ↦ h) q] at hsum
    change walkDigonCount digC4 q = 1
    omega
  refine ⟨hgm1, hgm2, ?_⟩
  rw [hT_eq, Finset.sum_pair hc02, hdig_one c0 hT_c0 0 b₁ hc0_supp,
    hdig_one c2 hT_c2 2 b₂ hc2_supp]

private lemma digC4_isolated_of_ne (E₁ : Finset (Sym2 (Fin 4)))
    (hsub : E₁ ⊆ {s((0 : Fin 4), 1), s(1, 2), s(2, 3), s(3, 0)}) (hcard : E₁.card = 2)
    (hne1 : E₁ ≠ {s(0, 1), s(2, 3)}) (hne2 : E₁ ≠ {s(0, 3), s(2, 1)}) :
    (∃ v ∈ ({0, 2} : Finset (Fin 4)), ∀ e ∈ E₁, v ∉ e) ∨
      (∃ v ∈ ({1, 3} : Finset (Fin 4)), ∀ e ∈ E₁, v ∉ e) := by
  by_contra hnot
  rw [not_or] at hnot
  push Not at hnot
  obtain ⟨e₀, he₀, h0⟩ := hnot.1 0 (by decide)
  obtain ⟨e₂, he₂, h2⟩ := hnot.1 2 (by decide)
  have hsub0 := Finset.mem_insert.mp (hsub he₀)
  have hsub2 := Finset.mem_insert.mp (hsub he₂)
  have h0_cases : e₀ = s((0 : Fin 4), 1) ∨ e₀ = s((3 : Fin 4), 0) := by
    rcases hsub0 with rfl | h
    · exact Or.inl rfl
    · rcases Finset.mem_insert.mp h with rfl | h
      · exact absurd h0 (by decide)
      · rcases Finset.mem_insert.mp h with rfl | h
        · exact absurd h0 (by decide)
        · exact Or.inr (Finset.mem_singleton.mp h)
  have h2_cases : e₂ = s((1 : Fin 4), 2) ∨ e₂ = s((2 : Fin 4), 3) := by
    rcases hsub2 with rfl | h
    · exact absurd h2 (by decide)
    · rcases Finset.mem_insert.mp h with rfl | h
      · exact Or.inl rfl
      · rcases Finset.mem_insert.mp h with rfl | h
        · exact Or.inr rfl
        · rw [Finset.mem_singleton.mp h] at h2; exact absurd h2 (by decide)
  have he_ne : e₀ ≠ e₂ := fun heq ↦ by
    rw [heq] at h0
    rcases h2_cases with rfl | rfl <;> exact absurd h0 (by decide)
  have hE_eq : E₁ = {e₀, e₂} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset he₀ (Finset.singleton_subset_iff.mpr he₂))
    (by rw [Finset.card_pair he_ne, hcard])).symm
  rcases h0_cases with rfl | rfl <;> rcases h2_cases with rfl | rfl
  · obtain ⟨e₃, he₃, h3⟩ := hnot.2 3 (by decide)
    rw [hE_eq, Finset.mem_insert, Finset.mem_singleton] at he₃
    rcases he₃ with rfl | rfl <;> exact absurd h3 (by decide)
  · exact hne1 hE_eq
  · exact hne2 (by rw [hE_eq, Sym2.eq_swap (a := 3) (b := 0), Sym2.eq_swap (a := 1) (b := 2)])
  · obtain ⟨e₁, he₁, h1⟩ := hnot.2 1 (by decide)
    rw [hE_eq, Finset.mem_insert, Finset.mem_singleton] at he₁
    rcases he₁ with rfl | rfl <;> exact absurd h1 (by decide)

private lemma digC4_gm_finset :
    generalizedMatchingIFinset digC4 {0, 2} {1, 3} =
      {{s((0 : Fin 4), 1), s(2, 3)}, {s((0 : Fin 4), 3), s(2, 1)}} ∧
    generalizedMatchingIIFinset digC4 {0, 2} {1, 3} =
      {{s((0 : Fin 4), 1), s(2, 3)}, {s((0 : Fin 4), 3), s(2, 1)}} := by
  have hp1 := digC4_matching_pair 1 3 (Or.inl rfl) (Or.inr rfl) (by decide) (by decide) (by decide)
  have hp2 := digC4_matching_pair 3 1 (Or.inr rfl) (Or.inl rfl) (by decide) (by decide) (by decide)
  refine ⟨?_, ?_⟩
  · ext E₁
    rw [mem_generalizedMatchingIFinset, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl; exacts [hp1.1, hp2.1]⟩
    have ⟨hs1, hs2⟩ := (isGeneralizedMatchingI_iff_isSubstructureI digC4 _ _ E₁).mp h
    have hsub := ((isSubstructureI_iff digC4 _ E₁).mp hs1).1
    rw [digC4_edgeFinset_eq] at hsub
    have hcard := isSubstructureI_card_eq digC4 hs1
    have hc : E₁.card = 2 := by rw [← hcard]; decide
    by_contra hnot
    rw [not_or] at hnot
    rcases digC4_isolated_of_ne E₁ hsub hc hnot.1 hnot.2 with
      ⟨v, hv, hnv⟩ | ⟨v, hv, hnv⟩
    · exact not_isSubstructureI_of_isolated digC4 hv hnv hs1
    · exact not_isSubstructureI_of_isolated digC4 hv hnv hs2
  · ext E₁
    rw [mem_generalizedMatchingIIFinset, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl; exacts [hp1.2.1, hp2.2.1]⟩
    have ⟨hs1, hs2⟩ := (isGeneralizedMatchingII_iff_isSubstructureII digC4 _ _ E₁).mp h
    have hsub := ((isSubstructureII_iff digC4 _ E₁).mp hs1).1
    rw [digC4_edgeFinset_eq] at hsub
    have hcard := isSubstructureII_card_eq digC4 hs1
    have hc : E₁.card = 2 := by rw [← hcard]; decide
    by_contra hnot
    rw [not_or] at hnot
    rcases digC4_isolated_of_ne E₁ hsub hc hnot.1 hnot.2 with
      ⟨v, hv, hnv⟩ | ⟨v, hv, hnv⟩
    · exact not_isSubstructureII_of_isolated digC4 hv hnv hs1
    · exact not_isSubstructureII_of_isolated digC4 hv hnv hs2

private lemma digC4_arcDiff_sum_eq_zero (E₁ : Finset (Sym2 (Fin 4))) :
    (∑ c ∈ matchingTreeComps digC4 {0, 2} {1, 3} E₁,
      matchingTreeArcDiff digC4 {0, 2} {1, 3} E₁ c) = 0 := by
  refine Finset.sum_eq_zero fun c hc ↦ ?_
  rw [mem_matchingTreeComps] at hc
  rw [matchingTreeArcDiff_of_isMatchingTree _ _ _ _ hc,
    walkForwardCount_eq_zero_of_no_arc digC4 (fun _ _ h ↦ h),
    walkBackwardCount_eq_zero_of_no_arc digC4 (fun _ _ h ↦ h)]
  rfl

private lemma det_submatrix_digC4_eq_zero (M : Matrix (Fin 4) (Fin 4) ℂ) (c : ℂ)
    (hc : ∀ u ∈ ({0, 2} : Finset (Fin 4)), ∀ v ∈ ({1, 3} : Finset (Fin 4)), M u v = c)
    (e₁ : Fin 2 ≃ ({0, 2} : Finset (Fin 4))) (e₂ : Fin 2 ≃ ({1, 3} : Finset (Fin 4))) :
    (M.submatrix (fun i ↦ (e₁ i).1) (fun j ↦ (e₂ j).1)).det = 0 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, hc _ (e₁ 0).2 _ (e₂ 0).2, hc _ (e₁ 0).2 _ (e₂ 1).2,
    hc _ (e₁ 1).2 _ (e₂ 0).2, hc _ (e₁ 1).2 _ (e₂ 1).2]
  ring

/-- **Erratum 5c (Theorem 3.5, omitted `ε(Γ)`)**: on `digC4` (`0 ↔ 1 ↔ 2 ↔ 3 ↔ 0`) with
`V₁ = {0, 2}` and `V₂ = {1, 3}`, for every vertex ordering `e₁`, `e₂`, `det L[V₁, V₂] = 0`,
disagreeing with `litThm35Sum digC4 V₁ V₂ = 2`. -/
theorem erratum5_thm35_permSign_ne
    (e₁ : Fin 2 ≃ ({0, 2} : Finset (Fin 4))) (e₂ : Fin 2 ≃ ({1, 3} : Finset (Fin 4))) :
    ((hermitianLapSecond digC4).submatrix (fun i ↦ (e₁ i).1) (fun j ↦ (e₂ j).1)).det ≠
      litThm35Sum digC4 {0, 2} {1, 3} := by
  have hp1 := digC4_matching_pair 1 3 (Or.inl rfl) (Or.inr rfl) (by decide) (by decide) (by decide)
  have hp2 := digC4_matching_pair 3 1 (Or.inr rfl) (Or.inl rfl) (by decide) (by decide) (by decide)
  have hne_set : ({s((0 : Fin 4), 1), s(2, 3)} : Finset (Sym2 (Fin 4))) ≠
      {s((0 : Fin 4), 3), s(2, 1)} := by decide
  have hinter : ({0, 2} : Finset (Fin 4)) ∩ ({1, 3} : Finset (Fin 4)) = ∅ := by decide
  have hlit : litThm35Sum digC4 {0, 2} {1, 3} = 2 := by
    rw [litThm35Sum, digC4_gm_finset.1, Finset.sum_pair hne_set]
    simp only [digC4_arcDiff_sum_eq_zero, hinter, countPhiComps_empty, hp1.2.2, hp2.2.2]
    norm_num
  have hdet : ((hermitianLapSecond digC4).submatrix
      (fun i ↦ (e₁ i).1) (fun j ↦ (e₂ j).1)).det = 0 := by
    refine det_submatrix_digC4_eq_zero (hermitianLapSecond digC4) (-1) (fun u hu v hv ↦ ?_) e₁ e₂
    have hne : u ≠ v := by fin_cases u <;> fin_cases v <;> simp_all
    have hd : digC4.digon.Adj u v := by
      rw [digC4_digon_iff]
      fin_cases u <;> fin_cases v <;> simp_all
    rw [hermitianLapSecond_apply_of_ne digC4 hne, hermitianAdjSecond_apply]
    simp [hd]
  rw [hdet, hlit]
  norm_num

/-- **Erratum 5d (Theorem 3.6, omitted `ε(Γ)`)**: on `digC4` (`0 ↔ 1 ↔ 2 ↔ 3 ↔ 0`) with
`V₁ = {0, 2}` and `V₂ = {1, 3}`, for every vertex ordering `e₁`, `e₂`, `det Q[V₁, V₂] = 0`,
disagreeing with `litThm36Sum digC4 V₁ V₂ = 2`. -/
theorem erratum5_thm36_permSign_ne
    (e₁ : Fin 2 ≃ ({0, 2} : Finset (Fin 4))) (e₂ : Fin 2 ≃ ({1, 3} : Finset (Fin 4))) :
    ((hermitianQuasiLapSecond digC4).submatrix (fun i ↦ (e₁ i).1) (fun j ↦ (e₂ j).1)).det ≠
      litThm36Sum digC4 {0, 2} {1, 3} := by
  have hne_set : ({s((0 : Fin 4), 1), s(2, 3)} : Finset (Sym2 (Fin 4))) ≠
      {s((0 : Fin 4), 3), s(2, 1)} := by decide
  have hinter : ({0, 2} : Finset (Fin 4)) ∩ ({1, 3} : Finset (Fin 4)) = ∅ := by decide
  have hlit : litThm36Sum digC4 {0, 2} {1, 3} = 2 := by
    rw [litThm36Sum, digC4_gm_finset.2, Finset.sum_pair hne_set]
    simp only [digC4_arcDiff_sum_eq_zero, hinter, countPsiComps_empty]
    norm_num
  have hdet : ((hermitianQuasiLapSecond digC4).submatrix
      (fun i ↦ (e₁ i).1) (fun j ↦ (e₂ j).1)).det = 0 := by
    refine det_submatrix_digC4_eq_zero (hermitianQuasiLapSecond digC4) 1 (fun u hu v hv ↦ ?_) e₁ e₂
    have hne : u ≠ v := by fin_cases u <;> fin_cases v <;> simp_all
    have hd : digC4.digon.Adj u v := by
      rw [digC4_digon_iff]
      fin_cases u <;> fin_cases v <;> simp_all
    rw [hermitianQuasiLapSecond_apply_of_ne digC4 hne, hermitianAdjSecond_apply]
    simp [hd]
  rw [hdet, hlit]
  norm_num

end Erratum5PermSign

end Papers.arxiv_2207_07214
