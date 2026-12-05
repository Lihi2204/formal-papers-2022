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

public import Papers.arxiv_2207_07214.MatrixTreeTheorems

/-!
# Case-1 Counterexamples for Edge Submatrices and Rootless Trees (Errata 3–4)

Formalizes finite connected counterexamples proving Errata 3 and 4 documented in
`README.md#formalization-notes`:

- **Erratum 3 (lines 471, 473)**: `S[V₁, E₁] S[V₂, E₁]* ≠ L[V₁, V₂]` and
  `T[V₁, E₁] T[V₂, E₁]* ≠ Q[V₁, V₂]` when `E₁ ⊊ E` (`dirP3`: `0 → 1 → 2`).
- **Erratum 4 (Lemmas 3.3–3.4, lines 481–503)**: swapped `a`/`b` exponent (`dirP3`) and missing
  `(-1)^(m - 1)` row-alignment sign (`digP3`: `0 ↔ 1 ↔ 2`).

## Main declarations

- **Helpers**: `omega2_sq_ne_inv_sq`, `edgePairEquiv`, `det_submatrix_two_of_entry_zero`,
  `countPhiComps_eq_zero_of_forall_tree`, `countPsiComps_eq_zero_of_forall_tree`
- **Erratum 3**: `dirP3`, `dirP3_connected`, `erratum3_submatrix_L_ne`, `erratum3_submatrix_Q_ne`
- **Erratum 4**: `dirP3_isTree`, `dirP3Erase2Equiv`, `dirP3_edgeFinset_eq`, `digP3`,
  `digP3_connected`, `digP3_isTree`, `digP3_edgeFinset_eq`, `erratum4_lemma33_swap_ne`,
  `erratum4_lemma34_swap_ne`, `erratum4_lemma33_sign_ne`, `erratum4_lemma34_sign_ne`

## Source correspondence

- `Hermitian__quasi-_Laplacian_matrix_of_the_second_kind.tex`:
  - Section 3 definitions (lines 471, 473): `erratum3_submatrix_L_ne`, `erratum3_submatrix_Q_ne`.
  - Lemmas 3.3–3.4 (lines 481–503): `erratum4_lemma33_*`, `erratum4_lemma34_*`.
-/

public section

open Finset SimpleGraph
open scoped BigOperators Matrix

namespace Papers.arxiv_2207_07214

/-! ### 1. Shared Arithmetic, Submatrix, and Component Helpers -/

section Helpers

private lemma star_omega2_sq : (star omega2) ^ 2 = -omega2 := by
  calc (star omega2) ^ 2 = star (omega2 ^ 2) := by rw [star_pow]
    _ = star (-star omega2) := by rw [omega2_sq]
    _ = -omega2 := by simp

private lemma omega2_ne_star_omega2 : omega2 ≠ star omega2 := by
  intro h
  have him := congrArg Complex.im h
  simp only [omega2_im, star_omega2_im] at him
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- `omega2 ^ 2 ≠ omega2 ^ (-2 : ℤ)` (used to separate `a - b` from `b - a`). -/
theorem omega2_sq_ne_inv_sq : omega2 ^ 2 ≠ omega2 ^ (-2 : ℤ) := by
  have hinv : omega2 ^ (-2 : ℤ) = (star omega2) ^ 2 := by
    rw [zpow_neg, zpow_ofNat, ← inv_pow, inv_omega2]
  rw [hinv, omega2_sq, star_omega2_sq]
  intro h
  exact omega2_ne_star_omega2 (neg_inj.mp h).symm

/-- Canonical 2-element indexing equivalence `Fin 2 ≃ {e₀ // e₀ ∈ ({e₁, e₂} : Finset _)}`. -/
def edgePairEquiv {n : ℕ} (e₁ e₂ : Sym2 (Fin n)) (hne : e₁ ≠ e₂) :
    Fin 2 ≃ ({e₀ : Sym2 (Fin n) // e₀ ∈ ({e₁, e₂} : Finset (Sym2 (Fin n)))}) where
  toFun
    | 0 => ⟨e₁, by simp⟩
    | 1 => ⟨e₂, by simp⟩
  invFun e := if e.1 = e₁ then 0 else 1
  left_inv i := by fin_cases i <;> simp [hne.symm]
  right_inv e := by
    rcases Finset.mem_insert.mp e.2 with h1 | h2
    · apply Subtype.ext; simp [h1]
    · have h2' : e.1 = e₂ := Finset.mem_singleton.mp h2
      apply Subtype.ext; simp [h2', hne.symm]

/-- Any `2 × 2` reindexing of a triangular 2-by-2 block with nonzero diagonal has nonzero det. -/
theorem det_submatrix_two_of_entry_zero {α β : Type*}
    (eV₀ : Fin 2 ≃ α) (eE₀ : Fin 2 ≃ β) (M : Matrix α β ℂ)
    (h00 : M (eV₀ 0) (eE₀ 0) ≠ 0) (h11 : M (eV₀ 1) (eE₀ 1) ≠ 0)
    (hzero : M (eV₀ 0) (eE₀ 1) = 0 ∨ M (eV₀ 1) (eE₀ 0) = 0)
    (eV : Fin 2 ≃ α) (eE : Fin 2 ≃ β) :
    (Matrix.of fun i j : Fin 2 ↦ M (eV i) (eE j)).det ≠ 0 := by
  let σ : Equiv.Perm (Fin 2) := eV.trans eV₀.symm
  let τ : Equiv.Perm (Fin 2) := eE.trans eE₀.symm
  let M₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ M (eV₀ i) (eE₀ j)
  have hsub : (Matrix.of fun i j : Fin 2 ↦ M (eV i) (eE j)) =
      (M₀.submatrix id τ).submatrix σ id := by
    ext i j; simp [M₀, σ, τ]
  rw [hsub, Matrix.det_permute, Matrix.det_permute']
  have hs₁ : (Equiv.Perm.sign σ : ℂ) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hs₂ : (Equiv.Perm.sign τ : ℂ) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  refine mul_ne_zero hs₁ (mul_ne_zero hs₂ ?_)
  rw [Matrix.det_fin_two]
  rcases hzero with h01 | h10
  · simp [M₀, h01, h00, h11]
  · simp [M₀, h10, h00, h11]

/-- If every component of `edgeSubgraph X E₁` is a tree, `countPhiComps X V₁ E₁ k = 0`. -/
theorem countPhiComps_eq_zero_of_forall_tree {V : Type*} [Fintype V]
    (X : MixedGraph V) [DecidableRel X.arc]
    (V₁ : Finset V) (E₁ : Finset (Sym2 V))
    (htree : ∀ c : (edgeSubgraph X E₁).ConnectedComponent, (compGraph X E₁ c).IsTree)
    (k : PhiClass) :
    countPhiComps X V₁ E₁ k = 0 := by
  classical
  rw [countPhiComps_eq_card X V₁ E₁ k _ (fun _ ↦ Iff.rfl), Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  rintro c hc
  obtain ⟨huni, _⟩ := (Finset.mem_filter.mp hc).2
  rw [isUnicyclicComp_iff] at huni
  exact huni.1.not_isAcyclic (htree c).isAcyclic

/-- If every component of `edgeSubgraph X E₁` is a tree, `countPsiComps X V₁ E₁ k = 0`. -/
theorem countPsiComps_eq_zero_of_forall_tree {V : Type*} [Fintype V]
    (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V₁ : Finset V) (E₁ : Finset (Sym2 V))
    (htree : ∀ c : (edgeSubgraph X E₁).ConnectedComponent, (compGraph X E₁ c).IsTree)
    (k : PsiClass) :
    countPsiComps X V₁ E₁ k = 0 := by
  classical
  rw [countPsiComps_eq_card X V₁ E₁ k _ (fun _ ↦ Iff.rfl), Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  rintro c hc
  obtain ⟨huni, _⟩ := (Finset.mem_filter.mp hc).2
  rw [isUnicyclicComp_iff] at huni
  exact huni.1.not_isAcyclic (htree c).isAcyclic

private lemma fin3_isTree_of_edges_subset {G : SimpleGraph (Fin 3)} (hconn : G.Connected)
    (hsub : ∀ {a b : Fin 3}, G.Adj a b →
      s(a, b) ∈ ({s((0 : Fin 3), 1), s((1 : Fin 3), 2)} : Finset (Sym2 (Fin 3)))) :
    G.IsTree := by
  refine ⟨hconn, fun w p hp ↦ ?_⟩
  have h3 : 3 ≤ p.length := hp.three_le_length
  have hfin : p.edges.toFinset ⊆ {s((0 : Fin 3), 1), s((1 : Fin 3), 2)} := fun e he ↦ by
    have hm := Walk.edges_subset_edgeSet p (List.mem_toFinset.mp he)
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet] at hm
      exact hsub hm
  have hcard_fin : p.edges.toFinset.card ≤
      ({s((0 : Fin 3), 1), s((1 : Fin 3), 2)} : Finset (Sym2 (Fin 3))).card :=
    Finset.card_le_card hfin
  rw [List.toFinset_card_of_nodup hp.edges_nodup, Walk.length_edges] at hcard_fin
  have h2 : ({s((0 : Fin 3), 1), s((1 : Fin 3), 2)} : Finset (Sym2 (Fin 3))).card ≤ 2 :=
    Finset.card_le_two
  omega

private lemma walkForwardCount_map_id {V : Type*} (X : MixedGraph V) [DecidableRel X.arc]
    {u v : V} (w : X.underlyingGraph.Walk u v) :
    walkForwardCount X (w.map (SimpleGraph.Hom.id (G := X.underlyingGraph))) =
      walkForwardCount X w := by
  induction w with
  | nil => rfl
  | cons _ _ ih => rw [Walk.map_cons, walkForwardCount_cons, walkForwardCount_cons, ih]; rfl

private lemma walkBackwardCount_map_id {V : Type*} (X : MixedGraph V) [DecidableRel X.arc]
    {u v : V} (w : X.underlyingGraph.Walk u v) :
    walkBackwardCount X (w.map (SimpleGraph.Hom.id (G := X.underlyingGraph))) =
      walkBackwardCount X w := by
  induction w with
  | nil => rfl
  | cons _ _ ih => rw [Walk.map_cons, walkBackwardCount_cons, walkBackwardCount_cons, ih]; rfl

private lemma walkDigonCount_map_id {V : Type*} (X : MixedGraph V) [DecidableRel X.digon.Adj]
    {u v : V} (w : X.underlyingGraph.Walk u v) :
    walkDigonCount X (w.map (SimpleGraph.Hom.id (G := X.underlyingGraph))) =
      walkDigonCount X w := by
  induction w with
  | nil => rfl
  | cons _ _ ih => rw [Walk.map_cons, walkDigonCount_cons, walkDigonCount_cons, ih]; rfl

private lemma neg_omega2_sq_ne_omega2_inv_sq : -(omega2 ^ (2 : ℤ)) ≠ omega2 ^ (-2 : ℤ) := by
  have hl : -(omega2 ^ (2 : ℤ)) = star omega2 := by
    rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, omega2_sq, neg_neg]
  have hr : omega2 ^ (-2 : ℤ) = -omega2 := by
    rw [zpow_neg, zpow_ofNat, ← inv_pow, inv_omega2, star_omega2_sq]
  rw [hl, hr]
  intro heq
  have hre := congrArg Complex.re heq
  simp at hre
  norm_num at hre

/-- Canonical 1-element indexing equivalence `Fin 1 ≃ ({a} : Finset α)`. -/
def singletonFin1Equiv {α : Type*} (a : α) :
    Fin 1 ≃ ({a} : Finset α) where
  toFun _ := ⟨a, Finset.mem_singleton_self a⟩
  invFun _ := 0
  left_inv i := Fin.ext (by omega)
  right_inv x := Subtype.ext (Finset.mem_singleton.mp x.2).symm

end Helpers

/-! ### 2. Directed Path `dirP3` (`0 → 1 → 2`) and Erratum 3 -/

/-- Connected directed 3-vertex path `0 → 1 → 2` for Errata 3–5. -/
@[expose] def dirP3 : MixedGraph (Fin 3) where
  digon :=
    { Adj := fun _ _ ↦ False
      symm := ⟨fun _ _ h ↦ h.elim⟩
      loopless := ⟨fun _ h ↦ h⟩ }
  arc u v := ((u == 0 && v == 1) || (u == 1 && v == 2)) = true
  arc_asymm := by decide
  disjoint_digon_arc := fun _ _ h _ ↦ h

/-- Decidable digon adjacency for `dirP3`. -/
local instance instDecDirP3Dig : DecidableRel dirP3.digon.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable False)

/-- Decidable arc relation for `dirP3`. -/
local instance instDecDirP3Arc : DecidableRel dirP3.arc :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

private lemma dirP3_arc_iff (u v : Fin 3) :
    dirP3.arc u v ↔ ((u == 0 && v == 1) || (u == 1 && v == 2)) = true := Iff.rfl

theorem dirP3_connected : dirP3.underlyingGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h01 : dirP3.underlyingGraph.Adj 0 1 := Or.inr (Or.inl (by decide))
  have h12 : dirP3.underlyingGraph.Adj 1 2 := Or.inr (Or.inl (by decide))
  have h0 : ∀ w : Fin 3, dirP3.underlyingGraph.Reachable 0 w := fun w ↦ by
    fin_cases w
    · exact Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
  exact (h0 u).symm.trans (h0 v)

section Erratum3

theorem dirP3_e12_mem : s((1 : Fin 3), 2) ∈ dirP3.underlyingGraph.edgeFinset :=
  SimpleGraph.mem_edgeFinset.mpr (Or.inr (Or.inl (by decide)))

/-- **Erratum 3a (line 471)**: `S[V₁, E₁] S[V₂, E₁]* ≠ L[V₁, V₂]` when `E₁ ⊊ E`
(`dirP3`, `V₁ = {0}`, `V₂ = {1}`, `E₁ = {s(1, 2)}`). -/
theorem erratum3_submatrix_L_ne (o : DigonOrientation dirP3) :
    let eV₁ := singletonFin1Equiv (0 : Fin 3)
    let eV₂ := singletonFin1Equiv (1 : Fin 3)
    let eE₁ := singletonFin1Equiv s((1 : Fin 3), 2)
    let L12 := (hermitianLapSecond dirP3).submatrix (fun i ↦ (eV₁ i).1) (fun j ↦ (eV₂ j).1)
    let S1 := (incidenceS dirP3 o).submatrix (fun i ↦ (eV₁ i).1)
      (fun j ↦ ⟨(eE₁ j).1, (Finset.mem_singleton.mp (eE₁ j).2).symm ▸ dirP3_e12_mem⟩)
    let S2 := (incidenceS dirP3 o).submatrix (fun i ↦ (eV₂ i).1)
      (fun j ↦ ⟨(eE₁ j).1, (Finset.mem_singleton.mp (eE₁ j).2).symm ▸ dirP3_e12_mem⟩)
    S1 * S2ᴴ ≠ L12 := by
  intro eV₁ eV₂ eE₁ L12 S1 S2 heq
  have hent := congrFun (congrFun heq 0) 0
  have hnot : (0 : Fin 3) ∉ s((1 : Fin 3), 2) := by decide
  have hzero : S1 0 0 = 0 := by
    dsimp only [S1]
    rw [Matrix.submatrix_apply, incidenceS_apply]
    exact incidenceSEntry_of_notMem dirP3 o hnot
  have hl : L12 0 0 = -omega2 := by
    have harc : dirP3.arc 0 1 := by decide
    have hnd : ¬ dirP3.digon.Adj 0 1 := dirP3.not_digon_of_arc harc
    dsimp only [L12, eV₁, eV₂, singletonFin1Equiv]
    rw [Matrix.submatrix_apply, hermitianLapSecond_apply_of_ne dirP3 (by decide),
      hermitianAdjSecond_apply]
    simp [hnd, harc]
  simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    hzero, zero_mul, hl] at hent
  exact omega2_ne_zero (neg_eq_zero.mp hent.symm)

/-- **Erratum 3b (line 473)**: `T[V₁, E₁] T[V₂, E₁]* ≠ Q[V₁, V₂]` when `E₁ ⊊ E`
(`dirP3`, `V₁ = {0}`, `V₂ = {1}`, `E₁ = {s(1, 2)}`). -/
theorem erratum3_submatrix_Q_ne :
    let eV₁ := singletonFin1Equiv (0 : Fin 3)
    let eV₂ := singletonFin1Equiv (1 : Fin 3)
    let eE₁ := singletonFin1Equiv s((1 : Fin 3), 2)
    let Q12 := (hermitianQuasiLapSecond dirP3).submatrix
      (fun i ↦ (eV₁ i).1) (fun j ↦ (eV₂ j).1)
    let T1 := (incidenceT dirP3).submatrix (fun i ↦ (eV₁ i).1)
      (fun j ↦ ⟨(eE₁ j).1, (Finset.mem_singleton.mp (eE₁ j).2).symm ▸ dirP3_e12_mem⟩)
    let T2 := (incidenceT dirP3).submatrix (fun i ↦ (eV₂ i).1)
      (fun j ↦ ⟨(eE₁ j).1, (Finset.mem_singleton.mp (eE₁ j).2).symm ▸ dirP3_e12_mem⟩)
    T1 * T2ᴴ ≠ Q12 := by
  intro eV₁ eV₂ eE₁ Q12 T1 T2 heq
  have hent := congrFun (congrFun heq 0) 0
  have hnot : (0 : Fin 3) ∉ s((1 : Fin 3), 2) := by decide
  have hzero : T1 0 0 = 0 := by
    dsimp only [T1]
    rw [Matrix.submatrix_apply, incidenceT_apply]
    exact incidenceTEntry_of_notMem dirP3 hnot
  have hq : Q12 0 0 = omega2 := by
    have harc : dirP3.arc 0 1 := by decide
    have hnd : ¬ dirP3.digon.Adj 0 1 := dirP3.not_digon_of_arc harc
    dsimp only [Q12, eV₁, eV₂, singletonFin1Equiv]
    rw [Matrix.submatrix_apply, hermitianQuasiLapSecond_apply_of_ne dirP3 (by decide),
      hermitianAdjSecond_apply]
    simp [hnd, harc]
  simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    hzero, zero_mul, hq] at hent
  exact omega2_ne_zero hent.symm

end Erratum3

/-! ### 3. Erratum 4: Rootless-Tree Signed Matching Contributions (Lemmas 3.3–3.4) -/

section Erratum4

/-- `dirP3.underlyingGraph` is a tree. -/
theorem dirP3_isTree : dirP3.underlyingGraph.IsTree :=
  fin3_isTree_of_edges_subset dirP3_connected fun {a b} hab ↦ by
    fin_cases a <;> fin_cases b <;> (try exact absurd hab (by decide)) <;> decide

/-- Indexing equivalence `Fin 2 ≃ {w : Fin 3 // w ≠ 2}` for rootless trees on `Fin 3`. -/
def dirP3Erase2Equiv : Fin 2 ≃ {w : Fin 3 // w ≠ 2} where
  toFun
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨1, by decide⟩
  invFun w := if w.1 = 0 then 0 else 1
  left_inv i := by fin_cases i <;> rfl
  right_inv w := by
    rcases w with ⟨w, hw⟩
    fin_cases w
    · rfl
    · rfl
    · exact absurd rfl hw

/-- Edge finset of `dirP3.underlyingGraph`. -/
theorem dirP3_edgeFinset_eq :
    dirP3.underlyingGraph.edgeFinset = {s((0 : Fin 3), 1), s((1 : Fin 3), 2)} := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    fin_cases u <;> fin_cases v <;> decide

private lemma dirP3_adj01 : dirP3.underlyingGraph.Adj 0 1 :=
  Or.inr (Or.inl ((dirP3_arc_iff 0 1).mpr rfl))

private lemma dirP3_adj12 : dirP3.underlyingGraph.Adj 1 2 :=
  Or.inr (Or.inl ((dirP3_arc_iff 1 2).mpr rfl))

private lemma dirP3_path_counts :
    let q := (treePath dirP3_isTree 0 2).1.map (SimpleGraph.Hom.id (G := dirP3.underlyingGraph))
    q.length = 2 ∧ walkForwardCount dirP3 q = 2 ∧
      walkBackwardCount dirP3 q = 0 ∧ walkDigonCount dirP3 q = 0 := by
  intro q
  let p₀ : dirP3.underlyingGraph.Walk 0 2 := .cons dirP3_adj01 (.cons dirP3_adj12 .nil)
  have hp₀ : p₀.IsPath := by rw [Walk.isPath_def]; simp [p₀]
  have htp : (treePath dirP3_isTree 0 2).1 = p₀ :=
    congrArg Subtype.val (treePath_unique dirP3_isTree 0 2 ⟨p₀, hp₀⟩).symm
  refine ⟨by rw [Walk.length_map, htp]; rfl, ?_, ?_, ?_⟩
  · dsimp only [q]
    rw [htp, walkForwardCount_map_id, walkForwardCount_cons, walkForwardCount_cons,
      walkForwardCount_nil]
    simp only [dirP3_arc_iff]; decide
  · dsimp only [q]
    rw [htp, walkBackwardCount_map_id, walkBackwardCount_cons, walkBackwardCount_cons,
      walkBackwardCount_nil]
    simp only [dirP3_arc_iff]; decide
  · dsimp only [q]
    rw [htp, walkDigonCount_map_id, walkDigonCount_cons, walkDigonCount_cons,
      walkDigonCount_nil]
    simp [dirP3]

/-- Pure-digon 3-vertex path `0 ↔ 1 ↔ 2` for isolating missing `(-1)^(m - 1)` in Erratum 4. -/
@[expose] def digP3 : MixedGraph (Fin 3) where
  digon :=
    { Adj := fun u v ↦
        ((u == 0 && v == 1) || (u == 1 && v == 0) ||
         (u == 1 && v == 2) || (u == 2 && v == 1)) = true
      symm := ⟨by decide⟩
      loopless := ⟨by decide⟩ }
  arc _ _ := False
  arc_asymm _ _ h _ := h
  disjoint_digon_arc _ _ _ h := h

/-- Decidable digon adjacency for `digP3`. -/
local instance instDecDigP3Dig : DecidableRel digP3.digon.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

/-- Decidable arc relation for `digP3`. -/
local instance instDecDigP3Arc : DecidableRel digP3.arc :=
  fun _ _ ↦ inferInstanceAs (Decidable False)

private lemma digP3_digon_iff (u v : Fin 3) :
    digP3.digon.Adj u v ↔
      ((u == 0 && v == 1) || (u == 1 && v == 0) ||
       (u == 1 && v == 2) || (u == 2 && v == 1)) = true := Iff.rfl

theorem digP3_connected : digP3.underlyingGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h01 : digP3.underlyingGraph.Adj 0 1 := Or.inl (by decide)
  have h12 : digP3.underlyingGraph.Adj 1 2 := Or.inl (by decide)
  have h0 : ∀ w : Fin 3, digP3.underlyingGraph.Reachable 0 w := fun w ↦ by
    fin_cases w
    · exact Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
  exact (h0 u).symm.trans (h0 v)

/-- `digP3.underlyingGraph` is a tree. -/
theorem digP3_isTree : digP3.underlyingGraph.IsTree :=
  fin3_isTree_of_edges_subset digP3_connected fun {a b} hab ↦ by
    fin_cases a <;> fin_cases b <;> (try exact absurd hab (by decide)) <;> decide

/-- Edge finset of `digP3.underlyingGraph`. -/
theorem digP3_edgeFinset_eq :
    digP3.underlyingGraph.edgeFinset = {s((0 : Fin 3), 1), s((1 : Fin 3), 2)} := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    fin_cases u <;> fin_cases v <;> decide

private lemma digP3_adj01 : digP3.underlyingGraph.Adj 0 1 :=
  Or.inl ((digP3_digon_iff 0 1).mpr rfl)

private lemma digP3_adj12 : digP3.underlyingGraph.Adj 1 2 :=
  Or.inl ((digP3_digon_iff 1 2).mpr rfl)

private lemma digP3_path_counts :
    let q := (treePath digP3_isTree 0 2).1.map (SimpleGraph.Hom.id (G := digP3.underlyingGraph))
    q.length = 2 ∧ walkForwardCount digP3 q = 0 ∧
      walkBackwardCount digP3 q = 0 ∧ walkDigonCount digP3 q = 2 := by
  intro q
  let p₀ : digP3.underlyingGraph.Walk 0 2 := .cons digP3_adj01 (.cons digP3_adj12 .nil)
  have hp₀ : p₀.IsPath := by rw [Walk.isPath_def]; simp [p₀]
  have htp : (treePath digP3_isTree 0 2).1 = p₀ :=
    congrArg Subtype.val (treePath_unique digP3_isTree 0 2 ⟨p₀, hp₀⟩).symm
  refine ⟨by rw [Walk.length_map, htp]; rfl, ?_, ?_, ?_⟩
  · dsimp only [q]
    rw [htp, walkForwardCount_map_id, walkForwardCount_cons, walkForwardCount_cons,
      walkForwardCount_nil]
    simp [digP3]
  · dsimp only [q]
    rw [htp, walkBackwardCount_map_id, walkBackwardCount_cons, walkBackwardCount_cons,
      walkBackwardCount_nil]
    simp [digP3]
  · dsimp only [q]
    rw [htp, walkDigonCount_map_id, walkDigonCount_cons, walkDigonCount_cons, walkDigonCount_nil]
    simp only [digP3_digon_iff]; decide

/-- **Erratum 4a (Lemma 3.3, lines 481–495)**: on `dirP3` (`0 → 1 → 2`, `m = 2`, `a = 2`, `b = 0`,
`c = 0`), the paired rootless-tree determinant product equals `-omega2 ^ 2`, disagreeing with the
literal formula `(-omega2) ^ (b - a) * (-1) ^ c = (-omega2) ^ (-2)`. -/
theorem erratum4_lemma33_swap_ne (o : DigonOrientation dirP3) :
    let ι := SimpleGraph.Hom.id (G := dirP3.underlyingGraph)
    let eE : Fin 2 ≃ dirP3.underlyingGraph.edgeFinset :=
      (edgePairEquiv s(0, 1) s(1, 2) (by decide)).trans
        (Equiv.subtypeEquivRight (fun e ↦ by rw [dirP3_edgeFinset_eq]))
    let S := incidenceS dirP3 o
    let q := (treePath dirP3_isTree 0 2).1.map ι
    (Matrix.of fun i j : Fin 2 ↦
        S (ι (dirP3Erase2Equiv i).1) (mapEdgeFinset dirP3 ι (eE j))).det *
      star ((Matrix.of fun i j : Fin 2 ↦
        S (ι (swapRootEquiv (0 : Fin 3) 2 (by decide) (dirP3Erase2Equiv i)).1)
          (mapEdgeFinset dirP3 ι (eE j))).det) ≠
      (-omega2) ^ ((walkBackwardCount dirP3 q : ℤ) - (walkForwardCount dirP3 q : ℤ)) *
        (-1 : ℂ) ^ walkDigonCount dirP3 q := by
  intro ι eE S q
  have hrep := det_mul_star_isIncidenceS_tree_simplified dirP3 (isIncidenceS_incidenceS dirP3 o)
    dirP3_isTree ι Function.injective_id (by decide : (0 : Fin 3) ≠ 2) dirP3Erase2Equiv eE
  dsimp only at hrep
  rw [hrep]
  obtain ⟨_, ha, hb, hc⟩ := dirP3_path_counts
  rw [ha, hb, hc]
  simp only [Nat.cast_ofNat, Nat.cast_zero, sub_zero, zero_sub, pow_zero, mul_one]
  intro heq
  have h2 : (-omega2) ^ (-2 : ℤ) = omega2 ^ (-2 : ℤ) := by
    rw [show (-omega2 : ℂ) = (-1 : ℂ) * omega2 by ring, mul_zpow]
    norm_num
  rw [h2] at heq
  exact neg_omega2_sq_ne_omega2_inv_sq heq

/-- **Erratum 4b (Lemma 3.4, lines 497–501)**: on `dirP3` (`0 → 1 → 2`, `m = 2`, `a = 2`, `b = 0`),
the paired `T` product equals `-omega2 ^ 2`, disagreeing with literal `omega2 ^ (b - a)`. -/
theorem erratum4_lemma34_swap_ne :
    let ι := SimpleGraph.Hom.id (G := dirP3.underlyingGraph)
    let eE : Fin 2 ≃ dirP3.underlyingGraph.edgeFinset :=
      (edgePairEquiv s(0, 1) s(1, 2) (by decide)).trans
        (Equiv.subtypeEquivRight (fun e ↦ by rw [dirP3_edgeFinset_eq]))
    let Tmat := incidenceT dirP3
    let q := (treePath dirP3_isTree 0 2).1.map ι
    (Matrix.of fun i j : Fin 2 ↦
        Tmat (ι (dirP3Erase2Equiv i).1) (mapEdgeFinset dirP3 ι (eE j))).det *
      star ((Matrix.of fun i j : Fin 2 ↦
        Tmat (ι (swapRootEquiv (0 : Fin 3) 2 (by decide) (dirP3Erase2Equiv i)).1)
          (mapEdgeFinset dirP3 ι (eE j))).det) ≠
      omega2 ^ ((walkBackwardCount dirP3 q : ℤ) - (walkForwardCount dirP3 q : ℤ)) := by
  intro ι eE Tmat q
  have hrep := det_mul_star_isIncidenceT_tree dirP3 (isIncidenceT_incidenceT dirP3)
    dirP3_isTree ι Function.injective_id (by decide : (0 : Fin 3) ≠ 2) dirP3Erase2Equiv eE
  dsimp only at hrep
  rw [hrep]
  obtain ⟨hlen, ha, hb, _⟩ := dirP3_path_counts
  rw [hlen, ha, hb]
  simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, Nat.cast_zero, sub_zero, zero_sub,
    neg_one_mul]
  exact neg_omega2_sq_ne_omega2_inv_sq

/-- **Erratum 4c (Lemma 3.3, missing `(-1)^(m - 1)`)**: on pure-digon `digP3` (`0 ↔ 1 ↔ 2`,
`a = b = 0`, `c = m = 2`), the paired `S` product equals `-1`, whereas literal
`(-omega2) ^ (b - a) * (-1) ^ c = 1`. -/
theorem erratum4_lemma33_sign_ne (o : DigonOrientation digP3) :
    let ι := SimpleGraph.Hom.id (G := digP3.underlyingGraph)
    let eE : Fin 2 ≃ digP3.underlyingGraph.edgeFinset :=
      (edgePairEquiv s(0, 1) s(1, 2) (by decide)).trans
        (Equiv.subtypeEquivRight (fun e ↦ by rw [digP3_edgeFinset_eq]))
    let S := incidenceS digP3 o
    let q := (treePath digP3_isTree 0 2).1.map ι
    (Matrix.of fun i j : Fin 2 ↦
        S (ι (dirP3Erase2Equiv i).1) (mapEdgeFinset digP3 ι (eE j))).det *
      star ((Matrix.of fun i j : Fin 2 ↦
        S (ι (swapRootEquiv (0 : Fin 3) 2 (by decide) (dirP3Erase2Equiv i)).1)
          (mapEdgeFinset digP3 ι (eE j))).det) ≠
      (-omega2) ^ ((walkBackwardCount digP3 q : ℤ) - (walkForwardCount digP3 q : ℤ)) *
        (-1 : ℂ) ^ walkDigonCount digP3 q := by
  intro ι eE S q
  have hrep := det_mul_star_isIncidenceS_tree_simplified digP3 (isIncidenceS_incidenceS digP3 o)
    digP3_isTree ι Function.injective_id (by decide : (0 : Fin 3) ≠ 2) dirP3Erase2Equiv eE
  dsimp only at hrep
  rw [hrep]
  obtain ⟨_, ha, hb, hc⟩ := digP3_path_counts
  rw [ha, hb, hc]
  norm_num

/-- **Erratum 4d (Lemma 3.4, missing `(-1)^(m - 1)`)**: on pure-digon `digP3` (`0 ↔ 1 ↔ 2`,
`a = b = 0`, `m = 2`), the paired `T` product equals `-1`, whereas literal
`omega2 ^ (b - a) = 1`. -/
theorem erratum4_lemma34_sign_ne :
    let ι := SimpleGraph.Hom.id (G := digP3.underlyingGraph)
    let eE : Fin 2 ≃ digP3.underlyingGraph.edgeFinset :=
      (edgePairEquiv s(0, 1) s(1, 2) (by decide)).trans
        (Equiv.subtypeEquivRight (fun e ↦ by rw [digP3_edgeFinset_eq]))
    let Tmat := incidenceT digP3
    let q := (treePath digP3_isTree 0 2).1.map ι
    (Matrix.of fun i j : Fin 2 ↦
        Tmat (ι (dirP3Erase2Equiv i).1) (mapEdgeFinset digP3 ι (eE j))).det *
      star ((Matrix.of fun i j : Fin 2 ↦
        Tmat (ι (swapRootEquiv (0 : Fin 3) 2 (by decide) (dirP3Erase2Equiv i)).1)
          (mapEdgeFinset digP3 ι (eE j))).det) ≠
      omega2 ^ ((walkBackwardCount digP3 q : ℤ) - (walkForwardCount digP3 q : ℤ)) := by
  intro ι eE Tmat q
  have hrep := det_mul_star_isIncidenceT_tree digP3 (isIncidenceT_incidenceT digP3)
    digP3_isTree ι Function.injective_id (by decide : (0 : Fin 3) ≠ 2) dirP3Erase2Equiv eE
  dsimp only at hrep
  rw [hrep]
  obtain ⟨hlen, ha, hb, _⟩ := digP3_path_counts
  rw [hlen, ha, hb]
  norm_num

end Erratum4

end Papers.arxiv_2207_07214
