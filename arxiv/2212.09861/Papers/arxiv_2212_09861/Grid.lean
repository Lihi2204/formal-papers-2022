module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebekah Herrman, Stephen G. Z. Smith,
   "Extending Grundy domination to $k$-Grundy domination", arXiv:2212.09861,
   https://arxiv.org/abs/2212.09861. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.KGrundy
public import PaperLib.Combinatorics.Grid.RectGrid
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2212_09861.DegreeBounds

/-!
# Subsection 4.5: Grid Graphs $P_m \Box P_n$

Formalization in Lean with standard Lean axioms of Subsection 4.5 (`subsec:grids`,
`Main.tex:555–578`) of Rebekah Herrman and Stephen G. Z. Smith,
*Extending Grundy domination to $k$-Grundy domination* (`arXiv:2212.09861`), determining the
$2$-Grundy and $2$-$L$-Grundy domination numbers of finite rectangular grid graphs $P_m \Box P_n$
(both on `SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n` and bridged to
`Combinatorics.Grid.rectGridGraph m n`).

## Main declarations

- **Degrees and minimum degree**: `instDecidableRelBoxProdAdj`,
  `minDegree_pathGraph_boxProd` ($\delta(P_m \Box P_n) = 2$ for $2 \le m, n$), and
  `minDegree_pathGraph_boxProd_one` ($\delta(P_m \Box P_1) = 1$ for $2 \le m$).
- **Column-major sequence and repaired `thm:grid`**: `gridColumnVertex`, `gridColumnSeq`,
  `isKGrundySeq_two_gridColumnSeq`, `thm_grid` ($\gamma_{\mathrm{gr}}^2(P_m \Box P_n) = m n - 1$
  for $2 \le m, n$), `thm_grid_rectGridGraph`, `kGrundyDominationNumber_two_pathGraph`, and
  `kGrundyDominationNumber_two_grid_n_eq_one` ($\gamma_{\mathrm{gr}}^2(P_m \Box P_1) = m$ for
  $2 \le m$).
- **Corollary `lgrid` and bridges**: `pathGraphIsoBoxProdOne`, `cor_lgrid_all` (unrestricted
  $\gamma_{\mathrm{gr}}^{L, 2}(P_m \Box P_n) = m n$ for all $m, n \in \mathbb{N}$),
  `cor_lgrid` (exact hypothesis $m \le n$), and `cor_lgrid_rectGridGraph`.
- **Boundary and concrete checks**: `kGrundyDominationNumber_two_pathGraph_two_boxProd_two`,
  `kLGrundyDominationNumber_two_pathGraph_two_boxProd_two`,
  `kLGrundyDominationNumber_one_pathGraph_two_boxProd_two`, and
  `pathGraph_two_boxProd_two_kGrundy_checks`.

## Source correspondence

Formalizes `Main.tex`, Subsection 4.5: minimum-degree evaluation, Theorem 4.10, and
Corollary 4.11.

## Formalization notes

- Subsection 4.5 asserts that the smallest vertex degree of $P_m \Box P_n$ is $2$ for all finite
  $m, n$, and Theorem 4.10 claims $\gamma_{\mathrm{gr}}^2(P_m \Box P_n) = m n - 1$ for $m \ge 2$
  and $n \ge 1$. At $n = 1$ ($m \ge 2$), `minDegree_pathGraph_boxProd_one` shows
  $\delta(P_m \Box P_1) = 1 < 2$, and `kGrundyDominationNumber_two_grid_n_eq_one` proves
  $\gamma_{\mathrm{gr}}^2(P_m \Box P_1) = m \ne m \cdot 1 - 1$. Thus `thm_grid` strengthens the
  hypothesis to $2 \le m, 2 \le n$ here (with the counterexample disproof recorded in
  `Errata.lean`).
-/

public section

namespace Papers.arxiv_2212_09861

open SimpleGraph

/-! ### 1. Degrees and Minimum Degree of Grid Graphs -/

section Degrees

/-- Decidability of adjacency in the Cartesian box product `G □ H`. -/
scoped instance instDecidableRelBoxProdAdj {α β : Type*} (G : SimpleGraph α)
    (H : SimpleGraph β) [DecidableEq α] [DecidableEq β] [DecidableRel G.Adj]
    [DecidableRel H.Adj] : DecidableRel (G □ H).Adj :=
  fun x y ↦ inferInstanceAs <|
    Decidable (G.Adj x.1 y.1 ∧ x.2 = y.2 ∨ H.Adj x.2 y.2 ∧ x.1 = y.1)

private lemma degree_pathGraph_one (x : Fin 1) : (pathGraph 1).degree x = 0 :=
  degree_eq_zero_of_subsingleton x

private lemma one_le_degree_pathGraph {n : ℕ} (hn : 2 ≤ n) (x : Fin n) :
    1 ≤ (pathGraph n).degree x := by
  by_cases hx : x.1 = 0
  · have hadj : (pathGraph n).Adj x ⟨1, by omega⟩ := by
      rw [pathGraph_adj]; left; dsimp; omega
    exact hadj.degree_pos_left
  · have hadj : (pathGraph n).Adj x ⟨x.1 - 1, by omega⟩ := by
      rw [pathGraph_adj]; right; dsimp; omega
    exact hadj.degree_pos_left

private lemma degree_pathGraph_zero {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).degree ⟨0, by omega⟩ = 1 := by
  refine (pathGraph n).degree_eq_one_iff_existsUnique_adj.mpr ?_
  refine ⟨⟨1, by omega⟩, pathGraph_adj.mpr (Or.inl rfl), fun w hw ↦ ?_⟩
  dsimp only at hw
  rw [pathGraph_adj] at hw
  apply Fin.ext
  dsimp at hw ⊢
  omega

/-- For `2 ≤ m` and `2 ≤ n`, the Cartesian grid graph `pathGraph m □ pathGraph n` has minimum
degree `2`. -/
theorem minDegree_pathGraph_boxProd {m n : ℕ}
    {_ : DecidableRel (pathGraph m □ pathGraph n).Adj} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (pathGraph m □ pathGraph n).minDegree = 2 := by
  have : Nonempty (Fin m × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  refine le_antisymm ?_ ?_
  · have hle := (pathGraph m □ pathGraph n).minDegree_le_degree
      (⟨0, by omega⟩, ⟨0, by omega⟩)
    rw [degree_boxProd, degree_pathGraph_zero hm, degree_pathGraph_zero hn] at hle
    exact hle
  · refine (pathGraph m □ pathGraph n).le_minDegree_of_forall_le_degree 2 fun x ↦ ?_
    rw [degree_boxProd]
    exact Nat.add_le_add (one_le_degree_pathGraph hm x.1) (one_le_degree_pathGraph hn x.2)

/-- For `2 ≤ m`, the `m × 1` grid `pathGraph m □ pathGraph 1` has minimum degree `1`,
confirming that `n = 1` violates $\delta \ge 2$. -/
theorem minDegree_pathGraph_boxProd_one {m : ℕ}
    {_ : DecidableRel (pathGraph m □ pathGraph 1).Adj} (hm : 2 ≤ m) :
    (pathGraph m □ pathGraph 1).minDegree = 1 := by
  have : Nonempty (Fin m × Fin 1) := ⟨(⟨0, by omega⟩, 0)⟩
  refine le_antisymm ?_ ?_
  · have hle := (pathGraph m □ pathGraph 1).minDegree_le_degree (⟨0, by omega⟩, (0 : Fin 1))
    rw [degree_boxProd, degree_pathGraph_zero hm, degree_pathGraph_one 0] at hle
    exact hle
  · refine (pathGraph m □ pathGraph 1).le_minDegree_of_forall_le_degree 1 fun x ↦ ?_
    rw [degree_boxProd, degree_pathGraph_one x.2, add_zero]
    exact one_le_degree_pathGraph hm x.1

end Degrees

/-! ### 2. Column-Major Sequence and Theorem `thm:grid` -/

section GridMain

private lemma ncard_lt_two_of_empty {α : Type*} {s : Set α}
    (hs : ∀ x, x ∉ s) : s.ncard < 2 := by
  have hempty : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr hs
  rw [hempty, Set.ncard_empty]
  decide

private lemma ncard_lt_two_of_subset_singleton {α : Type*} [Finite α] {s : Set α} (a : α)
    (hs : ∀ x ∈ s, x = a) : s.ncard < 2 := by
  have hsub : s ⊆ {a} := fun x hx ↦ Set.mem_singleton_iff.mpr (hs x hx)
  exact lt_of_le_of_lt ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq
    (Set.ncard_singleton a)) (by decide)

/-- The `k`-th vertex in column-major order of `Fin m × Fin n` (covering columns `0, ..., n - 2`
in full and rows `0, ..., m - 2` of column `n - 1`). -/
@[expose] def gridColumnVertex (m n : ℕ) (k : Fin (m * n - 1)) : Fin m × Fin n :=
  have hm : 0 < m := Nat.pos_of_ne_zero fun h ↦ by
    rw [h, zero_mul, Nat.zero_sub] at k; exact Fin.elim0 k
  (⟨k.1 % m, Nat.mod_lt _ hm⟩,
    ⟨k.1 / m, (Nat.div_lt_iff_lt_mul hm).mpr
      ((lt_of_lt_of_le k.2 (Nat.sub_le _ _)).trans_eq (mul_comm m n))⟩)

lemma gridColumnVertex_def (m n : ℕ) (k : Fin (m * n - 1)) :
    gridColumnVertex m n k =
      (⟨k.1 % m, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h ↦ by
          rw [h, zero_mul, Nat.zero_sub] at k; exact Fin.elim0 k)⟩,
        ⟨k.1 / m, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero fun h ↦ by
            rw [h, zero_mul, Nat.zero_sub] at k; exact Fin.elim0 k)).mpr
          ((lt_of_lt_of_le k.2 (Nat.sub_le _ _)).trans_eq (mul_comm m n))⟩) := rfl

@[simp, grind =] lemma gridColumnVertex_fst (m n : ℕ) (k : Fin (m * n - 1)) :
    (gridColumnVertex m n k).1.1 = k.1 % m := rfl

@[simp, grind =] lemma gridColumnVertex_snd (m n : ℕ) (k : Fin (m * n - 1)) :
    (gridColumnVertex m n k).2.1 = k.1 / m := rfl

/-- Explicit column-major vertex sequence of length `m * n - 1` in `Fin m × Fin n`: all `m`
rows of columns `0, ..., n - 2`, followed by rows `0, ..., m - 2` of column `n - 1`. -/
@[expose] def gridColumnSeq (m n : ℕ) : List (Fin m × Fin n) :=
  (List.finRange (m * n - 1)).map (gridColumnVertex m n)

lemma gridColumnSeq_def (m n : ℕ) :
    gridColumnSeq m n = (List.finRange (m * n - 1)).map (gridColumnVertex m n) := rfl

@[simp, grind =] lemma gridColumnSeq_length (m n : ℕ) :
    (gridColumnSeq m n).length = m * n - 1 := by
  rw [gridColumnSeq_def, List.length_map, List.length_finRange]

lemma gridColumnSeq_getElem (m n : ℕ) (i : Fin (gridColumnSeq m n).length) :
    (gridColumnSeq m n)[i] =
      gridColumnVertex m n ⟨i.1, (gridColumnSeq_length m n) ▸ i.2⟩ := by
  change (gridColumnSeq m n)[i.1] = _
  simp only [gridColumnSeq_def, List.getElem_map, List.getElem_finRange, Fin.cast_mk]

private lemma gridColumnVertex_injective (m n : ℕ) :
    Function.Injective (gridColumnVertex m n) := by
  intro k₁ k₂ h
  have h1 : k₁.1 % m = k₂.1 % m := by
    have := congrArg (fun p : Fin m × Fin n ↦ p.1.1) h
    simpa using this
  have h2 : k₁.1 / m = k₂.1 / m := by
    have := congrArg (fun p : Fin m × Fin n ↦ p.2.1) h
    simpa using this
  apply Fin.ext
  have hd1 := Nat.div_add_mod k₁.1 m
  have hd2 := Nat.div_add_mod k₂.1 m
  rw [h1, h2] at hd1
  omega

/-- Every vertex in `gridColumnSeq m n` is distinct. -/
theorem gridColumnSeq_nodup (m n : ℕ) : (gridColumnSeq m n).Nodup :=
  (List.nodup_finRange _).map (gridColumnVertex_injective m n)

/-- For `2 ≤ m` and `2 ≤ n`, `gridColumnSeq m n` is a valid $2$-Grundy sequence on
`pathGraph m □ pathGraph n`. -/
theorem isKGrundySeq_two_gridColumnSeq {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (pathGraph m □ pathGraph n).IsKGrundySeq 2 (gridColumnSeq m n) := by
  refine (isKGrundySeq_iff (pathGraph m □ pathGraph n) 2 _).mpr
    ⟨gridColumnSeq_nodup m n, fun i ↦ ?_⟩
  have hlen : (gridColumnSeq m n).length = m * n - 1 := gridColumnSeq_length m n
  have hi : i.1 < m * n - 1 := hlen ▸ i.2
  have hSi_fst : (gridColumnSeq m n)[i].1.1 = i.1 % m := by
    rw [gridColumnSeq_getElem]; exact gridColumnVertex_fst m n _
  have hSi_snd : (gridColumnSeq m n)[i].2.1 = i.1 / m := by
    rw [gridColumnSeq_getElem]; exact gridColumnVertex_snd m n _
  set a := i.1 % m
  set b := i.1 / m
  have ha : a < m := Nat.mod_lt _ (by omega)
  have hi_eq : m * b + a = i.1 := Nat.div_add_mod i.1 m
  have hb : b < n := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr
    ((lt_of_lt_of_le hi (Nat.sub_le _ _)).trans_eq (mul_comm m n))
  by_cases hb_lt : b < n - 1
  · let w : Fin m × Fin n := (⟨a, ha⟩, ⟨b + 1, by omega⟩)
    have hw_adj : (pathGraph m □ pathGraph n).Adj (gridColumnSeq m n)[i] w := by
      rw [boxProd_adj]
      right
      refine ⟨pathGraph_adj.mpr (Or.inl ?_), Fin.ext ?_⟩
      · change (gridColumnSeq m n)[i].2.1 + 1 = b + 1
        rw [hSi_snd]
      · exact hSi_fst
    refine ⟨w, (mem_kGrundyFootprint_iff ..).mpr
      ⟨Or.inr hw_adj, ncard_lt_two_of_empty fun j hj ↦ ?_⟩⟩
    have hj_lt : j.1 < i.1 := hj.1
    have hSj_fst : (gridColumnSeq m n)[j].1.1 = j.1 % m := by
      rw [gridColumnSeq_getElem]; exact gridColumnVertex_fst m n _
    have hSj_snd : (gridColumnSeq m n)[j].2.1 = j.1 / m := by
      rw [gridColumnSeq_getElem]; exact gridColumnVertex_snd m n _
    set a' := j.1 % m
    set b' := j.1 / m
    have hj_eq : m * b' + a' = j.1 := Nat.div_add_mod j.1 m
    have hb'_le : b' ≤ b := Nat.div_le_div_right (le_of_lt hj_lt)
    rcases (mem_closedNeighborSet (pathGraph m □ pathGraph n)
        (gridColumnSeq m n)[j] w).mp hj.2 with heq | hadj
    · have h2 : (b + 1 : ℕ) = (gridColumnSeq m n)[j].2.1 :=
        congrArg (fun p : Fin m × Fin n ↦ p.2.1) heq
      rw [hSj_snd] at h2
      omega
    · rw [boxProd_adj] at hadj
      rcases hadj with ⟨_, h2⟩ | ⟨hadj2, h1⟩
      · have h2' : (gridColumnSeq m n)[j].2.1 = b + 1 :=
          congrArg Fin.val h2
        rw [hSj_snd] at h2'
        omega
      · have h1' : (gridColumnSeq m n)[j].1.1 = a := congrArg Fin.val h1
        rw [hSj_fst] at h1'
        rw [pathGraph_adj, hSj_snd] at hadj2
        change b' + 1 = b + 1 ∨ (b + 1) + 1 = b' at hadj2
        have hb'_eq : b' = b := by omega
        rw [h1', hb'_eq] at hj_eq
        omega
  · have hb_eq : b = n - 1 := by omega
    have hmul : m * (n - 1) + m = m * n := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
    have ha1 : a + 1 < m := by
      rw [hb_eq] at hi_eq
      omega
    let w : Fin m × Fin n := (⟨a + 1, ha1⟩, ⟨n - 1, by omega⟩)
    have hw_adj : (pathGraph m □ pathGraph n).Adj (gridColumnSeq m n)[i] w := by
      rw [boxProd_adj]
      left
      refine ⟨pathGraph_adj.mpr (Or.inl ?_), Fin.ext ?_⟩
      · change (gridColumnSeq m n)[i].1.1 + 1 = a + 1
        rw [hSi_fst]
      · rw [hSi_snd, hb_eq]
    have hmul2 : m * (n - 2) + m = m * (n - 1) := by
      rw [← Nat.mul_add_one, show n - 2 + 1 = n - 1 by omega]
    have hj0_lt : m * (n - 2) + (a + 1) < (gridColumnSeq m n).length := by
      rw [hlen]
      omega
    let j₀ : Fin (gridColumnSeq m n).length := ⟨m * (n - 2) + (a + 1), hj0_lt⟩
    refine ⟨w, (mem_kGrundyFootprint_iff ..).mpr
      ⟨Or.inr hw_adj, ncard_lt_two_of_subset_singleton j₀ fun j hj ↦ ?_⟩⟩
    have hj_lt : j.1 < i.1 := hj.1
    have hSj_fst : (gridColumnSeq m n)[j].1.1 = j.1 % m := by
      rw [gridColumnSeq_getElem]; exact gridColumnVertex_fst m n _
    have hSj_snd : (gridColumnSeq m n)[j].2.1 = j.1 / m := by
      rw [gridColumnSeq_getElem]; exact gridColumnVertex_snd m n _
    set a' := j.1 % m
    set b' := j.1 / m
    have hj_eq : m * b' + a' = j.1 := Nat.div_add_mod j.1 m
    have hb'_le : b' ≤ n - 1 := by
      have := Nat.div_le_div_right (c := m) (le_of_lt hj_lt)
      change b' ≤ b at this
      omega
    rw [hb_eq] at hi_eq
    apply Fin.ext
    change j.1 = m * (n - 2) + (a + 1)
    rcases (mem_closedNeighborSet (pathGraph m □ pathGraph n)
        (gridColumnSeq m n)[j] w).mp hj.2 with heq | hadj
    · have h1 : (a + 1 : ℕ) = (gridColumnSeq m n)[j].1.1 :=
        congrArg (fun p : Fin m × Fin n ↦ p.1.1) heq
      have h2 : n - 1 = (gridColumnSeq m n)[j].2.1 :=
        congrArg (fun p : Fin m × Fin n ↦ p.2.1) heq
      rw [hSj_fst] at h1
      rw [hSj_snd] at h2
      rw [← h2, ← h1] at hj_eq
      omega
    · rw [boxProd_adj] at hadj
      rcases hadj with ⟨hadj1, h2⟩ | ⟨hadj2, h1⟩
      · have h2' : (gridColumnSeq m n)[j].2.1 = n - 1 := congrArg Fin.val h2
        rw [hSj_snd] at h2'
        rw [pathGraph_adj, hSj_fst] at hadj1
        change a' + 1 = a + 1 ∨ (a + 1) + 1 = a' at hadj1
        rcases hadj1 with ha' | ha'
        · have ha'_eq : a' = a := by omega
          rw [h2', ha'_eq] at hj_eq
          omega
        · rw [h2', ← ha'] at hj_eq
          omega
      · have h1' : (gridColumnSeq m n)[j].1.1 = a + 1 := congrArg Fin.val h1
        rw [hSj_fst] at h1'
        rw [pathGraph_adj, hSj_snd] at hadj2
        change b' + 1 = n - 1 ∨ (n - 1) + 1 = b' at hadj2
        have hb'_eq : b' = n - 2 := by omega
        rw [hb'_eq, h1'] at hj_eq
        omega

/-- **Repaired Theorem `thm:grid`**: for `2 ≤ m` and `2 ≤ n`, the $2$-Grundy domination number of
the grid graph $P_m \Box P_n$ is $\gamma_{\mathrm{gr}}^2(P_m \Box P_n) = m n - 1$. -/
theorem thm_grid {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (pathGraph m □ pathGraph n).kGrundyDominationNumber 2 = m * n - 1 := by
  have : Nonempty (Fin m × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have hmn2 : 2 ≤ m * n := hm.trans (Nat.le_mul_of_pos_right m (by omega))
  have hle : (pathGraph m □ pathGraph n).kGrundyDominationNumber 2 ≤ m * n - 1 := by
    have hup := kGrundyDominationNumber_le_card_sub_minDegree_add_sub_one
      (pathGraph m □ pathGraph n) (k := 2) (by decide) (by rw [minDegree_pathGraph_boxProd hm hn])
    rw [minDegree_pathGraph_boxProd hm hn, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin] at hup
    omega
  have hge : m * n - 1 ≤ (pathGraph m □ pathGraph n).kGrundyDominationNumber 2 := by
    simpa [gridColumnSeq_length] using
      (isKGrundySeq_two_gridColumnSeq hm hn).length_le_kGrundyDominationNumber
  exact le_antisymm hle hge

/-- Bridge of `thm_grid` to `Combinatorics.Grid.rectGridGraph`: for `2 ≤ m` and `2 ≤ n`,
$\gamma_{\mathrm{gr}}^2(\Gamma_{m, n}) = m n - 1$. -/
theorem thm_grid_rectGridGraph {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (Combinatorics.Grid.rectGridGraph m n).kGrundyDominationNumber 2 = m * n - 1 := by
  rw [(Combinatorics.Grid.rectGridIsoBoxProd m n).kGrundyDominationNumber_eq 2, thm_grid hm hn]

end GridMain

/-! ### 3. Paths, the `n = 1` Grid Case, and Corollary `lgrid` -/

section LGridAndBoundary

/-- Canonical graph isomorphism `pathGraph m ≃g pathGraph m □ pathGraph 1`. -/
@[expose] def pathGraphIsoBoxProdOne (m : ℕ) : pathGraph m ≃g pathGraph m □ pathGraph 1 where
  toFun a := (a, 0)
  invFun p := p.1
  left_inv _ := rfl
  right_inv p := Prod.ext rfl (Subsingleton.elim 0 p.2)
  map_rel_iff' {_ _} := boxProd_adj_left

lemma pathGraphIsoBoxProdOne_def (m : ℕ) :
    (pathGraphIsoBoxProdOne m).toFun = fun a ↦ (a, (0 : Fin 1)) := rfl

@[simp, grind =] lemma pathGraphIsoBoxProdOne_apply (m : ℕ) (a : Fin m) :
    pathGraphIsoBoxProdOne m a = (a, 0) := rfl

@[simp, grind =] lemma pathGraphIsoBoxProdOne_symm_apply (m : ℕ) (p : Fin m × Fin 1) :
    (pathGraphIsoBoxProdOne m).symm p = p.1 := rfl

/-- `List.finRange m` is a valid $2$-Grundy sequence on `pathGraph m`. -/
theorem isKGrundySeq_two_finRange_pathGraph (m : ℕ) :
    (pathGraph m).IsKGrundySeq 2 (List.finRange m) := by
  let S : List (Fin m) := List.finRange m
  refine (isKGrundySeq_iff (pathGraph m) 2 S).mpr ⟨List.nodup_finRange m, fun i ↦ ?_⟩
  have hi : i.1 < m := by simpa [S] using i.2
  have hSi : S[i].1 = i.1 := by simp [S]
  by_cases hi1 : i.1 + 1 < m
  · let w : Fin m := ⟨i.1 + 1, hi1⟩
    have hw_adj : (pathGraph m).Adj S[i] w :=
      pathGraph_adj.mpr (Or.inl (by simp [S, w]))
    refine ⟨w, (mem_kGrundyFootprint_iff ..).mpr
      ⟨Or.inr hw_adj, ncard_lt_two_of_empty fun j hj ↦ ?_⟩⟩
    have hj_lt : j.1 < i.1 := hj.1
    have hSj : S[j].1 = j.1 := by simp [S]
    rcases (mem_closedNeighborSet (pathGraph m) S[j] w).mp hj.2 with heq | hadj
    · have hval := congrArg Fin.val heq
      simp only [w, hSj] at hval
      omega
    · rw [pathGraph_adj] at hadj
      simp only [w, hSj] at hadj
      omega
  · refine ⟨S[i], (mem_kGrundyFootprint_iff ..).mpr
      ⟨(pathGraph m).self_mem_closedNeighborSet S[i], ?_⟩⟩
    let j₀ : Fin S.length := ⟨i.1 - 1, by simp only [S, List.length_finRange]; omega⟩
    refine ncard_lt_two_of_subset_singleton j₀ fun j hj ↦ ?_
    have hj_lt : j.1 < i.1 := hj.1
    have hSj : S[j].1 = j.1 := by simp [S]
    apply Fin.ext
    rcases (mem_closedNeighborSet (pathGraph m) S[j] S[i]).mp hj.2 with heq | hadj
    · have hval := congrArg Fin.val heq
      rw [hSj, hSi] at hval
      omega
    · rw [pathGraph_adj, hSj, hSi] at hadj
      change j.1 = i.1 - 1
      omega

/-- For every `m : ℕ`, the path graph `pathGraph m` has $2$-Grundy domination number `m`. -/
theorem kGrundyDominationNumber_two_pathGraph (m : ℕ) :
    (pathGraph m).kGrundyDominationNumber 2 = m := by
  have hle : (pathGraph m).kGrundyDominationNumber 2 ≤ m := by
    simpa [Fintype.card_fin] using (pathGraph m).kGrundyDominationNumber_le_card 2
  have hge : m ≤ (pathGraph m).kGrundyDominationNumber 2 := by
    simpa [List.length_finRange] using
      (isKGrundySeq_two_finRange_pathGraph m).length_le_kGrundyDominationNumber
  exact le_antisymm hle hge

/-- For every `m : ℕ`, the path graph `pathGraph m` has $2$-$L$-Grundy domination number `m`. -/
theorem kLGrundyDominationNumber_two_pathGraph (m : ℕ) :
    (pathGraph m).kLGrundyDominationNumber 2 = m := by
  have hle : (pathGraph m).kLGrundyDominationNumber 2 ≤ m := by
    simpa [Fintype.card_fin] using (pathGraph m).kLGrundyDominationNumber_le_card 2
  have hge : m ≤ (pathGraph m).kLGrundyDominationNumber 2 :=
    calc
      m = (pathGraph m).kGrundyDominationNumber 2 :=
        (kGrundyDominationNumber_two_pathGraph m).symm
      _ ≤ (pathGraph m).kLGrundyDominationNumber 2 :=
        (pathGraph m).kGrundyDominationNumber_le_kLGrundyDominationNumber 2
  exact le_antisymm hle hge

/-- Explicit $2$-Grundy sequence `[(0, 0), ..., (m - 1, 0)]` on `pathGraph m □ pathGraph 1`. -/
theorem isKGrundySeq_two_grid_n_eq_one (m : ℕ) :
    (pathGraph m □ pathGraph 1).IsKGrundySeq 2
      ((List.finRange m).map fun a ↦ (a, (0 : Fin 1))) := by
  have hmap : ((List.finRange m).map fun a ↦ (a, (0 : Fin 1))) =
      (List.finRange m).map (pathGraphIsoBoxProdOne m) := rfl
  rw [hmap, (pathGraphIsoBoxProdOne m).isKGrundySeq_map_iff]
  exact isKGrundySeq_two_finRange_pathGraph m

/-- Exact $n = 1$ formula explaining the erratum in `thm:grid`: for every `m : ℕ` (and in
particular `2 ≤ m`, where `m ≠ m * 1 - 1`),
$\gamma_{\mathrm{gr}}^2(P_m \Box P_1) = m$, witnessed by `[(0, 0), ..., (m - 1, 0)]`. -/
theorem kGrundyDominationNumber_two_grid_n_eq_one (m : ℕ) :
    (pathGraph m □ pathGraph 1).kGrundyDominationNumber 2 = m := by
  rw [← (pathGraphIsoBoxProdOne m).kGrundyDominationNumber_eq 2,
    kGrundyDominationNumber_two_pathGraph m]

/-- Explicit $2$-$L$-sequence `[(0, 0), ..., (0, n - 1)]` on `pathGraph 1 □ pathGraph n`. -/
theorem isKLGrundySeq_two_one_boxProd_rowSeq (n : ℕ) :
    (pathGraph 1 □ pathGraph n).IsKLGrundySeq 2
      ((List.finRange n).map fun j ↦ ((0 : Fin 1), j)) := by
  let e : pathGraph n ≃g pathGraph 1 □ pathGraph n :=
    (pathGraphIsoBoxProdOne n).trans (boxProdComm (pathGraph n) (pathGraph 1))
  have hmap : ((List.finRange n).map fun j ↦ ((0 : Fin 1), j)) = (List.finRange n).map e := by
    apply List.map_congr_left
    intro j _
    rfl
  rw [hmap, e.isKLGrundySeq_map_iff]
  exact (isKGrundySeq_two_finRange_pathGraph n).isKLGrundySeq

/-- **Unrestricted Corollary `lgrid`**: for all `m n : ℕ`,
$\gamma_{\mathrm{gr}}^{L, 2}(P_m \Box P_n) = m n$. -/
theorem cor_lgrid_all (m n : ℕ) :
    (pathGraph m □ pathGraph n).kLGrundyDominationNumber 2 = m * n := by
  by_cases hm0 : m = 0
  · subst hm0
    simpa using (pathGraph 0 □ pathGraph n).kLGrundyDominationNumber_of_isEmpty 2
  by_cases hn0 : n = 0
  · subst hn0
    simpa using (pathGraph m □ pathGraph 0).kLGrundyDominationNumber_of_isEmpty 2
  by_cases hm1 : m = 1
  · subst hm1
    let e : pathGraph n ≃g pathGraph 1 □ pathGraph n :=
      (pathGraphIsoBoxProdOne n).trans (boxProdComm (pathGraph n) (pathGraph 1))
    rw [← e.kLGrundyDominationNumber_eq 2, kLGrundyDominationNumber_two_pathGraph n, one_mul]
  by_cases hn1 : n = 1
  · subst hn1
    rw [← (pathGraphIsoBoxProdOne m).kLGrundyDominationNumber_eq 2,
      kLGrundyDominationNumber_two_pathGraph m, mul_one]
  have hm : 2 ≤ m := by omega
  have hn : 2 ≤ n := by omega
  have : Nonempty (Fin m × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have hle : (pathGraph m □ pathGraph n).kLGrundyDominationNumber 2 ≤ m * n := by
    simpa [Fintype.card_prod, Fintype.card_fin] using
      (pathGraph m □ pathGraph n).kLGrundyDominationNumber_le_card 2
  have hge : m * n ≤ (pathGraph m □ pathGraph n).kLGrundyDominationNumber 2 := by
    have hsep := kGrundyDominationNumber_add_one_le_kLGrundyDominationNumber
      (pathGraph m □ pathGraph n) (k := 2) (by decide) (by rw [minDegree_pathGraph_boxProd hm hn])
    rw [thm_grid hm hn] at hsep
    have hpos : 1 ≤ m * n := Nat.mul_pos (by omega) (by omega)
    omega
  exact le_antisymm hle hge

/-- **Corollary `lgrid`** (`Main.tex:576–578`): for `m ≤ n`,
$\gamma_{\mathrm{gr}}^{L, 2}(P_m \Box P_n) = m n$. -/
theorem cor_lgrid {m n : ℕ} (hmn : m ≤ n) :
    (pathGraph m □ pathGraph n).kLGrundyDominationNumber 2 = m * n := by
  by_cases hm0 : m = 0
  · subst hm0
    simpa using (pathGraph 0 □ pathGraph n).kLGrundyDominationNumber_of_isEmpty 2
  by_cases hm1 : m = 1
  · subst hm1
    let e : pathGraph n ≃g pathGraph 1 □ pathGraph n :=
      (pathGraphIsoBoxProdOne n).trans (boxProdComm (pathGraph n) (pathGraph 1))
    rw [← e.kLGrundyDominationNumber_eq 2, kLGrundyDominationNumber_two_pathGraph n, one_mul]
  have hm : 2 ≤ m := by omega
  have hn : 2 ≤ n := hm.trans hmn
  have : Nonempty (Fin m × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have hle : (pathGraph m □ pathGraph n).kLGrundyDominationNumber 2 ≤ m * n := by
    simpa [Fintype.card_prod, Fintype.card_fin] using
      (pathGraph m □ pathGraph n).kLGrundyDominationNumber_le_card 2
  have hge : m * n ≤ (pathGraph m □ pathGraph n).kLGrundyDominationNumber 2 := by
    have hsep := kGrundyDominationNumber_add_one_le_kLGrundyDominationNumber
      (pathGraph m □ pathGraph n) (k := 2) (by decide) (by rw [minDegree_pathGraph_boxProd hm hn])
    rw [thm_grid hm hn] at hsep
    have hpos : 1 ≤ m * n := Nat.mul_pos (by omega) (by omega)
    omega
  exact le_antisymm hle hge

/-- Bridge of `cor_lgrid_all` to `Combinatorics.Grid.rectGridGraph`: for all `m n : ℕ`,
$\gamma_{\mathrm{gr}}^{L, 2}(\Gamma_{m, n}) = m n$. -/
theorem cor_lgrid_rectGridGraph (m n : ℕ) :
    (Combinatorics.Grid.rectGridGraph m n).kLGrundyDominationNumber 2 = m * n := by
  rw [(Combinatorics.Grid.rectGridIsoBoxProd m n).kLGrundyDominationNumber_eq 2,
    cor_lgrid_all m n]

end LGridAndBoundary

/-! ### 4. Concrete $P_2 \Box P_2$ Sanity and Boundary Checks -/

section ConcreteChecks

/-- Concrete $P_2 \Box P_2$ check for `thm_grid`:
$\gamma_{\mathrm{gr}}^2(P_2 \Box P_2) = 2 \cdot 2 - 1 = 3$. -/
theorem kGrundyDominationNumber_two_pathGraph_two_boxProd_two :
    (pathGraph 2 □ pathGraph 2).kGrundyDominationNumber 2 = 3 := by
  simpa using thm_grid (m := 2) (n := 2) (by decide) (by decide)

/-- Concrete $P_2 \Box P_2$ check for `cor_lgrid`:
$\gamma_{\mathrm{gr}}^{L, 2}(P_2 \Box P_2) = 2 \cdot 2 = 4$. -/
theorem kLGrundyDominationNumber_two_pathGraph_two_boxProd_two :
    (pathGraph 2 □ pathGraph 2).kLGrundyDominationNumber 2 = 4 := by
  simpa using cor_lgrid_all 2 2

/-- Concrete $k = 1$ boundary check on $P_2 \Box P_2$:
$\gamma_{\mathrm{gr}}^{L, 1}(P_2 \Box P_2) = 3 < 4$, showing $k = 2$ is necessary for reaching
$m n$. -/
theorem kLGrundyDominationNumber_one_pathGraph_two_boxProd_two :
    (pathGraph 2 □ pathGraph 2).kLGrundyDominationNumber 1 = 3 := by
  have : Nonempty (Fin 2 × Fin 2) := ⟨(0, 0)⟩
  have hle : (pathGraph 2 □ pathGraph 2).kLGrundyDominationNumber 1 ≤ 3 := by
    have hup := kLGrundyDominationNumber_le_card_sub_minDegree_add (pathGraph 2 □ pathGraph 2) 1
    rw [minDegree_pathGraph_boxProd (m := 2) (n := 2) (by decide) (by decide),
      Fintype.card_prod, Fintype.card_fin] at hup
    omega
  let S : List (Fin 2 × Fin 2) := [(0, 0), (1, 1), (0, 1)]
  have hS : (pathGraph 2 □ pathGraph 2).IsKLGrundySeq 1 S := by
    refine (isKLGrundySeq_iff (pathGraph 2 □ pathGraph 2) 1 S).mpr ⟨by decide, fun i ↦ ?_⟩
    fin_cases i <;> dsimp
    · refine ⟨(0, 0), (mem_kLGrundyFootprint_iff ..).mpr
        ⟨(pathGraph 2 □ pathGraph 2).self_mem_closedNeighborSet (0, 0), ?_⟩⟩
      exact lt_of_eq_of_lt ((Set.ncard_eq_zero (Set.toFinite _)).mpr (by
        ext j; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hj; exact absurd hj (Fin.not_lt_zero j))) (by decide)
    · refine ⟨(1, 1), (mem_kLGrundyFootprint_iff ..).mpr
        ⟨(pathGraph 2 □ pathGraph 2).self_mem_closedNeighborSet (1, 1), ?_⟩⟩
      exact lt_of_eq_of_lt ((Set.ncard_eq_zero (Set.toFinite _)).mpr (by
        ext j; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hj hmem
        have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj)
        subst hj0
        simp [S, mem_neighborSet, boxProd_adj, pathGraph_adj] at hmem)) (by decide)
    · have hadj01 : (pathGraph 2 □ pathGraph 2).Adj (0, 1) (0, 0) :=
        boxProd_adj_right.mpr (pathGraph_adj.mpr (Or.inr rfl))
      refine ⟨(0, 0), (mem_kLGrundyFootprint_iff ..).mpr ⟨Or.inr hadj01, ?_⟩⟩
      exact lt_of_eq_of_lt ((Set.ncard_eq_zero (Set.toFinite _)).mpr (by
        ext j; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hj hmem
        fin_cases j
        · exact (pathGraph 2 □ pathGraph 2).loopless.irrefl (0, 0) hmem
        · simp [S, mem_neighborSet, boxProd_adj, pathGraph_adj] at hmem
        · exact absurd hj (lt_irrefl _))) (by decide)
  have hge : 3 ≤ (pathGraph 2 □ pathGraph 2).kLGrundyDominationNumber 1 := by
    simpa [S] using hS.length_le_kLGrundyDominationNumber
  exact le_antisymm hle hge

/-- Combined concrete sanity check on $P_2 \Box P_2$: $\gamma_{\mathrm{gr}}^2 = 3$,
$\gamma_{\mathrm{gr}}^{L, 2} = 4$, and $\gamma_{\mathrm{gr}}^{L, 1} = 3 < 4$. -/
theorem pathGraph_two_boxProd_two_kGrundy_checks :
    (pathGraph 2 □ pathGraph 2).kGrundyDominationNumber 2 = 3 ∧
      (pathGraph 2 □ pathGraph 2).kLGrundyDominationNumber 2 = 4 ∧
      (pathGraph 2 □ pathGraph 2).kLGrundyDominationNumber 1 = 3 ∧
      (pathGraph 2 □ pathGraph 2).kLGrundyDominationNumber 1 < 4 :=
  ⟨kGrundyDominationNumber_two_pathGraph_two_boxProd_two,
    kLGrundyDominationNumber_two_pathGraph_two_boxProd_two,
    kLGrundyDominationNumber_one_pathGraph_two_boxProd_two,
    by rw [kLGrundyDominationNumber_one_pathGraph_two_boxProd_two]; decide⟩

end ConcreteChecks

end Papers.arxiv_2212_09861
