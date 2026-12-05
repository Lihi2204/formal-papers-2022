module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Weilacher, "Computable vs Descriptive
   Combinatorics of Local Problems on Trees", arXiv:2208.06689,
   https://arxiv.org/abs/2208.06689, DOI: https://doi.org/10.1017/jsl.2023.47. Original paper
   copyright (c) 2024 Felix Weilacher, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06689.Defs

/-!
# Finite-Tree Toast Coloring Engine for Full LCLs

This module implements the deterministic finite-tree toast-coloring engine (`[G+_trees]`
Proposition 6.4) for full LCLs, proves existence of extensions via Prim's algorithm and outward
tree filling, and establishes correctness and nesting consistency (`solvePiece_spec`) of the
canonical bottom-up solver `solvePiece`.
-/

public section

namespace Papers.arxiv_2208_06689

open Set SimpleGraph

/-! ### Finite Piece Descriptors and Bottom-Up Canonical Solver -/

/-- Finite combinatorial descriptor `(k, ports, subs)` of a toast piece `C`: `k` is the vertex
count, `ports` is a `k × Δ` table giving `some (v, q)` when port `p` of vertex `u` meets port `q`
of vertex `v` inside `C` (and `none` otherwise), and `subs` lists the strictly sorted index lists
of strict sub-pieces `D ⊂ C`. -/
abbrev PieceDesc := ℕ × List (List (Option (ℕ × ℕ))) × List (List ℕ)

/-- Safe lookup in a `List ℕ` defaulting to `0`. -/
def getNat (l : List ℕ) (i : ℕ) : ℕ := Option.casesOn (l[i]?) 0 id
lemma getNat_def (l : List ℕ) (i : ℕ) : getNat l i = Option.casesOn (l[i]?) 0 id := by rfl
lemma getNat_eq_getElem {l : List ℕ} {i : ℕ} (hi : i < l.length) : getNat l i = l[i] := by
  simp [getNat, List.getElem?_eq_getElem hi]
/-- Safe lookup in a port table `ports : List (List (Option (ℕ × ℕ)))`. -/
def getPort (ports : List (List (Option (ℕ × ℕ)))) (u p : ℕ) : Option (ℕ × ℕ) :=
  Option.casesOn (ports[u]?) none fun row ↦ Option.casesOn (row[p]?) none id
lemma getPort_def (ports : List (List (Option (ℕ × ℕ)))) (u p : ℕ) : getPort ports u p =
    Option.casesOn (ports[u]?) none fun row ↦ Option.casesOn (row[p]?) none id := by rfl
lemma getPort_eq_getElem {ports : List (List (Option (ℕ × ℕ)))} {u p : ℕ}
    (hu : u < ports.length) (hp : p < ports[u].length) : getPort ports u p = ports[u][p] := by
  simp [getPort, List.getElem?_eq_getElem hu, List.getElem?_eq_getElem hp]
/-- All lists of length `n` with entries in `{0, ..., m - 1}`, in lexicographical order. -/
def allTuples (m : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (List.range m).flatMap fun a ↦ (allTuples m n).map (a :: ·)
lemma allTuples_zero (m : ℕ) : allTuples m 0 = [[]] := by rfl
lemma allTuples_succ (m n : ℕ) :
    allTuples m (n + 1) = (List.range m).flatMap fun a ↦ (allTuples m n).map (a :: ·) := by rfl
lemma mem_allTuples {m n : ℕ} {l : List ℕ} :
    l ∈ allTuples m n ↔ l.length = n ∧ ∀ x ∈ l, x < m := by
  induction n generalizing l with
  | zero =>
    simp only [allTuples, List.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h, by simp [h]⟩, (·.1)⟩
  | succ n ih =>
    simp only [allTuples, List.mem_flatMap, List.mem_range, List.mem_map, ih]
    refine ⟨fun ⟨a, ha, t, ⟨ht, htm⟩, h⟩ ↦ h ▸ ⟨by simp [ht],
        fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ ha) (htm x)⟩, fun ⟨hlen, hlt⟩ ↦ ?_⟩
    cases l with
    | nil => simp at hlen
    | cons a t => exact ⟨a, hlt a (List.mem_cons_self ..), t,
        ⟨by simpa using hlen, fun x hx ↦ hlt x (List.mem_cons_of_mem _ hx)⟩, rfl⟩
/-- Vertex-coloring validity check for a flat `s * Δ` color list against `validVerts`. -/
def vertsOk (Δ : ℕ) (validVerts : List (List ℕ)) (s : ℕ) (col : List ℕ) : Bool :=
  (List.range s).all fun i ↦
    validVerts.any fun v ↦ decide (v = (List.range Δ).map fun p ↦ getNat col (i * Δ + p))
lemma vertsOk_def (Δ : ℕ) (vL : List (List ℕ)) (s : ℕ) (col : List ℕ) :
    vertsOk Δ vL s col = (List.range s).all fun i ↦
      vL.any fun v ↦ decide (v = (List.range Δ).map fun p ↦ getNat col (i * Δ + p)) := by rfl
/-- Edge-coloring validity check for a subset `D` and flat coloring `col` against `validEdges`. -/
def edgesOk (Δ : ℕ) (validEdges : List (ℕ × ℕ)) (ports : List (List (Option (ℕ × ℕ))))
    (D col : List ℕ) : Bool :=
  (List.range D.length).all fun i ↦ (List.range Δ).all fun p ↦
    Option.casesOn (getPort ports (getNat D i) p) true fun vq ↦
      (List.range D.length).all fun j ↦
        if getNat D j == vq.1 then
          validEdges.any fun e ↦
            (e.1 == getNat col (i * Δ + p)) && (e.2 == getNat col (j * Δ + vq.2))
        else true
lemma edgesOk_def (Δ : ℕ) (eL : List (ℕ × ℕ)) (ports : List (List (Option (ℕ × ℕ))))
    (D col : List ℕ) :
    edgesOk Δ eL ports D col = (List.range D.length).all fun i ↦ (List.range Δ).all fun p ↦
      Option.casesOn (getPort ports (getNat D i) p) true fun vq ↦
        (List.range D.length).all fun j ↦
          if getNat D j == vq.1 then eL.any fun e ↦
            (e.1 == getNat col (i * Δ + p)) && (e.2 == getNat col (j * Δ + vq.2))
          else true := by rfl
/-- Agreement check between a flat coloring `col` on `D` and strict sub-piece entries in `table`. -/
def agreesTable (Δ : ℕ) (table : List (List ℕ × List ℕ)) (D col : List ℕ) : Bool :=
  table.all fun entry ↦
    if decide (entry.1.length < D.length) && entry.1.all (fun u ↦ D.any (· == u)) then
      (List.range entry.1.length).all fun j ↦ (List.range D.length).all fun i ↦
        if getNat D i == getNat entry.1 j then
          (List.range Δ).all fun p ↦ getNat col (i * Δ + p) == getNat entry.2 (j * Δ + p)
        else true
    else true
lemma agreesTable_def (Δ : ℕ) (table : List (List ℕ × List ℕ)) (D col : List ℕ) :
    agreesTable Δ table D col = table.all fun entry ↦
      if decide (entry.1.length < D.length) && entry.1.all (fun u ↦ D.any (· == u)) then
        (List.range entry.1.length).all fun j ↦ (List.range D.length).all fun i ↦
          if getNat D i == getNat entry.1 j then
            (List.range Δ).all fun p ↦ getNat col (i * Δ + p) == getNat entry.2 (j * Δ + p)
          else true
      else true := by rfl
/-- Lexicographically least valid extension of `table` to subset `D`. -/
def solveSubset (Δ m : ℕ) (validVerts : List (List ℕ)) (validEdges : List (ℕ × ℕ))
    (ports : List (List (Option (ℕ × ℕ)))) (table : List (List ℕ × List ℕ)) (D : List ℕ) :
    List ℕ :=
  Option.casesOn ((allTuples m (D.length * Δ)).find? fun col ↦
    vertsOk Δ validVerts D.length col && edgesOk Δ validEdges ports D col &&
    agreesTable Δ table D col) [] id
lemma solveSubset_def (Δ m : ℕ) (vL : List (List ℕ)) (eL : List (ℕ × ℕ))
    (ports : List (List (Option (ℕ × ℕ)))) (table : List (List ℕ × List ℕ)) (D : List ℕ) :
    solveSubset Δ m vL eL ports table D = Option.casesOn
      ((allTuples m (D.length * Δ)).find? fun col ↦
        vertsOk Δ vL D.length col && edgesOk Δ eL ports D col && agreesTable Δ table D col) [] id :=
  by rfl
/-- Bottom-up table assigning each sub-piece `D ∈ desc.2.2` and `List.range desc.1` its canonical
coloring, processed in increasing order of cardinality `s = 0, ..., desc.1`. -/
def buildPieceTable (Δ m : ℕ) (validVerts : List (List ℕ)) (validEdges : List (ℕ × ℕ))
    (desc : PieceDesc) : List (List ℕ × List ℕ) :=
  let allSubs : List (List ℕ) := desc.2.2 ++ [List.range desc.1]
  (List.range (desc.1 + 1)).foldl
    (fun table s ↦ (allSubs.filter fun D ↦ D.length == s).foldl
      (fun tbl D ↦ tbl ++ [(D, solveSubset Δ m validVerts validEdges desc.2.1 tbl D)]) table) []
lemma buildPieceTable_def (Δ m : ℕ) (vL : List (List ℕ)) (eL : List (ℕ × ℕ)) (desc : PieceDesc) :
    buildPieceTable Δ m vL eL desc =
      (List.range (desc.1 + 1)).foldl
        (fun table s ↦ ((desc.2.2 ++ [List.range desc.1]).filter fun D ↦ D.length == s).foldl
          (fun tbl D ↦ tbl ++ [(D, solveSubset Δ m vL eL desc.2.1 tbl D)]) table) [] := by rfl
/-- Canonical deterministic coloring of a toast piece `desc`, returned as a flat list of length
`desc.1 * Δ` with entry `i * Δ + p` giving the color of port `p` at vertex `i`. -/
def solvePiece (Δ m : ℕ) (validVerts : List (List ℕ)) (validEdges : List (ℕ × ℕ))
    (desc : PieceDesc) : List ℕ :=
  let tbl := buildPieceTable Δ m validVerts validEdges desc
  Option.casesOn (tbl.find? fun e ↦ decide (e.1 = List.range desc.1)) [] Prod.snd
lemma solvePiece_def (Δ m : ℕ) (vL : List (List ℕ)) (eL : List (ℕ × ℕ)) (desc : PieceDesc) :
    solvePiece Δ m vL eL desc =
      Option.casesOn ((buildPieceTable Δ m vL eL desc).find? fun e ↦
        decide (e.1 = List.range desc.1)) [] Prod.snd := by rfl
/-- The simple graph on `Fin desc.1` induced by the port table `desc.2.1`. -/
def pieceGraph (Δ : ℕ) (desc : PieceDesc) : SimpleGraph (Fin desc.1) where
  Adj u v := u ≠ v ∧ ∃ p q : Fin Δ,
    getPort desc.2.1 u.1 p.1 = some (v.1, q.1) ∧ getPort desc.2.1 v.1 q.1 = some (u.1, p.1)
  symm := ⟨fun _ _ ⟨hne, p, q, h1, h2⟩ ↦ ⟨hne.symm, q, p, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩
lemma pieceGraph_adj_iff {Δ : ℕ} {desc : PieceDesc} {u v : Fin desc.1} :
    (pieceGraph Δ desc).Adj u v ↔ u ≠ v ∧ ∃ p q : Fin Δ,
      getPort desc.2.1 u.1 p.1 = some (v.1, q.1) ∧ getPort desc.2.1 v.1 q.1 = some (u.1, p.1) := by
  rfl
/-- Index-list-to-`Finset` conversion for a subset of `Fin k`. -/
def idxFinset (k : ℕ) (D : List ℕ) : Finset (Fin k) := Finset.univ.filter fun u : Fin k ↦ u.1 ∈ D
@[simp] lemma mem_idxFinset {k : ℕ} {D : List ℕ} {u : Fin k} : u ∈ idxFinset k D ↔ u.1 ∈ D := by
  simp [idxFinset]
/-- Well-formedness conditions on a finite toast piece descriptor `desc = (k, ports, subs)` for
parameter `l`. -/
structure ValidToastPiece (Δ l : ℕ) (desc : PieceDesc) : Prop where
  pos_card : 0 < desc.1
  port_bounds : ∀ u < desc.1, ∀ p < Δ, ∀ v q,
    getPort desc.2.1 u p = some (v, q) → v < desc.1 ∧ q < Δ ∧ v ≠ u
  port_symm : ∀ u < desc.1, ∀ p < Δ, ∀ v q,
    getPort desc.2.1 u p = some (v, q) → getPort desc.2.1 v q = some (u, p)
  port_simple : ∀ u < desc.1, ∀ p₁ < Δ, ∀ p₂ < Δ, ∀ v q₁ q₂,
    getPort desc.2.1 u p₁ = some (v, q₁) → getPort desc.2.1 u p₂ = some (v, q₂) → p₁ = p₂
  connected : (pieceGraph Δ desc).Connected
  acyclic : (pieceGraph Δ desc).IsAcyclic
  subs_sorted : ∀ D ∈ desc.2.2, D.Pairwise (· < ·)
  subs_lt : ∀ D ∈ desc.2.2, ∀ u ∈ D, u < desc.1
  subs_nonempty : ∀ D ∈ desc.2.2, 0 < D.length
  subs_strict : ∀ D ∈ desc.2.2, D.length < desc.1
  subs_connected : ∀ D ∈ desc.2.2, (pieceGraph Δ desc).IsConnectedFinset (idxFinset desc.1 D)
  subs_sep : ∀ D₁ ∈ desc.2.2, ∀ D₂ ∈ desc.2.2,
    (∀ u ∈ D₁, u ∈ D₂) ∨ (∀ u ∈ D₂, u ∈ D₁) ∨
      ∀ (u v : Fin desc.1), u.1 ∈ D₁ → v.1 ∈ D₂ → 2 * l ≤ (pieceGraph Δ desc).dist u v
/-- Re-index a strict sub-piece `E` (whose elements lie in `D`) to indices in `Fin D.length`. -/
def reindexSub (D E : List ℕ) : List ℕ :=
  (List.range D.length).filter fun i ↦ E.any (· == getNat D i)
/-- Restrict a `PieceDesc` to a strictly sorted vertex-index subset `D`. -/
def restrictDesc (Δ : ℕ) (desc : PieceDesc) (D : List ℕ) : PieceDesc :=
  let ports' := (List.range D.length).map fun i ↦ (List.range Δ).map fun p ↦
    Option.casesOn (getPort desc.2.1 (getNat D i) p) none fun vq ↦
      Option.casesOn ((List.range D.length).find? fun j ↦ getNat D j == vq.1) none
        fun j ↦ some (j, vq.2)
  let subs' := (desc.2.2.filter fun E ↦
    decide (E.length < D.length) && E.all (fun u ↦ D.any (· == u))).map (reindexSub D)
  (D.length, ports', subs')
@[simp] lemma restrictDesc_fst (Δ : ℕ) (desc : PieceDesc) (D : List ℕ) :
    (restrictDesc Δ desc D).1 = D.length := by rfl
@[simp] lemma restrictDesc_ports_length (Δ : ℕ) (desc : PieceDesc) (D : List ℕ) :
    (restrictDesc Δ desc D).2.1.length = D.length := by simp [restrictDesc]
@[simp] lemma restrictDesc_ports_row_length (Δ : ℕ) (desc : PieceDesc) (D : List ℕ) {r : ℕ}
    (hr : r < (restrictDesc Δ desc D).2.1.length) : (restrictDesc Δ desc D).2.1[r].length = Δ := by
  simp [restrictDesc]
/-- Finite list of all valid `Δ`-tuples (encoded in `Fin (Fintype.card Λ)`) whose multiset belongs
to `V'`. -/
noncomputable def validVertsList {Δ : ℕ} {Λ : Type*} [Fintype Λ]
    (eΛ : Λ ≃ Fin (Fintype.card Λ)) (V' : Set (Multiset Λ)) : List (List ℕ) := by
  classical
  exact (allTuples (Fintype.card Λ) Δ).filter fun cs ↦
    decide (∃ hlt : ∀ p : Fin Δ, getNat cs p.1 < Fintype.card Λ,
      ((Finset.univ : Finset (Fin Δ)).val.map fun p ↦ eΛ.symm ⟨getNat cs p.1, hlt p⟩) ∈ V')
/-- Finite list of all valid ordered color pairs `(a, b)` in `Fin (Fintype.card Λ)`. -/
noncomputable def validEdgesList {Δ : ℕ} {Λ : Type*} [Fintype Λ]
    (eΛ : Λ ≃ Fin (Fintype.card Λ)) (P : LCL Δ Λ) : List (ℕ × ℕ) := by
  classical
  exact ((List.range (Fintype.card Λ)).flatMap fun a ↦
    (List.range (Fintype.card Λ)).map fun b ↦ (a, b)).filter fun ab ↦
      decide (∃ (ha : ab.1 < Fintype.card Λ) (hb : ab.2 < Fintype.card Λ),
        ({eΛ.symm ⟨ab.1, ha⟩, eΛ.symm ⟨ab.2, hb⟩} : Multiset Λ) ∈ P.E)
lemma mem_validVertsList {Δ : ℕ} {Λ : Type*} [Fintype Λ]
    (eΛ : Λ ≃ Fin (Fintype.card Λ)) (V' : Set (Multiset Λ)) {cs : List ℕ} :
    cs ∈ validVertsList (Δ := Δ) eΛ V' ↔ cs.length = Δ ∧
      ∃ hlt : ∀ p : Fin Δ, getNat cs p.1 < Fintype.card Λ,
        ((Finset.univ : Finset (Fin Δ)).val.map fun p ↦ eΛ.symm ⟨getNat cs p.1, hlt p⟩) ∈ V' := by
  classical
  simp only [validVertsList, List.mem_filter, mem_allTuples, decide_eq_true_eq]
  refine ⟨fun ⟨⟨hlen, _⟩, hlt, hmem⟩ ↦ ⟨hlen, hlt, hmem⟩, fun ⟨hlen, hlt, hmem⟩ ↦
    ⟨⟨hlen, fun x hx ↦ let ⟨i, hi, heq⟩ := List.getElem_of_mem hx
      by simpa [heq, getNat_eq_getElem hi] using hlt ⟨i, hlen ▸ hi⟩⟩, hlt, hmem⟩⟩
lemma mem_validEdgesList {Δ : ℕ} {Λ : Type*} [Fintype Λ]
    (eΛ : Λ ≃ Fin (Fintype.card Λ)) (P : LCL Δ Λ) {a b : ℕ} :
    (a, b) ∈ validEdgesList eΛ P ↔ ∃ (ha : a < Fintype.card Λ) (hb : b < Fintype.card Λ),
      ({eΛ.symm ⟨a, ha⟩, eΛ.symm ⟨b, hb⟩} : Multiset Λ) ∈ P.E := by
  classical
  simp only [validEdgesList, List.mem_filter, List.mem_flatMap, List.mem_range, List.mem_map,
    Prod.mk.injEq, decide_eq_true_eq]
  exact ⟨(·.2), fun ⟨ha, hb, hmem⟩ ↦ ⟨⟨a, ha, b, hb, rfl, rfl⟩, ha, hb, hmem⟩⟩

/-! ### Classical Extension Lemmas from `IsLFullSet` -/

private lemma exists_perm_two {Δ : ℕ} (hΔ : 2 ≤ Δ) {a b : Fin Δ} (hab : a ≠ b) :
    ∃ π : Fin Δ ≃ Fin Δ, π ⟨0, by omega⟩ = a ∧ π ⟨1, by omega⟩ = b := by
  let f0 : Fin Δ := ⟨0, by omega⟩; let f1 : Fin Δ := ⟨1, by omega⟩
  have h01 : f0 ≠ f1 := fun h ↦ by have := congrArg Fin.val h; simp [f0, f1] at this
  let σ₁ := Equiv.swap f0 a
  have hb' : σ₁.symm b ≠ f0 := fun h ↦ hab (by simpa [σ₁] using (congrArg σ₁ h).symm)
  exact ⟨(Equiv.swap f1 (σ₁.symm b)).trans σ₁,
    by change σ₁ _ = a; rw [Equiv.swap_apply_of_ne_of_ne h01 hb'.symm, Equiv.swap_apply_left],
    by change σ₁ _ = b; rw [Equiv.swap_apply_left, Equiv.apply_symm_apply]⟩
private lemma multiset_map_perm {α β : Type*} [Fintype α] (π : α ≃ α) (f : α → β) :
    (Finset.univ : Finset α).val.map (fun k ↦ f (π k)) = (Finset.univ : Finset α).val.map f := by
  have h : (Finset.univ : Finset α).val.map π = (Finset.univ : Finset α).val := by
    have hval := congrArg Finset.val (show (Finset.univ.map π.toEmbedding :
      Finset α) = Finset.univ by ext x; simp)
    rwa [Finset.map_val] at hval
  change (Finset.univ : Finset α).val.map (f ∘ π) = _; rw [← Multiset.map_map, h]
private lemma exists_multiset_repr {Δ : ℕ} {Λ : Type*} {M : Multiset Λ} (hcard : M.card = Δ) :
    ∃ f : Fin Δ → Λ, (Finset.univ : Finset (Fin Δ)).val.map f = M := by
  obtain ⟨L, rfl⟩ := Quotient.exists_rep M; have hlen : L.length = Δ := hcard
  refine ⟨fun p ↦ L[p.1]'(hlen.symm ▸ p.2), ?_⟩
  have hmap : ((List.finRange Δ).map (fun p : Fin Δ ↦ L[p.1]'(hlen.symm ▸ p.2))) = L :=
    List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp
  have hcoe : (Finset.univ : Finset (Fin Δ)).val = (List.finRange Δ : Multiset (Fin Δ)) :=
    Multiset.ext.mpr fun p ↦ by
      rw [Multiset.count_eq_of_nodup (Finset.univ : Finset (Fin Δ)).nodup,
        Multiset.count_eq_of_nodup (Multiset.coe_nodup.mpr (List.nodup_finRange Δ))]; simp
  rw [hcoe, Multiset.map_coe, hmap]; rfl
private lemma exists_path_extension {Δ : ℕ} (hΔ : 2 ≤ Δ) {Λ : Type*} {P : LCL Δ Λ}
    {l : ℕ} {V' : Set (Multiset Λ)} (hV' : IsLFullSet hΔ P l V') {s : ℕ} (hs : l ≤ s)
    (col₀ col_s : Fin Δ → Λ) (hcol₀ : (Finset.univ : Finset (Fin Δ)).val.map col₀ ∈ V')
    (hcol_s : (Finset.univ : Finset (Fin Δ)).val.map col_s ∈ V')
    (outPort inPort : Fin s → Fin Δ)
    (hdisj : ∀ (i : ℕ) (h1 : 0 < i) (h2 : i < s), inPort ⟨i - 1, by omega⟩ ≠ outPort ⟨i, h2⟩) :
    ∃ f : Fin (s + 1) → Fin Δ → Λ, f 0 = col₀ ∧ f (Fin.last s) = col_s ∧
      (∀ i : Fin (s + 1), (Finset.univ : Finset (Fin Δ)).val.map (f i) ∈ V') ∧
      (∀ j : Fin s, ({f j.castSucc (outPort j), f j.succ (inPort j)} : Multiset Λ) ∈ P.E) := by
  classical
  obtain ⟨hl, _, hfull⟩ := (isLFullSet_iff hΔ P l V').mp hV'; have hs1 : 1 ≤ s := hl.trans hs
  have hperm : ∀ i : Fin (s + 1), ∃ π : Fin Δ ≃ Fin Δ,
      (∀ h0 : 0 < i.1, π ⟨0, by omega⟩ = inPort ⟨i.1 - 1, by omega⟩) ∧
      (∀ h1 : i.1 < s, π ⟨1, by omega⟩ = outPort ⟨i.1, h1⟩) := fun i ↦ by
    by_cases h0 : 0 < i.1
    · by_cases h1 : i.1 < s
      · obtain ⟨π, hπ0, hπ1⟩ := exists_perm_two hΔ (hdisj i.1 h0 h1)
        exact ⟨π, fun _ ↦ hπ0, fun _ ↦ hπ1⟩
      · exact ⟨Equiv.swap ⟨0, by omega⟩ (inPort ⟨i.1 - 1, by omega⟩),
          fun _ ↦ Equiv.swap_apply_left _ _, fun h ↦ False.elim (h1 h)⟩
    · exact ⟨Equiv.swap ⟨1, by omega⟩ (outPort ⟨i.1, by omega⟩),
        fun h ↦ False.elim (h0 h), fun _ ↦ Equiv.swap_apply_left _ _⟩
  choose π hπ0 hπ1 using hperm
  let c₀ : (regPath hΔ s).HalfEdge → Λ := fun he ↦
    let k := Classical.choose ((regPath_inc hΔ s he.1.1 he.1.2).mp he.2)
    if he.1.1 = 0 then col₀ (π 0 k)
    else if he.1.1 = Fin.last s then col_s (π (Fin.last s) k) else col₀ ⟨0, by omega⟩
  have hc₀_port : ∀ (i : Fin (s + 1)) (k : Fin Δ),
      c₀ ⟨(i, regPathPortEdge i k), regPath_inc_port hΔ s i k⟩ = if i = 0 then col₀ (π 0 k)
        else if i = Fin.last s then col_s (π (Fin.last s) k) else col₀ ⟨0, by omega⟩ := fun i k ↦ by
    dsimp only [c₀]
    rw [regPathPortEdge_injective i
      (Classical.choose_spec ((regPath_inc hΔ s i (regPathPortEdge i k)).mp
        (regPath_inc_port hΔ s i k)))]
  have hlast_ne : (Fin.last s : Fin (s + 1)) ≠ 0 := fun h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  obtain ⟨c, hcext, hccol, hcV'⟩ := hfull s hs c₀
    (by rw [vertexColors_regPath]; simpa [hc₀_port, multiset_map_perm] using hcol₀)
    (by rw [vertexColors_regPath]; simpa [hc₀_port, hlast_ne, multiset_map_perm] using hcol_s)
  refine ⟨fun i p ↦ c ⟨(i, regPathPortEdge i ((π i).symm p)), regPath_inc_port hΔ s i _⟩,
    funext fun p ↦ by dsimp only; rw [hcext _ (Or.inl rfl), hc₀_port]; simp,
    funext fun p ↦ by dsimp only; rw [hcext _ (Or.inr rfl), hc₀_port]; simp [hlast_ne],
    fun i ↦ ?_, fun j ↦ ?_⟩
  · have hinv : (Finset.univ : Finset (Fin Δ)).val.map
        (fun p ↦ c ⟨(i, regPathPortEdge i ((π i).symm p)), regPath_inc_port hΔ s i _⟩) =
        LCL.vertexColors (regPath hΔ s) c i := by
      rw [vertexColors_regPath]
      exact multiset_map_perm (π i).symm fun k ↦
        c ⟨(i, regPathPortEdge i k), regPath_inc_port hΔ s i k⟩
    exact hinv ▸ hcV' i
  · have h1 : (π j.castSucc).symm (outPort j) = ⟨1, by omega⟩ :=
      (π j.castSucc).injective (by rw [Equiv.apply_symm_apply, hπ1 j.castSucc j.2]; rfl)
    have h2 : (π j.succ).symm (inPort j) = ⟨0, by omega⟩ := (π j.succ).injective (by
      rw [Equiv.apply_symm_apply, hπ0 j.succ (by simp)]; exact congrArg inPort (Fin.ext (by simp)))
    have he1 : regPathPortEdge j.castSucc ((π j.castSucc).symm (outPort j)) = Sum.inl j := by
      rw [h1, regPathPortEdge_def]; simp
    have he2 : regPathPortEdge j.succ ((π j.succ).symm (inPort j)) = Sum.inl j := by
      rw [h2, regPathPortEdge_def]; simp
    dsimp only
    rw [congrArg c (Subtype.ext (Prod.ext rfl he1) :
          (⟨(j.castSucc, regPathPortEdge j.castSucc _), regPath_inc_port hΔ s _ _⟩ :
            (regPath hΔ s).HalfEdge) =
          ⟨(j.castSucc, Sum.inl j), (regPath_inc_inl hΔ s _ _).mpr (Or.inl rfl)⟩),
        congrArg c (Subtype.ext (Prod.ext rfl he2) :
          (⟨(j.succ, regPathPortEdge j.succ _), regPath_inc_port hΔ s _ _⟩ :
            (regPath hΔ s).HalfEdge) =
          ⟨(j.succ, Sum.inl j), (regPath_inc_inl hΔ s _ _).mpr (Or.inr rfl)⟩)]
    exact ((LCL.isColoring_iff P (regPath hΔ s) c).mp hccol).2 (Sum.inl j) j.castSucc j.succ
      ((regPath_inc_inl hΔ s _ _).mpr (Or.inl rfl)) ((regPath_inc_inl hΔ s _ _).mpr (Or.inr rfl))
      (Fin.ne_of_lt (Fin.castSucc_lt_succ (i := j)))

private lemma exists_one_edge_extension {Δ : ℕ} (hΔ : 2 ≤ Δ) {Λ : Type*} {P : LCL Δ Λ}
    {l : ℕ} {V' : Set (Multiset Λ)} (hV' : IsLFullSet hΔ P l V') (col₀ : Fin Δ → Λ)
    (hcol₀ : (Finset.univ : Finset (Fin Δ)).val.map col₀ ∈ V') (outP inP : Fin Δ) :
    ∃ col₁ : Fin Δ → Λ, (Finset.univ : Finset (Fin Δ)).val.map col₁ ∈ V' ∧
      ({col₀ outP, col₁ inP} : Multiset Λ) ∈ P.E := by
  have hl : 1 ≤ l := ((isLFullSet_iff hΔ P l V').mp hV').1
  let other : Fin Δ → Fin Δ := fun p ↦ if p = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  obtain ⟨f, hf0, _, hfV', hfE⟩ := exists_path_extension hΔ hV' le_rfl col₀ col₀ hcol₀ hcol₀
    (fun j ↦ if j.1 = 0 then outP else other inP) (fun _ ↦ inP) fun i h1 _ ↦ by
      dsimp only; rw [ite_eq_right_iff.mpr (by omega)]; intro h; dsimp only [other] at h
      split_ifs at h with hp
      · rw [hp] at h; exact absurd (congrArg Fin.val h) (by simp)
      · exact hp h
  refine ⟨f ⟨1, by omega⟩, hfV' ⟨1, by omega⟩, ?_⟩
  have he := hfE ⟨0, by omega⟩
  rw [show (⟨0, by omega⟩ : Fin l).castSucc = 0 from Fin.ext rfl,
    show (⟨0, by omega⟩ : Fin l).succ = ⟨1, by omega⟩ from Fin.ext rfl, hf0] at he
  simpa using he

/-! ### Tree Helpers and Classical Existence of Toast Extensions (Prim's Algorithm) -/

private lemma dist_triangle_of_connected {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (u v w : V) : G.dist u w ≤ G.dist u v + G.dist v w := by
  obtain ⟨p1, hp1⟩ := (hconn u v).exists_walk_length_eq_dist
  obtain ⟨p2, hp2⟩ := (hconn v w).exists_walk_length_eq_dist
  exact (G.dist_le (p1.append p2)).trans (by simp [hp1, hp2])
private lemma path_length_eq_dist_of_isAcyclic {V : Type*} {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) {u v : V} (p : G.Path u v) : p.1.length = G.dist u v := by
  classical
  obtain ⟨q, hq⟩ := (show G.Reachable u v from ⟨p.1⟩).exists_walk_length_eq_dist
  have hqp : q.toPath = p := (hacyc.subsingleton_path u v).elim q.toPath p
  exact le_antisymm (by rw [← hqp, ← hq]; exact SimpleGraph.Walk.length_bypass_le_length q)
    (G.dist_le p.1)
private lemma dist_add_dist_eq_of_mem_path {V : Type*} {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) {u v x : V} (p : G.Path u v) (hx : x ∈ p.1.support) :
    G.dist u x + G.dist x v = G.dist u v := by
  classical
  rw [← path_length_eq_dist_of_isAcyclic hacyc ⟨_, p.2.takeUntil hx⟩,
    ← path_length_eq_dist_of_isAcyclic hacyc ⟨_, p.2.dropUntil hx⟩,
    ← path_length_eq_dist_of_isAcyclic hacyc p, ← SimpleGraph.Walk.length_append,
    SimpleGraph.Walk.take_spec p.1 hx]
private lemma dist_getVert_eq_of_isAcyclic {V : Type*} {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) {u w : V} (p : G.Path u w) {i : ℕ} (hi : i ≤ p.1.length) :
    G.dist u (p.1.getVert i) = i := by
  have hpref : ∀ {a b : V} (q : G.Walk a b), q.IsPath → ∀ j ≤ q.length,
      ∃ r : G.Path a (q.getVert j), r.1.length = j ∧ ∀ z ∈ r.1.support, z ∈ q.support := by
    intro a b q; induction q with
    | nil => intro _ j hj; obtain rfl : j = 0 := by simpa using hj
             exact ⟨⟨.nil, .nil⟩, rfl, fun _ h ↦ h⟩
    | @cons a b c hab q ih =>
      intro hq j hj; cases j with
      | zero => exact ⟨⟨.nil, .nil⟩, rfl, fun z hz ↦ by
          rw [List.mem_singleton.mp hz]; exact SimpleGraph.Walk.start_mem_support _⟩
      | succ j =>
        obtain ⟨r, hrlen, hrsub⟩ :=
          ih hq.of_cons j (by simp only [SimpleGraph.Walk.length_cons] at hj; omega)
        refine ⟨⟨.cons hab r.1, .cons r.2 fun h ↦
          ((SimpleGraph.Walk.cons_isPath_iff hab q).mp hq).2 (hrsub a h)⟩, by simp [hrlen],
          fun z hz ↦ ?_⟩
        exact (List.mem_cons.mp hz).elim (fun h ↦ h ▸ List.mem_cons_self ..)
          fun h ↦ List.mem_cons_of_mem _ (hrsub z h)
  obtain ⟨r, hrlen, _⟩ := hpref p.1 p.2 i hi
  rw [← path_length_eq_dist_of_isAcyclic hacyc r, hrlen]
private lemma lift_path_of_induce {V : Type*} {G : SimpleGraph V} {K : Finset V}
    {u v : K} (p : (G.induce (K : Set V)).Path u v) :
    ∃ q : G.Path u.1 v.1, ∀ z ∈ q.1.support, z ∈ K := by
  let emb : (G.induce (K : Set V)) ↪g G := SimpleGraph.Embedding.induce (K : Set V)
  refine ⟨⟨p.1.map emb.toHom, SimpleGraph.Walk.IsPath.map emb.injective p.2⟩, fun z hz ↦ ?_⟩
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp (by rwa [← SimpleGraph.Walk.support_map]); exact w.2
private lemma unique_neighbor_in_connected {V : Type*} {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) {K : Finset V} (hK : G.IsConnectedFinset K)
    {v u₁ u₂ : V} (hv : v ∉ K) (hu₁ : u₁ ∈ K) (hu₂ : u₂ ∈ K)
    (h1 : G.Adj v u₁) (h2 : G.Adj v u₂) : u₁ = u₂ := by
  classical
  obtain ⟨pK⟩ := hK.preconnected ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
  obtain ⟨q, hqK⟩ := lift_path_of_induce pK.toPath
  have hlen := congrArg (fun x : G.Path v u₂ ↦ x.1.length)
    ((hacyc.subsingleton_path v u₂).elim ⟨.cons h1 q.1, .cons q.2 fun h ↦ hv (hqK v h)⟩
      ⟨.cons h2 .nil, .cons .nil (by simp [h2.ne])⟩)
  cases hq : q.1 with
  | nil => rfl
  | cons _ _ => simp [hq] at hlen
private lemma connected_insert_of_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {K : Finset V} (hK : G.IsConnectedFinset K) {u v : V} (hu : u ∈ K) (huv : G.Adj u v) :
    G.IsConnectedFinset (insert v K) := by
  rw [SimpleGraph.isConnectedFinset_def] at hK ⊢
  have hsing := G.isConnectedFinset_singleton v
  rw [SimpleGraph.isConnectedFinset_def, Finset.coe_singleton] at hsing
  rw [show ((insert v K : Finset V) : Set V) = (K : Set V) ∪ ({v} : Set V) by ext; simp]
  exact G.connected_induce_union_of_edist_le_one hK hsing hu (Set.mem_singleton v)
    (SimpleGraph.Walk.cons huv .nil).edist_le
private lemma connected_union_path_of_connected {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {K D : Finset V} (hK : G.IsConnectedFinset K) (hD : G.IsConnectedFinset D)
    {u w : V} (hu : u ∈ K) (hw : w ∈ D) (p : G.Walk u w) :
    G.IsConnectedFinset (K ∪ p.support.toFinset ∪ D) := by
  have hstep : ∀ {a b : V} (q : G.Walk a b) (S : Finset V),
      G.IsConnectedFinset S → a ∈ S → G.IsConnectedFinset (S ∪ q.support.toFinset) := by
    intro a b q; induction q with
    | @nil a => intro S hS ha; rwa [Finset.union_eq_left.mpr (by simpa)]
    | @cons a c b hac q ih =>
      intro S hS ha
      have hres := ih (insert c S) (connected_insert_of_adj hS ha hac) (Finset.mem_insert_self c S)
      rwa [show S ∪ (SimpleGraph.Walk.cons hac q).support.toFinset =
          insert c S ∪ q.support.toFinset by
        ext x; simp only [SimpleGraph.Walk.support_cons, List.toFinset_cons, Finset.mem_union,
          Finset.mem_insert, List.mem_toFinset]
        exact ⟨fun h ↦ h.elim (fun h ↦ .inl (.inr h))
            (fun h ↦ h.elim (fun h ↦ .inl (.inr (h ▸ ha))) .inr),
          fun h ↦ h.elim (fun h ↦ h.elim (fun h ↦ .inr (.inr (h ▸ q.start_mem_support))) .inl)
            (fun h ↦ .inr (.inr h))⟩]
  have hKP := hstep p K hK hu; rw [SimpleGraph.isConnectedFinset_def] at hKP hD ⊢
  rw [show ((K ∪ p.support.toFinset ∪ D : Finset V) : Set V) =
    ((K ∪ p.support.toFinset : Finset V) : Set V) ∪ (D : Set V) by ext; simp [or_assoc]]
  exact G.connected_induce_union_of_edist_le_one hKP hD
    (Finset.mem_union_right _ (List.mem_toFinset.mpr p.end_mem_support)) hw (by simp)
private def IsPartialValid {Δ l : ℕ} {Λ : Type*} (P : LCL Δ Λ) (V' : Set (Multiset Λ))
    {desc : PieceDesc} (_ : ValidToastPiece Δ l desc)
    (K : Finset (Fin desc.1)) (f : Fin desc.1 → Fin Δ → Λ) : Prop :=
  (∀ u ∈ K, (Finset.univ : Finset (Fin Δ)).val.map (f u) ∈ V') ∧
  (∀ u ∈ K, ∀ v ∈ K, ∀ p q : Fin Δ,
    getPort desc.2.1 u.1 p.1 = some (v.1, q.1) → ({f u p, f v q} : Multiset Λ) ∈ P.E)
private lemma exists_outward_fill {Δ l : ℕ} (hΔ : 2 ≤ Δ) {Λ : Type*} {P : LCL Δ Λ}
    {V' : Set (Multiset Λ)} (hV' : IsLFullSet hΔ P l V') {desc : PieceDesc}
    (hdesc : ValidToastPiece Δ l desc) (K : Finset (Fin desc.1))
    (hK : (pieceGraph Δ desc).IsConnectedFinset K) (f₀ : Fin desc.1 → Fin Δ → Λ)
    (hf₀ : IsPartialValid P V' hdesc K f₀) :
    ∃ f : Fin desc.1 → Fin Δ → Λ,
      (∀ u ∈ K, f u = f₀ u) ∧ IsPartialValid P V' hdesc Finset.univ f := by
  classical
  suffices ∀ n (K : Finset (Fin desc.1)), (Finset.univ \ K).card = n →
      (pieceGraph Δ desc).IsConnectedFinset K → ∀ f₀, IsPartialValid P V' hdesc K f₀ →
      ∃ f, (∀ u ∈ K, f u = f₀ u) ∧ IsPartialValid P V' hdesc Finset.univ f from
    this (Finset.univ \ K).card K rfl hK f₀ hf₀
  intro n; induction n with
  | zero =>
    intro K hcard _ f₀ hf₀
    exact ⟨f₀, fun _ _ ↦ rfl, (Finset.Subset.antisymm (Finset.subset_univ K)
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard))) ▸ hf₀⟩
  | succ n ih =>
    intro K hcard hK f₀ hf₀
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ K).card)
    obtain ⟨u₀, hu₀K⟩ := hK.nonempty; obtain ⟨p⟩ := hdesc.connected u₀ w₀
    have hex_edge : ∃ u ∈ K, ∃ v ∉ K, (pieceGraph Δ desc).Adj u v := by
      suffices ∀ {a b} (q : (pieceGraph Δ desc).Walk a b),
          a ∈ K → b ∉ K → ∃ u ∈ K, ∃ v ∉ K, (pieceGraph Δ desc).Adj u v from
        this p hu₀K (Finset.mem_sdiff.mp hw₀).2
      intro a b q; induction q with
      | nil => intro ha hb; exact False.elim (hb ha)
      | @cons a b c hab _ ihp =>
        intro ha hc; by_cases hbK : b ∈ K; · exact ihp hbK hc
        exact ⟨a, ha, b, hbK, hab⟩
    obtain ⟨u, huK, v, hvK, huv⟩ := hex_edge; have ⟨_, outP, inP, hout, hin⟩ := huv
    obtain ⟨col_v, hcol_v_V', hcol_v_E⟩ :=
      exists_one_edge_extension hΔ hV' (f₀ u) (hf₀.1 u huK) outP inP
    let f₁ : Fin desc.1 → Fin Δ → Λ := fun x ↦ if x = v then col_v else f₀ x
    have hf₁_eq : ∀ x ∈ K, f₁ x = f₀ x := fun x hx ↦ by
      have hxv : x ≠ v := fun h ↦ hvK (h ▸ hx); simp [f₁, hxv]
    have hf₁_valid : IsPartialValid P V' hdesc (insert v K) f₁ := by
      refine ⟨fun x hx ↦ (Finset.mem_insert.mp hx).elim
          (fun h ↦ by rw [h]; simpa [f₁] using hcol_v_V')
          (fun h ↦ by rw [hf₁_eq x h]; exact hf₀.1 x h), fun x hx y hy p q hpq ↦ ?_⟩
      have hsym := hdesc.port_symm x.1 x.2 p.1 p.2 y.1 q.1 hpq
      have hne_xy : x ≠ y := fun h ↦
        (hdesc.port_bounds x.1 x.2 p.1 p.2 y.1 q.1 hpq).2.2 (congrArg Fin.val h).symm
      have hadj_xy : (pieceGraph Δ desc).Adj x y := ⟨hne_xy, p, q, hpq, hsym⟩
      rcases Finset.mem_insert.mp hx with rfl | hxK <;>
        rcases Finset.mem_insert.mp hy with rfl | hyK
      · exact False.elim (hne_xy rfl)
      · obtain rfl := unique_neighbor_in_connected hdesc.acyclic hK hvK hyK huK hadj_xy huv.symm
        obtain rfl : p = inP := Fin.ext (hdesc.port_simple _ x.2 _ p.2 _ inP.2 _ _ _ hpq hin)
        obtain rfl : q = outP := Fin.ext (hdesc.port_simple _ y.2 _ q.2 _ outP.2 _ _ _ hsym hout)
        rw [hf₁_eq y hyK, show f₁ x p = col_v p by simp [f₁], Multiset.pair_comm]; exact hcol_v_E
      · obtain rfl :=
          unique_neighbor_in_connected hdesc.acyclic hK hvK hxK huK hadj_xy.symm huv.symm
        obtain rfl : p = outP := Fin.ext (hdesc.port_simple _ x.2 _ p.2 _ outP.2 _ _ _ hpq hout)
        obtain rfl : q = inP := Fin.ext (hdesc.port_simple _ y.2 _ q.2 _ inP.2 _ _ _ hsym hin)
        rw [hf₁_eq x hxK, show f₁ y q = col_v q by simp [f₁]]; exact hcol_v_E
      · rw [hf₁_eq x hxK, hf₁_eq y hyK]; exact hf₀.2 x hxK y hyK p q hpq
    obtain ⟨f, hf_eq, hf_val⟩ := ih (insert v K) (by
        rw [show Finset.univ \ insert v K = (Finset.univ \ K).erase v by ext; simp [eq_comm],
          Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvK⟩), hcard]; simp)
      (connected_insert_of_adj hK huK huv) f₁ hf₁_valid
    exact ⟨f, fun x hxK ↦ (hf_eq x (Finset.mem_insert_of_mem hxK)).trans (hf₁_eq x hxK), hf_val⟩

private lemma walk_getVert_ports {Δ : ℕ} {desc : PieceDesc} {u w : Fin desc.1}
    (p : (pieceGraph Δ desc).Walk u w) :
    ∀ j : Fin p.length, ∃ outP inP : Fin Δ,
      getPort desc.2.1 (p.getVert j.1).1 outP.1 = some ((p.getVert (j.1 + 1)).1, inP.1) ∧
      getPort desc.2.1 (p.getVert (j.1 + 1)).1 inP.1 = some ((p.getVert j.1).1, outP.1) :=
  fun j ↦ (p.adj_getVert_succ j.2).2

/-- Prim's algorithm + outward tree fill: given a `ValidToastPiece Δ l desc` and valid
precolorings on all `⊆`-maximal strict sub-pieces `D₁, ..., D_r`, there exists a valid `V'`-coloring
of all of `Fin desc.1` extending all of them. -/
private lemma exists_valid_coloring_extending_maximal {Δ l : ℕ} (hΔ : 2 ≤ Δ) {Λ : Type*}
    {P : LCL Δ Λ} {V' : Set (Multiset Λ)} (hV'ne : V'.Nonempty) (hV' : IsLFullSet hΔ P l V')
    {desc : PieceDesc} (hdesc : ValidToastPiece Δ l desc)
    {r : ℕ} (D : Fin r → Finset (Fin desc.1))
    (hD_conn : ∀ a, (pieceGraph Δ desc).IsConnectedFinset (D a))
    (hD_sep : ∀ a b, a ≠ b → ∀ x ∈ D a, ∀ y ∈ D b, 2 * l ≤ (pieceGraph Δ desc).dist x y)
    (f₀ : Fin desc.1 → Fin Δ → Λ)
    (hf₀ : ∀ a, IsPartialValid P V' hdesc (D a) f₀) :
    ∃ f : Fin desc.1 → Fin Δ → Λ,
      (∀ a, ∀ x ∈ D a, f x = f₀ x) ∧ IsPartialValid P V' hdesc Finset.univ f := by
  classical
  obtain ⟨hl, hV'sub, _⟩ := (isLFullSet_iff hΔ P l V').mp hV'
  set G := pieceGraph Δ desc
  have hconnG : G.Connected := hdesc.connected; have hacycG : G.IsAcyclic := hdesc.acyclic
  by_cases hr : r = 0
  · subst hr; obtain ⟨m₀, hm₀V'⟩ := hV'ne
    obtain ⟨col₀, hcol₀⟩ := exists_multiset_repr (P.V_card m₀ (hV'sub hm₀V'))
    let u₀ : Fin desc.1 := ⟨0, hdesc.pos_card⟩
    obtain ⟨f, _, hfval⟩ := exists_outward_fill hΔ hV' hdesc {u₀}
      (G.isConnectedFinset_singleton u₀) (fun _ ↦ col₀)
      ⟨fun _ _ ↦ hcol₀ ▸ hm₀V', fun u hu v hv p q hpq ↦ by
        rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv] at hpq
        exact False.elim ((hdesc.port_bounds u₀.1 u₀.2 p.1 p.2 u₀.1 q.1 hpq).2.2 rfl)⟩
    exact ⟨f, fun a ↦ Fin.elim0 a, hfval⟩
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr
    have hD_disj : ∀ a b, a ≠ b → Disjoint (D a) (D b) := fun a b hab ↦
      Finset.disjoint_left.mpr fun x hxa hxb ↦ by
        have := hD_sep a b hab x hxa x hxb; simp at this; omega
    let Inv (I : Finset (Fin r)) (K : Finset (Fin desc.1)) (f : Fin desc.1 → Fin Δ → Λ) : Prop :=
      G.IsConnectedFinset K ∧ (∀ a ∈ I, D a ⊆ K) ∧ (∀ a, a ∉ I → Disjoint K (D a)) ∧
      (∀ a ∈ I, ∀ x ∈ D a, f x = f₀ x) ∧ IsPartialValid P V' hdesc K f ∧
      (∀ x ∈ K, (∃ a ∈ I, x ∈ D a) ∨
        (∃ a ∈ I, ∃ u' w' : Fin desc.1, w' ∈ D a ∧
          (∀ b, b ∉ I → ∀ y ∈ D b, G.dist u' w' ≤ G.dist u' y) ∧
          G.dist u' x + G.dist x w' = G.dist u' w'))
    have hprim : ∀ m I K f, (Finset.univ \ I).card = m → Inv I K f →
        ∃ K' f', Inv Finset.univ K' f' := by
      intro m; induction m with
      | zero =>
        intro I K f hm hInv
        exact ⟨K, f, (Finset.Subset.antisymm (Finset.subset_univ I)
          (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hm))) ▸ hInv⟩
      | succ m ih =>
        intro I K f hm ⟨hKconn, hDK, hKdisj, hfext, hfval, hdistInv⟩
        let S := (Finset.univ \ I).biUnion fun b ↦
          K.biUnion fun u ↦ (D b).image fun w ↦ (b, u, w)
        have hmem_iff : ∀ b u' w', (b, u', w') ∈ S ↔ b ∉ I ∧ u' ∈ K ∧ w' ∈ D b := fun b u' w' ↦ by
          simp only [S, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_image, Prod.mk.injEq]
          exact ⟨fun ⟨_, hb', _, hu'', _, hw'', h1, h2, h3⟩ ↦ by
              subst h1 h2 h3; exact ⟨hb', hu'', hw''⟩,
            fun ⟨hb, hu', hw'⟩ ↦ ⟨b, hb, u', hu', w', hw', rfl, rfl, rfl⟩⟩
        have hSne : S.Nonempty := by
          obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ I).card)
          obtain ⟨u₀, hu₀⟩ := hKconn.nonempty; obtain ⟨w₀, hw₀⟩ := (hD_conn b₀).nonempty
          exact ⟨(b₀, u₀, w₀), (hmem_iff b₀ u₀ w₀).mpr ⟨(Finset.mem_sdiff.mp hb₀).2, hu₀, hw₀⟩⟩
        obtain ⟨⟨j, u, w⟩, hjuw_mem, hjuw_min⟩ :=
          S.exists_min_image (fun t ↦ G.dist t.2.1 t.2.2) hSne
        obtain ⟨hjI, huK, hwD⟩ := (hmem_iff j u w).mp hjuw_mem
        have hmin : ∀ b, b ∉ I → ∀ u' ∈ K, ∀ w' ∈ D b, G.dist u w ≤ G.dist u' w' :=
          fun b hb u' hu' w' hw' ↦ hjuw_min (b, u', w') ((hmem_iff b u' w').mpr ⟨hb, hu', hw'⟩)
        obtain ⟨p0⟩ := hconnG u w; let p : G.Path u w := p0.toPath; let s : ℕ := p.1.length
        have hs_eq : s = G.dist u w := path_length_eq_dist_of_isAcyclic hacycG p
        have hl_le_s : l ≤ s := by
          rw [hs_eq]
          rcases hdistInv u huK with ⟨a, haI, hua⟩ | ⟨a, haI, u', w', hw'a, hmin', hsplit⟩
          · have := hD_sep a j (fun h ↦ hjI (h ▸ haI)) u hua w hwD; omega
          · have h1 := hmin' j hjI w hwD; have h2 := dist_triangle_of_connected hconnG u' u w
            have h3 := hD_sep a j (fun h ↦ hjI (h ▸ haI)) w' hw'a w hwD
            have h4 := dist_triangle_of_connected hconnG w' u w
            rw [G.dist_comm (u := w') (v := u)] at h4; omega
        have hdist_pos : ∀ {x y : Fin desc.1}, x ≠ y → 0 < G.dist x y := fun hne ↦
          Nat.pos_of_ne_zero fun h0 ↦ hne (((hconnG _ _).dist_eq_zero_iff).mp h0)
        have hp_no_K : ∀ z ∈ p.1.support, z ≠ u → z ∉ K := fun z hz hzu hzK ↦ by
          have := dist_add_dist_eq_of_mem_path hacycG p hz; have := hdist_pos hzu.symm
          exact not_le_of_gt (by omega) (hmin j hjI z hzK w hwD)
        have hp_no_Dj : ∀ z ∈ p.1.support, z ≠ w → z ∉ D j := fun z hz hzw hzD ↦ by
          have := dist_add_dist_eq_of_mem_path hacycG p hz; have := hdist_pos hzw
          exact not_le_of_gt (by omega) (hmin j hjI u huK z hzD)
        have hp_no_other : ∀ b, b ∉ I → b ≠ j → ∀ z ∈ p.1.support, z ∉ D b :=
          fun b hbI hbj z hz hzDb ↦ by
            by_cases hzw : z = w
            · exact Finset.disjoint_left.mp (hD_disj j b hbj.symm) (hzw ▸ hwD) hzDb
            · have := dist_add_dist_eq_of_mem_path hacycG p hz; have := hdist_pos hzw
              exact not_le_of_gt (by omega) (hmin b hbI u huK z hzDb)
        choose outPort inPort houtPort hinPort using walk_getVert_ports p.1
        have hget_inj : ∀ a b : Fin (s + 1), p.1.getVert a.1 = p.1.getVert b.1 → a = b :=
          fun a b hab ↦ by
            have ha : a.1 < p.1.support.length := by rw [Walk.length_support]; exact a.2
            have hb : b.1 < p.1.support.length := by rw [Walk.length_support]; exact b.2
            rw [Walk.getVert_eq_support_getElem p.1 (Nat.le_of_lt_succ a.2),
              Walk.getVert_eq_support_getElem p.1 (Nat.le_of_lt_succ b.2)] at hab
            exact Fin.ext (congrArg (Fin.val : Fin p.1.support.length → ℕ)
              (List.nodup_iff_injective_getElem.mp p.2.support_nodup (a₁ := ⟨a.1, ha⟩)
                (a₂ := ⟨b.1, hb⟩) hab))
        have hdisj_ports : ∀ (i : ℕ) (h1 : 0 < i) (h2 : i < s),
            inPort ⟨i - 1, by omega⟩ ≠ outPort ⟨i, h2⟩ := fun i h1 h2 heq ↦ by
          have hstep1 := hinPort ⟨i - 1, by omega⟩; have hstep2 := houtPort ⟨i, h2⟩
          rw [show i - 1 + 1 = i by omega, heq] at hstep1; rw [hstep1] at hstep2
          have := congrArg Fin.val (hget_inj ⟨i - 1, by omega⟩ ⟨i + 1, by omega⟩
            (Fin.ext (Prod.mk.inj (Option.some.inj hstep2)).1)); dsimp only at this; omega
        obtain ⟨fpath, hfpath0, hfpaths, hfpathV', hfpathE⟩ :=
          exists_path_extension hΔ hV' hl_le_s (f u) (f₀ w) (hfval.1 u huK) ((hf₀ j).1 w hwD)
            outPort inPort hdisj_ports
        let K' := K ∪ p.1.support.toFinset ∪ D j; let I' := insert j I
        let f' : Fin desc.1 → Fin Δ → Λ := fun x ↦
          if x ∈ K then f x else if x ∈ D j then f₀ x
          else if hxp : ∃ idx : Fin (s + 1), p.1.getVert idx.1 = x then
            fpath (Classical.choose hxp) else f x
        have hf'_K : ∀ x ∈ K, f' x = f x := fun x hx ↦ by simp [f', hx]
        have hf'_D : ∀ x ∈ D j, f' x = f₀ x := fun x hx ↦ by
          simp [f', Finset.disjoint_right.mp (hKdisj j hjI) hx, hx]
        have hf'_path : ∀ idx : Fin (s + 1), f' (p.1.getVert idx.1) = fpath idx := fun idx ↦ by
          by_cases h0 : idx.1 = 0
          · obtain rfl : idx = 0 := Fin.ext h0; simp [hf'_K u huK, hfpath0]
          · by_cases hs' : idx.1 = s
            · obtain rfl : idx = Fin.last s := Fin.ext hs'
              simp only [Fin.val_last, s, Walk.getVert_length]; rw [hf'_D w hwD, hfpaths]
            · have hm := Walk.getVert_mem_support p.1 idx.1
              have hxK : p.1.getVert idx.1 ∉ K := hp_no_K _ hm fun h ↦
                h0 (congrArg Fin.val (hget_inj idx 0 (by simpa using h)))
              have hxD : p.1.getVert idx.1 ∉ D j := hp_no_Dj _ hm fun h ↦ hs' (congrArg Fin.val
                (hget_inj idx (Fin.last s) (by simpa [s, Walk.getVert_length] using h)))
              have hex : ∃ i : Fin (s + 1), p.1.getVert i.1 = p.1.getVert idx.1 := ⟨idx, rfl⟩
              have hch : Classical.choose hex = idx := hget_inj _ _ (Classical.choose_spec hex)
              simp only [f', hxK, hxD, ↓reduceIte, ↓reduceDIte, hex, hch]
        have hsup_idx : ∀ x ∈ p.1.support, ∃ idx : Fin (s + 1), p.1.getVert idx.1 = x :=
          fun x hx ↦ by
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
            have hi' : i < s + 1 := by rwa [Walk.length_support] at hi
            exact ⟨⟨i, hi'⟩, Walk.getVert_eq_support_getElem p.1 (Nat.le_of_lt_succ hi')⟩
        have hedge_K' : ∀ x ∈ K', ∀ y ∈ K', G.Adj x y → (x ∈ K ∧ y ∈ K) ∨ (x ∈ D j ∧ y ∈ D j) ∨
            (∃ k : Fin s, (x = p.1.getVert k.1 ∧ y = p.1.getVert (k.1 + 1)) ∨
              (y = p.1.getVert k.1 ∧ x = p.1.getVert (k.1 + 1))) := by
          have hKD_path : ∀ a ∈ K, ∀ b ∈ D j, G.Adj a b → a ∈ p.1.support ∧ b ∈ p.1.support :=
            fun a ha b hb hab ↦ by
              obtain ⟨qK⟩ := hKconn.preconnected ⟨u, huK⟩ ⟨a, ha⟩
              obtain ⟨qK', hqK'⟩ := lift_path_of_induce qK.toPath
              obtain ⟨qD⟩ := (hD_conn j).preconnected ⟨b, hb⟩ ⟨w, hwD⟩
              obtain ⟨qD', hqD'⟩ := lift_path_of_induce qD.toPath
              have hdisj_q : ∀ z ∈ qK'.1.support, z ∉ qD'.1.support := fun z hzK hzD ↦
                Finset.disjoint_left.mp (hKdisj j hjI) (hqK' z hzK) (hqD' z hzD)
              have hpath_comb : (qK'.1.append (.cons hab qD'.1)).IsPath := by
                rw [Walk.isPath_def, Walk.support_append]
                exact List.nodup_append.mpr ⟨qK'.2.support_nodup,
                  (Walk.IsPath.cons qD'.2
                    (fun h ↦ hdisj_q a qK'.1.end_mem_support h)).support_nodup.tail,
                  fun z hz1 z' hz2 hzz' ↦ by
                    subst hzz'; exact hdisj_q z hz1 (by simpa [Walk.support_cons] using hz2)⟩
              have heq := congrArg Subtype.val
                ((hacycG.subsingleton_path u w).elim ⟨_, hpath_comb⟩ p)
              rw [← heq, Walk.support_append]
              exact ⟨List.mem_append_left _ qK'.1.end_mem_support,
                List.mem_append_right _ (by simp [Walk.support_cons])⟩
          have hmem_end : ∀ {A : Finset (Fin desc.1)} {e a b : Fin desc.1},
              G.IsConnectedFinset A → e ∈ A → a ∈ A → b ∉ A → G.Adj a b →
              ∀ q : G.Path b e, (∀ z ∈ q.1.support, z ∈ p.1.support) → a ∈ p.1.support := by
            intro A e a b hA heA haA hbA hab q hq
            obtain ⟨qA⟩ := hA.preconnected ⟨a, haA⟩ ⟨e, heA⟩
            obtain ⟨qA', hqA'⟩ := lift_path_of_induce qA.toPath
            have heq := congrArg Subtype.val ((hacycG.subsingleton_path b e).elim
              ⟨.cons hab.symm qA'.1, .cons qA'.2 fun h ↦ hbA (hqA' b h)⟩ q)
            exact hq a (by rw [← heq]; simp [Walk.support_cons, qA'.1.start_mem_support])
          have hmem_p : ∀ a b, a ∈ K' → b ∈ K' → G.Adj a b →
              ¬(a ∈ K ∧ b ∈ K) → ¬(a ∈ D j ∧ b ∈ D j) → a ∈ p.1.support :=
            fun a b ha hb hab hnotK hnotD ↦ by
              simp only [K', Finset.mem_union, List.mem_toFinset] at ha hb
              rcases ha with (haK | hap) | haD
              · have hbK : b ∉ K := fun h ↦ hnotK ⟨haK, h⟩
                rcases hb with (hbK' | hbp) | hbD
                · exact False.elim (hbK hbK')
                · exact hmem_end hKconn huK haK hbK hab
                    ⟨(p.1.takeUntil b hbp).reverse, (p.2.takeUntil hbp).reverse⟩ fun z hz ↦
                    Walk.support_takeUntil_subset_support p.1 hbp
                      (by rwa [Walk.support_reverse, List.mem_reverse] at hz)
                · exact (hKD_path a haK b hbD hab).1
              · exact hap
              · have hbD : b ∉ D j := fun h ↦ hnotD ⟨haD, h⟩
                rcases hb with (hbK | hbp) | hbD'
                · exact (hKD_path b hbK a haD hab.symm).2
                · exact hmem_end (hD_conn j) hwD haD hbD hab
                    ⟨p.1.dropUntil b hbp, p.2.dropUntil hbp⟩
                    fun _ hz ↦ Walk.support_dropUntil_subset_support p.1 hbp hz
                · exact False.elim (hbD hbD')
          intro x hx y hy hadj
          by_cases hK2 : x ∈ K ∧ y ∈ K; · exact Or.inl hK2
          by_cases hD2 : x ∈ D j ∧ y ∈ D j; · exact Or.inr (Or.inl hD2)
          have hxp := hmem_p x y hx hy hadj hK2 hD2
          have hyp := hmem_p y x hy hx hadj.symm
            (fun ⟨h1, h2⟩ ↦ hK2 ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ hD2 ⟨h2, h1⟩)
          obtain ⟨ix, rfl⟩ := hsup_idx x hxp; obtain ⟨iy, rfl⟩ := hsup_idx y hyp
          have hdu : ∀ i : Fin (s + 1), G.dist u (p.1.getVert i.1) = i.1 := fun i ↦
            dist_getVert_eq_of_isAcyclic hacycG p (Nat.le_of_lt_succ i.2)
          have hd1 : G.dist (p.1.getVert ix.1) (p.1.getVert iy.1) = 1 := by
            have hle : G.dist (p.1.getVert ix.1) (p.1.getVert iy.1) ≤ 1 :=
              G.dist_le (Walk.cons hadj .nil)
            have := hdist_pos hadj.ne; omega
          have htri1 := dist_triangle_of_connected hconnG u (p.1.getVert ix.1) (p.1.getVert iy.1)
          have htri2 := dist_triangle_of_connected hconnG u (p.1.getVert iy.1) (p.1.getVert ix.1)
          rw [G.dist_comm (u := p.1.getVert iy.1) (v := p.1.getVert ix.1)] at htri2
          rw [hdu ix, hdu iy, hd1] at htri1 htri2
          have hne : ix.1 ≠ iy.1 := fun h ↦ hadj.ne (by rw [h])
          right; right; by_cases hlt : ix.1 < iy.1
          · exact ⟨⟨ix.1, by omega⟩, Or.inl ⟨rfl, by congr 1; dsimp only; omega⟩⟩
          · exact ⟨⟨iy.1, by omega⟩, Or.inr ⟨rfl, by congr 1; dsimp only; omega⟩⟩
        have hf'_val : IsPartialValid P V' hdesc K' f' := by
          refine ⟨fun x hx ↦ ?_, fun x hx y hy px py hpxy ↦ ?_⟩
          · simp only [K', Finset.mem_union, List.mem_toFinset] at hx
            rcases hx with (hxK | hxp) | hxD
            · rw [hf'_K x hxK]; exact hfval.1 x hxK
            · obtain ⟨idx, rfl⟩ := hsup_idx x hxp; rw [hf'_path idx]; exact hfpathV' idx
            · rw [hf'_D x hxD]; exact (hf₀ j).1 x hxD
          · have hsym := hdesc.port_symm x.1 x.2 px.1 px.2 y.1 py.1 hpxy
            have hne : x ≠ y := fun h ↦
              (hdesc.port_bounds x.1 x.2 px.1 px.2 y.1 py.1 hpxy).2.2 (congrArg Fin.val h).symm
            rcases hedge_K' x hx y hy ⟨hne, px, py, hpxy, hsym⟩ with
              ⟨hxK, hyK⟩ | ⟨hxD, hyD⟩ | ⟨k, hcase⟩
            · rw [hf'_K x hxK, hf'_K y hyK]; exact hfval.2 x hxK y hyK px py hpxy
            · rw [hf'_D x hxD, hf'_D y hyD]; exact (hf₀ j).2 x hxD y hyD px py hpxy
            · have h1 : f' (p.1.getVert k.1) = fpath k.castSucc := hf'_path k.castSucc
              have h2 : f' (p.1.getVert (k.1 + 1)) = fpath k.succ := hf'_path k.succ
              rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · obtain rfl : px = outPort k := Fin.ext (hdesc.port_simple _ (p.1.getVert k.1).2
                  _ px.2 _ (outPort k).2 _ _ _ hpxy (houtPort k))
                obtain rfl : py = inPort k := Fin.ext (hdesc.port_simple _
                  (p.1.getVert (k.1 + 1)).2 _ py.2 _ (inPort k).2 _ _ _ hsym (hinPort k))
                rw [h1, h2]; exact hfpathE k
              · obtain rfl : py = outPort k := Fin.ext (hdesc.port_simple _ (p.1.getVert k.1).2
                  _ py.2 _ (outPort k).2 _ _ _ hsym (houtPort k))
                obtain rfl : px = inPort k := Fin.ext (hdesc.port_simple _
                  (p.1.getVert (k.1 + 1)).2 _ px.2 _ (inPort k).2 _ _ _ hpxy (hinPort k))
                rw [h1, h2, Multiset.pair_comm]; exact hfpathE k
        have hInv' : Inv I' K' f' := by
          refine ⟨connected_union_path_of_connected hKconn (hD_conn j) huK hwD p.1,
            fun a ha ↦ (Finset.mem_insert.mp ha).elim (fun h ↦ h ▸ Finset.subset_union_right)
              (fun h ↦ (hDK a h).trans (Finset.subset_union_left.trans Finset.subset_union_left)),
            fun a haI' ↦ Finset.disjoint_left.mpr fun x hxK' hxDa ↦ ?_,
            fun a ha x hxDa ↦ (Finset.mem_insert.mp ha).elim (fun h ↦ hf'_D x (h ▸ hxDa))
              (fun h ↦ by rw [hf'_K x (hDK a h hxDa)]; exact hfext a h x hxDa),
            hf'_val, fun x hxK' ↦ ?_⟩
          · have haj : a ≠ j := fun h ↦ haI' (h ▸ Finset.mem_insert_self j I)
            have haI : a ∉ I := fun h ↦ haI' (Finset.mem_insert_of_mem h)
            simp only [K', Finset.mem_union, List.mem_toFinset] at hxK'
            rcases hxK' with (hxK | hxp) | hxDj
            · exact Finset.disjoint_left.mp (hKdisj a haI) hxK hxDa
            · exact hp_no_other a haI haj x hxp hxDa
            · exact Finset.disjoint_left.mp (hD_disj j a haj.symm) hxDj hxDa
          · simp only [K', Finset.mem_union, List.mem_toFinset] at hxK'
            rcases hxK' with (hxK | hxp) | hxDj
            · rcases hdistInv x hxK with ⟨a, haI, hxa⟩ | ⟨a, haI, u', w', hw'a, hmin', hsplit⟩
              · exact Or.inl ⟨a, Finset.mem_insert_of_mem haI, hxa⟩
              · exact Or.inr ⟨a, Finset.mem_insert_of_mem haI, u', w', hw'a,
                  fun b hbI' y hy ↦ hmin' b (fun h ↦ hbI' (Finset.mem_insert_of_mem h)) y hy,
                  hsplit⟩
            · exact Or.inr ⟨j, Finset.mem_insert_self j I, u, w, hwD,
                fun b hbI' y hy ↦ hmin b (fun h ↦ hbI' (Finset.mem_insert_of_mem h)) u huK y hy,
                dist_add_dist_eq_of_mem_path hacycG p hxp⟩
            · exact Or.inl ⟨j, Finset.mem_insert_self j I, hxDj⟩
        exact ih I' K' f' (by
          rw [show Finset.univ \ I' = (Finset.univ \ I).erase j by ext; simp [I', eq_comm],
            Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjI⟩), hm]
          simp) hInv'
    let i0 : Fin r := ⟨0, hrpos⟩
    obtain ⟨Kfin, ffin, hKfin_conn, hDKfin, _, hffin_ext, hffin_val, _⟩ :=
      hprim (Finset.univ \ {i0}).card {i0} (D i0) f₀ rfl
        ⟨hD_conn i0, fun a ha ↦ by rw [Finset.mem_singleton.mp ha],
          fun a ha ↦ hD_disj i0 a (fun h ↦ ha (Finset.mem_singleton.mpr h.symm)),
          fun _ _ _ _ ↦ rfl, hf₀ i0, fun x hx ↦ Or.inl ⟨i0, Finset.mem_singleton_self i0, hx⟩⟩
    obtain ⟨f, hf_eq, hf_val⟩ := exists_outward_fill hΔ hV' hdesc Kfin hKfin_conn ffin hffin_val
    exact ⟨f, fun a x hxa ↦ (hf_eq x (hDKfin a (Finset.mem_univ a) hxa)).trans
      (hffin_ext a (Finset.mem_univ a) x hxa), hf_val⟩

/-! ### Restriction of Piece Descriptors and Bottom-Up Solver Correctness -/

/-- Two strictly increasing `List ℕ`s with the same elements are equal. -/
lemma list_eq_of_pairwise_lt_of_mem_iff {L₁ L₂ : List ℕ}
    (h1 : L₁.Pairwise (· < ·)) (h2 : L₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ L₁ ↔ x ∈ L₂) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons b _ => exact False.elim (List.not_mem_nil ((hmem b).mpr (List.mem_cons_self ..)))
  | cons a t₁ ih =>
    cases L₂ with
    | nil => exact False.elim (List.not_mem_nil ((hmem a).mp (List.mem_cons_self ..)))
    | cons b t₂ =>
      have h1' := List.pairwise_cons.mp h1; have h2' := List.pairwise_cons.mp h2
      have hab : a = b := by
        rcases List.mem_cons.mp ((hmem a).mp (List.mem_cons_self ..)) with rfl | ha; · rfl
        rcases List.mem_cons.mp ((hmem b).mpr (List.mem_cons_self ..)) with rfl | hb; · rfl
        have := h2'.1 a ha; have := h1'.1 b hb; omega
      subst hab; congr 1
      refine ih h1'.2 h2'.2 fun x ↦ ⟨fun hx ↦
        (List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem _ hx))).elim
          (fun h ↦ False.elim (Nat.lt_irrefl a (h1'.1 a (h ▸ hx)))) id, fun hx ↦
        (List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem _ hx))).elim
          (fun h ↦ False.elim (Nat.lt_irrefl a (h2'.1 a (h ▸ hx)))) id⟩

private lemma getNat_range {n k : ℕ} (hk : k < n) : getNat (List.range n) k = k := by
  rw [getNat_eq_getElem (by simp [hk]), List.getElem_range]
private lemma getNat_strictMono_of_pairwise {D : List ℕ} (hD : D.Pairwise (· < ·))
    {i j : ℕ} (hij : i < j) (hj : j < D.length) : getNat D i < getNat D j := by
  rw [getNat_eq_getElem (hij.trans hj), getNat_eq_getElem hj]
  exact List.pairwise_iff_getElem.mp hD i j (hij.trans hj) hj hij
private lemma getNat_injective_of_pairwise {D : List ℕ} (hD : D.Pairwise (· < ·))
    {i j : ℕ} (hi : i < D.length) (hj : j < D.length) (heq : getNat D i = getNat D j) : i = j := by
  by_contra hne
  exact (lt_or_gt_of_ne hne).elim (fun h ↦ Nat.ne_of_lt (getNat_strictMono_of_pairwise hD h hj) heq)
    (fun h ↦ Nat.ne_of_gt (getNat_strictMono_of_pairwise hD h hi) heq)
lemma getNat_mem_of_lt {D : List ℕ} {i : ℕ} (hi : i < D.length) : getNat D i ∈ D := by
  rw [getNat_eq_getElem hi]; exact List.getElem_mem hi
lemma mem_reindexSub {D E : List ℕ} {i : ℕ} :
    i ∈ reindexSub D E ↔ i < D.length ∧ getNat D i ∈ E := by
  simp [reindexSub, List.mem_filter, List.mem_range, List.any_eq_true, beq_iff_eq]
lemma reindexSub_sorted {D E : List ℕ} : (reindexSub D E).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range
private lemma map_getNat_reindexSub {D E : List ℕ} (hD : D.Pairwise (· < ·))
    (hE : E.Pairwise (· < ·)) (hsub : ∀ u ∈ E, u ∈ D) : (reindexSub D E).map (getNat D) = E := by
  refine list_eq_of_pairwise_lt_of_mem_iff (List.pairwise_map.mpr (List.Pairwise.imp_of_mem
    (fun {a b} _ hb hab ↦ getNat_strictMono_of_pairwise hD hab (mem_reindexSub.mp hb).1)
    reindexSub_sorted)) hE fun x ↦ ?_
  simp only [List.mem_map, mem_reindexSub]
  refine ⟨fun ⟨_, ⟨_, hm⟩, heq⟩ ↦ heq ▸ hm, fun hx ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hsub x hx)
  exact ⟨i, ⟨hi, by simpa [getNat_eq_getElem hi] using hx⟩, getNat_eq_getElem hi⟩
lemma length_reindexSub {D E : List ℕ} (hD : D.Pairwise (· < ·)) (hE : E.Pairwise (· < ·))
    (hsub : ∀ u ∈ E, u ∈ D) : (reindexSub D E).length = E.length := by
  simpa using congrArg List.length (map_getNat_reindexSub hD hE hsub)
lemma getNat_reindexSub {D E : List ℕ} (hD : D.Pairwise (· < ·)) (hE : E.Pairwise (· < ·))
    (hsub : ∀ u ∈ E, u ∈ D) {j : ℕ} (hj : j < E.length) :
    getNat D (getNat (reindexSub D E) j) = getNat E j := by
  have hj' : j < (reindexSub D E).length := (length_reindexSub hD hE hsub).symm ▸ hj
  have h := congrArg (fun L ↦ getNat L j) (map_getNat_reindexSub hD hE hsub)
  rwa [getNat_eq_getElem (by simpa using hj'), List.getElem_map, ← getNat_eq_getElem hj'] at h
private lemma reindexSub_reindexSub {D E F : List ℕ} (hD : D.Pairwise (· < ·))
    (hE : E.Pairwise (· < ·)) (hsub : ∀ u ∈ E, u ∈ D) :
    reindexSub (reindexSub D E) (reindexSub D F) = reindexSub E F := by
  refine list_eq_of_pairwise_lt_of_mem_iff reindexSub_sorted reindexSub_sorted fun j ↦ ?_
  simp only [mem_reindexSub, length_reindexSub hD hE hsub]
  refine ⟨fun ⟨hj, _, hm⟩ ↦ ⟨hj, by rwa [getNat_reindexSub hD hE hsub hj] at hm⟩,
    fun ⟨hj, hm⟩ ↦ ⟨hj, (mem_reindexSub.mp (getNat_mem_of_lt
      (by rwa [length_reindexSub hD hE hsub]))).1, by rwa [getNat_reindexSub hD hE hsub hj]⟩⟩
lemma mem_restrictDesc_subs {Δ : ℕ} {desc : PieceDesc} {D E' : List ℕ} :
    E' ∈ (restrictDesc Δ desc D).2.2 ↔
      ∃ E ∈ desc.2.2, E.length < D.length ∧ (∀ u ∈ E, u ∈ D) ∧ reindexSub D E = E' := by
  simp [restrictDesc, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true, beq_iff_eq, exists_eq_right, and_assoc]
private lemma getPort_restrictDesc_eq {Δ : ℕ} {desc : PieceDesc} {D : List ℕ}
    {i p : ℕ} (hi : i < D.length) (hp : p < Δ) :
    getPort (restrictDesc Δ desc D).2.1 i p =
      Option.casesOn (getPort desc.2.1 (getNat D i) p) none fun vq ↦
        Option.casesOn ((List.range D.length).find? fun j ↦ getNat D j == vq.1) none
          fun j ↦ some (j, vq.2) := by simp [getPort, restrictDesc, hi, hp]

lemma getPort_restrictDesc_iff {Δ : ℕ} {desc : PieceDesc} {D : List ℕ}
    (hD : D.Pairwise (· < ·)) {i p : ℕ} (hi : i < D.length) (hp : p < Δ) {j q : ℕ} :
    getPort (restrictDesc Δ desc D).2.1 i p = some (j, q) ↔
      j < D.length ∧ getPort desc.2.1 (getNat D i) p = some (getNat D j, q) := by
  rw [getPort_restrictDesc_eq hi hp]
  cases hgp : getPort desc.2.1 (getNat D i) p with
  | none => simp
  | some vq =>
    dsimp only; cases hfind : (List.range D.length).find? (fun j' ↦ getNat D j' == vq.1) with
    | none =>
      simp only [reduceCtorEq, false_iff, not_and]; intro hj heq
      have hnone := List.find?_eq_none.mp hfind j (List.mem_range.mpr hj)
      simp [(Prod.mk.inj (Option.some.inj heq)).1] at hnone
    | some j₀ =>
      have hj₀ : j₀ < D.length := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      have hj₀_eq : getNat D j₀ = vq.1 :=
        beq_iff_eq.mp (List.find?_some (p := fun j' ↦ getNat D j' == vq.1) hfind)
      rcases vq with ⟨v, q'⟩; dsimp only at hj₀_eq ⊢; simp only [Option.some.injEq, Prod.mk.injEq]
      exact ⟨by rintro ⟨rfl, rfl⟩; exact ⟨hj₀, hj₀_eq.symm, rfl⟩,
        fun ⟨hj, h1, h2⟩ ↦ ⟨getNat_injective_of_pairwise hD hj₀ hj (hj₀_eq.trans h1), h2⟩⟩

private lemma restrictDesc_restrictDesc {Δ l : ℕ} {desc : PieceDesc}
    (hdesc : ValidToastPiece Δ l desc) {D E : List ℕ} (hD : D ∈ desc.2.2) (hE : E ∈ desc.2.2)
    (hED_len : E.length < D.length) (hED_sub : ∀ u ∈ E, u ∈ D) :
    restrictDesc Δ (restrictDesc Δ desc D) (reindexSub D E) = restrictDesc Δ desc E := by
  have hDs := hdesc.subs_sorted D hD; have hEs := hdesc.subs_sorted E hE
  have hlen : (reindexSub D E).length = E.length := length_reindexSub hDs hEs hED_sub
  refine Prod.ext hlen (Prod.ext ?_ ?_)
  · refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
    have hi : i < E.length := by simpa using hi₂
    refine List.ext_getElem (by simp) fun p hp₁ hp₂ ↦ ?_
    have hp : p < Δ := by simpa using hp₂
    rw [← getPort_eq_getElem hi₁ hp₁, ← getPort_eq_getElem hi₂ hp₂]
    refine Option.ext fun ⟨j, q⟩ ↦ ?_
    rw [getPort_restrictDesc_iff reindexSub_sorted (hlen.symm ▸ hi) hp,
      getPort_restrictDesc_iff hEs hi hp, hlen]
    have hiD := (mem_reindexSub.mp (getNat_mem_of_lt (hlen.symm ▸ hi))).1
    refine ⟨fun ⟨hj, hgp⟩ ↦ ?_, fun ⟨hj, hgp⟩ ↦ ?_⟩
    · rw [getPort_restrictDesc_iff hDs hiD hp, getNat_reindexSub hDs hEs hED_sub hi,
        getNat_reindexSub hDs hEs hED_sub hj] at hgp; exact ⟨hj, hgp.2⟩
    · refine ⟨hj, (getPort_restrictDesc_iff hDs hiD hp).mpr
        ⟨(mem_reindexSub.mp (getNat_mem_of_lt (hlen.symm ▸ hj))).1, ?_⟩⟩
      rwa [getNat_reindexSub hDs hEs hED_sub hi, getNat_reindexSub hDs hEs hED_sub hj]
  · simp only [restrictDesc, List.filter_map, List.map_map, List.filter_filter]
    rw [show List.filter (fun a ↦
        ((fun E₁ ↦ decide (E₁.length < (reindexSub D E).length) &&
            E₁.all fun u ↦ (reindexSub D E).any fun x ↦ x == u) ∘ reindexSub D) a &&
        (decide (a.length < D.length) && a.all fun u ↦ D.any fun x ↦ x == u)) desc.2.2 =
        List.filter (fun E₁ ↦
          decide (E₁.length < E.length) && E₁.all fun u ↦ E.any fun x ↦ x == u) desc.2.2 from
      List.filter_congr fun F hF ↦ by
        have hFs := hdesc.subs_sorted F hF; rw [Bool.eq_iff_iff]
        simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true, List.any_eq_true, beq_iff_eq, exists_eq_right, hlen]
        refine ⟨fun ⟨⟨hlenF, hFE'⟩, _, hFD⟩ ↦ ⟨by rwa [length_reindexSub hDs hFs hFD] at hlenF,
            fun u hu ↦ ?_⟩, fun ⟨hlenF, hFE⟩ ↦ ?_⟩
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hFD u hu)
          have hmemi := hFE' i (mem_reindexSub.mpr ⟨hi, by simpa [getNat_eq_getElem hi]⟩)
          simpa [getNat_eq_getElem hi] using (mem_reindexSub.mp hmemi).2
        · have hFD : ∀ u ∈ F, u ∈ D := fun u hu ↦ hED_sub u (hFE u hu)
          exact ⟨⟨by rwa [length_reindexSub hDs hFs hFD], fun i hi ↦
            mem_reindexSub.mpr ⟨(mem_reindexSub.mp hi).1, hFE _ (mem_reindexSub.mp hi).2⟩⟩,
            hlenF.trans hED_len, hFD⟩]
    exact List.map_congr_left fun _ _ ↦ reindexSub_reindexSub hDs hEs hED_sub

/-- Restricting a `ValidToastPiece Δ l desc` to any sub-piece `D ∈ desc.2.2` produces a
`ValidToastPiece Δ l`. -/
lemma restrictDesc_validToastPiece {Δ l : ℕ} {desc : PieceDesc}
    (hdesc : ValidToastPiece Δ l desc) {D : List ℕ} (hD : D ∈ desc.2.2) :
    ValidToastPiece Δ l (restrictDesc Δ desc D) := by
  have hDs := hdesc.subs_sorted D hD; have hDlt := hdesc.subs_lt D hD
  set descD := restrictDesc Δ desc D
  let ι : Fin descD.1 → Fin desc.1 := fun i ↦ ⟨getNat D i.1, hDlt _ (getNat_mem_of_lt i.2)⟩
  have hι_inj : Function.Injective ι := fun a b hab ↦
    Fin.ext (getNat_injective_of_pairwise hDs a.2 b.2 (congrArg Fin.val hab))
  have hι_adj : ∀ u v : Fin descD.1,
      (pieceGraph Δ descD).Adj u v ↔ (pieceGraph Δ desc).Adj (ι u) (ι v) := fun u v ↦
    ⟨fun ⟨hne, p, q, h1, h2⟩ ↦ ⟨fun h ↦ hne (hι_inj h), p, q,
        ((getPort_restrictDesc_iff hDs u.2 p.2).mp h1).2,
        ((getPort_restrictDesc_iff hDs v.2 q.2).mp h2).2⟩,
      fun ⟨hne, p, q, h1, h2⟩ ↦ ⟨fun h ↦ hne (congrArg ι h), p, q,
        (getPort_restrictDesc_iff hDs u.2 p.2).mpr ⟨v.2, h1⟩,
        (getPort_restrictDesc_iff hDs v.2 q.2).mpr ⟨u.2, h2⟩⟩⟩
  let emb : pieceGraph Δ descD ↪g pieceGraph Δ desc := ⟨⟨ι, hι_inj⟩, (hι_adj _ _).symm⟩
  have hι_surj : ∀ x ∈ idxFinset desc.1 D, ∃ u : Fin descD.1, ι u = x := fun x hx ↦ by
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem (by simpa [idxFinset] using hx)
    exact ⟨⟨i, hi⟩, Fin.ext (by simp [ι, getNat_eq_getElem hi, heq])⟩
  have hconn_sub : ∀ {S : Finset (Fin desc.1)} {T : Finset (Fin descD.1)},
      (∀ u : Fin descD.1, u ∈ T ↔ ι u ∈ S) → (∀ x ∈ S, x ∈ idxFinset desc.1 D) →
      (pieceGraph Δ desc).IsConnectedFinset S → (pieceGraph Δ descD).IsConnectedFinset T := by
    intro S T hST hSD hSconn; rw [SimpleGraph.isConnectedFinset_def] at hSconn ⊢
    let f : ((pieceGraph Δ descD).induce (T : Set (Fin descD.1))) ≃g
        ((pieceGraph Δ desc).induce (S : Set (Fin desc.1))) :=
      { toFun := fun x ↦ ⟨ι x.1, (hST x.1).mp x.2⟩
        invFun := fun y ↦ let h := hι_surj y.1 (hSD y.1 y.2)
          ⟨Classical.choose h, (hST _).mpr (by rw [Classical.choose_spec h]; exact y.2)⟩
        left_inv := fun x ↦ Subtype.ext
          (hι_inj (Classical.choose_spec (hι_surj (ι x.1) (hSD _ ((hST x.1).mp x.2)))))
        right_inv := fun y ↦ Subtype.ext (Classical.choose_spec (hι_surj y.1 (hSD y.1 y.2)))
        map_rel_iff' := fun {x y} ↦ (hι_adj x.1 y.1).symm }
    have : Nonempty T := ⟨f.symm hSconn.nonempty.some⟩
    exact ⟨fun x y ↦ by
      obtain ⟨w⟩ := hSconn.preconnected (f x) (f y)
      exact by simpa using (show ((pieceGraph Δ descD).induce (T : Set (Fin descD.1))).Reachable
        (f.symm (f x)) (f.symm (f y)) from ⟨w.map f.symm.toHom⟩)⟩
  have hconnD : (pieceGraph Δ descD).Connected := by
    have hT := hconn_sub (T := Finset.univ) (fun u ↦ by simp [idxFinset, ι, getNat_mem_of_lt u.2])
      (fun _ hx ↦ hx) (hdesc.subs_connected D hD)
    rw [SimpleGraph.isConnectedFinset_def] at hT
    have : Nonempty (Fin descD.1) := ⟨⟨0, hdesc.subs_nonempty D hD⟩⟩
    exact ⟨fun u v ↦ let ⟨w⟩ := hT.preconnected ⟨u, Finset.mem_univ u⟩ ⟨v, Finset.mem_univ v⟩
      ⟨w.map (SimpleGraph.Embedding.induce _).toHom⟩⟩
  refine
    { pos_card := hdesc.subs_nonempty D hD
      port_bounds := fun u hu p hp v q hgp ↦ by
        obtain ⟨hv, hgp'⟩ := (getPort_restrictDesc_iff hDs hu hp).mp hgp
        have hb := hdesc.port_bounds _ (hDlt _ (getNat_mem_of_lt hu)) p hp _ q hgp'
        exact ⟨hv, hb.2.1, fun h ↦ hb.2.2 (by rw [h])⟩
      port_symm := fun u hu p hp v q hgp ↦ by
        obtain ⟨hv, hgp'⟩ := (getPort_restrictDesc_iff hDs hu hp).mp hgp
        exact (getPort_restrictDesc_iff hDs hv
          (hdesc.port_bounds _ (hDlt _ (getNat_mem_of_lt hu)) p hp _ q hgp').2.1).mpr
          ⟨hu, hdesc.port_symm _ (hDlt _ (getNat_mem_of_lt hu)) p hp _ q hgp'⟩
      port_simple := fun u hu p₁ hp₁ p₂ hp₂ v q₁ q₂ h1 h2 ↦
        hdesc.port_simple _ (hDlt _ (getNat_mem_of_lt hu)) p₁ hp₁ p₂ hp₂ _ q₁ q₂
          ((getPort_restrictDesc_iff hDs hu hp₁).mp h1).2
          ((getPort_restrictDesc_iff hDs hu hp₂).mp h2).2
      connected := hconnD
      acyclic := fun _ c hc ↦ hdesc.acyclic (c.map emb.toHom) (hc.map emb.injective)
      subs_sorted := fun _ hE' ↦ by
        obtain ⟨_, _, _, _, rfl⟩ := mem_restrictDesc_subs.mp hE'; exact reindexSub_sorted
      subs_lt := fun _ hE' _ hi ↦ by
        obtain ⟨_, _, _, _, rfl⟩ := mem_restrictDesc_subs.mp hE'; exact (mem_reindexSub.mp hi).1
      subs_nonempty := fun _ hE' ↦ by
        obtain ⟨E, hE, _, hED, rfl⟩ := mem_restrictDesc_subs.mp hE'
        rw [length_reindexSub hDs (hdesc.subs_sorted E hE) hED]; exact hdesc.subs_nonempty E hE
      subs_strict := fun _ hE' ↦ by
        obtain ⟨E, hE, hlenE, hED, rfl⟩ := mem_restrictDesc_subs.mp hE'
        rw [length_reindexSub hDs (hdesc.subs_sorted E hE) hED]; exact hlenE
      subs_connected := fun _ hE' ↦ by
        obtain ⟨E, hE, _, hED, rfl⟩ := mem_restrictDesc_subs.mp hE'
        exact hconn_sub (fun u ↦ by
            simp only [idxFinset, Finset.mem_filter, Finset.mem_univ, true_and, mem_reindexSub, ι]
            exact ⟨(·.2), fun h ↦ ⟨u.2, h⟩⟩)
          (fun x hx ↦ by
            simp only [idxFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact hED x.1 hx) (hdesc.subs_connected E hE)
      subs_sep := fun _ hE₁' _ hE₂' ↦ by
        obtain ⟨E₁, hE₁, _, _, rfl⟩ := mem_restrictDesc_subs.mp hE₁'
        obtain ⟨E₂, hE₂, _, _, rfl⟩ := mem_restrictDesc_subs.mp hE₂'
        rcases hdesc.subs_sep E₁ hE₁ E₂ hE₂ with h12 | h21 | hdist
        · exact .inl fun i hi ↦
            mem_reindexSub.mpr ⟨(mem_reindexSub.mp hi).1, h12 _ (mem_reindexSub.mp hi).2⟩
        · exact .inr (.inl fun i hi ↦
            mem_reindexSub.mpr ⟨(mem_reindexSub.mp hi).1, h21 _ (mem_reindexSub.mp hi).2⟩)
        · right; right; intro u v hu hv
          have h2l := hdist (ι u) (ι v) (mem_reindexSub.mp hu).2 (mem_reindexSub.mp hv).2
          obtain ⟨w, hw⟩ := (hconnD u v).exists_walk_length_eq_dist
          have hle := (pieceGraph Δ desc).dist_le (w.map emb.toHom)
          simp only [SimpleGraph.Walk.length_map, hw] at hle; exact h2l.trans hle }

private lemma vertsOk_iff {Δ : ℕ} {Λ : Type*} [Fintype Λ] (eΛ : Λ ≃ Fin (Fintype.card Λ))
    (V' : Set (Multiset Λ)) {s : ℕ} {col : List ℕ} :
    vertsOk Δ (validVertsList (Δ := Δ) eΛ V') s col = true ↔
      ∃ hlt : ∀ u : Fin s, ∀ p : Fin Δ, getNat col (u.1 * Δ + p.1) < Fintype.card Λ,
        ∀ u : Fin s, ((Finset.univ : Finset (Fin Δ)).val.map
          fun p ↦ eΛ.symm ⟨getNat col (u.1 * Δ + p.1), hlt u p⟩) ∈ V' := by
  simp only [vertsOk, List.all_eq_true, List.mem_range, List.any_eq_true, decide_eq_true_eq,
    exists_eq_right, mem_validVertsList, List.length_map, List.length_range, true_and]
  have hrow : ∀ (i : ℕ) (p : Fin Δ),
      getNat ((List.range Δ).map fun p' ↦ getNat col (i * Δ + p')) p.1 =
        getNat col (i * Δ + p.1) := fun i p ↦ by rw [getNat_eq_getElem (by simp)]; simp
  refine ⟨fun h ↦ ⟨fun u p ↦ by simpa [hrow] using (h u.1 u.2).1 p, fun u ↦ ?_⟩,
    fun ⟨hlt, hmem⟩ i hi ↦ ⟨fun p ↦ by simpa [hrow] using hlt ⟨i, hi⟩ p, ?_⟩⟩
  · convert (h u.1 u.2).2 using 2; congr 1; exact Fin.ext (hrow u.1 _).symm
  · convert hmem ⟨i, hi⟩ using 2; congr 1; exact Fin.ext (hrow i _)
private lemma edgesOk_iff {Δ : ℕ} {Λ : Type*} [Fintype Λ] (eΛ : Λ ≃ Fin (Fintype.card Λ))
    (P : LCL Δ Λ) {ports : List (List (Option (ℕ × ℕ)))} {D col : List ℕ} :
    edgesOk Δ (validEdgesList eΛ P) ports D col = true ↔
      ∀ (i : Fin D.length) (p : Fin Δ) (v q : ℕ), getPort ports (getNat D i.1) p.1 = some (v, q) →
        ∀ (j : Fin D.length), getNat D j.1 = v →
          ∃ (h1 : getNat col (i.1 * Δ + p.1) < Fintype.card Λ)
            (h2 : getNat col (j.1 * Δ + q) < Fintype.card Λ),
            ({eΛ.symm ⟨getNat col (i.1 * Δ + p.1), h1⟩,
              eΛ.symm ⟨getNat col (j.1 * Δ + q), h2⟩} : Multiset Λ) ∈ P.E := by
  simp only [edgesOk, List.all_eq_true, List.mem_range]
  refine ⟨fun h i p v q hgp j hj ↦ ?_, fun h i hi p hp ↦ ?_⟩
  · have h1 := h i.1 i.2 p.1 p.2; rw [hgp] at h1
    have h2 := List.all_eq_true.mp h1 j.1 (List.mem_range.mpr j.2)
    simp only [hj, beq_self_eq_true, ↓reduceIte, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq] at h2
    obtain ⟨⟨_, _⟩, hab, rfl, rfl⟩ := h2; exact (mem_validEdgesList eΛ P).mp hab
  · cases hgp : getPort ports (getNat D i) p with
    | none => rfl
    | some vq =>
      dsimp only; rw [List.all_eq_true]; intro j hj; rw [List.mem_range] at hj
      split_ifs with hjeq
      · obtain ⟨h1, h2, hE⟩ := h ⟨i, hi⟩ ⟨p, hp⟩ vq.1 vq.2 hgp ⟨j, hj⟩ (beq_iff_eq.mp hjeq)
        exact List.any_eq_true.mpr ⟨(_, _), (mem_validEdgesList eΛ P).mpr ⟨h1, h2, hE⟩, by simp⟩
      · rfl
private lemma edgesOk_restrictDesc {Δ : ℕ} {eL : List (ℕ × ℕ)} {desc : PieceDesc}
    {D col : List ℕ} (hD : D.Pairwise (· < ·)) :
    edgesOk Δ eL desc.2.1 D col =
      edgesOk Δ eL (restrictDesc Δ desc D).2.1 (List.range D.length) col := by
  rw [Bool.eq_iff_iff]; simp only [edgesOk, List.all_eq_true, List.mem_range, List.length_range]
  refine forall₂_congr fun i hi ↦ forall₂_congr fun p hp ↦ ?_
  rw [getNat_range hi, getPort_restrictDesc_eq hi hp]
  cases hgp : getPort desc.2.1 (getNat D i) p with
  | none => rfl
  | some vq =>
    dsimp only; cases hfind : (List.range D.length).find? (fun j ↦ getNat D j == vq.1) with
    | none =>
      simp only [List.all_eq_true, List.mem_range, iff_true]; intro j hj; split_ifs with heq
      · exact False.elim (List.find?_eq_none.mp hfind j (List.mem_range.mpr hj) heq)
      · rfl
    | some j₀ =>
      have hj₀ : j₀ < D.length := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      have hj₀_eq : getNat D j₀ = vq.1 :=
        beq_iff_eq.mp (List.find?_some (p := fun j ↦ getNat D j == vq.1) hfind)
      simp only [List.all_eq_true, List.mem_range]
      refine forall₂_congr fun j hj ↦ ?_; rw [getNat_range hj]
      rw [show (getNat D j == vq.1) = (j == j₀) by
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
        exact ⟨fun h ↦ getNat_injective_of_pairwise hD hj hj₀ (h.trans hj₀_eq.symm), (· ▸ hj₀_eq)⟩]
private lemma agreesTable_iff {Δ : ℕ} {table : List (List ℕ × List ℕ)} {D col : List ℕ} :
    agreesTable Δ table D col = true ↔
      ∀ entry ∈ table, entry.1.length < D.length → (∀ u ∈ entry.1, u ∈ D) →
        ∀ j < entry.1.length, ∀ i < D.length, getNat D i = getNat entry.1 j →
          ∀ p < Δ, getNat col (i * Δ + p) = getNat entry.2 (j * Δ + p) := by
  simp only [agreesTable, List.all_eq_true]; refine forall₂_congr fun entry _ ↦ ?_
  have hcond : (decide (entry.1.length < D.length) && entry.1.all (fun u ↦ D.any (· == u))) = true ↔
      entry.1.length < D.length ∧ ∀ u ∈ entry.1, u ∈ D := by
    simp [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq]
  split_ifs with hc
  · obtain ⟨h1, h2⟩ := hcond.mp hc
    rw [imp_iff_right h1, imp_iff_right h2]; simp only [List.all_eq_true, List.mem_range]
    refine forall₂_congr fun j _ ↦ forall₂_congr fun i _ ↦ ?_
    split_ifs with heq
    · simp [beq_iff_eq.mp heq, beq_iff_eq]
    · exact ⟨fun _ h _ _ ↦ False.elim (heq (beq_iff_eq.mpr h)), fun _ ↦ rfl⟩
  · exact ⟨fun _ h1 h2 ↦ False.elim (hc (hcond.mpr ⟨h1, h2⟩)), fun _ ↦ rfl⟩
private lemma agreesTable_congr {Δ : ℕ} {t₁ t₂ : List (List ℕ × List ℕ)} {D col : List ℕ}
    (h : ∀ e, e.1.length < D.length → (e ∈ t₁ ↔ e ∈ t₂)) :
    agreesTable Δ t₁ D col = agreesTable Δ t₂ D col := by
  rw [Bool.eq_iff_iff, agreesTable_iff, agreesTable_iff]
  exact ⟨fun h1 e he hl ↦ h1 e ((h e hl).mpr he) hl, fun h2 e he hl ↦ h2 e ((h e hl).mp he) hl⟩
private def pieceTablePrefix (Δ m : ℕ) (vL : List (List ℕ)) (eL : List (ℕ × ℕ))
    (desc : PieceDesc) (n : ℕ) : List (List ℕ × List ℕ) :=
  let allSubs := desc.2.2 ++ [List.range desc.1]
  (List.range n).foldl (fun table s ↦ (allSubs.filter fun D ↦ D.length == s).foldl
    (fun tbl D ↦ tbl ++ [(D, solveSubset Δ m vL eL desc.2.1 tbl D)]) table) []
private lemma foldl_solveSubset_mem_aux {Δ m : ℕ} {vL : List (List ℕ)} {eL : List (ℕ × ℕ)}
    {ports : List (List (Option (ℕ × ℕ)))} {s : ℕ} (base acc : List (List ℕ × List ℕ))
    (hacc : ∀ e, e.1.length < s → (e ∈ acc ↔ e ∈ base)) (L : List (List ℕ))
    (hL : ∀ D ∈ L, D.length = s) :
    ∀ e, e ∈ L.foldl (fun tbl D ↦ tbl ++ [(D, solveSubset Δ m vL eL ports tbl D)]) acc ↔
      e ∈ acc ∨ ∃ D ∈ L, e = (D, solveSubset Δ m vL eL ports base D) := by
  induction L generalizing acc with
  | nil => intro e; simp
  | cons D rest ih =>
    intro e; have hD : D.length = s := hL D (List.mem_cons_self ..)
    have hsol : solveSubset Δ m vL eL ports acc D = solveSubset Δ m vL eL ports base D := by
      simp only [solveSubset]; congr 1
      exact List.find?_congr fun col _ ↦ by rw [agreesTable_congr fun x hx ↦ hacc x (hD ▸ hx)]
    rw [List.foldl_cons, hsol, ih (acc ++ [(D, solveSubset Δ m vL eL ports base D)]) (fun x hx ↦ by
      simp only [List.mem_append, List.mem_singleton]
      exact ⟨fun hx' ↦ hx'.elim (hacc x hx).mp (fun h ↦ by subst h; dsimp only at hx; omega),
        fun hx' ↦ Or.inl ((hacc x hx).mpr hx')⟩) (fun D' hD' ↦ hL D' (List.mem_cons_of_mem _ hD'))]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      or_assoc]
private lemma pieceTablePrefix_mem_iff {Δ m : ℕ} {vL : List (List ℕ)} {eL : List (ℕ × ℕ)}
    {desc : PieceDesc} {n : ℕ} {e : List ℕ × List ℕ} :
    e ∈ pieceTablePrefix Δ m vL eL desc n ↔
      e.1 ∈ desc.2.2 ++ [List.range desc.1] ∧ e.1.length < n ∧
      e.2 = solveSubset Δ m vL eL desc.2.1 (pieceTablePrefix Δ m vL eL desc e.1.length) e.1 := by
  induction n generalizing e with
  | zero => simp [pieceTablePrefix]
  | succ n ih =>
    rw [show pieceTablePrefix Δ m vL eL desc (n + 1) =
        ((desc.2.2 ++ [List.range desc.1]).filter fun D ↦ D.length == n).foldl
          (fun tbl D ↦ tbl ++ [(D, solveSubset Δ m vL eL desc.2.1 tbl D)])
          (pieceTablePrefix Δ m vL eL desc n) by simp [pieceTablePrefix, List.range_succ],
      foldl_solveSubset_mem_aux (pieceTablePrefix Δ m vL eL desc n) _ (fun _ _ ↦ Iff.rfl) _
        (fun _ hD ↦ beq_iff_eq.mp (List.mem_filter.mp hD).2), ih]
    simp only [List.mem_filter, beq_iff_eq]
    refine ⟨?_, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨D, ⟨hD, hDlen⟩, rfl⟩)
      · exact ⟨h1, Nat.lt_succ_of_lt h2, h3⟩
      · exact ⟨hD, by dsimp only; omega, by rw [hDlen]⟩
    · by_cases hlt : e.1.length < n
      · exact Or.inl ⟨h1, hlt, h3⟩
      · have heq : e.1.length = n := by omega
        exact Or.inr ⟨e.1, ⟨h1, heq⟩, Prod.ext rfl (by rw [h3, heq])⟩
private lemma solvePiece_eq_solveSubset {Δ m : ℕ} {vL : List (List ℕ)} {eL : List (ℕ × ℕ)}
    {desc : PieceDesc} :
    solvePiece Δ m vL eL desc =
      solveSubset Δ m vL eL desc.2.1 (pieceTablePrefix Δ m vL eL desc desc.1)
        (List.range desc.1) := by
  have hdef : solvePiece Δ m vL eL desc =
      Option.casesOn (motive := fun _ ↦ List ℕ)
        ((pieceTablePrefix Δ m vL eL desc (desc.1 + 1)).find?
          fun e ↦ decide (e.1 = List.range desc.1)) [] Prod.snd := rfl
  rw [hdef]
  cases hfind : (pieceTablePrefix Δ m vL eL desc (desc.1 + 1)).find?
      fun e ↦ decide (e.1 = List.range desc.1) with
  | none =>
    have h0 := List.find?_eq_none.mp hfind
      (List.range desc.1, solveSubset Δ m vL eL desc.2.1
        (pieceTablePrefix Δ m vL eL desc (List.range desc.1).length) (List.range desc.1))
      (pieceTablePrefix_mem_iff.mpr ⟨by simp, by simp, rfl⟩)
    simp at h0
  | some e =>
    have he1 : e.1 = List.range desc.1 := decide_eq_true_eq.mp
      (List.find?_some (p := fun (e : List ℕ × List ℕ) ↦ decide (e.1 = List.range desc.1)) hfind)
    have hmem := pieceTablePrefix_mem_iff.mp (List.mem_of_find?_eq_some hfind)
    dsimp only; rw [hmem.2.2, he1, List.length_range]

/-- Two piece descriptors with identical size, port table, and sub-piece membership yield the exact
same canonical coloring from `solvePiece`. -/
theorem solvePiece_congr_subs {Δ m : ℕ} {vL : List (List ℕ)} {eL : List (ℕ × ℕ)}
    {d₁ d₂ : PieceDesc} (hk : d₁.1 = d₂.1) (hp : d₁.2.1 = d₂.2.1)
    (hs : ∀ D, D ∈ d₁.2.2 ↔ D ∈ d₂.2.2) :
    solvePiece Δ m vL eL d₁ = solvePiece Δ m vL eL d₂ := by
  have htbl : ∀ n e, e ∈ pieceTablePrefix Δ m vL eL d₁ n ↔ e ∈ pieceTablePrefix Δ m vL eL d₂ n := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro e; rw [pieceTablePrefix_mem_iff, pieceTablePrefix_mem_iff, hk, hp]
      have hall : e.1 ∈ d₁.2.2 ++ [List.range d₂.1] ↔ e.1 ∈ d₂.2.2 ++ [List.range d₂.1] := by
        simp [hs]
      refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨hall.mp h1, h2, ?_⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨hall.mpr h1, h2, ?_⟩⟩
      · rw [h3]; simp only [solveSubset]; congr 1
        exact List.find?_congr fun col _ ↦ by rw [agreesTable_congr fun x _ ↦ ih e.1.length h2 x]
      · rw [h3]; simp only [solveSubset]; congr 1
        exact List.find?_congr fun col _ ↦ by
          rw [agreesTable_congr fun x _ ↦ (ih e.1.length h2 x).symm]
  rw [solvePiece_eq_solveSubset, solvePiece_eq_solveSubset, hk, hp]; simp only [solveSubset]
  congr 1; exact List.find?_congr fun col _ ↦ by rw [agreesTable_congr fun x _ ↦ htbl d₂.1 x]

private lemma solveSubset_eq_solvePiece_restrict {Δ l m : ℕ} {vL : List (List ℕ)}
    {eL : List (ℕ × ℕ)} :
    ∀ s {desc : PieceDesc}, ValidToastPiece Δ l desc → ∀ D ∈ desc.2.2, D.length = s →
      solveSubset Δ m vL eL desc.2.1 (pieceTablePrefix Δ m vL eL desc D.length) D =
        solvePiece Δ m vL eL (restrictDesc Δ desc D) := by
  intro s; induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro desc hdesc D hD hDlen
    set descD := restrictDesc Δ desc D; have hDs := hdesc.subs_sorted D hD
    have hdescD : ValidToastPiece Δ l descD := restrictDesc_validToastPiece hdesc hD
    have hdescD1 : descD.1 = D.length := rfl
    rw [solvePiece_eq_solveSubset]; simp only [solveSubset, hdescD1, List.length_range]
    congr 1; refine List.find?_congr fun col _ ↦ ?_
    rw [edgesOk_restrictDesc hDs]; congr 1; rw [Bool.eq_iff_iff, agreesTable_iff, agreesTable_iff]
    refine ⟨fun h1 entry hentry hlen' _ j hj i hi heq p hp ↦ ?_,
      fun h2 entry hentry hlenE hED j hj i hi heq p hp ↦ ?_⟩
    · obtain ⟨hmem_sub, hlt_D, hcol_eq⟩ := pieceTablePrefix_mem_iff.mp hentry
      have hE'_mem : entry.1 ∈ descD.2.2 := (by simpa using hmem_sub : _ ∨ _).elim id
        fun h ↦ by rw [h, List.length_range, hdescD1] at hlt_D; omega
      obtain ⟨E, hE, hElen, hED, hE_eq⟩ := mem_restrictDesc_subs.mp hE'_mem
      have hEs := hdesc.subs_sorted E hE
      have hlenE : entry.1.length = E.length := hE_eq ▸ length_reindexSub hDs hEs hED
      rw [hcol_eq, ih entry.1.length (by omega) hdescD entry.1 hE'_mem rfl,
        ← hE_eq, restrictDesc_restrictDesc hdesc hD hE hElen hED]
      have hmemE : (E, solvePiece Δ m vL eL (restrictDesc Δ desc E)) ∈
          pieceTablePrefix Δ m vL eL desc D.length :=
        pieceTablePrefix_mem_iff.mpr ⟨List.mem_append_left _ hE, hElen,
          (ih E.length (by omega) hdesc E hE rfl).symm⟩
      rw [List.length_range] at hi; rw [getNat_range hi] at heq
      exact h1 _ hmemE hElen hED j (hlenE ▸ hj) i hi
        (by rw [heq, ← hE_eq, getNat_reindexSub hDs hEs hED (hlenE ▸ hj)]) p hp
    · obtain ⟨hmem_sub, hlt_D, hcol_eq⟩ := pieceTablePrefix_mem_iff.mp hentry
      have hE : entry.1 ∈ desc.2.2 := (by simpa using hmem_sub : _ ∨ _).elim id fun h ↦ by
        have := hdesc.subs_strict D hD; rw [h, List.length_range] at hlt_D; omega
      have hEs := hdesc.subs_sorted entry.1 hE
      have hre_mem : reindexSub D entry.1 ∈ descD.2.2 :=
        mem_restrictDesc_subs.mpr ⟨entry.1, hE, hlenE, hED, rfl⟩
      have hre_len := length_reindexSub hDs hEs hED
      have hentry' : (reindexSub D entry.1, solvePiece Δ m vL eL (restrictDesc Δ desc entry.1)) ∈
          pieceTablePrefix Δ m vL eL descD D.length :=
        pieceTablePrefix_mem_iff.mpr ⟨List.mem_append_left _ hre_mem, hre_len ▸ hlenE, by
          rw [ih (reindexSub D entry.1).length (by omega) hdescD _ hre_mem rfl,
            restrictDesc_restrictDesc hdesc hD hE hlenE hED]⟩
      have hi_eq : getNat (List.range D.length) i = getNat (reindexSub D entry.1) j := by
        rw [getNat_range hi]
        refine getNat_injective_of_pairwise hDs hi
          (mem_reindexSub.mp (getNat_mem_of_lt (hre_len.symm ▸ hj))).1 ?_
        rw [heq, getNat_reindexSub hDs hEs hED hj]
      rw [hcol_eq, ih entry.1.length (by omega) hdesc entry.1 hE rfl]
      exact h2 _ hentry' (by rw [hre_len, List.length_range]; exact hlenE)
        (fun u hu ↦ List.mem_range.mpr (mem_reindexSub.mp hu).1) j (hre_len.symm ▸ hj)
        i (by simpa using hi) hi_eq p hp

/-- Main correctness and nesting-consistency theorem for `solvePiece`: for any `ValidToastPiece`
of an `l`-full LCL, `solvePiece` returns a valid `V'`-coloring of the entire piece that agrees
with `solvePiece` on every restricted strict sub-piece `D ∈ desc.2.2`. -/
theorem solvePiece_spec {Δ l : ℕ} (hΔ : 2 ≤ Δ) {Λ : Type*} [Fintype Λ] {P : LCL Δ Λ}
    {V' : Set (Multiset Λ)} (hV'ne : V'.Nonempty) (hV' : IsLFullSet hΔ P l V')
    (eΛ : Λ ≃ Fin (Fintype.card Λ)) :
    ∀ {desc : PieceDesc}, ValidToastPiece Δ l desc →
      let col := solvePiece Δ (Fintype.card Λ) (validVertsList (Δ := Δ) eΛ V')
        (validEdgesList eΛ P) desc
      col.length = desc.1 * Δ ∧ (∀ x ∈ col, x < Fintype.card Λ) ∧
      (∃ hlt : ∀ u : Fin desc.1, ∀ p : Fin Δ, getNat col (u.1 * Δ + p.1) < Fintype.card Λ,
        (∀ u : Fin desc.1, ((Finset.univ : Finset (Fin Δ)).val.map
          fun p ↦ eΛ.symm ⟨getNat col (u.1 * Δ + p.1), hlt u p⟩) ∈ V') ∧
        (∀ u v : Fin desc.1, ∀ p q : Fin Δ, getPort desc.2.1 u.1 p.1 = some (v.1, q.1) →
          ({eΛ.symm ⟨getNat col (u.1 * Δ + p.1), hlt u p⟩,
            eΛ.symm ⟨getNat col (v.1 * Δ + q.1), hlt v q⟩} : Multiset Λ) ∈ P.E)) ∧
      (∀ D ∈ desc.2.2, ∀ j < D.length, ∀ p < Δ,
        getNat col (getNat D j * Δ + p) =
          getNat (solvePiece Δ (Fintype.card Λ) (validVertsList (Δ := Δ) eΛ V')
            (validEdgesList eΛ P) (restrictDesc Δ desc D)) (j * Δ + p)) := by
  classical
  let m := Fintype.card Λ; let vL := validVertsList (Δ := Δ) eΛ V'; let eL := validEdgesList eΛ P
  intro desc hdesc; obtain ⟨k, hdk⟩ : ∃ k, desc.1 = k := ⟨desc.1, rfl⟩
  induction k using Nat.strong_induction_on generalizing desc with
  | ind k ih =>
    have hm_pos : 0 < m := by
      obtain ⟨M₀, hM₀⟩ := hV'ne
      have hcard := P.V_card M₀ (((isLFullSet_iff hΔ P l V').mp hV').2.1 hM₀)
      obtain ⟨c₀, _⟩ := Multiset.exists_mem_of_ne_zero (s := M₀)
        fun h ↦ by rw [h] at hcard; simp at hcard; omega
      exact Fintype.card_pos_iff.mpr ⟨c₀⟩
    have hsub_len : ∀ {A B : List ℕ}, A.Pairwise (· < ·) → B.Pairwise (· < ·) →
        (∀ u ∈ A, u ∈ B) → A.length ≤ B.length ∧ (A.length = B.length → A = B) := by
      intro A B hA hB hAB
      have hndA := List.Pairwise.imp Nat.ne_of_lt hA; have hndB := List.Pairwise.imp Nat.ne_of_lt hB
      have hsubF : A.toFinset ⊆ B.toFinset := fun x hx ↦
        List.mem_toFinset.mpr (hAB x (List.mem_toFinset.mp hx))
      refine ⟨by rw [← List.toFinset_card_of_nodup hndA, ← List.toFinset_card_of_nodup hndB]
                 exact Finset.card_le_card hsubF,
        fun heq ↦ list_eq_of_pairwise_lt_of_mem_iff hA hB fun x ↦ by
          have hfeq := Finset.eq_of_subset_of_card_le hsubF
            (by rw [List.toFinset_card_of_nodup hndA, List.toFinset_card_of_nodup hndB, heq])
          rw [← List.mem_toFinset, ← List.mem_toFinset, hfeq]⟩
    let maxSubs := desc.2.2.toFinset.filter fun M ↦ ∀ D ∈ desc.2.2, (∀ u ∈ M, u ∈ D) → D = M
    have hmax_mem : ∀ M ∈ maxSubs, M ∈ desc.2.2 ∧ ∀ D ∈ desc.2.2, (∀ u ∈ M, u ∈ D) → D = M :=
      fun M hM ↦ by simpa [maxSubs] using hM
    have hex_max : ∀ E ∈ desc.2.2, ∃ M ∈ maxSubs, ∀ u ∈ E, u ∈ M := fun E hE ↦ by
      obtain ⟨M, hM, hMmax⟩ := (desc.2.2.toFinset.filter fun D ↦ ∀ u ∈ E, u ∈ D).exists_max_image
        List.length ⟨E, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hE, fun _ h ↦ h⟩⟩
      obtain ⟨hMmem, hEM⟩ := Finset.mem_filter.mp hM
      refine ⟨M, ?_, hEM⟩
      simp only [maxSubs, Finset.mem_filter, List.mem_toFinset]
      refine ⟨List.mem_toFinset.mp hMmem, fun D hD hMD ↦ ?_⟩
      have hle2 := hsub_len (hdesc.subs_sorted M (List.mem_toFinset.mp hMmem))
        (hdesc.subs_sorted D hD) hMD
      exact (hle2.2 (le_antisymm hle2.1 (hMmax D (Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr hD, fun u hu ↦ hMD u (hEM u hu)⟩)))).symm
    have hmax_sep : ∀ M₁ ∈ maxSubs, ∀ M₂ ∈ maxSubs, M₁ ≠ M₂ →
        ∀ u v : Fin desc.1, u.1 ∈ M₁ → v.1 ∈ M₂ → 2 * l ≤ (pieceGraph Δ desc).dist u v := by
      intro M₁ hM₁ M₂ hM₂ hne
      obtain ⟨h1d, h1m⟩ := hmax_mem M₁ hM₁; obtain ⟨h2d, h2m⟩ := hmax_mem M₂ hM₂
      rcases hdesc.subs_sep M₁ h1d M₂ h2d with h12 | h21 | hdist
      · exact False.elim (hne (h1m M₂ h2d h12).symm)
      · exact False.elim (hne (h2m M₁ h1d h21))
      · exact hdist
    have hspec_sub := fun D hD ↦
      ih D.length (hdk ▸ hdesc.subs_strict D hD) (restrictDesc_validToastPiece hdesc hD) rfl
    let eM : maxSubs ≃ Fin maxSubs.card := maxSubs.equivFin
    let Dfin : Fin maxSubs.card → Finset (Fin desc.1) := fun a ↦ idxFinset desc.1 (eM.symm a).1
    have hcol_lt : ∀ D ∈ desc.2.2, ∀ j < D.length, ∀ p < Δ,
        getNat (solvePiece Δ m vL eL (restrictDesc Δ desc D)) (j * Δ + p) < m :=
      fun D hD j hj p hp ↦ by
        obtain ⟨hlenD, hltD, _⟩ := hspec_sub D hD
        exact hltD _ (getNat_mem_of_lt (by rw [hlenD]; change j * Δ + p < D.length * Δ; nlinarith))
    let f₀ : Fin desc.1 → Fin Δ → Λ := fun u p ↦
      if hu : ∃ M ∈ maxSubs, u.1 ∈ M then
        let M := Classical.choose hu; have hMspec := Classical.choose_spec hu
        have hexj : ∃ j < M.length, getNat M j = u.1 :=
          let ⟨j, hj, heq⟩ := List.getElem_of_mem hMspec.2
          ⟨j, hj, (getNat_eq_getElem hj).trans heq⟩
        eΛ.symm ⟨getNat (solvePiece Δ m vL eL (restrictDesc Δ desc M))
          (Classical.choose hexj * Δ + p.1),
          hcol_lt M (hmax_mem M hMspec.1).1 _ (Classical.choose_spec hexj).1 p.1 p.2⟩
      else eΛ.symm ⟨0, hm_pos⟩
    have hf₀_eq : ∀ M (hM : M ∈ maxSubs), ∀ j (hj : j < M.length) (p : Fin Δ),
        f₀ ⟨getNat M j, hdesc.subs_lt M (hmax_mem M hM).1 _ (getNat_mem_of_lt hj)⟩ p =
          eΛ.symm ⟨getNat (solvePiece Δ m vL eL (restrictDesc Δ desc M)) (j * Δ + p.1),
            hcol_lt M (hmax_mem M hM).1 j hj p.1 p.2⟩ := by
      intro M hM j hj p; have hu : ∃ M' ∈ maxSubs, getNat M j ∈ M' := ⟨M, hM, getNat_mem_of_lt hj⟩
      have hMeq : Classical.choose hu = M := by
        by_contra hne
        have hsep := hmax_sep _ (Classical.choose_spec hu).1 M hM hne
          ⟨getNat M j, hdesc.subs_lt M (hmax_mem M hM).1 _ (getNat_mem_of_lt hj)⟩
          ⟨getNat M j, hdesc.subs_lt M (hmax_mem M hM).1 _ (getNat_mem_of_lt hj)⟩
          (Classical.choose_spec hu).2 (getNat_mem_of_lt hj)
        have hl1 : 1 ≤ l := ((isLFullSet_iff hΔ P l V').mp hV').1; simp at hsep; omega
      simp only [f₀, hu, ↓reduceDIte]; congr 1; apply Fin.ext; generalize_proofs hexj _
      have hj_eq : Classical.choose hexj = j := getNat_injective_of_pairwise
        (hdesc.subs_sorted M (hmax_mem M hM).1) ((show (Classical.choose hu).length = M.length by
          rw [hMeq]) ▸ (Classical.choose_spec hexj).1) hj
        (by simpa [hMeq] using (Classical.choose_spec hexj).2)
      dsimp only; rw [show solvePiece Δ m vL eL (restrictDesc Δ desc (Classical.choose hu)) =
        solvePiece Δ m vL eL (restrictDesc Δ desc M) by rw [hMeq], hj_eq]
    have hDfin_valid : ∀ a : Fin maxSubs.card, IsPartialValid P V' hdesc (Dfin a) f₀ := by
      intro a; set M := (eM.symm a).1; have hM := (eM.symm a).2
      have hMd := (hmax_mem M hM).1; have hMs := hdesc.subs_sorted M hMd
      obtain ⟨_, _, ⟨_, hVM, hEM⟩, _⟩ := hspec_sub M hMd
      refine ⟨fun u hu ↦ ?_, fun u hu v hv p q hpq ↦ ?_⟩
      · obtain ⟨j, hj, heq⟩ := List.getElem_of_mem (by simpa [Dfin, idxFinset] using hu)
        rw [show u = ⟨getNat M j, hdesc.subs_lt M hMd _ (getNat_mem_of_lt hj)⟩ from
          Fin.ext ((getNat_eq_getElem hj).trans heq).symm]
        convert hVM ⟨j, hj⟩ using 2; exact hf₀_eq M hM j hj _
      · obtain ⟨iu, hiu, hequ⟩ := List.getElem_of_mem (by simpa [Dfin, idxFinset] using hu)
        obtain ⟨iv, hiv, heqv⟩ := List.getElem_of_mem (by simpa [Dfin, idxFinset] using hv)
        rw [show u = ⟨getNat M iu, hdesc.subs_lt M hMd _ (getNat_mem_of_lt hiu)⟩ from
            Fin.ext ((getNat_eq_getElem hiu).trans hequ).symm,
          show v = ⟨getNat M iv, hdesc.subs_lt M hMd _ (getNat_mem_of_lt hiv)⟩ from
            Fin.ext ((getNat_eq_getElem hiv).trans heqv).symm] at hpq ⊢
        rw [hf₀_eq M hM iu hiu p, hf₀_eq M hM iv hiv q]
        exact hEM ⟨iu, hiu⟩ ⟨iv, hiv⟩ p q ((getPort_restrictDesc_iff hMs hiu p.2).mpr ⟨hiv, hpq⟩)
    obtain ⟨f, hf_ext, hf_val⟩ := exists_valid_coloring_extending_maximal hΔ hV'ne hV' hdesc Dfin
      (fun a ↦ hdesc.subs_connected _ (hmax_mem _ (eM.symm a).2).1)
      (fun a b hab x hx y hy ↦ hmax_sep _ (eM.symm a).2 _ (eM.symm b).2
        (fun h ↦ hab (eM.symm.injective (Subtype.ext h))) x y
        (by simpa [Dfin, idxFinset] using hx) (by simpa [Dfin, idxFinset] using hy)) f₀ hDfin_valid
    let col_w : List ℕ := (List.range (desc.1 * Δ)).map fun t ↦
      if ht : t < desc.1 * Δ then (eΛ (f ⟨t / Δ, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
        ⟨t % Δ, Nat.mod_lt t (by omega)⟩)).1 else 0
    have hcol_w_get : ∀ (u : Fin desc.1) (p : Fin Δ),
        getNat col_w (u.1 * Δ + p.1) = (eΛ (f u p)).1 := fun u p ↦ by
      have hidx : u.1 * Δ + p.1 < desc.1 * Δ := by nlinarith [u.2, p.2]
      rw [getNat_eq_getElem (by simp [col_w, hidx])]
      simp only [col_w, List.getElem_map, List.getElem_range, hidx, ↓reduceDIte]
      exact congrArg (fun x ↦ (eΛ x).1) (congrArg₂ f
        (Fin.ext (by dsimp only; rw [Nat.mul_comm u.1 Δ, Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt p.2, Nat.add_zero]))
        (Fin.ext (by dsimp only; rw [Nat.mul_comm u.1 Δ, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2])))
    have hcol_w_mem : col_w ∈ allTuples m ((List.range desc.1).length * Δ) := by
      rw [mem_allTuples, List.length_range]; refine ⟨by simp [col_w], fun x hx ↦ ?_⟩
      simp only [col_w, List.mem_map, List.mem_range] at hx
      obtain ⟨t, ht, rfl⟩ := hx; simp only [ht, ↓reduceDIte]; exact (eΛ _).2
    have hcol_w_ok : (vertsOk Δ vL (List.range desc.1).length col_w &&
        edgesOk Δ eL desc.2.1 (List.range desc.1) col_w &&
        agreesTable Δ (pieceTablePrefix Δ m vL eL desc desc.1)
          (List.range desc.1) col_w) = true := by
      rw [Bool.and_eq_true, Bool.and_eq_true]; refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [List.length_range, vertsOk_iff]
        refine ⟨fun u p ↦ by rw [hcol_w_get]; exact (eΛ _).2, fun u ↦ ?_⟩
        convert hf_val.1 u (Finset.mem_univ u) using 2; simp [hcol_w_get]
      · rw [edgesOk_iff]; intro i p v q hgp j hj
        have hi : i.1 < desc.1 := by simpa only [List.length_range] using i.2
        have hj' : j.1 < desc.1 := by simpa only [List.length_range] using j.2
        rw [getNat_range hi] at hgp; rw [getNat_range hj'] at hj; subst hj
        have hq := (hdesc.port_bounds i.1 hi p.1 p.2 j.1 q hgp).2.1
        refine ⟨by rw [hcol_w_get ⟨i.1, hi⟩ p]; exact (eΛ _).2,
          by rw [hcol_w_get ⟨j.1, hj'⟩ ⟨q, hq⟩]; exact (eΛ _).2, ?_⟩
        convert hf_val.2 ⟨i.1, hi⟩ (Finset.mem_univ _) ⟨j.1, hj'⟩ (Finset.mem_univ _)
          p ⟨q, hq⟩ hgp using 1
        simp [hcol_w_get ⟨i.1, hi⟩ p, hcol_w_get ⟨j.1, hj'⟩ ⟨q, hq⟩]
      · rw [agreesTable_iff]; intro entry hentry _ _ j hj i hi heq p hp
        obtain ⟨hmem_sub, hlt_k, hcol_eq⟩ := pieceTablePrefix_mem_iff.mp hentry
        have hE : entry.1 ∈ desc.2.2 := (by simpa using hmem_sub : _ ∨ _).elim id
          fun h ↦ by rw [h, List.length_range] at hlt_k; omega
        have hEs := hdesc.subs_sorted entry.1 hE; have hi' : i < desc.1 := by simpa using hi
        rw [getNat_range hi'] at heq; subst heq; obtain ⟨M, hM, hEM⟩ := hex_max entry.1 hE
        have hMd := (hmax_mem M hM).1; have hMs := hdesc.subs_sorted M hMd
        rw [hcol_w_get ⟨getNat entry.1 j, hi'⟩ ⟨p, hp⟩, hcol_eq,
          solveSubset_eq_solvePiece_restrict _ hdesc entry.1 hE rfl]
        have hf_M : ∀ j' (hj' : j' < M.length),
            (eΛ (f ⟨getNat M j', hdesc.subs_lt M hMd _ (getNat_mem_of_lt hj')⟩ ⟨p, hp⟩)).1 =
              getNat (solvePiece Δ m vL eL (restrictDesc Δ desc M)) (j' * Δ + p) := fun j' hj' ↦ by
          rw [hf_ext (eM ⟨M, hM⟩) ⟨getNat M j', hdesc.subs_lt M hMd _ (getNat_mem_of_lt hj')⟩
            (by simp [Dfin, idxFinset, getNat_mem_of_lt hj']), hf₀_eq M hM j' hj' ⟨p, hp⟩]; simp
        by_cases hEq : entry.1 = M
        · subst hEq; exact hf_M j hj
        · have hleM := hsub_len hEs hMs hEM
          have hltM : entry.1.length < M.length := lt_of_le_of_ne hleM.1 fun h ↦ hEq (hleM.2 h)
          have hre_mem : reindexSub M entry.1 ∈ (restrictDesc Δ desc M).2.2 :=
            mem_restrictDesc_subs.mpr ⟨entry.1, hE, hltM, hEM, rfl⟩
          have hj_re : j < (reindexSub M entry.1).length := by rwa [length_reindexSub hMs hEs hEM]
          have hag := (hspec_sub M hMd).2.2.2 _ hre_mem j hj_re p hp
          rw [restrictDesc_restrictDesc hdesc hMd hE hltM hEM] at hag
          rw [← hag, ← hf_M (getNat (reindexSub M entry.1) j)
            (mem_reindexSub.mp (getNat_mem_of_lt hj_re)).1]
          congr 3; exact Fin.ext (getNat_reindexSub hMs hEs hEM hj).symm
    have hsol_eq := solvePiece_eq_solveSubset (Δ := Δ) (m := m) (vL := vL) (eL := eL) (desc := desc)
    simp only [solveSubset] at hsol_eq
    cases hfind : (allTuples m ((List.range desc.1).length * Δ)).find? (fun col ↦
        vertsOk Δ vL (List.range desc.1).length col && edgesOk Δ eL desc.2.1 (List.range desc.1) col
          && agreesTable Δ (pieceTablePrefix Δ m vL eL desc desc.1) (List.range desc.1) col) with
    | none => exact False.elim (List.find?_eq_none.mp hfind col_w hcol_w_mem hcol_w_ok)
    | some col =>
      obtain ⟨hlen, hlt⟩ := mem_allTuples.mp (List.mem_of_find?_eq_some hfind)
      rw [List.length_range] at hlen; have hok := List.find?_some hfind
      rw [Bool.and_eq_true, Bool.and_eq_true, List.length_range] at hok
      obtain ⟨⟨hvok, heok⟩, haok⟩ := hok; obtain ⟨hlt_fn, hV⟩ := (vertsOk_iff eΛ V').mp hvok
      rw [edgesOk_iff] at heok; rw [agreesTable_iff] at haok
      dsimp only; rw [show solvePiece Δ m vL eL desc = col by rw [hsol_eq, hfind]; rfl]
      refine ⟨hlen, hlt, ⟨hlt_fn, hV, fun u v p q hgp ↦ (heok ⟨u.1, by simp [u.2]⟩ p v.1 q.1
        (by rwa [getNat_range u.2]) ⟨v.1, by simp [v.2]⟩ (getNat_range v.2)).2.2⟩,
        fun D hD j hj p hp ↦ ?_⟩
      have hDj_lt := hdesc.subs_lt D hD _ (getNat_mem_of_lt hj)
      exact haok (D, solvePiece Δ m vL eL (restrictDesc Δ desc D))
        (pieceTablePrefix_mem_iff.mpr ⟨List.mem_append_left _ hD, hdesc.subs_strict D hD,
          (solveSubset_eq_solvePiece_restrict _ hdesc D hD rfl).symm⟩)
        (by simpa using hdesc.subs_strict D hD)
        (fun u hu ↦ List.mem_range.mpr (hdesc.subs_lt D hD u hu))
        j hj (getNat D j) (by simpa using hDj_lt) (getNat_range hDj_lt) p hp
end Papers.arxiv_2208_06689
