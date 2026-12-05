module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos M. Cardoso, Inês Serôdio Costa,
   Rui Duarte, "Sharp bounds on the least eigenvalue of a graph determined from edge clique
   partitions", arXiv:2201.01224, https://arxiv.org/abs/2201.01224, DOI:
   https://doi.org/10.1007/s10801-023-01247-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Chessboard.QueenLines
public import Papers.arxiv_2201_01224.TightECPBounds

/-!
# Edge Clique Partition and Least Eigenvalue `-4` of the `n`-Queens' Graph

Sections 4.1–4.2 (`main.tex:334-408`, Table 1 `main.tex:428-439`) of `arXiv:2201.01224`:
for `n ≥ 4`, the `n`-Queens' graph has least eigenvalue `-4` and its `-4`-eigenspace is
characterized by the `6n - 2` linear line-sum and corner equations (`Theorem 4.1`,
`Corollary 4.2`) on `queenGraph (squareBoard n)` and `queenGraphFin n` (standard Lean axioms).
Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2201_01224

open Finset SimpleGraph Combinatorics.Chessboard

/-! ### 1. Queen Line Cliques and Edge Clique Partition on `squareBoard n` -/

/-- Squares on `squareBoard n` in column `a` (`v.1.1 = a`). -/
def queensColFinset (n : ℕ) (a : ℤ) : Finset (squareBoard n) :=
  Finset.univ.filter fun v ↦ v.1.1 = a
/-- Squares on `squareBoard n` in row `b` (`v.1.2 = b`). -/
def queensRowFinset (n : ℕ) (b : ℤ) : Finset (squareBoard n) :=
  Finset.univ.filter fun v ↦ v.1.2 = b
/-- Squares on `squareBoard n` on diagonal `c` (`v.1.1 - v.1.2 = c`). -/
def queensDiagFinset (n : ℕ) (c : ℤ) : Finset (squareBoard n) :=
  Finset.univ.filter fun v ↦ v.1.1 - v.1.2 = c
/-- Squares on `squareBoard n` on antidiagonal `d` (`v.1.1 + v.1.2 = d`). -/
def queensAntidiagFinset (n : ℕ) (d : ℤ) : Finset (squareBoard n) :=
  Finset.univ.filter fun v ↦ v.1.1 + v.1.2 = d

theorem queensColFinset_def (n : ℕ) (a : ℤ) :
    queensColFinset n a = Finset.univ.filter fun v ↦ v.1.1 = a := by rfl
theorem queensRowFinset_def (n : ℕ) (b : ℤ) :
    queensRowFinset n b = Finset.univ.filter fun v ↦ v.1.2 = b := by rfl
theorem queensDiagFinset_def (n : ℕ) (c : ℤ) :
    queensDiagFinset n c = Finset.univ.filter fun v ↦ v.1.1 - v.1.2 = c := by rfl
theorem queensAntidiagFinset_def (n : ℕ) (d : ℤ) :
    queensAntidiagFinset n d = Finset.univ.filter fun v ↦ v.1.1 + v.1.2 = d := by rfl

@[simp, grind =] theorem mem_queensColFinset {n : ℕ} {a : ℤ} {v : squareBoard n} :
    v ∈ queensColFinset n a ↔ v.1.1 = a := by simp [queensColFinset_def]
@[simp, grind =] theorem mem_queensRowFinset {n : ℕ} {b : ℤ} {v : squareBoard n} :
    v ∈ queensRowFinset n b ↔ v.1.2 = b := by simp [queensRowFinset_def]
@[simp, grind =] theorem mem_queensDiagFinset {n : ℕ} {c : ℤ} {v : squareBoard n} :
    v ∈ queensDiagFinset n c ↔ v.1.1 - v.1.2 = c := by simp [queensDiagFinset_def]
@[simp, grind =] theorem mem_queensAntidiagFinset {n : ℕ} {d : ℤ} {v : squareBoard n} :
    v ∈ queensAntidiagFinset n d ↔ v.1.1 + v.1.2 = d := by simp [queensAntidiagFinset_def]

theorem isClique_queensColFinset (n : ℕ) (a : ℤ) :
    (queenGraph (squareBoard n)).IsClique (queensColFinset n a : Set (squareBoard n)) :=
  (by ext v; simp : (queensColFinset n a : Set (squareBoard n)) = boardCol (squareBoard n) a) ▸
    isClique_boardCol _ a
theorem isClique_queensRowFinset (n : ℕ) (b : ℤ) :
    (queenGraph (squareBoard n)).IsClique (queensRowFinset n b : Set (squareBoard n)) :=
  (by ext v; simp : (queensRowFinset n b : Set (squareBoard n)) = boardRow (squareBoard n) b) ▸
    isClique_boardRow _ b
theorem isClique_queensDiagFinset (n : ℕ) (c : ℤ) :
    (queenGraph (squareBoard n)).IsClique (queensDiagFinset n c : Set (squareBoard n)) :=
  (by ext v; simp : (queensDiagFinset n c : Set (squareBoard n)) = boardDiag (squareBoard n) c) ▸
    isClique_boardDiag _ c
theorem isClique_queensAntidiagFinset (n : ℕ) (d : ℤ) :
    (queenGraph (squareBoard n)).IsClique (queensAntidiagFinset n d : Set (squareBoard n)) :=
  (by ext v; simp : (queensAntidiagFinset n d : Set (squareBoard n)) =
    boardAntidiag (squareBoard n) d) ▸ isClique_boardAntidiag _ d

private lemma two_le_of_coords {n : ℕ} {S : Finset (squareBoard n)} {p q : ℤ × ℤ}
    (hp : 1 ≤ p.1 ∧ p.1 ≤ n ∧ 1 ≤ p.2 ∧ p.2 ≤ n)
    (hq : 1 ≤ q.1 ∧ q.1 ≤ n ∧ 1 ≤ q.2 ∧ q.2 ≤ n) (hpq : p ≠ q)
    (hpS : (⟨p, mem_squareBoard_iff.mpr hp⟩ : squareBoard n) ∈ S)
    (hqS : (⟨q, mem_squareBoard_iff.mpr hq⟩ : squareBoard n) ∈ S) : 2 ≤ S.card :=
  Finset.one_lt_card.mpr ⟨_, hpS, _, hqS, fun h ↦ hpq (congrArg Subtype.val h)⟩

theorem two_le_card_queensColFinset {n : ℕ} (hn : 2 ≤ n) {a : ℤ}
    (ha : a ∈ Finset.Icc (1 : ℤ) n) : 2 ≤ (queensColFinset n a).card := by
  rw [Finset.mem_Icc] at ha; exact two_le_of_coords (p := (a, 1)) (q := (a, 2))
    (by omega) (by omega) (by simp) (by simp) (by simp)
theorem two_le_card_queensRowFinset {n : ℕ} (hn : 2 ≤ n) {b : ℤ}
    (hb : b ∈ Finset.Icc (1 : ℤ) n) : 2 ≤ (queensRowFinset n b).card := by
  rw [Finset.mem_Icc] at hb; exact two_le_of_coords (p := (1, b)) (q := (2, b))
    (by omega) (by omega) (by simp) (by simp) (by simp)
theorem two_le_card_queensDiagFinset {n : ℕ} (hn : 2 ≤ n) {c : ℤ}
    (hc : c ∈ Finset.Icc (2 - (n : ℤ)) ((n : ℤ) - 2)) : 2 ≤ (queensDiagFinset n c).card := by
  rw [Finset.mem_Icc] at hc; rcases le_or_gt 0 c with _ | _
  · exact two_le_of_coords (p := (1 + c, 1)) (q := (2 + c, 2))
      (by omega) (by omega) (by simp) (by simp) (by simp)
  · exact two_le_of_coords (p := (1, 1 - c)) (q := (2, 2 - c))
      (by omega) (by omega) (by simp) (by simp) (by simp)
theorem two_le_card_queensAntidiagFinset {n : ℕ} (hn : 2 ≤ n) {d : ℤ}
    (hd : d ∈ Finset.Icc (3 : ℤ) (2 * (n : ℤ) - 1)) : 2 ≤ (queensAntidiagFinset n d).card := by
  rw [Finset.mem_Icc] at hd; rcases le_or_gt d ((n : ℤ) + 1) with _ | _
  · exact two_le_of_coords (p := (1, d - 1)) (q := (2, d - 2))
      (by omega) (by omega) (by simp) (by simp) (by simp)
  · exact two_le_of_coords (p := (n, d - n)) (q := (n - 1, d - (n - 1)))
      (by omega) (by omega) (fun h ↦ by simp [Prod.ext_iff] at h; omega) (by simp) (by simp)

private def qLine (n : ℕ) : Fin 4 → ℤ → Finset (squareBoard n)
  | 0, k => queensColFinset n k | 1, k => queensRowFinset n k
  | 2, k => queensDiagFinset n k | 3, k => queensAntidiagFinset n k

private lemma card_inter_qLine_lt_le_one (n : ℕ) {i j : Fin 4} (hij : i < j) (a b : ℤ) :
    #(qLine n i a ∩ qLine n j b) ≤ 1 := by
  refine Finset.card_le_one.mpr fun u hu w hw ↦ ?_; rw [Finset.mem_inter] at hu hw
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp only [qLine, mem_queensColFinset, mem_queensRowFinset, mem_queensDiagFinset,
      mem_queensAntidiagFinset] at hu hw
  all_goals
    have h1 := hw.1.trans hu.1.symm; have h2 := hw.2.trans hu.2.symm
    first
    | exact ((boardCol_inter_boardRow_eq_singleton _ u).subset ⟨h1, h2⟩).symm
    | exact ((boardCol_inter_boardDiag_eq_singleton _ u).subset ⟨h1, h2⟩).symm
    | exact ((boardCol_inter_boardAntidiag_eq_singleton _ u).subset ⟨h1, h2⟩).symm
    | exact ((boardRow_inter_boardDiag_eq_singleton _ u).subset ⟨h1, h2⟩).symm
    | exact ((boardRow_inter_boardAntidiag_eq_singleton _ u).subset ⟨h1, h2⟩).symm
    | exact ((boardDiag_inter_boardAntidiag_eq_singleton _ u).subset ⟨h1, h2⟩).symm

private lemma card_inter_qLine_ne_le_one {n : ℕ} {i j : Fin 4} {a b : ℤ}
    (hne : qLine n i a ≠ qLine n j b) : #(qLine n i a ∩ qLine n j b) ≤ 1 := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact card_inter_qLine_lt_le_one n hij a b
  · refine Finset.card_le_one.mpr fun _ hu _ _ ↦ ?_; rw [Finset.mem_inter] at hu
    have hEq : a = b := by
      fin_cases i <;>
        simp only [qLine, mem_queensColFinset, mem_queensRowFinset,
          mem_queensDiagFinset, mem_queensAntidiagFinset] at hu <;>
        exact hu.1.symm.trans hu.2
    exact absurd hEq (fun e ↦ hne (congrArg (qLine n _) e))
  · rw [Finset.inter_comm]; exact card_inter_qLine_lt_le_one n hij b a

/-- The `6n - 6` (for `2 ≤ n`) line cliques decomposing `queenGraph (squareBoard n)`. -/
def queensSquareCliqueDecomp (n : ℕ) : Finset (Finset (squareBoard n)) :=
  (Finset.Icc (1 : ℤ) n).image (queensColFinset n) ∪
    (Finset.Icc (1 : ℤ) n).image (queensRowFinset n) ∪
    (Finset.Icc (2 - (n : ℤ)) ((n : ℤ) - 2)).image (queensDiagFinset n) ∪
    (Finset.Icc (3 : ℤ) (2 * (n : ℤ) - 1)).image (queensAntidiagFinset n)

theorem queensSquareCliqueDecomp_def (n : ℕ) :
    queensSquareCliqueDecomp n =
      (Finset.Icc (1 : ℤ) n).image (queensColFinset n) ∪
        (Finset.Icc (1 : ℤ) n).image (queensRowFinset n) ∪
        (Finset.Icc (2 - (n : ℤ)) ((n : ℤ) - 2)).image (queensDiagFinset n) ∪
        (Finset.Icc (3 : ℤ) (2 * (n : ℤ) - 1)).image (queensAntidiagFinset n) := by rfl

@[simp] theorem mem_queensSquareCliqueDecomp {n : ℕ} {K : Finset (squareBoard n)} :
    K ∈ queensSquareCliqueDecomp n ↔
      (∃ a ∈ Finset.Icc (1 : ℤ) n, queensColFinset n a = K) ∨
      (∃ b ∈ Finset.Icc (1 : ℤ) n, queensRowFinset n b = K) ∨
      (∃ c ∈ Finset.Icc (2 - (n : ℤ)) ((n : ℤ) - 2), queensDiagFinset n c = K) ∨
      (∃ d ∈ Finset.Icc (3 : ℤ) (2 * (n : ℤ) - 1), queensAntidiagFinset n d = K) := by
  simp [queensSquareCliqueDecomp_def]

/-- For `2 ≤ n`, `queensSquareCliqueDecomp n` is an edge-disjoint clique decomposition of
`queenGraph (squareBoard n)`. -/
theorem isEdgeDisjointCliqueDecomp_queensSquareCliqueDecomp {n : ℕ} (hn : 2 ≤ n) :
    (queenGraph (squareBoard n)).IsEdgeDisjointCliqueDecomp (queensSquareCliqueDecomp n) := by
  rw [isEdgeDisjointCliqueDecomp_def]
  refine ⟨fun K hK ↦ ?_, fun K₁ h₁ K₂ h₂ hne ↦ ?_, fun {u v} huv ↦ ?_⟩
  · rcases mem_queensSquareCliqueDecomp.mp hK with
      ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩ | ⟨d, hd, rfl⟩
    exacts [⟨isClique_queensColFinset n a, two_le_card_queensColFinset hn ha⟩,
      ⟨isClique_queensRowFinset n b, two_le_card_queensRowFinset hn hb⟩,
      ⟨isClique_queensDiagFinset n c, two_le_card_queensDiagFinset hn hc⟩,
      ⟨isClique_queensAntidiagFinset n d, two_le_card_queensAntidiagFinset hn hd⟩]
  · have hq : ∀ {K}, K ∈ queensSquareCliqueDecomp n → ∃ i k, qLine n i k = K := fun hK ↦ by
      rcases mem_queensSquareCliqueDecomp.mp hK with
        ⟨a, _, rfl⟩ | ⟨b, _, rfl⟩ | ⟨c, _, rfl⟩ | ⟨d, _, rfl⟩
      exacts [⟨0, a, rfl⟩, ⟨1, b, rfl⟩, ⟨2, c, rfl⟩, ⟨3, d, rfl⟩]
    obtain ⟨i, a, rfl⟩ := hq h₁; obtain ⟨j, b, rfl⟩ := hq h₂; exact card_inter_qLine_ne_le_one hne
  · rw [queenGraph_adj, queenAdj_iff_sub_or_add] at huv
    have hu := mem_squareBoard_iff.mp u.2; have hv := mem_squareBoard_iff.mp v.2
    rcases huv with ⟨hne, h1 | h2 | h3 | h4⟩
    · exact ⟨queensColFinset n u.1.1, mem_queensSquareCliqueDecomp.mpr
        (.inl ⟨_, Finset.mem_Icc.mpr ⟨hu.1, hu.2.1⟩, rfl⟩), by simp, by simp [h1]⟩
    · exact ⟨queensRowFinset n u.1.2, mem_queensSquareCliqueDecomp.mpr
        (.inr (.inl ⟨_, Finset.mem_Icc.mpr ⟨hu.2.2.1, hu.2.2.2⟩, rfl⟩)), by simp, by simp [h2]⟩
    · refine ⟨queensDiagFinset n (u.1.1 - u.1.2), mem_queensSquareCliqueDecomp.mpr
        (.inr (.inr (.inl ⟨_, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩))), by simp, by simp [h3]⟩
      all_goals by_contra!; exact hne (Prod.ext (by omega) (by omega))
    · refine ⟨queensAntidiagFinset n (u.1.1 + u.1.2), mem_queensSquareCliqueDecomp.mpr
        (.inr (.inr (.inr ⟨_, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩))), by simp, by simp [h4]⟩
      all_goals by_contra!; exact hne (Prod.ext (by omega) (by omega))

/-- The canonical edge clique partition `queensSquareECP n` of `queenGraph (squareBoard n)`. -/
def queensSquareECP (n : ℕ) : Finset (Finset (Sym2 (squareBoard n))) :=
  (queensSquareCliqueDecomp n).image cliqueEdgeFinset

theorem queensSquareECP_def (n : ℕ) :
    queensSquareECP n = (queensSquareCliqueDecomp n).image cliqueEdgeFinset := by rfl
@[simp] theorem mem_queensSquareECP {n : ℕ} {E' : Finset (Sym2 (squareBoard n))} :
    E' ∈ queensSquareECP n ↔ ∃ K ∈ queensSquareCliqueDecomp n, cliqueEdgeFinset K = E' := by
  rw [queensSquareECP_def, Finset.mem_image]

/-- For `2 ≤ n`, `queensSquareECP n` is an ECP of `queenGraph (squareBoard n)`. -/
theorem isEdgeCliquePartition_queensSquareECP {n : ℕ} (hn : 2 ≤ n) :
    IsEdgeCliquePartition (queenGraph (squareBoard n)) (queensSquareECP n) :=
  isEdgeCliquePartition_image_cliqueEdgeFinset
    (isEdgeDisjointCliqueDecomp_queensSquareCliqueDecomp hn)

/-! ### 2. Clique Degrees and Linear Equivalence for the `-4`-Eigenspace -/

/-- `ecpCliqueDegree (C.image cliqueEdgeFinset) v = #(C.filter fun K ↦ v ∈ K)`. -/
theorem ecpCliqueDegree_image_cliqueEdgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C : Finset (Finset V)} (hC : G.IsEdgeDisjointCliqueDecomp C) (v : V) :
    ecpCliqueDegree (C.image cliqueEdgeFinset) v = #(C.filter fun K ↦ v ∈ K) := by
  rw [ecpCliqueDegree_def]; refine (Finset.card_bij (fun K _ ↦ cliqueEdgeFinset K) ?_ ?_ ?_).symm
  · intro K hK; rw [Finset.mem_filter] at hK ⊢
    exact ⟨Finset.mem_image_of_mem _ hK.1,
      by rw [edgeEndVerts_cliqueEdgeFinset (hC.two_le_card hK.1)]; exact hK.2⟩
  · intro K₁ h₁ K₂ h₂ hEq; rw [Finset.mem_filter] at h₁ h₂
    rw [← edgeEndVerts_cliqueEdgeFinset (hC.two_le_card h₁.1), hEq,
      edgeEndVerts_cliqueEdgeFinset (hC.two_le_card h₂.1)]
  · intro E' hE'; rw [Finset.mem_filter, Finset.mem_image] at hE'
    rcases hE' with ⟨⟨K, hKC, rfl⟩, hv⟩
    exact ⟨K, Finset.mem_filter.mpr ⟨hKC,
      by rwa [edgeEndVerts_cliqueEdgeFinset (hC.two_le_card hKC)] at hv⟩, rfl⟩

/-- Zero clique sums over `C.image cliqueEdgeFinset` equal zero sums over all `K ∈ C`. -/
theorem forall_mem_image_cliqueEdgeFinset_sum_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {C : Finset (Finset V)} (hC : G.IsEdgeDisjointCliqueDecomp C)
    (X : V → ℝ) : (∀ E' ∈ C.image cliqueEdgeFinset, ∑ j ∈ edgeEndVerts E', X j = 0) ↔
      ∀ K ∈ C, ∑ j ∈ K, X j = 0 := by
  simp only [Finset.mem_image, forall_exists_index, and_imp]
  refine ⟨fun h K hKC ↦ ?_, fun h _ K hKC hEq ↦ ?_⟩
  · simpa [edgeEndVerts_cliqueEdgeFinset (hC.two_le_card hKC)] using h _ K hKC rfl
  · rw [← hEq, edgeEndVerts_cliqueEdgeFinset (hC.two_le_card hKC)]; exact h K hKC

private lemma disjoint_image_qLine {n : ℕ} (i j : Fin 4) (hij : i < j) {s t : Finset ℤ}
    (hs : ∀ a ∈ s, 2 ≤ (qLine n i a).card) :
    Disjoint (s.image (qLine n i)) (t.image (qLine n j)) :=
  Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    rcases Finset.mem_image.mp h₁ with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨b, _, hEq⟩
    have h1 := card_inter_qLine_lt_le_one n hij a b
    rw [hEq, Finset.inter_self] at h1; have h2 := hs a ha; omega

private lemma card_filter_union_four {α : Type*} [DecidableEq α] (A B C D : Finset α)
    (p : α → Prop) [DecidablePred p] (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hAD : Disjoint A D) (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D) :
    #((A ∪ B ∪ C ∪ D).filter p) =
      #(A.filter p) + #(B.filter p) + #(C.filter p) + #(D.filter p) := by
  simp only [Finset.filter_union]
  have hf {X Y : Finset α} (h : Disjoint X Y) : Disjoint (X.filter p) (Y.filter p) :=
    h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hf hAD, hf hBD⟩, hf hCD⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hf hAC, hf hBC⟩),
      Finset.card_union_of_disjoint (hf hAB)]

private lemma card_filter_image_eq_ite {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → Finset β) (v : β) (a : α) (hmem : ∀ x, v ∈ f x ↔ x = a) :
    #((s.image f).filter (v ∈ ·)) = if a ∈ s then 1 else 0 := by
  by_cases ha : a ∈ s <;> simp only [ha, ↓reduceIte]
  · convert Finset.card_singleton (f a); ext K
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
    exact ⟨fun ⟨⟨x, _, hK⟩, hv⟩ ↦ hK ▸ ((hmem x).mp (hK ▸ hv)).symm ▸ rfl,
      fun hK ↦ ⟨⟨a, ha, hK.symm⟩, hK ▸ (hmem a).mpr rfl⟩⟩
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro _ hK
    simp only [Finset.mem_filter, Finset.mem_image] at hK
    rcases hK with ⟨⟨x, hx, hK⟩, hv⟩; exact ha ((hmem x).mp (hK ▸ hv) ▸ hx)

/-- Exact vertex clique degrees of `queensSquareECP n` (`2 ≤ n`): `3` at corners, `4`
elsewhere. -/
theorem ecpCliqueDegree_queensSquareECP {n : ℕ} (hn : 2 ≤ n) (v : squareBoard n) :
    ecpCliqueDegree (queensSquareECP n) v =
      if (v.1.1 = 1 ∨ v.1.1 = n) ∧ (v.1.2 = 1 ∨ v.1.2 = n) then 3 else 4 := by
  rw [queensSquareECP_def, ecpCliqueDegree_image_cliqueEdgeFinset
    (isEdgeDisjointCliqueDecomp_queensSquareCliqueDecomp hn), queensSquareCliqueDecomp_def]
  change #(((Finset.Icc (1 : ℤ) n).image (qLine n 0) ∪
      (Finset.Icc (1 : ℤ) n).image (qLine n 1) ∪
      (Finset.Icc (2 - (n : ℤ)) ((n : ℤ) - 2)).image (qLine n 2) ∪
      (Finset.Icc (3 : ℤ) (2 * (n : ℤ) - 1)).image (qLine n 3)).filter (v ∈ ·)) = _
  rw [card_filter_union_four _ _ _ _ (v ∈ ·)
      (disjoint_image_qLine 0 1 (by decide) (fun _ ↦ two_le_card_queensColFinset hn))
      (disjoint_image_qLine 0 2 (by decide) (fun _ ↦ two_le_card_queensColFinset hn))
      (disjoint_image_qLine 0 3 (by decide) (fun _ ↦ two_le_card_queensColFinset hn))
      (disjoint_image_qLine 1 2 (by decide) (fun _ ↦ two_le_card_queensRowFinset hn))
      (disjoint_image_qLine 1 3 (by decide) (fun _ ↦ two_le_card_queensRowFinset hn))
      (disjoint_image_qLine 2 3 (by decide) (fun _ ↦ two_le_card_queensDiagFinset hn)),
    card_filter_image_eq_ite _ _ v v.1.1 fun _ ↦ by simp [qLine, eq_comm],
    card_filter_image_eq_ite _ _ v v.1.2 fun _ ↦ by simp [qLine, eq_comm],
    card_filter_image_eq_ite _ _ v (v.1.1 - v.1.2) fun _ ↦ by simp [qLine, eq_comm],
    card_filter_image_eq_ite _ _ v (v.1.1 + v.1.2) fun _ ↦ by simp [qLine, eq_comm]]
  have hv := mem_squareBoard_iff.mp v.2; simp only [Finset.mem_Icc]
  by_cases h1 : v.1.1 = 1 <;> by_cases h1n : v.1.1 = n <;>
    by_cases h2 : v.1.2 = 1 <;> by_cases h2n : v.1.2 = n <;> split_ifs <;> omega

/-- For `3 ≤ n`, `maxEcpCliqueDegree (queensSquareECP n) = 4`. -/
theorem maxEcpCliqueDegree_queensSquareECP {n : ℕ} (hn : 3 ≤ n) :
    maxEcpCliqueDegree (queensSquareECP n) = 4 := by
  refine le_antisymm (maxEcpCliqueDegree_le_iff.mpr fun v ↦ ?_) ?_
  · rw [ecpCliqueDegree_queensSquareECP (by omega) v]; split_ifs <;> omega
  · have hv₀ : ecpCliqueDegree (queensSquareECP n) ⟨(1, 2), by
      rw [mem_squareBoard_iff]; omega⟩ = 4 := by
      rw [ecpCliqueDegree_queensSquareECP (by omega)]; simp; omega
    exact hv₀ ▸ ecpCliqueDegree_le_maxEcpCliqueDegree _ _

/-- Vertices where `ecpCliqueDegree (queensSquareECP n) v ≠ 4` (`3 ≤ n`) are the four corners. -/
theorem ecpCliqueDegree_queensSquareECP_ne_max_iff {n : ℕ} (hn : 3 ≤ n) (v : squareBoard n) :
    ecpCliqueDegree (queensSquareECP n) v ≠ maxEcpCliqueDegree (queensSquareECP n) ↔
      (v.1.1 = 1 ∨ v.1.1 = n) ∧ (v.1.2 = 1 ∨ v.1.2 = n) := by
  rw [ecpCliqueDegree_queensSquareECP (by omega) v, maxEcpCliqueDegree_queensSquareECP hn]
  split_ifs with h <;> simp [h]

private lemma forall_Icc_antidiag_iff {n : ℕ} (P : ℤ → Prop) :
    (∀ d ∈ Finset.Icc (3 : ℤ) (2 * (n : ℤ) - 1), P d) ↔
      ∀ k ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ) - 3), P (k + 2) :=
  ⟨fun h k hk ↦ h _ (by rw [Finset.mem_Icc] at hk ⊢; omega), fun h d hd ↦ by
    rw [Finset.mem_Icc] at hd
    simpa [sub_add_cancel] using h (d - 2) (by rw [Finset.mem_Icc]; omega)⟩

private lemma forall_Icc_diag_iff {n : ℕ} (P : ℤ → Prop) :
    (∀ c ∈ Finset.Icc (2 - (n : ℤ)) ((n : ℤ) - 2), P c) ↔
      ∀ k ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ) - 3), P (k + 1 - n) :=
  ⟨fun h k hk ↦ h _ (by rw [Finset.mem_Icc] at hk ⊢; omega), fun h c hc ↦ by
    rw [Finset.mem_Icc] at hc
    simpa [add_sub_cancel_right] using h (c + n - 1) (by rw [Finset.mem_Icc]; omega)⟩

private lemma forall_corner_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) (X : squareBoard n → ℝ) :
    (∀ v : squareBoard n, (v.1.1 = 1 ∨ v.1.1 = n) ∧ (v.1.2 = 1 ∨ v.1.2 = n) → X v = 0) ↔
      X ⟨(1, 1), by rw [mem_squareBoard_iff]; omega⟩ = 0 ∧
        X ⟨(1, n), by rw [mem_squareBoard_iff]; omega⟩ = 0 ∧
        X ⟨(n, 1), by rw [mem_squareBoard_iff]; omega⟩ = 0 ∧
        X ⟨(n, n), by rw [mem_squareBoard_iff]; omega⟩ = 0 := by
  refine ⟨fun h ↦ ⟨h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp)⟩, ?_⟩
  rintro ⟨h11, h1n, hn1, hnn⟩ v ⟨h1 | h1, h2 | h2⟩
  all_goals first
    | exact (congrArg X (Subtype.ext (Prod.ext h1 h2))).trans h11
    | exact (congrArg X (Subtype.ext (Prod.ext h1 h2))).trans h1n
    | exact (congrArg X (Subtype.ext (Prod.ext h1 h2))).trans hn1
    | exact (congrArg X (Subtype.ext (Prod.ext h1 h2))).trans hnn

/-- **Corollary 4.2** (, unconditional form on
`queenGraph (squareBoard n)`): for `3 ≤ n`, `X ∈ (queenGraph (squareBoard n)).eigenspace (-4)`
iff `\ref{nessuf_1}`–`\ref{nessuf_4}` hold. -/
theorem mem_eigenspace_neg_four_queenGraph_iff {n : ℕ} (hn : 3 ≤ n) (X : squareBoard n → ℝ) :
    X ∈ (queenGraph (squareBoard n)).eigenspace (-4) ↔
      (∀ k ∈ Finset.Icc (1 : ℤ) n,
        (∑ v ∈ queensColFinset n k, X v = 0) ∧ (∑ v ∈ queensRowFinset n k, X v = 0)) ∧
      (∀ k ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ) - 3),
        ∑ v ∈ queensAntidiagFinset n (k + 2), X v = 0) ∧
      (∀ k ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ) - 3),
        ∑ v ∈ queensDiagFinset n (k + 1 - n), X v = 0) ∧
      (X ⟨(1, 1), by rw [mem_squareBoard_iff]; omega⟩ = 0 ∧
        X ⟨(1, n), by rw [mem_squareBoard_iff]; omega⟩ = 0 ∧
        X ⟨(n, 1), by rw [mem_squareBoard_iff]; omega⟩ = 0 ∧
        X ⟨(n, n), by rw [mem_squareBoard_iff]; omega⟩ = 0) := by
  have hP := isEdgeCliquePartition_queensSquareECP (by omega : 2 ≤ n)
  have hm := maxEcpCliqueDegree_queensSquareECP hn
  have hEig := hP.mem_eigenspace_neg_maxEcpCliqueDegree_iff X
  rw [show -(maxEcpCliqueDegree (queensSquareECP n) : ℝ) = -4 by rw [hm]; norm_num] at hEig
  have hsum : (∀ E' ∈ queensSquareECP n, ∑ j ∈ edgeEndVerts E', X j = 0) ↔
      (∀ k ∈ Finset.Icc (1 : ℤ) n,
        (∑ v ∈ queensColFinset n k, X v = 0) ∧ (∑ v ∈ queensRowFinset n k, X v = 0)) ∧
      (∀ d ∈ Finset.Icc (3 : ℤ) (2 * (n : ℤ) - 1), ∑ v ∈ queensAntidiagFinset n d, X v = 0) ∧
      (∀ c ∈ Finset.Icc (2 - (n : ℤ)) ((n : ℤ) - 2), ∑ v ∈ queensDiagFinset n c, X v = 0) := by
    rw [queensSquareECP_def, forall_mem_image_cliqueEdgeFinset_sum_iff
      (isEdgeDisjointCliqueDecomp_queensSquareCliqueDecomp (by omega))]
    simp only [mem_queensSquareCliqueDecomp]
    refine ⟨fun h ↦ ⟨fun k hk ↦ ⟨h _ (.inl ⟨k, hk, rfl⟩), h _ (.inr (.inl ⟨k, hk, rfl⟩))⟩,
      fun d hd ↦ h _ (.inr (.inr (.inr ⟨d, hd, rfl⟩))),
      fun c hc ↦ h _ (.inr (.inr (.inl ⟨c, hc, rfl⟩)))⟩, ?_⟩
    rintro ⟨hcr, hd, hc⟩ _ (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨c, hcK, rfl⟩ | ⟨d, hdK, rfl⟩)
    exacts [(hcr a ha).1, (hcr b hb).2, hc c hcK, hd d hdK]
  rw [hEig, hsum]; simp_rw [ecpCliqueDegree_queensSquareECP_ne_max_iff hn]
  rw [forall_corner_eq_zero_iff (by omega) X, forall_Icc_antidiag_iff, forall_Icc_diag_iff]
  simp only [and_assoc]

/-- Nonzero-vector characterization of `(queenGraph (squareBoard n)).eigenspace (-4)` for
`4 ≤ n`: `X ≠ 0 ∧ X ∈ (queenGraph (squareBoard n)).eigenspace (-4)` iff `X ≠ 0` and all
column, row, antidiagonal, diagonal sums and four corner entries vanish. -/
theorem ne_zero_and_mem_eigenspace_neg_four_queenGraph_iff {n : ℕ} (hn : 4 ≤ n)
    (X : squareBoard n → ℝ) :
    X ≠ 0 ∧ X ∈ (queenGraph (squareBoard n)).eigenspace (-4) ↔
      X ≠ 0 ∧
        (∀ k ∈ Finset.Icc (1 : ℤ) n,
          (∑ v ∈ queensColFinset n k, X v = 0) ∧ (∑ v ∈ queensRowFinset n k, X v = 0)) ∧
        (∀ k ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ) - 3),
          ∑ v ∈ queensAntidiagFinset n (k + 2), X v = 0) ∧
        (∀ k ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ) - 3),
          ∑ v ∈ queensDiagFinset n (k + 1 - n), X v = 0) ∧
        (X ⟨(1, 1), by rw [mem_squareBoard_iff]; omega⟩ = 0 ∧
          X ⟨(1, n), by rw [mem_squareBoard_iff]; omega⟩ = 0 ∧
          X ⟨(n, 1), by rw [mem_squareBoard_iff]; omega⟩ = 0 ∧
          X ⟨(n, n), by rw [mem_squareBoard_iff]; omega⟩ = 0) :=
  and_congr_right fun _ ↦ mem_eigenspace_neg_four_queenGraph_iff (by omega) X

/-- For `4 ≤ n`, `-4 ∈ (queenGraph (squareBoard n)).spectrumMultiset` iff there exists `X ≠ 0`
whose column, row, antidiagonal, diagonal sums and four corner entries vanish. -/
theorem neg_four_mem_spectrumMultiset_queenGraph_iff {n : ℕ} (hn : 4 ≤ n) :
    (-4 : ℝ) ∈ (queenGraph (squareBoard n)).spectrumMultiset ↔
      ∃ X : squareBoard n → ℝ, X ≠ 0 ∧
        (∀ k ∈ Finset.Icc (1 : ℤ) n,
          (∑ v ∈ queensColFinset n k, X v = 0) ∧ (∑ v ∈ queensRowFinset n k, X v = 0)) ∧
        (∀ k ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ) - 3),
          ∑ v ∈ queensAntidiagFinset n (k + 2), X v = 0) ∧
        (∀ k ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ) - 3),
          ∑ v ∈ queensDiagFinset n (k + 1 - n), X v = 0) ∧
        (X ⟨(1, 1), by rw [mem_squareBoard_iff]; omega⟩ = 0 ∧
          X ⟨(1, n), by rw [mem_squareBoard_iff]; omega⟩ = 0 ∧
          X ⟨(n, 1), by rw [mem_squareBoard_iff]; omega⟩ = 0 ∧
          X ⟨(n, n), by rw [mem_squareBoard_iff]; omega⟩ = 0) := by
  rw [(queenGraph (squareBoard n)).mem_spectrumMultiset_iff_exists_eigenvector (-4)]
  exact exists_congr fun X ↦ and_congr_right fun _ ↦
    mem_eigenspace_neg_four_queenGraph_iff (by omega) X

/-! ### 3. Zero-Extension API, `n = 4` Witness, and Least Eigenvalue `-4` -/

/-- Extension of `X : squareBoard n → ℝ` by `0` outside `squareBoard n` to `ℤ × ℤ → ℝ`. -/
def boardExtend (n : ℕ) (X : squareBoard n → ℝ) (z : ℤ × ℤ) : ℝ :=
  if hz : 1 ≤ z.1 ∧ z.1 ≤ (n : ℤ) ∧ 1 ≤ z.2 ∧ z.2 ≤ (n : ℤ) then
    X ⟨z, mem_squareBoard_iff.mpr hz⟩ else 0
theorem boardExtend_def (n : ℕ) (X : squareBoard n → ℝ) (z : ℤ × ℤ) : boardExtend n X z =
    if hz : 1 ≤ z.1 ∧ z.1 ≤ (n : ℤ) ∧ 1 ≤ z.2 ∧ z.2 ≤ (n : ℤ) then
      X ⟨z, mem_squareBoard_iff.mpr hz⟩ else 0 := by rfl
@[simp] theorem boardExtend_coe (n : ℕ) (X : squareBoard n → ℝ) (v : squareBoard n) :
    boardExtend n X v.1 = X v := by
  rw [boardExtend_def]; split_ifs with h; exacts [rfl, absurd (mem_squareBoard_iff.mp v.2) h]
theorem boardExtend_eq_zero_of_notMem {n : ℕ} (X : squareBoard n → ℝ) {z : ℤ × ℤ}
    (hz : z ∉ squareBoard n) : boardExtend n X z = 0 := by
  rw [boardExtend_def]; split_ifs with h; exacts [absurd (mem_squareBoard_iff.mpr h) hz, rfl]

private lemma sum_queensLine_eq_sum_Icc {n : ℕ} (X : squareBoard n → ℝ)
    (S : Finset (squareBoard n)) (f : ℤ → ℤ × ℤ) (proj : squareBoard n → ℤ)
    (hp : ∀ v ∈ S, proj v ∈ Finset.Icc (1 : ℤ) n) (hf : ∀ v ∈ S, f (proj v) = v.1)
    (hmem : ∀ i ∈ Finset.Icc (1 : ℤ) n, ∀ h : f i ∈ squareBoard n,
      (⟨f i, h⟩ : squareBoard n) ∈ S ∧ proj ⟨f i, h⟩ = i) :
    ∑ v ∈ S, X v = ∑ i ∈ Finset.Icc (1 : ℤ) n, boardExtend n X (f i) := by
  classical
  rw [← Finset.sum_filter_of_ne (p := fun i ↦ f i ∈ squareBoard n) fun _ _ hne ↦ by
    by_contra hnot; exact hne (boardExtend_eq_zero_of_notMem X hnot)]
  refine Finset.sum_bij (fun v _ ↦ proj v)
    (fun v hv ↦ Finset.mem_filter.mpr ⟨hp v hv, hf v hv ▸ v.2⟩)
    (fun u hu v hv hEq ↦ Subtype.ext ((hf u hu).symm.trans ((congrArg f hEq).trans (hf v hv))))
    (fun i hi ↦ let ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
      ⟨⟨f i, hi2⟩, (hmem i hi1 hi2).1, (hmem i hi1 hi2).2⟩)
    (fun v hv ↦ by rw [hf v hv, boardExtend_coe])

private lemma fst_mem_Icc {n : ℕ} (v : squareBoard n) : v.1.1 ∈ Finset.Icc (1 : ℤ) n :=
  Finset.mem_Icc.mpr ⟨(mem_squareBoard_iff.mp v.2).1, (mem_squareBoard_iff.mp v.2).2.1⟩

theorem sum_queensColFinset_eq_sum_Icc (n : ℕ) (X : squareBoard n → ℝ) (k : ℤ) :
    ∑ v ∈ queensColFinset n k, X v = ∑ j ∈ Finset.Icc (1 : ℤ) n, boardExtend n X (k, j) :=
  sum_queensLine_eq_sum_Icc X _ (k, ·) (·.1.2)
    (fun v _ ↦ Finset.mem_Icc.mpr ⟨(mem_squareBoard_iff.mp v.2).2.2.1,
      (mem_squareBoard_iff.mp v.2).2.2.2⟩)
    (fun _ hv ↦ Prod.ext (mem_queensColFinset.mp hv).symm rfl)
    (fun _ _ _ ↦ ⟨mem_queensColFinset.mpr rfl, rfl⟩)
theorem sum_queensRowFinset_eq_sum_Icc (n : ℕ) (X : squareBoard n → ℝ) (k : ℤ) :
    ∑ v ∈ queensRowFinset n k, X v = ∑ i ∈ Finset.Icc (1 : ℤ) n, boardExtend n X (i, k) :=
  sum_queensLine_eq_sum_Icc X _ (·, k) (·.1.1) (fun v _ ↦ fst_mem_Icc v)
    (fun _ hv ↦ Prod.ext rfl (mem_queensRowFinset.mp hv).symm)
    (fun _ _ _ ↦ ⟨mem_queensRowFinset.mpr rfl, rfl⟩)
theorem sum_queensDiagFinset_eq_sum_Icc (n : ℕ) (X : squareBoard n → ℝ) (c : ℤ) :
    ∑ v ∈ queensDiagFinset n c, X v = ∑ i ∈ Finset.Icc (1 : ℤ) n, boardExtend n X (i, i - c) :=
  sum_queensLine_eq_sum_Icc X _ (fun i ↦ (i, i - c)) (·.1.1) (fun v _ ↦ fst_mem_Icc v)
    (fun _ hv ↦ Prod.ext rfl (by simp at hv; omega))
    (fun _ _ _ ↦ ⟨mem_queensDiagFinset.mpr (by dsimp; omega), rfl⟩)
theorem sum_queensAntidiagFinset_eq_sum_Icc (n : ℕ) (X : squareBoard n → ℝ) (d : ℤ) :
    ∑ v ∈ queensAntidiagFinset n d, X v =
      ∑ i ∈ Finset.Icc (1 : ℤ) n, boardExtend n X (i, d - i) :=
  sum_queensLine_eq_sum_Icc X _ (fun i ↦ (i, d - i)) (·.1.1) (fun v _ ↦ fst_mem_Icc v)
    (fun _ hv ↦ Prod.ext rfl (by simp at hv; omega))
    (fun _ _ _ ↦ ⟨mem_queensAntidiagFinset.mpr (by dsimp; omega), rfl⟩)

/-- The fundamental `4 × 4` `-4`-eigenvector `X₄` (`main.tex:394-398` / Table 1). -/
def queensX4 (v : squareBoard 4) : ℝ :=
  if v.1 = (1, 2) ∨ v.1 = (2, 4) ∨ v.1 = (3, 1) ∨ v.1 = (4, 3) then 1
  else if v.1 = (1, 3) ∨ v.1 = (2, 1) ∨ v.1 = (3, 4) ∨ v.1 = (4, 2) then -1 else 0
theorem queensX4_def : queensX4 = fun v : squareBoard 4 ↦
    if v.1 = (1, 2) ∨ v.1 = (2, 4) ∨ v.1 = (3, 1) ∨ v.1 = (4, 3) then (1 : ℝ)
    else if v.1 = (1, 3) ∨ v.1 = (2, 1) ∨ v.1 = (3, 4) ∨ v.1 = (4, 2) then -1 else 0 := by rfl
@[simp] theorem queensX4_apply (v : squareBoard 4) : queensX4 v =
    if v.1 = (1, 2) ∨ v.1 = (2, 4) ∨ v.1 = (3, 1) ∨ v.1 = (4, 3) then 1
    else if v.1 = (1, 3) ∨ v.1 = (2, 1) ∨ v.1 = (3, 4) ∨ v.1 = (4, 2) then -1 else 0 := by rfl
theorem queensX4_ne_zero : queensX4 ≠ 0 := by
  intro h; have h12 : queensX4 ⟨(1, 2), by rw [mem_squareBoard_iff]; omega⟩ = 0 := congrFun h _
  norm_num [queensX4_apply] at h12

private lemma boardExtend_queensX4 (i j : ℤ) :
    boardExtend 4 queensX4 (i, j) =
      if (i, j) = (1, 2) ∨ (i, j) = (2, 4) ∨ (i, j) = (3, 1) ∨ (i, j) = (4, 3) then 1
      else if (i, j) = (1, 3) ∨ (i, j) = (2, 1) ∨ (i, j) = (3, 4) ∨ (i, j) = (4, 2) then -1
      else 0 := by
  rw [boardExtend_def]
  by_cases h1 : 1 ≤ (i, j).1 ∧ (i, j).1 ≤ (4 : ℕ) ∧ 1 ≤ (i, j).2 ∧ (i, j).2 ≤ (4 : ℕ)
  · rw [dite_eq_left_of_eq_true (eq_true h1), queensX4_apply]
  · rw [dite_eq_right_of_eq_false (eq_false h1)]; split_ifs with h2 h3
    · exfalso; apply h1; rcases h2 with h | h | h | h <;> rw [Prod.ext_iff] at h <;> omega
    · exfalso; apply h1; rcases h3 with h | h | h | h <;> rw [Prod.ext_iff] at h <;> omega
    · rfl

private lemma sum_Icc_four (f : ℤ → ℝ) :
    ∑ i ∈ Finset.Icc (1 : ℤ) (4 : ℕ), f i = f 1 + f 2 + f 3 + f 4 := by
  rw [show Finset.Icc (1 : ℤ) (4 : ℕ) = {1, 2, 3, 4} by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring

/-- `queensX4` belongs to `(queenGraph (squareBoard 4)).eigenspace (-4)`. -/
theorem queensX4_mem_eigenspace : queensX4 ∈ (queenGraph (squareBoard 4)).eigenspace (-4) := by
  rw [mem_eigenspace_neg_four_queenGraph_iff (by omega)]
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, by norm_num [queensX4_apply]⟩
  · rw [sum_queensColFinset_eq_sum_Icc, sum_queensRowFinset_eq_sum_Icc,
      sum_Icc_four, sum_Icc_four]
    rcases (by rw [Finset.mem_Icc] at hk; omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with
      rfl | rfl | rfl | rfl <;> simp [boardExtend_queensX4]
  all_goals first
    | rw [sum_queensAntidiagFinset_eq_sum_Icc, sum_Icc_four]
    | rw [sum_queensDiagFinset_eq_sum_Icc, sum_Icc_four]
  all_goals
    rcases (by rw [Finset.mem_Icc] at hk; omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
      rfl | rfl | rfl | rfl | rfl <;> simp [boardExtend_queensX4]

/-- `queensSquareECP 4` is a tight edge clique partition of `queenGraph (squareBoard 4)`. -/
theorem isTightECP_queensSquareECP_four :
    IsTightECP (queenGraph (squareBoard 4)) (queensSquareECP 4) := by
  have hP := isEdgeCliquePartition_queensSquareECP (n := 4) (by omega)
  have hm := maxEcpCliqueDegree_queensSquareECP (n := 4) (by omega)
  have h := (hP.mem_eigenspace_neg_maxEcpCliqueDegree_iff queensX4).mp
    (by simpa [hm] using queensX4_mem_eigenspace)
  exact IsTightECP.of_cond hP queensX4_ne_zero h.1 h.2

/-- Induced embedding `queenGraph (squareBoard m) ↪g queenGraph (squareBoard n)` (`m ≤ n`). -/
def squareBoardEmbedding {m n : ℕ} (hmn : m ≤ n) :
    queenGraph (squareBoard m) ↪g queenGraph (squareBoard n) where
  toFun v := ⟨v.1, by have hv := mem_squareBoard_iff.mp v.2; rw [mem_squareBoard_iff]; omega⟩
  inj' _ _ h := by simpa [Subtype.ext_iff] using h
  map_rel_iff' := Iff.rfl
@[simp] theorem squareBoardEmbedding_apply {m n : ℕ} (hmn : m ≤ n) (v : squareBoard m) :
    (squareBoardEmbedding hmn v : ℤ × ℤ) = v.1 := by rfl

/-- **Theorem 4.1(2)**: for `4 ≤ n`,
`(queenGraph (squareBoard n)).adjMinEigenvalue = -4`. -/
theorem adjMinEigenvalue_queenGraph_squareBoard {n : ℕ} (hn : 4 ≤ n) :
    (queenGraph (squareBoard n)).adjMinEigenvalue = -4 := by
  have hm4 := maxEcpCliqueDegree_queensSquareECP (n := 4) (by omega)
  simpa [hm4] using embedding_adjMinEigenvalue_eq_neg_maxEcpCliqueDegree (squareBoardEmbedding hn)
    isTightECP_queensSquareECP_four (isEdgeCliquePartition_queensSquareECP (by omega))
    ((maxEcpCliqueDegree_queensSquareECP (n := n) (by omega)).trans hm4.symm)

/-- For `4 ≤ n`, `queensSquareECP n` is tight on `queenGraph (squareBoard n)`. -/
theorem isTightECP_queensSquareECP {n : ℕ} (hn : 4 ≤ n) :
    IsTightECP (queenGraph (squareBoard n)) (queensSquareECP n) :=
  embedding_isTightECP_of_maxEcpCliqueDegree_eq (squareBoardEmbedding hn)
    isTightECP_queensSquareECP_four (isEdgeCliquePartition_queensSquareECP (by omega))
    ((maxEcpCliqueDegree_queensSquareECP (n := n) (by omega)).trans
      (maxEcpCliqueDegree_queensSquareECP (n := 4) (by omega)).symm)

/-- For `4 ≤ n`, `(-4 : ℝ) ∈ (queenGraph (squareBoard n)).spectrumMultiset`. -/
theorem neg_four_mem_spectrumMultiset_queenGraph {n : ℕ} (hn : 4 ≤ n) :
    (-4 : ℝ) ∈ (queenGraph (squareBoard n)).spectrumMultiset := by
  simpa [maxEcpCliqueDegree_queensSquareECP (n := n) (by omega)] using
    (isTightECP_queensSquareECP hn).neg_maxEcpCliqueDegree_mem_spectrumMultiset

/-! ### 4. Transport to `queenGraphFin n` -/

private lemma sum_filter_comp_finIso {n : ℕ} (S : Finset (squareBoard n))
    (p : Fin n × Fin n → Prop) [DecidablePred p]
    (hp : ∀ v : squareBoard n, v ∈ S ↔ p (queenGraphFinIso n v)) (Y : Fin n × Fin n → ℝ) :
    ∑ v ∈ S, Y (queenGraphFinIso n v) = ∑ q ∈ Finset.univ.filter p, Y q :=
  Finset.sum_bij (fun v _ ↦ queenGraphFinIso n v)
    (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hp v).mp hv⟩)
    (fun _ _ _ _ h ↦ (queenGraphFinIso n).injective h)
    (fun q hq ↦ ⟨(queenGraphFinIso n).symm q,
      (hp _).mpr (by simpa using (Finset.mem_filter.mp hq).2), by simp⟩) (fun _ _ ↦ rfl)

private lemma sum_queensCol_comp_finIso {n : ℕ} {k : ℤ} (hk : k ∈ Finset.Icc (1 : ℤ) n)
    (Y : Fin n × Fin n → ℝ) : ∑ v ∈ queensColFinset n k, Y (queenGraphFinIso n v) =
      ∑ j : Fin n, Y (⟨(k - 1).toNat, by rw [Finset.mem_Icc] at hk; omega⟩, j) := by
  rw [Finset.mem_Icc] at hk; let k' : Fin n := ⟨(k - 1).toNat, by omega⟩
  rw [sum_filter_comp_finIso _ (·.1 = k') (fun v ↦ by
    have hv := mem_squareBoard_iff.mp v.2; simp [k', queenGraphFinIso_apply, Fin.ext_iff]; omega),
    Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl

private lemma sum_queensRow_comp_finIso {n : ℕ} {k : ℤ} (hk : k ∈ Finset.Icc (1 : ℤ) n)
    (Y : Fin n × Fin n → ℝ) : ∑ v ∈ queensRowFinset n k, Y (queenGraphFinIso n v) =
      ∑ i : Fin n, Y (i, ⟨(k - 1).toNat, by rw [Finset.mem_Icc] at hk; omega⟩) := by
  rw [Finset.mem_Icc] at hk; let k' : Fin n := ⟨(k - 1).toNat, by omega⟩
  rw [sum_filter_comp_finIso _ (·.2 = k') (fun v ↦ by
    have hv := mem_squareBoard_iff.mp v.2; simp [k', queenGraphFinIso_apply, Fin.ext_iff]; omega),
    Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl

/-- **Corollary 4.2** (, unconditional form on `queenGraphFin n`):
for `3 ≤ n`, `Y ∈ (queenGraphFin n).eigenspace (-4)` iff `\ref{nessuf_1}`–`\ref{nessuf_4}`
hold. -/
theorem mem_eigenspace_neg_four_queenGraphFin_iff {n : ℕ} (hn : 3 ≤ n) (Y : Fin n × Fin n → ℝ) :
    Y ∈ (queenGraphFin n).eigenspace (-4) ↔
      (∀ k : Fin n, (∑ j : Fin n, Y (k, j) = 0) ∧ (∑ i : Fin n, Y (i, k) = 0)) ∧
      (∀ k ∈ Finset.Icc 1 (2 * n - 3),
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ (p.1 : ℕ) + p.2 = k), Y p = 0) ∧
      (∀ k ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ) - 3),
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ (p.1 : ℤ) - p.2 = k + 1 - n),
          Y p = 0) ∧
      (Y (⟨0, by omega⟩, ⟨0, by omega⟩) = 0 ∧ Y (⟨0, by omega⟩, ⟨n - 1, by omega⟩) = 0 ∧
        Y (⟨n - 1, by omega⟩, ⟨0, by omega⟩) = 0 ∧
        Y (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) = 0) := by
  rw [← (queenGraphFinIso n).mem_eigenspace_comp_iff (-4) Y,
    mem_eigenspace_neg_four_queenGraph_iff hn]; simp only [Function.comp_apply]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · refine ⟨fun h k ↦ ?_, fun h k hk ↦ ?_⟩
    · have hkI : (k : ℤ) + 1 ∈ Finset.Icc (1 : ℤ) n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have h1 := h ((k : ℤ) + 1) hkI
      rw [sum_queensCol_comp_finIso hkI, sum_queensRow_comp_finIso hkI] at h1
      simpa [Fin.ext_iff] using h1
    · rw [sum_queensCol_comp_finIso hk, sum_queensRow_comp_finIso hk]; exact h _
  · have hA (k : ℤ) (hk : 1 ≤ k ∧ k ≤ 2 * (n : ℤ) - 3) :
        ∑ v ∈ queensAntidiagFinset n (k + 2), Y (queenGraphFinIso n v) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ (p.1 : ℕ) + p.2 = k.toNat),
            Y p := sum_filter_comp_finIso _ _ (fun v ↦ by
      have hv := mem_squareBoard_iff.mp v.2; simp [queenGraphFinIso_apply]; omega) Y
    refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
    · rw [Finset.mem_Icc] at hk
      have h1 := h (k : ℤ) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [hA (k : ℤ) ⟨by omega, by omega⟩] at h1; simpa using h1
    · rw [Finset.mem_Icc] at hk; rw [hA k hk]
      exact h k.toNat (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · simp_rw [fun k : ℤ ↦ sum_filter_comp_finIso (queensDiagFinset n (k + 1 - n))
      (fun p : Fin n × Fin n ↦ (p.1 : ℤ) - p.2 = k + 1 - n) (fun v ↦ by
        have hv := mem_squareBoard_iff.mp v.2; simp [queenGraphFinIso_apply]; omega) Y]
  · simp only [queenGraphFinIso_apply]
    have h0 : (⟨(1 - 1 : ℤ).toNat, by omega⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext (by simp)
    have hn1 : (⟨((n : ℤ) - 1).toNat, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by simp)
    simp only [h0, hn1]

/-- Nonzero-vector characterization of `(queenGraphFin n).eigenspace (-4)` for `4 ≤ n`:
`Y ≠ 0 ∧ Y ∈ (queenGraphFin n).eigenspace (-4)` iff `Y ≠ 0` and all column, row,
antidiagonal, diagonal sums and four corner entries vanish. -/
theorem ne_zero_and_mem_eigenspace_neg_four_queenGraphFin_iff {n : ℕ} (hn : 4 ≤ n)
    (Y : Fin n × Fin n → ℝ) :
    Y ≠ 0 ∧ Y ∈ (queenGraphFin n).eigenspace (-4) ↔
      Y ≠ 0 ∧
        (∀ k : Fin n, (∑ j : Fin n, Y (k, j) = 0) ∧ (∑ i : Fin n, Y (i, k) = 0)) ∧
        (∀ k ∈ Finset.Icc 1 (2 * n - 3),
          ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ (p.1 : ℕ) + p.2 = k), Y p = 0) ∧
        (∀ k ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ) - 3),
          ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ (p.1 : ℤ) - p.2 = k + 1 - n),
            Y p = 0) ∧
        (Y (⟨0, by omega⟩, ⟨0, by omega⟩) = 0 ∧ Y (⟨0, by omega⟩, ⟨n - 1, by omega⟩) = 0 ∧
          Y (⟨n - 1, by omega⟩, ⟨0, by omega⟩) = 0 ∧
          Y (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) = 0) :=
  and_congr_right fun _ ↦ mem_eigenspace_neg_four_queenGraphFin_iff (by omega) Y

/-- For `4 ≤ n`, `-4 ∈ (queenGraphFin n).spectrumMultiset` iff there exists `Y ≠ 0` whose
column, row, antidiagonal, diagonal sums and four corner entries vanish. -/
theorem neg_four_mem_spectrumMultiset_queenGraphFin_iff {n : ℕ} (hn : 4 ≤ n) :
    (-4 : ℝ) ∈ (queenGraphFin n).spectrumMultiset ↔
      ∃ Y : Fin n × Fin n → ℝ, Y ≠ 0 ∧
        (∀ k : Fin n, (∑ j : Fin n, Y (k, j) = 0) ∧ (∑ i : Fin n, Y (i, k) = 0)) ∧
        (∀ k ∈ Finset.Icc 1 (2 * n - 3),
          ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ (p.1 : ℕ) + p.2 = k), Y p = 0) ∧
        (∀ k ∈ Finset.Icc (1 : ℤ) (2 * (n : ℤ) - 3),
          ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ (p.1 : ℤ) - p.2 = k + 1 - n),
            Y p = 0) ∧
        (Y (⟨0, by omega⟩, ⟨0, by omega⟩) = 0 ∧ Y (⟨0, by omega⟩, ⟨n - 1, by omega⟩) = 0 ∧
          Y (⟨n - 1, by omega⟩, ⟨0, by omega⟩) = 0 ∧
          Y (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) = 0) := by
  rw [(queenGraphFin n).mem_spectrumMultiset_iff_exists_eigenvector (-4)]
  exact exists_congr fun Y ↦ and_congr_right fun _ ↦
    mem_eigenspace_neg_four_queenGraphFin_iff (by omega) Y

/-- **Theorem 4.1(2)** ( on `queenGraphFin n`): for `4 ≤ n`,
`(queenGraphFin n).adjMinEigenvalue = -4`. -/
theorem adjMinEigenvalue_queenGraphFin {n : ℕ} (hn : 4 ≤ n) :
    (queenGraphFin n).adjMinEigenvalue = -4 := by
  rw [← (queenGraphFinIso n).adjMinEigenvalue_eq, adjMinEigenvalue_queenGraph_squareBoard hn]

end Papers.arxiv_2201_01224
