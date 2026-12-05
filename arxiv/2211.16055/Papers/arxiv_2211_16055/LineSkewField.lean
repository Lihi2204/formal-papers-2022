module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orgest Zaka, James F. Peters, "Invariant
   and Preserving Transforms for Cross Ratio of 4-Points in a line on Desargues Affine Plane",
   arXiv:2211.16055 (v2), https://arxiv.org/abs/2211.16055. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16055.ParallelProjection
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Equiv

/-!
# Skew-Field and Pappian Field Structure on Lines of a Desarguesian Affine Plane

Formalization of Section 1.2 (associativity, distributivity, additive commutativity, division ring
structure `DivisionRing (LineCoord F)`, Pappian commutativity `Field (LineCoord F)`, and the
ring isomorphisms induced by collineations, dilatations, translations, and parallel projections) of
Zaka and Peters (arXiv:2211.16055v2), under standard Lean axioms:

- **Ring and Skew-Field Laws**: `lineCoord_add_assoc`, `lineCoord_mul_assoc`,
  `lineCoord_left_distrib`, `lineCoord_right_distrib`, `lineCoord_add_comm`,
  `lineCoord_inv_mul_cancel`, and `instDivisionRingLineCoord : DivisionRing (LineCoord F)`.
- **Pappian Field Structure (`IsPappian`)**: Affine parallel Pappus hexagon configuration; when
  `[IsPappian P L]` holds, multiplication on `LineCoord F` is commutative (`instFieldLineCoord`).
- **Ring Isomorphism Bundles**: `collineationRingEquiv`, `dilatationRingEquiv`,
  `translationRingEquiv`, and `parallelProjRingEquiv`.
-/

public section

namespace Papers.arxiv_2211_16055

open Configuration

section PappusAxiom

/-- Affine parallel form of Pappus's Hexagon Theorem on an affine plane `(P, L)`: for two
distinct lines `l₁ ≠ l₂` and points `A, B, C ∈ l₁ \ l₂` and `A', B', C' ∈ l₂ \ l₁`, if
`A B' ∥ B A'` and `B C' ∥ C B'`, then `A C' ∥ C A'`. -/
class IsPappian (P L : Type*) [Membership P L] [AffinePlane P L] : Prop where
  pappus :
    ∀ {l₁ l₂ : L} {A B C A' B' C' : P},
      l₁ ≠ l₂ →
      A ∈ l₁ → B ∈ l₁ → C ∈ l₁ →
      A' ∈ l₂ → B' ∈ l₂ → C' ∈ l₂ →
      A ∉ l₂ → B ∉ l₂ → C ∉ l₂ →
      A' ∉ l₁ → B' ∉ l₁ → C' ∉ l₁ →
      ∀ (hAB' : A ≠ B') (hBA' : B ≠ A')
        (hBC' : B ≠ C') (hCB' : C ≠ B')
        (hAC' : A ≠ C') (hCA' : C ≠ A'),
        Parallel P (lineThrough (L := L) hAB') (lineThrough (L := L) hBA') →
        Parallel P (lineThrough (L := L) hBC') (lineThrough (L := L) hCB') →
        Parallel P (lineThrough (L := L) hAC') (lineThrough (L := L) hCA')

end PappusAxiom

section SkewFieldLaws

variable {P L : Type*} [Membership P L] [AffinePlane P L]

private lemma exists_aux_not_mem_parallel (F : LineFrame P L) (B₁ : P) (hB₁ : B₁ ∉ F.line)
    (C : LineCoord F) (hC0 : C ≠ 0) (hC1 : C ≠ 1) :
    ∃ B₂ : P, B₂ ∉ F.line ∧ B₂ ∉ parallelThrough B₁ (directionOf P F.line) := by
  refine ⟨lineMulStep1 hB₁ C, lineMulStep1_not_mem_line hB₁ hC0, fun hmem ↦ ?_⟩
  have hOB₁ := ne_of_mem_of_not_mem F.origin_mem hB₁
  have hne := (lineMulStep1_ne_aux_of_ne_one hB₁ hC1).symm
  have hl : lineThrough (L := L) hOB₁ = parallelThrough B₁ (directionOf P F.line) :=
    (lineThrough_eq_of_mem hne (mem_lineThrough_right (L := L) hOB₁)
      (lineMulStep1_mem_OB₁ hB₁ C)).symm.trans
      (lineThrough_eq_of_mem hne (mem_parallelThrough _ _) hmem)
  exact hB₁ ((parallel_parallelThrough_self B₁ F.line).eq_of_mem
    (hl ▸ mem_lineThrough_left (L := L) hOB₁) F.origin_mem ▸ mem_parallelThrough _ _)

private lemma exists_aux_ray_ne (F : LineFrame P L) (B₁ : P) (hB₁ : B₁ ∉ F.line) :
    ∃ (B₂ : P) (hB₂ : B₂ ∉ F.line),
      lineThrough (L := L) (ne_of_mem_of_not_mem F.origin_mem hB₁) ≠
        lineThrough (L := L) (ne_of_mem_of_not_mem F.origin_mem hB₂) := by
  let lOB₁ := lineThrough (L := L) (ne_of_mem_of_not_mem F.origin_mem hB₁)
  obtain ⟨d₁, d₂, d₃, hd12, hd13, hd23⟩ :=
    AffinePlane.exists_three_directions (P := P) (L := L)
  have exists_dir :
      ∃ d : Direction P L, d ≠ directionOf P F.line ∧ d ≠ directionOf P lOB₁ := by
    by_cases h1F : d₁ = directionOf P F.line
    · subst h1F
      by_cases h2L : d₂ = directionOf P lOB₁
      · exact ⟨d₃, hd13.symm, h2L ▸ hd23.symm⟩
      · exact ⟨d₂, hd12.symm, h2L⟩
    · by_cases h1L : d₁ = directionOf P lOB₁
      · subst h1L
        by_cases h2F : d₂ = directionOf P F.line
        · exact ⟨d₃, h2F ▸ hd23.symm, hd13.symm⟩
        · exact ⟨d₂, h2F, hd12.symm⟩
      · exact ⟨d₁, h1F, h1L⟩
  obtain ⟨d₃', hd₃F, hd₃L⟩ := exists_dir
  obtain ⟨B₃, B₃', hB₃_ne, hB₃_m, hB₃'_m⟩ :=
    AffinePlane.exists_pair_mem_line (P := P) (parallelThrough F.origin d₃')
  have hB₃_choice : ∃ X : P, X ∈ parallelThrough F.origin d₃' ∧ X ≠ F.origin := by
    rcases eq_or_ne B₃ F.origin with rfl | hne
    · exact ⟨B₃', hB₃'_m, hB₃_ne.symm⟩
    · exact ⟨B₃, hB₃_m, hne⟩
  obtain ⟨X₃, hX₃_m, hX₃_neO⟩ := hB₃_choice
  have hX₃_notF : X₃ ∉ F.line := by
    intro hmem
    have hl : parallelThrough F.origin d₃' = F.line :=
      (lineThrough_eq_of_mem hX₃_neO.symm (mem_parallelThrough _ _) hX₃_m).symm.trans
        (lineThrough_eq_of_mem hX₃_neO.symm F.origin_mem hmem)
    exact hd₃F ((directionOf_parallelThrough F.origin d₃').symm.trans (congrArg _ hl))
  refine ⟨X₃, hX₃_notF, ?_⟩
  intro heq
  have hl_eq : lineThrough (L := L) (ne_of_mem_of_not_mem F.origin_mem hX₃_notF) =
      parallelThrough F.origin d₃' :=
    lineThrough_eq_of_mem (ne_of_mem_of_not_mem F.origin_mem hX₃_notF)
      (mem_parallelThrough _ _) hX₃_m
  exact hd₃L ((directionOf_parallelThrough F.origin d₃').symm.trans
    (congrArg _ (hl_eq.symm.trans heq.symm)))

variable [IsDesarguesian P L]

/-- Associativity of geometric addition on `LineCoord F` (Section 1.2). -/
lemma lineCoord_add_assoc {F : LineFrame P L} (A B C : LineCoord F) :
    (A + B) + C = A + (B + C) := by
  rcases eq_or_ne A 0 with rfl | hA0
  · simp
  rcases eq_or_ne B 0 with rfl | hB0
  · simp
  rcases eq_or_ne C 0 with rfl | hC0
  · simp
  by_cases h_two : ∀ X : LineCoord F, X = 0 ∨ X = 1
  · rcases h_two A with rfl | rfl
    · exact absurd rfl hA0
    rcases h_two B with rfl | rfl
    · exact absurd rfl hB0
    rcases h_two C with rfl | rfl
    · exact absurd rfl hC0
    rcases h_two ((1 : LineCoord F) + 1) with h0 | h1
    · rw [h0, lineCoord_zero_add, lineCoord_add_zero]
    · rw [h1]
  · push Not at h_two
    obtain ⟨X₀, hX₀0, hX₀1⟩ := h_two
    let B₁ := defaultAuxPoint F
    let hB₁ := defaultAuxPoint_not_mem F
    obtain ⟨B₂, hB₂, hB₂_not_m₁⟩ := exists_aux_not_mem_parallel F B₁ hB₁ X₀ hX₀0 hX₀1
    let m₁ := parallelThrough B₁ (directionOf P F.line)
    let m₂ := parallelThrough B₂ (directionOf P F.line)
    have hB₁B₂ : B₁ ≠ B₂ := fun heq ↦ hB₂_not_m₁ (heq ▸ mem_parallelThrough _ _)
    have hm₁m₂_ne : m₁ ≠ m₂ :=
      fun heq ↦ hB₂_not_m₁ (by change B₂ ∈ m₁; rw [heq]; exact mem_parallelThrough _ _)
    have hFm₁_ne : F.line ≠ m₁ := fun heq ↦ hB₁ (heq ▸ mem_parallelThrough _ _)
    have hFm₂_ne : F.line ≠ m₂ := fun heq ↦ hB₂ (heq ▸ mem_parallelThrough _ _)
    have hpar_Fm₁ : Parallel P F.line m₁ := (parallel_parallelThrough_self B₁ F.line).symm
    have hpar_Fm₂ : Parallel P F.line m₂ := (parallel_parallelThrough_self B₂ F.line).symm
    have hpar_m₁m₂ : Parallel P m₁ m₂ := hpar_Fm₁.symm.trans hpar_Fm₂
    have hAO : A.point ≠ F.origin := fun h ↦ hA0 (LineCoord.ext h)
    have hBO : B.point ≠ F.origin := fun h ↦ hB0 (LineCoord.ext h)
    let D := A + B
    let E := B + C
    let S := D + C
    let P_A := lineAddStep1 hB₁ A
    let Q_B := lineAddStep1 hB₂ B
    let Q_D := lineAddStep1 hB₂ D
    have hP_ne_B₁ : P_A ≠ B₁ := by
      intro hB₁eq
      have hm' := lineAddStep1_mem_parallel_OB₁ hB₁ A
      change P_A ∈ _ at hm'
      rw [hB₁eq] at hm'
      have hOB₁ := ne_of_mem_of_not_mem F.origin_mem hB₁
      have heq' := (parallel_parallelThrough_self A.point (lineThrough (L := L) hOB₁)).eq_of_mem
        hm' (mem_lineThrough_right (L := L) hOB₁)
      have hA_mem : A.point ∈ lineThrough (L := L) hOB₁ := by
        rw [← heq']; exact mem_parallelThrough _ _
      have hl : lineThrough (L := L) hOB₁ = F.line :=
        (lineThrough_eq_of_mem hAO hA_mem (mem_lineThrough_left (L := L) hOB₁)).symm.trans
          (lineThrough_eq_of_mem hAO A.mem_line F.origin_mem)
      exact hB₁ (hl ▸ mem_lineThrough_right (L := L) hOB₁)
    have hDB : D.point ≠ B.point := by
      intro hBeq
      have hBB₁ := ne_of_mem_of_not_mem B.mem_line hB₁
      have hm := lineAddAux_mem_parallel hB₁ A B
      change D.point ∈ _ at hm
      rw [hBeq] at hm
      have heq := (parallel_parallelThrough_self P_A (lineThrough (L := L) hBB₁)).eq_of_mem hm
        (mem_lineThrough_left (L := L) hBB₁)
      have hP_mem : P_A ∈ lineThrough (L := L) hBB₁ := by
        rw [← heq]; exact mem_parallelThrough _ _
      have hl : lineThrough (L := L) hBB₁ = m₁ :=
        PartialLinear.eq_of_ne_point hP_ne_B₁ hP_mem (mem_lineThrough_right (L := L) hBB₁)
          (lineAddStep1_mem_parallel_line hB₁ A) (mem_parallelThrough _ _)
      exact hFm₁_ne (hpar_Fm₁.eq_of_mem B.mem_line (hl ▸ mem_lineThrough_left (L := L) hBB₁))
    have hQB_ne_B₂ : Q_B ≠ B₂ := by
      intro hB₂eq
      have hm := lineAddStep1_mem_parallel_OB₁ hB₂ B
      change Q_B ∈ _ at hm
      rw [hB₂eq] at hm
      have hOB₂ := ne_of_mem_of_not_mem F.origin_mem hB₂
      have heq := (parallel_parallelThrough_self B.point (lineThrough (L := L) hOB₂)).eq_of_mem
        hm (mem_lineThrough_right (L := L) hOB₂)
      have hB_mem : B.point ∈ lineThrough (L := L) hOB₂ := by
        rw [← heq]; exact mem_parallelThrough _ _
      have hl : lineThrough (L := L) hOB₂ = F.line :=
        (lineThrough_eq_of_mem hBO hB_mem (mem_lineThrough_left (L := L) hOB₂)).symm.trans
          (lineThrough_eq_of_mem hBO B.mem_line F.origin_mem)
      exact hB₂ (hl ▸ mem_lineThrough_right (L := L) hOB₂)
    have hQB_ne_QD : Q_B ≠ Q_D := by
      intro heq
      have hOB₂ := ne_of_mem_of_not_mem F.origin_mem hB₂
      have hm1 := lineAddStep1_mem_parallel_OB₁ hB₂ B
      have hm2 := lineAddStep1_mem_parallel_OB₁ hB₂ D
      change Q_B ∈ _ at hm1
      change Q_D ∈ _ at hm2
      rw [← heq] at hm2
      have hl_par : parallelThrough B.point (directionOf P (lineThrough (L := L) hOB₂)) =
          parallelThrough D.point (directionOf P (lineThrough (L := L) hOB₂)) :=
        (eq_parallelThrough_iff.mpr ⟨hm1, directionOf_parallelThrough _ _⟩).trans
          (eq_parallelThrough_iff.mpr ⟨hm2, directionOf_parallelThrough _ _⟩).symm
      have hB_mem_D :
          B.point ∈ parallelThrough D.point (directionOf P (lineThrough (L := L) hOB₂)) := by
        rw [← hl_par]; exact mem_parallelThrough _ _
      have hpar_eq :
          Parallel P (parallelThrough B.point (directionOf P (lineThrough (L := L) hOB₂)))
            F.line := by
        rw [hl_par]
        exact (parallel_parallelThrough_self D.point (lineThrough (L := L) hOB₂)).trans
          ((lineThrough_parallel_parallelThrough hDB.symm
            hB_mem_D (mem_parallelThrough D.point _)).symm.trans
            (lineThrough_parallel_of_mem hDB.symm B.mem_line D.mem_line))
      exact not_parallel_parallelThrough
        (directionOf_lineThrough_ne_of_not_mem F.origin_mem hB₂) B.point hpar_eq
    have hB₁_ne_QB : B₁ ≠ Q_B := by
      intro heq
      have hm : B₁ ∈ m₂ := by rw [heq]; exact lineAddStep1_mem_parallel_line hB₂ B
      have hl_eq : parallelThrough B₁ (directionOf P F.line) = m₂ :=
        (eq_parallelThrough_iff.mpr ⟨hm, directionOf_parallelThrough _ _⟩).symm
      exact hm₁m₂_ne hl_eq
    have hPA_ne_QD : P_A ≠ Q_D := by
      intro heq
      have hm : P_A ∈ m₂ := by rw [heq]; exact lineAddStep1_mem_parallel_line hB₂ D
      exact hm₁m₂_ne (hpar_m₁m₂.eq_of_mem (lineAddStep1_mem_parallel_line hB₁ A) hm)
    have hD_eq : D = lineAddAux hB₁ A B := rfl
    have hE_eq : E = lineAddAux hB₂ B C := add_eq_lineAddAux hB₂ B C
    have hS_eq : S = lineAddAux hB₂ D C := add_eq_lineAddAux hB₂ D C
    have hBB₁ := ne_of_mem_of_not_mem B.mem_line hB₁
    have hDP_A := ne_of_mem_of_not_mem D.mem_line (lineAddStep1_not_mem_line hB₁ A)
    have hBQ_B := ne_of_mem_of_not_mem B.mem_line (lineAddStep1_not_mem_line hB₂ B)
    have hDQ_D := ne_of_mem_of_not_mem D.mem_line (lineAddStep1_not_mem_line hB₂ D)
    have hD_mem_PA :
        D.point ∈ parallelThrough P_A (directionOf P (lineThrough (L := L) hBB₁)) :=
      lineAddAux_mem_parallel hB₁ A B
    have hpar1 : Parallel P (lineThrough (L := L) hB₁_ne_QB) (lineThrough (L := L) hPA_ne_QD) :=
      desargues_parallel_side hFm₁_ne.symm hFm₂_ne hm₁m₂_ne
        (mem_parallelThrough _ _) (lineAddStep1_mem_parallel_line hB₁ A)
        B.mem_line D.mem_line
        (lineAddStep1_mem_parallel_line hB₂ B) (lineAddStep1_mem_parallel_line hB₂ D)
        hP_ne_B₁.symm hDB.symm hQB_ne_QD
        hBB₁.symm hBQ_B hB₁_ne_QB
        hDP_A.symm hDQ_D hPA_ne_QD
        hpar_Fm₁.symm hpar_Fm₂
        ((lineThrough_symm (L := L) hBB₁) ▸ (lineThrough_parallel_parallelThrough hDP_A.symm
          (mem_parallelThrough P_A _) hD_mem_PA).symm)
        ((lineThrough_parallel_parallelThrough hBQ_B
          (mem_parallelThrough B.point _) (lineAddStep1_mem_parallel_OB₁ hB₂ B)).trans
          (lineThrough_parallel_parallelThrough hDQ_D
            (mem_parallelThrough D.point _) (lineAddStep1_mem_parallel_OB₁ hB₂ D)).symm)
    have hCB₂ := ne_of_mem_of_not_mem C.mem_line hB₂
    have hEQ_B := ne_of_mem_of_not_mem E.mem_line (lineAddStep1_not_mem_line hB₂ B)
    have hSQ_D := ne_of_mem_of_not_mem S.mem_line (lineAddStep1_not_mem_line hB₂ D)
    have hES : E.point ≠ S.point := by
      intro hESeq
      have hm1 : E.point ∈ parallelThrough Q_B (directionOf P (lineThrough (L := L) hCB₂)) :=
        hE_eq ▸ lineAddAux_mem_parallel hB₂ B C
      have hm2 : S.point ∈ parallelThrough Q_D (directionOf P (lineThrough (L := L) hCB₂)) :=
        hS_eq ▸ lineAddAux_mem_parallel hB₂ D C
      rw [← hESeq] at hm2
      have hpar_Q : Parallel P (lineThrough (L := L) hQB_ne_QD) (lineThrough (L := L) hCB₂) :=
        lineThrough_parallel_parallelThrough hQB_ne_QD
          ((eq_parallelThrough_iff.mpr ⟨hm1, directionOf_parallelThrough _ _⟩) ▸
            mem_parallelThrough _ _)
          ((eq_parallelThrough_iff.mpr ⟨hm2, directionOf_parallelThrough _ _⟩) ▸
            mem_parallelThrough _ _)
      have hl_m₂ : lineThrough (L := L) hQB_ne_QD = m₂ :=
        PartialLinear.eq_of_ne_point hQB_ne_QD
          (mem_lineThrough_left (L := L) _) (mem_lineThrough_right (L := L) _)
          (lineAddStep1_mem_parallel_line hB₂ B) (lineAddStep1_mem_parallel_line hB₂ D)
      have hpar_F_CB₂ : Parallel P F.line (lineThrough (L := L) hCB₂) :=
        hpar_Fm₂.trans (hl_m₂ ▸ hpar_Q)
      exact hB₂ (hpar_F_CB₂.eq_of_mem C.mem_line (mem_lineThrough_left (L := L) hCB₂) ▸
        mem_lineThrough_right (L := L) hCB₂)
    have hEB₁ := ne_of_mem_of_not_mem E.mem_line hB₁
    have hSP_A := ne_of_mem_of_not_mem S.mem_line (lineAddStep1_not_mem_line hB₁ A)
    have hpar2 : Parallel P (lineThrough (L := L) hEB₁) (lineThrough (L := L) hSP_A) :=
      desargues_parallel_side hFm₂_ne hm₁m₂_ne.symm hFm₁_ne
        E.mem_line S.mem_line
        (lineAddStep1_mem_parallel_line hB₂ B) (lineAddStep1_mem_parallel_line hB₂ D)
        (mem_parallelThrough _ _) (lineAddStep1_mem_parallel_line hB₁ A)
        hES hQB_ne_QD hP_ne_B₁.symm
        hEQ_B hB₁_ne_QB.symm hEB₁
        hSQ_D hPA_ne_QD.symm hSP_A
        hpar_Fm₂ hpar_m₁m₂.symm
        ((lineThrough_parallel_parallelThrough hEQ_B
          (hE_eq ▸ lineAddAux_mem_parallel hB₂ B C) (mem_parallelThrough Q_B _)).trans
          (lineThrough_parallel_parallelThrough hSQ_D
            (hS_eq ▸ lineAddAux_mem_parallel hB₂ D C) (mem_parallelThrough Q_D _)).symm)
        ((lineThrough_symm (L := L) hB₁_ne_QB).symm ▸
          (lineThrough_symm (L := L) hPA_ne_QD).symm ▸ hpar1)
    refine (eq_lineAddAux_iff hB₁).mpr ?_
    have hl_eq : lineThrough (L := L) hSP_A =
        parallelThrough P_A (directionOf P (lineThrough (L := L) hEB₁)) :=
      eq_parallelThrough_iff.mpr
        ⟨mem_lineThrough_right (L := L) hSP_A, directionOf_eq_iff.mpr hpar2.symm⟩
    rw [← hl_eq]; exact mem_lineThrough_left (L := L) hSP_A

/-- Associativity of geometric multiplication on `LineCoord F` (Section 1.2). -/
lemma lineCoord_mul_assoc {F : LineFrame P L} (A B C : LineCoord F) :
    (A * B) * C = A * (B * C) := by
  rcases eq_or_ne A 0 with rfl | hA0
  · simp
  rcases eq_or_ne A 1 with rfl | hA1
  · simp
  rcases eq_or_ne B 0 with rfl | hB0
  · simp
  rcases eq_or_ne B 1 with rfl | hB1
  · simp
  rcases eq_or_ne C 0 with rfl | hC0
  · simp
  rcases eq_or_ne C 1 with rfl | hC1
  · simp
  let B₁ := defaultAuxPoint F
  let hB₁ := defaultAuxPoint_not_mem F
  obtain ⟨B₂, hB₂, hl_ne⟩ := exists_aux_ray_ne F B₁ hB₁
  let lOB₁ := lineThrough (L := L) (ne_of_mem_of_not_mem F.origin_mem hB₁)
  let lOB₂ := lineThrough (L := L) (ne_of_mem_of_not_mem F.origin_mem hB₂)
  have hl1F : lOB₁ ≠ F.line := lineThrough_ne_of_not_mem _ hB₁
  have hl2F : lOB₂ ≠ F.line := lineThrough_ne_of_not_mem _ hB₂
  let D := A * B
  let E := B * C
  let S := D * C
  have hD0 : D ≠ 0 := lineMulAux_ne_zero hB₁ hA0 hB0
  have hE0 : E ≠ 0 := fun h ↦
    lineMulAux_ne_zero hB₂ hB0 hC0 ((mul_eq_lineMulAux hB₂ B C).symm.trans h)
  have hS0 : S ≠ 0 := fun h ↦
    lineMulAux_ne_zero hB₂ hD0 hC0 ((mul_eq_lineMulAux hB₂ D C).symm.trans h)
  let P_A := lineMulStep1 hB₁ A
  let Q_B := lineMulStep1 hB₂ B
  let Q_D := lineMulStep1 hB₂ D
  have hPA_ne_O := lineMulStep1_ne_origin_of_ne_zero hB₁ hA0
  have hPA_ne_B₁ := lineMulStep1_ne_aux_of_ne_one hB₁ hA1
  have hQB_ne_O := lineMulStep1_ne_origin_of_ne_zero hB₂ hB0
  have hQB_ne_B₂ := lineMulStep1_ne_aux_of_ne_one hB₂ hB1
  have hQD_ne_O := lineMulStep1_ne_origin_of_ne_zero hB₂ hD0
  have hDB : D.point ≠ B.point :=
    fun h ↦ lineMulAux_ne_right hB₁ hA1 hB0 (LineCoord.ext h)
  have hQB_ne_QD : Q_B ≠ Q_D := by
    intro heq
    have hIB₂ := ne_of_mem_of_not_mem F.unit_mem hB₂
    have hm1 : Q_B ∈ parallelThrough B.point (directionOf P (lineThrough (L := L) hIB₂)) :=
      lineMulStep1_mem_parallel_IB₁ hB₂ B
    have hm2 : Q_D ∈ parallelThrough D.point (directionOf P (lineThrough (L := L) hIB₂)) :=
      lineMulStep1_mem_parallel_IB₁ hB₂ D
    rw [← heq] at hm2
    have hD_mem_B :
        D.point ∈ parallelThrough B.point (directionOf P (lineThrough (L := L) hIB₂)) := by
      have hl_par1 := eq_parallelThrough_iff.mpr
        ⟨hm1, directionOf_parallelThrough B.point (directionOf P (lineThrough (L := L) hIB₂))⟩
      have hl_par2 := eq_parallelThrough_iff.mpr
        ⟨hm2, directionOf_parallelThrough D.point (directionOf P (lineThrough (L := L) hIB₂))⟩
      rw [hl_par1, ← hl_par2]; exact mem_parallelThrough D.point _
    have hpar := (lineThrough_parallel_parallelThrough hDB.symm
      (mem_parallelThrough B.point _) hD_mem_B).symm.trans
      (lineThrough_parallel_of_mem hDB.symm B.mem_line D.mem_line)
    exact hB₂ (hpar.eq_of_mem (mem_lineThrough_left (L := L) hIB₂) F.unit_mem ▸
      mem_lineThrough_right (L := L) hIB₂)
  have hB₁_ne_QB : B₁ ≠ Q_B := fun heq ↦ by
    have hB₁_mem2 : B₁ ∈ lOB₂ := by
      have hm := lineMulStep1_mem_OB₁ hB₂ B
      change Q_B ∈ _ at hm
      rw [← heq] at hm; exact hm
    have hB₁_eq_O : B₁ = F.origin :=
      PartialLinear.eq_of_ne_line (p₁ := B₁) (p₂ := F.origin) hl_ne
        (mem_lineThrough_right (L := L) (ne_of_mem_of_not_mem F.origin_mem hB₁))
        (mem_lineThrough_left (ne_of_mem_of_not_mem F.origin_mem hB₁))
        hB₁_mem2 (mem_lineThrough_left _)
    rw [heq] at hB₁_eq_O
    exact hQB_ne_O hB₁_eq_O
  have hPA_ne_QD : P_A ≠ Q_D := fun heq ↦ by
    have hPA_mem : P_A ∈ lOB₂ := by
      have hm := lineMulStep1_mem_OB₁ hB₂ D
      change Q_D ∈ _ at hm
      rw [← heq] at hm; exact hm
    exact hPA_ne_O (PartialLinear.eq_of_ne_line hl_ne
      (lineMulStep1_mem_OB₁ hB₁ A) (mem_lineThrough_left _)
      hPA_mem (mem_lineThrough_left _))
  have hD_eq : D = lineMulAux hB₁ A B := rfl
  have hE_eq : E = lineMulAux hB₂ B C := mul_eq_lineMulAux hB₂ B C
  have hS_eq : S = lineMulAux hB₂ D C := mul_eq_lineMulAux hB₂ D C
  have hBB₁ := ne_of_mem_of_not_mem B.mem_line hB₁
  have hDP_A := ne_of_mem_of_not_mem D.mem_line (lineMulStep1_not_mem_line hB₁ hA0)
  have hBQ_B := ne_of_mem_of_not_mem B.mem_line (lineMulStep1_not_mem_line hB₂ hB0)
  have hDQ_D := ne_of_mem_of_not_mem D.mem_line (lineMulStep1_not_mem_line hB₂ hD0)
  have hD_mem_PA :
      D.point ∈ parallelThrough P_A (directionOf P (lineThrough (L := L) hBB₁)) :=
    lineMulAux_mem_parallel hB₁ A B
  have hpar1 : Parallel P (lineThrough (L := L) hB₁_ne_QB) (lineThrough (L := L) hPA_ne_QD) :=
    desargues_central_side hl1F hl2F.symm hl_ne
      (mem_lineThrough_right (L := L) _) (lineMulStep1_mem_OB₁ hB₁ A)
      B.mem_line D.mem_line
      (lineMulStep1_mem_OB₁ hB₂ B) (lineMulStep1_mem_OB₁ hB₂ D)
      hPA_ne_B₁.symm hDB.symm hQB_ne_QD
      hBB₁.symm hBQ_B hB₁_ne_QB
      hDP_A.symm hDQ_D hPA_ne_QD
      (mem_lineThrough_left (L := L) _) F.origin_mem (mem_lineThrough_left (L := L) _)
      ((lineThrough_symm (L := L) hBB₁) ▸ (lineThrough_parallel_parallelThrough hDP_A.symm
        (mem_parallelThrough P_A _) hD_mem_PA).symm)
      ((lineThrough_parallel_parallelThrough hBQ_B
        (mem_parallelThrough B.point _) (lineMulStep1_mem_parallel_IB₁ hB₂ B)).trans
        (lineThrough_parallel_parallelThrough hDQ_D
          (mem_parallelThrough D.point _) (lineMulStep1_mem_parallel_IB₁ hB₂ D)).symm)
  have hCB₂ := ne_of_mem_of_not_mem C.mem_line hB₂
  have hEQ_B := ne_of_mem_of_not_mem E.mem_line (lineMulStep1_not_mem_line hB₂ hB0)
  have hSQ_D := ne_of_mem_of_not_mem S.mem_line (lineMulStep1_not_mem_line hB₂ hD0)
  have hES : E.point ≠ S.point := by
    intro hESeq
    have hm1 : E.point ∈ parallelThrough Q_B (directionOf P (lineThrough (L := L) hCB₂)) :=
      hE_eq ▸ lineMulAux_mem_parallel hB₂ B C
    have hm2 : S.point ∈ parallelThrough Q_D (directionOf P (lineThrough (L := L) hCB₂)) :=
      hS_eq ▸ lineMulAux_mem_parallel hB₂ D C
    rw [← hESeq] at hm2
    have hpar_Q : Parallel P (lineThrough (L := L) hQB_ne_QD) (lineThrough (L := L) hCB₂) :=
      lineThrough_parallel_parallelThrough hQB_ne_QD
        ((eq_parallelThrough_iff.mpr ⟨hm1, directionOf_parallelThrough _ _⟩) ▸
          mem_parallelThrough _ _)
        ((eq_parallelThrough_iff.mpr ⟨hm2, directionOf_parallelThrough _ _⟩) ▸
          mem_parallelThrough _ _)
    have hl_lOB₂ : lineThrough (L := L) hQB_ne_QD = lOB₂ :=
      PartialLinear.eq_of_ne_point hQB_ne_QD
        (mem_lineThrough_left (L := L) _) (mem_lineThrough_right (L := L) _)
        (lineMulStep1_mem_OB₁ hB₂ B) (lineMulStep1_mem_OB₁ hB₂ D)
    have heq := (hl_lOB₂ ▸ hpar_Q).eq_of_mem
      (mem_lineThrough_right (L := L) _) (mem_lineThrough_right (L := L) hCB₂)
    exact hC0 (LineCoord.ext (PartialLinear.eq_of_ne_line hl2F
      (by rw [heq]; exact mem_lineThrough_left (L := L) hCB₂)
      (mem_lineThrough_left (L := L) _)
      C.mem_line F.origin_mem))
  have hEB₁ := ne_of_mem_of_not_mem E.mem_line hB₁
  have hSP_A := ne_of_mem_of_not_mem S.mem_line (lineMulStep1_not_mem_line hB₁ hA0)
  have hE_mem_QB :
      E.point ∈ parallelThrough Q_B (directionOf P (lineThrough (L := L) hCB₂)) :=
    hE_eq ▸ lineMulAux_mem_parallel hB₂ B C
  have hS_mem_QD :
      S.point ∈ parallelThrough Q_D (directionOf P (lineThrough (L := L) hCB₂)) :=
    hS_eq ▸ lineMulAux_mem_parallel hB₂ D C
  have hpar2 : Parallel P (lineThrough (L := L) hEB₁) (lineThrough (L := L) hSP_A) :=
    desargues_central_side hl2F.symm hl_ne.symm hl1F.symm
      E.mem_line S.mem_line
      (lineMulStep1_mem_OB₁ hB₂ B) (lineMulStep1_mem_OB₁ hB₂ D)
      (mem_lineThrough_right (L := L) _) (lineMulStep1_mem_OB₁ hB₁ A)
      hES hQB_ne_QD hPA_ne_B₁.symm
      hEQ_B hB₁_ne_QB.symm hEB₁
      hSQ_D hPA_ne_QD.symm hSP_A
      F.origin_mem (mem_lineThrough_left (L := L) _) (mem_lineThrough_left (L := L) _)
      ((lineThrough_parallel_parallelThrough hEQ_B hE_mem_QB (mem_parallelThrough Q_B _)).trans
        (lineThrough_parallel_parallelThrough hSQ_D hS_mem_QD (mem_parallelThrough Q_D _)).symm)
      ((lineThrough_symm (L := L) hB₁_ne_QB).symm ▸
        (lineThrough_symm (L := L) hPA_ne_QD).symm ▸ hpar1)
  refine (eq_lineMulAux_iff hB₁).mpr ?_
  have hl_eq : lineThrough (L := L) hSP_A =
      parallelThrough P_A (directionOf P (lineThrough (L := L) hEB₁)) :=
    eq_parallelThrough_iff.mpr
      ⟨mem_lineThrough_right (L := L) hSP_A, directionOf_eq_iff.mpr hpar2.symm⟩
  rw [← hl_eq]; exact mem_lineThrough_left (L := L) hSP_A

/-- Left distributivity of geometric multiplication over addition on `LineCoord F` (Section 1.2). -/
lemma lineCoord_left_distrib {F : LineFrame P L} (A B C : LineCoord F) :
    A * (B + C) = A * B + A * C := by
  rcases eq_or_ne A 0 with rfl | hA0
  · simp
  rcases eq_or_ne A 1 with rfl | hA1
  · simp
  rcases eq_or_ne B 0 with rfl | hB0
  · simp
  rcases eq_or_ne C 0 with rfl | hC0
  · simp
  let B₁ := defaultAuxPoint F
  let hB₁ := defaultAuxPoint_not_mem F
  let P_A := lineMulStep1 hB₁ A
  have hPA_not_F := lineMulStep1_not_mem_line hB₁ hA0
  have hPA_ne_O := lineMulStep1_ne_origin_of_ne_zero hB₁ hA0
  have hPA_ne_B₁ := lineMulStep1_ne_aux_of_ne_one hB₁ hA1
  let lOB₁ := lineThrough (L := L) (ne_of_mem_of_not_mem F.origin_mem hB₁)
  have hl_OB₁_PA :
      lineThrough (L := L) (ne_of_mem_of_not_mem F.origin_mem hPA_not_F) = lOB₁ :=
    lineThrough_eq_of_mem hPA_ne_O.symm
      (mem_lineThrough_left (L := L) _) (lineMulStep1_mem_OB₁ hB₁ A)
  let E := B + C
  let D₁ := A * B
  let D₂ := A * C
  have hD₁0 : D₁ ≠ 0 := lineMulAux_ne_zero hB₁ hA0 hB0
  have hD₂0 : D₂ ≠ 0 := lineMulAux_ne_zero hB₁ hA0 hC0
  let Q_B := lineAddStep1 hB₁ B
  let R_D₁ := lineAddStep1 hPA_not_F D₁
  have hQB_not_F := lineAddStep1_not_mem_line hB₁ B
  have hQB_ne_B₁ := lineAddStep1_ne_aux hB₁ hB0
  have hO_QB := ne_of_mem_of_not_mem F.origin_mem hQB_not_F
  have hl_OQB_OB₁ : lineThrough (L := L) hO_QB ≠ lOB₁ := by
    intro heq
    have hQB_m₁ : Q_B ∈ parallelThrough B₁ (directionOf P F.line) :=
      lineAddStep1_mem_parallel_line hB₁ B
    have hQB_OB₁ : Q_B ∈ lOB₁ := heq ▸ mem_lineThrough_right (L := L) hO_QB
    have hne_m₁ : parallelThrough B₁ (directionOf P F.line) ≠ lOB₁ := fun h ↦
      directionOf_lineThrough_ne_of_not_mem F.origin_mem hB₁
        ((congrArg (directionOf P) h).symm.trans
          (directionOf_parallelThrough B₁ (directionOf P F.line)))
    exact hQB_ne_B₁ (PartialLinear.eq_of_ne_line hne_m₁
      hQB_m₁ (mem_parallelThrough _ _) hQB_OB₁ (mem_lineThrough_right (L := L) _))
  have hnot_par_R' : ¬ Parallel P (lineThrough (L := L) hO_QB)
      (parallelThrough D₁.point (directionOf P
        (lineThrough (L := L) (ne_of_mem_of_not_mem F.origin_mem hPA_not_F)))) := by
    intro hpar
    have hpar' : Parallel P (lineThrough (L := L) hO_QB) lOB₁ :=
      hl_OB₁_PA ▸ hpar.trans (parallel_parallelThrough_self D₁.point _)
    exact hl_OQB_OB₁ (hpar'.eq_of_mem (mem_lineThrough_left (L := L) hO_QB)
      (mem_lineThrough_left (L := L) _))
  let R' := AffinePlane.interPoint hnot_par_R'
  have hR'_OQB : R' ∈ lineThrough (L := L) hO_QB := AffinePlane.interPoint_mem_left _
  have hR'_par : R' ∈ parallelThrough D₁.point (directionOf P
      (lineThrough (L := L) (ne_of_mem_of_not_mem F.origin_mem hPA_not_F))) :=
    AffinePlane.interPoint_mem_right _
  have hR'_ne_PA : R' ≠ P_A := fun heq ↦ by
    have hPA_OQB : P_A ∈ lineThrough (L := L) hO_QB := by rw [← heq]; exact hR'_OQB
    exact hl_OQB_OB₁ (PartialLinear.eq_of_ne_point hPA_ne_O.symm
      (mem_lineThrough_left (L := L) hO_QB) hPA_OQB
      (mem_lineThrough_left (L := L) _) (lineMulStep1_mem_OB₁ hB₁ A))
  have hR'_ne_D₁ : R' ≠ D₁.point := by
    intro heq
    have hD₁_OQB : D₁.point ∈ lineThrough (L := L) hO_QB := by rw [← heq]; exact hR'_OQB
    have hD₁O : D₁.point ≠ F.origin := fun h ↦ hD₁0 (LineCoord.ext h)
    exact lineThrough_ne_of_not_mem hO_QB hQB_not_F
      (PartialLinear.eq_of_ne_point hD₁O hD₁_OQB (mem_lineThrough_left (L := L) hO_QB)
        D₁.mem_line F.origin_mem)
  have hQB_ne_R' : Q_B ≠ R' := by
    intro heq
    have hQB_par : Q_B ∈ parallelThrough D₁.point (directionOf P
        (lineThrough (L := L) (ne_of_mem_of_not_mem F.origin_mem hPA_not_F))) := by
      rw [heq]; exact hR'_par
    have hl_par := (eq_parallelThrough_iff.mpr
      ⟨lineAddStep1_mem_parallel_OB₁ hB₁ B, directionOf_parallelThrough _ _⟩).trans
      (eq_parallelThrough_iff.mpr
        ⟨hl_OB₁_PA ▸ hQB_par, directionOf_parallelThrough _ _⟩).symm
    have hB_mem_D₁ :
        B.point ∈ parallelThrough D₁.point (directionOf P lOB₁) := by
      rw [← hl_par]; exact mem_parallelThrough _ _
    have hDB₁ : D₁.point ≠ B.point :=
      fun h ↦ lineMulAux_ne_right hB₁ hA1 hB0 (LineCoord.ext h)
    have hpar_eq : Parallel P (parallelThrough D₁.point (directionOf P lOB₁)) F.line :=
      (parallel_parallelThrough_self D₁.point lOB₁).trans
        ((lineThrough_parallel_parallelThrough hDB₁.symm hB_mem_D₁
          (mem_parallelThrough D₁.point _)).symm.trans
          (lineThrough_parallel_of_mem hDB₁.symm B.mem_line D₁.mem_line))
    exact not_parallel_parallelThrough
      (directionOf_lineThrough_ne_of_not_mem F.origin_mem hB₁) D₁.point hpar_eq
  have hBB₁ := ne_of_mem_of_not_mem B.mem_line hB₁
  have hD₁PA := ne_of_mem_of_not_mem D₁.mem_line hPA_not_F
  have hBQ_B := ne_of_mem_of_not_mem B.mem_line hQB_not_F
  have hD₁_mem_PA :
      D₁.point ∈ parallelThrough P_A (directionOf P (lineThrough (L := L) hBB₁)) :=
    lineMulAux_mem_parallel hB₁ A B
  have hpar_B₁QB_PAR' :
      Parallel P (lineThrough (L := L) hQB_ne_B₁.symm) (lineThrough (L := L) hR'_ne_PA.symm) := by
    have hside2_r : Parallel P (lineThrough (L := L) hR'_ne_D₁.symm) lOB₁ := by
      rw [← hl_OB₁_PA]
      exact lineThrough_parallel_parallelThrough hR'_ne_D₁.symm
        (mem_parallelThrough D₁.point _) hR'_par
    have hpar_step : Parallel P (lineThrough (L := L) hBQ_B) lOB₁ := by
      have hd := directionOf_eq_iff.mpr
        (lineThrough_parallel_parallelThrough hBQ_B
          (mem_parallelThrough B.point _) (lineAddStep1_mem_parallel_OB₁ hB₁ B))
      exact directionOf_eq_iff.mp hd
    exact desargues_central_side
      (lineThrough_ne_of_not_mem (ne_of_mem_of_not_mem F.origin_mem hB₁) hB₁)
      (lineThrough_ne_of_not_mem hO_QB hQB_not_F).symm
      hl_OQB_OB₁.symm
      (mem_lineThrough_right (L := L) _) (lineMulStep1_mem_OB₁ hB₁ A)
      B.mem_line D₁.mem_line
      (mem_lineThrough_right (L := L) hO_QB) hR'_OQB
      hPA_ne_B₁.symm (fun h ↦ lineMulAux_ne_right hB₁ hA1 hB0 (LineCoord.ext h.symm)) hQB_ne_R'
      hBB₁.symm hBQ_B hQB_ne_B₁.symm
      hD₁PA.symm hR'_ne_D₁.symm hR'_ne_PA.symm
      (mem_lineThrough_left (L := L) _) F.origin_mem (mem_lineThrough_left (L := L) hO_QB)
      (by
        convert (lineThrough_parallel_parallelThrough hD₁PA.symm
          (mem_parallelThrough P_A _) hD₁_mem_PA).symm using 1
        exact lineThrough_eq_of_mem hBB₁.symm
          (mem_lineThrough_right (L := L) hBB₁) (mem_lineThrough_left (L := L) hBB₁))
      (hpar_step.trans hside2_r.symm)
  have hR'_eq : R' = R_D₁ := by
    refine (AffinePlane.eq_interPoint_iff _).mpr ⟨?_, hR'_par⟩
    have hpar := hpar_B₁QB_PAR'.symm.trans
      (lineThrough_parallel_parallelThrough hQB_ne_B₁.symm
        (mem_parallelThrough B₁ _) (lineAddStep1_mem_parallel_line hB₁ B))
    have hl := eq_parallelThrough_iff.mpr
      ⟨mem_lineThrough_left (L := L) hR'_ne_PA.symm, directionOf_eq_iff.mpr hpar⟩
    rw [← hl]; exact mem_lineThrough_right (L := L) hR'_ne_PA.symm
  have hRD₁_OQB : R_D₁ ∈ lineThrough (L := L) hO_QB := hR'_eq ▸ hR'_OQB
  have hCB₁ := ne_of_mem_of_not_mem C.mem_line hB₁
  have hD₂PA := ne_of_mem_of_not_mem D₂.mem_line hPA_not_F
  have hD₂_mem_PA :
      D₂.point ∈ parallelThrough P_A (directionOf P (lineThrough (L := L) hCB₁)) :=
    lineMulAux_mem_parallel hB₁ A C
  have hpar_B₁C_PAD₂ :
      Parallel P (lineThrough (L := L) hCB₁) (lineThrough (L := L) hD₂PA.symm) :=
    (lineThrough_parallel_parallelThrough hD₂PA.symm (mem_parallelThrough P_A _) hD₂_mem_PA).symm
  rcases eq_or_ne E 0 with hE0 | hE0
  · change A * E = D₁ + D₂
    rw [hE0, lineCoord_mul_zero, add_eq_lineAddAux hPA_not_F]
    refine (eq_lineAddAux_iff hPA_not_F).mpr ?_
    have hO_mem_QB :
        F.origin ∈ parallelThrough Q_B (directionOf P (lineThrough (L := L) hCB₁)) := by
      have hm := lineAddAux_mem_parallel hB₁ B C
      change E.point ∈ _ at hm
      rw [hE0] at hm; exact hm
    have hl_QB_CB₁ : lineThrough (L := L) hO_QB =
        parallelThrough Q_B (directionOf P (lineThrough (L := L) hCB₁)) :=
      lineThrough_eq_of_mem hO_QB hO_mem_QB (mem_parallelThrough Q_B _)
    have hpar_OQB : Parallel P (lineThrough (L := L) hO_QB) (lineThrough (L := L) hD₂PA.symm) :=
      (directionOf_eq_iff.mp
        ((congrArg (directionOf P) hl_QB_CB₁).trans (directionOf_parallelThrough _ _))).trans
        hpar_B₁C_PAD₂
    have hRD₁_ne_O : R_D₁ ≠ F.origin := fun heq ↦ by
      have hm : R_D₁ ∈ F.line := by rw [heq]; exact F.origin_mem
      exact lineAddStep1_not_mem_line hPA_not_F D₁ hm
    have hl_RD₁ : lineThrough (L := L) hRD₁_ne_O =
        parallelThrough R_D₁ (directionOf P (lineThrough (L := L) hD₂PA.symm)) :=
      eq_parallelThrough_iff.mpr ⟨mem_lineThrough_left (L := L) _,
        directionOf_eq_iff.mpr ((lineThrough_eq_of_mem hRD₁_ne_O hRD₁_OQB
          (mem_lineThrough_left (L := L) hO_QB)) ▸ hpar_OQB)⟩
    have hres : F.origin ∈
        parallelThrough R_D₁ (directionOf P (lineThrough (L := L) hD₂PA.symm)) :=
      hl_RD₁ ▸ mem_lineThrough_right (L := L) hRD₁_ne_O
    rw [lineThrough_symm (L := L) hD₂PA] at hres
    exact hres
  · have hQB_ne_RD₁ : Q_B ≠ R_D₁ := by
      intro heq
      have hPA_m₁ : P_A ∈ parallelThrough B₁ (directionOf P F.line) := by
        have hm := lineAddStep1_mem_parallel_line hPA_not_F D₁
        change R_D₁ ∈ _ at hm
        rw [← heq] at hm
        have hl1 : parallelThrough B₁ (directionOf P F.line) =
            parallelThrough Q_B (directionOf P F.line) :=
          eq_parallelThrough_iff.mpr
            ⟨lineAddStep1_mem_parallel_line hB₁ B, directionOf_parallelThrough _ _⟩
        have hl2 : parallelThrough P_A (directionOf P F.line) =
            parallelThrough Q_B (directionOf P F.line) :=
          eq_parallelThrough_iff.mpr ⟨hm, directionOf_parallelThrough _ _⟩
        rw [hl1, ← hl2]; exact mem_parallelThrough P_A _
      have hne_m₁ : parallelThrough B₁ (directionOf P F.line) ≠ lOB₁ := fun h ↦
        directionOf_lineThrough_ne_of_not_mem F.origin_mem hB₁
          ((congrArg (directionOf P) h).symm.trans
            (directionOf_parallelThrough B₁ (directionOf P F.line)))
      exact hPA_ne_B₁ (PartialLinear.eq_of_ne_line hne_m₁
        hPA_m₁ (mem_parallelThrough _ _)
        (lineMulStep1_mem_OB₁ hB₁ A) (mem_lineThrough_right (L := L) _))
    have hRD₁_ne_PA : R_D₁ ≠ P_A := hR'_eq ▸ hR'_ne_PA
    have hstep : ∀ {X : LineCoord F} (hX0 : X ≠ 0),
        Parallel P
          (lineThrough (L := L) (ne_of_mem_of_not_mem X.mem_line hQB_not_F).symm)
          (lineThrough (L := L)
            (ne_of_mem_of_not_mem (A * X).mem_line
              (lineAddStep1_not_mem_line hPA_not_F D₁)).symm) := by
      intro X hX0
      have hXB₁ := ne_of_mem_of_not_mem X.mem_line hB₁
      have hAXPA := ne_of_mem_of_not_mem (A * X).mem_line hPA_not_F
      have hQBX := ne_of_mem_of_not_mem X.mem_line hQB_not_F
      have hRD₁AX := ne_of_mem_of_not_mem (A * X).mem_line
        (lineAddStep1_not_mem_line hPA_not_F D₁)
      have hAX_mem_PA :
          (A * X).point ∈ parallelThrough P_A (directionOf P (lineThrough (L := L) hXB₁)) :=
        lineMulAux_mem_parallel hB₁ A X
      have hside2 : Parallel P (lineThrough (L := L) hXB₁.symm) (lineThrough (L := L) hAXPA.symm) :=
        (lineThrough_symm (L := L) hXB₁) ▸
          (lineThrough_parallel_parallelThrough hAXPA.symm
            (mem_parallelThrough P_A _) hAX_mem_PA).symm
      exact desargues_central_side
        hl_OQB_OB₁
        (lineThrough_ne_of_not_mem (ne_of_mem_of_not_mem F.origin_mem hB₁) hB₁)
        (lineThrough_ne_of_not_mem hO_QB hQB_not_F)
        (mem_lineThrough_right (L := L) hO_QB) hRD₁_OQB
        (mem_lineThrough_right (L := L) _) (lineMulStep1_mem_OB₁ hB₁ A)
        X.mem_line (A * X).mem_line
        hQB_ne_RD₁ hPA_ne_B₁.symm
        (fun h ↦ lineMulAux_ne_right hB₁ hA1 hX0 (LineCoord.ext h.symm))
        hQB_ne_B₁ hXB₁.symm hQBX.symm
        hRD₁_ne_PA hAXPA.symm hRD₁AX.symm
        (mem_lineThrough_left (L := L) hO_QB) (mem_lineThrough_left (L := L) _) F.origin_mem
        ((lineThrough_parallel_parallelThrough hQB_ne_B₁
          (lineAddStep1_mem_parallel_line hB₁ B) (mem_parallelThrough B₁ _)).trans
          (lineThrough_parallel_parallelThrough hRD₁_ne_PA
            (lineAddStep1_mem_parallel_line hPA_not_F D₁) (mem_parallelThrough P_A _)).symm)
        hside2
    have hQBE := ne_of_mem_of_not_mem E.mem_line hQB_not_F
    have hRD₁AE := ne_of_mem_of_not_mem (A * E).mem_line
      (lineAddStep1_not_mem_line hPA_not_F D₁)
    have hpar_QBE_CB₁ : Parallel P (lineThrough (L := L) hQBE.symm) (lineThrough (L := L) hCB₁) :=
      lineThrough_parallel_parallelThrough hQBE.symm
        (mem_parallelThrough Q_B _) (lineAddAux_mem_parallel hB₁ B C)
    have hpar_final :
        Parallel P (lineThrough (L := L) hRD₁AE.symm) (lineThrough (L := L) hD₂PA.symm) :=
      (hstep hE0).symm.trans (hpar_QBE_CB₁.trans hpar_B₁C_PAD₂)
    conv_rhs => rw [add_eq_lineAddAux hPA_not_F]
    refine (eq_lineAddAux_iff hPA_not_F).mpr ?_
    have hl_eq : lineThrough (L := L) hRD₁AE.symm =
        parallelThrough R_D₁ (directionOf P (lineThrough (L := L) hD₂PA.symm)) :=
      eq_parallelThrough_iff.mpr
        ⟨mem_lineThrough_left (L := L) hRD₁AE.symm, directionOf_eq_iff.mpr hpar_final⟩
    have hres : (A * E).point ∈
        parallelThrough R_D₁ (directionOf P (lineThrough (L := L) hD₂PA.symm)) :=
      hl_eq ▸ mem_lineThrough_right (L := L) hRD₁AE.symm
    rw [lineThrough_symm (L := L) hD₂PA] at hres
    exact hres

private def sameOriginLinePoint {F₁ F₂ : LineFrame P L} (hL : F₁.line = F₂.line)
    (X : LineCoord F₁) : LineCoord F₂ where
  point := X.point
  mem_line := hL ▸ X.mem_line

private lemma sameOriginLinePoint_add {F₁ F₂ : LineFrame P L}
    (hL : F₁.line = F₂.line) (hO : F₁.origin = F₂.origin)
    (A B : LineCoord F₁) :
    sameOriginLinePoint hL (A + B) = sameOriginLinePoint hL A + sameOriginLinePoint hL B := by
  obtain ⟨B₁, hB₁⟩ := exists_not_mem_line (P := P) F₁.line
  have hB₁' : B₁ ∉ F₂.line := hL ▸ hB₁
  rw [add_eq_lineAddAux hB₁, add_eq_lineAddAux hB₁']
  rcases F₁ with ⟨l1, o1, u1, _, _, _⟩
  rcases F₂ with ⟨l2, o2, u2, _, _, _⟩
  dsimp only at hL hO
  subst hL hO
  rfl

/-- Right distributivity of geometric multiplication over addition on `LineCoord F` (Section 1.2),
proven by factoring right-multiplication `X ↦ X * C` as the composition of two parallel
projections (`F.line → O B₁ → F.line`). -/
lemma lineCoord_right_distrib {F : LineFrame P L} (A B C : LineCoord F) :
    (A + B) * C = A * C + B * C := by
  rcases eq_or_ne C 0 with rfl | hC0
  · simp
  let B₁ := defaultAuxPoint F
  let hB₁ := defaultAuxPoint_not_mem F
  let lOB₁ := lineThrough (L := L) (ne_of_mem_of_not_mem F.origin_mem hB₁)
  let d₁ := directionOf P (lineThrough (L := L) (ne_of_mem_of_not_mem F.unit_mem hB₁))
  have hd₁_F : d₁ ≠ directionOf P F.line :=
    directionOf_lineThrough_ne_of_not_mem F.unit_mem hB₁
  have hd₁_OB₁ : d₁ ≠ directionOf P lOB₁ :=
    directionOf_lineThrough_ne_lineThrough F.origin_ne_unit.symm F.unit_mem F.origin_mem hB₁
  let d₂ := directionOf P (lineThrough (L := L) (ne_of_mem_of_not_mem C.mem_line hB₁))
  have hd₂_OB₁ : d₂ ≠ directionOf P lOB₁ :=
    directionOf_lineThrough_ne_lineThrough
      (fun h ↦ hC0 (LineCoord.ext h)) C.mem_line F.origin_mem hB₁
  have hd₂_F : d₂ ≠ directionOf P F.line :=
    directionOf_lineThrough_ne_of_not_mem C.mem_line hB₁
  let F₁ := F.parallelProj lOB₁ d₁ hd₁_F hd₁_OB₁
  let F₂ := F₁.parallelProj F.line d₂ hd₂_OB₁ hd₂_F
  have hL₂ : F₂.line = F.line := rfl
  have hO₁ : F₁.origin = F.origin :=
    parallelProjPoint_self_of_mem hd₁_OB₁ (mem_lineThrough_left _)
  have hO₂ : F₂.origin = F.origin := by
    change parallelProjPoint F.line d₂ hd₂_F F₁.origin = F.origin
    rw [hO₁]; exact parallelProjPoint_self_of_mem hd₂_F F.origin_mem
  let ψ₁ := LineCoord.parallelProj F lOB₁ d₁ hd₁_F hd₁_OB₁
  let ψ₂ := LineCoord.parallelProj F₁ F.line d₂ hd₂_OB₁ hd₂_F
  have hψ₁ : ∀ X : LineCoord F, (ψ₁ X).point = lineMulStep1 hB₁ X := fun X ↦
    ((AffinePlane.eq_interPoint_iff (not_parallel_parallelThrough hd₁_OB₁ X.point)).mpr
      ⟨lineMulStep1_mem_parallel_IB₁ hB₁ X, lineMulStep1_mem_OB₁ hB₁ X⟩).symm
  have hψ₂ : ∀ X : LineCoord F, sameOriginLinePoint hL₂ (ψ₂ (ψ₁ X)) = X * C := fun X ↦ by
    ext
    change parallelProjPoint F.line d₂ hd₂_F (ψ₁ X).point = (lineMulAux hB₁ X C).point
    rw [hψ₁ X]
    exact ((AffinePlane.eq_interPoint_iff (not_parallel_parallelThrough hd₂_F _)).mpr
      ⟨lineMulAux_mem_parallel hB₁ X C, (lineMulAux hB₁ X C).mem_line⟩).symm
  calc
    (A + B) * C = sameOriginLinePoint hL₂ (ψ₂ (ψ₁ (A + B))) := (hψ₂ (A + B)).symm
    _ = sameOriginLinePoint hL₂ (ψ₂ (ψ₁ A + ψ₁ B)) := by
      rw [parallelProj_add F lOB₁ d₁ hd₁_F hd₁_OB₁ A B]
    _ = sameOriginLinePoint hL₂ (ψ₂ (ψ₁ A) + ψ₂ (ψ₁ B)) := by
      rw [parallelProj_add F₁ F.line d₂ hd₂_OB₁ hd₂_F (ψ₁ A) (ψ₁ B)]
    _ = sameOriginLinePoint hL₂ (ψ₂ (ψ₁ A)) + sameOriginLinePoint hL₂ (ψ₂ (ψ₁ B)) :=
      sameOriginLinePoint_add hL₂ hO₂ (ψ₂ (ψ₁ A)) (ψ₂ (ψ₁ B))
    _ = A * C + B * C := by rw [hψ₂ A, hψ₂ B]

private lemma lineCoord_add_right_cancel {F : LineFrame P L} {A B C : LineCoord F}
    (h : A + C = B + C) : A = B := by
  have hneg_eq : -(-C) = C := by
    have h1 : (-(-C) + -C) + C = 0 + C := congrArg (· + C) (lineCoord_neg_add_cancel (-C))
    rwa [lineCoord_add_assoc, lineCoord_neg_add_cancel,
      lineCoord_add_zero, lineCoord_zero_add] at h1
  have hneg : C + -C = 0 := by
    have h1 := lineCoord_neg_add_cancel (-C)
    rwa [hneg_eq] at h1
  have h2 : (A + C) + -C = (B + C) + -C := congrArg (· + -C) h
  rw [lineCoord_add_assoc, lineCoord_add_assoc, hneg, lineCoord_add_zero, lineCoord_add_zero] at h2
  exact h2

private lemma lineCoord_add_left_cancel {F : LineFrame P L} {A B C : LineCoord F}
    (h : C + A = C + B) : A = B := by
  have h2 : -C + (C + A) = -C + (C + B) := congrArg (-C + ·) h
  rw [← lineCoord_add_assoc, ← lineCoord_add_assoc, lineCoord_neg_add_cancel,
    lineCoord_zero_add, lineCoord_zero_add] at h2
  exact h2

/-- Commutativity of geometric addition on `LineCoord F` (Section 1.2), deduced from
associativity and left/right distributivity by expanding `(1 + 1) * (A + B)` in two ways. -/
lemma lineCoord_add_comm {F : LineFrame P L} (A B : LineCoord F) :
    A + B = B + A := by
  have h1 : ((1 : LineCoord F) + 1) * (A + B) = (A + A) + (B + B) := by
    rw [lineCoord_left_distrib, lineCoord_right_distrib, lineCoord_right_distrib,
      lineCoord_one_mul, lineCoord_one_mul]
  have h2 : ((1 : LineCoord F) + 1) * (A + B) = (A + B) + (A + B) := by
    rw [lineCoord_right_distrib, lineCoord_one_mul]
  have h3 : A + ((A + B) + B) = A + ((B + A) + B) := by
    calc
      A + ((A + B) + B) = (A + (A + B)) + B := (lineCoord_add_assoc A (A + B) B).symm
      _ = (A + A) + (B + B) := by rw [← lineCoord_add_assoc A A B, lineCoord_add_assoc]
      _ = (A + B) + (A + B) := h1.symm.trans h2
      _ = A + (B + (A + B)) := lineCoord_add_assoc A B (A + B)
      _ = A + ((B + A) + B) := by rw [← lineCoord_add_assoc B A B]
  exact lineCoord_add_right_cancel (lineCoord_add_left_cancel h3)

/-- Associative ring instance on `LineCoord F` in a Desarguesian affine plane (Section 1.2). -/
noncomputable instance instRingLineCoord {F : LineFrame P L} :
    Ring (LineCoord F) where
  add_assoc := lineCoord_add_assoc
  zero_add := lineCoord_zero_add
  add_zero := lineCoord_add_zero
  add_comm := lineCoord_add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := lineCoord_neg_add_cancel
  mul_assoc := lineCoord_mul_assoc
  one_mul := lineCoord_one_mul
  mul_one := lineCoord_mul_one
  zero_mul := lineCoord_zero_mul
  mul_zero := lineCoord_mul_zero
  left_distrib := lineCoord_left_distrib
  right_distrib := lineCoord_right_distrib
  npow := npowRec

/-- Skew-field (`DivisionRing`) instance on `LineCoord F` for any line frame `F` in a Desarguesian
affine plane (Section 1.2, Theorem 1). -/
noncomputable instance instDivisionRingLineCoord {F : LineFrame P L} :
    DivisionRing (LineCoord F) where
  toRing := instRingLineCoord
  exists_pair_ne := ⟨0, 1, fun h ↦ F.origin_ne_unit (congrArg LineCoord.point h)⟩
  mul_inv_cancel _ hA := lineCoord_mul_inv_cancel hA
  inv_zero := dite_eq_left rfl
  div a b := a * b⁻¹
  nnqsmul q a :=
    @NNRat.castRec (LineCoord F) instRingLineCoord.toNatCast ⟨fun x y ↦ x * y⁻¹⟩ q * a
  qsmul a x :=
    @Rat.castRec (LineCoord F) instRingLineCoord.toNatCast
      instRingLineCoord.toIntCast ⟨fun x y ↦ x * y⁻¹⟩ a * x

/-- Left multiplicative inverse `A⁻¹ * A = 1` on `LineCoord F` for `A ≠ 0` (Section 1.2). -/
lemma lineCoord_inv_mul_cancel {F : LineFrame P L} {A : LineCoord F} (hA : A ≠ 0) :
    A⁻¹ * A = 1 :=
  inv_mul_cancel₀ hA

end SkewFieldLaws

section PappianCommutativity

variable {P L : Type*} [Membership P L] [AffinePlane P L] [IsDesarguesian P L] [IsPappian P L]

/-- In a Pappian affine plane, geometric multiplication on `LineCoord F` is commutative
(Section 1.2, Remark / Pappus's theorem). -/
theorem lineCoord_mul_comm_of_isPappian {F : LineFrame P L} (A B : LineCoord F) :
    A * B = B * A := by
  rcases eq_or_ne A 0 with rfl | hA0
  · simp
  rcases eq_or_ne A 1 with rfl | hA1
  · simp
  rcases eq_or_ne B 0 with rfl | hB0
  · simp
  rcases eq_or_ne B 1 with rfl | hB1
  · simp
  rcases eq_or_ne A B with rfl | hAB
  · rfl
  let B₁ := defaultAuxPoint F
  let hB₁ := defaultAuxPoint_not_mem F
  let l₂ := lineThrough (L := L) (ne_of_mem_of_not_mem F.origin_mem hB₁)
  have hl₁₂ : F.line ≠ l₂ :=
    (lineThrough_ne_of_not_mem (ne_of_mem_of_not_mem F.origin_mem hB₁) hB₁).symm
  let C := A * B
  have hC0 : C ≠ 0 := mul_ne_zero hA0 hB0
  have hCB : C.point ≠ B.point :=
    fun h ↦ lineMulAux_ne_right hB₁ hA1 hB0 (LineCoord.ext h)
  have hCA : C.point ≠ A.point := by
    intro h
    have hC_eq_A : C = A := LineCoord.ext h
    have hB_eq_1 : B = 1 := mul_left_cancel₀ hA0 (hC_eq_A.trans (mul_one A).symm)
    exact hB1 hB_eq_1
  let P_A := lineMulStep1 hB₁ A
  let P_B := lineMulStep1 hB₁ B
  have hPA_not_l₁ : P_A ∉ F.line := lineMulStep1_not_mem_line hB₁ hA0
  have hPB_not_l₁ : P_B ∉ F.line := lineMulStep1_not_mem_line hB₁ hB0
  have hA_not_l₂ : A.point ∉ l₂ := fun hm ↦ by
    have hA_ne_O : A.point ≠ F.origin := fun h ↦ hA0 (LineCoord.ext h)
    have h1 : lineThrough (L := L) hA_ne_O = F.line :=
      lineThrough_eq_of_mem hA_ne_O A.mem_line F.origin_mem
    have h2 : lineThrough (L := L) hA_ne_O = l₂ :=
      lineThrough_eq_of_mem hA_ne_O hm
        (mem_lineThrough_left (ne_of_mem_of_not_mem F.origin_mem hB₁))
    exact hl₁₂ (h1.symm.trans h2)
  have hB_not_l₂ : B.point ∉ l₂ := fun hm ↦ by
    have hB_ne_O : B.point ≠ F.origin := fun h ↦ hB0 (LineCoord.ext h)
    have h1 : lineThrough (L := L) hB_ne_O = F.line :=
      lineThrough_eq_of_mem hB_ne_O B.mem_line F.origin_mem
    have h2 : lineThrough (L := L) hB_ne_O = l₂ :=
      lineThrough_eq_of_mem hB_ne_O hm
        (mem_lineThrough_left (ne_of_mem_of_not_mem F.origin_mem hB₁))
    exact hl₁₂ (h1.symm.trans h2)
  have hC_not_l₂ : C.point ∉ l₂ := fun hm ↦ by
    have hC_ne_O : C.point ≠ F.origin := fun h ↦ hC0 (LineCoord.ext h)
    have h1 : lineThrough (L := L) hC_ne_O = F.line :=
      lineThrough_eq_of_mem hC_ne_O C.mem_line F.origin_mem
    have h2 : lineThrough (L := L) hC_ne_O = l₂ :=
      lineThrough_eq_of_mem hC_ne_O hm
        (mem_lineThrough_left (ne_of_mem_of_not_mem F.origin_mem hB₁))
    exact hl₁₂ (h1.symm.trans h2)
  have hA_PA := ne_of_mem_of_not_mem A.mem_line hPA_not_l₁
  have hB_PB := ne_of_mem_of_not_mem B.mem_line hPB_not_l₁
  have hB_B₁ := ne_of_mem_of_not_mem B.mem_line hB₁
  have hC_PA := ne_of_mem_of_not_mem C.mem_line hPA_not_l₁
  have hA_B₁ := ne_of_mem_of_not_mem A.mem_line hB₁
  have hC_PB := ne_of_mem_of_not_mem C.mem_line hPB_not_l₁
  have hIB₁ := ne_of_mem_of_not_mem F.unit_mem hB₁
  have hpar1 : Parallel P (lineThrough (L := L) hA_PA) (lineThrough (L := L) hB_PB) :=
    (lineThrough_parallel_parallelThrough hA_PA
      (mem_parallelThrough A.point _) (lineMulStep1_mem_parallel_IB₁ hB₁ A)).trans
      (lineThrough_parallel_parallelThrough hB_PB
        (mem_parallelThrough B.point _) (lineMulStep1_mem_parallel_IB₁ hB₁ B)).symm
  have hpar2 : Parallel P (lineThrough (L := L) hB_B₁) (lineThrough (L := L) hC_PA) :=
    (lineThrough_symm (L := L) hC_PA) ▸
      (lineThrough_parallel_parallelThrough hC_PA.symm
        (mem_parallelThrough P_A _) (lineMulAux_mem_parallel hB₁ A B)).symm
  have hpar_pappus : Parallel P (lineThrough (L := L) hA_B₁) (lineThrough (L := L) hC_PB) :=
    IsPappian.pappus hl₁₂
      A.mem_line B.mem_line C.mem_line
      (lineMulStep1_mem_OB₁ hB₁ B) (lineMulStep1_mem_OB₁ hB₁ A) (mem_lineThrough_right _)
      hA_not_l₂ hB_not_l₂ hC_not_l₂
      hPB_not_l₁ hPA_not_l₁ hB₁
      hA_PA hB_PB hB_B₁ hC_PA hA_B₁ hC_PB
      hpar1 hpar2
  rw [mul_eq_lineMulAux hB₁ B A]
  refine (eq_lineMulAux_iff hB₁).mpr ?_
  have hl_eq : lineThrough (L := L) hC_PB.symm =
      parallelThrough P_B (directionOf P (lineThrough (L := L) hA_B₁)) :=
    eq_parallelThrough_iff.mpr
      ⟨mem_lineThrough_left hC_PB.symm,
        directionOf_eq_iff.mpr ((lineThrough_symm (L := L) hC_PB) ▸ hpar_pappus.symm)⟩
  rw [← hl_eq]; exact mem_lineThrough_right hC_PB.symm

/-- Commutative field structure on `LineCoord F` in a Pappian affine plane (Section 1.2). -/
@[instance_reducible]
noncomputable def instFieldLineCoord {F : LineFrame P L} : Field (LineCoord F) :=
  { instDivisionRingLineCoord with mul_comm := lineCoord_mul_comm_of_isPappian }

end PappianCommutativity

section RingIsomorphisms

variable {P L : Type*} [Membership P L] [AffinePlane P L] [IsDesarguesian P L]

/-- Every collineation `e : Collineation P L` induces a ring isomorphism
`LineCoord F ≃+* LineCoord (F.map e.toIso)` (Section 1.2, Proposition 1). -/
noncomputable def collineationRingEquiv (e : Collineation P L) (F : LineFrame P L) :
    LineCoord F ≃+* LineCoord (F.map e.toIso) where
  toEquiv := LineCoord.mapIso e.toIso F
  map_mul' := iso_lineCoord_mul e.toIso F
  map_add' := iso_lineCoord_add e.toIso F

/-- Every dilatation `δ : dilatationSubgroup P L` induces a ring isomorphism
`LineCoord F ≃+* LineCoord (F.map δ.1.toIso)` (Section 1.2, Proposition 2). -/
noncomputable def dilatationRingEquiv (δ : dilatationSubgroup P L) (F : LineFrame P L) :
    LineCoord F ≃+* LineCoord (F.map δ.1.toIso) :=
  collineationRingEquiv δ.1 F

/-- Every translation `τ : translationSubgroup P L` induces a ring isomorphism
`LineCoord F ≃+* LineCoord (F.map τ.1.toIso)` (Section 1.2, Proposition 3). -/
noncomputable def translationRingEquiv (τ : translationSubgroup P L) (F : LineFrame P L) :
    LineCoord F ≃+* LineCoord (F.map τ.1.toIso) :=
  collineationRingEquiv τ.1 F

/-- Parallel projection between any two lines `F.line` and `l₂` along a transversal direction `d`
induces a ring isomorphism `LineCoord F ≃+* LineCoord (F.parallelProj l₂ d hd₁ hd₂)`
(Section 1.2, Proposition 4). -/
noncomputable def parallelProjRingEquiv (F : LineFrame P L) (l₂ : L) (d : Direction P L)
    (hd₁ : d ≠ directionOf P F.line) (hd₂ : d ≠ directionOf P l₂) :
    LineCoord F ≃+* LineCoord (F.parallelProj l₂ d hd₁ hd₂) where
  toEquiv := LineCoord.parallelProj F l₂ d hd₁ hd₂
  map_mul' := parallelProj_mul F l₂ d hd₁ hd₂
  map_add' := parallelProj_add F l₂ d hd₁ hd₂

end RingIsomorphisms

end Papers.arxiv_2211_16055

