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

public import Papers.arxiv_2211_16055.LineMorphisms

/-!
# Parallel Projection Between Arbitrary Lines

Formalization of the parallel-line and general cases of Section 1.2 (Proposition 4 / parallel
projection isomorphism between arbitrary lines) of Zaka and Peters (arXiv:2211.16055v2), under
standard Lean axioms:

- **`parallelProj_of_parallel_rays`**: When two distinct parallel lines `l₁, l₂` are projected
  along a transversal direction `d`, corresponding point pairs have parallel rays of direction `d`.
- **`parallelProj_add_of_parallel` & `parallelProj_mul_of_parallel`**: Parallel projection between
  parallel lines preserves geometric addition and multiplication, proven by factoring through an
  auxiliary transversal line `l₃` not parallel to `F.line` or `l₂`.
- **`parallelProj_add` & `parallelProj_mul`**: Combined preservation of geometric addition and
  multiplication by parallel projection between any two lines `F.line` and `l₂`.
-/

public section

namespace Papers.arxiv_2211_16055

open Configuration

section ParallelProjectionComposition

variable {P L : Type*} [Membership P L] [AffinePlane P L]

lemma parallelProjPoint_ne_of_not_mem {l₂ : L} {d : Direction P L}
    (hd₂ : d ≠ directionOf P l₂) {p : P} (hp : p ∉ l₂) :
    p ≠ parallelProjPoint l₂ d hd₂ p :=
  fun heq ↦ hp (heq ▸ parallelProjPoint_mem_right l₂ d hd₂ p)

private lemma parallelProjPoint_ray_dir {l₂ : L} {d : Direction P L}
    (hd₂ : d ≠ directionOf P l₂) {p : P} (hp : p ∉ l₂) :
    directionOf P
      (lineThrough (L := L) (parallelProjPoint_ne_of_not_mem hd₂ hp)) = d := by
  have hne := parallelProjPoint_ne_of_not_mem hd₂ hp
  have hl : lineThrough (L := L) hne = parallelThrough p d :=
    PartialLinear.eq_of_ne_point hne
      (mem_lineThrough_left hne) (mem_lineThrough_right hne)
      (mem_parallelThrough p d) (parallelProjPoint_mem_parallelThrough l₂ d hd₂ p)
  rw [hl, directionOf_parallelThrough]

/-- When `l₁ ≠ l₂` are parallel and `p, q ∈ l₁`, the projection rays `p p'` and `q q'` onto `l₂`
along direction `d` are parallel (both have direction `d`). -/
theorem parallelProj_of_parallel_rays {l₁ l₂ : L} {d : Direction P L}
    (hd₂ : d ≠ directionOf P l₂) (hpar : Parallel P l₁ l₂) (hne : l₁ ≠ l₂)
    {p q : P} (hp : p ∈ l₁) (hq : q ∈ l₁) :
    Parallel P
      (lineThrough (L := L) (parallelProjPoint_ne_of_not_mem hd₂
        (fun h ↦ hne (hpar.eq_of_mem hp h))))
      (lineThrough (L := L) (parallelProjPoint_ne_of_not_mem hd₂
        (fun h ↦ hne (hpar.eq_of_mem hq h)))) := by
  have hp2 : p ∉ l₂ := fun h ↦ hne (hpar.eq_of_mem hp h)
  have hq2 : q ∉ l₂ := fun h ↦ hne (hpar.eq_of_mem hq h)
  exact directionOf_eq_iff.mp
    ((parallelProjPoint_ray_dir hd₂ hp2).trans (parallelProjPoint_ray_dir hd₂ hq2).symm)

/-- Composing two parallel projections along the same direction `d` via an intermediate line `l₃`
equals direct parallel projection onto `l₂`. -/
lemma parallelProjPoint_comp (l₂ l₃ : L) (d : Direction P L)
    (hd₂ : d ≠ directionOf P l₂) (hd₃ : d ≠ directionOf P l₃) (p : P) :
    parallelProjPoint l₂ d hd₂ (parallelProjPoint l₃ d hd₃ p) =
      parallelProjPoint l₂ d hd₂ p := by
  set p₃ := parallelProjPoint l₃ d hd₃ p
  have hl_eq : parallelThrough p₃ d = parallelThrough p d :=
    (eq_parallelThrough_iff.mpr
      ⟨parallelProjPoint_mem_parallelThrough l₃ d hd₃ p, directionOf_parallelThrough p d⟩).symm
  refine ((AffinePlane.eq_interPoint_iff _).mpr ⟨?_, parallelProjPoint_mem_right l₂ d hd₂ p⟩).symm
  rw [hl_eq]
  exact parallelProjPoint_mem_parallelThrough l₂ d hd₂ p

lemma LineFrame.parallelProj_comp (F : LineFrame P L) (l₂ l₃ : L) (d : Direction P L)
    (hd₁ : d ≠ directionOf P F.line) (hd₂ : d ≠ directionOf P l₂) (hd₃ : d ≠ directionOf P l₃) :
    (F.parallelProj l₃ d hd₁ hd₃).parallelProj l₂ d hd₃ hd₂ =
      F.parallelProj l₂ d hd₁ hd₂ := by
  rcases hA : (F.parallelProj l₃ d hd₁ hd₃).parallelProj l₂ d hd₃ hd₂ with ⟨lA, oA, uA, _, _, _⟩
  rcases hB : F.parallelProj l₂ d hd₁ hd₂ with ⟨lB, oB, uB, _, _, _⟩
  have hl : lA = lB := (congrArg LineFrame.line hA).symm.trans (congrArg LineFrame.line hB)
  have ho : oA = oB :=
    (congrArg LineFrame.origin hA).symm.trans
      ((parallelProjPoint_comp l₂ l₃ d hd₂ hd₃ F.origin).trans (congrArg LineFrame.origin hB))
  have hu : uA = uB :=
    (congrArg LineFrame.unit hA).symm.trans
      ((parallelProjPoint_comp l₂ l₃ d hd₂ hd₃ F.unit).trans (congrArg LineFrame.unit hB))
  subst hl ho hu; rfl

private def framePointCongr {F₁ F₂ : LineFrame P L} (hF : F₁ = F₂) (X : LineCoord F₁) :
    LineCoord F₂ where
  point := X.point
  mem_line := hF ▸ X.mem_line

private lemma framePointCongr_add {F₁ F₂ : LineFrame P L} (hF : F₁ = F₂)
    (A B : LineCoord F₁) :
    framePointCongr hF (A + B) = framePointCongr hF A + framePointCongr hF B := by
  subst hF; rfl

private lemma framePointCongr_mul {F₁ F₂ : LineFrame P L} (hF : F₁ = F₂)
    (A B : LineCoord F₁) :
    framePointCongr hF (A * B) = framePointCongr hF A * framePointCongr hF B := by
  subst hF; rfl

private lemma exists_transversal_line (p : P) (l₁ : L) (d : Direction P L)
    (hd₁ : d ≠ directionOf P l₁) :
    ∃ l₃ : L, d ≠ directionOf P l₃ ∧ ¬ Parallel P l₁ l₃ := by
  obtain ⟨d₁, d₂, d₃, hd12, hd13, hd23⟩ := AffinePlane.exists_three_directions (P := P) (L := L)
  have hex : ∃ d' : Direction P L, d' ≠ d ∧ d' ≠ directionOf P l₁ := by
    by_cases h1d : d₁ = d
    · subst h1d
      by_cases h2l : d₂ = directionOf P l₁
      · exact ⟨d₃, hd13.symm, h2l ▸ hd23.symm⟩
      · exact ⟨d₂, hd12.symm, h2l⟩
    · by_cases h1l : d₁ = directionOf P l₁
      · subst h1l
        by_cases h2d : d₂ = d
        · exact ⟨d₃, h2d ▸ hd23.symm, hd13.symm⟩
        · exact ⟨d₂, h2d, hd12.symm⟩
      · exact ⟨d₁, h1d, h1l⟩
  obtain ⟨d', hd'd, hd'l⟩ := hex
  refine ⟨parallelThrough p d', ?_, ?_⟩
  · rw [directionOf_parallelThrough]
    exact hd'd.symm
  · intro hpar
    exact hd'l ((directionOf_parallelThrough p d').symm.trans (directionOf_eq_iff.mpr hpar.symm))

variable [IsDesarguesian P L]

/-- Parallel projection between parallel lines preserves geometric addition (Section 1.2). -/
theorem parallelProj_add_of_parallel (F : LineFrame P L) (l₂ : L) (d : Direction P L)
    (hd₁ : d ≠ directionOf P F.line) (hd₂ : d ≠ directionOf P l₂)
    (hpar : Parallel P F.line l₂) (A B : LineCoord F) :
    LineCoord.parallelProj F l₂ d hd₁ hd₂ (A + B) =
      LineCoord.parallelProj F l₂ d hd₁ hd₂ A + LineCoord.parallelProj F l₂ d hd₁ hd₂ B := by
  obtain ⟨l₃, hd₃, hpar13⟩ := exists_transversal_line F.origin F.line d hd₁
  have hpar32 : ¬ Parallel P l₃ l₂ := fun h ↦ hpar13 (h.trans hpar.symm).symm
  let F₃ := F.parallelProj l₃ d hd₁ hd₃
  let F₂ := F.parallelProj l₂ d hd₁ hd₂
  let F₂' := F₃.parallelProj l₂ d hd₃ hd₂
  have hF : F₂' = F₂ := F.parallelProj_comp l₂ l₃ d hd₁ hd₂ hd₃
  let φ₁ := LineCoord.parallelProj F l₃ d hd₁ hd₃
  let φ₂ := LineCoord.parallelProj F₃ l₂ d hd₃ hd₂
  let φ := LineCoord.parallelProj F l₂ d hd₁ hd₂
  have hφ : ∀ X : LineCoord F, framePointCongr hF (φ₂ (φ₁ X)) = φ X := fun X ↦ by
    ext
    exact parallelProjPoint_comp l₂ l₃ d hd₂ hd₃ X.point
  calc
    φ (A + B) = framePointCongr hF (φ₂ (φ₁ (A + B))) := (hφ (A + B)).symm
    _ = framePointCongr hF (φ₂ (φ₁ A + φ₁ B)) := by
      rw [parallelProj_add_of_not_parallel F l₃ d hd₁ hd₃ hpar13 A B]
    _ = framePointCongr hF (φ₂ (φ₁ A) + φ₂ (φ₁ B)) := by
      rw [parallelProj_add_of_not_parallel F₃ l₂ d hd₃ hd₂ hpar32 (φ₁ A) (φ₁ B)]
    _ = framePointCongr hF (φ₂ (φ₁ A)) + framePointCongr hF (φ₂ (φ₁ B)) :=
      framePointCongr_add hF (φ₂ (φ₁ A)) (φ₂ (φ₁ B))
    _ = φ A + φ B := by rw [hφ A, hφ B]

/-- Parallel projection between parallel lines preserves geometric multiplication (Section 1.2). -/
theorem parallelProj_mul_of_parallel (F : LineFrame P L) (l₂ : L) (d : Direction P L)
    (hd₁ : d ≠ directionOf P F.line) (hd₂ : d ≠ directionOf P l₂)
    (hpar : Parallel P F.line l₂) (A B : LineCoord F) :
    LineCoord.parallelProj F l₂ d hd₁ hd₂ (A * B) =
      LineCoord.parallelProj F l₂ d hd₁ hd₂ A * LineCoord.parallelProj F l₂ d hd₁ hd₂ B := by
  obtain ⟨l₃, hd₃, hpar13⟩ := exists_transversal_line F.origin F.line d hd₁
  have hpar32 : ¬ Parallel P l₃ l₂ := fun h ↦ hpar13 (h.trans hpar.symm).symm
  let F₃ := F.parallelProj l₃ d hd₁ hd₃
  let F₂ := F.parallelProj l₂ d hd₁ hd₂
  let F₂' := F₃.parallelProj l₂ d hd₃ hd₂
  have hF : F₂' = F₂ := F.parallelProj_comp l₂ l₃ d hd₁ hd₂ hd₃
  let φ₁ := LineCoord.parallelProj F l₃ d hd₁ hd₃
  let φ₂ := LineCoord.parallelProj F₃ l₂ d hd₃ hd₂
  let φ := LineCoord.parallelProj F l₂ d hd₁ hd₂
  have hφ : ∀ X : LineCoord F, framePointCongr hF (φ₂ (φ₁ X)) = φ X := fun X ↦ by
    ext
    exact parallelProjPoint_comp l₂ l₃ d hd₂ hd₃ X.point
  calc
    φ (A * B) = framePointCongr hF (φ₂ (φ₁ (A * B))) := (hφ (A * B)).symm
    _ = framePointCongr hF (φ₂ (φ₁ A * φ₁ B)) := by
      rw [parallelProj_mul_of_not_parallel F l₃ d hd₁ hd₃ hpar13 A B]
    _ = framePointCongr hF (φ₂ (φ₁ A) * φ₂ (φ₁ B)) := by
      rw [parallelProj_mul_of_not_parallel F₃ l₂ d hd₃ hd₂ hpar32 (φ₁ A) (φ₁ B)]
    _ = framePointCongr hF (φ₂ (φ₁ A)) * framePointCongr hF (φ₂ (φ₁ B)) :=
      framePointCongr_mul hF (φ₂ (φ₁ A)) (φ₂ (φ₁ B))
    _ = φ A * φ B := by rw [hφ A, hφ B]

/-- Parallel projection between any two lines `F.line` and `l₂` along a transversal direction `d`
preserves geometric addition (Section 1.2). -/
theorem parallelProj_add (F : LineFrame P L) (l₂ : L) (d : Direction P L)
    (hd₁ : d ≠ directionOf P F.line) (hd₂ : d ≠ directionOf P l₂) (A B : LineCoord F) :
    LineCoord.parallelProj F l₂ d hd₁ hd₂ (A + B) =
      LineCoord.parallelProj F l₂ d hd₁ hd₂ A + LineCoord.parallelProj F l₂ d hd₁ hd₂ B := by
  by_cases hpar : Parallel P F.line l₂
  · exact parallelProj_add_of_parallel F l₂ d hd₁ hd₂ hpar A B
  · exact parallelProj_add_of_not_parallel F l₂ d hd₁ hd₂ hpar A B

/-- Parallel projection between any two lines `F.line` and `l₂` along a transversal direction `d`
preserves geometric multiplication (Section 1.2). -/
theorem parallelProj_mul (F : LineFrame P L) (l₂ : L) (d : Direction P L)
    (hd₁ : d ≠ directionOf P F.line) (hd₂ : d ≠ directionOf P l₂) (A B : LineCoord F) :
    LineCoord.parallelProj F l₂ d hd₁ hd₂ (A * B) =
      LineCoord.parallelProj F l₂ d hd₁ hd₂ A * LineCoord.parallelProj F l₂ d hd₁ hd₂ B := by
  by_cases hpar : Parallel P F.line l₂
  · exact parallelProj_mul_of_parallel F l₂ d hd₁ hd₂ hpar A B
  · exact parallelProj_mul_of_not_parallel F l₂ d hd₁ hd₂ hpar A B

end ParallelProjectionComposition

end Papers.arxiv_2211_16055
