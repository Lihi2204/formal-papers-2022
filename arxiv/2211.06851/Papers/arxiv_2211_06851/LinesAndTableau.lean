module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasmine Fittouhi, Anthony Joseph, "The
   composition tableau and reconstruction of the canonical Weierstrass section for parabolic
   adjoint action in type A", arXiv:2211.06851, https://arxiv.org/abs/2211.06851, DOI:
   https://doi.org/10.1016/j.jalgebra.2023.04.030. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2211_06851.CompositionTableau
public import PaperLib.Algebra.Lie.ParabolicAdjoint.BenloloSanderson
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.StdBasis

/-!
# Reading the Composition Tableau: $\ast$-Lines, $1$-Lines, and the Slice Data $(e, V, E_{VS})$

Formalizes the column-block decomposition $\mathfrak{m} = \bigoplus_{i \ge 2} \mathbf{C}_i$
and the extraction of the line family $\ell(\mathscr{D})$, steps $\mathfrak{s}_S(t)$,
Weierstrass slice data $(e, V)$, VS quadruplets, and subspace $E_{VS}$ directly from the
completed composition tableau $\mathscr{T}(\infty)$.

## Main declarations

- **Column blocks**: `columnBlock`, `columnBlock_zero_eq_bot`, `iSup_columnBlock_eq_top`,
  `iSup_columnBlock_pos_eq_top`, `iSupIndep_columnBlock`, `directSum_columnBlock`.
- **Rightmost occurrences**: `finColOf`, `finRowOf`, `compTableauInf_finColOf_finRowOf`,
  `le_finColOf_of_compTableauInf_eq_some`, `compTableauInf_eq_some_finColOf_iff`,
  `colOf_le_finColOf`, `rowOf_le_finRowOf`, `finRowOf_le_blocksFun_succ`,
  `hasLeftNeighbour_of_finRowOf_eq_blocksFun_succ`, `compTableauInf_lt_finColOf`.
- **$\ast$-lines and steps**: `StarIdx`, `starSource`, `starTarget`, `starNilIdx`,
  `starIdxEquivNeighbouring`, `starLine`, `staircaseBoxes`, `stepsOf`,
  `stepsOf_pairwise_disjoint`, `starLine_iff_mem_stepsOf`,
  `existsUnique_left_starLine_of_mem_stepsOf`.
- **$1$-lines and slice data**: `oneTarget?`, `oneLine`, `oneLine_col_lt`, `oneLine_inj_right`,
  `oneLine_to_iff_cases`, `oneLine_inj_left`, `eCoord`, `rootVec`, `eElem`, `starIncl`,
  `starIncl_injective`, `vSubspace`, `IsVSQuadruplet`, `dottedLine`, `eVSCoord`, `eVSElem`,
  `eVSBasis`, `eVS`, `eVS_eq_span_oneLines_and_dotted`.
- **Witnesses**: `example121_lines_witnesses`, `example21_lines_witnesses`, `comp1212`,
  `example1212_vsQuadruplet`.

## Source correspondence

Formalizes `arXiv:2211.06851` (`main.tex`):
- Section 2.2 (`\label{2.2}`, lines 232–239): `columnBlock`, `iSup_columnBlock_eq_top`,
  `directSum_columnBlock`, `eCoord`, `eElem`, `starIncl`, `vSubspace`.
- Section 5.10 (`\label{5.10}`, lines 1019–1025): `IsVSQuadruplet`, `eVSElem`, `eVS`.
- Section 6.1–6.2 (`\label{6.1}`, `\label{6.2}`, lines 1030–1052): `StarIdx`, `starSource`,
  `starTarget`, `starLine`, `staircaseBoxes`, `stepsOf`, `stepsOf_pairwise_disjoint`,
  `starLine_iff_mem_stepsOf`, `existsUnique_left_starLine_of_mem_stepsOf` (Lemma 6.2).
- Section 6.3–6.4 (`\label{6.3}`, `\label{6.4}`, lines 1056–1094): `finColOf`, `finRowOf`,
  `oneTarget?`, `oneLine`, `oneLine_inj_right`, `existsUnique_oneLine_of_finColOf_add_one_lt`
  (Lemma 6.4(i)), `oneLine_to_iff_cases`, `oneLine_inj_left` (Lemma 6.4(ii)).
- Section 6.5 (`\label{6.5}`, lines 1096–1104): `dottedLine`, `eVSBasis`,
  `eVS_eq_span_oneLines_and_dotted` (Lemma 6.5).

## Source notes

- Section 6.1 (line 1035) calls a step of $\mathfrak{s}(t)$ the entry "just below where $t$
  enters going down by one row", and Section 6.5 (lines 1098, 1100) says "going down from $b$
  by one row" and "going from entry $j$ up to entry $k$", shifting between matrix coordinates
  and the building-floor convention noted in §2.1 (line 228). In $0$-indexed matrix coordinates,
  $t$ enters column $j'$ at row `c.blocksFun j'` from row `c.blocksFun j' - 1` of column
  $j' - 1$, while the step $b(s)$ lies directly above that entry at row `c.blocksFun j' - 1`.
- Section 6.4(ii)(a) (line 1086) omits the tacit assumption that $C$ exists
  ($0 < \mathrm{col}(b)$) and has an entry $s \in C \cap R_u$ in $\mathscr{T}(\infty)$ (compare
  §6.4(ii)(b), line 1090); in $(1, 2, 1)$ box $3 \in C_2 \cap R_2$ has empty $C_1 \cap R_2$.
-/

@[expose] public section

namespace Papers.arxiv_2211_06851

open LieAlgebra.SpecialLinear
  (NilradicalIdx parabolicNilradical nilradicalToMatrix nilradicalEquiv
   nilradicalToMatrix_apply nilradicalEquiv_apply_val nilradicalEquiv_symm_apply
   mem_parabolicNilradical_iff IsNeighbouringBlock isNeighbouringBlock_def)

/-! ### Section 1: Column Blocks and Nilradical Decomposition -/

section ColumnBlocks
variable {n : ℕ}

/-- The $i$-th column block $\mathbf{C}_i$ inside $\mathfrak{m}$ (`c.index b = i`). -/
def columnBlock (c : Composition n) (i : Fin c.length) (R : Type*) [CommRing R] :
    Submodule R (parabolicNilradical c R) where
  carrier := {X : parabolicNilradical c R | ∀ a b : Fin n, c.index b ≠ i → X.val.val a b = 0}
  zero_mem' _ _ _ := rfl
  add_mem' hX hY a b hab := by simp [hX a b hab, hY a b hab]
  smul_mem' _ _ hX a b hab := by simp [hX a b hab]

@[simp] lemma mem_columnBlock_iff {c : Composition n} {i : Fin c.length} {R : Type*} [CommRing R]
    {X : parabolicNilradical c R} :
    X ∈ columnBlock c i R ↔ ∀ a b : Fin n, c.index b ≠ i → X.val.val a b = 0 := Iff.rfl

private def columnBlockProj (c : Composition n) (i : Fin c.length) (R : Type*) [CommRing R]
    (X : parabolicNilradical c R) : parabolicNilradical c R :=
  nilradicalEquiv c R fun p ↦ if c.index p.1.2 = i then (nilradicalEquiv c R).symm X p else 0

private lemma columnBlockProj_mem (c : Composition n) (i : Fin c.length) (R : Type*)
    [CommRing R] (X : parabolicNilradical c R) :
    columnBlockProj c i R X ∈ columnBlock c i R := by
  intro a b hab; rw [columnBlockProj, nilradicalEquiv_apply_val, nilradicalToMatrix_apply]
  by_cases hlt : c.index a < c.index b <;> simp [hlt, hab]

private lemma sum_columnBlockProj (c : Composition n) (R : Type*) [CommRing R]
    (X : parabolicNilradical c R) : ∑ i : Fin c.length, columnBlockProj c i R X = X := by
  apply Subtype.ext; apply Subtype.ext; ext a b
  have hsum : ∀ (S : Finset (Fin c.length)) (f : Fin c.length → parabolicNilradical c R),
      (∑ i ∈ S, f i).val.val a b = ∑ i ∈ S, (f i).val.val a b := fun S f ↦ by
    induction S using Finset.cons_induction with
    | empty => rfl
    | cons _ _ _ ih => rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg (_ + ·) ih
  change (∑ i : Fin c.length, columnBlockProj c i R X).val.val a b = X.val.val a b
  rw [hsum Finset.univ _]
  have hentry : ∀ i : Fin c.length, (columnBlockProj c i R X).val.val a b =
      if i = c.index b then X.val.val a b else 0 := by
    intro i; rw [columnBlockProj, nilradicalEquiv_apply_val, nilradicalToMatrix_apply]
    by_cases hlt : c.index a < c.index b
    · simp [hlt, eq_comm]
    · have hz : X.val.val a b = 0 := (mem_parabolicNilradical_iff.mp X.2) a b (not_lt.mp hlt)
      simp [hlt, hz]
  simp [hentry]

/-- The $0$-th column block $\mathbf{C}_1$ inside $\mathfrak{m}$ is trivial. -/
@[simp] lemma columnBlock_zero_eq_bot (c : Composition n) (h0 : 0 < c.length) (R : Type*)
    [CommRing R] : columnBlock c ⟨0, h0⟩ R = ⊥ := by
  rw [eq_bot_iff]; intro X hX; rw [Submodule.mem_bot]
  apply Subtype.ext; apply Subtype.ext; ext a b; change X.val.val a b = 0
  by_cases hb : c.index b = ⟨0, h0⟩
  · exact (mem_parabolicNilradical_iff.mp X.2) a b
      (show (c.index b).val ≤ (c.index a).val by rw [hb]; exact Nat.zero_le _)
  · exact mem_columnBlock_iff.mp hX a b hb

/-- The parabolic nilradical is spanned by all column blocks `columnBlock c i R`. -/
theorem iSup_columnBlock_eq_top (c : Composition n) (R : Type*) [CommRing R] :
    ⨆ i : Fin c.length, columnBlock c i R = ⊤ := by
  rw [eq_top_iff]; intro X _; rw [← sum_columnBlockProj c R X]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i (columnBlockProj_mem c i R X)

/-- Restricting to column blocks with `0 < i.val` still spans `parabolicNilradical c R`. -/
theorem iSup_columnBlock_pos_eq_top (c : Composition n) (R : Type*) [CommRing R] :
    ⨆ (i : Fin c.length) (_ : 0 < i.val), columnBlock c i R = ⊤ := by
  rw [eq_top_iff]; intro X _; rw [← sum_columnBlockProj c R X]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  by_cases hi : 0 < i.val
  · exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi (columnBlockProj_mem c i R X))
  · have hmem : columnBlockProj c i R X ∈ columnBlock c ⟨0, i.pos⟩ R :=
      (Fin.ext (Nat.eq_zero_of_not_pos hi) : i = ⟨0, i.pos⟩) ▸ columnBlockProj_mem c i R X
    rw [columnBlock_zero_eq_bot c i.pos R, Submodule.mem_bot] at hmem
    rw [hmem]; exact Submodule.zero_mem _

/-- The column blocks `columnBlock c i R` are mutually independent. -/
theorem iSupIndep_columnBlock (c : Composition n) (R : Type*) [CommRing R] :
    iSupIndep (fun i : Fin c.length ↦ columnBlock c i R) := by
  rw [iSupIndep_def]; intro i; rw [disjoint_iff]; ext X
  simp only [Submodule.mem_inf, Submodule.mem_bot]
  refine ⟨fun ⟨hi, hsup⟩ ↦ ?_, fun hX ↦ hX ▸ ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩⟩
  rw [iSup_subtype'] at hsup
  have hsupp : ∀ Y ∈ ⨆ k : {j : Fin c.length // j ≠ i}, columnBlock c k.1 R,
      ∀ a b : Fin n, c.index b = i → Y.val.val a b = 0 := by
    intro Y hY; induction hY using Submodule.iSup_induction' with
    | mem k Y' hY' => intro a b hab; exact mem_columnBlock_iff.mp hY' a b (hab ▸ k.2.symm)
    | zero => intro _ _ _; rfl
    | add _ _ _ _ ih1 ih2 => intro a b hab; simp [ih1 a b hab, ih2 a b hab]
  apply Subtype.ext; apply Subtype.ext; ext a b; change X.val.val a b = 0
  by_cases hab : c.index b = i
  · exact hsupp X hsup a b hab
  · exact mem_columnBlock_iff.mp hi a b hab

/-- Direct-sum decomposition $\mathfrak{m} = \bigoplus_{i} \mathbf{C}_i$ (with $\mathbf{C}_1=0$).
-/
theorem directSum_columnBlock (c : Composition n) (R : Type*) [CommRing R] :
    DirectSum.IsInternal (fun i : Fin c.length ↦ columnBlock c i R) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_columnBlock c R) (iSup_columnBlock_eq_top c R)

end ColumnBlocks

/-! ### Section 2: Rightmost Occurrences `finColOf` and `finRowOf` -/

section RightmostOccurrences
variable {n : ℕ}

private lemma blocksFun_le_total (c : Composition n) (j : Fin c.length) : c.blocksFun j ≤ n :=
  (Finset.single_le_sum (f := c.blocksFun) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ j)).trans_eq c.sum_blocksFun

private lemma row_le_total_of_compTableauInf_eq_some {c : Composition n} {j : Fin c.length}
    {r : ℕ} {t : Fin n} (h : compTableauInf c j r = some t) : r ≤ n := by
  by_contra hlt
  have hpm : prefixMaxHeight c j.val ≤ n := Finset.sup_le fun i _ ↦ blocksFun_le_total c i
  rw [compTableauInf_eq_none_of_prefixMaxHeight_lt c j (lt_of_le_of_lt hpm (not_le.mp hlt))] at h
  exact absurd h (by simp)

/-- Columns in which entry `t` appears in `compTableauInf c`. -/
def finColSet (c : Composition n) (t : Fin n) : Finset (Fin c.length) :=
  Finset.univ.filter fun j : Fin c.length ↦ ∃ r : Fin (n + 1), compTableauInf c j r.val = some t

lemma mem_finColSet_iff (c : Composition n) (t : Fin n) (j : Fin c.length) :
    j ∈ finColSet c t ↔ ∃ r : ℕ, compTableauInf c j r = some t := by
  simp only [finColSet, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r.val, hr⟩, fun ⟨r, hr⟩ ↦
    ⟨⟨r, Nat.lt_succ_of_le (row_le_total_of_compTableauInf_eq_some hr)⟩, hr⟩⟩

lemma finColSet_nonempty (c : Composition n) (t : Fin n) : (finColSet c t).Nonempty :=
  ⟨colOf c t, (mem_finColSet_iff c t (colOf c t)).mpr ⟨rowOf c t, compTableauInf_colOf_rowOf c t⟩⟩

/-- The rightmost column in which `t` occurs in $\mathscr{T}(\infty)$. -/
def finColOf (c : Composition n) (t : Fin n) : Fin c.length :=
  (finColSet c t).max' (finColSet_nonempty c t)

lemma finColOf_def (c : Composition n) (t : Fin n) :
    finColOf c t = (finColSet c t).max' (finColSet_nonempty c t) := rfl

lemma le_finColOf_of_compTableauInf_eq_some {c : Composition n} {j : Fin c.length} {r : ℕ}
    {t : Fin n} (h : compTableauInf c j r = some t) : j ≤ finColOf c t :=
  Finset.le_max' (finColSet c t) j ((mem_finColSet_iff c t j).mpr ⟨r, h⟩)

lemma colOf_le_finColOf (c : Composition n) (t : Fin n) : colOf c t ≤ finColOf c t :=
  le_finColOf_of_compTableauInf_eq_some (compTableauInf_colOf_rowOf c t)

lemma finRowSet_nonempty (c : Composition n) (t : Fin n) :
    ((Finset.range (n + 1)).filter fun r ↦ compTableauInf c (finColOf c t) r = some t).Nonempty :=
  by
  obtain ⟨r, hr⟩ := (mem_finColSet_iff c t (finColOf c t)).mp
    (Finset.max'_mem (finColSet c t) (finColSet_nonempty c t))
  exact ⟨r, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (row_le_total_of_compTableauInf_eq_some hr)), hr⟩⟩

/-- The unique $0$-indexed row in which `t` occurs in column `finColOf c t`. -/
def finRowOf (c : Composition n) (t : Fin n) : ℕ :=
  ((Finset.range (n + 1)).filter fun r ↦
    compTableauInf c (finColOf c t) r = some t).min' (finRowSet_nonempty c t)

@[simp] lemma compTableauInf_finColOf_finRowOf (c : Composition n) (t : Fin n) :
    compTableauInf c (finColOf c t) (finRowOf c t) = some t :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (finRowSet_nonempty c t))).2

@[simp] lemma compTableauInf_eq_some_finColOf_iff {c : Composition n} {r : ℕ} {t : Fin n} :
    compTableauInf c (finColOf c t) r = some t ↔ r = finRowOf c t :=
  ⟨fun h ↦ compTableauInf_col_injective c (finColOf c t) h (compTableauInf_finColOf_finRowOf c t),
   fun h ↦ h ▸ compTableauInf_finColOf_finRowOf c t⟩

lemma rowOf_le_finRowOf (c : Composition n) (t : Fin n) : rowOf c t ≤ finRowOf c t :=
  (compTableauInf_mem_implies_colOf_le c (compTableauInf_finColOf_finRowOf c t)).2

lemma compTableauInf_ne_some_of_finColOf_lt {c : Composition n} {t : Fin n} {j : Fin c.length}
    (hj : finColOf c t < j) (r : ℕ) : compTableauInf c j r ≠ some t :=
  fun h ↦ absurd (le_finColOf_of_compTableauInf_eq_some h) (not_le.mpr hj)

lemma finRowOf_le_blocksFun_succ {c : Composition n} {t : Fin n}
    (hj : (finColOf c t).val + 1 < c.length) :
    finRowOf c t ≤ c.blocksFun ⟨(finColOf c t).val + 1, hj⟩ := by
  by_contra hlt
  have hgt : c.blocksFun ⟨(finColOf c t).val + 1, hj⟩ < finRowOf c t := not_le.mp hlt
  have hsucc : compTableauInf c ⟨(finColOf c t).val + 1, hj⟩ (finRowOf c t) = some t := by
    rw [compTableauInf_succ_col]; simp [not_lt.mpr (le_of_lt hgt), ne_of_gt hgt]
  exact compTableauInf_ne_some_of_finColOf_lt (by simp [Fin.lt_def]) _ hsucc

lemma hasLeftNeighbour_of_finRowOf_eq_blocksFun_succ {c : Composition n} {t : Fin n}
    (hj : (finColOf c t).val + 1 < c.length)
    (heq : finRowOf c t = c.blocksFun ⟨(finColOf c t).val + 1, hj⟩) :
    HasLeftNeighbour c ⟨(finColOf c t).val + 1, hj⟩ := by
  by_contra hnln
  have hsucc : compTableauInf c ⟨(finColOf c t).val + 1, hj⟩ (finRowOf c t) = some t := by
    rw [compTableauInf_succ_col]; simp only [heq, lt_irrefl, hnln, ↓reduceIte]
    rw [← heq]; exact compTableauInf_finColOf_finRowOf c t
  exact compTableauInf_ne_some_of_finColOf_lt (by simp [Fin.lt_def]) _ hsucc

lemma not_hasLeftNeighbour_of_finRowOf_add_one_eq_blocksFun_succ {c : Composition n} {t : Fin n}
    (hj : (finColOf c t).val + 1 < c.length)
    (heq : finRowOf c t + 1 = c.blocksFun ⟨(finColOf c t).val + 1, hj⟩) :
    ¬ HasLeftNeighbour c ⟨(finColOf c t).val + 1, hj⟩ := by
  intro hln
  have hsucc :
      compTableauInf c ⟨(finColOf c t).val + 1, hj⟩ (c.blocksFun ⟨(finColOf c t).val + 1, hj⟩) =
        some t := by
    rw [compTableauInf_succ_col]
    simp only [lt_irrefl, hln, ↓reduceIte,
      show c.blocksFun ⟨(finColOf c t).val + 1, hj⟩ - 1 = finRowOf c t by omega]
    exact compTableauInf_finColOf_finRowOf c t
  exact compTableauInf_ne_some_of_finColOf_lt (by simp [Fin.lt_def]) _ hsucc

lemma compTableauInf_lt_finColOf (c : Composition n) {t : Fin n} {j : Fin c.length}
    (hj₁ : colOf c t ≤ j) (hj₂ : j ≤ finColOf c t) :
    ∃ r : ℕ, rowOf c t ≤ r ∧ r ≤ finRowOf c t ∧ compTableauInf c j r = some t :=
  compTableauInf_mem_between c (compTableauInf_finColOf_finRowOf c t) hj₁ hj₂

lemma finColOf_finRowOf_injective (c : Composition n) {a b : Fin n}
    (hc : finColOf c a = finColOf c b) (hr : finRowOf c a = finRowOf c b) : a = b := by
  have ha := compTableauInf_finColOf_finRowOf c a
  rw [hc, hr, compTableauInf_finColOf_finRowOf] at ha; exact Option.some.inj ha.symm

end RightmostOccurrences

/-! ### Section 3: $\ast$-Lines and Steps (§6.1–6.2) -/

section StarLinesAndSteps
variable {n : ℕ}

/-- Index type of $\ast$-lines: columns of `c` admitting a left neighbour in `c`. -/
abbrev StarIdx (c : Composition n) : Type := {j : Fin c.length // HasLeftNeighbour c j}

lemma starIdxPos (c : Composition n) (s : StarIdx c) : 0 < s.1.val := by
  obtain ⟨i, hilt, _⟩ := s.2; exact lt_of_le_of_lt (Nat.zero_le _) hilt

lemma starSource_isSome (c : Composition n) (s : StarIdx c) :
    (compTableauInf c ⟨s.1.val - 1, by have := starIdxPos c s; omega⟩
      (c.blocksFun s.1 - 1)).isSome := by
  obtain ⟨i, hilt, hhi⟩ := s.2; have hpos := c.one_le_blocksFun s.1
  have hle : c.blocksFun s.1 ≤ prefixMaxHeight c (s.1.val - 1) :=
    hhi ▸ blocksFun_le_prefixMaxHeight c (Nat.le_pred_of_lt hilt)
  exact compTableauInf_isSome_of_lt_prefixMaxHeight c ⟨s.1.val - 1, _⟩ (by dsimp only; omega)

/-- The source box $b(t)$ of the $\ast$-line attached to `s : StarIdx c`. -/
def starSource (c : Composition n) (s : StarIdx c) : Fin n :=
  (compTableauInf c ⟨s.1.val - 1, by have := starIdxPos c s; omega⟩
    (c.blocksFun s.1 - 1)).get (starSource_isSome c s)

/-- The target box $b(s)$ of the $\ast$-line attached to `s : StarIdx c`. -/
def starTarget (c : Composition n) (s : StarIdx c) : Fin n :=
  c.embedding s.1 ⟨c.blocksFun s.1 - 1, Nat.sub_lt (c.one_le_blocksFun s.1) zero_lt_one⟩

lemma starTarget_def (c : Composition n) (s : StarIdx c) : starTarget c s =
    c.embedding s.1 ⟨c.blocksFun s.1 - 1, Nat.sub_lt (c.one_le_blocksFun s.1) zero_lt_one⟩ := rfl

@[simp] lemma compTableauInf_prev_starSource (c : Composition n) (s : StarIdx c) :
    compTableauInf c ⟨s.1.val - 1, by have := starIdxPos c s; omega⟩
      (c.blocksFun s.1 - 1) = some (starSource c s) :=
  (Option.some_get (starSource_isSome c s)).symm

@[simp] lemma compTableauInf_self_starSource (c : Composition n) (s : StarIdx c) :
    compTableauInf c s.1 (c.blocksFun s.1) = some (starSource c s) := by
  have hspos := starIdxPos c s
  have hidx : s.1 = ⟨(s.1.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
  conv_lhs => rw [hidx]
  rw [compTableauInf_succ_col]; simp only [← hidx, lt_irrefl, s.2, ↓reduceIte]
  exact compTableauInf_prev_starSource c s

@[simp] lemma colOf_starTarget (c : Composition n) (s : StarIdx c) :
    colOf c (starTarget c s) = s.1 := colOf_embedding c s.1 _

@[simp] lemma rowOf_starTarget (c : Composition n) (s : StarIdx c) :
    rowOf c (starTarget c s) = c.blocksFun s.1 - 1 := rowOf_embedding c s.1 _

@[simp] lemma boxAt_starTarget (c : Composition n) (s : StarIdx c) :
    boxAt c s.1 (c.blocksFun s.1 - 1) = some (starTarget c s) := by
  have hpos := c.one_le_blocksFun s.1; rw [boxAt_of_lt c s.1 (by omega)]; rfl

@[simp] lemma compTableauInf_starTarget (c : Composition n) (s : StarIdx c) :
    compTableauInf c s.1 (c.blocksFun s.1 - 1) = some (starTarget c s) := by
  have hpos := c.one_le_blocksFun s.1
  rw [compTableauInf_subtableau c s.1 (by omega), boxAt_starTarget]

lemma starTarget_injective (c : Composition n) : Function.Injective (starTarget c) := fun _ _ h ↦
  Subtype.ext (by simpa only [colOf_starTarget] using congrArg (colOf c) h)

lemma starSource_col_lt_starTarget (c : Composition n) (s : StarIdx c) :
    c.index (starSource c s) < c.index (starTarget c s) := by
  have hmem := (compTableauInf_mem_implies_colOf_le c (compTableauInf_prev_starSource c s)).1
  have hspos := starIdxPos c s
  have hcol : colOf c (starSource c s) < s.1 := lt_of_le_of_lt hmem (by simp [Fin.lt_def]; omega)
  rw [← colOf_def, ← colOf_def (x := starTarget c s), colOf_starTarget]; exact hcol

/-- The nilradical matrix index `(starSource c s, starTarget c s)` associated to `s : StarIdx c`.
-/
def starNilIdx (c : Composition n) (s : StarIdx c) : NilradicalIdx c :=
  ⟨(starSource c s, starTarget c s), starSource_col_lt_starTarget c s⟩

lemma starNilIdx_injective (c : Composition n) : Function.Injective (starNilIdx c) :=
  fun _ _ h ↦ starTarget_injective c (congrArg (fun p : NilradicalIdx c ↦ p.1.2) h)

lemma isNeighbouringBlock_maxLeft {c : Composition n} {q : Fin c.length}
    (hq : HasLeftNeighbour c q) :
    let P := Finset.univ.filter fun i : Fin c.length ↦ i < q ∧ c.blocksFun i = c.blocksFun q
    have hne : P.Nonempty := let ⟨i, h1, h2⟩ := hq; ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, h1, h2⟩⟩
    IsNeighbouringBlock c (P.max' hne) q := by
  intro P hne
  have hmax := (Finset.mem_filter.mp (Finset.max'_mem P hne)).2
  exact (isNeighbouringBlock_def c _ _).mpr ⟨hmax.1, hmax.2, fun r hr₁ hr₂ hreq ↦
    absurd (Finset.le_max' P r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₂,
      hreq.trans hmax.2⟩)) (not_le.mpr hr₁)⟩

/-- Canonical bijection between `StarIdx c` and Benlolo--Sanderson neighbouring block pairs. -/
def starIdxEquivNeighbouring (c : Composition n) :
    StarIdx c ≃ {pq : Fin c.length × Fin c.length // IsNeighbouringBlock c pq.1 pq.2} where
  toFun s := ⟨(_, s.1), isNeighbouringBlock_maxLeft s.2⟩
  invFun pq := ⟨pq.1.2, pq.1.1, ((isNeighbouringBlock_def c _ _).mp pq.2).1,
    ((isNeighbouringBlock_def c _ _).mp pq.2).2.1⟩
  left_inv _ := Subtype.ext rfl
  right_inv pq := Subtype.ext <| Prod.ext (IsNeighbouringBlock.eq_left_of_eq_right
    (isNeighbouringBlock_maxLeft ⟨pq.1.1, ((isNeighbouringBlock_def c _ _).mp pq.2).1,
      ((isNeighbouringBlock_def c _ _).mp pq.2).2.1⟩) pq.2) rfl

/-- Predicate stating that there is a $\ast$-line from `a` to `b` in the diagram of `c`. -/
def starLine (c : Composition n) (a b : Fin n) : Prop :=
  ∃ s : StarIdx c, starSource c s = a ∧ starTarget c s = b

instance instDecidableRelStarLine (c : Composition n) : DecidableRel (starLine c) :=
  fun _ _ ↦ Fintype.decidableExistsFintype

@[simp] lemma starLine_iff (c : Composition n) (a b : Fin n) :
    starLine c a b ↔ ∃ s : StarIdx c, starSource c s = a ∧ starTarget c s = b := Iff.rfl

lemma starLine_index_lt {c : Composition n} {a b : Fin n} (h : starLine c a b) :
    c.index a < c.index b := by
  rcases h with ⟨s, rfl, rfl⟩; exact starSource_col_lt_starTarget c s

lemma starLine_col_lt {c : Composition n} {a b : Fin n} (h : starLine c a b) :
    colOf c a < colOf c b := starLine_index_lt h

lemma starLine_isRightDownGoing {c : Composition n} {a b : Fin n} (h : starLine c a b) :
    IsRightDownGoing c a b := by
  rcases h with ⟨s, rfl, rfl⟩; refine ⟨starSource_col_lt_starTarget c s, ?_⟩
  have hrow := (compTableauInf_mem_implies_colOf_le c (compTableauInf_prev_starSource c s)).2
  simpa only [rowOf_starTarget] using hrow

lemma starLine_isLeftUpGoing {c : Composition n} {a b : Fin n} (h : starLine c a b) :
    IsLeftUpGoing c b a := starLine_isRightDownGoing h

lemma starLine_injective_source (c : Composition n) {a₁ a₂ b : Fin n}
    (h₁ : starLine c a₁ b) (h₂ : starLine c a₂ b) : a₁ = a₂ := by
  rcases h₁ with ⟨s₁, rfl, hb₁⟩; rcases h₂ with ⟨s₂, rfl, hb₂⟩
  rw [starTarget_injective c (hb₁.trans hb₂.symm)]

/-- The profile staircase $\mathfrak{s}(t)$ of boxes with entry `t` in $\mathscr{T}(\infty)$. -/
def staircaseBoxes (c : Composition n) (t : Fin n) : Finset (Fin c.length × ℕ) :=
  (Finset.univ ×ˢ Finset.range (n + 1)).filter fun jr ↦ compTableauInf c jr.1 jr.2 = some t

@[simp] lemma mem_staircaseBoxes_iff (c : Composition n) (t : Fin n) (jr : Fin c.length × ℕ) :
    jr ∈ staircaseBoxes c t ↔ compTableauInf c jr.1 jr.2 = some t := by
  simp only [staircaseBoxes, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    Finset.mem_range, true_and, and_iff_right_iff_imp]
  intro h; exact Nat.lt_succ_of_le (row_le_total_of_compTableauInf_eq_some h)

/-- The set of steps $\mathfrak{s}_S(t)$ of the profile staircase $\mathfrak{s}(t)$. -/
def stepsOf (c : Composition n) (t : Fin n) : Finset (Fin n) :=
  (Finset.univ.filter fun s : StarIdx c ↦ starSource c s = t).image (starTarget c)

@[simp] lemma mem_stepsOf_iff (c : Composition n) (t b : Fin n) :
    b ∈ stepsOf c t ↔ ∃ s : StarIdx c, starSource c s = t ∧ starTarget c s = b := by
  simp [stepsOf]

/-- Equivalent characterization of `stepsOf c t` from downward drops of $\mathfrak{s}(t)$
(§6.1). -/
theorem mem_stepsOf_iff_staircase_drop (c : Composition n) (t b : Fin n) :
    b ∈ stepsOf c t ↔
      ∃ (j : Fin c.length) (hj : 0 < j.val) (r : ℕ), 0 < r ∧
        (⟨j.val - 1, by omega⟩, r - 1) ∈ staircaseBoxes c t ∧
        (j, r) ∈ staircaseBoxes c t ∧ compTableauInf c j (r - 1) = some b := by
  refine ⟨fun hb ↦ ?_, fun ⟨j, hj, r, hr, hprev, hcur, hb⟩ ↦ ?_⟩
  · rcases (mem_stepsOf_iff c t b).mp hb with ⟨s, rfl, rfl⟩
    exact ⟨s.1, starIdxPos c s, c.blocksFun s.1, c.one_le_blocksFun s.1,
      (mem_staircaseBoxes_iff c _ _).mpr (compTableauInf_prev_starSource c s),
      (mem_staircaseBoxes_iff c _ _).mpr (compTableauInf_self_starSource c s),
      compTableauInf_starTarget c s⟩
  · rw [mem_staircaseBoxes_iff] at hprev hcur
    have hidx : j = ⟨(j.val - 1) + 1, by omega⟩ :=
      Fin.ext (by change j.val = j.val - 1 + 1; omega)
    rcases compTableauInf_step_row c (j := ⟨j.val - 1, by omega⟩) (by dsimp only; omega)
      hprev (hidx ▸ hcur) with ⟨heq, _⟩ | ⟨_, hblk, hln⟩
    · omega
    · have hblk' : c.blocksFun j = r := by rw [hidx, hblk]; dsimp only; omega
      let s : StarIdx c := ⟨j, hidx ▸ hln⟩
      refine (mem_stepsOf_iff c t b).mpr ⟨s, ?_, ?_⟩
      · have hsrc := compTableauInf_prev_starSource c s
        rw [hblk', hprev] at hsrc; exact (Option.some.inj hsrc).symm
      · have htgt := compTableauInf_starTarget c s
        rw [hblk', hb] at htgt; exact (Option.some.inj htgt).symm

/-- The step sets $\mathfrak{s}_S(t)$ for $t \in \mathrm{Fin}\, n$ are pairwise disjoint. -/
theorem stepsOf_pairwise_disjoint (c : Composition n) :
    (Set.univ : Set (Fin n)).PairwiseDisjoint (stepsOf c) := by
  intro t₁ _ t₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
  intro b hb₁ hb₂
  rcases (mem_stepsOf_iff c t₁ b).mp hb₁ with ⟨s₁, rfl, h1⟩
  rcases (mem_stepsOf_iff c t₂ b).mp hb₂ with ⟨s₂, rfl, h2⟩
  exact hne (congrArg (starSource c) (starTarget_injective c (h1.trans h2.symm)))

/-- **Lemma 6.2(i)**: Right-going $\ast$-lines from $b(t)$ meet precisely $\mathfrak{s}_S(t)$. -/
theorem starLine_iff_mem_stepsOf (c : Composition n) (t b : Fin n) :
    starLine c t b ↔ b ∈ stepsOf c t := by rw [starLine_iff, mem_stepsOf_iff]

/-- **Lemma 6.2(ii)**: Every box $b$ has at most one left-going $\ast$-line, and when
$b \in \mathfrak{s}_S(t)$ it meets $b(t)$. -/
theorem existsUnique_left_starLine_of_mem_stepsOf (c : Composition n) {t b : Fin n}
    (hb : b ∈ stepsOf c t) : (∃! a : Fin n, starLine c a b) ∧ starLine c t b :=
  let htb := (starLine_iff_mem_stepsOf c t b).mpr hb
  ⟨⟨t, htb, fun _ ha ↦ starLine_injective_source c ha htb⟩, htb⟩

end StarLinesAndSteps

/-! ### Section 4: $1$-Lines, Weierstrass Slice $(e, V)$, and VS Quadruplets (§6.3–6.5) -/

section OneLinesAndSlice
variable {n : ℕ}

/-- The unique candidate right-going $1$-line endpoint from $b^f(t)$ (§6.3–6.4(i)). -/
def oneTarget? (c : Composition n) (t : Fin n) : Option (Fin n) :=
  if hj : (finColOf c t).val + 1 < c.length then
    let j' : Fin c.length := ⟨(finColOf c t).val + 1, hj⟩
    let r := finRowOf c t
    if c.blocksFun j' = r then boxAt c j' (r - 1) else boxAt c j' r
  else none

lemma oneTarget?_def (c : Composition n) (t : Fin n) : oneTarget? c t =
    if hj : (finColOf c t).val + 1 < c.length then
      let j' : Fin c.length := ⟨(finColOf c t).val + 1, hj⟩
      let r := finRowOf c t
      if c.blocksFun j' = r then boxAt c j' (r - 1) else boxAt c j' r
    else none := rfl

/-- Predicate stating that there is a $1$-line from `a` to `b` in $\ell(\mathscr{D})$. -/
def oneLine (c : Composition n) (a b : Fin n) : Prop := oneTarget? c a = some b

instance instDecidableRelOneLine (c : Composition n) : DecidableRel (oneLine c) :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = _))

@[simp] lemma oneLine_iff (c : Composition n) (a b : Fin n) :
    oneLine c a b ↔ oneTarget? c a = some b := Iff.rfl

/-- Coordinate characterization of `oneLine c a b`. -/
lemma oneLine_iff_coords (c : Composition n) (a b : Fin n) :
    oneLine c a b ↔
      ∃ hj : (finColOf c a).val + 1 < c.length,
        let j' : Fin c.length := ⟨(finColOf c a).val + 1, hj⟩
        colOf c b = j' ∧
          ((c.blocksFun j' = finRowOf c a ∧ rowOf c b + 1 = finRowOf c a) ∨
           (c.blocksFun j' ≠ finRowOf c a ∧ rowOf c b = finRowOf c a)) := by
  refine ⟨fun h ↦ ?_, fun ⟨hj, hcol, hrow⟩ ↦ ?_⟩
  · rw [oneLine_iff, oneTarget?_def] at h
    by_cases hj : (finColOf c a).val + 1 < c.length
    · simp only [hj, ↓reduceDIte] at h
      have hpos := c.one_le_blocksFun ⟨(finColOf c a).val + 1, hj⟩
      by_cases heq : c.blocksFun ⟨(finColOf c a).val + 1, hj⟩ = finRowOf c a
      · simp only [heq, ↓reduceIte, boxAt_eq_some_iff] at h
        exact ⟨hj, h.1, Or.inl ⟨heq, by omega⟩⟩
      · simp only [heq, ↓reduceIte, boxAt_eq_some_iff] at h
        exact ⟨hj, h.1, Or.inr ⟨heq, h.2⟩⟩
    · simp only [hj, ↓reduceDIte] at h; exact absurd h (by simp)
  · rw [oneLine_iff, oneTarget?_def]; simp only [hj, ↓reduceDIte]
    rcases hrow with ⟨heq, hrow⟩ | ⟨hne, hrow⟩
    · simp only [heq, ↓reduceIte, boxAt_eq_some_iff]; exact ⟨hcol, by omega⟩
    · simp only [hne, ↓reduceIte, boxAt_eq_some_iff]; exact ⟨hcol, hrow⟩

lemma oneLine_col_lt {c : Composition n} {a b : Fin n} (h : oneLine c a b) :
    colOf c a < colOf c b := by
  obtain ⟨hj, hcol, _⟩ := (oneLine_iff_coords c a b).mp h
  exact lt_of_le_of_lt (colOf_le_finColOf c a) (hcol ▸ by simp [Fin.lt_def])

lemma oneLine_index_lt {c : Composition n} {a b : Fin n} (h : oneLine c a b) :
    c.index a < c.index b := oneLine_col_lt h

/-- **Lemma 6.4(i)** (uniqueness): At most one right-going $1$-line leaves `a`. -/
theorem oneLine_inj_right (c : Composition n) {a b₁ b₂ : Fin n}
    (h₁ : oneLine c a b₁) (h₂ : oneLine c a b₂) : b₁ = b₂ :=
  Option.some.inj (((oneLine_iff c a b₁).mp h₁).symm.trans ((oneLine_iff c a b₂).mp h₂))

/-- **Lemma 6.4(i)** (existence): A unique right-going $1$-line leaves `a` when
`(finColOf c a).val + 1 < c.length`. -/
theorem existsUnique_oneLine_of_finColOf_add_one_lt (c : Composition n) {a : Fin n}
    (hj : (finColOf c a).val + 1 < c.length) : ∃! b : Fin n, oneLine c a b := by
  let j' : Fin c.length := ⟨(finColOf c a).val + 1, hj⟩
  have hle := finRowOf_le_blocksFun_succ hj; have hpos := c.one_le_blocksFun j'
  by_cases heq : c.blocksFun j' = finRowOf c a
  · refine ⟨c.embedding j' ⟨finRowOf c a - 1, by dsimp [j'] at *; omega⟩, ?_,
      fun _ hb ↦ oneLine_inj_right c hb ?_⟩ <;>
      exact (oneLine_iff_coords c a _).mpr ⟨hj, colOf_embedding _ _ _,
        Or.inl ⟨heq, by rw [rowOf_embedding]; dsimp [j'] at *; omega⟩⟩
  · refine ⟨c.embedding j' ⟨finRowOf c a, by dsimp [j'] at *; omega⟩, ?_,
      fun _ hb ↦ oneLine_inj_right c hb ?_⟩ <;>
      exact (oneLine_iff_coords c a _).mpr ⟨hj, colOf_embedding _ _ _,
        Or.inr ⟨heq, rowOf_embedding _ _ _⟩⟩

lemma not_oneLine_of_length_le_finColOf_add_one (c : Composition n) {a : Fin n}
    (hj : c.length ≤ (finColOf c a).val + 1) (b : Fin n) : ¬ oneLine c a b := fun h ↦ by
  obtain ⟨hlt, _⟩ := (oneLine_iff_coords c a b).mp h; omega

private lemma finCol_eq_of_not_mem_succ {c : Composition n} {j : Fin c.length}
    (hj : j.val + 1 < c.length) {r : ℕ} {a : Fin n} (hjr : compTableauInf c j r = some a)
    (hnot : ∀ r', compTableauInf c ⟨j.val + 1, hj⟩ r' ≠ some a) :
    finColOf c a = j ∧ finRowOf c a = r := by
  have hcola : colOf c a ≤ j := (compTableauInf_mem_implies_colOf_le c hjr).1
  have hjle : j ≤ finColOf c a := le_finColOf_of_compTableauInf_eq_some hjr
  have hlt_j' : finColOf c a < ⟨j.val + 1, hj⟩ := by
    by_contra hge
    obtain ⟨r', _, _, hr'⟩ := compTableauInf_lt_finColOf c
      (le_trans hcola (show j.val ≤ (⟨j.val + 1, hj⟩ : Fin c.length).val by dsimp; omega))
      (not_lt.mp hge)
    exact hnot r' hr'
  have hfc : finColOf c a = j := Fin.ext (by
    have h1 : j.val ≤ (finColOf c a).val := hjle
    have h2 : (finColOf c a).val < j.val + 1 := hlt_j'; omega)
  exact ⟨hfc, ((compTableauInf_eq_some_finColOf_iff).mp (hfc ▸ hjr)).symm⟩

private lemma not_mem_succ_of_eq_some_of_ne_succ {c : Composition n} {j : Fin c.length}
    (hj : j.val + 1 < c.length) {u : ℕ} (hu : u < c.blocksFun ⟨j.val + 1, hj⟩) {a : Fin n}
    (hju : compTableauInf c j u = some a)
    (hne : compTableauInf c ⟨j.val + 1, hj⟩ (u + 1) ≠ some a) :
    finColOf c a = j ∧ finRowOf c a = u := by
  have hcola : colOf c a ≤ j := (compTableauInf_mem_implies_colOf_le c hju).1
  refine finCol_eq_of_not_mem_succ hj hju fun r' hr' ↦ ?_
  rw [compTableauInf_succ_col] at hr'; split_ifs at hr' with hlt heq hln
  · rw [boxAt_eq_some_iff] at hr'
    have hc : (colOf c a).val = j.val + 1 := congrArg Fin.val hr'.1
    have hca : (colOf c a).val ≤ j.val := hcola; omega
  · have hpos := c.one_le_blocksFun ⟨j.val + 1, hj⟩
    have hr'_eq : c.blocksFun ⟨j.val + 1, hj⟩ - 1 = u :=
      compTableauInf_col_injective c j hr' hju
    apply hne; rw [show u + 1 = c.blocksFun ⟨j.val + 1, hj⟩ by omega, compTableauInf_succ_col]
    simp only [lt_irrefl, hln, ↓reduceIte]; exact hr'
  · have : c.blocksFun ⟨j.val + 1, hj⟩ = u := compTableauInf_col_injective c j hr' hju; omega
  · have : r' = u := compTableauInf_col_injective c j hr' hju; omega

private lemma not_mem_succ_of_eq_some_succ {c : Composition n} {j : Fin c.length}
    (hj : j.val + 1 < c.length) {u : ℕ} (hu : u < c.blocksFun ⟨j.val + 1, hj⟩) {s a : Fin n}
    (hjs : compTableauInf c j u = some s)
    (hj's : compTableauInf c ⟨j.val + 1, hj⟩ (u + 1) = some s)
    (hja : compTableauInf c j (u + 1) = some a) :
    finColOf c a = j ∧ finRowOf c a = u + 1 ∧ c.blocksFun ⟨j.val + 1, hj⟩ = u + 1 := by
  have hcols : colOf c s ≤ j := (compTableauInf_mem_implies_colOf_le c hjs).1
  have hcola : colOf c a ≤ j := (compTableauInf_mem_implies_colOf_le c hja).1
  have hblk_le : c.blocksFun ⟨j.val + 1, hj⟩ ≤ u + 1 := by
    by_contra hgt
    rw [compTableauInf_subtableau c ⟨j.val + 1, hj⟩ (not_le.mp hgt), boxAt_eq_some_iff] at hj's
    have hcs1 : (colOf c s).val = j.val + 1 := congrArg Fin.val hj's.1
    have hcs2 : (colOf c s).val ≤ j.val := hcols; omega
  have hblk : c.blocksFun ⟨j.val + 1, hj⟩ = u + 1 := by omega
  have hnot : ∀ r', compTableauInf c ⟨j.val + 1, hj⟩ r' ≠ some a := by
    intro r' hr'; rw [compTableauInf_succ_col] at hr'; split_ifs at hr' with hlt heq hln
    · rw [boxAt_eq_some_iff] at hr'
      have hca : (colOf c a).val = j.val + 1 := congrArg Fin.val hr'.1
      have hca2 : (colOf c a).val ≤ j.val := hcola; omega
    · have : c.blocksFun ⟨j.val + 1, hj⟩ - 1 = u + 1 :=
        compTableauInf_col_injective c j hr' hja
      omega
    · have hne : s ≠ a := fun hsa ↦ by
        rw [← hsa] at hja; have := compTableauInf_col_injective c j hjs hja; omega
      rw [← hblk, compTableauInf_succ_col] at hj's
      simp only [lt_irrefl, hln, ↓reduceIte] at hj's
      rw [hj's] at hr'; exact hne (Option.some.inj hr')
    · have : r' = u + 1 := compTableauInf_col_injective c j hr' hja; omega
  obtain ⟨hfc, hfr⟩ := finCol_eq_of_not_mem_succ hj hja hnot; exact ⟨hfc, hfr, hblk⟩

/-- **Lemma 6.4(ii)** (case characterization): Left-going $1$-lines terminating at `b` are
characterized by Cases (a) and (b) in $\mathscr{T}(\infty)$. -/
theorem oneLine_to_iff_cases (c : Composition n) (a b : Fin n) :
    oneLine c a b ↔
      ∃ hj' : 0 < (colOf c b).val,
        let j : Fin c.length := ⟨(colOf c b).val - 1, by omega⟩
        let u := rowOf c b
        (compTableauInf c j u = some a ∧ compTableauInf c (colOf c b) (u + 1) ≠ some a) ∨
        (∃ s : Fin n, compTableauInf c j u = some s ∧
          compTableauInf c (colOf c b) (u + 1) = some s ∧
          compTableauInf c j (u + 1) = some a) := by
  refine ⟨fun hab ↦ ?_, fun ⟨hj', hcases⟩ ↦ ?_⟩
  · obtain ⟨hj, hcolb, hrowb⟩ := (oneLine_iff_coords c a b).mp hab
    have hcb_val : (colOf c b).val = (finColOf c a).val + 1 := congrArg Fin.val hcolb
    have hcb_pos : 0 < (colOf c b).val := by omega
    have hcol_prev : (⟨(colOf c b).val - 1, by omega⟩ : Fin c.length) = finColOf c a :=
      Fin.ext (by change (colOf c b).val - 1 = (finColOf c a).val; omega)
    rcases hrowb with ⟨heq, hrow⟩ | ⟨_, hrow⟩
    · have hln := hasLeftNeighbour_of_finRowOf_eq_blocksFun_succ hj heq.symm
      have h_prev_succ : compTableauInf c ⟨(colOf c b).val - 1, by omega⟩ (rowOf c b + 1) =
          some a := by rw [hcol_prev, hrow]; exact compTableauInf_finColOf_finRowOf c a
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp
        (compTableauInf_no_gaps c (finColOf c a) (r₁ := rowOf c b) (r₂ := rowOf c b + 1)
          (by omega) (by rw [hrow]; simp))
      have hj_succ : compTableauInf c (colOf c b) (rowOf c b + 1) = some s := by
        have hidx : colOf c b = ⟨(colOf c b).val - 1 + 1, by omega⟩ :=
          Fin.ext (by change (colOf c b).val = (colOf c b).val - 1 + 1; omega)
        have hln' : HasLeftNeighbour c ⟨(colOf c b).val - 1 + 1, by omega⟩ :=
          hidx ▸ (hcolb ▸ hln)
        have hblk' : c.blocksFun ⟨(colOf c b).val - 1 + 1, by omega⟩ = rowOf c b + 1 := by
          rw [← hidx, hcolb]; exact heq.trans hrow.symm
        conv_lhs => rw [hidx]
        rw [compTableauInf_succ_col]
        simp only [hblk', lt_irrefl, hln', ↓reduceIte, Nat.add_sub_cancel, hcol_prev]; exact hs
      exact ⟨hcb_pos, Or.inr ⟨s, hcol_prev.symm ▸ hs, hj_succ, h_prev_succ⟩⟩
    · exact ⟨hcb_pos, Or.inl ⟨by rw [hcol_prev, hrow]; exact compTableauInf_finColOf_finRowOf c a,
        compTableauInf_ne_some_of_finColOf_lt (hcolb ▸ by simp [Fin.lt_def]) _⟩⟩
  · let j' := colOf c b; let j : Fin c.length := ⟨j'.val - 1, by omega⟩; let u := rowOf c b
    have hj : j.val + 1 < c.length := by dsimp [j]; omega
    have hj'_eq : j' = ⟨j.val + 1, hj⟩ := Fin.ext (by change j'.val = j'.val - 1 + 1; omega)
    have hu : u < c.blocksFun ⟨j.val + 1, hj⟩ := hj'_eq ▸ rowOf_lt_blocksFun c b
    rcases hcases with ⟨hju, hne⟩ | ⟨s, hjs, hj's, hja⟩
    · obtain ⟨hfc, hfr⟩ := not_mem_succ_of_eq_some_of_ne_succ hj hu hju (hj'_eq ▸ hne)
      have hfc_lt : (finColOf c a).val + 1 < c.length := hfc ▸ hj
      have hfc_val : (finColOf c a).val = j.val := congrArg Fin.val hfc
      have hcol : colOf c b = ⟨(finColOf c a).val + 1, hfc_lt⟩ :=
        Fin.ext (by change j'.val = (finColOf c a).val + 1; dsimp [j] at hfc_val; omega)
      exact (oneLine_iff_coords c a b).mpr ⟨hfc_lt, hcol,
        Or.inr ⟨by rw [← hcol, hfr]; exact ne_of_gt (rowOf_lt_blocksFun c b), hfr.symm⟩⟩
    · obtain ⟨hfc, hfr, hblk⟩ := not_mem_succ_of_eq_some_succ hj hu hjs (hj'_eq ▸ hj's) hja
      have hfc_lt : (finColOf c a).val + 1 < c.length := hfc ▸ hj
      have hfc_val : (finColOf c a).val = j.val := congrArg Fin.val hfc
      have hcol : colOf c b = ⟨(finColOf c a).val + 1, hfc_lt⟩ :=
        Fin.ext (by change j'.val = (finColOf c a).val + 1; dsimp [j] at hfc_val; omega)
      have hblk' : c.blocksFun ⟨(finColOf c a).val + 1, hfc_lt⟩ = finRowOf c a := by
        rw [← hcol]; exact (hj'_eq ▸ hblk).trans hfr.symm
      exact (oneLine_iff_coords c a b).mpr ⟨hfc_lt, hcol, Or.inl ⟨hblk', hfr.symm⟩⟩

/-- **Lemma 6.4(ii)** (uniqueness): At most one left-going $1$-line enters any box `b`. -/
theorem oneLine_inj_left (c : Composition n) {a₁ a₂ b : Fin n}
    (h₁ : oneLine c a₁ b) (h₂ : oneLine c a₂ b) : a₁ = a₂ := by
  obtain ⟨_, hc₁⟩ := (oneLine_to_iff_cases c a₁ b).mp h₁
  obtain ⟨_, hc₂⟩ := (oneLine_to_iff_cases c a₂ b).mp h₂
  rcases hc₁ with ⟨h1u, h1ne⟩ | ⟨s₁, h1s, h1s', h1a⟩ <;>
    rcases hc₂ with ⟨h2u, h2ne⟩ | ⟨s₂, h2s, h2s', h2a⟩
  · exact Option.some.inj (h1u.symm.trans h2u)
  · exact absurd (Option.some.inj (h1u.symm.trans h2s) ▸ h2s') h1ne
  · exact absurd (Option.some.inj (h2u.symm.trans h1s) ▸ h1s') h2ne
  · exact Option.some.inj (h1a.symm.trans h2a)

lemma not_oneLine_and_starLine (c : Composition n) {a b : Fin n}
    (h1 : oneLine c a b) : ¬ starLine c a b := by
  intro hs; rcases (starLine_iff c a b).mp hs with ⟨s, rfl, rfl⟩
  have hle : s.1 ≤ finColOf c (starSource c s) :=
    le_finColOf_of_compTableauInf_eq_some (compTableauInf_self_starSource c s)
  obtain ⟨_, hcol, _⟩ := (oneLine_iff_coords c (starSource c s) (starTarget c s)).mp h1
  rw [colOf_starTarget] at hcol
  have h1v : s.1.val ≤ (finColOf c (starSource c s)).val := hle
  have h2v : s.1.val = (finColOf c (starSource c s)).val + 1 := congrArg Fin.val hcol; omega

/-- The root vector in `parabolicNilradical c R` attached to `p : NilradicalIdx c`. -/
def rootVec (c : Composition n) (R : Type*) [CommRing R] (p : NilradicalIdx c) :
    parabolicNilradical c R := nilradicalEquiv c R (Pi.single p 1)

lemma rootVec_def (c : Composition n) (R : Type*) [CommRing R] (p : NilradicalIdx c) :
    rootVec c R p = nilradicalEquiv c R (Pi.single p 1) := rfl

@[simp] lemma rootVec_apply_val (c : Composition n) (R : Type*) [CommRing R] (p : NilradicalIdx c)
    (i j : Fin n) : (rootVec c R p).val.val i j = if i = p.1.1 ∧ j = p.1.2 then 1 else 0 := by
  rw [rootVec_def, nilradicalEquiv_apply_val, nilradicalToMatrix_apply]
  by_cases hlt : c.index i < c.index j
  · simp only [hlt, ↓reduceDIte, Pi.single_apply, Subtype.ext_iff, Prod.ext_iff, eq_comm]
  · simp only [hlt, ↓reduceDIte]
    exact (ite_eq_right_iff.mpr fun hij ↦ absurd (hij.1 ▸ hij.2 ▸ p.2) hlt).symm

lemma rootVec_mem_columnBlock (c : Composition n) (R : Type*) [CommRing R] (p : NilradicalIdx c) :
    rootVec c R p ∈ columnBlock c (c.index p.1.2) R := fun _ _ hab ↦ by
  rw [rootVec_apply_val]; exact ite_eq_right_iff.mpr fun heq ↦ absurd (heq.2 ▸ rfl) hab

/-- Coordinate function on `NilradicalIdx c` representing the slice base element $e$ (§2.2). -/
def eCoord (c : Composition n) (R : Type*) [CommRing R] : NilradicalIdx c → R :=
  fun p ↦ if oneLine c p.1.1 p.1.2 then 1 else 0

lemma eCoord_def (c : Composition n) (R : Type*) [CommRing R] :
    eCoord c R = fun p ↦ if oneLine c p.1.1 p.1.2 then 1 else 0 := rfl

@[simp] lemma eCoord_apply (c : Composition n) (R : Type*) [CommRing R] (p : NilradicalIdx c) :
    eCoord c R p = if oneLine c p.1.1 p.1.2 then 1 else 0 := rfl

/-- The nilpotent base element $e \in \mathfrak{m}$ of the Weierstrass slice $e + V$ (§2.2). -/
def eElem (c : Composition n) (R : Type*) [CommRing R] : parabolicNilradical c R :=
  nilradicalEquiv c R (eCoord c R)

lemma eElem_def (c : Composition n) (R : Type*) [CommRing R] :
    eElem c R = nilradicalEquiv c R (eCoord c R) := rfl

@[simp] lemma eElem_apply_val (c : Composition n) (R : Type*) [CommRing R] (i j : Fin n) :
    (eElem c R).val.val i j = if oneLine c i j then 1 else 0 := by
  rw [eElem_def, nilradicalEquiv_apply_val, nilradicalToMatrix_apply]
  by_cases hlt : c.index i < c.index j
  · simp only [hlt, ↓reduceDIte, eCoord_apply]
  · simp only [hlt, ↓reduceDIte]
    exact (ite_eq_right_iff.mpr fun h1 ↦ absurd (oneLine_index_lt h1) hlt).symm

/-- Linear inclusion mapping `StarIdx c → R` onto the coordinate subspace $V$ (§2.2). -/
def starIncl (c : Composition n) (R : Type*) [CommRing R] :
    (StarIdx c → R) →ₗ[R] (NilradicalIdx c → R) where
  toFun v := ∑ s : StarIdx c, v s • Pi.single (starNilIdx c s) 1
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

lemma starIncl_def (c : Composition n) (R : Type*) [CommRing R] (v : StarIdx c → R) :
    starIncl c R v = ∑ s : StarIdx c, v s • Pi.single (starNilIdx c s) 1 := rfl

lemma starIncl_apply (c : Composition n) (R : Type*) [CommRing R] (v : StarIdx c → R)
    (p : NilradicalIdx c) :
    starIncl c R v p = ∑ s : StarIdx c, if starNilIdx c s = p then v s else 0 := by
  rw [starIncl_def, Finset.sum_apply]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
  exact if_congr (by rw [eq_comm]) rfl rfl

@[simp] lemma starIncl_apply_starNilIdx (c : Composition n) (R : Type*) [CommRing R]
    (v : StarIdx c → R) (s : StarIdx c) : starIncl c R v (starNilIdx c s) = v s := by
  rw [starIncl_apply, Finset.sum_eq_single s
    (fun s' _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd (starNilIdx_injective c h) hne)
    (fun h ↦ absurd (Finset.mem_univ s) h), ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn]

lemma starIncl_apply_eq_zero (c : Composition n) (R : Type*) [CommRing R] (v : StarIdx c → R)
    {p : NilradicalIdx c} (hp : ∀ s : StarIdx c, starNilIdx c s ≠ p) :
    starIncl c R v p = 0 := by
  simp only [starIncl_apply]; exact Finset.sum_eq_zero fun s _ ↦ by simp [hp s]

theorem starIncl_injective (c : Composition n) (R : Type*) [CommRing R] :
    Function.Injective (starIncl c R) := by
  intro v₁ v₂ h; ext s
  have := congrFun h (starNilIdx c s); simpa only [starIncl_apply_starNilIdx] using this

/-- Coordinate subspace $V \subset \mathrm{NilradicalIdx}\, c \to R$ spanned by $\ast$-lines. -/
def vSubspace (c : Composition n) (R : Type*) [CommRing R] :
    Submodule R (NilradicalIdx c → R) := LinearMap.range (starIncl c R)

lemma vSubspace_def (c : Composition n) (R : Type*) [CommRing R] :
    vSubspace c R = LinearMap.range (starIncl c R) := rfl

lemma mem_vSubspace_iff (c : Composition n) (R : Type*) [CommRing R] (x : NilradicalIdx c → R) :
    x ∈ vSubspace c R ↔ ∀ p : NilradicalIdx c, (∀ s : StarIdx c, starNilIdx c s ≠ p) → x p = 0 :=
  ⟨fun ⟨v, hv⟩ p hp ↦ hv ▸ starIncl_apply_eq_zero c R v hp, fun hx ↦ by
    refine ⟨fun s ↦ x (starNilIdx c s), ?_⟩; ext p
    by_cases h : ∃ s : StarIdx c, starNilIdx c s = p
    · rcases h with ⟨s, rfl⟩; rw [starIncl_apply_starNilIdx]
    · push Not at h; rw [starIncl_apply_eq_zero c R _ h, hx p h]⟩

/-- A VS quadruplet `(i, j, k, l)` satisfies `oneLine i j`, `starLine j k`, `oneLine k l`
(§5.10, §6.5). -/
def IsVSQuadruplet (c : Composition n) (i j k l : Fin n) : Prop :=
  oneLine c i j ∧ starLine c j k ∧ oneLine c k l

instance instDecidableIsVSQuadruplet (c : Composition n) (i j k l : Fin n) :
    Decidable (IsVSQuadruplet c i j k l) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

@[simp] lemma isVSQuadruplet_iff (c : Composition n) (i j k l : Fin n) :
    IsVSQuadruplet c i j k l ↔ oneLine c i j ∧ starLine c j k ∧ oneLine c k l := Iff.rfl

/-- Dotted $1$-lines `(j, l)` arising from VS quadruplets `(i, j, k, l)` (§6.5). -/
def dottedLine (c : Composition n) (j l : Fin n) : Prop :=
  ∃ i k : Fin n, IsVSQuadruplet c i j k l

instance instDecidableRelDottedLine (c : Composition n) : DecidableRel (dottedLine c) :=
  fun _ _ ↦ Fintype.decidableExistsFintype

@[simp] lemma dottedLine_iff (c : Composition n) (j l : Fin n) :
    dottedLine c j l ↔ ∃ i k : Fin n, IsVSQuadruplet c i j k l := Iff.rfl

lemma dottedLine_index_lt {c : Composition n} {j l : Fin n} (h : dottedLine c j l) :
    c.index j < c.index l := by
  rcases h with ⟨i, k, _, hjk, hkl⟩; exact (starLine_index_lt hjk).trans (oneLine_index_lt hkl)

lemma not_oneLine_and_dottedLine (c : Composition n) {j l : Fin n}
    (h1 : oneLine c j l) : ¬ dottedLine c j l := by
  rintro ⟨i, k, _, hjk, hkl⟩
  exact absurd ((oneLine_inj_left c h1 hkl) ▸ starLine_index_lt hjk) (lt_irrefl _)

lemma not_starLine_and_dottedLine (c : Composition n) {j l : Fin n}
    (hs : starLine c j l) : ¬ dottedLine c j l := by
  rintro ⟨i, k, _, hjk, hkl⟩
  rcases (starLine_iff c j l).mp hs with ⟨sl, rfl, rfl⟩
  rcases (starLine_iff c (starSource c sl) k).mp hjk with ⟨sk, hkj_src, rfl⟩
  have hpre : PreceqLt c (starTarget c sk) (starSource c sl) := by
    have hpos := c.one_le_blocksFun sk.1
    exact compTableauInf_col_strictMono_preceq c sk.1 (by omega)
      (compTableauInf_starTarget c sk) (hkj_src ▸ compTableauInf_self_starSource c sk)
  obtain ⟨_, hcol, hrow⟩ := (oneLine_iff_coords c (starTarget c sk) (starTarget c sl)).mp hkl
  rw [colOf_starTarget] at hcol
  have hcol_v : sl.1.val = (finColOf c (starTarget c sk)).val + 1 := congrArg Fin.val hcol
  have hprev_eq : finColOf c (starTarget c sk) =
      ⟨sl.1.val - 1, by have := starIdxPos c sl; omega⟩ :=
    Fin.ext (by change (finColOf c (starTarget c sk)).val = sl.1.val - 1; omega)
  have hpos := c.one_le_blocksFun sl.1
  have hrow_ge : c.blocksFun sl.1 - 1 ≤ finRowOf c (starTarget c sk) := by
    rw [rowOf_starTarget] at hrow; rcases hrow with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have htab_k := compTableauInf_finColOf_finRowOf c (starTarget c sk)
  rw [hprev_eq] at htab_k
  rcases Nat.eq_or_lt_of_le hrow_ge with h_eq | h_lt
  · rw [← h_eq, compTableauInf_prev_starSource c sl] at htab_k
    exact hpre.ne (Option.some.inj htab_k.symm)
  · exact hpre.asymm (compTableauInf_col_strictMono_preceq c
      ⟨sl.1.val - 1, by have := starIdxPos c sl; omega⟩ h_lt
      (compTableauInf_prev_starSource c sl) htab_k)

/-- Coordinate function of the enlarged element $e_{VS} \in \mathfrak{m}$ (§5.10). -/
def eVSCoord (c : Composition n) (R : Type*) [CommRing R] : NilradicalIdx c → R :=
  fun p ↦ if oneLine c p.1.1 p.1.2 ∨ dottedLine c p.1.1 p.1.2 then 1 else 0

@[simp] lemma eVSCoord_apply (c : Composition n) (R : Type*) [CommRing R] (p : NilradicalIdx c) :
    eVSCoord c R p = if oneLine c p.1.1 p.1.2 ∨ dottedLine c p.1.1 p.1.2 then 1 else 0 := rfl

/-- The enlarged element $e_{VS} \in \mathfrak{m}$ (§5.10). -/
def eVSElem (c : Composition n) (R : Type*) [CommRing R] : parabolicNilradical c R :=
  nilradicalEquiv c R (eVSCoord c R)

@[simp] lemma eVSElem_apply_val (c : Composition n) (R : Type*) [CommRing R] (i j : Fin n) :
    (eVSElem c R).val.val i j = if oneLine c i j ∨ dottedLine c i j then 1 else 0 := by
  rw [eVSElem, nilradicalEquiv_apply_val, nilradicalToMatrix_apply]
  by_cases hlt : c.index i < c.index j
  · simp only [hlt, ↓reduceDIte, eVSCoord_apply]
  · simp only [hlt, ↓reduceDIte]
    refine (ite_eq_right_iff.mpr fun h1 ↦ ?_).symm
    rcases h1 with h1 | hd
    · exact absurd (oneLine_index_lt h1) hlt
    · exact absurd (dottedLine_index_lt hd) hlt

/-- Index subtype of all $1$-lines (solid and dotted) in $\mathscr{T}(\infty)$. -/
abbrev EVSIdx (c : Composition n) : Type :=
  {p : NilradicalIdx c // oneLine c p.1.1 p.1.2 ∨ dottedLine c p.1.1 p.1.2}

/-- The subspace $E_{VS} \subset \mathfrak{m}$ supported on all solid and dotted $1$-lines. -/
def eVS (c : Composition n) (R : Type*) [CommRing R] : Submodule R (parabolicNilradical c R) where
  carrier := {X : parabolicNilradical c R | ∀ p : NilradicalIdx c,
    ¬ (oneLine c p.1.1 p.1.2 ∨ dottedLine c p.1.1 p.1.2) → X.val.val p.1.1 p.1.2 = 0}
  zero_mem' _ _ := rfl
  add_mem' hX hY p hp := by simp [hX p hp, hY p hp]
  smul_mem' _ _ hX p hp := by simp [hX p hp]

@[simp] lemma mem_eVS_iff {c : Composition n} {R : Type*} [CommRing R]
    {X : parabolicNilradical c R} :
    X ∈ eVS c R ↔ ∀ p : NilradicalIdx c,
      ¬ (oneLine c p.1.1 p.1.2 ∨ dottedLine c p.1.1 p.1.2) → X.val.val p.1.1 p.1.2 = 0 := Iff.rfl

lemma eElem_mem_eVS (c : Composition n) (R : Type*) [CommRing R] : eElem c R ∈ eVS c R := by
  intro p hp; rw [eElem_apply_val]; exact ite_eq_right_iff.mpr fun h1 ↦ absurd (Or.inl h1) hp

lemma eVSElem_mem_eVS (c : Composition n) (R : Type*) [CommRing R] :
    eVSElem c R ∈ eVS c R := by
  intro p hp; rw [eVSElem_apply_val]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hp

/-- Linear equivalence between `eVS c R` and coordinate functions on `EVSIdx c`. -/
def eVSEquiv (c : Composition n) (R : Type*) [CommRing R] :
    eVS c R ≃ₗ[R] (EVSIdx c → R) where
  toFun X p := X.1.val.val p.1.1.1 p.1.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨nilradicalEquiv c R fun p ↦
      if h : oneLine c p.1.1 p.1.2 ∨ dottedLine c p.1.1 p.1.2 then f ⟨p, h⟩ else 0, by
    intro p hp; rw [nilradicalEquiv_apply_val, nilradicalToMatrix_apply]
    simp only [p.2, ↓reduceDIte, hp]⟩
  left_inv X := by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; ext i j
    change (nilradicalEquiv c R _).val.val i j = X.1.val.val i j
    rw [nilradicalEquiv_apply_val, nilradicalToMatrix_apply]
    by_cases hlt : c.index i < c.index j
    · simp only [hlt, ↓reduceDIte]
      by_cases h1 : oneLine c i j ∨ dottedLine c i j
      · simp only [h1, ↓reduceDIte]
      · simp only [h1, ↓reduceDIte]; exact (X.2 ⟨(i, j), hlt⟩ h1).symm
    · simp only [hlt, ↓reduceDIte]
      exact ((mem_parabolicNilradical_iff.mp X.1.2) i j (not_lt.mp hlt)).symm
  right_inv f := funext fun p ↦ by
    change (nilradicalEquiv c R _).val.val p.1.1.1 p.1.1.2 = f p
    rw [nilradicalEquiv_apply_val, nilradicalToMatrix_apply]
    simp only [p.1.2, ↓reduceDIte, p.2]

/-- Canonical root-vector basis of $E_{VS}$ indexed by solid and dotted $1$-lines. -/
noncomputable def eVSBasis (c : Composition n) (R : Type*) [CommRing R] :
    Module.Basis (EVSIdx c) R (eVS c R) :=
  (Pi.basisFun R (EVSIdx c)).map (eVSEquiv c R).symm

@[simp] lemma eVSBasis_apply (c : Composition n) (R : Type*) [CommRing R] (p : EVSIdx c) :
    ((eVSBasis c R p : eVS c R) : parabolicNilradical c R) = rootVec c R p.1 := by
  rw [eVSBasis, Module.Basis.map_apply, Pi.basisFun_apply]; dsimp [eVSEquiv]
  apply Subtype.ext; apply Subtype.ext; ext i j
  change (nilradicalEquiv c R _).val.val i j = (rootVec c R p.1).val.val i j
  rw [nilradicalEquiv_apply_val, nilradicalToMatrix_apply, rootVec_apply_val]
  by_cases hlt : c.index i < c.index j
  · simp only [hlt, ↓reduceDIte]
    by_cases h1 : oneLine c i j ∨ dottedLine c i j
    · simp only [h1, ↓reduceDIte, Pi.single_apply, Subtype.ext_iff, Prod.ext_iff, eq_comm]
    · simp only [h1, ↓reduceDIte]
      exact (ite_eq_right_iff.mpr fun hij ↦ absurd (hij.1 ▸ hij.2 ▸ p.2) h1).symm
  · simp only [hlt, ↓reduceDIte]
    exact (ite_eq_right_iff.mpr fun hij ↦ absurd (hij.1 ▸ hij.2 ▸ p.1.2) hlt).symm

/-- **Lemma 6.5**: $E_{VS}$ equals the $R$-span of the root vectors of all solid $1$-lines and
all dotted $1$-lines arising from VS quadruplets in $\mathscr{T}(\infty)$. -/
theorem eVS_eq_span_oneLines_and_dotted (c : Composition n) (R : Type*) [CommRing R] :
    eVS c R = Submodule.span R
      ({rootVec c R p | (p : NilradicalIdx c) (_ : oneLine c p.1.1 p.1.2)} ∪
       {rootVec c R p | (p : NilradicalIdx c) (_ : dottedLine c p.1.1 p.1.2)}) := by
  apply le_antisymm
  · intro X hX
    have hsum : X = ∑ p : EVSIdx c, (X.val.val p.1.1.1 p.1.1.2) • rootVec c R p.1 := by
      apply Subtype.ext; apply Subtype.ext; ext i j
      have hcoe : ∀ (S : Finset (EVSIdx c)) (f : EVSIdx c → parabolicNilradical c R),
          (∑ q ∈ S, f q).val.val i j = ∑ q ∈ S, (f q).val.val i j := fun S f ↦ by
        induction S using Finset.cons_induction with
        | empty => rfl
        | cons _ _ _ ih => rw [Finset.sum_cons, Finset.sum_cons]; exact congrArg (_ + ·) ih
      change X.val.val i j =
        (∑ p : EVSIdx c, (X.val.val p.1.1.1 p.1.1.2) • rootVec c R p.1).val.val i j
      rw [hcoe]
      have hsmul : ∀ (r : R) (Y : parabolicNilradical c R),
          (r • Y).val.val i j = r * Y.val.val i j := fun _ _ ↦ rfl
      simp only [hsmul, rootVec_apply_val, mul_ite, mul_one, mul_zero]
      by_cases h : ∃ p : EVSIdx c, i = p.1.1.1 ∧ j = p.1.1.2
      · rcases h with ⟨p, rfl, rfl⟩
        rw [Finset.sum_eq_single p
          (fun q _ hqp ↦ ite_eq_right_iff.mpr fun hij ↦ False.elim
            (hqp (Subtype.ext (Subtype.ext (Prod.ext hij.1.symm hij.2.symm)))))
          (fun hp ↦ absurd (Finset.mem_univ p) hp),
          ite_eq_left_iff.mpr fun hn ↦ False.elim (hn ⟨rfl, rfl⟩)]
      · rw [Finset.sum_eq_zero fun q _ ↦ ite_eq_right_iff.mpr fun hij ↦ False.elim (h ⟨q, hij⟩)]
        by_cases hlt : c.index i < c.index j
        · exact mem_eVS_iff.mp hX ⟨(i, j), hlt⟩ fun hor ↦ h ⟨⟨⟨(i, j), hlt⟩, hor⟩, rfl, rfl⟩
        · exact (mem_parabolicNilradical_iff.mp X.2) i j (not_lt.mp hlt)
    rw [hsum]
    refine Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rcases p.2 with h1 | hd
    · exact Or.inl ⟨p.1, h1, rfl⟩
    · exact Or.inr ⟨p.1, hd, rfl⟩
  · rw [Submodule.span_le]
    rintro X (⟨p, h1, rfl⟩ | ⟨p, hd, rfl⟩) q hq <;> rw [rootVec_apply_val]
    · exact ite_eq_right_iff.mpr fun hij ↦ absurd (Or.inl (hij.1 ▸ hij.2 ▸ h1)) hq
    · exact ite_eq_right_iff.mpr fun hij ↦ absurd (Or.inr (hij.1 ▸ hij.2 ▸ hd)) hq

end OneLinesAndSlice

/-! ### Section 5: Concrete Witnesses on $(1, 2, 1)$, $(2, 1)$, and $(1, 2, 1, 2)$ -/

section Witnesses

private lemma finCol_eq_of_eq_and_gt_none {n : ℕ} {c : Composition n} {t : Fin n}
    {j : Fin c.length} {r : ℕ} (h : compTableauInf c j r = some t)
    (hgt : ∀ k : Fin c.length, j < k → ∀ r', compTableauInf c k r' ≠ some t) :
    finColOf c t = j ∧ finRowOf c t = r := by
  have hle : j ≤ finColOf c t := le_finColOf_of_compTableauInf_eq_some h
  have hge : finColOf c t ≤ j := by
    by_contra hlt
    exact hgt (finColOf c t) (not_le.mp hlt) (finRowOf c t) (compTableauInf_finColOf_finRowOf c t)
  have hj : finColOf c t = j := le_antisymm hge hle
  exact ⟨hj, ((compTableauInf_eq_some_finColOf_iff).mp (hj ▸ h)).symm⟩

private lemma oneLine_of_finCoords {n : ℕ} {c : Composition n} {a b : Fin n}
    {j : Fin c.length} {r : ℕ} (hfc : finColOf c a = j ∧ finRowOf c a = r)
    (hj : j.val + 1 < c.length)
    (hb : (if c.blocksFun ⟨j.val + 1, hj⟩ = r then boxAt c ⟨j.val + 1, hj⟩ (r - 1)
      else boxAt c ⟨j.val + 1, hj⟩ r) = some b) :
    oneLine c a b := by
  rw [oneLine_iff, oneTarget?_def]
  have hfc' : (finColOf c a).val + 1 < c.length := hfc.1 ▸ hj
  simp only [hfc', ↓reduceDIte]
  have hcol : (⟨(finColOf c a).val + 1, hfc'⟩ : Fin c.length) = ⟨j.val + 1, hj⟩ :=
    Fin.ext (by change (finColOf c a).val + 1 = j.val + 1; rw [hfc.1])
  rw [hcol, hfc.2]; exact hb

private lemma starSource_eq_of_eq {n : ℕ} {c : Composition n} {s : StarIdx c}
    {j : Fin c.length} (hj : s.1 = j) {k : ℕ} (hk : k < c.length) (hs : j.val - 1 = k)
    {r : ℕ} (hr : c.blocksFun j - 1 = r) {t : Fin n}
    (ht : compTableauInf c ⟨k, hk⟩ r = some t) : starSource c s = t := by
  have h := compTableauInf_prev_starSource c s
  have hcol : (⟨s.1.val - 1, by have := starIdxPos c s; omega⟩ : Fin c.length) = ⟨k, hk⟩ :=
    Fin.ext (by change s.1.val - 1 = k; rw [hj, hs])
  rw [hcol, hj, hr, ht] at h; exact (Option.some.inj h).symm

private lemma starTarget_eq_of_eq {n : ℕ} {c : Composition n} {s : StarIdx c}
    {j : Fin c.length} (hj : s.1 = j) {r : ℕ} (hr : c.blocksFun j - 1 = r) {t : Fin n}
    (ht : compTableauInf c j r = some t) : starTarget c s = t := by
  have h := compTableauInf_starTarget c s; rw [hj, hr, ht] at h; exact (Option.some.inj h).symm

/-- Positive and negative witnesses on $(1, 2, 1)$ for `starIdxEquivNeighbouring`, `starLine`,
`stepsOf`, `oneLine`, `IsVSQuadruplet`, `eElem`, and `vSubspace`. -/
theorem example121_lines_witnesses :
    (∃ s : StarIdx comp121,
      (starIdxEquivNeighbouring comp121 s).1 = (⟨0, by decide⟩, ⟨2, by decide⟩)) ∧
    starLine comp121 1 3 ∧ ¬ starLine comp121 0 1 ∧ ¬ starLine comp121 2 3 ∧
    (3 : Fin 4) ∈ stepsOf comp121 1 ∧
    oneLine comp121 0 1 ∧ oneLine comp121 2 3 ∧
    ¬ oneLine comp121 1 3 ∧ ¬ oneLine comp121 0 3 ∧
    (∀ i j k l : Fin 4, ¬ IsVSQuadruplet comp121 i j k l) ∧
    (eElem comp121 ℤ).val.val 0 1 = 1 ∧
    eCoord comp121 ℤ ∉ vSubspace comp121 ℤ := by
  have hex := example121_compTableauInf
  have hln2 : HasLeftNeighbour comp121 ⟨2, by decide⟩ := ⟨⟨0, by decide⟩, by decide, by decide⟩
  let s2 : StarIdx comp121 := ⟨⟨2, by decide⟩, hln2⟩
  have hs_uniq : ∀ s : StarIdx comp121, s = s2 := fun s ↦ Subtype.ext <| Fin.ext <| by
    have hpos := starIdxPos comp121 s; have hlt : s.1.val < 3 := s.1.isLt
    have hs1 : s.1.val ≠ 1 := fun hv ↦ hex.2.2.2.2.1 ((Fin.ext hv : s.1 = ⟨1, by decide⟩) ▸ s.2)
    change s.1.val = 2; omega
  have h00 : compTableauInf comp121 ⟨0, by decide⟩ 0 = some 0 := by
    rw [compTableauInf_zero_col]; decide
  have h10 : compTableauInf comp121 ⟨1, by decide⟩ 0 = some 1 := by
    rw [compTableauInf_subtableau comp121 ⟨1, by decide⟩ (by decide)]; decide
  have h11 : compTableauInf comp121 ⟨1, by decide⟩ 1 = some 2 := by
    rw [compTableauInf_subtableau comp121 ⟨1, by decide⟩ (by decide)]; decide
  have h1_none : ∀ r' ≥ 2, compTableauInf comp121 ⟨1, by decide⟩ r' = none := fun r' hr' ↦ by
    rcases Nat.eq_or_lt_of_le hr' with rfl | hgt
    · rw [compTableauInf_succ_col comp121 (k := 0) (by decide) 2]
      simp only [show comp121.blocksFun ⟨1, by decide⟩ = 2 by decide, lt_irrefl, hex.2.2.2.2.1,
        ↓reduceIte, compTableauInf_zero_col]; decide
    · exact compTableauInf_eq_none_of_prefixMaxHeight_lt comp121 ⟨1, by decide⟩
        (by rw [show prefixMaxHeight comp121 1 = 2 by decide]; exact hgt)
  have h2_none : ∀ r' ≥ 2, compTableauInf comp121 ⟨2, by decide⟩ r' = none := fun r' hr' ↦ by
    rcases Nat.eq_or_lt_of_le hr' with rfl | hgt
    · exact hex.2.2.2.2.2.2.2
    · exact compTableauInf_eq_none_of_prefixMaxHeight_lt comp121 ⟨2, by decide⟩
        (by rw [show prefixMaxHeight comp121 2 = 2 by decide]; exact hgt)
  have hs_src : starSource comp121 s2 = 1 :=
    starSource_eq_of_eq (j := ⟨2, by decide⟩) rfl (by decide) (by decide) (by decide) h10
  have hs_tgt : starTarget comp121 s2 = 3 :=
    starTarget_eq_of_eq (j := ⟨2, by decide⟩) rfl (by decide) hex.2.2.2.2.2.1
  have hstar13 : starLine comp121 1 3 := ⟨s2, hs_src, hs_tgt⟩
  have hnot2 : ∀ {t : Fin 4}, t ≠ 3 → t ≠ 1 →
      ∀ r', compTableauInf comp121 ⟨2, by decide⟩ r' ≠ some t := fun ht3 ht1 r' hr' ↦ by
    rcases (by omega : r' = 0 ∨ r' = 1 ∨ 2 ≤ r') with rfl | rfl | hr2
    · exact ht3 (Option.some.inj (hr'.symm.trans hex.2.2.2.2.2.1))
    · exact ht1 (Option.some.inj (hr'.symm.trans hex.2.2.2.2.2.2.1))
    · exact absurd hr' (by rw [h2_none r' hr2]; simp)
  have hfc0 : finColOf comp121 0 = ⟨0, by decide⟩ ∧ finRowOf comp121 0 = 0 :=
    finCol_eq_of_eq_and_gt_none h00 fun k hk r' hr' ↦ by
      have hkv : 0 < k.val := hk; have hklt : k.val < 3 := k.isLt
      rcases (by omega : k.val = 1 ∨ k.val = 2) with h | h
      · have hk1 : k = ⟨1, by decide⟩ := Fin.ext h; subst hk1
        rcases (by omega : r' = 0 ∨ r' = 1 ∨ 2 ≤ r') with rfl | rfl | hr2
        · exact absurd hr' (by rw [h10]; decide)
        · exact absurd hr' (by rw [h11]; decide)
        · exact absurd hr' (by rw [h1_none r' hr2]; simp)
      · have hk2 : k = ⟨2, by decide⟩ := Fin.ext h; subst hk2
        exact hnot2 (by decide) (by decide) r' hr'
  have hfc2 : finColOf comp121 2 = ⟨1, by decide⟩ ∧ finRowOf comp121 2 = 1 :=
    finCol_eq_of_eq_and_gt_none h11 fun k hk r' hr' ↦ by
      have hk2 : k = ⟨2, by decide⟩ := Fin.ext (by
        have h1 : 1 < k.val := hk; have h2 : k.val < 3 := k.isLt; change k.val = 2; omega)
      subst hk2; exact hnot2 (by decide) (by decide) r' hr'
  have hfc1 : finColOf comp121 1 = ⟨2, by decide⟩ := Fin.ext (by
    have h1 : 2 ≤ (finColOf comp121 1).val :=
      le_finColOf_of_compTableauInf_eq_some hex.2.2.2.2.2.2.1
    have h2 : (finColOf comp121 1).val < 3 := (finColOf comp121 1).isLt
    change (finColOf comp121 1).val = 2; omega)
  have hone01 : oneLine comp121 0 1 := oneLine_of_finCoords hfc0 (by decide) (by decide)
  have hone23 : oneLine comp121 2 3 := oneLine_of_finCoords hfc2 (by decide) (by decide)
  have hno_vs : ∀ i j k l : Fin 4, ¬ IsVSQuadruplet comp121 i j k l := by
    rintro i j k l ⟨_, hjk, hkl⟩
    rcases (starLine_iff comp121 j k).mp hjk with ⟨s, rfl, rfl⟩
    rw [hs_uniq s, hs_tgt] at hkl
    have hfc3 : finColOf comp121 3 = ⟨2, by decide⟩ := Fin.ext (by
      have h1 : 2 ≤ (finColOf comp121 3).val :=
        le_finColOf_of_compTableauInf_eq_some hex.2.2.2.2.2.1
      have h2 : (finColOf comp121 3).val < 3 := (finColOf comp121 3).isLt
      change (finColOf comp121 3).val = 2; omega)
    exact not_oneLine_of_length_le_finColOf_add_one comp121 (by rw [hfc3]; decide) l hkl
  refine ⟨⟨s2, ?_⟩, hstar13, ?_, ?_, (starLine_iff_mem_stepsOf comp121 1 3).mp hstar13,
    hone01, hone23, not_oneLine_of_length_le_finColOf_add_one comp121 (by rw [hfc1]; decide) 3,
    fun h ↦ absurd (oneLine_inj_right comp121 hone01 h) (by decide), hno_vs,
    by rw [eElem_apply_val, ite_eq_left_iff.mpr fun hn ↦ absurd hone01 hn], fun hmem ↦ ?_⟩
  · have h02 : IsNeighbouringBlock comp121 ⟨0, by decide⟩ ⟨2, by decide⟩ :=
      (isNeighbouringBlock_def comp121 _ _).mpr ⟨by decide, by decide, fun r hr1 hr2 hreq ↦ by
        have h1 : 0 < r.val := hr1; have h2 : r.val < 2 := hr2
        have hr : r = ⟨1, by decide⟩ := Fin.ext (by change r.val = 1; omega)
        subst hr; revert hreq; decide⟩
    exact Prod.ext (IsNeighbouringBlock.eq_left_of_eq_right
      (starIdxEquivNeighbouring comp121 s2).2 h02) rfl
  · rintro ⟨s, _, htgt⟩; rw [hs_uniq s, hs_tgt] at htgt; exact absurd htgt (by decide)
  · rintro ⟨s, hsrc, _⟩; rw [hs_uniq s, hs_src] at hsrc; exact absurd hsrc (by decide)
  · have hz := (mem_vSubspace_iff comp121 ℤ (eCoord comp121 ℤ)).mp hmem
      ⟨((0 : Fin 4), (1 : Fin 4)), oneLine_index_lt hone01⟩ fun s hs ↦ by
        rw [hs_uniq s] at hs
        have h1 := congrArg (fun p : NilradicalIdx comp121 ↦ p.1.1) hs
        dsimp [starNilIdx] at h1; rw [hs_src] at h1; exact absurd h1 (by decide)
    rw [eCoord_apply, ite_eq_left_iff.mpr fun hn ↦ absurd hone01 hn] at hz
    exact one_ne_zero hz

/-- Positive and negative witnesses on $(2, 1)$: no $\ast$-lines exist, `oneLine comp21 0 2`
holds, and no VS quadruplets exist. -/
theorem example21_lines_witnesses :
    IsEmpty (StarIdx comp21) ∧ (∀ a b : Fin 3, ¬ starLine comp21 a b) ∧
    oneLine comp21 0 2 ∧ ¬ oneLine comp21 1 2 ∧
    (∀ i j k l : Fin 3, ¬ IsVSQuadruplet comp21 i j k l) := by
  have hempty : IsEmpty (StarIdx comp21) := ⟨fun s ↦ by
    have hpos := starIdxPos comp21 s; have hlt : s.1.val < 2 := s.1.isLt
    exact example21_compTableauInf.1 ((Fin.ext (by change s.1.val = 1; omega) :
      s.1 = ⟨1, by decide⟩) ▸ s.2)⟩
  have hno_star : ∀ a b : Fin 3, ¬ starLine comp21 a b := fun a b ⟨s, _⟩ ↦ hempty.false s
  have h00 : compTableauInf comp21 ⟨0, by decide⟩ 0 = some 0 := by
    rw [compTableauInf_zero_col]; decide
  have hfc0 : finColOf comp21 0 = ⟨0, by decide⟩ ∧ finRowOf comp21 0 = 0 :=
    finCol_eq_of_eq_and_gt_none h00 fun k hk r' hr' ↦ by
      have hk1 : k = ⟨1, by decide⟩ := Fin.ext (by
        have h1 : 0 < k.val := hk; have h2 : k.val < 2 := k.isLt; change k.val = 1; omega)
      subst hk1
      rcases (by omega : r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ 2 < r') with rfl | rfl | rfl | hgt
      · exact absurd hr' (by rw [example21_compTableauInf.2.1]; decide)
      · exact absurd hr' (by rw [example21_compTableauInf.2.2.1]; decide)
      · exact absurd hr' (by rw [example21_compTableauInf.2.2.2]; simp)
      · exact absurd hr' (by
          rw [compTableauInf_eq_none_of_prefixMaxHeight_lt comp21 ⟨1, by decide⟩
            (by rw [show prefixMaxHeight comp21 1 = 2 by decide]; exact hgt)]; simp)
  have hfc1 : finColOf comp21 1 = ⟨1, by decide⟩ := Fin.ext (by
    have h1 : 1 ≤ (finColOf comp21 1).val :=
      le_finColOf_of_compTableauInf_eq_some example21_compTableauInf.2.2.1
    have h2 : (finColOf comp21 1).val < 2 := (finColOf comp21 1).isLt
    change (finColOf comp21 1).val = 1; omega)
  exact ⟨hempty, hno_star, oneLine_of_finCoords hfc0 (by decide) (by decide),
    not_oneLine_of_length_le_finColOf_add_one comp21 (by rw [hfc1]; decide) 2,
    fun i j k l ⟨_, hjk, _⟩ ↦ hno_star j k hjk⟩

/-- The composition $(1, 2, 1, 2)$ of $6$. -/
def comp1212 : Composition 6 := ⟨[1, 2, 1, 2], by decide, by decide⟩

/-- Positive witness for `IsVSQuadruplet`, `dottedLine`, and strictness of $E_{VS}$ over $e$ on
$(1, 2, 1, 2)$: $(0, 1, 3, 4)$ is a VS quadruplet. -/
theorem example1212_vsQuadruplet {R : Type*} [CommRing R] [Nontrivial R] :
    IsVSQuadruplet comp1212 0 1 3 4 ∧ dottedLine comp1212 1 4 ∧
    eVSElem comp1212 R ≠ eElem comp1212 R := by
  have hln2 : HasLeftNeighbour comp1212 ⟨2, by decide⟩ := ⟨⟨0, by decide⟩, by decide, by decide⟩
  have hln3 : HasLeftNeighbour comp1212 ⟨3, by decide⟩ := ⟨⟨1, by decide⟩, by decide, by decide⟩
  have h00 : compTableauInf comp1212 ⟨0, by decide⟩ 0 = some 0 := by
    rw [compTableauInf_zero_col]; decide
  have h10 : compTableauInf comp1212 ⟨1, by decide⟩ 0 = some 1 := by
    rw [compTableauInf_subtableau comp1212 ⟨1, by decide⟩ (by decide)]; decide
  have h11 : compTableauInf comp1212 ⟨1, by decide⟩ 1 = some 2 := by
    rw [compTableauInf_subtableau comp1212 ⟨1, by decide⟩ (by decide)]; decide
  have h20 : compTableauInf comp1212 ⟨2, by decide⟩ 0 = some 3 := by
    rw [compTableauInf_subtableau comp1212 ⟨2, by decide⟩ (by decide)]; decide
  have h21 : compTableauInf comp1212 ⟨2, by decide⟩ 1 = some 1 := by
    rw [compTableauInf_succ_col comp1212 (k := 1) (by decide) 1]
    simp only [show comp1212.blocksFun ⟨2, by decide⟩ = 1 by decide, lt_irrefl, hln2, ↓reduceIte,
      h10]
  have h30 : compTableauInf comp1212 ⟨3, by decide⟩ 0 = some 4 := by
    rw [compTableauInf_subtableau comp1212 ⟨3, by decide⟩ (by decide)]; decide
  have h31 : compTableauInf comp1212 ⟨3, by decide⟩ 1 = some 5 := by
    rw [compTableauInf_subtableau comp1212 ⟨3, by decide⟩ (by decide)]; decide
  have h32 : compTableauInf comp1212 ⟨3, by decide⟩ 2 = some 1 := by
    rw [compTableauInf_succ_col comp1212 (k := 2) (by decide) 2]
    simp only [show comp1212.blocksFun ⟨3, by decide⟩ = 2 by decide, lt_irrefl, hln3, ↓reduceIte,
      h21]
  have hfc3 := finCol_eq_of_eq_and_gt_none h20 fun k hk r' hr' ↦ by
    have hk3 : k = ⟨3, by decide⟩ := Fin.ext (by
      have h1 : 2 < k.val := hk; have h2 : k.val < 4 := k.isLt; change k.val = 3; omega)
    subst hk3
    rcases (by omega : r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ 2 < r') with rfl | rfl | rfl | hr3
    · exact absurd hr' (by rw [h30]; decide)
    · exact absurd hr' (by rw [h31]; decide)
    · exact absurd hr' (by rw [h32]; decide)
    · exact absurd hr' (by
        rw [compTableauInf_eq_none_of_prefixMaxHeight_lt comp1212 ⟨3, by decide⟩
          (by rw [show prefixMaxHeight comp1212 3 = 2 by decide]; exact hr3)]; simp)
  have hone34 : oneLine comp1212 3 4 := oneLine_of_finCoords hfc3 (by decide) (by decide)
  let s2 : StarIdx comp1212 := ⟨⟨2, by decide⟩, hln2⟩
  have hstar13 : starLine comp1212 1 3 := ⟨s2,
    starSource_eq_of_eq (j := ⟨2, by decide⟩) rfl (by decide) (by decide) (by decide) h10,
    starTarget_eq_of_eq (j := ⟨2, by decide⟩) rfl (by decide) h20⟩
  have hcol1 : colOf comp1212 1 = ⟨1, by decide⟩ ∧ rowOf comp1212 1 = 0 :=
    (boxAt_eq_some_iff comp1212 ⟨1, by decide⟩ 0 1).mp (by decide)
  have hone01 : oneLine comp1212 0 1 := by
    rw [oneLine_to_iff_cases]
    have hcol1_val : (colOf comp1212 1).val = 1 := congrArg Fin.val hcol1.1
    have hprev : (⟨(colOf comp1212 1).val - 1, by omega⟩ : Fin comp1212.length) =
        ⟨0, by decide⟩ := Fin.ext (by change (colOf comp1212 1).val - 1 = 0; omega)
    refine ⟨by omega, Or.inl ⟨?_, ?_⟩⟩
    · rw [hprev, hcol1.2, h00]
    · rw [hcol1.1, hcol1.2, Nat.zero_add, h11]; decide
  have hvs : IsVSQuadruplet comp1212 0 1 3 4 := ⟨hone01, hstar13, hone34⟩
  have hd14 : dottedLine comp1212 1 4 := ⟨0, 3, hvs⟩
  have hne : eVSElem comp1212 R ≠ eElem comp1212 R := fun heq ↦ by
    have hval := congrArg (fun X : parabolicNilradical comp1212 R ↦ X.val.val 1 4) heq
    have hnot1 : ¬ oneLine comp1212 1 4 := fun h1 ↦ not_oneLine_and_dottedLine comp1212 h1 hd14
    rw [eVSElem_apply_val, eElem_apply_val] at hval
    simp only [hd14, or_true, ↓reduceIte, hnot1] at hval
    exact one_ne_zero hval
  exact ⟨hvs, hd14, hne⟩

end Witnesses

end Papers.arxiv_2211_06851
