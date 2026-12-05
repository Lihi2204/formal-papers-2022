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

public import Papers.arxiv_2211_06851.CompositeLines
public import Papers.arxiv_2211_06851.StaircaseClassification

/-!
# Worked Examples and Source Discrepancy Witnesses

Formalizes all compiled worked examples and source discrepancy witnesses for the composition
tableau,
right-extremal boxes and column staircases, composition maps, composite lines, VS quadruplets,
and the canonical component shaded region, all proved under standard Lean axioms.

## Main declarations and source correspondence (`main.tex`)

- §3.2 (L309): `comp2211`, `example2211_oneLine_iff`, `example2211_starLine_iff`,
  `example2211_not_starLine_2_3`, `example2211_extremal`.
- §3.6 (L451–453): `comp1213`, `comp112`, `example1213_remark_3_6`, `example112_remark_3_6`.
- §3.7 (L458–468): `example211_sec3_7`, `example31212_sec3_7`, `example3121212_sec3_7`.
- §4.9 (L691–695): `comp21122`, `comp21121`, `example21122_tableau_and_lines`,
  `example21121_tableau_and_staircases`, `example21121_col2_no_leftNeighbour`.
- §5.3.2 (L797–799): `comp213`, `comp212`, `comp2112`, `comp21123`,
  `example21_compMap_and_extensions`, `example2112_palindromic_staircase`,
  `example2112_compMap_row3_ne_zero`.
- §5.6.3 & §5.8 (L948, L1007): `comp1211123`, `example1211123_starLine_iff`,
  `example1211123_oneLine_iff`, `example1211123_unique_compositeLineFamily`.
- §8 (L1175–1371, Figures 1–3): `compSec8`, `sec8Tableau`, `exampleSec8_fig2_tableau`,
  `exampleSec8_fig2_none_ge_five`, `exampleSec8_fig1_oneLine_iff`, `exampleSec8_fig1_starLine_iff`,
  `exampleSec8_fig1_vsQuadruplet_iff`, `exampleSec8_fig1_dottedLine_iff`, `sec8Shaded`,
  `exampleSec8_fig3_shaded_nilradical`, `exampleSec8_fig3_no_oneLine_shaded`,
  `exampleSec8_fig3_starLine_shaded`, `exampleSec8_fig3_no_dottedLine_shaded`.

## Source notes

- §3.2 (L309): the paper lists $\ell_{2,3}$ instead of $\ell_{2,4}$ as a $\ast$-line for
  $(2,2,1,1)$; witnessed by `example2211_not_starLine_2_3`.
- §4.9 (L691, L695): for $(2,1,1,2,2)$ the paper writes "$C_4, C_5$" for the second staircase
  (actually $\{C_5\}$ of height $2$, with left box $b(6) \in C_4$); for $(2,1,1,2,1)$ the paper
  writes "$C_2, C_4$" instead of "$C_3, C_4$", witnessed by `example21121_col2_no_leftNeighbour`.
- §5.3.2 (L799): for $(m, m-1, \ldots, 1, 1, 2, \ldots, m)$ the paper writes "$r_{m+1} = 1$"
  instead of $r_{m+1} = m(m+1)/2$; for $m = 2$ we have $r_3 = b(3) \neq b(1)$, witnessed by
  `example2112_compMap_row3_ne_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2211_06851

open LieAlgebra.SpecialLinear (IsNeighbouringBlock isNeighbouringBlock_def)

/-! ### Computational Bridges via `compTableauRec` and Explicit Lookup Tables -/

section RecBridge

private def tabEval {n : ℕ} (c : Composition n) : (k : ℕ) → k < c.length → ℕ → Option (Fin n)
  | 0, hk, r => boxAt c ⟨0, hk⟩ r
  | k + 1, hk, r =>
    let j' : Fin c.length := ⟨k + 1, hk⟩
    let h := c.blocksFun j'
    if r < h then boxAt c j' r
    else if r = h then
      if HasLeftNeighbour c j' then tabEval c k (Nat.lt_of_succ_lt hk) (h - 1)
      else tabEval c k (Nat.lt_of_succ_lt hk) h
    else tabEval c k (Nat.lt_of_succ_lt hk) r

private def tabEvalFin {n : ℕ} (c : Composition n) (j : Fin c.length) (r : ℕ) : Option (Fin n) :=
  tabEval c j.val j.isLt r

private lemma compTableauInf_eq_tabEvalFin {n : ℕ} (c : Composition n) (j : Fin c.length) (r : ℕ) :
    compTableauInf c j r = tabEvalFin c j r := by
  rcases j with ⟨k, hk⟩
  induction k generalizing r with
  | zero => exact compTableauInf_zero_col c hk r
  | succ k ih =>
    rw [compTableauInf_succ_col c hk r]
    simp only [tabEvalFin, tabEval, ih]

private lemma colOf_rowOf_of_boxAt_table {n : ℕ} (c : Composition n)
    (colFn : Fin n → Fin c.length) (rowFn : Fin n → ℕ)
    (h : ∀ x : Fin n, boxAt c (colFn x) (rowFn x) = some x) (x : Fin n) :
    colOf c x = colFn x ∧ rowOf c x = rowFn x :=
  (boxAt_eq_some_iff c (colFn x) (rowFn x) x).mp (h x)

private lemma prefixMaxHeight_lt_of_forall_blocksFun_lt {n : ℕ} (c : Composition n) (B : ℕ)
    (hBpos : 0 < B) (hB : ∀ i : Fin c.length, c.blocksFun i < B) (j : ℕ) :
    prefixMaxHeight c j < B := by
  rw [prefixMaxHeight_def]
  exact (Finset.sup_lt_iff hBpos).mpr fun i _ ↦ hB i

private lemma compTableauInf_eq_none_of_ge_bound {n : ℕ} (c : Composition n) (B : ℕ)
    (hBpos : 0 < B) (hB : ∀ i : Fin c.length, c.blocksFun i < B) (j : Fin c.length) {r : ℕ}
    (hr : B ≤ r) : compTableauInf c j r = none :=
  compTableauInf_eq_none_of_prefixMaxHeight_lt c j
    (lt_of_lt_of_le (prefixMaxHeight_lt_of_forall_blocksFun_lt c B hBpos hB j.val) hr)

private lemma starLine_iff_table {n : ℕ} (c : Composition n)
    (T : Fin c.length → ℕ → Option (Fin n))
    (hT : ∀ j r, compTableauInf c j r = T j r) (a b : Fin n) :
    starLine c a b ↔
      ∃ j : Fin c.length, ∃ hj : 0 < j.val, HasLeftNeighbour c j ∧
        T ⟨j.val - 1, by omega⟩ (c.blocksFun j - 1) = some a ∧
        boxAt c j (c.blocksFun j - 1) = some b := by
  refine ⟨fun h ↦ ?_, fun ⟨j, hj, hln, ha, hb⟩ ↦ ?_⟩
  · rcases (starLine_iff c a b).mp h with ⟨s, rfl, rfl⟩
    refine ⟨s.1, starIdxPos c s, s.2, ?_, boxAt_starTarget c s⟩
    rw [← hT]; exact compTableauInf_prev_starSource c s
  · let s : StarIdx c := ⟨j, hln⟩
    refine (starLine_iff c a b).mpr ⟨s, ?_, ?_⟩
    · have hsrc := compTableauInf_prev_starSource c s
      rw [hT] at hsrc; exact Option.some.inj (hsrc.symm.trans ha)
    · have htgt := boxAt_starTarget c s
      exact Option.some.inj (htgt.symm.trans hb)

private lemma finColOf_finRowOf_of_table {n : ℕ} (c : Composition n)
    (T : Fin c.length → ℕ → Option (Fin n))
    (hT : ∀ j r, compTableauInf c j r = T j r)
    (a : Fin n) (j : Fin c.length) (r : ℕ)
    (hmem : T j r = some a)
    (hstop : ∀ hj : j.val + 1 < c.length,
      T ⟨j.val + 1, hj⟩ r ≠ some a ∧ T ⟨j.val + 1, hj⟩ (r + 1) ≠ some a) :
    finColOf c a = j ∧ finRowOf c a = r := by
  have hinf : compTableauInf c j r = some a := (hT j r).trans hmem
  have hle : j ≤ finColOf c a := le_finColOf_of_compTableauInf_eq_some hinf
  have hcol : finColOf c a = j := by
    by_contra hne
    have hlt : j < finColOf c a := lt_of_le_of_ne hle (Ne.symm hne)
    have hj : j.val + 1 < c.length := lt_of_le_of_lt hlt (finColOf c a).isLt
    have hge : colOf c a ≤ ⟨j.val + 1, hj⟩ :=
      le_trans (compTableauInf_mem_implies_colOf_le c hinf).1 (Fin.le_def.mpr (Nat.le_succ _))
    have hle' : ⟨j.val + 1, hj⟩ ≤ finColOf c a := Fin.le_def.mpr hlt
    obtain ⟨r', _, _, hr'⟩ := compTableauInf_lt_finColOf c hge hle'
    rcases compTableauInf_step_row c hj hinf hr' with ⟨heq, _⟩ | ⟨heq, _, _⟩
    · exact (hstop hj).1 (by rw [← hT, ← heq]; exact hr')
    · exact (hstop hj).2 (by rw [← hT, ← heq]; exact hr')
  have hrow : finRowOf c a = r :=
    ((compTableauInf_eq_some_finColOf_iff (c := c) (r := r) (t := a)).mp (hcol.symm ▸ hinf)).symm
  exact ⟨hcol, hrow⟩

private lemma oneLine_iff_table_fn {n : ℕ} (c : Composition n)
    (T : Fin c.length → ℕ → Option (Fin n))
    (hT : ∀ j r, compTableauInf c j r = T j r)
    (fc : Fin n → Fin c.length) (fr : Fin n → ℕ)
    (hmem : ∀ a : Fin n, T (fc a) (fr a) = some a)
    (hstop : ∀ a : Fin n, ∀ hj : (fc a).val + 1 < c.length,
      T ⟨(fc a).val + 1, hj⟩ (fr a) ≠ some a ∧
      T ⟨(fc a).val + 1, hj⟩ (fr a + 1) ≠ some a)
    (a b : Fin n) :
    oneLine c a b ↔
      (if hj : (fc a).val + 1 < c.length then
        let j' : Fin c.length := ⟨(fc a).val + 1, hj⟩
        if c.blocksFun j' = fr a then boxAt c j' (fr a - 1) else boxAt c j' (fr a)
      else none) = some b := by
  obtain ⟨hcol, hrow⟩ := finColOf_finRowOf_of_table c T hT a (fc a) (fr a) (hmem a) (hstop a)
  rw [oneLine_iff, oneTarget?_def, hcol, hrow]

private lemma isRightExtremalBox_iff_table {n : ℕ} (c : Composition n) (B : ℕ)
    (hBpos : 0 < B) (hB : ∀ i : Fin c.length, c.blocksFun i < B)
    (hpos : 0 < c.length) (T : Fin c.length → ℕ → Option (Fin n))
    (hT : ∀ j r, compTableauInf c j r = T j r) (a : Fin n) :
    IsRightExtremalBox c a ↔
      ∃ r : Fin B, T ⟨c.length - 1, Nat.sub_lt hpos zero_lt_one⟩ r.val = some a := by
  rw [isRightExtremalBox_iff_finColOf]
  refine ⟨fun h ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · have hlt : finRowOf c a < B := by
      by_contra hge
      have hnone := compTableauInf_eq_none_of_ge_bound c B hBpos hB (finColOf c a) (not_lt.mp hge)
      rw [compTableauInf_finColOf_finRowOf] at hnone
      exact absurd hnone (by simp)
    refine ⟨⟨finRowOf c a, hlt⟩, ?_⟩
    have hfc : finColOf c a = ⟨c.length - 1, Nat.sub_lt hpos zero_lt_one⟩ :=
      Fin.ext (by change (finColOf c a).val = c.length - 1; omega)
    rw [← hT, ← hfc]; exact compTableauInf_finColOf_finRowOf c a
  · have hle := le_finColOf_of_compTableauInf_eq_some ((hT _ _).trans hr)
    have hlt := (finColOf c a).isLt
    have hval : c.length - 1 ≤ (finColOf c a).val := hle
    omega

private lemma compMap_eq_some_of_tabEval {n : ℕ} (c : Composition n) {m : ℕ} (hm : 0 < m)
    (hm_le : m ≤ c.length) (r : ℕ) (x : Fin (c.sizeUpTo m))
    (h : tabEvalFin c ⟨m - 1, by omega⟩ r = some (prefixBox c m hm_le x)) :
    compMap c hm hm_le r = some x := by
  have h1 := compMap_prefixBox c hm hm_le r
  rw [compTableauInf_eq_tabEvalFin, h] at h1
  cases hcm : compMap c hm hm_le r with
  | none => rw [hcm] at h1; exact absurd h1 (by simp)
  | some y =>
    rw [hcm, Option.map_some, Option.some.injEq] at h1
    exact congrArg some (prefixBox_injective c m hm_le h1)

private lemma compMap_eq_none_of_tabEval {n : ℕ} (c : Composition n) {m : ℕ} (hm : 0 < m)
    (hm_le : m ≤ c.length) (r : ℕ)
    (h : tabEvalFin c ⟨m - 1, by omega⟩ r = none) :
    compMap c hm hm_le r = none := by
  have h1 := compMap_prefixBox c hm hm_le r
  rw [compTableauInf_eq_tabEvalFin, h] at h1
  exact Option.map_eq_none_iff.mp h1

private lemma mk_rightExtremalStaircase_last {n : ℕ} (c : Composition n) (u : ℕ)
    (hu : 1 ≤ u) (k : Fin c.length) (hk_last : k.val + 1 = c.length)
    (hblk : c.blocksFun k = u) (hln : HasLeftNeighbour c k)
    (hmaxL : 2 ≤ u → ¬ ∃ i' : Fin c.length, i' < k ∧ c.blocksFun i' = u - 1 ∧
      HasLeftNeighbour c i' ∧ ∀ m : Fin c.length, i' < m → m < k → c.blocksFun m < u - 1) :
    IsRightExtremalStaircase c u u (fun _ ↦ k) :=
  ⟨⟨hu, le_rfl, fun a b hab ↦ absurd hab (by have := a.isLt; have := b.isLt; omega),
    fun t ↦ ⟨by have := t.isLt; rw [show t.val = 0 by omega]; exact hblk, hln⟩,
    fun t ↦ absurd t.isLt (by omega), hmaxL,
    fun ⟨i', hi', _⟩ ↦ by have : k.val < i'.val := hi'; have := i'.isLt; omega⟩,
   fun j hj ↦ by have : k.val < j.val := hj; have := j.isLt; omega⟩

private lemma mk_columnStaircase_12_adj_local {n : ℕ} (c : Composition n) (k₁ k₂ : Fin c.length)
    (hk : k₂.val = k₁.val + 1) (hb₁ : c.blocksFun k₁ = 1) (hl₁ : HasLeftNeighbour c k₁)
    (hb₂ : c.blocksFun k₂ = 2) (hl₂ : HasLeftNeighbour c k₂)
    (hno3 : ∀ i' : Fin c.length, k₂ < i' → c.blocksFun i' ≠ 3) :
    IsColumnStaircase c 1 2 (fun t : Fin 2 ↦ if t.val = 0 then k₁ else k₂) :=
  ⟨le_rfl, by omega,
    fun a b hab ↦ by
      have : a.val < b.val := hab; have ha := a.isLt; have hb := b.isLt
      simp only [show a.val = 0 by omega, show b.val = 1 by omega, ↓reduceIte, one_ne_zero]
      exact Fin.lt_def.mpr (by omega),
    fun t ↦ by
      have ht := t.isLt
      rcases (by omega : t.val = 0 ∨ t.val = 1) with h | h <;>
        simp only [h, ↓reduceIte, one_ne_zero]
      · exact ⟨hb₁, hl₁⟩
      · exact ⟨hb₂, hl₂⟩,
    fun t m hm₁ hm₂ ↦ by
      have ht : t.val = 0 := by have := t.isLt; omega
      simp only [ht, ↓reduceIte] at hm₁ hm₂
      have : k₁.val < m.val := hm₁; have : m.val < k₂.val := hm₂; omega,
    fun h2 ↦ by omega, fun ⟨i', hi', hbi', _⟩ ↦ hno3 i' hi' hbi'⟩

private lemma staircaseLeftBox_eq_of_boxAt_local {n : ℕ} {c : Composition n} {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hS : IsColumnStaircase c u d cols)
    (p : Fin c.length) (hp_lt : p < cols ⟨0, Nat.zero_lt_succ _⟩)
    (hp_adj : (cols ⟨0, Nat.zero_lt_succ _⟩).val = p.val + 1) (hp_ge : u ≤ c.blocksFun p)
    {b : Fin n} (hbx : boxAt c p (u - 1) = some b) : staircaseLeftBox c hS = b := by
  have hlt := staircaseLeftCol_lt c hS
  have hlc : staircaseLeftCol c hS = p := le_antisymm (Fin.le_def.mpr (by omega))
    (by_contra fun h ↦ absurd (blocksFun_lt_of_between_staircaseLeftCol c hS (not_le.mp h) hp_lt)
      (not_lt.mpr hp_ge))
  have hc := (boxAt_eq_some_iff c p (u - 1) b).mp hbx
  exact eq_of_colOf_eq_of_rowOf_eq c
    ((staircaseLeftBox_coords c hS).1.trans (hlc.trans hc.1.symm))
    ((staircaseLeftBox_coords c hS).2.trans hc.2.symm)

end RecBridge

/-! ### Section 1: Example §3.2 (`main.tex:309`) — Composition `(2, 2, 1, 1)` -/

section Example32

/-- The composition $(2, 2, 1, 1)$ of $6$. -/
def comp2211 : Composition 6 := ⟨[2, 2, 1, 1], by decide, by decide⟩

lemma comp2211_def : comp2211 = ⟨[2, 2, 1, 1], by decide, by decide⟩ := rfl

private def fc2211 (a : Fin 6) : Fin comp2211.length :=
  match a.val with
  | 0 => ⟨0, by decide⟩ | 1 => ⟨3, by decide⟩ | 2 => ⟨1, by decide⟩
  | 3 => ⟨2, by decide⟩ | 4 => ⟨3, by decide⟩ | _ => ⟨3, by decide⟩

private def fr2211 (a : Fin 6) : ℕ :=
  match a.val with
  | 0 => 0 | 1 => 2 | 2 => 0 | 3 => 1 | 4 => 1 | _ => 0

/-- Exact characterization of $1$-lines for the composition $(2, 2, 1, 1)$. -/
theorem example2211_oneLine_iff (a b : Fin 6) :
    oneLine comp2211 a b ↔ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 4) ∨ (a = 3 ∧ b = 5) := by
  rw [oneLine_iff_table_fn comp2211 (tabEvalFin comp2211)
    (compTableauInf_eq_tabEvalFin comp2211) fc2211 fr2211 (by decide) (by decide)]
  revert a b; decide

/-- Exact characterization of $\ast$-lines for the composition $(2, 2, 1, 1)$. -/
theorem example2211_starLine_iff (a b : Fin 6) :
    starLine comp2211 a b ↔ (a = 1 ∧ b = 3) ∨ (a = 4 ∧ b = 5) := by
  rw [starLine_iff_table comp2211 (tabEvalFin comp2211) (compTableauInf_eq_tabEvalFin comp2211)]
  revert a b; decide

/-- Erratum witness on $(2, 2, 1, 1)$: there is neither a $\ast$-line nor a $1$-line between
boxes $b(2)$ and $b(3)$ ($0$-indexed `1` and `2`), whereas there is a $\ast$-line from $b(2)$
to $b(4)$ (`1` to `3`). -/
theorem example2211_not_starLine_2_3 :
    ¬ starLine comp2211 1 2 ∧ ¬ oneLine comp2211 1 2 ∧ starLine comp2211 1 3 := by
  rw [example2211_starLine_iff, example2211_oneLine_iff, example2211_starLine_iff]; decide

/-- Extremality witness on $(2, 2, 1, 1)$: $b(2)$ is right-extremal with right-adjacent box
$b(4)$, while $b(4)$ is not right-extremal. -/
theorem example2211_extremal :
    IsRightExtremalBox comp2211 1 ∧ AreAdjacent comp2211 1 3 ∧ ¬ IsRightExtremalBox comp2211 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isRightExtremalBox_iff]; rintro ⟨b, hb⟩
    rw [example2211_oneLine_iff] at hb; revert b hb; decide
  · have h1 := (boxAt_eq_some_iff comp2211 ⟨0, by decide⟩ 1 1).mp (by decide)
    have h3 := (boxAt_eq_some_iff comp2211 ⟨1, by decide⟩ 1 3).mp (by decide)
    refine ⟨by rw [h1.2, h3.2], Or.inl ⟨by rw [h1.1, h3.1]; decide, fun j hj1 hj2 ↦ ?_⟩⟩
    rw [h1.1] at hj1; rw [h3.1] at hj2
    have hlt1 : 0 < j.val := hj1; have hlt2 : j.val < 1 := hj2; omega
  · rw [isRightExtremalBox_iff, not_not]
    exact ⟨5, (example2211_oneLine_iff 3 5).mpr (by decide)⟩

end Example32

/-! ### Section 2: Remark §3.6 (`main.tex:451-453`) — Compositions `(1, 2, 1, 3)` and `(1, 1, 2)` -/

section Remark36

/-- The composition $(1, 2, 1, 3)$ of $7$. -/
def comp1213 : Composition 7 := ⟨[1, 2, 1, 3], by decide, by decide⟩

lemma comp1213_def : comp1213 = ⟨[1, 2, 1, 3], by decide, by decide⟩ := rfl

/-- The composition $(1, 1, 2)$ of $4$. -/
def comp112 : Composition 4 := ⟨[1, 1, 2], by decide, by decide⟩

lemma comp112_def : comp112 = ⟨[1, 1, 2], by decide, by decide⟩ := rfl

/-- On $(1, 2, 1, 3)$, box $b(2)$ (`1`) lies in the upper part of the right-extremal column $C_2$
of the prefix $(1, 2, 1)$, yet is right-extremal in $(1, 2, 1)$ and joined by a $1$-line to $b(6)$
in $(1, 2, 1, 3)$. -/
theorem example1213_remark_3_6 :
    let d := dropLastComp comp1213 (by decide : 0 < comp1213.length)
    let b2 : Fin (comp1213.sizeUpTo (comp1213.length - 1)) := ⟨1, by decide⟩
    IsRightExtremalCol d ⟨1, by decide⟩ ∧
    colOf d b2 = ⟨1, by decide⟩ ∧ rowOf d b2 = 0 ∧
    ¬ IsInLowerPart d ⟨1, by decide⟩ b2 ∧
    IsRightExtremalBox d b2 ∧
    oneLine comp1213 1 5 := by
  intro d b2
  have hrm : rightMaxHeightAfter d ⟨1, by decide⟩ = 1 := by
    rw [rightMaxHeightAfter_def]; decide
  have hc1 := (boxAt_eq_some_iff d ⟨1, by decide⟩ 0 b2).mp (by decide)
  have hre : IsRightExtremalBox d b2 := by
    rw [isRightExtremalBox_iff_table d 3 (by decide) (by decide) (by decide)
      (tabEvalFin d) (compTableauInf_eq_tabEvalFin d)]
    exact ⟨⟨1, by decide⟩, by decide⟩
  have hone : oneLine comp1213 1 5 := by
    obtain ⟨hfc, hfr⟩ := finColOf_finRowOf_of_table comp1213 (tabEvalFin comp1213)
      (compTableauInf_eq_tabEvalFin comp1213) 1 ⟨2, by decide⟩ 1 (by decide) (by decide)
    rw [oneLine_iff, oneTarget?_def, hfc, hfr]; decide
  refine ⟨by decide, hc1.1, hc1.2, ?_, hre, hone⟩
  rw [isInLowerPart_iff, hrm, hc1.2]; omega

/-- On $(1, 1, 2)$, the prefix $(1, 1)$ has maximum height $1$ (so every box has row strictly
below the maximum height), yet column $C_2$ forms a right-extremal column staircase of depth $1$
with left box $b(1)$, yielding $r_2 = b(1) \neq 0$ and a $1$-line from $b(1)$ to $b(4)$. -/
theorem example112_remark_3_6 :
    let d := dropLastComp comp112 (by decide : 0 < comp112.length)
    maxHeight d = 1 ∧ (∀ b : Fin (comp112.sizeUpTo (comp112.length - 1)), rowOf d b < maxHeight d) ∧
    (∃ hS : IsRightExtremalStaircase d 1 1 (fun _ ↦ ⟨1, by decide⟩),
      staircaseLeftBox d hS.1 = ⟨0, by decide⟩) ∧
    compMap comp112 (by decide : 0 < 2) (by decide : 2 ≤ comp112.length) 1 =
      some ⟨0, by decide⟩ ∧
    oneLine comp112 0 3 := by
  intro d
  have hmh : maxHeight d = 1 := by rw [maxHeight_def, heightSet_def]; decide
  have hS : IsRightExtremalStaircase d 1 1 (fun _ ↦ ⟨1, by decide⟩) :=
    mk_rightExtremalStaircase_last d 1 le_rfl ⟨1, by decide⟩ (by decide) (by decide)
      ⟨⟨0, by decide⟩, by decide, by decide⟩ (fun h2 ↦ by omega)
  have hlb : staircaseLeftBox d hS.1 = ⟨0, by decide⟩ :=
    staircaseLeftBox_eq_of_boxAt_local hS.1 ⟨0, by decide⟩ (by decide) (by decide) (by decide)
      (by decide : boxAt d ⟨0, by decide⟩ 0 = some ⟨0, by decide⟩)
  have hcm : compMap comp112 (by decide : 0 < 2) (by decide : 2 ≤ comp112.length) 1 =
      some ⟨0, by decide⟩ := compMap_eq_some_of_tabEval comp112 _ _ 1 ⟨0, by decide⟩ (by decide)
  have hone : oneLine comp112 0 3 := by
    obtain ⟨hfc, hfr⟩ := finColOf_finRowOf_of_table comp112 (tabEvalFin comp112)
      (compTableauInf_eq_tabEvalFin comp112) 0 ⟨1, by decide⟩ 1 (by decide) (by decide)
    rw [oneLine_iff, oneTarget?_def, hfc, hfr]; decide
  have hrow0 : ∀ b : Fin (comp112.sizeUpTo (comp112.length - 1)), rowOf d b = 0 := fun b ↦
    (colOf_rowOf_of_boxAt_table d (fun x ↦ ⟨x.val, by have := x.isLt; exact this⟩)
      (fun _ ↦ 0) (by decide) b).2
  refine ⟨hmh, fun b ↦ by rw [hmh, hrow0 b]; omega, ⟨hS, hlb⟩, hcm, hone⟩

end Remark36

/-! ### Section 3: Examples §3.7 (`main.tex:458-468`) — Staircase Replacements -/

section Examples37

/-- On $(2, 1, 1)$, box $b(2)$ (`1`) is not right-extremal and is replaced by $b(3)$ (`2`), which
is right-extremal. -/
theorem example211_sec3_7 :
    ∃ hi0 : IsRightExtremalCol comp211 ⟨0, by decide⟩,
      topLowerBox comp211 ⟨0, by decide⟩ hi0 = 1 ∧
      ¬ IsRightExtremalBox comp211 1 ∧
      IsRightExtremalBox comp211 2 ∧
      replacementBox comp211 ⟨0, by decide⟩ hi0 = 2 :=
  example211_replacement

/-- On $(3, 1, 2, 1, 2)$, box $b(3)$ (`2`) is not right-extremal and is replaced by $b(5)$ (`4`),
which is right-extremal and equals `staircaseLeftBox` of the right-extremal column staircase
$\{C_4, C_5\}$. -/
theorem example31212_sec3_7 :
    ∃ (hi0 : IsRightExtremalCol comp31212 ⟨0, by decide⟩)
      (hS : IsRightExtremalStaircase comp31212 1 2
        (fun t : Fin 2 ↦ if t.val = 0 then ⟨3, by decide⟩ else ⟨4, by decide⟩)),
      topLowerBox comp31212 ⟨0, by decide⟩ hi0 = 2 ∧
      ¬ IsRightExtremalBox comp31212 2 ∧
      staircaseLeftBox comp31212 hS.1 = 4 ∧
      IsRightExtremalBox comp31212 4 ∧
      replacementBox comp31212 ⟨0, by decide⟩ hi0 = 4 :=
  example31212_replacement

/-- On $(3, 1, 2, 1, 2, 1, 2)$, $\{C_4, C_5\}$ forms a column staircase that is not
right-extremal, while $\{C_6, C_7\}$ forms a right-extremal column staircase with
`staircaseLeftBox` equal to $b(8)$ (`7`), which is right-extremal and replaces $b(3)$ (`2`). -/
theorem example3121212_sec3_7 :
    ∃ (hi0 : IsRightExtremalCol comp3121212 ⟨0, by decide⟩)
      (hS₁ : IsColumnStaircase comp3121212 1 2
        (fun t : Fin 2 ↦ if t.val = 0 then ⟨3, by decide⟩ else ⟨4, by decide⟩))
      (hS₂ : IsRightExtremalStaircase comp3121212 1 2
        (fun t : Fin 2 ↦ if t.val = 0 then ⟨5, by decide⟩ else ⟨6, by decide⟩)),
      ¬ IsRightExtremalBox comp3121212 2 ∧
      staircaseLeftBox comp3121212 hS₁ = 4 ∧
      ¬ IsRightExtremalStaircase comp3121212 1 2
        (fun t : Fin 2 ↦ if t.val = 0 then ⟨3, by decide⟩ else ⟨4, by decide⟩) ∧
      ¬ IsRightExtremalBox comp3121212 4 ∧
      staircaseLeftBox comp3121212 hS₂.1 = 7 ∧
      IsRightExtremalBox comp3121212 7 ∧
      replacementBox comp3121212 ⟨0, by decide⟩ hi0 = 7 := by
  obtain ⟨hi0, hS₁, hS₂, hlb₁, hnotre₁, hnot4, hlb₂, hre7, hrep⟩ := example3121212_two_staircases
  have hnot2 : ¬ IsRightExtremalBox comp3121212 2 := by
    rw [isRightExtremalBox_iff_table comp3121212 4 (by decide) (by decide) (by decide)
      (tabEvalFin comp3121212) (compTableauInf_eq_tabEvalFin comp3121212)]
    decide
  exact ⟨hi0, hS₁, hS₂, hnot2, hlb₁, hnotre₁, hnot4, hlb₂, hre7, hrep⟩

end Examples37

/-! ### Section 4: Examples §4.9 (`main.tex:691-695`) — `(2, 1, 1, 2, 2)` and `(2, 1, 1, 2, 1)` -/

section Examples49

/-- The composition $(2, 1, 1, 2, 2)$ of $8$. -/
def comp21122 : Composition 8 := ⟨[2, 1, 1, 2, 2], by decide, by decide⟩

lemma comp21122_def : comp21122 = ⟨[2, 1, 1, 2, 2], by decide, by decide⟩ := rfl

/-- The composition $(2, 1, 1, 2, 1)$ of $7$. -/
def comp21121 : Composition 7 := ⟨[2, 1, 1, 2, 1], by decide, by decide⟩

lemma comp21121_def : comp21121 = ⟨[2, 1, 1, 2, 1], by decide, by decide⟩ := rfl

/-- On $(2, 1, 1, 2, 2)$, box $b(3)$ is joined to $b(8)$ by a $1$-line, $\mathscr{T}'$ agrees
with $\mathscr{T}(\infty)$ with repeated entries $b(2)$ at $(C_2, R_2)$, $b(3)$ at $(C_3, R_2)$
and $(C_4, R_3)$, and $b(6)$ at $(C_5, R_3)$, with $b(6) \prec b(3)$, while $\{C_3, C_4\}$ is a
non-right-extremal column staircase and $\{C_5\}$ is a right-extremal column staircase. -/
theorem example21122_tableau_and_lines :
    oneLine comp21122 2 7 ∧
    compTableauInf comp21122 = compTableauPrime comp21122 ∧
    compTableauInf comp21122 ⟨1, by decide⟩ 1 = some 1 ∧
    compTableauInf comp21122 ⟨2, by decide⟩ 1 = some 2 ∧
    compTableauInf comp21122 ⟨3, by decide⟩ 2 = some 2 ∧
    compTableauInf comp21122 ⟨4, by decide⟩ 2 = some 5 ∧
    PreceqLt comp21122 5 2 ∧
    IsColumnStaircase comp21122 1 2
      (fun t : Fin 2 ↦ if t.val = 0 then ⟨2, by decide⟩ else ⟨3, by decide⟩) ∧
    ¬ IsRightExtremalStaircase comp21122 1 2
      (fun t : Fin 2 ↦ if t.val = 0 then ⟨2, by decide⟩ else ⟨3, by decide⟩) ∧
    IsRightExtremalStaircase comp21122 2 2 (fun _ ↦ ⟨4, by decide⟩) := by
  have hone : oneLine comp21122 2 7 := by
    obtain ⟨hfc, hfr⟩ := finColOf_finRowOf_of_table comp21122 (tabEvalFin comp21122)
      (compTableauInf_eq_tabEvalFin comp21122) 2 ⟨3, by decide⟩ 2 (by decide) (by decide)
    rw [oneLine_iff, oneTarget?_def, hfc, hfr]; decide
  have hS₁ : IsColumnStaircase comp21122 1 2
      (fun t : Fin 2 ↦ if t.val = 0 then ⟨2, by decide⟩ else ⟨3, by decide⟩) :=
    mk_columnStaircase_12_adj_local comp21122 ⟨2, by decide⟩ ⟨3, by decide⟩ rfl (by decide)
      ⟨⟨1, by decide⟩, by decide, by decide⟩ (by decide) ⟨⟨0, by decide⟩, by decide, by decide⟩
      (fun i' hi' hbi' ↦ by
        have h1 : 3 < i'.val := hi'; have h2 : i'.val < 5 := i'.isLt
        rw [show i' = ⟨4, by decide⟩ from Fin.ext (by change i'.val = 4; omega)] at hbi'
        exact absurd hbi' (by decide))
  have hnotre₁ : ¬ IsRightExtremalStaircase comp21122 1 2
      (fun t : Fin 2 ↦ if t.val = 0 then ⟨2, by decide⟩ else ⟨3, by decide⟩) :=
    fun ⟨_, hre⟩ ↦ absurd (hre ⟨4, by decide⟩ (by decide)) (by decide)
  have hS₂ : IsRightExtremalStaircase comp21122 2 2 (fun _ ↦ ⟨4, by decide⟩) :=
    mk_rightExtremalStaircase_last comp21122 2 (by omega) ⟨4, by decide⟩ (by decide) (by decide)
      ⟨⟨3, by decide⟩, by decide, by decide⟩ (fun _ ⟨i', hi', hbi', hln', hbet⟩ ↦ by
        have h1 : i'.val < 4 := hi'
        have h3 : i' = ⟨2, by decide⟩ := by
          rcases (by omega : i'.val = 0 ∨ i'.val = 1 ∨ i'.val = 2 ∨ i'.val = 3) with
            hv | hv | hv | hv
          · rw [show i' = ⟨0, by decide⟩ from Fin.ext hv] at hbi'; exact absurd hbi' (by decide)
          · rw [show i' = ⟨1, by decide⟩ from Fin.ext hv] at hln'; exact absurd hln' (by decide)
          · exact Fin.ext hv
          · rw [show i' = ⟨3, by decide⟩ from Fin.ext hv] at hbi'; exact absurd hbi' (by decide)
        subst h3
        exact absurd (hbet ⟨3, by decide⟩ (by decide) (by decide)) (by decide))
  have h5 := (boxAt_eq_some_iff comp21122 ⟨3, by decide⟩ 1 5).mp (by decide)
  have h2 := (boxAt_eq_some_iff comp21122 ⟨1, by decide⟩ 0 2).mp (by decide)
  refine ⟨hone, compTableauInf_eq_compTableauPrime comp21122, ?_, ?_, ?_, ?_,
    Or.inl (by rw [h2.1, h5.1]; decide), hS₁, hnotre₁, hS₂⟩
  · rw [compTableauInf_eq_tabEvalFin]; decide
  · rw [compTableauInf_eq_tabEvalFin]; decide
  · rw [compTableauInf_eq_tabEvalFin]; decide
  · rw [compTableauInf_eq_tabEvalFin]; decide

/-- On $(2, 1, 1, 2, 1)$, $\mathscr{T}'$ agrees with $\mathscr{T}(\infty)$ and has last column
entries `[6, 4, 2]` (1-indexed `{7, 5, 3}`) going downwards (and `none` for rows `≥ 3`), while
$\{C_3, C_4\}$ and $\{C_5\}$ are both right-extremal column staircases. -/
theorem example21121_tableau_and_staircases :
    compTableauInf comp21121 = compTableauPrime comp21121 ∧
    compTableauInf comp21121 ⟨4, by decide⟩ 0 = some 6 ∧
    compTableauInf comp21121 ⟨4, by decide⟩ 1 = some 4 ∧
    compTableauInf comp21121 ⟨4, by decide⟩ 2 = some 2 ∧
    (∀ r : ℕ, 3 ≤ r → compTableauInf comp21121 ⟨4, by decide⟩ r = none) ∧
    IsRightExtremalStaircase comp21121 1 2
      (fun t : Fin 2 ↦ if t.val = 0 then ⟨2, by decide⟩ else ⟨3, by decide⟩) ∧
    IsRightExtremalStaircase comp21121 1 1 (fun _ ↦ ⟨4, by decide⟩) := by
  have hS₁ : IsRightExtremalStaircase comp21121 1 2
      (fun t : Fin 2 ↦ if t.val = 0 then ⟨2, by decide⟩ else ⟨3, by decide⟩) :=
    ⟨mk_columnStaircase_12_adj_local comp21121 ⟨2, by decide⟩ ⟨3, by decide⟩ rfl (by decide)
      ⟨⟨1, by decide⟩, by decide, by decide⟩ (by decide) ⟨⟨0, by decide⟩, by decide, by decide⟩
      (fun i' hi' hbi' ↦ by
        have h1 : 3 < i'.val := hi'; have h2 : i'.val < 5 := i'.isLt
        rw [show i' = ⟨4, by decide⟩ from Fin.ext (by change i'.val = 4; omega)] at hbi'
        exact absurd hbi' (by decide)),
     fun j hj ↦ by
      simp only [show (2 - 1 : ℕ) ≠ 0 by omega, ↓reduceIte] at hj
      have h1 : 3 < j.val := hj; have h2 : j.val < 5 := j.isLt
      rw [show j = ⟨4, by decide⟩ from Fin.ext (by change j.val = 4; omega)]; decide⟩
  have hS₂ : IsRightExtremalStaircase comp21121 1 1 (fun _ ↦ ⟨4, by decide⟩) :=
    mk_rightExtremalStaircase_last comp21121 1 le_rfl ⟨4, by decide⟩ (by decide) (by decide)
      ⟨⟨2, by decide⟩, by decide, by decide⟩ (fun h2 ↦ by omega)
  refine ⟨compTableauInf_eq_compTableauPrime comp21121, ?_, ?_, ?_, fun r hr ↦ ?_, hS₁, hS₂⟩
  · rw [compTableauInf_eq_tabEvalFin]; decide
  · rw [compTableauInf_eq_tabEvalFin]; decide
  · rw [compTableauInf_eq_tabEvalFin]; decide
  · exact compTableauInf_eq_none_of_ge_bound comp21121 3 (by decide) (by decide)
      ⟨4, by decide⟩ hr

/-- Erratum witness on $(2, 1, 1, 2, 1)$: column $C_2$ ($0$-indexed `1`) has no left neighbour
and therefore cannot belong to any maximal column staircase (the right-extremal staircase is
$\{C_3, C_4\}$, not $\{C_2, C_4\}$). -/
theorem example21121_col2_no_leftNeighbour :
    ¬ HasLeftNeighbour comp21121 ⟨1, by decide⟩ ∧
    ¬ IsMaximalStaircaseCol comp21121 ⟨1, by decide⟩ := by
  have h : ¬ HasLeftNeighbour comp21121 ⟨1, by decide⟩ := by decide
  exact ⟨h, (isMaximalStaircaseCol_iff_hasLeftNeighbour comp21121 ⟨1, by decide⟩).not.mpr h⟩

end Examples49

/-! ### Section 5: Examples §5.3.2 (`main.tex:797-799`) -/

section Examples532

/-- The composition $(2, 1, 3)$ of $6$. -/
def comp213 : Composition 6 := ⟨[2, 1, 3], by decide, by decide⟩

lemma comp213_def : comp213 = ⟨[2, 1, 3], by decide, by decide⟩ := rfl

/-- The composition $(2, 1, 2)$ of $5$. -/
def comp212 : Composition 5 := ⟨[2, 1, 2], by decide, by decide⟩

lemma comp212_def : comp212 = ⟨[2, 1, 2], by decide, by decide⟩ := rfl

/-- The palindromic composition $(2, 1, 1, 2)$ of $6$ ($m = 2$). -/
def comp2112 : Composition 6 := ⟨[2, 1, 1, 2], by decide, by decide⟩

lemma comp2112_def : comp2112 = ⟨[2, 1, 1, 2], by decide, by decide⟩ := rfl

/-- The composition $(2, 1, 1, 2, 3)$ of $9$ obtained by adjoining a column of height $3$ to
$(2, 1, 1, 2)$. -/
def comp21123 : Composition 9 := ⟨[2, 1, 1, 2, 3], by decide, by decide⟩

lemma comp21123_def : comp21123 = ⟨[2, 1, 1, 2, 3], by decide, by decide⟩ := rfl

private def fc213 (a : Fin 6) : Fin comp213.length :=
  match a.val with
  | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨1, by decide⟩
  | _ => ⟨2, by decide⟩

private def fr213 (a : Fin 6) : ℕ :=
  match a.val with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 0 | 4 => 1 | _ => 2

private def fc212 (a : Fin 5) : Fin comp212.length :=
  match a.val with | 0 => ⟨0, by decide⟩ | 2 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩

private def fr212 (a : Fin 5) : ℕ :=
  match a.val with | 0 => 0 | 1 => 2 | 2 => 0 | 3 => 0 | _ => 1

private def fc211 (a : Fin 4) : Fin comp211.length :=
  match a.val with | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | _ => ⟨2, by decide⟩

private def fr211 (a : Fin 4) : ℕ :=
  match a.val with | 0 => 0 | 1 => 1 | 2 => 1 | _ => 0

/-- Composition map on $(2, 1)$ and line transitions when adjoining a third column of heights
$3, 2, 1$: $(2, 1, 3)$, $(2, 1, 2)$, and $(2, 1, 1)$, including the right up-going $1$-line
$\ell_{2,4}$ on $(2, 1, 1)$. -/
theorem example21_compMap_and_extensions :
    (IsRightExtremalBox comp21 1 ∧ IsRightExtremalBox comp21 2 ∧
      ¬ IsRightExtremalBox comp21 0) ∧
    compMap comp21 (by decide : 0 < comp21.length) le_rfl 0 =
      some (Fin.cast comp21.sizeUpTo_length.symm 2) ∧
    compMap comp21 (by decide : 0 < comp21.length) le_rfl 1 =
      some (Fin.cast comp21.sizeUpTo_length.symm 1) ∧
    compMap comp21 (by decide : 0 < comp21.length) le_rfl 2 = none ∧
    (oneLine comp213 2 3 ∧ oneLine comp213 1 4 ∧
      ∀ a : Fin 6, ¬ oneLine comp213 a 5 ∧ ¬ starLine comp213 a 5) ∧
    (starLine comp212 1 4 ∧ ¬ oneLine comp212 1 4 ∧
      (∀ a : Fin 5, ¬ oneLine comp212 a 4) ∧
      (∀ a : Fin 5, starLine comp212 a 4 → a = 1)) ∧
    (starLine comp211 2 3 ∧ ¬ oneLine comp211 2 3 ∧ oneLine comp211 1 3 ∧
      IsRightUpGoing comp211 1 3 ∧ rowOf comp211 1 = rowOf comp211 3 + 1) := by
  have hre21 : ∀ a : Fin 3, IsRightExtremalBox comp21 a ↔ a = 1 ∨ a = 2 := fun a ↦ by
    rw [isRightExtremalBox_iff_table comp21 3 (by decide) (by decide) (by decide)
      (tabEvalFin comp21) (compTableauInf_eq_tabEvalFin comp21)]
    revert a; decide
  have h1_213 : ∀ a b : Fin 6, oneLine comp213 a b ↔
      (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 3) := fun a b ↦ by
    rw [oneLine_iff_table_fn comp213 (tabEvalFin comp213)
      (compTableauInf_eq_tabEvalFin comp213) fc213 fr213 (by decide) (by decide)]
    revert a b; decide
  have hs_213 : ∀ a b : Fin 6, ¬ starLine comp213 a b := fun a b ↦ by
    rw [starLine_iff_table comp213 (tabEvalFin comp213) (compTableauInf_eq_tabEvalFin comp213)]
    revert a b; decide
  have h1_212 : ∀ a b : Fin 5, oneLine comp212 a b ↔ (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 3) :=
    fun a b ↦ by
      rw [oneLine_iff_table_fn comp212 (tabEvalFin comp212)
        (compTableauInf_eq_tabEvalFin comp212) fc212 fr212 (by decide) (by decide)]
      revert a b; decide
  have hs_212 : ∀ a b : Fin 5, starLine comp212 a b ↔ a = 1 ∧ b = 4 := fun a b ↦ by
    rw [starLine_iff_table comp212 (tabEvalFin comp212) (compTableauInf_eq_tabEvalFin comp212)]
    revert a b; decide
  have h1_211 : ∀ a b : Fin 4, oneLine comp211 a b ↔ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 3) :=
    fun a b ↦ by
      rw [oneLine_iff_table_fn comp211 (tabEvalFin comp211)
        (compTableauInf_eq_tabEvalFin comp211) fc211 fr211 (by decide) (by decide)]
      revert a b; decide
  have hs_211 : ∀ a b : Fin 4, starLine comp211 a b ↔ a = 2 ∧ b = 3 := fun a b ↦ by
    rw [starLine_iff_table comp211 (tabEvalFin comp211) (compTableauInf_eq_tabEvalFin comp211)]
    revert a b; decide
  have hb1 := (boxAt_eq_some_iff comp211 ⟨0, by decide⟩ 1 1).mp (by decide)
  have hb3 := (boxAt_eq_some_iff comp211 ⟨2, by decide⟩ 0 3).mp (by decide)
  refine ⟨⟨(hre21 1).mpr (Or.inl rfl), (hre21 2).mpr (Or.inr rfl), by rw [hre21]; decide⟩,
    compMap_eq_some_of_tabEval comp21 _ _ 0 _ (by decide),
    compMap_eq_some_of_tabEval comp21 _ _ 1 _ (by decide),
    compMap_eq_none_of_tabEval comp21 _ _ 2 (by decide),
    ⟨(h1_213 2 3).mpr (by decide), (h1_213 1 4).mpr (by decide),
      fun a ↦ ⟨by rw [h1_213]; revert a; decide, hs_213 a 5⟩⟩,
    ⟨(hs_212 1 4).mpr ⟨rfl, rfl⟩, by rw [h1_212]; decide,
      fun a ↦ by rw [h1_212]; revert a; decide, fun a h ↦ ((hs_212 a 4).mp h).1⟩,
    ⟨(hs_211 2 3).mpr ⟨rfl, rfl⟩, by rw [h1_211]; decide, (h1_211 1 3).mpr (by decide),
      ⟨by rw [hb1.1, hb3.1]; decide, by rw [hb1.2, hb3.2]; omega⟩, by rw [hb1.2, hb3.2]⟩⟩

/-- On the palindromic composition $(2, 1, 1, 2)$ ($m = 2$), the height is $2$, box $b(3)$ (`2`)
is right-extremal and occupies the diagonal $(C_2, R_1), (C_3, R_2), (C_4, R_3)$ of
$\mathscr{T}'$; adjoining a column of height $3$ creates a $1$-line from $b(3)$ to $C_5 \cap R_3$
(`8`) that is right down-going by $2$ rows. -/
theorem example2112_palindromic_staircase :
    maxHeight comp2112 = 2 ∧
    IsRightExtremalBox comp2112 2 ∧
    compTableauPrime comp2112 ⟨1, by decide⟩ 0 = some 2 ∧
    compTableauPrime comp2112 ⟨2, by decide⟩ 1 = some 2 ∧
    compTableauPrime comp2112 ⟨3, by decide⟩ 2 = some 2 ∧
    oneLine comp21123 2 8 ∧
    IsRightDownGoing comp21123 2 8 ∧
    rowOf comp21123 8 = rowOf comp21123 2 + 2 := by
  have hre : IsRightExtremalBox comp2112 2 := by
    rw [isRightExtremalBox_iff_table comp2112 3 (by decide) (by decide) (by decide)
      (tabEvalFin comp2112) (compTableauInf_eq_tabEvalFin comp2112)]
    exact ⟨⟨2, by decide⟩, by decide⟩
  have hone : oneLine comp21123 2 8 := by
    obtain ⟨hfc, hfr⟩ := finColOf_finRowOf_of_table comp21123 (tabEvalFin comp21123)
      (compTableauInf_eq_tabEvalFin comp21123) 2 ⟨3, by decide⟩ 2 (by decide) (by decide)
    rw [oneLine_iff, oneTarget?_def, hfc, hfr]; decide
  have hc2 := (boxAt_eq_some_iff comp21123 ⟨1, by decide⟩ 0 2).mp (by decide)
  have hc8 := (boxAt_eq_some_iff comp21123 ⟨4, by decide⟩ 2 8).mp (by decide)
  refine ⟨by rw [maxHeight_def, heightSet_def]; decide, hre, ?_, ?_, ?_, hone,
    ⟨by rw [hc2.1, hc8.1]; decide, by rw [hc2.2, hc8.2]; omega⟩, by rw [hc2.2, hc8.2]⟩
  · rw [← compTableauInf_eq_compTableauPrime, compTableauInf_eq_tabEvalFin]; decide
  · rw [← compTableauInf_eq_compTableauPrime, compTableauInf_eq_tabEvalFin]; decide
  · rw [← compTableauInf_eq_compTableauPrime, compTableauInf_eq_tabEvalFin]; decide

/-- Erratum witness on $(2, 1, 1, 2)$ ($m = 2$): the composition map value $r_3$ at $0$-indexed
row `2` equals `some 2` ($b(3) = b(m(m+1)/2)$), not `some 0` ($b(1)$) and not `none`. -/
theorem example2112_compMap_row3_ne_zero :
    compMap comp2112 (by decide : 0 < comp2112.length) le_rfl 2 =
      some (Fin.cast comp2112.sizeUpTo_length.symm 2) ∧
    compMap comp2112 (by decide : 0 < comp2112.length) le_rfl 2 ≠
      some (Fin.cast comp2112.sizeUpTo_length.symm 0) ∧
    compMap comp2112 (by decide : 0 < comp2112.length) le_rfl 2 ≠ none := by
  have heq : compMap comp2112 (by decide : 0 < comp2112.length) le_rfl 2 =
      some (Fin.cast comp2112.sizeUpTo_length.symm 2) :=
    compMap_eq_some_of_tabEval comp2112 _ _ 2 _ (by decide)
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]; intro h; exact absurd (Option.some.inj h) (by decide)
  · rw [heq]; simp

end Examples532

/-! ### Section 6: Examples §5.6.3 & §5.8 (`main.tex:948, 1007`) — `(1, 2, 1, 1, 1, 2, 3)` -/

section Examples563And58

/-- The composition $(1, 2, 1, 1, 1, 2, 3)$ of $11$. -/
def comp1211123 : Composition 11 := ⟨[1, 2, 1, 1, 1, 2, 3], by decide, by decide⟩

lemma comp1211123_def : comp1211123 = ⟨[1, 2, 1, 1, 1, 2, 3], by decide, by decide⟩ := rfl

private def fc1211123 (a : Fin 11) : Fin comp1211123.length :=
  match a.val with
  | 0 => ⟨0, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨1, by decide⟩
  | 3 => ⟨3, by decide⟩ | 4 => ⟨5, by decide⟩ | 5 => ⟨4, by decide⟩
  | 6 => ⟨5, by decide⟩ | 7 => ⟨5, by decide⟩ | _ => ⟨6, by decide⟩

private def fr1211123 (a : Fin 11) : ℕ :=
  match a.val with
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 2 | 5 => 0
  | 6 => 0 | 7 => 1 | 8 => 0 | 9 => 1 | _ => 2

/-- Exact characterization of $\ast$-lines on $(1, 2, 1, 1, 1, 2, 3)$. -/
theorem example1211123_starLine_iff (a b : Fin 11) :
    starLine comp1211123 a b ↔
      (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 5) ∨ (a = 4 ∧ b = 7) := by
  rw [starLine_iff_table comp1211123 (tabEvalFin comp1211123)
    (compTableauInf_eq_tabEvalFin comp1211123)]
  revert a b; decide

/-- Exact characterization of $1$-lines on $(1, 2, 1, 1, 1, 2, 3)$. -/
theorem example1211123_oneLine_iff (a b : Fin 11) :
    oneLine comp1211123 a b ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 5) ∨
      (a = 4 ∧ b = 10) ∨ (a = 5 ∧ b = 6) ∨ (a = 6 ∧ b = 8) ∨ (a = 7 ∧ b = 9) := by
  rw [oneLine_iff_table_fn comp1211123 (tabEvalFin comp1211123)
    (compTableauInf_eq_tabEvalFin comp1211123) fc1211123 fr1211123 (by decide) (by decide)]
  revert a b; decide

/-- On $(1, 2, 1, 1, 1, 2, 3)$, columns $C_2$ and $C_6$ (`1` and `5`) form a neighbouring pair
of height $2$, and the unique disjoint family of composite lines covering $R^2[C_2, C_6]$ is
`{[1, 4, 7], [2, 3, 5, 6]}` (1-indexed `[2, 5, 8]` and `[3, 4, 6, 7]`). -/
theorem example1211123_unique_compositeLineFamily :
    let p : Fin comp1211123.length := ⟨1, by decide⟩
    let q : Fin comp1211123.length := ⟨5, by decide⟩
    IsNeighbouringBlock comp1211123 p q ∧
    ∀ F : Finset (List (Fin 11)),
      IsCompositeLineFamily comp1211123 p q
        (fun a b ↦ oneLine comp1211123 a b ∨ starLine comp1211123 a b) F ↔
        F = {[1, 4, 7], [2, 3, 5, 6]} := by
  intro p q
  have hpq : IsNeighbouringBlock comp1211123 p q :=
    (isNeighbouringBlock_def comp1211123 p q).mpr ⟨by decide, by decide, fun r hr1 hr2 hreq ↦ by
      have h1 : 1 < r.val := hr1; have h2 : r.val < 5 := hr2
      rcases (by omega : r.val = 2 ∨ r.val = 3 ∨ r.val = 4) with hv | hv | hv
      · rw [show r = ⟨2, by decide⟩ from Fin.ext hv] at hreq; exact absurd hreq (by decide)
      · rw [show r = ⟨3, by decide⟩ from Fin.ext hv] at hreq; exact absurd hreq (by decide)
      · rw [show r = ⟨4, by decide⟩ from Fin.ext hv] at hreq; exact absurd hreq (by decide)⟩
  have hc1 := (boxAt_eq_some_iff comp1211123 ⟨1, by decide⟩ 0 1).mp (by decide)
  have hc2 := (boxAt_eq_some_iff comp1211123 ⟨1, by decide⟩ 1 2).mp (by decide)
  have hc6 := (boxAt_eq_some_iff comp1211123 ⟨5, by decide⟩ 0 6).mp (by decide)
  have hc7 := (boxAt_eq_some_iff comp1211123 ⟨5, by decide⟩ 1 7).mp (by decide)
  let col1211123 : Fin 11 → Fin comp1211123.length := fun x ↦
    match x.val with
    | 0 => ⟨0, by decide⟩ | 1 | 2 => ⟨1, by decide⟩ | 3 => ⟨2, by decide⟩
    | 4 => ⟨3, by decide⟩ | 5 => ⟨4, by decide⟩ | 6 | 7 => ⟨5, by decide⟩
    | _ => ⟨6, by decide⟩
  let row1211123 : Fin 11 → ℕ := fun x ↦
    match x.val with | 2 | 7 | 9 => 1 | 10 => 2 | _ => 0
  have hcr : ∀ x : Fin 11,
      colOf comp1211123 x = col1211123 x ∧ rowOf comp1211123 x = row1211123 x :=
    colOf_rowOf_of_boxAt_table comp1211123 col1211123 row1211123 (by decide)
  have hwin : ∀ b : Fin 11, InWindowClosed comp1211123 p q b ↔
      b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 := fun b ↦ by
    rw [inWindowClosed_iff, (hcr b).1, (hcr b).2]; revert b; decide
  have hfam : IsCompositeLineFamily comp1211123 p q
      (fun a b ↦ oneLine comp1211123 a b ∨ starLine comp1211123 a b)
      {[1, 4, 7], [2, 3, 5, 6]} := by
    refine ⟨fun l hl ↦ ?_, fun l₁ hl₁ l₂ hl₂ hne ↦ ?_, fun b hb ↦ ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · refine ⟨List.cons_ne_nil _ _, hc1.1, hc7.1, fun x hx ↦ ?_,
          List.isChain_cons_cons.mpr ⟨Or.inl ((example1211123_oneLine_iff 1 4).mpr (by decide)),
            List.isChain_cons_cons.mpr ⟨Or.inr ((example1211123_starLine_iff 4 7).mpr (by decide)),
              List.isChain_singleton _⟩⟩⟩
        rw [hwin]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      · refine ⟨List.cons_ne_nil _ _, hc2.1, hc6.1, fun x hx ↦ ?_,
          List.isChain_cons_cons.mpr ⟨Or.inl ((example1211123_oneLine_iff 2 3).mpr (by decide)),
            List.isChain_cons_cons.mpr ⟨Or.inl ((example1211123_oneLine_iff 3 5).mpr (by decide)),
              List.isChain_cons_cons.mpr ⟨Or.inl ((example1211123_oneLine_iff 5 6).mpr (by decide)),
                List.isChain_singleton _⟩⟩⟩⟩
        rw [hwin]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> decide
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hl₁ hl₂
      rcases hl₁ with rfl | rfl <;> rcases hl₂ with rfl | rfl
      · exact absurd rfl hne
      · intro x hx₁ hx₂; revert x hx₁ hx₂; decide
      · intro x hx₁ hx₂; revert x hx₁ hx₂; decide
      · exact absurd rfl hne
    · rw [hwin] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨[1, 4, 7], by simp, by simp⟩
      · exact ⟨[2, 3, 5, 6], by simp, by simp⟩
      · exact ⟨[2, 3, 5, 6], by simp, by simp⟩
      · exact ⟨[1, 4, 7], by simp, by simp⟩
      · exact ⟨[2, 3, 5, 6], by simp, by simp⟩
      · exact ⟨[2, 3, 5, 6], by simp, by simp⟩
      · exact ⟨[1, 4, 7], by simp, by simp⟩
  have huniq := existsUnique_compositeLineFamily comp1211123 hpq
  refine ⟨hpq, fun F ↦ ⟨fun hF ↦ ?_, fun hF ↦ hF ▸ hfam⟩⟩
  exact (huniq.choose_spec.2 F hF).trans (huniq.choose_spec.2 _ hfam).symm

end Examples563And58

/-! ### Section 7: Section 8 Worked Example (`main.tex:1175–1371`, Figures 1–3) -/

section Section8WorkedExample

/-- The worked-example composition $(1, 2, 4, 3, 2, 3, 4, 1, 1, 2)$ of $23$. -/
def compSec8 : Composition 23 := ⟨[1, 2, 4, 3, 2, 3, 4, 1, 1, 2], by decide, by decide⟩

lemma compSec8_def : compSec8 = ⟨[1, 2, 4, 3, 2, 3, 4, 1, 1, 2], by decide, by decide⟩ := rfl

/-- Explicit $5 \times 10$ lookup table for the completed composition tableau $\mathscr{T}(\infty)$
of `compSec8`. -/
def sec8Tableau (j : Fin compSec8.length) (r : ℕ) : Option (Fin 23) :=
  match r, j.val with
  | 0, 0 => some 0  | 0, 1 => some 1  | 0, 2 => some 3  | 0, 3 => some 7  | 0, 4 => some 10
  | 0, 5 => some 12 | 0, 6 => some 15 | 0, 7 => some 19 | 0, 8 => some 20 | 0, 9 => some 21
  | 1, 1 => some 2  | 1, 2 => some 4  | 1, 3 => some 8  | 1, 4 => some 11 | 1, 5 => some 13
  | 1, 6 => some 16 | 1, 7 => some 15 | 1, 8 => some 19 | 1, 9 => some 22
  | 2, 2 => some 5  | 2, 3 => some 9  | 2, 4 => some 8  | 2, 5 => some 14 | 2, 6 => some 17
  | 2, 7 => some 17 | 2, 8 => some 17 | 2, 9 => some 19
  | 3, 2 => some 6  | 3, 3 => some 6  | 3, 4 => some 6  | 3, 5 => some 8  | 3, 6 => some 18
  | 3, 7 => some 18 | 3, 8 => some 18 | 3, 9 => some 18
  | 4, 6 => some 8  | 4, 7 => some 8  | 4, 8 => some 8  | 4, 9 => some 8
  | _, _ => none

private lemma sec8Tableau_eq_none_of_ge_five (j : Fin compSec8.length) {r : ℕ} (hr : 5 ≤ r) :
    sec8Tableau j r = none := by
  rcases r with _ | _ | _ | _ | _ | r' <;> first | omega | rfl

/-- Full verification of the completed composition tableau $\mathscr{T}(\infty)$ (and hence
$\mathscr{T}'$) for $(1, 2, 4, 3, 2, 3, 4, 1, 1, 2)$ on every column and every row. -/
theorem exampleSec8_fig2_tableau (j : Fin compSec8.length) (r : ℕ) :
    compTableauInf compSec8 j r = sec8Tableau j r := by
  by_cases hr : r < 5
  · rw [compTableauInf_eq_tabEvalFin]
    have hcheck : ∀ (j : Fin compSec8.length) (r : Fin 5),
        tabEvalFin compSec8 j r.val = sec8Tableau j r.val := by decide
    exact hcheck j ⟨r, hr⟩
  · rw [compTableauInf_eq_none_of_ge_bound compSec8 5 (by decide) (by decide) j (not_lt.mp hr),
      sec8Tableau_eq_none_of_ge_five j (not_lt.mp hr)]

/-- Every row `r ≥ 5` of the completed composition tableau of `compSec8` is empty. -/
theorem exampleSec8_fig2_none_ge_five (j : Fin compSec8.length) {r : ℕ} (hr : 5 ≤ r) :
    compTableauInf compSec8 j r = none := by
  rw [exampleSec8_fig2_tableau, sec8Tableau_eq_none_of_ge_five j hr]

private def fcSec8 (a : Fin 23) : Fin compSec8.length :=
  match a.val with
  | 0 => ⟨0, by decide⟩  | 1 => ⟨1, by decide⟩  | 2 => ⟨1, by decide⟩  | 3 => ⟨2, by decide⟩
  | 4 => ⟨2, by decide⟩  | 5 => ⟨2, by decide⟩  | 6 => ⟨4, by decide⟩  | 7 => ⟨3, by decide⟩
  | 8 => ⟨9, by decide⟩  | 9 => ⟨3, by decide⟩  | 10 => ⟨4, by decide⟩ | 11 => ⟨4, by decide⟩
  | 12 => ⟨5, by decide⟩ | 13 => ⟨5, by decide⟩ | 14 => ⟨5, by decide⟩ | 15 => ⟨7, by decide⟩
  | 16 => ⟨6, by decide⟩ | 17 => ⟨8, by decide⟩ | 18 => ⟨9, by decide⟩ | 19 => ⟨9, by decide⟩
  | 20 => ⟨8, by decide⟩ | _ => ⟨9, by decide⟩

private def frSec8 (a : Fin 23) : ℕ :=
  match a.val with
  | 0 => 0  | 1 => 0  | 2 => 1  | 3 => 0  | 4 => 1  | 5 => 2  | 6 => 3  | 7 => 0
  | 8 => 4  | 9 => 2  | 10 => 0 | 11 => 1 | 12 => 0 | 13 => 1 | 14 => 2 | 15 => 1
  | 16 => 1 | 17 => 2 | 18 => 3 | 19 => 2 | 20 => 0 | 21 => 0 | _ => 1

private def sec8OneTarget (a : Fin 23) : Option (Fin 23) :=
  match a.val with
  | 0 => some 1   | 1 => some 3   | 2 => some 4   | 3 => some 7   | 4 => some 8
  | 5 => some 9   | 6 => some 14  | 7 => some 10  | 8 => none     | 9 => some 11
  | 10 => some 12 | 11 => some 13 | 12 => some 15 | 13 => some 16 | 14 => some 17
  | 15 => some 20 | 16 => some 19 | 17 => some 22 | 18 => none    | 19 => none
  | 20 => some 21 | _ => none

private lemma exampleSec8_oneLine_eq_target (a b : Fin 23) :
    oneLine compSec8 a b ↔ sec8OneTarget a = some b := by
  rw [oneLine_iff_table_fn compSec8 sec8Tableau exampleSec8_fig2_tableau
    fcSec8 frSec8 (by decide) (by decide)]
  have hcheck : ∀ a : Fin 23,
      (if hj : (fcSec8 a).val + 1 < compSec8.length then
        let j' : Fin compSec8.length := ⟨(fcSec8 a).val + 1, hj⟩
        if compSec8.blocksFun j' = frSec8 a then boxAt compSec8 j' (frSec8 a - 1)
        else boxAt compSec8 j' (frSec8 a)
      else none) = sec8OneTarget a := by decide
  rw [hcheck a]

/-- Exact characterization of all $18$ $1$-lines of $(1, 2, 4, 3, 2, 3, 4, 1, 1, 2)$. -/
theorem exampleSec8_fig1_oneLine_iff (a b : Fin 23) :
    oneLine compSec8 a b ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 4) ∨ (a = 3 ∧ b = 7) ∨
      (a = 4 ∧ b = 8) ∨ (a = 5 ∧ b = 9) ∨ (a = 6 ∧ b = 14) ∨ (a = 7 ∧ b = 10) ∨
      (a = 9 ∧ b = 11) ∨ (a = 10 ∧ b = 12) ∨ (a = 11 ∧ b = 13) ∨ (a = 12 ∧ b = 15) ∨
      (a = 13 ∧ b = 16) ∨ (a = 14 ∧ b = 17) ∨ (a = 15 ∧ b = 20) ∨ (a = 16 ∧ b = 19) ∨
      (a = 17 ∧ b = 22) ∨ (a = 20 ∧ b = 21) := by
  rw [exampleSec8_oneLine_eq_target]
  fin_cases a <;> simp [sec8OneTarget, eq_comm]

/-- Exact characterization of all $6$ $\ast$-lines of $(1, 2, 4, 3, 2, 3, 4, 1, 1, 2)$. -/
theorem exampleSec8_fig1_starLine_iff (a b : Fin 23) :
    starLine compSec8 a b ↔
      (a = 8 ∧ b = 11) ∨ (a = 8 ∧ b = 14) ∨ (a = 8 ∧ b = 18) ∨
      (a = 15 ∧ b = 19) ∨ (a = 19 ∧ b = 20) ∨ (a = 19 ∧ b = 22) := by
  rw [starLine_iff_table compSec8 sec8Tableau exampleSec8_fig2_tableau]
  constructor
  · rintro ⟨j, hj, hln, ha, hb⟩
    fin_cases j <;> dsimp only at hj hln ha hb
    · exact absurd hj (by decide)
    · exact absurd hln (by decide)
    · exact absurd hln (by decide)
    · exact absurd hln (by decide)
    · exact Or.inl ⟨Option.some.inj (ha.symm.trans (by decide : sec8Tableau ⟨3, by decide⟩ 1 = _)),
        Option.some.inj (hb.symm.trans (by decide))⟩
    · exact Or.inr (Or.inl
        ⟨Option.some.inj (ha.symm.trans (by decide : sec8Tableau ⟨4, by decide⟩ 2 = _)),
        Option.some.inj (hb.symm.trans (by decide))⟩)
    · exact Or.inr (Or.inr (Or.inl
        ⟨Option.some.inj (ha.symm.trans (by decide : sec8Tableau ⟨5, by decide⟩ 3 = _)),
        Option.some.inj (hb.symm.trans (by decide))⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨Option.some.inj (ha.symm.trans (by decide : sec8Tableau ⟨6, by decide⟩ 0 = _)),
        Option.some.inj (hb.symm.trans (by decide))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨Option.some.inj (ha.symm.trans (by decide : sec8Tableau ⟨7, by decide⟩ 0 = _)),
        Option.some.inj (hb.symm.trans (by decide))⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨Option.some.inj (ha.symm.trans (by decide : sec8Tableau ⟨8, by decide⟩ 1 = _)),
        Option.some.inj (hb.symm.trans (by decide))⟩))))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨⟨4, by decide⟩, by decide, ⟨⟨1, by decide⟩, by decide, by decide⟩,
        by decide, by decide⟩
    · exact ⟨⟨5, by decide⟩, by decide, ⟨⟨3, by decide⟩, by decide, by decide⟩,
        by decide, by decide⟩
    · exact ⟨⟨6, by decide⟩, by decide, ⟨⟨2, by decide⟩, by decide, by decide⟩,
        by decide, by decide⟩
    · exact ⟨⟨7, by decide⟩, by decide, ⟨⟨0, by decide⟩, by decide, by decide⟩,
        by decide, by decide⟩
    · exact ⟨⟨8, by decide⟩, by decide, ⟨⟨7, by decide⟩, by decide, by decide⟩,
        by decide, by decide⟩
    · exact ⟨⟨9, by decide⟩, by decide, ⟨⟨4, by decide⟩, by decide, by decide⟩,
        by decide, by decide⟩

/-- Exact characterization of the $3$ VS quadruplets of $(1, 2, 4, 3, 2, 3, 4, 1, 1, 2)$. -/
theorem exampleSec8_fig1_vsQuadruplet_iff (i j k l : Fin 23) :
    IsVSQuadruplet compSec8 i j k l ↔
      (i = 4 ∧ j = 8 ∧ k = 11 ∧ l = 13) ∨
      (i = 4 ∧ j = 8 ∧ k = 14 ∧ l = 17) ∨
      (i = 16 ∧ j = 19 ∧ k = 20 ∧ l = 21) := by
  rw [isVSQuadruplet_iff, exampleSec8_fig1_starLine_iff,
    exampleSec8_oneLine_eq_target, exampleSec8_oneLine_eq_target]
  constructor
  · rintro ⟨hij, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hkl⟩
    · have hi : i = 4 := by revert i hij; decide
      have hl : l = 13 := Option.some.inj (by simpa [sec8OneTarget] using hkl.symm)
      exact Or.inl ⟨hi, rfl, rfl, hl⟩
    · have hi : i = 4 := by revert i hij; decide
      have hl : l = 17 := Option.some.inj (by simpa [sec8OneTarget] using hkl.symm)
      exact Or.inr (Or.inl ⟨hi, rfl, rfl, hl⟩)
    · simp [sec8OneTarget] at hkl
    · simp [sec8OneTarget] at hkl
    · have hi : i = 16 := by revert i hij; decide
      have hl : l = 21 := Option.some.inj (by simpa [sec8OneTarget] using hkl.symm)
      exact Or.inr (Or.inr ⟨hi, rfl, rfl, hl⟩)
    · simp [sec8OneTarget] at hkl
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) <;>
      refine ⟨by decide, by decide, by decide⟩

/-- Exact characterization of the $3$ dotted VS-quadruplet lines of
$(1, 2, 4, 3, 2, 3, 4, 1, 1, 2)$. -/
theorem exampleSec8_fig1_dottedLine_iff (j l : Fin 23) :
    dottedLine compSec8 j l ↔ (j = 8 ∧ l = 13) ∨ (j = 8 ∧ l = 17) ∨ (j = 19 ∧ l = 21) := by
  rw [dottedLine_iff]
  simp only [exampleSec8_fig1_vsQuadruplet_iff]
  constructor
  · rintro ⟨i, k, (⟨_, hj, _, hl⟩ | ⟨_, hj, _, hl⟩ | ⟨_, hj, _, hl⟩)⟩
    · exact Or.inl ⟨hj, hl⟩
    · exact Or.inr (Or.inl ⟨hj, hl⟩)
    · exact Or.inr (Or.inr ⟨hj, hl⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨4, 11, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨4, 14, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
    · exact ⟨16, 20, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩

/-- The $14$ shaded rectangles forming the root-space complement to $\mathfrak{u}$ in the
$23 \times 23$ matrix of `compSec8`. -/
def sec8Shaded (i j : Fin 23) : Prop :=
  (i.val = 0 ∧ 4 ≤ j.val ∧ j.val ≤ 6) ∨
  (i.val = 1 ∧ 5 ≤ j.val ∧ j.val ≤ 6) ∨
  (i.val = 2 ∧ 8 ≤ j.val ∧ j.val ≤ 9) ∨
  (3 ≤ i.val ∧ i.val ≤ 4 ∧ j.val = 11) ∨
  (7 ≤ i.val ∧ i.val ≤ 8 ∧ j.val = 11) ∨
  (i.val = 10 ∧ j.val = 13) ∨
  (7 ≤ i.val ∧ i.val ≤ 11 ∧ j.val = 14) ∨
  (i.val = 12 ∧ 16 ≤ j.val ∧ j.val ≤ 17) ∨
  (3 ≤ i.val ∧ i.val ≤ 14 ∧ j.val = 18) ∨
  (12 ≤ i.val ∧ i.val ≤ 13 ∧ j.val = 22) ∨
  (i.val = 15 ∧ j.val = 19) ∨
  (15 ≤ i.val ∧ i.val ≤ 16 ∧ j.val = 22) ∨
  (i.val = 19 ∧ j.val = 20) ∨
  (18 ≤ i.val ∧ i.val ≤ 20 ∧ j.val = 22)

instance instDecidableRelSec8Shaded : DecidableRel sec8Shaded :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

@[simp] lemma sec8Shaded_iff (i j : Fin 23) :
    sec8Shaded i j ↔
      (i.val = 0 ∧ 4 ≤ j.val ∧ j.val ≤ 6) ∨
      (i.val = 1 ∧ 5 ≤ j.val ∧ j.val ≤ 6) ∨
      (i.val = 2 ∧ 8 ≤ j.val ∧ j.val ≤ 9) ∨
      (3 ≤ i.val ∧ i.val ≤ 4 ∧ j.val = 11) ∨
      (7 ≤ i.val ∧ i.val ≤ 8 ∧ j.val = 11) ∨
      (i.val = 10 ∧ j.val = 13) ∨
      (7 ≤ i.val ∧ i.val ≤ 11 ∧ j.val = 14) ∨
      (i.val = 12 ∧ 16 ≤ j.val ∧ j.val ≤ 17) ∨
      (3 ≤ i.val ∧ i.val ≤ 14 ∧ j.val = 18) ∨
      (12 ≤ i.val ∧ i.val ≤ 13 ∧ j.val = 22) ∨
      (i.val = 15 ∧ j.val = 19) ∨
      (15 ≤ i.val ∧ i.val ≤ 16 ∧ j.val = 22) ∨
      (i.val = 19 ∧ j.val = 20) ∨
      (18 ≤ i.val ∧ i.val ≤ 20 ∧ j.val = 22) := Iff.rfl

private def sec8Col (x : Fin 23) : Fin compSec8.length :=
  match x.val with
  | 0 => ⟨0, by decide⟩ | 1 | 2 => ⟨1, by decide⟩ | 3 | 4 | 5 | 6 => ⟨2, by decide⟩
  | 7 | 8 | 9 => ⟨3, by decide⟩ | 10 | 11 => ⟨4, by decide⟩ | 12 | 13 | 14 => ⟨5, by decide⟩
  | 15 | 16 | 17 | 18 => ⟨6, by decide⟩ | 19 => ⟨7, by decide⟩ | 20 => ⟨8, by decide⟩
  | _ => ⟨9, by decide⟩

private def sec8Row (x : Fin 23) : ℕ :=
  match x.val with
  | 2 | 4 | 8 | 11 | 13 | 16 | 22 => 1
  | 5 | 9 | 14 | 17 => 2
  | 6 | 18 => 3
  | _ => 0

/-- Every shaded matrix entry for `compSec8` lies strictly in the parabolic nilradical
$\mathfrak{m}$. -/
theorem exampleSec8_fig3_shaded_nilradical (i j : Fin 23) (h : sec8Shaded i j) :
    compSec8.index i < compSec8.index j := by
  have hcol : ∀ x : Fin 23, compSec8.index x = sec8Col x := fun x ↦
    (colOf_rowOf_of_boxAt_table compSec8 sec8Col sec8Row (by decide) x).1
  rw [hcol i, hcol j]; revert i j h; decide

/-- No $1$-line of `compSec8` lies in the shaded region. -/
theorem exampleSec8_fig3_no_oneLine_shaded (i j : Fin 23) (h : oneLine compSec8 i j) :
    ¬ sec8Shaded i j := by
  rw [exampleSec8_fig1_oneLine_iff] at h
  rcases h with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    decide

/-- Every $\ast$-line of `compSec8` lies in the shaded region. -/
theorem exampleSec8_fig3_starLine_shaded (i j : Fin 23) (h : starLine compSec8 i j) :
    sec8Shaded i j := by
  rw [exampleSec8_fig1_starLine_iff] at h
  rcases h with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    decide

/-- No dotted VS-quadruplet line of `compSec8` lies in the shaded region. -/
theorem exampleSec8_fig3_no_dottedLine_shaded (i j : Fin 23) (h : dottedLine compSec8 i j) :
    ¬ sec8Shaded i j := by
  rw [exampleSec8_fig1_dottedLine_iff] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

end Section8WorkedExample

end Papers.arxiv_2211_06851
