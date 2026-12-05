module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahim Rahim, Nicholas J. Cavenagh,
   "Row-column factorial designs with strength at least 2", arXiv:2207.02397,
   https://arxiv.org/abs/2207.02397, DOI: https://doi.org/10.1016/j.laa.2023.02.018. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_02397.Defs

/-!
# Recursive Closure Constructions for Row-Column Factorial Designs

Subarray factor projections and strength monotonicity, vertical and horizontal array gluing with
iterated row/column multiples, Kronecker products, and `1`-level blowups for Section 2 of Fahim
Rahim and Nicholas J. Cavenagh, *Row-column factorial designs with strength at least $2$*
(`arXiv:2207.02397`), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_02397.RowColFactorialDesign.takeFactors`,
  `Papers.arxiv_2207_02397.IsRCFD.mono_strength`,
  `Papers.arxiv_2207_02397.IsRowColFactorialDesign.take_factors`,
  `Papers.arxiv_2207_02397.IsRCFD.take_factors`,
  `Papers.arxiv_2207_02397.ExistsRCFD.mono_strength`,
  `Papers.arxiv_2207_02397.ExistsRCFD.mono_degree_strength`,
  `Papers.arxiv_2207_02397.ExistsRCFD.mono_degree`,
  `Papers.arxiv_2207_02397.erratum_subarrays_counterexample`.
- `Papers.arxiv_2207_02397.RowColFactorialDesign.cellFiberCount_sumElim`,
  `Papers.arxiv_2207_02397.IsRowColFactorialDesign.sumRows`,
  `Papers.arxiv_2207_02397.IsRCFD.sumRows`, `Papers.arxiv_2207_02397.IsRCFD.sumCols`,
  `Papers.arxiv_2207_02397.ExistsRCFD.add_rows`, `Papers.arxiv_2207_02397.ExistsRCFD.add_cols`,
  `Papers.arxiv_2207_02397.ExistsRCFD.mul_rows`, `Papers.arxiv_2207_02397.ExistsRCFD.mul_cols`.
- `Papers.arxiv_2207_02397.RowColFactorialDesign.kronProd`,
  `Papers.arxiv_2207_02397.RowColFactorialDesign.cellFiberCount_kronProd`,
  `Papers.arxiv_2207_02397.IsRowColFactorialDesign.kronProd`,
  `Papers.arxiv_2207_02397.IsRCFD.kronProd`, `Papers.arxiv_2207_02397.ExistsRCFD.mul`.
- `Papers.arxiv_2207_02397.existsRCFD_levels_one`,
  `Papers.arxiv_2207_02397.erratum_levels_one_counterexample`,
  `Papers.arxiv_2207_02397.ExistsRCFD.blowup`,
  `Papers.arxiv_2207_02397.ExistsRCFD.blowup_left`.

## Source correspondence

`main.tex` (`lines 260–354`):
- Lemma 5 (, `lines 266–275`): `RowColFactorialDesign.takeFactors`,
  `IsRCFD.mono_strength`, `IsRowColFactorialDesign.take_factors`, `IsRCFD.take_factors`,
  `ExistsRCFD.mono_strength`, `ExistsRCFD.mono_degree_strength`, `ExistsRCFD.mono_degree`,
  `erratum_subarrays_counterexample`.
- Lemma 6 (, `lines 277–281`): `RowColFactorialDesign.cellFiberCount_sumElim`,
  `IsRowColFactorialDesign.sumRows`, `IsRCFD.sumRows`, `IsRCFD.sumCols`, `ExistsRCFD.add_rows`,
  `ExistsRCFD.add_cols`, `ExistsRCFD.mul_rows`, `ExistsRCFD.mul_cols`.
- Lemma 7 (, `lines 288–337`): `RowColFactorialDesign.kronProd`,
  `RowColFactorialDesign.cellFiberCount_kronProd`, `IsRowColFactorialDesign.kronProd`,
  `IsRCFD.kronProd`, `ExistsRCFD.mul`.
- Corollary 1 (, `lines 345–351`): `existsRCFD_levels_one`,
  `erratum_levels_one_counterexample`, `ExistsRCFD.blowup`, `ExistsRCFD.blowup_left`.

## Formalization Notes

- Lemma 5 (, `lines 271–272`) omits $t' \le k'$ in its second bullet: refuted
  on `RowColFactorialDesign.table1` at $(t', k') = (2, 1)$ in `erratum_subarrays_counterexample`
  and repaired in `IsRCFD.take_factors` and `ExistsRCFD.mono_degree_strength`.
- `line 345` writes $1 \le k \le t$ instead of $t \le k$ for the `1`-level design
  $I_k(m, n, 1, t)$ (`existsRCFD_levels_one`, refuted at $(k, t) = (1, 2)$ in
  `erratum_levels_one_counterexample`).
-/

public section

namespace Papers.arxiv_2207_02397

open OrthogonalArray Matrix RowColFactorialDesign

/-! ### Subarrays and strength / degree monotonicity -/

namespace RowColFactorialDesign
/-- Projection restricting each cell of `D` to its first `k' ≤ k` coordinates. -/
def takeFactors {R C α : Type*} {k k' : ℕ} (hk' : k' ≤ k)
    (D : R → C → (Fin k → α)) : R → C → (Fin k' → α) :=
  fun i j c' ↦ D i j (Fin.castLE hk' c')

lemma takeFactors_def {R C α : Type*} {k k' : ℕ} (hk' : k' ≤ k) (D : R → C → (Fin k → α)) :
    takeFactors hk' D = fun i j c' ↦ D i j (Fin.castLE hk' c') := by rfl

@[simp, grind =] lemma takeFactors_apply {R C α : Type*} {k k' : ℕ} (hk' : k' ≤ k)
    (D : R → C → (Fin k → α)) (i : R) (j : C) (c' : Fin k') :
    takeFactors hk' D i j c' = D i j (Fin.castLE hk' c') := by rfl
end RowColFactorialDesign

section Subarrays
variable {R C α : Type*} [Fintype R] [Fintype C] [Fintype α] {k k' t t' : ℕ}
  {D : R → C → (Fin k → α)}

/-- Downward monotonicity in strength: `t' ≤ t` preserves `IsRCFD` from `t` to `t'`. -/
theorem IsRCFD.mono_strength (ht' : t' ≤ t) (hD : IsRCFD t D) : IsRCFD t' D :=
  isRCFD_iff.mpr ⟨hD.isRowColFactorialDesign, fun i ↦ (hD.row_oa i).mono ht',
    fun j ↦ (hD.col_oa j).mono ht'⟩

/-- Restricting a full-factorial design `D` to `k' ≤ k` factors preserves full-factorial
balance. -/
theorem IsRowColFactorialDesign.take_factors (hk' : k' ≤ k) (hD : IsRowColFactorialDesign D) :
    IsRowColFactorialDesign (takeFactors hk' D) := by
  classical
  have hpow : 0 < Fintype.card α ^ (k - k') :=
    Nat.pos_of_ne_zero (pow_ne_zero _ hD.card_levels_pos.ne')
  refine isRowColFactorialDesign_iff_exists_pos_forall_cellFiberCount_eq.mpr
    ⟨hD.card_levels_pos, Fintype.card α ^ (k - k') * hD.replicationIndex,
      Nat.mul_pos hpow hD.replicationIndex_pos, fun v' ↦ ?_⟩
  let joinVec : (Fin (k - k') → α) → (Fin k → α) := fun u c ↦
    if hc : c.val < k' then v' ⟨c.val, hc⟩ else u ⟨c.val - k', by omega⟩
  let splitEquiv : {p : R × C // takeFactors hk' D p.1 p.2 = v'} ≃
      (u : Fin (k - k') → α) × {p : R × C // D p.1 p.2 = joinVec u} :=
    { toFun := fun ⟨p, hp⟩ ↦ ⟨fun d ↦ D p.1 p.2 ⟨k' + d.val, by omega⟩, ⟨p, funext fun c ↦ by
        simp only [joinVec]; split_ifs with hc
        · simpa [takeFactors_apply] using congr_fun hp ⟨c.val, hc⟩
        · congr 1; ext; dsimp; omega⟩⟩
      invFun := fun ⟨u, ⟨p, hp⟩⟩ ↦ ⟨p, funext fun c' ↦ by
        have hc := congr_fun hp (Fin.castLE hk' c')
        simpa [takeFactors_apply, joinVec, c'.isLt] using hc⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨u, ⟨p, hp⟩⟩ ↦ by
        have hu : (fun d : Fin (k - k') ↦ D p.1 p.2 ⟨k' + d.val, by omega⟩) = u := by
          ext d
          have hd := congr_fun hp ⟨k' + d.val, by omega⟩
          have hnot : ¬ k' + d.val < k' := by omega
          simpa [joinVec, hnot] using hd
        cases hu; rfl }
  rw [cellFiberCount_def, Nat.card_eq_fintype_card, Fintype.card_congr splitEquiv,
    Fintype.card_sigma]
  have hsum : (∑ u : Fin (k - k') → α, Fintype.card {p : R × C // D p.1 p.2 = joinVec u}) =
      ∑ u : Fin (k - k') → α, cellFiberCount D (joinVec u) :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [cellFiberCount_def, Nat.card_eq_fintype_card]
  rw [hsum]; simp [hD.cellFiberCount_eq_replicationIndex]

/-- Subarray factor projection for `IsRCFD` when `t' ≤ t`, `t' ≤ k'`, and `k' ≤ k`. -/
theorem IsRCFD.take_factors (ht' : t' ≤ t) (htk' : t' ≤ k') (hk' : k' ≤ k) (hD : IsRCFD t D) :
    IsRCFD t' (takeFactors hk' D) :=
  isRCFD_iff.mpr ⟨IsRowColFactorialDesign.take_factors hk' hD.isRowColFactorialDesign,
    fun i ↦ ((hD.row_oa i).mono ht').comp_col (Fin.castLEEmb hk') (by simpa using htk'),
    fun j ↦ ((hD.col_oa j).mono ht').comp_col (Fin.castLEEmb hk') (by simpa using htk')⟩
end Subarrays

/-- Parameter monotonicity of `ExistsRCFD` in strength (`t' ≤ t`). -/
theorem ExistsRCFD.mono_strength {k m n q t t' : ℕ} (ht' : t' ≤ t) (h : ExistsRCFD k m n q t) :
    ExistsRCFD k m n q t' := by
  obtain ⟨D, hD⟩ := existsRCFD_iff.mp h
  exact existsRCFD_iff.mpr ⟨D, IsRCFD.mono_strength ht' hD⟩

/-- Combined degree and strength reduction for `ExistsRCFD` (`t' ≤ t`, `t' ≤ k'`, `k' ≤ k`). -/
theorem ExistsRCFD.mono_degree_strength {k k' m n q t t' : ℕ}
    (ht' : t' ≤ t) (htk' : t' ≤ k') (hk' : k' ≤ k) (h : ExistsRCFD k m n q t) :
    ExistsRCFD k' m n q t' := by
  obtain ⟨D, hD⟩ := existsRCFD_iff.mp h
  exact existsRCFD_iff.mpr ⟨takeFactors hk' D, IsRCFD.take_factors ht' htk' hk' hD⟩

/-- Factor deletion for `ExistsRCFD` at fixed strength `t` (`t ≤ k' ≤ k`). -/
theorem ExistsRCFD.mono_degree {k k' m n q t : ℕ}
    (htk' : t ≤ k') (hk' : k' ≤ k) (h : ExistsRCFD k m n q t) :
    ExistsRCFD k' m n q t :=
  ExistsRCFD.mono_degree_strength le_rfl htk' hk' h

/-- Counterexample to unguarded factor deletion without `t' ≤ k'` on a `9 × 9` ternary design of
type $I_4(9, 9, 3, 2)$ at $t' = 2$ and $k' = 1$. -/
theorem erratum_subarrays_counterexample :
    ∃ (D : Fin 9 → Fin 9 → Fin 4 → Fin 3),
      IsRCFD 2 D ∧ (1 ≤ 2 ∧ 2 ≤ 2) ∧ (1 ≤ 1 ∧ 1 ≤ 4) ∧ ¬ ExistsRCFD 1 9 9 3 2 :=
  ⟨table1, isRCFD_table1, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    fun h ↦ absurd h.le_degree (by decide)⟩

/-! ### Vertical and horizontal gluing and scalar row / column multiples -/

section Glueing
namespace RowColFactorialDesign
@[simp] theorem cellFiberCount_sumElim {R₁ R₂ C α : Type*} [Finite R₁] [Finite R₂] [Finite C]
    {k : ℕ} (D₁ : R₁ → C → (Fin k → α)) (D₂ : R₂ → C → (Fin k → α)) (v : Fin k → α) :
    cellFiberCount (Sum.elim D₁ D₂) v = cellFiberCount D₁ v + cellFiberCount D₂ v := by
  rw [cellFiberCount_def, cellFiberCount_def, cellFiberCount_def, ← Nat.card_sum]
  exact Nat.card_congr
    { toFun := fun ⟨p, hp⟩ ↦ match p with
        | (Sum.inl i₁, j) => Sum.inl ⟨(i₁, j), hp⟩ | (Sum.inr i₂, j) => Sum.inr ⟨(i₂, j), hp⟩
      invFun := Sum.elim (fun ⟨(i₁, j), hp⟩ ↦ ⟨(Sum.inl i₁, j), hp⟩)
        (fun ⟨(i₂, j), hp⟩ ↦ ⟨(Sum.inr i₂, j), hp⟩)
      left_inv := fun ⟨⟨x, _⟩, _⟩ ↦ by cases x <;> rfl
      right_inv := fun x ↦ by rcases x with ⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩ <;> rfl }
end RowColFactorialDesign

section GlueingRCFD
variable {R R₁ R₂ C C₁ C₂ α : Type*} [Fintype R] [Fintype R₁] [Fintype R₂] [Fintype C]
  [Fintype C₁] [Fintype C₂] [Fintype α] {k t : ℕ}

/-- Vertical concatenation of two row-column full-factorial designs on `R₁ ⊕ R₂`. -/
theorem IsRowColFactorialDesign.sumRows {D₁ : R₁ → C → (Fin k → α)} {D₂ : R₂ → C → (Fin k → α)}
    (h₁ : IsRowColFactorialDesign D₁) (h₂ : IsRowColFactorialDesign D₂) :
    IsRowColFactorialDesign (Sum.elim D₁ D₂) :=
  isRowColFactorialDesign_iff.mpr
    ⟨by rw [Fintype.card_sum]; exact Nat.add_pos_left h₁.card_rows_pos _,
      h₁.card_cols_pos, h₁.card_levels_pos, fun v ↦ by
        rw [cellFiberCount_sumElim, add_mul, h₁.cellFiberCount_mul_pow,
          h₂.cellFiberCount_mul_pow, Fintype.card_sum, add_mul]⟩

/-- Vertical gluing (`Sum.elim D₁ D₂ : R₁ ⊕ R₂ → C → Fin k → α`) preserves `IsRCFD t`. -/
theorem IsRCFD.sumRows {D₁ : R₁ → C → (Fin k → α)} {D₂ : R₂ → C → (Fin k → α)}
    (h₁ : IsRCFD t D₁) (h₂ : IsRCFD t D₂) : IsRCFD t (Sum.elim D₁ D₂) :=
  isRCFD_iff.mpr
    ⟨IsRowColFactorialDesign.sumRows h₁.isRowColFactorialDesign h₂.isRowColFactorialDesign,
      fun r ↦ by rcases r with i₁ | i₂; exacts [h₁.row_oa i₁, h₂.row_oa i₂],
      fun j ↦ by
        have hcol : (fun r ↦ Sum.elim D₁ D₂ r j) =
            Sum.elim (fun i₁ ↦ D₁ i₁ j) (fun i₂ ↦ D₂ i₂ j) := funext fun r ↦ by cases r <;> rfl
        rw [hcol]; exact (h₁.col_oa j).sumElim (h₂.col_oa j)⟩

/-- Horizontal gluing (`fun i ↦ Sum.elim (D₁ i) (D₂ i) : R → C₁ ⊕ C₂ → Fin k → α`) preserves
`IsRCFD t`. -/
theorem IsRCFD.sumCols {D₁ : R → C₁ → (Fin k → α)} {D₂ : R → C₂ → (Fin k → α)}
    (h₁ : IsRCFD t D₁) (h₂ : IsRCFD t D₂) : IsRCFD t (fun i ↦ Sum.elim (D₁ i) (D₂ i)) := by
  have htr : (fun i ↦ Sum.elim (D₁ i) (D₂ i)) = rcfdTranspose
      (Sum.elim (rcfdTranspose D₁) (rcfdTranspose D₂)) := by
    ext i c; rcases c with c₁ | c₂ <;> simp
  rw [htr]; exact (IsRCFD.sumRows h₁.transpose h₂.transpose).transpose
end GlueingRCFD

/-- Adding row counts: $I_k(m, n, q, t)$ and $I_k(m', n, q, t)$ yield $I_k(m + m', n, q, t)$. -/
theorem ExistsRCFD.add_rows {k m m' n q t : ℕ}
    (h₁ : ExistsRCFD k m n q t) (h₂ : ExistsRCFD k m' n q t) : ExistsRCFD k (m + m') n q t := by
  obtain ⟨D₁, hD₁⟩ := existsRCFD_iff.mp h₁; obtain ⟨D₂, hD₂⟩ := existsRCFD_iff.mp h₂
  exact (IsRCFD.sumRows hD₁ hD₂).existsRCFD_of_card_eq (by simp) (by simp) (by simp)

/-- Adding column counts: $I_k(m, n, q, t)$ and $I_k(m, n', q, t)$ yield
$I_k(m, n + n', q, t)$. -/
theorem ExistsRCFD.add_cols {k m n n' q t : ℕ}
    (h₁ : ExistsRCFD k m n q t) (h₂ : ExistsRCFD k m n' q t) : ExistsRCFD k m (n + n') q t :=
  (ExistsRCFD.add_rows h₁.symm h₂.symm).symm

/-- Iterated vertical gluing: for `1 ≤ c`, $I_k(m, n, q, t)$ yields $I_k(c \cdot m, n, q, t)$. -/
theorem ExistsRCFD.mul_rows {k m n q t c : ℕ} (hc : 1 ≤ c) (h : ExistsRCFD k m n q t) :
    ExistsRCFD k (c * m) n q t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc; clear hc
  induction d with
  | zero => simpa using h
  | succ d ih =>
    have hmul : (1 + (d + 1)) * m = (1 + d) * m + m := by ring
    rw [hmul]; exact ExistsRCFD.add_rows ih h

/-- Right-multiplied vertical gluing: for `1 ≤ c`, $I_k(m, n, q, t)$ yields
$I_k(m \cdot c, n, q, t)$. -/
theorem ExistsRCFD.mul_rows_right {k m n q t c : ℕ} (hc : 1 ≤ c) (h : ExistsRCFD k m n q t) :
    ExistsRCFD k (m * c) n q t :=
  mul_comm c m ▸ ExistsRCFD.mul_rows hc h

/-- Iterated horizontal gluing: for `1 ≤ c`, $I_k(m, n, q, t)$ yields $I_k(m, c \cdot n, q, t)$. -/
theorem ExistsRCFD.mul_cols {k m n q t c : ℕ} (hc : 1 ≤ c) (h : ExistsRCFD k m n q t) :
    ExistsRCFD k m (c * n) q t :=
  (ExistsRCFD.mul_rows hc h.symm).symm

/-- Right-multiplied horizontal gluing: for `1 ≤ c`, $I_k(m, n, q, t)$ yields
$I_k(m, n \cdot c, q, t)$. -/
theorem ExistsRCFD.mul_cols_right {k m n q t c : ℕ} (hc : 1 ≤ c) (h : ExistsRCFD k m n q t) :
    ExistsRCFD k m (n * c) q t :=
  mul_comm c n ▸ ExistsRCFD.mul_cols hc h
end Glueing

/-! ### Kronecker products and `1`-level blowups -/

section KroneckerAndBlowup
namespace RowColFactorialDesign
section KronDef
variable {R₁ R₂ C₁ C₂ α₁ α₂ : Type*} {k : ℕ}

/-- Kronecker product `kronProd D₁ D₂ : (R₁ × R₂) → (C₁ × C₂) → (Fin k → α₁ × α₂)`. -/
def kronProd (D₁ : R₁ → C₁ → (Fin k → α₁)) (D₂ : R₂ → C₂ → (Fin k → α₂)) :
    (R₁ × R₂) → (C₁ × C₂) → (Fin k → α₁ × α₂) := fun i j c ↦ (D₁ i.1 j.1 c, D₂ i.2 j.2 c)

lemma kronProd_def (D₁ : R₁ → C₁ → (Fin k → α₁)) (D₂ : R₂ → C₂ → (Fin k → α₂)) :
    kronProd D₁ D₂ = fun i j c ↦ (D₁ i.1 j.1 c, D₂ i.2 j.2 c) := by rfl

@[simp, grind =] lemma kronProd_apply (D₁ : R₁ → C₁ → (Fin k → α₁)) (D₂ : R₂ → C₂ → (Fin k → α₂))
    (i : R₁ × R₂) (j : C₁ × C₂) (c : Fin k) :
    kronProd D₁ D₂ i j c = (D₁ i.1 j.1 c, D₂ i.2 j.2 c) := by rfl

@[simp] theorem cellFiberCount_kronProd
    (D₁ : R₁ → C₁ → (Fin k → α₁)) (D₂ : R₂ → C₂ → (Fin k → α₂)) (v : Fin k → α₁ × α₂) :
    cellFiberCount (kronProd D₁ D₂) v =
      cellFiberCount D₁ (Prod.fst ∘ v) * cellFiberCount D₂ (Prod.snd ∘ v) := by
  rw [cellFiberCount_def, cellFiberCount_def, cellFiberCount_def, ← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun ⟨⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩, hv⟩ ↦
        (⟨(i₁, j₁), funext fun c ↦ congrArg Prod.fst (congr_fun hv c)⟩,
         ⟨(i₂, j₂), funext fun c ↦ congrArg Prod.snd (congr_fun hv c)⟩)
      invFun := fun ⟨⟨⟨i₁, j₁⟩, h₁⟩, ⟨⟨i₂, j₂⟩, h₂⟩⟩ ↦
        ⟨((i₁, i₂), (j₁, j₂)), funext fun c ↦ Prod.ext (congr_fun h₁ c) (congr_fun h₂ c)⟩
      left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, _⟩⟩ ↦ rfl }
end KronDef
end RowColFactorialDesign

section KronRCFD
variable {R₁ R₂ C₁ C₂ α₁ α₂ : Type*} [Fintype R₁] [Fintype R₂] [Fintype C₁] [Fintype C₂]
  [Fintype α₁] [Fintype α₂] {k t : ℕ}
  {D₁ : R₁ → C₁ → (Fin k → α₁)} {D₂ : R₂ → C₂ → (Fin k → α₂)}

/-- Kronecker product closure for `IsRowColFactorialDesign`. -/
theorem IsRowColFactorialDesign.kronProd
    (h₁ : IsRowColFactorialDesign D₁) (h₂ : IsRowColFactorialDesign D₂) :
    IsRowColFactorialDesign (RowColFactorialDesign.kronProd D₁ D₂) := by
  refine isRowColFactorialDesign_iff.mpr
    ⟨by rw [Fintype.card_prod]; exact Nat.mul_pos h₁.card_rows_pos h₂.card_rows_pos,
      by rw [Fintype.card_prod]; exact Nat.mul_pos h₁.card_cols_pos h₂.card_cols_pos,
      by rw [Fintype.card_prod]; exact Nat.mul_pos h₁.card_levels_pos h₂.card_levels_pos,
      fun v ↦ ?_⟩
  rw [cellFiberCount_kronProd, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, mul_pow]
  calc
    cellFiberCount D₁ (Prod.fst ∘ v) * cellFiberCount D₂ (Prod.snd ∘ v) *
        (Fintype.card α₁ ^ k * Fintype.card α₂ ^ k)
      = (cellFiberCount D₁ (Prod.fst ∘ v) * Fintype.card α₁ ^ k) *
          (cellFiberCount D₂ (Prod.snd ∘ v) * Fintype.card α₂ ^ k) := by ring
    _ = (Fintype.card R₁ * Fintype.card C₁) * (Fintype.card R₂ * Fintype.card C₂) := by
        rw [h₁.cellFiberCount_mul_pow, h₂.cellFiberCount_mul_pow]
    _ = Fintype.card R₁ * Fintype.card R₂ * (Fintype.card C₁ * Fintype.card C₂) := by ring

/-- Kronecker product closure for `IsRCFD t`. -/
theorem IsRCFD.kronProd (h₁ : IsRCFD t D₁) (h₂ : IsRCFD t D₂) :
    IsRCFD t (RowColFactorialDesign.kronProd D₁ D₂) :=
  isRCFD_iff.mpr
    ⟨IsRowColFactorialDesign.kronProd h₁.isRowColFactorialDesign h₂.isRowColFactorialDesign,
      fun i ↦ (h₁.row_oa i.1).bushProd (h₂.row_oa i.2),
      fun j ↦ (h₁.col_oa j.1).bushProd (h₂.col_oa j.2)⟩
end KronRCFD

/-- Kronecker product parameter multiplication for `ExistsRCFD`. -/
theorem ExistsRCFD.mul {k m n q m' n' q' t : ℕ}
    (h₁ : ExistsRCFD k m n q t) (h₂ : ExistsRCFD k m' n' q' t) :
    ExistsRCFD k (m * m') (n * n') (q * q') t := by
  obtain ⟨D₁, hD₁⟩ := existsRCFD_iff.mp h₁; obtain ⟨D₂, hD₂⟩ := existsRCFD_iff.mp h₂
  exact (IsRCFD.kronProd hD₁ hD₂).existsRCFD_of_card_eq (by simp) (by simp) (by simp)

/-- Trivial `1`-level design: whenever `1 ≤ m`, `1 ≤ n`, and `t ≤ k`, $I_k(m, n, 1, t)$ exists. -/
theorem existsRCFD_levels_one {k m n t : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (htk : t ≤ k) :
    ExistsRCFD k m n 1 t := by
  have hM : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hN : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  refine existsRCFD_iff.mpr ⟨fun _ _ _ ↦ 0, isRCFD_iff.mpr
    ⟨isRowColFactorialDesign_iff.mpr ⟨by simp; omega, by simp; omega, by decide, fun v ↦ ?_⟩,
      fun _ ↦ isStrengthOA_of_unique _ (by simpa using htk),
      fun _ ↦ isStrengthOA_of_unique _ (by simpa using htk)⟩⟩
  rw [cellFiberCount_eq_card_filter,
    Finset.filter_true_of_mem fun _ _ ↦ funext fun _ ↦ Subsingleton.elim _ _]
  simp

/-- Counterexample refuting `main.tex` `line 345`, which states that $I_k(m, n, 1, t)$ exists
for any $1 \le k \le t$: at $k = 1$, $t = 2$, $1 \le k \le t$ holds yet `¬ ExistsRCFD 1 1 1 1 2`. -/
theorem erratum_levels_one_counterexample :
    1 ≤ 1 ∧ 1 ≤ 2 ∧ ¬ ExistsRCFD 1 1 1 1 2 :=
  ⟨le_rfl, by decide, fun h ↦ absurd h.le_degree (by decide)⟩

/-- Blowup closure: $I_k(m, n, q, t)$ implies $I_k(m m', n n', q, t)$ for `1 ≤ m'`, `1 ≤ n'`. -/
theorem ExistsRCFD.blowup {k m n m' n' q t : ℕ} (hm' : 1 ≤ m') (hn' : 1 ≤ n')
    (h : ExistsRCFD k m n q t) : ExistsRCFD k (m * m') (n * n') q t := by
  simpa using ExistsRCFD.mul h (existsRCFD_levels_one hm' hn' h.le_degree)

/-- Left-multiplied blowup: $I_k(m, n, q, t)$ implies $I_k(m' m, n' n, q, t)$ for
`1 ≤ m', n'`. -/
theorem ExistsRCFD.blowup_left {k m n m' n' q t : ℕ} (hm' : 1 ≤ m') (hn' : 1 ≤ n')
    (h : ExistsRCFD k m n q t) : ExistsRCFD k (m' * m) (n' * n) q t :=
  mul_comm m m' ▸ mul_comm n n' ▸ ExistsRCFD.blowup hm' hn' h
end KroneckerAndBlowup

end Papers.arxiv_2207_02397
