module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauri Hella, Miikka Vilander, "Defining
   long words succinctly in FO and MSO", arXiv:2202.10180 (v1),
   https://arxiv.org/abs/2202.10180. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2202_10180.UpperBounds.RankBounds

/-!
# MSO Quantifier Simplification and Size-to-Rank Upper Bounds

This module formalizes the monadic second-order parts of **Lemma 1** (`\label{2n-lemma}`, together
with the odd-size reduction $\mathrm{MSO}[2m+1] \le \MSO_m$ for $m \ne 1$) and **Corollary 2**
(`\label{sizeNL}`) from Section 3.1 of Lauri Hella and Miikka Vilander, *Defining long words
succinctly in FO and MSO* (`arXiv:2202.10180v1`).

## Main declarations

- `Papers.«arxiv-2202.10180».exists_equiv_msorankFragment_of_msoFragment`,
  `Papers.«arxiv-2202.10180».exists_equiv_msorankFragment_of_msoFragment_odd`
- `Papers.«arxiv-2202.10180».defNumMSO_msoFragment_two_mul_le`,
  `Papers.«arxiv-2202.10180».lsNumMSO_msoFragment_two_mul_le`,
  `Papers.«arxiv-2202.10180».hanfNumMSO_msoFragment_two_mul_le`

## Source correspondence

- `singlewords.tex` (`arXiv:2202.10180v1`):
  - Section 3.1 (`\label{2n-lemma}`, `\label{sizeNL}`): Lemma 1 (MSO part) and Corollary 2 (MSO
    part).
-/

public section

namespace Papers.arxiv_2202_10180

/-! ### Free-Variable Occurrence and Variable Dropping in MSO -/

private def hasFreeSO : ∀ {r s : ℕ}, Fin r → MSOFormula r s → Bool
  | _, _, V, .mem X _ => decide (X = V)
  | _, _, _, .eq _ _ | _, _, _, .lt _ _ | _, _, _, .predL _ | _, _, _, .predR _
  | _, _, _, .top | _, _, _, .bot => false
  | _, _, V, .not φ => hasFreeSO V φ
  | _, _, V, .and φ ψ | _, _, V, .or φ ψ | _, _, V, .imp φ ψ => hasFreeSO V φ || hasFreeSO V ψ
  | _, _, V, .exFO φ | _, _, V, .allFO φ => hasFreeSO V φ
  | _, _, V, .exSO φ | _, _, V, .allSO φ => hasFreeSO V.castSucc φ

private def hasFreeFO : ∀ {r s : ℕ}, Fin s → MSOFormula r s → Bool
  | _, _, v, .eq i j | _, _, v, .lt i j => decide (i = v) || decide (j = v)
  | _, _, v, .predL i | _, _, v, .predR i | _, _, v, .mem _ i => decide (i = v)
  | _, _, _, .top | _, _, _, .bot => false
  | _, _, v, .not φ => hasFreeFO v φ
  | _, _, v, .and φ ψ | _, _, v, .or φ ψ | _, _, v, .imp φ ψ => hasFreeFO v φ || hasFreeFO v ψ
  | _, _, v, .exFO φ | _, _, v, .allFO φ => hasFreeFO v.castSucc φ
  | _, _, v, .exSO φ | _, _, v, .allSO φ => hasFreeFO v φ

private def predAboveMSO {n : ℕ} (idx i : Fin (n + 1)) (hne : i ≠ idx) : Fin n :=
  if h : i.val < idx.val then ⟨i.val, by have := idx.isLt; omega⟩
  else ⟨i.val - 1, by have : i.val ≠ idx.val := fun h' ↦ hne (Fin.ext h'); have := i.isLt; omega⟩

private theorem succAbove_predAboveMSO {n : ℕ} (idx i : Fin (n + 1)) (hne : i ≠ idx) :
    idx.succAbove (predAboveMSO idx i hne) = i := by
  ext; simp only [Fin.succAbove, predAboveMSO]
  split_ifs with h1 h2 h3
  · simp
  · simp only [Fin.lt_def, Fin.val_castSucc] at h2; omega
  · simp only [Fin.lt_def, Fin.val_castSucc] at h3
    have : i.val ≠ idx.val := fun h ↦ hne (Fin.ext h); omega
  · simp only [Fin.val_succ]
    have : i.val ≠ idx.val := fun h ↦ hne (Fin.ext h); omega

private theorem predAboveMSO_castSucc_last (n : ℕ) (idx : Fin (n + 1)) :
    predAboveMSO idx.castSucc (Fin.last (n + 1)) (Fin.castSucc_ne_last idx).symm = Fin.last n := by
  ext; simp only [predAboveMSO, Fin.val_last, Fin.val_castSucc]
  split_ifs with hlt <;> [omega; simp]

private def dropVarSOMSO :
    ∀ {r s : ℕ} (idx : Fin (r + 1)) (φ : MSOFormula (r + 1) s),
      hasFreeSO idx φ = false → MSOFormula r s
  | _, _, _, .eq i j, _ => .eq i j
  | _, _, _, .lt i j, _ => .lt i j
  | _, _, _, .predL i, _ => .predL i
  | _, _, _, .predR i, _ => .predR i
  | _, _, idx, .mem X i, h =>
    .mem (predAboveMSO idx X (by simpa [hasFreeSO, decide_eq_false_iff_not] using h)) i
  | _, _, _, .top, _ => .top
  | _, _, _, .bot, _ => .bot
  | _, _, idx, .not φ, h => .not (dropVarSOMSO idx φ h)
  | _, _, idx, .and φ ψ, h =>
    have h' : hasFreeSO idx φ = false ∧ hasFreeSO idx ψ = false := by
      simpa [hasFreeSO, Bool.or_eq_false_iff] using h
    .and (dropVarSOMSO idx φ h'.1) (dropVarSOMSO idx ψ h'.2)
  | _, _, idx, .or φ ψ, h =>
    have h' : hasFreeSO idx φ = false ∧ hasFreeSO idx ψ = false := by
      simpa [hasFreeSO, Bool.or_eq_false_iff] using h
    .or (dropVarSOMSO idx φ h'.1) (dropVarSOMSO idx ψ h'.2)
  | _, _, idx, .imp φ ψ, h =>
    have h' : hasFreeSO idx φ = false ∧ hasFreeSO idx ψ = false := by
      simpa [hasFreeSO, Bool.or_eq_false_iff] using h
    .imp (dropVarSOMSO idx φ h'.1) (dropVarSOMSO idx ψ h'.2)
  | _, _, idx, .exFO φ, h => .exFO (dropVarSOMSO idx φ h)
  | _, _, idx, .allFO φ, h => .allFO (dropVarSOMSO idx φ h)
  | _, _, idx, .exSO φ, h => .exSO (dropVarSOMSO idx.castSucc φ h)
  | _, _, idx, .allSO φ, h => .allSO (dropVarSOMSO idx.castSucc φ h)

private def dropVarFOMSO :
    ∀ {r s : ℕ} (idx : Fin (s + 1)) (φ : MSOFormula r (s + 1)),
      hasFreeFO idx φ = false → MSOFormula r s
  | _, _, idx, .eq i j, h =>
    have h' : i ≠ idx ∧ j ≠ idx := by
      simpa [hasFreeFO, Bool.or_eq_false_iff, decide_eq_false_iff_not] using h
    .eq (predAboveMSO idx i h'.1) (predAboveMSO idx j h'.2)
  | _, _, idx, .lt i j, h =>
    have h' : i ≠ idx ∧ j ≠ idx := by
      simpa [hasFreeFO, Bool.or_eq_false_iff, decide_eq_false_iff_not] using h
    .lt (predAboveMSO idx i h'.1) (predAboveMSO idx j h'.2)
  | _, _, idx, .predL i, h =>
    .predL (predAboveMSO idx i (by simpa [hasFreeFO, decide_eq_false_iff_not] using h))
  | _, _, idx, .predR i, h =>
    .predR (predAboveMSO idx i (by simpa [hasFreeFO, decide_eq_false_iff_not] using h))
  | _, _, idx, .mem X i, h =>
    .mem X (predAboveMSO idx i (by simpa [hasFreeFO, decide_eq_false_iff_not] using h))
  | _, _, _, .top, _ => .top
  | _, _, _, .bot, _ => .bot
  | _, _, idx, .not φ, h => .not (dropVarFOMSO idx φ h)
  | _, _, idx, .and φ ψ, h =>
    have h' : hasFreeFO idx φ = false ∧ hasFreeFO idx ψ = false := by
      simpa [hasFreeFO, Bool.or_eq_false_iff] using h
    .and (dropVarFOMSO idx φ h'.1) (dropVarFOMSO idx ψ h'.2)
  | _, _, idx, .or φ ψ, h =>
    have h' : hasFreeFO idx φ = false ∧ hasFreeFO idx ψ = false := by
      simpa [hasFreeFO, Bool.or_eq_false_iff] using h
    .or (dropVarFOMSO idx φ h'.1) (dropVarFOMSO idx ψ h'.2)
  | _, _, idx, .imp φ ψ, h =>
    have h' : hasFreeFO idx φ = false ∧ hasFreeFO idx ψ = false := by
      simpa [hasFreeFO, Bool.or_eq_false_iff] using h
    .imp (dropVarFOMSO idx φ h'.1) (dropVarFOMSO idx ψ h'.2)
  | _, _, idx, .exFO φ, h => .exFO (dropVarFOMSO idx.castSucc φ h)
  | _, _, idx, .allFO φ, h => .allFO (dropVarFOMSO idx.castSucc φ h)
  | _, _, idx, .exSO φ, h => .exSO (dropVarFOMSO idx φ h)
  | _, _, idx, .allSO φ, h => .allSO (dropVarFOMSO idx φ h)

private def insertVarSOMSO : ∀ {r s : ℕ}, Fin (r + 1) → MSOFormula r s → MSOFormula (r + 1) s
  | _, _, _, .eq i j => .eq i j
  | _, _, _, .lt i j => .lt i j
  | _, _, _, .predL i => .predL i
  | _, _, _, .predR i => .predR i
  | _, _, idx, .mem X i => .mem (idx.succAbove X) i
  | _, _, _, .top => .top
  | _, _, _, .bot => .bot
  | _, _, idx, .not φ => .not (insertVarSOMSO idx φ)
  | _, _, idx, .and φ ψ => .and (insertVarSOMSO idx φ) (insertVarSOMSO idx ψ)
  | _, _, idx, .or φ ψ => .or (insertVarSOMSO idx φ) (insertVarSOMSO idx ψ)
  | _, _, idx, .imp φ ψ => .imp (insertVarSOMSO idx φ) (insertVarSOMSO idx ψ)
  | _, _, idx, .exFO φ => .exFO (insertVarSOMSO idx φ)
  | _, _, idx, .allFO φ => .allFO (insertVarSOMSO idx φ)
  | _, _, idx, .exSO φ => .exSO (insertVarSOMSO idx.castSucc φ)
  | _, _, idx, .allSO φ => .allSO (insertVarSOMSO idx.castSucc φ)

private def insertVarFOMSO2 : ∀ {r s : ℕ}, Fin (s + 1) → MSOFormula r s → MSOFormula r (s + 1)
  | _, _, idx, .eq i j => .eq (idx.succAbove i) (idx.succAbove j)
  | _, _, idx, .lt i j => .lt (idx.succAbove i) (idx.succAbove j)
  | _, _, idx, .predL i => .predL (idx.succAbove i)
  | _, _, idx, .predR i => .predR (idx.succAbove i)
  | _, _, idx, .mem X i => .mem X (idx.succAbove i)
  | _, _, _, .top => .top
  | _, _, _, .bot => .bot
  | _, _, idx, .not φ => .not (insertVarFOMSO2 idx φ)
  | _, _, idx, .and φ ψ => .and (insertVarFOMSO2 idx φ) (insertVarFOMSO2 idx ψ)
  | _, _, idx, .or φ ψ => .or (insertVarFOMSO2 idx φ) (insertVarFOMSO2 idx ψ)
  | _, _, idx, .imp φ ψ => .imp (insertVarFOMSO2 idx φ) (insertVarFOMSO2 idx ψ)
  | _, _, idx, .exFO φ => .exFO (insertVarFOMSO2 idx.castSucc φ)
  | _, _, idx, .allFO φ => .allFO (insertVarFOMSO2 idx.castSucc φ)
  | _, _, idx, .exSO φ => .exSO (insertVarFOMSO2 idx φ)
  | _, _, idx, .allSO φ => .allSO (insertVarFOMSO2 idx φ)

private theorem size_insertVarSOMSO :
    ∀ {r s : ℕ} (idx : Fin (r + 1)) (φ : MSOFormula r s), (insertVarSOMSO idx φ).size = φ.size
  | _, _, _, .eq _ _ | _, _, _, .lt _ _ | _, _, _, .predL _ | _, _, _, .predR _
  | _, _, _, .mem _ _ | _, _, _, .top | _, _, _, .bot => rfl
  | _, _, idx, .not φ | _, _, idx, .exFO φ | _, _, idx, .allFO φ => by
    simp [insertVarSOMSO, MSOFormula.size, size_insertVarSOMSO idx φ]
  | _, _, idx, .and φ ψ | _, _, idx, .or φ ψ | _, _, idx, .imp φ ψ => by
    simp [insertVarSOMSO, MSOFormula.size, size_insertVarSOMSO idx φ, size_insertVarSOMSO idx ψ]
  | _, _, idx, .exSO φ | _, _, idx, .allSO φ => by
    simp [insertVarSOMSO, MSOFormula.size, size_insertVarSOMSO idx.castSucc φ]

private theorem size_insertVarFOMSO2 :
    ∀ {r s : ℕ} (idx : Fin (s + 1)) (φ : MSOFormula r s), (insertVarFOMSO2 idx φ).size = φ.size
  | _, _, _, .eq _ _ | _, _, _, .lt _ _ | _, _, _, .predL _ | _, _, _, .predR _
  | _, _, _, .mem _ _ | _, _, _, .top | _, _, _, .bot => rfl
  | _, _, idx, .not φ | _, _, idx, .exSO φ | _, _, idx, .allSO φ => by
    simp [insertVarFOMSO2, MSOFormula.size, size_insertVarFOMSO2 idx φ]
  | _, _, idx, .and φ ψ | _, _, idx, .or φ ψ | _, _, idx, .imp φ ψ => by
    simp [insertVarFOMSO2, MSOFormula.size, size_insertVarFOMSO2 idx φ, size_insertVarFOMSO2 idx ψ]
  | _, _, idx, .exFO φ | _, _, idx, .allFO φ => by
    simp [insertVarFOMSO2, MSOFormula.size, size_insertVarFOMSO2 idx.castSucc φ]

private theorem insertNth_snoc_castSucc3 {α : Type*} {n : ℕ} (idx : Fin (n + 1))
    (xs : Fin n → α) (x y : α) :
    Fin.snoc (α := fun _ ↦ α) (Fin.insertNth idx x xs) y =
      Fin.insertNth idx.castSucc x (Fin.snoc xs y) := by
  ext i; refine Fin.lastCases (by simp) (fun j ↦ ?_) i; rw [Fin.snoc_castSucc]
  rcases lt_trichotomy j idx with hlt | rfl | hgt
  · have h1 : j.castSucc < idx.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hlt
    have hjs : j.val < n := Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ idx.isLt)
    simp only [Fin.insertNth_apply_below hlt, Fin.insertNth_apply_below h1, eq_rec_constant]
    rw [← Fin.castSucc_castLT (j.castSucc.castPred _) hjs, Fin.snoc_castSucc]
    exact congrArg xs (Fin.ext rfl)
  · simp
  · have h1 : idx.castSucc < j.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hgt
    have hjs : j.val - 1 < n := by omega
    simp only [Fin.insertNth_apply_above hgt, Fin.insertNth_apply_above h1, eq_rec_constant]
    rw [← Fin.castSucc_castLT (j.castSucc.pred _) hjs, Fin.snoc_castSucc]
    exact congrArg xs (Fin.ext rfl)

private theorem eval_insertVarSOMSO (w : Word) :
    ∀ {r s : ℕ} (idx : Fin (r + 1)) (φ : MSOFormula r s) (Xs : Fin r → Set (Fin w.len))
      (X : Set (Fin w.len)) (xs : Fin s → Fin w.len),
      (insertVarSOMSO idx φ).Eval w (Fin.insertNth idx X Xs) xs ↔ φ.Eval w Xs xs
  | _, _, _, .eq _ _, _, _, _ | _, _, _, .lt _ _, _, _, _ | _, _, _, .predL _, _, _, _
  | _, _, _, .predR _, _, _, _ | _, _, _, .top, _, _, _ | _, _, _, .bot, _, _, _ => Iff.rfl
  | _, _, idx, .mem Y i, Xs, X, xs => by
    simp only [insertVarSOMSO, MSOFormula.Eval, Fin.insertNth_apply_succAbove]
  | _, _, idx, .not φ, Xs, X, xs => not_congr (eval_insertVarSOMSO w idx φ Xs X xs)
  | _, _, idx, .and φ ψ, Xs, X, xs =>
    and_congr (eval_insertVarSOMSO w idx φ Xs X xs) (eval_insertVarSOMSO w idx ψ Xs X xs)
  | _, _, idx, .or φ ψ, Xs, X, xs =>
    or_congr (eval_insertVarSOMSO w idx φ Xs X xs) (eval_insertVarSOMSO w idx ψ Xs X xs)
  | _, _, idx, .imp φ ψ, Xs, X, xs =>
    imp_congr (eval_insertVarSOMSO w idx φ Xs X xs) (eval_insertVarSOMSO w idx ψ Xs X xs)
  | _, _, idx, .exFO φ, Xs, X, xs =>
    exists_congr fun y ↦ eval_insertVarSOMSO w idx φ Xs X (Fin.snoc xs y)
  | _, _, idx, .allFO φ, Xs, X, xs =>
    forall_congr' fun y ↦ eval_insertVarSOMSO w idx φ Xs X (Fin.snoc xs y)
  | _, _, idx, .exSO φ, Xs, X, xs => by
    simp only [insertVarSOMSO, MSOFormula.Eval]
    exact exists_congr fun Y ↦ by
      rw [insertNth_snoc_castSucc3]; exact eval_insertVarSOMSO w idx.castSucc φ (Fin.snoc Xs Y) X xs
  | _, _, idx, .allSO φ, Xs, X, xs => by
    simp only [insertVarSOMSO, MSOFormula.Eval]
    exact forall_congr' fun Y ↦ by
      rw [insertNth_snoc_castSucc3]; exact eval_insertVarSOMSO w idx.castSucc φ (Fin.snoc Xs Y) X xs

private theorem eval_insertVarFOMSO2 (w : Word) :
    ∀ {r s : ℕ} (idx : Fin (s + 1)) (φ : MSOFormula r s) (Xs : Fin r → Set (Fin w.len))
      (xs : Fin s → Fin w.len) (x : Fin w.len),
      (insertVarFOMSO2 idx φ).Eval w Xs (Fin.insertNth idx x xs) ↔ φ.Eval w Xs xs
  | _, _, idx, .eq i j, _, xs, x => by
    simp only [insertVarFOMSO2, MSOFormula.Eval, Fin.insertNth_apply_succAbove]
  | _, _, idx, .lt i j, _, xs, x => by
    simp only [insertVarFOMSO2, MSOFormula.Eval, Fin.insertNth_apply_succAbove]
  | _, _, idx, .predL i, _, xs, x => by
    simp only [insertVarFOMSO2, MSOFormula.Eval, Fin.insertNth_apply_succAbove]
  | _, _, idx, .predR i, _, xs, x => by
    simp only [insertVarFOMSO2, MSOFormula.Eval, Fin.insertNth_apply_succAbove]
  | _, _, idx, .mem X i, Xs, xs, x => by
    simp only [insertVarFOMSO2, MSOFormula.Eval, Fin.insertNth_apply_succAbove]
  | _, _, _, .top, _, _, _ | _, _, _, .bot, _, _, _ => Iff.rfl
  | _, _, idx, .not φ, Xs, xs, x => not_congr (eval_insertVarFOMSO2 w idx φ Xs xs x)
  | _, _, idx, .and φ ψ, Xs, xs, x =>
    and_congr (eval_insertVarFOMSO2 w idx φ Xs xs x) (eval_insertVarFOMSO2 w idx ψ Xs xs x)
  | _, _, idx, .or φ ψ, Xs, xs, x =>
    or_congr (eval_insertVarFOMSO2 w idx φ Xs xs x) (eval_insertVarFOMSO2 w idx ψ Xs xs x)
  | _, _, idx, .imp φ ψ, Xs, xs, x =>
    imp_congr (eval_insertVarFOMSO2 w idx φ Xs xs x) (eval_insertVarFOMSO2 w idx ψ Xs xs x)
  | _, _, idx, .exFO φ, Xs, xs, x => by
    simp only [insertVarFOMSO2, MSOFormula.Eval]
    exact exists_congr fun y ↦ by
      rw [insertNth_snoc_castSucc3]
      exact eval_insertVarFOMSO2 w idx.castSucc φ Xs (Fin.snoc xs y) x
  | _, _, idx, .allFO φ, Xs, xs, x => by
    simp only [insertVarFOMSO2, MSOFormula.Eval]
    exact forall_congr' fun y ↦ by
      rw [insertNth_snoc_castSucc3]
      exact eval_insertVarFOMSO2 w idx.castSucc φ Xs (Fin.snoc xs y) x
  | _, _, idx, .exSO φ, Xs, xs, x =>
    exists_congr fun X ↦ eval_insertVarFOMSO2 w idx φ (Fin.snoc Xs X) xs x
  | _, _, idx, .allSO φ, Xs, xs, x =>
    forall_congr' fun X ↦ eval_insertVarFOMSO2 w idx φ (Fin.snoc Xs X) xs x

private theorem insertVarSOMSO_dropVarSOMSO :
    ∀ {r s : ℕ} (idx : Fin (r + 1)) (φ : MSOFormula (r + 1) s)
      (h : hasFreeSO idx φ = false), insertVarSOMSO idx (dropVarSOMSO idx φ h) = φ
  | _, _, _, .eq _ _, _ | _, _, _, .lt _ _, _ | _, _, _, .predL _, _
  | _, _, _, .predR _, _ | _, _, _, .top, _ | _, _, _, .bot, _ => by
    simp only [dropVarSOMSO, insertVarSOMSO]
  | _, _, idx, .mem X i, h => by
    simp only [dropVarSOMSO, insertVarSOMSO, succAbove_predAboveMSO]
  | _, _, idx, .not φ, h => by
    simp only [dropVarSOMSO, insertVarSOMSO, insertVarSOMSO_dropVarSOMSO idx φ h]
  | _, _, idx, .and φ ψ, h | _, _, idx, .or φ ψ, h | _, _, idx, .imp φ ψ, h => by
    simp only [dropVarSOMSO, insertVarSOMSO,
      insertVarSOMSO_dropVarSOMSO idx φ, insertVarSOMSO_dropVarSOMSO idx ψ]
  | _, _, idx, .exFO φ, h | _, _, idx, .allFO φ, h => by
    simp only [dropVarSOMSO, insertVarSOMSO, insertVarSOMSO_dropVarSOMSO idx φ h]
  | _, _, idx, .exSO φ, h | _, _, idx, .allSO φ, h => by
    simp only [dropVarSOMSO, insertVarSOMSO, insertVarSOMSO_dropVarSOMSO idx.castSucc φ h]
termination_by _ _ _ φ _ => sizeOf φ

private theorem insertVarFOMSO2_dropVarFOMSO :
    ∀ {r s : ℕ} (idx : Fin (s + 1)) (φ : MSOFormula r (s + 1))
      (h : hasFreeFO idx φ = false), insertVarFOMSO2 idx (dropVarFOMSO idx φ h) = φ
  | _, _, idx, .eq i j, h | _, _, idx, .lt i j, h => by
    simp only [dropVarFOMSO, insertVarFOMSO2, succAbove_predAboveMSO]
  | _, _, idx, .predL i, h | _, _, idx, .predR i, h | _, _, idx, .mem X i, h => by
    simp only [dropVarFOMSO, insertVarFOMSO2, succAbove_predAboveMSO]
  | _, _, _, .top, _ | _, _, _, .bot, _ => by
    simp only [dropVarFOMSO, insertVarFOMSO2]
  | _, _, idx, .not φ, h => by
    simp only [dropVarFOMSO, insertVarFOMSO2, insertVarFOMSO2_dropVarFOMSO idx φ h]
  | _, _, idx, .and φ ψ, h | _, _, idx, .or φ ψ, h | _, _, idx, .imp φ ψ, h => by
    simp only [dropVarFOMSO, insertVarFOMSO2,
      insertVarFOMSO2_dropVarFOMSO idx φ, insertVarFOMSO2_dropVarFOMSO idx ψ]
  | _, _, idx, .exFO φ, h | _, _, idx, .allFO φ, h => by
    simp only [dropVarFOMSO, insertVarFOMSO2, insertVarFOMSO2_dropVarFOMSO idx.castSucc φ h]
  | _, _, idx, .exSO φ, h | _, _, idx, .allSO φ, h => by
    simp only [dropVarFOMSO, insertVarFOMSO2, insertVarFOMSO2_dropVarFOMSO idx φ h]
termination_by _ _ _ φ _ => sizeOf φ

private theorem eval_dropVarSOMSO_last (w : Word) {r s : ℕ} (φ : MSOFormula (r + 1) s)
    (h : hasFreeSO (Fin.last r) φ = false) (Xs : Fin r → Set (Fin w.len))
    (X : Set (Fin w.len)) (xs : Fin s → Fin w.len) :
    (dropVarSOMSO (Fin.last r) φ h).Eval w Xs xs ↔ φ.Eval w (Fin.snoc Xs X) xs := by
  have hsnoc :
      Fin.snoc (α := fun _ ↦ Set (Fin w.len)) Xs X = Fin.insertNth (Fin.last r) X Xs := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  rw [hsnoc, ← eval_insertVarSOMSO w (Fin.last r) (dropVarSOMSO (Fin.last r) φ h) Xs X xs,
    insertVarSOMSO_dropVarSOMSO (Fin.last r) φ h]

private theorem eval_dropVarFOMSO_last (w : Word) {r s : ℕ} (φ : MSOFormula r (s + 1))
    (h : hasFreeFO (Fin.last s) φ = false) (Xs : Fin r → Set (Fin w.len))
    (xs : Fin s → Fin w.len) (x : Fin w.len) :
    (dropVarFOMSO (Fin.last s) φ h).Eval w Xs xs ↔ φ.Eval w Xs (Fin.snoc xs x) := by
  have hsnoc : Fin.snoc (α := fun _ ↦ Fin w.len) xs x = Fin.insertNth (Fin.last s) x xs := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  rw [hsnoc, ← eval_insertVarFOMSO2 w (Fin.last s) (dropVarFOMSO (Fin.last s) φ h) Xs xs x,
    insertVarFOMSO2_dropVarFOMSO (Fin.last s) φ h]

private theorem size_dropVarSOMSO {r s : ℕ} (idx : Fin (r + 1)) (φ : MSOFormula (r + 1) s)
    (h : hasFreeSO idx φ = false) : (dropVarSOMSO idx φ h).size = φ.size := by
  rw [← size_insertVarSOMSO idx (dropVarSOMSO idx φ h), insertVarSOMSO_dropVarSOMSO idx φ h]

private theorem size_dropVarFOMSO {r s : ℕ} (idx : Fin (s + 1)) (φ : MSOFormula r (s + 1))
    (h : hasFreeFO idx φ = false) : (dropVarFOMSO idx φ h).size = φ.size := by
  rw [← size_insertVarFOMSO2 idx (dropVarFOMSO idx φ h), insertVarFOMSO2_dropVarFOMSO idx φ h]

/-! ### Pushing Quantifiers and Eliminating Unused Quantifiers in MSO -/

mutual
  private def pushExFOMSO : ∀ {r s : ℕ}, MSOFormula r (s + 1) → MSOFormula r s
    | _, s, φ =>
      if h : hasFreeFO (Fin.last s) φ = false then dropVarFOMSO (Fin.last s) φ h
      else match φ with
        | .and φ₁ φ₂ =>
          if h2 : hasFreeFO (Fin.last s) φ₂ = false then
            .and (pushExFOMSO φ₁) (dropVarFOMSO (Fin.last s) φ₂ h2)
          else if h1 : hasFreeFO (Fin.last s) φ₁ = false then
            .and (dropVarFOMSO (Fin.last s) φ₁ h1) (pushExFOMSO φ₂)
          else .exFO (.and φ₁ φ₂)
        | .or φ₁ φ₂ =>
          if h2 : hasFreeFO (Fin.last s) φ₂ = false then
            .or (pushExFOMSO φ₁) (dropVarFOMSO (Fin.last s) φ₂ h2)
          else if h1 : hasFreeFO (Fin.last s) φ₁ = false then
            .or (dropVarFOMSO (Fin.last s) φ₁ h1) (pushExFOMSO φ₂)
          else .exFO (.or φ₁ φ₂)
        | .imp φ₁ φ₂ =>
          if h2 : hasFreeFO (Fin.last s) φ₂ = false then
            .imp (pushAllFOMSO φ₁) (dropVarFOMSO (Fin.last s) φ₂ h2)
          else if h1 : hasFreeFO (Fin.last s) φ₁ = false then
            .imp (dropVarFOMSO (Fin.last s) φ₁ h1) (pushExFOMSO φ₂)
          else .exFO (.imp φ₁ φ₂)
        | .not ψ => .not (pushAllFOMSO ψ)
        | .eq i j => .exFO (.eq i j) | .lt i j => .exFO (.lt i j)
        | .predL i => .exFO (.predL i) | .predR i => .exFO (.predR i)
        | .mem X i => .exFO (.mem X i) | .top => .exFO .top | .bot => .exFO .bot
        | .exFO ψ => .exFO (.exFO ψ) | .allFO ψ => .exFO (.allFO ψ)
        | .exSO ψ => .exFO (.exSO ψ) | .allSO ψ => .exFO (.allSO ψ)

  private def pushAllFOMSO : ∀ {r s : ℕ}, MSOFormula r (s + 1) → MSOFormula r s
    | _, s, φ =>
      if h : hasFreeFO (Fin.last s) φ = false then dropVarFOMSO (Fin.last s) φ h
      else match φ with
        | .and φ₁ φ₂ =>
          if h2 : hasFreeFO (Fin.last s) φ₂ = false then
            .and (pushAllFOMSO φ₁) (dropVarFOMSO (Fin.last s) φ₂ h2)
          else if h1 : hasFreeFO (Fin.last s) φ₁ = false then
            .and (dropVarFOMSO (Fin.last s) φ₁ h1) (pushAllFOMSO φ₂)
          else .allFO (.and φ₁ φ₂)
        | .or φ₁ φ₂ =>
          if h2 : hasFreeFO (Fin.last s) φ₂ = false then
            .or (pushAllFOMSO φ₁) (dropVarFOMSO (Fin.last s) φ₂ h2)
          else if h1 : hasFreeFO (Fin.last s) φ₁ = false then
            .or (dropVarFOMSO (Fin.last s) φ₁ h1) (pushAllFOMSO φ₂)
          else .allFO (.or φ₁ φ₂)
        | .imp φ₁ φ₂ =>
          if h2 : hasFreeFO (Fin.last s) φ₂ = false then
            .imp (pushExFOMSO φ₁) (dropVarFOMSO (Fin.last s) φ₂ h2)
          else if h1 : hasFreeFO (Fin.last s) φ₁ = false then
            .imp (dropVarFOMSO (Fin.last s) φ₁ h1) (pushAllFOMSO φ₂)
          else .allFO (.imp φ₁ φ₂)
        | .not ψ => .not (pushExFOMSO ψ)
        | .eq i j => .allFO (.eq i j) | .lt i j => .allFO (.lt i j)
        | .predL i => .allFO (.predL i) | .predR i => .allFO (.predR i)
        | .mem X i => .allFO (.mem X i) | .top => .allFO .top | .bot => .allFO .bot
        | .exFO ψ => .allFO (.exFO ψ) | .allFO ψ => .allFO (.allFO ψ)
        | .exSO ψ => .allFO (.exSO ψ) | .allSO ψ => .allFO (.allSO ψ)

  private def pushExSOMSO : ∀ {r s : ℕ}, MSOFormula (r + 1) s → MSOFormula r s
    | r, _, φ =>
      if h : hasFreeSO (Fin.last r) φ = false then dropVarSOMSO (Fin.last r) φ h
      else match φ with
        | .and φ₁ φ₂ =>
          if h2 : hasFreeSO (Fin.last r) φ₂ = false then
            .and (pushExSOMSO φ₁) (dropVarSOMSO (Fin.last r) φ₂ h2)
          else if h1 : hasFreeSO (Fin.last r) φ₁ = false then
            .and (dropVarSOMSO (Fin.last r) φ₁ h1) (pushExSOMSO φ₂)
          else .exSO (.and φ₁ φ₂)
        | .or φ₁ φ₂ =>
          if h2 : hasFreeSO (Fin.last r) φ₂ = false then
            .or (pushExSOMSO φ₁) (dropVarSOMSO (Fin.last r) φ₂ h2)
          else if h1 : hasFreeSO (Fin.last r) φ₁ = false then
            .or (dropVarSOMSO (Fin.last r) φ₁ h1) (pushExSOMSO φ₂)
          else .exSO (.or φ₁ φ₂)
        | .imp φ₁ φ₂ =>
          if h2 : hasFreeSO (Fin.last r) φ₂ = false then
            .imp (pushAllSOMSO φ₁) (dropVarSOMSO (Fin.last r) φ₂ h2)
          else if h1 : hasFreeSO (Fin.last r) φ₁ = false then
            .imp (dropVarSOMSO (Fin.last r) φ₁ h1) (pushExSOMSO φ₂)
          else .exSO (.imp φ₁ φ₂)
        | .not ψ => .not (pushAllSOMSO ψ)
        | .eq i j => .exSO (.eq i j) | .lt i j => .exSO (.lt i j)
        | .predL i => .exSO (.predL i) | .predR i => .exSO (.predR i)
        | .mem X i => .exSO (.mem X i) | .top => .exSO .top | .bot => .exSO .bot
        | .exFO ψ => .exSO (.exFO ψ) | .allFO ψ => .exSO (.allFO ψ)
        | .exSO ψ => .exSO (.exSO ψ) | .allSO ψ => .exSO (.allSO ψ)

  private def pushAllSOMSO : ∀ {r s : ℕ}, MSOFormula (r + 1) s → MSOFormula r s
    | r, _, φ =>
      if h : hasFreeSO (Fin.last r) φ = false then dropVarSOMSO (Fin.last r) φ h
      else match φ with
        | .and φ₁ φ₂ =>
          if h2 : hasFreeSO (Fin.last r) φ₂ = false then
            .and (pushAllSOMSO φ₁) (dropVarSOMSO (Fin.last r) φ₂ h2)
          else if h1 : hasFreeSO (Fin.last r) φ₁ = false then
            .and (dropVarSOMSO (Fin.last r) φ₁ h1) (pushAllSOMSO φ₂)
          else .allSO (.and φ₁ φ₂)
        | .or φ₁ φ₂ =>
          if h2 : hasFreeSO (Fin.last r) φ₂ = false then
            .or (pushAllSOMSO φ₁) (dropVarSOMSO (Fin.last r) φ₂ h2)
          else if h1 : hasFreeSO (Fin.last r) φ₁ = false then
            .or (dropVarSOMSO (Fin.last r) φ₁ h1) (pushAllSOMSO φ₂)
          else .allSO (.or φ₁ φ₂)
        | .imp φ₁ φ₂ =>
          if h2 : hasFreeSO (Fin.last r) φ₂ = false then
            .imp (pushExSOMSO φ₁) (dropVarSOMSO (Fin.last r) φ₂ h2)
          else if h1 : hasFreeSO (Fin.last r) φ₁ = false then
            .imp (dropVarSOMSO (Fin.last r) φ₁ h1) (pushAllSOMSO φ₂)
          else .allSO (.imp φ₁ φ₂)
        | .not ψ => .not (pushExSOMSO ψ)
        | .eq i j => .allSO (.eq i j) | .lt i j => .allSO (.lt i j)
        | .predL i => .allSO (.predL i) | .predR i => .allSO (.predR i)
        | .mem X i => .allSO (.mem X i) | .top => .allSO .top | .bot => .allSO .bot
        | .exFO ψ => .allSO (.exFO ψ) | .allFO ψ => .allSO (.allFO ψ)
        | .exSO ψ => .allSO (.exSO ψ) | .allSO ψ => .allSO (.allSO ψ)
end

mutual
  private theorem eval_pushExFOMSO (w : Word) :
      ∀ {r s : ℕ} (φ : MSOFormula r (s + 1)) (Xs : Fin r → Set (Fin w.len))
        (xs : Fin s → Fin w.len),
        (pushExFOMSO φ).Eval w Xs xs ↔ ∃ x : Fin w.len, φ.Eval w Xs (Fin.snoc xs x)
    | _, s, φ, Xs, xs => by
      rw [pushExFOMSO]; split_ifs with h0
      · let x₀ : Fin w.len := ⟨0, w.len_pos⟩
        exact ⟨fun h ↦ ⟨x₀, (eval_dropVarFOMSO_last w φ h0 Xs xs x₀).mp h⟩,
          fun ⟨x, hx⟩ ↦ (eval_dropVarFOMSO_last w φ h0 Xs xs x).mpr hx⟩
      · cases φ with
        | and φ₁ φ₂ =>
          simp only; split_ifs with h2 h1
          · simp only [MSOFormula.Eval, eval_pushExFOMSO w φ₁ Xs xs]
            exact ⟨fun ⟨⟨x, h₁⟩, h₂⟩ ↦ ⟨x, h₁, (eval_dropVarFOMSO_last w φ₂ h2 Xs xs x).mp h₂⟩,
              fun ⟨x, h₁, h₂⟩ ↦ ⟨⟨x, h₁⟩, (eval_dropVarFOMSO_last w φ₂ h2 Xs xs x).mpr h₂⟩⟩
          · simp only [MSOFormula.Eval, eval_pushExFOMSO w φ₂ Xs xs]
            exact ⟨fun ⟨h₁, x, h₂⟩ ↦ ⟨x, (eval_dropVarFOMSO_last w φ₁ h1 Xs xs x).mp h₁, h₂⟩,
              fun ⟨x, h₁, h₂⟩ ↦ ⟨(eval_dropVarFOMSO_last w φ₁ h1 Xs xs x).mpr h₁, x, h₂⟩⟩
          · rfl
        | or φ₁ φ₂ =>
          simp only; split_ifs with h2 h1
          · simp only [MSOFormula.Eval, eval_pushExFOMSO w φ₁ Xs xs]
            exact ⟨fun h ↦ h.elim (fun ⟨x, hx⟩ ↦ ⟨x, Or.inl hx⟩)
              (fun h₂ ↦ ⟨⟨0, w.len_pos⟩, Or.inr ((eval_dropVarFOMSO_last w φ₂ h2 Xs xs _).mp h₂)⟩),
              fun ⟨x, h⟩ ↦ h.elim (fun hx ↦ Or.inl ⟨x, hx⟩)
                (fun hx ↦ Or.inr ((eval_dropVarFOMSO_last w φ₂ h2 Xs xs x).mpr hx))⟩
          · simp only [MSOFormula.Eval, eval_pushExFOMSO w φ₂ Xs xs]
            exact ⟨fun h ↦ h.elim
              (fun h₁ ↦ ⟨⟨0, w.len_pos⟩, Or.inl ((eval_dropVarFOMSO_last w φ₁ h1 Xs xs _).mp h₁)⟩)
              (fun ⟨x, hx⟩ ↦ ⟨x, Or.inr hx⟩),
              fun ⟨x, h⟩ ↦ h.elim
                (fun hx ↦ Or.inl ((eval_dropVarFOMSO_last w φ₁ h1 Xs xs x).mpr hx))
                (fun hx ↦ Or.inr ⟨x, hx⟩)⟩
          · rfl
        | imp φ₁ φ₂ =>
          simp only; split_ifs with h2 h1
          · simp only [MSOFormula.Eval, eval_pushAllFOMSO w φ₁ Xs xs]
            refine ⟨fun himp ↦ ?_, fun ⟨x, himp⟩ hall ↦
              (eval_dropVarFOMSO_last w φ₂ h2 Xs xs x).mpr (himp (hall x))⟩
            by_cases hall : ∀ x : Fin w.len, φ₁.Eval w Xs (Fin.snoc xs x)
            · exact ⟨⟨0, w.len_pos⟩,
                fun _ ↦ (eval_dropVarFOMSO_last w φ₂ h2 Xs xs _).mp (himp hall)⟩
            · push Not at hall; obtain ⟨x, hx⟩ := hall; exact ⟨x, fun h ↦ absurd h hx⟩
          · simp only [MSOFormula.Eval, eval_pushExFOMSO w φ₂ Xs xs]
            refine ⟨fun himp ↦ ?_, fun ⟨x, himp⟩ hd ↦
              ⟨x, himp ((eval_dropVarFOMSO_last w φ₁ h1 Xs xs x).mp hd)⟩⟩
            by_cases hd : (dropVarFOMSO (Fin.last s) φ₁ h1).Eval w Xs xs
            · obtain ⟨x, hx⟩ := himp hd; exact ⟨x, fun _ ↦ hx⟩
            · exact ⟨⟨0, w.len_pos⟩, fun hx ↦
                absurd ((eval_dropVarFOMSO_last w φ₁ h1 Xs xs _).mpr hx) hd⟩
          · rfl
        | not ψ => simp only [MSOFormula.Eval, eval_pushAllFOMSO w ψ Xs xs, not_forall]
        | _ => rfl

  private theorem eval_pushAllFOMSO (w : Word) :
      ∀ {r s : ℕ} (φ : MSOFormula r (s + 1)) (Xs : Fin r → Set (Fin w.len))
        (xs : Fin s → Fin w.len),
        (pushAllFOMSO φ).Eval w Xs xs ↔ ∀ x : Fin w.len, φ.Eval w Xs (Fin.snoc xs x)
    | _, s, φ, Xs, xs => by
      rw [pushAllFOMSO]; split_ifs with h0
      · exact ⟨fun h x ↦ (eval_dropVarFOMSO_last w φ h0 Xs xs x).mp h,
          fun hall ↦ (eval_dropVarFOMSO_last w φ h0 Xs xs ⟨0, w.len_pos⟩).mpr (hall _)⟩
      · cases φ with
        | and φ₁ φ₂ =>
          simp only; split_ifs with h2 h1
          · simp only [MSOFormula.Eval, eval_pushAllFOMSO w φ₁ Xs xs]
            exact ⟨fun ⟨h₁, h₂⟩ x ↦ ⟨h₁ x, (eval_dropVarFOMSO_last w φ₂ h2 Xs xs x).mp h₂⟩,
              fun hall ↦ ⟨fun x ↦ (hall x).1,
                (eval_dropVarFOMSO_last w φ₂ h2 Xs xs ⟨0, w.len_pos⟩).mpr (hall _).2⟩⟩
          · simp only [MSOFormula.Eval, eval_pushAllFOMSO w φ₂ Xs xs]
            exact ⟨fun ⟨h₁, h₂⟩ x ↦ ⟨(eval_dropVarFOMSO_last w φ₁ h1 Xs xs x).mp h₁, h₂ x⟩,
              fun hall ↦ ⟨(eval_dropVarFOMSO_last w φ₁ h1 Xs xs ⟨0, w.len_pos⟩).mpr (hall _).1,
                fun x ↦ (hall x).2⟩⟩
          · rfl
        | or φ₁ φ₂ =>
          simp only; split_ifs with h2 h1
          · simp only [MSOFormula.Eval, eval_pushAllFOMSO w φ₁ Xs xs]
            refine ⟨fun h x ↦ h.elim (fun h₁ ↦ Or.inl (h₁ x))
              (fun h₂ ↦ Or.inr ((eval_dropVarFOMSO_last w φ₂ h2 Xs xs x).mp h₂)), fun hall ↦ ?_⟩
            by_cases hd : (dropVarFOMSO (Fin.last s) φ₂ h2).Eval w Xs xs
            · exact Or.inr hd
            · exact Or.inl fun x ↦ (hall x).elim id
                (fun hx ↦ absurd ((eval_dropVarFOMSO_last w φ₂ h2 Xs xs x).mpr hx) hd)
          · simp only [MSOFormula.Eval, eval_pushAllFOMSO w φ₂ Xs xs]
            refine ⟨fun h x ↦ h.elim
              (fun h₁ ↦ Or.inl ((eval_dropVarFOMSO_last w φ₁ h1 Xs xs x).mp h₁))
              (fun h₂ ↦ Or.inr (h₂ x)), fun hall ↦ ?_⟩
            by_cases hd : (dropVarFOMSO (Fin.last s) φ₁ h1).Eval w Xs xs
            · exact Or.inl hd
            · exact Or.inr fun x ↦ (hall x).elim
                (fun hx ↦ absurd ((eval_dropVarFOMSO_last w φ₁ h1 Xs xs x).mpr hx) hd) id
          · rfl
        | imp φ₁ φ₂ =>
          simp only; split_ifs with h2 h1
          · simp only [MSOFormula.Eval, eval_pushExFOMSO w φ₁ Xs xs]
            exact ⟨fun himp x hx ↦ (eval_dropVarFOMSO_last w φ₂ h2 Xs xs x).mp (himp ⟨x, hx⟩),
              fun hall ⟨x, hx⟩ ↦ (eval_dropVarFOMSO_last w φ₂ h2 Xs xs x).mpr (hall x hx)⟩
          · simp only [MSOFormula.Eval, eval_pushAllFOMSO w φ₂ Xs xs]
            exact ⟨fun himp x hx ↦ himp ((eval_dropVarFOMSO_last w φ₁ h1 Xs xs x).mpr hx) x,
              fun hall hd x ↦ hall x ((eval_dropVarFOMSO_last w φ₁ h1 Xs xs x).mp hd)⟩
          · rfl
        | not ψ => simp only [MSOFormula.Eval, eval_pushExFOMSO w ψ Xs xs, not_exists]
        | _ => rfl

  private theorem eval_pushExSOMSO (w : Word) :
      ∀ {r s : ℕ} (φ : MSOFormula (r + 1) s) (Xs : Fin r → Set (Fin w.len))
        (xs : Fin s → Fin w.len),
        (pushExSOMSO φ).Eval w Xs xs ↔ ∃ X : Set (Fin w.len), φ.Eval w (Fin.snoc Xs X) xs
    | r, _, φ, Xs, xs => by
      rw [pushExSOMSO]; split_ifs with h0
      · exact ⟨fun h ↦ ⟨∅, (eval_dropVarSOMSO_last w φ h0 Xs ∅ xs).mp h⟩,
          fun ⟨X, hX⟩ ↦ (eval_dropVarSOMSO_last w φ h0 Xs X xs).mpr hX⟩
      · cases φ with
        | and φ₁ φ₂ =>
          simp only; split_ifs with h2 h1
          · simp only [MSOFormula.Eval, eval_pushExSOMSO w φ₁ Xs xs]
            exact ⟨fun ⟨⟨X, h₁⟩, h₂⟩ ↦ ⟨X, h₁, (eval_dropVarSOMSO_last w φ₂ h2 Xs X xs).mp h₂⟩,
              fun ⟨X, h₁, h₂⟩ ↦ ⟨⟨X, h₁⟩, (eval_dropVarSOMSO_last w φ₂ h2 Xs X xs).mpr h₂⟩⟩
          · simp only [MSOFormula.Eval, eval_pushExSOMSO w φ₂ Xs xs]
            exact ⟨fun ⟨h₁, X, h₂⟩ ↦ ⟨X, (eval_dropVarSOMSO_last w φ₁ h1 Xs X xs).mp h₁, h₂⟩,
              fun ⟨X, h₁, h₂⟩ ↦ ⟨(eval_dropVarSOMSO_last w φ₁ h1 Xs X xs).mpr h₁, X, h₂⟩⟩
          · rfl
        | or φ₁ φ₂ =>
          simp only; split_ifs with h2 h1
          · simp only [MSOFormula.Eval, eval_pushExSOMSO w φ₁ Xs xs]
            exact ⟨fun h ↦ h.elim (fun ⟨X, hX⟩ ↦ ⟨X, Or.inl hX⟩)
              (fun h₂ ↦ ⟨∅, Or.inr ((eval_dropVarSOMSO_last w φ₂ h2 Xs ∅ xs).mp h₂)⟩),
              fun ⟨X, h⟩ ↦ h.elim (fun hX ↦ Or.inl ⟨X, hX⟩)
                (fun hX ↦ Or.inr ((eval_dropVarSOMSO_last w φ₂ h2 Xs X xs).mpr hX))⟩
          · simp only [MSOFormula.Eval, eval_pushExSOMSO w φ₂ Xs xs]
            exact ⟨fun h ↦ h.elim
              (fun h₁ ↦ ⟨∅, Or.inl ((eval_dropVarSOMSO_last w φ₁ h1 Xs ∅ xs).mp h₁)⟩)
              (fun ⟨X, hX⟩ ↦ ⟨X, Or.inr hX⟩),
              fun ⟨X, h⟩ ↦ h.elim
                (fun hX ↦ Or.inl ((eval_dropVarSOMSO_last w φ₁ h1 Xs X xs).mpr hX))
                (fun hX ↦ Or.inr ⟨X, hX⟩)⟩
          · rfl
        | imp φ₁ φ₂ =>
          simp only; split_ifs with h2 h1
          · simp only [MSOFormula.Eval, eval_pushAllSOMSO w φ₁ Xs xs]
            refine ⟨fun himp ↦ ?_, fun ⟨X, himp⟩ hall ↦
              (eval_dropVarSOMSO_last w φ₂ h2 Xs X xs).mpr (himp (hall X))⟩
            by_cases hall : ∀ X : Set (Fin w.len), φ₁.Eval w (Fin.snoc Xs X) xs
            · exact ⟨∅, fun _ ↦ (eval_dropVarSOMSO_last w φ₂ h2 Xs ∅ xs).mp (himp hall)⟩
            · push Not at hall; obtain ⟨X, hX⟩ := hall; exact ⟨X, fun h ↦ absurd h hX⟩
          · simp only [MSOFormula.Eval, eval_pushExSOMSO w φ₂ Xs xs]
            refine ⟨fun himp ↦ ?_, fun ⟨X, himp⟩ hd ↦
              ⟨X, himp ((eval_dropVarSOMSO_last w φ₁ h1 Xs X xs).mp hd)⟩⟩
            by_cases hd : (dropVarSOMSO (Fin.last r) φ₁ h1).Eval w Xs xs
            · obtain ⟨X, hX⟩ := himp hd; exact ⟨X, fun _ ↦ hX⟩
            · exact ⟨∅, fun hX ↦ absurd ((eval_dropVarSOMSO_last w φ₁ h1 Xs ∅ xs).mpr hX) hd⟩
          · rfl
        | not ψ => simp only [MSOFormula.Eval, eval_pushAllSOMSO w ψ Xs xs, not_forall]
        | _ => rfl

  private theorem eval_pushAllSOMSO (w : Word) :
      ∀ {r s : ℕ} (φ : MSOFormula (r + 1) s) (Xs : Fin r → Set (Fin w.len))
        (xs : Fin s → Fin w.len),
        (pushAllSOMSO φ).Eval w Xs xs ↔ ∀ X : Set (Fin w.len), φ.Eval w (Fin.snoc Xs X) xs
    | r, _, φ, Xs, xs => by
      rw [pushAllSOMSO]; split_ifs with h0
      · exact ⟨fun h X ↦ (eval_dropVarSOMSO_last w φ h0 Xs X xs).mp h,
          fun hall ↦ (eval_dropVarSOMSO_last w φ h0 Xs ∅ xs).mpr (hall ∅)⟩
      · cases φ with
        | and φ₁ φ₂ =>
          simp only; split_ifs with h2 h1
          · simp only [MSOFormula.Eval, eval_pushAllSOMSO w φ₁ Xs xs]
            exact ⟨fun ⟨h₁, h₂⟩ X ↦ ⟨h₁ X, (eval_dropVarSOMSO_last w φ₂ h2 Xs X xs).mp h₂⟩,
              fun hall ↦ ⟨fun X ↦ (hall X).1,
                (eval_dropVarSOMSO_last w φ₂ h2 Xs ∅ xs).mpr (hall ∅).2⟩⟩
          · simp only [MSOFormula.Eval, eval_pushAllSOMSO w φ₂ Xs xs]
            exact ⟨fun ⟨h₁, h₂⟩ X ↦ ⟨(eval_dropVarSOMSO_last w φ₁ h1 Xs X xs).mp h₁, h₂ X⟩,
              fun hall ↦ ⟨(eval_dropVarSOMSO_last w φ₁ h1 Xs ∅ xs).mpr (hall ∅).1,
                fun X ↦ (hall X).2⟩⟩
          · rfl
        | or φ₁ φ₂ =>
          simp only; split_ifs with h2 h1
          · simp only [MSOFormula.Eval, eval_pushAllSOMSO w φ₁ Xs xs]
            refine ⟨fun h X ↦ h.elim (fun h₁ ↦ Or.inl (h₁ X))
              (fun h₂ ↦ Or.inr ((eval_dropVarSOMSO_last w φ₂ h2 Xs X xs).mp h₂)), fun hall ↦ ?_⟩
            by_cases hd : (dropVarSOMSO (Fin.last r) φ₂ h2).Eval w Xs xs
            · exact Or.inr hd
            · exact Or.inl fun X ↦ (hall X).elim id
                (fun hX ↦ absurd ((eval_dropVarSOMSO_last w φ₂ h2 Xs X xs).mpr hX) hd)
          · simp only [MSOFormula.Eval, eval_pushAllSOMSO w φ₂ Xs xs]
            refine ⟨fun h X ↦ h.elim
              (fun h₁ ↦ Or.inl ((eval_dropVarSOMSO_last w φ₁ h1 Xs X xs).mp h₁))
              (fun h₂ ↦ Or.inr (h₂ X)), fun hall ↦ ?_⟩
            by_cases hd : (dropVarSOMSO (Fin.last r) φ₁ h1).Eval w Xs xs
            · exact Or.inl hd
            · exact Or.inr fun X ↦ (hall X).elim
                (fun hX ↦ absurd ((eval_dropVarSOMSO_last w φ₁ h1 Xs X xs).mpr hX) hd) id
          · rfl
        | imp φ₁ φ₂ =>
          simp only; split_ifs with h2 h1
          · simp only [MSOFormula.Eval, eval_pushExSOMSO w φ₁ Xs xs]
            exact ⟨fun himp X hX ↦ (eval_dropVarSOMSO_last w φ₂ h2 Xs X xs).mp (himp ⟨X, hX⟩),
              fun hall ⟨X, hX⟩ ↦ (eval_dropVarSOMSO_last w φ₂ h2 Xs X xs).mpr (hall X hX)⟩
          · simp only [MSOFormula.Eval, eval_pushAllSOMSO w φ₂ Xs xs]
            exact ⟨fun himp X hX ↦ himp ((eval_dropVarSOMSO_last w φ₁ h1 Xs X xs).mpr hX) X,
              fun hall hd X ↦ hall X ((eval_dropVarSOMSO_last w φ₁ h1 Xs X xs).mp hd)⟩
          · rfl
        | not ψ => simp only [MSOFormula.Eval, eval_pushExSOMSO w ψ Xs xs, not_exists]
        | _ => rfl
end

mutual
  private theorem size_pushExFOMSO :
      ∀ {r s : ℕ} (φ : MSOFormula r (s + 1)), (pushExFOMSO φ).size ≤ φ.size + 1
    | _, s, φ => by
      rw [pushExFOMSO]; split_ifs with h0
      · rw [size_dropVarFOMSO (Fin.last s) φ h0]; exact Nat.le_succ _
      · cases φ with
        | and φ₁ φ₂ | or φ₁ φ₂ | imp φ₁ φ₂ =>
          simp only; split_ifs with h2 h1
          · simp only [MSOFormula.size]
            have := size_pushExFOMSO φ₁; have := size_pushAllFOMSO φ₁
            rw [size_dropVarFOMSO _ φ₂ h2]; omega
          · simp only [MSOFormula.size]; have := size_pushExFOMSO φ₂
            rw [size_dropVarFOMSO _ φ₁ h1]; omega
          · exact le_rfl
        | not ψ => simp only [MSOFormula.size]; have := size_pushAllFOMSO ψ; omega
        | _ => exact le_rfl

  private theorem size_pushAllFOMSO :
      ∀ {r s : ℕ} (φ : MSOFormula r (s + 1)), (pushAllFOMSO φ).size ≤ φ.size + 1
    | _, s, φ => by
      rw [pushAllFOMSO]; split_ifs with h0
      · rw [size_dropVarFOMSO (Fin.last s) φ h0]; exact Nat.le_succ _
      · cases φ with
        | and φ₁ φ₂ | or φ₁ φ₂ | imp φ₁ φ₂ =>
          simp only; split_ifs with h2 h1
          · simp only [MSOFormula.size]
            have := size_pushAllFOMSO φ₁; have := size_pushExFOMSO φ₁
            rw [size_dropVarFOMSO _ φ₂ h2]; omega
          · simp only [MSOFormula.size]; have := size_pushAllFOMSO φ₂
            rw [size_dropVarFOMSO _ φ₁ h1]; omega
          · exact le_rfl
        | not ψ => simp only [MSOFormula.size]; have := size_pushExFOMSO ψ; omega
        | _ => exact le_rfl

  private theorem size_pushExSOMSO :
      ∀ {r s : ℕ} (φ : MSOFormula (r + 1) s), (pushExSOMSO φ).size ≤ φ.size + 1
    | r, _, φ => by
      rw [pushExSOMSO]; split_ifs with h0
      · rw [size_dropVarSOMSO (Fin.last r) φ h0]; exact Nat.le_succ _
      · cases φ with
        | and φ₁ φ₂ | or φ₁ φ₂ | imp φ₁ φ₂ =>
          simp only; split_ifs with h2 h1
          · simp only [MSOFormula.size]
            have := size_pushExSOMSO φ₁; have := size_pushAllSOMSO φ₁
            rw [size_dropVarSOMSO _ φ₂ h2]; omega
          · simp only [MSOFormula.size]; have := size_pushExSOMSO φ₂
            rw [size_dropVarSOMSO _ φ₁ h1]; omega
          · exact le_rfl
        | not ψ => simp only [MSOFormula.size]; have := size_pushAllSOMSO ψ; omega
        | _ => exact le_rfl

  private theorem size_pushAllSOMSO :
      ∀ {r s : ℕ} (φ : MSOFormula (r + 1) s), (pushAllSOMSO φ).size ≤ φ.size + 1
    | r, _, φ => by
      rw [pushAllSOMSO]; split_ifs with h0
      · rw [size_dropVarSOMSO (Fin.last r) φ h0]; exact Nat.le_succ _
      · cases φ with
        | and φ₁ φ₂ | or φ₁ φ₂ | imp φ₁ φ₂ =>
          simp only; split_ifs with h2 h1
          · simp only [MSOFormula.size]
            have := size_pushAllSOMSO φ₁; have := size_pushExSOMSO φ₁
            rw [size_dropVarSOMSO _ φ₂ h2]; omega
          · simp only [MSOFormula.size]; have := size_pushAllSOMSO φ₂
            rw [size_dropVarSOMSO _ φ₁ h1]; omega
          · exact le_rfl
        | not ψ => simp only [MSOFormula.size]; have := size_pushExSOMSO ψ; omega
        | _ => exact le_rfl
end

private def simplifyMSO : ∀ {r s : ℕ}, MSOFormula r s → MSOFormula r s
  | _, _, .not φ => .not (simplifyMSO φ)
  | _, _, .and φ ψ => .and (simplifyMSO φ) (simplifyMSO ψ)
  | _, _, .or φ ψ => .or (simplifyMSO φ) (simplifyMSO ψ)
  | _, _, .imp φ ψ => .imp (simplifyMSO φ) (simplifyMSO ψ)
  | _, _, .exFO φ => pushExFOMSO (simplifyMSO φ)
  | _, _, .allFO φ => pushAllFOMSO (simplifyMSO φ)
  | _, _, .exSO φ => pushExSOMSO (simplifyMSO φ)
  | _, _, .allSO φ => pushAllSOMSO (simplifyMSO φ)
  | _, _, φ => φ

private theorem eval_simplifyMSO (w : Word) :
    ∀ {r s : ℕ} (φ : MSOFormula r s) (Xs : Fin r → Set (Fin w.len)) (xs : Fin s → Fin w.len),
      (simplifyMSO φ).Eval w Xs xs ↔ φ.Eval w Xs xs
  | _, _, .eq _ _, _, _ | _, _, .lt _ _, _, _ | _, _, .predL _, _, _ | _, _, .predR _, _, _
  | _, _, .mem _ _, _, _ | _, _, .top, _, _ | _, _, .bot, _, _ => Iff.rfl
  | _, _, .not φ, Xs, xs => not_congr (eval_simplifyMSO w φ Xs xs)
  | _, _, .and φ ψ, Xs, xs => and_congr (eval_simplifyMSO w φ Xs xs) (eval_simplifyMSO w ψ Xs xs)
  | _, _, .or φ ψ, Xs, xs => or_congr (eval_simplifyMSO w φ Xs xs) (eval_simplifyMSO w ψ Xs xs)
  | _, _, .imp φ ψ, Xs, xs => imp_congr (eval_simplifyMSO w φ Xs xs) (eval_simplifyMSO w ψ Xs xs)
  | _, _, .exFO φ, Xs, xs =>
    (eval_pushExFOMSO w (simplifyMSO φ) Xs xs).trans
      (exists_congr fun x ↦ eval_simplifyMSO w φ Xs (Fin.snoc xs x))
  | _, _, .allFO φ, Xs, xs =>
    (eval_pushAllFOMSO w (simplifyMSO φ) Xs xs).trans
      (forall_congr' fun x ↦ eval_simplifyMSO w φ Xs (Fin.snoc xs x))
  | _, _, .exSO φ, Xs, xs =>
    (eval_pushExSOMSO w (simplifyMSO φ) Xs xs).trans
      (exists_congr fun X ↦ eval_simplifyMSO w φ (Fin.snoc Xs X) xs)
  | _, _, .allSO φ, Xs, xs =>
    (eval_pushAllSOMSO w (simplifyMSO φ) Xs xs).trans
      (forall_congr' fun X ↦ eval_simplifyMSO w φ (Fin.snoc Xs X) xs)

private theorem size_simplifyMSO : ∀ {r s : ℕ} (φ : MSOFormula r s), (simplifyMSO φ).size ≤ φ.size
  | _, _, .eq _ _ | _, _, .lt _ _ | _, _, .predL _ | _, _, .predR _
  | _, _, .mem _ _ | _, _, .top | _, _, .bot => le_rfl
  | _, _, .not φ => Nat.succ_le_succ (size_simplifyMSO φ)
  | _, _, .and φ ψ | _, _, .or φ ψ | _, _, .imp φ ψ => by
    simp only [simplifyMSO, MSOFormula.size]
    have := size_simplifyMSO φ; have := size_simplifyMSO ψ; omega
  | _, _, .exFO φ =>
    (size_pushExFOMSO (simplifyMSO φ)).trans (Nat.succ_le_succ (size_simplifyMSO φ))
  | _, _, .allFO φ =>
    (size_pushAllFOMSO (simplifyMSO φ)).trans (Nat.succ_le_succ (size_simplifyMSO φ))
  | _, _, .exSO φ =>
    (size_pushExSOMSO (simplifyMSO φ)).trans (Nat.succ_le_succ (size_simplifyMSO φ))
  | _, _, .allSO φ =>
    (size_pushAllSOMSO (simplifyMSO φ)).trans (Nat.succ_le_succ (size_simplifyMSO φ))

private def IsSimplifiedMSO : ∀ {r s : ℕ}, MSOFormula r s → Prop
  | _, _, .eq _ _ | _, _, .lt _ _ | _, _, .predL _ | _, _, .predR _
  | _, _, .mem _ _ | _, _, .top | _, _, .bot => True
  | _, _, .not φ => IsSimplifiedMSO φ
  | _, _, .and φ ψ | _, _, .or φ ψ | _, _, .imp φ ψ => IsSimplifiedMSO φ ∧ IsSimplifiedMSO ψ
  | _, s, .exFO φ | _, s, .allFO φ =>
    IsSimplifiedMSO φ ∧ hasFreeFO (Fin.last s) φ = true ∧
      match φ with
      | .not _ => False
      | .and φ₁ φ₂ | .or φ₁ φ₂ | .imp φ₁ φ₂ =>
        hasFreeFO (Fin.last s) φ₁ = true ∧ hasFreeFO (Fin.last s) φ₂ = true
      | _ => True
  | r, _, .exSO φ | r, _, .allSO φ =>
    IsSimplifiedMSO φ ∧ hasFreeSO (Fin.last r) φ = true ∧
      match φ with
      | .not _ => False
      | .and φ₁ φ₂ | .or φ₁ φ₂ | .imp φ₁ φ₂ =>
        hasFreeSO (Fin.last r) φ₁ = true ∧ hasFreeSO (Fin.last r) φ₂ = true
      | _ => True

private theorem hasFreeSO_dropVarSOMSO :
    ∀ {r s : ℕ} (j w : Fin (r + 1)) (ψ : MSOFormula (r + 1) s) (hfree : hasFreeSO j ψ = false)
      (h : hasFreeSO w ψ = true),
      hasFreeSO (predAboveMSO j w (by
        rintro rfl; rw [hfree] at h; cases h)) (dropVarSOMSO j ψ hfree) = true
  | _, _, j, w, .mem _ _, hfree, h => by
    simp only [hasFreeSO, decide_eq_true_eq, dropVarSOMSO] at h ⊢; subst h; simp
  | _, _, _, _, .eq _ _, _, h | _, _, _, _, .lt _ _, _, h | _, _, _, _, .predL _, _, h
  | _, _, _, _, .predR _, _, h | _, _, _, _, .top, _, h | _, _, _, _, .bot, _, h => by
    simp [hasFreeSO] at h
  | _, _, j, w, .not ψ, hfree, h | _, _, j, w, .exFO ψ, hfree, h
  | _, _, j, w, .allFO ψ, hfree, h => by
    simp only [dropVarSOMSO]; exact hasFreeSO_dropVarSOMSO j w ψ hfree h
  | _, _, j, w, .and ψ₁ ψ₂, hfree, h | _, _, j, w, .or ψ₁ ψ₂, hfree, h
  | _, _, j, w, .imp ψ₁ ψ₂, hfree, h => by
    simp only [hasFreeSO, Bool.or_eq_true, dropVarSOMSO] at h ⊢
    rcases h with h1 | h2
    · exact Or.inl (hasFreeSO_dropVarSOMSO j w ψ₁ _ h1)
    · exact Or.inr (hasFreeSO_dropVarSOMSO j w ψ₂ _ h2)
  | _, _, j, w, .exSO ψ, hfree, h | _, _, j, w, .allSO ψ, hfree, h => by
    simp only [hasFreeSO, dropVarSOMSO] at h ⊢
    change hasFreeSO j.castSucc ψ = false at hfree
    have hcast :
        (predAboveMSO j w (by rintro rfl; rw [hfree] at h; cases h)).castSucc =
          predAboveMSO j.castSucc w.castSucc (by
            rintro h'; exact absurd (Fin.castSucc_injective _ h') (by
              rintro rfl; rw [hfree] at h; cases h)) := by
      ext; simp only [predAboveMSO, Fin.val_castSucc]; split_ifs <;> rfl
    rw [hcast]; exact hasFreeSO_dropVarSOMSO j.castSucc w.castSucc ψ hfree h

private theorem hasFreeFO_dropVarSOMSO :
    ∀ {r s : ℕ} (j : Fin (r + 1)) (w : Fin s) (ψ : MSOFormula (r + 1) s)
      (hfree : hasFreeSO j ψ = false),
      hasFreeFO w ψ = true → hasFreeFO w (dropVarSOMSO j ψ hfree) = true
  | _, _, _, _, .eq _ _, _, h | _, _, _, _, .lt _ _, _, h | _, _, _, _, .predL _, _, h
  | _, _, _, _, .predR _, _, h | _, _, _, _, .mem _ _, _, h | _, _, _, _, .top, _, h
  | _, _, _, _, .bot, _, h => by simp only [dropVarSOMSO]; exact h
  | _, _, j, w, .not ψ, hfree, h => by
    simp only [dropVarSOMSO]; exact hasFreeFO_dropVarSOMSO j w ψ hfree h
  | _, _, j, w, .exSO ψ, hfree, h | _, _, j, w, .allSO ψ, hfree, h => by
    simp only [dropVarSOMSO]; exact hasFreeFO_dropVarSOMSO j.castSucc w ψ hfree h
  | _, _, j, w, .exFO ψ, hfree, h | _, _, j, w, .allFO ψ, hfree, h => by
    simp only [dropVarSOMSO]; exact hasFreeFO_dropVarSOMSO j w.castSucc ψ hfree h
  | _, _, j, w, .and ψ₁ ψ₂, hfree, h | _, _, j, w, .or ψ₁ ψ₂, hfree, h
  | _, _, j, w, .imp ψ₁ ψ₂, hfree, h => by
    simp only [hasFreeFO, Bool.or_eq_true, dropVarSOMSO] at h ⊢
    rcases h with h1 | h2
    · exact Or.inl (hasFreeFO_dropVarSOMSO j w ψ₁ _ h1)
    · exact Or.inr (hasFreeFO_dropVarSOMSO j w ψ₂ _ h2)

private theorem hasFreeFO_dropVarFOMSO :
    ∀ {r s : ℕ} (j w : Fin (s + 1)) (ψ : MSOFormula r (s + 1)) (hfree : hasFreeFO j ψ = false)
      (h : hasFreeFO w ψ = true),
      hasFreeFO (predAboveMSO j w (by
        rintro rfl; rw [hfree] at h; cases h)) (dropVarFOMSO j ψ hfree) = true
  | _, _, j, w, .eq _ _, hfree, h | _, _, j, w, .lt _ _, hfree, h => by
    simp only [hasFreeFO, Bool.or_eq_true, decide_eq_true_eq, dropVarFOMSO] at h ⊢
    rcases h with rfl | rfl <;> simp
  | _, _, j, w, .predL _, hfree, h | _, _, j, w, .predR _, hfree, h
  | _, _, j, w, .mem _ _, hfree, h => by
    simp only [hasFreeFO, decide_eq_true_eq, dropVarFOMSO] at h ⊢; subst h; simp
  | _, _, _, _, .top, _, h | _, _, _, _, .bot, _, h => by simp [hasFreeFO] at h
  | _, _, j, w, .not ψ, hfree, h | _, _, j, w, .exSO ψ, hfree, h
  | _, _, j, w, .allSO ψ, hfree, h => by
    simp only [dropVarFOMSO]; exact hasFreeFO_dropVarFOMSO j w ψ hfree h
  | _, _, j, w, .and ψ₁ ψ₂, hfree, h | _, _, j, w, .or ψ₁ ψ₂, hfree, h
  | _, _, j, w, .imp ψ₁ ψ₂, hfree, h => by
    simp only [hasFreeFO, Bool.or_eq_true, dropVarFOMSO] at h ⊢
    rcases h with h1 | h2
    · exact Or.inl (hasFreeFO_dropVarFOMSO j w ψ₁ _ h1)
    · exact Or.inr (hasFreeFO_dropVarFOMSO j w ψ₂ _ h2)
  | _, _, j, w, .exFO ψ, hfree, h | _, _, j, w, .allFO ψ, hfree, h => by
    simp only [hasFreeFO, dropVarFOMSO] at h ⊢
    change hasFreeFO j.castSucc ψ = false at hfree
    have hcast :
        (predAboveMSO j w (by rintro rfl; rw [hfree] at h; cases h)).castSucc =
          predAboveMSO j.castSucc w.castSucc (by
            rintro h'; exact absurd (Fin.castSucc_injective _ h') (by
              rintro rfl; rw [hfree] at h; cases h)) := by
      ext; simp only [predAboveMSO, Fin.val_castSucc]; split_ifs <;> rfl
    rw [hcast]; exact hasFreeFO_dropVarFOMSO j.castSucc w.castSucc ψ hfree h

private theorem hasFreeSO_dropVarFOMSO :
    ∀ {r s : ℕ} (j : Fin (s + 1)) (w : Fin r) (ψ : MSOFormula r (s + 1))
      (hfree : hasFreeFO j ψ = false),
      hasFreeSO w ψ = true → hasFreeSO w (dropVarFOMSO j ψ hfree) = true
  | _, _, _, _, .eq _ _, _, h | _, _, _, _, .lt _ _, _, h | _, _, _, _, .predL _, _, h
  | _, _, _, _, .predR _, _, h | _, _, _, _, .mem _ _, _, h | _, _, _, _, .top, _, h
  | _, _, _, _, .bot, _, h => by simp only [dropVarFOMSO]; exact h
  | _, _, j, w, .not ψ, hfree, h => by
    simp only [dropVarFOMSO]; exact hasFreeSO_dropVarFOMSO j w ψ hfree h
  | _, _, j, w, .exFO ψ, hfree, h | _, _, j, w, .allFO ψ, hfree, h => by
    simp only [dropVarFOMSO]; exact hasFreeSO_dropVarFOMSO j.castSucc w ψ hfree h
  | _, _, j, w, .exSO ψ, hfree, h | _, _, j, w, .allSO ψ, hfree, h => by
    simp only [dropVarFOMSO]; exact hasFreeSO_dropVarFOMSO j w.castSucc ψ hfree h
  | _, _, j, w, .and ψ₁ ψ₂, hfree, h | _, _, j, w, .or ψ₁ ψ₂, hfree, h
  | _, _, j, w, .imp ψ₁ ψ₂, hfree, h => by
    simp only [hasFreeSO, Bool.or_eq_true, dropVarFOMSO] at h ⊢
    rcases h with h1 | h2
    · exact Or.inl (hasFreeSO_dropVarFOMSO j w ψ₁ _ h1)
    · exact Or.inr (hasFreeSO_dropVarFOMSO j w ψ₂ _ h2)

private theorem isSimplifiedMSO_dropVarSOMSO :
    ∀ {r s : ℕ} (idx : Fin (r + 1)) (φ : MSOFormula (r + 1) s) (hfree : hasFreeSO idx φ = false),
      IsSimplifiedMSO φ → IsSimplifiedMSO (dropVarSOMSO idx φ hfree)
  | _, _, _, .eq _ _, _, _ | _, _, _, .lt _ _, _, _ | _, _, _, .predL _, _, _
  | _, _, _, .predR _, _, _ | _, _, _, .mem _ _, _, _ | _, _, _, .top, _, _
  | _, _, _, .bot, _, _ => by simp only [dropVarSOMSO, IsSimplifiedMSO]
  | _, _, idx, .not φ, hfree, h => by
    simp only [dropVarSOMSO, IsSimplifiedMSO]; exact isSimplifiedMSO_dropVarSOMSO idx φ hfree h
  | _, _, idx, .and φ ψ, hfree, h | _, _, idx, .or φ ψ, hfree, h
  | _, _, idx, .imp φ ψ, hfree, h => by
    simp only [dropVarSOMSO, IsSimplifiedMSO]
    exact ⟨isSimplifiedMSO_dropVarSOMSO idx φ _ h.1, isSimplifiedMSO_dropVarSOMSO idx ψ _ h.2⟩
  | _, _, idx, .exFO φ, hfree, h | _, _, idx, .allFO φ, hfree, h => by
    obtain ⟨hs, hlast, hbin⟩ := h
    simp only [dropVarSOMSO, IsSimplifiedMSO]; change hasFreeSO idx φ = false at hfree
    refine ⟨isSimplifiedMSO_dropVarSOMSO idx φ hfree hs,
      hasFreeFO_dropVarSOMSO idx (Fin.last _) φ hfree hlast, ?_⟩
    cases φ with
    | not _ => exact False.elim hbin
    | and φ₁ φ₂ | or φ₁ φ₂ | imp φ₁ φ₂ =>
      simp only [dropVarSOMSO]; simp only [hasFreeSO, Bool.or_eq_false_iff] at hfree
      exact ⟨hasFreeFO_dropVarSOMSO _ _ φ₁ hfree.1 hbin.1,
        hasFreeFO_dropVarSOMSO _ _ φ₂ hfree.2 hbin.2⟩
    | eq _ _ | lt _ _ | predL _ | predR _ | mem _ _ | top | bot
    | exFO _ | allFO _ | exSO _ | allSO _ => simp only [dropVarSOMSO]
  | _, _, idx, .exSO φ, hfree, h | _, _, idx, .allSO φ, hfree, h => by
    obtain ⟨hs, hlast, hbin⟩ := h
    simp only [dropVarSOMSO, IsSimplifiedMSO]; change hasFreeSO idx.castSucc φ = false at hfree
    refine ⟨isSimplifiedMSO_dropVarSOMSO idx.castSucc φ hfree hs, ?_, ?_⟩
    · have h1 := hasFreeSO_dropVarSOMSO idx.castSucc (Fin.last _) φ hfree hlast
      rwa [predAboveMSO_castSucc_last] at h1
    · cases φ with
      | not _ => exact False.elim hbin
      | and φ₁ φ₂ | or φ₁ φ₂ | imp φ₁ φ₂ =>
        simp only [dropVarSOMSO]; simp only [hasFreeSO, Bool.or_eq_false_iff] at hfree
        have h1 := hasFreeSO_dropVarSOMSO idx.castSucc (Fin.last _) φ₁ hfree.1 hbin.1
        have h2 := hasFreeSO_dropVarSOMSO idx.castSucc (Fin.last _) φ₂ hfree.2 hbin.2
        rw [predAboveMSO_castSucc_last] at h1 h2; exact ⟨h1, h2⟩
      | eq _ _ | lt _ _ | predL _ | predR _ | mem _ _ | top | bot
      | exFO _ | allFO _ | exSO _ | allSO _ => simp only [dropVarSOMSO]

private theorem isSimplifiedMSO_dropVarFOMSO :
    ∀ {r s : ℕ} (idx : Fin (s + 1)) (φ : MSOFormula r (s + 1)) (hfree : hasFreeFO idx φ = false),
      IsSimplifiedMSO φ → IsSimplifiedMSO (dropVarFOMSO idx φ hfree)
  | _, _, _, .eq _ _, _, _ | _, _, _, .lt _ _, _, _ | _, _, _, .predL _, _, _
  | _, _, _, .predR _, _, _ | _, _, _, .mem _ _, _, _ | _, _, _, .top, _, _
  | _, _, _, .bot, _, _ => by simp only [dropVarFOMSO, IsSimplifiedMSO]
  | _, _, idx, .not φ, hfree, h => by
    simp only [dropVarFOMSO, IsSimplifiedMSO]; exact isSimplifiedMSO_dropVarFOMSO idx φ hfree h
  | _, _, idx, .and φ ψ, hfree, h | _, _, idx, .or φ ψ, hfree, h
  | _, _, idx, .imp φ ψ, hfree, h => by
    simp only [dropVarFOMSO, IsSimplifiedMSO]
    exact ⟨isSimplifiedMSO_dropVarFOMSO idx φ _ h.1, isSimplifiedMSO_dropVarFOMSO idx ψ _ h.2⟩
  | _, _, idx, .exFO φ, hfree, h | _, _, idx, .allFO φ, hfree, h => by
    obtain ⟨hs, hlast, hbin⟩ := h
    simp only [dropVarFOMSO, IsSimplifiedMSO]; change hasFreeFO idx.castSucc φ = false at hfree
    refine ⟨isSimplifiedMSO_dropVarFOMSO idx.castSucc φ hfree hs, ?_, ?_⟩
    · have h1 := hasFreeFO_dropVarFOMSO idx.castSucc (Fin.last _) φ hfree hlast
      rwa [predAboveMSO_castSucc_last] at h1
    · cases φ with
      | not _ => exact False.elim hbin
      | and φ₁ φ₂ | or φ₁ φ₂ | imp φ₁ φ₂ =>
        simp only [dropVarFOMSO]; simp only [hasFreeFO, Bool.or_eq_false_iff] at hfree
        have h1 := hasFreeFO_dropVarFOMSO idx.castSucc (Fin.last _) φ₁ hfree.1 hbin.1
        have h2 := hasFreeFO_dropVarFOMSO idx.castSucc (Fin.last _) φ₂ hfree.2 hbin.2
        rw [predAboveMSO_castSucc_last] at h1 h2; exact ⟨h1, h2⟩
      | eq _ _ | lt _ _ | predL _ | predR _ | mem _ _ | top | bot
      | exFO _ | allFO _ | exSO _ | allSO _ => simp only [dropVarFOMSO]
  | _, _, idx, .exSO φ, hfree, h | _, _, idx, .allSO φ, hfree, h => by
    obtain ⟨hs, hlast, hbin⟩ := h
    simp only [dropVarFOMSO, IsSimplifiedMSO]; change hasFreeFO idx φ = false at hfree
    refine ⟨isSimplifiedMSO_dropVarFOMSO idx φ hfree hs,
      hasFreeSO_dropVarFOMSO idx (Fin.last _) φ hfree hlast, ?_⟩
    cases φ with
    | not _ => exact False.elim hbin
    | and φ₁ φ₂ | or φ₁ φ₂ | imp φ₁ φ₂ =>
      simp only [dropVarFOMSO]; simp only [hasFreeFO, Bool.or_eq_false_iff] at hfree
      exact ⟨hasFreeSO_dropVarFOMSO _ _ φ₁ hfree.1 hbin.1,
        hasFreeSO_dropVarFOMSO _ _ φ₂ hfree.2 hbin.2⟩
    | eq _ _ | lt _ _ | predL _ | predR _ | mem _ _ | top | bot
    | exFO _ | allFO _ | exSO _ | allSO _ => simp only [dropVarFOMSO]

mutual
  private theorem isSimplifiedMSO_pushExFOMSO :
      ∀ {r s : ℕ} (φ : MSOFormula r (s + 1)), IsSimplifiedMSO φ → IsSimplifiedMSO (pushExFOMSO φ)
    | _, s, φ, hs => by
      rw [pushExFOMSO]; split_ifs with h0
      · exact isSimplifiedMSO_dropVarFOMSO (Fin.last s) φ h0 hs
      · have htrue : hasFreeFO (Fin.last s) φ = true := Bool.eq_true_of_not_eq_false h0
        cases φ with
        | and φ₁ φ₂ | or φ₁ φ₂ | imp φ₁ φ₂ =>
          simp only; split_ifs with h2 h1
          · simp only [IsSimplifiedMSO]
            first
            | exact ⟨isSimplifiedMSO_pushExFOMSO φ₁ hs.1, isSimplifiedMSO_dropVarFOMSO _ φ₂ h2 hs.2⟩
            | exact ⟨isSimplifiedMSO_pushAllFOMSO φ₁ hs.1,
                isSimplifiedMSO_dropVarFOMSO _ φ₂ h2 hs.2⟩
          · exact ⟨isSimplifiedMSO_dropVarFOMSO _ φ₁ h1 hs.1, isSimplifiedMSO_pushExFOMSO φ₂ hs.2⟩
          · exact ⟨hs, htrue, Bool.eq_true_of_not_eq_false h1, Bool.eq_true_of_not_eq_false h2⟩
        | not ψ => exact isSimplifiedMSO_pushAllFOMSO ψ hs
        | eq _ _ | lt _ _ | predL _ | predR _ | mem _ _ | top | bot
        | exFO _ | allFO _ | exSO _ | allSO _ => exact ⟨hs, htrue, trivial⟩

  private theorem isSimplifiedMSO_pushAllFOMSO :
      ∀ {r s : ℕ} (φ : MSOFormula r (s + 1)), IsSimplifiedMSO φ → IsSimplifiedMSO (pushAllFOMSO φ)
    | _, s, φ, hs => by
      rw [pushAllFOMSO]; split_ifs with h0
      · exact isSimplifiedMSO_dropVarFOMSO (Fin.last s) φ h0 hs
      · have htrue : hasFreeFO (Fin.last s) φ = true := Bool.eq_true_of_not_eq_false h0
        cases φ with
        | and φ₁ φ₂ | or φ₁ φ₂ | imp φ₁ φ₂ =>
          simp only; split_ifs with h2 h1
          · simp only [IsSimplifiedMSO]
            first
            | exact ⟨isSimplifiedMSO_pushAllFOMSO φ₁ hs.1,
                isSimplifiedMSO_dropVarFOMSO _ φ₂ h2 hs.2⟩
            | exact ⟨isSimplifiedMSO_pushExFOMSO φ₁ hs.1, isSimplifiedMSO_dropVarFOMSO _ φ₂ h2 hs.2⟩
          · exact ⟨isSimplifiedMSO_dropVarFOMSO _ φ₁ h1 hs.1, isSimplifiedMSO_pushAllFOMSO φ₂ hs.2⟩
          · exact ⟨hs, htrue, Bool.eq_true_of_not_eq_false h1, Bool.eq_true_of_not_eq_false h2⟩
        | not ψ => exact isSimplifiedMSO_pushExFOMSO ψ hs
        | eq _ _ | lt _ _ | predL _ | predR _ | mem _ _ | top | bot
        | exFO _ | allFO _ | exSO _ | allSO _ => exact ⟨hs, htrue, trivial⟩

  private theorem isSimplifiedMSO_pushExSOMSO :
      ∀ {r s : ℕ} (φ : MSOFormula (r + 1) s), IsSimplifiedMSO φ → IsSimplifiedMSO (pushExSOMSO φ)
    | r, _, φ, hs => by
      rw [pushExSOMSO]; split_ifs with h0
      · exact isSimplifiedMSO_dropVarSOMSO (Fin.last r) φ h0 hs
      · have htrue : hasFreeSO (Fin.last r) φ = true := Bool.eq_true_of_not_eq_false h0
        cases φ with
        | and φ₁ φ₂ | or φ₁ φ₂ | imp φ₁ φ₂ =>
          simp only; split_ifs with h2 h1
          · simp only [IsSimplifiedMSO]
            first
            | exact ⟨isSimplifiedMSO_pushExSOMSO φ₁ hs.1, isSimplifiedMSO_dropVarSOMSO _ φ₂ h2 hs.2⟩
            | exact ⟨isSimplifiedMSO_pushAllSOMSO φ₁ hs.1,
                isSimplifiedMSO_dropVarSOMSO _ φ₂ h2 hs.2⟩
          · exact ⟨isSimplifiedMSO_dropVarSOMSO _ φ₁ h1 hs.1, isSimplifiedMSO_pushExSOMSO φ₂ hs.2⟩
          · exact ⟨hs, htrue, Bool.eq_true_of_not_eq_false h1, Bool.eq_true_of_not_eq_false h2⟩
        | not ψ => exact isSimplifiedMSO_pushAllSOMSO ψ hs
        | eq _ _ | lt _ _ | predL _ | predR _ | mem _ _ | top | bot
        | exFO _ | allFO _ | exSO _ | allSO _ => exact ⟨hs, htrue, trivial⟩

  private theorem isSimplifiedMSO_pushAllSOMSO :
      ∀ {r s : ℕ} (φ : MSOFormula (r + 1) s), IsSimplifiedMSO φ → IsSimplifiedMSO (pushAllSOMSO φ)
    | r, _, φ, hs => by
      rw [pushAllSOMSO]; split_ifs with h0
      · exact isSimplifiedMSO_dropVarSOMSO (Fin.last r) φ h0 hs
      · have htrue : hasFreeSO (Fin.last r) φ = true := Bool.eq_true_of_not_eq_false h0
        cases φ with
        | and φ₁ φ₂ | or φ₁ φ₂ | imp φ₁ φ₂ =>
          simp only; split_ifs with h2 h1
          · simp only [IsSimplifiedMSO]
            first
            | exact ⟨isSimplifiedMSO_pushAllSOMSO φ₁ hs.1,
                isSimplifiedMSO_dropVarSOMSO _ φ₂ h2 hs.2⟩
            | exact ⟨isSimplifiedMSO_pushExSOMSO φ₁ hs.1, isSimplifiedMSO_dropVarSOMSO _ φ₂ h2 hs.2⟩
          · exact ⟨isSimplifiedMSO_dropVarSOMSO _ φ₁ h1 hs.1, isSimplifiedMSO_pushAllSOMSO φ₂ hs.2⟩
          · exact ⟨hs, htrue, Bool.eq_true_of_not_eq_false h1, Bool.eq_true_of_not_eq_false h2⟩
        | not ψ => exact isSimplifiedMSO_pushExSOMSO ψ hs
        | eq _ _ | lt _ _ | predL _ | predR _ | mem _ _ | top | bot
        | exFO _ | allFO _ | exSO _ | allSO _ => exact ⟨hs, htrue, trivial⟩
end

private theorem isSimplifiedMSO_simplifyMSO :
    ∀ {r s : ℕ} (φ : MSOFormula r s), IsSimplifiedMSO (simplifyMSO φ)
  | _, _, .eq _ _ | _, _, .lt _ _ | _, _, .predL _ | _, _, .predR _
  | _, _, .mem _ _ | _, _, .top | _, _, .bot => trivial
  | _, _, .not φ => isSimplifiedMSO_simplifyMSO φ
  | _, _, .and φ ψ | _, _, .or φ ψ | _, _, .imp φ ψ =>
    ⟨isSimplifiedMSO_simplifyMSO φ, isSimplifiedMSO_simplifyMSO ψ⟩
  | _, _, .exFO φ => isSimplifiedMSO_pushExFOMSO (simplifyMSO φ) (isSimplifiedMSO_simplifyMSO φ)
  | _, _, .allFO φ => isSimplifiedMSO_pushAllFOMSO (simplifyMSO φ) (isSimplifiedMSO_simplifyMSO φ)
  | _, _, .exSO φ => isSimplifiedMSO_pushExSOMSO (simplifyMSO φ) (isSimplifiedMSO_simplifyMSO φ)
  | _, _, .allSO φ => isSimplifiedMSO_pushAllSOMSO (simplifyMSO φ) (isSimplifiedMSO_simplifyMSO φ)

private def numFreeMSO {r s : ℕ} (φ : MSOFormula r s) : ℕ :=
  (Finset.univ.filter fun X : Fin r ↦ hasFreeSO X φ = true).card +
    (Finset.univ.filter fun i : Fin s ↦ hasFreeFO i φ = true).card

private def hasBinMSO : ∀ {r s : ℕ}, MSOFormula r s → Bool
  | _, _, .and _ _ | _, _, .or _ _ | _, _, .imp _ _ => true
  | _, _, .not φ | _, _, .exFO φ | _, _, .allFO φ | _, _, .exSO φ | _, _, .allSO φ => hasBinMSO φ
  | _, _, _ => false

private theorem card_filter_succ_of_last {n : ℕ} (p : Fin (n + 1) → Bool)
    (hlast : p (Fin.last n) = true) :
    (Finset.univ.filter fun j : Fin (n + 1) ↦ p j = true).card =
      (Finset.univ.filter fun i : Fin n ↦ p i.castSucc = true).card + 1 := by
  let S := Finset.univ.filter fun j : Fin (n + 1) ↦ p j = true
  let T := (Finset.univ.filter fun i : Fin n ↦ p i.castSucc = true).image Fin.castSucc
  have hS : S = insert (Fin.last n) T := by
    ext j
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_image]
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp [hlast]
    · constructor
      · intro hi; exact Or.inr ⟨i, hi, rfl⟩
      · rintro (h | ⟨i', _, heq⟩)
        · exact absurd h (Fin.castSucc_ne_last i)
        · exact Fin.castSucc_injective _ heq ▸ ‹p i'.castSucc = true›
  have hnotmem : Fin.last n ∉ T := by
    simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨i, _, hi⟩; exact Fin.castSucc_ne_last i hi
  change S.card = _
  rw [hS, Finset.card_insert_of_notMem hnotmem,
    Finset.card_image_of_injective _ (Fin.castSucc_injective n)]

private theorem numFreeMSO_atom_le_two {r s : ℕ} (φ : MSOFormula r s)
    (hatom : φ = .top ∨ φ = .bot ∨ (∃ i, φ = .predL i) ∨ (∃ i, φ = .predR i) ∨
      (∃ i j, φ = .eq i j) ∨ (∃ i j, φ = .lt i j) ∨ (∃ X i, φ = .mem X i)) :
    numFreeMSO φ ≤ 2 := by
  rcases hatom with rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨X, i, rfl⟩
  · simp [numFreeMSO, hasFreeSO, hasFreeFO]
  · simp [numFreeMSO, hasFreeSO, hasFreeFO]
  · have h0 : (Finset.univ.filter fun A : Fin r ↦
        hasFreeSO A (.predL i : MSOFormula r s) = true).card = 0 := by simp [hasFreeSO]
    have hsub : (Finset.univ.filter fun a : Fin s ↦
        hasFreeFO a (.predL i : MSOFormula r s) = true) ⊆ {i} :=
      fun a ha ↦ by simp [hasFreeFO] at ha; simp [ha]
    have c2 := (Finset.card_le_card hsub).trans (Finset.card_singleton i).le
    change _ + _ ≤ 2; omega
  · have h0 : (Finset.univ.filter fun A : Fin r ↦
        hasFreeSO A (.predR i : MSOFormula r s) = true).card = 0 := by simp [hasFreeSO]
    have hsub : (Finset.univ.filter fun a : Fin s ↦
        hasFreeFO a (.predR i : MSOFormula r s) = true) ⊆ {i} :=
      fun a ha ↦ by simp [hasFreeFO] at ha; simp [ha]
    have c2 := (Finset.card_le_card hsub).trans (Finset.card_singleton i).le
    change _ + _ ≤ 2; omega
  · have h0 : (Finset.univ.filter fun A : Fin r ↦
        hasFreeSO A (.eq i j : MSOFormula r s) = true).card = 0 := by simp [hasFreeSO]
    have hsub : (Finset.univ.filter fun a : Fin s ↦
        hasFreeFO a (.eq i j : MSOFormula r s) = true) ⊆ {i, j} := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hasFreeFO, Bool.or_eq_true,
        decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      rcases ha with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
    have c2 := (Finset.card_le_card hsub).trans Finset.card_le_two
    change _ + _ ≤ 2; omega
  · have h0 : (Finset.univ.filter fun A : Fin r ↦
        hasFreeSO A (.lt i j : MSOFormula r s) = true).card = 0 := by simp [hasFreeSO]
    have hsub : (Finset.univ.filter fun a : Fin s ↦
        hasFreeFO a (.lt i j : MSOFormula r s) = true) ⊆ {i, j} := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hasFreeFO, Bool.or_eq_true,
        decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      rcases ha with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
    have c2 := (Finset.card_le_card hsub).trans Finset.card_le_two
    change _ + _ ≤ 2; omega
  · have h1 : (Finset.univ.filter fun A : Fin r ↦ hasFreeSO A (.mem X i : MSOFormula r s) = true) ⊆
        {X} := fun A hA ↦ by simp [hasFreeSO] at hA; simp [hA]
    have h2 : (Finset.univ.filter fun a : Fin s ↦ hasFreeFO a (.mem X i : MSOFormula r s) = true) ⊆
        {i} := fun a ha ↦ by simp [hasFreeFO] at ha; simp [ha]
    have c1 := (Finset.card_le_card h1).trans (Finset.card_singleton X).le
    have c2 := (Finset.card_le_card h2).trans (Finset.card_singleton i).le
    change _ + _ ≤ 2; omega

private theorem numFreeMSO_bin_le {r s : ℕ} (φ ψ : MSOFormula r s) :
    numFreeMSO (.and φ ψ) ≤ numFreeMSO φ + numFreeMSO ψ := by
  have uSO :
      (Finset.univ.filter fun X : Fin r ↦ hasFreeSO X (.and φ ψ) = true) =
        (Finset.univ.filter fun X : Fin r ↦ hasFreeSO X φ = true) ∪
          (Finset.univ.filter fun X : Fin r ↦ hasFreeSO X ψ = true) := by
    ext X; simp [hasFreeSO, Bool.or_eq_true]
  have uFO :
      (Finset.univ.filter fun i : Fin s ↦ hasFreeFO i (.and φ ψ) = true) =
        (Finset.univ.filter fun i : Fin s ↦ hasFreeFO i φ = true) ∪
          (Finset.univ.filter fun i : Fin s ↦ hasFreeFO i ψ = true) := by
    ext i; simp [hasFreeFO, Bool.or_eq_true]
  simp only [numFreeMSO]; rw [uSO, uFO]
  have c1 := Finset.card_union_le
    (Finset.univ.filter fun X : Fin r ↦ hasFreeSO X φ = true)
    (Finset.univ.filter fun X : Fin r ↦ hasFreeSO X ψ = true)
  have c2 := Finset.card_union_le
    (Finset.univ.filter fun i : Fin s ↦ hasFreeFO i φ = true)
    (Finset.univ.filter fun i : Fin s ↦ hasFreeFO i ψ = true)
  omega

private theorem two_mul_qr_add_numFreeMSO_le_of_atom {r s : ℕ} (θ : MSOFormula r s)
    (hatom : θ = .top ∨ θ = .bot ∨ (∃ i, θ = .predL i) ∨ (∃ i, θ = .predR i) ∨
      (∃ i j, θ = .eq i j) ∨ (∃ i j, θ = .lt i j) ∨ (∃ X i, θ = .mem X i)) :
    2 * θ.qr + numFreeMSO θ ≤ θ.size + 1 ∧ numFreeMSO θ + θ.qr ≤ 2 := by
  have h1 := numFreeMSO_atom_le_two θ hatom; have h2 := θ.one_le_size
  rcases hatom with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
    exact ⟨by rw [MSOFormula.qr]; omega, by rw [MSOFormula.qr]; omega⟩

private theorem numFreeMSO_exFO {r s : ℕ} (φ : MSOFormula r (s + 1))
    (hl : hasFreeFO (Fin.last s) φ = true) : numFreeMSO (.exFO φ) + 1 = numFreeMSO φ := by
  have hc := card_filter_succ_of_last (fun j ↦ hasFreeFO j φ) hl
  change (Finset.univ.filter fun X : Fin r ↦ hasFreeSO X φ = true).card +
    ((Finset.univ.filter fun i : Fin s ↦ hasFreeFO i.castSucc φ = true).card + 1) =
    (Finset.univ.filter fun X : Fin r ↦ hasFreeSO X φ = true).card +
      (Finset.univ.filter fun j : Fin (s + 1) ↦ hasFreeFO j φ = true).card
  rw [hc]

private theorem numFreeMSO_exSO {r s : ℕ} (φ : MSOFormula (r + 1) s)
    (hl : hasFreeSO (Fin.last r) φ = true) : numFreeMSO (.exSO φ) + 1 = numFreeMSO φ := by
  have hc := card_filter_succ_of_last (fun j ↦ hasFreeSO j φ) hl
  change ((Finset.univ.filter fun X : Fin r ↦ hasFreeSO X.castSucc φ = true).card +
    (Finset.univ.filter fun i : Fin s ↦ hasFreeFO i φ = true).card) + 1 =
    (Finset.univ.filter fun j : Fin (r + 1) ↦ hasFreeSO j φ = true).card +
      (Finset.univ.filter fun i : Fin s ↦ hasFreeFO i φ = true).card
  rw [hc]; omega

private theorem two_mul_qr_add_numFreeMSO_le_size_add_one :
    ∀ {r s : ℕ} (θ : MSOFormula r s), IsSimplifiedMSO θ → 2 * θ.qr + numFreeMSO θ ≤ θ.size + 1
  | _, _, .eq _ _, _ | _, _, .lt _ _, _ | _, _, .predL _, _ | _, _, .predR _, _
  | _, _, .mem _ _, _ | _, _, .top, _ | _, _, .bot, _ =>
    (two_mul_qr_add_numFreeMSO_le_of_atom _ (by simp)).1
  | _, _, .not φ, hs => by
    have ih := two_mul_qr_add_numFreeMSO_le_size_add_one φ hs
    change 2 * φ.qr + numFreeMSO φ ≤ φ.size + 1 + 1; omega
  | _, _, .and φ ψ, hs | _, _, .or φ ψ, hs | _, _, .imp φ ψ, hs => by
    have ih₁ := two_mul_qr_add_numFreeMSO_le_size_add_one φ hs.1
    have ih₂ := two_mul_qr_add_numFreeMSO_le_size_add_one ψ hs.2
    have hcard := numFreeMSO_bin_le φ ψ
    change 2 * max φ.qr ψ.qr + numFreeMSO (.and φ ψ) ≤ φ.size + ψ.size + 1 + 1; omega
  | _, _, .exFO φ, hs | _, _, .allFO φ, hs => by
    have ih := two_mul_qr_add_numFreeMSO_le_size_add_one φ hs.1
    have hn := numFreeMSO_exFO φ hs.2.1
    change 2 * (φ.qr + 1) + numFreeMSO (.exFO φ) ≤ φ.size + 1 + 1; omega
  | _, _, .exSO φ, hs | _, _, .allSO φ, hs => by
    have ih := two_mul_qr_add_numFreeMSO_le_size_add_one φ hs.1
    have hn := numFreeMSO_exSO φ hs.2.1
    change 2 * (φ.qr + 1) + numFreeMSO (.exSO φ) ≤ φ.size + 1 + 1; omega

private theorem numFreeMSO_add_qr_le_two_of_hasBinMSO_false :
    ∀ {r s : ℕ} (θ : MSOFormula r s), IsSimplifiedMSO θ → hasBinMSO θ = false →
      numFreeMSO θ + θ.qr ≤ 2
  | _, _, .eq _ _, _, _ | _, _, .lt _ _, _, _ | _, _, .predL _, _, _ | _, _, .predR _, _, _
  | _, _, .mem _ _, _, _ | _, _, .top, _, _ | _, _, .bot, _, _ =>
    (two_mul_qr_add_numFreeMSO_le_of_atom _ (by simp)).2
  | _, _, .not φ, hs, hbin => numFreeMSO_add_qr_le_two_of_hasBinMSO_false φ hs hbin
  | _, _, .and _ _, _, hbin | _, _, .or _ _, _, hbin | _, _, .imp _ _, _, hbin => by
    simp [hasBinMSO] at hbin
  | _, _, .exFO φ, hs, hbin | _, _, .allFO φ, hs, hbin => by
    have ih := numFreeMSO_add_qr_le_two_of_hasBinMSO_false φ hs.1 hbin
    have hn := numFreeMSO_exFO φ hs.2.1; change numFreeMSO (.exFO φ) + (φ.qr + 1) ≤ 2; omega
  | _, _, .exSO φ, hs, hbin | _, _, .allSO φ, hs, hbin => by
    have ih := numFreeMSO_add_qr_le_two_of_hasBinMSO_false φ hs.1 hbin
    have hn := numFreeMSO_exSO φ hs.2.1; change numFreeMSO (.exSO φ) + (φ.qr + 1) ≤ 2; omega

private def HasSharedFreeVarMSO {r s : ℕ} (φ ψ : MSOFormula r s) : Prop :=
  (∃ X : Fin r, hasFreeSO X φ = true ∧ hasFreeSO X ψ = true) ∨
    (∃ i : Fin s, hasFreeFO i φ = true ∧ hasFreeFO i ψ = true) ∨
    ((∀ X : Fin r, hasFreeSO X φ = false ∧ hasFreeSO X ψ = false) ∧
      (∀ i : Fin s, hasFreeFO i φ = false ∧ hasFreeFO i ψ = false))

private def TopBinValidMSO : ∀ {r s : ℕ}, MSOFormula r s → Prop
  | _, _, .eq _ _ | _, _, .lt _ _ | _, _, .predL _ | _, _, .predR _
  | _, _, .mem _ _ | _, _, .top | _, _, .bot => True
  | _, _, .not φ => TopBinValidMSO φ
  | _, _, .exFO φ | _, _, .allFO φ | _, _, .exSO φ | _, _, .allSO φ => TopBinValidMSO φ
  | _, _, .and φ ψ | _, _, .or φ ψ | _, _, .imp φ ψ => HasSharedFreeVarMSO φ ψ

mutual
  private theorem topBinValidMSO_of_quantFO :
      ∀ {r s : ℕ} (φ : MSOFormula r (s + 1)), IsSimplifiedMSO (.exFO φ) → TopBinValidMSO φ
    | _, _, .eq _ _, _ | _, _, .lt _ _, _ | _, _, .predL _, _ | _, _, .predR _, _
    | _, _, .mem _ _, _ | _, _, .top, _ | _, _, .bot, _ => trivial
    | _, _, .not _, hs => False.elim hs.2.2
    | _, s, .and _ _, hs | _, s, .or _ _, hs | _, s, .imp _ _, hs =>
      Or.inr (Or.inl ⟨Fin.last s, hs.2.2⟩)
    | _, _, .exFO ψ, hs | _, _, .allFO ψ, hs => topBinValidMSO_of_quantFO ψ hs.1
    | _, _, .exSO ψ, hs | _, _, .allSO ψ, hs => topBinValidMSO_of_quantSO ψ hs.1

  private theorem topBinValidMSO_of_quantSO :
      ∀ {r s : ℕ} (φ : MSOFormula (r + 1) s), IsSimplifiedMSO (.exSO φ) → TopBinValidMSO φ
    | _, _, .eq _ _, _ | _, _, .lt _ _, _ | _, _, .predL _, _ | _, _, .predR _, _
    | _, _, .mem _ _, _ | _, _, .top, _ | _, _, .bot, _ => trivial
    | _, _, .not _, hs => False.elim hs.2.2
    | r, _, .and _ _, hs | r, _, .or _ _, hs | r, _, .imp _ _, hs =>
      Or.inl ⟨Fin.last r, hs.2.2⟩
    | _, _, .exSO ψ, hs | _, _, .allSO ψ, hs => topBinValidMSO_of_quantSO ψ hs.1
    | _, _, .exFO ψ, hs | _, _, .allFO ψ, hs => topBinValidMSO_of_quantFO ψ hs.1
end

private theorem topBinValidMSO_of_sentence :
    ∀ (θ : MSOFormula 0 0), IsSimplifiedMSO θ → TopBinValidMSO θ
  | .eq _ _, _ | .lt _ _, _ | .predL _, _ | .predR _, _ | .mem _ _, _
  | .top, _ | .bot, _ => trivial
  | .not φ, hs => topBinValidMSO_of_sentence φ hs
  | .and _ _, _ | .or _ _, _ | .imp _ _, _ =>
    Or.inr (Or.inr ⟨fun X ↦ X.elim0, fun i ↦ i.elim0⟩)
  | .exFO φ, hs | .allFO φ, hs => topBinValidMSO_of_quantFO φ hs
  | .exSO φ, hs | .allSO φ, hs => topBinValidMSO_of_quantSO φ hs

private theorem numFreeMSO_bin_le_of_shared {r s : ℕ} {φ ψ : MSOFormula r s}
    (hsh : HasSharedFreeVarMSO φ ψ) :
    numFreeMSO (.and φ ψ) + 1 ≤ numFreeMSO φ + numFreeMSO ψ ∨ numFreeMSO (.and φ ψ) = 0 := by
  have uSO :
      (Finset.univ.filter fun X : Fin r ↦ hasFreeSO X (.and φ ψ) = true) =
        (Finset.univ.filter fun X : Fin r ↦ hasFreeSO X φ = true) ∪
          (Finset.univ.filter fun X : Fin r ↦ hasFreeSO X ψ = true) := by
    ext X; simp [hasFreeSO, Bool.or_eq_true]
  have uFO :
      (Finset.univ.filter fun i : Fin s ↦ hasFreeFO i (.and φ ψ) = true) =
        (Finset.univ.filter fun i : Fin s ↦ hasFreeFO i φ = true) ∪
          (Finset.univ.filter fun i : Fin s ↦ hasFreeFO i ψ = true) := by
    ext i; simp [hasFreeFO, Bool.or_eq_true]
  rcases hsh with ⟨X, hX₁, hX₂⟩ | ⟨i, hi₁, hi₂⟩ | ⟨hnoneSO, hnoneFO⟩
  · left
    let A := Finset.univ.filter fun a : Fin r ↦ hasFreeSO a φ = true
    let B := Finset.univ.filter fun a : Fin r ↦ hasFreeSO a ψ = true
    have hpos : 1 ≤ (A ∩ B).card := Finset.card_pos.mpr ⟨X, by simp [A, B, hX₁, hX₂]⟩
    have hcard := Finset.card_union_add_card_inter A B; dsimp only [A, B] at hpos hcard
    have hFO := Finset.card_union_le
      (Finset.univ.filter fun i : Fin s ↦ hasFreeFO i φ = true)
      (Finset.univ.filter fun i : Fin s ↦ hasFreeFO i ψ = true)
    simp only [numFreeMSO]; rw [uSO, uFO]; omega
  · left
    let A := Finset.univ.filter fun a : Fin s ↦ hasFreeFO a φ = true
    let B := Finset.univ.filter fun a : Fin s ↦ hasFreeFO a ψ = true
    have hpos : 1 ≤ (A ∩ B).card := Finset.card_pos.mpr ⟨i, by simp [A, B, hi₁, hi₂]⟩
    have hcard := Finset.card_union_add_card_inter A B; dsimp only [A, B] at hpos hcard
    have hSO := Finset.card_union_le
      (Finset.univ.filter fun X : Fin r ↦ hasFreeSO X φ = true)
      (Finset.univ.filter fun X : Fin r ↦ hasFreeSO X ψ = true)
    simp only [numFreeMSO]; rw [uSO, uFO]; omega
  · right
    have eSO : (Finset.univ.filter fun X : Fin r ↦ hasFreeSO X (.and φ ψ) = true) = ∅ := by
      ext X; simp [(hnoneSO X).1, (hnoneSO X).2, hasFreeSO]
    have eFO : (Finset.univ.filter fun i : Fin s ↦ hasFreeFO i (.and φ ψ) = true) = ∅ := by
      ext i; simp [(hnoneFO i).1, (hnoneFO i).2, hasFreeFO]
    simp [numFreeMSO, eSO, eFO]

private theorem two_mul_qr_add_numFreeMSO_le_size_of_topBin :
    ∀ {r s : ℕ} (θ : MSOFormula r s), IsSimplifiedMSO θ → hasBinMSO θ = true →
      TopBinValidMSO θ → 2 * θ.qr + numFreeMSO θ ≤ θ.size
  | _, _, .eq _ _, _, hbin, _ | _, _, .lt _ _, _, hbin, _ | _, _, .predL _, _, hbin, _
  | _, _, .predR _, _, hbin, _ | _, _, .mem _ _, _, hbin, _ | _, _, .top, _, hbin, _
  | _, _, .bot, _, hbin, _ => by simp [hasBinMSO] at hbin
  | _, _, .not φ, hs, hbin, htop => by
    have ih := two_mul_qr_add_numFreeMSO_le_size_of_topBin φ hs hbin htop
    change 2 * φ.qr + numFreeMSO φ ≤ φ.size + 1; omega
  | _, _, .exFO φ, hs, hbin, htop | _, _, .allFO φ, hs, hbin, htop => by
    have ih := two_mul_qr_add_numFreeMSO_le_size_of_topBin φ hs.1 hbin htop
    have hn := numFreeMSO_exFO φ hs.2.1
    change 2 * (φ.qr + 1) + numFreeMSO (.exFO φ) ≤ φ.size + 1; omega
  | _, _, .exSO φ, hs, hbin, htop | _, _, .allSO φ, hs, hbin, htop => by
    have ih := two_mul_qr_add_numFreeMSO_le_size_of_topBin φ hs.1 hbin htop
    have hn := numFreeMSO_exSO φ hs.2.1
    change 2 * (φ.qr + 1) + numFreeMSO (.exSO φ) ≤ φ.size + 1; omega
  | _, _, .and φ ψ, hs, _, htop | _, _, .or φ ψ, hs, _, htop | _, _, .imp φ ψ, hs, _, htop => by
    have ih₁ := two_mul_qr_add_numFreeMSO_le_size_add_one φ hs.1
    have ih₂ := two_mul_qr_add_numFreeMSO_le_size_add_one ψ hs.2
    have h1 := φ.one_le_size; have h2 := ψ.one_le_size
    have hsh := numFreeMSO_bin_le_of_shared htop
    change 2 * max φ.qr ψ.qr + numFreeMSO (.and φ ψ) ≤ φ.size + ψ.size + 1; omega

/-- **Lemma 1 (`2n-lemma`, MSO part)**: every sentence $\varphi \in \MSO[2n]$ is logically
equivalent on $\Sigma^+$ to a sentence $\psi \in \MSO_n$. -/
theorem exists_equiv_msorankFragment_of_msoFragment {n : ℕ} {φ : MSOFormula 0 0}
    (hφ : φ ∈ MSOFragment (2 * n)) :
    ∃ ψ ∈ MSORankFragment n, ∀ w : Word, ψ.Sat w ↔ φ.Sat w := by
  refine ⟨simplifyMSO φ, ?_, fun w ↦ eval_simplifyMSO w φ Fin.elim0 Fin.elim0⟩
  have hle := two_mul_qr_add_numFreeMSO_le_size_add_one (simplifyMSO φ)
    (isSimplifiedMSO_simplifyMSO φ)
  have hsize := size_simplifyMSO φ; have hmem : φ.size ≤ 2 * n := hφ
  change (simplifyMSO φ).qr ≤ n; omega

/-- Odd-size extension of Lemma 1 for MSO: for $m \ne 1$, every sentence
$\varphi \in \MSO[2m+1]$ is logically equivalent on $\Sigma^+$ to a sentence $\psi \in \MSO_m$. -/
theorem exists_equiv_msorankFragment_of_msoFragment_odd {m : ℕ} (hm : m ≠ 1) {φ : MSOFormula 0 0}
    (hφ : φ ∈ MSOFragment (2 * m + 1)) :
    ∃ ψ ∈ MSORankFragment m, ∀ w : Word, ψ.Sat w ↔ φ.Sat w := by
  refine ⟨simplifyMSO φ, ?_, fun w ↦ eval_simplifyMSO w φ Fin.elim0 Fin.elim0⟩
  let θ := simplifyMSO φ; have hs := isSimplifiedMSO_simplifyMSO φ
  have hsz : θ.size ≤ 2 * m + 1 := (size_simplifyMSO φ).trans hφ
  change θ.qr ≤ m
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have h1 := two_mul_qr_add_numFreeMSO_le_size_add_one θ hs
    have hqr_le : θ.qr ≤ 1 := by omega
    rcases Nat.eq_zero_or_pos θ.qr with h0 | hpos
    · exact h0.le
    · exfalso
      cases hθ : simplifyMSO φ with
      | eq _ _ | lt _ _ | predL _ | predR _ | mem _ _ | top | bot =>
        simp [θ, hθ, MSOFormula.qr] at hpos
      | not ψ => have := ψ.one_le_size; simp [θ, hθ, MSOFormula.size] at hsz; omega
      | and ψ _ | or ψ _ | imp ψ _ =>
        have := ψ.one_le_size; simp [θ, hθ, MSOFormula.size] at hsz; omega
      | exFO ψ | allFO ψ | exSO ψ | allSO ψ =>
        have := ψ.one_le_size; simp [θ, hθ, MSOFormula.size] at hsz; omega
  · have hm2 : 2 ≤ m := by omega
    by_cases hbin : hasBinMSO θ = true
    · have h2 := two_mul_qr_add_numFreeMSO_le_size_of_topBin θ hs hbin
        (topBinValidMSO_of_sentence θ hs); omega
    · have hfalse : hasBinMSO θ = false := Bool.not_eq_true _ ▸ hbin
      have h3 := numFreeMSO_add_qr_le_two_of_hasBinMSO_false θ hs hfalse; omega

/-- **Corollary 2 (`sizeNL`, MSO definability part)**: $\mathrm{DN}(\MSO[2n]) \le N_{\MSO_n}$. -/
theorem defNumMSO_msoFragment_two_mul_le (n : ℕ) :
    defNumMSO (MSOFragment (2 * n)) ≤ numTypesMSO (MSORankFragment n) := by
  refine csSup_le' ?_
  rintro _ ⟨w, ⟨φ, hφ, hdef⟩, rfl⟩
  obtain ⟨ψ, hψ, heq⟩ := exists_equiv_msorankFragment_of_msoFragment hφ
  have hdef' : DefinesWordMSO ψ w :=
    ⟨(heq w).mpr hdef.1, fun v hv ↦ hdef.2 v ((heq v).mp hv)⟩
  have hle : w.len ≤ defNumMSO (MSORankFragment n) :=
    le_csSup ⟨numTypesMSO (MSORankFragment n), by
      rintro _ ⟨u, ⟨χ, hχ, hdu⟩, rfl⟩
      rw [← (minModelLenMSO_eq_and_maxModelLenMSO_eq_of_defines hdu).1]
      exact minModelLenMSO_le_numTypesMSO n hχ⟩ ⟨w, ⟨ψ, hψ, hdef'⟩, rfl⟩
  exact hle.trans (defNumMSO_msorankFragment_le n)

/-- **Corollary 2 (`sizeNL`, MSO Löwenheim–Skolem part)**:
$\mathrm{LS}(\MSO[2n]) \le N_{\MSO_n}$. -/
theorem lsNumMSO_msoFragment_two_mul_le (n : ℕ) :
    lsNumMSO (MSOFragment (2 * n)) ≤ numTypesMSO (MSORankFragment n) := by
  refine csSup_le' ?_
  rintro _ ⟨φ, hφ, rfl⟩
  obtain ⟨ψ, hψ, heq⟩ := exists_equiv_msorankFragment_of_msoFragment hφ
  have hset : {m : ℕ | ∃ w : Word, w.len = m ∧ φ.Sat w} =
      {m : ℕ | ∃ w : Word, w.len = m ∧ ψ.Sat w} := by ext m; simp [heq]
  change sInf {m : ℕ | ∃ w : Word, w.len = m ∧ φ.Sat w} ≤ _
  rw [hset]; exact minModelLenMSO_le_numTypesMSO n hψ

/-- **Corollary 2 (`sizeNL`, MSO Hanf part)**: $\mathrm{H}(\MSO[2n]) \le N_{\MSO_n}$. -/
theorem hanfNumMSO_msoFragment_two_mul_le (n : ℕ) :
    hanfNumMSO (MSOFragment (2 * n)) ≤ numTypesMSO (MSORankFragment n) := by
  refine csSup_le' ?_
  rintro _ ⟨φ, hφ, rfl⟩
  obtain ⟨ψ, hψ, heq⟩ := exists_equiv_msorankFragment_of_msoFragment hφ
  have hset : {m : ℕ | ∃ w : Word, w.len = m ∧ φ.Sat w} =
      {m : ℕ | ∃ w : Word, w.len = m ∧ ψ.Sat w} := by ext m; simp [heq]
  change sSup {m : ℕ | ∃ w : Word, w.len = m ∧ φ.Sat w} ≤ _
  rw [hset]; exact maxModelLenMSO_le_numTypesMSO n hψ

end Papers.arxiv_2202_10180
