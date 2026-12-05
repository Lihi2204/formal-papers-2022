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

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import «Papers».arxiv_2202_10180.Defs

/-!
# First-Order Depth-$k$ Hintikka Codes and Concatenation Congruence

This module formalizes the finite-fragment specialization of Proposition 1 (`\label{DNvsLS}`),
the $s$-interpretation type counts $F_k(s)$ from Section 6 (Appendix), depth-$k$ first-order
Hintikka codes (`FOHintikkaCode`) with their isolating characteristic formulas, finiteness of the
rank-$k$ FO type quotients, and the first-order part of **Theorem 1** (`\label{preservation}`,
congruence of $\equiv_{\FO_k}$ under word concatenation) from Lauri Hella and Miikka Vilander,
*Defining long words succinctly in FO and MSO* (`arXiv:2202.10180v1`).

## Main declarations

- `Papers.«arxiv-2202.10180».defNumFO_le_lsNumFO_of_finite`,
  `Papers.«arxiv-2202.10180».defNumFO_le_hanfNumFO_of_finite`,
  `Papers.«arxiv-2202.10180».defNumMSO_le_lsNumMSO_of_finite`,
  `Papers.«arxiv-2202.10180».defNumMSO_le_hanfNumMSO_of_finite`
- `Papers.«arxiv-2202.10180».InterpFO`, `Papers.«arxiv-2202.10180».InterpEquivFO`,
  `Papers.«arxiv-2202.10180».numInterpTypesFO`, `Papers.«arxiv-2202.10180».numInterpTypesFO_zero_eq`
- `Papers.«arxiv-2202.10180».FOHintikkaCode`, `Papers.«arxiv-2202.10180».foHintikkaCode`,
  `Papers.«arxiv-2202.10180».foHintikkaCode_eq_iff`
- `Papers.«arxiv-2202.10180».wordEquivFO_append`

## Source correspondence

- `singlewords.tex` (`arXiv:2202.10180v1`):
  - Section 2.1 (`\label{DNvsLS}`): Proposition 1 for finite fragments.
  - Section 3.1 (`\label{preservation}`): Theorem 1 (FO part).
  - Section 6 (Appendix): $s$-interpretations and $F_k(s)$.
-/

public section

namespace Papers.arxiv_2202_10180

/-! ### Finite-Fragment Specialization of Proposition 1 (`DNvsLS`) -/

/-- For any finite FO fragment `L`, `{minModelLenFO φ | φ ∈ L}` is bounded above. -/
theorem bddAbove_image_minModelLenFO (L : Set (FOFormula 0)) [Finite L] :
    BddAbove (minModelLenFO '' L) :=
  ((Set.toFinite L).image minModelLenFO).bddAbove

/-- For any finite FO fragment `L`, `{maxModelLenFO φ | φ ∈ L}` is bounded above. -/
theorem bddAbove_image_maxModelLenFO (L : Set (FOFormula 0)) [Finite L] :
    BddAbove (maxModelLenFO '' L) :=
  ((Set.toFinite L).image maxModelLenFO).bddAbove

/-- For any finite MSO fragment `L`, `{minModelLenMSO φ | φ ∈ L}` is bounded above. -/
theorem bddAbove_image_minModelLenMSO (L : Set (MSOFormula 0 0)) [Finite L] :
    BddAbove (minModelLenMSO '' L) :=
  ((Set.toFinite L).image minModelLenMSO).bddAbove

/-- For any finite MSO fragment `L`, `{maxModelLenMSO φ | φ ∈ L}` is bounded above. -/
theorem bddAbove_image_maxModelLenMSO (L : Set (MSOFormula 0 0)) [Finite L] :
    BddAbove (maxModelLenMSO '' L) :=
  ((Set.toFinite L).image maxModelLenMSO).bddAbove

/-- **Proposition 1 (`DNvsLS`, finite FO Löwenheim–Skolem part)**:
$\mathrm{DN}(L) \le \mathrm{LS}(L)$ for every finite fragment $L \subseteq \mathrm{FO}_0$. -/
theorem defNumFO_le_lsNumFO_of_finite (L : Set (FOFormula 0)) [Finite L] :
    defNumFO L ≤ lsNumFO L :=
  defNumFO_le_lsNumFO (bddAbove_image_minModelLenFO L)

/-- **Proposition 1 (`DNvsLS`, finite FO Hanf part)**: $\mathrm{DN}(L) \le \mathrm{H}(L)$ for
every finite fragment $L \subseteq \mathrm{FO}_0$. -/
theorem defNumFO_le_hanfNumFO_of_finite (L : Set (FOFormula 0)) [Finite L] :
    defNumFO L ≤ hanfNumFO L :=
  defNumFO_le_hanfNumFO (bddAbove_image_maxModelLenFO L)

/-- **Proposition 1 (`DNvsLS`, finite MSO Löwenheim–Skolem part)**:
$\mathrm{DN}(L) \le \mathrm{LS}(L)$ for every finite fragment $L \subseteq \mathrm{MSO}_{0,0}$. -/
theorem defNumMSO_le_lsNumMSO_of_finite (L : Set (MSOFormula 0 0)) [Finite L] :
    defNumMSO L ≤ lsNumMSO L :=
  defNumMSO_le_lsNumMSO (bddAbove_image_minModelLenMSO L)

/-- **Proposition 1 (`DNvsLS`, finite MSO Hanf part)**: $\mathrm{DN}(L) \le \mathrm{H}(L)$ for
every finite fragment $L \subseteq \mathrm{MSO}_{0,0}$. -/
theorem defNumMSO_le_hanfNumMSO_of_finite (L : Set (MSOFormula 0 0)) [Finite L] :
    defNumMSO L ≤ hanfNumMSO L :=
  defNumMSO_le_hanfNumMSO (bddAbove_image_maxModelLenMSO L)

/-! ### First-Order $s$-Interpretations and Rank-$k$ Type Counts -/

/-- An $s$-interpretation $(w, \bar p)$ consisting of a nonempty word $w \in \Sigma^+$ and a tuple
$\bar p \in [w]^s$ of $s$ positions (Appendix, Section 6). -/
structure InterpFO (s : ℕ) : Type where
  /-- The underlying nonempty word $w \in \Sigma^+$. -/
  word : Word
  /-- Interpretation of the `s` free first-order variables. -/
  elems : Fin s → Fin word.len

/-- Quantifier-rank-$k$ equivalence $I \equiv_{\FO_k} J$ on $s$-interpretations. -/
@[expose] def InterpEquivFO (k s : ℕ) (I J : InterpFO s) : Prop :=
  ∀ φ : FOFormula s, φ.qr ≤ k → (φ.Eval I.word I.elems ↔ φ.Eval J.word J.elems)

/-- Setoid of $\equiv_{\FO_k}$ on $s$-interpretations. -/
@[expose] def interpEquivFOSetoid (k s : ℕ) : Setoid (InterpFO s) where
  r := InterpEquivFO k s
  iseqv := ⟨fun _ _ _ ↦ Iff.rfl, fun h φ hφ ↦ (h φ hφ).symm,
    fun h₁ h₂ φ hφ ↦ (h₁ φ hφ).trans (h₂ φ hφ)⟩

/-- Number $F_k(s)$ of $\FO_k$-types of $s$-interpretations (Appendix, Section 6). -/
noncomputable def numInterpTypesFO (k s : ℕ) : ℕ :=
  Nat.card (Quotient (interpEquivFOSetoid k s))

/-- For $s = 0$, $F_k(0) = N_{\FO_k}$. -/
theorem numInterpTypesFO_zero_eq (k : ℕ) :
    numInterpTypesFO k 0 = numTypesFO (FORankFragment k) := by
  unfold numInterpTypesFO numTypesFO
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.map (fun I : InterpFO 0 ↦ I.word) fun I J h φ hφ ↦ by
      have heq : I.elems = Fin.elim0 := Subsingleton.elim _ _
      have heq' : J.elems = Fin.elim0 := Subsingleton.elim _ _
      simpa only [FOFormula.Sat, ← heq, ← heq'] using h φ hφ)
    ⟨?_, ?_⟩)
  · rintro ⟨I⟩ ⟨J⟩ hq
    apply Quotient.sound
    intro φ hφ
    have hvw := Quotient.exact hq φ hφ
    have heq : I.elems = Fin.elim0 := Subsingleton.elim _ _
    have heq' : J.elems = Fin.elim0 := Subsingleton.elim _ _
    simpa only [FOFormula.Sat, ← heq, ← heq'] using hvw
  · rintro ⟨w⟩
    exact ⟨Quotient.mk _ ⟨w, Fin.elim0⟩, rfl⟩

/-! ### Depth-$k$ FO Hintikka Codes and Characteristic Formulas -/

/-- Depth-$k$ first-order Hintikka code encoding the complete $\FO_k$-type of an
$s$-interpretation. -/
@[expose] def FOHintikkaCode : ℕ → ℕ → Type
  | 0, s => (Fin s → Letter) × (Fin s → Fin s → Bool)
  | k + 1, s => Finset (FOHintikkaCode k (s + 1))

instance instDecidableEqFOHintikkaCode : ∀ (k s : ℕ), DecidableEq (FOHintikkaCode k s)
  | 0, _ => inferInstanceAs (DecidableEq ((Fin _ → Letter) × (Fin _ → Fin _ → Bool)))
  | k + 1, s =>
    let _ : DecidableEq (FOHintikkaCode k (s + 1)) := instDecidableEqFOHintikkaCode k (s + 1)
    inferInstanceAs (DecidableEq (Finset (FOHintikkaCode k (s + 1))))

/-- Finiteness of `FOHintikkaCode k s` for every rank `k` and arity `s`. -/
instance instFintypeFOHintikkaCode : ∀ (k s : ℕ), Fintype (FOHintikkaCode k s)
  | 0, _ => inferInstanceAs (Fintype ((Fin _ → Letter) × (Fin _ → Fin _ → Bool)))
  | k + 1, s =>
    let _ : Fintype (FOHintikkaCode k (s + 1)) := instFintypeFOHintikkaCode k (s + 1)
    inferInstanceAs (Fintype (Finset (FOHintikkaCode k (s + 1))))

/-- The depth-$k$ FO Hintikka code realized by an $s$-interpretation `I`. -/
noncomputable def foHintikkaCode : ∀ (k : ℕ) {s : ℕ}, InterpFO s → FOHintikkaCode k s
  | 0, _, I =>
    (fun i ↦ I.word.charAt (I.elems i), fun i j ↦ decide (I.elems i < I.elems j))
  | k + 1, _, I =>
    Finset.univ.image fun x : Fin I.word.len ↦
      foHintikkaCode k ⟨I.word, Fin.snoc I.elems x⟩

private def insertVarFO : ∀ {s : ℕ}, Fin (s + 1) → FOFormula s → FOFormula (s + 1)
  | _, idx, .eq i j => .eq (idx.succAbove i) (idx.succAbove j)
  | _, idx, .lt i j => .lt (idx.succAbove i) (idx.succAbove j)
  | _, idx, .predL i => .predL (idx.succAbove i)
  | _, idx, .predR i => .predR (idx.succAbove i)
  | _, _, .top => .top
  | _, _, .bot => .bot
  | _, idx, .not φ => .not (insertVarFO idx φ)
  | _, idx, .and φ ψ => .and (insertVarFO idx φ) (insertVarFO idx ψ)
  | _, idx, .or φ ψ => .or (insertVarFO idx φ) (insertVarFO idx ψ)
  | _, idx, .imp φ ψ => .imp (insertVarFO idx φ) (insertVarFO idx ψ)
  | _, idx, .ex φ => .ex (insertVarFO idx.castSucc φ)
  | _, idx, .all φ => .all (insertVarFO idx.castSucc φ)

private theorem qr_insertVarFO :
    ∀ {s : ℕ} (idx : Fin (s + 1)) (φ : FOFormula s), (insertVarFO idx φ).qr = φ.qr
  | _, _, .eq _ _ | _, _, .lt _ _ | _, _, .predL _ | _, _, .predR _ | _, _, .top | _, _, .bot =>
    rfl
  | _, idx, .not φ => qr_insertVarFO idx φ
  | _, idx, .and φ ψ | _, idx, .or φ ψ | _, idx, .imp φ ψ => by
    simp only [insertVarFO, FOFormula.qr, qr_insertVarFO idx φ, qr_insertVarFO idx ψ]
  | _, idx, .ex φ | _, idx, .all φ => by
    simp only [insertVarFO, FOFormula.qr, qr_insertVarFO idx.castSucc φ]

private theorem insertNth_snoc_castSucc {α : Type*} {s : ℕ} (idx : Fin (s + 1))
    (xs : Fin s → α) (x y : α) :
    Fin.snoc (α := fun _ ↦ α) (Fin.insertNth idx x xs) y =
      Fin.insertNth idx.castSucc x (Fin.snoc xs y) := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp
  · rw [Fin.snoc_castSucc]
    rcases lt_trichotomy j idx with hlt | rfl | hgt
    · have h1 : j.castSucc < idx.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hlt
      have hjs : j.val < s := Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ idx.isLt)
      simp only [Fin.insertNth_apply_below hlt, Fin.insertNth_apply_below h1, eq_rec_constant]
      rw [← Fin.castSucc_castLT (j.castSucc.castPred _) hjs, Fin.snoc_castSucc]
      exact congrArg xs (Fin.ext rfl)
    · simp
    · have h1 : idx.castSucc < j.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hgt
      have hjs : j.val - 1 < s := by omega
      simp only [Fin.insertNth_apply_above hgt, Fin.insertNth_apply_above h1, eq_rec_constant]
      rw [← Fin.castSucc_castLT (j.castSucc.pred _) hjs, Fin.snoc_castSucc]
      exact congrArg xs (Fin.ext rfl)

private theorem eval_insertVarFO (w : Word) :
    ∀ {s : ℕ} (idx : Fin (s + 1)) (φ : FOFormula s) (xs : Fin s → Fin w.len) (x : Fin w.len),
      (insertVarFO idx φ).Eval w (Fin.insertNth idx x xs) ↔ φ.Eval w xs
  | _, idx, .eq i j, xs, x => by
    simp only [insertVarFO, FOFormula.Eval, Fin.insertNth_apply_succAbove]
  | _, idx, .lt i j, xs, x => by
    simp only [insertVarFO, FOFormula.Eval, Fin.insertNth_apply_succAbove]
  | _, idx, .predL i, xs, x => by
    simp only [insertVarFO, FOFormula.Eval, Fin.insertNth_apply_succAbove]
  | _, idx, .predR i, xs, x => by
    simp only [insertVarFO, FOFormula.Eval, Fin.insertNth_apply_succAbove]
  | _, _, .top, _, _ => Iff.rfl
  | _, _, .bot, _, _ => Iff.rfl
  | _, idx, .not φ, xs, x => by
    simp only [insertVarFO, FOFormula.Eval]
    exact not_congr (eval_insertVarFO w idx φ xs x)
  | _, idx, .and φ ψ, xs, x => by
    simp only [insertVarFO, FOFormula.Eval]
    exact and_congr (eval_insertVarFO w idx φ xs x) (eval_insertVarFO w idx ψ xs x)
  | _, idx, .or φ ψ, xs, x => by
    simp only [insertVarFO, FOFormula.Eval]
    exact or_congr (eval_insertVarFO w idx φ xs x) (eval_insertVarFO w idx ψ xs x)
  | _, idx, .imp φ ψ, xs, x => by
    simp only [insertVarFO, FOFormula.Eval]
    exact imp_congr (eval_insertVarFO w idx φ xs x) (eval_insertVarFO w idx ψ xs x)
  | _, idx, .ex φ, xs, x => by
    simp only [insertVarFO, FOFormula.Eval]
    exact exists_congr fun y ↦ by
      rw [insertNth_snoc_castSucc]
      exact eval_insertVarFO w idx.castSucc φ (Fin.snoc xs y) x
  | _, idx, .all φ, xs, x => by
    simp only [insertVarFO, FOFormula.Eval]
    exact forall_congr' fun y ↦ by
      rw [insertNth_snoc_castSucc]
      exact eval_insertVarFO w idx.castSucc φ (Fin.snoc xs y) x

private theorem snoc_eq_insertNth_last {α : Type*} {s : ℕ} (xs : Fin s → α) (x : α) :
    Fin.snoc (α := fun _ ↦ α) xs x = Fin.insertNth (Fin.last s) x xs := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

/-- Identical depth-$k$ FO Hintikka codes imply $\equiv_{\FO_k}$. -/
theorem interpEquivFO_of_foHintikkaCode_eq :
    ∀ {k s : ℕ} {I J : InterpFO s},
      foHintikkaCode k I = foHintikkaCode k J → InterpEquivFO k s I J
  | 0, s, I, J, hcode => by
    obtain ⟨hl, ho⟩ := Prod.mk.inj hcode
    clear hcode
    intro φ hqr
    induction φ with
    | eq i j =>
      simp only [FOFormula.Eval]
      have h1 : decide (I.elems i < I.elems j) = decide (J.elems i < J.elems j) := congrFun₂ ho i j
      have h2 : decide (I.elems j < I.elems i) = decide (J.elems j < J.elems i) := congrFun₂ ho j i
      simp only [decide_eq_decide] at h1 h2
      constructor
      · intro heq
        exact le_antisymm (not_lt.mp (fun hlt ↦ (lt_irrefl _) (heq ▸ h2.mpr hlt)))
          (not_lt.mp (fun hlt ↦ (lt_irrefl _) (heq ▸ h1.mpr hlt)))
      · intro heq
        exact le_antisymm (not_lt.mp (fun hlt ↦ (lt_irrefl _) (heq ▸ h2.mp hlt)))
          (not_lt.mp (fun hlt ↦ (lt_irrefl _) (heq ▸ h1.mp hlt)))
    | lt i j =>
      simpa only [FOFormula.Eval, decide_eq_decide] using congrFun₂ ho i j
    | predL i =>
      simp only [FOFormula.Eval]
      exact iff_of_eq (congrArg (· = .l) (congrFun hl i))
    | predR i =>
      simp only [FOFormula.Eval]
      exact iff_of_eq (congrArg (· = .r) (congrFun hl i))
    | top => exact Iff.rfl
    | bot => exact Iff.rfl
    | not φ ih => exact not_congr (ih (I := I) (J := J) hl ho hqr)
    | and φ ψ ih₁ ih₂ =>
      simp only [FOFormula.qr, Nat.max_le] at hqr
      exact and_congr (ih₁ (I := I) (J := J) hl ho hqr.1) (ih₂ (I := I) (J := J) hl ho hqr.2)
    | or φ ψ ih₁ ih₂ =>
      simp only [FOFormula.qr, Nat.max_le] at hqr
      exact or_congr (ih₁ (I := I) (J := J) hl ho hqr.1) (ih₂ (I := I) (J := J) hl ho hqr.2)
    | imp φ ψ ih₁ ih₂ =>
      simp only [FOFormula.qr, Nat.max_le] at hqr
      exact imp_congr (ih₁ (I := I) (J := J) hl ho hqr.1) (ih₂ (I := I) (J := J) hl ho hqr.2)
    | ex _ => simp [FOFormula.qr] at hqr
    | all _ => simp [FOFormula.qr] at hqr
  | k + 1, s, I, J, hcode => by
    change Finset.univ.image _ = Finset.univ.image _ at hcode
    have hdown : InterpEquivFO k s I J := by
      let x₀ : Fin I.word.len := ⟨0, I.word.len_pos⟩
      have hmem : foHintikkaCode k ⟨I.word, Fin.snoc I.elems x₀⟩ ∈
          Finset.univ.image (fun y : Fin J.word.len ↦
            foHintikkaCode k ⟨J.word, Fin.snoc J.elems y⟩) := by
        rw [← hcode]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ x₀)
      obtain ⟨y₀, _, hy₀⟩ := Finset.mem_image.mp hmem
      intro ψ hψ
      rw [← eval_insertVarFO I.word (Fin.last s) ψ I.elems x₀,
        ← eval_insertVarFO J.word (Fin.last s) ψ J.elems y₀,
        ← snoc_eq_insertNth_last, ← snoc_eq_insertNth_last]
      exact interpEquivFO_of_foHintikkaCode_eq hy₀.symm (insertVarFO (Fin.last s) ψ)
        (by rwa [qr_insertVarFO])
    intro φ hqr
    induction φ with
    | eq _ _ | lt _ _ | predL _ | predR _ | top | bot =>
      exact hdown _ (Nat.zero_le _)
    | not φ ih => exact not_congr (ih (I := I) (J := J) hcode hdown hqr)
    | and φ ψ ih₁ ih₂ =>
      simp only [FOFormula.qr, Nat.max_le] at hqr
      exact and_congr (ih₁ (I := I) (J := J) hcode hdown hqr.1)
        (ih₂ (I := I) (J := J) hcode hdown hqr.2)
    | or φ ψ ih₁ ih₂ =>
      simp only [FOFormula.qr, Nat.max_le] at hqr
      exact or_congr (ih₁ (I := I) (J := J) hcode hdown hqr.1)
        (ih₂ (I := I) (J := J) hcode hdown hqr.2)
    | imp φ ψ ih₁ ih₂ =>
      simp only [FOFormula.qr, Nat.max_le] at hqr
      exact imp_congr (ih₁ (I := I) (J := J) hcode hdown hqr.1)
        (ih₂ (I := I) (J := J) hcode hdown hqr.2)
    | ex ψ =>
      simp only [FOFormula.qr, Nat.add_le_add_iff_right] at hqr
      simp only [FOFormula.Eval]
      constructor
      · rintro ⟨x, hx⟩
        have hmem : foHintikkaCode k ⟨I.word, Fin.snoc I.elems x⟩ ∈
            Finset.univ.image (fun y : Fin J.word.len ↦
              foHintikkaCode k ⟨J.word, Fin.snoc J.elems y⟩) := by
          rw [← hcode]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
        obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hmem
        exact ⟨y, (interpEquivFO_of_foHintikkaCode_eq hy.symm ψ hqr).mp hx⟩
      · rintro ⟨y, hy⟩
        have hmem : foHintikkaCode k ⟨J.word, Fin.snoc J.elems y⟩ ∈
            Finset.univ.image (fun x : Fin I.word.len ↦
              foHintikkaCode k ⟨I.word, Fin.snoc I.elems x⟩) := by
          rw [hcode]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ y)
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
        exact ⟨x, (interpEquivFO_of_foHintikkaCode_eq hx ψ hqr).mpr hy⟩
    | all ψ =>
      simp only [FOFormula.qr, Nat.add_le_add_iff_right] at hqr
      simp only [FOFormula.Eval]
      constructor
      · intro hall y
        have hmem : foHintikkaCode k ⟨J.word, Fin.snoc J.elems y⟩ ∈
            Finset.univ.image (fun x : Fin I.word.len ↦
              foHintikkaCode k ⟨I.word, Fin.snoc I.elems x⟩) := by
          rw [hcode]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ y)
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
        exact (interpEquivFO_of_foHintikkaCode_eq hx ψ hqr).mp (hall x)
      · intro hall x
        have hmem : foHintikkaCode k ⟨I.word, Fin.snoc I.elems x⟩ ∈
            Finset.univ.image (fun y : Fin J.word.len ↦
              foHintikkaCode k ⟨J.word, Fin.snoc J.elems y⟩) := by
          rw [← hcode]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
        obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hmem
        exact (interpEquivFO_of_foHintikkaCode_eq hy.symm ψ hqr).mpr (hall y)

private def listConjFO {s : ℕ} : List (FOFormula s) → FOFormula s
  | [] => .top
  | φ :: fs => .and φ (listConjFO fs)

private def listDisjFO {s : ℕ} : List (FOFormula s) → FOFormula s
  | [] => .bot
  | φ :: fs => .or φ (listDisjFO fs)

private theorem qr_listConjFO {s k : ℕ} :
    ∀ {l : List (FOFormula s)}, (∀ φ ∈ l, φ.qr ≤ k) → (listConjFO l).qr ≤ k
  | [], _ => Nat.zero_le k
  | φ :: _, h =>
    Nat.max_le.mpr ⟨h φ List.mem_cons_self,
      qr_listConjFO fun ψ hψ ↦ h ψ (List.mem_cons_of_mem φ hψ)⟩

private theorem qr_listDisjFO {s k : ℕ} :
    ∀ {l : List (FOFormula s)}, (∀ φ ∈ l, φ.qr ≤ k) → (listDisjFO l).qr ≤ k
  | [], _ => Nat.zero_le k
  | φ :: _, h =>
    Nat.max_le.mpr ⟨h φ List.mem_cons_self,
      qr_listDisjFO fun ψ hψ ↦ h ψ (List.mem_cons_of_mem φ hψ)⟩

private theorem eval_listConjFO (w : Word) {s : ℕ} (xs : Fin s → Fin w.len) :
    ∀ l : List (FOFormula s), (listConjFO l).Eval w xs ↔ ∀ φ ∈ l, φ.Eval w xs
  | [] => by simp [listConjFO, FOFormula.Eval]
  | φ :: fs => by
    simp only [listConjFO, FOFormula.Eval, List.forall_mem_cons, eval_listConjFO w xs fs]

private theorem eval_listDisjFO (w : Word) {s : ℕ} (xs : Fin s → Fin w.len) :
    ∀ l : List (FOFormula s), (listDisjFO l).Eval w xs ↔ ∃ φ ∈ l, φ.Eval w xs
  | [] => by simp [listDisjFO, FOFormula.Eval]
  | φ :: fs => by
    simp only [listDisjFO, FOFormula.Eval, List.exists_mem_cons_iff, eval_listDisjFO w xs fs]

/-- Characteristic formula of quantifier rank $\le k$ isolating an FO Hintikka code. -/
noncomputable def hintikkaFormulaFO : ∀ {k s : ℕ}, FOHintikkaCode k s → FOFormula s
  | 0, s, (letters, ord) =>
    .and
      (listConjFO ((List.finRange s).map fun i ↦
        match letters i with | .l => .predL i | .r => .predR i))
      (listConjFO ((List.finRange s).flatMap fun i ↦ (List.finRange s).map fun j ↦
        if ord i j then .lt i j else .not (.lt i j)))
  | _ + 1, _, next =>
    .and
      (listConjFO (next.toList.map fun c ↦ .ex (hintikkaFormulaFO c)))
      (.all (listDisjFO (next.toList.map hintikkaFormulaFO)))

theorem qr_hintikkaFormulaFO :
    ∀ {k s : ℕ} (c : FOHintikkaCode k s), (hintikkaFormulaFO c).qr ≤ k
  | 0, _, (letters, ord) => by
    simp only [hintikkaFormulaFO, FOFormula.qr, Nat.max_le]
    refine ⟨qr_listConjFO ?_, qr_listConjFO ?_⟩
    · intro φ hφ
      rw [List.mem_map] at hφ
      obtain ⟨i, _, rfl⟩ := hφ
      cases letters i <;> rfl
    · intro φ hφ
      rw [List.mem_flatMap] at hφ
      obtain ⟨i, _, hφ'⟩ := hφ
      rw [List.mem_map] at hφ'
      obtain ⟨j, _, rfl⟩ := hφ'
      split <;> rfl
  | k + 1, _, next => by
    simp only [hintikkaFormulaFO, FOFormula.qr, Nat.max_le]
    refine ⟨qr_listConjFO ?_, ?_⟩
    · intro φ hφ
      rw [List.mem_map] at hφ
      obtain ⟨c, _, rfl⟩ := hφ
      exact Nat.succ_le_succ (qr_hintikkaFormulaFO c)
    · refine Nat.succ_le_succ (qr_listDisjFO ?_)
      intro φ hφ
      rw [List.mem_map] at hφ
      obtain ⟨c, _, rfl⟩ := hφ
      exact qr_hintikkaFormulaFO c

theorem eval_hintikkaFormulaFO_iff :
    ∀ {k s : ℕ} (c : FOHintikkaCode k s) (w : Word) (xs : Fin s → Fin w.len),
      (hintikkaFormulaFO c).Eval w xs ↔ foHintikkaCode k ⟨w, xs⟩ = c
  | 0, _, (letters, ord), w, xs => by
    simp only [hintikkaFormulaFO, FOFormula.Eval, eval_listConjFO, List.mem_map, List.mem_finRange,
      true_and, forall_exists_index, forall_apply_eq_imp_iff, List.mem_flatMap, foHintikkaCode]
    constructor
    · rintro ⟨hl, ho⟩
      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_)
      · have hli := hl i
        cases hci : letters i <;> rw [hci] at hli <;>
          dsimp only [FOFormula.Eval] at hli <;> exact hli.trans hci.symm
      · have hoij := ho _ i j rfl
        by_cases h : ord i j = true
        · rw [h] at hoij
          simp only [ite_true, FOFormula.Eval] at hoij
          simp [hoij, h]
        · have hf : ord i j = false := Bool.eq_false_iff.mpr h
          rw [hf] at hoij
          simp only [Bool.false_eq_true, ite_false, FOFormula.Eval] at hoij
          simp [hoij, hf]
    · intro h
      obtain ⟨hl, ho⟩ := Prod.mk.inj h
      subst hl ho
      refine ⟨fun i ↦ ?_, fun φ i j hφ ↦ ?_⟩
      · cases hci : w.charAt (xs i) <;> simp [hci, FOFormula.Eval]
      · subst hφ
        by_cases hlt : xs i < xs j <;> simp [hlt, FOFormula.Eval]
  | k + 1, s, next, w, xs => by
    let next' : Finset (FOHintikkaCode k (s + 1)) := next
    change (hintikkaFormulaFO (k := k + 1) next').Eval w xs ↔
      @Eq (Finset (FOHintikkaCode k (s + 1))) (foHintikkaCode (k + 1) ⟨w, xs⟩) next'
    simp only [hintikkaFormulaFO, FOFormula.Eval, eval_listConjFO, eval_listDisjFO, List.mem_map,
      Finset.mem_toList, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      exists_exists_and_eq_and, foHintikkaCode]
    simp only [eval_hintikkaFormulaFO_iff]
    constructor
    · rintro ⟨h1, h2⟩
      ext c
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ (h2 x).choose_spec.2 ▸ (h2 x).choose_spec.1,
        fun hc ↦ h1 c hc⟩
    · intro hnext
      refine ⟨fun c hc ↦ ?_, fun x ↦ ?_⟩
      · rw [← hnext, Finset.mem_image] at hc
        obtain ⟨x, _, hx⟩ := hc
        exact ⟨x, hx⟩
      · refine ⟨foHintikkaCode k ⟨w, Fin.snoc xs x⟩, ?_, rfl⟩
        rw [← hnext]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ x)

/-- Two $s$-interpretations are $\equiv_{\FO_k}$-equivalent iff they have the same depth-$k$
Hintikka code. -/
theorem foHintikkaCode_eq_iff (k s : ℕ) (I J : InterpFO s) :
    foHintikkaCode k I = foHintikkaCode k J ↔ InterpEquivFO k s I J := by
  refine ⟨interpEquivFO_of_foHintikkaCode_eq, fun heq ↦ ?_⟩
  have h1 : (hintikkaFormulaFO (foHintikkaCode k J)).Eval J.word J.elems :=
    (eval_hintikkaFormulaFO_iff _ J.word J.elems).mpr rfl
  exact (eval_hintikkaFormulaFO_iff _ I.word I.elems).mp
    ((heq _ (qr_hintikkaFormulaFO _)).mpr h1)

/-- The quotient of $s$-interpretations by $\equiv_{\FO_k}$ is finite. -/
instance finite_quotient_interpEquivFO (k s : ℕ) :
    Finite (Quotient (interpEquivFOSetoid k s)) := by
  refine Finite.of_injective
    (Quotient.lift (foHintikkaCode k) fun I J h ↦ (foHintikkaCode_eq_iff k s I J).mpr h) ?_
  rintro ⟨I⟩ ⟨J⟩ hq
  exact Quotient.sound ((foHintikkaCode_eq_iff k s I J).mp hq)

/-- The quotient of $\Sigma^+$ by $\equiv_{\FO_k}$ is finite. -/
instance finite_quotient_wordEquivFO_forankFragment (k : ℕ) :
    Finite (Quotient (wordEquivFOSetoid (FORankFragment k))) := by
  refine Finite.of_injective
    (Quotient.lift (fun w ↦ foHintikkaCode k ⟨w, Fin.elim0⟩) fun v w h ↦ ?_) ?_
  · apply (foHintikkaCode_eq_iff k 0 _ _).mpr
    intro φ hφ
    exact h φ hφ
  · rintro ⟨v⟩ ⟨w⟩ hq
    apply Quotient.sound
    intro φ hφ
    exact (foHintikkaCode_eq_iff k 0 _ _).mp hq φ hφ

/-- $N_{\FO_k} > 0$ for every $k \in \mathbb{N}$. -/
theorem numTypesFO_forankFragment_pos (k : ℕ) :
    0 < numTypesFO (FORankFragment k) := by
  have : Nonempty (Quotient (wordEquivFOSetoid (FORankFragment k))) :=
    ⟨Quotient.mk _ (Word.single .l)⟩
  exact Nat.card_pos

/-- Unfolding lemma for `numInterpTypesFO`. -/
theorem numInterpTypesFO_def (k s : ℕ) :
    numInterpTypesFO k s = Nat.card (Quotient (interpEquivFOSetoid k s)) := by
  unfold numInterpTypesFO; rfl

/-- Setoid equivalence on `InterpFO s` unfolds to `InterpEquivFO`. -/
@[simp] theorem interpEquivFOSetoid_iff (k s : ℕ) (I J : InterpFO s) :
    @HasEquiv.Equiv (InterpFO s) (@instHasEquivOfSetoid _ (interpEquivFOSetoid k s)) I J ↔
      InterpEquivFO k s I J := by
  unfold interpEquivFOSetoid; rfl

/-- Base-case equation for `foHintikkaCode`. -/
@[simp] theorem foHintikkaCode_zero {s : ℕ} (I : InterpFO s) :
    foHintikkaCode 0 I =
      (fun i ↦ I.word.charAt (I.elems i), fun i j ↦ decide (I.elems i < I.elems j)) := by
  rw [foHintikkaCode]

/-- Inductive-step equation for `foHintikkaCode`. -/
@[simp] theorem foHintikkaCode_succ (k : ℕ) {s : ℕ} (I : InterpFO s) :
    foHintikkaCode (k + 1) I =
      Finset.univ.image fun x : Fin I.word.len ↦
        foHintikkaCode k ⟨I.word, Fin.snoc I.elems x⟩ :=
  foHintikkaCode.eq_2 s I k

/-! ### FO Congruence under Concatenation — Theorem 1 (`preservation`, FO part) -/

/-- Concatenation of two position tuples on $v$ and $w$ into a tuple on $vw$. -/
@[expose] def appendTuple {v w : Word} {s₁ s₂ : ℕ}
    (ps₁ : Fin s₁ → Fin v.len) (ps₂ : Fin s₂ → Fin w.len) :
    Fin (s₁ + s₂) → Fin (v.append w).len :=
  Fin.addCases
    (fun i ↦ ⟨(ps₁ i).val, by rw [Word.len_append]; exact Nat.lt_add_right w.len (ps₁ i).isLt⟩)
    (fun j ↦ ⟨v.len + (ps₂ j).val, by rw [Word.len_append]; omega⟩)

/-- Reindexing map inserting a variable between the left and right blocks of `s₁ + s₂`. -/
@[expose] def finInsertMid (s₁ s₂ : ℕ) : Fin (s₁ + s₂ + 1) → Fin ((s₁ + 1) + s₂) :=
  Fin.lastCases (Fin.castAdd s₂ (Fin.last s₁))
    (Fin.addCases (fun i ↦ Fin.castAdd s₂ i.castSucc) (fun j ↦ Fin.natAdd (s₁ + 1) j))

theorem appendTuple_snoc_left {v w : Word} {s₁ s₂ : ℕ}
    (ps₁ : Fin s₁ → Fin v.len) (ps₂ : Fin s₂ → Fin w.len) (x : Fin v.len) :
    Fin.snoc (appendTuple ps₁ ps₂)
        ⟨x.val, by rw [Word.len_append]; exact Nat.lt_add_right w.len x.isLt⟩ =
      appendTuple (Fin.snoc ps₁ x) ps₂ ∘ finInsertMid s₁ s₂ := by
  ext i
  refine Fin.lastCases ?_ (fun a ↦ ?_) i
  · simp [finInsertMid, appendTuple]
  · refine Fin.addCases (fun i₁ ↦ ?_) (fun j₂ ↦ ?_) a
    · simp [finInsertMid, appendTuple]
    · simp only [finInsertMid, appendTuple, Function.comp_apply, Fin.lastCases_castSucc,
        Fin.addCases_right, Fin.snoc_castSucc]

theorem appendTuple_snoc_right {v w : Word} {s₁ s₂ : ℕ}
    (ps₁ : Fin s₁ → Fin v.len) (ps₂ : Fin s₂ → Fin w.len) (y : Fin w.len) :
    Fin.snoc (appendTuple ps₁ ps₂)
        ⟨v.len + y.val, by rw [Word.len_append]; omega⟩ =
      appendTuple ps₁ (Fin.snoc ps₂ y) := by
  let y' : Fin (v.append w).len := ⟨v.len + y.val, by rw [Word.len_append]; omega⟩
  change Fin.snoc (α := fun _ ↦ Fin (v.append w).len) (appendTuple ps₁ ps₂) y' =
    appendTuple ps₁ (Fin.snoc ps₂ y)
  ext i
  refine Fin.lastCases ?_ (fun a ↦ ?_) i
  · change (Fin.snoc (α := fun _ ↦ Fin (v.append w).len) (appendTuple ps₁ ps₂) y'
      (Fin.last (s₁ + s₂))).val =
      (appendTuple ps₁ (Fin.snoc ps₂ y) (Fin.last (s₁ + s₂))).val
    rw [Fin.snoc_last]
    have hsub : ∀ (h1 : s₁ + s₂ + 1 = s₂ + 1 + s₁)
        (h2 : s₁ ≤ ↑(Fin.cast h1 (Fin.last (s₁ + s₂)))),
        Fin.subNat s₁ (Fin.cast h1 (Fin.last (s₁ + s₂))) h2 = Fin.last s₂ :=
      fun _ _ ↦ Fin.ext (by simp)
    suffices v.len + y.val =
        v.len + (Fin.snoc (α := fun _ ↦ Fin w.len) ps₂ y (Fin.subNat s₁
          (Fin.cast (by omega) (Fin.last (s₁ + s₂))) (by simp))).val by
      simpa [appendTuple, Fin.addCases, y'] using this
    rw [hsub, Fin.snoc_last]
  · refine Fin.addCases (fun i₁ ↦ ?_) (fun j₂ ↦ ?_) a
    · have hcast : (Fin.castAdd s₂ i₁).castSucc = Fin.castAdd (s₂ + 1) i₁ := Fin.ext rfl
      rw [Fin.snoc_castSucc, hcast]
      simp [appendTuple]
    · have hcast : (Fin.natAdd s₁ j₂).castSucc = Fin.natAdd s₁ j₂.castSucc := Fin.ext rfl
      rw [Fin.snoc_castSucc, hcast]
      simp [appendTuple]

private def mapFOHintikkaCode :
    ∀ (k : ℕ) {s₁ s₂ : ℕ}, (Fin s₂ → Fin s₁) → FOHintikkaCode k s₁ → FOHintikkaCode k s₂
  | 0, _, _, f, (l, o) => (fun i ↦ l (f i), fun i j ↦ o (f i) (f j))
  | k + 1, _, s₂, f, next =>
    let _ : DecidableEq (FOHintikkaCode k (s₂ + 1)) := instDecidableEqFOHintikkaCode k (s₂ + 1)
    next.image (mapFOHintikkaCode k (Fin.snoc (Fin.castSucc ∘ f) (Fin.last _)))

private theorem foHintikkaCode_comp :
    ∀ (k : ℕ) {s₁ s₂ : ℕ} (f : Fin s₂ → Fin s₁) (I : InterpFO s₁),
      foHintikkaCode k ⟨I.word, I.elems ∘ f⟩ = mapFOHintikkaCode k f (foHintikkaCode k I)
  | 0, _, _, _, _ => rfl
  | k + 1, _, _, f, I => by
    simp only [foHintikkaCode, mapFOHintikkaCode]
    refine Finset.ext fun c ↦ ?_
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨foHintikkaCode k ⟨I.word, Fin.snoc I.elems x⟩, ⟨x, rfl⟩, ?_⟩
      rw [← foHintikkaCode_comp k]
      congr 1
      congr 1
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨x, ?_⟩
      rw [← foHintikkaCode_comp k]
      congr 1
      congr 1
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

private theorem foHintikkaCode_append :
    ∀ (k : ℕ) {v v' w w' : Word} {s₁ s₂ : ℕ}
      {ps₁ : Fin s₁ → Fin v.len} {ps₁' : Fin s₁ → Fin v'.len}
      {ps₂ : Fin s₂ → Fin w.len} {ps₂' : Fin s₂ → Fin w'.len},
      foHintikkaCode k ⟨v, ps₁⟩ = foHintikkaCode k ⟨v', ps₁'⟩ →
      foHintikkaCode k ⟨w, ps₂⟩ = foHintikkaCode k ⟨w', ps₂'⟩ →
      foHintikkaCode k ⟨v.append w, appendTuple ps₁ ps₂⟩ =
        foHintikkaCode k ⟨v'.append w', appendTuple ps₁' ps₂'⟩
  | 0, v, v', w, w', s₁, s₂, ps₁, ps₁', ps₂, ps₂', hv, hw => by
    obtain ⟨hv1, hv2⟩ := Prod.mk.inj hv
    obtain ⟨hw1, hw2⟩ := Prod.mk.inj hw
    simp only [foHintikkaCode]
    refine Prod.ext (funext fun idx ↦ ?_) (funext fun idx₁ ↦ funext fun idx₂ ↦ ?_)
    · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
      · simp only [appendTuple, Fin.addCases_left, Word.charAt_append_left]
        exact congrFun hv1 i
      · simp only [appendTuple, Fin.addCases_right, Word.charAt_append_right]
        exact congrFun hw1 j
    · refine Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) idx₁ <;>
        refine Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) idx₂
      · simp only [appendTuple, Fin.addCases_left, Fin.mk_lt_mk]
        exact congrFun₂ hv2 i₁ i₂
      · simp only [appendTuple, Fin.addCases_left, Fin.addCases_right, Fin.mk_lt_mk,
          decide_eq_decide]
        exact ⟨fun _ ↦ Nat.lt_add_right _ (ps₁' i₁).isLt,
          fun _ ↦ Nat.lt_add_right _ (ps₁ i₁).isLt⟩
      · simp only [appendTuple, Fin.addCases_left, Fin.addCases_right, Fin.mk_lt_mk,
          decide_eq_decide]
        exact ⟨fun h ↦ by have := (ps₁ i₂).isLt; omega,
          fun h ↦ by have := (ps₁' i₂).isLt; omega⟩
      · simp only [appendTuple, Fin.addCases_right, Fin.mk_lt_mk, Nat.add_lt_add_iff_left]
        exact congrFun₂ hw2 j₁ j₂
  | k + 1, v, v', w, w', s₁, s₂, ps₁, ps₁', ps₂, ps₂', hv, hw => by
    have hv_down : foHintikkaCode k ⟨v, ps₁⟩ = foHintikkaCode k ⟨v', ps₁'⟩ :=
      (foHintikkaCode_eq_iff k s₁ _ _).mpr fun φ hφ ↦
        (foHintikkaCode_eq_iff (k + 1) s₁ _ _).mp hv φ (Nat.le_succ_of_le hφ)
    have hw_down : foHintikkaCode k ⟨w, ps₂⟩ = foHintikkaCode k ⟨w', ps₂'⟩ :=
      (foHintikkaCode_eq_iff k s₂ _ _).mpr fun φ hφ ↦
        (foHintikkaCode_eq_iff (k + 1) s₂ _ _).mp hw φ (Nat.le_succ_of_le hφ)
    change Finset.univ.image _ = Finset.univ.image _ at hv hw
    simp only [foHintikkaCode]
    refine Finset.ext fun c ↦ ?_
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : x.val < v.len
      · let x₁ : Fin v.len := ⟨x.val, hx⟩
        have hx_eq : x = ⟨x₁.val, by rw [Word.len_append]; exact Nat.lt_add_right w.len x₁.isLt⟩ :=
          Fin.ext rfl
        have hmem : foHintikkaCode k ⟨v, Fin.snoc ps₁ x₁⟩ ∈
            Finset.univ.image (fun y₁ : Fin v'.len ↦ foHintikkaCode k ⟨v', Fin.snoc ps₁' y₁⟩) := by
          rw [← hv]; exact Finset.mem_image_of_mem _ (Finset.mem_univ x₁)
        obtain ⟨y₁, _, hy₁⟩ := Finset.mem_image.mp hmem
        refine ⟨⟨y₁.val, by rw [Word.len_append]; exact Nat.lt_add_right w'.len y₁.isLt⟩, ?_⟩
        rw [hx_eq, appendTuple_snoc_left, appendTuple_snoc_left,
          foHintikkaCode_comp k (finInsertMid s₁ s₂)
            ⟨v.append w, appendTuple (Fin.snoc ps₁ x₁) ps₂⟩,
          foHintikkaCode_comp k (finInsertMid s₁ s₂)
            ⟨v'.append w', appendTuple (Fin.snoc ps₁' y₁) ps₂'⟩,
          foHintikkaCode_append k hy₁.symm hw_down]
      · let x₂ : Fin w.len := ⟨x.val - v.len, by
          have hlt : x.val < v.len + w.len := Word.len_append v w ▸ x.isLt
          omega⟩
        have hx_eq : x = ⟨v.len + x₂.val, by rw [Word.len_append]; omega⟩ :=
          Fin.ext (by simp [x₂]; omega)
        have hmem : foHintikkaCode k ⟨w, Fin.snoc ps₂ x₂⟩ ∈
            Finset.univ.image (fun y₂ : Fin w'.len ↦ foHintikkaCode k ⟨w', Fin.snoc ps₂' y₂⟩) := by
          rw [← hw]; exact Finset.mem_image_of_mem _ (Finset.mem_univ x₂)
        obtain ⟨y₂, _, hy₂⟩ := Finset.mem_image.mp hmem
        refine ⟨⟨v'.len + y₂.val, by rw [Word.len_append]; omega⟩, ?_⟩
        have hsnoc : Fin.snoc (appendTuple ps₁ ps₂) x = appendTuple ps₁ (Fin.snoc ps₂ x₂) := by
          rw [hx_eq, appendTuple_snoc_right]
        rw [hsnoc, appendTuple_snoc_right, foHintikkaCode_append k hv_down hy₂.symm]
    · rintro ⟨y, rfl⟩
      by_cases hy : y.val < v'.len
      · let y₁ : Fin v'.len := ⟨y.val, hy⟩
        have hy_eq : y = ⟨y₁.val, by rw [Word.len_append]; exact Nat.lt_add_right w'.len y₁.isLt⟩ :=
          Fin.ext rfl
        have hmem : foHintikkaCode k ⟨v', Fin.snoc ps₁' y₁⟩ ∈
            Finset.univ.image (fun x₁ : Fin v.len ↦ foHintikkaCode k ⟨v, Fin.snoc ps₁ x₁⟩) := by
          rw [hv]; exact Finset.mem_image_of_mem _ (Finset.mem_univ y₁)
        obtain ⟨x₁, _, hx₁⟩ := Finset.mem_image.mp hmem
        refine ⟨⟨x₁.val, by rw [Word.len_append]; exact Nat.lt_add_right w.len x₁.isLt⟩, ?_⟩
        rw [hy_eq, appendTuple_snoc_left, appendTuple_snoc_left,
          foHintikkaCode_comp k (finInsertMid s₁ s₂)
            ⟨v.append w, appendTuple (Fin.snoc ps₁ x₁) ps₂⟩,
          foHintikkaCode_comp k (finInsertMid s₁ s₂)
            ⟨v'.append w', appendTuple (Fin.snoc ps₁' y₁) ps₂'⟩,
          foHintikkaCode_append k hx₁ hw_down]
      · let y₂ : Fin w'.len := ⟨y.val - v'.len, by
          have hlt : y.val < v'.len + w'.len := Word.len_append v' w' ▸ y.isLt
          omega⟩
        have hy_eq : y = ⟨v'.len + y₂.val, by rw [Word.len_append]; omega⟩ :=
          Fin.ext (by simp [y₂]; omega)
        have hmem : foHintikkaCode k ⟨w', Fin.snoc ps₂' y₂⟩ ∈
            Finset.univ.image (fun x₂ : Fin w.len ↦ foHintikkaCode k ⟨w, Fin.snoc ps₂ x₂⟩) := by
          rw [hw]; exact Finset.mem_image_of_mem _ (Finset.mem_univ y₂)
        obtain ⟨x₂, _, hx₂⟩ := Finset.mem_image.mp hmem
        refine ⟨⟨v.len + x₂.val, by rw [Word.len_append]; omega⟩, ?_⟩
        have hsnoc : Fin.snoc (appendTuple ps₁' ps₂') y =
            appendTuple ps₁' (Fin.snoc ps₂' y₂) := by
          rw [hy_eq, appendTuple_snoc_right]
        rw [hsnoc, appendTuple_snoc_right, foHintikkaCode_append k hv_down hx₂]

/-- **Theorem 1 (`preservation`, FO part)**: $\equiv_{\FO_k}$ is a congruence with respect to
word concatenation for every $k \in \mathbb{N}$. -/
theorem wordEquivFO_append (k : ℕ) {v v' w w' : Word}
    (hv : WordEquivFO (FORankFragment k) v v')
    (hw : WordEquivFO (FORankFragment k) w w') :
    WordEquivFO (FORankFragment k) (v.append w) (v'.append w') := by
  have hv_code : foHintikkaCode k ⟨v, Fin.elim0⟩ = foHintikkaCode k ⟨v', Fin.elim0⟩ :=
    (foHintikkaCode_eq_iff k 0 _ _).mpr fun φ hφ ↦ hv φ hφ
  have hw_code : foHintikkaCode k ⟨w, Fin.elim0⟩ = foHintikkaCode k ⟨w', Fin.elim0⟩ :=
    (foHintikkaCode_eq_iff k 0 _ _).mpr fun φ hφ ↦ hw φ hφ
  have hvw_code := foHintikkaCode_append k hv_code hw_code
  have h_elim : appendTuple (v := v) (w := w) Fin.elim0 Fin.elim0 = Fin.elim0 :=
    funext fun i ↦ i.elim0
  have h_elim' : appendTuple (v := v') (w := w') Fin.elim0 Fin.elim0 = Fin.elim0 :=
    funext fun i ↦ i.elim0
  rw [h_elim, h_elim'] at hvw_code
  intro φ hφ
  exact (foHintikkaCode_eq_iff k 0 _ _).mp hvw_code φ hφ

end Papers.arxiv_2202_10180
