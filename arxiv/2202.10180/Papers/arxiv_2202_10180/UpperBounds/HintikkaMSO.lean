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

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma
public import «Papers».arxiv_2202_10180.UpperBounds.HintikkaFO

/-!
# Monadic Second-Order Depth-$k$ Hintikka Codes and Concatenation Congruence

This module formalizes the $(r, s)$-interpretation type counts $O_k(r, s)$ and $M_k(m)$ from
Section 6 (Appendix), depth-$k$ monadic second-order Hintikka codes (`MSOHintikkaCode`) with
their isolating characteristic formulas, finiteness of the rank-$k$ MSO type quotients, and the
MSO part of **Theorem 1** (`\label{preservation}`, congruence of $\equiv_{\MSO_k}$ under word
concatenation) from Lauri Hella and Miikka Vilander, *Defining long words succinctly in FO and
MSO* (`arXiv:2202.10180v1`).

## Main declarations

- `Papers.«arxiv-2202.10180».InterpMSO`, `Papers.«arxiv-2202.10180».InterpEquivMSO`,
  `Papers.«arxiv-2202.10180».numInterpTypesMSO2`, `Papers.«arxiv-2202.10180».numInterpTypesMSO`,
  `Papers.«arxiv-2202.10180».numInterpTypesMSO_zero_eq`
- `Papers.«arxiv-2202.10180».MSOHintikkaCode`, `Papers.«arxiv-2202.10180».msoHintikkaCode`,
  `Papers.«arxiv-2202.10180».msoHintikkaCode_eq_iff`
- `Papers.«arxiv-2202.10180».wordEquivMSO_append`

## Source correspondence

- `singlewords.tex` (`arXiv:2202.10180v1`):
  - Section 3.1 (`\label{preservation}`): Theorem 1 (MSO part).
  - Section 6 (Appendix): $(r, s)$-interpretations and $O_k(r, s), M_k(m)$.
-/

public section

namespace Papers.arxiv_2202_10180

/-! ### Monadic Second-Order $(r, s)$-Interpretations and Rank-$k$ Type Counts -/

/-- An $(r, s)$-interpretation $(w, \bar P, \bar p)$ consisting of a nonempty word $w \in \Sigma^+$,
$r$ subsets $\bar P \in \mathcal{P}([w])^r$, and $s$ positions $\bar p \in [w]^s$
(Appendix, Section 6). -/
structure InterpMSO (r s : ℕ) : Type where
  /-- The underlying nonempty word $w \in \Sigma^+$. -/
  word : Word
  /-- Interpretation of the `r` free monadic second-order variables. -/
  sets : Fin r → Set (Fin word.len)
  /-- Interpretation of the `s` free first-order variables. -/
  elems : Fin s → Fin word.len

/-- Quantifier-rank-$k$ equivalence $I \equiv_{\MSO_k} J$ on $(r, s)$-interpretations. -/
@[expose] def InterpEquivMSO (k r s : ℕ) (I J : InterpMSO r s) : Prop :=
  ∀ φ : MSOFormula r s, φ.qr ≤ k →
    (φ.Eval I.word I.sets I.elems ↔ φ.Eval J.word J.sets J.elems)

/-- Setoid of $\equiv_{\MSO_k}$ on $(r, s)$-interpretations. -/
@[expose] def interpEquivMSOSetoid (k r s : ℕ) : Setoid (InterpMSO r s) where
  r := InterpEquivMSO k r s
  iseqv := ⟨fun _ _ _ ↦ Iff.rfl, fun h φ hφ ↦ (h φ hφ).symm,
    fun h₁ h₂ φ hφ ↦ (h₁ φ hφ).trans (h₂ φ hφ)⟩

/-- Number $O_k(r, s)$ of $\MSO_k$-types of $(r, s)$-interpretations (Appendix, Section 6). -/
noncomputable def numInterpTypesMSO2 (k r s : ℕ) : ℕ :=
  Nat.card (Quotient (interpEquivMSOSetoid k r s))

/-- Total number $M_k(m) = \sum_{r + s = m} O_k(r, s)$ of $\MSO_k$-types of interpretations with
$m$ total free variables (Appendix, Section 6). -/
noncomputable def numInterpTypesMSO (k m : ℕ) : ℕ :=
  ∑ s ∈ Finset.range (m + 1), numInterpTypesMSO2 k (m - s) s

/-- For $m = 0$, $M_k(0) = N_{\MSO_k}$. -/
theorem numInterpTypesMSO_zero_eq (k : ℕ) :
    numInterpTypesMSO k 0 = numTypesMSO (MSORankFragment k) := by
  rw [numInterpTypesMSO, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
  unfold numInterpTypesMSO2 numTypesMSO
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.map (fun I : InterpMSO 0 0 ↦ I.word) fun I J h φ hφ ↦ by
      have hs : I.sets = Fin.elim0 := Subsingleton.elim _ _
      have hs' : J.sets = Fin.elim0 := Subsingleton.elim _ _
      have he : I.elems = Fin.elim0 := Subsingleton.elim _ _
      have he' : J.elems = Fin.elim0 := Subsingleton.elim _ _
      simpa only [MSOFormula.Sat, ← hs, ← hs', ← he, ← he'] using h φ hφ)
    ⟨?_, ?_⟩)
  · rintro ⟨I⟩ ⟨J⟩ hq
    apply Quotient.sound
    intro φ hφ
    have hvw := Quotient.exact hq φ hφ
    have hs : I.sets = Fin.elim0 := Subsingleton.elim _ _
    have hs' : J.sets = Fin.elim0 := Subsingleton.elim _ _
    have he : I.elems = Fin.elim0 := Subsingleton.elim _ _
    have he' : J.elems = Fin.elim0 := Subsingleton.elim _ _
    simpa only [MSOFormula.Sat, ← hs, ← hs', ← he, ← he'] using hvw
  · rintro ⟨w⟩
    exact ⟨Quotient.mk _ ⟨w, Fin.elim0, Fin.elim0⟩, rfl⟩

/-! ### Depth-$k$ MSO Hintikka Codes and Characteristic Formulas -/

/-- Depth-$k$ monadic second-order Hintikka code encoding the complete $\MSO_k$-type of an
$(r, s)$-interpretation. -/
@[expose] def MSOHintikkaCode : ℕ → ℕ → ℕ → Type
  | 0, r, s => (Fin s → Letter) × (Fin s → Fin s → Bool) × (Fin r → Fin s → Bool)
  | k + 1, r, s => Finset (MSOHintikkaCode k (r + 1) s) × Finset (MSOHintikkaCode k r (s + 1))

instance instDecidableEqMSOHintikkaCode : ∀ (k r s : ℕ), DecidableEq (MSOHintikkaCode k r s)
  | 0, _, _ =>
    inferInstanceAs (DecidableEq
      ((Fin _ → Letter) × (Fin _ → Fin _ → Bool) × (Fin _ → Fin _ → Bool)))
  | k + 1, r, s =>
    let _ : DecidableEq (MSOHintikkaCode k (r + 1) s) := instDecidableEqMSOHintikkaCode k (r + 1) s
    let _ : DecidableEq (MSOHintikkaCode k r (s + 1)) := instDecidableEqMSOHintikkaCode k r (s + 1)
    inferInstanceAs (DecidableEq
      (Finset (MSOHintikkaCode k (r + 1) s) × Finset (MSOHintikkaCode k r (s + 1))))

/-- Finiteness of `MSOHintikkaCode k r s` for every rank `k` and arities `r, s`. -/
instance instFintypeMSOHintikkaCode : ∀ (k r s : ℕ), Fintype (MSOHintikkaCode k r s)
  | 0, _, _ =>
    inferInstanceAs (Fintype
      ((Fin _ → Letter) × (Fin _ → Fin _ → Bool) × (Fin _ → Fin _ → Bool)))
  | k + 1, r, s =>
    let _ : Fintype (MSOHintikkaCode k (r + 1) s) := instFintypeMSOHintikkaCode k (r + 1) s
    let _ : Fintype (MSOHintikkaCode k r (s + 1)) := instFintypeMSOHintikkaCode k r (s + 1)
    inferInstanceAs (Fintype
      (Finset (MSOHintikkaCode k (r + 1) s) × Finset (MSOHintikkaCode k r (s + 1))))

/-- The depth-$k$ MSO Hintikka code realized by an $(r, s)$-interpretation `I`. -/
noncomputable def msoHintikkaCode :
    ∀ (k : ℕ) {r s : ℕ}, InterpMSO r s → MSOHintikkaCode k r s := by
  classical
  exact fun k {r s} I ↦ match k with
    | 0 =>
      (fun i ↦ I.word.charAt (I.elems i),
        fun i j ↦ decide (I.elems i < I.elems j),
        fun X i ↦ decide (I.elems i ∈ I.sets X))
    | k + 1 =>
      (Finset.univ.image fun X : Set (Fin I.word.len) ↦
          msoHintikkaCode k ⟨I.word, Fin.snoc I.sets X, I.elems⟩,
        Finset.univ.image fun x : Fin I.word.len ↦
          msoHintikkaCode k ⟨I.word, I.sets, Fin.snoc I.elems x⟩)

private def insertVarFOMSO : ∀ {r s : ℕ}, Fin (s + 1) → MSOFormula r s → MSOFormula r (s + 1)
  | _, _, idx, .eq i j => .eq (idx.succAbove i) (idx.succAbove j)
  | _, _, idx, .lt i j => .lt (idx.succAbove i) (idx.succAbove j)
  | _, _, idx, .predL i => .predL (idx.succAbove i)
  | _, _, idx, .predR i => .predR (idx.succAbove i)
  | _, _, idx, .mem X i => .mem X (idx.succAbove i)
  | _, _, _, .top => .top
  | _, _, _, .bot => .bot
  | _, _, idx, .not φ => .not (insertVarFOMSO idx φ)
  | _, _, idx, .and φ ψ => .and (insertVarFOMSO idx φ) (insertVarFOMSO idx ψ)
  | _, _, idx, .or φ ψ => .or (insertVarFOMSO idx φ) (insertVarFOMSO idx ψ)
  | _, _, idx, .imp φ ψ => .imp (insertVarFOMSO idx φ) (insertVarFOMSO idx ψ)
  | _, _, idx, .exFO φ => .exFO (insertVarFOMSO idx.castSucc φ)
  | _, _, idx, .allFO φ => .allFO (insertVarFOMSO idx.castSucc φ)
  | _, _, idx, .exSO φ => .exSO (insertVarFOMSO idx φ)
  | _, _, idx, .allSO φ => .allSO (insertVarFOMSO idx φ)

private theorem qr_insertVarFOMSO :
    ∀ {r s : ℕ} (idx : Fin (s + 1)) (φ : MSOFormula r s), (insertVarFOMSO idx φ).qr = φ.qr
  | _, _, _, .eq _ _ | _, _, _, .lt _ _ | _, _, _, .predL _ | _, _, _, .predR _
  | _, _, _, .mem _ _ | _, _, _, .top | _, _, _, .bot => rfl
  | _, _, idx, .not φ => qr_insertVarFOMSO idx φ
  | _, _, idx, .and φ ψ | _, _, idx, .or φ ψ | _, _, idx, .imp φ ψ => by
    simp only [insertVarFOMSO, MSOFormula.qr, qr_insertVarFOMSO idx φ, qr_insertVarFOMSO idx ψ]
  | _, _, idx, .exFO φ | _, _, idx, .allFO φ => by
    simp only [insertVarFOMSO, MSOFormula.qr, qr_insertVarFOMSO idx.castSucc φ]
  | _, _, idx, .exSO φ | _, _, idx, .allSO φ => by
    simp only [insertVarFOMSO, MSOFormula.qr, qr_insertVarFOMSO idx φ]

private theorem insertNth_snoc_castSuccMSO {α : Type*} {s : ℕ} (idx : Fin (s + 1))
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

private theorem eval_insertVarFOMSO (w : Word) :
    ∀ {r s : ℕ} (idx : Fin (s + 1)) (φ : MSOFormula r s) (Xs : Fin r → Set (Fin w.len))
      (xs : Fin s → Fin w.len) (x : Fin w.len),
      (insertVarFOMSO idx φ).Eval w Xs (Fin.insertNth idx x xs) ↔ φ.Eval w Xs xs
  | _, _, idx, .eq i j, _, xs, x => by
    simp only [insertVarFOMSO, MSOFormula.Eval, Fin.insertNth_apply_succAbove]
  | _, _, idx, .lt i j, _, xs, x => by
    simp only [insertVarFOMSO, MSOFormula.Eval, Fin.insertNth_apply_succAbove]
  | _, _, idx, .predL i, _, xs, x => by
    simp only [insertVarFOMSO, MSOFormula.Eval, Fin.insertNth_apply_succAbove]
  | _, _, idx, .predR i, _, xs, x => by
    simp only [insertVarFOMSO, MSOFormula.Eval, Fin.insertNth_apply_succAbove]
  | _, _, idx, .mem X i, Xs, xs, x => by
    simp only [insertVarFOMSO, MSOFormula.Eval, Fin.insertNth_apply_succAbove]
  | _, _, _, .top, _, _, _ => Iff.rfl
  | _, _, _, .bot, _, _, _ => Iff.rfl
  | _, _, idx, .not φ, Xs, xs, x => by
    simp only [insertVarFOMSO, MSOFormula.Eval]
    exact not_congr (eval_insertVarFOMSO w idx φ Xs xs x)
  | _, _, idx, .and φ ψ, Xs, xs, x => by
    simp only [insertVarFOMSO, MSOFormula.Eval]
    exact and_congr (eval_insertVarFOMSO w idx φ Xs xs x) (eval_insertVarFOMSO w idx ψ Xs xs x)
  | _, _, idx, .or φ ψ, Xs, xs, x => by
    simp only [insertVarFOMSO, MSOFormula.Eval]
    exact or_congr (eval_insertVarFOMSO w idx φ Xs xs x) (eval_insertVarFOMSO w idx ψ Xs xs x)
  | _, _, idx, .imp φ ψ, Xs, xs, x => by
    simp only [insertVarFOMSO, MSOFormula.Eval]
    exact imp_congr (eval_insertVarFOMSO w idx φ Xs xs x) (eval_insertVarFOMSO w idx ψ Xs xs x)
  | _, _, idx, .exFO φ, Xs, xs, x => by
    simp only [insertVarFOMSO, MSOFormula.Eval]
    exact exists_congr fun y ↦ by
      rw [insertNth_snoc_castSuccMSO]
      exact eval_insertVarFOMSO w idx.castSucc φ Xs (Fin.snoc xs y) x
  | _, _, idx, .allFO φ, Xs, xs, x => by
    simp only [insertVarFOMSO, MSOFormula.Eval]
    exact forall_congr' fun y ↦ by
      rw [insertNth_snoc_castSuccMSO]
      exact eval_insertVarFOMSO w idx.castSucc φ Xs (Fin.snoc xs y) x
  | _, _, idx, .exSO φ, Xs, xs, x => by
    simp only [insertVarFOMSO, MSOFormula.Eval]
    exact exists_congr fun X ↦ eval_insertVarFOMSO w idx φ (Fin.snoc Xs X) xs x
  | _, _, idx, .allSO φ, Xs, xs, x => by
    simp only [insertVarFOMSO, MSOFormula.Eval]
    exact forall_congr' fun X ↦ eval_insertVarFOMSO w idx φ (Fin.snoc Xs X) xs x

private theorem snoc_eq_insertNth_lastMSO {α : Type*} {s : ℕ} (xs : Fin s → α) (x : α) :
    Fin.snoc (α := fun _ ↦ α) xs x = Fin.insertNth (Fin.last s) x xs := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

/-- Identical depth-$k$ MSO Hintikka codes imply $\equiv_{\MSO_k}$. -/
theorem interpEquivMSO_of_msoHintikkaCode_eq :
    ∀ {k r s : ℕ} {I J : InterpMSO r s},
      msoHintikkaCode k I = msoHintikkaCode k J → InterpEquivMSO k r s I J
  | 0, r, s, I, J, hcode => by
    obtain ⟨hl, hrest⟩ := Prod.mk.inj hcode
    obtain ⟨ho, hm⟩ := Prod.mk.inj hrest
    clear hcode hrest
    intro φ hqr
    induction φ with
    | eq i j =>
      simp only [MSOFormula.Eval]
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
      simpa only [MSOFormula.Eval, decide_eq_decide] using congrFun₂ ho i j
    | predL i =>
      simp only [MSOFormula.Eval]
      exact iff_of_eq (congrArg (· = .l) (congrFun hl i))
    | predR i =>
      simp only [MSOFormula.Eval]
      exact iff_of_eq (congrArg (· = .r) (congrFun hl i))
    | mem X i =>
      simpa only [MSOFormula.Eval, decide_eq_decide] using congrFun₂ hm X i
    | top => exact Iff.rfl
    | bot => exact Iff.rfl
    | not φ ih => exact not_congr (ih (I := I) (J := J) hl ho hm hqr)
    | and φ ψ ih₁ ih₂ =>
      simp only [MSOFormula.qr, Nat.max_le] at hqr
      exact and_congr (ih₁ (I := I) (J := J) hl ho hm hqr.1)
        (ih₂ (I := I) (J := J) hl ho hm hqr.2)
    | or φ ψ ih₁ ih₂ =>
      simp only [MSOFormula.qr, Nat.max_le] at hqr
      exact or_congr (ih₁ (I := I) (J := J) hl ho hm hqr.1)
        (ih₂ (I := I) (J := J) hl ho hm hqr.2)
    | imp φ ψ ih₁ ih₂ =>
      simp only [MSOFormula.qr, Nat.max_le] at hqr
      exact imp_congr (ih₁ (I := I) (J := J) hl ho hm hqr.1)
        (ih₂ (I := I) (J := J) hl ho hm hqr.2)
    | exFO _ | allFO _ | exSO _ | allSO _ => simp [MSOFormula.qr] at hqr
  | k + 1, r, s, I, J, hcode => by
    obtain ⟨hSO, hFO⟩ := Prod.mk.inj hcode
    clear hcode
    have hdown : InterpEquivMSO k r s I J := by
      let x₀ : Fin I.word.len := ⟨0, I.word.len_pos⟩
      have hmem : msoHintikkaCode k ⟨I.word, I.sets, Fin.snoc I.elems x₀⟩ ∈
          Finset.univ.image (fun y : Fin J.word.len ↦
            msoHintikkaCode k ⟨J.word, J.sets, Fin.snoc J.elems y⟩) := by
        rw [← hFO]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ x₀)
      obtain ⟨y₀, _, hy₀⟩ := Finset.mem_image.mp hmem
      intro ψ hψ
      rw [← eval_insertVarFOMSO I.word (Fin.last s) ψ I.sets I.elems x₀,
        ← eval_insertVarFOMSO J.word (Fin.last s) ψ J.sets J.elems y₀,
        ← snoc_eq_insertNth_lastMSO, ← snoc_eq_insertNth_lastMSO]
      exact interpEquivMSO_of_msoHintikkaCode_eq hy₀.symm (insertVarFOMSO (Fin.last s) ψ)
        (by rwa [qr_insertVarFOMSO])
    intro φ hqr
    induction φ with
    | eq _ _ | lt _ _ | predL _ | predR _ | mem _ _ | top | bot =>
      exact hdown _ (Nat.zero_le _)
    | not φ ih => exact not_congr (ih (I := I) (J := J) hSO hFO hdown hqr)
    | and φ ψ ih₁ ih₂ =>
      simp only [MSOFormula.qr, Nat.max_le] at hqr
      exact and_congr (ih₁ (I := I) (J := J) hSO hFO hdown hqr.1)
        (ih₂ (I := I) (J := J) hSO hFO hdown hqr.2)
    | or φ ψ ih₁ ih₂ =>
      simp only [MSOFormula.qr, Nat.max_le] at hqr
      exact or_congr (ih₁ (I := I) (J := J) hSO hFO hdown hqr.1)
        (ih₂ (I := I) (J := J) hSO hFO hdown hqr.2)
    | imp φ ψ ih₁ ih₂ =>
      simp only [MSOFormula.qr, Nat.max_le] at hqr
      exact imp_congr (ih₁ (I := I) (J := J) hSO hFO hdown hqr.1)
        (ih₂ (I := I) (J := J) hSO hFO hdown hqr.2)
    | exFO ψ =>
      simp only [MSOFormula.qr, Nat.add_le_add_iff_right] at hqr
      simp only [MSOFormula.Eval]
      constructor
      · rintro ⟨x, hx⟩
        have hmem : msoHintikkaCode k ⟨I.word, I.sets, Fin.snoc I.elems x⟩ ∈
            Finset.univ.image (fun y : Fin J.word.len ↦
              msoHintikkaCode k ⟨J.word, J.sets, Fin.snoc J.elems y⟩) := by
          rw [← hFO]; exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
        obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hmem
        exact ⟨y, (interpEquivMSO_of_msoHintikkaCode_eq hy.symm ψ hqr).mp hx⟩
      · rintro ⟨y, hy⟩
        have hmem : msoHintikkaCode k ⟨J.word, J.sets, Fin.snoc J.elems y⟩ ∈
            Finset.univ.image (fun x : Fin I.word.len ↦
              msoHintikkaCode k ⟨I.word, I.sets, Fin.snoc I.elems x⟩) := by
          rw [hFO]; exact Finset.mem_image_of_mem _ (Finset.mem_univ y)
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
        exact ⟨x, (interpEquivMSO_of_msoHintikkaCode_eq hx ψ hqr).mpr hy⟩
    | allFO ψ =>
      simp only [MSOFormula.qr, Nat.add_le_add_iff_right] at hqr
      simp only [MSOFormula.Eval]
      constructor
      · intro hall y
        have hmem : msoHintikkaCode k ⟨J.word, J.sets, Fin.snoc J.elems y⟩ ∈
            Finset.univ.image (fun x : Fin I.word.len ↦
              msoHintikkaCode k ⟨I.word, I.sets, Fin.snoc I.elems x⟩) := by
          rw [hFO]; exact Finset.mem_image_of_mem _ (Finset.mem_univ y)
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
        exact (interpEquivMSO_of_msoHintikkaCode_eq hx ψ hqr).mp (hall x)
      · intro hall x
        have hmem : msoHintikkaCode k ⟨I.word, I.sets, Fin.snoc I.elems x⟩ ∈
            Finset.univ.image (fun y : Fin J.word.len ↦
              msoHintikkaCode k ⟨J.word, J.sets, Fin.snoc J.elems y⟩) := by
          rw [← hFO]; exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
        obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hmem
        exact (interpEquivMSO_of_msoHintikkaCode_eq hy.symm ψ hqr).mpr (hall y)
    | exSO ψ =>
      simp only [MSOFormula.qr, Nat.add_le_add_iff_right] at hqr
      simp only [MSOFormula.Eval]
      constructor
      · rintro ⟨X, hX⟩
        have hmem : msoHintikkaCode k ⟨I.word, Fin.snoc I.sets X, I.elems⟩ ∈
            Finset.univ.image (fun Y : Set (Fin J.word.len) ↦
              msoHintikkaCode k ⟨J.word, Fin.snoc J.sets Y, J.elems⟩) := by
          rw [← hSO]; exact Finset.mem_image_of_mem _ (Finset.mem_univ X)
        obtain ⟨Y, _, hY⟩ := Finset.mem_image.mp hmem
        exact ⟨Y, (interpEquivMSO_of_msoHintikkaCode_eq hY.symm ψ hqr).mp hX⟩
      · rintro ⟨Y, hY⟩
        have hmem : msoHintikkaCode k ⟨J.word, Fin.snoc J.sets Y, J.elems⟩ ∈
            Finset.univ.image (fun X : Set (Fin I.word.len) ↦
              msoHintikkaCode k ⟨I.word, Fin.snoc I.sets X, I.elems⟩) := by
          rw [hSO]; exact Finset.mem_image_of_mem _ (Finset.mem_univ Y)
        obtain ⟨X, _, hX⟩ := Finset.mem_image.mp hmem
        exact ⟨X, (interpEquivMSO_of_msoHintikkaCode_eq hX ψ hqr).mpr hY⟩
    | allSO ψ =>
      simp only [MSOFormula.qr, Nat.add_le_add_iff_right] at hqr
      simp only [MSOFormula.Eval]
      constructor
      · intro hall Y
        have hmem : msoHintikkaCode k ⟨J.word, Fin.snoc J.sets Y, J.elems⟩ ∈
            Finset.univ.image (fun X : Set (Fin I.word.len) ↦
              msoHintikkaCode k ⟨I.word, Fin.snoc I.sets X, I.elems⟩) := by
          rw [hSO]; exact Finset.mem_image_of_mem _ (Finset.mem_univ Y)
        obtain ⟨X, _, hX⟩ := Finset.mem_image.mp hmem
        exact (interpEquivMSO_of_msoHintikkaCode_eq hX ψ hqr).mp (hall X)
      · intro hall X
        have hmem : msoHintikkaCode k ⟨I.word, Fin.snoc I.sets X, I.elems⟩ ∈
            Finset.univ.image (fun Y : Set (Fin J.word.len) ↦
              msoHintikkaCode k ⟨J.word, Fin.snoc J.sets Y, J.elems⟩) := by
          rw [← hSO]; exact Finset.mem_image_of_mem _ (Finset.mem_univ X)
        obtain ⟨Y, _, hY⟩ := Finset.mem_image.mp hmem
        exact (interpEquivMSO_of_msoHintikkaCode_eq hY.symm ψ hqr).mpr (hall Y)

private def listConjMSO {r s : ℕ} : List (MSOFormula r s) → MSOFormula r s
  | [] => .top
  | φ :: fs => .and φ (listConjMSO fs)

private def listDisjMSO {r s : ℕ} : List (MSOFormula r s) → MSOFormula r s
  | [] => .bot
  | φ :: fs => .or φ (listDisjMSO fs)

private theorem qr_listConjMSO {r s k : ℕ} :
    ∀ {l : List (MSOFormula r s)}, (∀ φ ∈ l, φ.qr ≤ k) → (listConjMSO l).qr ≤ k
  | [], _ => Nat.zero_le k
  | φ :: _, h =>
    Nat.max_le.mpr ⟨h φ List.mem_cons_self,
      qr_listConjMSO fun ψ hψ ↦ h ψ (List.mem_cons_of_mem φ hψ)⟩

private theorem qr_listDisjMSO {r s k : ℕ} :
    ∀ {l : List (MSOFormula r s)}, (∀ φ ∈ l, φ.qr ≤ k) → (listDisjMSO l).qr ≤ k
  | [], _ => Nat.zero_le k
  | φ :: _, h =>
    Nat.max_le.mpr ⟨h φ List.mem_cons_self,
      qr_listDisjMSO fun ψ hψ ↦ h ψ (List.mem_cons_of_mem φ hψ)⟩

private theorem eval_listConjMSO (w : Word) {r s : ℕ} (Xs : Fin r → Set (Fin w.len))
    (xs : Fin s → Fin w.len) :
    ∀ l : List (MSOFormula r s), (listConjMSO l).Eval w Xs xs ↔ ∀ φ ∈ l, φ.Eval w Xs xs
  | [] => by simp [listConjMSO, MSOFormula.Eval]
  | φ :: fs => by
    simp only [listConjMSO, MSOFormula.Eval, List.forall_mem_cons, eval_listConjMSO w Xs xs fs]

private theorem eval_listDisjMSO (w : Word) {r s : ℕ} (Xs : Fin r → Set (Fin w.len))
    (xs : Fin s → Fin w.len) :
    ∀ l : List (MSOFormula r s), (listDisjMSO l).Eval w Xs xs ↔ ∃ φ ∈ l, φ.Eval w Xs xs
  | [] => by simp [listDisjMSO, MSOFormula.Eval]
  | φ :: fs => by
    simp only [listDisjMSO, MSOFormula.Eval, List.exists_mem_cons_iff, eval_listDisjMSO w Xs xs fs]

/-- Characteristic formula of quantifier rank $\le k$ isolating an MSO Hintikka code. -/
noncomputable def hintikkaFormulaMSO : ∀ {k r s : ℕ}, MSOHintikkaCode k r s → MSOFormula r s
  | 0, r, s, (letters, ord, mem) =>
    .and
      (listConjMSO ((List.finRange s).map fun i ↦
        match letters i with | .l => .predL i | .r => .predR i))
      (.and
        (listConjMSO ((List.finRange s).flatMap fun i ↦ (List.finRange s).map fun j ↦
          if ord i j then .lt i j else .not (.lt i j)))
        (listConjMSO ((List.finRange r).flatMap fun X ↦ (List.finRange s).map fun i ↦
          if mem X i then .mem X i else .not (.mem X i))))
  | _ + 1, _, _, (nextSO, nextFO) =>
    .and
      (.and
        (listConjMSO (nextSO.toList.map fun c ↦ .exSO (hintikkaFormulaMSO c)))
        (.allSO (listDisjMSO (nextSO.toList.map hintikkaFormulaMSO))))
      (.and
        (listConjMSO (nextFO.toList.map fun c ↦ .exFO (hintikkaFormulaMSO c)))
        (.allFO (listDisjMSO (nextFO.toList.map hintikkaFormulaMSO))))

theorem qr_hintikkaFormulaMSO :
    ∀ {k r s : ℕ} (c : MSOHintikkaCode k r s), (hintikkaFormulaMSO c).qr ≤ k
  | 0, _, _, (letters, ord, mem) => by
    simp only [hintikkaFormulaMSO, MSOFormula.qr, Nat.max_le]
    refine ⟨qr_listConjMSO ?_, qr_listConjMSO ?_, qr_listConjMSO ?_⟩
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
    · intro φ hφ
      rw [List.mem_flatMap] at hφ
      obtain ⟨X, _, hφ'⟩ := hφ
      rw [List.mem_map] at hφ'
      obtain ⟨i, _, rfl⟩ := hφ'
      split <;> rfl
  | k + 1, _, _, (nextSO, nextFO) => by
    simp only [hintikkaFormulaMSO, MSOFormula.qr, Nat.max_le]
    refine ⟨⟨qr_listConjMSO ?_, Nat.succ_le_succ (qr_listDisjMSO ?_)⟩,
      qr_listConjMSO ?_, Nat.succ_le_succ (qr_listDisjMSO ?_)⟩
    · intro φ hφ; rw [List.mem_map] at hφ; obtain ⟨c, _, rfl⟩ := hφ
      exact Nat.succ_le_succ (qr_hintikkaFormulaMSO c)
    · intro φ hφ; rw [List.mem_map] at hφ; obtain ⟨c, _, rfl⟩ := hφ
      exact qr_hintikkaFormulaMSO c
    · intro φ hφ; rw [List.mem_map] at hφ; obtain ⟨c, _, rfl⟩ := hφ
      exact Nat.succ_le_succ (qr_hintikkaFormulaMSO c)
    · intro φ hφ; rw [List.mem_map] at hφ; obtain ⟨c, _, rfl⟩ := hφ
      exact qr_hintikkaFormulaMSO c

theorem eval_hintikkaFormulaMSO_iff :
    ∀ {k r s : ℕ} (c : MSOHintikkaCode k r s) (w : Word)
      (Xs : Fin r → Set (Fin w.len)) (xs : Fin s → Fin w.len),
      (hintikkaFormulaMSO c).Eval w Xs xs ↔ msoHintikkaCode k ⟨w, Xs, xs⟩ = c
  | 0, _, _, (letters, ord, mem), w, Xs, xs => by
    classical
    simp only [hintikkaFormulaMSO, MSOFormula.Eval, eval_listConjMSO, List.mem_map,
      List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff,
      List.mem_flatMap, msoHintikkaCode]
    constructor
    · rintro ⟨hl, ho, hm⟩
      refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ funext fun j ↦ ?_)
        (funext fun X ↦ funext fun i ↦ ?_))
      · have hli := hl i
        cases hci : letters i <;> rw [hci] at hli <;>
          dsimp only [MSOFormula.Eval] at hli <;> exact hli.trans hci.symm
      · have hoij := ho _ i j rfl
        by_cases h : ord i j = true
        · rw [h] at hoij
          simp only [ite_true, MSOFormula.Eval] at hoij
          simp [hoij, h]
        · have hf : ord i j = false := Bool.eq_false_iff.mpr h
          rw [hf] at hoij
          simp only [Bool.false_eq_true, ite_false, MSOFormula.Eval] at hoij
          simp [hoij, hf]
      · have hmXi := hm _ X i rfl
        by_cases h : mem X i = true
        · rw [h] at hmXi
          simp only [ite_true, MSOFormula.Eval] at hmXi
          simp [hmXi, h]
        · have hf : mem X i = false := Bool.eq_false_iff.mpr h
          rw [hf] at hmXi
          simp only [Bool.false_eq_true, ite_false, MSOFormula.Eval] at hmXi
          simp [hmXi, hf]
    · intro h
      obtain ⟨hl, hrest⟩ := Prod.mk.inj h
      obtain ⟨ho, hm⟩ := Prod.mk.inj hrest
      subst hl ho hm
      refine ⟨fun i ↦ ?_, fun φ i j hφ ↦ ?_, fun φ X i hφ ↦ ?_⟩
      · cases hci : w.charAt (xs i) <;> simp [hci, MSOFormula.Eval]
      · subst hφ; by_cases hlt : xs i < xs j <;> simp [hlt, MSOFormula.Eval]
      · subst hφ; by_cases hmem : xs i ∈ Xs X <;> simp [hmem, MSOFormula.Eval]
  | k + 1, r, s, next, w, Xs, xs => by
    classical
    let next' :
        Finset (MSOHintikkaCode k (r + 1) s) × Finset (MSOHintikkaCode k r (s + 1)) := next
    change (hintikkaFormulaMSO (k := k + 1) next').Eval w Xs xs ↔
      @Eq (Finset (MSOHintikkaCode k (r + 1) s) × Finset (MSOHintikkaCode k r (s + 1)))
        (msoHintikkaCode (k + 1) ⟨w, Xs, xs⟩) next'
    simp only [hintikkaFormulaMSO, MSOFormula.Eval, eval_listConjMSO, eval_listDisjMSO,
      List.mem_map, Finset.mem_toList, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      exists_exists_and_eq_and, msoHintikkaCode]
    simp only [eval_hintikkaFormulaMSO_iff]
    constructor
    · rintro ⟨⟨hSO1, hSO2⟩, ⟨hFO1, hFO2⟩⟩
      refine Prod.ext ?_ ?_
      · ext c
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨X, hX⟩ ↦ hX ▸ (hSO2 X).choose_spec.2 ▸ (hSO2 X).choose_spec.1,
          fun hc ↦ hSO1 c hc⟩
      · ext c
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ (hFO2 x).choose_spec.2 ▸ (hFO2 x).choose_spec.1,
          fun hc ↦ hFO1 c hc⟩
    · intro h
      obtain ⟨hSO, hFO⟩ := Prod.mk.inj h
      refine ⟨⟨fun c hc ↦ ?_, fun X ↦ ?_⟩, ⟨fun c hc ↦ ?_, fun x ↦ ?_⟩⟩
      · rw [← hSO, Finset.mem_image] at hc; obtain ⟨X, _, hX⟩ := hc; exact ⟨X, hX⟩
      · refine ⟨msoHintikkaCode k ⟨w, Fin.snoc Xs X, xs⟩, ?_, rfl⟩
        rw [← hSO]; exact Finset.mem_image_of_mem _ (Finset.mem_univ X)
      · rw [← hFO, Finset.mem_image] at hc; obtain ⟨x, _, hx⟩ := hc; exact ⟨x, hx⟩
      · refine ⟨msoHintikkaCode k ⟨w, Xs, Fin.snoc xs x⟩, ?_, rfl⟩
        rw [← hFO]; exact Finset.mem_image_of_mem _ (Finset.mem_univ x)

/-- Two $(r, s)$-interpretations are $\equiv_{\MSO_k}$-equivalent iff they have the same depth-$k$
Hintikka code. -/
theorem msoHintikkaCode_eq_iff (k r s : ℕ) (I J : InterpMSO r s) :
    msoHintikkaCode k I = msoHintikkaCode k J ↔ InterpEquivMSO k r s I J := by
  refine ⟨interpEquivMSO_of_msoHintikkaCode_eq, fun heq ↦ ?_⟩
  have h1 : (hintikkaFormulaMSO (msoHintikkaCode k J)).Eval J.word J.sets J.elems :=
    (eval_hintikkaFormulaMSO_iff _ J.word J.sets J.elems).mpr rfl
  exact (eval_hintikkaFormulaMSO_iff _ I.word I.sets I.elems).mp
    ((heq _ (qr_hintikkaFormulaMSO _)).mpr h1)

/-- The quotient of $(r, s)$-interpretations by $\equiv_{\MSO_k}$ is finite. -/
instance finite_quotient_interpEquivMSO (k r s : ℕ) :
    Finite (Quotient (interpEquivMSOSetoid k r s)) := by
  refine Finite.of_injective
    (Quotient.lift (msoHintikkaCode k) fun I J h ↦ (msoHintikkaCode_eq_iff k r s I J).mpr h) ?_
  rintro ⟨I⟩ ⟨J⟩ hq
  exact Quotient.sound ((msoHintikkaCode_eq_iff k r s I J).mp hq)

/-- The quotient of $\Sigma^+$ by $\equiv_{\MSO_k}$ is finite. -/
instance finite_quotient_wordEquivMSO_msorankFragment (k : ℕ) :
    Finite (Quotient (wordEquivMSOSetoid (MSORankFragment k))) := by
  refine Finite.of_injective
    (Quotient.lift (fun w ↦ msoHintikkaCode k ⟨w, Fin.elim0, Fin.elim0⟩) fun v w h ↦ ?_) ?_
  · apply (msoHintikkaCode_eq_iff k 0 0 _ _).mpr
    intro φ hφ
    exact h φ hφ
  · rintro ⟨v⟩ ⟨w⟩ hq
    apply Quotient.sound
    intro φ hφ
    exact (msoHintikkaCode_eq_iff k 0 0 _ _).mp hq φ hφ

/-- $N_{\MSO_k} > 0$ for every $k \in \mathbb{N}$. -/
theorem numTypesMSO_msorankFragment_pos (k : ℕ) :
    0 < numTypesMSO (MSORankFragment k) := by
  have : Nonempty (Quotient (wordEquivMSOSetoid (MSORankFragment k))) :=
    ⟨Quotient.mk _ (Word.single .l)⟩
  exact Nat.card_pos

/-- Unfolding lemma for `numInterpTypesMSO2`. -/
theorem numInterpTypesMSO2_def (k r s : ℕ) :
    numInterpTypesMSO2 k r s = Nat.card (Quotient (interpEquivMSOSetoid k r s)) := by
  unfold numInterpTypesMSO2; rfl

/-- Unfolding lemma for `numInterpTypesMSO`. -/
theorem numInterpTypesMSO_def (k m : ℕ) :
    numInterpTypesMSO k m = ∑ s ∈ Finset.range (m + 1), numInterpTypesMSO2 k (m - s) s := by
  unfold numInterpTypesMSO; rfl

/-- Setoid equivalence on `InterpMSO r s` unfolds to `InterpEquivMSO`. -/
@[simp] theorem interpEquivMSOSetoid_iff (k r s : ℕ) (I J : InterpMSO r s) :
    @HasEquiv.Equiv (InterpMSO r s) (@instHasEquivOfSetoid _ (interpEquivMSOSetoid k r s)) I J ↔
      InterpEquivMSO k r s I J := by
  unfold interpEquivMSOSetoid; rfl

/-- Base-case equation for `msoHintikkaCode`. -/
@[simp] theorem msoHintikkaCode_zero {r s : ℕ} (I : InterpMSO r s) :
    msoHintikkaCode 0 I =
      (fun i ↦ I.word.charAt (I.elems i),
        fun i j ↦ decide (I.elems i < I.elems j),
        fun X i ↦ @decide (I.elems i ∈ I.sets X) (Classical.propDecidable _)) :=
  msoHintikkaCode.eq_1 I

/-- Inductive-step equation for `msoHintikkaCode`. -/
@[simp] theorem msoHintikkaCode_succ (k : ℕ) {r s : ℕ} (I : InterpMSO r s) :
    msoHintikkaCode (k + 1) I =
      (Finset.univ.image fun X : Set (Fin I.word.len) ↦
          msoHintikkaCode k ⟨I.word, Fin.snoc I.sets X, I.elems⟩,
        Finset.univ.image fun x : Fin I.word.len ↦
          msoHintikkaCode k ⟨I.word, I.sets, Fin.snoc I.elems x⟩) :=
  msoHintikkaCode.eq_2 I k

/-! ### MSO Congruence under Concatenation — Theorem 1 (`preservation`, MSO part) -/

private def appendSetTuple {v w : Word} {r : ℕ}
    (Ps₁ : Fin r → Set (Fin v.len)) (Ps₂ : Fin r → Set (Fin w.len)) :
    Fin r → Set (Fin (v.append w).len) :=
  fun X ↦ {z | if hz : z.val < v.len then ⟨z.val, hz⟩ ∈ Ps₁ X
    else ⟨z.val - v.len, by
      have hlt : z.val < v.len + w.len := Word.len_append v w ▸ z.isLt
      omega⟩ ∈ Ps₂ X}

private def mapMSOHintikkaCode :
    ∀ (k : ℕ) {r s₁ s₂ : ℕ}, (Fin s₂ → Fin s₁) → MSOHintikkaCode k r s₁ → MSOHintikkaCode k r s₂
  | 0, _, _, _, f, (l, o, m) =>
    (fun i ↦ l (f i), fun i j ↦ o (f i) (f j), fun X i ↦ m X (f i))
  | k + 1, r, _, s₂, f, (nextSO, nextFO) =>
    let _ : DecidableEq (MSOHintikkaCode k (r + 1) s₂) :=
      instDecidableEqMSOHintikkaCode k (r + 1) s₂
    let _ : DecidableEq (MSOHintikkaCode k r (s₂ + 1)) :=
      instDecidableEqMSOHintikkaCode k r (s₂ + 1)
    (nextSO.image (mapMSOHintikkaCode k f),
      nextFO.image (mapMSOHintikkaCode k (Fin.snoc (Fin.castSucc ∘ f) (Fin.last _))))

private theorem msoHintikkaCode_comp :
    ∀ (k : ℕ) {r s₁ s₂ : ℕ} (f : Fin s₂ → Fin s₁) (I : InterpMSO r s₁),
      msoHintikkaCode k ⟨I.word, I.sets, I.elems ∘ f⟩ =
        mapMSOHintikkaCode k f (msoHintikkaCode k I)
  | 0, _, _, _, _, _ => rfl
  | k + 1, _, _, _, f, I => by
    simp only [msoHintikkaCode, mapMSOHintikkaCode]
    refine Prod.ext ?_ ?_
    · ext c
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨X, rfl⟩
        exact ⟨msoHintikkaCode k ⟨I.word, Fin.snoc I.sets X, I.elems⟩, ⟨X, rfl⟩,
          (msoHintikkaCode_comp k f ⟨I.word, Fin.snoc I.sets X, I.elems⟩).symm⟩
      · rintro ⟨_, ⟨X, rfl⟩, rfl⟩
        exact ⟨X, msoHintikkaCode_comp k f ⟨I.word, Fin.snoc I.sets X, I.elems⟩⟩
    · ext c
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨msoHintikkaCode k ⟨I.word, I.sets, Fin.snoc I.elems x⟩, ⟨x, rfl⟩, ?_⟩
        rw [← msoHintikkaCode_comp k]
        congr 1
        congr 1
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        refine ⟨x, ?_⟩
        rw [← msoHintikkaCode_comp k]
        congr 1
        congr 1
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

private theorem appendSetTuple_snoc {v w : Word} {r : ℕ}
    (Ps₁ : Fin r → Set (Fin v.len)) (Ps₂ : Fin r → Set (Fin w.len))
    (X₁ : Set (Fin v.len)) (X₂ : Set (Fin w.len)) :
    Fin.snoc (appendSetTuple Ps₁ Ps₂)
        {z : Fin (v.append w).len |
          if hz : z.val < v.len then ⟨z.val, hz⟩ ∈ X₁
          else ⟨z.val - v.len, by
            have hlt : z.val < v.len + w.len := Word.len_append v w ▸ z.isLt
            omega⟩ ∈ X₂} =
      appendSetTuple (Fin.snoc Ps₁ X₁) (Fin.snoc Ps₂ X₂) := by
  ext Y z
  refine Fin.lastCases ?_ (fun a ↦ ?_) Y
  · simp [appendSetTuple, Fin.snoc_last]
  · simp [appendSetTuple, Fin.snoc_castSucc]

private theorem msoHintikkaCode_append :
    ∀ (k : ℕ) {v v' w w' : Word} {r s₁ s₂ : ℕ}
      {Ps₁ : Fin r → Set (Fin v.len)} {Ps₁' : Fin r → Set (Fin v'.len)}
      {Ps₂ : Fin r → Set (Fin w.len)} {Ps₂' : Fin r → Set (Fin w'.len)}
      {ps₁ : Fin s₁ → Fin v.len} {ps₁' : Fin s₁ → Fin v'.len}
      {ps₂ : Fin s₂ → Fin w.len} {ps₂' : Fin s₂ → Fin w'.len},
      msoHintikkaCode k ⟨v, Ps₁, ps₁⟩ = msoHintikkaCode k ⟨v', Ps₁', ps₁'⟩ →
      msoHintikkaCode k ⟨w, Ps₂, ps₂⟩ = msoHintikkaCode k ⟨w', Ps₂', ps₂'⟩ →
      msoHintikkaCode k ⟨v.append w, appendSetTuple Ps₁ Ps₂, appendTuple ps₁ ps₂⟩ =
        msoHintikkaCode k ⟨v'.append w', appendSetTuple Ps₁' Ps₂', appendTuple ps₁' ps₂'⟩
  | 0, v, v', w, w', r, s₁, s₂, Ps₁, Ps₁', Ps₂, Ps₂', ps₁, ps₁', ps₂, ps₂', hv, hw => by
    obtain ⟨hv1, hvrest⟩ := Prod.mk.inj hv
    obtain ⟨hv2, hv3⟩ := Prod.mk.inj hvrest
    obtain ⟨hw1, hwrest⟩ := Prod.mk.inj hw
    obtain ⟨hw2, hw3⟩ := Prod.mk.inj hwrest
    simp only [msoHintikkaCode]
    refine Prod.ext (funext fun idx ↦ ?_) (Prod.ext (funext fun idx₁ ↦ funext fun idx₂ ↦ ?_)
      (funext fun X ↦ funext fun idx ↦ ?_))
    · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
      · simp only [appendTuple, Fin.addCases_left, Word.charAt_append_left]
        exact congrFun hv1 i
      · simp only [appendTuple, Fin.addCases_right, Word.charAt_append_right]
        exact congrFun hw1 j
    · refine Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) idx₁ <;>
        refine Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) idx₂
      · simp only [appendTuple, Fin.addCases_left, Fin.mk_lt_mk]
        exact congrFun₂ hv2 i₁ i₂
      · refine decide_eq_decide.mpr ?_
        simp only [appendTuple, Fin.addCases_left, Fin.addCases_right, Fin.mk_lt_mk]
        exact ⟨fun _ ↦ Nat.lt_add_right _ (ps₁' i₁).isLt,
          fun _ ↦ Nat.lt_add_right _ (ps₁ i₁).isLt⟩
      · refine decide_eq_decide.mpr ?_
        simp only [appendTuple, Fin.addCases_left, Fin.addCases_right, Fin.mk_lt_mk]
        exact ⟨fun h ↦ by have := (ps₁ i₂).isLt; omega,
          fun h ↦ by have := (ps₁' i₂).isLt; omega⟩
      · simp only [appendTuple, Fin.addCases_right, Fin.mk_lt_mk, Nat.add_lt_add_iff_left]
        exact congrFun₂ hw2 j₁ j₂
    · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
      · have hL : (appendTuple ps₁ ps₂ (Fin.castAdd s₂ i)).val < v.len := by
          simp [appendTuple]
        have hR : (appendTuple ps₁' ps₂' (Fin.castAdd s₂ i)).val < v'.len := by
          simp [appendTuple]
        have hidxL : (⟨(appendTuple ps₁ ps₂ (Fin.castAdd s₂ i)).val, hL⟩ : Fin v.len) = ps₁ i :=
          Fin.ext (by simp [appendTuple])
        have hidxR : (⟨(appendTuple ps₁' ps₂' (Fin.castAdd s₂ i)).val, hR⟩ : Fin v'.len) = ps₁' i :=
          Fin.ext (by simp [appendTuple])
        have hmem : (appendTuple ps₁ ps₂ (Fin.castAdd s₂ i) ∈ appendSetTuple Ps₁ Ps₂ X) ↔
            (appendTuple ps₁' ps₂' (Fin.castAdd s₂ i) ∈ appendSetTuple Ps₁' Ps₂' X) := by
          simp only [appendSetTuple, Set.mem_ofPred_eq, hL, hR, ↓reduceDIte, hidxL, hidxR]
          exact decide_eq_decide.mp (congrFun₂ hv3 X i)
        exact decide_eq_decide.mpr hmem
      · have hL : ¬ (appendTuple ps₁ ps₂ (Fin.natAdd s₁ j)).val < v.len := by
          simp [appendTuple]
        have hR : ¬ (appendTuple ps₁' ps₂' (Fin.natAdd s₁ j)).val < v'.len := by
          simp [appendTuple]
        have hsubL : (⟨(appendTuple ps₁ ps₂ (Fin.natAdd s₁ j)).val - v.len, by
            have hlt : (appendTuple ps₁ ps₂ (Fin.natAdd s₁ j)).val < v.len + w.len :=
              Word.len_append v w ▸ (appendTuple ps₁ ps₂ (Fin.natAdd s₁ j)).isLt
            omega⟩ : Fin w.len) = ps₂ j :=
          Fin.ext (by simp [appendTuple])
        have hsubR : (⟨(appendTuple ps₁' ps₂' (Fin.natAdd s₁ j)).val - v'.len, by
            have hlt : (appendTuple ps₁' ps₂' (Fin.natAdd s₁ j)).val < v'.len + w'.len :=
              Word.len_append v' w' ▸ (appendTuple ps₁' ps₂' (Fin.natAdd s₁ j)).isLt
            omega⟩ : Fin w'.len) = ps₂' j :=
          Fin.ext (by simp [appendTuple])
        have hmem : (appendTuple ps₁ ps₂ (Fin.natAdd s₁ j) ∈ appendSetTuple Ps₁ Ps₂ X) ↔
            (appendTuple ps₁' ps₂' (Fin.natAdd s₁ j) ∈ appendSetTuple Ps₁' Ps₂' X) := by
          simp only [appendSetTuple, Set.mem_ofPred_eq, dite_eq_right (fun h ↦ absurd h hL),
            dite_eq_right (fun h ↦ absurd h hR), hsubL, hsubR]
          exact decide_eq_decide.mp (congrFun₂ hw3 X j)
        exact decide_eq_decide.mpr hmem
  | k + 1, v, v', w, w', r, s₁, s₂, Ps₁, Ps₁', Ps₂, Ps₂', ps₁, ps₁', ps₂, ps₂', hv, hw => by
    have hv_down : msoHintikkaCode k ⟨v, Ps₁, ps₁⟩ = msoHintikkaCode k ⟨v', Ps₁', ps₁'⟩ :=
      (msoHintikkaCode_eq_iff k r s₁ _ _).mpr fun φ hφ ↦
        (msoHintikkaCode_eq_iff (k + 1) r s₁ _ _).mp hv φ (Nat.le_succ_of_le hφ)
    have hw_down : msoHintikkaCode k ⟨w, Ps₂, ps₂⟩ = msoHintikkaCode k ⟨w', Ps₂', ps₂'⟩ :=
      (msoHintikkaCode_eq_iff k r s₂ _ _).mpr fun φ hφ ↦
        (msoHintikkaCode_eq_iff (k + 1) r s₂ _ _).mp hw φ (Nat.le_succ_of_le hφ)
    obtain ⟨hvSO, hvFO⟩ := Prod.mk.inj hv
    obtain ⟨hwSO, hwFO⟩ := Prod.mk.inj hw
    simp only [msoHintikkaCode]
    refine Prod.ext ?_ ?_
    · ext c
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨X, rfl⟩
        let X₁ : Set (Fin v.len) :=
          {i | ⟨i.val, by rw [Word.len_append]; exact Nat.lt_add_right w.len i.isLt⟩ ∈ X}
        let X₂ : Set (Fin w.len) :=
          {j | ⟨v.len + j.val, by rw [Word.len_append]; omega⟩ ∈ X}
        have hX_eq : X = {z : Fin (v.append w).len |
            if hz : z.val < v.len then ⟨z.val, hz⟩ ∈ X₁
            else ⟨z.val - v.len, by
              have hlt : z.val < v.len + w.len := Word.len_append v w ▸ z.isLt
              omega⟩ ∈ X₂} := by
          ext z
          by_cases hz : z.val < v.len
          · simp [X₁, hz]
          · have hsub : v.len + (z.val - v.len) = z.val := by omega
            simp [X₂, hz, hsub]
        have hmem₁ : msoHintikkaCode k ⟨v, Fin.snoc Ps₁ X₁, ps₁⟩ ∈
            Finset.univ.image (fun Y₁ : Set (Fin v'.len) ↦
              msoHintikkaCode k ⟨v', Fin.snoc Ps₁' Y₁, ps₁'⟩) := by
          rw [← hvSO]; exact Finset.mem_image_of_mem _ (Finset.mem_univ X₁)
        have hmem₂ : msoHintikkaCode k ⟨w, Fin.snoc Ps₂ X₂, ps₂⟩ ∈
            Finset.univ.image (fun Y₂ : Set (Fin w'.len) ↦
              msoHintikkaCode k ⟨w', Fin.snoc Ps₂' Y₂, ps₂'⟩) := by
          rw [← hwSO]; exact Finset.mem_image_of_mem _ (Finset.mem_univ X₂)
        obtain ⟨Y₁, _, hY₁⟩ := Finset.mem_image.mp hmem₁
        obtain ⟨Y₂, _, hY₂⟩ := Finset.mem_image.mp hmem₂
        refine ⟨{z : Fin (v'.append w').len |
          if hz : z.val < v'.len then ⟨z.val, hz⟩ ∈ Y₁
          else ⟨z.val - v'.len, by
            have hlt : z.val < v'.len + w'.len := Word.len_append v' w' ▸ z.isLt
            omega⟩ ∈ Y₂}, ?_⟩
        rw [hX_eq, appendSetTuple_snoc, appendSetTuple_snoc,
          msoHintikkaCode_append k hY₁.symm hY₂.symm]
      · rintro ⟨Y, rfl⟩
        let Y₁ : Set (Fin v'.len) :=
          {i | ⟨i.val, by rw [Word.len_append]; exact Nat.lt_add_right w'.len i.isLt⟩ ∈ Y}
        let Y₂ : Set (Fin w'.len) :=
          {j | ⟨v'.len + j.val, by rw [Word.len_append]; omega⟩ ∈ Y}
        have hY_eq : Y = {z : Fin (v'.append w').len |
            if hz : z.val < v'.len then ⟨z.val, hz⟩ ∈ Y₁
            else ⟨z.val - v'.len, by
              have hlt : z.val < v'.len + w'.len := Word.len_append v' w' ▸ z.isLt
              omega⟩ ∈ Y₂} := by
          ext z
          by_cases hz : z.val < v'.len
          · simp [Y₁, hz]
          · have hsub : v'.len + (z.val - v'.len) = z.val := by omega
            simp [Y₂, hz, hsub]
        have hmem₁ : msoHintikkaCode k ⟨v', Fin.snoc Ps₁' Y₁, ps₁'⟩ ∈
            Finset.univ.image (fun X₁ : Set (Fin v.len) ↦
              msoHintikkaCode k ⟨v, Fin.snoc Ps₁ X₁, ps₁⟩) := by
          rw [hvSO]; exact Finset.mem_image_of_mem _ (Finset.mem_univ Y₁)
        have hmem₂ : msoHintikkaCode k ⟨w', Fin.snoc Ps₂' Y₂, ps₂'⟩ ∈
            Finset.univ.image (fun X₂ : Set (Fin w.len) ↦
              msoHintikkaCode k ⟨w, Fin.snoc Ps₂ X₂, ps₂⟩) := by
          rw [hwSO]; exact Finset.mem_image_of_mem _ (Finset.mem_univ Y₂)
        obtain ⟨X₁, _, hX₁⟩ := Finset.mem_image.mp hmem₁
        obtain ⟨X₂, _, hX₂⟩ := Finset.mem_image.mp hmem₂
        refine ⟨{z : Fin (v.append w).len |
          if hz : z.val < v.len then ⟨z.val, hz⟩ ∈ X₁
          else ⟨z.val - v.len, by
            have hlt : z.val < v.len + w.len := Word.len_append v w ▸ z.isLt
            omega⟩ ∈ X₂}, ?_⟩
        rw [hY_eq, appendSetTuple_snoc, appendSetTuple_snoc,
          msoHintikkaCode_append k hX₁ hX₂]
    · ext c
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, rfl⟩
        by_cases hx : x.val < v.len
        · let x₁ : Fin v.len := ⟨x.val, hx⟩
          have hx_eq : x =
              ⟨x₁.val, by rw [Word.len_append]; exact Nat.lt_add_right w.len x₁.isLt⟩ :=
            Fin.ext rfl
          have hmem : msoHintikkaCode k ⟨v, Ps₁, Fin.snoc ps₁ x₁⟩ ∈
              Finset.univ.image (fun y₁ : Fin v'.len ↦
                msoHintikkaCode k ⟨v', Ps₁', Fin.snoc ps₁' y₁⟩) := by
            rw [← hvFO]; exact Finset.mem_image_of_mem _ (Finset.mem_univ x₁)
          obtain ⟨y₁, _, hy₁⟩ := Finset.mem_image.mp hmem
          refine ⟨⟨y₁.val, by rw [Word.len_append]; exact Nat.lt_add_right w'.len y₁.isLt⟩, ?_⟩
          rw [hx_eq, appendTuple_snoc_left, appendTuple_snoc_left,
            msoHintikkaCode_comp k (finInsertMid s₁ s₂)
              ⟨v.append w, appendSetTuple Ps₁ Ps₂, appendTuple (Fin.snoc ps₁ x₁) ps₂⟩,
            msoHintikkaCode_comp k (finInsertMid s₁ s₂)
              ⟨v'.append w', appendSetTuple Ps₁' Ps₂', appendTuple (Fin.snoc ps₁' y₁) ps₂'⟩,
            msoHintikkaCode_append k hy₁.symm hw_down]
        · let x₂ : Fin w.len := ⟨x.val - v.len, by
            have hlt : x.val < v.len + w.len := Word.len_append v w ▸ x.isLt
            omega⟩
          have hx_eq : x = ⟨v.len + x₂.val, by rw [Word.len_append]; omega⟩ :=
            Fin.ext (by simp [x₂]; omega)
          have hmem : msoHintikkaCode k ⟨w, Ps₂, Fin.snoc ps₂ x₂⟩ ∈
              Finset.univ.image (fun y₂ : Fin w'.len ↦
                msoHintikkaCode k ⟨w', Ps₂', Fin.snoc ps₂' y₂⟩) := by
            rw [← hwFO]; exact Finset.mem_image_of_mem _ (Finset.mem_univ x₂)
          obtain ⟨y₂, _, hy₂⟩ := Finset.mem_image.mp hmem
          refine ⟨⟨v'.len + y₂.val, by rw [Word.len_append]; omega⟩, ?_⟩
          have hsnoc : Fin.snoc (appendTuple ps₁ ps₂) x = appendTuple ps₁ (Fin.snoc ps₂ x₂) := by
            rw [hx_eq, appendTuple_snoc_right]
          rw [hsnoc, appendTuple_snoc_right, msoHintikkaCode_append k hv_down hy₂.symm]
      · rintro ⟨y, rfl⟩
        by_cases hy : y.val < v'.len
        · let y₁ : Fin v'.len := ⟨y.val, hy⟩
          have hy_eq : y =
              ⟨y₁.val, by rw [Word.len_append]; exact Nat.lt_add_right w'.len y₁.isLt⟩ :=
            Fin.ext rfl
          have hmem : msoHintikkaCode k ⟨v', Ps₁', Fin.snoc ps₁' y₁⟩ ∈
              Finset.univ.image (fun x₁ : Fin v.len ↦
                msoHintikkaCode k ⟨v, Ps₁, Fin.snoc ps₁ x₁⟩) := by
            rw [hvFO]; exact Finset.mem_image_of_mem _ (Finset.mem_univ y₁)
          obtain ⟨x₁, _, hx₁⟩ := Finset.mem_image.mp hmem
          refine ⟨⟨x₁.val, by rw [Word.len_append]; exact Nat.lt_add_right w.len x₁.isLt⟩, ?_⟩
          rw [hy_eq, appendTuple_snoc_left, appendTuple_snoc_left,
            msoHintikkaCode_comp k (finInsertMid s₁ s₂)
              ⟨v.append w, appendSetTuple Ps₁ Ps₂, appendTuple (Fin.snoc ps₁ x₁) ps₂⟩,
            msoHintikkaCode_comp k (finInsertMid s₁ s₂)
              ⟨v'.append w', appendSetTuple Ps₁' Ps₂', appendTuple (Fin.snoc ps₁' y₁) ps₂'⟩,
            msoHintikkaCode_append k hx₁ hw_down]
        · let y₂ : Fin w'.len := ⟨y.val - v'.len, by
            have hlt : y.val < v'.len + w'.len := Word.len_append v' w' ▸ y.isLt
            omega⟩
          have hy_eq : y = ⟨v'.len + y₂.val, by rw [Word.len_append]; omega⟩ :=
            Fin.ext (by simp [y₂]; omega)
          have hmem : msoHintikkaCode k ⟨w', Ps₂', Fin.snoc ps₂' y₂⟩ ∈
              Finset.univ.image (fun x₂ : Fin w.len ↦
                msoHintikkaCode k ⟨w, Ps₂, Fin.snoc ps₂ x₂⟩) := by
            rw [hwFO]; exact Finset.mem_image_of_mem _ (Finset.mem_univ y₂)
          obtain ⟨x₂, _, hx₂⟩ := Finset.mem_image.mp hmem
          refine ⟨⟨v.len + x₂.val, by rw [Word.len_append]; omega⟩, ?_⟩
          have hsnoc : Fin.snoc (appendTuple ps₁' ps₂') y =
              appendTuple ps₁' (Fin.snoc ps₂' y₂) := by
            rw [hy_eq, appendTuple_snoc_right]
          rw [hsnoc, appendTuple_snoc_right, msoHintikkaCode_append k hv_down hx₂]

/-- **Theorem 1 (`preservation`, MSO part)**: $\equiv_{\MSO_k}$ is a congruence with respect to
word concatenation for every $k \in \mathbb{N}$. -/
theorem wordEquivMSO_append (k : ℕ) {v v' w w' : Word}
    (hv : WordEquivMSO (MSORankFragment k) v v')
    (hw : WordEquivMSO (MSORankFragment k) w w') :
    WordEquivMSO (MSORankFragment k) (v.append w) (v'.append w') := by
  have hv_code : msoHintikkaCode k ⟨v, Fin.elim0, Fin.elim0⟩ =
      msoHintikkaCode k ⟨v', Fin.elim0, Fin.elim0⟩ :=
    (msoHintikkaCode_eq_iff k 0 0 _ _).mpr fun φ hφ ↦ hv φ hφ
  have hw_code : msoHintikkaCode k ⟨w, Fin.elim0, Fin.elim0⟩ =
      msoHintikkaCode k ⟨w', Fin.elim0, Fin.elim0⟩ :=
    (msoHintikkaCode_eq_iff k 0 0 _ _).mpr fun φ hφ ↦ hw φ hφ
  have hvw_code := msoHintikkaCode_append k hv_code hw_code
  have hs_elim : appendSetTuple (v := v) (w := w) Fin.elim0 Fin.elim0 = Fin.elim0 :=
    funext fun i ↦ i.elim0
  have hs_elim' : appendSetTuple (v := v') (w := w') Fin.elim0 Fin.elim0 = Fin.elim0 :=
    funext fun i ↦ i.elim0
  have he_elim : appendTuple (v := v) (w := w) Fin.elim0 Fin.elim0 = Fin.elim0 :=
    funext fun i ↦ i.elim0
  have he_elim' : appendTuple (v := v') (w := w') Fin.elim0 Fin.elim0 = Fin.elim0 :=
    funext fun i ↦ i.elim0
  rw [hs_elim, hs_elim', he_elim, he_elim'] at hvw_code
  intro φ hφ
  exact (msoHintikkaCode_eq_iff k 0 0 _ _).mp hvw_code φ hφ

end Papers.arxiv_2202_10180
