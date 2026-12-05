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

public import «Papers».arxiv_2202_10180.CumulativeHierarchy

/-!
# MSO Formulas for the Cumulative Hierarchy and Quadratic Size Bounds

This module defines the monadic second-order formulas from Section 5 (`\label{mso}`) of
Lauri Hella and Miikka Vilander, *Defining long words succinctly in FO and MSO*
(`arXiv:2202.10180v1`), together with their semantic unfolding lemmas and quadratic syntactic
size upper bounds:

- `msoSet`, `msoLevels`, `msoIn`, `msoSim`, `msoAdd`, `msoUniv`, `msoPhi`, `msoPhiPrime`, and
  `msoPsi`.
- Syntactic size bounds showing $\mathrm{sz}(\psi_{i+1}) \le c_{\mathrm{mso}} \cdot i^2$ for all
  $i \ge 1$.

## Main declarations

- `Papers.«arxiv-2202.10180».msoSet`, `Papers.«arxiv-2202.10180».msoLevels`,
  `Papers.«arxiv-2202.10180».msoIn`, `Papers.«arxiv-2202.10180».msoSim`,
  `Papers.«arxiv-2202.10180».msoAdd`, `Papers.«arxiv-2202.10180».msoUniv`,
  `Papers.«arxiv-2202.10180».msoPhi`, `Papers.«arxiv-2202.10180».msoPhiPrime`,
  `Papers.«arxiv-2202.10180».msoPsi`
- `Papers.«arxiv-2202.10180».size_msoSet_le`, `Papers.«arxiv-2202.10180».size_msoLevels_le`,
  `Papers.«arxiv-2202.10180».size_msoSim_le`, `Papers.«arxiv-2202.10180».size_msoAdd_le`,
  `Papers.«arxiv-2202.10180».size_msoUniv_le`, `Papers.«arxiv-2202.10180».size_msoPhi_le`,
  `Papers.«arxiv-2202.10180».size_msoPsi_le`

## Source correspondence

- `singlewords.tex` (`arXiv:2202.10180v1`):
  - Section 5 (`\label{mso}`), lines 446–497: MSO subformulas $\set_i$, $\lev_i$,
    $\overline{x} \in \overline{y}$, $\overline{x} \sim_i \overline{y}$, $\add_i$, $V_i$,
    $\phi_i$, $\phi'_i$, and $\psi_i$, and their $\mathcal{O}(i^2)$ size bounds.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2202_10180

/-! ### Auxiliary MSO Connectives and Variable Shifting -/

/-- Immediate successor relation $S(x, y) := x < y \land \neg \exists z (x < z \land z < y)$ in MSO.
-/
@[expose] def msoSucc {r s : ℕ} (x y : Fin s) : MSOFormula r s :=
  .and (.lt x y)
    (.not (.exFO (.and (.lt x.castSucc (Fin.last s)) (.lt (Fin.last s) y.castSucc))))

/-- Non-strict order $x \le y := x < y \lor x = y$ in MSO. -/
@[expose] def msoLe {r s : ℕ} (x y : Fin s) : MSOFormula r s :=
  .or (.lt x y) (.eq x y)

/-- Logical biconditional $\varphi \leftrightarrow \psi$ in MSO. -/
@[expose] def msoIff {r s : ℕ} (φ ψ : MSOFormula r s) : MSOFormula r s :=
  .and (.imp φ ψ) (.imp ψ φ)

/-- Finite disjunction of a list of MSO formulas (defaulting to $\bot$ on `[]`). -/
@[expose] def msoBigOr {r s : ℕ} : List (MSOFormula r s) → MSOFormula r s
  | [] => .bot
  | [φ] => φ
  | φ :: ψ :: rest => .or φ (msoBigOr (ψ :: rest))

/-- Finite conjunction of a list of MSO formulas (defaulting to $\top$ on `[]`). -/
@[expose] def msoBigAnd {r s : ℕ} : List (MSOFormula r s) → MSOFormula r s
  | [] => .top
  | [φ] => φ
  | φ :: ψ :: rest => .and φ (msoBigAnd (ψ :: rest))

/-- Existential quantification over a pair of first-order variables $\exists \overline{a}\,\varphi$.
-/
@[expose] def msoExFO₂ {r s : ℕ} (φ : MSOFormula r (s + 2)) : MSOFormula r s :=
  .exFO (.exFO φ)

/-- Universal quantification over a pair of first-order variables $\forall \overline{a}\,\varphi$.
-/
@[expose] def msoAllFO₂ {r s : ℕ} (φ : MSOFormula r (s + 2)) : MSOFormula r s :=
  .allFO (.allFO φ)

/-- Shift a first-order variable index past `2` newly bound variables. -/
@[expose] def liftFO2 {s : ℕ} (x : Fin s) : Fin (s + 2) := x.castSucc.castSucc

/-- First variable of a newly bound pair (`s + 2`). -/
@[expose] def var2_1 (s : ℕ) : Fin (s + 2) := (Fin.last s).castSucc

/-- Second variable of a newly bound pair (`s + 2`). -/
@[expose] def var2_2 (s : ℕ) : Fin (s + 2) := Fin.last (s + 1)

@[simp] theorem msoSucc_size {r s : ℕ} (x y : Fin s) :
    (msoSucc (r := r) x y).size = 7 := rfl

@[simp] theorem msoLe_size {r s : ℕ} (x y : Fin s) :
    (msoLe (r := r) x y).size = 3 := rfl

@[simp] theorem msoIff_size {r s : ℕ} (φ ψ : MSOFormula r s) :
    (msoIff φ ψ).size = 2 * φ.size + 2 * ψ.size + 3 := by
  simp [msoIff, MSOFormula.size]
  omega

theorem msoBigOr_size_le {r s : ℕ} :
    ∀ (fs : List (MSOFormula r s)) (M : ℕ),
      (∀ φ ∈ fs, φ.size ≤ M) → (msoBigOr fs).size ≤ fs.length * (M + 1) + 1
  | [], _, _ => by simp [msoBigOr, MSOFormula.size]
  | [φ], M, hM => by
    have hφ := hM φ List.mem_cons_self
    simp only [msoBigOr, List.length_singleton, Nat.one_mul]
    omega
  | φ :: ψ :: rest, M, hM => by
    have hφ := hM φ List.mem_cons_self
    have ih := msoBigOr_size_le (ψ :: rest) M fun θ hθ ↦ hM θ (List.mem_cons_of_mem φ hθ)
    simp only [msoBigOr, MSOFormula.size, List.length_cons] at ih ⊢
    have hmul : (rest.length + 1 + 1) * (M + 1) = (rest.length + 1) * (M + 1) + (M + 1) := by
      ring
    omega

theorem msoBigAnd_size_le {r s : ℕ} :
    ∀ (fs : List (MSOFormula r s)) (M : ℕ),
      (∀ φ ∈ fs, φ.size ≤ M) → (msoBigAnd fs).size ≤ fs.length * (M + 1) + 1
  | [], _, _ => by simp [msoBigAnd, MSOFormula.size]
  | [φ], M, hM => by
    have hφ := hM φ List.mem_cons_self
    simp only [msoBigAnd, List.length_singleton, Nat.one_mul]
    omega
  | φ :: ψ :: rest, M, hM => by
    have hφ := hM φ List.mem_cons_self
    have ih := msoBigAnd_size_le (ψ :: rest) M fun θ hθ ↦ hM θ (List.mem_cons_of_mem φ hθ)
    simp only [msoBigAnd, MSOFormula.size, List.length_cons] at ih ⊢
    have hmul : (rest.length + 1 + 1) * (M + 1) = (rest.length + 1) * (M + 1) + (M + 1) := by
      ring
    omega

@[simp] theorem msoSucc_eval (w : Word) {r s : ℕ} (Xs : Fin r → Set (Fin w.len))
    (xs : Fin s → Fin w.len) (x y : Fin s) :
    (msoSucc x y).Eval w Xs xs ↔ xs x < xs y ∧ ¬ ∃ z : Fin w.len, xs x < z ∧ z < xs y := by
  simp [msoSucc, MSOFormula.Eval]

@[simp] theorem msoLe_eval (w : Word) {r s : ℕ} (Xs : Fin r → Set (Fin w.len))
    (xs : Fin s → Fin w.len) (x y : Fin s) :
    (msoLe x y).Eval w Xs xs ↔ xs x ≤ xs y := by
  simp [msoLe, MSOFormula.Eval, le_iff_lt_or_eq]

@[simp] theorem msoIff_eval (w : Word) {r s : ℕ} (Xs : Fin r → Set (Fin w.len))
    (xs : Fin s → Fin w.len) (φ ψ : MSOFormula r s) :
    (msoIff φ ψ).Eval w Xs xs ↔ (φ.Eval w Xs xs ↔ ψ.Eval w Xs xs) := by
  simp only [msoIff, MSOFormula.Eval]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun h ↦ ⟨h.mp, h.mpr⟩⟩

@[simp] theorem msoBigOr_eval (w : Word) {r s : ℕ} (Xs : Fin r → Set (Fin w.len))
    (xs : Fin s → Fin w.len) :
    ∀ fs : List (MSOFormula r s), (msoBigOr fs).Eval w Xs xs ↔ ∃ φ ∈ fs, φ.Eval w Xs xs
  | [] => by simp [msoBigOr, MSOFormula.Eval]
  | [φ] => by simp [msoBigOr]
  | φ :: ψ :: rest => by
    simp only [msoBigOr, MSOFormula.Eval, msoBigOr_eval w Xs xs (ψ :: rest), List.mem_cons,
      exists_eq_or_imp]

@[simp] theorem msoBigAnd_eval (w : Word) {r s : ℕ} (Xs : Fin r → Set (Fin w.len))
    (xs : Fin s → Fin w.len) :
    ∀ fs : List (MSOFormula r s), (msoBigAnd fs).Eval w Xs xs ↔ ∀ φ ∈ fs, φ.Eval w Xs xs
  | [] => by simp [msoBigAnd, MSOFormula.Eval]
  | [φ] => by simp [msoBigAnd]
  | φ :: ψ :: rest => by
    simp only [msoBigAnd, MSOFormula.Eval, msoBigAnd_eval w Xs xs (ψ :: rest), List.mem_cons,
      forall_eq_or_imp]

@[simp] theorem msoExFO₂_eval (w : Word) {r s : ℕ} (Xs : Fin r → Set (Fin w.len))
    (xs : Fin s → Fin w.len) (φ : MSOFormula r (s + 2)) :
    (msoExFO₂ φ).Eval w Xs xs ↔
      ∃ a₁ a₂ : Fin w.len, φ.Eval w Xs (Fin.snoc (Fin.snoc xs a₁) a₂) := by
  simp [msoExFO₂, MSOFormula.Eval]

@[simp] theorem msoAllFO₂_eval (w : Word) {r s : ℕ} (Xs : Fin r → Set (Fin w.len))
    (xs : Fin s → Fin w.len) (φ : MSOFormula r (s + 2)) :
    (msoAllFO₂ φ).Eval w Xs xs ↔
      ∀ a₁ a₂ : Fin w.len, φ.Eval w Xs (Fin.snoc (Fin.snoc xs a₁) a₂) := by
  simp [msoAllFO₂, MSOFormula.Eval]

@[simp] theorem eval_liftFO2 (w : Word) {s : ℕ} (xs : Fin s → Fin w.len)
    (a₁ a₂ : Fin w.len) (x : Fin s) :
    (Fin.snoc (Fin.snoc xs a₁) a₂ : Fin (s + 2) → Fin w.len) (liftFO2 x) = xs x := by
  simp [liftFO2]

@[simp] theorem eval_var2_1 (w : Word) {s : ℕ} (xs : Fin s → Fin w.len)
    (a₁ a₂ : Fin w.len) :
    (Fin.snoc (Fin.snoc xs a₁) a₂ : Fin (s + 2) → Fin w.len) (var2_1 s) = a₁ := by
  simp [var2_1]

@[simp] theorem eval_var2_2 (w : Word) {s : ℕ} (xs : Fin s → Fin w.len)
    (a₁ a₂ : Fin w.len) :
    (Fin.snoc (Fin.snoc xs a₁) a₂ : Fin (s + 2) → Fin w.len) (var2_2 s) = a₂ := by
  simp [var2_2]

/-! ### MSO Formulas for the Cumulative Hierarchy (Section 5) -/

/-- $\set_j(\overline{x})$: pair $\overline{x} = (x_1, x_2)$ encodes a set at level $j$ using the
level predicates $D_0, \dots, D_j$ (Section 5). -/
def msoSet : ∀ (j : ℕ) {r s : ℕ}, (Fin (j + 1) → Fin r) → Fin s → Fin s → MSOFormula r s
  | 0, _, _, D, x₁, x₂ =>
    .and (msoSucc x₁ x₂)
      (.and (.predL x₁) (.and (.predR x₂) (.and (.mem (D 0) x₁) (.mem (D 0) x₂))))
  | k + 1, _, s, D, x₁, x₂ =>
    let dj := D (Fin.last (k + 1))
    .and (.lt x₁ x₂)
      (.and (.predL x₁)
        (.and (.predR x₂)
          (.and (.mem dj x₁)
            (.and (.mem dj x₂)
              (.allFO (.imp (.and (.lt x₁.castSucc (Fin.last s)) (.lt (Fin.last s) x₂.castSucc))
                (.not (.mem dj (Fin.last s)))))))))

/-- $\lev_i$: the predicates $D_0, \dots, D_i$ partition the word positions into valid brace
levels with matched pairs at each level (Section 5). -/
def msoLevels (i : ℕ) {r s : ℕ} (D : Fin (i + 1) → Fin r) : MSOFormula r s :=
  let allIdx := List.finRange (i + 1)
  let restrictD (j : Fin (i + 1)) : Fin (j.val + 1) → Fin r :=
    fun m ↦ D ⟨m.val, Nat.lt_of_lt_of_le m.isLt (Nat.succ_le_of_lt j.isLt)⟩
  let part1 :=
    .allFO (.and
      (msoBigOr (allIdx.map fun j ↦ .mem (D j) (Fin.last s)))
      (msoBigAnd ((allIdx.product allIdx).filterMap fun p ↦
        if p.1 ≠ p.2 then
          some (.not (.and (.mem (D p.1) (Fin.last s)) (.mem (D p.2) (Fin.last s))))
        else none)))
  let part2 :=
    msoAllFO₂ (msoBigAnd (allIdx.map fun j ↦
      .imp (msoSet j.val (restrictD j) (var2_1 s) (var2_2 s))
        (.allFO (.imp
          (.and (.lt (var2_1 s).castSucc (Fin.last (s + 2)))
                (.lt (Fin.last (s + 2)) (var2_2 s).castSucc))
          (msoBigOr ((List.finRange j.val).map fun k ↦
            .mem (D ⟨k.val, Nat.lt_trans k.isLt j.isLt⟩) (Fin.last (s + 2))))))))
  let part3 :=
    .allFO (.and
      (msoBigAnd (allIdx.map fun j ↦
        .imp (.and (.predL (Fin.last s)) (.mem (D j) (Fin.last s)))
          (.exFO (msoSet j.val (restrictD j) (Fin.last s).castSucc (Fin.last (s + 1))))))
      (msoBigAnd (allIdx.map fun j ↦
        .imp (.and (.predR (Fin.last s)) (.mem (D j) (Fin.last s)))
          (.exFO (msoSet j.val (restrictD j) (Fin.last (s + 1)) (Fin.last s).castSucc)))))
  .and part1 (.and part2 part3)

/-- $\overline{x} \in \overline{y} := y_1 < x_1 \land x_2 < y_2$ (Section 5). -/
def msoIn {r s : ℕ} (x₁ x₂ y₁ y₂ : Fin s) : MSOFormula r s :=
  .and (.lt y₁ x₁) (.lt x₂ y₂)

/-- $\overline{x} \sim_j \overline{y}$: pairs $\overline{x}$ and $\overline{y}$ encode the same
set at level $j$ (Section 5). -/
def msoSim :
    ∀ (j : ℕ) {r s : ℕ}, (Fin (j + 1) → Fin r) → Fin s → Fin s → Fin s → Fin s → MSOFormula r s
  | 0, _, _, _, _, _, _, _ => .top
  | k + 1, _, s, D, x₁, x₂, y₁, y₂ =>
    let Dk : Fin (k + 1) → Fin _ := fun m ↦ D m.castSucc
    let a₁ : Fin (s + 2) := var2_1 s
    let a₂ : Fin (s + 2) := var2_2 s
    let a₁' : Fin (s + 2 + 2) := liftFO2 a₁
    let a₂' : Fin (s + 2 + 2) := liftFO2 a₂
    let b₁ : Fin (s + 2 + 2) := var2_1 (s + 2)
    let b₂ : Fin (s + 2 + 2) := var2_2 (s + 2)
    msoAllFO₂ (.imp (msoSet k Dk a₁ a₂)
      (msoExFO₂ (msoBigAnd
        [ msoSet k Dk b₁ b₂,
          .imp (msoIn a₁' a₂' (liftFO2 (liftFO2 x₁)) (liftFO2 (liftFO2 x₂)))
            (msoIn b₁ b₂ (liftFO2 (liftFO2 y₁)) (liftFO2 (liftFO2 y₂))),
          .imp (msoIn a₁' a₂' (liftFO2 (liftFO2 y₁)) (liftFO2 (liftFO2 y₂)))
            (msoIn b₁ b₂ (liftFO2 (liftFO2 x₁)) (liftFO2 (liftFO2 x₂))),
          msoSim k Dk a₁' a₂' b₁ b₂ ])))

/-- $\add_j(\overline{x}, \overline{y}, \overline{z})$: level-$j$ set $\overline{x}$ equals
$\overline{y} \cup \{\overline{z}\}$ where $\overline{z}$ has level $j - 1$ (Section 5). -/
def msoAdd :
    ∀ (j : ℕ) {r s : ℕ},
      (Fin (j + 1) → Fin r) → Fin s → Fin s → Fin s → Fin s → Fin s → Fin s → MSOFormula r s
  | 0, _, _, _, _, _, _, _, _, _ => .bot
  | k + 1, _, s, D, x₁, x₂, y₁, y₂, z₁, z₂ =>
    let Dk : Fin (k + 1) → Fin _ := fun m ↦ D m.castSucc
    let partSub :=
      let a₁ : Fin (s + 2) := var2_1 s
      let a₂ : Fin (s + 2) := var2_2 s
      let b₁ : Fin (s + 2 + 2) := var2_1 (s + 2)
      let b₂ : Fin (s + 2 + 2) := var2_2 (s + 2)
      msoAllFO₂ (.imp (.and (msoSet k Dk a₁ a₂)
          (msoIn a₁ a₂ (liftFO2 y₁) (liftFO2 y₂)))
        (msoExFO₂ (msoBigAnd
          [ msoSet k Dk b₁ b₂,
            msoIn b₁ b₂ (liftFO2 (liftFO2 x₁)) (liftFO2 (liftFO2 x₂)),
            msoSim k Dk (liftFO2 a₁) (liftFO2 a₂) b₁ b₂ ])))
    let partWit :=
      let c₁ : Fin (s + 2) := var2_1 s
      let c₂ : Fin (s + 2) := var2_2 s
      let d₁ : Fin (s + 2 + 2) := var2_1 (s + 2)
      let d₂ : Fin (s + 2 + 2) := var2_2 (s + 2)
      let e₁ : Fin (s + 2 + 2 + 2) := var2_1 (s + 2 + 2)
      let e₂ : Fin (s + 2 + 2 + 2) := var2_2 (s + 2 + 2)
      msoExFO₂ (msoBigAnd
        [ msoSet k Dk c₁ c₂,
          msoIn c₁ c₂ (liftFO2 x₁) (liftFO2 x₂),
          msoSim k Dk c₁ c₂ (liftFO2 z₁) (liftFO2 z₂),
          msoAllFO₂ (.imp (msoBigAnd
              [ msoSet k Dk d₁ d₂,
                msoIn d₁ d₂ (liftFO2 (liftFO2 x₁)) (liftFO2 (liftFO2 x₂)),
                .not (.eq d₁ (liftFO2 c₁)) ])
            (msoExFO₂ (msoBigAnd
              [ msoSet k Dk e₁ e₂,
                msoIn e₁ e₂ (liftFO2 (liftFO2 (liftFO2 y₁))) (liftFO2 (liftFO2 (liftFO2 y₂))),
                msoSim k Dk e₁ e₂ (liftFO2 d₁) (liftFO2 d₂) ]))) ])
    .and partSub partWit

/-- $V_j(\overline{x})$: pair $\overline{x}$ encodes the universe $V_j$ assuming the level
partition $D_0, \dots, D_j$ (Section 5). -/
def msoUniv :
    ∀ (j : ℕ) {r s : ℕ}, (Fin (j + 1) → Fin r) → Fin s → Fin s → MSOFormula r s
  | 0, _, _, D, x₁, x₂ => msoSet 0 D x₁ x₂
  | k + 1, _, s, D, x₁, x₂ =>
    let Dk : Fin (k + 1) → Fin _ := fun m ↦ D m.castSucc
    let Dkm1 : Fin ((k - 1) + 1) → Fin _ :=
      fun m ↦ Dk ⟨m.val, Nat.lt_of_lt_of_le m.isLt (Nat.succ_le_succ (Nat.sub_le k 1))⟩
    let hasEmpty :=
      let a₁ : Fin (s + 2) := var2_1 s
      let a₂ : Fin (s + 2) := var2_2 s
      msoExFO₂ (msoBigAnd
        [ msoSet k Dk a₁ a₂,
          msoIn a₁ a₂ (liftFO2 x₁) (liftFO2 x₂),
          msoSucc a₁ a₂ ])
    let hasPrevAndClosed :=
      let b₁ : Fin (s + 2) := var2_1 s
      let b₂ : Fin (s + 2) := var2_2 s
      let c₁ : Fin (s + 2 + 2) := var2_1 (s + 2)
      let c₂ : Fin (s + 2 + 2) := var2_2 (s + 2)
      let d₁ : Fin (s + 2 + 2 + 2) := var2_1 (s + 2 + 2)
      let d₂ : Fin (s + 2 + 2 + 2) := var2_2 (s + 2 + 2)
      let e₁ : Fin (s + 2 + 2 + 2 + 2) := var2_1 (s + 2 + 2 + 2)
      let e₂ : Fin (s + 2 + 2 + 2 + 2) := var2_2 (s + 2 + 2 + 2)
      msoExFO₂ (msoBigAnd
        [ msoUniv k Dk b₁ b₂,
          msoIn b₁ b₂ (liftFO2 x₁) (liftFO2 x₂),
          msoAllFO₂ (msoAllFO₂ (.imp (msoBigAnd
              [ msoSet k Dk (liftFO2 c₁) (liftFO2 c₂),
                msoIn (liftFO2 c₁) (liftFO2 c₂)
                  (liftFO2 (liftFO2 (liftFO2 x₁))) (liftFO2 (liftFO2 (liftFO2 x₂))),
                msoSet (k - 1) Dkm1 d₁ d₂,
                msoIn d₁ d₂ (liftFO2 (liftFO2 b₁)) (liftFO2 (liftFO2 b₂)) ])
            (msoExFO₂ (msoBigAnd
              [ msoSet k Dk e₁ e₂,
                msoIn e₁ e₂
                  (liftFO2 (liftFO2 (liftFO2 (liftFO2 x₁))))
                  (liftFO2 (liftFO2 (liftFO2 (liftFO2 x₂)))),
                msoAdd k Dk e₁ e₂
                  (liftFO2 (liftFO2 c₁)) (liftFO2 (liftFO2 c₂))
                  (liftFO2 d₁) (liftFO2 d₂) ])))) ])
    .and (msoSet (k + 1) D x₁ x₂) (.and hasEmpty hasPrevAndClosed)

/-- Prepend `m` existential second-order quantifiers $\exists D_0 \dots \exists D_{m-1}$. -/
def prependSets : ∀ (m : ℕ) {r s : ℕ}, MSOFormula (r + m) s → MSOFormula r s
  | 0, _, _, φ => φ
  | m + 1, _, _, φ => prependSets m (.exSO φ)

/-- $\phi_i(x, y) := \exists D_0 \dots \exists D_i (\lev_i \land V_i(x, y))$ (Section 5). -/
def msoPhi (i : ℕ) {r s : ℕ} (x y : Fin s) : MSOFormula r s :=
  let D : Fin (i + 1) → Fin (r + (i + 1)) := fun j ↦ Fin.natAdd r j
  prependSets (i + 1) (.and (msoLevels i D) (msoUniv i D x y))

/-- Substitute unary set predicates $P_1, P_2$ for $P_l, P_r$ throughout an MSO formula. -/
def substLR {r s : ℕ} (P₁ P₂ : Fin r) : MSOFormula r s → MSOFormula r s
  | .eq i j => .eq i j
  | .lt i j => .lt i j
  | .predL i => .mem P₁ i
  | .predR i => .mem P₂ i
  | .mem X i => .mem X i
  | .top => .top
  | .bot => .bot
  | .not φ => .not (substLR P₁ P₂ φ)
  | .and φ ψ => .and (substLR P₁ P₂ φ) (substLR P₁ P₂ ψ)
  | .or φ ψ => .or (substLR P₁ P₂ φ) (substLR P₁ P₂ ψ)
  | .imp φ ψ => .imp (substLR P₁ P₂ φ) (substLR P₁ P₂ ψ)
  | .exFO φ => .exFO (substLR P₁ P₂ φ)
  | .allFO φ => .allFO (substLR P₁ P₂ φ)
  | .exSO φ => .exSO (substLR P₁.castSucc P₂.castSucc φ)
  | .allSO φ => .allSO (substLR P₁.castSucc P₂.castSucc φ)

/-- $\phi'_i(x, y)$ obtained from $\phi_i(x, y)$ by replacing $L(z)$ with $P_1(z)$ and $R(z)$
with $P_2(z)$ (Section 5). -/
@[expose] def msoPhiPrime (i : ℕ) {r s : ℕ} (P₁ P₂ : Fin r) (x y : Fin s) : MSOFormula r s :=
  substLR P₁ P₂ (msoPhi i x y)

/-- $\psi_i$: MSO sentence selecting the shortlex-least word whose full span $[0, |w|-1]$
satisfies $\phi_i$ (Section 5, lines 493–496). -/
def msoPsi (i : ℕ) : MSOFormula 0 0 :=
  let P₁ : Fin 2 := 0
  let P₂ : Fin 2 := 1
  let x₂ : Fin 2 := var2_1 0
  let y₂ : Fin 2 := var2_2 0
  let allBounds : MSOFormula 0 2 :=
    .allFO (.and (msoLe x₂.castSucc (Fin.last 2)) (msoLe (Fin.last 2) y₂.castSucc))
  let partP1P2 : MSOFormula 2 2 :=
    .allFO (.and
      (.or (.mem P₁ (Fin.last 2)) (.mem P₂ (Fin.last 2)))
      (.not (.and (.mem P₁ (Fin.last 2)) (.mem P₂ (Fin.last 2)))))
  let a5 : Fin 5 := Fin.last 4
  let z5 : Fin 5 := (Fin.last 3).castSucc
  let agreeBefore : MSOFormula 2 4 :=
    .allFO (.imp (.lt a5 z5)
      (.and
        (msoIff (.predL a5) (.mem P₁ a5))
        (msoIff (.predR a5) (.mem P₂ a5))))
  let z4 : Fin 4 := Fin.last 3
  let lexCond : MSOFormula 2 3 :=
    .exFO (.and agreeBefore (.and (.mem P₁ z4) (.predR z4)))
  let allYPrime : MSOFormula 2 2 :=
    .allFO (.imp (.or (.lt (Fin.last 2) y₂.castSucc) lexCond)
      (.not (msoPhiPrime i P₁ P₂ x₂.castSucc (Fin.last 2))))
  msoExFO₂ (.and allBounds (.and (msoPhi i x₂ y₂)
    (.allSO (.allSO (.imp partP1P2 allYPrime)))))

/-! ### Quadratic Syntactic Size Bounds (Section 5) -/

/-- $\set_j(\overline{x})$ has syntactic size at most `17`. -/
theorem msoSet_size_le_17 (j r s : ℕ) (D : Fin (j + 1) → Fin r) (x₁ x₂ : Fin s) :
    (msoSet j D x₁ x₂).size ≤ 17 := by
  cases j <;> simp [msoSet, MSOFormula.size]

/-- $\set_j(\overline{x})$ has constant size at most `17`. -/
theorem size_msoSet_le :
    ∃ C₁ : ℕ, ∀ (j r s : ℕ) (D : Fin (j + 1) → Fin r) (x₁ x₂ : Fin s),
      (msoSet j D x₁ x₂).size ≤ C₁ :=
  ⟨17, msoSet_size_le_17⟩

/-- $\lev_i$ has syntactic size $\mathcal{O}((i+1)^2)$. -/
theorem size_msoLevels_le :
    ∃ C₂ : ℕ, ∀ (i r s : ℕ) (D : Fin (i + 1) → Fin r),
      (msoLevels (s := s) i D).size ≤ C₂ * (i + 1) ^ 2 := by
  refine ⟨100, fun i r s D ↦ ?_⟩
  let allIdx := List.finRange (i + 1)
  let restrictD (j : Fin (i + 1)) : Fin (j.val + 1) → Fin r :=
    fun m ↦ D ⟨m.val, Nat.lt_of_lt_of_le m.isLt (Nat.succ_le_of_lt j.isLt)⟩
  have h1 : (msoBigOr (allIdx.map fun j ↦ .mem (D j) (Fin.last s))).size ≤
      (i + 1) * 2 + 1 := by
    have := msoBigOr_size_le (allIdx.map fun j ↦ .mem (D j) (Fin.last s)) 1
      (by simp [MSOFormula.size])
    simpa [allIdx] using this
  let exclList : List (MSOFormula r (s + 1)) :=
    (allIdx.product allIdx).filterMap fun p ↦
      if p.1 ≠ p.2 then
        some (.not (.and (.mem (D p.1) (Fin.last s)) (.mem (D p.2) (Fin.last s))))
      else none
  have hexcl_len : exclList.length ≤ (i + 1) * (i + 1) := by
    calc exclList.length ≤ (allIdx.product allIdx).length := List.length_filterMap_le _ _
      _ = (i + 1) * (i + 1) := by
        simp [allIdx, List.product, List.length_flatMap, List.length_map]
  have h2 : (msoBigAnd exclList).size ≤ (i + 1) * (i + 1) * 5 + 1 := by
    have hmem : ∀ φ ∈ exclList, φ.size ≤ 4 := by
      intro φ hφ
      rw [List.mem_filterMap] at hφ
      rcases hφ with ⟨p, _, hp⟩
      split_ifs at hp with hne
      cases hp
      simp [MSOFormula.size]
    have := msoBigAnd_size_le exclList 4 hmem
    exact this.trans (by nlinarith)
  let part2List : List (MSOFormula r (s + 2)) :=
    allIdx.map fun j ↦
      .imp (msoSet j.val (restrictD j) (var2_1 s) (var2_2 s))
        (.allFO (.imp
          (.and (.lt (var2_1 s).castSucc (Fin.last (s + 2)))
                (.lt (Fin.last (s + 2)) (var2_2 s).castSucc))
          (msoBigOr ((List.finRange j.val).map fun k ↦
            .mem (D ⟨k.val, Nat.lt_trans k.isLt j.isLt⟩) (Fin.last (s + 2))))))
  have h3 : (msoBigAnd part2List).size ≤ (i + 1) * ((i + 1) * 2 + 25) + 1 := by
    have hmem : ∀ φ ∈ part2List, φ.size ≤ (i + 1) * 2 + 24 := by
      intro φ hφ
      rw [List.mem_map] at hφ
      rcases hφ with ⟨j, _, rfl⟩
      have hinner := msoBigOr_size_le ((List.finRange j.val).map fun k ↦
        .mem (D ⟨k.val, Nat.lt_trans k.isLt j.isLt⟩) (Fin.last (s + 2))) 1
        (by simp [MSOFormula.size])
      simp only [List.length_map, List.length_finRange] at hinner
      have hj_le : j.val ≤ i + 1 := j.isLt.le
      have hsj := msoSet_size_le_17 j.val r (s + 2) (restrictD j) (var2_1 s) (var2_2 s)
      simp only [MSOFormula.size]
      nlinarith
    have := msoBigAnd_size_le part2List ((i + 1) * 2 + 24) hmem
    simpa [part2List, allIdx] using this
  let part3L : List (MSOFormula r (s + 1)) :=
    allIdx.map fun j ↦
      .imp (.and (.predL (Fin.last s)) (.mem (D j) (Fin.last s)))
        (.exFO (msoSet j.val (restrictD j) (Fin.last s).castSucc (Fin.last (s + 1))))
  let part3R : List (MSOFormula r (s + 1)) :=
    allIdx.map fun j ↦
      .imp (.and (.predR (Fin.last s)) (.mem (D j) (Fin.last s)))
        (.exFO (msoSet j.val (restrictD j) (Fin.last (s + 1)) (Fin.last s).castSucc))
  have h4L : (msoBigAnd part3L).size ≤ (i + 1) * 23 + 1 := by
    have hmem : ∀ φ ∈ part3L, φ.size ≤ 22 := by
      intro φ hφ; rw [List.mem_map] at hφ; rcases hφ with ⟨j, _, rfl⟩
      have hsj := msoSet_size_le_17 j.val r (s + 2) (restrictD j)
        (Fin.last s).castSucc (Fin.last (s + 1))
      simp only [MSOFormula.size]; omega
    have := msoBigAnd_size_le part3L 22 hmem
    simpa [part3L, allIdx] using this
  have h4R : (msoBigAnd part3R).size ≤ (i + 1) * 23 + 1 := by
    have hmem : ∀ φ ∈ part3R, φ.size ≤ 22 := by
      intro φ hφ; rw [List.mem_map] at hφ; rcases hφ with ⟨j, _, rfl⟩
      have hsj := msoSet_size_le_17 j.val r (s + 2) (restrictD j)
        (Fin.last (s + 1)) (Fin.last s).castSucc
      simp only [MSOFormula.size]; omega
    have := msoBigAnd_size_le part3R 22 hmem
    simpa [part3R, allIdx] using this
  have hsq : i + 1 ≤ (i + 1) ^ 2 := by nlinarith
  have hsq2 : (i + 1) * (i + 1) = (i + 1) ^ 2 := (sq (i + 1)).symm
  simp only [msoLevels, msoAllFO₂, MSOFormula.size] at h1 h2 h3 h4L h4R ⊢
  nlinarith

/-- $\overline{x} \sim_j \overline{y}$ has syntactic size linear in $j + 1$. -/
theorem size_msoSim_le :
    ∃ C₃ : ℕ, ∀ (j r s : ℕ) (D : Fin (j + 1) → Fin r) (x₁ x₂ y₁ y₂ : Fin s),
      (msoSim j D x₁ x₂ y₁ y₂).size ≤ C₃ * (j + 1) := by
  refine ⟨60, fun j ↦ ?_⟩
  induction j with
  | zero =>
    intro r s D x₁ x₂ y₁ y₂
    simp [msoSim, MSOFormula.size]
  | succ k ih =>
    intro r s D x₁ x₂ y₁ y₂
    let Dk : Fin (k + 1) → Fin r := fun m ↦ D m.castSucc
    have hset := msoSet_size_le_17 k r (s + 2) Dk (var2_1 s) (var2_2 s)
    have hset2 := msoSet_size_le_17 k r (s + 2 + 2) Dk (var2_1 (s + 2)) (var2_2 (s + 2))
    have hih := ih r (s + 2 + 2) Dk (liftFO2 (var2_1 s)) (liftFO2 (var2_2 s))
      (var2_1 (s + 2)) (var2_2 (s + 2))
    dsimp only [Dk] at hset hset2 hih
    simp only [msoSim, msoAllFO₂, msoExFO₂, msoBigAnd, msoIn, MSOFormula.size] at hih ⊢
    nlinarith

/-- $\add_j(\overline{x}, \overline{y}, \overline{z})$ has syntactic size linear in $j + 1$. -/
theorem size_msoAdd_le :
    ∃ C₄ : ℕ, ∀ (j r s : ℕ) (D : Fin (j + 1) → Fin r)
      (x₁ x₂ y₁ y₂ z₁ z₂ : Fin s), (msoAdd j D x₁ x₂ y₁ y₂ z₁ z₂).size ≤ C₄ * (j + 1) := by
  obtain ⟨C₃, hC₃⟩ := size_msoSim_le
  refine ⟨3 * C₃ + 200, fun j r s D x₁ x₂ y₁ y₂ z₁ z₂ ↦ ?_⟩
  cases j with
  | zero => simp [msoAdd, MSOFormula.size]
  | succ k =>
    let Dk : Fin (k + 1) → Fin r := fun m ↦ D m.castSucc
    have hs1 := hC₃ k r (s + 2 + 2) Dk (liftFO2 (var2_1 s)) (liftFO2 (var2_2 s))
      (var2_1 (s + 2)) (var2_2 (s + 2))
    have hs2 := hC₃ k r (s + 2) Dk (var2_1 s) (var2_2 s) (liftFO2 z₁) (liftFO2 z₂)
    have hs3 := hC₃ k r (s + 2 + 2 + 2) Dk (var2_1 (s + 2 + 2)) (var2_2 (s + 2 + 2))
      (liftFO2 (var2_1 (s + 2))) (liftFO2 (var2_2 (s + 2)))
    have hst1 := msoSet_size_le_17 k r (s + 2) Dk (var2_1 s) (var2_2 s)
    have hst2 := msoSet_size_le_17 k r (s + 2 + 2) Dk (var2_1 (s + 2)) (var2_2 (s + 2))
    have hst3 := msoSet_size_le_17 k r (s + 2 + 2 + 2) Dk
      (var2_1 (s + 2 + 2)) (var2_2 (s + 2 + 2))
    dsimp only [Dk] at hs1 hs2 hs3 hst1 hst2 hst3
    simp only [msoAdd, msoAllFO₂, msoExFO₂, msoBigAnd, msoIn, MSOFormula.size] at *
    nlinarith

/-- $V_j(\overline{x})$ has syntactic size $\mathcal{O}((j + 1)^2)$. -/
theorem size_msoUniv_le :
    ∃ C₅ : ℕ, ∀ (j r s : ℕ) (D : Fin (j + 1) → Fin r) (x₁ x₂ : Fin s),
      (msoUniv j D x₁ x₂).size ≤ C₅ * (j + 1) ^ 2 := by
  obtain ⟨C₄, hC₄⟩ := size_msoAdd_le
  refine ⟨C₄ + 150, fun j ↦ ?_⟩
  induction j with
  | zero =>
    intro r s D x₁ x₂
    simp [msoUniv, msoSet, msoSucc, MSOFormula.size]
  | succ k ih =>
    intro r s D x₁ x₂
    let Dk : Fin (k + 1) → Fin r := fun m ↦ D m.castSucc
    let Dkm1 : Fin ((k - 1) + 1) → Fin r :=
      fun m ↦ Dk ⟨m.val, Nat.lt_of_lt_of_le m.isLt (Nat.succ_le_succ (Nat.sub_le k 1))⟩
    have hsetSucc := msoSet_size_le_17 (k + 1) r s D x₁ x₂
    have hih := ih r (s + 2) Dk (var2_1 s) (var2_2 s)
    have hadd := hC₄ k r (s + 2 + 2 + 2 + 2) Dk
      (var2_1 (s + 2 + 2 + 2)) (var2_2 (s + 2 + 2 + 2))
      (liftFO2 (liftFO2 (var2_1 (s + 2)))) (liftFO2 (liftFO2 (var2_2 (s + 2))))
      (liftFO2 (var2_1 (s + 2 + 2))) (liftFO2 (var2_2 (s + 2 + 2)))
    have hst1 := msoSet_size_le_17 k r (s + 2) Dk (var2_1 s) (var2_2 s)
    have hst2 := msoSet_size_le_17 k r (s + 2 + 2 + 2) Dk
      (liftFO2 (var2_1 (s + 2))) (liftFO2 (var2_2 (s + 2)))
    have hst3 := msoSet_size_le_17 (k - 1) r (s + 2 + 2 + 2) Dkm1
      (var2_1 (s + 2 + 2)) (var2_2 (s + 2 + 2))
    have hst4 := msoSet_size_le_17 k r (s + 2 + 2 + 2 + 2) Dk
      (var2_1 (s + 2 + 2 + 2)) (var2_2 (s + 2 + 2 + 2))
    dsimp only [Dk, Dkm1] at hih hadd hst1 hst2 hst3 hst4
    simp only [msoUniv, msoExFO₂, msoAllFO₂, msoBigAnd, msoIn, msoSucc, MSOFormula.size] at *
    nlinarith

/-- Prepending `m` second-order quantifiers adds `m` to syntactic size. -/
@[simp] theorem size_prependSets :
    ∀ (m : ℕ) {r s : ℕ} (φ : MSOFormula (r + m) s), (prependSets m φ).size = φ.size + m
  | 0, _, _, _ => by simp [prependSets]
  | m + 1, _, _, φ => by
    rw [prependSets, size_prependSets m (.exSO φ)]
    simp only [MSOFormula.size]
    omega

/-- $\phi_i(x, y)$ has syntactic size $\mathcal{O}((i + 1)^2)$. -/
theorem size_msoPhi_le :
    ∃ C₆ : ℕ, ∀ (i r s : ℕ) (x y : Fin s), (msoPhi i (r := r) x y).size ≤ C₆ * (i + 1) ^ 2 := by
  obtain ⟨C₂, hC₂⟩ := size_msoLevels_le
  obtain ⟨C₅, hC₅⟩ := size_msoUniv_le
  refine ⟨C₂ + C₅ + 2, fun i r s x y ↦ ?_⟩
  let D : Fin (i + 1) → Fin (r + (i + 1)) := fun j ↦ Fin.natAdd r j
  have h1 := hC₂ i (r + (i + 1)) s D
  have h2 := hC₅ i (r + (i + 1)) s D x y
  have hsq : i + 1 ≤ (i + 1) ^ 2 := by nlinarith
  simp only [msoPhi, size_prependSets, MSOFormula.size] at *
  nlinarith

/-- Substituting unary set predicates for $P_l, P_r$ preserves syntactic size. -/
@[simp] theorem size_substLR {r s : ℕ} (P₁ P₂ : Fin r) :
    ∀ (φ : MSOFormula r s), (substLR P₁ P₂ φ).size = φ.size
  | .eq _ _ | .lt _ _ | .predL _ | .predR _ | .mem _ _ | .top | .bot => rfl
  | .not φ | .exFO φ | .allFO φ => by simp [substLR, MSOFormula.size, size_substLR P₁ P₂ φ]
  | .exSO φ | .allSO φ => by
    simp [substLR, MSOFormula.size, size_substLR P₁.castSucc P₂.castSucc φ]
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
    simp [substLR, MSOFormula.size, size_substLR P₁ P₂ φ, size_substLR P₁ P₂ ψ]

/-- $\psi_{i+1}$ has syntactic size at most $c_{\mathrm{mso}} \cdot i^2$ for all $i \ge 1$
(Section 5). -/
theorem size_msoPsi_le :
    ∃ c_mso : ℕ, 0 < c_mso ∧ ∀ i : ℕ, 1 ≤ i → (msoPsi (i + 1)).size ≤ c_mso * i ^ 2 := by
  obtain ⟨C₆, hC₆⟩ := size_msoPhi_le
  refine ⟨18 * C₆ + 100, by omega, fun i hi ↦ ?_⟩
  have h1 := hC₆ (i + 1) 0 2 (var2_1 0) (var2_2 0)
  have h2 := hC₆ (i + 1) 2 3 (var2_1 0).castSucc (Fin.last 2)
  have hsq : (i + 1 + 1) ^ 2 ≤ 9 * i ^ 2 := by nlinarith
  simp only [msoPsi, msoPhiPrime, size_substLR, msoExFO₂, msoIff_size, msoLe,
    MSOFormula.size] at h1 h2 ⊢
  nlinarith

/-! ### Semantic Evaluation Equivalences (Section 5) -/

/-- Semantic meaning of $\set_j(x_1, x_2)$ in word `w` under level sets `L : Fin (j + 1) → _`. -/
def IsSetPair (w : Word) :
    ∀ (j : ℕ), (Fin (j + 1) → Set (Fin w.len)) → Fin w.len → Fin w.len → Prop
  | 0, L, x₁, x₂ =>
    x₁ < x₂ ∧ (∀ z : Fin w.len, ¬ (x₁ < z ∧ z < x₂)) ∧
      w.charAt x₁ = .l ∧ w.charAt x₂ = .r ∧ x₁ ∈ L 0 ∧ x₂ ∈ L 0
  | k + 1, L, x₁, x₂ =>
    x₁ < x₂ ∧ w.charAt x₁ = .l ∧ w.charAt x₂ = .r ∧
      x₁ ∈ L (Fin.last (k + 1)) ∧ x₂ ∈ L (Fin.last (k + 1)) ∧
      ∀ y : Fin w.len, x₁ < y → y < x₂ → y ∉ L (Fin.last (k + 1))

@[simp] theorem isSetPair_zero (w : Word) (L : Fin 1 → Set (Fin w.len)) (x₁ x₂ : Fin w.len) :
    IsSetPair w 0 L x₁ x₂ ↔
      x₁ < x₂ ∧ (∀ z : Fin w.len, ¬ (x₁ < z ∧ z < x₂)) ∧
        w.charAt x₁ = .l ∧ w.charAt x₂ = .r ∧ x₁ ∈ L 0 ∧ x₂ ∈ L 0 := by rfl

@[simp] theorem isSetPair_succ (w : Word) (k : ℕ) (L : Fin (k + 2) → Set (Fin w.len))
    (x₁ x₂ : Fin w.len) :
    IsSetPair w (k + 1) L x₁ x₂ ↔
      x₁ < x₂ ∧ w.charAt x₁ = .l ∧ w.charAt x₂ = .r ∧
        x₁ ∈ L (Fin.last (k + 1)) ∧ x₂ ∈ L (Fin.last (k + 1)) ∧
        ∀ y : Fin w.len, x₁ < y → y < x₂ → y ∉ L (Fin.last (k + 1)) := by rfl

theorem msoSet_eval (w : Word) :
    ∀ (j : ℕ) {r s : ℕ} (D : Fin (j + 1) → Fin r)
      (Xs : Fin r → Set (Fin w.len)) (xs : Fin s → Fin w.len) (x₁ x₂ : Fin s),
      (msoSet j D x₁ x₂).Eval w Xs xs ↔ IsSetPair w j (fun m ↦ Xs (D m)) (xs x₁) (xs x₂)
  | 0, _, _, D, Xs, xs, x₁, x₂ => by
    simp only [msoSet, MSOFormula.Eval, msoSucc_eval, IsSetPair, not_exists]
    tauto
  | k + 1, _, s, D, Xs, xs, x₁, x₂ => by
    simp only [msoSet, MSOFormula.Eval, Fin.snoc_castSucc, Fin.snoc_last, IsSetPair]
    constructor
    · rintro ⟨hlt, hl, hr, hd1, hd2, hall⟩
      refine ⟨hlt, hl, hr, hd1, hd2, fun y hy1 hy2 ↦ ?_⟩
      exact hall y ⟨hy1, hy2⟩
    · rintro ⟨hlt, hl, hr, hd1, hd2, hall⟩
      refine ⟨hlt, hl, hr, hd1, hd2, fun y ⟨hy1, hy2⟩ ↦ hall y hy1 hy2⟩

/-- Restrict a level family `L : Fin (i + 1) → α` to `Fin (j.val + 1)` for `j : Fin (i + 1)`. -/
@[expose] def restrictLevels {i : ℕ} {α : Type*} (L : Fin (i + 1) → α) (j : Fin (i + 1)) :
    Fin (j.val + 1) → α :=
  fun m ↦ L ⟨m.val, Nat.lt_of_lt_of_le m.isLt (Nat.succ_le_of_lt j.isLt)⟩

@[simp] theorem restrictLevels_apply {i : ℕ} {α : Type*} (L : Fin (i + 1) → α)
    (j : Fin (i + 1)) (m : Fin (j.val + 1)) :
    restrictLevels L j m = L ⟨m.val, Nat.lt_of_lt_of_le m.isLt (Nat.succ_le_of_lt j.isLt)⟩ := by
  rfl

/-- Semantic meaning of $\lev_i$ in word `w` under level sets `L : Fin (i + 1) → _`. -/
def IsLevelPartition (w : Word) (i : ℕ) (L : Fin (i + 1) → Set (Fin w.len)) : Prop :=
  (∀ x : Fin w.len,
    (∃ j : Fin (i + 1), x ∈ L j) ∧
    (∀ j k : Fin (i + 1), j ≠ k → ¬ (x ∈ L j ∧ x ∈ L k))) ∧
  (∀ (j : Fin (i + 1)) (x₁ x₂ : Fin w.len),
    IsSetPair w j.val (restrictLevels L j) x₁ x₂ →
      ∀ y : Fin w.len, x₁ < y → y < x₂ →
        ∃ k : Fin j.val, y ∈ L ⟨k.val, Nat.lt_trans k.isLt j.isLt⟩) ∧
  (∀ (x₁ : Fin w.len) (j : Fin (i + 1)),
    w.charAt x₁ = .l → x₁ ∈ L j → ∃ x₂ : Fin w.len, IsSetPair w j.val (restrictLevels L j) x₁ x₂) ∧
  (∀ (x₁ : Fin w.len) (j : Fin (i + 1)),
    w.charAt x₁ = .r → x₁ ∈ L j → ∃ x₂ : Fin w.len, IsSetPair w j.val (restrictLevels L j) x₂ x₁)

theorem isLevelPartition_def (w : Word) (i : ℕ) (L : Fin (i + 1) → Set (Fin w.len)) :
    IsLevelPartition w i L ↔
      (∀ x : Fin w.len,
        (∃ j : Fin (i + 1), x ∈ L j) ∧
        (∀ j k : Fin (i + 1), j ≠ k → ¬ (x ∈ L j ∧ x ∈ L k))) ∧
      (∀ (j : Fin (i + 1)) (x₁ x₂ : Fin w.len),
        IsSetPair w j.val (restrictLevels L j) x₁ x₂ →
          ∀ y : Fin w.len, x₁ < y → y < x₂ →
            ∃ k : Fin j.val, y ∈ L ⟨k.val, Nat.lt_trans k.isLt j.isLt⟩) ∧
      (∀ (x₁ : Fin w.len) (j : Fin (i + 1)),
        w.charAt x₁ = .l → x₁ ∈ L j →
          ∃ x₂ : Fin w.len, IsSetPair w j.val (restrictLevels L j) x₁ x₂) ∧
      (∀ (x₁ : Fin w.len) (j : Fin (i + 1)),
        w.charAt x₁ = .r → x₁ ∈ L j →
          ∃ x₂ : Fin w.len, IsSetPair w j.val (restrictLevels L j) x₂ x₁) := by rfl

theorem msoLevels_eval (w : Word) (i : ℕ) {r s : ℕ} (D : Fin (i + 1) → Fin r)
    (Xs : Fin r → Set (Fin w.len)) (xs : Fin s → Fin w.len) :
    (msoLevels i D).Eval w Xs xs ↔ IsLevelPartition w i (fun m ↦ Xs (D m)) := by
  let L : Fin (i + 1) → Set (Fin w.len) := fun m ↦ Xs (D m)
  have h1 :
      (∀ x : Fin w.len,
        (∃ φ ∈ (List.finRange (i + 1)).map fun j ↦ MSOFormula.mem (D j) (Fin.last s),
          φ.Eval w Xs (Fin.snoc xs x)) ∧
        ∀ φ ∈ ((List.finRange (i + 1)).product (List.finRange (i + 1))).filterMap (fun p ↦
          if p.1 ≠ p.2 then
            some (MSOFormula.not (.and (.mem (D p.1) (Fin.last s)) (.mem (D p.2) (Fin.last s))))
          else none),
          φ.Eval w Xs (Fin.snoc xs x)) ↔
      (∀ x : Fin w.len,
        (∃ j : Fin (i + 1), x ∈ L j) ∧
        (∀ j k : Fin (i + 1), j ≠ k → ¬ (x ∈ L j ∧ x ∈ L k))) := by
    refine forall_congr' fun x ↦ and_congr ?_ ?_
    · simp [L, MSOFormula.Eval]
    · constructor
      · intro hall j k hjk
        have h := hall (MSOFormula.not (.and (.mem (D j) (Fin.last s)) (.mem (D k) (Fin.last s))))
          (by
            rw [List.mem_filterMap]
            exact ⟨(j, k), List.mem_product.mpr ⟨List.mem_finRange j, List.mem_finRange k⟩,
              by simp [hjk]⟩)
        simpa [L, MSOFormula.Eval] using h
      · intro hall φ hφ
        rw [List.mem_filterMap] at hφ
        rcases hφ with ⟨⟨j, k⟩, _, hp⟩
        split_ifs at hp with hjk
        cases hp
        simpa [L, MSOFormula.Eval] using hall j k hjk
  have h2 :
      (∀ a₁ a₂ : Fin w.len,
        ∀ φ ∈ (List.finRange (i + 1)).map (fun j ↦
          MSOFormula.imp
            (msoSet j.val (fun m ↦ D ⟨m.val, Nat.lt_of_lt_of_le m.isLt (Nat.succ_le_of_lt j.isLt)⟩)
              (var2_1 s) (var2_2 s))
            (.allFO (.imp
              (.and (.lt (var2_1 s).castSucc (Fin.last (s + 2)))
                    (.lt (Fin.last (s + 2)) (var2_2 s).castSucc))
              (msoBigOr ((List.finRange j.val).map fun k ↦
                .mem (D ⟨k.val, Nat.lt_trans k.isLt j.isLt⟩) (Fin.last (s + 2))))))),
          φ.Eval w Xs (Fin.snoc (Fin.snoc xs a₁) a₂)) ↔
      (∀ (j : Fin (i + 1)) (x₁ x₂ : Fin w.len),
        IsSetPair w j.val (restrictLevels L j) x₁ x₂ →
          ∀ y : Fin w.len, x₁ < y → y < x₂ →
            ∃ k : Fin j.val, y ∈ L ⟨k.val, Nat.lt_trans k.isLt j.isLt⟩) := by
    simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, MSOFormula.Eval, msoSet_eval, eval_var2_1, eval_var2_2,
      msoBigOr_eval, Fin.snoc_castSucc, Fin.snoc_last]
    constructor
    · intro h j x₁ x₂ hset y hy1 hy2
      obtain ⟨_, ⟨k, rfl⟩, hk⟩ := h x₁ x₂ j hset y ⟨hy1, hy2⟩
      exact ⟨k, by simpa [L, MSOFormula.Eval] using hk⟩
    · intro h x₁ x₂ j hset y ⟨hy1, hy2⟩
      obtain ⟨k, hk⟩ := h j x₁ x₂ hset y hy1 hy2
      exact ⟨.mem (D ⟨k.val, Nat.lt_trans k.isLt j.isLt⟩) (Fin.last (s + 2)), ⟨k, rfl⟩,
        by simpa [L, MSOFormula.Eval] using hk⟩
  have h3 :
      (∀ x₁ : Fin w.len,
        (∀ φ ∈ (List.finRange (i + 1)).map (fun j ↦
          MSOFormula.imp (.and (.predL (Fin.last s)) (.mem (D j) (Fin.last s)))
            (.exFO (msoSet j.val
              (fun m ↦ D ⟨m.val, Nat.lt_of_lt_of_le m.isLt (Nat.succ_le_of_lt j.isLt)⟩)
              (Fin.last s).castSucc (Fin.last (s + 1))))),
          φ.Eval w Xs (Fin.snoc xs x₁)) ∧
        (∀ φ ∈ (List.finRange (i + 1)).map (fun j ↦
          MSOFormula.imp (.and (.predR (Fin.last s)) (.mem (D j) (Fin.last s)))
            (.exFO (msoSet j.val
              (fun m ↦ D ⟨m.val, Nat.lt_of_lt_of_le m.isLt (Nat.succ_le_of_lt j.isLt)⟩)
              (Fin.last (s + 1)) (Fin.last s).castSucc))),
          φ.Eval w Xs (Fin.snoc xs x₁))) ↔
      ((∀ (x₁ : Fin w.len) (j : Fin (i + 1)),
        w.charAt x₁ = .l → x₁ ∈ L j →
          ∃ x₂ : Fin w.len, IsSetPair w j.val (restrictLevels L j) x₁ x₂) ∧
       (∀ (x₁ : Fin w.len) (j : Fin (i + 1)),
        w.charAt x₁ = .r → x₁ ∈ L j →
          ∃ x₂ : Fin w.len, IsSetPair w j.val (restrictLevels L j) x₂ x₁)) := by
    simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, MSOFormula.Eval, msoSet_eval, forall_and, and_imp,
      Fin.snoc_castSucc, Fin.snoc_last]
    rfl
  simp only [msoLevels, MSOFormula.Eval, msoBigOr_eval, msoBigAnd_eval, msoAllFO₂_eval]
  rw [h1, h2, h3]
  rfl

@[simp] theorem msoIn_eval (w : Word) {r s : ℕ} (Xs : Fin r → Set (Fin w.len))
    (xs : Fin s → Fin w.len) (x₁ x₂ y₁ y₂ : Fin s) :
    (msoIn x₁ x₂ y₁ y₂).Eval w Xs xs ↔ xs y₁ < xs x₁ ∧ xs x₂ < xs y₂ := by rfl

/-- Semantic meaning of $\overline{x} \sim_j \overline{y}$ in word `w`. -/
def SimPair (w : Word) :
    ∀ (j : ℕ), (Fin (j + 1) → Set (Fin w.len)) →
      Fin w.len → Fin w.len → Fin w.len → Fin w.len → Prop
  | 0, _, _, _, _, _ => True
  | k + 1, L, x₁, x₂, y₁, y₂ =>
    let Lk : Fin (k + 1) → Set (Fin w.len) := fun m ↦ L m.castSucc
    ∀ a₁ a₂ : Fin w.len, IsSetPair w k Lk a₁ a₂ →
      ∃ b₁ b₂ : Fin w.len, IsSetPair w k Lk b₁ b₂ ∧
        ((x₁ < a₁ ∧ a₂ < x₂) → (y₁ < b₁ ∧ b₂ < y₂)) ∧
        ((y₁ < a₁ ∧ a₂ < y₂) → (x₁ < b₁ ∧ b₂ < x₂)) ∧
        SimPair w k Lk a₁ a₂ b₁ b₂

@[simp] theorem simPair_zero (w : Word) (L : Fin 1 → Set (Fin w.len))
    (x₁ x₂ y₁ y₂ : Fin w.len) : SimPair w 0 L x₁ x₂ y₁ y₂ ↔ True := by rfl

@[simp] theorem simPair_succ (w : Word) (k : ℕ) (L : Fin (k + 2) → Set (Fin w.len))
    (x₁ x₂ y₁ y₂ : Fin w.len) :
    SimPair w (k + 1) L x₁ x₂ y₁ y₂ ↔
      ∀ a₁ a₂ : Fin w.len, IsSetPair w k (fun m ↦ L m.castSucc) a₁ a₂ →
        ∃ b₁ b₂ : Fin w.len, IsSetPair w k (fun m ↦ L m.castSucc) b₁ b₂ ∧
          ((x₁ < a₁ ∧ a₂ < x₂) → (y₁ < b₁ ∧ b₂ < y₂)) ∧
          ((y₁ < a₁ ∧ a₂ < y₂) → (x₁ < b₁ ∧ b₂ < x₂)) ∧
          SimPair w k (fun m ↦ L m.castSucc) a₁ a₂ b₁ b₂ := by rfl

theorem msoSim_eval (w : Word) :
    ∀ (j : ℕ) {r s : ℕ} (D : Fin (j + 1) → Fin r)
      (Xs : Fin r → Set (Fin w.len)) (xs : Fin s → Fin w.len) (x₁ x₂ y₁ y₂ : Fin s),
      (msoSim j D x₁ x₂ y₁ y₂).Eval w Xs xs ↔
        SimPair w j (fun m ↦ Xs (D m)) (xs x₁) (xs x₂) (xs y₁) (xs y₂)
  | 0, _, _, _, _, _, _, _, _, _ => Iff.rfl
  | k + 1, _, s, D, Xs, xs, x₁, x₂, y₁, y₂ => by
    simp only [msoSim, msoAllFO₂_eval, msoExFO₂_eval, msoBigAnd_eval, MSOFormula.Eval,
      msoSet_eval, msoIn_eval, msoSim_eval w k, eval_var2_1, eval_var2_2, eval_liftFO2,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, SimPair]

/-- Semantic meaning of $\add_j(\overline{x}, \overline{y}, \overline{z})$ in word `w`. -/
def AddPair (w : Word) :
    ∀ (j : ℕ), (Fin (j + 1) → Set (Fin w.len)) →
      Fin w.len → Fin w.len → Fin w.len → Fin w.len → Fin w.len → Fin w.len → Prop
  | 0, _, _, _, _, _, _, _ => False
  | k + 1, L, x₁, x₂, y₁, y₂, z₁, z₂ =>
    let Lk : Fin (k + 1) → Set (Fin w.len) := fun m ↦ L m.castSucc
    (∀ a₁ a₂ : Fin w.len, IsSetPair w k Lk a₁ a₂ → y₁ < a₁ ∧ a₂ < y₂ →
      ∃ b₁ b₂ : Fin w.len, IsSetPair w k Lk b₁ b₂ ∧ x₁ < b₁ ∧ b₂ < x₂ ∧
        SimPair w k Lk a₁ a₂ b₁ b₂) ∧
    (∃ c₁ c₂ : Fin w.len, IsSetPair w k Lk c₁ c₂ ∧ x₁ < c₁ ∧ c₂ < x₂ ∧
      SimPair w k Lk c₁ c₂ z₁ z₂ ∧
      ∀ d₁ d₂ : Fin w.len, IsSetPair w k Lk d₁ d₂ → x₁ < d₁ ∧ d₂ < x₂ → d₁ ≠ c₁ →
        ∃ e₁ e₂ : Fin w.len, IsSetPair w k Lk e₁ e₂ ∧ y₁ < e₁ ∧ e₂ < y₂ ∧
          SimPair w k Lk e₁ e₂ d₁ d₂)

@[simp] theorem addPair_zero (w : Word) (L : Fin 1 → Set (Fin w.len))
    (x₁ x₂ y₁ y₂ z₁ z₂ : Fin w.len) : AddPair w 0 L x₁ x₂ y₁ y₂ z₁ z₂ ↔ False := by rfl

@[simp] theorem addPair_succ (w : Word) (k : ℕ) (L : Fin (k + 2) → Set (Fin w.len))
    (x₁ x₂ y₁ y₂ z₁ z₂ : Fin w.len) :
    AddPair w (k + 1) L x₁ x₂ y₁ y₂ z₁ z₂ ↔
      (∀ a₁ a₂ : Fin w.len, IsSetPair w k (fun m ↦ L m.castSucc) a₁ a₂ → y₁ < a₁ ∧ a₂ < y₂ →
        ∃ b₁ b₂ : Fin w.len, IsSetPair w k (fun m ↦ L m.castSucc) b₁ b₂ ∧ x₁ < b₁ ∧ b₂ < x₂ ∧
          SimPair w k (fun m ↦ L m.castSucc) a₁ a₂ b₁ b₂) ∧
      (∃ c₁ c₂ : Fin w.len, IsSetPair w k (fun m ↦ L m.castSucc) c₁ c₂ ∧ x₁ < c₁ ∧ c₂ < x₂ ∧
        SimPair w k (fun m ↦ L m.castSucc) c₁ c₂ z₁ z₂ ∧
        ∀ d₁ d₂ : Fin w.len, IsSetPair w k (fun m ↦ L m.castSucc) d₁ d₂ →
          x₁ < d₁ ∧ d₂ < x₂ → d₁ ≠ c₁ →
          ∃ e₁ e₂ : Fin w.len, IsSetPair w k (fun m ↦ L m.castSucc) e₁ e₂ ∧ y₁ < e₁ ∧ e₂ < y₂ ∧
            SimPair w k (fun m ↦ L m.castSucc) e₁ e₂ d₁ d₂) := by rfl

theorem msoAdd_eval (w : Word) :
    ∀ (j : ℕ) {r s : ℕ} (D : Fin (j + 1) → Fin r)
      (Xs : Fin r → Set (Fin w.len)) (xs : Fin s → Fin w.len) (x₁ x₂ y₁ y₂ z₁ z₂ : Fin s),
      (msoAdd j D x₁ x₂ y₁ y₂ z₁ z₂).Eval w Xs xs ↔
        AddPair w j (fun m ↦ Xs (D m)) (xs x₁) (xs x₂) (xs y₁) (xs y₂) (xs z₁) (xs z₂)
  | 0, _, _, _, _, _, _, _, _, _, _, _ => Iff.rfl
  | k + 1, _, s, D, Xs, xs, x₁, x₂, y₁, y₂, z₁, z₂ => by
    simp only [msoAdd, msoAllFO₂_eval, msoExFO₂_eval, msoBigAnd_eval, MSOFormula.Eval,
      msoSet_eval, msoIn_eval, msoSim_eval, eval_var2_1, eval_var2_2, eval_liftFO2,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, and_imp,
      and_assoc, ne_eq, AddPair]

/-- Semantic meaning of $V_j(\overline{x})$ in word `w`. -/
def UnivPair (w : Word) :
    ∀ (j : ℕ), (Fin (j + 1) → Set (Fin w.len)) → Fin w.len → Fin w.len → Prop
  | 0, L, x₁, x₂ => IsSetPair w 0 L x₁ x₂
  | k + 1, L, x₁, x₂ =>
    let Dk : Fin (k + 1) → Set (Fin w.len) := fun m ↦ L m.castSucc
    let Dkm1 : Fin ((k - 1) + 1) → Set (Fin w.len) :=
      fun m ↦ Dk ⟨m.val, Nat.lt_of_lt_of_le m.isLt (Nat.succ_le_succ (Nat.sub_le k 1))⟩
    IsSetPair w (k + 1) L x₁ x₂ ∧
    (∃ a₁ a₂ : Fin w.len, IsSetPair w k Dk a₁ a₂ ∧ x₁ < a₁ ∧ a₂ < x₂ ∧
      a₁ < a₂ ∧ ¬ ∃ z : Fin w.len, a₁ < z ∧ z < a₂) ∧
    (∃ b₁ b₂ : Fin w.len, UnivPair w k Dk b₁ b₂ ∧ x₁ < b₁ ∧ b₂ < x₂ ∧
      ∀ c₁ c₂ d₁ d₂ : Fin w.len,
        IsSetPair w k Dk c₁ c₂ → x₁ < c₁ ∧ c₂ < x₂ →
        IsSetPair w (k - 1) Dkm1 d₁ d₂ → b₁ < d₁ ∧ d₂ < b₂ →
        ∃ e₁ e₂ : Fin w.len, IsSetPair w k Dk e₁ e₂ ∧ x₁ < e₁ ∧ e₂ < x₂ ∧
          AddPair w k Dk e₁ e₂ c₁ c₂ d₁ d₂)

@[simp] theorem univPair_zero (w : Word) (L : Fin 1 → Set (Fin w.len)) (x₁ x₂ : Fin w.len) :
    UnivPair w 0 L x₁ x₂ ↔ IsSetPair w 0 L x₁ x₂ := by rfl

@[simp] theorem univPair_succ (w : Word) (k : ℕ) (L : Fin (k + 2) → Set (Fin w.len))
    (x₁ x₂ : Fin w.len) :
    UnivPair w (k + 1) L x₁ x₂ ↔
      IsSetPair w (k + 1) L x₁ x₂ ∧
      (∃ a₁ a₂ : Fin w.len, IsSetPair w k (fun m ↦ L m.castSucc) a₁ a₂ ∧ x₁ < a₁ ∧ a₂ < x₂ ∧
        a₁ < a₂ ∧ ¬ ∃ z : Fin w.len, a₁ < z ∧ z < a₂) ∧
      (∃ b₁ b₂ : Fin w.len, UnivPair w k (fun m ↦ L m.castSucc) b₁ b₂ ∧ x₁ < b₁ ∧ b₂ < x₂ ∧
        ∀ c₁ c₂ d₁ d₂ : Fin w.len,
          IsSetPair w k (fun m ↦ L m.castSucc) c₁ c₂ → x₁ < c₁ ∧ c₂ < x₂ →
          IsSetPair w (k - 1) (fun m : Fin ((k - 1) + 1) ↦ L (⟨m.val,
            Nat.lt_of_lt_of_le m.isLt (Nat.succ_le_succ (Nat.sub_le k 1))⟩ : Fin (k + 1)).castSucc)
            d₁ d₂ →
          b₁ < d₁ ∧ d₂ < b₂ →
          ∃ e₁ e₂ : Fin w.len, IsSetPair w k (fun m ↦ L m.castSucc) e₁ e₂ ∧ x₁ < e₁ ∧ e₂ < x₂ ∧
            AddPair w k (fun m ↦ L m.castSucc) e₁ e₂ c₁ c₂ d₁ d₂) := by rfl

theorem msoUniv_eval (w : Word) :
    ∀ (j : ℕ) {r s : ℕ} (D : Fin (j + 1) → Fin r)
      (Xs : Fin r → Set (Fin w.len)) (xs : Fin s → Fin w.len) (x₁ x₂ : Fin s),
      (msoUniv j D x₁ x₂).Eval w Xs xs ↔ UnivPair w j (fun m ↦ Xs (D m)) (xs x₁) (xs x₂)
  | 0, _, _, D, Xs, xs, x₁, x₂ => msoSet_eval w 0 D Xs xs x₁ x₂
  | k + 1, _, s, D, Xs, xs, x₁, x₂ => by
    simp only [msoUniv, msoExFO₂_eval, msoAllFO₂_eval, msoBigAnd_eval, MSOFormula.Eval,
      msoSet_eval, msoIn_eval, msoSucc_eval, msoAdd_eval, msoUniv_eval w k, eval_var2_1,
      eval_var2_2, eval_liftFO2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, and_imp, and_assoc, UnivPair]

private theorem finAddCases_snoc {r m : ℕ} {α : Type*} (Xs : Fin r → α) (Ls : Fin m → α) (L : α)
    (i : Fin (r + (m + 1))) :
    Fin.addCases (motive := fun _ ↦ α) Xs (Fin.snoc (α := fun _ ↦ α) Ls L) i =
      Fin.snoc (α := fun _ ↦ α) (Fin.addCases (motive := fun _ ↦ α) Xs Ls) L i := by
  refine Fin.addCases (motive := fun j ↦
    Fin.addCases (motive := fun _ ↦ α) Xs (Fin.snoc (α := fun _ ↦ α) Ls L) j =
      Fin.snoc (α := fun _ ↦ α) (Fin.addCases (motive := fun _ ↦ α) Xs Ls) L j)
    (fun a ↦ ?_) (fun b ↦ ?_) i
  · rw [Fin.addCases_left]
    change Xs a = Fin.snoc (α := fun _ ↦ α) (Fin.addCases (motive := fun _ ↦ α) Xs Ls) L
      (Fin.castAdd m a).castSucc
    rw [Fin.snoc_castSucc, Fin.addCases_left]
  · rw [Fin.addCases_right]
    refine Fin.lastCases (motive := fun k ↦
      Fin.snoc (α := fun _ ↦ α) Ls L k =
        Fin.snoc (α := fun _ ↦ α) (Fin.addCases (motive := fun _ ↦ α) Xs Ls) L (Fin.natAdd r k))
      ?_ (fun b' ↦ ?_) b
    · rw [Fin.snoc_last]
      have hlast : (Fin.natAdd r (Fin.last m) : Fin ((r + m) + 1)) = Fin.last (r + m) := by
        ext; simp
      rw [hlast, Fin.snoc_last]
    · rw [Fin.snoc_castSucc]
      have hcs : (Fin.natAdd r b'.castSucc : Fin ((r + m) + 1)) = (Fin.natAdd r b').castSucc := by
        ext; simp
      rw [hcs, Fin.snoc_castSucc, Fin.addCases_right]

theorem prependSets_eval (w : Word) :
    ∀ (m : ℕ) {r s : ℕ} (φ : MSOFormula (r + m) s)
      (Xs : Fin r → Set (Fin w.len)) (xs : Fin s → Fin w.len),
      (prependSets m φ).Eval w Xs xs ↔
        ∃ Ls : Fin m → Set (Fin w.len), φ.Eval w (Fin.addCases Xs Ls) xs
  | 0, r, _, φ, Xs, xs => by
    simp only [prependSets]
    have hzero : ∀ (Ls : Fin 0 → Set (Fin w.len)),
        Fin.addCases (m := r) (n := 0) (motive := fun _ ↦ Set (Fin w.len)) Xs Ls = Xs :=
      fun Ls ↦ funext fun a ↦
        Fin.addCases_left (m := r) (n := 0) (motive := fun _ ↦ Set (Fin w.len))
          (i := ⟨a.val, a.isLt⟩)
    exact ⟨fun h ↦ ⟨Fin.elim0, by rw [hzero]; exact h⟩, fun ⟨Ls, h⟩ ↦ by rw [hzero] at h; exact h⟩
  | m + 1, r, s, φ, Xs, xs => by
    rw [prependSets, prependSets_eval w m (.exSO φ) Xs xs]
    simp only [MSOFormula.Eval]
    constructor
    · rintro ⟨Ls, L, h⟩
      refine ⟨Fin.snoc (α := fun _ ↦ Set (Fin w.len)) Ls L, ?_⟩
      have heq :
          Fin.addCases (motive := fun _ ↦ Set (Fin w.len)) Xs
            (Fin.snoc (α := fun _ ↦ Set (Fin w.len)) Ls L) =
          Fin.snoc (α := fun _ ↦ Set (Fin w.len))
            (Fin.addCases (motive := fun _ ↦ Set (Fin w.len)) Xs Ls) L :=
        funext (finAddCases_snoc Xs Ls L)
      rw [heq]
      exact h
    · rintro ⟨Ls, h⟩
      refine ⟨fun k ↦ Ls k.castSucc, Ls (Fin.last m), ?_⟩
      have hsnoc :
          Fin.snoc (α := fun _ ↦ Set (Fin w.len)) (fun k ↦ Ls k.castSucc) (Ls (Fin.last m)) =
            Ls :=
        funext fun k ↦ Fin.lastCases (motive := fun j ↦
          Fin.snoc (α := fun _ ↦ Set (Fin w.len)) (fun k ↦ Ls k.castSucc) (Ls (Fin.last m)) j =
            Ls j)
          (Fin.snoc_last _ _) (fun k' ↦ Fin.snoc_castSucc _ _ _) k
      have heq :
          Fin.snoc (α := fun _ ↦ Set (Fin w.len))
            (Fin.addCases (motive := fun _ ↦ Set (Fin w.len)) Xs (fun k ↦ Ls k.castSucc))
            (Ls (Fin.last m)) =
          Fin.addCases (motive := fun _ ↦ Set (Fin w.len)) Xs Ls := by
        rw [← funext (finAddCases_snoc Xs (fun k ↦ Ls k.castSucc) (Ls (Fin.last m))), hsnoc]
      rw [heq]
      exact h

theorem msoPhi_eval (w : Word) (i : ℕ) {r s : ℕ}
    (Xs : Fin r → Set (Fin w.len)) (xs : Fin s → Fin w.len) (x y : Fin s) :
    (msoPhi i x y).Eval w Xs xs ↔
      ∃ L : Fin (i + 1) → Set (Fin w.len),
        IsLevelPartition w i L ∧ UnivPair w i L (xs x) (xs y) := by
  simp only [msoPhi, prependSets_eval, MSOFormula.Eval, msoLevels_eval, msoUniv_eval,
    Fin.addCases_right]

theorem substLR_eval {w u : Word} (hlen : w.len = u.len) {r s : ℕ} (P₁ P₂ : Fin r)
    (Xs : Fin r → Set (Fin w.len))
    (hP₁ : ∀ p : Fin w.len, p ∈ Xs P₁ ↔ u.charAt (p.cast hlen) = .l)
    (hP₂ : ∀ p : Fin w.len, p ∈ Xs P₂ ↔ u.charAt (p.cast hlen) = .r) :
    ∀ (φ : MSOFormula r s) (xs : Fin s → Fin w.len),
      (substLR P₁ P₂ φ).Eval w Xs xs ↔
        φ.Eval u (fun j ↦ {q : Fin u.len | q.cast hlen.symm ∈ Xs j}) (fun k ↦ (xs k).cast hlen)
  | .eq i j, xs => by simp [substLR, MSOFormula.Eval]
  | .lt i j, xs => by simp [substLR, MSOFormula.Eval]
  | .predL i, xs => by simp [substLR, MSOFormula.Eval, hP₁]
  | .predR i, xs => by simp [substLR, MSOFormula.Eval, hP₂]
  | .mem X i, xs => by simp [substLR, MSOFormula.Eval]
  | .top, _ => Iff.rfl
  | .bot, _ => Iff.rfl
  | .not φ, xs => not_congr (substLR_eval hlen P₁ P₂ Xs hP₁ hP₂ φ xs)
  | .and φ ψ, xs =>
    and_congr (substLR_eval hlen P₁ P₂ Xs hP₁ hP₂ φ xs) (substLR_eval hlen P₁ P₂ Xs hP₁ hP₂ ψ xs)
  | .or φ ψ, xs =>
    or_congr (substLR_eval hlen P₁ P₂ Xs hP₁ hP₂ φ xs) (substLR_eval hlen P₁ P₂ Xs hP₁ hP₂ ψ xs)
  | .imp φ ψ, xs =>
    imp_congr (substLR_eval hlen P₁ P₂ Xs hP₁ hP₂ φ xs) (substLR_eval hlen P₁ P₂ Xs hP₁ hP₂ ψ xs)
  | .exFO φ, xs => by
    simp only [substLR, MSOFormula.Eval]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x.cast hlen, ?_⟩
      convert (substLR_eval hlen P₁ P₂ Xs hP₁ hP₂ φ (Fin.snoc xs x)).mp hx using 2
      rename_i k; refine Fin.lastCases ?_ (fun k' ↦ ?_) k <;> simp
    · rintro ⟨x', hx'⟩
      refine ⟨x'.cast hlen.symm, (substLR_eval hlen P₁ P₂ Xs hP₁ hP₂ φ _).mpr ?_⟩
      convert hx' using 2
      rename_i k; refine Fin.lastCases ?_ (fun k' ↦ ?_) k <;> simp
  | .allFO φ, xs => by
    simp only [substLR, MSOFormula.Eval]
    constructor
    · intro hall x'
      have hx := hall (x'.cast hlen.symm)
      convert (substLR_eval hlen P₁ P₂ Xs hP₁ hP₂ φ _).mp hx using 2
      rename_i k; refine Fin.lastCases ?_ (fun k' ↦ ?_) k <;> simp
    · intro hall x
      refine (substLR_eval hlen P₁ P₂ Xs hP₁ hP₂ φ (Fin.snoc xs x)).mpr ?_
      convert hall (x.cast hlen) using 2
      rename_i k; refine Fin.lastCases ?_ (fun k' ↦ ?_) k <;> simp
  | .exSO φ, xs => by
    simp only [substLR, MSOFormula.Eval]
    have hP₁' : ∀ (X : Set (Fin w.len)) (p : Fin w.len),
        p ∈ Fin.snoc (α := fun _ ↦ Set (Fin w.len)) Xs X P₁.castSucc ↔
          u.charAt (p.cast hlen) = .l :=
      fun X p ↦ (iff_of_eq (congrArg (p ∈ ·)
        (@Fin.snoc_castSucc r (fun _ ↦ Set (Fin w.len)) X Xs P₁))).trans (hP₁ p)
    have hP₂' : ∀ (X : Set (Fin w.len)) (p : Fin w.len),
        p ∈ Fin.snoc (α := fun _ ↦ Set (Fin w.len)) Xs X P₂.castSucc ↔
          u.charAt (p.cast hlen) = .r :=
      fun X p ↦ (iff_of_eq (congrArg (p ∈ ·)
        (@Fin.snoc_castSucc r (fun _ ↦ Set (Fin w.len)) X Xs P₂))).trans (hP₂ p)
    constructor
    · rintro ⟨X, hX⟩
      refine ⟨{q : Fin u.len | q.cast hlen.symm ∈ X}, ?_⟩
      convert (substLR_eval hlen P₁.castSucc P₂.castSucc
        (Fin.snoc (α := fun _ ↦ Set (Fin w.len)) Xs X) (hP₁' X) (hP₂' X) φ xs).mp hX using 2
      ext q; rename_i j; refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> simp
    · rintro ⟨X', hX'⟩
      let X : Set (Fin w.len) := {p : Fin w.len | p.cast hlen ∈ X'}
      refine ⟨X, (substLR_eval hlen P₁.castSucc P₂.castSucc
        (Fin.snoc (α := fun _ ↦ Set (Fin w.len)) Xs X) (hP₁' X) (hP₂' X) φ xs).mpr ?_⟩
      convert hX' using 2
      ext q; rename_i j; refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> simp [X]
  | .allSO φ, xs => by
    simp only [substLR, MSOFormula.Eval]
    have hP₁' : ∀ (X : Set (Fin w.len)) (p : Fin w.len),
        p ∈ Fin.snoc (α := fun _ ↦ Set (Fin w.len)) Xs X P₁.castSucc ↔
          u.charAt (p.cast hlen) = .l :=
      fun X p ↦ (iff_of_eq (congrArg (p ∈ ·)
        (@Fin.snoc_castSucc r (fun _ ↦ Set (Fin w.len)) X Xs P₁))).trans (hP₁ p)
    have hP₂' : ∀ (X : Set (Fin w.len)) (p : Fin w.len),
        p ∈ Fin.snoc (α := fun _ ↦ Set (Fin w.len)) Xs X P₂.castSucc ↔
          u.charAt (p.cast hlen) = .r :=
      fun X p ↦ (iff_of_eq (congrArg (p ∈ ·)
        (@Fin.snoc_castSucc r (fun _ ↦ Set (Fin w.len)) X Xs P₂))).trans (hP₂ p)
    constructor
    · intro hall X'
      let X : Set (Fin w.len) := {p : Fin w.len | p.cast hlen ∈ X'}
      have hX := hall X
      convert (substLR_eval hlen P₁.castSucc P₂.castSucc
        (Fin.snoc (α := fun _ ↦ Set (Fin w.len)) Xs X) (hP₁' X) (hP₂' X) φ xs).mp hX using 2
      ext q; rename_i j; refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> simp [X]
    · intro hall X
      refine (substLR_eval hlen P₁.castSucc P₂.castSucc
        (Fin.snoc (α := fun _ ↦ Set (Fin w.len)) Xs X) (hP₁' X) (hP₂' X) φ xs).mpr ?_
      convert hall {q : Fin u.len | q.cast hlen.symm ∈ X} using 2
      ext q; rename_i j; refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> simp

theorem msoPsi_eval (i : ℕ) (w : Word) :
    (msoPsi i).Sat w ↔
      ∃ x y : Fin w.len,
        (∀ z : Fin w.len, x ≤ z ∧ z ≤ y) ∧
        (∃ L : Fin (i + 1) → Set (Fin w.len), IsLevelPartition w i L ∧ UnivPair w i L x y) ∧
        ∀ P₁ P₂ : Set (Fin w.len),
          (∀ z : Fin w.len, (z ∈ P₁ ∨ z ∈ P₂) ∧ ¬ (z ∈ P₁ ∧ z ∈ P₂)) →
          ∀ y' : Fin w.len,
            (y' < y ∨ ∃ z : Fin w.len,
              (∀ a : Fin w.len, a < z →
                ((w.charAt a = .l ↔ a ∈ P₁) ∧ (w.charAt a = .r ↔ a ∈ P₂))) ∧
              z ∈ P₁ ∧ w.charAt z = .r) →
            ¬ (msoPhiPrime i (0 : Fin 2) (1 : Fin 2) (var2_1 0).castSucc (Fin.last 2)).Eval w
              (Fin.snoc (Fin.snoc Fin.elim0 P₁) P₂) ![x, y, y'] := by
  have hvec : ∀ (a₁ a₂ x : Fin w.len),
      Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a₁) a₂) x = ![a₁, a₂, x] := by
    intro a₁ a₂ x
    ext k
    refine Fin.cases rfl (fun k1 ↦ Fin.cases rfl (fun k2 ↦
      Fin.cases rfl (fun k3 ↦ k3.elim0) k2) k1) k
  simp only [MSOFormula.Sat, msoPsi, msoExFO₂_eval, MSOFormula.Eval, msoLe_eval, msoIff_eval,
    msoPhi_eval, Fin.snoc_last, Fin.snoc_castSucc, hvec, var2_1, var2_2]
  rfl

end Papers.arxiv_2202_10180
