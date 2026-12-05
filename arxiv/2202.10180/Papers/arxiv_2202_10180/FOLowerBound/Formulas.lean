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
# First-Order Formulas for the Cumulative Hierarchy and Syntactic Size Bounds

This module formalizes the recursive first-order subformulas encoding the finite cumulative
hierarchy $V_i$ over $\tau_\Sigma = \{<, P_l, P_r\}$ and proves polynomial upper bounds on their
syntactic sizes, following Section 4 (`\label{fo}`) of Lauri Hella and Miikka Vilander, *Defining
long words succinctly in FO and MSO* (`arXiv:2202.10180v1`).

## Main declarations

- `Papers.«arxiv-2202.10180».FOFormula.rename`: variable renaming on first-order formulas,
  preserving syntactic size (`FOFormula.size_rename`) and translating evaluation
  (`FOFormula.eval_rename`).
- `Papers.«arxiv-2202.10180».foSucc`: successor relation $S(x, y)$ in a finite word.
- `Papers.«arxiv-2202.10180».foCore`: shared well-bracketed core $\mathtt{core}(\overline{x},
  \theta(s, t))$.
- `Papers.«arxiv-2202.10180».foSet`, `Papers.«arxiv-2202.10180».foIn`,
  `Papers.«arxiv-2202.10180».foSim`, `Papers.«arxiv-2202.10180».foLt`,
  `Papers.«arxiv-2202.10180».foOset`, `Papers.«arxiv-2202.10180».foAdd`,
  `Papers.«arxiv-2202.10180».foUniv`, `Papers.«arxiv-2202.10180».foPsi`: recursive FO formulas
  defining valid encodings, element membership, set equality, strict linear order $\prec_i$,
  sorted encodings, element insertion, and the full universe $V_i$.
- `Papers.«arxiv-2202.10180».foUnivUnordered`, `Papers.«arxiv-2202.10180».foPsiUnordered`:
  unordered $O(i^3)$-size FO variant omitting $\mathtt{oset}_{i+1}$.
- `Papers.«arxiv-2202.10180».exists_size_foPsi_le`,
  `Papers.«arxiv-2202.10180».exists_size_foPsiUnordered_le`: polynomial syntactic size bounds
  $O(i^5)$ for $\psi_{i+1}$ and $O(i^3)$ for the unordered variant.

## Source correspondence

- `singlewords.tex` (`arXiv:2202.10180v1`):
  - Section 4 (`\label{fo}`): subformulas $S(x,y)$, $\mathtt{core}$, $\mathtt{set}_i$,
    $\in_i$, $\sim_i$, $\prec_i$, $\mathtt{oset}_i$, $\mathtt{add}_i$, $V_i(\overline{x})$,
    $\psi_i$, the unordered variant omitting $\mathtt{oset}_{i+1}$, and their polynomial size
    bounds.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_10180

/-! ### Variable Renaming on `FOFormula` -/

/-- Variable renaming along `f : Fin s → Fin t` on first-order formulas. -/
def FOFormula.rename : ∀ {s t : ℕ}, (Fin s → Fin t) → FOFormula s → FOFormula t
  | _, _, f, .eq i j => .eq (f i) (f j)
  | _, _, f, .lt i j => .lt (f i) (f j)
  | _, _, f, .predL i => .predL (f i)
  | _, _, f, .predR i => .predR (f i)
  | _, _, _, .top => .top
  | _, _, _, .bot => .bot
  | _, _, f, .not φ => .not (φ.rename f)
  | _, _, f, .and φ ψ => .and (φ.rename f) (ψ.rename f)
  | _, _, f, .or φ ψ => .or (φ.rename f) (ψ.rename f)
  | _, _, f, .imp φ ψ => .imp (φ.rename f) (ψ.rename f)
  | _, t, f, .ex φ => .ex (φ.rename (Fin.snoc (fun i ↦ (f i).castSucc) (Fin.last t)))
  | _, t, f, .all φ => .all (φ.rename (Fin.snoc (fun i ↦ (f i).castSucc) (Fin.last t)))

/-- Variable renaming preserves syntactic size exactly. -/
@[simp] theorem FOFormula.size_rename :
    ∀ {s t : ℕ} (f : Fin s → Fin t) (φ : FOFormula s), (φ.rename f).size = φ.size
  | _, _, _, .eq _ _ | _, _, _, .lt _ _ | _, _, _, .predL _ | _, _, _, .predR _
  | _, _, _, .top | _, _, _, .bot => rfl
  | _, _, f, .not φ | _, _, f, .ex φ | _, _, f, .all φ => by
    simp [rename, size, size_rename _ φ]
  | _, _, f, .and φ ψ | _, _, f, .or φ ψ | _, _, f, .imp φ ψ => by
    simp [rename, size, size_rename f φ, size_rename f ψ]

private theorem snoc_comp_lift {α : Type*} {s t : ℕ} (f : Fin s → Fin t) (xs : Fin t → α)
    (x : α) :
    Fin.snoc xs x ∘ Fin.snoc (fun i ↦ (f i).castSucc) (Fin.last t) = Fin.snoc (xs ∘ f) x := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro j
    simp

/-- Evaluating a renamed FO formula agrees with precomposing the assignment by the renaming. -/
@[simp] theorem FOFormula.eval_rename (w : Word) :
    ∀ {s t : ℕ} (f : Fin s → Fin t) (xs : Fin t → Fin w.len) (φ : FOFormula s),
      (φ.rename f).Eval w xs ↔ φ.Eval w (xs ∘ f)
  | _, _, _, _, .eq _ _ | _, _, _, _, .lt _ _ | _, _, _, _, .predL _ | _, _, _, _, .predR _
  | _, _, _, _, .top | _, _, _, _, .bot => Iff.rfl
  | _, _, f, xs, .not φ => not_congr (FOFormula.eval_rename w f xs φ)
  | _, _, f, xs, .and φ ψ =>
    and_congr (FOFormula.eval_rename w f xs φ) (FOFormula.eval_rename w f xs ψ)
  | _, _, f, xs, .or φ ψ =>
    or_congr (FOFormula.eval_rename w f xs φ) (FOFormula.eval_rename w f xs ψ)
  | _, _, f, xs, .imp φ ψ =>
    imp_congr (FOFormula.eval_rename w f xs φ) (FOFormula.eval_rename w f xs ψ)
  | _, _, f, xs, .ex φ =>
    exists_congr fun x ↦ by
      rw [FOFormula.eval_rename w _ (Fin.snoc xs x) φ, snoc_comp_lift]
  | _, _, f, xs, .all φ =>
    forall_congr' fun x ↦ by
      rw [FOFormula.eval_rename w _ (Fin.snoc xs x) φ, snoc_comp_lift]

/-- Renaming map embedding `Fin 2` into `Fin t` by sending `0 ↦ u` and `1 ↦ v`. -/
def pairVars {t : ℕ} (u v : Fin t) : Fin 2 → Fin t :=
  Fin.snoc (Fin.snoc Fin.elim0 u) v

/-- Renaming map embedding `Fin 4` into `Fin t` by sending `(0, 1, 2, 3) ↦ (u₁, u₂, v₁, v₂)`. -/
def quadVars {t : ℕ} (u₁ u₂ v₁ v₂ : Fin t) : Fin 4 → Fin t :=
  Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 u₁) u₂) v₁) v₂

/-- Renaming map embedding `Fin 6` into `Fin t` by sending
`(0, 1, 2, 3, 4, 5) ↦ (u₁, u₂, v₁, v₂, w₁, w₂)`. -/
def hexVars {t : ℕ} (u₁ u₂ v₁ v₂ w₁ w₂ : Fin t) : Fin 6 → Fin t :=
  Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 u₁) u₂) v₁) v₂) w₁) w₂

@[simp] theorem comp_pairVars {α : Type*} {t : ℕ} (xs : Fin t → α) (u v : Fin t) :
    xs ∘ pairVars u v = Fin.snoc (Fin.snoc Fin.elim0 (xs u)) (xs v) := by
  ext ⟨i, hi⟩
  rcases i with _ | _ | _ <;> rfl

@[simp] theorem comp_quadVars {α : Type*} {t : ℕ} (xs : Fin t → α) (u₁ u₂ v₁ v₂ : Fin t) :
    xs ∘ quadVars u₁ u₂ v₁ v₂ =
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 (xs u₁)) (xs u₂)) (xs v₁)) (xs v₂) := by
  ext ⟨i, hi⟩
  rcases i with _ | _ | _ | _ | _ <;> rfl

@[simp] theorem comp_hexVars {α : Type*} {t : ℕ} (xs : Fin t → α)
    (u₁ u₂ v₁ v₂ w₁ w₂ : Fin t) :
    xs ∘ hexVars u₁ u₂ v₁ v₂ w₁ w₂ =
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0
        (xs u₁)) (xs u₂)) (xs v₁)) (xs v₂)) (xs w₁)) (xs w₂) := by
  ext ⟨i, hi⟩
  rcases i with _ | _ | _ | _ | _ | _ | _ <;> rfl

/-- Bind two arguments `(s, t)` into the top two slots of a formula `θ : FOFormula (s + 2)` inside
a context of `r` variables (`s + 2 ≤ r`). -/
def substTop2 {s r : ℕ} (hsr : s + 2 ≤ r) (u v : Fin r) : Fin (s + 2) → Fin r :=
  Fin.snoc (Fin.snoc (fun i : Fin s ↦ ⟨i.val, by omega⟩) u) v

@[simp] theorem comp_substTop2_four {α : Type*} {s : ℕ} (xs : Fin s → α) (y z a b : α)
    (u v : Fin (s + 4)) :
    let env := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs y) z) a) b
    env ∘ substTop2 (by omega) u v =
      (Fin.snoc (Fin.snoc xs (env u)) (env v) : Fin (s + 2) → α) := by
  intro env
  ext i
  refine Fin.lastCases ?_ (fun j ↦ Fin.lastCases ?_ ?_ j) i
  · simp [substTop2]
  · simp [substTop2]
  · intro k
    simp only [Function.comp_apply, substTop2, Fin.snoc_castSucc]
    have hidx : (⟨k.val, by omega⟩ : Fin (s + 4)) = k.castSucc.castSucc.castSucc.castSucc :=
      Fin.ext rfl
    rw [hidx]
    simp [env]

/-! ### Recursive FO Formulas for the Cumulative Hierarchy (Section 4) -/

/-- Successor formula $S(x, y) := x < y \land \neg \exists z (x < z \land z < y)$ (Section 4). -/
def foSucc {s : ℕ} (x y : Fin s) : FOFormula s :=
  FOFormula.and (FOFormula.lt x y)
    (FOFormula.not (FOFormula.ex
      (FOFormula.and (FOFormula.lt x.castSucc (Fin.last s))
        (FOFormula.lt (Fin.last s) y.castSucc))))

/-- Syntactic size of `foSucc x y` is `7`. -/
@[simp] theorem size_foSucc {s : ℕ} (x y : Fin s) : (foSucc x y).size = 7 := by
  simp [foSucc, FOFormula.size]

/-- Semantics of `foSucc x y`: `xs y` is the immediate successor of `xs x`. -/
theorem eval_foSucc (w : Word) {s : ℕ} (xs : Fin s → Fin w.len) (x y : Fin s) :
    (foSucc x y).Eval w xs ↔ (xs y).val = (xs x).val + 1 := by
  simp only [foSucc, FOFormula.Eval, Fin.snoc_castSucc, Fin.snoc_last]
  constructor
  · rintro ⟨hlt, hno⟩
    by_contra hne
    have hlt' : (xs x).val < (xs y).val := hlt
    have hy' : (xs y).val < w.len := (xs y).isLt
    exact hno ⟨⟨(xs x).val + 1, by omega⟩, by change (xs x).val < (xs x).val + 1; omega,
      by change (xs x).val + 1 < (xs y).val; omega⟩
  · intro heq
    refine ⟨by change (xs x).val < (xs y).val; omega, ?_⟩
    rintro ⟨z, hxz, hzy⟩
    have h1 : (xs x).val < z.val := hxz
    have h2 : z.val < (xs y).val := hzy
    omega

/-- Common core formula $\mathtt{core}(\overline{x}, \theta(s, t))$ ensuring $x_1 < x_2$,
$P_l(x_1)$, $P_r(x_2)$, and every interior position $y \in (x_1, x_2)$ pairs with some
$z \in (x_1, x_2) \setminus \{y\}$ so that $\theta(\min(y, z), \max(y, z))$ holds (Section 4). -/
def foCore {s : ℕ} (x₁ x₂ : Fin s) (θ : FOFormula (s + 2)) : FOFormula s :=
  let y₁ : Fin (s + 1) := Fin.last s
  let x₁₁ : Fin (s + 1) := x₁.castSucc
  let x₂₁ : Fin (s + 1) := x₂.castSucc
  let y₂ : Fin (s + 2) := (Fin.last s).castSucc
  let z₂ : Fin (s + 2) := Fin.last (s + 1)
  let x₁₂ : Fin (s + 2) := x₁.castSucc.castSucc
  let x₂₂ : Fin (s + 2) := x₂.castSucc.castSucc
  let y₄ : Fin (s + 4) := (Fin.last s).castSucc.castSucc.castSucc
  let z₄ : Fin (s + 4) := (Fin.last (s + 1)).castSucc.castSucc
  let s₄ : Fin (s + 4) := (Fin.last (s + 2)).castSucc
  let t₄ : Fin (s + 4) := Fin.last (s + 3)
  let θ₄ : FOFormula (s + 4) := θ.rename (substTop2 (by omega) s₄ t₄)
  FOFormula.and
    (FOFormula.and (FOFormula.lt x₁ x₂)
      (FOFormula.and (FOFormula.predL x₁) (FOFormula.predR x₂)))
    (FOFormula.all (FOFormula.imp
      (FOFormula.and (FOFormula.lt x₁₁ y₁) (FOFormula.lt y₁ x₂₁))
      (FOFormula.ex (FOFormula.and
        (FOFormula.and (FOFormula.lt x₁₂ z₂) (FOFormula.lt z₂ x₂₂))
        (FOFormula.and (FOFormula.not (FOFormula.eq y₂ z₂))
          (FOFormula.ex (FOFormula.ex (FOFormula.and
            (FOFormula.and
              (FOFormula.imp (FOFormula.lt y₄ z₄)
                (FOFormula.and (FOFormula.eq s₄ y₄) (FOFormula.eq t₄ z₄)))
              (FOFormula.imp (FOFormula.lt z₄ y₄)
                (FOFormula.and (FOFormula.eq s₄ z₄) (FOFormula.eq t₄ y₄))))
            θ₄))))))))

/-- Syntactic size of `foCore x₁ x₂ θ` is `θ.size + 33`. -/
@[simp] theorem size_foCore {s : ℕ} (x₁ x₂ : Fin s) (θ : FOFormula (s + 2)) :
    (foCore x₁ x₂ θ).size = θ.size + 33 := by
  dsimp only [foCore]
  simp only [FOFormula.size, FOFormula.size_rename]
  ring

/-- Semantics of `foCore x₁ x₂ θ`. -/
theorem eval_foCore (w : Word) {s : ℕ} (xs : Fin s → Fin w.len) (x₁ x₂ : Fin s)
    (θ : FOFormula (s + 2)) :
    (foCore x₁ x₂ θ).Eval w xs ↔
      xs x₁ < xs x₂ ∧ w.charAt (xs x₁) = .l ∧ w.charAt (xs x₂) = .r ∧
        ∀ y : Fin w.len, xs x₁ < y → y < xs x₂ →
          ∃ z : Fin w.len, xs x₁ < z ∧ z < xs x₂ ∧ y ≠ z ∧
            ((y < z ∧ θ.Eval w (Fin.snoc (Fin.snoc xs y) z)) ∨
              (z < y ∧ θ.Eval w (Fin.snoc (Fin.snoc xs z) y))) := by
  simp only [foCore, FOFormula.Eval, FOFormula.eval_rename, comp_substTop2_four,
    Fin.snoc_castSucc, Fin.snoc_last, and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  refine forall_congr' fun y ↦ ⟨fun h hy1 hy2 ↦ ?_, fun h ⟨hy1, hy2⟩ ↦ ?_⟩
  · obtain ⟨z, hz1, hz2, hyz, s', t', himp1, himp2, hθ⟩ := h ⟨hy1, hy2⟩
    refine ⟨z, hz1, hz2, hyz, ?_⟩
    rcases lt_trichotomy y z with hlt | rfl | hgt
    · obtain ⟨rfl, rfl⟩ := himp1 hlt
      exact Or.inl ⟨hlt, hθ⟩
    · exact absurd rfl hyz
    · obtain ⟨rfl, rfl⟩ := himp2 hgt
      exact Or.inr ⟨hgt, hθ⟩
  · obtain ⟨z, hz1, hz2, hyz, hcase⟩ := h hy1 hy2
    refine ⟨z, hz1, hz2, hyz, ?_⟩
    rcases hcase with ⟨hlt, hθ⟩ | ⟨hgt, hθ⟩
    · exact ⟨y, z, fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ absurd h (lt_asymm hlt), hθ⟩
    · exact ⟨z, y, fun h ↦ absurd h (lt_asymm hgt), fun _ ↦ ⟨rfl, rfl⟩, hθ⟩

/-- Formula $\mathtt{set}_i(\overline{x})$ stating that $\overline{x} = (x_1, x_2)$ encodes a
set in $V_i$, possibly with duplicates (Section 4). -/
def foSet : ℕ → ∀ {s : ℕ}, Fin s → Fin s → FOFormula s
  | 0, _, x₁, x₂ => ((FOFormula.predL x₁).and (.predR x₂)).and (foSucc x₁ x₂)
  | i + 1, s, x₁, x₂ => foCore x₁ x₂ (foSet i (Fin.last s).castSucc (Fin.last (s + 1)))

@[simp] theorem foSet_zero {s : ℕ} (x₁ x₂ : Fin s) :
    foSet 0 x₁ x₂ = ((FOFormula.predL x₁).and (.predR x₂)).and (foSucc x₁ x₂) := rfl

@[simp] theorem foSet_succ (i : ℕ) {s : ℕ} (x₁ x₂ : Fin s) :
    foSet (i + 1) x₁ x₂ = foCore x₁ x₂ (foSet i (Fin.last s).castSucc (Fin.last (s + 1))) := rfl

/-- Exact syntactic size of `foSet i x₁ x₂` is `33 * i + 11`. -/
theorem size_foSet_eq : ∀ (i : ℕ) {s : ℕ} (x₁ x₂ : Fin s), (foSet i x₁ x₂).size = 33 * i + 11
  | 0, _, _, _ => by simp [foSet_zero, FOFormula.size]
  | i + 1, _, _, _ => by
    rw [foSet_succ, size_foCore, size_foSet_eq i]
    omega

/-- Linear syntactic size bound `size (foSet i x₁ x₂) ≤ 33 * (i + 1)`. -/
theorem size_foSet (i : ℕ) {s : ℕ} (x₁ x₂ : Fin s) : (foSet i x₁ x₂).size ≤ 33 * (i + 1) := by
  rw [size_foSet_eq]; omega

/-- Formula $\overline{x} \in_i \overline{y}$ stating that $\overline{x}$ is a top-level set
element of $\overline{y}$ (Section 4). -/
def foIn (i : ℕ) {s : ℕ} (x₁ x₂ y₁ y₂ : Fin s) : FOFormula s :=
  let z₁ : Fin (s + 2) := (Fin.last s).castSucc
  let z₂ : Fin (s + 2) := Fin.last (s + 1)
  let x₁₂ : Fin (s + 2) := x₁.castSucc.castSucc
  let x₂₂ : Fin (s + 2) := x₂.castSucc.castSucc
  let y₁₂ : Fin (s + 2) := y₁.castSucc.castSucc
  let y₂₂ : Fin (s + 2) := y₂.castSucc.castSucc
  let setZ : FOFormula (s + 2) :=
    (foSet i ⟨0, Nat.zero_lt_two⟩ ⟨1, Nat.one_lt_two⟩).rename (pairVars z₁ z₂)
  FOFormula.and
    (FOFormula.and (FOFormula.lt y₁ x₁)
      (FOFormula.and (FOFormula.lt x₁ x₂) (FOFormula.lt x₂ y₂)))
    (FOFormula.not (FOFormula.ex (FOFormula.ex (FOFormula.and setZ
      (FOFormula.and (FOFormula.lt y₁₂ z₁)
        (FOFormula.and (FOFormula.lt z₁ x₁₂)
          (FOFormula.and (FOFormula.lt x₂₂ z₂) (FOFormula.lt z₂ y₂₂))))))))

/-- Exact syntactic size of `foIn i x₁ x₂ y₁ y₂` is `33 * i + 28`. -/
theorem size_foIn_eq (i : ℕ) {s : ℕ} (x₁ x₂ y₁ y₂ : Fin s) :
    (foIn i x₁ x₂ y₁ y₂).size = 33 * i + 28 := by
  dsimp only [foIn]
  simp only [FOFormula.size, FOFormula.size_rename, size_foSet_eq]
  ring

/-- Linear syntactic size bound `size (foIn i x₁ x₂ y₁ y₂) ≤ 33 * (i + 1)`. -/
theorem size_foIn (i : ℕ) {s : ℕ} (x₁ x₂ y₁ y₂ : Fin s) :
    (foIn i x₁ x₂ y₁ y₂).size ≤ 33 * (i + 1) := by
  rw [size_foIn_eq]; omega

/-- Formula $\overline{x} \sim_i \overline{y}$ stating that $\overline{x}$ and $\overline{y}$
encode the same set in $V_i$ (Section 4). -/
def foSim : ℕ → ∀ {s : ℕ}, Fin s → Fin s → Fin s → Fin s → FOFormula s
  | 0, _, _, _, _, _ => .top
  | i + 1, s, x₁, x₂, y₁, y₂ =>
    let a₁ : Fin (s + 2) := (Fin.last s).castSucc
    let a₂ : Fin (s + 2) := Fin.last (s + 1)
    let a₁₄ : Fin (s + 4) := (Fin.last s).castSucc.castSucc.castSucc
    let a₂₄ : Fin (s + 4) := (Fin.last (s + 1)).castSucc.castSucc
    let b₁₄ : Fin (s + 4) := (Fin.last (s + 2)).castSucc
    let b₂₄ : Fin (s + 4) := Fin.last (s + 3)
    let x₁₄ : Fin (s + 4) := x₁.castSucc.castSucc.castSucc.castSucc
    let x₂₄ : Fin (s + 4) := x₂.castSucc.castSucc.castSucc.castSucc
    let y₁₄ : Fin (s + 4) := y₁.castSucc.castSucc.castSucc.castSucc
    let y₂₄ : Fin (s + 4) := y₂.castSucc.castSucc.castSucc.castSucc
    let simAB : FOFormula (s + 4) :=
      (foSim i ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩).rename
        (quadVars a₁₄ a₂₄ b₁₄ b₂₄)
    .all (.all ((foSet i a₁ a₂).imp
      (.ex (.ex ((foSet i b₁₄ b₂₄).and
        (((foIn i a₁₄ a₂₄ x₁₄ x₂₄).imp (foIn i b₁₄ b₂₄ y₁₄ y₂₄)).and
          (((foIn i a₁₄ a₂₄ y₁₄ y₂₄).imp (foIn i b₁₄ b₂₄ x₁₄ x₂₄)).and simAB)))))))

@[simp] theorem foSim_zero {s : ℕ} (x₁ x₂ y₁ y₂ : Fin s) :
    foSim 0 x₁ x₂ y₁ y₂ = .top := rfl

@[simp] theorem foSim_succ (i : ℕ) {s : ℕ} (x₁ x₂ y₁ y₂ : Fin s) :
    foSim (i + 1) x₁ x₂ y₁ y₂ =
      let a₁ : Fin (s + 2) := (Fin.last s).castSucc
      let a₂ : Fin (s + 2) := Fin.last (s + 1)
      let a₁₄ : Fin (s + 4) := (Fin.last s).castSucc.castSucc.castSucc
      let a₂₄ : Fin (s + 4) := (Fin.last (s + 1)).castSucc.castSucc
      let b₁₄ : Fin (s + 4) := (Fin.last (s + 2)).castSucc
      let b₂₄ : Fin (s + 4) := Fin.last (s + 3)
      let x₁₄ : Fin (s + 4) := x₁.castSucc.castSucc.castSucc.castSucc
      let x₂₄ : Fin (s + 4) := x₂.castSucc.castSucc.castSucc.castSucc
      let y₁₄ : Fin (s + 4) := y₁.castSucc.castSucc.castSucc.castSucc
      let y₂₄ : Fin (s + 4) := y₂.castSucc.castSucc.castSucc.castSucc
      let simAB : FOFormula (s + 4) :=
        (foSim i ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩).rename
          (quadVars a₁₄ a₂₄ b₁₄ b₂₄)
      .all (.all ((foSet i a₁ a₂).imp
        (.ex (.ex ((foSet i b₁₄ b₂₄).and
          (((foIn i a₁₄ a₂₄ x₁₄ x₂₄).imp (foIn i b₁₄ b₂₄ y₁₄ y₂₄)).and
            (((foIn i a₁₄ a₂₄ y₁₄ y₂₄).imp (foIn i b₁₄ b₂₄ x₁₄ x₂₄)).and simAB))))))) := rfl

/-- Exact syntactic size of `foSim i x₁ x₂ y₁ y₂` is independent of `s` and the variables. -/
theorem size_foSim_eq : ∀ (i : ℕ) {s : ℕ} (x₁ x₂ y₁ y₂ : Fin s),
    (foSim i x₁ x₂ y₁ y₂).size = (foSim i (s := 4) ⟨0, by omega⟩ ⟨1, by omega⟩
      ⟨2, by omega⟩ ⟨3, by omega⟩).size
  | 0, _, _, _, _, _ => rfl
  | i + 1, _, _, _, _, _ => by
    simp only [foSim_succ, FOFormula.size, FOFormula.size_rename, size_foSet_eq, size_foIn_eq]

/-- Quadratic syntactic size bound `size (foSim i x₁ x₂ y₁ y₂) ≤ 200 * (i + 1) ^ 2`. -/
theorem size_foSim : ∀ (i : ℕ) {s : ℕ} (x₁ x₂ y₁ y₂ : Fin s),
    (foSim i x₁ x₂ y₁ y₂).size ≤ 200 * (i + 1) ^ 2
  | 0, _, _, _, _, _ => by simp [foSim_zero, FOFormula.size]
  | i + 1, _, _, _, _, _ => by
    have ih := size_foSim i (s := 4) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
    simp only [foSim_succ, FOFormula.size, FOFormula.size_rename, size_foSet_eq, size_foIn_eq]
    nlinarith

/-- Formula $\overline{x} \prec_i \overline{y}$ stating that the $\prec_{i-1}$-greatest element
of the symmetric difference of $\overline{x}$ and $\overline{y}$ belongs to $\overline{y}$
(Section 4). -/
def foLt : ℕ → ∀ {s : ℕ}, Fin s → Fin s → Fin s → Fin s → FOFormula s
  | 0, _, _, _, _, _ => .bot
  | i + 1, s, x₁, x₂, y₁, y₂ =>
    let z₁₂ : Fin (s + 2) := (Fin.last s).castSucc
    let z₂₂ : Fin (s + 2) := Fin.last (s + 1)
    let y₁₂ : Fin (s + 2) := y₁.castSucc.castSucc
    let y₂₂ : Fin (s + 2) := y₂.castSucc.castSucc
    let z₁₄ : Fin (s + 4) := (Fin.last s).castSucc.castSucc.castSucc
    let z₂₄ : Fin (s + 4) := (Fin.last (s + 1)).castSucc.castSucc
    let a₁₄ : Fin (s + 4) := (Fin.last (s + 2)).castSucc
    let a₂₄ : Fin (s + 4) := Fin.last (s + 3)
    let x₁₄ : Fin (s + 4) := x₁.castSucc.castSucc.castSucc.castSucc
    let x₂₄ : Fin (s + 4) := x₂.castSucc.castSucc.castSucc.castSucc
    let a₁₆ : Fin (s + 6) := (Fin.last (s + 2)).castSucc.castSucc.castSucc
    let a₂₆ : Fin (s + 6) := (Fin.last (s + 3)).castSucc.castSucc
    let b₁₆ : Fin (s + 6) := (Fin.last (s + 4)).castSucc
    let b₂₆ : Fin (s + 6) := Fin.last (s + 5)
    let y₁₆ : Fin (s + 6) := y₁.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
    let y₂₆ : Fin (s + 6) := y₂.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
    let simAZ : FOFormula (s + 4) :=
      (foSim i ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩).rename
        (quadVars a₁₄ a₂₄ z₁₄ z₂₄)
    let simAB : FOFormula (s + 6) :=
      (foSim i ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩).rename
        (quadVars a₁₆ a₂₆ b₁₆ b₂₆)
    let ltAZ : FOFormula (s + 4) :=
      (foLt i ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩).rename
        (quadVars a₁₄ a₂₄ z₁₄ z₂₄)
    .ex (.ex ((foSet i z₁₂ z₂₂).and ((foIn i z₁₂ z₂₂ y₁₂ y₂₂).and
      (.all (.all (((foSet i a₁₄ a₂₄).and (foIn i a₁₄ a₂₄ x₁₄ x₂₄)).imp
        ((FOFormula.not simAZ).and
          ((FOFormula.all (.all (((foSet i b₁₆ b₂₆).and (foIn i b₁₆ b₂₆ y₁₆ y₂₆)).imp
            (FOFormula.not simAB)))).imp ltAZ))))))))

@[simp] theorem foLt_zero {s : ℕ} (x₁ x₂ y₁ y₂ : Fin s) :
    foLt 0 x₁ x₂ y₁ y₂ = .bot := rfl

@[simp] theorem foLt_succ (i : ℕ) {s : ℕ} (x₁ x₂ y₁ y₂ : Fin s) :
    foLt (i + 1) x₁ x₂ y₁ y₂ =
      let z₁₂ : Fin (s + 2) := (Fin.last s).castSucc
      let z₂₂ : Fin (s + 2) := Fin.last (s + 1)
      let y₁₂ : Fin (s + 2) := y₁.castSucc.castSucc
      let y₂₂ : Fin (s + 2) := y₂.castSucc.castSucc
      let z₁₄ : Fin (s + 4) := (Fin.last s).castSucc.castSucc.castSucc
      let z₂₄ : Fin (s + 4) := (Fin.last (s + 1)).castSucc.castSucc
      let a₁₄ : Fin (s + 4) := (Fin.last (s + 2)).castSucc
      let a₂₄ : Fin (s + 4) := Fin.last (s + 3)
      let x₁₄ : Fin (s + 4) := x₁.castSucc.castSucc.castSucc.castSucc
      let x₂₄ : Fin (s + 4) := x₂.castSucc.castSucc.castSucc.castSucc
      let a₁₆ : Fin (s + 6) := (Fin.last (s + 2)).castSucc.castSucc.castSucc
      let a₂₆ : Fin (s + 6) := (Fin.last (s + 3)).castSucc.castSucc
      let b₁₆ : Fin (s + 6) := (Fin.last (s + 4)).castSucc
      let b₂₆ : Fin (s + 6) := Fin.last (s + 5)
      let y₁₆ : Fin (s + 6) := y₁.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
      let y₂₆ : Fin (s + 6) := y₂.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
      let simAZ : FOFormula (s + 4) :=
        (foSim i ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩).rename
          (quadVars a₁₄ a₂₄ z₁₄ z₂₄)
      let simAB : FOFormula (s + 6) :=
        (foSim i ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩).rename
          (quadVars a₁₆ a₂₆ b₁₆ b₂₆)
      let ltAZ : FOFormula (s + 4) :=
        (foLt i ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩).rename
          (quadVars a₁₄ a₂₄ z₁₄ z₂₄)
      .ex (.ex ((foSet i z₁₂ z₂₂).and ((foIn i z₁₂ z₂₂ y₁₂ y₂₂).and
        (.all (.all (((foSet i a₁₄ a₂₄).and (foIn i a₁₄ a₂₄ x₁₄ x₂₄)).imp
          ((FOFormula.not simAZ).and
            ((FOFormula.all (.all (((foSet i b₁₆ b₂₆).and (foIn i b₁₆ b₂₆ y₁₆ y₂₆)).imp
              (FOFormula.not simAB)))).imp ltAZ)))))))) := rfl

/-- Exact syntactic size of `foLt i x₁ x₂ y₁ y₂` is independent of `s` and the variables. -/
theorem size_foLt_eq : ∀ (i : ℕ) {s : ℕ} (x₁ x₂ y₁ y₂ : Fin s),
    (foLt i x₁ x₂ y₁ y₂).size = (foLt i (s := 4) ⟨0, by omega⟩ ⟨1, by omega⟩
      ⟨2, by omega⟩ ⟨3, by omega⟩).size
  | 0, _, _, _, _, _ => rfl
  | i + 1, _, _, _, _, _ => by
    simp only [foLt_succ, FOFormula.size, FOFormula.size_rename, size_foSet_eq, size_foIn_eq]

/-- Cubic syntactic size bound `size (foLt i x₁ x₂ y₁ y₂) ≤ 500 * (i + 1) ^ 3`. -/
theorem size_foLt : ∀ (i : ℕ) {s : ℕ} (x₁ x₂ y₁ y₂ : Fin s),
    (foLt i x₁ x₂ y₁ y₂).size ≤ 500 * (i + 1) ^ 3
  | 0, _, _, _, _, _ => by simp [foLt_zero, FOFormula.size]
  | i + 1, _, _, _, _, _ => by
    have ih := size_foLt i (s := 4) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
    have hsim := size_foSim i (s := 4) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
    simp only [foLt_succ, FOFormula.size, FOFormula.size_rename, size_foSet_eq, size_foIn_eq]
    nlinarith

/-- Formula $\mathtt{oset}_i(\overline{x})$ stating that $\overline{x}$ is the canonical
duplicate-free, $\prec_i$-sorted encoding of a set in $V_i$ (Section 4). -/
def foOset : ℕ → ∀ {s : ℕ}, Fin s → Fin s → FOFormula s
  | 0, _, x₁, x₂ => ((FOFormula.predL x₁).and (.predR x₂)).and (foSucc x₁ x₂)
  | i + 1, s, x₁, x₂ =>
    let a₁ : Fin (s + 4) := (Fin.last s).castSucc.castSucc.castSucc
    let a₂ : Fin (s + 4) := (Fin.last (s + 1)).castSucc.castSucc
    let b₁ : Fin (s + 4) := (Fin.last (s + 2)).castSucc
    let b₂ : Fin (s + 4) := Fin.last (s + 3)
    let x₁₄ : Fin (s + 4) := x₁.castSucc.castSucc.castSucc.castSucc
    let x₂₄ : Fin (s + 4) := x₂.castSucc.castSucc.castSucc.castSucc
    let ltAB : FOFormula (s + 4) :=
      (foLt i ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩).rename
        (quadVars a₁ a₂ b₁ b₂)
    (foCore x₁ x₂ (foOset i (Fin.last s).castSucc (Fin.last (s + 1)))).and
      (.all (.all (.all (.all
        ((((foSet i a₁ a₂).and (foSet i b₁ b₂)).and
          (((foIn i a₁ a₂ x₁₄ x₂₄).and (foIn i b₁ b₂ x₁₄ x₂₄)).and (.lt a₁ b₁))).imp
          ltAB)))))

@[simp] theorem foOset_zero {s : ℕ} (x₁ x₂ : Fin s) :
    foOset 0 x₁ x₂ = ((FOFormula.predL x₁).and (.predR x₂)).and (foSucc x₁ x₂) := rfl

@[simp] theorem foOset_succ (i : ℕ) {s : ℕ} (x₁ x₂ : Fin s) :
    foOset (i + 1) x₁ x₂ =
      let a₁ : Fin (s + 4) := (Fin.last s).castSucc.castSucc.castSucc
      let a₂ : Fin (s + 4) := (Fin.last (s + 1)).castSucc.castSucc
      let b₁ : Fin (s + 4) := (Fin.last (s + 2)).castSucc
      let b₂ : Fin (s + 4) := Fin.last (s + 3)
      let x₁₄ : Fin (s + 4) := x₁.castSucc.castSucc.castSucc.castSucc
      let x₂₄ : Fin (s + 4) := x₂.castSucc.castSucc.castSucc.castSucc
      let ltAB : FOFormula (s + 4) :=
        (foLt i ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩).rename
          (quadVars a₁ a₂ b₁ b₂)
      (foCore x₁ x₂ (foOset i (Fin.last s).castSucc (Fin.last (s + 1)))).and
        (.all (.all (.all (.all
          ((((foSet i a₁ a₂).and (foSet i b₁ b₂)).and
            (((foIn i a₁ a₂ x₁₄ x₂₄).and (foIn i b₁ b₂ x₁₄ x₂₄)).and (.lt a₁ b₁))).imp
            ltAB))))) := rfl

/-- Exact syntactic size of `foOset i x₁ x₂` is independent of `s` and the variables. -/
theorem size_foOset_eq : ∀ (i : ℕ) {s : ℕ} (x₁ x₂ : Fin s),
    (foOset i x₁ x₂).size = (foOset i (s := 2) ⟨0, by omega⟩ ⟨1, by omega⟩).size
  | 0, _, _, _ => by simp [foOset_zero, FOFormula.size]
  | i + 1, _, _, _ => by
    simp only [foOset_succ, FOFormula.size, FOFormula.size_rename, size_foCore,
      size_foSet_eq, size_foIn_eq]
    congr 1
    simp only [size_foOset_eq i]

/-- Quartic syntactic size bound `size (foOset i x₁ x₂) ≤ 600 * (i + 1) ^ 4`. -/
theorem size_foOset : ∀ (i : ℕ) {s : ℕ} (x₁ x₂ : Fin s),
    (foOset i x₁ x₂).size ≤ 600 * (i + 1) ^ 4
  | 0, _, _, _ => by simp [foOset_zero, FOFormula.size]
  | i + 1, _, _, _ => by
    have ih := size_foOset i (s := 2) ⟨0, by omega⟩ ⟨1, by omega⟩
    have hlt := size_foLt i (s := 4) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
    simp only [foOset_succ, FOFormula.size, FOFormula.size_rename, size_foCore,
      size_foSet_eq, size_foIn_eq]
    rw [size_foOset_eq i]
    nlinarith

/-- Formula $\mathtt{add}_i(\overline{x}, \overline{y}, \overline{z})$ stating that
$\overline{x} = \overline{y} \cup \{\overline{z}\}$ for sets in $V_i$ (Section 4). -/
def foAdd : ℕ → ∀ {s : ℕ}, Fin s → Fin s → Fin s → Fin s → Fin s → Fin s → FOFormula s
  | 0, _, _, _, _, _, _, _ => .bot
  | i + 1, s, x₁, x₂, y₁, y₂, z₁, z₂ =>
    let a₁₂ : Fin (s + 2) := (Fin.last s).castSucc
    let a₂₂ : Fin (s + 2) := Fin.last (s + 1)
    let y₁₂ : Fin (s + 2) := y₁.castSucc.castSucc
    let y₂₂ : Fin (s + 2) := y₂.castSucc.castSucc
    let a₁₄ : Fin (s + 4) := (Fin.last s).castSucc.castSucc.castSucc
    let a₂₄ : Fin (s + 4) := (Fin.last (s + 1)).castSucc.castSucc
    let b₁₄ : Fin (s + 4) := (Fin.last (s + 2)).castSucc
    let b₂₄ : Fin (s + 4) := Fin.last (s + 3)
    let x₁₄ : Fin (s + 4) := x₁.castSucc.castSucc.castSucc.castSucc
    let x₂₄ : Fin (s + 4) := x₂.castSucc.castSucc.castSucc.castSucc
    let c₁₂ : Fin (s + 2) := (Fin.last s).castSucc
    let c₂₂ : Fin (s + 2) := Fin.last (s + 1)
    let x₁₂ : Fin (s + 2) := x₁.castSucc.castSucc
    let x₂₂ : Fin (s + 2) := x₂.castSucc.castSucc
    let z₁₂ : Fin (s + 2) := z₁.castSucc.castSucc
    let z₂₂ : Fin (s + 2) := z₂.castSucc.castSucc
    let c₁₄ : Fin (s + 4) := (Fin.last s).castSucc.castSucc.castSucc
    let d₁₄ : Fin (s + 4) := (Fin.last (s + 2)).castSucc
    let d₂₄ : Fin (s + 4) := Fin.last (s + 3)
    let d₁₆ : Fin (s + 6) := (Fin.last (s + 2)).castSucc.castSucc.castSucc
    let d₂₆ : Fin (s + 6) := (Fin.last (s + 3)).castSucc.castSucc
    let e₁₆ : Fin (s + 6) := (Fin.last (s + 4)).castSucc
    let e₂₆ : Fin (s + 6) := Fin.last (s + 5)
    let y₁₆ : Fin (s + 6) := y₁.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
    let y₂₆ : Fin (s + 6) := y₂.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
    let simAB : FOFormula (s + 4) :=
      (foSim i ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩).rename
        (quadVars a₁₄ a₂₄ b₁₄ b₂₄)
    let simCZ : FOFormula (s + 2) :=
      (foSim i ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩).rename
        (quadVars c₁₂ c₂₂ z₁₂ z₂₂)
    let simED : FOFormula (s + 6) :=
      (foSim i ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩).rename
        (quadVars e₁₆ e₂₆ d₁₆ d₂₆)
    (FOFormula.all (.all (((foSet i a₁₂ a₂₂).and (foIn i a₁₂ a₂₂ y₁₂ y₂₂)).imp
      (.ex (.ex ((foSet i b₁₄ b₂₄).and ((foIn i b₁₄ b₂₄ x₁₄ x₂₄).and simAB))))))).and
      (.ex (.ex ((foSet i c₁₂ c₂₂).and ((foIn i c₁₂ c₂₂ x₁₂ x₂₂).and (simCZ.and
        (.all (.all ((((foSet i d₁₄ d₂₄).and (foIn i d₁₄ d₂₄ x₁₄ x₂₄)).and
          (.not (.eq d₁₄ c₁₄))).imp
          (.ex (.ex ((foSet i e₁₆ e₂₆).and ((foIn i e₁₆ e₂₆ y₁₆ y₂₆).and simED))))))))))))

@[simp] theorem foAdd_zero {s : ℕ} (x₁ x₂ y₁ y₂ z₁ z₂ : Fin s) :
    foAdd 0 x₁ x₂ y₁ y₂ z₁ z₂ = .bot := rfl

@[simp] theorem foAdd_succ (i : ℕ) {s : ℕ} (x₁ x₂ y₁ y₂ z₁ z₂ : Fin s) :
    foAdd (i + 1) x₁ x₂ y₁ y₂ z₁ z₂ =
      let a₁₂ : Fin (s + 2) := (Fin.last s).castSucc
      let a₂₂ : Fin (s + 2) := Fin.last (s + 1)
      let y₁₂ : Fin (s + 2) := y₁.castSucc.castSucc
      let y₂₂ : Fin (s + 2) := y₂.castSucc.castSucc
      let a₁₄ : Fin (s + 4) := (Fin.last s).castSucc.castSucc.castSucc
      let a₂₄ : Fin (s + 4) := (Fin.last (s + 1)).castSucc.castSucc
      let b₁₄ : Fin (s + 4) := (Fin.last (s + 2)).castSucc
      let b₂₄ : Fin (s + 4) := Fin.last (s + 3)
      let x₁₄ : Fin (s + 4) := x₁.castSucc.castSucc.castSucc.castSucc
      let x₂₄ : Fin (s + 4) := x₂.castSucc.castSucc.castSucc.castSucc
      let c₁₂ : Fin (s + 2) := (Fin.last s).castSucc
      let c₂₂ : Fin (s + 2) := Fin.last (s + 1)
      let x₁₂ : Fin (s + 2) := x₁.castSucc.castSucc
      let x₂₂ : Fin (s + 2) := x₂.castSucc.castSucc
      let z₁₂ : Fin (s + 2) := z₁.castSucc.castSucc
      let z₂₂ : Fin (s + 2) := z₂.castSucc.castSucc
      let c₁₄ : Fin (s + 4) := (Fin.last s).castSucc.castSucc.castSucc
      let d₁₄ : Fin (s + 4) := (Fin.last (s + 2)).castSucc
      let d₂₄ : Fin (s + 4) := Fin.last (s + 3)
      let d₁₆ : Fin (s + 6) := (Fin.last (s + 2)).castSucc.castSucc.castSucc
      let d₂₆ : Fin (s + 6) := (Fin.last (s + 3)).castSucc.castSucc
      let e₁₆ : Fin (s + 6) := (Fin.last (s + 4)).castSucc
      let e₂₆ : Fin (s + 6) := Fin.last (s + 5)
      let y₁₆ : Fin (s + 6) := y₁.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
      let y₂₆ : Fin (s + 6) := y₂.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
      let simAB : FOFormula (s + 4) :=
        (foSim i ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩).rename
          (quadVars a₁₄ a₂₄ b₁₄ b₂₄)
      let simCZ : FOFormula (s + 2) :=
        (foSim i ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩).rename
          (quadVars c₁₂ c₂₂ z₁₂ z₂₂)
      let simED : FOFormula (s + 6) :=
        (foSim i ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩).rename
          (quadVars e₁₆ e₂₆ d₁₆ d₂₆)
      (FOFormula.all (.all (((foSet i a₁₂ a₂₂).and (foIn i a₁₂ a₂₂ y₁₂ y₂₂)).imp
        (.ex (.ex ((foSet i b₁₄ b₂₄).and ((foIn i b₁₄ b₂₄ x₁₄ x₂₄).and simAB))))))).and
        (.ex (.ex ((foSet i c₁₂ c₂₂).and ((foIn i c₁₂ c₂₂ x₁₂ x₂₂).and (simCZ.and
          (.all (.all ((((foSet i d₁₄ d₂₄).and (foIn i d₁₄ d₂₄ x₁₄ x₂₄)).and
            (.not (.eq d₁₄ c₁₄))).imp
            (.ex (.ex ((foSet i e₁₆ e₂₆).and ((foIn i e₁₆ e₂₆ y₁₆ y₂₆).and simED)))))))))))) := rfl

/-- Exact syntactic size of `foAdd i x₁ x₂ y₁ y₂ z₁ z₂` is independent of `s` and the
variables. -/
theorem size_foAdd_eq : ∀ (i : ℕ) {s : ℕ} (x₁ x₂ y₁ y₂ z₁ z₂ : Fin s),
    (foAdd i x₁ x₂ y₁ y₂ z₁ z₂).size =
      (foAdd i (s := 6) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
        ⟨4, by omega⟩ ⟨5, by omega⟩).size
  | 0, _, _, _, _, _, _, _ => rfl
  | i + 1, _, _, _, _, _, _, _ => by
    simp only [foAdd_succ, FOFormula.size, FOFormula.size_rename, size_foSet_eq, size_foIn_eq]

/-- Quadratic syntactic size bound `size (foAdd i x₁ x₂ y₁ y₂ z₁ z₂) ≤ 900 * (i + 1) ^ 2`. -/
theorem size_foAdd : ∀ (i : ℕ) {s : ℕ} (x₁ x₂ y₁ y₂ z₁ z₂ : Fin s),
    (foAdd i x₁ x₂ y₁ y₂ z₁ z₂).size ≤ 900 * (i + 1) ^ 2
  | 0, _, _, _, _, _, _, _ => by simp [foAdd_zero, FOFormula.size]
  | i + 1, _, _, _, _, _, _, _ => by
    have hsim := size_foSim i (s := 4) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
    simp only [foAdd_succ, FOFormula.size, FOFormula.size_rename, size_foSet_eq, size_foIn_eq]
    nlinarith

/-- Formula $V_i(\overline{x})$ stating that $\overline{x}$ is the canonical sorted encoding
of the full cumulative hierarchy level $V_i$ (Section 4). -/
def foUniv : ℕ → ∀ {s : ℕ}, Fin s → Fin s → FOFormula s
  | 0, _, x₁, x₂ => foSet 0 x₁ x₂
  | i + 1, s, x₁, x₂ =>
    let a₁₂ : Fin (s + 2) := (Fin.last s).castSucc
    let a₂₂ : Fin (s + 2) := Fin.last (s + 1)
    let x₁₂ : Fin (s + 2) := x₁.castSucc.castSucc
    let b₁₂ : Fin (s + 2) := (Fin.last s).castSucc
    let b₂₂ : Fin (s + 2) := Fin.last (s + 1)
    let x₂₂ : Fin (s + 2) := x₂.castSucc.castSucc
    let b₁₆ : Fin (s + 6) := (Fin.last s).castSucc.castSucc.castSucc.castSucc.castSucc
    let b₂₆ : Fin (s + 6) := (Fin.last (s + 1)).castSucc.castSucc.castSucc.castSucc
    let c₁₆ : Fin (s + 6) := (Fin.last (s + 2)).castSucc.castSucc.castSucc
    let c₂₆ : Fin (s + 6) := (Fin.last (s + 3)).castSucc.castSucc
    let d₁₆ : Fin (s + 6) := (Fin.last (s + 4)).castSucc
    let d₂₆ : Fin (s + 6) := Fin.last (s + 5)
    let x₁₆ : Fin (s + 6) := x₁.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
    let x₂₆ : Fin (s + 6) := x₂.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
    let c₁₈ : Fin (s + 8) := (Fin.last (s + 2)).castSucc.castSucc.castSucc.castSucc.castSucc
    let c₂₈ : Fin (s + 8) := (Fin.last (s + 3)).castSucc.castSucc.castSucc.castSucc
    let d₁₈ : Fin (s + 8) := (Fin.last (s + 4)).castSucc.castSucc.castSucc
    let d₂₈ : Fin (s + 8) := (Fin.last (s + 5)).castSucc.castSucc
    let e₁₈ : Fin (s + 8) := (Fin.last (s + 6)).castSucc
    let e₂₈ : Fin (s + 8) := Fin.last (s + 7)
    let x₁₈ : Fin (s + 8) :=
      x₁.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
    let x₂₈ : Fin (s + 8) :=
      x₂.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
    let addECD : FOFormula (s + 8) :=
      (foAdd i ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
        ⟨4, by omega⟩ ⟨5, by omega⟩).rename (hexVars e₁₈ e₂₈ c₁₈ c₂₈ d₁₈ d₂₈)
    (foOset (i + 1) x₁ x₂).and
      ((FOFormula.ex (.ex ((foSet 0 a₁₂ a₂₂).and (foSucc x₁₂ a₁₂)))).and
        (FOFormula.ex (.ex ((foUniv i b₁₂ b₂₂).and ((foSucc b₂₂ x₂₂).and
          (.all (.all (.all (.all
            ((((foSet i c₁₆ c₂₆).and (foIn i c₁₆ c₂₆ x₁₆ x₂₆)).and
              ((foSet (i - 1) d₁₆ d₂₆).and (foIn (i - 1) d₁₆ d₂₆ b₁₆ b₂₆))).imp
              (.ex (.ex ((foSet i e₁₈ e₂₈).and ((foIn i e₁₈ e₂₈ x₁₈ x₂₈).and addECD))))))))))))))

@[simp] theorem foUniv_zero {s : ℕ} (x₁ x₂ : Fin s) :
    foUniv 0 x₁ x₂ = foSet 0 x₁ x₂ := rfl

@[simp] theorem foUniv_succ (i : ℕ) {s : ℕ} (x₁ x₂ : Fin s) :
    foUniv (i + 1) x₁ x₂ =
      let a₁₂ : Fin (s + 2) := (Fin.last s).castSucc
      let a₂₂ : Fin (s + 2) := Fin.last (s + 1)
      let x₁₂ : Fin (s + 2) := x₁.castSucc.castSucc
      let b₁₂ : Fin (s + 2) := (Fin.last s).castSucc
      let b₂₂ : Fin (s + 2) := Fin.last (s + 1)
      let x₂₂ : Fin (s + 2) := x₂.castSucc.castSucc
      let b₁₆ : Fin (s + 6) := (Fin.last s).castSucc.castSucc.castSucc.castSucc.castSucc
      let b₂₆ : Fin (s + 6) := (Fin.last (s + 1)).castSucc.castSucc.castSucc.castSucc
      let c₁₆ : Fin (s + 6) := (Fin.last (s + 2)).castSucc.castSucc.castSucc
      let c₂₆ : Fin (s + 6) := (Fin.last (s + 3)).castSucc.castSucc
      let d₁₆ : Fin (s + 6) := (Fin.last (s + 4)).castSucc
      let d₂₆ : Fin (s + 6) := Fin.last (s + 5)
      let x₁₆ : Fin (s + 6) := x₁.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
      let x₂₆ : Fin (s + 6) := x₂.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
      let c₁₈ : Fin (s + 8) := (Fin.last (s + 2)).castSucc.castSucc.castSucc.castSucc.castSucc
      let c₂₈ : Fin (s + 8) := (Fin.last (s + 3)).castSucc.castSucc.castSucc.castSucc
      let d₁₈ : Fin (s + 8) := (Fin.last (s + 4)).castSucc.castSucc.castSucc
      let d₂₈ : Fin (s + 8) := (Fin.last (s + 5)).castSucc.castSucc
      let e₁₈ : Fin (s + 8) := (Fin.last (s + 6)).castSucc
      let e₂₈ : Fin (s + 8) := Fin.last (s + 7)
      let x₁₈ : Fin (s + 8) :=
        x₁.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
      let x₂₈ : Fin (s + 8) :=
        x₂.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
      let addECD : FOFormula (s + 8) :=
        (foAdd i ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
          ⟨4, by omega⟩ ⟨5, by omega⟩).rename (hexVars e₁₈ e₂₈ c₁₈ c₂₈ d₁₈ d₂₈)
      (foOset (i + 1) x₁ x₂).and
        ((FOFormula.ex (.ex ((foSet 0 a₁₂ a₂₂).and (foSucc x₁₂ a₁₂)))).and
          (FOFormula.ex (.ex ((foUniv i b₁₂ b₂₂).and ((foSucc b₂₂ x₂₂).and
            (.all (.all (.all (.all
              ((((foSet i c₁₆ c₂₆).and (foIn i c₁₆ c₂₆ x₁₆ x₂₆)).and
                ((foSet (i - 1) d₁₆ d₂₆).and (foIn (i - 1) d₁₆ d₂₆ b₁₆ b₂₆))).imp
                (.ex (.ex ((foSet i e₁₈ e₂₈).and
                  ((foIn i e₁₈ e₂₈ x₁₈ x₂₈).and addECD)))))))))))))) := rfl

/-- Exact syntactic size of `foUniv i x₁ x₂` is independent of `s` and the variables. -/
theorem size_foUniv_eq : ∀ (i : ℕ) {s : ℕ} (x₁ x₂ : Fin s),
    (foUniv i x₁ x₂).size = (foUniv i (s := 2) ⟨0, by omega⟩ ⟨1, by omega⟩).size
  | 0, _, _, _ => by simp [foUniv_zero, FOFormula.size]
  | i + 1, _, _, _ => by
    simp only [foUniv_succ, FOFormula.size, FOFormula.size_rename, size_foOset_eq,
      size_foSet_eq, size_foIn_eq, size_foSucc]
    congr 1
    simp only [size_foUniv_eq i]

/-- Quintic syntactic size bound `size (foUniv i x₁ x₂) ≤ 2500 * (i + 1) ^ 5`. -/
theorem size_foUniv : ∀ (i : ℕ) {s : ℕ} (x₁ x₂ : Fin s),
    (foUniv i x₁ x₂).size ≤ 2500 * (i + 1) ^ 5
  | 0, _, _, _ => by simp [foUniv_zero, FOFormula.size]
  | i + 1, _, _, _ => by
    have ih := size_foUniv i (s := 2) ⟨0, by omega⟩ ⟨1, by omega⟩
    have hoset := size_foOset (i + 1) (s := 2) ⟨0, by omega⟩ ⟨1, by omega⟩
    have hadd := size_foAdd i (s := 6) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
      ⟨3, by omega⟩ ⟨4, by omega⟩ ⟨5, by omega⟩
    have hsetm : (foSet (i - 1) (s := 2) ⟨0, by omega⟩ ⟨1, by omega⟩).size ≤ 33 * (i + 1) :=
      (size_foSet (i - 1) _ _).trans (by omega)
    have hinm : (foIn (i - 1) (s := 4) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
        ⟨3, by omega⟩).size ≤ 33 * (i + 1) :=
      (size_foIn (i - 1) _ _ _ _).trans (by omega)
    have him : i - 1 ≤ i := Nat.sub_le i 1
    have hbin : (i + 1) ^ 5 + 5 * (i + 1) ^ 4 ≤ (i + 1 + 1) ^ 5 := by
      have hexp : (i + 1 + 1) ^ 5 =
          (i + 1) ^ 5 + 5 * (i + 1) ^ 4 + 10 * (i + 1) ^ 3 + 10 * (i + 1) ^ 2 +
            5 * (i + 1) + 1 := by
        ring
      omega
    have h4 : (i + 1 + 1) ^ 4 ≤ 16 * (i + 1) ^ 4 := by
      have : i + 1 + 1 ≤ 2 * (i + 1) := by omega
      calc (i + 1 + 1) ^ 4 ≤ (2 * (i + 1)) ^ 4 := Nat.pow_le_pow_left this 4
        _ = 16 * (i + 1) ^ 4 := by ring
    have hpow2 : (i + 1) ^ 2 ≤ (i + 1) ^ 4 :=
      (Nat.pow_le_pow_right (by omega) (by omega))
    have hpow1 : i + 1 ≤ (i + 1) ^ 4 := Nat.le_self_pow (by omega) (i + 1)
    simp only [foUniv_succ, FOFormula.size, FOFormula.size_rename, size_foOset_eq,
      size_foSet_eq, size_foIn_eq, size_foSucc]
    rw [size_foUniv_eq i _ _]
    linarith

/-- First-order sentence $\psi_i := \exists x \exists y \forall z (x \le z \land z \le y \land
V_i(x, y))$ uniquely defining the canonical sorted encoding of $V_i$ (Section 4). -/
def foPsi (i : ℕ) : FOFormula 0 :=
  let x : Fin 3 := ⟨0, by omega⟩
  let y : Fin 3 := ⟨1, by omega⟩
  let z : Fin 3 := ⟨2, by omega⟩
  FOFormula.ex (FOFormula.ex (FOFormula.all
    ((((FOFormula.lt x z).or (FOFormula.eq x z)).and
      ((FOFormula.lt z y).or (FOFormula.eq z y))).and (foUniv i x y))))

/-- Quintic syntactic size bound `∃ c_fo > 0, ∀ i ≥ 1, (foPsi (i + 1)).size ≤ c_fo * i ^ 5`
(Section 4). -/
theorem exists_size_foPsi_le :
    ∃ c_fo : ℕ, 0 < c_fo ∧ ∀ i : ℕ, 1 ≤ i → (foPsi (i + 1)).size ≤ c_fo * i ^ 5 := by
  refine ⟨700000, by omega, fun i hi ↦ ?_⟩
  have huniv := size_foUniv (i + 1) (s := 3) ⟨0, by omega⟩ ⟨1, by omega⟩
  have hpow : (i + 2) ^ 5 ≤ 243 * i ^ 5 := by
    have : i + 2 ≤ 3 * i := by omega
    calc (i + 2) ^ 5 ≤ (3 * i) ^ 5 := Nat.pow_le_pow_left this 5
      _ = 243 * i ^ 5 := by ring
  have h1 : 1 ≤ i ^ 5 := Nat.one_le_pow 5 i hi
  simp only [foPsi, FOFormula.size]
  nlinarith

/-! ### Unordered $O(i^3)$-Size Variant for the Löwenheim–Skolem Lower Bound -/

/-- Unordered variant of $V_i(\overline{x})$ obtained by replacing $\mathtt{oset}_{i+1}$ with
$\mathtt{set}_{i+1}$ and $V_i$ with its unordered counterpart (Section 4, Corollary 6). -/
def foUnivUnordered : ℕ → ∀ {s : ℕ}, Fin s → Fin s → FOFormula s
  | 0, _, x₁, x₂ => foSet 0 x₁ x₂
  | i + 1, s, x₁, x₂ =>
    let a₁₂ : Fin (s + 2) := (Fin.last s).castSucc
    let a₂₂ : Fin (s + 2) := Fin.last (s + 1)
    let x₁₂ : Fin (s + 2) := x₁.castSucc.castSucc
    let b₁₂ : Fin (s + 2) := (Fin.last s).castSucc
    let b₂₂ : Fin (s + 2) := Fin.last (s + 1)
    let x₂₂ : Fin (s + 2) := x₂.castSucc.castSucc
    let b₁₆ : Fin (s + 6) := (Fin.last s).castSucc.castSucc.castSucc.castSucc.castSucc
    let b₂₆ : Fin (s + 6) := (Fin.last (s + 1)).castSucc.castSucc.castSucc.castSucc
    let c₁₆ : Fin (s + 6) := (Fin.last (s + 2)).castSucc.castSucc.castSucc
    let c₂₆ : Fin (s + 6) := (Fin.last (s + 3)).castSucc.castSucc
    let d₁₆ : Fin (s + 6) := (Fin.last (s + 4)).castSucc
    let d₂₆ : Fin (s + 6) := Fin.last (s + 5)
    let x₁₆ : Fin (s + 6) := x₁.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
    let x₂₆ : Fin (s + 6) := x₂.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
    let c₁₈ : Fin (s + 8) := (Fin.last (s + 2)).castSucc.castSucc.castSucc.castSucc.castSucc
    let c₂₈ : Fin (s + 8) := (Fin.last (s + 3)).castSucc.castSucc.castSucc.castSucc
    let d₁₈ : Fin (s + 8) := (Fin.last (s + 4)).castSucc.castSucc.castSucc
    let d₂₈ : Fin (s + 8) := (Fin.last (s + 5)).castSucc.castSucc
    let e₁₈ : Fin (s + 8) := (Fin.last (s + 6)).castSucc
    let e₂₈ : Fin (s + 8) := Fin.last (s + 7)
    let x₁₈ : Fin (s + 8) :=
      x₁.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
    let x₂₈ : Fin (s + 8) :=
      x₂.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
    let addECD : FOFormula (s + 8) :=
      (foAdd i ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
        ⟨4, by omega⟩ ⟨5, by omega⟩).rename (hexVars e₁₈ e₂₈ c₁₈ c₂₈ d₁₈ d₂₈)
    (foSet (i + 1) x₁ x₂).and
      ((FOFormula.ex (.ex ((foSet 0 a₁₂ a₂₂).and (foSucc x₁₂ a₁₂)))).and
        (FOFormula.ex (.ex ((foUnivUnordered i b₁₂ b₂₂).and ((foSucc b₂₂ x₂₂).and
          (.all (.all (.all (.all
            ((((foSet i c₁₆ c₂₆).and (foIn i c₁₆ c₂₆ x₁₆ x₂₆)).and
              ((foSet (i - 1) d₁₆ d₂₆).and (foIn (i - 1) d₁₆ d₂₆ b₁₆ b₂₆))).imp
              (.ex (.ex ((foSet i e₁₈ e₂₈).and
                ((foIn i e₁₈ e₂₈ x₁₈ x₂₈).and addECD))))))))))))))

@[simp] theorem foUnivUnordered_zero {s : ℕ} (x₁ x₂ : Fin s) :
    foUnivUnordered 0 x₁ x₂ = foSet 0 x₁ x₂ := rfl

@[simp] theorem foUnivUnordered_succ (i : ℕ) {s : ℕ} (x₁ x₂ : Fin s) :
    foUnivUnordered (i + 1) x₁ x₂ =
      let a₁₂ : Fin (s + 2) := (Fin.last s).castSucc
      let a₂₂ : Fin (s + 2) := Fin.last (s + 1)
      let x₁₂ : Fin (s + 2) := x₁.castSucc.castSucc
      let b₁₂ : Fin (s + 2) := (Fin.last s).castSucc
      let b₂₂ : Fin (s + 2) := Fin.last (s + 1)
      let x₂₂ : Fin (s + 2) := x₂.castSucc.castSucc
      let b₁₆ : Fin (s + 6) := (Fin.last s).castSucc.castSucc.castSucc.castSucc.castSucc
      let b₂₆ : Fin (s + 6) := (Fin.last (s + 1)).castSucc.castSucc.castSucc.castSucc
      let c₁₆ : Fin (s + 6) := (Fin.last (s + 2)).castSucc.castSucc.castSucc
      let c₂₆ : Fin (s + 6) := (Fin.last (s + 3)).castSucc.castSucc
      let d₁₆ : Fin (s + 6) := (Fin.last (s + 4)).castSucc
      let d₂₆ : Fin (s + 6) := Fin.last (s + 5)
      let x₁₆ : Fin (s + 6) := x₁.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
      let x₂₆ : Fin (s + 6) := x₂.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
      let c₁₈ : Fin (s + 8) := (Fin.last (s + 2)).castSucc.castSucc.castSucc.castSucc.castSucc
      let c₂₈ : Fin (s + 8) := (Fin.last (s + 3)).castSucc.castSucc.castSucc.castSucc
      let d₁₈ : Fin (s + 8) := (Fin.last (s + 4)).castSucc.castSucc.castSucc
      let d₂₈ : Fin (s + 8) := (Fin.last (s + 5)).castSucc.castSucc
      let e₁₈ : Fin (s + 8) := (Fin.last (s + 6)).castSucc
      let e₂₈ : Fin (s + 8) := Fin.last (s + 7)
      let x₁₈ : Fin (s + 8) :=
        x₁.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
      let x₂₈ : Fin (s + 8) :=
        x₂.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc
      let addECD : FOFormula (s + 8) :=
        (foAdd i ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
          ⟨4, by omega⟩ ⟨5, by omega⟩).rename (hexVars e₁₈ e₂₈ c₁₈ c₂₈ d₁₈ d₂₈)
      (foSet (i + 1) x₁ x₂).and
        ((FOFormula.ex (.ex ((foSet 0 a₁₂ a₂₂).and (foSucc x₁₂ a₁₂)))).and
          (FOFormula.ex (.ex ((foUnivUnordered i b₁₂ b₂₂).and ((foSucc b₂₂ x₂₂).and
            (.all (.all (.all (.all
              ((((foSet i c₁₆ c₂₆).and (foIn i c₁₆ c₂₆ x₁₆ x₂₆)).and
                ((foSet (i - 1) d₁₆ d₂₆).and (foIn (i - 1) d₁₆ d₂₆ b₁₆ b₂₆))).imp
                (.ex (.ex ((foSet i e₁₈ e₂₈).and
                  ((foIn i e₁₈ e₂₈ x₁₈ x₂₈).and addECD)))))))))))))) := rfl

/-- Exact syntactic size of `foUnivUnordered i x₁ x₂` is independent of `s` and the
variables. -/
theorem size_foUnivUnordered_eq : ∀ (i : ℕ) {s : ℕ} (x₁ x₂ : Fin s),
    (foUnivUnordered i x₁ x₂).size = (foUnivUnordered i (s := 2) ⟨0, by omega⟩ ⟨1, by omega⟩).size
  | 0, _, _, _ => by simp [foUnivUnordered_zero, FOFormula.size]
  | i + 1, _, _, _ => by
    simp only [foUnivUnordered_succ, FOFormula.size, FOFormula.size_rename,
      size_foSet_eq, size_foIn_eq, size_foSucc]
    congr 1
    simp only [size_foUnivUnordered_eq i]

/-- Cubic syntactic size bound `size (foUnivUnordered i x₁ x₂) ≤ 1500 * (i + 1) ^ 3`. -/
theorem size_foUnivUnordered : ∀ (i : ℕ) {s : ℕ} (x₁ x₂ : Fin s),
    (foUnivUnordered i x₁ x₂).size ≤ 1500 * (i + 1) ^ 3
  | 0, _, _, _ => by simp [foUnivUnordered_zero, FOFormula.size]
  | i + 1, _, _, _ => by
    have ih := size_foUnivUnordered i (s := 2) ⟨0, by omega⟩ ⟨1, by omega⟩
    have hadd := size_foAdd i (s := 6) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
      ⟨3, by omega⟩ ⟨4, by omega⟩ ⟨5, by omega⟩
    have hsetm : (foSet (i - 1) (s := 2) ⟨0, by omega⟩ ⟨1, by omega⟩).size ≤ 33 * (i + 1) :=
      (size_foSet (i - 1) _ _).trans (by omega)
    have hinm : (foIn (i - 1) (s := 4) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
        ⟨3, by omega⟩).size ≤ 33 * (i + 1) :=
      (size_foIn (i - 1) _ _ _ _).trans (by omega)
    have him : i - 1 ≤ i := Nat.sub_le i 1
    have hpow3 : (i + 1) ^ 3 ≤ (i + 1 + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have hpow2 : (i + 1) ^ 2 ≤ (i + 1 + 1) ^ 3 :=
      (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hpow1 : i + 1 ≤ (i + 1 + 1) ^ 3 := (Nat.le_self_pow (by omega) (i + 1)).trans hpow3
    simp only [foUnivUnordered_succ, FOFormula.size, FOFormula.size_rename,
      size_foSet_eq, size_foIn_eq, size_foSucc]
    rw [size_foUnivUnordered_eq i _ _]
    linarith

/-- Unordered $O(i^3)$-size FO sentence defining unordered encodings of $V_i$ (Section 4,
Corollary 6). -/
def foPsiUnordered (i : ℕ) : FOFormula 0 :=
  let x : Fin 3 := ⟨0, by omega⟩
  let y : Fin 3 := ⟨1, by omega⟩
  let z : Fin 3 := ⟨2, by omega⟩
  FOFormula.ex (FOFormula.ex (FOFormula.all
    ((((FOFormula.lt x z).or (FOFormula.eq x z)).and
      ((FOFormula.lt z y).or (FOFormula.eq z y))).and (foUnivUnordered i x y))))

/-- Cubic syntactic size bound
`∃ c_ls > 0, ∀ i ≥ 1, (foPsiUnordered (i + 1)).size ≤ c_ls * i ^ 3` (Section 4, Corollary 6). -/
theorem exists_size_foPsiUnordered_le :
    ∃ c_ls : ℕ, 0 < c_ls ∧ ∀ i : ℕ, 1 ≤ i → (foPsiUnordered (i + 1)).size ≤ c_ls * i ^ 3 := by
  refine ⟨50000, by omega, fun i hi ↦ ?_⟩
  have huniv := size_foUnivUnordered (i + 1) (s := 3) ⟨0, by omega⟩ ⟨1, by omega⟩
  have hpow : (i + 2) ^ 3 ≤ 27 * i ^ 3 := by
    have : i + 2 ≤ 3 * i := by omega
    calc (i + 2) ^ 3 ≤ (3 * i) ^ 3 := Nat.pow_le_pow_left this 3
      _ = 27 * i ^ 3 := by ring
  have h1 : 1 ≤ i ^ 3 := Nat.one_le_pow 3 i hi
  simp only [foPsiUnordered, FOFormula.size]
  nlinarith

/-! ### Subword Slicing and Prime Balanced-Brace Intervals -/

/-- Inclusive subword slice `w[a..b]` as a list of letters. -/
def subword (w : Word) (a b : ℕ) : List Letter :=
  (w.letters.drop a).take (b + 1 - a)

/-- Number of `.l` letters in `subword w a b`. -/
def countL (w : Word) (a b : ℕ) : ℕ :=
  (subword w a b).count .l

/-- Number of `.r` letters in `subword w a b`. -/
def countR (w : Word) (a b : ℕ) : ℕ :=
  (subword w a b).count .r

/-- Empty subword slice when `b < a`. -/
theorem subword_of_gt {w : Word} {a b : ℕ} (h : b < a) : subword w a b = [] := by
  have h0 : b + 1 - a = 0 := by omega
  simp [subword, h0]

/-- Zero `.l` count on an empty slice `b < a`. -/
theorem countL_of_gt {w : Word} {a b : ℕ} (h : b < a) : countL w a b = 0 := by
  simp [countL, subword_of_gt h]

/-- Zero `.r` count on an empty slice `b < a`. -/
theorem countR_of_gt {w : Word} {a b : ℕ} (h : b < a) : countR w a b = 0 := by
  simp [countR, subword_of_gt h]

/-- Length of an inclusive subword slice `subword w a b`. -/
theorem len_subword {w : Word} {a b : ℕ} (hab : a ≤ b) (hb : b < w.len) :
    (subword w a b).length = b + 1 - a := by
  simp only [subword, List.length_take, List.length_drop]
  change min (b + 1 - a) (w.len - a) = b + 1 - a
  omega

/-- Single-character inclusive subword slice `subword w a a`. -/
theorem subword_singleton (w : Word) (a : Fin w.len) :
    subword w a.val a.val = [w.charAt a] := by
  have h1 : a.val + 1 - a.val = 1 := by omega
  have hdrop : w.letters.drop a.val =
      w.letters[a.val]'a.isLt :: w.letters.drop (a.val + 1) :=
    List.drop_eq_getElem_cons a.isLt
  simp only [subword, h1, hdrop, List.take_succ_cons, List.take_zero]
  rfl

/-- Singleton `.l` count when `w.charAt a = .l`. -/
theorem countL_singleton_l {w : Word} {a : Fin w.len} (h : w.charAt a = .l) :
    countL w a.val a.val = 1 := by
  simp [countL, subword_singleton, h]

/-- Singleton `.r` count when `w.charAt a = .l`. -/
theorem countR_singleton_l {w : Word} {a : Fin w.len} (h : w.charAt a = .l) :
    countR w a.val a.val = 0 := by
  simp [countR, subword_singleton, h]

/-- Singleton `.l` count when `w.charAt a = .r`. -/
theorem countL_singleton_r {w : Word} {a : Fin w.len} (h : w.charAt a = .r) :
    countL w a.val a.val = 0 := by
  simp [countL, subword_singleton, h]

/-- Singleton `.r` count when `w.charAt a = .r`. -/
theorem countR_singleton_r {w : Word} {a : Fin w.len} (h : w.charAt a = .r) :
    countR w a.val a.val = 1 := by
  simp [countR, subword_singleton, h]

private theorem list_take_append_drop_take {α : Type*} :
    ∀ (L : List α) (k r : ℕ), L.take k ++ (L.drop k).take r = L.take (k + r)
  | [], _, _ => by simp
  | x :: L, 0, r => by simp
  | x :: L, k + 1, r => by
    simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, Nat.add_right_comm]
    exact congrArg (x :: ·) (list_take_append_drop_take L k r)

/-- Concatenation of adjacent subword slices `w[a..m] ++ w[m+1..b] = w[a..b]`. -/
theorem subword_concat {w : Word} {a m b : ℕ} (ham : a ≤ m) (hmb : m < b) :
    subword w a m ++ subword w (m + 1) b = subword w a b := by
  have hk : (m + 1 - a) + (b - m) = b + 1 - a := by omega
  have hdrop : (w.letters.drop a).drop (m + 1 - a) = w.letters.drop (m + 1) := by
    rw [List.drop_drop]
    congr 1
    omega
  have hr : b + 1 - (m + 1) = b - m := by omega
  simp only [subword, hr, ← hdrop, list_take_append_drop_take, hk]

/-- Additivity of `.l` counts across adjacent subword slices. -/
theorem countL_concat {w : Word} {a m b : ℕ} (ham : a ≤ m) (hmb : m < b) :
    countL w a m + countL w (m + 1) b = countL w a b := by
  simp only [countL, ← List.count_append, subword_concat ham hmb]

/-- Additivity of `.r` counts across adjacent subword slices. -/
theorem countR_concat {w : Word} {a m b : ℕ} (ham : a ≤ m) (hmb : m < b) :
    countR w a m + countR w (m + 1) b = countR w a b := by
  simp only [countR, ← List.count_append, subword_concat ham hmb]

/-- Full-word inclusive subword slice `subword w 0 (w.len - 1) = w.letters`. -/
theorem subword_zero_len_sub_one (w : Word) :
    subword w 0 (w.len - 1) = w.letters := by
  have h1 : w.len - 1 + 1 - 0 = w.letters.length := by
    have := w.len_pos
    change w.len - 1 + 1 - 0 = w.len
    omega
  simp [subword, h1]

/-- Characterwise characterization of `subword w a b = v.letters`. -/
theorem subword_eq_iff {v w : Word} {a b : ℕ} (hab : a ≤ b) (hb : b < w.len)
    (hlen : v.len = b + 1 - a) :
    subword w a b = v.letters ↔
      ∀ k : Fin v.len, w.charAt ⟨a + k.val, by omega⟩ = v.charAt k := by
  have hslen : (subword w a b).length = v.letters.length := by
    rw [len_subword hab hb]
    exact hlen.symm
  have hLlen : (w.letters.drop a).length = w.len - a := List.length_drop
  constructor
  · intro heq k
    have hget := congrArg (fun L : List Letter ↦ L[k.val]?) heq
    have hk_sub : k.val < (subword w a b).length := by rw [hslen]; exact k.isLt
    have hk_v : k.val < v.letters.length := k.isLt
    rw [List.getElem?_eq_getElem hk_sub, List.getElem?_eq_getElem hk_v, Option.some.injEq] at hget
    simp only [subword, List.getElem_take, List.getElem_drop] at hget
    exact hget
  · intro hchar
    refine List.ext_getElem hslen fun k hk₁ hk₂ ↦ ?_
    have hk_lt : k < v.len := hk₂
    have h := hchar ⟨k, hk_lt⟩
    simp only [subword, List.getElem_take, List.getElem_drop, Word.charAt] at h ⊢
    exact h

/-- An interval `[a, b]` in `w` is a prime balanced-brace block (`l ... r` with equal counts of
`l` and `r`, and strictly more `l` than `r` on every proper nonempty prefix). -/
def IsDyckPrime (w : Word) (a b : ℕ) : Prop :=
  a < b ∧ b < w.len ∧
    countL w a b = countR w a b ∧
    ∀ m : ℕ, a ≤ m → m < b → countR w a m < countL w a m

private theorem dyckPrime_no_cross {w : Word} {a₁ b₁ a₂ b₂ : ℕ}
    (h₁ : IsDyckPrime w a₁ b₁) (h₂ : IsDyckPrime w a₂ b₂)
    (ha : a₁ < a₂) (hab : a₂ ≤ b₁) (hb : b₁ < b₂) : False := by
  obtain ⟨_, _, heq₁, hpre₁⟩ := h₁
  obtain ⟨_, _, _, hpre₂⟩ := h₂
  have hp1 := hpre₁ (a₂ - 1) (by omega) (by omega)
  have hp2 := hpre₂ b₁ hab hb
  have ham : a₂ - 1 + 1 = a₂ := by omega
  have hcl := countL_concat (w := w) (a := a₁) (m := a₂ - 1) (b := b₁) (by omega) (by omega)
  have hcr := countR_concat (w := w) (a := a₁) (m := a₂ - 1) (b := b₁) (by omega) (by omega)
  rw [ham] at hcl hcr
  omega

/-- Any two prime balanced-brace intervals in a word are either disjoint or nested. -/
theorem dyckPrime_disjoint_or_nested {w : Word} {a₁ b₁ a₂ b₂ : ℕ}
    (h₁ : IsDyckPrime w a₁ b₁) (h₂ : IsDyckPrime w a₂ b₂) :
    b₁ < a₂ ∨ b₂ < a₁ ∨ (a₁ ≤ a₂ ∧ b₂ ≤ b₁) ∨ (a₂ ≤ a₁ ∧ b₁ ≤ b₂) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨h12, h21, hn1, hn2⟩ := hnot
  rcases lt_trichotomy a₁ a₂ with ha_lt | ha_eq | ha_gt
  · exact dyckPrime_no_cross h₁ h₂ ha_lt h12 (hn1 ha_lt.le)
  · subst ha_eq
    rcases le_total b₁ b₂ with hb12 | hb21
    · have := hn2 le_rfl; omega
    · have := hn1 le_rfl; omega
  · exact dyckPrime_no_cross h₂ h₁ ha_gt h21 (hn2 ha_gt.le)

/-- Two prime balanced-brace intervals sharing their left endpoint must coincide. -/
theorem dyckPrime_eq_of_left_eq {w : Word} {a b₁ b₂ : ℕ}
    (h₁ : IsDyckPrime w a b₁) (h₂ : IsDyckPrime w a b₂) : b₁ = b₂ := by
  rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
  · have := h₂.2.2.2 b₁ h₁.1.le hlt
    have := h₁.2.2.1
    omega
  · rfl
  · have := h₁.2.2.2 b₂ h₂.1.le hgt
    have := h₂.2.2.1
    omega

/-- Two prime balanced-brace intervals sharing their right endpoint must coincide. -/
theorem dyckPrime_eq_of_right_eq {w : Word} {a₁ a₂ b : ℕ}
    (h₁ : IsDyckPrime w a₁ b) (h₂ : IsDyckPrime w a₂ b) : a₁ = a₂ := by
  have := h₁.1
  have := h₂.1
  rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
  · have hp := h₁.2.2.2 (a₂ - 1) (by omega) (by omega)
    have ham : a₂ - 1 + 1 = a₂ := by omega
    have hcl := countL_concat (w := w) (a := a₁) (m := a₂ - 1) (b := b) (by omega) (by omega)
    have hcr := countR_concat (w := w) (a := a₁) (m := a₂ - 1) (b := b) (by omega) (by omega)
    rw [ham] at hcl hcr
    have := h₁.2.2.1
    have := h₂.2.2.1
    omega
  · rfl
  · have hp := h₂.2.2.2 (a₁ - 1) (by omega) (by omega)
    have ham : a₁ - 1 + 1 = a₁ := by omega
    have hcl := countL_concat (w := w) (a := a₂) (m := a₁ - 1) (b := b) (by omega) (by omega)
    have hcr := countR_concat (w := w) (a := a₂) (m := a₁ - 1) (b := b) (by omega) (by omega)
    rw [ham] at hcl hcr
    have := h₁.2.2.1
    have := h₂.2.2.1
    omega

/-- Every canonical set encoding `encodeSet i A` is a prime balanced-brace word. -/
theorem isDyckPrime_encodeSet (i : ℕ) (A : HFSet (i + 1)) :
    IsDyckPrime (encodeSet i A) 0 ((encodeSet i A).len - 1) := by
  have h2 := two_le_len_encodeSet i A
  refine ⟨by omega, by omega, ?_, fun m hm0 hmb ↦ ?_⟩
  · simp only [countL, countR, subword_zero_len_sub_one]
    exact count_l_eq_count_r_encodeSet i A
  · have hsub : subword (encodeSet i A) 0 m = (encodeSet i A).letters.take (m + 1) := by
      simp [subword]
    simp only [countL, countR, hsub]
    exact count_r_lt_count_l_take_encodeSet i A (by omega) (by omega)

private theorem isDyckPrime_of_interior_covered {w : Word} {a b : Fin w.len}
    (hab : a < b) (hla : w.charAt a = .l) (hrb : w.charAt b = .r)
    (hcov : ∀ y : Fin w.len, a < y → y < b →
      ∃ u v : Fin w.len, a < u ∧ u ≤ y ∧ y ≤ v ∧ v < b ∧ IsDyckPrime w u.val v.val) :
    IsDyckPrime w a.val b.val := by
  classical
  let IsBlock (p : Fin w.len × Fin w.len) : Prop :=
    a.val < p.1.val ∧ p.1.val < p.2.val ∧ p.2.val < b.val ∧ IsDyckPrime w p.1.val p.2.val
  let S : Finset (Fin w.len × Fin w.len) :=
    Finset.univ.filter fun p ↦ IsBlock p ∧
      ∀ q : Fin w.len × Fin w.len, IsBlock q →
        ¬ ((q.1.val < p.1.val ∧ p.2.val ≤ q.2.val) ∨ (q.1.val ≤ p.1.val ∧ p.2.val < q.2.val))
  have hS_cov : ∀ y : ℕ, a.val < y → y < b.val →
      ∃ p ∈ S, p.1.val ≤ y ∧ y ≤ p.2.val := by
    intro y hya hyb
    obtain ⟨u₀, v₀, hau, huy, hyv, hvb, hdp₀⟩ :=
      hcov ⟨y, by omega⟩ (show a.val < y by omega) (show y < b.val by omega)
    let C : Finset (Fin w.len × Fin w.len) :=
      Finset.univ.filter fun p ↦ IsBlock p ∧ p.1.val ≤ y ∧ y ≤ p.2.val
    have hC_ne : C.Nonempty := ⟨(u₀, v₀), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨hau, hdp₀.1, hvb, hdp₀⟩, huy, hyv⟩⟩
    obtain ⟨p, hpC, hpmax⟩ := C.exists_max_image (fun p ↦ p.2.val - p.1.val) hC_ne
    obtain ⟨_, hp_blk, hp1y, hpy2⟩ := Finset.mem_filter.mp hpC
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_blk, fun q hq_blk hstrict ↦ ?_⟩,
      hp1y, hpy2⟩
    have hqC : q ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_blk,
      by rcases hstrict with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega,
      by rcases hstrict with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega⟩
    have hle := hpmax q hqC
    rcases hstrict with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hS_disj : ∀ p ∈ S, ∀ q ∈ S,
      p = q ∨ p.2.val < q.1.val ∨ q.2.val < p.1.val := by
    intro p hp q hq
    obtain ⟨_, hp_blk, hp_max⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hq_blk, hq_max⟩ := Finset.mem_filter.mp hq
    rcases dyckPrime_disjoint_or_nested hp_blk.2.2.2 hq_blk.2.2.2 with h1 | h2 | h3 | h4
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
    · by_cases heq : p.1.val = q.1.val ∧ p.2.val = q.2.val
      · exact Or.inl (Prod.ext (Fin.ext heq.1) (Fin.ext heq.2))
      · exfalso
        exact hq_max p hp_blk (by rcases h3 with ⟨h3a, h3b⟩; omega)
    · by_cases heq : p.1.val = q.1.val ∧ p.2.val = q.2.val
      · exact Or.inl (Prod.ext (Fin.ext heq.1) (Fin.ext heq.2))
      · exfalso
        exact hp_max q hq_blk (by rcases h4 with ⟨h4a, h4b⟩; omega)
  let Boundary (k : ℕ) : Prop :=
    a.val + 1 ≤ k ∧ k ≤ b.val ∧ ∀ p ∈ S, ¬ (p.1.val < k ∧ k ≤ p.2.val)
  have hB_ind : ∀ d : ℕ, ∀ k : ℕ, b.val - k = d → Boundary k →
      countL w k (b.val - 1) = countR w k (b.val - 1) ∧
        ∀ m : ℕ, k ≤ m → m < b.val → countR w k m ≤ countL w k m := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro k hk_eq ⟨hk1, hkb, hB⟩
      rcases eq_or_lt_of_le hkb with rfl | hlt
      · refine ⟨?_, fun m hm1 hm2 ↦ ?_⟩
        · rw [countL_of_gt (by omega), countR_of_gt (by omega)]
        · omega
      · obtain ⟨p, hpS, hp1, hp2⟩ := hS_cov k (by omega) hlt
        obtain ⟨_, hp_blk, _⟩ := Finset.mem_filter.mp hpS
        have hblk := hp_blk.2.1
        have hblk2 := hp_blk.2.2.1
        have hp1_eq : p.1.val = k := by
          have := hB p hpS
          omega
        have hB_next : Boundary (p.2.val + 1) := by
          refine ⟨by omega, by omega, fun q hqS hcross ↦ ?_⟩
          rcases hS_disj p hpS q hqS with rfl | hdisj1 | hdisj2 <;> omega
        have hstep := ih (b.val - (p.2.val + 1)) (by omega) (p.2.val + 1) rfl hB_next
        have hp_eq : countL w k p.2.val = countR w k p.2.val := by
          rw [← hp1_eq]
          exact hp_blk.2.2.2.2.2.1
        refine ⟨?_, fun m hm1 hm2 ↦ ?_⟩
        · rcases eq_or_lt_of_le (show p.2.val ≤ b.val - 1 by omega) with hp2b | hp2b
          · rw [← hp2b]
            exact hp_eq
          · have hcl := countL_concat (w := w) (a := k) (m := p.2.val) (b := b.val - 1)
              (by omega) hp2b
            have hcr := countR_concat (w := w) (a := k) (m := p.2.val) (b := b.val - 1)
              (by omega) hp2b
            linarith [hcl, hcr, hp_eq, hstep.1]
        · by_cases hmp : m ≤ p.2.val
          · rw [← hp1_eq] at hm1 ⊢
            rcases eq_or_lt_of_le hmp with rfl | hmlt
            · exact (hp_blk.2.2.2.2.2.1).ge
            · exact (hp_blk.2.2.2.2.2.2 m hm1 hmlt).le
          · have hgt : p.2.val < m := Nat.not_le.mp hmp
            have hcl := countL_concat (w := w) (a := k) (m := p.2.val) (b := m) (by omega) hgt
            have hcr := countR_concat (w := w) (a := k) (m := p.2.val) (b := m) (by omega) hgt
            have hrest := hstep.2 m (by omega) hm2
            linarith [hcl, hcr, hp_eq, hrest]
  have hB_start : Boundary (a.val + 1) := by
    refine ⟨le_rfl, hab, fun p hpS hcross ↦ ?_⟩
    obtain ⟨_, hp_blk, _⟩ := Finset.mem_filter.mp hpS
    omega
  obtain ⟨hmid_eq, hmid_pre⟩ := hB_ind (b.val - (a.val + 1)) (a.val + 1) rfl hB_start
  refine ⟨hab, b.isLt, ?_, fun m hma hmb ↦ ?_⟩
  · by_cases hab1 : a.val + 1 = b.val
    · have hcl := countL_concat (w := w) (a := a.val) (m := a.val) (b := b.val) le_rfl hab
      have hcr := countR_concat (w := w) (a := a.val) (m := a.val) (b := b.val) le_rfl hab
      rw [hab1] at hcl hcr
      rw [← hcl, ← hcr, countL_singleton_l hla, countR_singleton_l hla,
        countL_singleton_r hrb, countR_singleton_r hrb]
    · have hcl1 := countL_concat (w := w) (a := a.val) (m := a.val) (b := b.val - 1)
        le_rfl (by omega)
      have hcr1 := countR_concat (w := w) (a := a.val) (m := a.val) (b := b.val - 1)
        le_rfl (by omega)
      have hcl2 := countL_concat (w := w) (a := a.val) (m := b.val - 1) (b := b.val)
        (by omega) (by omega)
      have hcr2 := countR_concat (w := w) (a := a.val) (m := b.val - 1) (b := b.val)
        (by omega) (by omega)
      have hbm : b.val - 1 + 1 = b.val := by omega
      rw [hbm] at hcl2 hcr2
      rw [countL_singleton_l hla] at hcl1
      rw [countR_singleton_l hla] at hcr1
      rw [countL_singleton_r hrb] at hcl2
      rw [countR_singleton_r hrb] at hcr2
      linarith [hcl1, hcr1, hcl2, hcr2, hmid_eq]
  · rcases eq_or_lt_of_le hma with rfl | hgt
    · rw [countL_singleton_l hla, countR_singleton_l hla]
      omega
    · have hcl := countL_concat (w := w) (a := a.val) (m := a.val) (b := m) le_rfl hgt
      have hcr := countR_concat (w := w) (a := a.val) (m := a.val) (b := m) le_rfl hgt
      rw [countL_singleton_l hla] at hcl
      rw [countR_singleton_l hla] at hcr
      have hle := hmid_pre m (by omega) hmb
      omega

/-- Every interval satisfying `foSet i` is a prime balanced-brace interval. -/
theorem isDyckPrime_foSet (w : Word) :
    ∀ (i : ℕ) {s : ℕ} (xs : Fin s → Fin w.len) (x₁ x₂ : Fin s),
      (foSet i x₁ x₂).Eval w xs → IsDyckPrime w (xs x₁).val (xs x₂).val
  | 0, _, xs, x₁, x₂, h => by
    simp only [foSet_zero, FOFormula.Eval, eval_foSucc] at h
    obtain ⟨⟨hl, hr⟩, hsucc⟩ := h
    have hab : (xs x₁).val < (xs x₂).val := by omega
    refine ⟨hab, (xs x₂).isLt, ?_, fun m hm1 hm2 ↦ ?_⟩
    · have hcl := countL_concat (w := w) (a := (xs x₁).val) (m := (xs x₁).val)
        (b := (xs x₂).val) le_rfl hab
      have hcr := countR_concat (w := w) (a := (xs x₁).val) (m := (xs x₁).val)
        (b := (xs x₂).val) le_rfl hab
      rw [countL_singleton_l hl] at hcl
      rw [countR_singleton_l hl] at hcr
      rw [← hsucc] at hcl hcr
      rw [countL_singleton_r hr] at hcl
      rw [countR_singleton_r hr] at hcr
      omega
    · have hmeq : m = (xs x₁).val := by omega
      subst hmeq
      rw [countL_singleton_l hl, countR_singleton_l hl]
      omega
  | i + 1, _, xs, x₁, x₂, h => by
    rw [foSet_succ, eval_foCore] at h
    obtain ⟨hab, hla, hrb, hcov⟩ := h
    refine isDyckPrime_of_interior_covered hab hla hrb fun y hy1 hy2 ↦ ?_
    obtain ⟨z, hz1, hz2, _, hcase⟩ := hcov y hy1 hy2
    rcases hcase with ⟨hyz, hset⟩ | ⟨hzy, hset⟩
    · have hdp := isDyckPrime_foSet w i _ _ _ hset
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at hdp
      exact ⟨y, z, hy1, le_rfl, hyz.le, hz2, hdp⟩
    · have hdp := isDyckPrime_foSet w i _ _ _ hset
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at hdp
      exact ⟨z, y, hz1, hzy.le, le_rfl, hy2, hdp⟩

end Papers.arxiv_2202_10180
