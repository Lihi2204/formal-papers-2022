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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import «Papers».arxiv_2202_10180.FOLowerBound.Formulas

/-!
# First-Order Definability, Hanf, and Löwenheim–Skolem Lower Bounds

Formalization of Section 4 (`\label{fo}`) of Lauri Hella and Miikka Vilander, *Defining long
words succinctly in FO and MSO* (`arXiv:2202.10180v1`): prime brace intervals (`IsDyckPrime`),
recursive decoding `decodeSet` into `HFSet (i + 1)`, exact semantic characterizations of
$\mathtt{set}_i$, $\in_i$, $\sim_i$, $\prec_i$, $\mathtt{oset}_i$, $\mathtt{add}_i$,
$V_i(\overline{x})$, and its unordered variant, unique definability of `encodeUniverse i` by
$\psi_i$, and exponential-tower lower bounds for $\mathrm{DN}(\mathrm{FO}[n])$,
$\mathrm{H}(\mathrm{FO}[n])$, and $\mathrm{LS}(\mathrm{FO}[n])$.

## Main declarations

- `Papers.«arxiv-2202.10180».definesWordFO_foPsi`: $\psi_i$ uniquely defines `encodeUniverse i`.
- `Papers.«arxiv-2202.10180».ntower_le_len_of_sat_foPsiUnordered`: every model of the unordered
  variant at level $i + 1$ has length at least $\mathrm{tower}(i)$.
- `Papers.«arxiv-2202.10180».fo_defNum_lower_bound`: Theorem 3,
  $\mathrm{DN}(\mathrm{FO}[n]) \ge \mathrm{tower}(\sqrt[5]{n/c})$.
- `Papers.«arxiv-2202.10180».fo_hanfNum_lower_bound`: Corollary 5,
  $\mathrm{H}(\mathrm{FO}[n]) \ge \mathrm{tower}(\sqrt[5]{n/c})$.
- `Papers.«arxiv-2202.10180».fo_lsNum_lower_bound`: Corollary 6,
  $\mathrm{LS}(\mathrm{FO}[n]) \ge \mathrm{tower}(\sqrt[3]{n/c})$.

## Source correspondence

- `singlewords.tex` (`arXiv:2202.10180v1`), Section 4 (`\label{fo}`):
  Theorem 3, Corollary 5, and Corollary 6.
-/

@[expose] public section

namespace Papers.arxiv_2202_10180

/-- Construct a 2-tuple valuation `Fin 2 → α`. -/
def vec2 {α : Type*} (a b : α) : Fin 2 → α
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b

/-- Construct a 4-tuple valuation `Fin 4 → α`. -/
def vec4 {α : Type*} (a b c d : α) : Fin 4 → α
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d

/-- Construct a 6-tuple valuation `Fin 6 → α`. -/
def vec6 {α : Type*} (a b c d e f : α) : Fin 6 → α
  | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d | ⟨4, _⟩ => e | ⟨5, _⟩ => f

private abbrev snoc2V {α : Type*} (a b : α) : Fin 2 → α :=
  @Fin.snoc 1 (fun _ ↦ α) (@Fin.snoc 0 (fun _ ↦ α) Fin.elim0 a) b
private abbrev snoc3V {α : Type*} (x y z : α) : Fin 3 → α :=
  @Fin.snoc 2 (fun _ ↦ α) (snoc2V x y) z
private abbrev snoc4V {α : Type*} (a b c d : α) : Fin 4 → α :=
  @Fin.snoc 3 (fun _ ↦ α) (snoc3V a b c) d
private abbrev snoc6V {α : Type*} (a b c d e f : α) : Fin 6 → α :=
  @Fin.snoc 5 (fun _ ↦ α) (@Fin.snoc 4 (fun _ ↦ α) (snoc4V a b c d) e) f

section VecSimp
variable {α : Type*} (a b c d e f x y z : α)
private theorem vec2_zero : vec2 a b ⟨0, by omega⟩ = a := rfl
private theorem vec2_one : vec2 a b ⟨1, by omega⟩ = b := rfl
private theorem vec4_zero : vec4 a b c d ⟨0, by omega⟩ = a := rfl
private theorem vec4_one : vec4 a b c d ⟨1, by omega⟩ = b := rfl
private theorem vec4_two : vec4 a b c d ⟨2, by omega⟩ = c := rfl
private theorem vec4_three : vec4 a b c d ⟨3, by omega⟩ = d := rfl
private theorem vec6_zero : vec6 a b c d e f ⟨0, by omega⟩ = a := rfl
private theorem vec6_one : vec6 a b c d e f ⟨1, by omega⟩ = b := rfl
private theorem vec6_two : vec6 a b c d e f ⟨2, by omega⟩ = c := rfl
private theorem vec6_three : vec6 a b c d e f ⟨3, by omega⟩ = d := rfl
private theorem vec6_four : vec6 a b c d e f ⟨4, by omega⟩ = e := rfl
private theorem vec6_five : vec6 a b c d e f ⟨5, by omega⟩ = f := rfl
private theorem snoc2_zero : snoc2V a b ⟨0, by omega⟩ = a := rfl
private theorem snoc2_one : snoc2V a b ⟨1, by omega⟩ = b := rfl
private theorem snoc3_zero : snoc3V x y z ⟨0, by omega⟩ = x := rfl
private theorem snoc3_one : snoc3V x y z ⟨1, by omega⟩ = y := rfl
private theorem snoc3_two : snoc3V x y z ⟨2, by omega⟩ = z := rfl
private theorem snoc4_zero : snoc4V a b c d ⟨0, by omega⟩ = a := rfl
private theorem snoc4_one : snoc4V a b c d ⟨1, by omega⟩ = b := rfl
private theorem snoc4_two : snoc4V a b c d ⟨2, by omega⟩ = c := rfl
private theorem snoc4_three : snoc4V a b c d ⟨3, by omega⟩ = d := rfl
private theorem snoc6_zero : snoc6V a b c d e f ⟨0, by omega⟩ = a := rfl
private theorem snoc6_one : snoc6V a b c d e f ⟨1, by omega⟩ = b := rfl
private theorem snoc6_two : snoc6V a b c d e f ⟨2, by omega⟩ = c := rfl
private theorem snoc6_three : snoc6V a b c d e f ⟨3, by omega⟩ = d := rfl
private theorem snoc6_four : snoc6V a b c d e f ⟨4, by omega⟩ = e := rfl
private theorem snoc6_five : snoc6V a b c d e f ⟨5, by omega⟩ = f := rfl
end VecSimp

/-- Canonical evaluation of $\mathtt{set}_i(a, b)$ at positions `a, b : Fin w.len`. -/
def FoSetAt (w : Word) (i : ℕ) (a b : Fin w.len) : Prop :=
  (foSet i (s := 2) ⟨0, by omega⟩ ⟨1, by omega⟩).Eval w (vec2 a b)

/-- Canonical evaluation of $(a, b) \in_i (c, d)$ at positions `a, b, c, d : Fin w.len`. -/
def FoInAt (w : Word) (i : ℕ) (a b c d : Fin w.len) : Prop :=
  (foIn i (s := 4) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩).Eval w (vec4 a b c d)

/-- Canonical evaluation of $(a, b) \sim_i (c, d)$ at positions `a, b, c, d : Fin w.len`. -/
def FoSimAt (w : Word) (i : ℕ) (a b c d : Fin w.len) : Prop :=
  (foSim i (s := 4) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩).Eval w (vec4 a b c d)

/-- Canonical evaluation of $(a, b) \prec_i (c, d)$ at positions `a, b, c, d : Fin w.len`. -/
def FoLtAt (w : Word) (i : ℕ) (a b c d : Fin w.len) : Prop :=
  (foLt i (s := 4) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩).Eval w (vec4 a b c d)

/-- Canonical evaluation of $\mathtt{oset}_i(a, b)$ at positions `a, b : Fin w.len`. -/
def FoOsetAt (w : Word) (i : ℕ) (a b : Fin w.len) : Prop :=
  (foOset i (s := 2) ⟨0, by omega⟩ ⟨1, by omega⟩).Eval w (vec2 a b)

/-- Canonical evaluation of $\mathtt{add}_i(a, b, c, d, e, f)$ in `Fin w.len`. -/
def FoAddAt (w : Word) (i : ℕ) (a b c d e f : Fin w.len) : Prop :=
  (foAdd i (s := 6) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
    ⟨4, by omega⟩ ⟨5, by omega⟩).Eval w (vec6 a b c d e f)

/-- Canonical evaluation of $V_i(a, b)$ at positions `a, b : Fin w.len`. -/
def FoUnivAt (w : Word) (i : ℕ) (a b : Fin w.len) : Prop :=
  (foUniv i (s := 2) ⟨0, by omega⟩ ⟨1, by omega⟩).Eval w (vec2 a b)

/-- Canonical evaluation of the unordered variant of $V_i(a, b)$ at positions `a, b : Fin w.len`. -/
def FoUnivUnorderedAt (w : Word) (i : ℕ) (a b : Fin w.len) : Prop :=
  (foUnivUnordered i (s := 2) ⟨0, by omega⟩ ⟨1, by omega⟩).Eval w (vec2 a b)

private theorem eval_foSet_iff (w : Word) :
    ∀ (i : ℕ) {s : ℕ} (xs : Fin s → Fin w.len) (x₁ x₂ : Fin s),
      (foSet i x₁ x₂).Eval w xs ↔ FoSetAt w i (xs x₁) (xs x₂)
  | 0, _, xs, x₁, x₂ => by simp [FoSetAt, foSet_zero, FOFormula.Eval, eval_foSucc, vec2]
  | i + 1, _, xs, x₁, x₂ => by
    rw [FoSetAt, foSet_succ, foSet_succ, eval_foCore, eval_foCore]
    simp only [vec2_zero, vec2_one]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
      (forall_congr' fun y ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
        exists_congr fun z ↦ and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
          (or_congr (and_congr Iff.rfl ?_) (and_congr Iff.rfl ?_))))))) <;>
      (rw [eval_foSet_iff w i, eval_foSet_iff w i]; simp only [Fin.snoc_castSucc, Fin.snoc_last])

private theorem foInAt_iff (w : Word) (i : ℕ) (a b c d : Fin w.len) :
    FoInAt w i a b c d ↔
      c < a ∧ a < b ∧ b < d ∧
        ¬ ∃ z₁ z₂ : Fin w.len, FoSetAt w i z₁ z₂ ∧ c < z₁ ∧ z₁ < a ∧ b < z₂ ∧ z₂ < d := by
  simp only [FoInAt, foIn, FOFormula.Eval, FOFormula.eval_rename, comp_pairVars, eval_foSet_iff,
    snoc2_zero, snoc2_one, Fin.snoc_castSucc, Fin.snoc_last, vec4_zero, vec4_one, vec4_two,
    vec4_three, not_exists, not_and, not_lt]
  exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2, h3⟩, h4⟩⟩

private theorem eval_foIn_iff (w : Word) (i : ℕ) {s : ℕ} (xs : Fin s → Fin w.len)
    (x₁ x₂ y₁ y₂ : Fin s) :
    (foIn i x₁ x₂ y₁ y₂).Eval w xs ↔ FoInAt w i (xs x₁) (xs x₂) (xs y₁) (xs y₂) := by
  simp only [foIn, foInAt_iff, FOFormula.Eval, FOFormula.eval_rename, comp_pairVars,
    eval_foSet_iff, snoc2_zero, snoc2_one, Fin.snoc_castSucc, Fin.snoc_last, not_exists, not_and,
    not_lt]
  exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2, h3⟩, h4⟩⟩

private theorem eval_foSim_iff (w : Word) :
    ∀ (i : ℕ) {s : ℕ} (xs : Fin s → Fin w.len) (x₁ x₂ y₁ y₂ : Fin s),
      (foSim i x₁ x₂ y₁ y₂).Eval w xs ↔ FoSimAt w i (xs x₁) (xs x₂) (xs y₁) (xs y₂)
  | 0, _, _, _, _, _, _ => Iff.rfl
  | i + 1, _, xs, x₁, x₂, y₁, y₂ => by
    rw [FoSimAt, foSim_succ, foSim_succ]
    simp only [FOFormula.Eval, FOFormula.eval_rename, comp_quadVars, eval_foSet_iff, eval_foIn_iff,
      Fin.snoc_castSucc, Fin.snoc_last, vec4_zero, vec4_one, vec4_two, vec4_three]

private theorem eval_foLt_iff (w : Word) :
    ∀ (i : ℕ) {s : ℕ} (xs : Fin s → Fin w.len) (x₁ x₂ y₁ y₂ : Fin s),
      (foLt i x₁ x₂ y₁ y₂).Eval w xs ↔ FoLtAt w i (xs x₁) (xs x₂) (xs y₁) (xs y₂)
  | 0, _, _, _, _, _, _ => Iff.rfl
  | i + 1, _, xs, x₁, x₂, y₁, y₂ => by
    rw [FoLtAt, foLt_succ, foLt_succ]
    simp only [FOFormula.Eval, FOFormula.eval_rename, comp_quadVars, eval_foSet_iff, eval_foIn_iff,
      eval_foSim_iff, snoc4_zero, snoc4_one, snoc4_two, snoc4_three, Fin.snoc_castSucc,
      Fin.snoc_last, vec4_zero, vec4_one, vec4_two, vec4_three]

private theorem eval_foOset_iff (w : Word) :
    ∀ (i : ℕ) {s : ℕ} (xs : Fin s → Fin w.len) (x₁ x₂ : Fin s),
      (foOset i x₁ x₂).Eval w xs ↔ FoOsetAt w i (xs x₁) (xs x₂)
  | 0, _, xs, x₁, x₂ => by simp [FoOsetAt, foOset_zero, FOFormula.Eval, eval_foSucc, vec2]
  | i + 1, _, xs, x₁, x₂ => by
    rw [FoOsetAt, foOset_succ, foOset_succ]
    simp only [FOFormula.Eval, eval_foCore, FOFormula.eval_rename, comp_quadVars, eval_foSet_iff,
      eval_foIn_iff, eval_foLt_iff, snoc4_zero, snoc4_one, snoc4_two, snoc4_three,
      Fin.snoc_castSucc, Fin.snoc_last, vec2_zero, vec2_one]
    refine and_congr (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
      (forall_congr' fun y ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
        exists_congr fun z ↦ and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
          (or_congr (and_congr Iff.rfl ?_) (and_congr Iff.rfl ?_)))))))) Iff.rfl <;>
      (rw [eval_foOset_iff w i, eval_foOset_iff w i]; simp only [Fin.snoc_castSucc, Fin.snoc_last])

private theorem eval_foAdd_iff (w : Word) :
    ∀ (i : ℕ) {s : ℕ} (xs : Fin s → Fin w.len) (x₁ x₂ y₁ y₂ z₁ z₂ : Fin s),
      (foAdd i x₁ x₂ y₁ y₂ z₁ z₂).Eval w xs ↔
        FoAddAt w i (xs x₁) (xs x₂) (xs y₁) (xs y₂) (xs z₁) (xs z₂)
  | 0, _, _, _, _, _, _, _, _ => Iff.rfl
  | i + 1, _, xs, x₁, x₂, y₁, y₂, z₁, z₂ => by
    rw [FoAddAt, foAdd_succ, foAdd_succ]
    simp only [FOFormula.Eval, FOFormula.eval_rename, comp_quadVars, eval_foSet_iff, eval_foIn_iff,
      eval_foSim_iff, snoc4_zero, snoc4_one, snoc4_two, snoc4_three, Fin.snoc_castSucc,
      Fin.snoc_last, vec6_zero, vec6_one, vec6_two, vec6_three, vec6_four, vec6_five]

private theorem eval_foUniv_iff (w : Word) :
    ∀ (i : ℕ) {s : ℕ} (xs : Fin s → Fin w.len) (x₁ x₂ : Fin s),
      (foUniv i x₁ x₂).Eval w xs ↔ FoUnivAt w i (xs x₁) (xs x₂)
  | 0, _, xs, x₁, x₂ => eval_foSet_iff w 0 xs x₁ x₂
  | i + 1, _, xs, x₁, x₂ => by
    rw [FoUnivAt, foUniv_succ, foUniv_succ]
    simp only [FOFormula.Eval, FOFormula.eval_rename, comp_hexVars, eval_foOset_iff, eval_foSet_iff,
      eval_foIn_iff, eval_foSucc, eval_foAdd_iff, snoc6_zero, snoc6_one, snoc6_two, snoc6_three,
      snoc6_four, snoc6_five, Fin.snoc_castSucc, Fin.snoc_last, vec2_zero, vec2_one]
    refine and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun b₁ ↦ exists_congr fun b₂ ↦
      and_congr ?_ Iff.rfl))
    rw [eval_foUniv_iff w i, eval_foUniv_iff w i]; simp only [Fin.snoc_castSucc, Fin.snoc_last]

private theorem eval_foUnivUnordered_iff (w : Word) :
    ∀ (i : ℕ) {s : ℕ} (xs : Fin s → Fin w.len) (x₁ x₂ : Fin s),
      (foUnivUnordered i x₁ x₂).Eval w xs ↔ FoUnivUnorderedAt w i (xs x₁) (xs x₂)
  | 0, _, xs, x₁, x₂ => eval_foSet_iff w 0 xs x₁ x₂
  | i + 1, _, xs, x₁, x₂ => by
    rw [FoUnivUnorderedAt, foUnivUnordered_succ, foUnivUnordered_succ]
    simp only [FOFormula.Eval, FOFormula.eval_rename, comp_hexVars, eval_foSet_iff, eval_foIn_iff,
      eval_foSucc, eval_foAdd_iff, snoc6_zero, snoc6_one, snoc6_two, snoc6_three, snoc6_four,
      snoc6_five, Fin.snoc_castSucc, Fin.snoc_last, vec2_zero, vec2_one]
    refine and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun b₁ ↦ exists_congr fun b₂ ↦
      and_congr ?_ Iff.rfl))
    rw [eval_foUnivUnordered_iff w i, eval_foUnivUnordered_iff w i]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]

private theorem isDyckPrime_of_foSetAt {w : Word} {i : ℕ} {a b : Fin w.len}
    (h : FoSetAt w i a b) : IsDyckPrime w a.val b.val :=
  isDyckPrime_foSet w i (vec2 a b) ⟨0, by omega⟩ ⟨1, by omega⟩ h

/-- Finite set of level-`i` brace pairs `(p₁, p₂)` that are immediate elements of `[a, b]`. -/
noncomputable def elemPairs (w : Word) (i : ℕ) (a b : Fin w.len) :
    Finset (Fin w.len × Fin w.len) :=
  @Finset.filter (Fin w.len × Fin w.len) (fun p ↦ FoSetAt w i p.1 p.2 ∧ FoInAt w i p.1 p.2 a b)
    (Classical.decPred _) Finset.univ

private theorem mem_elemPairs {w : Word} {i : ℕ} {a b : Fin w.len} {p : Fin w.len × Fin w.len} :
    p ∈ elemPairs w i a b ↔ FoSetAt w i p.1 p.2 ∧ FoInAt w i p.1 p.2 a b := by
  simp [elemPairs]

/-- Recursive decoding of an interval `[a, b]` in `w` as an element of `HFSet (i + 1)`. -/
noncomputable def decodeSet (w : Word) : ∀ (i : ℕ), Fin w.len → Fin w.len → HFSet (i + 1)
  | 0, _, _ => ∅
  | i + 1, a, b =>
    (elemPairs w i a b).image fun p ↦ decodeSet w i p.1 p.2

private theorem mem_decodeSet_succ (w : Word) (i : ℕ) (a b : Fin w.len) (x : HFSet (i + 1)) :
    x ∈ decodeSet w (i + 1) a b ↔
      ∃ p₁ p₂ : Fin w.len,
        FoSetAt w i p₁ p₂ ∧ FoInAt w i p₁ p₂ a b ∧ decodeSet w i p₁ p₂ = x := by
  simp only [decodeSet, elemPairs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Prod.exists, and_assoc]

private theorem exists_topElem_covering {w : Word} {i : ℕ} {a b y : Fin w.len}
    (hset : FoSetAt w (i + 1) a b) (hya : a < y) (hyb : y < b) :
    ∃ p₁ p₂ : Fin w.len,
      FoSetAt w i p₁ p₂ ∧ FoInAt w i p₁ p₂ a b ∧ p₁ ≤ y ∧ y ≤ p₂ := by
  classical
  have hcore := hset
  rw [FoSetAt, foSet_succ, eval_foCore] at hcore
  simp only [eval_foSet_iff, Fin.snoc_castSucc, Fin.snoc_last, vec2_zero, vec2_one] at hcore
  obtain ⟨_, _, _, hcov⟩ := hcore
  obtain ⟨z, hza, hzb, _, hcase⟩ := hcov y hya hyb
  have hex₀ : ∃ u v : Fin w.len, FoSetAt w i u v ∧ a < u ∧ u ≤ y ∧ y ≤ v ∧ v < b := by
    rcases hcase with ⟨hyz, hsu⟩ | ⟨hzy, hsu⟩
    · exact ⟨y, z, hsu, hya, le_rfl, hyz.le, hzb⟩
    · exact ⟨z, y, hsu, hza, hzy.le, le_rfl, hyb⟩
  let C : Finset (Fin w.len × Fin w.len) :=
    Finset.univ.filter fun p ↦ FoSetAt w i p.1 p.2 ∧ a < p.1 ∧ p.1 ≤ y ∧ y ≤ p.2 ∧ p.2 < b
  have hC_ne : C.Nonempty := by
    obtain ⟨u, v, h1, h2, h3, h4, h5⟩ := hex₀
    exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3, h4, h5⟩⟩
  obtain ⟨p, hpC, hpmax⟩ := C.exists_max_image (fun p ↦ p.2.val - p.1.val) hC_ne
  obtain ⟨_, hp_set, hpa, hp1y, hpy2, hpb⟩ := Finset.mem_filter.mp hpC
  have hdp_p := isDyckPrime_of_foSetAt hp_set
  refine ⟨p.1, p.2, hp_set, (foInAt_iff w i p.1 p.2 a b).mpr ⟨hpa, hdp_p.1, hpb, ?_⟩, hp1y, hpy2⟩
  rintro ⟨z₁, z₂, hz_set, haz₁, hz₁p, hpz₂, hz₂b⟩
  have hle := hpmax (z₁, z₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_set, haz₁,
    le_trans hz₁p.le hp1y, le_trans hpy2 hpz₂.le, hz₂b⟩)
  dsimp only at hle
  have hz₁_lt : z₁.val < p.1.val := hz₁p
  have hp₂_lt : p.2.val < z₂.val := hpz₂
  omega

private theorem topElem_maximal_in {w : Word} {i : ℕ} {a b p₁ p₂ z₁ z₂ : Fin w.len}
    (hp_set : FoSetAt w i p₁ p₂) (hp_in : FoInAt w i p₁ p₂ a b)
    (hz_set : FoSetAt w i z₁ z₂) (hza : a < z₁) (hzb : z₂ < b)
    (hz1 : z₁ ≤ p₁) (hz2 : p₂ ≤ z₂) :
    z₁ = p₁ ∧ z₂ = p₂ := by
  have hdpp := isDyckPrime_of_foSetAt hp_set
  have hdpz := isDyckPrime_of_foSetAt hz_set
  have hin := (foInAt_iff w i p₁ p₂ a b).mp hp_in
  rcases eq_or_lt_of_le hz1 with rfl | hz1_lt
  · exact ⟨rfl, Fin.ext (dyckPrime_eq_of_left_eq hdpz hdpp)⟩
  · rcases eq_or_lt_of_le hz2 with rfl | hz2_lt
    · exact ⟨Fin.ext (dyckPrime_eq_of_right_eq hdpz hdpp), rfl⟩
    · exact absurd ⟨z₁, z₂, hz_set, hza, hz1_lt, hz2_lt, hzb⟩ hin.2.2.2

private theorem topElem_disjoint {w : Word} {i : ℕ} {a b p₁ p₂ q₁ q₂ : Fin w.len}
    (hp_set : FoSetAt w i p₁ p₂) (hp_in : FoInAt w i p₁ p₂ a b)
    (hq_set : FoSetAt w i q₁ q₂) (hq_in : FoInAt w i q₁ q₂ a b) :
    (p₁ = q₁ ∧ p₂ = q₂) ∨ p₂ < q₁ ∨ q₂ < p₁ := by
  have hdpp := isDyckPrime_of_foSetAt hp_set
  have hdpq := isDyckPrime_of_foSetAt hq_set
  have hinp := (foInAt_iff w i p₁ p₂ a b).mp hp_in
  have hinq := (foInAt_iff w i q₁ q₂ a b).mp hq_in
  rcases dyckPrime_disjoint_or_nested hdpp hdpq with h1 | h2 | ⟨h3a, h3b⟩ | ⟨h4a, h4b⟩
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h2)
  · obtain ⟨e1, e2⟩ := topElem_maximal_in hq_set hq_in hp_set hinp.1 hinp.2.2.1 h3a h3b
    exact Or.inl ⟨e1, e2⟩
  · obtain ⟨e1, e2⟩ := topElem_maximal_in hp_set hp_in hq_set hinq.1 hinq.2.2.1 h4a h4b
    exact Or.inl ⟨e1.symm, e2.symm⟩

/-! ### Semantic Soundness of $\sim_i$, $\prec_i$, $\mathtt{oset}_i$, $\mathtt{add}_i$, and $V_i$ -/

private theorem foSimAt_and_foLtAt_iff (w : Word) :
    ∀ (i : ℕ) (a b c d : Fin w.len),
      FoSetAt w i a b → FoSetAt w i c d →
        (FoSimAt w i a b c d ↔ decodeSet w i a b = decodeSet w i c d) ∧
          (FoLtAt w i a b c d ↔ HFSet.lt (decodeSet w i a b) (decodeSet w i c d))
  | 0, a, b, c, d, _, _ => by
    refine ⟨?_, ?_⟩
    · simp only [FoSimAt, foSim_zero, FOFormula.Eval, decodeSet, iff_self]
    · simp only [FoLtAt, foLt_zero, FOFormula.Eval, decodeSet]
      exact ⟨False.elim, fun h ↦ hfSet_lt_irrefl ∅ h⟩
  | i + 1, a, b, c, d, _, _ => by
    have ih := foSimAt_and_foLtAt_iff w i
    have hsim : FoSimAt w (i + 1) a b c d ↔ decodeSet w (i + 1) a b = decodeSet w (i + 1) c d := by
      rw [FoSimAt, foSim_succ]
      simp only [FOFormula.Eval, FOFormula.eval_rename, comp_quadVars, eval_foSet_iff,
        eval_foIn_iff, eval_foSim_iff, snoc4_zero, snoc4_one, snoc4_two, snoc4_three,
        Fin.snoc_castSucc, Fin.snoc_last, vec4_zero, vec4_one, vec4_two, vec4_three]
      constructor
      · intro h; ext u; rw [mem_decodeSet_succ, mem_decodeSet_succ]
        constructor
        · rintro ⟨p₁, p₂, hp_set, hp_in, rfl⟩
          obtain ⟨q₁, q₂, hq_set, hq_in_ab, _, hq_sim⟩ := h p₁ p₂ hp_set
          exact ⟨q₁, q₂, hq_set, hq_in_ab hp_in, ((ih p₁ p₂ q₁ q₂ hp_set hq_set).1.mp hq_sim).symm⟩
        · rintro ⟨p₁, p₂, hp_set, hp_in, rfl⟩
          obtain ⟨q₁, q₂, hq_set, _, hq_in_cd, hq_sim⟩ := h p₁ p₂ hp_set
          exact ⟨q₁, q₂, hq_set, hq_in_cd hp_in, ((ih p₁ p₂ q₁ q₂ hp_set hq_set).1.mp hq_sim).symm⟩
      · intro heq p₁ p₂ hp_set
        by_cases hpin_x : FoInAt w i p₁ p₂ a b <;> by_cases hpin_y : FoInAt w i p₁ p₂ c d
        · exact ⟨p₁, p₂, hp_set, fun _ ↦ hpin_y, fun _ ↦ hpin_x,
            (ih p₁ p₂ p₁ p₂ hp_set hp_set).1.mpr rfl⟩
        · have hmem : decodeSet w i p₁ p₂ ∈ decodeSet w (i + 1) c d :=
            heq ▸ (mem_decodeSet_succ w i a b _).mpr ⟨p₁, p₂, hp_set, hpin_x, rfl⟩
          obtain ⟨q₁, q₂, hq_set, hq_in, hq_eq⟩ := (mem_decodeSet_succ w i c d _).mp hmem
          exact ⟨q₁, q₂, hq_set, fun _ ↦ hq_in, fun h ↦ absurd h hpin_y,
            (ih p₁ p₂ q₁ q₂ hp_set hq_set).1.mpr hq_eq.symm⟩
        · have hmem : decodeSet w i p₁ p₂ ∈ decodeSet w (i + 1) a b :=
            heq.symm ▸ (mem_decodeSet_succ w i c d _).mpr ⟨p₁, p₂, hp_set, hpin_y, rfl⟩
          obtain ⟨q₁, q₂, hq_set, hq_in, hq_eq⟩ := (mem_decodeSet_succ w i a b _).mp hmem
          exact ⟨q₁, q₂, hq_set, fun h ↦ absurd h hpin_x, fun _ ↦ hq_in,
            (ih p₁ p₂ q₁ q₂ hp_set hq_set).1.mpr hq_eq.symm⟩
        · exact ⟨p₁, p₂, hp_set, fun h ↦ absurd h hpin_x, fun h ↦ absurd h hpin_y,
            (ih p₁ p₂ p₁ p₂ hp_set hp_set).1.mpr rfl⟩
    refine ⟨hsim, ?_⟩
    rw [FoLtAt, foLt_succ]
    simp only [FOFormula.Eval, FOFormula.eval_rename, comp_quadVars, eval_foSet_iff, eval_foIn_iff,
      eval_foSim_iff, eval_foLt_iff, snoc4_zero, snoc4_one, snoc4_two, snoc4_three,
      Fin.snoc_castSucc, Fin.snoc_last, vec4_zero, vec4_one, vec4_two, vec4_three]
    constructor
    · rintro ⟨z₁, z₂, hz_set, hz_in, hall⟩
      refine ⟨decodeSet w i z₁ z₂, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, fun u hu ↦ ?_⟩
      · exact (mem_decodeSet_succ w i c d _).mpr ⟨z₁, z₂, hz_set, hz_in, rfl⟩
      · intro hmemA
        obtain ⟨p₁, p₂, hp_set, hp_in, hp_eq⟩ := (mem_decodeSet_succ w i a b _).mp hmemA
        exact (hall p₁ p₂ ⟨hp_set, hp_in⟩).1 ((ih p₁ p₂ z₁ z₂ hp_set hz_set).1.mpr hp_eq)
      · rcases Finset.mem_sdiff.mp hu with ⟨huA, huB⟩
        obtain ⟨p₁, p₂, hp_set, hp_in, rfl⟩ := (mem_decodeSet_succ w i a b _).mp huA
        have hlt_f := (hall p₁ p₂ ⟨hp_set, hp_in⟩).2 fun q₁ q₂ ⟨hq_set, hq_in⟩ hsim_pq ↦
          huB ((mem_decodeSet_succ w i c d _).mpr ⟨q₁, q₂, hq_set, hq_in,
            ((ih p₁ p₂ q₁ q₂ hp_set hq_set).1.mp hsim_pq).symm⟩)
        exact (ih p₁ p₂ z₁ z₂ hp_set hz_set).2.mp hlt_f
    · rintro ⟨z, hz, hall⟩
      rcases Finset.mem_sdiff.mp hz with ⟨hzB, hzA⟩
      obtain ⟨z₁, z₂, hz_set, hz_in, rfl⟩ := (mem_decodeSet_succ w i c d _).mp hzB
      refine ⟨z₁, z₂, hz_set, hz_in, fun p₁ p₂ ⟨hp_set, hp_in⟩ ↦ ⟨?_, ?_⟩⟩
      · intro hsim_pz
        exact hzA ((mem_decodeSet_succ w i a b _).mpr ⟨p₁, p₂, hp_set, hp_in,
          (ih p₁ p₂ z₁ z₂ hp_set hz_set).1.mp hsim_pz⟩)
      · intro hnotB
        have huA : decodeSet w i p₁ p₂ ∈ decodeSet w (i + 1) a b :=
          (mem_decodeSet_succ w i a b _).mpr ⟨p₁, p₂, hp_set, hp_in, rfl⟩
        have huB : decodeSet w i p₁ p₂ ∉ decodeSet w (i + 1) c d := by
          intro hmemB
          obtain ⟨q₁, q₂, hq_set, hq_in, hq_eq⟩ := (mem_decodeSet_succ w i c d _).mp hmemB
          exact hnotB q₁ q₂ ⟨hq_set, hq_in⟩ ((ih p₁ p₂ q₁ q₂ hp_set hq_set).1.mpr hq_eq.symm)
        exact (ih p₁ p₂ z₁ z₂ hp_set hz_set).2.mpr (hall _ (Finset.mem_sdiff.mpr ⟨huA, huB⟩))

private theorem foSimAt_iff {w : Word} {i : ℕ} {a b c d : Fin w.len}
    (hab : FoSetAt w i a b) (hcd : FoSetAt w i c d) :
    FoSimAt w i a b c d ↔ decodeSet w i a b = decodeSet w i c d :=
  (foSimAt_and_foLtAt_iff w i a b c d hab hcd).1

private theorem foLtAt_iff {w : Word} {i : ℕ} {a b c d : Fin w.len}
    (hab : FoSetAt w i a b) (hcd : FoSetAt w i c d) :
    FoLtAt w i a b c d ↔ HFSet.lt (decodeSet w i a b) (decodeSet w i c d) :=
  (foSimAt_and_foLtAt_iff w i a b c d hab hcd).2

private theorem foSetAt_of_foOsetAt {w : Word} :
    ∀ {i : ℕ} {a b : Fin w.len}, FoOsetAt w i a b → FoSetAt w i a b
  | 0, _, _, h => h
  | i + 1, a, b, h => by
    rw [FoOsetAt, foOset_succ] at h
    simp only [FOFormula.Eval, eval_foCore, eval_foOset_iff, Fin.snoc_castSucc, Fin.snoc_last,
      vec2_zero, vec2_one] at h
    rw [FoSetAt, foSet_succ, eval_foCore]
    simp only [eval_foSet_iff, Fin.snoc_castSucc, Fin.snoc_last, vec2_zero, vec2_one]
    obtain ⟨⟨hab, hla, hrb, hcov⟩, _⟩ := h
    refine ⟨hab, hla, hrb, fun y hy1 hy2 ↦ ?_⟩
    obtain ⟨z, hz1, hz2, hyz, hcase⟩ := hcov y hy1 hy2
    exact ⟨z, hz1, hz2, hyz, hcase.imp (fun ⟨hlt, ho⟩ ↦ ⟨hlt, foSetAt_of_foOsetAt ho⟩)
      (fun ⟨hgt, ho⟩ ↦ ⟨hgt, foSetAt_of_foOsetAt ho⟩)⟩

private theorem list_eq_of_perm_of_pairwise {i : ℕ} :
    ∀ {L₁ L₂ : List (HFSet (i + 1))},
      L₁.Perm L₂ → L₁.Pairwise (@HFSet.le (i + 1)) → L₂.Pairwise (@HFSet.le (i + 1)) →
      L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, hperm, _, _ => by simp at hperm
  | _ :: _, [], hperm, _, _ => by simp at hperm
  | x :: xs, y :: ys, hperm, hpw1, hpw2 => by
    have hxy : HFSet.le x y := by
      rcases List.mem_cons.mp (hperm.mem_iff.mpr List.mem_cons_self) with rfl | hmem
      · exact Or.inl rfl
      · exact (List.pairwise_cons.mp hpw1).1 y hmem
    have hyx : HFSet.le y x := by
      rcases List.mem_cons.mp (hperm.mem_iff.mp List.mem_cons_self) with rfl | hmem
      · exact Or.inl rfl
      · exact (List.pairwise_cons.mp hpw2).1 x hmem
    have heq : x = y := @Std.Antisymm.antisymm _ (@HFSet.le (i + 1)) _ x y hxy hyx
    subst heq
    rw [list_eq_of_perm_of_pairwise ((List.perm_cons x).mp hperm)
      (List.pairwise_cons.mp hpw1).2 (List.pairwise_cons.mp hpw2).2]

private theorem sound_foOset (w : Word) :
    ∀ (i : ℕ) (a b : Fin w.len),
      FoOsetAt w i a b →
        FoSetAt w i a b ∧
          subword w a.val b.val = (encodeSet i (decodeSet w i a b)).letters
  | 0, a, b, h => by
    refine ⟨h, ?_⟩
    simp only [FoOsetAt, foOset_zero, FOFormula.Eval, eval_foSucc, vec2_zero, vec2_one] at h
    obtain ⟨⟨hla, hrb⟩, hsucc⟩ := h
    have hab : a.val < b.val := by omega
    rw [← subword_concat (w := w) (a := a.val) (m := a.val) (b := b.val) le_rfl hab,
      subword_singleton w a, ← hsucc, subword_singleton w b, hla, hrb]
    rfl
  | i + 1, a, b, h => by
    have hset := foSetAt_of_foOsetAt h
    refine ⟨hset, ?_⟩
    have hcore_and_ord := h
    rw [FoOsetAt, foOset_succ] at hcore_and_ord
    simp only [FOFormula.Eval, eval_foCore, FOFormula.eval_rename, comp_quadVars, eval_foOset_iff,
      eval_foSet_iff, eval_foIn_iff, eval_foLt_iff, snoc4_zero, snoc4_one, snoc4_two, snoc4_three,
      Fin.snoc_castSucc, Fin.snoc_last, vec2_zero, vec2_one] at hcore_and_ord
    obtain ⟨⟨hab, hla, hrb, hcov⟩, hord⟩ := hcore_and_ord
    have htop_enc : ∀ p₁ p₂ : Fin w.len,
        FoSetAt w i p₁ p₂ → FoInAt w i p₁ p₂ a b →
          subword w p₁.val p₂.val = (encodeSet i (decodeSet w i p₁ p₂)).letters := by
      intro p₁ p₂ hp_set hp_in
      have hin := (foInAt_iff w i p₁ p₂ a b).mp hp_in
      obtain ⟨z, _, _, _, hcase⟩ := hcov p₁ (by change a.val < p₁.val; omega)
        (by change p₁.val < b.val; omega)
      have hdpp := isDyckPrime_of_foSetAt hp_set
      rcases hcase with ⟨_, ho⟩ | ⟨_, ho⟩
      · have hdpz := isDyckPrime_of_foSetAt (foSetAt_of_foOsetAt ho)
        have heq_r : z = p₂ := Fin.ext (dyckPrime_eq_of_left_eq hdpz hdpp)
        subst heq_r; exact (sound_foOset w i p₁ z ho).2
      · have hdpz := isDyckPrime_of_foSetAt (foSetAt_of_foOsetAt ho)
        exfalso
        rcases dyckPrime_disjoint_or_nested hdpz hdpp with h1 | h2 | ⟨_, h3⟩ | ⟨_, h4⟩ <;> omega
    let IsBoundary (k : ℕ) : Prop :=
      a.val + 1 ≤ k ∧ k ≤ b.val ∧
        ∀ p₁ p₂ : Fin w.len, FoSetAt w i p₁ p₂ → FoInAt w i p₁ p₂ a b →
          ¬ (p₁.val < k ∧ k ≤ p₂.val)
    have hB_ind : ∀ d k : ℕ, b.val - k = d → IsBoundary k →
        ∃ L : List (HFSet (i + 1)), L.Pairwise (@HFSet.lt (i + 1)) ∧
          (∀ u : HFSet (i + 1), u ∈ L ↔ ∃ p₁ p₂ : Fin w.len, FoSetAt w i p₁ p₂ ∧
            FoInAt w i p₁ p₂ a b ∧ k ≤ p₁.val ∧ decodeSet w i p₁ p₂ = u) ∧
          subword w k (b.val - 1) = L.flatMap (fun u ↦ (encodeSet i u).letters) := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro k hk_eq ⟨hk1, hkb, hB⟩
        rcases eq_or_lt_of_le hkb with rfl | hlt
        · refine ⟨[], List.Pairwise.nil, fun u ↦ ⟨by simp, ?_⟩, ?_⟩
          · rintro ⟨p₁, p₂, hp_set, hp_in, hkp1, _⟩
            have hin := (foInAt_iff w i p₁ p₂ a b).mp hp_in
            have hp12 := (isDyckPrime_of_foSetAt hp_set).1
            have hp2b : p₂.val < b.val := hin.2.2.1; omega
          · simp [subword_of_gt (by omega : b.val - 1 < b.val)]
        · obtain ⟨p₁, p₂, hp_set, hp_in, hp1k, hkp2⟩ :=
            exists_topElem_covering (y := ⟨k, by omega⟩) hset
              (by change a.val < k; omega) (by change k < b.val; omega)
          have hp1_eq : p₁.val = k := by
            have := hB p₁ p₂ hp_set hp_in
            have : p₁.val ≤ k := hp1k; have : k ≤ p₂.val := hkp2; omega
          have hdpp := isDyckPrime_of_foSetAt hp_set
          have hinp := (foInAt_iff w i p₁ p₂ a b).mp hp_in
          have hB_next : IsBoundary (p₂.val + 1) := by
            refine ⟨by omega, by omega, fun q₁ q₂ hq_set hq_in hcross ↦ ?_⟩
            rcases topElem_disjoint hp_set hp_in hq_set hq_in with ⟨rfl, rfl⟩ | h1 | h2
            · omega
            · have : p₂.val < q₁.val := h1; omega
            · have : q₂.val < p₁.val := h2; omega
          obtain ⟨L', hL'_pw, hL'_mem, hL'_sub⟩ :=
            ih (b.val - (p₂.val + 1)) (by omega) (p₂.val + 1) rfl hB_next
          refine ⟨decodeSet w i p₁ p₂ :: L', List.pairwise_cons.mpr ⟨fun u hu ↦ ?_, hL'_pw⟩,
            fun u ↦ ?_, ?_⟩
          · obtain ⟨q₁, q₂, hq_set, hq_in, hq1_ge, rfl⟩ := (hL'_mem u).mp hu
            exact (foLtAt_iff hp_set hq_set).mp (hord p₁ p₂ q₁ q₂ ⟨⟨hp_set, hq_set⟩,
              ⟨hp_in, hq_in⟩, by change p₁.val < q₁.val; omega⟩)
          · simp only [List.mem_cons, hL'_mem]
            refine ⟨?_, ?_⟩
            · rintro (rfl | ⟨q₁, q₂, hq_set, hq_in, hq1_ge, rfl⟩)
              · exact ⟨p₁, p₂, hp_set, hp_in, by omega, rfl⟩
              · exact ⟨q₁, q₂, hq_set, hq_in, by omega, rfl⟩
            · rintro ⟨q₁, q₂, hq_set, hq_in, hq1_ge, rfl⟩
              rcases topElem_disjoint hp_set hp_in hq_set hq_in with ⟨rfl, rfl⟩ | h1 | h2
              · exact Or.inl rfl
              · exact Or.inr ⟨q₁, q₂, hq_set, hq_in,
                  by have : p₂.val < q₁.val := h1; omega, rfl⟩
              · have : q₂.val < p₁.val := h2
                have : q₁.val < q₂.val := (isDyckPrime_of_foSetAt hq_set).1; omega
          · rw [List.flatMap_cons, ← htop_enc p₁ p₂ hp_set hp_in, ← hL'_sub]
            rcases eq_or_lt_of_le (show p₂.val ≤ b.val - 1 by omega) with hp2b | hp2b
            · rw [hp1_eq, hp2b, subword_of_gt (by omega : b.val - 1 < b.val - 1 + 1),
                List.append_nil]
            · rw [← hp1_eq]; exact (subword_concat hdpp.1.le hp2b).symm
    have hB_start : IsBoundary (a.val + 1) := by
      refine ⟨le_rfl, hab, fun p₁ p₂ _ hp_in _ ↦ ?_⟩
      have : a.val < p₁.val := ((foInAt_iff w i p₁ p₂ a b).mp hp_in).1; omega
    obtain ⟨L, hL_pw, hL_mem, hL_sub⟩ := hB_ind (b.val - (a.val + 1)) (a.val + 1) rfl hB_start
    have hL_nd : L.Nodup := hL_pw.imp fun h ↦ by rintro rfl; exact hfSet_lt_irrefl _ h
    have hperm : L.Perm ((decodeSet w (i + 1) a b).sort (@HFSet.le (i + 1))) := by
      refine (List.perm_ext_iff_of_nodup hL_nd (Finset.sort_nodup _ _)).mpr fun u ↦ ?_
      rw [hL_mem, Finset.mem_sort, mem_decodeSet_succ]
      exact ⟨fun ⟨p₁, p₂, h1, h2, _, h3⟩ ↦ ⟨p₁, p₂, h1, h2, h3⟩,
        fun ⟨p₁, p₂, h1, h2, h3⟩ ↦ ⟨p₁, p₂, h1, h2, by
          have : a.val < p₁.val := ((foInAt_iff w i p₁ p₂ a b).mp h2).1; omega, h3⟩⟩
    have hsort_eq : L = (decodeSet w (i + 1) a b).sort (@HFSet.le (i + 1)) :=
      list_eq_of_perm_of_pairwise hperm (hL_pw.imp fun h ↦ Or.inr h) (Finset.pairwise_sort _ _)
    rw [letters_encodeSet_succ, ← hsort_eq, ← hL_sub]
    rcases eq_or_lt_of_le (show a.val + 1 ≤ b.val by omega) with hb1 | hab1
    · have hemp : subword w (a.val + 1) (b.val - 1) = [] := subword_of_gt (by omega)
      have hsub := subword_concat (w := w) (a := a.val) (m := a.val) (b := b.val) le_rfl (by omega)
      rw [hb1, subword_singleton w a, subword_singleton w b, hla, hrb] at hsub
      rw [hemp, List.nil_append]; exact hsub.symm
    · have hsub1 := subword_concat (w := w) (a := a.val) (m := a.val) (b := b.val - 1)
        le_rfl (by omega)
      have hsub2 := subword_concat (w := w) (a := a.val) (m := b.val - 1) (b := b.val)
        (by omega) (by omega)
      have hbm : b.val - 1 + 1 = b.val := by omega
      rw [hbm, ← hsub1, subword_singleton w a, subword_singleton w b,
        hla, hrb, List.append_assoc] at hsub2
      exact hsub2.symm

private theorem sound_foAdd {w : Word} {i : ℕ} {x₁ x₂ y₁ y₂ z₁ z₂ : Fin w.len}
    (hx : FoSetAt w (i + 1) x₁ x₂) (hy : FoSetAt w (i + 1) y₁ y₂)
    (hz : FoSetAt w i z₁ z₂) (hadd : FoAddAt w (i + 1) x₁ x₂ y₁ y₂ z₁ z₂) :
    decodeSet w (i + 1) x₁ x₂ = insert (decodeSet w i z₁ z₂) (decodeSet w (i + 1) y₁ y₂) := by
  have _ := hx; have _ := hy
  simp only [FoAddAt, foAdd_succ, FOFormula.Eval, FOFormula.eval_rename, comp_quadVars,
    eval_foSet_iff, eval_foIn_iff, eval_foSim_iff, snoc4_zero, snoc4_one, snoc4_two, snoc4_three,
    Fin.snoc_castSucc, Fin.snoc_last, vec6_zero, vec6_one, vec6_two, vec6_three, vec6_four,
    vec6_five] at hadd
  obtain ⟨hsub_yx, c₁, c₂, hc_set, hc_in, hc_sim, hrest⟩ := hadd
  ext u
  rw [Finset.mem_insert, mem_decodeSet_succ, mem_decodeSet_succ]
  constructor
  · rintro ⟨d₁, d₂, hd_set, hd_in, rfl⟩
    by_cases hdc : d₁ = c₁
    · subst hdc
      have hd2 : d₂ = c₂ := Fin.ext (dyckPrime_eq_of_left_eq
        (isDyckPrime_of_foSetAt hd_set) (isDyckPrime_of_foSetAt hc_set))
      subst hd2; exact Or.inl ((foSimAt_iff hd_set hz).mp hc_sim)
    · obtain ⟨e₁, e₂, he_set, he_in, he_sim⟩ := hrest d₁ d₂ ⟨⟨hd_set, hd_in⟩, hdc⟩
      exact Or.inr ⟨e₁, e₂, he_set, he_in, (foSimAt_iff he_set hd_set).mp he_sim⟩
  · rintro (rfl | ⟨a₁, a₂, ha_set, ha_in, rfl⟩)
    · exact ⟨c₁, c₂, hc_set, hc_in, (foSimAt_iff hc_set hz).mp hc_sim⟩
    · obtain ⟨b₁, b₂, hb_set, hb_in, hb_sim⟩ := hsub_yx a₁ a₂ ⟨ha_set, ha_in⟩
      exact ⟨b₁, b₂, hb_set, hb_in, ((foSimAt_iff ha_set hb_set).mp hb_sim).symm⟩

private theorem foSetAt_of_foUnivUnorderedAt {w : Word} :
    ∀ {i : ℕ} {a b : Fin w.len}, FoUnivUnorderedAt w i a b → FoSetAt w i a b
  | 0, _, _, h => h
  | i + 1, a, b, h => by
    simp only [FoUnivUnorderedAt, foUnivUnordered_succ, FOFormula.Eval, eval_foSet_iff] at h
    exact h.1

private theorem foSetAt_and_decodeSet_of_foSetAt_zero {w : Word} {a₁ a₂ : Fin w.len}
    (h0 : FoSetAt w 0 a₁ a₂) :
    ∀ m : ℕ, FoSetAt w m a₁ a₂ ∧ decodeSet w m a₁ a₂ = ∅
  | 0 => ⟨h0, rfl⟩
  | m + 1 => by
    have hcore := h0
    simp only [FoSetAt, foSet_zero, FOFormula.Eval, eval_foSucc, vec2_zero, vec2_one] at hcore
    obtain ⟨⟨hla, hrb⟩, hsucc⟩ := hcore
    refine ⟨?_, ?_⟩
    · rw [FoSetAt, foSet_succ]
      simp only [eval_foCore, eval_foSet_iff, Fin.snoc_castSucc, Fin.snoc_last, vec2_zero,
        vec2_one]
      exact ⟨by change a₁.val < a₂.val; omega, hla, hrb, fun y hy1 hy2 ↦ by
        have : a₁.val < y.val := hy1; have : y.val < a₂.val := hy2; omega⟩
    · ext u; simp only [Finset.notMem_empty, iff_false]; rw [mem_decodeSet_succ]
      rintro ⟨p₁, p₂, _, hp_in, _⟩
      have hin := (foInAt_iff w m p₁ p₂ a₁ a₂).mp hp_in
      have : a₁.val < p₁.val := hin.1; have : p₁.val < p₂.val := hin.2.1
      have : p₂.val < a₂.val := hin.2.2.1; omega

private theorem sound_foUnivUnordered (w : Word) :
    ∀ (i : ℕ) (a b : Fin w.len),
      FoUnivUnorderedAt w i a b →
        FoSetAt w i a b ∧ decodeSet w i a b = (Finset.univ : HFSet (i + 1))
  | 0, _, _, h => ⟨h, Finset.ext fun x ↦ x.elim⟩
  | i + 1, x₁, x₂, h => by
    have hx := foSetAt_of_foUnivUnorderedAt h
    refine ⟨hx, ?_⟩
    rw [FoUnivUnorderedAt, foUnivUnordered_succ] at h
    simp only [FOFormula.Eval, FOFormula.eval_rename, comp_hexVars, eval_foSet_iff, eval_foIn_iff,
      eval_foSucc, eval_foUnivUnordered_iff, eval_foAdd_iff, Fin.snoc_castSucc, Fin.snoc_last,
      vec2_zero, vec2_one, snoc6_zero, snoc6_one, snoc6_two, snoc6_three, snoc6_four,
      snoc6_five] at h
    obtain ⟨_, ⟨a₁, a₂, ha_set, hxa_succ⟩, b₁, b₂, hb_univ, _, hstep⟩ := h
    obtain ⟨hb_set, hb_eq⟩ := sound_foUnivUnordered w i b₁ b₂ hb_univ
    have hdp_x := isDyckPrime_of_foSetAt hx
    have hdp_a := isDyckPrime_of_foSetAt ha_set
    have hxa_lt : x₁ < a₁ := by change x₁.val < a₁.val; omega
    have ha2_lt : a₂ < x₂ := by
      by_contra hle
      have hx2_le : x₂.val ≤ a₂.val := Nat.not_lt.mp hle
      have hx1a1 : x₁.val < a₁.val := hxa_lt
      have ha12 : a₁.val < a₂.val := hdp_a.1
      rcases eq_or_lt_of_le hx2_le with h_eq | h_lt
      · have hxa : x₁.val = a₁.val := dyckPrime_eq_of_right_eq hdp_x (h_eq ▸ hdp_a)
        omega
      · rcases dyckPrime_disjoint_or_nested hdp_x hdp_a with h1 | h2 | ⟨_, h3⟩ | ⟨h4, _⟩
        · have : x₂.val < a₁.val := h1; have : x₁.val < x₂.val := hdp_x.1; omega
        · have : a₂.val < x₁.val := h2; omega
        · have : a₂.val ≤ x₂.val := h3; omega
        · have : a₁.val ≤ x₁.val := h4; omega
    have ha_in : ∀ m : ℕ, FoInAt w m a₁ a₂ x₁ x₂ := fun m ↦
      (foInAt_iff w m a₁ a₂ x₁ x₂).mpr ⟨hxa_lt, hdp_a.1, ha2_lt,
        fun ⟨z₁, _, _, h1, h2, _, _⟩ ↦ by
          have : x₁.val < z₁.val := h1; have : z₁.val < a₁.val := h2; omega⟩
    cases i with
    | zero =>
      ext S; simp only [Finset.mem_univ, iff_true]; rw [mem_decodeSet_succ]
      have hS : S = ∅ := by ext x; exact x.elim
      subst hS; exact ⟨a₁, a₂, ha_set, ha_in 0, rfl⟩
    | succ k =>
      obtain ⟨ha_set_k, ha_dec_k⟩ := foSetAt_and_decodeSet_of_foSetAt_zero ha_set (k + 1)
      have hemp : (∅ : HFSet (k + 2)) ∈ decodeSet w (k + 2) x₁ x₂ :=
        (mem_decodeSet_succ w (k + 1) x₁ x₂ _).mpr
          ⟨a₁, a₂, ha_set_k, ha_in (k + 1), ha_dec_k⟩
      have hins : ∀ (D : HFSet (k + 1)) (C : HFSet (k + 2)),
          C ∈ decodeSet w (k + 2) x₁ x₂ → insert D C ∈ decodeSet w (k + 2) x₁ x₂ := by
        intro D C hC
        obtain ⟨c₁, c₂, hc_set, hc_in, rfl⟩ := (mem_decodeSet_succ w (k + 1) x₁ x₂ C).mp hC
        have hD_mem : D ∈ decodeSet w (k + 1) b₁ b₂ := by rw [hb_eq]; exact Finset.mem_univ D
        obtain ⟨d₁, d₂, hd_set, hd_in, rfl⟩ := (mem_decodeSet_succ w k b₁ b₂ D).mp hD_mem
        obtain ⟨e₁, e₂, he_set, he_in, he_add⟩ :=
          hstep c₁ c₂ d₁ d₂ ⟨⟨hc_set, hc_in⟩, ⟨hd_set, hd_in⟩⟩
        exact (mem_decodeSet_succ w (k + 1) x₁ x₂ _).mpr
          ⟨e₁, e₂, he_set, he_in, sound_foAdd he_set hc_set hd_set he_add⟩
      ext S; simp only [Finset.mem_univ, iff_true]
      induction S using Finset.induction_on with
      | empty => exact hemp
      | @insert D C _ ihC => exact hins D C ihC

private theorem foOsetAt_and_foUnivUnorderedAt_of_foUnivAt {w : Word} :
    ∀ {i : ℕ} {a b : Fin w.len},
      FoUnivAt w i a b → FoOsetAt w i a b ∧ FoUnivUnorderedAt w i a b
  | 0, _, _, h => ⟨h, h⟩
  | i + 1, x₁, x₂, h => by
    rw [FoUnivAt, foUniv_succ] at h
    simp only [FOFormula.Eval, FOFormula.eval_rename, comp_hexVars, eval_foOset_iff, eval_foSet_iff,
      eval_foIn_iff, eval_foSucc, eval_foUniv_iff, eval_foAdd_iff, snoc6_zero, snoc6_one,
      snoc6_two, snoc6_three, snoc6_four, snoc6_five, Fin.snoc_castSucc, Fin.snoc_last,
      vec2_zero, vec2_one] at h
    obtain ⟨hoset, ha, b₁, b₂, huniv, hsucc, hstep⟩ := h
    obtain ⟨_, huniv_u⟩ := foOsetAt_and_foUnivUnorderedAt_of_foUnivAt huniv
    refine ⟨hoset, ?_⟩
    rw [FoUnivUnorderedAt, foUnivUnordered_succ]
    simp only [FOFormula.Eval, FOFormula.eval_rename, comp_hexVars, eval_foSet_iff, eval_foIn_iff,
      eval_foSucc, eval_foUnivUnordered_iff, eval_foAdd_iff, snoc6_zero, snoc6_one, snoc6_two,
      snoc6_three, snoc6_four, snoc6_five, Fin.snoc_castSucc, Fin.snoc_last, vec2_zero, vec2_one]
    exact ⟨foSetAt_of_foOsetAt hoset, ha, b₁, b₂, huniv_u, hsucc, hstep⟩

private theorem sound_foUniv {w : Word} {i : ℕ} {a b : Fin w.len} (h : FoUnivAt w i a b) :
    FoUnivUnorderedAt w i a b ∧ subword w a.val b.val = (encodeUniverse i).letters := by
  obtain ⟨hoset, huniv_u⟩ := foOsetAt_and_foUnivUnorderedAt_of_foUnivAt h
  obtain ⟨_, hsub⟩ := sound_foOset w i a b hoset
  obtain ⟨_, huniv_eq⟩ := sound_foUnivUnordered w i a b huniv_u
  rw [huniv_eq] at hsub
  exact ⟨huniv_u, hsub⟩

/-! ### Completeness on `encodeUniverse i` and Unique Definability -/

private def EncodesAt (w : Word) (i : ℕ) (A : HFSet (i + 1)) (a b : Fin w.len) : Prop :=
  a ≤ b ∧ subword w a.val b.val = (encodeSet i A).letters

private theorem encodesAt_encodeSet (i : ℕ) (A : HFSet (i + 1)) :
    EncodesAt (encodeSet i A) i A
      ⟨0, (encodeSet i A).len_pos⟩
      ⟨(encodeSet i A).len - 1, Nat.sub_lt (encodeSet i A).len_pos Nat.zero_lt_one⟩ := by
  have h2 := two_le_len_encodeSet i A
  exact ⟨by change 0 ≤ (encodeSet i A).len - 1; omega, subword_zero_len_sub_one (encodeSet i A)⟩

private theorem encodesAt_elem {w : Word} {i : ℕ} {A : HFSet (i + 2)} {a b : Fin w.len}
    (henc : EncodesAt w (i + 1) A a b) {d : HFSet (i + 1)} (hd : d ∈ A) :
    ∃ u v : Fin w.len,
      u.val = a.val + elemStartPos i A d ∧ v.val = a.val + elemEndPos i A d ∧
      a < u ∧ u < v ∧ v < b ∧ EncodesAt w i d u v := by
  obtain ⟨hab, hsub⟩ := henc
  have hpos := elemPos_bounds hd
  have hspan := elemEndPos_sub_elemStartPos A d
  have hlenA : (encodeSet (i + 1) A).len = b.val + 1 - a.val := by
    have := congrArg List.length hsub; rw [len_subword hab b.isLt] at this; exact this.symm
  let u : Fin w.len := ⟨a.val + elemStartPos i A d, by omega⟩
  let v : Fin w.len := ⟨a.val + elemEndPos i A d, by omega⟩
  have hu_val : u.val = a.val + elemStartPos i A d := rfl
  have hv_val : v.val = a.val + elemEndPos i A d := rfl
  have hcharA := (subword_eq_iff hab b.isLt hlenA).mp hsub
  refine ⟨u, v, hu_val, hv_val, by change a.val < u.val; omega,
    by change u.val < v.val; omega, by change v.val < b.val; omega,
    by change u.val ≤ v.val; omega, ?_⟩
  refine (subword_eq_iff (show u.val ≤ v.val by omega) v.isLt (by omega)).mpr fun k ↦ ?_
  have hk1 := hcharA ⟨elemStartPos i A d + k.val, by omega⟩
  convert hk1.trans (charAt_encodeSet_elem hd k) using 2
  ext; dsimp only [u]; omega

private theorem mem_flatMap_index {α β : Type*} (f : α → List β) :
    ∀ (L : List α) (idx : ℕ), idx < (L.flatMap f).length →
      ∃ L₁ d L₂, L = L₁ ++ d :: L₂ ∧
        (L₁.flatMap f).length ≤ idx ∧ idx < (L₁.flatMap f).length + (f d).length
  | [], _, h => by simp at h
  | x :: L, idx, h => by
    rw [List.flatMap_cons, List.length_append] at h
    by_cases hx : idx < (f x).length
    · exact ⟨[], x, L, rfl, by simp, by simpa using hx⟩
    · obtain ⟨L₁, d, L₂, hL, h1, h2⟩ := mem_flatMap_index f L (idx - (f x).length) (by omega)
      refine ⟨x :: L₁, d, L₂, by rw [hL]; rfl, ?_, ?_⟩ <;>
        (rw [List.flatMap_cons, List.length_append]; omega)

private theorem list_append_cons_left_eq_of_nodup {α : Type*} {d : α} :
    ∀ {L₁ L₂ M₁ M₂ : List α}, (L₁ ++ d :: L₂).Nodup → L₁ ++ d :: L₂ = M₁ ++ d :: M₂ → M₁ = L₁
  | [], _, [], _, _, _ => rfl
  | [], _, _ :: _, _, hnd, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    rw [h.2] at hnd; simp [List.nodup_cons] at hnd
  | _ :: _, _, [], _, hnd, h => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨rfl, _⟩ := h; simp [List.nodup_cons] at hnd
  | _ :: _, _, _ :: _, _, hnd, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, htail⟩ := h
    rw [list_append_cons_left_eq_of_nodup (List.nodup_cons.mp hnd).2 htail]

private theorem encodesAt_interior_covered {w : Word} {i : ℕ} {A : HFSet (i + 2)}
    {a b y : Fin w.len} (henc : EncodesAt w (i + 1) A a b) (hya : a < y) (hyb : y < b) :
    ∃ d ∈ A, ∃ u v : Fin w.len,
      u.val = a.val + elemStartPos i A d ∧ v.val = a.val + elemEndPos i A d ∧
      u ≤ y ∧ y ≤ v ∧ EncodesAt w i d u v := by
  obtain ⟨hab, hsub⟩ := henc
  have hlenA : (encodeSet (i + 1) A).len = b.val + 1 - a.val := by
    have := congrArg List.length hsub; rw [len_subword hab b.isLt] at this; exact this.symm
  let L := A.sort (@HFSet.le (i + 1))
  have hlenL : (L.flatMap (fun d ↦ (encodeSet i d).letters)).length = b.val - a.val - 1 := by
    have h1 : (encodeSet (i + 1) A).len =
        (L.flatMap (fun d ↦ (encodeSet i d).letters)).length + 2 := by
      change (encodeSet (i + 1) A).letters.length = _
      rw [letters_encodeSet_succ, List.length_cons, List.length_append, List.length_singleton]
    omega
  obtain ⟨L₁, d, L₂, hsplit, h1, h2⟩ :=
    mem_flatMap_index (fun d ↦ (encodeSet i d).letters) L (y.val - (a.val + 1)) (by omega)
  have hd_mem : d ∈ A :=
    (Finset.mem_sort (@HFSet.le (i + 1))).mp (by change d ∈ L; rw [hsplit]; simp)
  obtain ⟨u, v, hu, hv, _, _, _, henc_d⟩ := encodesAt_elem ⟨hab, hsub⟩ hd_mem
  obtain ⟨M₁, M₂, hsplitM, _, _, hp1, _⟩ := exists_split_encodeSet_succ hd_mem
  rw [list_append_cons_left_eq_of_nodup (hsplit ▸ Finset.sort_nodup _ _)
    (hsplit.symm.trans hsplitM)] at hp1
  have hspan := elemEndPos_sub_elemStartPos A d
  have hd_len : (encodeSet i d).len = (encodeSet i d).letters.length := rfl
  exact ⟨d, hd_mem, u, v, hu, hv, by change u.val ≤ y.val; omega,
    by change y.val ≤ v.val; omega, henc_d⟩

private def liftOne : ∀ {i : ℕ}, HFSet i → HFSet (i + 1)
  | 0, a => a.elim
  | _ + 1, A => A.image liftOne

private def liftBy : ∀ (d : ℕ) {i : ℕ}, HFSet (i + 1) → HFSet (i + d + 1)
  | 0, _, x => x
  | d + 1, _, x => liftOne (liftBy d x)

private theorem liftOne_injective : ∀ {i : ℕ}, Function.Injective (@liftOne i)
  | 0 => fun a ↦ a.elim
  | _ + 1 => Finset.image_injective liftOne_injective

private theorem liftOne_lt : ∀ {i : ℕ} {x y : HFSet i},
    HFSet.lt x y → HFSet.lt (liftOne x) (liftOne y)
  | 0, a, _ => a.elim
  | _ + 1, A, B => fun ⟨z, hz, hall⟩ ↦ by
    rcases Finset.mem_sdiff.mp hz with ⟨hzB, hzA⟩
    refine ⟨liftOne z, Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hzB, ?_⟩, ?_⟩
    · rintro hmem; rcases Finset.mem_image.mp hmem with ⟨z', hz'A, heq⟩
      exact hzA (liftOne_injective heq ▸ hz'A)
    · intro a' ha'
      rcases Finset.mem_sdiff.mp ha' with ⟨ha'A, _⟩
      rcases Finset.mem_image.mp ha'A with ⟨a, haA, rfl⟩
      exact liftOne_lt (hall a (Finset.mem_sdiff.mpr ⟨haA, fun haB ↦
        (Finset.mem_sdiff.mp ha').2 (Finset.mem_image_of_mem _ haB)⟩))

private theorem liftBy_lt : ∀ (d : ℕ) {i : ℕ} {x y : HFSet (i + 1)},
    HFSet.lt x y → HFSet.lt (liftBy d x) (liftBy d y)
  | 0, _, _, _, h => h
  | d + 1, _, _, _, h => liftOne_lt (liftBy_lt d h)

private theorem liftBy_mem_iff : ∀ (d i : ℕ) (B : HFSet (i + 2))
    (y : HFSet (i + 1 + (d + 1))),
    y ∈ liftBy (d + 1) B ↔
      ∃ e ∈ B, (Nat.add_right_comm i (d + 1) 1 ▸ liftBy (d + 1) e) = y
  | 0, _, _, _ => Finset.mem_image
  | d + 1, i, B, y => by
    change y ∈ (liftBy (d + 1) B).image liftOne ↔ _
    rw [Finset.mem_image]
    have hcomm : ∀ {k : ℕ} (h : k = i + 1 + (d + 1)) (z : HFSet k),
        (congrArg (· + 1) h ▸ liftOne z) = liftOne (h ▸ z) := by
      intro k h z; subst h; rfl
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨e, he, rfl⟩ := (liftBy_mem_iff d i B z).mp hz
      exact ⟨e, he, hcomm (Nat.add_right_comm i (d + 1) 1) (liftBy (d + 1) e)⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨Nat.add_right_comm i (d + 1) 1 ▸ liftBy (d + 1) e,
        (liftBy_mem_iff d i B _).mpr ⟨e, he, rfl⟩,
        (hcomm (Nat.add_right_comm i (d + 1) 1) (liftBy (d + 1) e)).symm⟩

private theorem foOsetAt_of_foSetAt_zero {w : Word} {a₁ a₂ : Fin w.len}
    (h0 : FoSetAt w 0 a₁ a₂) : ∀ m : ℕ, FoOsetAt w m a₁ a₂
  | 0 => h0
  | m + 1 => by
    have hcore := h0
    simp only [FoSetAt, foSet_zero, FOFormula.Eval, eval_foSucc, vec2_zero, vec2_one] at hcore
    obtain ⟨⟨hla, hrb⟩, hsucc⟩ := hcore
    rw [FoOsetAt, foOset_succ]
    simp only [FOFormula.Eval, eval_foCore, FOFormula.eval_rename, comp_quadVars, eval_foOset_iff,
      eval_foSet_iff, eval_foIn_iff, eval_foLt_iff, snoc4_zero, snoc4_one, snoc4_two, snoc4_three,
      Fin.snoc_castSucc, Fin.snoc_last, vec2_zero, vec2_one]
    refine ⟨⟨by change a₁.val < a₂.val; omega, hla, hrb, fun y hy1 hy2 ↦ by
      have : a₁.val < y.val := hy1; have : y.val < a₂.val := hy2; omega⟩, ?_⟩
    rintro p₁ p₂ _ _ ⟨_, ⟨hp_in, _⟩, _⟩
    have hin := (foInAt_iff w m p₁ p₂ a₁ a₂).mp hp_in
    have : a₁.val < p₁.val := hin.1; have : p₁.val < p₂.val := hin.2.1
    have : p₂.val < a₂.val := hin.2.2.1; omega

private theorem exists_encodesAt_endpoint :
    ∀ {k : ℕ} {w : Word} {B : HFSet (k + 1)} {u v y : Fin w.len},
      EncodesAt w k B u v → u ≤ y → y ≤ v →
        ∃ m ≤ k, ∃ B₀ : HFSet (m + 1), ∃ u₀ v₀ : Fin w.len,
          u ≤ u₀ ∧ v₀ ≤ v ∧ (y = u₀ ∨ y = v₀) ∧ EncodesAt w m B₀ u₀ v₀
  | 0, _, B, u, v, y, henc, huy, hyv => by
    obtain ⟨huv, hsub⟩ := henc
    have hlen : (encodeSet 0 B).len = v.val + 1 - u.val := by
      have := congrArg List.length hsub; rw [len_subword huv v.isLt] at this; exact this.symm
    have hlen2 : (encodeSet 0 B).len = 2 := rfl
    have hy_cases : y = u ∨ y = v := by
      rcases eq_or_lt_of_le huy with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr (Fin.ext (by have : u.val < y.val := hlt; have : y.val ≤ v.val := hyv; omega))
    exact ⟨0, le_rfl, B, u, v, le_rfl, le_rfl, hy_cases, ⟨huv, hsub⟩⟩
  | r + 1, _, B, u, v, y, henc, huy, hyv => by
    rcases eq_or_lt_of_le huy with rfl | hlt_u
    · exact ⟨r + 1, le_rfl, B, u, v, le_rfl, le_rfl, Or.inl rfl, henc⟩
    · rcases eq_or_lt_of_le hyv with rfl | hlt_v
      · exact ⟨r + 1, le_rfl, B, u, y, le_rfl, le_rfl, Or.inr rfl, henc⟩
      · obtain ⟨d, hd, u', v', hu', hv', hu'y, hyv', henc_d⟩ :=
          encodesAt_interior_covered henc hlt_u hlt_v
        have hlenB : (encodeSet (r + 1) B).len = v.val + 1 - u.val := by
          have := congrArg List.length henc.2
          rw [len_subword henc.1 v.isLt] at this; exact this.symm
        have hpos := elemPos_bounds hd
        obtain ⟨m, hm, B₀, u₀, v₀, huu₀, hv₀v, hy0, henc₀⟩ :=
          exists_encodesAt_endpoint henc_d hu'y hyv'
        exact ⟨m, Nat.le_succ_of_le hm, B₀, u₀, v₀,
          le_trans (by change u.val ≤ u'.val; omega) huu₀,
          le_trans hv₀v (by change v'.val ≤ v.val; omega), hy0, henc₀⟩

private theorem foSetAt_and_foOsetAt_and_decodeSet_of_encodesAt :
    ∀ (m : ℕ) {w : Word} (B : HFSet (m + 1)) (u v : Fin w.len),
      EncodesAt w m B u v →
        ∀ d : ℕ, FoSetAt w (m + d) u v ∧ FoOsetAt w (m + d) u v ∧
          decodeSet w (m + d) u v = liftBy d B
  | 0, w, B, u, v, henc, d => by
    obtain ⟨huv, hsub⟩ := henc
    have hlen : (encodeSet 0 B).len = v.val + 1 - u.val := by
      have := congrArg List.length hsub; rw [len_subword huv v.isLt] at this; exact this.symm
    have hlen2 : (encodeSet 0 B).len = 2 := rfl
    have hchar := (subword_eq_iff huv v.isLt hlen).mp hsub
    have := u.isLt; have := v.isLt
    have hlu : w.charAt u = .l := by
      have h0 := hchar ⟨0, by omega⟩
      have hu0 : (⟨u.val + 0, by omega⟩ : Fin w.len) = u := Fin.ext (by dsimp only; omega)
      rw [hu0] at h0; exact h0.trans (by simp [Word.charAt, encodeSet_zero])
    have hrv : w.charAt v = .r := by
      have h1 := hchar ⟨1, by omega⟩
      have hv1 : (⟨u.val + 1, by omega⟩ : Fin w.len) = v := Fin.ext (by dsimp only; omega)
      rw [hv1] at h1; exact h1.trans (by simp [Word.charAt, encodeSet_zero])
    have h0 : FoSetAt w 0 u v := by
      simp only [FoSetAt, foSet_zero, FOFormula.Eval, eval_foSucc, vec2_zero, vec2_one]
      exact ⟨⟨hlu, hrv⟩, by omega⟩
    have hlift : liftBy d B = (∅ : HFSet (0 + d + 1)) := by
      induction d with
      | zero => ext x; exact x.elim
      | succ d ih =>
        change liftOne (liftBy d B) = (∅ : HFSet (0 + d + 1 + 1))
        rw [ih]; exact Finset.image_empty _
    obtain ⟨hset_d, hdec_d⟩ := foSetAt_and_decodeSet_of_foSetAt_zero h0 (0 + d)
    exact ⟨hset_d, foOsetAt_of_foSetAt_zero h0 (0 + d), hdec_d.trans hlift.symm⟩
  | r + 1, w, B, u, v, henc, d => by
    obtain ⟨huv, hsub⟩ := henc
    have hlenB : (encodeSet (r + 1) B).len = v.val + 1 - u.val := by
      have := congrArg List.length hsub; rw [len_subword huv v.isLt] at this; exact this.symm
    have hcharB := (subword_eq_iff huv v.isLt hlenB).mp hsub
    have hlenB_pos := (encodeSet (r + 1) B).len_pos
    have := u.isLt; have := v.isLt
    have hlu : w.charAt u = .l := by
      have h0 := hcharB ⟨0, hlenB_pos⟩
      have hu0 : (⟨u.val + 0, by omega⟩ : Fin w.len) = u := Fin.ext (by dsimp only; omega)
      rw [hu0] at h0; exact h0.trans (charAt_zero_encodeSet (r + 1) B)
    have hrv : w.charAt v = .r := by
      have h1 := hcharB ⟨(encodeSet (r + 1) B).len - 1, Nat.sub_lt hlenB_pos Nat.zero_lt_one⟩
      have hv1 : (⟨u.val + ((encodeSet (r + 1) B).len - 1), by omega⟩ : Fin w.len) = v :=
        Fin.ext (by dsimp only; omega)
      rw [hv1] at h1; exact h1.trans (charAt_last_encodeSet (r + 1) B)
    have h2B := two_le_len_encodeSet (r + 1) B
    have hcov : ∀ y : Fin w.len, u < y → y < v →
        ∃ z : Fin w.len, u < z ∧ z < v ∧ y ≠ z ∧
          ((y < z ∧ FoSetAt w (r + d) y z ∧ FoOsetAt w (r + d) y z) ∨
            (z < y ∧ FoSetAt w (r + d) z y ∧ FoOsetAt w (r + d) z y)) := by
      intro y hy1 hy2
      obtain ⟨e, he, u', v', hu', hv', hu'y, hyv', henc_e⟩ :=
        encodesAt_interior_covered ⟨huv, hsub⟩ hy1 hy2
      have hpos := elemPos_bounds he
      obtain ⟨m₀, hm₀, B₀, u₀, v₀, hu'u₀, hv₀v', hy0, henc₀⟩ :=
        exists_encodesAt_endpoint henc_e hu'y hyv'
      have hshift : m₀ + (r - m₀ + d) = r + d := by omega
      obtain ⟨hset₀, ho₀, _⟩ :=
        foSetAt_and_foOsetAt_and_decodeSet_of_encodesAt m₀ B₀ u₀ v₀ henc₀ (r - m₀ + d)
      rw [hshift] at hset₀ ho₀
      have hu0v0 : u₀.val < v₀.val := (isDyckPrime_of_foSetAt hset₀).1
      have : u'.val ≤ u₀.val := hu'u₀; have : v₀.val ≤ v'.val := hv₀v'
      rcases hy0 with hyu0 | hyv0
      · subst hyu0
        exact ⟨v₀, by change u.val < v₀.val; omega, by change v₀.val < v.val; omega,
          Fin.ne_of_val_ne (by omega), Or.inl ⟨hu0v0, hset₀, ho₀⟩⟩
      · subst hyv0
        exact ⟨u₀, by change u.val < u₀.val; omega, by change u₀.val < v.val; omega,
          Fin.ne_of_val_ne (by omega), Or.inr ⟨hu0v0, hset₀, ho₀⟩⟩
    have hset : FoSetAt w (r + 1 + d) u v := by
      rw [show r + 1 + d = (r + d) + 1 by omega, FoSetAt, foSet_succ]
      simp only [eval_foCore, eval_foSet_iff, Fin.snoc_castSucc, Fin.snoc_last, vec2_zero,
        vec2_one]
      refine ⟨by change u.val < v.val; omega, hlu, hrv, fun y hy1 hy2 ↦ ?_⟩
      obtain ⟨z, hz1, hz2, hyz, hcase⟩ := hcov y hy1 hy2
      exact ⟨z, hz1, hz2, hyz, hcase.imp (fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩)
        (fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩)⟩
    have htop : ∀ r₁ r₂ : Fin w.len,
        FoSetAt w (r + d) r₁ r₂ → FoInAt w (r + d) r₁ r₂ u v →
          ∃ e ∈ B, r₁.val = u.val + elemStartPos r B e ∧
            r₂.val = u.val + elemEndPos r B e ∧
            decodeSet w (r + d) r₁ r₂ = liftBy d e := by
      intro r₁ r₂ hr_set hr_in
      have hmem_r := (foInAt_iff w (r + d) r₁ r₂ u v).mp hr_in
      obtain ⟨e, he, u₀, v₀, hu₀, hv₀, hu₀r, hr₁v₀, henc_e⟩ :=
        encodesAt_interior_covered ⟨huv, hsub⟩ hmem_r.1 (lt_trans hmem_r.2.1 hmem_r.2.2.1)
      obtain ⟨hset_e, _, hdec_e⟩ :=
        foSetAt_and_foOsetAt_and_decodeSet_of_encodesAt r e u₀ v₀ henc_e d
      have hdp_r := isDyckPrime_of_foSetAt hr_set
      have hdp_e := isDyckPrime_of_foSetAt hset_e
      have hr₂v₀ : r₂ ≤ v₀ := by
        rcases dyckPrime_disjoint_or_nested hdp_r hdp_e with h1 | h2 | ⟨h3a, _⟩ | ⟨_, h4b⟩
        · have : r₂.val < u₀.val := h1; omega
        · have : v₀.val < r₁.val := h2; omega
        · have : u₀.val = r₁.val := by
            have : u₀.val ≤ r₁.val := hu₀r; have : r₁.val ≤ u₀.val := h3a; omega
          have heq_r := dyckPrime_eq_of_left_eq ((Fin.ext this : u₀ = r₁) ▸ hdp_e) hdp_r
          change r₂.val ≤ v₀.val; omega
        · exact h4b
      have hpos := elemPos_bounds he
      obtain ⟨rfl, rfl⟩ := topElem_maximal_in hr_set hr_in hset_e
        (by change u.val < u₀.val; omega) (by change v₀.val < v.val; omega) hu₀r hr₂v₀
      exact ⟨e, he, hu₀, hv₀, hdec_e⟩
    have hmem_B : ∀ {e : HFSet (r + 1)} (he : e ∈ B),
        ∃ u₀ v₀ : Fin w.len,
          u₀.val = u.val + elemStartPos r B e ∧ v₀.val = u.val + elemEndPos r B e ∧
          FoSetAt w (r + d) u₀ v₀ ∧ FoInAt w (r + d) u₀ v₀ u v ∧
          decodeSet w (r + d) u₀ v₀ = liftBy d e := by
      intro e he
      obtain ⟨u₀, v₀, hu₀, hv₀, huu₀, huv₀, hv₀v, henc_e⟩ := encodesAt_elem ⟨huv, hsub⟩ he
      obtain ⟨hset_e, _, hdec_e⟩ :=
        foSetAt_and_foOsetAt_and_decodeSet_of_encodesAt r e u₀ v₀ henc_e d
      refine ⟨u₀, v₀, hu₀, hv₀, hset_e,
        (foInAt_iff w (r + d) u₀ v₀ u v).mpr ⟨huu₀, huv₀, hv₀v, ?_⟩, hdec_e⟩
      rintro ⟨z₁, z₂, hz_set, huz₁, hz₁u, hvz₂, hz₂v⟩
      obtain ⟨e', he', u', v', hu', hv', hu'z, hz'v, henc_e'⟩ := encodesAt_interior_covered
        ⟨huv, hsub⟩ huz₁ (lt_trans hz₁u (lt_trans huv₀ (lt_trans hvz₂ hz₂v)))
      obtain ⟨hset_e', _, _⟩ :=
        foSetAt_and_foOsetAt_and_decodeSet_of_encodesAt r e' u' v' henc_e' d
      have hdp_z := isDyckPrime_of_foSetAt hz_set
      have hdp_e' := isDyckPrime_of_foSetAt hset_e'
      have hne_ee' : e ≠ e' := by
        rintro rfl; have : u'.val = u₀.val := by omega
        have : z₁.val < u₀.val := hz₁u; have : u'.val ≤ z₁.val := hu'z; omega
      rcases hfSet_lt_trichotomy e e' with hlt_ee' | heq_ee' | hgt_ee'
      · have hord := elemEndPos_lt_elemStartPos he he' hlt_ee'
        have : v₀.val < u'.val := by omega
        have : u'.val ≤ z₁.val := hu'z
        have : z₁.val < u₀.val := hz₁u; have : u₀.val < v₀.val := huv₀; omega
      · exact absurd heq_ee' hne_ee'
      · have hord := elemEndPos_lt_elemStartPos he' he hgt_ee'
        have : u'.val ≤ z₁.val := hu'z; have : z₁.val ≤ v'.val := hz'v
        have : z₁.val < u₀.val := hz₁u; have : u₀.val < v₀.val := huv₀
        have : v₀.val < z₂.val := hvz₂
        rcases dyckPrime_disjoint_or_nested hdp_z hdp_e' with h1 | h2 | ⟨h3, _⟩ | ⟨_, h4⟩
        · have : z₂.val < u'.val := h1; omega
        · have : v'.val < z₁.val := h2; omega
        · have : z₁.val ≤ u'.val := h3
          have heq_r := dyckPrime_eq_of_left_eq ((Fin.ext (by omega) : u' = z₁) ▸ hdp_e') hdp_z
          omega
        · have : z₂.val ≤ v'.val := h4; omega
    have hdec_eq : decodeSet w (r + 1 + d) u v = liftBy d B := by
      cases d with
      | zero =>
        ext x; rw [mem_decodeSet_succ]
        exact ⟨fun ⟨p₁, p₂, hp_set, hp_in, hp_eq⟩ ↦
            let ⟨e, he, _, _, hdec_p⟩ := htop p₁ p₂ hp_set hp_in; hp_eq ▸ (hdec_p ▸ he),
          fun hx ↦ let ⟨u₀, v₀, _, _, hset_e, hin_e, hdec_e⟩ := hmem_B hx
            ⟨u₀, v₀, hset_e, hin_e, hdec_e⟩⟩
      | succ d' =>
        have hstep : r + (d' + 1) = r + 1 + d' := Nat.add_right_comm r d' 1
        have hcongr : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (r₁ r₂ : Fin w.len) (e : HFSet (r + 1)),
            (FoSetAt w m₁ r₁ r₂ ↔ FoSetAt w m₂ r₁ r₂) ∧
            (FoInAt w m₁ r₁ r₂ u v ↔ FoInAt w m₂ r₁ r₂ u v) ∧
            (∀ (y : HFSet (m₁ + 1)) (z : HFSet (m₂ + 1)),
              (congrArg (· + 1) hm ▸ y) = z →
              (decodeSet w m₁ r₁ r₂ = y ↔ decodeSet w m₂ r₁ r₂ = z)) := by
          intro m₁ m₂ hm r₁ r₂ _
          subst hm; exact ⟨Iff.rfl, Iff.rfl, fun y z h ↦ by subst h; exact Iff.rfl⟩
        ext x
        change x ∈ decodeSet w ((r + 1 + d') + 1) u v ↔ x ∈ liftBy (d' + 1) B
        rw [mem_decodeSet_succ, liftBy_mem_iff d' r B x]
        constructor
        · rintro ⟨p₁, p₂, hp_set, hp_in, hp_eq⟩
          have hc := hcongr hstep p₁ p₂ (∅ : HFSet (r + 1))
          obtain ⟨e, he, _, _, hdec_p⟩ := htop p₁ p₂ (hc.1.mpr hp_set) (hc.2.1.mpr hp_in)
          have hdec_p' := ((hcongr hstep p₁ p₂ e).2.2 _ _ rfl).mp hdec_p
          exact ⟨e, he, hdec_p'.symm.trans hp_eq⟩
        · rintro ⟨e, he, h_eq⟩
          obtain ⟨u₀, v₀, _, _, hset_e, hin_e, hdec_e⟩ := hmem_B he
          have hc := hcongr hstep u₀ v₀ e
          exact ⟨u₀, v₀, hc.1.mp hset_e, hc.2.1.mp hin_e,
            ((hc.2.2 _ _ rfl).mp hdec_e).trans h_eq⟩
    have hoset : FoOsetAt w (r + 1 + d) u v := by
      rw [show r + 1 + d = (r + d) + 1 by omega, FoOsetAt, foOset_succ]
      simp only [FOFormula.Eval, eval_foCore, FOFormula.eval_rename, comp_quadVars, eval_foOset_iff,
        eval_foSet_iff, eval_foIn_iff, eval_foLt_iff, snoc4_zero, snoc4_one, snoc4_two,
        snoc4_three, Fin.snoc_castSucc, Fin.snoc_last, vec2_zero, vec2_one]
      refine ⟨⟨by change u.val < v.val; omega, hlu, hrv, fun y hy1 hy2 ↦ ?_⟩, ?_⟩
      · obtain ⟨z, hz1, hz2, hyz, hcase⟩ := hcov y hy1 hy2
        exact ⟨z, hz1, hz2, hyz, hcase.imp (fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩)
          (fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩)⟩
      · intro p₁ p₂ q₁ q₂ ⟨⟨hp_set, hq_set⟩, ⟨hp_in, hq_in⟩, hpq⟩
        obtain ⟨e₁, he₁, hp_pos, _, hp_dec⟩ := htop p₁ p₂ hp_set hp_in
        obtain ⟨e₂, he₂, hq_pos, _, hq_dec⟩ := htop q₁ q₂ hq_set hq_in
        refine (foLtAt_iff hp_set hq_set).mpr ?_; rw [hp_dec, hq_dec]; refine liftBy_lt d ?_
        rcases hfSet_lt_trichotomy e₁ e₂ with hlt | rfl | hgt
        · exact hlt
        · have : p₁.val < q₁.val := hpq; omega
        · have hord := elemEndPos_lt_elemStartPos he₂ he₁ hgt
          have hpos2 := elemPos_bounds he₂; have : p₁.val < q₁.val := hpq; omega
    exact ⟨hset, hoset, hdec_eq⟩

private theorem foSetAt_and_decodeSet_of_encodesAt
    (i : ℕ) {w : Word} (A : HFSet (i + 1)) (a b : Fin w.len)
    (henc : EncodesAt w i A a b) : FoSetAt w i a b ∧ decodeSet w i a b = A :=
  let ⟨h1, _, h3⟩ := foSetAt_and_foOsetAt_and_decodeSet_of_encodesAt i A a b henc 0; ⟨h1, h3⟩

private theorem foOsetAt_of_encodesAt
    (i : ℕ) {w : Word} (A : HFSet (i + 1)) (a b : Fin w.len)
    (henc : EncodesAt w i A a b) : FoOsetAt w i a b :=
  (foSetAt_and_foOsetAt_and_decodeSet_of_encodesAt i A a b henc 0).2.1

private theorem foAddAt_of_insert {w : Word} {i : ℕ} {x₁ x₂ y₁ y₂ z₁ z₂ : Fin w.len}
    (hx : FoSetAt w (i + 1) x₁ x₂) (hy : FoSetAt w (i + 1) y₁ y₂)
    (hz : FoSetAt w i z₁ z₂)
    (hinj : ∀ d₁ d₂ e₁ e₂ : Fin w.len,
      FoSetAt w i d₁ d₂ → FoInAt w i d₁ d₂ x₁ x₂ →
      FoSetAt w i e₁ e₂ → FoInAt w i e₁ e₂ x₁ x₂ →
      decodeSet w i d₁ d₂ = decodeSet w i e₁ e₂ → d₁ = e₁)
    (heq : decodeSet w (i + 1) x₁ x₂ =
      insert (decodeSet w i z₁ z₂) (decodeSet w (i + 1) y₁ y₂)) :
    FoAddAt w (i + 1) x₁ x₂ y₁ y₂ z₁ z₂ := by
  have _ := hx; have _ := hy
  simp only [FoAddAt, foAdd_succ, FOFormula.Eval, FOFormula.eval_rename, comp_quadVars,
    eval_foSet_iff, eval_foIn_iff, eval_foSim_iff, snoc4_zero, snoc4_one, snoc4_two, snoc4_three,
    Fin.snoc_castSucc, Fin.snoc_last, vec6_zero, vec6_one, vec6_two, vec6_three, vec6_four,
    vec6_five]
  refine ⟨fun a₁ a₂ ⟨ha_set, ha_in⟩ ↦ ?_, ?_⟩
  · have hmem : decodeSet w i a₁ a₂ ∈ decodeSet w (i + 1) x₁ x₂ := by
      rw [heq]; exact Finset.mem_insert_of_mem
        ((mem_decodeSet_succ w i y₁ y₂ _).mpr ⟨a₁, a₂, ha_set, ha_in, rfl⟩)
    obtain ⟨b₁, b₂, hb_set, hb_in, hb_eq⟩ := (mem_decodeSet_succ w i x₁ x₂ _).mp hmem
    exact ⟨b₁, b₂, hb_set, hb_in, (foSimAt_iff ha_set hb_set).mpr hb_eq.symm⟩
  · have hz_mem : decodeSet w i z₁ z₂ ∈ decodeSet w (i + 1) x₁ x₂ := by
      rw [heq]; exact Finset.mem_insert_self _ _
    obtain ⟨c₁, c₂, hc_set, hc_in, hc_eq⟩ := (mem_decodeSet_succ w i x₁ x₂ _).mp hz_mem
    refine ⟨c₁, c₂, hc_set, hc_in, (foSimAt_iff hc_set hz).mpr hc_eq,
      fun d₁ d₂ ⟨⟨hd_set, hd_in⟩, hdc⟩ ↦ ?_⟩
    have hd_mem :
        decodeSet w i d₁ d₂ ∈ insert (decodeSet w i z₁ z₂) (decodeSet w (i + 1) y₁ y₂) := by
      rw [← heq]; exact (mem_decodeSet_succ w i x₁ x₂ _).mpr ⟨d₁, d₂, hd_set, hd_in, rfl⟩
    rcases Finset.mem_insert.mp hd_mem with hdz | hdy
    · exact absurd (hinj d₁ d₂ c₁ c₂ hd_set hd_in hc_set hc_in (hdz.trans hc_eq.symm)) hdc
    · obtain ⟨e₁, e₂, he_set, he_in, he_eq⟩ := (mem_decodeSet_succ w i y₁ y₂ _).mp hdy
      exact ⟨e₁, e₂, he_set, he_in, (foSimAt_iff he_set hd_set).mpr he_eq⟩

private theorem decodeSet_inj_of_encodesAt {w : Word} {m : ℕ} {S : HFSet (m + 2)}
    {u v : Fin w.len} (henc : EncodesAt w (m + 1) S u v) :
    ∀ d₁ d₂ e₁ e₂ : Fin w.len,
      FoSetAt w m d₁ d₂ → FoInAt w m d₁ d₂ u v →
      FoSetAt w m e₁ e₂ → FoInAt w m e₁ e₂ u v →
      decodeSet w m d₁ d₂ = decodeSet w m e₁ e₂ → d₁ = e₁ := by
  obtain ⟨huv, hsub⟩ := henc
  have hlenS : (encodeSet (m + 1) S).len = v.val + 1 - u.val := by
    have := congrArg List.length hsub; rw [len_subword huv v.isLt] at this; exact this.symm
  have h_pos : ∀ r₁ r₂ : Fin w.len, FoSetAt w m r₁ r₂ → FoInAt w m r₁ r₂ u v →
      r₁.val = u.val + elemStartPos m S (decodeSet w m r₁ r₂) := by
    intro r₁ r₂ hr_set hr_in
    have hmem_r := (foInAt_iff w m r₁ r₂ u v).mp hr_in
    obtain ⟨d₀, hd₀, u₀, v₀, hu₀, hv₀, hu₀r, hr₁v₀, henc_d₀⟩ :=
      encodesAt_interior_covered ⟨huv, hsub⟩ hmem_r.1 (lt_trans hmem_r.2.1 hmem_r.2.2.1)
    obtain ⟨hset_d₀, hdec_d₀⟩ := foSetAt_and_decodeSet_of_encodesAt m d₀ u₀ v₀ henc_d₀
    have hdp_r := isDyckPrime_of_foSetAt hr_set; have hdp_d₀ := isDyckPrime_of_foSetAt hset_d₀
    have hr₂v₀ : r₂ ≤ v₀ := by
      rcases dyckPrime_disjoint_or_nested hdp_r hdp_d₀ with h1 | h2 | ⟨h3a, _⟩ | ⟨_, h4b⟩
      · have : r₂.val < u₀.val := h1; omega
      · have : v₀.val < r₁.val := h2; omega
      · have : u₀.val = r₁.val := by
          have : u₀.val ≤ r₁.val := hu₀r; have : r₁.val ≤ u₀.val := h3a; omega
        have heq_r := dyckPrime_eq_of_left_eq ((Fin.ext this : u₀ = r₁) ▸ hdp_d₀) hdp_r
        change r₂.val ≤ v₀.val; omega
      · exact h4b
    obtain ⟨hpos₀_1, hpos₀_2⟩ := elemPos_bounds hd₀
    obtain ⟨rfl, rfl⟩ := topElem_maximal_in hr_set hr_in hset_d₀
      (by change u.val < u₀.val; omega) (by change v₀.val < v.val; omega) hu₀r hr₂v₀
    rw [hdec_d₀]; exact hu₀
  intro d₁ d₂ e₁ e₂ hd_set hd_in he_set he_in hdec_eq
  exact Fin.ext ((h_pos d₁ d₂ hd_set hd_in).trans (by rw [hdec_eq, ← h_pos e₁ e₂ he_set he_in]))

private theorem not_crossing_topElem_of_encodesAt {w : Word} {m : ℕ} {S : HFSet (m + 2)}
    {u v e₁ e₂ z₁ z₂ : Fin w.len} (henc : EncodesAt w (m + 1) S u v)
    {E : HFSet (m + 1)} (hE : E ∈ S)
    (he₁ : e₁.val = u.val + elemStartPos m S E) (he₂ : e₂.val = u.val + elemEndPos m S E)
    (he₁₂ : e₁ < e₂) (hz_set : FoSetAt w m z₁ z₂)
    (huz₁ : u < z₁) (hz₁e : z₁ < e₁) (hez₂ : e₂ < z₂) (hz₂v : z₂ < v) : False := by
  obtain ⟨d', hd', u', v', hu', hv', hu'z, hz'v, henc_d'⟩ :=
    encodesAt_interior_covered henc huz₁ (lt_trans hz₁e (lt_trans he₁₂ (lt_trans hez₂ hz₂v)))
  have hset_d' := (foSetAt_and_decodeSet_of_encodesAt m d' u' v' henc_d').1
  have hdp_z := isDyckPrime_of_foSetAt hz_set; have hdp_d' := isDyckPrime_of_foSetAt hset_d'
  rcases hfSet_lt_trichotomy E d' with hlt | rfl | hgt
  · have hord := elemEndPos_lt_elemStartPos hE hd' hlt; have : z₁.val < e₁.val := hz₁e; omega
  · have : z₁.val < e₁.val := hz₁e; omega
  · have hord := elemEndPos_lt_elemStartPos hd' hE hgt
    have : u'.val ≤ z₁.val := hu'z; have : z₁.val ≤ v'.val := hz'v
    have : z₁.val < e₁.val := hz₁e; have : e₁.val < e₂.val := he₁₂
    have : e₂.val < z₂.val := hez₂
    rcases dyckPrime_disjoint_or_nested hdp_z hdp_d' with h1 | h2 | ⟨h3, _⟩ | ⟨_, h4⟩
    · have : z₂.val < u'.val := h1; omega
    · have : v'.val < z₁.val := h2; omega
    · have : z₁.val ≤ u'.val := h3
      have heq_r := dyckPrime_eq_of_left_eq ((Fin.ext (by omega) : u' = z₁) ▸ hdp_d') hdp_z
      omega
    · have : z₂.val ≤ v'.val := h4; omega

private theorem encodeSet_empty_letters :
    ∀ (i : ℕ), (encodeSet i (∅ : HFSet (i + 1))).letters = [.l, .r]
  | 0 => rfl
  | i + 1 => by rw [letters_encodeSet_succ]; simp

private theorem foUnivAt_of_encodesAt :
    ∀ (i : ℕ) {w : Word} (a b : Fin w.len),
      EncodesAt w i Finset.univ a b → FoUnivAt w i a b
  | 0, w, a, b, henc => (foSetAt_and_decodeSet_of_encodesAt 0 Finset.univ a b henc).1
  | i + 1, w, a, b, henc => by
    obtain ⟨hab, hsub⟩ := henc
    have hlenA : (encodeSet (i + 1) (Finset.univ : HFSet (i + 2))).len = b.val + 1 - a.val := by
      have := congrArg List.length hsub; rw [len_subword hab b.isLt] at this; exact this.symm
    have hoset := foOsetAt_of_encodesAt (i + 1) Finset.univ a b ⟨hab, hsub⟩
    obtain ⟨a₁, a₂, ha₁, ha₂, _, _, _, henc_emp⟩ :=
      encodesAt_elem ⟨hab, hsub⟩ (Finset.mem_univ (∅ : HFSet (i + 1)))
    have ha_len : (encodeSet i (∅ : HFSet (i + 1))).len = 2 := by
      change (encodeSet i (∅ : HFSet (i + 1))).letters.length = 2
      rw [encodeSet_empty_letters]; rfl
    have ha_span := elemEndPos_sub_elemStartPos (Finset.univ : HFSet (i + 2)) (∅ : HFSet (i + 1))
    have ha_start : elemStartPos i (Finset.univ : HFSet (i + 2)) (∅ : HFSet (i + 1)) = 1 := by
      obtain ⟨L₁, _, _, hL₁, _, hp1, _⟩ :=
        exists_split_encodeSet_succ (Finset.mem_univ (∅ : HFSet (i + 1)))
      cases L₁ with
      | nil => simp [hp1]
      | cons d _ =>
        obtain rfl | hgt := empty_hfSet_le d
        · exact absurd (hL₁ _ List.mem_cons_self) (hfSet_lt_irrefl _)
        · exact absurd (hL₁ _ List.mem_cons_self) (hfSet_lt_asymm hgt)
    have ha0_set : FoSetAt w 0 a₁ a₂ :=
      (foSetAt_and_decodeSet_of_encodesAt 0 (∅ : HFSet 1) a₁ a₂
        ⟨henc_emp.1, henc_emp.2.trans (encodeSet_empty_letters i)⟩).1
    obtain ⟨b₁, b₂, hb₁, hb₂, _, _, _, henc_univ⟩ :=
      encodesAt_elem ⟨hab, hsub⟩ (Finset.mem_univ (Finset.univ : HFSet (i + 1)))
    have hb_univ := foUnivAt_of_encodesAt i b₁ b₂ henc_univ
    obtain ⟨hb_set, _⟩ := foSetAt_and_decodeSet_of_encodesAt i Finset.univ b₁ b₂ henc_univ
    have hb_end : b₂.val + 1 = b.val := by
      obtain ⟨L₁, L₂, hsplit, _, hL₂, hp1, _⟩ :=
        exists_split_encodeSet_succ (Finset.mem_univ (Finset.univ : HFSet (i + 1)))
      have hL₂_nil : L₂ = [] := by
        cases L₂ with
        | nil => rfl
        | cons y _ =>
          obtain heq | hgt := hfSet_le_univ y
          · rw [heq] at hL₂; exact absurd (hL₂ Finset.univ List.mem_cons_self) (hfSet_lt_irrefl _)
          · exact absurd (hL₂ y List.mem_cons_self) (hfSet_lt_asymm hgt)
      subst hL₂_nil
      have hlen_sort : (encodeSet (i + 1) (Finset.univ : HFSet (i + 2))).len =
          1 + (L₁.flatMap (fun d ↦ (encodeSet i d).letters)).length +
            (encodeSet i (Finset.univ : HFSet (i + 1))).len + 1 := by
        change (encodeSet (i + 1) _).letters.length = _
        rw [letters_encodeSet_succ, hsplit, List.flatMap_append, List.flatMap_cons]
        simp only [List.flatMap_nil, List.append_nil, List.length_cons, List.length_append,
          List.length_nil]
        change _ = 1 + (L₁.flatMap _).length + (encodeSet i _).letters.length + 1; omega
      have hspan := elemEndPos_sub_elemStartPos (Finset.univ : HFSet (i + 2))
        (Finset.univ : HFSet (i + 1))
      omega
    rw [FoUnivAt, foUniv_succ]
    simp only [FOFormula.Eval, FOFormula.eval_rename, comp_hexVars, eval_foOset_iff, eval_foSet_iff,
      eval_foIn_iff, eval_foSucc, eval_foUniv_iff, eval_foAdd_iff, Fin.snoc_castSucc, Fin.snoc_last,
      vec2_zero, vec2_one, snoc6_zero, snoc6_one, snoc6_two, snoc6_three, snoc6_four, snoc6_five]
    refine ⟨hoset, ⟨a₁, a₂, ha0_set, by omega⟩, b₁, b₂, hb_univ, hb_end.symm, ?_⟩
    intro c₁ c₂ d₁ d₂ ⟨⟨hc_set, _⟩, ⟨hd_set, hd_in⟩⟩
    cases i with
    | zero =>
      have hin_d := (foInAt_iff w 0 d₁ d₂ b₁ b₂).mp hd_in
      have hb_succ : b₂.val = b₁.val + 1 := by
        simp only [FoSetAt, foSet_zero, FOFormula.Eval, eval_foSucc, vec2_zero, vec2_one] at hb_set
        exact hb_set.2
      have : b₁.val < d₁.val := hin_d.1; have : d₁.val < d₂.val := hin_d.2.1
      have : d₂.val < b₂.val := hin_d.2.2.1; omega
    | succ k =>
      let E : HFSet (k + 2) := insert (decodeSet w k d₁ d₂) (decodeSet w (k + 1) c₁ c₂)
      obtain ⟨e₁, e₂, he₁, he₂, hae₁, he₁₂, he₂b, henc_e⟩ :=
        encodesAt_elem ⟨hab, hsub⟩ (Finset.mem_univ E)
      obtain ⟨he_set, he_dec⟩ := foSetAt_and_decodeSet_of_encodesAt (k + 1) E e₁ e₂ henc_e
      have he_in : FoInAt w (k + 1) e₁ e₂ a b :=
        (foInAt_iff w (k + 1) e₁ e₂ a b).mpr ⟨hae₁, he₁₂, he₂b,
          fun ⟨z₁, z₂, hz_set, h1, h2, h3, h4⟩ ↦ not_crossing_topElem_of_encodesAt
            ⟨hab, hsub⟩ (Finset.mem_univ E) he₁ he₂ he₁₂ hz_set h1 h2 h3 h4⟩
      exact ⟨e₁, e₂, he_set, he_in,
        foAddAt_of_insert he_set hc_set hd_set (decodeSet_inj_of_encodesAt henc_e) he_dec⟩

/-- `foPsi i` uniquely defines `encodeUniverse i` (Section 4). -/
theorem definesWordFO_foPsi (i : ℕ) : DefinesWordFO (foPsi i) (encodeUniverse i) := by
  constructor
  · let x₀ : Fin (encodeUniverse i).len := ⟨0, (encodeUniverse i).len_pos⟩
    let y₀ : Fin (encodeUniverse i).len :=
      ⟨(encodeUniverse i).len - 1, Nat.sub_lt (encodeUniverse i).len_pos Nat.zero_lt_one⟩
    have huniv := foUnivAt_of_encodesAt i x₀ y₀ (encodesAt_encodeSet i Finset.univ)
    simp only [foPsi, FOFormula.Sat, FOFormula.Eval, eval_foUniv_iff,
      snoc3_zero, snoc3_one, snoc3_two]
    refine ⟨x₀, y₀, fun z ↦ ⟨⟨?_, ?_⟩, huniv⟩⟩
    · rcases Nat.eq_zero_or_pos z.val with h0 | hpos
      · exact Or.inr (Fin.ext h0.symm)
      · exact Or.inl hpos
    · have := z.isLt
      rcases eq_or_lt_of_le (show z.val ≤ (encodeUniverse i).len - 1 by omega) with hlast | hlt
      · exact Or.inr (Fin.ext hlast)
      · exact Or.inl hlt
  · intro w hsat
    simp only [foPsi, FOFormula.Sat, FOFormula.Eval, eval_foUniv_iff,
      snoc3_zero, snoc3_one, snoc3_two] at hsat
    obtain ⟨x, y, hall⟩ := hsat
    obtain ⟨_, hsub⟩ := sound_foUniv (hall ⟨0, w.len_pos⟩).2
    have hx0 : x.val = 0 := by
      rcases (hall ⟨0, w.len_pos⟩).1.1 with hlt | heq
      · have : x.val < 0 := hlt; omega
      · exact congrArg Fin.val heq
    have hy_last : y.val = w.len - 1 := by
      rcases (hall ⟨w.len - 1, Nat.sub_lt w.len_pos Nat.zero_lt_one⟩).1.2 with hlt | heq
      · have : w.len - 1 < y.val := hlt; omega
      · exact (congrArg Fin.val heq).symm
    rw [hx0, hy_last, subword_zero_len_sub_one] at hsub; exact Word.ext hsub

/-- `encodeUniverse i` satisfies the unordered $O(i^3)$-size sentence `foPsiUnordered i`
(Section 4, Corollary 6). -/
theorem sat_foPsiUnordered_encodeUniverse (i : ℕ) :
    (foPsiUnordered i).Sat (encodeUniverse i) := by
  have hsat := (definesWordFO_foPsi i).1
  simp only [foPsi, foPsiUnordered, FOFormula.Sat, FOFormula.Eval,
    eval_foUniv_iff, eval_foUnivUnordered_iff, snoc3_zero, snoc3_one, snoc3_two] at hsat ⊢
  obtain ⟨x, y, hall⟩ := hsat
  exact ⟨x, y, fun z ↦ ⟨(hall z).1, (foOsetAt_and_foUnivUnorderedAt_of_foUnivAt (hall z).2).2⟩⟩

/-- Any model of `foPsiUnordered (i + 1)` has length at least `ntower i` (Section 4,
Corollary 6). -/
theorem ntower_le_len_of_sat_foPsiUnordered (i : ℕ) (w : Word)
    (hsat : (foPsiUnordered (i + 1)).Sat w) : ntower i ≤ w.len := by
  classical
  simp only [foPsiUnordered, FOFormula.Sat, FOFormula.Eval, eval_foUnivUnordered_iff,
    snoc3_zero, snoc3_one, snoc3_two] at hsat
  obtain ⟨x, y, hall⟩ := hsat
  obtain ⟨_, hdec⟩ := sound_foUnivUnordered w (i + 1) x y (hall ⟨0, w.len_pos⟩).2
  have hcard1 : ntower i = (decodeSet w (i + 1) x y).card := by
    rw [hdec, Finset.card_univ, card_hfSet i]
  have hcard2 : (decodeSet w (i + 1) x y).card ≤ (elemPairs w i x y).card := Finset.card_image_le
  have hinj : Set.InjOn Prod.fst ((elemPairs w i x y : Finset (Fin w.len × Fin w.len)) :
      Set (Fin w.len × Fin w.len)) := by
    intro p hp q hq hpq
    have hdp_p := isDyckPrime_of_foSetAt (mem_elemPairs.mp (Finset.mem_coe.mp hp)).1
    have hdp_q := isDyckPrime_of_foSetAt (mem_elemPairs.mp (Finset.mem_coe.mp hq)).1
    rw [hpq] at hdp_p
    exact Prod.ext hpq (Fin.ext (dyckPrime_eq_of_left_eq hdp_p hdp_q))
  have himg := Finset.card_image_of_injOn hinj
  have hle : ((elemPairs w i x y).image Prod.fst).card ≤ w.len :=
    (Finset.card_le_univ _).trans (by simp)
  omega

/-! ### Finiteness of Size-Bounded FO Fragments -/

private theorem finite_foFormula_size_le :
    ∀ (n s : ℕ), Finite {φ : FOFormula s // φ.size ≤ n}
  | 0, s => ⟨⟨fun φ ↦ absurd φ.2 (Nat.not_le_of_gt (FOFormula.one_le_size φ.1)), Fin.elim0,
      fun φ ↦ absurd φ.2 (Nat.not_le_of_gt (FOFormula.one_le_size φ.1)), fun y ↦ y.elim0⟩⟩
  | n + 1, s => by
    have := finite_foFormula_size_le n s; have := finite_foFormula_size_le n (s + 1)
    let S := {φ : FOFormula s // φ.size ≤ n}
    let S1 := {φ : FOFormula (s + 1) // φ.size ≤ n}
    let f : {φ : FOFormula s // φ.size ≤ n + 1} →
        (Fin 6 × Option (Fin s × Fin s)) ⊕ (Fin 4 × S × Option S) ⊕ (Fin 2 × S1) :=
      fun ⟨φ, hφ⟩ ↦ match φ, hφ with
      | .eq i j, _ => .inl (0, some (i, j))
      | .lt i j, _ => .inl (1, some (i, j))
      | .predL i, _ => .inl (2, some (i, i))
      | .predR i, _ => .inl (3, some (i, i))
      | .top, _ => .inl (4, none)
      | .bot, _ => .inl (5, none)
      | .not φ, h => .inr (.inl (0, ⟨φ, by simp [FOFormula.size] at h; omega⟩, none))
      | .and φ ψ, h => .inr (.inl (1, ⟨φ, by simp [FOFormula.size] at h; omega⟩,
          some ⟨ψ, by simp [FOFormula.size] at h; omega⟩))
      | .or φ ψ, h => .inr (.inl (2, ⟨φ, by simp [FOFormula.size] at h; omega⟩,
          some ⟨ψ, by simp [FOFormula.size] at h; omega⟩))
      | .imp φ ψ, h => .inr (.inl (3, ⟨φ, by simp [FOFormula.size] at h; omega⟩,
          some ⟨ψ, by simp [FOFormula.size] at h; omega⟩))
      | .ex φ, h => .inr (.inr (0, ⟨φ, by simp [FOFormula.size] at h; omega⟩))
      | .all φ, h => .inr (.inr (1, ⟨φ, by simp [FOFormula.size] at h; omega⟩))
    refine Finite.of_injective f fun ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩ heq ↦ ?_
    cases φ₁ <;> cases φ₂ <;> simp only [f] at heq <;> try simp [S, S1] at heq
    all_goals exact Subtype.ext (by simp_all)

/-- Every size-bounded fragment `FOFragment n` is finite. -/
instance instFiniteFOFragment (n : ℕ) : Finite (FOFragment n) := finite_foFormula_size_le n 0

/-! ### Main Lower Bounds: Theorem 3, Corollary 5, and Corollary 6 -/

private theorem tower_div_rpow_eq (c i k : ℕ) (hc : 0 < c) (hk : 0 < k) :
    tower ((((c * i ^ k : ℕ) : ℝ) / (c : ℝ)) ^ ((1 : ℝ) / (k : ℝ))) = ntower i := by
  have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hdiv : ((c * i ^ k : ℕ) : ℝ) / (c : ℝ) = ((i : ℝ) ^ (k : ℕ)) := by
    push_cast; exact mul_div_cancel_left₀ _ hc_ne
  rw [hdiv, ← Real.rpow_natCast (i : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg i),
    mul_one_div_cancel hk_ne, Real.rpow_one, tower_natCast]

/-- **Theorem 3** (`singlewords.tex`, Section 4): there is a constant $c > 0$ such that for
infinitely many $n \in \mathbb{N}$,
$\mathrm{DN}(\mathrm{FO}[n]) \ge \mathrm{tower}(\sqrt[5]{n/c})$. -/
theorem fo_defNum_lower_bound :
    ∃ c : ℕ, 0 < c ∧ ∀ N₀ : ℕ, ∃ n : ℕ,
      N₀ ≤ n ∧ tower (((n : ℝ) / (c : ℝ)) ^ ((1 : ℝ) / 5)) ≤ defNumFO (FOFragment n) := by
  obtain ⟨c, hc, hsize⟩ := exists_size_foPsi_le
  refine ⟨c, hc, fun N₀ ↦ ?_⟩
  let i := max 1 N₀
  have hi1 : 1 ≤ i := le_max_left 1 N₀; have hiN : N₀ ≤ i := le_max_right 1 N₀
  refine ⟨c * i ^ 5,
    hiN.trans ((Nat.le_self_pow (by omega) i).trans (Nat.le_mul_of_pos_left _ hc)), ?_⟩
  have hbdd : BddAbove {m : ℕ | ∃ w ∈ DefSetFO (FOFragment (c * i ^ 5)), w.len = m} := by
    refine (Set.toFinite (maxModelLenFO '' FOFragment (c * i ^ 5))).bddAbove.mono ?_
    rintro m ⟨w, ⟨φ, hφ, hdef_w⟩, rfl⟩
    exact ⟨φ, hφ, (minModelLenFO_eq_and_maxModelLenFO_eq_of_defines hdef_w).2⟩
  have hle_def : (encodeUniverse (i + 1)).len ≤ defNumFO (FOFragment (c * i ^ 5)) :=
    le_csSup hbdd ⟨encodeUniverse (i + 1),
      ⟨foPsi (i + 1), hsize i hi1, definesWordFO_foPsi (i + 1)⟩, rfl⟩
  rw [show ((1 : ℝ) / 5) = ((1 : ℝ) / ((5 : ℕ) : ℝ)) by norm_num,
    tower_div_rpow_eq c i 5 hc (by omega)]
  exact (ntower_le_len_encodeUniverse_succ i).trans hle_def

/-- **Corollary 5** (`singlewords.tex`, Section 4): there is a constant $c > 0$ such that for
infinitely many $n \in \mathbb{N}$,
$\mathrm{H}(\mathrm{FO}[n]) \ge \mathrm{tower}(\sqrt[5]{n/c})$. -/
theorem fo_hanfNum_lower_bound :
    ∃ c : ℕ, 0 < c ∧ ∀ N₀ : ℕ, ∃ n : ℕ,
      N₀ ≤ n ∧ tower (((n : ℝ) / (c : ℝ)) ^ ((1 : ℝ) / 5)) ≤ hanfNumFO (FOFragment n) := by
  obtain ⟨c, hc, hbound⟩ := fo_defNum_lower_bound
  refine ⟨c, hc, fun N₀ ↦ ?_⟩
  obtain ⟨n, hn, hdn⟩ := hbound N₀
  exact ⟨n, hn, hdn.trans (defNumFO_le_hanfNumFO (Set.toFinite _).bddAbove)⟩

/-- **Corollary 6** (`singlewords.tex`, Section 4): there is a constant $c > 0$ such that for
arbitrarily large $n \in \mathbb{N}$,
$\mathrm{LS}(\mathrm{FO}[n]) \ge \mathrm{tower}(\sqrt[3]{n/c})$. -/
theorem fo_lsNum_lower_bound :
    ∃ c : ℕ, 0 < c ∧ ∀ N₀ : ℕ, ∃ n : ℕ,
      N₀ ≤ n ∧ tower (((n : ℝ) / (c : ℝ)) ^ ((1 : ℝ) / 3)) ≤ lsNumFO (FOFragment n) := by
  obtain ⟨c, hc, hsize⟩ := exists_size_foPsiUnordered_le
  refine ⟨c, hc, fun N₀ ↦ ?_⟩
  let i := max 1 N₀
  have hi1 : 1 ≤ i := le_max_left 1 N₀; have hiN : N₀ ≤ i := le_max_right 1 N₀
  refine ⟨c * i ^ 3,
    hiN.trans ((Nat.le_self_pow (by omega) i).trans (Nat.le_mul_of_pos_left _ hc)), ?_⟩
  have hne : {m : ℕ | ∃ w : Word, w.len = m ∧ (foPsiUnordered (i + 1)).Sat w}.Nonempty :=
    ⟨(encodeUniverse (i + 1)).len, encodeUniverse (i + 1), rfl,
      sat_foPsiUnordered_encodeUniverse (i + 1)⟩
  have hmin : ntower i ≤ minModelLenFO (foPsiUnordered (i + 1)) :=
    le_csInf hne fun m ⟨w, hlen, hsat⟩ ↦ hlen ▸ ntower_le_len_of_sat_foPsiUnordered i w hsat
  have hls : minModelLenFO (foPsiUnordered (i + 1)) ≤ lsNumFO (FOFragment (c * i ^ 3)) :=
    le_csSup (Set.toFinite _).bddAbove ⟨foPsiUnordered (i + 1), hsize i hi1, rfl⟩
  rw [show ((1 : ℝ) / 3) = ((1 : ℝ) / ((3 : ℕ) : ℝ)) by norm_num,
    tower_div_rpow_eq c i 3 hc (by omega)]
  exact hmin.trans hls

end Papers.arxiv_2202_10180
