module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samira Attou, Ludovic Mignot, Clément
   Miklarz, Florent Nicart, "Monadic Expressions and their Derivatives", arXiv:2208.14724,
   https://arxiv.org/abs/2208.14724, DOI: https://doi.org/10.4204/EPTCS.367.4. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14724.Expressions
public import Papers.arxiv_2208_14724.Operad

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Monadic Supports and Expressive Supports

This module formalizes the support structures and the three concrete expressive supports from
Section 4 of Attou, Mignot, Miklarz, and Nicart, *Monadic Expressions and their Derivatives*
(`arXiv:2208.14724`, `main.tex:485-678`):

* `StrictMonadicSupport` (`main.tex:561-570`): full algebraic monadic-support structure
  `(M, +, ×, 1, 0, ±, 0̲, ⋉, ▷, ◁, ⋇)` with monoid, semimodule, and operad-module axioms.
* `ExpressiveSupport` (`main.tex:572-580`): expressive support equipped with `toExp` satisfying
  Eqs. (2)–(7) (with the typeset `▷`/`◁` swap in `main.tex:577-578` aligned with
  `main.tex:567-568` and Definition 5) and `StrictMonadicSupport.toExpressiveSupport`.
* The three concrete expressive supports:
  * `maybeSupport` (Example "The `Maybe` support", `main.tex:584-622`),
  * `finsetSupport` (Example "The `Set` support" on finite sets, `main.tex:624-648`),
  * `linCombSupport` (Example "The `LinComb(𝕂)` support" for any semiring `K`,
    `main.tex:650-676`).
* Formalization-note counterexamples (`maybeSupport_rmul_zero_ne`, `finsetSupport_rmul_add_ne`,
  `linCombSupport_rmul_add_ne`, `linCombSupport_rsmul_add_ne`) proving that on the unquotiented
  carriers `Option`, `FinsetM`, and `LinComb`, strict right-semimodule laws fail even after
  identifying series-equivalent expressions, whereas all expressive-support identities hold
  exactly.
-/

public section

namespace Papers.arxiv_2208_14724

universe u

/-! ## Strict Monadic Supports and Expressive Supports (`main.tex:561-580`) -/

/-- A strict monadic support `(M, +, ×, 1, 0, ±, 0̲, ⋉, ▷, ◁, ⋇)` satisfying all algebraic axioms
listed in `main.tex:561-570`: `(M(Exp), ±, 0̲)` is a commutative monoid, `⋉` is an `Exp`-right-
semimodule action, `▷` is an `M(1)`-left-semimodule action, `◁` is an `M(1)`-right-semimodule
action, and `⋇` is an operad-module action for `endOperad (M(1))`. -/
structure StrictMonadicSupport (M : Type u → Type u) [Monad M] [LawfulMonad M]
    [Semiring (M PUnit.{u + 1})] (A : Type u) : Type (u + 1) where
  /-- Zero element `0̲ ∈ M(Exp(A))`. -/
  zero : M (ProperExpr M A)
  /-- Addition `m ± m'` on `M(Exp(A))`. -/
  add : M (ProperExpr M A) → M (ProperExpr M A) → M (ProperExpr M A)
  /-- Right concatenation action `m ⋉ F`. -/
  rmul : M (ProperExpr M A) → ProperExpr M A → M (ProperExpr M A)
  /-- Left scalar action `x ▷ m`. -/
  lsmul : M PUnit.{u + 1} → M (ProperExpr M A) → M (ProperExpr M A)
  /-- Right scalar action `m ◁ x`. -/
  rsmul : M (ProperExpr M A) → M PUnit.{u + 1} → M (ProperExpr M A)
  /-- Operadic action `f ⋇ (m₁, ..., mₙ)` of `endOperad (M(1))`. -/
  opMod : OperadModule (endOperad (M PUnit.{u + 1})) (M (ProperExpr M A))
  /-- Associativity of `±`. -/
  add_assoc : ∀ m₁ m₂ m₃, add (add m₁ m₂) m₃ = add m₁ (add m₂ m₃)
  /-- Left identity `0̲ ± m = m`. -/
  zero_add : ∀ m, add zero m = m
  /-- Right identity `m ± 0̲ = m`. -/
  add_zero : ∀ m, add m zero = m
  /-- Commutativity of `±`. -/
  add_comm : ∀ m₁ m₂, add m₁ m₂ = add m₂ m₁
  /-- Right semimodule associativity `(m ⋉ F₁) ⋉ F₂ = m ⋉ (F₁ · F₂)`. -/
  rmul_mul : ∀ m F₁ F₂, rmul (rmul m F₁) F₂ = rmul m (ProperExpr.mul F₁ F₂)
  /-- Right semimodule distributivity in `F`. -/
  rmul_add : ∀ m F₁ F₂, rmul m (ProperExpr.add F₁ F₂) = add (rmul m F₁) (rmul m F₂)
  /-- Right semimodule distributivity in `m`. -/
  add_rmul : ∀ m₁ m₂ F, rmul (add m₁ m₂) F = add (rmul m₁ F) (rmul m₂ F)
  /-- Right semimodule unit `m ⋉ ε = m`. -/
  rmul_one : ∀ m, rmul m ProperExpr.eps = m
  /-- Right semimodule zero annihilation `m ⋉ ∅ = 0̲`. -/
  rmul_zero : ∀ m, rmul m ProperExpr.empty = zero
  /-- Right semimodule zero element `0̲ ⋉ F = 0̲`. -/
  zero_rmul : ∀ F, rmul zero F = zero
  /-- Left `M(1)`-semimodule associativity `(x * y) ▷ m = x ▷ (y ▷ m)`. -/
  lsmul_mul : ∀ x y m, lsmul (x * y) m = lsmul x (lsmul y m)
  /-- Left `M(1)`-semimodule left distributivity `(x + y) ▷ m = (x ▷ m) ± (y ▷ m)`. -/
  add_lsmul : ∀ x y m, lsmul (x + y) m = add (lsmul x m) (lsmul y m)
  /-- Left `M(1)`-semimodule right distributivity `x ▷ (m ± m') = (x ▷ m) ± (x ▷ m')`. -/
  lsmul_add : ∀ x m₁ m₂, lsmul x (add m₁ m₂) = add (lsmul x m₁) (lsmul x m₂)
  /-- Left `M(1)`-semimodule unit `1 ▷ m = m`. -/
  one_lsmul : ∀ m, lsmul 1 m = m
  /-- Left `M(1)`-semimodule zero annihilation `0 ▷ m = 0̲`. -/
  zero_lsmul : ∀ m, lsmul 0 m = zero
  /-- Left `M(1)`-semimodule zero element `x ▷ 0̲ = 0̲`. -/
  lsmul_zero : ∀ x, lsmul x zero = zero
  /-- Right `M(1)`-semimodule associativity `(m ◁ x) ◁ y = m ◁ (x * y)`. -/
  rsmul_mul : ∀ m x y, rsmul (rsmul m x) y = rsmul m (x * y)
  /-- Right `M(1)`-semimodule right distributivity `m ◁ (x + y) = (m ◁ x) ± (m ◁ y)`. -/
  rsmul_add : ∀ m x y, rsmul m (x + y) = add (rsmul m x) (rsmul m y)
  /-- Right `M(1)`-semimodule left distributivity `(m ± m') ◁ x = (m ◁ x) ± (m' ◁ x)`. -/
  add_rsmul : ∀ m₁ m₂ x, rsmul (add m₁ m₂) x = add (rsmul m₁ x) (rsmul m₂ x)
  /-- Right `M(1)`-semimodule unit `m ◁ 1 = m`. -/
  rsmul_one : ∀ m, rsmul m 1 = m
  /-- Right `M(1)`-semimodule zero annihilation `m ◁ 0 = 0̲`. -/
  rsmul_zero : ∀ m, rsmul m 0 = zero
  /-- Right `M(1)`-semimodule zero element `0̲ ◁ x = 0̲`. -/
  zero_rsmul : ∀ x, rsmul zero x = zero

/-- An expressive support (`main.tex:572-580`) provides the support operations
`(0̲, ±, ⋉, ▷, ◁, ⋇)` and the expression-extraction map `toExp : M(Exp(A)) → Exp(A)` satisfying
Eqs. (2)–(7) (with expressions compared by their denoted formal series per `main.tex:463`, and
with `▷` left-acting and `◁` right-acting per `main.tex:567-568` and Definition 5). -/
structure ExpressiveSupport (M : Type u → Type u) [Monad M] [LawfulMonad M]
    [Semiring (M PUnit.{u + 1})] (A : Type u) : Type (u + 1) where
  /-- Zero element `0̲ ∈ M(Exp(A))`. -/
  zero : M (ProperExpr M A)
  /-- Addition `m ± m'` on `M(Exp(A))`. -/
  add : M (ProperExpr M A) → M (ProperExpr M A) → M (ProperExpr M A)
  /-- Right concatenation action `m ⋉ F`. -/
  rmul : M (ProperExpr M A) → ProperExpr M A → M (ProperExpr M A)
  /-- Left scalar action `x ▷ m`. -/
  lsmul : M PUnit.{u + 1} → M (ProperExpr M A) → M (ProperExpr M A)
  /-- Right scalar action `m ◁ x`. -/
  rsmul : M (ProperExpr M A) → M PUnit.{u + 1} → M (ProperExpr M A)
  /-- Operadic action `f ⋇ (m₁, ..., mₙ)` of `n`-ary functions on `M(1)`. -/
  opAct : {n : ℕ} → ((Fin n → M PUnit.{u + 1}) → M PUnit.{u + 1}) →
    (Fin n → M (ProperExpr M A)) → M (ProperExpr M A)
  /-- Expression extraction map `toExp : M(Exp(A)) → Exp(A)`. -/
  toExp : M (ProperExpr M A) → ProperExpr M A
  /-- Eq. (2) (`main.tex:574`): `weight_w(toExp(m)) = m >>= weight_w`. -/
  weight_toExp : ∀ (w : List A) (m : M (ProperExpr M A)),
    ProperExpr.weight w (toExp m) = (m >>= ProperExpr.weight w)
  /-- `toExp(0̲)` denotes the zero series `0`. -/
  series_toExp_zero : (toExp zero).series = 0
  /-- Eq. (3) (`main.tex:575`): `toExp(m ⋉ F) = toExp(m) · F` (equal series). -/
  series_toExp_rmul : ∀ m F, (toExp (rmul m F)).series = (toExp m).series * F.series
  /-- Eq. (4) (`main.tex:576`): `toExp(m ± m') = toExp(m) + toExp(m')` (equal series). -/
  series_toExp_add : ∀ m m', (toExp (add m m')).series = (toExp m).series + (toExp m').series
  /-- Eq. (5) (`main.tex:577`, left action `▷`): `toExp(x ▷ m) = x ⊙ toExp(m)` (equal series). -/
  series_toExp_lsmul : ∀ x m,
    (toExp (lsmul x m)).series = FormalSeries.lsmul x (toExp m).series
  /-- Eq. (6) (`main.tex:578`, right action `◁`): `toExp(m ◁ x) = toExp(m) ⊙ x` (equal series). -/
  series_toExp_rsmul : ∀ m x,
    (toExp (rsmul m x)).series = FormalSeries.rsmul (toExp m).series x
  /-- Eq. (7) (`main.tex:579`): `toExp(f ⋇ (m₁, ..., mₙ)) = f(toExp(m₁), ..., toExp(mₙ))`. -/
  series_toExp_opAct : ∀ {n : ℕ} (f : (Fin n → M PUnit.{u + 1}) → M PUnit.{u + 1})
    (ms : Fin n → M (ProperExpr M A)),
    (toExp (opAct f ms)).series = FormalSeries.applyOp f (fun i ↦ (toExp (ms i)).series)

/-- Every `StrictMonadicSupport` equipped with a map `toExp` satisfying Eqs. (2)–(7)
automatically gives an `ExpressiveSupport` (the zero-series law for `0̲` follows from
`0 ▷ 0̲ = 0̲` and `toExp(0 ▷ 0̲) = 0 ⊙ toExp(0̲)`). -/
def StrictMonadicSupport.toExpressiveSupport {M : Type u → Type u} [Monad M] [LawfulMonad M]
    [Semiring (M PUnit.{u + 1})] {A : Type u} (S : StrictMonadicSupport M A)
    (toExp : M (ProperExpr M A) → ProperExpr M A)
    (h_weight : ∀ w m, ProperExpr.weight w (toExp m) = (m >>= ProperExpr.weight w))
    (h_rmul : ∀ m F, (toExp (S.rmul m F)).series = (toExp m).series * F.series)
    (h_add : ∀ m m', (toExp (S.add m m')).series = (toExp m).series + (toExp m').series)
    (h_lsmul : ∀ x m, (toExp (S.lsmul x m)).series = FormalSeries.lsmul x (toExp m).series)
    (h_rsmul : ∀ m x, (toExp (S.rsmul m x)).series = FormalSeries.rsmul (toExp m).series x)
    (h_opAct : ∀ {n : ℕ} (f : (Fin n → M PUnit.{u + 1}) → M PUnit.{u + 1})
      (ms : Fin n → M (ProperExpr M A)),
      (toExp (S.opMod.act f ms)).series =
        FormalSeries.applyOp f (fun i ↦ (toExp (ms i)).series)) :
    ExpressiveSupport M A where
  zero := S.zero
  add := S.add
  rmul := S.rmul
  lsmul := S.lsmul
  rsmul := S.rsmul
  opAct := S.opMod.act
  toExp := toExp
  weight_toExp := h_weight
  series_toExp_zero := by
    apply FormalSeries.ext; funext w
    have h0 := congrArg (fun T ↦ T.coeff w) (h_lsmul 0 S.zero)
    rw [S.zero_lsmul S.zero] at h0
    simpa [FormalSeries.lsmul_coeff, FormalSeries.zero_coeff] using h0
  series_toExp_rmul := h_rmul
  series_toExp_add := h_add
  series_toExp_lsmul := h_lsmul
  series_toExp_rsmul := h_rsmul
  series_toExp_opAct := h_opAct

/-! ## Example: The `Maybe` (`Option`) Expressive Support (`main.tex:584-622`) -/

section MaybeSupport

/-- Extraction map `toExp : Option (ProperExpr Option A) → ProperExpr Option A`
(`main.tex:587-588`). -/
def maybeToExp {A : Type u} : Option (ProperExpr Option A) → ProperExpr Option A
  | none => ProperExpr.empty
  | some E => E

/-- Addition `±` on `Option (ProperExpr Option A)` (`main.tex:602-604`). -/
def maybeAdd {A : Type u} :
    Option (ProperExpr Option A) → Option (ProperExpr Option A) → Option (ProperExpr Option A)
  | none, m => m
  | m, none => m
  | some E₁, some E₂ => some (ProperExpr.add E₁ E₂)

/-- The `Maybe` (`Option`) expressive support corresponding to Brzozowski derivatives
(`main.tex:584-622`). -/
def maybeSupport (A : Type u) : ExpressiveSupport Option A where
  zero := none
  add := maybeAdd
  rmul m F := (fun E ↦ ProperExpr.mul E F) <$> m
  lsmul x m := x >>= fun _ ↦ m
  rsmul m x := x >>= fun _ ↦ m
  opAct f ms := pure (ProperExpr.func f (fun i ↦ maybeToExp (ms i)))
  toExp := maybeToExp
  weight_toExp w m := by
    cases m with
    | none =>
      simp only [maybeToExp, ProperExpr.weight_empty]
      rfl
    | some E => rfl
  series_toExp_zero := by simp [maybeToExp]
  series_toExp_rmul m F := by
    cases m with
    | none => simp [maybeToExp]
    | some E => simp [maybeToExp]
  series_toExp_add m m' := by
    cases m with
    | none => simp [maybeToExp, maybeAdd]
    | some E₁ =>
      cases m' with
      | none => simp [maybeToExp, maybeAdd]
      | some E₂ => simp [maybeToExp, maybeAdd]
  series_toExp_lsmul x m := by
    cases x with
    | none =>
      apply FormalSeries.ext; funext w
      rw [FormalSeries.lsmul_coeff]
      change (maybeToExp none).series.coeff w = (0 : Option PUnit.{u + 1}) * _
      simp [maybeToExp]
    | some u =>
      cases u
      apply FormalSeries.ext; funext w
      rw [FormalSeries.lsmul_coeff]
      change (maybeToExp m).series.coeff w = (1 : Option PUnit.{u + 1}) * _
      simp
  series_toExp_rsmul m x := by
    cases x with
    | none =>
      apply FormalSeries.ext; funext w
      rw [FormalSeries.rsmul_coeff]
      change (maybeToExp none).series.coeff w = _ * (0 : Option PUnit.{u + 1})
      simp [maybeToExp]
    | some u =>
      cases u
      apply FormalSeries.ext; funext w
      rw [FormalSeries.rsmul_coeff]
      change (maybeToExp m).series.coeff w = _ * (1 : Option PUnit.{u + 1})
      simp
  series_toExp_opAct f ms := by
    change (maybeToExp (some (ProperExpr.func f fun i ↦ maybeToExp (ms i)))).series = _
    simp [maybeToExp]

end MaybeSupport

/-! ## Example: The `Set` (`FinsetM`) Expressive Support (`main.tex:624-648`) -/

section FinsetSupport

private theorem finsetM_mem_list_sum_iff {L : List (FinsetM PUnit.{u + 1})} :
    PUnit.unit ∈ L.sum.toFinset ↔ ∃ x ∈ L, PUnit.unit ∈ x.toFinset := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, FinsetM.mem_add_toFinset, ih]
    simp

private theorem finsetM_mem_finset_sum_iff {ι : Type*} (s : Finset ι)
    (f : ι → FinsetM PUnit.{u + 1}) :
    PUnit.unit ∈ (∑ i ∈ s, f i).toFinset ↔ ∃ i ∈ s, PUnit.unit ∈ (f i).toFinset := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, FinsetM.mem_add_toFinset, ih]
    simp

/-- Extraction map `toExp : FinsetM (ProperExpr FinsetM A) → ProperExpr FinsetM A` summing the
elements of a finite set of expressions (`main.tex:627`). -/
noncomputable def finsetToExp {A : Type u} (R : FinsetM (ProperExpr FinsetM A)) :
    ProperExpr FinsetM A :=
  ProperExpr.sumList R.toFinset.toList

private theorem finset_weight_toExp {A : Type u} (w : List A)
    (R : FinsetM (ProperExpr FinsetM A)) :
    ProperExpr.weight w (finsetToExp R) = (R >>= ProperExpr.weight w) := by
  ext ⟨⟩
  rw [finsetToExp, ProperExpr.weight_sumList, finsetM_mem_list_sum_iff, FinsetM.mem_bind_iff]
  simp only [List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨_, ⟨E, hE, rfl⟩, hmem⟩; exact ⟨E, hE, hmem⟩
  · rintro ⟨E, hE, hmem⟩; exact ⟨ProperExpr.weight w E, ⟨E, hE, rfl⟩, hmem⟩

/-- The `Set` (`FinsetM`) expressive support corresponding to Antimirov partial derivatives
(`main.tex:624-648`). -/
noncomputable def finsetSupport (A : Type u) : ExpressiveSupport FinsetM A where
  zero := ⟨∅⟩
  add R₁ R₂ := by classical exact ⟨R₁.toFinset ∪ R₂.toFinset⟩
  rmul m F := (fun E ↦ ProperExpr.mul E F) <$> m
  lsmul x m := x >>= fun _ ↦ m
  rsmul m x := x >>= fun _ ↦ m
  opAct f ms := pure (ProperExpr.func f (fun i ↦ finsetToExp (ms i)))
  toExp := finsetToExp
  weight_toExp := finset_weight_toExp
  series_toExp_zero := by
    apply FormalSeries.ext; funext w
    rw [← ProperExpr.weight_eq_series_coeff, finset_weight_toExp, FormalSeries.zero_coeff]
    ext ⟨⟩
    simp [FinsetM.mem_bind_iff]
  series_toExp_rmul m F := by
    apply FormalSeries.ext; funext w
    rw [← ProperExpr.weight_eq_series_coeff, finset_weight_toExp, FormalSeries.mul_coeff]
    ext ⟨⟩
    rw [FinsetM.mem_bind_iff, finsetM_mem_finset_sum_iff]
    constructor
    · rintro ⟨E', hE', hw⟩
      rw [FinsetM.mem_map_iff] at hE'
      obtain ⟨E, hE, rfl⟩ := hE'
      rw [ProperExpr.weight_mul, finsetM_mem_finset_sum_iff] at hw
      obtain ⟨i, hi, hmul⟩ := hw
      rw [FinsetM.mem_mul_toFinset] at hmul
      refine ⟨i, hi, ?_⟩
      rw [FinsetM.mem_mul_toFinset]
      refine ⟨?_, ?_⟩
      · rw [← ProperExpr.weight_eq_series_coeff, finset_weight_toExp, FinsetM.mem_bind_iff]
        exact ⟨E, hE, hmul.1⟩
      · rw [← ProperExpr.weight_eq_series_coeff]; exact hmul.2
    · rintro ⟨i, hi, hmul⟩
      rw [FinsetM.mem_mul_toFinset] at hmul
      have h1 : PUnit.unit ∈ (m >>= ProperExpr.weight (w.take i)).toFinset := by
        rw [← finset_weight_toExp, ProperExpr.weight_eq_series_coeff]; exact hmul.1
      rw [FinsetM.mem_bind_iff] at h1
      obtain ⟨E, hE, hEw⟩ := h1
      refine ⟨ProperExpr.mul E F, (FinsetM.mem_map_iff _ _ _).mpr ⟨E, hE, rfl⟩, ?_⟩
      rw [ProperExpr.weight_mul, finsetM_mem_finset_sum_iff]
      refine ⟨i, hi, (FinsetM.mem_mul_toFinset _ _ _).mpr ⟨hEw, ?_⟩⟩
      rw [ProperExpr.weight_eq_series_coeff]; exact hmul.2
  series_toExp_add m m' := by
    classical
    apply FormalSeries.ext; funext w
    rw [FormalSeries.add_coeff, ← ProperExpr.weight_eq_series_coeff,
      ← ProperExpr.weight_eq_series_coeff, ← ProperExpr.weight_eq_series_coeff,
      finset_weight_toExp, finset_weight_toExp, finset_weight_toExp]
    ext ⟨⟩
    simp only [FinsetM.mem_bind_iff, FinsetM.mem_add_toFinset, Finset.mem_union]
    constructor
    · rintro ⟨E, hE | hE, hw⟩
      · exact Or.inl ⟨E, hE, hw⟩
      · exact Or.inr ⟨E, hE, hw⟩
    · rintro (⟨E, hE, hw⟩ | ⟨E, hE, hw⟩)
      · exact ⟨E, Or.inl hE, hw⟩
      · exact ⟨E, Or.inr hE, hw⟩
  series_toExp_lsmul x m := by
    apply FormalSeries.ext; funext w
    rw [FormalSeries.lsmul_coeff, ← ProperExpr.weight_eq_series_coeff,
      ← ProperExpr.weight_eq_series_coeff, finset_weight_toExp, finset_weight_toExp]
    ext ⟨⟩
    simp only [FinsetM.mem_bind_iff, FinsetM.mem_mul_toFinset]
    constructor
    · rintro ⟨E, ⟨⟨⟩, hx, hEm⟩, hw⟩; exact ⟨hx, ⟨E, hEm, hw⟩⟩
    · rintro ⟨hx, ⟨E, hEm, hw⟩⟩; exact ⟨E, ⟨PUnit.unit, hx, hEm⟩, hw⟩
  series_toExp_rsmul m x := by
    apply FormalSeries.ext; funext w
    rw [FormalSeries.rsmul_coeff, ← ProperExpr.weight_eq_series_coeff,
      ← ProperExpr.weight_eq_series_coeff, finset_weight_toExp, finset_weight_toExp]
    ext ⟨⟩
    simp only [FinsetM.mem_bind_iff, FinsetM.mem_mul_toFinset]
    constructor
    · rintro ⟨E, ⟨⟨⟩, hx, hEm⟩, hw⟩; exact ⟨⟨E, hEm, hw⟩, hx⟩
    · rintro ⟨⟨E, hEm, hw⟩, hx⟩; exact ⟨E, ⟨PUnit.unit, hx, hEm⟩, hw⟩
  series_toExp_opAct f ms := by
    apply FormalSeries.ext; funext w
    rw [FormalSeries.applyOp_coeff, ← ProperExpr.weight_eq_series_coeff,
      finset_weight_toExp, pure_bind, ProperExpr.weight_func]
    congr 1; funext i; exact ProperExpr.weight_eq_series_coeff w (finsetToExp (ms i))

end FinsetSupport

/-! ## Example: The `LinComb(𝕂)` Expressive Support (`main.tex:650-676`) -/

section LinCombSupport

variable (K : Type u) [Semiring K]

/-- Extraction map `toExp : LinComb K (ProperExpr (LinComb K) A) → ProperExpr (LinComb K) A`
mapping `(k₁, E₁) ⊞ ⋯ ⊞ (kₙ, Eₙ)` to `k₁ ⊙ E₁ + ⋯ + kₙ ⊙ Eₙ` (`main.tex:653`). -/
noncomputable def linCombToExp {A : Type u} (R : LinComb K (ProperExpr (LinComb K) A)) :
    ProperExpr (LinComb K) A :=
  ProperExpr.sumList
    (R.toFinsupp.support.toList.map fun E ↦
      ProperExpr.lsmul (LinComb.ofScalar (R.toFinsupp E)) E)

private theorem toScalar_list_sum {L : List (LinComb K PUnit.{u + 1})} :
    LinComb.toScalar L.sum = (L.map LinComb.toScalar).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [ih]

private theorem toScalar_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → LinComb K PUnit.{u + 1}) :
    LinComb.toScalar (∑ i ∈ s, f i) = ∑ i ∈ s, LinComb.toScalar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem list_map_toList_sum {α : Type*} (s : Finset α) (f : α → K) :
    (s.toList.map f).sum = ∑ a ∈ s, f a := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private theorem linComb_weight_toExp {A : Type u} (w : List A)
    (R : LinComb K (ProperExpr (LinComb K) A)) :
    ProperExpr.weight w (linCombToExp K R) = (R >>= ProperExpr.weight w) := by
  apply LinComb.ext_punit
  rw [linCombToExp, ProperExpr.weight_sumList, toScalar_list_sum, List.map_map, List.map_map]
  have hmap :
      (R.toFinsupp.support.toList.map
        ((LinComb.toScalar ∘ ProperExpr.weight w) ∘
          fun E ↦ ProperExpr.lsmul (LinComb.ofScalar (R.toFinsupp E)) E)) =
      R.toFinsupp.support.toList.map
        fun E ↦ R.toFinsupp E * (ProperExpr.weight w E).toFinsupp PUnit.unit := by
    congr 1; funext E
    simp only [Function.comp_apply, ProperExpr.weight_lsmul, LinComb.toScalar_mul,
      LinComb.toScalar_ofScalar]
    rw [LinComb.toScalar_eq_apply]
  rw [hmap, list_map_toList_sum, LinComb.toScalar_eq_apply]
  exact (LinComb.bind_toFinsupp_apply R (ProperExpr.weight w) PUnit.unit).symm

/-- The `LinComb(𝕂)` expressive support for any semiring `K`, corresponding to Lombardy–Sakarovitch
weighted derivatives (`main.tex:650-676`). Note: `zero` is the empty linear combination `0` in
`LinComb K (ProperExpr (LinComb K) A)` (correcting the typeset `(0, ⊤)` in `main.tex:663`). -/
noncomputable def linCombSupport (A : Type u) : ExpressiveSupport (LinComb K) A where
  zero := 0
  add R₁ R₂ := R₁ + R₂
  rmul m F := (fun E ↦ ProperExpr.mul E F) <$> m
  lsmul x m := x >>= fun _ ↦ m
  rsmul m x := (fun E ↦ ProperExpr.rsmul E x) <$> m
  opAct f ms := pure (ProperExpr.func f (fun i ↦ linCombToExp K (ms i)))
  toExp := linCombToExp K
  weight_toExp := linComb_weight_toExp K
  series_toExp_zero := by
    apply FormalSeries.ext; funext w
    rw [← ProperExpr.weight_eq_series_coeff, linComb_weight_toExp, FormalSeries.zero_coeff]
    apply LinComb.ext_punit
    rw [LinComb.toScalar_zero, LinComb.toScalar_eq_apply, LinComb.bind_toFinsupp_apply]
    simp
  series_toExp_rmul m F := by
    apply FormalSeries.ext; funext w
    rw [← ProperExpr.weight_eq_series_coeff, linComb_weight_toExp, FormalSeries.mul_coeff]
    apply LinComb.ext_punit
    rw [toScalar_finset_sum]
    have hbind : ((fun E ↦ ProperExpr.mul E F) <$> m >>= ProperExpr.weight w) =
        m >>= fun E ↦ ProperExpr.weight w (ProperExpr.mul E F) := by
      rw [map_eq_pure_bind, bind_assoc]
      congr 1; funext E; exact pure_bind _ _
    rw [hbind, LinComb.toScalar_eq_apply, LinComb.bind_toFinsupp_apply]
    change ∑ E ∈ m.toFinsupp.support,
        m.toFinsupp E * (ProperExpr.weight w (ProperExpr.mul E F)).toFinsupp PUnit.unit =
      ∑ i ∈ Finset.range (w.length + 1),
        LinComb.toScalar ((linCombToExp K m).series.coeff (w.take i) * F.series.coeff (w.drop i))
    have h1 : ∑ E ∈ m.toFinsupp.support,
        m.toFinsupp E * (ProperExpr.weight w (ProperExpr.mul E F)).toFinsupp PUnit.unit =
        ∑ E ∈ m.toFinsupp.support, ∑ i ∈ Finset.range (w.length + 1),
          (m.toFinsupp E * LinComb.toScalar (ProperExpr.weight (w.take i) E)) *
            LinComb.toScalar (ProperExpr.weight (w.drop i) F) := by
      refine Finset.sum_congr rfl fun E _ ↦ ?_
      rw [← LinComb.toScalar_eq_apply, ProperExpr.weight_mul, toScalar_finset_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinComb.toScalar_mul, mul_assoc]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul, LinComb.toScalar_mul, ← ProperExpr.weight_eq_series_coeff,
      ← ProperExpr.weight_eq_series_coeff, linComb_weight_toExp]
    congr 1
    rw [LinComb.toScalar_eq_apply, LinComb.bind_toFinsupp_apply]
    exact Finset.sum_congr rfl fun E _ ↦ by rw [LinComb.toScalar_eq_apply]
  series_toExp_add m m' := by
    apply FormalSeries.ext; funext w
    rw [FormalSeries.add_coeff, ← ProperExpr.weight_eq_series_coeff,
      ← ProperExpr.weight_eq_series_coeff, ← ProperExpr.weight_eq_series_coeff,
      linComb_weight_toExp, linComb_weight_toExp, linComb_weight_toExp, LinComb.bind_add]
  series_toExp_lsmul x m := by
    apply FormalSeries.ext; funext w
    rw [FormalSeries.lsmul_coeff, ← ProperExpr.weight_eq_series_coeff,
      ← ProperExpr.weight_eq_series_coeff, linComb_weight_toExp, linComb_weight_toExp, bind_assoc]
    apply LinComb.ext_punit
    rw [LinComb.toScalar_mul, LinComb.toScalar_eq_apply, LinComb.bind_toFinsupp_apply]
    conv_lhs => rw [← LinComb.ofScalar_toScalar x]
    rw [LinComb.ofScalar_toFinsupp, Finsupp.sum_single_index (zero_mul _),
      LinComb.toScalar_eq_apply, LinComb.toScalar_eq_apply]
  series_toExp_rsmul m x := by
    apply FormalSeries.ext; funext w
    rw [FormalSeries.rsmul_coeff, ← ProperExpr.weight_eq_series_coeff,
      ← ProperExpr.weight_eq_series_coeff, linComb_weight_toExp, linComb_weight_toExp]
    have hbind : ((fun E ↦ ProperExpr.rsmul E x) <$> m >>= ProperExpr.weight w) =
        m >>= fun E ↦ ProperExpr.weight w (ProperExpr.rsmul E x) := by
      rw [map_eq_pure_bind, bind_assoc]
      congr 1; funext E; exact pure_bind _ _
    rw [hbind]
    apply LinComb.ext_punit
    rw [LinComb.toScalar_mul, LinComb.toScalar_eq_apply, LinComb.toScalar_eq_apply,
      LinComb.bind_toFinsupp_apply, LinComb.bind_toFinsupp_apply]
    change ∑ E ∈ m.toFinsupp.support,
        m.toFinsupp E * (ProperExpr.weight w (ProperExpr.rsmul E x)).toFinsupp PUnit.unit =
      (∑ E ∈ m.toFinsupp.support,
        m.toFinsupp E * (ProperExpr.weight w E).toFinsupp PUnit.unit) * LinComb.toScalar x
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun E _ ↦ ?_
    rw [← LinComb.toScalar_eq_apply, ProperExpr.weight_rsmul, LinComb.toScalar_mul,
      LinComb.toScalar_eq_apply, mul_assoc]
  series_toExp_opAct f ms := by
    apply FormalSeries.ext; funext w
    rw [FormalSeries.applyOp_coeff, ← ProperExpr.weight_eq_series_coeff,
      linComb_weight_toExp, pure_bind, ProperExpr.weight_func]
    congr 1; funext i; exact ProperExpr.weight_eq_series_coeff w (linCombToExp K (ms i))

@[simp]
theorem linCombSupport_toExp (A : Type u) :
    (linCombSupport K A).toExp = linCombToExp K := by rfl

@[simp]
theorem linCombSupport_opAct {A : Type u} {n : ℕ}
    (f : (Fin n → LinComb K PUnit.{u + 1}) → LinComb K PUnit.{u + 1})
    (ms : Fin n → LinComb K (ProperExpr (LinComb K) A)) :
    (linCombSupport K A).opAct f ms =
      pure (ProperExpr.func f (fun i ↦ linCombToExp K (ms i))) := by rfl

end LinCombSupport

/-! ## Formalization Note Counterexamples: Strict Semimodule Laws on Concrete Carriers -/

/-- **Formalization Note Counterexample 2a** (`main.tex:566, 584-622`): on `Option`, the right
action `m ⋉ F = (· * F) <$> m` fails the strict right-semimodule zero axiom `m ⋉ 0 = 0̲` even
modulo series equivalence (`some 1 ⋉ 0 = some 0 ≠ none = 0̲`). -/
theorem maybeSupport_rmul_zero_ne :
    ((fun E : SeriesExpr Option Bool ↦ E * 0) <$> (some (1 : SeriesExpr Option Bool))) ≠ none := by
  simp

/-- **Formalization Note Counterexample 2b** (`main.tex:566, 624-648`): on `FinsetM`, the right
action `m ⋉ F = (· * F) <$> m` fails strict distributivity `m ⋉ (F₁ + F₂) = (m ⋉ F₁) ∪ (m ⋉ F₂)`
even modulo series equivalence (`{1} ⋉ (a + b) = {a + b}` has cardinality 1, whereas
`({1} ⋉ a) ∪ ({1} ⋉ b) = {a, b}` has cardinality 2). -/
theorem finsetSupport_rmul_add_ne :
    let a : SeriesExpr FinsetM Bool := SeriesExpr.mk (ProperExpr.char false)
    let b : SeriesExpr FinsetM Bool := SeriesExpr.mk (ProperExpr.char true)
    let m : FinsetM (SeriesExpr FinsetM Bool) := pure 1
    ((fun E ↦ E * (a + b)) <$> m) ≠
      (by classical exact
        ⟨((fun E ↦ E * a) <$> m).toFinset ∪ ((fun E ↦ E * b) <$> m).toFinset⟩) := by
  classical
  intro a b m h
  have hne : a ≠ b := by
    intro hab
    have hcoeff := congrArg (fun S ↦ S.coeff [false]) (congrArg SeriesExpr.series hab)
    have h1 : (a.series).coeff [false] = 1 := by
      rw [SeriesExpr.series_mk, ProperExpr.series_char]
      have := FormalSeries.char_coeff_cons (K := FinsetM PUnit.{1}) false false []
      simpa using this
    have h2 : (b.series).coeff [false] = 0 := by
      rw [SeriesExpr.series_mk, ProperExpr.series_char]
      have := FormalSeries.char_coeff_cons (K := FinsetM PUnit.{1}) false true []
      simpa using this
    rw [h1, h2] at hcoeff
    have hmem := congrArg (fun x : FinsetM PUnit.{1} ↦ PUnit.unit ∈ x.toFinset) hcoeff
    simp at hmem
  have hcard := congrArg (fun s : FinsetM (SeriesExpr FinsetM Bool) ↦ s.toFinset.card) h
  have hleft : (((fun E ↦ E * (a + b)) <$> m).toFinset).card = 1 := by
    have hs : ((fun E ↦ E * (a + b)) <$> m).toFinset = {1 * (a + b)} := by
      ext x; rw [FinsetM.mem_map_iff]; simp [m, eq_comm]
    rw [hs]; simp
  have hright :
      (((fun E ↦ E * a) <$> m).toFinset ∪ ((fun E ↦ E * b) <$> m).toFinset).card = 2 := by
    have h1 : ((fun E ↦ E * a) <$> m).toFinset = {a} := by
      ext x; rw [FinsetM.mem_map_iff]; simp [m, eq_comm]
    have h2 : ((fun E ↦ E * b) <$> m).toFinset = {b} := by
      ext x; rw [FinsetM.mem_map_iff]; simp [m, eq_comm]
    rw [h1, h2, ← Finset.insert_eq, Finset.card_pair hne]
  dsimp only at hcard
  omega

/-- **Formalization Note Counterexample 2c** (`main.tex:566, 650-676`): on `LinComb ℕ`, the right
action `m ⋉ F = (· * F) <$> m` fails strict distributivity `m ⋉ (F₁ + F₂) = (m ⋉ F₁) ⊞ (m ⋉ F₂)`
even modulo series equivalence (`(1, a + b) ≠ (1, a) ⊞ (1, b)` in the free module). -/
theorem linCombSupport_rmul_add_ne :
    let a : SeriesExpr (LinComb ℕ) Bool := SeriesExpr.mk (ProperExpr.char false)
    let b : SeriesExpr (LinComb ℕ) Bool := SeriesExpr.mk (ProperExpr.char true)
    let m : LinComb ℕ (SeriesExpr (LinComb ℕ) Bool) := pure 1
    ((fun E ↦ E * (a + b)) <$> m) ≠
      ((fun E ↦ E * a) <$> m) + ((fun E ↦ E * b) <$> m) := by
  intro a b m h
  have ha_true : LinComb.toScalar (a.series.coeff [true]) = 0 := by
    rw [SeriesExpr.series_mk, ProperExpr.series_char]
    have := FormalSeries.char_coeff_cons (K := LinComb ℕ PUnit.{1}) true false []
    simp [this]
  have hb_true : LinComb.toScalar (b.series.coeff [true]) = 1 := by
    rw [SeriesExpr.series_mk, ProperExpr.series_char]
    have := FormalSeries.char_coeff_cons (K := LinComb ℕ PUnit.{1}) true true []
    simp [this]
  have hne : a ≠ a + b := by
    intro hab
    have hcoeff := congrArg (fun S ↦ LinComb.toScalar (S.coeff [true]))
      (congrArg SeriesExpr.series hab)
    rw [SeriesExpr.series_add, FormalSeries.add_coeff, LinComb.toScalar_add, ha_true, hb_true,
      zero_add] at hcoeff
    exact Nat.zero_ne_one hcoeff
  have hne_ab : a ≠ b := by
    intro hab
    have hcoeff := congrArg (fun S ↦ LinComb.toScalar (S.coeff [true]))
      (congrArg SeriesExpr.series hab)
    rw [ha_true, hb_true] at hcoeff
    exact Nat.zero_ne_one hcoeff
  have happ := congrArg (fun R : LinComb ℕ (SeriesExpr (LinComb ℕ) Bool) ↦ R.toFinsupp a) h
  have hleft : (((fun E ↦ E * (a + b)) <$> m).toFinsupp) a = 0 := by
    rw [LinComb.map_toFinsupp, LinComb.pure_toFinsupp, Finsupp.mapDomain_single, one_mul,
      Finsupp.single_eq_of_ne hne]
  have hright : ((((fun E ↦ E * a) <$> m) + ((fun E ↦ E * b) <$> m)).toFinsupp) a = 1 := by
    rw [LinComb.add_toFinsupp, Finsupp.add_apply, LinComb.map_toFinsupp, LinComb.map_toFinsupp,
      LinComb.pure_toFinsupp, Finsupp.mapDomain_single, Finsupp.mapDomain_single, one_mul, one_mul,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne_ab, add_zero]
  rw [hleft, hright] at happ
  exact Nat.zero_ne_one happ

/-- **Formalization Note Counterexample 2d** (`main.tex:568, 670`): on `LinComb ℕ`, the right
scalar action `m ◁ k = (· ⊙ k) <$> m` fails strict distributivity
`m ◁ (k₁ + k₂) = (m ◁ k₁) ⊞ (m ◁ k₂)` even modulo series equivalence:
`single (a ⊙ 2) 1 ≠ single (a ⊙ 1) 2`. -/
theorem linCombSupport_rsmul_add_ne :
    let e₁ : SeriesExpr (LinComb ℕ) Bool := SeriesExpr.mk (ProperExpr.char false)
    let e₂ : SeriesExpr (LinComb ℕ) Bool :=
      SeriesExpr.mk (ProperExpr.rsmul (ProperExpr.char false) (LinComb.ofScalar 2))
    let m : LinComb ℕ (SeriesExpr (LinComb ℕ) Bool) := pure e₁
    ((fun _ ↦ e₂) <$> m) ≠ ((fun _ ↦ e₁) <$> m) + ((fun _ ↦ e₁) <$> m) := by
  intro e₁ e₂ m h
  have hne : e₁ ≠ e₂ := by
    intro heq
    have hcoeff := congrArg (fun S ↦ LinComb.toScalar (S.coeff [false]))
      (congrArg SeriesExpr.series heq)
    have h1 : LinComb.toScalar (e₁.series.coeff [false]) = 1 := by
      rw [SeriesExpr.series_mk, ProperExpr.series_char]
      have := FormalSeries.char_coeff_cons (K := LinComb ℕ PUnit.{1}) false false []
      simp [this]
    have h2 : LinComb.toScalar (e₂.series.coeff [false]) = 2 := by
      rw [SeriesExpr.series_mk, ProperExpr.series_rsmul, FormalSeries.rsmul_coeff,
        LinComb.toScalar_mul, LinComb.toScalar_ofScalar, ProperExpr.series_char]
      have := FormalSeries.char_coeff_cons (K := LinComb ℕ PUnit.{1}) false false []
      simp [this]
    rw [h1, h2] at hcoeff
    omega
  have happ := congrArg (fun R : LinComb ℕ (SeriesExpr (LinComb ℕ) Bool) ↦ R.toFinsupp e₁) h
  have hleft : (((fun _ ↦ e₂) <$> m).toFinsupp) e₁ = 0 := by
    rw [LinComb.map_toFinsupp, LinComb.pure_toFinsupp, Finsupp.mapDomain_single,
      Finsupp.single_eq_of_ne hne]
  have hright : ((((fun _ ↦ e₁) <$> m) + ((fun _ ↦ e₁) <$> m)).toFinsupp) e₁ = 2 := by
    rw [LinComb.add_toFinsupp, Finsupp.add_apply, LinComb.map_toFinsupp, LinComb.pure_toFinsupp,
      Finsupp.mapDomain_single, Finsupp.single_eq_same]
    rfl
  rw [hleft, hright] at happ
  omega

end Papers.arxiv_2208_14724
