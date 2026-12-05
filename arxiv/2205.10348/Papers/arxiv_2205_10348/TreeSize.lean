module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Norman Danner, James S. Royer, "General
   Ramified Recurrence and Polynomial-time Completeness", arXiv:2205.10348,
   https://arxiv.org/abs/2205.10348. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10348.EvalVal

/-!
# Arithmetic Combinators, `treeSize`, and Hereditarily Sequential Size Bounds

This module formalizes the `RS₁⁻` arithmetic combinators (Figure `f:RSmi:ex`), arbitrary univariate
polynomials in `RS₁⁻`, **Lemma `l:hssize`** (`ms.tex:1839-1894`), and **Corollary `cor:ts:bnd`**
(`ms.tex:1896-1905`) of Danner and Royer, `arXiv:2205.10348`.

## Main definitions

- `ePow`, `ePoly`: closed `RS₁⁻` expressions of type `nat → nat` computing `n ↦ n ^ k` and
  `n ↦ q.eval n` for any `q : Polynomial ℕ`.
- `treeSizeExpr`, `tallyPolyNorm`, `tallyPolySafe`: closed `RS₁⁻` expressions computing the tree
  size `ts_γ(v) = v.cSize` for every normal, hereditarily sequential, inhabited ground type `γ`.

## Main results

- `evalVal_ePlus'`, `evalVal_ePlus`, `evalVal_eTimes'`, `evalVal_eTimes`, `evalVal_ePoly`: exact
  `EvalVal` specifications for `RS₁⁻` arithmetic and univariate polynomials.
- `lemma_hssize`: **Lemma `l:hssize`** — for every normal, hereditarily sequential, inhabited `γ`,
  `ts_γ` is `RS₁⁻`-computable.
- `corollary_ts_bnd`: **Corollary `cor:ts:bnd`** — for every hereditarily sequential, inhabited `γ`,
  there is a polynomial `q_γ` such that `ts_γ(v) ≤ q_γ(size(v))` for every type-`γ` VTG `v`.
-/

public section

namespace Papers.arxiv_2205_10348

/-! ### `EvalVal` Specifications for `RS₁⁻` Arithmetic (Figure `f:RSmi:ex`) -/

/-- `ValTree.ofNat n` has top-level type `tyNat`. -/
@[simp] theorem ValTree.tyOf_ofNat (n : ℕ) : (ValTree.ofNat n).tyOf = tyNat := by
  cases n <;> rfl

/-- `eZero` evaluates to `ValTree.ofNat 0` in any environment. -/
theorem evalVal_eZero (ρ : ValEnv) : EvalVal eZero ρ (ValTree.ofNat 0) :=
  .constr (.inj .unit)

/-- `eSucc e` evaluates to `ValTree.ofNat (n + 1)` when `e` evaluates to `ValTree.ofNat n`. -/
theorem evalVal_eSucc {e : Expr} {ρ : ValEnv} {n : ℕ}
    (he : EvalVal e ρ (ValTree.ofNat n)) :
    EvalVal (eSucc e) ρ (ValTree.ofNat (n + 1)) :=
  .constr (.inj he)

/-- `eZeroS` evaluates to `ValTree.ofNat 0` in any environment. -/
theorem evalVal_eZeroS (ρ : ValEnv) : EvalVal eZeroS ρ (ValTree.ofNat 0) :=
  .constrS (.inj (.toSafe .unit))

/-- `eSuccS e` evaluates to `ValTree.ofNat (n + 1)` when `e` evaluates to `ValTree.ofNat n`. -/
theorem evalVal_eSuccS {e : Expr} {ρ : ValEnv} {n : ℕ}
    (he : EvalVal e ρ (ValTree.ofNat n)) :
    EvalVal (eSuccS e) ρ (ValTree.ofNat (n + 1)) :=
  .constrS (.inj he)

/-- `eNumeral n` evaluates to `ValTree.ofNat n` in any environment. -/
theorem evalVal_eNumeral (ρ : ValEnv) : ∀ n : ℕ, EvalVal (eNumeral n) ρ (ValTree.ofNat n)
  | 0 => evalVal_eZero ρ
  | n + 1 => evalVal_eSucc (evalVal_eNumeral ρ n)

/-- Free variables of `eZero`, `eSucc`, and `eNumeral`. -/
@[simp] theorem fv_eZero : eZero.fv = ∅ := rfl
@[simp] theorem fv_eSucc (e : Expr) : (eSucc e).fv = e.fv := rfl

@[simp] theorem fv_eNumeral : ∀ n : ℕ, (eNumeral n).fv = ∅
  | 0 => rfl
  | n + 1 => fv_eNumeral n

/-- `ePlus'` adds a pair of unary numerals `(a, b) ↦ a + b`. -/
theorem evalVal_ePlus' {e : Expr} {ρ : ValEnv} {a b : ℕ}
    (he : EvalVal e ρ (.pair tyNat tyNat (ValTree.ofNat a) (ValTree.ofNat b))) :
    EvalVal (.app ePlus' e) ρ (ValTree.ofNat (a + b)) := by
  let ρ₀ := ρ.extend 0 (.pair tyNat tyNat (ValTree.ofNat a) (ValTree.ofNat b))
  have h0 : EvalVal (.var 0) ρ₀ (.pair tyNat tyNat (ValTree.ofNat a) (ValTree.ofNat b)) :=
    .var (by simp [ρ₀])
  refine .app he (.fold (.proj (b := false) h0) ?_)
  have hfold : ∀ k : ℕ,
      EvalValFold polyNat tyNat 1
        (.case (.var 1) 2 (.proj true (.var 0)) 3 (eSuccS (.var 3)))
        ρ₀ (ValTree.ofNat k) (ValTree.ofNat (a + k)) := by
    intro k
    induction k with
    | zero =>
      exact .constr (.sum (b := true) .const)
        (.case (b := true)
          (EvalVal.var (v := .inj true .unit tyNat .unit) (by simp))
          (.proj (b := true)
            (EvalVal.var (v := .pair tyNat tyNat (ValTree.ofNat a) (ValTree.ofNat b))
              (by simp [ρ₀]))))
    | succ k ih =>
      exact .constr (.sum (b := false) (.id ih))
        (.case (b := false)
          (EvalVal.var (v := .inj false .unit tyNat (ValTree.ofNat (a + k)))
            (by simp))
          (evalVal_eSuccS (.var (by simp))))
  exact hfold b

/-- `ePlus` adds a pair of unary numerals `(a, b) ↦ a + b`. -/
theorem evalVal_ePlus {e : Expr} {ρ : ValEnv} {a b : ℕ}
    (he : EvalVal e ρ (.pair tyNat tyNat (ValTree.ofNat a) (ValTree.ofNat b))) :
    EvalVal (.app ePlus e) ρ (ValTree.ofNat (a + b)) := by
  have h0 : EvalVal (.var 0) (ρ.extend 0 (.pair tyNat tyNat (ValTree.ofNat a) (ValTree.ofNat b)))
      (.pair tyNat tyNat (ValTree.ofNat a) (ValTree.ofNat b)) := .var (by simp)
  refine .app he (.toNorm (evalVal_ePlus' ?_))
  simpa using EvalVal.pair (.toSafe (.proj (b := true) h0)) (.proj (b := false) h0)

/-- `eTimes'` multiplies a pair of unary numerals `(a, b) ↦ a * b`. -/
theorem evalVal_eTimes' {e : Expr} {ρ : ValEnv} {a b : ℕ}
    (he : EvalVal e ρ (.pair tyNat tyNat (ValTree.ofNat a) (ValTree.ofNat b))) :
    EvalVal (.app eTimes' e) ρ (ValTree.ofNat (a * b)) := by
  let ρ₀ := ρ.extend 0 (.pair tyNat tyNat (ValTree.ofNat a) (ValTree.ofNat b))
  have h0 : EvalVal (.var 0) ρ₀ (.pair tyNat tyNat (ValTree.ofNat a) (ValTree.ofNat b)) :=
    .var (by simp [ρ₀])
  refine .app he (.fold (.proj (b := false) h0) ?_)
  have hfold : ∀ k : ℕ,
      EvalValFold polyNat tyNat 1
        (.case (.var 1) 2 eZeroS 3 (.app ePlus' (.pair (.var 3) (.proj true (.var 0)))))
        ρ₀ (ValTree.ofNat k) (ValTree.ofNat (a * k)) := by
    intro k
    induction k with
    | zero =>
      exact .constr (.sum (b := true) .const)
        (.case (b := true)
          (EvalVal.var (v := .inj true .unit tyNat .unit) (by simp))
          (evalVal_eZeroS _))
    | succ k ih =>
      refine .constr (.sum (b := false) (.id ih))
        (.case (b := false)
          (EvalVal.var (v := .inj false .unit tyNat (ValTree.ofNat (a * k)))
            (by simp)) ?_)
      let ρ₁ := (ρ₀.extend 1 (.inj false .unit tyNat (ValTree.ofNat (a * k)))).extend 3
        (ValTree.ofNat (a * k))
      have h0' : EvalVal (.var 0) ρ₁ (.pair tyNat tyNat (ValTree.ofNat a) (ValTree.ofNat b)) :=
        .var (by
          show ρ₁.lookup 0 = _
          simp only [ρ₁, ρ₀, ValEnv.lookup_extend_ne _ _ (show (0 : ℕ) ≠ 3 by decide),
            ValEnv.lookup_extend_ne _ _ (show (0 : ℕ) ≠ 1 by decide),
            ValEnv.lookup_extend_self])
      have hp : EvalVal (.pair (.var 3) (.proj true (.var 0))) ρ₁
          (.pair tyNat tyNat (ValTree.ofNat (a * k)) (ValTree.ofNat a)) := by
        simpa using EvalVal.pair
          (.var (ValEnv.lookup_extend_self _ _ _))
          (.proj (b := true) h0')
      simpa [Nat.mul_succ] using evalVal_ePlus' hp
  exact hfold b

/-- `eTimes` multiplies a pair of unary numerals `(a, b) ↦ a * b`. -/
theorem evalVal_eTimes {e : Expr} {ρ : ValEnv} {a b : ℕ}
    (he : EvalVal e ρ (.pair tyNat tyNat (ValTree.ofNat a) (ValTree.ofNat b))) :
    EvalVal (.app eTimes e) ρ (ValTree.ofNat (a * b)) :=
  .app he (.toNorm (evalVal_eTimes' (.var (by simp))))

/-! ### Arbitrary Univariate Polynomials in `RS₁⁻` -/

/-- Expression computing `x ^ k` on unary numerals in `RS₁⁻`. -/
@[expose] def ePow (x : ℕ) : ℕ → Expr
  | 0 => eNumeral 1
  | k + 1 => .app eTimes (.pair (.var x) (ePow x k))

/-- Expression computing `∑ i < k, q.coeff i * x ^ i` on unary numerals in `RS₁⁻`. -/
@[expose] def ePolyAux (q : Polynomial ℕ) (x : ℕ) : ℕ → Expr
  | 0 => eZero
  | k + 1 =>
    .app ePlus (.pair (.app eTimes (.pair (eNumeral (q.coeff k)) (ePow x k))) (ePolyAux q x k))

/-- Closed `RS₁⁻` function `nat → nat` evaluating a univariate polynomial `q : Polynomial ℕ`. -/
@[expose] def ePoly (q : Polynomial ℕ) : Expr :=
  .lam 0 (ePolyAux q 0 (q.support.sup id + 1))

theorem hasTypeRS1_ePow {Γ : Ctx RTy} {x : ℕ}
    (hx : Γ.lookup x = some (.normMu polyNat)) :
    ∀ k : ℕ, HasTypeRS1 Γ (ePow x k) (.ground (.normMu polyNat))
  | 0 => hasTypeRS1_eNumeral Γ 1
  | k + 1 =>
    .app (hasTypeRS1_eTimes Γ) (.pair (.var hx isInhabited_tyNat) (hasTypeRS1_ePow hx k))

theorem hasTypeRS1_ePolyAux (q : Polynomial ℕ) {Γ : Ctx RTy} {x : ℕ}
    (hx : Γ.lookup x = some (.normMu polyNat)) :
    ∀ k : ℕ, HasTypeRS1 Γ (ePolyAux q x k) (.ground (.normMu polyNat))
  | 0 => hasTypeRS1_eZero Γ
  | k + 1 =>
    .app (hasTypeRS1_ePlus Γ)
      (.pair (.app (hasTypeRS1_eTimes Γ) (.pair (hasTypeRS1_eNumeral Γ _) (hasTypeRS1_ePow hx k)))
        (hasTypeRS1_ePolyAux q hx k))

/-- Typing of `ePoly q : nat → nat` in `RS₁⁻` under any context `Γ`. -/
theorem hasTypeRS1_ePoly (Γ : Ctx RTy) (q : Polynomial ℕ) :
    HasTypeRS1 Γ (ePoly q) (.arrow (.normMu polyNat) (.normMu polyNat)) :=
  .lam isInhabited_tyNat (hasTypeRS1_ePolyAux q (by simp) _)

theorem fv_ePow_subset (x : ℕ) : ∀ k : ℕ, (ePow x k).fv ⊆ {x}
  | 0 => by simp [ePow]
  | k + 1 => by
    intro y hy
    simp only [ePow, Expr.fv, fv_eTimes, Finset.empty_union, Finset.mem_union,
      Finset.mem_singleton] at hy
    exact hy.elim (fun h ↦ Finset.mem_singleton.mpr h) (fun h ↦ fv_ePow_subset x k h)

theorem fv_ePolyAux_subset (q : Polynomial ℕ) (x : ℕ) :
    ∀ k : ℕ, (ePolyAux q x k).fv ⊆ {x}
  | 0 => by simp [ePolyAux]
  | k + 1 => by
    intro y hy
    simp only [ePolyAux, Expr.fv, fv_ePlus, fv_eTimes, fv_eNumeral, Finset.empty_union,
      Finset.mem_union] at hy
    exact hy.elim (fun h ↦ fv_ePow_subset x k h) (fun h ↦ fv_ePolyAux_subset q x k h)

/-- `ePoly q` is closed. -/
@[simp] theorem fv_ePoly (q : Polynomial ℕ) : (ePoly q).fv = ∅ := by
  ext y
  simp only [ePoly, Expr.fv_lam,
    Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
  intro hne hy
  exact hne (Finset.mem_singleton.mp (fv_ePolyAux_subset q 0 _ hy))

theorem evalVal_ePow {ρ : ValEnv} {x n : ℕ} (hx : ρ.lookup x = some (ValTree.ofNat n)) :
    ∀ k : ℕ, EvalVal (ePow x k) ρ (ValTree.ofNat (n ^ k))
  | 0 => evalVal_eNumeral ρ 1
  | k + 1 => by
    have hp : EvalVal (.pair (.var x) (ePow x k)) ρ
        (.pair tyNat tyNat (ValTree.ofNat n) (ValTree.ofNat (n ^ k))) := by
      simpa using EvalVal.pair (.var hx) (evalVal_ePow hx k)
    simpa [ePow, Nat.pow_succ, Nat.mul_comm] using evalVal_eTimes hp

theorem evalVal_ePolyAux (q : Polynomial ℕ) {ρ : ValEnv} {x n : ℕ}
    (hx : ρ.lookup x = some (ValTree.ofNat n)) :
    ∀ k : ℕ, EvalVal (ePolyAux q x k) ρ (ValTree.ofNat (∑ i ∈ Finset.range k, q.coeff i * n ^ i))
  | 0 => by simpa [ePolyAux] using evalVal_eZero ρ
  | k + 1 => by
    have hpt : EvalVal (.pair (eNumeral (q.coeff k)) (ePow x k)) ρ
        (.pair tyNat tyNat (ValTree.ofNat (q.coeff k)) (ValTree.ofNat (n ^ k))) := by
      simpa using EvalVal.pair (evalVal_eNumeral ρ (q.coeff k)) (evalVal_ePow hx k)
    have hm := evalVal_eTimes hpt
    have hp : EvalVal (.pair (.app eTimes (.pair (eNumeral (q.coeff k)) (ePow x k)))
        (ePolyAux q x k)) ρ
        (.pair tyNat tyNat (ValTree.ofNat (q.coeff k * n ^ k))
          (ValTree.ofNat (∑ i ∈ Finset.range k, q.coeff i * n ^ i))) := by
      simpa using EvalVal.pair hm (evalVal_ePolyAux q hx k)
    simpa [ePolyAux, Finset.sum_range_succ, Nat.add_comm] using evalVal_ePlus hp

private theorem poly_eval_eq_sum_range_sup (q : Polynomial ℕ) (n : ℕ) :
    q.eval n = ∑ i ∈ Finset.range (q.support.sup id + 1), q.coeff i * n ^ i := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum]
  refine Finset.sum_subset (fun i hi ↦ ?_) (fun i _ hnot ↦ ?_)
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  · rw [Polynomial.notMem_support_iff.mp hnot, zero_mul]

/-- `ePoly q` evaluates `q.eval n` on unary numerals in any environment. -/
theorem evalVal_ePoly (q : Polynomial ℕ) {e : Expr} {ρ : ValEnv} {n : ℕ}
    (he : EvalVal e ρ (ValTree.ofNat n)) :
    EvalVal (.app (ePoly q) e) ρ (ValTree.ofNat (q.eval n)) := by
  refine .app he ?_
  rw [poly_eval_eq_sum_range_sup]
  exact evalVal_ePolyAux q (by simp) _

/-- Every univariate polynomial `q : Polynomial ℕ` is `RS₁⁻`-computable on `tyNat → tyNat`. -/
theorem rs1Computable_poly (q : Polynomial ℕ) :
    RS1Computable tyNat tyNat (fun t ↦ ValTree.ofNat (q.eval (t.toNat.getD 0))) := by
  refine ⟨ePoly q, hasTypeRS1_ePoly [] q, computesFun_of_evalVal_RS (hasTypeRS1_ePoly [] q) ?_⟩
  intro t ht
  obtain ⟨n, rfl⟩ := ValTree.eq_ofNat_of_hasType ht
  simp only [ValTree.toNat_ofNat, Option.getD_some]
  rw [poly_eval_eq_sum_range_sup]
  exact evalVal_ePolyAux q (by simp) _

/-! ### `treeSizeExpr` and Lemma `l:hssize` (`ms.tex:1839-1894`) -/

/-- If `F.degree = 0`, then `F.applyRTy g = RTy.ofNorm (F.applyNorm g.toNorm)`. -/
theorem PolyF.applyRTy_eq_ofNorm_of_degree_zero : ∀ {F : PolyF},
    F.degree = 0 → ∀ g : RTy, F.applyRTy g = RTy.ofNorm (F.applyNorm g.toNorm)
  | .id, hF, _ => by simp [PolyF.degree] at hF
  | .const _, _, _ => rfl
  | .sum F₁ F₂, hF, g => by
    simp only [PolyF.degree, Nat.max_eq_zero_iff] at hF
    simp [PolyF.applyRTy, PolyF.applyNorm,
      applyRTy_eq_ofNorm_of_degree_zero hF.1 g, applyRTy_eq_ofNorm_of_degree_zero hF.2 g]
  | .prod F₁ F₂, hF, g => by
    simp only [PolyF.degree, Nat.add_eq_zero_iff] at hF
    simp [PolyF.applyRTy, PolyF.applyNorm,
      applyRTy_eq_ofNorm_of_degree_zero hF.1 g, applyRTy_eq_ofNorm_of_degree_zero hF.2 g]

mutual
  /-- Closed `RS₁⁻` expression computing `ts_γ : γ → nat` for a normal hereditarily sequential
  type `γ` (Lemma `l:hssize`, `ms.tex:1844-1894`). -/
  @[expose] def treeSizeExpr : NormTy → Expr
    | .unit => .lam 0 eZero
    | .sum t₁ t₂ =>
      .lam 0 (.case (.var 0) 1 (.app (treeSizeExpr t₁) (.var 1))
        2 (.app (treeSizeExpr t₂) (.var 2)))
    | .prod t₁ t₂ =>
      .lam 0 (.app ePlus (.pair (.app (treeSizeExpr t₁) (.proj true (.var 0)))
        (.app (treeSizeExpr t₂) (.proj false (.var 0)))))
    | .mu P =>
      .lam 0 (.toNorm (.fold P tyNat (.lam 1 (eSuccS (tallyPolySafe P (.var 1)))) (.var 0)))

  /-- Normal-output tally helper for degree-0 polynomial functors `F` (`F(nat^S) → nat`). -/
  @[expose] def tallyPolyNorm : PolyF → Expr → Expr
    | .id, _ => eZero
    | .const t, e => .app (treeSizeExpr t) e
    | .sum F₁ F₂, e => .case e 2 (tallyPolyNorm F₁ (.var 2)) 2 (tallyPolyNorm F₂ (.var 2))
    | .prod F₁ F₂, e =>
      .app ePlus (.pair (tallyPolyNorm F₁ (.proj true e)) (tallyPolyNorm F₂ (.proj false e)))

  /-- Safe-output tally helper for degree `≤ 1` polynomial functors `F` (`F(nat^S) → nat^S`). -/
  @[expose] def tallyPolySafe : PolyF → Expr → Expr
    | .id, e => e
    | .const t, e => .toSafe (.app (treeSizeExpr t) e)
    | .sum F₁ F₂, e => .case e 2 (tallyPolySafe F₁ (.var 2)) 2 (tallyPolySafe F₂ (.var 2))
    | .prod F₁ F₂, e =>
      if F₁.degree = 0 then
        .app ePlus' (.pair (tallyPolySafe F₂ (.proj false e)) (tallyPolyNorm F₁ (.proj true e)))
      else
        .app ePlus' (.pair (tallyPolySafe F₁ (.proj true e)) (tallyPolyNorm F₂ (.proj false e)))
end

mutual
  /-- `treeSizeExpr γ` is closed for every `γ`. -/
  theorem fv_treeSizeExpr : ∀ γ : NormTy, (treeSizeExpr γ).fv = ∅
    | .unit => by ext x; simp [treeSizeExpr]
    | .sum t₁ t₂ => by
      ext x; simp [treeSizeExpr, Expr.fv, fv_treeSizeExpr t₁, fv_treeSizeExpr t₂]
    | .prod t₁ t₂ => by
      ext x; simp [treeSizeExpr, Expr.fv, fv_treeSizeExpr t₁, fv_treeSizeExpr t₂]
    | .mu P => by
      ext x
      simp only [treeSizeExpr, Expr.fv, fv_eSuccS, Finset.mem_erase, Finset.mem_union,
        Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      intro h0 hx
      rcases hx with ⟨h1, hP⟩ | rfl
      · exact h1 (Finset.mem_singleton.mp (fv_tallyPolySafe_subset P (.var 1) hP))
      · exact h0 rfl

  /-- Free variables of `tallyPolyNorm F e` are a subset of `e.fv`. -/
  theorem fv_tallyPolyNorm_subset : ∀ (F : PolyF) (e : Expr), (tallyPolyNorm F e).fv ⊆ e.fv
    | .id, _ => by simp [tallyPolyNorm]
    | .const t, e => by simp [tallyPolyNorm, fv_treeSizeExpr t]
    | .sum F₁ F₂, e => by
      intro x hx
      simp only [tallyPolyNorm, Expr.fv, Finset.mem_union, Finset.mem_erase] at hx
      rcases hx with (he | ⟨h2, h1⟩) | ⟨h2, h2'⟩
      · exact he
      · exact absurd (Finset.mem_singleton.mp (fv_tallyPolyNorm_subset F₁ (.var 2) h1)) h2
      · exact absurd (Finset.mem_singleton.mp (fv_tallyPolyNorm_subset F₂ (.var 2) h2')) h2
    | .prod F₁ F₂, e => by
      intro x hx
      simp only [tallyPolyNorm, Expr.fv, fv_ePlus, Finset.empty_union, Finset.mem_union] at hx
      exact hx.elim
        (fun h ↦ by simpa [Expr.fv] using fv_tallyPolyNorm_subset F₁ (.proj true e) h)
        (fun h ↦ by simpa [Expr.fv] using fv_tallyPolyNorm_subset F₂ (.proj false e) h)

  /-- Free variables of `tallyPolySafe F e` are a subset of `e.fv`. -/
  theorem fv_tallyPolySafe_subset : ∀ (F : PolyF) (e : Expr), (tallyPolySafe F e).fv ⊆ e.fv
    | .id, _ => Finset.Subset.rfl
    | .const t, e => by simp [tallyPolySafe, Expr.fv, fv_treeSizeExpr t]
    | .sum F₁ F₂, e => by
      intro x hx
      simp only [tallyPolySafe, Expr.fv, Finset.mem_union, Finset.mem_erase] at hx
      rcases hx with (he | ⟨h2, h1⟩) | ⟨h2, h2'⟩
      · exact he
      · exact absurd (Finset.mem_singleton.mp (fv_tallyPolySafe_subset F₁ (.var 2) h1)) h2
      · exact absurd (Finset.mem_singleton.mp (fv_tallyPolySafe_subset F₂ (.var 2) h2')) h2
    | .prod F₁ F₂, e => by
      intro x hx
      unfold tallyPolySafe at hx
      split_ifs at hx with hd
      · simp only [Expr.fv, fv_ePlus', Finset.empty_union, Finset.mem_union] at hx
        exact hx.elim
          (fun h ↦ by simpa [Expr.fv] using fv_tallyPolySafe_subset F₂ (.proj false e) h)
          (fun h ↦ by simpa [Expr.fv] using fv_tallyPolyNorm_subset F₁ (.proj true e) h)
      · simp only [Expr.fv, fv_ePlus', Finset.empty_union, Finset.mem_union] at hx
        exact hx.elim
          (fun h ↦ by simpa [Expr.fv] using fv_tallyPolySafe_subset F₁ (.proj true e) h)
          (fun h ↦ by simpa [Expr.fv] using fv_tallyPolyNorm_subset F₂ (.proj false e) h)
end

private theorem isInhabited_applyRTy_safeNat {F : PolyF}
    (hc : F.constsInhabited = true) : (F.applyRTy (.safeMu polyNat)).isInhabited = true := by
  simp only [RTy.isInhabited_eq_toNorm, PolyF.toNorm_applyRTy, RTy.toNorm_safeMu]
  exact PolyF.isInhabited_applyNorm hc isInhabited_tyNat

mutual
  /-- Typing of `treeSizeExpr γ : γ → nat` in `RS₁⁻` under any context `Γ`. -/
  theorem hasTypeRS1_treeSizeExpr : ∀ (γ : NormTy) (Γ : Ctx RTy),
      γ.isHSeq = true → γ.isInhabited = true →
      HasTypeRS1 Γ (treeSizeExpr γ) (.arrow (RTy.ofNorm γ) (.normMu polyNat))
    | .unit, Γ, _, _ => .lam rfl (hasTypeRS1_eZero _)
    | .sum t₁ t₂, Γ, hh, hi => by
      simp only [NormTy.isHSeq, NormTy.isInhabited, Bool.and_eq_true] at hh hi
      have hdom : (RTy.sum (RTy.ofNorm t₁) (RTy.ofNorm t₂)).isInhabited = true := by
        simp [RTy.isInhabited, RTy.toNorm, NormTy.isInhabited, hi.1, hi.2]
      simp only [RTy.ofNorm]
      refine .lam hdom (.case (Or.inl (by simp [RTy.isNormal])) (.var (by simp) hdom) ?_ ?_)
      · exact .app (hasTypeRS1_treeSizeExpr t₁ _ hh.1 hi.1)
          (.var (by simp) (by simpa [RTy.isInhabited] using hi.1))
      · exact .app (hasTypeRS1_treeSizeExpr t₂ _ hh.2 hi.2)
          (.var (by simp) (by simpa [RTy.isInhabited] using hi.2))
    | .prod t₁ t₂, Γ, hh, hi => by
      simp only [NormTy.isHSeq, NormTy.isInhabited, Bool.and_eq_true] at hh hi
      have hdom : (RTy.prod (RTy.ofNorm t₁) (RTy.ofNorm t₂)).isInhabited = true := by
        simp [RTy.isInhabited, RTy.toNorm, NormTy.isInhabited, hi.1, hi.2]
      simp only [RTy.ofNorm]
      refine .lam hdom (.app (hasTypeRS1_ePlus _) (.pair ?_ ?_))
      · exact .app (hasTypeRS1_treeSizeExpr t₁ _ hh.1 hi.1)
          (.proj (b := true) (.var (by simp) hdom))
      · exact .app (hasTypeRS1_treeSizeExpr t₂ _ hh.2 hi.2)
          (.proj (b := false) (.var (by simp) hdom))
    | .mu P, Γ, hh, hi => by
      simp only [NormTy.isHSeq, NormTy.isInhabited, Bool.and_eq_true, decide_eq_true_eq] at hh hi
      have hdom : (RTy.normMu P).isInhabited = true := by
        simp [RTy.isInhabited, RTy.toNorm, NormTy.isInhabited, hi.1, hi.2]
      have hstep_dom : (P.applyRTy (.safeMu polyNat)).isInhabited = true :=
        isInhabited_applyRTy_safeNat hi.2
      simp only [RTy.ofNorm]
      refine .lam hdom (.toNorm (γ := .safeMu polyNat) ?_ ?_)
      · intro x hx
        simp only [Expr.fv, fv_eSuccS, Finset.mem_union, Finset.mem_erase,
          Finset.mem_singleton] at hx
        rcases hx with ⟨h1, hP⟩ | rfl
        · exact absurd (Finset.mem_singleton.mp (fv_tallyPolySafe_subset P (.var 1) hP)) h1
        · exact ⟨.normMu P, by simp, rfl⟩
      · refine .fold (γ := .normMu polyNat) (by simp [NormTy.isInhabited, hi.1, hi.2])
          (.lam hstep_dom ?_) (.var (by simp) hdom)
        exact hasTypeRS1_eSuccS (hasTypeRS1_tallyPolySafe P _ (.var 1) hh.1 hh.2 hi.2
          (.var (by simp [RTy.toSafe]) hstep_dom))

  /-- Typing of `tallyPolyNorm F e : nat` in `RS₁⁻` for degree-0 `F`. -/
  theorem hasTypeRS1_tallyPolyNorm : ∀ (F : PolyF) (Γ : Ctx RTy) (e : Expr),
      F.degree = 0 → F.constsHSeq = true → F.constsInhabited = true →
      HasTypeRS1 Γ e (.ground (F.applyRTy (.safeMu polyNat))) →
      HasTypeRS1 Γ (tallyPolyNorm F e) (.ground (.normMu polyNat))
    | .id, _, _, hd, _, _, _ => by simp [PolyF.degree] at hd
    | .const t, Γ, e, _, hh, hi, he =>
      .app (hasTypeRS1_treeSizeExpr t Γ hh hi) he
    | .sum F₁ F₂, Γ, e, hd, hh, hi, he => by
      simp only [PolyF.degree, Nat.max_eq_zero_iff, PolyF.constsHSeq, PolyF.constsInhabited,
        Bool.and_eq_true] at hd hh hi
      have hnorm : ((PolyF.sum F₁ F₂).applyRTy (.safeMu polyNat)).isNormal = true :=
        PolyF.isNormal_applyRTy_of_degree_zero (by simp [PolyF.degree, hd.1, hd.2]) _
      refine .case (Or.inl hnorm) he ?_ ?_
      · exact hasTypeRS1_tallyPolyNorm F₁ _ (.var 2) hd.1 hh.1 hi.1
          (.var (by simp) (isInhabited_applyRTy_safeNat hi.1))
      · exact hasTypeRS1_tallyPolyNorm F₂ _ (.var 2) hd.2 hh.2 hi.2
          (.var (by simp) (isInhabited_applyRTy_safeNat hi.2))
    | .prod F₁ F₂, Γ, e, hd, hh, hi, he => by
      simp only [PolyF.degree, Nat.add_eq_zero_iff, PolyF.constsHSeq, PolyF.constsInhabited,
        Bool.and_eq_true] at hd hh hi
      exact .app (hasTypeRS1_ePlus Γ)
        (.pair (hasTypeRS1_tallyPolyNorm F₁ Γ (.proj true e) hd.1 hh.1 hi.1 (.proj (b := true) he))
          (hasTypeRS1_tallyPolyNorm F₂ Γ (.proj false e) hd.2 hh.2 hi.2 (.proj (b := false) he)))

  /-- Typing of `tallyPolySafe F e : nat^S` in `RS₁⁻` for degree `≤ 1` `F`. -/
  theorem hasTypeRS1_tallyPolySafe : ∀ (F : PolyF) (Γ : Ctx RTy) (e : Expr),
      F.degree ≤ 1 → F.constsHSeq = true → F.constsInhabited = true →
      HasTypeRS1 Γ e (.ground (F.applyRTy (.safeMu polyNat))) →
      HasTypeRS1 Γ (tallyPolySafe F e) (.ground (.safeMu polyNat))
    | .id, _, _, _, _, _, he => he
    | .const t, Γ, e, _, hh, hi, he =>
      .toSafe (.app (hasTypeRS1_treeSizeExpr t Γ hh hi) he)
    | .sum F₁ F₂, Γ, e, hd, hh, hi, he => by
      simp only [PolyF.degree, Nat.max_le, PolyF.constsHSeq, PolyF.constsInhabited,
        Bool.and_eq_true] at hd hh hi
      refine .case (Or.inr rfl) he ?_ ?_
      · exact hasTypeRS1_tallyPolySafe F₁ _ (.var 2) hd.1 hh.1 hi.1
          (.var (by simp) (isInhabited_applyRTy_safeNat hi.1))
      · exact hasTypeRS1_tallyPolySafe F₂ _ (.var 2) hd.2 hh.2 hi.2
          (.var (by simp) (isInhabited_applyRTy_safeNat hi.2))
    | .prod F₁ F₂, Γ, e, hd, hh, hi, he => by
      simp only [PolyF.degree, PolyF.constsHSeq, PolyF.constsInhabited,
        Bool.and_eq_true] at hd hh hi
      unfold tallyPolySafe
      split_ifs with h0
      · exact .app (hasTypeRS1_ePlus' Γ)
          (.pair (hasTypeRS1_tallyPolySafe F₂ Γ (.proj false e) (by omega) hh.2 hi.2
              (.proj (b := false) he))
            (hasTypeRS1_tallyPolyNorm F₁ Γ (.proj true e) h0 hh.1 hi.1 (.proj (b := true) he)))
      · have hd₂ : F₂.degree = 0 := by omega
        exact .app (hasTypeRS1_ePlus' Γ)
          (.pair (hasTypeRS1_tallyPolySafe F₁ Γ (.proj true e) (by omega) hh.1 hi.1
              (.proj (b := true) he))
            (hasTypeRS1_tallyPolyNorm F₂ Γ (.proj false e) hd₂ hh.2 hi.2 (.proj (b := false) he)))
end

/-- `EvalVal` correctness of `treeSizeExpr γ` for every normal hereditarily sequential `γ`. -/
theorem evalVal_treeSizeExpr : ∀ (γ : NormTy),
    γ.isHSeq = true →
    ∀ {e : Expr} {ρ : ValEnv} {t : ValTree},
      t.HasType γ → EvalVal e ρ t →
      EvalVal (.app (treeSizeExpr γ) e) ρ (ValTree.ofNat t.cSize) := by
  intro γ
  refine @NormTy.rec
    (motive_1 := fun γ ↦ γ.isHSeq = true →
      ∀ {e : Expr} {ρ : ValEnv} {t : ValTree},
        t.HasType γ → EvalVal e ρ t →
        EvalVal (.app (treeSizeExpr γ) e) ρ (ValTree.ofNat t.cSize))
    (motive_2 := fun F ↦ F.constsHSeq = true →
      ∀ {P : PolyF} {z : ℕ} {e₀ : Expr} {ρ : ValEnv} {u : ValTree},
        u.HasType (F.applyNorm (.mu P)) →
        (∀ w ∈ u.subtrees, w.HasType (.mu P) →
          EvalValFold P tyNat z e₀ ρ w (ValTree.ofNat w.cSize)) →
        ∃ arg, EvalValApplyP P F tyNat z e₀ ρ u arg ∧
          (F.degree = 0 → ∀ {e' : Expr} {ρ' : ValEnv}, EvalVal e' ρ' arg →
            EvalVal (tallyPolyNorm F e') ρ' (ValTree.ofNat u.cSize)) ∧
          (F.degree ≤ 1 → ∀ {e' : Expr} {ρ' : ValEnv}, EvalVal e' ρ' arg →
            EvalVal (tallyPolySafe F e') ρ' (ValTree.ofNat u.cSize)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ γ
  · intro _ e ρ t ht he
    cases ht
    exact .app he (evalVal_eZero _)
  · intro P ihP hh e ρ t ht he
    simp only [NormTy.isHSeq, Bool.and_eq_true, decide_eq_true_eq] at hh
    refine .app he (.toNorm (.fold (EvalVal.var (v := t) (by simp)) ?_))
    have hfold : ∀ (n : ℕ) (w : ValTree), sizeOf w ≤ n → w.HasType (.mu P) →
        EvalValFold P tyNat 1 (eSuccS (tallyPolySafe P (.var 1))) (ρ.extend 0 t) w
          (ValTree.ofNat w.cSize) := by
      intro n
      induction n with
      | zero =>
        intro w hsz _
        cases w <;> simp at hsz
      | succ n ihn =>
        intro w hsz hw
        cases hw with
        | @constr _ u hu =>
          have hsub : ∀ v ∈ u.subtrees, v.HasType (.mu P) →
              EvalValFold P tyNat 1 (eSuccS (tallyPolySafe P (.var 1))) (ρ.extend 0 t) v
                (ValTree.ofNat v.cSize) := by
            intro v hv hv_ty
            have hle : sizeOf v ≤ sizeOf u := by
              clear hu hsz ihn hv_ty
              induction u with
              | unit =>
                simp only [ValTree.subtrees_unit,
                  Finset.mem_singleton] at hv
                subst hv; exact le_refl _
              | inj b t₁ t₂ c ih =>
                simp only [ValTree.subtrees_inj,
                  Finset.mem_insert] at hv
                rcases hv with rfl | hc
                · exact le_refl _
                · have := ih hc; simp only [ValTree.inj.sizeOf_spec]; omega
              | pair t₁ t₂ l r ihl ihr =>
                simp only [ValTree.subtrees_pair,
                  Finset.mem_insert, Finset.mem_union] at hv
                rcases hv with rfl | hl | hr
                · exact le_refl _
                · have := ihl hl; simp only [ValTree.pair.sizeOf_spec]; omega
                · have := ihr hr; simp only [ValTree.pair.sizeOf_spec]; omega
              | constr P' c ih =>
                simp only [
                  ValTree.subtrees_constr, Finset.mem_insert] at hv
                rcases hv with rfl | hc
                · exact le_refl _
                · have := ih hc; simp only [ValTree.constr.sizeOf_spec]; omega
            have hsz' : sizeOf u < sizeOf (ValTree.constr P u) := by
              simp only [ValTree.constr.sizeOf_spec]; omega
            exact ihn v (by omega) hv_ty
          obtain ⟨arg, happ, _, hsafe⟩ := ihP hh.2 hu hsub
          refine .constr happ ?_
          simpa [Nat.add_comm] using
            evalVal_eSuccS (hsafe hh.1 (.var (by simp)))
    exact hfold (sizeOf t) t (le_refl _) ht
  · intro t₁ t₂ ih₁ ih₂ hh e ρ t ht he
    simp only [NormTy.isHSeq, Bool.and_eq_true] at hh
    cases ht with
    | @inj_left _ _ v hv =>
      exact .app he (.case (b := true)
        (EvalVal.var (v := .inj true t₁ t₂ v) (by simp))
        (by simpa using ih₁ hh.1 hv (.var (by simp))))
    | @inj_right _ _ v hv =>
      exact .app he (.case (b := false)
        (EvalVal.var (v := .inj false t₁ t₂ v) (by simp))
        (by simpa using ih₂ hh.2 hv (.var (by simp))))
  · intro t₁ t₂ ih₁ ih₂ hh e ρ t ht he
    simp only [NormTy.isHSeq, Bool.and_eq_true] at hh
    cases ht with
    | @pair _ _ v₁ v₂ hv₁ hv₂ =>
      have h0 : EvalVal (.var 0) (ρ.extend 0 (.pair t₁ t₂ v₁ v₂)) (.pair t₁ t₂ v₁ v₂) :=
        .var (by simp)
      refine .app he (evalVal_ePlus ?_)
      simpa using EvalVal.pair
        (ih₁ hh.1 hv₁ (.proj (b := true) h0))
        (ih₂ hh.2 hv₂ (.proj (b := false) h0))
  · intro _ P z e₀ ρ u hu hsub
    refine ⟨ValTree.ofNat u.cSize, .id (hsub u (ValTree.mem_subtrees_self u) hu),
      fun hd ↦ by simp at hd, fun _ _ _ he' ↦ he'⟩
  · intro A ihA hh P z e₀ ρ u hu _
    refine ⟨u, .const, fun _ _ _ he' ↦ ihA hh hu he',
      fun _ _ _ he' ↦ .toSafe (ihA hh hu he')⟩
  · intro F₁ F₂ ih₁ ih₂ hh P z e₀ ρ u hu hsub
    simp only [PolyF.constsHSeq, Bool.and_eq_true] at hh
    cases hu with
    | inj_left hv =>
      obtain ⟨arg, happ, hnorm, hsafe⟩ := ih₁ hh.1 hv fun w hw hw_ty ↦
        hsub w (by simp [hw]) hw_ty
      refine ⟨.inj true (F₁.applyNorm tyNat) (F₂.applyNorm tyNat) arg,
        .sum (b := true) happ, ?_, ?_⟩
      · intro hd e' ρ' he'
        simp only [PolyF.degree_sum,
          Nat.max_eq_zero_iff] at hd
        exact .case (b := true) he' (hnorm hd.1 (.var (by simp)))
      · intro hd e' ρ' he'
        simp only [PolyF.degree_sum,
          Nat.max_le] at hd
        exact .case (b := true) he' (hsafe hd.1 (.var (by simp)))
    | inj_right hv =>
      obtain ⟨arg, happ, hnorm, hsafe⟩ := ih₂ hh.2 hv fun w hw hw_ty ↦
        hsub w (by simp [hw]) hw_ty
      refine ⟨.inj false (F₁.applyNorm tyNat) (F₂.applyNorm tyNat) arg,
        .sum (b := false) happ, ?_, ?_⟩
      · intro hd e' ρ' he'
        simp only [PolyF.degree_sum,
          Nat.max_eq_zero_iff] at hd
        exact .case (b := false) he' (hnorm hd.2 (.var (by simp)))
      · intro hd e' ρ' he'
        simp only [PolyF.degree_sum,
          Nat.max_le] at hd
        exact .case (b := false) he' (hsafe hd.2 (.var (by simp)))
  · intro F₁ F₂ ih₁ ih₂ hh P z e₀ ρ u hu hsub
    simp only [PolyF.constsHSeq, Bool.and_eq_true] at hh
    cases hu with
    | pair hv₁ hv₂ =>
      obtain ⟨arg₁, happ₁, hnorm₁, hsafe₁⟩ := ih₁ hh.1 hv₁ fun w hw hw_ty ↦
        hsub w (by simp [hw]) hw_ty
      obtain ⟨arg₂, happ₂, hnorm₂, hsafe₂⟩ := ih₂ hh.2 hv₂ fun w hw hw_ty ↦
        hsub w (by simp [hw]) hw_ty
      refine ⟨.pair (F₁.applyNorm tyNat) (F₂.applyNorm tyNat) arg₁ arg₂,
        .prod happ₁ happ₂, ?_, ?_⟩
      · intro hd e' ρ' he'
        simp only [PolyF.degree_prod,
          Nat.add_eq_zero_iff] at hd
        refine evalVal_ePlus ?_
        simpa using EvalVal.pair
          (hnorm₁ hd.1 (.proj (b := true) he'))
          (hnorm₂ hd.2 (.proj (b := false) he'))
      · intro hd e' ρ' he'
        simp only [PolyF.degree_prod] at hd
        unfold tallyPolySafe
        split_ifs with h0
        · have hpair := EvalVal.pair
            (hsafe₂ (by omega) (.proj (b := false) he'))
            (hnorm₁ h0 (.proj (b := true) he'))
          have hadd := evalVal_ePlus' (a := _) (b := _) (by simpa using hpair)
          simpa [Nat.add_comm] using hadd
        · have hpair := EvalVal.pair
            (hsafe₁ (by omega) (.proj (b := true) he'))
            (hnorm₂ (by omega) (.proj (b := false) he'))
          have hadd := evalVal_ePlus' (a := _) (b := _) (by simpa using hpair)
          simpa using hadd

/-- **Lemma `l:hssize`** (`ms.tex:1839-1894`): for every normal, hereditarily sequential,
inhabited ground type `γ`, `ts_γ(v) = v.cSize` is `RS₁⁻`-computable. -/
theorem lemma_hssize {γ : NormTy} (hh : γ.isHSeq = true) (hi : γ.isInhabited = true) :
    RS1Computable γ tyNat (fun t ↦ ValTree.ofNat t.cSize) := by
  refine ⟨treeSizeExpr γ, hasTypeRS1_treeSizeExpr γ [] hh hi, ?_⟩
  cases hts : treeSizeExpr γ with
  | lam x body =>
    have hf : HasTypeRS1 [] (.lam x body) (.arrow (RTy.ofNorm γ) (.normMu polyNat)) := by
      rw [← hts]; exact hasTypeRS1_treeSizeExpr γ [] hh hi
    refine computesFun_of_evalVal_RS hf fun t ht ↦ ?_
    have hev := evalVal_treeSizeExpr γ hh ht (e := .var x) (ρ := [(x, t)])
      (.var (by simp))
    rw [hts] at hev
    cases hev with
    | app hv hb =>
      cases hv with
      | var hlu =>
        simp only [ValEnv.lookup_cons, ↓reduceIte, Option.some.injEq] at hlu
        subst hlu
        exact hb.env_congr fun y _ ↦ by
          by_cases hyx : y = x
          · subst hyx; simp [ValEnv.lookup_extend_self]
          · exact ValEnv.lookup_extend_ne _ _ hyx
  | _ => cases γ <;> simp [treeSizeExpr] at hts

/-! ### Corollary `cor:ts:bnd` (`ms.tex:1896-1905`) -/

/-- `ValTree.ofNat n` has compressed size at least `n + 1` (its `n + 1` distinct numeral subtrees
`0̄, 1̄, ..., n̄`). -/
theorem ValTree.le_compressedSize_ofNat (n : ℕ) :
    n + 1 ≤ (ValTree.ofNat n).compressedSize := by
  have hsub : (Finset.range (n + 1)).image ValTree.ofNat ⊆ (ValTree.ofNat n).constrSubtrees := by
    intro s hs
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [ValTree.constrSubtrees_eq_filter, Finset.mem_filter]
    refine ⟨?_, by cases k <;> rfl⟩
    clear hk hs
    induction n with
    | zero =>
      have hk0 : k = 0 := Nat.le_zero.mp hkn
      subst hk0; exact ValTree.mem_subtrees_self _
    | succ m ihm =>
      rcases Nat.eq_or_lt_of_le hkn with rfl | hlt
      · exact ValTree.mem_subtrees_self _
      · have h1 := ihm (Nat.lt_succ_iff.mp hlt)
        simp only [ValTree.ofNat_succ,
          ValTree.subtrees_inj,
          ValTree.subtrees_constr, Finset.mem_insert]
        exact Or.inr (Or.inr h1)
  have hinj : Set.InjOn ValTree.ofNat (Finset.range (n + 1) : Set ℕ) := fun a _ b _ h ↦ by
    have h' := congrArg ValTree.toNat h
    simp only [ValTree.toNat_ofNat, Option.some.injEq] at h'
    exact h'
  calc n + 1 = (Finset.range (n + 1)).card := (Finset.card_range _).symm
    _ = ((Finset.range (n + 1)).image ValTree.ofNat).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ (ValTree.ofNat n).compressedSize := Finset.card_le_card hsub

/-- **Corollary `cor:ts:bnd`** (`ms.tex:1896-1905`): for every hereditarily sequential, inhabited
ground type `γ`, there is a polynomial `q_γ : Polynomial ℕ` such that for every heap `H` and
type-`γ` root `r`, `(H.unfold r).cSize ≤ q_γ.eval (H.size r)`. -/
theorem corollary_ts_bnd {γ : NormTy} (hh : γ.isHSeq = true) (hi : γ.isInhabited = true) :
    ∃ q : Polynomial ℕ, ∀ (H : Heap) (r : ℕ), H.HasType r γ →
      (H.unfold r).cSize ≤ q.eval (H.size r) := by
  obtain ⟨f, hf, hcomp⟩ := lemma_hssize hh hi
  cases hf with
  | @lam _ x _ _ body _ hbody =>
    obtain ⟨q, hqv, hqb⟩ := theorem_sizebnd hbody
    have hqvars : q.vars ⊆ {x} := by
      intro y hy
      have hy_fv := hqv hy
      have hbody_fv : ∀ z ∈ body.fv, z = x := by
        intro z hz
        have hmem : ∀ {Γ' : Ctx RTy} {e' : Expr} {τ' : RS1Ty},
            HasTypeRS1 Γ' e' τ' → ∀ w ∈ e'.fv, ∃ σ, Γ'.lookup w = some σ := by
          intro Γ' e' τ' hd
          induction hd with
          | var hlu _ =>
            intro w hw; simp only [Expr.fv_var,
                          Finset.mem_singleton] at hw; subst hw; exact ⟨_, hlu⟩
          | @lam _ u _ _ _ _ _ ih =>
            intro w hw; simp only [Expr.fv_lam,
                          Finset.mem_erase] at hw
            obtain ⟨σ, hσ⟩ := ih w hw.2; rw [Ctx.lookup_extend_ne _ hw.1] at hσ; exact ⟨σ, hσ⟩
          | app _ _ ih₀ ih₁ | pair _ _ ih₀ ih₁ | fold _ _ _ ih₀ ih₁ =>
            intro w hw; simp only [Expr.fv_lam, Expr.fv_app,
                          Expr.fv_pair,
                          Expr.fv_fold,
                          Finset.mem_union] at hw
            exact hw.elim (ih₀ w) (ih₁ w)
          | unit => intro w hw; simp at hw
          | proj _ ih | inj _ _ _ ih | constr _ _ ih | destr _ ih | constrS _ _ ih | destrS _ ih
          | toSafe _ ih | toNorm _ _ ih | prim _ _ _ ih =>
            intro w hw; exact ih w (by simpa using hw)
          | @case _ _ z₁ _ z₂ _ _ _ _ _ _ _ _ ih₀ ih₁ ih₂ =>
            intro w hw; simp only [
                          Expr.fv_case,
                          Finset.mem_union,
                          Finset.mem_erase] at hw
            rcases hw with (h0 | ⟨hne1, h1⟩) | ⟨hne2, h2⟩
            · exact ih₀ w h0
            · obtain ⟨σ, hσ⟩ := ih₁ w h1; rw [Ctx.lookup_extend_ne _ hne1] at hσ; exact ⟨σ, hσ⟩
            · obtain ⟨σ, hσ⟩ := ih₂ w h2; rw [Ctx.lookup_extend_ne _ hne2] at hσ; exact ⟨σ, hσ⟩
        obtain ⟨σ, hσ⟩ := hmem hbody z hz
        by_contra hne
        simp [Ctx.lookup_extend_ne _ hne] at hσ
      exact Finset.mem_singleton.mpr (hbody_fv y hy_fv)
    refine ⟨q.toPoly x, fun H r hr ↦ ?_⟩
    obtain ⟨r₀, H', c, he_app, hr₀_ty, hunf⟩ := hcomp H 0 r hr
    cases he_app with
    | app he_var he_body =>
      cases he_var with
      | var hlu _ =>
        simp only [Env.lookup_cons, ↓reduceIte, Option.some.injEq] at hlu
        subst hlu
        have hwt : Env.WellTypedR H (Ctx.extend [] x (RTy.ofNorm γ))
            (Env.extend [(0, r)] x r) := by
          intro y τ hlu'
          rw [Ctx.lookup_toNorm] at hlu'
          by_cases hyx : y = x
          · subst hyx
            simp only [Ctx.lookup_extend_self, Option.map_some, Option.some.injEq,
              RTy.toNorm_ofNorm] at hlu'
            subst hlu'; exact ⟨r, by simp, hr⟩
          · simp [Ctx.lookup_extend_ne _ hyx] at hlu'
        have hbd := hqb hwt he_body
        rw [residualSize_eq_card, resVerts_of_isNormal rfl] at hbd
        have hval : (q.toPoly x).eval (H.size r) =
            q.eval (varResEnv H (Ctx.extend [] x (RTy.ofNorm γ)) (Env.extend [(0, r)] x r)) := by
          have hρx : varResEnv H (Ctx.extend [] x (RTy.ofNorm γ))
              (Env.extend [(0, r)] x r) x = H.size r := by
            simp [varResEnv_eq_lookup, H.cNormSpan_of_isNormal (RTy.isNormal_ofNorm γ),
              Heap.size_eq_card_cVerts]
          rw [← hρx]
          exact BTerm.eval_toPoly hqvars _
        have hcs : (H.unfold r).cSize + 1 ≤ H'.size r₀ := by
          have h1 := ValTree.le_compressedSize_ofNat (H.unfold r).cSize
          dsimp only at hunf
          rw [← hunf] at h1
          exact le_trans h1 (H'.unfold_compressedSize_le_size hr₀_ty.lt_len)
        change (H'.cVerts r₀).card ≤ _ at hbd
        rw [← hval] at hbd
        change (H.unfold r).cSize + 1 ≤ (H'.cVerts r₀).card at hcs
        omega

/-- VTG-level phrasing of **Corollary `cor:ts:bnd`** (`ms.tex:1896-1905`):
for every hereditarily sequential inhabited `γ`, `v.ts ≤ q_γ.eval v.size` for all `v : Vtg` of
type `γ`. -/
theorem corollary_ts_bnd_vtg {γ : NormTy} (hh : γ.isHSeq = true) (hi : γ.isInhabited = true) :
    ∃ q : Polynomial ℕ, ∀ v : Vtg, v.ty = γ → v.ts ≤ q.eval v.size := by
  obtain ⟨q, hq⟩ := corollary_ts_bnd hh hi
  exact ⟨q, fun v hty ↦ hq v.heap v.root (hty ▸ v.well_typed)⟩

end Papers.arxiv_2205_10348
