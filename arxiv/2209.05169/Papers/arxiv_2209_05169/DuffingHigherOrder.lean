module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Gowdridge, Nikolaos Dervilis, Keith
   Worden, "On the application of the generating series for nonlinear systems with polynomial
   stiffness", arXiv:2209.05169, https://arxiv.org/abs/2209.05169. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05169.DuffingAndNoise

/-!
# Higher-Order Asymmetric Duffing Generating Series ($g_2$) and Section 4.2 Witnesses

This module formalizes higher-order asymmetric Duffing generating-series evaluations and explicit
witnesses in $\mathbb{Q}\langle\langle x_0, x_1 \rangle\rangle$ for Section 4.2 (Eqs. 41–44 and
unnumbered display tables at `imac_21_TG_1.tex:677–724`) of Gowdridge, Dervilis, and Worden
(`arXiv:2209.05169v1`):

- `generatingArray_zero_poles` and `coeff_X_X_mul_monomial_shuffleMul`: zero-pole monomial
  reduction of `generatingArray` and exact shuffle-count extraction behind a leading $x_0^2$.
- `erratum_eq42_44_index_shift`: explicit witness for the $g_0 / g_1$ index-label shift between
  Eqs. 41–42 (`\label{eq:gen_ser_saduff}`), Eq. 43 (`\label{eq:iter_g1}`), and the 7-term display
  table (`imac_21_TG_1.tex:677–693`).
- `erratum_eq44_g2_coeffs`: explicit witness for the $\varepsilon_1^2$ coefficient discrepancy
  between Eq. 44 (`\label{eq:iter_g2}`) and the printed 10-term display table
  (`imac_21_TG_1.tex:702–724`).
- `duffingG2_e1e2_zero_poles`: exact zero-pole evaluation of the $\varepsilon_1 \varepsilon_2$
  component of $g_2$ from Eq. 44 (`\label{eq:iter_g2}`) on the two white-noise-surviving words
  $x_0^7 x_1^2 x_0 x_1^2$ (coefficient $3024$) and $x_0^8 x_1^4$ (coefficient $6048$).
-/

public section

namespace Papers.arxiv_2209_05169

open scoped BigOperators
open scoped TauCeti.WordSeries
open scoped Papers.arxiv_2209_05169

section HigherOrderDuffing

/-- When every pole in a `generatingArray` column list vanishes, the array collapses to the
single monomial whose word is the list of first-row letters. -/
theorem generatingArray_zero_poles {R X : Type*} [Ring R] (x₀ : X) (cols : List (X × R))
    (h0 : ∀ p ∈ cols, p.2 = 0) :
    generatingArray x₀ cols =
      TauCeti.WordSeries.monomial (FreeMonoid.ofList (cols.map Prod.fst)) (1 : R) := by
  rw [← TauCeti.WordSeries.list_prod_X (cols.map Prod.fst)]
  induction cols with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨xᵢ, c⟩
    have hc : c = 0 := h0 (xᵢ, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 = 0 := fun q hq ↦ h0 q (List.mem_cons_of_mem _ hq)
    simp only [generatingArray_cons, hc, neg_zero, resolvent_zero, one_mul, List.map_cons,
      List.prod_cons, ih hrest]

/-- Exact coefficient of $x_0^2 \cdot \mathrm{rest}$ in
$x_0 \cdot (x_0 \cdot (u \shuffle v))$ as the shuffle multiplicity of `rest` in `u.toList` and
`v.toList`. -/
theorem coeff_X_X_mul_monomial_shuffleMul {R X : Type*} [DecidableEq X] [CommRing R]
    (x₀ : X) (u v : FreeMonoid X) (rest : List X) :
    TauCeti.WordSeries.coeff (FreeMonoid.ofList (x₀ :: x₀ :: rest))
      (TauCeti.WordSeries.X x₀ * (TauCeti.WordSeries.X x₀ *
        (TauCeti.WordSeries.monomial u (1 : R) ⧢ TauCeti.WordSeries.monomial v 1))) =
    ((List.shuffleWords u.toList v.toList).count rest : R) := by
  rw [coeff_X_mul, FreeMonoid.toList_ofList]
  simp only [↓reduceIte, coeff_X_mul, TauCeti.WordSeries.coeff_monomial_shuffleMul_monomial,
    mul_one]

private def shuffleCount {α : Type*} [DecidableEq α] : List α → List α → List α → ℕ
  | [], v, w => if v = w then 1 else 0
  | u, [], w => if u = w then 1 else 0
  | _ :: _, _ :: _, [] => 0
  | a :: u, b :: v, c :: w =>
      (if a = c then shuffleCount u (b :: v) w else 0) +
      (if b = c then shuffleCount (a :: u) v w else 0)

private lemma count_map_cons {α : Type*} [DecidableEq α] (a : α) (l : List (List α)) :
    ∀ w : List α, (l.map (a :: ·)).count w = match w with
      | [] => 0
      | c :: w' => if a = c then l.count w' else 0 := by
  intro w
  induction l with
  | nil => cases w <;> simp
  | cons x xs ih =>
    cases w with
    | nil => simp [ih]
    | cons c w' =>
      simp only [List.map_cons, List.count_cons, ih, beq_iff_eq, List.cons.injEq]
      by_cases hac : a = c
      · subst hac; simp
      · simp [hac]

private lemma count_shuffleWords_eq_shuffleCount {α : Type*} [DecidableEq α] :
    ∀ u v w : List α, (List.shuffleWords u v).count w = shuffleCount u v w
  | [], v, w => by simp [List.shuffleWords_nil_left, shuffleCount, List.count_singleton]
  | a :: u, [], w => by simp [List.shuffleWords_nil_right, shuffleCount, List.count_singleton]
  | a :: u, b :: v, [] => by
    simp [List.shuffleWords_cons_cons, count_map_cons, shuffleCount]
  | a :: u, b :: v, c :: w => by
    rw [List.shuffleWords_cons_cons, List.count_append, count_map_cons, count_map_cons]
    simp only [count_shuffleWords_eq_shuffleCount u (b :: v) w,
      count_shuffleWords_eq_shuffleCount (a :: u) v w]
    rfl

/-- Counterexample witnessing the index-label shift between Eqs. 41–42
(`\label{eq:gen_ser_saduff}`), Eq. 43 (`\label{eq:iter_g1}`), and the 7-term display table
(`imac_21_TG_1.tex:677–693`): if $g_0 = 1$ is a constant offset (Eq. 42, line 651), then evaluating
Eq. 43's right-hand side on $g_0 = 1$ yields coefficient $-1$ on $x_0^2$, whereas
`duffingFirstNonlinearIter` has zero coefficient on $x_0^2$. -/
theorem erratum_eq42_44_index_shift :
    let x₀ : MultipleZeta.HoffmanLetter := .x
    let x₁ : MultipleZeta.HoffmanLetter := .y
    let g₀ : TauCeti.WordSeries MultipleZeta.HoffmanLetter ℚ := 1
    let eq42Rhs : TauCeti.WordSeries MultipleZeta.HoffmanLetter ℚ :=
      -(resolvent 1 x₀ * TauCeti.WordSeries.X x₀ *
        resolvent 1 x₀ * TauCeti.WordSeries.X x₀ *
        ((1 : ℚ) • (g₀ ⧢ g₀)))
    let w₀₀ : FreeMonoid MultipleZeta.HoffmanLetter := FreeMonoid.of x₀ * FreeMonoid.of x₀
    TauCeti.WordSeries.coeff w₀₀ eq42Rhs ≠
      TauCeti.WordSeries.coeff w₀₀ (duffingFirstNonlinearIter x₀ x₁ 1 1 1 0) := by
  dsimp only
  set x₀ : MultipleZeta.HoffmanLetter := .x
  set x₁ : MultipleZeta.HoffmanLetter := .y
  set w₀₀ : FreeMonoid MultipleZeta.HoffmanLetter := FreeMonoid.of x₀ * FreeMonoid.of x₀
  have hL : TauCeti.WordSeries.coeff w₀₀
      (-(resolvent (1 : ℚ) x₀ * TauCeti.WordSeries.X x₀ *
        resolvent 1 x₀ * TauCeti.WordSeries.X x₀ *
        ((1 : ℚ) • ((1 : TauCeti.WordSeries MultipleZeta.HoffmanLetter ℚ) ⧢ 1)))) = -1 := by
    rw [one_shuffleMul_one, one_smul, mul_one, TauCeti.WordSeries.coeff_neg,
      coeff_mul_X (R := ℚ)]
    have hrev : w₀₀.toList.reverse = [x₀, x₀] := rfl
    have hof : FreeMonoid.ofList ([x₀] : List MultipleZeta.HoffmanLetter).reverse =
        FreeMonoid.of x₀ := rfl
    rw [hrev]
    simp only [↓reduceIte, hof]
    rw [TauCeti.WordSeries.coeff_mul,
      Finset.sum_eq_single (FreeMonoid.of x₀, (1 : FreeMonoid MultipleZeta.HoffmanLetter))]
    · rw [coeff_mul_X (R := ℚ)]
      simp [resolvent_coeff]
    · intro p hp hpne
      have hmul := congrArg FreeMonoid.toList (Finset.mem_mulAntidiagonal.mp hp)
      rw [FreeMonoid.toList_mul, FreeMonoid.toList_of] at hmul
      cases hp1l : p.1.toList with
      | nil =>
        have hp1 : p.1 = 1 := FreeMonoid.toListEquiv.injective hp1l
        rw [hp1, coeff_mul_X (R := ℚ)]; simp
      | cons a rest =>
        rw [hp1l, List.cons_append, List.cons.injEq, List.append_eq_nil_iff] at hmul
        rcases hmul with ⟨rfl, rfl, hp2⟩
        exfalso; apply hpne
        rw [Prod.mk.injEq]
        exact ⟨FreeMonoid.toListEquiv.injective hp1l, FreeMonoid.toListEquiv.injective hp2⟩
    · intro hnot; exact False.elim (hnot (Finset.mem_mulAntidiagonal.mpr (mul_one _)))
  have hR : TauCeti.WordSeries.coeff w₀₀ (duffingFirstNonlinearIter x₀ x₁ (1 : ℚ) 1 1 0) = 0 := by
    simp only [duffingFirstNonlinearIter_def, generatingArray_cons, generatingArray_nil,
      mul_zero, zero_smul, add_zero, neg_neg, TauCeti.WordSeries.coeff_add,
      TauCeti.WordSeries.coeff_smul, smul_eq_mul]
    have hfil1 : ∀ (b : ℚ),
        (resolvent b x₀ * TauCeti.WordSeries.X x₀ :
          TauCeti.WordSeries MultipleZeta.HoffmanLetter ℚ) ∈ TauCeti.WordSeries.filtration 1 := by
      intro b; rw [TauCeti.WordSeries.mem_filtration]; intro u hu
      have hlen0 : u.toList.length = 0 := by omega
      have hu1 : u = 1 := FreeMonoid.toListEquiv.injective (List.length_eq_zero_iff.mp hlen0)
      subst hu1; rw [coeff_mul_X (R := ℚ)]; simp
    have hzero : ∀ (b₀ b₁ b₂ : ℚ)
        (tailSeries : TauCeti.WordSeries MultipleZeta.HoffmanLetter ℚ),
        TauCeti.WordSeries.coeff w₀₀
          (resolvent b₀ x₀ * TauCeti.WordSeries.X x₀ *
            (resolvent b₁ x₀ * TauCeti.WordSeries.X x₀ *
              (resolvent b₂ x₀ * TauCeti.WordSeries.X x₀ * tailSeries))) = 0 := by
      intro b₀ b₁ b₂ tailSeries
      have htail0 : tailSeries ∈ TauCeti.WordSeries.filtration 0 := by
        rw [TauCeti.WordSeries.mem_filtration]; intro _ hu; omega
      have hmem :
          resolvent b₀ x₀ * TauCeti.WordSeries.X x₀ *
            (resolvent b₁ x₀ * TauCeti.WordSeries.X x₀ *
              (resolvent b₂ x₀ * TauCeti.WordSeries.X x₀ * tailSeries)) ∈
            TauCeti.WordSeries.filtration 3 := by
        have h1 := TauCeti.WordSeries.mul_mem_filtration (hfil1 b₁)
          (TauCeti.WordSeries.mul_mem_filtration (hfil1 b₂) htail0)
        simpa only [add_zero] using TauCeti.WordSeries.mul_mem_filtration (hfil1 b₀) h1
      exact (TauCeti.WordSeries.mem_filtration _ 3).mp hmem w₀₀ (by simp [w₀₀,
        FreeMonoid.toList_mul])
    simp only [hzero, mul_zero, add_zero]
  rw [hL, hR]
  norm_num

/-- Counterexample in $\mathbb{Q}\langle\langle x_0, x_1 \rangle\rangle$ witnessing the
$\varepsilon_1^2$ coefficient discrepancy between Eq. 44 (`\label{eq:iter_g2}`) and the printed
10-term display table (`imac_21_TG_1.tex:702–724`): at $a_1 = a_2 = 0, \varepsilon_1 = 1$, Eq. 44
gives coefficient $20$ on $w_{10} = x_0^5 x_1 x_0 x_1 x_0 x_1$ and coefficient $40$ on
$w_{10}' = x_0^6 x_1^2 x_0 x_1$, whereas the printed 10-term $\varepsilon_1^2$ sum gives
coefficients $10$ and $20$, respectively. -/
theorem erratum_eq44_g2_coeffs :
    let x₀ : MultipleZeta.HoffmanLetter := .x
    let x₁ : MultipleZeta.HoffmanLetter := .y
    let a₁ : ℚ := 0
    let a₂ : ℚ := 0
    let ε₁ : ℚ := 1
    let gLin := duffingLinearGen x₀ x₁ a₁ a₂
    let g₁Quad := duffingFirstNonlinearIter x₀ x₁ a₁ a₂ ε₁ 0
    let g₂Eq44Quad : TauCeti.WordSeries MultipleZeta.HoffmanLetter ℚ :=
      -(resolvent a₁ x₀ * TauCeti.WordSeries.X x₀ * resolvent a₂ x₀ * TauCeti.WordSeries.X x₀ *
        (ε₁ • (g₁Quad ⧢ gLin + gLin ⧢ g₁Quad)))
    let g₂Eq45Printed : TauCeti.WordSeries MultipleZeta.HoffmanLetter ℚ :=
      (6 * ε₁ ^ 2) • generatingArray x₀
        [(x₀, -a₁), (x₀, -a₂), (x₀, -2 * a₁), (x₀, -a₁ - a₂), (x₀, -3 * a₁),
         (x₁, -2 * a₁ - a₂), (x₀, -2 * a₁), (x₁, -a₁ - a₂), (x₀, -a₁), (x₁, -a₂)] +
      (8 * ε₁ ^ 2) • generatingArray x₀
        [(x₀, -a₁), (x₀, -a₂), (x₀, -2 * a₁), (x₀, -a₁ - a₂), (x₀, -3 * a₁),
         (x₁, -2 * a₁ - a₂), (x₀, -2 * a₁), (x₀, -a₁ - a₂), (x₁, -2 * a₂), (x₁, -a₂)] +
      (8 * ε₁ ^ 2) • generatingArray x₀
        [(x₀, -a₁), (x₀, -a₂), (x₀, -2 * a₁), (x₀, -a₁ - a₂), (x₀, -3 * a₁),
         (x₀, -2 * a₁ - a₂), (x₁, -a₁ - 2 * a₂), (x₀, -a₁ - a₂), (x₁, -2 * a₂), (x₁, -a₂)] +
      (8 * ε₁ ^ 2) • generatingArray x₀
        [(x₀, -a₁), (x₀, -a₂), (x₀, -2 * a₁), (x₀, -a₁ - a₂), (x₀, -2 * a₂),
         (x₀, -2 * a₁ - a₂), (x₁, -a₁ - 2 * a₂), (x₀, -a₁ - a₂), (x₁, -2 * a₂), (x₁, -a₂)] +
      (8 * ε₁ ^ 2) • generatingArray x₀
        [(x₀, -a₁), (x₀, -a₂), (x₀, -2 * a₁), (x₀, -a₁ - a₂), (x₀, -3 * a₁),
         (x₀, -2 * a₁ - a₂), (x₁, -a₁ - 2 * a₂), (x₁, -a₁ - a₂), (x₀, -a₁), (x₁, -a₂)] +
      (8 * ε₁ ^ 2) • generatingArray x₀
        [(x₀, -a₁), (x₀, -a₂), (x₀, -2 * a₁), (x₀, -a₁ - a₂), (x₀, -2 * a₂),
         (x₀, -2 * a₁ - a₂), (x₁, -a₁ - 2 * a₂), (x₁, -a₁ - a₂), (x₀, -a₁), (x₁, -a₂)] +
      (4 * ε₁ ^ 2) • generatingArray x₀
        [(x₀, -a₁), (x₀, -a₂), (x₀, -2 * a₁), (x₀, -a₁ - a₂), (x₀, -2 * a₂),
         (x₁, -2 * a₁ - a₂), (x₀, -2 * a₁), (x₁, -a₁ - a₂), (x₀, -a₁), (x₁, -a₂)] +
      (4 * ε₁ ^ 2) • generatingArray x₀
        [(x₀, -a₁), (x₀, -a₂), (x₀, -2 * a₁), (x₀, -a₁ - a₂), (x₁, -2 * a₂),
         (x₀, -a₂), (x₀, -2 * a₁), (x₁, -a₁ - a₂), (x₀, -a₁), (x₁, -a₂)] +
      (2 * ε₁ ^ 2) • generatingArray x₀
        [(x₀, -a₁), (x₀, -a₂), (x₀, -2 * a₁), (x₁, -a₁ - a₂), (x₀, -a₁),
         (x₀, -a₂), (x₀, -2 * a₁), (x₁, -a₁ - a₂), (x₀, -a₁), (x₁, -a₂)] +
      (4 * ε₁ ^ 2) • generatingArray x₀
        [(x₀, -a₁), (x₀, -a₂), (x₀, -2 * a₁), (x₀, -a₁ - a₂), (x₀, -3 * a₁),
         (x₀, -2 * a₁ - a₂), (x₁, -a₁ - 2 * a₂), (x₁, -a₁ - a₂), (x₀, -a₁), (x₁, -a₂)]
    let w₁₀ : FreeMonoid MultipleZeta.HoffmanLetter :=
      FreeMonoid.ofList [x₀, x₀, x₀, x₀, x₀, x₁, x₀, x₁, x₀, x₁]
    let w₁₀' : FreeMonoid MultipleZeta.HoffmanLetter :=
      FreeMonoid.ofList [x₀, x₀, x₀, x₀, x₀, x₀, x₁, x₁, x₀, x₁]
    (TauCeti.WordSeries.coeff w₁₀ g₂Eq44Quad = 20 ∧
      TauCeti.WordSeries.coeff w₁₀ g₂Eq45Printed = 10 ∧
      TauCeti.WordSeries.coeff w₁₀ g₂Eq44Quad ≠ TauCeti.WordSeries.coeff w₁₀ g₂Eq45Printed) ∧
    (TauCeti.WordSeries.coeff w₁₀' g₂Eq44Quad = 40 ∧
      TauCeti.WordSeries.coeff w₁₀' g₂Eq45Printed = 20 ∧
      TauCeti.WordSeries.coeff w₁₀' g₂Eq44Quad ≠ TauCeti.WordSeries.coeff w₁₀' g₂Eq45Printed) ∧
    g₂Eq44Quad ≠ g₂Eq45Printed := by
  intro x₀ x₁ a₁ a₂ ε₁ gLin g₁Quad g₂Eq44Quad g₂Eq45Printed w₁₀ w₁₀'
  set u₀ : FreeMonoid MultipleZeta.HoffmanLetter := FreeMonoid.ofList [x₀, x₁]
  set u₁ : FreeMonoid MultipleZeta.HoffmanLetter := FreeMonoid.ofList [x₀, x₀, x₀, x₁, x₀, x₁]
  set u₂ : FreeMonoid MultipleZeta.HoffmanLetter := FreeMonoid.ofList [x₀, x₀, x₀, x₀, x₁, x₁]
  have hgLin : gLin = TauCeti.WordSeries.monomial u₀ 1 := by
    dsimp only [gLin, a₁, a₂]
    rw [duffingLinearGen_eq, resolvent_zero, one_mul, mul_one,
      ← TauCeti.WordSeries.list_prod_X [x₀, x₁]]
    simp
  have hg₁Quad : g₁Quad =
      (-2 : ℚ) • TauCeti.WordSeries.monomial u₁ 1 +
      (-4 : ℚ) • TauCeti.WordSeries.monomial u₂ 1 := by
    dsimp only [g₁Quad, a₁, a₂, ε₁]
    simp only [duffingFirstNonlinearIter_def, mul_zero, zero_smul, add_zero, mul_one]
    rw [generatingArray_zero_poles _ _ (by simp), generatingArray_zero_poles _ _ (by simp)]
    rfl
  have hg₂Eq44 : g₂Eq44Quad =
      (4 : ℚ) • (TauCeti.WordSeries.X x₀ * (TauCeti.WordSeries.X x₀ *
          (TauCeti.WordSeries.monomial u₁ 1 ⧢ TauCeti.WordSeries.monomial u₀ 1))) +
      (8 : ℚ) • (TauCeti.WordSeries.X x₀ * (TauCeti.WordSeries.X x₀ *
          (TauCeti.WordSeries.monomial u₂ 1 ⧢ TauCeti.WordSeries.monomial u₀ 1))) := by
    dsimp only [g₂Eq44Quad, a₁, a₂, ε₁]
    rw [TauCeti.WordSeries.shuffleMul_comm gLin g₁Quad, ← two_smul ℚ,
      hg₁Quad, hgLin, TauCeti.WordSeries.add_shuffleMul, TauCeti.WordSeries.smul_shuffleMul,
      TauCeti.WordSeries.smul_shuffleMul, resolvent_zero, one_mul, mul_one, one_smul]
    simp only [smul_add, mul_add, mul_smul_comm, smul_smul, neg_add, ← neg_smul, mul_assoc]
    norm_num
  have h44_w10 : TauCeti.WordSeries.coeff w₁₀ g₂Eq44Quad = 20 := by
    rw [hg₂Eq44, TauCeti.WordSeries.coeff_add, TauCeti.WordSeries.coeff_smul,
      TauCeti.WordSeries.coeff_smul, smul_eq_mul, smul_eq_mul]
    change (4 : ℚ) * TauCeti.WordSeries.coeff
        (FreeMonoid.ofList (x₀ :: x₀ :: [x₀, x₀, x₀, x₁, x₀, x₁, x₀, x₁])) _ +
      8 * TauCeti.WordSeries.coeff
        (FreeMonoid.ofList (x₀ :: x₀ :: [x₀, x₀, x₀, x₁, x₀, x₁, x₀, x₁])) _ = 20
    rw [coeff_X_X_mul_monomial_shuffleMul, coeff_X_X_mul_monomial_shuffleMul,
      count_shuffleWords_eq_shuffleCount, count_shuffleWords_eq_shuffleCount]
    have hc1 : shuffleCount u₁.toList u₀.toList [x₀, x₀, x₀, x₁, x₀, x₁, x₀, x₁] = 5 := by decide
    have hc2 : shuffleCount u₂.toList u₀.toList [x₀, x₀, x₀, x₁, x₀, x₁, x₀, x₁] = 0 := by decide
    rw [hc1, hc2]; norm_num
  have h44_w10' : TauCeti.WordSeries.coeff w₁₀' g₂Eq44Quad = 40 := by
    rw [hg₂Eq44, TauCeti.WordSeries.coeff_add, TauCeti.WordSeries.coeff_smul,
      TauCeti.WordSeries.coeff_smul, smul_eq_mul, smul_eq_mul]
    change (4 : ℚ) * TauCeti.WordSeries.coeff
        (FreeMonoid.ofList (x₀ :: x₀ :: [x₀, x₀, x₀, x₀, x₁, x₁, x₀, x₁])) _ +
      8 * TauCeti.WordSeries.coeff
        (FreeMonoid.ofList (x₀ :: x₀ :: [x₀, x₀, x₀, x₀, x₁, x₁, x₀, x₁])) _ = 40
    rw [coeff_X_X_mul_monomial_shuffleMul, coeff_X_X_mul_monomial_shuffleMul,
      count_shuffleWords_eq_shuffleCount, count_shuffleWords_eq_shuffleCount]
    have hc1 : shuffleCount u₁.toList u₀.toList [x₀, x₀, x₀, x₀, x₁, x₁, x₀, x₁] = 8 := by decide
    have hc2 : shuffleCount u₂.toList u₀.toList [x₀, x₀, x₀, x₀, x₁, x₁, x₀, x₁] = 1 := by decide
    rw [hc1, hc2]; norm_num
  have h45_eval : ∀ (w : FreeMonoid MultipleZeta.HoffmanLetter),
      TauCeti.WordSeries.coeff w g₂Eq45Printed =
      6 * (if w = FreeMonoid.ofList [x₀, x₀, x₀, x₀, x₀, x₁, x₀, x₁, x₀, x₁] then 1 else 0) +
      8 * (if w = FreeMonoid.ofList [x₀, x₀, x₀, x₀, x₀, x₁, x₀, x₀, x₁, x₁] then 1 else 0) +
      8 * (if w = FreeMonoid.ofList [x₀, x₀, x₀, x₀, x₀, x₀, x₁, x₀, x₁, x₁] then 1 else 0) +
      8 * (if w = FreeMonoid.ofList [x₀, x₀, x₀, x₀, x₀, x₀, x₁, x₀, x₁, x₁] then 1 else 0) +
      8 * (if w = FreeMonoid.ofList [x₀, x₀, x₀, x₀, x₀, x₀, x₁, x₁, x₀, x₁] then 1 else 0) +
      8 * (if w = FreeMonoid.ofList [x₀, x₀, x₀, x₀, x₀, x₀, x₁, x₁, x₀, x₁] then 1 else 0) +
      4 * (if w = FreeMonoid.ofList [x₀, x₀, x₀, x₀, x₀, x₁, x₀, x₁, x₀, x₁] then 1 else 0) +
      4 * (if w = FreeMonoid.ofList [x₀, x₀, x₀, x₀, x₁, x₀, x₀, x₁, x₀, x₁] then 1 else 0) +
      2 * (if w = FreeMonoid.ofList [x₀, x₀, x₀, x₁, x₀, x₀, x₀, x₁, x₀, x₁] then 1 else 0) +
      4 * (if w = FreeMonoid.ofList [x₀, x₀, x₀, x₀, x₀, x₀, x₁, x₁, x₀, x₁] then 1 else 0) := by
    intro w
    dsimp only [g₂Eq45Printed, a₁, a₂, ε₁]
    simp only [TauCeti.WordSeries.coeff_add, TauCeti.WordSeries.coeff_smul, smul_eq_mul,
      one_pow, mul_one, neg_zero, mul_zero, sub_zero]
    repeat (rw [generatingArray_zero_poles]; swap; · simp)
    simp only [TauCeti.WordSeries.coeff_monomial, List.map_cons, List.map_nil]
    congr!
  have hne : ∀ l₁ l₂ : List MultipleZeta.HoffmanLetter,
      (FreeMonoid.ofList l₁ = FreeMonoid.ofList l₂) ↔ (l₁ = l₂) := fun l₁ l₂ ↦
    ⟨fun h ↦ by simpa using congrArg FreeMonoid.toList h, fun h ↦ by rw [h]⟩
  have h45_w10 : TauCeti.WordSeries.coeff w₁₀ g₂Eq45Printed = 10 := by
    rw [h45_eval w₁₀]
    simp only [w₁₀, hne, x₀, x₁, List.cons.injEq, and_true, and_false, reduceCtorEq, ↓reduceIte]
    norm_num
  have h45_w10' : TauCeti.WordSeries.coeff w₁₀' g₂Eq45Printed = 20 := by
    rw [h45_eval w₁₀']
    simp only [w₁₀', hne, x₀, x₁, List.cons.injEq, and_true, and_false, reduceCtorEq, ↓reduceIte]
    norm_num
  refine ⟨⟨h44_w10, h45_w10, ?_⟩, ⟨h44_w10', h45_w10', ?_⟩, ?_⟩
  · rw [h44_w10, h45_w10]; norm_num
  · rw [h44_w10', h45_w10']; norm_num
  · intro heq
    have hc := congrArg (TauCeti.WordSeries.coeff w₁₀) heq
    rw [h44_w10, h45_w10] at hc
    norm_num at hc

/-- Exact zero-pole evaluation of the $\varepsilon_1 \varepsilon_2$ component of $g_2$ in Eq. 44
(`\label{eq:iter_g2}`) at $a_1 = a_2 = 0, \varepsilon_1 = \varepsilon_2 = 1$ on the two
white-noise-surviving words $w = x_0^7 x_1^2 x_0 x_1^2$ and $w' = x_0^8 x_1^4$: Eq. 44 gives
exact coefficients $3024$ on $w$ and $6048$ on $w'$. -/
theorem duffingG2_e1e2_zero_poles :
    let x₀ : MultipleZeta.HoffmanLetter := .x
    let x₁ : MultipleZeta.HoffmanLetter := .y
    let a₁ : ℚ := 0
    let a₂ : ℚ := 0
    let ε₁ : ℚ := 1
    let ε₂ : ℚ := 1
    let gLin := duffingLinearGen x₀ x₁ a₁ a₂
    let g₁Quad := duffingFirstNonlinearIter x₀ x₁ a₁ a₂ ε₁ 0
    let g₁Cub := duffingFirstNonlinearIter x₀ x₁ a₁ a₂ 0 ε₂
    let g₂Eq44E1E2 : TauCeti.WordSeries MultipleZeta.HoffmanLetter ℚ :=
      -(resolvent a₁ x₀ * TauCeti.WordSeries.X x₀ * resolvent a₂ x₀ * TauCeti.WordSeries.X x₀ *
        (ε₁ • (g₁Cub ⧢ gLin + gLin ⧢ g₁Cub) +
         ε₂ • (g₁Quad ⧢ gLin ⧢ gLin + gLin ⧢ g₁Quad ⧢ gLin + gLin ⧢ gLin ⧢ g₁Quad)))
    let w : FreeMonoid MultipleZeta.HoffmanLetter :=
      FreeMonoid.ofList [x₀, x₀, x₀, x₀, x₀, x₀, x₀, x₁, x₁, x₀, x₁, x₁]
    let w' : FreeMonoid MultipleZeta.HoffmanLetter :=
      FreeMonoid.ofList [x₀, x₀, x₀, x₀, x₀, x₀, x₀, x₀, x₁, x₁, x₁, x₁]
    TauCeti.WordSeries.coeff w g₂Eq44E1E2 = 3024 ∧
    TauCeti.WordSeries.coeff w' g₂Eq44E1E2 = 6048 := by
  intro x₀ x₁ a₁ a₂ ε₁ ε₂ gLin g₁Quad g₁Cub g₂Eq44E1E2 w w'
  set u₀ : FreeMonoid MultipleZeta.HoffmanLetter := FreeMonoid.ofList [x₀, x₁]
  set q₁ : FreeMonoid MultipleZeta.HoffmanLetter := FreeMonoid.ofList [x₀, x₁, x₀, x₁]
  set q₂ : FreeMonoid MultipleZeta.HoffmanLetter := FreeMonoid.ofList [x₀, x₀, x₁, x₁]
  set u₁ : FreeMonoid MultipleZeta.HoffmanLetter := FreeMonoid.ofList [x₀, x₀, x₀, x₁, x₀, x₁]
  set u₂ : FreeMonoid MultipleZeta.HoffmanLetter := FreeMonoid.ofList [x₀, x₀, x₀, x₀, x₁, x₁]
  set c₁ : FreeMonoid MultipleZeta.HoffmanLetter :=
    FreeMonoid.ofList [x₀, x₀, x₀, x₁, x₀, x₁, x₀, x₁]
  set c₂ : FreeMonoid MultipleZeta.HoffmanLetter :=
    FreeMonoid.ofList [x₀, x₀, x₀, x₁, x₀, x₀, x₁, x₁]
  set c₃ : FreeMonoid MultipleZeta.HoffmanLetter :=
    FreeMonoid.ofList [x₀, x₀, x₀, x₀, x₁, x₀, x₁, x₁]
  set c₄ : FreeMonoid MultipleZeta.HoffmanLetter :=
    FreeMonoid.ofList [x₀, x₀, x₀, x₀, x₁, x₁, x₀, x₁]
  set c₅ : FreeMonoid MultipleZeta.HoffmanLetter :=
    FreeMonoid.ofList [x₀, x₀, x₀, x₀, x₀, x₁, x₁, x₁]
  have hgLin : gLin = TauCeti.WordSeries.monomial u₀ 1 := by
    dsimp only [gLin, a₁, a₂]
    rw [duffingLinearGen_eq, resolvent_zero, one_mul, mul_one,
      ← TauCeti.WordSeries.list_prod_X [x₀, x₁]]
    simp
  have hgLinSq : gLin ⧢ gLin =
      (2 : ℚ) • TauCeti.WordSeries.monomial q₁ 1 +
      (4 : ℚ) • TauCeti.WordSeries.monomial q₂ 1 := by
    have hq := duffingFirstNonlinearIter_quad_from_shuffle (R := ℚ) x₀ x₁ 0 0 1
    dsimp only at hq
    rw [resolvent_zero, one_mul, mul_one, one_smul] at hq
    have hq_lhs : -(TauCeti.WordSeries.X x₀ * TauCeti.WordSeries.X x₀ * (gLin ⧢ gLin)) =
        (-2 : ℚ) • TauCeti.WordSeries.monomial u₁ 1 +
        (-4 : ℚ) • TauCeti.WordSeries.monomial u₂ 1 := by
      rw [hq]
      simp only [duffingFirstNonlinearIter_def, mul_zero, zero_smul, add_zero, mul_one, neg_zero]
      rw [generatingArray_zero_poles _ _ (by simp), generatingArray_zero_poles _ _ (by simp)]
      rfl
    ext v
    have hmul := congrArg (TauCeti.WordSeries.coeff
      (FreeMonoid.of x₀ * FreeMonoid.of x₀ * v)) hq_lhs
    have hL : TauCeti.WordSeries.coeff (FreeMonoid.of x₀ * FreeMonoid.of x₀ * v)
        (-(TauCeti.WordSeries.X x₀ * TauCeti.WordSeries.X x₀ * (gLin ⧢ gLin))) =
        -TauCeti.WordSeries.coeff v (gLin ⧢ gLin) := by
      rw [TauCeti.WordSeries.coeff_neg, mul_assoc (TauCeti.WordSeries.X x₀),
        mul_assoc (FreeMonoid.of x₀), coeff_X_mul]
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append, List.nil_append,
        ↓reduceIte]
      rw [coeff_X_mul]; simp
    have hR : TauCeti.WordSeries.coeff (FreeMonoid.of x₀ * FreeMonoid.of x₀ * v)
        ((-2 : ℚ) • TauCeti.WordSeries.monomial u₁ (1 : ℚ) +
         (-4 : ℚ) • TauCeti.WordSeries.monomial u₂ (1 : ℚ)) =
        -TauCeti.WordSeries.coeff v
          ((2 : ℚ) • TauCeti.WordSeries.monomial q₁ (1 : ℚ) +
           (4 : ℚ) • TauCeti.WordSeries.monomial q₂ (1 : ℚ)) := by
      have hu₁ : u₁ = FreeMonoid.of x₀ * FreeMonoid.of x₀ * q₁ :=
        FreeMonoid.toListEquiv.injective rfl
      have hu₂ : u₂ = FreeMonoid.of x₀ * FreeMonoid.of x₀ * q₂ :=
        FreeMonoid.toListEquiv.injective rfl
      rw [hu₁, hu₂, TauCeti.WordSeries.coeff_add, TauCeti.WordSeries.coeff_add,
        TauCeti.WordSeries.coeff_smul, TauCeti.WordSeries.coeff_smul,
        TauCeti.WordSeries.coeff_smul, TauCeti.WordSeries.coeff_smul,
        TauCeti.WordSeries.coeff_monomial, TauCeti.WordSeries.coeff_monomial,
        TauCeti.WordSeries.coeff_monomial, TauCeti.WordSeries.coeff_monomial]
      have hc : ∀ y : FreeMonoid MultipleZeta.HoffmanLetter,
          (FreeMonoid.of x₀ * FreeMonoid.of x₀ * v =
            FreeMonoid.of x₀ * FreeMonoid.of x₀ * y) ↔ v = y := fun y ↦
        ⟨fun h ↦ FreeMonoid.toListEquiv.injective (by
          have h' := congrArg FreeMonoid.toList h
          simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append,
            List.nil_append, List.cons.injEq, true_and] at h'
          exact h'), fun h ↦ by rw [h]⟩
      simp only [hc, smul_eq_mul]; ring
    rw [hL, hR, neg_inj] at hmul; exact hmul
  have hg₁Quad : g₁Quad =
      (-2 : ℚ) • TauCeti.WordSeries.monomial u₁ 1 +
      (-4 : ℚ) • TauCeti.WordSeries.monomial u₂ 1 := by
    dsimp only [g₁Quad, a₁, a₂, ε₁]
    simp only [duffingFirstNonlinearIter_def, mul_zero, zero_smul, add_zero, mul_one]
    rw [generatingArray_zero_poles _ _ (by simp), generatingArray_zero_poles _ _ (by simp)]; rfl
  have hg₁Cub : g₁Cub =
      (-6 : ℚ) • TauCeti.WordSeries.monomial c₁ 1 +
      (-12 : ℚ) • TauCeti.WordSeries.monomial c₂ 1 +
      (-24 : ℚ) • TauCeti.WordSeries.monomial c₃ 1 +
      (-12 : ℚ) • TauCeti.WordSeries.monomial c₄ 1 +
      (-36 : ℚ) • TauCeti.WordSeries.monomial c₅ 1 := by
    dsimp only [g₁Cub, a₁, a₂, ε₂]
    simp only [duffingFirstNonlinearIter_def, mul_zero, zero_smul, zero_add, mul_one]
    iterate 5 (rw [generatingArray_zero_poles]; swap; · simp)
    rfl
  have hsym3 :
      g₁Quad ⧢ gLin ⧢ gLin + gLin ⧢ g₁Quad ⧢ gLin + gLin ⧢ gLin ⧢ g₁Quad =
        (3 : ℚ) • (g₁Quad ⧢ (gLin ⧢ gLin)) := by
    have h1 : g₁Quad ⧢ gLin ⧢ gLin = g₁Quad ⧢ (gLin ⧢ gLin) :=
      TauCeti.WordSeries.shuffleMul_assoc ..
    have h2 : gLin ⧢ g₁Quad ⧢ gLin = g₁Quad ⧢ (gLin ⧢ gLin) := by
      rw [TauCeti.WordSeries.shuffleMul_comm gLin g₁Quad, TauCeti.WordSeries.shuffleMul_assoc]
    have h3 : gLin ⧢ gLin ⧢ g₁Quad = g₁Quad ⧢ (gLin ⧢ gLin) :=
      TauCeti.WordSeries.shuffleMul_comm ..
    rw [h1, h2, h3]; module
  let sh (u v : FreeMonoid MultipleZeta.HoffmanLetter) :
      TauCeti.WordSeries MultipleZeta.HoffmanLetter ℚ :=
    TauCeti.WordSeries.X x₀ * (TauCeti.WordSeries.X x₀ *
      (TauCeti.WordSeries.monomial u 1 ⧢ TauCeti.WordSeries.monomial v 1))
  let e1e2Count (rest : List MultipleZeta.HoffmanLetter) : ℕ :=
    12 * shuffleCount c₁.toList u₀.toList rest + 24 * shuffleCount c₂.toList u₀.toList rest +
    48 * shuffleCount c₃.toList u₀.toList rest + 24 * shuffleCount c₄.toList u₀.toList rest +
    72 * shuffleCount c₅.toList u₀.toList rest + 12 * shuffleCount u₁.toList q₁.toList rest +
    24 * shuffleCount u₁.toList q₂.toList rest + 24 * shuffleCount u₂.toList q₁.toList rest +
    48 * shuffleCount u₂.toList q₂.toList rest
  have hexpand : ∀ (rest : List MultipleZeta.HoffmanLetter),
      TauCeti.WordSeries.coeff (FreeMonoid.ofList (x₀ :: x₀ :: rest)) g₂Eq44E1E2 =
        (e1e2Count rest : ℚ) := by
    intro rest
    have hser : g₂Eq44E1E2 =
        (12 : ℚ) • sh c₁ u₀ + (24 : ℚ) • sh c₂ u₀ + (48 : ℚ) • sh c₃ u₀ +
        (24 : ℚ) • sh c₄ u₀ + (72 : ℚ) • sh c₅ u₀ + (12 : ℚ) • sh u₁ q₁ +
        (24 : ℚ) • sh u₁ q₂ + (24 : ℚ) • sh u₂ q₁ + (48 : ℚ) • sh u₂ q₂ := by
      dsimp only [g₂Eq44E1E2, a₁, a₂, ε₁, ε₂, sh]
      rw [TauCeti.WordSeries.shuffleMul_comm gLin g₁Cub, ← two_smul ℚ, hsym3,
        hg₁Cub, hgLinSq, hgLin, hg₁Quad, resolvent_zero, one_mul, mul_one, one_smul, one_smul]
      simp only [TauCeti.WordSeries.add_shuffleMul, TauCeti.WordSeries.shuffleMul_add,
        TauCeti.WordSeries.smul_shuffleMul, TauCeti.WordSeries.shuffleMul_smul,
        smul_add, mul_add, mul_smul_comm, smul_smul, neg_add, ← neg_smul, mul_assoc]
      module
    rw [hser]
    simp only [sh, e1e2Count, TauCeti.WordSeries.coeff_add, TauCeti.WordSeries.coeff_smul,
      smul_eq_mul, coeff_X_X_mul_monomial_shuffleMul, count_shuffleWords_eq_shuffleCount,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  refine ⟨?_, ?_⟩
  · change TauCeti.WordSeries.coeff
      (FreeMonoid.ofList (x₀ :: x₀ :: [x₀, x₀, x₀, x₀, x₀, x₁, x₁, x₀, x₁, x₁])) g₂Eq44E1E2 = 3024
    rw [hexpand]
    exact_mod_cast (by decide : e1e2Count [x₀, x₀, x₀, x₀, x₀, x₁, x₁, x₀, x₁, x₁] = 3024)
  · change TauCeti.WordSeries.coeff
      (FreeMonoid.ofList (x₀ :: x₀ :: [x₀, x₀, x₀, x₀, x₀, x₀, x₁, x₁, x₁, x₁])) g₂Eq44E1E2 = 6048
    rw [hexpand]
    exact_mod_cast (by decide : e1e2Count [x₀, x₀, x₀, x₀, x₀, x₀, x₁, x₁, x₁, x₁] = 6048)

end HigherOrderDuffing

end Papers.arxiv_2209_05169
