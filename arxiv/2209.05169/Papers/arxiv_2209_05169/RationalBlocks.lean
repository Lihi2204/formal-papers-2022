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

public import Papers.arxiv_2209_05169.ShuffleSeries
public import PaperLib.NumberTheory.MultipleZeta.HoffmanAlgebra

/-!
# Rational Generating Series Blocks and Fliess's Shuffle Recursion

This module formalizes Section 4 (`\label{sec:gen_series}`, Eqs. 30–32) and Section 4.1
(`\label{sec:shuff gen}`, Eqs. 33–37) of Gowdridge, Dervilis, and Worden (`arXiv:2209.05169v1`) for
simple-pole rational generating series blocks `rationalBlock` on `TauCeti.WordSeries X R`:

- `rationalBlock_nil`, `rationalBlock_cons`, `rationalBlock_append_singleton`, and
  `rationalBlock_mul_X_mul_rationalBlock`: structural unfolding, right-appending, and block
  concatenation identities for
  $(1 - b_0 x_0)^{-1} x_{i_1} (1 - b_1 x_0)^{-1} \cdots x_{i_p} (1 - b_p x_0)^{-1}$
  (Section 4 Eq. 32 `\label{eq:gen_fact2}` and Section 4.1 Eq. 33 `\label{eq:term1}`).
- `resolvent_mul_X`, `resolventPowBlocks`, `resolvent_pow_succ_eq_sum_rationalBlock`,
  `factoredPowerBlocks`, and `factoredPowerBlock_eq_sum_rationalBlock`: computable Eq. (30) to
  Eq. (32) reduction via repeated application of Eq. (31) (`\label{eq:red_exp}`), expressing any
  multiple-pole factored block as a finite $R$-linear combination of simple-pole `rationalBlock`s.
- `rationalBlock_zero_shuffle_zero`: the base case
  $(1 - b x_0)^{-1} \shuffle (1 - d x_0)^{-1} = (1 - (b + d) x_0)^{-1}$ (Section 4.1, line 603).
- `rationalBlock_shuffle_zero` and `zero_shuffle_rationalBlock`: the boundary cases $q = 0$ and
  $p = 0$ of Fliess's shuffle recursion.
- `rationalBlock_shuffle_rec`: Fliess's recursive shuffle formula
  $g_1^p \shuffle g_2^q = \bigl[(g_1^p \shuffle g_2^{q-1}) x_{j_q} +
  (g_1^{p-1} \shuffle g_2^q) x_{i_p}\bigr] (1 - (b_p + d_q) x_0)^{-1}$
  (Section 4.1, Eq. 37 `\label{eq:shuff_rec}`).
- `erratum_eq37_left_vs_right` and `erratum_eq37_left_vs_right_pos`: boundary ($p = 1, q = 0$)
  and strictly positive ($p = 1, q = 1$) counterexamples in $\mathbb{Q}\langle\langle x_0, x_1
  \rangle\rangle$ showing why $(1 - (b_p + d_q) x_0)^{-1}$ must multiply on the right rather than
  on the left in Eq. 37.
-/

@[expose] public section

namespace Papers.arxiv_2209_05169

open scoped BigOperators
open scoped TauCeti.WordSeries
open scoped Papers.arxiv_2209_05169

section RationalBlocks

variable {R X : Type*}

/-! ### 1. Structural Identities for `rationalBlock` -/

/-- Empty letter-pole list reduces `rationalBlock` to the initial resolvent `(1 - b₀ x₀)⁻¹`. -/
@[simp] theorem rationalBlock_nil [Ring R] (x₀ : X) (b₀ : R) :
    rationalBlock x₀ b₀ [] = resolvent b₀ x₀ :=
  rationalBlock_def_nil x₀ b₀

/-- Prepending a `(letter, pole)` pair to `rationalBlock`. -/
@[simp] theorem rationalBlock_cons [Ring R] (x₀ : X) (b₀ : R) (xᵢ : X) (b : R)
    (rest : List (X × R)) :
    rationalBlock x₀ b₀ ((xᵢ, b) :: rest) =
      resolvent b₀ x₀ * TauCeti.WordSeries.X xᵢ * rationalBlock x₀ b rest :=
  rationalBlock_def_cons x₀ b₀ xᵢ b rest

/-- Appending a trailing `(xₚ, bₚ)` pair multiplies `rationalBlock` on the right by
`X xₚ * resolvent bₚ x₀` (Section 4.1, Eq. 33). -/
theorem rationalBlock_append_singleton [Ring R] (x₀ : X) (b₀ : R)
    (pairs : List (X × R)) (xₚ : X) (bₚ : R) :
    rationalBlock x₀ b₀ (pairs ++ [(xₚ, bₚ)]) =
      rationalBlock x₀ b₀ pairs * TauCeti.WordSeries.X xₚ * resolvent bₚ x₀ := by
  induction pairs generalizing b₀ with
  | nil => simp [mul_assoc]
  | cons p rest ih =>
    rcases p with ⟨xᵢ, bᵢ⟩
    simp only [List.cons_append, rationalBlock_cons, ih, mul_assoc]

/-- Concatenating two `rationalBlock`s separated by a letter `X xᵢ` merges their letter-pole
lists: `rationalBlock x₀ b₀ pairs₁ * X xᵢ * rationalBlock x₀ d₀ pairs₂ =
rationalBlock x₀ b₀ (pairs₁ ++ (xᵢ, d₀) :: pairs₂)`. -/
theorem rationalBlock_mul_X_mul_rationalBlock [Ring R] (x₀ : X) (b₀ d₀ : R)
    (pairs₁ : List (X × R)) (xᵢ : X) (pairs₂ : List (X × R)) :
    rationalBlock x₀ b₀ pairs₁ * TauCeti.WordSeries.X xᵢ * rationalBlock x₀ d₀ pairs₂ =
      rationalBlock x₀ b₀ (pairs₁ ++ (xᵢ, d₀) :: pairs₂) := by
  induction pairs₁ generalizing b₀ with
  | nil => simp [rationalBlock_nil, rationalBlock_cons]
  | cons p rest ih =>
    rcases p with ⟨xₖ, bₖ⟩
    simp only [List.cons_append, rationalBlock_cons, mul_assoc] at ih ⊢
    rw [ih]

/-! ### 1b. Reduction of Multiple-Pole Factored Blocks (Eq. 30 → Eq. 32 via Eq. 31) -/

private lemma X_mul_smul_ws [Ring R] (x : X) (a : R) (f : TauCeti.WordSeries X R) :
    TauCeti.WordSeries.X x * (a • f) = a • (TauCeti.WordSeries.X x * f) := by
  classical
  ext w
  simp only [TauCeti.WordSeries.coeff_mul, TauCeti.WordSeries.coeff_smul,
    TauCeti.WordSeries.coeff_X, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs <;> simp

private lemma smul_mul_assoc_ws [Ring R] (a : R) (f g : TauCeti.WordSeries X R) :
    (a • f) * g = a • (f * g) := by
  ext w; simp [TauCeti.WordSeries.coeff_mul, TauCeti.WordSeries.coeff_smul, Finset.mul_sum,
    mul_assoc]

private lemma resolvent_mul_smul_of_commute [Ring R] {a c : R} (hc : Commute a c) (x₀ : X)
    (f : TauCeti.WordSeries X R) : resolvent a x₀ * (c • f) = c • (resolvent a x₀ * f) := by
  classical
  ext w
  simp only [TauCeti.WordSeries.coeff_mul, TauCeti.WordSeries.coeff_smul, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [resolvent_coeff]
  split_ifs; · rw [← mul_assoc, (hc.pow_left _).eq, mul_assoc]
  · simp

/-- Commutativity of the resolvent $(1 - a x_0)^{-1}$ with $x_0$ over any ring `R`. -/
theorem resolvent_mul_X [Ring R] (a : R) (x₀ : X) :
    resolvent a x₀ * (TauCeti.WordSeries.X x₀ : TauCeti.WordSeries X R) =
      TauCeti.WordSeries.X x₀ * resolvent a x₀ := by
  have ha : (1 - a • (TauCeti.WordSeries.X x₀ : TauCeti.WordSeries X R)) *
      TauCeti.WordSeries.X x₀ = TauCeti.WordSeries.X x₀ * (1 - a • TauCeti.WordSeries.X x₀) := by
    rw [sub_mul, one_mul, mul_sub, mul_one, smul_mul_assoc_ws, X_mul_smul_ws]
  have h1 : (1 - a • (TauCeti.WordSeries.X x₀ : TauCeti.WordSeries X R)) *
      (TauCeti.WordSeries.X x₀ * resolvent a x₀) = TauCeti.WordSeries.X x₀ := by
    rw [← mul_assoc, ha, mul_assoc, one_sub_mul_resolvent, mul_one]
  conv_lhs => rw [← h1]
  rw [← mul_assoc, resolvent_mul_one_sub, one_mul]

/-- Computable multiple-pole reduction for `(resolvent a x₀) ^ (m + 1)` into `(coeff, tail)`
pairs representing simple-pole `rationalBlock`s via repeated application of Eq. 31
(`\label{eq:red_exp}`). -/
def resolventPowBlocks [Ring R] (a : R) (x₀ : X) : ℕ → List (R × List (X × R))
  | 0 => [(1, [])]
  | m + 1 => (resolventPowBlocks a x₀ m).flatMap fun p ↦ [p, (a * p.1, (x₀, a) :: p.2)]

@[simp] theorem resolventPowBlocks_zero [Ring R] (a : R) (x₀ : X) :
    resolventPowBlocks a x₀ 0 = [(1, [])] := rfl

@[simp] theorem resolventPowBlocks_succ [Ring R] (a : R) (x₀ : X) (m : ℕ) :
    resolventPowBlocks a x₀ (m + 1) =
      (resolventPowBlocks a x₀ m).flatMap fun p ↦ [p, (a * p.1, (x₀, a) :: p.2)] := rfl

private lemma resolventPowBlocks_commute [Ring R] (a : R) (x₀ : X) :
    ∀ (m : ℕ) {p : R × List (X × R)}, p ∈ resolventPowBlocks a x₀ m → Commute a p.1
  | 0, _, hp => by
    simp only [resolventPowBlocks_zero,
      List.mem_singleton] at hp; rw [hp]; exact Commute.one_right a
  | m + 1, p, hp => by
    simp only [resolventPowBlocks_succ, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with ⟨q, hq, rfl | rfl⟩
    · exact resolventPowBlocks_commute a x₀ m hq
    · exact Commute.mul_right (Commute.refl a) (resolventPowBlocks_commute a x₀ m hq)

private lemma list_sum_flatMap_pair {α M : Type*} [AddCommMonoid M] (l : List α) (f g : α → M) :
    (l.flatMap fun p ↦ [f p, g p]).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.sum_cons,
      List.map_cons, ih]; abel

/-- Repeated application of Eq. (31) (`\label{eq:red_exp}`) reduces `(resolvent a x₀) ^ (m + 1)`
to an explicit $R$-linear combination of simple-pole `rationalBlock`s whose poles are all `a` and
whose intermediate letters are all `x₀`. -/
theorem resolvent_pow_succ_eq_sum_rationalBlock [Ring R] (a : R) (x₀ : X) (m : ℕ) :
    (resolvent a x₀) ^ (m + 1) =
      ((resolventPowBlocks a x₀ m).map fun p ↦ p.1 • rationalBlock x₀ a p.2).sum := by
  induction m with
  | zero => simp [resolventPowBlocks_zero, pow_one, rationalBlock_nil]
  | succ m ih =>
    have hstep : (resolvent a x₀) ^ (m + 2) = (resolvent a x₀) ^ (m + 1) +
        a • (resolvent a x₀ * TauCeti.WordSeries.X x₀ * (resolvent a x₀) ^ (m + 1)) := by
      have h := resolvent_pow_succ_eq a x₀ (m + 1)
      have hpow : resolvent a x₀ * (resolvent a x₀) ^ (m + 1) = (resolvent a x₀) ^ (m + 2) :=
        (pow_succ' (resolvent a x₀) (m + 1)).symm
      rw [show m + 1 + 1 = m + 2 from rfl, pow_succ' (resolvent a x₀) (m + 1),
        ← mul_assoc (TauCeti.WordSeries.X x₀), ← resolvent_mul_X a x₀,
        mul_assoc (resolvent a x₀), hpow, ← mul_assoc (resolvent a x₀)] at h
      exact h
    rw [hstep, ih]; simp only [resolventPowBlocks_succ, List.map_flatMap, List.map_cons,
      List.map_nil]
    rw [list_sum_flatMap_pair]; congr 1
    have hmul_sum : ∀ l : List (R × List (X × R)), (∀ p ∈ l, Commute a p.1) →
        a • (resolvent a x₀ * TauCeti.WordSeries.X x₀ *
          (l.map fun p ↦ p.1 • rationalBlock x₀ a p.2).sum) =
          (l.map fun p ↦ (a * p.1) • rationalBlock x₀ a ((x₀, a) :: p.2)).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons q rest ih_l =>
        have hq := hl q List.mem_cons_self
        have hrest := ih_l fun p hp ↦ hl p (List.mem_cons_of_mem q hp)
        simp only [List.map_cons, List.sum_cons, mul_add, smul_add, hrest]; congr 1
        rw [mul_assoc (resolvent a x₀), X_mul_smul_ws, resolvent_mul_smul_of_commute hq,
          smul_smul, ← mul_assoc (resolvent a x₀), rationalBlock_cons]
    exact hmul_sum (resolventPowBlocks a x₀ m) fun _ hp ↦ resolventPowBlocks_commute a x₀ m hp

/-- Computable expansion of the Eq. (30) multiple-pole block
`(resolvent a₀ x₀) ^ (m₀ + 1) * ∏_{(xᵢ, aᵢ, mᵢ)} (X xᵢ * (resolvent aᵢ x₀) ^ (mᵢ + 1))`
into `(coeff, letterPoleTail)` pairs representing simple-pole `rationalBlock`s of the form
Eq. (32) with initial pole `a₀`. -/
def factoredPowerBlocks [Ring R] (x₀ : X) (a₀ : R) (m₀ : ℕ) :
    List (X × R × ℕ) → List (R × List (X × R))
  | [] => resolventPowBlocks a₀ x₀ m₀
  | (xᵢ, aᵢ, mᵢ) :: tail =>
      (resolventPowBlocks a₀ x₀ m₀).flatMap fun p ↦
        (factoredPowerBlocks x₀ aᵢ mᵢ tail).map fun q ↦ (p.1 * q.1, p.2 ++ (xᵢ, aᵢ) :: q.2)

@[simp] theorem factoredPowerBlocks_nil [Ring R] (x₀ : X) (a₀ : R) (m₀ : ℕ) :
    factoredPowerBlocks x₀ a₀ m₀ [] = resolventPowBlocks a₀ x₀ m₀ := rfl

@[simp] theorem factoredPowerBlocks_cons [Ring R] (x₀ : X) (a₀ : R) (m₀ : ℕ)
    (xᵢ : X) (aᵢ : R) (mᵢ : ℕ) (tail : List (X × R × ℕ)) :
    factoredPowerBlocks x₀ a₀ m₀ ((xᵢ, aᵢ, mᵢ) :: tail) =
      (resolventPowBlocks a₀ x₀ m₀).flatMap fun p ↦
        (factoredPowerBlocks x₀ aᵢ mᵢ tail).map fun q ↦ (p.1 * q.1, p.2 ++ (xᵢ, aᵢ) :: q.2) := rfl

private lemma list_sum_map_mul_X_mul [CommRing R] (x₀ : X) (a₀ aᵢ : R) (xᵢ : X)
    (l₁ l₂ : List (R × List (X × R))) :
    (l₁.map fun p ↦ p.1 • rationalBlock x₀ a₀ p.2).sum * TauCeti.WordSeries.X xᵢ *
        (l₂.map fun q ↦ q.1 • rationalBlock x₀ aᵢ q.2).sum =
      ((l₁.flatMap fun p ↦ l₂.map fun q ↦ (p.1 * q.1, p.2 ++ (xᵢ, aᵢ) :: q.2)).map
        fun t ↦ t.1 • rationalBlock x₀ a₀ t.2).sum := by
  induction l₁ with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append,
      add_mul, ih]; congr 1; clear ih
    induction l₂ with
    | nil => simp
    | cons q rest₂ ih₂ =>
      simp only [List.map_cons, List.sum_cons, mul_add, ih₂]; congr 1
      rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
        rationalBlock_mul_X_mul_rationalBlock]

/-- Full Eq. (30) → Eq. (32) reduction theorem (`\label{eq:gen_fact}` to `\label{eq:gen_fact2}`):
any product of multiple-pole resolvents separated by letters $x_{i_k}$,
$$(1 - a_0 x_0)^{-(m_0+1)} \prod_{k=1}^p x_{i_k} (1 - a_k x_0)^{-(m_k+1)},$$
equals an explicit finite $R$-linear combination of simple-pole `rationalBlock`s with initial pole
`a₀`. -/
theorem factoredPowerBlock_eq_sum_rationalBlock [CommRing R] (x₀ : X) :
    ∀ (tail : List (X × R × ℕ)) (a₀ : R) (m₀ : ℕ),
      (resolvent a₀ x₀) ^ (m₀ + 1) *
          (tail.map fun t ↦ TauCeti.WordSeries.X t.1 * (resolvent t.2.1 x₀) ^ (t.2.2 + 1)).prod =
        ((factoredPowerBlocks x₀ a₀ m₀ tail).map fun p ↦ p.1 • rationalBlock x₀ a₀ p.2).sum
  | [], a₀, m₀ => by simp [resolvent_pow_succ_eq_sum_rationalBlock]
  | (xᵢ, aᵢ, mᵢ) :: tail, a₀, m₀ => by
    have ih := factoredPowerBlock_eq_sum_rationalBlock x₀ tail aᵢ mᵢ
    simp only [List.map_cons, List.prod_cons, factoredPowerBlocks_cons]
    have hmul : (resolvent a₀ x₀) ^ (m₀ + 1) * (TauCeti.WordSeries.X xᵢ *
          (resolvent aᵢ x₀) ^ (mᵢ + 1) * (tail.map fun t ↦ TauCeti.WordSeries.X t.1 *
            (resolvent t.2.1 x₀) ^ (t.2.2 + 1)).prod) =
        (resolvent a₀ x₀) ^ (m₀ + 1) * TauCeti.WordSeries.X xᵢ * ((resolvent aᵢ x₀) ^ (mᵢ + 1) *
          (tail.map fun t ↦ TauCeti.WordSeries.X t.1 *
            (resolvent t.2.1 x₀) ^ (t.2.2 + 1)).prod) := by simp only [mul_assoc]
    rw [hmul, resolvent_pow_succ_eq_sum_rationalBlock, ih]
    exact list_sum_map_mul_X_mul x₀ a₀ aᵢ xᵢ _ _

/-! ### 2. Private Right-Expansion and Resolvent-Cancellation Helpers -/

private lemma resolvent_eq_one_add [CommRing R] (a : R) (x₀ : X) :
    resolvent a x₀ = 1 + a • (resolvent a x₀ * TauCeti.WordSeries.X x₀) := by
  have h := resolvent_mul_one_sub a x₀; rw [mul_sub, mul_one, mul_smul_comm] at h
  exact sub_eq_iff_eq_add.mp h

private lemma mul_resolvent_of_eq_add [CommRing R] (f h : TauCeti.WordSeries X R)
    (a : R) (x₀ : X) (heq : f = h + a • (f * TauCeti.WordSeries.X x₀)) : f =
      h * resolvent a x₀ := by
  have hsub : f * (1 - a • TauCeti.WordSeries.X x₀) = h := by
    rw [mul_sub, mul_one, mul_smul_comm]; exact sub_eq_of_eq_add heq
  rw [← mul_one f, ← one_sub_mul_resolvent a x₀, ← mul_assoc, hsub]

private lemma rationalBlock_append_eq_add [CommRing R] (x₀ : X) (b₀ : R)
    (pairs : List (X × R)) (xₚ : X) (bₚ : R) :
    rationalBlock x₀ b₀ (pairs ++ [(xₚ, bₚ)]) =
      rationalBlock x₀ b₀ pairs * TauCeti.WordSeries.X xₚ +
        bₚ • (rationalBlock x₀ b₀ (pairs ++ [(xₚ, bₚ)]) * TauCeti.WordSeries.X x₀) := by
  set gPrev := rationalBlock x₀ b₀ pairs; set g := rationalBlock x₀ b₀ (pairs ++ [(xₚ, bₚ)])
  have hg : g = gPrev * TauCeti.WordSeries.X xₚ * resolvent bₚ x₀ :=
    rationalBlock_append_singleton x₀ b₀ pairs xₚ bₚ
  conv_lhs => rw [hg, resolvent_eq_one_add bₚ x₀]
  rw [mul_add, mul_one, mul_smul_comm, ← mul_assoc (gPrev * TauCeti.WordSeries.X xₚ), ← hg]

/-! ### 3. Base Case and Boundary Cases of Fliess's Shuffle Recursion -/

/-- Base case of Fliess's rational block shuffle recursion (Section 4.1, line 603):
$(1 - b x_0)^{-1} \shuffle (1 - d x_0)^{-1} = (1 - (b + d) x_0)^{-1}$. -/
theorem rationalBlock_zero_shuffle_zero [CommRing R] (x₀ : X) (b d : R) :
    resolvent b x₀ ⧢ resolvent d x₀ = resolvent (b + d) x₀ := by
  set f := resolvent b x₀; set g := resolvent d x₀
  have hf : 1 + b • (f * TauCeti.WordSeries.X x₀) = f := (resolvent_eq_one_add b x₀).symm
  have hg : 1 + d • (g * TauCeti.WordSeries.X x₀) = g := (resolvent_eq_one_add d x₀).symm
  refine (mul_resolvent_of_eq_add (f ⧢ g) 1 (b + d) x₀ ?_).trans (one_mul _)
  conv_lhs => rw [← hf, ← hg]
  simp only [TauCeti.WordSeries.add_shuffleMul, TauCeti.WordSeries.shuffleMul_add,
    TauCeti.WordSeries.smul_shuffleMul, TauCeti.WordSeries.shuffleMul_smul,
    TauCeti.WordSeries.one_shuffleMul, TauCeti.WordSeries.shuffleMul_one, mul_of_shuffleMul_mul_of]
  have hb : b • (f * TauCeti.WordSeries.X x₀) +
      b • (d • ((f ⧢ (g * TauCeti.WordSeries.X x₀)) * TauCeti.WordSeries.X x₀)) =
      b • ((f ⧢ g) * TauCeti.WordSeries.X x₀) := by
    have h1 : f * TauCeti.WordSeries.X x₀ = (f ⧢ 1) * TauCeti.WordSeries.X x₀ := by
      rw [TauCeti.WordSeries.shuffleMul_one]
    rw [h1, ← smul_add, ← smul_mul_assoc, ← add_mul, ← TauCeti.WordSeries.shuffleMul_smul,
      ← TauCeti.WordSeries.shuffleMul_add, hg]
  have hd : d • (g * TauCeti.WordSeries.X x₀) +
      b • (d • (((f * TauCeti.WordSeries.X x₀) ⧢ g) * TauCeti.WordSeries.X x₀)) =
      d • ((f ⧢ g) * TauCeti.WordSeries.X x₀) := by
    have h1 : g * TauCeti.WordSeries.X x₀ = (1 ⧢ g) * TauCeti.WordSeries.X x₀ := by
      rw [TauCeti.WordSeries.one_shuffleMul]
    rw [h1, smul_smul b d, mul_comm b d, ← smul_smul d b, ← smul_add, ← smul_mul_assoc,
      ← add_mul, ← TauCeti.WordSeries.smul_shuffleMul, ← TauCeti.WordSeries.add_shuffleMul, hf]
  rw [add_smul, ← hb, ← hd]; simp only [smul_add, smul_smul, mul_comm d b]; abel

/-- Boundary case $q = 0$ of Fliess's shuffle recursion:
$g_1^p \shuffle (1 - d_0 x_0)^{-1} = \bigl[(g_1^{p-1} \shuffle (1 - d_0 x_0)^{-1}) x_{i_p}\bigr]
(1 - (b_p + d_0) x_0)^{-1}$. -/
theorem rationalBlock_shuffle_zero [CommRing R] (x₀ : X) (b₀ d₀ : R)
    (pairs : List (X × R)) (xᵢ : X) (bₚ : R) :
    rationalBlock x₀ b₀ (pairs ++ [(xᵢ, bₚ)]) ⧢ resolvent d₀ x₀ =
      ((rationalBlock x₀ b₀ pairs ⧢ resolvent d₀ x₀) * TauCeti.WordSeries.X xᵢ) *
        resolvent (bₚ + d₀) x₀ := by
  set g₁Prev := rationalBlock x₀ b₀ pairs; set g₁ := rationalBlock x₀ b₀ (pairs ++ [(xᵢ, bₚ)])
  set g₂ := resolvent d₀ x₀
  have h1 : g₁Prev * TauCeti.WordSeries.X xᵢ + bₚ • (g₁ * TauCeti.WordSeries.X x₀) = g₁ :=
    (rationalBlock_append_eq_add x₀ b₀ pairs xᵢ bₚ).symm
  have h2 : 1 + d₀ • (g₂ * TauCeti.WordSeries.X x₀) = g₂ := (resolvent_eq_one_add d₀ x₀).symm
  refine mul_resolvent_of_eq_add (g₁ ⧢ g₂) _ (bₚ + d₀) x₀ ?_
  conv_lhs => rw [← h1, ← h2]
  simp only [TauCeti.WordSeries.add_shuffleMul, TauCeti.WordSeries.shuffleMul_add,
    TauCeti.WordSeries.smul_shuffleMul, TauCeti.WordSeries.shuffleMul_smul,
    TauCeti.WordSeries.shuffleMul_one, mul_of_shuffleMul_mul_of]
  have hxi : g₁Prev * TauCeti.WordSeries.X xᵢ +
      d₀ • ((g₁Prev ⧢ (g₂ * TauCeti.WordSeries.X x₀)) * TauCeti.WordSeries.X xᵢ) =
      (g₁Prev ⧢ g₂) * TauCeti.WordSeries.X xᵢ := by
    have h1' : g₁Prev * TauCeti.WordSeries.X xᵢ = (g₁Prev ⧢ 1) * TauCeti.WordSeries.X xᵢ := by
      rw [TauCeti.WordSeries.shuffleMul_one]
    rw [h1', ← smul_mul_assoc, ← add_mul, ← TauCeti.WordSeries.shuffleMul_smul,
      ← TauCeti.WordSeries.shuffleMul_add, h2]
  have hbp : bₚ • (g₁ * TauCeti.WordSeries.X x₀) +
      bₚ • (d₀ • ((g₁ ⧢ (g₂ * TauCeti.WordSeries.X x₀)) * TauCeti.WordSeries.X x₀)) =
      bₚ • ((g₁ ⧢ g₂) * TauCeti.WordSeries.X x₀) := by
    have h1' : g₁ * TauCeti.WordSeries.X x₀ = (g₁ ⧢ 1) * TauCeti.WordSeries.X x₀ := by
      rw [TauCeti.WordSeries.shuffleMul_one]
    rw [h1', ← smul_add, ← smul_mul_assoc, ← add_mul, ← TauCeti.WordSeries.shuffleMul_smul,
      ← TauCeti.WordSeries.shuffleMul_add, h2]
  have hd0 : d₀ • (((g₁Prev * TauCeti.WordSeries.X xᵢ) ⧢ g₂) * TauCeti.WordSeries.X x₀) +
      bₚ • (d₀ • (((g₁ * TauCeti.WordSeries.X x₀) ⧢ g₂) * TauCeti.WordSeries.X x₀)) =
      d₀ • ((g₁ ⧢ g₂) * TauCeti.WordSeries.X x₀) := by
    rw [smul_smul bₚ d₀, mul_comm bₚ d₀, ← smul_smul d₀ bₚ, ← smul_add, ← smul_mul_assoc,
      ← add_mul, ← TauCeti.WordSeries.smul_shuffleMul, ← TauCeti.WordSeries.add_shuffleMul, h1]
  rw [add_smul, ← hxi, ← hbp, ← hd0]; simp only [smul_add, smul_smul, mul_comm d₀ bₚ]; abel

/-- Boundary case $p = 0$ of Fliess's shuffle recursion:
$(1 - b_0 x_0)^{-1} \shuffle g_2^q = \bigl[((1 - b_0 x_0)^{-1} \shuffle g_2^{q-1}) x_{j_q}\bigr]
(1 - (b_0 + d_q) x_0)^{-1}$. -/
theorem zero_shuffle_rationalBlock [CommRing R] (x₀ : X) (b₀ d₀ : R)
    (pairs : List (X × R)) (xⱼ : X) (d_q : R) :
    resolvent b₀ x₀ ⧢ rationalBlock x₀ d₀ (pairs ++ [(xⱼ, d_q)]) =
      ((resolvent b₀ x₀ ⧢ rationalBlock x₀ d₀ pairs) * TauCeti.WordSeries.X xⱼ) *
        resolvent (b₀ + d_q) x₀ := by
  rw [TauCeti.WordSeries.shuffleMul_comm, rationalBlock_shuffle_zero,
    TauCeti.WordSeries.shuffleMul_comm, add_comm d_q b₀]

/-! ### 4. General Step of Fliess's Shuffle Recursion (Eq. 37) and Left-vs-Right Erratum -/

/-- Fliess's recursive shuffle product formula for rational generating series blocks
(Section 4.1, Eq. 37 `\label{eq:shuff_rec}`, with the right-multiplied denominator
$(1 - (b_p + d_q) x_0)^{-1}$):
$g_1^p \shuffle g_2^q =
\bigl[(g_1^p \shuffle g_2^{q-1}) x_{j_q} + (g_1^{p-1} \shuffle g_2^q) x_{i_p}\bigr]
(1 - (b_p + d_q) x_0)^{-1}$. -/
theorem rationalBlock_shuffle_rec [CommRing R] (x₀ : X) (b₀ d₀ : R)
    (pairs₁ : List (X × R)) (xᵢ : X) (bₚ : R) (pairs₂ : List (X × R)) (xⱼ : X) (d_q : R) :
    let g₁Prev := rationalBlock x₀ b₀ pairs₁
    let g₂Prev := rationalBlock x₀ d₀ pairs₂
    let g₁ := rationalBlock x₀ b₀ (pairs₁ ++ [(xᵢ, bₚ)])
    let g₂ := rationalBlock x₀ d₀ (pairs₂ ++ [(xⱼ, d_q)])
    (g₁ ⧢ g₂) = ((g₁ ⧢ g₂Prev) * TauCeti.WordSeries.X xⱼ +
      (g₁Prev ⧢ g₂) * TauCeti.WordSeries.X xᵢ) * resolvent (bₚ + d_q) x₀ := by
  dsimp only
  set g₁Prev := rationalBlock x₀ b₀ pairs₁; set g₂Prev := rationalBlock x₀ d₀ pairs₂
  set g₁ := rationalBlock x₀ b₀ (pairs₁ ++ [(xᵢ, bₚ)])
  set g₂ := rationalBlock x₀ d₀ (pairs₂ ++ [(xⱼ, d_q)])
  have h1 : g₁Prev * TauCeti.WordSeries.X xᵢ + bₚ • (g₁ * TauCeti.WordSeries.X x₀) = g₁ :=
    (rationalBlock_append_eq_add x₀ b₀ pairs₁ xᵢ bₚ).symm
  have h2 : g₂Prev * TauCeti.WordSeries.X xⱼ + d_q • (g₂ * TauCeti.WordSeries.X x₀) = g₂ :=
    (rationalBlock_append_eq_add x₀ d₀ pairs₂ xⱼ d_q).symm
  refine mul_resolvent_of_eq_add (g₁ ⧢ g₂) _ (bₚ + d_q) x₀ ?_
  conv_lhs => rw [← h1, ← h2]
  simp only [TauCeti.WordSeries.add_shuffleMul, TauCeti.WordSeries.shuffleMul_add,
    TauCeti.WordSeries.smul_shuffleMul, TauCeti.WordSeries.shuffleMul_smul,
    mul_of_shuffleMul_mul_of]
  have ht1 : ((g₁Prev * TauCeti.WordSeries.X xᵢ) ⧢ g₂Prev) * TauCeti.WordSeries.X xⱼ +
      bₚ • (((g₁ * TauCeti.WordSeries.X x₀) ⧢ g₂Prev) * TauCeti.WordSeries.X xⱼ) =
      (g₁ ⧢ g₂Prev) * TauCeti.WordSeries.X xⱼ := by
    rw [← smul_mul_assoc, ← add_mul, ← TauCeti.WordSeries.smul_shuffleMul,
      ← TauCeti.WordSeries.add_shuffleMul, h1]
  have ht2 : (g₁Prev ⧢ (g₂Prev * TauCeti.WordSeries.X xⱼ)) * TauCeti.WordSeries.X xᵢ +
      d_q • ((g₁Prev ⧢ (g₂ * TauCeti.WordSeries.X x₀)) * TauCeti.WordSeries.X xᵢ) =
      (g₁Prev ⧢ g₂) * TauCeti.WordSeries.X xᵢ := by
    rw [← smul_mul_assoc, ← add_mul, ← TauCeti.WordSeries.shuffleMul_smul,
      ← TauCeti.WordSeries.shuffleMul_add, h2]
  have hbp : bₚ • ((g₁ ⧢ (g₂Prev * TauCeti.WordSeries.X xⱼ)) * TauCeti.WordSeries.X x₀) +
      bₚ • (d_q • ((g₁ ⧢ (g₂ * TauCeti.WordSeries.X x₀)) * TauCeti.WordSeries.X x₀)) =
      bₚ • ((g₁ ⧢ g₂) * TauCeti.WordSeries.X x₀) := by
    rw [← smul_add, ← smul_mul_assoc, ← add_mul, ← TauCeti.WordSeries.shuffleMul_smul,
      ← TauCeti.WordSeries.shuffleMul_add, h2]
  have hdq : d_q • (((g₁Prev * TauCeti.WordSeries.X xᵢ) ⧢ g₂) * TauCeti.WordSeries.X x₀) +
      bₚ • (d_q • (((g₁ * TauCeti.WordSeries.X x₀) ⧢ g₂) * TauCeti.WordSeries.X x₀)) =
      d_q • ((g₁ ⧢ g₂) * TauCeti.WordSeries.X x₀) := by
    rw [smul_smul bₚ d_q, mul_comm bₚ d_q, ← smul_smul d_q bₚ, ← smul_add, ← smul_mul_assoc,
      ← add_mul, ← TauCeti.WordSeries.smul_shuffleMul, ← TauCeti.WordSeries.add_shuffleMul, h1]
  rw [add_smul, ← ht1, ← ht2, ← hbp, ← hdq]; simp only [smul_add, smul_smul,
    mul_comm d_q bₚ]; abel

/-- Counterexample demonstrating that placing $(1 - (b_p + d_q) x_0)^{-1}$ on the left in
Eq. 37 (`\label{eq:shuff_rec}`) fails in the noncommutative power series ring
$\mathbb{Q}\langle\langle x_0, x_1 \rangle\rangle$: for $p = 1$, $q = 0$, $b_0 = 0$, $b_1 = 1$,
$i_1 = x_1$, and $d_0 = 0$, $g_1 = x_1 (1 - x_0)^{-1}$ and $g_2 = 1$, so
$g_1 \shuffle g_2 = x_1 (1 - x_0)^{-1}$ has coefficient $1$ on $x_1 x_0$ and $0$ on $x_0 x_1$,
whereas $(1 - x_0)^{-1} ((g_1 \shuffle 1) x_1) = (1 - x_0)^{-1} x_1$ has coefficient $1$ on
$x_0 x_1$ and $0$ on $x_1 x_0$. -/
theorem erratum_eq37_left_vs_right :
    let x₀ : MultipleZeta.HoffmanLetter := .x
    let x₁ : MultipleZeta.HoffmanLetter := .y
    let g₁ : TauCeti.WordSeries MultipleZeta.HoffmanLetter ℚ :=
      rationalBlock x₀ (0 : ℚ) [(x₁, 1)]
    let g₂ : TauCeti.WordSeries MultipleZeta.HoffmanLetter ℚ :=
      rationalBlock x₀ (0 : ℚ) []
    let rhsLeft : TauCeti.WordSeries MultipleZeta.HoffmanLetter ℚ :=
      resolvent (1 + 0 : ℚ) x₀ *
        (rationalBlock x₀ (0 : ℚ) [] * TauCeti.WordSeries.X x₁)
    let w₁₀ : FreeMonoid MultipleZeta.HoffmanLetter := FreeMonoid.of x₁ * FreeMonoid.of x₀
    let w₀₁ : FreeMonoid MultipleZeta.HoffmanLetter := FreeMonoid.of x₀ * FreeMonoid.of x₁
    TauCeti.WordSeries.coeff w₁₀ (g₁ ⧢ g₂) ≠ TauCeti.WordSeries.coeff w₁₀ rhsLeft ∧
      TauCeti.WordSeries.coeff w₀₁ (g₁ ⧢ g₂) ≠ TauCeti.WordSeries.coeff w₀₁ rhsLeft := by
  dsimp only; set x₀ : MultipleZeta.HoffmanLetter := .x; set x₁ : MultipleZeta.HoffmanLetter := .y
  have hg₂ : rationalBlock x₀ (0 : ℚ) [] = 1 := by rw [rationalBlock_nil, resolvent_zero]
  have hshuf : rationalBlock x₀ (0 : ℚ) [(x₁, 1)] ⧢ rationalBlock x₀ (0 : ℚ) [] =
      TauCeti.WordSeries.X x₁ * resolvent 1 x₀ := by
    rw [hg₂, TauCeti.WordSeries.shuffleMul_one, rationalBlock_cons, rationalBlock_nil,
      resolvent_zero, one_mul]
  have hrhs :
      resolvent (1 + 0 : ℚ) x₀ * (rationalBlock x₀ (0 : ℚ) [] * TauCeti.WordSeries.X x₁) =
        resolvent 1 x₀ * TauCeti.WordSeries.X x₁ := by rw [hg₂, one_mul, add_zero]
  rw [hshuf, hrhs]; refine ⟨?_, ?_⟩
  · have hL : TauCeti.WordSeries.coeff (FreeMonoid.of x₁ * FreeMonoid.of x₀)
        (TauCeti.WordSeries.X x₁ * resolvent (1 : ℚ) x₀) = 1 := by
      rw [coeff_X_mul, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append]
      simp [resolvent_coeff]
    have hR : TauCeti.WordSeries.coeff (FreeMonoid.of x₁ * FreeMonoid.of x₀)
        (resolvent (1 : ℚ) x₀ * TauCeti.WordSeries.X x₁) = 0 := by
      rw [coeff_mul_X, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
        List.reverse_cons]; simp [x₀, x₁]
    rw [hL, hR]; exact one_ne_zero
  · have hL : TauCeti.WordSeries.coeff (FreeMonoid.of x₀ * FreeMonoid.of x₁)
        (TauCeti.WordSeries.X x₁ * resolvent (1 : ℚ) x₀) = 0 := by
      rw [coeff_X_mul, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append]
      simp [x₀, x₁]
    have hR : TauCeti.WordSeries.coeff (FreeMonoid.of x₀ * FreeMonoid.of x₁)
        (resolvent (1 : ℚ) x₀ * TauCeti.WordSeries.X x₁) = 1 := by
      rw [coeff_mul_X, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
        List.reverse_cons]; simp [resolvent_coeff]
    rw [hL, hR]; exact zero_ne_one

/-- Strictly positive ($p = 1, q = 1$) counterexample showing that placing
$(1 - (b_1 + d_1) x_0)^{-1}$ on the left in Eq. 37 (`\label{eq:shuff_rec}`) fails in
$\mathbb{Q}\langle\langle x_0, x_1 \rangle\rangle$: with $b_0 = d_0 = 0$, $b_1 = 1$, $d_1 = 0$,
$i_1 = x_1$, and $j_1 = x_0$, we have $g_1 = x_1 (1 - x_0)^{-1}$ and $g_2 = x_0$, so
$g_1 \shuffle g_2 = (x_1 (1 - x_0)^{-1}) \shuffle x_0$ has coefficient $2$ on $x_1 x_0 x_0$,
whereas the left-multiplied expression
$(1 - x_0)^{-1} \bigl[(g_1 \shuffle 1) x_0 + (1 \shuffle g_2) x_1\bigr]$ has coefficient $1$ on
$x_1 x_0 x_0$. -/
theorem erratum_eq37_left_vs_right_pos :
    let x₀ : MultipleZeta.HoffmanLetter := .x
    let x₁ : MultipleZeta.HoffmanLetter := .y
    let g₁Prev : TauCeti.WordSeries MultipleZeta.HoffmanLetter ℚ :=
      rationalBlock x₀ (0 : ℚ) []
    let g₂Prev : TauCeti.WordSeries MultipleZeta.HoffmanLetter ℚ :=
      rationalBlock x₀ (0 : ℚ) []
    let g₁ : TauCeti.WordSeries MultipleZeta.HoffmanLetter ℚ :=
      rationalBlock x₀ (0 : ℚ) [(x₁, 1)]
    let g₂ : TauCeti.WordSeries MultipleZeta.HoffmanLetter ℚ :=
      rationalBlock x₀ (0 : ℚ) [(x₀, 0)]
    let rhsLeft : TauCeti.WordSeries MultipleZeta.HoffmanLetter ℚ :=
      resolvent (1 + 0 : ℚ) x₀ *
        ((g₁ ⧢ g₂Prev) * TauCeti.WordSeries.X x₀ +
          (g₁Prev ⧢ g₂) * TauCeti.WordSeries.X x₁)
    let w : FreeMonoid MultipleZeta.HoffmanLetter :=
      FreeMonoid.of x₁ * FreeMonoid.of x₀ * FreeMonoid.of x₀
    TauCeti.WordSeries.coeff w (g₁ ⧢ g₂) = 2 ∧
      TauCeti.WordSeries.coeff w rhsLeft = 1 ∧
      TauCeti.WordSeries.coeff w (g₁ ⧢ g₂) ≠ TauCeti.WordSeries.coeff w rhsLeft := by
  dsimp only; set x₀ : MultipleZeta.HoffmanLetter := .x; set x₁ : MultipleZeta.HoffmanLetter := .y
  set w : FreeMonoid MultipleZeta.HoffmanLetter :=
    FreeMonoid.of x₁ * FreeMonoid.of x₀ * FreeMonoid.of x₀
  have hxne : x₁ ≠ x₀ := by decide
  have hwlist : w.toList = [x₁, x₀, x₀] := by simp [w, FreeMonoid.toList_mul]
  have hprev : rationalBlock x₀ (0 : ℚ) [] = 1 := by rw [rationalBlock_nil, resolvent_zero]
  have hg₁ : rationalBlock x₀ (0 : ℚ) [(x₁, 1)] = TauCeti.WordSeries.X x₁ * resolvent 1 x₀ := by
    rw [rationalBlock_cons, rationalBlock_nil, resolvent_zero, one_mul]
  have hg₂ : rationalBlock x₀ (0 : ℚ) [(x₀, 0)] = TauCeti.WordSeries.X x₀ := by
    rw [rationalBlock_cons, rationalBlock_nil, resolvent_zero, one_mul, mul_one]
  have hres1 : (resolvent (1 : ℚ) x₀) = 1 + TauCeti.WordSeries.X x₀ * resolvent 1 x₀ := by
    simpa using resolvent_pow_succ_eq (1 : ℚ) x₀ 0
  let s : TauCeti.WordSeries MultipleZeta.HoffmanLetter ℚ :=
    resolvent 1 x₀ ⧢ TauCeti.WordSeries.X x₀
  have hs_eq : s = TauCeti.WordSeries.X x₀ + TauCeti.WordSeries.X x₀ * s +
      TauCeti.WordSeries.X x₀ * (TauCeti.WordSeries.X x₀ * resolvent 1 x₀) := by
    have h2 : (TauCeti.WordSeries.X x₀ * resolvent (1 : ℚ) x₀) ⧢ TauCeti.WordSeries.X x₀ =
        TauCeti.WordSeries.X x₀ * s +
          TauCeti.WordSeries.X x₀ * (TauCeti.WordSeries.X x₀ * resolvent 1 x₀) := by
      simpa only [mul_one, TauCeti.WordSeries.shuffleMul_one] using
        of_mul_shuffleMul_of_mul x₀ x₀ (resolvent (1 : ℚ) x₀) 1
    change resolvent 1 x₀ ⧢ TauCeti.WordSeries.X x₀ = _
    conv_lhs => rw [hres1, TauCeti.WordSeries.add_shuffleMul, TauCeti.WordSeries.one_shuffleMul, h2]
    rw [← add_assoc]
  have h1 : FreeMonoid.ofList ([] : List MultipleZeta.HoffmanLetter) = 1 := rfl
  have hof : FreeMonoid.ofList [x₀] = FreeMonoid.of x₀ := rfl
  have hof2 : FreeMonoid.ofList [x₀, x₀] = FreeMonoid.of x₀ * FreeMonoid.of x₀ :=
    FreeMonoid.toListEquiv.injective (by simp)
  have hs_one : TauCeti.WordSeries.coeff 1 s = 0 := by
    have hne : FreeMonoid.of x₀ ≠ (1 : FreeMonoid MultipleZeta.HoffmanLetter) := fun h ↦ by
      simpa using congrArg FreeMonoid.toList h
    rw [hs_eq, TauCeti.WordSeries.coeff_add, TauCeti.WordSeries.coeff_add,
      TauCeti.WordSeries.coeff_X, ite_eq_right hne.symm, coeff_X_mul, coeff_X_mul]; simp
  have hs_x₀ : TauCeti.WordSeries.coeff (FreeMonoid.of x₀) s = 1 := by
    rw [hs_eq, TauCeti.WordSeries.coeff_add, TauCeti.WordSeries.coeff_add,
      TauCeti.WordSeries.coeff_X, ite_eq_left rfl, coeff_X_mul, coeff_X_mul, FreeMonoid.toList_of]
    simp only [↓reduceIte]; rw [h1]
    change 1 + TauCeti.WordSeries.coeff 1 s +
      TauCeti.WordSeries.coeff 1 (TauCeti.WordSeries.X x₀ * resolvent 1 x₀) = 1
    rw [hs_one, coeff_X_mul]; simp
  have hs_x₀_sq : TauCeti.WordSeries.coeff (FreeMonoid.of x₀ * FreeMonoid.of x₀) s = 2 := by
    have hne2 : FreeMonoid.of x₀ * FreeMonoid.of x₀ ≠ FreeMonoid.of x₀ := fun h ↦ by
      simpa [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList h
    rw [hs_eq, TauCeti.WordSeries.coeff_add, TauCeti.WordSeries.coeff_add,
      TauCeti.WordSeries.coeff_X, ite_eq_right hne2, coeff_X_mul, coeff_X_mul,
      FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append]; simp only [↓reduceIte]
    change 0 + TauCeti.WordSeries.coeff (FreeMonoid.ofList [x₀]) s +
      TauCeti.WordSeries.coeff (FreeMonoid.ofList [x₀]) (TauCeti.WordSeries.X x₀ * resolvent 1 x₀) =
      2
    rw [hof, hs_x₀, coeff_X_mul, FreeMonoid.toList_of]; simp only [↓reduceIte]
    rw [h1, resolvent_coeff_one]; norm_num
  have hleft : TauCeti.WordSeries.coeff w
      (rationalBlock x₀ (0 : ℚ) [(x₁, 1)] ⧢ rationalBlock x₀ (0 : ℚ) [(x₀, 0)]) = 2 := by
    have hexp : (TauCeti.WordSeries.X x₁ * resolvent (1 : ℚ) x₀) ⧢ TauCeti.WordSeries.X x₀ =
        TauCeti.WordSeries.X x₁ * s +
          TauCeti.WordSeries.X x₀ * (TauCeti.WordSeries.X x₁ * resolvent 1 x₀) := by
      simpa only [mul_one, TauCeti.WordSeries.shuffleMul_one] using
        of_mul_shuffleMul_of_mul x₁ x₀ (resolvent (1 : ℚ) x₀) 1
    rw [hg₁, hg₂, hexp, TauCeti.WordSeries.coeff_add, coeff_X_mul, coeff_X_mul, hwlist]
    simp only [↓reduceIte]
    change TauCeti.WordSeries.coeff (FreeMonoid.ofList [x₀, x₀]) s +
      (if x₁ = x₀ then TauCeti.WordSeries.coeff (FreeMonoid.ofList [x₀, x₀])
        (TauCeti.WordSeries.X x₁ * resolvent 1 x₀) else 0) = 2
    rw [hof2, hs_x₀_sq, ite_eq_right hxne, add_zero]
  have hright : TauCeti.WordSeries.coeff w (resolvent (1 + 0 : ℚ) x₀ *
      ((rationalBlock x₀ (0 : ℚ) [(x₁, 1)] ⧢ rationalBlock x₀ (0 : ℚ) []) * TauCeti.WordSeries.X x₀
        + (rationalBlock x₀ (0 : ℚ) [] ⧢ rationalBlock x₀ (0 : ℚ) [(x₀, 0)]) *
          TauCeti.WordSeries.X x₁)) = 1 := by
    rw [hprev, hg₁, hg₂, TauCeti.WordSeries.shuffleMul_one, TauCeti.WordSeries.one_shuffleMul,
      add_zero, mul_assoc (TauCeti.WordSeries.X x₁), resolvent_mul_X]
    set body := TauCeti.WordSeries.X x₁ * (TauCeti.WordSeries.X x₀ * resolvent (1 : ℚ) x₀) +
      TauCeti.WordSeries.X x₀ * TauCeti.WordSeries.X x₁
    rw [hres1, add_mul, one_mul, mul_assoc, TauCeti.WordSeries.coeff_add]
    have htail : TauCeti.WordSeries.coeff w (TauCeti.WordSeries.X x₀ * (resolvent 1 x₀ * body)) =
        0 := by rw [coeff_X_mul, hwlist]; simp [hxne]
    rw [htail, add_zero]; dsimp only [body]
    rw [TauCeti.WordSeries.coeff_add, coeff_X_mul, coeff_X_mul, hwlist]; simp only [↓reduceIte]
    change TauCeti.WordSeries.coeff (FreeMonoid.ofList [x₀, x₀])
        (TauCeti.WordSeries.X x₀ * resolvent 1 x₀) +
      (if x₁ = x₀ then TauCeti.WordSeries.coeff (FreeMonoid.ofList [x₀, x₀])
        (TauCeti.WordSeries.X x₁) else 0) = 1
    rw [hof2, coeff_X_mul, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append]
    simp only [↓reduceIte]
    have hof1 : FreeMonoid.ofList [x₀] = (FreeMonoid.of x₀) ^ 1 := rfl
    rw [hof1, resolvent_coeff_of_pow, pow_one, ite_eq_right hxne, add_zero]
  refine ⟨hleft, hright, ?_⟩; rw [hleft, hright]; norm_num

end RationalBlocks

end Papers.arxiv_2209_05169
