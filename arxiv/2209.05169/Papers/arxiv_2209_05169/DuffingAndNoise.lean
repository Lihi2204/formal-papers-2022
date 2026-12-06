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

public import Papers.arxiv_2209_05169.PolyStiffnessSeries

/-!
# Asymmetric Duffing Generating Series and First Nonlinear Iterate

This module formalizes Section 4.2 (`\label{sec:gen_aduff}`, Eqs. 38–43 and the unnumbered array
display tables at `imac_21_TG_1.tex:659–693`) of Gowdridge, Dervilis, and Worden
(`arXiv:2209.05169v1`) and bridges it to the general Section 4 recursion in `PolyStiffnessSeries`:

- `duffingQuadDenom_factor`, `generatingArray_nil`, `generatingArray_cons`,
  `generatingArray_append`, `duffingLinearGen_eq`, `rationalBlockToArray`, and
  `rationalBlock_eq_generatingArray`: quadratic denominator factorization (Eq. 39, line 629),
  linear generating series $g_{\text{lin}}$ (Eq. 41, line 642), compact $2 \times p$ array form
  (`imac_21_TG_1.tex:659–662`), and conversion between `rationalBlock` and `generatingArray`.
- `duffingFirstNonlinearIter`, `duffingFirstNonlinearIter_from_shuffle`,
  `duffingFirstNonlinearIter_quad_from_shuffle`, and
  `duffingFirstNonlinearIter_eq_rationalBlocks`: derivation of all 7 quadratic and cubic terms of
  $g_1$ (`imac_21_TG_1.tex:677–693`) via Fliess's rational block shuffle recursion (Eq. 37
  `\label{eq:shuff_rec}`) and their `rationalBlock` representation.
- `duffing_polyStiffnessGenTerm_zero`, `duffing_polyStiffnessGenTerm_one`,
  `duffing_polyStiffnessGenSeries_solves_eq37`, and `note_eq38_missing_a`: specialization of
  Section 4 (`polyStiffnessGenTerm` / `polyStiffnessGenSeries`) to the asymmetric Duffing
  oscillator (Eqs. 38–43), plus an explicit witness for the missing damping factor $a$ in Eq. 38
  (`\label{eq:gen_saduff}`).
-/

public section

namespace Papers.arxiv_2209_05169

open scoped BigOperators
open scoped TauCeti.WordSeries
open scoped Papers.arxiv_2209_05169

/-! ### 1. Asymmetric Duffing generating series, array notation, and g₁ (Section 4.2, Eqs. 38–43) -/

section AsymmetricDuffingGen

variable {R X : Type*}

/-- Quadratic denominator factorization $(1 - a_1 x_0)(1 - a_2 x_0) = 1 + a x_0 + x_0^2$
(Section 4.2, Eq. 39, line 629) whenever $a_1 + a_2 = -a$ and $a_1 a_2 = 1$. -/
theorem duffingQuadDenom_factor [CommRing R] (x₀ : X) (a a₁ a₂ : R)
    (hsum : a₁ + a₂ = -a) (hprod : a₁ * a₂ = 1) :
    ((1 : TauCeti.WordSeries X R) -
          a₁ • (TauCeti.WordSeries.X x₀ : TauCeti.WordSeries X R)) *
        ((1 : TauCeti.WordSeries X R) -
          a₂ • (TauCeti.WordSeries.X x₀ : TauCeti.WordSeries X R)) =
      (1 : TauCeti.WordSeries X R) + a • TauCeti.WordSeries.X x₀ +
        (TauCeti.WordSeries.X x₀) ^ 2 := by
  simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_sub,
    smul_smul]
  rw [← sq (TauCeti.WordSeries.X x₀ : TauCeti.WordSeries X R), mul_comm a₂ a₁, hprod, one_smul]
  have hlin : -(a₁ • (TauCeti.WordSeries.X x₀ : TauCeti.WordSeries X R) +
        a₂ • (TauCeti.WordSeries.X x₀ : TauCeti.WordSeries X R)) =
      a • (TauCeti.WordSeries.X x₀ : TauCeti.WordSeries X R) := by
    rw [← add_smul, hsum, neg_smul, neg_neg]
  calc (1 : TauCeti.WordSeries X R) - a₁ • TauCeti.WordSeries.X x₀ -
        (a₂ • TauCeti.WordSeries.X x₀ - (TauCeti.WordSeries.X x₀) ^ 2)
    _ = 1 + -(a₁ • TauCeti.WordSeries.X x₀ + a₂ • TauCeti.WordSeries.X x₀) +
          (TauCeti.WordSeries.X x₀) ^ 2 := by abel
    _ = 1 + a • TauCeti.WordSeries.X x₀ + (TauCeti.WordSeries.X x₀) ^ 2 := by rw [hlin]

@[simp] theorem generatingArray_nil [Ring R] (x₀ : X) :
    generatingArray x₀ ([] : List (X × R)) = 1 :=
  generatingArray_def_nil x₀

@[simp] theorem generatingArray_cons [Ring R] (x₀ : X) (xᵢ : X) (c : R)
    (rest : List (X × R)) :
    generatingArray x₀ ((xᵢ, c) :: rest) =
      resolvent (-c) x₀ * TauCeti.WordSeries.X xᵢ * generatingArray x₀ rest :=
  generatingArray_def_cons x₀ xᵢ c rest

/-- Concatenation of $(2 \times p)$ generating-series arrays corresponds to product in
$R\langle\langle X \rangle\rangle$ (Section 4.2, `imac_21_TG_1.tex:659–662`). -/
theorem generatingArray_append [Ring R] (x₀ : X) (cols₁ cols₂ : List (X × R)) :
    generatingArray x₀ (cols₁ ++ cols₂) =
      generatingArray x₀ cols₁ * generatingArray x₀ cols₂ := by
  induction cols₁ with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨xᵢ, c⟩
    simp only [List.cons_append, generatingArray_cons, ih, mul_assoc]

/-- Explicit expansion of the asymmetric Duffing linear generating series
$g_{\text{lin}} = (1 - a_1 x_0)^{-1} x_0 (1 - a_2 x_0)^{-1} x_1$ (Section 4.2, Eq. 41, line 642). -/
theorem duffingLinearGen_eq [Ring R] (x₀ x₁ : X) (a₁ a₂ : R) :
    duffingLinearGen x₀ x₁ a₁ a₂ =
      resolvent a₁ x₀ * TauCeti.WordSeries.X x₀ *
        resolvent a₂ x₀ * TauCeti.WordSeries.X x₁ := by
  simp [duffingLinearGen_def, mul_assoc]

/-- Exact 7-term first nonlinear generating series iterate for the asymmetric Duffing oscillator
(Section 4.2, unnumbered display table at `imac_21_TG_1.tex:677–693`): the 2 quadratic
($\varepsilon_1$) terms with prefactors $-2\varepsilon_1, -4\varepsilon_1$ and the 5 cubic
($\varepsilon_2$) terms with prefactors
$-6\varepsilon_2, -12\varepsilon_2, -24\varepsilon_2, -12\varepsilon_2, -36\varepsilon_2$. -/
@[expose] noncomputable def duffingFirstNonlinearIter [CommRing R] (x₀ x₁ : X)
    (a₁ a₂ ε₁ ε₂ : R) : TauCeti.WordSeries X R :=
  (-2 * ε₁) • generatingArray x₀
      [(x₀, -a₁), (x₀, -a₂), (x₀, -2 * a₁), (x₁, -a₁ - a₂), (x₀, -a₁), (x₁, -a₂)] +
  (-4 * ε₁) • generatingArray x₀
      [(x₀, -a₁), (x₀, -a₂), (x₀, -2 * a₁), (x₀, -a₁ - a₂), (x₁, -2 * a₂), (x₁, -a₂)] +
  (-6 * ε₂) • generatingArray x₀
      [(x₀, -a₁), (x₀, -a₂), (x₀, -3 * a₁), (x₁, -2 * a₁ - a₂),
       (x₀, -2 * a₁), (x₁, -a₁ - a₂), (x₀, -a₁), (x₁, -a₂)] +
  (-12 * ε₂) • generatingArray x₀
      [(x₀, -a₁), (x₀, -a₂), (x₀, -3 * a₁), (x₁, -2 * a₁ - a₂),
       (x₀, -2 * a₁), (x₀, -a₁ - a₂), (x₁, -2 * a₂), (x₁, -a₂)] +
  (-24 * ε₂) • generatingArray x₀
      [(x₀, -a₁), (x₀, -a₂), (x₀, -3 * a₁), (x₀, -2 * a₁ - a₂),
       (x₁, -a₁ - 2 * a₂), (x₀, -a₁ - a₂), (x₁, -2 * a₂), (x₁, -a₂)] +
  (-12 * ε₂) • generatingArray x₀
      [(x₀, -a₁), (x₀, -a₂), (x₀, -3 * a₁), (x₀, -2 * a₁ - a₂),
       (x₁, -a₁ - 2 * a₂), (x₁, -a₁ - a₂), (x₀, -a₁), (x₁, -a₂)] +
  (-36 * ε₂) • generatingArray x₀
      [(x₀, -a₁), (x₀, -a₂), (x₀, -3 * a₁), (x₀, -2 * a₁ - a₂),
       (x₀, -a₁ - 2 * a₂), (x₁, -3 * a₂), (x₁, -2 * a₂), (x₁, -a₂)]

/-- Unfolding equation for `duffingFirstNonlinearIter` as the 7-term generating-array sum
(`imac_21_TG_1.tex:677–693`). -/
theorem duffingFirstNonlinearIter_def [CommRing R] (x₀ x₁ : X) (a₁ a₂ ε₁ ε₂ : R) :
    duffingFirstNonlinearIter x₀ x₁ a₁ a₂ ε₁ ε₂ =
      (-2 * ε₁) • generatingArray x₀
          [(x₀, -a₁), (x₀, -a₂), (x₀, -2 * a₁), (x₁, -a₁ - a₂), (x₀, -a₁), (x₁, -a₂)] +
      (-4 * ε₁) • generatingArray x₀
          [(x₀, -a₁), (x₀, -a₂), (x₀, -2 * a₁), (x₀, -a₁ - a₂), (x₁, -2 * a₂), (x₁, -a₂)] +
      (-6 * ε₂) • generatingArray x₀
          [(x₀, -a₁), (x₀, -a₂), (x₀, -3 * a₁), (x₁, -2 * a₁ - a₂),
           (x₀, -2 * a₁), (x₁, -a₁ - a₂), (x₀, -a₁), (x₁, -a₂)] +
      (-12 * ε₂) • generatingArray x₀
          [(x₀, -a₁), (x₀, -a₂), (x₀, -3 * a₁), (x₁, -2 * a₁ - a₂),
           (x₀, -2 * a₁), (x₀, -a₁ - a₂), (x₁, -2 * a₂), (x₁, -a₂)] +
      (-24 * ε₂) • generatingArray x₀
          [(x₀, -a₁), (x₀, -a₂), (x₀, -3 * a₁), (x₀, -2 * a₁ - a₂),
           (x₁, -a₁ - 2 * a₂), (x₀, -a₁ - a₂), (x₁, -2 * a₂), (x₁, -a₂)] +
      (-12 * ε₂) • generatingArray x₀
          [(x₀, -a₁), (x₀, -a₂), (x₀, -3 * a₁), (x₀, -2 * a₁ - a₂),
           (x₁, -a₁ - 2 * a₂), (x₁, -a₁ - a₂), (x₀, -a₁), (x₁, -a₂)] +
      (-36 * ε₂) • generatingArray x₀
          [(x₀, -a₁), (x₀, -a₂), (x₀, -3 * a₁), (x₀, -2 * a₁ - a₂),
           (x₀, -a₁ - 2 * a₂), (x₁, -3 * a₂), (x₁, -2 * a₂), (x₁, -a₂)] := rfl

/-- Convert a `rationalBlock` specification `(b₀, pairs)` into the corresponding $2 \times p$
`generatingArray` column list by shifting each pole left and negating it. -/
@[expose] def rationalBlockToArray {X R : Type*} [Neg R] : R → List (X × R) → List (X × R)
  | _, [] => []
  | b₀, (c, b) :: rest => (c, -b₀) :: rationalBlockToArray b rest

@[simp] theorem rationalBlockToArray_nil {X R : Type*} [Neg R] (b₀ : R) :
    rationalBlockToArray (X := X) b₀ [] = [] := rfl

@[simp] theorem rationalBlockToArray_cons {X R : Type*} [Neg R] (b₀ : R) (c : X) (b : R)
    (rest : List (X × R)) :
    rationalBlockToArray b₀ ((c, b) :: rest) = (c, -b₀) :: rationalBlockToArray b rest := rfl

/-- Equivalence between `rationalBlock` ending in trailing pole $0$ and `generatingArray` via
`rationalBlockToArray` (Section 4.2, `imac_21_TG_1.tex:659–662`). -/
theorem rationalBlock_eq_generatingArray [Ring R] (x₀ : X) :
    ∀ (b₀ : R) (pairs : List (X × R)),
      pairs.getLast?.map Prod.snd = some 0 →
      rationalBlock x₀ b₀ pairs = generatingArray x₀ (rationalBlockToArray b₀ pairs)
  | _, [], h => by simp at h
  | b₀, [(c, b)], h => by
    simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq] at h
    subst h
    simp [rationalBlockToArray]
  | b₀, (c, b) :: p :: rest, h => by
    have hrest : (p :: rest).getLast?.map Prod.snd = some 0 := by simpa using h
    simp only [rationalBlockToArray, rationalBlock_cons, generatingArray_cons, neg_neg,
      rationalBlock_eq_generatingArray x₀ b (p :: rest) hrest, mul_assoc]

private lemma prefix_mul_rationalBlock_eq [Ring R] (x₀ : X) (a₁ a₂ b₀ : R)
    (pairs : List (X × R)) (h : pairs.getLast?.map Prod.snd = some 0) :
    resolvent a₁ x₀ * TauCeti.WordSeries.X x₀ * resolvent a₂ x₀ * TauCeti.WordSeries.X x₀ *
        rationalBlock x₀ b₀ pairs =
      generatingArray x₀ ((x₀, -a₁) :: (x₀, -a₂) :: rationalBlockToArray b₀ pairs) := by
  rw [rationalBlock_eq_generatingArray x₀ b₀ pairs h]
  simp only [generatingArray_cons, neg_neg, mul_assoc]

private lemma gLin_shuffleMul_gLin [CommRing R] (x₀ x₁ : X) (a₁ a₂ : R) :
    let gLin := duffingLinearGen x₀ x₁ a₁ a₂;
    gLin ⧢ gLin =
      (2 : R) • rationalBlock x₀ (2 * a₁)
        [(x₀, a₁ + a₂), (x₁, a₁), (x₀, a₂), (x₁, 0)] +
      (4 : R) • rationalBlock x₀ (2 * a₁)
        [(x₀, a₁ + a₂), (x₀, 2 * a₂), (x₁, a₂), (x₁, 0)] := by
  dsimp only
  set B₀ := resolvent a₁ x₀; set B₁ := rationalBlock x₀ a₁ [(x₀, a₂)]
  set G₁ := rationalBlock x₀ a₁ [(x₀, a₂), (x₁, 0)]
  have hG₁_eq : G₁ = duffingLinearGen x₀ x₁ a₁ a₂ := by simp [G₁, duffingLinearGen_def, mul_assoc]
  have hB₁B₀ : B₁ ⧢ B₀ = rationalBlock x₀ (2 * a₁) [(x₀, a₁ + a₂)] := by
    have hrec := rationalBlock_shuffle_zero x₀ a₁ a₁ [] x₀ a₂
    simp only [List.nil_append, rationalBlock_nil] at hrec
    dsimp only [B₁, B₀]
    rw [hrec, rationalBlock_zero_shuffle_zero, ← two_mul, add_comm a₂ a₁,
      rationalBlock_cons, rationalBlock_nil]
  have hB₁B₁ : B₁ ⧢ B₁ =
      (2 : R) • rationalBlock x₀ (2 * a₁) [(x₀, a₁ + a₂), (x₀, 2 * a₂)] := by
    have hrec := rationalBlock_shuffle_rec x₀ a₁ a₁ [] x₀ a₂ [] x₀ a₂
    simp only [List.nil_append, rationalBlock_nil] at hrec; dsimp only [B₁]
    rw [hrec, TauCeti.WordSeries.shuffleMul_comm (resolvent a₁ x₀), hB₁B₀, ← two_mul a₂,
      ← two_smul R, smul_mul_assoc]
    simp [rationalBlock_cons, rationalBlock_nil, mul_assoc]
  have hG₁B₀ : G₁ ⧢ B₀ =
      rationalBlock x₀ (2 * a₁) [(x₀, a₁ + a₂), (x₁, a₁)] := by
    have hrec := rationalBlock_shuffle_zero x₀ a₁ a₁ [(x₀, a₂)] x₁ 0
    simp only [List.singleton_append] at hrec; dsimp only [G₁, B₀]
    rw [hrec, hB₁B₀, zero_add]; simp [rationalBlock_cons, rationalBlock_nil, mul_assoc]
  have hG₁B₁ : G₁ ⧢ B₁ =
      rationalBlock x₀ (2 * a₁) [(x₀, a₁ + a₂), (x₁, a₁), (x₀, a₂)] +
      (2 : R) • rationalBlock x₀ (2 * a₁) [(x₀, a₁ + a₂), (x₀, 2 * a₂), (x₁, a₂)] := by
    have hrec := rationalBlock_shuffle_rec x₀ a₁ a₁ [(x₀, a₂)] x₁ 0 [] x₀ a₂
    simp only [List.nil_append, List.singleton_append, rationalBlock_nil] at hrec
    dsimp only [G₁, B₁]
    rw [hrec, zero_add, hG₁B₀, hB₁B₁, add_mul, smul_mul_assoc, smul_mul_assoc]
    simp [rationalBlock_cons, rationalBlock_nil, mul_assoc]
  have hG₁G₁ : G₁ ⧢ G₁ = (2 : R) • ((G₁ ⧢ B₁) * TauCeti.WordSeries.X x₁) := by
    have hrec := rationalBlock_shuffle_rec x₀ a₁ a₁ [(x₀, a₂)] x₁ 0 [(x₀, a₂)] x₁ 0
    simp only [List.singleton_append] at hrec; dsimp only [G₁, B₁]
    rw [hrec, add_zero, resolvent_zero, mul_one, TauCeti.WordSeries.shuffleMul_comm B₁ G₁,
      ← two_smul R]
  rw [← hG₁_eq, hG₁G₁, hG₁B₁, add_mul, smul_mul_assoc, smul_add, smul_smul]
  norm_num; simp [mul_assoc]

private lemma Q₁_shuffleMul_gLin [CommRing R] (x₀ x₁ : X) (a₁ a₂ : R) :
    rationalBlock x₀ (2 * a₁) [(x₀, a₁ + a₂), (x₁, a₁), (x₀, a₂), (x₁, 0)] ⧢
        duffingLinearGen x₀ x₁ a₁ a₂ =
      (3 : R) • rationalBlock x₀ (3 * a₁)
        [(x₀, 2 * a₁ + a₂), (x₁, 2 * a₁), (x₀, a₁ + a₂), (x₁, a₁), (x₀, a₂), (x₁, 0)] +
      (4 : R) • rationalBlock x₀ (3 * a₁)
        [(x₀, 2 * a₁ + a₂), (x₁, 2 * a₁), (x₀, a₁ + a₂), (x₀, 2 * a₂), (x₁, a₂), (x₁, 0)] +
      (4 : R) • rationalBlock x₀ (3 * a₁)
        [(x₀, 2 * a₁ + a₂), (x₀, a₁ + 2 * a₂), (x₁, a₁ + a₂), (x₀, 2 * a₂), (x₁, a₂), (x₁, 0)] +
      (4 : R) • rationalBlock x₀ (3 * a₁)
        [(x₀, 2 * a₁ + a₂), (x₀, a₁ + 2 * a₂), (x₁, a₁ + a₂), (x₁, a₁), (x₀, a₂), (x₁, 0)] := by
  set B₀ := resolvent a₁ x₀; set B₁ := rationalBlock x₀ a₁ [(x₀, a₂)]
  set G₁ := rationalBlock x₀ a₁ [(x₀, a₂), (x₁, 0)]; set P₀ := resolvent (2 * a₁) x₀
  set P₁ := rationalBlock x₀ (2 * a₁) [(x₀, a₁ + a₂)]
  set P₂ := rationalBlock x₀ (2 * a₁) [(x₀, a₁ + a₂), (x₁, a₁)]
  set P₃ := rationalBlock x₀ (2 * a₁) [(x₀, a₁ + a₂), (x₁, a₁), (x₀, a₂)]
  set Q₁ := rationalBlock x₀ (2 * a₁) [(x₀, a₁ + a₂), (x₁, a₁), (x₀, a₂), (x₁, 0)]
  have hG₁_eq : duffingLinearGen x₀ x₁ a₁ a₂ = G₁ := by simp [G₁, duffingLinearGen_def, mul_assoc]
  have h3a₁ : 2 * a₁ + a₁ = 3 * a₁ := by ring
  have h2a₁a₂ : a₁ + a₂ + a₁ = 2 * a₁ + a₂ := by ring
  have ha₁2a₂ : a₁ + a₂ + a₂ = a₁ + 2 * a₂ := by ring
  have hP₁B₀ : P₁ ⧢ B₀ = rationalBlock x₀ (3 * a₁) [(x₀, 2 * a₁ + a₂)] := by
    have h := rationalBlock_shuffle_zero x₀ (2 * a₁) a₁ [] x₀ (a₁ + a₂)
    simp only [List.nil_append, rationalBlock_nil] at h; dsimp only [P₁, B₀]
    rw [h, rationalBlock_zero_shuffle_zero, h3a₁, h2a₁a₂, rationalBlock_cons, rationalBlock_nil]
  have hP₂B₀ : P₂ ⧢ B₀ = rationalBlock x₀ (3 * a₁) [(x₀, 2 * a₁ + a₂), (x₁, 2 * a₁)] := by
    have h := rationalBlock_shuffle_zero x₀ (2 * a₁) a₁ [(x₀, a₁ + a₂)] x₁ a₁
    simp only [List.singleton_append] at h; dsimp only [P₂, B₀]
    rw [h, hP₁B₀, ← two_mul a₁]; simp [rationalBlock_cons, rationalBlock_nil, mul_assoc]
  have hP₃B₀ : P₃ ⧢ B₀ =
      rationalBlock x₀ (3 * a₁) [(x₀, 2 * a₁ + a₂), (x₁, 2 * a₁), (x₀, a₁ + a₂)] := by
    have h := rationalBlock_shuffle_zero x₀ (2 * a₁) a₁ [(x₀, a₁ + a₂), (x₁, a₁)] x₀ a₂
    simp only [List.cons_append, List.nil_append] at h; dsimp only [P₃, B₀]
    rw [h, hP₂B₀, add_comm a₂ a₁]; simp [rationalBlock_cons, rationalBlock_nil, mul_assoc]
  have hQ₁B₀ : Q₁ ⧢ B₀ =
      rationalBlock x₀ (3 * a₁) [(x₀, 2 * a₁ + a₂), (x₁, 2 * a₁), (x₀, a₁ + a₂), (x₁, a₁)] := by
    have h := rationalBlock_shuffle_zero x₀ (2 * a₁) a₁ [(x₀, a₁ + a₂), (x₁, a₁), (x₀, a₂)] x₁ 0
    simp only [List.cons_append, List.nil_append] at h; dsimp only [Q₁, B₀]
    rw [h, hP₃B₀, zero_add]; simp [rationalBlock_cons, rationalBlock_nil, mul_assoc]
  have hP₀B₁ : P₀ ⧢ B₁ = rationalBlock x₀ (3 * a₁) [(x₀, 2 * a₁ + a₂)] := by
    have h := zero_shuffle_rationalBlock x₀ (2 * a₁) a₁ [] x₀ a₂
    simp only [List.nil_append, rationalBlock_nil] at h; dsimp only [P₀, B₁]
    rw [h, rationalBlock_zero_shuffle_zero, h3a₁, rationalBlock_cons, rationalBlock_nil]
  have hP₁B₁ : P₁ ⧢ B₁ =
      (2 : R) • rationalBlock x₀ (3 * a₁) [(x₀, 2 * a₁ + a₂), (x₀, a₁ + 2 * a₂)] := by
    have h := rationalBlock_shuffle_rec x₀ (2 * a₁) a₁ [] x₀ (a₁ + a₂) [] x₀ a₂
    simp only [List.nil_append, rationalBlock_nil] at h; dsimp only [P₁, B₁]
    rw [h, hP₁B₀, hP₀B₁, ← two_smul R, ha₁2a₂, smul_mul_assoc]
    simp [rationalBlock_cons, rationalBlock_nil, mul_assoc]
  have hP₂B₁ : P₂ ⧢ B₁ =
      rationalBlock x₀ (3 * a₁) [(x₀, 2 * a₁ + a₂), (x₁, 2 * a₁), (x₀, a₁ + a₂)] +
      (2 : R) • rationalBlock x₀ (3 * a₁) [(x₀, 2 * a₁ + a₂), (x₀, a₁ + 2 * a₂),
        (x₁, a₁ + a₂)] := by
    have h := rationalBlock_shuffle_rec x₀ (2 * a₁) a₁ [(x₀, a₁ + a₂)] x₁ a₁ [] x₀ a₂
    simp only [List.nil_append, List.singleton_append, rationalBlock_nil] at h; dsimp only [P₂, B₁]
    rw [h, hP₂B₀, hP₁B₁, add_mul, smul_mul_assoc, smul_mul_assoc]
    simp [rationalBlock_cons, rationalBlock_nil, mul_assoc]
  have hP₃B₁ : P₃ ⧢ B₁ =
      (2 : R) • rationalBlock x₀ (3 * a₁)
        [(x₀, 2 * a₁ + a₂), (x₁, 2 * a₁), (x₀, a₁ + a₂), (x₀, 2 * a₂)] +
      (2 : R) • rationalBlock x₀ (3 * a₁)
        [(x₀, 2 * a₁ + a₂), (x₀, a₁ + 2 * a₂), (x₁, a₁ + a₂), (x₀, 2 * a₂)] := by
    have h := rationalBlock_shuffle_rec x₀ (2 * a₁) a₁ [(x₀, a₁ + a₂), (x₁, a₁)] x₀ a₂ [] x₀ a₂
    simp only [List.cons_append, List.nil_append, rationalBlock_nil] at h; dsimp only [P₃, B₁]
    rw [h, hP₃B₀, hP₂B₁, ← two_mul a₂, add_mul, add_mul, add_mul, ← add_assoc, ← two_smul R]
    simp only [smul_mul_assoc, rationalBlock_cons, rationalBlock_nil, mul_assoc]
  have hQ₁B₁ : Q₁ ⧢ B₁ =
      rationalBlock x₀ (3 * a₁)
        [(x₀, 2 * a₁ + a₂), (x₁, 2 * a₁), (x₀, a₁ + a₂), (x₁, a₁), (x₀, a₂)] +
      (2 : R) • rationalBlock x₀ (3 * a₁)
        [(x₀, 2 * a₁ + a₂), (x₁, 2 * a₁), (x₀, a₁ + a₂), (x₀, 2 * a₂), (x₁, a₂)] +
      (2 : R) • rationalBlock x₀ (3 * a₁)
        [(x₀, 2 * a₁ + a₂), (x₀, a₁ + 2 * a₂), (x₁, a₁ + a₂), (x₀, 2 * a₂), (x₁, a₂)] := by
    have h := rationalBlock_shuffle_rec x₀ (2 * a₁) a₁
      [(x₀, a₁ + a₂), (x₁, a₁), (x₀, a₂)] x₁ 0 [] x₀ a₂
    simp only [List.cons_append, List.nil_append, rationalBlock_nil] at h; dsimp only [Q₁, B₁]
    rw [h, zero_add, hQ₁B₀, hP₃B₁, add_mul, add_mul, add_mul, ← add_assoc]
    simp only [smul_mul_assoc, rationalBlock_cons, rationalBlock_nil, mul_assoc]
  have hP₀G₁ : P₀ ⧢ G₁ = rationalBlock x₀ (3 * a₁) [(x₀, 2 * a₁ + a₂), (x₁, 2 * a₁)] := by
    have h := zero_shuffle_rationalBlock x₀ (2 * a₁) a₁ [(x₀, a₂)] x₁ 0
    simp only [List.singleton_append] at h; dsimp only [P₀, G₁]
    rw [h, hP₀B₁, add_zero]; simp [rationalBlock_cons, rationalBlock_nil, mul_assoc]
  have hP₁G₁ : P₁ ⧢ G₁ =
      (2 : R) • rationalBlock x₀ (3 * a₁) [(x₀, 2 * a₁ + a₂), (x₀, a₁ + 2 * a₂), (x₁, a₁ + a₂)] +
      rationalBlock x₀ (3 * a₁) [(x₀, 2 * a₁ + a₂), (x₁, 2 * a₁), (x₀, a₁ + a₂)] := by
    have h := rationalBlock_shuffle_rec x₀ (2 * a₁) a₁ [] x₀ (a₁ + a₂) [(x₀, a₂)] x₁ 0
    simp only [List.nil_append, List.singleton_append, rationalBlock_nil] at h; dsimp only [P₁, G₁]
    rw [h, add_zero, hP₁B₁, hP₀G₁]
    simp only [add_mul, smul_mul_assoc, rationalBlock_cons, rationalBlock_nil, mul_assoc]
  have hP₂G₁ : P₂ ⧢ G₁ =
      (2 : R) • rationalBlock x₀ (3 * a₁)
        [(x₀, 2 * a₁ + a₂), (x₁, 2 * a₁), (x₀, a₁ + a₂), (x₁, a₁)] +
      (4 : R) • rationalBlock x₀ (3 * a₁)
        [(x₀, 2 * a₁ + a₂), (x₀, a₁ + 2 * a₂), (x₁, a₁ + a₂), (x₁, a₁)] := by
    have h := rationalBlock_shuffle_rec x₀ (2 * a₁) a₁ [(x₀, a₁ + a₂)] x₁ a₁ [(x₀, a₂)] x₁ 0
    simp only [List.singleton_append] at h; dsimp only [P₂, G₁]
    rw [h, add_zero, hP₂B₁, hP₁G₁]
    simp only [add_mul, smul_mul_assoc, rationalBlock_cons, rationalBlock_nil, mul_assoc]
    module
  have hP₃G₁ : P₃ ⧢ G₁ =
      (2 : R) • rationalBlock x₀ (3 * a₁)
        [(x₀, 2 * a₁ + a₂), (x₁, 2 * a₁), (x₀, a₁ + a₂), (x₀, 2 * a₂), (x₁, a₂)] +
      (2 : R) • rationalBlock x₀ (3 * a₁)
        [(x₀, 2 * a₁ + a₂), (x₀, a₁ + 2 * a₂), (x₁, a₁ + a₂), (x₀, 2 * a₂), (x₁, a₂)] +
      (2 : R) • rationalBlock x₀ (3 * a₁)
        [(x₀, 2 * a₁ + a₂), (x₁, 2 * a₁), (x₀, a₁ + a₂), (x₁, a₁), (x₀, a₂)] +
      (4 : R) • rationalBlock x₀ (3 * a₁)
        [(x₀, 2 * a₁ + a₂), (x₀, a₁ + 2 * a₂), (x₁, a₁ + a₂), (x₁, a₁), (x₀, a₂)] := by
    have h := rationalBlock_shuffle_rec x₀ (2 * a₁) a₁
      [(x₀, a₁ + a₂), (x₁, a₁)] x₀ a₂ [(x₀, a₂)] x₁ 0
    simp only [List.cons_append, List.nil_append] at h; dsimp only [P₃, G₁]
    rw [h, add_zero, hP₃B₁, hP₂G₁, add_mul, add_mul, add_mul, add_mul, add_mul, ← add_assoc]
    simp only [smul_mul_assoc, rationalBlock_cons, rationalBlock_nil, mul_assoc]
  have hQ₁G₁ := rationalBlock_shuffle_rec x₀ (2 * a₁) a₁
    [(x₀, a₁ + a₂), (x₁, a₁), (x₀, a₂)] x₁ 0 [(x₀, a₂)] x₁ 0
  simp only [List.cons_append, List.nil_append] at hQ₁G₁
  rw [hG₁_eq]; change Q₁ ⧢ G₁ = _
  rw [hQ₁G₁, add_zero, resolvent_zero, mul_one, hQ₁B₁, hP₃G₁]
  simp only [add_mul, smul_mul_assoc, rationalBlock_cons, rationalBlock_nil, resolvent_zero,
    mul_one, mul_assoc]
  module

private lemma Q₂_shuffleMul_gLin [CommRing R] (x₀ x₁ : X) (a₁ a₂ : R) :
    rationalBlock x₀ (2 * a₁) [(x₀, a₁ + a₂), (x₀, 2 * a₂), (x₁, a₂), (x₁, 0)] ⧢
        duffingLinearGen x₀ x₁ a₁ a₂ =
      (1 : R) • rationalBlock x₀ (3 * a₁)
        [(x₀, 2 * a₁ + a₂), (x₀, a₁ + 2 * a₂), (x₁, a₁ + a₂), (x₁, a₁), (x₀, a₂), (x₁, 0)] +
      (4 : R) • rationalBlock x₀ (3 * a₁)
        [(x₀, 2 * a₁ + a₂), (x₀, a₁ + 2 * a₂), (x₁, a₁ + a₂), (x₀, 2 * a₂), (x₁, a₂), (x₁, 0)] +
      (9 : R) • rationalBlock x₀ (3 * a₁)
        [(x₀, 2 * a₁ + a₂), (x₀, a₁ + 2 * a₂), (x₀, 3 * a₂), (x₁, 2 * a₂), (x₁, a₂), (x₁, 0)] +
      (1 : R) • rationalBlock x₀ (3 * a₁)
        [(x₀, 2 * a₁ + a₂), (x₁, 2 * a₁), (x₀, a₁ + a₂), (x₀, 2 * a₂), (x₁, a₂), (x₁, 0)] := by
  set B₀ := resolvent a₁ x₀; set B₁ := rationalBlock x₀ a₁ [(x₀, a₂)]
  set G₁ := rationalBlock x₀ a₁ [(x₀, a₂), (x₁, 0)]; set R₀ := resolvent (2 * a₁) x₀
  set R₁ := rationalBlock x₀ (2 * a₁) [(x₀, a₁ + a₂)]
  set R₂ := rationalBlock x₀ (2 * a₁) [(x₀, a₁ + a₂), (x₀, 2 * a₂)]
  set R₃ := rationalBlock x₀ (2 * a₁) [(x₀, a₁ + a₂), (x₀, 2 * a₂), (x₁, a₂)]
  set Q₂ := rationalBlock x₀ (2 * a₁) [(x₀, a₁ + a₂), (x₀, 2 * a₂), (x₁, a₂), (x₁, 0)]
  have hG₁_eq : duffingLinearGen x₀ x₁ a₁ a₂ = G₁ := by simp [G₁, duffingLinearGen_def, mul_assoc]
  have h3a₁ : 2 * a₁ + a₁ = 3 * a₁ := by ring
  have h2a₁a₂ : a₁ + a₂ + a₁ = 2 * a₁ + a₂ := by ring
  have ha₁2a₂ : a₁ + a₂ + a₂ = a₁ + 2 * a₂ := by ring
  have h3a₂ : 2 * a₂ + a₂ = 3 * a₂ := by ring
  have hR₁B₀ : R₁ ⧢ B₀ = rationalBlock x₀ (3 * a₁) [(x₀, 2 * a₁ + a₂)] := by
    have h := rationalBlock_shuffle_zero x₀ (2 * a₁) a₁ [] x₀ (a₁ + a₂)
    simp only [List.nil_append, rationalBlock_nil] at h; dsimp only [R₁, B₀]
    rw [h, rationalBlock_zero_shuffle_zero, h3a₁, h2a₁a₂, rationalBlock_cons, rationalBlock_nil]
  have hR₂B₀ : R₂ ⧢ B₀ = rationalBlock x₀ (3 * a₁) [(x₀, 2 * a₁ + a₂), (x₀, a₁ + 2 * a₂)] := by
    have h := rationalBlock_shuffle_zero x₀ (2 * a₁) a₁ [(x₀, a₁ + a₂)] x₀ (2 * a₂)
    simp only [List.singleton_append] at h; dsimp only [R₂, B₀]
    rw [h, hR₁B₀, show 2 * a₂ + a₁ = a₁ + 2 * a₂ by ring]
    simp [rationalBlock_cons, rationalBlock_nil, mul_assoc]
  have hR₃B₀ : R₃ ⧢ B₀ =
      rationalBlock x₀ (3 * a₁) [(x₀, 2 * a₁ + a₂), (x₀, a₁ + 2 * a₂), (x₁, a₁ + a₂)] := by
    have h := rationalBlock_shuffle_zero x₀ (2 * a₁) a₁ [(x₀, a₁ + a₂), (x₀, 2 * a₂)] x₁ a₂
    simp only [List.cons_append, List.nil_append] at h; dsimp only [R₃, B₀]
    rw [h, hR₂B₀, add_comm a₂ a₁]; simp [rationalBlock_cons, rationalBlock_nil, mul_assoc]
  have hQ₂B₀ : Q₂ ⧢ B₀ =
      rationalBlock x₀ (3 * a₁) [(x₀, 2 * a₁ + a₂), (x₀, a₁ + 2 * a₂),
        (x₁, a₁ + a₂), (x₁, a₁)] := by
    have h := rationalBlock_shuffle_zero x₀ (2 * a₁) a₁
      [(x₀, a₁ + a₂), (x₀, 2 * a₂), (x₁, a₂)] x₁ 0
    simp only [List.cons_append, List.nil_append] at h; dsimp only [Q₂, B₀]
    rw [h, hR₃B₀, zero_add]; simp [rationalBlock_cons, rationalBlock_nil, mul_assoc]
  have hR₀B₁ : R₀ ⧢ B₁ = rationalBlock x₀ (3 * a₁) [(x₀, 2 * a₁ + a₂)] := by
    have h := zero_shuffle_rationalBlock x₀ (2 * a₁) a₁ [] x₀ a₂
    simp only [List.nil_append, rationalBlock_nil] at h; dsimp only [R₀, B₁]
    rw [h, rationalBlock_zero_shuffle_zero, h3a₁, rationalBlock_cons, rationalBlock_nil]
  have hR₁B₁ : R₁ ⧢ B₁ =
      (2 : R) • rationalBlock x₀ (3 * a₁) [(x₀, 2 * a₁ + a₂), (x₀, a₁ + 2 * a₂)] := by
    have h := rationalBlock_shuffle_rec x₀ (2 * a₁) a₁ [] x₀ (a₁ + a₂) [] x₀ a₂
    simp only [List.nil_append, rationalBlock_nil] at h; dsimp only [R₁, B₁]
    rw [h, hR₁B₀, hR₀B₁, ← two_smul R, ha₁2a₂, smul_mul_assoc]
    simp [rationalBlock_cons, rationalBlock_nil, mul_assoc]
  have hR₂B₁ : R₂ ⧢ B₁ =
      (3 : R) • rationalBlock x₀ (3 * a₁) [(x₀, 2 * a₁ + a₂), (x₀, a₁ + 2 * a₂), (x₀, 3 * a₂)] := by
    have h := rationalBlock_shuffle_rec x₀ (2 * a₁) a₁ [(x₀, a₁ + a₂)] x₀ (2 * a₂) [] x₀ a₂
    simp only [List.nil_append, List.singleton_append, rationalBlock_nil] at h; dsimp only [R₂, B₁]
    have h12 : (1 : R) + 2 = 3 := by norm_num
    rw [h, hR₂B₀, hR₁B₁, h3a₂, ← h12]
    simp only [add_mul, smul_mul_assoc, add_smul, one_smul, rationalBlock_cons, rationalBlock_nil,
      mul_assoc]
  have hR₃B₁ : R₃ ⧢ B₁ =
      rationalBlock x₀ (3 * a₁) [(x₀, 2 * a₁ + a₂), (x₀, a₁ + 2 * a₂),
        (x₁, a₁ + a₂), (x₀, 2 * a₂)] +
      (3 : R) • rationalBlock x₀ (3 * a₁)
        [(x₀, 2 * a₁ + a₂), (x₀, a₁ + 2 * a₂), (x₀, 3 * a₂), (x₁, 2 * a₂)] := by
    have h := rationalBlock_shuffle_rec x₀ (2 * a₁) a₁ [(x₀, a₁ + a₂), (x₀, 2 * a₂)] x₁ a₂ [] x₀ a₂
    simp only [List.cons_append, List.nil_append, rationalBlock_nil] at h; dsimp only [R₃, B₁]
    rw [h, hR₃B₀, hR₂B₁, ← two_mul a₂, add_mul, smul_mul_assoc, smul_mul_assoc]
    simp [rationalBlock_cons, rationalBlock_nil, mul_assoc]
  have hQ₂B₁ : Q₂ ⧢ B₁ =
      rationalBlock x₀ (3 * a₁)
        [(x₀, 2 * a₁ + a₂), (x₀, a₁ + 2 * a₂), (x₁, a₁ + a₂), (x₁, a₁), (x₀, a₂)] +
      rationalBlock x₀ (3 * a₁)
        [(x₀, 2 * a₁ + a₂), (x₀, a₁ + 2 * a₂), (x₁, a₁ + a₂), (x₀, 2 * a₂), (x₁, a₂)] +
      (3 : R) • rationalBlock x₀ (3 * a₁)
        [(x₀, 2 * a₁ + a₂), (x₀, a₁ + 2 * a₂), (x₀, 3 * a₂), (x₁, 2 * a₂), (x₁, a₂)] := by
    have h := rationalBlock_shuffle_rec x₀ (2 * a₁) a₁
      [(x₀, a₁ + a₂), (x₀, 2 * a₂), (x₁, a₂)] x₁ 0 [] x₀ a₂
    simp only [List.cons_append, List.nil_append, rationalBlock_nil] at h; dsimp only [Q₂, B₁]
    rw [h, zero_add, hQ₂B₀, hR₃B₁, add_mul, add_mul, add_mul, ← add_assoc]
    simp only [smul_mul_assoc, rationalBlock_cons, rationalBlock_nil, mul_assoc]
  have hR₀G₁ : R₀ ⧢ G₁ = rationalBlock x₀ (3 * a₁) [(x₀, 2 * a₁ + a₂), (x₁, 2 * a₁)] := by
    have h := zero_shuffle_rationalBlock x₀ (2 * a₁) a₁ [(x₀, a₂)] x₁ 0
    simp only [List.singleton_append] at h; dsimp only [R₀, G₁]
    rw [h, hR₀B₁, add_zero]; simp [rationalBlock_cons, rationalBlock_nil, mul_assoc]
  have hR₁G₁ : R₁ ⧢ G₁ =
      (2 : R) • rationalBlock x₀ (3 * a₁) [(x₀, 2 * a₁ + a₂), (x₀, a₁ + 2 * a₂), (x₁, a₁ + a₂)] +
      rationalBlock x₀ (3 * a₁) [(x₀, 2 * a₁ + a₂), (x₁, 2 * a₁), (x₀, a₁ + a₂)] := by
    have h := rationalBlock_shuffle_rec x₀ (2 * a₁) a₁ [] x₀ (a₁ + a₂) [(x₀, a₂)] x₁ 0
    simp only [List.nil_append, List.singleton_append, rationalBlock_nil] at h; dsimp only [R₁, G₁]
    rw [h, add_zero, hR₁B₁, hR₀G₁]
    simp only [add_mul, smul_mul_assoc, rationalBlock_cons, rationalBlock_nil, mul_assoc]
  have hR₂G₁ : R₂ ⧢ G₁ =
      (3 : R) • rationalBlock x₀ (3 * a₁)
        [(x₀, 2 * a₁ + a₂), (x₀, a₁ + 2 * a₂), (x₀, 3 * a₂), (x₁, 2 * a₂)] +
      (2 : R) • rationalBlock x₀ (3 * a₁)
        [(x₀, 2 * a₁ + a₂), (x₀, a₁ + 2 * a₂), (x₁, a₁ + a₂), (x₀, 2 * a₂)] +
      rationalBlock x₀ (3 * a₁)
        [(x₀, 2 * a₁ + a₂), (x₁, 2 * a₁), (x₀, a₁ + a₂), (x₀, 2 * a₂)] := by
    have h := rationalBlock_shuffle_rec x₀ (2 * a₁) a₁ [(x₀, a₁ + a₂)] x₀ (2 * a₂) [(x₀, a₂)] x₁ 0
    simp only [List.singleton_append] at h; dsimp only [R₂, G₁]
    rw [h, add_zero, hR₂B₁, hR₁G₁, add_mul, add_mul, add_mul, ← add_assoc]
    simp only [smul_mul_assoc, rationalBlock_cons, rationalBlock_nil, mul_assoc]
  have hR₃G₁ : R₃ ⧢ G₁ =
      (3 : R) • rationalBlock x₀ (3 * a₁)
        [(x₀, 2 * a₁ + a₂), (x₀, a₁ + 2 * a₂), (x₁, a₁ + a₂), (x₀, 2 * a₂), (x₁, a₂)] +
      (6 : R) • rationalBlock x₀ (3 * a₁)
        [(x₀, 2 * a₁ + a₂), (x₀, a₁ + 2 * a₂), (x₀, 3 * a₂), (x₁, 2 * a₂), (x₁, a₂)] +
      rationalBlock x₀ (3 * a₁)
        [(x₀, 2 * a₁ + a₂), (x₁, 2 * a₁), (x₀, a₁ + a₂), (x₀, 2 * a₂), (x₁, a₂)] := by
    have h := rationalBlock_shuffle_rec x₀ (2 * a₁) a₁
      [(x₀, a₁ + a₂), (x₀, 2 * a₂)] x₁ a₂ [(x₀, a₂)] x₁ 0
    simp only [List.cons_append, List.nil_append] at h; dsimp only [R₃, G₁]
    rw [h, add_zero, hR₃B₁, hR₂G₁]
    simp only [add_mul, smul_mul_assoc, rationalBlock_cons, rationalBlock_nil, mul_assoc]
    module
  have hQ₂G₁ := rationalBlock_shuffle_rec x₀ (2 * a₁) a₁
    [(x₀, a₁ + a₂), (x₀, 2 * a₂), (x₁, a₂)] x₁ 0 [(x₀, a₂)] x₁ 0
  simp only [List.cons_append, List.nil_append] at hQ₂G₁
  have hend : ∀ (b₀ : R) (pairs : List (X × R)),
      rationalBlock x₀ b₀ pairs * TauCeti.WordSeries.X x₁ =
        rationalBlock x₀ b₀ (pairs ++ [(x₁, 0)]) := fun b₀ pairs ↦ by
    rw [rationalBlock_append_singleton, resolvent_zero, mul_one]
  rw [hG₁_eq]; change Q₂ ⧢ G₁ = _
  rw [hQ₂G₁, add_zero, resolvent_zero, mul_one, hQ₂B₁, hR₃G₁]
  simp only [add_mul, smul_mul_assoc, hend, List.cons_append, List.nil_append]
  module

/-- Complete derivation of the 7-term first nonlinear generating series iterate
`duffingFirstNonlinearIter` (Section 4.2, unnumbered display table at `imac_21_TG_1.tex:677–693`)
directly from `duffingLinearGen` (Eq. 41, line 642) via Eq. 43 (`\label{eq:iter_g1}`) and Fliess's
rational block shuffle recursion (Eq. 37 `\label{eq:shuff_rec}`), covering both the 2 quadratic
($\varepsilon_1$) terms and all 5 cubic ($\varepsilon_2$) terms:
$-(1 - a_1 x_0)^{-1} x_0 (1 - a_2 x_0)^{-1} x_0 \{\varepsilon_1 (g_{\text{lin}} \shuffle
g_{\text{lin}}) + \varepsilon_2 (g_{\text{lin}} \shuffle g_{\text{lin}} \shuffle
g_{\text{lin}})\} = \text{duffingFirstNonlinearIter } x_0\; x_1\; a_1\; a_2\; \varepsilon_1\;
\varepsilon_2$. -/
theorem duffingFirstNonlinearIter_from_shuffle [CommRing R] (x₀ x₁ : X) (a₁ a₂ ε₁ ε₂ : R) :
    let gLin := duffingLinearGen x₀ x₁ a₁ a₂;
    -(resolvent a₁ x₀ * TauCeti.WordSeries.X x₀ * resolvent a₂ x₀ * TauCeti.WordSeries.X x₀ *
        (ε₁ • (gLin ⧢ gLin) + ε₂ • (gLin ⧢ gLin ⧢ gLin))) =
      duffingFirstNonlinearIter x₀ x₁ a₁ a₂ ε₁ ε₂ := by
  dsimp only
  rw [gLin_shuffleMul_gLin, TauCeti.WordSeries.add_shuffleMul, TauCeti.WordSeries.smul_shuffleMul,
    TauCeti.WordSeries.smul_shuffleMul, Q₁_shuffleMul_gLin, Q₂_shuffleMul_gLin]
  simp only [smul_add, mul_add, mul_smul_comm, smul_smul, neg_add, ← neg_smul,
    duffingFirstNonlinearIter]
  repeat (rw [prefix_mul_rationalBlock_eq]; swap; · rfl)
  simp only [rationalBlockToArray]
  have hneg_add : ∀ u v : R, -(u + v) = -u - v := fun u v ↦ by ring
  have hneg_mul : ∀ u v : R, -(u * v) = -u * v := fun u v ↦ by ring
  simp only [hneg_add, hneg_mul]
  module

/-- Quadratic specialization ($\varepsilon_2 = 0$) of `duffingFirstNonlinearIter_from_shuffle`. -/
theorem duffingFirstNonlinearIter_quad_from_shuffle [CommRing R] (x₀ x₁ : X) (a₁ a₂ ε₁ : R) :
    let gLin := duffingLinearGen x₀ x₁ a₁ a₂;
    -(resolvent a₁ x₀ * TauCeti.WordSeries.X x₀ * resolvent a₂ x₀ * TauCeti.WordSeries.X x₀ *
        (ε₁ • (gLin ⧢ gLin))) =
      duffingFirstNonlinearIter x₀ x₁ a₁ a₂ ε₁ 0 := by
  have h := duffingFirstNonlinearIter_from_shuffle x₀ x₁ a₁ a₂ ε₁ 0
  simpa only [zero_smul, add_zero] using h

/-- Representation of all 7 `generatingArray` terms of `duffingFirstNonlinearIter` (Section 4.2,
`imac_21_TG_1.tex:677–693`) as explicit `rationalBlock`s ending in `(x₁, 0)`. -/
theorem duffingFirstNonlinearIter_eq_rationalBlocks [CommRing R] (x₀ x₁ : X)
    (a₁ a₂ ε₁ ε₂ : R) :
    duffingFirstNonlinearIter x₀ x₁ a₁ a₂ ε₁ ε₂ =
      (-2 * ε₁) • rationalBlock x₀ a₁
          [(x₀, a₂), (x₀, 2 * a₁), (x₀, a₁ + a₂), (x₁, a₁), (x₀, a₂), (x₁, 0)] +
      (-4 * ε₁) • rationalBlock x₀ a₁
          [(x₀, a₂), (x₀, 2 * a₁), (x₀, a₁ + a₂), (x₀, 2 * a₂), (x₁, a₂), (x₁, 0)] +
      (-6 * ε₂) • rationalBlock x₀ a₁
          [(x₀, a₂), (x₀, 3 * a₁), (x₀, 2 * a₁ + a₂), (x₁, 2 * a₁),
           (x₀, a₁ + a₂), (x₁, a₁), (x₀, a₂), (x₁, 0)] +
      (-12 * ε₂) • rationalBlock x₀ a₁
          [(x₀, a₂), (x₀, 3 * a₁), (x₀, 2 * a₁ + a₂), (x₁, 2 * a₁),
           (x₀, a₁ + a₂), (x₀, 2 * a₂), (x₁, a₂), (x₁, 0)] +
      (-24 * ε₂) • rationalBlock x₀ a₁
          [(x₀, a₂), (x₀, 3 * a₁), (x₀, 2 * a₁ + a₂), (x₀, a₁ + 2 * a₂),
           (x₁, a₁ + a₂), (x₀, 2 * a₂), (x₁, a₂), (x₁, 0)] +
      (-12 * ε₂) • rationalBlock x₀ a₁
          [(x₀, a₂), (x₀, 3 * a₁), (x₀, 2 * a₁ + a₂), (x₀, a₁ + 2 * a₂),
           (x₁, a₁ + a₂), (x₁, a₁), (x₀, a₂), (x₁, 0)] +
      (-36 * ε₂) • rationalBlock x₀ a₁
          [(x₀, a₂), (x₀, 3 * a₁), (x₀, 2 * a₁ + a₂), (x₀, a₁ + 2 * a₂),
           (x₀, 3 * a₂), (x₁, 2 * a₂), (x₁, a₂), (x₁, 0)] := by
  simp only [duffingFirstNonlinearIter]
  repeat (rw [rationalBlock_eq_generatingArray]; swap; · rfl)
  have hneg_add : ∀ u v : R, -(u + v) = -u - v := fun u v ↦ by ring
  have hneg_mul : ∀ u v : R, -(u * v) = -u * v := fun u v ↦ by ring
  simp only [rationalBlockToArray, hneg_add, hneg_mul]

/-! ### 2. Bridges from Section 4 (`polyStiffnessGen*`) to Section 4.2 (Eqs. 38–43) -/

private lemma monomial_of_mul_of [Ring R] (x₀ x₁ : X) :
    TauCeti.WordSeries.monomial (FreeMonoid.of x₀ * FreeMonoid.of x₁) (1 : R) =
      TauCeti.WordSeries.X x₀ * TauCeti.WordSeries.X x₁ := by
  have h := TauCeti.WordSeries.list_prod_X (R := R) [x₀, x₁]
  simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    FreeMonoid.ofList_cons, FreeMonoid.ofList_nil] using h.symm

/-- Specialization of the base term $g_0$ of Section 4 (`polyStiffnessGenTerm ... 0`) to the
asymmetric Duffing oscillator ($n = 2, m = 3$, simple roots $a_1, a_2$) yields `duffingLinearGen`
(Section 4.2, Eq. 41, line 642). -/
theorem duffing_polyStiffnessGenTerm_zero [CommRing R] (x₀ x₁ : X) (a₁ a₂ : R) (ε : ℕ → R) :
    polyStiffnessGenTerm x₀ x₁ 2 3 [(a₁, 1), (a₂, 1)] ε 0 =
      duffingLinearGen x₀ x₁ a₁ a₂ := by
  rw [polyStiffnessGenTerm_zero, factoredLinearInv_def, duffingLinearGen_eq]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, pow_one, mul_one,
    show 2 - 1 = 1 from rfl, monomial_of_mul_of]
  rw [mul_assoc (resolvent a₁ x₀), ← mul_assoc (resolvent a₂ x₀), resolvent_mul_X]
  simp only [mul_assoc]

private lemma sum_pi_Iic_zero [CommRing R] (j : ℕ) (f : ℕ → TauCeti.WordSeries X R) :
    (∑ ν ∈ ((Finset.univ : Finset (Fin j)).pi (fun _ : Fin j ↦ Finset.Iic 0)).attach,
      if (∑ r : Fin j, ν.1 r (Finset.mem_univ r)) = 0 then
        shuffleTuple fun r : Fin j ↦ f (ν.1 r (Finset.mem_univ r))
      else 0) =
    shuffleTuple fun _ : Fin j ↦ f 0 := by
  rw [Finset.sum_attach ((Finset.univ : Finset (Fin j)).pi fun _ : Fin j ↦ Finset.Iic 0)
    (fun ν ↦ if (∑ r : Fin j, ν r (Finset.mem_univ r)) = 0 then
      shuffleTuple fun r : Fin j ↦ f (ν r (Finset.mem_univ r)) else 0)]
  rw [Finset.sum_eq_single (fun _ _ ↦ 0)]
  · simp
  · intro ν hν hne
    exfalso; apply hne
    funext r hr
    exact Nat.le_zero.mp (Finset.mem_Iic.mp (Finset.mem_pi.mp hν r hr))
  · intro hnot
    exact False.elim (hnot (Finset.mem_pi.mpr fun _ _ ↦ Finset.mem_Iic.mpr le_rfl))

/-- Specialization of the first nonlinear iterate $g_1$ of Section 4 (`polyStiffnessGenTerm ... 1`)
to the asymmetric Duffing oscillator ($n = 2, m = 3$, simple roots $a_1, a_2$) coincides identically
with the 7-term array formula `duffingFirstNonlinearIter` (Section 4.2,
`imac_21_TG_1.tex:677–693`). -/
theorem duffing_polyStiffnessGenTerm_one [CommRing R] (x₀ x₁ : X) (a₁ a₂ : R) (ε : ℕ → R) :
    polyStiffnessGenTerm x₀ x₁ 2 3 [(a₁, 1), (a₂, 1)] ε 1 =
      duffingFirstNonlinearIter x₀ x₁ a₁ a₂ (ε 2) (ε 3) := by
  rw [polyStiffnessGenTerm_succ x₀ x₁ 2 3 [(a₁, 1), (a₂, 1)] ε 0]
  have hIcc : Finset.Icc 2 3 = ({2, 3} : Finset ℕ) := by decide
  have hmon2 : TauCeti.WordSeries.monomial ((FreeMonoid.of x₀) ^ 2) (1 : R) =
      TauCeti.WordSeries.X x₀ * TauCeti.WordSeries.X x₀ := by
    simpa [sq] using monomial_of_pow_one (R := R) x₀ 2
  have hpref :
      factoredLinearInv x₀ [(a₁, 1), (a₂, 1)] *
          TauCeti.WordSeries.monomial ((FreeMonoid.of x₀) ^ 2) 1 =
        resolvent a₁ x₀ * TauCeti.WordSeries.X x₀ *
          resolvent a₂ x₀ * TauCeti.WordSeries.X x₀ := by
    rw [factoredLinearInv_def, hmon2]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, pow_one, mul_one]
    rw [mul_assoc (resolvent a₁ x₀), ← mul_assoc (resolvent a₂ x₀), resolvent_mul_X]
    simp only [mul_assoc]
  rw [hIcc, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3), sum_pi_Iic_zero, sum_pi_Iic_zero,
    duffing_polyStiffnessGenTerm_zero, hpref]
  have hsh2 : ∀ g : TauCeti.WordSeries X R,
      shuffleTuple (fun _ : Fin 2 ↦ g) = g ⧢ g := fun g ↦ by
    simp [TauCeti.WordSeries.shuffleMul_one]
  have hsh3 : ∀ g : TauCeti.WordSeries X R,
      shuffleTuple (fun _ : Fin 3 ↦ g) = g ⧢ g ⧢ g := fun g ↦ by
    simp [TauCeti.WordSeries.shuffleMul_one, TauCeti.WordSeries.shuffleMul_assoc]
  rw [hsh2, hsh3]
  exact duffingFirstNonlinearIter_from_shuffle x₀ x₁ a₁ a₂ (ε 2) (ε 3)

/-- Full nonlinear generating series solution for the asymmetric Duffing oscillator (Section 4.2,
Eq. 38 `\label{eq:gen_saduff}` with restored damping coefficient $a$ matching Eq. 39): whenever
$a_1 + a_2 = -a$ and $a_1 a_2 = 1$, $g = \text{polyStiffnessGenSeries } x_0\, x_1\, 2\, 3\,
[(a_1, 1), (a_2, 1)]\, \varepsilon$ solves
$(1 + a x_0 + x_0^2) g + x_0^2 (\varepsilon_1 g^{\shuffle 2} + \varepsilon_2 g^{\shuffle 3}) =
x_0 x_1$. -/
theorem duffing_polyStiffnessGenSeries_solves_eq37 [CommRing R] (x₀ x₁ : X)
    (a a₁ a₂ ε₁ ε₂ : R) (hsum : a₁ + a₂ = -a) (hprod : a₁ * a₂ = 1) :
    let ε : ℕ → R := fun j ↦ if j = 2 then ε₁ else if j = 3 then ε₂ else 0;
    let g := polyStiffnessGenSeries x₀ x₁ 2 3 [(a₁, 1), (a₂, 1)] ε;
    ((1 : TauCeti.WordSeries X R) + a • TauCeti.WordSeries.X x₀ +
        (TauCeti.WordSeries.X x₀) ^ 2) * g +
      (TauCeti.WordSeries.X x₀) ^ 2 *
        (ε₁ • TauCeti.WordSeries.shufflePow g 2 + ε₂ • TauCeti.WordSeries.shufflePow g 3) =
      TauCeti.WordSeries.X x₀ * TauCeti.WordSeries.X x₁ := by
  dsimp only
  let ε : ℕ → R := fun j ↦ if j = 2 then ε₁ else if j = 3 then ε₂ else 0
  have h := polyStiffnessGenSeries_solves_eq24 x₀ x₁ (by decide : 1 ≤ 2) 3 [(a₁, 1), (a₂, 1)] ε
  dsimp only at h
  have hden : factoredLinearDenom x₀ [(a₁, 1), (a₂, 1)] =
      (1 : TauCeti.WordSeries X R) + a • TauCeti.WordSeries.X x₀ +
        (TauCeti.WordSeries.X x₀) ^ 2 := by
    rw [factoredLinearDenom_def]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, pow_one, mul_one]
    exact duffingQuadDenom_factor x₀ a a₁ a₂ hsum hprod
  have hIcc : Finset.Icc 2 3 = ({2, 3} : Finset ℕ) := by decide
  have hmon2 : TauCeti.WordSeries.monomial ((FreeMonoid.of x₀) ^ 2) (1 : R) =
      (TauCeti.WordSeries.X x₀) ^ 2 := monomial_of_pow_one x₀ 2
  have hrhs : TauCeti.WordSeries.monomial ((FreeMonoid.of x₀) ^ (2 - 1) * FreeMonoid.of x₁)
      (1 : R) = TauCeti.WordSeries.X x₀ * TauCeti.WordSeries.X x₁ := by
    rw [show 2 - 1 = 1 from rfl, pow_one, monomial_of_mul_of]
  rw [hden, hmon2, hrhs, hIcc, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)] at h
  simpa only [ε, ↓reduceIte, show (3 : ℕ) ≠ 2 by decide] using h

/-- Counterexample in $\mathbb{Q}\langle\langle x_0, x_1 \rangle\rangle$ witnessing that Eq. 38
(`\label{eq:gen_saduff}`, `imac_21_TG_1.tex:618`) omits the damping coefficient $a$ in its linear
term $g + x_0 g + x_0^2 g$: for $a = 2, a_1 = a_2 = -1, \varepsilon_1 = \varepsilon_2 = 0$, the
linear generating series $g = \text{duffingLinearGen } x_0\, x_1\, (-1)\, (-1)$ satisfies
$(1 + 2 x_0 + x_0^2) g = x_0 x_1$, whereas $g + x_0 g + x_0^2 g$ has coefficient $-1 \ne 0$ on
$x_0^2 x_1$. -/
theorem note_eq38_missing_a :
    let x₀ : MultipleZeta.HoffmanLetter := .x
    let x₁ : MultipleZeta.HoffmanLetter := .y
    let a : ℚ := 2
    let a₁ : ℚ := -1
    let a₂ : ℚ := -1
    let g := duffingLinearGen x₀ x₁ a₁ a₂
    let w : FreeMonoid MultipleZeta.HoffmanLetter :=
      FreeMonoid.of x₀ * FreeMonoid.of x₀ * FreeMonoid.of x₁
    ((1 : TauCeti.WordSeries MultipleZeta.HoffmanLetter ℚ) +
        a • TauCeti.WordSeries.X x₀ + (TauCeti.WordSeries.X x₀) ^ 2) * g =
      TauCeti.WordSeries.X x₀ * TauCeti.WordSeries.X x₁ ∧
    TauCeti.WordSeries.coeff w
        (g + TauCeti.WordSeries.X x₀ * g + (TauCeti.WordSeries.X x₀) ^ 2 * g) = -1 ∧
    TauCeti.WordSeries.coeff w
        (TauCeti.WordSeries.X x₀ * TauCeti.WordSeries.X x₁ :
          TauCeti.WordSeries MultipleZeta.HoffmanLetter ℚ) = 0 ∧
    TauCeti.WordSeries.coeff w
        (g + TauCeti.WordSeries.X x₀ * g + (TauCeti.WordSeries.X x₀) ^ 2 * g) ≠
      TauCeti.WordSeries.coeff w (TauCeti.WordSeries.X x₀ * TauCeti.WordSeries.X x₁) := by
  dsimp only
  set x₀ : MultipleZeta.HoffmanLetter := .x
  set x₁ : MultipleZeta.HoffmanLetter := .y
  set g := duffingLinearGen x₀ x₁ (-1 : ℚ) (-1)
  set w : FreeMonoid MultipleZeta.HoffmanLetter :=
    FreeMonoid.of x₀ * FreeMonoid.of x₀ * FreeMonoid.of x₁
  have hsol : ((1 : TauCeti.WordSeries MultipleZeta.HoffmanLetter ℚ) +
      (2 : ℚ) • TauCeti.WordSeries.X x₀ + (TauCeti.WordSeries.X x₀) ^ 2) * g =
      TauCeti.WordSeries.X x₀ * TauCeti.WordSeries.X x₁ := by
    have h := (polyStiffnessGen_linear_exact (R := ℚ) x₀ x₁ 2 3 [(-1, 1), (-1, 1)]).2
    rw [duffing_polyStiffnessGenTerm_zero, factoredLinearDenom_def] at h
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, pow_one, mul_one,
      show 2 - 1 = 1 from rfl, monomial_of_mul_of] at h
    rwa [duffingQuadDenom_factor x₀ (2 : ℚ) (-1) (-1) (by norm_num) (by norm_num)] at h
  have hsplit : g + TauCeti.WordSeries.X x₀ * g + (TauCeti.WordSeries.X x₀) ^ 2 * g =
      TauCeti.WordSeries.X x₀ * TauCeti.WordSeries.X x₁ - TauCeti.WordSeries.X x₀ * g := by
    rw [← hsol, add_mul, add_mul, one_mul, smul_mul_assoc, two_smul]; abel
  have hrhs0 : TauCeti.WordSeries.coeff w
      (TauCeti.WordSeries.X x₀ * TauCeti.WordSeries.X x₁ :
        TauCeti.WordSeries MultipleZeta.HoffmanLetter ℚ) = 0 := by
    rw [← monomial_of_mul_of, TauCeti.WordSeries.coeff_monomial]
    have hne : w ≠ FreeMonoid.of x₀ * FreeMonoid.of x₁ := by
      intro h; have := congrArg (fun u : FreeMonoid MultipleZeta.HoffmanLetter ↦ u.toList.length) h
      simp [w, FreeMonoid.toList_mul] at this
    rw [ite_eq_right hne]
  have hcg : TauCeti.WordSeries.coeff w (TauCeti.WordSeries.X x₀ * g) = 1 := by
    rw [coeff_X_mul (R := ℚ)]
    have hto : w.toList = x₀ :: [x₀, x₁] := rfl
    rw [hto]; simp only [↓reduceIte, g, duffingLinearGen_eq]
    rw [coeff_mul_X (R := ℚ)]
    have hrev : (FreeMonoid.ofList [x₀, x₁]).toList.reverse = x₁ :: [x₀] := rfl
    rw [hrev]; simp only [↓reduceIte]
    have hof : FreeMonoid.ofList ([x₀] : List MultipleZeta.HoffmanLetter).reverse =
        FreeMonoid.of x₀ := rfl
    rw [hof, TauCeti.WordSeries.coeff_mul,
      Finset.sum_eq_single (FreeMonoid.of x₀, (1 : FreeMonoid MultipleZeta.HoffmanLetter))]
    · rw [coeff_mul_X (R := ℚ)]; simp [resolvent_coeff]
    · intro p hp hpne
      have hmul := congrArg FreeMonoid.toList (Finset.mem_mulAntidiagonal.mp hp)
      rw [FreeMonoid.toList_mul, FreeMonoid.toList_of] at hmul
      cases hp1l : p.1.toList with
      | nil =>
        have hp1 : p.1 = 1 := FreeMonoid.toListEquiv.injective hp1l
        rw [hp1, coeff_mul_X (R := ℚ)]; simp
      | cons c rest =>
        rw [hp1l, List.cons_append, List.cons.injEq, List.append_eq_nil_iff] at hmul
        rcases hmul with ⟨rfl, rfl, hp2⟩
        exfalso; apply hpne; rw [Prod.mk.injEq]
        exact ⟨FreeMonoid.toListEquiv.injective hp1l, FreeMonoid.toListEquiv.injective hp2⟩
    · intro hnot; exact False.elim (hnot (Finset.mem_mulAntidiagonal.mpr (mul_one _)))
  have hval : TauCeti.WordSeries.coeff w
      (g + TauCeti.WordSeries.X x₀ * g + (TauCeti.WordSeries.X x₀) ^ 2 * g) = -1 := by
    rw [hsplit, sub_eq_add_neg, TauCeti.WordSeries.coeff_add, TauCeti.WordSeries.coeff_neg,
      hrhs0, hcg]; norm_num
  refine ⟨hsol, hval, hrhs0, ?_⟩
  rw [hval, hrhs0]; norm_num

end AsymmetricDuffingGen

end Papers.arxiv_2209_05169
