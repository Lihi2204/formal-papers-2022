module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Kaleyski, Kjetil Nesheim,
   Pantelimon Stănică, "An infinite family of 0-APN monomials with two parameters",
   arXiv:2211.13485 (v2), https://arxiv.org/abs/2211.13485. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Popcount
public import PaperLib.FieldTheory.Finite.DifferentialUniformity
public import PaperLib.FieldTheory.Finite.PermutationPolynomial

/-!
# Preliminaries, $0$-APN Functions, and Two-Parameter Exponents

Core definitions and foundational equivalences for vectorial Boolean functions on $\mathbb{F}_{2^n}$
(`GaloisField 2 n`) over canonical `PaperLib` carriers (`FiniteField.univariatePoly`,
`FiniteField.algebraicDegree`, `Function.diffTableCount`, `Function.differentialUniformity`,
`Function.IsAPN`), pointwise $x_0$-APN and $0$-APN functions, the two-parameter exponent family
$e(l, k) = \sum_{j=0}^{l-1} 2^{jk}$, and the six classical infinite families of APN monomials over
$\mathbb{F}_{2^n}$.

## Main declarations

* `Papers.«arxiv-2211.13485».monomialFun`,
  `Papers.«arxiv-2211.13485».existsUnique_univariate_poly`,
  `Papers.«arxiv-2211.13485».univariatePoly_monomialFun`,
  `Papers.«arxiv-2211.13485».algebraicDegree_monomialFun`: power functions, unique univariate
  polynomial representation of degree below $2^n$ via `FiniteField.univariatePoly`, and monomial
  algebraic degree via `FiniteField.algebraicDegree` and `Nat.popcount`.
* `Papers.«arxiv-2211.13485».diffTableCount_eq_card_add`,
  `Papers.«arxiv-2211.13485».even_diffTableCount`,
  `Papers.«arxiv-2211.13485».two_le_differentialUniformity_galoisField`,
  `Papers.«arxiv-2211.13485».isAPN_galoisField_iff_differentialUniformity_eq_two`:
  characteristic-two differential fiber counts `Function.diffTableCount`, evenness of
  nonzero-direction fibers, lower bound $2 \le \Delta(F)$, and APN characterization on
  `GaloisField 2 n`.
* `Papers.«arxiv-2211.13485».IsPointAPN`, `Papers.«arxiv-2211.13485».IsZeroAPN`,
  `Papers.«arxiv-2211.13485».isAPN_iff_forall_isPointAPN`,
  `Papers.«arxiv-2211.13485».isZeroAPN_of_isAPN`,
  `Papers.«arxiv-2211.13485».isPointAPN_monomialFun_iff_of_ne_zero`,
  `Papers.«arxiv-2211.13485».isZeroAPN_monomialFun_iff`: pointwise $x_0$-APN and $0$-APN predicates,
  equivalence of `Function.IsAPN` with pointwise $x_0$-APN at all points, nonzero scaling invariance
  for monomials, and reduction of monomial $0$-APN-ness to roots of $x^d + (x + 1)^d + 1 = 0$.
* `Papers.«arxiv-2211.13485».expFamily`, `Papers.«arxiv-2211.13485».goldExp`,
  `Papers.«arxiv-2211.13485».kasamiExp`, `Papers.«arxiv-2211.13485».welchExp`,
  `Papers.«arxiv-2211.13485».evenNihoExp`, `Papers.«arxiv-2211.13485».oddNihoExp`,
  `Papers.«arxiv-2211.13485».inverseExp`, `Papers.«arxiv-2211.13485».dobbertinExp`:
  the two-parameter exponent $e(l, k) = \sum_{j=0}^{l-1} 2^{jk}$ and the classical APN monomial
  exponent families.

## Source correspondence

* `main.tex` (`arXiv:2211.13485v2`):
  * Section 2 (`main.tex:258-325`), `\label{tableMonomials}` (`main.tex:288-312`) — Preliminaries,
    univariate representation, algebraic degree, differential uniformity, APN, $x_0$-APN, and known
    APN monomial families.
  * Section 3, Definition 3.1 (`main.tex:334-345`) — Exponent family $e(l, k)$ and geometric-series
    closed form.
-/

public section

namespace Papers.arxiv_2211_13485

open Polynomial

private theorem natCard_galoisField_two {n : ℕ} (hn : 0 < n) :
    Nat.card (GaloisField 2 n) = 2 ^ n :=
  GaloisField.card 2 n hn.ne'

private theorem charP_galoisField_two (n : ℕ) : CharP (GaloisField 2 n) 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) (GaloisField 2 n)).injective 2

private theorem add_self_galoisField_two {n : ℕ} (x : GaloisField 2 n) : x + x = 0 := by
  let _ := charP_galoisField_two n
  exact CharTwo.add_self_eq_zero x

private theorem even_card_of_involutive_no_fixed {α : Type*} (f : α → α) :
    ∀ (s : Finset α), (∀ x ∈ s, f x ∈ s) → (∀ x ∈ s, f (f x) = x) →
      (∀ x ∈ s, f x ≠ x) → Even s.card := by
  classical
  intro s
  induction hcard : s.card using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    intro hmem hinv hne
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · subst hcard; exact Even.zero
    · have hfx : f x ∈ s := hmem x hx
      have hfx_ne : f x ≠ x := hne x hx
      let s' : Finset α := (s.erase (f x)).erase x
      have hx_er : x ∈ s.erase (f x) := Finset.mem_erase.mpr ⟨hfx_ne.symm, hx⟩
      have hcard' : s.card = s'.card + 2 := by
        have h1 : (s.erase (f x)).card + 1 = s.card := Finset.card_erase_add_one hfx
        have h2 : s'.card + 1 = (s.erase (f x)).card := Finset.card_erase_add_one hx_er
        omega
      have hs'_mem : ∀ y ∈ s', f y ∈ s' := by
        intro y hy
        have hy1 : y ≠ x ∧ y ∈ s.erase (f x) := Finset.mem_erase.mp hy
        have hy2 : y ≠ f x ∧ y ∈ s := Finset.mem_erase.mp hy1.2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem y hy2.2⟩⟩
        · intro hfy_eq
          apply hy2.1
          rw [← hinv y hy2.2, hfy_eq]
        · intro hfy_eq
          apply hy1.1
          rw [← hinv y hy2.2, hfy_eq, hinv x hx]
      have hs'_inv : ∀ y ∈ s', f (f y) = y := fun y hy ↦
        hinv y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      have hs'_ne : ∀ y ∈ s', f y ≠ y := fun y hy ↦
        hne y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      have heven' : Even s'.card := ih s'.card (by omega) s' rfl hs'_mem hs'_inv hs'_ne
      rw [← hcard, hcard']
      exact heven'.add ⟨1, rfl⟩

/-! ### Power functions, univariate polynomial representation, and algebraic degree -/

/-- The monomial (power) function $x \mapsto x^d$ over $\mathbb{F}_{2^n}$. -/
noncomputable def monomialFun (n d : ℕ) (x : GaloisField 2 n) : GaloisField 2 n := x ^ d

lemma monomialFun_def (n d : ℕ) :
    monomialFun n d = fun x : GaloisField 2 n ↦ x ^ d := by rfl

@[simp, grind =]
theorem monomialFun_apply (n d : ℕ) (x : GaloisField 2 n) :
    monomialFun n d x = x ^ d := by rfl

/-- For $0 < n$, `FiniteField.univariatePoly F` has degree strictly below $2^n$. -/
private lemma degree_univariatePoly_lt {n : ℕ} (hn : 0 < n)
    (F : GaloisField 2 n → GaloisField 2 n) :
    (FiniteField.univariatePoly F).degree < ((2 ^ n : ℕ) : WithBot ℕ) := by
  simpa [natCard_galoisField_two hn] using FiniteField.degree_univariatePoly_lt F

/-- Every $(n, n)$-function $F : \mathbb{F}_{2^n} \to \mathbb{F}_{2^n}$ ($0 < n$) admits a unique
univariate polynomial representation $P \in \mathbb{F}_{2^n}[X]$ of degree strictly below $2^n$. -/
theorem existsUnique_univariate_poly {n : ℕ} (hn : 0 < n)
    (F : GaloisField 2 n → GaloisField 2 n) :
    ∃! P : (GaloisField 2 n)[X],
      P.degree < ((2 ^ n : ℕ) : WithBot ℕ) ∧ ∀ x : GaloisField 2 n, P.eval x = F x := by
  refine ⟨FiniteField.univariatePoly F,
    ⟨degree_univariatePoly_lt hn F, FiniteField.eval_univariatePoly F⟩, ?_⟩
  rintro P ⟨hdeg, heval⟩
  refine FiniteField.eq_univariatePoly_of_natDegree_lt ?_ heval
  rw [natCard_galoisField_two hn]
  by_cases hP0 : P = 0
  · rw [hP0, natDegree_zero]
    exact Nat.two_pow_pos n
  · rw [degree_eq_natDegree hP0] at hdeg
    exact WithBot.coe_lt_coe.mp hdeg

/-- For $0 < n$ and $d < 2^n$, the canonical univariate polynomial of $x \mapsto x^d$ is $X^d$. -/
theorem univariatePoly_monomialFun {n d : ℕ} (hn : 0 < n) (hd : d < 2 ^ n) :
    FiniteField.univariatePoly (monomialFun n d) = X ^ d := by
  have heq : monomialFun n d = fun x : GaloisField 2 n ↦ (1 : GaloisField 2 n) * x ^ d := by
    funext x
    simp
  rw [heq, FiniteField.univariatePoly_monomial_pow 1 (natCard_galoisField_two hn ▸ hd),
    C_1, one_mul]

/-- For $0 < n$ and $d < 2^n$, the algebraic degree of $x \mapsto x^d$ equals `d.popcount`. -/
@[simp]
theorem algebraicDegree_monomialFun {n d : ℕ} (hn : 0 < n) (hd : d < 2 ^ n) :
    FiniteField.algebraicDegree (monomialFun n d) = d.popcount := by
  have heq : monomialFun n d = fun x : GaloisField 2 n ↦ (1 : GaloisField 2 n) * x ^ d := by
    funext x
    simp
  rw [heq, FiniteField.algebraicDegree_monomial_eq one_ne_zero (natCard_galoisField_two hn ▸ hd),
    FiniteField.binaryWeight_def, ← Nat.popcount_eq_length_bitIndices]

/-! ### Differential uniformity and APN functions on $\mathbb{F}_{2^n}$ -/

/-- Over $\mathbb{F}_{2^n}$, `Function.diffTableCount F a b` counts solutions
$x \in \mathbb{F}_{2^n}$ to $F(a + x) + F(x) = b$. -/
theorem diffTableCount_eq_card_add {n : ℕ} (F : GaloisField 2 n → GaloisField 2 n)
    (a b : GaloisField 2 n) :
    Function.diffTableCount F a b = Nat.card {x : GaloisField 2 n // F (a + x) + F x = b} := by
  let _ := charP_galoisField_two n
  rw [Function.diffTableCount_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
  rw [Function.addDeriv_eq_add_charTwo, add_comm x a]

/-- For $a \ne 0$, the differential solution count `Function.diffTableCount F a b` over
$\mathbb{F}_{2^n}$ is always even, because translation by $a$ is a fixed-point-free involution on
the solution set. -/
theorem even_diffTableCount {n : ℕ} (F : GaloisField 2 n → GaloisField 2 n)
    {a : GaloisField 2 n} (ha : a ≠ 0) (b : GaloisField 2 n) :
    Even (Function.diffTableCount F a b) := by
  classical
  let _ := Fintype.ofFinite (GaloisField 2 n)
  rw [diffTableCount_eq_card_add, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine even_card_of_involutive_no_fixed (fun x ↦ a + x)
    (Finset.univ.filter fun x ↦ F (a + x) + F x = b) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hadd : a + (a + x) = x := by
      rw [← add_assoc, add_self_galoisField_two, zero_add]
    rw [hadd, add_comm (F x) (F (a + x)), hx]
  · intro x _
    rw [← add_assoc, add_self_galoisField_two, zero_add]
  · intro x _ h
    apply ha
    calc
      a = (a + x) + x := by rw [add_assoc, add_self_galoisField_two, add_zero]
      _ = x + x := by rw [h]
      _ = 0 := add_self_galoisField_two x

/-- Every mapping $F : \mathbb{F}_{2^n} \to \mathbb{F}_{2^n}$ satisfies
$2 \le \mathrm{differentialUniformity}(F)$. -/
theorem two_le_differentialUniformity_galoisField {n : ℕ}
    (F : GaloisField 2 n → GaloisField 2 n) :
    2 ≤ Function.differentialUniformity F := by
  let _ := charP_galoisField_two n
  exact Function.two_le_differentialUniformity CharTwo.add_self_eq_zero CharTwo.add_self_eq_zero F

/-- Over $\mathbb{F}_{2^n}$, `Function.IsAPN F` holds if and only if
`Function.differentialUniformity F = 2`. -/
theorem isAPN_galoisField_iff_differentialUniformity_eq_two {n : ℕ}
    {F : GaloisField 2 n → GaloisField 2 n} :
    Function.IsAPN F ↔ Function.differentialUniformity F = 2 := by
  simp only [Function.isAPN_iff, Function.isDiffUniform_iff]
  exact ⟨And.right, fun h ↦ ⟨inferInstance, h⟩⟩

/-! ### Pointwise $x_0$-APN and $0$-APN functions -/

/-- A function $F : \mathbb{F}_{2^n} \to \mathbb{F}_{2^n}$ is $x_0$-APN at
$x_0 \in \mathbb{F}_{2^n}$ if every $y, z \in \mathbb{F}_{2^n}$ satisfying
$F(x_0) + F(y) + F(z) + F(x_0 + y + z) = 0$ satisfies $(x_0 + y)(x_0 + z)(y + z) = 0$. -/
def IsPointAPN {n : ℕ} (F : GaloisField 2 n → GaloisField 2 n)
    (x₀ : GaloisField 2 n) : Prop :=
  ∀ y z : GaloisField 2 n,
    F x₀ + F y + F z + F (x₀ + y + z) = 0 → (x₀ + y) * (x₀ + z) * (y + z) = 0

lemma isPointAPN_def {n : ℕ} (F : GaloisField 2 n → GaloisField 2 n) (x₀ : GaloisField 2 n) :
    IsPointAPN F x₀ = ∀ y z : GaloisField 2 n,
      F x₀ + F y + F z + F (x₀ + y + z) = 0 → (x₀ + y) * (x₀ + z) * (y + z) = 0 := by rfl

@[simp]
theorem isPointAPN_iff {n : ℕ} {F : GaloisField 2 n → GaloisField 2 n} {x₀ : GaloisField 2 n} :
    IsPointAPN F x₀ ↔ ∀ y z : GaloisField 2 n,
      F x₀ + F y + F z + F (x₀ + y + z) = 0 → (x₀ + y) * (x₀ + z) * (y + z) = 0 := by
  rw [isPointAPN_def]

/-- A function $F : \mathbb{F}_{2^n} \to \mathbb{F}_{2^n}$ is $0$-APN if it is $x_0$-APN at
$x_0 = 0$. -/
def IsZeroAPN {n : ℕ} (F : GaloisField 2 n → GaloisField 2 n) : Prop :=
  IsPointAPN F 0

lemma isZeroAPN_def {n : ℕ} (F : GaloisField 2 n → GaloisField 2 n) :
    IsZeroAPN F = IsPointAPN F 0 := by rfl

@[simp]
theorem isZeroAPN_iff {n : ℕ} {F : GaloisField 2 n → GaloisField 2 n} :
    IsZeroAPN F ↔ ∀ y z : GaloisField 2 n,
      F 0 + F y + F z + F (y + z) = 0 → y * z * (y + z) = 0 := by
  simp [isZeroAPN_def]

/-- A function $F : \mathbb{F}_{2^n} \to \mathbb{F}_{2^n}$ is APN if and only if it is $x_0$-APN
for every $x_0 \in \mathbb{F}_{2^n}$. -/
theorem isAPN_iff_forall_isPointAPN {n : ℕ} {F : GaloisField 2 n → GaloisField 2 n} :
    Function.IsAPN F ↔ ∀ x₀ : GaloisField 2 n, IsPointAPN F x₀ := by
  let _ := charP_galoisField_two n
  have hprod_iff : ∀ x₀ y z : GaloisField 2 n,
      (x₀ + y) * (x₀ + z) * (y + z) = 0 ↔ x₀ = y ∨ x₀ = z ∨ y = z := by
    intro x₀ y z
    rw [mul_eq_zero, mul_eq_zero, CharTwo.add_eq_zero, CharTwo.add_eq_zero, CharTwo.add_eq_zero,
      or_assoc]
  rw [Function.isAPN_iff_add_eq_zero CharTwo.add_self_eq_zero CharTwo.add_self_eq_zero]
  refine ⟨fun h x₀ y z hsum ↦ (hprod_iff x₀ y z).mpr ((h x₀ y z).mp hsum), fun h x₀ y z ↦
    ⟨fun hsum ↦ (hprod_iff x₀ y z).mp (h x₀ y z hsum), ?_⟩⟩
  rintro (rfl | rfl | rfl)
  · rw [add_self_galoisField_two, zero_add, add_self_galoisField_two, zero_add,
      add_self_galoisField_two]
  · rw [show x₀ + y + x₀ = y + (x₀ + x₀) by abel, add_self_galoisField_two, add_zero,
      show F x₀ + F y + F x₀ + F y = (F x₀ + F x₀) + (F y + F y) by abel,
      add_self_galoisField_two, add_self_galoisField_two, add_zero]
  · rw [add_assoc x₀ y y, add_self_galoisField_two, add_zero,
      show F x₀ + F y + F y + F x₀ = (F x₀ + F x₀) + (F y + F y) by abel,
      add_self_galoisField_two, add_self_galoisField_two, add_zero]

/-- Every APN function over $\mathbb{F}_{2^n}$ is $0$-APN. -/
theorem isZeroAPN_of_isAPN {n : ℕ} {F : GaloisField 2 n → GaloisField 2 n} (h : Function.IsAPN F) :
    IsZeroAPN F :=
  isAPN_iff_forall_isPointAPN.mp h 0

/-- If a monomial $x \mapsto x^d$ is $x_0$-APN for some $x_0 \ne 0$, then it is $x_1$-APN for
every $x_1 \ne 0$. -/
theorem isPointAPN_monomialFun_iff_of_ne_zero {n d : ℕ}
    {x₀ x₁ : GaloisField 2 n} (hx₀ : x₀ ≠ 0) (hx₁ : x₁ ≠ 0) :
    IsPointAPN (monomialFun n d) x₀ ↔ IsPointAPN (monomialFun n d) x₁ := by
  suffices ∀ {u v : GaloisField 2 n}, u ≠ 0 → v ≠ 0 →
      IsPointAPN (monomialFun n d) u → IsPointAPN (monomialFun n d) v from
    ⟨this hx₀ hx₁, this hx₁ hx₀⟩
  intro u v hu hv h y z hsum
  let c := u * v⁻¹
  have hc : c ≠ 0 := mul_ne_zero hu (inv_ne_zero hv)
  have hcv : c * v = u := inv_mul_cancel_right₀ hv u
  have hscale : (monomialFun n d) u + (monomialFun n d) (c * y) +
      (monomialFun n d) (c * z) + (monomialFun n d) (u + c * y + c * z) = 0 := by
    simp only [monomialFun_apply] at hsum ⊢
    have hlin : u + c * y + c * z = c * (v + y + z) := by
      rw [← hcv]; ring
    rw [hlin, ← hcv]
    calc
      (c * v) ^ d + (c * y) ^ d + (c * z) ^ d + (c * (v + y + z)) ^ d
        = c ^ d * (v ^ d + y ^ d + z ^ d + (v + y + z) ^ d) := by
            simp only [mul_pow]; ring
      _ = 0 := by rw [hsum, mul_zero]
  have hprod := h (c * y) (c * z) hscale
  have hfac : (u + c * y) * (u + c * z) * (c * y + c * z) =
      c ^ 3 * ((v + y) * (v + z) * (y + z)) := by
    rw [← hcv]; ring
  rw [hfac] at hprod
  exact (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero 3 hc)

/-- Over $\mathbb{F}_2$ (`n = 1`), every function $F : \mathbb{F}_2 \to \mathbb{F}_2$ is $x_0$-APN
at every point $x_0$. -/
theorem isPointAPN_of_eq_one (F : GaloisField 2 1 → GaloisField 2 1)
    (x₀ : GaloisField 2 1) : IsPointAPN F x₀ := by
  classical
  let _ := Fintype.ofFinite (GaloisField 2 1)
  intro y z _
  have hcard : Fintype.card (GaloisField 2 1) = 2 := by
    rw [← Nat.card_eq_fintype_card, natCard_galoisField_two Nat.one_pos, pow_one]
  let f : Fin 3 → GaloisField 2 1 := ![x₀, y, z]
  have hlt : Fintype.card (GaloisField 2 1) < Fintype.card (Fin 3) := by simp [hcard]
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  fin_cases i <;> fin_cases j <;> simp_all [f, add_self_galoisField_two]

/-- Over $\mathbb{F}_2$ (`n = 1`), every function $F : \mathbb{F}_2 \to \mathbb{F}_2$ is $0$-APN. -/
theorem isZeroAPN_of_eq_one (F : GaloisField 2 1 → GaloisField 2 1) : IsZeroAPN F :=
  isPointAPN_of_eq_one F 0

/-- For $0 < d$, a monomial $x \mapsto x^d$ over $\mathbb{F}_{2^n}$ is $0$-APN if and only if
every solution $x \in \mathbb{F}_{2^n}$ to $x^d + (x + 1)^d + 1 = 0$ satisfies $x = 0$ or
$x = 1$. -/
theorem isZeroAPN_monomialFun_iff {n d : ℕ} (hd : 0 < d) :
    IsZeroAPN (monomialFun n d) ↔
      ∀ x : GaloisField 2 n, x ^ d + (x + 1) ^ d + 1 = 0 → x = 0 ∨ x = 1 := by
  rw [isZeroAPN_iff]
  simp only [monomialFun_apply, zero_pow hd.ne', zero_add]
  constructor
  · intro h x hx
    have hx' : x ^ d + 1 ^ d + (x + 1) ^ d = 0 := by
      rw [one_pow, add_right_comm]
      exact hx
    have hprod := h x 1 hx'
    rw [mul_one] at hprod
    rcases mul_eq_zero.mp hprod with rfl | hx1
    · exact Or.inl rfl
    · right
      calc
        x = x + (1 + 1) := by rw [add_self_galoisField_two, add_zero]
        _ = (x + 1) + 1 := (add_assoc x 1 1).symm
        _ = 1 := by rw [hx1, zero_add]
  · intro h y z hsum
    by_cases hz : z = 0
    · simp [hz]
    · have hdiv : (y * z⁻¹) ^ d + (y * z⁻¹ + 1) ^ d + 1 = 0 := by
        have hzd : z ^ d ≠ 0 := pow_ne_zero d hz
        apply mul_right_cancel₀ hzd
        have h1 : (y * z⁻¹ + 1) * z = y + z := by
          rw [add_mul, one_mul, inv_mul_cancel_right₀ hz]
        calc
          ((y * z⁻¹) ^ d + (y * z⁻¹ + 1) ^ d + 1) * z ^ d
            = (y * z⁻¹ * z) ^ d + ((y * z⁻¹ + 1) * z) ^ d + z ^ d := by
                rw [add_mul, add_mul, one_mul, ← mul_pow, ← mul_pow]
          _ = y ^ d + z ^ d + (y + z) ^ d := by
                rw [inv_mul_cancel_right₀ hz, h1, add_right_comm]
          _ = 0 * z ^ d := by rw [hsum, zero_mul]
      rcases h (y * z⁻¹) hdiv with hy0 | hy1
      · have hy : y = 0 := by
          calc
            y = y * z⁻¹ * z := (inv_mul_cancel_right₀ hz y).symm
            _ = 0 := by rw [hy0, zero_mul]
        simp [hy]
      · have hyz : y = z := by
          calc
            y = y * z⁻¹ * z := (inv_mul_cancel_right₀ hz y).symm
            _ = z := by rw [hy1, one_mul]
        simp [hyz, add_self_galoisField_two]

/-! ### The two-parameter exponent family $e(l, k)$ and classical APN exponents -/

/-- The two-parameter exponent $e(l, k) = \sum_{j=0}^{l-1} 2^{jk}$. -/
def expFamily (l k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range l, 2 ^ (j * k)

lemma expFamily_def (l k : ℕ) :
    expFamily l k = ∑ j ∈ Finset.range l, 2 ^ (j * k) := by rfl

@[simp, grind =]
theorem expFamily_zero_left (k : ℕ) : expFamily 0 k = 0 := by
  simp [expFamily_def]

@[simp, grind =]
theorem expFamily_one_left (k : ℕ) : expFamily 1 k = 1 := by
  simp [expFamily_def]

theorem expFamily_succ_left (l k : ℕ) :
    expFamily (l + 1) k = expFamily l k + 2 ^ (l * k) := by
  rw [expFamily_def, expFamily_def, Finset.sum_range_succ]

theorem expFamily_succ_left' (l k : ℕ) :
    expFamily (l + 1) k = 1 + 2 ^ k * expFamily l k := by
  rw [expFamily_def, Finset.sum_range_succ', Nat.zero_mul, pow_zero, add_comm]
  congr 1
  rw [expFamily_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← pow_add, add_mul, one_mul, add_comm k (j * k)]

theorem expFamily_pos {l : ℕ} (hl : 0 < l) (k : ℕ) : 0 < expFamily l k := by
  rcases Nat.exists_eq_succ_of_ne_zero hl.ne' with ⟨m, rfl⟩
  rw [expFamily_succ_left']
  omega

/-- Geometric-series identity $(2^k - 1) e(l, k) = 2^{lk} - 1$. -/
theorem two_pow_sub_one_mul_expFamily (l k : ℕ) :
    (2 ^ k - 1) * expFamily l k = 2 ^ (l * k) - 1 := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [expFamily_succ_left, mul_add, ih]
    have hge1 : 1 ≤ 2 ^ (l * k) := Nat.one_le_two_pow
    have hge2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hpow : 2 ^ ((l + 1) * k) = 2 ^ k * 2 ^ (l * k) := by
      rw [add_mul, one_mul, pow_add, mul_comm]
    rw [hpow, Nat.sub_mul, one_mul]
    have hle : 2 ^ (l * k) ≤ 2 ^ k * 2 ^ (l * k) := Nat.le_mul_of_pos_left _ hge2
    omega

/-- Closed-form geometric-series representation $e(l, k) = \frac{2^{lk} - 1}{2^k - 1}$ for
$0 < k$. -/
theorem expFamily_eq_div {l k : ℕ} (hk : 0 < k) :
    expFamily l k = (2 ^ (l * k) - 1) / (2 ^ k - 1) := by
  have hpos : 0 < 2 ^ k - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow hk.ne')
  rw [← two_pow_sub_one_mul_expFamily l k, Nat.mul_div_cancel_left _ hpos]

/-- The Gold APN exponent $2^i + 1$. -/
def goldExp (i : ℕ) : ℕ := 2 ^ i + 1

lemma goldExp_def (i : ℕ) : goldExp i = 2 ^ i + 1 := by rfl

/-- The Kasami APN exponent $2^{2i} - 2^i + 1$. -/
def kasamiExp (i : ℕ) : ℕ := 2 ^ (2 * i) - 2 ^ i + 1

lemma kasamiExp_def (i : ℕ) : kasamiExp i = 2 ^ (2 * i) - 2 ^ i + 1 := by rfl

/-- The Welch APN exponent $2^t + 3$. -/
def welchExp (t : ℕ) : ℕ := 2 ^ t + 3

lemma welchExp_def (t : ℕ) : welchExp t = 2 ^ t + 3 := by rfl

/-- The even-parameter Niho APN exponent $2^t + 2^{t/2} - 1$ ($n = 2t + 1$, $t$ even). -/
def evenNihoExp (t : ℕ) : ℕ := 2 ^ t + 2 ^ (t / 2) - 1

lemma evenNihoExp_def (t : ℕ) : evenNihoExp t = 2 ^ t + 2 ^ (t / 2) - 1 := by rfl

/-- The odd-parameter Niho APN exponent $2^t + 2^{(3t+1)/2} - 1$ ($n = 2t + 1$, $t$ odd). -/
def oddNihoExp (t : ℕ) : ℕ := 2 ^ t + 2 ^ ((3 * t + 1) / 2) - 1

lemma oddNihoExp_def (t : ℕ) : oddNihoExp t = 2 ^ t + 2 ^ ((3 * t + 1) / 2) - 1 := by rfl

/-- The Inverse APN exponent $2^{2t} - 1$ ($n = 2t + 1$). -/
def inverseExp (t : ℕ) : ℕ := 2 ^ (2 * t) - 1

lemma inverseExp_def (t : ℕ) : inverseExp t = 2 ^ (2 * t) - 1 := by rfl

/-- The Dobbertin APN exponent $2^{4i} + 2^{3i} + 2^{2i} + 2^i - 1$ ($n = 5i$). -/
def dobbertinExp (i : ℕ) : ℕ :=
  2 ^ (4 * i) + 2 ^ (3 * i) + 2 ^ (2 * i) + 2 ^ i - 1

lemma dobbertinExp_def (i : ℕ) :
    dobbertinExp i = 2 ^ (4 * i) + 2 ^ (3 * i) + 2 ^ (2 * i) + 2 ^ i - 1 := by rfl

end Papers.arxiv_2211_13485

end
