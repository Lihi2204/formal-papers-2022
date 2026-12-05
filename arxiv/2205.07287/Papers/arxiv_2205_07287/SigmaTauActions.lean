module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lindsay N. Childs, "Skew left braces and
   the Yang-Baxter equation", arXiv:2205.07287v2, https://arxiv.org/abs/2205.07287v2. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.YangBaxter.SkewBrace

/-!
# $\sigma$ and $\tau$ Actions in Skew Left Braces

This module formalizes the foundational identities and permutation actions $\sigma$ and $\tau$
associated to a skew left brace $B = (B, +, \cdot)$ from Childs's self-contained proof,
under standard Lean axioms, modeled on `SkewLeftBrace` (`+` for $\cdot$ and `*` for $\circ$).

## Main declarations

- `Papers.arxiv_2205_07287.mul_zero_of_skewDistrib`,
  `Papers.arxiv_2205_07287.common_identity_of_skewDistrib`,
  `Papers.arxiv_2205_07287.zero_mul_of_skewDistrib`,
  `Papers.arxiv_2205_07287.mul_zero_eq`, `Papers.arxiv_2205_07287.one_eq_zero'`,
  `Papers.arxiv_2205_07287.zero_mul_eq`: common identity $1 = 0$ from skew left distributivity.
- `Papers.arxiv_2205_07287.sigma_mul_tau`, `Papers.arxiv_2205_07287.toBraidSolution_mul_eq`:
  factorization $\sigma_x(y) \cdot \tau_y(x) = x \cdot y$ and its pair formulation for $R$.
- `Papers.arxiv_2205_07287.neg_add_mul_neg_sub`,
  `Papers.arxiv_2205_07287.neg_add_mul_neg_add_neg`: additive-inverse identity
  $-a + a \cdot (-b) - a = -(a \cdot b)$.
- `Papers.arxiv_2205_07287.sigma_mul`, `Papers.arxiv_2205_07287.sigma_one`,
  `Papers.arxiv_2205_07287.sigma_inv_cancel`, `Papers.arxiv_2205_07287.sigma_cancel_inv`,
  `Papers.arxiv_2205_07287.injective_sigma`, `Papers.arxiv_2205_07287.bijective_sigma`,
  `Papers.arxiv_2205_07287.sigmaPerm`, `Papers.arxiv_2205_07287.sigmaPermHom`:
  bijectivity of $\sigma_x$ and homomorphism property $\sigma : (B, \cdot) \to \mathrm{Perm}(B)$.
- `Papers.arxiv_2205_07287.sigma_mul_iff_skewDistrib`,
  `Papers.arxiv_2205_07287.skewLeftBraceOfSigmaMul`: equivalence between the $\sigma$ action
  law and the skew left brace compatibility axiom.
- `Papers.arxiv_2205_07287.sigma_mul_right`, `Papers.arxiv_2205_07287.tau_mul`,
  `Papers.arxiv_2205_07287.tau_one`, `Papers.arxiv_2205_07287.tau_inv_cancel`,
  `Papers.arxiv_2205_07287.tau_cancel_inv`, `Papers.arxiv_2205_07287.injective_tau`,
  `Papers.arxiv_2205_07287.bijective_tau`, `Papers.arxiv_2205_07287.tauPerm`,
  `Papers.arxiv_2205_07287.tauPermOpHom`, `Papers.arxiv_2205_07287.tauPermAntiHom`:
  right-product rule for $\sigma$, bijectivity of $\tau_y$, and anti-homomorphism property
  $\tau : (B, \cdot) \to \mathrm{Perm}(B)$.

## Source correspondence

All references are to `main.tex`:
- Lines 31–34 (Section 1): common identity $1 = 0$ (`mul_zero_of_skewDistrib`,
  `common_identity_of_skewDistrib`, `zero_mul_of_skewDistrib`, `mul_zero_eq`, `one_eq_zero'`).
- Lines 45–55, 67–73 (Section 2): definitions and factorization properties of $\sigma$, $\tau$,
  and $R$ (`sigma_mul_tau`, `toBraidSolution_mul_eq`).
- Lines 133–144 (Lemma 1): `-a + a * (-b) - a = -(a * b)` (`neg_add_mul_neg_sub`,
  `neg_add_mul_neg_add_neg`).
- Lines 148–162 (Proposition 1): $\sigma_{x \cdot y}(z) = \sigma_x(\sigma_y(z))$ (`sigma_mul`,
  `sigma_one`, `sigma_inv_cancel`, `sigma_cancel_inv`, `injective_sigma`, `bijective_sigma`,
  `sigmaPerm`, `sigmaPermHom`).
- Lines 164–166 (Section 2 parenthetical note): Guarnieri--Vendramin equivalence between the
  $\sigma$-homomorphism identity and skew left distributivity (`sigma_mul_iff_skewDistrib`,
  `skewLeftBraceOfSigmaMul`).
- Lines 170–195 (Proposition 2): $\tau_{y \cdot z}(x) = \tau_z(\tau_y(x))$ (`sigma_mul_right`,
  `tau_mul`, `tau_one`, `tau_inv_cancel`, `tau_cancel_inv`, `injective_tau`, `bijective_tau`,
  `tauPerm`, `tauPermOpHom`, `tauPermAntiHom`).
-/

@[expose] public section

namespace Papers.arxiv_2205_07287

section CommonIdentity

/-- Under the skew left brace compatibility law $x \cdot (y + z) = x \cdot y - x + x \cdot z$ on
a type $B$ with additive and multiplicative group structures, right multiplication by $0$ fixes
every element: $a \cdot 0 = a$. -/
theorem mul_zero_of_skewDistrib {B : Type*} [AddGroup B] [Group B]
    (hcompat : ∀ x y z : B, x * (y + z) = x * y - x + x * z) (a : B) : a * 0 = a := by
  have h := hcompat a 0 0
  rw [add_zero] at h
  have h0 : 0 + a * 0 = a * 0 - a + a * 0 := by rw [zero_add]; exact h
  exact sub_eq_zero.mp (add_right_cancel h0).symm

/-- Under the skew left brace compatibility law $x \cdot (y + z) = x \cdot y - x + x \cdot z$, the
multiplicative and additive identity elements coincide: $(1 : B) = 0$. -/
theorem common_identity_of_skewDistrib {B : Type*} [AddGroup B] [Group B]
    (hcompat : ∀ x y z : B, x * (y + z) = x * y - x + x * z) : (1 : B) = 0 := by
  have h := mul_zero_of_skewDistrib hcompat (1 : B)
  rw [one_mul] at h
  exact h.symm

/-- Under the skew left brace compatibility law $x \cdot (y + z) = x \cdot y - x + x \cdot z$,
left multiplication by $0$ fixes every element: $0 \cdot a = a$. -/
theorem zero_mul_of_skewDistrib {B : Type*} [AddGroup B] [Group B]
    (hcompat : ∀ x y z : B, x * (y + z) = x * y - x + x * z) (a : B) : 0 * a = a := by
  rw [← common_identity_of_skewDistrib hcompat, one_mul]

/-- In any skew left brace $B$, $a \cdot 0 = a$, derived directly from `SkewLeftBrace.mul_add`. -/
theorem mul_zero_eq {B : Type*} [SkewLeftBrace B] (a : B) : a * 0 = a :=
  mul_zero_of_skewDistrib SkewLeftBrace.mul_add a

/-- In any skew left brace $B$, $(1 : B) = 0$, derived directly from `SkewLeftBrace.mul_add`. -/
theorem one_eq_zero' {B : Type*} [SkewLeftBrace B] : (1 : B) = 0 :=
  common_identity_of_skewDistrib SkewLeftBrace.mul_add

/-- In any skew left brace $B$, $0 \cdot a = a$, derived directly from `SkewLeftBrace.mul_add`. -/
theorem zero_mul_eq {B : Type*} [SkewLeftBrace B] (a : B) : 0 * a = a :=
  zero_mul_of_skewDistrib SkewLeftBrace.mul_add a

end CommonIdentity

section Factorization

/-- Fundamental factorization $\sigma_x(y) \cdot \tau_y(x) = x \cdot y$ in a skew left brace $B$,
for `SkewLeftBrace.lambdaFun` and `SkewLeftBrace.rhoFun`. -/
theorem sigma_mul_tau {B : Type*} [SkewLeftBrace B] (x y : B) :
    SkewLeftBrace.lambdaFun x y * SkewLeftBrace.rhoFun y x = x * y := by
  rw [SkewLeftBrace.lambdaFun_apply, SkewLeftBrace.rhoFun_apply, mul_assoc (-x + x * y)⁻¹ x y,
    mul_inv_cancel_left]

/-- If `SkewLeftBrace.toBraidSolution` $B$ sends $(a, b)$ to $(s, t)$, then $s \cdot t = a \cdot b$.
-/
theorem toBraidSolution_mul_eq {B : Type*} [SkewLeftBrace B] (a b s t : B)
    (h : SkewLeftBrace.toBraidSolution B (a, b) = (s, t)) : s * t = a * b := by
  rw [SkewLeftBrace.toBraidSolution_apply, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  exact sigma_mul_tau a b

end Factorization

section SigmaAction

/-- Additive-inverse identity $-a + a \cdot (-b) - a = -(a \cdot b)$ in any skew left brace $B$,
established directly from `SkewLeftBrace.mul_add`. -/
theorem neg_add_mul_neg_sub {B : Type*} [SkewLeftBrace B] (a b : B) :
    -a + a * (-b) - a = -(a * b) := by
  have h1 (x y z : B) : x + -(x * y) + x * (y + z) = x * z := by
    rw [SkewLeftBrace.mul_add x y z]
    simp only [sub_eq_add_neg, add_assoc, neg_add_cancel_left, add_neg_cancel_left]
  have h2 := h1 a b (-b)
  rw [add_neg_cancel, mul_zero_eq a] at h2
  calc
    -a + a * (-b) - a = -a + (a + -(a * b) + a) - a := by rw [h2]
    _ = -(a * b) := by rw [← add_assoc (-a), neg_add_cancel_left, add_sub_cancel_right]

/-- Variant of `neg_add_mul_neg_sub` written with `+ (-a)`:
$-a + a \cdot (-b) + (-a) = -(a \cdot b)$. -/
theorem neg_add_mul_neg_add_neg {B : Type*} [SkewLeftBrace B] (a b : B) :
    -a + a * (-b) + (-a) = -(a * b) := by
  rw [← sub_eq_add_neg, neg_add_mul_neg_sub]

/-- Action law $\sigma_{x \cdot y}(z) = \sigma_x(\sigma_y(z))$ for `SkewLeftBrace.lambdaFun`,
proved directly from `SkewLeftBrace.mul_add` and `neg_add_mul_neg_sub`. -/
theorem sigma_mul {B : Type*} [SkewLeftBrace B] (x y z : B) :
    SkewLeftBrace.lambdaFun (x * y) z =
      SkewLeftBrace.lambdaFun x (SkewLeftBrace.lambdaFun y z) := by
  symm
  calc
    SkewLeftBrace.lambdaFun x (SkewLeftBrace.lambdaFun y z)
      = -x + x * (-y + y * z) := by simp only [SkewLeftBrace.lambdaFun_apply]
    _ = -x + (x * (-y) - x + x * (y * z)) := by rw [SkewLeftBrace.mul_add]
    _ = (-x + x * (-y) - x) + x * (y * z) := by simp only [sub_eq_add_neg, add_assoc]
    _ = -(x * y) + (x * y) * z := by rw [neg_add_mul_neg_sub x y, mul_assoc]
    _ = SkewLeftBrace.lambdaFun (x * y) z := by rw [SkewLeftBrace.lambdaFun_apply]

/-- Identity action $\sigma_1(z) = z$ for `SkewLeftBrace.lambdaFun`, derived directly from
`one_eq_zero'`. -/
theorem sigma_one {B : Type*} [SkewLeftBrace B] (z : B) :
    SkewLeftBrace.lambdaFun (1 : B) z = z := by
  rw [SkewLeftBrace.lambdaFun_apply, one_mul, one_eq_zero', neg_zero, zero_add]

/-- Left inverse cancellation $\sigma_{x^{-1}}(\sigma_x(z)) = z$ for `SkewLeftBrace.lambdaFun`.
-/
theorem sigma_inv_cancel {B : Type*} [SkewLeftBrace B] (x z : B) :
    SkewLeftBrace.lambdaFun x⁻¹ (SkewLeftBrace.lambdaFun x z) = z := by
  rw [← sigma_mul, inv_mul_cancel, sigma_one]

/-- Right inverse cancellation $\sigma_x(\sigma_{x^{-1}}(z)) = z$ for `SkewLeftBrace.lambdaFun`.
-/
theorem sigma_cancel_inv {B : Type*} [SkewLeftBrace B] (x z : B) :
    SkewLeftBrace.lambdaFun x (SkewLeftBrace.lambdaFun x⁻¹ z) = z := by
  rw [← sigma_mul, mul_inv_cancel, sigma_one]

/-- For every $x \in B$ in a skew left brace $B$, `SkewLeftBrace.lambdaFun` $x$ is injective. -/
theorem injective_sigma {B : Type*} [SkewLeftBrace B] (x : B) :
    Function.Injective (SkewLeftBrace.lambdaFun x) :=
  Function.LeftInverse.injective (sigma_inv_cancel x)

/-- For every $x \in B$ in a skew left brace $B$, `SkewLeftBrace.lambdaFun` $x$ is bijective. -/
theorem bijective_sigma {B : Type*} [SkewLeftBrace B] (x : B) :
    Function.Bijective (SkewLeftBrace.lambdaFun x) :=
  ⟨injective_sigma x, Function.RightInverse.surjective (sigma_cancel_inv x)⟩

/-- Permutation $\sigma_x \in \mathrm{Perm}(B)$ associated to $x \in B$ in a skew left brace $B$,
with underlying map `SkewLeftBrace.lambdaFun` $x$. -/
def sigmaPerm {B : Type*} [SkewLeftBrace B] (x : B) : Equiv.Perm B where
  toFun := SkewLeftBrace.lambdaFun x
  invFun := SkewLeftBrace.lambdaFun x⁻¹
  left_inv := sigma_inv_cancel x
  right_inv := sigma_cancel_inv x

/-- Definitional equality for `sigmaPerm`. -/
theorem sigmaPerm_def {B : Type*} [SkewLeftBrace B] (x : B) :
    sigmaPerm x =
      { toFun := SkewLeftBrace.lambdaFun x
        invFun := SkewLeftBrace.lambdaFun x⁻¹
        left_inv := sigma_inv_cancel x
        right_inv := sigma_cancel_inv x } := rfl

/-- Evaluation of `sigmaPerm` $x$ at $z \in B$: $\sigma_x(z) = \lambda_x(z)$. -/
@[simp, grind =]
theorem sigmaPerm_apply {B : Type*} [SkewLeftBrace B] (x z : B) :
    sigmaPerm x z = SkewLeftBrace.lambdaFun x z := rfl

/-- Evaluation of the inverse permutation `(sigmaPerm x).symm` at $z \in B$:
$\sigma_x^{-1}(z) = \lambda_{x^{-1}}(z)$. -/
@[simp, grind =]
theorem sigmaPerm_symm_apply {B : Type*} [SkewLeftBrace B] (x z : B) :
    (sigmaPerm x).symm z = SkewLeftBrace.lambdaFun x⁻¹ z := rfl

/-- `sigmaPerm` $1$ is the identity permutation on $B$. -/
theorem sigmaPerm_one {B : Type*} [SkewLeftBrace B] : sigmaPerm (1 : B) = 1 := by
  ext z
  exact sigma_one z

/-- Multiplicativity of `sigmaPerm`: $\sigma_{x \cdot y} = \sigma_x \circ \sigma_y$ in
$\mathrm{Perm}(B)$. -/
theorem sigmaPerm_mul {B : Type*} [SkewLeftBrace B] (x y : B) :
    sigmaPerm (x * y) = sigmaPerm x * sigmaPerm y := by
  ext z
  exact sigma_mul x y z

/-- Group homomorphism $\sigma : (B, \cdot) \to \mathrm{Perm}(B)$ sending $x$ to `sigmaPerm` $x$.
-/
def sigmaPermHom {B : Type*} [SkewLeftBrace B] : B →* Equiv.Perm B where
  toFun := sigmaPerm
  map_one' := sigmaPerm_one
  map_mul' := sigmaPerm_mul

/-- Definitional equality for `sigmaPermHom`. -/
theorem sigmaPermHom_def {B : Type*} [SkewLeftBrace B] :
    (sigmaPermHom : B →* Equiv.Perm B) =
      { toFun := sigmaPerm
        map_one' := sigmaPerm_one
        map_mul' := sigmaPerm_mul } := rfl

/-- Evaluation of `sigmaPermHom` at $x \in B$ yields `sigmaPerm` $x$. -/
@[simp, grind =]
theorem sigmaPermHom_apply {B : Type*} [SkewLeftBrace B] (x : B) :
    sigmaPermHom x = sigmaPerm x := rfl

end SigmaAction

section GuarnieriVendraminCharacterization

/-- On a type $B$ equipped with an additive group structure $(B, +)$ and a multiplicative group
structure $(B, \cdot)$, the $\sigma$-homomorphism law
$\sigma_x(\sigma_y(z)) = \sigma_{x \cdot y}(z)$ holds for all $x, y, z \in B$ if and only if
the skew left distributivity law $x \cdot (y + z) = x \cdot y - x + x \cdot z$ holds for all
$x, y, z \in B$. -/
theorem sigma_mul_iff_skewDistrib {B : Type*} [AddGroup B] [Group B] :
    (∀ x y z : B, -x + x * (-y + y * z) = -(x * y) + (x * y) * z) ↔
      (∀ x y z : B, x * (y + z) = x * y - x + x * z) := by
  constructor
  · intro hσ x y z
    have h := hσ x y (y⁻¹ * (y + z))
    rw [mul_inv_cancel_left, neg_add_cancel_left] at h
    rw [mul_assoc, mul_inv_cancel_left] at h
    calc
      x * (y + z) = x * y + (-(x * y) + x * (y + z)) :=
        (add_neg_cancel_left (x * y) (x * (y + z))).symm
      _ = x * y + (-x + x * z) := by rw [← h]
      _ = x * y - x + x * z := by rw [← add_assoc, ← sub_eq_add_neg]
  · intro hcompat x y z
    exact (@sigma_mul B { mul_add := hcompat } x y z).symm

/-- Construct a `SkewLeftBrace` $B$ from `[AddGroup B]`, `[Group B]`, and the
$\sigma$-homomorphism identity $-x + x \cdot (-y + y \cdot z) = -(x \cdot y) + (x \cdot y) \cdot z$.
-/
@[instance_reducible]
def skewLeftBraceOfSigmaMul {B : Type*} [AddGroup B] [Group B]
    (hσ : ∀ x y z : B, -x + x * (-y + y * z) = -(x * y) + (x * y) * z) :
    SkewLeftBrace B where
  mul_add := sigma_mul_iff_skewDistrib.mp hσ

/-- Definitional equality for `skewLeftBraceOfSigmaMul`. -/
theorem skewLeftBraceOfSigmaMul_def {B : Type*} [AddGroup B] [Group B]
    (hσ : ∀ x y z : B, -x + x * (-y + y * z) = -(x * y) + (x * y) * z) :
    skewLeftBraceOfSigmaMul hσ = { mul_add := sigma_mul_iff_skewDistrib.mp hσ } := rfl

end GuarnieriVendraminCharacterization

section TauAction

/-- Right-product identity $\sigma_x(y \cdot z) = \sigma_x(y) \cdot \sigma_{\tau_y(x)}(z)$ in a
skew left brace $B$, proved directly from `sigma_mul_tau`, `neg_add_mul_neg_sub`, and
`SkewLeftBrace.mul_add`. -/
theorem sigma_mul_right {B : Type*} [SkewLeftBrace B] (x y z : B) :
    SkewLeftBrace.lambdaFun x (y * z) =
      SkewLeftBrace.lambdaFun x y * SkewLeftBrace.lambdaFun (SkewLeftBrace.rhoFun y x) z := by
  let s := SkewLeftBrace.lambdaFun x y
  let t := SkewLeftBrace.rhoFun y x
  have hsdef : s = -x + x * y := SkewLeftBrace.lambdaFun_apply x y
  have hst : s * t = x * y := sigma_mul_tau x y
  have hs : -s + (-x) = -(s * t) := by
    calc
      -s + (-x) = -(-x + x * y) + (-x) := by rw [hsdef]
      _ = -(x * y) + -(-x) + (-x) := by rw [neg_add_rev]
      _ = -(x * y) := by rw [neg_neg, add_neg_cancel_right]
      _ = -(s * t) := by rw [hst]
  have hL : -s + (-x) = -s + (s * (-t) - s) := by
    rw [hs, ← neg_add_mul_neg_sub s t]
    simp only [sub_eq_add_neg, add_assoc]
  have hcancel : -x = s * (-t) - s := add_left_cancel hL
  calc
    SkewLeftBrace.lambdaFun x (y * z)
      = -x + x * (y * z) := SkewLeftBrace.lambdaFun_apply x (y * z)
    _ = (s * (-t) - s) + (x * y) * z := by rw [hcancel, mul_assoc]
    _ = s * (-t) - s + s * (t * z) := by rw [← hst, mul_assoc]
    _ = s * (-t + t * z) := (SkewLeftBrace.mul_add s (-t) (t * z)).symm
    _ = s * SkewLeftBrace.lambdaFun t z := by rw [SkewLeftBrace.lambdaFun_apply]

/-- Anti-action law $\tau_{y \cdot z}(x) = \tau_z(\tau_y(x))$ for `SkewLeftBrace.rhoFun`, proved
directly from `sigma_mul_right`. -/
theorem tau_mul {B : Type*} [SkewLeftBrace B] (x y z : B) :
    SkewLeftBrace.rhoFun (y * z) x =
      SkewLeftBrace.rhoFun z (SkewLeftBrace.rhoFun y x) := by
  have hinv : (SkewLeftBrace.lambdaFun x (y * z))⁻¹ =
      (SkewLeftBrace.lambdaFun (SkewLeftBrace.rhoFun y x) z)⁻¹ *
        (SkewLeftBrace.lambdaFun x y)⁻¹ := by
    rw [sigma_mul_right x y z, mul_inv_rev]
  calc
    SkewLeftBrace.rhoFun (y * z) x
      = (SkewLeftBrace.lambdaFun x (y * z))⁻¹ * x * (y * z) := by
        rw [SkewLeftBrace.rhoFun_apply, ← SkewLeftBrace.lambdaFun_apply]
    _ = ((SkewLeftBrace.lambdaFun (SkewLeftBrace.rhoFun y x) z)⁻¹ *
          (SkewLeftBrace.lambdaFun x y)⁻¹) * x * (y * z) := by rw [hinv]
    _ = (SkewLeftBrace.lambdaFun (SkewLeftBrace.rhoFun y x) z)⁻¹ *
          ((SkewLeftBrace.lambdaFun x y)⁻¹ * x * y) * z := by simp only [mul_assoc]
    _ = (SkewLeftBrace.lambdaFun (SkewLeftBrace.rhoFun y x) z)⁻¹ *
          SkewLeftBrace.rhoFun y x * z := by
        rw [SkewLeftBrace.rhoFun_apply y x, ← SkewLeftBrace.lambdaFun_apply x y]
    _ = SkewLeftBrace.rhoFun z (SkewLeftBrace.rhoFun y x) := by
        rw [SkewLeftBrace.rhoFun_apply z (SkewLeftBrace.rhoFun y x),
          ← SkewLeftBrace.lambdaFun_apply]

/-- Identity action $\tau_1(x) = x$ for `SkewLeftBrace.rhoFun`, derived directly from
`one_eq_zero'`. -/
theorem tau_one {B : Type*} [SkewLeftBrace B] (x : B) :
    SkewLeftBrace.rhoFun (1 : B) x = x := by
  rw [SkewLeftBrace.rhoFun_apply, mul_one, mul_one, neg_add_cancel, ← one_eq_zero', inv_one,
    one_mul]

/-- Left inverse cancellation $\tau_{y^{-1}}(\tau_y(x)) = x$ for `SkewLeftBrace.rhoFun`. -/
theorem tau_inv_cancel {B : Type*} [SkewLeftBrace B] (y x : B) :
    SkewLeftBrace.rhoFun y⁻¹ (SkewLeftBrace.rhoFun y x) = x := by
  rw [← tau_mul, mul_inv_cancel, tau_one]

/-- Right inverse cancellation $\tau_y(\tau_{y^{-1}}(x)) = x$ for `SkewLeftBrace.rhoFun`. -/
theorem tau_cancel_inv {B : Type*} [SkewLeftBrace B] (y x : B) :
    SkewLeftBrace.rhoFun y (SkewLeftBrace.rhoFun y⁻¹ x) = x := by
  rw [← tau_mul, inv_mul_cancel, tau_one]

/-- For every $y \in B$ in a skew left brace $B$, `SkewLeftBrace.rhoFun` $y$ is injective. -/
theorem injective_tau {B : Type*} [SkewLeftBrace B] (y : B) :
    Function.Injective (SkewLeftBrace.rhoFun y) :=
  Function.LeftInverse.injective (tau_inv_cancel y)

/-- For every $y \in B$ in a skew left brace $B$, `SkewLeftBrace.rhoFun` $y$ is bijective. -/
theorem bijective_tau {B : Type*} [SkewLeftBrace B] (y : B) :
    Function.Bijective (SkewLeftBrace.rhoFun y) :=
  ⟨injective_tau y, Function.RightInverse.surjective (tau_cancel_inv y)⟩

/-- Permutation $\tau_y \in \mathrm{Perm}(B)$ associated to $y \in B$ in a skew left brace $B$,
with underlying map `SkewLeftBrace.rhoFun` $y$. -/
def tauPerm {B : Type*} [SkewLeftBrace B] (y : B) : Equiv.Perm B where
  toFun := SkewLeftBrace.rhoFun y
  invFun := SkewLeftBrace.rhoFun y⁻¹
  left_inv := tau_inv_cancel y
  right_inv := tau_cancel_inv y

/-- Definitional equality for `tauPerm`. -/
theorem tauPerm_def {B : Type*} [SkewLeftBrace B] (y : B) :
    tauPerm y =
      { toFun := SkewLeftBrace.rhoFun y
        invFun := SkewLeftBrace.rhoFun y⁻¹
        left_inv := tau_inv_cancel y
        right_inv := tau_cancel_inv y } := rfl

/-- Evaluation of `tauPerm` $y$ at $x \in B$: $\tau_y(x) = \rho_y(x)$. -/
@[simp, grind =]
theorem tauPerm_apply {B : Type*} [SkewLeftBrace B] (y x : B) :
    tauPerm y x = SkewLeftBrace.rhoFun y x := rfl

/-- Evaluation of the inverse permutation `(tauPerm y).symm` at $x \in B$:
$\tau_y^{-1}(x) = \rho_{y^{-1}}(x)$. -/
@[simp, grind =]
theorem tauPerm_symm_apply {B : Type*} [SkewLeftBrace B] (y x : B) :
    (tauPerm y).symm x = SkewLeftBrace.rhoFun y⁻¹ x := rfl

/-- `tauPerm` $1$ is the identity permutation on $B$. -/
theorem tauPerm_one {B : Type*} [SkewLeftBrace B] : tauPerm (1 : B) = 1 := by
  ext x
  exact tau_one x

/-- Anti-multiplicativity of `tauPerm`: $\tau_{y \cdot z} = \tau_z \circ \tau_y$ in
$\mathrm{Perm}(B)$. -/
theorem tauPerm_mul {B : Type*} [SkewLeftBrace B] (y z : B) :
    tauPerm (y * z) = tauPerm z * tauPerm y := by
  ext x
  exact tau_mul x y z

/-- Group homomorphism $B^{\mathrm{op}} \to \mathrm{Perm}(B)$ realizing $\tau$ as a right action
on $B$. -/
def tauPermOpHom {B : Type*} [SkewLeftBrace B] : Bᵐᵒᵖ →* Equiv.Perm B where
  toFun y := tauPerm y.unop
  map_one' := tauPerm_one
  map_mul' y z := by
    rw [MulOpposite.unop_mul]
    exact tauPerm_mul z.unop y.unop

/-- Definitional equality for `tauPermOpHom`. -/
theorem tauPermOpHom_def {B : Type*} [SkewLeftBrace B] :
    (tauPermOpHom : Bᵐᵒᵖ →* Equiv.Perm B) =
      { toFun := fun y ↦ tauPerm y.unop
        map_one' := tauPerm_one
        map_mul' := fun y z ↦ by
          rw [MulOpposite.unop_mul]
          exact tauPerm_mul z.unop y.unop } := rfl

/-- Evaluation of `tauPermOpHom` at $y \in B^{\mathrm{op}}$ yields `tauPerm` $y.\mathrm{unop}$. -/
@[simp, grind =]
theorem tauPermOpHom_apply {B : Type*} [SkewLeftBrace B] (y : Bᵐᵒᵖ) :
    tauPermOpHom y = tauPerm y.unop := rfl

/-- Group anti-homomorphism $\tau : (B, \cdot) \to \mathrm{Perm}(B)^{\mathrm{op}}$ sending $y$ to
$\mathrm{op}(\tau_y)$. -/
def tauPermAntiHom {B : Type*} [SkewLeftBrace B] : B →* (Equiv.Perm B)ᵐᵒᵖ where
  toFun y := MulOpposite.op (tauPerm y)
  map_one' := congrArg MulOpposite.op tauPerm_one
  map_mul' y z := by
    rw [← MulOpposite.op_mul, tauPerm_mul y z]

/-- Definitional equality for `tauPermAntiHom`. -/
theorem tauPermAntiHom_def {B : Type*} [SkewLeftBrace B] :
    (tauPermAntiHom : B →* (Equiv.Perm B)ᵐᵒᵖ) =
      { toFun := fun y ↦ MulOpposite.op (tauPerm y)
        map_one' := congrArg MulOpposite.op tauPerm_one
        map_mul' := fun y z ↦ by
          rw [← MulOpposite.op_mul, tauPerm_mul y z] } := rfl

/-- Evaluation of `tauPermAntiHom` at $y \in B$ yields `MulOpposite.op` (`tauPerm` $y$). -/
@[simp, grind =]
theorem tauPermAntiHom_apply {B : Type*} [SkewLeftBrace B] (y : B) :
    tauPermAntiHom y = MulOpposite.op (tauPerm y) := rfl

end TauAction

end Papers.arxiv_2205_07287
