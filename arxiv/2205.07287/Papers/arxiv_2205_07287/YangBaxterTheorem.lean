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

public import Papers.arxiv_2205_07287.SigmaTauActions
public import PaperLib.Algebra.SkewBrace.Basic

/-!
# The Yang--Baxter Equation for Skew Left Braces

This module formalizes Childs's self-contained proof that every skew left brace yields a
bijective, non-degenerate set-theoretic solution of the Yang--Baxter equation, in Lean with
standard axioms, together with concrete non-vacuity and non-abelian non-trivial skew left brace
witnesses.

## Main declarations

- `Papers.arxiv_2205_07287.isYBESolution_of_hom_antiHom_mul`,
  `Papers.arxiv_2205_07287.isNondegenerateYBESolution_of_hom_antiHom_mul`,
  `Papers.arxiv_2205_07287.isNondegenerateYBESolution_of_permHom`: abstract three-property
  Yang--Baxter solution theorem from a left group action $\sigma$, a right anti-action $\tau$,
  and the product factorization $\sigma_u(v) \cdot \tau_v(u) = u \cdot v$.
- `Papers.arxiv_2205_07287.toBraidSolution_isYBESolution`,
  `Papers.arxiv_2205_07287.toBraidSolution_isNondegenerateYBESolution`,
  `Papers.arxiv_2205_07287.toBraidSolution_bijective`: Childs's main theorem showing that the
  map $R(a, b) = (\sigma_a(b), \tau_b(a))$ on any skew left brace $B$ is a bijective,
  non-degenerate set-theoretic solution of the Yang--Baxter equation.
- `Papers.arxiv_2205_07287.zmod4_isNondegenerateYBESolution`,
  `Papers.arxiv_2205_07287.zmod4_toBraidSolution_ne_swap`,
  `Papers.arxiv_2205_07287.sym3_isNondegenerateYBESolution`,
  `Papers.arxiv_2205_07287.exists_nonabelian_nontrivial_skewLeftBrace_ybe`: concrete
  intended-domain instantiations on `ZMod4LeftBrace`, on the non-abelian trivial brace on
  $\mathrm{Sym}(3)$, and on their direct product.

## Source correspondence

All references are to `main.tex`:
- Lines 59–62 (Theorem 1): main theorem (`toBraidSolution_isYBESolution`,
  `toBraidSolution_isNondegenerateYBESolution`, `toBraidSolution_bijective`).
- Lines 64–129 (proof of Theorem 1): abstract three-property Yang--Baxter derivation from
  homomorphism, anti-homomorphism, and factorization (`isYBESolution_of_hom_antiHom_mul`,
  `isNondegenerateYBESolution_of_hom_antiHom_mul`, `isNondegenerateYBESolution_of_permHom`).
-/

@[expose] public section

namespace Papers.arxiv_2205_07287

section AbstractThreePropertyYBE

/-- Given a group $G$ and maps $\sigma, \tau : G \to G \to G$ such that $\sigma$ is a left
action ($\sigma_{x \cdot y}(z) = \sigma_x(\sigma_y(z))$), $\tau$ is a right anti-action
($\tau_{y \cdot z}(x) = \tau_z(\tau_y(x))$), and $\sigma_u(v) \cdot \tau_v(u) = u \cdot v$ for
all $u, v \in G$, the map $R(x, y) = (\sigma_x(y), \tau_y(x))$ satisfies the set-theoretic
Yang--Baxter (braid) equation on $G \times G$. -/
theorem isYBESolution_of_hom_antiHom_mul {G : Type*} [Group G] (σ τ : G → G → G)
    (hσ : ∀ x y z : G, σ (x * y) z = σ x (σ y z))
    (hτ : ∀ x y z : G, τ (y * z) x = τ z (τ y x))
    (hmul : ∀ u v : G, σ u v * τ v u = u * v) :
    YangBaxter.IsYBESolution (fun p : G × G ↦ (σ p.1 p.2, τ p.2 p.1)) := by
  rw [YangBaxter.isYBESolution_iff_forall]
  intro a b c
  let R : G × G → G × G := fun p ↦ (σ p.1 p.2, τ p.2 p.1)
  let d := σ a b
  let e := τ b a
  let f := σ e c
  let g := τ c e
  let h := σ d f
  let k := τ f d
  let q := σ b c
  let r := τ c b
  let s := σ a q
  let t := τ q a
  let v := σ t r
  let w := τ r t
  have hLHS :
      YangBaxter.map12 R (YangBaxter.map23 R (YangBaxter.map12 R (a, b, c))) = (h, k, g) := by
    simp only [YangBaxter.map12_apply, YangBaxter.map23_apply, R, d, e, f, g, h, k]
  have hRHS :
      YangBaxter.map23 R (YangBaxter.map12 R (YangBaxter.map23 R (a, b, c))) = (s, v, w) := by
    simp only [YangBaxter.map12_apply, YangBaxter.map23_apply, R, q, r, s, t, v, w]
  have hhs : h = s := by
    calc
      h = σ d (σ e c) := rfl
      _ = σ (d * e) c := (hσ d e c).symm
      _ = σ (a * b) c := by rw [hmul a b]
      _ = σ a (σ b c) := hσ a b c
      _ = s := rfl
  have hwg : w = g := by
    calc
      w = τ r (τ q a) := rfl
      _ = τ (q * r) a := (hτ a q r).symm
      _ = τ (b * c) a := by rw [hmul b c]
      _ = τ c (τ b a) := hτ a b c
      _ = g := rfl
  have hprod_rhs : s * v * w = a * b * c := by
    calc
      s * v * w = s * (v * w) := mul_assoc s v w
      _ = s * (t * r) := by rw [hmul t r]
      _ = (s * t) * r := (mul_assoc s t r).symm
      _ = (a * q) * r := by rw [hmul a q]
      _ = a * (q * r) := mul_assoc a q r
      _ = a * (b * c) := by rw [hmul b c]
      _ = a * b * c := (mul_assoc a b c).symm
  have hprod_lhs : a * b * c = h * k * g := by
    calc
      a * b * c = (d * e) * c := by rw [hmul a b]
      _ = d * (e * c) := mul_assoc d e c
      _ = d * (f * g) := by rw [hmul e c]
      _ = (d * f) * g := (mul_assoc d f g).symm
      _ = (h * k) * g := by rw [hmul d f]
  have hprod : s * v * w = h * k * g := hprod_rhs.trans hprod_lhs
  have hkv : k = v := by
    rw [hhs, ← hwg] at hprod
    exact (mul_left_cancel (mul_right_cancel hprod)).symm
  rw [hLHS, hRHS]
  exact Prod.ext hhs (Prod.ext hkv hwg.symm)

/-- Extending `isYBESolution_of_hom_antiHom_mul` with bijectivity of every $\sigma_x$ and
$\tau_y$ yields a non-degenerate set-theoretic solution of the Yang--Baxter equation. -/
theorem isNondegenerateYBESolution_of_hom_antiHom_mul {G : Type*} [Group G] (σ τ : G → G → G)
    (hσ : ∀ x y z : G, σ (x * y) z = σ x (σ y z))
    (hτ : ∀ x y z : G, τ (y * z) x = τ z (τ y x))
    (hmul : ∀ u v : G, σ u v * τ v u = u * v)
    (hσbij : ∀ x : G, Function.Bijective (σ x))
    (hτbij : ∀ y : G, Function.Bijective (τ y)) :
    YangBaxter.IsNondegenerateYBESolution (fun p : G × G ↦ (σ p.1 p.2, τ p.2 p.1)) := by
  rw [YangBaxter.isNondegenerateYBESolution_iff]
  refine ⟨isYBESolution_of_hom_antiHom_mul σ τ hσ hτ hmul, fun x ↦ ?_, fun y ↦ ?_⟩
  · rw [YangBaxter.ybeLeft_def]
    exact hσbij x
  · rw [YangBaxter.ybeRight_def]
    exact hτbij y

/-- Bundled-homomorphism form of `isNondegenerateYBESolution_of_hom_antiHom_mul`: given
$\sigma : G \to \mathrm{Perm}(G)$ and $\tau : G^{\mathrm{op}} \to \mathrm{Perm}(G)$ satisfying
$\sigma_u(v) \cdot \tau_{\mathrm{op}(v)}(u) = u \cdot v$ for all $u, v \in G$, the map
$(x, y) \mapsto (\sigma_x(y), \tau_{\mathrm{op}(y)}(x))$ is a non-degenerate Yang--Baxter
solution. -/
theorem isNondegenerateYBESolution_of_permHom {G : Type*} [Group G]
    (σ : G →* Equiv.Perm G) (τ : Gᵐᵒᵖ →* Equiv.Perm G)
    (hmul : ∀ u v : G, σ u v * τ (MulOpposite.op v) u = u * v) :
    YangBaxter.IsNondegenerateYBESolution
      (fun p : G × G ↦ (σ p.1 p.2, τ (MulOpposite.op p.2) p.1)) := by
  refine isNondegenerateYBESolution_of_hom_antiHom_mul
    (fun x z ↦ σ x z) (fun y x ↦ τ (MulOpposite.op y) x) ?_ ?_ hmul ?_ ?_
  · intro x y z
    rw [map_mul, Equiv.Perm.mul_apply]
  · intro x y z
    rw [MulOpposite.op_mul, map_mul, Equiv.Perm.mul_apply]
  · intro x
    exact (σ x).bijective
  · intro y
    exact (τ (MulOpposite.op y)).bijective

end AbstractThreePropertyYBE

section MainTheorem

/-- In any skew left brace $B$, the map $R(a, b) = (\sigma_a(b), \tau_b(a))$ given by
`SkewLeftBrace.toBraidSolution` $B$ satisfies the set-theoretic Yang--Baxter equation. -/
theorem toBraidSolution_isYBESolution {B : Type*} [SkewLeftBrace B] :
    YangBaxter.IsYBESolution (SkewLeftBrace.toBraidSolution B) := by
  have h : SkewLeftBrace.toBraidSolution B =
      fun p : B × B ↦ (SkewLeftBrace.lambdaFun p.1 p.2, SkewLeftBrace.rhoFun p.2 p.1) :=
    funext fun ⟨a, b⟩ ↦ SkewLeftBrace.toBraidSolution_apply a b
  rw [h]
  exact isYBESolution_of_hom_antiHom_mul SkewLeftBrace.lambdaFun SkewLeftBrace.rhoFun
    sigma_mul tau_mul sigma_mul_tau

/-- In any skew left brace $B$, `SkewLeftBrace.toBraidSolution` $B$ is a non-degenerate
set-theoretic solution of the Yang--Baxter equation. -/
theorem toBraidSolution_isNondegenerateYBESolution {B : Type*} [SkewLeftBrace B] :
    YangBaxter.IsNondegenerateYBESolution (SkewLeftBrace.toBraidSolution B) := by
  rw [YangBaxter.isNondegenerateYBESolution_iff]
  refine ⟨toBraidSolution_isYBESolution, fun x ↦ ?_, fun y ↦ ?_⟩
  · rw [SkewLeftBrace.ybeLeft_toBraidSolution]
    exact bijective_sigma x
  · rw [SkewLeftBrace.ybeRight_toBraidSolution]
    exact bijective_tau y

/-- In any skew left brace $B$, `SkewLeftBrace.toBraidSolution` $B$ is bijective on $B \times B$,
with explicit inverse $(x, y) \mapsto (x \cdot y - x,\; (x \cdot y - x)^{-1} \cdot (x \cdot y))$.
-/
theorem toBraidSolution_bijective {B : Type*} [SkewLeftBrace B] :
    Function.Bijective (SkewLeftBrace.toBraidSolution B) := by
  let inv : B × B → B × B :=
    fun p ↦ (p.1 * p.2 - p.1, (p.1 * p.2 - p.1)⁻¹ * (p.1 * p.2))
  refine ⟨Function.LeftInverse.injective (g := inv) ?_,
    Function.RightInverse.surjective (g := inv) ?_⟩
  · intro ⟨a, b⟩
    have h1 : SkewLeftBrace.lambdaFun a b * SkewLeftBrace.rhoFun b a -
        SkewLeftBrace.lambdaFun a b = a := by
      rw [sigma_mul_tau, SkewLeftBrace.lambdaFun_apply, sub_eq_add_neg, neg_add_rev, neg_neg,
        ← add_assoc, add_neg_cancel, zero_add]
    rw [SkewLeftBrace.toBraidSolution_apply]
    refine Prod.ext h1 ?_
    dsimp only [inv]
    rw [h1, sigma_mul_tau, inv_mul_cancel_left]
  · intro ⟨x, y⟩
    dsimp only [inv]
    rw [SkewLeftBrace.toBraidSolution_apply]
    have hmul : (x * y - x) * ((x * y - x)⁻¹ * (x * y)) = x * y := mul_inv_cancel_left _ _
    have h1 : SkewLeftBrace.lambdaFun (x * y - x) ((x * y - x)⁻¹ * (x * y)) = x := by
      rw [SkewLeftBrace.lambdaFun_apply, hmul, neg_sub, sub_add_cancel]
    refine Prod.ext h1 ?_
    rw [SkewLeftBrace.rhoFun_apply, hmul, neg_sub, sub_add_cancel, mul_assoc, hmul,
      inv_mul_cancel_left]

end MainTheorem

section ConcreteWitnesses

/-- Concrete non-trivial left brace instantiation: `SkewLeftBrace.toBraidSolution ZMod4LeftBrace`
is a non-degenerate set-theoretic solution of the Yang--Baxter equation. -/
theorem zmod4_isNondegenerateYBESolution :
    YangBaxter.IsNondegenerateYBESolution (SkewLeftBrace.toBraidSolution ZMod4LeftBrace) :=
  toBraidSolution_isNondegenerateYBESolution

/-- Separation of the `ZMod4LeftBrace` Yang--Baxter solution from the coordinate twist
`Prod.swap` at $(1, 1)$. -/
theorem zmod4_toBraidSolution_ne_swap :
    SkewLeftBrace.toBraidSolution ZMod4LeftBrace
        (ZMod4LeftBrace.mk 1, ZMod4LeftBrace.mk 1) ≠
      Prod.swap (ZMod4LeftBrace.mk 1, ZMod4LeftBrace.mk 1) := by
  rw [SkewLeftBrace.toBraidSolution_apply, SkewLeftBrace.lambdaFun_apply, Prod.swap_prod_mk]
  intro h
  have h1 : (-(ZMod4LeftBrace.mk 1) + ZMod4LeftBrace.mk 1 * ZMod4LeftBrace.mk 1).val =
      (ZMod4LeftBrace.mk 1).val :=
    congrArg (fun p : ZMod4LeftBrace × ZMod4LeftBrace ↦ p.1.val) h
  rw [ZMod4LeftBrace.val_add, ZMod4LeftBrace.val_neg, ZMod4LeftBrace.val_mul] at h1
  revert h1
  decide

/-- Concrete non-abelian trivial skew left brace instantiation:
`SkewLeftBrace.toBraidSolution` on `TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3)))`
is a non-degenerate set-theoretic solution of the Yang--Baxter equation. -/
theorem sym3_isNondegenerateYBESolution :
    YangBaxter.IsNondegenerateYBESolution
      (SkewLeftBrace.toBraidSolution (TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3))))) :=
  toBraidSolution_isNondegenerateYBESolution

/-- Joint intended-domain non-vacuity witness constructed from
`ZMod4LeftBrace × TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3)))`: a nontrivial skew left
brace whose additive and multiplicative groups are both non-abelian, whose brace structure is
non-trivial, whose $\sigma$ and $\tau$ actions are non-identity, and whose braid map is a
non-degenerate Yang--Baxter solution. -/
theorem exists_nonabelian_nontrivial_skewLeftBrace_ybe :
    ∃ (B : Type) (inst : SkewLeftBrace B),
      Nontrivial B ∧
      (∃ x y : B, x + y ≠ y + x) ∧
      (∃ x y : B, x * y ≠ y * x) ∧
      ¬ @SkewLeftBrace.IsTrivial B inst ∧
      (∃ x y : B, @sigmaPermHom B inst x y ≠ y) ∧
      (∃ x y : B, @tauPermOpHom B inst (MulOpposite.op y) x ≠ x) ∧
      @YangBaxter.IsNondegenerateYBESolution B (@SkewLeftBrace.toBraidSolution B inst) := by
  let S := TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3)))
  refine ⟨ZMod4LeftBrace × S, inferInstance, inferInstance, ?_, ?_, ?_, ?_, ?_,
    toBraidSolution_isNondegenerateYBESolution⟩
  · let s1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let s2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let x : ZMod4LeftBrace × S := (0, TrivialSkewLeftBrace.ofAdd (Additive.ofMul s1))
    let y : ZMod4LeftBrace × S := (0, TrivialSkewLeftBrace.ofAdd (Additive.ofMul s2))
    refine ⟨x, y, fun h ↦ ?_⟩
    have h2 : (x + y).2 = (y + x).2 := congrArg Prod.snd h
    have h0 : (s1 * s2) 0 = (s2 * s1) 0 :=
      congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0)
        (Additive.ofMul.injective (congrArg TrivialSkewLeftBrace.toAdd h2))
    revert h0
    decide
  · let s1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let s2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let x : ZMod4LeftBrace × S := (0, TrivialSkewLeftBrace.ofAdd (Additive.ofMul s1))
    let y : ZMod4LeftBrace × S := (0, TrivialSkewLeftBrace.ofAdd (Additive.ofMul s2))
    refine ⟨x, y, fun h ↦ ?_⟩
    have h2 : (x * y).2 = (y * x).2 := congrArg Prod.snd h
    have h0 : (s1 * s2) 0 = (s2 * s1) 0 :=
      congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0)
        (Additive.ofMul.injective (congrArg TrivialSkewLeftBrace.toAdd h2))
    revert h0
    decide
  · intro htriv
    rw [SkewLeftBrace.isTrivial_iff] at htriv
    have h1 := congrArg (fun p : ZMod4LeftBrace × S ↦ p.1.val)
      (htriv (ZMod4LeftBrace.mk 1, 0) (ZMod4LeftBrace.mk 1, 0))
    rw [Prod.fst_mul, Prod.fst_add, ZMod4LeftBrace.val_mul, ZMod4LeftBrace.val_add] at h1
    revert h1
    decide
  · refine ⟨(ZMod4LeftBrace.mk 1, 0), (ZMod4LeftBrace.mk 1, 0), fun h ↦ ?_⟩
    rw [sigmaPermHom_apply, sigmaPerm_apply, SkewLeftBrace.lambdaFun_apply] at h
    have h1 := congrArg (fun p : ZMod4LeftBrace × S ↦ p.1.val) h
    rw [Prod.fst_add, Prod.fst_neg, Prod.fst_mul, ZMod4LeftBrace.val_add,
      ZMod4LeftBrace.val_neg, ZMod4LeftBrace.val_mul] at h1
    revert h1
    decide
  · refine ⟨(ZMod4LeftBrace.mk 1, 0), (ZMod4LeftBrace.mk 1, 0), fun h ↦ ?_⟩
    rw [tauPermOpHom_apply, MulOpposite.unop_op, tauPerm_apply, SkewLeftBrace.rhoFun_apply] at h
    have h1 := congrArg (fun p : ZMod4LeftBrace × S ↦ p.1.val) h
    simp only [Prod.fst_mul, Prod.fst_inv, Prod.fst_add, Prod.fst_neg, ZMod4LeftBrace.val_mul,
      ZMod4LeftBrace.val_inv, ZMod4LeftBrace.val_add, ZMod4LeftBrace.val_neg] at h1
    revert h1
    decide

end ConcreteWitnesses

end Papers.arxiv_2205_07287
