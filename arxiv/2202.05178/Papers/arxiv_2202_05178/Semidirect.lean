module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Battarbee, Delaram Kahrobaei,
   Siamak F. Shahandashti, "Semidirect Product Key Exchange: the State of Play",
   arXiv:2202.05178, https://arxiv.org/abs/2202.05178. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Opposite
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Algebra.Group.Units.Basic

/-!
# Semidirect Product Key Exchange and the MR Cryptosystem

This module formalizes Section 1 and the semigroup generalization of Section 2 of
*Semidirect Product Key Exchange: the State of Play* (`arXiv:2202.05178`, `main.tex:31-89`):

- **Section 1.1 (`main.tex:32-43`)**: Diffie-Hellman key agreement (`dhke_key_agreement_nat`,
  `dhke_key_agreement_int`).
- **Section 1.2.1 & Section 2 (`main.tex:48-55`, `main.tex:89`)**: Right-acting semidirect
  products of semigroups (`RightSemidirectProduct`) and groups (`RightGroupSemidirect`),
  the group isomorphism with Mathlib's `SemidirectProduct` (`rightGroupSemidirectEquiv`),
  the holomorph (`Holomorph`), a witness that right-to-left composition fails associativity
  under the literal formula (`holomorph_right_to_left_not_assoc`), and the holomorph
  exponentiation formula (`holomorph_pow_eq`, `sdpkePower`, `sdpkePowerPos`).
- **Section 1.2.2 (`main.tex:57-75`)**: Semidirect Product Key Exchange (SDPKE) key agreement
  for both semigroups and monoids (`sdpke_key_agreement_semigroup`, `sdpke_key_agreement`,
  `sdpke_prod_chain`), and the identity-automorphism specialization (`sdpke_id_eq`,
  `sdpke_id_ne_dhke`).
- **Section 1.2.3 (`main.tex:77-86`)**: The Moldenhauer-Rosenberger (MR) public-key encryption
  scheme (`mrPublicKey`, `mrEncrypt`, `mrDecrypt`) and decryption correctness
  (`mr_decryption_correct`, `mr_id_eq`).
-/

public section

namespace Papers.arxiv_2202_05178

/-! ### Section 1.1: Diffie-Hellman Key Exchange (`main.tex:32-43`) -/

/-- Diffie-Hellman key agreement for natural-number exponents in any monoid (`main.tex:38`). -/
theorem dhke_key_agreement_nat {G : Type*} [Monoid G] (g : G) (a b : ℕ) :
    (g ^ b) ^ a = (g ^ a) ^ b := by
  rw [← pow_mul, ← pow_mul, mul_comm]

/-- Diffie-Hellman key agreement for integer exponents in any group (`main.tex:38`). -/
theorem dhke_key_agreement_int {G : Type*} [Group G] (g : G) (a b : ℤ) :
    (g ^ b) ^ a = (g ^ a) ^ b := by
  rw [← zpow_mul, ← zpow_mul, mul_comm]

/-! ### Section 1.2.1 & Section 2: Semidirect Products and Holomorph (`main.tex:48-55`, `89`) -/

/-- A right semigroup action of `H` on `G` by multiplicative endomorphisms, satisfying
`toFun (h₁ * h₂) g = toFun h₂ (toFun h₁ g)`. Models the semigroup semidirect product
`G ⋊_ρ H` in `main.tex:50` and `main.tex:89`. -/
@[ext]
structure RightEndoAction (G H : Type*) [Semigroup G] [Semigroup H] where
  /-- The multiplicative endomorphism of `G` associated to each element of `H`. -/
  toFun : H → (G →ₙ* G)
  /-- Right-action composition law: acting by `h₁ * h₂` applies `h₁` then `h₂`. -/
  map_mul' : ∀ h₁ h₂ g, toFun (h₁ * h₂) g = toFun h₂ (toFun h₁ g)

/-- The endomorphism semigroup of a semigroup `G` equipped with diagrammatic (left-to-right)
composition `(φ * ψ) g = ψ (φ g)` (`main.tex:52`, `main.tex:89`). -/
@[ext]
structure EndoOp (G : Type*) [Semigroup G] where
  /-- The underlying multiplicative endomorphism of `G`. -/
  toMulHom : G →ₙ* G

instance {G : Type*} [Semigroup G] : Semigroup (EndoOp G) where
  mul φ ψ := ⟨ψ.toMulHom.comp φ.toMulHom⟩
  mul_assoc _ _ _ := by
    ext g
    rfl

/-- Applying the product of two elements in `EndoOp G` applies the left factor first. -/
@[simp]
theorem EndoOp.mul_apply {G : Type*} [Semigroup G] (φ ψ : EndoOp G) (g : G) :
    (φ * ψ).toMulHom g = ψ.toMulHom (φ.toMulHom g) := by
  rfl

/-- The canonical right endomorphism action of `EndoOp G` on a semigroup `G` (`main.tex:89`). -/
def RightEndoAction.id (G : Type*) [Semigroup G] : RightEndoAction G (EndoOp G) where
  toFun φ := φ.toMulHom
  map_mul' _ _ _ := rfl

/-- Evaluation of `RightEndoAction.id` on an endomorphism. -/
@[simp]
theorem RightEndoAction.id_apply {G : Type*} [Semigroup G] (φ : EndoOp G) :
    (RightEndoAction.id G).toFun φ = φ.toMulHom := by
  rfl

/-- The right-acting semidirect product of semigroups `G` and `H` along a right endomorphism
action `ρ`, with multiplication `(g, h)(g', h') = (ρ(h')(g) * g', h * h')`
(`main.tex:50`, `main.tex:89`). -/
@[ext]
structure RightSemidirectProduct {G H : Type*} [Semigroup G] [Semigroup H]
    (ρ : RightEndoAction G H) where
  /-- The `G`-coordinate. -/
  left : G
  /-- The `H`-coordinate. -/
  right : H

instance {G H : Type*} [Semigroup G] [Semigroup H] (ρ : RightEndoAction G H) :
    Semigroup (RightSemidirectProduct ρ) where
  mul a b := ⟨ρ.toFun b.right a.left * b.left, a.right * b.right⟩
  mul_assoc a b c := by
    ext
    · change ρ.toFun c.right (ρ.toFun b.right a.left * b.left) * c.left =
        ρ.toFun (b.right * c.right) a.left * (ρ.toFun c.right b.left * c.left)
      rw [map_mul, ρ.map_mul', mul_assoc]
    · exact mul_assoc a.right b.right c.right

/-- The `left` coordinate of a product in `RightSemidirectProduct ρ` (`main.tex:50`). -/
@[simp]
theorem RightSemidirectProduct.mul_left {G H : Type*} [Semigroup G] [Semigroup H]
    {ρ : RightEndoAction G H} (a b : RightSemidirectProduct ρ) :
    (a * b).left = ρ.toFun b.right a.left * b.left := by
  rfl

/-- The `right` coordinate of a product in `RightSemidirectProduct ρ` (`main.tex:50`). -/
@[simp]
theorem RightSemidirectProduct.mul_right {G H : Type*} [Semigroup G] [Semigroup H]
    {ρ : RightEndoAction G H} (a b : RightSemidirectProduct ρ) :
    (a * b).right = a.right * b.right := by
  rfl

/-- The semigroup holomorph `G ⋊ End(G)` using diagrammatic endomorphism composition
(`main.tex:89`). -/
abbrev EndoSemidirect (G : Type*) [Semigroup G] : Type _ :=
  RightSemidirectProduct (RightEndoAction.id G)

/-- Positive power `x^(n + 1)` in an arbitrary semigroup `S`, defined recursively by
`semigroupPow x 0 = x` and `semigroupPow x (n + 1) = semigroupPow x n * x`. -/
def semigroupPow {S : Type*} [Semigroup S] (x : S) : ℕ → S
  | 0 => x
  | n + 1 => semigroupPow x n * x

/-- Base case `semigroupPow x 0 = x`. -/
@[simp]
theorem semigroupPow_zero {S : Type*} [Semigroup S] (x : S) :
    semigroupPow x 0 = x := by
  rfl

/-- Step equation `semigroupPow x (n + 1) = semigroupPow x n * x`. -/
@[simp]
theorem semigroupPow_succ {S : Type*} [Semigroup S] (x : S) (n : ℕ) :
    semigroupPow x (n + 1) = semigroupPow x n * x := by
  rfl

/-- The right-acting semidirect product of groups `G` and `H` along a homomorphism
`ρ : H →* (MulAut G)ᵐᵒᵖ`, with multiplication `(g, h)(g', h') = (ρ(h')(g) * g', h * h')`
(`main.tex:50`). -/
@[ext]
structure RightGroupSemidirect {G H : Type*} [Group G] [Group H]
    (ρ : H →* (MulAut G)ᵐᵒᵖ) where
  /-- The `G`-coordinate. -/
  left : G
  /-- The `H`-coordinate. -/
  right : H

instance {G H : Type*} [Group G] [Group H] (ρ : H →* (MulAut G)ᵐᵒᵖ) :
    Group (RightGroupSemidirect ρ) where
  mul a b := ⟨(ρ b.right).unop a.left * b.left, a.right * b.right⟩
  one := ⟨1, 1⟩
  inv a := ⟨(ρ a.right⁻¹).unop a.left⁻¹, a.right⁻¹⟩
  mul_assoc a b c := by
    ext
    · change (ρ c.right).unop ((ρ b.right).unop a.left * b.left) * c.left =
        (ρ (b.right * c.right)).unop a.left * ((ρ c.right).unop b.left * c.left)
      rw [map_mul, map_mul, MulOpposite.unop_mul, MulAut.mul_apply, mul_assoc]
    · exact mul_assoc a.right b.right c.right
  one_mul a := by
    ext
    · change (ρ a.right).unop 1 * a.left = a.left
      simp
    · exact one_mul a.right
  mul_one a := by
    ext
    · change (ρ 1).unop a.left * 1 = a.left
      simp
    · exact mul_one a.right
  inv_mul_cancel a := by
    ext
    · change (ρ a.right).unop ((ρ a.right⁻¹).unop a.left⁻¹) * a.left = 1
      have hcomp :
          (ρ a.right).unop ((ρ a.right⁻¹).unop a.left⁻¹) =
            (ρ (a.right⁻¹ * a.right)).unop a.left⁻¹ := by
        rw [map_mul, MulOpposite.unop_mul, MulAut.mul_apply]
      rw [hcomp, inv_mul_cancel, map_one, MulOpposite.unop_one]
      simp
    · exact inv_mul_cancel a.right

/-- The `left` coordinate of `1` in `RightGroupSemidirect ρ`. -/
@[simp]
theorem RightGroupSemidirect.one_left {G H : Type*} [Group G] [Group H]
    {ρ : H →* (MulAut G)ᵐᵒᵖ} : (1 : RightGroupSemidirect ρ).left = 1 := by
  rfl

/-- The `right` coordinate of `1` in `RightGroupSemidirect ρ`. -/
@[simp]
theorem RightGroupSemidirect.one_right {G H : Type*} [Group G] [Group H]
    {ρ : H →* (MulAut G)ᵐᵒᵖ} : (1 : RightGroupSemidirect ρ).right = 1 := by
  rfl

/-- The `left` coordinate of a product in `RightGroupSemidirect ρ` (`main.tex:50`). -/
@[simp]
theorem RightGroupSemidirect.mul_left {G H : Type*} [Group G] [Group H]
    {ρ : H →* (MulAut G)ᵐᵒᵖ} (a b : RightGroupSemidirect ρ) :
    (a * b).left = (ρ b.right).unop a.left * b.left := by
  rfl

/-- The `right` coordinate of a product in `RightGroupSemidirect ρ` (`main.tex:50`). -/
@[simp]
theorem RightGroupSemidirect.mul_right {G H : Type*} [Group G] [Group H]
    {ρ : H →* (MulAut G)ᵐᵒᵖ} (a b : RightGroupSemidirect ρ) :
    (a * b).right = a.right * b.right := by
  rfl

/-- The `left` coordinate of an inverse in `RightGroupSemidirect ρ`. -/
@[simp]
theorem RightGroupSemidirect.inv_left {G H : Type*} [Group G] [Group H]
    {ρ : H →* (MulAut G)ᵐᵒᵖ} (a : RightGroupSemidirect ρ) :
    a⁻¹.left = (ρ a.right⁻¹).unop a.left⁻¹ := by
  rfl

/-- The `right` coordinate of an inverse in `RightGroupSemidirect ρ`. -/
@[simp]
theorem RightGroupSemidirect.inv_right {G H : Type*} [Group G] [Group H]
    {ρ : H →* (MulAut G)ᵐᵒᵖ} (a : RightGroupSemidirect ρ) :
    a⁻¹.right = a.right⁻¹ := by
  rfl

/-- Convert a right automorphism action `ρ : H →* (MulAut G)ᵐᵒᵖ` into a standard left
automorphism action `H →* MulAut G` by `h ↦ (ρ h⁻¹).unop`. -/
def leftActionOfRight {G H : Type*} [Group G] [Group H]
    (ρ : H →* (MulAut G)ᵐᵒᵖ) : H →* MulAut G where
  toFun h := (ρ h⁻¹).unop
  map_one' := by simp
  map_mul' h₁ h₂ := by
    rw [mul_inv_rev, map_mul, MulOpposite.unop_mul]

/-- Evaluation of `leftActionOfRight`. -/
@[simp]
theorem leftActionOfRight_apply {G H : Type*} [Group G] [Group H]
    (ρ : H →* (MulAut G)ᵐᵒᵖ) (h : H) :
    leftActionOfRight ρ h = (ρ h⁻¹).unop := by
  rfl

/-- The group isomorphism between the paper's right-acting semidirect product
`RightGroupSemidirect ρ` and Mathlib's `SemidirectProduct` (`G ⋊[leftActionOfRight ρ] H`),
verifying Footnote 2 (`main.tex:49`). -/
def rightGroupSemidirectEquiv {G H : Type*} [Group G] [Group H]
    (ρ : H →* (MulAut G)ᵐᵒᵖ) :
    RightGroupSemidirect ρ ≃* G ⋊[leftActionOfRight ρ] H where
  toFun x := ⟨(ρ x.right⁻¹).unop x.left, x.right⟩
  invFun y := ⟨(ρ y.right).unop y.left, y.right⟩
  left_inv x := by
    ext
    · change (ρ x.right).unop ((ρ x.right⁻¹).unop x.left) = x.left
      have h : (ρ x.right).unop ((ρ x.right⁻¹).unop x.left) =
          (ρ (x.right⁻¹ * x.right)).unop x.left := by
        rw [map_mul, MulOpposite.unop_mul, MulAut.mul_apply]
      rw [h, inv_mul_cancel, map_one, MulOpposite.unop_one]
      rfl
    · rfl
  right_inv y := by
    ext
    · change (ρ y.right⁻¹).unop ((ρ y.right).unop y.left) = y.left
      have h : (ρ y.right⁻¹).unop ((ρ y.right).unop y.left) =
          (ρ (y.right * y.right⁻¹)).unop y.left := by
        rw [map_mul, MulOpposite.unop_mul, MulAut.mul_apply]
      rw [h, mul_inv_cancel, map_one, MulOpposite.unop_one]
      rfl
    · rfl
  map_mul' a b := by
    ext
    · change (ρ (a.right * b.right)⁻¹).unop ((ρ b.right).unop a.left * b.left) =
        (ρ a.right⁻¹).unop a.left * (leftActionOfRight ρ a.right) ((ρ b.right⁻¹).unop b.left)
      have hρ : (ρ (a.right * b.right)⁻¹).unop = (ρ a.right⁻¹).unop * (ρ b.right⁻¹).unop := by
        rw [mul_inv_rev, map_mul, MulOpposite.unop_mul]
      rw [map_mul, hρ, MulAut.mul_apply, MulAut.mul_apply, leftActionOfRight_apply]
      have h1 : (ρ b.right⁻¹).unop ((ρ b.right).unop a.left) = a.left := by
        have h : (ρ b.right⁻¹).unop ((ρ b.right).unop a.left) =
            (ρ (b.right * b.right⁻¹)).unop a.left := by
          rw [map_mul, MulOpposite.unop_mul, MulAut.mul_apply]
        rw [h, mul_inv_cancel, map_one, MulOpposite.unop_one]
        rfl
      rw [h1]
    · rfl

/-- The group holomorph `G ⋊ Aut(G)` with multiplication `(g, φ)(h, ψ) = (ψ(g)h, φ ∘_diag ψ)`
(`main.tex:52-53`). -/
abbrev Holomorph (G : Type*) [Group G] : Type _ :=
  RightGroupSemidirect (MonoidHom.id (MulAut G)ᵐᵒᵖ)

/-- Under standard right-to-left function composition (`MulAut` multiplication
`(φ * ψ) x = φ (ψ x)`), the literal product `(g, φ) ⋆ (h, ψ) = (ψ g * h, φ * ψ)` of `main.tex:52`
is not associative on `Equiv.Perm (Fin 3)`. Thus `main.tex:50-52` requires diagrammatic
(left-to-right) composition `(MulAut G)ᵐᵒᵖ`. -/
theorem holomorph_right_to_left_not_assoc :
    let op : (Equiv.Perm (Fin 3) × MulAut (Equiv.Perm (Fin 3))) →
        (Equiv.Perm (Fin 3) × MulAut (Equiv.Perm (Fin 3))) →
        (Equiv.Perm (Fin 3) × MulAut (Equiv.Perm (Fin 3))) :=
      fun a b ↦ (b.2 a.1 * b.1, a.2 * b.2)
    ∃ a b c, op (op a b) c ≠ op a (op b c) := by
  intro op
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  refine ⟨(σ, 1), (1, MulAut.conj σ), (1, MulAut.conj τ), ?_⟩
  intro h
  have h1 : (op (op (σ, 1) (1, MulAut.conj σ)) (1, MulAut.conj τ)).1 =
      (op (σ, 1) (op (1, MulAut.conj σ) (1, MulAut.conj τ))).1 := congrArg Prod.fst h
  have h2 : (τ * (σ * σ * σ⁻¹) * τ⁻¹) 0 = (σ * (τ * σ * τ⁻¹) * σ⁻¹) 0 := by
    have := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0) h1
    simpa [op, MulAut.conj_apply, σ, τ] using this
  revert h2
  decide

/-! ### Holomorph Exponentiation Formula (`main.tex:54`) -/

/-- The positive-exponent SDPKE sequence in an arbitrary semigroup `G`:
`sdpkePowerPos g φ n` equals the first coordinate of `(g, φ)^(n + 1)` in `EndoSemidirect G`,
satisfying `sdpkePowerPos g φ 0 = g` and `sdpkePowerPos g φ (n + 1) = φ (sdpkePowerPos g φ n) * g`.
-/
def sdpkePowerPos {G : Type*} [Semigroup G] (g : G) (φ : G →ₙ* G) : ℕ → G
  | 0 => g
  | n + 1 => φ (sdpkePowerPos g φ n) * g

/-- Base case of `sdpkePowerPos`: exponent `1` gives `g`. -/
@[simp]
theorem sdpkePowerPos_zero {G : Type*} [Semigroup G] (g : G) (φ : G →ₙ* G) :
    sdpkePowerPos g φ 0 = g := by
  rfl

/-- Recurrence for `sdpkePowerPos`: `a_{n+2} = φ(a_{n+1}) * g`. -/
@[simp]
theorem sdpkePowerPos_succ {G : Type*} [Semigroup G] (g : G) (φ : G →ₙ* G) (n : ℕ) :
    sdpkePowerPos g φ (n + 1) = φ (sdpkePowerPos g φ n) * g := by
  rfl

/-- Left-peeling recurrence for `sdpkePowerPos`: `a_{n+2} = φ^{n+1}(g) * a_{n+1}`. -/
theorem sdpkePowerPos_succ_left {G : Type*} [Semigroup G] (g : G) (φ : G →ₙ* G) (n : ℕ) :
    sdpkePowerPos g φ (n + 1) = (φ^[n + 1]) g * sdpkePowerPos g φ n := by
  induction n with
  | zero =>
    simp [sdpkePowerPos]
  | succ k ih =>
    calc
      sdpkePowerPos g φ (k + 2)
          = φ (sdpkePowerPos g φ (k + 1)) * g := rfl
      _ = φ ((φ^[k + 1]) g * sdpkePowerPos g φ k) * g := by rw [ih]
      _ = φ ((φ^[k + 1]) g) * (φ (sdpkePowerPos g φ k) * g) := by rw [map_mul, mul_assoc]
      _ = (φ^[k + 2]) g * sdpkePowerPos g φ (k + 1) := by
        rw [← Function.iterate_succ_apply' φ (k + 1) g]
        rfl

/-- Semigroup exponentiation of `(g, φ)` in `EndoSemidirect G` at exponent `n + 1`
(`main.tex:54`, `89`). -/
theorem endoSemidirect_pow_succ {G : Type*} [Semigroup G] (g : G) (φ : G →ₙ* G) (n : ℕ) :
    (semigroupPow (⟨g, ⟨φ⟩⟩ : EndoSemidirect G) n).left = sdpkePowerPos g φ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [semigroupPow_succ, RightSemidirectProduct.mul_left, RightEndoAction.id_apply, ih]
    rfl

/-- The SDPKE exchange value `∏_{i=0}^{n-1} φ^{n - (i + 1)}(g)` in any monoid `G` with
endomorphism `φ : G →* G` (`main.tex:54`). -/
def sdpkePower {G : Type*} [Monoid G] (g : G) (φ : G →* G) (n : ℕ) : G :=
  ((List.range n).map (fun i ↦ (φ^[n - (i + 1)]) g)).prod

/-- At exponent `0`, `sdpkePower g φ 0 = 1`. -/
@[simp]
theorem sdpkePower_zero {G : Type*} [Monoid G] (g : G) (φ : G →* G) :
    sdpkePower g φ 0 = 1 := by
  rfl

/-- At exponent `1`, `sdpkePower g φ 1 = g`. -/
@[simp]
theorem sdpkePower_one {G : Type*} [Monoid G] (g : G) (φ : G →* G) :
    sdpkePower g φ 1 = g := by
  simp [sdpkePower]

/-- Helper: applying a monoid hom `φ` commutes with `List.prod`. -/
private theorem map_list_prod_iterate {G : Type*} [Monoid G] (φ : G →* G) (k : ℕ) (l : List G) :
    (φ^[k]) l.prod = (l.map (φ^[k])).prod := by
  induction k generalizing l with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left ?_
    intro x _
    exact (Function.iterate_succ_apply' φ n x).symm

/-- Recurrence `sdpkePower g φ (n + 1) = φ (sdpkePower g φ n) * g`. -/
theorem sdpkePower_succ {G : Type*} [Monoid G] (g : G) (φ : G →* G) (n : ℕ) :
    sdpkePower g φ (n + 1) = φ (sdpkePower g φ n) * g := by
  unfold sdpkePower
  rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
  have hlast : n + 1 - (n + 1) = 0 := Nat.sub_self (n + 1)
  rw [hlast, Function.iterate_zero_apply]
  congr 1
  rw [map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left ?_
  intro i hi
  rw [List.mem_range] at hi
  have hsub : n + 1 - (i + 1) = (n - (i + 1)) + 1 := by omega
  rw [hsub, Function.iterate_succ_apply']
  rfl

/-- Left-peeling recurrence `sdpkePower g φ (n + 1) = φ^n(g) * sdpkePower g φ n`. -/
theorem sdpkePower_succ_left {G : Type*} [Monoid G] (g : G) (φ : G →* G) (n : ℕ) :
    sdpkePower g φ (n + 1) = (φ^[n]) g * sdpkePower g φ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    calc
      sdpkePower g φ (k + 2)
          = φ (sdpkePower g φ (k + 1)) * g := sdpkePower_succ g φ (k + 1)
      _ = φ ((φ^[k]) g * sdpkePower g φ k) * g := by rw [ih]
      _ = φ ((φ^[k]) g) * (φ (sdpkePower g φ k) * g) := by rw [map_mul, mul_assoc]
      _ = (φ^[k + 1]) g * sdpkePower g φ (k + 1) := by
        rw [← Function.iterate_succ_apply' φ k g, ← sdpkePower_succ]

/-- Consistency between `sdpkePower` (monoid product) and `sdpkePowerPos` (semigroup recursion). -/
theorem sdpkePower_eq_pos {G : Type*} [Monoid G] (g : G) (φ : G →* G) (n : ℕ) :
    sdpkePower g φ (n + 1) = sdpkePowerPos g φ.toMulHom n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sdpkePower_succ, ih, sdpkePowerPos_succ]
    rfl

/-- Holomorph exponentiation formula (`main.tex:54`):
`(g, φ)^n = (∏_{i=0}^{n-1} φ^{n - (i + 1)}(g), φ^n)` in `Holomorph G`. -/
theorem holomorph_pow_eq {G : Type*} [Group G] (g : G) (φ : MulAut G) (n : ℕ) :
    (⟨g, MulOpposite.op φ⟩ : Holomorph G) ^ n =
      ⟨sdpkePower g φ.toMonoidHom n, MulOpposite.op (φ ^ n)⟩ := by
  induction n with
  | zero =>
    ext
    · rfl
    · simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext
    · change φ (sdpkePower g φ.toMonoidHom k) * g = sdpkePower g φ.toMonoidHom (k + 1)
      rw [sdpkePower_succ]
      rfl
    · change MulOpposite.op (φ ^ k) * MulOpposite.op φ = MulOpposite.op (φ ^ (k + 1))
      rw [← MulOpposite.op_mul, pow_succ']

/-! ### Section 1.2.2: Semidirect Product Key Exchange (`main.tex:57-75`) -/

/-- Additive law for `sdpkePowerPos` in any semigroup (`main.tex:68-70`):
`φ^{x+1}(a_{y+1}) * a_{x+1} = a_{x+y+2}`. -/
theorem sdpkePowerPos_add {G : Type*} [Semigroup G] (g : G) (φ : G →ₙ* G) (x y : ℕ) :
    (φ^[x + 1]) (sdpkePowerPos g φ y) * sdpkePowerPos g φ x =
      sdpkePowerPos g φ (x + y + 1) := by
  induction x with
  | zero =>
    simp [sdpkePowerPos, add_comm]
  | succ k ih =>
    have h1 : (φ^[k + 2]) (sdpkePowerPos g φ y) * sdpkePowerPos g φ (k + 1) =
        φ ((φ^[k + 1]) (sdpkePowerPos g φ y) * sdpkePowerPos g φ k) * g := by
      rw [sdpkePowerPos_succ, ← mul_assoc, map_mul, Function.iterate_succ_apply']
    rw [h1, ih, ← sdpkePowerPos_succ]
    congr 1
    omega

/-- SDPKE key agreement in an arbitrary semigroup `G` (`main.tex:66-72`, `main.tex:89`):
for private exponents `x + 1` and `y + 1`, Alice's key `φ^{x+1}(B) * A` and Bob's key
`φ^{y+1}(A) * B` both equal `a_{x+y+2}`. -/
theorem sdpke_key_agreement_semigroup {G : Type*} [Semigroup G] (g : G) (φ : G →ₙ* G)
    (x y : ℕ) :
    (φ^[x + 1]) (sdpkePowerPos g φ y) * sdpkePowerPos g φ x =
      (φ^[y + 1]) (sdpkePowerPos g φ x) * sdpkePowerPos g φ y := by
  rw [sdpkePowerPos_add, sdpkePowerPos_add, add_comm x y]

/-- Product-splitting formula from `main.tex:68`:
`φ^x(a_y) * a_x = (∏_{i=0}^{y-1} φ^{x+y-(i+1)}(g)) * (∏_{i=0}^{x-1} φ^{x-(i+1)}(g))`. -/
theorem sdpke_key_prod_formula {G : Type*} [Monoid G] (g : G) (φ : G →* G) (x y : ℕ) :
    (φ^[x]) (sdpkePower g φ y) * sdpkePower g φ x =
      ((List.range y).map (fun i ↦ (φ^[x + y - (i + 1)]) g)).prod *
        ((List.range x).map (fun i ↦ (φ^[x - (i + 1)]) g)).prod := by
  unfold sdpkePower
  congr 1
  rw [map_list_prod_iterate, List.map_map]
  congr 1
  refine List.map_congr_left ?_
  intro i hi
  rw [List.mem_range] at hi
  change (φ^[x]) ((φ^[y - (i + 1)]) g) = (φ^[x + y - (i + 1)]) g
  rw [← Function.iterate_add_apply]
  congr 1
  omega

/-- Additive law for `sdpkePower` in any monoid: `φ^x(a_y) * a_x = a_{x+y}` (`main.tex:68-70`). -/
theorem sdpkePower_add {G : Type*} [Monoid G] (g : G) (φ : G →* G) (x y : ℕ) :
    (φ^[x]) (sdpkePower g φ y) * sdpkePower g φ x = sdpkePower g φ (x + y) := by
  induction x with
  | zero => simp
  | succ k ih =>
    have h1 : (φ^[k + 1]) (sdpkePower g φ y) * sdpkePower g φ (k + 1) =
        φ ((φ^[k]) (sdpkePower g φ y) * sdpkePower g φ k) * g := by
      rw [sdpkePower_succ, ← mul_assoc, map_mul, Function.iterate_succ_apply']
    rw [h1, ih, ← sdpkePower_succ]
    congr 1
    omega

/-- SDPKE key agreement in any monoid `G` (`main.tex:66-72`):
for `A = a_x` and `B = a_y`, Alice's key `K_A = φ^x(B) * A` equals Bob's key `K_B = φ^y(A) * B`
(and both equal `a_{x+y}`). -/
theorem sdpke_key_agreement {G : Type*} [Monoid G] (g : G) (φ : G →* G) (x y : ℕ) :
    (φ^[x]) (sdpkePower g φ y) * sdpkePower g φ x =
      (φ^[y]) (sdpkePower g φ x) * sdpkePower g φ y := by
  rw [sdpkePower_add, sdpkePower_add, add_comm x y]

/-- Exact intermediate chain from `main.tex:68-70`: both product decompositions equal
`a_{x+y}`. -/
theorem sdpke_prod_chain {G : Type*} [Monoid G] (g : G) (φ : G →* G) (x y : ℕ) :
    ((List.range y).map (fun i ↦ (φ^[x + y - (i + 1)]) g)).prod *
        ((List.range x).map (fun i ↦ (φ^[x - (i + 1)]) g)).prod =
      ((List.range x).map (fun i ↦ (φ^[x + y - (i + 1)]) g)).prod *
        ((List.range y).map (fun i ↦ (φ^[y - (i + 1)]) g)).prod := by
  calc
    ((List.range y).map (fun i ↦ (φ^[x + y - (i + 1)]) g)).prod *
        ((List.range x).map (fun i ↦ (φ^[x - (i + 1)]) g)).prod
        = (φ^[x]) (sdpkePower g φ y) * sdpkePower g φ x :=
          (sdpke_key_prod_formula g φ x y).symm
    _ = (φ^[y]) (sdpkePower g φ x) * sdpkePower g φ y :=
          sdpke_key_agreement g φ x y
    _ = ((List.range x).map (fun i ↦ (φ^[y + x - (i + 1)]) g)).prod *
          ((List.range y).map (fun i ↦ (φ^[y - (i + 1)]) g)).prod :=
          sdpke_key_prod_formula g φ y x
    _ = ((List.range x).map (fun i ↦ (φ^[x + y - (i + 1)]) g)).prod *
          ((List.range y).map (fun i ↦ (φ^[y - (i + 1)]) g)).prod := by
          rw [add_comm y x]

/-- When `φ = id`, SDPKE produces `A = g^x`, `B = g^y`, and shared key `K = B * A = g^(x + y)`
rather than Diffie-Hellman's `g^(x * y)` (`main.tex:73`). -/
theorem sdpke_id_eq {G : Type*} [Monoid G] (g : G) (x y : ℕ) :
    sdpkePower g (MonoidHom.id G) x = g ^ x ∧
      ((MonoidHom.id G)^[x]) (sdpkePower g (MonoidHom.id G) y) *
          sdpkePower g (MonoidHom.id G) x = g ^ (x + y) := by
  have hid : ∀ n : ℕ, sdpkePower g (MonoidHom.id G) n = g ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [sdpkePower_succ, ih, MonoidHom.id_apply, pow_succ]
  refine ⟨hid x, ?_⟩
  rw [sdpkePower_add, hid (x + y)]

/-- Concrete counterexample showing that the `φ = id` specialization of SDPKE yields `g^(x + y)`
which differs from classical DHKE's `g^(x * y)` (`main.tex:73`): in `(ZMod 7)ˣ`, for `g = 2`,
`x = 1`, `y = 2`, we have `2^(1 + 2) = 1 ≠ 4 = 2^(1 * 2)`. -/
theorem sdpke_id_ne_dhke :
    let g : (ZMod 7)ˣ := Units.mkOfMulEqOne 2 4 (by decide)
    ((MonoidHom.id (ZMod 7)ˣ)^[1]) (sdpkePower g (MonoidHom.id _) 2) *
        sdpkePower g (MonoidHom.id _) 1 ≠
      (g ^ (2 : ℕ)) ^ (1 : ℕ) := by
  intro g h
  have h1 := (sdpke_id_eq g 1 2).2
  rw [h1] at h
  have hval : (g.val : ZMod 7) ^ 3 = (g.val : ZMod 7) ^ 2 := by
    have := congrArg Units.val h
    simpa [pow_mul] using this
  revert hval
  decide

/-! ### Section 1.2.3: The MR Public-Key Encryption Scheme (`main.tex:77-86`) -/

/-- Alice's public key `a` in the MR cryptosystem, where `(a, φ^n) = (g, φ)^n`
(`main.tex:81`). -/
def mrPublicKey {G : Type*} [Monoid G] (g : G) (φ : G →* G) (n : ℕ) : G :=
  sdpkePower g φ n

/-- Value of `mrPublicKey`. -/
theorem mrPublicKey_eq {G : Type*} [Monoid G] (g : G) (φ : G →* G) (n : ℕ) :
    mrPublicKey g φ n = sdpkePower g φ n := by
  rfl

/-- Bob's encryption of message `m ∈ G` under public key `a` and ephemeral exponent `r`:
`(c₁, c₂) = (a_r, φ^r(a) * c₁ * m)` (`main.tex:82`). -/
def mrEncrypt {G : Type*} [Monoid G] (g : G) (φ : G →* G) (a : G) (r : ℕ) (m : G) : G × G :=
  let c₁ := sdpkePower g φ r
  (c₁, (φ^[r]) a * c₁ * m)

/-- First component `c₁ = a_r` of an MR ciphertext. -/
@[simp]
theorem mrEncrypt_fst {G : Type*} [Monoid G] (g : G) (φ : G →* G) (a : G) (r : ℕ) (m : G) :
    (mrEncrypt g φ a r m).1 = sdpkePower g φ r := by
  rfl

/-- Second component `c₂ = φ^r(a) * a_r * m` of an MR ciphertext. -/
@[simp]
theorem mrEncrypt_snd {G : Type*} [Monoid G] (g : G) (φ : G →* G) (a : G) (r : ℕ) (m : G) :
    (mrEncrypt g φ a r m).2 = (φ^[r]) a * sdpkePower g φ r * m := by
  rfl

/-- Alice's decryption of ciphertext `(c₁, c₂)` using private exponent `n`:
`K = φ^n(c₁) * a`, returning `K⁻¹ * c₂` (`main.tex:83`). -/
def mrDecrypt {G : Type*} [Group G] (g : G) (φ : G →* G) (n : ℕ) (ct : G × G) : G :=
  let a := mrPublicKey g φ n
  let K := (φ^[n]) ct.1 * a
  K⁻¹ * ct.2

/-- Explicit formula for `mrDecrypt`. -/
theorem mrDecrypt_eq {G : Type*} [Group G] (g : G) (φ : G →* G) (n : ℕ) (ct : G × G) :
    mrDecrypt g φ n ct = ((φ^[n]) ct.1 * mrPublicKey g φ n)⁻¹ * ct.2 := by
  rfl

/-- Correctness of MR decryption (`main.tex:86`): for every group `G`, public `(g, φ)`,
secret key `n`, ephemeral randomness `r`, and plaintext `m ∈ G`, decrypting the encryption
of `m` recovers `m`. -/
theorem mr_decryption_correct {G : Type*} [Group G] (g : G) (φ : G →* G) (n r : ℕ) (m : G) :
    mrDecrypt g φ n (mrEncrypt g φ (mrPublicKey g φ n) r m) = m := by
  unfold mrDecrypt mrEncrypt mrPublicKey
  dsimp only
  have hK : (φ^[n]) (sdpkePower g φ r) * sdpkePower g φ n =
      (φ^[r]) (sdpkePower g φ n) * sdpkePower g φ r :=
    sdpke_key_agreement g φ n r
  rw [hK, inv_mul_cancel_left]

/-- When `φ = id`, MR encryption blinds the message by `g^(r + n) = c₁ * a` rather than
ElGamal's `a^r = g^(n * r)` (`main.tex:86`). -/
theorem mr_id_eq {G : Type*} [Group G] (g : G) (n r : ℕ) (m : G) :
    mrEncrypt g (MonoidHom.id G) (mrPublicKey g (MonoidHom.id G) n) r m =
      (g ^ r, g ^ (r + n) * m) := by
  unfold mrEncrypt mrPublicKey
  have hr := (sdpke_id_eq g r n).1
  have hK := (sdpke_id_eq g r n).2
  ext
  · exact hr
  · dsimp only
    rw [hK]

end Papers.arxiv_2202_05178
