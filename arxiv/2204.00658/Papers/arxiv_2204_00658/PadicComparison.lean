module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Caruso, Agnès David, Ariane Mézard,
   "Can we dream of a 1-adic Langlands correspondence?", arXiv:2204.00658,
   https://arxiv.org/abs/2204.00658. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.NumberTheory.Padics.LocalField
public import TauCeti.NumberTheory.LocalField.Unramified.Existence

import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.LocalField.Eisenstein.TotallyRamified
import TauCeti.NumberTheory.LocalField.Padic

/-!
# Comparison with Classical $p$-adic Tamely Ramified Extensions

This module formalizes the foundational $p$-adic tame semidirect product and field-extension setup
from Appendix A.3 of Xavier Caruso, Agnès David, and Ariane Mézard, *Can we dream of a 1-adic
Langlands correspondence?* (`arXiv:2204.00658`), working directly over genuine $p$-adic fields
$\mathbb{Q}_p = \mathbb{Q}_{[p]}$ and finite intermediate extensions inside
`AlgebraicClosure ℚ_[p]`.

See also `Papers.arxiv_2204_00658.PadicGaloisGroup` (Galois group isomorphisms, split short
exact sequence, repaired subgroup of order $[n]_p$, $p = 2, n = 2$ counterexample, and $p \to 1$
limit) and `Papers.arxiv_2204_00658.PadicTameTower` (root-choice independence, divisibility
monotonicity, inclusion-maximality and $p = 3, n = 1$ non-uniqueness, and cofinality in the maximal
tamely ramified extension of $\mathbb{Q}_p$).

## Main declarations

- `padicFrobAct`, `PadicTameSemidirect`, `padicTameSemidirect_conj_relation`,
  `card_padicTameSemidirect`: $\mathbb{Z}/(p^n - 1)\mathbb{Z} \rtimes \mathbb{Z}/n\mathbb{Z}$.
- `Qpn`, `exists_padicTameRoot`, `Kpn`, `Kp1`, `KpnMid`: the unramified extension
  $\mathbb{Q}_{p^n}$, $K_{p,n} = \mathbb{Q}_{p^n}(p^{1/(p^n-1)})$,
  $K_{p,1} = \mathbb{Q}_p(p^{1/(p-1)})$, and $\mathbb{Q}_{p^n} \cdot K_{p,1}$.
- `finrank_Qpn`, `Kpn_eq_adjoin_pair`, `Kpn_finiteDimensional`, `Kpn_isGalois`: basic structural
  properties of $\mathbb{Q}_{p^n}$ and $K_{p,n}$.
- `finrank_Qpn_Kpn`, `finrank_Kpn`, `Kpn_isTotallyRamified_over_Qpn`,
  `Kpn_isTamelyRamified_over_Qpn`: degrees and ramification via Eisenstein irreducibility.

## Source correspondence

- `dream-arxiv.tex` (`arXiv:2204.00658`), Appendix A.3
  (lines 1455--1512).
-/

public section

namespace Papers.arxiv_2204_00658

open Polynomial IntermediateField ValuativeRel

/-! ### Helper arithmetic lemmas -/

private lemma pow_sub_one_pos (p n : ℕ) [Fact p.Prime] [NeZero n] : 0 < p ^ n - 1 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have h : 2 ≤ p ^ n := le_trans hp (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ p) hn)
  omega

private lemma natCast_pow_eq_one_zmod (p n : ℕ) [Fact p.Prime] :
    (p : ZMod (p ^ n - 1)) ^ n = 1 := by
  have h2 : p ^ n = (p ^ n - 1) + 1 :=
    (Nat.sub_add_cancel (Nat.one_le_pow n p (Fact.out : p.Prime).pos)).symm
  rw [← Nat.cast_pow, h2, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

private lemma pow_zmod_val_add (p n : ℕ) [Fact p.Prime] [NeZero n] (a b : ZMod n) :
    (p : ZMod (p ^ n - 1)) ^ (a + b).val =
      (p : ZMod (p ^ n - 1)) ^ a.val * (p : ZMod (p ^ n - 1)) ^ b.val := by
  have hpow := natCast_pow_eq_one_zmod p n
  rw [ZMod.val_add, ← pow_add]
  conv_rhs =>
    rw [← Nat.div_add_mod (a.val + b.val) n, pow_add, pow_mul, hpow, one_pow, one_mul]

/-! ### 1. Semidirect product $\mathbb{Z}/(p^n - 1)\mathbb{Z} \rtimes \mathbb{Z}/n\mathbb{Z}$ -/

/-- The Frobenius action of $\mathbb{Z}/n\mathbb{Z}$ on $\mathbb{Z}/(p^n - 1)\mathbb{Z}$, where
$a \in \mathbb{Z}/n\mathbb{Z}$ acts by multiplication by $p^a \bmod (p^n - 1)$. -/
def padicFrobAct (p n : ℕ) [Fact p.Prime] [NeZero n] :
    Multiplicative (ZMod n) →* MulAut (Multiplicative (ZMod (p ^ n - 1))) where
  toFun a :=
    { toFun := fun b ↦
        Multiplicative.ofAdd
          ((p : ZMod (p ^ n - 1)) ^ (Multiplicative.toAdd a).val * Multiplicative.toAdd b)
      invFun := fun b ↦
        Multiplicative.ofAdd
          ((p : ZMod (p ^ n - 1)) ^ (-(Multiplicative.toAdd a)).val * Multiplicative.toAdd b)
      left_inv := fun b ↦ by
        simp only [toAdd_ofAdd, ← mul_assoc, ← pow_zmod_val_add, neg_add_cancel,
          ZMod.val_zero, pow_zero, one_mul, ofAdd_toAdd]
      right_inv := fun b ↦ by
        simp only [toAdd_ofAdd, ← mul_assoc, ← pow_zmod_val_add, add_neg_cancel,
          ZMod.val_zero, pow_zero, one_mul, ofAdd_toAdd]
      map_mul' := fun b₁ b₂ ↦ by simp only [toAdd_mul, mul_add, ofAdd_add] }
  map_one' := by ext b; simp
  map_mul' a₁ a₂ := by ext b; simp [pow_zmod_val_add, mul_assoc]

/-- Evaluation formula for `padicFrobAct`. -/
@[simp]
theorem padicFrobAct_apply (p n : ℕ) [Fact p.Prime] [NeZero n]
    (a : Multiplicative (ZMod n)) (b : Multiplicative (ZMod (p ^ n - 1))) :
    padicFrobAct p n a b =
      Multiplicative.ofAdd
        ((p : ZMod (p ^ n - 1)) ^ (Multiplicative.toAdd a).val * Multiplicative.toAdd b) := by
  rfl

/-- The tame local Galois semidirect product
$\mathbb{Z}/(p^n - 1)\mathbb{Z} \rtimes_{\mathrm{Frob}} \mathbb{Z}/n\mathbb{Z}$. -/
abbrev PadicTameSemidirect (p n : ℕ) [Fact p.Prime] [NeZero n] : Type :=
  Multiplicative (ZMod (p ^ n - 1)) ⋊[padicFrobAct p n] Multiplicative (ZMod n)

/-- Conjugation relation $\varphi \tau \varphi^{-1} = \tau^p$ in `PadicTameSemidirect p n`,
where $\varphi = (0, 1)$ is Frobenius and $\tau = (1, 0)$ is the tame inertia generator. -/
theorem padicTameSemidirect_conj_relation (p n : ℕ) [Fact p.Prime] [NeZero n] :
    let φ : PadicTameSemidirect p n := SemidirectProduct.inr (Multiplicative.ofAdd 1)
    let τ : PadicTameSemidirect p n := SemidirectProduct.inl (Multiplicative.ofAdd 1)
    φ * τ * φ⁻¹ = τ ^ p := by
  intro φ τ
  have hpval : (p : ZMod (p ^ n - 1)) ^ (1 : ZMod n).val = (p : ZMod (p ^ n - 1)) := by
    rcases eq_or_ne n 1 with rfl | hn1
    · have h1 : (p : ZMod (p ^ 1 - 1)) = 1 := by simpa using natCast_pow_eq_one_zmod p 1
      rw [h1, one_pow]
    · have hlt : 1 < n := by have := Nat.pos_of_ne_zero (NeZero.ne n); omega
      have hv : (1 : ZMod n).val = 1 := by simpa using ZMod.val_natCast_of_lt hlt
      rw [hv, pow_one]
  have hτp : τ ^ p = SemidirectProduct.inl (Multiplicative.ofAdd (p : ZMod (p ^ n - 1))) := by
    change (SemidirectProduct.inl (Multiplicative.ofAdd 1)) ^ p = _
    rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
  rw [hτp]
  ext <;> simp [φ, τ, hpval]

/-- Cardinality of the semidirect product:
$|\mathbb{Z}/(p^n-1)\mathbb{Z} \rtimes \mathbb{Z}/n\mathbb{Z}| = (p^n - 1) n$. -/
theorem card_padicTameSemidirect (p n : ℕ) [Fact p.Prime] [NeZero n] :
    Nat.card (PadicTameSemidirect p n) = (p ^ n - 1) * n := by
  have e : PadicTameSemidirect p n ≃
      Multiplicative (ZMod (p ^ n - 1)) × Multiplicative (ZMod n) :=
    ⟨fun x ↦ (x.left, x.right), fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_congr Multiplicative.toAdd,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.card_zmod]

/-! ### 2. Genuine $p$-adic field extensions $\mathbb{Q}_{p^n}$, $K_{p,n}$, $K_{p,1}$ -/

/-- The unramified extension $\mathbb{Q}_{p^n}/\mathbb{Q}_p$ of degree $n$ inside
`AlgebraicClosure ℚ_[p]`. -/
noncomputable def Qpn (p n : ℕ) [Fact p.Prime] :
    IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]) :=
  TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) n

/-- Unfolding identity for `Qpn`. -/
theorem Qpn_def (p n : ℕ) [Fact p.Prime] :
    Qpn p n = TauCeti.unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) n := by rfl

/-- Existence of a $(p^n - 1)$-th root of $p$ in `AlgebraicClosure ℚ_[p]`. -/
theorem exists_padicTameRoot (p n : ℕ) [Fact p.Prime] [NeZero n] :
    ∃ α : AlgebraicClosure ℚ_[p],
      α ^ (p ^ n - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p := by
  have hd := pow_sub_one_pos p n
  let f : (AlgebraicClosure ℚ_[p])[X] :=
    X ^ (p ^ n - 1) - C (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p)
  have hdeg : f.degree ≠ 0 := by rw [Polynomial.degree_X_pow_sub_C hd]; exact_mod_cast hd.ne'
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root f hdeg
  exact ⟨α, by
    rwa [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hα⟩

/-- The tamely ramified extension $K_{p,n} = \mathbb{Q}_{p^n}(p^{1/(p^n - 1)})$ inside
`AlgebraicClosure ℚ_[p]`. -/
noncomputable def Kpn (p n : ℕ) [Fact p.Prime] (α : AlgebraicClosure ℚ_[p]) :
    IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]) :=
  Qpn p n ⊔ IntermediateField.adjoin ℚ_[p] {α}

/-- Unfolding identity for `Kpn`. -/
theorem Kpn_def (p n : ℕ) [Fact p.Prime] (α : AlgebraicClosure ℚ_[p]) :
    Kpn p n α = Qpn p n ⊔ IntermediateField.adjoin ℚ_[p] {α} := by rfl

/-- The subfield $K_{p,1} = \mathbb{Q}_p(\alpha^{[n]_p}) = \mathbb{Q}_p(p^{1/(p-1)})$ inside
`AlgebraicClosure ℚ_[p]`. -/
noncomputable def Kp1 (p n : ℕ) [Fact p.Prime] (α : AlgebraicClosure ℚ_[p]) :
    IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]) :=
  IntermediateField.adjoin ℚ_[p] {α ^ QAnalogue.qInt p n}

/-- Unfolding identity for `Kp1`. -/
theorem Kp1_def (p n : ℕ) [Fact p.Prime] (α : AlgebraicClosure ℚ_[p]) :
    Kp1 p n α = IntermediateField.adjoin ℚ_[p] {α ^ QAnalogue.qInt p n} := by rfl

/-- The compositum $\mathbb{Q}_{p^n} \cdot K_{p,1} = \mathbb{Q}_{p^n}(p^{1/(p-1)})$ inside
`AlgebraicClosure ℚ_[p]`. -/
noncomputable def KpnMid (p n : ℕ) [Fact p.Prime] (α : AlgebraicClosure ℚ_[p]) :
    IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]) :=
  Qpn p n ⊔ Kp1 p n α

/-- Unfolding identity for `KpnMid`. -/
theorem KpnMid_def (p n : ℕ) [Fact p.Prime] (α : AlgebraicClosure ℚ_[p]) :
    KpnMid p n α = Qpn p n ⊔ Kp1 p n α := by rfl

/-- $\mathbb{Q}_{p^n} \le K_{p,n}$. -/
theorem Qpn_le_Kpn (p n : ℕ) [Fact p.Prime] (α : AlgebraicClosure ℚ_[p]) :
    Qpn p n ≤ Kpn p n α := le_sup_left

/-- $\mathbb{Q}_{p^n} \le \mathbb{Q}_{p^n} \cdot K_{p,1}$. -/
theorem Qpn_le_KpnMid (p n : ℕ) [Fact p.Prime] (α : AlgebraicClosure ℚ_[p]) :
    Qpn p n ≤ KpnMid p n α := le_sup_left

/-- $K_{p,1} \le \mathbb{Q}_{p^n} \cdot K_{p,1}$. -/
theorem Kp1_le_KpnMid (p n : ℕ) [Fact p.Prime] (α : AlgebraicClosure ℚ_[p]) :
    Kp1 p n α ≤ KpnMid p n α := le_sup_right

private lemma mem_Kpn_self (p n : ℕ) [Fact p.Prime] (α : AlgebraicClosure ℚ_[p]) :
    α ∈ Kpn p n α :=
  (le_sup_right : IntermediateField.adjoin ℚ_[p] {α} ≤ Kpn p n α)
    (IntermediateField.subset_adjoin ℚ_[p] {α} rfl)

/-- $K_{p,1} \le K_{p,n}$. -/
theorem Kp1_le_Kpn (p n : ℕ) [Fact p.Prime] (α : AlgebraicClosure ℚ_[p]) :
    Kp1 p n α ≤ Kpn p n α := by
  rw [Kp1_def, IntermediateField.adjoin_le_iff]
  rintro x hx
  rw [Set.mem_singleton_iff.mp hx]
  exact pow_mem (mem_Kpn_self p n α) _

/-- $\mathbb{Q}_{p^n} \cdot K_{p,1} \le K_{p,n}$. -/
theorem KpnMid_le_Kpn (p n : ℕ) [Fact p.Prime] (α : AlgebraicClosure ℚ_[p]) :
    KpnMid p n α ≤ Kpn p n α := sup_le (Qpn_le_Kpn p n α) (Kp1_le_Kpn p n α)

private lemma adjoin_eq_top_of_eq_sup_adjoin {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {E F : IntermediateField K Ω} [Algebra E F] [IsScalarTower K E F]
    (hAlg : ∀ x : E, (algebraMap E F x : Ω) = (x : Ω))
    {β : Ω} (hβmem : β ∈ F) (hF : F = E ⊔ IntermediateField.adjoin K {β}) :
    (E⟮(⟨β, hβmem⟩ : F)⟯ : IntermediateField E F) = ⊤ := by
  let M : IntermediateField E F := E⟮(⟨β, hβmem⟩ : F)⟯
  rw [← IntermediateField.restrictScalars_eq_top_iff (K := K)]
  apply IntermediateField.lift_injective F
  rw [IntermediateField.lift_top]
  refine le_antisymm (IntermediateField.lift_le _) (hF.le.trans (sup_le ?_ ?_))
  · exact fun z hz ↦
      ⟨algebraMap E F ⟨z, hz⟩, M.algebraMap_mem ⟨z, hz⟩, hAlg ⟨z, hz⟩⟩
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact ⟨⟨β, hβmem⟩, IntermediateField.subset_adjoin E _ (Set.mem_singleton _), rfl⟩

section ScopedInstances
variable (p n : ℕ) [Fact p.Prime] (α : AlgebraicClosure ℚ_[p])

/-- Canonical `Algebra` structure from $\mathbb{Q}_{p^n}$ to $K_{p,n}$. -/
noncomputable scoped instance instAlgebraQpnKpn : Algebra (Qpn p n) (Kpn p n α) :=
  (IntermediateField.inclusion (Qpn_le_Kpn p n α)).toAlgebra
/-- Scalar tower $\mathbb{Q}_p \le \mathbb{Q}_{p^n} \le K_{p,n}$. -/
scoped instance instTowerQpnKpn : IsScalarTower ℚ_[p] (Qpn p n) (Kpn p n α) :=
  .of_algebraMap_eq fun _ ↦ rfl
/-- Canonical `Algebra` structure from $\mathbb{Q}_{p^n} \cdot K_{p,1}$ to $K_{p,n}$. -/
noncomputable scoped instance instAlgebraKpnMidKpn : Algebra (KpnMid p n α) (Kpn p n α) :=
  (IntermediateField.inclusion (KpnMid_le_Kpn p n α)).toAlgebra
/-- Scalar tower $\mathbb{Q}_p \le \mathbb{Q}_{p^n} \cdot K_{p,1} \le K_{p,n}$. -/
scoped instance instTowerKpnMidKpn : IsScalarTower ℚ_[p] (KpnMid p n α) (Kpn p n α) :=
  .of_algebraMap_eq fun _ ↦ rfl
/-- Canonical `Algebra` structure from $K_{p,1}$ to $K_{p,n}$. -/
noncomputable scoped instance instAlgebraKp1Kpn : Algebra (Kp1 p n α) (Kpn p n α) :=
  (IntermediateField.inclusion (Kp1_le_Kpn p n α)).toAlgebra
/-- Scalar tower $\mathbb{Q}_p \le K_{p,1} \le K_{p,n}$. -/
scoped instance instTowerKp1Kpn : IsScalarTower ℚ_[p] (Kp1 p n α) (Kpn p n α) :=
  .of_algebraMap_eq fun _ ↦ rfl
/-- Canonical `Algebra` structure from $\mathbb{Q}_{p^n}$ to $\mathbb{Q}_{p^n} \cdot K_{p,1}$. -/
noncomputable scoped instance instAlgebraQpnKpnMid : Algebra (Qpn p n) (KpnMid p n α) :=
  (IntermediateField.inclusion (Qpn_le_KpnMid p n α)).toAlgebra
/-- Scalar tower $\mathbb{Q}_p \le \mathbb{Q}_{p^n} \le \mathbb{Q}_{p^n} \cdot K_{p,1}$. -/
scoped instance instTowerQpnKpnMid : IsScalarTower ℚ_[p] (Qpn p n) (KpnMid p n α) :=
  .of_algebraMap_eq fun _ ↦ rfl
/-- Scalar tower $\mathbb{Q}_{p^n} \le \mathbb{Q}_{p^n} \cdot K_{p,1} \le K_{p,n}$. -/
scoped instance instTowerQpnKpnMidKpn : IsScalarTower (Qpn p n) (KpnMid p n α) (Kpn p n α) :=
  .of_algebraMap_eq fun _ ↦ rfl
/-- $\mathbb{Q}_{p^n}$ is finite-dimensional over $\mathbb{Q}_p$. -/
scoped instance instFiniteDimensionalQpn : FiniteDimensional ℚ_[p] (Qpn p n) :=
  TauCeti.finiteDimensional_unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) n
/-- $\mathbb{Q}_{p^n}$ is Galois over $\mathbb{Q}_p$. -/
scoped instance instIsGaloisQpn : IsGalois ℚ_[p] (Qpn p n) :=
  TauCeti.isGalois_unramifiedExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) n

end ScopedInstances

/-- Degree of the unramified extension: $[\mathbb{Q}_{p^n} : \mathbb{Q}_p] = n$. -/
theorem finrank_Qpn (p n : ℕ) [Fact p.Prime] [NeZero n] :
    Module.finrank ℚ_[p] (Qpn p n) = n :=
  TauCeti.finrank_unramifiedExtension (K := ℚ_[p]) (Ω := AlgebraicClosure ℚ_[p]) (NeZero.ne n)

/-- For any primitive $(p^n - 1)$-th root of unity $\zeta$,
$K_{p,n} = \mathbb{Q}_p(\zeta, \alpha)$. -/
theorem Kpn_eq_adjoin_pair (p n : ℕ) [Fact p.Prime] [NeZero n]
    (α : AlgebraicClosure ℚ_[p]) {ζ : AlgebraicClosure ℚ_[p]}
    (hζ : IsPrimitiveRoot ζ (p ^ n - 1)) :
    Kpn p n α = IntermediateField.adjoin ℚ_[p] {ζ, α} := by
  have hζ' : IsPrimitiveRoot ζ (Nat.card 𝓀[ℚ_[p]] ^ n - 1) := by rwa [Padic.natCard_residueField]
  rw [Kpn_def, Qpn_def, TauCeti.unramifiedExtension_eq_adjoin_simple (NeZero.ne n) hζ',
    ← IntermediateField.adjoin_union]
  rfl

/-- $K_{p,n}$ is finite-dimensional over $\mathbb{Q}_p$. -/
theorem Kpn_finiteDimensional (p n : ℕ) [Fact p.Prime] [NeZero n]
    (α : AlgebraicClosure ℚ_[p]) : FiniteDimensional ℚ_[p] (Kpn p n α) := by
  obtain ⟨ζ, hζ⟩ := TauCeti.exists_isPrimitiveRoot_natCard_pow_sub_one
    (K := ℚ_[p]) (Ω := AlgebraicClosure ℚ_[p]) (NeZero.ne n)
  rw [Padic.natCard_residueField] at hζ
  rw [Kpn_eq_adjoin_pair p n α hζ]
  exact IntermediateField.finiteDimensional_adjoin_pair
    (Algebra.IsIntegral.isIntegral ζ) (Algebra.IsIntegral.isIntegral α)

private lemma mem_Qpn_of_pow_eq_one (p n : ℕ) [Fact p.Prime] [NeZero n]
    {x : AlgebraicClosure ℚ_[p]} (hx : x ^ (p ^ n - 1) = 1) : x ∈ Qpn p n := by
  rw [Qpn_def, TauCeti.unramifiedExtension_eq_adjoin_setOf_pow_eq_one (NeZero.ne n)]
  apply IntermediateField.subset_adjoin
  simpa [Padic.natCard_residueField] using hx

private lemma padicTameRoot_ne_zero (p n : ℕ) [Fact p.Prime] [NeZero n]
    {α : AlgebraicClosure ℚ_[p]}
    (hα : α ^ (p ^ n - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p) : α ≠ 0 := by
  intro h0
  have hp0 : algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p = 0 := by
    rw [← hα, h0, zero_pow (pow_sub_one_pos p n).ne']
  exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).injective (by simpa using hp0))

/-- $K_{p,n}$ is a Galois extension of $\mathbb{Q}_p$. -/
theorem Kpn_isGalois (p n : ℕ) [Fact p.Prime] [NeZero n]
    {α : AlgebraicClosure ℚ_[p]}
    (hα : α ^ (p ^ n - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p) :
    IsGalois ℚ_[p] (Kpn p n α) := by
  have hα0 := padicTameRoot_ne_zero p n hα
  have hnorm : Normal ℚ_[p] (Kpn p n α) := by
    rw [IntermediateField.normal_iff_forall_map_le]
    intro σ
    rw [Kpn_def, IntermediateField.map_le_iff_le_comap]
    refine sup_le ?_ ?_
    · rw [← IntermediateField.map_le_iff_le_comap]
      exact (IntermediateField.normal_iff_forall_map_le.mp
        (instIsGaloisQpn p n).to_normal σ).trans (Qpn_le_Kpn p n α)
    · rw [IntermediateField.adjoin_le_iff]
      rintro x hx
      rw [Set.mem_singleton_iff.mp hx]
      change σ α ∈ Kpn p n α
      have hpow : (σ α / α) ^ (p ^ n - 1) = 1 := by
        rw [div_pow, ← map_pow, hα, AlgHom.commutes, div_self (hα ▸ pow_ne_zero _ hα0)]
      rw [← div_mul_cancel₀ (σ α) hα0]
      exact mul_mem (Qpn_le_Kpn p n α (mem_Qpn_of_pow_eq_one p n hpow)) (mem_Kpn_self p n α)
  exact ⟨⟩

/-! #### Private local-field Eisenstein setup -/

section LocalFieldSetup

private noncomputable local instance instValRelIntField (p : ℕ) [Fact p.Prime]
    (E : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [Module.Finite ℚ_[p] E] :
    ValuativeRel E :=
  TauCeti.finiteIntermediateFieldValuativeRel ℚ_[p] (AlgebraicClosure ℚ_[p]) E

private noncomputable local instance instTopIntField (p : ℕ) [Fact p.Prime]
    (E : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [Module.Finite ℚ_[p] E] :
    TopologicalSpace E :=
  TauCeti.finiteIntermediateFieldTopology ℚ_[p] (AlgebraicClosure ℚ_[p]) E

private local instance instLocalFieldIntField (p : ℕ) [Fact p.Prime]
    (E : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [Module.Finite ℚ_[p] E] :
    IsNonarchimedeanLocalField E :=
  TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p] (AlgebraicClosure ℚ_[p]) E

private local instance instValExtIntField (p : ℕ) [Fact p.Prime]
    (E : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])) [Module.Finite ℚ_[p] E] :
    ValuativeExtension ℚ_[p] E :=
  TauCeti.finiteIntermediateField_valuativeExtension ℚ_[p] (AlgebraicClosure ℚ_[p]) E

private local instance instIsUnramifiedQpn (p n : ℕ) [Fact p.Prime] :
    TauCeti.IsUnramified ℚ_[p] (Qpn p n) :=
  TauCeti.isUnramified_unramifiedExtension (K := ℚ_[p]) (Ω := AlgebraicClosure ℚ_[p])

private lemma eisenstein_pure_radical_props
    {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L]
    {π : 𝒪[K]} (hπ : Irreducible π) {d : ℕ} (hd : 0 < d)
    {ξ : L} (hξ : ξ ^ d = algebraMap K L (π : K)) (hgen : K⟮ξ⟯ = ⊤) :
    TauCeti.IsTotallyRamified K L ∧ TauCeti.ramificationIndex K L = d ∧
      TauCeti.inertiaDegree K L = 1 ∧ Module.finrank K L = d := by
  have hval : valuation L ξ ≤ 1 := by
    have hpow : (valuation L ξ) ^ d ≤ 1 := by
      rw [← map_pow, hξ]
      exact (Valuation.mem_integer_iff (valuation L) _).1 (algebraMap 𝒪[K] 𝒪[L] π).2
    exact (pow_le_one_iff_of_nonneg zero_le hd.ne').1 hpow
  let ξO : 𝒪[L] := ⟨ξ, (Valuation.mem_integer_iff (valuation L) ξ).2 hval⟩
  let f : 𝒪[K][X] := X ^ d - C π
  have hf : f.IsEisensteinAt 𝓂[K] := TauCeti.isEisensteinAt_X_pow_sub_C_of_irreducible hπ hd
  have hroot : (f.map (algebraMap 𝒪[K] 𝒪[L])).IsRoot ξO := by
    rw [Polynomial.IsRoot, Polynomial.eval_map]
    simp only [f, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero]
    exact Subtype.ext (by simpa [ξO] using hξ)
  have htot := TauCeti.isTotallyRamified_of_eisenstein_adjoin_eq_top hf hroot hgen
  have hram : TauCeti.ramificationIndex K L = d := by
    have h := TauCeti.ramificationIndex_eq_natDegree_of_eisenstein_adjoin_eq_top f hf ξO hroot hgen
    rwa [show f.natDegree = d from Polynomial.natDegree_X_pow_sub_C π] at h
  have hiner := TauCeti.inertiaDegree_eq_one_of_eisenstein_adjoin_eq_top f hf ξO hroot hgen
  exact ⟨htot, hram, hiner, by rw [← TauCeti.ramificationIndex_mul_inertiaDegree K L, hram, hiner,
    mul_one]⟩

private lemma eisenstein_over_Qpn {p n d : ℕ} [Fact p.Prime] (hd : 0 < d)
    {F : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])} [Module.Finite ℚ_[p] F]
    (hQF : Qpn p n ≤ F) {β : AlgebraicClosure ℚ_[p]} (hβmem : β ∈ F)
    (hF : F = Qpn p n ⊔ IntermediateField.adjoin ℚ_[p] {β})
    (hβ : β ^ d = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p) :
    let _ : Algebra (Qpn p n) F := (IntermediateField.inclusion hQF).toAlgebra
    TauCeti.IsTotallyRamified (Qpn p n) F ∧ TauCeti.ramificationIndex (Qpn p n) F = d ∧
      Module.finrank (Qpn p n) F = d := by
  let _ : Algebra (Qpn p n) F := (IntermediateField.inclusion hQF).toAlgebra
  have _ : IsScalarTower ℚ_[p] (Qpn p n) F := .of_algebraMap_eq fun _ ↦ rfl
  have _ : ValuativeExtension (Qpn p n) F := (IntermediateField.inclusion hQF).valuativeExtension
  have hπ : Irreducible (algebraMap 𝒪[ℚ_[p]] 𝒪[Qpn p n] (p : 𝒪[ℚ_[p]])) :=
    TauCeti.IsUnramified.irreducible_algebraMap (TauCeti.Padic.irreducible_natCast_self (p := p))
  have hξ : (⟨β, hβmem⟩ : F) ^ d =
      algebraMap (Qpn p n) F
        ((algebraMap 𝒪[ℚ_[p]] 𝒪[Qpn p n] (p : 𝒪[ℚ_[p]]) : 𝒪[Qpn p n]) : Qpn p n) :=
    Subtype.ext (by simpa using hβ)
  have hgen := adjoin_eq_top_of_eq_sup_adjoin (fun _ ↦ rfl) hβmem hF
  obtain ⟨htot, hram, _, hfin⟩ := eisenstein_pure_radical_props hπ hd hξ hgen
  exact ⟨htot, hram, hfin⟩

private lemma ringChar_residueField_Qpn (p n : ℕ) [Fact p.Prime] :
    ringChar 𝓀[Qpn p n] = p := by
  have hpne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpne' : (p : Qpn p n) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [← TauCeti.natCastValuation_ne_zero_iff_ringChar_eq (Qpn p n) (Fact.out : p.Prime) hpne']
  have hval := TauCeti.natCastValuation_eq_ramificationIndex_mul (K := ℚ_[p]) (L := Qpn p n) p hpne
  rw [Padic.natCastValuation_self, mul_one] at hval
  have hrpos := TauCeti.ramificationIndex_pos (K := ℚ_[p]) (L := Qpn p n)
  omega

end LocalFieldSetup

/-! #### Degrees and ramification of $K_{p,n}$ -/

/-- Relative degree $[K_{p,n} : \mathbb{Q}_{p^n}] = p^n - 1$. -/
theorem finrank_Qpn_Kpn (p n : ℕ) [Fact p.Prime] [NeZero n]
    {α : AlgebraicClosure ℚ_[p]}
    (hα : α ^ (p ^ n - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p) :
    Module.finrank (Qpn p n) (Kpn p n α) = p ^ n - 1 := by
  have _ : Module.Finite ℚ_[p] (Kpn p n α) := Kpn_finiteDimensional p n α
  exact (eisenstein_over_Qpn (pow_sub_one_pos p n) (Qpn_le_Kpn p n α) (mem_Kpn_self p n α)
    (Kpn_def p n α) hα).2.2

/-- Total degree $[K_{p,n} : \mathbb{Q}_p] = n (p^n - 1)$. -/
theorem finrank_Kpn (p n : ℕ) [Fact p.Prime] [NeZero n]
    {α : AlgebraicClosure ℚ_[p]}
    (hα : α ^ (p ^ n - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p) :
    Module.finrank ℚ_[p] (Kpn p n α) = n * (p ^ n - 1) := by
  have _ : FiniteDimensional ℚ_[p] (Kpn p n α) := Kpn_finiteDimensional p n α
  have _ : FiniteDimensional (Qpn p n) (Kpn p n α) :=
    Module.Finite.of_restrictScalars_finite ℚ_[p] (Qpn p n) (Kpn p n α)
  rw [← Module.finrank_mul_finrank ℚ_[p] (Qpn p n) (Kpn p n α),
    finrank_Qpn p n, finrank_Qpn_Kpn p n hα]

/-- $K_{p,n}/\mathbb{Q}_{p^n}$ is totally ramified (with the canonical local-field structure). -/
theorem Kpn_isTotallyRamified_over_Qpn (p n : ℕ) [Fact p.Prime] [NeZero n]
    {α : AlgebraicClosure ℚ_[p]}
    (hα : α ^ (p ^ n - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p) :
    let _ : Module.Finite ℚ_[p] (Kpn p n α) := Kpn_finiteDimensional p n α
    let _ := TauCeti.finiteIntermediateFieldValuativeRel ℚ_[p] (AlgebraicClosure ℚ_[p])
      (Kpn p n α)
    let _ := TauCeti.finiteIntermediateFieldTopology ℚ_[p] (AlgebraicClosure ℚ_[p]) (Kpn p n α)
    let _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p]
      (AlgebraicClosure ℚ_[p]) (Kpn p n α)
    TauCeti.IsTotallyRamified (Qpn p n) (Kpn p n α) := by
  let _ : Module.Finite ℚ_[p] (Kpn p n α) := Kpn_finiteDimensional p n α
  exact (eisenstein_over_Qpn (pow_sub_one_pos p n) (Qpn_le_Kpn p n α) (mem_Kpn_self p n α)
    (Kpn_def p n α) hα).1

/-- $K_{p,n}/\mathbb{Q}_{p^n}$ is tamely ramified (with the canonical local-field structures),
since $p \nmid (p^n - 1)$. -/
theorem Kpn_isTamelyRamified_over_Qpn (p n : ℕ) [Fact p.Prime] [NeZero n]
    {α : AlgebraicClosure ℚ_[p]}
    (hα : α ^ (p ^ n - 1) = algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) p) :
    let _ : Module.Finite ℚ_[p] (Kpn p n α) := Kpn_finiteDimensional p n α
    let _ := TauCeti.finiteIntermediateFieldValuativeRel ℚ_[p] (AlgebraicClosure ℚ_[p]) (Qpn p n)
    let _ := TauCeti.finiteIntermediateFieldTopology ℚ_[p] (AlgebraicClosure ℚ_[p]) (Qpn p n)
    let _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p]
      (AlgebraicClosure ℚ_[p]) (Qpn p n)
    let _ := TauCeti.finiteIntermediateFieldValuativeRel ℚ_[p] (AlgebraicClosure ℚ_[p])
      (Kpn p n α)
    let _ := TauCeti.finiteIntermediateFieldTopology ℚ_[p] (AlgebraicClosure ℚ_[p]) (Kpn p n α)
    let _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p]
      (AlgebraicClosure ℚ_[p]) (Kpn p n α)
    TauCeti.IsTamelyRamified (Qpn p n) (Kpn p n α) := by
  let _ : Module.Finite ℚ_[p] (Kpn p n α) := Kpn_finiteDimensional p n α
  let _ := TauCeti.finiteIntermediateFieldValuativeRel ℚ_[p] (AlgebraicClosure ℚ_[p]) (Qpn p n)
  let _ := TauCeti.finiteIntermediateFieldTopology ℚ_[p] (AlgebraicClosure ℚ_[p]) (Qpn p n)
  let _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p]
    (AlgebraicClosure ℚ_[p]) (Qpn p n)
  let _ := TauCeti.finiteIntermediateFieldValuativeRel ℚ_[p] (AlgebraicClosure ℚ_[p]) (Kpn p n α)
  let _ := TauCeti.finiteIntermediateFieldTopology ℚ_[p] (AlgebraicClosure ℚ_[p]) (Kpn p n α)
  let _ := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p]
    (AlgebraicClosure ℚ_[p]) (Kpn p n α)
  have hram : TauCeti.ramificationIndex (Qpn p n) (Kpn p n α) = p ^ n - 1 :=
    (eisenstein_over_Qpn (pow_sub_one_pos p n) (Qpn_le_Kpn p n α) (mem_Kpn_self p n α)
      (Kpn_def p n α) hα).2.1
  rw [TauCeti.isTamelyRamified_iff, ringChar_residueField_Qpn p n, hram]
  intro hdvd
  have hpn : p ∣ p ^ n := dvd_pow_self p (NeZero.ne n)
  have h1 : 1 ≤ p ^ n := Nat.one_le_pow n p (Fact.out : p.Prime).pos
  have hsub : p ^ n - (p ^ n - 1) = 1 := by omega
  exact (Fact.out : p.Prime).not_dvd_one (hsub ▸ Nat.dvd_sub hpn hdvd)

end Papers.arxiv_2204_00658
