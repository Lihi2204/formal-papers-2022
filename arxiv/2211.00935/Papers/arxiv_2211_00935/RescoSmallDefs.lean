module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Be’eri Greenfeld, "Affine Noetherian
   algebras, filtrations and presentations", arXiv:2211.00935, https://arxiv.org/abs/2211.00935,
   DOI: https://doi.org/10.1090/proc/16230. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.LinearAlgebra.FreeAlgebra
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.Algebra.OreExtension.Degree
public import TauCeti.RingTheory.Derivation.Localization

import PaperLib.Algebra.OreExtension.Basic
import PaperLib.Algebra.OreExtension.Noetherian
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Finsupp.Encodable
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NoncommRing

/-!
# The Resco–Small Differential Polynomial Algebras and Isomorphism Rigidity

For any prime $p$ and sequence $\lambda : \mathbb{N} \to \mathbb{F}_p$, this module constructs
the rational function field $K = \mathbb{F}_p(t_0, t_1, \dots)$, its countable subfield of
$p$-th powers $F = K^p = \mathbb{F}_p(t_0^p, t_1^p, \dots)$, the $F$-linear derivation
$\delta_\lambda : K \to K$ determined by $\delta_\lambda(t_k) = t_{k+1} + \lambda_k t_0$, and
the differential polynomial ring $R_\lambda = K[x; \delta_\lambda]$ as a genuine Ore extension
`TauCeti.OreExtension (AlgHom.id (baseField p) (FracField p)) (sigmaDeriv p lam)`. When
$\lambda = 0$, this is the Resco–Small algebra $R_0 = K[x; \delta_0]$.

We prove that every $R_\lambda$ is a non-commutative, left and right Noetherian, $2$-generated
affine $F$-algebra ($R_\lambda = F\langle t_0, x \rangle$), and establish the isomorphism rigidity
theorem of Section 3 (`eventually_eq_of_algEquiv`): whenever $R_\lambda \cong_F R_{\lambda'}$ as
$F$-algebras, $\lambda_k = \lambda'_k$ for all sufficiently large $k$.

## Main declarations

- `Papers.arxiv_2211_00935.FracField`, `Papers.arxiv_2211_00935.var`,
  `Papers.arxiv_2211_00935.baseField`, `Papers.arxiv_2211_00935.mem_baseField_iff`,
  `Papers.arxiv_2211_00935.pow_prime_mem_baseField`,
  `Papers.arxiv_2211_00935.countable_baseField`, `Papers.arxiv_2211_00935.instCharPBaseField`,
  `Papers.arxiv_2211_00935.zmodBase`, `Papers.arxiv_2211_00935.varPowBase`: the rational
  function field $K = \mathbb{F}_p(t_0, t_1, \dots)$ and its countable subfield $F = K^p$.
- `Papers.arxiv_2211_00935.polyDeriv`, `Papers.arxiv_2211_00935.fracDeriv`,
  `Papers.arxiv_2211_00935.sigmaDeriv`, `Papers.arxiv_2211_00935.DiffAlgebra`,
  `Papers.arxiv_2211_00935.RescoSmallAlgebra`: the derivations $\delta_\lambda$, the differential
  polynomial algebras $R_\lambda = K[x; \delta_\lambda]$, and the Resco–Small algebra $R_0$.
- `Papers.arxiv_2211_00935.isNoetherianRing_diffAlgebra`,
  `Papers.arxiv_2211_00935.isNoetherianRing_mulOpposite_diffAlgebra`,
  `Papers.arxiv_2211_00935.canonicalSurj`,
  `Papers.arxiv_2211_00935.canonicalSurj_surjective`,
  `Papers.arxiv_2211_00935.finiteType_diffAlgebra`,
  `Papers.arxiv_2211_00935.exists_mul_ne_mul_diffAlgebra`: left and right Noetherianity,
  $2$-generator affine generation by $\{t_0, x\}$, and non-commutativity of $R_\lambda$.
- `Papers.arxiv_2211_00935.eq_C_var_of_pow_prime_eq`,
  `Papers.arxiv_2211_00935.algEquiv_C_eq`,
  `Papers.arxiv_2211_00935.natDegree_algEquiv_X`,
  `Papers.arxiv_2211_00935.eventually_eq_of_algEquiv`: isomorphism rigidity of $\{R_\lambda\}$.

## Source correspondence

- `main.tex` (`arXiv:2211.00935`):
  - Section 1 (`\label{rescosmall}`, lines 93–104): definition of the Resco–Small algebra
    `RescoSmallAlgebra`.
  - Section 3 (`\label{main_1}`, lines 188–204): construction of $K$, $F = K^p$, $\delta_\lambda$,
    and $R_\lambda = K[x; \delta_\lambda]$; left/right Noetherianity, $2$-generator affine
    generation, $p$-th root rigidity, degree-$1$ rigidity on $x$, and eventual equality
    `eventually_eq_of_algEquiv`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_00935

open TauCeti.OreExtension

/-! ### 1. Rational function field, $p$-th power subfield, derivations, and Ore extensions -/

/-- The rational function field $\mathbb{F}_p(t_0, t_1, \dots)$ in countably many indeterminates
over $\mathbb{F}_p$, constructed as the fraction field of `MvPolynomial ℕ (ZMod p)`. -/
abbrev FracField (p : ℕ) : Type :=
  FractionRing (MvPolynomial ℕ (ZMod p))

/-- `FracField p` is countable whenever `p` is prime. -/
theorem countable_fracField (p : ℕ) [Fact p.Prime] : Countable (FracField p) := by
  have _ : Countable (MvPolynomial ℕ (ZMod p)) :=
    Function.Injective.countable (f := fun g : MvPolynomial ℕ (ZMod p) ↦ g.coeff)
      (fun _ _ h ↦ AddMonoidAlgebra.coeff_injective h)
  let f : MvPolynomial ℕ (ZMod p) × nonZeroDivisors (MvPolynomial ℕ (ZMod p)) → FracField p :=
    fun x ↦ IsLocalization.mk' (FracField p) x.1 x.2
  have hf : Function.Surjective f := fun z ↦ by
    obtain ⟨a, b, rfl⟩ :=
      IsLocalization.exists_mk'_eq (M := nonZeroDivisors (MvPolynomial ℕ (ZMod p))) z
    exact ⟨(a, b), rfl⟩
  exact hf.countable

/-- The $k$-th indeterminate $t_k \in \mathbb{F}_p(t_0, t_1, \dots)$. -/
def var (p : ℕ) (k : ℕ) : FracField p :=
  algebraMap (MvPolynomial ℕ (ZMod p)) (FracField p) (MvPolynomial.X k)

/-- Definitional expansion of `var p k`. -/
theorem var_def (p k : ℕ) :
    var p k = algebraMap (MvPolynomial ℕ (ZMod p)) (FracField p) (MvPolynomial.X k) := by
  unfold var
  rfl

/-- Every indeterminate $t_k$ is nonzero in `FracField p` for prime `p`. -/
theorem var_ne_zero (p : ℕ) [Fact p.Prime] (k : ℕ) : var p k ≠ 0 := by
  rw [var_def]
  intro h
  have h0 : (MvPolynomial.X k : MvPolynomial ℕ (ZMod p)) = 0 :=
    IsFractionRing.injective (MvPolynomial ℕ (ZMod p)) (FracField p) (h.trans (map_zero _).symm)
  exact MvPolynomial.X_ne_zero k h0

/-- The subfield $F = K^p = \{a^p \mid a \in K\}$ of $p$-th powers inside `FracField p`. -/
def baseField (p : ℕ) [Fact p.Prime] : Subfield (FracField p) :=
  (frobenius (FracField p) p).fieldRange

/-- Definitional expansion of `baseField p`. -/
theorem baseField_def (p : ℕ) [Fact p.Prime] :
    baseField p = (frobenius (FracField p) p).fieldRange := by
  unfold baseField
  rfl

/-- An element of `FracField p` lies in `baseField p` if and only if it is a $p$-th power. -/
@[simp, grind =]
theorem mem_baseField_iff {p : ℕ} [Fact p.Prime] {a : FracField p} :
    a ∈ baseField p ↔ ∃ b : FracField p, b ^ p = a := by
  rw [baseField_def]
  simp [RingHom.mem_fieldRange, frobenius_def]

/-- Every $p$-th power in `FracField p` belongs to `baseField p`. -/
theorem pow_prime_mem_baseField (p : ℕ) [Fact p.Prime] (a : FracField p) :
    a ^ p ∈ baseField p :=
  mem_baseField_iff.mpr ⟨a, rfl⟩

/-- The subfield `baseField p` is countable for every prime `p`. -/
theorem countable_baseField (p : ℕ) [Fact p.Prime] : Countable (baseField p) := by
  have _ : Countable (FracField p) := countable_fracField p
  exact inferInstance

/-- The subfield `baseField p` has characteristic `p`. -/
instance instCharPBaseField (p : ℕ) [Fact p.Prime] : CharP (baseField p) p :=
  (Subfield.subtype (baseField p)).charP (Subfield.subtype (baseField p)).injective p

private theorem algebraMap_zmod_mem_baseField (p : ℕ) [Fact p.Prime] (r : ZMod p) :
    algebraMap (ZMod p) (FracField p) r ∈ baseField p := by
  refine mem_baseField_iff.mpr ⟨algebraMap (ZMod p) (FracField p) r, ?_⟩
  rw [← map_pow, ZMod.pow_card]

/-- Canonical embedding of a prime-field scalar `r : ZMod p` into `baseField p`. -/
def zmodBase (p : ℕ) [Fact p.Prime] (r : ZMod p) : baseField p :=
  ⟨algebraMap (ZMod p) (FracField p) r, algebraMap_zmod_mem_baseField p r⟩

@[simp, grind =]
theorem coe_zmodBase (p : ℕ) [Fact p.Prime] (r : ZMod p) :
    (zmodBase p r : FracField p) = algebraMap (ZMod p) (FracField p) r := by
  unfold zmodBase
  rfl

@[simp, grind =]
theorem algebraMap_zmodBase (p : ℕ) [Fact p.Prime] (r : ZMod p) :
    algebraMap (baseField p) (FracField p) (zmodBase p r) =
      algebraMap (ZMod p) (FracField p) r :=
  coe_zmodBase p r

/-- The $p$-th power $t_k^p$ viewed as an element of `baseField p`. -/
def varPowBase (p : ℕ) [Fact p.Prime] (k : ℕ) : baseField p :=
  ⟨var p k ^ p, pow_prime_mem_baseField p (var p k)⟩

@[simp, grind =]
theorem coe_varPowBase (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (varPowBase p k : FracField p) = var p k ^ p := by
  unfold varPowBase
  rfl

@[simp, grind =]
theorem algebraMap_varPowBase (p : ℕ) [Fact p.Prime] (k : ℕ) :
    algebraMap (baseField p) (FracField p) (varPowBase p k) = var p k ^ p :=
  coe_varPowBase p k

/-- The $\mathbb{F}_p$-derivation on $\mathbb{F}_p[t_0, t_1, \dots]$ determined by
$t_k \mapsto t_{k+1} + \lambda_k t_0$. -/
def polyDeriv (p : ℕ) (lam : ℕ → ZMod p) :
    Derivation (ZMod p) (MvPolynomial ℕ (ZMod p)) (MvPolynomial ℕ (ZMod p)) :=
  MvPolynomial.mkDerivation (ZMod p)
    (fun k ↦ MvPolynomial.X (k + 1) + MvPolynomial.C (lam k) * MvPolynomial.X 0)

/-- Definitional expansion of `polyDeriv p lam`. -/
theorem polyDeriv_def (p : ℕ) (lam : ℕ → ZMod p) :
    polyDeriv p lam = MvPolynomial.mkDerivation (ZMod p)
      (fun k ↦ MvPolynomial.X (k + 1) + MvPolynomial.C (lam k) * MvPolynomial.X 0) := by
  unfold polyDeriv
  rfl

@[simp, grind =]
theorem polyDeriv_X (p : ℕ) (lam : ℕ → ZMod p) (k : ℕ) :
    polyDeriv p lam (MvPolynomial.X k) =
      MvPolynomial.X (k + 1) + MvPolynomial.C (lam k) * MvPolynomial.X 0 := by
  rw [polyDeriv_def, MvPolynomial.mkDerivation_X]

/-- The unique extension of `polyDeriv p lam` to an $\mathbb{F}_p$-derivation of the rational
function field `FracField p`. -/
def fracDeriv (p : ℕ) [Fact p.Prime] (lam : ℕ → ZMod p) :
    Derivation (ZMod p) (FracField p) (FracField p) :=
  Derivation.extendOfIsLocalization (nonZeroDivisors (MvPolynomial ℕ (ZMod p)))
    ((Algebra.linearMap (MvPolynomial ℕ (ZMod p)) (FracField p)).compDer (polyDeriv p lam))

/-- Definitional expansion of `fracDeriv p lam`. -/
theorem fracDeriv_def (p : ℕ) [Fact p.Prime] (lam : ℕ → ZMod p) :
    fracDeriv p lam = Derivation.extendOfIsLocalization
      (nonZeroDivisors (MvPolynomial ℕ (ZMod p)))
      ((Algebra.linearMap (MvPolynomial ℕ (ZMod p)) (FracField p)).compDer (polyDeriv p lam)) := by
  unfold fracDeriv
  rfl

@[simp, grind =]
theorem fracDeriv_var (p : ℕ) [Fact p.Prime] (lam : ℕ → ZMod p) (k : ℕ) :
    fracDeriv p lam (var p k) =
      var p (k + 1) + algebraMap (ZMod p) (FracField p) (lam k) * var p 0 := by
  rw [fracDeriv_def, var_def, Derivation.extendOfIsLocalization_algebraMap]
  change algebraMap (MvPolynomial ℕ (ZMod p)) (FracField p) (polyDeriv p lam (MvPolynomial.X k)) = _
  rw [polyDeriv_X, map_add, map_mul, ← var_def, ← var_def, ← MvPolynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply (ZMod p) (MvPolynomial ℕ (ZMod p)) (FracField p)]

/-- Every $p$-th power is killed by `fracDeriv p lam`. -/
theorem fracDeriv_pow_prime (p : ℕ) [Fact p.Prime] (lam : ℕ → ZMod p) (a : FracField p) :
    fracDeriv p lam (a ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero (FracField p) p, zero_mul]

/-- Every element of `baseField p` is a constant of `fracDeriv p lam`. -/
theorem fracDeriv_eq_zero_of_mem_baseField (p : ℕ) [Fact p.Prime] (lam : ℕ → ZMod p)
    {c : FracField p} (hc : c ∈ baseField p) : fracDeriv p lam c = 0 := by
  obtain ⟨b, rfl⟩ := mem_baseField_iff.mp hc
  exact fracDeriv_pow_prime p lam b

/-- The derivation `fracDeriv p lam` packaged as a `baseField p`-linear skew derivation for the
identity endomorphism of `FracField p`. -/
def sigmaDeriv (p : ℕ) [Fact p.Prime] (lam : ℕ → ZMod p) :
    TauCeti.SigmaDerivation (AlgHom.id (baseField p) (FracField p)) where
  toFun := fracDeriv p lam
  map_add' := map_add (fracDeriv p lam)
  map_smul' c a := by
    change fracDeriv p lam ((c : FracField p) * a) = (c : FracField p) * fracDeriv p lam a
    rw [(fracDeriv p lam).leibniz, fracDeriv_eq_zero_of_mem_baseField p lam c.2, smul_zero,
      add_zero, smul_eq_mul]
  leibniz' a b := by
    change fracDeriv p lam (a * b) = a * fracDeriv p lam b + fracDeriv p lam a * b
    rw [(fracDeriv p lam).leibniz, smul_eq_mul, smul_eq_mul, mul_comm b]
  map_one' := (fracDeriv p lam).map_one_eq_zero

@[simp, grind =]
theorem sigmaDeriv_apply (p : ℕ) [Fact p.Prime] (lam : ℕ → ZMod p) (a : FracField p) :
    sigmaDeriv p lam a = fracDeriv p lam a := by
  unfold sigmaDeriv
  rfl

/-- The differential polynomial algebra $R_\lambda = K[x; \delta_\lambda]$ over $F = K^p$. -/
abbrev DiffAlgebra (p : ℕ) [Fact p.Prime] (lam : ℕ → ZMod p) : Type :=
  TauCeti.OreExtension (AlgHom.id (baseField p) (FracField p)) (sigmaDeriv p lam)

/-- The Resco–Small algebra $R_0 = K[x; \delta_0]$ over $F = K^p$. -/
abbrev RescoSmallAlgebra (p : ℕ) [Fact p.Prime] : Type :=
  DiffAlgebra p 0

/-! ### 2. Noetherianity, $2$-generator affine generation, and non-commutativity -/

/-- Every differential polynomial algebra $R_\lambda$ is left Noetherian. -/
theorem isNoetherianRing_diffAlgebra (p : ℕ) [Fact p.Prime] (lam : ℕ → ZMod p) :
    IsNoetherianRing (DiffAlgebra p lam) :=
  TauCeti.OreExtension.isNoetherianRing_of_bijective Function.bijective_id

/-- Every differential polynomial algebra $R_\lambda$ is right Noetherian (its opposite ring is
left Noetherian). -/
theorem isNoetherianRing_mulOpposite_diffAlgebra (p : ℕ) [Fact p.Prime] (lam : ℕ → ZMod p) :
    IsNoetherianRing (DiffAlgebra p lam)ᵐᵒᵖ := by
  have _ : IsNoetherianRing (FracField p)ᵐᵒᵖ :=
    isNoetherianRing_of_ringEquiv (FracField p)
      { toFun := MulOpposite.op
        invFun := MulOpposite.unop
        left_inv := MulOpposite.unop_op
        right_inv := MulOpposite.op_unop
        map_mul' := fun x y ↦ by rw [← MulOpposite.op_mul, mul_comm]
        map_add' := fun _ _ ↦ rfl }
  exact TauCeti.OreExtension.isNoetherianRing_mulOpposite_of_bijective Function.bijective_id

/-- The canonical `baseField p`-algebra homomorphism from the $2$-generator free algebra sending
generator `0` to $t_0$ and generator `1` to $x$. -/
def canonicalSurj (p : ℕ) [Fact p.Prime] (lam : ℕ → ZMod p) :
    FreeAlgebra (baseField p) (Fin 2) →ₐ[baseField p] DiffAlgebra p lam :=
  FreeAlgebra.lift (baseField p)
    (fun i : Fin 2 ↦ if i = 0 then C (var p 0) else X)

/-- Definitional expansion of `canonicalSurj p lam`. -/
theorem canonicalSurj_def (p : ℕ) [Fact p.Prime] (lam : ℕ → ZMod p) :
    canonicalSurj p lam = FreeAlgebra.lift (baseField p)
      (fun i : Fin 2 ↦ if i = 0 then C (var p 0) else X) := by
  unfold canonicalSurj
  rfl

@[simp, grind =]
theorem canonicalSurj_ι_zero (p : ℕ) [Fact p.Prime] (lam : ℕ → ZMod p) :
    canonicalSurj p lam (FreeAlgebra.ι (baseField p) 0) = C (var p 0) := by
  simp [canonicalSurj_def]

@[simp, grind =]
theorem canonicalSurj_ι_one (p : ℕ) [Fact p.Prime] (lam : ℕ → ZMod p) :
    canonicalSurj p lam (FreeAlgebra.ι (baseField p) 1) = X := by
  simp [canonicalSurj_def]

private theorem exists_baseField_mul_algebraMap (p : ℕ) [Fact p.Prime] (a : FracField p) :
    ∃ (c : baseField p) (g : MvPolynomial ℕ (ZMod p)),
      a = (c : FracField p) * algebraMap (MvPolynomial ℕ (ZMod p)) (FracField p) g := by
  obtain ⟨u, v, hv, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial ℕ (ZMod p)) a
  let b : FracField p := algebraMap (MvPolynomial ℕ (ZMod p)) (FracField p) v
  have hv_ne : v ≠ 0 := nonZeroDivisors.ne_zero hv
  have hb : b ≠ 0 := by
    intro h
    exact hv_ne (IsFractionRing.injective (MvPolynomial ℕ (ZMod p)) (FracField p)
      (h.trans (map_zero _).symm))
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  refine ⟨⟨b⁻¹ ^ p, pow_prime_mem_baseField p b⁻¹⟩, u * v ^ (p - 1), ?_⟩
  change algebraMap (MvPolynomial ℕ (ZMod p)) (FracField p) u / b =
    b⁻¹ ^ p * algebraMap (MvPolynomial ℕ (ZMod p)) (FracField p) (u * v ^ (p - 1))
  rw [map_mul, map_pow]
  have hpow : b⁻¹ ^ p * b ^ (p - 1) = b⁻¹ := by
    have hsplit : b⁻¹ ^ p = b⁻¹ ^ (p - 1) * b⁻¹ := by
      rw [← pow_succ, Nat.sub_add_cancel hp]
    rw [hsplit, mul_right_comm, ← mul_pow, inv_mul_cancel₀ hb, one_pow, one_mul]
  calc
    algebraMap (MvPolynomial ℕ (ZMod p)) (FracField p) u / b
        = algebraMap (MvPolynomial ℕ (ZMod p)) (FracField p) u * b⁻¹ := div_eq_mul_inv _ _
    _ = algebraMap (MvPolynomial ℕ (ZMod p)) (FracField p) u * (b⁻¹ ^ p * b ^ (p - 1)) := by
        rw [hpow]
    _ = b⁻¹ ^ p * (algebraMap (MvPolynomial ℕ (ZMod p)) (FracField p) u * b ^ (p - 1)) := by
        ring

/-- Every differential polynomial algebra $R_\lambda$ is generated as a `baseField p`-algebra by
the two elements $t_0$ and $x$, i.e. `canonicalSurj p lam` is surjective. -/
theorem canonicalSurj_surjective (p : ℕ) [Fact p.Prime] (lam : ℕ → ZMod p) :
    Function.Surjective (canonicalSurj p lam) := by
  rw [← AlgHom.range_eq_top]
  let S : Subalgebra (baseField p) (DiffAlgebra p lam) := (canonicalSurj p lam).range
  have hC_base : ∀ c : baseField p, (C (c : FracField p) : DiffAlgebra p lam) ∈ S := fun c ↦ by
    change C (algebraMap (baseField p) (FracField p) c) ∈ S
    rw [← TauCeti.OreExtension.algebraMap_apply]
    exact algebraMap_mem S c
  have hX : (X : DiffAlgebra p lam) ∈ S :=
    ⟨FreeAlgebra.ι (baseField p) 1, canonicalSurj_ι_one p lam⟩
  have hvar : ∀ k : ℕ, (C (var p k) : DiffAlgebra p lam) ∈ S := by
    intro k
    induction k with
    | zero => exact ⟨FreeAlgebra.ι (baseField p) 0, canonicalSurj_ι_zero p lam⟩
    | succ k ih =>
      have hcomm : (X : DiffAlgebra p lam) * C (var p k) - C (var p k) * X =
          C (var p (k + 1)) + C (algebraMap (ZMod p) (FracField p) (lam k)) * C (var p 0) := by
        rw [X_mul_C_sub_C_mul_X_id, sigmaDeriv_apply, fracDeriv_var, map_add, C_mul]
      have heq : (C (var p (k + 1)) : DiffAlgebra p lam) =
          X * C (var p k) - C (var p k) * X -
            C ((zmodBase p (lam k) : FracField p)) * C (var p 0) := by
        rw [coe_zmodBase, hcomm, add_sub_cancel_right]
      rw [heq]
      exact sub_mem (sub_mem (mul_mem hX ih) (mul_mem ih hX))
        (mul_mem (hC_base (zmodBase p (lam k)))
          ⟨FreeAlgebra.ι (baseField p) 0, canonicalSurj_ι_zero p lam⟩)
  have hpoly : ∀ g : MvPolynomial ℕ (ZMod p),
      (C (algebraMap (MvPolynomial ℕ (ZMod p)) (FracField p) g) : DiffAlgebra p lam) ∈ S := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C r =>
      have : algebraMap (MvPolynomial ℕ (ZMod p)) (FracField p) (MvPolynomial.C r) =
          (zmodBase p r : FracField p) := by
        rw [coe_zmodBase, ← MvPolynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply (ZMod p) (MvPolynomial ℕ (ZMod p)) (FracField p)]
      rw [this]
      exact hC_base (zmodBase p r)
    | add g₁ g₂ h₁ h₂ =>
      rw [map_add, map_add]
      exact add_mem h₁ h₂
    | mul_X g k hg =>
      rw [map_mul, C_mul, ← var_def]
      exact mul_mem hg (hvar k)
  have hC : ∀ a : FracField p, (C a : DiffAlgebra p lam) ∈ S := by
    intro a
    obtain ⟨c, g, rfl⟩ := exists_baseField_mul_algebraMap p a
    rw [C_mul]
    exact mul_mem (hC_base c) (hpoly g)
  have hmem : ∀ q : DiffAlgebra p lam, q ∈ S := by
    intro q
    induction q using TauCeti.OreExtension.induction_on_mul with
    | C a => exact hC a
    | X => exact hX
    | add q₁ q₂ h₁ h₂ => exact add_mem h₁ h₂
    | mul q₁ q₂ h₁ h₂ => exact mul_mem h₁ h₂
  exact eq_top_iff.mpr fun q _ ↦ hmem q

/-- Every differential polynomial algebra $R_\lambda$ is an affine (finitely generated) algebra
over `baseField p`. -/
theorem finiteType_diffAlgebra (p : ℕ) [Fact p.Prime] (lam : ℕ → ZMod p) :
    Algebra.FiniteType (baseField p) (DiffAlgebra p lam) :=
  Algebra.FiniteType.of_surjective (canonicalSurj p lam) (canonicalSurj_surjective p lam)

/-- Every differential polynomial algebra $R_\lambda$ is genuinely non-commutative, witnessed by
$x t_0 \ne t_0 x$. -/
theorem exists_mul_ne_mul_diffAlgebra (p : ℕ) [Fact p.Prime] (lam : ℕ → ZMod p) :
    ∃ a b : DiffAlgebra p lam, a * b ≠ b * a := by
  refine ⟨X, C (var p 0), fun h ↦ ?_⟩
  have hsub : (X : DiffAlgebra p lam) * C (var p 0) - C (var p 0) * X = 0 := sub_eq_zero.mpr h
  rw [X_mul_C_sub_C_mul_X_id, sigmaDeriv_apply, fracDeriv_var] at hsub
  have hval : var p 1 + algebraMap (ZMod p) (FracField p) (lam 0) * var p 0 = 0 :=
    C_injective (hsub.trans (map_zero _).symm)
  have hmap : algebraMap (MvPolynomial ℕ (ZMod p)) (FracField p)
      (MvPolynomial.X 1 + MvPolynomial.C (lam 0) * MvPolynomial.X 0) = 0 := by
    simpa only [map_add, map_mul, ← var_def, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply (ZMod p) (MvPolynomial ℕ (ZMod p)) (FracField p)] using hval
  have hpoly : (MvPolynomial.X 1 + MvPolynomial.C (lam 0) * MvPolynomial.X 0 :
      MvPolynomial ℕ (ZMod p)) = 0 :=
    IsFractionRing.injective (MvPolynomial ℕ (ZMod p)) (FracField p) (hmap.trans (map_zero _).symm)
  have h1 := congrArg (MvPolynomial.pderiv 1) hpoly
  simp at h1

/-! ### 3. Isomorphism rigidity of the family $\{R_\lambda\}$ -/

private theorem diffAlgebra_pow_ne_zero {p : ℕ} [Fact p.Prime] {lam : ℕ → ZMod p}
    {f : DiffAlgebra p lam} (hf : f ≠ 0) (n : ℕ) : f ^ n ≠ 0 := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact one_ne_zero
  | succ n ih =>
    rw [pow_succ]
    exact mul_ne_zero_of_injective Function.injective_id ih hf

private theorem natDegree_pow_diffAlgebra {p : ℕ} [Fact p.Prime] {lam : ℕ → ZMod p}
    {f : DiffAlgebra p lam} (hf : f ≠ 0) (n : ℕ) :
    (f ^ n).natDegree = n * f.natDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, natDegree_mul Function.injective_id (diffAlgebra_pow_ne_zero hf n) hf, ih,
      Nat.succ_mul]

private theorem eq_C_coeff_zero_of_natDegree_eq_zero {p : ℕ} [Fact p.Prime] {lam : ℕ → ZMod p}
    {f : DiffAlgebra p lam} (hf : f.natDegree = 0) :
    f = C (coeff f 0) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < n + 1)]

/-- In $R_\lambda$, the unique $p$-th root of $t_k^p$ is $t_k$ itself. -/
theorem eq_C_var_of_pow_prime_eq {p : ℕ} [Fact p.Prime] {lam : ℕ → ZMod p}
    {f : DiffAlgebra p lam} {k : ℕ} (hf : f ^ p = C (var p k ^ p)) :
    f = C (var p k) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp] at hf
    have hpow : var p k ^ p = 0 := C_injective ((map_zero C).trans hf).symm
    exact var_ne_zero p k (eq_zero_of_pow_eq_zero hpow)
  have hdeg_mul : p * f.natDegree = 0 := by
    rw [← natDegree_pow_diffAlgebra hf_ne p, hf, natDegree_C]
  have hdeg : f.natDegree = 0 := (Nat.mul_eq_zero.mp hdeg_mul).resolve_left hp
  have hfC : f = C (coeff f 0) := eq_C_coeff_zero_of_natDegree_eq_zero hdeg
  have hcp : coeff f 0 ^ p = var p k ^ p := by
    apply C_injective (σ := AlgHom.id (baseField p) (FracField p)) (δ := sigmaDeriv p lam)
    have hpowC : (C (coeff f 0) : DiffAlgebra p lam) ^ p = C (coeff f 0 ^ p) := by
      simpa only [CRingHom_eq_C] using (map_pow
        (CRingHom (σ := AlgHom.id (baseField p) (FracField p)) (δ := sigmaDeriv p lam))
        (coeff f 0) p).symm
    rw [← hpowC, ← hfC, hf]
  have hc : coeff f 0 = var p k := frobenius_inj (FracField p) p hcp
  rw [hfC, hc]

/-- Every `baseField p`-algebra isomorphism $R_\lambda \xrightarrow{\sim} R_{\lambda'}$ fixes the
coefficient field $K$ pointwise. -/
theorem algEquiv_C_eq {p : ℕ} [Fact p.Prime] {lam lam' : ℕ → ZMod p}
    (φ : DiffAlgebra p lam ≃ₐ[baseField p] DiffAlgebra p lam') (a : FracField p) :
    φ (C a) = C a := by
  have hbase : ∀ c : baseField p, φ (C (c : FracField p)) = C (c : FracField p) := fun c ↦ by
    change φ (C (algebraMap (baseField p) (FracField p) c)) =
      C (algebraMap (baseField p) (FracField p) c)
    rw [← TauCeti.OreExtension.algebraMap_apply, φ.commutes, TauCeti.OreExtension.algebraMap_apply]
  have hvar : ∀ k : ℕ, φ (C (var p k)) = C (var p k) := fun k ↦ by
    apply eq_C_var_of_pow_prime_eq
    have hpowC : (C (var p k) : DiffAlgebra p lam) ^ p = C (var p k ^ p) := by
      simpa only [CRingHom_eq_C] using (map_pow
        (CRingHom (σ := AlgHom.id (baseField p) (FracField p)) (δ := sigmaDeriv p lam))
        (var p k) p).symm
    rw [← map_pow, hpowC]
    exact hbase (varPowBase p k)
  have hpoly : ∀ g : MvPolynomial ℕ (ZMod p),
      φ (C (algebraMap (MvPolynomial ℕ (ZMod p)) (FracField p) g)) =
        C (algebraMap (MvPolynomial ℕ (ZMod p)) (FracField p) g) := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C r =>
      have : algebraMap (MvPolynomial ℕ (ZMod p)) (FracField p) (MvPolynomial.C r) =
          (zmodBase p r : FracField p) := by
        rw [coe_zmodBase, ← MvPolynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply (ZMod p) (MvPolynomial ℕ (ZMod p)) (FracField p)]
      rw [this]
      exact hbase (zmodBase p r)
    | add g₁ g₂ h₁ h₂ =>
      simp only [map_add, h₁, h₂]
    | mul_X g k hg =>
      simp only [map_mul, C_mul, ← var_def, hg, hvar k]
  obtain ⟨c, g, rfl⟩ := exists_baseField_mul_algebraMap p a
  simp only [C_mul, map_mul, hbase c, hpoly g]

/-- Every `baseField p`-algebra isomorphism $R_\lambda \xrightarrow{\sim} R_{\lambda'}$ sends the
variable $x$ to a degree-$1$ Ore polynomial. -/
theorem natDegree_algEquiv_X {p : ℕ} [Fact p.Prime] {lam lam' : ℕ → ZMod p}
    (φ : DiffAlgebra p lam ≃ₐ[baseField p] DiffAlgebra p lam') :
    (φ X).natDegree = 1 := by
  let y : DiffAlgebra p lam' := φ X
  let q : DiffAlgebra p lam := φ.symm X
  have hq_exp : (X : DiffAlgebra p lam') =
      ∑ i ∈ q.toFinsupp.support, C (coeff q i) * y ^ i := by
    have hsum := congrArg φ (sum_monomial_eq q)
    rw [AlgEquiv.apply_symm_apply, map_sum] at hsum
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, algEquiv_C_eq]
  have hy_pos : 0 < y.natDegree := by
    by_contra h0
    have hy0 : y.natDegree = 0 := Nat.eq_zero_of_not_pos h0
    have hyC : y = C (coeff y 0) := eq_C_coeff_zero_of_natDegree_eq_zero hy0
    let cy : FracField p := coeff y 0
    have hX_C : (X : DiffAlgebra p lam') =
        C (∑ i ∈ q.toFinsupp.support, coeff q i * cy ^ i) := by
      rw [hq_exp, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpowC : (C cy : DiffAlgebra p lam') ^ i = C (cy ^ i) := by
        simpa only [CRingHom_eq_C] using (map_pow (CRingHom
          (σ := AlgHom.id (baseField p) (FracField p)) (δ := sigmaDeriv p lam')) cy i).symm
      rw [hyC, hpowC, C_mul]
    have hdeg := congrArg TauCeti.OreExtension.natDegree hX_C
    rw [natDegree_X, natDegree_C] at hdeg
    exact Nat.one_ne_zero hdeg
  have hy_ne : y ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hy_pos
    exact lt_irrefl 0 hy_pos
  have hq_ne : q ≠ 0 := by
    intro h0
    have hX0 : (X : DiffAlgebra p lam') = 0 := by
      have := congrArg φ h0
      simpa [q] using this
    have hdeg := congrArg TauCeti.OreExtension.natDegree hX0
    simp at hdeg
  have hq_pos : 0 < q.natDegree := by
    by_contra h0
    have hq0 : q.natDegree = 0 := Nat.eq_zero_of_not_pos h0
    have hqC : q = C (coeff q 0) := eq_C_coeff_zero_of_natDegree_eq_zero hq0
    have hX_C : (X : DiffAlgebra p lam') = C (coeff q 0) := by
      have := congrArg φ hqC
      simpa [q, algEquiv_C_eq] using this
    have hdeg := congrArg TauCeti.OreExtension.natDegree hX_C
    simp at hdeg
  let r : ℕ := q.natDegree
  let m : ℕ := y.natDegree
  have hq_lead_ne : coeff q r ≠ 0 := by
    rw [← leadingCoeff_def]
    exact leadingCoeff_eq_zero.not.mpr hq_ne
  have hr_mem : r ∈ q.toFinsupp.support := by
    rw [Finsupp.mem_support_iff, ← coeff_def]
    exact hq_lead_ne
  have hlead_ne : coeff (C (coeff q r) * y ^ r) (r * m) ≠ 0 := by
    have hCq_ne : (C (coeff q r) : DiffAlgebra p lam') ≠ 0 := by
      intro h0
      exact hq_lead_ne (C_injective (h0.trans (map_zero _).symm))
    have hprod_ne : C (coeff q r) * y ^ r ≠ 0 :=
      mul_ne_zero_of_injective Function.injective_id hCq_ne (diffAlgebra_pow_ne_zero hy_ne r)
    have hdeg_prod : (C (coeff q r) * y ^ r).natDegree = r * m := by
      rw [natDegree_mul Function.injective_id hCq_ne (diffAlgebra_pow_ne_zero hy_ne r),
        natDegree_C, zero_add, natDegree_pow_diffAlgebra hy_ne r]
    rw [← hdeg_prod, ← leadingCoeff_def]
    exact leadingCoeff_eq_zero.not.mpr hprod_ne
  have hcoeff_X :
      coeff (X : DiffAlgebra p lam') (r * m) = coeff (C (coeff q r) * y ^ r) (r * m) := by
    rw [hq_exp, finsetSum_coeff]
    refine Finset.sum_eq_single r (fun i hi hir ↦ ?_) (fun hnot ↦ absurd hr_mem hnot)
    have hi_le : i ≤ r := le_natDegree_of_ne_zero
      (by simpa only [coeff_def] using Finsupp.mem_support_iff.mp hi)
    have hi_lt : i < r := lt_of_le_of_ne hi_le hir
    have hterm_deg : (C (coeff q i) * y ^ i).natDegree < r * m := by
      calc
        (C (coeff q i) * y ^ i).natDegree ≤ (C (coeff q i)).natDegree + (y ^ i).natDegree :=
          natDegree_mul_le _ _
        _ = i * m := by rw [natDegree_C, zero_add, natDegree_pow_diffAlgebra hy_ne i]
        _ < r * m := Nat.mul_lt_mul_of_pos_right hi_lt hy_pos
    exact coeff_eq_zero_of_natDegree_lt hterm_deg
  have hrm_le : r * m ≤ 1 := by
    have := le_natDegree_of_ne_zero (hcoeff_X.symm ▸ hlead_ne)
    simpa using this
  have hrm_ge : 1 ≤ r * m := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hq_pos.ne' hy_pos.ne')
  have hrm_eq : r * m = 1 := le_antisymm hrm_le hrm_ge
  exact Nat.eq_one_of_mul_eq_one_left hrm_eq

/-- If $R_\lambda$ and $R_{\lambda'}$ are isomorphic as `baseField p`-algebras, then $\lambda$ and
$\lambda'$ agree at all sufficiently large indices. -/
theorem eventually_eq_of_algEquiv {p : ℕ} [Fact p.Prime] {lam lam' : ℕ → ZMod p}
    (h : Nonempty (DiffAlgebra p lam ≃ₐ[baseField p] DiffAlgebra p lam')) :
    ∃ N : ℕ, ∀ k ≥ N, lam k = lam' k := by
  obtain ⟨φ⟩ := h
  have hdeg : (φ X).natDegree = 1 := natDegree_algEquiv_X φ
  let c₀ : FracField p := coeff (φ X) 0
  let c₁ : FracField p := coeff (φ X) 1
  have hφX : φ X = C c₀ + C c₁ * X := by
    ext n
    match n with
    | 0 => simp [c₀]
    | 1 => simp [c₁, X_eq_monomial]
    | n + 2 =>
      rw [coeff_add, coeff_C, coeff_C_mul, coeff_X]
      simp [coeff_eq_zero_of_natDegree_lt (by omega : (φ X).natDegree < n + 2)]
  have hcomm_eq : ∀ k : ℕ,
      var p (k + 1) + algebraMap (ZMod p) (FracField p) (lam k) * var p 0 =
        c₁ * (var p (k + 1) + algebraMap (ZMod p) (FracField p) (lam' k) * var p 0) := by
    intro k
    have h1 : φ X * C (var p k) - C (var p k) * φ X =
        C (var p (k + 1) + algebraMap (ZMod p) (FracField p) (lam k) * var p 0) := by
      have hcomm := congrArg φ
        (X_mul_C_sub_C_mul_X_id (sigmaDeriv p lam) (var p k))
      simpa only [map_sub, map_mul, algEquiv_C_eq, sigmaDeriv_apply, fracDeriv_var] using hcomm
    have h2 : φ X * C (var p k) - C (var p k) * φ X =
        C (c₁ * (var p (k + 1) + algebraMap (ZMod p) (FracField p) (lam' k) * var p 0)) := by
      have hcomm0 : (C c₀ : DiffAlgebra p lam') * C (var p k) = C (var p k) * C c₀ := by
        rw [← C_mul, ← C_mul, mul_comm]
      have hcomm1 : (C (var p k) : DiffAlgebra p lam') * C c₁ = C c₁ * C (var p k) := by
        rw [← C_mul, ← C_mul, mul_comm]
      calc
        φ X * C (var p k) - C (var p k) * φ X
            = (C c₀ * C (var p k) + C c₁ * X * C (var p k)) -
                (C (var p k) * C c₀ + C (var p k) * C c₁ * X) := by
              rw [hφX, add_mul, mul_add, mul_assoc (C (var p k))]
        _ = C c₁ * (X * C (var p k) - C (var p k) * X) := by
              rw [hcomm0, hcomm1]
              noncomm_ring
        _ = C (c₁ * (var p (k + 1) + algebraMap (ZMod p) (FracField p) (lam' k) * var p 0)) := by
              rw [X_mul_C_sub_C_mul_X_id, sigmaDeriv_apply, fracDeriv_var, ← C_mul]
    exact C_injective (h1.symm.trans h2)
  obtain ⟨a, b, hb_mem, hc₁⟩ := IsFractionRing.div_surjective (A := MvPolynomial ℕ (ZMod p)) c₁
  have hb : b ≠ 0 := nonZeroDivisors.ne_zero hb_mem
  classical
  refine ⟨(a.vars ∪ b.vars).sup (fun n ↦ n), fun k hk ↦ ?_⟩
  have ha_not : k + 1 ∉ a.vars := fun hmem ↦ by
    have hle : k + 1 ≤ (a.vars ∪ b.vars).sup (fun n ↦ n) :=
      Finset.le_sup (f := fun n : ℕ ↦ n) (Finset.mem_union_left b.vars hmem)
    omega
  have hb_not : k + 1 ∉ b.vars := fun hmem ↦ by
    have hle : k + 1 ≤ (a.vars ∪ b.vars).sup (fun n ↦ n) :=
      Finset.le_sup (f := fun n : ℕ ↦ n) (Finset.mem_union_right a.vars hmem)
    omega
  have hb_frac_ne : algebraMap (MvPolynomial ℕ (ZMod p)) (FracField p) b ≠ 0 := fun h0 ↦
    hb (IsFractionRing.injective (MvPolynomial ℕ (ZMod p)) (FracField p)
      (h0.trans (map_zero _).symm))
  have hmul_frac :
      algebraMap (MvPolynomial ℕ (ZMod p)) (FracField p)
        (b * (MvPolynomial.X (k + 1) + MvPolynomial.C (lam k) * MvPolynomial.X 0)) =
      algebraMap (MvPolynomial ℕ (ZMod p)) (FracField p)
        (a * (MvPolynomial.X (k + 1) + MvPolynomial.C (lam' k) * MvPolynomial.X 0)) := by
    have hk' := congrArg (algebraMap (MvPolynomial ℕ (ZMod p)) (FracField p) b * ·) (hcomm_eq k)
    rw [← hc₁, ← mul_assoc, mul_div_cancel₀ _ hb_frac_ne] at hk'
    simpa only [map_mul, map_add, ← var_def, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply (ZMod p) (MvPolynomial ℕ (ZMod p)) (FracField p)] using hk'
  have hpoly :
      b * (MvPolynomial.X (k + 1) + MvPolynomial.C (lam k) * MvPolynomial.X 0) =
      a * (MvPolynomial.X (k + 1) + MvPolynomial.C (lam' k) * MvPolynomial.X 0) :=
    IsFractionRing.injective (MvPolynomial ℕ (ZMod p)) (FracField p) hmul_frac
  have hab : b = a := by
    have hpd := congrArg (MvPolynomial.pderiv (k + 1)) hpoly
    simp only [MvPolynomial.pderiv_mul, map_add, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_of_ne (Nat.succ_ne_zero k).symm,
      MvPolynomial.pderiv_eq_zero_of_notMem_vars ha_not,
      MvPolynomial.pderiv_eq_zero_of_notMem_vars hb_not,
      mul_zero, add_zero, zero_mul, zero_add, mul_one] at hpd
    exact hpd
  rw [← hab] at hpoly
  have hlin := mul_left_cancel₀ hb hpoly
  have hterm := add_left_cancel hlin
  have hC := mul_right_cancel₀ (MvPolynomial.X_ne_zero (R := ZMod p) 0) hterm
  exact MvPolynomial.C_injective _ _ hC

end Papers.arxiv_2211_00935

end
