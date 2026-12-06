module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tugba Pakel, Tugce Pekacar Calci, Sait
   Halicioglu, Abdullah Harmanci, Burcu Ungor, "The Natural partial order on modules",
   arXiv:2210.00456, https://arxiv.org/abs/2210.00456. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.RingTheory.SimpleModule.Isotypic
public import Papers.arxiv_2210_00456.SemigroupAndRingOrders
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Basic Properties of the Mitsch Partial Order on Modules

Formalization of the basic theory of the Mitsch natural partial order on right $R$-modules $M$
and rings $R$ (Section 2 of *The Natural partial order on modules*, `arXiv:2210.00456`), proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_00456.mitschLE_refl`,
  `Papers.arxiv_2210_00456.mitschLE_antisymm`,
  `Papers.arxiv_2210_00456.mitschLE_trans`,
  `Papers.arxiv_2210_00456.mitschLE_isPartialOrder`,
  `Papers.arxiv_2210_00456.mitschPartialOrder`,
  `Papers.arxiv_2210_00456.LinearEquiv.mitschLE_iff`: partial-order structure of `mitschLE`
  on any right $R$-module $M$ and invariance under right $R$-module isomorphisms.
- `Papers.arxiv_2210_00456.nlidenklikler_two`,
  `Papers.arxiv_2210_00456.nlidenklikler_three`,
  `Papers.arxiv_2210_00456.nlidenklikler_four`,
  `Papers.arxiv_2210_00456.nlidenklikler_tfae`,
  `Papers.arxiv_2210_00456.nlidenklikler_forall_tfae`,
  `Papers.arxiv_2210_00456.ring_nlidenklikler_two`,
  `Papers.arxiv_2210_00456.ring_nlidenklikler_three`,
  `Papers.arxiv_2210_00456.ring_nlidenklikler_four`,
  `Papers.arxiv_2210_00456.ring_nlidenklikler_tfae`,
  `Papers.arxiv_2210_00456.ring_nlidenklikler_forall_tfae`: positive-power characterizations of
  the Mitsch order on modules and rings.
- `Papers.arxiv_2210_00456.leftAnnihilator_anti_of_mitschLE`,
  `Papers.arxiv_2210_00456.rightAnnihilator_anti_of_mitschLE`,
  `Papers.arxiv_2210_00456.mitschann`: annihilator antitonicity and cyclic-submodule
  monotonicity under `mitschLE`, together with the $2 \times 2$ integer matrix counterexample
  (`mitschannExM₁`, `mitschannExM₂`, `mitschannExA`, `mitschannEx_inclusions`,
  `mitschannEx_not_mitschLE`, `exists_mitschann_converse_fails`) showing the converse fails.
- `Papers.arxiv_2210_00456.mitschLE_coe_of_isCompl`,
  `Papers.arxiv_2210_00456.mitschLE_coe_of_isComplemented`,
  `Papers.arxiv_2210_00456.mitschLE_subtype_of_isFullyInvariant`,
  `Papers.arxiv_2210_00456.mitschLE_quotient_mk`,
  `Papers.arxiv_2210_00456.ringMitschLE_map`,
  `Papers.arxiv_2210_00456.rightSubmoduleOfTwoSidedIdeal`,
  `Papers.arxiv_2210_00456.isFullyInvariant_rightSubmodule_iff`,
  `Papers.arxiv_2210_00456.ringMitschLE_twoSidedQuotient_mk`: extension and restriction of
  the Mitsch order along direct summands and fully invariant submodules, preservation under
  multiplicative homomorphisms, and descent to quotient modules and quotient rings by two-sided
  ideals.

## Source correspondence

- `main.tex`:
  - Section 2 (`Theorem 2.4`, `lines 213-231`): `mitschLE_refl`, `mitschLE_antisymm`,
    `mitschLE_trans`, `mitschLE_isPartialOrder`, `mitschPartialOrder`,
    `LinearEquiv.mitschLE_iff`.
  - Section 2 (`Theorem 2.5`, `lines 238-258`): `nlidenklikler_two`,
    `nlidenklikler_three`, `nlidenklikler_four`, `nlidenklikler_tfae`,
    `nlidenklikler_forall_tfae`.
  - Section 2 (`Corollary 2.6`, `lines 264-276`): `ring_nlidenklikler_two`,
    `ring_nlidenklikler_three`, `ring_nlidenklikler_four`, `ring_nlidenklikler_tfae`,
    `ring_nlidenklikler_forall_tfae`.
  - Section 2 (`Proposition 2.7`, `lines 280-293`): `leftAnnihilator_anti_of_mitschLE`,
    `rightAnnihilator_anti_of_mitschLE`, `mitschann`.
  - Section 2 (`Example 2.8`, `lines 298-317`): `mitschannExM₁`, `mitschannExM₂`, `mitschannExA`,
    `mitschannEx_inclusions`, `mitschannEx_not_mitschLE`, `exists_mitschann_converse_fails`.
  - Section 2 (`Proposition 2.9`, `lines 327-343`): `mitschLE_coe_of_isCompl`,
    `mitschLE_coe_of_isComplemented`, `mitschLE_subtype_of_isFullyInvariant`.
  - Section 2 (`Proposition 2.10`, `lines 350-369`): `mitschLE_quotient_mk`.
  - Section 2 (`Corollary 2.11`, `lines 371-374`): `ringMitschLE_map`,
    `rightSubmoduleOfTwoSidedIdeal`, `isFullyInvariant_rightSubmodule_iff`,
    `isFullyInvariant_rightSubmoduleOfTwoSidedIdeal`, `ringMitschLE_twoSidedQuotient_mk`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2210_00456

section ModuleMitschPartialOrder

section Elements

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

/-- Reflexivity of the Mitsch order `mitschLE` on any right $R$-module $M$. -/
@[refl]
theorem mitschLE_refl (m : M) : mitschLE R m m := by
  rw [mitschLE_iff]
  refine ⟨1, 1, ?_, rfl, rfl⟩
  simp

/-- Antisymmetry of the Mitsch order `mitschLE` on any right $R$-module $M$. -/
theorem mitschLE_antisymm {m₁ m₂ : M}
    (h₁ : mitschLE R m₁ m₂) (h₂ : mitschLE R m₂ m₁) : m₁ = m₂ := by
  rw [mitschLE_iff] at h₁ h₂
  obtain ⟨_, a, hm₂a, _, _⟩ := h₁
  obtain ⟨g, _, _, hm₁g, hm₂g⟩ := h₂
  calc
    m₁ = MulOpposite.op a • m₂ := hm₂a
    _ = MulOpposite.op a • g m₂ := by rw [← hm₂g]
    _ = g (MulOpposite.op a • m₂) := (map_smul g (MulOpposite.op a) m₂).symm
    _ = g m₁ := by rw [← hm₂a]
    _ = m₂ := hm₁g.symm

/-- Transitivity of the Mitsch order `mitschLE` on any right $R$-module $M$. -/
theorem mitschLE_trans {m₁ m₂ m₃ : M}
    (h₁ : mitschLE R m₁ m₂) (h₂ : mitschLE R m₂ m₃) : mitschLE R m₁ m₃ := by
  rw [mitschLE_iff] at h₁ h₂ ⊢
  obtain ⟨f, a, hm₂a, hm₂f, hm₁f⟩ := h₁
  obtain ⟨g, b, hm₃b, hm₃g, hm₂g⟩ := h₂
  refine ⟨f * g, b * a, ?_, ?_, ?_⟩
  · calc
      m₁ = MulOpposite.op a • m₂ := hm₂a
      _ = MulOpposite.op a • (MulOpposite.op b • m₃) := by rw [hm₃b]
      _ = MulOpposite.op (b * a) • m₃ := by rw [MulOpposite.op_mul, mul_smul]
  · calc
      m₁ = f m₂ := hm₂f
      _ = f (g m₃) := by rw [hm₃g]
      _ = (f * g) m₃ := rfl
  · calc
      m₁ = f m₁ := hm₁f
      _ = f (MulOpposite.op a • m₂) := by rw [hm₂a]
      _ = f (MulOpposite.op a • g m₂) := by rw [← hm₂g]
      _ = f (g (MulOpposite.op a • m₂)) := by rw [map_smul g (MulOpposite.op a) m₂]
      _ = (f * g) m₁ := by rw [← hm₂a]; rfl

end Elements

/-- The Mitsch order `mitschLE` is a partial order on any right $R$-module $M$. -/
theorem mitschLE_isPartialOrder (R M : Type*) [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] :
    IsPartialOrder M (mitschLE R) where
  refl := mitschLE_refl
  trans _ _ _ := mitschLE_trans
  antisymm _ _ := mitschLE_antisymm

/-- Explicit `PartialOrder` structure on a right $R$-module $M$ given by `mitschLE R`. -/
@[expose, instance_reducible]
def mitschPartialOrder (R M : Type*) [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M] :
    PartialOrder M where
  le := mitschLE R
  le_refl := mitschLE_refl
  le_trans _ _ _ := mitschLE_trans
  le_antisymm _ _ := mitschLE_antisymm

private lemma mitschLE_map_linearEquiv {R M N : Type*} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
    [AddCommGroup N] [Module Rᵐᵒᵖ N] (e : M ≃ₗ[Rᵐᵒᵖ] N) {m₁ m₂ : M}
    (h : mitschLE R m₁ m₂) : mitschLE R (e m₁) (e m₂) := by
  rw [mitschLE_iff] at h ⊢
  obtain ⟨f, a, hm₂a, hm₂f, hm₁f⟩ := h
  refine ⟨e.toLinearMap ∘ₗ f ∘ₗ e.symm.toLinearMap, a, ?_, ?_, ?_⟩
  · rw [hm₂a, map_smul]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, ← hm₂f]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, ← hm₁f]

/-- Right $R$-module isomorphisms preserve and reflect `mitschLE`. -/
theorem LinearEquiv.mitschLE_iff {R M N : Type*} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
    [AddCommGroup N] [Module Rᵐᵒᵖ N] (e : M ≃ₗ[Rᵐᵒᵖ] N) {m₁ m₂ : M} :
    mitschLE R m₁ m₂ ↔ mitschLE R (e m₁) (e m₂) :=
  ⟨mitschLE_map_linearEquiv e, fun h ↦ by
    simpa using mitschLE_map_linearEquiv e.symm h⟩

end ModuleMitschPartialOrder

section PowerEquivalences

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

/-- Positive-power equivalences for `mitschLE` on a right $R$-module $M$: $m_1 \le_M m_2$ holds
if and only if there exist $f \in \mathrm{End}_R(M)$ and $a \in R$ satisfying the power identities
for all $n > 0$. -/
theorem nlidenklikler_tfae (m₁ m₂ : M) :
    [mitschLE R m₁ m₂,
      ∃ (f : Module.End Rᵐᵒᵖ M) (a : R), ∀ n : ℕ, 0 < n →
        m₁ = MulOpposite.op (a ^ n) • m₂ ∧ m₁ = (f ^ n) m₂ ∧ m₁ = (f ^ n) m₁,
      ∃ (f : Module.End Rᵐᵒᵖ M) (a : R), ∀ n : ℕ, 0 < n →
        m₁ = MulOpposite.op (a ^ n) • m₂ ∧ m₁ = (f ^ n) m₂ ∧ m₁ = MulOpposite.op (a ^ n) • m₁,
      ∃ (f : Module.End Rᵐᵒᵖ M) (a : R), ∀ n : ℕ, 0 < n →
        m₁ = MulOpposite.op (a ^ n) • m₂ ∧ m₁ = (f ^ n) m₂ ∧
          m₁ = (f ^ n) m₁ ∧ m₁ = MulOpposite.op (a ^ n) • m₁].TFAE := by
  tfae_have 1 → 4 := by
    intro h
    obtain ⟨f, a, hm₂a, hm₂f, hm₁f, hm₁a⟩ := mitschLE_iff_both.mp h
    refine ⟨f, a, ?_⟩
    have hsucc : ∀ k : ℕ,
        m₁ = MulOpposite.op (a ^ (k + 1)) • m₂ ∧ m₁ = (f ^ (k + 1)) m₂ ∧
          m₁ = (f ^ (k + 1)) m₁ ∧ m₁ = MulOpposite.op (a ^ (k + 1)) • m₁ := by
      intro k
      induction k with
      | zero => simpa only [zero_add, pow_one] using ⟨hm₂a, hm₂f, hm₁f, hm₁a⟩
      | succ k ih =>
        obtain ⟨ih₁, ih₂, ih₃, ih₄⟩ := ih
        refine ⟨?_, ?_, ?_, ?_⟩
        · calc
            m₁ = MulOpposite.op a • m₁ := hm₁a
            _ = MulOpposite.op a • (MulOpposite.op (a ^ (k + 1)) • m₂) := by rw [← ih₁]
            _ = MulOpposite.op (a ^ (k + 2)) • m₂ := by
              rw [← mul_smul, ← MulOpposite.op_mul, ← pow_succ a (k + 1)]
        · calc
            m₁ = f m₁ := hm₁f
            _ = f ((f ^ (k + 1)) m₂) := by rw [← ih₂]
            _ = (f ^ (k + 2)) m₂ := by rw [← _root_.mul_apply_eq_comp, ← pow_succ' f (k + 1)]
        · calc
            m₁ = f m₁ := hm₁f
            _ = f ((f ^ (k + 1)) m₁) := by rw [← ih₃]
            _ = (f ^ (k + 2)) m₁ := by rw [← _root_.mul_apply_eq_comp, ← pow_succ' f (k + 1)]
        · calc
            m₁ = MulOpposite.op a • m₁ := hm₁a
            _ = MulOpposite.op a • (MulOpposite.op (a ^ (k + 1)) • m₁) := by rw [← ih₄]
            _ = MulOpposite.op (a ^ (k + 2)) • m₁ := by
              rw [← mul_smul, ← MulOpposite.op_mul, ← pow_succ a (k + 1)]
    intro n hn
    cases n with
    | zero => exact absurd hn (lt_irrefl 0)
    | succ k => exact hsucc k
  tfae_have 4 → 2 := by
    rintro ⟨f, a, h⟩
    exact ⟨f, a, fun n hn ↦ let ⟨h1, h2, h3, _⟩ := h n hn; ⟨h1, h2, h3⟩⟩
  tfae_have 4 → 3 := by
    rintro ⟨f, a, h⟩
    exact ⟨f, a, fun n hn ↦ let ⟨h1, h2, _, h4⟩ := h n hn; ⟨h1, h2, h4⟩⟩
  tfae_have 2 → 1 := by
    rintro ⟨f, a, h⟩
    obtain ⟨h1, h2, h3⟩ := h 1 one_pos
    simp only [pow_one] at h1 h2 h3
    rw [mitschLE_iff]
    exact ⟨f, a, h1, h2, h3⟩
  tfae_have 3 → 1 := by
    rintro ⟨f, a, h⟩
    obtain ⟨h1, h2, h4⟩ := h 1 one_pos
    simp only [pow_one] at h1 h2 h4
    rw [mitschLE_iff_mul_right]
    exact ⟨f, a, h1, h2, h4⟩
  tfae_finish

/-- Positive-power characterization of `mitschLE` via left endomorphism stability
$m_1 = f^n(m_1)$ for all $n > 0$. -/
theorem nlidenklikler_two {m₁ m₂ : M} :
    mitschLE R m₁ m₂ ↔
      ∃ (f : Module.End Rᵐᵒᵖ M) (a : R), ∀ n : ℕ, 0 < n →
        m₁ = MulOpposite.op (a ^ n) • m₂ ∧ m₁ = (f ^ n) m₂ ∧ m₁ = (f ^ n) m₁ :=
  (nlidenklikler_tfae m₁ m₂).out 1 2

/-- Positive-power characterization of `mitschLE` via right scalar stability
$m_1 = m_1 \cdot a^n$ for all $n > 0$. -/
theorem nlidenklikler_three {m₁ m₂ : M} :
    mitschLE R m₁ m₂ ↔
      ∃ (f : Module.End Rᵐᵒᵖ M) (a : R), ∀ n : ℕ, 0 < n →
        m₁ = MulOpposite.op (a ^ n) • m₂ ∧ m₁ = (f ^ n) m₂ ∧ m₁ = MulOpposite.op (a ^ n) • m₁ :=
  (nlidenklikler_tfae m₁ m₂).out 1 3

/-- Positive-power characterization of `mitschLE` combining both $m_1 = f^n(m_1)$ and
$m_1 = m_1 \cdot a^n$ for all $n > 0$. -/
theorem nlidenklikler_four {m₁ m₂ : M} :
    mitschLE R m₁ m₂ ↔
      ∃ (f : Module.End Rᵐᵒᵖ M) (a : R), ∀ n : ℕ, 0 < n →
        m₁ = MulOpposite.op (a ^ n) • m₂ ∧ m₁ = (f ^ n) m₂ ∧
          m₁ = (f ^ n) m₁ ∧ m₁ = MulOpposite.op (a ^ n) • m₁ :=
  (nlidenklikler_tfae m₁ m₂).out 1 4

/-- Outer-quantifier positive-power equivalences for `mitschLE` on a right $R$-module $M$:
$m_1 \le_M m_2$ holds if and only if for every $n > 0$ there exist $f \in \mathrm{End}_R(M)$
and $a \in R$ satisfying the power identities. -/
theorem nlidenklikler_forall_tfae (m₁ m₂ : M) :
    [mitschLE R m₁ m₂,
      ∀ n : ℕ, 0 < n → ∃ (f : Module.End Rᵐᵒᵖ M) (a : R),
        m₁ = MulOpposite.op (a ^ n) • m₂ ∧ m₁ = (f ^ n) m₂ ∧ m₁ = (f ^ n) m₁,
      ∀ n : ℕ, 0 < n → ∃ (f : Module.End Rᵐᵒᵖ M) (a : R),
        m₁ = MulOpposite.op (a ^ n) • m₂ ∧ m₁ = (f ^ n) m₂ ∧ m₁ = MulOpposite.op (a ^ n) • m₁,
      ∀ n : ℕ, 0 < n → ∃ (f : Module.End Rᵐᵒᵖ M) (a : R),
        m₁ = MulOpposite.op (a ^ n) • m₂ ∧ m₁ = (f ^ n) m₂ ∧
          m₁ = (f ^ n) m₁ ∧ m₁ = MulOpposite.op (a ^ n) • m₁].TFAE := by
  tfae_have 1 → 4 := by
    intro hm n hn
    obtain ⟨f, a, h⟩ := ((nlidenklikler_tfae m₁ m₂).out 1 4).mp hm
    exact ⟨f, a, h n hn⟩
  tfae_have 4 → 2 := by
    intro h n hn
    obtain ⟨f, a, h1, h2, h3, _⟩ := h n hn
    exact ⟨f, a, h1, h2, h3⟩
  tfae_have 4 → 3 := by
    intro h n hn
    obtain ⟨f, a, h1, h2, _, h4⟩ := h n hn
    exact ⟨f, a, h1, h2, h4⟩
  tfae_have 2 → 1 := by
    intro h
    obtain ⟨f, a, h1, h2, h3⟩ := h 1 one_pos
    simp only [pow_one] at h1 h2 h3
    rw [mitschLE_iff]
    exact ⟨f, a, h1, h2, h3⟩
  tfae_have 3 → 1 := by
    intro h
    obtain ⟨f, a, h1, h2, h4⟩ := h 1 one_pos
    simp only [pow_one] at h1 h2 h4
    rw [mitschLE_iff_mul_right]
    exact ⟨f, a, h1, h2, h4⟩
  tfae_finish

/-- Positive-power equivalences for `ringMitschLE` on a ring $R$: $a \le_M b$ holds if and only
if there exist $x, y \in R$ satisfying the power identities $a = b x^n = y^n b$ and the
corresponding $a$-stability identities for all $n > 0$. -/
theorem ring_nlidenklikler_tfae (a b : R) :
    [ringMitschLE a b,
      ∃ x y : R, ∀ n : ℕ, 0 < n → a = b * x ^ n ∧ a = y ^ n * b ∧ a = y ^ n * a,
      ∃ x y : R, ∀ n : ℕ, 0 < n → a = b * x ^ n ∧ a = y ^ n * b ∧ a = a * x ^ n,
      ∃ x y : R, ∀ n : ℕ, 0 < n →
        a = b * x ^ n ∧ a = y ^ n * b ∧ a = y ^ n * a ∧ a = a * x ^ n].TFAE := by
  tfae_have 1 → 4 := by
    intro hab
    obtain ⟨f, x, h⟩ := nlidenklikler_four.mp (mitschLE_self_iff_ringMitschLE.mpr hab)
    refine ⟨x, endOpSelfRingEquiv R f, fun n hn ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := h n hn
    rw [end_apply_self, map_pow] at h2 h3
    exact ⟨h1, h2, h3, h4⟩
  tfae_have 4 → 2 := by
    rintro ⟨x, y, h⟩
    exact ⟨x, y, fun n hn ↦ let ⟨h1, h2, h3, _⟩ := h n hn; ⟨h1, h2, h3⟩⟩
  tfae_have 4 → 3 := by
    rintro ⟨x, y, h⟩
    exact ⟨x, y, fun n hn ↦ let ⟨h1, h2, _, h4⟩ := h n hn; ⟨h1, h2, h4⟩⟩
  tfae_have 2 → 1 := by
    rintro ⟨x, y, h⟩
    obtain ⟨h1, h2, h3⟩ := h 1 one_pos
    simp only [pow_one] at h1 h2 h3
    rw [ringMitschLE_iff]
    exact ⟨y, x, h2, h1, h3⟩
  tfae_have 3 → 1 := by
    rintro ⟨x, y, h⟩
    obtain ⟨h1, h2, h4⟩ := h 1 one_pos
    simp only [pow_one] at h1 h2 h4
    rw [ringMitschLE_iff_mul_right]
    refine ⟨y, x, h2, h1, ?_, h4⟩
    calc
      a = a * x := h4
      _ = (y * b) * x := by rw [h2]
      _ = y * (b * x) := mul_assoc _ _ _
      _ = y * a := by rw [← h1]
  tfae_finish

/-- Positive-power characterization of `ringMitschLE` via $a = y^n a$ for all $n > 0$. -/
theorem ring_nlidenklikler_two {a b : R} :
    ringMitschLE a b ↔
      ∃ x y : R, ∀ n : ℕ, 0 < n → a = b * x ^ n ∧ a = y ^ n * b ∧ a = y ^ n * a :=
  (ring_nlidenklikler_tfae a b).out 1 2

/-- Positive-power characterization of `ringMitschLE` via $a = a x^n$ for all $n > 0$. -/
theorem ring_nlidenklikler_three {a b : R} :
    ringMitschLE a b ↔
      ∃ x y : R, ∀ n : ℕ, 0 < n → a = b * x ^ n ∧ a = y ^ n * b ∧ a = a * x ^ n :=
  (ring_nlidenklikler_tfae a b).out 1 3

/-- Positive-power characterization of `ringMitschLE` combining $a = y^n a$ and $a = a x^n$
for all $n > 0$. -/
theorem ring_nlidenklikler_four {a b : R} :
    ringMitschLE a b ↔
      ∃ x y : R, ∀ n : ℕ, 0 < n →
        a = b * x ^ n ∧ a = y ^ n * b ∧ a = y ^ n * a ∧ a = a * x ^ n :=
  (ring_nlidenklikler_tfae a b).out 1 4

/-- Outer-quantifier positive-power equivalences for `ringMitschLE` on a ring $R$:
$a \le_M b$ holds if and only if for every $n > 0$ there exist $x, y \in R$ satisfying the
power identities $a = b x^n = y^n b$ and the corresponding $a$-stability identities. -/
theorem ring_nlidenklikler_forall_tfae (a b : R) :
    [ringMitschLE a b,
      ∀ n : ℕ, 0 < n → ∃ x y : R, a = b * x ^ n ∧ a = y ^ n * b ∧ a = y ^ n * a,
      ∀ n : ℕ, 0 < n → ∃ x y : R, a = b * x ^ n ∧ a = y ^ n * b ∧ a = a * x ^ n,
      ∀ n : ℕ, 0 < n → ∃ x y : R,
        a = b * x ^ n ∧ a = y ^ n * b ∧ a = y ^ n * a ∧ a = a * x ^ n].TFAE := by
  tfae_have 1 → 4 := by
    intro hab n hn
    obtain ⟨x, y, h⟩ := ((ring_nlidenklikler_tfae a b).out 1 4).mp hab
    exact ⟨x, y, h n hn⟩
  tfae_have 4 → 2 := by
    intro h n hn
    obtain ⟨x, y, h1, h2, h3, _⟩ := h n hn
    exact ⟨x, y, h1, h2, h3⟩
  tfae_have 4 → 3 := by
    intro h n hn
    obtain ⟨x, y, h1, h2, _, h4⟩ := h n hn
    exact ⟨x, y, h1, h2, h4⟩
  tfae_have 2 → 1 := by
    intro h
    obtain ⟨x, y, h1, h2, h3⟩ := h 1 one_pos
    simp only [pow_one] at h1 h2 h3
    rw [ringMitschLE_iff]
    exact ⟨y, x, h2, h1, h3⟩
  tfae_have 3 → 1 := by
    intro h
    obtain ⟨x, y, h1, h2, h4⟩ := h 1 one_pos
    simp only [pow_one] at h1 h2 h4
    rw [ringMitschLE_iff_mul_right]
    refine ⟨y, x, h2, h1, ?_, h4⟩
    calc
      a = a * x := h4
      _ = (y * b) * x := by rw [h2]
      _ = y * (b * x) := mul_assoc _ _ _
      _ = y * a := by rw [← h1]
  tfae_finish

end PowerEquivalences

section AnnihilatorAndSpan

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

private lemma leftAnnihilator_anti_of_mul_right {m₁ m₂ : M} {a : R}
    (ha : m₁ = MulOpposite.op a • m₂) :
    leftAnnihilator R m₂ ≤ leftAnnihilator R m₁ := by
  intro g hg
  rw [mem_leftAnnihilator_iff] at hg ⊢
  rw [ha, map_smul, hg, smul_zero]

private lemma rightAnnihilator_anti_of_end_apply {m₁ m₂ : M} {f : Module.End Rᵐᵒᵖ M}
    (hf : m₁ = f m₂) :
    rightAnnihilator R m₂ ≤ rightAnnihilator R m₁ := by
  intro r hr
  rw [mem_rightAnnihilator_iff] at hr ⊢
  rw [hf, ← map_smul, hr, map_zero]

/-- If $m_1 \le_M m_2$, then the left annihilator in $S = \mathrm{End}_R(M)$ satisfies
$l_S(m_2) \subseteq l_S(m_1)$. -/
theorem leftAnnihilator_anti_of_mitschLE {m₁ m₂ : M} (h : mitschLE R m₁ m₂) :
    leftAnnihilator R m₂ ≤ leftAnnihilator R m₁ := by
  rw [mitschLE_iff] at h
  obtain ⟨_, _, hm₂a, _, _⟩ := h
  exact leftAnnihilator_anti_of_mul_right hm₂a

/-- If $m_1 \le_M m_2$, then the right annihilator in $R$ satisfies
$r_R(m_2) \subseteq r_R(m_1)$. -/
theorem rightAnnihilator_anti_of_mitschLE {m₁ m₂ : M} (h : mitschLE R m₁ m₂) :
    rightAnnihilator R m₂ ≤ rightAnnihilator R m₁ := by
  rw [mitschLE_iff] at h
  obtain ⟨_, _, _, hm₂f, _⟩ := h
  exact rightAnnihilator_anti_of_end_apply hm₂f

/-- Bundled monotonicity and annihilator antitonicity consequences of $m_1 \le_M m_2$:
$l_S(m_2) \subseteq l_S(m_1)$, $r_R(m_2) \subseteq r_R(m_1)$, $m_1 R \subseteq m_2 R$, and
$S m_1 \subseteq S m_2$. -/
theorem mitschann {m₁ m₂ : M} (h : mitschLE R m₁ m₂) :
    leftAnnihilator R m₂ ≤ leftAnnihilator R m₁ ∧
      rightAnnihilator R m₂ ≤ rightAnnihilator R m₁ ∧
      Submodule.span Rᵐᵒᵖ ({m₁} : Set M) ≤ Submodule.span Rᵐᵒᵖ ({m₂} : Set M) ∧
      Submodule.span (Module.End Rᵐᵒᵖ M) ({m₁} : Set M) ≤
        Submodule.span (Module.End Rᵐᵒᵖ M) ({m₂} : Set M) :=
  ⟨leftAnnihilator_anti_of_mitschLE h, rightAnnihilator_anti_of_mitschLE h,
    span_right_le_of_mitschLE h, span_end_le_of_mitschLE h⟩

/-- The scalar matrix $\begin{pmatrix} 3 & 0 \\ 0 & 3 \end{pmatrix} \in M_2(\mathbb{Z})$ in the
counterexample showing the converse of annihilator/span inclusion fails for `mitschLE`. -/
@[expose]
def mitschannExM₁ : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of (fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 3
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => 3)

/-- The matrix $\begin{pmatrix} -1 & 2 \\ 2 & -1 \end{pmatrix} \in M_2(\mathbb{Z})$ in the
counterexample showing the converse of annihilator/span inclusion fails for `mitschLE`. -/
@[expose]
def mitschannExM₂ : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of (fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => -1
    | 0, 1 => 2
    | 1, 0 => 2
    | 1, 1 => -1)

/-- The matrix $\begin{pmatrix} 1 & 2 \\ 2 & 1 \end{pmatrix} \in M_2(\mathbb{Z})$ witnessing
$m_1 = m_2 a = a m_2$ in the counterexample. -/
@[expose]
def mitschannExA : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of (fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => 2
    | 1, 0 => 2
    | 1, 1 => 1)

private lemma mitschannEx_mul_right_aux :
    mitschannExM₂ * mitschannExA = mitschannExM₁ := by
  obtain ⟨h00, h01, h10, h11⟩ := Matrix.two_mul_expl mitschannExM₂ mitschannExA
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00.trans rfl
  · exact h01.trans rfl
  · exact h10.trans rfl
  · exact h11.trans rfl

private lemma mitschannEx_mul_left_aux :
    mitschannExA * mitschannExM₂ = mitschannExM₁ := by
  obtain ⟨h00, h01, h10, h11⟩ := Matrix.two_mul_expl mitschannExA mitschannExM₂
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00.trans rfl
  · exact h01.trans rfl
  · exact h10.trans rfl
  · exact h11.trans rfl

/-- In the $M_2(\mathbb{Z})$ counterexample, $m_1 = m_2 a$. -/
theorem mitschannEx_mul_right : mitschannExM₂ * mitschannExA = mitschannExM₁ :=
  mitschannEx_mul_right_aux

/-- In the $M_2(\mathbb{Z})$ counterexample, $m_1 = a m_2$. -/
theorem mitschannEx_mul_left : mitschannExA * mitschannExM₂ = mitschannExM₁ :=
  mitschannEx_mul_left_aux

/-- Left annihilator inclusion $l_S(m_2) \subseteq l_S(m_1)$ for the $M_2(\mathbb{Z})$
counterexample. -/
theorem mitschannEx_leftAnnihilator_le :
    leftAnnihilator (Matrix (Fin 2) (Fin 2) ℤ) mitschannExM₂ ≤
      leftAnnihilator (Matrix (Fin 2) (Fin 2) ℤ) mitschannExM₁ :=
  leftAnnihilator_anti_of_mul_right (a := mitschannExA) mitschannEx_mul_right.symm

/-- Right annihilator inclusion $r_R(m_2) \subseteq r_R(m_1)$ for the $M_2(\mathbb{Z})$
counterexample. -/
theorem mitschannEx_rightAnnihilator_le :
    rightAnnihilator (Matrix (Fin 2) (Fin 2) ℤ) mitschannExM₂ ≤
      rightAnnihilator (Matrix (Fin 2) (Fin 2) ℤ) mitschannExM₁ :=
  rightAnnihilator_anti_of_end_apply
    (f := (endOpSelfRingEquiv (Matrix (Fin 2) (Fin 2) ℤ)).symm mitschannExA)
    (by rw [endOpSelfRingEquiv_symm_apply]; exact mitschannEx_mul_left.symm)

/-- Cyclic right-submodule inclusion $m_1 R \subseteq m_2 R$ for the $M_2(\mathbb{Z})$
counterexample. -/
theorem mitschannEx_span_right_le :
    Submodule.span (Matrix (Fin 2) (Fin 2) ℤ)ᵐᵒᵖ
        ({mitschannExM₁} : Set (Matrix (Fin 2) (Fin 2) ℤ)) ≤
      Submodule.span (Matrix (Fin 2) (Fin 2) ℤ)ᵐᵒᵖ
        ({mitschannExM₂} : Set (Matrix (Fin 2) (Fin 2) ℤ)) :=
  span_right_le_of_mul_right (a := mitschannExA) mitschannEx_mul_right.symm

/-- Cyclic left $S$-submodule inclusion $S m_1 \subseteq S m_2$ for the $M_2(\mathbb{Z})$
counterexample. -/
theorem mitschannEx_span_end_le :
    Submodule.span (Module.End (Matrix (Fin 2) (Fin 2) ℤ)ᵐᵒᵖ (Matrix (Fin 2) (Fin 2) ℤ))
        ({mitschannExM₁} : Set (Matrix (Fin 2) (Fin 2) ℤ)) ≤
      Submodule.span (Module.End (Matrix (Fin 2) (Fin 2) ℤ)ᵐᵒᵖ (Matrix (Fin 2) (Fin 2) ℤ))
        ({mitschannExM₂} : Set (Matrix (Fin 2) (Fin 2) ℤ)) :=
  span_end_le_of_end_apply
    (f := (endOpSelfRingEquiv (Matrix (Fin 2) (Fin 2) ℤ)).symm mitschannExA)
    (by rw [endOpSelfRingEquiv_symm_apply]; exact mitschannEx_mul_left.symm)

/-- All four annihilator and cyclic-submodule inclusions hold for `mitschannExM₁` and
`mitschannExM₂` in $M_2(\mathbb{Z})$. -/
theorem mitschannEx_inclusions :
    leftAnnihilator (Matrix (Fin 2) (Fin 2) ℤ) mitschannExM₂ ≤
        leftAnnihilator (Matrix (Fin 2) (Fin 2) ℤ) mitschannExM₁ ∧
      rightAnnihilator (Matrix (Fin 2) (Fin 2) ℤ) mitschannExM₂ ≤
        rightAnnihilator (Matrix (Fin 2) (Fin 2) ℤ) mitschannExM₁ ∧
      Submodule.span (Matrix (Fin 2) (Fin 2) ℤ)ᵐᵒᵖ ({mitschannExM₁} : Set _) ≤
        Submodule.span (Matrix (Fin 2) (Fin 2) ℤ)ᵐᵒᵖ ({mitschannExM₂} : Set _) ∧
      Submodule.span (Module.End (Matrix (Fin 2) (Fin 2) ℤ)ᵐᵒᵖ (Matrix (Fin 2) (Fin 2) ℤ))
          ({mitschannExM₁} : Set _) ≤
        Submodule.span (Module.End (Matrix (Fin 2) (Fin 2) ℤ)ᵐᵒᵖ (Matrix (Fin 2) (Fin 2) ℤ))
          ({mitschannExM₂} : Set _) :=
  ⟨mitschannEx_leftAnnihilator_le, mitschannEx_rightAnnihilator_le,
    mitschannEx_span_right_le, mitschannEx_span_end_le⟩

/-- In the $M_2(\mathbb{Z})$ counterexample, $m_1 \not\le_M m_2$: $x m_1 = m_1$ forces
$x = I_2$, contradicting $x m_2 = m_1$. -/
theorem mitschannEx_not_mitschLE :
    ¬ mitschLE (Matrix (Fin 2) (Fin 2) ℤ) mitschannExM₁ mitschannExM₂ := by
  intro h
  obtain ⟨x, _, hxm₂, _, hxm₁⟩ := ringMitschLE_iff.mp (mitschLE_self_iff_ringMitschLE.mp h)
  obtain ⟨hx100, hx101, _, _⟩ := Matrix.two_mul_expl x mitschannExM₁
  obtain ⟨hx200, _, _, _⟩ := Matrix.two_mul_expl x mitschannExM₂
  have e100 : (x * mitschannExM₁) 0 0 = mitschannExM₁ 0 0 := Matrix.ext_iff.mpr hxm₁.symm 0 0
  have e101 : (x * mitschannExM₁) 0 1 = mitschannExM₁ 0 1 := Matrix.ext_iff.mpr hxm₁.symm 0 1
  have e200 : (x * mitschannExM₂) 0 0 = mitschannExM₁ 0 0 := Matrix.ext_iff.mpr hxm₂.symm 0 0
  have hm100 : mitschannExM₁ 0 0 = 3 := rfl
  have hm101 : mitschannExM₁ 0 1 = 0 := rfl
  have hm110 : mitschannExM₁ 1 0 = 0 := rfl
  have hm111 : mitschannExM₁ 1 1 = 3 := rfl
  have hm200 : mitschannExM₂ 0 0 = -1 := rfl
  have hm210 : mitschannExM₂ 1 0 = 2 := rfl
  rw [hx100, hm100, hm110] at e100
  rw [hx101, hm101, hm111] at e101
  rw [hx200, hm200, hm210, hm100] at e200
  omega

/-- Separation witness showing that the four annihilator and cyclic-submodule inclusions do not
imply `mitschLE`. -/
theorem exists_mitschann_converse_fails :
    ∃ (R : Type) (_ : Ring R) (m₁ m₂ : R),
      leftAnnihilator R m₂ ≤ leftAnnihilator R m₁ ∧
        rightAnnihilator R m₂ ≤ rightAnnihilator R m₁ ∧
        Submodule.span Rᵐᵒᵖ ({m₁} : Set R) ≤ Submodule.span Rᵐᵒᵖ ({m₂} : Set R) ∧
        Submodule.span (Module.End Rᵐᵒᵖ R) ({m₁} : Set R) ≤
          Submodule.span (Module.End Rᵐᵒᵖ R) ({m₂} : Set R) ∧
        ¬ mitschLE R m₁ m₂ :=
  ⟨Matrix (Fin 2) (Fin 2) ℤ, inferInstance, mitschannExM₁, mitschannExM₂,
    mitschannEx_leftAnnihilator_le, mitschannEx_rightAnnihilator_le,
    mitschannEx_span_right_le, mitschannEx_span_end_le, mitschannEx_not_mitschLE⟩

end AnnihilatorAndSpan

section SubmodulesAndQuotients

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]

/-- If $M = N \oplus K$ and $m_1 \le_M m_2$ in $N$, then $m_1 \le_M m_2$ in $M$. -/
theorem mitschLE_coe_of_isCompl {N K : Submodule Rᵐᵒᵖ M} (hNK : IsCompl N K)
    {m₁ m₂ : N} (h : mitschLE R m₁ m₂) : mitschLE R (m₁ : M) (m₂ : M) := by
  rw [mitschLE_iff] at h ⊢
  obtain ⟨f, a, hm₂a, hm₂f, hm₁f⟩ := h
  refine ⟨N.subtype ∘ₗ f ∘ₗ N.projectionOnto K hNK, a, ?_, ?_, ?_⟩
  · exact congrArg Subtype.val hm₂a
  · simp only [LinearMap.comp_apply, Submodule.projectionOnto_apply_left, Submodule.coe_subtype]
    exact congrArg Subtype.val hm₂f
  · simp only [LinearMap.comp_apply, Submodule.projectionOnto_apply_left, Submodule.coe_subtype]
    exact congrArg Subtype.val hm₁f

/-- If $N$ is a direct summand (`IsComplemented`) of $M$ and $m_1 \le_M m_2$ in $N$, then
$m_1 \le_M m_2$ in $M$. -/
theorem mitschLE_coe_of_isComplemented {N : Submodule Rᵐᵒᵖ M} (hN : IsComplemented N)
    {m₁ m₂ : N} (h : mitschLE R m₁ m₂) : mitschLE R (m₁ : M) (m₂ : M) := by
  obtain ⟨K, hNK⟩ := hN
  exact mitschLE_coe_of_isCompl hNK h

/-- If $N$ is a fully invariant submodule of $M$ and $m_1 \le_M m_2$ in $M$ for $m_1, m_2 \in N$,
then $m_1 \le_M m_2$ in $N$. -/
theorem mitschLE_subtype_of_isFullyInvariant {N : Submodule Rᵐᵒᵖ M}
    (hN : N.IsFullyInvariant) {m₁ m₂ : N} (h : mitschLE R (m₁ : M) (m₂ : M)) :
    mitschLE R m₁ m₂ := by
  rw [mitschLE_iff] at h ⊢
  obtain ⟨f, a, hm₂a, hm₂f, hm₁f⟩ := h
  refine ⟨f.restrict (fun x hx ↦ hN f hx), a, Subtype.ext hm₂a, ?_, ?_⟩
  · apply Subtype.ext
    simpa [LinearMap.coe_restrict_apply] using hm₂f
  · apply Subtype.ext
    simpa [LinearMap.coe_restrict_apply] using hm₁f

/-- If $N$ is a fully invariant submodule of $M$, then $m_1 \le_M m_2$ in $M$ implies
$m_1 + N \le_M m_2 + N$ in the quotient module $M / N$. -/
theorem mitschLE_quotient_mk {N : Submodule Rᵐᵒᵖ M} (hN : N.IsFullyInvariant)
    {m₁ m₂ : M} (h : mitschLE R m₁ m₂) :
    mitschLE R (Submodule.Quotient.mk m₁ : M ⧸ N) (Submodule.Quotient.mk m₂ : M ⧸ N) := by
  rw [mitschLE_iff] at h ⊢
  obtain ⟨f, a, hm₂a, hm₂f, hm₁f⟩ := h
  refine ⟨N.mapQ N f (hN f), a, ?_, ?_, ?_⟩
  · rw [← Submodule.Quotient.mk_smul, ← hm₂a]
  · rw [Submodule.mapQ_apply, ← hm₂f]
  · rw [Submodule.mapQ_apply, ← hm₁f]

/-- Every multiplicative homomorphism preserves `ringMitschLE`. -/
theorem ringMitschLE_map {S F : Type*} [Ring S] [FunLike F R S] [MulHomClass F R S]
    (φ : F) {a b : R} (h : ringMitschLE a b) : ringMitschLE (φ a) (φ b) := by
  rw [ringMitschLE_iff] at h ⊢
  obtain ⟨x, y, hxb, hby, hxa⟩ := h
  refine ⟨φ x, φ y, ?_, ?_, ?_⟩
  · exact (congrArg φ hxb).trans (map_mul φ x b)
  · exact (congrArg φ hby).trans (map_mul φ b y)
  · exact (congrArg φ hxa).trans (map_mul φ x a)

/-- The right ideal of $R_R$ underlying a two-sided ideal $I$ of $R$. -/
@[expose]
def rightSubmoduleOfTwoSidedIdeal (I : TwoSidedIdeal R) : Submodule Rᵐᵒᵖ R where
  carrier := I
  zero_mem' := I.zero_mem
  add_mem' := I.add_mem
  smul_mem' r x hx := I.mul_mem_right x r.unop hx

/-- Membership in `rightSubmoduleOfTwoSidedIdeal I`. -/
@[simp, grind =]
theorem mem_rightSubmoduleOfTwoSidedIdeal_iff {I : TwoSidedIdeal R} {x : R} :
    x ∈ rightSubmoduleOfTwoSidedIdeal I ↔ x ∈ I := Iff.rfl

/-- A right ideal $N \le R_R$ is fully invariant in $R_R$ if and only if it is closed under left
multiplication by $R$ (i.e., it is a two-sided ideal). -/
theorem isFullyInvariant_rightSubmodule_iff {N : Submodule Rᵐᵒᵖ R} :
    N.IsFullyInvariant ↔ ∀ r : R, ∀ x ∈ N, r * x ∈ N := by
  constructor
  · intro h r x hx
    have hinv := h ((endOpSelfRingEquiv R).symm r) hx
    rw [Submodule.mem_comap, endOpSelfRingEquiv_symm_apply] at hinv
    exact hinv
  · intro h f x hx
    rw [Submodule.mem_comap, end_apply_self]
    exact h (endOpSelfRingEquiv R f) x hx

/-- The right ideal `rightSubmoduleOfTwoSidedIdeal I` associated to a two-sided ideal $I$ of $R$
is fully invariant in $R_R$. -/
theorem isFullyInvariant_rightSubmoduleOfTwoSidedIdeal (I : TwoSidedIdeal R) :
    (rightSubmoduleOfTwoSidedIdeal I).IsFullyInvariant :=
  isFullyInvariant_rightSubmodule_iff.mpr fun r _ hx ↦ I.mul_mem_left r _ hx

/-- For any two-sided ideal $I$ of $R$, $a \le_M b$ in $R$ implies $a + I \le_M b + I$ in the
quotient ring $R / I$. -/
theorem ringMitschLE_twoSidedQuotient_mk (I : TwoSidedIdeal R) {a b : R}
    (h : ringMitschLE a b) :
    ringMitschLE (TwoSidedIdeal.Quotient.mk I a : R ⧸ I)
      (TwoSidedIdeal.Quotient.mk I b : R ⧸ I) :=
  ringMitschLE_map (TwoSidedIdeal.Quotient.mk I) h

end SubmodulesAndQuotients

end Papers.arxiv_2210_00456
