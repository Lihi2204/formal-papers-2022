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

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2204_00658.Defs

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.TypeStar

/-!
# General Linear Groups and Representations over $\mathbb{F}_1$

This module formalizes Tits' $q \to 1$ cardinality asymptotic for $\mathrm{GL}_n(\mathbb{F}_q)$,
the irreducibility (transitivity) characterization of $\mathrm{Sym}^{\underline{k}} \mathbb{F}_1^2$,
and the computation of general linear groups over $\mathbb{F}_1$, $\mathbb{F}_1(X) = X^\mathbb{Z}$,
and $\mathbb{F}_1[X_1, \dots, X_r]$, under standard Lean axioms. For the cyclotomic model
$X^{\mathbb{Z}/n\mathbb{Z}}$, $\mathrm{GL}_d(\mathbb{F}_{1^n})$, and the scalar-extension
comparison $R[X^{\mathbb{Z}/n\mathbb{Z}}] \simeq R[X]/(X^n - 1)$, see
`Papers.arxiv_2204_00658.F1CyclotomicComparison`.

## Main results

- `card_GL_poly_eq_qAnalog_prod`, `card_GL_field_eq_qAnalog_prod`,
  `card_GL_poly_div_tendsto_factorial`, `card_GL_poly_isEquivalent_at_one`,
  `card_GL_poly_isEquivalent_card_perm`:
  Tits' $q$-analogue factorization and $q \to 1$ limit for $|\mathrm{GL}_n(\mathbb{F}_q)|$.
- `isPretransitive_symF1Two_iff`, `isPretransitive_symF1TwoTuple_iff`, `permFinTwoMulEquiv`,
  `permFinTwoTupleMulEquiv`: irreducibility of $\mathrm{Sym}^{\underline{k}} \mathbb{F}_1^2$ under
  $\mathrm{GL}_2(\mathbb{F}_{1^f}) \simeq (\mathbb{Z}/2\mathbb{Z})^f$.
- `glF1_mulEquiv_perm`: $\mathrm{GL}_d(\mathbb{F}_1) \simeq \mathfrak{S}_d$.
- `MonoidModuleAut`, `permAction`, `permUnitsAction`,
  `freeMonoidModuleAut_mulEquiv_semidirectProduct`, `freeGroupModuleAut_mulEquiv_semidirectProduct`,
  `glF1RatFunc_mulEquiv`, `glF1MvPoly_mulEquiv`, `monoidModuleAut_nonvacuity`:
  $\mathrm{Aut}_M(M^{\oplus d}) \simeq (M^\times)^d \rtimes \mathfrak{S}_d$,
  $\mathrm{GL}_d(\mathbb{F}_1(X)) \simeq \mathbb{Z}^d \rtimes \mathfrak{S}_d$, and
  $\mathrm{GL}_d(\mathbb{F}_1[X_1, \dots, X_r]) \simeq \mathfrak{S}_d$.

## Source correspondence

- `dream-arxiv.tex` (`arXiv:2204.00658`):
  Section 2 (`sec:f1`, `eq:cardGLdFq`, lines 872--883 and 993--1005),
  Appendix A.1 (`app:f1-review`, `eq:GLdF1X`, lines 1087--1125).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_00658

open CategoryTheory
open scoped Asymptotics

universe u

/-! ### Tits' observation for $\mathrm{GL}_n(\mathbb{F}_q)$ -/

/-- The product of integers from $1$ to $n$ equals $n!$. -/
private theorem prod_Icc_one_eq_factorial (n : ℕ) :
    ∏ i ∈ Finset.Icc 1 n, i = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)), ih,
      Nat.factorial_succ, mul_comm]

/-- Polynomial $q$-analogue factorization of the $\mathrm{GL}_n$ cardinality polynomial:
$\prod_{i=0}^{n-1} (q^n - q^i) = (q - 1)^n q^{n(n-1)/2} \prod_{i=1}^n [i]_q$. -/
theorem card_GL_poly_eq_qAnalog_prod {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    ∏ i : Fin n, (q ^ n - q ^ (i : ℕ)) =
      (q - 1) ^ n * q ^ (n * (n - 1) / 2) * ∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt q i := by
  have hfactor : ∀ i : Fin n,
      q ^ n - q ^ (i : ℕ) = (q - 1) * q ^ (i : ℕ) * QAnalogue.qInt q (n - (i : ℕ)) := by
    intro i
    have hsplit : q ^ n = q ^ (i : ℕ) * q ^ (n - (i : ℕ)) := by
      rw [← pow_add, Nat.add_sub_of_le i.isLt.le]
    calc
      q ^ n - q ^ (i : ℕ)
          = q ^ (i : ℕ) * (q ^ (n - (i : ℕ)) - 1) := by rw [hsplit, mul_sub, mul_one]
      _ = q ^ (i : ℕ) * (QAnalogue.qInt q (n - (i : ℕ)) * (q - 1)) := by
            rw [QAnalogue.qInt_mul_sub_one]
      _ = (q - 1) * q ^ (i : ℕ) * QAnalogue.qInt q (n - (i : ℕ)) := by ring
  have hpow : (∏ i : Fin n, q ^ (i : ℕ)) = q ^ (n * (n - 1) / 2) := by
    rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) n,
      Finset.sum_range_id]
  have hbij :
      (∏ i : Fin n, QAnalogue.qInt q (n - (i : ℕ))) =
        ∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt q i := by
    refine Finset.prod_nbij (fun i : Fin n ↦ n - (i : ℕ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro i _
      exact Finset.mem_Icc.mpr ⟨Nat.le_sub_of_add_le' i.isLt, Nat.sub_le n i.val⟩
    · intro i _ j _ hij
      dsimp at hij
      exact Fin.ext (by omega)
    · intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩
      refine ⟨⟨n - k, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp
      omega
  calc
    ∏ i : Fin n, (q ^ n - q ^ (i : ℕ))
        = ∏ i : Fin n, ((q - 1) * q ^ (i : ℕ) * QAnalogue.qInt q (n - (i : ℕ))) :=
          Finset.prod_congr rfl fun i _ ↦ hfactor i
    _ = ((∏ _i : Fin n, (q - 1)) * ∏ i : Fin n, q ^ (i : ℕ)) *
          ∏ i : Fin n, QAnalogue.qInt q (n - (i : ℕ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    _ = (q - 1) ^ n * q ^ (n * (n - 1) / 2) * ∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt q i := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hpow, hbij]

/-- Cardinality of $\mathrm{GL}_n(\mathbb{F}_q)$ factored via $q$-analogues. -/
theorem card_GL_field_eq_qAnalog_prod (𝔽 : Type*) [Field 𝔽] [Fintype 𝔽] (n : ℕ) :
    Nat.card (Matrix.GeneralLinearGroup (Fin n) 𝔽) =
      (Fintype.card 𝔽 - 1) ^ n * Fintype.card 𝔽 ^ (n * (n - 1) / 2) *
        ∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt (Fintype.card 𝔽) i := by
  rw [Matrix.card_GL_field]
  have hq : 1 ≤ Fintype.card 𝔽 := Fintype.card_pos
  have hL :
      ((∏ i : Fin n, (Fintype.card 𝔽 ^ n - Fintype.card 𝔽 ^ (i : ℕ)) : ℕ) : ℤ) =
        ∏ i : Fin n, ((Fintype.card 𝔽 : ℤ) ^ n - (Fintype.card 𝔽 : ℤ) ^ (i : ℕ)) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hle : Fintype.card 𝔽 ^ (i : ℕ) ≤ Fintype.card 𝔽 ^ n :=
      Nat.pow_le_pow_right Fintype.card_pos i.isLt.le
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow]
  have hcast : ∀ i : ℕ,
      ((QAnalogue.qInt (Fintype.card 𝔽) i : ℕ) : ℤ) = QAnalogue.qInt (Fintype.card 𝔽 : ℤ) i :=
    fun i ↦ by simpa using QAnalogue.map_qInt (Nat.castRingHom ℤ) (Fintype.card 𝔽) i
  have hR :
      (((Fintype.card 𝔽 - 1) ^ n * Fintype.card 𝔽 ^ (n * (n - 1) / 2) *
          ∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt (Fintype.card 𝔽) i : ℕ) : ℤ) =
        ((Fintype.card 𝔽 : ℤ) - 1) ^ n * (Fintype.card 𝔽 : ℤ) ^ (n * (n - 1) / 2) *
          ∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt (Fintype.card 𝔽 : ℤ) i := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, Nat.cast_sub hq, Nat.cast_one, hcast]
  exact Nat.cast_injective (R := ℤ) (by
    rw [hL, hR]
    exact card_GL_poly_eq_qAnalog_prod (Fintype.card 𝔽 : ℤ) n)

/-- As $q \to 1$ ($q \ne 1$), $\frac{1}{(q - 1)^n} \prod_{i=0}^{n-1} (q^n - q^i) \to n!$. -/
theorem card_GL_poly_div_tendsto_factorial (n : ℕ) :
    Filter.Tendsto
      (fun q : ℝ ↦ (∏ i : Fin n, (q ^ n - q ^ (i : ℕ))) / (q - 1) ^ n)
      (nhdsWithin 1 {(1 : ℝ)}ᶜ) (nhds (n.factorial : ℝ)) := by
  let g : ℝ → ℝ := fun q ↦
    q ^ (n * (n - 1) / 2) * ∏ i ∈ Finset.Icc 1 n, QAnalogue.qInt q i
  have hg_cont : Continuous g := by
    refine (continuous_pow _).mul (continuous_finsetProd _ fun i _ ↦ ?_)
    have hq : (fun q : ℝ ↦ QAnalogue.qInt q i) = fun q ↦ ∑ j ∈ Finset.range i, q ^ j :=
      funext fun q ↦ QAnalogue.qInt_def q i
    rw [hq]
    exact continuous_finsetSum _ fun j _ ↦ continuous_pow j
  have hg1 : g 1 = (n.factorial : ℝ) := by
    dsimp [g]
    rw [one_pow, one_mul]
    simp only [QAnalogue.qInt_one_left]
    rw [← Nat.cast_prod, prod_Icc_one_eq_factorial]
  have hgtend : Filter.Tendsto g (nhdsWithin 1 {(1 : ℝ)}ᶜ) (nhds (n.factorial : ℝ)) := by
    rw [← hg1]
    exact hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine hgtend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hq' : (q - 1) ^ n ≠ 0 := pow_ne_zero n (sub_ne_zero.mpr hq)
  rw [card_GL_poly_eq_qAnalog_prod q n, mul_assoc, mul_div_cancel_left₀ _ hq']

/-- Tits' asymptotic equivalence $\prod_{i=0}^{n-1} (q^n - q^i) \sim_{q \to 1} (q - 1)^n n!$. -/
theorem card_GL_poly_isEquivalent_at_one (n : ℕ) :
    (fun q : ℝ ↦ ∏ i : Fin n, (q ^ n - q ^ (i : ℕ))) ~[nhdsWithin 1 {(1 : ℝ)}ᶜ]
      (fun q : ℝ ↦ (q - 1) ^ n * (n.factorial : ℝ)) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hdiv :
      Filter.Tendsto
        (fun q : ℝ ↦ ((∏ i : Fin n, (q ^ n - q ^ (i : ℕ))) / (q - 1) ^ n) / (n.factorial : ℝ))
        (nhdsWithin 1 {(1 : ℝ)}ᶜ) (nhds 1) := by
    simpa [div_self hfac] using (card_GL_poly_div_tendsto_factorial n).div_const (n.factorial : ℝ)
  refine hdiv.congr fun q ↦ ?_
  exact (div_mul_eq_div_div _ _ _).symm

/-- The symmetric group $\mathfrak{S}_n$ has cardinality $n!$. -/
private theorem card_perm_fin (n : ℕ) : Nat.card (Equiv.Perm (Fin n)) = n.factorial := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-- Tits' asymptotic equivalence expressed directly in terms of $|\mathfrak{S}_n|$. -/
theorem card_GL_poly_isEquivalent_card_perm (n : ℕ) :
    (fun q : ℝ ↦ ∏ i : Fin n, (q ^ n - q ^ (i : ℕ))) ~[nhdsWithin 1 {(1 : ℝ)}ᶜ]
      (fun q : ℝ ↦ (q - 1) ^ n * (Nat.card (Equiv.Perm (Fin n)) : ℝ)) := by
  rw [card_perm_fin]
  exact card_GL_poly_isEquivalent_at_one n

/-! ### Irreducibility of $\mathrm{Sym}^{\underline{k}} \mathbb{F}_1^2$ -/

/-- Every permutation of `Fin 2` is the identity or the transposition swapping `0` and `1`. -/
private theorem perm_fin_two_eq (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap (0 : Fin 2) 1 := by
  match h : σ 0 with
  | 0 =>
    left
    refine Equiv.ext fun i ↦ ?_
    fin_cases i
    · simpa using h
    · match h1 : σ 1 with
      | 0 => exact absurd (σ.injective (h1.trans h.symm)) (by omega)
      | 1 => simp
  | 1 =>
    right
    refine Equiv.ext fun i ↦ ?_
    fin_cases i
    · simpa using h
    · match h1 : σ 1 with
      | 0 => simp
      | 1 => exact absurd (σ.injective (h1.trans h.symm)) (by omega)

/-- Explicit group isomorphism $\mathfrak{S}_2 \simeq \mathbb{Z}/2\mathbb{Z}$ (written
multiplicatively), realizing $\mathrm{GL}_2(\mathbb{F}_1) \simeq \mathbb{Z}/2\mathbb{Z}$. -/
def permFinTwoMulEquiv : Equiv.Perm (Fin 2) ≃* Multiplicative (ZMod 2) where
  toFun σ := Multiplicative.ofAdd (if σ 0 = 0 then (0 : ZMod 2) else 1)
  invFun z := if Multiplicative.toAdd z = 0 then 1 else Equiv.swap (0 : Fin 2) 1
  left_inv σ := by rcases perm_fin_two_eq σ with rfl | rfl <;> decide
  right_inv z := by
    have hz : z = Multiplicative.ofAdd (0 : ZMod 2) ∨ z = Multiplicative.ofAdd (1 : ZMod 2) := by
      have ha : Multiplicative.toAdd z = 0 ∨ Multiplicative.toAdd z = 1 := by
        generalize Multiplicative.toAdd z = a
        fin_cases a
        · left; rfl
        · right; rfl
      rcases ha with h | h <;> [left; right] <;>
        simpa using congrArg Multiplicative.ofAdd h
    rcases hz with rfl | rfl <;> decide
  map_mul' σ τ := by
    rcases perm_fin_two_eq σ with rfl | rfl <;>
      rcases perm_fin_two_eq τ with rfl | rfl <;> decide

/-- Product isomorphism $\mathfrak{S}_2^f \simeq (\mathbb{Z}/2\mathbb{Z})^f$, realizing
$\mathrm{GL}_2(\mathbb{F}_{1^f}) \simeq (\mathbb{Z}/2\mathbb{Z})^f$. -/
def permFinTwoTupleMulEquiv (f : ℕ) :
    (Fin f → Equiv.Perm (Fin 2)) ≃* (Fin f → Multiplicative (ZMod 2)) :=
  MulEquiv.piCongrRight fun _ ↦ permFinTwoMulEquiv

/-- The $\mathfrak{S}_2$-action on $\mathrm{Sym}^k \mathbb{F}_1^2$ is irreducible (transitive)
if and only if $k \in \{0, 1\}$. -/
theorem isPretransitive_symF1Two_iff (k : ℕ) :
    MulAction.IsPretransitive (Equiv.Perm (Fin 2)) (SymF1Two k) ↔ k = 0 ∨ k = 1 := by
  constructor
  · intro h
    by_contra hk
    have hk2 : 2 ≤ k := by omega
    let x : SymF1Two k := SymF1Two.mkPair k 0 (add_zero k)
    let y : SymF1Two k := SymF1Two.mkPair (k - 1) 1 (by omega)
    rcases h.exists_smul_eq x y with ⟨σ, hσ⟩
    have h0 := congrArg (fun m : SymF1Two k ↦ m.exp 0) hσ
    rcases perm_fin_two_eq σ with rfl | rfl
    · simp only [SymF1Two.smul_exp, inv_one, Equiv.Perm.coe_one, id_eq,
        SymF1Two.mkPair_exp_zero, x, y] at h0
      omega
    · simp only [SymF1Two.smul_exp, Equiv.swap_inv, Equiv.swap_apply_left,
        SymF1Two.mkPair_exp_one, SymF1Two.mkPair_exp_zero, x, y] at h0
      omega
  · rintro (rfl | rfl)
    · refine ⟨fun x y ↦ ⟨1, ?_⟩⟩
      have hx := x.sum_eq
      have hy := y.sum_eq
      ext i
      fin_cases i <;> simp <;> omega
    · refine ⟨fun x y ↦ ?_⟩
      have hx := x.sum_eq
      have hy := y.sum_eq
      by_cases h0 : x.exp 0 = y.exp 0
      · refine ⟨1, ?_⟩
        ext i
        fin_cases i <;> simp <;> omega
      · refine ⟨Equiv.swap 0 1, ?_⟩
        ext i
        fin_cases i <;> simp <;> omega

/-- The componentwise $\mathfrak{S}_2^f$-action on
$\mathrm{Sym}^{\underline{k}} \mathbb{F}_1^2$ is irreducible (transitive) if and only if
$k_i \in \{0, 1\}$ for every $i$. -/
theorem isPretransitive_symF1TwoTuple_iff {f : ℕ} (k : Fin f → ℕ) :
    MulAction.IsPretransitive (Fin f → Equiv.Perm (Fin 2)) (SymF1TwoTuple k) ↔
      ∀ i : Fin f, k i = 0 ∨ k i = 1 := by
  constructor
  · intro h i
    rw [← isPretransitive_symF1Two_iff (k i)]
    refine ⟨fun x y ↦ ?_⟩
    let X : SymF1TwoTuple k := fun j ↦
      if hj : j = i then hj ▸ x else SymF1Two.mkPair (k j) 0 (add_zero (k j))
    let Y : SymF1TwoTuple k := fun j ↦
      if hj : j = i then hj ▸ y else SymF1Two.mkPair (k j) 0 (add_zero (k j))
    rcases h.exists_smul_eq X Y with ⟨σ, hσ⟩
    refine ⟨σ i, ?_⟩
    have hi := congrFun hσ i
    simpa [X, Y] using hi
  · intro hk
    have hcomp : ∀ i : Fin f, MulAction.IsPretransitive (Equiv.Perm (Fin 2)) (SymF1Two (k i)) :=
      fun i ↦ (isPretransitive_symF1Two_iff (k i)).mpr (hk i)
    refine ⟨fun X Y ↦ ?_⟩
    refine ⟨fun i ↦ Classical.choose ((hcomp i).exists_smul_eq (X i) (Y i)), ?_⟩
    funext i
    exact Classical.choose_spec ((hcomp i).exists_smul_eq (X i) (Y i))

/-! ### Isomorphisms and $\mathrm{GL}_d$ in $\mathbb{F}_1\text{-}\mathbf{Vect}$ -/

private theorem pfun_comp_lift {α β γ : Type*} (f : β → γ) (g : α → β) :
    (PFun.lift f).comp (PFun.lift g) = PFun.lift (f ∘ g) := by
  funext x
  exact Part.bind_some (g x) (fun y ↦ Part.some (f y))

/-- For the standard $d$-dimensional $\mathbb{F}_1$-vector space,
$\mathrm{GL}_d(\mathbb{F}_1) \simeq \mathfrak{S}_d$. -/
def glF1_mulEquiv_perm (d : ℕ) :
    CategoryTheory.Aut (VectF1.stdSpace d) ≃* Equiv.Perm (Fin d) :=
  vectF1_autMulEquiv (VectF1.stdSpace d)

/-! ### Free $M$-modules, $\mathrm{GL}_d(\mathbb{F}_1(X))$, and cyclotomic $\mathbb{F}_{1^n}$ -/

/-- Automorphisms of the standard free $M$-module $M^{\oplus d} = \mathrm{Fin}\, d \times M$,
where $M$ acts by left multiplication on the second coordinate. -/
@[ext]
structure MonoidModuleAut (M : Type*) [Monoid M] (d : ℕ) where
  /-- The underlying bijection on $\mathrm{Fin}\, d \times M$. -/
  toEquiv : Fin d × M ≃ Fin d × M
  /-- Equivariance with respect to left multiplication by $M$ on the second coordinate. -/
  map_smul' : ∀ (m : M) (i : Fin d) (x : M),
    toEquiv (i, m * x) = ((toEquiv (i, x)).1, m * (toEquiv (i, x)).2)

namespace MonoidModuleAut

/-- Equivariance of a free $M$-module automorphism. -/
theorem map_smul {M : Type*} [Monoid M] {d : ℕ} (f : MonoidModuleAut M d)
    (m : M) (i : Fin d) (x : M) :
    f.toEquiv (i, m * x) = ((f.toEquiv (i, x)).1, m * (f.toEquiv (i, x)).2) :=
  f.map_smul' m i x

instance instGroup (M : Type*) [Monoid M] (d : ℕ) : Group (MonoidModuleAut M d) where
  one := ⟨Equiv.refl _, fun _ _ _ ↦ rfl⟩
  mul f g :=
    ⟨g.toEquiv.trans f.toEquiv, fun m i x ↦ by
      change f.toEquiv (g.toEquiv (i, m * x)) =
        ((f.toEquiv (g.toEquiv (i, x))).1, m * (f.toEquiv (g.toEquiv (i, x))).2)
      rw [g.map_smul m i x, f.map_smul m (g.toEquiv (i, x)).1 (g.toEquiv (i, x)).2]⟩
  inv f :=
    ⟨f.toEquiv.symm, fun m j y ↦ by
      let p := f.toEquiv.symm (j, y)
      have hp : f.toEquiv p = (j, y) := f.toEquiv.apply_symm_apply (j, y)
      have hsmul : f.toEquiv (p.1, m * p.2) = (j, m * y) := by
        have h := f.map_smul m p.1 p.2
        rw [Prod.mk.eta, hp] at h
        exact h
      have hinv := congrArg f.toEquiv.symm hsmul
      rw [f.toEquiv.symm_apply_apply] at hinv
      exact hinv.symm⟩
  mul_assoc _ _ _ := MonoidModuleAut.ext (Equiv.ext fun _ ↦ rfl)
  one_mul _ := MonoidModuleAut.ext (Equiv.ext fun _ ↦ rfl)
  mul_one _ := MonoidModuleAut.ext (Equiv.ext fun _ ↦ rfl)
  inv_mul_cancel f := MonoidModuleAut.ext (Equiv.ext fun p ↦ f.toEquiv.symm_apply_apply p)

/-- The identity automorphism acts as the identity bijection. -/
@[simp]
theorem one_toEquiv (M : Type*) [Monoid M] (d : ℕ) :
    (1 : MonoidModuleAut M d).toEquiv = Equiv.refl _ := by
  rfl

/-- Multiplication in `MonoidModuleAut` corresponds to composition of bijections. -/
@[simp]
theorem mul_toEquiv {M : Type*} [Monoid M] {d : ℕ} (f g : MonoidModuleAut M d) :
    (f * g).toEquiv = g.toEquiv.trans f.toEquiv := by
  rfl

/-- Inversion in `MonoidModuleAut` corresponds to the inverse bijection. -/
@[simp]
theorem inv_toEquiv {M : Type*} [Monoid M] {d : ℕ} (f : MonoidModuleAut M d) :
    f⁻¹.toEquiv = f.toEquiv.symm := by
  rfl

end MonoidModuleAut

/-- Coordinate permutation action of $\mathfrak{S}_d$ on $G^d$, defined by
$(\sigma \cdot u)_j = u_{\sigma^{-1}(j)}$. -/
def permAction (G : Type*) [Group G] (d : ℕ) : Equiv.Perm (Fin d) →* MulAut (Fin d → G) where
  toFun σ :=
    { toFun := fun u j ↦ u (σ⁻¹ j)
      invFun := fun u j ↦ u (σ j)
      left_inv := fun u ↦ by funext j; simp
      right_inv := fun u ↦ by funext j; simp
      map_mul' := fun _ _ ↦ rfl }
  map_one' := by ext u j; simp
  map_mul' σ τ := by ext u j; simp [Equiv.Perm.mul_apply]

/-- Evaluation formula for `permAction`. -/
@[simp]
theorem permAction_apply {G : Type*} [Group G] {d : ℕ} (σ : Equiv.Perm (Fin d))
    (u : Fin d → G) (j : Fin d) :
    permAction G d σ u j = u (σ⁻¹ j) := by
  rfl

/-- Coordinate permutation action of $\mathfrak{S}_d$ on $(M^\times)^d$, defined by
$(\sigma \cdot u)_j = u_{\sigma^{-1}(j)}$. -/
def permUnitsAction (M : Type*) [Monoid M] (d : ℕ) :
    Equiv.Perm (Fin d) →* MulAut (Fin d → Mˣ) :=
  permAction Mˣ d

/-- Evaluation formula for `permUnitsAction`. -/
@[simp]
theorem permUnitsAction_apply {M : Type*} [Monoid M] {d : ℕ} (σ : Equiv.Perm (Fin d))
    (u : Fin d → Mˣ) (j : Fin d) :
    permUnitsAction M d σ u j = u (σ⁻¹ j) := by
  rfl

private def semidirectToMonoidModuleAut (M : Type*) [CommMonoid M] (d : ℕ)
    (p : (Fin d → Mˣ) ⋊[permUnitsAction M d] Equiv.Perm (Fin d)) : MonoidModuleAut M d where
  toEquiv :=
    { toFun := fun x ↦ (p.right x.1, (p.left (p.right x.1) : M) * x.2)
      invFun := fun y ↦ (p.right⁻¹ y.1, ((p.left y.1)⁻¹ : Mˣ) * y.2)
      left_inv := fun ⟨i, m⟩ ↦ by
        simp [← mul_assoc]
      right_inv := fun ⟨j, m⟩ ↦ by
        simp [← mul_assoc] }
  map_smul' m i x := by
    simp [mul_left_comm]

private theorem monoidModuleAut_apply_eq {M : Type*} [Monoid M] {d : ℕ}
    (f : MonoidModuleAut M d) (i : Fin d) (m : M) :
    f.toEquiv (i, m) = ((f.toEquiv (i, 1)).1, m * (f.toEquiv (i, 1)).2) := by
  simpa using f.map_smul m i 1

private theorem monoidModuleAut_symm_apply_eq {M : Type*} [Monoid M] {d : ℕ}
    (f : MonoidModuleAut M d) (j : Fin d) (m : M) :
    f.toEquiv.symm (j, m) = ((f.toEquiv.symm (j, 1)).1, m * (f.toEquiv.symm (j, 1)).2) := by
  simpa using f⁻¹.map_smul m j 1

/-- The automorphism group of the free $M$-module $M^{\oplus d}$ over a commutative monoid $M$
is canonically isomorphic to $(M^\times)^d \rtimes \mathfrak{S}_d$. -/
def freeMonoidModuleAut_mulEquiv_semidirectProduct (M : Type*) [CommMonoid M] (d : ℕ) :
    MonoidModuleAut M d ≃* (Fin d → Mˣ) ⋊[permUnitsAction M d] Equiv.Perm (Fin d) :=
  let toAut : ((Fin d → Mˣ) ⋊[permUnitsAction M d] Equiv.Perm (Fin d)) ≃* MonoidModuleAut M d :=
    { toFun := semidirectToMonoidModuleAut M d
      invFun := fun f ↦
        have hcomp1 : ∀ i : Fin d,
            ((f.toEquiv.symm ((f.toEquiv (i, 1)).1, 1)).1,
              (f.toEquiv (i, 1)).2 * (f.toEquiv.symm ((f.toEquiv (i, 1)).1, 1)).2) = (i, 1) := by
          intro i
          have h := f.toEquiv.symm_apply_apply (i, 1)
          rw [← Prod.mk.eta (p := f.toEquiv (i, 1)), monoidModuleAut_symm_apply_eq] at h
          exact h
        have hcomp2 : ∀ j : Fin d,
            ((f.toEquiv ((f.toEquiv.symm (j, 1)).1, 1)).1,
              (f.toEquiv.symm (j, 1)).2 * (f.toEquiv ((f.toEquiv.symm (j, 1)).1, 1)).2) =
                (j, 1) := by
          intro j
          have h := f.toEquiv.apply_symm_apply (j, 1)
          rw [← Prod.mk.eta (p := f.toEquiv.symm (j, 1)), monoidModuleAut_apply_eq] at h
          exact h
        let σ : Equiv.Perm (Fin d) :=
          { toFun := fun i ↦ (f.toEquiv (i, 1)).1
            invFun := fun j ↦ (f.toEquiv.symm (j, 1)).1
            left_inv := fun i ↦ congrArg Prod.fst (hcomp1 i)
            right_inv := fun j ↦ congrArg Prod.fst (hcomp2 j) }
        let u : Fin d → Mˣ := fun j ↦
          { val := (f.toEquiv (σ.symm j, 1)).2
            inv := (f.toEquiv.symm (j, 1)).2
            val_inv := by
              have h := congrArg Prod.snd (hcomp1 (σ.symm j))
              have hσ : (f.toEquiv (σ.symm j, 1)).1 = j := σ.apply_symm_apply j
              rw [hσ] at h
              exact h
            inv_val := congrArg Prod.snd (hcomp2 j) }
        ⟨u, σ⟩
      left_inv := fun ⟨u, σ⟩ ↦ by
        apply SemidirectProduct.ext
        · funext j
          apply Units.ext
          change ((u (σ (σ⁻¹ j)) : M) * 1) = (u j : M)
          simp
        · ext i
          rfl
      right_inv := fun f ↦ MonoidModuleAut.ext <| Equiv.ext fun ⟨i, m⟩ ↦ Prod.ext
        (by
          change (f.toEquiv (i, 1)).1 = (f.toEquiv (i, m)).1
          rw [monoidModuleAut_apply_eq f i m])
        (by
          change (f.toEquiv ((f.toEquiv.symm ((f.toEquiv (i, 1)).1, 1)).1, 1)).2 * m =
            (f.toEquiv (i, m)).2
          have hleft : (f.toEquiv.symm ((f.toEquiv (i, 1)).1, 1)).1 = i := by
            have h := f.toEquiv.symm_apply_apply (i, 1)
            rw [← Prod.mk.eta (p := f.toEquiv (i, 1)), monoidModuleAut_symm_apply_eq] at h
            exact congrArg Prod.fst h
          rw [hleft, monoidModuleAut_apply_eq f i m, mul_comm])
      map_mul' := fun ⟨u₁, σ₁⟩ ⟨u₂, σ₂⟩ ↦ MonoidModuleAut.ext <| Equiv.ext fun ⟨i, m⟩ ↦ Prod.ext
        rfl
        (by
          change (((u₁ (σ₁ (σ₂ i)) * u₂ (σ₁⁻¹ (σ₁ (σ₂ i))) : Mˣ) : M) * m) =
            (u₁ (σ₁ (σ₂ i)) : M) * ((u₂ (σ₂ i) : M) * m)
          simp [mul_assoc]) }
  toAut.symm

/-- For any commutative group $G$, the automorphism group of the free $G$-module $G^{\oplus d}$
is canonically isomorphic to $G^d \rtimes \mathfrak{S}_d$. -/
def freeGroupModuleAut_mulEquiv_semidirectProduct (G : Type*) [CommGroup G] (d : ℕ) :
    MonoidModuleAut G d ≃* (Fin d → G) ⋊[permAction G d] Equiv.Perm (Fin d) :=
  (freeMonoidModuleAut_mulEquiv_semidirectProduct G d).trans <|
    SemidirectProduct.congr
      (MulEquiv.piCongrRight fun _ ↦ (toUnits (G := G)).symm)
      (MulEquiv.refl (Equiv.Perm (Fin d)))
      (fun _ ↦ by ext u j; rfl)

/-- For $\mathbb{F}_1(X) = X^\mathbb{Z}$,
$\mathrm{GL}_d(\mathbb{F}_1(X)) \simeq \mathbb{Z}^d \rtimes \mathfrak{S}_d$. -/
def glF1RatFunc_mulEquiv (d : ℕ) :
    MonoidModuleAut (Multiplicative ℤ) d ≃*
      (Fin d → Multiplicative ℤ) ⋊[permAction (Multiplicative ℤ) d] Equiv.Perm (Fin d) :=
  freeGroupModuleAut_mulEquiv_semidirectProduct (Multiplicative ℤ) d

private theorem subsingleton_units_mvPolyMonoid (r : ℕ) :
    Subsingleton (Fin r → Multiplicative ℕ)ˣ := by
  refine ⟨fun u v ↦ ?_⟩
  have h1 : ∀ w : (Fin r → Multiplicative ℕ)ˣ, w = 1 := fun w ↦ by
    ext i
    have hmul : Multiplicative.toAdd (w.val i) + Multiplicative.toAdd (w.inv i) = 0 := by
      rw [← toAdd_mul]
      exact congrArg (fun f : Fin r → Multiplicative ℕ ↦ Multiplicative.toAdd (f i)) w.val_inv
    exact Multiplicative.toAdd.injective (Nat.eq_zero_of_add_eq_zero_right hmul)
  rw [h1 u, h1 v]

/-- For $\mathbb{F}_1[X_1, \dots, X_r] = X_1^\mathbb{N} \cdots X_r^\mathbb{N}$, the unit group
is trivial, so $\mathrm{GL}_d(\mathbb{F}_1[X_1, \dots, X_r]) \simeq \mathfrak{S}_d$. -/
def glF1MvPoly_mulEquiv (d r : ℕ) :
    MonoidModuleAut (Fin r → Multiplicative ℕ) d ≃* Equiv.Perm (Fin d) :=
  let : Subsingleton (Fin r → Multiplicative ℕ)ˣ := subsingleton_units_mvPolyMonoid r
  (freeMonoidModuleAut_mulEquiv_semidirectProduct (Fin r → Multiplicative ℕ) d).trans
    { toFun := fun p ↦ p.right
      invFun := fun σ ↦ ⟨1, σ⟩
      left_inv := fun ⟨u, _⟩ ↦ SemidirectProduct.ext (Subsingleton.elim 1 u) rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }

/-- Unconditional non-degenerate witness for `MonoidModuleAut` and `glF1RatFunc_mulEquiv`:
$\mathrm{GL}_3(\mathbb{F}_1(X)) \simeq \mathbb{Z}^3 \rtimes \mathfrak{S}_3$ is infinite and
non-abelian. -/
theorem monoidModuleAut_nonvacuity :
    Infinite (MonoidModuleAut (Multiplicative ℤ) 3) ∧
      ∃ f g : MonoidModuleAut (Multiplicative ℤ) 3, f * g ≠ g * f := by
  let e := glF1RatFunc_mulEquiv 3
  constructor
  · refine Infinite.of_injective
      (fun k : ℤ ↦ e.symm ⟨fun _ ↦ Multiplicative.ofAdd k, 1⟩) fun k₁ k₂ h ↦ ?_
    have h' := congrArg (fun x ↦ Multiplicative.toAdd ((e x).left 0)) h
    simpa [e] using h'
  · refine ⟨e.symm ⟨1, Equiv.swap 0 1⟩, e.symm ⟨1, Equiv.swap 1 2⟩, fun h ↦ ?_⟩
    have hperm := congrArg (fun x ↦ (e x).right) h
    have hmul : ∀ p q :
        (Fin 3 → Multiplicative ℤ) ⋊[permAction (Multiplicative ℤ) 3] Equiv.Perm (Fin 3),
        (p * q).right = p.right * q.right := fun _ _ ↦ rfl
    simp only [map_mul, e.apply_symm_apply, hmul] at hperm
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) hperm
    revert h0
    decide

end Papers.arxiv_2204_00658
