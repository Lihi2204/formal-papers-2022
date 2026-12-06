module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florio M. Ciaglia, Fabio Di Cosmo, Alberto
   Ibort, Giuseppe Marmo, "Quantum Tomography and Schwinger's Picture of Quantum Mechanics",
   arXiv:2205.00170 (v1), https://arxiv.org/abs/2205.00170, DOI:
   https://doi.org/10.1088/1751-8121/ac7591. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00170.BisectionTomogramRealizability
public import Papers.arxiv_2205_00170.WeylMUBs
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import TauCeti.Data.ZMod.Pow

/-!
# Affine Bisection Subgroup, Discrete Radon DFT Formulas, and Non-MUB Bases

Formalization of Section 4.3 (part 2, lines 568–624 and Eq. (53)) of Ciaglia, Di Cosmo, Ibort,
and Marmo, *Quantum Tomography and Schwinger's Picture of Quantum Mechanics* (`arXiv:2205.00170v1`),
together with explicit counterexamples and repaired theorems for Errata 4 and 5a:

1. **Affine subgroup $\mathrm{Aff}_p \le \mathbb{S}_p$ on $\mathbb{F}_p = \mathrm{ZMod}\,p$**:
   we define the affine permutation `affPerm p μ l : Equiv.Perm (ZMod p)` for $\mu \in
   (\mathrm{ZMod}\,p)^\times$ and $l \in \mathrm{ZMod}\,p$, prove `affSubgroup p` has order
   $p(p - 1)$ and acts `2`-pretransitively on $\mathrm{ZMod}\,p$, and instantiate the bisection
   frame `hasBounds_balancedSubspace_permChi (affSubgroup p)` and Radon reconstruction
   `aff_radon_reconstruction_eq` on `balancedSubspace (ZMod p)`.
2. **Repaired character formulas and Erratum 4**:
   we prove `(permMatrix (affPerm p μ l)).trace = if μ = 1 then (if l = 0 then p else 0) else 1`,
   verify the unique fixed point $j_0 = -l / (\mu - 1)$ when $\mu \ne 1$, prove the character
   orthogonality identity $\sum_{g \in \mathrm{Aff}_p} |\chi(g)|^2 = 2p(p - 1)$ witnessing the
   $1 \oplus (p - 1)$ decomposition, and refute the paper's unguarded $\mathrm{Tr}(U(1, l)) = 0$
   claim at $l = 0$ (`exists_aff_translation_trace_ne_zero`).
3. **Additive and multiplicative discrete-log Fourier transform formulas**:
   for $g = (1, l)$, we expand $p F_\varphi(1, l)$ as the additive discrete Fourier transform of the
   inverse-DFT eigenbasis tomogram (`aff_radon_translation_dft`); for $\mu \ne 1$, using a
   primitive root $g_0 \in (\mathrm{ZMod}\,p)^\times$, we construct the multiplicative character
   eigenbasis `multFourierBasis` of `permUnitary (affPerm p μ l)` centered at the fixed point
   $x_0 = -l / (\mu - 1)$ and prove the multiplicative discrete-log DFT formula
   `aff_radon_dilation_dlog_dft`.
4. **Non-MUB witness for the $p + 1$ affine eigenbases (Erratum 5a)**:
   we assemble the $p + 1$ affine orthonormal bases `affEigenbases` (indexed by `Option (ZMod p)`)
   and prove they are not mutually unbiased for any odd prime $p$ (`not_isMutuallyUnbiased_aff`).

## Main declarations

* `Papers.arxiv_2205_00170.affPerm`, `Papers.arxiv_2205_00170.affSubgroup`,
  `Papers.arxiv_2205_00170.affElemEquiv`, `Papers.arxiv_2205_00170.card_affSubgroup`,
  `Papers.arxiv_2205_00170.instIsMultiplyPretransitiveAffSubgroup`,
  `Papers.arxiv_2205_00170.aff_radon_reconstruction_eq`,
  `Papers.arxiv_2205_00170.aff_radon_reconstruction_eq_of_mem_balanced`.
* `Papers.arxiv_2205_00170.trace_permMatrix_affPerm`,
  `Papers.arxiv_2205_00170.affPerm_fixedPoint_iff`,
  `Papers.arxiv_2205_00170.sum_normSq_trace_permMatrix_affSubgroup`,
  `Papers.arxiv_2205_00170.exists_aff_translation_trace_ne_zero`.
* `Papers.arxiv_2205_00170.invFourierVec`, `Papers.arxiv_2205_00170.invFourierBasis`,
  `Papers.arxiv_2205_00170.aff_radon_translation_dft`,
  `Papers.arxiv_2205_00170.affFixedPoint`, `Papers.arxiv_2205_00170.dlogAdd`,
  `Papers.arxiv_2205_00170.multFourierVec`, `Papers.arxiv_2205_00170.multFourierBasis`,
  `Papers.arxiv_2205_00170.aff_radon_dilation_dlog_dft`.
* `Papers.arxiv_2205_00170.affEigenbases`,
  `Papers.arxiv_2205_00170.not_isMutuallyUnbiased_aff`.

## Source correspondence

* `Tomography_koopman_revision_submitted.tex`, Section 4.3
  (lines 568–624 and Eq. (53)).
-/

public section
noncomputable section

open scoped InnerProductSpace ComplexOrder Matrix

namespace Papers.arxiv_2205_00170

/-! ### 1. Affine Subgroup $\mathrm{Aff}_p \le \mathbb{S}_p$ and 2-Transitivity -/

section AffineSubgroup

/-- Affine permutation $j \mapsto \mu j + l$ on $\mathrm{ZMod}\,p$ for
$\mu \in (\mathrm{ZMod}\,p)^\times$ and $l \in \mathrm{ZMod}\,p$. -/
def affPerm (p : ℕ) (μ : (ZMod p)ˣ) (l : ZMod p) : Equiv.Perm (ZMod p) where
  toFun j := (μ : ZMod p) * j + l
  invFun k := ((μ⁻¹ : (ZMod p)ˣ) : ZMod p) * (k - l)
  left_inv j := by
    dsimp only
    rw [add_sub_cancel_right, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  right_inv k := by
    dsimp only
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, sub_add_cancel]

/-- Definitional equation for `affPerm`. -/
lemma affPerm_def (p : ℕ) (μ : (ZMod p)ˣ) (l : ZMod p) :
    affPerm p μ l =
      { toFun := fun j ↦ (μ : ZMod p) * j + l
        invFun := fun k ↦ ((μ⁻¹ : (ZMod p)ˣ) : ZMod p) * (k - l)
        left_inv := fun j ↦ by
          dsimp only
          rw [add_sub_cancel_right, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
            Units.val_one, one_mul]
        right_inv := fun k ↦ by
          dsimp only
          rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul,
            sub_add_cancel] } := by rfl

/-- Evaluation of `affPerm p μ l` on `j : ZMod p`. -/
@[simp, grind =]
lemma affPerm_apply (p : ℕ) (μ : (ZMod p)ˣ) (l j : ZMod p) :
    affPerm p μ l j = (μ : ZMod p) * j + l := by rfl

/-- Inverse evaluation of `affPerm p μ l`. -/
@[simp, grind =]
lemma affPerm_symm_apply (p : ℕ) (μ : (ZMod p)ˣ) (l k : ZMod p) :
    (affPerm p μ l).symm k = ((μ⁻¹ : (ZMod p)ˣ) : ZMod p) * (k - l) := by rfl

/-- Injectivity of `(μ, l) ↦ affPerm p μ l` when `1 < p`. -/
lemma affPerm_injective {p : ℕ} (hp : 1 < p) :
    Function.Injective (fun q : (ZMod p)ˣ × ZMod p ↦ affPerm p q.1 q.2) := by
  have : NeZero p := ⟨by omega⟩
  rintro ⟨μ₁, l₁⟩ ⟨μ₂, l₂⟩ h
  have h0 : affPerm p μ₁ l₁ 0 = affPerm p μ₂ l₂ 0 := DFunLike.congr_fun h 0
  have h1 : affPerm p μ₁ l₁ 1 = affPerm p μ₂ l₂ 1 := DFunLike.congr_fun h 1
  simp only [affPerm_apply, mul_zero, zero_add, mul_one] at h0 h1
  subst h0
  have hμ : (μ₁ : ZMod p) = (μ₂ : ZMod p) := add_right_cancel h1
  exact Prod.ext (Units.ext hμ) rfl

@[simp]
lemma affPerm_one_zero (p : ℕ) : affPerm p 1 0 = 1 := by
  ext j; simp

@[simp]
lemma affPerm_mul (p : ℕ) (μ₁ μ₂ : (ZMod p)ˣ) (l₁ l₂ : ZMod p) :
    affPerm p μ₁ l₁ * affPerm p μ₂ l₂ = affPerm p (μ₁ * μ₂) ((μ₁ : ZMod p) * l₂ + l₁) := by
  ext j
  simp only [Equiv.Perm.mul_apply, affPerm_apply, Units.val_mul]
  ring

@[simp]
lemma affPerm_inv (p : ℕ) (μ : (ZMod p)ˣ) (l : ZMod p) :
    (affPerm p μ l)⁻¹ = affPerm p μ⁻¹ (-(((μ⁻¹ : (ZMod p)ˣ) : ZMod p) * l)) := by
  ext j
  change (affPerm p μ l).symm j = ((μ⁻¹ : (ZMod p)ˣ) : ZMod p) * j +
    (-(((μ⁻¹ : (ZMod p)ˣ) : ZMod p) * l))
  simp only [affPerm_symm_apply]
  ring

/-- The subgroup $\mathrm{Aff}_p \le \mathrm{Equiv.Perm}\,(\mathrm{ZMod}\,p)$ of affine
transformations $j \mapsto \mu j + l$ ($\mu \in (\mathrm{ZMod}\,p)^\times$,
$l \in \mathrm{ZMod}\,p$). -/
def affSubgroup (p : ℕ) : Subgroup (Equiv.Perm (ZMod p)) where
  carrier := { σ | ∃ (μ : (ZMod p)ˣ) (l : ZMod p), σ = affPerm p μ l }
  one_mem' := ⟨1, 0, (affPerm_one_zero p).symm⟩
  mul_mem' := by
    rintro _ _ ⟨μ₁, l₁, rfl⟩ ⟨μ₂, l₂, rfl⟩
    exact ⟨μ₁ * μ₂, (μ₁ : ZMod p) * l₂ + l₁, affPerm_mul p μ₁ μ₂ l₁ l₂⟩
  inv_mem' := by
    rintro _ ⟨μ, l, rfl⟩
    exact ⟨μ⁻¹, -(((μ⁻¹ : (ZMod p)ˣ) : ZMod p) * l), affPerm_inv p μ l⟩

/-- Membership characterization for `affSubgroup p`. -/
@[grind =]
lemma mem_affSubgroup_iff {p : ℕ} {σ : Equiv.Perm (ZMod p)} :
    σ ∈ affSubgroup p ↔ ∃ (μ : (ZMod p)ˣ) (l : ZMod p), σ = affPerm p μ l := Iff.rfl

/-- Element of `affSubgroup p` associated to `(μ, l)`. -/
def affElem (p : ℕ) (μ : (ZMod p)ˣ) (l : ZMod p) : affSubgroup p :=
  ⟨affPerm p μ l, ⟨μ, l, rfl⟩⟩

@[simp]
lemma coe_affElem (p : ℕ) (μ : (ZMod p)ˣ) (l : ZMod p) :
    ((affElem p μ l : affSubgroup p) : Equiv.Perm (ZMod p)) = affPerm p μ l := by rfl

/-- Explicit equivalence `(ZMod p)ˣ × ZMod p ≃ affSubgroup p` for any prime $p$. -/
def affElemEquiv (p : ℕ) [Fact (Nat.Prime p)] : (ZMod p)ˣ × ZMod p ≃ affSubgroup p :=
  Equiv.ofBijective (fun q ↦ affElem p q.1 q.2)
    ⟨fun _ _ h ↦ affPerm_injective (Fact.out : Nat.Prime p).one_lt (congrArg Subtype.val h),
     fun ⟨_, μ, l, hσ⟩ ↦ ⟨(μ, l), Subtype.ext hσ.symm⟩⟩

@[simp]
lemma affElemEquiv_apply (p : ℕ) [Fact (Nat.Prime p)] (μ : (ZMod p)ˣ) (l : ZMod p) :
    affElemEquiv p (μ, l) = affElem p μ l := by rfl

/-- Canonical `Fintype` instance on `affSubgroup p` transported from `(ZMod p)ˣ × ZMod p`. -/
instance instFintypeAffSubgroup (p : ℕ) [Fact (Nat.Prime p)] :
    Fintype (affSubgroup p) :=
  Fintype.ofEquiv _ (affElemEquiv p)

/-- Cardinality $|\mathrm{Aff}_p| = p(p - 1)$ for any prime $p$. -/
theorem card_affSubgroup (p : ℕ) [Fact (Nat.Prime p)] :
    Fintype.card (affSubgroup p) = p * (p - 1) := by
  have hcard : Fintype.card (affSubgroup p) = Fintype.card ((ZMod p)ˣ × ZMod p) :=
    (Fintype.card_congr (affElemEquiv p)).symm
  rw [hcard, Fintype.card_prod, ZMod.card_units_eq_totient, Nat.totient_prime Fact.out,
    ZMod.card, mul_comm]

/-- For any prime $p$, $\mathrm{Aff}_p$ acts `2`-pretransitively on $\mathrm{ZMod}\,p$. -/
instance instIsMultiplyPretransitiveAffSubgroup (p : ℕ) [Fact (Nat.Prime p)] :
    MulAction.IsMultiplyPretransitive (affSubgroup p) (ZMod p) 2 where
  exists_smul_eq x y := by
    have hx : x 0 ≠ x 1 := x.injective.ne (by decide : (0 : Fin 2) ≠ 1)
    have hy : y 0 ≠ y 1 := y.injective.ne (by decide : (0 : Fin 2) ≠ 1)
    have hxdiff : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr hx
    have hydiff : y 0 - y 1 ≠ 0 := sub_ne_zero.mpr hy
    let μ : (ZMod p)ˣ := Units.mk0 ((y 0 - y 1) * (x 0 - x 1)⁻¹)
      (mul_ne_zero hydiff (inv_ne_zero hxdiff))
    let l : ZMod p := y 0 - (μ : ZMod p) * x 0
    refine ⟨affElem p μ l, ?_⟩
    ext i
    fin_cases i
    · change (μ : ZMod p) * x 0 + (y 0 - (μ : ZMod p) * x 0) = y 0
      ring
    · change (μ : ZMod p) * x 1 + (y 0 - (μ : ZMod p) * x 0) = y 1
      have hμ : (μ : ZMod p) * (x 0 - x 1) = y 0 - y 1 := by
        dsimp only [μ]
        rw [Units.val_mk0, mul_assoc, inv_mul_cancel₀ hxdiff, mul_one]
      linear_combination -hμ

/-- Repaired affine Radon reconstruction formula on `L2PairGroupoid (ZMod p)` for any prime $p$:
averaging `radonMap φ b_g * ⟪permDualChi (ZMod p) g, f⟫_ℂ` over $g \in \mathrm{Aff}_p$ (of order
$p(p - 1)$) recovers $p^{-1} \langle (P_{00} + P_{11})\varphi, f \rangle$. -/
theorem aff_radon_reconstruction_eq (p : ℕ) [Fact (Nat.Prime p)]
    (φ f : L2PairGroupoid (ZMod p)) :
    (((p * (p - 1) : ℕ) : ℂ)⁻¹) *
        ∑ g : affSubgroup p,
          radonMap φ ((pairGroupoidBisectionEquiv (ZMod p)).symm g.1) *
            ⟪permDualChi (ZMod p) g.1, f⟫_ℂ =
      ((p : ℂ)⁻¹) * ⟪(blockProj00 (ZMod p) + blockProj11 (ZMod p)) φ, f⟫_ℂ := by
  have hp_ge : 2 ≤ Fintype.card (ZMod p) := by
    rw [ZMod.card]; exact (Fact.out : Nat.Prime p).two_le
  have hrec := radon_reconstruction_eq (affSubgroup p) hp_ge φ f
  rw [card_affSubgroup p, ZMod.card] at hrec
  exact hrec

/-- On `balancedSubspace (ZMod p)` (when either `φ` or `f` lies in `balancedSubspace (ZMod p)`),
affine Radon reconstruction recovers `normalFunctional φ (PairGroupoidAlgebra.ofFun f)`. -/
theorem aff_radon_reconstruction_eq_of_mem_balanced (p : ℕ) [Fact (Nat.Prime p)]
    {φ f : L2PairGroupoid (ZMod p)}
    (hmem : φ ∈ balancedSubspace (ZMod p) ∨ f ∈ balancedSubspace (ZMod p)) :
    (((p * (p - 1) : ℕ) : ℂ)⁻¹) *
        ∑ g : affSubgroup p,
          radonMap φ ((pairGroupoidBisectionEquiv (ZMod p)).symm g.1) *
            ⟪permDualChi (ZMod p) g.1, f⟫_ℂ =
      normalFunctional φ (PairGroupoidAlgebra.ofFun f) := by
  have hp_ge : 2 ≤ Fintype.card (ZMod p) := by
    rw [ZMod.card]; exact (Fact.out : Nat.Prime p).two_le
  have hrec := radon_reconstruction_eq_of_mem_balanced (affSubgroup p) hp_ge hmem
  rw [card_affSubgroup p] at hrec
  exact hrec

end AffineSubgroup

/-! ### 2. Repaired Character Formulas for $\mathrm{Aff}_p$ & Erratum 4 -/

section AffineCharacters

/-- Fixed point of `affPerm p μ l` when $\mu \ne 1$: $\mu j + l = j \iff j = -l / (\mu - 1)$. -/
def affFixedPoint (p : ℕ) [Fact (Nat.Prime p)] (μ : (ZMod p)ˣ) (l : ZMod p) : ZMod p :=
  -l / ((μ : ZMod p) - 1)

lemma affFixedPoint_def (p : ℕ) [Fact (Nat.Prime p)] (μ : (ZMod p)ˣ) (l : ZMod p) :
    affFixedPoint p μ l = -l / ((μ : ZMod p) - 1) := by rfl

/-- Unique fixed-point characterization for `affPerm p μ l` when $\mu \ne 1$. -/
theorem affPerm_fixedPoint_iff (p : ℕ) [Fact (Nat.Prime p)] {μ : (ZMod p)ˣ} (hμ : μ ≠ 1)
    (l j : ZMod p) :
    affPerm p μ l j = j ↔ j = affFixedPoint p μ l := by
  have hsub_ne : (μ : ZMod p) - 1 ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hμ (Units.ext h))
  rw [affPerm_apply, affFixedPoint_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul : ((μ : ZMod p) - 1) * j = -l := by linear_combination h
    calc j = (((μ : ZMod p) - 1) * j) / ((μ : ZMod p) - 1) :=
          (mul_div_cancel_left₀ j hsub_ne).symm
      _ = -l / ((μ : ZMod p) - 1) := by rw [hmul]
  · rw [h, div_eq_mul_inv]
    calc (μ : ZMod p) * (-l * ((μ : ZMod p) - 1)⁻¹) + l
        = (-l) * ((μ : ZMod p) - 1)⁻¹ +
            l * (1 - ((μ : ZMod p) - 1) * ((μ : ZMod p) - 1)⁻¹) := by ring
      _ = -l * ((μ : ZMod p) - 1)⁻¹ := by rw [mul_inv_cancel₀ hsub_ne]; ring

/-- Repaired character formula for the fundamental representation of $\mathrm{Aff}_p$:
$\mathrm{Tr}(U(\mu, l)) = p$ if $(\mu, l) = (1, 0)$, $0$ if $\mu = 1, l \ne 0$, and $1$ if
$\mu \ne 1$. -/
theorem trace_permMatrix_affPerm (p : ℕ) [Fact (Nat.Prime p)] (μ : (ZMod p)ˣ) (l : ZMod p) :
    (permMatrix (affPerm p μ l)).trace =
      if μ = 1 then (if l = 0 then (p : ℂ) else 0) else 1 := by
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  simp only [Matrix.trace, Matrix.diag_apply, permMatrix_apply]
  by_cases hμ : μ = 1
  · subst hμ
    simp only [↓reduceIte, affPerm_apply, Units.val_one, one_mul]
    by_cases hl : l = 0
    · subst hl
      simp [ZMod.card]
    · have hne : ∀ j : ZMod p, j ≠ j + l := fun j h ↦
        hl (add_left_cancel (h.symm.trans (add_zero j).symm))
      simp only [hl, hne, ↓reduceIte, Finset.sum_const_zero]
  · simp only [hμ, ↓reduceIte]
    have hiff : ∀ j : ZMod p, (j = affPerm p μ l j) ↔ j = affFixedPoint p μ l := fun j ↦ by
      rw [eq_comm, affPerm_fixedPoint_iff p hμ l j]
    simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Character norm-squared sum $\sum_{g \in \mathrm{Aff}_p} |\mathrm{Tr}(U(g))|^2 = 2 p (p - 1)$,
proving that the fundamental permutation representation splits into $2$ irreducible constituents
(the trivial representation and the $(p - 1)$-dimensional irreducible representation). -/
theorem sum_normSq_trace_permMatrix_affSubgroup (p : ℕ) [Fact (Nat.Prime p)] :
    ∑ g : affSubgroup p, ‖(permMatrix g.1).trace‖ ^ 2 = 2 * (p : ℝ) * ((p : ℝ) - 1) := by
  have hp_prime : Nat.Prime p := Fact.out
  have hp_ge1 : 1 ≤ p := hp_prime.pos
  rw [← Equiv.sum_comp (affElemEquiv p)
    (fun g : affSubgroup p ↦ ‖(permMatrix g.1).trace‖ ^ 2), Fintype.sum_prod_type]
  simp only [affElemEquiv_apply, coe_affElem, trace_permMatrix_affPerm]
  have hsum_one :
      (∑ y : ZMod p, ‖if y = 0 then (p : ℂ) else 0‖ ^ 2) = (p : ℝ) ^ 2 := by
    rw [Finset.sum_eq_single (0 : ZMod p) (fun y _ hy ↦ by simp [hy])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  have hsum_ne :
      ∀ x : (ZMod p)ˣ, x ≠ 1 → (∑ _y : ZMod p, ‖(1 : ℂ)‖ ^ 2) = (p : ℝ) := fun x _ ↦ by
    simp [ZMod.card]
  rw [← Finset.add_sum_erase Finset.univ
    (fun x : (ZMod p)ˣ ↦ ∑ y : ZMod p, ‖if x = 1 then (if y = 0 then (p : ℂ) else 0) else 1‖ ^ 2)
    (Finset.mem_univ (1 : (ZMod p)ˣ))]
  simp only [↓reduceIte, hsum_one]
  have hrest :
      (∑ x ∈ Finset.univ.erase (1 : (ZMod p)ˣ),
        ∑ y : ZMod p, ‖if x = 1 then (if y = 0 then (p : ℂ) else 0) else 1‖ ^ 2) =
      (((Fintype.card (ZMod p)ˣ - 1 : ℕ) : ℝ)) * (p : ℝ) := by
    have hterm : ∀ x ∈ Finset.univ.erase (1 : (ZMod p)ˣ),
        (∑ y : ZMod p, ‖if x = 1 then (if y = 0 then (p : ℂ) else 0) else 1‖ ^ 2) = (p : ℝ) := by
      intro x hx
      have hx1 : x ≠ 1 := (Finset.mem_erase.mp hx).1
      simp only [hx1, ↓reduceIte]
      exact hsum_ne x hx1
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, nsmul_eq_mul]
  rw [hrest, ZMod.card_units_eq_totient, Nat.totient_prime hp_prime,
    Nat.sub_sub, Nat.cast_sub hp_prime.two_le]
  push_cast
  ring

/-- Erratum 4: at $g = (1, 0) = \mathrm{id} \in \mathrm{Aff}_p$, $\mathrm{Tr}(U(1, 0)) = p \ne 0$,
refuting the unguarded claim $\mathrm{Tr}(U(1, l)) = 0$ for all $l \in \mathrm{ZMod}\,p$. -/
theorem exists_aff_translation_trace_ne_zero (p : ℕ) [Fact (Nat.Prime p)] :
    ∃ l : ZMod p, (permMatrix (affPerm p 1 l)).trace = p ∧
      (permMatrix (affPerm p 1 l)).trace ≠ 0 := by
  have h0 : (permMatrix (affPerm p 1 0)).trace = p := by
    rw [trace_permMatrix_affPerm]; simp
  refine ⟨0, h0, ?_⟩
  rw [h0]
  exact Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero

end AffineCharacters

/-! ### 3. Additive and Multiplicative Discrete-Log DFT Formulas -/

section AffineDFT

/-- Inverse discrete Fourier basis vector $\psi_m(k) = p^{-1/2} \omega_p^{(m \cdot k).\mathrm{val}}$
on $\mathrm{ZMod}\,p$, satisfying $X_p \psi_m = \omega_p^{-m} \psi_m$. -/
def invFourierVec (p : ℕ) (m : ZMod p) : EuclideanSpace ℂ (ZMod p) :=
  WithLp.toLp 2 fun k : ZMod p ↦ (Real.sqrt p : ℂ)⁻¹ * omegaP p ^ ((m * k).val)

@[simp]
lemma invFourierVec_apply (p : ℕ) (m k : ZMod p) :
    invFourierVec p m k = (Real.sqrt p : ℂ)⁻¹ * omegaP p ^ ((m * k).val) := by rfl

lemma invFourierVec_eq_fourierVec_neg (p : ℕ) (m : ZMod p) :
    invFourierVec p m = fourierVec p (-m) := by
  ext k
  simp [invFourierVec, fourierVec_apply]

/-- Orthonormality of `invFourierVec p`. -/
lemma orthonormal_invFourierVec (p : ℕ) [Fact (Nat.Prime p)] :
    Orthonormal ℂ (invFourierVec p) := by
  rw [orthonormal_iff_ite]
  intro m₁ m₂
  have h1 : invFourierVec p m₁ = fourierVec p (-m₁) := invFourierVec_eq_fourierVec_neg p m₁
  have h2 : invFourierVec p m₂ = fourierVec p (-m₂) := invFourierVec_eq_fourierVec_neg p m₂
  rw [h1, h2]
  have hpow : omegaP p ^ p = 1 := (isPrimitiveRoot_omegaP p).pow_eq_one
  have hp_prime : Nat.Prime p := Fact.out
  have hp_ne : p ≠ 0 := hp_prime.ne_zero
  have hsqrt_sq : star ((Real.sqrt p : ℂ)⁻¹) * (Real.sqrt p : ℂ)⁻¹ = (p : ℂ)⁻¹ := by
    rw [RCLike.star_def, map_inv₀, Complex.conj_ofReal, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg p),
      Complex.ofReal_inv, Complex.ofReal_natCast]
  have homega_star : star (omegaP p) = (omegaP p)⁻¹ := by
    rw [omegaP_def, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
    congr 1
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_natCast]
    ring
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hterm : ∀ k : ZMod p,
      (fourierVec p (-m₂)).ofLp k * star ((fourierVec p (-m₁)).ofLp k) =
        (p : ℂ)⁻¹ * omegaP p ^ ((m₂ - m₁) * k).val := fun k ↦ by
    rw [mul_comm]
    simp only [fourierVec_apply, star_mul, neg_neg]
    have hexp1 : (-1 : ZMod p) * (m₁ * k) = (-m₁) * k := by ring
    have hexp2 : (-m₁) * k + m₂ * k = (m₂ - m₁) * k := by ring
    calc (star (omegaP p ^ (m₁ * k).val) * star ((Real.sqrt p : ℂ)⁻¹)) *
            ((Real.sqrt p : ℂ)⁻¹ * omegaP p ^ (m₂ * k).val)
        = (star ((Real.sqrt p : ℂ)⁻¹) * (Real.sqrt p : ℂ)⁻¹) *
            ((star (omegaP p)) ^ (m₁ * k).val * omegaP p ^ (m₂ * k).val) := by
          rw [star_pow]; ring
      _ = (p : ℂ)⁻¹ * (omegaP p ^ ((-m₁) * k).val * omegaP p ^ (m₂ * k).val) := by
          rw [hsqrt_sq, homega_star, ← TauCeti.pow_val_neg_one hpow,
            ← TauCeti.pow_val_mul hpow (-1) (m₁ * k), hexp1]
      _ = (p : ℂ)⁻¹ * omegaP p ^ ((m₂ - m₁) * k).val := by
          rw [← TauCeti.pow_val_add hpow, hexp2]
  change (∑ k : ZMod p, (fourierVec p (-m₂)).ofLp k * star ((fourierVec p (-m₁)).ofLp k)) = _
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.mul_sum]
  by_cases hm : m₁ = m₂
  · subst hm
    simp only [sub_self, zero_mul, ZMod.val_zero, pow_zero, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, mul_one, ↓reduceIte]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp_ne : (p : ℂ) ≠ 0)
  · rw [ite_eq_right hm]
    have hval_pos : 0 < (m₂ - m₁).val := ZMod.val_pos.mpr (sub_ne_zero.mpr (Ne.symm hm))
    have hgcd : Nat.gcd (m₂ - m₁).val p = 1 :=
      (hp_prime.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt hval_pos (ZMod.val_lt _))).symm
    have hinv : (m₂ - m₁) * (m₂ - m₁)⁻¹ = 1 := by
      simpa [hgcd] using ZMod.mul_inv_eq_gcd (m₂ - m₁)
    let mulEquiv : ZMod p ≃ ZMod p :=
      { toFun := fun k ↦ (m₂ - m₁) * k
        invFun := fun n ↦ (m₂ - m₁)⁻¹ * n
        left_inv := fun k ↦ by dsimp only; rw [← mul_assoc, mul_comm (m₂ - m₁)⁻¹, hinv, one_mul]
        right_inv := fun n ↦ by dsimp only; rw [← mul_assoc, hinv, one_mul] }
    have hbij : ∑ k : ZMod p, omegaP p ^ ((m₂ - m₁) * k).val =
        ∑ n : ZMod p, omegaP p ^ n.val :=
      Equiv.sum_comp mulEquiv (fun n : ZMod p ↦ omegaP p ^ n.val)
    have hrange : ∑ n : ZMod p, omegaP p ^ n.val = ∑ n ∈ Finset.range p, omegaP p ^ n := by
      have : NeZero p := ⟨hp_ne⟩
      exact Finset.sum_bij (fun n _ ↦ n.val) (fun n _ ↦ Finset.mem_range.mpr (ZMod.val_lt n))
        (fun a _ b _ h ↦ ZMod.val_injective p h)
        (fun m hm ↦ ⟨m, Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hm)⟩)
        (fun _ _ ↦ rfl)
    have hgeom : (omegaP p - 1) * ∑ n ∈ Finset.range p, omegaP p ^ n = 0 := by
      rw [mul_comm, geom_sum_mul, hpow, sub_self]
    have hne1 : omegaP p - 1 ≠ 0 :=
      sub_ne_zero.mpr ((isPrimitiveRoot_omegaP p).ne_one hp_prime.one_lt)
    rw [hbij, hrange, (mul_eq_zero.mp hgeom).resolve_left hne1, mul_zero]

/-- Orthonormal eigenbasis `invFourierBasis p` of `permUnitary (affPerm p 1 l)` on
`EuclideanSpace ℂ (ZMod p)`. -/
def invFourierBasis (p : ℕ) [Fact (Nat.Prime p)] :
    OrthonormalBasis (ZMod p) ℂ (EuclideanSpace ℂ (ZMod p)) :=
  mkOrthonormalBasisOfCard (orthonormal_invFourierVec p) (by simp [ZMod.card])

@[simp]
lemma invFourierBasis_apply (p : ℕ) [Fact (Nat.Prime p)] (m : ZMod p) :
    invFourierBasis p m = invFourierVec p m :=
  mkOrthonormalBasisOfCard_apply (orthonormal_invFourierVec p) (by simp [ZMod.card]) m

/-- Eigenvector property `permUnitary (affPerm p 1 l) (invFourierBasis p m) =
omegaP p ^ (-m * l).val • invFourierBasis p m`. -/
theorem permUnitary_affPerm_one_eigenvector (p : ℕ) [Fact (Nat.Prime p)] (l m : ZMod p) :
    permUnitary (affPerm p 1 l) (invFourierBasis p m) =
      (omegaP p ^ ((-m * l).val)) • invFourierBasis p m := by
  have hpow : omegaP p ^ p = 1 := (isPrimitiveRoot_omegaP p).pow_eq_one
  ext k
  simp only [invFourierBasis_apply, invFourierVec_apply, permUnitary_apply,
    affPerm_inv, affPerm_apply, inv_one, Units.val_one, one_mul, PiLp.smul_apply, smul_eq_mul]
  rw [← mul_assoc, mul_comm (omegaP p ^ ((-m * l).val)), mul_assoc]
  congr 1
  rw [← TauCeti.pow_val_add hpow]
  have hexp : m * (k + -l) = -m * l + m * k := by ring
  rw [hexp]

/-- **Additive Discrete Fourier Transform Formula** (unnumbered display, lines 592–600):
for any Hermitian kernel `φ` (so `Φ = toMatrix φ` satisfies `Φ k j = star (φ (k, j))`) and
translation bisection $g = (1, l)$,
$$p \, F_\varphi(1, l) = \sum_{m \in \mathrm{ZMod}\,p} \omega_p^{(-m \cdot l).\mathrm{val}}
  \langle \psi_m, \Phi \psi_m \rangle.$$ -/
theorem aff_radon_translation_dft (p : ℕ) [Fact (Nat.Prime p)]
    {φ : L2PairGroupoid (ZMod p)} (hφ : (toMatrix φ).IsHermitian) (l : ZMod p) :
    (p : ℂ) * radonMap φ ((pairGroupoidBisectionEquiv (ZMod p)).symm (affPerm p 1 l)) =
      ∑ m : ZMod p, omegaP p ^ ((-m * l).val) *
        ⟪invFourierBasis p m, (toMatrix φ).toEuclideanLin (invFourierBasis p m)⟫_ℂ := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
  rw [radonMap_eq_sum_eigenbasis hφ _ (invFourierBasis p)
    (fun m ↦ omegaP p ^ ((-m * l).val))
    (fun m ↦ by
      rw [(pairGroupoidBisectionEquiv (ZMod p)).apply_symm_apply]
      exact permUnitary_affPerm_one_eigenvector p l m)]
  rw [ZMod.card, ← mul_assoc, mul_inv_cancel₀ hp_ne, one_mul]

/-- Canonical primitive root (multiplicative generator) of `(ZMod p)ˣ` for any prime $p$,
constructed from cyclicity of `(ZMod p)ˣ`. -/
noncomputable def primitiveRootUnits (p : ℕ) [Fact (Nat.Prime p)] : (ZMod p)ˣ :=
  Classical.choose (IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ))

/-- `primitiveRootUnits p` is a primitive root of order `Fintype.card (ZMod p)ˣ` in `(ZMod p)ˣ`. -/
theorem isPrimitiveRoot_primitiveRootUnits (p : ℕ) [Fact (Nat.Prime p)] :
    IsPrimitiveRoot (primitiveRootUnits p) (Fintype.card (ZMod p)ˣ) := by
  rw [IsPrimitiveRoot.iff_orderOf, ← Nat.card_eq_fintype_card]
  exact Classical.choose_spec (IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ))

/-- Additive discrete logarithm `Additive (ZMod p)ˣ ≃+ ZMod (p - 1)` associated to the canonical
primitive root `primitiveRootUnits p`. -/
noncomputable def dlogAdd (p : ℕ) [Fact (Nat.Prime p)] :
    Additive (ZMod p)ˣ ≃+ ZMod (p - 1) := by
  have hg₀ := isPrimitiveRoot_primitiveRootUnits p
  have hp_prime : Nat.Prime p := Fact.out
  have : NeZero (Fintype.card (ZMod p)ˣ) := ⟨Fintype.card_ne_zero⟩
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp_prime]
  have htop : Subgroup.zpowers (primitiveRootUnits p) = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, ← hg₀.eq_orderOf, Nat.card_eq_fintype_card]
  let zpowEquiv :
      ZMod (Fintype.card (ZMod p)ˣ) ≃+ Additive (Subgroup.zpowers (primitiveRootUnits p)) :=
    IsPrimitiveRoot.zmodEquivZPowers hg₀
  let e : Additive (ZMod p)ˣ ≃+ ZMod (Fintype.card (ZMod p)ˣ) :=
    { toFun := fun x ↦
        zpowEquiv.symm
          (Additive.ofMul ⟨Additive.toMul x, htop.symm ▸ Subgroup.mem_top _⟩)
      invFun := fun y ↦
        Additive.ofMul ((Additive.toMul (zpowEquiv y) : Subgroup.zpowers (primitiveRootUnits p)) :
          (ZMod p)ˣ)
      left_inv := fun x ↦ by simp
      right_inv := fun y ↦ by simp
      map_add' := fun x₁ x₂ ↦ by
        change zpowEquiv.symm
            (Additive.ofMul ⟨Additive.toMul x₁ * Additive.toMul x₂, _⟩) =
          zpowEquiv.symm
            (Additive.ofMul ⟨Additive.toMul x₁, _⟩) +
          zpowEquiv.symm
            (Additive.ofMul ⟨Additive.toMul x₂, _⟩)
        rw [← map_add]
        congr 1 }
  exact e.trans (ZMod.ringEquivCongr hcard).toAddEquiv

/-- Multiplicative discrete-logarithm basis vector `multFourierVec p x₀ m` on `ZMod p` centered
at $x_0 \in \mathrm{ZMod}\,p$ using `dlogAdd p`:
- for $m = 0$: the indicator vector $\delta_{x_0}$;
- for $m \ne 0$:
  $r \mapsto (p - 1)^{-1/2} \zeta_{p-1}^{m.\mathrm{val} \cdot \mathrm{dlog}(r - x_0)}$
  for $r \ne x_0$ and $0$ at $r = x_0$, where $\zeta_{p-1} = \omega_{p-1}$. -/
noncomputable def multFourierVec (p : ℕ) [Fact (Nat.Prime p)]
    (x₀ m : ZMod p) : EuclideanSpace ℂ (ZMod p) :=
  WithLp.toLp 2 fun r : ZMod p ↦
    if m = 0 then
      (if r = x₀ then 1 else 0)
    else
      if hr : r = x₀ then 0
      else ((Real.sqrt ((p - 1 : ℕ)) : ℂ)⁻¹) *
        omegaP (p - 1) ^ (m.val * (dlogAdd p (Additive.ofMul (Units.mk0 (r - x₀)
          (sub_ne_zero.mpr hr)))).val)

@[simp]
lemma multFourierVec_zero_apply (p : ℕ) [Fact (Nat.Prime p)]
    (x₀ r : ZMod p) :
    multFourierVec p x₀ 0 r = if r = x₀ then 1 else 0 := by
  simp [multFourierVec]

lemma multFourierVec_ne_zero_apply (p : ℕ) [Fact (Nat.Prime p)]
    (x₀ : ZMod p) {m : ZMod p} (hm : m ≠ 0) (r : ZMod p) :
    multFourierVec p x₀ m r =
      if hr : r = x₀ then 0
      else ((Real.sqrt ((p - 1 : ℕ)) : ℂ)⁻¹) *
        omegaP (p - 1) ^ (m.val * (dlogAdd p (Additive.ofMul (Units.mk0 (r - x₀)
          (sub_ne_zero.mpr hr)))).val) := by
  simp [multFourierVec, hm]

private lemma isPrimitiveRoot_omegaP_sub_one (p : ℕ) [Fact (Nat.Prime p)] :
    IsPrimitiveRoot (omegaP (p - 1)) (p - 1) := by
  have hp_prime : Nat.Prime p := Fact.out
  have hcast : ((p - 1 : ℕ) : ℂ) = (p : ℂ) - 1 := by
    rw [Nat.cast_sub hp_prime.pos, Nat.cast_one]
  have hp1_ne : ((p - 1 : ℕ) : ℂ) ≠ 0 := by
    rw [hcast]
    exact sub_ne_zero.mpr (Nat.cast_ne_one.mpr hp_prime.ne_one)
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨?_, fun l hl ↦ ?_⟩
  · rw [omegaP_def, ← Complex.exp_nat_mul]
    rw [show ((p - 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / ((p - 1 : ℕ) : ℂ)) =
      2 * Real.pi * Complex.I by field_simp [hp1_ne]]
    exact Complex.exp_two_pi_mul_I
  · rw [omegaP_def, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at hl
    obtain ⟨m, hm⟩ := hl
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hm_int : (l : ℂ) = ((m * (p - 1 : ℕ) : ℤ) : ℂ) := by
      push_cast
      calc (l : ℂ) = ((l : ℂ) * (2 * Real.pi * Complex.I / ((p - 1 : ℕ) : ℂ))) *
            ((p - 1 : ℕ) : ℂ) / (2 * Real.pi * Complex.I) := by field_simp [hp1_ne, hpi]
        _ = ((m : ℂ) * (2 * Real.pi * Complex.I)) * ((p - 1 : ℕ) : ℂ) /
            (2 * Real.pi * Complex.I) := by rw [hm]
        _ = (m : ℂ) * ((p - 1 : ℕ) : ℂ) := by field_simp [hpi]
    have hl_int : (l : ℤ) = ((p - 1 : ℕ) : ℤ) * m := by
      have h : (l : ℤ) = m * (p - 1 : ℕ) := Int.cast_injective hm_int
      linarith
    exact Int.natCast_dvd.mp ⟨m, hl_int⟩

private lemma omegaP_sub_one_star (p : ℕ) :
    star (omegaP (p - 1)) = (omegaP (p - 1))⁻¹ := by
  rw [omegaP_def, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal,
    Complex.conj_natCast]
  ring

private lemma omegaP_sub_one_ne_zero (p : ℕ) : omegaP (p - 1) ≠ 0 := by
  rw [omegaP_def]
  exact Complex.exp_ne_zero _

/-- Orthonormality of `multFourierVec p x₀` for any prime $p$. -/
lemma orthonormal_multFourierVec (p : ℕ) [Fact (Nat.Prime p)] (x₀ : ZMod p) :
    Orthonormal ℂ (multFourierVec p x₀) := by
  have hp_prime : Nat.Prime p := Fact.out
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  have hcard_u : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp_prime]
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp_prime.one_lt
  have hp1_ne : p - 1 ≠ 0 := hp1_pos.ne'
  have : NeZero (p - 1) := ⟨hp1_ne⟩
  have hζ := isPrimitiveRoot_omegaP_sub_one p
  have hpow : omegaP (p - 1) ^ (p - 1) = 1 := hζ.pow_eq_one
  have hsqrt_sq :
      star ((Real.sqrt ((p - 1 : ℕ)) : ℂ)⁻¹) * ((Real.sqrt ((p - 1 : ℕ)) : ℂ)⁻¹) =
        (((p - 1 : ℕ) : ℂ)⁻¹) := by
    rw [RCLike.star_def, map_inv₀, Complex.conj_ofReal, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_inv, Complex.ofReal_natCast]
  let shiftEquiv : { r : ZMod p // r ≠ x₀ } ≃ (ZMod p)ˣ :=
    { toFun := fun r ↦ Units.mk0 (r.1 - x₀) (sub_ne_zero.mpr r.2)
      invFun := fun u ↦ ⟨(u : ZMod p) + x₀, fun h ↦
        u.ne_zero (by linear_combination h)⟩
      left_inv := fun r ↦ Subtype.ext (sub_add_cancel r.1 x₀)
      right_inv := fun u ↦ Units.ext (add_sub_cancel_right (u : ZMod p) x₀) }
  let dlogEquiv : (ZMod p)ˣ ≃ ZMod (p - 1) :=
    Additive.ofMul.trans (dlogAdd p).toEquiv
  rw [orthonormal_iff_ite]
  intro m₁ m₂
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  by_cases hm₁ : m₁ = 0 <;> by_cases hm₂ : m₂ = 0
  · subst hm₁ hm₂
    simp [Finset.sum_ite_eq']
  · subst hm₁
    rw [ite_eq_right (Ne.symm hm₂)]
    rw [Finset.sum_eq_single x₀]
    · simp [multFourierVec_zero_apply, multFourierVec_ne_zero_apply p x₀ hm₂]
    · intro r _ hr
      simp [multFourierVec_zero_apply, hr]
    · intro h; exact absurd (Finset.mem_univ x₀) h
  · subst hm₂
    rw [ite_eq_right hm₁]
    rw [Finset.sum_eq_single x₀]
    · simp [multFourierVec_zero_apply, multFourierVec_ne_zero_apply p x₀ hm₁]
    · intro r _ hr
      simp [multFourierVec_zero_apply, hr]
    · intro h; exact absurd (Finset.mem_univ x₀) h
  · have hsub_sum :
        (∑ r : { r : ZMod p // r ≠ x₀ },
          (multFourierVec p x₀ m₂).ofLp r.1 *
            star ((multFourierVec p x₀ m₁).ofLp r.1)) =
        ∑ r ∈ Finset.univ.erase x₀,
          (multFourierVec p x₀ m₂).ofLp r *
            star ((multFourierVec p x₀ m₁).ofLp r) :=
      Finset.sum_bij
        (fun r _ ↦ r.1)
        (fun r _ ↦ Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun r hr ↦ ⟨⟨r, (Finset.mem_erase.mp hr).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    change (∑ r ∈ Finset.univ,
      (multFourierVec p x₀ m₂).ofLp r *
        star ((multFourierVec p x₀ m₁).ofLp r)) = _
    rw [← Finset.sum_erase_add Finset.univ
      (fun r ↦ (multFourierVec p x₀ m₂).ofLp r *
        star ((multFourierVec p x₀ m₁).ofLp r))
      (Finset.mem_univ x₀), ← hsub_sum]
    have hx₀_zero :
        (multFourierVec p x₀ m₂).ofLp x₀ *
          star ((multFourierVec p x₀ m₁).ofLp x₀) = 0 := by
      simp [multFourierVec_ne_zero_apply p x₀ hm₂]
    rw [hx₀_zero, add_zero]
    have hterm : ∀ r : { r : ZMod p // r ≠ x₀ },
        (multFourierVec p x₀ m₂).ofLp r.1 *
          star ((multFourierVec p x₀ m₁).ofLp r.1) =
        (((p - 1 : ℕ) : ℂ)⁻¹) *
          (omegaP (p - 1) ^ (dlogAdd p (Additive.ofMul (shiftEquiv r))).val) ^
            ((m₂.val : ℤ) - (m₁.val : ℤ)) := fun r ↦ by
      simp only [multFourierVec_ne_zero_apply p x₀ hm₁,
        multFourierVec_ne_zero_apply p x₀ hm₂, r.2, ↓reduceDIte, star_mul, star_pow,
        omegaP_sub_one_star]
      set d := (dlogAdd p (Additive.ofMul (shiftEquiv r))).val
      have hz_ne : omegaP (p - 1) ^ d ≠ 0 := pow_ne_zero d (omegaP_sub_one_ne_zero p)
      have h1 : omegaP (p - 1) ^ (m₂.val * d) =
          (omegaP (p - 1) ^ d) ^ (m₂.val : ℤ) := by
        rw [zpow_natCast, mul_comm, pow_mul]
      have h2 : ((omegaP (p - 1))⁻¹) ^ (m₁.val * d) =
          ((omegaP (p - 1) ^ d) ^ (m₁.val : ℤ))⁻¹ := by
        rw [zpow_natCast, inv_pow, mul_comm, pow_mul]
      calc (((Real.sqrt ((p - 1 : ℕ)) : ℂ)⁻¹) * omegaP (p - 1) ^ (m₂.val * d)) *
              (((omegaP (p - 1))⁻¹) ^ (m₁.val * d) *
                star ((Real.sqrt ((p - 1 : ℕ)) : ℂ)⁻¹))
          = (star ((Real.sqrt ((p - 1 : ℕ)) : ℂ)⁻¹) *
              ((Real.sqrt ((p - 1 : ℕ)) : ℂ)⁻¹)) *
              (omegaP (p - 1) ^ (m₂.val * d) * ((omegaP (p - 1))⁻¹) ^ (m₁.val * d)) := by ring
        _ = (((p - 1 : ℕ) : ℂ)⁻¹) *
              ((omegaP (p - 1) ^ d) ^ (m₂.val : ℤ) *
                ((omegaP (p - 1) ^ d) ^ (m₁.val : ℤ))⁻¹) := by rw [hsqrt_sq, h1, h2]
        _ = (((p - 1 : ℕ) : ℂ)⁻¹) *
              (omegaP (p - 1) ^ d) ^ ((m₂.val : ℤ) - (m₁.val : ℤ)) := by
            rw [← div_eq_mul_inv, ← zpow_sub₀ hz_ne]
    simp_rw [hterm, ← Finset.mul_sum]
    have hbij1 :
        (∑ r : { r : ZMod p // r ≠ x₀ },
          (omegaP (p - 1) ^ (dlogAdd p (Additive.ofMul (shiftEquiv r))).val) ^
            ((m₂.val : ℤ) - (m₁.val : ℤ))) =
        ∑ u : (ZMod p)ˣ,
          (omegaP (p - 1) ^ (dlogAdd p (Additive.ofMul u)).val) ^
            ((m₂.val : ℤ) - (m₁.val : ℤ)) :=
      Equiv.sum_comp shiftEquiv
        (fun u : (ZMod p)ˣ ↦
          (omegaP (p - 1) ^ (dlogAdd p (Additive.ofMul u)).val) ^
            ((m₂.val : ℤ) - (m₁.val : ℤ)))
    have hbij2 :
        (∑ u : (ZMod p)ˣ,
          (omegaP (p - 1) ^ (dlogAdd p (Additive.ofMul u)).val) ^
            ((m₂.val : ℤ) - (m₁.val : ℤ))) =
        ∑ d : ZMod (p - 1),
          (omegaP (p - 1) ^ d.val) ^ ((m₂.val : ℤ) - (m₁.val : ℤ)) :=
      Equiv.sum_comp dlogEquiv
        (fun d : ZMod (p - 1) ↦ (omegaP (p - 1) ^ d.val) ^ ((m₂.val : ℤ) - (m₁.val : ℤ)))
    rw [hbij1, hbij2]
    by_cases hm : m₁ = m₂
    · subst hm
      simp
    · rw [ite_eq_right hm]
      set α : ℂ := omegaP (p - 1) ^ ((m₂.val : ℤ) - (m₁.val : ℤ))
      have hα_pow : α ^ (p - 1) = 1 := by
        dsimp only [α]
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hpow, one_zpow]
      have hα_ne_one : α ≠ 1 := by
        intro h1
        have hdiff_ne : (m₂.val : ℤ) - (m₁.val : ℤ) ≠ 0 :=
          sub_ne_zero.mpr (fun h ↦ hm (ZMod.val_injective p (Int.ofNat_inj.mp h)).symm)
        have hlt1 : m₁.val < p := ZMod.val_lt m₁
        have hlt2 : m₂.val < p := ZMod.val_lt m₂
        have hm₁_pos : 0 < m₁.val :=
          Nat.pos_of_ne_zero fun h ↦ hm₁ (ZMod.val_injective p (h.trans ZMod.val_zero.symm))
        have hm₂_pos : 0 < m₂.val :=
          Nat.pos_of_ne_zero fun h ↦ hm₂ (ZMod.val_injective p (h.trans ZMod.val_zero.symm))
        have habs : ((m₂.val : ℤ) - (m₁.val : ℤ)).natAbs < p - 1 := by omega
        have habs_pos : 0 < ((m₂.val : ℤ) - (m₁.val : ℤ)).natAbs :=
          Int.natAbs_pos.mpr hdiff_ne
        have hpow_abs : omegaP (p - 1) ^ ((m₂.val : ℤ) - (m₁.val : ℤ)).natAbs = 1 := by
          rcases Int.natAbs_eq ((m₂.val : ℤ) - (m₁.val : ℤ)) with hpos | hneg
          · have hcast : ((m₂.val : ℤ) - (m₁.val : ℤ)) =
                (((m₂.val : ℤ) - (m₁.val : ℤ)).natAbs : ℤ) := hpos
            dsimp only [α] at h1
            rw [hcast, zpow_natCast] at h1
            exact h1
          · have hcast : ((m₂.val : ℤ) - (m₁.val : ℤ)) =
                -(((m₂.val : ℤ) - (m₁.val : ℤ)).natAbs : ℤ) := hneg
            dsimp only [α] at h1
            rw [hcast, zpow_neg, zpow_natCast, inv_eq_one] at h1
            exact h1
        have hdvd : (p - 1) ∣ ((m₂.val : ℤ) - (m₁.val : ℤ)).natAbs :=
          hζ.dvd_of_pow_eq_one _ hpow_abs
        exact Nat.not_dvd_of_pos_of_lt habs_pos habs hdvd
      have hsum_range :
          (∑ d : ZMod (p - 1), (omegaP (p - 1) ^ d.val) ^ ((m₂.val : ℤ) - (m₁.val : ℤ))) =
            ∑ d ∈ Finset.range (p - 1), α ^ d := by
        refine Finset.sum_bij (fun d _ ↦ d.val)
          (fun d _ ↦ Finset.mem_range.mpr (ZMod.val_lt d))
          (fun _ _ _ _ h ↦ ZMod.val_injective (p - 1) h)
          (fun k hk ↦ ⟨(k : ZMod (p - 1)), Finset.mem_univ _,
            ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
          (fun d _ ↦ ?_)
        dsimp only [α]
        rw [← zpow_natCast, ← zpow_mul, mul_comm (d.val : ℤ), zpow_mul, zpow_natCast]
      have hgeom : (α - 1) * ∑ d ∈ Finset.range (p - 1), α ^ d = 0 := by
        rw [mul_comm, geom_sum_mul, hα_pow, sub_self]
      rw [hsum_range, (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hα_ne_one), mul_zero]

/-- Orthonormal eigenbasis `multFourierBasis p x₀` of `permUnitary (affPerm p μ l)` on
`EuclideanSpace ℂ (ZMod p)` for $\mu \ne 1$, centered at $x_0 = \mathrm{affFixedPoint}\,p\,\mu\,l$.
-/
noncomputable def multFourierBasis (p : ℕ) [Fact (Nat.Prime p)] (x₀ : ZMod p) :
    OrthonormalBasis (ZMod p) ℂ (EuclideanSpace ℂ (ZMod p)) :=
  mkOrthonormalBasisOfCard (orthonormal_multFourierVec p x₀) (by simp [ZMod.card])

@[simp]
lemma multFourierBasis_apply (p : ℕ) [Fact (Nat.Prime p)] (x₀ m : ZMod p) :
    multFourierBasis p x₀ m = multFourierVec p x₀ m :=
  mkOrthonormalBasisOfCard_apply (orthonormal_multFourierVec p x₀) (by simp [ZMod.card]) m

/-- Eigenvector property of `multFourierBasis p (affFixedPoint p μ l)` under
`permUnitary (affPerm p μ l)` for $\mu \ne 1$:
- $m = 0$ has eigenvalue $1$;
- $m \ne 0$ has eigenvalue
  $\omega_{p-1}^{m.\mathrm{val} \cdot \mathrm{dlog}(\mu^{-1}).\mathrm{val}}$. -/
theorem permUnitary_affPerm_dilation_eigenvector (p : ℕ) [Fact (Nat.Prime p)]
    {μ : (ZMod p)ˣ} (hμ : μ ≠ 1) (l m : ZMod p) :
    permUnitary (affPerm p μ l) (multFourierBasis p (affFixedPoint p μ l) m) =
      (if m = 0 then (1 : ℂ)
       else omegaP (p - 1) ^ (m.val * (dlogAdd p (Additive.ofMul μ⁻¹)).val)) •
        multFourierBasis p (affFixedPoint p μ l) m := by
  have hp_prime : Nat.Prime p := Fact.out
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  have hp1_ne : p - 1 ≠ 0 := (Nat.sub_pos_of_lt hp_prime.one_lt).ne'
  have : NeZero (p - 1) := ⟨hp1_ne⟩
  have hpow : omegaP (p - 1) ^ (p - 1) = 1 := (isPrimitiveRoot_omegaP_sub_one p).pow_eq_one
  set x₀ := affFixedPoint p μ l
  have hfix : affPerm p μ l x₀ = x₀ := (affPerm_fixedPoint_iff p hμ l x₀).mpr rfl
  have hfix_symm : (affPerm p μ l).symm x₀ = x₀ := (Equiv.symm_apply_eq _).mpr hfix.symm
  ext k
  simp only [multFourierBasis_apply, permUnitary_apply, Equiv.Perm.inv_def,
    PiLp.smul_apply, smul_eq_mul]
  by_cases hm : m = 0
  · subst hm
    simp only [multFourierVec_zero_apply, ↓reduceIte, one_mul]
    have hiff : (affPerm p μ l).symm k = x₀ ↔ k = x₀ := by
      rw [Equiv.symm_apply_eq, hfix]
    simp only [hiff]
  · simp only [hm, ↓reduceIte, multFourierVec_ne_zero_apply p x₀ hm]
    have hiff : (affPerm p μ l).symm k = x₀ ↔ k = x₀ := by
      rw [Equiv.symm_apply_eq, hfix]
    by_cases hk : k = x₀
    · subst hk
      simp [hfix_symm]
    · have hk' : (affPerm p μ l).symm k ≠ x₀ := fun h ↦ hk (hiff.mp h)
      rw [dite_eq_right hk', dite_eq_right hk]
      have hrel :
          Units.mk0 ((affPerm p μ l).symm k - x₀) (sub_ne_zero.mpr hk') =
            μ⁻¹ * Units.mk0 (k - x₀) (sub_ne_zero.mpr hk) := by
        ext
        simp only [Units.val_mk0, Units.val_mul, affPerm_symm_apply]
        have hx₀_inv : ((μ⁻¹ : (ZMod p)ˣ) : ZMod p) * (x₀ - l) = x₀ := hfix_symm
        calc ((μ⁻¹ : (ZMod p)ˣ) : ZMod p) * (k - l) - x₀
            = ((μ⁻¹ : (ZMod p)ˣ) : ZMod p) * (k - l) -
                ((μ⁻¹ : (ZMod p)ˣ) : ZMod p) * (x₀ - l) := by rw [hx₀_inv]
          _ = ((μ⁻¹ : (ZMod p)ˣ) : ZMod p) * (k - x₀) := by ring
      have hdlog :
          dlogAdd p (Additive.ofMul (Units.mk0 ((affPerm p μ l).symm k - x₀)
            (sub_ne_zero.mpr hk'))) =
          dlogAdd p (Additive.ofMul μ⁻¹) +
            dlogAdd p (Additive.ofMul (Units.mk0 (k - x₀) (sub_ne_zero.mpr hk))) := by
        rw [hrel, ofMul_mul, map_add]
      rw [hdlog, mul_comm m.val, pow_mul, TauCeti.pow_val_add hpow, mul_pow,
        ← pow_mul, ← pow_mul, mul_comm _ m.val, mul_comm _ m.val]
      ring

/-- **Multiplicative Discrete-Logarithm Fourier Transform Formula** (unnumbered display,
lines 606–618):
for any Hermitian kernel `φ` and dilation bisection $g = (\mu, l)$ with $\mu \ne 1$,
$$p \, F_\varphi(\mu, l) = \langle \psi_0, \Phi \psi_0 \rangle +
  \sum_{m \ne 0} \omega_{p-1}^{m.\mathrm{val} \cdot \mathrm{dlog}(\mu^{-1}).\mathrm{val}}
  \langle \psi_m, \Phi \psi_m \rangle,$$
where $\{\psi_m\}$ is `multFourierBasis p (affFixedPoint p μ l)`. -/
theorem aff_radon_dilation_dlog_dft (p : ℕ) [Fact (Nat.Prime p)]
    {φ : L2PairGroupoid (ZMod p)} (hφ : (toMatrix φ).IsHermitian)
    {μ : (ZMod p)ˣ} (hμ : μ ≠ 1) (l : ZMod p) :
    (p : ℂ) * radonMap φ ((pairGroupoidBisectionEquiv (ZMod p)).symm (affPerm p μ l)) =
      ∑ m : ZMod p,
        (if m = 0 then (1 : ℂ)
         else omegaP (p - 1) ^ (m.val * (dlogAdd p (Additive.ofMul μ⁻¹)).val)) *
          ⟪multFourierBasis p (affFixedPoint p μ l) m,
            (toMatrix φ).toEuclideanLin (multFourierBasis p (affFixedPoint p μ l) m)⟫_ℂ := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
  rw [radonMap_eq_sum_eigenbasis hφ _ (multFourierBasis p (affFixedPoint p μ l))
    (fun m ↦ if m = 0 then (1 : ℂ)
      else omegaP (p - 1) ^ (m.val * (dlogAdd p (Additive.ofMul μ⁻¹)).val))
    (fun m ↦ by
      rw [(pairGroupoidBisectionEquiv (ZMod p)).apply_symm_apply]
      exact permUnitary_affPerm_dilation_eigenvector p hμ l m)]
  rw [ZMod.card, ← mul_assoc, mul_inv_cancel₀ hp_ne, one_mul]

end AffineDFT

/-! ### 4. Non-MUB Witness for the $p + 1$ Affine Eigenbases (Erratum 5a) -/

section AffineNonMUB

/-- The $p + 1$ affine orthonormal bases of `EuclideanSpace ℂ (ZMod p)` (Eq. (57), line 620),
indexed by `Option (ZMod p)`:
- `none`: the translation eigenbasis `invFourierBasis p`;
- `some x₀`: the dilation eigenbasis `multFourierBasis p x₀` associated to fixed point $x_0$. -/
noncomputable def affEigenbases (p : ℕ) [Fact (Nat.Prime p)] :
    Option (ZMod p) → OrthonormalBasis (ZMod p) ℂ (EuclideanSpace ℂ (ZMod p))
  | none => invFourierBasis p
  | some x₀ => multFourierBasis p x₀

@[simp]
lemma affEigenbases_none (p : ℕ) [Fact (Nat.Prime p)] :
    affEigenbases p none = invFourierBasis p := by rfl

@[simp]
lemma affEigenbases_some (p : ℕ) [Fact (Nat.Prime p)] (x₀ : ZMod p) :
    affEigenbases p (some x₀) = multFourierBasis p x₀ := by rfl

/-- **Erratum 5a**: For every prime $p$, the $p + 1$ affine eigenbases `affEigenbases p` fail
mutual unbiasedness because for $x_0 = 0 \ne 1 = x_1$, the $m = 0$ eigenvectors $\delta_0$ and
$\delta_1$ are orthogonal:
$|\langle B_{\mathrm{some}\,0}(0), B_{\mathrm{some}\,1}(0) \rangle|^2 = 0 \ne 1/p$. -/
theorem not_isMutuallyUnbiased_aff (p : ℕ) [Fact (Nat.Prime p)] :
    ¬ IsMutuallyUnbiased
      (fun a : Fin (p + 1) ↦
        reindexZModBasis (affEigenbases p ((optionZModEquivFin p).symm a))) := by
  have hp_prime : Nat.Prime p := Fact.out
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  have h01_zmod : (0 : ZMod p) ≠ 1 := zero_ne_one
  let a₀ : Fin (p + 1) := optionZModEquivFin p (some 0)
  let a₁ : Fin (p + 1) := optionZModEquivFin p (some 1)
  have ha_ne : a₀ ≠ a₁ := fun h ↦ by
    have hsome : (some (0 : ZMod p) : Option (ZMod p)) = some 1 :=
      (optionZModEquivFin p).injective h
    exact h01_zmod (Option.some.inj hsome)
  rw [isMutuallyUnbiased_iff]
  push Not
  refine ⟨a₀, a₁, ha_ne, (ZMod.finEquiv p).symm 0, (ZMod.finEquiv p).symm 0, ?_⟩
  have hinner :
      ⟪reindexZModBasis (affEigenbases p ((optionZModEquivFin p).symm a₀))
          ((ZMod.finEquiv p).symm 0),
        reindexZModBasis (affEigenbases p ((optionZModEquivFin p).symm a₁))
          ((ZMod.finEquiv p).symm 0)⟫_ℂ = 0 := by
    simp only [a₀, a₁, Equiv.symm_apply_apply, affEigenbases_some, reindexZModBasis_apply,
      LinearIsometryEquiv.inner_map_map, multFourierBasis_apply]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp only [multFourierVec, WithLp.ofLp_toLp]
    by_cases hr0 : r = 0
    · subst hr0
      simp [h01_zmod]
    · simp [hr0]
  rw [hinner, norm_zero, sq, zero_mul]
  exact ne_of_lt (one_div_pos.mpr (Nat.cast_pos.mpr hp_prime.pos))

end AffineNonMUB

attribute [nolint defsWithUnderscore] affEigenbases affElem affElemEquiv affFixedPoint affPerm
  affSubgroup dlogAdd instFintypeAffSubgroup invFourierBasis invFourierVec multFourierBasis
  multFourierVec primitiveRootUnits

end Papers.arxiv_2205_00170
