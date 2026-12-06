module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, Thomas Karam,
   "Equidistribution of high-rank polynomials with variables restricted to subsets of
   $\mathbb{F}_p$", arXiv:2209.04932, https://arxiv.org/abs/2209.04932. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.MvPolynomial.CommRing
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Core Definitions for Equidistribution of High-Rank Polynomials on Restricted Alphabets

Foundational definitions and API lemmas for Gowers and Karam, *Equidistribution of high-rank
polynomials with variables restricted to subsets of $\mathbb{F}_p$* (`arXiv:2209.04932`).

## Main declarations

- Additive characters: `charOf`, `norm_charOf`, `star_charOf`, `charOf_ne_one_of_ne_zero`,
  `sum_charOf_eq_zero`, `sum_charOf_eq_ite`, `sum_charOf_mul_eq_ite`, `sum_charOf_mul_star_eq_ite`.
- Finite PMF algebra and density: `sum_pmf_toReal_eq_one`, `pmfUniformFinset`, `pmfUniform`,
  `pmfNeg`, `pmfAdd`, `pmfSub`, `pmfNsmul`, `pmfPi`, `pmfPow`, `iterSumset`, `pmfDensity`,
  `pmfAdd_comm`, `pmfAdd_assoc`, `pmfPow_add`, `pmfPow_nsmul`, `pmfDensity_uniform`,
  `pmfDensity_add_ge_mul`, `pmfDensity_nsmul_ge_pow`.
- Bias: `biasCharSet`, `biasCharPMF`, `biasSet`, `biasPMF`, `biasMultilinearSet`,
  `biasMultilinearPMF`, `biasUniform`, `biasSet_eq_biasPMF_uniform`,
  `biasMultilinearSet_eq_biasMultilinearPMF_uniform`, `norm_biasSet_le_one`, `norm_biasPMF_le_one`,
  `norm_biasMultilinearPMF_le_one`, `norm_biasUniform_le_one`, `biasPMF_sum`, `biasSet_sum`,
  `biasUniform_pi_sum`, `biasSet_congr`.
- Polynomial rank: `HasPolyRankDegLe`, `polyRankDeg`, `AgreesOn`, `polyRankDegOn`, `polyRank`,
  `polyRankOn`, `polyRankOnRaw`, `hasPolyRankDegLe_of_totalDegree_le`,
  `hasPolyRankDegLe_polyRankDeg`, `polyRankDeg_le_iff`, `polyRankDeg_one_eq_card_support`,
  `polyRankDeg_add_le`, `polyRankDeg_of_totalDegree_lt`, `polyRankDegOn_le_polyRankOn_add_one`,
  `polyRankDegOn_le_polyRankOn_of_not_const`.
- Weighted box norms: `boxNormFourth`, `boxNorm`, `boxNormFourth_im_eq_zero`,
  `boxNormFourth_re_nonneg`, `boxNorm_nonneg`, `boxNorm_pow_four`.

## Source correspondence

Source file: `main.tex` (`arXiv:2209.04932`):
- Definition `\label{bias of a function}`: `charOf`, `biasCharSet`, `biasCharPMF`, `biasSet`,
  `biasPMF`, `biasMultilinearSet`, `biasMultilinearPMF`, `biasUniform`.
- Definition `\label{rank of a polynomial}`: `HasPolyRankDegLe`, `polyRankDeg`, `AgreesOn`,
  `polyRankDegOn`, `polyRank`, `polyRankOn`, `polyRankOnRaw`.
- Weighted box norm definition (Section 2): `boxNormFourth`, `boxNorm`.
- Distribution convolution and set density (Section 3): `pmfNeg`, `pmfAdd`, `pmfSub`, `pmfNsmul`,
  `pmfPi`, `pmfPow`, `iterSumset`, `pmfDensity`.

## Formalization notes

Definition `\label{rank of a polynomial}` defines $\mathrm{rk}_S P$ without bounding
$\deg P' \le \deg P$ (recorded as `polyRankOnRaw`); `polyRankOn` adds $\deg P' \le \deg P$. For
$d \ge 2$ and $P$ agreeing on $S^n$ with a nonzero constant, `polyRankOn S P = 0` while
`polyRankDegOn d S P = 1`; the sharp bounds are `polyRankDegOn_le_polyRankOn_add_one` and
`polyRankDegOn_le_polyRankOn_of_not_const`.
-/

public section

open scoped BigOperators ENNReal Pointwise

namespace Papers.arxiv_2209_04932

/-! ### Additive characters on `ZMod p` -/

section AddChars

/-- The additive character $x \mapsto \exp(2\pi i t x / p)$ on $\mathbb{Z}/p\mathbb{Z}$. -/
noncomputable def charOf (p : ℕ) [NeZero p] (t : ZMod p) : AddChar (ZMod p) ℂ :=
  AddChar.mulShift (ZMod.stdAddChar (N := p)) t

lemma charOf_def (p : ℕ) [NeZero p] (t : ZMod p) :
    charOf p t = AddChar.mulShift (ZMod.stdAddChar (N := p)) t := by rfl

@[simp] lemma charOf_apply (p : ℕ) [NeZero p] (t x : ZMod p) :
    charOf p t x = ZMod.stdAddChar (t * x) := by rfl

@[simp] lemma charOf_zero_left (p : ℕ) [NeZero p] : charOf p 0 = 1 := AddChar.mulShift_zero _

lemma charOf_add_left (p : ℕ) [NeZero p] (t s x : ZMod p) :
    charOf p (t + s) x = charOf p t x * charOf p s x := by simp [add_mul, AddChar.map_add_eq_mul]

lemma charOf_mul_left (p : ℕ) [NeZero p] (t a x : ZMod p) :
    charOf p (t * a) x = charOf p t (a * x) := by simp [mul_assoc]

lemma charOf_sum {p : ℕ} [NeZero p] {ι : Type*} (s : Finset ι) (t : ZMod p) (f : ι → ZMod p) :
    charOf p t (∑ i ∈ s, f i) = ∏ i ∈ s, charOf p t (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

lemma norm_charOf (p : ℕ) [NeZero p] (t x : ZMod p) : ‖charOf p t x‖ = 1 := by
  rw [charOf_apply, ZMod.stdAddChar_apply]; exact Circle.norm_coe _

lemma star_charOf (p : ℕ) [NeZero p] (t x : ZMod p) :
    starRingEnd ℂ (charOf p t x) = charOf p t (-x) := by
  rw [charOf_apply, charOf_apply, mul_neg, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply,
    AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

lemma charOf_ne_one_of_ne_zero {p : ℕ} [NeZero p] {t : ZMod p} (ht : t ≠ 0) :
    charOf p t ≠ 1 := ZMod.isPrimitive_stdAddChar p ht

/-- The sum of a nontrivial character `charOf p t` over $\mathbb{Z}/p\mathbb{Z}$ vanishes. -/
theorem sum_charOf_eq_zero {p : ℕ} [NeZero p] {t : ZMod p} (ht : t ≠ 0) :
    ∑ x : ZMod p, charOf p t x = 0 :=
  AddChar.sum_eq_zero_of_ne_one (charOf_ne_one_of_ne_zero ht)

/-- Orthogonality evaluation of $\sum_{x \in \mathbb{Z}/p\mathbb{Z}} \chi_t(x)$. -/
theorem sum_charOf_eq_ite {p : ℕ} [NeZero p] (t : ZMod p) :
    ∑ x : ZMod p, charOf p t x = if t = 0 then (p : ℂ) else 0 := by
  by_cases ht : t = 0
  · subst ht; simp
  · rw [ite_eq_right ht, sum_charOf_eq_zero ht]

/-- Orthogonality evaluation of $\sum_{x \in \mathbb{Z}/p\mathbb{Z}} \chi_t(a x)$. -/
theorem sum_charOf_mul_eq_ite {p : ℕ} [NeZero p] (t a : ZMod p) :
    ∑ x : ZMod p, charOf p t (a * x) = if t * a = 0 then (p : ℂ) else 0 := by
  simpa only [charOf_mul_left] using sum_charOf_eq_ite (p := p) (t * a)

/-- Inner-product orthogonality for `charOf` on $\mathbb{Z}/p\mathbb{Z}$. -/
theorem sum_charOf_mul_star_eq_ite {p : ℕ} [NeZero p] (t s : ZMod p) :
    ∑ x : ZMod p, charOf p t x * starRingEnd ℂ (charOf p s x) = if t = s then (p : ℂ) else 0 := by
  have h : ∀ x : ZMod p, charOf p t x * starRingEnd ℂ (charOf p s x) = charOf p (t - s) x :=
    fun x ↦ by
      rw [star_charOf, charOf_apply, charOf_apply, charOf_apply, ← AddChar.map_add_eq_mul]
      congr 1; ring
  simp_rw [h, sum_charOf_eq_ite, sub_eq_zero]

/-- Every complex-valued additive character on $\mathbb{Z}/p\mathbb{Z}$ equals `charOf p t` for
some $t \in \mathbb{Z}/p\mathbb{Z}$. -/
theorem exists_charOf_eq {p : ℕ} [NeZero p] (χ : AddChar (ZMod p) ℂ) :
    ∃ t : ZMod p, χ = charOf p t := by
  have hsum : ∑ t : ZMod p, ∑ x : ZMod p, (χ * charOf p (-t)) x = (p : ℂ) := by
    rw [Finset.sum_comm]
    have hterm : ∀ x : ZMod p,
        ∑ t : ZMod p, (χ * charOf p (-t)) x = if x = 0 then (p : ℂ) else 0 := fun x ↦ by
      have hrewrite : ∀ t : ZMod p, (χ * charOf p (-t)) x = χ x * charOf p (-x) t := fun t ↦ by
        simp only [mul_apply, charOf_apply]
        congr 2; ring
      simp_rw [hrewrite, ← Finset.mul_sum, sum_charOf_eq_ite, neg_eq_zero]
      by_cases hx : x = 0
      · subst hx; simp
      · simp [hx]
    simp_rw [hterm]
    simp
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hex : ∃ t : ZMod p, ∑ x : ZMod p, (χ * charOf p (-t)) x ≠ 0 := by
    by_contra! hall
    exact hp0 (hsum.symm.trans (Finset.sum_eq_zero fun t _ ↦ hall t))
  obtain ⟨t, ht⟩ := hex
  refine ⟨t, ?_⟩
  have hmul_one : χ * charOf p (-t) = 1 := by
    by_contra hne
    exact ht (AddChar.sum_eq_zero_of_ne_one hne)
  ext x
  have hx : χ x * charOf p (-t) x = 1 := by simpa using congrArg (fun ψ ↦ ψ x) hmul_one
  have hinv : charOf p (-t) x * charOf p t x = 1 := by
    rw [← charOf_add_left, neg_add_cancel, charOf_zero_left]; rfl
  calc
    χ x = χ x * (charOf p (-t) x * charOf p t x) := by rw [hinv, mul_one]
    _ = (χ x * charOf p (-t) x) * charOf p t x := by ring
    _ = charOf p t x := by rw [hx, one_mul]

/-- Every nontrivial additive character $\chi : \mathbb{Z}/p\mathbb{Z} \to \mathbb{C}$ equals
`charOf p t` for some nonzero $t \in \mathbb{Z}/p\mathbb{Z}$. -/
theorem exists_charOf_eq_of_ne_one {p : ℕ} [NeZero p] {χ : AddChar (ZMod p) ℂ} (hχ : χ ≠ 1) :
    ∃ t : ZMod p, t ≠ 0 ∧ χ = charOf p t := by
  obtain ⟨t, rfl⟩ := exists_charOf_eq χ
  exact ⟨t, fun ht ↦ hχ (by subst ht; exact charOf_zero_left p), rfl⟩

end AddChars

/-! ### Finite PMF convolution, product distributions, and density -/

section PMFAlgebra

lemma sum_pmf_toReal_eq_one {G : Type*} [Fintype G] (D : PMF G) :
    ∑ x : G, (D x).toReal = 1 := PMF.sum_toReal_eq_one D

/-- The uniform probability mass function supported on a nonempty finite set `S`. -/
noncomputable def pmfUniformFinset {α : Type*} (S : Finset α) (hS : S.Nonempty) : PMF α := by
  classical
  refine PMF.ofFinset (fun x ↦ if x ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0) S ?_ (fun _ hx ↦
    ite_eq_right hx)
  rw [Finset.sum_congr rfl (fun _ hx ↦ ite_eq_left hx), Finset.sum_const, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hS.card_pos.ne') (ENNReal.natCast_ne_top _)

lemma pmfUniformFinset_apply_of_mem {α : Type*} {S : Finset α} (hS : S.Nonempty) {x : α}
    (hx : x ∈ S) : pmfUniformFinset S hS x = (S.card : ℝ≥0∞)⁻¹ := by
  classical simp [pmfUniformFinset, hx]

lemma pmfUniformFinset_apply_of_notMem {α : Type*} {S : Finset α} (hS : S.Nonempty) {x : α}
    (hx : x ∉ S) : pmfUniformFinset S hS x = 0 := by
  classical simp [pmfUniformFinset, hx]

lemma pmfUniformFinset_toReal_of_mem {α : Type*} {S : Finset α} (hS : S.Nonempty) {x : α}
    (hx : x ∈ S) : (pmfUniformFinset S hS x).toReal = (S.card : ℝ)⁻¹ := by
  rw [pmfUniformFinset_apply_of_mem hS hx, ENNReal.toReal_inv, ENNReal.toReal_natCast]

lemma pmfUniformFinset_toReal_of_notMem {α : Type*} {S : Finset α} (hS : S.Nonempty) {x : α}
    (hx : x ∉ S) : (pmfUniformFinset S hS x).toReal = 0 := by
  rw [pmfUniformFinset_apply_of_notMem hS hx, ENNReal.toReal_zero]

/-- The uniform probability mass function on a nonempty finite type `G`. -/
noncomputable def pmfUniform (G : Type*) [Fintype G] [Nonempty G] : PMF G :=
  pmfUniformFinset Finset.univ Finset.univ_nonempty

@[simp] lemma pmfUniform_apply (G : Type*) [Fintype G] [Nonempty G] (x : G) :
    pmfUniform G x = (Fintype.card G : ℝ≥0∞)⁻¹ := by
  rw [pmfUniform, pmfUniformFinset_apply_of_mem _ (Finset.mem_univ x), Finset.card_univ]

lemma pmfUniform_toReal (G : Type*) [Fintype G] [Nonempty G] (x : G) :
    (pmfUniform G x).toReal = (Fintype.card G : ℝ)⁻¹ := by
  rw [pmfUniform_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

section Group

variable {G : Type*} [AddCommGroup G]

/-- The reflected distribution $-D$ on an additive abelian group, given by $(-D)(x) = D(-x)$. -/
noncomputable def pmfNeg (D : PMF G) : PMF G := D.map (fun x ↦ -x)
lemma pmfNeg_def (D : PMF G) : pmfNeg D = D.map (fun x ↦ -x) := by rfl

@[simp] lemma pmfNeg_apply (D : PMF G) (x : G) : pmfNeg D x = D (-x) := by
  classical
  rw [pmfNeg, PMF.map_apply]
  exact (tsum_eq_single (-x) fun y hy ↦ ite_eq_right fun h ↦ hy (by rw [← neg_neg y, ← h])).trans
    (by simp)

lemma pmfNeg_toReal (D : PMF G) (x : G) : (pmfNeg D x).toReal = (D (-x)).toReal := by
  rw [pmfNeg_apply]

/-- The convolution $D_1 + D_2$ of two probability distributions on an additive abelian group. -/
noncomputable def pmfAdd (D₁ D₂ : PMF G) : PMF G := D₁.bind (fun x ↦ D₂.map (fun y ↦ x + y))
lemma pmfAdd_def (D₁ D₂ : PMF G) :
    pmfAdd D₁ D₂ = D₁.bind (fun x ↦ D₂.map (fun y ↦ x + y)) := by rfl

lemma pmfAdd_apply [Fintype G] (D₁ D₂ : PMF G) (x : G) :
    pmfAdd D₁ D₂ x = ∑ y : G, D₁ y * D₂ (x - y) := by
  classical
  rw [pmfAdd, PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun y _ ↦ congrArg (D₁ y * ·) ?_
  rw [PMF.map_apply]
  exact (tsum_eq_single (x - y) fun z hz ↦ ite_eq_right fun h ↦ hz (eq_sub_of_add_eq' h.symm)).trans
    (by simp)

lemma pmfAdd_toReal [Fintype G] (D₁ D₂ : PMF G) (x : G) :
    (pmfAdd D₁ D₂ x).toReal = ∑ y : G, (D₁ y).toReal * (D₂ (x - y)).toReal := by
  rw [pmfAdd_apply, ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (D₁.apply_ne_top _)
    (D₂.apply_ne_top _)]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul

/-- Convolution of probability distributions on an additive abelian group is commutative. -/
theorem pmfAdd_comm (D₁ D₂ : PMF G) : pmfAdd D₁ D₂ = pmfAdd D₂ D₁ := by
  simp only [pmfAdd, ← PMF.bind_pure_comp]; rw [PMF.bind_comm]
  congr 1; ext x; congr 1; ext y; simp [Function.comp_def, add_comm]

/-- Convolution of probability distributions on an additive abelian group is associative. -/
theorem pmfAdd_assoc (D₁ D₂ D₃ : PMF G) :
    pmfAdd (pmfAdd D₁ D₂) D₃ = pmfAdd D₁ (pmfAdd D₂ D₃) := by
  simp only [pmfAdd, ← PMF.bind_pure_comp, PMF.bind_bind, Function.comp_def, PMF.pure_bind,
    add_assoc]

@[simp] lemma pmfAdd_pure_zero (D : PMF G) : pmfAdd D (PMF.pure 0) = D := by
  simp [pmfAdd, ← PMF.bind_pure_comp, Function.comp_def]
@[simp] lemma pure_zero_pmfAdd (D : PMF G) : pmfAdd (PMF.pure 0) D = D := by
  rw [pmfAdd_comm, pmfAdd_pure_zero]

/-- The difference convolution $D_1 - D_2 := D_1 + (-D_2)$ on an additive abelian group. -/
noncomputable def pmfSub (D₁ D₂ : PMF G) : PMF G := pmfAdd D₁ (pmfNeg D₂)
lemma pmfSub_def (D₁ D₂ : PMF G) : pmfSub D₁ D₂ = pmfAdd D₁ (pmfNeg D₂) := by rfl

lemma pmfSub_apply [Fintype G] (D₁ D₂ : PMF G) (x : G) :
    pmfSub D₁ D₂ x = ∑ y : G, D₁ y * D₂ (y - x) := by
  rw [pmfSub, pmfAdd_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [pmfNeg_apply, neg_sub]

lemma pmfSub_toReal [Fintype G] (D₁ D₂ : PMF G) (x : G) :
    (pmfSub D₁ D₂ x).toReal = ∑ y : G, (D₁ y).toReal * (D₂ (y - x)).toReal := by
  rw [pmfSub, pmfAdd_toReal]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [pmfNeg_toReal, neg_sub]

/-- The $m$-fold self-convolution of a probability distribution on an additive abelian group. -/
noncomputable def pmfNsmul : ℕ → PMF G → PMF G
  | 0, _ => PMF.pure 0
  | m + 1, D => pmfAdd D (pmfNsmul m D)

@[simp] lemma pmfNsmul_zero (D : PMF G) : pmfNsmul 0 D = PMF.pure 0 := by rfl
@[simp] lemma pmfNsmul_succ (m : ℕ) (D : PMF G) :
    pmfNsmul (m + 1) D = pmfAdd D (pmfNsmul m D) := by rfl
lemma pmfNsmul_one (D : PMF G) : pmfNsmul 1 D = D := by
  rw [pmfNsmul_succ, pmfNsmul_zero, pmfAdd_pure_zero]

end Group

/-- The independent product `PMF` on a finite dependent product type $\prod_{i} G_i$. -/
noncomputable def pmfPi {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, Fintype (G i)]
    (D : ∀ i, PMF (G i)) : PMF (∀ i, G i) := by
  classical
  refine PMF.ofFintype (fun x ↦ ∏ i, D i (x i)) ?_
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun i _ ↦ (tsum_fintype (fun y : G i ↦ D i y)).symm.trans (D i).tsum_coe

@[simp] lemma pmfPi_apply {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, Fintype (G i)]
    (D : ∀ i, PMF (G i)) (x : ∀ i, G i) : pmfPi D x = ∏ i, D i (x i) := by classical simp [pmfPi]

lemma pmfPi_toReal {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, Fintype (G i)]
    (D : ∀ i, PMF (G i)) (x : ∀ i, G i) : (pmfPi D x).toReal = ∏ i, (D i (x i)).toReal := by
  rw [pmfPi_apply, ENNReal.toReal_prod]

/-- The $n$-fold independent product distribution $D^n$ on `Fin n → G`. -/
noncomputable def pmfPow {G : Type*} [Fintype G] (n : ℕ) (D : PMF G) : PMF (Fin n → G) :=
  pmfPi (fun _ : Fin n ↦ D)
lemma pmfPow_def {G : Type*} [Fintype G] (n : ℕ) (D : PMF G) :
    pmfPow n D = pmfPi (fun _ : Fin n ↦ D) := by rfl

@[simp] lemma pmfPow_apply {G : Type*} [Fintype G] (n : ℕ) (D : PMF G) (x : Fin n → G) :
    pmfPow n D x = ∏ i : Fin n, D (x i) := pmfPi_apply (fun _ : Fin n ↦ D) x

lemma pmfPow_toReal {G : Type*} [Fintype G] (n : ℕ) (D : PMF G) (x : Fin n → G) :
    (pmfPow n D x).toReal = ∏ i : Fin n, (D (x i)).toReal := pmfPi_toReal (fun _ : Fin n ↦ D) x

/-- Product power commutes with convolution: $(D_1 + D_2)^n = D_1^n + D_2^n$. -/
theorem pmfPow_add {G : Type*} [AddCommGroup G] [Fintype G] (n : ℕ) (D₁ D₂ : PMF G) :
    pmfPow n (pmfAdd D₁ D₂) = pmfAdd (pmfPow n D₁) (pmfPow n D₂) := by
  ext x; rw [pmfPow_apply, pmfAdd_apply]
  simp_rw [pmfAdd_apply, Fintype.prod_sum, pmfPow_apply, ← Finset.prod_mul_distrib, Pi.sub_apply]

/-- Product power commutes with iterated self-convolution: $(m D)^n = m (D^n)$. -/
theorem pmfPow_nsmul {G : Type*} [AddCommGroup G] [Fintype G] (n m : ℕ) (D : PMF G) :
    pmfPow n (pmfNsmul m D) = pmfNsmul m (pmfPow n D) := by
  induction m with
  | zero =>
    ext x
    classical
    rw [pmfNsmul_zero, pmfPow_apply, pmfNsmul_zero, PMF.pure_apply]
    by_cases hx : x = 0
    · subst hx; simp
    · rw [ite_eq_right hx]
      obtain ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  | succ m ih => rw [pmfNsmul_succ, pmfPow_add, ih, pmfNsmul_succ]

/-- The $m$-fold iterated sumset $m A$ in an additive commutative monoid. -/
def iterSumset {G : Type*} [AddCommMonoid G] [DecidableEq G] : ℕ → Finset G → Finset G
  | 0, _ => {0}
  | m + 1, A => A + iterSumset m A

@[simp] lemma iterSumset_zero {G : Type*} [AddCommMonoid G] [DecidableEq G] (A : Finset G) :
    iterSumset 0 A = {0} := by rfl
@[simp] lemma iterSumset_succ {G : Type*} [AddCommMonoid G] [DecidableEq G] (m : ℕ) (A : Finset G) :
    iterSumset (m + 1) A = A + iterSumset m A := by rfl
lemma iterSumset_one {G : Type*} [AddCommMonoid G] [DecidableEq G] (A : Finset G) :
    iterSumset 1 A = A := by ext x; simp [iterSumset, Finset.mem_add]

/-- The density $\sum_{x \in A} D(x)$ of a finite subset $A \subseteq G$ with respect to `D`. -/
noncomputable def pmfDensity {G : Type*} (D : PMF G) (A : Finset G) : ℝ :=
  ∑ x ∈ A, (D x).toReal
lemma pmfDensity_def {G : Type*} (D : PMF G) (A : Finset G) :
    pmfDensity D A = ∑ x ∈ A, (D x).toReal := by rfl
lemma pmfDensity_nonneg {G : Type*} (D : PMF G) (A : Finset G) :
    0 ≤ pmfDensity D A := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
lemma pmfDensity_mono {G : Type*} (D : PMF G) {A B : Finset G} (h : A ⊆ B) :
    pmfDensity D A ≤ pmfDensity D B :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ ENNReal.toReal_nonneg
@[simp] lemma pmfDensity_univ {G : Type*} [Fintype G] (D : PMF G) :
    pmfDensity D Finset.univ = 1 := sum_pmf_toReal_eq_one D
lemma pmfDensity_le_one {G : Type*} [Finite G] (D : PMF G) (A : Finset G) :
    pmfDensity D A ≤ 1 := by
  let _ := Fintype.ofFinite G
  exact (pmfDensity_mono D (Finset.subset_univ A)).trans_eq (pmfDensity_univ D)
lemma pmfDensity_uniform {G : Type*} [Fintype G] [Nonempty G] (A : Finset G) :
    pmfDensity (pmfUniform G) A = (A.card : ℝ) / Fintype.card G := by
  simp [pmfDensity, div_eq_mul_inv]

/-- Sumset supermultiplicativity under convolution of distributions. -/
theorem pmfDensity_add_ge_mul {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G]
    (D₁ D₂ : PMF G) (A B : Finset G) :
    pmfDensity D₁ A * pmfDensity D₂ B ≤ pmfDensity (pmfAdd D₁ D₂) (A + B) := by
  let _ := Fintype.ofFinite G
  rw [pmfDensity, pmfDensity, pmfDensity, Finset.sum_mul]; simp_rw [Finset.mul_sum, pmfAdd_toReal]
  calc
    ∑ a ∈ A, ∑ b ∈ B, (D₁ a).toReal * (D₂ b).toReal
      ≤ ∑ a ∈ A, ∑ x ∈ A + B, (D₁ a).toReal * (D₂ (x - a)).toReal := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        have hsub : B.image (a + ·) ⊆ A + B := fun x hx ↦ by
          rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩; exact Finset.add_mem_add ha hb
        calc
          ∑ b ∈ B, (D₁ a).toReal * (D₂ b).toReal
            = ∑ x ∈ B.image (a + ·), (D₁ a).toReal * (D₂ (x - a)).toReal := by
              rw [Finset.sum_image (fun _ _ _ _ h ↦ add_left_cancel h)]
              exact Finset.sum_congr rfl fun _ _ ↦ by rw [add_sub_cancel_left]
          _ ≤ ∑ x ∈ A + B, (D₁ a).toReal * (D₂ (x - a)).toReal :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
                mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    _ ≤ ∑ y : G, ∑ x ∈ A + B, (D₁ y).toReal * (D₂ (x - y)).toReal :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun _ _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    _ = ∑ x ∈ A + B, ∑ y : G, (D₁ y).toReal * (D₂ (x - y)).toReal := Finset.sum_comm

/-- Iterated sumset density lower bound: $(D(A))^m \le (m D)(m A)$. -/
theorem pmfDensity_nsmul_ge_pow {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G]
    (D : PMF G) (A : Finset G) (m : ℕ) :
    (pmfDensity D A) ^ m ≤ pmfDensity (pmfNsmul m D) (iterSumset m A) := by
  induction m with
  | zero => simp [pmfDensity]
  | succ m ih =>
    rw [pow_succ', pmfNsmul_succ, iterSumset_succ]
    exact (mul_le_mul_of_nonneg_left ih (pmfDensity_nonneg D A)).trans
      (pmfDensity_add_ge_mul D (pmfNsmul m D) A (iterSumset m A))

end PMFAlgebra

/-! ### Bias of functions and multilinear forms -/

section Bias

/-- The bias $\mathbb{E}_{x \in S^n} \chi(f(x))$ with respect to a character $\chi$ and set `S`. -/
noncomputable def biasCharSet {F : Type*} [AddMonoid F] {n : ℕ}
    (χ : AddChar F ℂ) (S : Finset F) (f : (Fin n → F) → F) : ℂ :=
  ((S.card : ℂ) ^ n)⁻¹ * ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S), χ (f x)

lemma biasCharSet_def {F : Type*} [AddMonoid F] {n : ℕ}
    (χ : AddChar F ℂ) (S : Finset F) (f : (Fin n → F) → F) :
    biasCharSet χ S f =
      ((S.card : ℂ) ^ n)⁻¹ * ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S), χ (f x) := by rfl

/-- The bias $\mathbb{E}_{x \sim D^n} \chi(f(x))$ with respect to a character $\chi$ and `PMF`. -/
noncomputable def biasCharPMF {F : Type*} [AddMonoid F] [Fintype F] {n : ℕ}
    (χ : AddChar F ℂ) (D : PMF F) (f : (Fin n → F) → F) : ℂ :=
  ∑ x : Fin n → F, (∏ i : Fin n, ((D (x i)).toReal : ℂ)) * χ (f x)

lemma biasCharPMF_def {F : Type*} [AddMonoid F] [Fintype F] {n : ℕ}
    (χ : AddChar F ℂ) (D : PMF F) (f : (Fin n → F) → F) :
    biasCharPMF χ D f =
      ∑ x : Fin n → F, (∏ i : Fin n, ((D (x i)).toReal : ℂ)) * χ (f x) := by rfl

/-- The uniform bias $\mathrm{bias}_\chi(f) = \mathbb{E}_{x \in F^n} \chi(f(x))$ over a finite
additive monoid `F`. -/
noncomputable def biasChar {F : Type*} [AddMonoid F] [Fintype F] {n : ℕ}
    (χ : AddChar F ℂ) (f : (Fin n → F) → F) : ℂ :=
  biasCharSet χ Finset.univ f

lemma biasChar_def {F : Type*} [AddMonoid F] [Fintype F] {n : ℕ}
    (χ : AddChar F ℂ) (f : (Fin n → F) → F) :
    biasChar χ f = biasCharSet χ Finset.univ f := by rfl

variable {p : ℕ} [NeZero p]

/-- The $t$-bias $\mathbb{E}_{x \in S^n} \chi_t(f(x))$ on $S^n$. -/
noncomputable def biasSet {n : ℕ} (t : ZMod p) (S : Finset (ZMod p))
    (f : (Fin n → ZMod p) → ZMod p) : ℂ := biasCharSet (charOf p t) S f

lemma biasSet_def {n : ℕ} (t : ZMod p) (S : Finset (ZMod p)) (f : (Fin n → ZMod p) → ZMod p) :
    biasSet t S f =
      ((S.card : ℂ) ^ n)⁻¹ * ∑ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S), charOf p t (f x) := by
  rfl

/-- The $t$-bias $\mathbb{E}_{x \sim D^n} \chi_t(f(x))$ under the product distribution $D^n$. -/
noncomputable def biasPMF {n : ℕ} (t : ZMod p) (D : PMF (ZMod p))
    (f : (Fin n → ZMod p) → ZMod p) : ℂ := biasCharPMF (charOf p t) D f

lemma biasPMF_def {n : ℕ} (t : ZMod p) (D : PMF (ZMod p)) (f : (Fin n → ZMod p) → ZMod p) :
    biasPMF t D f =
      ∑ x : Fin n → ZMod p, (∏ i : Fin n, ((D (x i)).toReal : ℂ)) * charOf p t (f x) := by rfl

/-- The $t$-bias of a $d$-linear form over $\mathbb{Z}/p\mathbb{Z}$ on
$S_1^{X_1} \times \dots \times S_d^{X_d}$. -/
noncomputable def biasMultilinearSet {d : ℕ} {X : Fin d → Type*} [∀ i, Fintype (X i)]
    (t : ZMod p) (S : Fin d → Finset (ZMod p))
    (m : MultilinearMap (RingHom.id (ZMod p)) (fun i ↦ X i → ZMod p) (ZMod p)) : ℂ := by
  classical
  exact (∏ i : Fin d, ((S i).card : ℂ) ^ Fintype.card (X i))⁻¹ *
    ∑ x ∈ Fintype.piFinset (fun i : Fin d ↦ Fintype.piFinset (fun _ : X i ↦ S i)),
      charOf p t (m x)

lemma biasMultilinearSet_def {d : ℕ} {X : Fin d → Type*} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (t : ZMod p) (S : Fin d → Finset (ZMod p))
    (m : MultilinearMap (RingHom.id (ZMod p)) (fun i ↦ X i → ZMod p) (ZMod p)) :
    biasMultilinearSet t S m =
      (∏ i : Fin d, ((S i).card : ℂ) ^ Fintype.card (X i))⁻¹ *
        ∑ x ∈ Fintype.piFinset (fun i : Fin d ↦ Fintype.piFinset (fun _ : X i ↦ S i)),
          charOf p t (m x) := by
  unfold biasMultilinearSet; congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext x; simp

/-- The $t$-bias of a $d$-linear form over $\mathbb{Z}/p\mathbb{Z}$ under
$D_1^{X_1} \times \dots \times D_d^{X_d}$. -/
noncomputable def biasMultilinearPMF {d : ℕ} {X : Fin d → Type*} [∀ i, Fintype (X i)]
    (t : ZMod p) (D : Fin d → PMF (ZMod p))
    (m : MultilinearMap (RingHom.id (ZMod p)) (fun i ↦ X i → ZMod p) (ZMod p)) : ℂ := by
  classical
  exact ∑ x : ∀ i : Fin d, X i → ZMod p,
    (∏ i : Fin d, ∏ j : X i, ((D i (x i j)).toReal : ℂ)) * charOf p t (m x)

lemma biasMultilinearPMF_def {d : ℕ} {X : Fin d → Type*} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (t : ZMod p) (D : Fin d → PMF (ZMod p))
    (m : MultilinearMap (RingHom.id (ZMod p)) (fun i ↦ X i → ZMod p) (ZMod p)) :
    biasMultilinearPMF t D m =
      ∑ x : ∀ i : Fin d, X i → ZMod p,
        (∏ i : Fin d, ∏ j : X i, ((D i (x i j)).toReal : ℂ)) * charOf p t (m x) := by
  unfold biasMultilinearPMF; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext x; simp

/-- The uniform $t$-bias $\mathbb{E}_{x \in \Omega} \chi_t(f(x))$ on a finite type $\Omega$. -/
noncomputable def biasUniform {Ω : Type*} [Fintype Ω] (t : ZMod p) (f : Ω → ZMod p) : ℂ :=
  (Fintype.card Ω : ℂ)⁻¹ * ∑ x : Ω, charOf p t (f x)

lemma biasUniform_def {Ω : Type*} [Fintype Ω] (t : ZMod p) (f : Ω → ZMod p) :
    biasUniform t f = (Fintype.card Ω : ℂ)⁻¹ * ∑ x : Ω, charOf p t (f x) := by rfl

/-- Subset bias equals PMF bias under `pmfUniformFinset S hS`. -/
theorem biasSet_eq_biasPMF_uniform {n : ℕ} (t : ZMod p) {S : Finset (ZMod p)} (hS : S.Nonempty)
    (f : (Fin n → ZMod p) → ZMod p) : biasSet t S f = biasPMF t (pmfUniformFinset S hS) f := by
  rw [biasSet_def, biasPMF_def, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun x hx ↦ ?_).trans (Finset.sum_subset (Finset.subset_univ _)
    fun x _ hx ↦ ?_)
  · have h1 : ∀ i : Fin n, ((pmfUniformFinset S hS (x i)).toReal : ℂ) = (S.card : ℂ)⁻¹ := fun i ↦
      by rw [pmfUniformFinset_toReal_of_mem hS (Fintype.mem_piFinset.mp hx i), Complex.ofReal_inv,
        Complex.ofReal_natCast]
    simp [h1]
  · rw [Fintype.mem_piFinset] at hx; push Not at hx; obtain ⟨i, hi⟩ := hx
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [pmfUniformFinset_toReal_of_notMem hS hi, Complex.ofReal_zero]), zero_mul]

/-- Subset multilinear bias equals PMF multilinear bias under coordinatewise uniform `PMF`s. -/
theorem biasMultilinearSet_eq_biasMultilinearPMF_uniform {d : ℕ} {X : Fin d → Type*}
    [∀ i, Fintype (X i)] (t : ZMod p) {S : Fin d → Finset (ZMod p)} (hS : ∀ i, (S i).Nonempty)
    (m : MultilinearMap (RingHom.id (ZMod p)) (fun i ↦ X i → ZMod p) (ZMod p)) :
    biasMultilinearSet t S m =
      biasMultilinearPMF t (fun i ↦ pmfUniformFinset (S i) (hS i)) m := by
  classical
  rw [biasMultilinearSet_def, biasMultilinearPMF_def, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun x hx ↦ ?_).trans (Finset.sum_subset (Finset.subset_univ _)
    fun x _ hx ↦ ?_)
  · simp only [Fintype.mem_piFinset] at hx
    have hprod : (∏ i : Fin d, ∏ j : X i, ((pmfUniformFinset (S i) (hS i) (x i j)).toReal : ℂ)) =
        (∏ i : Fin d, ((S i).card : ℂ) ^ Fintype.card (X i))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi : ∀ j : X i, ((pmfUniformFinset (S i) (hS i) (x i j)).toReal : ℂ) =
          ((S i).card : ℂ)⁻¹ := fun j ↦ by
        rw [pmfUniformFinset_toReal_of_mem (hS i) (hx i j), Complex.ofReal_inv,
          Complex.ofReal_natCast]
      simp [hi]
    rw [hprod]
  · simp only [Fintype.mem_piFinset] at hx; push Not at hx; obtain ⟨i, j, hij⟩ := hx
    have hi : (∏ k : X i, ((pmfUniformFinset (S i) (hS i) (x i k)).toReal : ℂ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j)
        (by rw [pmfUniformFinset_toReal_of_notMem (hS i) hij, Complex.ofReal_zero])
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, zero_mul]

/-- The modulus of `biasPMF` is at most $1$. -/
theorem norm_biasPMF_le_one {n : ℕ} (t : ZMod p) (D : PMF (ZMod p))
    (f : (Fin n → ZMod p) → ZMod p) : ‖biasPMF t D f‖ ≤ 1 := by
  rw [biasPMF_def]
  calc
    ‖∑ x : Fin n → ZMod p, (∏ i : Fin n, ((D (x i)).toReal : ℂ)) * charOf p t (f x)‖
      ≤ ∑ x : Fin n → ZMod p, ‖(∏ i : Fin n, ((D (x i)).toReal : ℂ)) * charOf p t (f x)‖ :=
        norm_sum_le _ _
    _ = ∑ x : Fin n → ZMod p, ∏ i : Fin n, (D (x i)).toReal :=
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [norm_mul, norm_charOf, mul_one, norm_prod]
          exact Finset.prod_congr rfl fun _ _ ↦ by
            rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    _ = ∏ _ : Fin n, ∑ u : ZMod p, (D u).toReal :=
        (Fintype.prod_sum fun (_ : Fin n) (u : ZMod p) ↦ (D u).toReal).symm
    _ = 1 := by simp

/-- The modulus of `biasSet` on a nonempty subset is at most $1$. -/
theorem norm_biasSet_le_one {n : ℕ} (t : ZMod p) {S : Finset (ZMod p)} (hS : S.Nonempty)
    (f : (Fin n → ZMod p) → ZMod p) : ‖biasSet t S f‖ ≤ 1 := by
  rw [biasSet_eq_biasPMF_uniform t hS f]; exact norm_biasPMF_le_one t (pmfUniformFinset S hS) f

/-- The modulus of `biasMultilinearPMF` is at most $1$. -/
theorem norm_biasMultilinearPMF_le_one {d : ℕ} {X : Fin d → Type*} [∀ i, Fintype (X i)]
    (t : ZMod p) (D : Fin d → PMF (ZMod p))
    (m : MultilinearMap (RingHom.id (ZMod p)) (fun i ↦ X i → ZMod p) (ZMod p)) :
    ‖biasMultilinearPMF t D m‖ ≤ 1 := by
  classical
  rw [biasMultilinearPMF_def]
  calc
    ‖∑ x : ∀ i : Fin d, X i → ZMod p,
        (∏ i : Fin d, ∏ j : X i, ((D i (x i j)).toReal : ℂ)) * charOf p t (m x)‖
      ≤ ∑ x : ∀ i : Fin d, X i → ZMod p,
          ‖(∏ i : Fin d, ∏ j : X i, ((D i (x i j)).toReal : ℂ)) * charOf p t (m x)‖ :=
        norm_sum_le _ _
    _ = ∑ x : ∀ i : Fin d, X i → ZMod p, ∏ i : Fin d, ∏ j : X i, (D i (x i j)).toReal :=
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [norm_mul, norm_charOf, mul_one, norm_prod]
          exact Finset.prod_congr rfl fun _ _ ↦ by
            rw [norm_prod]
            exact Finset.prod_congr rfl fun _ _ ↦ by
              rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    _ = ∏ i : Fin d, ∑ v : X i → ZMod p, ∏ j : X i, (D i (v j)).toReal :=
        (Fintype.prod_sum fun (i : Fin d) (v : X i → ZMod p) ↦ ∏ j : X i, (D i (v j)).toReal).symm
    _ = ∏ i : Fin d, ∏ _ : X i, ∑ u : ZMod p, (D i u).toReal :=
        Finset.prod_congr rfl fun i _ ↦
          (Fintype.prod_sum fun (_ : X i) (u : ZMod p) ↦ (D i u).toReal).symm
    _ = 1 := by simp

/-- The modulus of `biasUniform` on a nonempty finite type is at most $1$. -/
theorem norm_biasUniform_le_one {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (t : ZMod p) (f : Ω → ZMod p) : ‖biasUniform t f‖ ≤ 1 := by
  rw [biasUniform_def, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    (Fintype.card Ω : ℝ)⁻¹ * ‖∑ x : Ω, charOf p t (f x)‖
      ≤ (Fintype.card Ω : ℝ)⁻¹ * ∑ x : Ω, ‖charOf p t (f x)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = (Fintype.card Ω : ℝ)⁻¹ * (Fintype.card Ω : ℝ) := by simp_rw [norm_charOf]; simp
    _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Factorization of `biasPMF` for a coordinate-separable sum $x \mapsto \sum_i g_i(x_i)$. -/
theorem biasPMF_sum {n : ℕ} (t : ZMod p) (D : PMF (ZMod p)) (g : Fin n → ZMod p → ZMod p) :
    biasPMF t D (fun x ↦ ∑ i : Fin n, g i (x i)) =
      ∏ i : Fin n, ∑ u : ZMod p, ((D u).toReal : ℂ) * charOf p t (g i u) := by
  rw [biasPMF_def]; simp_rw [charOf_sum, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun (i : Fin n) (u : ZMod p) ↦
    ((D u).toReal : ℂ) * charOf p t (g i u)).symm

/-- Factorization of `biasSet` for a coordinate-separable sum $x \mapsto \sum_i g_i(x_i)$. -/
theorem biasSet_sum {n : ℕ} (t : ZMod p) (S : Finset (ZMod p)) (g : Fin n → ZMod p → ZMod p) :
    biasSet t S (fun x ↦ ∑ i : Fin n, g i (x i)) =
      ∏ i : Fin n, ((S.card : ℂ)⁻¹ * ∑ u ∈ S, charOf p t (g i u)) := by
  rw [biasSet_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← inv_pow]
  congr 1; simp_rw [charOf_sum]
  exact Finset.sum_prod_piFinset S (fun i u ↦ charOf p t (g i u))

/-- Factorization of `biasUniform` on `Fin n → α` for a coordinate-separable sum. -/
theorem biasUniform_pi_sum {n : ℕ} {α : Type*} [Fintype α] (t : ZMod p) (g : Fin n → α → ZMod p) :
    biasUniform t (fun x : Fin n → α ↦ ∑ i : Fin n, g i (x i)) =
      ∏ i : Fin n, biasUniform t (g i) := by
  simp_rw [biasUniform_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← inv_pow, charOf_sum]
  congr 1; exact (Fintype.prod_sum fun (i : Fin n) (u : α) ↦ charOf p t (g i u)).symm

/-- `biasSet` depends only on the values of `f` on $S^n$. -/
theorem biasSet_congr {n : ℕ} (t : ZMod p) (S : Finset (ZMod p))
    {f g : (Fin n → ZMod p) → ZMod p}
    (h : ∀ x : Fin n → ZMod p, (∀ i, x i ∈ S) → f x = g x) :
    biasSet t S f = biasSet t S g := by
  rw [biasSet_def, biasSet_def]
  exact congrArg _ (Finset.sum_congr rfl fun x hx ↦ by rw [h x (Fintype.mem_piFinset.mp hx)])

lemma biasSet_univ {n : ℕ} (t : ZMod p) (f : (Fin n → ZMod p) → ZMod p) :
    biasSet t Finset.univ f = biasUniform t f := by simp [biasSet_def, biasUniform_def]

end Bias

/-! ### Polynomial rank and restricted-alphabet rank -/

section AgreesOn

variable {F : Type*} [CommSemiring F] {n : ℕ}

/-- Two polynomials agree on $S^n \subseteq F^n$ if their evaluations coincide on $S^n$. -/
def AgreesOn (S : Finset F) (P Q : MvPolynomial (Fin n) F) : Prop :=
  ∀ x : Fin n → F, (∀ i, x i ∈ S) → MvPolynomial.eval x P = MvPolynomial.eval x Q

lemma agreesOn_def (S : Finset F) (P Q : MvPolynomial (Fin n) F) :
    AgreesOn S P Q =
      (∀ x : Fin n → F, (∀ i, x i ∈ S) → MvPolynomial.eval x P = MvPolynomial.eval x Q) := by rfl

lemma agreesOn_iff {S : Finset F} {P Q : MvPolynomial (Fin n) F} :
    AgreesOn S P Q ↔
      ∀ x : Fin n → F, (∀ i, x i ∈ S) → MvPolynomial.eval x P = MvPolynomial.eval x Q := by rfl

lemma agreesOn_refl (S : Finset F) (P : MvPolynomial (Fin n) F) : AgreesOn S P P := fun _ _ ↦ rfl
lemma agreesOn_symm {S : Finset F} {P Q : MvPolynomial (Fin n) F} (h : AgreesOn S P Q) :
    AgreesOn S Q P := fun x hx ↦ (h x hx).symm
lemma agreesOn_trans {S : Finset F} {P Q R : MvPolynomial (Fin n) F}
    (h₁ : AgreesOn S P Q) (h₂ : AgreesOn S Q R) : AgreesOn S P R :=
  fun x hx ↦ (h₁ x hx).trans (h₂ x hx)

end AgreesOn

section PolyRank

variable {F : Type*} [CommRing F] {n : ℕ}

/-- Predicate asserting that `P` has degree-$d$ rank at most `k`. -/
def HasPolyRankDegLe : ℕ → ℕ → MvPolynomial (Fin n) F → Prop
  | 0, _, P => P.totalDegree = 0
  | 1, k, P =>
      P.totalDegree ≤ 1 ∧
        (Finset.univ.filter (fun i : Fin n ↦ Finsupp.single i 1 ∈ P.support)).card ≤ k
  | d + 2, k, P =>
      ∃ Q R : Fin k → MvPolynomial (Fin n) F,
        (∀ i, (Q i).totalDegree < d + 2) ∧ (∀ i, (R i).totalDegree < d + 2) ∧
        (∀ i, (Q i).totalDegree + (R i).totalDegree ≤ d + 2) ∧ P = ∑ i : Fin k, Q i * R i

@[simp] lemma hasPolyRankDegLe_zero_iff (k : ℕ) (P : MvPolynomial (Fin n) F) :
    HasPolyRankDegLe 0 k P ↔ P.totalDegree = 0 := by rfl

lemma hasPolyRankDegLe_one_iff [DecidableEq F] (k : ℕ) (P : MvPolynomial (Fin n) F) :
    HasPolyRankDegLe 1 k P ↔
      P.totalDegree ≤ 1 ∧
        (Finset.univ.filter (fun i : Fin n ↦ P.coeff (Finsupp.single i 1) ≠ 0)).card ≤ k := by
  simp [HasPolyRankDegLe, MvPolynomial.mem_support_iff]

lemma hasPolyRankDegLe_iff_of_two_le {d : ℕ} (hd : 2 ≤ d) (k : ℕ) (P : MvPolynomial (Fin n) F) :
    HasPolyRankDegLe d k P ↔
      ∃ Q R : Fin k → MvPolynomial (Fin n) F,
        (∀ i, (Q i).totalDegree < d) ∧ (∀ i, (R i).totalDegree < d) ∧
        (∀ i, (Q i).totalDegree + (R i).totalDegree ≤ d) ∧ P = ∑ i : Fin k, Q i * R i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd; rfl

lemma hasPolyRankDegLe_mono {d k₁ k₂ : ℕ} {P : MvPolynomial (Fin n) F}
    (hk : k₁ ≤ k₂) (h : HasPolyRankDegLe d k₁ P) : HasPolyRankDegLe d k₂ P := by
  match d with
  | 0 => exact h
  | 1 => exact ⟨h.1, h.2.trans hk⟩
  | d + 2 =>
    rcases h with ⟨Q, R, hQ, hR, hQR, hP⟩; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact ⟨Fin.addCases Q (fun _ ↦ 0), Fin.addCases R (fun _ ↦ 0),
      fun i ↦ Fin.addCases (fun j ↦ by simpa using hQ j) (fun _ ↦ by simp) i,
      fun i ↦ Fin.addCases (fun j ↦ by simpa using hR j) (fun _ ↦ by simp) i,
      fun i ↦ Fin.addCases (fun j ↦ by simpa using hQR j) (fun _ ↦ by simp) i,
      by rw [Fin.sum_univ_add]; simp [hP]⟩

/-- Every polynomial of total degree at most `d` has finite degree-$d$ rank. -/
theorem hasPolyRankDegLe_of_totalDegree_le {d : ℕ} {P : MvPolynomial (Fin n) F}
    (hP : P.totalDegree ≤ d) : ∃ k : ℕ, HasPolyRankDegLe d k P := by
  match d with
  | 0 => exact ⟨0, Nat.eq_zero_of_le_zero hP⟩
  | 1 => exact ⟨_, hP, le_rfl⟩
  | d + 2 =>
    have hmon : ∀ m ∈ P.support, ∃ q r : MvPolynomial (Fin n) F,
        q.totalDegree < d + 2 ∧ r.totalDegree < d + 2 ∧ q.totalDegree + r.totalDegree ≤ d + 2 ∧
        MvPolynomial.monomial m (P.coeff m) = q * r := by
      intro m hm
      have hdeg : (m.sum fun _ e ↦ e) ≤ d + 2 := (MvPolynomial.le_totalDegree hm).trans hP
      by_cases hlt : (m.sum fun _ e ↦ e) < d + 2
      · exact ⟨MvPolynomial.monomial m (P.coeff m), 1,
          (MvPolynomial.totalDegree_monomial_le m _).trans_lt hlt, by simp,
          by simpa using (MvPolynomial.totalDegree_monomial_le m _).trans hdeg, by simp⟩
      · have heq : (m.sum fun _ e ↦ e) = d + 2 := le_antisymm hdeg (Nat.le_of_not_lt hlt)
        have hmne : m ≠ 0 := by intro h0; rw [h0, Finsupp.sum_zero_index] at heq; omega
        obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hmne
        have hjpos : 1 ≤ m j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
        let m' : Fin n →₀ ℕ := m - Finsupp.single j 1
        have hadd : Finsupp.single j 1 + m' = m := by
          ext i; by_cases hij : i = j
          · subst hij; simp [m', Nat.add_sub_of_le hjpos]
          · simp [m', hij]
        have hm'sum : (m'.sum fun _ e ↦ e) = d + 1 := by
          have hs := congrArg (fun f : Fin n →₀ ℕ ↦ f.sum fun _ e ↦ e) hadd
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_single_index rfl, heq] at hs; omega
        have hX : (MvPolynomial.X j : MvPolynomial (Fin n) F).totalDegree ≤ 1 := by
          rw [MvPolynomial.X]
          simpa using MvPolynomial.totalDegree_monomial_le (Finsupp.single j 1) (1 : F)
        have hr : (MvPolynomial.monomial m' (P.coeff m)).totalDegree ≤ d + 1 :=
          (MvPolynomial.totalDegree_monomial_le m' (P.coeff m)).trans_eq hm'sum
        exact ⟨MvPolynomial.X j, MvPolynomial.monomial m' (P.coeff m), by omega, by omega,
          by omega, by rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, hadd]⟩
    classical
    choose q r hq hr hqr hmul using hmon
    let e : Fin P.support.card ≃ {m // m ∈ P.support} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe P.support)).symm
    refine ⟨P.support.card, fun i ↦ q (e i).1 (e i).2, fun i ↦ r (e i).1 (e i).2,
      fun i ↦ hq _ _, fun i ↦ hr _ _, fun i ↦ hqr _ _, ?_⟩
    conv_lhs => rw [P.as_sum]
    rw [← Finset.sum_coe_sort P.support, ← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun i _ ↦ hmul _ _

/-- The degree-$d$ rank $\mathrm{rk}_d(P)$ of a polynomial $P \in F[x_1, \dots, x_n]$. -/
noncomputable def polyRankDeg (d : ℕ) (P : MvPolynomial (Fin n) F) : ℕ :=
  sInf {k | HasPolyRankDegLe d k P}
lemma polyRankDeg_def (d : ℕ) (P : MvPolynomial (Fin n) F) :
    polyRankDeg d P = sInf {k | HasPolyRankDegLe d k P} := by rfl

/-- Every polynomial of degree at most `d` achieves its degree-$d$ rank. -/
theorem hasPolyRankDegLe_polyRankDeg {d : ℕ} {P : MvPolynomial (Fin n) F}
    (hP : P.totalDegree ≤ d) : HasPolyRankDegLe d (polyRankDeg d P) P := by
  obtain ⟨k, hk⟩ := hasPolyRankDegLe_of_totalDegree_le hP
  exact Nat.sInf_mem (s := {k | HasPolyRankDegLe d k P}) ⟨k, hk⟩

/-- Characterization of `polyRankDeg d P ≤ k` when `P.totalDegree ≤ d`. -/
theorem polyRankDeg_le_iff {d k : ℕ} {P : MvPolynomial (Fin n) F} (hP : P.totalDegree ≤ d) :
    polyRankDeg d P ≤ k ↔ HasPolyRankDegLe d k P :=
  ⟨fun h ↦ hasPolyRankDegLe_mono h (hasPolyRankDegLe_polyRankDeg hP), fun h ↦ Nat.sInf_le h⟩

@[simp] lemma polyRankDeg_zero_deg (P : MvPolynomial (Fin n) F) : polyRankDeg 0 P = 0 := by
  by_cases h : P.totalDegree = 0
  · exact Nat.eq_zero_of_le_zero (Nat.sInf_le h)
  · have he : {k | HasPolyRankDegLe 0 k P} = ∅ := by ext k; simp [HasPolyRankDegLe, h]
    rw [polyRankDeg, he, Nat.sInf_empty]

/-- For `P.totalDegree ≤ 1`, `polyRankDeg 1 P` counts the variables with nonzero linear
coefficient. -/
theorem polyRankDeg_one_eq_card_support [DecidableEq F] {P : MvPolynomial (Fin n) F}
    (hP : P.totalDegree ≤ 1) :
    polyRankDeg 1 P =
      (Finset.univ.filter (fun i : Fin n ↦ P.coeff (Finsupp.single i 1) ≠ 0)).card :=
  le_antisymm
    ((polyRankDeg_le_iff hP).mpr ((hasPolyRankDegLe_one_iff _ P).mpr ⟨hP, le_rfl⟩))
    ((hasPolyRankDegLe_one_iff _ P).mp (hasPolyRankDegLe_polyRankDeg hP)).2

@[simp] lemma polyRankDeg_zero_poly (d : ℕ) : polyRankDeg d (0 : MvPolynomial (Fin n) F) = 0 := by
  have h0 : HasPolyRankDegLe d 0 (0 : MvPolynomial (Fin n) F) := by
    match d with
    | 0 => simp [HasPolyRankDegLe]
    | 1 => simp [HasPolyRankDegLe]
    | d + 2 => exact ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
        fun i ↦ i.elim0, by simp⟩
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)

/-- Subadditivity of `polyRankDeg d` for $d \ge 2$. -/
theorem polyRankDeg_add_le {d : ℕ} (hd : 2 ≤ d) {P Q : MvPolynomial (Fin n) F}
    (hP : P.totalDegree ≤ d) (hQ : Q.totalDegree ≤ d) :
    polyRankDeg d (P + Q) ≤ polyRankDeg d P + polyRankDeg d Q := by
  rw [polyRankDeg_le_iff ((MvPolynomial.totalDegree_add P Q).trans (max_le hP hQ)),
    hasPolyRankDegLe_iff_of_two_le hd]
  obtain ⟨Q₁, R₁, hQ₁, hR₁, hQR₁, hPeq⟩ :=
    (hasPolyRankDegLe_iff_of_two_le hd _ P).mp (hasPolyRankDegLe_polyRankDeg hP)
  obtain ⟨Q₂, R₂, hQ₂, hR₂, hQR₂, hQeq⟩ :=
    (hasPolyRankDegLe_iff_of_two_le hd _ Q).mp (hasPolyRankDegLe_polyRankDeg hQ)
  exact ⟨Fin.addCases Q₁ Q₂, Fin.addCases R₁ R₂,
    fun i ↦ Fin.addCases (fun j ↦ by simpa using hQ₁ j) (fun j ↦ by simpa using hQ₂ j) i,
    fun i ↦ Fin.addCases (fun j ↦ by simpa using hR₁ j) (fun j ↦ by simpa using hR₂ j) i,
    fun i ↦ Fin.addCases (fun j ↦ by simpa using hQR₁ j) (fun j ↦ by simpa using hQR₂ j) i,
    by rw [Fin.sum_univ_add]; simp [hPeq, hQeq]⟩

private lemma hasPolyRankDegLe_neg {d k : ℕ} {P : MvPolynomial (Fin n) F}
    (h : HasPolyRankDegLe d k P) : HasPolyRankDegLe d k (-P) := by
  match d with
  | 0 => simpa [HasPolyRankDegLe, MvPolynomial.totalDegree_neg] using h
  | 1 =>
    refine ⟨by simpa [MvPolynomial.totalDegree_neg] using h.1, ?_⟩
    have hf : Finset.univ.filter (fun i : Fin n ↦ Finsupp.single i 1 ∈ (-P).support) =
        Finset.univ.filter (fun i : Fin n ↦ Finsupp.single i 1 ∈ P.support) := by
      ext i; simp [MvPolynomial.mem_support_iff]
    rw [hf]; exact h.2
  | d + 2 =>
    rcases h with ⟨Q, R, hQ, hR, hQR, hP⟩
    exact ⟨fun i ↦ -Q i, R, fun i ↦ by simpa [MvPolynomial.totalDegree_neg] using hQ i, hR,
      fun i ↦ by simpa [MvPolynomial.totalDegree_neg] using hQR i,
      by simp [hP, Finset.sum_neg_distrib]⟩

@[simp] lemma polyRankDeg_neg (d : ℕ) (P : MvPolynomial (Fin n) F) :
    polyRankDeg d (-P) = polyRankDeg d P := by
  have heq : {k | HasPolyRankDegLe d k (-P)} = {k | HasPolyRankDegLe d k P} := by
    ext k; exact ⟨fun h ↦ by simpa using hasPolyRankDegLe_neg h, hasPolyRankDegLe_neg⟩
  rw [polyRankDeg, polyRankDeg, heq]

/-- For $d \ge 2$, every polynomial of total degree strictly less than $d$ has degree-$d$ rank at
most $1$. -/
theorem polyRankDeg_of_totalDegree_lt {d : ℕ} (hd : 2 ≤ d) {P : MvPolynomial (Fin n) F}
    (hP : P.totalDegree < d) : polyRankDeg d P ≤ 1 := by
  rw [polyRankDeg_le_iff hP.le, hasPolyRankDegLe_iff_of_two_le hd]
  exact ⟨fun _ ↦ P, fun _ ↦ 1, fun _ ↦ hP, fun _ ↦ by simp; omega,
    fun _ ↦ by simpa using hP.le, by simp⟩

/-- The degree-$d$ rank $\mathrm{rk}_{d, S}(P)$ of $P$ with respect to $S$. -/
noncomputable def polyRankDegOn (d : ℕ) (S : Finset F) (P : MvPolynomial (Fin n) F) : ℕ :=
  sInf {k | ∃ Q : MvPolynomial (Fin n) F, Q.totalDegree ≤ d ∧ AgreesOn S P Q ∧ polyRankDeg d Q = k}
lemma polyRankDegOn_def (d : ℕ) (S : Finset F) (P : MvPolynomial (Fin n) F) :
    polyRankDegOn d S P =
      sInf {k | ∃ Q : MvPolynomial (Fin n) F,
        Q.totalDegree ≤ d ∧ AgreesOn S P Q ∧ polyRankDeg d Q = k} := by rfl

/-- The rank $\mathrm{rk}(P) := \mathrm{rk}_{\deg P}(P)$ of a polynomial $P$. -/
noncomputable def polyRank (P : MvPolynomial (Fin n) F) : ℕ := polyRankDeg P.totalDegree P
lemma polyRank_def (P : MvPolynomial (Fin n) F) : polyRank P = polyRankDeg P.totalDegree P := by rfl

/-- The restricted rank $\mathrm{rk}_S(P)$: minimum of $\mathrm{rk}(Q)$ over $Q$ with
$\deg Q \le \deg P$ agreeing with $P$ on $S^n$. -/
noncomputable def polyRankOn (S : Finset F) (P : MvPolynomial (Fin n) F) : ℕ :=
  sInf {k | ∃ Q : MvPolynomial (Fin n) F,
    Q.totalDegree ≤ P.totalDegree ∧ AgreesOn S P Q ∧ polyRank Q = k}
lemma polyRankOn_def (S : Finset F) (P : MvPolynomial (Fin n) F) :
    polyRankOn S P =
      sInf {k | ∃ Q : MvPolynomial (Fin n) F,
        Q.totalDegree ≤ P.totalDegree ∧ AgreesOn S P Q ∧ polyRank Q = k} := by rfl

/-- The unbounded restricted rank of $P$ on $S^n$ without restricting $\deg Q \le \deg P$. -/
noncomputable def polyRankOnRaw (S : Finset F) (P : MvPolynomial (Fin n) F) : ℕ :=
  sInf {k | ∃ Q : MvPolynomial (Fin n) F, AgreesOn S P Q ∧ polyRank Q = k}
lemma polyRankOnRaw_def (S : Finset F) (P : MvPolynomial (Fin n) F) :
    polyRankOnRaw S P =
      sInf {k | ∃ Q : MvPolynomial (Fin n) F, AgreesOn S P Q ∧ polyRank Q = k} := by rfl

lemma polyRankDegOn_le_of_agreesOn {d : ℕ} {S : Finset F} {P Q : MvPolynomial (Fin n) F}
    (hQ : Q.totalDegree ≤ d) (hPQ : AgreesOn S P Q) : polyRankDegOn d S P ≤ polyRankDeg d Q :=
  Nat.sInf_le ⟨Q, hQ, hPQ, rfl⟩
lemma polyRankDegOn_le_polyRankDeg {d : ℕ} (S : Finset F) {P : MvPolynomial (Fin n) F}
    (hP : P.totalDegree ≤ d) : polyRankDegOn d S P ≤ polyRankDeg d P :=
  polyRankDegOn_le_of_agreesOn hP (agreesOn_refl S P)

lemma polyRankDegOn_congr (d : ℕ) {S : Finset F} {P₁ P₂ : MvPolynomial (Fin n) F}
    (h : AgreesOn S P₁ P₂) : polyRankDegOn d S P₁ = polyRankDegOn d S P₂ := by
  have heq : {k | ∃ Q, Q.totalDegree ≤ d ∧ AgreesOn S P₁ Q ∧ polyRankDeg d Q = k} =
      {k | ∃ Q, Q.totalDegree ≤ d ∧ AgreesOn S P₂ Q ∧ polyRankDeg d Q = k} := by
    ext k; constructor <;> rintro ⟨Q, hQ, hPQ, rfl⟩
    · exact ⟨Q, hQ, agreesOn_trans (agreesOn_symm h) hPQ, rfl⟩
    · exact ⟨Q, hQ, agreesOn_trans h hPQ, rfl⟩
  rw [polyRankDegOn, polyRankDegOn, heq]

lemma exists_polyRankDegOn {d : ℕ} (S : Finset F) {P : MvPolynomial (Fin n) F}
    (hP : P.totalDegree ≤ d) : ∃ Q : MvPolynomial (Fin n) F,
      Q.totalDegree ≤ d ∧ AgreesOn S P Q ∧ polyRankDeg d Q = polyRankDegOn d S P :=
  Nat.sInf_mem (s := {k | ∃ Q, Q.totalDegree ≤ d ∧ AgreesOn S P Q ∧ polyRankDeg d Q = k})
    ⟨polyRankDeg d P, P, hP, agreesOn_refl S P, rfl⟩

lemma polyRankOn_le_of_agreesOn {S : Finset F} {P Q : MvPolynomial (Fin n) F}
    (hQ : Q.totalDegree ≤ P.totalDegree) (hPQ : AgreesOn S P Q) : polyRankOn S P ≤ polyRank Q :=
  Nat.sInf_le ⟨Q, hQ, hPQ, rfl⟩
lemma polyRankOn_le_polyRank (S : Finset F) (P : MvPolynomial (Fin n) F) :
    polyRankOn S P ≤ polyRank P := polyRankOn_le_of_agreesOn le_rfl (agreesOn_refl S P)

lemma exists_polyRankOn (S : Finset F) (P : MvPolynomial (Fin n) F) :
    ∃ Q : MvPolynomial (Fin n) F,
      Q.totalDegree ≤ P.totalDegree ∧ AgreesOn S P Q ∧ polyRank Q = polyRankOn S P :=
  Nat.sInf_mem (s := {k | ∃ Q, Q.totalDegree ≤ P.totalDegree ∧ AgreesOn S P Q ∧ polyRank Q = k})
    ⟨polyRank P, P, le_rfl, agreesOn_refl S P, rfl⟩

lemma polyRankOn_congr {S : Finset F} {P₁ P₂ : MvPolynomial (Fin n) F}
    (h : AgreesOn S P₁ P₂) (hdeg : P₁.totalDegree = P₂.totalDegree) :
    polyRankOn S P₁ = polyRankOn S P₂ := by
  have heq : {k | ∃ Q, Q.totalDegree ≤ P₁.totalDegree ∧ AgreesOn S P₁ Q ∧ polyRank Q = k} =
      {k | ∃ Q, Q.totalDegree ≤ P₂.totalDegree ∧ AgreesOn S P₂ Q ∧ polyRank Q = k} := by
    ext k; constructor <;> rintro ⟨Q, hQ, hPQ, rfl⟩
    · exact ⟨Q, hdeg ▸ hQ, agreesOn_trans (agreesOn_symm h) hPQ, rfl⟩
    · exact ⟨Q, hdeg.symm ▸ hQ, agreesOn_trans h hPQ, rfl⟩
  rw [polyRankOn, polyRankOn, heq]

lemma polyRankOnRaw_le_of_agreesOn {S : Finset F} {P Q : MvPolynomial (Fin n) F}
    (hPQ : AgreesOn S P Q) : polyRankOnRaw S P ≤ polyRank Q := Nat.sInf_le ⟨Q, hPQ, rfl⟩

lemma polyRankOnRaw_le_polyRankOn (S : Finset F) (P : MvPolynomial (Fin n) F) :
    polyRankOnRaw S P ≤ polyRankOn S P := by
  obtain ⟨Q, _, hPQ, hQrank⟩ := exists_polyRankOn S P
  exact hQrank ▸ polyRankOnRaw_le_of_agreesOn hPQ

lemma polyRankOnRaw_congr {S : Finset F} {P₁ P₂ : MvPolynomial (Fin n) F} (h : AgreesOn S P₁ P₂) :
    polyRankOnRaw S P₁ = polyRankOnRaw S P₂ := by
  have heq : {k | ∃ Q, AgreesOn S P₁ Q ∧ polyRank Q = k} =
      {k | ∃ Q, AgreesOn S P₂ Q ∧ polyRank Q = k} := by
    ext k; constructor <;> rintro ⟨Q, hPQ, rfl⟩
    · exact ⟨Q, agreesOn_trans (agreesOn_symm h) hPQ, rfl⟩
    · exact ⟨Q, agreesOn_trans h hPQ, rfl⟩
  rw [polyRankOnRaw, polyRankOnRaw, heq]

private lemma eq_C_of_totalDegree_eq_zero {Q : MvPolynomial (Fin n) F} (hQ : Q.totalDegree = 0) :
    Q = MvPolynomial.C (Q.coeff 0) := by
  ext m; by_cases hm : m = 0
  · subst hm; simp
  · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hm)]
    by_contra hne
    have hmem : m ∈ Q.support := MvPolynomial.mem_support_iff.mpr hne
    have hsum0 : (m.sum fun _ e ↦ e) = 0 :=
      Nat.eq_zero_of_le_zero (hQ ▸ MvPolynomial.le_totalDegree hmem)
    obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hm
    have hjpos : 0 < m j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
    have hle : m j ≤ m.sum fun _ e ↦ e :=
      Finset.single_le_sum (f := fun i ↦ m i) (fun _ _ ↦ Nat.zero_le _) hj
    omega

private lemma one_le_polyRank_of_totalDegree_pos {Q : MvPolynomial (Fin n) F}
    (hQ : 0 < Q.totalDegree) : 1 ≤ polyRank Q := by
  rw [polyRank]; by_contra h0
  have hle0 : HasPolyRankDegLe Q.totalDegree 0 Q :=
    (show polyRankDeg Q.totalDegree Q = 0 by omega) ▸ hasPolyRankDegLe_polyRankDeg le_rfl
  match hdeg : Q.totalDegree with
  | 0 => omega
  | 1 =>
    rw [hdeg] at hle0
    have hne : Q.support.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
      have : Q.totalDegree = 0 := by simp [MvPolynomial.totalDegree, he]
      omega
    obtain ⟨m, hm, hmsup⟩ := Q.support.exists_mem_eq_sup hne fun s ↦ s.sum fun _ e ↦ e
    have hmsum : (m.sum fun _ e ↦ e) = 1 := hmsup.symm.trans hdeg
    have hmne : m ≠ 0 := by intro h0; rw [h0, Finsupp.sum_zero_index] at hmsum; omega
    obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hmne
    have hjeq : m j = 1 := le_antisymm
      (hmsum ▸ Finset.single_le_sum (f := fun i ↦ m i) (fun _ _ ↦ Nat.zero_le _) hj)
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj))
    have hmsingle : m = Finsupp.single j 1 := by
      ext i; by_cases hij : i = j
      · subst hij; simp [hjeq]
      · rw [Finsupp.single_eq_of_ne hij]; by_contra hne
        have hi : i ∈ m.support := Finsupp.mem_support_iff.mpr hne
        have hsub : ({i, j} : Finset (Fin n)) ⊆ m.support := fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hpair : m i + m j ≤ m.sum fun _ e ↦ e := by
          rw [← Finset.sum_pair hij]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
        have hipos : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr hne
        omega
    have hpos : 0 < (Finset.univ.filter (fun i : Fin n ↦ Finsupp.single i 1 ∈ Q.support)).card :=
      Finset.card_pos.mpr ⟨j, by simpa [← hmsingle] using hm⟩
    have := hle0.2; omega
  | d + 2 =>
    rw [hdeg] at hle0; rcases hle0 with ⟨_, _, _, _, _, hQeq⟩
    have hQ0 : Q = 0 := by simpa using hQeq
    simp [hQ0] at hdeg

/-- For any polynomial $P$ of degree at most $d$, $\mathrm{rk}_{d, S}(P) \le \mathrm{rk}_S(P) + 1$.
-/
theorem polyRankDegOn_le_polyRankOn_add_one {d : ℕ} {S : Finset F} {P : MvPolynomial (Fin n) F}
    (hd : P.totalDegree ≤ d) : polyRankDegOn d S P ≤ polyRankOn S P + 1 := by
  obtain ⟨Q, hQdeg, hPQ, hQrank⟩ := exists_polyRankOn S P
  have hQd : Q.totalDegree ≤ d := hQdeg.trans hd
  have hstep : polyRankDegOn d S P ≤ polyRankDeg d Q := polyRankDegOn_le_of_agreesOn hQd hPQ
  rcases eq_or_lt_of_le hQd with hEq | hLt
  · rw [← hQrank, polyRank, hEq]; exact hstep.trans (Nat.le_succ _)
  · rcases lt_or_ge d 2 with hd2 | hd2
    · have hd1 : d = 1 := by omega
      subst hd1
      have hQ0 : Q.totalDegree = 0 := by omega
      have hzero : HasPolyRankDegLe 1 0 Q := by
        refine ⟨by omega, ?_⟩
        have hempty : Finset.univ.filter (fun i : Fin n ↦ Finsupp.single i 1 ∈ Q.support) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro i _ hmem
          have := MvPolynomial.le_totalDegree hmem
          rw [Finsupp.sum_single_index rfl, hQ0] at this; omega
        simp [hempty]
      have hdeg1 : polyRankDeg 1 Q = 0 := Nat.eq_zero_of_le_zero (Nat.sInf_le hzero)
      omega
    · have := polyRankDeg_of_totalDegree_lt hd2 hLt; omega

/-- If $P$ has degree at most $d$ and does not agree on $S^n$ with any nonzero constant, then
$\mathrm{rk}_{d, S}(P) \le \mathrm{rk}_S(P)$. -/
theorem polyRankDegOn_le_polyRankOn_of_not_const {d : ℕ} {S : Finset F}
    {P : MvPolynomial (Fin n) F} (hd : P.totalDegree ≤ d)
    (hconst : ∀ c : F, c ≠ 0 → ¬ AgreesOn S P (MvPolynomial.C c)) :
    polyRankDegOn d S P ≤ polyRankOn S P := by
  obtain ⟨Q, hQdeg, hPQ, hQrank⟩ := exists_polyRankOn S P
  have hQd : Q.totalDegree ≤ d := hQdeg.trans hd
  have hstep : polyRankDegOn d S P ≤ polyRankDeg d Q := polyRankDegOn_le_of_agreesOn hQd hPQ
  rcases eq_or_lt_of_le hQd with hEq | hLt
  · rw [← hQrank, polyRank, hEq]; exact hstep
  · rcases eq_or_ne Q.totalDegree 0 with hQ0 | hQpos
    · have hQC : Q = MvPolynomial.C (Q.coeff 0) := eq_C_of_totalDegree_eq_zero hQ0
      have hc0 : Q.coeff 0 = 0 := by by_contra hc; exact hconst (Q.coeff 0) hc (hQC ▸ hPQ)
      have hQzero : Q = 0 := by rw [hQC, hc0, map_zero]
      rw [hQzero, polyRankDeg_zero_poly] at hstep; omega
    · have hd2 : 2 ≤ d := by omega
      have hle1 : polyRankDeg d Q ≤ 1 := polyRankDeg_of_totalDegree_lt hd2 hLt
      have hge1 : 1 ≤ polyRank Q := one_le_polyRank_of_totalDegree_pos (Nat.pos_of_ne_zero hQpos)
      omega

end PolyRank

/-! ### Weighted box norms -/

section BoxNorm

variable {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]

/-- Fourth power of the weighted box norm of `f : W₁ × W₂ → ℂ` under `D₁` and `D₂`. -/
noncomputable def boxNormFourth (D₁ : PMF W₁) (D₂ : PMF W₂) (f : W₁ × W₂ → ℂ) : ℂ :=
  ∑ u₁ : W₁, ∑ u₁' : W₁, ∑ u₂ : W₂, ∑ u₂' : W₂,
    ((D₁ u₁).toReal : ℂ) * ((D₁ u₁').toReal : ℂ) * ((D₂ u₂).toReal : ℂ) * ((D₂ u₂').toReal : ℂ) *
    (f (u₁, u₂) * starRingEnd ℂ (f (u₁, u₂')) * starRingEnd ℂ (f (u₁', u₂)) * f (u₁', u₂'))

lemma boxNormFourth_def (D₁ : PMF W₁) (D₂ : PMF W₂) (f : W₁ × W₂ → ℂ) :
    boxNormFourth D₁ D₂ f =
      ∑ u₁ : W₁, ∑ u₁' : W₁, ∑ u₂ : W₂, ∑ u₂' : W₂,
        ((D₁ u₁).toReal : ℂ) * ((D₁ u₁').toReal : ℂ) *
        ((D₂ u₂).toReal : ℂ) * ((D₂ u₂').toReal : ℂ) *
        (f (u₁, u₂) * starRingEnd ℂ (f (u₁, u₂')) *
          starRingEnd ℂ (f (u₁', u₂)) * f (u₁', u₂')) := by rfl

/-- The weighted box norm $\|f\|_\square$ of `f : W₁ × W₂ → ℂ` under `D₁` and `D₂`. -/
noncomputable def boxNorm (D₁ : PMF W₁) (D₂ : PMF W₂) (f : W₁ × W₂ → ℂ) : ℝ :=
  ((boxNormFourth D₁ D₂ f).re) ^ ((4 : ℝ)⁻¹)

lemma boxNorm_def (D₁ : PMF W₁) (D₂ : PMF W₂) (f : W₁ × W₂ → ℂ) :
    boxNorm D₁ D₂ f = ((boxNormFourth D₁ D₂ f).re) ^ ((4 : ℝ)⁻¹) := by rfl

/-- `boxNormFourth` equals a nonnegative real weighted sum of squared moduli. -/
theorem boxNormFourth_eq_sum_normSq (D₁ : PMF W₁) (D₂ : PMF W₂) (f : W₁ × W₂ → ℂ) :
    boxNormFourth D₁ D₂ f =
      ∑ u₂ : W₂, ∑ u₂' : W₂,
        (((D₂ u₂).toReal * (D₂ u₂').toReal *
          Complex.normSq (∑ u₁ : W₁, ((D₁ u₁).toReal : ℂ) *
            (f (u₁, u₂) * starRingEnd ℂ (f (u₁, u₂')))) : ℝ) : ℂ) := by
  let g : W₂ → W₂ → W₁ → ℂ := fun u₂ u₂' u₁ ↦
    ((D₁ u₁).toReal : ℂ) * (f (u₁, u₂) * starRingEnd ℂ (f (u₁, u₂')))
  rw [boxNormFourth_def]; symm
  calc
    ∑ u₂ : W₂, ∑ u₂' : W₂, (((D₂ u₂).toReal * (D₂ u₂').toReal *
          Complex.normSq (∑ u₁ : W₁, g u₂ u₂' u₁) : ℝ) : ℂ)
      = ∑ u₂ : W₂, ∑ u₂' : W₂, ∑ u₁ : W₁, ∑ u₁' : W₁,
          ((D₁ u₁).toReal : ℂ) * ((D₁ u₁').toReal : ℂ) *
          ((D₂ u₂).toReal : ℂ) * ((D₂ u₂').toReal : ℂ) *
          (f (u₁, u₂) * starRingEnd ℂ (f (u₁, u₂')) *
            starRingEnd ℂ (f (u₁', u₂)) * f (u₁', u₂')) := by
        refine Finset.sum_congr rfl fun u₂ _ ↦ Finset.sum_congr rfl fun u₂' _ ↦ ?_
        push_cast; rw [← Complex.mul_conj, map_sum, Finset.sum_mul]; simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₁' _ ↦ ?_
        simp only [g, map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
          RingHom.id_apply]
        ring
    _ = ∑ u₁ : W₁, ∑ u₁' : W₁, ∑ u₂ : W₂, ∑ u₂' : W₂,
          ((D₁ u₁).toReal : ℂ) * ((D₁ u₁').toReal : ℂ) *
          ((D₂ u₂).toReal : ℂ) * ((D₂ u₂').toReal : ℂ) *
          (f (u₁, u₂) * starRingEnd ℂ (f (u₁, u₂')) *
            starRingEnd ℂ (f (u₁', u₂)) * f (u₁', u₂')) := by
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext u₂'; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext u₁; rw [Finset.sum_comm]; arg 2; ext u₂'; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext u₁; rw [Finset.sum_comm]

/-- `boxNormFourth` has vanishing imaginary part. -/
theorem boxNormFourth_im_eq_zero (D₁ : PMF W₁) (D₂ : PMF W₂) (f : W₁ × W₂ → ℂ) :
    (boxNormFourth D₁ D₂ f).im = 0 := by rw [boxNormFourth_eq_sum_normSq]; simp

/-- The real part of `boxNormFourth` is nonnegative. -/
theorem boxNormFourth_re_nonneg (D₁ : PMF W₁) (D₂ : PMF W₂) (f : W₁ × W₂ → ℂ) :
    0 ≤ (boxNormFourth D₁ D₂ f).re := by
  rw [boxNormFourth_eq_sum_normSq]; simp only [Complex.re_sum, Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Complex.normSq_nonneg _)

/-- The weighted box norm is nonnegative. -/
theorem boxNorm_nonneg (D₁ : PMF W₁) (D₂ : PMF W₂) (f : W₁ × W₂ → ℂ) :
    0 ≤ boxNorm D₁ D₂ f := Real.rpow_nonneg (boxNormFourth_re_nonneg D₁ D₂ f) _

/-- The fourth power of `boxNorm` recovers `(boxNormFourth D₁ D₂ f).re`. -/
theorem boxNorm_pow_four (D₁ : PMF W₁) (D₂ : PMF W₂) (f : W₁ × W₂ → ℂ) :
    (boxNorm D₁ D₂ f) ^ 4 = (boxNormFourth D₁ D₂ f).re := by
  rw [boxNorm_def, ← Real.rpow_natCast, ← Real.rpow_mul (boxNormFourth_re_nonneg D₁ D₂ f)]
  norm_num

end BoxNorm

end Papers.arxiv_2209_04932
