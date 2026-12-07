module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mostafa Hassanlou, Ebrahim Abbasi, Mehdi
   Kanani Arpatapeh, Sepideh Nasresfahani, "Product-type operators between minimal M\"{o}bius
   invariant spaces and Zygmund type spaces", arXiv:2210.04336,
   https://arxiv.org/abs/2210.04336v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04336.EssentialNorm

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Pairing

/-!
# Atomic Möbius Decomposition and Norm Equivalence for $B_1$ (`main.tex:109-117`)

Establishes the full equivalence between the atomic Möbius definition of the minimal
Möbius-invariant space $B_1$ (`HasMoebiusAtomicRep` and `moebiusAtomicNorm`) and the
derivative-integral characterization `MinimalMoebiusSpace` ($f'' \in L^1(\mathbb{D}, dA)$
with norm $|f(0)| + |f'(0)| + \int_{\mathbb{D}} |f''(z)|\,dA(z)$) from Eq. (2) of
Hassanlou, Abbasi, Kanani Arpatapeh, and Nasresfahani (`arXiv:2210.04336v1`, `main.tex:109-117`):

* `MinimalMoebiusSpace.diskMoebiusAtom`: each Möbius involution
  $\sigma_a(z) = \frac{a - z}{1 - \overline{a}z}$ ($a \in \mathbb{D}$) lies in
  `MinimalMoebiusSpace` with $\|\sigma_a\|_{B_1} \le 6$.
* `MinimalMoebiusSpace.hasMoebiusAtomicRep_iff_memLp` and
  `MinimalMoebiusSpace.hasMoebiusAtomicRep_iff_mem_minimalMoebiusSpace`: a holomorphic function
  $f \in H(\mathbb{D})$ satisfies `HasMoebiusAtomicRep f` if and only if
  $f'' \in L^1(\mathbb{D}, dA)$ (i.e., $f$ belongs to `MinimalMoebiusSpace`).
* `MinimalMoebiusSpace.norm_equiv_moebiusAtomicNorm` and
  `MinimalMoebiusSpace.moebiusAtomicNorm_equiv_norm`: two-sided norm equivalence Eq. (2)
  ($C_1 \|f\|_{B_1,\mathrm{at}} \le \|f\|_{B_1} \le C_2 \|f\|_{B_1,\mathrm{at}}$).
* `AtomicMoebiusSpace`: Banach space of functions in $B_1$ equipped directly with
  `moebiusAtomicNorm`, together with the continuous linear isomorphism
  `AtomicMoebiusSpace.toMinimalMoebiusSpace : AtomicMoebiusSpace ≃L[ℂ] MinimalMoebiusSpace`
  and transfer lemmas showing boundedness, essential norm (up to equivalence constants), and
  compactness of $T^m_{u,v,\varphi}$ coincide under both norms.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_04336

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

namespace MinimalMoebiusSpace

/-! ## Section 1: Möbius Involutions $\sigma_a$ in $B_1$ -/

private lemma integrable_diskArea_of_continuousOn_bdd' {E : Type*} [NormedAddCommGroup E]
    {f : ℂ → E} (hf : ContinuousOn f (ball (0 : ℂ) 1)) {C : ℝ}
    (hC : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ C) :
    Integrable f diskAreaMeasure := by
  have hmeas : AEStronglyMeasurable f diskAreaMeasure :=
    aestronglyMeasurable_diskAreaMeasure_of_continuousOn hf
  have h1 : Integrable (fun z : ℂ ↦ ‖(DiskBergmanSpace.monomial 1 0 : ℂ → ℂ) z‖ * C)
      diskAreaMeasure :=
    ((DiskBergmanSpace.monomial 1 0).integrable_diskArea.norm.mul_const C)
  refine h1.mono' hmeas ?_
  filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
  rw [DiskBergmanSpace.monomial_apply_of_mem 1 0 hz, pow_zero, norm_one, one_mul]
  exact hC z hz

private lemma iteratedDeriv_two_diskMoebius {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) :
    iteratedDeriv 2 (diskMoebius a) z =
      -2 * star a * ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - star a * z) ^ 3 := by
  have hderiv : deriv (diskMoebius a) =ᶠ[𝓝 z]
      fun w ↦ -((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * ((1 - star a * w) ^ 2)⁻¹ := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    rw [(hasDerivAt_diskMoebius (one_sub_star_mul_ne_zero_of_mem_ball ha hw)).deriv, div_eq_mul_inv]
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv.deriv_eq]
  have hden : 1 - star a * z ≠ 0 := one_sub_star_mul_ne_zero_of_mem_ball ha hz
  have h1 : HasDerivAt (fun w : ℂ ↦ 1 - star a * w) (-star a) z := by
    simpa using ((hasDerivAt_id z).const_mul (star a)).const_sub (1 : ℂ)
  have h2 : HasDerivAt (fun w : ℂ ↦ (1 - star a * w) ^ 2)
      (2 * (1 - star a * z) ^ (2 - 1) * (-star a)) z := h1.pow 2
  have h3 : HasDerivAt (fun w : ℂ ↦ ((1 - star a * w) ^ 2)⁻¹)
      (-(2 * (1 - star a * z) ^ (2 - 1) * (-star a)) / ((1 - star a * z) ^ 2) ^ 2) z :=
    h2.inv (pow_ne_zero 2 hden)
  rw [(h3.const_mul (-((1 - ‖a‖ ^ 2 : ℝ) : ℂ))).deriv]
  field_simp [hden]
  ring

private lemma memLp_iteratedDeriv_two_diskMoebius {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    MemLp (iteratedDeriv 2 (diskMoebius a)) (ENNReal.ofReal 1) diskAreaMeasure := by
  rw [ENNReal.ofReal_one, memLp_one_iff_integrable]
  have hcont : ContinuousOn (iteratedDeriv 2 (diskMoebius a)) (ball (0 : ℂ) 1) := by
    have hdiv :
        ContinuousOn (fun z : ℂ ↦ (-2 * star a * ((1 - ‖a‖ ^ 2 : ℝ) : ℂ)) /
          (1 - star a * z) ^ 3) (ball (0 : ℂ) 1) :=
      continuousOn_const.div
        ((continuous_const.sub (continuous_const.mul continuous_id)).pow 3).continuousOn
        fun z hz ↦ pow_ne_zero 3 (one_sub_star_mul_ne_zero_of_mem_ball ha hz)
    exact hdiv.congr fun z hz ↦ iteratedDeriv_two_diskMoebius ha hz
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have h1a : 0 < 1 - ‖a‖ := sub_pos.mpr ha_lt
  refine integrable_diskArea_of_continuousOn_bdd' hcont
    (C := 2 * (1 - ‖a‖ ^ 2) / (1 - ‖a‖) ^ 3) fun z hz ↦ ?_
  rw [iteratedDeriv_two_diskMoebius ha hz, norm_div, norm_mul, norm_mul, norm_neg,
    Complex.norm_ofNat, norm_star, norm_pow]
  have h1a2 : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  rw [Complex.norm_of_nonneg h1a2]
  have hden : 1 - ‖a‖ ≤ ‖1 - star a * z‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (star a * z)
    rw [norm_one, norm_mul, norm_star] at htri
    nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg a, norm_nonneg z]
  refine div_le_div₀ (by positivity) ?_ (pow_pos h1a 3) (pow_le_pow_left₀ h1a.le hden 3)
  calc
    2 * ‖a‖ * (1 - ‖a‖ ^ 2) ≤ 2 * 1 * (1 - ‖a‖ ^ 2) := by
      gcongr
    _ = 2 * (1 - ‖a‖ ^ 2) := by ring

/-- The involutive Möbius atom $\sigma_a(z) = \frac{a - z}{1 - \overline{a}z}$ as an element of
`MinimalMoebiusSpace` for $a \in \mathbb{D}$. -/
def diskMoebiusAtom (a : ℂ) (ha : a ∈ ball (0 : ℂ) 1) : MinimalMoebiusSpace :=
  mkOfDifferentiableOn (diskMoebius a) (differentiableOn_diskMoebius ha)
    (memLp_iteratedDeriv_two_diskMoebius ha)

@[simp]
theorem diskMoebiusAtom_apply_of_mem {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) :
    diskMoebiusAtom a ha z = diskMoebius a z := by
  rw [diskMoebiusAtom]
  exact mkOfDifferentiableOn_apply_of_mem _ _ _ hz

/-- Uniform $B_1$-norm bound $\|\sigma_a\|_{B_1} \le 6$ for every $a \in \mathbb{D}$. -/
theorem norm_diskMoebiusAtom_le {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ‖diskMoebiusAtom a ha‖ ≤ 6 := by
  rw [norm_eq]
  have hz0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have h1a2 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hf0 : ‖diskMoebiusAtom a ha 0‖ ≤ 1 := by
    rw [diskMoebiusAtom_apply_of_mem ha hz0, diskMoebius_apply_zero]
    exact ha_lt.le
  have hdf0 : ‖deriv (diskMoebiusAtom a ha) 0‖ ≤ 1 := by
    have hev : (diskMoebiusAtom a ha : ℂ → ℂ) =ᶠ[𝓝 0] diskMoebius a := by
      filter_upwards [isOpen_ball.mem_nhds hz0] with w hw
      exact diskMoebiusAtom_apply_of_mem ha hw
    rw [hev.deriv_eq, (hasDerivAt_diskMoebius (one_sub_star_mul_ne_zero_of_mem_ball ha hz0)).deriv]
    simp only [mul_zero, sub_zero, one_pow, div_one, norm_neg,
      Complex.norm_of_nonneg h1a2.le]
    nlinarith [sq_nonneg ‖a‖]
  have hint : ∫ z, ‖(diskMoebiusAtom a ha).deriv2Bergman z‖ ∂diskAreaMeasure ≤ 4 := by
    have hpt : ∀ᵐ z ∂diskAreaMeasure,
        ‖(diskMoebiusAtom a ha).deriv2Bergman z‖ ≤
          (2 * (1 - ‖a‖ ^ 2)) * ‖1 - star a * z‖ ^ (-3 : ℝ) := by
      filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
      rw [← (diskMoebiusAtom a ha).iteratedDeriv_two_eq_deriv2Bergman hz]
      have hev : (diskMoebiusAtom a ha : ℂ → ℂ) =ᶠ[𝓝 z] diskMoebius a := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        exact diskMoebiusAtom_apply_of_mem ha hw
      rw [hev.iteratedDeriv_eq 2, iteratedDeriv_two_diskMoebius ha hz, norm_div, norm_mul,
        norm_mul, norm_neg, Complex.norm_ofNat, norm_star,
        Complex.norm_of_nonneg h1a2.le, norm_pow, div_eq_mul_inv,
        show (‖1 - star a * z‖ ^ 3)⁻¹ = ‖1 - star a * z‖ ^ (-3 : ℝ) by
          rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg _),
            Real.rpow_natCast]]
      calc
        2 * ‖a‖ * (1 - ‖a‖ ^ 2) * ‖1 - star a * z‖ ^ (-3 : ℝ)
            ≤ 2 * 1 * (1 - ‖a‖ ^ 2) * ‖1 - star a * z‖ ^ (-3 : ℝ) := by
              gcongr
        _ = 2 * (1 - ‖a‖ ^ 2) * ‖1 - star a * z‖ ^ (-3 : ℝ) := by ring
    have hint3 : Integrable (fun z : ℂ ↦ ‖1 - star a * z‖ ^ (-3 : ℝ)) diskAreaMeasure := by
      have hcont : ContinuousOn (fun z : ℂ ↦ ‖1 - star a * z‖ ^ (-3 : ℝ)) (ball (0 : ℂ) 1) :=
        ContinuousOn.rpow_const
          (continuous_const.sub (continuous_const.mul continuous_id)).norm.continuousOn
          fun z hz ↦ Or.inl (norm_pos_iff.mpr (one_sub_star_mul_ne_zero_of_mem_ball ha hz)).ne'
      have h1a : 0 < 1 - ‖a‖ := sub_pos.mpr ha_lt
      refine integrable_diskArea_of_continuousOn_bdd' hcont (C := (1 - ‖a‖) ^ (-3 : ℝ))
        fun z hz ↦ ?_
      have hden : 1 - ‖a‖ ≤ ‖1 - star a * z‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (star a * z)
        rw [norm_one, norm_mul, norm_star] at htri
        nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg a, norm_nonneg z]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow_of_nonpos h1a hden (by norm_num)
    have hle1 : ∫ z, ‖(diskMoebiusAtom a ha).deriv2Bergman z‖ ∂diskAreaMeasure ≤
        (2 * (1 - ‖a‖ ^ 2)) * ∫ z, ‖1 - star a * z‖ ^ (-3 : ℝ) ∂diskAreaMeasure := by
      rw [← integral_const_mul, ← diskArea_eq_diskAreaMeasure]
      exact integral_mono_ae (diskMoebiusAtom a ha).deriv2Bergman.integrable_diskArea.norm
        (hint3.const_mul _) hpt
    have hle2 : ∫ z, ‖1 - star a * z‖ ^ (-3 : ℝ) ∂diskAreaMeasure ≤ 2 / (1 - ‖a‖ ^ 2) := by
      rw [← diskArea_eq_diskAreaMeasure]
      exact integral_norm_one_sub_star_mul_rpow_neg_three_le ha
    calc
      ∫ z, ‖(diskMoebiusAtom a ha).deriv2Bergman z‖ ∂diskAreaMeasure
          ≤ (2 * (1 - ‖a‖ ^ 2)) * (2 / (1 - ‖a‖ ^ 2)) :=
            hle1.trans (mul_le_mul_of_nonneg_left hle2 (by positivity))
      _ = 4 := by field_simp [h1a2.ne']; ring
  linarith

/-! ## Section 2: From Atomic Representations to $B_1$ -/

/-- Any function $f : \mathbb{C} \to \mathbb{C}$ admitting an atomic Möbius representation
`HasMoebiusAtomicRep f` agrees on $\mathbb{D}$ with an element $g \in \mathrm{MinimalMoebiusSpace}$
satisfying $\|g\|_{B_1} \le 6 \sum_{k=0}^\infty |c_k|$. -/
theorem exists_minimalMoebiusSpace_of_atomicRep {f : ℂ → ℂ} {c a : ℕ → ℂ}
    (ha : ∀ k : ℕ, a k ∈ ball (0 : ℂ) 1) (hc : Summable (fun k : ℕ ↦ ‖c k‖))
    (hf : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ c k * diskMoebius (a k) z) (f z)) :
    ∃ g : MinimalMoebiusSpace,
      (∀ z ∈ ball (0 : ℂ) 1, g z = f z) ∧ ‖g‖ ≤ 6 * ∑' k : ℕ, ‖c k‖ := by
  let u : ℕ → MinimalMoebiusSpace := fun k ↦ c k • diskMoebiusAtom (a k) (ha k)
  have hu_norm : ∀ k : ℕ, ‖u k‖ ≤ 6 * ‖c k‖ := fun k ↦ by
    dsimp only [u]
    rw [norm_smul]
    calc
      ‖c k‖ * ‖diskMoebiusAtom (a k) (ha k)‖ ≤ ‖c k‖ * 6 :=
        mul_le_mul_of_nonneg_left (norm_diskMoebiusAtom_le (ha k)) (norm_nonneg _)
      _ = 6 * ‖c k‖ := by ring
  have hsum_norm : Summable (fun k : ℕ ↦ ‖u k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hu_norm (hc.mul_left 6)
  have hsum : Summable u := hsum_norm.of_norm
  refine ⟨∑' k : ℕ, u k, fun z hz ↦ ?_, ?_⟩
  · have heval := (evalCLM z).hasSum hsum.hasSum
    rw [evalCLM_apply] at heval
    have heval' : HasSum (fun k : ℕ ↦ c k * diskMoebius (a k) z) ((∑' k : ℕ, u k) z) :=
      heval.congr_fun fun k ↦ by
        simp [u, evalCLM_apply, diskMoebiusAtom_apply_of_mem (ha k) hz]
    exact heval'.unique (hf z hz)
  · calc
      ‖∑' k : ℕ, u k‖ ≤ ∑' k : ℕ, ‖u k‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' k : ℕ, 6 * ‖c k‖ := hsum_norm.tsum_le_tsum hu_norm (hc.mul_left 6)
      _ = 6 * ∑' k : ℕ, ‖c k‖ := tsum_mul_left

/-- Direction `≤ C₂ ‖f‖_{B₁,at}` of Eq. (2) (`main.tex:116`) whenever `HasMoebiusAtomicRep f`
holds. -/
theorem norm_le_six_mul_moebiusAtomicNorm (f : MinimalMoebiusSpace)
    (hf : HasMoebiusAtomicRep f) :
    ‖f‖ ≤ 6 * moebiusAtomicNorm f := by
  have hdiv : ‖f‖ / 6 ≤ moebiusAtomicNorm f := by
    rw [hasMoebiusAtomicRep_iff] at hf
    rcases hf with ⟨c₀, a₀, ha₀, hc₀, hsum₀⟩
    rw [moebiusAtomicNorm_def]
    refine le_csInf ⟨∑' k, ‖c₀ k‖, c₀, a₀, ha₀, hc₀, hsum₀, rfl⟩ ?_
    rintro S ⟨c, a, ha, hc, hsum, rfl⟩
    obtain ⟨g, hg_eq, hg_norm⟩ := exists_minimalMoebiusSpace_of_atomicRep ha hc hsum
    have hfg : f = g := ext fun z hz ↦ (hg_eq z hz).symm
    rw [← hfg] at hg_norm
    linarith
  linarith

/-! ## Section 3: Finite Atomic Approximations and Atomic Decomposition of $B_1$ -/

/-- Evaluates a finite linear combination of Möbius atoms `(c, a)` at `z : ℂ`. -/
def finAtomicEval (l : List (ℂ × ℂ)) (z : ℂ) : ℂ :=
  (l.map fun p ↦ p.1 * diskMoebius p.2 z).sum

/-- Total $\ell^1$ coefficient cost $\sum |c_j|$ of a finite list of atomic pairs `(c, a)`. -/
def finAtomicCost (l : List (ℂ × ℂ)) : ℝ :=
  (l.map fun p ↦ ‖p.1‖).sum

/-- Predicate asserting that `l` is a finite atomic Möbius representation of `g` on $\mathbb{D}$
with all atom centers `p.2 ∈ ball (0 : ℂ) 1`. -/
def FinAtomicList (g : MinimalMoebiusSpace) (l : List (ℂ × ℂ)) : Prop :=
  (∀ p ∈ l, p.2 ∈ ball (0 : ℂ) 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, g z = finAtomicEval l z

theorem finAtomicList_iff {g : MinimalMoebiusSpace} {l : List (ℂ × ℂ)} :
    FinAtomicList g l ↔
      (∀ p ∈ l, p.2 ∈ ball (0 : ℂ) 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, g z = finAtomicEval l z :=
  Iff.rfl

@[simp]
theorem finAtomicCost_nil : finAtomicCost [] = 0 := by
  simp [finAtomicCost]

@[simp]
theorem finAtomicCost_singleton (c a : ℂ) : finAtomicCost [(c, a)] = ‖c‖ := by
  simp [finAtomicCost]

theorem sum_range_getElem_finAtomicCost (L : List (ℂ × ℂ)) :
    (∑ j ∈ Finset.range L.length,
      ‖if h : j < L.length then L[j].1 else 0‖) = finAtomicCost L := by
  dsimp only [finAtomicCost]
  induction L with
  | nil => simp
  | cons p ps ih =>
    simp only [List.length_cons, Finset.sum_range_succ', Nat.zero_lt_succ, ↓reduceDIte,
      List.getElem_cons_zero, List.getElem_cons_succ, List.map_cons, List.sum_cons]
    rw [add_comm]
    congr 1
    rw [← ih]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < ps.length := Finset.mem_range.mp hj
    simp [hj_lt, Nat.succ_lt_succ hj_lt]

theorem sum_range_getElem_finAtomicEval (L : List (ℂ × ℂ)) (z : ℂ) :
    (∑ j ∈ Finset.range L.length,
      (if h : j < L.length then L[j].1 else 0) *
        diskMoebius (if h : j < L.length then L[j].2 else 0) z) = finAtomicEval L z := by
  dsimp only [finAtomicEval]
  induction L with
  | nil => simp
  | cons p ps ih =>
    simp only [List.length_cons, Finset.sum_range_succ', Nat.zero_lt_succ, ↓reduceDIte,
      List.getElem_cons_zero, List.getElem_cons_succ, List.map_cons, List.sum_cons]
    rw [add_comm]
    congr 1
    rw [← ih]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < ps.length := Finset.mem_range.mp hj
    simp [hj_lt, Nat.succ_lt_succ hj_lt]

theorem finAtomicCost_nonneg (l : List (ℂ × ℂ)) : 0 ≤ finAtomicCost l := by
  dsimp only [finAtomicCost]
  induction l with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [norm_nonneg p.1]

theorem finAtomicList_nil : FinAtomicList 0 [] := by
  exact ⟨fun _ h ↦ by simp at h, fun _ _ ↦ by simp [finAtomicEval]⟩

theorem finAtomicList_singleton (c a : ℂ) (ha : a ∈ ball (0 : ℂ) 1) :
    FinAtomicList (c • diskMoebiusAtom a ha) [(c, a)] := by
  refine ⟨fun p hp ↦ ?_, fun z hz ↦ ?_⟩
  · simp only [List.mem_singleton] at hp
    simpa [hp] using ha
  · simp [finAtomicEval, diskMoebiusAtom_apply_of_mem ha hz]

theorem finAtomicList_append {g₁ g₂ : MinimalMoebiusSpace} {l₁ l₂ : List (ℂ × ℂ)}
    (h₁ : FinAtomicList g₁ l₁) (h₂ : FinAtomicList g₂ l₂) :
    FinAtomicList (g₁ + g₂) (l₁ ++ l₂) := by
  refine ⟨fun p hp ↦ ?_, fun z hz ↦ ?_⟩
  · rcases List.mem_append.mp hp with hp1 | hp2
    · exact h₁.1 p hp1
    · exact h₂.1 p hp2
  · simp only [add_apply, h₁.2 z hz, h₂.2 z hz, finAtomicEval, List.map_append, List.sum_append]

theorem finAtomicCost_append (l₁ l₂ : List (ℂ × ℂ)) :
    finAtomicCost (l₁ ++ l₂) = finAtomicCost l₁ + finAtomicCost l₂ := by
  simp [finAtomicCost]

theorem finAtomicList_sub {g₁ g₂ : MinimalMoebiusSpace} {l₁ l₂ : List (ℂ × ℂ)}
    (h₁ : FinAtomicList g₁ l₁) (h₂ : FinAtomicList g₂ l₂) :
    FinAtomicList (g₁ - g₂) (l₁ ++ l₂.map fun p ↦ (-p.1, p.2)) := by
  refine ⟨fun p hp ↦ ?_, fun z hz ↦ ?_⟩
  · rcases List.mem_append.mp hp with hp1 | hp2
    · exact h₁.1 p hp1
    · rcases List.mem_map.mp hp2 with ⟨q, hq, rfl⟩
      exact h₂.1 q hq
  · simp only [sub_apply, h₁.2 z hz, h₂.2 z hz, finAtomicEval, List.map_append, List.sum_append,
      List.map_map, Function.comp_def, neg_mul]
    rw [sub_eq_add_neg]
    congr 1
    have hneg : ∀ l : List (ℂ × ℂ),
        -(l.map fun p ↦ p.1 * diskMoebius p.2 z).sum =
          (l.map fun p ↦ -(p.1 * diskMoebius p.2 z)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons q qs ih =>
        rw [List.map_cons, List.sum_cons, neg_add, ih, List.map_cons, List.sum_cons]
    exact hneg l₂

theorem finAtomicCost_neg_map (l : List (ℂ × ℂ)) :
    finAtomicCost (l.map fun p ↦ (-p.1, p.2)) = finAtomicCost l := by
  simp [finAtomicCost, List.map_map, Function.comp_def]

theorem finAtomicList_smul (α : ℂ) {g : MinimalMoebiusSpace} {l : List (ℂ × ℂ)}
    (h : FinAtomicList g l) :
    FinAtomicList (α • g) (l.map fun p ↦ (α * p.1, p.2)) := by
  refine ⟨fun p hp ↦ ?_, fun z hz ↦ ?_⟩
  · rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact h.1 q hq
  · simp only [smul_apply, h.2 z hz, finAtomicEval, List.map_map, Function.comp_def]
    have hmul : ∀ l : List (ℂ × ℂ),
        α * (l.map fun p ↦ p.1 * diskMoebius p.2 z).sum =
          (l.map fun p ↦ α * p.1 * diskMoebius p.2 z).sum := by
      intro l
      induction l with
      | nil => simp
      | cons q qs ih =>
        rw [List.map_cons, List.sum_cons, mul_add, ih, List.map_cons, List.sum_cons, mul_assoc]
    exact hmul l

theorem finAtomicCost_smul (α : ℂ) (l : List (ℂ × ℂ)) :
    finAtomicCost (l.map fun p ↦ (α * p.1, p.2)) = ‖α‖ * finAtomicCost l := by
  simp only [finAtomicCost, List.map_map, Function.comp_def, norm_mul]
  induction l with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

theorem exists_finAtomicList_sum {ι : Type*} (s : Finset ι)
    (g : ι → MinimalMoebiusSpace) (M : ι → ℝ)
    (h : ∀ i ∈ s, ∃ l, FinAtomicList (g i) l ∧ finAtomicCost l ≤ M i) :
    ∃ l, FinAtomicList (∑ i ∈ s, g i) l ∧ finAtomicCost l ≤ ∑ i ∈ s, M i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[], finAtomicList_nil, by simp [finAtomicCost]⟩
  | @insert a s has ih =>
    have ha : ∃ l, FinAtomicList (g a) l ∧ finAtomicCost l ≤ M a :=
      h a (Finset.mem_insert_self a s)
    have hs : ∃ l, FinAtomicList (∑ i ∈ s, g i) l ∧ finAtomicCost l ≤ ∑ i ∈ s, M i :=
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    rcases ha with ⟨la, hla, hca⟩
    rcases hs with ⟨ls, hls, hcs⟩
    refine ⟨la ++ ls, ?_, ?_⟩
    · rw [Finset.sum_insert has]
      exact finAtomicList_append hla hls
    · rw [finAtomicCost_append, Finset.sum_insert has]
      exact add_le_add hca hcs

theorem exists_finAtomicList_of_finSum {N : ℕ} (c : Fin N → ℂ) (a : Fin N → ℂ)
    (ha : ∀ i : Fin N, a i ∈ ball (0 : ℂ) 1) :
    ∃ l : List (ℂ × ℂ),
      FinAtomicList (∑ i : Fin N, c i • diskMoebiusAtom (a i) (ha i)) l ∧
      finAtomicCost l ≤ ∑ i : Fin N, ‖c i‖ := by
  refine exists_finAtomicList_sum Finset.univ
    (fun i : Fin N ↦ c i • diskMoebiusAtom (a i) (ha i)) (fun i : Fin N ↦ ‖c i‖) ?_
  intro i _
  exact ⟨[(c i, a i)], finAtomicList_singleton (c i) (a i) (ha i), by simp [finAtomicCost]⟩

/-! ### Step 3a: Finite Atomic Approximation of the Constant Function $\mathbf{1}$ -/

private lemma sum_root_inv_pow (m : ℕ) :
    ∑ k : Fin 32, (Complex.exp (-I * ((2 * Real.pi / 32 : ℝ) : ℂ))) ^ ((k : ℕ) * m) =
      if 32 ∣ m then (32 : ℂ) else 0 := by
  let ω : ℂ := Complex.exp (-I * ((2 * Real.pi / 32 : ℝ) : ℂ)) ^ m
  have hsum : (∑ k : Fin 32,
      (Complex.exp (-I * ((2 * Real.pi / 32 : ℝ) : ℂ))) ^ ((k : ℕ) * m)) =
      ∑ k ∈ Finset.range 32, ω ^ k := by
    rw [Fin.sum_univ_eq_sum_range
      (fun k : ℕ ↦ Complex.exp (-I * ((2 * Real.pi / 32 : ℝ) : ℂ)) ^ (k * m)) 32]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [ω]
    rw [← pow_mul, mul_comm m k]
  rw [hsum]
  by_cases hdiv : 32 ∣ m
  · simp only [hdiv, ↓reduceIte]
    rcases hdiv with ⟨q, rfl⟩
    have hω : ω = 1 := by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul]
      have harg : ((32 * q : ℕ) : ℂ) * (-I * ((2 * Real.pi / 32 : ℝ) : ℂ)) =
          ((-q : ℤ) : ℂ) * (2 * Real.pi * I) := by
        push_cast
        ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hω]
  · simp only [hdiv, ↓reduceIte]
    have hω1 : ω ≠ 1 := by
      intro hEq
      dsimp only [ω] at hEq
      rw [← Complex.exp_nat_mul] at hEq
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hEq
      have him := congrArg Complex.im hk
      have him_eq : -((m : ℝ) * (2 * Real.pi / 32)) = (k : ℝ) * (2 * Real.pi) := by
        simpa [mul_comm, mul_assoc, mul_left_comm] using him
      have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
      have hm_eq : (m : ℝ) = ((-k * 32 : ℤ) : ℝ) := by
        push_cast
        have hdiv_pi := mul_right_cancel₀ hpi
          (show (-((m : ℝ) / 16)) * Real.pi = ((k : ℝ) * 2) * Real.pi by linarith)
        linarith
      have hmnat : (m : ℤ) = -k * 32 := by exact_mod_cast hm_eq
      have h32 : (32 : ℤ) ∣ (m : ℤ) := ⟨-k, by linarith⟩
      exact hdiv (Int.natCast_dvd_natCast.mp h32)
    rw [geom_sum_eq hω1]
    have hpow : ω ^ 32 = 1 := by
      dsimp only [ω]
      rw [← pow_mul, ← Complex.exp_nat_mul]
      have harg : ((m * 32 : ℕ) : ℂ) * (-I * ((2 * Real.pi / 32 : ℝ) : ℂ)) =
          ((-m : ℤ) : ℂ) * (2 * Real.pi * I) := by
        push_cast
        ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hpow, sub_self, zero_div]

theorem exists_approx_monomial_zero :
    ∃ (u₁ : MinimalMoebiusSpace) (l₁ : List (ℂ × ℂ)),
      FinAtomicList u₁ l₁ ∧ finAtomicCost l₁ ≤ 2 ∧ ‖monomial 0 - u₁‖ ≤ 1 / 50 := by
  let ζ : Fin 32 → ℂ := fun k ↦
    Complex.exp (I * ((2 * Real.pi / 32 : ℝ) : ℂ) * (k : ℂ))
  let a : Fin 32 → ℂ := fun k ↦ (1 / 2 : ℂ) * ζ k
  let c : Fin 32 → ℂ := fun k ↦ (2 / 32 : ℂ) * (ζ k)⁻¹
  have hζ_norm : ∀ k : Fin 32, ‖ζ k‖ = 1 := fun k ↦ by
    dsimp only [ζ]
    have harg : I * ((2 * Real.pi / 32 : ℝ) : ℂ) * (k : ℂ) =
        (((2 * Real.pi / 32 * (k : ℝ) : ℝ) : ℂ)) * I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have ha : ∀ k : Fin 32, a k ∈ ball (0 : ℂ) 1 := fun k ↦ by
    rw [mem_ball_zero_iff]
    dsimp only [a]
    rw [norm_mul, hζ_norm k, mul_one]
    norm_num
  let u₁ : MinimalMoebiusSpace := ∑ k : Fin 32, c k • diskMoebiusAtom (a k) (ha k)
  obtain ⟨l₁, hl₁, hcost₁⟩ := exists_finAtomicList_of_finSum c a ha
  have hcost_le : finAtomicCost l₁ ≤ 2 := by
    refine hcost₁.trans ?_
    have hterm : ∀ k : Fin 32, ‖c k‖ = 2 / 32 := fun k ↦ by
      dsimp only [c]
      rw [norm_mul, norm_inv, hζ_norm k, inv_one, mul_one]
      norm_num
    norm_num [hterm]
  have hstar : ∀ k : Fin 32, star (ζ k) = (ζ k)⁻¹ := fun k ↦ by
    have hmul : ζ k * star (ζ k) = 1 := by
      rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ_norm k, one_pow,
        ofReal_one]
    exact eq_inv_of_mul_eq_one_right hmul
  have hζ_inv : ∀ k : Fin 32,
      (ζ k)⁻¹ = Complex.exp (-I * ((2 * Real.pi / 32 : ℝ) : ℂ)) ^ (k : ℕ) := fun k ↦ by
    rw [← Complex.exp_nat_mul]
    dsimp only [ζ]
    rw [← Complex.exp_neg]
    congr 1
    ring
  have hu₁_eq : ∀ z ∈ ball (0 : ℂ) 1,
      u₁ z = 1 - 3 * (z / 2) ^ 32 / (1 - (z / 2) ^ 32) := by
    intro z hz
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    let w : ℂ := z / 2
    have hw_lt : ‖w‖ < 1 / 2 := by
      dsimp only [w]
      rw [norm_div, Complex.norm_ofNat]
      linarith
    have hw_one : ‖w‖ < 1 := by linarith
    have hw32_lt : ‖w ^ 32‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg w) hw_one (by decide)
    have hw32_ne : 1 - w ^ 32 ≠ 0 := by
      intro h0
      have : (1 : ℝ) = ‖w ^ 32‖ := by rw [← sub_eq_zero.mp h0, norm_one]
      linarith
    have hterm : ∀ k : Fin 32,
        c k * diskMoebius (a k) z =
          (1 / 32 : ℂ) * (4 - 3 * (1 - w * (ζ k)⁻¹)⁻¹) := fun k ↦ by
      have hwζ_lt : ‖w * (ζ k)⁻¹‖ < 1 := by
        rw [norm_mul, norm_inv, hζ_norm k, inv_one, mul_one]
        exact hw_one
      have hden1 : 1 - w * (ζ k)⁻¹ ≠ 0 := by
        intro h0
        have : (1 : ℝ) = ‖w * (ζ k)⁻¹‖ := by rw [← sub_eq_zero.mp h0, norm_one]
        linarith
      have hden2 : 1 - star (a k) * z ≠ 0 := one_sub_star_mul_ne_zero_of_mem_ball (ha k) hz
      have h2ζ : ζ k * 2 - z ≠ 0 := by
        intro h0
        have heq : (2 : ℝ) = ‖z‖ := by
          rw [← one_mul (2 : ℝ), ← hζ_norm k, ← Complex.norm_ofNat, ← norm_mul,
            sub_eq_zero.mp h0]
        linarith
      have hζ_ne : ζ k ≠ 0 := Complex.exp_ne_zero _
      have h1w : 1 - w * (ζ k)⁻¹ = (ζ k * 2 - z) / (ζ k * 2) := by
        dsimp only [w]
        field_simp [hζ_ne]
      have h1a : 1 - (1 / 2 : ℂ) * (ζ k)⁻¹ * z = (ζ k * 2 - z) / (ζ k * 2) := by
        field_simp [hζ_ne]
      dsimp only [c, a, diskMoebius]
      rw [star_mul', hstar k]
      simp only [star_div₀, star_one, star_ofNat]
      rw [h1w, h1a, inv_div, div_div_eq_mul_div]
      apply mul_right_cancel₀ h2ζ
      rw [mul_assoc (2 / 32 * (ζ k)⁻¹), div_mul_cancel₀ _ h2ζ]
      have hrhs : (4 - 3 * (ζ k * 2 / (ζ k * 2 - z))) * (ζ k * 2 - z) =
          4 * (ζ k * 2 - z) - 3 * (ζ k * 2) := by
        rw [sub_mul, mul_assoc, div_mul_cancel₀ _ h2ζ]
      rw [mul_assoc (1 / 32 : ℂ), hrhs]
      have hmul : (ζ k)⁻¹ * ζ k = 1 := inv_mul_cancel₀ hζ_ne
      rw [show 2 / 32 * (ζ k)⁻¹ * ((1 / 2 * ζ k - z) * (ζ k * 2)) =
          (1 / 32 : ℂ) * (2 * ζ k - 4 * z) * ((ζ k)⁻¹ * ζ k) by ring, hmul, mul_one]
      ring
    have hu₁_sum : u₁ z = ∑ k : Fin 32, c k * diskMoebius (a k) z := by
      dsimp only [u₁]
      have hcoe : ∀ (s : Finset (Fin 32)) (F : Fin 32 → MinimalMoebiusSpace),
          (∑ k ∈ s, F k : MinimalMoebiusSpace) z = ∑ k ∈ s, F k z := by
        intro s F
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s his ih =>
          rw [Finset.sum_insert his, Finset.sum_insert his, add_apply, ih]
      rw [hcoe Finset.univ _]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_apply, diskMoebiusAtom_apply_of_mem (ha k) hz]
    rw [hu₁_sum]
    simp_rw [hterm]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hgeom_sum : (∑ k : Fin 32, 3 * (1 - w * (ζ k)⁻¹)⁻¹) = 3 * (32 / (1 - w ^ 32)) := by
      rw [← Finset.mul_sum]
      congr 1
      have hgeom : ∀ k : Fin 32,
          HasSum (fun m : ℕ ↦ (w * (ζ k)⁻¹) ^ m) ((1 - w * (ζ k)⁻¹)⁻¹) := fun k ↦ by
        refine hasSum_geometric_of_norm_lt_one ?_
        rw [norm_mul, norm_inv, hζ_norm k, inv_one, mul_one]
        exact hw_one
      have hsum_all : HasSum
          (fun m : ℕ ↦ ∑ k : Fin 32, (w * (ζ k)⁻¹) ^ m)
          (∑ k : Fin 32, (1 - w * (ζ k)⁻¹)⁻¹) :=
        hasSum_sum fun k _ ↦ hgeom k
      have hsum_eval : ∀ m : ℕ,
          (∑ k : Fin 32, (w * (ζ k)⁻¹) ^ m) =
            w ^ m * (if 32 ∣ m then (32 : ℂ) else 0) := fun m ↦ by
        simp_rw [mul_pow, ← Finset.mul_sum, hζ_inv, ← pow_mul]
        rw [sum_root_inv_pow m]
      have hsum_geom32 : HasSum (fun q : ℕ ↦ w ^ (32 * q) * 32) (32 / (1 - w ^ 32)) := by
        have hg : HasSum (fun q : ℕ ↦ (w ^ 32) ^ q) ((1 - w ^ 32)⁻¹) :=
          hasSum_geometric_of_norm_lt_one hw32_lt
        simpa [div_eq_mul_inv, mul_comm] using
          (hg.mul_right 32).congr_fun fun q ↦ by
            rw [← pow_mul, mul_comm q 32, mul_comm 32]
      have hhas : HasSum (fun m : ℕ ↦ w ^ m * (if 32 ∣ m then (32 : ℂ) else 0))
          (32 / (1 - w ^ 32)) := by
        have hinj : Function.Injective (fun q : ℕ ↦ 32 * q) := fun q₁ q₂ h ↦
          Nat.eq_of_mul_eq_mul_left (by norm_num) h
        rw [← hinj.hasSum_iff]
        · exact hsum_geom32.congr_fun fun q ↦ by simp
        · intro m hm
          have hnd : ¬ 32 ∣ m := by
            rintro ⟨q, rfl⟩
            exact hm ⟨q, rfl⟩
          simp [hnd]
      exact (hsum_all.congr_fun fun m ↦ (hsum_eval m).symm).unique hhas
    rw [hgeom_sum]
    have hden_z32 : (4294967296 : ℂ) - z ^ 32 ≠ 0 := by
      intro h0
      have hlt : ‖z ^ 32‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hz_lt (by decide)
      have heq : (4294967296 : ℝ) = ‖z ^ 32‖ := by
        rw [← sub_eq_zero.mp h0, Complex.norm_ofNat]
      linarith
    dsimp only [w] at hw32_ne ⊢
    rw [show (1 : ℂ) - (z / 2) ^ 32 = ((4294967296 : ℂ) - z ^ 32) / 4294967296 by ring,
      show (z / 2) ^ 32 = z ^ 32 / 4294967296 by ring]
    field_simp [hden_z32]
    ring
  let err : ℂ → ℂ := fun z ↦ 3 * (z / 2) ^ 32 / (1 - (z / 2) ^ 32)
  have herr_diff : DifferentiableOn ℂ err (ball (0 : ℂ) (3 / 2)) := by
    intro z hz
    have hz_lt : ‖z‖ < 3 / 2 := mem_ball_zero_iff.mp hz
    have hw_lt : ‖z / 2‖ < 3 / 4 := by
      rw [norm_div, Complex.norm_ofNat]
      linarith
    have hw32_ne : 1 - (z / 2) ^ 32 ≠ 0 := by
      intro h0
      have hpow : ‖(z / 2) ^ 32‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) (by linarith) (by decide)
      have : (1 : ℝ) = ‖(z / 2) ^ 32‖ := by rw [← sub_eq_zero.mp h0, norm_one]
      linarith
    have hid : DifferentiableAt ℂ (fun w : ℂ ↦ w) z := differentiableAt_id
    refine (((hid.div_const (2 : ℂ)).pow 32).const_mul (3 : ℂ)).div
      ((differentiableAt_const (1 : ℂ)).sub ((hid.div_const (2 : ℂ)).pow 32))
      hw32_ne |>.differentiableWithinAt
  have herr_bound : ∀ z ∈ ball (0 : ℂ) (3 / 2), ‖err z‖ ≤ 6 * (3 / 4 : ℝ) ^ 32 := by
    intro z hz
    have hz_lt : ‖z‖ < 3 / 2 := mem_ball_zero_iff.mp hz
    have hw_lt : ‖z / 2‖ ≤ 3 / 4 := by
      rw [norm_div, Complex.norm_ofNat]
      linarith
    have hnum : ‖3 * (z / 2) ^ 32‖ ≤ 3 * (3 / 4 : ℝ) ^ 32 := by
      rw [norm_mul, Complex.norm_ofNat, norm_pow]
      gcongr
    have hden : (1 / 2 : ℝ) ≤ ‖1 - (z / 2) ^ 32‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) ((z / 2) ^ 32)
      rw [norm_one, norm_pow] at htri
      have hpow : ‖z / 2‖ ^ 32 ≤ (3 / 4 : ℝ) ^ 32 := pow_le_pow_left₀ (norm_nonneg _) hw_lt 32
      have h34 : (3 / 4 : ℝ) ^ 32 ≤ 1 / 2 := by norm_num
      linarith
    dsimp only [err]
    rw [norm_div]
    calc
      ‖3 * (z / 2) ^ 32‖ / ‖1 - (z / 2) ^ 32‖
          ≤ (3 * (3 / 4 : ℝ) ^ 32) / (1 / 2) :=
            div_le_div₀ (by positivity) hnum (by norm_num) hden
      _ = 6 * (3 / 4 : ℝ) ^ 32 := by ring
  have herr_d2 : ∀ z ∈ ball (0 : ℂ) 1, ‖iteratedDeriv 2 err z‖ ≤ 1 / 50 := by
    intro z hz
    have hsub : closedBall z (1 / 4 : ℝ) ⊆ ball (0 : ℂ) (3 / 2) := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [mem_ball_zero_iff]
      have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      calc
        ‖w‖ = ‖(w - z) + z‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ < 1 / 4 + 1 := by linarith
        _ < 3 / 2 := by norm_num
    have hdiff_cl : DiffContOnCl ℂ err (ball z (1 / 4)) :=
      ⟨herr_diff.mono (fun w hw ↦ hsub (ball_subset_closedBall hw)),
        (herr_diff.continuousOn.mono hsub).mono closure_ball_subset_closedBall⟩
    have hsphere : ∀ w ∈ sphere z (1 / 4), ‖err w‖ ≤ 6 * (3 / 4 : ℝ) ^ 32 := fun w hw ↦
      herr_bound w (hsub (sphere_subset_closedBall hw))
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2
      (R := 1 / 4) (C := 6 * (3 / 4 : ℝ) ^ 32) (by norm_num) hdiff_cl hsphere
    refine hcauchy.trans ?_
    norm_num
  have hdiff_eq : ∀ z ∈ ball (0 : ℂ) 1, (monomial 0 - u₁) z = err z := fun z hz ↦ by
    rw [sub_apply, monomial_apply_of_mem 0 hz, pow_zero, hu₁_eq z hz]
    dsimp only [err]
    ring
  refine ⟨u₁, l₁, hl₁, hcost_le, ?_⟩
  rw [norm_eq]
  have hz0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hev0 : ((monomial 0 - u₁ : MinimalMoebiusSpace) : ℂ → ℂ) =ᶠ[𝓝 0] err := by
    filter_upwards [isOpen_ball.mem_nhds hz0] with w hw
    exact hdiff_eq w hw
  have h0_val : (monomial 0 - u₁) 0 = 0 := by
    rw [hdiff_eq 0 hz0]
    simp [err]
  have hd0_val : deriv (monomial 0 - u₁) 0 = 0 := by
    rw [hev0.deriv_eq]
    have hpow : HasDerivAt (fun z : ℂ ↦ (z / 2) ^ 32) 0 0 := by
      have h1 : HasDerivAt (fun z : ℂ ↦ z / 2) (1 / 2) 0 :=
        (hasDerivAt_id (0 : ℂ)).div_const (2 : ℂ)
      have h2 : HasDerivAt (fun z : ℂ ↦ (z / 2) ^ 32)
          ((32 : ℂ) * ((0 : ℂ) / 2) ^ 31 * (1 / 2)) 0 := h1.pow 32
      simpa using h2
    have hden_d : HasDerivAt (fun z : ℂ ↦ 1 - (z / 2) ^ 32) 0 0 := by
      have hsub : HasDerivAt (fun z : ℂ ↦ 1 - (z / 2) ^ 32) (0 - 0) 0 :=
        (hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub hpow
      simpa using hsub
    have hnum_d : HasDerivAt (fun z : ℂ ↦ 3 * (z / 2) ^ 32) 0 0 := by
      have hmul : HasDerivAt (fun z : ℂ ↦ 3 * (z / 2) ^ 32) (3 * 0) 0 := hpow.const_mul (3 : ℂ)
      simpa using hmul
    have hq : HasDerivAt (fun z : ℂ ↦ 3 * (z / 2) ^ 32 / (1 - (z / 2) ^ 32))
        ((0 * (1 - ((0 : ℂ) / 2) ^ 32) - 3 * ((0 : ℂ) / 2) ^ 32 * 0) /
          (1 - ((0 : ℂ) / 2) ^ 32) ^ 2) 0 := hnum_d.div hden_d (by norm_num)
    simpa [err] using hq.deriv
  have hint_le : ∫ z, ‖(monomial 0 - u₁).deriv2Bergman z‖ ∂diskAreaMeasure ≤ 1 / 50 := by
    have hpt : ∀ᵐ z ∂diskAreaMeasure,
        ‖(monomial 0 - u₁).deriv2Bergman z‖ ≤ (1 / 50 : ℝ) *
          ‖(DiskBergmanSpace.monomial 1 0 : ℂ → ℂ) z‖ := by
      filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
      rw [← (monomial 0 - u₁).iteratedDeriv_two_eq_deriv2Bergman hz]
      have hev : ((monomial 0 - u₁ : MinimalMoebiusSpace) : ℂ → ℂ) =ᶠ[𝓝 z] err := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        exact hdiff_eq w hw
      rw [hev.iteratedDeriv_eq 2, DiskBergmanSpace.monomial_apply_of_mem 1 0 hz, pow_zero,
        norm_one, mul_one]
      exact herr_d2 z hz
    calc
      ∫ z, ‖(monomial 0 - u₁).deriv2Bergman z‖ ∂diskAreaMeasure
          ≤ ∫ z, (1 / 50 : ℝ) * ‖(DiskBergmanSpace.monomial 1 0 : ℂ → ℂ) z‖ ∂diskAreaMeasure :=
            integral_mono_ae (monomial 0 - u₁).deriv2Bergman.integrable_diskArea.norm
              ((DiskBergmanSpace.monomial 1 0).integrable_diskArea.norm.const_mul _) hpt
      _ = (1 / 50 : ℝ) * ‖DiskBergmanSpace.monomial 1 0‖ := by
            rw [integral_const_mul, ← diskArea_eq_diskAreaMeasure,
              ← DiskBergmanSpace.norm_eq_integral_norm]
      _ ≤ (1 / 50 : ℝ) * 1 := by
            gcongr
            rw [DiskBergmanSpace.norm_eq_integral_norm, diskArea_eq_diskAreaMeasure]
            have hpt1 : ∀ᵐ z ∂diskAreaMeasure,
                ‖(DiskBergmanSpace.monomial 1 0 : ℂ → ℂ) z‖ ≤ 1 := by
              filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
              rw [DiskBergmanSpace.monomial_apply_of_mem 1 0 hz, pow_zero, norm_one]
            calc
              ∫ z, ‖(DiskBergmanSpace.monomial 1 0 : ℂ → ℂ) z‖ ∂diskAreaMeasure
                  ≤ ∫ z, (1 : ℝ) ∂diskAreaMeasure :=
                    integral_mono_ae (DiskBergmanSpace.monomial 1 0).integrable_diskArea.norm
                      (integrable_const 1) hpt1
              _ = 1 := by simp [← diskArea_eq_diskAreaMeasure]
      _ = 1 / 50 := mul_one _
  rw [h0_val, hd0_val, norm_zero, zero_add, zero_add]
  exact hint_le

/-! ### Step 3b: The Bergman-to-$B_1$ Kernel $K_z$ -/

private def bergmanKernelB1Raw (z w : ℂ) : ℂ :=
  w ^ 2 * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / (1 - star z * w)

private lemma differentiableOn_bergmanKernelB1Raw {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (bergmanKernelB1Raw z) (ball (0 : ℂ) 1) := by
  intro w hw
  refine ((differentiableAt_id.pow 2).mul_const _).div
    ((differentiableAt_const 1).sub ((differentiableAt_const (star z)).mul differentiableAt_id))
    (one_sub_star_mul_ne_zero_of_mem_ball hz hw) |>.differentiableWithinAt

private lemma iteratedDeriv_two_bergmanKernelB1Raw {z w : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    iteratedDeriv 2 (bergmanKernelB1Raw z) w =
      2 * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / (1 - star z * w) ^ 3 := by
  have hderiv1 : deriv (bergmanKernelB1Raw z) =ᶠ[𝓝 w]
      fun u ↦ ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * ((2 * u - star z * u ^ 2) / (1 - star z * u) ^ 2) := by
    filter_upwards [isOpen_ball.mem_nhds hw] with u hu
    have hden : 1 - star z * u ≠ 0 := one_sub_star_mul_ne_zero_of_mem_ball hz hu
    have hnum : HasDerivAt (fun x : ℂ ↦ x ^ 2 * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ))
        (2 * u * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) u := by
      have h0 : HasDerivAt (fun x : ℂ ↦ x ^ 2 * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ))
          ((((2 : ℕ) : ℂ) * u ^ 1) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) u :=
        (hasDerivAt_pow 2 u).mul_const ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)
      simpa using h0
    have hden_d : HasDerivAt (fun x : ℂ ↦ 1 - star z * x) (-star z) u := by
      have h0 : HasDerivAt (fun x : ℂ ↦ 1 - star z * x) (0 - star z * 1) u :=
        (hasDerivAt_const u (1 : ℂ)).sub ((hasDerivAt_id u).const_mul (star z))
      simpa using h0
    have hdiv : HasDerivAt (fun x : ℂ ↦ x ^ 2 * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / (1 - star z * x))
        (((2 * u * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) * (1 - star z * u) -
          (u ^ 2 * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) * (-star z)) / (1 - star z * u) ^ 2) u :=
      hnum.div hden_d hden
    have heq_f : (fun x : ℂ ↦ x ^ 2 * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / (1 - star z * x)) =
        bergmanKernelB1Raw z := rfl
    rw [← heq_f, hdiv.deriv]
    field_simp [hden]
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv1.deriv_eq]
  have hden : 1 - star z * w ≠ 0 := one_sub_star_mul_ne_zero_of_mem_ball hz hw
  have hnum2 : HasDerivAt (fun u : ℂ ↦ 2 * u - star z * u ^ 2)
      (2 - 2 * star z * w) w := by
    have ha : HasDerivAt (fun u : ℂ ↦ 2 * u) (2 * 1) w := (hasDerivAt_id w).const_mul (2 : ℂ)
    have hb : HasDerivAt (fun u : ℂ ↦ star z * u ^ 2) (star z * (2 * w)) w := by
      have hb0 : HasDerivAt (fun u : ℂ ↦ star z * u ^ 2) (star z * (((2 : ℕ) : ℂ) * w ^ 1)) w :=
        (hasDerivAt_pow 2 w).const_mul (star z)
      simpa using hb0
    have hsub : HasDerivAt (fun u : ℂ ↦ 2 * u - star z * u ^ 2)
        (2 * 1 - star z * (2 * w)) w := ha.sub hb
    convert hsub using 1
    ring
  have hden2 : HasDerivAt (fun u : ℂ ↦ (1 - star z * u) ^ 2)
      (2 * (1 - star z * w) * (-star z)) w := by
    have hd : HasDerivAt (fun u : ℂ ↦ 1 - star z * u) (-star z) w := by
      have h0 : HasDerivAt (fun u : ℂ ↦ 1 - star z * u) (0 - star z * 1) w :=
        (hasDerivAt_const w (1 : ℂ)).sub ((hasDerivAt_id w).const_mul (star z))
      simpa using h0
    have hp : HasDerivAt (fun u : ℂ ↦ (1 - star z * u) ^ 2)
        (2 * (1 - star z * w) ^ 1 * (-star z)) w := hd.pow 2
    simpa using hp
  have hq : HasDerivAt
      (fun u : ℂ ↦ ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * ((2 * u - star z * u ^ 2) / (1 - star z * u) ^ 2))
      (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) *
        (((2 - 2 * star z * w) * (1 - star z * w) ^ 2 -
          (2 * w - star z * w ^ 2) * (2 * (1 - star z * w) * (-star z))) /
          ((1 - star z * w) ^ 2) ^ 2)) w :=
    (hnum2.div hden2 (pow_ne_zero 2 hden)).const_mul ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)
  rw [hq.deriv]
  field_simp [hden]
  ring

private lemma memLp_iteratedDeriv_two_bergmanKernelB1Raw {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    MemLp (iteratedDeriv 2 (bergmanKernelB1Raw z)) (ENNReal.ofReal 1) diskAreaMeasure := by
  rw [ENNReal.ofReal_one, memLp_one_iff_integrable]
  have hcont : ContinuousOn (iteratedDeriv 2 (bergmanKernelB1Raw z)) (ball (0 : ℂ) 1) := by
    refine ContinuousOn.div continuousOn_const
      ((continuous_const.sub (continuous_const.mul continuous_id)).pow 3).continuousOn
      (fun w hw ↦ pow_ne_zero 3 (one_sub_star_mul_ne_zero_of_mem_ball hz hw)) |>.congr
      fun w hw ↦ iteratedDeriv_two_bergmanKernelB1Raw hz hw
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
  refine integrable_diskArea_of_continuousOn_bdd' hcont
    (C := 2 * (1 - ‖z‖ ^ 2) / (1 - ‖z‖) ^ 3) fun w hw ↦ ?_
  rw [iteratedDeriv_two_bergmanKernelB1Raw hz hw, norm_div, norm_mul, Complex.norm_ofNat,
    norm_pow]
  have h1z2 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [Complex.norm_of_nonneg h1z2]
  have hden : 1 - ‖z‖ ≤ ‖1 - star z * w‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (star z * w)
    rw [norm_one, norm_mul, norm_star] at htri
    nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg z, norm_nonneg w]
  exact div_le_div₀ (by positivity) le_rfl (pow_pos h1z 3) (pow_le_pow_left₀ h1z.le hden 3)

/-- The Bergman-to-$B_1$ reproducing kernel $K_z(w) = \frac{w^2 (1 - |z|^2)}{1 - \overline{z} w}$
as an element of `MinimalMoebiusSpace` for $z \in \mathbb{D}$. -/
def bergmanKernelB1 (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : MinimalMoebiusSpace :=
  mkOfDifferentiableOn (bergmanKernelB1Raw z) (differentiableOn_bergmanKernelB1Raw hz)
    (memLp_iteratedDeriv_two_bergmanKernelB1Raw hz)

theorem bergmanKernelB1_apply_of_mem {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) :
    bergmanKernelB1 z hz w = w ^ 2 * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / (1 - star z * w) := by
  rw [bergmanKernelB1]
  exact mkOfDifferentiableOn_apply_of_mem _ _ _ hw

theorem norm_bergmanKernelB1_le {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖bergmanKernelB1 z hz‖ ≤ 4 := by
  rw [norm_eq]
  have hw0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1z2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h0 : bergmanKernelB1 z hz 0 = 0 := by
    rw [bergmanKernelB1_apply_of_mem hz hw0]
    simp
  have hd0 : deriv (bergmanKernelB1 z hz) 0 = 0 := by
    have hev : (bergmanKernelB1 z hz : ℂ → ℂ) =ᶠ[𝓝 0] bergmanKernelB1Raw z := by
      filter_upwards [isOpen_ball.mem_nhds hw0] with w hw
      exact bergmanKernelB1_apply_of_mem hz hw
    rw [hev.deriv_eq]
    have hnum : HasDerivAt (fun w : ℂ ↦ w ^ 2 * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) 0 0 := by
      have h0' : HasDerivAt (fun w : ℂ ↦ w ^ 2 * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ))
          ((((2 : ℕ) : ℂ) * (0 : ℂ) ^ 1) * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) 0 :=
        (hasDerivAt_pow 2 (0 : ℂ)).mul_const ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)
      simpa using h0'
    have hden : HasDerivAt (fun w : ℂ ↦ 1 - star z * w) (-star z) 0 := by
      have h0' : HasDerivAt (fun w : ℂ ↦ 1 - star z * w) (0 - star z * 1) 0 :=
        (hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub ((hasDerivAt_id (0 : ℂ)).const_mul (star z))
      simpa using h0'
    have hq : HasDerivAt (fun w : ℂ ↦ w ^ 2 * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / (1 - star z * w))
        ((0 * (1 - star z * 0) - 0 ^ 2 * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (-star z)) /
          (1 - star z * 0) ^ 2) 0 := hnum.div hden (by norm_num)
    have heq_f : (fun w : ℂ ↦ w ^ 2 * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / (1 - star z * w)) =
        bergmanKernelB1Raw z := rfl
    rw [← heq_f, hq.deriv]
    simp
  rw [h0, hd0, norm_zero, zero_add, zero_add]
  have hpt : ∀ᵐ w ∂diskAreaMeasure,
      ‖(bergmanKernelB1 z hz).deriv2Bergman w‖ ≤
        (2 * (1 - ‖z‖ ^ 2)) * ‖1 - star z * w‖ ^ (-3 : ℝ) := by
    filter_upwards [ae_mem_ball_diskAreaMeasure] with w hw
    rw [← (bergmanKernelB1 z hz).iteratedDeriv_two_eq_deriv2Bergman hw]
    have hev : (bergmanKernelB1 z hz : ℂ → ℂ) =ᶠ[𝓝 w] bergmanKernelB1Raw z := by
      filter_upwards [isOpen_ball.mem_nhds hw] with u hu
      exact bergmanKernelB1_apply_of_mem hz hu
    rw [hev.iteratedDeriv_eq 2, iteratedDeriv_two_bergmanKernelB1Raw hz hw, norm_div, norm_mul,
      Complex.norm_ofNat, Complex.norm_of_nonneg h1z2.le, norm_pow, div_eq_mul_inv,
      show (‖1 - star z * w‖ ^ 3)⁻¹ = ‖1 - star z * w‖ ^ (-3 : ℝ) by
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg _),
          Real.rpow_natCast]]
  have hint3 : Integrable (fun w : ℂ ↦ ‖1 - star z * w‖ ^ (-3 : ℝ)) diskAreaMeasure := by
    have hcont : ContinuousOn (fun w : ℂ ↦ ‖1 - star z * w‖ ^ (-3 : ℝ)) (ball (0 : ℂ) 1) :=
      ContinuousOn.rpow_const
        (continuous_const.sub (continuous_const.mul continuous_id)).norm.continuousOn
        fun w hw ↦ Or.inl (norm_pos_iff.mpr (one_sub_star_mul_ne_zero_of_mem_ball hz hw)).ne'
    have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
    refine integrable_diskArea_of_continuousOn_bdd' hcont (C := (1 - ‖z‖) ^ (-3 : ℝ))
      fun w hw ↦ ?_
    have hden : 1 - ‖z‖ ≤ ‖1 - star z * w‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (star z * w)
      rw [norm_one, norm_mul, norm_star] at htri
      nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg z, norm_nonneg w]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow_of_nonpos h1z hden (by norm_num)
  have hle1 : ∫ w, ‖(bergmanKernelB1 z hz).deriv2Bergman w‖ ∂diskAreaMeasure ≤
      (2 * (1 - ‖z‖ ^ 2)) * ∫ w, ‖1 - star z * w‖ ^ (-3 : ℝ) ∂diskAreaMeasure := by
    rw [← integral_const_mul, ← diskArea_eq_diskAreaMeasure]
    exact integral_mono_ae (bergmanKernelB1 z hz).deriv2Bergman.integrable_diskArea.norm
      (hint3.const_mul _) hpt
  have hle2 : ∫ w, ‖1 - star z * w‖ ^ (-3 : ℝ) ∂diskAreaMeasure ≤ 2 / (1 - ‖z‖ ^ 2) := by
    rw [← diskArea_eq_diskAreaMeasure]
    exact integral_norm_one_sub_star_mul_rpow_neg_three_le hz
  calc
    ∫ w, ‖(bergmanKernelB1 z hz).deriv2Bergman w‖ ∂diskAreaMeasure
        ≤ (2 * (1 - ‖z‖ ^ 2)) * (2 / (1 - ‖z‖ ^ 2)) :=
          hle1.trans (mul_le_mul_of_nonneg_left hle2 (by positivity))
    _ = 4 := by field_simp [h1z2.ne']; ring

/-- Extension of `bergmanKernelB1` by zero outside `ball (0 : ℂ) 1`. -/
def bergmanKernelB1Ext (z : ℂ) : MinimalMoebiusSpace := by
  classical
  exact if hz : z ∈ ball (0 : ℂ) 1 then bergmanKernelB1 z hz else 0

theorem bergmanKernelB1Ext_apply_of_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    bergmanKernelB1Ext z = bergmanKernelB1 z hz := by
  classical
  simp [bergmanKernelB1Ext, hz]

theorem bergmanKernelB1Ext_apply_of_notMem {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    bergmanKernelB1Ext z = 0 := by
  classical
  simp [bergmanKernelB1Ext, hz]

theorem continuousOn_bergmanKernelB1_ext :
    ContinuousOn bergmanKernelB1Ext (ball (0 : ℂ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun z₀ ↦ ?_
  have hz₀ : (z₀ : ℂ) ∈ ball (0 : ℂ) 1 := z₀.2
  let R : ℝ := (1 + ‖(z₀ : ℂ)‖) / 2
  have hR_lt : R < 1 := by
    dsimp only [R]; linarith [mem_ball_zero_iff.mp hz₀]
  have h1R_pos : 0 < 1 - R := sub_pos.mpr hR_lt
  have hnorm_z0 : ‖(z₀ : ℂ)‖ < R := by
    dsimp only [R]; linarith [mem_ball_zero_iff.mp hz₀]
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := 56 / (1 - R) ^ 6
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  refine ⟨min (R - ‖(z₀ : ℂ)‖) (ε / M), lt_min (sub_pos.mpr hnorm_z0) (div_pos hε hM_pos), ?_⟩
  intro z hdist
  have hdist' : ‖(z : ℂ) - (z₀ : ℂ)‖ < min (R - ‖(z₀ : ℂ)‖) (ε / M) := by
    simpa [Subtype.dist_eq, dist_eq_norm] using hdist
  have hz_R : ‖(z : ℂ)‖ ≤ R := by
    have htri := norm_add_le ((z : ℂ) - (z₀ : ℂ)) (z₀ : ℂ)
    rw [sub_add_cancel] at htri
    linarith [lt_of_lt_of_le hdist' (min_le_left _ _)]
  have hdiff_lt : ‖(z : ℂ) - (z₀ : ℂ)‖ < ε / M :=
    lt_of_lt_of_le hdist' (min_le_right _ _)
  rw [dist_eq_norm, Set.domRestrict_apply, Set.domRestrict_apply]
  rw [bergmanKernelB1Ext_apply_of_mem z.2, bergmanKernelB1Ext_apply_of_mem hz₀]
  rw [norm_eq]
  have hw0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have h0 : (bergmanKernelB1 (z : ℂ) z.2 - bergmanKernelB1 (z₀ : ℂ) hz₀) 0 = 0 := by
    simp [bergmanKernelB1_apply_of_mem]
  have hd0_single : ∀ u (hu : u ∈ ball (0 : ℂ) 1), deriv (bergmanKernelB1 u hu) 0 = 0 := by
    intro u hu
    have hev : (bergmanKernelB1 u hu : ℂ → ℂ) =ᶠ[𝓝 0] bergmanKernelB1Raw u := by
      filter_upwards [isOpen_ball.mem_nhds hw0] with w hw
      exact bergmanKernelB1_apply_of_mem hu hw
    rw [hev.deriv_eq]
    have hnum : HasDerivAt (fun w : ℂ ↦ w ^ 2 * ((1 - ‖u‖ ^ 2 : ℝ) : ℂ)) 0 0 := by
      have h0' : HasDerivAt (fun w : ℂ ↦ w ^ 2 * ((1 - ‖u‖ ^ 2 : ℝ) : ℂ))
          ((((2 : ℕ) : ℂ) * (0 : ℂ) ^ 1) * ((1 - ‖u‖ ^ 2 : ℝ) : ℂ)) 0 :=
        (hasDerivAt_pow 2 (0 : ℂ)).mul_const ((1 - ‖u‖ ^ 2 : ℝ) : ℂ)
      simpa using h0'
    have hden : HasDerivAt (fun w : ℂ ↦ 1 - star u * w) (-star u) 0 := by
      have h0' : HasDerivAt (fun w : ℂ ↦ 1 - star u * w) (0 - star u * 1) 0 :=
        (hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub ((hasDerivAt_id (0 : ℂ)).const_mul (star u))
      simpa using h0'
    have hq : HasDerivAt (fun w : ℂ ↦ w ^ 2 * ((1 - ‖u‖ ^ 2 : ℝ) : ℂ) / (1 - star u * w))
        ((0 * (1 - star u * 0) - 0 ^ 2 * ((1 - ‖u‖ ^ 2 : ℝ) : ℂ) * (-star u)) /
          (1 - star u * 0) ^ 2) 0 := hnum.div hden (by norm_num)
    have heq_f : (fun w : ℂ ↦ w ^ 2 * ((1 - ‖u‖ ^ 2 : ℝ) : ℂ) / (1 - star u * w)) =
        bergmanKernelB1Raw u := rfl
    rw [← heq_f, hq.deriv]
    simp
  have hd0 : deriv (bergmanKernelB1 (z : ℂ) z.2 - bergmanKernelB1 (z₀ : ℂ) hz₀) 0 = 0 := by
    have h1 := (bergmanKernelB1 (z : ℂ) z.2).differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds hw0)
    have h2 := (bergmanKernelB1 (z₀ : ℂ) hz₀).differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds hw0)
    change deriv (fun w ↦ bergmanKernelB1 (z : ℂ) z.2 w -
      bergmanKernelB1 (z₀ : ℂ) hz₀ w) 0 = 0
    rw [deriv_fun_sub h1 h2, hd0_single (z : ℂ) z.2, hd0_single (z₀ : ℂ) hz₀, sub_zero]
  rw [h0, hd0, norm_zero, zero_add, zero_add]
  have hpt : ∀ᵐ w ∂diskAreaMeasure,
      ‖(bergmanKernelB1 (z : ℂ) z.2 - bergmanKernelB1 (z₀ : ℂ) hz₀).deriv2Bergman w‖ ≤
        (M * ‖(z : ℂ) - (z₀ : ℂ)‖) * ‖(DiskBergmanSpace.monomial 1 0 : ℂ → ℂ) w‖ := by
    filter_upwards [ae_mem_ball_diskAreaMeasure] with w hw
    rw [← (bergmanKernelB1 (z : ℂ) z.2 -
      bergmanKernelB1 (z₀ : ℂ) hz₀).iteratedDeriv_two_eq_deriv2Bergman hw]
    have hev :
        ((bergmanKernelB1 (z : ℂ) z.2 - bergmanKernelB1 (z₀ : ℂ) hz₀ :
          MinimalMoebiusSpace) : ℂ → ℂ) =ᶠ[𝓝 w]
          fun u ↦ bergmanKernelB1Raw (z : ℂ) u - bergmanKernelB1Raw (z₀ : ℂ) u := by
      filter_upwards [isOpen_ball.mem_nhds hw] with u hu
      rw [sub_apply, bergmanKernelB1_apply_of_mem z.2 hu, bergmanKernelB1_apply_of_mem hz₀ hu]
      rfl
    have hc1 : ContDiffAt ℂ 2 (bergmanKernelB1Raw (z : ℂ)) w :=
      ((differentiableOn_bergmanKernelB1Raw z.2).analyticOnNhd isOpen_ball w hw).contDiffAt
    have hc2 : ContDiffAt ℂ 2 (bergmanKernelB1Raw (z₀ : ℂ)) w :=
      ((differentiableOn_bergmanKernelB1Raw hz₀).analyticOnNhd isOpen_ball w hw).contDiffAt
    rw [hev.iteratedDeriv_eq 2, iteratedDeriv_fun_sub hc1 hc2,
      iteratedDeriv_two_bergmanKernelB1Raw z.2 hw,
      iteratedDeriv_two_bergmanKernelB1Raw hz₀ hw,
      DiskBergmanSpace.monomial_apply_of_mem 1 0 hw, pow_zero, norm_one, mul_one]
    have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hden1 : 1 - R ≤ ‖1 - star (z : ℂ) * w‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (star (z : ℂ) * w)
      rw [norm_one, norm_mul, norm_star] at htri
      nlinarith [norm_nonneg (z : ℂ), norm_nonneg w]
    have hden2 : 1 - R ≤ ‖1 - star (z₀ : ℂ) * w‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (star (z₀ : ℂ) * w)
      rw [norm_one, norm_mul, norm_star] at htri
      nlinarith [hnorm_z0, norm_nonneg (z₀ : ℂ), norm_nonneg w]
    have h1zw : ‖1 - star (z : ℂ) * w‖ ≤ 2 := by
      have htri := norm_sub_le (1 : ℂ) (star (z : ℂ) * w)
      rw [norm_one, norm_mul, norm_star] at htri
      nlinarith [mem_ball_zero_iff.mp z.2, norm_nonneg (z : ℂ), norm_nonneg w]
    have h1z0w : ‖1 - star (z₀ : ℂ) * w‖ ≤ 2 := by
      have htri := norm_sub_le (1 : ℂ) (star (z₀ : ℂ) * w)
      rw [norm_one, norm_mul, norm_star] at htri
      nlinarith [mem_ball_zero_iff.mp hz₀, norm_nonneg (z₀ : ℂ), norm_nonneg w]
    let d₁ : ℂ := 1 - star (z : ℂ) * w
    let d₂ : ℂ := 1 - star (z₀ : ℂ) * w
    have hd₁ : d₁ ≠ 0 := one_sub_star_mul_ne_zero_of_mem_ball z.2 hw
    have hd₂ : d₂ ≠ 0 := one_sub_star_mul_ne_zero_of_mem_ball hz₀ hw
    have hdiff_id : 2 * ((1 - ‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) / d₁ ^ 3 -
        2 * ((1 - ‖(z₀ : ℂ)‖ ^ 2 : ℝ) : ℂ) / d₂ ^ 3 =
        (2 * (((1 - ‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) - ((1 - ‖(z₀ : ℂ)‖ ^ 2 : ℝ) : ℂ)) * d₂ ^ 3 +
          2 * ((1 - ‖(z₀ : ℂ)‖ ^ 2 : ℝ) : ℂ) * (d₂ - d₁) *
            (d₂ ^ 2 + d₂ * d₁ + d₁ ^ 2)) / (d₁ ^ 3 * d₂ ^ 3) := by
      field_simp [hd₁, hd₂]
      ring
    rw [hdiff_id, norm_div, norm_mul, norm_pow, norm_pow]
    have hsub_sq : ‖((1 - ‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) - ((1 - ‖(z₀ : ℂ)‖ ^ 2 : ℝ) : ℂ)‖ ≤
        2 * ‖(z : ℂ) - (z₀ : ℂ)‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |1 - ‖(z : ℂ)‖ ^ 2 - (1 - ‖(z₀ : ℂ)‖ ^ 2)| =
          |‖(z₀ : ℂ)‖ - ‖(z : ℂ)‖| * (‖(z₀ : ℂ)‖ + ‖(z : ℂ)‖) := by
        rw [show (1 - ‖(z : ℂ)‖ ^ 2 - (1 - ‖(z₀ : ℂ)‖ ^ 2) : ℝ) =
            (‖(z₀ : ℂ)‖ - ‖(z : ℂ)‖) * (‖(z₀ : ℂ)‖ + ‖(z : ℂ)‖) by ring, abs_mul,
          abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      rw [h1]
      have hlip : |‖(z₀ : ℂ)‖ - ‖(z : ℂ)‖| ≤ ‖(z : ℂ) - (z₀ : ℂ)‖ := by
        rw [abs_sub_comm]
        exact abs_norm_sub_norm_le (z : ℂ) (z₀ : ℂ)
      have hsum2 : ‖(z₀ : ℂ)‖ + ‖(z : ℂ)‖ ≤ 2 := by
        linarith [mem_ball_zero_iff.mp z.2, mem_ball_zero_iff.mp hz₀]
      calc
        |‖(z₀ : ℂ)‖ - ‖(z : ℂ)‖| * (‖(z₀ : ℂ)‖ + ‖(z : ℂ)‖) ≤ ‖(z : ℂ) - (z₀ : ℂ)‖ * 2 :=
          mul_le_mul hlip hsum2 (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
        _ = 2 * ‖(z : ℂ) - (z₀ : ℂ)‖ := by ring
    have hd_sub : ‖d₂ - d₁‖ ≤ ‖(z : ℂ) - (z₀ : ℂ)‖ := by
      have heq : d₂ - d₁ = (star (z : ℂ) - star (z₀ : ℂ)) * w := by dsimp only [d₁, d₂]; ring
      rw [heq, norm_mul, ← star_sub, norm_star]
      exact mul_le_of_le_one_right (norm_nonneg _) hw_lt.le
    have h1z0 : ‖((1 - ‖(z₀ : ℂ)‖ ^ 2 : ℝ) : ℂ)‖ ≤ 1 := by
      have hnn : 0 ≤ 1 - ‖(z₀ : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (z₀ : ℂ)]
      rw [Complex.norm_of_nonneg hnn]
      nlinarith [sq_nonneg ‖(z₀ : ℂ)‖]
    have hd_poly : ‖d₂ ^ 2 + d₂ * d₁ + d₁ ^ 2‖ ≤ 12 := by
      calc
        ‖d₂ ^ 2 + d₂ * d₁ + d₁ ^ 2‖
            ≤ ‖d₂ ^ 2 + d₂ * d₁‖ + ‖d₁ ^ 2‖ := norm_add_le _ _
        _ ≤ ‖d₂ ^ 2‖ + ‖d₂ * d₁‖ + ‖d₁ ^ 2‖ := add_le_add (norm_add_le _ _) le_rfl
        _ = ‖d₂‖ ^ 2 + ‖d₂‖ * ‖d₁‖ + ‖d₁‖ ^ 2 := by simp [norm_pow]
        _ ≤ 2 ^ 2 + 2 * 2 + 2 ^ 2 := by gcongr
        _ = 12 := by norm_num
    have hnum_le :
        ‖2 * (((1 - ‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) - ((1 - ‖(z₀ : ℂ)‖ ^ 2 : ℝ) : ℂ)) * d₂ ^ 3 +
          2 * ((1 - ‖(z₀ : ℂ)‖ ^ 2 : ℝ) : ℂ) * (d₂ - d₁) * (d₂ ^ 2 + d₂ * d₁ + d₁ ^ 2)‖ ≤
          56 * ‖(z : ℂ) - (z₀ : ℂ)‖ := by
      have hterm1 :
          ‖2 * (((1 - ‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) - ((1 - ‖(z₀ : ℂ)‖ ^ 2 : ℝ) : ℂ)) * d₂ ^ 3‖ ≤
            32 * ‖(z : ℂ) - (z₀ : ℂ)‖ := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow]
        calc
          2 * ‖((1 - ‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) - ((1 - ‖(z₀ : ℂ)‖ ^ 2 : ℝ) : ℂ)‖ * ‖d₂‖ ^ 3
              ≤ 2 * (2 * ‖(z : ℂ) - (z₀ : ℂ)‖) * 2 ^ 3 := by gcongr
          _ = 32 * ‖(z : ℂ) - (z₀ : ℂ)‖ := by ring
      have hterm2 :
          ‖2 * ((1 - ‖(z₀ : ℂ)‖ ^ 2 : ℝ) : ℂ) * (d₂ - d₁) * (d₂ ^ 2 + d₂ * d₁ + d₁ ^ 2)‖ ≤
            24 * ‖(z : ℂ) - (z₀ : ℂ)‖ := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
        calc
          2 * ‖((1 - ‖(z₀ : ℂ)‖ ^ 2 : ℝ) : ℂ)‖ * ‖d₂ - d₁‖ * ‖d₂ ^ 2 + d₂ * d₁ + d₁ ^ 2‖
              ≤ 2 * 1 * ‖(z : ℂ) - (z₀ : ℂ)‖ * 12 := by gcongr
          _ = 24 * ‖(z : ℂ) - (z₀ : ℂ)‖ := by ring
      calc
        _ ≤ 32 * ‖(z : ℂ) - (z₀ : ℂ)‖ + 24 * ‖(z : ℂ) - (z₀ : ℂ)‖ :=
          (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
        _ = 56 * ‖(z : ℂ) - (z₀ : ℂ)‖ := by ring
    have hden_ge : (1 - R) ^ 6 ≤ ‖d₁‖ ^ 3 * ‖d₂‖ ^ 3 := by
      have hp1 : (1 - R) ^ 3 ≤ ‖d₁‖ ^ 3 := pow_le_pow_left₀ h1R_pos.le hden1 3
      have hp2 : (1 - R) ^ 3 ≤ ‖d₂‖ ^ 3 := pow_le_pow_left₀ h1R_pos.le hden2 3
      calc
        (1 - R) ^ 6 = (1 - R) ^ 3 * (1 - R) ^ 3 := by ring
        _ ≤ ‖d₁‖ ^ 3 * ‖d₂‖ ^ 3 := mul_le_mul hp1 hp2 (by positivity) (by positivity)
    calc
      ‖_‖ / (‖d₁‖ ^ 3 * ‖d₂‖ ^ 3)
          ≤ (56 * ‖(z : ℂ) - (z₀ : ℂ)‖) / (1 - R) ^ 6 :=
            div_le_div₀ (by positivity) hnum_le (pow_pos h1R_pos 6) hden_ge
      _ = M * ‖(z : ℂ) - (z₀ : ℂ)‖ := by dsimp only [M]; ring
  have hint_le :
      ∫ w, ‖(bergmanKernelB1 (z : ℂ) z.2 - bergmanKernelB1 (z₀ : ℂ) hz₀).deriv2Bergman w‖
          ∂diskAreaMeasure ≤ M * ‖(z : ℂ) - (z₀ : ℂ)‖ := by
    calc
      ∫ w, ‖(bergmanKernelB1 (z : ℂ) z.2 - bergmanKernelB1 (z₀ : ℂ) hz₀).deriv2Bergman w‖
          ∂diskAreaMeasure
          ≤ ∫ w, (M * ‖(z : ℂ) - (z₀ : ℂ)‖) *
              ‖(DiskBergmanSpace.monomial 1 0 : ℂ → ℂ) w‖ ∂diskAreaMeasure :=
            integral_mono_ae
              (bergmanKernelB1 (z : ℂ) z.2 -
                bergmanKernelB1 (z₀ : ℂ) hz₀).deriv2Bergman.integrable_diskArea.norm
              ((DiskBergmanSpace.monomial 1 0).integrable_diskArea.norm.const_mul _) hpt
      _ = (M * ‖(z : ℂ) - (z₀ : ℂ)‖) * ‖DiskBergmanSpace.monomial 1 0‖ := by
            rw [integral_const_mul, ← diskArea_eq_diskAreaMeasure,
              ← DiskBergmanSpace.norm_eq_integral_norm]
      _ ≤ (M * ‖(z : ℂ) - (z₀ : ℂ)‖) * 1 := by
            gcongr
            rw [DiskBergmanSpace.norm_eq_integral_norm, diskArea_eq_diskAreaMeasure]
            have hpt1 : ∀ᵐ w ∂diskAreaMeasure,
                ‖(DiskBergmanSpace.monomial 1 0 : ℂ → ℂ) w‖ ≤ 1 := by
              filter_upwards [ae_mem_ball_diskAreaMeasure] with w hw
              rw [DiskBergmanSpace.monomial_apply_of_mem 1 0 hw, pow_zero, norm_one]
            calc
              ∫ w, ‖(DiskBergmanSpace.monomial 1 0 : ℂ → ℂ) w‖ ∂diskAreaMeasure
                  ≤ ∫ _, (1 : ℝ) ∂diskAreaMeasure :=
                    integral_mono_ae (DiskBergmanSpace.monomial 1 0).integrable_diskArea.norm
                      (integrable_const 1) hpt1
              _ = 1 := by simp [← diskArea_eq_diskAreaMeasure]
      _ = M * ‖(z : ℂ) - (z₀ : ℂ)‖ := mul_one _
  calc
    ∫ w, ‖(bergmanKernelB1 (z : ℂ) z.2 - bergmanKernelB1 (z₀ : ℂ) hz₀).deriv2Bergman w‖
        ∂diskAreaMeasure
        ≤ M * ‖(z : ℂ) - (z₀ : ℂ)‖ := hint_le
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hdiff_lt hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'


/-! ### Step 3c: Finite Atomic Approximation of $K_z$ for All $z \in \mathbb{D}$ -/

theorem integral_exp_I_mul_int (k : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (I * (k : ℂ) * (θ : ℂ)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · simp only [hk, ↓reduceIte]
    have hkc : (I * (k : ℂ)) ≠ 0 := mul_ne_zero I_ne_zero (Int.cast_ne_zero.mpr hk)
    let F : ℝ → ℂ := fun θ ↦ (I * (k : ℂ))⁻¹ * Complex.exp (I * (k : ℂ) * (θ : ℂ))
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp (I * (k : ℂ) * (θ : ℂ))) θ := fun θ _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ I * (k : ℂ) * (t : ℂ)) (I * (k : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (I * (k : ℂ))
      have h2 := (Complex.hasDerivAt_exp (I * (k : ℂ) * (θ : ℂ))).comp θ h1
      have h3 : HasDerivAt (fun t : ℝ ↦ (I * (k : ℂ))⁻¹ * Complex.exp (I * (k : ℂ) * (t : ℂ)))
          ((I * (k : ℂ))⁻¹ * (Complex.exp (I * (k : ℂ) * (θ : ℂ)) * (I * (k : ℂ)))) θ :=
        h2.const_mul (I * (k : ℂ))⁻¹
      have h3' : HasDerivAt F (Complex.exp (I * (k : ℂ) * (θ : ℂ))) θ := by
        convert h3 using 1
        field_simp [hkc]
      exact h3'
    have hint : IntervalIntegrable (fun θ : ℝ ↦ Complex.exp (I * (k : ℂ) * (θ : ℂ)))
        volume 0 (2 * Real.pi) :=
      (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h2pi : I * (k : ℂ) * (2 * (Real.pi : ℂ)) = (k : ℂ) * (2 * Real.pi * I) := by
      ring
    dsimp only [F]
    simp only [ofReal_mul, ofReal_ofNat, ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    rw [h2pi, Complex.exp_int_mul_two_pi_mul_I]
    ring

theorem diskMoebiusAtom_circle_mem {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    (r : ℂ) * Complex.exp (I * (θ : ℂ)) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0,
    show I * (θ : ℂ) = (θ : ℂ) * I by ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact hr1

theorem continuous_diskMoebiusAtom_circle :
    Continuous (fun θ : ℝ ↦
      diskMoebiusAtom ((3 / 4 : ℂ) * Complex.exp (I * (θ : ℂ)))
        (by
          simpa using diskMoebiusAtom_circle_mem (r := 3 / 4) (by norm_num) (by norm_num) θ)) := by
  let γ : ℝ → ℂ := fun θ ↦ (3 / 4 : ℂ) * Complex.exp (I * (θ : ℂ))
  have hγ_cont : Continuous γ :=
    continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hγ_norm : ∀ θ : ℝ, ‖γ θ‖ ≤ 3 / 4 := fun θ ↦ by
    dsimp only [γ]
    rw [norm_mul, show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by norm_num,
      Complex.norm_of_nonneg (by norm_num),
      show I * (θ : ℂ) = (θ : ℂ) * I by ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hlip : ∀ θ₁ θ₂ : ℝ,
      ‖diskMoebiusAtom (γ θ₁) (by
          simpa [γ] using diskMoebiusAtom_circle_mem (r := 3 / 4) (by norm_num) (by norm_num) θ₁) -
        diskMoebiusAtom (γ θ₂) (by
          simpa [γ] using diskMoebiusAtom_circle_mem (r := 3 / 4) (by norm_num) (by norm_num) θ₂)‖
        ≤ 300000 * ‖γ θ₁ - γ θ₂‖ := by
    intro θ₁ θ₂
    let a₁ := γ θ₁
    let a₂ := γ θ₂
    have ha₁ : a₁ ∈ ball (0 : ℂ) 1 :=
      by simpa [a₁, γ] using diskMoebiusAtom_circle_mem (r := 3 / 4) (by norm_num) (by norm_num) θ₁
    have ha₂ : a₂ ∈ ball (0 : ℂ) 1 :=
      by simpa [a₂, γ] using diskMoebiusAtom_circle_mem (r := 3 / 4) (by norm_num) (by norm_num) θ₂
    have ha₁_le : ‖a₁‖ ≤ 3 / 4 := hγ_norm θ₁
    have ha₂_le : ‖a₂‖ ≤ 3 / 4 := hγ_norm θ₂
    rw [norm_eq]
    have hw0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have h0 : ‖(diskMoebiusAtom a₁ ha₁ - diskMoebiusAtom a₂ ha₂) 0‖ = ‖a₁ - a₂‖ := by
      simp [diskMoebiusAtom_apply_of_mem]
    have hd0_single : ∀ a (ha : a ∈ ball (0 : ℂ) 1),
        deriv (diskMoebiusAtom a ha) 0 = -((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
      intro a ha
      have hev : (diskMoebiusAtom a ha : ℂ → ℂ) =ᶠ[𝓝 0] diskMoebius a := by
        filter_upwards [isOpen_ball.mem_nhds hw0] with w hw
        exact diskMoebiusAtom_apply_of_mem ha hw
      have hden0 := one_sub_star_mul_ne_zero_of_mem_ball ha hw0
      rw [hev.deriv_eq, (hasDerivAt_diskMoebius hden0).deriv]
      simp
    have hd0 : ‖deriv (diskMoebiusAtom a₁ ha₁ - diskMoebiusAtom a₂ ha₂) 0‖ ≤ 2 * ‖a₁ - a₂‖ := by
      have h1 := (diskMoebiusAtom a₁ ha₁).differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds hw0)
      have h2 := (diskMoebiusAtom a₂ ha₂).differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds hw0)
      change ‖deriv (fun w ↦ diskMoebiusAtom a₁ ha₁ w - diskMoebiusAtom a₂ ha₂ w) 0‖ ≤ _
      rw [deriv_fun_sub h1 h2, hd0_single a₁ ha₁, hd0_single a₂ ha₂]
      rw [show -((1 - ‖a₁‖ ^ 2 : ℝ) : ℂ) - -((1 - ‖a₂‖ ^ 2 : ℝ) : ℂ) =
          ((‖a₁‖ ^ 2 - ‖a₂‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs]
      have hsq : |‖a₁‖ ^ 2 - ‖a₂‖ ^ 2| = |‖a₁‖ - ‖a₂‖| * (‖a₁‖ + ‖a₂‖) := by
        rw [show ‖a₁‖ ^ 2 - ‖a₂‖ ^ 2 = (‖a₁‖ - ‖a₂‖) * (‖a₁‖ + ‖a₂‖) by ring, abs_mul,
          abs_of_nonneg (add_nonneg (norm_nonneg a₁) (norm_nonneg a₂))]
      rw [hsq]
      have hlip_n : |‖a₁‖ - ‖a₂‖| ≤ ‖a₁ - a₂‖ := abs_norm_sub_norm_le a₁ a₂
      have hsum2 : ‖a₁‖ + ‖a₂‖ ≤ 2 := by linarith
      calc
        |‖a₁‖ - ‖a₂‖| * (‖a₁‖ + ‖a₂‖) ≤ ‖a₁ - a₂‖ * 2 :=
          mul_le_mul hlip_n hsum2 (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
        _ = 2 * ‖a₁ - a₂‖ := by ring
    have hint_le :
        ∫ w, ‖(diskMoebiusAtom a₁ ha₁ - diskMoebiusAtom a₂ ha₂).deriv2Bergman w‖
            ∂diskAreaMeasure ≤ 294912 * ‖a₁ - a₂‖ := by
      have hpt : ∀ᵐ w ∂diskAreaMeasure,
          ‖(diskMoebiusAtom a₁ ha₁ - diskMoebiusAtom a₂ ha₂).deriv2Bergman w‖ ≤
            (294912 * ‖a₁ - a₂‖) * ‖(DiskBergmanSpace.monomial 1 0 : ℂ → ℂ) w‖ := by
        filter_upwards [ae_mem_ball_diskAreaMeasure] with w hw
        rw [← (diskMoebiusAtom a₁ ha₁ -
          diskMoebiusAtom a₂ ha₂).iteratedDeriv_two_eq_deriv2Bergman hw]
        have hev :
            ((diskMoebiusAtom a₁ ha₁ - diskMoebiusAtom a₂ ha₂ :
              MinimalMoebiusSpace) : ℂ → ℂ) =ᶠ[𝓝 w]
              fun u ↦ diskMoebius a₁ u - diskMoebius a₂ u := by
          filter_upwards [isOpen_ball.mem_nhds hw] with u hu
          rw [sub_apply, diskMoebiusAtom_apply_of_mem ha₁ hu, diskMoebiusAtom_apply_of_mem ha₂ hu]
        have hc1 : ContDiffAt ℂ 2 (diskMoebius a₁) w :=
          ((differentiableOn_diskMoebius ha₁).analyticOnNhd isOpen_ball w hw).contDiffAt
        have hc2 : ContDiffAt ℂ 2 (diskMoebius a₂) w :=
          ((differentiableOn_diskMoebius ha₂).analyticOnNhd isOpen_ball w hw).contDiffAt
        rw [hev.iteratedDeriv_eq 2, iteratedDeriv_fun_sub hc1 hc2,
          iteratedDeriv_two_diskMoebius ha₁ hw, iteratedDeriv_two_diskMoebius ha₂ hw,
          DiskBergmanSpace.monomial_apply_of_mem 1 0 hw, pow_zero, norm_one, mul_one]
        have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
        let d₁ : ℂ := 1 - star a₁ * w
        let d₂ : ℂ := 1 - star a₂ * w
        have hd₁ : d₁ ≠ 0 := one_sub_star_mul_ne_zero_of_mem_ball ha₁ hw
        have hd₂ : d₂ ≠ 0 := one_sub_star_mul_ne_zero_of_mem_ball ha₂ hw
        have hd1_ge : 1 / 4 ≤ ‖d₁‖ := by
          have htri := norm_sub_norm_le (1 : ℂ) (star a₁ * w)
          rw [norm_one, norm_mul, norm_star] at htri
          nlinarith [norm_nonneg w]
        have hd2_ge : 1 / 4 ≤ ‖d₂‖ := by
          have htri := norm_sub_norm_le (1 : ℂ) (star a₂ * w)
          rw [norm_one, norm_mul, norm_star] at htri
          nlinarith [norm_nonneg w]
        have hd1_le : ‖d₁‖ ≤ 2 := by
          have htri := norm_sub_le (1 : ℂ) (star a₁ * w)
          rw [norm_one, norm_mul, norm_star] at htri
          nlinarith [norm_nonneg a₁, norm_nonneg w]
        have hd2_le : ‖d₂‖ ≤ 2 := by
          have htri := norm_sub_le (1 : ℂ) (star a₂ * w)
          rw [norm_one, norm_mul, norm_star] at htri
          nlinarith [norm_nonneg a₂, norm_nonneg w]
        let p₁ : ℂ := star a₁ * ((1 - ‖a₁‖ ^ 2 : ℝ) : ℂ)
        let p₂ : ℂ := star a₂ * ((1 - ‖a₂‖ ^ 2 : ℝ) : ℂ)
        have hdiff_id : -2 * star a₁ * ((1 - ‖a₁‖ ^ 2 : ℝ) : ℂ) / d₁ ^ 3 -
            -2 * star a₂ * ((1 - ‖a₂‖ ^ 2 : ℝ) : ℂ) / d₂ ^ 3 =
            (-2 * (p₁ - p₂) * d₂ ^ 3 - 2 * p₂ * (d₂ - d₁) *
              (d₂ ^ 2 + d₂ * d₁ + d₁ ^ 2)) / (d₁ ^ 3 * d₂ ^ 3) := by
          dsimp only [p₁, p₂]
          field_simp [hd₁, hd₂]
          ring
        rw [hdiff_id, norm_div, norm_mul, norm_pow, norm_pow]
        have hp_diff : ‖p₁ - p₂‖ ≤ 3 * ‖a₁ - a₂‖ := by
          have hsplit : p₁ - p₂ =
              (star a₁ - star a₂) * ((1 - ‖a₁‖ ^ 2 : ℝ) : ℂ) +
              star a₂ * (((1 - ‖a₁‖ ^ 2 : ℝ) : ℂ) - ((1 - ‖a₂‖ ^ 2 : ℝ) : ℂ)) := by
            dsimp only [p₁, p₂]; ring
          rw [hsplit]
          have ht1 : ‖(star a₁ - star a₂) * ((1 - ‖a₁‖ ^ 2 : ℝ) : ℂ)‖ ≤ ‖a₁ - a₂‖ := by
            rw [norm_mul, ← star_sub, norm_star,
              Complex.norm_of_nonneg (by nlinarith [norm_nonneg a₁])]
            exact mul_le_of_le_one_right (norm_nonneg _) (by nlinarith [sq_nonneg ‖a₁‖])
          have ht2 : ‖star a₂ * (((1 - ‖a₁‖ ^ 2 : ℝ) : ℂ) - ((1 - ‖a₂‖ ^ 2 : ℝ) : ℂ))‖ ≤
              2 * ‖a₁ - a₂‖ := by
            rw [norm_mul, norm_star, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            have h1 : |1 - ‖a₁‖ ^ 2 - (1 - ‖a₂‖ ^ 2)| =
                |‖a₂‖ - ‖a₁‖| * (‖a₂‖ + ‖a₁‖) := by
              rw [show (1 - ‖a₁‖ ^ 2 - (1 - ‖a₂‖ ^ 2) : ℝ) =
                  (‖a₂‖ - ‖a₁‖) * (‖a₂‖ + ‖a₁‖) by ring, abs_mul,
                abs_of_nonneg (add_nonneg (norm_nonneg a₂) (norm_nonneg a₁))]
            rw [h1]
            have hlip_n : |‖a₂‖ - ‖a₁‖| ≤ ‖a₁ - a₂‖ := by
              rw [abs_sub_comm]; exact abs_norm_sub_norm_le a₁ a₂
            have hsum2 : ‖a₂‖ + ‖a₁‖ ≤ 2 := by linarith
            have ha2_1 : ‖a₂‖ ≤ 1 := by linarith
            calc
              ‖a₂‖ * (|‖a₂‖ - ‖a₁‖| * (‖a₂‖ + ‖a₁‖)) ≤ 1 * (‖a₁ - a₂‖ * 2) := by gcongr
              _ = 2 * ‖a₁ - a₂‖ := by ring
          linarith [norm_add_le
            ((star a₁ - star a₂) * ((1 - ‖a₁‖ ^ 2 : ℝ) : ℂ))
            (star a₂ * (((1 - ‖a₁‖ ^ 2 : ℝ) : ℂ) - ((1 - ‖a₂‖ ^ 2 : ℝ) : ℂ)))]
        have hp₂ : ‖p₂‖ ≤ 1 := by
          dsimp only [p₂]
          rw [norm_mul, norm_star, Complex.norm_of_nonneg (by nlinarith [norm_nonneg a₂])]
          nlinarith [sq_nonneg ‖a₂‖, norm_nonneg a₂]
        have hd_sub : ‖d₂ - d₁‖ ≤ ‖a₁ - a₂‖ := by
          have heq : d₂ - d₁ = (star a₁ - star a₂) * w := by dsimp only [d₁, d₂]; ring
          rw [heq, norm_mul, ← star_sub, norm_star]
          exact mul_le_of_le_one_right (norm_nonneg _) hw_lt.le
        have hd_poly : ‖d₂ ^ 2 + d₂ * d₁ + d₁ ^ 2‖ ≤ 12 := by
          calc
            ‖d₂ ^ 2 + d₂ * d₁ + d₁ ^ 2‖
                ≤ ‖d₂ ^ 2 + d₂ * d₁‖ + ‖d₁ ^ 2‖ := norm_add_le _ _
            _ ≤ ‖d₂ ^ 2‖ + ‖d₂ * d₁‖ + ‖d₁ ^ 2‖ := add_le_add (norm_add_le _ _) le_rfl
            _ = ‖d₂‖ ^ 2 + ‖d₂‖ * ‖d₁‖ + ‖d₁‖ ^ 2 := by simp [norm_pow]
            _ ≤ 2 ^ 2 + 2 * 2 + 2 ^ 2 := by gcongr
            _ = 12 := by norm_num
        have hnum_le :
            ‖-2 * (p₁ - p₂) * d₂ ^ 3 - 2 * p₂ * (d₂ - d₁) * (d₂ ^ 2 + d₂ * d₁ + d₁ ^ 2)‖ ≤
              72 * ‖a₁ - a₂‖ := by
          have h1 : ‖-2 * (p₁ - p₂) * d₂ ^ 3‖ ≤ 48 * ‖a₁ - a₂‖ := by
            rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow]
            calc
              2 * ‖p₁ - p₂‖ * ‖d₂‖ ^ 3 ≤ 2 * (3 * ‖a₁ - a₂‖) * 2 ^ 3 := by gcongr
              _ = 48 * ‖a₁ - a₂‖ := by ring
          have h2 : ‖2 * p₂ * (d₂ - d₁) * (d₂ ^ 2 + d₂ * d₁ + d₁ ^ 2)‖ ≤ 24 * ‖a₁ - a₂‖ := by
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
            calc
              2 * ‖p₂‖ * ‖d₂ - d₁‖ * ‖d₂ ^ 2 + d₂ * d₁ + d₁ ^ 2‖
                  ≤ 2 * 1 * ‖a₁ - a₂‖ * 12 := by gcongr
              _ = 24 * ‖a₁ - a₂‖ := by ring
          exact (norm_sub_le _ _).trans (by linarith)
        have hden_ge : (1 / 4 : ℝ) ^ 6 ≤ ‖d₁‖ ^ 3 * ‖d₂‖ ^ 3 := by
          have hp1 : (1 / 4 : ℝ) ^ 3 ≤ ‖d₁‖ ^ 3 := pow_le_pow_left₀ (by norm_num) hd1_ge 3
          have hp2 : (1 / 4 : ℝ) ^ 3 ≤ ‖d₂‖ ^ 3 := pow_le_pow_left₀ (by norm_num) hd2_ge 3
          calc
            (1 / 4 : ℝ) ^ 6 = (1 / 4 : ℝ) ^ 3 * (1 / 4 : ℝ) ^ 3 := by ring
            _ ≤ ‖d₁‖ ^ 3 * ‖d₂‖ ^ 3 := mul_le_mul hp1 hp2 (by positivity) (by positivity)
        have hdiv_le : 72 / ((1 / 4 : ℝ) ^ 6) = 294912 := by norm_num
        calc
          ‖-2 * (p₁ - p₂) * d₂ ^ 3 - 2 * p₂ * (d₂ - d₁) * (d₂ ^ 2 + d₂ * d₁ + d₁ ^ 2)‖ /
              (‖d₁‖ ^ 3 * ‖d₂‖ ^ 3)
              ≤ (72 * ‖a₁ - a₂‖) / (1 / 4 : ℝ) ^ 6 :=
                div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge
          _ = 294912 * ‖a₁ - a₂‖ := by ring
      calc
        ∫ w, ‖(diskMoebiusAtom a₁ ha₁ - diskMoebiusAtom a₂ ha₂).deriv2Bergman w‖
            ∂diskAreaMeasure
            ≤ ∫ w, (294912 * ‖a₁ - a₂‖) *
                ‖(DiskBergmanSpace.monomial 1 0 : ℂ → ℂ) w‖ ∂diskAreaMeasure :=
              integral_mono_ae
                (diskMoebiusAtom a₁ ha₁ -
                  diskMoebiusAtom a₂ ha₂).deriv2Bergman.integrable_diskArea.norm
                ((DiskBergmanSpace.monomial 1 0).integrable_diskArea.norm.const_mul _) hpt
        _ = (294912 * ‖a₁ - a₂‖) * ‖DiskBergmanSpace.monomial 1 0‖ := by
              rw [integral_const_mul, ← diskArea_eq_diskAreaMeasure,
                ← DiskBergmanSpace.norm_eq_integral_norm]
        _ ≤ (294912 * ‖a₁ - a₂‖) * 1 := by
              gcongr
              rw [DiskBergmanSpace.norm_eq_integral_norm, diskArea_eq_diskAreaMeasure]
              have hpt1 : ∀ᵐ w ∂diskAreaMeasure,
                  ‖(DiskBergmanSpace.monomial 1 0 : ℂ → ℂ) w‖ ≤ 1 := by
                filter_upwards [ae_mem_ball_diskAreaMeasure] with w hw
                rw [DiskBergmanSpace.monomial_apply_of_mem 1 0 hw, pow_zero, norm_one]
              calc
                ∫ w, ‖(DiskBergmanSpace.monomial 1 0 : ℂ → ℂ) w‖ ∂diskAreaMeasure
                    ≤ ∫ _, (1 : ℝ) ∂diskAreaMeasure :=
                      integral_mono_ae (DiskBergmanSpace.monomial 1 0).integrable_diskArea.norm
                        (integrable_const 1) hpt1
                _ = 1 := by simp [← diskArea_eq_diskAreaMeasure]
        _ = 294912 * ‖a₁ - a₂‖ := mul_one _
    linarith [norm_nonneg (a₁ - a₂)]
  rw [continuous_iff_continuousAt]
  intro θ₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hγδ⟩ := (Metric.continuousAt_iff.mp hγ_cont.continuousAt) (ε / 300000)
    (by positivity)
  refine ⟨δ, hδ, fun θ hθ ↦ ?_⟩
  rw [dist_eq_norm]
  calc
    ‖_‖ ≤ 300000 * ‖γ θ - γ θ₀‖ := hlip θ θ₀
    _ < 300000 * (ε / 300000) := by
          gcongr
          simpa [dist_eq_norm] using hγδ hθ
    _ = ε := by ring


end MinimalMoebiusSpace

end Papers.arxiv_2210_04336
