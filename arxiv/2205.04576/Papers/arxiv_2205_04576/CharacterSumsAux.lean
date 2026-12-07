module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William D. Banks, "Towards the Generalized
   Riemann Hypothesis using only zeros of the Riemann zeta function", arXiv:2205.04576,
   https://arxiv.org/abs/2205.04576, DOI: https://doi.org/10.1007/s40993-023-00426-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TestFunction
public import PaperLib.NumberTheory.RiemannHypothesis.DirichletQuasi

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.Bounds
import PaperLib.NumberTheory.Analytic.PolyaVinogradov
import PaperLib.NumberTheory.DirichletCharacter.GaussSum
import PaperLib.NumberTheory.LFunctions.DirichletBounds
import PaperLib.NumberTheory.LFunctions.DirichletExplicitFormula
import Papers.arxiv_2205_04576.Defs
import TauCeti.Data.ZMod.Count
import TauCeti.NumberTheory.DirichletCharacter.GaussSum

/-!
# Auxiliary Character-Sum and Explicit-Formula Bounds for Section 5

This module establishes the Gauss-sum Fourier inversion, coprime character orthogonality,
dyadic zero-band summation, and partial-summation bounds underlying Section 5:
- coprime character orthogonality and primitive Gauss-sum Fourier inversion modulo $q$,
- dyadic zero-band summation and truncated explicit-formula bounds for `Chebyshev.psiTwist`
  under `DirichletCharacter.QuasiRiemannHypothesis`, and
- partial summation against smooth compactly supported test functions in $C_c^\infty(\mathbb{R}^+)$.

## Main declarations

- `Papers.arxiv_2205_04576.sum_conj_dirichletCharacter_coprime_eq_zero`:
  orthogonality $\sum_{0 < m < q,\, (m, q) = 1} \overline{\chi}(m) = 0$ for $\chi \ne 1$.
- `Papers.arxiv_2205_04576.primitive_dirichletCharacter_eq_gaussSum_div_mul_sum_fourierChar`:
  primitive Gauss-sum inversion $\chi(n) = \frac{\tau(\chi)}{q}
  \sum_{0 < m < q,\, (m, q) = 1} \overline{\chi}(m) \mathbf{e}(-n m / q)$ for $q > 1$.
- `Papers.arxiv_2205_04576.exists_testFunction_bound_of_quasiRiemannHypothesis`:
  forward direction `(i) → (ii)` of Lemma 5.1.

## Source correspondence

- `RH_versus_GRH_v02-uncommented.tex` (`arXiv:2205.04576`),
  Section 5 (lines 757–788 and 838–870).

## Formalization notes

- In equations `(5.3)`–`(5.4)` (lines 838–855), the paper writes the
  prefactor $\frac{\chi(-1)\tau(\chi)}{q}$ alongside the sum
  $\sum_{m \bmod q} \overline{\chi}(m)\mathbf{e}(-nm/q)$ with $\tau(\chi) = \sum_{n \bmod q}
  \chi(n)\mathbf{e}(n/q)$. For an odd primitive character ($\chi(-1) = -1$), the correct identity
  has prefactor $\frac{\tau(\chi)}{q}$ (equivalently, $\frac{\chi(-1)\tau(\chi)}{q}$ pairs with
  $\mathbf{e}(+nm/q)$). The main proof only uses the constant modulus of this prefactor and is
  unaffected.
-/

public section

namespace Papers.arxiv_2205_04576

open AddChar Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff Distributions

/-! ### 1. Coprime Character Orthogonality and Primitive Gauss-Sum Inversion -/

private lemma dirichletCharacter_inv_apply_eq_conj
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    χ⁻¹ a = starRingEnd ℂ (χ a) := by
  rw [MulChar.inv_apply_eq_inv']
  by_cases ha : IsUnit a
  · have hnorm : ‖χ a‖ = 1 := by simpa only [IsUnit.unit_spec] using χ.unit_norm_eq_one ha.unit
    exact (eq_inv_of_mul_eq_one_right <| by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]).symm
  · rw [MulChar.map_nonunit χ ha, map_zero, inv_zero]

/-- Rewrites $\mathbf{e}(-n m / q)$ as `ZMod.stdAddChar` at $-(n m) \bmod q$. -/
theorem fourierChar_neg_mul_div_eq_stdAddChar_neg_mul
    {q : ℕ} [NeZero q] (n m : ℕ) :
    (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q : ℝ))) : ℂ) =
      ZMod.stdAddChar (-((n : ZMod q) * (m : ZMod q))) := by
  have hcast : (-((n : ZMod q) * (m : ZMod q))) = ((-((n : ℤ) * m) : ℤ) : ZMod q) := by
    push_cast
    ring
  rw [hcast, ZMod.stdAddChar_coe, Real.fourierChar_apply]
  congr 1
  push_cast
  ring

private lemma sum_Ioo_coprime_eq_sum_zmod
    {q : ℕ} [NeZero q] {M : Type*} [AddCommMonoid M]
    (f : ZMod q → M) (hf0 : f 0 = 0) (hfnu : ∀ a : ZMod q, ¬ IsUnit a → f a = 0) :
    ∑ m ∈ (Finset.Ioo 0 q).filter (fun m ↦ Nat.Coprime m q), f (m : ZMod q) =
      ∑ a : ZMod q, f a := by
  classical
  have hsub : (Finset.Ioo 0 q).filter (fun m ↦ Nat.Coprime m q) ⊆ Finset.range q := by
    intro m hm
    exact Finset.mem_range.mpr (Finset.mem_Ioo.mp (Finset.mem_filter.mp hm).1).2
  calc
    ∑ m ∈ (Finset.Ioo 0 q).filter (fun m ↦ Nat.Coprime m q), f (m : ZMod q)
      = ∑ m ∈ Finset.range q, f (m : ZMod q) := by
          refine Finset.sum_subset hsub fun m hm hnot ↦ ?_
          have hm_lt : m < q := Finset.mem_range.mp hm
          rcases eq_or_ne m 0 with rfl | hm0
          · simpa using hf0
          · have hnot_cop : ¬ Nat.Coprime m q := fun hcop ↦
              hnot (Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨Nat.pos_of_ne_zero hm0, hm_lt⟩,
                hcop⟩)
            refine hfnu (m : ZMod q) ?_
            rwa [ZMod.isUnit_iff_coprime]
    _ = ∑ a : ZMod q, f (a.val : ZMod q) :=
          (ZMod.sum_val_eq_sum_range fun m ↦ f (m : ZMod q)).symm
    _ = ∑ a : ZMod q, f a := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [ZMod.natCast_zmod_val]

private lemma dirichletCharacter_map_zero_of_one_lt
    {q : ℕ} (hq : 1 < q) (ψ : DirichletCharacter ℂ q) : ψ 0 = 0 := by
  let _ : Fact (1 < q) := ⟨hq⟩
  exact MulChar.map_nonunit ψ not_isUnit_zero

/-- Orthogonality of a nonprincipal Dirichlet character modulo $q$ summed over coprime residues
$0 < m < q$: $\sum_{0 < m < q,\, (m, q) = 1} \overline{\chi}(m) = 0$. -/
theorem sum_conj_dirichletCharacter_coprime_eq_zero
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    ∑ m ∈ (Finset.Ioo 0 q).filter (fun m ↦ Nat.Coprime m q), starRingEnd ℂ (χ m) = 0 := by
  have hq3 : 3 ≤ q := DirichletCharacter.three_le_level_of_ne_one_dirichlet_bounds hχ
  have hχ_inv : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  have hsum :
      ∑ m ∈ (Finset.Ioo 0 q).filter (fun m ↦ Nat.Coprime m q), starRingEnd ℂ (χ m) =
        ∑ a : ZMod q, χ⁻¹ a := by
    calc
      ∑ m ∈ (Finset.Ioo 0 q).filter (fun m ↦ Nat.Coprime m q), starRingEnd ℂ (χ m)
        = ∑ m ∈ (Finset.Ioo 0 q).filter (fun m ↦ Nat.Coprime m q), χ⁻¹ (m : ZMod q) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            exact (dirichletCharacter_inv_apply_eq_conj χ (m : ZMod q)).symm
      _ = ∑ a : ZMod q, χ⁻¹ a :=
            sum_Ioo_coprime_eq_sum_zmod (fun a ↦ χ⁻¹ a)
              (dirichletCharacter_map_zero_of_one_lt (by omega) χ⁻¹)
              (fun a ha ↦ MulChar.map_nonunit χ⁻¹ ha)
  rw [hsum, MulChar.sum_eq_zero_of_ne_one hχ_inv]

/-- **Primitive Gauss-sum Fourier inversion**: for any primitive Dirichlet character $\chi$ modulo
$q > 1$ and any $n \in \mathbb{N}$,
$$\chi(n) = \frac{\tau(\chi)}{q} \sum_{\substack{0 < m < q \\ (m, q) = 1}}
  \overline{\chi}(m)\,\mathbf{e}(-n m / q).$$
With $\tau(\chi) = \sum_{a \bmod q} \chi(a) \mathbf{e}(a/q)$ and $\mathbf{e}(-nm/q)$ in the
inner sum, the two factors of $\chi(-1)$ from $\tau(\chi)\tau(\overline{\chi}) = \chi(-1) q$ and
$\tau(\overline{\chi}; -n) = \chi(-n)\tau(\overline{\chi}) = \chi(-1)\chi(n)\tau(\overline{\chi})$
cancel, giving prefactor $\tau(\chi) / q$. -/
theorem primitive_dirichletCharacter_eq_gaussSum_div_mul_sum_fourierChar
    {q : ℕ} [NeZero q] (hq : 1 < q) {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (n : ℕ) :
    χ n = (gaussSum χ ZMod.stdAddChar / (q : ℂ)) *
      ∑ m ∈ (Finset.Ioo 0 q).filter (fun m ↦ Nat.Coprime m q),
        starRingEnd ℂ (χ m) *
          (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q : ℝ))) : ℂ) := by
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have he_prim : (ZMod.stdAddChar (N := q)).IsPrimitive := ZMod.isPrimitive_stdAddChar q
  have hsum_eq :
      ∑ m ∈ (Finset.Ioo 0 q).filter (fun m ↦ Nat.Coprime m q),
          starRingEnd ℂ (χ m) * (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q : ℝ))) : ℂ) =
        gaussSum χ⁻¹ (ZMod.stdAddChar.mulShift (-(n : ZMod q))) := by
    calc
      ∑ m ∈ (Finset.Ioo 0 q).filter (fun m ↦ Nat.Coprime m q),
          starRingEnd ℂ (χ m) * (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q : ℝ))) : ℂ)
        = ∑ m ∈ (Finset.Ioo 0 q).filter (fun m ↦ Nat.Coprime m q),
            χ⁻¹ (m : ZMod q) * ZMod.stdAddChar (-(n : ZMod q) * (m : ZMod q)) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [← dirichletCharacter_inv_apply_eq_conj χ (m : ZMod q),
              fourierChar_neg_mul_div_eq_stdAddChar_neg_mul n m, neg_mul]
      _ = ∑ a : ZMod q, χ⁻¹ a * ZMod.stdAddChar (-(n : ZMod q) * a) :=
            sum_Ioo_coprime_eq_sum_zmod
              (fun a ↦ χ⁻¹ a * ZMod.stdAddChar (-(n : ZMod q) * a))
              (by rw [dirichletCharacter_map_zero_of_one_lt hq χ⁻¹, zero_mul])
              (fun a ha ↦ by rw [MulChar.map_nonunit χ⁻¹ ha, zero_mul])
      _ = gaussSum χ⁻¹ (ZMod.stdAddChar.mulShift (-(n : ZMod q))) := by
            simp only [gaussSum, AddChar.mulShift_apply]
  have hshift :
      gaussSum χ⁻¹ (ZMod.stdAddChar.mulShift (-(n : ZMod q))) =
        χ (-(n : ZMod q)) * gaussSum χ⁻¹ ZMod.stdAddChar := by
    simpa only [inv_inv] using
      gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ.inv (-(n : ZMod q))
  have hprod :
      gaussSum χ ZMod.stdAddChar * gaussSum χ⁻¹ ZMod.stdAddChar = χ (-1) * (q : ℂ) := by
    simpa only [ZMod.card] using
      DirichletCharacter.gaussSum_mul_gaussSum_inv_eq_neg_one_mul_card_of_isPrimitive hχ he_prim
  have hneg_sq : χ (-1) * χ (-1) = 1 := χ.apply_neg_one_mul_self
  have hneg_mul : χ (-(n : ZMod q)) = χ (-1) * χ n := by
    rw [show (-(n : ZMod q)) = (-1 : ZMod q) * (n : ZMod q) by ring, map_mul]
  rw [hsum_eq, hshift, hneg_mul]
  calc
    χ n = χ n * (χ (-1) * χ (-1)) := by rw [hneg_sq, mul_one]
    _ = (χ (-1) * (q : ℂ) / (q : ℂ)) * (χ (-1) * χ n) := by field_simp [hq_ne]
    _ = (gaussSum χ ZMod.stdAddChar * gaussSum χ⁻¹ ZMod.stdAddChar / (q : ℂ)) *
          (χ (-1) * χ n) := by rw [hprod]
    _ = (gaussSum χ ZMod.stdAddChar / (q : ℂ)) *
          (χ (-1) * χ n * gaussSum χ⁻¹ ZMod.stdAddChar) := by ring

/-! ### 2. Twisted Chebyshev Bound under `DirichletCharacter.QuasiRiemannHypothesis` -/

/-- Logarithmic power domination: $(\log(q (x + 4)))^k \ll_{q, k, \varepsilon} x^\varepsilon$
for $x \ge 1$. -/
theorem exists_log_pow_le_rpow {ε : ℝ} (hε : 0 < ε) (q : ℕ) [NeZero q] (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → (Real.log ((q : ℝ) * (x + 4))) ^ k ≤ C * x ^ ε := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  rcases eq_or_ne k 0 with rfl | hk
  · refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
    simp only [pow_zero, one_mul]
    exact Real.one_le_rpow hx hε.le
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    let r : ℝ := ε / (k : ℝ)
    have hr : 0 < r := div_pos hε hk_pos
    let M : ℝ := ((5 * (q : ℝ)) ^ r) / r
    have hM : 0 < M := by positivity
    refine ⟨M ^ k, pow_pos hM k, fun x hx ↦ ?_⟩
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hqx : (q : ℝ) * (x + 4) ≤ 5 * (q : ℝ) * x := by nlinarith
    have h1 : 1 ≤ (q : ℝ) := by exact_mod_cast NeZero.one_le
    have hlog_nn : 0 ≤ Real.log ((q : ℝ) * (x + 4)) :=
      Real.log_nonneg (by nlinarith)
    have hlog_le : Real.log ((q : ℝ) * (x + 4)) ≤ M * x ^ r := by
      have hu_pos : 0 < ((5 * (q : ℝ) * x) ^ r) := Real.rpow_pos_of_pos (by positivity) r
      have hlog_rpow :
          Real.log ((5 * (q : ℝ) * x) ^ r) ≤ (5 * (q : ℝ) * x) ^ r := by
        linarith [Real.log_le_sub_one_of_pos hu_pos]
      rw [Real.log_rpow (by positivity),
        Real.mul_rpow (by positivity) hx_pos.le] at hlog_rpow
      have hdiv : Real.log (5 * (q : ℝ) * x) ≤ M * x ^ r := by
        dsimp only [M]
        calc
          Real.log (5 * (q : ℝ) * x) ≤ ((5 * (q : ℝ)) ^ r * x ^ r) / r :=
            (le_div_iff₀ hr).mpr (by linarith)
          _ = ((5 * (q : ℝ)) ^ r / r) * x ^ r := by ring
      exact (Real.log_le_log (by positivity) hqx).trans hdiv
    calc
      (Real.log ((q : ℝ) * (x + 4))) ^ k ≤ (M * x ^ r) ^ k :=
        pow_le_pow_left₀ hlog_nn hlog_le k
      _ = M ^ k * (x ^ r) ^ k := mul_pow M (x ^ r) k
      _ = M ^ k * x ^ ε := by
        rw [← Real.rpow_natCast (x ^ r) k, ← Real.rpow_mul hx_pos.le]
        dsimp only [r]
        rw [div_mul_cancel₀ ε hk_pos.ne']

private lemma finset_sum_biUnion_le_of_nonneg
    {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β) (f : β → ℝ)
    (hf : ∀ b ∈ s.biUnion t, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hf_s : ∀ b ∈ s.biUnion t, 0 ≤ f b := fun b hb ↦
      hf b (by rw [Finset.biUnion_insert]; exact Finset.mem_union_right _ hb)
    have hunion :
        ∑ b ∈ t a ∪ s.biUnion t, f b ≤ (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter_nn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b :=
        Finset.sum_nonneg fun b hb ↦
          hf b (by
            rw [Finset.biUnion_insert]
            exact Finset.mem_union_left _ (Finset.mem_inter.mp hb).1)
      linarith
    linarith [ih hf_s]

private lemma exists_norm_sum_dirichletZeroFinset_high_le :
    ∃ C_band : ℝ, 0 < C_band ∧
      ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q},
        χ.IsPrimitive → χ ≠ 1 → ∀ {β₀ : ℝ}, χ.QuasiRiemannHypothesis β₀ →
        ∀ {x : ℝ}, 2 ≤ x →
          ‖∑ ρ ∈ χ.dirichletZeroFinset (-x) x \ χ.dirichletZeroFinset (-1) 1,
              (χ.dirichletZeroOrder ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
            C_band * x ^ β₀ * (Real.log ((q : ℝ) * (x + 4))) ^ 2 := by
  classical
  obtain ⟨C_cnt, hC_cnt, hcnt⟩ := DirichletCharacter.exists_dirichletZeroCount_unit_band_le
  refine ⟨8 * C_cnt, by positivity, fun {q} _ {χ} hχ hne {β₀} hGRH {x} hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast DirichletCharacter.three_le_level_of_ne_one_dirichlet_bounds hne
  have hq_pos : (0 : ℝ) < q := by linarith
  have hlogqx_ge1 : (1 : ℝ) ≤ Real.log ((q : ℝ) * (x + 4)) :=
    (Real.log_exp 1).symm.trans_le
      (Real.log_le_log (Real.exp_pos 1) (by nlinarith [Real.exp_one_lt_d9]))
  let S := χ.dirichletZeroFinset (-x) x \ χ.dirichletZeroFinset (-1) 1
  let N : ℕ := ⌊x⌋₊
  have hN_ge1 : 1 ≤ N := Nat.floor_pos.mpr (by linarith)
  let band (k : ℕ) : Finset ℂ :=
    χ.dirichletZeroFinset (k : ℝ) ((k : ℝ) + 2) ∪
      χ.dirichletZeroFinset (-((k : ℝ) + 2)) (-(k : ℝ))
  have hS_sub : S ⊆ (Finset.Icc 1 N).biUnion band := by
    intro ρ hρ
    obtain ⟨hmem_x, hnot_1⟩ := Finset.mem_sdiff.mp hρ
    obtain ⟨hL, h0, h1, him_lo, him_hi⟩ :=
      (DirichletCharacter.mem_dirichletZeroFinset hne).mp hmem_x
    have habs_gt1 : 1 < |ρ.im| := by
      by_contra hle
      push Not at hle
      exact hnot_1 ((DirichletCharacter.mem_dirichletZeroFinset hne).mpr
        ⟨hL, h0, h1, (abs_le.mp hle).1, (abs_le.mp hle).2⟩)
    have habs_lex : |ρ.im| ≤ x := abs_le.mpr ⟨him_lo, him_hi⟩
    let k : ℕ := ⌊|ρ.im|⌋₊
    have hk_ge1 : 1 ≤ k := Nat.floor_pos.mpr habs_gt1.le
    have hk_leN : k ≤ N := Nat.floor_mono habs_lex
    have hk_le_abs : (k : ℝ) ≤ |ρ.im| := Nat.floor_le (by positivity)
    have habs_lt_k1 : |ρ.im| < (k : ℝ) + 1 := Nat.lt_floor_add_one |ρ.im|
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_ge1, hk_leN⟩, ?_⟩
    rw [Finset.mem_union]
    rcases le_or_gt 0 ρ.im with him_nn | him_neg
    · left
      rw [abs_of_nonneg him_nn] at hk_le_abs habs_lt_k1
      exact (DirichletCharacter.mem_dirichletZeroFinset hne).mpr
        ⟨hL, h0, h1, hk_le_abs, by linarith⟩
    · right
      rw [abs_of_neg him_neg] at hk_le_abs habs_lt_k1
      exact (DirichletCharacter.mem_dirichletZeroFinset hne).mpr
        ⟨hL, h0, h1, by linarith, by linarith⟩
  have hterm_le : ∀ ρ ∈ S,
      ‖(χ.dirichletZeroOrder ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
        (χ.dirichletZeroOrder ρ : ℝ) * (x ^ β₀ / |ρ.im|) := by
    intro ρ hρ
    obtain ⟨hmem_x, hnot_1⟩ := Finset.mem_sdiff.mp hρ
    obtain ⟨hL, h0, h1, _, _⟩ := (DirichletCharacter.mem_dirichletZeroFinset hne).mp hmem_x
    have habs_gt1 : 1 < |ρ.im| := by
      by_contra hle
      push Not at hle
      exact hnot_1 ((DirichletCharacter.mem_dirichletZeroFinset hne).mpr
        ⟨hL, h0, h1, (abs_le.mp hle).1, (abs_le.mp hle).2⟩)
    have hre_le : ρ.re ≤ β₀ := by
      by_contra hgt
      push Not at hgt
      exact hGRH ρ hgt (.inl hne) hL
    have hpow : ‖(x : ℂ) ^ ρ‖ ≤ x ^ β₀ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hre_le
    rw [norm_mul, norm_div, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact div_le_div₀ (Real.rpow_nonneg hx_pos.le β₀) hpow (by linarith)
      (Complex.abs_im_le_norm ρ)
  have hband_le : ∀ k ∈ Finset.Icc 1 N,
      ∑ ρ ∈ S ∩ band k, (χ.dirichletZeroOrder ρ : ℝ) * (x ^ β₀ / |ρ.im|) ≤
        4 * C_cnt * x ^ β₀ * Real.log ((q : ℝ) * (x + 4)) * (k : ℝ)⁻¹ := by
    intro k hk
    obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hk_le_x : (k : ℝ) ≤ x := (Nat.cast_le.mpr hkN).trans (Nat.floor_le hx_pos.le)
    have habs_ge_k : ∀ ρ ∈ band k, (k : ℝ) ≤ |ρ.im| := by
      intro ρ hρ
      rcases Finset.mem_union.mp hρ with hpos | hneg
      · obtain ⟨_, _, _, hlo, _⟩ := (DirichletCharacter.mem_dirichletZeroFinset hne).mp hpos
        have hnn : 0 ≤ ρ.im := le_trans (by positivity) hlo
        rwa [abs_of_nonneg hnn]
      · obtain ⟨_, _, _, _, hhi⟩ := (DirichletCharacter.mem_dirichletZeroFinset hne).mp hneg
        have hnp : ρ.im ≤ 0 := hhi.trans (by linarith)
        rw [abs_of_nonpos hnp]
        linarith
    have hsum1 :
        ∑ ρ ∈ S ∩ band k, (χ.dirichletZeroOrder ρ : ℝ) * (x ^ β₀ / |ρ.im|) ≤
          (∑ ρ ∈ band k, (χ.dirichletZeroOrder ρ : ℝ)) * (x ^ β₀ * (k : ℝ)⁻¹) := by
      calc
        ∑ ρ ∈ S ∩ band k, (χ.dirichletZeroOrder ρ : ℝ) * (x ^ β₀ / |ρ.im|)
          ≤ ∑ ρ ∈ band k, (χ.dirichletZeroOrder ρ : ℝ) * (x ^ β₀ * (k : ℝ)⁻¹) := by
              refine (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
                fun _ _ _ ↦ by positivity).trans ?_
              refine Finset.sum_le_sum fun ρ hρ ↦ ?_
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              rw [← div_eq_mul_inv]
              exact div_le_div_of_nonneg_left (Real.rpow_nonneg hx_pos.le β₀) hk_pos
                (habs_ge_k ρ hρ)
        _ = (∑ ρ ∈ band k, (χ.dirichletZeroOrder ρ : ℝ)) * (x ^ β₀ * (k : ℝ)⁻¹) := by
              rw [← Finset.sum_mul]
    have hcard_band :
        ∑ ρ ∈ band k, (χ.dirichletZeroOrder ρ : ℝ) ≤
          4 * C_cnt * Real.log ((q : ℝ) * (x + 4)) := by
      have hunion :
          ∑ ρ ∈ band k, χ.dirichletZeroOrder ρ ≤
            χ.dirichletZeroCount ((k : ℝ) + 1 - 1) ((k : ℝ) + 1 + 1) +
              χ.dirichletZeroCount (-((k : ℝ) + 1) - 1) (-((k : ℝ) + 1) + 1) := by
        have h1 : band k =
            χ.dirichletZeroFinset ((k : ℝ) + 1 - 1) ((k : ℝ) + 1 + 1) ∪
              χ.dirichletZeroFinset (-((k : ℝ) + 1) - 1) (-((k : ℝ) + 1) + 1) := by
          dsimp only [band]
          congr 2 <;> ring
        rw [h1]
        have hu := Finset.sum_union_inter
          (s₁ := χ.dirichletZeroFinset ((k : ℝ) + 1 - 1) ((k : ℝ) + 1 + 1))
          (s₂ := χ.dirichletZeroFinset (-((k : ℝ) + 1) - 1) (-((k : ℝ) + 1) + 1))
          (f := χ.dirichletZeroOrder)
        rw [DirichletCharacter.dirichletZeroCount_def, DirichletCharacter.dirichletZeroCount_def]
        omega
      have hc1 := hcnt χ hχ hne ((k : ℝ) + 1)
      have hc2 := hcnt χ hχ hne (-((k : ℝ) + 1))
      rw [abs_of_pos (by positivity)] at hc1
      rw [abs_neg, abs_of_pos (by positivity)] at hc2
      have hlog_le : Real.log ((q : ℝ) * ((k : ℝ) + 1 + 4)) ≤
          2 * Real.log ((q : ℝ) * (x + 4)) := by
        have hsq : (q : ℝ) * ((k : ℝ) + 1 + 4) ≤ ((q : ℝ) * (x + 4)) ^ 2 := by
          have hkx : (k : ℝ) + 5 ≤ 2 * (x + 4) := by linarith
          have h2q : (2 : ℝ) ≤ (q : ℝ) * (x + 4) := by nlinarith
          nlinarith
        exact (Real.log_le_log (by positivity) hsq).trans_eq (by rw [Real.log_pow]; ring)
      have hcast :
          ∑ ρ ∈ band k, (χ.dirichletZeroOrder ρ : ℝ) ≤
            (χ.dirichletZeroCount ((k : ℝ) + 1 - 1) ((k : ℝ) + 1 + 1) : ℝ) +
              (χ.dirichletZeroCount (-((k : ℝ) + 1) - 1) (-((k : ℝ) + 1) + 1) : ℝ) := by
        exact_mod_cast hunion
      nlinarith
    calc
      ∑ ρ ∈ S ∩ band k, (χ.dirichletZeroOrder ρ : ℝ) * (x ^ β₀ / |ρ.im|)
        ≤ (∑ ρ ∈ band k, (χ.dirichletZeroOrder ρ : ℝ)) * (x ^ β₀ * (k : ℝ)⁻¹) := hsum1
      _ ≤ (4 * C_cnt * Real.log ((q : ℝ) * (x + 4))) * (x ^ β₀ * (k : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right hcard_band (by positivity)
      _ = 4 * C_cnt * x ^ β₀ * Real.log ((q : ℝ) * (x + 4)) * (k : ℝ)⁻¹ := by ring
  have hharm : ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ ≤ 2 * Real.log ((q : ℝ) * (x + 4)) := by
    have hh := harmonic_le_one_add_log N
    rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hh
    have hsum_eq : ∑ i ∈ Finset.Icc 1 N, (((i : ℚ)⁻¹ : ℚ) : ℝ) =
        ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ := by
      refine Finset.sum_congr rfl fun k _ ↦ by simp
    rw [hsum_eq] at hh
    have hN_le : (N : ℝ) ≤ (q : ℝ) * (x + 4) := by
      have hNx : (N : ℝ) ≤ x := Nat.floor_le hx_pos.le
      nlinarith
    have hlogN : Real.log (N : ℝ) ≤ Real.log ((q : ℝ) * (x + 4)) :=
      Real.log_le_log (by exact_mod_cast hN_ge1) hN_le
    linarith
  have hcover : S = (Finset.Icc 1 N).biUnion (fun k ↦ S ∩ band k) := by
    ext ρ
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    exact ⟨fun hρ ↦ by
      obtain ⟨k, hk, hbk⟩ := Finset.mem_biUnion.mp (hS_sub hρ)
      exact ⟨k, hk, hρ, hbk⟩, fun ⟨_, _, hρ, _⟩ ↦ hρ⟩
  calc
    ‖∑ ρ ∈ S, (χ.dirichletZeroOrder ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖
      ≤ ∑ ρ ∈ S, ‖(χ.dirichletZeroOrder ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ := norm_sum_le _ _
    _ ≤ ∑ ρ ∈ S, (χ.dirichletZeroOrder ρ : ℝ) * (x ^ β₀ / |ρ.im|) :=
        Finset.sum_le_sum hterm_le
    _ = ∑ ρ ∈ (Finset.Icc 1 N).biUnion (fun k ↦ S ∩ band k),
          (χ.dirichletZeroOrder ρ : ℝ) * (x ^ β₀ / |ρ.im|) := by rw [← hcover]
    _ ≤ ∑ k ∈ Finset.Icc 1 N,
          ∑ ρ ∈ S ∩ band k, (χ.dirichletZeroOrder ρ : ℝ) * (x ^ β₀ / |ρ.im|) :=
        finset_sum_biUnion_le_of_nonneg _ _ _ fun ρ hρ ↦ by
          rw [← hcover] at hρ
          exact (norm_nonneg _).trans (hterm_le ρ hρ)
    _ ≤ ∑ k ∈ Finset.Icc 1 N,
          4 * C_cnt * x ^ β₀ * Real.log ((q : ℝ) * (x + 4)) * (k : ℝ)⁻¹ :=
        Finset.sum_le_sum hband_le
    _ = 4 * C_cnt * x ^ β₀ * Real.log ((q : ℝ) * (x + 4)) *
          ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ := by rw [← Finset.mul_sum]
    _ ≤ 4 * C_cnt * x ^ β₀ * Real.log ((q : ℝ) * (x + 4)) *
          (2 * Real.log ((q : ℝ) * (x + 4))) :=
        mul_le_mul_of_nonneg_left hharm (by positivity)
    _ = 8 * C_cnt * x ^ β₀ * (Real.log ((q : ℝ) * (x + 4))) ^ 2 := by ring

private lemma exists_norm_psiTwist_le_of_isPrimitive
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    {β₀ : ℝ} (hβ₀_lo : 1 / 2 ≤ β₀) (hGRH : χ.QuasiRiemannHypothesis β₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → ‖Chebyshev.psiTwist χ x‖ ≤ C * x ^ (β₀ + ε) := by
  classical
  obtain ⟨C_ef, hC_ef, hef⟩ := DirichletCharacter.exists_psiTwist_truncated_explicit_formula
  obtain ⟨C_band, hC_band, hband⟩ := exists_norm_sum_dirichletZeroFinset_high_le
  obtain ⟨C_log, hC_log, hlog_pow⟩ := exists_log_pow_le_rpow hε q 2
  let S₁ : ℝ := ∑ ρ ∈ χ.dirichletZeroFinset (-1) 1, (χ.dirichletZeroOrder ρ : ℝ) / ‖ρ‖
  have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ ↦ by positivity
  let C_small : ℝ := ∑ n ∈ Finset.Ioc 0 2, ArithmeticFunction.vonMangoldt n
  have hC_small_nn : 0 ≤ C_small :=
    Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
  let K : ℝ := C_ef * (3 + S₁) + S₁ + C_band + C_small + 1
  have hK_pos : 0 < K := by positivity
  refine ⟨K * C_log, mul_pos hK_pos hC_log, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast DirichletCharacter.three_le_level_of_ne_one_dirichlet_bounds hne
  have hlogqx_ge1 : (1 : ℝ) ≤ Real.log ((q : ℝ) * (x + 4)) :=
    (Real.log_exp 1).symm.trans_le
      (Real.log_le_log (Real.exp_pos 1) (by nlinarith [Real.exp_one_lt_d9]))
  rcases lt_or_ge x 2 with hx2 | hx2
  · have hfloor_le : ⌊x⌋₊ ≤ 2 := by
      have : ⌊x⌋₊ < 2 := (Nat.floor_lt hx_pos.le).mpr hx2
      omega
    have hpsi_le : ‖Chebyshev.psiTwist χ x‖ ≤ C_small := by
      rw [Chebyshev.psiTwist_def]
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun n _ ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right hfloor_le)
          fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one n)
    have h1_le_xβ : (1 : ℝ) ≤ x ^ β₀ := Real.one_le_rpow hx (by linarith)
    have h1_le_log : (1 : ℝ) ≤ (Real.log ((q : ℝ) * (x + 4))) ^ 2 := by nlinarith
    have h1_le_Clog : (1 : ℝ) ≤ C_log * x ^ ε := h1_le_log.trans (hlog_pow x hx)
    have hsmall_le_K : C_small ≤ K := by
      dsimp only [K]
      have : 0 ≤ C_ef * (3 + S₁) := by positivity
      linarith
    calc
      ‖Chebyshev.psiTwist χ x‖ ≤ C_small := hpsi_le
      _ ≤ K := hsmall_le_K
      _ ≤ K * (x ^ β₀ * (C_log * x ^ ε)) :=
          le_mul_of_one_le_right hK_pos.le (one_le_mul_of_one_le_of_one_le h1_le_xβ h1_le_Clog)
      _ = K * C_log * (x ^ β₀ * x ^ ε) := by ring
      _ = K * C_log * x ^ (β₀ + ε) := by rw [← Real.rpow_add hx_pos]
  · have hef_x := hef q χ hχ hne x x hx2 hx2 le_rfl
    rw [div_self hx_pos.ne', one_mul] at hef_x
    have hlow_le :
        ‖∑ ρ ∈ χ.dirichletZeroFinset (-1) 1,
            (χ.dirichletZeroOrder ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤ x ^ β₀ * S₁ := by
      calc
        ‖∑ ρ ∈ χ.dirichletZeroFinset (-1) 1,
            (χ.dirichletZeroOrder ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖
          ≤ ∑ ρ ∈ χ.dirichletZeroFinset (-1) 1,
              (χ.dirichletZeroOrder ρ : ℝ) * (x ^ β₀ / ‖ρ‖) := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ ↦ ?_)
              obtain ⟨hL, _, _, _, _⟩ := (DirichletCharacter.mem_dirichletZeroFinset hne).mp hρ
              have hre_le : ρ.re ≤ β₀ := by
                by_contra hgt
                push Not at hgt
                exact hGRH ρ hgt (.inl hne) hL
              have hpow : ‖(x : ℂ) ^ ρ‖ ≤ x ^ β₀ := by
                rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
                exact Real.rpow_le_rpow_of_exponent_le hx hre_le
              rw [norm_mul, norm_div, Complex.norm_natCast]
              exact mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right hpow (norm_nonneg ρ)) (Nat.cast_nonneg _)
        _ = x ^ β₀ * S₁ := by
              dsimp only [S₁]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ρ _ ↦ by ring
    have hsplit_zeros :
        ∑ ρ ∈ χ.dirichletZeroFinset (-x) x,
            (χ.dirichletZeroOrder ρ : ℂ) * ((x : ℂ) ^ ρ / ρ) =
          (∑ ρ ∈ χ.dirichletZeroFinset (-1) 1,
              (χ.dirichletZeroOrder ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) +
            ∑ ρ ∈ χ.dirichletZeroFinset (-x) x \ χ.dirichletZeroFinset (-1) 1,
              (χ.dirichletZeroOrder ρ : ℂ) * ((x : ℂ) ^ ρ / ρ) := by
      have hsub : χ.dirichletZeroFinset (-1) 1 ⊆ χ.dirichletZeroFinset (-x) x := by
        intro ρ hρ
        obtain ⟨hL, h0, h1, hlo, hhi⟩ := (DirichletCharacter.mem_dirichletZeroFinset hne).mp hρ
        exact (DirichletCharacter.mem_dirichletZeroFinset hne).mpr
          ⟨hL, h0, h1, by linarith, by linarith⟩
      rw [← Finset.sum_sdiff hsub, add_comm]
    have hlog_sq_ge1 : (1 : ℝ) ≤ (Real.log ((q : ℝ) * (x + 4))) ^ 2 := by nlinarith
    have hxβ_nn : 0 ≤ x ^ β₀ := Real.rpow_nonneg hx_pos.le β₀
    have hzeros_le :
        ‖∑ ρ ∈ χ.dirichletZeroFinset (-x) x,
            (χ.dirichletZeroOrder ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖ ≤
          (S₁ + C_band) * x ^ β₀ * (Real.log ((q : ℝ) * (x + 4))) ^ 2 := by
      rw [hsplit_zeros]
      have hhigh := hband hχ hne hGRH hx2
      have hS1_mul : x ^ β₀ * S₁ ≤ x ^ β₀ * S₁ * (Real.log ((q : ℝ) * (x + 4))) ^ 2 :=
        le_mul_of_one_le_right (mul_nonneg hxβ_nn hS₁_nn) hlog_sq_ge1
      calc
        ‖(∑ ρ ∈ χ.dirichletZeroFinset (-1) 1,
              (χ.dirichletZeroOrder ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) +
            ∑ ρ ∈ χ.dirichletZeroFinset (-x) x \ χ.dirichletZeroFinset (-1) 1,
              (χ.dirichletZeroOrder ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)‖
          ≤ x ^ β₀ * S₁ + C_band * x ^ β₀ * (Real.log ((q : ℝ) * (x + 4))) ^ 2 :=
              (norm_add_le _ _).trans (add_le_add hlow_le hhigh)
        _ ≤ x ^ β₀ * S₁ * (Real.log ((q : ℝ) * (x + 4))) ^ 2 +
              C_band * x ^ β₀ * (Real.log ((q : ℝ) * (x + 4))) ^ 2 := by linarith
        _ = (S₁ + C_band) * x ^ β₀ * (Real.log ((q : ℝ) * (x + 4))) ^ 2 := by ring
    have hef_rhs_le :
        Real.log x + Real.log (q : ℝ) + S₁ + (Real.log ((q : ℝ) * x)) ^ 2 ≤
          (3 + S₁) * x ^ β₀ * (Real.log ((q : ℝ) * (x + 4))) ^ 2 := by
      have hlogx_le : Real.log x ≤ (Real.log ((q : ℝ) * (x + 4))) ^ 2 :=
        (Real.log_le_log hx_pos (by nlinarith)).trans
          (le_mul_of_one_le_right (by linarith) (by linarith) |>.trans_eq (sq _).symm)
      have hlogq_le : Real.log (q : ℝ) ≤ (Real.log ((q : ℝ) * (x + 4))) ^ 2 :=
        (Real.log_le_log (by linarith) (by nlinarith)).trans
          (le_mul_of_one_le_right (by linarith) (by linarith) |>.trans_eq (sq _).symm)
      have hlogqx_le : Real.log ((q : ℝ) * x) ≤ Real.log ((q : ℝ) * (x + 4)) :=
        Real.log_le_log (by positivity) (by nlinarith)
      have hlogqx_nn : 0 ≤ Real.log ((q : ℝ) * x) :=
        Real.log_nonneg (by nlinarith)
      have hsq_le : (Real.log ((q : ℝ) * x)) ^ 2 ≤ (Real.log ((q : ℝ) * (x + 4))) ^ 2 :=
        pow_le_pow_left₀ hlogqx_nn hlogqx_le 2
      have h1_le_xβ : (1 : ℝ) ≤ x ^ β₀ := Real.one_le_rpow hx (by linarith)
      have hsum_lhs :
          Real.log x + Real.log (q : ℝ) + S₁ + (Real.log ((q : ℝ) * x)) ^ 2 ≤
            (3 + S₁) * (Real.log ((q : ℝ) * (x + 4))) ^ 2 := by
        have hS1_le : S₁ ≤ S₁ * (Real.log ((q : ℝ) * (x + 4))) ^ 2 :=
          le_mul_of_one_le_right hS₁_nn hlog_sq_ge1
        linarith
      calc
        Real.log x + Real.log (q : ℝ) + S₁ + (Real.log ((q : ℝ) * x)) ^ 2
          ≤ (3 + S₁) * (Real.log ((q : ℝ) * (x + 4))) ^ 2 := hsum_lhs
        _ = (3 + S₁) * 1 * (Real.log ((q : ℝ) * (x + 4))) ^ 2 := by ring
        _ ≤ (3 + S₁) * x ^ β₀ * (Real.log ((q : ℝ) * (x + 4))) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1_le_xβ (by positivity)) (sq_nonneg _)
    have hpsi_bd :
        ‖Chebyshev.psiTwist χ x‖ ≤
          K * x ^ β₀ * (Real.log ((q : ℝ) * (x + 4))) ^ 2 := by
      let Z := ∑ ρ ∈ χ.dirichletZeroFinset (-x) x,
        (χ.dirichletZeroOrder ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)
      have htri : ‖Chebyshev.psiTwist χ x‖ ≤ ‖Chebyshev.psiTwist χ x + Z‖ + ‖Z‖ := by
        simpa only [add_sub_cancel_right] using
          norm_sub_le (Chebyshev.psiTwist χ x + Z) Z
      have hef_x' :
          ‖Chebyshev.psiTwist χ x + Z‖ ≤
            C_ef * ((3 + S₁) * x ^ β₀ * (Real.log ((q : ℝ) * (x + 4))) ^ 2) :=
        hef_x.trans (mul_le_mul_of_nonneg_left hef_rhs_le hC_ef.le)
      have hW_nn : 0 ≤ x ^ β₀ * (Real.log ((q : ℝ) * (x + 4))) ^ 2 := by positivity
      calc
        ‖Chebyshev.psiTwist χ x‖
          ≤ C_ef * ((3 + S₁) * x ^ β₀ * (Real.log ((q : ℝ) * (x + 4))) ^ 2) +
              (S₁ + C_band) * x ^ β₀ * (Real.log ((q : ℝ) * (x + 4))) ^ 2 :=
              htri.trans (add_le_add hef_x' hzeros_le)
        _ = (C_ef * (3 + S₁) + S₁ + C_band) * (x ^ β₀ * (Real.log ((q : ℝ) * (x + 4))) ^ 2) := by
              ring
        _ ≤ K * (x ^ β₀ * (Real.log ((q : ℝ) * (x + 4))) ^ 2) :=
              mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) hW_nn
        _ = K * x ^ β₀ * (Real.log ((q : ℝ) * (x + 4))) ^ 2 := by ring
    calc
      ‖Chebyshev.psiTwist χ x‖ ≤ K * x ^ β₀ * (Real.log ((q : ℝ) * (x + 4))) ^ 2 := hpsi_bd
      _ ≤ K * x ^ β₀ * (C_log * x ^ ε) :=
          mul_le_mul_of_nonneg_left (hlog_pow x hx) (by positivity)
      _ = K * C_log * (x ^ β₀ * x ^ ε) := by ring
      _ = K * C_log * x ^ (β₀ + ε) := by rw [← Real.rpow_add hx_pos]

private lemma exists_norm_psiTwist_le_of_quasiRiemannHypothesis
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hne : χ ≠ 1)
    {β₀ : ℝ} (hβ₀_lo : 1 / 2 ≤ β₀) (hGRH : χ.QuasiRiemannHypothesis β₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → ‖Chebyshev.psiTwist χ x‖ ≤ C * x ^ (β₀ + ε) := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hprim : χ.primitiveCharacter.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hne_prim : χ.primitiveCharacter ≠ 1 := by
    intro h1
    have hcond1 : χ.conductor = 1 := (hprim.eq_one_iff).mp h1
    exact hne (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hcond1)
  have hGRH_prim : χ.primitiveCharacter.QuasiRiemannHypothesis β₀ :=
    (DirichletCharacter.quasiRiemannHypothesis_primitiveCharacter_iff χ (by linarith)).mpr hGRH
  obtain ⟨C₁, hC₁, hbd_prim⟩ :=
    exists_norm_psiTwist_le_of_isPrimitive hprim hne_prim hβ₀_lo hGRH_prim hε
  obtain ⟨C₂, hC₂, hlog_bd⟩ := exists_log_pow_le_rpow hε q 1
  let C_small : ℝ := 2 * ∑ n ∈ Finset.Ioc 0 2, ArithmeticFunction.vonMangoldt n
  have hC_small_nn : 0 ≤ C_small := by
    dsimp only [C_small]
    exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast DirichletCharacter.three_le_level_of_ne_one_dirichlet_bounds hne
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith)
  let C_tot : ℝ := C₁ + 2 * Real.log (q : ℝ) * C₂ + C_small + 1
  refine ⟨C_tot, by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have htri :
      ‖Chebyshev.psiTwist χ x‖ ≤
        ‖Chebyshev.psiTwist χ x - Chebyshev.psiTwist χ.primitiveCharacter x‖ +
          ‖Chebyshev.psiTwist χ.primitiveCharacter x‖ := by
    simpa only [sub_add_cancel] using
      norm_add_le (Chebyshev.psiTwist χ x - Chebyshev.psiTwist χ.primitiveCharacter x)
        (Chebyshev.psiTwist χ.primitiveCharacter x)
  rcases lt_or_ge x 2 with hx2 | hx2
  · have hfloor_le : ⌊x⌋₊ ≤ 2 := by
      have : ⌊x⌋₊ < 2 := (Nat.floor_lt hx_pos.le).mpr hx2
      omega
    have hdiff_le :
        ‖Chebyshev.psiTwist χ x - Chebyshev.psiTwist χ.primitiveCharacter x‖ ≤ C_small := by
      have h_each : ∀ {d : ℕ} [NeZero d] (ψ : DirichletCharacter ℂ d),
          ‖Chebyshev.psiTwist ψ x‖ ≤ ∑ n ∈ Finset.Ioc 0 2, ArithmeticFunction.vonMangoldt n := by
        intro d _ ψ
        rw [Chebyshev.psiTwist_def]
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum fun n _ ↦ ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right hfloor_le)
            fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (ψ.norm_le_one n)
      have h1 := h_each χ
      have h2 := h_each χ.primitiveCharacter
      dsimp only [C_small]
      linarith [norm_sub_le (Chebyshev.psiTwist χ x) (Chebyshev.psiTwist χ.primitiveCharacter x)]
    have h1_le_x : (1 : ℝ) ≤ x ^ (β₀ + ε) := Real.one_le_rpow hx (by linarith)
    have hprim_x := hbd_prim x hx
    have hsmall_x : C_small ≤ C_small * x ^ (β₀ + ε) :=
      le_mul_of_one_le_right hC_small_nn h1_le_x
    calc
      ‖Chebyshev.psiTwist χ x‖
        ≤ C_small * x ^ (β₀ + ε) + C₁ * x ^ (β₀ + ε) :=
            htri.trans (add_le_add (hdiff_le.trans hsmall_x) hprim_x)
      _ = (C₁ + C_small) * x ^ (β₀ + ε) := by ring
      _ ≤ C_tot * x ^ (β₀ + ε) :=
          mul_le_mul_of_nonneg_right
            (by dsimp only [C_tot]; nlinarith)
            (by positivity)
  · have hdiff := Chebyshev.norm_psiTwist_sub_primitiveCharacter_le χ hx2
    have hlogx_le : Real.log x ≤ C₂ * x ^ ε := by
      have h1 : Real.log x ≤ (Real.log ((q : ℝ) * (x + 4))) ^ 1 := by
        rw [pow_one]
        exact Real.log_le_log hx_pos (by nlinarith)
      exact h1.trans (hlog_bd x hx)
    have h1_le_xβ : (1 : ℝ) ≤ x ^ β₀ := Real.one_le_rpow hx (by linarith)
    have hdiff_rpow :
        2 * Real.log (q : ℝ) * Real.log x ≤ 2 * Real.log (q : ℝ) * C₂ * x ^ (β₀ + ε) := by
      calc
        2 * Real.log (q : ℝ) * Real.log x
          ≤ 2 * Real.log (q : ℝ) * (C₂ * x ^ ε) :=
              mul_le_mul_of_nonneg_left hlogx_le (by positivity)
        _ = 2 * Real.log (q : ℝ) * C₂ * (1 * x ^ ε) := by ring
        _ ≤ 2 * Real.log (q : ℝ) * C₂ * (x ^ β₀ * x ^ ε) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right h1_le_xβ (by positivity)) (by positivity)
        _ = 2 * Real.log (q : ℝ) * C₂ * x ^ (β₀ + ε) := by rw [← Real.rpow_add hx_pos]
    have hprim_x := hbd_prim x hx
    calc
      ‖Chebyshev.psiTwist χ x‖
        ≤ 2 * Real.log (q : ℝ) * C₂ * x ^ (β₀ + ε) + C₁ * x ^ (β₀ + ε) :=
            htri.trans (add_le_add (hdiff.trans hdiff_rpow) hprim_x)
      _ = (C₁ + 2 * Real.log (q : ℝ) * C₂) * x ^ (β₀ + ε) := by ring
      _ ≤ C_tot * x ^ (β₀ + ε) :=
          mul_le_mul_of_nonneg_right (by dsimp only [C_tot]; linarith) (by positivity)

/-! ### 3. Partial Summation and Forward Direction `(i) → (ii)` -/

private lemma exists_norm_deriv_testFunction_le
    (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) :
    ∃ M' : ℝ, 0 ≤ M' ∧ ∀ u : ℝ, ‖deriv (B : ℝ → ℂ) u‖ ≤ M' := by
  have hcont : Continuous (deriv (B : ℝ → ℂ)) := B.contDiff.continuous_deriv (by simp)
  obtain ⟨M', hM'⟩ := hcont.bounded_above_of_compact_support B.hasCompactSupport.deriv
  exact ⟨max 0 M', le_max_left 0 M', fun u ↦ (hM' u).trans (le_max_right 0 M')⟩

private lemma norm_testFunction_apply_div_sub_le
    {B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)} {M' : ℝ}
    (hM' : ∀ u : ℝ, ‖deriv (B : ℝ → ℂ) u‖ ≤ M') {X : ℝ} (hX : 0 < X) (n : ℕ) :
    ‖B ((n : ℝ) / X) - B (((n + 1 : ℕ) : ℝ) / X)‖ ≤ M' / X := by
  have hdiff : ∀ u ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ (B : ℝ → ℂ) u := fun u _ ↦
    (B.contDiff.differentiable (by simp)).differentiableAt
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le hdiff
    (fun u _ ↦ hM' u) convex_univ (Set.mem_univ (((n + 1 : ℕ) : ℝ) / X))
    (Set.mem_univ ((n : ℝ) / X))
  have hdist : ‖(n : ℝ) / X - ((n + 1 : ℕ) : ℝ) / X‖ = 1 / X := by
    have hsub : (n : ℝ) / X - ((n + 1 : ℕ) : ℝ) / X = -(1 / X) := by
      push_cast
      ring
    rw [hsub, norm_neg, Real.norm_of_nonneg (by positivity)]
  calc
    ‖B ((n : ℝ) / X) - B (((n + 1 : ℕ) : ℝ) / X)‖
      ≤ M' * ‖(n : ℝ) / X - ((n + 1 : ℕ) : ℝ) / X‖ := hmv
    _ = M' / X := by rw [hdist]; ring

/-- Truncates `∑' n : ℕ, f n * B (n / X)` to `Finset.Ico 1 N` whenever `f 0 = 0` and
`tsupport B ⊆ (-∞, b]` with `b * X < N`. -/
theorem tsum_mul_testFunction_eq_sum_Ico
    (f : ℕ → ℂ) (hf0 : f 0 = 0)
    {B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)} {b : ℝ}
    (hb_supp : tsupport (B : ℝ → ℂ) ⊆ Set.Iic b) {X : ℝ} (hX : 0 < X)
    {N : ℕ} (hN : b * X < (N : ℝ)) :
    (∑' n : ℕ, f n * B ((n : ℝ) / X)) = ∑ n ∈ Finset.Ico 1 N, f n * B ((n : ℝ) / X) := by
  have hvanish : ∀ n : ℕ, n ∉ Finset.Ico 1 N → f n * B ((n : ℝ) / X) = 0 := by
    intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [hf0, zero_mul]
    · have hN_le : N ≤ n := by
        by_contra hlt
        exact hn (Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hn0, Nat.lt_of_not_ge hlt⟩)
      have hb_lt : b < (n : ℝ) / X := by
        rw [lt_div_iff₀ hX]
        exact hN.trans_le (by exact_mod_cast hN_le)
      have hnot_supp : (n : ℝ) / X ∉ tsupport (B : ℝ → ℂ) := fun hmem ↦
        not_le.mpr hb_lt (hb_supp hmem)
      rw [image_eq_zero_of_notMem_tsupport hnot_supp, mul_zero]
  exact tsum_eq_sum hvanish

private lemma psiTwist_nat_sub_prev
    {q : ℕ} (χ : DirichletCharacter ℂ q) {n : ℕ} (hn : 1 ≤ n) :
    (ArithmeticFunction.vonMangoldt n : ℂ) * χ n =
      Chebyshev.psiTwist χ (n : ℝ) - Chebyshev.psiTwist χ ((n - 1 : ℕ) : ℝ) := by
  rw [Chebyshev.psiTwist_def, Chebyshev.psiTwist_def, Nat.floor_natCast, Nat.floor_natCast]
  have hIoc : Finset.Ioc 0 n = insert n (Finset.Ioc 0 (n - 1)) := by
    ext k
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  have hnot : n ∉ Finset.Ioc 0 (n - 1) := by
    simp only [Finset.mem_Ioc]
    omega
  rw [hIoc, Finset.sum_insert hnot, add_sub_cancel_right]

private lemma sum_Ico_vonMangoldt_chi_mul_eq_by_parts
    {q : ℕ} (χ : DirichletCharacter ℂ q) (g : ℕ → ℂ) {N : ℕ} (hN : 1 ≤ N) (hgN : g N = 0) :
    ∑ n ∈ Finset.Ico 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * g n =
      ∑ n ∈ Finset.Ico 1 N, Chebyshev.psiTwist χ (n : ℝ) * (g n - g (n + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 1 := ⟨N - 1, by omega⟩
  clear hN
  induction m generalizing g with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Ico 1 (m + 1 + 1) = Finset.Ico 1 (m + 1) ∪ {m + 1} := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]
      omega
    have hdisj : Disjoint (Finset.Ico 1 (m + 1)) {m + 1} := by simp
    let g' : ℕ → ℂ := fun k ↦ if k = m + 1 then 0 else g k
    have hg'_top : g' (m + 1) = 0 := by simp [g']
    have hlhs :
        ∑ n ∈ Finset.Ico 1 (m + 1 + 1), (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * g n =
          (∑ n ∈ Finset.Ico 1 (m + 1), (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * g' n) +
            (ArithmeticFunction.vonMangoldt (m + 1) : ℂ) *
              χ ((m + 1 : ℕ) : ZMod q) * g (m + 1) := by
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton]
      congr 1
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hne : n ≠ m + 1 := (Finset.mem_Ico.mp hn).2.ne
      simp [g', hne]
    rw [hlhs, ih g' hg'_top, psiTwist_nat_sub_prev χ (by omega : 1 ≤ m + 1),
      show m + 1 - 1 = m by omega, hsplit, Finset.sum_union hdisj, Finset.sum_singleton,
      hgN, sub_zero]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hsplit2 : Finset.Ico 1 (m + 1) = Finset.Ico 1 m ∪ {m} := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]
        omega
      have hdisj2 : Disjoint (Finset.Ico 1 m) {m} := by simp
      rw [hsplit2, Finset.sum_union hdisj2, Finset.sum_singleton,
        Finset.sum_union hdisj2, Finset.sum_singleton]
      have hcongr :
          ∑ n ∈ Finset.Ico 1 m, Chebyshev.psiTwist χ (n : ℝ) * (g' n - g' (n + 1)) =
            ∑ n ∈ Finset.Ico 1 m, Chebyshev.psiTwist χ (n : ℝ) * (g n - g (n + 1)) := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn_lt : n < m := (Finset.mem_Ico.mp hn).2
        have h1 : n ≠ m + 1 := by omega
        have h2 : n + 1 ≠ m + 1 := by omega
        dsimp only [g']
        rw [ite_eq_right h1, ite_eq_right h2]
      have hm_ne : m ≠ m + 1 := by omega
      rw [hcongr]
      simp only [g', hm_ne, ↓reduceIte]
      ring

/-- Under `χ.QuasiRiemannHypothesis β₀` for a nonprincipal character $\chi$ modulo $q$ and
$\beta_0 \ge 1 / 2$, every smooth compactly supported test function $B \in C_c^\infty(\mathbb{R}^+)$
and $\varepsilon > 0$ satisfy
$\|\sum_{n \ge 1} \Lambda(n) \chi(n) B(n / X)\| \le C X^{\beta_0 + \varepsilon}$ for all $X \ge 1$.
-/
theorem exists_testFunction_bound_of_quasiRiemannHypothesis
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {β₀ : ℝ} (hβ₀_lo : 1 / 2 ≤ β₀) (hGRH : χ.QuasiRiemannHypothesis β₀)
    (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      ‖∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * B (n / X)‖ ≤
        C * X ^ (β₀ + ε) := by
  obtain ⟨C_psi, hC_psi, hpsi⟩ :=
    exists_norm_psiTwist_le_of_quasiRiemannHypothesis hχ hβ₀_lo hGRH hε
  obtain ⟨a, b, _, hab, hsupp⟩ := exists_Icc_tsupport_subset B
  have hb_pos : 0 < b := by linarith
  have hb_supp : tsupport (B : ℝ → ℂ) ⊆ Set.Iic b :=
    hsupp.trans fun _ hu ↦ hu.2
  obtain ⟨M', hM'_nn, hM'⟩ := exists_norm_deriv_testFunction_le B
  let b₁ : ℝ := max 1 (b + 1)
  have hb₁_pos : 0 < b₁ := by positivity
  let C_out : ℝ := C_psi * (M' + 1) * b₁ ^ (β₀ + ε + 1)
  refine ⟨C_out, by positivity, fun X hX ↦ ?_⟩
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  let N : ℕ := ⌊b * X⌋₊ + 2
  have hN_gt : b * X < (N : ℝ) := by
    dsimp only [N]
    push_cast
    linarith [Nat.lt_floor_add_one (b * X)]
  have hN_ge1 : 1 ≤ N := by omega
  have hBN : B ((N : ℝ) / X) = 0 := by
    have hb_lt : b < (N : ℝ) / X := (lt_div_iff₀ hX_pos).mpr hN_gt
    exact image_eq_zero_of_notMem_tsupport fun hmem ↦ not_le.mpr hb_lt (hb_supp hmem)
  have htsum :
      (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * B ((n : ℝ) / X)) =
        ∑ n ∈ Finset.Ico 1 N,
          Chebyshev.psiTwist χ (n : ℝ) *
            (B ((n : ℝ) / X) - B (((n + 1 : ℕ) : ℝ) / X)) := by
    rw [tsum_mul_testFunction_eq_sum_Ico
      (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ) * χ n)
      (by simp) hb_supp hX_pos hN_gt]
    exact sum_Ico_vonMangoldt_chi_mul_eq_by_parts χ (fun n ↦ B ((n : ℝ) / X)) hN_ge1 hBN
  rw [htsum]
  have hn_ub : ∀ n ∈ Finset.Ico 1 N, (n : ℝ) ≤ b₁ * X := by
    intro n hn
    have hn_lt : n < ⌊b * X⌋₊ + 2 := (Finset.mem_Ico.mp hn).2
    have hn_le_fl : n ≤ ⌊b * X⌋₊ + 1 := by omega
    have hfl_le : (⌊b * X⌋₊ : ℝ) ≤ b * X := Nat.floor_le (by positivity)
    have hb1_ge : b + 1 ≤ b₁ := le_max_right 1 (b + 1)
    have hn_cast : (n : ℝ) ≤ (⌊b * X⌋₊ : ℝ) + 1 := by exact_mod_cast hn_le_fl
    nlinarith
  have hcard_le : ((Finset.Ico 1 N).card : ℝ) ≤ b₁ * X := by
    rw [Nat.card_Ico]
    have hfl_le : (⌊b * X⌋₊ : ℝ) ≤ b * X := Nat.floor_le (by positivity)
    have hb1_ge : b + 1 ≤ b₁ := le_max_right 1 (b + 1)
    have hsub : ((N - 1 : ℕ) : ℝ) = (⌊b * X⌋₊ : ℝ) + 1 := by
      dsimp only [N]
      have : ⌊b * X⌋₊ + 2 - 1 = ⌊b * X⌋₊ + 1 := by omega
      rw [this]
      push_cast
      rfl
    rw [hsub]
    nlinarith
  calc
    ‖∑ n ∈ Finset.Ico 1 N,
        Chebyshev.psiTwist χ (n : ℝ) * (B ((n : ℝ) / X) - B (((n + 1 : ℕ) : ℝ) / X))‖
      ≤ ∑ n ∈ Finset.Ico 1 N,
          ‖Chebyshev.psiTwist χ (n : ℝ) * (B ((n : ℝ) / X) - B (((n + 1 : ℕ) : ℝ) / X))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Ico 1 N,
          C_psi * (b₁ * X) ^ (β₀ + ε) * (M' / X) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        rw [norm_mul]
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Ico.mp hn).1
        have hpsi_n : ‖Chebyshev.psiTwist χ (n : ℝ)‖ ≤ C_psi * (b₁ * X) ^ (β₀ + ε) :=
          (hpsi (n : ℝ) hn1).trans
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) (hn_ub n hn) (by linarith)) hC_psi.le)
        exact mul_le_mul hpsi_n (norm_testFunction_apply_div_sub_le hM' hX_pos n)
          (norm_nonneg _) (by positivity)
    _ = ((Finset.Ico 1 N).card : ℝ) * (C_psi * (b₁ * X) ^ (β₀ + ε) * (M' / X)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (b₁ * X) * (C_psi * (b₁ * X) ^ (β₀ + ε) * ((M' + 1) / X)) := by
        refine mul_le_mul hcard_le ?_ (by positivity) (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact div_le_div_of_nonneg_right (by linarith) hX_pos.le
    _ = C_psi * (M' + 1) * (b₁ * b₁ ^ (β₀ + ε)) * X ^ (β₀ + ε) := by
        rw [Real.mul_rpow hb₁_pos.le hX_pos.le]
        field_simp [hX_pos.ne']
    _ = C_out * X ^ (β₀ + ε) := by
        dsimp only [C_out]
        have hb1 : b₁ * b₁ ^ (β₀ + ε) = b₁ ^ (β₀ + ε + 1) := by
          calc
            b₁ * b₁ ^ (β₀ + ε) = b₁ ^ (β₀ + ε) * b₁ ^ (1 : ℝ) := by rw [Real.rpow_one, mul_comm]
            _ = b₁ ^ (β₀ + ε + 1) := (Real.rpow_add hb₁_pos (β₀ + ε) 1).symm
        rw [hb1]

end Papers.arxiv_2205_04576
