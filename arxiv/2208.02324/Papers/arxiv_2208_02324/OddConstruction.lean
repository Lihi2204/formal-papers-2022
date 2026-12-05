module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Dunajski, "Maximising the number of
   regions when embedding a N-cycle graph", arXiv:2208.02324, https://arxiv.org/abs/2208.02324.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_02324.ChordGeometry
public import Papers.arxiv_2208_02324.IntersectionBounds

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Odd-Cycle Star-Polygon Optimal Construction

Constructs the star-polygon straight-line placement `oddStarPlacement N` for every odd `N ≥ 3`,
placing corner `i : Fin N` at angle `2π * ((i * ((N - 1) / 2)) % N) / N` on the unit circle,
proves in Lean under standard axioms that it defines a simple (triple-intersection-free)
straight-line cycle drawing in which every cycle edge is a splitter, establishes the exact
planarization counts, and proves `maxCycleRegions_odd` in both `ℕ` and `ℝ`.

## Main declarations

- Star-polygon placement and drawing validity:
  `oddStarPlacement`, `oddStarPlacement_def`, `oddStarPlacement_apply`,
  `oddStarPlacement_eq_exp_ofReal`, `norm_oddStarPlacement`, `oddStarPlacement_eq_exp_mul`,
  `injective_oddStarPlacement`, `isStraightLineCycleDrawing_oddStarPlacement`.
- General position (no triple crossings) via concentric inner-circle tangent normals:
  `isSimpleDrawing_oddStarPlacement`.
- Parity alternation and all-splitter theorem:
  `cross2D_exp_I_sub_one`, `lineEval_oddStarPlacement_pos_of_even`,
  `lineEval_oddStarPlacement_neg_of_odd`, `isSplitter_oddStarPlacement`.
- Exact counts and odd optimality:
  `ncard_intersectingEdgePairs_oddStarPlacement`,
  `ncard_subdivisionVertices_oddStarPlacement`,
  `ncard_subdivisionGraph_edgeSet_oddStarPlacement`,
  `enclosedRegionCount_oddStarPlacement`, `enclosedRegionCount_oddStarPlacement_eq_sub`,
  `enclosedRegionCount_oddStarPlacement_real`, `maxCycleRegions_odd`,
  `maxCycleRegions_odd_eq_sub`, `maxCycleRegions_odd_real`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2208.02324`):
- Subsection "$N$ is odd." (lines 85–106) and Theorem  (line 66):
  `oddStarPlacement`, `isSimpleDrawing_oddStarPlacement`, `isSplitter_oddStarPlacement`,
  `ncard_subdivisionVertices_oddStarPlacement`, `ncard_subdivisionGraph_edgeSet_oddStarPlacement`,
  `enclosedRegionCount_oddStarPlacement`, `maxCycleRegions_odd`, and `maxCycleRegions_odd_real`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_02324

open SimpleGraph Complex Function Set
open scoped unitInterval

/-! ### 1. Odd Star-Polygon Placement and Drawing Validity -/

section StarPlacement

/-- Star-polygon corner placement on the unit circle for `cycleGraph N`, mapping corner `i` to
`exp (2πi * ((i * ((N - 1) / 2)) % N) / N)`. -/
noncomputable def oddStarPlacement (N : ℕ) : Fin N → ℂ :=
  fun i ↦ Complex.exp
    (((i.val * ((N - 1) / 2) % N : ℕ) : ℂ) * (2 * (Real.pi : ℂ) / (N : ℂ)) * Complex.I)

/-- Definitional expansion of `oddStarPlacement`. -/
theorem oddStarPlacement_def (N : ℕ) :
    oddStarPlacement N = fun i ↦ Complex.exp
      (((i.val * ((N - 1) / 2) % N : ℕ) : ℂ) * (2 * (Real.pi : ℂ) / (N : ℂ)) * Complex.I) := by
  rfl

/-- Pointwise evaluation of `oddStarPlacement`. -/
@[grind =]
theorem oddStarPlacement_apply (N : ℕ) (i : Fin N) :
    oddStarPlacement N i = Complex.exp
      (((i.val * ((N - 1) / 2) % N : ℕ) : ℂ) * (2 * (Real.pi : ℂ) / (N : ℂ)) * Complex.I) := by
  rfl

/-- Expression of `oddStarPlacement N i` with a real angle cast to `ℂ`. -/
theorem oddStarPlacement_eq_exp_ofReal (N : ℕ) (i : Fin N) :
    oddStarPlacement N i = Complex.exp
      (((((i.val * ((N - 1) / 2) % N : ℕ) : ℝ) * (2 * Real.pi / N) : ℝ) : ℂ) * Complex.I) := by
  rw [oddStarPlacement_apply]
  push_cast
  rfl

/-- Every corner of `oddStarPlacement` lies on the unit circle `S¹ ⊆ ℂ`. -/
@[simp]
theorem norm_oddStarPlacement (N : ℕ) (i : Fin N) : ‖oddStarPlacement N i‖ = 1 := by
  rw [oddStarPlacement_eq_exp_ofReal]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma exp_nat_mul_two_pi_div_eq_mod {N : ℕ} (hN : 0 < N) (m : ℕ) :
    Complex.exp ((((m % N : ℕ) : ℝ) * (2 * Real.pi / N) : ℝ) * Complex.I) =
      Complex.exp (((m : ℝ) * (2 * Real.pi / N) : ℝ) * Complex.I) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hdiv : (m : ℕ) = (m / N) * N + m % N := (Nat.div_add_mod' m N).symm
  have hm_cast : (m : ℂ) = ((m / N : ℕ) : ℂ) * (N : ℂ) + ((m % N : ℕ) : ℂ) := by
    exact_mod_cast hdiv
  have harg : (((m : ℝ) * (2 * Real.pi / N) : ℝ) : ℂ) * Complex.I =
      ((((m % N : ℕ) : ℝ) * (2 * Real.pi / N) : ℝ) : ℂ) * Complex.I +
        ((m / N : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    rw [hm_cast]
    field_simp [hN0]
    ring
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- Unreduced angular formula for `oddStarPlacement N i` whenever `0 < N`. -/
theorem oddStarPlacement_eq_exp_mul {N : ℕ} (hN : 0 < N) (i : Fin N) :
    oddStarPlacement N i =
      Complex.exp ((((i.val * ((N - 1) / 2) : ℕ) : ℝ) * (2 * Real.pi / N) : ℝ) * Complex.I) := by
  rw [oddStarPlacement_eq_exp_ofReal, exp_nat_mul_two_pi_div_eq_mod hN]

private lemma odd_three_le_spec {N : ℕ} (hOdd : Odd N) (hN : 3 ≤ N) :
    N = 2 * ((N - 1) / 2) + 1 ∧ 1 ≤ (N - 1) / 2 := by
  obtain ⟨k, rfl⟩ := hOdd
  omega

private lemma mul_half_pred_mod_injective {N : ℕ} (hOdd : Odd N) (hN : 3 ≤ N)
    {i j : ℕ} (hi : i < N) (hj : j < N)
    (heq : i * ((N - 1) / 2) % N = j * ((N - 1) / 2) % N) : i = j := by
  obtain ⟨hNk, _⟩ := odd_three_le_spec hOdd hN
  set k := (N - 1) / 2
  have haux : ∀ a b : ℕ, a ≤ b → b < N → a * k % N = b * k % N → a = b := by
    intro a b hab hb hmod
    set t := b - a
    have hqle : a * k / N ≤ b * k / N := Nat.div_le_div_right (Nat.mul_le_mul_right k hab)
    have h1 : a * k = (a * k / N) * N + a * k % N := (Nat.div_add_mod' (a * k) N).symm
    have h2 : b * k = (b * k / N) * N + b * k % N := (Nat.div_add_mod' (b * k) N).symm
    have hsub : b * k - a * k = (b * k / N - a * k / N) * N := by
      calc b * k - a * k
          = ((b * k / N) * N + b * k % N) - ((a * k / N) * N + a * k % N) := by
              rw [← h1, ← h2]
        _ = (b * k / N) * N - (a * k / N) * N := by rw [hmod]; omega
        _ = (b * k / N - a * k / N) * N := (Nat.sub_mul _ _ _).symm
    rw [← Nat.sub_mul] at hsub
    set q : ℕ := b * k / N - a * k / N
    have hmul : (t : ℤ) * (k : ℤ) = (q : ℤ) * (N : ℤ) := by
      exact_mod_cast hsub
    have h2k : (N : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hNk
    set m : ℤ := (t : ℤ) - 2 * (q : ℤ)
    have hdiv : m * (N : ℤ) = (t : ℤ) := by
      calc m * (N : ℤ) = (t : ℤ) * (2 * (k : ℤ) + 1) - 2 * ((q : ℤ) * (N : ℤ)) := by
            dsimp only [m]; rw [h2k]; ring
        _ = (t : ℤ) := by rw [← hmul]; ring
    have ht0 : t = 0 := by
      rcases le_or_gt m 0 with hm | hm
      · have : (t : ℤ) ≤ 0 := by nlinarith
        omega
      · have : (N : ℤ) ≤ (t : ℤ) := by nlinarith
        omega
    omega
  rcases le_total i j with hij | hij
  · exact haux i j hij hj heq
  · exact (haux j i hij hi heq.symm).symm

/-- For odd `N ≥ 3`, `oddStarPlacement N` is injective on `Fin N`. -/
theorem injective_oddStarPlacement {N : ℕ} (hOdd : Odd N) (hN : 3 ≤ N) :
    Injective (oddStarPlacement N) := by
  intro i j hij
  rw [oddStarPlacement_eq_exp_ofReal, oddStarPlacement_eq_exp_ofReal,
    Complex.exp_eq_exp_iff_exists_int] at hij
  obtain ⟨n, hn⟩ := hij
  have him := congrArg Complex.im hn
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, Complex.add_im, Complex.intCast_re,
    Complex.intCast_im, zero_mul, Complex.re_ofNat, Complex.im_ofNat] at him
  set a := i.val * ((N - 1) / 2) % N
  set b := j.val * ((N - 1) / 2) % N
  have ha : a < N := Nat.mod_lt _ (by omega)
  have hb : b < N := Nat.mod_lt _ (by omega)
  have hpi : (0 : ℝ) < 2 * Real.pi / N :=
    div_pos Real.two_pi_pos (by exact_mod_cast (by omega : 0 < N))
  have hsub : ((a : ℝ) - (b : ℝ)) * (2 * Real.pi / N) =
      ((n : ℝ) * (N : ℝ)) * (2 * Real.pi / N) := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc ((a : ℝ) - (b : ℝ)) * (2 * Real.pi / N)
        = (a : ℝ) * (2 * Real.pi / N) - (b : ℝ) * (2 * Real.pi / N) := by ring
      _ = (n : ℝ) * (2 * Real.pi) := by linarith
      _ = ((n : ℝ) * (N : ℝ)) * (2 * Real.pi / N) := by field_simp [hN0]
  have hab_int : (a : ℤ) - (b : ℤ) = n * (N : ℤ) := by
    exact_mod_cast mul_right_cancel₀ hpi.ne' hsub
  have hn0 : n = 0 := by
    have ha_int : (a : ℤ) < N := by exact_mod_cast ha
    have hb_int : (b : ℤ) < N := by exact_mod_cast hb
    rcases lt_trichotomy n 0 with hn_lt | rfl | hn_gt
    · have : n ≤ -1 := by omega
      nlinarith
    · rfl
    · have : 1 ≤ n := by omega
      nlinarith
  have hab_eq : a = b := by rw [hn0, zero_mul] at hab_int; omega
  exact Fin.ext (mul_half_pred_mod_injective hOdd hN i.isLt j.isLt hab_eq)

/-- For odd `N ≥ 3`, `oddStarPlacement N` defines a valid straight-line cycle drawing. -/
theorem isStraightLineCycleDrawing_oddStarPlacement {N : ℕ} (hOdd : Odd N) (hN : 3 ≤ N) :
    IsStraightLineCycleDrawing N (oddStarPlacement N) :=
  isStraightLineCycleDrawing_of_norm_eq_one hN (injective_oddStarPlacement hOdd hN)
    (norm_oddStarPlacement N)

end StarPlacement

/-! ### 2. Concentric Inner-Circle Tangency and Absence of Triple Crossings -/

section SimpleOddDrawing

private lemma exists_edge_eq_mk_add_one {N : ℕ} [NeZero N] {u v : Fin N}
    (h : (cycleGraph N).Adj u v) : ∃ i : Fin N, s(u, v) = s(i, i + 1) := by
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with rfl | rfl
  · exact ⟨u, rfl⟩
  · exact ⟨v, Sym2.eq_swap⟩

private lemma cross2D_I_mul_eq_neg_re_mul_conj (z u : ℂ) :
    cross2D (Complex.I * z) u = -(z * starRingEnd ℂ u).re := by
  rw [cross2D_def]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
  ring

private lemma eq_or_eq_of_unit_re_mul_conj_eq {z : ℂ} {r : ℝ} (hr : 0 < r)
    {m₁ m₂ m₃ : ℂ} (hn₁ : ‖m₁‖ = 1) (hn₂ : ‖m₂‖ = 1) (hn₃ : ‖m₃‖ = 1)
    (he₁ : (z * starRingEnd ℂ m₁).re = r) (he₂ : (z * starRingEnd ℂ m₂).re = r)
    (he₃ : (z * starRingEnd ℂ m₃).re = r) :
    m₁ = m₂ ∨ m₁ = m₃ ∨ m₂ = m₃ := by
  by_cases h12 : m₁ = m₂
  · exact Or.inl h12
  · have hz0 : z ≠ 0 := by intro hz; rw [hz, zero_mul, Complex.zero_re] at he₁; linarith
    have hIz0 : Complex.I * z ≠ 0 := mul_ne_zero Complex.I_ne_zero hz0
    have hc2 : cross2D (Complex.I * z) (m₂ - m₁) = 0 := by
      rw [cross2D_I_mul_eq_neg_re_mul_conj, map_sub, mul_sub, Complex.sub_re, he₂, he₁,
        sub_self, neg_zero]
    have hc3 : cross2D (Complex.I * z) (m₃ - m₁) = 0 := by
      rw [cross2D_I_mul_eq_neg_re_mul_conj, map_sub, mul_sub, Complex.sub_re, he₃, he₁,
        sub_self, neg_zero]
    obtain ⟨t₂, ht₂⟩ := (cross2D_eq_zero_iff_exists_smul hIz0).mp hc2
    obtain ⟨t₃, ht₃⟩ := (cross2D_eq_zero_iff_exists_smul hIz0).mp hc3
    have ht₂0 : t₂ ≠ 0 := fun h0 ↦ by rw [h0, zero_smul, sub_eq_zero] at ht₂; exact h12 ht₂.symm
    let s : ℝ := t₃ / t₂
    have hm₃_eq : (1 - s) • m₁ + s • m₂ = m₃ := by
      have hdiff : s • (m₂ - m₁) = m₃ - m₁ := by
        rw [ht₂, ht₃, smul_smul, div_mul_cancel₀ _ ht₂0]
      calc (1 - s) • m₁ + s • m₂ = m₁ + s • (m₂ - m₁) := by module
        _ = m₁ + (m₃ - m₁) := by rw [hdiff]
        _ = m₃ := add_sub_cancel _ _
    have hsq : ‖(1 - s) • m₁ + s • m₂‖ ^ 2 =
        (1 - s) * ‖m₁‖ ^ 2 + s * ‖m₂‖ ^ 2 - s * (1 - s) * ‖m₁ - m₂‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hm₃_eq, hn₁, hn₂, hn₃] at hsq
    have hdiff_sq : ‖m₁ - m₂‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h12))
    have hmul0 : s * (1 - s) * ‖m₁ - m₂‖ ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right hdiff_sq) with hs0 | hs1
    · right; left; rw [hs0, sub_zero, one_smul, zero_smul, add_zero] at hm₃_eq; exact hm₃_eq
    · right; right; have hs : s = 1 := by linarith
      rw [hs, sub_self, zero_smul, one_smul, zero_add] at hm₃_eq; exact hm₃_eq

private noncomputable def starMidNormal (N : ℕ) (i : Fin N) : ℂ :=
  Complex.exp (((((i.val * ((N - 1) / 2) : ℕ) : ℝ) * (2 * Real.pi / N) +
    Real.pi * (((N - 1) / 2 : ℕ) : ℝ) / N : ℝ) : ℂ) * Complex.I)

private lemma starMidNormal_eq (N : ℕ) (hN : 0 < N) (i : Fin N) :
    starMidNormal N i =
      Complex.exp (((Real.pi * (((N - 1) / 2 : ℕ) : ℝ) / N : ℝ) : ℂ) * Complex.I) *
        oddStarPlacement N i := by
  rw [starMidNormal, oddStarPlacement_eq_exp_mul hN, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma starMidNormal_re_of_mem_edgeSegment {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (i : Fin N) {z : ℂ} (hz : z ∈ edgeSegment (oddStarPlacement N) s(i, i + 1)) :
    (z * starRingEnd ℂ (starMidNormal N i)).re =
      Real.cos (Real.pi * (((N - 1) / 2 : ℕ) : ℝ) / N) := by
  have hN0 : 0 < N := by omega
  have hconj : starRingEnd ℂ (starMidNormal N i) =
      Complex.exp (((-(((i.val * ((N - 1) / 2) : ℕ) : ℝ) * (2 * Real.pi / N) +
        Real.pi * (((N - 1) / 2 : ℕ) : ℝ) / N) : ℝ) : ℂ) * Complex.I) := by
    rw [starMidNormal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    push_cast
    ring
  have hleft : (oddStarPlacement N i * starRingEnd ℂ (starMidNormal N i)).re =
      Real.cos (Real.pi * (((N - 1) / 2 : ℕ) : ℝ) / N) := by
    rw [oddStarPlacement_eq_exp_mul hN0, hconj, ← Complex.exp_add]
    have harg : ((((i.val * ((N - 1) / 2) : ℕ) : ℝ) * (2 * Real.pi / N) : ℝ) : ℂ) * Complex.I +
        (((-(((i.val * ((N - 1) / 2) : ℕ) : ℝ) * (2 * Real.pi / N) +
          Real.pi * (((N - 1) / 2 : ℕ) : ℝ) / N) : ℝ) : ℂ) * Complex.I) =
        ((-(Real.pi * (((N - 1) / 2 : ℕ) : ℝ) / N) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hright : (oddStarPlacement N (i + 1) * starRingEnd ℂ (starMidNormal N i)).re =
      Real.cos (Real.pi * (((N - 1) / 2 : ℕ) : ℝ) / N) := by
    have hsucc : oddStarPlacement N (i + 1) =
        Complex.exp (((((i.val * ((N - 1) / 2) + (N - 1) / 2 : ℕ) : ℝ) *
          (2 * Real.pi / N) : ℝ) : ℂ) * Complex.I) := by
      rw [oddStarPlacement_eq_exp_ofReal]
      have hmod : (i + 1).val * ((N - 1) / 2) % N =
          (i.val * ((N - 1) / 2) + (N - 1) / 2) % N := by
        rw [Fin.val_add, Fin.val_one_of_two_le (by omega), Nat.mod_mul_mod, add_mul, one_mul]
      rw [hmod]
      exact exp_nat_mul_two_pi_div_eq_mod hN0 (i.val * ((N - 1) / 2) + (N - 1) / 2)
    rw [hsucc, hconj, ← Complex.exp_add]
    have harg : ((((i.val * ((N - 1) / 2) + (N - 1) / 2 : ℕ) : ℝ) *
          (2 * Real.pi / N) : ℝ) : ℂ) * Complex.I +
        (((-(((i.val * ((N - 1) / 2) : ℕ) : ℝ) * (2 * Real.pi / N) +
          Real.pi * (((N - 1) / 2 : ℕ) : ℝ) / N) : ℝ) : ℂ) * Complex.I) =
        ((Real.pi * (((N - 1) / 2 : ℕ) : ℝ) / N : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  rw [edgeSegment_mk, segment_eq_image_lineMap] at hz
  obtain ⟨t, _, rfl⟩ := hz
  rw [AffineMap.lineMap_apply_module, Complex.real_smul, Complex.real_smul, add_mul, mul_assoc,
    mul_assoc, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hleft, hright]
  ring

/-- For odd `N ≥ 3`, `oddStarPlacement N` gives a simple (triple-intersection-free) straight-line
drawing of `cycleGraph N`. -/
theorem isSimpleDrawing_oddStarPlacement {N : ℕ} (hOdd : Odd N) (hN : 3 ≤ N) :
    (cycleGraph N).IsSimpleDrawing (oddStarPlacement N) (straightLineArc (oddStarPlacement N)) := by
  have : NeZero N := ⟨by omega⟩
  have hD := isStraightLineCycleDrawing_oddStarPlacement hOdd hN
  rw [isSimpleDrawing_iff]
  refine ⟨hD.isGoodDrawing, ?_, ?_⟩
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne
    have hsub : (straightLineArc (oddStarPlacement N) h₁ '' Ioo (0 : I) 1) ∩
        (straightLineArc (oddStarPlacement N) h₂ '' Ioo (0 : I) 1) ⊆
        edgeSegment (oddStarPlacement N) s(u₁, v₁) ∩
          edgeSegment (oddStarPlacement N) s(u₂, v₂) := by
      rw [straightLineArc_image_Ioo, straightLineArc_image_Ioo, edgeSegment_mk, edgeSegment_mk]
      exact Set.inter_subset_inter (openSegment_subset_segment ℝ _ _)
        (openSegment_subset_segment ℝ _ _)
    exact (hD.subsingleton_inter_edgeSegment h₁ h₂ hne).finite.subset hsub
  · intro u₁ v₁ u₂ v₂ u₃ v₃ h₁ h₂ h₃ h12 h13 h23
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨⟨hz₁, hz₂⟩, hz₃⟩
    obtain ⟨i₁, hi₁⟩ := exists_edge_eq_mk_add_one h₁
    obtain ⟨i₂, hi₂⟩ := exists_edge_eq_mk_add_one h₂
    obtain ⟨i₃, hi₃⟩ := exists_edge_eq_mk_add_one h₃
    have hz_seg : ∀ {u v : Fin N} {i : Fin N} (h : (cycleGraph N).Adj u v),
        s(u, v) = s(i, i + 1) → z ∈ straightLineArc (oddStarPlacement N) h '' Ioo (0 : I) 1 →
        z ∈ edgeSegment (oddStarPlacement N) s(i, i + 1) := by
      intro u v i _ heq hz
      rw [← heq, edgeSegment_mk]
      rw [straightLineArc_image_Ioo] at hz
      exact openSegment_subset_segment ℝ _ _ hz
    have he₁ := starMidNormal_re_of_mem_edgeSegment hN i₁ (hz_seg h₁ hi₁ hz₁)
    have he₂ := starMidNormal_re_of_mem_edgeSegment hN i₂ (hz_seg h₂ hi₂ hz₂)
    have he₃ := starMidNormal_re_of_mem_edgeSegment hN i₃ (hz_seg h₃ hi₃ hz₃)
    obtain ⟨hNk, hk1⟩ := odd_three_le_spec hOdd hN
    set k := (N - 1) / 2
    have hcos_pos : 0 < Real.cos (Real.pi * (k : ℝ) / N) := by
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
        linarith [div_pos (mul_pos Real.pi_pos hk_pos) hN_pos, Real.pi_div_two_pos]
      · rw [div_lt_div_iff₀ (by exact_mod_cast (by omega : 0 < N)) two_pos]
        have hlt : (2 * k : ℝ) < N := by exact_mod_cast (by omega : 2 * k < N)
        nlinarith [Real.pi_pos]
    have hm := eq_or_eq_of_unit_re_mul_conj_eq hcos_pos
      (Complex.norm_exp_ofReal_mul_I _) (Complex.norm_exp_ofReal_mul_I _)
      (Complex.norm_exp_ofReal_mul_I _) he₁ he₂ he₃
    have hminj : Injective (starMidNormal N) := by
      intro a b hab
      rw [starMidNormal_eq N (by omega), starMidNormal_eq N (by omega)] at hab
      exact injective_oddStarPlacement hOdd hN (mul_left_cancel₀ (Complex.exp_ne_zero _) hab)
    rcases hm with h | h | h
    · exact h12 (hi₁.trans ((congrArg (fun t ↦ s(t, t + 1)) (hminj h)).trans hi₂.symm))
    · exact h13 (hi₁.trans ((congrArg (fun t ↦ s(t, t + 1)) (hminj h)).trans hi₃.symm))
    · exact h23 (hi₂.trans ((congrArg (fun t ↦ s(t, t + 1)) (hminj h)).trans hi₃.symm))

end SimpleOddDrawing

/-! ### 3. Parity Alternation and All-Splitter Property -/

section OddSplitters

private lemma sin_sub_add_sin_sub_sin (a b : ℝ) :
    Real.sin (2 * b - 2 * a) + Real.sin (2 * a) - Real.sin (2 * b) =
      4 * Real.sin a * Real.sin b * Real.sin (b - a) := by
  have h2ba : 2 * b - 2 * a = 2 * (b - a) := by ring
  rw [h2ba, Real.sin_two_mul, Real.sin_two_mul, Real.sin_two_mul,
    Real.sin_sub b a, Real.cos_sub b a]
  linear_combination 2 * Real.sin b * Real.cos b * Real.sin_sq_add_cos_sq a -
    2 * Real.sin a * Real.cos a * Real.sin_sq_add_cos_sq b

/-- Exact trigonometric formula for `cross2D (exp (δ * I) - 1) (exp (θ * I) - 1)`. -/
theorem cross2D_exp_I_sub_one (δ θ : ℝ) :
    cross2D (Complex.exp ((δ : ℂ) * Complex.I) - 1) (Complex.exp ((θ : ℂ) * Complex.I) - 1) =
      4 * Real.sin (δ / 2) * Real.sin (θ / 2) * Real.sin ((θ - δ) / 2) := by
  have h1 : (1 : ℂ) = Complex.exp (((0 : ℝ) : ℂ) * Complex.I) := by simp
  conv_lhs =>
    rw [h1, cross2D_sub_left, cross2D_sub_right, cross2D_sub_right, cross2D_exp_I,
      cross2D_exp_I, cross2D_exp_I, cross2D_exp_I]
  have hsimp : Real.sin (θ - δ) - Real.sin (0 - δ) - (Real.sin (θ - 0) - Real.sin (0 - 0)) =
      Real.sin (2 * (θ / 2) - 2 * (δ / 2)) + Real.sin (2 * (δ / 2)) - Real.sin (2 * (θ / 2)) := by
    simp only [zero_sub, sub_zero, Real.sin_neg, Real.sin_zero]
    ring_nf
  rw [hsimp, sin_sub_add_sin_sub_sin]
  ring_nf

private lemma sin_nat_mul_pi_add (m : ℕ) (x : ℝ) :
    Real.sin ((m : ℝ) * Real.pi + x) = (-1 : ℝ) ^ m * Real.sin x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_right_comm, Real.sin_add_pi, ih, pow_succ]
    ring

private lemma sin_nat_mul_pi_sub (m : ℕ) (x : ℝ) :
    Real.sin ((m : ℝ) * Real.pi - x) = -((-1 : ℝ) ^ m) * Real.sin x := by
  rw [sub_eq_add_neg, sin_nat_mul_pi_add, Real.sin_neg]
  ring

private lemma sin_nat_mul_pi_div_pos {a N : ℕ} (ha0 : 0 < a) (haN : a < N) :
    0 < Real.sin ((a : ℝ) * Real.pi / N) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ hN_pos]
  have halt : (a : ℝ) < N := by exact_mod_cast haN
  nlinarith [Real.pi_pos]

private lemma lineEval_oddStarPlacement_formula {N : ℕ} [NeZero N] (hN : 2 ≤ N) (i : Fin N)
    {d : ℕ} (hd : d < N) :
    lineEval (oddStarPlacement N i) (oddStarPlacement N (i + 1))
        (oddStarPlacement N (i + ⟨d, hd⟩)) =
      4 * Real.sin ((((N - 1) / 2 : ℕ) : ℝ) * Real.pi / N) *
        Real.sin ((d : ℝ) * (((N - 1) / 2 : ℕ) : ℝ) * Real.pi / N) *
        Real.sin (((d : ℝ) - 1) * (((N - 1) / 2 : ℕ) : ℝ) * Real.pi / N) := by
  have hN0 : 0 < N := by omega
  let u := Complex.exp ((((i.val * ((N - 1) / 2) : ℕ) : ℝ) * (2 * Real.pi / N) : ℝ) * Complex.I)
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hi0 : oddStarPlacement N i = u * 1 := by rw [oddStarPlacement_eq_exp_mul hN0, mul_one]
  have hi1 : oddStarPlacement N (i + 1) =
      u * Complex.exp (((((N - 1) / 2 : ℕ) : ℝ) * (2 * Real.pi / N) : ℝ) * Complex.I) := by
    rw [oddStarPlacement_eq_exp_ofReal]
    have hmod : (i + 1).val * ((N - 1) / 2) % N =
        (i.val * ((N - 1) / 2) + (N - 1) / 2) % N := by
      rw [Fin.val_add, Fin.val_one_of_two_le hN, Nat.mod_mul_mod, add_mul, one_mul]
    rw [hmod, exp_nat_mul_two_pi_div_eq_mod hN0, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hid : oddStarPlacement N (i + ⟨d, hd⟩) =
      u * Complex.exp ((((d : ℝ) * (((N - 1) / 2 : ℕ) : ℝ)) *
        (2 * Real.pi / N) : ℝ) * Complex.I) := by
    rw [oddStarPlacement_eq_exp_ofReal]
    have hmod : (i + ⟨d, hd⟩).val * ((N - 1) / 2) % N =
        (i.val * ((N - 1) / 2) + d * ((N - 1) / 2)) % N := by
      rw [Fin.val_add, Nat.mod_mul_mod, add_mul]
    rw [hmod, exp_nat_mul_two_pi_div_eq_mod hN0, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [lineEval_def, hi0, hi1, hid, ← mul_sub, ← mul_sub,
    cross2D_unit_mul _ _ _ hu_norm, cross2D_exp_I_sub_one]
  have h1 : (((N - 1) / 2 : ℕ) : ℝ) * (2 * Real.pi / N) / 2 =
      (((N - 1) / 2 : ℕ) : ℝ) * Real.pi / N := by ring
  have h2 : (d : ℝ) * (((N - 1) / 2 : ℕ) : ℝ) * (2 * Real.pi / N) / 2 =
      (d : ℝ) * (((N - 1) / 2 : ℕ) : ℝ) * Real.pi / N := by ring
  have h3 : ((d : ℝ) * (((N - 1) / 2 : ℕ) : ℝ) * (2 * Real.pi / N) -
      (((N - 1) / 2 : ℕ) : ℝ) * (2 * Real.pi / N)) / 2 =
      ((d : ℝ) - 1) * (((N - 1) / 2 : ℕ) : ℝ) * Real.pi / N := by ring
  rw [h1, h2, h3]

/-- For even cyclic offset `2 ≤ d ≤ N - 1`, the corner `i + d` lies strictly on the positive
half-plane side of chord `s(i, i + 1)`. -/
theorem lineEval_oddStarPlacement_pos_of_even {N : ℕ} [NeZero N] (hOdd : Odd N) (hN : 3 ≤ N)
    (i : Fin N) {d : ℕ} (hd2 : 2 ≤ d) (hdN : d < N) (hdEven : Even d) :
    0 < lineEval (oddStarPlacement N i) (oddStarPlacement N (i + 1))
      (oddStarPlacement N (i + ⟨d, hdN⟩)) := by
  obtain ⟨hNk, hk1⟩ := odd_three_le_spec hOdd hN
  set k := (N - 1) / 2
  obtain ⟨m, rfl⟩ := hdEven
  have hm1 : 1 ≤ m := by omega
  have hmk : m ≤ k := by omega
  have hk_cast : (k : ℝ) = ((N : ℝ) - 1) / 2 := by
    have : (2 * k + 1 : ℝ) = (N : ℝ) := by exact_mod_cast hNk.symm
    linarith
  rw [lineEval_oddStarPlacement_formula (by omega) i hdN]
  have hb_eq : ((m + m : ℕ) : ℝ) * (k : ℝ) * Real.pi / N =
      (m : ℝ) * Real.pi - (m : ℝ) * Real.pi / N := by
    push_cast; rw [hk_cast]; field_simp; ring
  have hc_eq : (((m + m : ℕ) : ℝ) - 1) * (k : ℝ) * Real.pi / N =
      (m : ℝ) * Real.pi - (Real.pi / 2 + ((2 * m - 1 : ℕ) : ℝ) * Real.pi / (2 * N)) := by
    have h2m1 : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; rfl
    push_cast; rw [hk_cast, h2m1]; field_simp; ring
  rw [hb_eq, hc_eq, sin_nat_mul_pi_sub, sin_nat_mul_pi_sub]
  have hpow : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hprod : 4 * Real.sin ((k : ℝ) * Real.pi / N) *
      (-((-1 : ℝ) ^ m) * Real.sin ((m : ℝ) * Real.pi / N)) *
      (-((-1 : ℝ) ^ m) * Real.sin (Real.pi / 2 + ((2 * m - 1 : ℕ) : ℝ) * Real.pi / (2 * N))) =
      4 * Real.sin ((k : ℝ) * Real.pi / N) * Real.sin ((m : ℝ) * Real.pi / N) *
        Real.sin (Real.pi / 2 + ((2 * m - 1 : ℕ) : ℝ) * Real.pi / (2 * N)) := by
    linear_combination 4 * Real.sin ((k : ℝ) * Real.pi / N) * Real.sin ((m : ℝ) * Real.pi / N) *
      Real.sin (Real.pi / 2 + ((2 * m - 1 : ℕ) : ℝ) * Real.pi / (2 * N)) * hpow
  rw [hprod]
  have hs1 := sin_nat_mul_pi_div_pos hk1 (by omega : k < N)
  have hs2 := sin_nat_mul_pi_div_pos hm1 (by omega : m < N)
  have hs3 : 0 < Real.sin (Real.pi / 2 + ((2 * m - 1 : ℕ) : ℝ) * Real.pi / (2 * N)) := by
    have hlt : ((2 * m - 1 : ℕ) : ℝ) < N := by exact_mod_cast (by omega : 2 * m - 1 < N)
    have hdiv : ((2 * m - 1 : ℕ) : ℝ) * Real.pi / (2 * N) < Real.pi / 2 := by
      rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [Real.pi_pos]
    have hnonneg : (0 : ℝ) ≤ ((2 * m - 1 : ℕ) : ℝ) * Real.pi / (2 * N) := by positivity
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_div_two_pos]) (by linarith)
  positivity

/-- For odd cyclic offset `3 ≤ d ≤ N - 2`, the corner `i + d` lies strictly on the negative
half-plane side of chord `s(i, i + 1)`. -/
theorem lineEval_oddStarPlacement_neg_of_odd {N : ℕ} [NeZero N] (hOdd : Odd N) (hN : 3 ≤ N)
    (i : Fin N) {d : ℕ} (hd3 : 3 ≤ d) (hdN2 : d ≤ N - 2) (hdOdd : Odd d) :
    lineEval (oddStarPlacement N i) (oddStarPlacement N (i + 1))
      (oddStarPlacement N (i + ⟨d, by omega⟩)) < 0 := by
  obtain ⟨hNk, hk1⟩ := odd_three_le_spec hOdd hN
  set k := (N - 1) / 2
  obtain ⟨m, rfl⟩ := hdOdd
  have hm1 : 1 ≤ m := by omega
  have hmk : m ≤ k - 1 := by omega
  have hk_cast : (k : ℝ) = ((N : ℝ) - 1) / 2 := by
    have : (2 * k + 1 : ℝ) = (N : ℝ) := by exact_mod_cast hNk.symm
    linarith
  rw [lineEval_oddStarPlacement_formula (by omega) i (by omega)]
  have hb_eq : ((2 * m + 1 : ℕ) : ℝ) * (k : ℝ) * Real.pi / N =
      (m : ℝ) * Real.pi + (Real.pi / 2 - ((2 * m + 1 : ℕ) : ℝ) * Real.pi / (2 * N)) := by
    push_cast; rw [hk_cast]; field_simp; ring
  have hc_eq : (((2 * m + 1 : ℕ) : ℝ) - 1) * (k : ℝ) * Real.pi / N =
      (m : ℝ) * Real.pi - (m : ℝ) * Real.pi / N := by
    push_cast; rw [hk_cast]; field_simp; ring
  rw [hb_eq, hc_eq, sin_nat_mul_pi_add, sin_nat_mul_pi_sub]
  have hpow : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hprod : 4 * Real.sin ((k : ℝ) * Real.pi / N) *
      ((-1 : ℝ) ^ m * Real.sin (Real.pi / 2 - ((2 * m + 1 : ℕ) : ℝ) * Real.pi / (2 * N))) *
      (-((-1 : ℝ) ^ m) * Real.sin ((m : ℝ) * Real.pi / N)) =
      -(4 * Real.sin ((k : ℝ) * Real.pi / N) *
        Real.sin (Real.pi / 2 - ((2 * m + 1 : ℕ) : ℝ) * Real.pi / (2 * N)) *
        Real.sin ((m : ℝ) * Real.pi / N)) := by
    linear_combination -4 * Real.sin ((k : ℝ) * Real.pi / N) *
      Real.sin (Real.pi / 2 - ((2 * m + 1 : ℕ) : ℝ) * Real.pi / (2 * N)) *
      Real.sin ((m : ℝ) * Real.pi / N) * hpow
  rw [hprod]
  have hs1 := sin_nat_mul_pi_div_pos hk1 (by omega : k < N)
  have hs3 := sin_nat_mul_pi_div_pos hm1 (by omega : m < N)
  have hs2 : 0 < Real.sin (Real.pi / 2 - ((2 * m + 1 : ℕ) : ℝ) * Real.pi / (2 * N)) := by
    have hlt : ((2 * m + 1 : ℕ) : ℝ) < N := by exact_mod_cast (by omega : 2 * m + 1 < N)
    have hdiv : ((2 * m + 1 : ℕ) : ℝ) * Real.pi / (2 * N) < Real.pi / 2 := by
      rw [div_lt_div_iff₀ (by positivity) two_pos]; nlinarith [Real.pi_pos]
    have hnonneg : (0 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) * Real.pi / (2 * N) := by positivity
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hpos : 0 < 4 * Real.sin ((k : ℝ) * Real.pi / N) *
      Real.sin (Real.pi / 2 - ((2 * m + 1 : ℕ) : ℝ) * Real.pi / (2 * N)) *
      Real.sin ((m : ℝ) * Real.pi / N) := by positivity
  linarith

private lemma lineEval_mul_neg_of_disjoint_edges {N : ℕ} [NeZero N] (hOdd : Odd N) (hN : 3 ≤ N)
    {i j : Fin N} (hdisj : ∀ w : Fin N, ¬ (w ∈ s(i, i + 1) ∧ w ∈ s(j, j + 1))) :
    lineEval (oddStarPlacement N i) (oddStarPlacement N (i + 1)) (oddStarPlacement N j) *
      lineEval (oddStarPlacement N i) (oddStarPlacement N (i + 1))
        (oddStarPlacement N (j + 1)) < 0 := by
  set d := (j - i).val
  have hd_lt : d < N := (j - i).isLt
  have hji_eq : (⟨d, hd_lt⟩ : Fin N) = j - i := Fin.eta (j - i) hd_lt
  have hj_eq : j = i + ⟨d, hd_lt⟩ := by rw [hji_eq, add_sub_cancel]
  have hd0 : d ≠ 0 := fun h0 ↦ by
    have hij : j = i := sub_eq_zero.mp (Fin.ext h0)
    exact hdisj i ⟨Sym2.mem_mk_left _ _, hij ▸ Sym2.mem_mk_left _ _⟩
  have hd1 : d ≠ 1 := fun h1 ↦ by
    have hji : j - i = 1 := Fin.ext (h1.trans (Fin.val_one_of_two_le (by omega)).symm)
    have hj : j = i + 1 := eq_add_of_sub_eq' hji
    exact hdisj j ⟨hj ▸ Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
  have hdN1 : d ≠ N - 1 := fun hN1 ↦ by
    have hsum : (j - i) + 1 = 0 := by
      apply Fin.ext
      rw [Fin.val_add, show (j - i).val = d from rfl, Fin.val_one_of_two_le (by omega), hN1,
        show N - 1 + 1 = N by omega, Nat.mod_self, Fin.val_zero]
    have hj1 : j + 1 = i := by
      calc j + 1 = i + ((j - i) + 1) := by abel
        _ = i + 0 := by rw [hsum]
        _ = i := add_zero i
    exact hdisj i ⟨Sym2.mem_mk_left _ _, hj1 ▸ Sym2.mem_mk_right _ _⟩
  have hd2 : 2 ≤ d := by omega
  have hdN2 : d ≤ N - 2 := by omega
  have hj1_eq : j + 1 = i + ⟨d + 1, by omega⟩ := by
    have hsucc : (⟨d + 1, by omega⟩ : Fin N) = ⟨d, hd_lt⟩ + 1 := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one_of_two_le (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hsucc, ← add_assoc, ← hj_eq]
  rcases Nat.even_or_odd d with hdEven | hdOdd
  · have hN_odd : Odd (N - 2) := by obtain ⟨k, rfl⟩ := hOdd; refine ⟨k - 1, by omega⟩
    have hdN3 : d ≤ N - 3 := by
      by_contra hlt
      have hd_eq : d = N - 2 := by omega
      rw [hd_eq] at hdEven
      exact (Nat.not_even_iff_odd.mpr hN_odd) hdEven
    have hpos : 0 < lineEval (oddStarPlacement N i) (oddStarPlacement N (i + 1))
        (oddStarPlacement N j) := by
      rw [hj_eq]; exact lineEval_oddStarPlacement_pos_of_even hOdd hN i hd2 hd_lt hdEven
    have hneg : lineEval (oddStarPlacement N i) (oddStarPlacement N (i + 1))
        (oddStarPlacement N (j + 1)) < 0 := by
      rw [hj1_eq]
      exact lineEval_oddStarPlacement_neg_of_odd hOdd hN i (by omega) (by omega) hdEven.add_one
    exact mul_neg_of_pos_of_neg hpos hneg
  · have hd3 : 3 ≤ d := by obtain ⟨r, hr⟩ := hdOdd; omega
    have hneg : lineEval (oddStarPlacement N i) (oddStarPlacement N (i + 1))
        (oddStarPlacement N j) < 0 := by
      rw [hj_eq]; exact lineEval_oddStarPlacement_neg_of_odd hOdd hN i hd3 hdN2 hdOdd
    have hpos : 0 < lineEval (oddStarPlacement N i) (oddStarPlacement N (i + 1))
        (oddStarPlacement N (j + 1)) := by
      rw [hj1_eq]
      exact lineEval_oddStarPlacement_pos_of_even hOdd hN i (by omega) (by omega) hdOdd.add_one
    exact mul_neg_of_neg_of_pos hneg hpos

/-- For odd `N ≥ 3`, every edge of `cycleGraph N` is a splitter under `oddStarPlacement N`. -/
theorem isSplitter_oddStarPlacement {N : ℕ} (hOdd : Odd N) (hN : 3 ≤ N)
    {e : Sym2 (Fin N)} (he : e ∈ (cycleGraph N).edgeSet) :
    IsSplitter (oddStarPlacement N) e := by
  have : NeZero N := ⟨by omega⟩
  rw [isSplitter_iff]
  refine ⟨he, fun e' he' hne ↦ ?_⟩
  by_cases hinc : ∃ w : Fin N, w ∈ e ∧ w ∈ e'
  · obtain ⟨w, hw1, hw2⟩ := hinc
    exact ⟨oddStarPlacement N w, mem_edgeSegment_of_mem hw1, mem_edgeSegment_of_mem hw2⟩
  · have hdisj : ∀ w : Fin N, ¬ (w ∈ e ∧ w ∈ e') := fun w h ↦ hinc ⟨w, h⟩
    induction e using Sym2.ind with | _ u₁ v₁ =>
    induction e' using Sym2.ind with | _ u₂ v₂ =>
    obtain ⟨i, hi⟩ := exists_edge_eq_mk_add_one he
    obtain ⟨j, hj⟩ := exists_edge_eq_mk_add_one he'
    rw [hi, hj] at hdisj ⊢
    have hdisj_sym : ∀ w : Fin N, ¬ (w ∈ s(j, j + 1) ∧ w ∈ s(i, i + 1)) :=
      fun w ⟨h1, h2⟩ ↦ hdisj w ⟨h2, h1⟩
    obtain ⟨z, hz1, hz2⟩ := inter_openSegment_nonempty_of_lineEval_neg
      (lineEval_mul_neg_of_disjoint_edges hOdd hN hdisj)
      (lineEval_mul_neg_of_disjoint_edges hOdd hN hdisj_sym)
    rw [edgeSegment_mk, edgeSegment_mk]
    exact ⟨z, openSegment_subset_segment ℝ _ _ hz1, openSegment_subset_segment ℝ _ _ hz2⟩

end OddSplitters

/-! ### 4. Exact Counts and Optimality -/

section OddOptimality

private lemma two_dvd_mul_pred (N : ℕ) : 2 ∣ N * (N - 1) := by
  rcases Nat.even_or_odd N with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · refine ⟨m * (m + m - 1), ?_⟩; ring
  · refine ⟨(2 * m + 1) * m, ?_⟩
    rw [show 2 * m + 1 - 1 = 2 * m by omega]; ring

private lemma two_dvd_pred_mul_sub_two (N : ℕ) : 2 ∣ (N - 1) * (N - 2) := by
  rcases Nat.even_or_odd (N - 1) with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact ⟨m * (N - 2), by rw [hm]; ring⟩
  · by_cases hN : N ≤ 1
    · rcases (by omega : N = 0 ∨ N = 1) with rfl | rfl <;> simp
    · obtain ⟨k, hk⟩ : ∃ k, N - 2 = 2 * k := ⟨m, by omega⟩
      exact ⟨(N - 1) * k, by rw [hk]; ring⟩

/-- Under `oddStarPlacement N` (`Odd N`, `3 ≤ N`), every pair of distinct cycle edges intersects,
giving `N.choose 2` intersecting edge pairs. -/
theorem ncard_intersectingEdgePairs_oddStarPlacement {N : ℕ} (hOdd : Odd N) (hN : 3 ≤ N) :
    (intersectingEdgePairs N (oddStarPlacement N)).ncard = N.choose 2 := by
  have h2 := twice_ncard_intersectingEdgePairs N (oddStarPlacement N)
  have hsum : ∑ e ∈ (cycleGraph N).edgeFinset,
      {e' ∈ (cycleGraph N).edgeSet |
        e' ≠ e ∧ (edgeSegment (oddStarPlacement N) e ∩
          edgeSegment (oddStarPlacement N) e').Nonempty}.ncard = N * (N - 1) := by
    have hcongr : ∑ e ∈ (cycleGraph N).edgeFinset,
        {e' ∈ (cycleGraph N).edgeSet |
          e' ≠ e ∧ (edgeSegment (oddStarPlacement N) e ∩
            edgeSegment (oddStarPlacement N) e').Nonempty}.ncard =
        ∑ _e ∈ (cycleGraph N).edgeFinset, (N - 1) :=
      Finset.sum_congr rfl fun e he ↦
        (isSplitter_oddStarPlacement hOdd hN (mem_edgeFinset.mp he)).ncard_edgeSet_inter_eq hN
    have hE_card : (cycleGraph N).edgeFinset.card = N := by
      rw [← Set.ncard_coe_finset, coe_edgeFinset, ncard_edgeSet_cycleGraph hN]
    rw [hcongr, Finset.sum_const, smul_eq_mul, hE_card]
  rw [hsum] at h2
  rw [Nat.choose_two_right]
  obtain ⟨m, hm⟩ := two_dvd_mul_pred N
  omega

/-- Under `oddStarPlacement N` (`Odd N`, `3 ≤ N`), `subdivisionVertices` has size
`N * (N - 1) / 2`. -/
theorem ncard_subdivisionVertices_oddStarPlacement {N : ℕ} (hOdd : Odd N) (hN : 3 ≤ N) :
    (subdivisionVertices N (oddStarPlacement N)).ncard = N * (N - 1) / 2 := by
  have hD := isStraightLineCycleDrawing_oddStarPlacement hOdd hN
  have hS := isSimpleDrawing_oddStarPlacement hOdd hN
  rw [hD.ncard_subdivisionVertices_eq_intersectingEdgePairs hS,
    ncard_intersectingEdgePairs_oddStarPlacement hOdd hN, Nat.choose_two_right]

/-- Under `oddStarPlacement N` (`Odd N`, `3 ≤ N`), `subdivisionGraph` has `N * (N - 2)` edges. -/
theorem ncard_subdivisionGraph_edgeSet_oddStarPlacement {N : ℕ} (hOdd : Odd N) (hN : 3 ≤ N) :
    (subdivisionGraph N (oddStarPlacement N)).edgeSet.ncard = N * (N - 2) := by
  have hD := isStraightLineCycleDrawing_oddStarPlacement hOdd hN
  have hS := isSimpleDrawing_oddStarPlacement hOdd hN
  have hE := hD.ncard_subdivisionGraph_edgeSet_of_isSimple hS
  rw [ncard_subdivisionVertices_oddStarPlacement hOdd hN] at hE
  obtain ⟨m, hm⟩ := two_dvd_mul_pred N
  have hmul : N * (N - 1) = N * (N - 2) + N := by
    rw [show N - 1 = (N - 2) + 1 by omega, mul_add, mul_one]
  omega

/-- Under `oddStarPlacement N` (`Odd N`, `3 ≤ N`), `enclosedRegionCount` equals
`(N - 1) * (N - 2) / 2`. -/
theorem enclosedRegionCount_oddStarPlacement {N : ℕ} (hOdd : Odd N) (hN : 3 ≤ N) :
    enclosedRegionCount (cycleGraph N) (oddStarPlacement N)
        (straightLineArc (oddStarPlacement N)) =
      (N - 1) * (N - 2) / 2 := by
  have hD := isStraightLineCycleDrawing_oddStarPlacement hOdd hN
  have hS := isSimpleDrawing_oddStarPlacement hOdd hN
  have hF := hD.enclosedRegionCount_of_isSimple hS
  rw [ncard_intersectingEdgePairs_oddStarPlacement hOdd hN, Nat.choose_two_right] at hF
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 3 := ⟨N - 3, by omega⟩
  rw [show n + 3 - 1 = n + 2 from rfl] at hF
  rw [show n + 3 - 1 = n + 2 from rfl, show n + 3 - 2 = n + 1 from rfl]
  obtain ⟨m, hm⟩ := two_dvd_mul_pred (n + 3)
  obtain ⟨k, hk⟩ := two_dvd_pred_mul_sub_two (n + 3)
  rw [show n + 3 - 1 = n + 2 from rfl] at hm
  rw [show n + 3 - 1 = n + 2 from rfl, show n + 3 - 2 = n + 1 from rfl] at hk
  have hrel : (n + 3) * (n + 2) + 2 = (n + 2) * (n + 1) + 2 * (n + 3) := by ring
  omega

/-- Alternate `ℕ` form `(N ^ 2 - 3 * N) / 2 + 1` of `enclosedRegionCount_oddStarPlacement`. -/
theorem enclosedRegionCount_oddStarPlacement_eq_sub {N : ℕ} (hOdd : Odd N) (hN : 3 ≤ N) :
    enclosedRegionCount (cycleGraph N) (oddStarPlacement N)
        (straightLineArc (oddStarPlacement N)) =
      (N ^ 2 - 3 * N) / 2 + 1 := by
  rw [enclosedRegionCount_oddStarPlacement hOdd hN]
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 3 := ⟨N - 3, by omega⟩
  have hsq : (n + 3) ^ 2 - 3 * (n + 3) = n * (n + 3) := by
    have : (n + 3) ^ 2 = n * (n + 3) + 3 * (n + 3) := by ring
    omega
  have hmul : (n + 3 - 1) * (n + 3 - 2) = n * (n + 3) + 2 := by
    rw [show n + 3 - 1 = n + 2 from rfl, show n + 3 - 2 = n + 1 from rfl]; ring
  rw [hsq, hmul, Nat.add_div_right _ zero_lt_two]

/-- Real-valued polynomial form `(1 / 2) * N ^ 2 - (3 / 2) * N + 1` of
`enclosedRegionCount_oddStarPlacement`. -/
theorem enclosedRegionCount_oddStarPlacement_real {N : ℕ} (hOdd : Odd N) (hN : 3 ≤ N) :
    (enclosedRegionCount (cycleGraph N) (oddStarPlacement N)
        (straightLineArc (oddStarPlacement N)) : ℝ) =
      (1 / 2 : ℝ) * (N : ℝ) ^ 2 - (3 / 2 : ℝ) * (N : ℝ) + 1 := by
  rw [enclosedRegionCount_oddStarPlacement hOdd hN]
  obtain ⟨k, hk⟩ := two_dvd_pred_mul_sub_two N
  have hdiv : (N - 1) * (N - 2) / 2 = k := by omega
  rw [hdiv]
  have hk_real : ((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hk
  rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub (by omega : 2 ≤ N)] at hk_real
  push_cast at hk_real
  linarith

/-- **Odd-Cycle Optimality (, `ℕ` form)**: for every odd `N ≥ 3`,
`maxCycleRegions N = (N - 1) * (N - 2) / 2`. -/
theorem maxCycleRegions_odd {N : ℕ} (hOdd : Odd N) (hN : 3 ≤ N) :
    maxCycleRegions N = (N - 1) * (N - 2) / 2 := by
  refine le_antisymm ?_ ?_
  · exact maxCycleRegions_le_of_forall hN fun _ hD ↦ hD.enclosedRegionCount_le_choose_two.2
  · have hD := isStraightLineCycleDrawing_oddStarPlacement hOdd hN
    simpa only [enclosedRegionCount_oddStarPlacement hOdd hN] using hD.le_maxCycleRegions'

/-- Alternate `ℕ` form `(N ^ 2 - 3 * N) / 2 + 1` of `maxCycleRegions_odd`. -/
theorem maxCycleRegions_odd_eq_sub {N : ℕ} (hOdd : Odd N) (hN : 3 ≤ N) :
    maxCycleRegions N = (N ^ 2 - 3 * N) / 2 + 1 := by
  rw [maxCycleRegions_odd hOdd hN, ← enclosedRegionCount_oddStarPlacement hOdd hN,
    enclosedRegionCount_oddStarPlacement_eq_sub hOdd hN]

/-- **Odd-Cycle Optimality (, `ℝ` form)**: for every odd `N ≥ 3`,
`(maxCycleRegions N : ℝ) = (1 / 2 : ℝ) * (N : ℝ) ^ 2 - (3 / 2 : ℝ) * (N : ℝ) + 1`. -/
theorem maxCycleRegions_odd_real {N : ℕ} (hOdd : Odd N) (hN : 3 ≤ N) :
    (maxCycleRegions N : ℝ) = (1 / 2 : ℝ) * (N : ℝ) ^ 2 - (3 / 2 : ℝ) * (N : ℝ) + 1 := by
  rw [maxCycleRegions_odd hOdd hN, ← enclosedRegionCount_oddStarPlacement hOdd hN,
    enclosedRegionCount_oddStarPlacement_real hOdd hN]

end OddOptimality

end Papers.arxiv_2208_02324

end
