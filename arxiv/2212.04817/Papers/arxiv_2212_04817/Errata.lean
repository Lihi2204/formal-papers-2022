module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang-Gen Xia, "A New OFDM System for IIR
   Channels", arXiv:2212.04817 (v1), https://arxiv.org/abs/2212.04817. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04817.MixedIIR

/-!
# Cyclic-Shift Counterexamples and Phase-Factor Reconciliation

This module formalizes an explicit counterexample and necessary-and-sufficient condition for the
$G$-sample cyclic-shift offset omitted in Equations `(2.5)`, `(2.9)`, `(3.4)`, and `(3.6)` of
`paper.tex` (`arXiv:2212.04817v1`).

## Main declarations

- `Papers.arxiv_2212_04817.counterexample_eq_2_5_and_2_9`: explicit $N = 2, G = 1$ instance
  satisfying all standing assumptions ($0 < G < N$ and $A_k \ne 0$ for all $k$) where the literal
  unshifted relations $x^1 = a \otimes y^1$ (`(2.5)`) and $X_1^1 = A_1 Y_1^1$ (`(2.9)`) fail, while
  the $G$-shifted relation $X_1^1 = \mathrm{stdAddChar}(G \cdot 1) A_1 Y_1^1 = -1$ holds.
- `Papers.arxiv_2212_04817.counterexample_eq_3_4_and_3_6`: corresponding $N = 2, G = 1$ instance
  for Section 3 (`(3.4)` and the first equality of `(3.6)`), confirming that $U_1^1 \ne B_1 Y_1^1$
  while the end-to-end cancellation $U_1^1 = \frac{B_1}{A_1} X_1^1$ holds.
- `Papers.arxiv_2212_04817.unshifted_eq_2_9_iff`: exact characterization of when the unshifted
  formula $X_k = A_k Y_k$ agrees with the $G$-shifted formula.

## Source correspondence

- Equations `(2.5)` and `(2.9)` in `paper.tex` (`sec2`, lines
  192–194 and 220–222).
- Equations `(3.4)` and `(3.6)` in `paper.tex` (`sec3`, lines
  313–315 and 327–329).
-/

public section

namespace Papers.arxiv_2212_04817

open Complex Finset
open scoped FourierTransform

private def cexTaps : ℕ → ℂ := fun k ↦ if k = 0 then 1 else 0

private def cexBlock : ZMod 2 → ℂ := fun j ↦ if j = 0 then 1 else 0

private theorem sum_zmod_two (f : ZMod 2 → ℂ) :
    ∑ j : ZMod 2, f j = f 0 + f 1 :=
  Fin.sum_univ_two f

private theorem cexFreqResponse_eq_one (k : ZMod 2) :
    firFreqResponse 2 1 cexTaps k = 1 := by
  rw [firFreqResponse_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp [cexTaps]

private theorem cexDft_eq_one (k : ZMod 2) :
    ZMod.dft cexBlock k = 1 := by
  rw [ZMod.dft_apply, sum_zmod_two]
  simp [cexBlock]

/-- Concrete $N = 2, G = 1$ counterexample to the literal unshifted Equations `(2.5)` and `(2.9)`
under the block framing of `(2.2)`–`(2.3)` and Figure 1: with $a(0) = 1, a(1) = 0$
($A_0 = A_1 = 1 \ne 0$) and $y^1 = (1, 0)$ ($Y_0^1 = Y_1^1 = 1$), the actual payload block $x^1$
extracted from `firFilter 1 a (cpStream 2 1 (fun _ ↦ y1))` is $(0, 1) \ne (1, 0) = a \otimes y^1$,
and at subcarrier $k = 1 \in \mathbb{Z}/2\mathbb{Z}$ we have $X_1^1 = -1 \ne 1 = A_1 Y_1^1$,
matching the exact $G$-shifted relation $X_1^1 = \mathrm{stdAddChar}(1 \cdot 1) A_1 Y_1^1 = -1$. -/
theorem counterexample_eq_2_5_and_2_9 :
    let a : ℕ → ℂ := fun k ↦ if k = 0 then 1 else 0
    let y1 : ZMod 2 → ℂ := fun j ↦ if j = 0 then 1 else 0
    let yBlocks : ℤ → ZMod 2 → ℂ := fun _ ↦ y1
    let x1 : ZMod 2 → ℂ := fun s ↦
      firFilter 1 a (cpStream 2 1 yBlocks) (1 * ((2 + 1 : ℕ) : ℤ) + ((1 + s.val : ℕ) : ℤ))
    (∀ k : ZMod 2, firFreqResponse 2 1 a k ≠ 0) ∧
    x1 ≠ ZMod.cyclicConv (padCoeff 2 1 a) y1 ∧
    ZMod.dft x1 1 ≠ firFreqResponse 2 1 a 1 * ZMod.dft y1 1 ∧
    ZMod.dft x1 1 =
      ZMod.stdAddChar ((1 : ZMod 2) * 1) * firFreqResponse 2 1 a 1 * ZMod.dft y1 1 := by
  intro a y1 yBlocks x1
  have ha : a = cexTaps := rfl
  have hy : y1 = cexBlock := rfl
  have hA : ∀ k : ZMod 2, firFreqResponse 2 1 a k ≠ 0 := by
    intro k
    rw [ha, cexFreqResponse_eq_one]
    exact one_ne_zero
  have hx1_eq :
      x1 = ZMod.cyclicConv (padCoeff 2 1 a) (ZMod.cyclicTranslate (-((1 : ℕ) : ZMod 2)) y1) := by
    ext s
    dsimp only [x1]
    have hs2 : s.val < 2 := ZMod.val_lt s
    rw [firFilter_cpStream_payload 2 1 (by omega) a yBlocks 1 hs2, ZMod.natCast_zmod_val]
  have hx1_zero : x1 0 = 0 := by
    rw [hx1_eq, ZMod.cyclicConv_apply, sum_zmod_two]
    simp [a, y1]
  have hunshift_zero : ZMod.cyclicConv (padCoeff 2 1 a) y1 0 = 1 := by
    rw [ZMod.cyclicConv_apply, sum_zmod_two]
    simp [a, y1]
  have hneq_time : x1 ≠ ZMod.cyclicConv (padCoeff 2 1 a) y1 := by
    intro h
    have h0 := congrFun h 0
    rw [hx1_zero, hunshift_zero] at h0
    exact zero_ne_one h0
  have hdft_x1 : ZMod.dft x1 1 = -1 := by
    rw [hx1_eq, pureIIR_subchannel_eq 2 1 (by omega) a y1 1, ha, hy,
      cexFreqResponse_eq_one, cexDft_eq_one]
    have hhalf : ZMod.stdAddChar ((1 : ℕ) : ZMod 2) = -1 :=
      ZMod.stdAddChar_half_period (L := 2) (h := 1) rfl
    simp only [Nat.cast_one, mul_one] at hhalf ⊢
    rw [hhalf]
  have hrhs_one : firFreqResponse 2 1 a 1 * ZMod.dft y1 1 = 1 := by
    rw [ha, hy, cexFreqResponse_eq_one, cexDft_eq_one, mul_one]
  refine ⟨hA, hneq_time, ?_, ?_⟩
  · rw [hdft_x1, hrhs_one]
    norm_num
  · rw [hx1_eq, pureIIR_subchannel_eq 2 1 (by omega) a y1 1, Nat.cast_one]

/-- Concrete $N = 2, G = 1$ counterexample to the literal unshifted Equation `(3.4)` and first
equality of `(3.6)` in Section 3, together with confirmation that the end-to-end relation
$U_1^1 = \frac{B_1}{A_1} X_1^1$ holds after phase cancellation. -/
theorem counterexample_eq_3_4_and_3_6 :
    let a : ℕ → ℂ := fun k ↦ if k = 0 then 1 else 0
    let b : ℕ → ℂ := fun k ↦ if k = 0 then 1 else 0
    let y1 : ZMod 2 → ℂ := fun j ↦ if j = 0 then 1 else 0
    let yBlocks : ℤ → ZMod 2 → ℂ := fun _ ↦ y1
    let x1 : ZMod 2 → ℂ := fun s ↦
      firFilter 1 a (cpStream 2 1 yBlocks) (1 * ((2 + 1 : ℕ) : ℤ) + ((1 + s.val : ℕ) : ℤ))
    let u1 : ZMod 2 → ℂ := fun s ↦
      firFilter 1 b (cpStream 2 1 yBlocks) (1 * ((2 + 1 : ℕ) : ℤ) + ((1 + s.val : ℕ) : ℤ))
    (∀ k : ZMod 2, firFreqResponse 2 1 a k ≠ 0 ∧ firFreqResponse 2 1 b k ≠ 0) ∧
    ZMod.dft u1 1 ≠ firFreqResponse 2 1 b 1 * ZMod.dft y1 1 ∧
    ZMod.dft u1 1 = (firFreqResponse 2 1 b 1 / firFreqResponse 2 1 a 1) * ZMod.dft x1 1 := by
  intro a b y1 yBlocks x1 u1
  obtain ⟨hA, _, hneq, _⟩ := counterexample_eq_2_5_and_2_9
  refine ⟨fun k ↦ ⟨hA k, hA k⟩, hneq, ?_⟩
  have hx1_eq :
      x1 = ZMod.cyclicConv (padCoeff 2 1 a) (ZMod.cyclicTranslate (-((1 : ℕ) : ZMod 2)) y1) := by
    ext s
    dsimp only [x1]
    rw [firFilter_cpStream_payload 2 1 (by omega) a yBlocks 1 (ZMod.val_lt s),
      ZMod.natCast_zmod_val]
  have hu1_eq :
      u1 = ZMod.cyclicConv (padCoeff 2 1 b) (ZMod.cyclicTranslate (-((1 : ℕ) : ZMod 2)) y1) := by
    ext s
    dsimp only [u1]
    rw [firFilter_cpStream_payload 2 1 (by omega) b yBlocks 1 (ZMod.val_lt s),
      ZMod.natCast_zmod_val]
  rw [hx1_eq, hu1_eq]
  exact mixedIIR_subchannel_eq 2 1 (by omega) a b y1 1 (hA 1)

/-- Sharp characterization of when the unshifted formula $X_k = A_k Y_k$ agrees with the
$G$-shifted subchannel relation: for $G < N$, equality holds at subcarrier $k$ if and only if
either $\mathrm{stdAddChar}(G \cdot k) = 1$ (e.g. $G = 0$ or $k = 0$) or $A_k Y_k = 0$. -/
theorem unshifted_eq_2_9_iff (N G : ℕ) [NeZero N] (hGN : G < N)
    (a : ℕ → ℂ) (yBlock : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (ZMod.cyclicConv (padCoeff N G a)
      (ZMod.cyclicTranslate (-(G : ZMod N)) yBlock)) k =
      firFreqResponse N G a k * ZMod.dft yBlock k ↔
      ZMod.stdAddChar ((G : ZMod N) * k) = 1 ∨
        firFreqResponse N G a k * ZMod.dft yBlock k = 0 := by
  rw [pureIIR_subchannel_eq N G hGN a yBlock k]
  constructor
  · intro h
    have hfac :
        (ZMod.stdAddChar ((G : ZMod N) * k) - 1) *
          (firFreqResponse N G a k * ZMod.dft yBlock k) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr h2
  · rintro (h1 | h2)
    · rw [h1, one_mul]
    · rw [mul_assoc, h2, mul_zero]

end Papers.arxiv_2212_04817
