module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryuji Takagi, Hiroyasu Tajima, Mile Gu,
   "Universal Sampling Lower Bounds for Quantum Error Mitigation", arXiv:2208.09178,
   https://arxiv.org/abs/2208.09178, DOI: https://doi.org/10.1103/PhysRevLett.131.210602.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09178.Defs
public import Papers.arxiv_2208_09178.QuantumTools
public import Papers.arxiv_2208_09178.KatsubeAndContinuity
public import Papers.arxiv_2208_09178.BallCarlenLieb
public import Papers.arxiv_2208_09178.DepolarizingContraction
public import Papers.arxiv_2208_09178.SamplingBounds
public import Papers.arxiv_2208_09178.LayeredCircuits
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.FunctionalCalculus
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing

/-!
# Compiling Boundary and Side-Condition Counterexamples

This module contains compiling counterexamples documented in `## Formalization Notes` of
`Papers/arxiv_2208_09178/README.md`, certifying sharpness of the hypotheses in Theorems 3, 5, and 6
of Takagi, Tajima, and Gu (arXiv:2208.09178).
-/

public section

noncomputable section

namespace Papers.arxiv_2208_09178

open scoped Matrix ComplexOrder
open Matrix Cslib.Quantum

section Counterexamples

/-! #### Rank-2 Non-Unital Channel Refuting Theorem 6's `M`-Denominator and Non-Commuting `U_l` -/

private def b00 : Fin 2 → Bool := ![false, false]
private def b01 : Fin 2 → Bool := ![false, true]
private def b10 : Fin 2 → Bool := ![true, false]
private def b11 : Fin 2 → Bool := ![true, true]

private def ceW1 : ℝ := (2 : ℝ)⁻¹ ^ (10 : ℕ)
private def ceW2 : ℝ := (2 : ℝ)⁻¹ ^ (60 : ℕ)
private def ceW0 : ℝ := 1 - ceW1 - 2 * ceW2

private def ceWeight (b : Fin 2 → Bool) : ℝ :=
  match b 0, b 1 with
  | false, false => ceW0
  | false, true => ceW1
  | true, false => ceW2
  | true, true => ceW2

private def ceWeight' (b : Fin 2 → Bool) : ℝ :=
  (ceWeight b - if b = b01 then ceW2 else 0) / (1 - ceW2)

private def ceSigma : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  diagonal fun b => (ceWeight b : ℂ)

private def ceTransProb (a b : Fin 2 → Bool) : ℝ :=
  if b = b10 then (if a = b01 then 1 else 0) else ceWeight' a

private def fin4ToTwoBool : Fin 4 ≃ (Fin 2 → Bool) where
  toFun k := match k with
    | ⟨0, _⟩ => b00 | ⟨1, _⟩ => b01 | ⟨2, _⟩ => b10 | ⟨3, _⟩ => b11
  invFun b := match b 0, b 1 with
    | false, false => 0 | false, true => 1 | true, false => 2 | true, true => 3
  left_inv k := by fin_cases k <;> rfl
  right_inv b := by
    funext i
    fin_cases i
    · cases hb0 : b 0 <;> cases hb1 : b 1 <;> simp [b00, b01, b10, b11, hb0, hb1]
    · cases hb0 : b 0 <;> cases hb1 : b 1 <;> simp [b00, b01, b10, b11, hb0, hb1]

private theorem sum_twoBool {α : Type*} [AddCommMonoid α] (f : (Fin 2 → Bool) → α) :
    ∑ b : Fin 2 → Bool, f b = f b00 + f b01 + f b10 + f b11 := by
  rw [← fin4ToTwoBool.sum_comp, Fin.sum_univ_four]
  rfl

private theorem ceWeight_pos (b : Fin 2 → Bool) : 0 < ceWeight b := by
  cases hb0 : b 0 <;> cases hb1 : b 1 <;>
    simp only [ceWeight, hb0, hb1, ceW0, ceW1, ceW2] <;> norm_num

private theorem ceWeight'_pos (b : Fin 2 → Bool) : 0 < ceWeight' b := by
  unfold ceWeight'
  cases hb0 : b 0 <;> cases hb1 : b 1
  · have hne : b ≠ b01 := fun h => by have := congrFun h 1; simp [b01, hb1] at this
    simp only [hne, ↓reduceIte, sub_zero, ceWeight, hb0, hb1, ceW0, ceW1, ceW2]; norm_num
  · have heq : b = b01 := by
      funext i; fin_cases i <;> simp [b01, hb0, hb1]
    simp only [heq, ↓reduceIte, ceWeight, b01, Matrix.cons_val_zero, Matrix.cons_val_one,
      ceW1, ceW2]
    norm_num
  · have hne : b ≠ b01 := fun h => by have := congrFun h 0; simp [b01, hb0] at this
    simp only [hne, ↓reduceIte, sub_zero, ceWeight, hb0, hb1, ceW2]; norm_num
  · have hne : b ≠ b01 := fun h => by have := congrFun h 0; simp [b01, hb0] at this
    simp only [hne, ↓reduceIte, sub_zero, ceWeight, hb0, hb1, ceW2]; norm_num

private theorem sum_ceWeight : ∑ b : Fin 2 → Bool, ceWeight b = 1 := by
  rw [sum_twoBool]
  simp only [ceWeight, b00, b01, b10, b11, ceW0, ceW1, ceW2, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

private theorem sum_ceWeight' : ∑ b : Fin 2 → Bool, ceWeight' b = 1 := by
  rw [sum_twoBool]
  simp only [ceWeight', ceWeight, b00, b01, b10, b11, ceW0, ceW1, ceW2, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have h1 : (![false, false] : Fin 2 → Bool) ≠ ![false, true] := by
    intro h; have := congrFun h 1; simp at this
  have h2 : (![true, false] : Fin 2 → Bool) ≠ ![false, true] := by
    intro h; have := congrFun h 0; simp at this
  have h3 : (![true, true] : Fin 2 → Bool) ≠ ![false, true] := by
    intro h; have := congrFun h 0; simp at this
  simp only [h1, h2, h3, ↓reduceIte]
  norm_num

private theorem ceTransProb_nonneg (a b : Fin 2 → Bool) : 0 ≤ ceTransProb a b := by
  unfold ceTransProb
  split_ifs
  · norm_num
  · norm_num
  · exact le_of_lt (ceWeight'_pos a)

private theorem sum_ceTransProb (b : Fin 2 → Bool) : ∑ a : Fin 2 → Bool, ceTransProb a b = 1 := by
  unfold ceTransProb
  by_cases hb : b = b10
  · simp [hb]
  · simp [hb, sum_ceWeight']

private theorem posDef_ceSigma : ceSigma.PosDef :=
  Matrix.posDef_diagonal_iff.mpr fun b => by
    exact_mod_cast ceWeight_pos b

private theorem isDensityMatrix_ceSigma : IsDensityMatrix ceSigma := by
  refine ⟨posDef_ceSigma.posSemidef, ?_⟩
  simp only [ceSigma, trace_diagonal, ← Complex.ofReal_sum, sum_ceWeight, Complex.ofReal_one]

/-- The 2-qubit rank-2 classical-output channel
`𝒩(τ) = τ_{b10,b10} |b01⟩⟨b01| + (1 - τ_{b10,b10}) σ'`
with stationary state `ceSigma` and contraction constant `ξ = 1/4`. -/
private def ceRankTwoChannel : QuantumChannel (Fin 2 → Bool) (Fin 2 → Bool) :=
  let e16 : Fin 16 ≃ (Fin 2 → Bool) × (Fin 2 → Bool) :=
    (finProdFinEquiv (m := 4) (n := 4)).symm.trans (Equiv.prodCongr fin4ToTwoBool fin4ToTwoBool)
  { numKraus := 16
    kraus := fun k =>
      let p := e16 k
      (Real.sqrt (ceTransProb p.1 p.2) : ℂ) • Matrix.single p.1 p.2 1
    trace_preserving := by
      rw [← e16.symm.sum_comp]
      simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
      ext i j
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        Matrix.single_apply, smul_eq_mul, Matrix.one_apply]
      have hinner : ∀ a b : Fin 2 → Bool,
          ∑ r : Fin 2 → Bool,
            star ((Real.sqrt (ceTransProb a b) : ℂ) * if a = r ∧ b = i then 1 else 0) *
              ((Real.sqrt (ceTransProb a b) : ℂ) * if a = r ∧ b = j then 1 else 0) =
          if b = i ∧ b = j then (ceTransProb a b : ℂ) else 0 := by
        intro a b
        rw [Finset.sum_eq_single a]
        · by_cases hbi : b = i
          · subst hbi
            by_cases hbj : b = j
            · subst hbj
              simp only [↓reduceIte, and_self, mul_one, Complex.star_def, Complex.conj_ofReal,
                ← Complex.ofReal_mul, Real.mul_self_sqrt (ceTransProb_nonneg a b)]
            · simp [hbj]
          · simp [hbi]
        · intro r _ hr; simp [Ne.symm hr]
        · intro h; exact absurd (Finset.mem_univ a) h
      simp_rw [hinner]
      rw [Finset.sum_comm]
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i]
        · simp [← Complex.ofReal_sum, sum_ceTransProb]
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ i) h
      · simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun a _ => ?_
        have : ¬ (b = i ∧ b = j) := fun ⟨h1, h2⟩ => hij (h1.symm.trans h2)
        simp [this] }

private theorem ceRankTwoChannel_apply (τ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) :
    ceRankTwoChannel.apply τ =
      diagonal fun a => ∑ b : Fin 2 → Bool, (ceTransProb a b : ℂ) * τ b b := by
  let e16 : Fin 16 ≃ (Fin 2 → Bool) × (Fin 2 → Bool) :=
    (finProdFinEquiv (m := 4) (n := 4)).symm.trans (Equiv.prodCongr fin4ToTwoBool fin4ToTwoBool)
  rw [QuantumChannel.apply_eq_sum]
  unfold ceRankTwoChannel
  change (∑ k : Fin 16,
      ((Real.sqrt (ceTransProb (e16 k).1 (e16 k).2) : ℂ) • Matrix.single (e16 k).1 (e16 k).2 1) *
        τ *
      ((Real.sqrt (ceTransProb (e16 k).1 (e16 k).2) : ℂ) •
        Matrix.single (e16 k).1 (e16 k).2 1)ᴴ) = _
  rw [← e16.symm.sum_comp]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.single_apply, smul_eq_mul, Matrix.diagonal_apply]
  have hterm : ∀ a b : Fin 2 → Bool,
      ∑ c : Fin 2 → Bool,
        (∑ r : Fin 2 → Bool,
          ((Real.sqrt (ceTransProb a b) : ℂ) * if a = i ∧ b = r then 1 else 0) * τ r c) *
        star ((Real.sqrt (ceTransProb a b) : ℂ) * if a = j ∧ b = c then 1 else 0) =
      if a = i ∧ a = j then (ceTransProb a b : ℂ) * τ b b else 0 := by
    intro a b
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single b]
      · by_cases hai : a = i
        · subst hai
          by_cases haj : a = j
          · subst haj
            simp only [↓reduceIte, and_self, mul_one, Complex.star_def, Complex.conj_ofReal]
            calc
              (Real.sqrt (ceTransProb a b) : ℂ) * τ b b * (Real.sqrt (ceTransProb a b) : ℂ)
                = ((Real.sqrt (ceTransProb a b) : ℂ) * (Real.sqrt (ceTransProb a b) : ℂ)) *
                    τ b b := by ring
              _ = (ceTransProb a b : ℂ) * τ b b := by
                  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (ceTransProb_nonneg a b)]
          · simp [haj]
        · simp [hai]
      · intro r _ hr; simp [Ne.symm hr]
      · intro h; exact absurd (Finset.mem_univ b) h
    · intro c _ hc; simp [Ne.symm hc]
    · intro h; exact absurd (Finset.mem_univ b) h
  simp_rw [hterm]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ i) h
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    have : ¬ (a = i ∧ a = j) := fun ⟨h1, h2⟩ => hij (h1.symm.trans h2)
    simp [this]

private theorem ceRankTwoChannel_apply_of_density {τ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ}
    (hτ : IsDensityMatrix τ) :
    ceRankTwoChannel.apply τ =
      diagonal fun a =>
        (if a = b01 then τ b10 b10 else 0) + (1 - τ b10 b10) * (ceWeight' a : ℂ) := by
  rw [ceRankTwoChannel_apply]
  have htr : ∑ b : Fin 2 → Bool, τ b b = 1 := hτ.trace_eq_one
  congr 1; funext a
  have hsplit : ∑ b : Fin 2 → Bool, (ceTransProb a b : ℂ) * τ b b =
      (ceTransProb a b10 : ℂ) * τ b10 b10 +
        ∑ b ∈ Finset.univ.erase b10, (ceTransProb a b : ℂ) * τ b b := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b10)]
  rw [hsplit]
  have hrest : ∑ b ∈ Finset.univ.erase b10, (ceTransProb a b : ℂ) * τ b b =
      (1 - τ b10 b10) * (ceWeight' a : ℂ) := by
    have hcongr : ∑ b ∈ Finset.univ.erase b10, (ceTransProb a b : ℂ) * τ b b =
        ∑ b ∈ Finset.univ.erase b10, (ceWeight' a : ℂ) * τ b b :=
      Finset.sum_congr rfl fun b hb => by
        simp [ceTransProb, (Finset.mem_erase.mp hb).1]
    rw [hcongr, ← Finset.mul_sum]
    have hsum_erase : ∑ b ∈ Finset.univ.erase b10, τ b b = 1 - τ b10 b10 := by
      have h := Finset.add_sum_erase Finset.univ (fun b => τ b b) (Finset.mem_univ b10)
      rw [htr] at h
      exact eq_sub_of_add_eq' h
    rw [hsum_erase, mul_comm]
  rw [hrest]
  simp only [ceTransProb, ↓reduceIte]
  by_cases ha : a = b01 <;> simp [ha]

private theorem ceRankTwoChannel_fixes_sigma : ceRankTwoChannel.apply ceSigma = ceSigma := by
  rw [ceRankTwoChannel_apply_of_density isDensityMatrix_ceSigma]
  have h10 : ceSigma b10 b10 = (ceW2 : ℂ) := by
    simp [ceSigma, ceWeight, b10]
  rw [h10]
  unfold ceSigma
  congr 1; funext a
  have hne : (1 - ceW2 : ℝ) ≠ 0 := by unfold ceW2; norm_num
  have hreal : (if a = b01 then ceW2 else 0) + (1 - ceW2) * ceWeight' a = ceWeight a := by
    unfold ceWeight'
    rw [mul_div_cancel₀ _ hne]
    ring
  have hcast := congrArg Complex.ofReal hreal
  simpa [apply_ite Complex.ofReal] using hcast

/-- Classical binary KL divergence in nats: `x ln(x / q) + (1 - x) ln((1 - x) / (1 - q))`. -/
private def binKL (x q : ℝ) : ℝ :=
  x * Real.log (x / q) + (1 - x) * Real.log ((1 - x) / (1 - q))

/-- Core 1-variable inequality for `ceRankTwoChannel`:
`binKL (ceW1 + c * (x - ceW2)) ceW1 ≤ (1 / 4) * binKL x ceW2` for all `x ∈ [0, 1]`,
where `c = (1 - ceW1) / (1 - ceW2)`. -/
private theorem binKL_contraction_quarter :
    let c : ℝ := (1 - ceW1) / (1 - ceW2)
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      binKL (ceW1 + c * (x - ceW2)) ceW1 ≤ (1 / 4 : ℝ) * binKL x ceW2 := by
  intro c
  have hw1_pos : 0 < ceW1 := by unfold ceW1; positivity
  have hw2_pos : 0 < ceW2 := by unfold ceW2; positivity
  have hw1_lt1 : ceW1 < 1 := by unfold ceW1; norm_num
  have hw2_lt1 : ceW2 < 1 := by unfold ceW2; norm_num
  have hw2_lt_w1 : ceW2 < ceW1 := by unfold ceW1 ceW2; norm_num
  have hc_pos : 0 < c := div_pos (by linarith) (by linarith)
  let y : ℝ → ℝ := fun x => ceW1 + c * (x - ceW2)
  have h1my : ∀ x, 1 - y x = c * (1 - x) := fun x => by
    dsimp only [y, c]; field_simp [ne_of_gt (sub_pos.mpr hw2_lt1)]; ring
  have hy_pos : ∀ x, 0 ≤ x → 0 < y x := fun x hx => by
    have h0 : 0 < ceW1 - c * ceW2 := by
      dsimp only [c]; rw [sub_pos, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
    dsimp only [y]; nlinarith
  let h : ℝ → ℝ := fun x => (1 / 4 : ℝ) * binKL x ceW2 - binKL (y x) ceW1
  let hp : ℝ → ℝ := fun x =>
    (1 / 4 : ℝ) * Real.log (x * (1 - ceW2) / ((1 - x) * ceW2)) -
      c * Real.log (y x * (1 - ceW1) / ((1 - y x) * ceW1))
  -- Exact derivative `h'(x) = hp x` on `(0, 1)`
  have hderiv_h : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt h (hp x) x := by
    intro x ⟨hx0, hx1⟩
    have h1mx : 0 < 1 - x := by linarith
    have hyx : 0 < y x := hy_pos x (le_of_lt hx0)
    have h1myx : 0 < 1 - y x := by rw [h1my]; positivity
    have hd_binKL : ∀ {u q : ℝ}, 0 < u → u < 1 → 0 < q → q < 1 →
        HasDerivAt (fun t => binKL t q) (Real.log (u * (1 - q) / ((1 - u) * q))) u := by
      intro u q hu0 hu1 hq0 hq1
      have h1u : 0 < 1 - u := by linarith
      have h1q : 0 < 1 - q := by linarith
      have hd1 : HasDerivAt (fun t => t * Real.log (t / q))
          (1 * Real.log (u / q) + u * ((1 / q) / (u / q))) u :=
        (hasDerivAt_id u).mul (((hasDerivAt_id u).div_const q).log (ne_of_gt (div_pos hu0 hq0)))
      have hd2 : HasDerivAt (fun t => (1 - t) * Real.log ((1 - t) / (1 - q)))
          ((-1) * Real.log ((1 - u) / (1 - q)) +
            (1 - u) * ((-1 / (1 - q)) / ((1 - u) / (1 - q)))) u := by
        have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by
          simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
        exact hsub.mul ((hsub.div_const (1 - q)).log (ne_of_gt (div_pos h1u h1q)))
      have htot := hd1.fun_add hd2
      have hval : 1 * Real.log (u / q) + u * ((1 / q) / (u / q)) +
          ((-1) * Real.log ((1 - u) / (1 - q)) +
            (1 - u) * ((-1 / (1 - q)) / ((1 - u) / (1 - q)))) =
          Real.log (u * (1 - q) / ((1 - u) * q)) := by
        have hcancel1 : u * ((1 / q) / (u / q)) = 1 := by field_simp [ne_of_gt hu0, ne_of_gt hq0]
        have hcancel2 : (1 - u) * ((-1 / (1 - q)) / ((1 - u) / (1 - q))) = -1 := by
          field_simp [ne_of_gt h1u, ne_of_gt h1q]
        rw [hcancel1, hcancel2, Real.log_div (ne_of_gt (mul_pos hu0 h1q))
          (ne_of_gt (mul_pos h1u hq0)), Real.log_mul (ne_of_gt hu0) (ne_of_gt h1q),
          Real.log_mul (ne_of_gt h1u) (ne_of_gt hq0), Real.log_div (ne_of_gt hu0) (ne_of_gt hq0),
          Real.log_div (ne_of_gt h1u) (ne_of_gt h1q)]
        ring
      rwa [hval] at htot
    have h1 := (hd_binKL hx0 hx1 hw2_pos hw2_lt1).const_mul (1 / 4 : ℝ)
    have hdy : HasDerivAt y c x := by
      have hlin := ((hasDerivAt_id x).sub_const ceW2).const_mul c
      simpa [y] using (hasDerivAt_const x ceW1).fun_add hlin
    have h2 : HasDerivAt (fun t => binKL (y t) ceW1)
        (Real.log (y x * (1 - ceW1) / ((1 - y x) * ceW1)) * c) x :=
      (hd_binKL hyx (by linarith) hw1_pos hw1_lt1).comp x hdy
    have hsub := h1.fun_sub h2
    have hrew : (1 / 4 : ℝ) * Real.log (x * (1 - ceW2) / ((1 - x) * ceW2)) -
        Real.log (y x * (1 - ceW1) / ((1 - y x) * ceW1)) * c = hp x := by
      dsimp only [hp]; ring
    rwa [hrew] at hsub
  -- Exact second derivative `hp'(x) = (ceW1 - c * ceW2 - 3 * c * x) / (4 * x * (1 - x) * y x)`
  have hderiv_hp : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt hp ((ceW1 - c * ceW2 - 3 * c * x) / (4 * x * (1 - x) * y x)) x := by
    intro x ⟨hx0, hx1⟩
    have h1mx : 0 < 1 - x := by linarith
    have hyx : 0 < y x := hy_pos x (le_of_lt hx0)
    have h1myx : 0 < 1 - y x := by rw [h1my]; positivity
    have hlog1 : HasDerivAt (fun t => Real.log (t * (1 - ceW2) / ((1 - t) * ceW2)))
        (1 / x + 1 / (1 - x)) x := by
      have hcongr : ∀ᶠ t in nhds x,
          Real.log (t * (1 - ceW2) / ((1 - t) * ceW2)) =
            Real.log t - Real.log (1 - t) + Real.log ((1 - ceW2) / ceW2) := by
        filter_upwards [IsOpen.mem_nhds isOpen_Ioo ⟨hx0, hx1⟩] with t ⟨ht0, ht1⟩
        rw [Real.log_div (ne_of_gt (mul_pos ht0 (by linarith)))
          (ne_of_gt (mul_pos (by linarith) hw2_pos)),
          Real.log_mul (ne_of_gt ht0) (ne_of_gt (by linarith)),
          Real.log_mul (ne_of_gt (by linarith)) (ne_of_gt hw2_pos),
          Real.log_div (ne_of_gt (by linarith)) (ne_of_gt hw2_pos)]
        ring
      have hd : HasDerivAt (fun t => Real.log t - Real.log (1 - t) +
          Real.log ((1 - ceW2) / ceW2)) (x⁻¹ - (-1) / (1 - x) + 0) x := by
        have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
          simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
        exact ((Real.hasDerivAt_log (ne_of_gt hx0)).fun_sub
          (hsub.log (ne_of_gt h1mx))).fun_add (hasDerivAt_const x _)
      have hval : x⁻¹ - (-1) / (1 - x) + 0 = 1 / x + 1 / (1 - x) := by
        field_simp [ne_of_gt hx0, ne_of_gt h1mx]; ring
      rw [hval] at hd
      exact hd.congr_of_eventuallyEq hcongr
    have hlog2 : HasDerivAt (fun t => Real.log (y t * (1 - ceW1) / ((1 - y t) * ceW1)))
        (c / y x + 1 / (1 - x)) x := by
      have hcongr : ∀ᶠ t in nhds x,
          Real.log (y t * (1 - ceW1) / ((1 - y t) * ceW1)) =
            Real.log (y t) - Real.log (1 - t) + Real.log ((1 - ceW1) / (c * ceW1)) := by
        filter_upwards [IsOpen.mem_nhds isOpen_Ioo ⟨hx0, hx1⟩] with t ⟨ht0, ht1⟩
        have hyt : 0 < y t := hy_pos t (le_of_lt ht0)
        rw [h1my t, Real.log_div (ne_of_gt (mul_pos hyt (by linarith)))
          (ne_of_gt (mul_pos (mul_pos hc_pos (by linarith)) hw1_pos)),
          Real.log_mul (ne_of_gt hyt) (ne_of_gt (by linarith)),
          Real.log_mul (ne_of_gt (mul_pos hc_pos (by linarith))) (ne_of_gt hw1_pos),
          Real.log_mul (ne_of_gt hc_pos) (ne_of_gt (by linarith)),
          Real.log_div (ne_of_gt (by linarith)) (ne_of_gt (mul_pos hc_pos hw1_pos)),
          Real.log_mul (ne_of_gt hc_pos) (ne_of_gt hw1_pos)]
        ring
      have hdy : HasDerivAt y c x := by
        have hlin := ((hasDerivAt_id x).sub_const ceW2).const_mul c
        simpa [y] using (hasDerivAt_const x ceW1).fun_add hlin
      have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
      have hd : HasDerivAt (fun t => Real.log (y t) - Real.log (1 - t) +
          Real.log ((1 - ceW1) / (c * ceW1))) (c / y x - (-1) / (1 - x) + 0) x :=
        ((hdy.log (ne_of_gt hyx)).fun_sub (hsub.log (ne_of_gt h1mx))).fun_add (hasDerivAt_const x _)
      have hval : c / y x - (-1) / (1 - x) + 0 = c / y x + 1 / (1 - x) := by
        field_simp [ne_of_gt hyx, ne_of_gt h1mx]; ring
      rw [hval] at hd
      exact hd.congr_of_eventuallyEq hcongr
    have htot := (hlog1.const_mul (1 / 4 : ℝ)).fun_sub (hlog2.const_mul c)
    have hval : (1 / 4 : ℝ) * (1 / x + 1 / (1 - x)) - c * (c / y x + 1 / (1 - x)) =
        (ceW1 - c * ceW2 - 3 * c * x) / (4 * x * (1 - x) * y x) := by
      have h1_eq : 1 - y x = c * (1 - x) := h1my x
      have hnum_eq : y x - 4 * c * x = ceW1 - c * ceW2 - 3 * c * x := by dsimp only [y]; ring
      have hstep : (1 / 4 : ℝ) * (1 / x + 1 / (1 - x)) - c * (c / y x + 1 / (1 - x)) =
          (1 / (4 * x * (1 - x))) - c / (y x * (1 - x)) := by
        have hcy : c / y x + 1 / (1 - x) = (c * (1 - x) + y x) / (y x * (1 - x)) := by
          field_simp [ne_of_gt hyx, ne_of_gt h1mx]
        have hsum1 : c * (1 - x) + y x = 1 := by linarith [h1_eq]
        rw [hcy, hsum1]
        field_simp [ne_of_gt hx0, ne_of_gt h1mx, ne_of_gt hyx]
        ring
      rw [hstep, ← hnum_eq]
      field_simp [ne_of_gt hx0, ne_of_gt h1mx, ne_of_gt hyx]
    rwa [hval] at htot
  -- Continuity of `h` on `[0, 1]`
  have hcont_h : ContinuousOn h (Set.Icc 0 1) := by
    have hcont_binKL : ∀ {q : ℝ}, 0 < q → q < 1 →
        ContinuousOn (fun t => binKL t q) (Set.Icc 0 1) := by
      intro q hq0 hq1
      have hrew : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          binKL t q = t * Real.log t - t * Real.log q +
            ((1 - t) * Real.log (1 - t) - (1 - t) * Real.log (1 - q)) := by
        intro t ⟨ht0, ht1⟩
        unfold binKL
        have h1 : t * Real.log (t / q) = t * Real.log t - t * Real.log q := by
          by_cases h0 : t = 0
          · simp [h0]
          · rw [Real.log_div h0 (ne_of_gt hq0)]; ring
        have h2 : (1 - t) * Real.log ((1 - t) / (1 - q)) =
            (1 - t) * Real.log (1 - t) - (1 - t) * Real.log (1 - q) := by
          by_cases h1t : 1 - t = 0
          · simp [h1t]
          · rw [Real.log_div h1t (ne_of_gt (sub_pos.mpr hq1))]; ring
        rw [h1, h2]
      refine ContinuousOn.congr ?_ hrew
      have hc1 : Continuous fun t : ℝ => t * Real.log t := Real.continuous_mul_log
      have hc2 : Continuous fun t : ℝ => (1 - t) * Real.log (1 - t) :=
        Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
      exact ((hc1.sub (continuous_id.mul continuous_const)).add
        (hc2.sub ((continuous_const.sub continuous_id).mul continuous_const))).continuousOn
    have h1 := (hcont_binKL hw2_pos hw2_lt1).const_mul (1 / 4 : ℝ)
    have hmaps : Set.MapsTo y (Set.Icc 0 1) (Set.Icc 0 1) := fun t ⟨ht0, ht1⟩ =>
      ⟨le_of_lt (hy_pos t ht0), by have := h1my t; nlinarith⟩
    have hy_cont : Continuous y := by
      dsimp only [y]; fun_prop
    exact h1.sub ((hcont_binKL hw1_pos hw1_lt1).comp hy_cont.continuousOn hmaps)
  -- Key values: `h(ceW2) = 0`, `hp(ceW2) = 0`, `h(1) > 0`
  have hw2_h : h ceW2 = 0 := by
    simp [h, y, binKL, div_self (ne_of_gt hw2_pos), div_self (ne_of_gt (sub_pos.mpr hw2_lt1)),
      div_self (ne_of_gt hw1_pos), div_self (ne_of_gt (sub_pos.mpr hw1_lt1))]
  have hw2_hp : hp ceW2 = 0 := by
    have h1 : ceW2 * (1 - ceW2) / ((1 - ceW2) * ceW2) = 1 := by
      field_simp [ne_of_gt hw2_pos, ne_of_gt (sub_pos.mpr hw2_lt1)]
    have h2 : y ceW2 * (1 - ceW1) / ((1 - y ceW2) * ceW1) = 1 := by
      have : y ceW2 = ceW1 := by simp [y]
      rw [this]; field_simp [ne_of_gt hw1_pos, ne_of_gt (sub_pos.mpr hw1_lt1)]
    simp [hp, h1, h2]
  have h1_pos : 0 < h 1 := by
    have hy1 : y 1 = 1 := by linarith [h1my 1]
    have hval : h 1 = (1 / 4 : ℝ) * Real.log (1 / ceW2) - Real.log (1 / ceW1) := by
      simp [h, hy1, binKL]
    rw [hval]
    have hl2 : Real.log (1 / ceW2) = 60 * Real.log 2 := by
      have : 1 / ceW2 = (2 : ℝ) ^ (60 : ℕ) := by unfold ceW2; rw [one_div, inv_pow, inv_inv]
      rw [this, Real.log_pow]; norm_num
    have hl1 : Real.log (1 / ceW1) = 10 * Real.log 2 := by
      have : 1 / ceW1 = (2 : ℝ) ^ (10 : ℕ) := by unfold ceW1; rw [one_div, inv_pow, inv_inv]
      rw [this, Real.log_pow]; norm_num
    rw [hl2, hl1]
    linarith [log_two_pos]
  -- Inflection point `xStar = (ceW1 - c * ceW2) / (3 * c) ∈ (ceW2, 1)`
  let xStar : ℝ := (ceW1 - c * ceW2) / (3 * c)
  have hxStar_gt : ceW2 < xStar := by
    dsimp only [xStar, c]
    rw [lt_div_iff₀ (by positivity)]
    unfold ceW1 ceW2; norm_num
  have hxStar_lt : xStar < 1 := by
    dsimp only [xStar, c]
    rw [div_lt_iff₀ (by positivity)]
    unfold ceW1 ceW2; norm_num
  have hhp_mono : MonotoneOn hp (Set.Ioo 0 xStar) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 xStar) ?_ ?_ ?_
    · exact fun t ht => (hderiv_hp t ⟨ht.1, ht.2.trans hxStar_lt⟩).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      exact (hderiv_hp t ⟨ht.1, ht.2.trans hxStar_lt⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      have ht_in : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hxStar_lt⟩
      rw [(hderiv_hp t ht_in).deriv]
      have hnum : 0 ≤ ceW1 - c * ceW2 - 3 * c * t := by
        have hlt : t < (ceW1 - c * ceW2) / (3 * c) := ht.2
        rw [lt_div_iff₀ (by positivity)] at hlt
        linarith
      have ht0 : 0 < t := ht_in.1
      have hyt : 0 < y t := hy_pos t (le_of_lt ht0)
      have h1mt : 0 < 1 - t := by linarith [ht_in.2]
      exact div_nonneg hnum (by positivity)
  have hhp_anti : AntitoneOn hp (Set.Ioo xStar 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo xStar 1) ?_ ?_ ?_
    · exact fun t ht =>
        (hderiv_hp t ⟨(hw2_pos.trans hxStar_gt).trans ht.1, ht.2⟩).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      exact (hderiv_hp t ⟨(hw2_pos.trans hxStar_gt).trans ht.1,
        ht.2⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      have ht_in : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨(hw2_pos.trans hxStar_gt).trans ht.1, ht.2⟩
      rw [(hderiv_hp t ht_in).deriv]
      have hnum : ceW1 - c * ceW2 - 3 * c * t ≤ 0 := by
        have hgt : (ceW1 - c * ceW2) / (3 * c) < t := ht.1
        rw [div_lt_iff₀ (by positivity)] at hgt
        linarith
      have ht0 : 0 < t := ht_in.1
      have hyt : 0 < y t := hy_pos t (le_of_lt ht0)
      have h1mt : 0 < 1 - t := by linarith [ht_in.2]
      exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
  -- Part A: `h x ≥ 0` on `[0, ceW2]` (`h` antitone on `[0, ceW2]`)
  have h_left : ∀ x ∈ Set.Icc (0 : ℝ) ceW2, 0 ≤ h x := by
    have hanti : AntitoneOn h (Set.Icc 0 ceW2) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 ceW2)
        (hcont_h.mono fun t ht => ⟨ht.1, ht.2.trans (le_of_lt hw2_lt1)⟩) ?_ ?_
      · intro t ht; rw [interior_Icc] at ht
        exact (hderiv_h t ⟨ht.1, ht.2.trans hw2_lt1⟩).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        rw [(hderiv_h t ⟨ht.1, ht.2.trans hw2_lt1⟩).deriv]
        have := hhp_mono ⟨ht.1, ht.2.trans hxStar_gt⟩ ⟨hw2_pos, hxStar_gt⟩ (le_of_lt ht.2)
        linarith [hw2_hp]
    intro x hx
    linarith [hanti hx ⟨le_of_lt hw2_pos, le_rfl⟩ hx.2, hw2_h]
  -- Part B: `h x ≥ 0` on `[ceW2, xStar]` (`h` monotone on `[ceW2, xStar]`)
  have h_mid : ∀ x ∈ Set.Icc ceW2 xStar, 0 ≤ h x := by
    have hmono : MonotoneOn h (Set.Icc ceW2 xStar) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc ceW2 xStar)
        (hcont_h.mono fun t ht => ⟨(le_of_lt hw2_pos).trans ht.1, ht.2.trans (le_of_lt hxStar_lt)⟩)
        ?_ ?_
      · intro t ht; rw [interior_Icc] at ht
        exact (hderiv_h t ⟨hw2_pos.trans ht.1,
          ht.2.trans hxStar_lt⟩).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        rw [(hderiv_h t ⟨hw2_pos.trans ht.1, ht.2.trans hxStar_lt⟩).deriv]
        have := hhp_mono ⟨hw2_pos, hxStar_gt⟩ ⟨hw2_pos.trans ht.1, ht.2⟩ (le_of_lt ht.1)
        linarith [hw2_hp]
    intro x hx
    linarith [hmono ⟨le_rfl, le_of_lt hxStar_gt⟩ hx hx.1, hw2_h]
  -- Part C: `h x ≥ 0` on `[xStar, 1]` (via MVT + `hhp_anti`)
  have h_right : ∀ x ∈ Set.Icc xStar 1, 0 ≤ h x := by
    intro x ⟨hx_ge, hx_le⟩
    by_cases hxe : x = xStar
    · subst hxe; exact h_mid xStar ⟨le_of_lt hxStar_gt, le_rfl⟩
    by_cases hx1 : x = 1
    · subst hx1; exact le_of_lt h1_pos
    have hx_gt : xStar < x := lt_of_le_of_ne hx_ge (Ne.symm hxe)
    have hx_lt : x < 1 := lt_of_le_of_ne hx_le hx1
    by_contra hneg
    push Not at hneg
    have hxStar_nn : 0 ≤ h xStar := h_mid xStar ⟨le_of_lt hxStar_gt, le_rfl⟩
    have hmvt1 := exists_deriv_eq_slope h hx_gt
      (hcont_h.mono fun t ht => ⟨(le_of_lt (hw2_pos.trans hxStar_gt)).trans ht.1,
        ht.2.trans (le_of_lt hx_lt)⟩)
      (fun t ht => (hderiv_h t ⟨(hw2_pos.trans hxStar_gt).trans ht.1,
        ht.2.trans hx_lt⟩).differentiableAt.differentiableWithinAt)
    obtain ⟨ξ₁, hξ₁, hslope1⟩ := hmvt1
    have hhp1 : hp ξ₁ < 0 := by
      have hd := (hderiv_h ξ₁ ⟨(hw2_pos.trans hxStar_gt).trans hξ₁.1, hξ₁.2.trans hx_lt⟩).deriv
      rw [← hd, hslope1]
      exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    have hmvt2 := exists_deriv_eq_slope h hx_lt
      (hcont_h.mono fun t ht =>
        ⟨(le_of_lt ((hw2_pos.trans hxStar_gt).trans hx_gt)).trans ht.1, ht.2⟩)
      (fun t ht => (hderiv_h t ⟨((hw2_pos.trans hxStar_gt).trans hx_gt).trans ht.1,
        ht.2⟩).differentiableAt.differentiableWithinAt)
    obtain ⟨ξ₂, hξ₂, hslope2⟩ := hmvt2
    have hhp2 : 0 < hp ξ₂ := by
      have hd := (hderiv_h ξ₂ ⟨((hw2_pos.trans hxStar_gt).trans hx_gt).trans hξ₂.1, hξ₂.2⟩).deriv
      rw [← hd, hslope2]
      exact div_pos (by linarith) (by linarith)
    have hanti_step := hhp_anti ⟨hξ₁.1, hξ₁.2.trans hx_lt⟩ ⟨hx_gt.trans hξ₂.1, hξ₂.2⟩
      (le_of_lt (hξ₁.2.trans hξ₂.1))
    linarith
  -- Combine parts A, B, C
  intro x hx0 hx1
  have hge : 0 ≤ h x := by
    by_cases h1 : x ≤ ceW2
    · exact h_left x ⟨hx0, h1⟩
    · by_cases h2 : x ≤ xStar
      · exact h_mid x ⟨le_of_not_ge h1, h2⟩
      · exact h_right x ⟨le_of_not_ge h2, hx1⟩
  dsimp only [h] at hge
  linarith

/-- Helper: `cfc f` of a real diagonal matrix is diagonal with entries `f (d i)`. -/
private theorem cfc_diagonal_eq {α : Type*} [Fintype α] [DecidableEq α]
    (f : ℝ → ℝ) (d : α → ℝ) :
    cfc f (diagonal fun i => (d i : ℂ)) = diagonal fun i => (f (d i) : ℂ) := by
  have hD : (diagonal fun i => (d i : ℂ)).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)
  ext i j
  have heig : Matrix.toEuclideanLin (diagonal fun k => (d k : ℂ))
      (EuclideanSpace.single j (1 : ℂ)) =
      (d j : ℂ) • EuclideanSpace.single j (1 : ℂ) := by
    ext k
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
      EuclideanSpace.single, PiLp.smul_apply, smul_eq_mul, PiLp.ofLp_single]
    by_cases hkj : k = j <;> simp [hkj]
  have hcfc := hD.toEuclideanLin_cfc_apply_of_apply_eq_smul f heig
  have hentry := congrArg (fun v : EuclideanSpace ℂ α => v.ofLp i) hcfc
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    EuclideanSpace.single, PiLp.smul_apply, smul_eq_mul, PiLp.ofLp_single, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hentry
  rw [hentry, Matrix.diagonal_apply]
  by_cases hij : i = j <;> simp [hij]

/-- Helper: exact `relativeEntropyReal` between two diagonal matrices with nonnegative first
diagonal and strictly positive second diagonal. -/
private theorem relativeEntropyReal_diagonal_eq {α : Type*} [Fintype α] [DecidableEq α]
    {p q : α → ℝ} (hq : ∀ a, 0 < q a) :
    relativeEntropyReal (diagonal fun a => (p a : ℂ)) (diagonal fun a => (q a : ℂ)) =
      ∑ a : α, (p a * Real.log (p a) - p a * Real.log (q a)) := by
  have _ := hq
  unfold relativeEntropyReal
  rw [cfc_diagonal_eq Real.log p, cfc_diagonal_eq Real.log q]
  rw [Matrix.mul_sub, diagonal_mul_diagonal, diagonal_mul_diagonal, trace_sub, trace_diagonal,
    trace_diagonal, Complex.sub_re, Complex.re_sum, Complex.re_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]

/-- Relative-entropy contraction `S_bits(ceRankTwoChannel(τ) ‖ ceSigma) ≤ (1/4) S_bits(τ ‖ ceSigma)`
for every 2-qubit density matrix `τ`. -/
private theorem ceRankTwoChannel_hasRelEntropyContraction :
    HasRelEntropyContraction ceRankTwoChannel ceSigma (1 / 4) := by
  refine ⟨ceRankTwoChannel_fixes_sigma, fun τ hτ => ?_⟩
  rw [relativeEntropyBits_of_supportLE (supportLE_of_posDef posDef_ceSigma),
    relativeEntropyBits_of_supportLE (supportLE_of_posDef posDef_ceSigma),
    ← WithTop.coe_mul, WithTop.coe_le_coe]
  rw [relativeEntropyBitsReal_eq_div_log_two, relativeEntropyBitsReal_eq_div_log_two,
    ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt log_two_pos)
  set x : ℝ := (τ b10 b10).re
  have hx_im : (τ b10 b10).im = 0 :=
    (Complex.nonneg_iff.mp (hτ.posSemidef.diag_nonneg (i := b10))).2.symm
  have hx_eq : τ b10 b10 = (x : ℂ) := Complex.ext rfl hx_im
  have hx0 : 0 ≤ x := (Complex.nonneg_iff.mp (hτ.posSemidef.diag_nonneg (i := b10))).1
  have hx1 : x ≤ 1 := by
    have htr : ∑ b : Fin 2 → Bool, (τ b b).re = 1 := by
      have := congrArg Complex.re hτ.trace_eq_one
      simpa [Matrix.trace, Matrix.diag] using this
    rw [← htr]
    exact Finset.single_le_sum
      (fun b _ => (Complex.nonneg_iff.mp (hτ.posSemidef.diag_nonneg (i := b))).1)
      (Finset.mem_univ b10)
  -- Step 1: lower bound `binKL x ceW2 ≤ relativeEntropyReal τ ceSigma` via 2-outcome channel
  let Φind : QuantumChannel (Fin 2 → Bool) Bool :=
    { numKraus := 4
      kraus := fun k =>
        let b := fin4ToTwoBool k
        Matrix.single (decide (b = b10)) b 1
      trace_preserving := by
        rw [← fin4ToTwoBool.symm.sum_comp]
        simp only [Equiv.apply_symm_apply]
        ext i j
        simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single,
          Matrix.one_apply]
        rw [Finset.sum_eq_single i]
        · by_cases hij : i = j
          · subst hij; rw [Finset.sum_eq_single (decide (i = b10))] <;> simp
          · simp only [hij, ↓reduceIte]
            refine Finset.sum_eq_zero fun r _ => ?_
            have : ¬ (decide (i = b10) = r ∧ i = j) := fun h => hij h.2
            simp [this]
        · intro b _ hb
          refine Finset.sum_eq_zero fun r _ => ?_
          have : ¬ (decide (b = b10) = r ∧ b = i) := fun h => hb h.2
          simp [this]
        · intro h; exact absurd (Finset.mem_univ i) h }
  have hΦind_apply : ∀ ω : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ, IsDensityMatrix ω →
      Φind.apply ω = diagonal fun flag : Bool => if flag then ω b10 b10 else 1 - ω b10 b10 := by
    intro ω hω
    rw [QuantumChannel.apply_eq_sum]
    unfold Φind
    change (∑ k : Fin 4,
      Matrix.single (decide (fin4ToTwoBool k = b10)) (fin4ToTwoBool k) 1 * ω *
      (Matrix.single (decide (fin4ToTwoBool k = b10)) (fin4ToTwoBool k) 1)ᴴ) = _
    rw [← fin4ToTwoBool.symm.sum_comp]
    simp only [Equiv.apply_symm_apply]
    ext a c
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply,
      Matrix.diagonal_apply]
    have hterm : ∀ b : Fin 2 → Bool,
        ∑ r : Fin 2 → Bool,
          (∑ s : Fin 2 → Bool, (if decide (b = b10) = a ∧ b = s then (1 : ℂ) else 0) * ω s r) *
          star (if decide (b = b10) = c ∧ b = r then (1 : ℂ) else 0) =
        if decide (b = b10) = a ∧ decide (b = b10) = c then ω b b else 0 := by
      intro b
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single b]
        · by_cases ha : decide (b = b10) = a <;> by_cases hc : decide (b = b10) = c <;>
            simp [ha, hc]
        · intro s _ hs; simp [Ne.symm hs]
        · intro h; exact absurd (Finset.mem_univ b) h
      · intro r _ hr; simp [Ne.symm hr]
      · intro h; exact absurd (Finset.mem_univ b) h
    simp_rw [hterm]
    by_cases hac : a = c
    · subst hac
      cases a
      · simp only [↓reduceIte, Bool.false_eq_true]
        have htr : ∑ b : Fin 2 → Bool, ω b b = 1 := hω.trace_eq_one
        have hsplit := Finset.add_sum_erase Finset.univ (fun b => ω b b) (Finset.mem_univ b10)
        have hsum_f : ∑ b : Fin 2 → Bool, (if decide (b = b10) = false then ω b b else 0) =
            ∑ b ∈ Finset.univ.erase b10, ω b b := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b10)]
          simp only [↓reduceIte, decide_true, Bool.true_eq_false, zero_add]
          refine Finset.sum_congr rfl fun b hb => ?_
          simp [(Finset.mem_erase.mp hb).1]
        have hsimp_eq : (∑ b : Fin 2 → Bool,
            if decide (b = b10) = false ∧ decide (b = b10) = false then ω b b else 0) =
            ∑ b : Fin 2 → Bool, if decide (b = b10) = false then ω b b else 0 :=
          Finset.sum_congr rfl fun b _ => by simp
        rw [hsimp_eq, hsum_f]
        exact eq_sub_of_add_eq' (by rwa [htr] at hsplit)
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single b10]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ b10) h
    · simp only [hac, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ => ?_
      have : ¬ (decide (b = b10) = a ∧ decide (b = b10) = c) :=
        fun ⟨h1, h2⟩ => hac (h1.symm.trans h2)
      simp [this]
  have hlow : binKL x ceW2 ≤ relativeEntropyReal τ ceSigma := by
    have hdp := relativeEntropy_apply_le Φind hτ.posSemidef isDensityMatrix_ceSigma.posSemidef
    have hσ_pos : (Φind.apply ceSigma).PosDef := by
      rw [hΦind_apply ceSigma isDensityMatrix_ceSigma]
      refine Matrix.posDef_diagonal_iff.mpr fun flag => ?_
      have h10 : ceSigma b10 b10 = (ceW2 : ℂ) := by simp [ceSigma, ceWeight, b10]
      cases flag
      · simp only [h10, ↓reduceIte, Bool.false_eq_true]
        exact_mod_cast (show (0 : ℝ) < 1 - ceW2 by unfold ceW2; norm_num)
      · simp only [h10, ↓reduceIte]
        exact_mod_cast (show (0 : ℝ) < ceW2 by unfold ceW2; positivity)
    rw [relativeEntropy_of_supportLE (supportLE_of_posDef hσ_pos),
      relativeEntropy_of_supportLE (supportLE_of_posDef posDef_ceSigma),
      WithTop.coe_le_coe] at hdp
    have h1 : Φind.apply τ = diagonal fun flag : Bool =>
        ((if flag then x else 1 - x : ℝ) : ℂ) := by
      rw [hΦind_apply τ hτ, hx_eq]
      congr 1; funext flag; cases flag <;> simp
    have h2 : Φind.apply ceSigma = diagonal fun flag : Bool =>
        ((if flag then ceW2 else 1 - ceW2 : ℝ) : ℂ) := by
      rw [hΦind_apply ceSigma isDensityMatrix_ceSigma]
      have h10 : ceSigma b10 b10 = (ceW2 : ℂ) := by simp [ceSigma, ceWeight, b10]
      congr 1; funext flag; cases flag <;> simp [h10]
    rw [h1, h2, relativeEntropyReal_diagonal_eq
      (fun flag => by cases flag <;> unfold ceW2 <;> norm_num)] at hdp
    have hkl : ∑ flag : Bool, ((if flag then x else 1 - x) * Real.log (if flag then x else 1 - x) -
        (if flag then x else 1 - x) * Real.log (if flag then ceW2 else 1 - ceW2)) =
        binKL x ceW2 := by
      rw [Fintype.sum_bool]
      unfold binKL
      simp only [↓reduceIte, Bool.false_eq_true]
      have hw2_pos : 0 < ceW2 := by unfold ceW2; positivity
      have h1w2_pos : 0 < 1 - ceW2 := by unfold ceW2; norm_num
      have ht1 : x * Real.log (x / ceW2) = x * Real.log x - x * Real.log ceW2 := by
        by_cases h0 : x = 0
        · simp [h0]
        · rw [Real.log_div h0 (ne_of_gt hw2_pos)]; ring
      have ht2 : (1 - x) * Real.log ((1 - x) / (1 - ceW2)) =
          (1 - x) * Real.log (1 - x) - (1 - x) * Real.log (1 - ceW2) := by
        by_cases h0 : 1 - x = 0
        · simp [h0]
        · rw [Real.log_div h0 (ne_of_gt h1w2_pos)]; ring
      rw [ht1, ht2]
    linarith
  -- Step 2: exact evaluation of `relativeEntropyReal (ceRankTwoChannel.apply τ) ceSigma`
  let c : ℝ := (1 - ceW1) / (1 - ceW2)
  let y : ℝ := ceW1 + c * (x - ceW2)
  have hc_pos : 0 < c := by dsimp only [c]; unfold ceW1 ceW2; norm_num
  have h1my : 1 - y = c * (1 - x) := by
    have hne : (1 - ceW2 : ℝ) ≠ 0 := by unfold ceW2; norm_num
    dsimp only [y, c]; field_simp [hne]; ring
  have hy_pos : 0 < y := by
    have h0 : 0 < ceW1 - c * ceW2 := by
      dsimp only [c]; unfold ceW1 ceW2; norm_num
    dsimp only [y]; nlinarith
  have hhigh : relativeEntropyReal (ceRankTwoChannel.apply τ) ceSigma = binKL y ceW1 := by
    rw [ceRankTwoChannel_apply_of_density hτ, hx_eq]
    have hdiag : (diagonal fun a : Fin 2 → Bool =>
        (if a = b01 then (x : ℂ) else 0) + (1 - (x : ℂ)) * (ceWeight' a : ℂ)) =
        diagonal fun a : Fin 2 → Bool =>
          (((if a = b01 then y else ((1 - y) / (1 - ceW1)) * ceWeight a : ℝ) : ℂ)) := by
      congr 1; funext a
      have hne1 : (1 - ceW1 : ℝ) ≠ 0 := by unfold ceW1; norm_num
      have hne2 : (1 - ceW2 : ℝ) ≠ 0 := by unfold ceW2; norm_num
      by_cases ha : a = b01
      · subst ha
        simp only [↓reduceIte]
        have hreal : x + (1 - x) * ceWeight' b01 = y := by
          dsimp only [y, c, ceWeight']
          have hw : ceWeight b01 = ceW1 := by simp [ceWeight, b01]
          simp only [↓reduceIte, hw]
          field_simp [hne2]; ring
        have := congrArg Complex.ofReal hreal
        simpa using this
      · simp only [ha, ↓reduceIte, zero_add]
        have hreal : (1 - x) * ceWeight' a = (1 - y) / (1 - ceW1) * ceWeight a := by
          rw [h1my]
          dsimp only [c, ceWeight']
          simp only [ha, ↓reduceIte, sub_zero]
          field_simp [hne1, hne2]
        have := congrArg Complex.ofReal hreal
        simpa using this
    rw [hdiag]
    unfold ceSigma
    rw [relativeEntropyReal_diagonal_eq ceWeight_pos]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b01)]
    have hw1_pos : 0 < ceW1 := by unfold ceW1; positivity
    have h1w1_pos : 0 < 1 - ceW1 := by unfold ceW1; norm_num
    have hb01_w : ceWeight b01 = ceW1 := by simp [ceWeight, b01]
    have hfirst : (if b01 = b01 then y else (1 - y) / (1 - ceW1) * ceWeight b01) *
          Real.log (if b01 = b01 then y else (1 - y) / (1 - ceW1) * ceWeight b01) -
        (if b01 = b01 then y else (1 - y) / (1 - ceW1) * ceWeight b01) *
          Real.log (ceWeight b01) = y * Real.log (y / ceW1) := by
      simp only [↓reduceIte, hb01_w, Real.log_div (ne_of_gt hy_pos) (ne_of_gt hw1_pos)]
      ring
    have hrest : ∑ a ∈ Finset.univ.erase b01,
        ((if a = b01 then y else (1 - y) / (1 - ceW1) * ceWeight a) *
          Real.log (if a = b01 then y else (1 - y) / (1 - ceW1) * ceWeight a) -
        (if a = b01 then y else (1 - y) / (1 - ceW1) * ceWeight a) *
          Real.log (ceWeight a)) = (1 - y) * Real.log ((1 - y) / (1 - ceW1)) := by
      have hsum_w : ∑ a ∈ Finset.univ.erase b01, ceWeight a = 1 - ceW1 := by
        have h := Finset.add_sum_erase Finset.univ ceWeight (Finset.mem_univ b01)
        rw [sum_ceWeight, hb01_w] at h
        linarith
      by_cases hy1 : 1 - y = 0
      · have h0 : ∀ a ∈ Finset.univ.erase b01,
            (if a = b01 then y else (1 - y) / (1 - ceW1) * ceWeight a) *
              Real.log (if a = b01 then y else (1 - y) / (1 - ceW1) * ceWeight a) -
            (if a = b01 then y else (1 - y) / (1 - ceW1) * ceWeight a) *
              Real.log (ceWeight a) = 0 := fun a ha => by
          simp [(Finset.mem_erase.mp ha).1, hy1]
        rw [Finset.sum_eq_zero h0, hy1, zero_mul]
      · have h1my_pos : 0 < 1 - y :=
          lt_of_le_of_ne (by rw [h1my]; nlinarith) (Ne.symm hy1)
        have hterm : ∀ a ∈ Finset.univ.erase b01,
            (if a = b01 then y else (1 - y) / (1 - ceW1) * ceWeight a) *
              Real.log (if a = b01 then y else (1 - y) / (1 - ceW1) * ceWeight a) -
            (if a = b01 then y else (1 - y) / (1 - ceW1) * ceWeight a) *
              Real.log (ceWeight a) =
            ceWeight a * (((1 - y) / (1 - ceW1)) * Real.log ((1 - y) / (1 - ceW1))) :=
          fun a ha => by
          simp only [(Finset.mem_erase.mp ha).1, ↓reduceIte]
          rw [Real.log_mul (ne_of_gt (div_pos h1my_pos h1w1_pos)) (ne_of_gt (ceWeight_pos a))]
          ring
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum_w]
        field_simp [ne_of_gt h1w1_pos]
    rw [hfirst, hrest]; rfl
  -- Step 3: combine with `binKL_contraction_quarter`
  rw [hhigh]
  exact (binKL_contraction_quarter x hx0 hx1).trans (by linarith)

private def ceTwoBoolProcess : TrailingProcess (Fin 2 → Bool) 1 :=
  { numOutcomes := 2
    povm :=
      { effect := fun k => diagonal fun f =>
          if (k.1 = 0 ∧ f 0 = b01) ∨ (k.1 = 1 ∧ f 0 ≠ b01) then 1 else 0
        posSemidef := fun k => Matrix.posSemidef_diagonal_iff.mpr fun f => by
          split_ifs <;> norm_num
        sum_effect := by
          rw [Fin.sum_univ_two]
          ext f g
          by_cases hfg : f = g
          · subst hfg; by_cases h : f 0 = b01 <;> simp [h]
          · simp [Matrix.diagonal_apply_ne _ hfg, Matrix.one_apply_ne hfg] }
    readout := fun k => if k.1 = 0 then 1 else 0 }

private def ceTwoBoolIdx0 : Fin ceTwoBoolProcess.numOutcomes := ⟨0, by simp [ceTwoBoolProcess]⟩
private def ceTwoBoolIdx1 : Fin ceTwoBoolProcess.numOutcomes := ⟨1, by simp [ceTwoBoolProcess]⟩

private theorem ceTwoBoolProcess_prob0 (M : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) :
    ceTwoBoolProcess.prob (tensorProdMatrix fun _ : Fin 1 => M) ceTwoBoolIdx0 = (M b01 b01).re := by
  rw [TrailingProcess.prob_eq_densityProb]
  unfold POVM.densityProb
  simp only [ceTwoBoolProcess, ceTwoBoolIdx0, Matrix.trace, Matrix.diag, Matrix.diagonal_mul,
    tensorProdMatrix_apply, Fin.prod_univ_one]
  let e1 : (Fin 1 → Fin 2 → Bool) ≃ (Fin 2 → Bool) := Equiv.funUnique (Fin 1) (Fin 2 → Bool)
  rw [← e1.symm.sum_comp, Complex.re_sum]
  rw [Finset.sum_eq_single b01]
  · simp [e1]
  · intro b _ hb; simp [e1, hb]
  · intro h; exact absurd (Finset.mem_univ b01) h

private theorem ceTwoBoolProcess_sum_prob
    {τ : Matrix (Fin 1 → Fin 2 → Bool) (Fin 1 → Fin 2 → Bool) ℂ}
    (hτ : IsDensityMatrix τ) :
    ceTwoBoolProcess.prob τ ceTwoBoolIdx0 + ceTwoBoolProcess.prob τ ceTwoBoolIdx1 = 1 := by
  have h := ceTwoBoolProcess.sum_prob hτ
  have hcard : (Finset.univ : Finset (Fin ceTwoBoolProcess.numOutcomes)) =
      {ceTwoBoolIdx0, ceTwoBoolIdx1} := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
      Fin.ext_iff, ceTwoBoolIdx0, ceTwoBoolIdx1]
    have hk : k.1 < 2 := k.2
    omega
  have hne : ceTwoBoolIdx0 ≠ ceTwoBoolIdx1 := by
    intro heq; have := congrArg Fin.val heq; simp [ceTwoBoolIdx0, ceTwoBoolIdx1] at this
  rw [hcard, Finset.sum_pair hne] at h
  exact h

/-- **Counterexample for the `M` denominator in Theorem 6 (`main.tex:958`) with a non-unital fixed
point**: on `M = 2` qubits with `L = 1`, `U_1 = I` (which preserves `ceSigma`), `Λ = Ξ = id`,
`𝒩 = ceRankTwoChannel` (with `HasRelEntropyContraction 𝒩 ceSigma (1/4)`), and `N = 1`, measuring
`{|b01⟩⟨b01|, I - |b01⟩⟨b01|}` achieves `(δ = 1/4, ε = 1/100)`-accuracy on
`{|b10⟩⟨b10|, |b00⟩⟨b00|}` and `{|b10⟩⟨b10|}` (`D_𝕆 = 1 > 2δ`), while
`(1 - 2ε)² / (2 ln 2 · 2 · (1/4)^1) > 1 = N`. -/
theorem counterexample_thm6_nonunital_M_denominator :
    ∃ (S : QEMStrategy (Fin 2 → Bool) 1)
      (circuits : Fin 1 → LayeredCircuitCopy (Fin 2 → Bool) 1)
      (σ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
      (states observables : Set (Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ))
      (ρ τ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ),
      IsDensityMatrix σ ∧ σ.PosDef ∧
      (∀ n, S.noise n = (circuits n).effectiveNoise) ∧
      (∀ n l, ((circuits n).preChannel l).apply σ = σ ∧
              ((circuits n).postChannel l).apply σ = σ ∧
              (QuantumChannel.ofUnitary ((circuits n).unitary l)).apply σ = σ ∧
              HasRelEntropyContraction ((circuits n).noiseLayer l) σ (1 / 4)) ∧
      IsDensityMatrix ρ ∧ IsDensityMatrix τ ∧ ρ ∈ states ∧ τ ∈ states ∧
      S.AchievesAccuracy states observables (1 / 4) (1 / 100) ∧
      2 * (1 / 4 : ℝ) < obsDistinguishability observables ρ τ ∧
      (1 : ℝ) < (1 - 2 * (1 / 100 : ℝ)) ^ 2 /
        (2 * Real.log 2 * (2 : ℝ) * (1 / 4 : ℝ) ^ (1 : ℕ)) := by
  let ρ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ := diagonal fun a => if a = b10 then 1 else 0
  let τ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ := diagonal fun a => if a = b00 then 1 else 0
  have hρ : IsDensityMatrix ρ :=
    ⟨Matrix.posSemidef_diagonal_iff.mpr fun a => by split_ifs <;> norm_num,
      by simp [ρ, trace_diagonal]⟩
  have hτ : IsDensityMatrix τ :=
    ⟨Matrix.posSemidef_diagonal_iff.mpr fun a => by split_ifs <;> norm_num,
      by simp [τ, trace_diagonal]⟩
  let C : LayeredCircuitCopy (Fin 2 → Bool) 1 :=
    { unitary := fun _ => 1, preChannel := fun _ => QuantumChannel.id,
      postChannel := fun _ => QuantumChannel.id, noiseLayer := fun _ => ceRankTwoChannel }
  have hC_eff : ∀ ω : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ,
      C.effectiveNoise.apply ω = ceRankTwoChannel.apply ω := fun ω => by
    rw [LayeredCircuitCopy.effectiveNoise_eq_comp, LayeredCircuitCopy.noisyCircuit_eq_compChain,
      LayeredCircuitCopy.idealUnitaryInv_eq_compChain, QuantumChannel.apply_comp,
      QuantumChannel.apply_compChain_succ, QuantumChannel.compChain_zero, QuantumChannel.apply_id,
      QuantumChannel.apply_compChain_succ, QuantumChannel.compChain_zero, QuantumChannel.apply_id]
    simp [LayeredCircuitCopy.singleLayer_eq_comp, C, QuantumChannel.apply_ofUnitary]
  let S : QEMStrategy (Fin 2 → Bool) 1 :=
    { noise := fun _ => C.effectiveNoise, process := fun _ => ceTwoBoolProcess }
  have hAρ : expVal ρ ρ = 1 := by
    simp [expVal_eq_trace_re, ρ, diagonal_mul_diagonal, trace_diagonal]
  have hAτ : expVal ρ τ = 0 := by
    have hne : b00 ≠ b10 := fun h => by have := congrFun h 0; simp [b10, b00] at this
    simp [expVal_eq_trace_re, ρ, τ, diagonal_mul_diagonal, trace_diagonal, hne]
  refine ⟨S, fun _ => C, ceSigma, {ρ, τ}, {ρ}, ρ, τ,
    isDensityMatrix_ceSigma, posDef_ceSigma, fun _ => rfl,
    fun _ _ => ⟨QuantumChannel.apply_id _, QuantumChannel.apply_id _,
      by simp [C, QuantumChannel.apply_ofUnitary], ceRankTwoChannel_hasRelEntropyContraction⟩,
    hρ, hτ, Or.inl rfl, Or.inr rfl, ?_, ?_, ?_⟩
  · intro ω hω A hA
    have hAA : A = ρ := hA; subst hAA
    rcases hω with rfl | rfl
    · rw [hAρ]
      have hdist : S.distortedState ρ =
          tensorProdMatrix fun _ : Fin 1 => ceRankTwoChannel.apply ρ := by
        simp [QEMStrategy.distortedState_eq_tensorProd, S, hC_eff]
      rw [hdist]
      change 1 - 1 / 100 ≤ ceTwoBoolProcess.probWithin
        (tensorProdMatrix fun _ : Fin 1 => ceRankTwoChannel.apply ρ) 1 (1 / 4)
      rw [TrailingProcess.probWithin_eq_sum]
      have h0mem : ceTwoBoolIdx0 ∈ Finset.univ.filter
          (fun k : Fin ceTwoBoolProcess.numOutcomes =>
            |1 - ceTwoBoolProcess.readout k| ≤ 1 / 4) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp only [ceTwoBoolProcess, ceTwoBoolIdx0]; norm_num⟩
      have hdm := isDensityMatrix_tensorProdMatrix fun _ : Fin 1 =>
        ceRankTwoChannel.apply_isDensityMatrix hρ
      have hge := Finset.single_le_sum (fun k _ => ceTwoBoolProcess.prob_nonneg hdm.posSemidef k)
        h0mem
      have hval : ceTwoBoolProcess.prob
          (tensorProdMatrix fun _ : Fin 1 => ceRankTwoChannel.apply ρ) ceTwoBoolIdx0 = 1 := by
        rw [ceTwoBoolProcess_prob0, ceRankTwoChannel_apply_of_density hρ]; simp [ρ]
      linarith
    · rw [hAτ]
      have hdist : S.distortedState τ =
          tensorProdMatrix fun _ : Fin 1 => ceRankTwoChannel.apply τ := by
        simp [QEMStrategy.distortedState_eq_tensorProd, S, hC_eff]
      rw [hdist]
      change 1 - 1 / 100 ≤ ceTwoBoolProcess.probWithin
        (tensorProdMatrix fun _ : Fin 1 => ceRankTwoChannel.apply τ) 0 (1 / 4)
      rw [TrailingProcess.probWithin_eq_sum]
      have h1mem : ceTwoBoolIdx1 ∈ Finset.univ.filter
          (fun k : Fin ceTwoBoolProcess.numOutcomes =>
            |0 - ceTwoBoolProcess.readout k| ≤ 1 / 4) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp only [ceTwoBoolProcess, ceTwoBoolIdx1]; norm_num⟩
      have hdm := isDensityMatrix_tensorProdMatrix fun _ : Fin 1 =>
        ceRankTwoChannel.apply_isDensityMatrix hτ
      have hge := Finset.single_le_sum (fun k _ => ceTwoBoolProcess.prob_nonneg hdm.posSemidef k)
        h1mem
      have hsum1 := ceTwoBoolProcess_sum_prob hdm
      have hne : b10 ≠ b00 := fun h => by have := congrFun h 0; simp [b10, b00] at this
      have hval0 : ceTwoBoolProcess.prob
          (tensorProdMatrix fun _ : Fin 1 => ceRankTwoChannel.apply τ) ceTwoBoolIdx0 =
          ceWeight' b01 := by
        rw [ceTwoBoolProcess_prob0, ceRankTwoChannel_apply_of_density hτ]; simp [τ, hne]
      have hw'_le : ceWeight' b01 ≤ 1 / 100 := by
        unfold ceWeight' ceWeight ceW1 ceW2; simp [b01]; norm_num
      linarith
  · rw [obsDistinguishability_eq_sSup]
    have hset : { r : ℝ | ∃ A ∈ ({ρ} : Set _), r = |expVal A ρ - expVal A τ| } = {1} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨A, rfl, rfl⟩; rw [hAρ, hAτ]; norm_num
      · rintro rfl; refine ⟨ρ, rfl, ?_⟩; rw [hAρ, hAτ]; norm_num
    rw [hset, csSup_singleton]; norm_num
  · have hlog_pos : 0 < Real.log 2 := log_two_pos
    have hlog_lt : Real.log 2 < 4 / 5 := by
      have h1 : (2 : ℝ) < (1 + 1 / 5 : ℝ) ^ (4 : ℕ) := by norm_num
      have h2 : (1 + 1 / 5 : ℝ) ^ (4 : ℕ) ≤ Real.exp (1 / 5) ^ (4 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 5 : ℝ)]) 4
      rw [← Real.exp_nat_mul] at h2
      have hlt := Real.log_lt_log (by norm_num) (lt_of_lt_of_le h1 h2)
      rw [Real.log_exp] at hlt
      linarith
    rw [lt_div_iff₀ (by positivity)]
    linarith

/-- **Counterexample for Theorem 6 without requiring `𝒰_l(σ_n) = σ_n` (`main.tex:942, 958`)**:
using the same 2-qubit rank-2 channel `ceRankTwoChannel` (with `ξ = 1/4`, fixed point `ceSigma`,
and `λ_min(ceSigma) = 2⁻⁶⁰`) and `L = 10` layers of the swap unitary `U` exchanging `b01 ↔ b10`
(which does NOT preserve `ceSigma`), `N = 1` sample achieves `(δ = 1/4, ε = 1/100)`-accuracy on
`{|b01⟩⟨b01|, |b00⟩⟨b00|}` (`D_𝕆 = 1 > 2δ`), violating Theorem 6 EVEN AFTER replacing `M` by the
repaired upper bound `Smax = log₂(1 / λ_min(ceSigma)) = 60`. -/
theorem counterexample_thm6_nonunital_noncommuting_unitary :
    ∃ (S : QEMStrategy (Fin 2 → Bool) 1)
      (circuits : Fin 1 → LayeredCircuitCopy (Fin 2 → Bool) 10)
      (σ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
      (states observables : Set (Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ))
      (ρ τ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ),
      IsDensityMatrix σ ∧ σ.PosDef ∧
      (∀ ω, IsDensityMatrix ω → relativeEntropyBitsReal ω σ ≤ 60) ∧
      (∀ n, S.noise n = (circuits n).effectiveNoise) ∧
      (∀ n l, ((circuits n).preChannel l).apply σ = σ ∧
              ((circuits n).postChannel l).apply σ = σ ∧
              HasRelEntropyContraction ((circuits n).noiseLayer l) σ (1 / 4)) ∧
      IsDensityMatrix ρ ∧ IsDensityMatrix τ ∧ ρ ∈ states ∧ τ ∈ states ∧
      S.AchievesAccuracy states observables (1 / 4) (1 / 100) ∧
      2 * (1 / 4 : ℝ) < obsDistinguishability observables ρ τ ∧
      (1 : ℝ) < (1 - 2 * (1 / 100 : ℝ)) ^ 2 /
        (2 * Real.log 2 * (60 : ℝ) * (1 / 4 : ℝ) ^ (10 : ℕ)) := by
  -- Swap involution `sw` exchanging `b01 ↔ b10` and fixing `b00, b11`
  let sw : (Fin 2 → Bool) → (Fin 2 → Bool) := fun b =>
    if b = b01 then b10 else if b = b10 then b01 else b
  have hsw_invol : ∀ b, sw (sw b) = b := fun b => by
    have hne : b01 ≠ b10 := fun h => by have := congrFun h 0; simp [b01, b10] at this
    dsimp only [sw]
    by_cases h1 : b = b01
    · subst h1; simp [hne.symm]
    · by_cases h2 : b = b10
      · subst h2; simp [h1]
      · simp [h1, h2]
  let Umat : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
    Matrix.of fun a b => if a = sw b then 1 else 0
  have hU_herm : Umatᴴ = Umat := by
    ext a b
    simp only [Matrix.conjTranspose_apply, Umat, Matrix.of_apply]
    have hiff : b = sw a ↔ a = sw b :=
      ⟨fun h => by rw [h, hsw_invol], fun h => by rw [h, hsw_invol]⟩
    rw [if_congr hiff rfl rfl]
    split_ifs <;> simp
  have hU_sq : Umat * Umat = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Umat, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (sw b)]
    · by_cases hab : a = b
      · subst hab; simp [hsw_invol]
      · have hne : a ≠ sw (sw b) := by rwa [hsw_invol]
        simp [hab, hne]
    · intro c _ hc; simp [hc]
    · intro h; exact absurd (Finset.mem_univ (sw b)) h
  let U : unitaryGroup (Fin 2 → Bool) ℂ :=
    ⟨Umat, Matrix.mem_unitaryGroup_iff.mpr
      (by rw [Matrix.star_eq_conjTranspose, hU_herm]; exact hU_sq)⟩
  have hU_apply_diag : ∀ d : (Fin 2 → Bool) → ℂ,
      (QuantumChannel.ofUnitary U).apply (diagonal d) = diagonal (fun a => d (sw a)) := fun d => by
    rw [QuantumChannel.apply_ofUnitary]
    change Umat * diagonal d * Umatᴴ = diagonal fun a => d (sw a)
    rw [hU_herm]
    ext a b
    simp only [Matrix.mul_apply, Umat, Matrix.of_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single (sw b)]
    · rw [Finset.sum_eq_single (sw b)]
      · by_cases hab : a = b
        · subst hab; simp [hsw_invol]
        · have hne : a ≠ sw (sw b) := by rwa [hsw_invol]
          simp [hab, hne]
      · intro r _ hr; simp [hr]
      · intro h; exact absurd (Finset.mem_univ (sw b)) h
    · intro c _ hc
      simp only [hc, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ (sw b)) h
  let C : LayeredCircuitCopy (Fin 2 → Bool) 10 :=
    { unitary := fun _ => U, preChannel := fun _ => QuantumChannel.id,
      postChannel := fun _ => QuantumChannel.id, noiseLayer := fun _ => ceRankTwoChannel }
  -- Since `U^2 = 1` and `L = 10` is even, `C.idealUnitaryInv.apply ω = ω`
  have hU_inv_step : ∀ ω, (QuantumChannel.ofUnitary (star U)).apply
      ((QuantumChannel.ofUnitary (star U)).apply ω) = ω := fun ω => by
    simp only [QuantumChannel.apply_ofUnitary, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      conjTranspose_conjTranspose]
    change Umatᴴ * (Umatᴴ * ω * Umat) * Umat = ω
    rw [hU_herm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU_sq, Matrix.one_mul,
      Matrix.mul_assoc, hU_sq, Matrix.mul_one]
  have hinv_id : ∀ ω, C.idealUnitaryInv.apply ω = ω := fun ω => by
    have hstep : ∀ k : ℕ, (QuantumChannel.compChain fun _ : Fin (2 * k) =>
        QuantumChannel.ofUnitary (star U)).apply ω = ω := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        change (QuantumChannel.compChain fun _ : Fin ((2 * k + 1) + 1) =>
          QuantumChannel.ofUnitary (star U)).apply ω = ω
        rw [QuantumChannel.apply_compChain_succ, QuantumChannel.apply_compChain_succ]
        exact (hU_inv_step _).trans ih
    exact hstep 5
  let ρ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ := diagonal fun a => if a = b01 then 1 else 0
  let τ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ := diagonal fun a => if a = b00 then 1 else 0
  have hρ : IsDensityMatrix ρ :=
    ⟨Matrix.posSemidef_diagonal_iff.mpr fun a => by split_ifs <;> norm_num,
      by simp [ρ, trace_diagonal]⟩
  have hτ : IsDensityMatrix τ :=
    ⟨Matrix.posSemidef_diagonal_iff.mpr fun a => by split_ifs <;> norm_num,
      by simp [τ, trace_diagonal]⟩
  have hne0110 : b10 ≠ b01 := fun h => by have := congrFun h 0; simp [b01, b10] at this
  have hsw10 : sw b10 = b01 := by simp only [sw, hne0110, ↓reduceIte]
  have hsw01 : sw b01 = b10 := by simp only [sw, ↓reduceIte]
  -- Each layer fixes `ρ = |b01⟩⟨b01|`!
  have hlayer_ρ : ∀ l : Fin 10, (C.singleLayer l).apply ρ = ρ := fun l => by
    simp only [LayeredCircuitCopy.singleLayer_eq_comp, QuantumChannel.apply_comp, C,
      QuantumChannel.apply_id]
    rw [hU_apply_diag]
    have hdiag_eq : (diagonal fun a : Fin 2 → Bool => if sw a = b01 then (1 : ℂ) else 0) =
        diagonal fun a : Fin 2 → Bool => if a = b10 then (1 : ℂ) else 0 := by
      congr 1; funext a
      have hiff : sw a = b01 ↔ a = b10 :=
        ⟨fun h => by rw [← hsw_invol a, h, hsw01], fun h => by rw [h, hsw10]⟩
      simp [hiff]
    rw [hdiag_eq, ceRankTwoChannel_apply_of_density
      ⟨Matrix.posSemidef_diagonal_iff.mpr fun a => by split_ifs <;> norm_num,
       by simp [trace_diagonal]⟩]
    congr 1; funext a; simp
  have hnoisy_ρ : C.effectiveNoise.apply ρ = ρ := by
    rw [LayeredCircuitCopy.effectiveNoise_eq_comp, QuantumChannel.apply_comp, hinv_id]
    have hloop : ∀ (k : ℕ) (hk : k ≤ 10),
        (QuantumChannel.compChain fun j : Fin k =>
          C.singleLayer ⟨j.1, lt_of_lt_of_le j.2 hk⟩).apply ρ = ρ := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [QuantumChannel.apply_compChain_succ]
        simp only [Fin.val_last, Fin.val_castSucc]
        rw [ih (Nat.le_of_succ_le hk), hlayer_ρ]
    exact hloop 10 le_rfl
  -- On `τ = |b00⟩⟨b00|`, after `k` layers the `(b01, b01)` entry is at most `k * ceWeight' b01`
  have hnoisy_τ_le : ((C.effectiveNoise.apply τ) b01 b01).re ≤ 10 * ceWeight' b01 := by
    rw [LayeredCircuitCopy.effectiveNoise_eq_comp, QuantumChannel.apply_comp, hinv_id]
    have hstep_le : ∀ (ω : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ), IsDensityMatrix ω →
        ∀ (p : ℝ), (ω b01 b01).re ≤ p →
        (((C.singleLayer 0).apply ω) b01 b01).re ≤ p + ceWeight' b01 := by
      intro ω hω p hp
      simp only [LayeredCircuitCopy.singleLayer_eq_comp, QuantumChannel.apply_comp, C,
        QuantumChannel.apply_id]
      have hUω : IsDensityMatrix ((QuantumChannel.ofUnitary U).apply ω) :=
        (QuantumChannel.ofUnitary U).apply_isDensityMatrix hω
      rw [ceRankTwoChannel_apply_of_density hUω]
      have hentry : ((QuantumChannel.ofUnitary U).apply ω) b10 b10 = ω b01 b01 := by
        rw [QuantumChannel.apply_ofUnitary]
        change (Umat * ω * Umatᴴ) b10 b10 = ω b01 b01
        rw [hU_herm]
        simp only [Matrix.mul_apply, Umat, Matrix.of_apply]
        rw [Finset.sum_eq_single b01]
        · rw [Finset.sum_eq_single b01]
          · simp [hsw10, hsw01]
          · intro r _ hr
            have : b10 ≠ sw r := fun h => hr (by rw [← hsw_invol r, ← h, hsw10])
            simp [this]
          · intro h; exact absurd (Finset.mem_univ b01) h
        · intro c _ hc
          have : c ≠ sw b10 := by rwa [hsw10]
          simp [this]
        · intro h; exact absurd (Finset.mem_univ b01) h
      simp only [Matrix.diagonal_apply_eq, ↓reduceIte, hentry]
      have hre : (ω b01 b01 + (1 - ω b01 b01) * (ceWeight' b01 : ℂ)).re =
          (ω b01 b01).re + (1 - (ω b01 b01).re) * ceWeight' b01 := by
        simp [Complex.mul_re]
      rw [hre]
      have hnn : 0 ≤ (ω b01 b01).re :=
        (Complex.nonneg_iff.mp (hω.posSemidef.diag_nonneg (i := b01))).1
      have hw'pos : 0 < ceWeight' b01 := ceWeight'_pos b01
      nlinarith
    have hloop : ∀ (k : ℕ) (hk : k ≤ 10),
        IsDensityMatrix ((QuantumChannel.compChain fun j : Fin k =>
          C.singleLayer ⟨j.1, lt_of_lt_of_le j.2 hk⟩).apply τ) ∧
        (((QuantumChannel.compChain fun j : Fin k =>
          C.singleLayer ⟨j.1, lt_of_lt_of_le j.2 hk⟩).apply τ) b01 b01).re ≤
          (k : ℝ) * ceWeight' b01 := by
      intro k hk
      induction k with
      | zero =>
        have hne : b01 ≠ b00 := fun h => by have := congrFun h 1; simp [b01, b00] at this
        simp [hτ, τ, hne]
      | succ k ih =>
        obtain ⟨hdm_k, hle_k⟩ := ih (Nat.le_of_succ_le hk)
        refine ⟨(QuantumChannel.compChain _).apply_isDensityMatrix hτ, ?_⟩
        rw [QuantumChannel.apply_compChain_succ]
        simp only [Fin.val_last, Fin.val_castSucc]
        have hsame : C.singleLayer ⟨k, hk⟩ = C.singleLayer 0 := rfl
        rw [hsame]
        have h := hstep_le _ hdm_k ((k : ℝ) * ceWeight' b01) hle_k
        push_cast; linarith
    exact (hloop 10 le_rfl).2
  let S : QEMStrategy (Fin 2 → Bool) 1 :=
    { noise := fun _ => C.effectiveNoise, process := fun _ => ceTwoBoolProcess }
  have hAρ : expVal ρ ρ = 1 := by
    simp [expVal_eq_trace_re, ρ, diagonal_mul_diagonal, trace_diagonal]
  have hAτ : expVal ρ τ = 0 := by
    have hne : b00 ≠ b01 := fun h => by have := congrFun h 1; simp [b01, b00] at this
    simp [expVal_eq_trace_re, ρ, τ, diagonal_mul_diagonal, trace_diagonal, hne]
  -- Upper bound `S_bits(ω ‖ ceSigma) ≤ 60` for every density matrix `ω`
  have hSmax60 : ∀ ω, IsDensityMatrix ω → relativeEntropyBitsReal ω ceSigma ≤ 60 := by
    intro ω hω
    have hge :
        (ceSigma - (ceW2 : ℂ) • (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)).PosSemidef := by
      have heq : ceSigma - (ceW2 : ℂ) • (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
          diagonal fun b => ((ceWeight b - ceW2 : ℝ) : ℂ) := by
        ext a b
        by_cases hab : a = b
        · subst hab; simp [ceSigma]
        · simp [ceSigma, hab]
      rw [heq]
      refine Matrix.posSemidef_diagonal_iff.mpr fun b => Complex.nonneg_iff.mpr ⟨?_, rfl⟩
      cases hb0 : b 0 <;> cases hb1 : b 1 <;>
        simp only [ceWeight, hb0, hb1, ceW0, ceW1, ceW2] <;> norm_num
    have hle := relativeEntropyBitsReal_le_logb_inv_minEig hω isDensityMatrix_ceSigma
      (by unfold ceW2; positivity) hge
    have hlog60 : Real.logb 2 (1 / ceW2) = 60 := by
      have : 1 / ceW2 = (2 : ℝ) ^ (60 : ℕ) := by unfold ceW2; rw [one_div, inv_pow, inv_inv]
      rw [this, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
    linarith
  refine ⟨S, fun _ => C, ceSigma, {ρ, τ}, {ρ}, ρ, τ,
    isDensityMatrix_ceSigma, posDef_ceSigma, hSmax60, fun _ => rfl,
    fun _ _ => ⟨QuantumChannel.apply_id _, QuantumChannel.apply_id _,
      ceRankTwoChannel_hasRelEntropyContraction⟩,
    hρ, hτ, Or.inl rfl, Or.inr rfl, ?_, ?_, ?_⟩
  · intro ω hω A hA
    have hAA : A = ρ := hA; subst hAA
    rcases hω with rfl | rfl
    · rw [hAρ]
      have hdist : S.distortedState ρ = tensorProdMatrix fun _ : Fin 1 => ρ := by
        simp [QEMStrategy.distortedState_eq_tensorProd, S, hnoisy_ρ]
      rw [hdist]
      change 1 - 1 / 100 ≤ ceTwoBoolProcess.probWithin (tensorProdMatrix fun _ : Fin 1 => ρ)
        1 (1 / 4)
      rw [TrailingProcess.probWithin_eq_sum]
      have h0mem : ceTwoBoolIdx0 ∈ Finset.univ.filter
          (fun k : Fin ceTwoBoolProcess.numOutcomes =>
            |1 - ceTwoBoolProcess.readout k| ≤ 1 / 4) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp only [ceTwoBoolProcess, ceTwoBoolIdx0]; norm_num⟩
      have hge := Finset.single_le_sum (fun k _ => ceTwoBoolProcess.prob_nonneg
        (isDensityMatrix_tensorProdMatrix fun _ => hρ).posSemidef k) h0mem
      have hval : ceTwoBoolProcess.prob (tensorProdMatrix fun _ : Fin 1 => ρ)
          ceTwoBoolIdx0 = 1 := by
        rw [ceTwoBoolProcess_prob0]; simp [ρ]
      linarith
    · rw [hAτ]
      have hdm := S.isDensityMatrix_distortedState hτ
      change 1 - 1 / 100 ≤ ceTwoBoolProcess.probWithin (S.distortedState τ) 0 (1 / 4)
      rw [TrailingProcess.probWithin_eq_sum]
      have h1mem : ceTwoBoolIdx1 ∈ Finset.univ.filter
          (fun k : Fin ceTwoBoolProcess.numOutcomes =>
            |0 - ceTwoBoolProcess.readout k| ≤ 1 / 4) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp only [ceTwoBoolProcess, ceTwoBoolIdx1]; norm_num⟩
      have hge := Finset.single_le_sum (fun k _ => ceTwoBoolProcess.prob_nonneg hdm.posSemidef k)
        h1mem
      have hsum1 := ceTwoBoolProcess_sum_prob hdm
      change ceTwoBoolProcess.prob (tensorProdMatrix fun _ : Fin 1 => C.effectiveNoise.apply τ)
          ceTwoBoolIdx0 + ceTwoBoolProcess.prob (S.distortedState τ) ceTwoBoolIdx1 = 1 at hsum1
      rw [ceTwoBoolProcess_prob0] at hsum1
      have h10w : 10 * ceWeight' b01 ≤ 1 / 100 := by
        unfold ceWeight' ceWeight ceW1 ceW2; simp [b01]; norm_num
      linarith
  · rw [obsDistinguishability_eq_sSup]
    have hset : { r : ℝ | ∃ A ∈ ({ρ} : Set _), r = |expVal A ρ - expVal A τ| } = {1} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨A, rfl, rfl⟩; rw [hAρ, hAτ]; norm_num
      · rintro rfl; refine ⟨ρ, rfl, ?_⟩; rw [hAρ, hAτ]; norm_num
    rw [hset, csSup_singleton]; norm_num
  · have hlog_lt : Real.log 2 < 1 := log_two_lt_one
    have hlog_pos : 0 < Real.log 2 := log_two_pos
    rw [lt_div_iff₀ (by positivity)]
    norm_num
    linarith

end Counterexamples

end Papers.arxiv_2208_09178

end
