module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Ali Sedaghat, Ali Bereyhi, Saba
   Asaad, Ralf R. Mueller, "How to Coordinate Edge Devices for Over-the-Air Federated
   Learning?", arXiv:2211.03449 (v1), https://arxiv.org/abs/2211.03449. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03449.Defs

/-!
# Genuine-Carrier Counterexamples for Compiled Source Discrepancies

Explicit counterexamples on `EuclideanSpace ℂ (Fin N)` and `Matrix (Fin N) (Fin L) ℂ` satisfying
all standing assumptions (`N ≥ L`, `P > 0`, `σSq > 0`, `∀ ℓ, phi ℓ ≠ 0`, `∀ ℓ, h ℓ ≠ 0`) for the
compiled statement discrepancies documented in `README.md#formalization-notes`.

## Main declarations

* `Papers.«arxiv-2211.03449».erratum_opt_com_missing_conjugate`: counterexample to the
  unconjugated channel span claim in `opt_com`, showing `m⋆ ∈ span_ℂ {conjVec h₀}` while
  `m⋆ ∉ span_ℂ {h₀}`.
* `Papers.«arxiv-2211.03449».erratum_zero_phase_wlog_false`: counterexample showing that forcing
  zero phases `b_ℓ = √P` on `maxPowerSet` is strictly suboptimal for both MMSE and ZF
  coordination.
* `Papers.«arxiv-2211.03449».erratum_lemFeasibleZF_nonminimal`: counterexample showing that a
  feasible ZF setting is not uniquely determined by its maximum-power subset `maxPowerSet`.
* `Papers.«arxiv-2211.03449».erratum_lemm_ZF_2_heterogeneous_phi`: counterexample showing that
  when target weights `φ_ℓ` vary across devices, the closed-form condition of Theorem 1 can fail
  even when a single device transmits at maximum power.
* `Papers.«arxiv-2211.03449».erratum_lemma_two_set_nonminimal`: counterexample showing that subset
  inclusion `S₁ ⊆ S₂` of active maximum-power sets does not imply `ε(m₁, b₁) ≤ ε(m₂, b₂)` for
  arbitrary feasible ZF settings.
* `Papers.«arxiv-2211.03449».erratum_complex_phi_transpose_and_singular_gram`: counterexamples
  showing that `φᵀ G⁻¹ φ` fails for complex `φ` (requiring `φᴴ G⁻¹ φ`) and that `H_Dᵀ H_D*` can
  be singular at an optimal ZF solution when columns repeat.

## Source correspondence

Corresponds to `CoordinationOTAFL.tex` (`arXiv:2211.03449v1`),
`opt_com`, `eq:mmse_final`, `lemma_zf_m`, `mse_zf`, `lemFeasibleZF`, `lemm_ZF_2`, and
`lemma_two_set`, proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2211_03449

open Matrix
open scoped ComplexOrder InnerProductSpace

section CounterexampleHelpers

private lemma euclidean_fin1_norm_sq (v : EuclideanSpace ℂ (Fin 1)) :
    ‖v‖ ^ 2 = ‖v 0‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]

private lemma euclidean_fin2_norm_sq (v : EuclideanSpace ℂ (Fin 2)) :
    ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

private lemma bilinearPair_fin1 (m h : EuclideanSpace ℂ (Fin 1)) :
    bilinearPair m h = m 0 * h 0 := by
  rw [bilinearPair_def, Fin.sum_univ_one]

private lemma bilinearPair_fin2 (m h : EuclideanSpace ℂ (Fin 2)) :
    bilinearPair m h = m 0 * h 0 + m 1 * h 1 := by
  rw [bilinearPair_def, Fin.sum_univ_two]

private lemma aggrError_fin1 {N : ℕ} (h : Fin 1 → EuclideanSpace ℂ (Fin N)) (phi : Fin 1 → ℂ)
    (σSq : ℝ) (m : EuclideanSpace ℂ (Fin N)) (b : Fin 1 → ℂ) :
    aggrError h phi σSq m b =
      ‖bilinearPair m (h 0) * b 0 - phi 0‖ ^ 2 + σSq * ‖m‖ ^ 2 := by
  rw [aggrError_def, Fin.sum_univ_one]

private lemma aggrError_fin2 {N : ℕ} (h : Fin 2 → EuclideanSpace ℂ (Fin N)) (phi : Fin 2 → ℂ)
    (σSq : ℝ) (m : EuclideanSpace ℂ (Fin N)) (b : Fin 2 → ℂ) :
    aggrError h phi σSq m b =
      ‖bilinearPair m (h 0) * b 0 - phi 0‖ ^ 2 +
        ‖bilinearPair m (h 1) * b 1 - phi 1‖ ^ 2 + σSq * ‖m‖ ^ 2 := by
  rw [aggrError_def, Fin.sum_univ_two]

private lemma complex_norm_sq_re_im (z : ℂ) :
    ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma zfSubsetReceiver_eq_of_mulVec {N L : ℕ}
    {h : Fin L → EuclideanSpace ℂ (Fin N)} {phi : Fin L → ℂ} {P : ℝ}
    {S : Finset (Fin L)} (hli : LinearIndependent ℂ (fun x : S ↦ h x.1))
    (y : S → ℂ) (hy : gramConj h S *ᵥ y = fun ℓ : S ↦ phi ℓ.1) :
    zfSubsetReceiver h phi P S =
      WithLp.toLp 2 ((1 / (Real.sqrt P : ℂ)) • (((subChannelMatrix h S).map star) *ᵥ y)) := by
  rw [zfSubsetReceiver_def, subsetReceiver_def]
  have hzero : gramConj h S + ((0 : ℝ) : ℂ) • (1 : Matrix S S ℂ) = gramConj h S := by simp
  have hu : IsUnit (gramConj h S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gramConj_of_linearIndependent hli)
  have hinv : (gramConj h S)⁻¹ *ᵥ (fun ℓ : S ↦ star (1 : ℂ) * phi ℓ.1) = y := by
    simp only [star_one, one_mul, ← hy, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  rw [hzero, hinv]

end CounterexampleHelpers

section ErrataCounterexamples

/-- Counterexample showing that an MMSE-optimal receiver lies in the `ℂ`-span of the conjugated
channel vectors `{conjVec (h ℓ)}` rather than the unconjugated channel vectors `{h ℓ}`. -/
theorem erratum_opt_com_missing_conjugate :
    let h : Fin 1 → EuclideanSpace ℂ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, Complex.I]
    let phi : Fin 1 → ℂ := fun _ ↦ 1
    let mStar : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1 / 3, -Complex.I / 3]
    let bStar : Fin 1 → ℂ := fun _ ↦ 1
    1 ≤ 2 ∧ 0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧
      (∀ ℓ : Fin 1, phi ℓ ≠ 0) ∧ (∀ ℓ : Fin 1, h ℓ ≠ 0) ∧
      IsMMSEOptimal h phi 1 1 mStar bStar ∧
      maxPowerSet 1 bStar = {0} ∧
      mStar ∉ Submodule.span ℂ {h 0} ∧
      mStar ∈ Submodule.span ℂ {conjVec (h 0)} := by
  dsimp only
  let h : Fin 1 → EuclideanSpace ℂ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, Complex.I]
  let phi : Fin 1 → ℂ := fun _ ↦ 1
  let mStar : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1 / 3, -Complex.I / 3]
  let bStar : Fin 1 → ℂ := fun _ ↦ 1
  have hh0 : h 0 ≠ 0 := by
    intro hzero
    have h0 := congrFun (congrArg WithLp.ofLp hzero) 0
    simp [h] at h0
  have hh_norm : ‖h 0‖ ^ 2 = 2 := by
    rw [euclidean_fin2_norm_sq]
    simp [h]
    norm_num
  have hmStar_norm : ‖mStar‖ ^ 2 = 2 / 9 := by
    rw [euclidean_fin2_norm_sq]
    simp [mStar]
    norm_num
  have hmStar_pair : bilinearPair mStar (h 0) = 2 / 3 := by
    rw [bilinearPair_fin2]
    simp only [mStar, h, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    calc
      (1 / 3 : ℂ) * 1 + -Complex.I / 3 * Complex.I
        = 1 / 3 - (Complex.I * Complex.I) / 3 := by ring
      _ = 1 / 3 - (-1) / 3 := by rw [Complex.I_mul_I]
      _ = 2 / 3 := by norm_num
  have haggr_star : aggrError h phi 1 mStar bStar = 1 / 3 := by
    rw [aggrError_fin1, hmStar_pair, hmStar_norm]
    have hsub : ((2 / 3 : ℂ) * bStar 0 - phi 0) = ((-1 / 3 : ℝ) : ℂ) := by
      simp only [bStar, phi]
      norm_num
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    norm_num
  refine ⟨by norm_num, zero_lt_one, zero_lt_one, fun _ ↦ one_ne_zero, fun ℓ ↦ ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases ℓ; exact hh0
  · rw [isMMSEOptimal_iff, powerFeasible_iff]
    refine ⟨fun _ ↦ by simp, fun m' b' hb' ↦ ?_⟩
    rw [powerFeasible_iff] at hb'
    rw [haggr_star, aggrError_fin1]
    set z : ℂ := bilinearPair m' (h 0) * b' 0
    have hb0 : ‖b' 0‖ ≤ 1 := by
      have hsq : ‖b' 0‖ ^ 2 ≤ 1 ^ 2 := by simpa using hb' 0
      nlinarith [norm_nonneg (b' 0)]
    have hz_norm : ‖z‖ ≤ ‖m'‖ * ‖h 0‖ := by
      dsimp [z]
      rw [norm_mul]
      calc
        ‖bilinearPair m' (h 0)‖ * ‖b' 0‖
          ≤ (‖m'‖ * ‖h 0‖) * 1 :=
            mul_le_mul (norm_bilinearPair_le m' (h 0)) hb0 (norm_nonneg _)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = ‖m'‖ * ‖h 0‖ := mul_one _
    have hz_sq : ‖z‖ ^ 2 ≤ 2 * ‖m'‖ ^ 2 := by
      have hsq : ‖z‖ ^ 2 ≤ (‖m'‖ * ‖h 0‖) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg z]) hz_norm
      rw [mul_pow, hh_norm] at hsq
      linarith
    have hz_re_im : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := complex_norm_sq_re_im z
    have hsub_re_im : ‖z - phi 0‖ ^ 2 = (z.re - 1) ^ 2 + z.im ^ 2 := by
      rw [complex_norm_sq_re_im]
      simp [phi]
    nlinarith [sq_nonneg (z.re - 2 / 3), sq_nonneg z.im]
  · ext ℓ
    fin_cases ℓ
    simp
  · intro hmem
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hc
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hc
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_one] at h0 h1
    rw [h0] at h1
    have hI : Complex.I = 0 := by
      linear_combination (3 / 2 : ℂ) * h1
    exact Complex.I_ne_zero hI
  · rw [Submodule.mem_span_singleton]
    refine ⟨1 / 3, ?_⟩
    ext i
    fin_cases i
    · simp [conjVec_apply]
    · simp [conjVec_apply]; ring

/-- Counterexample showing that assuming zero transmit phases `b_ℓ = √P` on `maxPowerSet` is
strictly suboptimal: opposite phases `b = (1, -1)` yield a zero-forcing solution with unit norm
and unit aggregation error, whereas any receiver paired with `b = (1, 1)` has strictly larger
aggregation error (and the fixed-phase ZF receiver has squared norm `401`). -/
theorem erratum_zero_phase_wlog_false :
    let h : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 1 / 10]]
    let phi : Fin 2 → ℂ := fun _ ↦ 1
    let mOpp : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let bOpp : Fin 2 → ℂ := ![1, -1]
    let bZero : Fin 2 → ℂ := fun _ ↦ 1
    2 ≤ 2 ∧ 0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧
      (∀ ℓ : Fin 2, phi ℓ ≠ 0) ∧ (∀ ℓ : Fin 2, h ℓ ≠ 0) ∧
      IsZFFeasible h phi 1 mOpp bOpp ∧
      ‖mOpp‖ ^ 2 = 1 ∧
      aggrError h phi 1 mOpp bOpp = 1 ∧
      ‖zfSubsetReceiver h phi 1 Finset.univ‖ ^ 2 = 401 ∧
      ∀ m' : EuclideanSpace ℂ (Fin 2),
        aggrError h phi 1 mOpp bOpp < aggrError h phi 1 m' bZero := by
  dsimp only
  let h : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 1 / 10]]
  let phi : Fin 2 → ℂ := fun _ ↦ 1
  let mOpp : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let bOpp : Fin 2 → ℂ := ![1, -1]
  let bZero : Fin 2 → ℂ := fun _ ↦ 1
  have hmOpp_norm : ‖mOpp‖ ^ 2 = 1 := by
    rw [euclidean_fin2_norm_sq]
    simp [mOpp]
  have hzfOpp : IsZFFeasible h phi 1 mOpp bOpp := by
    rw [isZFFeasible_iff, powerFeasible_iff]
    refine ⟨fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩
    · fin_cases ℓ <;> simp [bOpp]
    · fin_cases ℓ <;>
        simp [bilinearPair_fin2, mOpp, h, bOpp, phi]
  have haggrOpp : aggrError h phi 1 mOpp bOpp = 1 := by
    rw [aggrError_of_isZFFeasible hzfOpp 1, hmOpp_norm, mul_one]
  let D : Finset (Fin 2) := Finset.univ
  have hli : LinearIndependent ℂ (fun x : D ↦ h x.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g ⟨0, Finset.mem_univ 0⟩ * (h 0) 0 + g ⟨1, Finset.mem_univ 1⟩ * (h 1) 0 = 0 := by
      simpa [D] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hg
    have h1 : g ⟨0, Finset.mem_univ 0⟩ * (h 0) 1 + g ⟨1, Finset.mem_univ 1⟩ * (h 1) 1 = 0 := by
      simpa [D] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hg
    simp only [h, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    have hg1 : g ⟨1, Finset.mem_univ 1⟩ = 0 := by
      linear_combination (10 : ℂ) * h1
    have hg0 : g ⟨0, Finset.mem_univ 0⟩ = 0 := by
      linear_combination h0 + hg1
    intro i
    rcases i with ⟨i, hi⟩
    fin_cases i
    · exact hg0
    · exact hg1
  have hzfZero_eq : zfSubsetReceiver h phi 1 D = WithLp.toLp 2 ![1, 20] := by
    let y : D → ℂ := fun i ↦ if i.1 = 0 then 201 else 200
    have hy : gramConj h D *ᵥ y = fun ℓ : D ↦ phi ℓ.1 := by
      ext ℓ
      rcases ℓ with ⟨ℓ, hℓ⟩
      fin_cases ℓ <;>
        simp [D, Matrix.mulVec, dotProduct, gramConj_apply, Fin.sum_univ_two, h, phi, y,
          Complex.conj_ofNat] <;>
        norm_num
    rw [zfSubsetReceiver_eq_of_mulVec hli y hy]
    ext i
    fin_cases i <;>
      simp [D, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h, y, Complex.conj_ofNat] <;>
      norm_num
  have hzfZero_norm : ‖zfSubsetReceiver h phi 1 Finset.univ‖ ^ 2 = 401 := by
    change ‖zfSubsetReceiver h phi 1 D‖ ^ 2 = 401
    rw [hzfZero_eq, euclidean_fin2_norm_sq]
    simp
    norm_num
  refine ⟨le_rfl, zero_lt_one, zero_lt_one, fun _ ↦ one_ne_zero, fun ℓ ↦ ?_,
    hzfOpp, hmOpp_norm, haggrOpp, hzfZero_norm, fun m' ↦ ?_⟩
  · fin_cases ℓ <;>
      · intro hzero
        have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hzero
        simp at h0
  · rw [haggrOpp, aggrError_fin2, euclidean_fin2_norm_sq]
    have hp0 : bilinearPair m' (h 0) * bZero 0 - phi 0 = m' 0 - 1 := by
      simp [bilinearPair_fin2, h, bZero, phi]
    have hp1 : bilinearPair m' (h 1) * bZero 1 - phi 1 = -m' 0 + (1 / 10 : ℂ) * m' 1 - 1 := by
      rw [bilinearPair_fin2]
      simp only [h, bZero, phi, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    rw [hp0, hp1, complex_norm_sq_re_im (m' 0 - 1),
      complex_norm_sq_re_im (-m' 0 + (1 / 10 : ℂ) * m' 1 - 1),
      complex_norm_sq_re_im (m' 0), complex_norm_sq_re_im (m' 1)]
    set u : ℝ := (m' 0).re
    set v : ℝ := (m' 1).re
    have hre0 : (m' 0 - 1).re = u - 1 := by simp [u]
    have hre1 : (-m' 0 + (1 / 10 : ℂ) * m' 1 - 1).re = -u + v / 10 - 1 := by
      simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.one_re,
        u, v]
      norm_num
      ring
    rw [hre0, hre1]
    nlinarith [sq_nonneg (u - v / 30), sq_nonneg (v - 15 / 151),
      sq_nonneg (m' 0 - 1).im, sq_nonneg (-m' 0 + (1 / 10 : ℂ) * m' 1 - 1).im,
      sq_nonneg (m' 0).im, sq_nonneg (m' 1).im]

/-- Counterexample showing that a feasible ZF setting is not uniquely determined by its
maximum-power subset `maxPowerSet P b`: adding a vector orthogonal to `h₀` preserves ZF
feasibility and `maxPowerSet` while strictly increasing `‖m‖`. -/
theorem erratum_lemFeasibleZF_nonminimal :
    let h : Fin 1 → EuclideanSpace ℂ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
    let phi : Fin 1 → ℂ := fun _ ↦ 1
    let m : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 5]
    let b : Fin 1 → ℂ := fun _ ↦ 1
    1 ≤ 2 ∧ 0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧
      (∀ ℓ : Fin 1, phi ℓ ≠ 0) ∧ (∀ ℓ : Fin 1, h ℓ ≠ 0) ∧
      IsZFFeasible h phi 1 m b ∧
      maxPowerSet 1 b = {0} ∧
      zfSubsetReceiver h phi 1 {0} = WithLp.toLp 2 ![1, 0] ∧
      m ≠ zfSubsetReceiver h phi 1 {0} := by
  dsimp only
  let h : Fin 1 → EuclideanSpace ℂ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
  let phi : Fin 1 → ℂ := fun _ ↦ 1
  let m : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 5]
  let b : Fin 1 → ℂ := fun _ ↦ 1
  let S0 : Finset (Fin 1) := {0}
  have hli : LinearIndependent ℂ (fun x : S0 ↦ h x.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g default * (h 0) 0 = 0 := by
      simpa [S0] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hg
    simp only [h, Matrix.cons_val_zero, mul_one] at h0
    intro i
    have hi : i = default := Subsingleton.elim i default
    rw [hi]
    exact h0
  have hzfRec : zfSubsetReceiver h phi 1 {0} = WithLp.toLp 2 ![1, 0] := by
    change zfSubsetReceiver h phi 1 S0 = WithLp.toLp 2 ![1, 0]
    let y : S0 → ℂ := fun _ ↦ 1
    have hy : gramConj h S0 *ᵥ y = fun ℓ : S0 ↦ phi ℓ.1 := by
      ext ℓ
      simp [S0, Matrix.mulVec, dotProduct, gramConj_apply, Fin.sum_univ_two, h, phi, y]
    rw [zfSubsetReceiver_eq_of_mulVec hli y hy]
    ext i
    fin_cases i <;>
      simp [S0, Matrix.mulVec, dotProduct, h, y]
  refine ⟨by norm_num, zero_lt_one, zero_lt_one, fun _ ↦ one_ne_zero, fun ℓ ↦ ?_,
    ?_, ?_, hzfRec, ?_⟩
  · fin_cases ℓ
    intro hzero
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hzero
    simp at h0
  · rw [isZFFeasible_iff, powerFeasible_iff]
    refine ⟨fun _ ↦ by simp, fun ℓ ↦ ?_⟩
    fin_cases ℓ
    simp [bilinearPair_fin2]
  · ext ℓ
    fin_cases ℓ
    simp
  · rw [hzfRec]
    intro heq
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) heq
    simp at h1

/-- Counterexample showing that for heterogeneous targets `φ_ℓ`, the closed-form condition of
Theorem 1 (`|g_s| ≤ |g_ℓ|`) can fail while the optimal ZF solution still has a single
maximum-power device (`(maxPowerSet P b).card = 1 < 2`). -/
theorem erratum_lemm_ZF_2_heterogeneous_phi :
    let h : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![2, 0]]
    let phi : Fin 2 → ℂ := ![1, 10]
    let m : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![5, 0]
    let b : Fin 2 → ℂ := ![1 / 5, 1]
    2 ≤ 2 ∧ 0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧
      (∀ ℓ : Fin 2, phi ℓ ≠ 0) ∧ (∀ ℓ : Fin 2, h ℓ ≠ 0) ∧
      (∀ ℓ : Fin 2, ‖h 0‖ ≤ ‖h ℓ‖) ∧
      ‖⟪h 0, h 1⟫_ℂ / phi 1‖ = 1 / 5 ∧
      ‖⟪h 0, h 0⟫_ℂ / phi 0‖ = 1 ∧
      ‖⟪h 0, h 1⟫_ℂ / phi 1‖ < ‖⟪h 0, h 0⟫_ℂ / phi 0‖ ∧
      IsZFOptimal h phi 1 m b ∧
      maxPowerSet 1 b = {1} ∧
      (maxPowerSet 1 b).card = 1 ∧
      (maxPowerSet 1 b).card < 2 := by
  dsimp only
  let h : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![2, 0]]
  let phi : Fin 2 → ℂ := ![1, 10]
  let m : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![5, 0]
  let b : Fin 2 → ℂ := ![1 / 5, 1]
  have hh0_norm : ‖h 0‖ = 1 := by
    have hsq : ‖h 0‖ ^ 2 = 1 := by
      rw [euclidean_fin2_norm_sq]; simp [h]
    nlinarith [norm_nonneg (h 0)]
  have hh1_norm : ‖h 1‖ = 2 := by
    have hsq : ‖h 1‖ ^ 2 = 4 := by
      rw [euclidean_fin2_norm_sq]; simp [h]; norm_num
    nlinarith [norm_nonneg (h 1)]
  have hg1 : ‖⟪h 0, h 1⟫_ℂ / phi 1‖ = 1 / 5 := by
    have hinn : ⟪h 0, h 1⟫_ℂ = 2 := by
      rw [← bilinearPair_conjVec_left, bilinearPair_fin2]
      simp [h, conjVec_apply]
    rw [hinn]
    simp only [phi, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_div]
    norm_num
  have hg0 : ‖⟪h 0, h 0⟫_ℂ / phi 0‖ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hh0_norm]
    simp [phi]
  have hm_norm : ‖m‖ ^ 2 = 25 := by
    rw [euclidean_fin2_norm_sq]
    simp [m]
    norm_num
  have hmax : maxPowerSet 1 b = {1} := by
    ext ℓ
    fin_cases ℓ
    · simp [b]; norm_num
    · simp [b]
  have hcard : (maxPowerSet 1 b).card = 1 := by
    rw [hmax]
    simp
  have hnorm_le : ‖h 0‖ ≤ ‖h 1‖ := by
    rw [hh0_norm, hh1_norm]
    norm_num
  refine ⟨le_rfl, zero_lt_one, zero_lt_one, fun ℓ ↦ ?_, fun ℓ ↦ ?_, fun ℓ ↦ ?_,
    hg1, hg0, by linarith, ?_, hmax, hcard, by linarith⟩
  · fin_cases ℓ
    · simp
    · simp
  · fin_cases ℓ <;>
      · intro hzero
        have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hzero
        simp at h0
  · fin_cases ℓ
    · exact le_rfl
    · exact hnorm_le
  · rw [isZFOptimal_iff, isZFFeasible_iff, powerFeasible_iff]
    refine ⟨⟨fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩, fun m' b' hzf' ↦ ?_⟩
    · fin_cases ℓ
      · simp; norm_num
      · simp
    · fin_cases ℓ
      · simp [bilinearPair_fin2]
      · simp [bilinearPair_fin2]; norm_num
    · rw [isZFFeasible_iff, powerFeasible_iff] at hzf'
      have h1 := hzf'.2 1
      rw [bilinearPair_fin2] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_zero, add_zero] at h1
      have hnorm10 : ‖m' 0 * 2 * b' 1‖ = 10 := by
        rw [h1]
        norm_num
      rw [norm_mul, norm_mul] at hnorm10
      have hb1 : ‖b' 1‖ ≤ 1 := by
        have hsq : ‖b' 1‖ ^ 2 ≤ 1 ^ 2 := by simpa using hzf'.1 1
        nlinarith [norm_nonneg (b' 1)]
      have hm'0 : 5 ≤ ‖m' 0‖ := by
        have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [h2] at hnorm10
        nlinarith [norm_nonneg (m' 0)]
      rw [hm_norm, euclidean_fin2_norm_sq]
      nlinarith [sq_nonneg ‖m' 1‖]

/-- Counterexample showing that `S₁ ⊆ S₂` for the maximum-power sets of two feasible ZF settings
does not imply `aggrError h phi σSq m₁ b₁ ≤ aggrError h phi σSq m₂ b₂` unless `(m₁, b₁)` uses the
minimum-norm subset receiver on `S₁`. -/
theorem erratum_lemma_two_set_nonminimal :
    let h : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 2]]
    let phi : Fin 2 → ℂ := fun _ ↦ 1
    let S₁ : Finset (Fin 2) := {0}
    let S₂ : Finset (Fin 2) := {0, 1}
    let m₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 10]
    let b₁ : Fin 2 → ℂ := ![1, 1 / 20]
    let m₂ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1 / 2]
    let b₂ : Fin 2 → ℂ := ![1, 1]
    2 ≤ 2 ∧ 0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧
      (∀ ℓ : Fin 2, phi ℓ ≠ 0) ∧ (∀ ℓ : Fin 2, h ℓ ≠ 0) ∧
      S₁ ⊆ S₂ ∧
      IsZFFeasible h phi 1 m₁ b₁ ∧ maxPowerSet 1 b₁ = S₁ ∧
      IsZFFeasible h phi 1 m₂ b₂ ∧ maxPowerSet 1 b₂ = S₂ ∧
      aggrError h phi 1 m₁ b₁ = 101 ∧
      aggrError h phi 1 m₂ b₂ = 5 / 4 ∧
      aggrError h phi 1 m₂ b₂ < aggrError h phi 1 m₁ b₁ := by
  dsimp only
  let h : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 2]]
  let phi : Fin 2 → ℂ := fun _ ↦ 1
  let S₁ : Finset (Fin 2) := {0}
  let S₂ : Finset (Fin 2) := {0, 1}
  let m₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 10]
  let b₁ : Fin 2 → ℂ := ![1, 1 / 20]
  let m₂ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1 / 2]
  let b₂ : Fin 2 → ℂ := ![1, 1]
  have hzf1 : IsZFFeasible h phi 1 m₁ b₁ := by
    rw [isZFFeasible_iff, powerFeasible_iff]
    refine ⟨fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩
    · fin_cases ℓ
      · simp [b₁]
      · simp [b₁]; norm_num
    · fin_cases ℓ
      · simp [bilinearPair_fin2, m₁, h, b₁, phi]
      · simp [bilinearPair_fin2, m₁, h, b₁, phi]; norm_num
  have hzf2 : IsZFFeasible h phi 1 m₂ b₂ := by
    rw [isZFFeasible_iff, powerFeasible_iff]
    refine ⟨fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩
    · fin_cases ℓ <;> simp [b₂]
    · fin_cases ℓ <;> simp [bilinearPair_fin2, m₂, h, b₂, phi]
  have haggr1 : aggrError h phi 1 m₁ b₁ = 101 := by
    rw [aggrError_of_isZFFeasible hzf1 1, euclidean_fin2_norm_sq]
    simp [m₁]
    norm_num
  have haggr2 : aggrError h phi 1 m₂ b₂ = 5 / 4 := by
    rw [aggrError_of_isZFFeasible hzf2 1, euclidean_fin2_norm_sq]
    simp [m₂]
    norm_num
  refine ⟨le_rfl, zero_lt_one, zero_lt_one, fun _ ↦ one_ne_zero, fun ℓ ↦ ?_,
    Finset.singleton_subset_iff.mpr (by simp), hzf1, ?_, hzf2, ?_, haggr1, haggr2, by linarith⟩
  · fin_cases ℓ
    · intro hzero
      have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hzero
      simp at h0
    · intro hzero
      have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hzero
      simp at h1
  · ext ℓ
    fin_cases ℓ
    · simp
    · simp; norm_num
  · ext ℓ
    fin_cases ℓ
    · simp
    · simp

/-- Two counterexamples for the closed-form ZF expressions:
(1) for complex target `φ = (I)`, the unconjugated bilinear form `(σ² / P) φᵀ (H_Dᵀ H_D*)⁻¹ φ`
evaluates to `-1` whereas the true aggregation error is `1 = (σ² / P) Re(φᴴ (H_Dᵀ H_D*)⁻¹ φ)`;
(2) when repeated channel vectors belong to `maxPowerSet`, `H_Dᵀ H_D*` is singular (`det = 0`),
so its matrix inverse does not recover the optimal receiver `m`. -/
theorem erratum_complex_phi_transpose_and_singular_gram :
    (let h₁ : Fin 1 → EuclideanSpace ℂ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
     let phi₁ : Fin 1 → ℂ := fun _ ↦ Complex.I
     let m₁ : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![Complex.I]
     let b₁ : Fin 1 → ℂ := fun _ ↦ 1
     let D₁ : Finset (Fin 1) := Finset.univ
     let phiD₁ : D₁ → ℂ := fun ℓ ↦ phi₁ ℓ.1
     1 ≤ 1 ∧ 0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧
       (∀ ℓ : Fin 1, phi₁ ℓ ≠ 0) ∧ (∀ ℓ : Fin 1, h₁ ℓ ≠ 0) ∧
       IsZFOptimal h₁ phi₁ 1 m₁ b₁ ∧
       maxPowerSet 1 b₁ = D₁ ∧
       ((1 / 1 : ℝ) : ℂ) * (phiD₁ ⬝ᵥ ((gramConj h₁ D₁)⁻¹ *ᵥ phiD₁)) = -1 ∧
       (aggrError h₁ phi₁ 1 m₁ b₁ : ℂ) = 1 ∧
       (1 / 1 : ℝ) * (star phiD₁ ⬝ᵥ ((gramConj h₁ D₁)⁻¹ *ᵥ phiD₁)).re =
         aggrError h₁ phi₁ 1 m₁ b₁) ∧
    (let h₂ : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
       ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 0]]
     let phi₂ : Fin 2 → ℂ := fun _ ↦ 1
     let m₂ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
     let b₂ : Fin 2 → ℂ := fun _ ↦ 1
     let D₂ : Finset (Fin 2) := Finset.univ
     2 ≤ 2 ∧ 0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧
       (∀ ℓ : Fin 2, phi₂ ℓ ≠ 0) ∧ (∀ ℓ : Fin 2, h₂ ℓ ≠ 0) ∧
       IsZFOptimal h₂ phi₂ 1 m₂ b₂ ∧
       maxPowerSet 1 b₂ = D₂ ∧
       (gramConj h₂ D₂).det = 0 ∧
       ¬ IsUnit (gramConj h₂ D₂) ∧
       zfSubsetReceiver h₂ phi₂ 1 D₂ = 0 ∧
       zfSubsetReceiver h₂ phi₂ 1 D₂ ≠ m₂) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    let h₁ : Fin 1 → EuclideanSpace ℂ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
    let phi₁ : Fin 1 → ℂ := fun _ ↦ Complex.I
    let m₁ : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![Complex.I]
    let b₁ : Fin 1 → ℂ := fun _ ↦ 1
    let D₁ : Finset (Fin 1) := Finset.univ
    let phiD₁ : D₁ → ℂ := fun ℓ ↦ phi₁ ℓ.1
    have hzf₁ : IsZFFeasible h₁ phi₁ 1 m₁ b₁ := by
      rw [isZFFeasible_iff, powerFeasible_iff]
      refine ⟨fun _ ↦ by simp [b₁], fun ℓ ↦ ?_⟩
      fin_cases ℓ
      simp [bilinearPair_fin1, m₁, h₁, b₁, phi₁]
    have hopt₁ : IsZFOptimal h₁ phi₁ 1 m₁ b₁ := by
      rw [isZFOptimal_iff]
      refine ⟨hzf₁, fun m' b' hzf' ↦ ?_⟩
      rw [isZFFeasible_iff, powerFeasible_iff] at hzf'
      have h0 := hzf'.2 0
      rw [bilinearPair_fin1] at h0
      simp only [h₁, phi₁, Matrix.cons_val_zero, mul_one] at h0
      have hnorm : ‖m' 0 * b' 0‖ = 1 := by
        rw [h0]
        simp
      rw [norm_mul] at hnorm
      have hb0 : ‖b' 0‖ ≤ 1 := by
        have hsq : ‖b' 0‖ ^ 2 ≤ 1 ^ 2 := by simpa using hzf'.1 0
        nlinarith [norm_nonneg (b' 0)]
      have hm'0 : 1 ≤ ‖m' 0‖ := by
        nlinarith [norm_nonneg (m' 0)]
      rw [euclidean_fin1_norm_sq, euclidean_fin1_norm_sq]
      simp only [m₁, Matrix.cons_val_zero, Complex.norm_I, one_pow]
      nlinarith
    have hgram₁ : gramConj h₁ D₁ = 1 := by
      ext i j
      rcases i with ⟨i, hi⟩
      rcases j with ⟨j, hj⟩
      fin_cases i
      fin_cases j
      simp [gramConj_apply, h₁]
    have haggr₁ : aggrError h₁ phi₁ 1 m₁ b₁ = 1 := by
      rw [aggrError_of_isZFFeasible hzf₁ 1, euclidean_fin1_norm_sq]
      simp [m₁]
    refine ⟨le_rfl, zero_lt_one, zero_lt_one, fun _ ↦ Complex.I_ne_zero, fun ℓ ↦ ?_,
      hopt₁, by ext ℓ; fin_cases ℓ; simp, ?_, ?_, ?_⟩
    · fin_cases ℓ
      intro hzero
      have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 1) ↦ v 0) hzero
      simp at h0
    · rw [hgram₁, inv_one, Matrix.one_mulVec]
      simp [dotProduct]
    · rw [haggr₁]
      simp
    · rw [hgram₁, inv_one, Matrix.one_mulVec, haggr₁]
      simp [dotProduct]
  · dsimp only
    let h₂ : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 0]]
    let phi₂ : Fin 2 → ℂ := fun _ ↦ 1
    let m₂ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let b₂ : Fin 2 → ℂ := fun _ ↦ 1
    let D₂ : Finset (Fin 2) := Finset.univ
    have hzf₂ : IsZFFeasible h₂ phi₂ 1 m₂ b₂ := by
      rw [isZFFeasible_iff, powerFeasible_iff]
      refine ⟨fun _ ↦ by simp [b₂], fun ℓ ↦ ?_⟩
      fin_cases ℓ <;> simp [bilinearPair_fin2, m₂, h₂, b₂, phi₂]
    have hopt₂ : IsZFOptimal h₂ phi₂ 1 m₂ b₂ := by
      rw [isZFOptimal_iff]
      refine ⟨hzf₂, fun m' b' hzf' ↦ ?_⟩
      rw [isZFFeasible_iff, powerFeasible_iff] at hzf'
      have h0 := hzf'.2 0
      rw [bilinearPair_fin2] at h0
      simp only [h₂, phi₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_one, mul_zero, add_zero] at h0
      have hnorm : ‖m' 0 * b' 0‖ = 1 := by
        rw [h0]
        simp
      rw [norm_mul] at hnorm
      have hb0 : ‖b' 0‖ ≤ 1 := by
        have hsq : ‖b' 0‖ ^ 2 ≤ 1 ^ 2 := by simpa using hzf'.1 0
        nlinarith [norm_nonneg (b' 0)]
      have hm'0 : 1 ≤ ‖m' 0‖ := by
        nlinarith [norm_nonneg (m' 0)]
      rw [euclidean_fin2_norm_sq, euclidean_fin2_norm_sq]
      simp only [m₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        norm_one, norm_zero, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero]
      nlinarith [sq_nonneg ‖m' 1‖]
    let M : Matrix D₂ D₂ ℂ := Matrix.of fun _ _ ↦ (1 : ℂ)
    have hgram₂ : gramConj h₂ D₂ = M := by
      ext i j
      rcases i with ⟨i, hi⟩
      rcases j with ⟨j, hj⟩
      fin_cases i <;> fin_cases j <;>
        simp [M, gramConj_apply, Fin.sum_univ_two, h₂]
    have hdet₂ : (gramConj h₂ D₂).det = 0 := by
      rw [hgram₂]
      exact Matrix.det_zero_of_row_eq (i := ⟨0, Finset.mem_univ 0⟩)
        (j := ⟨1, Finset.mem_univ 1⟩) (by decide) rfl
    have hnotUnit₂ : ¬ IsUnit (gramConj h₂ D₂) := by
      rw [Matrix.isUnit_iff_isUnit_det, hdet₂]
      simp
    have hinv₂ : (gramConj h₂ D₂)⁻¹ = 0 := by
      rw [Matrix.inv_def, hdet₂, Ring.inverse_zero, zero_smul]
    have hzfRec₂ : zfSubsetReceiver h₂ phi₂ 1 D₂ = 0 := by
      rw [zfSubsetReceiver_def, subsetReceiver_def]
      ext i
      simp [hinv₂]
    refine ⟨le_rfl, zero_lt_one, zero_lt_one, fun _ ↦ one_ne_zero, fun ℓ ↦ ?_,
      hopt₂, by ext ℓ; simp, hdet₂, hnotUnit₂, hzfRec₂, ?_⟩
    · fin_cases ℓ <;>
        · intro hzero
          have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hzero
          simp at h0
    · rw [hzfRec₂]
      intro heq
      have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) heq
      simp at h0

end ErrataCounterexamples

end Papers.arxiv_2211_03449
