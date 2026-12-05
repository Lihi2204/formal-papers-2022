module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ChunJun Cao, Brad Lackey, "Quantum Weight
   Enumerators and Tensor Networks", arXiv:2211.02756, https://arxiv.org/abs/2211.02756, DOI:
   https://doi.org/10.1109/tit.2023.3340503. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02756.StabilizerCodes
public import Papers.arxiv_2211_02756.VectorTensorTraces

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Stabilizer Off-Diagonal Characterizations and Reduced Enumerators

Formalizes the stabilizer off-diagonal characterizations and reduced vector enumerators from
Sections 4 and 5 of ChunJun Cao and Brad Lackey, *Quantum weight enumerators and tensor networks*
(`arXiv:2211.02756`, `enumerators_journal.tex`) under standard Lean
axioms:

* **Proposition 5.4**: `tensorEnumA_stabilizerProjFin2_ne_zero_iff`,
  `tensorEnumB_stabilizerProjFin2_ne_zero_iff`,
  `tensorEnumA_stabilizerProjFin2_ne_implies_prod_mem`.
* **Lemma 4.2** (`\label{lemma:diagonal-terms}`): `vectorEnumA_stabilizerProjFin2_ne_zero_iff`,
  `single_site_prod_mem_iff`, `vectorEnumB_stabilizerProjFin2_ne_zero_iff_vectorEnumA`.
* **Reduced enumerators**: `vectorEnumA_eq_diagonal_reduced`, `vectorEnumB_eq_diagonal_reduced`,
  `homVectorEnumA_eq_diagonal_reduced`, `homVectorEnumB_eq_diagonal_reduced`,
  `reducedVectorEnumA_stabilizerProjFin2_apply`, `reducedVectorEnumB_stabilizerProjFin2_apply`,
  `vectorEnum_stabilizerProjFin2_eq_diagonal_of_no_single_site`,
  `vectorEnum_stabilizerProjFin2_eq_diagonal_of_two_le_pureDist`.

## Source correspondence

* `enumerators_journal.tex`:
  * Section 4 (`\label{section:vector}`, lines 379–380, 406–422, 448–456).
  * Section 5 (`\label{section:tensor}`, lines 645–653).

## Formalization notes

* Lemma 4.2 (line 409) and Proposition 5.4 (lines 650–651) state `A^{(j)}(P, P') ≠ 0 ↔ P P' ∈ S`
  for `P ≠ P'`; for single legs this misses commutativity (`P = I ∨ P' = I`), and for general `J`
  it misses that `(P, P')` must extend by the same off-`J` Pauli string `Q` to `±S`.
-/

public section

noncomputable section

open scoped Kronecker Matrix

namespace Papers.arxiv_2211_02756

open QuantumInformation QuantumCode

/-! ### Private algebraic and trace helpers -/

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with | ⟨0, _⟩ => .inl rfl | ⟨1, _⟩ => .inr rfl

private lemma complex_I_pow_mod4 (k : ℕ) : Complex.I ^ (k % 4) = Complex.I ^ k := by
  have h4 : (Complex.I : ℂ) ^ 4 = 1 := by simp [show (4 : ℕ) = 2 * 2 from rfl]
  conv_rhs => rw [← Nat.mod_add_div k 4, pow_add, pow_mul, h4, one_pow, mul_one]

private lemma complex_I_pow_val_add (r₁ r₂ : ZMod 4) :
    Complex.I ^ r₁.val * Complex.I ^ r₂.val = Complex.I ^ (r₁ + r₂).val := by
  rw [← pow_add, ZMod.val_add, complex_I_pow_mod4]

private lemma complex_I_pow_nat_eq_zmod4 (k : ℕ) :
    Complex.I ^ k = Complex.I ^ (k : ZMod 4).val := by
  rw [ZMod.val_natCast, complex_I_pow_mod4]

private lemma pm_smul_pauliHermOp_eq_phase {σ : Type*} [Fintype σ] (s : Bool) (a b : σ → ZMod 2) :
    (if s then (1 : ℂ) else -1) • Matrix.pauliHermOp a b =
      (Complex.I ^ (((if s then (0 : ZMod 4) else 2) +
        ((∑ i : σ, (a i * b i).val : ℕ) : ZMod 4)).val)) • Matrix.pauliOp a b := by
  rw [Matrix.pauliHermOp_eq_smul_pauliOp, smul_smul, complex_I_pow_nat_eq_zmod4,
    ← complex_I_pow_val_add]
  cases s <;> simp [show (2 : ZMod 4).val = 2 from rfl]

private lemma trace_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (M : Matrix β β ℂ) : (M.submatrix e e).trace = M.trace := Equiv.sum_comp e fun x ↦ M x x

private lemma poly_sum_C_mul_X_pow_ne_zero {α : Type*} [Fintype α] (P : α → Prop)
    (c₀ : ℂ) (hc₀ : c₀ ≠ 0) (v : α → ℂ) (hv : ∀ f, (P f → v f = c₀) ∧ (¬P f → v f = 0))
    (w : α → ℕ) : (∑ f : α, Polynomial.C (v f) * Polynomial.X ^ w f) ≠ 0 ↔ ∃ f, P f := by
  classical
  constructor
  · intro hne; by_contra! hnone
    exact hne (Finset.sum_eq_zero fun f _ ↦ by rw [(hv f).2 (hnone f), map_zero, zero_mul])
  · rintro ⟨f₀, hf₀⟩ h0
    have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff (w f₀)) h0
    simp only [Polynomial.coeff_zero, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow] at hc
    have h1 : (∑ f : α, if w f₀ = w f then v f else 0) =
        ∑ _f ∈ Finset.univ.filter (fun f ↦ P f ∧ w f₀ = w f), c₀ := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun f _ ↦ ?_
      by_cases hp : P f <;> by_cases hw : w f₀ = w f <;> simp [hp, hw, (hv f).1, (hv f).2]
    have hpos : 0 < (Finset.univ.filter fun f ↦ P f ∧ w f₀ = w f).card :=
      Finset.card_pos.mpr ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₀, rfl⟩⟩
    rw [h1, Finset.sum_const, nsmul_eq_mul] at hc
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hpos.ne') hc₀ hc

private lemma trace_multiOp_stabilizerProjFin2 {σ : Type*} [Fintype σ] [DecidableEq σ]
    (S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)) (u v : σ → Fin 2 × Fin 2) :
    ((multiOp qubitPauliMat u)ᴴ * stabilizerProjFin2 S).trace *
        (multiOp qubitPauliMat v * stabilizerProjFin2 S).trace =
      (Matrix.pauliHermOp (pauliIdxEquiv σ u).1 (pauliIdxEquiv σ u).2 *
          stabilizerProjector S).trace *
        (Matrix.pauliHermOp (pauliIdxEquiv σ v).1 (pauliIdxEquiv σ v).2 *
          stabilizerProjector S).trace := by
  rw [stabilizerProjFin2_def, ← multiOp_qubitPauliMat_eq_submatrix_pauliHermOp,
    ← multiOp_qubitPauliMat_eq_submatrix_pauliHermOp, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, trace_submatrix_equiv,
    trace_submatrix_equiv, (isHermitian_pauliHermOp _ _).eq]

private lemma trace_multiOp_stabilizerProjFin2_mul {σ : Type*} [Fintype σ] [DecidableEq σ]
    (S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)) (u v : σ → Fin 2 × Fin 2) :
    ((multiOp qubitPauliMat u)ᴴ * stabilizerProjFin2 S *
        multiOp qubitPauliMat v * stabilizerProjFin2 S).trace =
      (Matrix.pauliHermOp (pauliIdxEquiv σ u).1 (pauliIdxEquiv σ u).2 * stabilizerProjector S *
        Matrix.pauliHermOp (pauliIdxEquiv σ v).1 (pauliIdxEquiv σ v).2 *
          stabilizerProjector S).trace := by
  rw [stabilizerProjFin2_def, ← multiOp_qubitPauliMat_eq_submatrix_pauliHermOp,
    ← multiOp_qubitPauliMat_eq_submatrix_pauliHermOp, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    trace_submatrix_equiv, (isHermitian_pauliHermOp _ _).eq]

/-! ### 1. Proposition 5.4 and Lemma 4.2: off-diagonal characterization -/

private def singleMulPhase (u₁ v₁ u₂ v₂ : ZMod 2) : ℂ :=
  if (u₁ = 0 ∧ v₁ = 0) ∨ (u₂ = 0 ∧ v₂ = 0) ∨ (u₁ = u₂ ∧ v₁ = v₂) then 1
  else if (u₁ = 1 ∧ v₁ = 0 ∧ u₂ = 0 ∧ v₂ = 1) ∨ (u₁ = 0 ∧ v₁ = 1 ∧ u₂ = 1 ∧ v₂ = 1) ∨
      (u₁ = 1 ∧ v₁ = 1 ∧ u₂ = 1 ∧ v₂ = 0) then -Complex.I
  else Complex.I

private lemma singleMulPhase_self (u v : ZMod 2) : singleMulPhase u v u v = 1 := by
  simp [singleMulPhase]

private lemma singleMulPhase_pow_four (u₁ v₁ u₂ v₂ : ZMod 2) :
    singleMulPhase u₁ v₁ u₂ v₂ ^ 4 = 1 := by
  have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
  have hnI4 : (-Complex.I : ℂ) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, neg_sq, Complex.I_sq]; norm_num
  simp only [singleMulPhase]; split_ifs <;> simp [hI4, hnI4]

private lemma singleMulPhase_ne_zero (u₁ v₁ u₂ v₂ : ZMod 2) :
    singleMulPhase u₁ v₁ u₂ v₂ ≠ 0 := fun h ↦ by
  have h4 := singleMulPhase_pow_four u₁ v₁ u₂ v₂; rw [h, zero_pow (by decide)] at h4
  exact zero_ne_one h4

private lemma pauliHermSingle_mul (u₁ v₁ u₂ v₂ : ZMod 2) :
    Matrix.pauliHermSingle u₁ v₁ * Matrix.pauliHermSingle u₂ v₂ =
      singleMulPhase u₁ v₁ u₂ v₂ • Matrix.pauliHermSingle (u₁ + u₂) (v₁ + v₂) := by
  have hz : (1 : ZMod 2) + 1 = 0 := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_cases u₁ with rfl | rfl <;> rcases zmod2_cases v₁ with rfl | rfl <;>
    rcases zmod2_cases u₂ with rfl | rfl <;> rcases zmod2_cases v₂ with rfl | rfl <;>
    ext y x <;> rcases zmod2_cases y with rfl | rfl <;> rcases zmod2_cases x with rfl | rfl <;>
    simp [singleMulPhase, Matrix.mul_apply, Matrix.one_apply, Matrix.pauliX_apply,
      Matrix.pauliZ_apply, Matrix.pauliY_apply, hz, h01, h10, show (1 : ZMod 2).val = 1 from rfl]

private lemma pauliHermOp_mul_pauliHermOp {σ : Type*} [Fintype σ] [DecidableEq σ]
    (a b a' b' : σ → ZMod 2) :
    Matrix.pauliHermOp a b * Matrix.pauliHermOp a' b' =
      (∏ i : σ, singleMulPhase (a i) (b i) (a' i) (b' i)) •
        Matrix.pauliHermOp (a + a') (b + b') := by
  rw [Matrix.pauliHermOp_def, Matrix.pauliHermOp_def, Matrix.pauliHermOp_def,
    Matrix.piKronecker_mul]
  ext y x; simp only [Matrix.piKronecker_apply, Matrix.smul_apply, smul_eq_mul,
    Pi.add_apply, pauliHermSingle_mul, Finset.prod_mul_distrib]

private lemma prod_singleMulPhase_ne_zero {σ : Type*} [Fintype σ] (a b a' b' : σ → ZMod 2) :
    (∏ i : σ, singleMulPhase (a i) (b i) (a' i) (b' i)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ singleMulPhase_ne_zero _ _ _ _

private lemma prod_singleMulPhase_eq_on {σ : Type*} [Fintype σ] (J : Finset σ)
    {a b a' b' : σ → ZMod 2} (h : ∀ s ∉ J, a s = a' s ∧ b s = b' s) :
    (∏ i : σ, singleMulPhase (a i) (b i) (a' i) (b' i)) =
      ∏ i ∈ J, singleMulPhase (a i) (b i) (a' i) (b' i) := by
  classical
  exact (Finset.prod_subset (Finset.subset_univ J) fun i _ hi ↦ by
    obtain ⟨h1, h2⟩ := h i hi; rw [h1, h2, singleMulPhase_self]).symm

private lemma smul_pauliHermOp_eq_smul {σ : Type*} [Fintype σ] {a b : σ → ZMod 2}
    {c₁ c₂ : ℂ} (h : c₁ • Matrix.pauliHermOp a b = c₂ • Matrix.pauliHermOp a b) : c₁ = c₂ := by
  classical
  have h1 := congrArg (· * Matrix.pauliHermOp a b) h
  simp only [Matrix.smul_mul, Matrix.pauliHermOp_mul_self] at h1
  simpa using congr_fun₂ h1 0 0

private lemma trace_pauliHermOp_mul_stabilizerProjector_mul_pauliHermOp_of_norm {σ : Type*}
    [Fintype σ] [DecidableEq σ] {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)}
    (hS : IsStabilizerSubgroup S) {a b a' b' : σ → ZMod 2} (_ha : normalizerSympMem S a b)
    (ha' : normalizerSympMem S a' b') :
    (Matrix.pauliHermOp a b * stabilizerProjector S * Matrix.pauliHermOp a' b' *
        stabilizerProjector S).trace =
      (∏ i : σ, singleMulPhase (a i) (b i) (a' i) (b' i)) *
        (Matrix.pauliHermOp (a + a') (b + b') * stabilizerProjector S).trace := by
  have hf := stabilizer_set_finite hS
  have hcomm : stabilizerProjector S * Matrix.pauliHermOp a' b' =
      Matrix.pauliHermOp a' b' * stabilizerProjector S := by
    rw [stabilizerProjector_eq_sum hf, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul,
      Matrix.mul_sum]; exact congrArg _ (Finset.sum_congr rfl fun U hU ↦
      ((normalizerSympMem_def S a' b').mp ha' U (hf.mem_toFinset.mp hU)).symm)
  rw [Matrix.mul_assoc _ (stabilizerProjector S), hcomm, ← Matrix.mul_assoc,
    Matrix.mul_assoc (Matrix.pauliHermOp a b * Matrix.pauliHermOp a' b'),
    stabilizerProjector_mul_self hf, pauliHermOp_mul_pauliHermOp, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul]

private lemma trace_pauliHermOp_mul_stabilizerProjector_mul_pauliHermOp_of_not_norm {σ : Type*}
    [Fintype σ] [DecidableEq σ] {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)}
    (hS : IsStabilizerSubgroup S) {a b a' b' : σ → ZMod 2}
    (hnot : ¬normalizerSympMem S a b ∨ ¬normalizerSympMem S a' b') :
    (Matrix.pauliHermOp a b * stabilizerProjector S * Matrix.pauliHermOp a' b' *
        stabilizerProjector S).trace = 0 := by
  have hf := stabilizer_set_finite hS
  have anti {x y : σ → ZMod 2} (hn : ¬normalizerSympMem S x y) :
      ∃ U ∈ S, Matrix.pauliHermOp x y * U.1 = -(U.1 * Matrix.pauliHermOp x y) := by
    obtain ⟨U, hU, hnc⟩ : ∃ U ∈ S, Matrix.pauliHermOp x y * U.1 ≠ U.1 * Matrix.pauliHermOp x y :=
      by simpa [normalizerSympMem_def] using hn
    have hc := Matrix.pauliGroup_mul_comm (pauliHermOpPauli x y) ⟨U, hS.1 hU⟩
    rw [pauliSymplecticRepr_pauliHermOpPauli, coe_pauliHermOpPauli] at hc
    have h1 := (zmod2_cases (symplecticPairing x y _ _)).resolve_left fun hz ↦ hnc <| by
      simpa [coe_pauliHermOpPauli] using congrArg (fun g : Matrix.pauliGroup σ ↦ g.1.1)
        ((Matrix.mem_pauliGroup_comm_iff (pauliHermOpPauli x y) ⟨U, hS.1 hU⟩).mpr
          (by simpa [pauliSymplecticRepr_pauliHermOpPauli] using hz)).eq
    exact ⟨U, hU, by simpa [coe_pauliHermOpPauli, h1, show (1 : ZMod 2).val = 1 from rfl] using hc⟩
  have hSPU {U : Matrix.unitaryGroup (σ → ZMod 2) ℂ} (hU : U ∈ S) :
      stabilizerProjector S * U.1 = stabilizerProjector S := by
    simpa [(isHermitian_stabilizerProjector hS).eq, (hS.isHermitian hU).eq] using
      congrArg Matrix.conjTranspose (mul_stabilizerProjector_eq_self hf hU)
  set M := Matrix.pauliHermOp a b * stabilizerProjector S *
    Matrix.pauliHermOp a' b' * stabilizerProjector S
  rcases hnot with hn | hn
  · obtain ⟨U, hU, ha⟩ := anti hn
    have hM : M.trace = -M.trace := by
      calc M.trace = (M * U.1).trace := by simp only [M, Matrix.mul_assoc, hSPU hU]
        _ = (U.1 * M).trace := Matrix.trace_mul_comm M U.1
        _ = -M.trace := by
            rw [← Matrix.trace_neg]; congr 1
            simp only [M, ← Matrix.mul_assoc, ← neg_eq_iff_eq_neg.mpr ha, Matrix.neg_mul]
            rw [Matrix.mul_assoc _ U.1 (stabilizerProjector S),
              mul_stabilizerProjector_eq_self hf hU]
    exact mul_left_cancel₀ two_ne_zero (by linear_combination hM)
  · obtain ⟨U, hU, ha⟩ := anti hn
    have hM : M.trace = -M.trace := by
      rw [← Matrix.trace_neg]; congr 1
      calc M = Matrix.pauliHermOp a b * (stabilizerProjector S * U.1) *
            Matrix.pauliHermOp a' b' * stabilizerProjector S := by simp only [M, hSPU hU]
        _ = Matrix.pauliHermOp a b * stabilizerProjector S * (U.1 * Matrix.pauliHermOp a' b') *
            stabilizerProjector S := by simp only [Matrix.mul_assoc]
        _ = -(Matrix.pauliHermOp a b * stabilizerProjector S * (Matrix.pauliHermOp a' b' * U.1) *
            stabilizerProjector S) := by
          rw [← neg_eq_iff_eq_neg.mpr ha, Matrix.mul_neg, Matrix.neg_mul]
        _ = -M := by simp only [M, Matrix.mul_assoc, mul_stabilizerProjector_eq_self hf hU]
    exact mul_left_cancel₀ two_ne_zero (by linear_combination hM)

private lemma legsInsert_sum_mod2 {σ : Type*} [DecidableEq σ] (J : Finset σ)
    (e e' : J → Fin 2 × Fin 2) (f : {s : σ // s ∉ J} → Fin 2 × Fin 2) :
    (pauliIdxEquiv σ (legsInsert J e f)).1 + (pauliIdxEquiv σ (legsInsert J e' f)).1 =
      (fun s ↦ if h : s ∈ J then finTwoEquivZModTwo (e ⟨s, h⟩).1 +
        finTwoEquivZModTwo (e' ⟨s, h⟩).1 else 0) ∧
    (pauliIdxEquiv σ (legsInsert J e f)).2 + (pauliIdxEquiv σ (legsInsert J e' f)).2 =
      (fun s ↦ if h : s ∈ J then finTwoEquivZModTwo (e ⟨s, h⟩).2 +
        finTwoEquivZModTwo (e' ⟨s, h⟩).2 else 0) := by
  constructor <;> ext s <;> by_cases hs : s ∈ J <;>
    simp [hs, CharTwo.add_self_eq_zero]

private lemma pauliIdxEquiv_legsInsert_eq_off {σ : Type*} [DecidableEq σ] (J : Finset σ)
    (e e' : J → Fin 2 × Fin 2) (f : {s : σ // s ∉ J} → Fin 2 × Fin 2) {s : σ} (hs : s ∉ J) :
    (pauliIdxEquiv σ (legsInsert J e f)).1 s = (pauliIdxEquiv σ (legsInsert J e' f)).1 s ∧
    (pauliIdxEquiv σ (legsInsert J e f)).2 s = (pauliIdxEquiv σ (legsInsert J e' f)).2 s := by
  simp [hs]

private lemma symp_eq_of_off_eq {σ : Type*} [Fintype σ] (j : σ)
    {a b a' b' : σ → ZMod 2} (hoff : ∀ s ≠ j, a s = a' s ∧ b s = b' s)
    (horth : symplecticPairing a b a' b' = 0) :
    a j * b' j + b j * a' j = 0 := by
  rw [symplecticPairing_def, dotProduct, dotProduct, ← Finset.sum_add_distrib,
    Finset.sum_eq_single j] at horth
  · exact horth
  · intro s _ hs; obtain ⟨h1, h2⟩ := hoff s hs
    rw [h1, h2, mul_comm (a' s), CharTwo.add_self_eq_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma pauliHermSingle_pair_comm_eq_zero_iff (p p' : Fin 2 × Fin 2) (hp : p ≠ p') :
    finTwoEquivZModTwo p.1 * finTwoEquivZModTwo p'.2 +
        finTwoEquivZModTwo p.2 * finTwoEquivZModTwo p'.1 = 0 ↔ p = (0, 0) ∨ p' = (0, 0) := by
  rcases p with ⟨a, b⟩; rcases p' with ⟨a', b'⟩
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp_all [finTwoEquivZModTwo_apply]

private lemma singleMulPhase_star_eq_self_iff {p p' : Fin 2 × Fin 2} (hp : p ≠ p') :
    star (singleMulPhase (finTwoEquivZModTwo p.1) (finTwoEquivZModTwo p.2)
        (finTwoEquivZModTwo p'.1) (finTwoEquivZModTwo p'.2)) =
      singleMulPhase (finTwoEquivZModTwo p.1) (finTwoEquivZModTwo p.2)
        (finTwoEquivZModTwo p'.1) (finTwoEquivZModTwo p'.2) ↔ p = (0, 0) ∨ p' = (0, 0) := by
  rcases p with ⟨a, b⟩; rcases p' with ⟨a', b'⟩
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp_all [singleMulPhase, finTwoEquivZModTwo_apply, Complex.ext_iff] <;> norm_num

private lemma singleMulPhase_eq_one_of_eq_zero {p p' : Fin 2 × Fin 2}
    (hp0 : p = (0, 0) ∨ p' = (0, 0)) :
    singleMulPhase (finTwoEquivZModTwo p.1) (finTwoEquivZModTwo p.2)
      (finTwoEquivZModTwo p'.1) (finTwoEquivZModTwo p'.2) = 1 := by
  rcases hp0 with rfl | rfl <;> simp [singleMulPhase]

private lemma singletonLeg_sum_single {σ : Type*} [DecidableEq σ] (j : σ) (p p' : Fin 2 × Fin 2) :
    (fun s : σ ↦ if h : s ∈ ({j} : Finset σ) then
      finTwoEquivZModTwo ((singletonLegEquiv j _ p) ⟨s, h⟩).1 +
        finTwoEquivZModTwo ((singletonLegEquiv j _ p') ⟨s, h⟩).1 else 0) =
      Pi.single j (finTwoEquivZModTwo p.1 + finTwoEquivZModTwo p'.1) ∧
    (fun s : σ ↦ if h : s ∈ ({j} : Finset σ) then
      finTwoEquivZModTwo ((singletonLegEquiv j _ p) ⟨s, h⟩).2 +
        finTwoEquivZModTwo ((singletonLegEquiv j _ p') ⟨s, h⟩).2 else 0) =
      Pi.single j (finTwoEquivZModTwo p.2 + finTwoEquivZModTwo p'.2) :=
  ⟨funext fun s ↦ by by_cases hs : s = j <;> simp [hs],
   funext fun s ↦ by by_cases hs : s = j <;> simp [hs]⟩

private lemma isSignedPauliMem_singleton_pair {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (j : σ) {p p' : Fin 2 × Fin 2}
    (hp0 : p = (0, 0) ∨ p' = (0, 0))
    (hmem : isSignedPauliMem S
      (Pi.single j (finTwoEquivZModTwo p.1 + finTwoEquivZModTwo p'.1))
      (Pi.single j (finTwoEquivZModTwo p.2 + finTwoEquivZModTwo p'.2))) :
    isSignedPauliMem S
      (pauliIdxEquiv σ (legsInsert {j} (singletonLegEquiv j _ p) fun _ ↦ (0, 0))).1
      (pauliIdxEquiv σ (legsInsert {j} (singletonLegEquiv j _ p) fun _ ↦ (0, 0))).2 ∧
    isSignedPauliMem S
      (pauliIdxEquiv σ (legsInsert {j} (singletonLegEquiv j _ p') fun _ ↦ (0, 0))).1
      (pauliIdxEquiv σ (legsInsert {j} (singletonLegEquiv j _ p') fun _ ↦ (0, 0))).2 := by
  have hzero : isSignedPauliMem S (0 : σ → ZMod 2) (0 : σ → ZMod 2) :=
    (isSignedPauliMem_def _ _ _).mpr ⟨true, 1, S.one_mem, by simp [Matrix.pauliHermOp_def]⟩
  have hins (q : Fin 2 × Fin 2) :
      pauliIdxEquiv σ (legsInsert {j} (singletonLegEquiv j _ q) fun _ ↦ (0, 0)) =
        (Pi.single j (finTwoEquivZModTwo q.1), Pi.single j (finTwoEquivZModTwo q.2)) := by
    ext s <;> by_cases hs : s = j <;> simp [hs]
  rw [hins p, hins p']
  have h0f : finTwoEquivZModTwo (0 : Fin 2) = 0 := rfl
  rcases hp0 with rfl | rfl
  · dsimp only; rw [h0f, Pi.single_zero, zero_add, zero_add] at *; exact ⟨hzero, hmem⟩
  · dsimp only; rw [h0f, Pi.single_zero, add_zero, add_zero] at *; exact ⟨hmem, hzero⟩

/-- **Proposition 5.4 (part 1)**: `tensorEnumA` entry `(e, e')` at `stabilizerProjFin2 S` is
nonzero iff some off-`J` Pauli string extends both `e` and `e'` into `S`. -/
theorem tensorEnumA_stabilizerProjFin2_ne_zero_iff {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    (J : Finset σ) (e e' : J → Fin 2 × Fin 2) :
    tensorEnumA qubitPauliMat (0, 0) J (stabilizerProjFin2 S) (stabilizerProjFin2 S) e e' ≠ 0 ↔
      ∃ f : {s : σ // s ∉ J} → Fin 2 × Fin 2,
        isSignedPauliMem S (pauliIdxEquiv σ (legsInsert J e f)).1
          (pauliIdxEquiv σ (legsInsert J e f)).2 ∧
        isSignedPauliMem S (pauliIdxEquiv σ (legsInsert J e' f)).1
          (pauliIdxEquiv σ (legsInsert J e' f)).2 := by
  classical
  let P := fun f : {s : σ // s ∉ J} → Fin 2 × Fin 2 ↦
    isSignedPauliMem S (pauliIdxEquiv σ (legsInsert J e f)).1
      (pauliIdxEquiv σ (legsInsert J e f)).2 ∧
    isSignedPauliMem S (pauliIdxEquiv σ (legsInsert J e' f)).1
      (pauliIdxEquiv σ (legsInsert J e' f)).2
  let v := fun f : {s : σ // s ∉ J} → Fin 2 × Fin 2 ↦
    ((multiOp qubitPauliMat (legsInsert J e f))ᴴ * stabilizerProjFin2 S).trace *
      (multiOp qubitPauliMat (legsInsert J e' f) * stabilizerProjFin2 S).trace
  have hvn : ∀ f, ¬P f → v f = 0 := fun f hnf ↦ by
    rw [not_and_or] at hnf; dsimp only [v]; rw [trace_multiOp_stabilizerProjFin2]
    rcases hnf with h1 | h2
    · rw [trace_pauliHermOp_mul_stabilizerProjector_of_notMem hS h1, zero_mul]
    · rw [trace_pauliHermOp_mul_stabilizerProjector_of_notMem hS h2, mul_zero]
  rw [tensorEnumA_apply]
  by_cases hex : ∃ f₀, P f₀
  · rcases hex with ⟨f₀, hf₀⟩
    obtain ⟨s₁₀, U₁₀, hU₁₀, hm₁₀⟩ := (isSignedPauliMem_def _ _ _).mp hf₀.1
    obtain ⟨s₂₀, U₂₀, hU₂₀, hm₂₀⟩ := (isSignedPauliMem_def _ _ _).mp hf₀.2
    let c₀ : ℂ := ((if s₁₀ then (1 : ℂ) else -1) * (if s₂₀ then (1 : ℂ) else -1)) *
      (Module.finrank ℂ (stabilizerCodespace S) : ℂ) ^ 2
    have hfk : (Module.finrank ℂ (stabilizerCodespace S) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (finrank_stabilizerCodespace_pos hS).ne'
    have hc₀ : c₀ ≠ 0 := mul_ne_zero (mul_ne_zero (by cases s₁₀ <;> norm_num)
      (by cases s₂₀ <;> norm_num)) (pow_ne_zero 2 hfk)
    have hsum_eq : ∀ f,
        (pauliIdxEquiv σ (legsInsert J e f)).1 + (pauliIdxEquiv σ (legsInsert J e' f)).1 =
          (pauliIdxEquiv σ (legsInsert J e f₀)).1 + (pauliIdxEquiv σ (legsInsert J e' f₀)).1 ∧
        (pauliIdxEquiv σ (legsInsert J e f)).2 + (pauliIdxEquiv σ (legsInsert J e' f)).2 =
          (pauliIdxEquiv σ (legsInsert J e f₀)).2 + (pauliIdxEquiv σ (legsInsert J e' f₀)).2 :=
      fun f ↦ ⟨(legsInsert_sum_mod2 J e e' f).1.trans (legsInsert_sum_mod2 J e e' f₀).1.symm,
        (legsInsert_sum_mod2 J e e' f).2.trans (legsInsert_sum_mod2 J e e' f₀).2.symm⟩
    have hphase_eq (f : {s : σ // s ∉ J} → Fin 2 × Fin 2) :
        (∏ i : σ, singleMulPhase ((pauliIdxEquiv σ (legsInsert J e f)).1 i)
          ((pauliIdxEquiv σ (legsInsert J e f)).2 i)
          ((pauliIdxEquiv σ (legsInsert J e' f)).1 i)
          ((pauliIdxEquiv σ (legsInsert J e' f)).2 i)) =
        (∏ i : σ, singleMulPhase ((pauliIdxEquiv σ (legsInsert J e f₀)).1 i)
          ((pauliIdxEquiv σ (legsInsert J e f₀)).2 i)
          ((pauliIdxEquiv σ (legsInsert J e' f₀)).1 i)
          ((pauliIdxEquiv σ (legsInsert J e' f₀)).2 i)) := by
      rw [prod_singleMulPhase_eq_on J (fun s hs ↦ pauliIdxEquiv_legsInsert_eq_off J e e' f hs),
        prod_singleMulPhase_eq_on J (fun s hs ↦ pauliIdxEquiv_legsInsert_eq_off J e e' f₀ hs)]
      exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
    have hrepr_pm {U : Matrix.unitaryGroup (σ → ZMod 2) ℂ} (hU : U ∈ S) {s : Bool}
        {a b : σ → ZMod 2} (hm : U.1 = (if s then (1 : ℂ) else -1) • Matrix.pauliHermOp a b) :
        Matrix.pauliSymplecticRepr ⟨U, hS.1 hU⟩ = (a, b) :=
      (Matrix.pauliSymplecticRepr_eq_iff _ _ _).mpr
        ⟨_, hm.trans (pm_smul_pauliHermOp_eq_phase s a b)⟩
    have hv : ∀ f, (P f → v f = c₀) ∧ (¬P f → v f = 0) := fun f ↦ ⟨fun hf ↦ by
      obtain ⟨s₁, U₁, hU₁, hm₁⟩ := (isSignedPauliMem_def _ _ _).mp hf.1
      obtain ⟨s₂, U₂, hU₂, hm₂⟩ := (isSignedPauliMem_def _ _ _).mp hf.2
      have hrepr : Matrix.pauliSymplecticRepr ⟨U₁ * U₂, hS.1 (mul_mem hU₁ hU₂)⟩ =
          Matrix.pauliSymplecticRepr ⟨U₁₀ * U₂₀, hS.1 (mul_mem hU₁₀ hU₂₀)⟩ := by
        have hmul1 : (⟨U₁ * U₂, hS.1 (mul_mem hU₁ hU₂)⟩ : Matrix.pauliGroup σ) =
            ⟨U₁, hS.1 hU₁⟩ * ⟨U₂, hS.1 hU₂⟩ := rfl
        have hmul2 : (⟨U₁₀ * U₂₀, hS.1 (mul_mem hU₁₀ hU₂₀)⟩ : Matrix.pauliGroup σ) =
            ⟨U₁₀, hS.1 hU₁₀⟩ * ⟨U₂₀, hS.1 hU₂₀⟩ := rfl
        rw [hmul1, hmul2, Matrix.pauliSymplecticRepr_mul, Matrix.pauliSymplecticRepr_mul,
          hrepr_pm hU₁ hm₁, hrepr_pm hU₂ hm₂, hrepr_pm hU₁₀ hm₁₀, hrepr_pm hU₂₀ hm₂₀]
        exact Prod.ext (hsum_eq f).1 (hsum_eq f).2
      have hUU : (U₁ * U₂).1 = (U₁₀ * U₂₀).1 := congrArg Subtype.val
        (pauliSymplecticRepr_stabilizer_inj hS (mul_mem hU₁ hU₂) (mul_mem hU₁₀ hU₂₀) hrepr)
      simp only [Submonoid.coe_mul, hm₁, hm₂, hm₁₀, hm₂₀, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, pauliHermOp_mul_pauliHermOp, (hsum_eq f).1, (hsum_eq f).2, hphase_eq f,
        ← mul_assoc] at hUU
      have hsgn := mul_right_cancel₀ (prod_singleMulPhase_ne_zero _ _ _ _)
        (smul_pauliHermOp_eq_smul hUU)
      dsimp only [v]; rw [trace_multiOp_stabilizerProjFin2,
        trace_pauliHermOp_mul_stabilizerProjector_of_mem hS hU₁ hm₁,
        trace_pauliHermOp_mul_stabilizerProjector_of_mem hS hU₂ hm₂]
      dsimp only [c₀]; linear_combination
        ((Module.finrank ℂ (stabilizerCodespace S) : ℂ) ^ 2) * hsgn, hvn f⟩
    exact (poly_sum_C_mul_X_pow_ne_zero P c₀ hc₀ v hv (opWeight (0, 0))).trans
      ⟨fun _ ↦ ⟨f₀, hf₀⟩, fun _ ↦ ⟨f₀, hf₀⟩⟩
  · have h0 : (∑ f : {s : σ // s ∉ J} → Fin 2 × Fin 2,
        Polynomial.C (v f) * Polynomial.X ^ opWeight (0, 0) f) = 0 :=
      Finset.sum_eq_zero fun f _ ↦ by rw [hvn f fun hf ↦ hex ⟨f, hf⟩, map_zero, zero_mul]
    exact ⟨fun hne ↦ absurd h0 hne, fun hex' ↦ absurd hex' hex⟩

/-- **Proposition 5.4 (part 2)**: `tensorEnumB` entry `(e, e')` at `stabilizerProjFin2 S` is
nonzero iff some off-`J` Pauli string extends both `e` and `e'` into `N(S)` and `(e + e') ⊗_J I`
lies in `±S`. -/
theorem tensorEnumB_stabilizerProjFin2_ne_zero_iff {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    (J : Finset σ) (e e' : J → Fin 2 × Fin 2) :
    tensorEnumB qubitPauliMat (0, 0) J (stabilizerProjFin2 S) (stabilizerProjFin2 S) e e' ≠ 0 ↔
      (∃ f : {s : σ // s ∉ J} → Fin 2 × Fin 2,
        normalizerSympMem S (pauliIdxEquiv σ (legsInsert J e f)).1
          (pauliIdxEquiv σ (legsInsert J e f)).2 ∧
        normalizerSympMem S (pauliIdxEquiv σ (legsInsert J e' f)).1
          (pauliIdxEquiv σ (legsInsert J e' f)).2) ∧
      isSignedPauliMem S
        (fun s ↦ if h : s ∈ J then finTwoEquivZModTwo (e ⟨s, h⟩).1 +
          finTwoEquivZModTwo (e' ⟨s, h⟩).1 else 0)
        (fun s ↦ if h : s ∈ J then finTwoEquivZModTwo (e ⟨s, h⟩).2 +
          finTwoEquivZModTwo (e' ⟨s, h⟩).2 else 0) := by
  classical
  let a₀ : σ → ZMod 2 := fun s ↦ if h : s ∈ J then
    finTwoEquivZModTwo (e ⟨s, h⟩).1 + finTwoEquivZModTwo (e' ⟨s, h⟩).1 else 0
  let b₀ : σ → ZMod 2 := fun s ↦ if h : s ∈ J then
    finTwoEquivZModTwo (e ⟨s, h⟩).2 + finTwoEquivZModTwo (e' ⟨s, h⟩).2 else 0
  let ph₀ : ℂ := ∏ i : J, singleMulPhase (finTwoEquivZModTwo (e i).1)
    (finTwoEquivZModTwo (e i).2) (finTwoEquivZModTwo (e' i).1) (finTwoEquivZModTwo (e' i).2)
  have hph₀_eq (f : {s : σ // s ∉ J} → Fin 2 × Fin 2) :
      (∏ i : σ, singleMulPhase ((pauliIdxEquiv σ (legsInsert J e f)).1 i)
        ((pauliIdxEquiv σ (legsInsert J e f)).2 i) ((pauliIdxEquiv σ (legsInsert J e' f)).1 i)
        ((pauliIdxEquiv σ (legsInsert J e' f)).2 i)) = ph₀ := by
    rw [prod_singleMulPhase_eq_on J (fun s hs ↦ pauliIdxEquiv_legsInsert_eq_off J e e' f hs)]
    dsimp only [ph₀]; rw [← Finset.prod_coe_sort J]
    exact Finset.prod_congr rfl fun i _ ↦ by simp
  have hph₀_ne : ph₀ ≠ 0 := by
    dsimp only [ph₀]; exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ singleMulPhase_ne_zero _ _ _ _
  let P := fun f : {s : σ // s ∉ J} → Fin 2 × Fin 2 ↦
    normalizerSympMem S (pauliIdxEquiv σ (legsInsert J e f)).1
      (pauliIdxEquiv σ (legsInsert J e f)).2 ∧
    normalizerSympMem S (pauliIdxEquiv σ (legsInsert J e' f)).1
      (pauliIdxEquiv σ (legsInsert J e' f)).2
  let w := fun f : {s : σ // s ∉ J} → Fin 2 × Fin 2 ↦
    ((multiOp qubitPauliMat (legsInsert J e f))ᴴ * stabilizerProjFin2 S *
      multiOp qubitPauliMat (legsInsert J e' f) * stabilizerProjFin2 S).trace
  rw [tensorEnumB_apply]
  by_cases hmem : isSignedPauliMem S a₀ b₀
  · obtain ⟨s₀, U₀, hU₀, hm₀⟩ := (isSignedPauliMem_def _ _ _).mp hmem
    let c₀ : ℂ := ph₀ * ((if s₀ then (1 : ℂ) else -1) *
      (Module.finrank ℂ (stabilizerCodespace S) : ℂ))
    have hc₀ : c₀ ≠ 0 := mul_ne_zero hph₀_ne (mul_ne_zero (by cases s₀ <;> norm_num)
      (Nat.cast_ne_zero.mpr (finrank_stabilizerCodespace_pos hS).ne'))
    have hw : ∀ f, (P f → w f = c₀) ∧ (¬P f → w f = 0) := fun f ↦ ⟨fun hf ↦ by
      dsimp only [w]
      rw [trace_multiOp_stabilizerProjFin2_mul,
        trace_pauliHermOp_mul_stabilizerProjector_mul_pauliHermOp_of_norm hS hf.1 hf.2,
        hph₀_eq f, (legsInsert_sum_mod2 J e e' f).1, (legsInsert_sum_mod2 J e e' f).2,
        trace_pauliHermOp_mul_stabilizerProjector_of_mem hS hU₀ hm₀],
      fun hnf ↦ by
      dsimp only [w]
      rw [trace_multiOp_stabilizerProjFin2_mul,
        trace_pauliHermOp_mul_stabilizerProjector_mul_pauliHermOp_of_not_norm hS
          (not_and_or.mp hnf)]⟩
    exact (poly_sum_C_mul_X_pow_ne_zero P c₀ hc₀ w hw (opWeight (0, 0))).trans
      (iff_self_and.mpr fun _ ↦ hmem)
  · have hzero : ∀ f, w f = 0 := fun f ↦ by
      dsimp only [w]; rw [trace_multiOp_stabilizerProjFin2_mul]
      by_cases hf : P f
      · rw [trace_pauliHermOp_mul_stabilizerProjector_mul_pauliHermOp_of_norm hS hf.1 hf.2,
          (legsInsert_sum_mod2 J e e' f).1, (legsInsert_sum_mod2 J e e' f).2,
          trace_pauliHermOp_mul_stabilizerProjector_of_notMem hS hmem, mul_zero]
      · exact trace_pauliHermOp_mul_stabilizerProjector_mul_pauliHermOp_of_not_norm hS
          (not_and_or.mp hf)
    have h0 : (∑ f : {s : σ // s ∉ J} → Fin 2 × Fin 2,
        Polynomial.C (w f) * Polynomial.X ^ opWeight (0, 0) f) = 0 :=
      Finset.sum_eq_zero fun f _ ↦ by rw [hzero f, map_zero, zero_mul]
    exact ⟨fun hne ↦ absurd h0 hne, fun ⟨_, hm⟩ ↦ absurd hm hmem⟩

/-- Necessary condition from Proposition 5.4: if `tensorEnumA` entry `(e, e')` is nonzero, then
`(e + e') ⊗_J I` lies in `isSignedPauliMem S`. -/
theorem tensorEnumA_stabilizerProjFin2_ne_implies_prod_mem {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    (J : Finset σ) (e e' : J → Fin 2 × Fin 2)
    (hne : tensorEnumA qubitPauliMat (0, 0) J (stabilizerProjFin2 S) (stabilizerProjFin2 S)
      e e' ≠ 0) :
    isSignedPauliMem S
      (fun s ↦ if h : s ∈ J then finTwoEquivZModTwo (e ⟨s, h⟩).1 +
        finTwoEquivZModTwo (e' ⟨s, h⟩).1 else 0)
      (fun s ↦ if h : s ∈ J then finTwoEquivZModTwo (e ⟨s, h⟩).2 +
        finTwoEquivZModTwo (e' ⟨s, h⟩).2 else 0) := by
  obtain ⟨f, hf1, hf2⟩ := (tensorEnumA_stabilizerProjFin2_ne_zero_iff hS J e e').mp hne
  obtain ⟨U₁, hU₁, hr₁⟩ := (hasSympReprIn_def _ hS _ _).mp
    ((isSignedPauliMem_iff_hasSympReprIn hS _ _).mp hf1)
  obtain ⟨U₂, hU₂, hr₂⟩ := (hasSympReprIn_def _ hS _ _).mp
    ((isSignedPauliMem_iff_hasSympReprIn hS _ _).mp hf2)
  refine (isSignedPauliMem_iff_hasSympReprIn hS _ _).mpr ((hasSympReprIn_def _ hS _ _).mpr
    ⟨U₁ * U₂, mul_mem hU₁ hU₂, ?_⟩)
  have hmul : (⟨U₁ * U₂, hS.1 (mul_mem hU₁ hU₂)⟩ : Matrix.pauliGroup σ) =
      ⟨U₁, hS.1 hU₁⟩ * ⟨U₂, hS.1 hU₂⟩ := rfl
  rw [hmul, Matrix.pauliSymplecticRepr_mul, hr₁, hr₂]
  exact Prod.ext (legsInsert_sum_mod2 J e e' f).1 (legsInsert_sum_mod2 J e e' f).2

/-- **Lemma 4.2 (part 1)**: off-diagonal `vectorEnumA` entry `(p, p')` at `stabilizerProjFin2 S` is
nonzero iff one index is identity and `(p + p') ⊗_j I` lies in `isSignedPauliMem S`. -/
theorem vectorEnumA_stabilizerProjFin2_ne_zero_iff {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    (j : σ) {p p' : Fin 2 × Fin 2} (hp : p ≠ p') :
    vectorEnumA qubitPauliMat (0, 0) j (stabilizerProjFin2 S) (stabilizerProjFin2 S) p p' ≠ 0 ↔
      (p = (0, 0) ∨ p' = (0, 0)) ∧
        isSignedPauliMem S
          (Pi.single j (finTwoEquivZModTwo p.1 + finTwoEquivZModTwo p'.1))
          (Pi.single j (finTwoEquivZModTwo p.2 + finTwoEquivZModTwo p'.2)) := by
  obtain ⟨hpi₁, hpi₂⟩ := singletonLeg_sum_single j p p'
  rw [← tensorEnumA_singleton_apply]
  constructor
  · intro hne
    have hmem := tensorEnumA_stabilizerProjFin2_ne_implies_prod_mem hS {j}
      (singletonLegEquiv j _ p) (singletonLegEquiv j _ p') hne
    rw [hpi₁, hpi₂] at hmem
    obtain ⟨f, hf1, hf2⟩ := (tensorEnumA_stabilizerProjFin2_ne_zero_iff hS {j}
      (singletonLegEquiv j _ p) (singletonLegEquiv j _ p')).mp hne
    obtain ⟨U₁, hU₁, hr₁⟩ := (hasSympReprIn_def _ hS _ _).mp
      ((isSignedPauliMem_iff_hasSympReprIn hS _ _).mp hf1)
    obtain ⟨U₂, hU₂, hr₂⟩ := (hasSympReprIn_def _ hS _ _).mp
      ((isSignedPauliMem_iff_hasSympReprIn hS _ _).mp hf2)
    have hcomm := (Matrix.mem_pauliGroup_comm_iff ⟨U₁, hS.1 hU₁⟩ ⟨U₂, hS.1 hU₂⟩).mp
      (Subtype.ext (hS.2.1 U₁ hU₁ U₂ hU₂))
    rw [hr₁, hr₂] at hcomm
    have horth := symp_eq_of_off_eq j (fun s hs ↦ by simp [hs]) hcomm
    simp only [pauliIdxEquiv_apply, legsInsert_of_mem (Finset.mem_singleton_self j),
      singletonLegEquiv_apply] at horth
    exact ⟨(pauliHermSingle_pair_comm_eq_zero_iff p p' hp).mp horth, hmem⟩
  · rintro ⟨hp0, hmem⟩
    rw [tensorEnumA_stabilizerProjFin2_ne_zero_iff hS]
    exact ⟨fun _ ↦ (0, 0), isSignedPauliMem_singleton_pair j hp0 hmem⟩

/-- Literal single-site Hermitian product characterization for Lemma 4.2. -/
theorem single_site_prod_mem_iff {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    (j : σ) {p p' : Fin 2 × Fin 2} (hp : p ≠ p') :
    (∃ (s : Bool) (U : Matrix.unitaryGroup (σ → ZMod 2) ℂ), U ∈ S ∧
      (U.1 : Matrix (σ → ZMod 2) _ ℂ) = (if s then (1 : ℂ) else -1) •
        (Matrix.piKronecker fun s' ↦ if s' = j then
          Matrix.pauliHermSingle (finTwoEquivZModTwo p.1) (finTwoEquivZModTwo p.2) *
            Matrix.pauliHermSingle (finTwoEquivZModTwo p'.1) (finTwoEquivZModTwo p'.2)
          else 1)) ↔
      (p = (0, 0) ∨ p' = (0, 0)) ∧
        isSignedPauliMem S
          (Pi.single j (finTwoEquivZModTwo p.1 + finTwoEquivZModTwo p'.1))
          (Pi.single j (finTwoEquivZModTwo p.2 + finTwoEquivZModTwo p'.2)) := by
  have hpi : (Matrix.piKronecker fun s' ↦ if s' = j then
        Matrix.pauliHermSingle (finTwoEquivZModTwo p.1) (finTwoEquivZModTwo p.2) *
          Matrix.pauliHermSingle (finTwoEquivZModTwo p'.1) (finTwoEquivZModTwo p'.2) else 1) =
      singleMulPhase (finTwoEquivZModTwo p.1) (finTwoEquivZModTwo p.2)
        (finTwoEquivZModTwo p'.1) (finTwoEquivZModTwo p'.2) •
        Matrix.pauliHermOp (Pi.single j (finTwoEquivZModTwo p.1 + finTwoEquivZModTwo p'.1))
          (Pi.single j (finTwoEquivZModTwo p.2 + finTwoEquivZModTwo p'.2)) := by
    rw [Matrix.pauliHermOp_def]; ext y x
    simp only [Matrix.piKronecker_apply, Matrix.smul_apply, smul_eq_mul]
    have hf (s' : σ) :
        (if s' = j then Matrix.pauliHermSingle (finTwoEquivZModTwo p.1) (finTwoEquivZModTwo p.2) *
          Matrix.pauliHermSingle (finTwoEquivZModTwo p'.1) (finTwoEquivZModTwo p'.2) else 1)
          (y s') (x s') =
        (if s' = j then singleMulPhase (finTwoEquivZModTwo p.1) (finTwoEquivZModTwo p.2)
          (finTwoEquivZModTwo p'.1) (finTwoEquivZModTwo p'.2) else 1) *
          Matrix.pauliHermSingle
            ((Pi.single j (finTwoEquivZModTwo p.1 + finTwoEquivZModTwo p'.1) : σ → ZMod 2) s')
            ((Pi.single j (finTwoEquivZModTwo p.2 + finTwoEquivZModTwo p'.2) : σ → ZMod 2) s')
            (y s') (x s') := by
      by_cases hs : s' = j
      · simp [hs, pauliHermSingle_mul]
      · simp [hs, Matrix.pauliHermSingle_zero_zero]
    simp_rw [hf, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ]; simp
  rw [hpi]
  constructor
  · rintro ⟨s, U, hU, hmat⟩
    rw [smul_smul] at hmat
    have hH : star ((if s then (1 : ℂ) else -1) * singleMulPhase (finTwoEquivZModTwo p.1)
          (finTwoEquivZModTwo p.2) (finTwoEquivZModTwo p'.1) (finTwoEquivZModTwo p'.2)) •
        Matrix.pauliHermOp (Pi.single j (finTwoEquivZModTwo p.1 + finTwoEquivZModTwo p'.1))
          (Pi.single j (finTwoEquivZModTwo p.2 + finTwoEquivZModTwo p'.2)) =
        ((if s then (1 : ℂ) else -1) * singleMulPhase (finTwoEquivZModTwo p.1)
          (finTwoEquivZModTwo p.2) (finTwoEquivZModTwo p'.1) (finTwoEquivZModTwo p'.2)) •
        Matrix.pauliHermOp (Pi.single j (finTwoEquivZModTwo p.1 + finTwoEquivZModTwo p'.1))
          (Pi.single j (finTwoEquivZModTwo p.2 + finTwoEquivZModTwo p'.2)) := by
      have h1 := congrArg Matrix.conjTranspose hmat
      rw [(hS.isHermitian hU).eq, hmat, Matrix.conjTranspose_smul,
        (isHermitian_pauliHermOp _ _).eq] at h1
      exact h1.symm
    have hs_eq := smul_pauliHermOp_eq_smul hH
    have hsgn : star (if s then (1 : ℂ) else -1) = (if s then (1 : ℂ) else -1) := by
      cases s <;> simp
    have hsgn_ne : (if s then (1 : ℂ) else -1) ≠ 0 := by cases s <;> norm_num
    rw [star_mul, mul_comm (star (singleMulPhase _ _ _ _)), hsgn] at hs_eq
    have hp0 := (singleMulPhase_star_eq_self_iff hp).mp (mul_left_cancel₀ hsgn_ne hs_eq)
    rw [singleMulPhase_eq_one_of_eq_zero hp0, mul_one] at hmat
    exact ⟨hp0, (isSignedPauliMem_def _ _ _).mpr ⟨s, U, hU, hmat⟩⟩
  · rintro ⟨hp0, hmem⟩
    obtain ⟨s, U, hU, hmat⟩ := (isSignedPauliMem_def _ _ _).mp hmem
    refine ⟨s, U, hU, ?_⟩
    rw [singleMulPhase_eq_one_of_eq_zero hp0, one_smul]
    exact hmat

/-- **Lemma 4.2 (part 2)**: for `p ≠ p'`, `vectorEnumB` entry `(p, p')` is nonzero iff
`vectorEnumA` entry `(p, p')` is nonzero. -/
theorem vectorEnumB_stabilizerProjFin2_ne_zero_iff_vectorEnumA {σ : Type*} [Fintype σ]
    [DecidableEq σ] {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)}
    (hS : IsStabilizerSubgroup S) (j : σ) {p p' : Fin 2 × Fin 2} (hp : p ≠ p') :
    vectorEnumB qubitPauliMat (0, 0) j (stabilizerProjFin2 S) (stabilizerProjFin2 S) p p' ≠ 0 ↔
      vectorEnumA qubitPauliMat (0, 0) j
        (stabilizerProjFin2 S) (stabilizerProjFin2 S) p p' ≠ 0 := by
  obtain ⟨hpi₁, hpi₂⟩ := singletonLeg_sum_single j p p'
  rw [← tensorEnumB_singleton_apply, tensorEnumB_stabilizerProjFin2_ne_zero_iff hS,
    vectorEnumA_stabilizerProjFin2_ne_zero_iff hS j hp, hpi₁, hpi₂]
  constructor
  · rintro ⟨⟨f, hn1, _⟩, hmem⟩
    refine ⟨(pauliHermSingle_pair_comm_eq_zero_iff p p' hp).mp ?_, hmem⟩
    obtain ⟨U₀, hU₀, hr₀⟩ := (hasSympReprIn_def _ hS _ _).mp
      ((isSignedPauliMem_iff_hasSympReprIn hS _ _).mp hmem)
    have hsp := (normalizerSympMem_iff_symplecticPairing hS _ _).mp hn1 U₀ hU₀
    rw [hr₀] at hsp; dsimp only at hsp
    rw [← hpi₁, ← hpi₂, ← (legsInsert_sum_mod2 {j} (singletonLegEquiv j _ p)
      (singletonLegEquiv j _ p') f).1, ← (legsInsert_sum_mod2 {j} (singletonLegEquiv j _ p)
      (singletonLegEquiv j _ p') f).2, symplecticPairing_comm, symplecticPairing_add_left,
      symplecticPairing_self, zero_add, symplecticPairing_comm] at hsp
    have horth := symp_eq_of_off_eq j (fun s hs ↦ by simp [hs]) hsp
    simpa [pauliIdxEquiv_apply, legsInsert_of_mem (Finset.mem_singleton_self j),
      singletonLegEquiv_apply] using horth
  · rintro ⟨hp0, hmem⟩
    have hsp := isSignedPauliMem_singleton_pair j hp0 hmem
    exact ⟨⟨fun _ ↦ (0, 0), hsp.1.normalizerSympMem hS, hsp.2.normalizerSympMem hS⟩, hmem⟩

/-! ### 2. Reduced vector enumerators and diagonal reduction -/

section ReducedDiagonal

/-- When off-diagonal entries of `vectorEnumA` vanish, `vectorEnumA` equals `Matrix.diagonal` of
`reducedVectorEnumA`. -/
theorem vectorEnumA_eq_diagonal_reduced {σ α ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype ι] [DecidableEq ι] (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ)
    (hoff : ∀ e e' : ι, e ≠ e' → vectorEnumA op idIdx j M₁ M₂ e e' = 0) :
    vectorEnumA op idIdx j M₁ M₂ = Matrix.diagonal (reducedVectorEnumA op idIdx j M₁ M₂) := by
  refine Matrix.ext fun e e' ↦ ?_; by_cases he : e = e'
  · subst he; simp
  · rw [Matrix.diagonal_apply_ne _ he]; exact hoff e e' he

/-- When off-diagonal entries of `vectorEnumB` vanish, `vectorEnumB` equals `Matrix.diagonal` of
`reducedVectorEnumB`. -/
theorem vectorEnumB_eq_diagonal_reduced {σ α ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype ι] [DecidableEq ι] (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ)
    (hoff : ∀ e e' : ι, e ≠ e' → vectorEnumB op idIdx j M₁ M₂ e e' = 0) :
    vectorEnumB op idIdx j M₁ M₂ = Matrix.diagonal (reducedVectorEnumB op idIdx j M₁ M₂) := by
  refine Matrix.ext fun e e' ↦ ?_; by_cases he : e = e'
  · subst he; simp
  · rw [Matrix.diagonal_apply_ne _ he]; exact hoff e e' he

/-- When off-diagonal entries of `homVectorEnumA` vanish, `homVectorEnumA` equals `Matrix.diagonal`
of `homReducedVectorEnumA`. -/
theorem homVectorEnumA_eq_diagonal_reduced {σ α ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype ι] [DecidableEq ι] (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ)
    (hoff : ∀ e e' : ι, e ≠ e' → homVectorEnumA op idIdx j M₁ M₂ e e' = 0) :
    homVectorEnumA op idIdx j M₁ M₂ =
      Matrix.diagonal (homReducedVectorEnumA op idIdx j M₁ M₂) := by
  refine Matrix.ext fun e e' ↦ ?_; by_cases he : e = e'
  · subst he; simp
  · rw [Matrix.diagonal_apply_ne _ he]; exact hoff e e' he

/-- When off-diagonal entries of `homVectorEnumB` vanish, `homVectorEnumB` equals `Matrix.diagonal`
of `homReducedVectorEnumB`. -/
theorem homVectorEnumB_eq_diagonal_reduced {σ α ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype ι] [DecidableEq ι] (op : ι → Matrix α α ℂ) (idIdx : ι) (j : σ)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ)
    (hoff : ∀ e e' : ι, e ≠ e' → homVectorEnumB op idIdx j M₁ M₂ e e' = 0) :
    homVectorEnumB op idIdx j M₁ M₂ =
      Matrix.diagonal (homReducedVectorEnumB op idIdx j M₁ M₂) := by
  refine Matrix.ext fun e e' ↦ ?_; by_cases he : e = e'
  · subst he; simp
  · rw [Matrix.diagonal_apply_ne _ he]; exact hoff e e' he

private lemma offWeight_legInsert_eq {σ : Type*} [Fintype σ] [DecidableEq σ] (j : σ)
    (p : Fin 2 × Fin 2) (f : {s : σ // s ≠ j} → Fin 2 × Fin 2) :
    opWeight ((0 : Fin 2), (0 : Fin 2)) f =
      (Finset.univ.filter fun s : {s : σ // s ≠ j} ↦
        (pauliIdxEquiv σ (legInsert j p f)).1 s.1 ≠ 0 ∨
          (pauliIdxEquiv σ (legInsert j p f)).2 s.1 ≠ 0).card := by
  rw [opWeight_def, opSupport_def]; refine congrArg Finset.card (Finset.filter_congr fun s _ ↦ ?_)
  simp only [pauliIdxEquiv_apply, legInsert_of_ne s.2, finTwoEquivZModTwo_apply]
  rcases f s with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide

/-- Explicit off-leg weight count formula for `reducedVectorEnumA` (lines 379–380). -/
theorem reducedVectorEnumA_stabilizerProjFin2_apply {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    (j : σ) (p : Fin 2 × Fin 2) (d : ℕ) :
    (reducedVectorEnumA qubitPauliMat (0, 0) j
        (stabilizerProjFin2 S) (stabilizerProjFin2 S) p).coeff d =
      (Module.finrank ℂ (stabilizerCodespace S) : ℂ) ^ 2 *
        (((signedPauliFinset S).filter fun ab ↦
          ab.1 j = finTwoEquivZModTwo p.1 ∧ ab.2 j = finTwoEquivZModTwo p.2 ∧
          (Finset.univ.filter fun s : {s : σ // s ≠ j} ↦
            ab.1 s.1 ≠ 0 ∨ ab.2 s.1 ≠ 0).card = d).card : ℂ) := by
  classical
  rw [reducedVectorEnumA_apply, coeff_vectorEnumA_apply, vectorWeightA_def]
  simp_rw [stabilizerProjFin2_def, ← multiOp_qubitPauliMat_eq_submatrix_pauliHermOp,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, trace_submatrix_equiv,
    trace_pauliHermOp_mul_stabilizerProjector_mul_self hS]
  let T : Finset ({s : σ // s ≠ j} → Fin 2 × Fin 2) :=
    Finset.univ.filter fun f ↦ pauliIdxEquiv σ (legInsert j p f) ∈ signedPauliFinset S
  have hbij : ((signedPauliFinset S).filter fun ab ↦
      ab.1 j = finTwoEquivZModTwo p.1 ∧ ab.2 j = finTwoEquivZModTwo p.2 ∧
      (Finset.univ.filter fun s : {s : σ // s ≠ j} ↦ ab.1 s.1 ≠ 0 ∨ ab.2 s.1 ≠ 0).card = d).card =
      (T.filter fun f ↦ opWeight ((0 : Fin 2), (0 : Fin 2)) f = d).card := by
    symm
    refine Finset.card_bij (fun f _ ↦ pauliIdxEquiv σ (legInsert j p f)) (fun f hf ↦ ?_)
      (fun _ _ _ _ h ↦ ?_) (fun ab hab ↦ ?_)
    · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      refine Finset.mem_filter.mpr ⟨hf.1, ?_, ?_, ?_⟩
      · simp
      · simp
      · rw [← offWeight_legInsert_eq j p f]; exact hf.2
    · have hinj := (pauliIdxEquiv σ).injective h
      funext s; simpa [legInsert_of_ne s.2] using congrFun hinj s.1
    · simp only [Finset.mem_filter] at hab
      rcases hab with ⟨habS, ha, hb, hwt⟩
      let f : {s : σ // s ≠ j} → Fin 2 × Fin 2 := fun s ↦ ((pauliIdxEquiv σ).symm ab) s.1
      have hleg : pauliIdxEquiv σ (legInsert j p f) = ab := by
        refine Prod.ext (funext fun s ↦ ?_) (funext fun s ↦ ?_) <;> by_cases hs : s = j
        · simp [hs, ha]
        · simp only [pauliIdxEquiv_apply, f, legInsert_of_ne hs, pauliIdxEquiv_symm_apply,
            Equiv.apply_symm_apply]
        · simp [hs, hb]
        · simp only [pauliIdxEquiv_apply, f, legInsert_of_ne hs, pauliIdxEquiv_symm_apply,
            Equiv.apply_symm_apply]
      refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hleg ▸ habS⟩,
        ?_⟩, hleg⟩
      rw [offWeight_legInsert_eq, hleg]; exact hwt
  rw [hbij]
  have hs : ∑ f ∈ weightShell ((0 : Fin 2), (0 : Fin 2)) d,
        (if pauliIdxEquiv σ (legInsert j p f) ∈ signedPauliFinset S then
          (Module.finrank ℂ (stabilizerCodespace S) : ℂ) ^ 2 else 0) =
      ∑ f ∈ weightShell ((0 : Fin 2), (0 : Fin 2)) d,
        if f ∈ T then (Module.finrank ℂ (stabilizerCodespace S) : ℂ) ^ 2 else 0 :=
    Finset.sum_congr rfl fun f _ ↦ by simp [T]
  rw [hs, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard : (weightShell ((0 : Fin 2), (0 : Fin 2)) d ∩ T).card =
      (T.filter fun f ↦ opWeight ((0 : Fin 2), (0 : Fin 2)) f = d).card :=
    congrArg Finset.card (by ext; simp [T, mem_weightShell, and_comm])
  rw [hcard]

/-- Explicit off-leg weight count formula for `reducedVectorEnumB` (lines 379–380). -/
theorem reducedVectorEnumB_stabilizerProjFin2_apply {σ : Type*} [Fintype σ] [DecidableEq σ]
    {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)} (hS : IsStabilizerSubgroup S)
    (j : σ) (p : Fin 2 × Fin 2) (d : ℕ) :
    (reducedVectorEnumB qubitPauliMat (0, 0) j
        (stabilizerProjFin2 S) (stabilizerProjFin2 S) p).coeff d =
      (Module.finrank ℂ (stabilizerCodespace S) : ℂ) *
        (((normalizerSympFinset S).filter fun ab ↦
          ab.1 j = finTwoEquivZModTwo p.1 ∧ ab.2 j = finTwoEquivZModTwo p.2 ∧
          (Finset.univ.filter fun s : {s : σ // s ≠ j} ↦
            ab.1 s.1 ≠ 0 ∨ ab.2 s.1 ≠ 0).card = d).card : ℂ) := by
  classical
  rw [reducedVectorEnumB_apply, coeff_vectorEnumB_apply, vectorWeightB_def]
  simp_rw [stabilizerProjFin2_def, ← multiOp_qubitPauliMat_eq_submatrix_pauliHermOp,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, trace_submatrix_equiv,
    trace_pauliHermOp_mul_stabilizerProjector_mul hS]
  let T : Finset ({s : σ // s ≠ j} → Fin 2 × Fin 2) :=
    Finset.univ.filter fun f ↦ pauliIdxEquiv σ (legInsert j p f) ∈ normalizerSympFinset S
  have hbij : ((normalizerSympFinset S).filter fun ab ↦
      ab.1 j = finTwoEquivZModTwo p.1 ∧ ab.2 j = finTwoEquivZModTwo p.2 ∧
      (Finset.univ.filter fun s : {s : σ // s ≠ j} ↦ ab.1 s.1 ≠ 0 ∨ ab.2 s.1 ≠ 0).card = d).card =
      (T.filter fun f ↦ opWeight ((0 : Fin 2), (0 : Fin 2)) f = d).card := by
    symm
    refine Finset.card_bij (fun f _ ↦ pauliIdxEquiv σ (legInsert j p f)) (fun f hf ↦ ?_)
      (fun _ _ _ _ h ↦ ?_) (fun ab hab ↦ ?_)
    · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      refine Finset.mem_filter.mpr ⟨hf.1, ?_, ?_, ?_⟩
      · simp
      · simp
      · rw [← offWeight_legInsert_eq j p f]; exact hf.2
    · have hinj := (pauliIdxEquiv σ).injective h
      funext s; simpa [legInsert_of_ne s.2] using congrFun hinj s.1
    · simp only [Finset.mem_filter] at hab
      rcases hab with ⟨habN, ha, hb, hwt⟩
      let f : {s : σ // s ≠ j} → Fin 2 × Fin 2 := fun s ↦ ((pauliIdxEquiv σ).symm ab) s.1
      have hleg : pauliIdxEquiv σ (legInsert j p f) = ab := by
        refine Prod.ext (funext fun s ↦ ?_) (funext fun s ↦ ?_) <;> by_cases hs : s = j
        · simp [hs, ha]
        · simp only [pauliIdxEquiv_apply, f, legInsert_of_ne hs, pauliIdxEquiv_symm_apply,
            Equiv.apply_symm_apply]
        · simp [hs, hb]
        · simp only [pauliIdxEquiv_apply, f, legInsert_of_ne hs, pauliIdxEquiv_symm_apply,
            Equiv.apply_symm_apply]
      refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hleg ▸ habN⟩,
        ?_⟩, hleg⟩
      rw [offWeight_legInsert_eq, hleg]; exact hwt
  rw [hbij]
  have hs : ∑ f ∈ weightShell ((0 : Fin 2), (0 : Fin 2)) d,
        (if pauliIdxEquiv σ (legInsert j p f) ∈ normalizerSympFinset S then
          (Module.finrank ℂ (stabilizerCodespace S) : ℂ) else 0) =
      ∑ f ∈ weightShell ((0 : Fin 2), (0 : Fin 2)) d,
        if f ∈ T then (Module.finrank ℂ (stabilizerCodespace S) : ℂ) else 0 :=
    Finset.sum_congr rfl fun f _ ↦ by simp [T]
  rw [hs, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard : (weightShell ((0 : Fin 2), (0 : Fin 2)) d ∩ T).card =
      (T.filter fun f ↦ opWeight ((0 : Fin 2), (0 : Fin 2)) f = d).card :=
    congrArg Finset.card (by ext; simp [T, mem_weightShell, and_comm])
  rw [hcard]

/-- Diagonal collapse of `vectorEnumA` and `vectorEnumB` when no non-identity stabilizer is
supported solely on leg `j` (Corollary of Lemma 4.2 / Theorem 4.2). -/
theorem vectorEnum_stabilizerProjFin2_eq_diagonal_of_no_single_site {σ : Type*} [Fintype σ]
    [DecidableEq σ] {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)}
    (hS : IsStabilizerSubgroup S) (j : σ)
    (hn : ∀ p : Fin 2 × Fin 2, p ≠ (0, 0) →
      ¬isSignedPauliMem S (Pi.single j (finTwoEquivZModTwo p.1))
        (Pi.single j (finTwoEquivZModTwo p.2))) :
    vectorEnumA qubitPauliMat (0, 0) j (stabilizerProjFin2 S) (stabilizerProjFin2 S) =
        Matrix.diagonal (reducedVectorEnumA qubitPauliMat (0, 0) j
          (stabilizerProjFin2 S) (stabilizerProjFin2 S)) ∧
      vectorEnumB qubitPauliMat (0, 0) j (stabilizerProjFin2 S) (stabilizerProjFin2 S) =
        Matrix.diagonal (reducedVectorEnumB qubitPauliMat (0, 0) j
          (stabilizerProjFin2 S) (stabilizerProjFin2 S)) := by
  have hA_off : ∀ p p' : Fin 2 × Fin 2, p ≠ p' → vectorEnumA qubitPauliMat (0, 0) j
      (stabilizerProjFin2 S) (stabilizerProjFin2 S) p p' = 0 := by
    intro p p' hp; by_contra hne
    obtain ⟨hp0, hmem⟩ := (vectorEnumA_stabilizerProjFin2_ne_zero_iff hS j hp).mp hne
    rcases hp0 with rfl | rfl
    · exact hn p' hp.symm (by simpa using hmem)
    · exact hn p hp (by simpa using hmem)
  have hB_off : ∀ p p' : Fin 2 × Fin 2, p ≠ p' → vectorEnumB qubitPauliMat (0, 0) j
      (stabilizerProjFin2 S) (stabilizerProjFin2 S) p p' = 0 := by
    intro p p' hp; by_contra hne
    exact absurd (hA_off p p' hp)
      ((vectorEnumB_stabilizerProjFin2_ne_zero_iff_vectorEnumA hS j hp).mp hne)
  exact ⟨vectorEnumA_eq_diagonal_reduced _ _ _ _ _ hA_off,
    vectorEnumB_eq_diagonal_reduced _ _ _ _ _ hB_off⟩

/-- If every non-identity stabilizer has weight `≥ 2`, `vectorEnumA` and `vectorEnumB` are
diagonal and equal their reduced forms. -/
theorem vectorEnum_stabilizerProjFin2_eq_diagonal_of_two_le_pureDist {σ : Type*} [Fintype σ]
    [DecidableEq σ] {S : Subgroup (Matrix.unitaryGroup (σ → ZMod 2) ℂ)}
    (hS : IsStabilizerSubgroup S)
    (hpure : ∀ U : Matrix.pauliGroup σ, U.1 ∈ S → U.1 ≠ 1 → 2 ≤ pauliWeight U) (j : σ) :
    vectorEnumA qubitPauliMat (0, 0) j (stabilizerProjFin2 S) (stabilizerProjFin2 S) =
        Matrix.diagonal (reducedVectorEnumA qubitPauliMat (0, 0) j
          (stabilizerProjFin2 S) (stabilizerProjFin2 S)) ∧
      vectorEnumB qubitPauliMat (0, 0) j (stabilizerProjFin2 S) (stabilizerProjFin2 S) =
        Matrix.diagonal (reducedVectorEnumB qubitPauliMat (0, 0) j
          (stabilizerProjFin2 S) (stabilizerProjFin2 S)) := by
  refine vectorEnum_stabilizerProjFin2_eq_diagonal_of_no_single_site hS j fun p hp hmem ↦ ?_
  obtain ⟨U, hU, hr⟩ := (hasSympReprIn_def _ hS _ _).mp
    ((isSignedPauliMem_iff_hasSympReprIn hS _ _).mp hmem)
  have hU1 : U ≠ 1 := fun h1 ↦ by
    have hr0 : Matrix.pauliSymplecticRepr (⟨U, hS.1 hU⟩ : Matrix.pauliGroup σ) = (0, 0) :=
      (Subtype.ext h1 : (⟨U, hS.1 hU⟩ : Matrix.pauliGroup σ) = 1) ▸ Matrix.pauliSymplecticRepr_one
    have hj := congrFun (congrArg Prod.fst (hr.symm.trans hr0)) j
    have hj' := congrFun (congrArg Prod.snd (hr.symm.trans hr0)) j
    simp only [Pi.single_eq_same, Pi.zero_apply] at hj hj'
    exact hp (Prod.ext (finTwoEquivZModTwo.injective hj) (finTwoEquivZModTwo.injective hj'))
  have hwt := hpure ⟨U, hS.1 hU⟩ hU hU1
  have hle : pauliWeight (⟨U, hS.1 hU⟩ : Matrix.pauliGroup σ) ≤ 1 := by
    rw [pauliWeight_def, hr, pauliSymplecticWeight_def]
    refine (Finset.card_le_card (t := {j}) fun s hs ↦ ?_).trans (Finset.card_singleton j).le
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hs ⊢
    by_contra hne
    rcases hs with hs1 | hs1 <;> simp [Pi.single_eq_of_ne hne] at hs1
  omega

end ReducedDiagonal

end Papers.arxiv_2211_02756
