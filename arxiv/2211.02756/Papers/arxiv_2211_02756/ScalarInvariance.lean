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

public import Papers.arxiv_2211_02756.Defs

import Mathlib.Tactic.Ring

/-!
# Local-Unitary Support Preservation and Invariance of Scalar Enumerators

Formalizes the local-unitary support preservation, bilinear orthogonality sum
(`\label{lemma:bilinear-sum}`), and local-unitary invariance of scalar enumerators
(`\label{thm:scalar-unitary-invariance}`) in Section 3 (lines 156–207) of ChunJun Cao and
Brad Lackey, *Quantum weight enumerators and tensor networks* (`arXiv:2211.02756`,
`enumerators_journal.tex`) under standard Lean axioms:

* **Local-unitary support preservation and bilinear orthogonality**:
  `piKronecker_mem_unitaryGroup`, `trace_multiOp_unitary_conj_mul_eq_zero_of_opSupport_ne`,
  `trace_multiOp_unitary_conj_mul_eq_zero_of_opWeight_ne`,
  `localUnitary_conj_multiOp_eq_sum_opSupport`, `localUnitary_conj_multiOp_eq_sum_weightShell`,
  `localUnitary_conj_multiOp_conjTranspose_eq_sum_weightShell`,
  `sum_conjTranspose_mul_trace_localUnitary`,
  `inv_card_mul_sum_conjTranspose_mul_trace_localUnitary`.
* **Local-unitary invariance**: `scalarWeightA_localUnitary_conj`,
  `scalarEnumA_localUnitary_conj`, `homScalarEnumA_localUnitary_conj`,
  `scalarWeightB_localUnitary_conj`, `scalarEnumB_localUnitary_conj`,
  `homScalarEnumB_localUnitary_conj`.

## Source correspondence

* `enumerators_journal.tex`:
  * Section 3 (`\label{section:scalar}`), lines 156–207 (`\label{lemma:bilinear-sum}`,
    `\label{thm:scalar-unitary-invariance}`, and `B`-enumerator invariance).

## Formalization notes

None.
-/

public section

noncomputable section

open scoped Kronecker Matrix

namespace Papers.arxiv_2211_02756

open QuantumInformation

/-! ### 1. Local-unitary support preservation and bilinear orthogonality sum -/

section BilinearSum

/-- Any tensor product of local unitaries `U : σ → unitaryGroup α ℂ` is unitary on `σ → α`. -/
theorem piKronecker_mem_unitaryGroup {σ α : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [DecidableEq α] (U : σ → Matrix.unitaryGroup α ℂ) :
    Matrix.piKronecker (fun s ↦ (U s : Matrix α α ℂ)) ∈ Matrix.unitaryGroup (σ → α) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.piKronecker_conjTranspose,
    Matrix.piKronecker_mul]
  have hid : (fun s ↦ (U s : Matrix α α ℂ) * (U s : Matrix α α ℂ)ᴴ) =
      fun _ ↦ (1 : Matrix α α ℂ) := funext fun s ↦ by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (U s).prop
  rw [hid]
  exact Matrix.piKronecker_one

private lemma trace_localUnitary_conj_op_mul_conjTranspose_eq_zero {α ι : Type*}
    [Fintype α] [DecidableEq α] [Fintype ι] {op : ι → Matrix α α ℂ} {idIdx : ι}
    (hB : IsUnitaryBasis op idIdx) (U : Matrix.unitaryGroup α ℂ) {i j : ι}
    (hne : (i ≠ idIdx) ≠ (j ≠ idIdx)) :
    ((U : Matrix α α ℂ)ᴴ * op i * (U : Matrix α α ℂ) * (op j)ᴴ).trace = 0 := by
  have hU1 : (U : Matrix α α ℂ)ᴴ * (U : Matrix α α ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.prop
  have hU2 : (U : Matrix α α ℂ) * (U : Matrix α α ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.prop
  by_cases hi : i = idIdx
  · have hj : j ≠ idIdx := fun hj ↦ hne (by simp [hi, hj])
    rw [hi, hB.op_idIdx, Matrix.mul_one, hU1, Matrix.one_mul, Matrix.trace_conjTranspose,
      hB.trace_op_eq_zero_of_ne hj, star_zero]
  · have hj : j = idIdx := by_contra fun hj ↦ hne (by simp [hi, hj])
    rw [hj, hB.op_idIdx, Matrix.conjTranspose_one, Matrix.mul_one,
      Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hU2, Matrix.mul_one,
      hB.trace_op_eq_zero_of_ne hi]

/-- Conjugating a multi-site basis operator by a local unitary preserves its Hamming support:
`Tr(Umatᴴ E_v Umat E_wᴴ) = 0` whenever `opSupport idIdx v ≠ opSupport idIdx w`. -/
theorem trace_multiOp_unitary_conj_mul_eq_zero_of_opSupport_ne {σ α ι : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    (U : σ → Matrix.unitaryGroup α ℂ) {v w : σ → ι}
    (hsupp : opSupport idIdx v ≠ opSupport idIdx w) :
    ((Matrix.piKronecker (fun s ↦ (U s : Matrix α α ℂ)))ᴴ * multiOp op v *
      Matrix.piKronecker (fun s ↦ (U s : Matrix α α ℂ)) * (multiOp op w)ᴴ).trace = 0 := by
  have hdiff : ∃ s₀ : σ, (v s₀ ≠ idIdx) ≠ (w s₀ ≠ idIdx) := by
    by_contra h
    push Not at h
    apply hsupp
    ext s
    simp [mem_opSupport, h s]
  obtain ⟨s₀, hs₀⟩ := hdiff
  rw [multiOp_def, multiOp_def, Matrix.piKronecker_conjTranspose,
    Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul, Matrix.piKronecker_mul,
    Matrix.piKronecker_mul, Matrix.trace_piKronecker]
  exact Finset.prod_eq_zero (Finset.mem_univ s₀)
    (trace_localUnitary_conj_op_mul_conjTranspose_eq_zero hB (U s₀) hs₀)

/-- Conjugating a multi-site basis operator by a local unitary preserves Hamming weight:
`Tr(Umatᴴ E_v Umat E_wᴴ) = 0` whenever `opWeight idIdx v ≠ opWeight idIdx w`. -/
theorem trace_multiOp_unitary_conj_mul_eq_zero_of_opWeight_ne {σ α ι : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    (U : σ → Matrix.unitaryGroup α ℂ) {v w : σ → ι}
    (hwt : opWeight idIdx v ≠ opWeight idIdx w) :
    ((Matrix.piKronecker (fun s ↦ (U s : Matrix α α ℂ)))ᴴ * multiOp op v *
      Matrix.piKronecker (fun s ↦ (U s : Matrix α α ℂ)) * (multiOp op w)ᴴ).trace = 0 :=
  trace_multiOp_unitary_conj_mul_eq_zero_of_opSupport_ne hB U
    (fun h ↦ hwt (by rw [opWeight_def, opWeight_def, h]))

private lemma trace_multiOp_unitary_conj_conjTranspose_mul_eq_zero_of_opWeight_ne {σ α ι : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    (U : σ → Matrix.unitaryGroup α ℂ) {v w : σ → ι}
    (hwt : opWeight idIdx v ≠ opWeight idIdx w) :
    ((Matrix.piKronecker (fun s ↦ (U s : Matrix α α ℂ)))ᴴ * (multiOp op v)ᴴ *
      Matrix.piKronecker (fun s ↦ (U s : Matrix α α ℂ)) * multiOp op w).trace = 0 := by
  have h := trace_multiOp_unitary_conj_mul_eq_zero_of_opWeight_ne hB.conjTranspose U hwt
  have h1 : multiOp (fun i ↦ (op i)ᴴ) v = (multiOp op v)ᴴ := by
    rw [multiOp_def, multiOp_conjTranspose]
  have h2 : (multiOp (fun i ↦ (op i)ᴴ) w)ᴴ = multiOp op w := by
    rw [multiOp_def, Matrix.piKronecker_conjTranspose]
    simp_rw [Matrix.conjTranspose_conjTranspose]
    rfl
  rwa [h1, h2] at h

/-- Basis expansion of `Umatᴴ * multiOp op v * Umat` restricted to operators with the same
Hamming support as `v`. -/
theorem localUnitary_conj_multiOp_eq_sum_opSupport {σ α ι : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    (U : σ → Matrix.unitaryGroup α ℂ) (v : σ → ι) :
    let Umat := Matrix.piKronecker (fun s ↦ (U s : Matrix α α ℂ))
    Umatᴴ * multiOp op v * Umat =
      (Fintype.card (σ → α) : ℂ)⁻¹ •
        ∑ w ∈ Finset.univ.filter (fun w : σ → ι ↦ opSupport idIdx w = opSupport idIdx v),
          (Umatᴴ * multiOp op v * Umat * (multiOp op w)ᴴ).trace • multiOp op w := by
  dsimp only
  let Umat := Matrix.piKronecker (fun s ↦ (U s : Matrix α α ℂ))
  have hexp := (isUnitaryBasis_multiOp (σ := σ) hB).matrix_eq_inv_card_smul_sum_trace
    (Umatᴴ * multiOp op v * Umat)
  conv_lhs => rw [hexp]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Matrix.trace_mul_comm]
  split_ifs with hw
  · rfl
  · rw [trace_multiOp_unitary_conj_mul_eq_zero_of_opSupport_ne hB U (Ne.symm hw), zero_smul]

/-- Basis expansion of `Umatᴴ * multiOp op v * Umat` over the weight shell of `v`. -/
theorem localUnitary_conj_multiOp_eq_sum_weightShell {σ α ι : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    (U : σ → Matrix.unitaryGroup α ℂ) {d : ℕ} {v : σ → ι} (hv : opWeight idIdx v = d) :
    let Umat := Matrix.piKronecker (fun s ↦ (U s : Matrix α α ℂ))
    Umatᴴ * multiOp op v * Umat =
      (Fintype.card (σ → α) : ℂ)⁻¹ •
        ∑ w ∈ weightShell idIdx d,
          (Umatᴴ * multiOp op v * Umat * (multiOp op w)ᴴ).trace • multiOp op w := by
  dsimp only
  let Umat := Matrix.piKronecker (fun s ↦ (U s : Matrix α α ℂ))
  have hexp := (isUnitaryBasis_multiOp (σ := σ) hB).matrix_eq_inv_card_smul_sum_trace
    (Umatᴴ * multiOp op v * Umat)
  conv_lhs => rw [hexp]
  congr 1
  rw [weightShell_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Matrix.trace_mul_comm]
  split_ifs with hw
  · rfl
  · rw [trace_multiOp_unitary_conj_mul_eq_zero_of_opWeight_ne hB U (by omega), zero_smul]

/-- Adjoint-basis expansion of `Umatᴴ * (multiOp op v)ᴴ * Umat` over the weight shell of `v`. -/
theorem localUnitary_conj_multiOp_conjTranspose_eq_sum_weightShell {σ α ι : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    (U : σ → Matrix.unitaryGroup α ℂ) {d : ℕ} {v : σ → ι} (hv : opWeight idIdx v = d) :
    let Umat := Matrix.piKronecker (fun s ↦ (U s : Matrix α α ℂ))
    Umatᴴ * (multiOp op v)ᴴ * Umat =
      (Fintype.card (σ → α) : ℂ)⁻¹ •
        ∑ w ∈ weightShell idIdx d,
          (Umatᴴ * (multiOp op v)ᴴ * Umat * multiOp op w).trace • (multiOp op w)ᴴ := by
  dsimp only
  let Umat := Matrix.piKronecker (fun s ↦ (U s : Matrix α α ℂ))
  have hexp :=
    (isUnitaryBasis_multiOp (σ := σ) hB).matrix_eq_inv_card_smul_sum_trace_conjTranspose
      (Umatᴴ * (multiOp op v)ᴴ * Umat)
  conv_lhs => rw [hexp]
  congr 1
  rw [weightShell_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Matrix.trace_mul_comm]
  split_ifs with hw
  · rfl
  · rw [trace_multiOp_unitary_conj_conjTranspose_mul_eq_zero_of_opWeight_ne hB U (by omega),
      zero_smul]

private lemma trace_conj_mul_comm {X : Type*} [Fintype X] (U A B : Matrix X X ℂ) :
    (U * A * Uᴴ * B).trace = (Uᴴ * B * U * A).trace := by
  calc (U * A * Uᴴ * B).trace = (U * (A * (Uᴴ * B))).trace := by simp only [Matrix.mul_assoc]
    _ = (A * (Uᴴ * B) * U).trace := Matrix.trace_mul_comm _ _
    _ = (A * (Uᴴ * B * U)).trace := by simp only [Matrix.mul_assoc]
    _ = (Uᴴ * B * U * A).trace := Matrix.trace_mul_comm _ _

private lemma sum_shell_trace_mul_trace_eq_card_mul_sum_localUnitary {σ α ι : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    (Umat : Matrix (σ → α) (σ → α) ℂ) (d : ℕ) (f g : σ → ι) :
    ((∑ e₁ ∈ weightShell idIdx d,
        (Umat * multiOp op f * Umatᴴ * (multiOp op e₁)ᴴ).trace • multiOp op e₁) *
      (∑ e₂ ∈ weightShell idIdx d,
        (Umat * (multiOp op g)ᴴ * Umatᴴ * multiOp op e₂).trace • (multiOp op e₂)ᴴ)).trace =
      (Fintype.card (σ → α) : ℂ) * ∑ e ∈ weightShell idIdx d,
        (Umatᴴ * (multiOp op e)ᴴ * Umat * multiOp op f).trace *
          (Umatᴴ * multiOp op e * Umat * (multiOp op g)ᴴ).trace := by
  have hm := isUnitaryBasis_multiOp (σ := σ) hB
  rw [Matrix.sum_mul, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e₁ he₁ ↦ ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum, Matrix.trace_sum,
    Finset.sum_eq_single e₁]
  · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hm.trace_mul_conjTranspose_self e₁,
      trace_conj_mul_comm, trace_conj_mul_comm]
    ring
  · intro e₂ _ he₂
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      hm.trace_mul_conjTranspose_ne (Ne.symm he₂), mul_zero]
  · intro hmem; exact absurd he₁ hmem

/-- **Bilinear orthogonality sum** for local-unitary conjugation on weight shells:
`∑_{e ∈ 𝓔^n[d]} Tr(Umatᴴ E_eᴴ Umat E_f) Tr(Umatᴴ E_e Umat E_gᴴ)` equals `|α|^{2|σ|}` when
`opWeight idIdx f = d` and `f = g`, and `0` otherwise. -/
theorem sum_conjTranspose_mul_trace_localUnitary {σ α ι : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    (U : σ → Matrix.unitaryGroup α ℂ) (d : ℕ) (f g : σ → ι) :
    let Umat := Matrix.piKronecker (fun s ↦ (U s : Matrix α α ℂ))
    ∑ e ∈ weightShell idIdx d,
        (Umatᴴ * (multiOp op e)ᴴ * Umat * multiOp op f).trace *
          (Umatᴴ * multiOp op e * Umat * (multiOp op g)ᴴ).trace =
      if opWeight idIdx f = d ∧ f = g then (Fintype.card (σ → α) : ℂ) ^ 2 else 0 := by
  dsimp only
  let Umat := Matrix.piKronecker (fun s ↦ (U s : Matrix α α ℂ))
  have hm := isUnitaryBasis_multiOp (σ := σ) hB
  have hcard : (Fintype.card (σ → α) : ℂ) ≠ 0 := hm.card_carrier_ne_zero
  by_cases hf : opWeight idIdx f = d
  · by_cases hg : opWeight idIdx g = d
    · let V : σ → Matrix.unitaryGroup α ℂ := fun s ↦ star (U s)
      let Vmat := Matrix.piKronecker (fun s ↦ (V s : Matrix α α ℂ))
      have hV : Vmat = Umatᴴ := by simp [Vmat, Umat, V, Matrix.piKronecker_conjTranspose]; rfl
      have hVh : Vmatᴴ = Umat := by rw [hV, Matrix.conjTranspose_conjTranspose]
      have hfexp := localUnitary_conj_multiOp_eq_sum_weightShell hB V hf
      have hgexp := localUnitary_conj_multiOp_conjTranspose_eq_sum_weightShell hB V hg
      dsimp only at hfexp hgexp
      have hfexp' : Umat * multiOp op f * Umatᴴ =
          (Fintype.card (σ → α) : ℂ)⁻¹ • ∑ w ∈ weightShell idIdx d,
            (Umat * multiOp op f * Umatᴴ * (multiOp op w)ᴴ).trace • multiOp op w := by
        simpa [Vmat, Umat, hV, hVh] using hfexp
      have hgexp' : Umat * (multiOp op g)ᴴ * Umatᴴ =
          (Fintype.card (σ → α) : ℂ)⁻¹ • ∑ w ∈ weightShell idIdx d,
            (Umat * (multiOp op g)ᴴ * Umatᴴ * multiOp op w).trace • (multiOp op w)ᴴ := by
        simpa [Vmat, Umat, hV, hVh] using hgexp
      have hU2 : Umatᴴ * Umat = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp (piKronecker_mem_unitaryGroup U)
      have hlhs : (Umat * multiOp op f * Umatᴴ * (Umat * (multiOp op g)ᴴ * Umatᴴ)).trace =
          if f = g then (Fintype.card (σ → α) : ℂ) else 0 := by
        calc (Umat * multiOp op f * Umatᴴ * (Umat * (multiOp op g)ᴴ * Umatᴴ)).trace
            = (Umat * (multiOp op f * (Umatᴴ * Umat) * (multiOp op g)ᴴ) * Umatᴴ).trace := by
                simp only [Matrix.mul_assoc]
          _ = (Umat * (multiOp op f * (multiOp op g)ᴴ * Umatᴴ)).trace := by
                rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (multiOp op f * (multiOp op g)ᴴ * (Umatᴴ * Umat)).trace := by
                rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
          _ = (multiOp op f * (multiOp op g)ᴴ).trace := by rw [hU2, Matrix.mul_one]
          _ = if f = g then (Fintype.card (σ → α) : ℂ) else 0 :=
                hm.trace_mul_conjTranspose_ite f g
      have hrhs : (Umat * multiOp op f * Umatᴴ * (Umat * (multiOp op g)ᴴ * Umatᴴ)).trace =
          (Fintype.card (σ → α) : ℂ)⁻¹ * ∑ e ∈ weightShell idIdx d,
            (Umatᴴ * (multiOp op e)ᴴ * Umat * multiOp op f).trace *
              (Umatᴴ * multiOp op e * Umat * (multiOp op g)ᴴ).trace := by
        conv_lhs => rw [hfexp', hgexp']
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
          smul_eq_mul, sum_shell_trace_mul_trace_eq_card_mul_sum_localUnitary hB Umat d f g]
        rw [← mul_assoc (Fintype.card (σ → α) : ℂ)⁻¹ (Fintype.card (σ → α) : ℂ) _,
          inv_mul_cancel₀ hcard, one_mul]
      have heq := hrhs.symm.trans hlhs
      have hmul := congrArg ((Fintype.card (σ → α) : ℂ) * ·) heq
      rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul] at hmul
      change ∑ e ∈ weightShell idIdx d,
          (Umatᴴ * (multiOp op e)ᴴ * Umat * multiOp op f).trace *
            (Umatᴴ * multiOp op e * Umat * (multiOp op g)ᴴ).trace = _ at hmul
      rw [hmul]
      by_cases hfg : f = g
      · subst hfg; simp only [↓reduceIte, hf, and_self, sq]
      · simp only [hfg, ↓reduceIte, and_false, mul_zero]
    · have hzero : ∑ e ∈ weightShell idIdx d,
          (Umatᴴ * (multiOp op e)ᴴ * Umat * multiOp op f).trace *
            (Umatᴴ * multiOp op e * Umat * (multiOp op g)ᴴ).trace = 0 := by
        refine Finset.sum_eq_zero fun e he ↦ ?_
        have hewt : opWeight idIdx e = d := mem_weightShell.mp he
        rw [trace_multiOp_unitary_conj_mul_eq_zero_of_opWeight_ne hB U (by omega), mul_zero]
      have hne : f ≠ g := fun h ↦ hg (h ▸ hf)
      change ∑ e ∈ weightShell idIdx d,
          (Umatᴴ * (multiOp op e)ᴴ * Umat * multiOp op f).trace *
            (Umatᴴ * multiOp op e * Umat * (multiOp op g)ᴴ).trace = _
      rw [hzero]
      split_ifs with h
      · exact absurd h.2 hne
      · rfl
  · have hzero : ∑ e ∈ weightShell idIdx d,
        (Umatᴴ * (multiOp op e)ᴴ * Umat * multiOp op f).trace *
          (Umatᴴ * multiOp op e * Umat * (multiOp op g)ᴴ).trace = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ ?_
      have hewt : opWeight idIdx e = d := mem_weightShell.mp he
      rw [trace_multiOp_unitary_conj_conjTranspose_mul_eq_zero_of_opWeight_ne hB U (by omega),
        zero_mul]
    change ∑ e ∈ weightShell idIdx d,
        (Umatᴴ * (multiOp op e)ᴴ * Umat * multiOp op f).trace *
          (Umatᴴ * multiOp op e * Umat * (multiOp op g)ᴴ).trace = _
    rw [hzero]
    split_ifs with h
    · exact absurd h.1 hf
    · rfl

/-- Normalized bilinear orthogonality sum (Lemma 3.1 of the paper):
`(|α|^{|σ|})⁻¹ ∑_{e ∈ 𝓔^n[d]} Tr(Umatᴴ E_eᴴ Umat E_f) Tr(Umatᴴ E_e Umat E_gᴴ)` equals
`|α|^{|σ|}` when `opWeight idIdx f = d` and `f = g`, and `0` otherwise. -/
theorem inv_card_mul_sum_conjTranspose_mul_trace_localUnitary {σ α ι : Type*}
    [Fintype σ] [DecidableEq σ] [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    (U : σ → Matrix.unitaryGroup α ℂ) (d : ℕ) (f g : σ → ι) :
    let Umat := Matrix.piKronecker (fun s ↦ (U s : Matrix α α ℂ))
    (Fintype.card (σ → α) : ℂ)⁻¹ *
        ∑ e ∈ weightShell idIdx d,
          (Umatᴴ * (multiOp op e)ᴴ * Umat * multiOp op f).trace *
            (Umatᴴ * multiOp op e * Umat * (multiOp op g)ᴴ).trace =
      if opWeight idIdx f = d ∧ f = g then (Fintype.card (σ → α) : ℂ) else 0 := by
  dsimp only
  have hcard : (Fintype.card (σ → α) : ℂ) ≠ 0 :=
    (isUnitaryBasis_multiOp (σ := σ) hB).card_carrier_ne_zero
  rw [sum_conjTranspose_mul_trace_localUnitary hB U d f g]
  split_ifs with h
  · rw [sq, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
  · rw [mul_zero]

end BilinearSum

/-! ### 2. Local-unitary invariance of scalar enumerators -/

section UnitaryInvariance

/-- Local-unitary invariance of scalar `A`-weights (Theorem 3.1):
`A_d(U M₁ Uᴴ, U M₂ Uᴴ) = A_d(M₁, M₂)` for every local unitary `U`. -/
theorem scalarWeightA_localUnitary_conj {σ α ι : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    (U : σ → Matrix.unitaryGroup α ℂ) (d : ℕ) (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    let Umat := Matrix.piKronecker (fun s ↦ (U s : Matrix α α ℂ))
    scalarWeightA op idIdx d (Umat * M₁ * Umatᴴ) (Umat * M₂ * Umatᴴ) =
      scalarWeightA op idIdx d M₁ M₂ := by
  dsimp only
  let Umat := Matrix.piKronecker (fun s ↦ (U s : Matrix α α ℂ))
  have hm := isUnitaryBasis_multiOp (σ := σ) hB
  have hcard : (Fintype.card (σ → α) : ℂ) ≠ 0 := hm.card_carrier_ne_zero
  have hM₁ : M₁ = (Fintype.card (σ → α) : ℂ)⁻¹ •
      ∑ f : σ → ι, ((multiOp op f)ᴴ * M₁).trace • multiOp op f :=
    hm.matrix_eq_inv_card_smul_sum_trace M₁
  have hM₂ : M₂ = (Fintype.card (σ → α) : ℂ)⁻¹ •
      ∑ g : σ → ι, (multiOp op g * M₂).trace • (multiOp op g)ᴴ :=
    hm.matrix_eq_inv_card_smul_sum_trace_conjTranspose M₂
  have hterm (e : σ → ι) :
      ((multiOp op e)ᴴ * (Umat * M₁ * Umatᴴ)).trace *
        (multiOp op e * (Umat * M₂ * Umatᴴ)).trace =
      ((Fintype.card (σ → α) : ℂ) ^ 2)⁻¹ * ∑ f : σ → ι, ∑ g : σ → ι,
        ((Umatᴴ * (multiOp op e)ᴴ * Umat * multiOp op f).trace *
          (Umatᴴ * multiOp op e * Umat * (multiOp op g)ᴴ).trace) *
        (((multiOp op f)ᴴ * M₁).trace * (multiOp op g * M₂).trace) := by
    have ht1 : ((multiOp op e)ᴴ * (Umat * M₁ * Umatᴴ)).trace =
        (Fintype.card (σ → α) : ℂ)⁻¹ * ∑ f : σ → ι,
          (Umatᴴ * (multiOp op e)ᴴ * Umat * multiOp op f).trace *
            ((multiOp op f)ᴴ * M₁).trace := by
      conv_lhs => rw [hM₁]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
      refine congrArg (((Fintype.card (σ → α) : ℂ)⁻¹) * ·) ?_
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [mul_comm ((multiOp op f)ᴴ * M₁).trace]
      refine congrArg (· * ((multiOp op f)ᴴ * M₁).trace) ?_
      calc ((multiOp op e)ᴴ * (Umat * multiOp op f * Umatᴴ)).trace
          = ((multiOp op e)ᴴ * Umat * multiOp op f * Umatᴴ).trace := by
              simp only [Matrix.mul_assoc]
        _ = (Umatᴴ * ((multiOp op e)ᴴ * Umat * multiOp op f)).trace := Matrix.trace_mul_comm _ _
        _ = (Umatᴴ * (multiOp op e)ᴴ * Umat * multiOp op f).trace := by
              simp only [Matrix.mul_assoc]
    have ht2 : (multiOp op e * (Umat * M₂ * Umatᴴ)).trace =
        (Fintype.card (σ → α) : ℂ)⁻¹ * ∑ g : σ → ι,
          (Umatᴴ * multiOp op e * Umat * (multiOp op g)ᴴ).trace *
            (multiOp op g * M₂).trace := by
      conv_lhs => rw [hM₂]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
      refine congrArg (((Fintype.card (σ → α) : ℂ)⁻¹) * ·) ?_
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [mul_comm (multiOp op g * M₂).trace]
      refine congrArg (· * (multiOp op g * M₂).trace) ?_
      calc (multiOp op e * (Umat * (multiOp op g)ᴴ * Umatᴴ)).trace
          = (multiOp op e * Umat * (multiOp op g)ᴴ * Umatᴴ).trace := by
              simp only [Matrix.mul_assoc]
        _ = (Umatᴴ * (multiOp op e * Umat * (multiOp op g)ᴴ)).trace := Matrix.trace_mul_comm _ _
        _ = (Umatᴴ * multiOp op e * Umat * (multiOp op g)ᴴ).trace := by
              simp only [Matrix.mul_assoc]
    rw [ht1, ht2]
    calc ((Fintype.card (σ → α) : ℂ)⁻¹ * ∑ f : σ → ι,
            (Umatᴴ * (multiOp op e)ᴴ * Umat * multiOp op f).trace *
              ((multiOp op f)ᴴ * M₁).trace) *
          ((Fintype.card (σ → α) : ℂ)⁻¹ * ∑ g : σ → ι,
            (Umatᴴ * multiOp op e * Umat * (multiOp op g)ᴴ).trace *
              (multiOp op g * M₂).trace)
        = ((Fintype.card (σ → α) : ℂ) ^ 2)⁻¹ *
            ((∑ f : σ → ι, (Umatᴴ * (multiOp op e)ᴴ * Umat * multiOp op f).trace *
                ((multiOp op f)ᴴ * M₁).trace) *
              (∑ g : σ → ι, (Umatᴴ * multiOp op e * Umat * (multiOp op g)ᴴ).trace *
                (multiOp op g * M₂).trace)) := by
            rw [sq, mul_inv]; ring
      _ = ((Fintype.card (σ → α) : ℂ) ^ 2)⁻¹ * ∑ f : σ → ι, ∑ g : σ → ι,
            ((Umatᴴ * (multiOp op e)ᴴ * Umat * multiOp op f).trace *
              (Umatᴴ * multiOp op e * Umat * (multiOp op g)ᴴ).trace) *
            (((multiOp op f)ᴴ * M₁).trace * (multiOp op g * M₂).trace) := by
            rw [Finset.sum_mul_sum]
            refine congrArg (((Fintype.card (σ → α) : ℂ) ^ 2)⁻¹ * ·) ?_
            refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun g _ ↦ by ring
  rw [scalarWeightA_def]
  rw [Finset.sum_congr rfl fun e _ ↦ hterm e]
  rw [← Finset.mul_sum]
  have hswap1 :
      ∑ e ∈ weightShell idIdx d, ∑ f : σ → ι, ∑ g : σ → ι,
        ((Umatᴴ * (multiOp op e)ᴴ * Umat * multiOp op f).trace *
          (Umatᴴ * multiOp op e * Umat * (multiOp op g)ᴴ).trace) *
        (((multiOp op f)ᴴ * M₁).trace * (multiOp op g * M₂).trace) =
      ∑ f : σ → ι, ∑ g : σ → ι,
        (∑ e ∈ weightShell idIdx d,
          (Umatᴴ * (multiOp op e)ᴴ * Umat * multiOp op f).trace *
            (Umatᴴ * multiOp op e * Umat * (multiOp op g)ᴴ).trace) *
        (((multiOp op f)ᴴ * M₁).trace * (multiOp op g * M₂).trace) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hswap1]
  have hinner :
      ∑ f : σ → ι, ∑ g : σ → ι,
        (∑ e ∈ weightShell idIdx d,
          (Umatᴴ * (multiOp op e)ᴴ * Umat * multiOp op f).trace *
            (Umatᴴ * multiOp op e * Umat * (multiOp op g)ᴴ).trace) *
        (((multiOp op f)ᴴ * M₁).trace * (multiOp op g * M₂).trace) =
      (Fintype.card (σ → α) : ℂ) ^ 2 *
        ∑ f ∈ weightShell idIdx d, ((multiOp op f)ᴴ * M₁).trace * (multiOp op f * M₂).trace := by
    rw [Finset.mul_sum]
    conv_rhs => rw [weightShell_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hsum_fg (g : σ → ι) :
        ∑ e ∈ weightShell idIdx d,
            (Umatᴴ * (multiOp op e)ᴴ * Umat * multiOp op f).trace *
              (Umatᴴ * multiOp op e * Umat * (multiOp op g)ᴴ).trace =
          if opWeight idIdx f = d ∧ f = g then (Fintype.card (σ → α) : ℂ) ^ 2 else 0 :=
      sum_conjTranspose_mul_trace_localUnitary hB U d f g
    rw [Finset.sum_congr rfl fun g _ ↦ congrArg (· * (((multiOp op f)ᴴ * M₁).trace *
      (multiOp op g * M₂).trace)) (hsum_fg g)]
    rw [Finset.sum_eq_single f]
    · by_cases hf : opWeight idIdx f = d <;> simp [hf]
    · intro g _ hgf; simp [hgf.symm]
    · intro hf; exact absurd (Finset.mem_univ f) hf
  rw [hinner, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hcard), one_mul, ← scalarWeightA_def]

/-- Local-unitary invariance of the univariate scalar `A`-enumerator (Theorem 3.1):
`A(z; U M₁ Uᴴ, U M₂ Uᴴ) = A(z; M₁, M₂)`. -/
theorem scalarEnumA_localUnitary_conj {σ α ι : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    (U : σ → Matrix.unitaryGroup α ℂ) (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    let Umat := Matrix.piKronecker (fun s ↦ (U s : Matrix α α ℂ))
    scalarEnumA op idIdx (Umat * M₁ * Umatᴴ) (Umat * M₂ * Umatᴴ) =
      scalarEnumA op idIdx M₁ M₂ := by
  dsimp only
  rw [scalarEnumA_eq_sum_weightShell, scalarEnumA_eq_sum_weightShell]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [scalarWeightA_localUnitary_conj hB U d M₁ M₂]

private lemma homScalarEnumA_eq_shell {σ α ι : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [Fintype ι] [DecidableEq ι] (op : ι → Matrix α α ℂ) (idIdx : ι)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    homScalarEnumA op idIdx M₁ M₂ =
      ∑ d ∈ Finset.Icc 0 (Fintype.card σ),
        MvPolynomial.C (scalarWeightA op idIdx d M₁ M₂) *
          MvPolynomial.X 0 ^ (Fintype.card σ - d) * MvPolynomial.X 1 ^ d := by
  rw [homScalarEnumA_def, ← biUnion_weightShell (σ := σ) idIdx, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [scalarWeightA_def, map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [mem_weightShell.mp hv]
  · intro d₁ hd₁ d₂ hd₂ hne
    exact pairwiseDisjoint_weightShell idIdx (Finset.Icc 0 (Fintype.card σ) : Set ℕ)
      hd₁ hd₂ hne

/-- Local-unitary invariance of the homogeneous scalar `A`-enumerator:
`A(w, z; U M₁ Uᴴ, U M₂ Uᴴ) = A(w, z; M₁, M₂)`. -/
theorem homScalarEnumA_localUnitary_conj {σ α ι : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    (U : σ → Matrix.unitaryGroup α ℂ) (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    let Umat := Matrix.piKronecker (fun s ↦ (U s : Matrix α α ℂ))
    homScalarEnumA op idIdx (Umat * M₁ * Umatᴴ) (Umat * M₂ * Umatᴴ) =
      homScalarEnumA op idIdx M₁ M₂ := by
  dsimp only
  rw [homScalarEnumA_eq_shell, homScalarEnumA_eq_shell]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [scalarWeightA_localUnitary_conj hB U d M₁ M₂]

/-- Local-unitary invariance of scalar `B`-weights:
`B_d(U M₁ Uᴴ, U M₂ Uᴴ) = B_d(M₁, M₂)` proved directly via Lemma 3.1. -/
theorem scalarWeightB_localUnitary_conj {σ α ι : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    (U : σ → Matrix.unitaryGroup α ℂ) (d : ℕ) (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    let Umat := Matrix.piKronecker (fun s ↦ (U s : Matrix α α ℂ))
    scalarWeightB op idIdx d (Umat * M₁ * Umatᴴ) (Umat * M₂ * Umatᴴ) =
      scalarWeightB op idIdx d M₁ M₂ := by
  dsimp only
  let Umat := Matrix.piKronecker (fun s ↦ (U s : Matrix α α ℂ))
  have hm := isUnitaryBasis_multiOp (σ := σ) hB
  have hcard : (Fintype.card (σ → α) : ℂ) ≠ 0 := hm.card_carrier_ne_zero
  have hconj (e : σ → ι) :
      ((multiOp op e)ᴴ * (Umat * M₁ * Umatᴴ) * multiOp op e * (Umat * M₂ * Umatᴴ)).trace =
        ((Umatᴴ * (multiOp op e)ᴴ * Umat) * M₁ * (Umatᴴ * multiOp op e * Umat) * M₂).trace := by
    calc ((multiOp op e)ᴴ * (Umat * M₁ * Umatᴴ) * multiOp op e * (Umat * M₂ * Umatᴴ)).trace
        = (((multiOp op e)ᴴ * Umat * M₁ * (Umatᴴ * multiOp op e * Umat) * M₂) * Umatᴴ).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Umatᴴ * ((multiOp op e)ᴴ * Umat * M₁ * (Umatᴴ * multiOp op e * Umat) * M₂)).trace :=
            Matrix.trace_mul_comm _ _
      _ = ((Umatᴴ * (multiOp op e)ᴴ * Umat) * M₁ * (Umatᴴ * multiOp op e * Umat) * M₂).trace := by
            simp only [Matrix.mul_assoc]
  rw [scalarWeightB_def]
  have hsum1 :
      ∑ v ∈ weightShell idIdx d,
        ((multiOp op v)ᴴ * (Umat * M₁ * Umatᴴ) * multiOp op v * (Umat * M₂ * Umatᴴ)).trace =
      ∑ e ∈ weightShell idIdx d,
        ((Umatᴴ * (multiOp op e)ᴴ * Umat) * M₁ * (Umatᴴ * multiOp op e * Umat) * M₂).trace :=
    Finset.sum_congr rfl fun e _ ↦ hconj e
  rw [hsum1]
  have hexp (e : σ → ι) (he : e ∈ weightShell idIdx d) :
      ((Umatᴴ * (multiOp op e)ᴴ * Umat) * M₁ * (Umatᴴ * multiOp op e * Umat) * M₂).trace =
        ((Fintype.card (σ → α) : ℂ) ^ 2)⁻¹ * ∑ f ∈ weightShell idIdx d, ∑ g ∈ weightShell idIdx d,
          ((Umatᴴ * (multiOp op e)ᴴ * Umat * multiOp op f).trace *
            (Umatᴴ * multiOp op e * Umat * (multiOp op g)ᴴ).trace) *
          ((multiOp op f)ᴴ * M₁ * multiOp op g * M₂).trace := by
    have hewt : opWeight idIdx e = d := mem_weightShell.mp he
    have h1 := localUnitary_conj_multiOp_conjTranspose_eq_sum_weightShell hB U hewt
    have h2 := localUnitary_conj_multiOp_eq_sum_weightShell hB U hewt
    dsimp only at h1 h2
    conv_lhs => rw [h1, h2]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [← mul_assoc, ← mul_inv, ← sq]
    refine congrArg (((Fintype.card (σ → α) : ℂ) ^ 2)⁻¹ * ·) ?_
    simp only [Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun g _ ↦ by ring
  rw [Finset.sum_congr rfl hexp, ← Finset.mul_sum]
  have hswap1 :
      ∑ e ∈ weightShell idIdx d, ∑ f ∈ weightShell idIdx d, ∑ g ∈ weightShell idIdx d,
        ((Umatᴴ * (multiOp op e)ᴴ * Umat * multiOp op f).trace *
          (Umatᴴ * multiOp op e * Umat * (multiOp op g)ᴴ).trace) *
        ((multiOp op f)ᴴ * M₁ * multiOp op g * M₂).trace =
      ∑ f ∈ weightShell idIdx d, ∑ g ∈ weightShell idIdx d,
        (∑ e ∈ weightShell idIdx d,
          (Umatᴴ * (multiOp op e)ᴴ * Umat * multiOp op f).trace *
            (Umatᴴ * multiOp op e * Umat * (multiOp op g)ᴴ).trace) *
        ((multiOp op f)ᴴ * M₁ * multiOp op g * M₂).trace := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hswap1]
  have hinner :
      ∑ f ∈ weightShell idIdx d, ∑ g ∈ weightShell idIdx d,
        (∑ e ∈ weightShell idIdx d,
          (Umatᴴ * (multiOp op e)ᴴ * Umat * multiOp op f).trace *
            (Umatᴴ * multiOp op e * Umat * (multiOp op g)ᴴ).trace) *
        ((multiOp op f)ᴴ * M₁ * multiOp op g * M₂).trace =
      (Fintype.card (σ → α) : ℂ) ^ 2 *
        ∑ f ∈ weightShell idIdx d, ((multiOp op f)ᴴ * M₁ * multiOp op f * M₂).trace := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    have hfwt : opWeight idIdx f = d := mem_weightShell.mp hf
    have hsum_fg (g : σ → ι) :
        ∑ e ∈ weightShell idIdx d,
            (Umatᴴ * (multiOp op e)ᴴ * Umat * multiOp op f).trace *
              (Umatᴴ * multiOp op e * Umat * (multiOp op g)ᴴ).trace =
          if opWeight idIdx f = d ∧ f = g then (Fintype.card (σ → α) : ℂ) ^ 2 else 0 :=
      sum_conjTranspose_mul_trace_localUnitary hB U d f g
    simp_rw [hsum_fg]
    rw [Finset.sum_eq_single f]
    · simp [hfwt]
    · intro g _ hgf; simp [hgf.symm]
    · intro hmem; exact absurd hf hmem
  rw [hinner, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hcard), one_mul, ← scalarWeightB_def]

/-- Local-unitary invariance of the univariate scalar `B`-enumerator:
`B(z; U M₁ Uᴴ, U M₂ Uᴴ) = B(z; M₁, M₂)`. -/
theorem scalarEnumB_localUnitary_conj {σ α ι : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    (U : σ → Matrix.unitaryGroup α ℂ) (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    let Umat := Matrix.piKronecker (fun s ↦ (U s : Matrix α α ℂ))
    scalarEnumB op idIdx (Umat * M₁ * Umatᴴ) (Umat * M₂ * Umatᴴ) =
      scalarEnumB op idIdx M₁ M₂ := by
  dsimp only
  rw [scalarEnumB_eq_sum_weightShell, scalarEnumB_eq_sum_weightShell]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [scalarWeightB_localUnitary_conj hB U d M₁ M₂]

private lemma homScalarEnumB_eq_shell {σ α ι : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [Fintype ι] [DecidableEq ι] (op : ι → Matrix α α ℂ) (idIdx : ι)
    (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    homScalarEnumB op idIdx M₁ M₂ =
      ∑ d ∈ Finset.Icc 0 (Fintype.card σ),
        MvPolynomial.C (scalarWeightB op idIdx d M₁ M₂) *
          MvPolynomial.X 0 ^ (Fintype.card σ - d) * MvPolynomial.X 1 ^ d := by
  rw [homScalarEnumB_def, ← biUnion_weightShell (σ := σ) idIdx, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [scalarWeightB_def, map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [mem_weightShell.mp hv]
  · intro d₁ hd₁ d₂ hd₂ hne
    exact pairwiseDisjoint_weightShell idIdx (Finset.Icc 0 (Fintype.card σ) : Set ℕ)
      hd₁ hd₂ hne

/-- Local-unitary invariance of the homogeneous scalar `B`-enumerator:
`B(w, z; U M₁ Uᴴ, U M₂ Uᴴ) = B(w, z; M₁, M₂)`. -/
theorem homScalarEnumB_localUnitary_conj {σ α ι : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {op : ι → Matrix α α ℂ} {idIdx : ι} (hB : IsUnitaryBasis op idIdx)
    (U : σ → Matrix.unitaryGroup α ℂ) (M₁ M₂ : Matrix (σ → α) (σ → α) ℂ) :
    let Umat := Matrix.piKronecker (fun s ↦ (U s : Matrix α α ℂ))
    homScalarEnumB op idIdx (Umat * M₁ * Umatᴴ) (Umat * M₂ * Umatᴴ) =
      homScalarEnumB op idIdx M₁ M₂ := by
  dsimp only
  rw [homScalarEnumB_eq_shell, homScalarEnumB_eq_shell]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [scalarWeightB_localUnitary_conj hB U d M₁ M₂]

end UnitaryInvariance

end Papers.arxiv_2211_02756
