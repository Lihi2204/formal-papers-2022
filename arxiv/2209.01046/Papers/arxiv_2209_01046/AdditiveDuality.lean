module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omri Dalin, Ron Ofir, Eyal Bar Shalom,
   Alexander Ovseevich, Francesco Bullo, Michael Margaliot, "Verifying $k$-Contraction without
   Computing $k$-Compounds", arXiv:2209.01046, https://arxiv.org/abs/2209.01046. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01046.AdditiveCompound
public import Papers.arxiv_2209_01046.CompoundDuality
public import Papers.arxiv_2209_01046.LogNormBasics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Duality Between Additive Compounds, Matrix Exponentials, and Logarithmic Norms

This module formalizes the additive-compound duality identities, exponential-compound duality, and
logarithmic-norm duality from Dalin, Ofir, Bar Shalom, Ovseevich, Bullo, and Margaliot,
*Verifying $k$-Contraction without Computing $k$-Compounds* (`arXiv:2209.01046`), proved under
standard Lean axioms.

## Main results

* `addCompound_transpose_add_duality_conj`, `addCompound_eq_trace_smul_one_sub_duality_conj`:
  additive-compound duality `(A^{[k]})ᵀ + Uᵀ A^{[n - k]} U = tr(A) I_r` and its transposed form.
* `example_addCompound_duality_3_2`, `counterexample_naive_dualityMatrix_2_4`,
  `addCompound_sub_one_eq_trace_sub_duality_conj`: the `3 × 3` diagonal example, a `4 × 4`
  counterexample showing the naive alternating anti-diagonal sign matrix fails, and the
  `k = n - 1` specialization `A^{[n - 1]} = tr(A) I - Uᵀ Aᵀ U`.
* `commute_addCompound_transpose_duality_conj`, `addCompound_half_duality`: commutativity of
  `(A^{[k]})ᵀ` with `Uᵀ A^{[n - k]} U` and the even-dimension specialization `k = n / 2`.
* `multCompound_exp_transpose_eq_duality_conj`, `example_multCompound_exp_3_2`: duality for the
  multiplicative compounds of the matrix exponential
  `((exp A)^{(k)})ᵀ = exp(tr A) Uᵀ (exp (-A))^{(n - k)} U`.
* `inducedLogNorm_addCompound_eq_trace_add_scaled`, `lpLogNorm_addCompound_eq_trace_add_conj`,
  `inducedLogNorm_addCompound_half`, `lpLogNorm_addCompound_half`,
  `lpLogNorm_two_addCompound_half`, `example_lpLogNorm_two_addCompound_half_diagonal`:
  logarithmic-norm duality for general induced norms and `ℓ^p` norms, half-order specializations,
  and the antitone diagonal example.
-/

public section

namespace Papers.arxiv_2209_01046

open scoped ENNReal Matrix

/-! ### Duality between additive compounds -/

private lemma hasDerivAt_det_one_add_smul {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    HasDerivAt (fun ε : 𝕜 ↦ (1 + ε • A).det) A.trace 0 := by
  let i₀ : Fin (n.choose n) := ⟨0, by simp⟩
  have h := hasDerivAt_multCompound_one_add_smul (k := n) A i₀ i₀
  have hfun : (fun ε : 𝕜 ↦ multCompound n (1 + ε • A) i₀ i₀) =
      fun ε : 𝕜 ↦ (1 + ε • A).det := by
    funext ε
    rw [multCompound_self, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have hval : addCompound n A i₀ i₀ = A.trace := by
    rw [addCompound_self, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  rwa [hfun, hval] at h

/-- Duality between `k`- and `(n - k)`-additive compounds:
`(A^{[k]})ᵀ + Uᵀ A^{[n - k]} U = tr(A) I_r`. -/
theorem addCompound_transpose_add_duality_conj {k n : ℕ} (hk : k ≤ n) {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    (addCompound k A)ᵀ +
        (dualityMatrix k n 𝕜)ᵀ * castChooseSymm hk (addCompound (n - k) A) *
          dualityMatrix k n 𝕜 =
      A.trace • 1 := by
  let U : Matrix (Fin (n.choose k)) (Fin (n.choose k)) 𝕜 := dualityMatrix k n 𝕜
  let f : 𝕜 → Matrix (Fin (n.choose k)) (Fin (n.choose k)) 𝕜 :=
    fun ε ↦ (multCompound k (1 + ε • A))ᵀ
  let g : 𝕜 → Matrix (Fin (n.choose k)) (Fin (n.choose k)) 𝕜 :=
    fun ε ↦ Uᵀ * castChooseSymm hk (multCompound (n - k) (1 + ε • A)) * U
  have hf0 : f 0 = 1 := by
    simp [f]
  have hg0 : g 0 = 1 := by
    simp [g, U]
  have hfg : ∀ ε : 𝕜, f ε * g ε = (1 + ε • A).det • 1 := fun ε ↦
    multCompound_transpose_mul_duality_conj hk (1 + ε • A)
  have hf_deriv : ∀ i p : Fin (n.choose k),
      HasDerivAt (fun ε : 𝕜 ↦ f ε i p) ((addCompound k A)ᵀ i p) 0 := fun i p ↦ by
    simpa [f, Matrix.transpose_apply] using hasDerivAt_multCompound_one_add_smul (k := k) A p i
  have hg_deriv : ∀ p j : Fin (n.choose k),
      HasDerivAt (fun ε : 𝕜 ↦ g ε p j)
        ((Uᵀ * castChooseSymm hk (addCompound (n - k) A) * U) p j) 0 := fun p j ↦ by
    have hfun : (fun ε : 𝕜 ↦ g ε p j) =
        fun ε : 𝕜 ↦
          ((idxSign (lexEmbEquiv k n p) : 𝕜) * (idxSign (lexEmbEquiv k n j) : 𝕜)) *
            multCompound (n - k) (1 + ε • A)
              (finCongr (Nat.choose_symm hk).symm p.rev)
              (finCongr (Nat.choose_symm hk).symm j.rev) := by
      funext ε
      simp only [g, U, dualityMatrix_conj_apply, castChooseSymm_apply]
    rw [hfun, dualityMatrix_conj_apply, castChooseSymm_apply]
    exact (hasDerivAt_multCompound_one_add_smul (k := n - k) A
      (finCongr (Nat.choose_symm hk).symm p.rev)
      (finCongr (Nat.choose_symm hk).symm j.rev)).const_mul _
  ext i j
  have hlhs_fun : (fun ε : 𝕜 ↦ (f ε * g ε) i j) = fun ε ↦ ∑ p, f ε i p * g ε p j := by
    funext ε
    rw [Matrix.mul_apply]
  have hlhs_deriv : HasDerivAt (fun ε : 𝕜 ↦ (f ε * g ε) i j)
      ((addCompound k A)ᵀ i j +
        (Uᵀ * castChooseSymm hk (addCompound (n - k) A) * U) i j) 0 := by
    rw [hlhs_fun]
    have hsum := HasDerivAt.fun_sum (u := Finset.univ)
      (fun p _ ↦ (hf_deriv i p).mul (hg_deriv p j))
    refine hsum.congr_deriv ?_
    rw [Finset.sum_add_distrib]
    have h1 : ∑ p : Fin (n.choose k), (addCompound k A)ᵀ i p * g 0 p j =
        (addCompound k A)ᵀ i j := by
      rw [hg0]
      simp [Matrix.one_apply]
    have h2 : ∑ p : Fin (n.choose k),
        f 0 i p * (Uᵀ * castChooseSymm hk (addCompound (n - k) A) * U) p j =
        (Uᵀ * castChooseSymm hk (addCompound (n - k) A) * U) i j := by
      rw [hf0]
      simp [Matrix.one_apply]
    rw [h1, h2]
  have hrhs_deriv : HasDerivAt (fun ε : 𝕜 ↦ ((1 + ε • A).det •
      (1 : Matrix (Fin (n.choose k)) (Fin (n.choose k)) 𝕜)) i j)
      ((A.trace • (1 : Matrix (Fin (n.choose k)) (Fin (n.choose k)) 𝕜)) i j) 0 := by
    simpa [Matrix.smul_apply, smul_eq_mul] using
      (hasDerivAt_det_one_add_smul A).mul_const
        ((1 : Matrix (Fin (n.choose k)) (Fin (n.choose k)) 𝕜) i j)
  have hfun_eq : (fun ε : 𝕜 ↦ (f ε * g ε) i j) =
      fun ε : 𝕜 ↦ ((1 + ε • A).det •
        (1 : Matrix (Fin (n.choose k)) (Fin (n.choose k)) 𝕜)) i j := by
    funext ε
    rw [hfg ε]
  rw [hfun_eq] at hlhs_deriv
  exact hlhs_deriv.unique hrhs_deriv

/-- Transposed additive-compound duality:
`A^{[k]} + Uᵀ (A^{[n - k]})ᵀ U = tr(A) I_r`. -/
theorem addCompound_add_duality_conj_transpose {k n : ℕ} (hk : k ≤ n) {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    addCompound k A +
        (dualityMatrix k n 𝕜)ᵀ * (castChooseSymm hk (addCompound (n - k) A))ᵀ *
          dualityMatrix k n 𝕜 =
      A.trace • 1 := by
  have h := congrArg Matrix.transpose (addCompound_transpose_add_duality_conj hk A)
  simpa [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_smul,
    Matrix.mul_assoc] using h

/-- Rearranged additive-compound duality:
`A^{[k]} = tr(A) I_r - Uᵀ (A^{[n - k]})ᵀ U`. -/
theorem addCompound_eq_trace_smul_one_sub_duality_conj {k n : ℕ} (hk : k ≤ n) {𝕜 : Type*}
    [RCLike 𝕜] (A : Matrix (Fin n) (Fin n) 𝕜) :
    addCompound k A =
      A.trace • 1 -
        (dualityMatrix k n 𝕜)ᵀ * (castChooseSymm hk (addCompound (n - k) A))ᵀ *
          dualityMatrix k n 𝕜 :=
  eq_sub_of_add_eq (addCompound_add_duality_conj_transpose hk A)

/-! ### Concrete examples, counterexample, and special cases -/

/-- Explicit `3 × 3` diagonal verification of additive-compound duality for `n = 3, k = 2`:
for `A = diag(a₁, a₂, a₃)`, `A^{[2]} = diag(a₁ + a₂, a₁ + a₃, a₂ + a₃)`, `A^{[1]} = A`,
`Uᵀ A U = diag(a₃, a₂, a₁)`, and `(A^{[2]})ᵀ + Uᵀ A U = (a₁ + a₂ + a₃) I₃`. -/
theorem example_addCompound_duality_3_2 {𝕜 : Type*} [RCLike 𝕜] (a₁ a₂ a₃ : 𝕜) :
    let U : Matrix (Fin 3) (Fin 3) 𝕜 := dualityMatrix 2 3 𝕜
    let A : Matrix (Fin 3) (Fin 3) 𝕜 := Matrix.diagonal ![a₁, a₂, a₃]
    let A2 : Matrix (Fin 3) (Fin 3) 𝕜 := addCompound 2 A
    let A1 : Matrix (Fin 3) (Fin 3) 𝕜 :=
      castChooseSymm (by omega : 2 ≤ 3) (addCompound (3 - 2) A)
    A2 = Matrix.diagonal ![a₁ + a₂, a₁ + a₃, a₂ + a₃] ∧
    A1 = A ∧
    Uᵀ * A * U = Matrix.diagonal ![a₃, a₂, a₁] ∧
    A2ᵀ + Uᵀ * A1 * U = (a₁ + a₂ + a₃) • (1 : Matrix (Fin 3) (Fin 3) 𝕜) := by
  intro U A A2 A1
  have hmult := example_multCompound_duality_3_2 (R := 𝕜) a₁ a₂ a₃
  have hUAU : Uᵀ * A * U = Matrix.diagonal ![a₃, a₂, a₁] := hmult.2.2.2.1
  have hA1 : A1 = A := by
    change castChooseSymm (by omega : 2 ≤ 3) (addCompound 1 A) = A
    rw [addCompound_one_order, castChooseSymm_def]
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply]
    rfl
  have htr : A.trace = a₁ + a₂ + a₃ := by
    simp [A, Matrix.trace_diagonal, Fin.sum_univ_three, add_assoc]
  have hdual : A2ᵀ + Uᵀ * A1 * U = (a₁ + a₂ + a₃) • (1 : Matrix (Fin 3) (Fin 3) 𝕜) := by
    have h := addCompound_transpose_add_duality_conj (by omega : 2 ≤ 3) A
    rw [htr] at h
    exact h
  have hA2_symm : A2ᵀ = A2 := isSymm_addCompound (Matrix.isSymm_diagonal _)
  have hA2 : A2 = Matrix.diagonal ![a₁ + a₂, a₁ + a₃, a₂ + a₃] := by
    have hsub : A2 = (a₁ + a₂ + a₃) • (1 : Matrix (Fin 3) (Fin 3) 𝕜) - Uᵀ * A * U := by
      rw [← hA2_symm, ← hA1]
      exact eq_sub_of_add_eq hdual
    rw [hsub, hUAU]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  exact ⟨hA2, hA1, hUAU, hdual⟩

private lemma addCompound_congr_order {k₁ k₂ n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (hk : k₁ = k₂) (A : Matrix (Fin n) (Fin n) 𝕜) :
    Matrix.reindex (finCongr (by rw [hk])) (finCongr (by rw [hk])) (addCompound k₁ A) =
      addCompound k₂ A := by
  subst hk
  simp

private def mkEmb2Fin4 (a b : Fin 4) (hab : a < b) : Fin 2 ↪o Fin 4 :=
  OrderEmbedding.ofStrictMono ![a, b] (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all)

private lemma strictMono_fin_eq_id_aux {r : ℕ} {f : Fin r → Fin r} (hf : StrictMono f) :
    ∀ i : Fin r, f i = i := by
  have hle : ∀ {g : Fin r → Fin r}, StrictMono g → ∀ i : Fin r, i.val ≤ (g i).val := by
    intro g hg ⟨m, hm⟩
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have hlt : (⟨m, by omega⟩ : Fin r) < ⟨m + 1, hm⟩ := by simp
      have hstep : (g ⟨m, by omega⟩).val < (g ⟨m + 1, hm⟩).val := hg hlt
      have hprev : m ≤ (g ⟨m, by omega⟩).val := ih (by omega)
      dsimp only
      omega
  have hdual : StrictMono (fun i : Fin r ↦ (f i.rev).rev) :=
    fun _ _ hij ↦ Fin.rev_lt_rev.mpr (hf (Fin.rev_lt_rev.mpr hij))
  intro i
  have h1 : i.val ≤ (f i).val := hle hf i
  have h2 : i.rev.val ≤ ((f i.rev.rev).rev).val := hle hdual i.rev
  simp only [Fin.rev_rev, Fin.val_rev] at h2
  have hi := i.isLt
  have hfi := (f i).isLt
  ext
  omega

/-- Counterexample for `n = 4, k = 2`: replacing `dualityMatrix 2 4 ℝ` by the naive alternating
anti-diagonal matrix `u_{ij} = (-1)^{j + 1}` (for `i + j + 1 = 6`) violates the additive-compound
duality identity `(A^{[2]})ᵀ + Uᵀ A^{[2]} U = tr(A) I₆`. -/
theorem counterexample_naive_dualityMatrix_2_4 :
    let UNaive : Matrix (Fin (Nat.choose 4 2)) (Fin (Nat.choose 4 2)) ℝ :=
      Matrix.of fun i j ↦
        if i.val + j.val + 1 = Nat.choose 4 2 then (-1 : ℝ) ^ (j.val + 1) else 0
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ,
      (addCompound 2 A)ᵀ + UNaiveᵀ * addCompound 2 A * UNaive ≠ A.trace • 1 := by
  intro UNaive
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.single 0 2 1
  refine ⟨A, fun hbad ↦ ?_⟩
  have hdual_true :
      (addCompound 2 A)ᵀ +
          (dualityMatrix 2 4 ℝ)ᵀ * addCompound 2 A * dualityMatrix 2 4 ℝ =
        A.trace • 1 := by
    have h0 := addCompound_transpose_add_duality_conj (by omega : 2 ≤ 4) A
    have hcast : castChooseSymm (by omega : 2 ≤ 4) (addCompound (4 - 2) A) = addCompound 2 A := by
      rw [castChooseSymm_def]
      exact addCompound_congr_order (by omega : 4 - 2 = 2) A
    rwa [hcast] at h0
  let i3 : Fin (Nat.choose 4 2) := ⟨3, by decide⟩
  let i0 : Fin (Nat.choose 4 2) := ⟨0, by decide⟩
  let i2 : Fin (Nat.choose 4 2) := ⟨2, by decide⟩
  let i5 : Fin (Nat.choose 4 2) := ⟨5, by decide⟩
  have heq_conj :
      ((dualityMatrix 2 4 ℝ)ᵀ * addCompound 2 A * dualityMatrix 2 4 ℝ) i3 i0 =
        (UNaiveᵀ * addCompound 2 A * UNaive) i3 i0 := by
    have h1 := congrArg (fun M : Matrix (Fin (Nat.choose 4 2)) (Fin (Nat.choose 4 2)) ℝ ↦
      M i3 i0) hdual_true
    have h2 := congrArg (fun M : Matrix (Fin (Nat.choose 4 2)) (Fin (Nat.choose 4 2)) ℝ ↦
      M i3 i0) hbad
    simp only [Matrix.add_apply] at h1 h2
    linarith
  let e : Fin 6 → (Fin 2 ↪o Fin 4) :=
    ![mkEmb2Fin4 0 1 (by decide), mkEmb2Fin4 0 2 (by decide), mkEmb2Fin4 0 3 (by decide),
      mkEmb2Fin4 1 2 (by decide), mkEmb2Fin4 1 3 (by decide), mkEmb2Fin4 2 3 (by decide)]
  have he : ∀ i j : Fin 6, i < j → lexLT (e i) (e j) := by
    intro i j hij
    rw [lexLT_iff]
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide))
    all_goals
      first
      | exact ⟨0, fun r hr ↦ by omega, by decide⟩
      | exact ⟨1, fun r hr ↦ by fin_cases r <;> (try exact absurd hr (by decide)); rfl,
          by decide⟩
  have hlex : ∀ j : Fin 6, lexEmbEquiv 2 4 j = e j := by
    have hmono : StrictMono (fun i : Fin 6 ↦ (lexEmbEquiv 2 4).symm (e i)) := by
      intro i j hij
      rw [lexEmbEquiv_lt_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact he i j hij
    intro j
    have hid := strictMono_fin_eq_id_aux hmono j
    simpa using congrArg (lexEmbEquiv 2 4) hid.symm
  have hrev3 : i3.rev = i2 := by decide
  have hrev0 : i0.rev = i5 := by decide
  have htrue_val :
      ((dualityMatrix 2 4 ℝ)ᵀ * addCompound 2 A * dualityMatrix 2 4 ℝ) i3 i0 =
        addCompound 2 A i2 i5 := by
    rw [dualityMatrix_conj_apply, hrev3, hrev0, hlex i3, hlex i0]
    have hs3 : idxSign (e i3) = -1 := by rw [idxSign_def]; decide
    have hs0 : idxSign (e i0) = -1 := by rw [idxSign_def]; decide
    rw [hs3, hs0]
    norm_num
  have hnaive_val :
      (UNaiveᵀ * addCompound 2 A * UNaive) i3 i0 = -addCompound 2 A i2 i5 := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, UNaive, Matrix.of_apply,
      add_val_add_one_eq_iff_eq_rev]
    rw [Finset.sum_eq_single i0.rev]
    · rw [Finset.sum_eq_single i3.rev]
      · simp only [↓reduceIte, hrev3, hrev0]
        have hv3 : i3.val = 3 := rfl
        have hv0 : i0.val = 0 := rfl
        rw [hv3, hv0]
        ring
      · intro p _ hp
        simp [hp]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro q _ hq
      simp [hq]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hzero : addCompound 2 A i2 i5 = 0 := by
    rw [htrue_val, hnaive_val] at heq_conj
    linarith
  have h25 : addCompound 2 A i2 i5 = 1 := by
    have hne : lexEmbEquiv 2 4 i2 0 ≠ lexEmbEquiv 2 4 i5 0 := by
      rw [hlex i2, hlex i5]; decide
    have hdiff : Finset.image (lexEmbEquiv 2 4 i2) Finset.univ \ {lexEmbEquiv 2 4 i2 0} =
        Finset.image (lexEmbEquiv 2 4 i5) Finset.univ \ {lexEmbEquiv 2 4 i5 0} := by
      rw [hlex i2, hlex i5]; decide
    rw [addCompound_apply_diff_one A i2 i5 0 0 hne hdiff, hlex i2, hlex i5]
    have h0 : e i2 0 = 0 := rfl
    have h2 : e i5 0 = 2 := rfl
    rw [h0, h2]
    simp [A]
  linarith

/-- Special case `k = n - 1` of additive-compound duality (`1 ≤ n`):
`A^{[n - 1]} = tr(A) I_n - Uᵀ Aᵀ U` (with `Aᵀ` reindexed along `n = n.choose (n - 1)`). -/
theorem addCompound_sub_one_eq_trace_sub_duality_conj {n : ℕ} (hn : 1 ≤ n) {𝕜 : Type*}
    [RCLike 𝕜] (A : Matrix (Fin n) (Fin n) 𝕜) :
    let hchoose : n = n.choose (n - 1) :=
      ((Nat.choose_one_right n).symm.trans
        (congrArg n.choose (by omega : 1 = n - (n - 1)))).trans (Nat.choose_symm (Nat.sub_le n 1))
    addCompound (n - 1) A =
      A.trace • 1 -
        (dualityMatrix (n - 1) n 𝕜)ᵀ *
          Matrix.reindex (finCongr hchoose) (finCongr hchoose) Aᵀ *
          dualityMatrix (n - 1) n 𝕜 := by
  intro hchoose
  rw [addCompound_eq_trace_smul_one_sub_duality_conj (Nat.sub_le n 1) A]
  congr 2
  have hsub : n - (n - 1) = 1 := by omega
  have hcast : castChooseSymm (Nat.sub_le n 1) (addCompound (n - (n - 1)) A) =
      Matrix.reindex (finCongr hchoose) (finCongr hchoose) A := by
    have h1 := addCompound_congr_order hsub A
    have h2 : addCompound (n - (n - 1)) A =
        Matrix.reindex (finCongr (by rw [hsub])).symm (finCongr (by rw [hsub])).symm
          (addCompound 1 A) := by
      rw [← h1]
      ext i j
      simp
    rw [castChooseSymm_def, h2, addCompound_one_order]
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply]
    congr 1
  rw [hcast]
  ext i j
  simp

/-! ### Commutativity and even-dimension half-order additive duality -/

/-- Commutativity of `(A^{[k]})ᵀ` and `Uᵀ A^{[n - k]} U`. -/
theorem commute_addCompound_transpose_duality_conj {k n : ℕ} (hk : k ≤ n) {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    Commute (addCompound k A)ᵀ
      ((dualityMatrix k n 𝕜)ᵀ * castChooseSymm hk (addCompound (n - k) A) *
        dualityMatrix k n 𝕜) := by
  set B : Matrix (Fin (n.choose k)) (Fin (n.choose k)) 𝕜 :=
    (dualityMatrix k n 𝕜)ᵀ * castChooseSymm hk (addCompound (n - k) A) * dualityMatrix k n 𝕜
  have hA : (addCompound k A)ᵀ = A.trace • 1 - B :=
    eq_sub_of_add_eq (addCompound_transpose_add_duality_conj hk A)
  rw [Commute, SemiconjBy, hA, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one]

/-- Even-dimension half-order additive-compound duality:
`(A^{[m]})ᵀ + Uᵀ A^{[m]} U = tr(A) I_r` for `A ∈ 𝕜^{(2m) × (2m)}`. -/
theorem addCompound_half_duality {m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜) :
    (addCompound m A)ᵀ +
        (dualityMatrix m (2 * m) 𝕜)ᵀ * addCompound m A * dualityMatrix m (2 * m) 𝕜 =
      A.trace • 1 := by
  have hm : m ≤ 2 * m := by omega
  have hcast : castChooseSymm hm (addCompound (2 * m - m) A) = addCompound m A := by
    rw [castChooseSymm_def]
    exact addCompound_congr_order (by omega : 2 * m - m = m) A
  simpa [hcast] using addCompound_transpose_add_duality_conj hm A

/-- Rearranged even-dimension half-order additive-compound duality:
`A^{[m]} = tr(A) I_r - Uᵀ (A^{[m]})ᵀ U` for `A ∈ 𝕜^{(2m) × (2m)}`. -/
theorem addCompound_half_eq_trace_sub_duality_conj {m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜) :
    addCompound m A =
      A.trace • 1 -
        (dualityMatrix m (2 * m) 𝕜)ᵀ * (addCompound m A)ᵀ * dualityMatrix m (2 * m) 𝕜 := by
  have h := congrArg Matrix.transpose (addCompound_half_duality A)
  have hadd : addCompound m A +
      (dualityMatrix m (2 * m) 𝕜)ᵀ * (addCompound m A)ᵀ * dualityMatrix m (2 * m) 𝕜 =
      A.trace • 1 := by
    simpa [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_smul,
      Matrix.mul_assoc] using h
  exact eq_sub_of_add_eq hadd

/-! ### Duality between multiplicative compounds of the matrix exponential -/

open scoped Matrix.Norms.Operator in
private lemma reindex_finCongr_exp {m₁ m₂ : ℕ} (h : m₁ = m₂) {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix (Fin m₁) (Fin m₁) 𝕜) :
    Matrix.reindex (finCongr h) (finCongr h) (NormedSpace.exp M) =
      NormedSpace.exp (Matrix.reindex (finCongr h) (finCongr h) M) := by
  subst h
  simp

open scoped Matrix.Norms.Operator in
private lemma castChooseSymm_exp {k n : ℕ} (hk : k ≤ n) {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix (Fin (n.choose (n - k))) (Fin (n.choose (n - k))) 𝕜) :
    castChooseSymm hk (NormedSpace.exp M) = NormedSpace.exp (castChooseSymm hk M) := by
  rw [castChooseSymm_def, castChooseSymm_def]
  exact reindex_finCongr_exp (Nat.choose_symm hk) M

open scoped Matrix.Norms.Operator in
private lemma exp_smul_one_matrix {m : Type*} [Fintype m] [DecidableEq m] {𝕜 : Type*} [RCLike 𝕜]
    (c : 𝕜) :
    NormedSpace.exp (c • (1 : Matrix m m 𝕜)) = NormedSpace.exp c • (1 : Matrix m m 𝕜) := by
  have h1 : c • (1 : Matrix m m 𝕜) = Matrix.diagonal (fun _ : m ↦ c) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [h1, Matrix.exp_diagonal, Pi.exp_def]
  ext i j
  by_cases hij : i = j <;> simp [hij]

open scoped Matrix.Norms.Operator in
/-- Duality between multiplicative compounds of the matrix exponential:
`((exp A)^{(k)})ᵀ = exp(tr A) • (Uᵀ (exp (-A))^{(n - k)} U)`. -/
theorem multCompound_exp_transpose_eq_duality_conj {k n : ℕ} (hk : k ≤ n) {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    (multCompound k (NormedSpace.exp A))ᵀ =
      NormedSpace.exp A.trace •
        ((dualityMatrix k n 𝕜)ᵀ *
          castChooseSymm hk (multCompound (n - k) (NormedSpace.exp (-A))) *
          dualityMatrix k n 𝕜) := by
  let U : Matrix (Fin (n.choose k)) (Fin (n.choose k)) 𝕜 := dualityMatrix k n 𝕜
  have hU_unit : IsUnit U :=
    isUnit_iff_exists.mpr ⟨Uᵀ, dualityMatrix_mul_transpose_self k n 𝕜,
      dualityMatrix_transpose_mul_self k n 𝕜⟩
  have hU_inv : U⁻¹ = Uᵀ := Matrix.inv_eq_right_inv (dualityMatrix_mul_transpose_self k n 𝕜)
  have hconj_exp :
      Uᵀ * castChooseSymm hk (multCompound (n - k) (NormedSpace.exp A)) * U =
        NormedSpace.exp (Uᵀ * castChooseSymm hk (addCompound (n - k) A) * U) := by
    rw [multCompound_exp, castChooseSymm_exp, ← hU_inv, Matrix.exp_conj' U _ hU_unit]
  have hD :
      (multCompound k (NormedSpace.exp A))ᵀ *
          (Uᵀ * castChooseSymm hk (multCompound (n - k) (NormedSpace.exp A)) * U) =
        NormedSpace.exp A.trace • 1 := by
    rw [multCompound_exp, ← Matrix.exp_transpose, hconj_exp,
      ← Matrix.exp_add_of_commute _ _ (commute_addCompound_transpose_duality_conj hk A),
      addCompound_transpose_add_duality_conj hk A, exp_smul_one_matrix]
  have hright_inv :
      (Uᵀ * castChooseSymm hk (multCompound (n - k) (NormedSpace.exp A)) * U) *
          (Uᵀ * castChooseSymm hk (multCompound (n - k) (NormedSpace.exp (-A))) * U) =
        1 := by
    have hexp_mul : NormedSpace.exp A * NormedSpace.exp (-A) = 1 := by
      rw [← Matrix.exp_add_of_commute A (-A) (Commute.neg_right rfl), add_neg_cancel,
        NormedSpace.exp_zero]
    calc
      (Uᵀ * castChooseSymm hk (multCompound (n - k) (NormedSpace.exp A)) * U) *
          (Uᵀ * castChooseSymm hk (multCompound (n - k) (NormedSpace.exp (-A))) * U)
        = Uᵀ * (castChooseSymm hk (multCompound (n - k) (NormedSpace.exp A)) *
            ((U * Uᵀ) * castChooseSymm hk (multCompound (n - k) (NormedSpace.exp (-A))))) * U := by
          simp only [Matrix.mul_assoc]
      _ = Uᵀ * (castChooseSymm hk (multCompound (n - k) (NormedSpace.exp A)) *
            castChooseSymm hk (multCompound (n - k) (NormedSpace.exp (-A)))) * U := by
          rw [dualityMatrix_mul_transpose_self, Matrix.one_mul]
      _ = Uᵀ * castChooseSymm hk (multCompound (n - k) (NormedSpace.exp A * NormedSpace.exp (-A))) *
            U := by
          rw [← castChooseSymm_mul, ← multCompound_mul]
      _ = 1 := by
          rw [hexp_mul, multCompound_one, castChooseSymm_one, Matrix.mul_one,
            dualityMatrix_transpose_mul_self]
  calc
    (multCompound k (NormedSpace.exp A))ᵀ
      = (multCompound k (NormedSpace.exp A))ᵀ * 1 := (Matrix.mul_one _).symm
    _ = (multCompound k (NormedSpace.exp A))ᵀ *
          ((Uᵀ * castChooseSymm hk (multCompound (n - k) (NormedSpace.exp A)) * U) *
            (Uᵀ * castChooseSymm hk (multCompound (n - k) (NormedSpace.exp (-A))) * U)) := by
        rw [hright_inv]
    _ = ((multCompound k (NormedSpace.exp A))ᵀ *
          (Uᵀ * castChooseSymm hk (multCompound (n - k) (NormedSpace.exp A)) * U)) *
          (Uᵀ * castChooseSymm hk (multCompound (n - k) (NormedSpace.exp (-A))) * U) := by
        simp only [Matrix.mul_assoc]
    _ = (NormedSpace.exp A.trace • 1) *
          (Uᵀ * castChooseSymm hk (multCompound (n - k) (NormedSpace.exp (-A))) * U) := by
        rw [hD]
    _ = NormedSpace.exp A.trace •
          (Uᵀ * castChooseSymm hk (multCompound (n - k) (NormedSpace.exp (-A))) * U) := by
        rw [Matrix.smul_mul, Matrix.one_mul]

open scoped Matrix.Norms.Operator in
/-- Explicit `3 × 3` specialization of exponential-compound duality (`n = 3, k = 2`):
`((exp A)^{(2)})ᵀ = exp(tr A) • (Uᵀ exp(-A) U)`. -/
theorem example_multCompound_exp_3_2 {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin 3) (Fin 3) 𝕜) :
    let U : Matrix (Fin 3) (Fin 3) 𝕜 := dualityMatrix 2 3 𝕜
    (multCompound 2 (NormedSpace.exp A))ᵀ =
      NormedSpace.exp A.trace • (Uᵀ * NormedSpace.exp (-A) * U) := by
  intro U
  let M : Matrix (Fin 3) (Fin 3) 𝕜 :=
    castChooseSymm (by omega : 2 ≤ 3) (multCompound (3 - 2) (NormedSpace.exp (-A)))
  have hcast : M = NormedSpace.exp (-A) := by
    change castChooseSymm (by omega : 2 ≤ 3) (multCompound 1 (NormedSpace.exp (-A))) = _
    rw [castChooseSymm_def]
    exact reindex_multCompound_one (NormedSpace.exp (-A))
  rw [← hcast]
  exact multCompound_exp_transpose_eq_duality_conj (by omega : 2 ≤ 3) A

/-! ### Duality between logarithmic norms of additive compounds -/

private lemma lpLogNorm_reindex_finCongr {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (B : Matrix (Fin m₁) (Fin m₁) ℝ) :
    Matrix.lpLogNorm p (Matrix.reindex (finCongr h) (finCongr h) B) = Matrix.lpLogNorm p B := by
  subst h
  simp

/-- Invariance of `Matrix.lpLogNorm` under `castChooseSymm`. -/
theorem lpLogNorm_castChooseSymm {k n : ℕ} (hk : k ≤ n) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (B : Matrix (Fin (n.choose (n - k))) (Fin (n.choose (n - k))) ℝ) :
    Matrix.lpLogNorm p (castChooseSymm hk B) = Matrix.lpLogNorm p B := by
  rw [castChooseSymm_def]
  exact lpLogNorm_reindex_finCongr (Nat.choose_symm hk) p B

/-- Duality between arbitrary induced logarithmic norms of additive compounds:
`μ(A^{[k]}) = tr(A) + μ_{Uᵀ}(-(A^{[n - k]})ᵀ)`. -/
theorem inducedLogNorm_addCompound_eq_trace_add_scaled {k n : ℕ} (hk : k ≤ n)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (Fin (n.choose k) → ℝ) ≃L[ℝ] E) (A : Matrix (Fin n) (Fin n) ℝ) :
    inducedLogNorm e (addCompound k A) =
      A.trace +
        scaledLogNorm (inducedLogNorm e) (dualityMatrix k n ℝ)ᵀ
          (-(castChooseSymm hk (addCompound (n - k) A))ᵀ) := by
  have : Nonempty (Fin (n.choose k)) := Fin.pos_iff_nonempty.mp (Nat.choose_pos hk)
  have hUinv : ((dualityMatrix k n ℝ)ᵀ)⁻¹ = dualityMatrix k n ℝ := by
    rw [(isSignedPermMatrix_dualityMatrix_transpose k n).inv_eq_transpose,
      Matrix.transpose_transpose]
  have hA : addCompound k A =
      A.trace • 1 +
        (dualityMatrix k n ℝ)ᵀ * (-(castChooseSymm hk (addCompound (n - k) A))ᵀ) *
          ((dualityMatrix k n ℝ)ᵀ)⁻¹ := by
    rw [hUinv, addCompound_eq_trace_smul_one_sub_duality_conj hk A, Matrix.mul_neg,
      Matrix.neg_mul, sub_eq_add_neg]
  rw [hA, inducedLogNorm_smul_one_add, scaledLogNorm_def]

/-- Scaled `ℓ^p` logarithmic-norm duality for additive compounds:
`μ_p(A^{[k]}) = tr(A) + μ_{p, Uᵀ}(-(A^{[n - k]})ᵀ)`. -/
theorem lpLogNorm_addCompound_eq_trace_add_scaled {k n : ℕ} (hk : k ≤ n)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.lpLogNorm p (addCompound k A) =
      A.trace +
        scaledLpLogNorm p (dualityMatrix k n ℝ)ᵀ
          (-(castChooseSymm hk (addCompound (n - k) A))ᵀ) := by
  let e : (Fin (n.choose k) → ℝ) ≃L[ℝ] WithLp p (Fin (n.choose k) → ℝ) :=
    (WithLp.linearEquiv p ℝ (Fin (n.choose k) → ℝ)).symm.toContinuousLinearEquiv
  have h := inducedLogNorm_addCompound_eq_trace_add_scaled hk e A
  rw [inducedLogNorm_withLp p, scaledLogNorm_def, inducedLogNorm_withLp p,
    ← scaledLpLogNorm_def] at h
  exact h

/-- Hölder-conjugate `ℓ^p` logarithmic-norm duality for additive compounds:
`μ_p(A^{[k]}) = tr(A) + μ_q(-A^{[n - k]})` whenever `p⁻¹ + q⁻¹ = 1`. -/
theorem lpLogNorm_addCompound_eq_trace_add_conj {k n : ℕ} (hk : k ≤ n)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate q)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.lpLogNorm p (addCompound k A) =
      A.trace + Matrix.lpLogNorm q (-addCompound (n - k) A) := by
  rw [lpLogNorm_addCompound_eq_trace_add_scaled hk p A,
    scaledLpLogNorm_dualityMatrix_transpose p k n, lpLogNorm_eq_transpose hpq,
    Matrix.transpose_neg, Matrix.transpose_transpose, ← castChooseSymm_neg,
    lpLogNorm_castChooseSymm hk q]

/-- Conjugate-exponent `ℓ^p` logarithmic-norm duality for additive compounds using `conjExp p`:
`μ_p(A^{[k]}) = tr(A) + μ_{conjExp p}(-A^{[n - k]})`. -/
theorem lpLogNorm_addCompound_eq_trace_add_conjExp {k n : ℕ} (hk : k ≤ n)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix (Fin n) (Fin n) ℝ) :
    let _ : Fact (1 ≤ conjExp p) := ⟨one_le_conjExp Fact.out⟩
    Matrix.lpLogNorm p (addCompound k A) =
      A.trace + Matrix.lpLogNorm (conjExp p) (-addCompound (n - k) A) := by
  have : Fact (1 ≤ conjExp p) := ⟨one_le_conjExp Fact.out⟩
  exact lpLogNorm_addCompound_eq_trace_add_conj hk (holderConjugate_conjExp Fact.out) A

/-- Half-order duality for an arbitrary induced logarithmic norm on `ℝ^{(2m) × (2m)}`:
`μ(A^{[m]}) = tr(A) + μ_{Uᵀ}(-(A^{[m]})ᵀ)`. -/
theorem inducedLogNorm_addCompound_half {m : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : (Fin ((2 * m).choose m) → ℝ) ≃L[ℝ] E) (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    inducedLogNorm e (addCompound m A) =
      A.trace +
        scaledLogNorm (inducedLogNorm e) (dualityMatrix m (2 * m) ℝ)ᵀ (-(addCompound m A)ᵀ) := by
  have hm : m ≤ 2 * m := by omega
  have hcast : castChooseSymm hm (addCompound (2 * m - m) A) = addCompound m A := by
    rw [castChooseSymm_def]
    exact addCompound_congr_order (by omega : 2 * m - m = m) A
  simpa [hcast] using inducedLogNorm_addCompound_eq_trace_add_scaled hm e A

/-- Half-order `ℓ^p` logarithmic-norm duality on `ℝ^{(2m) × (2m)}`:
`μ_p(A^{[m]}) = tr(A) + μ_q(-A^{[m]})` for Hölder conjugate exponents `p, q`. -/
theorem lpLogNorm_addCompound_half {m : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    Matrix.lpLogNorm p (addCompound m A) = A.trace + Matrix.lpLogNorm q (-addCompound m A) := by
  have hm : m ≤ 2 * m := by omega
  have hcast : castChooseSymm hm (addCompound (2 * m - m) A) = addCompound m A := by
    rw [castChooseSymm_def]
    exact addCompound_congr_order (by omega : 2 * m - m = m) A
  have h := lpLogNorm_addCompound_eq_trace_add_conj hm hpq A
  rw [← lpLogNorm_castChooseSymm hm q, castChooseSymm_neg, hcast] at h
  exact h

/-- Half-order Euclidean (`ℓ^2`) logarithmic-norm duality on `ℝ^{(2m) × (2m)}`:
`μ_2(A^{[m]}) = tr(A) + μ_2(-A^{[m]})`. -/
theorem lpLogNorm_two_addCompound_half {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) :
    Matrix.lpLogNorm 2 (addCompound m A) = A.trace + Matrix.lpLogNorm 2 (-addCompound m A) :=
  lpLogNorm_addCompound_half holderConjugate_two_two A

/-! ### Antitone diagonal example for half-order Euclidean logarithmic-norm duality -/

/-- The Euclidean (`ℓ^2`) logarithmic norm of a real diagonal matrix equals its maximum entry. -/
theorem lpLogNorm_two_diagonal {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    (d : m → ℝ) :
    Matrix.lpLogNorm 2 (Matrix.diagonal d) = Finset.univ.sup' Finset.univ_nonempty d := by
  refine le_antisymm ?_ ?_
  · rw [lpLogNorm_two_le_iff]
    intro v
    have hdot : v ⬝ᵥ (Matrix.diagonal d *ᵥ v) = ∑ i : m, d i * (v i * v i) := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hdot, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (Finset.le_sup' d (Finset.mem_univ i)) (mul_self_nonneg (v i))
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have hle := (lpLogNorm_two_le_iff (Matrix.diagonal d) _).mp le_rfl (Pi.single i (1 : ℝ))
    have hlhs : Pi.single i (1 : ℝ) ⬝ᵥ (Matrix.diagonal d *ᵥ Pi.single i (1 : ℝ)) = d i := by
      rw [dotProduct, Finset.sum_eq_single i]
      · simp [Matrix.mulVec_diagonal]
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · intro h
        exact absurd (Finset.mem_univ i) h
    have hrhs : Pi.single i (1 : ℝ) ⬝ᵥ Pi.single i (1 : ℝ) = 1 := by
      rw [dotProduct, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · intro h
        exact absurd (Finset.mem_univ i) h
    rwa [hlhs, hrhs, mul_one] at hle

private lemma orderEmb_val_ge_aux {k n : ℕ} (α : Fin k ↪o Fin n) (r : Fin k) :
    r.val ≤ (α r).val := by
  rcases r with ⟨m, hm⟩
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hlt : (⟨m, by omega⟩ : Fin k) < ⟨m + 1, hm⟩ := by simp
    have hstep : (α ⟨m, by omega⟩).val < (α ⟨m + 1, hm⟩).val := α.strictMono hlt
    have hprev : m ≤ (α ⟨m, by omega⟩).val := ih (by omega)
    dsimp only
    omega

private lemma orderEmb_val_le_sub_add {k n : ℕ} (hk : k ≤ n) (α : Fin k ↪o Fin n) (r : Fin k) :
    (α r).val ≤ n - k + r.val := by
  let β : Fin k ↪o Fin n :=
    OrderEmbedding.ofStrictMono (fun s : Fin k ↦ (α s.rev).rev) fun s₁ s₂ hs ↦
      Fin.rev_lt_rev.mpr (α.strictMono (Fin.rev_lt_rev.mpr hs))
  have hge := orderEmb_val_ge_aux β r.rev
  have hβ : (β r.rev).val = (α r).rev.val := by
    change ((α r.rev.rev).rev).val = (α r).rev.val
    rw [Fin.rev_rev]
  rw [hβ, Fin.val_rev, Fin.val_rev] at hge
  have hr := r.isLt
  have hα := (α r).isLt
  omega

/-- Half-order Euclidean logarithmic-norm duality on an antitone diagonal matrix
`A = diag(λ₁, …, λ_{2l})` (`λ₁ ≥ … ≥ λ_{2l}`):
`tr(A) = ∑ i, λ i`, `μ_2(A^{[l]}) = ∑_{i < l} λ_i`, `μ_2(-A^{[l]}) = -∑_{i < l} λ_{l + i}`,
verifying `μ_2(A^{[l]}) = tr(A) + μ_2(-A^{[l]})`. -/
theorem example_lpLogNorm_two_addCompound_half_diagonal {l : ℕ}
    (lam : Fin (2 * l) → ℝ) (hlam : Antitone lam) :
    let A : Matrix (Fin (2 * l)) (Fin (2 * l)) ℝ := Matrix.diagonal lam
    A.trace = ∑ i : Fin (2 * l), lam i ∧
    Matrix.lpLogNorm 2 (addCompound l A) =
      ∑ i : Fin l, lam (Fin.castLE (by omega) i) ∧
    Matrix.lpLogNorm 2 (-addCompound l A) =
      -(∑ i : Fin l, lam ⟨l + i.val, by omega⟩) ∧
    Matrix.lpLogNorm 2 (addCompound l A) =
      A.trace + Matrix.lpLogNorm 2 (-addCompound l A) := by
  intro A
  have hne : Nonempty (Fin ((2 * l).choose l)) :=
    Fin.pos_iff_nonempty.mp (Nat.choose_pos (by omega : l ≤ 2 * l))
  have htr : A.trace = ∑ i : Fin (2 * l), lam i := Matrix.trace_diagonal lam
  have hpos : Matrix.lpLogNorm 2 (addCompound l A) =
      ∑ i : Fin l, lam (Fin.castLE (by omega) i) := by
    rw [show A = Matrix.diagonal lam from rfl, addCompound_diagonal, lpLogNorm_two_diagonal]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun i _ ↦ Finset.sum_le_sum fun r _ ↦ ?_
      exact hlam (show Fin.castLE (by omega) r ≤ lexEmbEquiv l (2 * l) i r from
        orderEmb_val_ge_aux (lexEmbEquiv l (2 * l) i) r)
    · let α₀ : Fin l ↪o Fin (2 * l) := Fin.castLEOrderEmb (by omega)
      let i₀ : Fin ((2 * l).choose l) := (lexEmbEquiv l (2 * l)).symm α₀
      have hle := Finset.le_sup'
        (f := fun i : Fin ((2 * l).choose l) ↦ ∑ r : Fin l, lam (lexEmbEquiv l (2 * l) i r))
        (Finset.mem_univ i₀)
      have heq : (∑ r : Fin l, lam (lexEmbEquiv l (2 * l) i₀ r)) =
          ∑ r : Fin l, lam (Fin.castLE (by omega) r) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [i₀, α₀]
      rwa [heq] at hle
  have hneg : Matrix.lpLogNorm 2 (-addCompound l A) =
      -(∑ i : Fin l, lam ⟨l + i.val, by omega⟩) := by
    have hdiag_neg : -addCompound l A =
        Matrix.diagonal (fun i : Fin ((2 * l).choose l) ↦
          -(∑ r : Fin l, lam (lexEmbEquiv l (2 * l) i r))) := by
      rw [show A = Matrix.diagonal lam from rfl, addCompound_diagonal, ← Matrix.diagonal_neg]
    rw [hdiag_neg, lpLogNorm_two_diagonal]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun i _ ↦ neg_le_neg (Finset.sum_le_sum fun r _ ↦ ?_)
      have hle : lexEmbEquiv l (2 * l) i r ≤ (⟨l + r.val, by omega⟩ : Fin (2 * l)) := by
        have h := orderEmb_val_le_sub_add (by omega : l ≤ 2 * l) (lexEmbEquiv l (2 * l) i) r
        change (lexEmbEquiv l (2 * l) i r).val ≤ l + r.val
        omega
      exact hlam hle
    · let α₁ : Fin l ↪o Fin (2 * l) :=
        OrderEmbedding.ofStrictMono (fun r : Fin l ↦ (⟨l + r.val, by omega⟩ : Fin (2 * l)))
          (fun a b hab ↦ by change l + a.val < l + b.val; exact Nat.add_lt_add_left hab l)
      let i₁ : Fin ((2 * l).choose l) := (lexEmbEquiv l (2 * l)).symm α₁
      have hle := Finset.le_sup'
        (f := fun i : Fin ((2 * l).choose l) ↦
          -(∑ r : Fin l, lam (lexEmbEquiv l (2 * l) i r)))
        (Finset.mem_univ i₁)
      have heq : -(∑ r : Fin l, lam (lexEmbEquiv l (2 * l) i₁ r)) =
          -(∑ r : Fin l, lam ⟨l + r.val, by omega⟩) := by
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have happly : lexEmbEquiv l (2 * l) i₁ r = ⟨l + r.val, by omega⟩ := by
          dsimp only [i₁]
          rw [Equiv.apply_symm_apply]
          rfl
        rw [happly]
      rwa [heq] at hle
  exact ⟨htr, hpos, hneg, lpLogNorm_two_addCompound_half A⟩

end Papers.arxiv_2209_01046
