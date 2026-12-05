module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amartya Goswami, "Multidimensional population modeling with transition structures",
arXiv:2209.12514 (2022), https://arxiv.org/abs/2209.12514, Applicationes Mathematicae 49(2)
(2022) 165-174. Original paper copyright (c) 2022 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import PaperLib.LinearAlgebra.Matrix.KolmogorovNormalForm

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Source Statement Discrepancies and Explicit Counterexamples (`arXiv:2209.12514`)

Compiling counterexamples on genuine Metzler and Kolmogorov matrices falsifying three
overstated statements in the compiled text of Amartya Goswami, *Multidimensional population
modeling with transition structures* (`main.tex`,
`arXiv:2209.12514`):

1. **Corollary `\ref{abc}`(i) (`main.tex`, lines 149–163)**: without assuming irreducibility, a
   Metzler matrix (even a `2 × 2` Kolmogorov matrix) need not admit a strictly positive right
   eigenvector for `s(A)`.
2. **Normal-form conditions (`main.tex`, lines 247–262, equations `\ref{nor}` and `\ref{Nor}`)**:
   a `2 × 2` block-diagonal Kolmogorov matrix (`0₂`) has zero transient blocks (`numTransient = 0`)
   and its lower-right block `[0]` does not have spectrum in `{Re λ < 0}`; in `(\ref{nor})`
   (`main.tex`, line 254), the intermediate two-block decomposition `[C' A; 0 T]` need not have
   both `C'` and `T` irreducible on the first step, as clarified in line 255 before passing to
   the Frobenius normal form `(\ref{Nor})`; moreover, a `3 × 3` reducible (and block-diagonal)
   Kolmogorov matrix can have a closed block receiving no transitions from any transient block,
   falsifying the row-nonvanishing claim in `\ref{Nor}` unless block-diagonal matrices are
   excluded.
3. **Theorem `\ref{800}` (`main.tex`, lines 269–281)**: when a reducible Kolmogorov matrix has
   `m ≥ 2` closed blocks `C_{n_i}`, a general nonnegative right Perron vector `k ≥ 0` (`C *ᵥ k = 0`)
   can vanish on some closed blocks while still vanishing on all transient blocks `T_{j,j}`.

## Main declarations

* `Papers.arxiv_2209_12514.erratum_corollary_abc_pos_eigenvector_counterexample`
* `Papers.arxiv_2209_12514.erratum_normal_form_block_diag_counterexample`
* `Papers.arxiv_2209_12514.erratum_normal_form_row_zero_counterexample`
* `Papers.arxiv_2209_12514.erratum_theorem_800_all_closed_nonzero_counterexample`

## Source correspondence

* Corollary `\ref{abc}` (`main.tex`, lines 149–163):
  `erratum_corollary_abc_pos_eigenvector_counterexample`.
* Equations `\ref{nor}`–`\ref{Nor}` (`main.tex`, lines 247–262):
  `erratum_normal_form_block_diag_counterexample`,
  `erratum_normal_form_row_zero_counterexample`.
* Theorem `\ref{800}` (`main.tex`, lines 269–281):
  `erratum_theorem_800_all_closed_nonzero_counterexample`.

## Formalization notes

See `Papers/arxiv_2209_12514/README.md` (`## Formalization Notes`)
for full mathematical explanations and repaired statements.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2209_12514

/-! ### 1. Corollary `\ref{abc}`(i) without irreducibility (`main.tex`, lines 149–160) -/

/-- **Counterexample to strict positivity of spectral-bound eigenvectors without irreducibility**:
the `2 × 2` matrix `C = !![0, 1; 0, -1]` is both Metzler (`C.IsMetzler`) and a conservative
Kolmogorov transition matrix (`C.IsKolmogorov`) with `C.spectralBound = 0`, yet admits **no**
strictly positive right eigenvector `v > 0` for `C.spectralBound`. -/
theorem erratum_corollary_abc_pos_eigenvector_counterexample :
    ∃ C : Matrix (Fin 2) (Fin 2) ℝ,
      C.IsMetzler ∧ C.IsKolmogorov ∧ C.spectralBound = 0 ∧
        ¬ ∃ v : Fin 2 → ℝ, (∀ i, 0 < v i) ∧ C *ᵥ v = C.spectralBound • v := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => 1
    | 1, 1 => -1
    | _, _ => 0
  have hMetz : C.IsMetzler := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [C]
  have hCol : ∀ j : Fin 2, ∑ i : Fin 2, C i j = 0 := fun j ↦ by
    fin_cases j <;> simp [Fin.sum_univ_two, C]
  have hKol : C.IsKolmogorov := ⟨hMetz, hCol⟩
  have hsb : C.spectralBound = 0 := hKol.spectralBound_eq_zero
  refine ⟨C, hMetz, hKol, hsb, ?_⟩
  rintro ⟨v, hvpos, hCv⟩
  rw [hsb, zero_smul] at hCv
  have h1 : (C *ᵥ v) 1 = 0 := congrFun hCv 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, C] at h1
  norm_num at h1
  exact (hvpos 1).ne' h1

/-! ### 2. Normal-form block-diagonal and row-nonvanishing claims (`main.tex`, lines 247–262) -/

/-- **Counterexample to negative-real-part transient spectrum for block-diagonal matrices**: the
`2 × 2` zero matrix `0₂` is a reducible Kolmogorov matrix, yet every normal form has
`numTransient = 0`, and for any `2 × 2` upper-triangular block decomposition `fromBlocks C' A 0 T`
(`e : Fin 1 ⊕ Fin 1 ≃ Fin 2`), `T` has eigenvalue `0` rather than `Re λ < 0`. -/
theorem erratum_normal_form_block_diag_counterexample :
    ∃ C : Matrix (Fin 2) (Fin 2) ℝ,
      C.IsKolmogorov ∧ C.IsBlockReducible ∧ C.IsBlockDiagonal ∧
        (∀ nf : C.KolmogorovNormalForm, nf.numTransient = 0) ∧
        ∀ (e : Fin 1 ⊕ Fin 1 ≃ Fin 2) (C' T : Matrix (Fin 1) (Fin 1) ℝ)
          (A : Matrix (Fin 1) (Fin 1) ℝ),
          C.submatrix e e = Matrix.fromBlocks C' A 0 T →
            (0 : ℂ) ∈ spectrum ℂ (T.map Complex.ofReal) := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := 0
  have hKol : C.IsKolmogorov := ⟨Matrix.isMetzler_zero, fun j ↦ by simp [C]⟩
  have hBD : C.IsBlockDiagonal := by
    refine ⟨{0}, Finset.singleton_nonempty 0, ?_, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
    intro huniv
    have h1 : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := huniv ▸ Finset.mem_univ 1
    simp at h1
  have hnt : ∀ nf : C.KolmogorovNormalForm, nf.numTransient = 0 := fun nf ↦ by
    by_contra hne
    have hpos : 0 < nf.numTransient := Nat.pos_of_ne_zero hne
    obtain ⟨y, hy, _⟩ := nf.isTransient_transientSet ⟨0, hpos⟩
    apply hy
    intro i hi k hk
    rfl
  refine ⟨C, hKol, hBD.isBlockReducible, hBD, hnt, fun e C' T A hblocks ↦ ?_⟩
  have hT0 : T = 0 := by
    ext i j
    have hij := congr_fun₂ hblocks (Sum.inr i) (Sum.inr j)
    simpa [C] using hij.symm
  rw [hT0, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  refine ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
  ext i
  simp [Matrix.mulVec, dotProduct]

/-- **Counterexample to unconditional closed-row nonvanishing in normal form**: the `3 × 3`
reducible Kolmogorov matrix `C = !![0, 0, 1; 0, 0, 0; 0, 0, -1]` has two closed blocks (`{0}` and
`{1}`) and one transient block (`{2}`), so every normal form `nf : C.KolmogorovNormalForm` has
`0 < nf.numTransient`, yet the closed block `{1}` receives zero incoming entries from every
transient block. Thus `C` fails row-nonvanishing precisely because `C.IsBlockDiagonal` holds
(witnessed by `s = {1}`, whose row and column are all zero so `{1}` decouples completely from
`{0, 2}`). -/
theorem erratum_normal_form_row_zero_counterexample :
    ∃ C : Matrix (Fin 3) (Fin 3) ℝ,
      C.IsKolmogorov ∧ C.IsBlockReducible ∧ C.IsBlockDiagonal ∧
        Matrix.IsClosedState C 0 ∧ Matrix.IsClosedState C 1 ∧ Matrix.IsTransientState C 2 ∧
        ∀ nf : C.KolmogorovNormalForm, 0 < nf.numTransient ∧ ∃ a : Fin nf.numClosed,
          ∀ (b : Fin nf.numTransient) (i : Fin 3) (j : Fin 3),
            i ∈ nf.closedSet a → j ∈ nf.transientSet b → C i j = 0 := by
  let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 2 => 1
    | 2, 2 => -1
    | _, _ => 0
  have hMetz : C.IsMetzler := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [C]
  have hCol : ∀ j : Fin 3, ∑ i : Fin 3, C i j = 0 := fun j ↦ by
    fin_cases j <;> simp [Fin.sum_univ_three, C]
  have hKol : C.IsKolmogorov := ⟨hMetz, hCol⟩
  have hBD : C.IsBlockDiagonal := by
    refine ⟨{1}, Finset.singleton_nonempty 1, ?_, fun i _ j hj ↦ ?_, fun i hi j _ ↦ ?_⟩
    · intro huniv
      have h0 : (0 : Fin 3) ∈ ({1} : Finset (Fin 3)) := huniv ▸ Finset.mem_univ 0
      simp at h0
    · rw [Finset.mem_singleton] at hj
      subst hj
      fin_cases i <;> rfl
    · rw [Finset.mem_singleton] at hi
      subst hi
      fin_cases j <;> rfl
  have hRed : C.IsBlockReducible := hBD.isBlockReducible
  have hreach0 : ∀ z : Fin 3, Matrix.TransitionReaches C 0 z → z = 0 := by
    intro z hz
    induction hz with
    | refl => rfl
    | @tail b a _ hba ih =>
      subst ih
      fin_cases a
      · exact absurd rfl hba.1
      · norm_num [C] at hba
      · norm_num [C] at hba
  have hreach1 : ∀ z : Fin 3, Matrix.TransitionReaches C 1 z → z = 1 := by
    intro z hz
    induction hz with
    | refl => rfl
    | @tail b a _ hba ih =>
      subst ih
      fin_cases a
      · norm_num [C] at hba
      · exact absurd rfl hba.1
      · norm_num [C] at hba
  have hcl0 : Matrix.IsClosedState C 0 := by
    rw [hMetz.isClosedState_iff_forall_reaches]
    intro i h0i
    rw [hreach0 i h0i]
  have hcl1 : Matrix.IsClosedState C 1 := by
    rw [hMetz.isClosedState_iff_forall_reaches]
    intro i h1i
    rw [hreach1 i h1i]
  have htr2 : Matrix.IsTransientState C 2 := by
    rw [Matrix.isTransientState_def, hMetz.isClosedState_iff_forall_reaches]
    push Not
    exact ⟨0, Matrix.TransitionReaches.single (by decide) (by norm_num [C]),
      fun h02 ↦ absurd (hreach0 2 h02) (by decide)⟩
  refine ⟨C, hKol, hRed, hBD, hcl0, hcl1, htr2, fun nf ↦ ?_⟩
  obtain ⟨b₂, _⟩ := (nf.mem_transientSet_iff 2).mpr htr2
  obtain ⟨a, ha⟩ := (nf.mem_closedSet_iff 1).mpr hcl1
  refine ⟨lt_of_le_of_lt (Nat.zero_le _) b₂.isLt, a, fun b i j hi _ ↦ ?_⟩
  have hi1 : i = 1 := by
    obtain ⟨x, _, heq⟩ := nf.isClosed_closedSet a
    have ha' : (1 : Fin 3) ∈ Matrix.transitionClass C x := heq ▸ ha
    have hi' : i ∈ Matrix.transitionClass C x := heq ▸ hi
    have h1i : Matrix.TransitionReaches C 1 i :=
      ((Matrix.mem_transitionClass_iff C x 1).mp ha').2.trans
        ((Matrix.mem_transitionClass_iff C x i).mp hi').1
    exact hreach1 i h1i
  subst hi1
  fin_cases j <;> rfl

/-! ### 3. Theorem `\ref{800}` when `m ≥ 2` closed blocks (`main.tex`, lines 269–281) -/

/-- **Counterexample to universal closed-block positivity when `numClosed ≥ 2`**: the `3 × 3`
reducible non-block-diagonal Kolmogorov matrix `C = !![0, 0, 1; 0, 0, 1; 0, 0, -2]` has two closed
blocks (`{0}`, `{1}`) and one transient block (`{2}`). The vector `k = ![1, 0, 0]` is a nonnegative,
nonzero, normalized right Perron vector (`C *ᵥ k = 0`, `∑ i, k i = 1`), yet `k 1 = 0` on the second
closed state `1`. -/
theorem erratum_theorem_800_all_closed_nonzero_counterexample :
    ∃ C : Matrix (Fin 3) (Fin 3) ℝ,
      C.IsKolmogorov ∧ C.IsBlockReducible ∧ ¬ C.IsBlockDiagonal ∧
        Matrix.IsClosedState C 0 ∧ Matrix.IsClosedState C 1 ∧ Matrix.IsTransientState C 2 ∧
        ∃ k : Fin 3 → ℝ, (∀ i, 0 ≤ k i) ∧ k ≠ 0 ∧ ∑ i, k i = 1 ∧ C *ᵥ k = 0 ∧
          Matrix.IsClosedState C 1 ∧ k 1 = 0 := by
  let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 2 => 1
    | 1, 2 => 1
    | 2, 2 => -2
    | _, _ => 0
  have hMetz : C.IsMetzler := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [C]
  have hCol : ∀ j : Fin 3, ∑ i : Fin 3, C i j = 0 := fun j ↦ by
    fin_cases j <;> simp [Fin.sum_univ_three, C]
    norm_num
  have hKol : C.IsKolmogorov := ⟨hMetz, hCol⟩
  have hRed : C.IsBlockReducible := by
    refine ⟨{0}, Finset.singleton_nonempty 0, ?_, fun i hi j hj ↦ ?_⟩
    · intro huniv
      have h1 : (1 : Fin 3) ∈ ({0} : Finset (Fin 3)) := huniv ▸ Finset.mem_univ 1
      simp at h1
    · rw [Finset.mem_singleton] at hj
      subst hj
      fin_cases i
      · simp at hi
      · rfl
      · rfl
  have hNBD : ¬ C.IsBlockDiagonal := by
    rintro ⟨s, ⟨x, hx⟩, hs_ne, h21, h12⟩
    have ⟨y, hy⟩ : ∃ y : Fin 3, y ∉ s := by
      by_contra hall; push Not at hall; exact hs_ne (Finset.eq_univ_iff_forall.mpr hall)
    by_cases h2 : (2 : Fin 3) ∈ s
    · have hy0 := h21 y hy 2 h2
      fin_cases y
      · norm_num [C] at hy0
      · norm_num [C] at hy0
      · exact hy h2
    · have hx0 := h12 x hx 2 h2
      fin_cases x
      · norm_num [C] at hx0
      · norm_num [C] at hx0
      · exact h2 hx
  have hreach0 : ∀ z : Fin 3, Matrix.TransitionReaches C 0 z → z = 0 := by
    intro z hz
    induction hz with
    | refl => rfl
    | @tail b a _ hba ih =>
      subst ih
      fin_cases a
      · exact absurd rfl hba.1
      · norm_num [C] at hba
      · norm_num [C] at hba
  have hreach1 : ∀ z : Fin 3, Matrix.TransitionReaches C 1 z → z = 1 := by
    intro z hz
    induction hz with
    | refl => rfl
    | @tail b a _ hba ih =>
      subst ih
      fin_cases a
      · norm_num [C] at hba
      · exact absurd rfl hba.1
      · norm_num [C] at hba
  have hcl0 : Matrix.IsClosedState C 0 := by
    rw [hMetz.isClosedState_iff_forall_reaches]
    intro i h0i
    rw [hreach0 i h0i]
  have hcl1 : Matrix.IsClosedState C 1 := by
    rw [hMetz.isClosedState_iff_forall_reaches]
    intro i h1i
    rw [hreach1 i h1i]
  have htr2 : Matrix.IsTransientState C 2 := by
    rw [Matrix.isTransientState_def, hMetz.isClosedState_iff_forall_reaches]
    push Not
    exact ⟨0, Matrix.TransitionReaches.single (by decide) (by norm_num [C]),
      fun h02 ↦ absurd (hreach0 2 h02) (by decide)⟩
  let k : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hk_nn : ∀ i, 0 ≤ k i := fun i ↦ by fin_cases i <;> simp [k]
  have hk_ne : k ≠ 0 := by
    intro h
    have h0 := congrFun h (0 : Fin 3)
    simp [k] at h0
  have hk_sum : ∑ i, k i = 1 := by simp [k]
  have hCk : C *ᵥ k = 0 := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, C, k]
  exact ⟨C, hKol, hRed, hNBD, hcl0, hcl1, htr2, k, hk_nn, hk_ne, hk_sum, hCk, hcl1, by simp [k]⟩

end Papers.arxiv_2209_12514
