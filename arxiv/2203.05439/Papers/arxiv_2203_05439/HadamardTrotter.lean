module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dibyendu Roy, Divij Mishra, Tomaž Prosen,
   "Spectral form factor in a minimal bosonic model of many-body quantum chaos",
   arXiv:2203.05439 (v1), https://arxiv.org/abs/2203.05439, DOI:
   https://doi.org/10.1103/PhysRevE.106.024208. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05439.KickedBosonModel
public import Mathlib.LinearAlgebra.Matrix.Hadamard

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Hadamard Product and Trotter Expansion of the Bosonic Markov Matrix

This module formalizes the element-wise Hadamard product $(A \bullet B)_{\underline{m},
\underline{n}} = \langle \underline{m} | A | \underline{n} \rangle \langle \underline{m} | B |
\underline{n} \rangle$ on bosonic Fock space, the second-order Trotter expansion
$\mathcal{M} = e^{-i\hat{H}_1} \bullet e^{i\hat{H}_1} = \mathbf{1} + \hat{H}_1 \bullet \hat{H}_1
- \hat{H}_1^2 \bullet \mathbf{1} + \mathcal{O}(\hat{H}_1^4)$, the vanishing of hopping-pairing
cross terms, the explicit Hadamard squares $\hat{H}_J \bullet \hat{H}_J$ and $\hat{H}_\Delta
\bullet \hat{H}_\Delta$, the diagonal projections $\hat{H}_J^2 \bullet \mathbf{1}$ and
$\hat{H}_\Delta^2 \bullet \mathbf{1}$, and the resulting effective generating Hamiltonian for
$\mathcal{M}$ in the small-$J, \Delta$ Trotter regime.

## Main declarations

* `fockHadamard`, `fockMatrixElem_fockHadamard`, `restrictToIndex_fockHadamard`: Fock-basis
  Hadamard product and compatibility with finite-sector matrix restrictions.
* `markovMatrix_exp_eq_hadamard`, `hadamard_trotter_cubic_truncation`: exact Hadamard identity
  $\mathcal{M}(e^{-iH}) = e^{-iH} \odot e^{iH}$ and third-order algebraic Trotter expansion.
* `fockHadamard_HJOp_HDeltaOp`, `fockHadamard_H₁Op_self`: vanishing of cross-terms
  $\hat{H}_J \bullet \hat{H}_\Delta = 0$.
* `fockHadamard_HJOp_self`, `fockHadamard_HDeltaOp_self`: explicit operator forms of
  $\hat{H}_J \bullet \hat{H}_J$ and $\hat{H}_\Delta \bullet \hat{H}_\Delta$.
* `fockHadamard_HJOp_sq_one`, `fockHadamard_HDeltaOp_sq_one`, `fockHadamard_H₁Op_sq_one`:
  diagonal projections $\hat{H}_J^2 \bullet \mathbf{1}$ and $\hat{H}_\Delta^2 \bullet \mathbf{1}$.
* `trotterMarkovOp`, `trotterMarkovOp_eq_hadamard_expansion`: effective generating operator of
  $\mathcal{M}$ in the Trotter regime.

## Source correspondence

`ChaosJClat9.tex` (`arXiv:2203.05439v1`, lines 177–213):
Eqs. (10)–(17).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_05439

open Matrix
open scoped BigOperators Matrix

/-! ### Hadamard product on Fock-space endomorphisms -/

/-- Element-wise Hadamard product $(A \bullet B)_{\underline{m}, \underline{n}} =
\langle \underline{m} | A | \underline{n} \rangle \langle \underline{m} | B | \underline{n} \rangle$
of two `ℂ`-linear endomorphisms on `FockSpace L`. -/
noncomputable def fockHadamard {L : ℕ}
    (A B : Module.End ℂ (FockSpace L)) : Module.End ℂ (FockSpace L) :=
  Finsupp.linearCombination ℂ fun n : FockConfig L ↦
    (A (fockKet n)).zipWith (· * ·) (mul_zero _) (B (fockKet n))

@[simp]
theorem fockMatrixElem_fockHadamard {L : ℕ}
    (A B : Module.End ℂ (FockSpace L)) (m n : FockConfig L) :
    fockMatrixElem (fockHadamard A B) m n = fockMatrixElem A m n * fockMatrixElem B m n := by
  simp [fockHadamard, fockMatrixElem_def, fockKet_def, Finsupp.zipWith_apply]

/-- Two Fock-space endomorphisms coincide if all their Fock-basis matrix elements agree. -/
theorem fockEnd_ext_matrixElem {L : ℕ} {A B : Module.End ℂ (FockSpace L)}
    (h : ∀ m n : FockConfig L, fockMatrixElem A m n = fockMatrixElem B m n) : A = B := by
  apply fockEnd_ext
  intro n
  ext m
  exact h m n

/-- Finite-sector restriction commutes with the Fock-basis Hadamard product. -/
theorem restrictToIndex_fockHadamard {L : ℕ} {ι : Type*} (emb : ι → FockConfig L)
    (A B : Module.End ℂ (FockSpace L)) :
    restrictToIndex emb (fockHadamard A B) =
      (restrictToIndex emb A) ⊙ (restrictToIndex emb B) := by
  ext a b
  simp [restrictToIndex_apply]

section HadamardAlgebra

variable {L : ℕ} (A B C : Module.End ℂ (FockSpace L)) (c : ℂ)

theorem fockHadamard_comm : fockHadamard A B = fockHadamard B A := by
  apply fockEnd_ext_matrixElem
  intro m n
  simp [mul_comm]

theorem fockHadamard_add_left :
    fockHadamard (A + B) C = fockHadamard A C + fockHadamard B C := by
  apply fockEnd_ext_matrixElem
  intro m n
  simp [fockMatrixElem_def, fockHadamard, fockKet_def, LinearMap.add_apply, Finsupp.add_apply,
    Finsupp.zipWith_apply, add_mul]

theorem fockHadamard_add_right :
    fockHadamard A (B + C) = fockHadamard A B + fockHadamard A C := by
  apply fockEnd_ext_matrixElem
  intro m n
  simp [fockMatrixElem_def, fockHadamard, fockKet_def, LinearMap.add_apply, Finsupp.add_apply,
    Finsupp.zipWith_apply, mul_add]

theorem fockHadamard_smul_left :
    fockHadamard (c • A) B = c • fockHadamard A B := by
  apply fockEnd_ext_matrixElem
  intro m n
  simp [fockMatrixElem_def, fockHadamard, fockKet_def, LinearMap.smul_apply, Finsupp.smul_apply,
    Finsupp.zipWith_apply, mul_assoc]

theorem fockHadamard_smul_right :
    fockHadamard A (c • B) = c • fockHadamard A B := by
  apply fockEnd_ext_matrixElem
  intro m n
  simp [fockMatrixElem_def, fockHadamard, fockKet_def, LinearMap.smul_apply, Finsupp.smul_apply,
    Finsupp.zipWith_apply, mul_left_comm]

@[simp]
theorem fockHadamard_zero_left : fockHadamard (0 : Module.End ℂ (FockSpace L)) B = 0 := by
  apply fockEnd_ext_matrixElem
  intro m n
  simp [fockMatrixElem_def, fockHadamard, fockKet_def, Finsupp.zipWith_apply]

@[simp]
theorem fockHadamard_zero_right : fockHadamard A (0 : Module.End ℂ (FockSpace L)) = 0 := by
  apply fockEnd_ext_matrixElem
  intro m n
  simp [fockMatrixElem_def, fockHadamard, fockKet_def, Finsupp.zipWith_apply]

end HadamardAlgebra

/-! ### Finite-sector Hadamard identity and Trotter expansion -/

/-- For a real symmetric matrix $H_0$, the Markov matrix $\mathcal{M}(e^{-iH_0})$ equals the
Hadamard product $e^{-iH_0} \odot e^{iH_0}$. -/
theorem markovMatrix_exp_eq_hadamard {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H₀ : Matrix ι ι ℝ} (hH₀ : H₀.IsSymm) :
    let H : Matrix ι ι ℂ := H₀.map (algebraMap ℝ ℂ)
    markovMatrix (NormedSpace.exp (-Complex.I • H)) =
      (NormedSpace.exp (-Complex.I • H) ⊙ NormedSpace.exp (Complex.I • H)).map Complex.re := by
  intro H
  have hH_symm : Hᵀ = H := by
    ext a b
    simp only [H, Matrix.transpose_apply, Matrix.map_apply]
    exact congrArg (algebraMap ℝ ℂ) (congrFun (congrFun hH₀ a) b)
  have hH_herm : H.IsHermitian := by
    ext a b
    simp only [H, Matrix.conjTranspose_apply, Matrix.map_apply, Complex.coe_algebraMap,
      Complex.star_def, Complex.conj_ofReal]
    exact congrArg (algebraMap ℝ ℂ) (congrFun (congrFun hH₀ a) b)
  have hstar : (NormedSpace.exp (-Complex.I • H))ᴴ = NormedSpace.exp (Complex.I • H) := by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH_herm.eq, star_neg,
      Complex.star_def, Complex.conj_I, neg_neg]
  have htrans : (NormedSpace.exp (Complex.I • H))ᵀ = NormedSpace.exp (Complex.I • H) := by
    rw [← Matrix.exp_transpose, Matrix.transpose_smul, hH_symm]
  ext a b
  have hentry : star (NormedSpace.exp (-Complex.I • H) a b) =
      NormedSpace.exp (Complex.I • H) a b := by
    have h1 := congrFun (congrFun hstar b) a
    have h2 := congrFun (congrFun htrans a) b
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply] at h1 h2
    exact h1.trans h2
  simp only [markovMatrix_apply, Matrix.map_apply, Matrix.hadamard_apply, ← hentry]
  rw [← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj]
  rfl

/-- Algebraic third-order Trotter expansion of $(1 - iH - \frac{1}{2}H^2 + \frac{i}{6}H^3) \odot
(1 + iH - \frac{1}{2}H^2 - \frac{i}{6}H^3)$: all $O(H)$, $O(H^2)$, and $O(H^3)$ terms collapse
to $\mathbf{1} + H \odot H - H^2 \odot \mathbf{1}$, leaving only $O(H^4)$ remainder terms. -/
theorem hadamard_trotter_cubic_truncation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) :
    let Pminus : Matrix ι ι ℂ :=
      1 - Complex.I • H - ((1 / 2 : ℂ) • (H ^ 2)) + ((Complex.I / 6 : ℂ) • (H ^ 3))
    let Pplus : Matrix ι ι ℂ :=
      1 + Complex.I • H - ((1 / 2 : ℂ) • (H ^ 2)) - ((Complex.I / 6 : ℂ) • (H ^ 3))
    Pminus ⊙ Pplus =
      1 + H ⊙ H - (H ^ 2) ⊙ (1 : Matrix ι ι ℂ) +
        ((1 / 4 : ℂ) • ((H ^ 2) ⊙ (H ^ 2))) - ((1 / 3 : ℂ) • (H ⊙ (H ^ 3))) +
          ((1 / 36 : ℂ) • ((H ^ 3) ⊙ (H ^ 3))) := by
  intro Pminus Pplus
  ext a b
  by_cases hab : a = b
  · subst hab
    simp only [Pminus, Pplus, Matrix.hadamard_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    ring_nf
    simp only [Complex.I_sq]
    ring
  · simp only [Pminus, Pplus, Matrix.hadamard_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply_ne hab, smul_eq_mul]
    ring_nf
    simp only [Complex.I_sq]
    ring

/-! ### Support and matrix elements of hopping and pairing operators -/

private lemma finset_sum_fockSpace_apply {L : ℕ} {α : Type*} (s : Finset α)
    (f : α → FockSpace L) (m : FockConfig L) :
    (∑ x ∈ s, f x) m = ∑ x ∈ s, f x m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private lemma fockMatrixElem_sum {L : ℕ} {α : Type*} (s : Finset α)
    (f : α → Module.End ℂ (FockSpace L)) (m n : FockConfig L) :
    fockMatrixElem (∑ x ∈ s, f x) m n = ∑ x ∈ s, fockMatrixElem (f x) m n := by
  simp only [fockMatrixElem_def, LinearMap.sum_apply, finset_sum_fockSpace_apply]

private lemma fockHadamard_sum_of_disjoint {L : ℕ} {α : Type*} (s : Finset α)
    (f : α → Module.End ℂ (FockSpace L))
    (hdisj : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ m n : FockConfig L,
      fockMatrixElem (f a) m n * fockMatrixElem (f b) m n = 0) :
    fockHadamard (∑ a ∈ s, f a) (∑ a ∈ s, f a) = ∑ a ∈ s, fockHadamard (f a) (f a) := by
  classical
  apply fockEnd_ext_matrixElem
  intro m n
  rw [fockMatrixElem_fockHadamard, fockMatrixElem_sum, fockMatrixElem_sum,
    Finset.sum_mul_sum, Finset.sum_comm]
  have hinner : ∀ a ∈ s,
      (∑ b ∈ s, fockMatrixElem (f b) m n * fockMatrixElem (f a) m n) =
        fockMatrixElem (fockHadamard (f a) (f a)) m n := by
    intro a ha
    rw [← Finset.add_sum_erase s _ ha, fockMatrixElem_fockHadamard]
    have hzero : ∑ b ∈ s.erase a, fockMatrixElem (f b) m n * fockMatrixElem (f a) m n = 0 := by
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      exact hdisj b (Finset.mem_of_mem_erase hb) a ha (Finset.ne_of_mem_erase hb) m n
    rw [hzero, add_zero]
  exact Finset.sum_congr rfl hinner

private lemma hop_support {L : ℕ} (i j : Fin L) {m n : FockConfig L}
    (h : fockMatrixElem (createOp L i * annihilOp L j) m n ≠ 0) :
    1 ≤ n j ∧ m = siteAdd (siteSub n j) i ∧ totalNumber m = totalNumber n := by
  simp only [fockMatrixElem_def, mul_apply_eq_comp, annihilOp_fockKet] at h
  by_cases hj : n j = 0
  · simp [hj] at h
  · have h1le : 1 ≤ n j := Nat.one_le_iff_ne_zero.mpr hj
    simp only [hj, ↓reduceIte, map_smul, createOp_fockKet, smul_smul, Finsupp.smul_apply,
      fockKet_apply, smul_eq_mul] at h
    have heq : siteAdd (siteSub n j) i = m := by
      by_contra hne
      simp [hne] at h
    refine ⟨h1le, heq.symm, ?_⟩
    rw [← heq, totalNumber_siteAdd]
    exact totalNumber_siteSub n j h1le

private lemma pairCreate_support {L : ℕ} (i j : Fin L) {m n : FockConfig L}
    (h : fockMatrixElem (createOp L i * createOp L j) m n ≠ 0) :
    m = siteAdd (siteAdd n j) i ∧ totalNumber m = totalNumber n + 2 := by
  simp only [fockMatrixElem_def, mul_apply_eq_comp, createOp_fockKet, map_smul, smul_smul,
    Finsupp.smul_apply, fockKet_apply, smul_eq_mul] at h
  have heq : siteAdd (siteAdd n j) i = m := by
    by_contra hne
    simp [hne] at h
  refine ⟨heq.symm, ?_⟩
  rw [← heq, totalNumber_siteAdd, totalNumber_siteAdd, add_assoc]

private lemma pairAnnihil_support {L : ℕ} (i j : Fin L) {m n : FockConfig L}
    (h : fockMatrixElem (annihilOp L i * annihilOp L j) m n ≠ 0) :
    1 ≤ n j ∧ 1 ≤ siteSub n j i ∧ m = siteSub (siteSub n j) i ∧
      totalNumber m + 2 = totalNumber n := by
  simp only [fockMatrixElem_def, mul_apply_eq_comp, annihilOp_fockKet] at h
  by_cases hj : n j = 0
  · simp [hj] at h
  · have h1j : 1 ≤ n j := Nat.one_le_iff_ne_zero.mpr hj
    simp only [hj, ↓reduceIte, map_smul, annihilOp_fockKet] at h
    by_cases hi : siteSub n j i = 0
    · simp [hi] at h
    · have h1i : 1 ≤ siteSub n j i := Nat.one_le_iff_ne_zero.mpr hi
      simp only [hi, ↓reduceIte, smul_smul, Finsupp.smul_apply, fockKet_apply, smul_eq_mul] at h
      have heq : siteSub (siteSub n j) i = m := by
        by_contra hne
        simp [hne] at h
      refine ⟨h1j, h1i, heq.symm, ?_⟩
      have hs1 := totalNumber_siteSub (siteSub n j) i h1i
      have hs2 := totalNumber_siteSub n j h1j
      rw [← heq]
      omega

private lemma fin_succ_ne_self {L : ℕ} [NeZero L] (hL : 3 ≤ L) (i : Fin L) : i + 1 ≠ i := by
  intro h
  have h10 : (1 : Fin L) = 0 := by simpa using congrArg (fun x : Fin L ↦ x - i) h
  have hv := congrArg Fin.val h10
  simp [Nat.mod_eq_of_lt (by omega : 1 < L)] at hv

private lemma fin_succ_succ_ne_self {L : ℕ} [NeZero L] (hL : 3 ≤ L) (i : Fin L) :
    i + 1 + 1 ≠ i := by
  intro h
  have h20 : (1 : Fin L) + 1 = 0 := by
    have := congrArg (fun x : Fin L ↦ x - i) h
    simpa [add_assoc] using this
  have hv := congrArg Fin.val h20
  simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < L),
    Nat.mod_eq_of_lt (by omega : 2 < L)] at hv

private lemma hop_shift_inj_same {L : ℕ} [NeZero L] (hL : 3 ≤ L) (n : FockConfig L)
    {i k : Fin L} (heq : siteAdd (siteSub n (i + 1)) i = siteAdd (siteSub n (k + 1)) k) :
    i = k := by
  by_contra hik
  have hv := congrFun heq i
  have hi : i ≠ i + 1 := (fin_succ_ne_self hL i).symm
  rw [siteAdd_apply_self, siteSub_apply_of_ne n (i + 1) i hi] at hv
  rw [siteAdd_apply_of_ne _ k i hik] at hv
  by_cases hik1 : i = k + 1
  · rw [hik1, siteSub_apply_self] at hv; omega
  · rw [siteSub_apply_of_ne n (k + 1) i hik1] at hv; omega

private lemma hop_shift_inj_same' {L : ℕ} [NeZero L] (hL : 3 ≤ L) (n : FockConfig L)
    {i k : Fin L} (heq : siteAdd (siteSub n i) (i + 1) = siteAdd (siteSub n k) (k + 1)) :
    i = k := by
  by_contra hik
  have hv := congrFun heq (i + 1)
  have hi : i + 1 ≠ i := fin_succ_ne_self hL i
  rw [siteAdd_apply_self, siteSub_apply_of_ne n i (i + 1) hi] at hv
  by_cases hik1 : i + 1 = k + 1
  · exact hik (add_right_cancel hik1)
  · rw [siteAdd_apply_of_ne _ (k + 1) (i + 1) hik1] at hv
    by_cases hik2 : i + 1 = k
    · rw [hik2, siteSub_apply_self] at hv; omega
    · rw [siteSub_apply_of_ne n k (i + 1) hik2] at hv; omega

private lemma hop_shift_inj_opp {L : ℕ} [NeZero L] (hL : 3 ≤ L) (n : FockConfig L)
    {i k : Fin L} (heq : siteAdd (siteSub n (i + 1)) i = siteAdd (siteSub n k) (k + 1)) :
    i = k + 1 := by
  by_contra hik
  have hv := congrFun heq i
  have hi : i ≠ i + 1 := (fin_succ_ne_self hL i).symm
  rw [siteAdd_apply_self, siteSub_apply_of_ne n (i + 1) i hi] at hv
  rw [siteAdd_apply_of_ne _ (k + 1) i hik] at hv
  by_cases hik0 : i = k
  · rw [hik0, siteSub_apply_self] at hv; omega
  · rw [siteSub_apply_of_ne n k i hik0] at hv; omega

private lemma hop_shift_disj {L : ℕ} [NeZero L] (hL : 3 ≤ L) (n : FockConfig L)
    (i k : Fin L) (hk : 1 ≤ n k) :
    siteAdd (siteSub n (i + 1)) i ≠ siteAdd (siteSub n k) (k + 1) := by
  intro heq
  have hik : i = k + 1 := hop_shift_inj_opp hL n heq
  have hv := congrFun heq k
  have h1 : k ≠ k + 1 := (fin_succ_ne_self hL k).symm
  have h2 : k ≠ k + 1 + 1 := (fin_succ_succ_ne_self hL k).symm
  rw [hik, siteAdd_apply_of_ne _ (k + 1) k h1, siteSub_apply_of_ne n (k + 1 + 1) k h2,
    siteAdd_apply_of_ne _ (k + 1) k h1, siteSub_apply_self] at hv
  omega

private lemma hop_roundtrip_eq {L : ℕ} {n k : FockConfig L} {a b c d : Fin L}
    (hab : a ≠ b) (hcd : c ≠ d) (hc : 1 ≤ n c)
    (hk : k = siteAdd (siteSub n c) d) (hn : n = siteAdd (siteSub k a) b) :
    a = d ∧ b = c := by
  have ha : a = d := by
    by_contra had
    have hv := congrFun hn d
    rw [hk, siteAdd_apply_of_ne _ b d (by
      intro hbd
      subst hbd
      have hv2 := congrFun hn d
      rw [hk, siteAdd_apply_self, siteSub_apply_of_ne _ a d (Ne.symm had),
        siteAdd_apply_self, siteSub_apply_of_ne n c d (Ne.symm hcd)] at hv2
      omega),
      siteSub_apply_of_ne _ a d (Ne.symm had), siteAdd_apply_self,
      siteSub_apply_of_ne n c d (Ne.symm hcd)] at hv
    omega
  refine ⟨ha, ?_⟩
  subst ha
  by_contra hbc
  have hv := congrFun hn c
  rw [hk, siteAdd_apply_of_ne _ b c (Ne.symm hbc), siteSub_apply_of_ne _ a c hcd,
    siteAdd_apply_of_ne _ a c hcd, siteSub_apply_self] at hv
  omega

private lemma pairCreate_shift_inj {L : ℕ} [NeZero L] (hL : 3 ≤ L) (n : FockConfig L)
    {i k : Fin L} (heq : siteAdd (siteAdd n (i + 1)) i = siteAdd (siteAdd n (k + 1)) k) :
    i = k := by
  by_contra hik
  have hv := congrFun heq i
  have hi : i ≠ i + 1 := (fin_succ_ne_self hL i).symm
  rw [siteAdd_apply_self, siteAdd_apply_of_ne n (i + 1) i hi] at hv
  rw [siteAdd_apply_of_ne _ k i hik] at hv
  by_cases hik1 : i = k + 1
  · have hv2 := congrFun heq (k + 1 + 1)
    have h1 : k + 1 + 1 ≠ k := fin_succ_succ_ne_self hL k
    have h2 : k + 1 + 1 ≠ k + 1 := fin_succ_ne_self hL (k + 1)
    rw [hik1, siteAdd_apply_of_ne _ (k + 1) (k + 1 + 1) h2, siteAdd_apply_self,
      siteAdd_apply_of_ne _ k (k + 1 + 1) h1,
      siteAdd_apply_of_ne n (k + 1) (k + 1 + 1) h2] at hv2
    omega
  · rw [siteAdd_apply_of_ne n (k + 1) i hik1] at hv; omega

private lemma pairAnnihil_shift_inj {L : ℕ} [NeZero L] (hL : 3 ≤ L) {n : FockConfig L}
    {i k : Fin L} (_hni : 1 ≤ n i) (hni1 : 1 ≤ n (i + 1))
    (heq : siteSub (siteSub n i) (i + 1) = siteSub (siteSub n k) (k + 1)) :
    i = k := by
  by_contra hik
  have hv := congrFun heq i
  have hi : i + 1 ≠ i := fin_succ_ne_self hL i
  rw [siteSub_apply_of_ne (siteSub n i) (i + 1) i hi.symm, siteSub_apply_self] at hv
  by_cases hik1 : i = k + 1
  · have hv2 := congrFun heq (i + 1)
    have h1 : i + 1 ≠ k := by rw [hik1]; exact fin_succ_succ_ne_self hL k
    have h2 : i + 1 ≠ k + 1 := by rw [hik1]; exact fin_succ_ne_self hL (k + 1)
    rw [siteSub_apply_self, siteSub_apply_of_ne n i (i + 1) hi,
      siteSub_apply_of_ne (siteSub n k) (k + 1) (i + 1) h2,
      siteSub_apply_of_ne n k (i + 1) h1] at hv2
    omega
  · rw [siteSub_apply_of_ne (siteSub n k) (k + 1) i hik1,
      siteSub_apply_of_ne n k i hik] at hv
    omega

private lemma fockMatrixElem_HJOp_ne_zero_totalNumber {L : ℕ} [NeZero L]
    {J : ℝ} {m n : FockConfig L} (h : fockMatrixElem (HJOp J L) m n ≠ 0) :
    totalNumber m = totalNumber n := by
  by_contra hne
  apply h
  rw [HJOp_def, fockMatrixElem_def, LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul,
    mul_eq_zero]
  right
  change fockMatrixElem
    (∑ i : Fin L, (createOp L i * annihilOp L (i + 1) + createOp L (i + 1) * annihilOp L i))
    m n = 0
  rw [fockMatrixElem_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp only [fockMatrixElem_def, LinearMap.add_apply, Finsupp.add_apply]
  have ha : (createOp L i * annihilOp L (i + 1)) (fockKet n) m = 0 := by
    by_contra h0; exact hne (hop_support i (i + 1) h0).2.2
  have hb : (createOp L (i + 1) * annihilOp L i) (fockKet n) m = 0 := by
    by_contra h0; exact hne (hop_support (i + 1) i h0).2.2
  rw [ha, hb, add_zero]

private lemma fockMatrixElem_HDeltaOp_ne_zero_totalNumber {L : ℕ} [NeZero L]
    {Δ : ℝ} {m n : FockConfig L} (h : fockMatrixElem (HDeltaOp Δ L) m n ≠ 0) :
    totalNumber m = totalNumber n + 2 ∨ totalNumber m + 2 = totalNumber n := by
  by_contra hne
  apply h
  rw [HDeltaOp_def, fockMatrixElem_def, LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul,
    mul_eq_zero]
  right
  change fockMatrixElem
    (∑ i : Fin L, (createOp L i * createOp L (i + 1) + annihilOp L (i + 1) * annihilOp L i))
    m n = 0
  rw [fockMatrixElem_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp only [fockMatrixElem_def, LinearMap.add_apply, Finsupp.add_apply]
  have ha : (createOp L i * createOp L (i + 1)) (fockKet n) m = 0 := by
    by_contra h0; exact hne (Or.inl (pairCreate_support i (i + 1) h0).2)
  have hb : (annihilOp L (i + 1) * annihilOp L i) (fockKet n) m = 0 := by
    by_contra h0; exact hne (Or.inr (pairAnnihil_support (i + 1) i h0).2.2.2)
  rw [ha, hb, add_zero]

/-! ### Vanishing of hopping-pairing Hadamard cross terms (Eq. 11) -/

/-- The hopping Hamiltonian $\hat{H}_J$ and pairing Hamiltonian $\hat{H}_\Delta$ have disjoint
Fock-basis supports, so $\hat{H}_J \bullet \hat{H}_\Delta = 0$. -/
theorem fockHadamard_HJOp_HDeltaOp (J Δ : ℝ) (L : ℕ) [NeZero L] :
    fockHadamard (HJOp J L) (HDeltaOp Δ L) = 0 := by
  apply fockEnd_ext_matrixElem
  intro m n
  rw [fockMatrixElem_fockHadamard]
  by_cases hJ : fockMatrixElem (HJOp J L) m n = 0
  · simp [hJ, fockMatrixElem_def]
  · by_cases hD : fockMatrixElem (HDeltaOp Δ L) m n = 0
    · simp [hD, fockMatrixElem_def]
    · exfalso
      have htotJ := fockMatrixElem_HJOp_ne_zero_totalNumber hJ
      have htotD := fockMatrixElem_HDeltaOp_ne_zero_totalNumber hD
      omega

/-- Symmetry of the cross-term vanishing: $\hat{H}_\Delta \bullet \hat{H}_J = 0$. -/
theorem fockHadamard_HDeltaOp_HJOp (J Δ : ℝ) (L : ℕ) [NeZero L] :
    fockHadamard (HDeltaOp Δ L) (HJOp J L) = 0 := by
  rw [fockHadamard_comm, fockHadamard_HJOp_HDeltaOp]

/-- Hadamard square decomposition $\hat{H}_1 \bullet \hat{H}_1 =
\hat{H}_J \bullet \hat{H}_J + \hat{H}_\Delta \bullet \hat{H}_\Delta$. -/
theorem fockHadamard_H₁Op_self (J Δ : ℝ) (L : ℕ) [NeZero L] :
    fockHadamard (H₁Op J Δ L) (H₁Op J Δ L) =
      fockHadamard (HJOp J L) (HJOp J L) + fockHadamard (HDeltaOp Δ L) (HDeltaOp Δ L) := by
  rw [H₁Op_def, fockHadamard_add_left, fockHadamard_add_right, fockHadamard_add_right,
    fockHadamard_HJOp_HDeltaOp, fockHadamard_HDeltaOp_HJOp]
  abel

/-! ### Explicit Hadamard squares $\hat{H}_J \bullet \hat{H}_J$ and
$\hat{H}_\Delta \bullet \hat{H}_\Delta$ (Eqs. 12–13) -/

private lemma ofReal_sqrt_mul_self (k : ℕ) :
    ((Real.sqrt (k : ℝ) : ℂ)) * ((Real.sqrt (k : ℝ) : ℂ)) = (k : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

private theorem fockHadamard_hop_single {L : ℕ} {i j : Fin L} (hij : i ≠ j) :
    fockHadamard (createOp L i * annihilOp L j) (createOp L i * annihilOp L j) =
      sqrtNumberOp L i * createOp L i * annihilOp L j * sqrtNumberOp L j := by
  apply fockEnd_ext
  intro n
  ext m
  change fockMatrixElem
    (fockHadamard (createOp L i * annihilOp L j) (createOp L i * annihilOp L j)) m n =
      (sqrtNumberOp L i * createOp L i * annihilOp L j * sqrtNumberOp L j) (fockKet n) m
  rw [fockMatrixElem_fockHadamard]
  by_cases hj : n j = 0
  · simp [fockMatrixElem_def, mul_apply_eq_comp, hj]
  · simp only [fockMatrixElem_def, mul_apply_eq_comp, annihilOp_fockKet, hj, ↓reduceIte,
      sqrtNumberOp_fockKet, map_smul, createOp_fockKet, siteSub_apply_of_ne n j i hij,
      siteAdd_apply_self, smul_smul, Finsupp.smul_apply, fockKet_apply, smul_eq_mul]
    by_cases hm : siteAdd (siteSub n j) i = m
    · subst hm
      simp only [↓reduceIte, mul_one]
      have hcast : (↑(n i) + 1 : ℝ) = ((n i + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      have hmul : (Real.sqrt (n j) : ℂ) * (Real.sqrt ((n i + 1 : ℕ)) : ℂ) *
            ((Real.sqrt (n j) : ℂ) * (Real.sqrt ((n i + 1 : ℕ)) : ℂ)) =
          ((Real.sqrt (n j) : ℂ) * (Real.sqrt (n j) : ℂ)) *
            ((Real.sqrt ((n i + 1 : ℕ)) : ℂ) * (Real.sqrt ((n i + 1 : ℕ)) : ℂ)) := by ring
      rw [hmul, ofReal_sqrt_mul_self, ofReal_sqrt_mul_self]
      push_cast
      rw [← mul_assoc, ofReal_sqrt_mul_self]
    · simp [hm]

private theorem fockHadamard_pairCreate_single {L : ℕ} {i j : Fin L} (hij : i ≠ j) :
    fockHadamard (createOp L i * createOp L j) (createOp L i * createOp L j) =
      sqrtNumberOp L i * createOp L i * createOp L j * sqrtNumberSuccOp L j := by
  apply fockEnd_ext
  intro n
  ext m
  change fockMatrixElem
    (fockHadamard (createOp L i * createOp L j) (createOp L i * createOp L j)) m n =
      (sqrtNumberOp L i * createOp L i * createOp L j * sqrtNumberSuccOp L j) (fockKet n) m
  rw [fockMatrixElem_fockHadamard]
  simp only [fockMatrixElem_def, mul_apply_eq_comp, createOp_fockKet, sqrtNumberSuccOp_fockKet,
    sqrtNumberOp_fockKet, map_smul, siteAdd_apply_of_ne n j i hij, siteAdd_apply_self,
    smul_smul, Finsupp.smul_apply, fockKet_apply, smul_eq_mul]
  by_cases hm : siteAdd (siteAdd n j) i = m
  · subst hm
    simp only [↓reduceIte, mul_one]
    have hcast_i : ((n i + 1 : ℕ) : ℝ) = (n i : ℝ) + 1 := by push_cast; ring
    have hcast_j : ((n j + 1 : ℕ) : ℝ) = (n j : ℝ) + 1 := by push_cast; ring
    rw [← hcast_i, ← hcast_j]
    ring
  · simp [hm]

private theorem fockHadamard_pairAnnihil_single {L : ℕ} {i j : Fin L} (hij : i ≠ j) :
    fockHadamard (annihilOp L j * annihilOp L i) (annihilOp L j * annihilOp L i) =
      sqrtNumberSuccOp L j * annihilOp L j * annihilOp L i * sqrtNumberOp L i := by
  apply fockEnd_ext
  intro n
  ext m
  change fockMatrixElem
    (fockHadamard (annihilOp L j * annihilOp L i) (annihilOp L j * annihilOp L i)) m n =
      (sqrtNumberSuccOp L j * annihilOp L j * annihilOp L i * sqrtNumberOp L i) (fockKet n) m
  rw [fockMatrixElem_fockHadamard]
  by_cases hi : n i = 0
  · simp [fockMatrixElem_def, mul_apply_eq_comp, hi]
  · have hsub_eq : siteSub n i j = n j := siteSub_apply_of_ne n i j hij.symm
    by_cases hj : n j = 0
    · simp [fockMatrixElem_def, mul_apply_eq_comp, hi, hj, hsub_eq]
    · have h1j : 1 ≤ n j := Nat.one_le_iff_ne_zero.mpr hj
      simp only [fockMatrixElem_def, mul_apply_eq_comp, annihilOp_fockKet, hi, hj, hsub_eq,
        ↓reduceIte, sqrtNumberOp_fockKet, sqrtNumberSuccOp_fockKet, map_smul,
        siteSub_apply_self, smul_smul, Finsupp.smul_apply, fockKet_apply, smul_eq_mul]
      by_cases hm : siteSub (siteSub n i) j = m
      · subst hm
        simp only [↓reduceIte, mul_one]
        have hsub1 : ((n j - 1 : ℕ) : ℝ) + 1 = (n j : ℝ) := by
          rw [Nat.cast_sub h1j]; push_cast; ring
        rw [hsub1]
        ring
      · simp [hm]

/-- Explicit Fock-operator form of the hopping Hadamard square $\hat{H}_J \bullet \hat{H}_J$
for periodic chains of length $L \ge 3$ (Eq. 12). -/
theorem fockHadamard_HJOp_self {L : ℕ} [NeZero L] (hL : 3 ≤ L) (J : ℝ) :
    fockHadamard (HJOp J L) (HJOp J L) =
      ((J : ℂ) ^ 2) • ∑ i : Fin L,
        (sqrtNumberOp L i * createOp L i * annihilOp L (i + 1) * sqrtNumberOp L (i + 1) +
          sqrtNumberOp L (i + 1) * createOp L (i + 1) * annihilOp L i * sqrtNumberOp L i) := by
  let term : Fin L ⊕ Fin L → Module.End ℂ (FockSpace L)
    | Sum.inl i => createOp L i * annihilOp L (i + 1)
    | Sum.inr i => createOp L (i + 1) * annihilOp L i
  have hHJ : HJOp J L = (-(J : ℂ)) • ∑ s : Fin L ⊕ Fin L, term s := by
    rw [HJOp_def, Fintype.sum_sum_type]
    congr 1
    rw [← Finset.sum_add_distrib]
  rw [hHJ, fockHadamard_smul_left, fockHadamard_smul_right, smul_smul]
  have hsq : (-(J : ℂ)) * (-(J : ℂ)) = (J : ℂ) ^ 2 := by ring
  rw [hsq]
  congr 1
  have hdisj : ∀ a ∈ (Finset.univ : Finset (Fin L ⊕ Fin L)),
      ∀ b ∈ (Finset.univ : Finset (Fin L ⊕ Fin L)), a ≠ b → ∀ m n : FockConfig L,
        fockMatrixElem (term a) m n * fockMatrixElem (term b) m n = 0 := by
    intro a _ b _ hab m n
    by_cases ha : fockMatrixElem (term a) m n = 0
    · simp [ha]
    · by_cases hb : fockMatrixElem (term b) m n = 0
      · simp [hb]
      · exfalso
        apply hab
        rcases a with i | i <;> rcases b with k | k
        · obtain ⟨_, hm1, _⟩ := hop_support i (i + 1) ha
          obtain ⟨_, hm2, _⟩ := hop_support k (k + 1) hb
          exact congrArg Sum.inl (hop_shift_inj_same hL n (hm1.symm.trans hm2))
        · obtain ⟨_, hm1, _⟩ := hop_support i (i + 1) ha
          obtain ⟨hk, hm2, _⟩ := hop_support (k + 1) k hb
          exact absurd (hm1.symm.trans hm2) (hop_shift_disj hL n i k hk)
        · obtain ⟨hi, hm1, _⟩ := hop_support (i + 1) i ha
          obtain ⟨_, hm2, _⟩ := hop_support k (k + 1) hb
          exact absurd (hm2.symm.trans hm1) (hop_shift_disj hL n k i hi)
        · obtain ⟨_, hm1, _⟩ := hop_support (i + 1) i ha
          obtain ⟨_, hm2, _⟩ := hop_support (k + 1) k hb
          exact congrArg Sum.inr (hop_shift_inj_same' hL n (hm1.symm.trans hm2))
  rw [fockHadamard_sum_of_disjoint Finset.univ term hdisj, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : i ≠ i + 1 := (fin_succ_ne_self hL i).symm
  have hi' : i + 1 ≠ i := fin_succ_ne_self hL i
  simp only [term, fockHadamard_hop_single hi, fockHadamard_hop_single hi']

/-- Explicit Fock-operator form of the pairing Hadamard square $\hat{H}_\Delta \bullet
\hat{H}_\Delta$ for periodic chains of length $L \ge 3$ (Eq. 13). -/
theorem fockHadamard_HDeltaOp_self {L : ℕ} [NeZero L] (hL : 3 ≤ L) (Δ : ℝ) :
    fockHadamard (HDeltaOp Δ L) (HDeltaOp Δ L) =
      ((Δ : ℂ) ^ 2) • ∑ i : Fin L,
        (sqrtNumberOp L i * createOp L i * createOp L (i + 1) * sqrtNumberSuccOp L (i + 1) +
          sqrtNumberSuccOp L (i + 1) * annihilOp L (i + 1) * annihilOp L i * sqrtNumberOp L i) := by
  let term : Fin L ⊕ Fin L → Module.End ℂ (FockSpace L)
    | Sum.inl i => createOp L i * createOp L (i + 1)
    | Sum.inr i => annihilOp L (i + 1) * annihilOp L i
  have hHD : HDeltaOp Δ L = (Δ : ℂ) • ∑ s : Fin L ⊕ Fin L, term s := by
    rw [HDeltaOp_def, Fintype.sum_sum_type]
    congr 1
    rw [← Finset.sum_add_distrib]
  rw [hHD, fockHadamard_smul_left, fockHadamard_smul_right, smul_smul, ← sq]
  congr 1
  have hdisj : ∀ a ∈ (Finset.univ : Finset (Fin L ⊕ Fin L)),
      ∀ b ∈ (Finset.univ : Finset (Fin L ⊕ Fin L)), a ≠ b → ∀ m n : FockConfig L,
        fockMatrixElem (term a) m n * fockMatrixElem (term b) m n = 0 := by
    intro a _ b _ hab m n
    by_cases ha : fockMatrixElem (term a) m n = 0
    · simp [ha]
    · by_cases hb : fockMatrixElem (term b) m n = 0
      · simp [hb]
      · exfalso
        apply hab
        rcases a with i | i <;> rcases b with k | k
        · obtain ⟨hm1, _⟩ := pairCreate_support i (i + 1) ha
          obtain ⟨hm2, _⟩ := pairCreate_support k (k + 1) hb
          exact congrArg Sum.inl (pairCreate_shift_inj hL n (hm1.symm.trans hm2))
        · obtain ⟨_, ht1⟩ := pairCreate_support i (i + 1) ha
          obtain ⟨_, _, _, ht2⟩ := pairAnnihil_support (k + 1) k hb
          omega
        · obtain ⟨_, _, _, ht1⟩ := pairAnnihil_support (i + 1) i ha
          obtain ⟨_, ht2⟩ := pairCreate_support k (k + 1) hb
          omega
        · obtain ⟨hni, hni1, hm1, _⟩ := pairAnnihil_support (i + 1) i ha
          obtain ⟨_, _, hm2, _⟩ := pairAnnihil_support (k + 1) k hb
          rw [siteSub_apply_of_ne n i (i + 1) (fin_succ_ne_self hL i)] at hni1
          exact congrArg Sum.inr (pairAnnihil_shift_inj hL hni hni1 (hm1.symm.trans hm2))
  rw [fockHadamard_sum_of_disjoint Finset.univ term hdisj, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : i ≠ i + 1 := (fin_succ_ne_self hL i).symm
  simp only [term, fockHadamard_pairCreate_single hi, fockHadamard_pairAnnihil_single hi]

/-! ### Diagonal projections $\hat{H}_J^2 \bullet \mathbf{1}$ and
$\hat{H}_\Delta^2 \bullet \mathbf{1}$ (Eqs. 14–16) -/

private lemma fockMatrixElem_hadamard_one {L : ℕ}
    (A : Module.End ℂ (FockSpace L)) (m n : FockConfig L) :
    fockMatrixElem (fockHadamard A 1) m n = if n = m then fockMatrixElem A n n else 0 := by
  rw [fockMatrixElem_fockHadamard, fockMatrixElem_one]
  split_ifs with h
  · subst h; simp
  · simp

private lemma fockMatrixElem_mul_diag {L : ℕ}
    (A B : Module.End ℂ (FockSpace L)) (n : FockConfig L) :
    fockMatrixElem (A * B) n n = ∑ k ∈ (B (fockKet n)).support,
      fockMatrixElem A n k * fockMatrixElem B k n := by
  simp only [fockMatrixElem_def, mul_apply_eq_comp]
  have hB : B (fockKet n) = ∑ k ∈ (B (fockKet n)).support, B (fockKet n) k • fockKet k := by
    ext m
    rw [finset_sum_fockSpace_apply]
    simp only [Finsupp.smul_apply, fockKet_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hm : m ∈ (B (fockKet n)).support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hbm; simp [hbm]
      · intro hnot; exact absurd hm hnot
    · rw [Finset.sum_eq_zero]
      · exact Finsupp.notMem_support_iff.mp hm
      · intro b hb
        have hbm : b ≠ m := fun h ↦ hm (h ▸ hb)
        simp [hbm]
  conv_lhs => rw [hB]
  rw [map_sum, finset_sum_fockSpace_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [mul_comm]

/-- Off-diagonal cross terms $\hat{H}_J \hat{H}_\Delta \bullet \mathbf{1}$ and
$\hat{H}_\Delta \hat{H}_J \bullet \mathbf{1}$ vanish identically (Eq. 14). -/
theorem fockHadamard_HJOp_mul_HDeltaOp_one (J Δ : ℝ) (L : ℕ) [NeZero L] :
    fockHadamard (HJOp J L * HDeltaOp Δ L) 1 = 0 := by
  apply fockEnd_ext_matrixElem
  intro m n
  rw [fockMatrixElem_hadamard_one]
  split_ifs with hmn
  · subst hmn
    rw [fockMatrixElem_mul_diag, fockMatrixElem_def]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hD : fockMatrixElem (HDeltaOp Δ L) k n = 0
    · simp [hD]
    · by_cases hJ : fockMatrixElem (HJOp J L) n k = 0
      · simp [hJ]
      · exfalso
        have htotJ := fockMatrixElem_HJOp_ne_zero_totalNumber hJ
        have htotD := fockMatrixElem_HDeltaOp_ne_zero_totalNumber hD
        omega
  · simp [fockMatrixElem_def]

/-- Symmetric cross-term vanishing $\hat{H}_\Delta \hat{H}_J \bullet \mathbf{1} = 0$. -/
theorem fockHadamard_HDeltaOp_mul_HJOp_one (J Δ : ℝ) (L : ℕ) [NeZero L] :
    fockHadamard (HDeltaOp Δ L * HJOp J L) 1 = 0 := by
  apply fockEnd_ext_matrixElem
  intro m n
  rw [fockMatrixElem_hadamard_one]
  split_ifs with hmn
  · subst hmn
    rw [fockMatrixElem_mul_diag, fockMatrixElem_def]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hJ : fockMatrixElem (HJOp J L) k n = 0
    · simp [hJ]
    · by_cases hD : fockMatrixElem (HDeltaOp Δ L) n k = 0
      · simp [hD]
      · exfalso
        have htotJ := fockMatrixElem_HJOp_ne_zero_totalNumber hJ
        have htotD := fockMatrixElem_HDeltaOp_ne_zero_totalNumber hD
        omega
  · simp [fockMatrixElem_def]

/-- Diagonal decomposition $\hat{H}_1^2 \bullet \mathbf{1} =
\hat{H}_J^2 \bullet \mathbf{1} + \hat{H}_\Delta^2 \bullet \mathbf{1}$ (Eq. 14). -/
theorem fockHadamard_H₁Op_sq_one (J Δ : ℝ) (L : ℕ) [NeZero L] :
    fockHadamard (H₁Op J Δ L ^ 2) 1 =
      fockHadamard (HJOp J L ^ 2) 1 + fockHadamard (HDeltaOp Δ L ^ 2) 1 := by
  have hsq : H₁Op J Δ L ^ 2 =
      HJOp J L ^ 2 + HJOp J L * HDeltaOp Δ L + HDeltaOp Δ L * HJOp J L + HDeltaOp Δ L ^ 2 := by
    rw [H₁Op_def, sq, sq, sq, add_mul, mul_add, mul_add]
    abel
  rw [hsq, fockHadamard_add_left, fockHadamard_add_left, fockHadamard_add_left,
    fockHadamard_HJOp_mul_HDeltaOp_one, fockHadamard_HDeltaOp_mul_HJOp_one]
  abel

private lemma hop_diag_term {L : ℕ} {i j : Fin L} (hij : i ≠ j) (n : FockConfig L) :
    fockMatrixElem ((createOp L i * annihilOp L j) * (createOp L j * annihilOp L i)) n n =
      (n i : ℂ) * ((n j : ℂ) + 1) := by
  simp only [fockMatrixElem_def, mul_apply_eq_comp, annihilOp_fockKet]
  by_cases hi : n i = 0
  · simp [hi]
  · have h1i : 1 ≤ n i := Nat.one_le_iff_ne_zero.mpr hi
    simp only [hi, ↓reduceIte, map_smul, createOp_fockKet, annihilOp_fockKet,
      siteSub_apply_of_ne n i j hij.symm, siteAdd_apply_self, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, siteSub_siteAdd_self, siteAdd_siteSub_self n i h1i, smul_smul,
      Finsupp.smul_apply, fockKet_apply, smul_eq_mul, mul_one]
    have hsub_i : (siteSub n i i : ℝ) + 1 = (n i : ℝ) := by
      simp only [siteSub_apply_self]
      rw [Nat.cast_sub h1i]
      push_cast
      ring
    have hj1 : (n j : ℝ) + 1 = ((n j + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hsub_i, hj1]
    calc (Real.sqrt (n i) : ℂ) * (Real.sqrt ((n j + 1 : ℕ)) : ℂ) *
          (Real.sqrt ((n j + 1 : ℕ)) : ℂ) * (Real.sqrt (n i) : ℂ)
        = ((Real.sqrt (n i) : ℂ) * (Real.sqrt (n i) : ℂ)) *
            ((Real.sqrt ((n j + 1 : ℕ)) : ℂ) * (Real.sqrt ((n j + 1 : ℕ)) : ℂ)) := by ring
      _ = (n i : ℂ) * ((n j + 1 : ℕ) : ℂ) := by
          rw [ofReal_sqrt_mul_self, ofReal_sqrt_mul_self]
      _ = (n i : ℂ) * ((n j : ℂ) + 1) := by push_cast; ring

private lemma pairCreate_annihil_diag_term {L : ℕ} {i j : Fin L} (hij : i ≠ j)
    (n : FockConfig L) :
    fockMatrixElem ((createOp L i * createOp L j) * (annihilOp L j * annihilOp L i)) n n =
      (n i : ℂ) * (n j : ℂ) := by
  simp only [fockMatrixElem_def, mul_apply_eq_comp, annihilOp_fockKet]
  by_cases hi : n i = 0
  · simp [hi]
  · have h1i : 1 ≤ n i := Nat.one_le_iff_ne_zero.mpr hi
    have hsub_eq : siteSub n i j = n j := siteSub_apply_of_ne n i j hij.symm
    by_cases hj : n j = 0
    · simp [hi, hj, hsub_eq]
    · have h1j : 1 ≤ n j := Nat.one_le_iff_ne_zero.mpr hj
      have h1j' : 1 ≤ siteSub n i j := by rw [hsub_eq]; exact h1j
      simp only [hi, hj, hsub_eq, ↓reduceIte, map_smul, annihilOp_fockKet, createOp_fockKet,
        siteSub_apply_self, smul_smul, Finsupp.smul_apply, fockKet_apply, smul_eq_mul]
      have hback : siteAdd (siteAdd (siteSub (siteSub n i) j) j) i = n := by
        rw [siteAdd_siteSub_self (siteSub n i) j h1j', siteAdd_siteSub_self n i h1i]
      have hidx : siteAdd (siteSub (siteSub n i) j) j i = n i - 1 := by
        rw [siteAdd_siteSub_self (siteSub n i) j h1j', siteSub_apply_self]
      rw [hback, hidx]
      simp only [↓reduceIte, mul_one]
      have hcast_j : ((n j - 1 : ℕ) : ℝ) + 1 = (n j : ℝ) := by
        rw [Nat.cast_sub h1j]; push_cast; ring
      have hcast_i : ((n i - 1 : ℕ) : ℝ) + 1 = (n i : ℝ) := by
        rw [Nat.cast_sub h1i]; push_cast; ring
      rw [hcast_j, hcast_i]
      calc (Real.sqrt (n i) : ℂ) * (Real.sqrt (n j) : ℂ) *
            (Real.sqrt (n j) : ℂ) * (Real.sqrt (n i) : ℂ)
          = ((Real.sqrt (n i) : ℂ) * (Real.sqrt (n i) : ℂ)) *
              ((Real.sqrt (n j) : ℂ) * (Real.sqrt (n j) : ℂ)) := by ring
        _ = (n i : ℂ) * (n j : ℂ) := by
            rw [ofReal_sqrt_mul_self, ofReal_sqrt_mul_self]

private lemma pairAnnihil_create_diag_term {L : ℕ} {i j : Fin L} (hij : i ≠ j)
    (n : FockConfig L) :
    fockMatrixElem ((annihilOp L j * annihilOp L i) * (createOp L i * createOp L j)) n n =
      ((n i : ℂ) + 1) * ((n j : ℂ) + 1) := by
  simp only [fockMatrixElem_def, mul_apply_eq_comp, createOp_fockKet, map_smul, annihilOp_fockKet,
    siteAdd_apply_of_ne n j i hij, siteAdd_apply_self, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, ↓reduceIte, siteSub_siteAdd_self, smul_smul, Finsupp.smul_apply, fockKet_apply,
    smul_eq_mul, mul_one]
  have hi1 : (n i : ℝ) + 1 = ((n i + 1 : ℕ) : ℝ) := by push_cast; ring
  have hj1 : (n j : ℝ) + 1 = ((n j + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hi1, hj1]
  calc (Real.sqrt ((n j + 1 : ℕ)) : ℂ) * (Real.sqrt ((n i + 1 : ℕ)) : ℂ) *
        ((Real.sqrt ((n i + 1 : ℕ)) : ℂ) * (Real.sqrt ((n j + 1 : ℕ)) : ℂ))
      = ((Real.sqrt ((n i + 1 : ℕ)) : ℂ) * (Real.sqrt ((n i + 1 : ℕ)) : ℂ)) *
          ((Real.sqrt ((n j + 1 : ℕ)) : ℂ) * (Real.sqrt ((n j + 1 : ℕ)) : ℂ)) := by ring
    _ = ((n i + 1 : ℕ) : ℂ) * ((n j + 1 : ℕ) : ℂ) := by
        rw [ofReal_sqrt_mul_self, ofReal_sqrt_mul_self]
    _ = ((n i : ℂ) + 1) * ((n j : ℂ) + 1) := by push_cast; ring

private lemma sum_mul_sum_diag_of_unique_partner {L : ℕ} {α : Type*} (s : Finset α)
    (term : α → Module.End ℂ (FockSpace L)) (partner : α → α)
    (hpartner_mem : ∀ a ∈ s, partner a ∈ s)
    (hdisj : ∀ a ∈ s, ∀ b ∈ s, b ≠ partner a → ∀ n k : FockConfig L,
      fockMatrixElem (term a) n k * fockMatrixElem (term b) k n = 0) (n : FockConfig L) :
    fockMatrixElem ((∑ a ∈ s, term a) * (∑ b ∈ s, term b)) n n =
      ∑ a ∈ s, fockMatrixElem (term a * term (partner a)) n n := by
  classical
  rw [Finset.sum_mul_sum, fockMatrixElem_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [fockMatrixElem_sum, ← Finset.add_sum_erase s _ (hpartner_mem a ha)]
  have hrest : ∑ b ∈ s.erase (partner a), fockMatrixElem (term a * term b) n n = 0 := by
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    rw [fockMatrixElem_mul_diag]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    exact hdisj a ha b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb) n k
  rw [hrest, add_zero]

/-- Diagonal projection $\hat{H}_J^2 \bullet \mathbf{1} = 2\hat{N}J^2 +
2J^2 \sum_{i=1}^L \hat{n}_i \hat{n}_{i+1}$ for periodic chains of length $L \ge 3$ (Eq. 15). -/
theorem fockHadamard_HJOp_sq_one {L : ℕ} [NeZero L] (hL : 3 ≤ L) (J : ℝ) :
    fockHadamard (HJOp J L ^ 2) 1 =
      (2 * (J : ℂ) ^ 2) • totalNumberOp L +
        (2 * (J : ℂ) ^ 2) • ∑ i : Fin L, numberOp L i * numberOp L (i + 1) := by
  apply fockEnd_ext
  intro n
  ext m
  change fockMatrixElem (fockHadamard (HJOp J L ^ 2) 1) m n =
    ((2 * (J : ℂ) ^ 2) • totalNumberOp L +
      (2 * (J : ℂ) ^ 2) • ∑ i : Fin L, numberOp L i * numberOp L (i + 1)) (fockKet n) m
  rw [fockMatrixElem_hadamard_one]
  have hrhs : ((2 * (J : ℂ) ^ 2) • totalNumberOp L +
      (2 * (J : ℂ) ^ 2) • ∑ i : Fin L, numberOp L i * numberOp L (i + 1)) (fockKet n) =
        ((2 * (J : ℂ) ^ 2) * (totalNumber n : ℂ) +
          (2 * (J : ℂ) ^ 2) * ∑ i : Fin L, (n i : ℂ) * (n (i + 1) : ℂ)) • fockKet n := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      totalNumberOp_fockKet, mul_apply_eq_comp, numberOp_fockKet, map_smul, smul_smul, add_smul,
      ← Finset.sum_smul, mul_comm (n (_ + 1) : ℂ) (n _ : ℂ)]
  rw [hrhs, Finsupp.smul_apply, fockKet_apply, smul_eq_mul]
  split_ifs with hmn
  · subst hmn
    simp only [mul_one]
    let term : Fin L ⊕ Fin L → Module.End ℂ (FockSpace L)
      | Sum.inl i => createOp L i * annihilOp L (i + 1)
      | Sum.inr i => createOp L (i + 1) * annihilOp L i
    let partner : Fin L ⊕ Fin L → Fin L ⊕ Fin L
      | Sum.inl i => Sum.inr i
      | Sum.inr i => Sum.inl i
    have hHJ : HJOp J L = (-(J : ℂ)) • ∑ s : Fin L ⊕ Fin L, term s := by
      rw [HJOp_def, Fintype.sum_sum_type]; congr 1; rw [← Finset.sum_add_distrib]
    have hHJ2 : HJOp J L ^ 2 =
        ((J : ℂ) ^ 2) • ((∑ a : Fin L ⊕ Fin L, term a) * (∑ b : Fin L ⊕ Fin L, term b)) := by
      rw [sq, hHJ, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
      have hsq : (-(J : ℂ)) * (-(J : ℂ)) = (J : ℂ) ^ 2 := by ring
      rw [hsq]
    rw [hHJ2]
    change (((J : ℂ) ^ 2) • ((∑ a, term a) * (∑ b, term b))) (fockKet n) n = _
    simp only [LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul]
    change (J : ℂ) ^ 2 *
      fockMatrixElem ((∑ a, term a) * (∑ b, term b)) n n = _
    have hdisj : ∀ a ∈ (Finset.univ : Finset (Fin L ⊕ Fin L)),
        ∀ b ∈ (Finset.univ : Finset (Fin L ⊕ Fin L)), b ≠ partner a → ∀ n k : FockConfig L,
          fockMatrixElem (term a) n k * fockMatrixElem (term b) k n = 0 := by
      intro a _ b _ hne n k
      by_cases h1 : fockMatrixElem (term a) n k = 0
      · simp [h1]
      · by_cases h2 : fockMatrixElem (term b) k n = 0
        · simp [h2]
        · exfalso
          rcases a with i | i <;> rcases b with j | j
          · obtain ⟨_, hk1, _⟩ := hop_support i (i + 1) h1
            obtain ⟨hc, hk2, _⟩ := hop_support j (j + 1) h2
            obtain ⟨h1eq, h2eq⟩ := hop_roundtrip_eq (fin_succ_ne_self hL i) (fin_succ_ne_self hL j)
              hc hk2 hk1
            subst h1eq
            exact absurd h2eq (fin_succ_succ_ne_self hL i).symm
          · apply hne
            obtain ⟨_, hk1, _⟩ := hop_support i (i + 1) h1
            obtain ⟨hc, hk2, _⟩ := hop_support (j + 1) j h2
            obtain ⟨_, h2eq⟩ := hop_roundtrip_eq (fin_succ_ne_self hL i)
              (fin_succ_ne_self hL j).symm hc hk2 hk1
            exact congrArg Sum.inr h2eq.symm
          · apply hne
            obtain ⟨_, hk1, _⟩ := hop_support (i + 1) i h1
            obtain ⟨hc, hk2, _⟩ := hop_support j (j + 1) h2
            obtain ⟨h1eq, _⟩ := hop_roundtrip_eq (fin_succ_ne_self hL i).symm
              (fin_succ_ne_self hL j) hc hk2 hk1
            exact congrArg Sum.inl h1eq.symm
          · obtain ⟨_, hk1, _⟩ := hop_support (i + 1) i h1
            obtain ⟨hc, hk2, _⟩ := hop_support (j + 1) j h2
            obtain ⟨h1eq, h2eq⟩ := hop_roundtrip_eq (fin_succ_ne_self hL i).symm
              (fin_succ_ne_self hL j).symm hc hk2 hk1
            subst h2eq
            exact absurd h1eq (fin_succ_succ_ne_self hL i).symm
    rw [sum_mul_sum_diag_of_unique_partner Finset.univ term partner
      (fun _ _ ↦ Finset.mem_univ _) hdisj n, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    have hpair : ∀ i : Fin L,
        fockMatrixElem (term (Sum.inl i) * term (partner (Sum.inl i))) n n +
          fockMatrixElem (term (Sum.inr i) * term (partner (Sum.inr i))) n n =
            (n i : ℂ) * ((n (i + 1) : ℂ) + 1) + (n (i + 1) : ℂ) * ((n i : ℂ) + 1) := by
      intro i
      simp only [term, partner]
      rw [hop_diag_term (fin_succ_ne_self hL i).symm n, hop_diag_term (fin_succ_ne_self hL i) n]
    rw [Finset.sum_congr rfl fun i _ ↦ hpair i]
    have hsum_id : ∑ i : Fin L, (n (i + 1) : ℂ) = ∑ i : Fin L, (n i : ℂ) :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin L)) fun i ↦ (n i : ℂ)
    have hsum_expand : ∑ i : Fin L,
        ((n i : ℂ) * ((n (i + 1) : ℂ) + 1) + (n (i + 1) : ℂ) * ((n i : ℂ) + 1)) =
          2 * (totalNumber n : ℂ) + 2 * ∑ i : Fin L, (n i : ℂ) * (n (i + 1) : ℂ) := by
      simp only [mul_add, mul_one, Finset.sum_add_distrib, totalNumber_def, Nat.cast_sum,
        mul_comm (n (_ + 1) : ℂ) (n _ : ℂ)]
      rw [hsum_id]
      ring
    rw [hsum_expand]
    ring
  · simp

/-- Diagonal projection $\hat{H}_\Delta^2 \bullet \mathbf{1} = 2\hat{N}\Delta^2 + \Delta^2 L +
2\Delta^2 \sum_{i=1}^L \hat{n}_i \hat{n}_{i+1}$ for periodic chains of length $L \ge 3$ (Eq. 16). -/
theorem fockHadamard_HDeltaOp_sq_one {L : ℕ} [NeZero L] (hL : 3 ≤ L) (Δ : ℝ) :
    fockHadamard (HDeltaOp Δ L ^ 2) 1 =
      (2 * (Δ : ℂ) ^ 2) • totalNumberOp L + ((Δ : ℂ) ^ 2 * (L : ℂ)) • 1 +
        (2 * (Δ : ℂ) ^ 2) • ∑ i : Fin L, numberOp L i * numberOp L (i + 1) := by
  apply fockEnd_ext
  intro n
  ext m
  change fockMatrixElem (fockHadamard (HDeltaOp Δ L ^ 2) 1) m n =
    (((2 * (Δ : ℂ) ^ 2) • totalNumberOp L + ((Δ : ℂ) ^ 2 * (L : ℂ)) • 1 +
      (2 * (Δ : ℂ) ^ 2) • ∑ i : Fin L, numberOp L i * numberOp L (i + 1) :
        Module.End ℂ (FockSpace L)) (fockKet n)) m
  rw [fockMatrixElem_hadamard_one]
  have hrhs : (((2 * (Δ : ℂ) ^ 2) • totalNumberOp L + ((Δ : ℂ) ^ 2 * (L : ℂ)) • 1 +
      (2 * (Δ : ℂ) ^ 2) • ∑ i : Fin L, numberOp L i * numberOp L (i + 1) :
        Module.End ℂ (FockSpace L)) (fockKet n)) =
        ((2 * (Δ : ℂ) ^ 2) * (totalNumber n : ℂ) + (Δ : ℂ) ^ 2 * (L : ℂ) +
          (2 * (Δ : ℂ) ^ 2) * ∑ i : Fin L, (n i : ℂ) * (n (i + 1) : ℂ)) • fockKet n := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      totalNumberOp_fockKet, one_apply_eq_self, mul_apply_eq_comp, numberOp_fockKet, map_smul,
      smul_smul, add_smul, ← Finset.sum_smul, mul_comm (n (_ + 1) : ℂ) (n _ : ℂ)]
  rw [hrhs, Finsupp.smul_apply, fockKet_apply, smul_eq_mul]
  split_ifs with hmn
  · subst hmn
    simp only [mul_one]
    let term : Fin L ⊕ Fin L → Module.End ℂ (FockSpace L)
      | Sum.inl i => createOp L i * createOp L (i + 1)
      | Sum.inr i => annihilOp L (i + 1) * annihilOp L i
    let partner : Fin L ⊕ Fin L → Fin L ⊕ Fin L
      | Sum.inl i => Sum.inr i
      | Sum.inr i => Sum.inl i
    have hHD : HDeltaOp Δ L = (Δ : ℂ) • ∑ s : Fin L ⊕ Fin L, term s := by
      rw [HDeltaOp_def, Fintype.sum_sum_type]; congr 1; rw [← Finset.sum_add_distrib]
    have hHD2 : HDeltaOp Δ L ^ 2 =
        ((Δ : ℂ) ^ 2) • ((∑ a : Fin L ⊕ Fin L, term a) * (∑ b : Fin L ⊕ Fin L, term b)) := by
      rw [sq, hHD, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← sq]
    rw [hHD2]
    change (((Δ : ℂ) ^ 2) • ((∑ a, term a) * (∑ b, term b))) (fockKet n) n = _
    simp only [LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul]
    change (Δ : ℂ) ^ 2 *
      fockMatrixElem ((∑ a, term a) * (∑ b, term b)) n n = _
    have hdisj : ∀ a ∈ (Finset.univ : Finset (Fin L ⊕ Fin L)),
        ∀ b ∈ (Finset.univ : Finset (Fin L ⊕ Fin L)), b ≠ partner a → ∀ n k : FockConfig L,
          fockMatrixElem (term a) n k * fockMatrixElem (term b) k n = 0 := by
      intro a _ b _ hne n k
      by_cases h1 : fockMatrixElem (term a) n k = 0
      · simp [h1]
      · by_cases h2 : fockMatrixElem (term b) k n = 0
        · simp [h2]
        · exfalso
          rcases a with i | i <;> rcases b with j | j
          · obtain ⟨_, ht1⟩ := pairCreate_support i (i + 1) h1
            obtain ⟨_, ht2⟩ := pairCreate_support j (j + 1) h2
            omega
          · apply hne
            obtain ⟨hk1, _⟩ := pairCreate_support i (i + 1) h1
            obtain ⟨hkj, hkj1, hk2, _⟩ := pairAnnihil_support (j + 1) j h2
            have hk2' : siteAdd (siteAdd k (j + 1)) j = n := by
              rw [hk2, siteAdd_siteSub_self (siteSub n j) (j + 1) hkj1,
                siteAdd_siteSub_self n j hkj]
            exact congrArg Sum.inr
              (pairCreate_shift_inj hL k (hk1.symm.trans hk2'.symm)).symm
          · apply hne
            obtain ⟨hk1, _⟩ := pairCreate_support j (j + 1) h2
            obtain ⟨hni, hni1, hk2, _⟩ := pairAnnihil_support (i + 1) i h1
            have hk2' : siteAdd (siteAdd n (i + 1)) i = k := by
              rw [hk2, siteAdd_siteSub_self (siteSub k i) (i + 1) hni1,
                siteAdd_siteSub_self k i hni]
            exact congrArg Sum.inl
              (pairCreate_shift_inj hL n (hk1.symm.trans hk2'.symm))
          · obtain ⟨_, _, _, ht1⟩ := pairAnnihil_support (i + 1) i h1
            obtain ⟨_, _, _, ht2⟩ := pairAnnihil_support (j + 1) j h2
            omega
    rw [sum_mul_sum_diag_of_unique_partner Finset.univ term partner
      (fun _ _ ↦ Finset.mem_univ _) hdisj n, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    have hpair : ∀ i : Fin L,
        fockMatrixElem (term (Sum.inl i) * term (partner (Sum.inl i))) n n +
          fockMatrixElem (term (Sum.inr i) * term (partner (Sum.inr i))) n n =
            (n i : ℂ) * (n (i + 1) : ℂ) + ((n i : ℂ) + 1) * ((n (i + 1) : ℂ) + 1) := by
      intro i
      simp only [term, partner]
      rw [pairCreate_annihil_diag_term (fin_succ_ne_self hL i).symm n,
        pairAnnihil_create_diag_term (fin_succ_ne_self hL i).symm n]
    rw [Finset.sum_congr rfl fun i _ ↦ hpair i]
    have hsum_id : ∑ i : Fin L, (n (i + 1) : ℂ) = ∑ i : Fin L, (n i : ℂ) :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin L)) fun i ↦ (n i : ℂ)
    have hsum_expand : ∑ i : Fin L,
        ((n i : ℂ) * (n (i + 1) : ℂ) + ((n i : ℂ) + 1) * ((n (i + 1) : ℂ) + 1)) =
          2 * (totalNumber n : ℂ) + (L : ℂ) +
            2 * ∑ i : Fin L, (n i : ℂ) * (n (i + 1) : ℂ) := by
      simp only [add_mul, mul_add, one_mul, mul_one, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, totalNumber_def, Nat.cast_sum]
      rw [hsum_id]
      ring
    rw [hsum_expand]
    ring
  · simp

/-! ### Effective Trotter generating Hamiltonian (Eq. 17) -/

/-- Effective generating operator of the Markov matrix $\mathcal{M}$ in the small-$J, \Delta$
Trotter regime (Eq. 17), with $\mathcal{U} = J^2 + \Delta^2$. -/
@[expose] noncomputable def trotterMarkovOp (J Δ : ℝ) (L : ℕ) [NeZero L] :
    Module.End ℂ (FockSpace L) :=
  let U : ℂ := (J : ℂ) ^ 2 + (Δ : ℂ) ^ 2
  (1 - ((Δ : ℂ) ^ 2 * (L : ℂ)) • 1 - (2 * U) • totalNumberOp L) +
    ∑ i : Fin L,
      ((-2 * U) • (numberOp L i * numberOp L (i + 1)) +
        (J : ℂ) ^ 2 •
          (sqrtNumberOp L i * createOp L i * annihilOp L (i + 1) * sqrtNumberOp L (i + 1) +
            sqrtNumberOp L (i + 1) * createOp L (i + 1) * annihilOp L i * sqrtNumberOp L i) +
        (Δ : ℂ) ^ 2 •
          (sqrtNumberOp L i * createOp L i * createOp L (i + 1) * sqrtNumberSuccOp L (i + 1) +
            sqrtNumberSuccOp L (i + 1) * annihilOp L (i + 1) * annihilOp L i * sqrtNumberOp L i))

/-- Equation lemma unfolding `trotterMarkovOp`. -/
theorem trotterMarkovOp_def (J Δ : ℝ) (L : ℕ) [NeZero L] :
    trotterMarkovOp J Δ L =
      let U : ℂ := (J : ℂ) ^ 2 + (Δ : ℂ) ^ 2
      (1 - ((Δ : ℂ) ^ 2 * (L : ℂ)) • 1 - (2 * U) • totalNumberOp L) +
        ∑ i : Fin L,
          ((-2 * U) • (numberOp L i * numberOp L (i + 1)) +
            (J : ℂ) ^ 2 •
              (sqrtNumberOp L i * createOp L i * annihilOp L (i + 1) * sqrtNumberOp L (i + 1) +
                sqrtNumberOp L (i + 1) * createOp L (i + 1) * annihilOp L i * sqrtNumberOp L i) +
            (Δ : ℂ) ^ 2 •
              (sqrtNumberOp L i * createOp L i * createOp L (i + 1) * sqrtNumberSuccOp L (i + 1) +
                sqrtNumberSuccOp L (i + 1) * annihilOp L (i + 1) * annihilOp L i *
                  sqrtNumberOp L i)) := rfl

/-- Second-order Trotter expansion identity
$\mathbf{1} + \hat{H}_1 \bullet \hat{H}_1 - \hat{H}_1^2 \bullet \mathbf{1} =
\mathcal{M}_{\mathrm{Trotter}}$ for periodic chains of length $L \ge 3$ (Eq. 17). -/
theorem trotterMarkovOp_eq_hadamard_expansion {L : ℕ} [NeZero L] (hL : 3 ≤ L) (J Δ : ℝ) :
    1 + fockHadamard (H₁Op J Δ L) (H₁Op J Δ L) - fockHadamard (H₁Op J Δ L ^ 2) 1 =
      trotterMarkovOp J Δ L := by
  rw [fockHadamard_H₁Op_self, fockHadamard_HJOp_self hL J, fockHadamard_HDeltaOp_self hL Δ,
    fockHadamard_H₁Op_sq_one, fockHadamard_HJOp_sq_one hL J, fockHadamard_HDeltaOp_sq_one hL Δ,
    trotterMarkovOp_def]
  simp only [Finset.sum_add_distrib, Finset.smul_sum, smul_add, add_smul, mul_add]
  abel_nf
  simp only [Finset.smul_sum, smul_mul_assoc, smul_assoc]
  abel_nf

end Papers.arxiv_2203_05439
