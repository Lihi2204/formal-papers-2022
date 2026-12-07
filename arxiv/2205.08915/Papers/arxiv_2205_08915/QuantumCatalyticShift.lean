module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrik Wilming, "Correlations in typicality
   and an affirmative solution to the exact catalytic entropy conjecture", arXiv:2205.08915
   (v1), https://arxiv.org/abs/2205.08915, DOI: https://doi.org/10.22331/q-2022-11-10-858.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_08915.QuantumSubadditivity

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Quantum Catalytic Shift Construction and Classical-to-Quantum Catalytic Lift

This module formalizes two constructions of exact finite-dimensional quantum catalysts and
bipartite unitaries from Henrik Wilming, *"Correlations in typicality and an affirmative solution
to the exact catalytic entropy conjecture"*, `arXiv:2205.08915v2`:

1. `exists_catalyst_unitary_of_marginal_quantumMajorizes`: direct quantum shift-catalyst reduction
   from multi-copy uniform-marginal quantum majorization to exact catalytic state conversion.
2. `exists_catalyst_unitary_of_classical_catalyst_perm`: lift of an exact classical catalytic
   permutation on eigenvalue distributions to a quantum catalytic unitary with diagonal catalyst.

## Main declarations

* `Papers.arxiv_2205_08915.exists_catalyst_unitary_of_marginal_quantumMajorizes`
* `Papers.arxiv_2205_08915.exists_catalyst_unitary_of_classical_catalyst_perm`

## Source correspondence

Read against `exact_solution_cec.tex` (`arXiv:2205.08915v2`):
* Line 178 (`[Wilming2021]` quantum shift-catalyst reduction from `\label{lemma:main}` to
  `Conjecture 1 [CEC]`): `exists_catalyst_unitary_of_marginal_quantumMajorizes`.
* Line 212 (implication from `\label{thm:classical}` to the quantum catalytic entropy conjecture):
  `exists_catalyst_unitary_of_classical_catalyst_perm`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Finset Function Matrix ProbabilityTheory
open scoped ComplexOrder Kronecker MatrixOrder

namespace Papers.arxiv_2205_08915

/-! ### 1. Unitary reindexing and shift-catalyst block structure -/

private def unitarySubmatrixEquiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (W : Matrix.unitaryGroup β ℂ) :
    Matrix.unitaryGroup α ℂ :=
  ⟨W.1.submatrix e e, by
    rw [Matrix.mem_unitaryGroup_iff]
    have hstar : star (W.1.submatrix e e) = (star W.1).submatrix e e := by ext i j; simp
    rw [hstar, Matrix.submatrix_mul_equiv, Unitary.mul_star_self_of_mem W.2]
    ext i j; simp [Matrix.one_apply, e.injective.eq_iff]⟩

private lemma unitarySubmatrixEquiv_conj {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (W : Matrix.unitaryGroup β ℂ) (M : Matrix α α ℂ) :
    (unitarySubmatrixEquiv e W).1 * M * star (unitarySubmatrixEquiv e W).1 =
      (W.1 * M.submatrix e.symm e.symm * star W.1).submatrix e e := by
  have hM : M = (M.submatrix e.symm e.symm).submatrix e e := by ext i j; simp
  have hstar : star (W.1.submatrix e e) = (star W.1).submatrix e e := by ext i j; simp
  dsimp only [unitarySubmatrixEquiv]; rw [hstar]; conv_lhs => rw [hM]
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

private def permUnitary {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm α) :
    Matrix.unitaryGroup α ℂ :=
  ⟨(1 : Matrix α α ℂ).submatrix π id, by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, submatrix_apply, id_eq, Matrix.one_apply]
    rw [Fintype.sum_eq_single (π i)]
    · simp [π.injective.eq_iff, eq_comm]
    · intro k hk; simp [hk.symm]⟩

private lemma permUnitary_conj {α : Type*} [Fintype α] [DecidableEq α] (π : Equiv.Perm α)
    (M : Matrix α α ℂ) : (permUnitary π).1 * M * star (permUnitary π).1 = M.submatrix π π := by
  ext i j; simp [permUnitary, Matrix.mul_apply, Matrix.one_apply]

private abbrev QShiftCat (d : Type*) (n m_w : ℕ) : Type _ :=
  Σ s : Fin m_w × Fin n, ({i : Fin n // i ≠ s.2} → d)
private abbrev WorkIdx (d : Type*) (n m_w : ℕ) : Type _ := (Fin n × Fin m_w) × (Fin n → d)

private def insertAt {d : Type*} {n : ℕ} (r : Fin n) (a : d)
    (y : {i : Fin n // i ≠ r} → d) (i : Fin n) : d :=
  if h : i = r then a else y ⟨i, h⟩

private lemma insertAt_eq_piSplitRight_symm {d : Type*} {n : ℕ} (r : Fin n) (a : d)
    (y : {i : Fin n // i ≠ r} → d) :
    insertAt r a y = (Matrix.piSplitRight r (fun _ : Fin n ↦ d)).symm (y, a) := by
  ext i; by_cases hi : i = r
  · subst hi; simp [insertAt]
  · rw [Matrix.piSplitRight_symm_apply_ne hi]; simp [insertAt, hi]

private def qShiftEquiv (d : Type*) (n m_w : ℕ) :
    d × QShiftCat d n m_w ≃ WorkIdx d n m_w where
  toFun := fun ⟨a, ⟨⟨k, r⟩, y⟩⟩ ↦ ((r, k), insertAt r a y)
  invFun := fun ⟨⟨r, k⟩, ω⟩ ↦ (ω r, ⟨(k, r), fun i ↦ ω i.1⟩)
  left_inv := fun ⟨a, ⟨⟨k, r⟩, y⟩⟩ ↦ by
    dsimp only
    have hy : (fun i : {i : Fin n // i ≠ r} ↦ insertAt r a y i.1) = y := by
      ext ⟨i, hi⟩; simp [insertAt, hi]
    rw [show insertAt r a y r = a by simp [insertAt], hy]
  right_inv := fun ⟨⟨r, _⟩, ω⟩ ↦ by
    dsimp only
    rw [show insertAt r (ω r) (fun i : {i : Fin n // i ≠ r} ↦ ω i.1) = ω by
      ext i; by_cases hi : i = r <;> simp [insertAt, hi]]

private def splitNe {d : Type*} {n : ℕ} (r : Fin n) :
    ({i : Fin n // i ≠ r} → d) ≃
      (({i : Fin n // i < r} → d) × ({i : Fin n // r < i} → d)) where
  toFun y := (fun i ↦ y ⟨i.1, i.2.ne⟩, fun i ↦ y ⟨i.1, i.2.ne'⟩)
  invFun p i :=
    if h : i.1 < r then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1, lt_of_le_of_ne (not_lt.mp h) i.2.symm⟩
  left_inv y := by ext i; by_cases h : i.1 < r <;> simp [h]
  right_inv := fun ⟨_, _⟩ ↦
    Prod.ext (funext fun i ↦ by simp [i.2]) (funext fun i ↦ by simp [not_lt.mpr i.2.le])

private def splitLe {d : Type*} {n : ℕ} (r : Fin n) :
    (Fin n → d) ≃ (({j : Fin n // j ≤ r} → d) × ({i : Fin n // r < i} → d)) where
  toFun ω := (fun j ↦ ω j.1, fun i ↦ ω i.1)
  invFun p j := if hj : j ≤ r then p.1 ⟨j, hj⟩ else p.2 ⟨j, not_le.mp hj⟩
  left_inv ω := by ext j; by_cases hj : j ≤ r <;> simp [hj]
  right_inv := fun ⟨_, _⟩ ↦
    Prod.ext (funext fun j ↦ by simp [j.2]) (funext fun j ↦ by simp [not_le.mpr j.2])

private def glueLe {d : Type*} {n : ℕ} (r : Fin n) (z : {j : Fin n // j ≤ r} → d)
    (y : {i : Fin n // i ≠ r} → d) (j : Fin n) : d :=
  if hj : j ≤ r then z ⟨j, hj⟩ else y ⟨j, (not_le.mp hj).ne'⟩
private def patchLe {d : Type*} {n : ℕ} (r : Fin n) (z : {j : Fin n // j ≤ r} → d)
    (ω : Fin n → d) (j : Fin n) : d := if hj : j ≤ r then z ⟨j, hj⟩ else ω j
private def patchLt {d : Type*} {n : ℕ} (s : Fin n) (u : {j : Fin n // j < s} → d)
    (ω : Fin n → d) (j : Fin n) : d := if hj : j < s then u ⟨j, hj⟩ else ω j

private def snocLe {d : Type*} {n : ℕ} (s : Fin n) :
    d × ({j : Fin n // j < s} → d) ≃ ({j : Fin n // j ≤ s} → d) where
  toFun := fun ⟨a, u⟩ ⟨j, hj⟩ ↦ if hjs : j = s then a else u ⟨j, lt_of_le_of_ne hj hjs⟩
  invFun z := (z ⟨s, le_rfl⟩, fun ⟨j, hj⟩ ↦ z ⟨j, hj.le⟩)
  left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (funext fun ⟨_, hj⟩ ↦ by simp [hj.ne])
  right_inv _ := funext fun ⟨j, _⟩ ↦ by
    by_cases hjs : j = s
    · subst hjs; simp
    · simp [hjs]

private def prevFin {n : ℕ} (hn : 0 < n) : Equiv.Perm (Fin n) where
  toFun s :=
    if s.val = 0 then ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    else ⟨s.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.isLt⟩
  invFun r := if hr : r.val + 1 < n then ⟨r.val + 1, hr⟩ else ⟨0, hn⟩
  left_inv s := by
    by_cases hs : s.val = 0
    · simp [hs, show ¬ (n - 1 + 1 < n) by omega, show (⟨0, hn⟩ : Fin n) = s from Fin.ext hs.symm]
    · have hlt : s.val - 1 + 1 < n := by omega
      simp [hs, hlt, show (⟨s.val - 1 + 1, hlt⟩ : Fin n) = s by ext; dsimp; omega]
  right_inv r := by
    by_cases hr : r.val + 1 < n
    · simp [hr]
    · simp [hr, show (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n) = r by
        ext; dsimp; have := r.isLt; omega]

private def prevPair {n m_w : ℕ} (hn : 0 < n) (p : Fin n × Fin m_w) : Fin n × Fin m_w :=
  (prevFin hn p.1, p.2)
private lemma prevPair_inj {n m_w : ℕ} (hn : 0 < n) {p₁ p₂ : Fin n × Fin m_w} :
    prevPair hn p₁ = prevPair hn p₂ ↔ p₁ = p₂ := by
  cases p₁; cases p₂; simp [prevPair, (prevFin hn).injective.eq_iff]

private lemma mul_prod_subtype_ne_complex {n : ℕ} (r : Fin n) (f : Fin n → ℂ) :
    f r * (∏ i : {i : Fin n // i ≠ r}, f i.1) = ∏ j : Fin n, f j := by
  rw [(Finset.prod_subtype (Finset.univ.erase r) (fun j ↦ by simp) f).symm,
    Finset.mul_prod_erase Finset.univ f (Finset.mem_univ r)]

private lemma prod_lt_eq_prod_ite_ne {n : ℕ} (r : Fin n) (g : {i : Fin n // i ≠ r} → ℂ) :
    (∏ j : {i : Fin n // i < r}, g ⟨j.1, j.2.ne⟩) =
      ∏ i : {i : Fin n // i ≠ r}, if i.1 < r then g i else 1 := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  refine Finset.prod_bij (fun (j : {i : Fin n // i < r}) _ ↦ (⟨j.1, j.2.ne⟩ : {i : Fin n // i ≠ r}))
    (fun j _ ↦ by simp [j.2]) (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by simpa using h)
    (fun ⟨i, _⟩ hi ↦ ?_) (fun _ _ ↦ rfl)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩

private lemma prod_lt_insertAt {d : Type*} {n : ℕ} (s : Fin n) (ρ : Matrix d d ℂ) (a₁ a₂ : d)
    (y₁ y₂ : {i : Fin n // i ≠ s} → d) :
    (∏ j : Fin n, if j < s then ρ (insertAt s a₁ y₁ j) (insertAt s a₂ y₂ j) else 1) =
      ∏ i : {i : Fin n // i ≠ s}, if i.1 < s then ρ (y₁ i) (y₂ i) else 1 := by
  let f : Fin n → ℂ := fun j ↦ if j < s then ρ (insertAt s a₁ y₁ j) (insertAt s a₂ y₂ j) else 1
  rw [← mul_prod_subtype_ne_complex s f, show f s = 1 by simp [f], one_mul]
  exact Finset.prod_congr rfl fun ⟨i, hi⟩ _ ↦ by simp [f, insertAt, hi]

section QuantumShiftFintype

variable {d : Type*} [Fintype d] {n m_w : ℕ}

private def catBlock (ρ : Matrix d d ℂ) (Ψ : Matrix (Fin n → d) (Fin n → d) ℂ) (r : Fin n) :
    Matrix ({i : Fin n // i ≠ r} → d) ({i : Fin n // i ≠ r} → d) ℂ :=
  ((Matrix.piKronecker fun _ : {i : Fin n // i < r} ↦ ρ) ⊗ₖ
    (Ψ.submatrix (splitLe r).symm (splitLe r).symm).partialTraceLeft).submatrix
    (splitNe r) (splitNe r)

private lemma posSemidef_catBlock {ρ : Matrix d d ℂ} {Ψ : Matrix (Fin n → d) (Fin n → d) ℂ}
    (hρ : ρ.PosSemidef) (hΨ : Ψ.PosSemidef) (r : Fin n) : (catBlock ρ Ψ r).PosSemidef :=
  ((Matrix.PosSemidef.piKronecker fun _ ↦ hρ).kronecker
    ((hΨ.submatrix (splitLe r).symm).partialTraceLeft)).submatrix (splitNe r)

private lemma catBlock_apply (ρ : Matrix d d ℂ) (Ψ : Matrix (Fin n → d) (Fin n → d) ℂ)
    (r : Fin n) (y₁ y₂ : {i : Fin n // i ≠ r} → d) :
    catBlock ρ Ψ r y₁ y₂ =
      (∏ i : {i : Fin n // i ≠ r}, if i.1 < r then ρ (y₁ i) (y₂ i) else 1) *
        ∑ z : {j : Fin n // j ≤ r} → d, Ψ (glueLe r z y₁) (glueLe r z y₂) := by
  simp only [catBlock, submatrix_apply, Matrix.kroneckerMap_apply, Matrix.piKronecker_apply,
    Matrix.partialTraceLeft_apply]
  exact congrArg (· * _) (prod_lt_eq_prod_ite_ne r fun i ↦ ρ (y₁ i) (y₂ i))

private def omegaIn (ρ : Matrix d d ℂ) (Ψ : Matrix (Fin n → d) (Fin n → d) ℂ) (r : Fin n) :
    Matrix (Fin n → d) (Fin n → d) ℂ :=
  Matrix.of fun ω₁ ω₂ ↦ (∏ j : Fin n, if j ≤ r then ρ (ω₁ j) (ω₂ j) else 1) *
    ∑ z : {j : Fin n // j ≤ r} → d, Ψ (patchLe r z ω₁) (patchLe r z ω₂)
private def omegaOut (ρ : Matrix d d ℂ) (Ψ : Matrix (Fin n → d) (Fin n → d) ℂ) (s : Fin n) :
    Matrix (Fin n → d) (Fin n → d) ℂ :=
  Matrix.of fun ω₁ ω₂ ↦ (∏ j : Fin n, if j < s then ρ (ω₁ j) (ω₂ j) else 1) *
    ∑ u : {j : Fin n // j < s} → d, Ψ (patchLt s u ω₁) (patchLt s u ω₂)

private lemma omegaIn_last (hn : 0 < n) (ρ : Matrix d d ℂ)
    {Ψ : Matrix (Fin n → d) (Fin n → d) ℂ} (hΨ_tr : Ψ.trace = 1) :
    omegaIn ρ Ψ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = tensorPower n ρ := by
  set r_last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hle (j : Fin n) : j ≤ r_last := Fin.le_def.mpr (by dsimp [r_last]; have := j.isLt; omega)
  let eLast : (Fin n → d) ≃ ({j : Fin n // j ≤ r_last} → d) :=
    ⟨fun τ j ↦ τ j.1, fun z j ↦ z ⟨j, hle j⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  ext ω₁ ω₂
  simp only [omegaIn, of_apply, hle, ↓reduceIte, tensorPower_def, Matrix.piKronecker_apply]
  have hp (z : {j : Fin n // j ≤ r_last} → d) (ω : Fin n → d) : patchLe r_last z ω = eLast.symm z :=
    funext fun j ↦ by simp [patchLe, hle j, eLast]
  simp_rw [hp]
  have hsum : (∑ z : {j : Fin n // j ≤ r_last} → d, Ψ (eLast.symm z) (eLast.symm z)) = 1 := by
    erw [Equiv.sum_comp eLast.symm (fun τ ↦ Ψ τ τ)]; exact hΨ_tr
  rw [hsum, mul_one]

private lemma omegaOut_zero (ρ : Matrix d d ℂ) (Ψ : Matrix (Fin n → d) (Fin n → d) ℂ)
    {s : Fin n} (hs0 : s.val = 0) : omegaOut ρ Ψ s = Ψ := by
  have hnot_lt (j : Fin n) : ¬ (j < s) := by rw [Fin.lt_def, hs0]; exact Nat.not_lt_zero j.val
  let u₀ : {j : Fin n // j < s} → d := fun j ↦ (hnot_lt j.1 j.2).elim
  ext ω₁ ω₂; simp only [omegaOut, of_apply, hnot_lt, ↓reduceIte, Finset.prod_const_one, one_mul]
  rw [Finset.sum_eq_single u₀]
  · have hp (ω : Fin n → d) : patchLt s u₀ ω = ω := funext fun j ↦ by simp [patchLt, hnot_lt j]
    rw [hp ω₁, hp ω₂]
  · intro _ _ hu; exact absurd (funext fun j ↦ (hnot_lt j.1 j.2).elim) hu
  · intro hu₀; exact absurd (Finset.mem_univ u₀) hu₀

private lemma omegaOut_of_ne_zero (ρ : Matrix d d ℂ) (Ψ : Matrix (Fin n → d) (Fin n → d) ℂ)
    {s : Fin n} (hs0 : s.val ≠ 0) :
    omegaOut ρ Ψ s = omegaIn ρ Ψ ⟨s.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.isLt⟩ := by
  set s_prev : Fin n := ⟨s.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.isLt⟩
  have hiff (j : Fin n) : j < s ↔ j ≤ s_prev := by simp only [Fin.lt_def, Fin.le_def, s_prev]; omega
  let eArr : ({j : Fin n // j < s} → d) ≃ ({j : Fin n // j ≤ s_prev} → d) :=
    Equiv.arrowCongr (Equiv.subtypeEquivRight hiff) (Equiv.refl d)
  ext ω₁ ω₂; simp only [omegaOut, omegaIn, of_apply, hiff]; congr 1
  refine Fintype.sum_equiv eArr _ _ fun u ↦ ?_
  have hp (ω : Fin n → d) : patchLt s u ω = patchLe s_prev (eArr u) ω := funext fun j ↦ by
    by_cases hj : j < s
    · simp only [patchLt, patchLe, hj, (hiff j).mp hj, ↓reduceDIte]; rfl
    · simp [patchLt, patchLe, hj, show ¬ (j ≤ s_prev) from fun h ↦ hj ((hiff j).mpr h)]
  rw [hp ω₁, hp ω₂]

private lemma sum_omegaOut_eq_marginal {ρ : Matrix d d ℂ} (hρ_tr : ρ.trace = 1)
    (Ψ : Matrix (Fin n → d) (Fin n → d) ℂ) (s : Fin n) (a₁ a₂ : d) :
    (∑ y : {i : Fin n // i ≠ s} → d, omegaOut ρ Ψ s (insertAt s a₁ y) (insertAt s a₂ y)) =
      Matrix.marginal s Ψ a₁ a₂ := by
  erw [← Equiv.sum_comp (splitNe s).symm, Fintype.sum_prod_type]
  have hpatch (u y_lt : {j : Fin n // j < s} → d) (y_gt : {i : Fin n // s < i} → d) (a : d) :
      patchLt s u (insertAt s a ((splitNe s).symm (y_lt, y_gt))) =
        insertAt s a ((splitNe s).symm (u, y_gt)) := funext fun j ↦ by
    by_cases hlt : j < s
    · simp [patchLt, insertAt, hlt, hlt.ne, splitNe]
    · by_cases hjs : j = s
      · subst hjs; simp [patchLt, insertAt]
      · simp [patchLt, insertAt, hlt, hjs, splitNe]
  have hcollapse (y_lt : {i : Fin n // i < s} → d) :
      (∑ y_gt : {i : Fin n // s < i} → d,
        omegaOut ρ Ψ s (insertAt s a₁ ((splitNe s).symm (y_lt, y_gt)))
          (insertAt s a₂ ((splitNe s).symm (y_lt, y_gt)))) =
      (∏ i : {i : Fin n // i < s}, ρ (y_lt i) (y_lt i)) *
        ∑ y_gt, ∑ u, Ψ (insertAt s a₁ ((splitNe s).symm (u, y_gt)))
          (insertAt s a₂ ((splitNe s).symm (u, y_gt))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y_gt _ ↦ ?_
    simp only [omegaOut, of_apply, prod_lt_insertAt, hpatch]
    rw [← prod_lt_eq_prod_ite_ne]
    exact congrArg (· * _) (Finset.prod_congr rfl fun i _ ↦ by simp [splitNe, i.2])
  have hsum_ylt : (∑ y_lt : {i : Fin n // i < s} → d,
      ∏ i : {i : Fin n // i < s}, ρ (y_lt i) (y_lt i)) = 1 := by
    have htr := Matrix.trace_piKronecker (fun _ : {i : Fin n // i < s} ↦ ρ)
    have hρ1 : ∑ a : d, ρ a a = 1 := hρ_tr
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.piKronecker_apply] at htr
    rw [htr]; exact Finset.prod_eq_one fun _ _ ↦ hρ1
  simp_rw [hcollapse, ← Finset.sum_mul, hsum_ylt, one_mul]
  rw [Finset.sum_comm, Matrix.marginal_apply]
  refine (Fintype.sum_prod_type
    fun p : ({j : Fin n // j < s} → d) × ({i : Fin n // s < i} → d) ↦
      Ψ (insertAt s a₁ ((splitNe s).symm p))
        (insertAt s a₂ ((splitNe s).symm p))).symm.trans ?_
  refine Fintype.sum_equiv (splitNe s).symm _ _ fun _ ↦ ?_
  rw [insertAt_eq_piSplitRight_symm, insertAt_eq_piSplitRight_symm]

private def shiftCatState (ρ : Matrix d d ℂ) (w : Fin m_w → ℝ)
    (Ψ : Fin m_w → Matrix (Fin n → d) (Fin n → d) ℂ) :
    Matrix (QShiftCat d n m_w) (QShiftCat d n m_w) ℂ :=
  Matrix.blockDiagonal' fun s : Fin m_w × Fin n ↦ ((n : ℝ)⁻¹ * w s.1) • catBlock ρ (Ψ s.1) s.2

private lemma posSemidef_shiftCatState {ρ : Matrix d d ℂ} {w : Fin m_w → ℝ}
    {Ψ : Fin m_w → Matrix (Fin n → d) (Fin n → d) ℂ}
    (hρ : ρ.PosSemidef) (hw : ∀ k, 0 ≤ w k) (hΨ : ∀ k, (Ψ k).PosSemidef) :
    (shiftCatState ρ w Ψ).PosSemidef := by
  let B : ∀ s : Fin m_w × Fin n, Matrix ({i : Fin n // i ≠ s.2} → d)
      ({i : Fin n // i ≠ s.2} → d) ℂ :=
    fun s ↦ ((n : ℝ)⁻¹ * w s.1) • catBlock ρ (Ψ s.1) s.2
  have hB (s : Fin m_w × Fin n) : (B s).PosSemidef :=
    (posSemidef_catBlock hρ (hΨ s.1) s.2).smul
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (hw s.1))
  dsimp only [shiftCatState]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · ext ⟨s₁, y₁⟩ ⟨s₂, y₂⟩; by_cases hs : s₁ = s₂
    · subst hs; rw [conjTranspose_apply, Matrix.blockDiagonal'_apply_eq,
        Matrix.blockDiagonal'_apply_eq]; exact congr_fun₂ (hB s₁).isHermitian y₁ y₂
    · rw [conjTranspose_apply, Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hs),
        Matrix.blockDiagonal'_apply_ne _ _ _ hs, star_zero]
  · change 0 ≤ ∑ u : QShiftCat d n m_w, star (x u) *
        ∑ v : QShiftCat d n m_w, Matrix.blockDiagonal' B u v * x v
    erw [Fintype.sum_sigma]; refine Finset.sum_nonneg fun s _ ↦ ?_
    have hrow (y₁ : {i : Fin n // i ≠ s.2} → d) :
        (∑ v : QShiftCat d n m_w, Matrix.blockDiagonal' B ⟨s, y₁⟩ v * x v) =
          (B s *ᵥ fun y₂ ↦ x ⟨s, y₂⟩) y₁ := by
      erw [Fintype.sum_sigma]; rw [Finset.sum_eq_single s]
      · exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.blockDiagonal'_apply_eq]
      · intro s' _ hs'
        exact Finset.sum_eq_zero fun _ _ ↦ by
          rw [Matrix.blockDiagonal'_apply_ne _ _ _ hs'.symm, zero_mul]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    simp_rw [hrow]
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hB s)).2 (fun y ↦ x ⟨s, y⟩)

private lemma inputWork_apply (ρ : Matrix d d ℂ) (w : Fin m_w → ℝ)
    (Ψ : Fin m_w → Matrix (Fin n → d) (Fin n → d) ℂ)
    (p₁ p₂ : Fin n × Fin m_w) (ω₁ ω₂ : Fin n → d) :
    ((ρ ⊗ₖ shiftCatState ρ w Ψ).submatrix
        (qShiftEquiv d n m_w).symm (qShiftEquiv d n m_w).symm) (p₁, ω₁) (p₂, ω₂) =
      if p₁ = p₂ then (((n : ℝ)⁻¹ * w p₁.2) • omegaIn ρ (Ψ p₁.2) p₁.1) ω₁ ω₂ else 0 := by
  rcases p₁ with ⟨r₁, k₁⟩; rcases p₂ with ⟨r₂, k₂⟩
  simp only [submatrix_apply, qShiftEquiv, Equiv.coe_fn_symm_mk, Matrix.kroneckerMap_apply,
    shiftCatState]
  by_cases h : (r₁, k₁) = (r₂, k₂)
  · injection h with hr hk; subst hr hk
    simp only [↓reduceIte, Matrix.blockDiagonal'_apply_eq, Matrix.smul_apply, catBlock_apply,
      omegaIn, of_apply, Complex.real_smul]
    have hprod : ρ (ω₁ r₁) (ω₂ r₁) *
          (∏ i : {i : Fin n // i ≠ r₁}, if i.1 < r₁ then ρ (ω₁ i.1) (ω₂ i.1) else 1) =
        ∏ j : Fin n, if j ≤ r₁ then ρ (ω₁ j) (ω₂ j) else 1 := by
      let f : Fin n → ℂ := fun j ↦ if j ≤ r₁ then ρ (ω₁ j) (ω₂ j) else 1
      have hfne (i : {i : Fin n // i ≠ r₁}) :
          (if i.1 < r₁ then ρ (ω₁ i.1) (ω₂ i.1) else 1) = f i.1 := by
        simp [f, lt_iff_le_and_ne, i.2]
      rw [show ρ (ω₁ r₁) (ω₂ r₁) = f r₁ by simp [f], Finset.prod_congr rfl fun i _ ↦ hfne i]
      exact mul_prod_subtype_ne_complex r₁ f
    have hgl (z : {j : Fin n // j ≤ r₁} → d) (ω : Fin n → d) :
        glueLe r₁ z (fun i : {i : Fin n // i ≠ r₁} ↦ ω i.1) = patchLe r₁ z ω := by
      ext j; by_cases hj : j ≤ r₁ <;> simp [glueLe, patchLe, hj]
    simp_rw [hgl, ← hprod]; ring
  · have hswap : ((k₁, r₁) : Fin m_w × Fin n) ≠ (k₂, r₂) := fun heq ↦
      h (Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
    simp only [h, ↓reduceIte]
    erw [Matrix.blockDiagonal'_apply_ne _ _ _ hswap]; exact mul_zero _

end QuantumShiftFintype

/-! ### 2. Quantum shift unitary and exact marginal equations -/

section QuantumShiftConstruction

variable {d : Type*} [Fintype d] [DecidableEq d] {n m_w : ℕ}

private def ctrlBlock (hn : 0 < n) (U_fam : Fin m_w → Matrix.unitaryGroup (Fin n → d) ℂ)
    (q : Fin n × Fin m_w) : Matrix.unitaryGroup (Fin n → d) ℂ :=
  if q.1 = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ then U_fam q.2 else 1

private def workUnitary (hn : 0 < n) (U_fam : Fin m_w → Matrix.unitaryGroup (Fin n → d) ℂ) :
    Matrix.unitaryGroup (WorkIdx d n m_w) ℂ :=
  ⟨Matrix.of fun ⟨p, ω₁⟩ ⟨q, ω₂⟩ ↦
      if prevPair hn p = q then (ctrlBlock hn U_fam q).1 ω₁ ω₂ else 0, by
    rw [Matrix.mem_unitaryGroup_iff]; ext ⟨p₁, ω₁⟩ ⟨p₂, ω₂⟩
    rw [Matrix.mul_apply]; erw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (prevPair hn p₁)]
    · simp only [Matrix.star_apply, of_apply, ↓reduceIte]
      by_cases hp : p₁ = p₂
      · subst hp; simp only [↓reduceIte]
        change ((ctrlBlock hn U_fam (prevPair hn p₁)).1 *
          star (ctrlBlock hn U_fam (prevPair hn p₁)).1) ω₁ ω₂ = _
        rw [Unitary.mul_star_self_of_mem (ctrlBlock hn U_fam (prevPair hn p₁)).2]
        simp [Matrix.one_apply]
      · have hp2 : prevPair hn p₂ ≠ prevPair hn p₁ := mt (prevPair_inj hn).mp (Ne.symm hp)
        have hne : ((p₁, ω₁) : WorkIdx d n m_w) ≠ (p₂, ω₂) := fun h ↦ hp (congrArg Prod.fst h)
        simp [hp2, hne]
    · intro _ _ hq; exact Finset.sum_eq_zero fun _ _ ↦ by simp [of_apply, hq.symm]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

private def qShiftUnitary (hn : 0 < n) (U_fam : Fin m_w → Matrix.unitaryGroup (Fin n → d) ℂ) :
    Matrix.unitaryGroup (d × QShiftCat d n m_w) ℂ :=
  unitarySubmatrixEquiv (qShiftEquiv d n m_w) (workUnitary hn U_fam)

private lemma qShiftOutput_apply (hn : 0 < n) (ρ : Matrix d d ℂ) (w : Fin m_w → ℝ)
    (U_fam : Fin m_w → Matrix.unitaryGroup (Fin n → d) ℂ)
    (Ψ : Fin m_w → Matrix (Fin n → d) (Fin n → d) ℂ)
    (hΨ_def : ∀ k, Ψ k = (U_fam k).1 * tensorPower n ρ * star (U_fam k).1)
    (hΨ_tr : ∀ k, (Ψ k).trace = 1) (a₁ a₂ : d) (c₁ c₂ : QShiftCat d n m_w) :
    ((qShiftUnitary hn U_fam).1 * (ρ ⊗ₖ shiftCatState ρ w Ψ) *
        star (qShiftUnitary hn U_fam).1) (a₁, c₁) (a₂, c₂) =
      if c₁.1 = c₂.1 then
        (((n : ℝ)⁻¹ * w c₁.1.1) • omegaOut ρ (Ψ c₁.1.1) c₁.1.2)
          (insertAt c₁.1.2 a₁ c₁.2) (insertAt c₂.1.2 a₂ c₂.2)
      else 0 := by
  rcases c₁ with ⟨⟨k₁, s₁⟩, y₁⟩; rcases c₂ with ⟨⟨k₂, s₂⟩, y₂⟩
  dsimp only [qShiftUnitary]; rw [unitarySubmatrixEquiv_conj]
  set p₁ : Fin n × Fin m_w := (s₁, k₁); set p₂ : Fin n × Fin m_w := (s₂, k₂)
  set ω₁ := insertAt s₁ a₁ y₁; set ω₂ := insertAt s₂ a₂ y₂
  change ((workUnitary hn U_fam).1 *
      (ρ ⊗ₖ shiftCatState ρ w Ψ).submatrix
        (qShiftEquiv d n m_w).symm (qShiftEquiv d n m_w).symm *
      star (workUnitary hn U_fam).1) (p₁, ω₁) (p₂, ω₂) = _
  rw [Matrix.mul_apply]; erw [Fintype.sum_prod_type]
  have hinner (q' : Fin n × Fin m_w) (ω' : Fin n → d) :
      (∑ x : WorkIdx d n m_w, (workUnitary hn U_fam).1 (p₁, ω₁) x *
        ((ρ ⊗ₖ shiftCatState ρ w Ψ).submatrix
          (qShiftEquiv d n m_w).symm (qShiftEquiv d n m_w).symm) x (q', ω')) =
      if prevPair hn p₁ = q' then
        ∑ ω : Fin n → d, (ctrlBlock hn U_fam (prevPair hn p₁)).1 ω₁ ω *
          (((n : ℝ)⁻¹ * w k₁) • omegaIn ρ (Ψ k₁) (prevFin hn s₁)) ω ω'
      else 0 := by
    erw [Fintype.sum_prod_type]; rw [Finset.sum_eq_single (prevPair hn p₁)]
    · simp only [workUnitary, of_apply, ↓reduceIte, inputWork_apply]
      by_cases h : prevPair hn p₁ = q'
      · subst h; simp [p₁, prevPair]
      · simp [h]
    · intro _ _ hq; exact Finset.sum_eq_zero fun _ _ ↦ by simp [workUnitary, hq.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [Matrix.mul_apply, hinner]; rw [Finset.sum_eq_single (prevPair hn p₁)]
  · simp only [↓reduceIte, workUnitary, Matrix.star_apply, of_apply]
    by_cases h : (k₁, s₁) = (k₂, s₂)
    · injection h with hk hs; subst hk hs
      have hblk : (ctrlBlock hn U_fam (prevPair hn p₁)).1 *
          omegaIn ρ (Ψ k₁) (prevFin hn s₁) * star (ctrlBlock hn U_fam (prevPair hn p₁)).1 =
          omegaOut ρ (Ψ k₁) s₁ := by
        by_cases hs0 : s₁.val = 0
        · have hp0 : prevFin hn s₁ = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by simp [prevFin, hs0]
          simp only [ctrlBlock, prevPair, p₁, hp0, ↓reduceIte, omegaIn_last hn ρ (hΨ_tr k₁),
            ← hΨ_def k₁, omegaOut_zero ρ (Ψ k₁) hs0]
        · set s_prev : Fin n := ⟨s₁.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) s₁.isLt⟩
          have hne_last : s_prev ≠ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
            intro heq; have hv := congrArg Fin.val heq; dsimp [s_prev] at hv; have := s₁.isLt; omega
          have hps : prevFin hn s₁ = s_prev := by simp [prevFin, hs0, s_prev]
          simp only [ctrlBlock, prevPair, p₁, hps, hne_last, ↓reduceIte, Submonoid.coe_one,
            star_one, Matrix.one_mul, Matrix.mul_one, omegaOut_of_ne_zero ρ (Ψ k₁) hs0]
          rfl
      simp only [p₁, p₂, ← hblk, ↓reduceIte, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.star_apply, Complex.real_smul, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    · have hp2 : prevPair hn p₂ ≠ prevPair hn p₁ := mt (prevPair_inj hn).mp fun heq ↦
        h (Prod.ext (congrArg Prod.snd heq.symm) (congrArg Prod.fst heq.symm))
      simp [h, hp2]
  · intro _ _ hq; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hq.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma partialTraceLeft_qShiftOutput (hn : 0 < n) (ρ : Matrix d d ℂ) (w : Fin m_w → ℝ)
    (U_fam : Fin m_w → Matrix.unitaryGroup (Fin n → d) ℂ)
    (Ψ : Fin m_w → Matrix (Fin n → d) (Fin n → d) ℂ)
    (hΨ_def : ∀ k, Ψ k = (U_fam k).1 * tensorPower n ρ * star (U_fam k).1)
    (hΨ_tr : ∀ k, (Ψ k).trace = 1) :
    ((qShiftUnitary hn U_fam).1 * (ρ ⊗ₖ shiftCatState ρ w Ψ) *
        star (qShiftUnitary hn U_fam).1).partialTraceLeft = shiftCatState ρ w Ψ := by
  ext ⟨p₁, y₁⟩ ⟨p₂, y₂⟩; rw [Matrix.partialTraceLeft_apply]
  simp_rw [qShiftOutput_apply hn ρ w U_fam Ψ hΨ_def hΨ_tr _ _ ⟨p₁, y₁⟩ ⟨p₂, y₂⟩]
  by_cases hp : p₁ = p₂
  · subst hp; rcases p₁ with ⟨k, s⟩
    simp only [↓reduceIte, shiftCatState, Matrix.blockDiagonal'_apply_eq, Matrix.smul_apply,
      omegaOut, of_apply, catBlock_apply, Complex.real_smul, ← Finset.mul_sum, prod_lt_insertAt]
    congr 2
    refine (Fintype.sum_prod_type fun p : d × ({j : Fin n // j < s} → d) ↦
      Ψ k (patchLt s p.2 (insertAt s p.1 y₁)) (patchLt s p.2 (insertAt s p.1 y₂))).symm.trans ?_
    refine Fintype.sum_equiv (snocLe s) _ _ fun ⟨a, u⟩ ↦ ?_
    have hgl (y : {i : Fin n // i ≠ s} → d) :
        patchLt s u (insertAt s a y) = glueLe s (snocLe s (a, u)) y := funext fun j ↦ by
      by_cases hlt : j < s
      · simp [patchLt, glueLe, snocLe, hlt, hlt.le, hlt.ne]
      · by_cases hjs : j = s
        · subst hjs; simp [patchLt, glueLe, snocLe, insertAt]
        · simp [patchLt, glueLe, insertAt, hlt, hjs,
            show ¬ (j ≤ s) from fun hle ↦ hlt (lt_of_le_of_ne hle hjs)]
    rw [hgl y₁, hgl y₂]
  · simp [hp, shiftCatState, Matrix.blockDiagonal'_apply_ne]

private lemma partialTraceRight_qShiftOutput (hn : 0 < n) {ρ ρ' : Matrix d d ℂ}
    {ρ'_n : Matrix (Fin n → d) (Fin n → d) ℂ} (hρ_tr : ρ.trace = 1) (w : Fin m_w → ℝ)
    (U_fam : Fin m_w → Matrix.unitaryGroup (Fin n → d) ℂ)
    (Ψ : Fin m_w → Matrix (Fin n → d) (Fin n → d) ℂ)
    (hΨ_def : ∀ k, Ψ k = (U_fam k).1 * tensorPower n ρ * star (U_fam k).1)
    (hΨ_tr : ∀ k, (Ψ k).trace = 1) (hρ'_n : ρ'_n = ∑ k : Fin m_w, w k • Ψ k)
    (hmarg : ∀ s : Fin n, Matrix.marginal s ρ'_n = ρ') :
    ((qShiftUnitary hn U_fam).1 * (ρ ⊗ₖ shiftCatState ρ w Ψ) *
        star (qShiftUnitary hn U_fam).1).partialTraceRight = ρ' := by
  ext a₁ a₂; rw [Matrix.partialTraceRight_apply]; erw [Fintype.sum_sigma]
  have hinner (p : Fin m_w × Fin n) :
      (∑ y : {i : Fin n // i ≠ p.2} → d,
        ((qShiftUnitary hn U_fam).1 * (ρ ⊗ₖ shiftCatState ρ w Ψ) *
          star (qShiftUnitary hn U_fam).1) (a₁, ⟨p, y⟩) (a₂, ⟨p, y⟩)) =
      (((n : ℝ)⁻¹ * w p.1 : ℝ) : ℂ) * Matrix.marginal p.2 (Ψ p.1) a₁ a₂ := by
    simp_rw [qShiftOutput_apply hn ρ w U_fam Ψ hΨ_def hΨ_tr a₁ a₂ ⟨p, _⟩ ⟨p, _⟩, ite_true,
      Matrix.smul_apply, Complex.real_smul, ← Finset.mul_sum, sum_omegaOut_eq_marginal hρ_tr]
  simp_rw [hinner]; rw [Fintype.sum_prod_type, Finset.sum_comm]
  have heach_s (s : Fin n) :
      (∑ k : Fin m_w, (((n : ℝ)⁻¹ * w k : ℝ) : ℂ) * Matrix.marginal s (Ψ k) a₁ a₂) =
        ((n : ℝ)⁻¹ : ℂ) * ρ' a₁ a₂ := by
    have hlin : Matrix.marginal s ρ'_n = ∑ k : Fin m_w, w k • Matrix.marginal s (Ψ k) := by
      rw [hρ'_n]; ext b₁ b₂
      simp only [Matrix.marginal_apply, Matrix.sum_apply, Matrix.smul_apply]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [Finset.smul_sum]
    have hval := congr_fun₂ (hmarg s) a₁ a₂; rw [hlin] at hval
    simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul] at hval
    rw [← hval, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
  simp_rw [heach_s]
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; rw [← mul_assoc, mul_inv_cancel₀ hnC, one_mul]

/-- Direct quantum shift-catalyst construction: if `0 < n`, `ρ, ρ'` are density matrices on `d`,
`QuantumMajorizes (tensorPower n ρ) ρ'_n`, and every single-site marginal of `ρ'_n` equals `ρ'`,
then there exist a positive dimension `m`, a catalyst density matrix `σ : Matrix (Fin m) (Fin m) ℂ`,
and a bipartite unitary `U : Matrix.unitaryGroup (d × Fin m) ℂ` such that
`(U.1 * (ρ ⊗ₖ σ) * star U.1).partialTraceLeft = σ` and
`(U.1 * (ρ ⊗ₖ σ) * star U.1).partialTraceRight = ρ'`. -/
theorem exists_catalyst_unitary_of_marginal_quantumMajorizes
    {ρ ρ' : Matrix d d ℂ} {ρ'_n : Matrix (Fin n → d) (Fin n → d) ℂ}
    (hn : 0 < n) (hρ : ρ.IsDensityMatrix) (hρ' : ρ'.IsDensityMatrix)
    (hmaj : QuantumMajorizes (tensorPower n ρ) ρ'_n)
    (hmarg : ∀ i : Fin n, Matrix.marginal i ρ'_n = ρ') :
    ∃ (m : ℕ) (σ : Matrix (Fin m) (Fin m) ℂ) (U : Matrix.unitaryGroup (d × Fin m) ℂ),
      0 < m ∧ σ.IsDensityMatrix ∧
        (U.1 * (ρ ⊗ₖ σ) * star U.1).partialTraceLeft = σ ∧
        (U.1 * (ρ ⊗ₖ σ) * star U.1).partialTraceRight = ρ' := by
  obtain ⟨m_w, w, U_fam, _, hw, hρ'_n⟩ := quantumMajorizes_iff_exists_unitary_weights.mp hmaj
  let Ψ : Fin m_w → Matrix (Fin n → d) (Fin n → d) ℂ :=
    fun k ↦ (U_fam k).1 * tensorPower n ρ * star (U_fam k).1
  have hΨ_dens (k : Fin m_w) : (Ψ k).IsDensityMatrix :=
    ((unitarilyEquiv_def _ _).mpr ⟨U_fam k, rfl⟩).isDensityMatrix (isDensityMatrix_tensorPower hρ)
  set σ₀ := shiftCatState ρ w Ψ
  set U₀ := qShiftUnitary hn U_fam
  have hleft₀ : (U₀.1 * (ρ ⊗ₖ σ₀) * star U₀.1).partialTraceLeft = σ₀ :=
    partialTraceLeft_qShiftOutput hn ρ w U_fam Ψ (fun _ ↦ rfl) (fun k ↦ (hΨ_dens k).trace)
  have hright₀ : (U₀.1 * (ρ ⊗ₖ σ₀) * star U₀.1).partialTraceRight = ρ' :=
    partialTraceRight_qShiftOutput hn hρ.trace w U_fam Ψ (fun _ ↦ rfl)
      (fun k ↦ (hΨ_dens k).trace) hρ'_n hmarg
  have hσ₀_tr : σ₀.trace = 1 :=
    (congrArg Matrix.trace hleft₀.symm).trans <| (Matrix.trace_partialTraceLeft _).trans <|
      (Matrix.trace_partialTraceRight _).symm.trans
        ((congrArg Matrix.trace hright₀).trans hρ'.trace)
  have hσ₀ : σ₀.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
    ⟨posSemidef_shiftCatState hρ.posSemidef hw.nonneg (fun k ↦ (hΨ_dens k).posSemidef), hσ₀_tr⟩
  let m := Fintype.card (QShiftCat d n m_w)
  let eFin : QShiftCat d n m_w ≃ Fin m := Fintype.equivFin (QShiftCat d n m_w)
  let eProd : d × QShiftCat d n m_w ≃ d × Fin m := (Equiv.refl d).prodCongr eFin
  let σ : Matrix (Fin m) (Fin m) ℂ := σ₀.submatrix eFin.symm eFin.symm
  let U : Matrix.unitaryGroup (d × Fin m) ℂ := unitarySubmatrixEquiv eProd.symm U₀
  have hσ : σ.IsDensityMatrix := (Matrix.isDensityMatrix_submatrix_equiv eFin.symm).mpr hσ₀
  have hconj : U.1 * (ρ ⊗ₖ σ) * star U.1 =
      (U₀.1 * (ρ ⊗ₖ σ₀) * star U₀.1).submatrix eProd.symm eProd.symm := by
    dsimp only [U]; rw [unitarySubmatrixEquiv_conj]
    have hkron : (ρ ⊗ₖ σ).submatrix eProd.symm.symm eProd.symm.symm = ρ ⊗ₖ σ₀ := by
      ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩; simp [σ, eProd, Matrix.kroneckerMap_apply]
    rw [hkron]
  refine ⟨m, σ, U, Fin.pos hσ.nonempty.some, hσ, ?_, ?_⟩
  · ext j₁ j₂; rw [hconj, Matrix.partialTraceLeft_apply]
    trans (U₀.1 * (ρ ⊗ₖ σ₀) * star U₀.1).partialTraceLeft (eFin.symm j₁) (eFin.symm j₂)
    · rw [Matrix.partialTraceLeft_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [eProd]
    · rw [hleft₀]; simp [σ]
  · ext a₁ a₂; rw [hconj, Matrix.partialTraceRight_apply]
    trans (U₀.1 * (ρ ⊗ₖ σ₀) * star U₀.1).partialTraceRight a₁ a₂
    · rw [Matrix.partialTraceRight_apply]
      exact Fintype.sum_equiv eFin.symm _ _ fun _ ↦ by simp [eProd]
    · rw [hright₀]

end QuantumShiftConstruction

/-! ### 3. Classical-to-quantum catalytic lift via spectral diagonalization -/

section ClassicalToQuantumLift

private def kroneckerOneUnitary {d β : Type*} [Fintype d] [DecidableEq d]
    [Fintype β] [DecidableEq β] (V : Matrix.unitaryGroup d ℂ) :
    Matrix.unitaryGroup (d × β) ℂ :=
  ⟨V.1 ⊗ₖ (1 : Matrix β β ℂ), by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_kronecker,
      conjTranspose_one, ← mul_kronecker_mul, UnitarilyEquiv.unitary_mul_conjTranspose_self V,
      Matrix.mul_one, one_kronecker_one]⟩

private lemma partialTraceLeft_kroneckerOneUnitary_conj {d β : Type*} [Fintype d] [DecidableEq d]
    [Fintype β] [DecidableEq β] (V : Matrix.unitaryGroup d ℂ) (Y : Matrix (d × β) (d × β) ℂ) :
    ((kroneckerOneUnitary V).1 * Y * star (kroneckerOneUnitary (β := β) V).1).partialTraceLeft =
      Y.partialTraceLeft := by
  ext b₁ b₂
  let B : Matrix d d ℂ := Matrix.of fun x₁ y₁ ↦ Y (x₁, b₁) (y₁, b₂)
  have hdiag (a : d) :
      ((kroneckerOneUnitary (β := β) V).1 * Y * star (kroneckerOneUnitary (β := β) V).1)
        (a, b₁) (a, b₂) = (V.1 * B * star V.1) a a := by
    simp only [kroneckerOneUnitary, B, Matrix.mul_apply, Matrix.star_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, of_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
    rw [Finset.sum_eq_single b₂]
    · simp only [↓reduceIte, mul_one]; congr 1; refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Finset.sum_eq_single b₁]
      · simp
      · intro _ _ hx₂; simp [hx₂.symm]
      · intro hb₁; exact absurd (Finset.mem_univ b₁) hb₁
    · intro _ _ hy₂; simp [hy₂.symm]
    · intro hb₂; exact absurd (Finset.mem_univ b₂) hb₂
  have htr := ((unitarilyEquiv_def B _).mpr ⟨V, rfl⟩).trace_eq
  rw [Matrix.partialTraceLeft_apply, Matrix.partialTraceLeft_apply]
  simp_rw [hdiag]; simpa [Matrix.trace, B] using htr

/-- Classical-to-quantum catalytic lift: if `ρ, ρ' : Matrix d d ℂ` are Hermitian matrices,
`q : β → ℝ` is a probability distribution, and `π : Equiv.Perm (d × β)` satisfies
`marginalLeft ((tensorVec hρ.eigenvalues q) ∘ π) = q` and
`marginalRight ((tensorVec hρ.eigenvalues q) ∘ π) = hρ'.eigenvalues`, then the diagonal matrix
`σ = Matrix.diagonal (RCLike.ofReal ∘ q)` is a density matrix and there exists a unitary
`U : Matrix.unitaryGroup (d × β) ℂ` such that
`(U.1 * (ρ ⊗ₖ σ) * star U.1).partialTraceLeft = σ` and
`(U.1 * (ρ ⊗ₖ σ) * star U.1).partialTraceRight = ρ'`. -/
theorem exists_catalyst_unitary_of_classical_catalyst_perm
    {d β : Type*} [Fintype d] [DecidableEq d] [Fintype β] [DecidableEq β]
    {ρ ρ' : Matrix d d ℂ} (hρ : ρ.IsHermitian) (hρ' : ρ'.IsHermitian)
    {q : β → ℝ} (hq : IsProbDist q) (π : Equiv.Perm (d × β))
    (hleft : marginalLeft ((tensorVec hρ.eigenvalues q) ∘ π) = q)
    (hright : marginalRight ((tensorVec hρ.eigenvalues q) ∘ π) = hρ'.eigenvalues) :
    let σ : Matrix β β ℂ := Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ q)
    σ.IsDensityMatrix ∧ ∃ U : Matrix.unitaryGroup (d × β) ℂ,
      (U.1 * (ρ ⊗ₖ σ) * star U.1).partialTraceLeft = σ ∧
      (U.1 * (ρ ⊗ₖ σ) * star U.1).partialTraceRight = ρ' := by
  intro σ; refine ⟨Matrix.isDensityMatrix_iff.mpr
    ⟨Matrix.PosSemidef.diagonal fun b ↦ RCLike.ofReal_nonneg.mpr (hq.nonneg b), ?_⟩, ?_⟩
  · rw [Matrix.trace_diagonal]; simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    rw [← Complex.ofReal_sum, hq.sum_eq_one, Complex.ofReal_one]
  · let V_in : Matrix.unitaryGroup (d × β) ℂ := kroneckerOneUnitary (star hρ.eigenvectorUnitary)
    let V_perm : Matrix.unitaryGroup (d × β) ℂ := permUnitary π
    let V_out : Matrix.unitaryGroup (d × β) ℂ := kroneckerOneUnitary hρ'.eigenvectorUnitary
    let U : Matrix.unitaryGroup (d × β) ℂ := V_out * V_perm * V_in
    let r : d × β → ℝ := (tensorVec hρ.eigenvalues q) ∘ π
    let D_r : Matrix (d × β) (d × β) ℂ := Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ r)
    have hρ_diag : (star hρ.eigenvectorUnitary).1 * ρ * star (star hρ.eigenvectorUnitary).1 =
        Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hρ.eigenvalues) := by
      have hst := hρ.conjStarAlgAut_star_eigenvectorUnitary
      rw [Unitary.conjStarAlgAut_star_apply] at hst
      simpa only [Unitary.coe_star, star_star] using hst
    have hstep1 : V_in.1 * (ρ ⊗ₖ σ) * star V_in.1 =
        Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ tensorVec hρ.eigenvalues q) := by
      dsimp only [V_in, kroneckerOneUnitary]
      have hstar : star ((star hρ.eigenvectorUnitary).1 ⊗ₖ (1 : Matrix β β ℂ)) =
          star (star hρ.eigenvectorUnitary).1 ⊗ₖ (1 : Matrix β β ℂ) := by
        rw [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
          star_eq_conjTranspose]
      rw [hstar, ← mul_kronecker_mul, ← mul_kronecker_mul, hρ_diag, Matrix.one_mul, Matrix.mul_one]
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;>
        simp [σ, ha, hb, Prod.ext_iff, tensorVec_apply]
    have hstep2 : V_perm.1 * (V_in.1 * (ρ ⊗ₖ σ) * star V_in.1) * star V_perm.1 = D_r := by
      rw [hstep1, permUnitary_conj]
      ext x y; simp [D_r, r, Matrix.diagonal_apply, π.injective.eq_iff]
    have hU_conj : U.1 * (ρ ⊗ₖ σ) * star U.1 = V_out.1 * D_r * star V_out.1 := by
      dsimp only [U]; simp only [Submonoid.coe_mul, star_mul]
      calc V_out.1 * V_perm.1 * V_in.1 * (ρ ⊗ₖ σ) * (star V_in.1 * (star V_perm.1 * star V_out.1))
          = V_out.1 * (V_perm.1 * (V_in.1 * (ρ ⊗ₖ σ) * star V_in.1) * star V_perm.1) *
              star V_out.1 := by simp only [Matrix.mul_assoc]
        _ = V_out.1 * D_r * star V_out.1 := by rw [hstep2]
    have hD_left : D_r.partialTraceLeft = σ := by
      ext b₁ b₂; rw [Matrix.partialTraceLeft_apply]; by_cases hb : b₁ = b₂
      · subst hb
        simp only [D_r, σ, Matrix.diagonal_apply_eq, Function.comp_apply,
          RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_sum]
        exact congrArg Complex.ofReal (by simpa [r, marginalLeft_apply] using congrFun hleft b₁)
      · simp [D_r, σ, hb, Prod.ext_iff]
    have hD_right : D_r.partialTraceRight =
        Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hρ'.eigenvalues) := by
      ext a₁ a₂; rw [Matrix.partialTraceRight_apply]; by_cases ha : a₁ = a₂
      · subst ha
        simp only [D_r, Matrix.diagonal_apply_eq, Function.comp_apply,
          RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_sum]
        exact congrArg Complex.ofReal (by simpa [r, marginalRight_apply] using congrFun hright a₁)
      · simp [D_r, ha, Prod.ext_iff]
    refine ⟨U, ?_, ?_⟩
    · rw [hU_conj, partialTraceLeft_kroneckerOneUnitary_conj, hD_left]
    · rw [hU_conj]; dsimp only [V_out, kroneckerOneUnitary]
      have hstar : star (hρ'.eigenvectorUnitary.1 ⊗ₖ (1 : Matrix β β ℂ)) =
          star hρ'.eigenvectorUnitary.1 ⊗ₖ (1 : Matrix β β ℂ) := by
        rw [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
          star_eq_conjTranspose]
      rw [hstar, Matrix.partialTraceRight_mul_kronecker_one,
        Matrix.partialTraceRight_kronecker_one_mul, hD_right]
      have hspec := hρ'.spectral_theorem.symm
      rwa [Unitary.conjStarAlgAut_apply] at hspec

end ClassicalToQuantumLift

end Papers.arxiv_2205_08915

end
