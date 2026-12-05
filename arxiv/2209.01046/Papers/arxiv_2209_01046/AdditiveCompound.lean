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

public import Papers.arxiv_2209_01046.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.UniformSpace.Matrix

/-!
# Properties of the $k$-Additive Compound Matrix

This module establishes the fundamental analytic, algebraic, combinatorial, exponential, and
spectral properties of the $k$-additive compound matrix `addCompound k A` and its companion
multiplicative compound `multCompound k A`, proved under standard Lean axioms.

## Main results

* `hasDerivAt_multCompound_one_add_smul`, `hasDerivAt_multCompound_one_add_smul_matrix`,
  `multCompound_one_add_smul_isLittleO`: differentiability and first-order Taylor expansion of
  `ε ↦ (I + ε A)^{(k)}` at `ε = 0`.
* `addCompound_apply_diag`, `addCompound_apply_diff_one`, `addCompound_apply_other`,
  `prop_explicit_addCompound`: Schwarz's explicit entrywise formula for `A^{[k]}`.
* `sum_abs_addCompound_offDiag_row`, `sum_abs_addCompound_offDiag_col`: exact off-diagonal
  row and column absolute-value sums of `A^{[k]}` for real matrices.
* `addCompound_add`, `addCompound_smul`, `addCompound_transpose`, `addCompound_diagonal`,
  `addCompound_self`, `addCompound_one_order`, `addCompound_map_ofReal`, `addCompound_conj`:
  linearity, transposition, special orders, and similarity equivariance.
* `addCompound_eq_deriv_multCompound_exp`, `multCompound_exp`: the matrix exponential
  identities `A^{[k]} = d/dε (exp(ε A))^{(k)} |_{ε = 0}` and `(exp A)^{(k)} = exp(A^{[k]})`.
* `isUpperTriangular_multCompound`, `isUpperTriangular_addCompound`,
  `roots_charpoly_multCompound`, `det_multCompound`, `det_multCompound_real`,
  `roots_charpoly_addCompound`, `trace_addCompound`, `isSymm_addCompound`,
  `isHermitian_addCompound`, `eigenvalues_addCompound_isHermitian`: upper-triangular structure,
  eigenvalue characterization via Schur triangularization, the Sylvester–Franke determinant
  identity, the trace identity, and Hermitian spectral decomposition.
* `addCompound_two_fin3`: explicit `3 × 3` formula for the second additive compound.
-/

public section

namespace Papers.arxiv_2209_01046

open scoped Matrix Topology

/-! ### Leibniz differentiation formula and first-order Taylor expansion -/

private lemma hasDerivAt_multCompound_of_entries {k n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {B : 𝕜 → Matrix (Fin n) (Fin n) 𝕜} {A : Matrix (Fin n) (Fin n) 𝕜}
    (hB0 : B 0 = 1) (hB : ∀ p q, HasDerivAt (fun ε : 𝕜 ↦ B ε p q) (A p q) 0)
    (i j : Fin (n.choose k)) :
    HasDerivAt (fun ε : 𝕜 ↦ multCompound k (B ε) i j)
      (∑ σ : Equiv.Perm (Fin k),
        Equiv.Perm.sign σ •
          ∑ s : Fin k,
            (∏ r ∈ Finset.univ.erase s,
              (1 : Matrix (Fin n) (Fin n) 𝕜)
                (lexEmbEquiv k n i (σ r)) (lexEmbEquiv k n j r)) *
              A (lexEmbEquiv k n i (σ s)) (lexEmbEquiv k n j s)) 0 := by
  have hfun : (fun ε : 𝕜 ↦ multCompound k (B ε) i j) =
      fun ε : 𝕜 ↦ ∑ σ : Equiv.Perm (Fin k),
        Equiv.Perm.sign σ •
          ∏ r : Fin k, B ε (lexEmbEquiv k n i (σ r)) (lexEmbEquiv k n j r) := by
    funext ε
    rw [multCompound_apply, Matrix.det_apply]
    rfl
  rw [hfun]
  apply HasDerivAt.fun_sum
  intro σ _
  have hprod :
      HasDerivAt (fun ε : 𝕜 ↦ ∏ r : Fin k, B ε (lexEmbEquiv k n i (σ r)) (lexEmbEquiv k n j r))
        (∑ s : Fin k,
          (∏ r ∈ Finset.univ.erase s,
            (1 : Matrix (Fin n) (Fin n) 𝕜)
              (lexEmbEquiv k n i (σ r)) (lexEmbEquiv k n j r)) *
            A (lexEmbEquiv k n i (σ s)) (lexEmbEquiv k n j s)) 0 := by
    have h0 := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin k)))
      (f := fun r ε ↦ B ε (lexEmbEquiv k n i (σ r)) (lexEmbEquiv k n j r))
      (f' := fun r ↦ A (lexEmbEquiv k n i (σ r)) (lexEmbEquiv k n j r))
      (x := (0 : 𝕜)) (fun r _ ↦ hB _ _)
    simpa [hB0, smul_eq_mul] using h0
  simpa [Units.smul_def, zsmul_eq_mul] using hprod.const_mul ((Equiv.Perm.sign σ : ℤ) : 𝕜)

private lemma addCompound_eq_leibniz {k n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (i j : Fin (n.choose k)) :
    addCompound k A i j =
      ∑ σ : Equiv.Perm (Fin k),
        Equiv.Perm.sign σ •
          ∑ s : Fin k,
            (∏ r ∈ Finset.univ.erase s,
              (1 : Matrix (Fin n) (Fin n) 𝕜)
                (lexEmbEquiv k n i (σ r)) (lexEmbEquiv k n j r)) *
              A (lexEmbEquiv k n i (σ s)) (lexEmbEquiv k n j s) := by
  have hB0 : (1 : Matrix (Fin n) (Fin n) 𝕜) + (0 : 𝕜) • A = 1 := by simp
  have hB : ∀ p q,
      HasDerivAt (fun ε : 𝕜 ↦ ((1 : Matrix (Fin n) (Fin n) 𝕜) + ε • A) p q) (A p q) 0 := by
    intro p q
    have h1 : HasDerivAt (fun ε : 𝕜 ↦ ε * A p q) (1 * A p q) 0 :=
      (hasDerivAt_id (0 : 𝕜)).mul_const (A p q)
    simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
      h1.const_add ((1 : Matrix (Fin n) (Fin n) 𝕜) p q)
  rw [addCompound_apply]
  exact (hasDerivAt_multCompound_of_entries hB0 hB i j).deriv

/-- Entrywise derivative of `ε ↦ (I + ε A)^{(k)}` at `ε = 0` equals `A^{[k]}`. -/
theorem hasDerivAt_multCompound_one_add_smul {k n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (i j : Fin (n.choose k)) :
    HasDerivAt (fun ε : 𝕜 ↦ multCompound k (1 + ε • A) i j) (addCompound k A i j) 0 := by
  rw [addCompound_eq_leibniz]
  refine hasDerivAt_multCompound_of_entries (by simp) (fun p q ↦ ?_) i j
  have h1 : HasDerivAt (fun ε : 𝕜 ↦ ε * A p q) (1 * A p q) 0 :=
    (hasDerivAt_id (0 : 𝕜)).mul_const (A p q)
  simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
    h1.const_add ((1 : Matrix (Fin n) (Fin n) 𝕜) p q)

private lemma matrix_eq_sum_single {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {R : Type*} [Semiring R] (M : Matrix m n R) :
    M = ∑ i : m, ∑ j : n, M i j • Matrix.single i j (1 : R) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro a _ hai
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [hai]
  · intro h; exact absurd (Finset.mem_univ i) h

open scoped Matrix.Norms.Elementwise in
/-- Matrix-valued derivative of `ε ↦ (I + ε A)^{(k)}` at `ε = 0`. -/
theorem hasDerivAt_multCompound_one_add_smul_matrix {k n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    HasDerivAt (fun ε : 𝕜 ↦ multCompound k (1 + ε • A)) (addCompound k A) 0 := by
  have hfun : (fun ε : 𝕜 ↦ multCompound k (1 + ε • A)) =
      fun ε : 𝕜 ↦ ∑ i : Fin (n.choose k), ∑ j : Fin (n.choose k),
        multCompound k (1 + ε • A) i j • Matrix.single i j (1 : 𝕜) := by
    funext ε
    exact matrix_eq_sum_single _
  rw [hfun, matrix_eq_sum_single (addCompound k A)]
  refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
  exact (hasDerivAt_multCompound_one_add_smul A i j).smul_const (Matrix.single i j (1 : 𝕜))

open scoped Matrix.Norms.Elementwise in
/-- First-order Taylor expansion `(I + ε A)^{(k)} = I + ε A^{[k]} + o(ε)` as `ε → 0`. -/
theorem multCompound_one_add_smul_isLittleO {k n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    (fun ε : 𝕜 ↦ multCompound k (1 + ε • A) - 1 - ε • addCompound k A) =o[𝓝 0]
      (fun ε : 𝕜 ↦ ε) := by
  have h := (hasDerivAt_multCompound_one_add_smul_matrix (k := k) A).isLittleO
  simpa [sub_zero, zero_smul, add_zero, multCompound_one] using h

/-! ### Explicit entrywise formula for `addCompound` -/

private lemma prod_one_eq_ite {k n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (α β : Fin k ↪o Fin n) (σ : Equiv.Perm (Fin k)) (s : Fin k) :
    (∏ r ∈ Finset.univ.erase s,
      (1 : Matrix (Fin n) (Fin n) 𝕜) (α (σ r)) (β r)) =
      if ∀ r : Fin k, r ≠ s → α (σ r) = β r then 1 else 0 := by
  by_cases h : ∀ r : Fin k, r ≠ s → α (σ r) = β r
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
    refine Finset.prod_eq_one fun r hr ↦ ?_
    rw [Matrix.one_apply,
      ite_eq_left_iff.mpr (fun hn ↦ absurd (h r (Finset.ne_of_mem_erase hr)) hn)]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]
    push Not at h
    rcases h with ⟨r, hrs, hne⟩
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hrs, Finset.mem_univ r⟩) ?_
    rw [Matrix.one_apply, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hne)]

private lemma perm_eq_of_eq_on_erase {α : Type*}
    {σ τ : Equiv.Perm α} {s : α} (h : ∀ r : α, r ≠ s → σ r = τ r) : σ = τ := by
  classical
  ext r
  by_cases hrs : r = s
  · subst hrs
    by_contra hne
    have hpre : τ.symm (σ r) ≠ r := by
      intro heq
      apply hne
      simpa using congrArg τ heq
    have h1 := h (τ.symm (σ r)) hpre
    rw [Equiv.apply_symm_apply] at h1
    exact hpre (σ.injective h1)
  · exact h r hrs

/-- Diagonal entries of `A^{[k]}` are `k`-sums of diagonal entries of `A`. -/
theorem addCompound_apply_diag {k n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (i : Fin (n.choose k)) :
    addCompound k A i i = ∑ r : Fin k, A (lexEmbEquiv k n i r) (lexEmbEquiv k n i r) := by
  rw [addCompound_eq_leibniz]
  let α := lexEmbEquiv k n i
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
  · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [prod_one_eq_ite]
    simp
  · intro σ _ hσ1
    suffices h0 :
        ∀ s : Fin k,
          (∏ r ∈ Finset.univ.erase s,
            (1 : Matrix (Fin n) (Fin n) 𝕜) (α (σ r)) (α r)) * A (α (σ s)) (α s) = 0 by
      change Equiv.Perm.sign σ • ∑ s : Fin k,
        (∏ r ∈ Finset.univ.erase s,
          (1 : Matrix (Fin n) (Fin n) 𝕜) (α (σ r)) (α r)) * A (α (σ s)) (α s) = 0
      rw [Finset.sum_eq_zero fun s _ ↦ h0 s, smul_zero]
    intro s
    rw [prod_one_eq_ite, ite_mul, one_mul, zero_mul, ite_eq_right_iff]
    intro h
    exfalso
    apply hσ1
    exact perm_eq_of_eq_on_erase fun r hrs ↦ α.injective (h r hrs)
  · intro h
    exact absurd (Finset.mem_univ 1) h

private lemma cycleRange_strictMono_erase {k : ℕ} (m : Fin k) :
    ∀ {r₁ r₂ : Fin k}, r₁ ≠ m → r₂ ≠ m → r₁ < r₂ →
      Fin.cycleRange m r₁ < Fin.cycleRange m r₂ := by
  have : NeZero k := ⟨Nat.ne_of_gt (Fin.pos m)⟩
  have hval : ∀ {r : Fin k}, r < m → (r + 1).val = r.val + 1 := by
    intro r hr
    have hk1 : 1 < k := lt_of_le_of_lt (Nat.succ_le_of_lt (Nat.pos_of_ne_zero (by omega))) m.isLt
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt (by omega)]
  intro r₁ r₂ h₁ h₂ hlt
  rcases lt_or_gt_of_ne h₁ with h₁lt | h₁gt <;> rcases lt_or_gt_of_ne h₂ with h₂lt | h₂gt
  · rw [Fin.cycleRange_of_lt h₁lt, Fin.cycleRange_of_lt h₂lt, Fin.lt_def, hval h₁lt, hval h₂lt]
    exact Nat.add_lt_add_right hlt 1
  · rw [Fin.cycleRange_of_lt h₁lt, Fin.cycleRange_of_gt h₂gt, Fin.lt_def, hval h₁lt]
    exact Nat.lt_of_le_of_lt h₁lt h₂gt
  · exact False.elim (lt_asymm hlt (lt_trans h₂lt h₁gt))
  · rw [Fin.cycleRange_of_gt h₁gt, Fin.cycleRange_of_gt h₂gt]
    exact hlt

private lemma strictMono_eq_on_finset {α β : Type*} [LinearOrder α] [LinearOrder β]
    {s : Finset α} {f g : α → β}
    (hf : ∀ x ∈ s, ∀ y ∈ s, x < y → f x < f y)
    (hg : ∀ x ∈ s, ∀ y ∈ s, x < y → g x < g y)
    (himg : s.image f = s.image g) :
    ∀ x ∈ s, f x = g x := by
  intro x hx
  have hcard : ∀ (h : α → β), (∀ a ∈ s, ∀ b ∈ s, a < b → h a < h b) →
      ((s.image h).filter (· < h x)).card = (s.filter (· < x)).card := by
    intro h hh
    have hfilt : (s.image h).filter (· < h x) = (s.filter (· < x)).image h := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hlt⟩
        refine ⟨a, ⟨ha, ?_⟩, rfl⟩
        rcases lt_trichotomy a x with hax | rfl | hxa
        · exact hax
        · exact absurd hlt (lt_irrefl _)
        · exact absurd (lt_trans hlt (hh x hx a ha hxa)) (lt_irrefl _)
      · rintro ⟨a, ⟨ha, hax⟩, rfl⟩
        exact ⟨⟨a, ha, rfl⟩, hh a ha x hx hax⟩
    rw [hfilt, Finset.card_image_of_injOn]
    intro a ha b hb hab
    have has := (Finset.mem_filter.mp ha).1
    have hbs := (Finset.mem_filter.mp hb).1
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact absurd hab (ne_of_lt (hh a has b hbs hlt))
    · exact heq
    · exact absurd hab (ne_of_gt (hh b hbs a has hgt))
  have hcf := hcard f hf
  have hcg := hcard g hg
  rw [himg] at hcf
  have hce : ((s.image g).filter (· < f x)).card = ((s.image g).filter (· < g x)).card :=
    hcf.trans hcg.symm
  rcases lt_trichotomy (f x) (g x) with hlt | heq | hgt
  · have hssub : (s.image g).filter (· < f x) ⊂ (s.image g).filter (· < g x) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨f x, Finset.mem_filter.mpr ⟨?_, hlt⟩, by simp⟩
        rw [← himg]
        exact Finset.mem_image_of_mem f hx
      · intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hz1, hz2⟩
        exact Finset.mem_filter.mpr ⟨hz1, lt_trans hz2 hlt⟩
    exact absurd hce (ne_of_lt (Finset.card_lt_card hssub))
  · exact heq
  · have hssub : (s.image g).filter (· < g x) ⊂ (s.image g).filter (· < f x) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨g x, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem g hx, hgt⟩, by simp⟩
      · intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hz1, hz2⟩
        exact Finset.mem_filter.mpr ⟨hz1, lt_trans hz2 hgt⟩
    exact absurd hce.symm (ne_of_lt (Finset.card_lt_card hssub))

/-- Off-diagonal entry of `A^{[k]}` when the index tuples differ in exactly one element. -/
theorem addCompound_apply_diff_one {k n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (i j : Fin (n.choose k))
    (ℓ m : Fin k)
    (hne : lexEmbEquiv k n i ℓ ≠ lexEmbEquiv k n j m)
    (hdiff : Finset.image (lexEmbEquiv k n i) Finset.univ \ {lexEmbEquiv k n i ℓ} =
      Finset.image (lexEmbEquiv k n j) Finset.univ \ {lexEmbEquiv k n j m}) :
    addCompound k A i j =
      (((-1 : ℤ) ^ (ℓ.val + m.val) : ℤ) : 𝕜) *
        A (lexEmbEquiv k n i ℓ) (lexEmbEquiv k n j m) := by
  have : NeZero k := ⟨Nat.ne_of_gt (Fin.pos m)⟩
  let α := lexEmbEquiv k n i
  let β := lexEmbEquiv k n j
  let σ₀ : Equiv.Perm (Fin k) := (Fin.cycleRange ℓ)⁻¹ * Fin.cycleRange m
  have hσ₀_m : σ₀ m = ℓ := by
    change (Fin.cycleRange ℓ).symm (Fin.cycleRange m m) = ℓ
    rw [Fin.cycleRange_self, Equiv.symm_apply_eq, Fin.cycleRange_self]
  have hσ₀_mono : ∀ r₁ ∈ Finset.univ.erase m, ∀ r₂ ∈ Finset.univ.erase m,
      r₁ < r₂ → σ₀ r₁ < σ₀ r₂ := by
    intro r₁ hr₁ r₂ hr₂ hlt
    have h₁ : r₁ ≠ m := Finset.ne_of_mem_erase hr₁
    have h₂ : r₂ ≠ m := Finset.ne_of_mem_erase hr₂
    have hcy : Fin.cycleRange m r₁ < Fin.cycleRange m r₂ :=
      cycleRange_strictMono_erase m h₁ h₂ hlt
    have hne1 : σ₀ r₁ ≠ ℓ := by
      intro heq
      exact h₁ (σ₀.injective (heq.trans hσ₀_m.symm))
    have hne2 : σ₀ r₂ ≠ ℓ := by
      intro heq
      exact h₂ (σ₀.injective (heq.trans hσ₀_m.symm))
    rcases lt_trichotomy (σ₀ r₁) (σ₀ r₂) with hlt' | heq' | hgt'
    · exact hlt'
    · exact False.elim (ne_of_lt hlt (σ₀.injective heq'))
    · have hrev := cycleRange_strictMono_erase ℓ hne2 hne1 hgt'
      have hap : ∀ r : Fin k, Fin.cycleRange ℓ (σ₀ r) = Fin.cycleRange m r := fun r ↦ by
        change Fin.cycleRange ℓ ((Fin.cycleRange ℓ).symm (Fin.cycleRange m r)) = _
        exact (Fin.cycleRange ℓ).apply_symm_apply _
      rw [hap r₁, hap r₂] at hrev
      exact False.elim (lt_asymm hcy hrev)
  have himg_α : (Finset.univ.erase m).image (fun r ↦ α (σ₀ r)) =
      Finset.image α Finset.univ \ {α ℓ} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and,
      Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨r, hrm, rfl⟩
      refine ⟨⟨σ₀ r, rfl⟩, fun heq ↦ hrm (σ₀.injective ((α.injective heq).trans hσ₀_m.symm))⟩
    · rintro ⟨⟨t, rfl⟩, hne'⟩
      refine ⟨σ₀.symm t, ?_, by simp⟩
      intro heq
      apply hne'
      have ht : t = ℓ := by simpa [hσ₀_m] using (congrArg σ₀ heq.symm).symm
      rw [ht]
  have himg_β : (Finset.univ.erase m).image β = Finset.image β Finset.univ \ {β m} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and,
      Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨r, hrm, rfl⟩
      exact ⟨⟨r, rfl⟩, fun heq ↦ hrm (β.injective heq)⟩
    · rintro ⟨⟨r, rfl⟩, hne'⟩
      exact ⟨r, fun hrm ↦ hne' (congrArg β hrm), rfl⟩
  have hσ₀_eq : ∀ r : Fin k, r ≠ m → α (σ₀ r) = β r := by
    intro r hrm
    exact strictMono_eq_on_finset
      (s := Finset.univ.erase m)
      (f := fun t ↦ α (σ₀ t)) (g := β)
      (fun a ha b hb hab ↦ α.strictMono (hσ₀_mono a ha b hb hab))
      (fun a _ b _ hab ↦ β.strictMono hab)
      (himg_α.trans (hdiff.trans himg_β.symm))
      r (Finset.mem_erase.mpr ⟨hrm, Finset.mem_univ r⟩)
  have hβm_not_mem : β m ∉ Finset.image α Finset.univ := by
    intro hmem
    have hmem' : β m ∈ Finset.image α Finset.univ \ {α ℓ} :=
      Finset.mem_sdiff.mpr ⟨hmem, Finset.notMem_singleton.mpr (Ne.symm hne)⟩
    rw [hdiff] at hmem'
    exact (Finset.mem_sdiff.mp hmem').2 (Finset.mem_singleton_self _)
  rw [addCompound_eq_leibniz]
  rw [Finset.sum_eq_single σ₀]
  · rw [Finset.sum_eq_single m]
    · rw [prod_one_eq_ite, ite_eq_left_iff.mpr (fun hn ↦ absurd hσ₀_eq hn), one_mul, hσ₀_m]
      have hsign : (Equiv.Perm.sign σ₀ : ℤ) = (-1 : ℤ) ^ (ℓ.val + m.val) := by
        have hs : Equiv.Perm.sign σ₀ =
            (Equiv.Perm.sign (Fin.cycleRange ℓ))⁻¹ * Equiv.Perm.sign (Fin.cycleRange m) := by
          simp [σ₀, map_mul]
        rw [hs, Units.val_mul, Int.units_inv_eq_self, Fin.sign_cycleRange, Fin.sign_cycleRange]
        simp [pow_add]
      rw [Units.smul_def, hsign, zsmul_eq_mul]
    · intro s _ hsm
      rw [prod_one_eq_ite, ite_mul, one_mul, zero_mul, ite_eq_right_iff]
      intro hall
      exfalso
      apply hβm_not_mem
      rw [← hall m (Ne.symm hsm)]
      exact Finset.mem_image_of_mem α (Finset.mem_univ _)
    · intro h
      exact absurd (Finset.mem_univ m) h
  · intro σ _ hσσ₀
    suffices h0 :
        ∀ s : Fin k,
          (∏ r ∈ Finset.univ.erase s,
            (1 : Matrix (Fin n) (Fin n) 𝕜) (α (σ r)) (β r)) * A (α (σ s)) (β s) = 0 by
      change Equiv.Perm.sign σ • ∑ s : Fin k,
        (∏ r ∈ Finset.univ.erase s,
          (1 : Matrix (Fin n) (Fin n) 𝕜) (α (σ r)) (β r)) * A (α (σ s)) (β s) = 0
      rw [Finset.sum_eq_zero fun s _ ↦ h0 s, smul_zero]
    intro s
    rw [prod_one_eq_ite, ite_mul, one_mul, zero_mul, ite_eq_right_iff]
    intro hall
    exfalso
    by_cases hsm : s = m
    · subst hsm
      apply hσσ₀
      exact perm_eq_of_eq_on_erase fun r hrm ↦ α.injective ((hall r hrm).trans (hσ₀_eq r hrm).symm)
    · apply hβm_not_mem
      rw [← hall m (Ne.symm hsm)]
      exact Finset.mem_image_of_mem α (Finset.mem_univ _)
  · intro h
    exact absurd (Finset.mem_univ σ₀) h

/-- Off-diagonal entry of `A^{[k]}` vanishes when index tuples differ in at least two elements. -/
theorem addCompound_apply_other {k n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (i j : Fin (n.choose k))
    (hcard : 2 ≤ (Finset.image (lexEmbEquiv k n i) Finset.univ \
      Finset.image (lexEmbEquiv k n j) Finset.univ).card) :
    addCompound k A i j = 0 := by
  let α := lexEmbEquiv k n i
  let β := lexEmbEquiv k n j
  change 2 ≤ (Finset.image α Finset.univ \ Finset.image β Finset.univ).card at hcard
  rw [addCompound_eq_leibniz]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  suffices h0 :
      ∀ s : Fin k,
        (∏ r ∈ Finset.univ.erase s,
          (1 : Matrix (Fin n) (Fin n) 𝕜) (α (σ r)) (β r)) * A (α (σ s)) (β s) = 0 by
    change Equiv.Perm.sign σ • ∑ s : Fin k,
      (∏ r ∈ Finset.univ.erase s,
        (1 : Matrix (Fin n) (Fin n) 𝕜) (α (σ r)) (β r)) * A (α (σ s)) (β s) = 0
    rw [Finset.sum_eq_zero fun s _ ↦ h0 s, smul_zero]
  intro s
  rw [prod_one_eq_ite, ite_mul, one_mul, zero_mul, ite_eq_right_iff]
  intro hall
  exfalso
  have hsub : Finset.image α Finset.univ \ Finset.image β Finset.univ ⊆ {α (σ s)} := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxα, hxβ⟩
    rcases Finset.mem_image.mp hxα with ⟨t, _, rfl⟩
    by_cases hts : σ.symm t = s
    · rw [Finset.mem_singleton, ← hts, Equiv.apply_symm_apply]
    · exfalso
      apply hxβ
      have heq := hall (σ.symm t) hts
      rw [Equiv.apply_symm_apply] at heq
      rw [heq]
      exact Finset.mem_image_of_mem β (Finset.mem_univ _)
  have hle : (Finset.image α Finset.univ \ Finset.image β Finset.univ).card ≤ 1 := by
    simpa using Finset.card_le_card hsub
  omega

/-- Unified Schwarz explicit characterization of all entries of `A^{[k]}`. -/
theorem prop_explicit_addCompound {k n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    (∀ i : Fin (n.choose k),
      addCompound k A i i = ∑ r : Fin k, A (lexEmbEquiv k n i r) (lexEmbEquiv k n i r)) ∧
    (∀ (i j : Fin (n.choose k)) (ℓ m : Fin k),
      lexEmbEquiv k n i ℓ ≠ lexEmbEquiv k n j m →
      Finset.image (lexEmbEquiv k n i) Finset.univ \ {lexEmbEquiv k n i ℓ} =
        Finset.image (lexEmbEquiv k n j) Finset.univ \ {lexEmbEquiv k n j m} →
      addCompound k A i j =
        (((-1 : ℤ) ^ (ℓ.val + m.val) : ℤ) : 𝕜) *
          A (lexEmbEquiv k n i ℓ) (lexEmbEquiv k n j m)) ∧
    (∀ i j : Fin (n.choose k),
      2 ≤ (Finset.image (lexEmbEquiv k n i) Finset.univ \
        Finset.image (lexEmbEquiv k n j) Finset.univ).card →
      addCompound k A i j = 0) :=
  ⟨addCompound_apply_diag A, addCompound_apply_diff_one A, addCompound_apply_other A⟩

/-! ### Algebraic properties of `addCompound` -/

/-- The additive compound of the zero matrix is zero. -/
@[simp]
theorem addCompound_zero (k n : ℕ) {𝕜 : Type*} [RCLike 𝕜] :
    addCompound k (0 : Matrix (Fin n) (Fin n) 𝕜) = 0 := by
  ext i j
  simp

/-- Additivity of the `k`-additive compound: `(A + B)^{[k]} = A^{[k]} + B^{[k]}`. -/
theorem addCompound_add (k : ℕ) {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A B : Matrix (Fin n) (Fin n) 𝕜) :
    addCompound k (A + B) = addCompound k A + addCompound k B := by
  ext i j
  simp only [addCompound_eq_leibniz, Matrix.add_apply, mul_add, Finset.sum_add_distrib, smul_add]

/-- Scalar homogeneity of the `k`-additive compound: `(c • A)^{[k]} = c • A^{[k]}`. -/
theorem addCompound_smul (k : ℕ) {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (c : 𝕜) (A : Matrix (Fin n) (Fin n) 𝕜) :
    addCompound k (c • A) = c • addCompound k A := by
  ext i j
  simp only [addCompound_eq_leibniz, Matrix.smul_apply, smul_eq_mul, Units.smul_def, zsmul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- Negation of the `k`-additive compound: `(-A)^{[k]} = -A^{[k]}`. -/
@[simp]
theorem addCompound_neg (k : ℕ) {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    addCompound k (-A) = -addCompound k A := by
  simpa using addCompound_smul k (-1 : 𝕜) A

/-- Subtraction of the `k`-additive compound: `(A - B)^{[k]} = A^{[k]} - B^{[k]}`. -/
theorem addCompound_sub (k : ℕ) {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A B : Matrix (Fin n) (Fin n) 𝕜) :
    addCompound k (A - B) = addCompound k A - addCompound k B := by
  rw [sub_eq_add_neg, addCompound_add, addCompound_neg, sub_eq_add_neg]

/-- Transposition commutes with the `k`-additive compound: `(Aᵀ)^{[k]} = (A^{[k]})ᵀ`. -/
@[simp]
theorem addCompound_transpose (k : ℕ) {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    addCompound k Aᵀ = (addCompound k A)ᵀ := by
  ext i j
  rw [addCompound_apply, Matrix.transpose_apply, addCompound_apply]
  congr 1
  funext ε
  have h : (1 : Matrix (Fin n) (Fin n) 𝕜) + ε • Aᵀ = (1 + ε • A)ᵀ := by
    simp [Matrix.transpose_add, Matrix.transpose_smul]
  rw [h, multCompound_transpose, Matrix.transpose_apply]

/-- The `k`-additive compound of a diagonal matrix is diagonal with `k`-sums of entries. -/
theorem addCompound_diagonal (k : ℕ) {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (d : Fin n → 𝕜) :
    addCompound k (Matrix.diagonal d) =
      Matrix.diagonal (fun i : Fin (n.choose k) ↦ ∑ r : Fin k, d (lexEmbEquiv k n i r)) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [addCompound_apply_diag, Matrix.diagonal_apply_eq]
    refine Finset.sum_congr rfl fun r _ ↦ Matrix.diagonal_apply_eq d _
  · rw [Matrix.diagonal_apply_ne _ hij, addCompound_apply]
    have hzero : (fun ε : 𝕜 ↦ multCompound k (1 + ε • Matrix.diagonal d) i j) = fun _ ↦ 0 := by
      funext ε
      have hdiag : (1 : Matrix (Fin n) (Fin n) 𝕜) + ε • Matrix.diagonal d =
          Matrix.diagonal (fun r ↦ 1 + ε * d r) := by
        ext p q
        by_cases hpq : p = q <;> simp [hpq]
      rw [hdiag, multCompound_diagonal, Matrix.diagonal_apply_ne _ hij]
    rw [hzero, deriv_const]

/-- The `k`-additive compound of the identity matrix is `k • I`. -/
@[simp]
theorem addCompound_one (k n : ℕ) {𝕜 : Type*} [RCLike 𝕜] :
    addCompound k (1 : Matrix (Fin n) (Fin n) 𝕜) = (k : 𝕜) • 1 := by
  have h1 : (1 : Matrix (Fin n) (Fin n) 𝕜) = Matrix.diagonal (fun _ : Fin n ↦ (1 : 𝕜)) :=
    Matrix.diagonal_one.symm
  rw [h1, addCompound_diagonal]
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- Top-order additive compound: `A^{[n]} = tr(A) • 1`. -/
theorem addCompound_self {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin n) (Fin n) 𝕜) :
    addCompound n A = A.trace • 1 := by
  ext i j
  have hcard : n.choose n = 1 := Nat.choose_self n
  have hij : i = j := by
    ext
    have hi := i.isLt
    have hj := j.isLt
    omega
  subst hij
  rw [addCompound_apply_diag, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Matrix.trace]
  let α := lexEmbEquiv n n i
  have hbij : Function.Bijective α := (Finite.injective_iff_bijective).mp α.injective
  exact Fintype.sum_bijective α hbij _ _ (fun _ ↦ rfl)

/-- First-order additive compound entrywise formula: `A^{[1]}_{i,j} = A_{α^i_0, α^j_0}`. -/
theorem addCompound_one_order_apply {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (i j : Fin (n.choose 1)) :
    addCompound 1 A i j = A (lexEmbEquiv 1 n i 0) (lexEmbEquiv 1 n j 0) := by
  rw [addCompound_apply]
  have hfun : (fun ε : 𝕜 ↦ multCompound 1 (1 + ε • A) i j) =
      fun ε : 𝕜 ↦ (1 : Matrix (Fin n) (Fin n) 𝕜) (lexEmbEquiv 1 n i 0) (lexEmbEquiv 1 n j 0) +
        ε * A (lexEmbEquiv 1 n i 0) (lexEmbEquiv 1 n j 0) := by
    funext ε
    rw [multCompound_one_order_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hfun]
  have hd : HasDerivAt
      (fun ε : 𝕜 ↦ (1 : Matrix (Fin n) (Fin n) 𝕜) (lexEmbEquiv 1 n i 0) (lexEmbEquiv 1 n j 0) +
        ε * A (lexEmbEquiv 1 n i 0) (lexEmbEquiv 1 n j 0))
      (A (lexEmbEquiv 1 n i 0) (lexEmbEquiv 1 n j 0)) 0 := by
    simpa using ((hasDerivAt_id (0 : 𝕜)).mul_const
      (A (lexEmbEquiv 1 n i 0) (lexEmbEquiv 1 n j 0))).const_add
      ((1 : Matrix (Fin n) (Fin n) 𝕜) (lexEmbEquiv 1 n i 0) (lexEmbEquiv 1 n j 0))
  exact hd.deriv

private lemma lexEmbEquiv_one_apply_aux {n : ℕ} (i : Fin (n.choose 1)) :
    lexEmbEquiv 1 n i 0 = Fin.cast (Nat.choose_one_right n) i := by
  have hf : StrictMono (fun a : Fin (n.choose 1) ↦ lexEmbEquiv 1 n a 0) := by
    intro a b hab
    rw [lexEmbEquiv_lt_iff, lexLT_iff] at hab
    rcases hab with ⟨m, _, hlt⟩
    rwa [Subsingleton.elim m 0] at hlt
  have hg : StrictMono (fun a : Fin (n.choose 1) ↦ Fin.cast (Nat.choose_one_right n) a) :=
    fun _ _ hab ↦ hab
  have hcard : Finset.image (fun a : Fin (n.choose 1) ↦ lexEmbEquiv 1 n a 0) Finset.univ =
      Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin,
      Nat.choose_one_right, Fintype.card_fin]
  have hcard' : Finset.image (fun a : Fin (n.choose 1) ↦ Fin.cast (Nat.choose_one_right n) a)
      Finset.univ = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injective _ hg.injective, Finset.card_univ, Fintype.card_fin,
      Nat.choose_one_right, Fintype.card_fin]
  exact strictMono_eq_on_finset
    (fun a _ b _ hab ↦ hf hab) (fun a _ b _ hab ↦ hg hab)
    (hcard.trans hcard'.symm) i (Finset.mem_univ i)

/-- First-order additive compound equals `A` under the canonical `n.choose 1 = n` reindexing. -/
theorem addCompound_one_order {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    addCompound 1 A =
      Matrix.reindex (finCongr (Nat.choose_one_right n).symm)
        (finCongr (Nat.choose_one_right n).symm) A := by
  ext i j
  rw [addCompound_one_order_apply, lexEmbEquiv_one_apply_aux, lexEmbEquiv_one_apply_aux,
    Matrix.reindex_apply, Matrix.submatrix_apply]
  rfl

/-- Compatibility of `addCompound` with embedding `ℝ` into `ℂ`. -/
theorem addCompound_map_ofReal (k : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (addCompound k A).map Complex.ofReal =
      addCompound k (A.map Complex.ofReal) := by
  ext i j
  rw [Matrix.map_apply, addCompound_eq_leibniz, addCompound_eq_leibniz]
  change Complex.ofRealHom _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_mul, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  by_cases h : lexEmbEquiv k n i (σ r) = lexEmbEquiv k n j r <;> simp [Matrix.one_apply, h]

/-- Compatibility of `addCompound` with entrywise conjugation (`star`). -/
theorem addCompound_map_star (k : ℕ) {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    (addCompound k A).map star = addCompound k (A.map star) := by
  ext i j
  rw [Matrix.map_apply, addCompound_eq_leibniz, addCompound_eq_leibniz, star_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, star_zsmul, star_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [star_mul', star_prod]
  congr 1
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  by_cases h : lexEmbEquiv k n i (σ r) = lexEmbEquiv k n j r <;> simp [Matrix.one_apply, h]

/-- Similarity equivariance of `addCompound`: `(T A T⁻¹)^{[k]} = T^{(k)} A^{[k]} (T^{(k)})⁻¹`. -/
theorem addCompound_conj (k : ℕ) {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {T : Matrix (Fin n) (Fin n) 𝕜} (hT : IsUnit T.det) (A : Matrix (Fin n) (Fin n) 𝕜) :
    addCompound k (T * A * T⁻¹) =
      multCompound k T * addCompound k A * (multCompound k T)⁻¹ := by
  ext i j
  rw [addCompound_apply]
  have hfun : (fun ε : 𝕜 ↦ multCompound k (1 + ε • (T * A * T⁻¹)) i j) =
      fun ε : 𝕜 ↦ ∑ p : Fin (n.choose k), ∑ q : Fin (n.choose k),
        multCompound k T i p * multCompound k (1 + ε • A) p q * (multCompound k T)⁻¹ q j := by
    funext ε
    have hconj : (1 : Matrix (Fin n) (Fin n) 𝕜) + ε • (T * A * T⁻¹) =
        T * (1 + ε • A) * T⁻¹ := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_nonsing_inv T hT,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [hconj, multCompound_mul, multCompound_mul, ← multCompound_inv k hT]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hfun]
  have hd : HasDerivAt
      (fun ε : 𝕜 ↦ ∑ p : Fin (n.choose k), ∑ q : Fin (n.choose k),
        multCompound k T i p * multCompound k (1 + ε • A) p q * (multCompound k T)⁻¹ q j)
      (∑ p : Fin (n.choose k), ∑ q : Fin (n.choose k),
        multCompound k T i p * addCompound k A p q * (multCompound k T)⁻¹ q j) 0 := by
    refine HasDerivAt.fun_sum fun p _ ↦ HasDerivAt.fun_sum fun q _ ↦ ?_
    exact ((hasDerivAt_multCompound_one_add_smul A p q).const_mul _).mul_const _
  rw [hd.deriv]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-! ### Off-diagonal row and column absolute-value sums -/

private lemma image_lexEmbEquiv_card {k n : ℕ} (i : Fin (n.choose k)) :
    (Finset.image (lexEmbEquiv k n i) Finset.univ).card = k := by
  rw [Finset.card_image_of_injective _ (lexEmbEquiv k n i).injective,
    Finset.card_univ, Fintype.card_fin]

private lemma image_lexEmbEquiv_inj {k n : ℕ} {i j : Fin (n.choose k)}
    (h : Finset.image (lexEmbEquiv k n i) Finset.univ =
      Finset.image (lexEmbEquiv k n j) Finset.univ) : i = j := by
  have heq : Set.powersetCard.ofFinEmbEquiv (lexEmbEquiv k n i) =
      Set.powersetCard.ofFinEmbEquiv (lexEmbEquiv k n j) := by
    apply Subtype.ext
    simpa [Set.powersetCard.ofFinEmbEquiv, Finset.map_eq_image] using h
  exact (lexEmbEquiv k n).injective (Set.powersetCard.ofFinEmbEquiv.injective heq)

/-- Exact off-diagonal row sum of `|A^{[k]}_{i,j}|` for a real matrix `A`. -/
theorem sum_abs_addCompound_offDiag_row {k n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin (n.choose k)) :
    ∑ j ∈ Finset.univ.erase i, |addCompound k A i j| =
      ∑ r : Fin k,
        ∑ y ∈ Finset.univ \ Finset.image (lexEmbEquiv k n i) Finset.univ,
          |A (lexEmbEquiv k n i r) y| := by
  let α := lexEmbEquiv k n i
  let S := Finset.image α Finset.univ
  have hScard : S.card = k := image_lexEmbEquiv_card i
  let supp : Finset (Fin (n.choose k)) :=
    (Finset.univ.erase i).filter fun j ↦
      (S \ Finset.image (lexEmbEquiv k n j) Finset.univ).card = 1
  have hsum_eq : ∑ j ∈ Finset.univ.erase i, |addCompound k A i j| =
      ∑ j ∈ supp, |addCompound k A i j| := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hjnot ↦ ?_
    have hjne : j ≠ i := Finset.ne_of_mem_erase hj
    have hcard_ne1 : (S \ Finset.image (lexEmbEquiv k n j) Finset.univ).card ≠ 1 := by
      intro h1
      exact hjnot (Finset.mem_filter.mpr ⟨hj, h1⟩)
    have hcard_ne0 : (S \ Finset.image (lexEmbEquiv k n j) Finset.univ).card ≠ 0 := by
      intro h0
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0
      have heq : S = Finset.image (lexEmbEquiv k n j) Finset.univ :=
        Finset.eq_of_subset_of_card_le h0 (by rw [hScard, image_lexEmbEquiv_card])
      exact hjne (image_lexEmbEquiv_inj heq).symm
    have hge2 : 2 ≤ (S \ Finset.image (lexEmbEquiv k n j) Finset.univ).card := by omega
    rw [addCompound_apply_other A i j hge2, abs_zero]
  rw [hsum_eq, ← Finset.sum_product']
  let P : Finset (Fin k × Fin n) := Finset.univ ×ˢ (Finset.univ \ S)
  have hTcard : ∀ p : Fin k × Fin n, p ∈ P → (insert p.2 (S.erase (α p.1))).card = k := by
    intro p hp
    have hy : p.2 ∉ S := (Finset.mem_sdiff.mp (Finset.mem_product.mp hp).2).2
    have hy' : p.2 ∉ S.erase (α p.1) := fun h ↦ hy (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hy',
      Finset.card_erase_of_mem (Finset.mem_image_of_mem α (Finset.mem_univ p.1)), hScard]
    exact Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.pos p.1).ne')
  let toIdx : ∀ p ∈ P, Fin (n.choose k) := fun p hp ↦
    (lexEmbEquiv k n).symm ((insert p.2 (S.erase (α p.1))).orderEmbOfFin (hTcard p hp))
  have himg_toIdx : ∀ p (hp : p ∈ P),
      Finset.image (lexEmbEquiv k n (toIdx p hp)) Finset.univ =
        insert p.2 (S.erase (α p.1)) := by
    intro p hp
    have h1 : lexEmbEquiv k n (toIdx p hp) =
        (insert p.2 (S.erase (α p.1))).orderEmbOfFin (hTcard p hp) :=
      Equiv.apply_symm_apply _ _
    rw [h1]
    ext x
    simp
  symm
  refine Finset.sum_bij (s := P) (t := supp) toIdx ?_ ?_ ?_ ?_
  · intro p hp
    have hy : p.2 ∉ S := (Finset.mem_sdiff.mp (Finset.mem_product.mp hp).2).2
    have hαr : α p.1 ∈ S := Finset.mem_image_of_mem α (Finset.mem_univ p.1)
    have hsdiff : S \ Finset.image (lexEmbEquiv k n (toIdx p hp)) Finset.univ = {α p.1} := by
      rw [himg_toIdx p hp]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro ⟨hxS, hnot⟩
        by_contra hne
        exact hnot (Or.inr ⟨hne, hxS⟩)
      · rintro rfl
        refine ⟨hαr, ?_⟩
        rintro (heq | ⟨hne, _⟩)
        · exact hy (heq ▸ hαr)
        · exact hne rfl
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
    · intro heq
      rw [heq] at hsdiff
      simp [S, α] at hsdiff
    · rw [hsdiff, Finset.card_singleton]
  · intro p₁ hp₁ p₂ hp₂ heq
    have himg_eq : insert p₁.2 (S.erase (α p₁.1)) = insert p₂.2 (S.erase (α p₂.1)) := by
      rw [← himg_toIdx p₁ hp₁, ← himg_toIdx p₂ hp₂, heq]
    have hy₁ : p₁.2 ∉ S := (Finset.mem_sdiff.mp (Finset.mem_product.mp hp₁).2).2
    have h2 : p₁.2 = p₂.2 := by
      have hm : p₁.2 ∈ insert p₂.2 (S.erase (α p₂.1)) := himg_eq ▸ Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hm with h | h
      · exact h
      · exact absurd (Finset.mem_of_mem_erase h) hy₁
    have h1 : p₁.1 = p₂.1 := by
      have hα₁ : α p₁.1 ∈ S := Finset.mem_image_of_mem α (Finset.mem_univ p₁.1)
      have hnot : α p₁.1 ∉ insert p₁.2 (S.erase (α p₁.1)) := by
        simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
        exact ⟨fun h ↦ hy₁ (h ▸ hα₁), fun h ↦ absurd rfl h⟩
      rw [himg_eq] at hnot
      by_contra hne
      have hne' : α p₁.1 ≠ α p₂.1 := fun h ↦ hne (α.injective h)
      exact hnot (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne', hα₁⟩))
    exact Prod.ext h1 h2
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨_, hcard1⟩
    let T := Finset.image (lexEmbEquiv k n j) Finset.univ
    have hTcard' : T.card = k := image_lexEmbEquiv_card j
    rcases Finset.card_eq_one.mp hcard1 with ⟨x, hx⟩
    have hxS : x ∈ S := (Finset.mem_sdiff.mp (hx.symm ▸ Finset.mem_singleton_self x)).1
    have hxT : x ∉ T := (Finset.mem_sdiff.mp (hx.symm ▸ Finset.mem_singleton_self x)).2
    rcases Finset.mem_image.mp hxS with ⟨r, _, rfl⟩
    have hcard_ts : (T \ S).card = 1 := by
      have h1 := Finset.card_sdiff_add_card_inter S T
      have h2 := Finset.card_sdiff_add_card_inter T S
      rw [Finset.inter_comm, hTcard'] at h2
      rw [hScard] at h1
      change (S \ T).card = 1 at hcard1
      omega
    rcases Finset.card_eq_one.mp hcard_ts with ⟨y, hy⟩
    have hyT : y ∈ T := (Finset.mem_sdiff.mp (hy.symm ▸ Finset.mem_singleton_self y)).1
    have hyS : y ∉ S := (Finset.mem_sdiff.mp (hy.symm ▸ Finset.mem_singleton_self y)).2
    have hp : (r, y) ∈ P :=
      Finset.mem_product.mpr ⟨Finset.mem_univ r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyS⟩⟩
    refine ⟨(r, y), hp, ?_⟩
    apply image_lexEmbEquiv_inj
    rw [himg_toIdx (r, y) hp]
    ext z
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨hzr, hzS⟩)
      · exact hyT
      · by_contra hzT
        have hmem : z ∈ S \ T := Finset.mem_sdiff.mpr ⟨hzS, hzT⟩
        rw [hx, Finset.mem_singleton] at hmem
        exact hzr hmem
    · intro hzT
      by_cases hzS : z ∈ S
      · exact Or.inr ⟨fun hzr ↦ hxT (hzr ▸ hzT), hzS⟩
      · have hmem : z ∈ T \ S := Finset.mem_sdiff.mpr ⟨hzT, hzS⟩
        rw [hy, Finset.mem_singleton] at hmem
        exact Or.inl hmem
  · intro p hp
    have hyS : p.2 ∉ S := (Finset.mem_sdiff.mp (Finset.mem_product.mp hp).2).2
    have hαr : α p.1 ∈ S := Finset.mem_image_of_mem α (Finset.mem_univ p.1)
    have hymem : p.2 ∈ Finset.image (lexEmbEquiv k n (toIdx p hp)) Finset.univ := by
      rw [himg_toIdx p hp]
      exact Finset.mem_insert_self _ _
    rcases Finset.mem_image.mp hymem with ⟨m, _, hm⟩
    have hne : α p.1 ≠ lexEmbEquiv k n (toIdx p hp) m := by
      rw [hm]
      exact fun h ↦ hyS (h ▸ hαr)
    have hdiff : S \ {α p.1} =
        Finset.image (lexEmbEquiv k n (toIdx p hp)) Finset.univ \
          {lexEmbEquiv k n (toIdx p hp) m} := by
      rw [himg_toIdx p hp, hm]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨hxS, hxr⟩
        exact ⟨Or.inr ⟨hxr, hxS⟩, fun hxy ↦ hyS (hxy ▸ hxS)⟩
      · rintro ⟨rfl | ⟨hxr, hxS⟩, hxy⟩
        · exact absurd rfl hxy
        · exact ⟨hxS, hxr⟩
    rw [addCompound_apply_diff_one A i (toIdx p hp) p.1 m hne hdiff, hm, abs_mul]
    have habs : |(((-1 : ℤ) ^ (p.1.val + m.val) : ℤ) : ℝ)| = 1 := by
      rw [Int.cast_pow, Int.cast_neg, Int.cast_one, abs_pow, abs_neg, abs_one, one_pow]
    rw [habs, one_mul]

/-- Exact off-diagonal column sum of `|A^{[k]}_{i,j}|` for a real matrix `A`. -/
theorem sum_abs_addCompound_offDiag_col {k n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (j : Fin (n.choose k)) :
    ∑ i ∈ Finset.univ.erase j, |addCompound k A i j| =
      ∑ r : Fin k,
        ∑ x ∈ Finset.univ \ Finset.image (lexEmbEquiv k n j) Finset.univ,
          |A x (lexEmbEquiv k n j r)| := by
  have h := sum_abs_addCompound_offDiag_row Aᵀ j
  simp_rw [addCompound_transpose, Matrix.transpose_apply] at h
  exact h

/-! ### Matrix exponential identities -/

open scoped Matrix.Norms.Operator in
/-- Entrywise derivative of `ε ↦ (exp(ε A))^{(k)}` at `ε = 0` equals `A^{[k]}`. -/
theorem hasDerivAt_multCompound_exp_smul_zero {k n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (i j : Fin (n.choose k)) :
    HasDerivAt (fun ε : 𝕜 ↦ multCompound k (NormedSpace.exp (ε • A)) i j)
      (addCompound k A i j) 0 := by
  have hexp := hasDerivAt_exp_smul_const (𝕂 := 𝕜) A (0 : 𝕜)
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at hexp
  have hB0 : NormedSpace.exp ((0 : 𝕜) • A) = 1 := by simp
  have hB : ∀ p q,
      HasDerivAt (fun ε : 𝕜 ↦ (NormedSpace.exp (ε • A)) p q) (A p q) 0 := by
    intro p q
    let L : Matrix (Fin n) (Fin n) 𝕜 →ₗ[𝕜] 𝕜 :=
      { toFun := fun M ↦ M p q
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt (0 : 𝕜) hexp
  rw [addCompound_eq_leibniz]
  exact hasDerivAt_multCompound_of_entries hB0 hB i j

/-- Derivative characterization of `A^{[k]}` via the matrix exponential:
`A^{[k]}_{i,j} = d/dε (exp(ε A))^{(k)}_{i,j} |_{ε = 0}`. -/
theorem addCompound_eq_deriv_multCompound_exp {k n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (i j : Fin (n.choose k)) :
    addCompound k A i j =
      deriv (fun ε : 𝕜 ↦ multCompound k (NormedSpace.exp (ε • A)) i j) 0 :=
  (hasDerivAt_multCompound_exp_smul_zero A i j).deriv.symm

open scoped Matrix.Norms.Operator in
/-- Fundamental exponential-compound identity: `(exp A)^{(k)} = exp(A^{[k]})`. -/
theorem multCompound_exp (k : ℕ) {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    multCompound k (NormedSpace.exp A) = NormedSpace.exp (addCompound k A) := by
  let f : 𝕜 → Matrix (Fin (n.choose k)) (Fin (n.choose k)) 𝕜 :=
    fun t ↦ multCompound k (NormedSpace.exp (t • A))
  let g : 𝕜 → Matrix (Fin (n.choose k)) (Fin (n.choose k)) 𝕜 :=
    fun t ↦ NormedSpace.exp (t • (-addCompound k A))
  have hf0 : HasDerivAt f (addCompound k A) 0 := by
    have hfun : f = fun ε : 𝕜 ↦ ∑ i : Fin (n.choose k), ∑ j : Fin (n.choose k),
        multCompound k (NormedSpace.exp (ε • A)) i j • Matrix.single i j (1 : 𝕜) := by
      funext ε
      exact matrix_eq_sum_single _
    rw [hfun, matrix_eq_sum_single (addCompound k A)]
    refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
    exact (hasDerivAt_multCompound_exp_smul_zero A i j).smul_const (Matrix.single i j (1 : 𝕜))
  have hf : ∀ t : 𝕜, HasDerivAt f (addCompound k A * f t) t := by
    intro t
    have hshift : (fun s : 𝕜 ↦ f (s + t)) = fun s : 𝕜 ↦ f s * f t := by
      funext s
      change multCompound k (NormedSpace.exp ((s + t) • A)) =
        multCompound k (NormedSpace.exp (s • A)) * multCompound k (NormedSpace.exp (t • A))
      rw [← multCompound_mul, add_smul]
      congr 1
      have hcomm : Commute (s • A) (t • A) := by
        change (s • A) * (t • A) = (t • A) * (s • A)
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          smul_smul, mul_comm]
      exact Matrix.exp_add_of_commute (s • A) (t • A) hcomm
    have h1 : HasDerivAt (fun s : 𝕜 ↦ f (s + t)) (addCompound k A * f t) (t - t) := by
      rw [sub_self, hshift]
      exact hf0.mul_const (f t)
    have h2 : HasDerivAt (fun s : 𝕜 ↦ f (s - t + t)) (addCompound k A * f t) t :=
      h1.comp_sub_const t t
    have hfun_eq : (fun s : 𝕜 ↦ f (s - t + t)) = f := funext fun s ↦ by rw [sub_add_cancel]
    rwa [hfun_eq] at h2
  have hg : ∀ t : 𝕜, HasDerivAt g (g t * (-addCompound k A)) t := fun t ↦
    hasDerivAt_exp_smul_const (𝕂 := 𝕜) (-addCompound k A) t
  have hprod : ∀ t : 𝕜, HasDerivAt (fun s : 𝕜 ↦ g s * f s) 0 t := by
    intro t
    have h := (hg t).mul (hf t)
    have hzero : g t * (-addCompound k A) * f t + g t * (addCompound k A * f t) = 0 := by
      simp [mul_neg, neg_mul, mul_assoc]
    rwa [hzero] at h
  have hconst := is_const_of_deriv_eq_zero
    (f := fun s : 𝕜 ↦ g s * f s)
    (fun t ↦ (hprod t).differentiableAt)
    (fun t ↦ (hprod t).deriv) (1 : 𝕜) (0 : 𝕜)
  have h0 : g 0 * f 0 = 1 := by simp [f, g]
  rw [h0] at hconst
  have h1 : NormedSpace.exp (-addCompound k A) * multCompound k (NormedSpace.exp A) = 1 := by
    simpa [f, g] using hconst
  have hinv : NormedSpace.exp (addCompound k A) * NormedSpace.exp (-addCompound k A) = 1 := by
    rw [← Matrix.exp_add_of_commute (addCompound k A) (-addCompound k A)
      (Commute.neg_right rfl), add_neg_cancel, NormedSpace.exp_zero]
  calc
    multCompound k (NormedSpace.exp A)
      = 1 * multCompound k (NormedSpace.exp A) := (one_mul _).symm
    _ = (NormedSpace.exp (addCompound k A) * NormedSpace.exp (-addCompound k A)) *
          multCompound k (NormedSpace.exp A) := by rw [hinv]
    _ = NormedSpace.exp (addCompound k A) *
          (NormedSpace.exp (-addCompound k A) * multCompound k (NormedSpace.exp A)) := by
        rw [mul_assoc]
    _ = NormedSpace.exp (addCompound k A) := by rw [h1, mul_one]

/-! ### Upper-triangular structure and spectral properties via Schur triangularization -/

/-- The `k`-multiplicative compound of an upper-triangular matrix is upper triangular. -/
theorem isUpperTriangular_multCompound {k n : ℕ} {R : Type*} [CommRing R]
    {T : Matrix (Fin n) (Fin n) R} (hT : T.IsUpperTriangular) :
    (multCompound k T).IsUpperTriangular := by
  intro i j hji
  rw [lexEmbEquiv_lt_iff, lexLT_iff] at hji
  rcases hji with ⟨m, _, hm⟩
  let α := lexEmbEquiv k n i
  let β := lexEmbEquiv k n j
  rw [multCompound_apply, Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  suffices h0 : ∏ r : Fin k, T (α (σ r)) (β r) = 0 by
    change Equiv.Perm.sign σ • ∏ r : Fin k, T (α (σ r)) (β r) = 0
    rw [h0, smul_zero]
  have hex : ∃ r : Fin k, r ≤ m ∧ m ≤ σ r := by
    by_contra hall
    push Not at hall
    let A : Finset (Fin k) := Finset.univ.filter (· ≤ m)
    let B : Finset (Fin k) := Finset.univ.filter (· < m)
    have hsub : A.image σ ⊆ B := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨r, hr, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall r (Finset.mem_filter.mp hr).2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ σ.injective] at hle
    have hlt_card : B.card < A.card := by
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, le_rfl⟩, by simp [B]⟩
      · intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_of_lt (Finset.mem_filter.mp hx).2⟩
    omega
  rcases hex with ⟨r, hrm, hmσ⟩
  refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
  have hlt : β r < α (σ r) :=
    lt_of_le_of_lt (β.monotone hrm) (lt_of_lt_of_le hm (α.monotone hmσ))
  exact hT hlt

/-- Diagonal entries of the `k`-multiplicative compound of an upper-triangular matrix. -/
theorem multCompound_isUpperTriangular_diag {k n : ℕ} {R : Type*} [CommRing R]
    {T : Matrix (Fin n) (Fin n) R} (hT : T.IsUpperTriangular) (i : Fin (n.choose k)) :
    multCompound k T i i = ∏ r : Fin k, T (lexEmbEquiv k n i r) (lexEmbEquiv k n i r) := by
  rw [multCompound_apply]
  have hsub : (T.submatrix (lexEmbEquiv k n i) (lexEmbEquiv k n i)).IsUpperTriangular := by
    intro r s hsr
    exact hT ((lexEmbEquiv k n i).strictMono hsr)
  simpa using Matrix.det_of_isUpperTriangular hsub

/-- The `k`-additive compound of an upper-triangular matrix is upper triangular. -/
theorem isUpperTriangular_addCompound {k n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {T : Matrix (Fin n) (Fin n) 𝕜} (hT : T.IsUpperTriangular) :
    (addCompound k T).IsUpperTriangular := by
  intro i j hji
  rw [addCompound_apply]
  have hzero : (fun ε : 𝕜 ↦ multCompound k (1 + ε • T) i j) = fun _ ↦ 0 := by
    funext ε
    have htri : ((1 : Matrix (Fin n) (Fin n) 𝕜) + ε • T).IsUpperTriangular := by
      intro p q hqp
      have hne : p ≠ q := ne_of_gt hqp
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hne, hT hqp, smul_zero, add_zero]
    exact isUpperTriangular_multCompound htri hji
  rw [hzero, deriv_const]

private lemma multCompound_conjTranspose {k m n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) :
    multCompound k Aᴴ = (multCompound k A)ᴴ := by
  change multCompound k (Aᵀ.map (starRingEnd 𝕜)) = (multCompound k A)ᵀ.map (starRingEnd 𝕜)
  rw [← multCompound_map, multCompound_transpose]

private lemma multCompound_mem_unitaryGroup {k n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {U : Matrix (Fin n) (Fin n) 𝕜} (hU : U ∈ Matrix.unitaryGroup (Fin n) 𝕜) :
    multCompound k U ∈ Matrix.unitaryGroup (Fin (n.choose k)) 𝕜 := by
  rw [Matrix.mem_unitaryGroup_iff'] at hU ⊢
  rw [Matrix.star_eq_conjTranspose] at hU ⊢
  rw [← multCompound_conjTranspose, ← multCompound_mul, hU, multCompound_one]

/-- Joint Schur eigenvalue characterization of `A^{(k)}` and `A^{[k]}` over `ℂ`. -/
theorem exists_eigenvalues_multCompound_and_addCompound (k : ℕ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ lam : Fin n → ℂ,
      A.charpoly.roots = Finset.univ.val.map lam ∧
      (multCompound k A).charpoly.roots =
        Finset.univ.val.map (fun i : Fin (n.choose k) ↦ ∏ r : Fin k, lam (lexEmbEquiv k n i r)) ∧
      (addCompound k A).charpoly.roots =
        Finset.univ.val.map
          (fun i : Fin (n.choose k) ↦ ∑ r : Fin k, lam (lexEmbEquiv k n i r)) := by
  rcases Matrix.exists_mem_unitaryGroup_isUpperTriangular A with ⟨U, hU, hT⟩
  let T := star U * A * U
  refine ⟨fun r ↦ T r r, ?_, ?_, ?_⟩
  · exact Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT
  · have hUk := multCompound_mem_unitaryGroup (k := k) hU
    have hconj : star (multCompound k U) * multCompound k A * multCompound k U =
        multCompound k T := by
      rw [Matrix.star_eq_conjTranspose, ← multCompound_conjTranspose, ← multCompound_mul,
        ← multCompound_mul]
      rfl
    have hTk :
        (star (multCompound k U) * multCompound k A * multCompound k U).IsUpperTriangular := by
      rw [hconj]
      exact isUpperTriangular_multCompound hT
    have hroots := Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hUk hTk
    rw [hroots]
    congr 1
    funext i
    rw [hconj, multCompound_isUpperTriangular_diag hT]
  · have hUk := multCompound_mem_unitaryGroup (k := k) hU
    have hUstar_mul : star U * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
    have hU_mul_star : U * star U = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
    have hstar_unit : IsUnit (star U).det := by
      rw [← Matrix.isUnit_iff_isUnit_det]
      exact isUnit_iff_exists.mpr ⟨U, hUstar_mul, hU_mul_star⟩
    have hstar_inv : (star U)⁻¹ = U := Matrix.inv_eq_right_inv hUstar_mul
    have hUk_star_inv : (multCompound k (star U))⁻¹ = multCompound k U := by
      rw [multCompound_inv k hstar_unit, hstar_inv]
    have hconj : star (multCompound k U) * addCompound k A * multCompound k U =
        addCompound k T := by
      rw [Matrix.star_eq_conjTranspose, ← multCompound_conjTranspose,
        ← Matrix.star_eq_conjTranspose, ← hUk_star_inv, ← addCompound_conj k hstar_unit A,
        hstar_inv]
    have hTk :
        (star (multCompound k U) * addCompound k A * multCompound k U).IsUpperTriangular := by
      rw [hconj]
      exact isUpperTriangular_addCompound hT
    have hroots := Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hUk hTk
    rw [hroots]
    congr 1
    funext i
    rw [hconj, addCompound_apply_diag]

/-- Eigenvalues of the `k`-multiplicative compound are the `k`-products of eigenvalues of `A`. -/
theorem roots_charpoly_multCompound (k : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ lam : Fin n → ℂ,
      A.charpoly.roots = Finset.univ.val.map lam ∧
      (multCompound k A).charpoly.roots =
        Finset.univ.val.map
          (fun i : Fin (n.choose k) ↦ ∏ r : Fin k, lam (lexEmbEquiv k n i r)) := by
  rcases exists_eigenvalues_multCompound_and_addCompound k A with ⟨lam, hA, hM, _⟩
  exact ⟨lam, hA, hM⟩

/-- Eigenvalues of the `k`-additive compound are the `k`-sums of eigenvalues of `A`. -/
theorem roots_charpoly_addCompound (k : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ lam : Fin n → ℂ,
      A.charpoly.roots = Finset.univ.val.map lam ∧
      (addCompound k A).charpoly.roots =
        Finset.univ.val.map
          (fun i : Fin (n.choose k) ↦ ∑ r : Fin k, lam (lexEmbEquiv k n i r)) := by
  rcases exists_eigenvalues_multCompound_and_addCompound k A with ⟨lam, hA, _, hAdd⟩
  exact ⟨lam, hA, hAdd⟩

private lemma card_lexEmb_mem {k n : ℕ} (hk : 1 ≤ k) (x : Fin n) :
    (Finset.univ.filter fun i : Fin (n.choose k) ↦
      x ∈ Finset.image (lexEmbEquiv k n i) Finset.univ).card = (n - 1).choose (k - 1) := by
  let Sx : Finset (Finset (Fin n)) := (Finset.univ.erase x).powersetCard (k - 1)
  have hSx_card : Sx.card = (n - 1).choose (k - 1) := by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, Fintype.card_fin]
  rw [← hSx_card]
  refine Finset.card_bij
    (fun i _ ↦ (Finset.image (lexEmbEquiv k n i) Finset.univ).erase x) ?_ ?_ ?_
  · intro i hi
    have hx : x ∈ Finset.image (lexEmbEquiv k n i) Finset.univ := (Finset.mem_filter.mp hi).2
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro y hy
      exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hy, Finset.mem_univ y⟩
    · rw [Finset.card_erase_of_mem hx, image_lexEmbEquiv_card]
  · intro i₁ hi₁ i₂ hi₂ heq
    have hx₁ : x ∈ Finset.image (lexEmbEquiv k n i₁) Finset.univ := (Finset.mem_filter.mp hi₁).2
    have hx₂ : x ∈ Finset.image (lexEmbEquiv k n i₂) Finset.univ := (Finset.mem_filter.mp hi₂).2
    have himg : Finset.image (lexEmbEquiv k n i₁) Finset.univ =
        Finset.image (lexEmbEquiv k n i₂) Finset.univ := by
      rw [← Finset.insert_erase hx₁, ← Finset.insert_erase hx₂, heq]
    exact image_lexEmbEquiv_inj himg
  · intro T hT
    rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
    have hxT : x ∉ T := fun hx ↦ (Finset.mem_erase.mp (hTsub hx)).1 rfl
    have hcard : (insert x T).card = k := by
      rw [Finset.card_insert_of_notMem hxT, hTcard]
      omega
    let i := (lexEmbEquiv k n).symm ((insert x T).orderEmbOfFin hcard)
    have himg : Finset.image (lexEmbEquiv k n i) Finset.univ = insert x T := by
      have h1 : lexEmbEquiv k n i = (insert x T).orderEmbOfFin hcard :=
        Equiv.apply_symm_apply _ _
      rw [h1]
      ext y
      simp
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, ?_⟩
    · rw [himg]
      exact Finset.mem_insert_self x T
    · rw [himg, Finset.erase_insert hxT]

private lemma prod_lexEmb_eq_pow {k n : ℕ} (hk : 1 ≤ k)
    {M : Type*} [CommMonoid M] (d : Fin n → M) :
    ∏ i : Fin (n.choose k), ∏ r : Fin k, d (lexEmbEquiv k n i r) =
      (∏ x : Fin n, d x) ^ (n - 1).choose (k - 1) := by
  have hinner : ∀ i : Fin (n.choose k),
      ∏ r : Fin k, d (lexEmbEquiv k n i r) =
        ∏ x : Fin n, if x ∈ Finset.image (lexEmbEquiv k n i) Finset.univ then d x else 1 := by
    intro i
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.prod_image (fun a _ b _ h ↦ (lexEmbEquiv k n i).injective h)]
  simp_rw [hinner]
  rw [Finset.prod_comm, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [← Finset.prod_filter, Finset.prod_const, card_lexEmb_mem hk x]

private lemma sum_lexEmb_eq_nsmul {k n : ℕ} (hk : 1 ≤ k)
    {M : Type*} [AddCommMonoid M] (d : Fin n → M) :
    ∑ i : Fin (n.choose k), ∑ r : Fin k, d (lexEmbEquiv k n i r) =
      ((n - 1).choose (k - 1)) • ∑ x : Fin n, d x := by
  have hinner : ∀ i : Fin (n.choose k),
      ∑ r : Fin k, d (lexEmbEquiv k n i r) =
        ∑ x : Fin n, if x ∈ Finset.image (lexEmbEquiv k n i) Finset.univ then d x else 0 := by
    intro i
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_image (fun a _ b _ h ↦ (lexEmbEquiv k n i).injective h)]
  simp_rw [hinner]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, card_lexEmb_mem hk x]

/-- Sylvester–Franke determinant identity over `ℂ`: `det(A^{(k)}) = det(A)^{\binom{n-1}{k-1}}`. -/
theorem det_multCompound {k n : ℕ} (hk : 1 ≤ k)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (multCompound k A).det = A.det ^ ((n - 1).choose (k - 1)) := by
  rcases Matrix.exists_mem_unitaryGroup_isUpperTriangular A with ⟨U, hU, hT⟩
  have hUk := multCompound_mem_unitaryGroup (k := k) hU
  have hconj : star (multCompound k U) * multCompound k A * multCompound k U =
      multCompound k (star U * A * U) := by
    rw [Matrix.star_eq_conjTranspose, ← multCompound_conjTranspose, ← multCompound_mul,
      ← multCompound_mul]
    rfl
  have hTk : (star (multCompound k U) * multCompound k A * multCompound k U).IsUpperTriangular := by
    rw [hconj]
    exact isUpperTriangular_multCompound hT
  rw [Matrix.det_eq_prod_diag_of_mem_unitaryGroup_isUpperTriangular hUk hTk,
    Matrix.det_eq_prod_diag_of_mem_unitaryGroup_isUpperTriangular hU hT]
  simp_rw [hconj, multCompound_isUpperTriangular_diag hT]
  exact prod_lexEmb_eq_pow hk (fun x ↦ (star U * A * U) x x)

/-- Sylvester–Franke determinant identity over `ℝ`: `det(A^{(k)}) = det(A)^{\binom{n-1}{k-1}}`. -/
theorem det_multCompound_real {k n : ℕ} (hk : 1 ≤ k)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (multCompound k A).det = A.det ^ ((n - 1).choose (k - 1)) := by
  apply Complex.ofReal_injective
  have h1 : ((multCompound k A).det : ℂ) = (multCompound k (A.map Complex.ofReal)).det := by
    change Complex.ofRealHom (multCompound k A).det = _
    rw [RingHom.map_det]
    change ((multCompound k A).map Complex.ofRealHom).det = _
    rw [multCompound_map]
    rfl
  have h2 : (A.det : ℂ) = (A.map Complex.ofReal).det := by
    change Complex.ofRealHom A.det = _
    rw [RingHom.map_det]
    rfl
  rw [h1, Complex.ofReal_pow, h2]
  exact det_multCompound hk (A.map Complex.ofReal)

/-- Trace identity for the `k`-additive compound: `tr(A^{[k]}) = \binom{n-1}{k-1} tr(A)`. -/
theorem trace_addCompound {k n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hk : 1 ≤ k)
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    (addCompound k A).trace = ((n - 1).choose (k - 1) : 𝕜) * A.trace := by
  rw [Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, addCompound_apply_diag]
  rw [sum_lexEmb_eq_nsmul hk (fun x ↦ A x x), nsmul_eq_mul]

/-- The `k`-additive compound preserves matrix symmetry. -/
theorem isSymm_addCompound {k n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsSymm) :
    (addCompound k A).IsSymm := by
  rw [Matrix.IsSymm, ← addCompound_transpose, hA]

/-- The `k`-additive compound preserves Hermitian symmetry. -/
theorem isHermitian_addCompound {k n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) :
    (addCompound k A).IsHermitian := by
  change (addCompound k A)ᵀ.map star = addCompound k A
  rw [← addCompound_transpose, addCompound_map_star]
  exact congrArg (addCompound k) hA

/-- Unitary diagonalization of the `k`-additive compound of a Hermitian matrix. -/
theorem addCompound_isHermitian_eq_conj_diagonal {k n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {S : Matrix (Fin n) (Fin n) 𝕜} (hS : S.IsHermitian) :
    let U : Matrix (Fin n) (Fin n) 𝕜 := hS.eigenvectorUnitary
    addCompound k S =
      multCompound k U *
        Matrix.diagonal (fun i : Fin (n.choose k) ↦
          ∑ r : Fin k, (hS.eigenvalues (lexEmbEquiv k n i r) : 𝕜)) *
        (multCompound k U)ᴴ := by
  intro U
  have hUmem : U ∈ Matrix.unitaryGroup (Fin n) 𝕜 := hS.eigenvectorUnitary.2
  have hU_mul_star : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff).mp hUmem
  have hstar_mul_U : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hUmem
  have hU_unit : IsUnit U.det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_exists.mpr ⟨Uᴴ, hU_mul_star, hstar_mul_U⟩
  have hU_inv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv hU_mul_star
  have hUk_inv : (multCompound k U)⁻¹ = (multCompound k U)ᴴ := by
    rw [multCompound_inv k hU_unit, hU_inv, multCompound_conjTranspose]
  have hspec : S = U * Matrix.diagonal (RCLike.ofReal ∘ hS.eigenvalues) * U⁻¹ := by
    rw [hU_inv, ← Matrix.star_eq_conjTranspose]
    simpa [U, Unitary.conjStarAlgAut_apply] using hS.spectral_theorem
  conv_lhs => rw [hspec]
  rw [addCompound_conj k hU_unit, addCompound_diagonal, hUk_inv]
  rfl

/-- Multiset of eigenvalues of `A^{[k]}` for a Hermitian matrix `A` consists of all `k`-sums of
eigenvalues of `A`. -/
theorem eigenvalues_addCompound_isHermitian {k n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {S : Matrix (Fin n) (Fin n) 𝕜} (hS : S.IsHermitian) :
    Finset.univ.val.map (isHermitian_addCompound (k := k) hS).eigenvalues =
      Finset.univ.val.map
        (fun i : Fin (n.choose k) ↦ ∑ r : Fin k, hS.eigenvalues (lexEmbEquiv k n i r)) := by
  let hSk := isHermitian_addCompound (k := k) hS
  let d : Fin (n.choose k) → ℝ := fun i ↦ ∑ r : Fin k, hS.eigenvalues (lexEmbEquiv k n i r)
  let U : Matrix (Fin n) (Fin n) 𝕜 := hS.eigenvectorUnitary
  have hUk : multCompound k U ∈ Matrix.unitaryGroup (Fin (n.choose k)) 𝕜 :=
    multCompound_mem_unitaryGroup hS.eigenvectorUnitary.2
  have hconj : star (multCompound k U) * addCompound k S * multCompound k U =
      Matrix.diagonal (RCLike.ofReal ∘ d) := by
    have h1 := addCompound_isHermitian_eq_conj_diagonal (k := k) hS
    rw [Matrix.star_eq_conjTranspose, h1]
    have hL : (multCompound k U)ᴴ * multCompound k U = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hUk
    have hdiag : (fun i : Fin (n.choose k) ↦
        ∑ r : Fin k, (hS.eigenvalues (lexEmbEquiv k n i r) : 𝕜)) = RCLike.ofReal ∘ d := by
      funext i
      simp [d, map_sum]
    rw [hdiag, ← mul_assoc, ← mul_assoc, hL, one_mul, mul_assoc, hL, mul_one]
  have hdiag_tri :
      (star (multCompound k U) * addCompound k S * multCompound k U).IsUpperTriangular := by
    rw [hconj]
    intro i j hji
    exact Matrix.diagonal_apply_ne _ (ne_of_gt hji)
  have hroots1 :=
    Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hUk hdiag_tri
  let V : Matrix (Fin (n.choose k)) (Fin (n.choose k)) 𝕜 := hSk.eigenvectorUnitary
  have hV : V ∈ Matrix.unitaryGroup (Fin (n.choose k)) 𝕜 := hSk.eigenvectorUnitary.2
  have hconjV : star V * addCompound k S * V =
      Matrix.diagonal (RCLike.ofReal ∘ hSk.eigenvalues) := by
    have hspec : addCompound k S =
        V * Matrix.diagonal (RCLike.ofReal ∘ hSk.eigenvalues) * Vᴴ := by
      rw [← Matrix.star_eq_conjTranspose]
      simpa [V, Unitary.conjStarAlgAut_apply] using hSk.spectral_theorem
    have hL : Vᴴ * V = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hV
    calc
      star V * addCompound k S * V
        = Vᴴ * (V * Matrix.diagonal (RCLike.ofReal ∘ hSk.eigenvalues) * Vᴴ) * V := by
          rw [Matrix.star_eq_conjTranspose, ← hspec]
      _ = (Vᴴ * V) * Matrix.diagonal (RCLike.ofReal ∘ hSk.eigenvalues) * (Vᴴ * V) := by
          simp only [mul_assoc]
      _ = Matrix.diagonal (RCLike.ofReal ∘ hSk.eigenvalues) := by
          rw [hL, one_mul, mul_one]
  have htriV : (star V * addCompound k S * V).IsUpperTriangular := by
    rw [hconjV]
    intro i j hji
    exact Matrix.diagonal_apply_ne _ (ne_of_gt hji)
  have hroots2 :=
    Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hV htriV
  have hA : (addCompound k S).charpoly.roots =
      Finset.univ.val.map (RCLike.ofReal ∘ hSk.eigenvalues) := by
    rw [hroots2]
    congr 1
    funext i
    rw [hconjV, Matrix.diagonal_apply_eq]
  have hB : (addCompound k S).charpoly.roots = Finset.univ.val.map (RCLike.ofReal ∘ d) := by
    rw [hroots1]
    congr 1
    funext i
    rw [hconj, Matrix.diagonal_apply_eq]
  have hmult : Finset.univ.val.map (RCLike.ofReal ∘ hSk.eigenvalues) =
      Finset.univ.val.map (RCLike.ofReal ∘ d) := hA.symm.trans hB
  rw [← Multiset.map_map, ← Multiset.map_map] at hmult
  exact Multiset.map_injective RCLike.ofReal_injective hmult

/-! ### Explicit `3 × 3` second additive compound example -/

private def emb23_0 : Fin 2 ↪o Fin 3 :=
  OrderEmbedding.ofStrictMono ![0, 1] (by decide)

private def emb23_1 : Fin 2 ↪o Fin 3 :=
  OrderEmbedding.ofStrictMono ![0, 2] (by decide)

private def emb23_2 : Fin 2 ↪o Fin 3 :=
  OrderEmbedding.ofStrictMono ![1, 2] (by decide)

private lemma lexEmbEquiv_2_3_values :
    lexEmbEquiv 2 3 ⟨0, by decide⟩ = emb23_0 ∧
    lexEmbEquiv 2 3 ⟨1, by decide⟩ = emb23_1 ∧
    lexEmbEquiv 2 3 ⟨2, by decide⟩ = emb23_2 := by
  let i0 := (lexEmbEquiv 2 3).symm emb23_0
  let i1 := (lexEmbEquiv 2 3).symm emb23_1
  let i2 := (lexEmbEquiv 2 3).symm emb23_2
  have h01 : i0 < i1 := by
    rw [lexEmbEquiv_lt_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply, lexLT_iff]
    refine ⟨1, fun r hr ↦ ?_, by decide⟩
    fin_cases r
    · rfl
    · exact absurd hr (by decide)
  have h12 : i1 < i2 := by
    rw [lexEmbEquiv_lt_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply, lexLT_iff]
    exact ⟨0, fun r hr ↦ by omega, by decide⟩
  have hlt2 : i2.val < 3 := i2.isLt
  have h01' : i0.val < i1.val := h01
  have h12' : i1.val < i2.val := h12
  have hi0 : i0 = ⟨0, by decide⟩ := by ext; simp; omega
  have hi1 : i1 = ⟨1, by decide⟩ := by ext; simp; omega
  have hi2 : i2 = ⟨2, by decide⟩ := by ext; simp; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [← hi0]; exact Equiv.apply_symm_apply _ _
  · rw [← hi1]; exact Equiv.apply_symm_apply _ _
  · rw [← hi2]; exact Equiv.apply_symm_apply _ _

/-- Explicit `3 × 3` matrix formula for the second additive compound `A^{[2]}`. -/
theorem addCompound_two_fin3 (A : Matrix (Fin 3) (Fin 3) ℝ) :
    addCompound 2 A =
      ![![A 0 0 + A 1 1, A 1 2, -A 0 2],
        ![A 2 1, A 0 0 + A 2 2, A 0 1],
        ![-A 2 0, A 1 0, A 1 1 + A 2 2]] := by
  obtain ⟨h0, h1, h2⟩ := lexEmbEquiv_2_3_values
  let c0 : Fin (Nat.choose 3 2) := ⟨0, by decide⟩
  let c1 : Fin (Nat.choose 3 2) := ⟨1, by decide⟩
  let c2 : Fin (Nat.choose 3 2) := ⟨2, by decide⟩
  ext i j
  change addCompound 2 A i j =
    (![![A 0 0 + A 1 1, A 1 2, -A 0 2],
      ![A 2 1, A 0 0 + A 2 2, A 0 1],
      ![-A 2 0, A 1 0, A 1 1 + A 2 2]] : Matrix (Fin 3) (Fin 3) ℝ) i j
  fin_cases i <;> fin_cases j
  · change addCompound 2 A c0 c0 = A 0 0 + A 1 1
    rw [addCompound_apply_diag, Fin.sum_univ_two, h0]; rfl
  · change addCompound 2 A c0 c1 = A 1 2
    rw [addCompound_apply_diff_one A c0 c1 1 1 (by rw [h0, h1]; decide) (by rw [h0, h1]; decide),
      h0, h1]
    simp [emb23_0, emb23_1]
  · change addCompound 2 A c0 c2 = -A 0 2
    rw [addCompound_apply_diff_one A c0 c2 0 1 (by rw [h0, h2]; decide) (by rw [h0, h2]; decide),
      h0, h2]
    simp [emb23_0, emb23_2]
  · change addCompound 2 A c1 c0 = A 2 1
    rw [addCompound_apply_diff_one A c1 c0 1 1 (by rw [h1, h0]; decide) (by rw [h1, h0]; decide),
      h1, h0]
    simp [emb23_1, emb23_0]
  · change addCompound 2 A c1 c1 = A 0 0 + A 2 2
    rw [addCompound_apply_diag, Fin.sum_univ_two, h1]; rfl
  · change addCompound 2 A c1 c2 = A 0 1
    rw [addCompound_apply_diff_one A c1 c2 0 0 (by rw [h1, h2]; decide) (by rw [h1, h2]; decide),
      h1, h2]
    simp [emb23_1, emb23_2]
  · change addCompound 2 A c2 c0 = -A 2 0
    rw [addCompound_apply_diff_one A c2 c0 1 0 (by rw [h2, h0]; decide) (by rw [h2, h0]; decide),
      h2, h0]
    simp [emb23_2, emb23_0]
  · change addCompound 2 A c2 c1 = A 1 0
    rw [addCompound_apply_diff_one A c2 c1 0 0 (by rw [h2, h1]; decide) (by rw [h2, h1]; decide),
      h2, h1]
    simp [emb23_2, emb23_1]
  · change addCompound 2 A c2 c2 = A 1 1 + A 2 2
    rw [addCompound_apply_diag, Fin.sum_univ_two, h2]; rfl

end Papers.arxiv_2209_01046
