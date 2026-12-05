module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juhi Jaiswal, Thomas Berger, Nutan Kumar
   Tomar, "Partial impulse observability of linear descriptor systems", arXiv:2201.07575v1,
   https://arxiv.org/abs/2201.07575, DOI: https://doi.org/10.1016/j.sysconle.2022.105352.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.KroneckerCanonicalForm
public import Papers.arxiv_2201_07575.Defs
import Mathlib.Data.Fintype.BigOperators

/-!
# Complex Equivalence, Strict Pencil Equivalence, and KCF Block Solution Analysis

This module proves Remark 4, the equivalence between real and complex partial
impulse observability, strict pencil equivalence invariance of partial impulse observability,
and the Kronecker canonical form (KCF) block solution analysis S1--S4 and Remark 3 from
Section 1 (`main.tex:199-201`), Section 2 (`main.tex:149-192`), and Section 3 (`main.tex:293-408`)
of Jaiswal, Berger, and Tomar (`arXiv:2201.07575v1`). All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2201_07575

open Filter Topology Matrix Set
open scoped BigOperators

/-! ### 1. Remark 4: I-observability vs. partial impulse observability -/

/-- Remark 4 (, `main.tex:199-201`), forward implication:
I-observability of $(E, A, C)$ implies partial impulse observability of $(E, A, C)$ with respect
to any matrix $L \in \mathbb{R}^{r \times n}$. -/
theorem IsImpulseObservable.isPartiallyImpulseObservable {m n p r : ℕ}
    {E A : Matrix (Fin m) (Fin n) ℝ} {C : Matrix (Fin p) (Fin n) ℝ}
    (h : IsImpulseObservable E A C) (L : Matrix (Fin r) (Fin n) ℝ) :
    IsPartiallyImpulseObservable E A C L := by
  rw [isPartiallyImpulseObservable_iff_forall_sol]
  rw [isImpulseObservable_def] at h
  intro x hx hy t ht i
  have hx0 : ∀ j : Fin n, (x j).impulse t = 0 := h x hx hy t ht
  ext k
  simp [hx0, mulVec, dotProduct]

/-- Remark 4 (, `main.tex:199-201`), failure of the converse implication in general:
there exist $(E, A, C)$ and $L$ such that $(E, A, C)$ is partially impulse observable with respect
to $L$, but $(E, A, C)$ is not I-observable. -/
theorem exists_isPartiallyImpulseObservable_and_not_isImpulseObservable :
    ∃ (E A C L : Matrix (Fin 1) (Fin 1) ℝ),
      IsPartiallyImpulseObservable E A C L ∧ ¬ IsImpulseObservable E A C := by
  refine ⟨0, 0, 0, 0, ?_, ?_⟩
  · rw [isPartiallyImpulseObservable_iff_forall_sol]
    intro x _ _ t _ i
    simp
  · rw [isImpulseObservable_def]
    intro h
    let x : Fin 1 → PwSmoothDist := fun _ ↦ diracImpulse 0 0
    have hx : SatisfiesDescriptorSysOnIciZero (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 x := by
      rw [satisfiesDescriptorSysOnIciZero_iff]
      intro i
      simp only [distVec_zero_matrix, Pi.zero_apply]
      exact PwSmoothDist.EqOnIciZero.refl 0
    have hy : ∀ t ≥ 0, ∀ i : Fin 1, (distVec (0 : Matrix (Fin 1) (Fin 1) ℝ) x i).impulse t = 0 := by
      intro t _ i
      simp
    have h0 := h x hx hy 0 (le_refl 0) 0
    have h1 : (x 0).impulse 0 0 = 1 := by
      change (diracImpulse 0 0).impulse 0 0 = 1
      simp
    rw [h0] at h1
    exact zero_ne_one h1

/-! ### 2. Real/complex equivalence and strict pencil equivalence invariance -/

private theorem distVecC_map_ofReal_re {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → PwSmoothDistC) (i : Fin m) :
    (distVecC (M.map Complex.ofReal) x i).re = distVec M (fun j ↦ (x j).re) i := by
  simp [distVecC_def, distVec_def]
private theorem distVecC_map_ofReal_im {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : Fin n → PwSmoothDistC) (i : Fin m) :
    (distVecC (M.map Complex.ofReal) x i).im = distVec M (fun j ↦ (x j).im) i := by
  simp [distVecC_def, distVec_def]

private theorem distVecC_eqOnIciZero {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    {x y : Fin n → PwSmoothDistC} (h : ∀ j, PwSmoothDistC.EqOnIciZero (x j) (y j)) (i : Fin m) :
    PwSmoothDistC.EqOnIciZero (distVecC M x i) (distVecC M y i) := by
  rw [PwSmoothDistC.eqOnIciZero_iff_reg_impulse]
  refine ⟨fun t ht ↦ ?_, fun t ht k ↦ ?_⟩
  · simp only [distVecC_reg, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [((PwSmoothDistC.eqOnIciZero_iff_reg_impulse _ _).mp (h j)).1 t ht]
  · simp only [distVecC_impulse, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [((PwSmoothDistC.eqOnIciZero_iff_reg_impulse _ _).mp (h j)).2 t ht k]

/-- Real partial impulse observability of `(E, A, C)` with respect to `L` is equivalent to complex
partial impulse observability of the complexified matrices `(E, A, C, L)`. -/
theorem isPartiallyImpulseObservable_iff_complex {m n p r : ℕ}
    (E A : Matrix (Fin m) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (L : Matrix (Fin r) (Fin n) ℝ) :
    IsPartiallyImpulseObservable E A C L ↔
      IsPartiallyImpulseObservableC (E.map Complex.ofReal) (A.map Complex.ofReal)
        (C.map Complex.ofReal) (L.map Complex.ofReal) := by
  rw [isPartiallyImpulseObservable_iff_forall_sol, isPartiallyImpulseObservableC_def]
  constructor
  · intro h x hx hy t ht i k
    have hx_re : SatisfiesDescriptorSysOnIciZero E A (fun j ↦ (x j).re) :=
      (satisfiesDescriptorSysOnIciZero_iff E A _).mpr fun a ↦ by
        have ha := ((PwSmoothDistC.eqOnIciZero_def _ _).mp
          ((satisfiesDescriptorSysOnIciZeroC_iff _ _ _).mp hx a)).1
        rw [distVecC_map_ofReal_re, distVecC_map_ofReal_re] at ha
        simpa using ha
    have hx_im : SatisfiesDescriptorSysOnIciZero E A (fun j ↦ (x j).im) :=
      (satisfiesDescriptorSysOnIciZero_iff E A _).mpr fun a ↦ by
        have ha := ((PwSmoothDistC.eqOnIciZero_def _ _).mp
          ((satisfiesDescriptorSysOnIciZeroC_iff _ _ _).mp hx a)).2
        rw [distVecC_map_ofReal_im, distVecC_map_ofReal_im] at ha
        simpa using ha
    have hy_re : ∀ s ≥ 0, ∀ j : Fin p, (distVec C (fun b ↦ (x b).re) j).impulse s = 0 :=
      fun s hs j ↦ Finsupp.ext fun q ↦ by
        simpa only [PwSmoothDistC.impulse_re, distVecC_map_ofReal_re, Complex.zero_re,
          Finsupp.zero_apply] using congrArg Complex.re (hy s hs j q)
    have hy_im : ∀ s ≥ 0, ∀ j : Fin p, (distVec C (fun b ↦ (x b).im) j).impulse s = 0 :=
      fun s hs j ↦ Finsupp.ext fun q ↦ by
        simpa only [PwSmoothDistC.impulse_im, distVecC_map_ofReal_im, Complex.zero_im,
          Finsupp.zero_apply] using congrArg Complex.im (hy s hs j q)
    exact Complex.ext
      (by simp only [PwSmoothDistC.impulse_re, distVecC_map_ofReal_re,
            h _ hx_re hy_re t ht i, Finsupp.zero_apply, Complex.zero_re])
      (by simp only [PwSmoothDistC.impulse_im, distVecC_map_ofReal_im,
            h _ hx_im hy_im t ht i, Finsupp.zero_apply, Complex.zero_im])
  · intro hC x hx hy t ht i
    let xC : Fin n → PwSmoothDistC := fun j ↦ PwSmoothDistC.ofReal (x j)
    have hxC : SatisfiesDescriptorSysOnIciZeroC (E.map Complex.ofReal) (A.map Complex.ofReal) xC :=
      (satisfiesDescriptorSysOnIciZeroC_iff _ _ _).mpr fun a ↦ by
        rw [PwSmoothDistC.eqOnIciZero_def, distVecC_map_ofReal_re, distVecC_map_ofReal_re,
          distVecC_map_ofReal_im, distVecC_map_ofReal_im]
        refine ⟨by simpa [xC] using (satisfiesDescriptorSysOnIciZero_iff E A x).mp hx a, ?_⟩
        rw [PwSmoothDist.eqOnIciZero_iff]
        exact ⟨fun s _ ↦ by simp [xC, mulVec, dotProduct],
          fun s _ ↦ by ext q; simp [xC, mulVec, dotProduct]⟩
    exact Finsupp.ext fun k ↦ by
      simpa [xC] using congrArg Complex.re
        (hC xC hxC (fun s hs j q ↦ by simp [xC, hy s hs j]) t ht i k)

private theorem satisfiesDescriptorSysOnIciZeroC_strictEquiv {m n : ℕ}
    (E A : Matrix (Fin m) (Fin n) ℂ) (P : Matrix (Fin m) (Fin m) ℂ)
    (Q : Matrix (Fin n) (Fin n) ℂ) (hP : IsUnit P) (x : Fin n → PwSmoothDistC) :
    SatisfiesDescriptorSysOnIciZeroC (P * E * Q) (P * A * Q) x ↔
      SatisfiesDescriptorSysOnIciZeroC E A (distVecC Q x) := by
  rcases hP with ⟨uP, rfl⟩
  have hd : distVecC Q (fun j ↦ (x j).deriv) = fun j ↦ (distVecC Q x j).deriv :=
    funext fun j ↦ by simp
  rw [satisfiesDescriptorSysOnIciZeroC_iff, satisfiesDescriptorSysOnIciZeroC_iff]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have h1 := distVecC_eqOnIciZero uP.inv (fun a ↦ h a) i
    rwa [← distVecC_mul, ← distVecC_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, uP.inv_val, Matrix.one_mul, Matrix.one_mul,
      distVecC_mul, distVecC_mul, hd] at h1
  · have h1 := distVecC_eqOnIciZero uP.val (fun a ↦ h a) i
    rwa [← hd, ← distVecC_mul, ← distVecC_mul, ← distVecC_mul, ← distVecC_mul] at h1

/-- Complex partial impulse observability is invariant under strict pencil equivalence
`(E, A, C, L) ↦ (P * E * Q, P * A * Q, C * Q, L * Q)` for invertible `P` and `Q`. -/
theorem isPartiallyImpulseObservableC_iff_strictEquiv {m n p r : ℕ}
    (E A : Matrix (Fin m) (Fin n) ℂ) (C : Matrix (Fin p) (Fin n) ℂ)
    (L : Matrix (Fin r) (Fin n) ℂ)
    (P : Matrix (Fin m) (Fin m) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ)
    (hP : IsUnit P) (hQ : IsUnit Q) :
    IsPartiallyImpulseObservableC E A C L ↔
      IsPartiallyImpulseObservableC (P * E * Q) (P * A * Q) (C * Q) (L * Q) := by
  rcases hQ with ⟨uQ, rfl⟩
  rw [isPartiallyImpulseObservableC_def, isPartiallyImpulseObservableC_def]
  constructor
  · intro h x hx hy t ht i k
    have hx' := (satisfiesDescriptorSysOnIciZeroC_strictEquiv E A P uQ.val hP x).mp hx
    simpa [distVecC_mul] using
      h (distVecC uQ.val x) hx' (fun s hs j q ↦ by simpa [distVecC_mul] using hy s hs j q) t ht i k
  · intro h x hx hy t ht i k
    let x' := distVecC uQ.inv x
    have hQx' : distVecC uQ.val x' = x := by simp [x', ← distVecC_mul]
    have hx' :=
      (satisfiesDescriptorSysOnIciZeroC_strictEquiv E A P uQ.val hP x').mpr (by rwa [hQx'])
    have hz' := h x' hx' (fun s hs j q ↦ by rw [distVecC_mul, hQx']; exact hy s hs j q) t ht i k
    rwa [distVecC_mul, hQx'] at hz'

/-! ### 3. Solution analysis S1 -/

private theorem s1_impulse_iter {n₁ n₂ : ℕ}
    (A₁ : Matrix (Fin n₁) (Fin n₁) ℂ) (A₂ : Matrix (Fin n₁) (Fin n₂) ℂ)
    (a : ℕ → Fin n₁ → ℂ) (b : ℕ → Fin n₂ → ℂ)
    (hstep : ∀ k : ℕ, a k = A₁ *ᵥ a (k + 1) + A₂ *ᵥ b (k + 1)) :
    ∀ m r : ℕ,
      a r = A₁ ^ m *ᵥ a (r + m) + ∑ i ∈ Finset.range m, (A₁ ^ i * A₂) *ᵥ b (r + 1 + i) := by
  intro m; induction m with
  | zero => intro r; simp
  | succ m ih =>
    intro r
    rw [ih r, hstep (r + m), mulVec_add, mulVec_mulVec, mulVec_mulVec, ← pow_succ,
      Finset.sum_range_succ, show r + (m + 1) = r + m + 1 by omega,
      show r + 1 + m = r + m + 1 by omega]
    abel

/-- Solution analysis S1: if $A_1^{h_1} = 0$ and
$\dot{x}_1 = A_1 x_1 + A_2 x_2$ on `[0, ∞)`, then for all `t ≥ 0` and `r : ℕ`,
$x_1[t]_r = \sum_{i=0}^{h_1-1} A_1^i A_2 x_2[t]_{r + 1 + i}$. -/
theorem s1_impulse_eq {n₁ n₂ : ℕ}
    (A₁ : Matrix (Fin n₁) (Fin n₁) ℂ) (A₂ : Matrix (Fin n₁) (Fin n₂) ℂ)
    {h₁ : ℕ} (hA₁ : A₁ ^ h₁ = 0)
    {x₁ : Fin n₁ → PwSmoothDistC} {x₂ : Fin n₂ → PwSmoothDistC}
    (hsol : ∀ i : Fin n₁,
      PwSmoothDistC.EqOnIciZero (x₁ i).deriv (distVecC A₁ x₁ i + distVecC A₂ x₂ i))
    {t : ℝ} (ht : t ≥ 0) (r : ℕ) :
    (fun i ↦ (x₁ i).impulse t r) =
      ∑ i ∈ Finset.range h₁, (A₁ ^ i * A₂) *ᵥ (fun j ↦ (x₂ j).impulse t (r + 1 + i)) := by
  have hstep : ∀ k : ℕ, (fun i ↦ (x₁ i).impulse t k) =
      A₁ *ᵥ (fun i ↦ (x₁ i).impulse t (k + 1)) + A₂ *ᵥ (fun j ↦ (x₂ j).impulse t (k + 1)) := by
    intro k; funext i
    simpa using ((PwSmoothDistC.eqOnIciZero_iff_reg_impulse _ _).mp (hsol i)).2 t ht (k + 1)
  have hiter := s1_impulse_iter A₁ A₂ (fun k i ↦ (x₁ i).impulse t k)
    (fun k j ↦ (x₂ j).impulse t k) hstep h₁ r
  rwa [hA₁, zero_mulVec, zero_add] at hiter

/-- Constructed impulsive free input $x_2 = \sum_{k=0}^{l} v_k \delta_0^{(k)}$ (`main.tex:307`). -/
noncomputable def s1ConstructX2 {n₂ : ℕ} (l : ℕ)
    (v : Fin (l + 1) → (Fin n₂ → ℂ)) : Fin n₂ → PwSmoothDistC :=
  fun j ↦ ∑ k : Fin (l + 1), v k j • diracImpulseC 0 k.1

/-- Constructed state $x_1$ via Equation (17) (, `main.tex:314-316`). -/
noncomputable def s1ConstructX1 {n₁ n₂ : ℕ}
    (A₁ : Matrix (Fin n₁) (Fin n₁) ℂ) (A₂ : Matrix (Fin n₁) (Fin n₂) ℂ)
    (h₁ l : ℕ) (v : Fin (l + 1) → (Fin n₂ → ℂ)) : Fin n₁ → PwSmoothDistC :=
  fun a ↦ ∑ i ∈ Finset.range h₁, ∑ k : Fin (l + 1),
    ((A₁ ^ i * A₂) *ᵥ v k) a • polyConvDiracC 0 i k.1

/-- `(s1ConstructX1, s1ConstructX2)` satisfies $\dot{x}_1 = A_1 x_1 + A_2 x_2$ on `[0, ∞)`. -/
theorem s1Construct_satisfies {n₁ n₂ : ℕ}
    (A₁ : Matrix (Fin n₁) (Fin n₁) ℂ) (A₂ : Matrix (Fin n₁) (Fin n₂) ℂ)
    {h₁ : ℕ} (hA₁ : A₁ ^ h₁ = 0) (l : ℕ) (v : Fin (l + 1) → (Fin n₂ → ℂ)) :
    ∀ a : Fin n₁,
      PwSmoothDistC.EqOnIciZero
        (s1ConstructX1 A₁ A₂ h₁ l v a).deriv
        (distVecC A₁ (s1ConstructX1 A₁ A₂ h₁ l v) a + distVecC A₂ (s1ConstructX2 l v) a) := by
  intro a; cases h₁ with
  | zero =>
    have h10 : (1 : Matrix (Fin n₁) (Fin n₁) ℂ) a a = (0 : Matrix (Fin n₁) (Fin n₁) ℂ) a a :=
      congrArg (fun M : Matrix (Fin n₁) (Fin n₁) ℂ ↦ M a a) (by simpa using hA₁)
    simp at h10
  | succ m =>
    suffices hEq : (s1ConstructX1 A₁ A₂ (m + 1) l v a).deriv =
        distVecC A₁ (s1ConstructX1 A₁ A₂ (m + 1) l v) a + distVecC A₂ (s1ConstructX2 l v) a by
      rw [hEq]; exact PwSmoothDistC.EqOnIciZero.refl _
    have hLHS : (s1ConstructX1 A₁ A₂ (m + 1) l v a).deriv =
        (∑ i ∈ Finset.range m, ∑ k : Fin (l + 1),
          ((A₁ ^ (i + 1) * A₂) *ᵥ v k) a • polyConvDiracC 0 i k.1) +
        (∑ k : Fin (l + 1), (A₂ *ᵥ v k) a • diracImpulseC 0 k.1) := by
      simp only [s1ConstructX1, PwSmoothDistC.deriv_sum, PwSmoothDistC.deriv_smul]
      rw [Finset.sum_range_succ']; simp [pow_zero, Matrix.one_mul]
    have hA1 : distVecC A₁ (s1ConstructX1 A₁ A₂ (m + 1) l v) a =
        ∑ i ∈ Finset.range m, ∑ k : Fin (l + 1),
          ((A₁ ^ (i + 1) * A₂) *ᵥ v k) a • polyConvDiracC 0 i k.1 := by
      simp only [distVecC_def, s1ConstructX1, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      have hswap : ∀ i ∈ Finset.range (m + 1),
          ∑ b : Fin n₁, ∑ k : Fin (l + 1),
            (A₁ a b * ((A₁ ^ i * A₂) *ᵥ v k) b) • polyConvDiracC 0 i k.1 =
          ∑ k : Fin (l + 1), ((A₁ ^ (i + 1) * A₂) *ᵥ v k) a • polyConvDiracC 0 i k.1 := by
        intro i _; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ by
          rw [← Finset.sum_smul]; congr 1
          have hmul : (A₁ *ᵥ ((A₁ ^ i * A₂) *ᵥ v k)) a = ((A₁ ^ (i + 1) * A₂) *ᵥ v k) a := by
            rw [mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
          simpa [mulVec, dotProduct] using hmul
      rw [Finset.sum_congr rfl hswap, Finset.sum_range_succ]; simp [hA₁]
    have hA2 : distVecC A₂ (s1ConstructX2 l v) a =
        ∑ k : Fin (l + 1), (A₂ *ᵥ v k) a • diracImpulseC 0 k.1 := by
      simp only [distVecC_def, s1ConstructX2, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.sum_smul]; rfl
    rw [hLHS, hA1, hA2]

/-- Impulse of `s1ConstructX2` at `t = 0`. -/
theorem s1ConstructX2_impulse_zero {n₂ : ℕ} (l : ℕ)
    (v : Fin (l + 1) → (Fin n₂ → ℂ)) (b : Fin n₂) (r : ℕ) :
    (s1ConstructX2 l v b).impulse 0 r =
      if h : r ≤ l then v ⟨r, Nat.lt_succ_of_le h⟩ b else 0 := by
  simp only [s1ConstructX2, PwSmoothDistC.impulse_sum, PwSmoothDistC.impulse_smul,
    diracImpulseC_impulse, true_and]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨r, Nat.lt_succ_of_le h⟩]
    · simp
    · exact fun k _ hne ↦ by simp [show k.1 ≠ r from fun heq ↦ hne (Fin.ext heq)]
    · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
  · exact Finset.sum_eq_zero fun k _ ↦ by simp [show k.1 ≠ r by omega]

/-- Impulse of `s1ConstructX1` at `t = 0` (, `main.tex:321`). -/
theorem s1ConstructX1_impulse_zero {n₁ n₂ : ℕ}
    (A₁ : Matrix (Fin n₁) (Fin n₁) ℂ) (A₂ : Matrix (Fin n₁) (Fin n₂) ℂ)
    (h₁ l : ℕ) (v : Fin (l + 1) → (Fin n₂ → ℂ)) (a : Fin n₁) (r : ℕ) :
    (s1ConstructX1 A₁ A₂ h₁ l v a).impulse 0 r =
      ∑ i ∈ Finset.range h₁,
        if h : r + 1 + i ≤ l then
          ((A₁ ^ i * A₂) *ᵥ v ⟨r + 1 + i, Nat.lt_succ_of_le h⟩) a else 0 := by
  simp only [s1ConstructX1, PwSmoothDistC.impulse_sum, PwSmoothDistC.impulse_smul,
    polyConvDiracC_impulse_same]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨r + 1 + i, Nat.lt_succ_of_le h⟩]
    · simp [show ¬ (r + 1 + i ≤ i) by omega]
    · intro k _ hne; have : k.1 ≠ r + 1 + i := fun heq ↦ hne (Fin.ext heq)
      by_cases hki : k.1 ≤ i <;> simp [hki, show ¬ k.1 ≤ i → k.1 - i - 1 ≠ r by omega]
    · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
  · exact Finset.sum_eq_zero fun k _ ↦ by
      by_cases hki : k.1 ≤ i <;> simp [hki, show ¬ k.1 ≤ i → k.1 - i - 1 ≠ r by omega]

/-- Combined impulses of `(s1ConstructX1, s1ConstructX2)` at `t = 0`. -/
theorem s1Construct_impulse_zero {n₁ n₂ : ℕ}
    (A₁ : Matrix (Fin n₁) (Fin n₁) ℂ) (A₂ : Matrix (Fin n₁) (Fin n₂) ℂ)
    (h₁ l : ℕ) (v : Fin (l + 1) → (Fin n₂ → ℂ)) (a : Fin n₁) (b : Fin n₂) (r : ℕ) :
    (s1ConstructX2 l v b).impulse 0 r =
      (if h : r ≤ l then v ⟨r, Nat.lt_succ_of_le h⟩ b else 0) ∧
    (s1ConstructX1 A₁ A₂ h₁ l v a).impulse 0 r =
      ∑ i ∈ Finset.range h₁,
        if h : r + 1 + i ≤ l then
          ((A₁ ^ i * A₂) *ᵥ v ⟨r + 1 + i, Nat.lt_succ_of_le h⟩) a else 0 :=
  ⟨s1ConstructX2_impulse_zero l v b r, s1ConstructX1_impulse_zero A₁ A₂ h₁ l v a r⟩

/-- Impulses of `(s1ConstructX1, s1ConstructX2)` vanish for all `t > 0`. -/
theorem s1Construct_impulse_pos {n₁ n₂ : ℕ}
    (A₁ : Matrix (Fin n₁) (Fin n₁) ℂ) (A₂ : Matrix (Fin n₁) (Fin n₂) ℂ)
    (h₁ l : ℕ) (v : Fin (l + 1) → (Fin n₂ → ℂ)) {t : ℝ} (ht : t > 0)
    (a : Fin n₁) (b : Fin n₂) (r : ℕ) :
    (s1ConstructX1 A₁ A₂ h₁ l v a).impulse t r = 0 ∧
    (s1ConstructX2 l v b).impulse t r = 0 :=
  ⟨by simp [s1ConstructX1, polyConvDiracC_impulse_ne (ne_of_gt ht)],
   by simp [s1ConstructX2, ne_of_gt ht]⟩

@[simp] theorem s1ConstructX1_impulse_pos {n₁ n₂ : ℕ}
    (A₁ : Matrix (Fin n₁) (Fin n₁) ℂ) (A₂ : Matrix (Fin n₁) (Fin n₂) ℂ)
    (h₁ l : ℕ) (v : Fin (l + 1) → (Fin n₂ → ℂ)) {t : ℝ} (ht : t > 0)
    (a : Fin n₁) (r : ℕ) :
    (s1ConstructX1 A₁ A₂ h₁ l v a).impulse t r = 0 := by
  simp [s1ConstructX1, polyConvDiracC_impulse_ne (ne_of_gt ht)]

@[simp] theorem s1ConstructX2_impulse_pos {n₂ : ℕ}
    (l : ℕ) (v : Fin (l + 1) → (Fin n₂ → ℂ)) {t : ℝ} (ht : t > 0)
    (b : Fin n₂) (r : ℕ) :
    (s1ConstructX2 l v b).impulse t r = 0 := by
  simp [s1ConstructX2, ne_of_gt ht]

/-! ### 4. Solution analysis S2 -/

private theorem s2_impulse_iter {nf : ℕ} (J_f : Matrix (Fin nf) (Fin nf) ℂ)
    (a : ℕ → Fin nf → ℂ) (hstep : ∀ k : ℕ, a k = J_f *ᵥ a (k + 1)) :
    ∀ m r : ℕ, a r = J_f ^ m *ᵥ a (r + m) := by
  intro m; induction m with
  | zero => intro r; simp
  | succ m ih =>
    intro r
    rw [ih r, hstep (r + m), mulVec_mulVec, ← pow_succ, show r + (m + 1) = r + m + 1 by omega]

/-- Solution analysis S2 (, `main.tex:177`): every distributional solution of
$\dot{x}_f = J_f x_f$ on `[0, ∞)` is impulse-free on `[0, ∞)`. -/
theorem s2_impulse_eq_zero {nf : ℕ} (J_f : Matrix (Fin nf) (Fin nf) ℂ)
    {x_f : Fin nf → PwSmoothDistC}
    (hsol : SatisfiesDescriptorSysOnIciZeroC 1 J_f x_f) :
    ∀ t ≥ 0, ∀ i : Fin nf, ∀ k : ℕ, (x_f i).impulse t k = 0 := by
  rw [satisfiesDescriptorSysOnIciZeroC_iff] at hsol
  intro t ht i k
  have hstep : ∀ r : ℕ,
      (fun j ↦ (x_f j).impulse t r) = J_f *ᵥ (fun j ↦ (x_f j).impulse t (r + 1)) := by
    intro r; funext j
    simpa using ((PwSmoothDistC.eqOnIciZero_iff_reg_impulse _ _).mp (hsol j)).2 t ht (r + 1)
  let M : ℕ := (Finset.univ : Finset (Fin nf)).sup
    (fun j ↦ Classical.choose ((x_f j).impulse_finite t))
  have hzero : (fun j ↦ (x_f j).impulse t (k + M)) = 0 := by
    funext j
    have hjle : Classical.choose ((x_f j).impulse_finite t) ≤ M :=
      Finset.le_sup (f := fun j ↦ Classical.choose ((x_f j).impulse_finite t)) (Finset.mem_univ j)
    exact Classical.choose_spec ((x_f j).impulse_finite t) (k + M) (by omega)
  have hiter := s2_impulse_iter J_f (fun r j ↦ (x_f j).impulse t r) hstep M k
  rw [hzero, mulVec_zero] at hiter
  exact congrFun hiter i

/-! ### 5. Solution analysis S3 -/

private theorem deriv_reg_eq_of_reg_eq_IciZero {D₁ D₂ : PwSmoothDistC}
    (h : ∀ t ≥ 0, D₁.reg t = D₂.reg t) : ∀ t ≥ 0, D₁.deriv.reg t = D₂.deriv.reg t := by
  intro t ht; apply Complex.ext
  · simp only [PwSmoothDistC.deriv_reg, pwDeriv_def]
    exact derivWithin_congr
      (fun u hu ↦ by
        simpa only [PwSmoothDistC.reg_re] using congrArg Complex.re (h u (le_trans ht hu)))
      (by simpa only [PwSmoothDistC.reg_re] using congrArg Complex.re (h t ht))
  · simp only [PwSmoothDistC.deriv_reg, pwDeriv_def]
    exact derivWithin_congr
      (fun u hu ↦ by
        simpa only [PwSmoothDistC.reg_im] using congrArg Complex.im (h u (le_trans ht hu)))
      (by simpa only [PwSmoothDistC.reg_im] using congrArg Complex.im (h t ht))

private theorem leftLimReg_eq_zero_of_reg_eq_zero_IciZero {D : PwSmoothDistC}
    (h : ∀ t ≥ 0, D.reg t = 0) {t : ℝ} (ht : t > 0) : D.leftLimReg t = 0 := by
  apply Complex.ext
  · simp only [PwSmoothDistC.leftLimReg_re, Complex.zero_re]
    exact leftLim_eq_of_eqOn_Ioo ht continuousAt_const
      (fun s hs ↦ by
        simpa only [PwSmoothDistC.reg_re, Complex.zero_re] using
          congrArg Complex.re (h s (by linarith [hs.1])))
  · simp only [PwSmoothDistC.leftLimReg_im, Complex.zero_im]
    exact leftLim_eq_of_eqOn_Ioo ht continuousAt_const
      (fun s hs ↦ by
        simpa only [PwSmoothDistC.reg_im, Complex.zero_im] using
          congrArg Complex.im (h s (by linarith [hs.1])))

private noncomputable def iterDerivC : ℕ → PwSmoothDistC → PwSmoothDistC
  | 0, D => D
  | m + 1, D => (iterDerivC m D).deriv

private theorem s3_reg_iter {nσ : ℕ} (J_σ : Matrix (Fin nσ) (Fin nσ) ℂ)
    {x_σ : Fin nσ → PwSmoothDistC} (hsol : SatisfiesDescriptorSysOnIciZeroC J_σ 1 x_σ) :
    ∀ m : ℕ, ∀ t ≥ 0,
      (fun i ↦ (x_σ i).reg t) = J_σ ^ m *ᵥ (fun i ↦ (iterDerivC m (x_σ i)).reg t) := by
  rw [satisfiesDescriptorSysOnIciZeroC_iff] at hsol
  have hstep : ∀ m : ℕ, ∀ i : Fin nσ, ∀ t ≥ 0,
      (distVecC J_σ (fun j ↦ iterDerivC (m + 1) (x_σ j)) i).reg t =
        (iterDerivC m (x_σ i)).reg t := by
    intro m; induction m with
    | zero => intro i t ht; simpa [iterDerivC] using
        ((PwSmoothDistC.eqOnIciZero_iff_reg_impulse _ _).mp (hsol i)).1 t ht
    | succ m ih => intro i t ht; simpa [iterDerivC] using deriv_reg_eq_of_reg_eq_IciZero (ih i) t ht
  intro m; induction m with
  | zero => intro t _; simp [iterDerivC]
  | succ m ih =>
    intro t ht; rw [ih t ht,
      show (fun i ↦ (iterDerivC m (x_σ i)).reg t) =
        J_σ *ᵥ (fun i ↦ (iterDerivC (m + 1) (x_σ i)).reg t) from
        funext fun i ↦ by simpa using (hstep m i t ht).symm,
      mulVec_mulVec, ← pow_succ]

/-- Solution analysis S3 (, , , `main.tex:178-182`):
if $J_\sigma^{h_2} = 0$ and $J_\sigma \dot{x}_\sigma = x_\sigma$ on `[0, ∞)`, then the regular part
vanishes on `[0, ∞)`, impulses at `t > 0` vanish, and at `t = 0` order `k` is
$-J_\sigma^{k+1} x_\sigma(0-)$. -/
theorem s3_solution_formula {nσ : ℕ} (J_σ : Matrix (Fin nσ) (Fin nσ) ℂ)
    {h₂ : ℕ} (hJ : J_σ ^ h₂ = 0) {x_σ : Fin nσ → PwSmoothDistC}
    (hsol : SatisfiesDescriptorSysOnIciZeroC J_σ 1 x_σ) :
    (∀ t ≥ 0, ∀ i : Fin nσ, (x_σ i).reg t = 0) ∧
    (∀ t > 0, ∀ i : Fin nσ, ∀ k : ℕ, (x_σ i).impulse t k = 0) ∧
    (∀ k : ℕ, (fun i ↦ (x_σ i).impulse 0 k) =
      -(J_σ ^ (k + 1) *ᵥ fun i ↦ (x_σ i).leftLimReg 0)) := by
  have hreg : ∀ t ≥ 0, ∀ i : Fin nσ, (x_σ i).reg t = 0 := fun t ht i ↦ by
    have h := s3_reg_iter J_σ hsol h₂ t ht; rw [hJ, zero_mulVec] at h; exact congrFun h i
  rw [satisfiesDescriptorSysOnIciZeroC_iff] at hsol
  have himp_all : ∀ t ≥ 0, ∀ k : ℕ, (fun i ↦ (x_σ i).impulse t k) =
      -(J_σ ^ (k + 1) *ᵥ fun i ↦ (x_σ i).leftLimReg t) := by
    intro t ht k; induction k with
    | zero =>
      funext i
      have hi := ((PwSmoothDistC.eqOnIciZero_iff_reg_impulse _ _).mp (hsol i)).2 t ht 0
      simp only [distVecC_impulse, PwSmoothDistC.deriv_impulse_zero, distVecC_one,
        zero_add, pow_one, Pi.neg_apply] at hi ⊢
      rw [show (fun j ↦ (x_σ j).reg t - (x_σ j).leftLimReg t) = -(fun j ↦ (x_σ j).leftLimReg t)
        from funext fun j ↦ by simp [hreg t ht j], mulVec_neg] at hi
      exact hi.symm
    | succ k ih =>
      rw [show (fun i ↦ (x_σ i).impulse t (k + 1)) = J_σ *ᵥ (fun i ↦ (x_σ i).impulse t k) from
        funext fun i ↦ by
          simpa using (((PwSmoothDistC.eqOnIciZero_iff_reg_impulse _ _).mp (hsol i)).2 t ht
            (k + 1)).symm, ih, mulVec_neg, mulVec_mulVec, ← pow_succ']
  refine ⟨hreg, fun t ht i k ↦ ?_, himp_all 0 (le_refl 0)⟩
  have hk := himp_all t (le_of_lt ht) k
  rw [show (fun j ↦ (x_σ j).leftLimReg t) = 0 from funext fun j ↦
    leftLimReg_eq_zero_of_reg_eq_zero_IciZero (fun s hs ↦ hreg s hs j) ht,
    mulVec_zero, neg_zero] at hk
  exact congrFun hk i

/-- Consequence of S3 (`main.tex:182`): a solution of $J_\sigma \dot{x}_\sigma = x_\sigma$ is
impulsive at `0` if and only if $J_\sigma x_\sigma(0-) \ne 0$. -/
theorem s3_impulsive_iff {nσ : ℕ} (J_σ : Matrix (Fin nσ) (Fin nσ) ℂ)
    {h₂ : ℕ} (hJ : J_σ ^ h₂ = 0) {x_σ : Fin nσ → PwSmoothDistC}
    (hsol : SatisfiesDescriptorSysOnIciZeroC J_σ 1 x_σ) :
    (∃ i : Fin nσ, ∃ k : ℕ, (x_σ i).impulse 0 k ≠ 0) ↔
      J_σ *ᵥ (fun i ↦ (x_σ i).leftLimReg 0) ≠ 0 := by
  have hform := (s3_solution_formula J_σ hJ hsol).2.2
  constructor
  · rintro ⟨i, k, hik⟩ hker; have hk := congrFun (hform k) i
    rw [pow_succ, ← mulVec_mulVec, hker, mulVec_zero, neg_zero, Pi.zero_apply] at hk; exact hik hk
  · intro hne
    have h0 : (fun i ↦ (x_σ i).impulse 0 0) ≠ 0 := by
      rw [hform 0, pow_one]; exact neg_ne_zero.mpr hne
    by_contra hall; push Not at hall; exact h0 (funext fun i ↦ hall i 0)

/-- Constructed solution $x_\sigma$ of $J_\sigma \dot{x}_\sigma = x_\sigma$ with prescribed
left-limit $x_\sigma(0-) = v$ (, `main.tex:306`). -/
noncomputable def s3ConstructX {nσ : ℕ} (J_σ : Matrix (Fin nσ) (Fin nσ) ℂ) (h₂ : ℕ)
    (v : Fin nσ → ℂ) : Fin nσ → PwSmoothDistC :=
  fun i ↦ v i • negHeavisideC -
    ∑ k ∈ Finset.range h₂, (J_σ ^ (k + 1) *ᵥ v) i • diracImpulseC 0 k

/-- Impulse of `s3ConstructX` at `t = 0` (, `main.tex:322`). -/
theorem s3ConstructX_impulse_zero {nσ : ℕ} (J_σ : Matrix (Fin nσ) (Fin nσ) ℂ)
    {h₂ : ℕ} (hJ : J_σ ^ h₂ = 0) (v : Fin nσ → ℂ) (i : Fin nσ) (k : ℕ) :
    (s3ConstructX J_σ h₂ v i).impulse 0 k = -(J_σ ^ (k + 1) *ᵥ v) i := by
  simp only [s3ConstructX, PwSmoothDistC.impulse_sub, PwSmoothDistC.impulse_smul,
    PwSmoothDistC.impulse_sum, negHeavisideC_impulse, diracImpulseC_impulse,
    mul_zero, zero_sub, true_and]
  by_cases hk : k < h₂
  · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
      (fun hn ↦ absurd (Finset.mem_range.mpr hk) hn)]; simp
  · have hz : ∑ j ∈ Finset.range h₂,
        (J_σ ^ (j + 1) *ᵥ v) i * (if j = k then (1 : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [show j ≠ k by have := Finset.mem_range.mp hj; omega]
    have hp : J_σ ^ (k + 1) = 0 := by
      rw [show k + 1 = h₂ + (k + 1 - h₂) by omega, pow_add, hJ, Matrix.zero_mul]
    rw [hz, neg_zero, hp, zero_mulVec, Pi.zero_apply, neg_zero]

/-- Impulse of `s3ConstructX` vanishes for all `t > 0`. -/
theorem s3ConstructX_impulse_pos {nσ : ℕ} (J_σ : Matrix (Fin nσ) (Fin nσ) ℂ) (h₂ : ℕ)
    (v : Fin nσ → ℂ) {t : ℝ} (ht : t > 0) (i : Fin nσ) (k : ℕ) :
    (s3ConstructX J_σ h₂ v i).impulse t k = 0 := by simp [s3ConstructX, ne_of_gt ht]

/-- `s3ConstructX J_σ h₂ v` satisfies $J_\sigma \dot{x}_\sigma = x_\sigma$ on `[0, ∞)`. -/
theorem s3ConstructX_satisfies {nσ : ℕ} (J_σ : Matrix (Fin nσ) (Fin nσ) ℂ)
    {h₂ : ℕ} (hJ : J_σ ^ h₂ = 0) (v : Fin nσ → ℂ) :
    SatisfiesDescriptorSysOnIciZeroC J_σ 1 (s3ConstructX J_σ h₂ v) := by
  have hreg0 : ∀ t ≥ 0, ∀ j : Fin nσ, (s3ConstructX J_σ h₂ v j).reg t = 0 := fun t ht j ↦ by
    simp [s3ConstructX, not_lt.mpr ht]
  rw [satisfiesDescriptorSysOnIciZeroC_iff]
  intro i; rw [PwSmoothDistC.eqOnIciZero_iff_reg_impulse]
  refine ⟨fun t ht ↦ by simp [s3ConstructX, not_lt.mpr ht, mulVec, dotProduct], fun t ht r ↦ ?_⟩
  by_cases ht0 : t = 0
  · subst ht0; cases r with
    | zero =>
      simp only [distVecC_impulse, PwSmoothDistC.deriv_impulse_zero, distVecC_one]
      rw [show (fun j ↦ (s3ConstructX J_σ h₂ v j).reg 0 - (s3ConstructX J_σ h₂ v j).leftLimReg 0) =
        -v from funext fun j ↦ by simp [s3ConstructX], mulVec_neg, Pi.neg_apply,
        s3ConstructX_impulse_zero J_σ hJ, pow_one]
    | succ r =>
      simp only [distVecC_impulse, PwSmoothDistC.deriv_impulse_succ, distVecC_one]
      rw [show (fun j ↦ (s3ConstructX J_σ h₂ v j).impulse 0 r) = -(J_σ ^ (r + 1) *ᵥ v) from
        funext fun j ↦ s3ConstructX_impulse_zero J_σ hJ v j r, mulVec_neg, mulVec_mulVec,
        ← pow_succ', Pi.neg_apply, s3ConstructX_impulse_zero J_σ hJ]
  · have htpos : t > 0 := lt_of_le_of_ne ht (Ne.symm ht0)
    cases r with
    | zero =>
      simp only [distVecC_impulse, PwSmoothDistC.deriv_impulse_zero, distVecC_one]
      rw [show (fun j ↦ (s3ConstructX J_σ h₂ v j).reg t - (s3ConstructX J_σ h₂ v j).leftLimReg t) =
        0 from funext fun j ↦ by
          simp [hreg0 t ht j,
            leftLimReg_eq_zero_of_reg_eq_zero_IciZero (fun s hs ↦ hreg0 s hs j) htpos],
        mulVec_zero, Pi.zero_apply, s3ConstructX_impulse_pos J_σ h₂ v htpos]
    | succ r =>
      simp only [distVecC_impulse, PwSmoothDistC.deriv_impulse_succ, distVecC_one]
      rw [show (fun j ↦ (s3ConstructX J_σ h₂ v j).impulse t r) = 0 from
        funext fun j ↦ s3ConstructX_impulse_pos J_σ h₂ v htpos j r, mulVec_zero, Pi.zero_apply,
        s3ConstructX_impulse_pos J_σ h₂ v htpos]

/-! ### 6. Solution analysis S4 -/

private theorem distVecC_kroneckerEtaBlockE {k : ℕ} (x : Fin k → PwSmoothDistC) (i : Fin (k + 1)) :
    distVecC (Matrix.kroneckerEtaBlockE (R := ℂ) k) x i =
      if h : (i : ℕ) < k then x ⟨i.1, h⟩ else 0 := by
  simp only [distVecC_def, Matrix.kroneckerEtaBlockE_apply]; split_ifs with h
  · rw [Finset.sum_eq_single ⟨i.1, h⟩]
    · simp
    · exact fun j _ hne ↦ by simp [show (i : ℕ) ≠ (j : ℕ) from fun heq ↦ hne (Fin.ext heq.symm)]
    · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
  · exact Finset.sum_eq_zero fun j _ ↦ by simp [show (i : ℕ) ≠ (j : ℕ) by omega]

private theorem distVecC_kroneckerEtaBlockA {k : ℕ} (x : Fin k → PwSmoothDistC) (i : Fin (k + 1)) :
    distVecC (Matrix.kroneckerEtaBlockA (R := ℂ) k) x i =
      if h : 0 < (i : ℕ) then x ⟨i.1 - 1, by omega⟩ else 0 := by
  simp only [distVecC_def, Matrix.kroneckerEtaBlockA_apply]; split_ifs with h
  · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
    · simp [show i.1 - 1 + 1 = i.1 by omega]
    · exact fun j _ hne ↦ by
        simp [show (j : ℕ) + 1 ≠ (i : ℕ) from fun heq ↦ hne (Fin.ext (by dsimp; omega))]
    · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
  · exact Finset.sum_eq_zero fun j _ ↦ by simp [show (j : ℕ) + 1 ≠ (i : ℕ) by omega]

private theorem s4_block_solution_eq_zero {k : ℕ} {y : Fin k → PwSmoothDistC}
    (hsol : SatisfiesDescriptorSysOnIciZeroC
      (Matrix.kroneckerEtaBlockE (R := ℂ) k) (Matrix.kroneckerEtaBlockA (R := ℂ) k) y) :
    ∀ j : Fin k, PwSmoothDistC.EqOnIciZero (y j) 0 := by
  have hrow : ∀ i : Fin (k + 1),
      PwSmoothDistC.EqOnIciZero (if h : (i : ℕ) < k then (y ⟨i.1, h⟩).deriv else 0)
        (if h : 0 < (i : ℕ) then y ⟨i.1 - 1, by omega⟩ else 0) := fun i ↦ by
    have hi := (satisfiesDescriptorSysOnIciZeroC_iff _ _ _).mp hsol i
    rwa [distVecC_kroneckerEtaBlockE, distVecC_kroneckerEtaBlockA] at hi
  have hreg_down : ∀ d : ℕ, ∀ (j : Fin k), k - 1 - d ≤ (j : ℕ) → ∀ t ≥ 0, (y j).reg t = 0 := by
    intro d; induction d with
    | zero =>
      intro j hj t ht; have hjlt := j.isLt; have h0 : 0 < k := by omega
      have hlast := hrow ⟨k, Nat.lt_succ_self k⟩; simp only [lt_irrefl, h0, ↓reduceDIte] at hlast
      rw [show j = ⟨k - 1, by omega⟩ from Fin.ext (by dsimp; omega)]
      simpa using (((PwSmoothDistC.eqOnIciZero_iff_reg_impulse _ _).mp hlast).1 t ht).symm
    | succ d ih =>
      intro j hj t ht; by_cases hj' : k - 1 - d ≤ (j : ℕ)
      · exact ih j hj' t ht
      · have hj1 : (j : ℕ) + 1 < k := by omega
        have hi := hrow ⟨(j : ℕ) + 1, by omega⟩
        simp only [hj1, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel] at hi
        have hnext_reg := ih ⟨(j : ℕ) + 1, hj1⟩ (by dsimp; omega)
        have hderiv0 : (y ⟨(j : ℕ) + 1, hj1⟩).deriv.reg t = 0 := by
          simpa using deriv_reg_eq_of_reg_eq_IciZero (D₁ := y ⟨(j : ℕ) + 1, hj1⟩) (D₂ := 0)
            (fun s hs ↦ by rw [hnext_reg s hs, PwSmoothDistC.reg_zero]) t ht
        have hEq := ((PwSmoothDistC.eqOnIciZero_iff_reg_impulse _ _).mp hi).1 t ht
        rw [hderiv0] at hEq; exact hEq.symm
  have himp_up : ∀ jval : ℕ, ∀ (hj : jval < k), ∀ t ≥ 0, ∀ r : ℕ,
      (y ⟨jval, hj⟩).impulse t r = 0 := by
    intro jval; induction jval with
    | zero =>
      intro hj t ht r
      have hi := hrow ⟨0, by omega⟩; simp only [hj, lt_irrefl, ↓reduceDIte] at hi
      simpa using ((PwSmoothDistC.eqOnIciZero_iff_reg_impulse _ _).mp hi).2 t ht (r + 1)
    | succ jval ih =>
      intro hj t ht r; have hi := hrow ⟨jval + 1, by omega⟩
      simp only [hj, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel] at hi
      simpa [ih (by omega) t ht (r + 1)] using
        ((PwSmoothDistC.eqOnIciZero_iff_reg_impulse _ _).mp hi).2 t ht (r + 1)
  intro j; rw [PwSmoothDistC.eqOnIciZero_iff_reg_impulse]
  exact ⟨fun t ht ↦ by simpa using hreg_down k j (by omega) t ht,
         fun t ht r ↦ by simpa using himp_up j.1 j.2 t ht r⟩

private theorem distVecC_sigmaRectBlockDiag {p m n : ℕ} (rm rn : Fin p → ℕ)
    (hm : ∑ i, rm i = m) (hn : ∑ i, rn i = n) (B : ∀ b, Matrix (Fin (rm b)) (Fin (rn b)) ℂ)
    (x : Fin n → PwSmoothDistC) (b : Fin p) (i : Fin (rm b)) :
    distVecC (Matrix.sigmaRectBlockDiag rm rn hm hn B) x (Fin.cast hm (finSigmaFinEquiv ⟨b, i⟩)) =
      distVecC (B b) (fun j ↦ x (Fin.cast hn (finSigmaFinEquiv ⟨b, j⟩))) i := by
  let e_n : (Σ b : Fin p, Fin (rn b)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hn)
  simp only [distVecC_def]; rw [← e_n.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single b]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [e_n, Equiv.trans_apply, finCongr_apply, Matrix.sigmaRectBlockDiag_apply_same]
  · intro b' _ hb'; refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [e_n, Equiv.trans_apply, finCongr_apply,
      Matrix.sigmaRectBlockDiag_apply_ne _ _ _ _ _ hb'.symm, zero_smul]
  · exact fun hnot ↦ absurd (Finset.mem_univ b) hnot

/-- Solution analysis S4 (, `main.tex:183-188`): the only distributional solution of
$E_\eta \dot{x}_\eta = A_\eta x_\eta$ on `[0, ∞)` is the zero distribution on `[0, ∞)`. -/
theorem s4_solution_eq_zero {pη mη nη : ℕ} (η : Fin pη → ℕ)
    (hmη : ∑ i, (η i + 1) = mη) (hnη : ∑ i, η i = nη) {x_η : Fin nη → PwSmoothDistC}
    (hsol : SatisfiesDescriptorSysOnIciZeroC
      (Matrix.kroneckerEtaPencilE η hmη hnη) (Matrix.kroneckerEtaPencilA η hmη hnη) x_η) :
    ∀ i : Fin nη, PwSmoothDistC.EqOnIciZero (x_η i) 0 := by
  let e_n : (Σ b : Fin pη, Fin (η b)) ≃ Fin nη := finSigmaFinEquiv.trans (finCongr hnη)
  intro idx; obtain ⟨⟨b, j⟩, rfl⟩ := e_n.surjective idx
  refine s4_block_solution_eq_zero (y := fun j ↦ x_η (Fin.cast hnη (finSigmaFinEquiv ⟨b, j⟩)))
    ((satisfiesDescriptorSysOnIciZeroC_iff _ _ _).mpr fun i ↦ ?_) j
  have hrow := (satisfiesDescriptorSysOnIciZeroC_iff _ _ _).mp hsol
    (Fin.cast hmη (finSigmaFinEquiv ⟨b, i⟩))
  rw [Matrix.kroneckerEtaPencilE_def, Matrix.kroneckerEtaPencilA_def,
    distVecC_sigmaRectBlockDiag, distVecC_sigmaRectBlockDiag] at hrow
  exact hrow

/-! ### 7. Block-diagonal and horizontal-concatenation splitting (, Remark 3) -/

private theorem blockDiag2_apply_castAdd_natAdd {m₁ m₂ n₁ n₂ m n : ℕ} (hm : m₁ + m₂ = m)
    (hn : n₁ + n₂ = n) (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ)
    (i : Fin m₁) (j : Fin n₂) :
    Matrix.blockDiag2 hm hn A B (Fin.cast hm (Fin.castAdd m₂ i))
      (Fin.cast hn (Fin.natAdd n₁ j)) = 0 := by
  rw [Matrix.blockDiag2_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  simp [Matrix.fromBlocks_apply₁₂]

private theorem blockDiag2_apply_natAdd_castAdd {m₁ m₂ n₁ n₂ m n : ℕ} (hm : m₁ + m₂ = m)
    (hn : n₁ + n₂ = n) (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ)
    (i : Fin m₂) (j : Fin n₁) :
    Matrix.blockDiag2 hm hn A B (Fin.cast hm (Fin.natAdd m₁ i))
      (Fin.cast hn (Fin.castAdd n₂ j)) = 0 := by
  rw [Matrix.blockDiag2_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  simp [Matrix.fromBlocks_apply₂₁]

/-- Evaluation of `distVecC (blockDiag2 hm hn A B) x` on top-block rows. -/
@[simp] theorem distVecC_blockDiag2_castAdd {m₁ m₂ n₁ n₂ m n : ℕ} (hm : m₁ + m₂ = m)
    (hn : n₁ + n₂ = n) (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ)
    (x : Fin n → PwSmoothDistC) (i : Fin m₁) :
    distVecC (Matrix.blockDiag2 hm hn A B) x (Fin.cast hm (Fin.castAdd m₂ i)) =
      distVecC A (fun j ↦ x (Fin.cast hn (Fin.castAdd n₂ j))) i := by
  simp only [distVecC_def]
  rw [← (finSumFinEquiv.trans (finCongr hn)).sum_comp, Fintype.sum_sum_type]
  simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, blockDiag2_apply_castAdd_natAdd]

/-- Evaluation of `distVecC (blockDiag2 hm hn A B) x` on bottom-block rows. -/
@[simp] theorem distVecC_blockDiag2_natAdd {m₁ m₂ n₁ n₂ m n : ℕ} (hm : m₁ + m₂ = m)
    (hn : n₁ + n₂ = n) (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ)
    (x : Fin n → PwSmoothDistC) (i : Fin m₂) :
    distVecC (Matrix.blockDiag2 hm hn A B) x (Fin.cast hm (Fin.natAdd m₁ i)) =
      distVecC B (fun j ↦ x (Fin.cast hn (Fin.natAdd n₁ j))) i := by
  simp only [distVecC_def]
  rw [← (finSumFinEquiv.trans (finCongr hn)).sum_comp, Fintype.sum_sum_type]
  simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, blockDiag2_apply_natAdd_castAdd]

/-- Evaluation of `distVecC (horizCat hn A B) x`. -/
@[simp] theorem distVecC_horizCat {m n₁ n₂ n : ℕ} (hn : n₁ + n₂ = n)
    (A : Matrix (Fin m) (Fin n₁) ℂ) (B : Matrix (Fin m) (Fin n₂) ℂ)
    (x : Fin n → PwSmoothDistC) (i : Fin m) :
    distVecC (Matrix.horizCat hn A B) x i =
      distVecC A (fun j ↦ x (Fin.cast hn (Fin.castAdd n₂ j))) i +
      distVecC B (fun j ↦ x (Fin.cast hn (Fin.natAdd n₁ j))) i := by
  simp only [distVecC_def]
  rw [← (finSumFinEquiv.trans (finCongr hn)).sum_comp, Fintype.sum_sum_type]
  simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

/-- A vector `x` satisfies a two-block diagonal descriptor system on `[0, ∞)` iff its left and
right pieces satisfy the two component systems. -/
theorem satisfiesDescriptorSysOnIciZeroC_blockDiag2_iff {m₁ m₂ n₁ n₂ m n : ℕ}
    (hm : m₁ + m₂ = m) (hn : n₁ + n₂ = n)
    (E₁ A₁ : Matrix (Fin m₁) (Fin n₁) ℂ) (E₂ A₂ : Matrix (Fin m₂) (Fin n₂) ℂ)
    (x : Fin n → PwSmoothDistC) :
    SatisfiesDescriptorSysOnIciZeroC
        (Matrix.blockDiag2 hm hn E₁ E₂) (Matrix.blockDiag2 hm hn A₁ A₂) x ↔
      SatisfiesDescriptorSysOnIciZeroC E₁ A₁ (fun j ↦ x (Fin.cast hn (Fin.castAdd n₂ j))) ∧
      SatisfiesDescriptorSysOnIciZeroC E₂ A₂ (fun j ↦ x (Fin.cast hn (Fin.natAdd n₁ j))) := by
  let e_m : Fin m₁ ⊕ Fin m₂ ≃ Fin m := finSumFinEquiv.trans (finCongr hm)
  rw [satisfiesDescriptorSysOnIciZeroC_iff, satisfiesDescriptorSysOnIciZeroC_iff,
    satisfiesDescriptorSysOnIciZeroC_iff]
  constructor
  · intro h
    exact ⟨fun i ↦ by simpa using h (Fin.cast hm (Fin.castAdd m₂ i)),
           fun i ↦ by simpa using h (Fin.cast hm (Fin.natAdd m₁ i))⟩
  · rintro ⟨h₁, h₂⟩ idx
    obtain ⟨c, rfl⟩ := e_m.surjective idx
    cases c with
    | inl i => simpa [e_m, finSumFinEquiv_apply_left] using h₁ i
    | inr i => simpa [e_m, finSumFinEquiv_apply_right] using h₂ i

/-- A vector `x` satisfies a four-block diagonal descriptor system on `[0, ∞)` (,
`main.tex:156-163`) iff its four pieces satisfy the four component systems. -/
theorem satisfiesDescriptorSysOnIciZeroC_blockDiag4_iff {m₁ m₂ m₃ m₄ n₁ n₂ n₃ n₄ m n : ℕ}
    (hm : m₁ + m₂ + m₃ + m₄ = m) (hn : n₁ + n₂ + n₃ + n₄ = n)
    (E₁ A₁ : Matrix (Fin m₁) (Fin n₁) ℂ) (E₂ A₂ : Matrix (Fin m₂) (Fin n₂) ℂ)
    (E₃ A₃ : Matrix (Fin m₃) (Fin n₃) ℂ) (E₄ A₄ : Matrix (Fin m₄) (Fin n₄) ℂ)
    (x : Fin n → PwSmoothDistC) :
    SatisfiesDescriptorSysOnIciZeroC
        (Matrix.blockDiag4 hm hn E₁ E₂ E₃ E₄) (Matrix.blockDiag4 hm hn A₁ A₂ A₃ A₄) x ↔
      SatisfiesDescriptorSysOnIciZeroC E₁ A₁
          (fun j ↦ x (Fin.cast hn (Fin.castAdd n₄ (Fin.castAdd n₃ (Fin.castAdd n₂ j))))) ∧
      SatisfiesDescriptorSysOnIciZeroC E₂ A₂
          (fun j ↦ x (Fin.cast hn (Fin.castAdd n₄ (Fin.castAdd n₃ (Fin.natAdd n₁ j))))) ∧
      SatisfiesDescriptorSysOnIciZeroC E₃ A₃
          (fun j ↦ x (Fin.cast hn (Fin.castAdd n₄ (Fin.natAdd (n₁ + n₂) j)))) ∧
      SatisfiesDescriptorSysOnIciZeroC E₄ A₄
          (fun j ↦ x (Fin.cast hn (Fin.natAdd (n₁ + n₂ + n₃) j))) := by
  rw [Matrix.blockDiag4_def, Matrix.blockDiag4_def,
    satisfiesDescriptorSysOnIciZeroC_blockDiag2_iff,
    satisfiesDescriptorSysOnIciZeroC_blockDiag2_iff,
    satisfiesDescriptorSysOnIciZeroC_blockDiag2_iff]
  simp only [Fin.cast_refl, id_eq, and_assoc]

/-- Splitting `x_ε` along `horizCat` (, `main.tex:168-170`): `x` satisfies
`[I_m, 0] x' = [A₁, A₂] x` on `[0, ∞)` iff `x₁' = A₁ x₁ + A₂ x₂` on `[0, ∞)`. -/
theorem satisfiesDescriptorSysOnIciZeroC_horizCat_iff {m p n : ℕ} (hmp : m + p = n)
    (A₁ : Matrix (Fin m) (Fin m) ℂ) (A₂ : Matrix (Fin m) (Fin p) ℂ)
    (x : Fin n → PwSmoothDistC) :
    SatisfiesDescriptorSysOnIciZeroC
        (Matrix.horizCat hmp (1 : Matrix (Fin m) (Fin m) ℂ) (0 : Matrix (Fin m) (Fin p) ℂ))
        (Matrix.horizCat hmp A₁ A₂) x ↔
      ∀ i : Fin m, PwSmoothDistC.EqOnIciZero
        (x (Fin.cast hmp (Fin.castAdd p i))).deriv
        (distVecC A₁ (fun j ↦ x (Fin.cast hmp (Fin.castAdd p j))) i +
         distVecC A₂ (fun j ↦ x (Fin.cast hmp (Fin.natAdd m j))) i) := by
  rw [satisfiesDescriptorSysOnIciZeroC_iff]
  exact forall_congr' fun i ↦ by simp

/-- Remark 3 (`main.tex:190-192`): in a KCF descriptor system , the `x_f` block
exhibits no impulses on `[0, ∞)` and the `x_η` block vanishes identically on `[0, ∞)`. -/
theorem kcf_impulses_only_eps_sigma {mε nε nf nσ pη mη nη m n : ℕ}
    (hm : mε + nf + nσ + mη = m) (hn : nε + nf + nσ + nη = n)
    (Eε Aε : Matrix (Fin mε) (Fin nε) ℂ) (Jf : Matrix (Fin nf) (Fin nf) ℂ)
    (Jσ : Matrix (Fin nσ) (Fin nσ) ℂ) (η : Fin pη → ℕ) (hmη : ∑ i, (η i + 1) = mη)
    (hnη : ∑ i, η i = nη) {x : Fin n → PwSmoothDistC}
    (hsol : SatisfiesDescriptorSysOnIciZeroC
      (Matrix.blockDiag4 hm hn Eε 1 Jσ (Matrix.kroneckerEtaPencilE η hmη hnη))
      (Matrix.blockDiag4 hm hn Aε Jf 1 (Matrix.kroneckerEtaPencilA η hmη hnη)) x) :
    (∀ t ≥ 0, ∀ j : Fin nf, ∀ k : ℕ,
      (x (Fin.cast hn (Fin.castAdd nη (Fin.castAdd nσ (Fin.natAdd nε j))))).impulse t k = 0) ∧
    (∀ j : Fin nη,
      PwSmoothDistC.EqOnIciZero (x (Fin.cast hn (Fin.natAdd (nε + nf + nσ) j))) 0) := by
  rcases (satisfiesDescriptorSysOnIciZeroC_blockDiag4_iff hm hn _ _ _ _ _ _ _ _ x).mp hsol with
    ⟨_, hxf, _, hxη⟩
  exact ⟨s2_impulse_eq_zero Jf hxf, s4_solution_eq_zero η hmη hnη hxη⟩

end Papers.arxiv_2201_07575
