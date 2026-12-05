module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuantong Qu, "On explicit computation of
   Curtis homomorphisms for $GL(n,\mathbb{F}_q)$", arXiv:2209.03389 (v1),
   https://arxiv.org/abs/2209.03389. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03389.Minors
public import Papers.arxiv_2209_03389.PrincipalSeries

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-!
# Minimal Parabolics, Gelfand–Tsetlin Torus Recursion, and GT-Diagram Fiber Expansion

Formalization of the minimal-parabolic Gelfand–Tsetlin locus and diagram calculus for
$\mathrm{GL}_n(\mathbb{F}_q)$ from `arXiv:2209.03389v1`:

1. **Block-embedded minor recursions (Section 5, Theorems 5.1–5.2)**: direct formulations of the
   leading principal minor and shifted-to-leading minor ratio recursions for $u^{(n)} w_0^{(n)}$
   in terms of `gtWordPrev` and `antiDiagBlockMatrix`.
2. **Unit Gelfand–Tsetlin parameterization and injectivity**: the unit-parameterized word map
   `gtUnitWord` into $U_n(F)$ and its injectivity `gtUnitWord_injective` over any commutative ring.
3. **Whittaker evaluation on the Gelfand–Tsetlin locus (Section 4, Proposition 4.1 & eq. (4.6))**:
   explicit evaluation of `unipotentChar` on `gtUnitWord` and of `whittakerVector` on
   `gtUnitWord n y * gAntiDiag a`.
4. **GT-locus Whittaker function, recursion, and boundary decomposition (Section 4, Theorem 4.1)**:
   decomposition of `whittakerFunction n ψ χ (gAntiDiag a)` into `gtWhittakerFunction` plus
   `gtBoundaryWhittakerSum` (zero for $n = 2$), and the recursion `gtWhittakerFunction_succ_eq`.
5. **Gelfand–Tsetlin diagram expansion and torus fibers (Section 2.2, eqs. (2.17)–(2.21))**:
   interior diagrams `GTDiagram`, torus map `gtTorusDiag`, arrow sum `gtDiagramArrowSum`,
   resolved expansion `gtWhittakerFunction_eq_sum_diagrams`, fiber sum `gtCurtisCoeff` (matching
   `curtisHomSplitTorus` for $n = 2$), determinant `det_gtTorusDiag`, uniform fiber size
   $(q - 1)^{(n-1)(n-2)/2}$, and a $\mathbb{Z}/3\mathbb{Z}$ witness.

## Formalization Notes

In `arXiv:2209.03389v1`, Theorem 4.1 states the minimal-parabolic Whittaker recursion for the full
Whittaker function $\Psi_{\underline{\chi}_n}^{\mathrm{GL}_n}(a w_0)$ ($n \ge 3$), and Theorem 2.3
states a single-diagram expression for the split-torus Curtis coefficient. Over $\mathbb{F}_q$ with
$n \ge 3$:
* The injective unit Gelfand–Tsetlin map `gtUnitWord` has image of size $(q - 1)^{n(n-1)/2}$,
  omitting big-cell boundary strata (e.g. $u_{1,2} = 0, u_{0,2} \ne 0$ in $U_3(\mathbb{F}_q)$).
  The recursion holds identically for `gtWhittakerFunction`, while the full Whittaker value differs
  by `gtBoundaryWhittakerSum` (zero for $n = 2$).
* The Gelfand–Tsetlin torus map `gtTorusDiag` on `GTDiagram n F` has fibers of uniform size
  $(q - 1)^{(n-1)(n-2)/2}$ over every torus element of determinant $(-1)^{n(n-1)/2} \prod_i a_i$,
  yielding the fiber sum `gtCurtisCoeff`.
-/

public section
namespace Papers.arxiv_2209_03389
open scoped BigOperators Matrix ComplexConjugate Pointwise
open Matrix TauCeti

/-! ### 1. Block-Embedded Minor Recursions (Section 5, Theorems 5.1–5.2) -/
section BlockMinorRecursions
private lemma prod_filter_le_castSucc {m : ℕ} {M : Type*} [CommMonoid M] (p : ℕ) (hp : p ≤ m)
    (f : Fin (m + 1) → M) :
    (∏ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ p ≤ k.val), f k) =
      f (Fin.last m) * ∏ k ∈ Finset.univ.filter (fun k : Fin m ↦ p ≤ k.val), f k.castSucc := by
  rw [Finset.prod_filter, Finset.prod_filter, Fin.prod_univ_castSucc]; simp [hp, mul_comm]
/-- Recursive factorization of the leading principal minors of
`gtWord (m + 2) y * antiDiagMatrix (m + 2) R` in terms of `gtWordPrev` and `antiDiagBlockMatrix`. -/
theorem leadingPrincipalMinor_gtWord_mul_antiDiag_eq_prod_mul_prev {m : ℕ} {R : Type*}
    [CommRing R] (y : ∀ k : Fin (m + 1), Fin (k.val + 1) → R) {r : ℕ} (hr : r ≤ m + 1) :
    leadingPrincipalMinor (gtWord (m + 2) y * antiDiagMatrix (m + 2) R) (Nat.le_succ_of_le hr) =
      (∏ i : Fin r, y ⟨m, Nat.lt_succ_self m⟩ ⟨m - i.val, by dsimp; omega⟩) *
        leadingPrincipalMinor (gtWordPrev (m + 2) y * antiDiagBlockMatrix (m + 2) R)
          (Nat.le_succ_of_le hr) := by
  rw [gtWordPrev_mul_antiDiagBlock_eq_embed, leadingPrincipalMinor_embedTopLeft _ hr]
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · rw [Matrix.leadingPrincipalMinor_zero, Matrix.leadingPrincipalMinor_zero, mul_one]
    exact (Finset.prod_eq_one fun i _ ↦ Fin.elim0 i).symm
  · rw [leadingPrincipalMinor_gtWord_mul_antiDiag (by omega : 1 ≤ m + 2),
      leadingPrincipalMinor_gtWord_mul_antiDiag (by omega : 1 ≤ m + 1)]
    have hsplit : (∏ i : Fin r,
          ∏ k ∈ (Finset.univ : Finset (Fin (m + 1))).filter (fun k ↦ r - 1 ≤ k.val),
            y k ⟨k.val - i.val, by omega⟩) =
        (∏ i : Fin r, y ⟨m, Nat.lt_succ_self m⟩ ⟨m - i.val, by dsimp; omega⟩) *
          ∏ i : Fin r, ∏ k ∈ (Finset.univ : Finset (Fin m)).filter (fun k ↦ r - 1 ≤ k.val),
            y k.castSucc ⟨k.val - i.val, by dsimp; omega⟩ := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      exact prod_filter_le_castSucc (r - 1) (by omega)
        (fun k : Fin (m + 1) ↦ y k ⟨k.val - i.val, by omega⟩)
    exact (congrArg ((-1 : R) ^ (r * (r - 1) / 2) * ·) hsplit).trans
      (by rw [← mul_assoc, mul_comm ((-1 : R) ^ _), mul_assoc]; rfl)
/-- Recursive relation for the shifted-to-leading minor ratios of
`gtWord (m + 2) y * antiDiagMatrix (m + 2) F` in terms of `gtWordPrev` and `antiDiagBlockMatrix`. -/
theorem shiftedPrincipalMinor_div_leading_gtWord_mul_antiDiag_eq_prev {m : ℕ} {F : Type*}
    [Field F] (y : ∀ k : Fin (m + 1), Fin (k.val + 1) → F) (hy : ∀ k i, y k i ≠ 0)
    (r : Fin (m + 2)) (hr : r.val + 1 < m + 2) :
    shiftedPrincipalMinor (gtWord (m + 2) y * antiDiagMatrix (m + 2) F) r hr /
        leadingPrincipalMinor (gtWord (m + 2) y * antiDiagMatrix (m + 2) F) hr.le =
      (y ⟨m, Nat.lt_succ_self m⟩ ⟨m - r.val, by dsimp; omega⟩)⁻¹ +
        if hr' : r.val + 1 < m + 1 then
          (y ⟨m, Nat.lt_succ_self m⟩ ⟨m - (r.val + 1), by dsimp; omega⟩ /
              y ⟨m, Nat.lt_succ_self m⟩ ⟨m - r.val, by dsimp; omega⟩) *
            (shiftedPrincipalMinor (gtWordPrev (m + 2) y * antiDiagBlockMatrix (m + 2) F) r hr /
              leadingPrincipalMinor
                (gtWordPrev (m + 2) y * antiDiagBlockMatrix (m + 2) F) hr.le)
        else 0 := by
  rw [shiftedPrincipalMinor_div_leading_gtWord_mul_antiDiag y hy r hr]; congr 1; split_ifs with hr'
  · congr 1; let A := gtWord (m + 1) (fun k ↦ y k.castSucc) * antiDiagMatrix (m + 1) F
    have hs := shiftedPrincipalMinor_embedTopLeft A ⟨r.val, by omega⟩ hr'
    have hl := leadingPrincipalMinor_embedTopLeft A hr'.le
    rw [gtWordPrev_mul_antiDiagBlock_eq_embed]
    exact congrArg₂ (· / ·) (by convert hs.symm using 2; exact Fin.ext rfl) hl.symm
  · rfl
end BlockMinorRecursions

/-! ### 2. Unit Gelfand–Tsetlin Parameterization and Injectivity -/
section GTUnitWord
/-- Triangular tuple of unit parameters `(y_{k, i})_{0 ≤ k < n - 1, 0 ≤ i ≤ k}` in `Fˣ`
indexing the Gelfand–Tsetlin torus inside $U_n(F)$. -/
abbrev GTUnitParams (n : ℕ) (F : Type*) [Semiring F] : Type _ :=
  ∀ k : Fin (n - 1), Fin (k.val + 1) → Fˣ
/-- Upper-unitriangular group element $u(y) \in U_n(F)$ built from unit Gelfand–Tsetlin
parameters `y`. -/
noncomputable def gtUnitWord (n : ℕ) {F : Type*} [CommRing F]
    (y : ∀ k : Fin (n - 1), Fin (k.val + 1) → Fˣ) : upperUnitriangularGroup (Fin n) F :=
  let hM := isUpperUnitriangular_gtWord n (fun k i ↦ (y k i : F))
  ⟨hM.toGL, UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hM⟩
/-- Unfolding identity for `gtUnitWord`. -/
theorem gtUnitWord_def (n : ℕ) {F : Type*} [CommRing F]
    (y : ∀ k : Fin (n - 1), Fin (k.val + 1) → Fˣ) :
    gtUnitWord n y = ⟨(isUpperUnitriangular_gtWord n (fun k i ↦ (y k i : F))).toGL,
      UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup _⟩ := by rfl
/-- Underlying matrix of `gtUnitWord n y` equals `gtWord n` evaluated at the coerced units. -/
@[simp] theorem coe_gtUnitWord (n : ℕ) {F : Type*} [CommRing F]
    (y : ∀ k : Fin (n - 1), Fin (k.val + 1) → Fˣ) :
    ((gtUnitWord n y : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
      gtWord n (fun k i ↦ (y k i : F)) := by rw [gtUnitWord_def, IsUpperUnitriangular.coe_toGL]
private theorem gtWord_units_injective :
    ∀ (n : ℕ) {F : Type*} [CommRing F],
      Function.Injective (fun y : ∀ k : Fin (n - 1), Fin (k.val + 1) → Fˣ ↦
        gtWord n (fun k i ↦ (y k i : F)))
  | 0, _, _, _, _, _ | 1, _, _, _, _, _ => funext fun k ↦ Fin.elim0 k
  | m + 2, F, _, y₁, y₂, heq => by
    let U₁ := gtWord (m + 1) (fun k i ↦ (y₁ k.castSucc i : F))
    let U₂ := gtWord (m + 1) (fun k i ↦ (y₂ k.castSucc i : F))
    let v₁ : Fin (m + 1) → Fˣ := y₁ ⟨m, Nat.lt_succ_self m⟩
    let v₂ : Fin (m + 1) → Fˣ := y₂ ⟨m, Nat.lt_succ_self m⟩
    have hmul : embedTopLeft U₁ *
          gtLayer (m + 2) m (Nat.lt_succ_self (m + 1)) (fun i ↦ (v₁ i : F)) =
        embedTopLeft U₂ *
          gtLayer (m + 2) m (Nat.lt_succ_self (m + 1)) (fun i ↦ (v₂ i : F)) := by
      dsimp only at heq; rwa [gtWord_eq_prev_mul_gtLayer (by omega : 2 ≤ m + 2),
        gtWord_eq_prev_mul_gtLayer (by omega : 2 ≤ m + 2),
        gtWordPrev_succ_succ_eq_embed, gtWordPrev_succ_succ_eq_embed] at heq
    have hdesc : ∀ d ≤ m + 1, (∀ r c : Fin (m + 1), m + 1 - d ≤ c.val → U₁ r c = U₂ r c) ∧
        (∀ c : Fin (m + 1), m + 1 - d ≤ c.val → v₁ c = v₂ c) := by
      intro d; induction d with
      | zero => exact fun _ ↦ ⟨fun _ c _ ↦ False.elim (by have := c.isLt; omega),
          fun c _ ↦ False.elim (by have := c.isLt; omega)⟩
      | succ d ih =>
        intro hd; obtain ⟨hU_prev, hv_prev⟩ := ih (by omega); let c₀ : ℕ := m - d
        have hcol_succ : ∀ r : Fin (m + 1), embedTopLeft U₁ r.castSucc ⟨c₀ + 1, by omega⟩ =
            embedTopLeft U₂ r.castSucc ⟨c₀ + 1, by omega⟩ := fun r ↦ by
          by_cases hlast : c₀ + 1 = m + 1
          · rw [show (⟨c₀ + 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) from Fin.ext hlast,
              embedTopLeft_apply_last_right, embedTopLeft_apply_last_right]
          · let c' : Fin (m + 1) := ⟨c₀ + 1, by omega⟩
            rw [show (⟨c₀ + 1, by omega⟩ : Fin (m + 2)) = c'.castSucc from Fin.ext rfl,
              embedTopLeft_apply_castSucc, embedTopLeft_apply_castSucc]
            exact hU_prev r c' (by dsimp [c', c₀]; omega)
        have hprod_eq : ∀ r : Fin (m + 1), U₁ r ⟨c₀, by omega⟩ * (v₁ ⟨c₀, by omega⟩ : F) =
            U₂ r ⟨c₀, by omega⟩ * (v₂ ⟨c₀, by omega⟩ : F) := fun r ↦ by
          have hent := congrArg (fun M : Matrix (Fin (m + 2)) (Fin (m + 2)) F ↦
            M r.castSucc ⟨c₀ + 1, by omega⟩) hmul
          rw [mul_gtLayer_apply_succ_le (Nat.lt_succ_self (m + 1)) _ _ r.castSucc c₀ (by omega),
            mul_gtLayer_apply_succ_le (Nat.lt_succ_self (m + 1)) _ _ r.castSucc c₀ (by omega),
            hcol_succ r] at hent
          simpa only [show (⟨c₀, by omega⟩ : Fin (m + 2)) =
            (⟨c₀, by omega⟩ : Fin (m + 1)).castSucc from Fin.ext rfl,
            embedTopLeft_apply_castSucc] using add_left_cancel hent
        have hv_c₀ : v₁ ⟨c₀, by omega⟩ = v₂ ⟨c₀, by omega⟩ := by
          have hdiag := hprod_eq ⟨c₀, by omega⟩; dsimp only [U₁, U₂] at hdiag
          rw [(isUpperUnitriangular_gtWord (m + 1) _).apply_diag ⟨c₀, by omega⟩,
            (isUpperUnitriangular_gtWord (m + 1) _).apply_diag ⟨c₀, by omega⟩,
            one_mul, one_mul] at hdiag; exact Units.ext hdiag
        have hU_c₀ : ∀ r : Fin (m + 1), U₁ r ⟨c₀, by omega⟩ = U₂ r ⟨c₀, by omega⟩ := fun r ↦ by
          have hr := hprod_eq r; rw [← hv_c₀, mul_comm _ (v₁ ⟨c₀, by omega⟩ : F),
            mul_comm (U₂ _ _) (v₁ ⟨c₀, by omega⟩ : F)] at hr
          exact (v₁ ⟨c₀, by omega⟩).isUnit.mul_right_inj.mp hr
        refine ⟨fun r c hc ↦ ?_, fun c hc ↦ ?_⟩ <;> by_cases hce : c.val = c₀
        · exact (Fin.ext hce : c = ⟨c₀, by omega⟩) ▸ hU_c₀ r
        · exact hU_prev r c (by omega)
        · exact (Fin.ext hce : c = ⟨c₀, by omega⟩) ▸ hv_c₀
        · exact hv_prev c (by omega)
    obtain ⟨hU_all, hv_all⟩ := hdesc (m + 1) le_rfl
    have hy_prev : (fun k : Fin m ↦ y₁ k.castSucc) = (fun k : Fin m ↦ y₂ k.castSucc) :=
      gtWord_units_injective (m + 1) (Matrix.ext fun r c ↦ hU_all r c (by omega))
    funext k; exact Fin.lastCases (funext fun c ↦ hv_all c (by omega)) (congrFun hy_prev) k
/-- The unit Gelfand–Tsetlin parameterization `gtUnitWord n` is injective over any commutative
ring `F`. -/
theorem gtUnitWord_injective (n : ℕ) {F : Type*} [CommRing F] :
    Function.Injective (gtUnitWord n (F := F)) := fun _ _ h ↦
  gtWord_units_injective n (by
    simpa only [coe_gtUnitWord] using congrArg
      (fun u : upperUnitriangularGroup (Fin n) F ↦
        ((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) h)
end GTUnitWord

/-! ### 3. Whittaker Vector on `gtUnitWord * gAntiDiag` (Section 4, Proposition 4.1) -/
section WhittakerEvaluation
/-- Coercion of `w0GL n F` to a matrix coincides with `antiDiagMatrix n F`. -/
theorem coe_w0GL_eq_antiDiagMatrix (n : ℕ) (F : Type*) [Semiring F] :
    (w0GL n F : Matrix (Fin n) (Fin n) F) = antiDiagMatrix n F := by
  ext i j; have := i.isLt; have := j.isLt; rw [coe_w0GL_apply, antiDiagMatrix_apply]
  exact if_congr (by rw [Fin.ext_iff, Fin.val_rev]; omega) rfl rfl
/-- Matrix coercion of `gAntiDiag a` factors as `diagonal a * antiDiagMatrix n F`. -/
theorem coe_gAntiDiag_eq_diagonal_mul_antiDiagMatrix {n : ℕ} {F : Type*} [Semiring F]
    (a : Fin n → Fˣ) :
    (gAntiDiag a : Matrix (Fin n) (Fin n) F) =
      diagonal (fun i ↦ (a i : F)) * antiDiagMatrix n F := by
  rw [gAntiDiag_def, Units.val_mul, diagGL_coe, coe_w0GL_eq_antiDiagMatrix]
/-- Evaluation of `unipotentChar` on `gtUnitWord n y` as the additive character applied to the sum
of all unit parameters. -/
theorem unipotentChar_gtUnitWord (n : ℕ) {F : Type*} [CommRing F] (ψ : AddChar F ℂ)
    (y : ∀ k : Fin (n - 1), Fin (k.val + 1) → Fˣ) :
    unipotentChar n ψ (gtUnitWord n y) =
      ψ (∑ k : Fin (n - 1), ∑ i : Fin (k.val + 1), (y k i : F)) := by
  rw [unipotentChar_apply]; congr 1; simp_rw [coe_gtUnitWord, gtWord_apply_superdiag]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  let emb : Fin (k.val + 1) ↪ Fin (n - 1) :=
    ⟨fun j ↦ ⟨j.val, by have := j.isLt; have := k.isLt; omega⟩,
      fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
  · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [show (emb j).val ≤ k.val from Nat.lt_succ_iff.mp j.isLt, ↓reduceDIte]; congr 2
  · intro i _ hi
    have hnot : ¬i.val ≤ k.val := fun hle ↦
      hi (Finset.mem_map.mpr ⟨⟨i.val, Nat.lt_succ_of_le hle⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hnot]
/-- Explicit `i`-th diagonal unit of the lower-triangular Gauss–Bruhat factor of
`gtUnitWord n y * gAntiDiag a`. -/
def gtBorelDiagUnit {n : ℕ} {F : Type*} [CommRing F]
    (y : ∀ k : Fin (n - 1), Fin (k.val + 1) → Fˣ) (a : Fin n → Fˣ) (i : Fin n) : Fˣ :=
  (-1 : Fˣ) ^ i.val * a (Fin.rev i) *
    (∏ k ∈ (Finset.univ : Finset (Fin (n - 1))).filter (fun k ↦ i.val ≤ k.val),
      y k ⟨k.val - i.val, by omega⟩) /
    (if hi : 0 < i.val then
      ∏ j : Fin i.val, y ⟨i.val - 1, by omega⟩ ⟨j.val, by dsimp; omega⟩ else 1)
/-- Unfolding identity for `gtBorelDiagUnit`. -/
theorem gtBorelDiagUnit_def {n : ℕ} {F : Type*} [CommRing F]
    (y : ∀ k : Fin (n - 1), Fin (k.val + 1) → Fˣ) (a : Fin n → Fˣ) (i : Fin n) :
    gtBorelDiagUnit y a i = (-1 : Fˣ) ^ i.val * a (Fin.rev i) *
      (∏ k ∈ (Finset.univ : Finset (Fin (n - 1))).filter (fun k ↦ i.val ≤ k.val),
        y k ⟨k.val - i.val, by omega⟩) /
      (if hi : 0 < i.val then
        ∏ j : Fin i.val, y ⟨i.val - 1, by omega⟩ ⟨j.val, by dsimp; omega⟩ else 1) := by rfl
private theorem coe_gtBorelDiagUnit {n : ℕ} {F : Type*} [Field F]
    (y : ∀ k : Fin (n - 1), Fin (k.val + 1) → Fˣ) (a : Fin n → Fˣ) (i : Fin n) :
    (gtBorelDiagUnit y a i : F) = ((-1 : F) ^ i.val *
        (∏ k ∈ (Finset.univ : Finset (Fin (n - 1))).filter (fun k ↦ i.val ≤ k.val),
          (y k ⟨k.val - i.val, by omega⟩ : F)) /
        (if hi : 0 < i.val then
          ∏ r : Fin i.val, (y ⟨i.val - 1, by omega⟩ ⟨i.val - 1 - r.val, by dsimp; omega⟩ : F)
        else 1)) * (a (Fin.rev i) : F) := by
  rw [gtBorelDiagUnit_def, Units.val_div_eq_div_val]
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Units.coe_prod]
  split_ifs with hi
  · simp only [Units.coe_prod]
    rw [show (∏ j : Fin i.val, (y ⟨i.val - 1, by omega⟩ ⟨j.val, by dsimp; omega⟩ : F)) =
        ∏ r : Fin i.val, (y ⟨i.val - 1, by omega⟩ ⟨i.val - 1 - r.val, by dsimp; omega⟩ : F)
      from Fintype.prod_equiv Fin.revPerm _ _ fun j ↦ by
        congr 2; ext; simp only [Fin.revPerm_apply, Fin.val_rev]; have := j.isLt; omega]; ring
  · simp only [Units.val_one, div_one]; ring
private theorem exists_borel_mul_unipotent_gtUnitWord_mul_gAntiDiag {n : ℕ} (hn : 1 ≤ n)
    {F : Type*} [Field F] (y : ∀ k : Fin (n - 1), Fin (k.val + 1) → Fˣ) (a : Fin n → Fˣ) :
    ∃ (b : lowerTriangularGroup (Fin n) F) (u' : upperUnitriangularGroup (Fin n) F),
      (gtUnitWord n y : GL (Fin n) F) * gAntiDiag a = (b : GL (Fin n) F) * (u' : GL (Fin n) F) ∧
      lowerTriangularDiag b = gtBorelDiagUnit y a ∧
      (∀ (i : Fin n) (hi : i.val + 1 < n),
        ((u' : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i ⟨i.val + 1, hi⟩ =
          ((a (Fin.rev ⟨i.val + 1, hi⟩) : F) / (a (Fin.rev i) : F)) *
            ∑ k ∈ (Finset.univ : Finset (Fin (n - 1))).filter (fun k ↦ i.val ≤ k.val),
              ∏ p ∈ (Finset.univ : Finset (Fin (n - 1))).filter (fun p ↦ k.val ≤ p.val),
                (if hm : p.val + 1 < n - 1 then
                  (y ⟨p.val + 1, hm⟩ ⟨p.val - i.val, by dsimp; omega⟩ : F) else 1) /
                  (y p ⟨p.val - i.val, by omega⟩ : F)) := by
  let yF : ∀ k : Fin (n - 1), Fin (k.val + 1) → F := fun k i ↦ (y k i : F)
  let aF : Fin n → F := fun i ↦ (a i : F)
  obtain ⟨L₀, U₀, hL₀, _, hU₀, hLU₀, hL₀_diag, hU₀_super⟩ :=
    exists_lu_gtWord_mul_antiDiag_eq hn yF fun _ _ ↦ Units.ne_zero _
  let M : Matrix (Fin n) (Fin n) F := gtWord n yF * diagonal aF * antiDiagMatrix n F
  have hM_coe : (((gtUnitWord n y : GL (Fin n) F) * gAntiDiag a : GL (Fin n) F) :
      Matrix (Fin n) (Fin n) F) = M := by
    rw [Units.val_mul, coe_gtUnitWord, coe_gAntiDiag_eq_diagonal_mul_antiDiagMatrix,
      ← Matrix.mul_assoc]
  let dRev : Fin n → F := fun i ↦ (a (Fin.rev i) : F)
  let dRevInv : Fin n → F := fun i ↦ (((a (Fin.rev i))⁻¹ : Fˣ) : F)
  have hd_mul : diagonal dRev * diagonal dRevInv = 1 := by
    rw [diagonal_mul_diagonal]
    convert diagonal_one (n := Fin n) (α := F) with i; exact Units.mul_inv (a (Fin.rev i))
  let L : Matrix (Fin n) (Fin n) F := L₀ * diagonal dRev
  let U : Matrix (Fin n) (Fin n) F := diagonal dRevInv * U₀ * diagonal dRev
  have hL_tri : L.IsLowerTriangular := hL₀.mul (blockTriangular_diagonal dRev)
  have hU_unitri : U.IsUpperUnitriangular := (isUpperUnitriangular_def U).mpr
    ⟨fun i j hij ↦ by simp [U, diagonal_mul, mul_diagonal, hU₀.isUpperTriangular hij],
     fun i ↦ by simp only [U, diagonal_mul, mul_diagonal, hU₀.apply_diag i, mul_one]
                exact Units.inv_mul (a (Fin.rev i))⟩
  have hM_eq : M = L * U := by
    dsimp only [M, L, U]; rw [Matrix.mul_assoc (gtWord n yF), diagonal_mul_antiDiagMatrix,
      ← Matrix.mul_assoc, show (aF ∘ Fin.rev) = dRev from rfl, hLU₀]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (diagonal dRev) (diagonal dRevInv), hd_mul, Matrix.one_mul]
  let u' : upperUnitriangularGroup (Fin n) F :=
    ⟨hU_unitri.toGL, UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hU_unitri⟩
  have hu'_coe : ((u' : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) = U :=
    IsUpperUnitriangular.coe_toGL hU_unitri
  let bGL : GL (Fin n) F := ((gtUnitWord n y : GL (Fin n) F) * gAntiDiag a) * (u' : GL (Fin n) F)⁻¹
  have hbGL_coe : (bGL : Matrix (Fin n) (Fin n) F) = L := by
    have hmul_u : (bGL : Matrix (Fin n) (Fin n) F) * U = L * U := by
      rw [← hu'_coe, ← Units.val_mul]
      simp only [bGL, mul_assoc, inv_mul_cancel, mul_one, hM_coe, hM_eq, hu'_coe]
    calc (bGL : Matrix (Fin n) (Fin n) F) = ((bGL : Matrix (Fin n) (Fin n) F) * U) *
            (((u' : GL (Fin n) F)⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) := by
          rw [Matrix.mul_assoc, ← hu'_coe, ← Units.val_mul, mul_inv_cancel, Units.val_one,
            Matrix.mul_one]
      _ = L := by rw [hmul_u, Matrix.mul_assoc, ← hu'_coe, ← Units.val_mul, mul_inv_cancel,
          Units.val_one, Matrix.mul_one]
  let b : lowerTriangularGroup (Fin n) F :=
    ⟨bGL, LowerTriangularGroup.mem_iff.mpr (hbGL_coe ▸ hL_tri)⟩
  refine ⟨b, u', by simp [b, bGL, mul_assoc], ?_, ?_⟩
  · ext i; rw [lowerTriangularDiag_apply_val, coe_gtBorelDiagUnit]
    change (bGL : Matrix (Fin n) (Fin n) F) i i = _; rw [hbGL_coe]
    simp only [L, mul_diagonal, dRev, hL₀_diag i, yF]
  · intro i hi; rw [hu'_coe]; simp only [U, diagonal_mul, mul_diagonal, dRev, dRevInv]
    rw [hU₀_super i hi, Units.val_inv_eq_inv_val]; dsimp only [yF]; ring
/-- Explicit evaluation of `whittakerVector n ψ χ` at `gtUnitWord n y * gAntiDiag a` ($n \ge 1$). -/
theorem whittakerVector_gtUnitWord_mul_gAntiDiag {n : ℕ} (hn : 1 ≤ n) {F : Type*} [Field F]
    (ψ : AddChar F ℂ) (χ : Fin n → Fˣ →* ℂˣ)
    (y : ∀ k : Fin (n - 1), Fin (k.val + 1) → Fˣ) (a : Fin n → Fˣ) :
    (whittakerVector n ψ χ : GL (Fin n) F → ℂ) ((gtUnitWord n y : GL (Fin n) F) * gAntiDiag a) =
      (∏ i : Fin n, ((χ i (gtBorelDiagUnit y a i) : ℂˣ) : ℂ)) *
        ψ (∑ i : Fin (n - 1),
          ((a (Fin.rev ⟨i.val + 1, by omega⟩) : F) / (a (Fin.rev ⟨i.val, by omega⟩) : F)) *
            ∑ k ∈ (Finset.univ : Finset (Fin (n - 1))).filter (fun k ↦ i.val ≤ k.val),
              ∏ p ∈ (Finset.univ : Finset (Fin (n - 1))).filter (fun p ↦ k.val ≤ p.val),
                (if hm : p.val + 1 < n - 1 then
                  (y ⟨p.val + 1, hm⟩ ⟨p.val - i.val, by dsimp; omega⟩ : F) else 1) /
                  (y p ⟨p.val - i.val, by omega⟩ : F)) := by
  obtain ⟨b, u', hfac, hdiag, hsuper⟩ := exists_borel_mul_unipotent_gtUnitWord_mul_gAntiDiag hn y a
  rw [hfac, (whittakerVector n ψ χ).2 b _, whittakerVector_apply_upperUnitriangular,
    borelChar_apply, hdiag, unipotentChar_apply]
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ hsuper ⟨i.val, by omega⟩ (by dsimp; omega)
end WhittakerEvaluation

/-! ### 4. GT-Locus Whittaker Function, Boundary Decomposition, and Recursion (Theorem 4.1) -/
section GTWhittakerRecursion
/-- The Gelfand–Tsetlin locus Whittaker sum restricting the coset sum defining
`whittakerFunction n ψ χ (gAntiDiag a)` to the unit-parameterized torus `gtUnitWord n`. -/
noncomputable def gtWhittakerFunction (n : ℕ) {F : Type*} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (χ : Fin n → Fˣ →* ℂˣ) (a : Fin n → Fˣ) : ℂ :=
  let _ : Fintype Fˣ := Fintype.ofFinite _
  ((lowerTriangularGroup (Fin n) F).index : ℂ)⁻¹ *
    ∑ y : (∀ k : Fin (n - 1), Fin (k.val + 1) → Fˣ),
      (whittakerVector n ψ χ : GL (Fin n) F → ℂ)
        ((gtUnitWord n y : GL (Fin n) F) * gAntiDiag a) *
        star (unipotentChar n ψ (gtUnitWord n y))
private theorem gtWhittakerFunction_def' (n : ℕ) {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    (ψ : AddChar F ℂ) (χ : Fin n → Fˣ →* ℂˣ) (a : Fin n → Fˣ) :
    gtWhittakerFunction n ψ χ a = ((lowerTriangularGroup (Fin n) F).index : ℂ)⁻¹ *
      ∑ y : (∀ k : Fin (n - 1), Fin (k.val + 1) → Fˣ),
        (whittakerVector n ψ χ : GL (Fin n) F → ℂ)
          ((gtUnitWord n y : GL (Fin n) F) * gAntiDiag a) *
          star (unipotentChar n ψ (gtUnitWord n y)) := by
  dsimp only [gtWhittakerFunction]; congr 1; convert rfl
/-- Unfolding identity for `gtWhittakerFunction`. -/
theorem gtWhittakerFunction_def (n : ℕ) {F : Type*} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (χ : Fin n → Fˣ →* ℂˣ) (a : Fin n → Fˣ) :
    let _ : Fintype Fˣ := Fintype.ofFinite _
    gtWhittakerFunction n ψ χ a = ((lowerTriangularGroup (Fin n) F).index : ℂ)⁻¹ *
      ∑ y : (∀ k : Fin (n - 1), Fin (k.val + 1) → Fˣ),
        (whittakerVector n ψ χ : GL (Fin n) F → ℂ)
          ((gtUnitWord n y : GL (Fin n) F) * gAntiDiag a) *
          star (unipotentChar n ψ (gtUnitWord n y)) := by rfl
/-- Boundary-strata contribution to `whittakerFunction n ψ χ (gAntiDiag a)` from elements of
$U_n(F)$ outside the image of `gtUnitWord n`. -/
noncomputable def gtBoundaryWhittakerSum (n : ℕ) {F : Type*} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (χ : Fin n → Fˣ →* ℂˣ) (a : Fin n → Fˣ) : ℂ :=
  let _ : Fintype (upperUnitriangularGroup (Fin n) F) := Fintype.ofFinite _
  let _ : DecidablePred
    (fun u : upperUnitriangularGroup (Fin n) F ↦ u ∉ Set.range (gtUnitWord n)) :=
    Classical.decPred _
  ((lowerTriangularGroup (Fin n) F).index : ℂ)⁻¹ *
    ∑ u ∈ Finset.univ.filter (fun u : upperUnitriangularGroup (Fin n) F ↦
        u ∉ Set.range (gtUnitWord n)),
      (whittakerVector n ψ χ : GL (Fin n) F → ℂ) ((u : GL (Fin n) F) * gAntiDiag a) *
        star (unipotentChar n ψ u)
private theorem gtBoundaryWhittakerSum_def' (n : ℕ) {F : Type*} [Field F] [Fintype F]
    [Fintype (upperUnitriangularGroup (Fin n) F)]
    [DecidablePred (fun u : upperUnitriangularGroup (Fin n) F ↦ u ∉ Set.range (gtUnitWord n))]
    (ψ : AddChar F ℂ) (χ : Fin n → Fˣ →* ℂˣ) (a : Fin n → Fˣ) :
    gtBoundaryWhittakerSum n ψ χ a = ((lowerTriangularGroup (Fin n) F).index : ℂ)⁻¹ *
      ∑ u ∈ Finset.univ.filter (fun u : upperUnitriangularGroup (Fin n) F ↦
          u ∉ Set.range (gtUnitWord n)),
        (whittakerVector n ψ χ : GL (Fin n) F → ℂ) ((u : GL (Fin n) F) * gAntiDiag a) *
          star (unipotentChar n ψ u) := by dsimp only [gtBoundaryWhittakerSum]; congr 1; convert rfl
/-- Unfolding identity for `gtBoundaryWhittakerSum`. -/
theorem gtBoundaryWhittakerSum_def (n : ℕ) {F : Type*} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (χ : Fin n → Fˣ →* ℂˣ) (a : Fin n → Fˣ) :
    let _ : Fintype (upperUnitriangularGroup (Fin n) F) := Fintype.ofFinite _
    let _ : DecidablePred
      (fun u : upperUnitriangularGroup (Fin n) F ↦ u ∉ Set.range (gtUnitWord n)) :=
      Classical.decPred _
    gtBoundaryWhittakerSum n ψ χ a = ((lowerTriangularGroup (Fin n) F).index : ℂ)⁻¹ *
      ∑ u ∈ Finset.univ.filter (fun u : upperUnitriangularGroup (Fin n) F ↦
          u ∉ Set.range (gtUnitWord n)),
        (whittakerVector n ψ χ : GL (Fin n) F → ℂ) ((u : GL (Fin n) F) * gAntiDiag a) *
          star (unipotentChar n ψ u) := by rfl
private theorem gtWhittakerFunction_eq_sum_image' (n : ℕ) {F : Type*} [Field F] [Fintype F]
    [Fintype Fˣ] [DecidableEq (upperUnitriangularGroup (Fin n) F)]
    (ψ : AddChar F ℂ) (χ : Fin n → Fˣ →* ℂˣ) (a : Fin n → Fˣ) :
    gtWhittakerFunction n ψ χ a = ((lowerTriangularGroup (Fin n) F).index : ℂ)⁻¹ *
      ∑ u ∈ Finset.univ.image (gtUnitWord n (F := F)),
        (whittakerVector n ψ χ : GL (Fin n) F → ℂ) ((u : GL (Fin n) F) * gAntiDiag a) *
          star (unipotentChar n ψ u) := by
  rw [gtWhittakerFunction_def', Finset.sum_image fun _ _ _ _ h ↦ gtUnitWord_injective n h]
/-- By injectivity of `gtUnitWord`, `gtWhittakerFunction` equals the partial sum of the Whittaker
coset sum over `Finset.univ.image (gtUnitWord n)`. -/
theorem gtWhittakerFunction_eq_sum_image (n : ℕ) {F : Type*} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (χ : Fin n → Fˣ →* ℂˣ) (a : Fin n → Fˣ) :
    let _ : Fintype Fˣ := Fintype.ofFinite _
    let _ : DecidableEq (upperUnitriangularGroup (Fin n) F) := Classical.decEq _
    gtWhittakerFunction n ψ χ a = ((lowerTriangularGroup (Fin n) F).index : ℂ)⁻¹ *
      ∑ u ∈ Finset.univ.image (gtUnitWord n (F := F)),
        (whittakerVector n ψ χ : GL (Fin n) F → ℂ) ((u : GL (Fin n) F) * gAntiDiag a) *
          star (unipotentChar n ψ u) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : DecidableEq (upperUnitriangularGroup (Fin n) F) := Classical.decEq _
  exact gtWhittakerFunction_eq_sum_image' n ψ χ a
/-- Decomposition of the full Whittaker value at `gAntiDiag a` into `gtWhittakerFunction` plus
`gtBoundaryWhittakerSum`. -/
theorem whittakerFunction_gAntiDiag_eq_gt_add_boundary (n : ℕ) {F : Type*} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (χ : Fin n → Fˣ →* ℂˣ) (a : Fin n → Fˣ) :
    (whittakerFunction n ψ χ : GL (Fin n) F → ℂ) (gAntiDiag a) =
      gtWhittakerFunction n ψ χ a + gtBoundaryWhittakerSum n ψ χ a := by
  classical
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : Fintype (upperUnitriangularGroup (Fin n) F) := Fintype.ofFinite _
  have hw := whittakerFunction_apply n ψ χ (gAntiDiag a); dsimp only at hw
  have himg : Finset.univ.filter (fun u : upperUnitriangularGroup (Fin n) F ↦
      u ∈ Set.range (gtUnitWord n)) = Finset.univ.image (gtUnitWord n (F := F)) := by
    ext u; simp [Set.mem_range]
  rw [gtWhittakerFunction_eq_sum_image', gtBoundaryWhittakerSum_def', ← mul_add, ← himg,
    Finset.sum_filter_add_sum_filter_not]; exact hw
/-- In dimension $1$, `gtWhittakerFunction 1 ψ χ a` evaluates to $\chi_0(a_0)$. -/
@[simp] theorem gtWhittakerFunction_finOne {F : Type*} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (χ : Fin 1 → Fˣ →* ℂˣ) (a : Fin 1 → Fˣ) :
    gtWhittakerFunction 1 ψ χ a = ((χ 0 (a 0) : ℂˣ) : ℂ) := by
  classical
  let _ : Fintype Fˣ := Fintype.ofFinite _
  have hind : (lowerTriangularGroup (Fin 1) F).index = 1 := by
    rw [index_lowerTriangularGroup_eq_prod_geom]; simp
  have huniq : (Finset.univ : Finset (∀ k : Fin 0, Fin (k.val + 1) → Fˣ)) = {fun k ↦ Fin.elim0 k} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun _ _ ↦ funext fun k ↦ Fin.elim0 k⟩
  rw [gtWhittakerFunction_def', hind, Nat.cast_one, inv_one, one_mul, huniq, Finset.sum_singleton,
    whittakerVector_gtUnitWord_mul_gAntiDiag le_rfl, unipotentChar_gtUnitWord]
  simp [gtBorelDiagUnit_def]

/-- In $\mathrm{GL}_2(F)$, `gtBoundaryWhittakerSum` vanishes and `gtWhittakerFunction 2` agrees
identically with `whittakerFunction 2` on `gAntiDiag a`. -/
theorem gtWhittakerFunction_finTwo_eq {F : Type*} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (χ : Fin 2 → Fˣ →* ℂˣ) (a : Fin 2 → Fˣ) :
    gtBoundaryWhittakerSum 2 ψ χ a = 0 ∧
      gtWhittakerFunction 2 ψ χ a = (whittakerFunction 2 ψ χ : GL (Fin 2) F → ℂ) (gAntiDiag a) := by
  classical
  let _ : Fintype (upperUnitriangularGroup (Fin 2) F) := Fintype.ofFinite _
  have hbnd : gtBoundaryWhittakerSum 2 ψ χ a = 0 := by
    rw [gtBoundaryWhittakerSum_def', mul_eq_zero]; right; refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hnot : u ∉ Set.range (gtUnitWord 2) := (Finset.mem_filter.mp hu).2
    let x : F := ((u : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1
    have hx0 : x = 0 := by
      by_contra hne; apply hnot; refine ⟨fun _ _ ↦ Units.mk0 x hne, ?_⟩
      apply UpperUnitriangularGroup.ext; intro i j hij
      have hi0 : i = 0 := Fin.ext (by have := j.isLt; have := Fin.lt_def.mp hij; omega)
      have hj1 : j = 1 := Fin.ext (by have := j.isLt; have := Fin.lt_def.mp hij; omega)
      subst hi0 hj1
      rw [coe_gtUnitWord, show (1 : Fin 2) = ⟨(0 : Fin 2).val + 1, by omega⟩ from rfl,
        gtWord_apply_superdiag, show (Finset.univ : Finset (Fin 1)) = {0} from
          by ext k; simp [Fin.eq_zero k], Finset.sum_singleton]; simp [x]
    have hnotMem : (u : GL (Fin 2) F) * gAntiDiag a ∉
        (lowerTriangularGroup (Fin 2) F : Set (GL (Fin 2) F)) *
          (upperUnitriangularGroup (Fin 2) F : Set (GL (Fin 2) F)) := by
      rintro ⟨b, hb, v, hv, hbv⟩
      have h00_lhs : (((u : GL (Fin 2) F) * gAntiDiag a : GL (Fin 2) F) :
          Matrix (Fin 2) (Fin 2) F) 0 0 = 0 := by
        rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, coe_gAntiDiag_apply,
          coe_gAntiDiag_apply,
          show ((u : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 from hx0]; simp
      have h00_rhs : ((b * v : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 := by
        rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
          (UpperUnitriangularGroup.mem_iff.mp hv).apply_diag 0,
          (UpperUnitriangularGroup.mem_iff.mp hv).isUpperTriangular (by decide : (0 : Fin 2) < 1),
          mul_one, mul_zero, add_zero]; exact Units.ne_zero (lowerTriangularDiag ⟨b, hb⟩ 0)
      change b * v = _ at hbv; exact h00_rhs (hbv ▸ h00_lhs)
    rw [whittakerVector_apply_of_notMem_borel_mul_unipotent 2 ψ χ hnotMem, zero_mul]
  exact ⟨hbnd, by rw [whittakerFunction_gAntiDiag_eq_gt_add_boundary, hbnd, add_zero]⟩
/-- Additive character phase factor $\widetilde{Q}_{\mathrm{GL}_m}^{\mathrm{GL}_{m+1}}(a; t)$ in
the minimal-parabolic Gelfand–Tsetlin recursion. -/
noncomputable def gtRecursionPhase {m : ℕ} {F : Type*} [Field F]
    (ψ : AddChar F ℂ) (a : Fin (m + 1) → Fˣ) (t : Fin m → Fˣ) : ℂ :=
  ψ (∑ k : Fin m, ((a k.castSucc : F) / (t k : F) - (t k : F) / (a k.succ : F)))
/-- Unfolding identity for `gtRecursionPhase`. -/
theorem gtRecursionPhase_def {m : ℕ} {F : Type*} [Field F]
    (ψ : AddChar F ℂ) (a : Fin (m + 1) → Fˣ) (t : Fin m → Fˣ) :
    gtRecursionPhase ψ a t =
      ψ (∑ k : Fin m, ((a k.castSucc : F) / (t k : F) - (t k : F) / (a k.succ : F))) := by rfl
/-- Recursion kernel $Q_{\mathrm{GL}_m}^{\mathrm{GL}_{m+1}}(a; t \mid \chi_{\mathrm{last}})$ in
the minimal-parabolic Gelfand–Tsetlin recursion. -/
noncomputable def gtRecursionKernel {m : ℕ} {F : Type*} [Field F]
    (ψ : AddChar F ℂ) (χ_last : Fˣ →* ℂˣ) (a : Fin (m + 1) → Fˣ) (t : Fin m → Fˣ) : ℂ :=
  ((χ_last ((-1 : Fˣ) ^ m * (∏ i : Fin (m + 1), a i) / (∏ k : Fin m, t k)) : ℂˣ) : ℂ) *
    gtRecursionPhase ψ a t
/-- Unfolding identity for `gtRecursionKernel`. -/
theorem gtRecursionKernel_def {m : ℕ} {F : Type*} [Field F]
    (ψ : AddChar F ℂ) (χ_last : Fˣ →* ℂˣ) (a : Fin (m + 1) → Fˣ) (t : Fin m → Fˣ) :
    gtRecursionKernel ψ χ_last a t =
      ((χ_last ((-1 : Fˣ) ^ m * (∏ i : Fin (m + 1), a i) / (∏ k : Fin m, t k)) : ℂˣ) : ℂ) *
        gtRecursionPhase ψ a t := by rfl
private lemma tri_succ_div_two (r : ℕ) : (r + 1) * (r + 1 - 1) / 2 = r * (r - 1) / 2 + r := by
  rcases r with _ | m; · rfl
  have h : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
  simp only [Nat.add_sub_cancel]; rw [h]; omega
private lemma index_lowerTriangularGroup_inv_succ (m : ℕ) {F : Type*} [Field F] [Fintype F] :
    ((lowerTriangularGroup (Fin (m + 2)) F).index : ℂ)⁻¹ =
      (((Fintype.card F : ℂ) - 1) / ((Fintype.card F : ℂ) ^ (m + 2) - 1)) *
        ((lowerTriangularGroup (Fin (m + 1)) F).index : ℂ)⁻¹ := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  set q : ℂ := (Fintype.card F : ℂ)
  have hq1_ne : q - 1 ≠ 0 :=
    sub_ne_zero.mpr (by dsimp only [q]; exact_mod_cast (by omega : Fintype.card F ≠ 1))
  have hgeom : (∑ j ∈ Finset.range (m + 2), q ^ j) * (q - 1) = q ^ (m + 2) - 1 :=
    geom_sum_mul q (m + 2)
  have hsum_pos : 0 < ∑ j ∈ Finset.range (m + 2), Fintype.card F ^ j :=
    Finset.sum_pos (fun j _ ↦ pow_pos (by omega) j) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hcast : ((∑ j ∈ Finset.range (m + 2), Fintype.card F ^ j : ℕ) : ℂ) =
      ∑ j ∈ Finset.range (m + 2), q ^ j := by push_cast; rfl
  have hsum_ne : (∑ j ∈ Finset.range (m + 2), q ^ j) ≠ 0 :=
    hcast ▸ Nat.cast_ne_zero.mpr hsum_pos.ne'
  have hind := index_lowerTriangularGroup_succ (n := m + 1) (F := F)
  change (lowerTriangularGroup (Fin (m + 2)) F).index =
    (lowerTriangularGroup (Fin (m + 1)) F).index *
      ∑ j ∈ Finset.range (m + 2), Fintype.card F ^ j at hind
  rw [hind, Nat.cast_mul, mul_inv, hcast,
    mul_comm (((lowerTriangularGroup (Fin (m + 1)) F).index : ℂ)⁻¹)]
  congr 1; rw [eq_div_iff (hgeom ▸ mul_ne_zero hsum_ne hq1_ne), ← hgeom,
    inv_mul_cancel_left₀ hsum_ne]
private def gtUnitParamsSuccEquiv (m : ℕ) {F : Type*} [Semiring F] (a : Fin (m + 2) → Fˣ) :
    (Fin (m + 1) → Fˣ) × GTUnitParams (m + 1) F ≃ GTUnitParams (m + 2) F where
  toFun p := Fin.lastCases (motive := fun k : Fin (m + 1) ↦ Fin (k.val + 1) → Fˣ)
    (fun i ↦ p.1 i / a i.succ) p.2
  invFun y := (fun i ↦ y (Fin.last m) i * a i.succ, fun k ↦ y k.castSucc)
  left_inv p := by ext <;> simp [div_mul_cancel]
  right_inv y := by
    funext k; exact Fin.lastCases (funext fun i ↦ by simp [mul_div_cancel_right]) (by simp) k
private theorem gtWhittakerFunction_succ_eq' (m : ℕ) {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    (ψ : AddChar F ℂ) (χ : Fin (m + 2) → Fˣ →* ℂˣ) (a : Fin (m + 2) → Fˣ) :
    gtWhittakerFunction (m + 2) ψ χ a =
      (((Fintype.card F : ℂ) - 1) / ((Fintype.card F : ℂ) ^ (m + 2) - 1)) *
        ∑ t : Fin (m + 1) → Fˣ,
          gtRecursionKernel ψ (χ (Fin.last (m + 1))) a t *
            gtWhittakerFunction (m + 1) ψ (fun i ↦ χ i.castSucc) t := by
  rw [gtWhittakerFunction_def', index_lowerTriangularGroup_inv_succ,
    ← Fintype.sum_equiv (gtUnitParamsSuccEquiv m a) _ _ (fun _ ↦ rfl), Fintype.sum_prod_type,
    mul_assoc, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [gtWhittakerFunction_def', ← mul_assoc, mul_comm (gtRecursionKernel _ _ a t), mul_assoc]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y' _ ↦ ?_
  let y : GTUnitParams (m + 2) F := gtUnitParamsSuccEquiv m a (t, y')
  have hy_last : y ⟨m, Nat.lt_succ_self m⟩ = fun i ↦ t i / a i.succ := by
    change Fin.lastCases (motive := fun k : Fin (m + 1) ↦ Fin (k.val + 1) → Fˣ)
      (fun i ↦ t i / a i.succ) y' (Fin.last m) = _; simp
  have hy_cast : (fun k : Fin m ↦ y k.castSucc) = y' := by
    funext k; change Fin.lastCases (motive := fun k : Fin (m + 1) ↦ Fin (k.val + 1) → Fˣ)
      (fun i ↦ t i / a i.succ) y' k.castSucc = y' k; simp
  obtain ⟨b, uM, hfacM, _, _⟩ :=
    exists_borel_mul_unipotent_gtUnitWord_mul_gAntiDiag (by omega : 1 ≤ m + 2) y a
  obtain ⟨b', uM', hfacM', _, _⟩ :=
    exists_borel_mul_unipotent_gtUnitWord_mul_gAntiDiag (by omega : 1 ≤ m + 1) y' t
  let M := gtWord (m + 2) (fun k i ↦ (y k i : F)) * diagonal (fun i ↦ (a i : F)) *
    antiDiagMatrix (m + 2) F
  let M' := gtWord (m + 1) (fun k i ↦ (y' k i : F)) * diagonal (fun i ↦ (t i : F)) *
    antiDiagMatrix (m + 1) F
  have hM_lu : M = ((b : GL (Fin (m + 2)) F) : Matrix (Fin (m + 2)) (Fin (m + 2)) F) *
      ((uM : GL (Fin (m + 2)) F) : Matrix (Fin (m + 2)) (Fin (m + 2)) F) := by
    rw [← Units.val_mul, ← hfacM, Units.val_mul, coe_gtUnitWord,
      coe_gAntiDiag_eq_diagonal_mul_antiDiagMatrix, ← Matrix.mul_assoc]
  have hM'_lu : M' = ((b' : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) *
      ((uM' : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) := by
    rw [← Units.val_mul, ← hfacM', Units.val_mul, coe_gtUnitWord,
      coe_gAntiDiag_eq_diagonal_mul_antiDiagMatrix, ← Matrix.mul_assoc]
  have hb_ne : ∀ i : Fin (m + 2),
      ((b : GL (Fin (m + 2)) F) : Matrix (Fin (m + 2)) (Fin (m + 2)) F) i i ≠ 0 := fun i ↦ by
    rw [← lowerTriangularDiag_apply_val]; exact Units.ne_zero _
  have hb'_ne : ∀ i : Fin (m + 1),
      ((b' : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i i ≠ 0 := fun i ↦ by
    rw [← lowerTriangularDiag_apply_val]; exact Units.ne_zero _
  have hgw_eq : gtWord (m + 1) (fun k ↦ (fun k i ↦ (y k i : F)) k.castSucc) =
      gtWord (m + 1) (fun k i ↦ (y' k i : F)) :=
    congrArg (gtWord (m + 1))
      (by funext k i; exact congrArg Units.val (congrFun (congrFun hy_cast k) i))
  have hminor_eq : ∀ (r : ℕ) (hr : r ≤ m + 1),
      leadingPrincipalMinor M (Nat.le_succ_of_le hr) = leadingPrincipalMinor M' hr := by
    intro r hr; dsimp only [M, M']
    rw [leadingPrincipalMinor_gtWord_mul_diag_antiDiag,
      leadingPrincipalMinor_gtWord_mul_diag_antiDiag,
      leadingPrincipalMinor_gtWord_mul_antiDiag_eq_prod_mul_prev _ hr,
      gtWordPrev_mul_antiDiagBlock_eq_embed, leadingPrincipalMinor_embedTopLeft _ hr, hgw_eq]
    have hprod_eq : (∏ i : Fin r,
          (y ⟨m, Nat.lt_succ_self m⟩ ⟨m - i.val, by dsimp; omega⟩ : F)) *
        (∏ j : Fin r, (a (Fin.rev (Fin.castLE (Nat.le_succ_of_le hr) j)) : F)) =
        ∏ j : Fin r, (t (Fin.rev (Fin.castLE hr j)) : F) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hj_lt : j.val < m + 1 := lt_of_lt_of_le j.isLt hr
      have hvj := congrFun hy_last ⟨m - j.val, by dsimp; omega⟩
      have harev : Fin.rev (Fin.castLE (Nat.le_succ_of_le hr) j) =
          (⟨m - j.val, by omega⟩ : Fin (m + 1)).succ := by
        ext; simp only [Fin.val_rev, Fin.val_castLE, Fin.val_succ]; omega
      have htrev : Fin.rev (Fin.castLE hr j) = ⟨m - j.val, by omega⟩ := by
        ext; simp only [Fin.val_rev, Fin.val_castLE]; omega
      change (y ⟨m, Nat.lt_succ_self m⟩ ⟨m - j.val, by dsimp; omega⟩ : F) * _ = _
      rw [hvj, harev, htrev, Units.val_div_eq_div_val, div_mul_cancel₀ _ (Units.ne_zero _)]
    rw [mul_assoc, mul_comm (leadingPrincipalMinor _ hr), ← mul_assoc]
    exact (congrArg (· * leadingPrincipalMinor _ hr) hprod_eq).trans (mul_comm _ _)
  have hdiag_cast : ∀ i : Fin (m + 1),
      lowerTriangularDiag b i.castSucc = lowerTriangularDiag b' i := fun i ↦ by
    apply Units.ext; rw [lowerTriangularDiag_apply_val, lowerTriangularDiag_apply_val,
      lu_diag_eq_div (LowerTriangularGroup.isLowerTriangular b) hb_ne
        (UpperUnitriangularGroup.isUpperUnitriangular uM) hM_lu i.castSucc,
      lu_diag_eq_div (LowerTriangularGroup.isLowerTriangular b') hb'_ne
        (UpperUnitriangularGroup.isUpperUnitriangular uM') hM'_lu i,
      hminor_eq (i.val + 1) i.isLt, hminor_eq i.val i.isLt.le]
  have hdiag_last : lowerTriangularDiag b (Fin.last (m + 1)) =
      (-1 : Fˣ) ^ (m + 1) * (∏ i : Fin (m + 2), a i) / (∏ k : Fin (m + 1), t k) := by
    apply Units.ext; rw [lowerTriangularDiag_apply_val,
      lu_diag_eq_div (LowerTriangularGroup.isLowerTriangular b) hb_ne
        (UpperUnitriangularGroup.isUpperUnitriangular uM) hM_lu (Fin.last (m + 1)),
      Matrix.leadingPrincipalMinor_self, hminor_eq (m + 1) le_rfl,
      Matrix.leadingPrincipalMinor_self]
    have hdetM : M.det = (-1 : F) ^ ((m + 2) * (m + 1) / 2) * ∏ i : Fin (m + 2), (a i : F) := by
      dsimp only [M]; rw [det_mul, det_mul, (isUpperUnitriangular_gtWord (m + 2) _).det_eq_one,
        one_mul, det_diagonal, det_antiDiagMatrix, mul_comm]; rfl
    have hdetM' : M'.det = (-1 : F) ^ ((m + 1) * m / 2) * ∏ k : Fin (m + 1), (t k : F) := by
      dsimp only [M']; rw [det_mul, det_mul, (isUpperUnitriangular_gtWord (m + 1) _).det_eq_one,
        one_mul, det_diagonal, det_antiDiagMatrix, mul_comm]; rfl
    have hsign_ne : (-1 : F) ^ ((m + 1) * m / 2) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    have ht_ne : (∏ k : Fin (m + 1), (t k : F)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Units.ne_zero _
    have hpow := tri_succ_div_two (m + 1); simp only [Nat.add_sub_cancel] at hpow
    rw [hdetM, hdetM', hpow, pow_add, Units.val_div_eq_div_val]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      Units.coe_prod]; field_simp [hsign_ne, ht_ne]
  have hborel : borelChar (m + 2) χ b =
      ((χ (Fin.last (m + 1))
          ((-1 : Fˣ) ^ (m + 1) * (∏ i : Fin (m + 2), a i) / (∏ k : Fin (m + 1), t k)) : ℂˣ) : ℂ) *
        borelChar (m + 1) (fun i ↦ χ i.castSucc) b' := by
    rw [borelChar_apply, borelChar_apply, Fin.prod_univ_castSucc, hdiag_last, mul_comm]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ by rw [hdiag_cast i]
  have hsuper_step : ∀ r : Fin (m + 1),
      ((uM : GL (Fin (m + 2)) F) : Matrix (Fin (m + 2)) (Fin (m + 2)) F)
          ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩ =
        ((a (Fin.castSucc (Fin.rev r)) : F) / (t (Fin.rev r) : F)) +
          if hr' : r.val + 1 < m + 1 then
            ((uM' : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) r ⟨r.val + 1, hr'⟩
          else 0 := fun r ↦ by
    have := r.isLt; rw [lu_superdiag_eq_div (LowerTriangularGroup.isLowerTriangular b) hb_ne
      (UpperUnitriangularGroup.isUpperUnitriangular uM) hM_lu ⟨r.val, by omega⟩
      (by dsimp; omega)]; dsimp only [M]
    rw [shiftedPrincipalMinor_div_leading_gtWord_mul_diag_antiDiag _ (fun _ _ ↦ Units.ne_zero _)
        _ (fun _ ↦ Units.ne_zero _) ⟨r.val, by omega⟩ (by dsimp; omega),
      shiftedPrincipalMinor_div_leading_gtWord_mul_antiDiag_eq_prev _ (fun _ _ ↦ Units.ne_zero _)
        ⟨r.val, by omega⟩ (by dsimp; omega)]
    have hvr : (y ⟨m, Nat.lt_succ_self m⟩ ⟨m - r.val, by dsimp; omega⟩ : F) =
        (t (Fin.rev r) : F) / (a (Fin.rev r).succ : F) := by
      rw [← Units.val_div_eq_div_val]; congr 1
      rw [show (⟨m - r.val, by omega⟩ : Fin (m + 1)) = Fin.rev r from
        Fin.ext (by simp only [Fin.val_rev]; omega)]; exact congrFun hy_last (Fin.rev r)
    have harev1 : Fin.rev (⟨r.val + 1, by omega⟩ : Fin (m + 2)) = (Fin.rev r).castSucc :=
      Fin.ext (by simp only [Fin.val_rev, Fin.val_castSucc]; omega)
    have harev0 : Fin.rev (⟨r.val, by omega⟩ : Fin (m + 2)) = (Fin.rev r).succ :=
      Fin.ext (by simp only [Fin.val_rev, Fin.val_succ]; omega)
    dsimp only; rw [harev1, harev0, hvr, mul_add]; congr 1
    · field_simp [Units.ne_zero (a (Fin.rev r).succ), Units.ne_zero (t (Fin.rev r))]
    · split_ifs with hr'
      · have hvr1 : (y ⟨m, Nat.lt_succ_self m⟩ ⟨m - (r.val + 1), by dsimp; omega⟩ : F) =
            (t (Fin.rev ⟨r.val + 1, hr'⟩) : F) / (a (Fin.rev ⟨r.val + 1, hr'⟩).succ : F) := by
          rw [← Units.val_div_eq_div_val]; congr 1
          rw [show (⟨m - (r.val + 1), by omega⟩ : Fin (m + 1)) = Fin.rev ⟨r.val + 1, hr'⟩ from
            Fin.ext (by simp only [Fin.val_rev]; omega)]
          exact congrFun hy_last (Fin.rev ⟨r.val + 1, hr'⟩)
        have ha_eq : (Fin.rev (⟨r.val + 1, hr'⟩ : Fin (m + 1))).succ = (Fin.rev r).castSucc :=
          Fin.ext (by simp only [Fin.val_succ, Fin.val_rev, Fin.val_castSucc]; omega)
        rw [hvr1, hvr, ha_eq, gtWordPrev_mul_antiDiagBlock_eq_embed, hgw_eq]
        let A' := gtWord (m + 1) (fun k i ↦ (y' k i : F)) * antiDiagMatrix (m + 1) F
        have hdiv : shiftedPrincipalMinor (embedTopLeft A') ⟨r.val, by omega⟩ (by dsimp; omega) /
            leadingPrincipalMinor (embedTopLeft A') (by omega : r.val + 1 ≤ m + 2) =
            shiftedPrincipalMinor A' r hr' / leadingPrincipalMinor A' hr'.le :=
          congrArg₂ (· / ·)
            (by convert shiftedPrincipalMinor_embedTopLeft A' r hr' using 2; exact Fin.ext rfl)
            (leadingPrincipalMinor_embedTopLeft A' hr'.le)
        rw [hdiv, lu_superdiag_eq_div (LowerTriangularGroup.isLowerTriangular b') hb'_ne
          (UpperUnitriangularGroup.isUpperUnitriangular uM') hM'_lu r hr']; dsimp only [M']
        rw [shiftedPrincipalMinor_div_leading_gtWord_mul_diag_antiDiag _
          (fun _ _ ↦ Units.ne_zero _) _ (fun _ ↦ Units.ne_zero _) r hr', ← mul_assoc]; congr 1
        field_simp [Units.ne_zero (a (Fin.rev r).succ), Units.ne_zero (a (Fin.rev r).castSucc),
          Units.ne_zero (t (Fin.rev r))]
      · ring
  have hchar_uM : unipotentChar (m + 2) ψ uM =
      ψ (∑ k : Fin (m + 1), ((a k.castSucc : F) / (t k : F))) * unipotentChar (m + 1) ψ uM' := by
    rw [unipotentChar_apply, unipotentChar_apply, ← AddChar.map_add_eq_mul]; congr 1
    change (∑ r : Fin (m + 1), ((uM : GL (Fin (m + 2)) F) : Matrix (Fin (m + 2)) (Fin (m + 2)) F)
        ⟨r.val, _⟩ ⟨r.val + 1, _⟩) =
      (∑ k : Fin (m + 1), ((a k.castSucc : F) / (t k : F))) +
        ∑ r : Fin m, ((uM' : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
          ⟨r.val, _⟩ ⟨r.val + 1, _⟩
    simp_rw [hsuper_step, Finset.sum_add_distrib]; congr 1
    · exact Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl
    · rw [Fin.sum_univ_castSucc, show (if hr' : (Fin.last m).val + 1 < m + 1 then
          ((uM' : GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
            (Fin.last m) ⟨_, hr'⟩ else 0) = 0 by simp, add_zero]
      exact Finset.sum_congr rfl fun r _ ↦ by simp; rfl
  have hchar_gt : star (unipotentChar (m + 2) ψ (gtUnitWord (m + 2) y)) =
      ψ (-∑ k : Fin (m + 1), ((t k : F) / (a k.succ : F))) *
        star (unipotentChar (m + 1) ψ (gtUnitWord (m + 1) y')) := by
    rw [unipotentChar_gtUnitWord, unipotentChar_gtUnitWord, star_addChar_eq_inv,
      star_addChar_eq_inv, ← AddChar.map_neg_eq_inv, ← AddChar.map_neg_eq_inv,
      ← AddChar.map_add_eq_mul]; congr 1
    change -(∑ k : Fin (m + 1), ∑ i : Fin (k.val + 1), (y k i : F)) = _
    rw [Fin.sum_univ_castSucc, show (∑ i : Fin ((Fin.last m).val + 1), (y (Fin.last m) i : F)) =
        ∑ k : Fin (m + 1), ((t k : F) / (a k.succ : F)) from Finset.sum_congr rfl fun k _ ↦ by
        change (y ⟨m, Nat.lt_succ_self m⟩ k : F) = _
        rw [congrFun hy_last k, Units.val_div_eq_div_val],
      show (∑ k : Fin m, ∑ i : Fin (k.castSucc.val + 1), (y k.castSucc i : F)) =
        ∑ k : Fin m, ∑ i : Fin (k.val + 1), (y' k i : F) from
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
          congrArg (fun f : Fin (k.val + 1) → Fˣ ↦ (f i : F)) (congrFun hy_cast k),
      neg_add, add_comm]; rfl
  have hphase : ψ (∑ k : Fin (m + 1), ((a k.castSucc : F) / (t k : F))) *
      ψ (-∑ k : Fin (m + 1), ((t k : F) / (a k.succ : F))) = gtRecursionPhase ψ a t := by
    rw [← AddChar.map_add_eq_mul, gtRecursionPhase_def, Finset.sum_sub_distrib, sub_eq_add_neg]
  change (whittakerVector (m + 2) ψ χ : GL _ F → ℂ)
      ((gtUnitWord (m + 2) y : GL _ F) * gAntiDiag a) *
      star (unipotentChar (m + 2) ψ (gtUnitWord (m + 2) y)) = _
  rw [hfacM, (whittakerVector (m + 2) ψ χ).2 b _, whittakerVector_apply_upperUnitriangular,
    hfacM', (whittakerVector (m + 1) ψ (fun i ↦ χ i.castSucc)).2 b' _,
    whittakerVector_apply_upperUnitriangular, hborel, hchar_uM, hchar_gt, gtRecursionKernel_def,
    ← hphase]; ring
/-- Exact Gelfand–Tsetlin recursion for `gtWhittakerFunction`: expresses
`gtWhittakerFunction (m + 2) ψ χ a` as a sum over `t : Fin (m + 1) → Fˣ` of `gtRecursionKernel`
times `gtWhittakerFunction (m + 1)`. -/
theorem gtWhittakerFunction_succ_eq (m : ℕ) {F : Type*} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (χ : Fin (m + 2) → Fˣ →* ℂˣ) (a : Fin (m + 2) → Fˣ) :
    let _ : Fintype Fˣ := Fintype.ofFinite _
    gtWhittakerFunction (m + 2) ψ χ a =
      (((Fintype.card F : ℂ) - 1) / ((Fintype.card F : ℂ) ^ (m + 2) - 1)) *
        ∑ t : Fin (m + 1) → Fˣ,
          gtRecursionKernel ψ (χ (Fin.last (m + 1))) a t *
            gtWhittakerFunction (m + 1) ψ (fun i ↦ χ i.castSucc) t := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  exact gtWhittakerFunction_succ_eq' m ψ χ a
end GTWhittakerRecursion

/-! ### 5. Resolved GT-Diagram Expansion and GT-Fiber Curtis Sum (Section 2.2) -/
section GTDiagramExpansion

/-- Interior triangular Gelfand–Tsetlin diagram parameters
`(y_{j+1, k+1})_{0 ≤ j < n - 1, 0 ≤ k ≤ j}` in `Fˣ`. -/
abbrev GTDiagram (n : ℕ) (F : Type*) [Semiring F] : Type _ :=
  ∀ j : Fin (n - 1), Fin (j.val + 1) → Fˣ

/-- Entry $y_{r, c} \in F^\times$ at extended row $r$ ($0 \le r \le n$) and column $c$
($0 \le c < r$) of a Gelfand–Tsetlin diagram `y` with top boundary $y_{n, c} = a_c$ and bottom
convention $y_{0, c} = 1$. -/
def gtDiagramEntry (n : ℕ) {F : Type*} [Semiring F] (a : Fin n → Fˣ) (y : GTDiagram n F)
    (r c : ℕ) : Fˣ :=
  if _hr0 : r = 0 then 1
  else if hrn : r < n then if hc : c < r then y ⟨r - 1, by omega⟩ ⟨c, by dsimp; omega⟩ else 1
  else if hc : c < n then a ⟨c, hc⟩ else 1
/-- Unfolding identity for `gtDiagramEntry`. -/
theorem gtDiagramEntry_def (n : ℕ) {F : Type*} [Semiring F] (a : Fin n → Fˣ) (y : GTDiagram n F)
    (r c : ℕ) : gtDiagramEntry n a y r c =
      if _hr0 : r = 0 then 1
      else if hrn : r < n then if hc : c < r then y ⟨r - 1, by omega⟩ ⟨c, by dsimp; omega⟩ else 1
      else if hc : c < n then a ⟨c, hc⟩ else 1 := by rfl

/-- Diagonal unit tuple `d : Fin n → Fˣ` assigned to a Gelfand–Tsetlin diagram `y` with top
boundary `a`. -/
def gtTorusDiagTuple (n : ℕ) {F : Type*} [CommRing F] (a : Fin n → Fˣ) (y : GTDiagram n F)
    (j : Fin n) : Fˣ :=
  (-1 : Fˣ) ^ j.val * gtDiagramEntry n a y (j.val + 1) j.val *
    ∏ k : Fin j.val, (gtDiagramEntry n a y (j.val + 1) k.val / gtDiagramEntry n a y j.val k.val)
/-- Unfolding identity for `gtTorusDiagTuple`. -/
theorem gtTorusDiagTuple_def (n : ℕ) {F : Type*} [CommRing F] (a : Fin n → Fˣ)
    (y : GTDiagram n F) (j : Fin n) :
    gtTorusDiagTuple n a y j = (-1 : Fˣ) ^ j.val * gtDiagramEntry n a y (j.val + 1) j.val *
      ∏ k : Fin j.val,
        (gtDiagramEntry n a y (j.val + 1) k.val / gtDiagramEntry n a y j.val k.val) := by rfl

/-- Diagonal torus element $\mathrm{diag}(d_0, \dots, d_{n-1}) \in T_n(F)$ parameterized by a
Gelfand–Tsetlin diagram `y` with boundary `a`. -/
noncomputable def gtTorusDiag (n : ℕ) {F : Type*} [CommRing F] (a : Fin n → Fˣ)
    (y : GTDiagram n F) : diagonalTorus F n := diagonalTorusEquiv F n (gtTorusDiagTuple n a y)
/-- Unfolding identity for `gtTorusDiag`. -/
theorem gtTorusDiag_def (n : ℕ) {F : Type*} [CommRing F] (a : Fin n → Fˣ) (y : GTDiagram n F) :
    gtTorusDiag n a y = diagonalTorusEquiv F n (gtTorusDiagTuple n a y) := by rfl

/-- Sum over all vertical (`+`) and horizontal (`-`) arrows of the Gelfand–Tsetlin diagram `y`
with boundary `a`. -/
def gtDiagramArrowSum (n : ℕ) {F : Type*} [Field F] (a : Fin n → Fˣ) (y : GTDiagram n F) : F :=
  ∑ i : Fin (n - 1), ∑ k : Fin (i.val + 1),
    ((gtDiagramEntry n a y (i.val + 2) k.val : F) / (gtDiagramEntry n a y (i.val + 1) k.val : F) -
      (gtDiagramEntry n a y (i.val + 1) k.val : F) /
        (gtDiagramEntry n a y (i.val + 2) (k.val + 1) : F))
/-- Unfolding identity for `gtDiagramArrowSum`. -/
theorem gtDiagramArrowSum_def (n : ℕ) {F : Type*} [Field F] (a : Fin n → Fˣ) (y : GTDiagram n F) :
    gtDiagramArrowSum n a y = ∑ i : Fin (n - 1), ∑ k : Fin (i.val + 1),
      ((gtDiagramEntry n a y (i.val + 2) k.val : F) /
          (gtDiagramEntry n a y (i.val + 1) k.val : F) -
        (gtDiagramEntry n a y (i.val + 1) k.val : F) /
          (gtDiagramEntry n a y (i.val + 2) (k.val + 1) : F)) := by rfl

private def gtDiagramRowProd (n : ℕ) {F : Type*} [CommRing F] (a : Fin n → Fˣ)
    (y : GTDiagram n F) (r : ℕ) : Fˣ := ∏ k : Fin r, gtDiagramEntry n a y r k.val
private lemma gtTorusDiagTuple_eq_rowProd_div (n : ℕ) {F : Type*} [CommRing F]
    (a : Fin n → Fˣ) (y : GTDiagram n F) (j : Fin n) :
    gtTorusDiagTuple n a y j =
      (-1 : Fˣ) ^ j.val * gtDiagramRowProd n a y (j.val + 1) / gtDiagramRowProd n a y j.val := by
  rw [gtTorusDiagTuple_def, gtDiagramRowProd, gtDiagramRowProd, Finset.prod_div_distrib,
    Fin.prod_univ_castSucc (n := j.val)]
  simp only [Fin.val_castSucc, Fin.val_last, div_eq_mul_inv]; ac_rfl
private lemma gtDiagramEntry_interior {n : ℕ} {F : Type*} [Semiring F]
    (a : Fin n → Fˣ) (y : GTDiagram n F) (j : Fin (n - 1)) (k : Fin (j.val + 1)) :
    gtDiagramEntry n a y (j.val + 1) k.val = y j k := by
  have hlt : j.val + 1 < n := by have := j.isLt; omega
  simp only [gtDiagramEntry_def, Nat.succ_ne_zero, hlt, k.isLt, ↓reduceDIte]; rfl
private lemma gtDiagramEntry_top {n : ℕ} {F : Type*} [Semiring F]
    (a : Fin n → Fˣ) (y : GTDiagram n F) (k : Fin n) : gtDiagramEntry n a y n k.val = a k := by
  have hne : n ≠ 0 := by have := k.isLt; omega
  simp only [gtDiagramEntry_def, hne, lt_irrefl, k.isLt, ↓reduceDIte]
private lemma gtDiagramRowProd_zero {n : ℕ} {F : Type*} [CommRing F]
    (a : Fin n → Fˣ) (y : GTDiagram n F) : gtDiagramRowProd n a y 0 = 1 := by
  simp [gtDiagramRowProd]
private lemma gtDiagramRowProd_interior {n : ℕ} {F : Type*} [CommRing F]
    (a : Fin n → Fˣ) (y : GTDiagram n F) (j : Fin (n - 1)) :
    gtDiagramRowProd n a y (j.val + 1) = ∏ k : Fin (j.val + 1), y j k :=
  Finset.prod_congr rfl fun k _ ↦ gtDiagramEntry_interior a y j k
private lemma gtDiagramRowProd_top {n : ℕ} {F : Type*} [CommRing F]
    (a : Fin n → Fˣ) (y : GTDiagram n F) : gtDiagramRowProd n a y n = ∏ i : Fin n, a i :=
  Finset.prod_congr rfl fun i _ ↦ gtDiagramEntry_top a y i
private def gtDiagramSuccEquiv (m : ℕ) (F : Type*) [Semiring F] :
    (Fin (m + 1) → Fˣ) × GTDiagram (m + 1) F ≃ GTDiagram (m + 2) F where
  toFun p := Fin.lastCases (motive := fun j : Fin (m + 1) ↦ Fin (j.val + 1) → Fˣ) p.1 p.2
  invFun y := (y (Fin.last m), fun j ↦ y j.castSucc)
  left_inv p := by ext <;> simp
  right_inv y := by funext j; exact Fin.lastCases (by simp) (by simp) j
private lemma gtDiagramEntry_succ_le (m : ℕ) {F : Type*} [Semiring F]
    (a : Fin (m + 2) → Fˣ) (t : Fin (m + 1) → Fˣ) (y' : GTDiagram (m + 1) F)
    {r : ℕ} (hr : r ≤ m + 1) (c : ℕ) :
    gtDiagramEntry (m + 2) a (gtDiagramSuccEquiv m F (t, y')) r c =
      gtDiagramEntry (m + 1) t y' r c := by
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp [gtDiagramEntry_def]
  · rcases eq_or_lt_of_le hr with rfl | hrlt
    · simp only [gtDiagramEntry_def, Nat.succ_ne_zero m, Nat.lt_succ_self (m + 1), lt_irrefl,
        ↓reduceDIte]; split_ifs with hc
      · change Fin.lastCases (motive := fun j : Fin (m + 1) ↦ Fin (j.val + 1) → Fˣ) t y'
          (Fin.last m) ⟨c, hc⟩ = t ⟨c, hc⟩; simp
      · rfl
    · have hlt2 : r < m + 2 := by omega
      simp only [gtDiagramEntry_def, hrpos.ne', hrlt, hlt2, ↓reduceDIte]; split_ifs with hc
      · let j' : Fin m := ⟨r - 1, by omega⟩
        change Fin.lastCases (motive := fun j : Fin (m + 1) ↦ Fin (j.val + 1) → Fˣ) t y'
          j'.castSucc ⟨c, by simp [j']; omega⟩ = y' j' ⟨c, by simp [j']; omega⟩
        rw [Fin.lastCases_castSucc]
      · rfl
private lemma gtDiagramRowProd_succ_le (m : ℕ) {F : Type*} [CommRing F]
    (a : Fin (m + 2) → Fˣ) (t : Fin (m + 1) → Fˣ) (y' : GTDiagram (m + 1) F)
    {r : ℕ} (hr : r ≤ m + 1) :
    gtDiagramRowProd (m + 2) a (gtDiagramSuccEquiv m F (t, y')) r =
      gtDiagramRowProd (m + 1) t y' r :=
  Finset.prod_congr rfl fun k _ ↦ gtDiagramEntry_succ_le m a t y' hr k.val

private theorem gtWhittakerFunction_eq_sum_diagrams_aux :
    ∀ (m : ℕ) {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
      (ψ : AddChar F ℂ) (χ : Fin (m + 1) → Fˣ →* ℂˣ) (a : Fin (m + 1) → Fˣ),
      gtWhittakerFunction (m + 1) ψ χ a = ((lowerTriangularGroup (Fin (m + 1)) F).index : ℂ)⁻¹ *
        ∑ y : GTDiagram (m + 1) F,
          ((torusCharOfTuple (m + 1) χ (gtTorusDiag (m + 1) a y) : ℂˣ) : ℂ) *
            ψ (gtDiagramArrowSum (m + 1) a y)
  | 0, F, _, _, _, ψ, χ, a => by
    have hind : (lowerTriangularGroup (Fin 1) F).index = 1 := by
      rw [index_lowerTriangularGroup_eq_prod_geom]; simp
    have huniq : (Finset.univ : Finset (GTDiagram 1 F)) = {fun j ↦ Fin.elim0 j} :=
      Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_univ _, fun _ _ ↦ funext fun j ↦ Fin.elim0 j⟩
    rw [gtWhittakerFunction_finOne, hind, Nat.cast_one, inv_one, one_mul, huniq,
      Finset.sum_singleton, gtTorusDiag_def, torusCharOfTuple_apply, gtDiagramArrowSum_def]
    simp [gtTorusDiagTuple_def, gtDiagramEntry_def]
  | m + 1, F, _, _, _, ψ, χ, a => by
    rw [gtWhittakerFunction_succ_eq' m ψ χ a]
    simp_rw [gtWhittakerFunction_eq_sum_diagrams_aux m ψ (fun i ↦ χ i.castSucc)]
    rw [← Fintype.sum_equiv (gtDiagramSuccEquiv m F) _ _ (fun _ ↦ rfl), Fintype.sum_prod_type,
      index_lowerTriangularGroup_inv_succ, mul_assoc]; congr 1
    simp_rw [← mul_assoc, mul_comm (gtRecursionKernel _ _ a _), mul_assoc]
    rw [← Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y' _ ↦ ?_
    let y := gtDiagramSuccEquiv m F (t, y')
    have htorus : ((torusCharOfTuple (m + 2) χ (gtTorusDiag (m + 2) a y) : ℂˣ) : ℂ) =
        ((χ (Fin.last (m + 1))
          ((-1 : Fˣ) ^ (m + 1) * (∏ i : Fin (m + 2), a i) / (∏ k : Fin (m + 1), t k)) : ℂˣ) : ℂ) *
          ((torusCharOfTuple (m + 1) (fun i ↦ χ i.castSucc)
            (gtTorusDiag (m + 1) t y') : ℂˣ) : ℂ) := by
      rw [gtTorusDiag_def, gtTorusDiag_def, torusCharOfTuple_apply, torusCharOfTuple_apply,
        Units.coe_prod, Units.coe_prod, Fin.prod_univ_castSucc, mul_comm]; congr 1
      · congr 2; rw [gtTorusDiagTuple_eq_rowProd_div, Fin.val_last, gtDiagramRowProd_top,
          gtDiagramRowProd_succ_le m a t y' le_rfl, gtDiagramRowProd_top]
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        congr 2; rw [gtTorusDiagTuple_eq_rowProd_div, gtTorusDiagTuple_eq_rowProd_div,
          Fin.val_castSucc, gtDiagramRowProd_succ_le m a t y' (by omega),
          gtDiagramRowProd_succ_le m a t y' (by omega)]
    have harrow : ψ (gtDiagramArrowSum (m + 2) a y) =
        gtRecursionPhase ψ a t * ψ (gtDiagramArrowSum (m + 1) t y') := by
      rw [gtRecursionPhase_def, ← AddChar.map_add_eq_mul, gtDiagramArrowSum_def,
        gtDiagramArrowSum_def]; congr 1
      change (∑ i : Fin (m + 1), ∑ k : Fin (i.val + 1), _) = _
      rw [Fin.sum_univ_castSucc, add_comm]; congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_; simp only [Fin.val_last]
        rw [show k.val = k.castSucc.val from rfl, gtDiagramEntry_top a y k.castSucc,
          show k.castSucc.val + 1 = k.succ.val from rfl, gtDiagramEntry_top a y k.succ,
          gtDiagramEntry_succ_le m a t y' le_rfl k.castSucc.val,
          show k.castSucc.val = k.val from rfl, gtDiagramEntry_top t y' k]
      · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Fin.val_castSucc]; rw [gtDiagramEntry_succ_le m a t y' (by omega),
          gtDiagramEntry_succ_le m a t y' (by omega), gtDiagramEntry_succ_le m a t y' (by omega)]
    rw [htorus, harrow, gtRecursionKernel_def]; ring

/-- Resolved Gelfand–Tsetlin diagram expansion of `gtWhittakerFunction n ψ χ a` ($n \ge 1$). -/
theorem gtWhittakerFunction_eq_sum_diagrams {n : ℕ} (hn : 1 ≤ n) {F : Type*} [Field F]
    [Fintype F] (ψ : AddChar F ℂ) (χ : Fin n → Fˣ →* ℂˣ) (a : Fin n → Fˣ) :
    let _ : Fintype Fˣ := Fintype.ofFinite _
    gtWhittakerFunction n ψ χ a = ((lowerTriangularGroup (Fin n) F).index : ℂ)⁻¹ *
      ∑ y : GTDiagram n F,
        ((torusCharOfTuple n χ (gtTorusDiag n a y) : ℂˣ) : ℂ) * ψ (gtDiagramArrowSum n a y) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  rcases n with _ | m; · omega
  exact gtWhittakerFunction_eq_sum_diagrams_aux m ψ χ a
/-- Fiber-summed Gelfand–Tsetlin coefficient at $t \in T_n(F)$, summing
$|U_n|^{-1} \psi(\mathrm{gtDiagramArrowSum}\ n\ a\ y)$ over all interior diagrams $y$ mapping to
$t$ under `gtTorusDiag`. -/
noncomputable def gtCurtisCoeff (n : ℕ) {F : Type*} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (a : Fin n → Fˣ) (t : diagonalTorus F n) : ℂ :=
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : DecidableEq (diagonalTorus F n) := Classical.decEq _
  (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ)⁻¹ *
    ∑ y ∈ Finset.univ.filter (fun y : GTDiagram n F ↦ gtTorusDiag n a y = t),
      ψ (gtDiagramArrowSum n a y)
private theorem gtCurtisCoeff_def' (n : ℕ) {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    [DecidableEq (diagonalTorus F n)]
    (ψ : AddChar F ℂ) (a : Fin n → Fˣ) (t : diagonalTorus F n) :
    gtCurtisCoeff n ψ a t = (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ)⁻¹ *
      ∑ y ∈ Finset.univ.filter (fun y : GTDiagram n F ↦ gtTorusDiag n a y = t),
        ψ (gtDiagramArrowSum n a y) := by dsimp only [gtCurtisCoeff]; congr 1; convert rfl
/-- Unfolding identity for `gtCurtisCoeff`. -/
theorem gtCurtisCoeff_def (n : ℕ) {F : Type*} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (a : Fin n → Fˣ) (t : diagonalTorus F n) :
    let _ : Fintype Fˣ := Fintype.ofFinite _
    let _ : DecidableEq (diagonalTorus F n) := Classical.decEq _
    gtCurtisCoeff n ψ a t = (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ)⁻¹ *
      ∑ y ∈ Finset.univ.filter (fun y : GTDiagram n F ↦ gtTorusDiag n a y = t),
        ψ (gtDiagramArrowSum n a y) := by rfl
private theorem gtWhittakerFunction_torusChar_sum' {n : ℕ} (hn : 1 ≤ n) {F : Type*} [Field F]
    [Fintype F] [Fintype (diagonalTorus F n)]
    (ψ : AddChar F ℂ) (χ : Fin n → Fˣ →* ℂˣ) (a : Fin n → Fˣ) :
    ((lowerTriangularGroup (Fin n) F).index : ℂ) /
        (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ) * gtWhittakerFunction n ψ χ a =
      ∑ t : diagonalTorus F n, gtCurtisCoeff n ψ a t * ((torusCharOfTuple n χ t : ℂˣ) : ℂ) := by
  classical
  let _ : Fintype Fˣ := Fintype.ofFinite _
  have hind_ne : ((lowerTriangularGroup (Fin n) F).index : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Subgroup.index_pos.ne'
  have hcancel : ((lowerTriangularGroup (Fin n) F).index : ℂ) /
        (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ) *
        ((lowerTriangularGroup (Fin n) F).index : ℂ)⁻¹ =
      (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ)⁻¹ := by field_simp [hind_ne]
  have hexp := gtWhittakerFunction_eq_sum_diagrams hn ψ χ a
  dsimp only at hexp
  rw [hexp, ← mul_assoc, hcancel]
  simp_rw [gtCurtisCoeff_def', mul_assoc, Finset.sum_mul, ← Finset.mul_sum]; congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (g := gtTorusDiag n a) (fun _ _ ↦ Finset.mem_univ _)]
  exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun y hy ↦ by
    rw [(Finset.mem_filter.mp hy).2, mul_comm]
/-- Torus-character Fourier expansion of the normalized GT-locus Whittaker function ($n \ge 1$) in
terms of `gtCurtisCoeff`. -/
theorem gtWhittakerFunction_torusChar_sum {n : ℕ} (hn : 1 ≤ n) {F : Type*} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (χ : Fin n → Fˣ →* ℂˣ) (a : Fin n → Fˣ) :
    let _ : Fintype (diagonalTorus F n) := Fintype.ofFinite _
    ((lowerTriangularGroup (Fin n) F).index : ℂ) /
        (Nat.card (upperUnitriangularGroup (Fin n) F) : ℂ) * gtWhittakerFunction n ψ χ a =
      ∑ t : diagonalTorus F n, gtCurtisCoeff n ψ a t * ((torusCharOfTuple n χ t : ℂˣ) : ℂ) := by
  let _ : Fintype (diagonalTorus F n) := Fintype.ofFinite _
  exact gtWhittakerFunction_torusChar_sum' hn ψ χ a
/-- In $\mathrm{GL}_2(F)$, the split-torus Curtis homomorphism on the minimal-parabolic Hecke
corner generator at `gAntiDiag a` expands with coefficients `gtCurtisCoeff 2 ψ a`. -/
theorem curtisHomSplitTorus_finTwo_gAntiDiag {F : Type*} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (a : Fin 2 → Fˣ) :
    let _ : Fintype (diagonalTorus F 2) := Fintype.ofFinite _
    curtisHomSplitTorus 2 ψ hψ (heckeCornerBasisGen 2 ψ (gAntiDiag a)) =
      ∑ t : diagonalTorus F 2, MonoidAlgebra.single t (gtCurtisCoeff 2 ψ a t) := by
  let _ : Fintype (diagonalTorus F 2) := Fintype.ofFinite _
  dsimp only
  apply torusAlgChar_jointly_injective 2 fun θ ↦ ?_
  rw [torusAlgChar_curtisHomSplitTorus, curtisTorusCharAlgHom_heckeCornerBasisGen,
    ← (gtWhittakerFunction_finTwo_eq ψ (tupleOfTorusChar 2 θ) a).2,
    gtWhittakerFunction_torusChar_sum' (by decide : 1 ≤ 2), map_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by
    rw [torusAlgChar_single, torusCharOfTuple_tupleOfTorusChar]
/-- In $\mathrm{GL}_2(F)$, the `t`-th torus coefficient of `curtisHomSplitTorus` on the Hecke
corner generator at `gAntiDiag a` equals `gtCurtisCoeff 2 ψ a t`. -/
theorem curtisHomSplitTorus_finTwo_gAntiDiag_coeff {F : Type*} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (a : Fin 2 → Fˣ) (t : diagonalTorus F 2) :
    (curtisHomSplitTorus 2 ψ hψ (heckeCornerBasisGen 2 ψ (gAntiDiag a))).coeff t =
      gtCurtisCoeff 2 ψ a t := by
  classical
  let _ : Fintype (diagonalTorus F 2) := Fintype.ofFinite _
  have hcur := curtisHomSplitTorus_finTwo_gAntiDiag ψ hψ a
  dsimp only at hcur
  rw [hcur, MonoidAlgebra.coeff_sum, Finset.sum_apply',
    Finset.sum_eq_single t (fun s _ hst ↦ by simp [MonoidAlgebra.coeff_single, hst])
      (fun ht ↦ absurd (Finset.mem_univ t) ht)]; simp
private lemma neg_one_units_pow_mul_self {R : Type*} [Ring R] (k : ℕ) :
    (-1 : Rˣ) ^ k * (-1 : Rˣ) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
private lemma prod_gtTorusDiagTuple {n : ℕ} {F : Type*} [CommRing F] (a : Fin n → Fˣ)
    (y : GTDiagram n F) (r : ℕ) (hr : r ≤ n) :
    (∏ j : Fin r, gtTorusDiagTuple n a y ⟨j.val, lt_of_lt_of_le j.isLt hr⟩) =
      (-1 : Fˣ) ^ (r * (r - 1) / 2) * gtDiagramRowProd n a y r := by
  induction r with
  | zero => simp [gtDiagramRowProd_zero]
  | succ r ih =>
    rw [Fin.prod_univ_castSucc, show (∏ j : Fin r,
        gtTorusDiagTuple n a y ⟨j.castSucc.val, lt_of_lt_of_le j.castSucc.isLt hr⟩) =
        ∏ j : Fin r, gtTorusDiagTuple n a y ⟨j.val, lt_of_lt_of_le j.isLt (by omega)⟩ from rfl,
      ih (by omega), gtTorusDiagTuple_eq_rowProd_div, tri_succ_div_two, pow_add]
    simp only [Fin.val_last]
    generalize (-1 : Fˣ) ^ (r * (r - 1) / 2) = s₁; generalize (-1 : Fˣ) ^ r = s₂
    generalize gtDiagramRowProd n a y r = p₀; generalize gtDiagramRowProd n a y (r + 1) = p₁
    calc (s₁ * p₀) * (s₂ * p₁ / p₀) = s₁ * s₂ * p₁ * (p₀ * p₀⁻¹) := by
          simp only [div_eq_mul_inv]; ac_rfl
      _ = s₁ * s₂ * p₁ := by rw [mul_inv_cancel, mul_one]
/-- Determinant of `gtTorusDiag n a y` equals $(-1)^{n(n-1)/2} \prod_i a_i$. -/
theorem det_gtTorusDiag {n : ℕ} {F : Type*} [CommRing F] (a : Fin n → Fˣ) (y : GTDiagram n F) :
    ((gtTorusDiag n a y : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).det =
      (-1 : F) ^ (n * (n - 1) / 2) * ∏ i : Fin n, (a i : F) := by
  have hunit := (prod_gtTorusDiagTuple a y n le_rfl).trans (by rw [gtDiagramRowProd_top])
  rw [gtTorusDiag_def, coe_diagonalTorusEquiv_apply, diagGL_coe, det_diagonal]
  simpa only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
    Units.coe_prod] using congrArg (fun u : Fˣ ↦ (u : F)) hunit
/-- `gtCurtisCoeff` vanishes at every torus element whose determinant differs from
$(-1)^{n(n-1)/2} \prod_i a_i$. -/
theorem gtCurtisCoeff_eq_zero_of_det_ne {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (a : Fin n → Fˣ) (t : diagonalTorus F n)
    (hdet : ((t : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).det ≠
      (-1 : F) ^ (n * (n - 1) / 2) * ∏ i : Fin n, (a i : F)) :
    gtCurtisCoeff n ψ a t = 0 := by
  classical
  let _ : Fintype Fˣ := Fintype.ofFinite _
  have hemp : Finset.univ.filter (fun y : GTDiagram n F ↦ gtTorusDiag n a y = t) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun y _ hy ↦ hdet (by rw [← hy]; exact det_gtTorusDiag a y)
  rw [gtCurtisCoeff_def', hemp, Finset.sum_empty, mul_zero]
private lemma gtTorusDiag_eq_iff_row_prod {n : ℕ} (hn : 1 ≤ n) {F : Type*} [Field F]
    (a : Fin n → Fˣ) (t : diagonalTorus F n)
    (hdet : ((t : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).det =
      (-1 : F) ^ (n * (n - 1) / 2) * ∏ i : Fin n, (a i : F)) (y : GTDiagram n F) :
    gtTorusDiag n a y = t ↔
      ∀ j : Fin (n - 1), (∏ k : Fin (j.val + 1), y j k) = (-1 : Fˣ) ^ ((j.val + 1) * j.val / 2) *
        ∏ r : Fin (j.val + 1),
          (diagonalTorusEquiv F n).symm t ⟨r.val, by have := r.isLt; omega⟩ := by
  let d : Fin n → Fˣ := (diagonalTorusEquiv F n).symm t
  have hdet_units : (∏ j : Fin n, d j) = (-1 : Fˣ) ^ (n * (n - 1) / 2) * ∏ i : Fin n, a i := by
    apply Units.ext
    have hgl := congrArg
      (fun x : diagonalTorus F n ↦ ((x : GL (Fin n) F) : Matrix (Fin n) (Fin n) F))
      ((diagonalTorusEquiv F n).apply_symm_apply t)
    have ht_coe : ((t : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
        diagonal (fun j ↦ (d j : F)) := by
      simpa only [coe_diagonalTorusEquiv_apply, diagGL_coe, d] using hgl.symm
    rw [ht_coe, det_diagonal] at hdet
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      Units.coe_prod] using hdet
  let Q : ∀ r : ℕ, r ≤ n → Fˣ := fun r hr ↦
    (-1 : Fˣ) ^ (r * (r - 1) / 2) * ∏ i : Fin r, d ⟨i.val, lt_of_lt_of_le i.isLt hr⟩
  rw [gtTorusDiag_def, ← (diagonalTorusEquiv F n).eq_symm_apply, funext_iff]
  change (∀ j : Fin n, gtTorusDiagTuple n a y j = d j) ↔
    ∀ j : Fin (n - 1), (∏ k : Fin (j.val + 1), y j k) = Q (j.val + 1) (by have := j.isLt; omega)
  refine ⟨fun hd j ↦ ?_, fun hy j ↦ ?_⟩
  · have htel := prod_gtTorusDiagTuple a y (j.val + 1) (by have := j.isLt; omega)
    simp only [hd, gtDiagramRowProd_interior, Nat.add_sub_cancel] at htel
    have heq := congrArg ((-1 : Fˣ) ^ ((j.val + 1) * j.val / 2) * ·) htel.symm
    rwa [← mul_assoc, neg_one_units_pow_mul_self, one_mul] at heq
  · have hrow : ∀ (r : ℕ) (hr : r ≤ n), gtDiagramRowProd n a y r = Q r hr := fun r hr ↦ by
      rcases r with _ | m
      · simp [gtDiagramRowProd_zero, Q]
      · by_cases hlt : m + 1 < n
        · exact (gtDiagramRowProd_interior a y ⟨m, by omega⟩).trans (hy ⟨m, by omega⟩)
        · have hmn : m + 1 = n := by omega
          subst hmn; dsimp only [Q]; rw [gtDiagramRowProd_top, hdet_units,
            ← mul_assoc, neg_one_units_pow_mul_self, one_mul]
    have hQ_succ : Q (j.val + 1) j.isLt = (-1 : Fˣ) ^ j.val * Q j.val j.isLt.le * d j := by
      dsimp only [Q]; rw [tri_succ_div_two j.val, pow_add, Fin.prod_univ_castSucc]; ac_rfl
    rw [gtTorusDiagTuple_eq_rowProd_div, hrow (j.val + 1) j.isLt, hrow j.val j.isLt.le, hQ_succ]
    generalize Q j.val j.isLt.le = qj
    calc (-1 : Fˣ) ^ j.val * ((-1 : Fˣ) ^ j.val * qj * d j) / qj
        = ((-1 : Fˣ) ^ j.val * (-1 : Fˣ) ^ j.val) * (qj * d j) / qj := by ac_rfl
      _ = d j := by rw [neg_one_units_pow_mul_self, one_mul, mul_div_cancel_left]
private noncomputable def gtFiberEquivFreeParams {n : ℕ} (hn : 1 ≤ n) {F : Type*} [Field F]
    (a : Fin n → Fˣ) (t : diagonalTorus F n)
    (hdet : ((t : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).det =
      (-1 : F) ^ (n * (n - 1) / 2) * ∏ i : Fin n, (a i : F)) :
    {y : GTDiagram n F // gtTorusDiag n a y = t} ≃ (∀ j : Fin (n - 1), Fin j.val → Fˣ) :=
  let targetProd : Fin (n - 1) → Fˣ := fun j ↦ (-1 : Fˣ) ^ ((j.val + 1) * j.val / 2) *
    ∏ r : Fin (j.val + 1), (diagonalTorusEquiv F n).symm t ⟨r.val, by have := r.isLt; omega⟩
  { toFun := fun y j k ↦ y.1 j k.castSucc
    invFun := fun z ↦
      ⟨fun j ↦ Fin.snoc (α := fun _ ↦ Fˣ) (z j) (targetProd j / ∏ k : Fin j.val, z j k),
        (gtTorusDiag_eq_iff_row_prod hn a t hdet _).mpr fun j ↦ by
          rw [Fin.prod_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
          rw [mul_comm, div_mul_cancel]⟩
    left_inv := fun y ↦ Subtype.ext <| funext fun j ↦ by
      have hyj := (gtTorusDiag_eq_iff_row_prod hn a t hdet y.1).mp y.2 j
      funext k; refine Fin.lastCases ?_ (fun _ ↦ by dsimp only; rw [Fin.snoc_castSucc]) k
      dsimp only [targetProd]
      rw [Fin.snoc_last, ← hyj, Fin.prod_univ_castSucc, mul_div_cancel_left]
    right_inv := fun z ↦ funext fun j ↦ funext fun k ↦
      Fin.snoc_castSucc (α := fun _ ↦ Fˣ) _ _ k }
/-- Over a finite field $F$ with $n \ge 1$, every torus element $t \in T_n(F)$ satisfying
$\det(t) = (-1)^{n(n-1)/2} \prod_i a_i$ has a Gelfand–Tsetlin diagram fiber of cardinality
$(|F| - 1)^{(n-1)(n-2)/2}$. -/
theorem natCard_gtTorusDiag_fiber {n : ℕ} (hn : 1 ≤ n) {F : Type*} [Field F] [Fintype F]
    (a : Fin n → Fˣ) (t : diagonalTorus F n)
    (hdet : ((t : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).det =
      (-1 : F) ^ (n * (n - 1) / 2) * ∏ i : Fin n, (a i : F)) :
    Nat.card {y : GTDiagram n F // gtTorusDiag n a y = t} =
      (Fintype.card F - 1) ^ ((n - 1) * (n - 2) / 2) := by
  classical
  rw [Nat.card_congr (gtFiberEquivFreeParams hn a t hdet), Nat.card_eq_fintype_card,
    Fintype.card_pi]; simp_rw [Fintype.card_fun, Fintype.card_units, Fintype.card_fin]
  rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun j ↦ j) (n - 1),
    Finset.sum_range_id]; congr 2
/-- `Finset.filter` formulation of the uniform Gelfand–Tsetlin diagram fiber cardinality
$(|F| - 1)^{(n-1)(n-2)/2}$ when $\det(t) = (-1)^{n(n-1)/2} \prod_i a_i$ ($n \ge 1$). -/
theorem card_filter_gtTorusDiag_eq {n : ℕ} (hn : 1 ≤ n) {F : Type*} [Field F] [Fintype F]
    (a : Fin n → Fˣ) (t : diagonalTorus F n)
    (hdet : ((t : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).det =
      (-1 : F) ^ (n * (n - 1) / 2) * ∏ i : Fin n, (a i : F)) :
    let _ : Fintype Fˣ := Fintype.ofFinite _
    let _ : DecidableEq (diagonalTorus F n) := Classical.decEq _
    (Finset.univ.filter (fun y : GTDiagram n F ↦ gtTorusDiag n a y = t)).card =
      (Fintype.card F - 1) ^ ((n - 1) * (n - 2) / 2) := by
  let _ : Fintype Fˣ := Fintype.ofFinite _
  let _ : DecidableEq (diagonalTorus F n) := Classical.decEq _
  dsimp only
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← natCard_gtTorusDiag_fiber hn a t hdet]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)
end GTDiagramExpansion

/-! ### 6. Concrete Non-Vacuity Witness in $\mathrm{GL}_3(\mathbb{Z}/3\mathbb{Z})$ -/
section Witness
/-- Concrete evaluation in $\mathrm{GL}_3(\mathbb{Z}/3\mathbb{Z})$: for the nontrivial additive
character `zmod3NontrivialAddChar`, trivial Borel character, and identity anti-diagonal parameter,
`gtWhittakerFunction 3` evaluates to $1 / 26$. -/
theorem gtWhittakerFunction_finThree_zmodThree :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    gtWhittakerFunction 3 zmod3NontrivialAddChar 1 1 = 1 / 26 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩; dsimp only; set ψ := zmod3NontrivialAddChar
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have hψ0 : ψ 0 = 1 := AddChar.map_zero_eq_one ψ
  have hψ12 : ψ 1 + ψ 2 = -1 := by
    have hs := AddChar.sum_eq_zero_of_ne_one zmod3NontrivialAddChar_ne_one
    rw [huniv, Finset.sum_insert (by decide : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3))),
      Finset.sum_insert (by decide : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3))),
      Finset.sum_singleton] at hs; linear_combination hs - hψ0
  let u1 : (ZMod 3)ˣ := 1; let u2 : (ZMod 3)ˣ := ⟨2, 2, by decide, by decide⟩
  have hu_dichot : ∀ x : (ZMod 3)ˣ, x = u1 ∨ x = u2 := fun x ↦ by
    have hm : (x : ZMod 3) ∈ ({0, 1, 2} : Finset (ZMod 3)) := huniv ▸ Finset.mem_univ _
    rcases (by simpa using hm : (x : ZMod 3) = 0 ∨ (x : ZMod 3) = 1 ∨ (x : ZMod 3) = 2) with
      h0 | h1 | h2
    · exact False.elim (Units.ne_zero x h0)
    · exact Or.inl (Units.ext h1)
    · exact Or.inr (Units.ext h2)
  have hunits : (Finset.univ : Finset (ZMod 3)ˣ) = {u1, u2} := by ext x; simp [hu_dichot x]
  have hne12 : u1 ≠ u2 := by decide
  have hdiv : ∀ x y : (ZMod 3)ˣ,
      (x : ZMod 3) / (y : ZMod 3) = (x : ZMod 3) * ((y⁻¹ : (ZMod 3)ˣ) : ZMod 3) :=
    fun x y ↦ by rw [div_eq_mul_inv, Units.val_inv_eq_inv_val]
  have hker2 : ∀ t : Fin 2 → (ZMod 3)ˣ,
      gtRecursionKernel ψ 1 (1 : Fin 3 → (ZMod 3)ˣ) t = 1 := fun t ↦ by
    rw [gtRecursionKernel_def, gtRecursionPhase_def]
    simp only [MonoidHom.one_apply, Units.val_one, one_mul, Fin.sum_univ_two, Pi.one_apply]
    have h0 : ∀ x : (ZMod 3)ˣ, (u1 : ZMod 3) / (x : ZMod 3) - (x : ZMod 3) / (u1 : ZMod 3) = 0 :=
      fun x ↦ by rw [hdiv u1 x, hdiv x u1]; rcases hu_dichot x with rfl | rfl <;> decide
    change ψ (((u1 : ZMod 3) / (t 0 : ZMod 3) - (t 0 : ZMod 3) / (u1 : ZMod 3)) +
      ((u1 : ZMod 3) / (t 1 : ZMod 3) - (t 1 : ZMod 3) / (u1 : ZMod 3))) = 1
    rw [h0 (t 0), h0 (t 1), add_zero, hψ0]
  have hinner : ∀ a b : (ZMod 3)ˣ,
      (∑ s : Fin 1 → (ZMod 3)ˣ,
          gtRecursionKernel ψ 1 (Fin.cons a (Fin.cons b Fin.elim0)) s * 1) =
        if a = b then 2 else -1 := fun a b ↦ by
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod 3)ˣ) _
        (fun u : (ZMod 3)ˣ ↦ ψ ((a : ZMod 3) / (u : ZMod 3) - (u : ZMod 3) / (b : ZMod 3)))
        (fun s ↦ by rw [mul_one, gtRecursionKernel_def, gtRecursionPhase_def]; simp),
      hunits, Finset.sum_pair hne12, hdiv a u1, hdiv u1 b, hdiv a u2, hdiv u2 b]
    rcases hu_dichot a with rfl | rfl <;> rcases hu_dichot b with rfl | rfl
    · rw [show (u1 : ZMod 3) * ((u1⁻¹ : (ZMod 3)ˣ) : ZMod 3) - _ = 0 by decide,
        show (u1 : ZMod 3) * ((u2⁻¹ : (ZMod 3)ˣ) : ZMod 3) - _ = 0 by decide, hψ0]; norm_num
    · rw [show (u1 : ZMod 3) * ((u1⁻¹ : (ZMod 3)ˣ) : ZMod 3) - _ = 2 by decide,
        show (u1 : ZMod 3) * ((u2⁻¹ : (ZMod 3)ˣ) : ZMod 3) - _ = 1 by decide,
        add_comm, hψ12]; simp [hne12]
    · rw [show (u2 : ZMod 3) * ((u1⁻¹ : (ZMod 3)ˣ) : ZMod 3) - _ = 1 by decide,
        show (u2 : ZMod 3) * ((u2⁻¹ : (ZMod 3)ˣ) : ZMod 3) - _ = 2 by decide, hψ12]
      simp [hne12.symm]
    · rw [show (u2 : ZMod 3) * ((u1⁻¹ : (ZMod 3)ˣ) : ZMod 3) - _ = 0 by decide,
        show (u2 : ZMod 3) * ((u2⁻¹ : (ZMod 3)ˣ) : ZMod 3) - _ = 0 by decide, hψ0]; norm_num
  have hstep2 : ∀ t : Fin 2 → (ZMod 3)ˣ, gtWhittakerFunction 2 ψ (fun _ ↦ 1) t =
      (((Fintype.card (ZMod 3) : ℂ) - 1) / ((Fintype.card (ZMod 3) : ℂ) ^ 2 - 1)) *
        ∑ s : Fin 1 → (ZMod 3)ˣ, gtRecursionKernel ψ 1 t s * 1 := fun t ↦ by
    rw [gtWhittakerFunction_succ_eq' 0 ψ (fun _ ↦ 1) t]; congr 1
    exact Finset.sum_congr rfl fun s _ ↦ by rw [gtWhittakerFunction_finOne]; simp
  have houter : (∑ t : Fin 2 → (ZMod 3)ˣ, gtRecursionKernel ψ ((1 : Fin 3 → _) (Fin.last 2)) 1 t *
        gtWhittakerFunction 2 ψ (fun i ↦ (1 : Fin 3 → _) i.castSucc) t) =
      (((Fintype.card (ZMod 3) : ℂ) - 1) / ((Fintype.card (ZMod 3) : ℂ) ^ 2 - 1)) *
        ∑ t : Fin 2 → (ZMod 3)ˣ, ∑ s : Fin 1 → (ZMod 3)ˣ, gtRecursionKernel ψ 1 t s * 1 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    change gtRecursionKernel ψ 1 1 t * gtWhittakerFunction 2 ψ (fun _ ↦ 1) t = _
    rw [hker2 t, one_mul, hstep2 t]
  rw [gtWhittakerFunction_succ_eq' 1 ψ 1 1, houter, ZMod.card 3]
  have hsum2 : (∑ t : Fin 2 → (ZMod 3)ˣ, ∑ s : Fin 1 → (ZMod 3)ˣ,
        gtRecursionKernel ψ 1 t s * 1) =
      ∑ p : (ZMod 3)ˣ × (ZMod 3)ˣ, (if p.1 = p.2 then (2 : ℂ) else -1) := by
    refine Fintype.sum_equiv (finTwoArrowEquiv (ZMod 3)ˣ) _ _ fun t ↦ ?_
    conv_lhs => rw [show t = Fin.cons (t 0) (Fin.cons (t 1) Fin.elim0) from
      by ext i; fin_cases i <;> rfl]
    exact hinner (t 0) (t 1)
  rw [hsum2, Fintype.sum_prod_type]; simp_rw [hunits, Finset.sum_pair hne12]
  simp only [↓reduceIte, hne12, hne12.symm]; norm_num
end Witness
end Papers.arxiv_2209_03389
