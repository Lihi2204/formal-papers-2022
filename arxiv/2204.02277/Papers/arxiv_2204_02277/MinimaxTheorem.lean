module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Dimou, "An Introduction to Complex
   Game Theory", arXiv:2204.02277 (v1), https://arxiv.org/abs/2204.02277, DOI:
   https://doi.org/10.48550/arXiv.2204.02277. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_02277.Defs

import PaperLib.Optimization.Conic.Duality
import PaperLib.Optimization.Conic.ProperCone
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2204_02277.GeometricPreliminaries
import Papers.arxiv_2204_02277.SecurityLevels
import Papers.arxiv_2204_02277.StrategyPolytope
import TauCeti.Analysis.Complex.Euclidean.Space

/-!
# Section 5: The Complex Minimax Theorem via Conic Duality (`arXiv:2204.02277v1`)

Formalizes Section 5 of Nick Dimou, *An Introduction to Complex Game Theory*
(`arXiv:2204.02277v1`) under standard Lean axioms via constructive conic duality: Lemma 5.1,
`(P1)`–`(P*)`, `(D1)`–`(D*)`, literal `(P6)` counterexample (`main.tex`
line 605), Slater conic strong duality on zero-imaginary-sum subspaces (`main.tex` lines 706–708),
and Theorem 5.2 (`main.tex` lines 496–708). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2204_02277

open scoped ComplexConjugate Matrix

/-! ### Lemma 5.1: Affine scaling and shift invariance (`main.tex` lines 499–523) -/

/-- Payoff of `onesMatrix m n` on mixed strategies $z \in S^m_\alpha$, $w \in S^n_\beta$ is 1. -/
theorem complexPayoff_onesMatrix {m n : ℕ} {α β : ℝ} {z : Fin m → ℂ} {w : Fin n → ℂ}
    (hz : z ∈ mixedStrategySet m α) (hw : w ∈ mixedStrategySet n β) :
    complexPayoff (onesMatrix m n) z w = 1 := by
  have hAw : onesMatrix m n *ᵥ w = fun _ ↦ 1 := by
    ext i; simp [Matrix.mulVec, dotProduct, (mem_mixedStrategySet_iff.mp hw).2]
  rw [complexPayoff_def, hAw,
    show star z ⬝ᵥ (fun _ ↦ (1 : ℂ)) = star (∑ i, z i) by simp [dotProduct],
    (mem_mixedStrategySet_iff.mp hz).2, star_one, Complex.one_re]

/-- Affine scaling and shift payoff identity on mixed strategies for `k • A + c • E`. -/
theorem complexPayoff_smul_add_onesMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ}
    (k c : ℝ) {z : Fin m → ℂ} {w : Fin n → ℂ} (hz : z ∈ mixedStrategySet m α)
    (hw : w ∈ mixedStrategySet n β) :
    complexPayoff (k • A + (c : ℂ) • onesMatrix m n) z w = k * complexPayoff A z w + c := by
  have hmul : (k • A + (c : ℂ) • onesMatrix m n) *ᵥ w =
      (k : ℂ) • (A *ᵥ w) + (c : ℂ) • (onesMatrix m n *ᵥ w) := by
    ext i; simp [Matrix.mulVec, dotProduct, Complex.real_smul, add_mul, mul_assoc,
      Finset.sum_add_distrib, Finset.mul_sum]
  rw [complexPayoff_def, hmul, dotProduct_add, dotProduct_smul, dotProduct_smul, Complex.add_re]
  simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, ← complexPayoff_def, complexPayoff_onesMatrix hz hw, mul_one]

/-- Lemma 5.1, part 1: Nash equilibria are invariant under `kA + cE` ($k>0$).
-/
theorem isComplexNashEquilibrium_smul_add_onesMatrix_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (α β : ℝ) {k : ℝ} (hk : 0 < k) (c : ℝ)
    (z₀ : Fin m → ℂ) (w₀ : Fin n → ℂ) :
    IsComplexNashEquilibrium A α β z₀ w₀ ↔
      IsComplexNashEquilibrium (k • A + (c : ℂ) • onesMatrix m n) α β z₀ w₀ := by
  rw [isComplexNashEquilibrium_iff, isComplexNashEquilibrium_iff]
  refine and_congr_right fun hz₀ ↦ and_congr_right fun hw₀ ↦
    forall₂_congr fun z hz ↦ forall₂_congr fun w hw ↦ ?_
  rw [complexPayoff_smul_add_onesMatrix A k c hz hw₀,
    complexPayoff_smul_add_onesMatrix A k c hz₀ hw₀,
    complexPayoff_smul_add_onesMatrix A k c hz₀ hw]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by nlinarith, by nlinarith⟩

private lemma finset_inf'_smul_add {ι : Type*} [Fintype ι] [Nonempty ι] {k : ℝ} (hk : 0 < k)
    (c : ℝ) (f : ι → ℝ) : (Finset.univ.inf' Finset.univ_nonempty fun j ↦ k * f j + c) =
      k * Finset.univ.inf' Finset.univ_nonempty f + c := by
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  exact le_antisymm (hj₀ ▸ Finset.inf'_le (fun j ↦ k * f j + c) (Finset.mem_univ j₀))
    (Finset.le_inf' _ _ fun j hj ↦ by nlinarith [Finset.inf'_le f hj])

private lemma finset_sup'_smul_add {ι : Type*} [Fintype ι] [Nonempty ι] {k : ℝ} (hk : 0 < k)
    (c : ℝ) (f : ι → ℝ) : (Finset.univ.sup' Finset.univ_nonempty fun i ↦ k * f i + c) =
      k * Finset.univ.sup' Finset.univ_nonempty f + c := by
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  exact le_antisymm (Finset.sup'_le _ _ fun i hi ↦ by nlinarith [Finset.le_sup' f hi])
    (hi₀ ▸ Finset.le_sup' (fun i ↦ k * f i + c) (Finset.mem_univ i₀))

/-- Lemma 5.1: $\underline{v}_{kA+cE} = k \underline{v}_A + c$ ($k > 0$). -/
theorem mixedLowerValue_smul_add_onesMatrix {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) {k : ℝ} (hk : 0 < k) (c : ℝ) :
    mixedLowerValue (k • A + (c : ℂ) • onesMatrix m n) α β =
      k * mixedLowerValue A α β + c := by
  have : Nonempty (Fin (n ^ 2)) := Fin.pos_iff_nonempty.mp (pow_pos (NeZero.pos n) 2)
  let B : Matrix (Fin m) (Fin n) ℂ := k • A + (c : ℂ) • onesMatrix m n
  obtain ⟨z₁, hz₁, hlow₁⟩ := exists_mem_mixedStrategySet_eq_mixedLowerValue B hα₀ hα₁ hβ₀ hβ₁
  obtain ⟨z₀, hz₀, hlow₀⟩ := exists_mem_mixedStrategySet_eq_mixedLowerValue A hα₀ hα₁ hβ₀ hβ₁
  rw [sInf_complexPayoff_mixedStrategySet_eq_inf'_pureStrategyVec B hβ₀ hβ₁] at hlow₁
  rw [sInf_complexPayoff_mixedStrategySet_eq_inf'_pureStrategyVec A hβ₀ hβ₁] at hlow₀
  have hpay (z : Fin m → ℂ) (hz : z ∈ mixedStrategySet m α) :
      (Finset.univ.inf' Finset.univ_nonempty fun j ↦ complexPayoff B z (pureStrategyVec β j)) =
      k * (Finset.univ.inf' Finset.univ_nonempty fun j ↦
        complexPayoff A z (pureStrategyVec β j)) + c := by
    simp_rw [show ∀ j, complexPayoff B z (pureStrategyVec β j) =
      k * complexPayoff A z (pureStrategyVec β j) + c from fun j ↦
      complexPayoff_smul_add_onesMatrix A k c hz (pureStrategyVec_mem_mixedStrategySet hβ₀ hβ₁ j)]
    exact finset_inf'_smul_add hk c _
  have ha := inf'_pureStrategyVec_le_mixedLowerValue B hα₀ hα₁ hβ₀ hβ₁ hz₀
  have hb := inf'_pureStrategyVec_le_mixedLowerValue A hα₀ hα₁ hβ₀ hβ₁ hz₁
  rw [hpay z₀ hz₀, hlow₀] at ha; rw [hpay z₁ hz₁] at hlow₁; nlinarith

/-- Lemma 5.1: $\overline{v}_{kA+cE} = k \overline{v}_A + c$ ($k > 0$). -/
theorem mixedUpperValue_smul_add_onesMatrix {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) {k : ℝ} (hk : 0 < k) (c : ℝ) :
    mixedUpperValue (k • A + (c : ℂ) • onesMatrix m n) α β =
      k * mixedUpperValue A α β + c := by
  have hneg (B : Matrix (Fin m) (Fin n) ℂ) :
      mixedUpperValue B α β = -mixedLowerValue (-Bᴴ) β α := by
    rw [mixedUpperValue_eq_neg_maximinValue_neg B hα₀ hα₁ hβ₀ hβ₁, mixedLowerValue_def,
      show (fun z w ↦ -complexPayoff B z w) = fun z w ↦ complexPayoff (-Bᴴ) w z by
        ext z w; rw [complexPayoff_eq_realInner_conjTranspose, complexPayoff_eq_realInner,
          Matrix.neg_mulVec, realInner_neg_right, realInner_comm w (Bᴴ *ᵥ z)]]
  have hconj : -(k • A + (c : ℂ) • onesMatrix m n)ᴴ =
      k • (-Aᴴ) + ((-c : ℝ) : ℂ) • onesMatrix n m := by ext j i; simp [Complex.real_smul]; ring
  rw [hneg _, hconj, mixedLowerValue_smul_add_onesMatrix (-Aᴴ) hβ₀ hβ₁ hα₀ hα₁ hk (-c), hneg A]
  ring

/-- Lemma 5.1, part 2: $v_{kA + cE} = k v_A + c$ for $k > 0$. -/
theorem gameValue_smul_add_onesMatrix {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) {k : ℝ} (hk : 0 < k) (c : ℝ) :
    gameValue (k • A + (c : ℂ) • onesMatrix m n) α β = k * gameValue A α β + c :=
  gameValue_def _ _ _ ▸ gameValue_def A α β ▸
    mixedLowerValue_smul_add_onesMatrix A hα₀ hα₁ hβ₀ hβ₁ hk c

/-- Pure lower security level under affine scaling and shift: $\underline{h}_{kA+cE}$. -/
theorem pureLowerValue_smul_add_onesMatrix {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) {k : ℝ} (hk : 0 < k) (c : ℝ) :
    pureLowerValue (k • A + (c : ℂ) • onesMatrix m n) α β = k * pureLowerValue A α β + c := by
  have : Nonempty (Fin (m ^ 2)) := Fin.pos_iff_nonempty.mp (pow_pos (NeZero.pos m) 2)
  have : Nonempty (Fin (n ^ 2)) := Fin.pos_iff_nonempty.mp (pow_pos (NeZero.pos n) 2)
  rw [pureLowerValue_def, pureLowerValue_def]
  simp_rw [show ∀ i j, complexPayoff (k • A + (c : ℂ) • onesMatrix m n) (pureStrategyVec α i)
    (pureStrategyVec β j) = k * complexPayoff A (pureStrategyVec α i) (pureStrategyVec β j) + c
    from fun i j ↦ complexPayoff_smul_add_onesMatrix A k c
      (pureStrategyVec_mem_mixedStrategySet hα₀ hα₁ i)
      (pureStrategyVec_mem_mixedStrategySet hβ₀ hβ₁ j), finset_inf'_smul_add hk c]
  exact finset_sup'_smul_add hk c _

/-! ### Strategy cones, scaling, and `(P1)`–`(P*)`, `(D1)`–`(D*)` equivalences -/

/-- Evaluation of `realInner (onesVec m) z` as $\sum_i \mathrm{Re}(z_i)$. -/
theorem realInner_onesVec_eq_sum_re {m : ℕ} (z : Fin m → ℂ) :
    realInner (onesVec m) z = ∑ i, (z i).re := by simp [realInner_apply]

/-- Characterization of `mixedStrategySet` via `strategyCone` and $\mathrm{Re}(e^* z) = 1$. -/
theorem mem_mixedStrategySet_iff_mem_strategyCone_and_realInner {m : ℕ} {α : ℝ} {z : Fin m → ℂ} :
    z ∈ mixedStrategySet m α ↔ z ∈ strategyCone m α ∧ realInner (onesVec m) z = 1 := by
  rw [mem_mixedStrategySet_iff, mem_strategyCone_iff, realInner_onesVec_eq_sum_re,
    Complex.ext_iff]
  simp only [Complex.re_sum, Complex.im_sum, Complex.one_re, Complex.one_im]; tauto

/-- Set identity $S^m_\alpha = \{z \in \hat{\mathcal{S}} \mid \mathrm{Re}(e^* z) = 1\}$. -/
theorem mixedStrategySet_eq_realInner_onesVec (m : ℕ) (α : ℝ) :
    mixedStrategySet m α = {z | z ∈ strategyCone m α ∧ realInner (onesVec m) z = 1} :=
  Set.ext fun _ ↦ mem_mixedStrategySet_iff_mem_strategyCone_and_realInner

/-- Zero belongs to `strategyCone m α` whenever `0 ≤ α`. -/
theorem zero_mem_strategyCone (m : ℕ) {α : ℝ} (hα₀ : 0 ≤ α) :
    (0 : Fin m → ℂ) ∈ strategyCone m α :=
  mem_strategyCone_iff.mpr ⟨fun _ ↦ by simpa using hα₀, by simp⟩

/-- `strategyCone m α` is closed under addition for `0 < α < π / 2`. -/
theorem add_mem_strategyCone {m : ℕ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    {z₁ z₂ : Fin m → ℂ} (hz₁ : z₁ ∈ strategyCone m α) (hz₂ : z₂ ∈ strategyCone m α) :
    z₁ + z₂ ∈ strategyCone m α := by
  rw [mem_strategyCone_iff] at hz₁ hz₂ ⊢
  exact ⟨fun i ↦ abs_arg_add_le hα₀ hα₁ (hz₁.1 i) (hz₂.1 i),
    by simp [Finset.sum_add_distrib, hz₁.2, hz₂.2]⟩

/-- `strategyCone m α` is closed under nonnegative real scaling for `0 ≤ α`. -/
theorem smul_mem_strategyCone {m : ℕ} {α : ℝ} (hα₀ : 0 ≤ α) {r : ℝ} (hr : 0 ≤ r)
    {z : Fin m → ℂ} (hz : z ∈ strategyCone m α) : r • z ∈ strategyCone m α := by
  rw [mem_strategyCone_iff] at hz ⊢
  exact ⟨fun i ↦ abs_arg_smul_le hα₀ hr (hz.1 i),
    by simp [Complex.real_smul, ← Finset.mul_sum, hz.2]⟩

/-- Every nonzero `z ∈ strategyCone m α` (`α < π / 2`) has `0 < realInner (onesVec m) z`. -/
theorem realInner_onesVec_pos_of_mem_strategyCone {m : ℕ} {α : ℝ} (hα₁ : α < Real.pi / 2)
    {z : Fin m → ℂ} (hz : z ∈ strategyCone m α) (hz0 : z ≠ 0) : 0 < realInner (onesVec m) z := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz0; rw [realInner_onesVec_eq_sum_re]
  exact Finset.sum_pos' (fun j _ ↦ re_nonneg_of_abs_arg_le hα₁ ((mem_strategyCone_iff.mp hz).1 j))
    ⟨i, Finset.mem_univ i,
      re_pos_of_ne_zero_of_abs_arg_le hα₁ hi ((mem_strategyCone_iff.mp hz).1 i)⟩

/-- Normalizing a nonzero `z ∈ strategyCone m α` yields a vector in `mixedStrategySet m α`. -/
theorem inv_realInner_smul_mem_mixedStrategySet {m : ℕ} {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α < Real.pi / 2) {z : Fin m → ℂ} (hz : z ∈ strategyCone m α) (hz0 : z ≠ 0) :
    (realInner (onesVec m) z)⁻¹ • z ∈ mixedStrategySet m α := by
  have hr := realInner_onesVec_pos_of_mem_strategyCone hα₁ hz hz0
  exact mem_mixedStrategySet_iff_mem_strategyCone_and_realInner.mpr
    ⟨smul_mem_strategyCone hα₀ (inv_nonneg.mpr hr.le) hz,
      by rw [realInner_smul_right, inv_mul_cancel₀ hr.ne']⟩

/-- Equivalence `(P1) ↔ (P2)` (`main.tex` lines 537–557). -/
theorem mem_dualCone_mixedStrategySet_sub_smul_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (β ξ : ℝ) (z : Fin m → ℂ) : (Aᴴ *ᵥ z - ξ • onesVec n) ∈ dualCone (mixedStrategySet n β) ↔
      ∀ w ∈ mixedStrategySet n β, ξ * realInner (onesVec n) w ≤ realInner (Aᴴ *ᵥ z) w :=
  mem_dualCone_iff.trans (forall₂_congr fun w _ ↦ by
    rw [realInner_sub_right, realInner_smul_right, realInner_comm w (Aᴴ *ᵥ z),
      realInner_comm w (onesVec n), sub_nonneg])

/-- Equivalence `(P2) ↔ (P3)` (`main.tex` lines 548–570). -/
theorem forall_mixedStrategySet_le_realInner_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (β ξ : ℝ) (z : Fin m → ℂ) :
    (∀ w ∈ mixedStrategySet n β, ξ * realInner (onesVec n) w ≤ realInner (Aᴴ *ᵥ z) w) ↔
      ∀ w ∈ mixedStrategySet n β, ξ ≤ complexPayoff A z w :=
  forall₂_congr fun _ hw ↦ by
    rw [(mem_mixedStrategySet_iff_mem_strategyCone_and_realInner.mp hw).2, mul_one,
      complexPayoff_eq_realInner_conjTranspose]

private lemma inv_smul_mem_strategyCone_iff {m : ℕ} {α t : ℝ} (hα₀ : 0 ≤ α) (ht : 0 < t)
    (z : Fin m → ℂ) : z ∈ mixedStrategySet m α ↔
      t⁻¹ • z ∈ strategyCone m α ∧ realInner (onesVec m) (t⁻¹ • z) = t⁻¹ := by
  rw [mem_mixedStrategySet_iff_mem_strategyCone_and_realInner]
  refine ⟨fun ⟨hz, h1⟩ ↦ ⟨smul_mem_strategyCone hα₀ (inv_nonneg.mpr ht.le) hz,
      by rw [realInner_smul_right, h1, mul_one]⟩, fun ⟨hz', h1⟩ ↦ ?_⟩
  have hsmul : z = t • (t⁻¹ • z) := (smul_inv_smul₀ ht.ne' z).symm
  exact ⟨hsmul ▸ smul_mem_strategyCone hα₀ ht.le hz',
    by rw [hsmul, realInner_smul_right, h1, mul_inv_cancel₀ ht.ne']⟩

/-- Equivalence `(P3) ↔ (P4)` (`main.tex` lines 561–586) for `ξ > 0`. -/
theorem primal_P3_iff_P4 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) {α β ξ : ℝ} (hα₀ : 0 ≤ α)
    (hξ : 0 < ξ) (z : Fin m → ℂ) :
    (z ∈ mixedStrategySet m α ∧ ∀ w ∈ mixedStrategySet n β, ξ ≤ complexPayoff A z w) ↔
      (ξ⁻¹ • z ∈ strategyCone m α ∧ realInner (onesVec m) (ξ⁻¹ • z) = ξ⁻¹ ∧
        ∀ w ∈ mixedStrategySet n β, 1 ≤ complexPayoff A (ξ⁻¹ • z) w) := by
  rw [inv_smul_mem_strategyCone_iff hα₀ hξ z, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun w _ ↦ ?_
  rw [complexPayoff_eq_realInner, complexPayoff_eq_realInner, realInner_smul_left,
    ← div_eq_inv_mul, one_le_div hξ]

/-- Equivalence `(P5) ↔ (P*)` (`main.tex` lines 589–694). -/
theorem isPrimalConicFeasible_iff_forall_mixedStrategySet {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < Real.pi / 2)
    (z' : Fin m → ℂ) :
    IsPrimalConicFeasible A α β z' ↔
      z' ∈ strategyCone m α ∧ ∀ w ∈ mixedStrategySet n β, 1 ≤ complexPayoff A z' w := by
  rw [isPrimalConicFeasible_iff, and_congr_right_iff]; intro _; rw [mem_dualCone_iff]
  refine ⟨fun h w hw ↦ ?_, fun h w hw ↦ ?_⟩
  · obtain ⟨hwc, hw1⟩ := mem_mixedStrategySet_iff_mem_strategyCone_and_realInner.mp hw
    have h0 := h w hwc
    rwa [realInner_sub_right, realInner_comm w (Aᴴ *ᵥ z'),
      ← complexPayoff_eq_realInner_conjTranspose, realInner_comm w (onesVec n), hw1,
      sub_nonneg] at h0
  · rcases eq_or_ne w 0 with rfl | hw0
    · simp
    · have hr := realInner_onesVec_pos_of_mem_strategyCone hβ₁ hw hw0
      have h1 := h _ (inv_realInner_smul_mem_mixedStrategySet hβ₀ hβ₁ hw hw0)
      rw [complexPayoff_eq_realInner_conjTranspose, realInner_smul_right,
        ← complexPayoff_eq_realInner_conjTranspose, ← div_eq_inv_mul, one_le_div hr] at h1
      rwa [realInner_sub_right, realInner_comm w (Aᴴ *ᵥ z'),
        ← complexPayoff_eq_realInner_conjTranspose, realInner_comm w (onesVec n), sub_nonneg]

/-- Equivalence `(P5) ↔ (P4)` (`main.tex` lines 576–597) when `[NeZero n]`. -/
theorem primal_P5_iff_exists_P4 {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℂ)
    {α β : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < Real.pi / 2) (hβ₀ : 0 ≤ β) (z' : Fin m → ℂ) :
    (z' ∈ strategyCone m α ∧ ∀ w ∈ mixedStrategySet n β, 1 ≤ complexPayoff A z' w) ↔
      ∃ ξ > 0, ∃ z ∈ mixedStrategySet m α,
        z' = ξ⁻¹ • z ∧ ∀ w ∈ mixedStrategySet n β, ξ ≤ complexPayoff A z w := by
  refine ⟨?_, fun ⟨ξ, hξ, z, hz, hzx, hpay⟩ ↦ ?_⟩
  · rintro ⟨hz', hpay⟩
    have hz'0 : z' ≠ 0 := by
      rintro rfl; obtain ⟨w₀, hw₀⟩ := nonempty_mixedStrategySet n hβ₀
      have h1 := hpay w₀ hw₀; simp [complexPayoff_def] at h1; linarith
    have hr := realInner_onesVec_pos_of_mem_strategyCone hα₁ hz' hz'0
    refine ⟨(realInner (onesVec m) z')⁻¹, inv_pos.mpr hr, (realInner (onesVec m) z')⁻¹ • z',
      inv_realInner_smul_mem_mixedStrategySet hα₀ hα₁ hz' hz'0,
      by rw [inv_inv, smul_inv_smul₀ hr.ne'], fun w hw ↦ ?_⟩
    rw [complexPayoff_eq_realInner, realInner_smul_left, ← complexPayoff_eq_realInner]
    nlinarith [hpay w hw, inv_nonneg.mpr hr.le]
  · subst hzx; have h4 := (primal_P3_iff_P4 A hα₀ hξ z).mp ⟨hz, hpay⟩; exact ⟨h4.1, h4.2.2⟩

/-- Counterexample for literal unhomogenized `(P6)` (`main.tex` line 605): `0 ∈ strategyCone`. -/
theorem not_exists_literal_P6_feasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    {α β : ℝ} (hβ₀ : 0 ≤ β) :
    ¬ ∃ z' ∈ strategyCone m α, ∀ w ∈ strategyCone n β, 1 ≤ complexPayoff A z' w := by
  rintro ⟨z', _, h⟩
  have h1 := h 0 (zero_mem_strategyCone n hβ₀); simp [complexPayoff_def] at h1; linarith

/-- Equivalence `(D1) ↔ (D2)` (`main.tex` lines 615–635). -/
theorem mem_dualCone_mixedStrategySet_neg_add_smul_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (α ζ : ℝ) (w : Fin n → ℂ) :
    (-(A *ᵥ w) + ζ • onesVec m) ∈ dualCone (mixedStrategySet m α) ↔
      ∀ z ∈ mixedStrategySet m α, complexPayoff A z w ≤ ζ * realInner (onesVec m) z :=
  mem_dualCone_iff.trans (forall₂_congr fun z _ ↦ by
    rw [realInner_add_right, realInner_neg_right, realInner_smul_right,
      ← complexPayoff_eq_realInner, realInner_comm z (onesVec m)]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)

/-- Equivalence `(D2) ↔ (D3)` (`main.tex` lines 626–647). -/
theorem forall_mixedStrategySet_complexPayoff_le_mul_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (α ζ : ℝ) (w : Fin n → ℂ) :
    (∀ z ∈ mixedStrategySet m α, complexPayoff A z w ≤ ζ * realInner (onesVec m) z) ↔
      ∀ z ∈ mixedStrategySet m α, complexPayoff A z w ≤ ζ :=
  forall₂_congr fun _ hz ↦ by
    rw [(mem_mixedStrategySet_iff_mem_strategyCone_and_realInner.mp hz).2, mul_one]

/-- Equivalence `(D3) ↔ (D4)` (`main.tex` lines 638–661) for `ζ > 0`. -/
theorem dual_D3_iff_D4 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) {α β ζ : ℝ} (hβ₀ : 0 ≤ β)
    (hζ : 0 < ζ) (w : Fin n → ℂ) :
    (w ∈ mixedStrategySet n β ∧ ∀ z ∈ mixedStrategySet m α, complexPayoff A z w ≤ ζ) ↔
      (ζ⁻¹ • w ∈ strategyCone n β ∧ realInner (onesVec n) (ζ⁻¹ • w) = ζ⁻¹ ∧
        ∀ z ∈ mixedStrategySet m α, complexPayoff A z (ζ⁻¹ • w) ≤ 1) := by
  rw [inv_smul_mem_strategyCone_iff hβ₀ hζ w, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
  rw [complexPayoff_eq_realInner_conjTranspose, complexPayoff_eq_realInner_conjTranspose,
    realInner_smul_right, ← div_eq_inv_mul, div_le_one hζ]

/-- Equivalence `(D5) ↔ (D4)` (`main.tex` lines 651–672) for nonzero `w'`. -/
theorem dual_D5_iff_exists_D4 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < Real.pi / 2) {w' : Fin n → ℂ} (hw'0 : w' ≠ 0) :
    (w' ∈ strategyCone n β ∧ ∀ z ∈ mixedStrategySet m α, complexPayoff A z w' ≤ 1) ↔
      ∃ ζ > 0, ∃ w ∈ mixedStrategySet n β,
        w' = ζ⁻¹ • w ∧ ∀ z ∈ mixedStrategySet m α, complexPayoff A z w ≤ ζ := by
  refine ⟨?_, fun ⟨ζ, hζ, w, hw, hwζ, hpay⟩ ↦ ?_⟩
  · rintro ⟨hw', hpay⟩
    have hr := realInner_onesVec_pos_of_mem_strategyCone hβ₁ hw' hw'0
    refine ⟨(realInner (onesVec n) w')⁻¹, inv_pos.mpr hr, (realInner (onesVec n) w')⁻¹ • w',
      inv_realInner_smul_mem_mixedStrategySet hβ₀ hβ₁ hw' hw'0,
      by rw [inv_inv, smul_inv_smul₀ hr.ne'], fun z hz ↦ ?_⟩
    rw [complexPayoff_eq_realInner_conjTranspose, realInner_smul_right,
      ← complexPayoff_eq_realInner_conjTranspose]
    nlinarith [hpay z hz, inv_nonneg.mpr hr.le]
  · subst hwζ; have h4 := (dual_D3_iff_D4 A hβ₀ hζ w).mp ⟨hw, hpay⟩; exact ⟨h4.1, h4.2.2⟩

/-- Equivalence `(D5) ↔ (D*)` (`main.tex` lines 664–704). -/
theorem isDualConicFeasible_iff_forall_mixedStrategySet {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < Real.pi / 2)
    (w' : Fin n → ℂ) :
    IsDualConicFeasible A α β w' ↔
      w' ∈ strategyCone n β ∧ ∀ z ∈ mixedStrategySet m α, complexPayoff A z w' ≤ 1 := by
  rw [isDualConicFeasible_iff, and_congr_right_iff]; intro _; rw [mem_dualCone_iff]
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · obtain ⟨hzc, hz1⟩ := mem_mixedStrategySet_iff_mem_strategyCone_and_realInner.mp hz
    have h0 := h z hzc
    rw [realInner_add_right, realInner_neg_right, ← complexPayoff_eq_realInner,
      realInner_comm z (onesVec m), hz1] at h0; linarith
  · rcases eq_or_ne z 0 with rfl | hz0
    · simp
    · have hr := realInner_onesVec_pos_of_mem_strategyCone hα₁ hz hz0
      have h1 := h _ (inv_realInner_smul_mem_mixedStrategySet hα₀ hα₁ hz hz0)
      rw [complexPayoff_eq_realInner, realInner_smul_left, ← complexPayoff_eq_realInner,
        ← div_eq_inv_mul, div_le_one hr] at h1
      rw [realInner_add_right, realInner_neg_right, ← complexPayoff_eq_realInner,
        realInner_comm z (onesVec m)]; linarith

/-- Feasible `z'` of `(P*)` satisfies `(mixedLowerValue A α β)⁻¹ ≤ realInner (onesVec m) z'`. -/
theorem inv_mixedLowerValue_le_realInner_of_isPrimalConicFeasible {m n : ℕ} [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) (hpos : 0 < mixedLowerValue A α β)
    {z' : Fin m → ℂ} (hz' : IsPrimalConicFeasible A α β z') :
    (mixedLowerValue A α β)⁻¹ ≤ realInner (onesVec m) z' := by
  obtain ⟨hz'_cone, hpay⟩ :=
    (isPrimalConicFeasible_iff_forall_mixedStrategySet A hβ₀.le hβ₁ z').mp hz'
  have hz'0 : z' ≠ 0 := by
    rintro rfl; obtain ⟨w₀, hw₀⟩ := nonempty_mixedStrategySet n hβ₀.le
    have h1 := hpay w₀ hw₀; simp [complexPayoff_def] at h1; linarith
  have hr := realInner_onesVec_pos_of_mem_strategyCone hα₁ hz'_cone hz'0
  refine (inv_le_comm₀ hr hpos).mp ((Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_).trans
    (inf'_pureStrategyVec_le_mixedLowerValue A hα₀ hα₁ hβ₀ hβ₁
      (inv_realInner_smul_mem_mixedStrategySet hα₀.le hα₁ hz'_cone hz'0)))
  have h1 := hpay _ (pureStrategyVec_mem_mixedStrategySet hβ₀ hβ₁ j)
  rw [complexPayoff_eq_realInner, realInner_smul_left, ← complexPayoff_eq_realInner]
  nlinarith [inv_nonneg.mpr hr.le]

/-- Existence of a `(P*)`-optimal `z'` with `realInner (onesVec m) z' = (mixedLowerValue)⁻¹`. -/
theorem exists_isPrimalConicOptimal_of_mixedLowerValue_pos {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) (hpos : 0 < mixedLowerValue A α β) :
    ∃ z', IsPrimalConicOptimal A α β z' ∧
      realInner (onesVec m) z' = (mixedLowerValue A α β)⁻¹ := by
  obtain ⟨z₀, hz₀_mem, hinf⟩ := exists_mem_mixedStrategySet_eq_mixedLowerValue A hα₀ hα₁ hβ₀ hβ₁
  let z' : Fin m → ℂ := (mixedLowerValue A α β)⁻¹ • z₀
  have hz'_val : realInner (onesVec m) z' = (mixedLowerValue A α β)⁻¹ := by
    rw [realInner_smul_right,
      (mem_mixedStrategySet_iff_mem_strategyCone_and_realInner.mp hz₀_mem).2, mul_one]
  refine ⟨z', isPrimalConicOptimal_iff.mpr ⟨?_, fun z'' hz'' ↦ hz'_val.symm ▸
    inv_mixedLowerValue_le_realInner_of_isPrimalConicFeasible A hα₀ hα₁ hβ₀ hβ₁ hpos hz''⟩,
    hz'_val⟩
  rw [isPrimalConicFeasible_iff_forall_mixedStrategySet A hβ₀.le hβ₁]
  refine ⟨smul_mem_strategyCone hα₀.le (inv_nonneg.mpr hpos.le)
    (mem_mixedStrategySet_iff_mem_strategyCone_and_realInner.mp hz₀_mem).1, fun w hw ↦ ?_⟩
  rw [complexPayoff_eq_realInner, realInner_smul_left, ← complexPayoff_eq_realInner,
    ← div_eq_inv_mul, one_le_div hpos]
  exact hinf ▸ csInf_le ((isCompact_mixedStrategySet n hβ₀ hβ₁).image
    (continuous_complexPayoff_right A z₀)).bddBelow ⟨w, hw, rfl⟩

/-- Optimal `z'` of `(P*)` has value `(mixedLowerValue A α β)⁻¹` when `0 < mixedLowerValue`. -/
theorem realInner_onesVec_eq_inv_mixedLowerValue_of_isPrimalConicOptimal {m n : ℕ}
    [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < Real.pi / 2) (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2)
    (hpos : 0 < mixedLowerValue A α β) {z' : Fin m → ℂ} (hz' : IsPrimalConicOptimal A α β z') :
    realInner (onesVec m) z' = (mixedLowerValue A α β)⁻¹ := by
  obtain ⟨z₀, hz₀_opt, hz₀_val⟩ :=
    exists_isPrimalConicOptimal_of_mixedLowerValue_pos A hα₀ hα₁ hβ₀ hβ₁ hpos
  obtain ⟨hz'_feas, hz'_min⟩ := isPrimalConicOptimal_iff.mp hz'
  exact le_antisymm (hz₀_val ▸ hz'_min z₀ (isPrimalConicOptimal_iff.mp hz₀_opt).1)
    (inv_mixedLowerValue_le_realInner_of_isPrimalConicFeasible A hα₀ hα₁ hβ₀ hβ₁ hpos hz'_feas)

/-- Feasible `w'` of `(D*)` satisfies `realInner (onesVec n) w' ≤ (mixedUpperValue A α β)⁻¹`. -/
theorem realInner_le_inv_mixedUpperValue_of_isDualConicFeasible {m n : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) (hpos : 0 < mixedUpperValue A α β)
    {w' : Fin n → ℂ} (hw' : IsDualConicFeasible A α β w') :
    realInner (onesVec n) w' ≤ (mixedUpperValue A α β)⁻¹ := by
  obtain ⟨hw'_cone, hpay⟩ :=
    (isDualConicFeasible_iff_forall_mixedStrategySet A hα₀.le hα₁ w').mp hw'
  rcases eq_or_ne w' 0 with rfl | hw'0
  · simp [hpos.le]
  · have hr := realInner_onesVec_pos_of_mem_strategyCone hβ₁ hw'_cone hw'0
    refine (le_inv_comm₀ hpos hr).mp ((mixedUpperValue_le_sup'_pureStrategyVec A hα₀ hα₁ hβ₀ hβ₁
      (inv_realInner_smul_mem_mixedStrategySet hβ₀.le hβ₁ hw'_cone hw'0)).trans
      (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_))
    have h1 := hpay _ (pureStrategyVec_mem_mixedStrategySet hα₀ hα₁ i)
    rw [complexPayoff_eq_realInner_conjTranspose, realInner_smul_right,
      ← complexPayoff_eq_realInner_conjTranspose]
    nlinarith [inv_nonneg.mpr hr.le]

/-- Existence of a `(D*)`-optimal `w'` with `realInner (onesVec n) w' = (mixedUpperValue)⁻¹`. -/
theorem exists_isDualConicOptimal_of_mixedUpperValue_pos {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) (hpos : 0 < mixedUpperValue A α β) :
    ∃ w', IsDualConicOptimal A α β w' ∧ realInner (onesVec n) w' = (mixedUpperValue A α β)⁻¹ := by
  obtain ⟨w₀, hw₀_mem, hsup⟩ := exists_mem_mixedStrategySet_eq_mixedUpperValue A hα₀ hα₁ hβ₀ hβ₁
  let w' : Fin n → ℂ := (mixedUpperValue A α β)⁻¹ • w₀
  have hw'_val : realInner (onesVec n) w' = (mixedUpperValue A α β)⁻¹ := by
    rw [realInner_smul_right,
      (mem_mixedStrategySet_iff_mem_strategyCone_and_realInner.mp hw₀_mem).2, mul_one]
  refine ⟨w', isDualConicOptimal_iff.mpr ⟨?_, fun w'' hw'' ↦ hw'_val ▸
    realInner_le_inv_mixedUpperValue_of_isDualConicFeasible A hα₀ hα₁ hβ₀ hβ₁ hpos hw''⟩,
    hw'_val⟩
  rw [isDualConicFeasible_iff_forall_mixedStrategySet A hα₀.le hα₁]
  refine ⟨smul_mem_strategyCone hβ₀.le (inv_nonneg.mpr hpos.le)
    (mem_mixedStrategySet_iff_mem_strategyCone_and_realInner.mp hw₀_mem).1, fun z hz ↦ ?_⟩
  rw [complexPayoff_eq_realInner_conjTranspose, realInner_smul_right,
    ← complexPayoff_eq_realInner_conjTranspose, ← div_eq_inv_mul, div_le_iff₀ hpos, one_mul]
  exact hsup ▸ le_csSup ((isCompact_mixedStrategySet m hα₀ hα₁).image
    (continuous_complexPayoff_left A w₀)).bddAbove ⟨z, hz, rfl⟩

/-- Optimal `w'` of `(D*)` has value `(mixedUpperValue A α β)⁻¹` when `0 < mixedUpperValue`. -/
theorem realInner_onesVec_eq_inv_mixedUpperValue_of_isDualConicOptimal {m n : ℕ}
    [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < Real.pi / 2) (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2)
    (hpos : 0 < mixedUpperValue A α β) {w' : Fin n → ℂ} (hw' : IsDualConicOptimal A α β w') :
    realInner (onesVec n) w' = (mixedUpperValue A α β)⁻¹ := by
  obtain ⟨w₀, hw₀_opt, hw₀_val⟩ :=
    exists_isDualConicOptimal_of_mixedUpperValue_pos A hα₀ hα₁ hβ₀ hβ₁ hpos
  obtain ⟨hw'_feas, hw'_max⟩ := isDualConicOptimal_iff.mp hw'
  exact le_antisymm
    (realInner_le_inv_mixedUpperValue_of_isDualConicFeasible A hα₀ hα₁ hβ₀ hβ₁ hpos hw'_feas)
    (hw₀_val ▸ hw'_max w₀ (isDualConicOptimal_iff.mp hw₀_opt).1)

/-! ### Conic strong duality on zero-imaginary-sum subspaces (`main.tex` lines 706–708) -/

private noncomputable def zeroImSubspace (m : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin m ⊕ Fin m)) where
  carrier := {x | ∑ i : Fin m, x (Sum.inr i) = 0}
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, Finset.sum_add_distrib] at ha hb ⊢; linarith
  zero_mem' := by simp
  smul_mem' _ _ ha := by
    simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum] at ha ⊢
    rw [ha, mul_zero]

private noncomputable def toC (m : ℕ) : zeroImSubspace m →L[ℝ] (Fin m → ℂ) :=
  (TauCeti.complexToRealEuclidean (Fin m)).symm.toContinuousLinearMap.comp
    (zeroImSubspace m).subtypeL

private noncomputable def ofC (m : ℕ) (z : Fin m → ℂ) (hz : ∑ i, (z i).im = 0) :
    zeroImSubspace m :=
  ⟨TauCeti.complexToRealEuclidean (Fin m) z, by
    change ∑ i : Fin m, (TauCeti.complexToRealEuclidean (Fin m) z) (Sum.inr i) = 0
    simpa [TauCeti.complexToRealEuclidean_apply] using hz⟩

@[simp] private lemma toC_ofC {m : ℕ} (z : Fin m → ℂ) (hz : ∑ i, (z i).im = 0) :
    toC m (ofC m z hz) = z := by
  change (TauCeti.complexToRealEuclidean (Fin m)).symm
    (TauCeti.complexToRealEuclidean (Fin m) z) = z; simp

private lemma inner_zeroImSubspace {m : ℕ} (u v : zeroImSubspace m) :
    inner ℝ u v = realInner (toC m u) (toC m v) := by
  rw [Submodule.coe_inner, realInner_eq_inner_complexToRealEuclidean]
  congr 1 <;> exact ((TauCeti.complexToRealEuclidean (Fin m)).apply_symm_apply _).symm

private noncomputable def projC (m : ℕ) : (Fin m → ℂ) →L[ℝ] zeroImSubspace m :=
  (zeroImSubspace m).orthogonalProjectionOnto.comp
    (TauCeti.complexToRealEuclidean (Fin m)).toContinuousLinearMap

private lemma inner_projC_eq_realInner {m : ℕ} (w : Fin m → ℂ) (u : zeroImSubspace m) :
    inner ℝ (projC m w) u = realInner w (toC m u) := by
  have horth := (zeroImSubspace m).starProjection_inner_eq_zero
    (TauCeti.complexToRealEuclidean (Fin m) w) u.1 u.2
  rw [inner_sub_left, sub_eq_zero] at horth
  change inner ℝ ((zeroImSubspace m).starProjection (TauCeti.complexToRealEuclidean (Fin m) w))
    u.1 = realInner w (toC m u)
  rw [← horth, realInner_eq_inner_complexToRealEuclidean]
  congr 1; exact ((TauCeti.complexToRealEuclidean (Fin m)).apply_symm_apply u.1).symm

private lemma projC_of_sum_im_eq_zero {m : ℕ} (z : Fin m → ℂ) (hz : ∑ i, (z i).im = 0) :
    projC m z = ofC m z hz :=
  ext_inner_right ℝ fun u ↦ by
    rw [inner_projC_eq_realInner, inner_zeroImSubspace, toC_ofC, realInner_comm]

private noncomputable def onesSub (m : ℕ) : zeroImSubspace m := ofC m (onesVec m) (by simp)
private lemma toC_onesSub (m : ℕ) : toC m (onesSub m) = onesVec m := toC_ofC (onesVec m) (by simp)
private lemma projC_onesVec (m : ℕ) : projC m (onesVec m) = onesSub m :=
  projC_of_sum_im_eq_zero (onesVec m) (by simp)
private lemma sum_im_toC {m : ℕ} (u : zeroImSubspace m) : ∑ i : Fin m, (toC m u i).im = 0 := by
  change ∑ i : Fin m, ((TauCeti.complexToRealEuclidean (Fin m)).symm u.1 i).im = 0
  simp_rw [TauCeti.complexToRealEuclidean_symm_apply_im]; exact u.2

private noncomputable def strategyProperCone (m : ℕ) {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < Real.pi / 2) : ProperCone ℝ (zeroImSubspace m) where
  carrier := {u | toC m u ∈ strategyCone m α}
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢; exact add_mem_strategyCone hα₀ hα₁ ha hb
  zero_mem' := by simpa using zero_mem_strategyCone m hα₀.le
  smul_mem' c _ ha := by
    change toC m ((c : ℝ) • _) ∈ strategyCone m α; rw [map_smul]
    exact smul_mem_strategyCone hα₀.le c.2 ha
  isClosed' := by
    rw [show {u : zeroImSubspace m | toC m u ∈ strategyCone m α} =
        ⋂ i : Fin m, {u | |(toC m u i).im| ≤ (toC m u i).re * Real.tan α} by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_iInter, mem_strategyCone_iff, sum_im_toC,
        and_true]; exact forall_congr' fun _ ↦ abs_arg_le_iff_abs_im_le_re_mul_tan hα₀ hα₁]
    exact isClosed_iInter fun i ↦ isClosed_le (continuous_abs.comp (Complex.continuous_im.comp
      ((continuous_apply i).comp (toC m).continuous))) ((Complex.continuous_re.comp
      ((continuous_apply i).comp (toC m).continuous)).mul continuous_const)

private lemma onesSub_mem_interior_strategyProperCone {m : ℕ} {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < Real.pi / 2) :
    onesSub m ∈ interior (strategyProperCone m hα₀ hα₁ : Set (zeroImSubspace m)) := by
  have htan : 0 < Real.tan α := by
    simpa using Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], hα₁⟩ hα₀
  refine mem_interior.mpr ⟨⋂ i : Fin m, ({u | 0 < (toC m u i).re} ∩
      {u | |(toC m u i).im| < (toC m u i).re * Real.tan α}), fun u hu ↦ ?_,
    isOpen_iInter_of_finite fun i ↦ (isOpen_lt continuous_const (Complex.continuous_re.comp
      ((continuous_apply i).comp (toC m).continuous))).inter (isOpen_lt (continuous_abs.comp
      (Complex.continuous_im.comp ((continuous_apply i).comp (toC m).continuous)))
      ((Complex.continuous_re.comp ((continuous_apply i).comp (toC m).continuous)).mul
        continuous_const)), Set.mem_iInter.mpr fun i ↦ by simp [toC_onesSub, htan]⟩
  change toC m u ∈ strategyCone m α; rw [mem_strategyCone_iff]
  exact ⟨fun i ↦ (abs_arg_le_iff_abs_im_le_re_mul_tan hα₀ hα₁).mpr
    (Set.mem_iInter.mp hu i).2.le, sum_im_toC u⟩

private lemma onesSub_mem_interior_innerDual_strategyProperCone {m : ℕ} {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < Real.pi / 2) : onesSub m ∈ interior (ProperCone.innerDual
      (strategyProperCone m hα₀ hα₁ : Set (zeroImSubspace m)) : Set (zeroImSubspace m)) := by
  rw [ProperCone.mem_interior_iff_forall_innerDual_pos, ProperCone.innerDual_innerDual]
  intro y hy hy0; rw [inner_zeroImSubspace, toC_onesSub]
  exact realInner_onesVec_pos_of_mem_strategyCone hα₁ hy fun h ↦ hy0 <|
    ((TauCeti.complexToRealEuclidean (Fin m)).symm.injective.comp Subtype.val_injective) <| by
      change toC m y = toC m 0; rwa [map_zero]

private lemma projC_mem_innerDual_iff_mem_dualCone {m : ℕ} {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < Real.pi / 2) {w : Fin m → ℂ} :
    projC m w ∈ ProperCone.innerDual (strategyProperCone m hα₀ hα₁ : Set (zeroImSubspace m)) ↔
      w ∈ dualCone (strategyCone m α) := by
  rw [ProperCone.mem_innerDual, mem_dualCone_iff]; refine ⟨fun h z hz ↦ ?_, fun h u hu ↦ ?_⟩
  · have h0 := h (x := ofC m z (mem_strategyCone_iff.mp hz).2) (by
      change toC m (ofC m z (mem_strategyCone_iff.mp hz).2) ∈ strategyCone m α; simpa using hz)
    rwa [real_inner_comm, inner_projC_eq_realInner, toC_ofC, realInner_comm] at h0
  · rw [real_inner_comm, inner_projC_eq_realInner, realInner_comm]; exact h (toC m u) hu

private lemma smul_mem_interior_cone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : ProperCone ℝ E) {t : ℝ} (ht : 0 < t) {x : E} (hx : x ∈ interior (D : Set E)) :
    t • x ∈ interior (D : Set E) := by
  let e : E ≃ₜ E := Homeomorph.smulOfNeZero t ht.ne'
  refine interior_mono (by rintro _ ⟨y, hy, rfl⟩; exact D.smul_mem hy ht.le :
    e '' (D : Set E) ⊆ (D : Set E)) ?_
  rw [← e.image_interior]; exact ⟨x, hx, rfl⟩

private noncomputable def conicLPMap {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    WithLp 2 (zeroImSubspace m × zeroImSubspace n) →L[ℝ] zeroImSubspace n :=
  ((projC n).comp (((Aᴴ.mulVecLin.restrictScalars ℝ).toContinuousLinearMap).comp (toC m))).comp
      (WithLp.fstL 2 ℝ (zeroImSubspace m) (zeroImSubspace n)) -
    (WithLp.sndL 2 ℝ (zeroImSubspace m) (zeroImSubspace n))

private lemma conicLPMap_adjoint_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (y : zeroImSubspace n) :
    (conicLPMap A).adjoint y = WithLp.toLp 2 (projC m (A *ᵥ toC n y), -y) := by
  apply ext_inner_left ℝ; intro x; rw [ContinuousLinearMap.adjoint_inner_right,
    WithLp.prod_inner_apply, WithLp.ofLp_toLp]
  change inner ℝ (projC n (Aᴴ *ᵥ toC m x.fst) - x.snd) y =
    inner ℝ x.fst (projC m (A *ᵥ toC n y)) + inner ℝ x.snd (-y)
  rw [inner_sub_left, inner_projC_eq_realInner, ← complexPayoff_eq_realInner_conjTranspose,
    complexPayoff_eq_realInner, realInner_comm (toC m x.fst) (A *ᵥ toC n y),
    ← inner_projC_eq_realInner, inner_neg_right, real_inner_comm (projC m (A *ᵥ toC n y)) x.fst,
    sub_eq_add_neg]

private theorem mixedLowerValue_eq_mixedUpperValue_of_shift {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) :
    ∃ c : ℝ, mixedLowerValue (A + (c : ℂ) • onesMatrix m n) α β =
      mixedUpperValue (A + (c : ℂ) • onesMatrix m n) α β := by
  let K₁ := strategyProperCone m hα₀ hα₁; let K₂ := strategyProperCone n hβ₀ hβ₁
  let K := K₁.prodLp (ProperCone.innerDual (K₂ : Set (zeroImSubspace n)))
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp
    (onesSub_mem_interior_innerDual_strategyProperCone hα₀ hα₁))
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp
    (onesSub_mem_interior_innerDual_strategyProperCone hβ₀ hβ₁))
  let v₀ : zeroImSubspace n := projC n (Aᴴ *ᵥ onesVec m)
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  let c : ℝ := max (1 - pureLowerValue A α β) ((‖v₀‖ / r₂ + 3) / m)
  let B : Matrix (Fin m) (Fin n) ℂ := A + (c : ℂ) • onesMatrix m n
  have hB_pure : 0 < pureLowerValue B α β := by
    rw [show B = (1 : ℝ) • A + (c : ℂ) • onesMatrix m n by simp [B],
      pureLowerValue_smul_add_onesMatrix A hα₀ hα₁ hβ₀ hβ₁ zero_lt_one c, one_mul]
    linarith [le_max_left (1 - pureLowerValue A α β) ((‖v₀‖ / r₂ + 3) / m)]
  let t : ℝ := (m : ℝ) * c - 1
  have ht_ge : ‖v₀‖ / r₂ + 2 ≤ t := by
    have hmul := mul_le_mul_of_nonneg_left
      (le_max_right (1 - pureLowerValue A α β) ((‖v₀‖ / r₂ + 3) / m)) hm.le
    rw [mul_div_cancel₀ _ hm.ne'] at hmul; linarith
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity : (0 : ℝ) < ‖v₀‖ / r₂ + 2) ht_ge
  let s : zeroImSubspace n := projC n (Bᴴ *ᵥ onesVec m - onesVec n)
  have hP : K.HasPrimalSlater (conicLPMap B) (onesSub n) := by
    have hsub : Bᴴ *ᵥ onesVec m - onesVec n = Aᴴ *ᵥ onesVec m + t • onesVec n := by
      ext j; simp [B, t, Matrix.mulVec, dotProduct, Complex.real_smul, Finset.sum_add_distrib]
      ring
    have hs_eq : s = t • (onesSub n + t⁻¹ • v₀) := by
      simp only [s, hsub, map_add, map_smul, projC_onesVec, v₀, smul_add,
        smul_inv_smul₀ ht_pos.ne']; abel
    have hs_ball : onesSub n + t⁻¹ • v₀ ∈ Metric.ball (onesSub n) r₂ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), inv_mul_lt_iff₀ ht_pos]
      have h1 : ‖v₀‖ < r₂ * (‖v₀‖ / r₂ + 2) := by
        rw [mul_add, mul_div_cancel₀ _ hr₂.ne']; linarith
      exact h1.trans_le ((mul_le_mul_of_nonneg_left ht_ge hr₂.le).trans_eq (mul_comm r₂ t))
    refine ⟨WithLp.toLp 2 (onesSub m, s), ProperCone.mem_interior_prodLp_iff.mpr
      ⟨onesSub_mem_interior_strategyProperCone hα₀ hα₁, hs_eq ▸ smul_mem_interior_cone
        (ProperCone.innerDual (K₂ : Set (zeroImSubspace n))) ht_pos
        (interior_mono hball₂ (by rwa [Metric.isOpen_ball.interior_eq]))⟩, ?_⟩
    change projC n (Bᴴ *ᵥ toC m (onesSub m)) - s = onesSub n
    rw [toC_onesSub]; dsimp only [s]; rw [map_sub, projC_onesVec, sub_sub_cancel]
  have hD : K.HasDualSlater (conicLPMap B) (WithLp.toLp 2 (onesSub m, 0)) := by
    let u₀ : zeroImSubspace m := projC m (B *ᵥ onesVec n)
    let ε : ℝ := r₁ / (2 * (‖u₀‖ + 1)); have hε : 0 < ε := by positivity
    refine ⟨ε • onesSub n, ?_⟩
    rw [ProperCone.innerDual_prodLp, ProperCone.innerDual_innerDual,
      ProperCone.mem_interior_prodLp_iff]
    refine ⟨?_, ?_⟩
    · rw [show (WithLp.toLp 2 (onesSub m, (0 : zeroImSubspace n)) -
          (conicLPMap B).adjoint (ε • onesSub n)).fst = onesSub m - ε • u₀ by
        rw [conicLPMap_adjoint_apply, WithLp.sub_fst, WithLp.toLp_fst, WithLp.toLp_fst,
          map_smul, toC_onesSub, Matrix.mulVec_smul, map_smul]]
      refine interior_mono hball₁ (by
        rw [Metric.isOpen_ball.interior_eq, Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left,
          norm_neg, norm_smul, Real.norm_of_nonneg hε.le]
        have hden : ‖u₀‖ + 1 ≠ 0 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one :
          ‖u₀‖ ≤ ‖u₀‖ + 1) hε.le, show ε * (‖u₀‖ + 1) = r₁ / 2 by dsimp [ε]; field_simp])
    · rw [conicLPMap_adjoint_apply, WithLp.sub_snd, WithLp.toLp_snd, WithLp.toLp_snd,
        zero_sub, neg_neg]
      exact smul_mem_interior_cone K₂ hε (onesSub_mem_interior_strategyProperCone hβ₀ hβ₁)
  obtain ⟨_, _, _, x, y, hxOpt, hyOpt, hcompl⟩ :=
    ProperCone.exists_kkt_of_hasPrimalSlater_of_hasDualSlater hP hD
  have hP_iff (u : WithLp 2 (zeroImSubspace m × zeroImSubspace n)) :
      u ∈ K.primalFeasible (conicLPMap B) (onesSub n) ↔
        IsPrimalConicFeasible B α β (toC m u.fst) ∧
          u.snd = projC n (Bᴴ *ᵥ toC m u.fst - onesVec n) := by
    rw [ProperCone.mem_primalFeasible_iff, ProperCone.mem_prodLp_iff, show conicLPMap B u =
      onesSub n ↔ u.snd = projC n (Bᴴ *ᵥ toC m u.fst - onesVec n) by
        change projC n (Bᴴ *ᵥ toC m u.fst) - u.snd = onesSub n ↔ _
        rw [sub_eq_iff_eq_add, eq_comm, map_sub, projC_onesVec, eq_sub_iff_add_eq', add_comm],
      isPrimalConicFeasible_iff]
    change (toC m u.fst ∈ strategyCone m α ∧
      u.snd ∈ ProperCone.innerDual (K₂ : Set (zeroImSubspace n))) ∧ _ ↔ _
    exact ⟨fun ⟨⟨h1, h2⟩, hs⟩ ↦
        ⟨⟨h1, (projC_mem_innerDual_iff_mem_dualCone hβ₀ hβ₁).mp (hs ▸ h2)⟩, hs⟩,
      fun ⟨⟨h1, h2⟩, hs⟩ ↦
        ⟨⟨h1, hs ▸ (projC_mem_innerDual_iff_mem_dualCone hβ₀ hβ₁).mpr h2⟩, hs⟩⟩
  have hD_iff (v : zeroImSubspace n) :
      v ∈ K.dualFeasible (conicLPMap B) (WithLp.toLp 2 (onesSub m, 0)) ↔
        IsDualConicFeasible B α β (toC n v) := by
    rw [ProperCone.mem_dualFeasible_iff, ProperCone.innerDual_prodLp,
      ProperCone.innerDual_innerDual, ProperCone.mem_prodLp_iff, conicLPMap_adjoint_apply,
      show (WithLp.toLp 2 (onesSub m, (0 : zeroImSubspace n)) -
        WithLp.toLp 2 (projC m (B *ᵥ toC n v), -v)).fst =
        projC m (-(B *ᵥ toC n v) + onesVec m) by simp [map_add, map_neg, projC_onesVec]; abel,
      show (WithLp.toLp 2 (onesSub m, (0 : zeroImSubspace n)) -
        WithLp.toLp 2 (projC m (B *ᵥ toC n v), -v)).snd = v by simp,
      projC_mem_innerDual_iff_mem_dualCone hα₀ hα₁, isDualConicFeasible_iff]
    change _ ∧ toC n v ∈ strategyCone n β ↔ _; tauto
  have hz'_opt : IsPrimalConicOptimal B α β (toC m x.fst) := by
    refine isPrimalConicOptimal_iff.mpr ⟨((hP_iff x).mp hxOpt.1).1, fun z'' hz'' ↦ ?_⟩
    have hz''_c := (isPrimalConicFeasible_iff.mp hz'').1
    let x' := WithLp.toLp 2 (ofC m z'' (mem_strategyCone_iff.mp hz''_c).2,
      projC n (Bᴴ *ᵥ z'' - onesVec n))
    have hfst_eq : toC m x'.fst = z'' := toC_ofC z'' (mem_strategyCone_iff.mp hz''_c).2
    have hle := hxOpt.2 x' ((hP_iff x').mpr ⟨hfst_eq.symm ▸ hz'', by rw [hfst_eq]; rfl⟩)
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.ofLp_toLp] at hle
    dsimp only at hle
    change inner ℝ (onesSub m) x.fst + inner ℝ (0 : zeroImSubspace n) x.snd ≤
      inner ℝ (onesSub m) x'.fst + inner ℝ (0 : zeroImSubspace n) x'.snd at hle
    simpa only [inner_zero_left, add_zero, inner_zeroImSubspace, toC_onesSub, hfst_eq] using hle
  have hw'_opt : IsDualConicOptimal B α β (toC n y) := by
    refine isDualConicOptimal_iff.mpr ⟨(hD_iff y).mp hyOpt.1, fun w'' hw'' ↦ ?_⟩
    let y' := ofC n w'' (mem_strategyCone_iff.mp (isDualConicFeasible_iff.mp hw'').1).2
    have hle := hyOpt.2 y' ((hD_iff y').mpr (by rw [toC_ofC]; exact hw''))
    rwa [inner_zeroImSubspace, inner_zeroImSubspace, toC_onesSub, toC_ofC] at hle
  have hgap : realInner (onesVec m) (toC m x.fst) = realInner (onesVec n) (toC n y) := by
    have h0 := sub_eq_zero.mp ((ProperCone.sub_inner_eq_inner_dualSlack hxOpt.1).trans hcompl)
    rwa [WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_zero_left, add_zero,
      inner_zeroImSubspace, inner_zeroImSubspace, toC_onesSub, toC_onesSub] at h0
  have hord :=
    pureLowerValue_le_mixedLowerValue_and_mixedUpperValue_le_pureUpperValue B hα₀ hα₁ hβ₀ hβ₁
  have hv_low : 0 < mixedLowerValue B α β := hB_pure.trans_le hord.1
  exact ⟨c, inv_injective ((realInner_onesVec_eq_inv_mixedLowerValue_of_isPrimalConicOptimal B
      hα₀ hα₁ hβ₀ hβ₁ hv_low hz'_opt).symm.trans (hgap.trans
    (realInner_onesVec_eq_inv_mixedUpperValue_of_isDualConicOptimal B hα₀ hα₁ hβ₀ hβ₁
      (hv_low.trans_le hord.2.1) hw'_opt)))⟩

/-! ### Theorem 5.2: The Complex Minimax Theorem (`main.tex` lines 526–528, 706–708) -/

/-- **Theorem 5.2 (Complex Minimax Theorem)**: for `0 < α, β < π / 2`,
`mixedLowerValue A α β = mixedUpperValue A α β`. -/
theorem mixedLowerValue_eq_mixedUpperValue {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) : mixedLowerValue A α β = mixedUpperValue A α β := by
  obtain ⟨c, heq⟩ := mixedLowerValue_eq_mixedUpperValue_of_shift A hα₀ hα₁ hβ₀ hβ₁
  rw [show A + (c : ℂ) • onesMatrix m n = (1 : ℝ) • A + (c : ℂ) • onesMatrix m n by simp,
    mixedLowerValue_smul_add_onesMatrix A hα₀ hα₁ hβ₀ hβ₁ zero_lt_one c,
    mixedUpperValue_smul_add_onesMatrix A hα₀ hα₁ hβ₀ hβ₁ zero_lt_one c, one_mul, one_mul] at heq
  linarith

/-- The complex game value $v_A = \underline{v}$ equals $\overline{v}$. -/
theorem gameValue_eq_mixedUpperValue {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) : gameValue A α β = mixedUpperValue A α β :=
  gameValue_def A α β ▸ mixedLowerValue_eq_mixedUpperValue A hα₀ hα₁ hβ₀ hβ₁

/-- **Theorem 5.2 (Nash Equilibrium Existence)**: every two-player zero-sum complex matrix game
$G_{\mathcal{C}}(A)$ with $\alpha, \beta \in (0, \pi / 2)$ admits a mixed Nash equilibrium. -/
theorem exists_isComplexNashEquilibrium {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) : ∃ z₀ w₀, IsComplexNashEquilibrium A α β z₀ w₀ :=
  (mixedLowerValue_eq_mixedUpperValue_iff_exists_isComplexNashEquilibrium A hα₀ hα₁ hβ₀ hβ₁).mp
    (mixedLowerValue_eq_mixedUpperValue A hα₀ hα₁ hβ₀ hβ₁)

/-- Strong conic duality for $(P^*)$ and $(D^*)$ whenever $0 < \underline{v}$. -/
theorem conic_strong_duality_of_mixedLowerValue_pos {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) (hpos : 0 < mixedLowerValue A α β) :
    ∃ z' w', IsPrimalConicOptimal A α β z' ∧ IsDualConicOptimal A α β w' ∧
      realInner (onesVec m) z' = (mixedLowerValue A α β)⁻¹ ∧
      realInner (onesVec n) w' = (mixedUpperValue A α β)⁻¹ ∧
      realInner (onesVec m) z' = realInner (onesVec n) w' := by
  have heq := mixedLowerValue_eq_mixedUpperValue A hα₀ hα₁ hβ₀ hβ₁
  obtain ⟨z', hz'_opt, hz'_val⟩ :=
    exists_isPrimalConicOptimal_of_mixedLowerValue_pos A hα₀ hα₁ hβ₀ hβ₁ hpos
  obtain ⟨w', hw'_opt, hw'_val⟩ :=
    exists_isDualConicOptimal_of_mixedUpperValue_pos A hα₀ hα₁ hβ₀ hβ₁ (heq ▸ hpos)
  exact ⟨z', w', hz'_opt, hw'_opt, hz'_val, hw'_val, by rw [hz'_val, hw'_val, heq]⟩

/-- Strong conic duality for $(P^*)$ and $(D^*)$ whenever $0 < \underline{h}$. -/
theorem conic_strong_duality_of_pureLowerValue_pos {m n : ℕ} [NeZero m] [NeZero n]
    (A : Matrix (Fin m) (Fin n) ℂ) {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (hβ₀ : 0 < β) (hβ₁ : β < Real.pi / 2) (hpos : 0 < pureLowerValue A α β) :
    ∃ z' w', IsPrimalConicOptimal A α β z' ∧ IsDualConicOptimal A α β w' ∧
      realInner (onesVec m) z' = (mixedLowerValue A α β)⁻¹ ∧
      realInner (onesVec n) w' = (mixedUpperValue A α β)⁻¹ ∧
      realInner (onesVec m) z' = realInner (onesVec n) w' :=
  conic_strong_duality_of_mixedLowerValue_pos A hα₀ hα₁ hβ₀ hβ₁ (hpos.trans_le
    (pureLowerValue_le_mixedLowerValue_and_mixedUpperValue_le_pureUpperValue A hα₀ hα₁ hβ₀ hβ₁).1)

end Papers.arxiv_2204_02277
