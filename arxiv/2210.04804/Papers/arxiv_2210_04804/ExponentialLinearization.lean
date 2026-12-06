module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragicevic, Wenmeng
   Zhang, "Smooth linearization of nonautonomous dynamics under polynomial behaviour",
   arXiv:2210.04804, https://arxiv.org/abs/2210.04804. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.GlobalInverse.Basic
public import PaperLib.Dynamics.NonautonomousDichotomy.ShiftDichotomySpectrum
public import PaperLib.Dynamics.Nonautonomous.SpectralBandLinearization
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2210_04804.DichotomySpectrum
public import Papers.arxiv_2210_04804.NormEquivalence

/-!
# Spectral-Band Smooth and Hölder Linearization under One-Sided Exponential Dichotomy

Corollary 2, Appendix A, the Hilbert-space two-sided spectral extension
(`main.tex:607-653, 1090`), and Theorems 1–2 of Backes, Dragičević, and Zhang
(`arXiv:2210.04804v1`). In Theorem 2, `hα₁_le_one : α₁ ≤ 1` repairs `\eqref{alpha1}` (cf.
`PaperLib.Dynamics.not_exists_injective_closedBall_holder_of_one_lt`).
-/

public section
namespace Papers.arxiv_2210_04804
open Asymptotics Dynamics Filter Function Set
open scoped Topology

/-! ### 1. Finite-interval decomposition of the polynomial dichotomy spectrum -/

section DyadicPolySpectrum
section Normed
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma dyadicPNat_ratio_rpow_eq_exp (m n : ℕ) (a : ℝ) :
    ((dyadicPNat m : ℝ) / (dyadicPNat n : ℝ)) ^ a =
      Real.exp ((a * Real.log 2) * ((m : ℝ) - (n : ℝ))) := by
  have hpow (k : ℕ) : (dyadicPNat k : ℝ) = Real.exp ((k : ℝ) * Real.log 2) := by
    rw [coe_real_dyadicPNat, Real.exp_nat_mul, Real.exp_log zero_lt_two]
  rw [hpow m, hpow n, ← Real.exp_sub, ← Real.exp_mul]; congr 1; ring

/-- Bounded polynomial growth of `A` with `(K, a)` gives exponential growth of `dyadicBlockOp A`. -/
theorem HasPNatPolyGrowthWith.hasNatExpGrowthWith_dyadic {S : ℕ+ → ModuleNorm ℝ X}
    {A : ℕ+ → (X ≃L[ℝ] X)} {K a : ℝ} (hbg : HasPNatPolyGrowthWith S A K a) :
    HasNatExpGrowthWith (dyadicNormSeq S) (dyadicBlockOp A) K (a * Real.log 2) := by
  obtain ⟨hK, ha, hEst⟩ := hasPNatPolyGrowthWith_iff.mp hbg
  refine hasNatExpGrowthWith_iff.mpr ⟨hK, mul_pos ha (Real.log_pos one_lt_two), fun m n hnm ↦ ?_⟩
  have h := hEst _ _ (dyadicPNat_le_iff.mpr hnm)
  exact ⟨fun x ↦ by simpa only [dyadicNormSeq_apply, natCocycle_dyadicBlockOp,
      dyadicPNat_ratio_rpow_eq_exp] using h.1 x, fun x ↦ by simpa only [dyadicNormSeq_apply,
        natCocycle_dyadicBlockOp, dyadicPNat_ratio_rpow_eq_exp] using h.2 x⟩

/-- Bounded polynomial growth on `ℕ+` induces bounded exponential growth of `dyadicBlockOp A`. -/
theorem HasPNatPolyGrowth.hasNatExpGrowth_dyadic {S : ℕ+ → ModuleNorm ℝ X}
    {A : ℕ+ → (X ≃L[ℝ] X)} (hbg : HasPNatPolyGrowth S A) :
    HasNatExpGrowth (dyadicNormSeq S) (dyadicBlockOp A) :=
  let ⟨K, a, h⟩ := hasPNatPolyGrowth_iff.mp hbg
  hasNatExpGrowth_iff.mpr ⟨K, a * Real.log 2, h.hasNatExpGrowthWith_dyadic⟩

private lemma two_rpow_mem_Icc_iff {u v τ : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (2 : ℝ) ^ τ ∈ Icc u v ↔ τ ∈ Icc (Real.log u / Real.log 2) (Real.log v / Real.log 2) := by
  have hlog2 := Real.log_pos one_lt_two; have h2pos := Real.rpow_pos_of_pos zero_lt_two τ
  rw [mem_Icc, mem_Icc, ← Real.log_le_log_iff hu h2pos, ← Real.log_le_log_iff h2pos hv,
    Real.log_rpow zero_lt_two, div_le_iff₀ hlog2, le_div_iff₀ hlog2]

/-- Dyadic equivalence between `polyDichotomySpectrum S A` and `natExpDichotomySpectrum`. -/
theorem polyDichotomySpectrum_eq_iUnion_iff_dyadic {S : ℕ+ → ModuleNorm ℝ X}
    {A : ℕ+ → (X ≃L[ℝ] X)} (hbg : HasPNatPolyGrowth S A) {r : ℕ} {a b : Fin r → ℝ}
    (hab : ∀ i : Fin r, 0 < a i ∧ a i ≤ b i) :
    polyDichotomySpectrum S A =
        (⋃ i : Fin r, Icc (Real.log (a i) / Real.log 2) (Real.log (b i) / Real.log 2)) ↔
      natExpDichotomySpectrum (dyadicNormSeq S) (dyadicBlockOp A) =
        ⋃ i : Fin r, Icc (a i) (b i) := by
  have hb_pos : ∀ i : Fin r, 0 < b i := fun i ↦ (hab i).1.trans_le (hab i).2
  have h2log {x : ℝ} (hx : 0 < x) : (2 : ℝ) ^ (Real.log x / Real.log 2) = x := by
    rw [Real.rpow_def_of_pos zero_lt_two, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
      Real.exp_log hx]
  refine ⟨fun hpoly ↦ Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩, fun hdyad ↦ Set.ext fun τ ↦ ?_⟩
  · have hx0 := pos_of_mem_natExpDichotomySpectrum hx; obtain ⟨i, hi⟩ := mem_iUnion.mp
      (hpoly ▸ (mem_polyDichotomySpectrum_iff_dyadic hbg _).mpr ((h2log hx0).symm ▸ hx))
    exact mem_iUnion.mpr ⟨i, h2log hx0 ▸ (two_rpow_mem_Icc_iff (hab i).1 (hb_pos i)).mpr hi⟩
  · obtain ⟨i, hxi⟩ := mem_iUnion.mp hx; have hx0 : 0 < x := (hab i).1.trans_le hxi.1
    exact h2log hx0 ▸ (mem_polyDichotomySpectrum_iff_dyadic hbg _).mp (hpoly ▸ mem_iUnion.mpr
      ⟨i, (two_rpow_mem_Icc_iff (hab i).1 (hb_pos i)).mp ((h2log hx0).symm ▸ hxi)⟩)
  · simp only [mem_polyDichotomySpectrum_iff_dyadic hbg, hdyad, mem_iUnion]
    exact exists_congr fun i ↦ two_rpow_mem_Icc_iff (hab i).1 (hb_pos i)
end Normed

/-- Finite-interval decomposition of `polyDichotomySpectrum S A` (Corollary 2). -/
theorem exists_spectral_intervals_polyDichotomySpectrum
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Nontrivial X]
    (S : ℕ+ → ModuleNorm ℝ X) (A : ℕ+ → (X ≃L[ℝ] X)) (hbg : HasPNatPolyGrowth S A) :
    ∃ r ∈ Icc 1 (Module.finrank ℝ X), ∃ a b : Fin r → ℝ,
      (∀ i : Fin r, 0 < a i ∧ a i ≤ b i) ∧ (∀ i j : Fin r, i < j → b i < a j) ∧
      natExpDichotomySpectrum (dyadicNormSeq S) (dyadicBlockOp A) = (⋃ i : Fin r, Icc (a i) (b i)) ∧
      polyDichotomySpectrum S A =
        ⋃ i : Fin r, Icc (Real.log (a i) / Real.log 2) (Real.log (b i) / Real.log 2) :=
  let ⟨r, hr, a, b, hab, hsep, hdyad⟩ := exists_spectral_intervals_natExpDichotomySpectrum
    (dyadicNormSeq S) (dyadicBlockOp A) hbg.hasNatExpGrowth_dyadic
  ⟨r, hr, a, b, hab, hsep, hdyad, (polyDichotomySpectrum_eq_iUnion_iff_dyadic hbg hab).mpr hdyad⟩

/-- Euclidean-space (`ℝ^d`, `1 ≤ d`) form of Corollary 2 (`\label{KOR1}`, `main.tex:528-546`). -/
theorem exists_spectral_intervals_polyDichotomySpectrum_euclidean {d : ℕ} (hd : 1 ≤ d)
    (S : ℕ+ → ModuleNorm ℝ (EuclideanSpace ℝ (Fin d)))
    (A : ℕ+ → (EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)))
    (hbg : HasPNatPolyGrowth S A) : ∃ r ∈ Icc 1 d, ∃ a b : Fin r → ℝ,
      (∀ i : Fin r, 0 < a i ∧ a i ≤ b i) ∧ (∀ i j : Fin r, i < j → b i < a j) ∧
      natExpDichotomySpectrum (dyadicNormSeq S) (dyadicBlockOp A) = (⋃ i : Fin r, Icc (a i) (b i)) ∧
      polyDichotomySpectrum S A =
        ⋃ i : Fin r, Icc (Real.log (a i) / Real.log 2) (Real.log (b i) / Real.log 2) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  simpa [finrank_euclideanSpace_fin] using exists_spectral_intervals_polyDichotomySpectrum S A hbg
end DyadicPolySpectrum

/-! ### 2. Two-sided `C^1` linearization on Banach spaces (Appendix A) -/

/-- Two-sided nonautonomous `C^1` linearization (Appendix A, `main.tex:1664-1738`). -/
theorem exists_twoSided_c1_linearization {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (S : ℤ → ModuleNorm ℝ X) [IsEquivNormSeq S] (B : ℤ → (X ≃L[ℝ] X))
    (hdich : HasSeqStrongExpDichotomy S B) {r k : ℕ} {a b : Fin r → ℝ}
    (hband : IsSpectralBandFamily r k a b) (hgap : HasSpectralBandGap r k a b)
    (hnarrow : HasNarrowSpectralBands r k a b)
    (hspec : seqExpDichotomySpectrum S B = ⋃ i : Fin r, Icc (a i) (b i)) {L : ℝ} (hL : 0 < L) :
    ∃ η₀ > 0, ∀ {η : ℝ} {f : ℤ → X → X}, IsSeqC11Perturbation S η L f → η ≤ η₀ →
      ∃ (h : ℤ → ContDiffDiffeomorph ℝ 1 X X) (M ρ : ℝ), 0 < M ∧ 0 < ρ ∧
        (∀ n : ℤ, h n 0 = 0 ∧ (h n).symm 0 = 0) ∧
        (∀ (n : ℤ) (v : X), h (n + 1) (B n v + f n v) = B n (h n v)) ∧
        (∀ (n : ℤ) (v z : X), S n v ≤ ρ →
          S n (fderiv ℝ (h n) v z) ≤ M * S n z ∧ S n (fderiv ℝ (h n).symm v z) ≤ M * S n z) := by
  have hmod := (complexModulusSpectrum_seqShiftCLE S B hdich.hasSeqExpGrowth).trans hspec
  obtain ⟨η₀, hη₀, hlin⟩ :=
    PaperLib.Dynamics.exists_seq_c1_linearization_of_complexModulusSpectrum
      S B hdich hband hgap hnarrow hmod hL
  refine ⟨η₀, hη₀, fun {η f} hf hη ↦ ?_⟩
  obtain ⟨h_fn, h_inv, M, ρ, hM, hρ, hreg, hconj, hderiv⟩ := hlin hf hη
  exact ⟨fun n ↦ ⟨⟨⟨h_fn n, h_inv n, (hreg n).2.2.1, (hreg n).2.2.2.1⟩,
      (hreg n).1.continuous, (hreg n).2.1.continuous⟩, (hreg n).1, (hreg n).2.1⟩, M, ρ, hM, hρ,
    fun n ↦ ⟨(hreg n).2.2.2.2.1, (hreg n).2.2.2.2.2⟩, hconj, hderiv⟩

/-! ### 3. One-sided `C^{1,1}` perturbations and Hilbert-space two-sided spectral extension -/

section HilbertSpectralExtension
section PerturbationZeroExt
variable {X : Type*} [Zero X]
/-- Extension of `f : ℕ → X → X` to `ℤ` by `0` on `n < 0` (`main.tex:607`). -/
def extendNatPerturbation (f : ℕ → X → X) (n : ℤ) : X → X := if 0 ≤ n then f n.toNat else 0
lemma extendNatPerturbation_def (f : ℕ → X → X) (n : ℤ) :
    extendNatPerturbation f n = if 0 ≤ n then f n.toNat else 0 := by rfl
@[simp] lemma extendNatPerturbation_coe (f : ℕ → X → X) (n : ℕ) :
    extendNatPerturbation f (n : ℤ) = f n := by simp [extendNatPerturbation]
lemma extendNatPerturbation_of_lt_zero (f : ℕ → X → X) {n : ℤ} (hn : n < 0) :
    extendNatPerturbation f n = 0 := by simp [extendNatPerturbation, not_le.mpr hn]
end PerturbationZeroExt

section NormAndPerturbationExtension
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- One-sided `C^{1,1}` perturbation sequence (`\eqref{fzero}`–`\eqref{fm}`, `main.tex:581-587`). -/
def IsNatC11Perturbation (S : ℕ → ModuleNorm ℝ X) (η L : ℝ) (f : ℕ → X → X) : Prop :=
  0 < η ∧ 0 < L ∧ (∀ n, ContDiff ℝ 1 (f n)) ∧ (∀ n, f n 0 = 0 ∧ fderiv ℝ (f n) 0 = 0) ∧
    (∀ n x v, S (n + 1) (fderiv ℝ (f n) x v) ≤ η * S n v) ∧
    (∀ n x y v, S (n + 1) ((fderiv ℝ (f n) x - fderiv ℝ (f n) y) v) ≤ L * S n (x - y) * S n v)
lemma isNatC11Perturbation_def (S : ℕ → ModuleNorm ℝ X) (η L : ℝ) (f : ℕ → X → X) :
    IsNatC11Perturbation S η L f = (0 < η ∧ 0 < L ∧ (∀ n, ContDiff ℝ 1 (f n)) ∧
      (∀ n, f n 0 = 0 ∧ fderiv ℝ (f n) 0 = 0) ∧
      (∀ n x v, S (n + 1) (fderiv ℝ (f n) x v) ≤ η * S n v) ∧ (∀ n x y v,
        S (n + 1) ((fderiv ℝ (f n) x - fderiv ℝ (f n) y) v) ≤ L * S n (x - y) * S n v)) := by rfl
@[simp] lemma isNatC11Perturbation_iff {S : ℕ → ModuleNorm ℝ X} {η L : ℝ} {f : ℕ → X → X} :
    IsNatC11Perturbation S η L f ↔ 0 < η ∧ 0 < L ∧ (∀ n, ContDiff ℝ 1 (f n)) ∧
      (∀ n, f n 0 = 0 ∧ fderiv ℝ (f n) 0 = 0) ∧
      (∀ n x v, S (n + 1) (fderiv ℝ (f n) x v) ≤ η * S n v) ∧ (∀ n x y v,
        S (n + 1) ((fderiv ℝ (f n) x - fderiv ℝ (f n) y) v) ≤ L * S n (x - y) * S n v) := by rfl

/-- Extension of `S : ℕ → ModuleNorm ℝ X` to `ℤ` by `S' n = ‖·‖` for `n < 0` (`main.tex:633`). -/
noncomputable def extendNatNormSeq (S : ℕ → ModuleNorm ℝ X) (n : ℤ) : ModuleNorm ℝ X :=
  if 0 ≤ n then S n.toNat else ModuleNorm.ambient ℝ X
lemma extendNatNormSeq_def (S : ℕ → ModuleNorm ℝ X) (n : ℤ) :
    extendNatNormSeq S n = if 0 ≤ n then S n.toNat else ModuleNorm.ambient ℝ X := by rfl
@[simp] lemma extendNatNormSeq_coe (S : ℕ → ModuleNorm ℝ X) (n : ℕ) :
    extendNatNormSeq S (n : ℤ) = S n := by simp [extendNatNormSeq]
lemma extendNatNormSeq_of_lt_zero (S : ℕ → ModuleNorm ℝ X) {n : ℤ} (hn : n < 0) :
    extendNatNormSeq S n = ModuleNorm.ambient ℝ X := by simp [extendNatNormSeq, not_le.mpr hn]

/-- Pointwise equivalence to `‖·‖` on `ℕ` lifts to `IsEquivNormSeq (extendNatNormSeq S)`. -/
theorem isEquivNormSeq_extendNatNormSeq {S : ℕ → ModuleNorm ℝ X}
    (hS : ∀ n : ℕ, (S n).IsEquivToNorm) : IsEquivNormSeq (extendNatNormSeq S) :=
  ⟨fun n ↦ by rw [extendNatNormSeq_def]; split_ifs; exacts [hS _, ModuleNorm.isEquivToNorm_ambient]⟩

/-- Extending `f` by `0` on `n < 0` preserves `C^{1,1}` bounds (`main.tex:607`). -/
theorem IsNatC11Perturbation.extendNat {S : ℕ → ModuleNorm ℝ X} {η L : ℝ} {f : ℕ → X → X}
    (hf : IsNatC11Perturbation S η L f) :
    IsSeqC11Perturbation (extendNatNormSeq S) η L (extendNatPerturbation f) := by
  obtain ⟨hη, hL, hc1, h0, hbd, hlip⟩ := isNatC11Perturbation_iff.mp hf
  have hf0 (x : X) : fderiv ℝ (0 : X → X) x = 0 := (hasFDerivAt_const (0 : X) x).fderiv
  refine isSeqC11Perturbation_iff.mpr ⟨hη, hL,
    fun n ↦ by rw [extendNatPerturbation_def]; split_ifs; exacts [hc1 n.toNat, contDiff_const],
    fun n ↦ by rw [extendNatPerturbation_def]; split_ifs; exacts [h0 n.toNat, ⟨rfl, hf0 0⟩],
    fun n x v ↦ ?_, fun n x y v ↦ ?_⟩ <;> by_cases hn : 0 ≤ n
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn; rw [show (k : ℤ) + 1 = ↑(k + 1) by omega]
    simpa only [extendNatNormSeq_coe, extendNatPerturbation_coe] using hbd k x v
  · rw [extendNatPerturbation_of_lt_zero f (not_le.mp hn), hf0 x, zero_apply,
      (extendNatNormSeq S (n + 1)).apply_zero]
    exact mul_nonneg hη.le ((extendNatNormSeq S n).apply_nonneg v)
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn; rw [show (k : ℤ) + 1 = ↑(k + 1) by omega]
    simpa only [extendNatNormSeq_coe, extendNatPerturbation_coe] using hlip k x y v
  · rw [extendNatPerturbation_of_lt_zero f (not_le.mp hn), hf0 x, hf0 y, sub_self, zero_apply,
      (extendNatNormSeq S (n + 1)).apply_zero]
    exact mul_nonneg (mul_nonneg hL.le ((extendNatNormSeq S n).apply_nonneg _))
      ((extendNatNormSeq S n).apply_nonneg v)
private lemma intCocycle_eq_natCocycle_of_nonneg (A : ℤ → (X ≃L[ℝ] X)) (B : ℕ → (X ≃L[ℝ] X))
    (h : ∀ k : ℕ, A (k : ℤ) = B k) (m n : ℕ) : intCocycle A (m : ℤ) (n : ℤ) = natCocycle B m n := by
  suffices ∀ d k : ℕ, intCocycle A ((k + d : ℕ) : ℤ) (k : ℤ) = natCocycle B (k + d) k by
    rcases le_total n m with hnm | hmn
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm; exact this d n
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
      rw [← intCocycle_symm A, ← natCocycle_symm B, this d m]
  refine fun d ↦ Nat.rec (fun _ ↦ by simp) (fun d ih k ↦ ?_) d
  ext x; rw [Nat.add_succ, Nat.cast_succ, intCocycle_add_one_left, natCocycle_add_one_left, ih k, h]
private lemma intCocycle_congr_of_lt_zero {A₁ A₂ : ℤ → (X ≃L[ℝ] X)}
    (h : ∀ k : ℤ, k < 0 → A₁ k = A₂ k) {m n : ℤ} (hm : m ≤ 0) (hn : n ≤ 0) :
    intCocycle A₁ m n = intCocycle A₂ m n := by
  suffices ∀ (d : ℕ) (q : ℤ), q + d ≤ 0 → intCocycle A₁ (q + d) q = intCocycle A₂ (q + d) q by
    rcases le_total n m with hnm | hmn
    · have h1 := this (m - n).toNat n (by omega); rwa [show n + (m - n).toNat = m by omega] at h1
    · have h1 := this (n - m).toNat m (by omega); rw [show m + (n - m).toNat = n by omega] at h1
      rw [← intCocycle_symm A₁ n m, ← intCocycle_symm A₂ n m, h1]
  refine fun d ↦ Nat.rec (fun _ _ ↦ by simp) (fun d ih q hqd ↦ ?_) d
  ext x; rw [show q + ↑(d + 1) = (q + d) + 1 by omega, intCocycle_add_one_left,
    intCocycle_add_one_left, ih q (by omega), h (q + d) (by omega)]
private lemma glue_nat_and_neg_dichotomy {S : ℕ → ModuleNorm ℝ X} (hS0 : (S 0).IsEquivToNorm)
    {B_r : ℕ → (X ≃L[ℝ] X)} {B_neg_r : X ≃L[ℝ] X} {P_pos : ℕ → (X →L[ℝ] X)} {P₀ : X →L[ℝ] X}
    {Kp ap lp Kd an ln : ℝ} (hd_pos : HasNatStrongExpDichotomyWith S B_r P_pos Kp ap lp)
    (hP0 : P_pos 0 = P₀) (hd_neg : HasSeqStrongExpDichotomyWith (fun _ ↦ .ambient ℝ X)
      (fun _ ↦ B_neg_r) (fun _ ↦ P₀) Kd an ln) :
    HasSeqStrongExpDichotomy (extendNatNormSeq S)
      (fun k : ℤ ↦ if 0 ≤ k then B_r k.toNat else B_neg_r) := by
  obtain ⟨hKp, hlp, hlep, hIdem_p, hInter_p, hDec_p, hGr_p⟩ :=
    hasNatStrongExpDichotomyWith_iff.mp hd_pos
  obtain ⟨hKd, hln, _, _, hInter_n, hDec_n, hGr_n⟩ := hasSeqStrongExpDichotomyWith_iff.mp hd_neg
  let S' := extendNatNormSeq S
  let A : ℤ → (X ≃L[ℝ] X) := fun k ↦ if 0 ≤ k then B_r k.toNat else B_neg_r
  let P : ℤ → (X →L[ℝ] X) := fun k ↦ if 0 ≤ k then P_pos k.toNat else P₀
  obtain ⟨c₁, hc₁, c₂, _, hbd₀⟩ := ModuleNorm.isEquivToNorm_iff.mp hS0
  let C_eq : ℝ := max 1 (max c₂ c₁⁻¹); have hC : 0 < C_eq := lt_max_of_lt_left zero_lt_one
  have hS'_neg {k : ℤ} (hk : k ≤ 0) (z : X) : ‖z‖ ≤ C_eq * S' k z ∧ S' k z ≤ C_eq * ‖z‖ := by
    dsimp only [S']; rcases lt_or_eq_of_le hk with hlt | rfl
    · rw [extendNatNormSeq_of_lt_zero S hlt, ModuleNorm.ambient_apply]
      exact ⟨by nlinarith [le_max_left 1 (max c₂ c₁⁻¹), norm_nonneg z],
        by nlinarith [le_max_left 1 (max c₂ c₁⁻¹), norm_nonneg z]⟩
    · rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, extendNatNormSeq_coe]
      exact ⟨((le_inv_mul_iff₀ hc₁).mpr (hbd₀ z).1).trans (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) ((S 0).apply_nonneg z)),
        ((hbd₀ z).2).trans (mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg z))⟩
  let M : ℝ := max Kp (C_eq ^ 2 * Kd); have hM : 0 < M := lt_max_of_lt_left hKp
  let K : ℝ := max M (M * M); have hK : 0 < K := lt_max_of_lt_left hM
  let lam : ℝ := min lp ln; let a : ℝ := max ap an
  have hP_nonpos {k : ℤ} (hk : k ≤ 0) : P k = P₀ := by
    rcases lt_or_eq_of_le hk with hlt | rfl <;> [simp [P, not_le.mpr hlt]; simp [P, hP0]]
  have hIdem (k : ℤ) : IsIdempotentElem (P k) := by
    dsimp only [P]; split_ifs; exacts [hIdem_p _, hP0 ▸ hIdem_p 0]
  have hInter (k : ℤ) : (A k : X →L[ℝ] X).comp (P k) = (P (k + 1)).comp (A k : X →L[ℝ] X) := by
    by_cases hk : 0 ≤ k
    · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hk; rw [show (j : ℤ) + 1 = ↑(j + 1) by omega]
      simp only [A, P, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]; exact hInter_p j
    · rw [hP_nonpos (not_le.mp hk).le, hP_nonpos (by omega : k + 1 ≤ 0)]
      simpa [A, hk] using hInter_n 0
  let Q : ℤ → (X →L[ℝ] X) := fun k ↦ .id ℝ X - P k
  have hP_id (k : ℤ) (x : X) : P k (P k x) = P k x := DFunLike.congr_fun (hIdem k) x
  have hQ_id (k : ℤ) (x : X) : Q k (Q k x) = Q k x := by simp [Q, sub_apply, map_sub, hP_id k x]
  have hQ_inter (k : ℤ) : (A k : X →L[ℝ] X).comp (Q k) = (Q (k + 1)).comp (A k : X →L[ℝ] X) := by
    simp [Q, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, hInter k]
  have hcoc_p := intCocycle_eq_natCocycle_of_nonneg A B_r (fun k ↦ by simp [A])
  have hcoc_n {p q : ℤ} (hp : p ≤ 0) (hq : q ≤ 0) := intCocycle_congr_of_lt_zero (A₁ := A)
    (A₂ := fun _ ↦ B_neg_r) (fun k hk ↦ by simp [A, not_le.mpr hk]) hp hq
  let distZ (p q : ℤ) : ℝ := |(p : ℝ) - q|
  have hd_le {m n : ℤ} (hnm : n ≤ m) : distZ m n = (m : ℝ) - n ∧ distZ n m = (m : ℝ) - n :=
    have h0 : 0 ≤ (m : ℝ) - n := sub_nonneg.mpr (Int.cast_le.mpr hnm)
    ⟨abs_of_nonneg h0, (abs_sub_comm _ _).trans (abs_of_nonneg h0)⟩
  have hrel {K₀ μ₀ μ d : ℝ} {p q : ℤ} {x y : X} (hd : 0 ≤ d) (hK₀ : K₀ ≤ M) (hμ : μ₀ ≤ μ)
      (hy : S' p y ≤ K₀ * Real.exp (μ₀ * d) * S' q x) : S' p y ≤ M * Real.exp (μ * d) * S' q x :=
    hy.trans (mul_le_mul_of_nonneg_right (mul_le_mul hK₀
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hμ hd)) (Real.exp_pos _).le hM.le)
      ((S' q).apply_nonneg x))
  have hglue {L : ℤ → (X →L[ℝ] X)} (hLid : ∀ k x, L k (L k x) = L k x)
      (hLin : ∀ k, (A k : X →L[ℝ] X).comp (L k) = (L (k + 1)).comp (A k : X →L[ℝ] X))
      {μp μn μ : ℝ} (hμp : μp ≤ μ) (hμn : μn ≤ μ) {R : ℤ → ℤ → Prop}
      (hR0 : ∀ {p q}, R p q → ¬ ((0 ≤ p ∧ 0 ≤ q) ∨ (p ≤ 0 ∧ q ≤ 0)) → R p 0 ∧ R 0 q)
      (hp : ∀ kp kq : ℕ, R kp kq → ∀ z,
        S kp (natCocycle B_r kp kq (L kq z)) ≤ Kp * Real.exp (μp * distZ kp kq) * S kq z)
      (hn : ∀ p q : ℤ, R p q → p ≤ 0 → q ≤ 0 → ∀ z,
        ‖intCocycle (fun _ ↦ B_neg_r) p q (L q z)‖ ≤ Kd * Real.exp (μn * distZ p q) * ‖z‖)
      {p q : ℤ} (hR : R p q) (x : X) :
      S' p (intCocycle A p q (L q x)) ≤ K * Real.exp (μ * distZ p q) * S' q x := by
    have hloc {p q : ℤ} (hR : R p q) (hs : (0 ≤ p ∧ 0 ≤ q) ∨ (p ≤ 0 ∧ q ≤ 0)) (z : X) :
        S' p (intCocycle A p q (L q z)) ≤ M * Real.exp (μ * distZ p q) * S' q z := by
      rcases hs with ⟨hp0, hq0⟩ | ⟨hp0, hq0⟩
      · obtain ⟨kp, rfl⟩ := Int.eq_ofNat_of_zero_le hp0
        obtain ⟨kq, rfl⟩ := Int.eq_ofNat_of_zero_le hq0
        exact hrel (abs_nonneg _) (le_max_left _ _) hμp (by simpa [S', hcoc_p] using hp kp kq hR z)
      · rw [hcoc_n hp0 hq0]; exact hrel (abs_nonneg _) (le_max_right _ _) hμn
          (((hS'_neg hp0 _).2.trans (mul_le_mul_of_nonneg_left ((hn p q hR hp0 hq0 z).trans
            (mul_le_mul_of_nonneg_left (hS'_neg hq0 z).1 (by positivity))) hC.le)).trans_eq
            (by ring))
    by_cases hsame : (0 ≤ p ∧ 0 ≤ q) ∨ (p ≤ 0 ∧ q ≤ 0)
    · exact (hloc hR hsame x).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le) ((S' q).apply_nonneg x))
    · obtain ⟨hR1, hR2⟩ := hR0 hR hsame
      have hd : distZ p 0 + distZ 0 q = distZ p q := by
        dsimp [distZ]; simp only [← Int.cast_sub, ← Int.cast_abs, ← Int.cast_add, Int.abs_eq_natAbs]
        exact congrArg Int.cast (by omega)
      have heq := intCocycle_proj_apply hLin 0 q (L q x); rw [hLid q x] at heq
      rw [← intCocycle_comp_apply A p 0 q, heq]
      exact (((hloc hR1 (by omega) _).trans (mul_le_mul_of_nonneg_left (hloc hR2 (by omega) x)
        (by positivity))).trans_eq (by
          rw [show M * Real.exp (μ * distZ p 0) * (M * Real.exp (μ * distZ 0 q) * S' q x) =
            (M * M) * (Real.exp (μ * distZ p 0) * Real.exp (μ * distZ 0 q)) * S' q x by ring,
            ← Real.exp_add, ← mul_add, hd])).trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
              ((S' q).apply_nonneg x))
  exact hasSeqStrongExpDichotomy_iff.mpr ⟨P, K, a, lam, hasSeqStrongExpDichotomyWith_iff.mpr
    ⟨hK, lt_min hlp hln, (min_le_left _ _).trans (hlep.trans (le_max_left _ _)), hIdem, hInter,
      fun m n hnm ↦ ⟨fun x ↦ (hd_le hnm).1 ▸ hglue hP_id hInter (neg_le_neg (min_le_left _ _))
          (neg_le_neg (min_le_right _ _)) (R := fun p q ↦ q ≤ p)
          (fun {_ _} _ _ ↦ ⟨by omega, by omega⟩)
          (fun kp kq h z ↦ by rw [(hd_le h).1]; simpa [P] using (hDec_p kp kq (by omega)).1 z)
          (fun p q h hp0 _ z ↦ by
            rw [(hd_le h).1, hP_nonpos (h.trans hp0)]; exact (hDec_n p q h).1 z) hnm x,
        fun x ↦ (hd_le hnm).2 ▸ hglue hQ_id hQ_inter (neg_le_neg (min_le_left _ _))
          (neg_le_neg (min_le_right _ _)) (R := fun p q ↦ p ≤ q)
          (fun {_ _} _ _ ↦ ⟨by omega, by omega⟩)
          (fun kp kq h z ↦ by rw [(hd_le h).2]; simpa [Q, P] using (hDec_p kq kp (by omega)).2 z)
          (fun p q h _ hq0 z ↦ by
            dsimp [Q]; rw [(hd_le h).2, hP_nonpos hq0]; exact (hDec_n q p h).2 z) hnm x⟩,
      fun m n hnm ↦ ⟨fun x ↦ (hd_le hnm).1 ▸ hglue (L := fun _ ↦ .id ℝ X) (fun _ _ ↦ rfl)
          (fun _ ↦ rfl) (le_max_left _ _) (le_max_right _ _) (R := fun p q ↦ q ≤ p)
          (fun {_ _} _ _ ↦ ⟨by omega, by omega⟩)
          (fun kp kq h z ↦ by rw [(hd_le h).1]; exact (hGr_p kp kq (by omega)).1 z)
          (fun p q h _ _ z ↦ by rw [(hd_le h).1]; exact (hGr_n p q h).1 z) hnm x,
        fun x ↦ (hd_le hnm).2 ▸ hglue (L := fun _ ↦ .id ℝ X) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
          (le_max_left _ _) (le_max_right _ _) (R := fun p q ↦ p ≤ q)
          (fun {_ _} _ _ ↦ ⟨by omega, by omega⟩)
          (fun kp kq h z ↦ by rw [(hd_le h).2]; exact (hGr_p kq kp (by omega)).2 z)
          (fun p q h _ _ z ↦ by rw [(hd_le h).2]; exact (hGr_n q p h).2 z) hnm x⟩⟩⟩
end NormAndPerturbationExtension

section GapGeometry
variable {r : ℕ} {a b : Fin r → ℝ}
private def spectralGapSet (a b : Fin r → ℝ) (m : Fin (r + 1)) : Set ℝ :=
  {x : ℝ | (if hm0 : m.val = 0 then 0 else b ⟨m.val - 1, by omega⟩) < x ∧
    ∀ hmr : m.val < r, x < a ⟨m.val, hmr⟩}
private noncomputable def spectralGapPoint (hr : 1 ≤ r) (a b : Fin r → ℝ) (a₀ : ℝ)
    (m : Fin (r + 1)) : ℝ :=
  if hm0 : m.val = 0 then min (a ⟨0, hr⟩ / 2) (Real.exp (-a₀) / 2)
  else if hmr : m.val < r then (b ⟨m.val - 1, by omega⟩ + a ⟨m.val, hmr⟩) / 2
  else max (b ⟨r - 1, by omega⟩ + 1) (Real.exp a₀ + 1)
private lemma spectralGapPoint_mem (hr : 1 ≤ r) (hab : ∀ i, 0 < a i ∧ a i ≤ b i)
    (hsep : ∀ i j, i < j → b i < a j) (a₀ : ℝ) (m : Fin (r + 1)) :
    spectralGapPoint hr a b a₀ m ∈ spectralGapSet a b m := by
  change _ ∧ _; dsimp only [spectralGapPoint]; split_ifs with hm0 hmr
  · refine ⟨lt_min (half_pos (hab ⟨0, hr⟩).1) (half_pos (Real.exp_pos _)), fun hmr' ↦ ?_⟩
    rw [show (⟨m.val, hmr'⟩ : Fin r) = ⟨0, hr⟩ from Fin.ext hm0]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self (hab ⟨0, hr⟩).1)
  · have := hsep ⟨m.val - 1, by omega⟩ ⟨m.val, hmr⟩ (by change m.val - 1 < m.val; omega)
    exact ⟨by linarith, fun _ ↦ by linarith⟩
  · have heq : (⟨m.val - 1, by omega⟩ : Fin r) = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    exact ⟨heq.symm ▸ lt_of_lt_of_le (by linarith) (le_max_left _ _), fun h ↦ (hmr h).elim⟩
private lemma gap_lt_or_gt (hab : ∀ i, 0 < a i ∧ a i ≤ b i) (hsep : ∀ i j, i < j → b i < a j)
    {m : Fin (r + 1)} {x : ℝ} (hx : x ∈ spectralGapSet a b m) (i : Fin r) :
    (i.val < m.val → b i < x) ∧ (¬ i.val < m.val → x < a i) := by
  have ha_m : Monotone a := fun p q hpq ↦
    hpq.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ (hab p).2.trans (hsep p q hlt).le
  have hb_m : Monotone b := fun p q hpq ↦
    hpq.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ (hsep p q hlt).le.trans (hab q).2
  refine ⟨fun him ↦ (hb_m (show i ≤ ⟨m.val - 1, by omega⟩ by
      change i.val ≤ m.val - 1; omega)).trans_lt (by simpa [show m.val ≠ 0 by omega] using hx.1),
    fun hnim ↦ (hx.2 (by omega)).trans_le
      (ha_m (show (⟨m.val, by omega⟩ : Fin r) ≤ i by change m.val ≤ i.val; omega))⟩
private lemma pos_and_notMem_of_mem_spectralGapSet (hab : ∀ i, 0 < a i ∧ a i ≤ b i)
    (hsep : ∀ i j, i < j → b i < a j) {m : Fin (r + 1)} {x : ℝ} (hx : x ∈ spectralGapSet a b m) :
    0 < x ∧ x ∉ ⋃ i : Fin r, Icc (a i) (b i) := by
  refine ⟨?_, fun hmem ↦ ?_⟩
  · by_cases hm0 : m.val = 0; · simpa [hm0] using hx.1
    · linarith [(hab ⟨m.val - 1, by omega⟩).1, (hab ⟨m.val - 1, by omega⟩).2,
        show b ⟨m.val - 1, by omega⟩ < x by simpa [hm0] using hx.1]
  · obtain ⟨i, ha_le, hb_le⟩ := mem_iUnion.mp hmem; have h := gap_lt_or_gt hab hsep hx i
    by_cases him : i.val < m.val <;> [linarith [h.1 him]; linarith [h.2 him]]
private lemma ordConnected_spectralGapSet (a b : Fin r → ℝ) (m : Fin (r + 1)) :
    OrdConnected (spectralGapSet a b m) :=
  ⟨fun _ hx _ hy _ hz ↦ ⟨hx.1.trans_le hz.1, fun hmr ↦ hz.2.trans_lt (hy.2 hmr)⟩⟩
private lemma lt_of_mem_spectralGapSet (hab : ∀ i, 0 < a i ∧ a i ≤ b i)
    (hsep : ∀ i j, i < j → b i < a j) {m₁ m₂ : Fin (r + 1)} (hlt : m₁ < m₂) {x y : ℝ}
    (hx : x ∈ spectralGapSet a b m₁) (hy : y ∈ spectralGapSet a b m₂) : x < y :=
  let i : Fin r := ⟨m₁.val, by omega⟩
  by linarith [(hab i).2, (gap_lt_or_gt hab hsep hx i).2 (lt_irrefl _),
      (gap_lt_or_gt hab hsep hy i).1 hlt]
private lemma exists_mem_spectralGapSet (hr : 1 ≤ r) {x : ℝ} (hx0 : 0 < x)
    (hnot : x ∉ ⋃ i : Fin r, Icc (a i) (b i)) : ∃ m : Fin (r + 1), x ∈ spectralGapSet a b m := by
  classical let s := Finset.univ.filter (fun i : Fin r ↦ x ≤ b i)
  by_cases hs : s.Nonempty
  · let i₀ := s.min' hs; have hi₀ : x ≤ b i₀ := (Finset.mem_filter.mp (s.min'_mem hs)).2
    refine ⟨i₀.castSucc, ?_, fun _ ↦ not_le.mp fun hge ↦ hnot (mem_iUnion.mpr ⟨i₀, hge, hi₀⟩)⟩
    rcases eq_or_ne i₀.val 0 with h0 | h0; · simp [h0, hx0]
    simp only [Fin.val_castSucc, h0, ↓reduceDIte]; exact not_le.mp fun hle ↦ not_lt_of_ge
      (s.min'_le ⟨i₀.val - 1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
      (by change i₀.val - 1 < i₀.val; omega)
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    refine ⟨Fin.last r, ?_, fun hmr ↦ (lt_irrefl r hmr).elim⟩
    simp only [Fin.val_last, show r ≠ 0 by omega, ↓reduceDIte]; exact not_le.mp fun hle ↦
      Finset.notMem_empty (⟨r - 1, by omega⟩ : Fin r)
        (by rw [← hs]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
end GapGeometry

section SpectralProjections
section Normed
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {r : ℕ}
private lemma partialSum_bandProj {P_orth : Fin (r + 1) → (X →L[ℝ] X)}
    (hP0 : P_orth 0 = 0) (m : Fin (r + 1)) :
    (∑ i : Fin r, (if i.val < m.val then (1 : ℝ) else 0) • (P_orth i.succ - P_orth i.castSucc)) =
      P_orth m := by
  refine Fin.induction (by simp [hP0]) (fun k ih ↦ ?_) m
  have hsplit (i : Fin r) : (if i.val < k.succ.val then (1 : ℝ) else 0) =
      (if i.val < k.castSucc.val then 1 else 0) + (if i = k then 1 else 0) := by
    rcases i with ⟨iv, hi⟩; rcases k with ⟨kv, hk⟩
    change (if iv < kv + 1 then (1 : ℝ) else 0) = (if iv < kv then 1 else 0) +
      (if (⟨iv, hi⟩ : Fin r) = ⟨kv, hk⟩ then 1 else 0)
    simp only [Fin.mk.injEq]; split_ifs <;> first | omega | norm_num
  simp only [hsplit, add_smul, Finset.sum_add_distrib, ih]
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; abel
private lemma bandProj_comp_bandProj {P_orth : Fin (r + 1) → (X →L[ℝ] X)}
    (hcomp : ∀ m₁ m₂, P_orth m₁ ∘L P_orth m₂ = P_orth (min m₁ m₂)) (i j : Fin r) :
    (P_orth i.succ - P_orth i.castSucc) ∘L (P_orth j.succ - P_orth j.castSucc) =
      if i = j then P_orth i.succ - P_orth i.castSucc else 0 := by
  simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, hcomp]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [hij.ne, ↓reduceIte, min_eq_left (Fin.succ_le_succ_iff.mpr hij.le),
      min_eq_left (show i.succ ≤ j.castSucc from hij),
      min_eq_left (i.castSucc_lt_succ.le.trans (Fin.succ_le_succ_iff.mpr hij.le)),
      min_eq_left (Fin.castSucc_le_castSucc_iff.mpr hij.le)]; abel
  · simp only [↓reduceIte, min_self, min_eq_right i.castSucc_lt_succ.le,
      min_eq_left i.castSucc_lt_succ.le]; abel
  · simp only [hji.ne', ↓reduceIte, min_eq_right (Fin.succ_le_succ_iff.mpr hji.le),
      min_eq_right (j.castSucc_lt_succ.le.trans (Fin.succ_le_succ_iff.mpr hji.le)),
      min_eq_right (show j.succ ≤ i.castSucc from hji),
      min_eq_right (Fin.castSucc_le_castSucc_iff.mpr hji.le)]; abel
private lemma spectralSum_comp {Q : Fin r → (X →L[ℝ] X)}
    (hQ : ∀ i j, Q i ∘L Q j = if i = j then Q i else 0) (w₁ w₂ : Fin r → ℝ) :
    (∑ i, w₁ i • Q i) ∘L (∑ j, w₂ j • Q j) = ∑ i, (w₁ i * w₂ i) • Q i := by
  ext x; simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply, map_sum, map_smul,
    Finset.smul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_) (by simp)).trans ?_
  · have hij := DFunLike.congr_fun (hQ i j) x
    simp only [ContinuousLinearMap.comp_apply, hji.symm, ↓reduceIte, zero_apply] at hij; simp [hij]
  · have hii := DFunLike.congr_fun (hQ i i) x
    simp only [ContinuousLinearMap.comp_apply, ↓reduceIte] at hii; rw [hii, smul_smul, mul_comm]
private noncomputable def spectralDiagCLE {Q : Fin r → (X →L[ℝ] X)} (hsum : ∑ i, Q i = .id ℝ X)
    (hQ : ∀ i j, Q i ∘L Q j = if i = j then Q i else 0) {a : Fin r → ℝ} (ha : ∀ i, 0 < a i) :
    X ≃L[ℝ] X :=
  have hinv {u v : Fin r → ℝ} (huv : ∀ i, u i * v i = 1) (x : X) :
      (∑ i, u i • Q i) ((∑ j, v j • Q j) x) = x := by
    have h1 : (∑ i, (u i * v i) • Q i) = .id ℝ X :=
      (Finset.sum_congr rfl fun i _ ↦ by rw [huv i, one_smul]).trans hsum
    simpa only [ContinuousLinearMap.comp_apply, h1, ContinuousLinearMap.id_apply] using
      DFunLike.congr_fun (spectralSum_comp hQ u v) x
  ContinuousLinearEquiv.equivOfInverse (∑ i, a i • Q i) (∑ i, (a i)⁻¹ • Q i)
    (hinv fun i ↦ inv_mul_cancel₀ (ha i).ne') (hinv fun i ↦ mul_inv_cancel₀ (ha i).ne')
private lemma intCocycle_spectralDiagCLE {Q : Fin r → (X →L[ℝ] X)} (hsum : ∑ i, Q i = .id ℝ X)
    (hQ : ∀ i j, Q i ∘L Q j = if i = j then Q i else 0) {a : Fin r → ℝ} (ha : ∀ i, 0 < a i)
    (m n : ℤ) (x : X) :
    intCocycle (fun _ : ℤ ↦ spectralDiagCLE hsum hQ ha) m n x = ∑ i, (a i) ^ (m - n) • Q i x := by
  let B₀ := spectralDiagCLE hsum hQ ha
  have hbwd (p q : ℤ) (z : X) :
      intCocycle (fun _ ↦ B₀) (p - 1) q z = B₀.symm (intCocycle (fun _ ↦ B₀) p q z) := by
    have h := intCocycle_add_one_left (fun _ ↦ B₀) (p - 1) q z; rw [sub_add_cancel] at h
    exact (B₀.symm_apply_apply _).symm.trans (congrArg B₀.symm h).symm
  suffices ∀ d : ℤ, intCocycle (fun _ ↦ B₀) (n + d) n x = ∑ i, (a i) ^ d • Q i x by
    simpa [add_sub_cancel] using this (m - n)
  refine fun d ↦ Int.induction_on d (by simpa [sum_apply] using (DFunLike.congr_fun hsum x).symm)
    (fun k ih ↦ ?_) (fun k ih ↦ ?_)
  · rw [show n + (↑k + 1) = (n + ↑k) + 1 by omega, intCocycle_add_one_left, ih]
    have hmul := DFunLike.congr_fun (spectralSum_comp hQ a (fun i ↦ (a i) ^ (k : ℤ))) x
    change (∑ i, a i • Q i) _ = _; simp only [ContinuousLinearMap.comp_apply, sum_apply,
      smul_apply] at hmul ⊢
    exact hmul.trans (Finset.sum_congr rfl fun i _ ↦ by
      rw [mul_comm (a i), ← zpow_add_one₀ (ha i).ne'])
  · rw [show n + (-↑k - 1) = (n + -↑k) - 1 by omega, hbwd, ih]
    have hmul := DFunLike.congr_fun
      (spectralSum_comp hQ (fun i ↦ (a i)⁻¹) (fun i ↦ (a i) ^ (-(k : ℤ)))) x
    change (∑ i, (a i)⁻¹ • Q i) _ = _; simp only [ContinuousLinearMap.comp_apply, sum_apply,
      smul_apply] at hmul ⊢
    exact hmul.trans (Finset.sum_congr rfl fun i _ ↦ by
      rw [mul_comm (a i)⁻¹, ← zpow_sub_one₀ (ha i).ne'])
private lemma spectralDiagCLE_est (hr : 1 ≤ r) {Q : Fin r → (X →L[ℝ] X)}
    (hsum : ∑ i, Q i = .id ℝ X) (hQ : ∀ i j, Q i ∘L Q j = if i = j then Q i else 0)
    (hQ_norm : ∀ i x, ‖Q i x‖ ≤ 2 * ‖x‖) {w : Fin r → ℝ} (hw : ∀ i, 0 < w i) (hne : ∀ i, w i ≠ 1) :
    ∃ K a_gr lam : ℝ, HasSeqStrongExpDichotomyWith (fun _ ↦ .ambient ℝ X)
      (fun _ ↦ spectralDiagCLE hsum hQ hw)
      (fun _ ↦ ∑ i, (if w i < 1 then (1 : ℝ) else 0) • Q i) K a_gr lam := by
  let P_sub : X →L[ℝ] X := ∑ i, (if w i < 1 then (1 : ℝ) else 0) • Q i
  let B_r : X ≃L[ℝ] X := spectralDiagCLE hsum hQ hw
  have hne_fin : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  let μ : Fin r → ℝ := fun i ↦ Real.log (w i)
  have hμ_neg {i : Fin r} (hi : w i < 1) : μ i < 0 := Real.log_neg (hw i) hi
  have hμ_pos {i : Fin r} (hi : ¬ w i < 1) : 0 < μ i :=
    Real.log_pos (lt_of_le_of_ne (not_lt.mp hi) (hne i).symm)
  let lam : ℝ := Finset.univ.inf' hne_fin (fun i ↦ |μ i|)
  let a_gr : ℝ := Finset.univ.sup' hne_fin (fun i ↦ |μ i|)
  have hlam : 0 < lam := (Finset.lt_inf'_iff hne_fin).mpr fun i _ ↦ by
    by_cases hi : w i < 1; exacts [abs_pos.mpr (hμ_neg hi).ne, abs_pos.mpr (hμ_pos hi).ne']
  have hle_la : lam ≤ a_gr := (Finset.inf'_le (fun i ↦ |μ i|) (Finset.mem_univ ⟨0, hr⟩)).trans
    (Finset.le_sup' (fun i ↦ |μ i|) (Finset.mem_univ ⟨0, hr⟩))
  let K : ℝ := 2 * (r : ℝ); have hK : 0 < K := mul_pos zero_lt_two (Nat.cast_pos.mpr hr)
  have hbd_e {c : Fin r → ℝ} {p q : ℤ} {e : ℝ}
      (hc : ∀ i, c i = 0 ∨ (c i = 1 ∧ μ i * ((p : ℝ) - q) ≤ e)) (x : X) :
      ‖intCocycle (fun _ ↦ B_r) p q ((∑ j, c j • Q j) x)‖ ≤ K * Real.exp e * ‖x‖ := by
    have hcoc : intCocycle (fun _ ↦ B_r) p q ((∑ j, c j • Q j) x) =
        ∑ i, (Real.exp (μ i * (p - q : ℤ)) * c i) • Q i x := by
      rw [intCocycle_spectralDiagCLE]
      have h := DFunLike.congr_fun (spectralSum_comp hQ (fun i ↦ (w i) ^ (p - q)) c) x
      simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply] at h ⊢
      exact h.trans (Finset.sum_congr rfl fun i _ ↦ by
        rw [← Real.rpow_intCast, Real.rpow_def_of_pos (hw i)])
    have hst : ∑ i : Fin r, ‖(Real.exp (μ i * (p - q : ℤ)) * c i) • Q i x‖ ≤
        ∑ _i : Fin r, Real.exp e * (2 * ‖x‖) := Finset.sum_le_sum fun i _ ↦ by
      rw [norm_smul, Real.norm_eq_abs]; refine mul_le_mul ?_ (hQ_norm i x) (norm_nonneg _)
        (Real.exp_pos _).le
      rcases hc i with h0 | ⟨h1, hle⟩; · simp [h0, (Real.exp_pos _).le]
      rw [h1, mul_one, abs_of_pos (Real.exp_pos _), Int.cast_sub]; exact Real.exp_le_exp.mpr hle
    rw [hcoc]; exact (norm_sum_le _ _).trans (hst.trans_eq (by simp [K]; ring))
  have hIdem : IsIdempotentElem P_sub :=
    (spectralSum_comp hQ _ _).trans (Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp)
  have hInter : (B_r : X →L[ℝ] X).comp P_sub = P_sub.comp (B_r : X →L[ℝ] X) := by
    change (∑ i, w i • Q i) ∘L P_sub = P_sub ∘L (∑ i, w i • Q i)
    rw [spectralSum_comp hQ, spectralSum_comp hQ]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]
  have hd_le {m n : ℤ} (hnm : n ≤ m) : 0 ≤ (m : ℝ) - n := sub_nonneg.mpr (Int.cast_le.mpr hnm)
  have hlam_le (i : Fin r) : lam ≤ |μ i| := Finset.inf'_le (fun j ↦ |μ j|) (Finset.mem_univ i)
  have hle_agr (i : Fin r) : |μ i| ≤ a_gr := Finset.le_sup' (fun j ↦ |μ j|) (Finset.mem_univ i)
  have hid_x (x : X) : x = (∑ j : Fin r, (1 : ℝ) • Q j) x := by
    simpa [one_smul] using (DFunLike.congr_fun hsum x).symm
  refine ⟨K, a_gr, lam, hasSeqStrongExpDichotomyWith_iff.mpr ⟨hK, hlam, hle_la,
    fun _ ↦ hIdem, fun _ ↦ hInter, fun m n hnm ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩,
    fun m n hnm ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩⟩⟩ <;> simp only [ModuleNorm.ambient_apply]
  · exact hbd_e (fun i ↦ by split_ifs with hi; exacts [.inr ⟨rfl,
      by nlinarith [abs_of_neg (hμ_neg hi), hlam_le i, hd_le hnm]⟩, .inl rfl]) x
  · rw [show .id ℝ X - P_sub = ∑ j, (if w j < 1 then (0 : ℝ) else 1) • Q j by
      rw [← hsum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by
        split_ifs <;> simp]
    exact hbd_e (fun i ↦ by split_ifs with hi; exacts [.inl rfl, .inr ⟨rfl,
      by nlinarith [abs_of_pos (hμ_pos hi), hlam_le i, hd_le hnm]⟩]) x
  · conv_lhs => rw [hid_x x]
    exact hbd_e (fun i ↦ .inr ⟨rfl, by nlinarith [le_abs_self (μ i), hle_agr i, hd_le hnm]⟩) x
  · conv_lhs => rw [hid_x x]
    exact hbd_e (fun i ↦ .inr ⟨rfl, by nlinarith [neg_le_abs (μ i), hle_agr i, hd_le hnm]⟩) x
end Normed
private lemma starProjection_comp_of_mono {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {r : ℕ} {W : Fin (r + 1) → Submodule ℝ X} [∀ m, (W m).HasOrthogonalProjection]
    (hmono : Monotone W) (m₁ m₂ : Fin (r + 1)) :
    (W m₁).starProjection ∘L (W m₂).starProjection = (W (min m₁ m₂)).starProjection := by
  rcases le_total m₁ m₂ with hle | hge
  · rw [min_eq_left hle]; exact Submodule.starProjection_comp_starProjection_of_le (hmono hle)
  · rw [min_eq_right hge]; ext x
    exact (W m₁).starProjection_eq_self_iff.mpr (hmono hge ((W m₂).starProjection_apply_mem x))
end SpectralProjections

/-- Hilbert-space two-sided spectral extension (`main.tex:607-653, 1090`). -/
theorem exists_twoSided_hilbert_extension {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (S : ℕ → ModuleNorm ℝ X) (hS : ∀ n : ℕ, (S n).IsEquivToNorm)
    (B : ℕ → (X ≃L[ℝ] X)) (hbg : HasNatExpGrowth S B) {r : ℕ} (hr : 1 ≤ r) {a b : Fin r → ℝ}
    (hab : ∀ i : Fin r, 0 < a i ∧ a i ≤ b i) (hsep : ∀ i j : Fin r, i < j → b i < a j)
    (hspec : natExpDichotomySpectrum S B = ⋃ i : Fin r, Icc (a i) (b i)) :
    ∃ B' : ℤ → (X ≃L[ℝ] X), (∀ n : ℕ, B' (n : ℤ) = B n) ∧
      seqExpDichotomySpectrum (extendNatNormSeq S) B' = natExpDichotomySpectrum S B ∧
      (HasNatStrongExpDichotomy S B → HasSeqStrongExpDichotomy (extendNatNormSeq S) B') := by
  obtain ⟨K₀, a₀, hbg₀⟩ := hasNatExpGrowth_iff.mp hbg
  let c := spectralGapPoint hr a b a₀; have hc_mem := spectralGapPoint_mem hr hab hsep a₀
  have hc_pos_not : ∀ m, 0 < c m ∧ c m ∉ natExpDichotomySpectrum S B := fun m ↦
    let ⟨hp, hn⟩ := pos_and_notMem_of_mem_spectralGapSet hab hsep (hc_mem m); ⟨hp, hspec ▸ hn⟩
  let W : Fin (r + 1) → Submodule ℝ X := fun m ↦ natStableSubspace S B (c m) 0
  have : ∀ m, (W m).HasOrthogonalProjection := fun m ↦
    have := (isClosed_natStableSubspace (hc_pos_not m).1 (hc_pos_not m).2 0).completeSpace_coe
    Submodule.HasOrthogonalProjection.ofCompleteSpace (W m)
  have hW_mono : Monotone W := fun m₁ m₂ hle ↦
    hle.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ natStableSubspace_mono S B (hc_pos_not m₁).1
      (lt_of_mem_spectralGapSet hab hsep hlt (hc_mem m₁) (hc_mem m₂)).le 0
  have hW0 : W 0 = ⊥ := (notMem_natExpDichotomySpectrum_of_lt_exp_neg hbg₀ (hc_pos_not 0).1
    (lt_of_le_of_lt (min_le_right _ _) (half_lt_self (Real.exp_pos _)))).2 0
  have hWr : W (Fin.last r) = ⊤ := (notMem_natExpDichotomySpectrum_of_exp_lt hbg₀ (by
    dsimp [c, spectralGapPoint]; simp only [show r ≠ 0 by omega, lt_irrefl, ↓reduceDIte]
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _))).2 0
  have hW_gap (m : Fin (r + 1)) {r' : ℝ} (hr' : r' ∈ spectralGapSet a b m) :
      natStableSubspace S B r' 0 = W m := by
    have hdisj {x y : ℝ} (hx : x ∈ spectralGapSet a b m) (hy : y ∈ spectralGapSet a b m) :
        Disjoint (Icc x y) (natExpDichotomySpectrum S B) :=
      disjoint_left.mpr fun z hz hmem ↦ (pos_and_notMem_of_mem_spectralGapSet hab hsep
        ((ordConnected_spectralGapSet a b m).out hx hy hz)).2 (hspec ▸ hmem)
    rcases le_total r' (c m) with hle | hge
    · exact natStableSubspace_eq_of_disjoint_Icc
        (pos_and_notMem_of_mem_spectralGapSet hab hsep hr').1 hle (hdisj hr' (hc_mem m)) 0
    · exact (natStableSubspace_eq_of_disjoint_Icc (hc_pos_not m).1 hge
        (hdisj (hc_mem m) hr') 0).symm
  let P_orth : Fin (r + 1) → (X →L[ℝ] X) := fun m ↦ (W m).starProjection
  have hP0 : P_orth 0 = 0 := by
    ext x; exact (Submodule.mem_bot ℝ).mp (hW0 ▸ (W 0).starProjection_apply_mem x)
  have hPr : P_orth (Fin.last r) = .id ℝ X := by
    ext x; exact (W (Fin.last r)).starProjection_eq_self_iff.mpr (hWr ▸ trivial)
  let Q : Fin r → (X →L[ℝ] X) := fun i ↦ P_orth i.succ - P_orth i.castSucc
  have hQ_sum : ∑ i : Fin r, Q i = .id ℝ X := by
    simpa only [show ∀ i : Fin r, i.val < (Fin.last r).val from fun i ↦ i.isLt, ↓reduceIte,
      one_smul, hPr] using partialSum_bandProj hP0 (Fin.last r)
  have hQ_mul : ∀ i j, Q i ∘L Q j = if i = j then Q i else 0 :=
    bandProj_comp_bandProj (starProjection_comp_of_mono hW_mono)
  have hQ_norm (i : Fin r) (x : X) : ‖Q i x‖ ≤ 2 * ‖x‖ :=
    (norm_sub_le _ _).trans ((add_le_add ((W i.succ).norm_starProjection_apply_le x)
      ((W i.castSucc).norm_starProjection_apply_le x)).trans_eq (by ring))
  let B_neg : X ≃L[ℝ] X := spectralDiagCLE hQ_sum hQ_mul (fun i ↦ (hab i).1)
  let B' : ℤ → (X ≃L[ℝ] X) := fun n ↦ if 0 ≤ n then B n.toNat else B_neg
  have h_res {r' : ℝ} (hr' : 0 < r') (hnot : r' ∉ natExpDichotomySpectrum S B) :
      HasSeqStrongExpDichotomy (extendNatNormSeq S)
        (fun k ↦ scaleCLE r'⁻¹ (inv_ne_zero hr'.ne') (B' k)) := by
    obtain ⟨m₀, hm₀⟩ := exists_mem_spectralGapSet hr hr' (hspec ▸ hnot)
    obtain ⟨K_pos, a_pos, lam_pos, hdich_pos⟩ := hasNatStrongExpDichotomy_propagateNatProj_of_notMem
      (hS 0) hr' hnot (W m₀).isIdempotentElem_starProjection
      ((W m₀).range_starProjection.trans (hW_gap m₀ hm₀).symm)
    have hgap_iff (i : Fin r) : i.val < m₀.val ↔ a i / r' < 1 :=
      let h := gap_lt_or_gt hab hsep hm₀ i
      ⟨fun hi ↦ (div_lt_one hr').mpr ((hab i).2.trans_lt (h.1 hi)),
        fun hlt ↦ not_not.mp fun hni ↦ lt_asymm ((div_lt_one hr').mp hlt) (h.2 hni)⟩
    have hne1 (i : Fin r) : a i / r' ≠ 1 := by
      have h := gap_lt_or_gt hab hsep hm₀ i; by_cases hi : i.val < m₀.val
      exacts [((div_lt_one hr').mpr ((hab i).2.trans_lt (h.1 hi))).ne,
        ((one_lt_div hr').mpr (h.2 hi)).ne']
    have hw_r (i : Fin r) : 0 < a i / r' := div_pos (hab i).1 hr'
    obtain ⟨_, _, _, hd_neg⟩ := spectralDiagCLE_est hr hQ_sum hQ_mul hQ_norm hw_r hne1
    have hBs : scaleCLE r'⁻¹ (inv_ne_zero hr'.ne') B_neg = spectralDiagCLE hQ_sum hQ_mul hw_r := by
      ext x; change r'⁻¹ • (∑ i, a i • Q i) x = (∑ i, (a i / r') • Q i) x
      simp [sum_apply, smul_apply, Finset.smul_sum, smul_smul, div_eq_mul_inv, mul_comm]
    have hP_sub_eq : (∑ i : Fin r, (if a i / r' < 1 then (1 : ℝ) else 0) • Q i) = P_orth m₀ := by
      simpa only [← hgap_iff] using partialSum_bandProj hP0 m₀
    rw [← hBs, hP_sub_eq] at hd_neg
    rw [show (fun k : ℤ ↦ scaleCLE r'⁻¹ (inv_ne_zero hr'.ne') (B' k)) =
        fun k : ℤ ↦ if 0 ≤ k then scaleCLE r'⁻¹ (inv_ne_zero hr'.ne') (B k.toNat)
          else scaleCLE r'⁻¹ (inv_ne_zero hr'.ne') B_neg by funext k; dsimp [B']; split_ifs <;> rfl]
    exact glue_nat_and_neg_dichotomy (hS 0) hdich_pos (propagateNatProj_zero B (P_orth m₀)) hd_neg
  have hseq : seqExpDichotomySpectrum (extendNatNormSeq S) B' = natExpDichotomySpectrum S B := by
    ext τ; rw [mem_seqExpDichotomySpectrum_iff, mem_natExpDichotomySpectrum_iff]
    refine ⟨fun ⟨hτ, hnot_seq⟩ ↦ ⟨hτ, fun hd_nat ↦ hnot_seq (h_res hτ fun hmem ↦
      (mem_natExpDichotomySpectrum_iff.mp hmem).2 hd_nat)⟩,
      fun ⟨hτ, hnot_nat⟩ ↦ ⟨hτ, fun hd_seq ↦ hnot_nat ?_⟩⟩
    obtain ⟨P, K, a_d, lam, hd⟩ := hasSeqStrongExpDichotomy_iff.mp hd_seq
    obtain ⟨hK, hlam, hle, hIdem, hInter, hDec, hGr⟩ := hasSeqStrongExpDichotomyWith_iff.mp hd
    have hcoc := intCocycle_eq_natCocycle_of_nonneg
      (fun k ↦ scaleCLE τ⁻¹ (inv_ne_zero hτ.ne') (B' k))
      (fun k ↦ scaleCLE τ⁻¹ (inv_ne_zero hτ.ne') (B k)) (fun k ↦ by simp [B'])
    exact hasNatStrongExpDichotomy_iff.mpr ⟨fun n ↦ P (n : ℤ), K, a_d, lam,
      hasNatStrongExpDichotomyWith_iff.mpr ⟨hK, hlam, hle, fun n ↦ hIdem (n : ℤ), fun n ↦ by
          have hi := hInter (n : ℤ); rw [show (n : ℤ) + 1 = ↑(n + 1) by omega] at hi
          simpa [B'] using hi,
        fun m n hnm ↦ by simpa only [extendNatNormSeq_coe, hcoc, Int.cast_natCast] using
                           hDec m n (Nat.cast_le.mpr hnm),
        fun m n hnm ↦ by simpa only [extendNatNormSeq_coe, hcoc, Int.cast_natCast] using
                           hGr m n (Nat.cast_le.mpr hnm)⟩⟩
  refine ⟨B', fun n ↦ by simp [B'], hseq, fun hdich ↦ ?_⟩
  have h1 := h_res zero_lt_one (one_notMem_natExpDichotomySpectrum hdich)
  rwa [show (fun k ↦ scaleCLE (1 : ℝ)⁻¹ (inv_ne_zero one_ne_zero) (B' k)) = B' by
    funext k; ext x; simp] at h1
end HilbertSpectralExtension

/-! ### 4. One-sided smooth and differentiable/Hölder linearization -/

section OneSidedLinearization
private lemma band_intervals_of_isSpectralBandFamily {r k : ℕ} {a b : Fin r → ℝ}
    (hband : IsSpectralBandFamily r k a b) :
    1 ≤ r ∧ (∀ i : Fin r, 0 < a i ∧ a i ≤ b i) ∧ (∀ i j : Fin r, i < j → b i < a j) := by
  obtain ⟨hk_pos, hk_lt, ha0, hle, hsep, _, _⟩ := isSpectralBandFamily_iff.mp hband
  refine ⟨by omega, fun i ↦ ⟨?_, hle i⟩, hsep⟩
  rcases eq_or_lt_of_le (Nat.zero_le i.val) with hi0 | hi_pos
  · rwa [show i = ⟨0, by omega⟩ from Fin.ext hi0.symm]
  · exact (ha0.trans_le (hle ⟨0, by omega⟩)).trans
      (hsep ⟨0, by omega⟩ i (show (⟨0, by omega⟩ : Fin r) < i from hi_pos))

/-- One-sided nonautonomous `C^1` linearization on a real Hilbert space (Theorem 1,
`main.tex:567-600`, and Section 3.3, `main.tex:1090`). -/
theorem exists_nat_c1_linearization {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (S : ℕ → ModuleNorm ℝ X) (hS : ∀ n : ℕ, (S n).IsEquivToNorm)
    (B : ℕ → (X ≃L[ℝ] X)) (hdich : HasNatStrongExpDichotomy S B) {r k : ℕ} {a b : Fin r → ℝ}
    (hband : IsSpectralBandFamily r k a b) (hgap : HasSpectralBandGap r k a b)
    (hnarrow : HasNarrowSpectralBands r k a b)
    (hspec : natExpDichotomySpectrum S B = ⋃ i : Fin r, Icc (a i) (b i)) {L : ℝ} (hL : 0 < L) :
    ∃ η₀ > 0, ∀ {η : ℝ} {f : ℕ → X → X}, IsNatC11Perturbation S η L f → η ≤ η₀ →
      ∃ (h : ℕ → ContDiffDiffeomorph ℝ 1 X X) (M ρ : ℝ), 0 < M ∧ 0 < ρ ∧
        (∀ n : ℕ, h n 0 = 0 ∧ (h n).symm 0 = 0) ∧
        (∀ (n : ℕ) (v : X), h (n + 1) (B n v + f n v) = B n (h n v)) ∧
        (∀ (n : ℕ) (v z : X), S n v ≤ ρ →
          S n (fderiv ℝ (h n) v z) ≤ M * S n z ∧ S n (fderiv ℝ (h n).symm v z) ≤ M * S n z) := by
  obtain ⟨hr, hab, hsep⟩ := band_intervals_of_isSpectralBandFamily hband
  obtain ⟨B', hB'_coe, hspec', hdich_imp⟩ :=
    exists_twoSided_hilbert_extension S hS B hdich.hasNatExpGrowth hr hab hsep hspec
  have : IsEquivNormSeq (extendNatNormSeq S) := isEquivNormSeq_extendNatNormSeq hS
  obtain ⟨η₀, hη₀, hlin⟩ := exists_twoSided_c1_linearization (extendNatNormSeq S) B'
    (hdich_imp hdich) hband hgap hnarrow (hspec'.trans hspec) hL
  refine ⟨η₀, hη₀, fun {η f} hf hη ↦ ?_⟩
  obtain ⟨h, M, ρ, hM, hρ, h0, hconj, hderiv⟩ := hlin hf.extendNat hη
  refine ⟨fun n ↦ h (n : ℤ), M, ρ, hM, hρ, fun n ↦ h0 (n : ℤ), fun n v ↦ ?_,
    fun n v z hv ↦ by simpa only [extendNatNormSeq_coe] using hderiv n v z (by simpa using hv)⟩
  have hc := hconj (n : ℤ) v
  rwa [show ((n : ℤ) + 1) = ↑(n + 1) by omega, hB'_coe, extendNatPerturbation_coe] at hc

/-- Euclidean-space (`ℝ^d`) form of Theorem 1 (`\label{t0}`, `main.tex:567-600`). -/
theorem exists_nat_c1_linearization_euclidean {d : ℕ}
    (S : ℕ → ModuleNorm ℝ (EuclideanSpace ℝ (Fin d)))
    (B : ℕ → (EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)))
    (hdich : HasNatStrongExpDichotomy S B) {r k : ℕ} {a b : Fin r → ℝ}
    (hband : IsSpectralBandFamily r k a b) (hgap : HasSpectralBandGap r k a b)
    (hnarrow : HasNarrowSpectralBands r k a b)
    (hspec : natExpDichotomySpectrum S B = ⋃ i : Fin r, Icc (a i) (b i)) {L : ℝ} (hL : 0 < L) :
    ∃ η₀ > 0, ∀ {η : ℝ} {f : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
      IsNatC11Perturbation S η L f → η ≤ η₀ →
      ∃ (h : ℕ → ContDiffDiffeomorph ℝ 1 (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
        (M ρ : ℝ), 0 < M ∧ 0 < ρ ∧ (∀ n : ℕ, h n 0 = 0 ∧ (h n).symm 0 = 0) ∧
        (∀ n v, h (n + 1) (B n v + f n v) = B n (h n v)) ∧ (∀ n v z, S n v ≤ ρ →
          S n (fderiv ℝ (h n) v z) ≤ M * S n z ∧ S n (fderiv ℝ (h n).symm v z) ≤ M * S n z) :=
  exists_nat_c1_linearization S (fun n ↦ (S n).isEquivToNorm_of_finiteDimensional)
    B hdich hband hgap hnarrow hspec hL

/-- One-sided nonautonomous differentiable-at-`0` and locally `α₁`-Hölder linearization on a real
Hilbert space (Theorem 2, `main.tex:662-695, 1078-1091`, with `α₁ ≤ 1`). -/
theorem exists_nat_holder_diff_linearization {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (S : ℕ → ModuleNorm ℝ X)
    (hS : ∀ n : ℕ, (S n).IsEquivToNorm) (B : ℕ → (X ≃L[ℝ] X)) (hdich : HasNatStrongExpDichotomy S B)
    {r k : ℕ} (hk_pos : 1 ≤ k) (hk_lt : k < r) {a b : Fin r → ℝ}
    (hband : IsSpectralBandFamily r k a b) (hnarrow : HasNarrowSpectralBands r k a b)
    (hspec : natExpDichotomySpectrum S B = ⋃ i : Fin r, Icc (a i) (b i)) {α₁ : ℝ} (hα₁_pos : 0 < α₁)
    (hα₁_le_one : α₁ ≤ 1) (hα₁_lt : α₁ < spectralHolderBound r k hk_pos hk_lt a b) {L : ℝ}
    (hL : 0 < L) : ∃ η₀ > 0, ∀ {η : ℝ} {f : ℕ → X → X}, IsNatC11Perturbation S η L f → η ≤ η₀ →
      ∃ (h : ℕ → (X ≃ₜ X)) (L_hol ϱ ρ δ₀ : ℝ) (ω : ℝ → ℝ), 0 < L_hol ∧ 0 < ϱ ∧ ϱ < 1 ∧ 0 < ρ ∧
        0 < δ₀ ∧ (∀ s : ℝ, 0 ≤ ω s) ∧ MonotoneOn ω (Ici 0) ∧
        (ω =o[𝓝 0] (fun s : ℝ ↦ |s| ^ (1 + ϱ))) ∧ (∀ n : ℕ, h n 0 = 0 ∧ (h n).symm 0 = 0) ∧
        (∀ (n : ℕ) (v : X), h (n + 1) (B n v + f n v) = B n (h n v)) ∧
        (∀ n : ℕ, ((fun v : X ↦ S n (h n v - v)) =o[𝓝 0] (fun v : X ↦ (S n v) ^ (1 + ϱ))) ∧
          ((fun v : X ↦ S n ((h n).symm v - v)) =o[𝓝 0] (fun v : X ↦ (S n v) ^ (1 + ϱ)))) ∧
        (∀ (n : ℕ) (v : X), S n v ≤ δ₀ →
          S n (h n v - v) ≤ ω (S n v) ∧ S n ((h n).symm v - v) ≤ ω (S n v)) ∧
        (∀ (n : ℕ) (x y : X), S n x ≤ ρ → S n y ≤ ρ →
          S n (h n x - h n y) ≤ L_hol * (S n (x - y)) ^ α₁ ∧
          S n ((h n).symm x - (h n).symm y) ≤ L_hol * (S n (x - y)) ^ α₁) := by
  obtain ⟨hr, hab, hsep⟩ := band_intervals_of_isSpectralBandFamily hband
  obtain ⟨B', hB'_coe, hspec', hdich_imp⟩ :=
    exists_twoSided_hilbert_extension S hS B hdich.hasNatExpGrowth hr hab hsep hspec
  have : IsEquivNormSeq (extendNatNormSeq S) := isEquivNormSeq_extendNatNormSeq hS
  have hdich' := hdich_imp hdich
  have hmod := (complexModulusSpectrum_seqShiftCLE (extendNatNormSeq S) B'
    hdich'.hasSeqExpGrowth).trans (hspec'.trans hspec)
  obtain ⟨η₀, hη₀, hlin⟩ :=
    PaperLib.Dynamics.exists_seq_holder_diff_linearization_of_complexModulusSpectrum
      (extendNatNormSeq S) B' hdich' hk_pos hk_lt hband hnarrow hmod
      hα₁_pos hα₁_le_one hα₁_lt hL
  refine ⟨η₀, hη₀, fun {η f} hf hη ↦ ?_⟩
  obtain ⟨h, L_hol, ϱ, ρ, δ₀, ω, hL_hol, hϱ_pos, hϱ_lt, hρ, hδ₀, hω_nn, hω_mono, hω_o,
    h0, hconj, ho, hmod, hhol⟩ := hlin hf.extendNat hη
  refine ⟨fun n ↦ h (n : ℤ), L_hol, ϱ, ρ, δ₀, ω, hL_hol, hϱ_pos, hϱ_lt, hρ, hδ₀, hω_nn, hω_mono,
    hω_o, fun n ↦ h0 (n : ℤ), fun n v ↦ ?_, fun n ↦ by simpa using ho (n : ℤ),
    fun n v hv ↦ by simpa using hmod (n : ℤ) v (by simpa using hv),
    fun n x y hx hy ↦ by simpa using hhol (n : ℤ) x y (by simpa using hx) (by simpa using hy)⟩
  have hc := hconj (n : ℤ) v
  rwa [show ((n : ℤ) + 1) = ↑(n + 1) by omega, hB'_coe, extendNatPerturbation_coe] at hc

/-- Euclidean-space (`ℝ^d`) form of Theorem 2 (`\label{t1}`, `main.tex:662-695`, with `α₁ ≤ 1`). -/
theorem exists_nat_holder_diff_linearization_euclidean {d : ℕ}
    (S : ℕ → ModuleNorm ℝ (EuclideanSpace ℝ (Fin d)))
    (B : ℕ → (EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)))
    (hdich : HasNatStrongExpDichotomy S B) {r k : ℕ} (hk_pos : 1 ≤ k) (hk_lt : k < r)
    {a b : Fin r → ℝ} (hband : IsSpectralBandFamily r k a b)
    (hnarrow : HasNarrowSpectralBands r k a b)
    (hspec : natExpDichotomySpectrum S B = ⋃ i : Fin r, Icc (a i) (b i)) {α₁ : ℝ} (hα₁_pos : 0 < α₁)
    (hα₁_le_one : α₁ ≤ 1) (hα₁_lt : α₁ < spectralHolderBound r k hk_pos hk_lt a b) {L : ℝ}
    (hL : 0 < L) : ∃ η₀ > 0,
      ∀ {η : ℝ} {f : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
        IsNatC11Perturbation S η L f → η ≤ η₀ →
        ∃ (h : ℕ → (EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d)))
          (L_hol ϱ ρ δ₀ : ℝ) (ω : ℝ → ℝ), 0 < L_hol ∧ 0 < ϱ ∧ ϱ < 1 ∧ 0 < ρ ∧ 0 < δ₀ ∧
          (∀ s : ℝ, 0 ≤ ω s) ∧ MonotoneOn ω (Ici 0) ∧ (ω =o[𝓝 0] (fun s : ℝ ↦ |s| ^ (1 + ϱ))) ∧
          (∀ n : ℕ, h n 0 = 0 ∧ (h n).symm 0 = 0) ∧
          (∀ n v, h (n + 1) (B n v + f n v) = B n (h n v)) ∧
          (∀ n : ℕ, ((fun v ↦ S n (h n v - v)) =o[𝓝 0] (fun v ↦ (S n v) ^ (1 + ϱ))) ∧
            ((fun v ↦ S n ((h n).symm v - v)) =o[𝓝 0] (fun v ↦ (S n v) ^ (1 + ϱ)))) ∧
          (∀ n v, S n v ≤ δ₀ → S n (h n v - v) ≤ ω (S n v) ∧ S n ((h n).symm v - v) ≤ ω (S n v)) ∧
          (∀ n x y, S n x ≤ ρ → S n y ≤ ρ → S n (h n x - h n y) ≤ L_hol * (S n (x - y)) ^ α₁ ∧
            S n ((h n).symm x - (h n).symm y) ≤ L_hol * (S n (x - y)) ^ α₁) :=
  exists_nat_holder_diff_linearization S (fun n ↦ (S n).isEquivToNorm_of_finiteDimensional)
    B hdich hk_pos hk_lt hband hnarrow hspec hα₁_pos hα₁_le_one hα₁_lt hL
end OneSidedLinearization
end Papers.arxiv_2210_04804
