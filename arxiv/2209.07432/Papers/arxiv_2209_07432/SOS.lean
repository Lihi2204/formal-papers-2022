module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Covella, Giovanni Fantuzzi,
   "Uncertainty propagation for nonlinear dynamics: A polynomial optimization approach",
   arXiv:2209.07432, https://arxiv.org/abs/2209.07432, DOI:
   https://doi.org/10.23919/ACC55779.2023.10156169. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.Positivstellensatz
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Order.Real
public import Papers.arxiv_2209_07432.Defs

import PaperLib.Analysis.Approximation.ShallowNetwork.PolynomialSynthesis
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Papers.arxiv_2209_07432.Method

/-!
# Sum-of-Squares Relaxations and Convergence in the Compact Archimedean Case

This module formalizes the sum-of-squares (SOS) polynomial optimization section of Covella and
Fantuzzi (`arXiv:2209.07432`), establishing nonnegativity on basic closed semialgebraic loci,
compactness and the Archimedean property for `Ω = [0, T] × X`, the SOS upper bound and degree
monotonicity `p⋆ ≤ d⋆ ≤ d_ω⋆`, and convergence `d_ω⋆ → d⋆` as `ω → ∞` via smooth `C¹`
polynomial approximation and Putinar's Positivstellensatz, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_07432.evalStatePoly_nonneg_of_mem_truncatedQuadraticModule`,
  `Papers.arxiv_2209_07432.basicClosedSet_omegaGenerators_iff`,
  `Papers.arxiv_2209_07432.cons_mem_basicClosedSet_omegaGenerators_iff`,
  `Papers.arxiv_2209_07432.isCompact_semialgebraicSet_of_isArchimedeanQuadraticModule`,
  `Papers.arxiv_2209_07432.isArchimedeanQuadraticModule_omegaGenerators`: nonnegativity of
  truncated quadratic module members, semialgebraic structure of `Ω = [0, T] × X`, compactness,
  and Archimedean lift from `X` to `Ω`.
- `Papers.arxiv_2209_07432.isDualAdmissible_of_isSOSAdmissible`,
  `Papers.arxiv_2209_07432.dualOptimalValue_le_sosOptimalValue`,
  `Papers.arxiv_2209_07432.sos_upper_bound`,
  `Papers.arxiv_2209_07432.sosOptimalValue_antitone`: SOS admissibility implies dual
  admissibility, `p⋆ ≤ d⋆ ≤ d_ω⋆`, and monotonicity of `d_ω⋆` in `ω`.
- `Papers.arxiv_2209_07432.spaceTimeEquiv`,
  `Papers.arxiv_2209_07432.exists_mvPolynomial_approx_lieDerivative`,
  `Papers.arxiv_2209_07432.exists_isSOSAdmissible_lt_add`,
  `Papers.arxiv_2209_07432.tendsto_sosOptimalValue_dualOptimalValue`: space-time `C¹`
  polynomial synthesis, compact strictification via affine time shifts and Putinar's theorem, and
  convergence `d_ω⋆ → d⋆` as `ω → ∞`.

## Source correspondence

- `Sections/03-sos.tex:19`: `evalStatePoly_nonneg_of_mem_truncatedQuadraticModule`,
  `isCompact_semialgebraicSet_of_isArchimedeanQuadraticModule`.
- `Sections/03-sos.tex:33–38`: `basicClosedSet_omegaGenerators_iff`,
  `cons_mem_basicClosedSet_omegaGenerators_iff`,
  `isArchimedeanQuadraticModule_omegaGenerators`.
- `\label{e:sos-bound}` (`Sections/03-sos.tex:56–76`): `isDualAdmissible_of_isSOSAdmissible`,
  `dualOptimalValue_le_sosOptimalValue`, `sos_upper_bound`, `sosOptimalValue_antitone`.
- `Sections/03-sos.tex:78–83` (SOS convergence half of `\label{th:sos-convergence-compact}`):
  `exists_mvPolynomial_approx_lieDerivative`, `exists_isSOSAdmissible_lt_add`,
  `tendsto_sosOptimalValue_dualOptimalValue`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2209_07432

section NonnegativityAndDomain

variable {n p q : ℕ}

/-- Every polynomial in `AddSubmonoid.quadraticModuleClosure (Set.range φ)` evaluates
nonnegatively on `semialgebraicSet φ`. -/
theorem evalStatePoly_nonneg_of_mem_quadraticModuleClosure
    {φ : Fin p → MvPolynomial (Fin n) ℝ} {r : MvPolynomial (Fin n) ℝ}
    (hr : r ∈ AddSubmonoid.quadraticModuleClosure (Set.range φ))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ semialgebraicSet φ) :
    0 ≤ evalStatePoly r x := by
  have hx' : x.ofLp ∈ MvPolynomial.basicClosedSet
      (AddSubmonoid.quadraticModuleClosure (Set.range φ) : Set (MvPolynomial (Fin n) ℝ)) := by
    rw [MvPolynomial.basicClosedSet_quadraticModuleClosure]
    rw [semialgebraicSet_eq_preimage_basicClosedSet] at hx
    exact hx
  exact hx' r hr

/-- Every polynomial in `truncatedQuadraticModule (Set.range φ) ω` evaluates nonnegatively on
`semialgebraicSet φ`. -/
theorem evalStatePoly_nonneg_of_mem_truncatedQuadraticModule
    {φ : Fin p → MvPolynomial (Fin n) ℝ} {ω : ℕ} {r : MvPolynomial (Fin n) ℝ}
    (hr : r ∈ truncatedQuadraticModule (Set.range φ) ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ semialgebraicSet φ) :
    0 ≤ evalStatePoly r x :=
  evalStatePoly_nonneg_of_mem_quadraticModuleClosure hr.1 hx

/-- Characterization of `MvPolynomial.basicClosedSet (omegaGenerators T ψ)` when `0 ≤ T`. -/
theorem basicClosedSet_omegaGenerators_iff {T : ℝ} (hT : 0 ≤ T)
    {ψ : Fin q → MvPolynomial (Fin n) ℝ} {y : Fin (n + 1) → ℝ} :
    y ∈ MvPolynomial.basicClosedSet (omegaGenerators T ψ) ↔
      y 0 ∈ Icc 0 T ∧ WithLp.toLp 2 (Fin.tail y) ∈ semialgebraicSet ψ := by
  rw [omegaGenerators_def, MvPolynomial.basicClosedSet_insert, mem_inter_iff, mem_ofPred_eq,
    MvPolynomial.mem_basicClosedSet_iff, mem_semialgebraicSet_iff]
  simp only [map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
    mem_range, forall_exists_index, forall_apply_eq_imp_iff, MvPolynomial.eval_rename,
    evalStatePoly_def]
  constructor
  · rintro ⟨ht, hψ⟩
    refine ⟨⟨?_, ?_⟩, fun j ↦ ?_⟩
    · by_contra! hy0
      have hpos : 0 < T - y 0 := sub_pos.mpr (hy0.trans_le hT)
      have hneg : y 0 * (T - y 0) < 0 := mul_neg_of_neg_of_pos hy0 hpos
      exact ht.not_gt hneg
    · by_contra! hyT
      have hpos : 0 < y 0 := hT.trans_lt hyT
      have hneg : T - y 0 < 0 := sub_neg.mpr hyT
      have hm : y 0 * (T - y 0) < 0 := mul_neg_of_pos_of_neg hpos hneg
      exact ht.not_gt hm
    · exact hψ j
  · rintro ⟨⟨hy0, hyT⟩, hψ⟩
    exact ⟨mul_nonneg hy0 (sub_nonneg.mpr hyT), fun j ↦ hψ j⟩

/-- Space-time pair `(t, x)` characterization of `MvPolynomial.basicClosedSet (omegaGenerators T ψ)`
when `0 ≤ T`. -/
theorem cons_mem_basicClosedSet_omegaGenerators_iff {T : ℝ} (hT : 0 ≤ T)
    {ψ : Fin q → MvPolynomial (Fin n) ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    Fin.cons t x.ofLp ∈ MvPolynomial.basicClosedSet (omegaGenerators T ψ) ↔
      t ∈ Icc 0 T ∧ x ∈ semialgebraicSet ψ := by
  rw [basicClosedSet_omegaGenerators_iff hT]
  simp

/-- Every polynomial in `AddSubmonoid.quadraticModuleClosure (omegaGenerators T ψ)` evaluates
nonnegatively on `[0, T] × semialgebraicSet ψ` when `0 ≤ T`. -/
theorem evalSpaceTimePoly_nonneg_of_mem_quadraticModuleClosure {T : ℝ} (hT : 0 ≤ T)
    {ψ : Fin q → MvPolynomial (Fin n) ℝ} {r : MvPolynomial (Fin (n + 1)) ℝ}
    (hr : r ∈ AddSubmonoid.quadraticModuleClosure (omegaGenerators T ψ))
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ semialgebraicSet ψ) :
    0 ≤ evalSpaceTimePoly r t x := by
  have hy : Fin.cons t x.ofLp ∈ MvPolynomial.basicClosedSet
      (AddSubmonoid.quadraticModuleClosure (omegaGenerators T ψ) :
        Set (MvPolynomial (Fin (n + 1)) ℝ)) := by
    rw [MvPolynomial.basicClosedSet_quadraticModuleClosure]
    exact (cons_mem_basicClosedSet_omegaGenerators_iff hT).mpr ⟨ht, hx⟩
  exact hy r hr

/-- Every polynomial in `truncatedQuadraticModule (omegaGenerators T ψ) ω` evaluates
nonnegatively on `[0, T] × semialgebraicSet ψ` when `0 ≤ T`. -/
theorem evalSpaceTimePoly_nonneg_of_mem_truncatedQuadraticModule {T : ℝ} (hT : 0 ≤ T)
    {ψ : Fin q → MvPolynomial (Fin n) ℝ} {ω : ℕ} {r : MvPolynomial (Fin (n + 1)) ℝ}
    (hr : r ∈ truncatedQuadraticModule (omegaGenerators T ψ) ω)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ semialgebraicSet ψ) :
    0 ≤ evalSpaceTimePoly r t x :=
  evalSpaceTimePoly_nonneg_of_mem_quadraticModuleClosure hT hr.1 ht hx

/-- If `AddSubmonoid.quadraticModuleClosure (Set.range φ)` is Archimedean, then
`semialgebraicSet φ` is compact. -/
theorem isCompact_semialgebraicSet_of_isArchimedeanQuadraticModule
    {φ : Fin p → MvPolynomial (Fin n) ℝ}
    (hArch : (AddSubmonoid.quadraticModuleClosure (Set.range φ)).IsArchimedeanQuadraticModule) :
    IsCompact (semialgebraicSet φ) := by
  have hcomp : IsCompact (MvPolynomial.basicClosedSet (Set.range φ)) := by
    simpa only [MvPolynomial.basicClosedSet_quadraticModuleClosure] using
      hArch.isCompact_basicClosedSet
  have hpre : semialgebraicSet φ =
      (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph ⁻¹'
        MvPolynomial.basicClosedSet (Set.range φ) := by
    rw [semialgebraicSet_eq_preimage_basicClosedSet]
    rfl
  rw [hpre]
  exact (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isCompact_preimage.mpr hcomp

/-- If the spatial quadratic module generated by `Set.range ψ` is Archimedean, then the
space-time quadratic module generated by `omegaGenerators T ψ` is also Archimedean. -/
theorem isArchimedeanQuadraticModule_omegaGenerators (T : ℝ)
    {ψ : Fin q → MvPolynomial (Fin n) ℝ}
    (hArch : (AddSubmonoid.quadraticModuleClosure (Set.range ψ)).IsArchimedeanQuadraticModule) :
    (AddSubmonoid.quadraticModuleClosure (omegaGenerators T ψ)).IsArchimedeanQuadraticModule := by
  let M := AddSubmonoid.quadraticModuleClosure (omegaGenerators T ψ)
  have hM : M.IsQuadraticModule := AddSubmonoid.isQuadraticModule_quadraticModuleClosure _
  refine AddSubmonoid.isArchimedeanQuadraticModule_iff_forall_X_sq.mpr ⟨hM, fun i ↦ ?_⟩
  refine Fin.cases ?_ ?_ i
  · refine ⟨⌈T ^ 2⌉₊, ?_⟩
    have hid : ((⌈T ^ 2⌉₊ : ℕ) : MvPolynomial (Fin (n + 1)) ℝ) - MvPolynomial.X 0 ^ 2 =
        MvPolynomial.C ((⌈T ^ 2⌉₊ : ℝ) - T ^ 2) + (MvPolynomial.C T - MvPolynomial.X 0) ^ 2 +
          MvPolynomial.C (Real.sqrt 2) ^ 2 *
            (MvPolynomial.X 0 * (MvPolynomial.C T - MvPolynomial.X 0)) := by
      have hsqrt : MvPolynomial.C (Real.sqrt 2) ^ 2 = (2 : MvPolynomial (Fin (n + 1)) ℝ) := by
        rw [← map_pow, Real.sq_sqrt zero_le_two, map_ofNat]
      rw [hsqrt, map_sub, map_natCast, map_pow]
      ring
    rw [hid]
    have hc_nonneg : 0 ≤ (⌈T ^ 2⌉₊ : ℝ) - T ^ 2 := sub_nonneg.mpr (Nat.le_ceil (T ^ 2))
    have hsq : (MvPolynomial.C ((⌈T ^ 2⌉₊ : ℝ) - T ^ 2) : MvPolynomial (Fin (n + 1)) ℝ) =
        MvPolynomial.C (Real.sqrt ((⌈T ^ 2⌉₊ : ℝ) - T ^ 2)) ^ 2 := by
      rw [← map_pow, Real.sq_sqrt hc_nonneg]
    have hc_mem : (MvPolynomial.C ((⌈T ^ 2⌉₊ : ℝ) - T ^ 2) :
        MvPolynomial (Fin (n + 1)) ℝ) ∈ M := by
      rw [hsq]
      exact hM.sq_mem _
    have hgen : MvPolynomial.X 0 * (MvPolynomial.C T - MvPolynomial.X 0) ∈ M :=
      AddSubmonoid.subset_quadraticModuleClosure _ (by simp [omegaGenerators_def])
    exact M.add_mem (M.add_mem hc_mem (hM.sq_mem _)) (hM.sq_mul_mem _ hgen)
  · intro j
    obtain ⟨N, hN⟩ := (AddSubmonoid.isArchimedeanQuadraticModule_iff_forall_X_sq.mp hArch).2 j
    let M' : AddSubmonoid (MvPolynomial (Fin n) ℝ) :=
      { carrier := {r | MvPolynomial.rename Fin.succ r ∈ M}
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb ↦ by
          change MvPolynomial.rename Fin.succ (a + b) ∈ M
          rw [map_add]
          exact M.add_mem ha hb }
    have hM' : M'.IsQuadraticModule := by
      refine AddSubmonoid.isQuadraticModule_iff.mpr ⟨?_, fun a r hr ↦ ?_⟩
      · change MvPolynomial.rename Fin.succ 1 ∈ M
        rw [map_one]
        exact hM.one_mem
      · change MvPolynomial.rename Fin.succ (a ^ 2 * r) ∈ M
        rw [map_mul, map_pow]
        exact hM.sq_mul_mem _ hr
    have hsub : AddSubmonoid.quadraticModuleClosure (Set.range ψ) ≤ M' :=
      (AddSubmonoid.quadraticModuleClosure_le_iff hM').mpr fun r hr ↦ by
        obtain ⟨k, rfl⟩ := hr
        exact AddSubmonoid.subset_quadraticModuleClosure _
          (by simp [omegaGenerators_def])
    have hmem : MvPolynomial.rename Fin.succ ((N : MvPolynomial (Fin n) ℝ) - MvPolynomial.X j ^ 2) ∈
        M := hsub hN
    refine ⟨N, ?_⟩
    simpa using hmem

end NonnegativityAndDomain

section SOSUpperBounds

variable {n m p q : ℕ}

/-- Every degree-`ω` SOS-admissible tuple `(α, β, v)` induces a dual-admissible triple `(α, β, v)`
on `[0, T]`, `semialgebraicSet φ`, and `semialgebraicSet ψ` when `0 ≤ T`. -/
theorem isDualAdmissible_of_isSOSAdmissible
    {fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ} {gPoly : MvPolynomial (Fin n) ℝ}
    {hPoly : Fin m → MvPolynomial (Fin n) ℝ} {φ : Fin p → MvPolynomial (Fin n) ℝ}
    {ψ : Fin q → MvPolynomial (Fin n) ℝ} {T : ℝ} (hT : 0 ≤ T) {ω : ℕ}
    {α : ℝ} {β : Fin m → ℝ} {v : MvPolynomial (Fin (n + 1)) ℝ}
    (hsos : IsSOSAdmissible fPoly gPoly hPoly φ ψ T ω α β v) :
    IsDualAdmissible (evalVecPoly fPoly) (semialgebraicSet φ) (semialgebraicSet ψ) T
      (evalStatePoly gPoly) (fun x j ↦ evalStatePoly (hPoly j) x) α β
      (fun pt ↦ evalSpaceTimePoly v pt.1 pt.2) := by
  rcases hsos with ⟨_, hβ, hL_sos, hT_sos, h0_sos⟩
  refine ⟨hβ, (contDiff_evalSpaceTimePoly v).of_le (by simp), ?_, ?_, ?_⟩
  · intro t ht x hx
    have hnonneg : 0 ≤ evalSpaceTimePoly (-lieDerivativePoly fPoly v) t x :=
      evalSpaceTimePoly_nonneg_of_mem_truncatedQuadraticModule hT hL_sos ht hx
    rw [evalSpaceTimePoly_def, map_neg, neg_nonneg] at hnonneg
    rw [← evalSpaceTimePoly_lieDerivativePoly]
    exact hnonneg
  · intro x hx
    have hnonneg : 0 ≤ evalStatePoly (evalPolyAtTime T v - gPoly) x :=
      evalStatePoly_nonneg_of_mem_truncatedQuadraticModule hT_sos hx
    rw [evalStatePoly_def, map_sub, sub_nonneg, ← evalStatePoly_def, ← evalStatePoly_def,
      evalStatePoly_evalPolyAtTime] at hnonneg
    exact hnonneg
  · intro x hx
    have hnonneg : 0 ≤ evalStatePoly
        (MvPolynomial.C α + ∑ j : Fin m, MvPolynomial.C (β j) * hPoly j - evalPolyAtTime 0 v)
        x :=
      evalStatePoly_nonneg_of_mem_truncatedQuadraticModule h0_sos hx
    rw [evalStatePoly_def, map_sub, map_add, map_sum, MvPolynomial.eval_C] at hnonneg
    simp only [map_mul, MvPolynomial.eval_C, ← evalStatePoly_def,
      evalStatePoly_evalPolyAtTime] at hnonneg
    linarith

/-- Dual optimal value is bounded above by the degree-`ω` SOS optimal value when `0 ≤ T`. -/
theorem dualOptimalValue_le_sosOptimalValue
    (fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ) (gPoly : MvPolynomial (Fin n) ℝ)
    (hPoly : Fin m → MvPolynomial (Fin n) ℝ) (φ : Fin p → MvPolynomial (Fin n) ℝ)
    (ψ : Fin q → MvPolynomial (Fin n) ℝ) (c : Fin m → ℝ) {T : ℝ} (hT : 0 ≤ T) (ω : ℕ) :
    dualOptimalValue (evalVecPoly fPoly) (semialgebraicSet φ) (semialgebraicSet ψ) T
        (evalStatePoly gPoly) (fun x j ↦ evalStatePoly (hPoly j) x) c ≤
      sosOptimalValue fPoly gPoly hPoly φ ψ c T ω := by
  rw [le_sosOptimalValue_iff]
  intro α β v hsos
  exact dualOptimalValue_le_of_admissible (isDualAdmissible_of_isSOSAdmissible hT hsos)

/-- SOS upper bound: for polynomial ODE data with unique forward solutions remaining in
`semialgebraicSet ψ` on `[0, T]`, `p⋆ ≤ d⋆ ≤ d_ω⋆` for every degree `ω`. -/
theorem sos_upper_bound
    (fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ) (gPoly : MvPolynomial (Fin n) ℝ)
    (hPoly : Fin m → MvPolynomial (Fin n) ℝ) (φ : Fin p → MvPolynomial (Fin n) ℝ)
    (ψ : Fin q → MvPolynomial (Fin n) ℝ) (c : Fin m → ℝ) {T : ℝ} (hT : 0 ≤ T) (ω : ℕ)
    (huniq : IsUniqueForwardODE (evalVecPoly fPoly))
    (hinv : ∀ x₀ ∈ semialgebraicSet φ, ∀ t ∈ Icc 0 T,
      odeFlow (evalVecPoly fPoly) x₀ t ∈ semialgebraicSet ψ) :
    primalMaxExpectation (evalVecPoly fPoly) (semialgebraicSet φ) T (evalStatePoly gPoly)
        (fun x j ↦ evalStatePoly (hPoly j) x) c ≤
      dualOptimalValue (evalVecPoly fPoly) (semialgebraicSet φ) (semialgebraicSet ψ) T
        (evalStatePoly gPoly) (fun x j ↦ evalStatePoly (hPoly j) x) c ∧
      dualOptimalValue (evalVecPoly fPoly) (semialgebraicSet φ) (semialgebraicSet ψ) T
          (evalStatePoly gPoly) (fun x j ↦ evalStatePoly (hPoly j) x) c ≤
        sosOptimalValue fPoly gPoly hPoly φ ψ c T ω :=
  ⟨weak_duality hT huniq hinv,
    dualOptimalValue_le_sosOptimalValue fPoly gPoly hPoly φ ψ c hT ω⟩

/-- Truncated quadratic modules are monotone in the degree bound `ω`. -/
theorem truncatedQuadraticModule_mono {σ : Type*} {G : Set (MvPolynomial σ ℝ)}
    {ω₁ ω₂ : ℕ} (hω : ω₁ ≤ ω₂) :
    truncatedQuadraticModule G ω₁ ⊆ truncatedQuadraticModule G ω₂ :=
  fun _ ⟨hm, hdeg⟩ ↦ ⟨hm, hdeg.trans hω⟩

/-- Degree-`ω` SOS admissibility is monotone in `ω`. -/
theorem IsSOSAdmissible.mono {fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ}
    {gPoly : MvPolynomial (Fin n) ℝ} {hPoly : Fin m → MvPolynomial (Fin n) ℝ}
    {φ : Fin p → MvPolynomial (Fin n) ℝ} {ψ : Fin q → MvPolynomial (Fin n) ℝ}
    {T : ℝ} {ω₁ ω₂ : ℕ} (hω : ω₁ ≤ ω₂) {α : ℝ} {β : Fin m → ℝ}
    {v : MvPolynomial (Fin (n + 1)) ℝ}
    (hsos : IsSOSAdmissible fPoly gPoly hPoly φ ψ T ω₁ α β v) :
    IsSOSAdmissible fPoly gPoly hPoly φ ψ T ω₂ α β v := by
  rcases hsos with ⟨hv_deg, hβ, hL, hT_mem, h0_mem⟩
  exact ⟨hv_deg.trans hω, hβ, truncatedQuadraticModule_mono hω hL,
    truncatedQuadraticModule_mono hω hT_mem, truncatedQuadraticModule_mono hω h0_mem⟩

/-- Monotonicity of `sosOptimalValue` in the degree bound: `ω₁ ≤ ω₂ → d_{ω₂}⋆ ≤ d_{ω₁}⋆`. -/
theorem sosOptimalValue_antitone
    (fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ) (gPoly : MvPolynomial (Fin n) ℝ)
    (hPoly : Fin m → MvPolynomial (Fin n) ℝ) (φ : Fin p → MvPolynomial (Fin n) ℝ)
    (ψ : Fin q → MvPolynomial (Fin n) ℝ) (c : Fin m → ℝ) (T : ℝ)
    {ω₁ ω₂ : ℕ} (hω : ω₁ ≤ ω₂) :
    sosOptimalValue fPoly gPoly hPoly φ ψ c T ω₂ ≤
      sosOptimalValue fPoly gPoly hPoly φ ψ c T ω₁ := by
  rw [le_sosOptimalValue_iff]
  intro α β v hsos
  exact sosOptimalValue_le_of_admissible (hsos.mono hω)

end SOSUpperBounds

section SpaceTimeApproxAndConvergence

/-- Continuous linear equivalence between `ℝ × EuclideanSpace ℝ (Fin n)` and
`EuclideanSpace ℝ (Fin (n + 1))` prepending time `t` as coordinate `0`. -/
noncomputable def spaceTimeEquiv (n : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin n)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun p := WithLp.toLp 2 (Fin.cons p.1 p.2.ofLp)
  invFun y := (y.ofLp 0, WithLp.toLp 2 (Fin.tail y.ofLp))
  map_add' p₁ p₂ := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp
  map_smul' r p := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp
  left_inv p := by
    ext <;> simp
  right_inv y := by
    ext i
    exact Fin.cases (by simp) (fun _ ↦ rfl) i
  continuous_toFun := by
    refine (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    refine Fin.cases ?_ ?_ i
    · simpa using continuous_fst
    · intro j
      exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd
  continuous_invFun := by
    refine Continuous.prodMk (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous ?_
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp
      (continuous_pi fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j.succ).continuous)

/-- Explicit definitional formula for `spaceTimeEquiv`. -/
theorem spaceTimeEquiv_def (n : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    spaceTimeEquiv n p = WithLp.toLp 2 (Fin.cons p.1 p.2.ofLp) :=
  rfl

/-- Evaluation formula for `spaceTimeEquiv`. -/
@[simp, grind =]
theorem spaceTimeEquiv_apply (n : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    spaceTimeEquiv n p = WithLp.toLp 2 (Fin.cons p.1 p.2.ofLp) :=
  rfl

/-- Inverse evaluation formula for `spaceTimeEquiv`. -/
@[simp, grind =]
theorem spaceTimeEquiv_symm_apply (n : ℕ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    (spaceTimeEquiv n).symm y = (y.ofLp 0, WithLp.toLp 2 (Fin.tail y.ofLp)) :=
  rfl

/-- Compatibility of polynomial evaluation on `EuclideanSpace ℝ (Fin (n + 1))` with
`evalSpaceTimePoly` via `(spaceTimeEquiv n).symm`. -/
theorem eval_ofLp_eq_evalSpaceTimePoly {n : ℕ} (v : MvPolynomial (Fin (n + 1)) ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    MvPolynomial.eval y.ofLp v =
      evalSpaceTimePoly v ((spaceTimeEquiv n).symm y).1 ((spaceTimeEquiv n).symm y).2 := by
  rw [evalSpaceTimePoly_def, spaceTimeEquiv_symm_apply]
  simp [Fin.cons_self_tail]

/-- Evaluation of a space-time polynomial at `spaceTimeEquiv n (t, x)` equals
`evalSpaceTimePoly`. -/
theorem eval_spaceTimeEquiv {n : ℕ} (v : MvPolynomial (Fin (n + 1)) ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial.eval (spaceTimeEquiv n (t, x)).ofLp v = evalSpaceTimePoly v t x := by
  rw [eval_ofLp_eq_evalSpaceTimePoly, (spaceTimeEquiv n).symm_apply_apply]

/-- Zero-th iterated Fréchet derivative bound equals `C⁰` error at `(t, x)`. -/
theorem abs_evalSpaceTimePoly_sub_eq_norm_iteratedFDeriv_zero {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) ℝ) (v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    |evalSpaceTimePoly p t x - v (t, x)| =
      ‖iteratedFDeriv ℝ 0
        (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
          MvPolynomial.eval y.ofLp p - v ((spaceTimeEquiv n).symm y))
        (spaceTimeEquiv n (t, x))‖ := by
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, eval_spaceTimeEquiv,
    (spaceTimeEquiv n).symm_apply_apply]

/-- First iterated Fréchet derivative norm on `EuclideanSpace ℝ (Fin (n + 1))` bounds the
`lieDerivative` approximation error at `(t, x)`. -/
theorem abs_lieDerivative_sub_le_of_iteratedFDeriv {n : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 1 v)
    (p : MvPolynomial (Fin (n + 1)) ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    |lieDerivative f (fun pt ↦ evalSpaceTimePoly p pt.1 pt.2) t x -
        lieDerivative f v t x| ≤
      ‖iteratedFDeriv ℝ 1
        (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦
          MvPolynomial.eval y.ofLp p - v ((spaceTimeEquiv n).symm y))
        (spaceTimeEquiv n (t, x))‖ *
        (‖(spaceTimeEquiv n :
          (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))‖ *
          ‖((1 : ℝ), f t x)‖) := by
  let e := spaceTimeEquiv n
  let vp : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun pt ↦ evalSpaceTimePoly p pt.1 pt.2
  let Δ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun pt ↦ vp pt - v pt
  let F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun y ↦ MvPolynomial.eval y.ofLp p - v (e.symm y)
  have hvp_cd : ContDiff ℝ 1 vp := (contDiff_evalSpaceTimePoly p).of_le (by simp)
  have hvp_diff : DifferentiableAt ℝ vp (t, x) :=
    (hvp_cd.differentiable one_ne_zero).differentiableAt
  have hv_diff : DifferentiableAt ℝ v (t, x) :=
    (hv.differentiable one_ne_zero).differentiableAt
  have hΔ_eq : Δ = F ∘ e := funext fun pt ↦ by
    simp [Δ, F, vp, e, evalSpaceTimePoly_def]
  have hF_eq : F = Δ ∘ e.symm := funext fun y ↦ by
    simp [Δ, F, vp, e, eval_ofLp_eq_evalSpaceTimePoly]
  have hF_diff : DifferentiableAt ℝ F (e (t, x)) := by
    rw [hF_eq]
    have hΔ_diff : DifferentiableAt ℝ Δ (e.symm (e (t, x))) := by
      rw [e.symm_apply_apply]
      exact hvp_diff.sub hv_diff
    exact hΔ_diff.comp (e (t, x)) e.symm.toContinuousLinearMap.differentiableAt
  have hcomp : HasFDerivAt Δ
      ((fderiv ℝ F (e (t, x))).comp e.toContinuousLinearMap) (t, x) := by
    rw [hΔ_eq]
    exact hF_diff.hasFDerivAt.comp (t, x) e.toContinuousLinearMap.hasFDerivAt
  have hlie : lieDerivative f vp t x - lieDerivative f v t x =
      fderiv ℝ F (e (t, x)) (e (1, f t x)) := by
    rw [lieDerivative_eq_fderiv hvp_diff, lieDerivative_eq_fderiv hv_diff, ← sub_apply,
      ← fderiv_sub hvp_diff hv_diff]
    change fderiv ℝ Δ (t, x) (1, f t x) = _
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    rfl
  rw [hlie, ← Real.norm_eq_abs, norm_iteratedFDeriv_one]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (e.toContinuousLinearMap.le_opNorm (1, f t x)) (norm_nonneg _)

/-- Uniform `C⁰` and Lie-derivative polynomial approximation of any `ContDiff ℝ 1` function `v`
on compact `Icc 0 T ×ˢ (K₀ ∪ K)` and `Icc 0 T ×ˢ K`. -/
theorem exists_mvPolynomial_approx_lieDerivative {n : ℕ}
    (fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ)
    {K₀ K : Set (EuclideanSpace ℝ (Fin n))} (hK₀ : IsCompact K₀) (hK : IsCompact K)
    (T : ℝ) {v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContDiff ℝ 1 v)
    {δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁) :
    ∃ p : MvPolynomial (Fin (n + 1)) ℝ,
      (∀ t ∈ Icc 0 T, ∀ x ∈ K₀ ∪ K, |evalSpaceTimePoly p t x - v (t, x)| < δ₀) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ K,
        |lieDerivative (evalVecPoly fPoly) (fun pt ↦ evalSpaceTimePoly p pt.1 pt.2) t x -
          lieDerivative (evalVecPoly fPoly) v t x| < δ₁) := by
  let e := spaceTimeEquiv n
  let fVec : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) :=
    fun pt ↦ (1, evalVecPoly fPoly pt.1 pt.2)
  have hfVec_cont : Continuous fVec := by
    refine continuous_const.prodMk ?_
    have heq : (fun pt : ℝ × EuclideanSpace ℝ (Fin n) ↦ evalVecPoly fPoly pt.1 pt.2) =
        fun pt ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm
          (fun i ↦ evalSpaceTimePoly (fPoly i) pt.1 pt.2) := by
      ext pt i
      simp [evalVecPoly_def]
    rw [heq]
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ (contDiff_evalSpaceTimePoly (fPoly i)).continuous)
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hfVec_cont.continuousOn
  let en := ‖(e : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))‖
  let C : ℝ := max 1 (en * max M₀ 0)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  let η : ℝ := min δ₀ (δ₁ / C)
  have hη_pos : 0 < η := lt_min hδ₀ (div_pos hδ₁ hC_pos)
  let K_st : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    e '' (Icc 0 T ×ˢ (K₀ ∪ K))
  have hK_st : IsCompact K_st :=
    (isCompact_Icc.prod (hK₀.union hK)).image e.continuous
  let ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y ↦ v (e.symm y)
  have hψ : ContDiff ℝ ((1 : ℕ) : ℕ∞) ψ :=
    hv.comp (e.symm.toContinuousLinearMap.contDiff.of_le le_top)
  obtain ⟨p, hp⟩ :=
    ShallowNetwork.exists_mvPolynomial_iteratedFDeriv_sub_lt (k := 1) hK_st hψ hη_pos
  refine ⟨p, fun t ht x hx ↦ ?_, fun t ht x hx ↦ ?_⟩
  · have hmem : e (t, x) ∈ K_st := ⟨(t, x), ⟨ht, hx⟩, rfl⟩
    rw [abs_evalSpaceTimePoly_sub_eq_norm_iteratedFDeriv_zero]
    exact (hp 0 (Nat.zero_le 1) (e (t, x)) hmem).trans_le (min_le_left _ _)
  · have hmem : e (t, x) ∈ K_st := ⟨(t, x), ⟨ht, Or.inr hx⟩, rfl⟩
    have h1 := (hp 1 le_rfl (e (t, x)) hmem).trans_le (min_le_right _ _)
    have hbd : en * ‖((1 : ℝ), evalVecPoly fPoly t x)‖ ≤ C := by
      have hM : ‖fVec (t, x)‖ ≤ max M₀ 0 := (hM₀ (t, x) ⟨ht, hx⟩).trans (le_max_left M₀ 0)
      exact (mul_le_mul_of_nonneg_left hM (norm_nonneg _)).trans (le_max_right 1 _)
    have hmul : ‖iteratedFDeriv ℝ 1
        (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ MvPolynomial.eval y.ofLp p - ψ y)
        (e (t, x))‖ * (en * ‖((1 : ℝ), evalVecPoly fPoly t x)‖) ≤
        ‖iteratedFDeriv ℝ 1
          (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ MvPolynomial.eval y.ofLp p - ψ y)
          (e (t, x))‖ * C :=
      mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
    have hlt : ‖iteratedFDeriv ℝ 1
        (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ MvPolynomial.eval y.ofLp p - ψ y)
        (e (t, x))‖ * C < (δ₁ / C) * C :=
      mul_lt_mul_of_pos_right h1 hC_pos
    rw [div_mul_cancel₀ _ hC_pos.ne'] at hlt
    exact (abs_lieDerivative_sub_le_of_iteratedFDeriv hv p t x).trans_lt (hmul.trans_lt hlt)

/-- Compact strictification: given Archimedean initial and trajectory domains and `0 ≤ T`, any
dual-admissible `(α, β, v)` can be approximated within `ε` by a polynomial `(α', β, vPoly)` that is
`IsSOSAdmissible` for all sufficiently high degrees `ω ≥ ω₀`. -/
theorem exists_isSOSAdmissible_lt_add {n m p q : ℕ}
    (fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ) (gPoly : MvPolynomial (Fin n) ℝ)
    (hPoly : Fin m → MvPolynomial (Fin n) ℝ) (φ : Fin p → MvPolynomial (Fin n) ℝ)
    (ψ : Fin q → MvPolynomial (Fin n) ℝ) (c : Fin m → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hArch0 : (AddSubmonoid.quadraticModuleClosure (Set.range φ)).IsArchimedeanQuadraticModule)
    (hArch : (AddSubmonoid.quadraticModuleClosure (Set.range ψ)).IsArchimedeanQuadraticModule)
    {α : ℝ} {β : Fin m → ℝ} {v : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hd : IsDualAdmissible (evalVecPoly fPoly) (semialgebraicSet φ) (semialgebraicSet ψ) T
      (evalStatePoly gPoly) (fun x j ↦ evalStatePoly (hPoly j) x) α β v)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (α' : ℝ) (vPoly : MvPolynomial (Fin (n + 1)) ℝ) (ω₀ : ℕ),
      (∀ ω : ℕ, ω₀ ≤ ω → IsSOSAdmissible fPoly gPoly hPoly φ ψ T ω α' β vPoly) ∧
      α' + ∑ j : Fin m, β j * c j < α + ∑ j : Fin m, β j * c j + ε := by
  rcases hd with ⟨hβ, hv_cd, hL_le, hT_le, h0_le⟩
  have hX₀ : IsCompact (semialgebraicSet φ) :=
    isCompact_semialgebraicSet_of_isArchimedeanQuadraticModule hArch0
  have hX : IsCompact (semialgebraicSet ψ) :=
    isCompact_semialgebraicSet_of_isArchimedeanQuadraticModule hArch
  let c₁ : ℝ := ε / 4
  let c₂ : ℝ := ε / (4 * (T + 1))
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  have hT1_pos : 0 < T + 1 := by linarith
  have hc₂_pos : 0 < c₂ := by dsimp [c₂]; positivity
  obtain ⟨p₀, hp₀_val, hp₀_lie⟩ :=
    exists_mvPolynomial_approx_lieDerivative fPoly hX₀ hX T hv_cd hc₁_pos hc₂_pos
  let vPoly : MvPolynomial (Fin (n + 1)) ℝ :=
    p₀ + MvPolynomial.C c₁ + MvPolynomial.C c₂ * (MvPolynomial.C T - MvPolynomial.X 0)
  let α' : ℝ := α + 3 * ε / 4
  have hc_sum_lt : 2 * c₁ + c₂ * T < 3 * ε / 4 := by
    have hT_div : T / (T + 1) < 1 := (div_lt_one hT1_pos).mpr (lt_add_one T)
    have hmul : c₂ * T = (ε / 4) * (T / (T + 1)) := by
      dsimp [c₂]
      field_simp [hT1_pos.ne']
    have hterm : (ε / 4) * (T / (T + 1)) < ε / 4 := by
      simpa using mul_lt_mul_of_pos_left hT_div hc₁_pos
    dsimp [c₁] at *
    linarith
  have hvPoly_eval (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
      evalSpaceTimePoly vPoly t x = evalSpaceTimePoly p₀ t x + c₁ + c₂ * (T - t) := by
    simp [vPoly, evalSpaceTimePoly_def]
  have hL_qm : -lieDerivativePoly fPoly vPoly ∈
      AddSubmonoid.quadraticModuleClosure (omegaGenerators T ψ) := by
    refine MvPolynomial.mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule
      (isArchimedeanQuadraticModule_omegaGenerators T hArch) fun y hy ↦ ?_
    rw [MvPolynomial.basicClosedSet_quadraticModuleClosure,
      basicClosedSet_omegaGenerators_iff hT] at hy
    obtain ⟨ht, hx⟩ := hy
    let t : ℝ := y 0
    let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Fin.tail y)
    have hy_eq : y = Fin.cons t x.ofLp := by
      simp [t, x, Fin.cons_self_tail]
    have heval : MvPolynomial.eval y (-lieDerivativePoly fPoly vPoly) =
        -lieDerivative (evalVecPoly fPoly) (fun pt ↦ evalSpaceTimePoly vPoly pt.1 pt.2) t x := by
      rw [map_neg, hy_eq, ← evalSpaceTimePoly_def, evalSpaceTimePoly_lieDerivativePoly]
    have hvPoly_fun : (fun pt : ℝ × EuclideanSpace ℝ (Fin n) ↦ evalSpaceTimePoly vPoly pt.1 pt.2) =
        fun pt ↦ evalSpaceTimePoly p₀ pt.1 pt.2 + c₁ + c₂ * (T - pt.1) :=
      funext fun pt ↦ hvPoly_eval pt.1 pt.2
    rw [heval, hvPoly_fun, lieDerivative_add_affine_time
      ((contDiff_evalSpaceTimePoly p₀).of_le (by simp))]
    have hlie_lt : lieDerivative (evalVecPoly fPoly)
        (fun pt ↦ evalSpaceTimePoly p₀ pt.1 pt.2) t x < c₂ := by
      have h1 := (abs_lt.mp (hp₀_lie t ht x hx)).2
      have h2 := hL_le t ht x hx
      linarith
    linarith
  have hT_qm : evalPolyAtTime T vPoly - gPoly ∈
      AddSubmonoid.quadraticModuleClosure (Set.range ψ) := by
    refine MvPolynomial.mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule hArch fun y hy ↦ ?_
    rw [MvPolynomial.basicClosedSet_quadraticModuleClosure,
      MvPolynomial.mem_basicClosedSet_iff] at hy
    let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y
    have hx : x ∈ semialgebraicSet ψ := by
      rw [semialgebraicSet_eq_preimage_basicClosedSet]
      exact hy
    have heval : MvPolynomial.eval y (evalPolyAtTime T vPoly - gPoly) =
        evalSpaceTimePoly vPoly T x - evalStatePoly gPoly x := by
      change MvPolynomial.eval x.ofLp (evalPolyAtTime T vPoly - gPoly) = _
      rw [map_sub, ← evalStatePoly_def, ← evalStatePoly_def, evalStatePoly_evalPolyAtTime]
    rw [heval, hvPoly_eval, sub_self, mul_zero, add_zero]
    have h0_mem : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
    have h1 := (abs_lt.mp (hp₀_val T h0_mem x (Or.inr hx))).1
    have h2 := hT_le x hx
    linarith
  have h0_qm : MvPolynomial.C α' + ∑ j : Fin m, MvPolynomial.C (β j) * hPoly j -
      evalPolyAtTime 0 vPoly ∈ AddSubmonoid.quadraticModuleClosure (Set.range φ) := by
    refine MvPolynomial.mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule hArch0 fun y hy ↦ ?_
    rw [MvPolynomial.basicClosedSet_quadraticModuleClosure,
      MvPolynomial.mem_basicClosedSet_iff] at hy
    let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y
    have hx : x ∈ semialgebraicSet φ := by
      rw [semialgebraicSet_eq_preimage_basicClosedSet]
      exact hy
    have heval : MvPolynomial.eval y
        (MvPolynomial.C α' + ∑ j : Fin m, MvPolynomial.C (β j) * hPoly j - evalPolyAtTime 0 vPoly) =
        α' + ∑ j : Fin m, β j * evalStatePoly (hPoly j) x - evalSpaceTimePoly vPoly 0 x := by
      change MvPolynomial.eval x.ofLp _ = _
      simp only [map_sub, map_add, map_sum, map_mul, MvPolynomial.eval_C,
        ← evalStatePoly_def, evalStatePoly_evalPolyAtTime]
    rw [heval, hvPoly_eval, sub_zero]
    have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
    have h1 := (abs_lt.mp (hp₀_val 0 h0_mem x (Or.inl hx))).2
    have h2 := h0_le x hx
    dsimp [α']
    linarith
  let q₁ := -lieDerivativePoly fPoly vPoly
  let q₂ := evalPolyAtTime T vPoly - gPoly
  let q₃ := MvPolynomial.C α' + ∑ j : Fin m, MvPolynomial.C (β j) * hPoly j - evalPolyAtTime 0 vPoly
  let ω₀ : ℕ := max vPoly.totalDegree (max q₁.totalDegree (max q₂.totalDegree q₃.totalDegree))
  refine ⟨α', vPoly, ω₀, fun ω hω ↦ ?_, ?_⟩
  · have hv_deg : vPoly.totalDegree ≤ ω := (le_max_left _ _).trans hω
    have h1_deg : q₁.totalDegree ≤ ω :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hω
    have h2_deg : q₂.totalDegree ≤ ω :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hω
    have h3_deg : q₃.totalDegree ≤ ω :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hω
    exact ⟨hv_deg, hβ, ⟨hL_qm, h1_deg⟩, ⟨hT_qm, h2_deg⟩, ⟨h0_qm, h3_deg⟩⟩
  · dsimp [α']
    linarith

/-- Compact SOS convergence: when `0 ≤ T` and both `semialgebraicSet φ` and
`semialgebraicSet ψ` satisfy the Archimedean quadratic module condition, `sosOptimalValue`
converges to `dualOptimalValue` in `EReal` as the degree bound `ω → ∞`. -/
theorem tendsto_sosOptimalValue_dualOptimalValue {n m p q : ℕ}
    (fPoly : Fin n → MvPolynomial (Fin (n + 1)) ℝ) (gPoly : MvPolynomial (Fin n) ℝ)
    (hPoly : Fin m → MvPolynomial (Fin n) ℝ) (φ : Fin p → MvPolynomial (Fin n) ℝ)
    (ψ : Fin q → MvPolynomial (Fin n) ℝ) (c : Fin m → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hArch0 : (AddSubmonoid.quadraticModuleClosure (Set.range φ)).IsArchimedeanQuadraticModule)
    (hArch : (AddSubmonoid.quadraticModuleClosure (Set.range ψ)).IsArchimedeanQuadraticModule) :
    Filter.Tendsto (fun ω ↦ sosOptimalValue fPoly gPoly hPoly φ ψ c T ω) Filter.atTop
      (𝓝 (dualOptimalValue (evalVecPoly fPoly) (semialgebraicSet φ) (semialgebraicSet ψ) T
        (evalStatePoly gPoly) (fun x j ↦ evalStatePoly (hPoly j) x) c)) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ Eventually.of_forall fun ω ↦ ha.trans_le
      (dualOptimalValue_le_sosOptimalValue fPoly gPoly hPoly φ ψ c hT ω), fun b hb ↦ ?_⟩
  rw [gt_iff_lt, dualOptimalValue_def, sInf_lt_iff] at hb
  rcases hb with ⟨val, ⟨α, β, v, hd, rfl⟩, hval_lt⟩
  by_cases hb_top : b = ⊤
  · subst hb_top
    obtain ⟨α', vPoly, ω₀, hsos, _⟩ := exists_isSOSAdmissible_lt_add fPoly gPoly hPoly φ ψ c hT
      hArch0 hArch hd one_pos
    refine eventually_atTop.mpr ⟨ω₀, fun ω hω ↦ ?_⟩
    exact (sosOptimalValue_le_of_admissible (hsos ω hω)).trans_lt (EReal.coe_lt_top _)
  · have hb_bot : b ≠ ⊥ := ((EReal.bot_lt_coe _).trans hval_lt).ne'
    lift b to ℝ using ⟨hb_top, hb_bot⟩
    have hlt_real : α + ∑ j : Fin m, β j * c j < b := EReal.coe_lt_coe_iff.mp hval_lt
    let ε : ℝ := b - (α + ∑ j : Fin m, β j * c j)
    have hε : 0 < ε := sub_pos.mpr hlt_real
    obtain ⟨α', vPoly, ω₀, hsos, hα'⟩ := exists_isSOSAdmissible_lt_add fPoly gPoly hPoly φ ψ c
      hT hArch0 hArch hd hε
    refine eventually_atTop.mpr ⟨ω₀, fun ω hω ↦ ?_⟩
    have hlt_b : α' + ∑ j : Fin m, β j * c j < b := by
      dsimp [ε] at hα'
      linarith
    exact (sosOptimalValue_le_of_admissible (hsos ω hω)).trans_lt (EReal.coe_lt_coe_iff.mpr hlt_b)

end SpaceTimeApproxAndConvergence

end Papers.arxiv_2209_07432
