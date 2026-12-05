module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakov Itin, "Hilbert's energy-momentum
   tensor extended", arXiv:2211.03092 (v1), https://arxiv.org/abs/2211.03092. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03092.ScalarField

/-!
# Vacuum Electromagnetism: Field Equations, Tracelessness, Hodge Symmetry, and Mixed Stress Tensor

This module formalizes Section 4.2 ("Electromagnetism in vacuum", `main.tex` lines 732–766) of
Yakov Itin, *Hilbert's energy-momentum tensor extended* (`arXiv:2211.03092v1`):

1. **Variational field equation `d(*F) = J` (`main.tex` lines 737–745)**:
   `vacuumEM_eulerLagrange_iff` (for `L = -(1 / 2) F ∧ *F + A ∧ J`) and
   `vacuumEM_minusCoupling_eulerLagrange_iff` (showing `-(1 / 2) F ∧ *F - A ∧ J` yields
   `d(*F) = -J` since `(-1)^{p - 1} = (-1)^1 = -1`).
2. **Hilbert energy-momentum current and `4`D tracelessness (`main.tex` lines 748–752)**:
   `vacuumEM_hilbertCurrent_eq` and `vacuumEM_hilbertCurrent_traceless`.
3. **Exact mixed energy-momentum tensor `Θ_α^β` and metric Hodge-star symmetry `W = 0`
   (`main.tex` lines 752–765)**:
   - `twoForm_mixedTensor_eq` proves the exact component formula
     `Θ_α^β = -L δ_α^β - ∑_μ F_{αμ} H^{μβ}` for any `2`-form `F` and dual `(n - 2)`-form
     `H = (1 / 2) ∑_{ρ,σ} H^{ρσ} (e_ρ ⌋ (e_σ ⌋ vol))` (repairing the stray `1 / 2` coefficient and
     sign on `main.tex` line 763).
   - `skewCurrentForm_coframeHodgeDual_twoForm_eq_zero` proves algebraically that for any symmetric
     metric `η^{αβ}` in dimension `n ≥ 2`, the Hodge-star Maxwell current satisfies `W = 0` (hence
     `Θ^{αν} = Θ^{να}` by `skewCurrentForm_eq_zero_iff_raisedTensor_symm`).
   - `not_em_mixedTensor_half_factor_minkowski` provides a concrete `4`-dimensional Minkowski
     counterexample refuting the factor `1 / 2` in `main.tex` line 763.

## Main declarations

- `Papers.arxiv_2211_03092.vacuumEM_eulerLagrange_iff`,
  `Papers.arxiv_2211_03092.vacuumEM_minusCoupling_eulerLagrange_iff`
- `Papers.arxiv_2211_03092.vacuumEM_hilbertCurrent_eq`,
  `Papers.arxiv_2211_03092.vacuumEM_hilbertCurrent_traceless`
- `Papers.arxiv_2211_03092.twoForm_mixedTensor_eq`,
  `Papers.arxiv_2211_03092.coframeHodgeDual_twoForm_eq_sum`,
  `Papers.arxiv_2211_03092.skewCurrentForm_coframeHodgeDual_twoForm_eq_zero`,
  `Papers.arxiv_2211_03092.not_em_mixedTensor_half_factor_minkowski`

## Source correspondence

- `main.tex` (`arXiv:2211.03092v1`):
  - Section 4.2, `\label{3.1--3}` (lines 732–766): `vacuumEM_eulerLagrange_iff`,
    `vacuumEM_hilbertCurrent_eq`, `vacuumEM_hilbertCurrent_traceless`, `twoForm_mixedTensor_eq`,
    `skewCurrentForm_coframeHodgeDual_twoForm_eq_zero`, `not_em_mixedTensor_half_factor_minkowski`.

## Formalization Notes

1. In `main.tex` line 740, `L = -(1 / 2) F ∧ *F - A ∧ J` has `p = 2` (`p - 1 = 1`), so integrating
   `d(δA) ∧ *F = d(δA ∧ *F) + δA ∧ d(*F)` by parts gives `d(*F) = -J`
   (`vacuumEM_minusCoupling_eulerLagrange_iff`), whereas `-(1 / 2) F ∧ *F + A ∧ J` (matching
   `-(-1)^{p - 1} A ∧ J` in `sourcedMaxwellActionDiff`) gives `d(*F) = J`
   (`vacuumEM_eulerLagrange_iff`).
2. In `main.tex` line 763 (marked `%{\color{red}@@@@@}` in `main.tex` line 761), substituting
   `\label{3.1--3}` into `\label{3.1--10x}` yields `Θ_α^β = -L δ_α^β - ∑_μ F_{αμ} H^{μβ}`
   (`twoForm_mixedTensor_eq`) with coefficient `1` on `∑_μ F_{αμ} H^{μβ}`; replacing `1` by `1 / 2`
   breaks `4`-dimensional tracelessness (`not_em_mixedTensor_half_factor_minkowski`).
-/

public section

noncomputable section

open Bundle Function Manifold Set TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2211_03092

section VacuumElectromagnetism

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Variational Maxwell field equation `d(*F) = J` in vacuum (`main.tex` line 745).**
For `F = dA` (`A : Ω^1(M)`) and `L = -(1 / 2) F ∧ *F + A ∧ J` (`p' = 1`, `-(-1)^1 = +1`),
`d(*dA) = J` holds if and only if `sourcedMaxwellActionDiff` is stationary at `s = 0` for all
compactly supported `1`-form perturbations `δA`. -/
theorem vacuumEM_eulerLagrange_iff [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
    (C : SmoothCoframe I M 4) (ηInv : Matrix (Fin 4) (Fin 4) ℝ) (hη : ηInv.IsSymm)
    (vol : TwistedForm I M ℝ 4) (J : TwistedForm I M ℝ 3) (A : SmoothForm I M ℝ 1) :
    TwistedForm.extDeriv 2
        (C.coframeHodgeTypeMap ηInv hη vol (show 2 + 2 = 4 by rfl) (mextDerivₗ I 1 A)) = J ↔
      ∀ δA : SmoothForm I M ℝ 1,
        IsCompact (_root_.tsupport (α := E [⋀^Fin 1]→L[ℝ] ℝ) δA.1) →
        HasDerivAt
          (sourcedMaxwellActionDiff
            (C.coframeHodgeTypeMap ηInv hη vol (show 2 + 2 = 4 by rfl))
            (show 1 + 3 = 4 by rfl) J A δA)
          0 0 := by
  exact euler_lagrange_sourced_iff C (C.coframeHodgeTypeMap ηInv hη vol (show 2 + 2 = 4 by rfl))
    (show 1 + 3 = 4 by rfl) J A

/-- With the `-A ∧ J` coupling written on `main.tex` line 740 (`L = -(1 / 2) F ∧ *F - A ∧ J`),
stationarity for compactly supported `1`-form perturbations `δA` yields `d(*dA) = -J`. -/
theorem vacuumEM_minusCoupling_eulerLagrange_iff [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] (C : SmoothCoframe I M 4) (ηInv : Matrix (Fin 4) (Fin 4) ℝ)
    (hη : ηInv.IsSymm) (vol : TwistedForm I M ℝ 4) (J : TwistedForm I M ℝ 3)
    (A : SmoothForm I M ℝ 1) :
    TwistedForm.extDeriv 2
        (C.coframeHodgeTypeMap ηInv hη vol (show 2 + 2 = 4 by rfl) (mextDerivₗ I 1 A)) = -J ↔
      ∀ δA : SmoothForm I M ℝ 1,
        IsCompact (_root_.tsupport (α := E [⋀^Fin 1]→L[ℝ] ℝ) δA.1) →
        HasDerivAt
          (sourcedMaxwellActionDiff
            (C.coframeHodgeTypeMap ηInv hη vol (show 2 + 2 = 4 by rfl))
            (show 1 + 3 = 4 by rfl) (-J) A δA)
          0 0 := by
  exact euler_lagrange_sourced_iff C (C.coframeHodgeTypeMap ηInv hη vol (show 2 + 2 = 4 by rfl))
    (show 1 + 3 = 4 by rfl) (-J) A

/-- **Hilbert energy-momentum current of `4`-dimensional electromagnetism (`main.tex` line 749).**
For `F : Ω^2(M)` and `H : Ω^2_tw(M)`, `Σ_α = (1 / 2) ((e_α ⌋ H) ∧ F - (e_α ⌋ F) ∧ H)`, and
`-Σ_α = (1 / 2) ((e_α ⌋ F) ∧ H - (e_α ⌋ H) ∧ F)`. -/
theorem vacuumEM_hilbertCurrent_eq (C : SmoothCoframe I M 4) (F : SmoothForm I M ℝ 2)
    (H : TwistedForm I M ℝ 2) (α : Fin 4) :
    hilbertCurrent C (show 2 + 2 = 3 + 1 by rfl) F H α =
      (2⁻¹ : ℝ) •
        (TwistedForm.cast (show 1 + 2 = 3 by rfl)
            (TwistedForm.wedgeRight (H.interior (C.frame α)) F) -
          TwistedForm.cast (show 1 + 2 = 3 by rfl)
            (TwistedForm.wedgeLeft (F.interior (C.frame α)) H)) := by
  rw [hilbertCurrent_def]
  congr 1
  simp only [neg_one_sq, one_smul, wedgeInteriorRight_succ, interiorWedgeLeft_succ]
  congr 1
  rw [TwistedForm.wedgeLeft_comm F (H.interior (C.frame α)), mul_one, neg_one_sq, one_smul,
    TwistedForm.cast_cast]

/-- **`4`-dimensional tracelessness of the electromagnetic Hilbert current (`main.tex` line 752).**
For `p = 2, q = 2, n = 4`, `∑_α ϑ^α ∧ Σ_α = 0` unconditionally. -/
theorem vacuumEM_hilbertCurrent_traceless (C : SmoothCoframe I M 4) (F : SmoothForm I M ℝ 2)
    (H : TwistedForm I M ℝ 2) :
    (∑ α : Fin 4,
      TwistedForm.cast (Nat.add_comm 1 3)
        (TwistedForm.wedgeLeft (C.coframe α)
          (hilbertCurrent C (show 2 + 2 = 3 + 1 by rfl) F H α))) = 0 := by
  rw [sum_coframe_wedge_hilbertCurrent C (show 2 + 2 = 3 + 1 by rfl) F H]
  norm_num

/-- **Exact mixed energy-momentum tensor `Θ_α^β` for `2`-form Maxwell-type models (`main.tex`
`\label{3.1--3}` and repaired line 763).**
For any `2`-form `F` (`2 + k = n`) and skew-symmetric components `HComp ρ σ = -HComp σ ρ` defining
`H = (1 / 2) ∑_{ρ,σ} HComp ρ σ • (e_ρ ⌋ (e_σ ⌋ vol))`,
`Θ_α^β = -L δ_α^β - ∑_μ F_{αμ} H^{μβ}` (with coefficient `1`, not `1 / 2`). -/
theorem twoForm_mixedTensor_eq {n k : ℕ} (C : SmoothCoframe I M n) (vol : TwistedForm I M ℝ n)
    (hvol : IsVolumeElement vol) (hk : 2 + k = n) (F : SmoothForm I M ℝ 2)
    (HComp : Fin n → Fin n → C^∞⟮I, M; ℝ⟯)
    (hskew : ∀ ρ σ : Fin n, HComp σ ρ = -HComp ρ σ) (α β : Fin n) :
    let H : TwistedForm I M ℝ k :=
      (2⁻¹ : ℝ) •
        ∑ ρ : Fin n, ∑ σ : Fin n,
          HComp ρ σ •
            (((TwistedForm.cast (show n = (k + 1) + 1 by omega) vol).interior
              (C.frame σ)).interior (C.frame ρ))
    let h1m : 1 + (k + 1) = n := by omega
    let hpq : 2 + k = (k + 1) + 1 := by omega
    energyMomentumMixedTensor C vol hvol h1m (hilbertCurrent C hpq F H) α β =
      -C.topFormRatio vol hvol (maxwellLagrangianForm hk F H) * kroneckerFun α β -
        ∑ μ : Fin n, C.untwistedComponent F ![α, μ] * HComp μ β := by
  intro H h1m hpq
  have hdef :
      energyMomentumMixedTensor C vol hvol h1m (hilbertCurrent C hpq F H) α β =
        C.topFormRatio vol hvol
          (TwistedForm.cast h1m
            (TwistedForm.wedgeLeft (C.coframe β) (hilbertCurrent C hpq F H α))) :=
    (C.eq_topFormRatio_iff vol hvol _ _).mp
      (coframe_wedge_current_eq_mixedTensor C vol hvol h1m (hilbertCurrent C hpq F H) α β).symm
  rw [hdef]; symm
  rw [← C.eq_topFormRatio_iff vol hvol, eq_comm, hilbertCurrent_eq_neg_interior_lagrangian_sub]
  rw [LinearMap.map_sub, map_sub, LinearMap.map_neg, map_neg]
  -- First piece: `- ϑ^β ∧ (e_α ⌋ L) = (-L_scalar * δ_{αβ}) • vol`:
  have hL_eq :
      maxwellLagrangianForm hpq F H =
        TwistedForm.cast (show n = (k + 1) + 1 by omega)
          (C.topFormRatio vol hvol (maxwellLagrangianForm hk F H) • vol) := by
    rw [C.topFormRatio_smul_vol vol hvol, maxwellLagrangianForm_def, maxwellLagrangianForm_def,
      LinearEquiv.map_smul, TwistedForm.cast_cast]
  have hpiece1 :
      -TwistedForm.cast h1m
          (TwistedForm.wedgeLeft (C.coframe β)
            ((maxwellLagrangianForm hpq F H).interior (C.frame α))) =
        (-C.topFormRatio vol hvol (maxwellLagrangianForm hk F H) * kroneckerFun α β) • vol := by
    rw [hL_eq, TwistedForm.cast_smul_contMDiffMap, TwistedForm.interior_smul_contMDiffMap,
      TwistedForm.wedgeLeft_smul_contMDiffMap_right, TwistedForm.cast_smul_contMDiffMap]
    have hwed :
        TwistedForm.cast h1m
          (TwistedForm.wedgeLeft (C.coframe β)
            ((TwistedForm.cast (show n = (k + 1) + 1 by omega) vol).interior (C.frame α))) =
        (kroneckerFun (I := I) (M := M) α β) • vol := by
      have hrev : C.revBasisForm ![β] = C.coframe β := by
        rw [SmoothCoframe.revBasisForm_succ, SmoothCoframe.revBasisForm_zero]
        have hw := wedge_ofFunction_left (I := I) (M := M) (1 : C^∞⟮I, M; ℝ⟯) (C.coframe β)
        rwa [one_smul, castUntwisted_rfl] at hw
      have hw :=
        C.wedge_revBasisForm_iteratedInterior (show (k + 1) + 1 = n by omega) vol ![β] ![α]
      rw [hrev] at hw
      simp only [SmoothCoframe.iteratedInterior_succ, SmoothCoframe.iteratedInterior_zero,
        TwistedForm.cast_cast, Matrix.cons_val_zero] at hw
      rw [hw, kroneckerFun_comm]
      have hcf :
          kroneckerFun (I := I) (M := M) β α =
            Matrix.det (Matrix.of fun r s : Fin 1 ↦
              if ![β] r = ![α] s then (1 : ℝ) else 0) • (1 : C^∞⟮I, M; ℝ⟯) := by
        ext x
        simp only [ContMDiffMap.coe_smul, ContMDiffMap.coe_one, Pi.smul_apply, Pi.one_apply,
          Matrix.det_fin_one, Matrix.of_apply, Matrix.cons_val_zero, kroneckerFun_apply,
          smul_eq_mul, mul_one]
        by_cases h1 : β = α <;> simp [h1]
      rw [hcf, smul_assoc, one_smul]
    rw [hwed, smul_smul, ← neg_smul, neg_mul]
  -- Second piece: `ϑ^β ∧ ((e_α ⌋ F) ∧ H) = (∑_μ F_{αμ} H^{μβ}) • vol`:
  have hF_int :
      F.interior (C.frame α) =
        ∑ μ : Fin n, C.untwistedComponent F ![α, μ] • C.coframe μ := by
    refine C.ext_untwisted_of_frame fun x idx ↦ ?_
    have hv : (fun j : Fin 1 ↦ C.frame (idx j) x) = ![C.frame (idx 0) x] := by
      ext i; fin_cases i; rfl
    rw [smoothForm_sum_apply, SmoothForm.interior_apply, hv, Finset.sum_eq_single (idx 0)]
    · rw [SmoothForm.smul_contMDiffMap_apply, C.coframe_apply_frame, smul_eq_mul,
        show (if idx 0 = idx 0 then (1 : ℝ) else 0) = 1 by simp, mul_one,
        C.untwistedComponent_apply]
      congr 1
      ext j; fin_cases j <;> rfl
    · intro μ _ hne
      rw [SmoothForm.smul_contMDiffMap_apply, C.coframe_apply_frame, smul_eq_mul]
      simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hpiece2 :
      TwistedForm.cast h1m
          (TwistedForm.wedgeLeft (C.coframe β) (interiorWedgeLeft hpq (C.frame α) F H)) =
        (∑ μ : Fin n, C.untwistedComponent F ![α, μ] * HComp μ β) • vol := by
    rw [interiorWedgeLeft_succ, wedgeLeft_cast_right, TwistedForm.cast_cast]
    have hw_assoc := congrArg (TwistedForm.cast (show (1 + 1) + k = n by omega))
      (TwistedForm.wedgeLeft_wedge (C.coframe β) (F.interior (C.frame α)) H)
    rw [TwistedForm.cast_cast] at hw_assoc
    rw [← hw_assoc, hF_int]
    simp only [map_sum, LinearMap.sum_apply, wedge_smul_contMDiffMap_right,
      TwistedForm.wedgeLeft_smul_contMDiffMap_left, TwistedForm.cast_smul_contMDiffMap,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hrev2 : SmoothForm.wedge (C.coframe β) (C.coframe μ) = C.revBasisForm ![μ, β] := by
      rw [SmoothCoframe.revBasisForm_succ, SmoothCoframe.revBasisForm_succ,
        SmoothCoframe.revBasisForm_zero]
      have hw1 := wedge_ofFunction_left (I := I) (M := M) (1 : C^∞⟮I, M; ℝ⟯) (C.coframe β)
      rw [one_smul, castUntwisted_rfl] at hw1
      change SmoothForm.wedge (C.coframe β) (C.coframe μ) =
        SmoothForm.wedge (SmoothForm.wedge (SmoothForm.ofFunction 1) (C.coframe β)) (C.coframe μ)
      rw [hw1]
    have hH_wed :
        TwistedForm.cast (show (1 + 1) + k = n by omega)
          (TwistedForm.wedgeLeft (SmoothForm.wedge (C.coframe β) (C.coframe μ)) H) =
        HComp μ β • vol := by
      simp only [H, hrev2, LinearMap.map_smul, LinearEquiv.map_smul, map_sum,
        TwistedForm.wedgeLeft_smul_contMDiffMap_right, TwistedForm.cast_smul_contMDiffMap]
      have hit2 (ρ σ : Fin n) :
          (((TwistedForm.cast (show n = (k + 1) + 1 by omega) vol).interior
            (C.frame σ)).interior (C.frame ρ)) =
          C.iteratedInterior (TwistedForm.cast (show n = k + 2 by omega) vol) ![ρ, σ] := by
        simp only [SmoothCoframe.iteratedInterior_succ, SmoothCoframe.iteratedInterior_zero,
          TwistedForm.cast_cast, Matrix.cons_val_zero]
        rfl
      have hdet (ρ σ : Fin n) :
          TwistedForm.cast (show 2 + k = n by omega)
            (TwistedForm.wedgeLeft (C.revBasisForm ![μ, β])
              (((TwistedForm.cast (show n = (k + 1) + 1 by omega) vol).interior
                (C.frame σ)).interior (C.frame ρ))) =
          ((kroneckerFun μ ρ * kroneckerFun β σ -
              kroneckerFun μ σ * kroneckerFun β ρ : C^∞⟮I, M; ℝ⟯)) • vol := by
        rw [hit2, C.wedge_revBasisForm_iteratedInterior (show k + 2 = n by omega) vol ![μ, β]
          ![ρ, σ]]
        have hcf :
            (kroneckerFun μ ρ * kroneckerFun β σ -
                kroneckerFun μ σ * kroneckerFun β ρ : C^∞⟮I, M; ℝ⟯) =
              Matrix.det (Matrix.of fun r s : Fin 2 ↦
                if ![μ, β] r = ![ρ, σ] s then (1 : ℝ) else 0) • (1 : C^∞⟮I, M; ℝ⟯) := by
          ext x
          simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, ContMDiffMap.coe_smul,
            ContMDiffMap.coe_one, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, Pi.one_apply,
            Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            kroneckerFun_apply, smul_eq_mul, mul_one]
          by_cases h1 : μ = ρ <;> by_cases h2 : β = σ <;>
            by_cases h3 : μ = σ <;> by_cases h4 : β = ρ <;>
            simp [h1, h2, h3, h4]
        rw [hcf, smul_assoc, one_smul]
      change (2⁻¹ : ℝ) •
          (∑ ρ : Fin n, ∑ σ : Fin n,
            HComp ρ σ •
              TwistedForm.cast (show 2 + k = n by omega)
                (TwistedForm.wedgeLeft (C.revBasisForm ![μ, β])
                  (((TwistedForm.cast (show n = (k + 1) + 1 by omega) vol).interior
                    (C.frame σ)).interior (C.frame ρ)))) = _
      simp_rw [hdet, smul_smul, ← Finset.sum_smul, mul_sub, Finset.sum_sub_distrib]
      have hs1 :
          (∑ ρ : Fin n, ∑ σ : Fin n, HComp ρ σ * (kroneckerFun μ ρ * kroneckerFun β σ)) =
            HComp μ β := by
        rw [Finset.sum_eq_single μ]
        · rw [Finset.sum_eq_single β]
          · simp
          · intro σ _ hne; rw [kroneckerFun_of_ne (Ne.symm hne), mul_zero, mul_zero]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro ρ _ hne
          refine Finset.sum_eq_zero fun σ _ ↦ ?_
          rw [kroneckerFun_of_ne (Ne.symm hne), zero_mul, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hs2 :
          (∑ ρ : Fin n, ∑ σ : Fin n, HComp ρ σ * (kroneckerFun μ σ * kroneckerFun β ρ)) =
            HComp β μ := by
        rw [Finset.sum_eq_single β]
        · rw [Finset.sum_eq_single μ]
          · simp
          · intro σ _ hne; rw [kroneckerFun_of_ne (Ne.symm hne), zero_mul, mul_zero]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro ρ _ hne
          refine Finset.sum_eq_zero fun σ _ ↦ ?_
          rw [kroneckerFun_of_ne (Ne.symm hne), mul_zero, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hs1, hs2, hskew μ β, sub_neg_eq_add, add_smul, ← two_smul ℝ, smul_smul,
        inv_mul_cancel₀ two_ne_zero, one_smul]
    rw [hH_wed, smul_smul]
  rw [sub_eq_add_neg, hpiece1, hpiece2, ← neg_smul, ← add_smul, sub_eq_add_neg]

/-- Expansion of the metric coframe Hodge dual `*F` of any `2`-form `F` in the contraction basis
`e_ρ ⌋ (e_σ ⌋ vol)`. -/
theorem coframeHodgeDual_twoForm_eq_sum {n k : ℕ} (C : SmoothCoframe I M n)
    (ηInv : Matrix (Fin n) (Fin n) ℝ) (vol : TwistedForm I M ℝ n) (hk : 2 + k = n)
    (F : SmoothForm I M ℝ 2) :
    C.coframeHodgeDual ηInv vol hk F =
      (2⁻¹ : ℝ) •
        ∑ ρ : Fin n, ∑ σ : Fin n,
          (∑ a : Fin n, ∑ b : Fin n, (ηInv a σ * ηInv b ρ) • C.untwistedComponent F ![a, b]) •
            (((TwistedForm.cast (show n = (k + 1) + 1 by omega) vol).interior
              (C.frame σ)).interior (C.frame ρ)) := by
  rw [C.coframeHodgeDual_apply]
  have hfac : ((2 : ℕ).factorial : ℝ)⁻¹ = (2⁻¹ : ℝ) := by norm_num
  rw [hfac]
  congr 1
  let e2 : Fin n × Fin n ≃ (Fin 2 → Fin n) :=
    { toFun := fun ⟨a, b⟩ ↦ ![a, b]
      invFun := fun f ↦ (f 0, f 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun f ↦ by ext i; fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e2
    (fun x : Fin n × Fin n ↦ C.untwistedComponent F ![x.1, x.2] •
      C.coframeHodgeBasis ηInv vol (by omega) ![x.1, x.2])
    (fun I : Fin 2 → Fin n ↦ C.untwistedComponent F I •
      C.coframeHodgeBasis ηInv vol (by omega) I)
    (fun ⟨_, _⟩ ↦ rfl), Fintype.sum_prod_type]
  have hbasis (a b : Fin n) :
      C.coframeHodgeBasis ηInv vol (by omega) ![a, b] =
        ∑ ρ : Fin n, ∑ σ : Fin n,
          (ηInv a σ * ηInv b ρ) •
            (((TwistedForm.cast (show n = (k + 1) + 1 by omega) vol).interior
              (C.frame σ)).interior (C.frame ρ)) := by
    rw [C.coframeHodgeBasis_def, ← Fintype.sum_equiv e2
      (fun x : Fin n × Fin n ↦
        (∏ r : Fin 2, ηInv (![a, b] r) (![x.1, x.2] r)) •
          C.iteratedInterior (TwistedForm.cast (by omega) vol) (![x.1, x.2] ∘ Fin.rev))
      (fun β : Fin 2 → Fin n ↦
        (∏ r : Fin 2, ηInv (![a, b] r) (β r)) •
          C.iteratedInterior (TwistedForm.cast (by omega) vol) (β ∘ Fin.rev))
      (fun ⟨_, _⟩ ↦ rfl), Fintype.sum_prod_type]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1
    simp only [SmoothCoframe.iteratedInterior_succ, SmoothCoframe.iteratedInterior_zero,
      TwistedForm.cast_cast, Function.comp_apply]
    have h0 : Fin.rev (0 : Fin 2) = 1 := rfl
    have h1 : Fin.rev (Fin.succ (0 : Fin 1)) = (0 : Fin 2) := rfl
    rw [h0, h1, Matrix.cons_val_one, Matrix.cons_val_zero]; rfl
  simp_rw [hbasis, Finset.smul_sum, Finset.sum_smul]
  -- Pointwise rearrange quadruple sum `(a, b, ρ, σ)` to `(ρ, σ, a, b)`:
  ext1; apply Subtype.ext; funext p; ext vec
  simp only [TwistedForm.toCoverForm_sum, TwistedForm.toCoverForm_smul_contMDiffMap,
    TwistedForm.toCoverForm_smul_real, smoothForm_sum_apply, SmoothForm.smul_contMDiffMap_apply,
    SmoothForm.smul_toRoughForm, TwistedForm.liftSmoothFun_apply, ContMDiffMap.coe_smul,
    Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  trans (∑ a : Fin n, ∑ ρ : Fin n, ∑ b : Fin n, ∑ σ : Fin n,
    C.untwistedComponent F ![a, b] p.proj *
      (ηInv a σ * ηInv b ρ *
        (((TwistedForm.cast (show n = (k + 1) + 1 by omega) vol).interior (C.frame σ)).interior
          (C.frame ρ)).toCoverForm.1 p vec))
  · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  trans (∑ ρ : Fin n, ∑ a : Fin n, ∑ σ : Fin n, ∑ b : Fin n,
    C.untwistedComponent F ![a, b] p.proj *
      (ηInv a σ * ηInv b ρ *
        (((TwistedForm.cast (show n = (k + 1) + 1 by omega) vol).interior (C.frame σ)).interior
          (C.frame ρ)).toCoverForm.1 p vec))
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  · refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ by ring

/-- **Lorentzian / metric Hodge-star symmetry `W = 0` (`main.tex` line 752).**
For any symmetric inverse metric `ηInv` in dimension `n = 2 + k` and any `2`-form `F`, the Hilbert
energy-momentum current of `F` and `*F` is symmetric (`skewCurrentForm = 0`). -/
theorem skewCurrentForm_coframeHodgeDual_twoForm_eq_zero {n k : ℕ} (C : SmoothCoframe I M n)
    (ηInv : Matrix (Fin n) (Fin n) ℝ) (hη : ηInv.IsSymm) (vol : TwistedForm I M ℝ n)
    (hvol : IsVolumeElement vol) (hk : 2 + k = n) (F : SmoothForm I M ℝ 2) :
    skewCurrentForm C ηInv
      (hilbertCurrent C (show 2 + k = (k + 1) + 1 by omega) F
        (C.coframeHodgeDual ηInv vol hk F)) = 0 := by
  rw [skewCurrentForm_eq_zero_iff_raisedTensor_symm C ηInv vol hvol
    (show 1 + (k + 1) = n by omega)]
  intro α ν
  let HComp (ρ σ : Fin n) : C^∞⟮I, M; ℝ⟯ :=
    ∑ a : Fin n, ∑ b : Fin n, (ηInv a σ * ηInv b ρ) • C.untwistedComponent F ![a, b]
  have hF_skew (a b : Fin n) :
      C.untwistedComponent F ![b, a] = -C.untwistedComponent F ![a, b] := by
    ext x
    rw [C.untwistedComponent_apply, ContMDiffMap.coe_neg, Pi.neg_apply, C.untwistedComponent_apply]
    let σ_swap : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    have hperm := (F.1 x).toAlternatingMap.map_perm (fun j ↦ C.frame (![a, b] j) x) σ_swap
    rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), Units.neg_smul, one_smul] at hperm
    have hfun : ((fun j : Fin 2 ↦ C.frame (![a, b] j) x) ∘ ⇑σ_swap) =
        fun j : Fin 2 ↦ C.frame (![b, a] j) x := by
      ext j; fin_cases j <;> rfl
    rw [hfun] at hperm
    exact hperm
  have hH_skew (ρ σ : Fin n) : HComp σ ρ = -HComp ρ σ := by
    simp only [HComp, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hF_skew a b, smul_neg, mul_comm (ηInv b ρ)]
  let H : TwistedForm I M ℝ k :=
    (2⁻¹ : ℝ) • ∑ ρ : Fin n, ∑ σ : Fin n,
      HComp ρ σ •
        (((TwistedForm.cast (show n = (k + 1) + 1 by omega) vol).interior
          (C.frame σ)).interior (C.frame ρ))
  have hmixed (r s : Fin n) :
      energyMomentumMixedTensor C vol hvol (show 1 + (k + 1) = n by omega)
        (hilbertCurrent C (show 2 + k = (k + 1) + 1 by omega) F H) r s =
      -C.topFormRatio vol hvol (maxwellLagrangianForm hk F H) * kroneckerFun r s -
        ∑ μ : Fin n, C.untwistedComponent F ![r, μ] * HComp μ s :=
    twoForm_mixedTensor_eq C vol hvol hk F HComp hH_skew r s
  have hH_eq : C.coframeHodgeDual ηInv vol hk F = H :=
    coframeHodgeDual_twoForm_eq_sum C ηInv vol hk F
  rw [hH_eq, energyMomentumRaisedTensor_def, energyMomentumRaisedTensor_def]
  simp_rw [hmixed]
  ext x
  simp only [HComp, ContMDiffMap.coe_sum, ContMDiffMap.coe_smul, ContMDiffMap.coe_sub,
    ContMDiffMap.coe_mul, ContMDiffMap.coe_neg, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
    Pi.mul_apply, Pi.neg_apply, smul_eq_mul, kroneckerFun_apply]
  set Lx := C.topFormRatio vol hvol (maxwellLagrangianForm hk F H) x
  have hdiag :
      (∑ β : Fin n, ηInv α β * (-Lx * if β = ν then 1 else 0)) =
        ∑ β : Fin n, ηInv ν β * (-Lx * if β = α then 1 else 0) := by
    rw [Finset.sum_eq_single ν, Finset.sum_eq_single α]
    · simp [hη.apply α ν]
    · intro β _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro β _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hquad :
      (∑ β : Fin n, ηInv α β *
          ∑ μ : Fin n, C.untwistedComponent F ![β, μ] x *
            ∑ a : Fin n, ∑ b : Fin n,
              ηInv a ν * ηInv b μ * C.untwistedComponent F ![a, b] x) =
        ∑ β : Fin n, ηInv ν β *
          ∑ μ : Fin n, C.untwistedComponent F ![β, μ] x *
            ∑ a : Fin n, ∑ b : Fin n,
              ηInv a α * ηInv b μ * C.untwistedComponent F ![a, b] x := by
    simp_rw [Finset.mul_sum]
    -- Both sides are quadruple sums over `(β, μ, a, b)`; swap `(β, μ) ↔ (a, b)`:
    trans (∑ a : Fin n, ∑ b : Fin n, ∑ β : Fin n, ∑ μ : Fin n,
      ηInv α β *
        (C.untwistedComponent F ![β, μ] x *
          (ηInv a ν * ηInv b μ * C.untwistedComponent F ![a, b] x)))
    · rw [Finset.sum_comm]
      conv_lhs => arg 2; ext μ; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext β; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    · refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun μ _ ↦
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hη.apply β ν, hη.apply a α, hη.apply b μ]
      ring
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hdiag, hquad]

/-- **Concrete 4D Minkowski counterexample to the stray factor `1 / 2` in `main.tex` line 763.**
For the magnetic `2`-form `F = dx^1 ∧ dx^2` on `Fin 4 → ℝ` with `minkowskiCoframe`,
`minkowskiVolumeForm`, and `minkowskiMetric`, the expression `±L δ_α^β - (1 / 2) ∑_μ F_{αμ} H^{μβ}`
has non-zero trace `±1` at `0 : Fin 4 → ℝ` and therefore cannot equal the traceless mixed tensor
`Θ(±Σ)_α^β`. -/
theorem not_em_mixedTensor_half_factor_minkowski :
    ∃ (F : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) ℝ 2)
      (HComp : Fin 4 → Fin 4 → C^∞⟮𝓘(ℝ, Fin 4 → ℝ), Fin 4 → ℝ; ℝ⟯),
      (∀ ρ σ, HComp σ ρ = -HComp ρ σ) ∧
      let H : TwistedForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) ℝ 2 :=
        (2⁻¹ : ℝ) •
          ∑ ρ : Fin 4, ∑ σ : Fin 4,
            HComp ρ σ •
              ((minkowskiVolumeForm.interior (minkowskiCoframe.frame σ)).interior
                (minkowskiCoframe.frame ρ))
      minkowskiCoframe.coframeHodgeDual minkowskiMetric minkowskiVolumeForm
          (show 2 + 2 = 4 by rfl) F = H ∧
      (¬ ∀ α β : Fin 4,
        energyMomentumMixedTensor minkowskiCoframe minkowskiVolumeForm
            isVolumeElement_minkowskiVolumeForm (show 1 + 3 = 4 by rfl)
            (hilbertCurrent minkowskiCoframe (show 2 + 2 = 3 + 1 by rfl) F H) α β =
          minkowskiCoframe.topFormRatio minkowskiVolumeForm isVolumeElement_minkowskiVolumeForm
              (maxwellLagrangianForm (show 2 + 2 = 4 by rfl) F H) *
            kroneckerFun α β -
          (2⁻¹ : ℝ) • ∑ μ : Fin 4, minkowskiCoframe.untwistedComponent F ![α, μ] * HComp μ β) ∧
      (¬ ∀ α β : Fin 4,
        energyMomentumMixedTensor minkowskiCoframe minkowskiVolumeForm
            isVolumeElement_minkowskiVolumeForm (show 1 + 3 = 4 by rfl)
            (hilbertCurrent minkowskiCoframe (show 2 + 2 = 3 + 1 by rfl) F H) α β =
          -minkowskiCoframe.topFormRatio minkowskiVolumeForm isVolumeElement_minkowskiVolumeForm
              (maxwellLagrangianForm (show 2 + 2 = 4 by rfl) F H) *
            kroneckerFun α β -
          (2⁻¹ : ℝ) • ∑ μ : Fin 4, minkowskiCoframe.untwistedComponent F ![α, μ] * HComp μ β) := by
  let C := minkowskiCoframe
  let vol := minkowskiVolumeForm
  let hvol := isVolumeElement_minkowskiVolumeForm
  let h13 : 1 + 3 = 4 := rfl
  let h22_31 : 2 + 2 = 3 + 1 := rfl
  let h22_4 : 2 + 2 = 4 := rfl
  let F : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) ℝ 2 := C.basisForm ![1, 2]
  let HComp (ρ σ : Fin 4) : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), Fin 4 → ℝ; ℝ⟯ :=
    ∑ a : Fin 4, ∑ b : Fin 4, (minkowskiMetric a σ * minkowskiMetric b ρ) •
      C.untwistedComponent F ![a, b]
  have hF_comp (a b : Fin 4) (x : Fin 4 → ℝ) :
      C.untwistedComponent F ![a, b] x =
        (if (1 : Fin 4) = a then 1 else 0) * (if (2 : Fin 4) = b then 1 else 0) -
          (if (1 : Fin 4) = b then 1 else 0) * (if (2 : Fin 4) = a then 1 else 0) := by
    rw [C.untwistedComponent_apply, C.basisForm_apply_frame, Matrix.det_fin_two]
    rfl
  have hH_skew (ρ σ : Fin 4) : HComp σ ρ = -HComp ρ σ := by
    ext x
    simp only [HComp, ContMDiffMap.coe_sum, ContMDiffMap.coe_smul, ContMDiffMap.coe_neg,
      Finset.sum_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, hF_comp]
    rw [← Finset.sum_neg_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  let H : TwistedForm 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) ℝ 2 :=
    (2⁻¹ : ℝ) •
      ∑ ρ : Fin 4, ∑ σ : Fin 4,
        HComp ρ σ • ((vol.interior (C.frame σ)).interior (C.frame ρ))
  have hH_eq : C.coframeHodgeDual minkowskiMetric vol h22_4 F = H := by
    simpa [H, HComp, TwistedForm.cast_rfl] using
      coframeHodgeDual_twoForm_eq_sum C minkowskiMetric vol h22_4 F
  -- Check trace of true `Θ` is `0`:
  have htrace_zero :
      (∑ α : Fin 4,
        energyMomentumMixedTensor C vol hvol h13 (hilbertCurrent C h22_31 F H) α α
          (0 : Fin 4 → ℝ)) = 0 := by
    have htop := sum_coframe_wedge_current_eq_trace C vol hvol h13
      (hilbertCurrent C h22_31 F H)
    rw [vacuumEM_hilbertCurrent_traceless C F H] at htop
    have hr := (C.eq_topFormRatio_iff vol hvol _ 0).mp htop.symm
    have hr0 : C.topFormRatio vol hvol 0 = 0 := by
      symm; rw [← C.eq_topFormRatio_iff vol hvol, zero_smul]
    rw [hr0] at hr
    have hx := congrArg (fun f : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), Fin 4 → ℝ; ℝ⟯ ↦ f 0) hr
    simpa using hx
  -- Compute `∑_{α,μ} F_{αμ}(0) HComp μ α (0) = 2`:
  have hFH_sum :
      (∑ α : Fin 4, ∑ μ : Fin 4,
        C.untwistedComponent F ![α, μ] 0 * HComp μ α 0) = 2 := by
    simp only [HComp, ContMDiffMap.coe_sum, ContMDiffMap.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, hF_comp, minkowskiMetric_apply, Matrix.diagonal_apply]
    simp only [Fin.sum_univ_four]
    norm_num
  -- From `twoForm_mixedTensor_eq` summed over `α`, `0 = -4 L(0) - 2`, so `L(0) = -1 / 2`:
  have hmixed_diag (α : Fin 4) :
      energyMomentumMixedTensor C vol hvol h13 (hilbertCurrent C h22_31 F H) α α =
        -C.topFormRatio vol hvol (maxwellLagrangianForm h22_4 F H) * kroneckerFun α α -
          ∑ μ : Fin 4, C.untwistedComponent F ![α, μ] * HComp μ α := by
    simpa [H, TwistedForm.cast_rfl] using
      twoForm_mixedTensor_eq C vol hvol h22_4 F HComp hH_skew α α
  have hL_val :
      C.topFormRatio vol hvol (maxwellLagrangianForm h22_4 F H) 0 = -2⁻¹ := by
    have hsum_true :
        (∑ α : Fin 4,
          energyMomentumMixedTensor C vol hvol h13 (hilbertCurrent C h22_31 F H) α α 0) =
        -4 * C.topFormRatio vol hvol (maxwellLagrangianForm h22_4 F H) 0 -
          ∑ α : Fin 4, ∑ μ : Fin 4, C.untwistedComponent F ![α, μ] 0 * HComp μ α 0 := by
      simp_rw [hmixed_diag]
      simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, ContMDiffMap.coe_neg,
        ContMDiffMap.coe_sum, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply, Finset.sum_apply,
        kroneckerFun_self, mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [htrace_zero, hFH_sum] at hsum_true
    linarith
  refine ⟨F, HComp, hH_skew, hH_eq, ?_, ?_⟩
  · intro hbad
    have hs :
        (∑ α : Fin 4,
          energyMomentumMixedTensor C vol hvol h13 (hilbertCurrent C h22_31 F H) α α 0) =
        4 * C.topFormRatio vol hvol (maxwellLagrangianForm h22_4 F H) 0 -
          2⁻¹ * ∑ α : Fin 4, ∑ μ : Fin 4, C.untwistedComponent F ![α, μ] 0 * HComp μ α 0 := by
      rw [Finset.sum_congr rfl fun α _ ↦ congrArg (fun f ↦ f 0) (hbad α α)]
      simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, ContMDiffMap.coe_smul,
        ContMDiffMap.coe_sum, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, Finset.sum_apply,
        kroneckerFun_self, mul_one, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    rw [htrace_zero, hL_val, hFH_sum] at hs
    norm_num at hs
  · intro hbad
    have hs :
        (∑ α : Fin 4,
          energyMomentumMixedTensor C vol hvol h13 (hilbertCurrent C h22_31 F H) α α 0) =
        -4 * C.topFormRatio vol hvol (maxwellLagrangianForm h22_4 F H) 0 -
          2⁻¹ * ∑ α : Fin 4, ∑ μ : Fin 4, C.untwistedComponent F ![α, μ] 0 * HComp μ α 0 := by
      rw [Finset.sum_congr rfl fun α _ ↦ congrArg (fun f ↦ f 0) (hbad α α)]
      simp only [ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, ContMDiffMap.coe_neg,
        ContMDiffMap.coe_smul, ContMDiffMap.coe_sum, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply,
        Pi.smul_apply, Finset.sum_apply, kroneckerFun_self, mul_one, smul_eq_mul,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
      ring
    rw [htrace_zero, hL_val, hFH_sum] at hs
    norm_num at hs

end VacuumElectromagnetism

end Papers.arxiv_2211_03092
