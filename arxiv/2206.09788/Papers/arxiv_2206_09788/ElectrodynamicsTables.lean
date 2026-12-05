module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marián Fecko, "Galilean and Carrollian
   Hodge star operators", arXiv:2206.09788 (v1), https://arxiv.org/abs/2206.09788, DOI:
   https://doi.org/10.1016/S0034-4877(24)00007-7. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09788.Forms3Plus1

/-!
# `(1 + 3)`-Dimensional Hodge Star Tables: Minkowski, Galilei, and Carroll

Formalization of the explicit `(1 + 3)`-dimensional Hodge star tables
(`\eqref{*MinkOmega0}`–`\eqref{*CarOmega4}`) of Appendix A.3 of
Fecko (2024), derived from the `(1 + 3)`-dimensional differential form constructors in
`Forms3Plus1` and the genuine `(1 + n)`-decomposed Hodge star formulae in `GalileanHodgeFormulae`
and `FourHodgeFormulae`:

1. **Minkowski Hodge star table (`\eqref{*MinkOmega0}`–`\eqref{*MinkOmega4}`)**:
   `minkowskiHodgeStarAt_deg0` through `minkowskiHodgeStarAt_deg4`, proved from the genuine
   `hodgeRaiseAt` operator `minkowskiHodgeStarAt` via `minkowskiHodgeStarAt_apply_decomp_zero`,
   `minkowskiHodgeStarAt_apply_decomp`, and `minkowskiHodgeStarAt_apply_decomp_top`.
2. **Galilean Hodge star table (`\eqref{*GalOmega0}`–`\eqref{*GalOmega4}`)**:
   `galileanHodgeStar_deg0` through `galileanHodgeStar_deg4`, including the sharp `+ f` sign
   for `*(f dt ∧ dV)` (`galileanHodgeStar_deg4`, consistent with `\eqref{*Galkabp=n+1}` and
   `GalileanManifold.hodgeStar_top`).
3. **Carrollian Hodge star table (`\eqref{*CarOmega0}`–`\eqref{*CarOmega4}`)**:
   `carrollianHodgeStar_deg0` through `carrollianHodgeStar_deg4`, derived via
   `CarrollianManifold.hodgeStar_eq_hodgeStarK` (for `p = 0`) and
   `CarrollianManifold.hodgeStar_apply_decomp` (for `0 < p ≤ 4`).
-/

public section

noncomputable section

open Bundle Module Set TauCeti
open scoped ContDiff Manifold Matrix Topology

namespace Papers.arxiv_2206_09788

/-! ### 1. Minkowski `(1 + 3)` Hodge Star Table (`\eqref{*MinkOmega0}`–`\eqref{*MinkOmega4}`) -/

section MinkowskiTables3Plus1

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- `\eqref{*MinkOmega0}`: `* f = f dt ∧ dV` under the genuine Minkowski Hodge star
`minkowskiHodgeStarAt`. -/
theorem minkowskiHodgeStarAt_deg0 (e : Basis (Fin 4) ℝ V) (f : ℝ) :
    minkowskiHodgeStarAt e (by decide : 0 + 4 = 4)
        (ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) f) =
      f • ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) (spatialVol3 e) := by
  rw [minkowskiHodgeStarAt_apply_decomp_zero, spatialHodgeStarAt_const_three,
    ContinuousAlternatingMap.wedgeCovector_smul_right]

/-- `\eqref{*MinkOmega1}`: `*(f dt + a · dr) = dt ∧ a · dS + f dV` under the genuine Minkowski
Hodge star `minkowskiHodgeStarAt`. -/
theorem minkowskiHodgeStarAt_deg1 (e : Basis (Fin 4) ℝ V) (f : ℝ) (a : Fin 3 → ℝ) :
    minkowskiHodgeStarAt e (by decide : 1 + 3 = 4)
        (f • oneFormOfCovector (continuousDualBasis e 0) + vecDotDr e a) =
      ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) (vecDotDS e a) +
        f • spatialVol3 e := by
  rw [minkowskiHodgeStarAt_apply_decomp e (by decide : 1 + 2 = 3) (by decide : 0 + 3 = 3)
      (by decide : 1 + 3 = 4) _ (isSpatialForm_zero_deg e _) (isSpatialForm_vecDotDr e a)
      (by rw [smul_oneFormOfCovector_eq_wedge_const]),
    spatialHodgeStarAt_vecDotDr, spatialMainInvolution_def, pow_zero, one_smul,
    spatialHodgeStarAt_const_three]

/-- `\eqref{*MinkOmega2}`: `*(dt ∧ a · dr + b · dS) = dt ∧ b · dr - a · dS` under the genuine
Minkowski Hodge star `minkowskiHodgeStarAt`. -/
theorem minkowskiHodgeStarAt_deg2 (e : Basis (Fin 4) ℝ V) (a b : Fin 3 → ℝ) :
    minkowskiHodgeStarAt e (by decide : 2 + 2 = 4)
        (ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) (vecDotDr e a) +
          vecDotDS e b) =
      ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) (vecDotDr e b) -
        vecDotDS e a := by
  rw [minkowskiHodgeStarAt_apply_decomp e (by decide : 2 + 1 = 3) (by decide : 1 + 2 = 3)
      (by decide : 2 + 2 = 4) _ (isSpatialForm_vecDotDr e a) (isSpatialForm_vecDotDS e b) rfl,
    spatialHodgeStarAt_vecDotDS, spatialMainInvolution_def, pow_one, spatialHodgeStarAt_smul,
    neg_one_smul ℝ, spatialHodgeStarAt_vecDotDr, sub_eq_add_neg]

/-- `\eqref{*MinkOmega3}`: `*(dt ∧ a · dS + f dV) = f dt + a · dr` under the genuine Minkowski
Hodge star `minkowskiHodgeStarAt`. -/
theorem minkowskiHodgeStarAt_deg3 (e : Basis (Fin 4) ℝ V) (a : Fin 3 → ℝ) (f : ℝ) :
    minkowskiHodgeStarAt e (by decide : 3 + 1 = 4)
        (ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) (vecDotDS e a) +
          f • spatialVol3 e) =
      f • oneFormOfCovector (continuousDualBasis e 0) + vecDotDr e a := by
  rw [minkowskiHodgeStarAt_apply_decomp e (by decide : 3 + 0 = 3) (by decide : 2 + 1 = 3)
      (by decide : 3 + 1 = 4) _ (isSpatialForm_vecDotDS e a)
      (isSpatialForm_smul e f (isSpatialForm_spatialVol3 e)) rfl,
    spatialHodgeStarAt_smul_spatialVol3, spatialMainInvolution_def,
    show ((-1 : ℝ) ^ (2 : ℕ)) = 1 by norm_num, one_smul, spatialHodgeStarAt_vecDotDS,
    ← smul_oneFormOfCovector_eq_wedge_const]

/-- `\eqref{*MinkOmega4}`: `*(f dt ∧ dV) = -f` under the genuine Minkowski Hodge star
`minkowskiHodgeStarAt`. -/
theorem minkowskiHodgeStarAt_deg4 (e : Basis (Fin 4) ℝ V) (f : ℝ) :
    minkowskiHodgeStarAt e (by decide : 4 + 0 = 4)
        (f • ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) (spatialVol3 e)) =
      ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) (-f) := by
  rw [minkowskiHodgeStarAt_apply_decomp_top e (by decide : 3 + 0 = 3) (by decide : 4 + 0 = 4) _
      (isSpatialForm_smul e f (isSpatialForm_spatialVol3 e)) (isSpatialForm_zero e)
      (by rw [ContinuousAlternatingMap.wedgeCovector_smul_right, add_zero]),
    spatialMainInvolution_def,
    show ((-1 : ℝ) ^ (3 : ℕ)) • (f • spatialVol3 e) = (-f) • spatialVol3 e by
      rw [smul_smul]; congr 1; norm_num,
    spatialHodgeStarAt_smul_spatialVol3]

end MinkowskiTables3Plus1

/-! ### 2. Galilean and Carrollian `(1 + 3)`-Dimensional Hodge Star Tables -/

section GalileiCarrollTables3Plus1

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] {o : Manifold.Orientation I M (Fin 4)}

/-- `\eqref{*GalOmega0}`: `* f = f dt ∧ dV` for the Galilean Hodge star on a `(1 + 3)`-manifold. -/
theorem galileanHodgeStar_deg0 (G : GalileanManifold I M o) {x : M}
    {e : Basis (Fin 4) ℝ (TangentSpace I x)} (he : IsGalileanAdaptedBasisAt G.xi G.h o x e)
    (α : SmoothForm I M ℝ 0) (f : ℝ)
    (hα : α.1 x = ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) f) :
    (G.hodgeStar (by decide : 0 + 4 = 4) α).1 x =
      f • ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) (spatialVol3 e) := by
  rw [G.hodgeStar_zero (by decide) α x, hα, ContinuousAlternatingMap.constOfIsEmpty_apply,
    G.volumeFormAt_eq_of_adapted he, frameVolumeForm_eq_wedge_spatialVol3]

/-- `\eqref{*GalOmega1}`: `*(f dt + a · dr) = dt ∧ a · dS` for the Galilean Hodge star. -/
theorem galileanHodgeStar_deg1 (G : GalileanManifold I M o) {x : M}
    {e : Basis (Fin 4) ℝ (TangentSpace I x)} (he : IsGalileanAdaptedBasisAt G.xi G.h o x e)
    (α : SmoothForm I M ℝ 1) (f : ℝ) (a : Fin 3 → ℝ)
    (hα : α.1 x = f • oneFormOfCovector (continuousDualBasis e 0) + vecDotDr e a) :
    (G.hodgeStar (by decide : 1 + 3 = 4) α).1 x =
      ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) (vecDotDS e a) := by
  rw [smul_oneFormOfCovector_eq_wedge_const] at hα
  rw [G.hodgeStar_apply_decomp (by decide : 1 + 2 = 3) (by decide) α x he
      (isSpatialForm_zero_deg e _) (isSpatialForm_vecDotDr e a) hα,
    spatialHodgeStarAt_vecDotDr]

/-- `\eqref{*GalOmega2}`: `*(dt ∧ a · dr + b · dS) = dt ∧ b · dr` for the Galilean Hodge star. -/
theorem galileanHodgeStar_deg2 (G : GalileanManifold I M o) {x : M}
    {e : Basis (Fin 4) ℝ (TangentSpace I x)} (he : IsGalileanAdaptedBasisAt G.xi G.h o x e)
    (α : SmoothForm I M ℝ 2) (a b : Fin 3 → ℝ)
    (hα : α.1 x =
      ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) (vecDotDr e a) +
        vecDotDS e b) :
    (G.hodgeStar (by decide : 2 + 2 = 4) α).1 x =
      ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) (vecDotDr e b) := by
  rw [G.hodgeStar_apply_decomp (by decide : 2 + 1 = 3) (by decide) α x he
      (isSpatialForm_vecDotDr e a) (isSpatialForm_vecDotDS e b) hα,
    spatialHodgeStarAt_vecDotDS]

/-- `\eqref{*GalOmega3}`: `*(dt ∧ a · dS + f dV) = f dt` for the Galilean Hodge star. -/
theorem galileanHodgeStar_deg3 (G : GalileanManifold I M o) {x : M}
    {e : Basis (Fin 4) ℝ (TangentSpace I x)} (he : IsGalileanAdaptedBasisAt G.xi G.h o x e)
    (α : SmoothForm I M ℝ 3) (a : Fin 3 → ℝ) (f : ℝ)
    (hα : α.1 x =
      ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) (vecDotDS e a) +
        f • spatialVol3 e) :
    (G.hodgeStar (by decide : 3 + 1 = 4) α).1 x =
      f • oneFormOfCovector (continuousDualBasis e 0) := by
  rw [G.hodgeStar_apply_decomp (by decide : 3 + 0 = 3) (by decide) α x he
      (isSpatialForm_vecDotDS e a) (isSpatialForm_smul e f (isSpatialForm_spatialVol3 e)) hα,
    spatialHodgeStarAt_smul_spatialVol3, ← smul_oneFormOfCovector_eq_wedge_const]

/-- `\eqref{*GalOmega4}` / `\eqref{*Galkabp=n+1}`: `* (f dt ∧ dV) = f` for the Galilean star. -/
theorem galileanHodgeStar_deg4 (G : GalileanManifold I M o) {x : M}
    {e : Basis (Fin 4) ℝ (TangentSpace I x)} (he : IsGalileanAdaptedBasisAt G.xi G.h o x e)
    (α : SmoothForm I M ℝ 4) (f : ℝ)
    (hα : α.1 x =
      f • ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) (spatialVol3 e)) :
    (G.hodgeStar (by decide : 4 + 0 = 4) α).1 x =
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) f := by
  rw [G.hodgeStar_top (by decide) α x he, hα, ← frameVolumeForm_eq_wedge_spatialVol3,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, frameVolumeForm_apply_self, mul_one]

/-- `\eqref{*CarOmega0}` / `\eqref{*Cartildekabp=0}`: `* f = f dt ∧ dV` for the Carrollian star. -/
theorem carrollianHodgeStar_deg0 (C : CarrollianManifold I M o) {x : M}
    {e : Basis (Fin 4) ℝ (TangentSpace I x)}
    (he : IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x e) (α : SmoothForm I M ℝ 0) (f : ℝ)
    (hα : α.1 x = ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) f) :
    (C.hodgeStar (by decide : 0 + 4 = 4) α).1 x =
      f • ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) (spatialVol3 e) := by
  ext v
  rw [C.hodgeStar_eq_hodgeStarK (by decide) rfl, CarrollianManifold.hodgeStarK_apply_at,
    CarrollianManifold.hodgeStarKParam_apply_at, hodgeRaiseAt_eq_of_basis _ _ _ _ e,
    C.volumeFormAt_eq_of_adapted he, frameVolumeForm_eq_wedge_spatialVol3, hα, Fintype.sum_unique]
  simp only [ContinuousAlternatingMap.constOfIsEmpty_apply, Nat.factorial_zero, Nat.cast_one,
    inv_one, one_mul, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  congr 2; ext i; fin_cases i <;> rfl

/-- `\eqref{*CarOmega1}`: `*(f dt + a · dr) = f dV` for the Carrollian Hodge star. -/
theorem carrollianHodgeStar_deg1 (C : CarrollianManifold I M o) {x : M}
    {e : Basis (Fin 4) ℝ (TangentSpace I x)}
    (he : IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x e) (α : SmoothForm I M ℝ 1) (f : ℝ)
    (a : Fin 3 → ℝ) (hα : α.1 x = f • oneFormOfCovector (continuousDualBasis e 0) + vecDotDr e a) :
    (C.hodgeStar (by decide : 1 + 3 = 4) α).1 x = f • spatialVol3 e := by
  rw [smul_oneFormOfCovector_eq_wedge_const] at hα
  rw [C.hodgeStar_apply_decomp (by decide : 0 + 3 = 3) (by decide) α x he
      (isSpatialForm_zero_deg e _) (isSpatialForm_vecDotDr e a) hα,
    spatialMainInvolution_def, pow_zero, one_smul, spatialHodgeStarAt_const_three]

/-- `\eqref{*CarOmega2}`: `*(dt ∧ a · dr + b · dS) = -a · dS` for the Carrollian Hodge star. -/
theorem carrollianHodgeStar_deg2 (C : CarrollianManifold I M o) {x : M}
    {e : Basis (Fin 4) ℝ (TangentSpace I x)}
    (he : IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x e) (α : SmoothForm I M ℝ 2)
    (a b : Fin 3 → ℝ)
    (hα : α.1 x =
      ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) (vecDotDr e a) +
        vecDotDS e b) :
    (C.hodgeStar (by decide : 2 + 2 = 4) α).1 x = -vecDotDS e a := by
  rw [C.hodgeStar_apply_decomp (by decide : 1 + 2 = 3) (by decide) α x he
      (isSpatialForm_vecDotDr e a) (isSpatialForm_vecDotDS e b) hα,
    spatialMainInvolution_def, pow_one, spatialHodgeStarAt_smul, neg_one_smul ℝ,
    spatialHodgeStarAt_vecDotDr]

/-- `\eqref{*CarOmega3}`: `*(dt ∧ a · dS + f dV) = a · dr` for the Carrollian Hodge star. -/
theorem carrollianHodgeStar_deg3 (C : CarrollianManifold I M o) {x : M}
    {e : Basis (Fin 4) ℝ (TangentSpace I x)}
    (he : IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x e) (α : SmoothForm I M ℝ 3)
    (a : Fin 3 → ℝ) (f : ℝ)
    (hα : α.1 x =
      ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) (vecDotDS e a) +
        f • spatialVol3 e) :
    (C.hodgeStar (by decide : 3 + 1 = 4) α).1 x = vecDotDr e a := by
  rw [C.hodgeStar_apply_decomp (by decide : 2 + 1 = 3) (by decide) α x he
      (isSpatialForm_vecDotDS e a) (isSpatialForm_smul e f (isSpatialForm_spatialVol3 e)) hα,
    spatialMainInvolution_def, show ((-1 : ℝ) ^ (2 : ℕ)) = 1 by norm_num, one_smul,
    spatialHodgeStarAt_vecDotDS]

/-- `\eqref{*CarOmega4}`: `*(f dt ∧ dV) = -f` for the Carrollian Hodge star. -/
theorem carrollianHodgeStar_deg4 (C : CarrollianManifold I M o) {x : M}
    {e : Basis (Fin 4) ℝ (TangentSpace I x)}
    (he : IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x e) (α : SmoothForm I M ℝ 4) (f : ℝ)
    (hα : α.1 x =
      f • ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) (spatialVol3 e)) :
    (C.hodgeStar (by decide : 4 + 0 = 4) α).1 x =
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (-f) := by
  have hα' : α.1 x =
      ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) (f • spatialVol3 e) + 0 := by
    rw [hα, ContinuousAlternatingMap.wedgeCovector_smul_right, add_zero]
  rw [C.hodgeStar_apply_decomp (by decide : 3 + 0 = 3) (by decide) α x he
      (isSpatialForm_smul e f (isSpatialForm_spatialVol3 e)) (isSpatialForm_zero e) hα',
    spatialMainInvolution_def,
    show ((-1 : ℝ) ^ (3 : ℕ)) • (f • spatialVol3 e) = (-f) • spatialVol3 e by
      rw [smul_smul]; congr 1; norm_num,
    spatialHodgeStarAt_smul_spatialVol3]

end GalileiCarrollTables3Plus1

end Papers.arxiv_2206_09788
