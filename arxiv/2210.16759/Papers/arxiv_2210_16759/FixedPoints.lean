module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachna Aggarwal, Krishnendu Gongopadhyay,
   Mukund Madhav Mishra, "Fixed points and normal automorphisms of the unit ball of bounded
   operators on $\mathbb{C}^n$", arXiv:2210.16759 (v4), https://arxiv.org/abs/2210.16759, DOI:
   https://doi.org/10.1007/s43037-023-00255-4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16759.GenericFixedPoints

/-!
# Characterization of Non-Unitary Normal Isometries via Generic Fixed Points

Proves Lemma `\label{l1}` (`main.tex` lines 815–888) and the main characterization theorem
`\label{y}` (`main.tex` lines 153–158, 890–895) for `arXiv:2210.16759v4`:
1. Every separated generic fixed-point family `(z, y)` of $T \in \mathcal{G}$ has $q =
   \dim(\mathrm{ran}\,C)$, localizes each $z_m \in K_i$ and $y_m \in M_i$ to a common active
   eigenblock, yields $V z_m = \mu_m z_m$, $U y_m = \mu_m y_m$, and $C z_m = c_m y_m$ with
   $c_m^2 = \delta_i^2$, and therefore lies on `operatorUnitSphere`.
2. Conversely, if $T \in \mathcal{G}$ admits a separated generic fixed-point family with $0 < q$,
   then $T$ is non-unitary normal (`isNonUnitaryNormal_of_genericFixedPointFamily`), establishing
   the equivalence `isNonUnitaryNormal_iff_genericFixedPointFamily`.

## Main declarations
* `Papers.arxiv_2210_16759.IsPseudoUnitary.eq_finrank_and_mem_finDimEigSpaceK_of_generic`
* `Papers.arxiv_2210_16759.IsPseudoUnitary.norm_genericFixedPointMap_eq_one_of_distinct`
* `Papers.arxiv_2210_16759.IsPseudoUnitary.isNonUnitaryNormal_of_genericFixedPointFamily`
* `Papers.arxiv_2210_16759.IsPseudoUnitary.isNonUnitaryNormal_iff_genericFixedPointFamily`

## Source correspondence
* `\label{l1}` (`main.tex` lines 815–888):
  `IsPseudoUnitary.eq_finrank_and_mem_finDimEigSpaceK_of_generic`.
* `\label{y}` (`main.tex` lines 153–158, 890–895):
  `IsPseudoUnitary.norm_genericFixedPointMap_eq_one_of_distinct`,
  `IsPseudoUnitary.isNonUnitaryNormal_of_genericFixedPointFamily`,
  `IsPseudoUnitary.isNonUnitaryNormal_iff_genericFixedPointFamily`.

## Formalization notes
Explicit counterexamples showing necessity of `0 < k`, `HasDistinctGenericEigenvalues`, and
family-level (rather than global eigenbasis) uniqueness in `\label{l1}`, `\label{g}`, and
`\label{y}` are formalized in `FixedPointsErrata.lean`.
-/

public section

open ContinuousLinearMap Filter Function Metric Set Submodule
open scoped InnerProductSpace InnerProduct

namespace Papers.arxiv_2210_16759

noncomputable section

local notation "L[" X ", " Y "]" => X →L[ℂ] Y
local notation "Lp₂[" H ", " K "]" => WithLp 2 (H × K)
local notation "End₂[" H ", " K "]" => WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)

section Helpers

private lemma ringInverse_mul_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P : L[E, E]) (hP : IsUnit P) (x : E) : Ring.inverse P (P x) = x :=
  congr($(Ring.inverse_mul_cancel P hP) x)

private lemma eq_of_mem_iSup_ortho {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} [Fintype ι] (W : ι → Submodule ℂ E) (horth : Pairwise fun i j ↦ W i ⟂ W j)
    {x : ι → E} (hx : ∀ i, x i ∈ W i) (hsum : ∑ i, x i = 0) (i : ι) : x i = 0 := by
  have hinner : ⟪x i, ∑ j, x j⟫_ℂ = 0 := by rw [hsum, inner_zero_right]
  rw [inner_sum, Finset.sum_eq_single i] at hinner
  · exact inner_self_eq_zero.mp hinner
  · intro j _ hji; exact (horth hji.symm).inner_eq (hx i) (hx j)
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma exists_unique_decomp_iSup_ortho {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {ι : Type*} [Fintype ι] (W : ι → Submodule ℂ E)
    {v : E} (hv : v ∈ ⨆ i, W i) :
    ∃ x : ι → E, (∀ i, x i ∈ W i) ∧ v = ∑ i, x i := by
  classical
  induction hv using Submodule.iSup_induction' with
  | mem i u hu =>
      refine ⟨fun j ↦ if j = i then u else 0, fun j ↦ ?_, by simp⟩
      dsimp only
      split_ifs with hj
      · exact hj ▸ hu
      · exact zero_mem _
  | zero => exact ⟨fun _ ↦ 0, fun _ ↦ zero_mem _, by simp⟩
  | add _ _ _ _ ha hb =>
      obtain ⟨xa, hxa, ha_eq⟩ := ha
      obtain ⟨xb, hxb, hb_eq⟩ := hb
      exact ⟨fun i ↦ xa i + xb i, fun i ↦ add_mem (hxa i) (hxb i),
        by rw [ha_eq, hb_eq, Finset.sum_add_distrib]⟩

private lemma eq_half_smul_of_add {E : Type*} [AddCommGroup E] [Module ℂ E]
    {x y v : E} {a b : ℂ} (h1 : x + y = a • v) (h2 : -x + y = b • v) :
    y = ((a + b) / 2) • v ∧ x = ((a - b) / 2) • v := by
  have hy2 : (2 : ℂ) • y = (a + b) • v := by
    calc (2 : ℂ) • y = (x + y) + (-x + y) := by module
      _ = a • v + b • v := by rw [h1, h2]
      _ = (a + b) • v := by module
  have hx2 : (2 : ℂ) • x = (a - b) • v := by
    calc (2 : ℂ) • x = (x + y) - (-x + y) := by module
      _ = a • v - b • v := by rw [h1, h2]
      _ = (a - b) • v := by module
  have h2c : (2⁻¹ : ℂ) * 2 = 1 := by norm_num
  refine ⟨?_, ?_⟩
  · have h := congrArg ((2⁻¹ : ℂ) • ·) hy2
    rw [smul_smul, h2c, one_smul, smul_smul] at h
    simpa only [div_eq_mul_inv, mul_comm] using h
  · have h := congrArg ((2⁻¹ : ℂ) • ·) hx2
    rw [smul_smul, h2c, one_smul, smul_smul] at h
    simpa only [div_eq_mul_inv, mul_comm] using h

private lemma unitary_adjoint_mem_of_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {U : L[E, E]} (hU : U ∈ unitary L[E, E])
    {W : Submodule ℂ E} [FiniteDimensional ℂ W] (hW : ∀ x ∈ W, U x ∈ W) :
    ∀ x ∈ W, (U†) x ∈ W := by
  have hUU : U† ∘L U = 1 := (Unitary.mem_iff.mp hU).1
  have hinj : Function.Injective ((U : Module.End ℂ E).restrict hW) := fun x y hxy ↦ by
    apply Subtype.ext
    have hval : U x = U y := congrArg Subtype.val hxy
    calc (x : E) = (U† ∘L U) x := by rw [hUU]; rfl
      _ = (U† ∘L U) y := by rw [ContinuousLinearMap.comp_apply, hval]; rfl
      _ = y := by rw [hUU]; rfl
  intro x hx
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.mp hinj) ⟨x, hx⟩
  have hu_val : U u = x := congrArg Subtype.val hu
  have heq : (U†) x = u := by
    calc (U†) x = (U† ∘L U) u := by rw [ContinuousLinearMap.comp_apply, hu_val]
      _ = u := by rw [hUU]; rfl
  rw [heq]
  exact u.2

end Helpers

section GenericCharacterization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma adjoint_polarC_mem_finDimActiveSpaceK {n : ℕ}
    (T : End₂[H, EuclideanSpace ℂ (Fin n)]) (h : H) :
    ((polarC T)†) h ∈ (LinearMap.ker (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H))ᗮ := by
  intro w hw
  rw [adjoint_inner_right, show polarC T w = 0 from LinearMap.mem_ker.mp hw, inner_zero_left]

private lemma polarB_inv_mem_finDimRangeM {n : ℕ} {T : End₂[H, EuclideanSpace ℂ (Fin n)]}
    (hT : IsPseudoUnitary T) {i : Fin (finDimIndexCount T)} {h : H}
    (hh : h ∈ finDimRangeM T i) :
    Ring.inverse (polarB T) h = ((finDimEigVal T i : ℂ)⁻¹) • h := by
  have ha : (finDimEigVal T i : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith [one_lt_finDimEigVal T i])
  calc Ring.inverse (polarB T) h
      = Ring.inverse (polarB T) ((finDimEigVal T i : ℂ)⁻¹ • polarB T h) := by
          rw [hT.apply_polarB_of_mem_finDimRangeM hh, smul_smul, inv_mul_cancel₀ ha, one_smul]
    _ = ((finDimEigVal T i : ℂ)⁻¹) • h := by
          rw [map_smul, ringInverse_mul_apply (polarB T) hT.isUnit_polarB]

private lemma polarE_inv_mem_finDimEigSpaceK {n : ℕ} {T : End₂[H, EuclideanSpace ℂ (Fin n)]}
    (hT : IsPseudoUnitary T) {i : Fin (finDimIndexCount T)}
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ finDimEigSpaceK T i) :
    Ring.inverse (polarE T) z = ((finDimEigVal T i : ℂ)⁻¹) • z := by
  have ha : (finDimEigVal T i : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith [one_lt_finDimEigVal T i])
  calc Ring.inverse (polarE T) z
      = Ring.inverse (polarE T) ((finDimEigVal T i : ℂ)⁻¹ • polarE T z) := by
          rw [apply_polarE_of_mem_finDimEigSpaceK hz, smul_smul, inv_mul_cancel₀ ha, one_smul]
    _ = ((finDimEigVal T i : ℂ)⁻¹) • z := by
          rw [map_smul, ringInverse_mul_apply (polarE T) hT.isUnit_polarE]

private lemma polarC_adj_mem_finDimEigSpaceK {n : ℕ} {T : End₂[H, EuclideanSpace ℂ (Fin n)]}
    (hT : IsPseudoUnitary T) {i : Fin (finDimIndexCount T)} {h : H}
    (hh : h ∈ finDimRangeM T i) :
    ((polarC T)†) h ∈ finDimEigSpaceK T i := by
  rw [finDimRangeM_def] at hh
  rcases hh with ⟨w, hw, rfl⟩
  change ((polarC T)†) (polarC T w) ∈ finDimEigSpaceK T i
  rw [hT.adjoint_polarC_polarC_apply_of_mem_finDimEigSpaceK hw]
  exact (finDimEigSpaceK T i).smul_mem _ hw

private lemma generic_pair_eqns {n q : ℕ} (hq : q ≤ n)
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T)
    {z : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))} {y : Fin q → H}
    (hgen : IsGenericFixedPointFamily T z y) (m : Fin q) :
    ∃ lam1 lam2 : ℂ,
      T (WithLp.toLp 2 (y m, z (Fin.castLE hq m))) =
        lam1 • WithLp.toLp 2 (y m, z (Fin.castLE hq m)) ∧
      T (WithLp.toLp 2 (-y m, z (Fin.castLE hq m))) =
        lam2 • WithLp.toLp 2 (-y m, z (Fin.castLE hq m)) ∧
      lam1 + lam2 ≠ 0 ∧
      polarC T (polarV T (z (Fin.castLE hq m))) = ((lam1 - lam2) / 2) • y m ∧
      polarB T (polarU T (y m)) = ((lam1 + lam2) / 2) • y m ∧
      polarE T (polarV T (z (Fin.castLE hq m))) = ((lam1 + lam2) / 2) • z (Fin.castLE hq m) ∧
      ((polarC T)†) (polarU T (y m)) = ((lam1 - lam2) / 2) • z (Fin.castLE hq m) := by
  classical
  have hfam := (isGenericFixedPointFamily_iff.mp hgen).2.2
  let θ_p : Fin q → Bool := fun _ ↦ true
  let θ_m : Fin q → Bool := fun r ↦ r ≠ m
  obtain ⟨lam1, h1⟩ := hfam θ_p (Fin.castLE hq m)
  obtain ⟨lam2, h2⟩ := hfam θ_m (Fin.castLE hq m)
  rw [genericFixedPointMap_apply_castLE hq] at h1 h2
  have hθp : θ_p m = true := rfl
  have hθm : θ_m m = false := by simp [θ_m]
  simp only [hθp, ↓reduceIte, one_smul] at h1
  simp only [hθm, Bool.false_eq_true, ↓reduceIte, neg_smul, one_smul] at h2
  have hT_eq : T = blockOp (polarB T ∘L polarU T) (polarC T ∘L polarV T)
      ((polarC T)† ∘L polarU T) (polarE T ∘L polarV T) := hT.polar_eq
  have h1_fst := congrArg (fun v : Lp₂[H, EuclideanSpace ℂ (Fin n)] ↦ v.ofLp.1) h1
  have h1_snd := congrArg (fun v : Lp₂[H, EuclideanSpace ℂ (Fin n)] ↦ v.ofLp.2) h1
  have h2_fst := congrArg (fun v : Lp₂[H, EuclideanSpace ℂ (Fin n)] ↦ v.ofLp.1) h2
  have h2_snd := congrArg (fun v : Lp₂[H, EuclideanSpace ℂ (Fin n)] ↦ v.ofLp.2) h2
  conv_lhs at h1_fst => rw [hT_eq]
  conv_lhs at h1_snd => rw [hT_eq]
  conv_lhs at h2_fst => rw [hT_eq]
  conv_lhs at h2_snd => rw [hT_eq]
  simp only [blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_toLp,
    WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, ContinuousLinearMap.comp_apply, map_neg,
    smul_neg] at h1_fst h1_snd h2_fst h2_snd
  obtain ⟨hCV, hBU⟩ := eq_half_smul_of_add h1_fst (by rw [h2_fst, neg_smul])
  obtain ⟨hEV, hCU⟩ := eq_half_smul_of_add h1_snd h2_snd
  rw [← sub_eq_add_neg] at hCV
  rw [sub_neg_eq_add] at hBU
  have hne_sum : lam1 + lam2 ≠ 0 := by
    intro h0
    have hEV0 : polarE T (polarV T (z (Fin.castLE hq m))) = 0 := by
      rw [hEV, h0, zero_div, zero_smul]
    have hE_inj : Function.Injective (polarE T) :=
      Function.LeftInverse.injective (ringInverse_mul_apply (polarE T) hT.isUnit_polarE)
    have hV_inj : Function.Injective (polarV T) := by
      have hVV : (polarV T)† ∘L polarV T = 1 := (Unitary.mem_iff.mp hT.polarV_mem_unitary).1
      exact Function.LeftInverse.injective (g := ((polarV T)† : L[_, _])) fun x ↦ by
        change (((polarV T)† : L[_, _]) ∘L polarV T) x = x; rw [hVV]; rfl
    exact z.orthonormal.ne_zero (Fin.castLE hq m) (hV_inj (hE_inj (by simpa using hEV0)))
  exact ⟨lam1, lam2, h1, h2, hne_sum, hCV, hBU, hEV, hCU⟩

private lemma generic_ratios_and_active {n q : ℕ} (hq : q ≤ n)
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T)
    {z : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))} {y : Fin q → H}
    (hgen : IsGenericFixedPointFamily T z y) (hsep : HasDistinctGenericEigenvalues hq T z y)
    (m : Fin q) :
    z (Fin.castLE hq m) ∈ finDimActiveSpaceK T ∧
    y m ∈ LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H) ∧
    ∃ lam1 lam2 : ℂ,
      T (WithLp.toLp 2 (y m, z (Fin.castLE hq m))) =
        lam1 • WithLp.toLp 2 (y m, z (Fin.castLE hq m)) ∧
      T (WithLp.toLp 2 (-y m, z (Fin.castLE hq m))) =
        lam2 • WithLp.toLp 2 (-y m, z (Fin.castLE hq m)) ∧
      lam1 + lam2 ≠ 0 ∧ lam1 ≠ lam2 ∧
      polarU T (y m) = ((lam1 + lam2) / 2) • Ring.inverse (polarB T) (y m) ∧
      polarV T (z (Fin.castLE hq m)) =
        ((lam1 + lam2) / 2) • Ring.inverse (polarE T) (z (Fin.castLE hq m)) ∧
      ((polarC T)†) (Ring.inverse (polarB T) (y m)) =
        ((lam1 - lam2) / (lam1 + lam2)) • z (Fin.castLE hq m) ∧
      polarC T (Ring.inverse (polarE T) (z (Fin.castLE hq m))) =
        ((lam1 - lam2) / (lam1 + lam2)) • y m := by
  obtain ⟨lam1, lam2, h1, h2, hsum, hCV, hBU, hEV, hCU⟩ := generic_pair_eqns hq hT hgen m
  have hne : lam1 ≠ lam2 := (hasDistinctGenericEigenvalues_iff hq).mp hsep m lam1 lam2 h1 h2
  have hdiff : lam1 - lam2 ≠ 0 := sub_ne_zero.mpr hne
  have hnz : (lam1 + lam2) / 2 ≠ 0 := div_ne_zero hsum (by norm_num)
  have hU_eq : polarU T (y m) = ((lam1 + lam2) / 2) • Ring.inverse (polarB T) (y m) := by
    have h := congrArg (fun v : H ↦ Ring.inverse (polarB T) v) hBU
    rwa [ringInverse_mul_apply (polarB T) hT.isUnit_polarB, map_smul] at h
  have hV_eq : polarV T (z (Fin.castLE hq m)) =
      ((lam1 + lam2) / 2) • Ring.inverse (polarE T) (z (Fin.castLE hq m)) := by
    have h := congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ Ring.inverse (polarE T) v) hEV
    rwa [ringInverse_mul_apply (polarE T) hT.isUnit_polarE, map_smul] at h
  have hCz : ((polarC T)†) (Ring.inverse (polarB T) (y m)) =
      ((lam1 - lam2) / (lam1 + lam2)) • z (Fin.castLE hq m) := by
    rw [hU_eq, map_smul] at hCU
    have hdiv := congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ (((lam1 + lam2) / 2)⁻¹) • v) hCU
    rw [smul_smul, inv_mul_cancel₀ hnz, one_smul, smul_smul] at hdiv
    have hsc : ((lam1 + lam2) / 2)⁻¹ * ((lam1 - lam2) / 2) = (lam1 - lam2) / (lam1 + lam2) := by
      field_simp [hsum]
    rwa [hsc] at hdiv
  have hCy : polarC T (Ring.inverse (polarE T) (z (Fin.castLE hq m))) =
      ((lam1 - lam2) / (lam1 + lam2)) • y m := by
    rw [hV_eq, map_smul] at hCV
    have hdiv := congrArg (fun v : H ↦ (((lam1 + lam2) / 2)⁻¹) • v) hCV
    rw [smul_smul, inv_mul_cancel₀ hnz, one_smul, smul_smul] at hdiv
    have hsc : ((lam1 + lam2) / 2)⁻¹ * ((lam1 - lam2) / 2) = (lam1 - lam2) / (lam1 + lam2) := by
      field_simp [hsum]
    rwa [hsc] at hdiv
  have hsc1 : (lam1 + lam2) / (lam1 - lam2) * ((lam1 - lam2) / (lam1 + lam2)) = 1 := by
    field_simp [hsum, hdiff]
  have hz_mem : z (Fin.castLE hq m) ∈ finDimActiveSpaceK T := by
    have hz_eq : z (Fin.castLE hq m) =
        ((lam1 + lam2) / (lam1 - lam2)) • ((polarC T)†) (Ring.inverse (polarB T) (y m)) := by
      rw [hCz, smul_smul, hsc1, one_smul]
    rw [hz_eq, hT.finDimActiveSpaceK_eq_orthogonal_ker_polarC]
    exact Submodule.smul_mem _ _ (adjoint_polarC_mem_finDimActiveSpaceK T _)
  have hy_mem : y m ∈ LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H) := by
    have hy_eq : y m = ((lam1 + lam2) / (lam1 - lam2)) •
        polarC T (Ring.inverse (polarE T) (z (Fin.castLE hq m))) := by
      rw [hCy, smul_smul, hsc1, one_smul]
    rw [hy_eq, ← map_smul]
    exact ⟨_, rfl⟩
  exact ⟨hz_mem, hy_mem, lam1, lam2, h1, h2, hsum, hne, hU_eq, hV_eq, hCz, hCy⟩

private lemma generic_card_eq_finrank {n q : ℕ} (hq : q ≤ n)
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T)
    {z : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))} {y : Fin q → H}
    (hgen : IsGenericFixedPointFamily T z y)
    (hz_act : ∀ m : Fin q, z (Fin.castLE hq m) ∈ finDimActiveSpaceK T) :
    q = Module.finrank ℂ (LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H)) := by
  let K := EuclideanSpace ℂ (Fin n)
  have hfam := (isGenericFixedPointFamily_iff.mp hgen).2.2
  have hq_le : q ≤ Module.finrank ℂ (LinearMap.range (polarC T : K →ₗ[ℂ] H)) := by
    rw [hT.finrank_range_polarC]
    let f : Fin q → finDimActiveSpaceK T := fun m ↦ ⟨z (Fin.castLE hq m), hz_act m⟩
    have hli : LinearIndependent ℂ f := by
      have hcomp : LinearIndependent ℂ (fun m : Fin q ↦ (f m : K)) :=
        z.toBasis.linearIndependent.comp (Fin.castLE hq) (Fin.castLE_injective hq)
      exact LinearIndependent.of_comp (finDimActiveSpaceK T).subtype hcomp
    simpa only [Fintype.card_fin] using hli.fintype_card_le_finrank
  have hq_ge : Module.finrank ℂ (LinearMap.range (polarC T : K →ₗ[ℂ] H)) ≤ q := by
    let ιRem := {s : Fin n // q ≤ s.1}
    let eRem : ιRem ≃ Fin (n - q) :=
      { toFun := fun s ↦ ⟨s.1.1 - q, by omega⟩
        invFun := fun t ↦ ⟨⟨q + t.1, by omega⟩, by simp⟩
        left_inv := fun s ↦ Subtype.ext (Fin.ext (by dsimp; omega))
        right_inv := fun t ↦ Fin.ext (by dsimp; omega) }
    have hcard_rem : Fintype.card ιRem = n - q :=
      (Fintype.card_congr eRem).trans (Fintype.card_fin _)
    let g : ιRem → LinearMap.ker (polarC T : K →ₗ[ℂ] H) := fun s ↦ ⟨polarV T (z s.1), by
      obtain ⟨_, hμ⟩ := hfam (fun _ ↦ true) s.1
      rw [genericFixedPointMap_apply_ge z y (fun _ ↦ true) s.2] at hμ
      have h1 := congrArg (fun v : Lp₂[H, K] ↦ v.ofLp.1) hμ
      conv_lhs at h1 => rw [hT.polar_eq]
      refine LinearMap.mem_ker.mpr ?_
      change polarC T (polarV T (z s.1)) = 0
      simpa only [blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_toLp,
        WithLp.ofLp_smul, Prod.smul_fst, ContinuousLinearMap.comp_apply, map_zero, zero_add,
        smul_zero] using h1⟩
    have hV_inj : Function.Injective (polarV T : K →ₗ[ℂ] K) := by
      have hVV : (polarV T)† ∘L polarV T = 1 := (Unitary.mem_iff.mp hT.polarV_mem_unitary).1
      exact Function.LeftInverse.injective (g := ((polarV T)† : L[K, K])) fun x ↦ by
        change (((polarV T)† : L[K, K]) ∘L polarV T) x = x; rw [hVV]; rfl
    have hli : LinearIndependent ℂ g := by
      have hbase : LinearIndependent ℂ (fun s : ιRem ↦ z s.1) :=
        z.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
      exact LinearIndependent.of_comp (LinearMap.ker (polarC T : K →ₗ[ℂ] H)).subtype
        (hbase.map' (polarV T : K →ₗ[ℂ] K) (LinearMap.ker_eq_bot.mpr hV_inj))
    have hle := hli.fintype_card_le_finrank
    rw [hcard_rem] at hle
    have hsum := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker (polarC T : K →ₗ[ℂ] H))
    rw [← hT.finDimActiveSpaceK_eq_orthogonal_ker_polarC, ← hT.finrank_range_polarC,
      finrank_euclideanSpace_fin] at hsum
    omega
  exact le_antisymm hq_le hq_ge

/-- **Dimension matching and block-eigenspace localization (`\label{l1}`, `main.tex` lines
815–888)**: for any separated generic fixed-point family `(z, y)` of $T \in \mathcal{G}$,
$q = \dim(\mathrm{ran}\,C)$ and each $z_m, y_m$ lies in a matching pair $K_i, M_i$. -/
theorem IsPseudoUnitary.eq_finrank_and_mem_finDimEigSpaceK_of_generic {n q : ℕ} {hq : q ≤ n}
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T)
    {z : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))} {y : Fin q → H}
    (hgen : IsGenericFixedPointFamily T z y)
    (hsep : HasDistinctGenericEigenvalues hq T z y) :
    q = Module.finrank ℂ (LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H)) ∧
      ∀ m : Fin q, ∃ i : Fin (finDimIndexCount T),
        z (Fin.castLE hq m) ∈ finDimEigSpaceK T i ∧ y m ∈ finDimRangeM T i ∧
        ∃ lam1 lam2 : ℂ,
          T (WithLp.toLp 2 (y m, z (Fin.castLE hq m))) =
            lam1 • WithLp.toLp 2 (y m, z (Fin.castLE hq m)) ∧
          T (WithLp.toLp 2 (-y m, z (Fin.castLE hq m))) =
            lam2 • WithLp.toLp 2 (-y m, z (Fin.castLE hq m)) ∧
          lam1 + lam2 ≠ 0 ∧ lam1 ≠ lam2 ∧
          (((lam1 - lam2) / (lam1 + lam2)) * (finDimEigVal T i : ℂ)) ^ 2 =
            ((finDimDelta T i ^ 2 : ℝ) : ℂ) ∧
          polarC T (z (Fin.castLE hq m)) =
            (((lam1 - lam2) / (lam1 + lam2)) * (finDimEigVal T i : ℂ)) • y m ∧
          ((polarC T)†) (y m) =
            (((lam1 - lam2) / (lam1 + lam2)) * (finDimEigVal T i : ℂ)) • z (Fin.castLE hq m) ∧
          polarV T (z (Fin.castLE hq m)) =
            (((lam1 + lam2) / (2 * finDimEigVal T i : ℂ))) • z (Fin.castLE hq m) ∧
          polarU T (y m) =
            (((lam1 + lam2) / (2 * finDimEigVal T i : ℂ))) • y m := by
  classical
  let K := EuclideanSpace ℂ (Fin n)
  have hact := fun m ↦ generic_ratios_and_active hq hT hgen hsep m
  refine ⟨generic_card_eq_finrank hq hT hgen (fun m ↦ (hact m).1), fun m ↦ ?_⟩
  obtain ⟨hz_mem, hy_mem, lam1, lam2, h1, h2, hsum, hdiff, hU_eq, hV_eq, hCz, hCy⟩ := hact m
  obtain ⟨zi, hzi_mem, hz_sum⟩ :=
    exists_unique_decomp_iSup_ortho (finDimEigSpaceK T) (finDimActiveSpaceK_def T ▸ hz_mem)
  obtain ⟨yi, hyi_mem, hy_sum⟩ :=
    exists_unique_decomp_iSup_ortho (finDimRangeM T) (hT.range_polarC_eq_iSup_finDimRangeM ▸ hy_mem)
  have hcomp_eq : ∀ i : Fin (finDimIndexCount T),
      polarC T (zi i) = (((lam1 - lam2) / (lam1 + lam2)) * (finDimEigVal T i : ℂ)) • yi i ∧
      ((polarC T)†) (yi i) =
        (((lam1 - lam2) / (lam1 + lam2)) * (finDimEigVal T i : ℂ)) • zi i := by
    have hsum_y : ∑ i, (((finDimEigVal T i : ℂ)⁻¹) • polarC T (zi i) -
        ((lam1 - lam2) / (lam1 + lam2)) • yi i) = 0 := by
      have hlhs : polarC T (Ring.inverse (polarE T) (z (Fin.castLE hq m))) =
          ∑ i, (finDimEigVal T i : ℂ)⁻¹ • polarC T (zi i) := by
        rw [hz_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [polarE_inv_mem_finDimEigSpaceK hT (hzi_mem i), map_smul]
      rw [hlhs, hy_sum, Finset.smul_sum] at hCy
      rw [← sub_eq_zero] at hCy
      simpa only [Finset.sum_sub_distrib] using hCy
    have hsum_z : ∑ i, (((finDimEigVal T i : ℂ)⁻¹) • ((polarC T)†) (yi i) -
        ((lam1 - lam2) / (lam1 + lam2)) • zi i) = 0 := by
      have hlhs : ((polarC T)†) (Ring.inverse (polarB T) (y m)) =
          ∑ i, (finDimEigVal T i : ℂ)⁻¹ • ((polarC T)†) (yi i) := by
        rw [hy_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [polarB_inv_mem_finDimRangeM hT (hyi_mem i), map_smul]
      rw [hlhs, hz_sum, Finset.smul_sum] at hCz
      rw [← sub_eq_zero] at hCz
      simpa only [Finset.sum_sub_distrib] using hCz
    intro i
    have hMi : (((finDimEigVal T i : ℂ)⁻¹) • polarC T (zi i) -
        ((lam1 - lam2) / (lam1 + lam2)) • yi i) = 0 :=
      eq_of_mem_iSup_ortho (finDimRangeM T) (fun _ _ hij ↦ hT.orthogonal_finDimRangeM hij)
        (fun j ↦ (finDimRangeM T j).sub_mem
          ((finDimRangeM T j).smul_mem _ (by rw [finDimRangeM_def]; exact ⟨zi j, hzi_mem j, rfl⟩))
          ((finDimRangeM T j).smul_mem _ (hyi_mem j))) hsum_y i
    have hKi : (((finDimEigVal T i : ℂ)⁻¹) • ((polarC T)†) (yi i) -
        ((lam1 - lam2) / (lam1 + lam2)) • zi i) = 0 :=
      eq_of_mem_iSup_ortho (finDimEigSpaceK T) (fun _ _ hij ↦ orthogonal_finDimEigSpaceK T hij)
        (fun j ↦ (finDimEigSpaceK T j).sub_mem
          ((finDimEigSpaceK T j).smul_mem _ (polarC_adj_mem_finDimEigSpaceK hT (hyi_mem j)))
          ((finDimEigSpaceK T j).smul_mem _ (hzi_mem j))) hsum_z i
    have ha : (finDimEigVal T i : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith [one_lt_finDimEigVal T i])
    refine ⟨?_, ?_⟩
    · have h := congrArg (fun v : H ↦ (finDimEigVal T i : ℂ) • v) (sub_eq_zero.mp hMi)
      rwa [smul_smul, mul_inv_cancel₀ ha, one_smul, smul_smul, mul_comm (finDimEigVal T i : ℂ)]
        at h
    · have h := congrArg (fun v : K ↦ (finDimEigVal T i : ℂ) • v) (sub_eq_zero.mp hKi)
      rwa [smul_smul, mul_inv_cancel₀ ha, one_smul, smul_smul, mul_comm (finDimEigVal T i : ℂ)]
        at h
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (finDimIndexCount T), zi i₀ ≠ 0 := by
    by_contra! hall
    have hz0 : z (Fin.castLE hq m) = 0 := by
      rw [hz_sum]; exact Finset.sum_eq_zero fun i _ ↦ hall i
    exact z.orthonormal.ne_zero (Fin.castLE hq m) hz0
  have hcoeff_sq : ∀ i : Fin (finDimIndexCount T), zi i ≠ 0 →
      (((lam1 - lam2) / (lam1 + lam2)) * (finDimEigVal T i : ℂ)) ^ 2 =
        ((finDimDelta T i ^ 2 : ℝ) : ℂ) := fun i hzi ↦ by
    obtain ⟨h1_eq, h2_eq⟩ := hcomp_eq i
    have hCC := congrArg (fun v : H ↦ ((polarC T)†) v) h1_eq
    rw [hT.adjoint_polarC_polarC_apply_of_mem_finDimEigSpaceK (hzi_mem i), map_smul, h2_eq,
      smul_smul, ← sq] at hCC
    exact (smul_left_injective ℂ hzi hCC).symm
  have hratio_sq : ∀ i : Fin (finDimIndexCount T), zi i ≠ 0 →
      ((lam1 - lam2) / (lam1 + lam2)) ^ 2 =
        ((finDimDelta T i : ℂ) / (finDimEigVal T i : ℂ)) ^ 2 := fun i hzi ↦ by
    have ha : (finDimEigVal T i : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith [one_lt_finDimEigVal T i])
    have hc := hcoeff_sq i hzi
    rw [mul_pow, div_pow] at hc
    rw [div_pow, div_pow, eq_div_iff (pow_ne_zero 2 ha)]
    simpa only [Complex.ofReal_pow] using hc
  have huniq : ∀ p : Fin (finDimIndexCount T), p ≠ i₀ → zi p = 0 := fun p hp ↦ by
    by_contra hzp
    have hsq_real : (finDimDelta T p / finDimEigVal T p) ^ 2 =
        (finDimDelta T i₀ / finDimEigVal T i₀) ^ 2 := by
      exact_mod_cast (hratio_sq p hzp).symm.trans (hratio_sq i₀ hi₀)
    have hap : finDimEigVal T p ≠ 0 := by linarith [one_lt_finDimEigVal T p]
    have hai : finDimEigVal T i₀ ≠ 0 := by linarith [one_lt_finDimEigVal T i₀]
    have h1 := finDimEigVal_sq_eq_one_add_delta_sq T p
    have h2 := finDimEigVal_sq_eq_one_add_delta_sq T i₀
    have hd1 : (finDimDelta T p / finDimEigVal T p) ^ 2 = 1 - (finDimEigVal T p ^ 2)⁻¹ := by
      field_simp [hap]; linarith
    have hd2 : (finDimDelta T i₀ / finDimEigVal T i₀) ^ 2 = 1 - (finDimEigVal T i₀ ^ 2)⁻¹ := by
      field_simp [hai]; linarith
    rw [hd1, hd2] at hsq_real
    have ha_sq : finDimEigVal T p ^ 2 = finDimEigVal T i₀ ^ 2 :=
      inv_injective (by linarith)
    exact hp (finDimEigVal_injective T ((sq_eq_sq₀ (by linarith [one_lt_finDimEigVal T p])
      (by linarith [one_lt_finDimEigVal T i₀])).mp ha_sq))
  have hz_eq_i₀ : z (Fin.castLE hq m) = zi i₀ := by
    rw [hz_sum, Finset.sum_eq_single i₀]
    · intro p _ hp; exact huniq p hp
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  have hy_uniq : ∀ p : Fin (finDimIndexCount T), p ≠ i₀ → yi p = 0 := fun p hp ↦ by
    have h1 := (hcomp_eq p).1
    rw [huniq p hp, map_zero] at h1
    have hc_ne : ((lam1 - lam2) / (lam1 + lam2)) * (finDimEigVal T p : ℂ) ≠ 0 :=
      mul_ne_zero (div_ne_zero (sub_ne_zero.mpr hdiff) hsum)
        (Complex.ofReal_ne_zero.mpr (by linarith [one_lt_finDimEigVal T p]))
    exact (smul_eq_zero.mp h1.symm).resolve_left hc_ne
  have hy_eq_i₀ : y m = yi i₀ := by
    rw [hy_sum, Finset.sum_eq_single i₀]
    · intro p _ hp; exact hy_uniq p hp
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  obtain ⟨hC_eq, hCadj_eq⟩ := hcomp_eq i₀
  rw [← hz_eq_i₀, ← hy_eq_i₀] at hC_eq hCadj_eq
  refine ⟨i₀, hz_eq_i₀ ▸ hzi_mem i₀, hy_eq_i₀ ▸ hyi_mem i₀, lam1, lam2, h1, h2, hsum, hdiff,
    hcoeff_sq i₀ hi₀, hC_eq, hCadj_eq, ?_, ?_⟩
  · rw [hV_eq, polarE_inv_mem_finDimEigSpaceK hT (hz_eq_i₀ ▸ hzi_mem i₀), smul_smul]
    congr 1; ring
  · rw [hU_eq, polarB_inv_mem_finDimRangeM hT (hy_eq_i₀ ▸ hyi_mem i₀), smul_smul]
    congr 1; ring

private lemma orthonormal_y_of_distinct {n q : ℕ} {hq : q ≤ n}
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T)
    {z : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))} {y : Fin q → H}
    (hgen : IsGenericFixedPointFamily T z y)
    (hsep : HasDistinctGenericEigenvalues hq T z y) :
    Orthonormal ℂ y := by
  have hloc := (hT.eq_finrank_and_mem_finDimEigSpaceK_of_generic hgen hsep).2
  have hnorm_y : ∀ m : Fin q, ‖y m‖ = 1 := fun m ↦ by
    obtain ⟨i, hz, _, lam1, lam2, _, _, _, _, hsq, hCz, _, _, _⟩ := hloc m
    set c : ℂ := ((lam1 - lam2) / (lam1 + lam2)) * (finDimEigVal T i : ℂ)
    have hc_norm : ‖c‖ = finDimDelta T i := by
      have hn := congrArg norm hsq
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at hn
      exact (sq_eq_sq₀ (norm_nonneg _) (pos_finDimDelta T i).le).mp hn
    have hnorm_Cz : ‖polarC T (z (Fin.castLE hq m))‖ = finDimDelta T i := by
      rw [hT.norm_polarC_apply_of_mem_finDimEigSpaceK hz, z.norm_eq_one, mul_one]
    have hmul : finDimDelta T i * ‖y m‖ = finDimDelta T i * 1 := by
      calc finDimDelta T i * ‖y m‖ = ‖c‖ * ‖y m‖ := by rw [hc_norm]
        _ = ‖c • y m‖ := (norm_smul c (y m)).symm
        _ = ‖polarC T (z (Fin.castLE hq m))‖ := by rw [← hCz]
        _ = finDimDelta T i * 1 := by rw [hnorm_Cz, mul_one]
    exact mul_left_cancel₀ (pos_finDimDelta T i).ne' hmul
  rw [orthonormal_iff_ite]
  intro m₁ m₂
  by_cases hm : m₁ = m₂
  · subst hm; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), inner_self_eq_norm_sq_to_K,
      hnorm_y m₁]; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
    obtain ⟨i₁, hz₁, hy₁, lam1₁, lam2₁, _, _, _, _, hsq₁, hCz₁, _, _, _⟩ := hloc m₁
    obtain ⟨i₂, hz₂, hy₂, lam1₂, lam2₂, _, _, _, _, hsq₂, hCz₂, _, _, _⟩ := hloc m₂
    by_cases hi : i₁ = i₂
    · subst hi
      set c₁ : ℂ := ((lam1₁ - lam2₁) / (lam1₁ + lam2₁)) * (finDimEigVal T i₁ : ℂ)
      set c₂ : ℂ := ((lam1₂ - lam2₂) / (lam1₂ + lam2₂)) * (finDimEigVal T i₁ : ℂ)
      have hc1 : c₁ ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow two_ne_zero] at hsq₁
        have hpos : (0 : ℂ) ≠ ((finDimDelta T i₁ ^ 2 : ℝ) : ℂ) :=
          (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (pos_finDimDelta T i₁).ne')).symm
        exact hpos hsq₁
      have hc2 : c₂ ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow two_ne_zero] at hsq₂
        have hpos : (0 : ℂ) ≠ ((finDimDelta T i₁ ^ 2 : ℝ) : ℂ) :=
          (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (pos_finDimDelta T i₁).ne')).symm
        exact hpos hsq₂
      have hinner0 : c₂ * (starRingEnd ℂ c₁ * ⟪y m₁, y m₂⟫_ℂ) = 0 := by
        have h0 : ⟪c₁ • y m₁, c₂ • y m₂⟫_ℂ = 0 := by
          rw [← hCz₁, ← hCz₂, hT.inner_polarC_apply_of_mem_finDimEigSpaceK hz₁,
            z.orthonormal.2 ((Fin.castLE_injective hq).ne hm), mul_zero]
        simpa only [inner_smul_left, inner_smul_right] using h0
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hinner0).resolve_left hc2)).resolve_left
        (star_ne_zero.mpr hc1)
    · exact (hT.orthogonal_finDimRangeM hi).inner_eq hy₁ hy₂

/-- Every separated generic fixed-point family with $0 < q$ lies on the boundary sphere
`operatorUnitSphere` (`main.tex` lines 158, 806). -/
theorem IsPseudoUnitary.norm_genericFixedPointMap_eq_one_of_distinct {n q : ℕ} {hq : q ≤ n}
    (hq_pos : 0 < q) {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T)
    {z : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))} {y : Fin q → H}
    (hgen : IsGenericFixedPointFamily T z y)
    (hsep : HasDistinctGenericEigenvalues hq T z y) (θ : Fin q → Bool) :
    genericFixedPointMap z y θ ∈ operatorUnitSphere H (EuclideanSpace ℂ (Fin n)) := by
  rw [mem_operatorUnitSphere_iff]
  exact norm_genericFixedPointMap_eq_one_of_orthonormal hq hq_pos z
    (orthonormal_y_of_distinct hT hgen hsep) θ

/-- **Reverse implication of Theorem `\label{y}` (`main.tex` lines 153–158, 890–895)**:
any pseudo-unitary operator admitting a separated generic fixed-point family with $0 < q$ is
non-unitary normal. -/
theorem IsPseudoUnitary.isNonUnitaryNormal_of_genericFixedPointFamily {n q : ℕ} {hq : q ≤ n}
    (hq_pos : 0 < q) {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T)
    {z : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))} {y : Fin q → H}
    (hgen : IsGenericFixedPointFamily T z y)
    (hsep : HasDistinctGenericEigenvalues hq T z y) :
    IsNonUnitaryNormal T := by
  classical
  let K := EuclideanSpace ℂ (Fin n)
  let R := LinearMap.range (polarC T : K →ₗ[ℂ] H)
  let K' := finDimActiveSpaceK T
  obtain ⟨hq_eq, hloc⟩ := hT.eq_finrank_and_mem_finDimEigSpaceK_of_generic hgen hsep
  have hC_ne : polarC T ≠ 0 := fun h0 ↦ by
    have hr0 : R = ⊥ := by
      rw [eq_bot_iff]; rintro _ ⟨w, rfl⟩; simp [h0]
    have hfin0 : q = 0 := by rw [hq_eq]; change Module.finrank ℂ R = 0; rw [hr0, finrank_bot]
    exact hq_pos.ne' hfin0
  have hy_orth : Orthonormal ℂ y := orthonormal_y_of_distinct hT hgen hsep
  let z' : Fin q → K' := fun m ↦ ⟨z (Fin.castLE hq m), by
    obtain ⟨i, hz_mem, _⟩ := hloc m
    dsimp only [K']; rw [finDimActiveSpaceK_def]
    exact le_iSup (finDimEigSpaceK T) i hz_mem⟩
  let y' : Fin q → R := fun m ↦ ⟨y m, by
    obtain ⟨i, _, hy_mem, _⟩ := hloc m
    dsimp only [R]; rw [hT.range_polarC_eq_iSup_finDimRangeM]
    exact le_iSup (finDimRangeM T) i hy_mem⟩
  have hcard_K' : Fintype.card (Fin q) = Module.finrank ℂ K' := by
    rw [Fintype.card_fin, hq_eq, hT.finrank_range_polarC]
  have hcard_R : Fintype.card (Fin q) = Module.finrank ℂ R := by
    rw [Fintype.card_fin, hq_eq]
  have hz_li : LinearIndependent ℂ z' :=
    LinearIndependent.of_comp K'.subtype
      (z.toBasis.linearIndependent.comp (Fin.castLE hq) (Fin.castLE_injective hq))
  have hy_li : LinearIndependent ℂ y' :=
    LinearIndependent.of_comp R.subtype hy_orth.linearIndependent
  let _ : Nonempty (Fin q) := ⟨⟨0, hq_pos⟩⟩
  let bK : Module.Basis (Fin q) ℂ K' := basisOfLinearIndependentOfCardEqFinrank hz_li hcard_K'
  let bR : Module.Basis (Fin q) ℂ R := basisOfLinearIndependentOfCardEqFinrank hy_li hcard_R
  have hbK_coe : ∀ m : Fin q, (bK m : K) = z (Fin.castLE hq m) := fun m ↦
    congrArg Subtype.val (congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hz_li hcard_K') m)
  have hbR_coe : ∀ m : Fin q, (bR m : H) = y m := fun m ↦
    congrArg Subtype.val (congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hy_li hcard_R) m)
  have hV_K' : ∀ w ∈ K', polarV T w ∈ K' := fun w hw ↦ by
    have hrep := congrArg Subtype.val (bK.sum_repr ⟨w, hw⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, hbK_coe] at hrep
    rw [← hrep, map_sum]
    refine Submodule.sum_mem _ fun m _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨i, hz_mem, _, _, _, _, _, _, _, _, _, _, hVz, _⟩ := hloc m
    rw [hVz]; dsimp only [K']; rw [finDimActiveSpaceK_def]
    exact Submodule.smul_mem _ _ (le_iSup (finDimEigSpaceK T) i hz_mem)
  have hU_R : ∀ h ∈ R, polarU T h ∈ R := fun h hh ↦ by
    have hrep := congrArg Subtype.val (bR.sum_repr ⟨h, hh⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, hbR_coe] at hrep
    rw [← hrep, map_sum]
    refine Submodule.sum_mem _ fun m _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨i, _, hy_mem, _, _, _, _, _, _, _, _, _, _, hUy⟩ := hloc m
    rw [hUy]; dsimp only [R]; rw [hT.range_polarC_eq_iSup_finDimRangeM]
    exact Submodule.smul_mem _ _ (le_iSup (finDimRangeM T) i hy_mem)
  have hV_K'perp : ∀ w ∈ K'ᗮ, polarV T w ∈ K'ᗮ := fun w hw u hu ↦ by
    rw [← adjoint_inner_left]
    exact hw _ (unitary_adjoint_mem_of_finiteDimensional hT.polarV_mem_unitary hV_K' u hu)
  have hU_Rperp : ∀ h ∈ Rᗮ, polarU T h ∈ Rᗮ := fun h hh u hu ↦ by
    rw [← adjoint_inner_left]
    exact hh _ (unitary_adjoint_mem_of_finiteDimensional hT.polarU_mem_unitary hU_R u hu)
  rw [hT.isNonUnitaryNormal_iff]
  refine ⟨hT.isStarNormal_iff.mpr ⟨ContinuousLinearMap.ext fun h ↦ ?_,
      ContinuousLinearMap.ext fun w ↦ ?_, ContinuousLinearMap.ext fun w ↦ ?_⟩, hC_ne⟩
  · have : CompleteSpace R := FiniteDimensional.completeSpace ℂ R
    have : R.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
    obtain ⟨h_ran, h_ran_mem, h_perp, h_perp_mem, rfl⟩ := R.exists_add_mem_mem_orthogonal h
    have hrep := congrArg Subtype.val (bR.sum_repr ⟨h_ran, h_ran_mem⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, hbR_coe] at hrep
    have h1 : polarU T (polarB T h_ran) = polarB T (polarU T h_ran) := by
      rw [← hrep]
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      congr 1
      obtain ⟨i, _, hy_mem, _, _, _, _, _, _, _, _, _, _, hUy⟩ := hloc m
      rw [hT.apply_polarB_of_mem_finDimRangeM hy_mem, map_smul, hUy, map_smul,
        hT.apply_polarB_of_mem_finDimRangeM hy_mem, smul_comm]
    have h2 : polarU T (polarB T h_perp) = polarB T (polarU T h_perp) := by
      rw [hT.apply_polarB_of_mem_orthogonal_range h_perp_mem,
        hT.apply_polarB_of_mem_orthogonal_range (hU_Rperp h_perp h_perp_mem)]
    simp [map_add, h1, h2]
  · obtain ⟨w_act, hw_act, w_perp, hw_perp, rfl⟩ := K'.exists_add_mem_mem_orthogonal w
    have hrep := congrArg Subtype.val (bK.sum_repr ⟨w_act, hw_act⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, hbK_coe] at hrep
    have h1 : polarU T (polarC T w_act) = polarC T (polarV T w_act) := by
      rw [← hrep]
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      congr 1
      obtain ⟨i, _, _, _, _, _, _, _, _, _, hCz, _, hVz, hUy⟩ := hloc m
      rw [hCz, map_smul, hUy, hVz, map_smul, hCz, smul_comm]
    have h2 : polarU T (polarC T w_perp) = polarC T (polarV T w_perp) := by
      rw [hT.polarC_apply_eq_zero_of_mem_orthogonal_finDimActiveSpaceK hw_perp,
        hT.polarC_apply_eq_zero_of_mem_orthogonal_finDimActiveSpaceK (hV_K'perp w_perp hw_perp),
        map_zero]
    simp [map_add, h1, h2]
  · obtain ⟨w_act, hw_act, w_perp, hw_perp, rfl⟩ := K'.exists_add_mem_mem_orthogonal w
    have hrep := congrArg Subtype.val (bK.sum_repr ⟨w_act, hw_act⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, hbK_coe] at hrep
    have h1 : polarV T (polarE T w_act) = polarE T (polarV T w_act) := by
      rw [← hrep]
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      congr 1
      obtain ⟨i, hz_mem, _, _, _, _, _, _, _, _, _, _, hVz, _⟩ := hloc m
      rw [apply_polarE_of_mem_finDimEigSpaceK hz_mem, map_smul, hVz, map_smul,
        apply_polarE_of_mem_finDimEigSpaceK hz_mem, smul_comm]
    have h2 : polarV T (polarE T w_perp) = polarE T (polarV T w_perp) := by
      rw [hT.apply_polarE_of_mem_orthogonal_finDimActiveSpaceK hw_perp,
        hT.apply_polarE_of_mem_orthogonal_finDimActiveSpaceK (hV_K'perp w_perp hw_perp)]
    simp [map_add, h1, h2]

/-- **Main generic fixed-point characterization (`\label{y}`, `main.tex` lines 153–158, 890–895)**:
for $T \in \mathcal{G}$ acting on $H \oplus_2 \mathbb{C}^n$ with $k = \dim(\mathrm{ran}\,C)$,
$T$ is non-unitary normal if and only if $k > 0$ and $T$ admits a separated `2 ^ k`-element generic
fixed-point family (and every separated generic family lies on `operatorUnitSphere`). -/
theorem IsPseudoUnitary.isNonUnitaryNormal_iff_genericFixedPointFamily {n : ℕ}
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) :
    IsNonUnitaryNormal T ↔
      let k := Module.finrank ℂ (LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H))
      0 < k ∧
      ∃ (hk : k ≤ n) (z : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) (y : Fin k → H),
        IsGenericFixedPointFamily T z y ∧
          HasDistinctGenericEigenvalues hk T z y ∧
          (Set.range (genericFixedPointMap z y)).ncard = 2 ^ k ∧
          ∀ θ : Fin k → Bool,
            genericFixedPointMap z y θ ∈ operatorUnitSphere H (EuclideanSpace ℂ (Fin n)) := by
  refine ⟨fun hnu ↦ ?_, fun ⟨hk_pos, hk, z, y, hgen, hsep, _, _⟩ ↦
    hT.isNonUnitaryNormal_of_genericFixedPointFamily hk_pos hgen hsep⟩
  obtain ⟨hk, z, y, hk_pos, hgen, hsep, hsph⟩ :=
    hT.exists_genericFixedPointFamily_of_isNonUnitaryNormal hnu
  exact ⟨hk_pos, hk, z, y, hgen, hsep,
    ncard_range_genericFixedPointMap hk z (isGenericFixedPointFamily_iff.mp hgen).2.1, hsph⟩

end GenericCharacterization

end

end Papers.arxiv_2210_16759
