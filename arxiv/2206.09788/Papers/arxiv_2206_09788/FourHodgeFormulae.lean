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

public import Papers.arxiv_2206_09788.GalileanHodgeFormulae

/-!
# Explicit `(1 + n)`-Decomposed Formulae for Carrollian and Minkowski Hodge Stars

This module formalizes the Carrollian and Lorentzian/Minkowski `(1 + n)`-decomposed Hodge star
formulae of Section 3.1, Section 3.2, and Appendix A.2 of
Fecko (2024), building on `Papers.arxiv_2206_09788.GalileanHodgeFormulae`:

1. **Carrollian `h̃`-based Hodge stars**:
   - `CarrollianManifold.hodgeStarHParam_spatial` (`\eqref{omega^idotsjdots=0}`):
     `*_{λ h̃, μ ω̃} r̂ = 0` for spatial `p`-forms `r̂`.
   - `CarrollianManifold.hodgeStarHParam_wedge_zero` (`\eqref{*onE0hatsCartildehab}`):
     `*_{λ h̃, μ ω̃}(e⁰ ∧ ŝ) = (μ λ^q) • *̂ ŝ`.
   - `CarrollianManifold.hodgeStarHParam_apply_decomp` (`\eqref{*onalphawithlambdaCarhab}`),
     `CarrollianManifold.hodgeStarH_apply_decomp` (`\eqref{starCarroll1}`,
     `\eqref{*onalphawithCartildehab}`), and `CarrollianManifold.hodgeStar_apply_decomp`:
     `*_C(e⁰ ∧ ŝ + r̂) = *̂ η̂ ŝ` for `p > 0`.
   - `CarrollianManifold.hodgeStarHParam_zero` and `CarrollianManifold.hodgeStarH_zero`:
     vanishing of `h̃`-based Carrollian Hodge stars at `p = 0`.
2. **Minkowski/Lorentzian Hodge star (`\eqref{starMinkowski1}`, `\eqref{*gsquared}`)**:
   - `minkowskiHodgeStarAt_apply_decomp_zero`, `minkowskiHodgeStarAt_apply_decomp_top`, and
     `minkowskiHodgeStarAt_apply_decomp`: proved directly from the genuine `hodgeRaiseAt`
     definition of `minkowskiHodgeStarAt` across all three degree regimes (`p = 0`,
     `p = k + 1` with `q = 0`, and `p = k + 1` with `q = q' + 1`).
   - `minkowskiHodgeStarAt_comp_self`: `* * α = (-1)^{n + p (n + 1 - p)} • α` for all
     `p + q = n + 1`.
-/

public section

noncomputable section

open scoped ContDiff Manifold Topology
open Module TauCeti

namespace Papers.arxiv_2206_09788

section BasisHelpers

private lemma leviCivitaSign_cons_append_succ {n k q : ℕ} (hk : k + q = n)
    (hpq : (k + 1) + q = n + 1 := by omega) (c : Fin k → Fin n) (d : Fin q → Fin n) :
    leviCivitaSign
        (Fin.append (Fin.cons 0 (Fin.succ ∘ c)) (Fin.succ ∘ d) ∘ finCongr hpq.symm) =
      leviCivitaSign (Fin.append c d ∘ finCongr hk.symm) := by
  have hcons :
      (Fin.append (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ c)) (Fin.succ ∘ d) ∘
        finCongr hpq.symm) =
      Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ (Fin.append c d ∘ finCongr hk.symm)) := by
    ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
    · have h0 : finCongr hpq.symm (0 : Fin (n + 1)) = Fin.castAdd q (0 : Fin (k + 1)) :=
        Fin.ext rfl
      simp only [Function.comp_apply, h0, Fin.append_left, Fin.cons_zero]
    · obtain ⟨u, hu⟩ := (finSumFinEquiv (m := k) (n := q)).surjective (finCongr hk.symm j)
      rcases u with r | s
      · have hcast : finCongr hpq.symm j.succ = Fin.castAdd q r.succ := by
          ext; have hval := congrArg Fin.val hu.symm
          simp only [finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_left,
            Fin.val_castAdd] at hval; simp [hval]
        simp only [Function.comp_apply, hcast, Fin.append_left, Fin.cons_succ]
        rw [← hu, finSumFinEquiv_apply_left, Fin.append_left]
      · have hcast : finCongr hpq.symm j.succ = Fin.natAdd (k + 1) s := by
          ext; have hval := congrArg Fin.val hu.symm
          simp only [finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_right,
            Fin.val_natAdd] at hval
          simp only [finCongr_apply, Fin.val_cast, Fin.val_succ, Fin.val_natAdd]; omega
        simp only [Function.comp_apply, hcast, Fin.append_right, Fin.cons_succ]
        rw [← hu, finSumFinEquiv_apply_right, Fin.append_right]
  rw [hcons, leviCivitaSign_cons_zero]

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]

private lemma basisCovectorWedge_of_not_injective {n p : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    {a : Fin p → Fin (n + 1)} (ha : ¬ Function.Injective a) : basisCovectorWedge e a = 0 := by
  rw [Function.Injective] at ha; push Not at ha
  obtain ⟨r₁, r₂, haeq, hrne⟩ := ha; ext v; rw [basisCovectorWedge_apply]
  exact Matrix.det_zero_of_row_eq hrne (funext fun s ↦ by simp [Matrix.of_apply, haeq])

private lemma basisCovectorWedge_comp_perm {n p : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (a : Fin p → Fin (n + 1)) (σ : Equiv.Perm (Fin p)) :
    basisCovectorWedge e (a ∘ σ) = (Equiv.Perm.sign σ : ℝ) • basisCovectorWedge e a := by
  ext v; rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, basisCovectorWedge_apply,
    basisCovectorWedge_apply]
  have hsub : (Matrix.of fun r s : Fin p ↦ continuousDualBasis e ((a ∘ σ) r) (v s)) =
      (Matrix.of fun r s : Fin p ↦ continuousDualBasis e (a r) (v s)).submatrix σ id := rfl
  rw [hsub, Matrix.det_permute]

private lemma basisCovectorWedge_cons_zero_apply {n k : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (c : Fin k → Fin n) (v : Fin (k + 1) → V) :
    basisCovectorWedge e (Fin.cons 0 (Fin.succ ∘ c)) v =
      ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) *
        continuousDualBasis e 0 (v i) * spatialBasisWedge e c (i.removeNth v) := by
  rw [basisCovectorWedge_apply, Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : ((Matrix.of fun r s : Fin (k + 1) ↦ continuousDualBasis e
      ((Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ c) : Fin (k + 1) → Fin (n + 1)) r)
      (v s)).submatrix Fin.succ i.succAbove) =
      (Matrix.of fun r s : Fin k ↦
        continuousDualBasis e (Fin.succ (c r)) ((i.removeNth v) s)) := rfl
  rw [hsub, spatialBasisWedge_def, basisCovectorWedge_apply]
  simp only [Matrix.of_apply, Fin.cons_zero]; rfl

end BasisHelpers

/-! ### 1. Explicit `(1 + n)`-Decomposed Formulae for `h̃`-Based Carrollian Hodge Stars -/

section CarrollianFormulae

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
@[reducible] private instance instNormedAddCommGroupTS {x : M} :
    NormedAddCommGroup (TangentSpace I x) :=
  let m : MetricSpace (TangentSpace I x) := inferInstanceAs (MetricSpace E)
  let ng : NormedAddCommGroup (TangentSpace I x) := inferInstanceAs (NormedAddCommGroup E)
  { m.replaceTopology (by rfl) with
    toAddCommGroup := inferInstance, norm := ng.norm, dist_eq := ng.dist_eq }

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
@[reducible] private instance instNormedSpaceTS {x : M} :
    NormedSpace ℝ (TangentSpace I x) :=
  let ns : NormedSpace ℝ (TangentSpace I x) := inferInstanceAs (NormedSpace ℝ E)
  { toModule := inferInstance, norm_smul_le := ns.norm_smul_le }

private lemma hodgeLowerAt_sum {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    {n p q : ℕ} (hV : finrank ℝ V = n + 1) (hTilde : V →L[ℝ] V →L[ℝ] ℝ)
    (ΩTilde : (V →L[ℝ] ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ) (hpq : p + q = n + 1) {ι : Type*}
    (s : Finset ι) (f : ι → V [⋀^Fin p]→L[ℝ] ℝ) :
    hodgeLowerAt hV hTilde ΩTilde hpq (∑ i ∈ s, f i) =
      ∑ i ∈ s, hodgeLowerAt hV hTilde ΩTilde hpq (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, hodgeLowerAt_add, ih]

/-- `\eqref{omega^idotsjdots=0}`: `h̃`-based Carrollian Hodge star annihilates any spatial
`p`-form `r̂` (`p + q = n + 1`). -/
theorem CarrollianManifold.hodgeStarHParam_spatial {n p q : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (C : CarrollianManifold I M o)
    (lam mu : ℝ) (hpq : p + q = n + 1) {x : M}
    {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x e)
    {rHat : TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ} (hr : IsSpatialForm e rHat) :
    hodgeLowerAt (((trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x
        (FiberBundle.mem_baseSet_trivializationAt' x)).toLinearEquiv.finrank_eq.trans
        (o.card_eq.symm.trans (Fintype.card_fin (n + 1))))
      (lam • C.hTilde x) (mu • C.dualTopFormAt x) hpq rHat = 0 := by
  have hV : finrank ℝ (TangentSpace I x) = n + 1 :=
    tangentSpace_finrank_eq (model_finrank_eq_of_orientation o) x
  have hbasis (c : Fin p → Fin n) :
      hodgeLowerAt hV (lam • C.hTilde x) (mu • C.dualTopFormAt x) hpq
        (spatialBasisWedge e c) = 0 := by
    rw [spatialBasisWedge_def, hodgeLowerAt_apply_basis]
    simp_rw [loweredMixedTensor_of_diag (lam • C.hTilde x) (mu • C.dualTopFormAt x) e hpq
      (fun a : Fin (n + 1) ↦ if a = 0 then 0 else lam) fun i j ↦ by
        simp only [smul_apply, smul_eq_mul, he.2.2]
        by_cases hij : i = j
        · subst hij; by_cases hi : i = 0 <;> simp [hi]
        · simp [hij],
      ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      C.dualTopFormAt_eq_of_adapted he, frameDualTopForm_append_basis e hpq]
    rw [Finset.sum_eq_zero, smul_zero]; intro b _
    by_cases hb0 : ∃ s : Fin q, b s = 0
    · obtain ⟨s₀, hs₀⟩ := hb0
      rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀]), zero_mul, zero_smul]
    · push Not at hb0
      have hnotinj : ¬ Function.Injective (Fin.append (Fin.succ ∘ c) b ∘ finCongr hpq.symm) := by
        intro hinj
        obtain ⟨idx, hidx⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩).2 0
        obtain ⟨u, hu⟩ := finSumFinEquiv.surjective (finCongr hpq.symm idx)
        rcases u with r | s
        · simp [Fin.append_left, ← hu] at hidx
        · simp [Fin.append_right, ← hu, hb0 s] at hidx
      rw [leviCivitaSign_of_not_injective hnotinj, mul_zero, mul_zero, zero_smul]
  conv_lhs => rw [eq_sum_spatialBasisWedge e hr]
  rw [hodgeLowerAt_smul, hodgeLowerAt_sum]; simp [hbasis]

/-- `\eqref{*onE0hatsCartildehab}`: action of `C.hodgeStarHParam lam mu` on `e⁰ ∧ ŝ` when
`k + q = n` (`(k + 1) + q = n + 1`). -/
theorem CarrollianManifold.hodgeStarHParam_wedge_zero {n k q : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (C : CarrollianManifold I M o)
    (lam mu : ℝ) (hk : k + q = n) {x : M}
    {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x e)
    {sHat : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (hs : IsSpatialForm e sHat) :
    hodgeLowerAt (((trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x
        (FiberBundle.mem_baseSet_trivializationAt' x)).toLinearEquiv.finrank_eq.trans
        (o.card_eq.symm.trans (Fintype.card_fin (n + 1))))
      (lam • C.hTilde x) (mu • C.dualTopFormAt x) (by omega : (k + 1) + q = n + 1)
      (ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) sHat) =
      (mu * lam ^ q) • spatialHodgeStarAt e hk sHat := by
  have hpq : (k + 1) + q = n + 1 := by omega
  have hV : finrank ℝ (TangentSpace I x) = n + 1 :=
    tangentSpace_finrank_eq (model_finrank_eq_of_orientation o) x
  conv_lhs => rw [eq_sum_wedgeCovector_zero_spatial e hs]
  rw [hodgeLowerAt_smul, hodgeLowerAt_sum]
  have hbasis (c : Fin k → Fin n) :
      hodgeLowerAt hV (lam • C.hTilde x) (mu • C.dualTopFormAt x) hpq
        (basisCovectorWedge e (Fin.cons 0 (Fin.succ ∘ c))) =
      (mu * lam ^ q) • spatialHodgeStarAt e hk (spatialBasisWedge e c) := by
    rw [hodgeLowerAt_apply_basis]
    simp_rw [loweredMixedTensor_of_diag (lam • C.hTilde x) (mu • C.dualTopFormAt x) e hpq
      (fun a : Fin (n + 1) ↦ if a = 0 then 0 else lam) fun i j ↦ by
        simp only [smul_apply, smul_eq_mul, he.2.2]
        by_cases hij : i = j
        · subst hij; by_cases hi : i = 0 <;> simp [hi]
        · simp [hij],
      ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      C.dualTopFormAt_eq_of_adapted he, frameDualTopForm_append_basis e hpq]
    let S : Finset (Fin q → Fin (n + 1)) :=
      Finset.univ.image (fun d : Fin q → Fin n ↦ Fin.succ ∘ d)
    have hsub : (∑ b : Fin q → Fin (n + 1),
          ((∏ s : Fin q, if b s = 0 then (0 : ℝ) else lam) *
            (mu * leviCivitaSign (Fin.append (Fin.cons 0 (Fin.succ ∘ c)) b ∘
              finCongr hpq.symm))) • basisCovectorWedge e b) =
        ∑ b ∈ S, ((∏ s : Fin q, if b s = 0 then (0 : ℝ) else lam) *
            (mu * leviCivitaSign (Fin.append (Fin.cons 0 (Fin.succ ∘ c)) b ∘
              finCongr hpq.symm))) • basisCovectorWedge e b := by
      symm; refine Finset.sum_subset (Finset.subset_univ S) fun b _ hbS ↦ ?_
      have hex0 : ∃ s : Fin q, b s = 0 := by
        by_contra! hne0; apply hbS; rw [Finset.mem_image]
        exact ⟨fun s ↦ (b s).pred (hne0 s), Finset.mem_univ _, funext fun s ↦ by simp⟩
      obtain ⟨s₀, hs₀⟩ := hex0
      rw [Finset.prod_eq_zero (Finset.mem_univ s₀) (by simp [hs₀]), zero_mul, zero_smul]
    rw [hsub, Finset.sum_image]
    · have hterm (d : Fin q → Fin n) :
          ((∏ s : Fin q, if (Fin.succ ∘ d) s = (0 : Fin (n + 1)) then (0 : ℝ) else lam) *
            (mu * leviCivitaSign (Fin.append (Fin.cons 0 (Fin.succ ∘ c)) (Fin.succ ∘ d) ∘
              finCongr hpq.symm))) • basisCovectorWedge e (Fin.succ ∘ d) =
          (mu * lam ^ q * leviCivitaSign (Fin.append c d ∘ finCongr hk.symm)) •
            spatialBasisWedge e d := by
        have hprod_lam :
            (∏ s : Fin q, if (Fin.succ ∘ d) s = 0 then (0 : ℝ) else lam) = lam ^ q := by
          simp [Function.comp_apply, Fin.succ_ne_zero]
        simp only [hprod_lam, leviCivitaSign_cons_append_succ hk hpq, ← spatialBasisWedge_def]
        congr 1; ring
      simp_rw [hterm, mul_smul]; rw [← Finset.smul_sum, ← Finset.smul_sum,
        spatialHodgeStarAt_spatialBasisWedge]; ext v
      simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]; ring
    · intro d₁ _ d₂ _ h; exact funext fun s ↦ Fin.succ_injective n (congrFun h s)
  simp_rw [hodgeLowerAt_smul, hbasis]; conv_rhs => rw [eq_sum_spatialBasisWedge e hs]
  rw [spatialHodgeStarAt_smul, spatialHodgeStarAt_sum, smul_smul, mul_comm]
  simp_rw [spatialHodgeStarAt_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_; simp only [smul_smul]; congr 1; ring

/-- `\eqref{*onalphawithlambdaCarhab}`: full `(1 + n)`-decomposed formula for
`C.hodgeStarHParam lam mu` on `α = e⁰ ∧ ŝ + r̂` (`k + q = n`, `(k + 1) + q = n + 1`). -/
theorem CarrollianManifold.hodgeStarHParam_apply_decomp {n k q : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (C : CarrollianManifold I M o)
    (lam mu : ℝ) (hk : k + q = n) (hpq : (k + 1) + q = n + 1 := by omega)
    (α : SmoothForm I M ℝ (k + 1)) (x : M) {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x e)
    {sHat : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
    {rHat : TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hs : IsSpatialForm e sHat) (hr : IsSpatialForm e rHat)
    (hα : α.1 x = ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) sHat + rHat) :
    (C.hodgeStarHParam lam mu hpq α).1 x = (mu * lam ^ q) • spatialHodgeStarAt e hk sHat := by
  rw [C.hodgeStarHParam_apply_at, hα, hodgeLowerAt_add,
    C.hodgeStarHParam_wedge_zero lam mu hk he hs,
    C.hodgeStarHParam_spatial lam mu hpq he hr, add_zero]

/-- `\eqref{starCarroll1}`, `\eqref{*onalphawithCartildehab}`: canonical `h̃`-based Carrollian
Hodge star (`λ = -1`, `μ = (-1)^n`) acts on `α = e⁰ ∧ ŝ + r̂` by
`*_C(e⁰ ∧ ŝ + r̂) = *̂ η̂ ŝ` for `p = k + 1 > 0`. -/
theorem CarrollianManifold.hodgeStarH_apply_decomp {n k q : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (C : CarrollianManifold I M o)
    (hk : k + q = n) (hpq : (k + 1) + q = n + 1 := by omega)
    (α : SmoothForm I M ℝ (k + 1)) (x : M) {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x e)
    {sHat : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
    {rHat : TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hs : IsSpatialForm e sHat) (hr : IsSpatialForm e rHat)
    (hα : α.1 x = ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) sHat + rHat) :
    (C.hodgeStarH hpq α).1 x = spatialHodgeStarAt e hk (spatialMainInvolution sHat) := by
  rw [C.hodgeStarH_apply_at,
    C.hodgeStarHParam_apply_decomp (-1) ((-1 : ℝ) ^ n) hk hpq α x he hs hr hα,
    spatialMainInvolution_def, spatialHodgeStarAt_smul]
  congr 1; rw [← hk, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num

/-- `\eqref{starCarroll1}`: canonical composite Carrollian Hodge star acts on `α = e⁰ ∧ ŝ + r̂`
by `*_C(e⁰ ∧ ŝ + r̂) = *̂ η̂ ŝ` for all `0 < p` (`p = k + 1`). -/
theorem CarrollianManifold.hodgeStar_apply_decomp {n k q : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (C : CarrollianManifold I M o)
    (hk : k + q = n) (hpq : (k + 1) + q = n + 1 := by omega)
    (α : SmoothForm I M ℝ (k + 1)) (x : M) {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x e)
    {sHat : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
    {rHat : TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hs : IsSpatialForm e sHat) (hr : IsSpatialForm e rHat)
    (hα : α.1 x = ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) sHat + rHat) :
    (C.hodgeStar hpq α).1 x = spatialHodgeStarAt e hk (spatialMainInvolution sHat) := by
  rw [C.hodgeStar_eq_hodgeStarH hpq (Nat.succ_ne_zero k)]
  exact C.hodgeStarH_apply_decomp hk hpq α x he hs hr hα

/-- For `0`-forms (`p = 0`), `C.hodgeStarHParam lam mu` vanishes identically (Section 3.1:
`*_C` based on `h̃_{ab}` vanishes for `p = 0`). -/
theorem CarrollianManifold.hodgeStarHParam_zero {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (C : CarrollianManifold I M o)
    (lam mu : ℝ) (hpq : 0 + (n + 1) = n + 1 := zero_add (n + 1))
    (α : SmoothForm I M ℝ 0) : C.hodgeStarHParam lam mu hpq α = 0 := by
  ext x v; obtain ⟨e, he⟩ := C.exists_adaptedBasis x
  rw [C.hodgeStarHParam_apply_at,
    C.hodgeStarHParam_spatial lam mu hpq he (isSpatialForm_zero_deg e (α.1 x))]; rfl

/-- Canonical `h̃`-based Carrollian Hodge star vanishes at `p = 0`. -/
theorem CarrollianManifold.hodgeStarH_zero {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (C : CarrollianManifold I M o)
    (hpq : 0 + (n + 1) = n + 1 := zero_add (n + 1))
    (α : SmoothForm I M ℝ 0) : C.hodgeStarH hpq α = 0 := by
  ext x; rw [C.hodgeStarH_apply_at, C.hodgeStarHParam_zero (-1) ((-1 : ℝ) ^ n) hpq α]

end CarrollianFormulae

/-! ### 2. Lorentzian/Minkowski `(1 + n)`-Decomposition and Involution -/

section MinkowskiInvolution

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]

private lemma minkowskiHodgeStarAt_sum {n p q : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (hpq : p + q = n + 1) {ι : Type*} (s : Finset ι) (f : ι → V [⋀^Fin p]→L[ℝ] ℝ) :
    minkowskiHodgeStarAt e hpq (∑ i ∈ s, f i) = ∑ i ∈ s, minkowskiHodgeStarAt e hpq (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, minkowskiHodgeStarAt_add, ih]

private lemma insertNth_zero_cycleRange_pt {n q' : ℕ} (idx : Fin (q' + 1))
    (d : Fin q' → Fin n) (r : Fin (q' + 1)) :
    @Fin.insertNth _ (fun _ ↦ Fin (n + 1)) idx 0 (Fin.succ ∘ d) ((idx.cycleRange).symm r) =
      (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ d) : Fin (q' + 1) → Fin (n + 1)) r := by
  refine Fin.cases ?_ (fun j ↦ ?_) r
  · simp [(Equiv.symm_apply_eq idx.cycleRange).mpr (Fin.cycleRange_self idx).symm]
  · simp [(Equiv.symm_apply_eq idx.cycleRange).mpr (Fin.cycleRange_succAbove idx j).symm]

private lemma leviCivitaSign_insert_zero_pt {n p q' : ℕ} (hpq' : p + q' = n)
    (c : Fin p → Fin n) (idx : Fin (q' + 1)) (d : Fin q' → Fin n) :
    leviCivitaSign (Fin.append (Fin.succ ∘ c) (idx.insertNth 0 (Fin.succ ∘ d)) ∘
        finCongr (by omega : p + (q' + 1) = n + 1).symm) =
      ((-1 : ℝ) ^ (idx : ℕ)) * leviCivitaSign
        (Fin.append (Fin.succ ∘ c) (Fin.cons 0 (Fin.succ ∘ d)) ∘
          finCongr (by omega : p + (q' + 1) = n + 1).symm) := by
  let e₀ : Fin p ⊕ Fin (q' + 1) ≃ Fin (n + 1) :=
    (finSumFinEquiv (m := p) (n := q' + 1)).trans (finCongr (by omega : p + (q' + 1) = n + 1))
  let τ : Equiv.Perm (Fin (n + 1)) :=
    e₀.permCongr (Equiv.sumCongr (Equiv.refl (Fin p)) idx.cycleRange)
  have hcomp :
      (Fin.append (Fin.succ ∘ c) (idx.insertNth 0 (Fin.succ ∘ d)) ∘
        finCongr (by omega : p + (q' + 1) = n + 1).symm) =
      (Fin.append (Fin.succ ∘ c) (Fin.cons 0 (Fin.succ ∘ d)) ∘
        finCongr (by omega : p + (q' + 1) = n + 1).symm) ∘ τ := by
    ext k; obtain ⟨u, hu⟩ := (finSumFinEquiv (m := p) (n := q' + 1)).surjective
      (finCongr (by omega : p + (q' + 1) = n + 1).symm k)
    have hk : finCongr (by omega : p + (q' + 1) = n + 1).symm k = finSumFinEquiv u := hu.symm
    have h1 : (Fin.append (Fin.succ ∘ c) (Fin.cons 0 (Fin.succ ∘ d)) ∘
          finCongr (by omega : p + (q' + 1) = n + 1).symm) (τ k) =
        Fin.append (Fin.succ ∘ c) (Fin.cons 0 (Fin.succ ∘ d))
          (finSumFinEquiv (((Equiv.refl (Fin p)).sumCongr idx.cycleRange) u)) := by
      have he₀ : e₀.symm k = u := by simp [e₀, hk]
      simp only [τ, Function.comp_apply, Equiv.permCongr_apply, he₀, e₀, Equiv.trans_apply,
        finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
    rw [Function.comp_apply, Function.comp_apply, hk, h1]
    rcases u with r | j
    · simp [Fin.append_left]
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, Fin.append_right, finSumFinEquiv_apply_right]
      rw [← insertNth_zero_cycleRange_pt idx d, Equiv.symm_apply_apply]
  rw [hcomp, leviCivitaSign_comp_perm]
  simp [τ, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Fin.sign_cycleRange]

private lemma leviCivitaSign_append_cons_zero_pt {n p q' : ℕ} (hpq' : p + q' = n)
    (c : Fin p → Fin n) (d : Fin q' → Fin n) :
    leviCivitaSign
        (Fin.append (Fin.succ ∘ c) (Fin.cons 0 (Fin.succ ∘ d)) ∘
          finCongr (by omega : p + (q' + 1) = n + 1).symm) =
      (-1 : ℝ) ^ p * leviCivitaSign (Fin.append c d ∘ finCongr hpq'.symm) := by
  have hcongr_in : (Fin.append (Fin.succ ∘ c) (Fin.cons 0 (Fin.succ ∘ d)) ∘
        finCongr (by omega : p + (q' + 1) = n + 1).symm) =
      (finCongr (by omega : n + 1 = p + q' + 1)).symm ∘ (Fin.append (Fin.succ ∘
        (finCongr hpq'.symm ∘ c)) (Fin.cons 0 (Fin.succ ∘ (finCongr hpq'.symm ∘ d))) ∘
          finCongr (by omega : p + q' + 1 = p + (q' + 1))) ∘
        finCongr (by omega : n + 1 = p + q' + 1) := by
    ext k; obtain ⟨u, hu⟩ := (finSumFinEquiv (m := p) (n := q' + 1)).surjective
      (finCongr (by omega : p + (q' + 1) = n + 1).symm k)
    have hk : finCongr (by omega : p + (q' + 1) = n + 1).symm k = finSumFinEquiv u := hu.symm
    rcases u with r | j
    · simp [Fin.append, hk, finCongr_apply]
    · induction j using Fin.cases with
      | zero => simp [Fin.append, hk, finCongr_apply]
      | succ j' => simp [Fin.append, hk, finCongr_apply]
  rw [hcongr_in, leviCivitaSign_conj_equiv (finCongr (by omega : n + 1 = p + q' + 1)),
    leviCivitaSign_append_zero_mid, leviCivitaSign_cons_zero]; congr 1
  have hcongr_out : Fin.append (finCongr hpq'.symm ∘ c) (finCongr hpq'.symm ∘ d) =
      (finCongr hpq').symm ∘ (Fin.append c d ∘ finCongr hpq'.symm) ∘ finCongr hpq' := by
    ext k; obtain ⟨u, hu⟩ := (finSumFinEquiv (m := p) (n := q')).surjective k
    subst hu; rcases u with r | j <;> simp [Fin.append]
  rw [hcongr_out, leviCivitaSign_conj_equiv (finCongr hpq')]

private lemma basisCovectorWedge_insert_zero_pt {n q' : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (idx : Fin (q' + 1)) (d : Fin q' → Fin n) :
    basisCovectorWedge e (idx.insertNth (0 : Fin (n + 1)) (Fin.succ ∘ d)) =
      ((-1 : ℝ) ^ (idx : ℕ)) • basisCovectorWedge e (Fin.cons 0 (Fin.succ ∘ d)) := by
  ext v; rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    basisCovectorWedge_apply, basisCovectorWedge_apply]
  have hrow : (Matrix.of fun r s : Fin (q' + 1) ↦ continuousDualBasis e
        (@Fin.insertNth _ (fun _ ↦ Fin (n + 1)) idx 0 (Fin.succ ∘ d) r) (v s)) =
      (Matrix.of fun r s : Fin (q' + 1) ↦ continuousDualBasis e
        ((Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ d) : Fin (q' + 1) → Fin (n + 1)) r)
        (v s)).submatrix idx.cycleRange id := by
    ext r s; simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq]
    congr 2; rw [← insertNth_zero_cycleRange_pt idx d (idx.cycleRange r), Equiv.symm_apply_apply]
  rw [hrow, Matrix.det_permute, Fin.sign_cycleRange]; simp

private lemma minkowski_spatial_basis_tvs {n p q' : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (hpq' : p + q' = n) (hpq : p + (q' + 1) = n + 1 := by omega) (c : Fin p → Fin n) :
    minkowskiHodgeStarAt e hpq (spatialBasisWedge e c) =
      ((Nat.factorial q' : ℝ)⁻¹) • ∑ d : Fin q' → Fin n,
        leviCivitaSign (Fin.append c d ∘ finCongr hpq'.symm) •
          basisCovectorWedge e (Fin.cons 0 (Fin.succ ∘ d)) := by
  classical
  have hprod : (∏ r : Fin p, if (Fin.succ ∘ c) r = (0 : Fin (n + 1)) then (1 : ℝ) else -1) =
      (-1 : ℝ) ^ p := by simp [Function.comp_apply, Fin.succ_ne_zero]
  rw [minkowskiHodgeStarAt_def, spatialBasisWedge_def, hodgeRaiseAt_apply_basis]
  simp_rw [raisedMixedTensor_of_diag (minkowskiCometricAt e) (frameVolumeForm e) e hpq
    (fun a : Fin (n + 1) ↦ if a = 0 then (1 : ℝ) else -1)
    (minkowskiCometricAt_apply_dual e), frameVolumeForm_append_basis e hpq, hprod]
  let fIns : Fin (q' + 1) × (Fin q' → Fin n) → (Fin (q' + 1) → Fin (n + 1)) :=
    fun pair ↦ pair.1.insertNth (0 : Fin (n + 1)) (Fin.succ ∘ pair.2)
  let S : Finset (Fin (q' + 1) → Fin (n + 1)) := Finset.univ.image fIns
  have hsub : (∑ b : Fin (q' + 1) → Fin (n + 1), ((-1 : ℝ) ^ p * leviCivitaSign
        (Fin.append (Fin.succ ∘ c) b ∘ finCongr hpq.symm)) • basisCovectorWedge e b) =
      ∑ b ∈ S, ((-1 : ℝ) ^ p * leviCivitaSign
        (Fin.append (Fin.succ ∘ c) b ∘ finCongr hpq.symm)) • basisCovectorWedge e b := by
    symm; refine Finset.sum_subset (Finset.subset_univ S) fun b _ hbS ↦ ?_
    have hnotinj : ¬ Function.Injective (Fin.append (Fin.succ ∘ c) b ∘ finCongr hpq.symm) := by
      intro hinj; apply hbS
      have hbinj : Function.Injective b := fun s₁ s₂ hbs ↦ by
        have h1 := hinj (a₁ := finCongr hpq (finSumFinEquiv (Sum.inr s₁)))
          (a₂ := finCongr hpq (finSumFinEquiv (Sum.inr s₂))) (by simp [Fin.append, hbs])
        simpa using h1
      obtain ⟨k, hk⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩).2 0
      obtain ⟨u, hu⟩ := finSumFinEquiv.surjective (finCongr hpq.symm k)
      rw [Function.comp_apply, ← hu] at hk
      rcases u with r | idx
      · exact absurd hk (by simp [Fin.append_left, Fin.succ_ne_zero])
      · have hidx0 : b idx = 0 := by simpa [Fin.append_right] using hk
        have hne : ∀ j : Fin q', b (idx.succAbove j) ≠ 0 := fun j h0 ↦
          Fin.succAbove_ne idx j (hbinj (h0.trans hidx0.symm))
        rw [Finset.mem_image]
        refine ⟨(idx, fun j ↦ (b (idx.succAbove j)).pred (hne j)), Finset.mem_univ _, ?_⟩
        ext s; dsimp only [fIns]
        by_cases hs : s = idx
        · subst hs; simp [Fin.insertNth_apply_same, hidx0]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hs; simp [Fin.insertNth_apply_succAbove]
    rw [leviCivitaSign_of_not_injective hnotinj, mul_zero, zero_smul]
  have hfIns_inj : Set.InjOn fIns (Finset.univ : Finset (Fin (q' + 1) × (Fin q' → Fin n))) := by
    intro ⟨i₁, d₁⟩ _ ⟨i₂, d₂⟩ _ heq
    have hi : i₁ = i₂ := by
      by_contra hne; obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
      have h0 := congrFun heq i₁; dsimp only [fIns] at h0
      rw [Fin.insertNth_apply_same, ← hj, Fin.insertNth_apply_succAbove] at h0
      exact Fin.succ_ne_zero (d₂ j) h0.symm
    subst hi; congr 1; funext j; have hj := congrFun heq (i₁.succAbove j)
    simp only [fIns, Fin.insertNth_apply_succAbove] at hj; exact Fin.succ_injective n hj
  rw [hsub, Finset.sum_image hfIns_inj, Fintype.sum_prod_type]
  have hterm (idx : Fin (q' + 1)) (d : Fin q' → Fin n) :
      ((-1 : ℝ) ^ p * leviCivitaSign (Fin.append (Fin.succ ∘ c) (fIns (idx, d)) ∘
        finCongr hpq.symm)) • basisCovectorWedge e (fIns (idx, d)) =
      leviCivitaSign (Fin.append c d ∘ finCongr hpq'.symm) •
        basisCovectorWedge e (Fin.cons 0 (Fin.succ ∘ d)) := by
    dsimp only [fIns]
    rw [basisCovectorWedge_insert_zero_pt, leviCivitaSign_insert_zero_pt hpq' c idx d,
      leviCivitaSign_append_cons_zero_pt hpq' c d, smul_smul]; congr 1
    have hsq1 : (-1 : ℝ) ^ (idx : ℕ) * (-1 : ℝ) ^ (idx : ℕ) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hsq2 : (-1 : ℝ) ^ p * (-1 : ℝ) ^ p = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc ((-1 : ℝ) ^ p * ((-1 : ℝ) ^ (idx : ℕ) * ((-1 : ℝ) ^ p *
            leviCivitaSign (Fin.append c d ∘ finCongr hpq'.symm)))) * (-1 : ℝ) ^ (idx : ℕ)
      _ = ((-1 : ℝ) ^ p * (-1 : ℝ) ^ p) * ((-1 : ℝ) ^ (idx : ℕ) * (-1 : ℝ) ^ (idx : ℕ)) *
          leviCivitaSign (Fin.append c d ∘ finCongr hpq'.symm) := by ring
      _ = leviCivitaSign (Fin.append c d ∘ finCongr hpq'.symm) := by rw [hsq1, hsq2]; ring
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, Nat.factorial_succ, Nat.cast_mul]
  congr 1; have hq_ne : (q' + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hq_ne]

private lemma minkowski_cons_zero_basis_tvs {n k q : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (hk : k + q = n) (hpq : (k + 1) + q = n + 1 := by omega) (c : Fin k → Fin n) :
    minkowskiHodgeStarAt e hpq (basisCovectorWedge e (Fin.cons 0 (Fin.succ ∘ c))) =
      (-1 : ℝ) ^ k • spatialHodgeStarAt e hk (spatialBasisWedge e c) := by
  have hprod : (∏ r : Fin (k + 1), if (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ c) :
      Fin (k + 1) → Fin (n + 1)) r = 0 then (1 : ℝ) else -1) = (-1 : ℝ) ^ k := by
    rw [Fin.prod_univ_succ]; simp [Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero]
  rw [minkowskiHodgeStarAt_def, hodgeRaiseAt_apply_basis]
  simp_rw [raisedMixedTensor_of_diag (minkowskiCometricAt e) (frameVolumeForm e) e hpq
    (fun a : Fin (n + 1) ↦ if a = 0 then (1 : ℝ) else -1)
    (minkowskiCometricAt_apply_dual e), frameVolumeForm_append_basis e hpq, hprod]
  let S : Finset (Fin q → Fin (n + 1)) :=
    Finset.univ.image (fun d : Fin q → Fin n ↦ Fin.succ ∘ d)
  have hsub : (∑ b : Fin q → Fin (n + 1), ((-1 : ℝ) ^ k * leviCivitaSign
        (Fin.append (Fin.cons 0 (Fin.succ ∘ c)) b ∘ finCongr hpq.symm)) •
        basisCovectorWedge e b) =
      ∑ b ∈ S, ((-1 : ℝ) ^ k * leviCivitaSign
        (Fin.append (Fin.cons 0 (Fin.succ ∘ c)) b ∘ finCongr hpq.symm)) •
        basisCovectorWedge e b := by
    symm; refine Finset.sum_subset (Finset.subset_univ S) fun b _ hbS ↦ ?_
    have hnotinj : ¬ Function.Injective
        (Fin.append (Fin.cons 0 (Fin.succ ∘ c)) b ∘ finCongr hpq.symm) := by
      intro hinj; apply hbS
      have hne0 : ∀ s : Fin q, b s ≠ 0 := fun s hs0 ↦ by
        have h1 := hinj (a₁ := finCongr hpq (finSumFinEquiv (Sum.inl 0)))
          (a₂ := finCongr hpq (finSumFinEquiv (Sum.inr s)))
          (by simp [Fin.append_left, Fin.append_right, hs0])
        have h2 := congrArg (finSumFinEquiv.symm ∘ finCongr hpq.symm) h1; simp at h2
      rw [Finset.mem_image]
      exact ⟨fun s ↦ (b s).pred (hne0 s), Finset.mem_univ _, funext fun s ↦ by simp⟩
    rw [leviCivitaSign_of_not_injective hnotinj, mul_zero, zero_smul]
  rw [hsub, Finset.sum_image]
  · simp_rw [leviCivitaSign_cons_append_succ hk hpq, ← spatialBasisWedge_def]
    rw [spatialHodgeStarAt_spatialBasisWedge, smul_smul]; ext v
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply,
      smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun d _ ↦ by ring
  · intro d₁ _ d₂ _ h; exact funext fun s ↦ Fin.succ_injective n (congrFun h s)

private lemma minkowski_double_spatial_basis {n p q' : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (hpq' : p + q' = n) (hpq : p + (q' + 1) = n + 1) (hqp : (q' + 1) + p = n + 1)
    (c : Fin p → Fin n) :
    minkowskiHodgeStarAt e hqp (minkowskiHodgeStarAt e hpq (spatialBasisWedge e c)) =
      ((-1 : ℝ) ^ (n + p * (q' + 1))) • spatialBasisWedge e c := by
  rw [minkowski_spatial_basis_tvs e hpq' hpq c, minkowskiHodgeStarAt_smul, minkowskiHodgeStarAt_sum]
  simp_rw [minkowskiHodgeStarAt_smul, minkowski_cons_zero_basis_tvs e (add_comm p q' ▸ hpq') hqp,
    smul_comm _ ((-1 : ℝ) ^ q')]
  rw [← Finset.smul_sum, smul_comm ((Nat.factorial q' : ℝ)⁻¹)]
  simp_rw [← spatialHodgeStarAt_smul]
  rw [← spatialHodgeStarAt_sum, ← spatialHodgeStarAt_smul,
    ← spatialHodgeStarAt_spatialBasisWedge e hpq' c,
    spatialHodgeStarAt_spatialHodgeStarAt e hpq' (isSpatialForm_spatialBasisWedge e c),
    smul_smul, ← pow_add]
  congr 1
  rw [mul_add, mul_one, show n + (p * q' + p) = q' + p * q' + 2 * p by omega,
    pow_add (-1 : ℝ) (q' + p * q') (2 * p), pow_mul, neg_one_sq, one_pow, mul_one]

private lemma minkowski_double_cons_zero_basis {n k q : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (hk : k + q = n) (hpq : (k + 1) + q = n + 1) (hqp : q + (k + 1) = n + 1)
    (c : Fin k → Fin n) :
    minkowskiHodgeStarAt e hqp
        (minkowskiHodgeStarAt e hpq (basisCovectorWedge e (Fin.cons 0 (Fin.succ ∘ c)))) =
      ((-1 : ℝ) ^ (n + (k + 1) * q)) • basisCovectorWedge e (Fin.cons 0 (Fin.succ ∘ c)) := by
  rw [minkowski_cons_zero_basis_tvs e hk hpq c, minkowskiHodgeStarAt_smul,
    spatialHodgeStarAt_spatialBasisWedge, minkowskiHodgeStarAt_smul, minkowskiHodgeStarAt_sum]
  simp_rw [minkowskiHodgeStarAt_smul, minkowski_spatial_basis_tvs e (add_comm q k ▸ hk) hqp]
  ext v
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply, smul_eq_mul,
    basisCovectorWedge_cons_zero_apply, Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin k → Fin n)))
    (t := (Finset.univ : Finset (Fin (k + 1))))]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hss := DFunLike.congr_fun
    (spatialHodgeStarAt_spatialHodgeStarAt e hk (isSpatialForm_spatialBasisWedge e c))
    (i.removeNth v)
  rw [spatialHodgeStarAt_spatialBasisWedge, spatialHodgeStarAt_smul, spatialHodgeStarAt_sum] at hss
  simp_rw [spatialHodgeStarAt_smul, spatialHodgeStarAt_spatialBasisWedge] at hss
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply, smul_eq_mul]
    at hss
  have hfac (d : Fin q → Fin n) (c' : Fin k → Fin n) :
      (-1 : ℝ) ^ k * ((Nat.factorial q : ℝ)⁻¹ * (leviCivitaSign (Fin.append c d ∘ finCongr hk.symm)
        * ((Nat.factorial k : ℝ)⁻¹ * (leviCivitaSign (Fin.append d c' ∘
          finCongr (add_comm q k ▸ hk).symm) * ((-1 : ℝ) ^ (i : ℕ) * continuousDualBasis e 0 (v i)
            * spatialBasisWedge e c' (i.removeNth v)))))) =
      ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (i : ℕ) * continuousDualBasis e 0 (v i)) *
        ((Nat.factorial q : ℝ)⁻¹ * (leviCivitaSign (Fin.append c d ∘ finCongr hk.symm) *
          ((Nat.factorial k : ℝ)⁻¹ * (leviCivitaSign (Fin.append d c' ∘
            finCongr (add_comm q k ▸ hk).symm) * spatialBasisWedge e c' (i.removeNth v))))) := by
    ring
  simp_rw [hfac, ← Finset.mul_sum]
  rw [hss]
  have hsgn : (-1 : ℝ) ^ (n + (k + 1) * q) = (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k * q) := by
    rw [← pow_add, add_mul, one_mul, show n + (k * q + q) = k + k * q + 2 * q by omega,
      pow_add (-1 : ℝ) (k + k * q) (2 * q), pow_mul, neg_one_sq, one_pow, mul_one]
  rw [hsgn]; ring

/-- `\eqref{*gsquared}`: the Minkowski Hodge star involution on `V` of dimension `1 + n` with
signature `(+, -, ..., -)` satisfies `* * α = (-1)^{n + p (n + 1 - p)} • α` for all
`p + q = n + 1`. -/
theorem minkowskiHodgeStarAt_comp_self {n p q : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (hpq : p + q = n + 1) (hqp : q + p = n + 1 := add_comm p q ▸ hpq)
    (α : V [⋀^Fin p]→L[ℝ] ℝ) :
    minkowskiHodgeStarAt e hqp (minkowskiHodgeStarAt e hpq α) =
      ((-1 : ℝ) ^ (n + p * (n + 1 - p))) • α := by
  rw [show n + 1 - p = q by omega]
  have hbasis (a : Fin p → Fin (n + 1)) :
      minkowskiHodgeStarAt e hqp (minkowskiHodgeStarAt e hpq (basisCovectorWedge e a)) =
        ((-1 : ℝ) ^ (n + p * q)) • basisCovectorWedge e a := by
    by_cases hainj : Function.Injective a
    · by_cases hex0 : ∃ idx : Fin p, a idx = 0
      · obtain ⟨idx, hidx0⟩ := hex0
        obtain ⟨k, hk_p⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos idx).ne'; subst hk_p
        let τ : Equiv.Perm (Fin (k + 1)) := idx.cycleRange
        have hne : ∀ r : Fin k, a (τ.symm r.succ) ≠ 0 := fun r hr ↦ by
          have hr_eq : τ.symm r.succ = idx.succAbove r :=
            (Equiv.symm_apply_eq τ).mpr (Fin.cycleRange_succAbove idx r).symm
          rw [hr_eq] at hr; exact Fin.succAbove_ne idx r (hainj (hr.trans hidx0.symm))
        let c : Fin k → Fin n := fun r ↦ (a (τ.symm r.succ)).pred (hne r)
        have ha_eq : a = (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ c)) ∘ ⇑τ := by
          have hτ (x : Fin (k + 1)) :
              (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ c) : Fin (k + 1) → Fin (n + 1)) x =
                a (τ.symm x) := by
            refine Fin.cases ?_ (fun r ↦ ?_) x
            · rw [Fin.cons_zero, (Equiv.symm_apply_eq τ).mpr (Fin.cycleRange_self idx).symm, hidx0]
            · simp [c]
          ext j; rw [Function.comp_apply, hτ, τ.symm_apply_apply]
        rw [ha_eq, basisCovectorWedge_comp_perm, minkowskiHodgeStarAt_smul,
          minkowskiHodgeStarAt_smul, minkowski_double_cons_zero_basis e (by omega) hpq hqp c,
          smul_comm]
      · push Not at hex0
        let c : Fin p → Fin n := fun r ↦ (a r).pred (hex0 r)
        have hcinj : Function.Injective c :=
          fun r₁ r₂ h ↦ hainj (by simpa [c] using congrArg Fin.succ h)
        have hpn : p ≤ n := by simpa using Fintype.card_le_of_injective c hcinj
        obtain ⟨q', hq'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0); subst hq'
        have ha_eq : a = Fin.succ ∘ c := funext fun r ↦ by simp [c]
        rw [ha_eq, ← spatialBasisWedge_def,
          minkowski_double_spatial_basis e (by omega : p + q' = n) hpq hqp c]
    · rw [basisCovectorWedge_of_not_injective e hainj, minkowskiHodgeStarAt_zero,
        minkowskiHodgeStarAt_zero, smul_zero]
  conv_lhs => rw [eq_sum_basisCovectorWedge e α]
  rw [minkowskiHodgeStarAt_smul, minkowskiHodgeStarAt_sum, minkowskiHodgeStarAt_smul,
    minkowskiHodgeStarAt_sum]
  simp_rw [minkowskiHodgeStarAt_smul, hbasis]
  conv_rhs => rw [eq_sum_basisCovectorWedge e α, smul_comm, Finset.smul_sum]
  congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [smul_comm]

end MinkowskiInvolution

section MinkowskiFormulae

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Action of `minkowskiHodgeStarAt` on a spatial `p`-form `r̂` (`p + q' = n`,
`p + (q' + 1) = n + 1`): `* r̂ = e⁰ ∧ *̂ r̂`. -/
theorem minkowskiHodgeStarAt_spatial {n p q' : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (hpq' : p + q' = n) (hpq : p + (q' + 1) = n + 1 := by omega)
    {rHat : V [⋀^Fin p]→L[ℝ] ℝ} (hr : IsSpatialForm e rHat) :
    minkowskiHodgeStarAt e hpq rHat =
      ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0)
        (spatialHodgeStarAt e hpq' rHat) := by
  have hbasis (c : Fin p → Fin n) :
      minkowskiHodgeStarAt e hpq (spatialBasisWedge e c) =
        ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0)
          (spatialHodgeStarAt e hpq' (spatialBasisWedge e c)) := by
    rw [minkowski_spatial_basis_tvs e hpq' hpq c, spatialHodgeStarAt_spatialBasisWedge,
      ContinuousAlternatingMap.wedgeCovector_smul_right,
      ContinuousAlternatingMap.wedgeCovector_sum_right]
    congr 1; refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [ContinuousAlternatingMap.wedgeCovector_smul_right, wedgeCovector_zero_spatialBasisWedge]
  conv_lhs => rw [eq_sum_spatialBasisWedge e hr]
  rw [minkowskiHodgeStarAt_smul, minkowskiHodgeStarAt_sum]
  simp_rw [minkowskiHodgeStarAt_smul, hbasis]
  conv_rhs => rw [eq_sum_spatialBasisWedge e hr, spatialHodgeStarAt_smul,
    ContinuousAlternatingMap.wedgeCovector_smul_right, spatialHodgeStarAt_sum,
    ContinuousAlternatingMap.wedgeCovector_sum_right]
  congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [spatialHodgeStarAt_smul, ContinuousAlternatingMap.wedgeCovector_smul_right]

/-- Action of `minkowskiHodgeStarAt` on `e⁰ ∧ ŝ` (`k + q = n`, `(k + 1) + q = n + 1`):
`*(e⁰ ∧ ŝ) = *̂ η̂ ŝ`. -/
theorem minkowskiHodgeStarAt_wedge_zero {n k q : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (hk : k + q = n) (hpq : (k + 1) + q = n + 1 := by omega)
    {sHat : V [⋀^Fin k]→L[ℝ] ℝ} (hs : IsSpatialForm e sHat) :
    minkowskiHodgeStarAt e hpq
        (ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) sHat) =
      spatialHodgeStarAt e hk (spatialMainInvolution sHat) := by
  conv_lhs => rw [eq_sum_wedgeCovector_zero_spatial e hs]
  rw [minkowskiHodgeStarAt_smul, minkowskiHodgeStarAt_sum]
  simp_rw [minkowskiHodgeStarAt_smul, minkowski_cons_zero_basis_tvs e hk hpq]
  conv_rhs => rw [eq_sum_spatialBasisWedge e hs, spatialMainInvolution_def, spatialHodgeStarAt_smul,
    spatialHodgeStarAt_smul, spatialHodgeStarAt_sum, smul_smul, mul_comm]
  simp_rw [spatialHodgeStarAt_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_; simp only [smul_smul]; congr 1; ring

/-- `\eqref{starMinkowski1}` (`p = 0`): Minkowski Hodge star on a `0`-form `α` equals
`e⁰ ∧ *̂ α`, proved directly from the genuine `hodgeRaiseAt` definition. -/
theorem minkowskiHodgeStarAt_apply_decomp_zero {n : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (hpq : 0 + (n + 1) = n + 1 := zero_add (n + 1)) (α : V [⋀^Fin 0]→L[ℝ] ℝ) :
    minkowskiHodgeStarAt e hpq α =
      ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0)
        (spatialHodgeStarAt e (by omega : 0 + n = n) α) :=
  minkowskiHodgeStarAt_spatial e (by omega : 0 + n = n) hpq (isSpatialForm_zero_deg e α)

/-- `\eqref{starMinkowski1}` (`p = n + 1`, `q = 0`): Minkowski Hodge star on a top-degree form
`α = e⁰ ∧ ŝ + r̂` equals `*̂ η̂ ŝ`, proved directly from the genuine `hodgeRaiseAt` definition. -/
theorem minkowskiHodgeStarAt_apply_decomp_top {n k : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (hk : k + 0 = n) (hpq : (k + 1) + 0 = n + 1 := by omega)
    (α : V [⋀^Fin (k + 1)]→L[ℝ] ℝ) {sHat : V [⋀^Fin k]→L[ℝ] ℝ}
    {rHat : V [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hs : IsSpatialForm e sHat) (hr : IsSpatialForm e rHat)
    (hα : α = ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) sHat + rHat) :
    minkowskiHodgeStarAt e hpq α = spatialHodgeStarAt e hk (spatialMainInvolution sHat) := by
  have hr0 : rHat = 0 := by
    ext v; rw [eq_sum_spatialBasisWedge e hr]
    have hc0 : ∀ c : Fin (k + 1) → Fin n, spatialBasisWedge e c v = 0 := fun c ↦ by
      have hnot : ¬ Function.Injective c := by
        intro hinj; have hcard := Fintype.card_le_of_injective c hinj
        simp only [Fintype.card_fin] at hcard; omega
      rw [spatialBasisWedge_of_not_injective e hnot]; rfl
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply,
      smul_eq_mul, hc0, Finset.sum_const_zero, mul_zero]; rfl
  rw [hα, hr0, add_zero]
  exact minkowskiHodgeStarAt_wedge_zero e hk hpq hs

/-- `\eqref{starMinkowski1}` (`0 < p < n + 1`): Minkowski Hodge star on `α = e⁰ ∧ ŝ + r̂`
equals `e⁰ ∧ *̂ r̂ + *̂ η̂ ŝ`, proved directly from the genuine `hodgeRaiseAt` definition. -/
theorem minkowskiHodgeStarAt_apply_decomp {n k q' : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (hk : (k + 1) + q' = n) (hkq' : k + (q' + 1) = n := by omega)
    (hpq : (k + 1) + (q' + 1) = n + 1 := by omega)
    (α : V [⋀^Fin (k + 1)]→L[ℝ] ℝ) {sHat : V [⋀^Fin k]→L[ℝ] ℝ}
    {rHat : V [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hs : IsSpatialForm e sHat) (hr : IsSpatialForm e rHat)
    (hα : α = ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) sHat + rHat) :
    minkowskiHodgeStarAt e hpq α =
      ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0)
        (spatialHodgeStarAt e hk rHat) +
      spatialHodgeStarAt e hkq' (spatialMainInvolution sHat) := by
  rw [hα, minkowskiHodgeStarAt_add, minkowskiHodgeStarAt_wedge_zero e hkq' hpq hs,
    minkowskiHodgeStarAt_spatial e hk hpq hr]
  exact add_comm _ _

end MinkowskiFormulae

end Papers.arxiv_2206_09788
