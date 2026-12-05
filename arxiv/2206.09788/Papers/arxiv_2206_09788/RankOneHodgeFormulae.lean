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

public import Papers.arxiv_2206_09788.FourHodgeFormulae

/-!
# Explicit Formulae for Rank-`1` Galilean and Carrollian Hodge Star Operators

This module formalizes Section 3.1 (Equations `\eqref{*Galkabp<n}`–`\eqref{*Cartildekabp=1}`,
`\eqref{*Galkabp=n+1_2}`, `\eqref{*Cartildekabp=0_2}`) and Appendix A.2 of Fecko (2024) for the
rank-`1` operators `*_G` built from `k = ξ ⊗ ξ` and `*_C` built from `k̃ = ξ̃ ⊗ ξ̃`:

1. **Galilean rank-`1` Hodge star (`k = ξ ⊗ ξ`)**:
   - `GalileanManifold.hodgeStarKParam_lt_n`, `GalileanManifold.hodgeStarK_lt_n`
     (`\eqref{*Galkabp<n}`): vanish identically for `p < n`.
   - `GalileanManifold.hodgeStarKParam_eq_n`, `GalileanManifold.hodgeStarK_eq_n`
     (`\eqref{*e^1e^n1}`, `\eqref{*e^1e^n3}`, `\eqref{*Galkabp=n}`): for `p = n`, annihilates
     `e⁰ ∧ ŝ` and maps `e⁰ ∧ ŝ + c • ω̂` to `c • e⁰`, coinciding with `G.hodgeStarH`.
   - `GalileanManifold.hodgeStarKParam_top`, `GalileanManifold.hodgeStar_volumeForm`,
     `GalileanManifold.hodgeStar_volumeForm_ne_zero` (`\eqref{*e^0e^1e^nGal}`,
     `\eqref{*Galkabp=n+1}`, `\eqref{*Galkabp=n+1_2}`): for `p = n + 1`, sends `α` to
     `α(e₀, …, eₙ)` (`*(e⁰ ∧ ω̂) = 1 ≠ 0`).
2. **Carrollian rank-`1` Hodge star (`k̃ = ξ̃ ⊗ ξ̃`)**:
   - `CarrollianManifold.hodgeStarKParam_gt_one`, `CarrollianManifold.hodgeStarK_gt_one`
     (`\eqref{*Cartildekabp=2dots}`): vanish identically for `p > 1`.
   - `CarrollianManifold.hodgeStarKParam_zero`, `CarrollianManifold.hodgeStarK_zero`,
     `CarrollianManifold.hodgeStar_zero`, `CarrollianManifold.hodgeStar_one`,
     `CarrollianManifold.hodgeStar_one_of_adapted`, `CarrollianManifold.hodgeStar_zero_ne_zero`
     (`\eqref{*e^0e^1e^nCar}`, `\eqref{*Cartildekabp=0}`, `\eqref{*Cartildekabp=0_2}`): for
     `p = 0`, sends `f` to `f • ω` (`*(1) = e⁰ ∧ ω̂ = ω ≠ 0`).
   - `CarrollianManifold.hodgeStarKParam_one`, `CarrollianManifold.hodgeStarK_one`
     (`\eqref{*e^01}`, `\eqref{*e^02}`, `\eqref{*Cartildekabp=1}`): for `p = 1`, annihilates
     spatial `1`-forms `e^i` and maps `f e⁰ + r̂` to `f • ω̂`, coinciding with `C.hodgeStarH`.
-/

public section

noncomputable section

open scoped ContDiff Manifold Topology
open Module TauCeti

namespace Papers.arxiv_2206_09788

section RankOneFormulae

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]

private lemma frameDualTopForm_apply_perm {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    [T2Space V] [FiniteDimensional ℝ V] {d : ℕ}
    (e : Basis (Fin d) ℝ V) (τ : Equiv.Perm (Fin d)) :
    frameDualTopForm e (continuousDualBasis e ∘ ⇑τ) = (Equiv.Perm.sign τ : ℝ) := by
  change (frameDualTopForm e).toAlternatingMap (continuousDualBasis e ∘ ⇑τ) = _
  rw [(frameDualTopForm e).toAlternatingMap.map_perm, Units.smul_def, zsmul_eq_mul]
  change (Equiv.Perm.sign τ : ℝ) * frameDualTopForm e (continuousDualBasis e) = _
  rw [frameDualTopForm_apply_self, mul_one]

private lemma frameVolumeForm_cons_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    [T2Space V] [FiniteDimensional ℝ V] {n : ℕ}
    (e : Basis (Fin (n + 1)) ℝ V) (v : Fin n → V) :
    frameVolumeForm e (Fin.cons (e 0) v) = spatialBasisWedge e id v := by
  rw [frameVolumeForm_apply, spatialBasisWedge_def, basisCovectorWedge_apply,
    Matrix.det_succ_column_zero, Finset.sum_eq_single 0]
  · simp only [Fin.val_zero, pow_zero, one_mul, Basis.toMatrix_apply, Fin.cons_zero,
      Basis.repr_self, Finsupp.single_eq_same, continuousDualBasis_apply]
    congr 1
  · intro i _ hi0
    simp [Basis.toMatrix_apply, Basis.repr_self, hi0.symm]
  · intro h0; exact absurd (Finset.mem_univ 0) h0

private lemma alternating_eq_zero_of_two_smul {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] {d : ℕ} (Ω : W [⋀^Fin d]→L[ℝ] ℝ) {f : Fin d → W} {i j : Fin d}
    (hij : i ≠ j) {w : W} {a b : ℝ} (hi : f i = a • w) (hj : f j = b • w) : Ω f = 0 := by
  let g := Function.update (Function.update f i w) j w
  have hg0 : g i = w := by simp [g, hij]
  have hg1 : g j = w := by simp [g]
  have hupd : f = Function.update (Function.update g i (a • g i)) j (b • g j) := by
    rw [hg0, hg1]; dsimp only [g]
    rw [Function.update_comm hij, Function.update_idem, Function.update_comm hij.symm,
      Function.update_idem,
      Function.update_eq_self_iff.mpr (by rw [Function.update_of_ne hij.symm]; exact hj.symm),
      Function.update_eq_self_iff.mpr hi.symm]
  change Ω.toAlternatingMap f = 0
  rw [hupd, AlternatingMap.map_update_smul, ← Function.update_of_ne hij.symm (a • g i) g,
    Function.update_eq_self, AlternatingMap.map_update_smul, Function.update_eq_self,
    Ω.toAlternatingMap.map_eq_zero_of_eq g (hg0.trans hg1.symm) hij, smul_zero, smul_zero]

private lemma sharpCovector_kTildeField_eq {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (C : CarrollianManifold I M o)
    (lam : ℝ) (x : M) (e : Basis (Fin (n + 1)) ℝ (TangentSpace I x))
    (θ : TangentSpace I x →L[ℝ] ℝ) :
    sharpCovector (C.kTildeField lam x) θ = (lam * θ (C.xiTilde x)) • C.xiTilde x := by
  rw [sharpCovector_eq_of_basis _ e]
  calc
    ∑ i, C.kTildeField lam x θ (continuousDualBasis e i) • e i
      = (lam * θ (C.xiTilde x)) • ∑ i, (continuousDualBasis e i) (C.xiTilde x) • e i := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [C.kTildeField_apply, ← mul_assoc, smul_smul]
    _ = (lam * θ (C.xiTilde x)) • C.xiTilde x := by
          congr 1
          conv_rhs => rw [← e.sum_repr (C.xiTilde x)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [continuousDualBasis_apply]

private lemma sharpCovector_kTildeField {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (C : CarrollianManifold I M o)
    (lam : ℝ) {x : M} {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x e)
    (θ : TangentSpace I x →L[ℝ] ℝ) :
    sharpCovector (C.kTildeField lam x) θ = (lam * θ (C.xiTilde x)) • e 0 := by
  rw [sharpCovector_kTildeField_eq C lam x e, he.2.1]

/-- `\eqref{*Galkabp<n}`: for `p < n`, the `k`-based Galilean Hodge star `G.hodgeStarKParam lam`
vanishes identically. -/
theorem GalileanManifold.hodgeStarKParam_lt_n {n p q : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (G : GalileanManifold I M o)
    (lam : ℝ) (hpq : p + q = n + 1) (hp : p < n)
    (α : SmoothForm I M ℝ p) :
    G.hodgeStarKParam lam hpq α = 0 := by
  ext x v
  obtain ⟨e, _⟩ := G.exists_adaptedBasis x
  rw [G.hodgeStarKParam_apply_at, hodgeLowerAt_eq_of_basis _ _ _ _ e]
  refine (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ ↦ ?_)).trans rfl
  have hq2 : 2 ≤ q := by omega
  let idx0 : Fin (n + 1) := finCongr hpq (finSumFinEquiv (Sum.inr ⟨0, by omega⟩))
  let idx1 : Fin (n + 1) := finCongr hpq (finSumFinEquiv (Sum.inr ⟨1, by omega⟩))
  have hne : idx0 ≠ idx1 := fun h ↦ by
    have h' := congrArg Fin.val h; simp [idx0, idx1] at h'
  have hidx0 : finCongr hpq.symm idx0 = finSumFinEquiv (Sum.inr ⟨0, by omega⟩) := by
    ext; simp [idx0]
  have hidx1 : finCongr hpq.symm idx1 = finSumFinEquiv (Sum.inr ⟨1, by omega⟩) := by
    ext; simp [idx1]
  let f := Fin.append (continuousDualBasis e ∘ a) (G.kField lam x ∘ v) ∘ finCongr hpq.symm
  have hf0 : f idx0 = (lam * G.xi.1 x ![v ⟨0, by omega⟩]) • covectorOfOneForm (G.xi.1 x) := by
    dsimp only [f]; rw [Function.comp_apply, hidx0, finSumFinEquiv_apply_right, Fin.append_right]
    ext w; simp [mul_assoc]
  have hf1 : f idx1 = (lam * G.xi.1 x ![v ⟨1, by omega⟩]) • covectorOfOneForm (G.xi.1 x) := by
    dsimp only [f]; rw [Function.comp_apply, hidx1, finSumFinEquiv_apply_right, Fin.append_right]
    ext w; simp [mul_assoc]
  exact mul_eq_zero_of_right _ (alternating_eq_zero_of_two_smul (G.dualTopFormAt x) hne hf0 hf1)

/-- `\eqref{*Galkabp<n}`: for `p < n`, the canonical `k`-based Galilean Hodge star `G.hodgeStarK`
vanishes identically. -/
theorem GalileanManifold.hodgeStarK_lt_n {n p q : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (G : GalileanManifold I M o)
    (hpq : p + q = n + 1) (hp : p < n) (α : SmoothForm I M ℝ p) :
    G.hodgeStarK hpq α = 0 := by
  ext x v
  rw [G.hodgeStarK_apply_at, G.hodgeStarKParam_lt_n ((-1 : ℝ) ^ n) hpq hp α]

/-- `\eqref{*e^1e^n1}`, `\eqref{*e^1e^n3}`, `\eqref{*Galkabp=n}`: for `p = n` (`q = 1`),
`G.hodgeStarKParam lam` annihilates `e⁰ ∧ ŝ` and maps `e⁰ ∧ ŝ + c • ω̂` to
`((-1)^n * lam * c) • e⁰` (so `G.hodgeStarK` maps it to `c • e⁰`). -/
theorem GalileanManifold.hodgeStarKParam_eq_n {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (G : GalileanManifold I M o)
    (lam : ℝ) (hpq : n + 1 = n + 1 := rfl)
    (α : SmoothForm I M ℝ n) (x : M)
    {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsGalileanAdaptedBasisAt G.xi G.h o x e) :
    (G.hodgeStarKParam lam hpq α).1 x =
      (((-1 : ℝ) ^ n * lam) * α.1 x (e ∘ Fin.succ)) •
        oneFormOfCovector (continuousDualBasis e 0) := by
  ext v
  rw [G.hodgeStarKParam_apply_at, hodgeLowerAt_eq_of_basis _ _ _ _ e,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, oneFormOfCovector_apply]
  have hxi_e0 : covectorOfOneForm (G.xi.1 x) = continuousDualBasis e 0 := by
    ext w
    rw [← e.sum_repr w, map_sum, Finset.sum_eq_single 0]
    · simp [he.2.1 0]
    · intro i _ hi0; simp [he.2.1 i, hi0]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  let S : Finset (Fin n → Fin (n + 1)) :=
    Finset.univ.image (fun σ : Equiv.Perm (Fin n) ↦ Fin.succ ∘ ⇑σ)
  have hsub :
      (∑ a : Fin n → Fin (n + 1),
        α.1 x (e ∘ a) * (G.dualTopFormAt x)
          (Fin.append (continuousDualBasis e ∘ a) (G.kField lam x ∘ v) ∘ finCongr hpq.symm)) =
      ∑ a ∈ S,
        α.1 x (e ∘ a) * (G.dualTopFormAt x)
          (Fin.append (continuousDualBasis e ∘ a) (G.kField lam x ∘ v) ∘ finCongr hpq.symm) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun a _ haS ↦ ?_
    by_cases hainj : Function.Injective a
    · obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin n, a r₀ = 0 := by
        by_contra! hne0; apply haS; rw [Finset.mem_image]
        let f : Fin n → Fin n := fun r ↦ (a r).pred (hne0 r)
        have hfinj : Function.Injective f := fun r₁ r₂ h ↦ hainj (by
          have h' := congrArg Fin.succ h; simpa [f] using h')
        exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩),
          Finset.mem_univ _, funext fun r ↦ by simp [f]⟩
      let idx0 : Fin (n + 1) := finCongr hpq (finSumFinEquiv (Sum.inl r₀))
      let idx1 : Fin (n + 1) := finCongr hpq (finSumFinEquiv (Sum.inr 0))
      have hne : idx0 ≠ idx1 := fun h ↦ by
        have h' := congrArg (finSumFinEquiv.symm ∘ finCongr hpq.symm) h
        simp [idx0, idx1] at h'
      let f := Fin.append (continuousDualBasis e ∘ a) (G.kField lam x ∘ v) ∘ finCongr hpq.symm
      have hf0 : f idx0 = (1 : ℝ) • continuousDualBasis e 0 := by
        simp [f, idx0, Fin.append_left, hr₀]
      have hf1 : f idx1 = (lam * G.xi.1 x ![v 0]) • continuousDualBasis e 0 := by
        ext w; simp [f, idx1, Fin.append_right, ← covectorOfOneForm_apply, hxi_e0, mul_assoc]
      rw [alternating_eq_zero_of_two_smul (G.dualTopFormAt x) hne hf0 hf1, mul_zero]
    · obtain ⟨r₁, r₂, heq, hne⟩ := Function.not_injective_iff.mp hainj
      let idx1 : Fin (n + 1) := finCongr hpq (finSumFinEquiv (Sum.inl r₁))
      let idx2 : Fin (n + 1) := finCongr hpq (finSumFinEquiv (Sum.inl r₂))
      have hidxne : idx1 ≠ idx2 := fun h ↦ hne (by
        have h' := congrArg (finSumFinEquiv.symm ∘ finCongr hpq.symm) h
        simpa [idx1, idx2] using h')
      have hvan : (G.dualTopFormAt x)
          (Fin.append (continuousDualBasis e ∘ a) (G.kField lam x ∘ v) ∘
            finCongr hpq.symm) = 0 :=
        (G.dualTopFormAt x).toAlternatingMap.map_eq_zero_of_eq _
          (by simp [idx1, idx2, Fin.append_left, heq]) hidxne
      rw [hvan, mul_zero]
  rw [hsub, Finset.sum_image]
  · have hterm (σ : Equiv.Perm (Fin n)) :
        α.1 x (e ∘ (Fin.succ ∘ ⇑σ)) * (G.dualTopFormAt x)
          (Fin.append (continuousDualBasis e ∘ (Fin.succ ∘ ⇑σ))
            (G.kField lam x ∘ v) ∘ finCongr hpq.symm) =
        ((-1 : ℝ) ^ n * lam) * α.1 x (e ∘ Fin.succ) * continuousDualBasis e 0 (v 0) := by
      have hα_perm : α.1 x (e ∘ (Fin.succ ∘ ⇑σ)) =
          (Equiv.Perm.sign σ : ℝ) * α.1 x (e ∘ Fin.succ) := by
        change (α.1 x).toAlternatingMap ((e ∘ Fin.succ) ∘ σ) =
          (Equiv.Perm.sign σ : ℝ) * α.1 x (e ∘ Fin.succ)
        rw [(α.1 x).toAlternatingMap.map_perm, Units.smul_def, zsmul_eq_mul]; rfl
      let e₀ : Fin (n + 1) ≃ Fin n ⊕ Fin 1 :=
        (finCongr hpq.symm).trans (finSumFinEquiv (m := n) (n := 1)).symm
      let τ : Equiv.Perm (Fin (n + 1)) :=
        (e₀.symm.permCongr (σ.sumCongr (Equiv.refl (Fin 1)))).trans
          (Fin.cycleRange (Fin.last n))
      have hsign_τ : (Equiv.Perm.sign τ : ℝ) = (Equiv.Perm.sign σ : ℝ) * (-1 : ℝ) ^ n := by
        dsimp only [τ]
        rw [Equiv.Perm.sign_trans, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr,
          Equiv.Perm.sign_refl, mul_one, Fin.sign_cycleRange]
        simp [mul_comm]
      let idxLast : Fin (n + 1) := finCongr hpq (finSumFinEquiv (Sum.inr 0))
      have hfc : ∀ x : Fin (n + 1), (finCongr hpq.symm).symm x = x := fun _ ↦ Fin.ext rfl
      let f := Fin.append (continuousDualBasis e ∘ (Fin.succ ∘ ⇑σ))
        (G.kField lam x ∘ v) ∘ finCongr hpq.symm
      have hf_last :
          f idxLast = (lam * continuousDualBasis e 0 (v 0)) • continuousDualBasis e 0 := by
        ext w; simp [f, idxLast, Fin.append_right, ← covectorOfOneForm_apply, hxi_e0, mul_assoc]
      have hf_eq : Function.update f idxLast (continuousDualBasis e 0) =
          continuousDualBasis e ∘ ⇑τ := by
        ext k
        obtain ⟨u, hu⟩ := (finSumFinEquiv (m := n) (n := 1)).surjective (finCongr hpq.symm k)
        have hk : finCongr hpq.symm k = finSumFinEquiv u := hu.symm
        have he₀ : e₀ k = u := by simp only [e₀, Equiv.trans_apply, hk, Equiv.symm_apply_apply]
        rcases u with r | s
        · have hne : k ≠ idxLast := fun h ↦ by
            have h' := congrArg e₀ h; rw [he₀] at h'; simp [e₀, idxLast] at h'
          rw [Function.update_of_ne hne]
          simp only [f, τ, Function.comp_apply, hk, Equiv.trans_apply, Equiv.permCongr_apply,
            he₀, Equiv.sumCongr_apply, Sum.map_inl, e₀, Equiv.symm_trans_apply, Equiv.symm_symm,
            Fin.append_left, finSumFinEquiv_apply_left, hfc]
          congr 1
          have hcast : (Fin.castAdd 1 (σ r) : Fin (n + 1)) = (Fin.last n).succAbove (σ r) :=
            (Fin.succAbove_last_apply (σ r)).symm
          rw [hcast, Fin.cycleRange_succAbove]
        · fin_cases s
          have hkeq : k = idxLast := by apply e₀.injective; rw [he₀]; simp [e₀, idxLast]
          subst hkeq; rw [Function.update_self]
          simp only [τ, Function.comp_apply, Equiv.trans_apply, Equiv.permCongr_apply,
            he₀, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply, e₀, Equiv.symm_trans_apply,
            Equiv.symm_symm, finSumFinEquiv_apply_right, hfc]
          congr 2
          have hlast : Fin.natAdd n ⟨0, by omega⟩ = Fin.last n := Fin.ext rfl
          rw [hlast]; exact (Fin.cycleRange_self (Fin.last n)).symm
      have hΩ_val : (G.dualTopFormAt x) f =
          (lam * continuousDualBasis e 0 (v 0)) * ((Equiv.Perm.sign σ : ℝ) * (-1 : ℝ) ^ n) := by
        have h1 : f = Function.update (Function.update f idxLast (continuousDualBasis e 0)) idxLast
            ((lam * continuousDualBasis e 0 (v 0)) •
              Function.update f idxLast (continuousDualBasis e 0) idxLast) := by
          rw [Function.update_self, Function.update_idem,
            Function.update_eq_self_iff.mpr hf_last.symm]
        change (G.dualTopFormAt x).toAlternatingMap f = _
        rw [h1, AlternatingMap.map_update_smul, Function.update_eq_self, hf_eq]
        change (lam * continuousDualBasis e 0 (v 0)) *
          (G.dualTopFormAt x) (continuousDualBasis e ∘ ⇑τ) = _
        rw [G.dualTopFormAt_eq_of_adapted he, frameDualTopForm_apply_perm, hsign_τ]
      rw [hα_perm, hΩ_val]
      have hsq : (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign σ : ℝ) = 1 := by
        rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
      linear_combination (lam * continuousDualBasis e 0 (v 0) * (-1 : ℝ) ^ n *
        α.1 x (e ∘ Fin.succ)) * hsq
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (by positivity : (Nat.factorial n : ℝ) ≠ 0), one_mul]
  · intro σ₁ _ σ₂ _ h; exact Equiv.ext fun r ↦ Fin.succ_injective n (congrFun h r)

/-- `\eqref{*e^1e^n3}`, `\eqref{*Galkabp=n}`: for `p = n`, `G.hodgeStarK` maps `α` to
`(α.1 x (e ∘ Fin.succ)) • e⁰`, coinciding with `G.hodgeStarH` at `p = n`. -/
theorem GalileanManifold.hodgeStarK_eq_n {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (G : GalileanManifold I M o)
    (hpq : n + 1 = n + 1 := rfl)
    (α : SmoothForm I M ℝ n) (x : M)
    {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsGalileanAdaptedBasisAt G.xi G.h o x e) :
    (G.hodgeStarK hpq α).1 x =
      (α.1 x (e ∘ Fin.succ)) • oneFormOfCovector (continuousDualBasis e 0) := by
  rw [G.hodgeStarK_apply_at, G.hodgeStarKParam_eq_n ((-1 : ℝ) ^ n) hpq α x he]
  have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [hsq, one_mul]

/-- `\eqref{*e^0e^1e^nGal}`, `\eqref{*Galkabp=n+1}`, `\eqref{*Galkabp=n+1_2}`: for `p = n + 1`
(`q = 0`), `G.hodgeStarKParam lam` sends `α` to `α.1 x e` (independent of `lam`), so
`*(e⁰ ∧ ω̂) = 1`. -/
theorem GalileanManifold.hodgeStarKParam_top {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (G : GalileanManifold I M o)
    (lam : ℝ) (hpq : (n + 1) + 0 = n + 1 := add_zero (n + 1))
    (α : SmoothForm I M ℝ (n + 1)) (x : M)
    {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsGalileanAdaptedBasisAt G.xi G.h o x e) :
    (G.hodgeStarKParam lam hpq α).1 x =
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (α.1 x e) := by
  ext v
  rw [G.hodgeStarKParam_apply_at, hodgeLowerAt_eq_of_basis _ _ _ _ e,
    ContinuousAlternatingMap.constOfIsEmpty_apply]
  let S : Finset (Fin (n + 1) → Fin (n + 1)) :=
    Finset.univ.image (fun σ : Equiv.Perm (Fin (n + 1)) ↦ ⇑σ)
  have hsub :
      (∑ a : Fin (n + 1) → Fin (n + 1), α.1 x (e ∘ a) * (G.dualTopFormAt x)
        (Fin.append (continuousDualBasis e ∘ a) (G.kField lam x ∘ v) ∘ finCongr hpq.symm)) =
      ∑ a ∈ S, α.1 x (e ∘ a) * (G.dualTopFormAt x)
        (Fin.append (continuousDualBasis e ∘ a) (G.kField lam x ∘ v) ∘ finCongr hpq.symm) := by
    symm; refine Finset.sum_subset (Finset.subset_univ S) fun a _ haS ↦ ?_
    have hnotinj : ¬ Function.Injective a := fun hinj ↦ haS (Finset.mem_image.mpr
      ⟨Equiv.ofBijective a ((Fintype.bijective_iff_injective_and_card a).mpr ⟨hinj, rfl⟩),
        Finset.mem_univ _, rfl⟩)
    obtain ⟨r₁, r₂, heq, hne⟩ := Function.not_injective_iff.mp hnotinj
    let idx1 : Fin (n + 1) := finCongr hpq (finSumFinEquiv (Sum.inl r₁))
    let idx2 : Fin (n + 1) := finCongr hpq (finSumFinEquiv (Sum.inl r₂))
    have hidxne : idx1 ≠ idx2 := fun h ↦ hne (by
      simpa [idx1, idx2] using congrArg (finSumFinEquiv.symm ∘ finCongr hpq.symm) h)
    have harg : (Fin.append (continuousDualBasis e ∘ a) (G.kField lam x ∘ v) ∘
        finCongr hpq.symm) idx1 =
        (Fin.append (continuousDualBasis e ∘ a) (G.kField lam x ∘ v) ∘
          finCongr hpq.symm) idx2 := by
      have hc1 : finCongr hpq.symm idx1 = Fin.castAdd 0 r₁ := by ext; simp [idx1]
      have hc2 : finCongr hpq.symm idx2 = Fin.castAdd 0 r₂ := by ext; simp [idx2]
      simp only [Function.comp_apply, hc1, hc2, Fin.append_left, heq]
    rw [(G.dualTopFormAt x).map_eq_zero_of_eq _ harg hidxne, mul_zero]
  rw [hsub, Finset.sum_image]
  · have hterm (σ : Equiv.Perm (Fin (n + 1))) :
        α.1 x (e ∘ ⇑σ) * (G.dualTopFormAt x)
          (Fin.append (continuousDualBasis e ∘ ⇑σ) (G.kField lam x ∘ v) ∘ finCongr hpq.symm) =
        α.1 x e := by
      have h_eq : (Fin.append (continuousDualBasis e ∘ ⇑σ) (G.kField lam x ∘ v) ∘
          finCongr hpq.symm) = continuousDualBasis e ∘ ⇑σ := by
        funext i; have hcast : finCongr hpq.symm i = Fin.castAdd 0 i := by ext; simp
        simp only [Function.comp_apply, hcast, Fin.append_left]
      have hα_perm : α.1 x (e ∘ ⇑σ) = (Equiv.Perm.sign σ : ℝ) * α.1 x e := by
        change (α.1 x).toAlternatingMap (e ∘ σ) = (Equiv.Perm.sign σ : ℝ) * α.1 x e
        rw [(α.1 x).toAlternatingMap.map_perm, Units.smul_def, zsmul_eq_mul]; rfl
      rw [h_eq, G.dualTopFormAt_eq_of_adapted he, frameDualTopForm_apply_perm, hα_perm]
      have hsq : (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign σ : ℝ) = 1 := by
        rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
      linear_combination α.1 x e * hsq
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1)))]
  · intro σ₁ _ σ₂ _ h; exact Equiv.coe_inj.mp h

/-- `\eqref{*Galkabp=n+1_2}`: canonical Galilean Hodge star at `p = n + 1` maps `e⁰ ∧ ω̂ = ω` to
`1`. -/
theorem GalileanManifold.hodgeStar_volumeForm {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (G : GalileanManifold I M o)
    (hpq : (n + 1) + 0 = n + 1 := add_zero (n + 1)) (x : M) :
    (G.hodgeStar hpq G.volumeForm).1 x =
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) 1 := by
  obtain ⟨e, he⟩ := G.exists_adaptedBasis x
  rw [G.hodgeStar_eq_hodgeStarK hpq rfl, G.hodgeStarK_apply_at,
    G.hodgeStarKParam_top ((-1 : ℝ) ^ n) hpq G.volumeForm x he,
    G.coe_volumeForm, G.volumeFormAt_eq_of_adapted he, frameVolumeForm_apply_self]

/-- Pointwise non-vanishing of `*_G(ω) = 1` at `p = n + 1` (`\eqref{*Galkabp=n+1_2}`). -/
theorem GalileanManifold.hodgeStar_volumeForm_apply_ne_zero {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (G : GalileanManifold I M o)
    (hpq : (n + 1) + 0 = n + 1 := add_zero (n + 1)) (x : M) :
    (G.hodgeStar hpq G.volumeForm).1 x ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : TangentSpace I x [⋀^Fin 0]→L[ℝ] ℝ ↦ f Fin.elim0) h
  rw [G.hodgeStar_volumeForm hpq x, ContinuousAlternatingMap.constOfIsEmpty_apply] at h1
  exact one_ne_zero h1

/-- Non-vanishing of the canonical Galilean Hodge star on `ω` at `p = n + 1`
(`\eqref{*Galkabp=n+1_2}`). -/
theorem GalileanManifold.hodgeStar_volumeForm_ne_zero [Nonempty M] {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (G : GalileanManifold I M o)
    (hpq : (n + 1) + 0 = n + 1 := add_zero (n + 1)) :
    G.hodgeStar hpq G.volumeForm ≠ 0 := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty M›
  exact G.hodgeStar_volumeForm_apply_ne_zero hpq x
    (congrArg (fun β : SmoothForm I M ℝ 0 ↦ β.1 x) h)

/-- `\eqref{*Cartildekabp=2dots}`: for `p > 1`, the `k̃`-based Carrollian Hodge star
`C.hodgeStarKParam lam` vanishes identically. -/
theorem CarrollianManifold.hodgeStarKParam_gt_one {n p q : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (C : CarrollianManifold I M o)
    (lam : ℝ) (hpq : p + q = n + 1) (hp : 1 < p)
    (α : SmoothForm I M ℝ p) :
    C.hodgeStarKParam lam hpq α = 0 := by
  ext x v
  obtain ⟨e, _⟩ := C.exists_adaptedBasis x
  rw [C.hodgeStarKParam_apply_at, hodgeRaiseAt_eq_of_basis _ _ _ _ e]
  refine (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ ↦ ?_)).trans rfl
  let idx0 : Fin (n + 1) := finCongr hpq (finSumFinEquiv (Sum.inl ⟨0, by omega⟩))
  let idx1 : Fin (n + 1) := finCongr hpq (finSumFinEquiv (Sum.inl ⟨1, by omega⟩))
  have hne : idx0 ≠ idx1 := fun h ↦ by
    have h' := congrArg Fin.val h; simp [idx0, idx1] at h'
  have hidx0 : finCongr hpq.symm idx0 = finSumFinEquiv (Sum.inl ⟨0, by omega⟩) :=
    Equiv.symm_apply_apply (finCongr hpq) _
  have hidx1 : finCongr hpq.symm idx1 = finSumFinEquiv (Sum.inl ⟨1, hp⟩) :=
    Equiv.symm_apply_apply (finCongr hpq) _
  let f := Fin.append (sharpCovector (C.kTildeField lam x) ∘
    continuousDualBasis e ∘ a) v ∘ finCongr hpq.symm
  have hf0 : f idx0 = (lam * continuousDualBasis e (a ⟨0, by omega⟩) (C.xiTilde x)) •
      C.xiTilde x := by
    simp only [f, Function.comp_apply, hidx0, finSumFinEquiv_apply_left, Fin.append_left,
      sharpCovector_kTildeField_eq C lam x e]
  have hf1 : f idx1 = (lam * continuousDualBasis e (a ⟨1, hp⟩) (C.xiTilde x)) •
      C.xiTilde x := by
    simp only [f, Function.comp_apply, hidx1, finSumFinEquiv_apply_left, Fin.append_left,
      sharpCovector_kTildeField_eq C lam x e]
  exact mul_eq_zero_of_right _ (alternating_eq_zero_of_two_smul (C.volumeFormAt x) hne hf0 hf1)

/-- `\eqref{*Cartildekabp=2dots}`: for `p > 1`, the canonical `k̃`-based Carrollian Hodge star
`C.hodgeStarK` vanishes identically. -/
theorem CarrollianManifold.hodgeStarK_gt_one {n p q : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (C : CarrollianManifold I M o)
    (hpq : p + q = n + 1) (hp : 1 < p) (α : SmoothForm I M ℝ p) :
    C.hodgeStarK hpq α = 0 := by
  ext x v
  rw [C.hodgeStarK_apply_at, C.hodgeStarKParam_gt_one 1 hpq hp α]

/-- `\eqref{*e^0e^1e^nCar}`, `\eqref{*Cartildekabp=0}`, `\eqref{*Cartildekabp=0_2}`: for `p = 0`
(`q = n + 1`), `C.hodgeStarKParam lam` sends `α` to `(α.1 x Fin.elim0) • ω` (independent of `lam`),
so `*(1) = e⁰ ∧ ω̂ = ω`. -/
theorem CarrollianManifold.hodgeStarKParam_zero {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (C : CarrollianManifold I M o)
    (lam : ℝ) (hpq : 0 + (n + 1) = n + 1 := zero_add (n + 1))
    (α : SmoothForm I M ℝ 0) (x : M) :
    (C.hodgeStarKParam lam hpq α).1 x = (α.1 x Fin.elim0) • C.volumeFormAt x := by
  obtain ⟨e, _⟩ := C.exists_adaptedBasis x
  rw [C.hodgeStarKParam_apply_at]
  ext v
  rw [hodgeRaiseAt_eq_of_basis _ _ _ _ e, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
    Finset.sum_eq_single Fin.elim0]
  · have h_arg : (e ∘ Fin.elim0) = Fin.elim0 := funext fun r ↦ r.elim0
    have h_vec : (Fin.append (sharpCovector (C.kTildeField lam x) ∘
        continuousDualBasis e ∘ Fin.elim0) v ∘ finCongr hpq.symm) = v := by
      funext i; have hcast : finCongr hpq.symm i = Fin.natAdd 0 i := Fin.ext (by simp)
      simp only [Function.comp_apply, hcast, Fin.append_right]
    rw [h_arg, h_vec, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  · intro a _ ha; exact absurd (Subsingleton.elim a Fin.elim0) ha
  · intro ha; exact absurd (Finset.mem_univ Fin.elim0) ha

/-- `\eqref{*e^0e^1e^nCar}`, `\eqref{*Cartildekabp=0}`, `\eqref{*Cartildekabp=0_2}`: for `p = 0`,
`C.hodgeStarK` sends `α` to `(α.1 x Fin.elim0) • C.volumeFormAt x`. -/
theorem CarrollianManifold.hodgeStarK_zero {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (C : CarrollianManifold I M o)
    (hpq : 0 + (n + 1) = n + 1 := zero_add (n + 1))
    (α : SmoothForm I M ℝ 0) (x : M) :
    (C.hodgeStarK hpq α).1 x = (α.1 x Fin.elim0) • C.volumeFormAt x := by
  rw [C.hodgeStarK_apply_at, C.hodgeStarKParam_zero 1 hpq α x]

/-- `\eqref{*Cartildekabp=0}`, `\eqref{*Cartildekabp=0_2}`: the canonical composite Carrollian
Hodge star at `p = 0` sends `α` to `(α.1 x Fin.elim0) • C.volumeFormAt x`. -/
theorem CarrollianManifold.hodgeStar_zero {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (C : CarrollianManifold I M o)
    (hpq : 0 + (n + 1) = n + 1 := zero_add (n + 1))
    (α : SmoothForm I M ℝ 0) (x : M) :
    (C.hodgeStar hpq α).1 x = (α.1 x Fin.elim0) • C.volumeFormAt x := by
  rw [C.hodgeStar_eq_hodgeStarK hpq rfl, C.hodgeStarK_zero hpq α x]

private lemma frameVolumeForm_eq_wedge_spatialVolumeForm {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ} (e : Basis (Fin (n + 1)) ℝ V) :
    frameVolumeForm e =
      ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) (spatialVolumeForm e) := by
  rw [spatialVolumeForm_def, wedgeCovector_zero_spatialBasisWedge]
  have hcons : (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ id) : Fin (n + 1) → Fin (n + 1)) =
      id := by ext i; obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i <;> rfl
  rw [hcons]; ext v; rw [frameVolumeForm_apply, basisCovectorWedge_apply]
  congr 1; ext r s; simp [Basis.toMatrix_apply]

/-- `\eqref{*e^0e^1e^nCar}`, `\eqref{*Cartildekabp=0}`, `\eqref{*Cartildekabp=0_2}`: the canonical
Carrollian Hodge star sends the unit `0`-form (`α_x() = 1`) to `C.volumeForm` (`* 1 = ω`). -/
theorem CarrollianManifold.hodgeStar_one {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (C : CarrollianManifold I M o)
    (hpq : 0 + (n + 1) = n + 1 := zero_add (n + 1))
    (α : SmoothForm I M ℝ 0) (hα : ∀ x : M, α.1 x Fin.elim0 = 1) :
    C.hodgeStar hpq α = C.volumeForm := by
  ext x v
  rw [C.hodgeStar_zero hpq α x, hα x, one_smul, C.coe_volumeForm]

/-- `\eqref{*e^0e^1e^nCar}`, `\eqref{*Cartildekabp=0}`, `\eqref{*Cartildekabp=0_2}`: at `x` with
adapted basis `e`, if `α_x() = 1`, then `(*_C α)_x = e⁰ ∧ ω̂`. -/
theorem CarrollianManifold.hodgeStar_one_of_adapted {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (C : CarrollianManifold I M o)
    (hpq : 0 + (n + 1) = n + 1 := zero_add (n + 1))
    (α : SmoothForm I M ℝ 0) (x : M)
    {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x e)
    (hα : α.1 x Fin.elim0 = 1) :
    (C.hodgeStar hpq α).1 x =
      ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) (spatialVolumeForm e) := by
  rw [C.hodgeStar_zero hpq α x, hα, one_smul, C.volumeFormAt_eq_of_adapted he,
    frameVolumeForm_eq_wedge_spatialVolumeForm e]

/-- Pointwise non-vanishing of `*_C α` at `p = 0` when `α_x() ≠ 0`
(`\eqref{*Cartildekabp=0_2}`). -/
theorem CarrollianManifold.hodgeStar_zero_apply_ne_zero {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (C : CarrollianManifold I M o)
    (hpq : 0 + (n + 1) = n + 1 := zero_add (n + 1))
    (α : SmoothForm I M ℝ 0) (x : M) (hα : α.1 x Fin.elim0 ≠ 0) :
    (C.hodgeStar hpq α).1 x ≠ 0 := by
  rw [C.hodgeStar_zero hpq α x, smul_ne_zero_iff]
  exact ⟨hα, C.volumeFormAt_ne_zero x⟩

/-- Global non-vanishing of `*_C α` at `p = 0` when `α_x() ≠ 0` at some point `x`
(`\eqref{*Cartildekabp=0_2}`). -/
theorem CarrollianManifold.hodgeStar_zero_ne_zero {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (C : CarrollianManifold I M o)
    (hpq : 0 + (n + 1) = n + 1 := zero_add (n + 1))
    (α : SmoothForm I M ℝ 0) (x : M) (hα : α.1 x Fin.elim0 ≠ 0) :
    C.hodgeStar hpq α ≠ 0 :=
  fun h ↦ C.hodgeStar_zero_apply_ne_zero hpq α x hα
    (congrArg (fun β : SmoothForm I M ℝ (n + 1) ↦ β.1 x) h)

/-- `\eqref{*e^01}`, `\eqref{*e^02}`, `\eqref{*Cartildekabp=1}`: for `p = 1` (`q = n`),
`C.hodgeStarKParam lam` annihilates spatial `1`-forms `e^i` and maps `f e⁰ + r̂` to
`(lam * f) • ω̂` (so `C.hodgeStarK` maps it to `f • ω̂`, coinciding with `C.hodgeStarH` at
`p = 1`). -/
theorem CarrollianManifold.hodgeStarKParam_one {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (C : CarrollianManifold I M o)
    (lam : ℝ) (hpq : 1 + n = n + 1 := add_comm 1 n)
    (α : SmoothForm I M ℝ 1) (x : M)
    {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x e) :
    (C.hodgeStarKParam lam hpq α).1 x = (lam * α.1 x ![e 0]) • spatialVolumeForm e := by
  ext v
  rw [C.hodgeStarKParam_apply_at, hodgeRaiseAt_eq_of_basis _ _ _ _ e,
    Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
    Finset.sum_eq_single (fun _ : Fin 1 ↦ (0 : Fin (n + 1)))]
  · have he0 : e ∘ (fun _ : Fin 1 ↦ (0 : Fin (n + 1))) = ![e 0] := by
      ext k; fin_cases k; rfl
    let idx0 : Fin (n + 1) := finCongr hpq (finSumFinEquiv (Sum.inl 0))
    have hidx0 : finCongr hpq.symm idx0 = finSumFinEquiv (Sum.inl 0) :=
      Equiv.symm_apply_apply (finCongr hpq) _
    let f := Fin.append (sharpCovector (C.kTildeField lam x) ∘
      continuousDualBasis e ∘ (fun _ : Fin 1 ↦ (0 : Fin (n + 1)))) v ∘ finCongr hpq.symm
    have hf0 : f idx0 = lam • e 0 := by
      simp only [f, Function.comp_apply, hidx0, finSumFinEquiv_apply_left, Fin.append_left,
        sharpCovector_kTildeField C lam he, ← he.2.1, continuousDualBasis_apply,
        Basis.repr_self, Finsupp.single_eq_same, mul_one]
    have hf_cons : Function.update f idx0 (e 0) =
        (Fin.cons (e 0) v : Fin (n + 1) → TangentSpace I x) := by
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · have h0eq : (0 : Fin (n + 1)) = idx0 := Fin.ext rfl
        rw [← h0eq, Function.update_self, Fin.cons_zero]
      · have hjne : j.succ ≠ idx0 := fun h ↦ by
          have h' := congrArg Fin.val h; simp [idx0] at h'
        rw [Function.update_of_ne hjne, Fin.cons_succ]
        have hcast : finCongr hpq.symm j.succ = finSumFinEquiv (Sum.inr j) := by
          apply Fin.ext
          simp only [finCongr_apply, Fin.val_cast, Fin.val_succ, finSumFinEquiv_apply_right,
            Fin.val_natAdd]; omega
        simp only [f, Function.comp_apply, hcast, finSumFinEquiv_apply_right, Fin.append_right]
    have hΩ_val : (C.volumeFormAt x) f = lam * spatialVolumeForm e v := by
      let cvec : Fin (n + 1) → TangentSpace I x := Fin.cons (e 0) v
      have h1 : f = Function.update cvec idx0 (lam • cvec idx0) := by
        dsimp only [cvec]
        rw [← hf_cons, Function.update_idem, Function.update_self,
          Function.update_eq_self_iff.mpr hf0.symm]
      change (C.volumeFormAt x).toAlternatingMap f = _
      rw [h1, AlternatingMap.map_update_smul, Function.update_eq_self]
      change lam * (C.volumeFormAt x) (Fin.cons (e 0) v) = _
      rw [C.volumeFormAt_eq_of_adapted he, frameVolumeForm_cons_zero, spatialVolumeForm_def]
    rw [he0, hΩ_val, ContinuousAlternatingMap.smul_apply, smul_eq_mul]; ring
  · intro a _ ha
    have ha0 : a 0 ≠ 0 := fun h0 ↦ ha (funext fun i ↦ by fin_cases i; exact h0)
    let idx0 : Fin (n + 1) := finCongr hpq (finSumFinEquiv (Sum.inl 0))
    have hidx0 : finCongr hpq.symm idx0 = finSumFinEquiv (Sum.inl 0) :=
      Equiv.symm_apply_apply (finCongr hpq) _
    have hzero :
        (Fin.append (sharpCovector (C.kTildeField lam x) ∘
          continuousDualBasis e ∘ a) v ∘ finCongr hpq.symm) idx0 = 0 := by
      simp only [Function.comp_apply, hidx0, finSumFinEquiv_apply_left, Fin.append_left,
        sharpCovector_kTildeField C lam he, ← he.2.1, continuousDualBasis_apply,
        Basis.repr_self, Finsupp.single_apply, ha0.symm, ↓reduceIte, mul_zero, zero_smul]
    have hvan : (C.volumeFormAt x)
        (Fin.append (sharpCovector (C.kTildeField lam x) ∘
          continuousDualBasis e ∘ a) v ∘ finCongr hpq.symm) = 0 :=
      (C.volumeFormAt x).toAlternatingMap.map_coord_zero idx0 hzero
    rw [hvan, mul_zero]
  · intro h0; exact absurd (Finset.mem_univ _) h0

/-- `\eqref{*e^02}`, `\eqref{*Cartildekabp=1}`: canonical `k̃`-based Carrollian Hodge star at
`p = 1` maps `α` to `(α.1 x ![e 0]) • ω̂`, coinciding with `C.hodgeStarH` at `p = 1`. -/
theorem CarrollianManifold.hodgeStarK_one {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (C : CarrollianManifold I M o)
    (hpq : 1 + n = n + 1 := add_comm 1 n)
    (α : SmoothForm I M ℝ 1) (x : M)
    {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsCarrollianAdaptedBasisAt C.xiTilde C.hTilde o x e) :
    (C.hodgeStarK hpq α).1 x = (α.1 x ![e 0]) • spatialVolumeForm e := by
  rw [C.hodgeStarK_apply_at, C.hodgeStarKParam_one 1 hpq α x he, one_mul]

/-- Coincidence of rank-1 `k`-based and rank-`n` `h`-based Galilean Hodge stars at `p = n`
(Section 3.1, `\eqref{*e^1e^n3}`). -/
theorem GalileanManifold.hodgeStarK_eq_hodgeStarH {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (G : GalileanManifold I M o)
    (hpq : n + 1 = n + 1 := rfl) :
    G.hodgeStarK hpq = G.hodgeStarH hpq := by
  ext α x v
  obtain ⟨e, he⟩ := G.exists_adaptedBasis x
  rw [G.hodgeStarK_eq_n hpq α x he, G.hodgeStarH_apply_at, G.hodgeStarHParam_apply_at]
  cases n with
  | zero =>
    rw [← G.hodgeStarHParam_apply_at (-1) hpq α x, ← G.hodgeStarH_apply_at hpq α x,
      G.hodgeStarH_zero hpq α x, G.volumeFormAt_eq_of_adapted he]
    have harg : e ∘ Fin.succ = Fin.elim0 := funext fun i ↦ i.elim0
    rw [harg]
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [oneFormOfCovector_apply, continuousDualBasis_apply, frameVolumeForm_apply,
      Matrix.det_fin_one]
    rfl
  | succ m =>
    have hdecomp := G.hodgeStarH_apply_decomp (k := m) (q' := 0) (add_zero (m + 1)) hpq α x he
      (isSpatialForm_contractTemporal e (α.1 x)) (isSpatialForm_spatialPart e (α.1 x))
      (spatial_decomposition e (α.1 x))
    rw [G.hodgeStarH_apply_at, G.hodgeStarHParam_apply_at] at hdecomp
    have hsp_sub : spatialPart e (α.1 x) =
        α.1 x + (-1 : ℝ) •
          ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0)
            (contractTemporal e (α.1 x)) := by
      rw [neg_one_smul, ← sub_eq_add_neg]
      exact eq_sub_of_add_eq' (spatial_decomposition e (α.1 x)).symm
    rw [hdecomp, hsp_sub, spatialHodgeStarAt_add, spatialHodgeStarAt_smul]
    have hw0 : spatialHodgeStarAt e (add_zero (m + 1))
        (ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0)
          (contractTemporal e (α.1 x))) = 0 := by
      have hwc (c : Fin (m + 1) → Fin (m + 1)) :
          ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0)
            (contractTemporal e (α.1 x)) (e ∘ Fin.succ ∘ c) = 0 := by
        rw [ContinuousAlternatingMap.wedgeCovector_apply]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp [Basis.repr_self, Fin.succ_ne_zero]
      simp only [spatialHodgeStarAt_def, hwc, zero_mul, zero_smul, Finset.sum_const_zero,
        smul_zero]
    rw [hw0, smul_zero, add_zero]
    have hsp_eq : spatialHodgeStarAt e (add_zero (m + 1)) (α.1 x) =
        ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0)
          (α.1 x (e ∘ Fin.succ)) := by
      ext w
      simp only [spatialHodgeStarAt_def, ContinuousAlternatingMap.smul_apply,
        ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.constOfIsEmpty_apply,
        smul_eq_mul, Nat.factorial_zero, Nat.cast_one, mul_one]
      have hinner (c : Fin (m + 1) → Fin (m + 1)) :
          (∑ d : Fin 0 → Fin (m + 1),
            α.1 x (e ∘ Fin.succ ∘ c) *
              leviCivitaSign (Fin.append c d ∘ finCongr (add_zero (m + 1)).symm) *
              spatialBasisWedge e d w) =
          α.1 x (e ∘ Fin.succ ∘ c) *
            leviCivitaSign (Fin.append c Fin.elim0 ∘ finCongr (add_zero (m + 1)).symm) *
            spatialBasisWedge e Fin.elim0 w := by
        rw [Finset.sum_eq_single Fin.elim0]
        · intro d _ hd; exact absurd (Subsingleton.elim d Fin.elim0) hd
        · intro hd; exact absurd (Finset.mem_univ Fin.elim0) hd
      simp_rw [hinner]
      let S : Finset (Fin (m + 1) → Fin (m + 1)) :=
        Finset.univ.image fun σ : Equiv.Perm (Fin (m + 1)) ↦ ⇑σ
      have hS : (∑ c : Fin (m + 1) → Fin (m + 1),
            α.1 x (e ∘ Fin.succ ∘ c) *
              leviCivitaSign (Fin.append c Fin.elim0 ∘ finCongr (add_zero (m + 1)).symm) *
              spatialBasisWedge e Fin.elim0 w) =
          ∑ c ∈ S, α.1 x (e ∘ Fin.succ ∘ c) *
            leviCivitaSign (Fin.append c Fin.elim0 ∘ finCongr (add_zero (m + 1)).symm) *
            spatialBasisWedge e Fin.elim0 w := by
        refine (Finset.sum_subset (Finset.subset_univ S) fun c _ hcS ↦ ?_).symm
        have hnotinj : ¬ Function.Injective c := fun hinj ↦ hcS (Finset.mem_image.mpr
          ⟨Equiv.ofBijective c ((Fintype.bijective_iff_injective_and_card c).mpr ⟨hinj, rfl⟩),
            Finset.mem_univ _, rfl⟩)
        obtain ⟨r₁, r₂, heq, hne⟩ := Function.not_injective_iff.mp hnotinj
        rw [(α.1 x).map_eq_zero_of_eq (e ∘ Fin.succ ∘ c) (i := r₁) (j := r₂)
          (by simp [heq]) hne, zero_mul, zero_mul]
      rw [hS, Finset.sum_image (fun _ _ _ _ h ↦ Equiv.coe_inj.mp h)]
      have h0 : spatialBasisWedge e Fin.elim0 w = 1 := by
        rw [spatialBasisWedge_def, basisCovectorWedge_apply, Matrix.det_fin_zero]
      have hterm (σ : Equiv.Perm (Fin (m + 1))) :
          α.1 x (e ∘ Fin.succ ∘ ⇑σ) *
            leviCivitaSign (Fin.append (⇑σ) Fin.elim0 ∘ finCongr (add_zero (m + 1)).symm) *
            spatialBasisWedge e Fin.elim0 w = α.1 x (e ∘ Fin.succ) := by
        have happ : (Fin.append (⇑σ) Fin.elim0 ∘ finCongr (add_zero (m + 1)).symm) = ⇑σ := by
          ext i; have hcast : finCongr (add_zero (m + 1)).symm i = Fin.castAdd 0 i := Fin.ext rfl
          simp only [Function.comp_apply, hcast, Fin.append_left]
        have hperm := (α.1 x).map_perm (e ∘ Fin.succ) σ
        rw [happ, leviCivitaSign_perm, h0, mul_one]
        change (α.1 x).toAlternatingMap ((e ∘ Fin.succ) ∘ ⇑σ) *
          (Equiv.Perm.sign σ : ℝ) = (α.1 x).toAlternatingMap (e ∘ Fin.succ)
        rw [hperm, Units.smul_def, zsmul_eq_mul,
          mul_right_comm, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
          Int.cast_one, one_mul]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1)))]
    rw [hsp_eq, ContinuousAlternatingMap.wedgeCovector_apply, Fin.sum_univ_one]
    simp [ContinuousAlternatingMap.smul_apply, oneFormOfCovector_apply]
    ring

/-- Coincidence of rank-1 `k̃`-based and rank-`n` `h̃`-based Carrollian Hodge stars at `p = 1`
(Section 3.1, `\eqref{*e^02}`). -/
theorem CarrollianManifold.hodgeStarK_eq_hodgeStarH {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (C : CarrollianManifold I M o)
    (hpq : 1 + n = n + 1 := add_comm 1 n) :
    C.hodgeStarK hpq = C.hodgeStarH hpq := by
  ext α x v
  obtain ⟨e, he⟩ := C.exists_adaptedBasis x
  rw [C.hodgeStarK_one hpq α x he]
  have hdecomp := C.hodgeStarH_apply_decomp (k := 0) (q := n) (zero_add n) hpq α x he
    (isSpatialForm_contractTemporal e (α.1 x)) (isSpatialForm_spatialPart e (α.1 x))
    (spatial_decomposition e (α.1 x))
  rw [hdecomp, spatialMainInvolution_def, pow_zero, one_smul]
  have hct : contractTemporal e (α.1 x) =
      (α.1 x ![e 0]) • ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) 1 := by
    ext w
    have hw : Fin.cons (e 0) w = ![e 0] := funext fun i ↦ by fin_cases i; rfl
    simp [contractTemporal_apply, hw]
  rw [hct, spatialHodgeStarAt_smul, spatialHodgeStarAt_const]

end RankOneFormulae

end Papers.arxiv_2206_09788
