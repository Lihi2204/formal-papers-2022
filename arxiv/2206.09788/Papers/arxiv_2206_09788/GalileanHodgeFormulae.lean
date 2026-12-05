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

public import Papers.arxiv_2206_09788.HodgeStars
public import Papers.arxiv_2206_09788.HodgeProperties

/-!
# Explicit `(1 + n)`-Decomposed Formulae for Galilean Hodge Star Operators

This module formalizes the diagonal mixed-tensor reduction and the `(1 + n)`-decomposed
Galilean Hodge star formulae of Section 3.1 and
Appendix A.2 of Fecko (2024):

- `raisedMixedTensor_of_diag`, `loweredMixedTensor_of_diag`, `frameVolumeForm_append_basis`,
  `frameDualTopForm_append_basis`, `wedgeCovector_zero_spatialBasisWedge`, and
  `eq_sum_wedgeCovector_zero_spatial`: diagonal mixed-tensor and wedge-basis reductions.
- `GalileanManifold.hodgeStarHParam_wedge_zero` (`\eqref{omega^0dots=0}`),
  `hodgeStarHParam_spatial` (`\eqref{*onhatrGalhab}`), `hodgeStarHParam_zero`, `hodgeStarH_zero`,
  `hodgeStarHParam_top`, `hodgeStarH_top`, `hodgeStarHParam_apply_decomp`
  (`\eqref{*onalphawithlambdaGalhab}`), and `hodgeStarH_apply_decomp` (`\eqref{starGalilei1}`).
- Composite operator formulae: `GalileanManifold.hodgeStar_zero`, `hodgeStar_apply_decomp`,
  and `hodgeStar_top` (`\eqref{*Galkabp=n+1_2}`).
-/

public section

noncomputable section

open scoped ContDiff Manifold Topology
open Module TauCeti

namespace Papers.arxiv_2206_09788

/-! ### 1. Diagonal Mixed-Tensor Collapse and Frame Top-Form Identities -/

section MixedDiagonal

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
  [T2Space V] [FiniteDimensional ℝ V]

/-- When `H` is diagonal in `continuousDualBasis e` with entries `d : Fin (n + 1) → ℝ`,
`raisedMixedTensor H Ω e hpq a b` collapses to a single product. -/
theorem raisedMixedTensor_of_diag {n p q : ℕ}
    (H : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ)
    (Ω : V [⋀^Fin (n + 1)]→L[ℝ] ℝ) (e : Basis (Fin (n + 1)) ℝ V)
    (hpq : p + q = n + 1) (d : Fin (n + 1) → ℝ)
    (hH : ∀ i j : Fin (n + 1),
      H (continuousDualBasis e i) (continuousDualBasis e j) = if i = j then d i else 0)
    (a : Fin p → Fin (n + 1)) (b : Fin q → Fin (n + 1)) :
    raisedMixedTensor H Ω e hpq a b =
      (∏ r : Fin p, d (a r)) * Ω (Fin.append (e ∘ a) (e ∘ b) ∘ finCongr hpq.symm) := by
  rw [raisedMixedTensor_def, Finset.sum_eq_single a]
  · congr 1; exact Finset.prod_congr rfl fun r _ ↦ by simp [hH]
  · intro aHat _ haHat; obtain ⟨r, hr⟩ := Function.ne_iff.mp haHat
    rw [Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hH, Ne.symm hr]), zero_mul]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- When `hTilde` is diagonal in `e` with entries `d : Fin (n + 1) → ℝ`,
`loweredMixedTensor hTilde ΩTilde e hpq a b` collapses to a single product. -/
theorem loweredMixedTensor_of_diag {n p q : ℕ} (hTilde : V →L[ℝ] V →L[ℝ] ℝ)
    (ΩTilde : (V →L[ℝ] ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ) (e : Basis (Fin (n + 1)) ℝ V)
    (hpq : p + q = n + 1) (d : Fin (n + 1) → ℝ)
    (hhTilde : ∀ i j : Fin (n + 1), hTilde (e i) (e j) = if i = j then d i else 0)
    (a : Fin p → Fin (n + 1)) (b : Fin q → Fin (n + 1)) :
    loweredMixedTensor hTilde ΩTilde e hpq a b = (∏ s : Fin q, d (b s)) *
      ΩTilde (Fin.append (continuousDualBasis e ∘ a) (continuousDualBasis e ∘ b) ∘
        finCongr hpq.symm) := by
  rw [loweredMixedTensor_def, Finset.sum_eq_single b]
  · rw [mul_comm]; congr 1; exact Finset.prod_congr rfl fun s _ ↦ by simp [hhTilde]
  · intro bHat _ hbHat; obtain ⟨s, hs⟩ := Function.ne_iff.mp hbHat
    rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hhTilde, Ne.symm hs]), mul_zero]
  · intro hb; exact absurd (Finset.mem_univ b) hb

/-- Evaluating `frameVolumeForm e` on basis vectors indexed by `Fin.append a b ∘ finCongr hpq.symm`
gives `leviCivitaSign (Fin.append a b ∘ finCongr hpq.symm)`. -/
theorem frameVolumeForm_append_basis {n p q : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (hpq : p + q = n + 1) (a : Fin p → Fin (n + 1)) (b : Fin q → Fin (n + 1)) :
    frameVolumeForm e (Fin.append (e ∘ a) (e ∘ b) ∘ finCongr hpq.symm) =
      leviCivitaSign (Fin.append a b ∘ finCongr hpq.symm) := by
  rw [frameVolumeForm_apply, leviCivitaSign_def]; congr 1; ext i j
  simp only [Basis.toMatrix_apply, Function.comp_apply, Matrix.of_apply]
  obtain ⟨u, hu⟩ := finSumFinEquiv.surjective (finCongr hpq.symm j)
  rcases u with r | s
  · simp [hu.symm, Fin.append_left, Basis.repr_self, Finsupp.single_apply, eq_comm]
  · simp [hu.symm, Fin.append_right, Basis.repr_self, Finsupp.single_apply, eq_comm]

/-- Evaluating `frameDualTopForm e` on dual basis covectors indexed by
`Fin.append a b ∘ finCongr hpq.symm` gives `leviCivitaSign (Fin.append a b ∘ finCongr hpq.symm)`. -/
theorem frameDualTopForm_append_basis {n p q : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (hpq : p + q = n + 1) (a : Fin p → Fin (n + 1)) (b : Fin q → Fin (n + 1)) :
    frameDualTopForm e
        (Fin.append (continuousDualBasis e ∘ a) (continuousDualBasis e ∘ b) ∘
          finCongr hpq.symm) = leviCivitaSign (Fin.append a b ∘ finCongr hpq.symm) := by
  rw [frameDualTopForm_apply, leviCivitaSign_def]; congr 1; ext i j
  simp only [Matrix.of_apply, Function.comp_apply]
  obtain ⟨u, hu⟩ := finSumFinEquiv.surjective (finCongr hpq.symm j)
  rcases u with r | s
  · simp [hu.symm, Fin.append_left, Basis.repr_self, Finsupp.single_apply, eq_comm]
  · simp [hu.symm, Fin.append_right, Basis.repr_self, Finsupp.single_apply, eq_comm]

private lemma insertNth_zero_cycleRange {n q' : ℕ} (idx : Fin (q' + 1)) (d : Fin q' → Fin n)
    (r : Fin (q' + 1)) :
    @Fin.insertNth _ (fun _ ↦ Fin (n + 1)) idx 0 (Fin.succ ∘ d) ((idx.cycleRange).symm r) =
      (Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ d) : Fin (q' + 1) → Fin (n + 1)) r := by
  refine Fin.cases ?_ (fun j ↦ ?_) r
  · simp [(Equiv.symm_apply_eq idx.cycleRange).mpr (Fin.cycleRange_self idx).symm]
  · simp [(Equiv.symm_apply_eq idx.cycleRange).mpr (Fin.cycleRange_succAbove idx j).symm]

private lemma leviCivitaSign_insert_zero {n p q' : ℕ} (hpq' : p + q' = n)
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
    ext k
    obtain ⟨u, hu⟩ := (finSumFinEquiv (m := p) (n := q' + 1)).surjective
      (finCongr (by omega : p + (q' + 1) = n + 1).symm k)
    have hk : finCongr (by omega : p + (q' + 1) = n + 1).symm k = finSumFinEquiv u := hu.symm
    have he₀ : e₀.symm k = u := by simp [e₀, hk]
    have h1 : (Fin.append (Fin.succ ∘ c) (Fin.cons 0 (Fin.succ ∘ d)) ∘
          finCongr (by omega : p + (q' + 1) = n + 1).symm) (τ k) =
        Fin.append (Fin.succ ∘ c) (Fin.cons 0 (Fin.succ ∘ d))
          (finSumFinEquiv (((Equiv.refl (Fin p)).sumCongr idx.cycleRange) u)) := by
      simp only [τ, Function.comp_apply, Equiv.permCongr_apply, he₀, e₀, Equiv.trans_apply,
        finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
    rw [Function.comp_apply, Function.comp_apply, hk, h1]
    rcases u with r | j
    · simp [Fin.append_left]
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, Fin.append_right, finSumFinEquiv_apply_right]
      rw [← insertNth_zero_cycleRange idx d, Equiv.symm_apply_apply]
  rw [hcomp, leviCivitaSign_comp_perm]
  simp [τ, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Fin.sign_cycleRange]

end MixedDiagonal

section MixedDiagonalWedge

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Wedging `e⁰` with a spatial basis `k`-form `spatialBasisWedge e c` produces
`basisCovectorWedge e (Fin.cons 0 (Fin.succ ∘ c))`. -/
theorem wedgeCovector_zero_spatialBasisWedge {n k : ℕ}
    (e : Basis (Fin (n + 1)) ℝ V) (c : Fin k → Fin n) :
    ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) (spatialBasisWedge e c) =
      basisCovectorWedge e (Fin.cons 0 (Fin.succ ∘ c)) := by
  ext v; rw [ContinuousAlternatingMap.wedgeCovector_apply, basisCovectorWedge_apply,
    Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : ((Matrix.of fun r s : Fin (k + 1) ↦ continuousDualBasis e
      ((Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ c) : Fin (k + 1) → Fin (n + 1)) r)
      (v s)).submatrix Fin.succ i.succAbove) =
      (Matrix.of fun r s : Fin k ↦
        continuousDualBasis e (Fin.succ (c r)) ((i.removeNth v) s)) := rfl
  rw [hsub, spatialBasisWedge_def, basisCovectorWedge_apply]; simp only [smul_eq_mul,
    ← mul_assoc]; rfl

/-- Expanding `e⁰ ∧ ŝ` for a spatial `k`-form `ŝ` into `basisCovectorWedge e (Fin.cons 0 ...)`. -/
theorem eq_sum_wedgeCovector_zero_spatial {n k : ℕ}
    (e : Basis (Fin (n + 1)) ℝ V) {sHat : V [⋀^Fin k]→L[ℝ] ℝ} (hs : IsSpatialForm e sHat) :
    ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) sHat =
      ((Nat.factorial k : ℝ)⁻¹) • ∑ c : Fin k → Fin n,
        sHat (e ∘ Fin.succ ∘ c) • basisCovectorWedge e (Fin.cons 0 (Fin.succ ∘ c)) := by
  conv_lhs => rw [eq_sum_spatialBasisWedge e hs]
  rw [ContinuousAlternatingMap.wedgeCovector_smul_right,
    ContinuousAlternatingMap.wedgeCovector_sum_right]
  congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [ContinuousAlternatingMap.wedgeCovector_smul_right, wedgeCovector_zero_spatialBasisWedge]

private lemma basisCovectorWedge_insert_zero {n q' : ℕ} (e : Basis (Fin (n + 1)) ℝ V)
    (idx : Fin (q' + 1)) (d : Fin q' → Fin n) :
    basisCovectorWedge e (idx.insertNth (0 : Fin (n + 1)) (Fin.succ ∘ d)) =
      ((-1 : ℝ) ^ (idx : ℕ)) •
        ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0)
          (spatialBasisWedge e d) := by
  ext v; rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    wedgeCovector_zero_spatialBasisWedge, basisCovectorWedge_apply, basisCovectorWedge_apply]
  have hrow : (Matrix.of fun r s : Fin (q' + 1) ↦ continuousDualBasis e
        (@Fin.insertNth _ (fun _ ↦ Fin (n + 1)) idx 0 (Fin.succ ∘ d) r) (v s)) =
      (Matrix.of fun r s : Fin (q' + 1) ↦ continuousDualBasis e
        ((Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ d) : Fin (q' + 1) → Fin (n + 1)) r)
        (v s)).submatrix idx.cycleRange id := by
    ext r s; simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq]
    congr 2; rw [← insertNth_zero_cycleRange idx d (idx.cycleRange r), Equiv.symm_apply_apply]
  rw [hrow, Matrix.det_permute, Fin.sign_cycleRange]; simp

end MixedDiagonalWedge

/-! ### 2. Explicit `(1 + n)`-Decomposed Formulae for Galilean Hodge Stars -/

section GalileanFormulae

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Local normed abelian group structure on `TangentSpace I x` inherited from `E`. -/
@[reducible] scoped instance instNormedAddCommGroupTangentSpace {x : M} :
    NormedAddCommGroup (TangentSpace I x) :=
  let m : MetricSpace (TangentSpace I x) := inferInstanceAs (MetricSpace E)
  let ng : NormedAddCommGroup (TangentSpace I x) := inferInstanceAs (NormedAddCommGroup E)
  { m.replaceTopology (by rfl) with
    toAddCommGroup := inferInstance
    norm := ng.norm
    dist_eq := ng.dist_eq }

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Local normed real vector space structure on `TangentSpace I x` inherited from `E`. -/
@[reducible] scoped instance instNormedSpaceTangentSpace {x : M} :
    NormedSpace ℝ (TangentSpace I x) :=
  let ns : NormedSpace ℝ (TangentSpace I x) := inferInstanceAs (NormedSpace ℝ E)
  { toModule := inferInstance
    norm_smul_le := ns.norm_smul_le }

private lemma hodgeRaiseAt_sum {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    {n p q : ℕ} (hV : finrank ℝ V = n + 1) (H : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ)
    (Ω : V [⋀^Fin (n + 1)]→L[ℝ] ℝ) (hpq : p + q = n + 1) {ι : Type*} (s : Finset ι)
    (f : ι → V [⋀^Fin p]→L[ℝ] ℝ) :
    hodgeRaiseAt hV H Ω hpq (∑ i ∈ s, f i) = ∑ i ∈ s, hodgeRaiseAt hV H Ω hpq (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, hodgeRaiseAt_add, ih]

/-- `\eqref{omega^0dots=0}`: `h`-based Galilean Hodge star annihilates `e⁰ ∧ ŝ`. -/
theorem GalileanManifold.hodgeStarHParam_wedge_zero {n k q : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (G : GalileanManifold I M o)
    (lam : ℝ) (hpq : (k + 1) + q = n + 1) {x : M}
    {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsGalileanAdaptedBasisAt G.xi G.h o x e)
    {sHat : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (hs : IsSpatialForm e sHat) :
    hodgeRaiseAt (((trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x
        (FiberBundle.mem_baseSet_trivializationAt' x)).toLinearEquiv.finrank_eq.trans
        (o.card_eq.symm.trans (Fintype.card_fin (n + 1))))
      (lam • G.h x) (G.volumeFormAt x) hpq
      (ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) sHat) = 0 := by
  have hV : finrank ℝ (TangentSpace I x) = n + 1 :=
    tangentSpace_finrank_eq (model_finrank_eq_of_orientation o) x
  have hbasis (c : Fin k → Fin n) : hodgeRaiseAt hV (lam • G.h x) (G.volumeFormAt x) hpq
      (basisCovectorWedge e (Fin.cons 0 (Fin.succ ∘ c))) = 0 := by
    rw [hodgeRaiseAt_apply_basis]
    simp_rw [raisedMixedTensor_of_diag (lam • G.h x) (G.volumeFormAt x) e hpq
      (fun a : Fin (n + 1) ↦ if a = 0 then 0 else lam) fun i j ↦ by
        simp only [smul_apply, smul_eq_mul, he.2.2]
        by_cases hij : i = j
        · subst hij; by_cases hi : i = 0 <;> simp [hi]
        · simp [hij]]
    rw [Finset.sum_eq_zero, smul_zero]; intro b _
    rw [Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (k + 1))) (by simp [Fin.cons_zero]),
      zero_mul, zero_smul]
  rw [eq_sum_wedgeCovector_zero_spatial e hs, hodgeRaiseAt_smul, hodgeRaiseAt_sum]; simp [hbasis]

private lemma leviCivitaSign_append_cons_zero {n p q' : ℕ} (hpq' : p + q' = n)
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

/-- `\eqref{*onhatrGalhab}`: action of `G.hodgeStarHParam lam` on a spatial `p`-form `r̂` when
`p + q' = n` (`p + (q' + 1) = n + 1`). -/
theorem GalileanManifold.hodgeStarHParam_spatial {n p q' : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (G : GalileanManifold I M o)
    (lam : ℝ) (hpq' : p + q' = n) {x : M}
    {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsGalileanAdaptedBasisAt G.xi G.h o x e)
    {rHat : TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ} (hr : IsSpatialForm e rHat) :
    hodgeRaiseAt (((trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x
        (FiberBundle.mem_baseSet_trivializationAt' x)).toLinearEquiv.finrank_eq.trans
        (o.card_eq.symm.trans (Fintype.card_fin (n + 1))))
      (lam • G.h x) (G.volumeFormAt x) (by omega : p + (q' + 1) = n + 1) rHat =
      ((-lam) ^ p) • ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0)
        (spatialHodgeStarAt e hpq' rHat) := by
  classical
  have hpq : p + (q' + 1) = n + 1 := by omega
  have hV : finrank ℝ (TangentSpace I x) = n + 1 :=
    tangentSpace_finrank_eq (model_finrank_eq_of_orientation o) x
  conv_lhs => rw [eq_sum_spatialBasisWedge e hr]
  rw [hodgeRaiseAt_smul, hodgeRaiseAt_sum]
  have hbasis (c : Fin p → Fin n) : hodgeRaiseAt hV (lam • G.h x) (G.volumeFormAt x) hpq
      (spatialBasisWedge e c) = ((-lam) ^ p) • ContinuousAlternatingMap.wedgeCovector
        (continuousDualBasis e 0) (spatialHodgeStarAt e hpq' (spatialBasisWedge e c)) := by
    rw [spatialBasisWedge_def, hodgeRaiseAt_apply_basis]
    simp_rw [raisedMixedTensor_of_diag (lam • G.h x) (G.volumeFormAt x) e hpq
      (fun a : Fin (n + 1) ↦ if a = 0 then 0 else lam) fun i j ↦ by
        simp only [smul_apply, smul_eq_mul, he.2.2]
        by_cases hij : i = j
        · subst hij; by_cases hi : i = 0 <;> simp [hi]
        · simp [hij],
      G.volumeFormAt_eq_of_adapted he, frameVolumeForm_append_basis e hpq]
    have hprod_lam : (∏ r : Fin p, if (Fin.succ ∘ c) r = 0 then (0 : ℝ) else lam) = lam ^ p := by
      simp [Function.comp_apply, Fin.succ_ne_zero]
    simp only [hprod_lam]
    let fIns : Fin (q' + 1) × (Fin q' → Fin n) → (Fin (q' + 1) → Fin (n + 1)) :=
      fun pair ↦ pair.1.insertNth (0 : Fin (n + 1)) (Fin.succ ∘ pair.2)
    let S : Finset (Fin (q' + 1) → Fin (n + 1)) := Finset.univ.image fIns
    have hsub : (∑ b : Fin (q' + 1) → Fin (n + 1), (lam ^ p * leviCivitaSign
          (Fin.append (Fin.succ ∘ c) b ∘ finCongr hpq.symm)) • basisCovectorWedge e b) =
        ∑ b ∈ S, (lam ^ p * leviCivitaSign (Fin.append (Fin.succ ∘ c) b ∘ finCongr hpq.symm)) •
          basisCovectorWedge e b := by
      symm; refine Finset.sum_subset (Finset.subset_univ S) fun b _ hbS ↦ ?_
      have hnotinj : ¬ Function.Injective
          (Fin.append (Fin.succ ∘ c) b ∘ finCongr hpq.symm) := by
        intro hinj; apply hbS
        have hbinj : Function.Injective b := fun s₁ s₂ hbs ↦ by
          have h1 := hinj (a₁ := finCongr hpq (finSumFinEquiv (Sum.inr s₁)))
            (a₂ := finCongr hpq (finSumFinEquiv (Sum.inr s₂))) (by simp [Fin.append, hbs])
          simpa using h1
        have hex0 : ∃ idx : Fin (q' + 1), b idx = 0 := by
          obtain ⟨k, hk⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩).2 0
          obtain ⟨u, hu⟩ := finSumFinEquiv.surjective (finCongr hpq.symm k)
          rw [Function.comp_apply, ← hu] at hk
          rcases u with r | s
          · exact absurd hk (by simp [Fin.append_left, Fin.succ_ne_zero])
          · exact ⟨s, by simpa [Fin.append_right] using hk⟩
        obtain ⟨idx, hidx0⟩ := hex0
        have hne_succ : ∀ j : Fin q', b (idx.succAbove j) ≠ 0 := fun j h0 ↦
          Fin.succAbove_ne idx j (hbinj (h0.trans hidx0.symm))
        rw [Finset.mem_image]
        refine ⟨(idx, fun j ↦ (b (idx.succAbove j)).pred (hne_succ j)), Finset.mem_univ _, ?_⟩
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
        (lam ^ p * leviCivitaSign (Fin.append (Fin.succ ∘ c) (fIns (idx, d)) ∘
          finCongr hpq.symm)) • basisCovectorWedge e (fIns (idx, d)) =
        (((-lam) ^ p) * leviCivitaSign (Fin.append c d ∘ finCongr hpq'.symm)) •
          ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0)
            (spatialBasisWedge e d) := by
      dsimp only [fIns]; rw [basisCovectorWedge_insert_zero,
        leviCivitaSign_insert_zero hpq' c idx d,
        leviCivitaSign_append_cons_zero hpq' c d, smul_smul]; congr 1
      have hsq : (-1 : ℝ) ^ (idx : ℕ) * (-1 : ℝ) ^ (idx : ℕ) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      rw [← neg_one_mul lam, mul_pow]
      linear_combination
        ((-1 : ℝ) ^ p * lam ^ p * leviCivitaSign (Fin.append c d ∘ finCongr hpq'.symm)) * hsq
    simp only [hterm, mul_smul]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Finset.smul_sum, smul_smul, smul_smul, ← spatialBasisWedge_def,
      spatialHodgeStarAt_spatialBasisWedge, ContinuousAlternatingMap.wedgeCovector_smul_right,
      smul_smul, Nat.factorial_succ, Nat.cast_mul]
    congr 1
    · have hq_ne : (q' + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hq_ne]
    · rw [ContinuousAlternatingMap.wedgeCovector_sum_right]
      exact Finset.sum_congr rfl fun d _ ↦
        (ContinuousAlternatingMap.wedgeCovector_smul_right _ _ _).symm
  simp_rw [hodgeRaiseAt_smul, hbasis]; conv_rhs => rw [eq_sum_spatialBasisWedge e hr]
  rw [spatialHodgeStarAt_smul, ContinuousAlternatingMap.wedgeCovector_smul_right,
    spatialHodgeStarAt_sum, ContinuousAlternatingMap.wedgeCovector_sum_right]
  simp_rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [spatialHodgeStarAt_smul, ContinuousAlternatingMap.wedgeCovector_smul_right]
  simp only [smul_smul]; congr 1; ring

/-- At `p = 0`, `G.hodgeStarHParam lam` sends `α` to `(α.1 x Fin.elim0) • ω`. -/
theorem GalileanManifold.hodgeStarHParam_zero {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (G : GalileanManifold I M o)
    (lam : ℝ) (hpq : 0 + (n + 1) = n + 1 := zero_add (n + 1))
    (α : SmoothForm I M ℝ 0) (x : M) :
    (G.hodgeStarHParam lam hpq α).1 x = (α.1 x Fin.elim0) • G.volumeFormAt x := by
  obtain ⟨e, _⟩ := G.exists_adaptedBasis x; rw [G.hodgeStarHParam_apply_at]; ext v
  rw [hodgeRaiseAt_eq_of_basis _ _ _ _ e, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
    Finset.sum_eq_single Fin.elim0]
  · have h_arg : (e ∘ Fin.elim0) = Fin.elim0 := funext fun r ↦ r.elim0
    have h_vec : (Fin.append (sharpCovector (lam • G.h x) ∘ continuousDualBasis e ∘ Fin.elim0) v
        ∘ finCongr hpq.symm) = v := by
      ext i; have hcast : finCongr hpq.symm i = Fin.natAdd 0 i := by ext; simp
      simp only [Function.comp_apply, hcast, Fin.append_right]
    rw [h_arg, h_vec, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  · intro a _ ha; exact absurd (Subsingleton.elim a Fin.elim0) ha
  · intro ha; exact absurd (Finset.mem_univ Fin.elim0) ha

/-- At `p = 0`, `G.hodgeStarH` sends `α` to `(α.1 x Fin.elim0) • ω` (in particular `* 1 = ω`). -/
theorem GalileanManifold.hodgeStarH_zero {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (G : GalileanManifold I M o)
    (hpq : 0 + (n + 1) = n + 1 := zero_add (n + 1))
    (α : SmoothForm I M ℝ 0) (x : M) :
    (G.hodgeStarH hpq α).1 x = (α.1 x Fin.elim0) • G.volumeFormAt x := by
  rw [G.hodgeStarH_apply_at, G.hodgeStarHParam_zero (-1) hpq α x]

private lemma alternating_append_zero_of_not_inj {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] {n : ℕ} (hpq : (n + 1) + 0 = n + 1)
    (Ω : W [⋀^Fin (n + 1)]→L[ℝ] ℝ) (f : Fin (n + 1) → W) (g : Fin 0 → W)
    {a : Fin (n + 1) → Fin (n + 1)} (ha : ¬ Function.Injective a) :
    Ω (Fin.append (f ∘ a) g ∘ finCongr hpq.symm) = 0 := by
  obtain ⟨r₁, r₂, heq, hne⟩ := Function.not_injective_iff.mp ha
  let idx1 : Fin (n + 1) := finCongr hpq (finSumFinEquiv (Sum.inl r₁))
  let idx2 : Fin (n + 1) := finCongr hpq (finSumFinEquiv (Sum.inl r₂))
  have hidxne : idx1 ≠ idx2 := fun h ↦ hne (by
    simpa [idx1, idx2] using congrArg (finSumFinEquiv.symm ∘ finCongr hpq.symm) h)
  have h12 : (Fin.append (f ∘ a) g ∘ finCongr hpq.symm) idx1 =
      (Fin.append (f ∘ a) g ∘ finCongr hpq.symm) idx2 := by
    have hc1 : finCongr hpq.symm idx1 = Fin.castAdd 0 r₁ := by ext; simp [idx1]
    have hc2 : finCongr hpq.symm idx2 = Fin.castAdd 0 r₂ := by ext; simp [idx2]
    simp only [Function.comp_apply, hc1, hc2, Fin.append_left, heq]
  exact Ω.toAlternatingMap.map_eq_zero_of_eq _ h12 hidxne

/-- For top-degree forms `p = n + 1`, the `h`-based Galilean Hodge star vanishes identically
(Section 3.1: `*_G` based on `h^{ab}` vanishes for `p = d = 1 + n`). -/
theorem GalileanManifold.hodgeStarHParam_top {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (G : GalileanManifold I M o)
    (lam : ℝ) (hpq : (n + 1) + 0 = n + 1 := add_zero (n + 1))
    (α : SmoothForm I M ℝ (n + 1)) : G.hodgeStarHParam lam hpq α = 0 := by
  ext x v; obtain ⟨e, he⟩ := G.exists_adaptedBasis x
  rw [G.hodgeStarHParam_apply_at, hodgeRaiseAt_eq_of_basis _ _ _ _ e, Finset.sum_eq_zero,
    mul_zero]
  · rfl
  · intro a _
    by_cases hainj : Function.Injective a
    · obtain ⟨r₀, hr₀⟩ := ((Fintype.bijective_iff_injective_and_card a).mpr ⟨hainj, rfl⟩).2 0
      have hsharp0 : sharpCovector (lam • G.h x) (continuousDualBasis e 0) = 0 := by
        rw [sharpCovector_eq_of_basis _ e, Finset.sum_eq_zero]
        intro j _; simp [smul_eq_mul, he.2.2 0 j]
      let idx0 : Fin (n + 1) := finCongr hpq (finSumFinEquiv (Sum.inl r₀))
      have harg0 : (Fin.append (sharpCovector (lam • G.h x) ∘ continuousDualBasis e ∘ a) v ∘
          finCongr hpq.symm) idx0 = 0 := by
        have hcast : finCongr hpq.symm idx0 = Fin.castAdd 0 r₀ := by ext; simp [idx0]
        simp only [Function.comp_apply, hcast, Fin.append_left, hr₀, hsharp0]
      change α.1 x (e ∘ a) * (G.volumeFormAt x).toAlternatingMap _ = 0
      rw [AlternatingMap.map_coord_zero (G.volumeFormAt x).toAlternatingMap idx0 harg0, mul_zero]
    · have hvan := alternating_append_zero_of_not_inj hpq (G.volumeFormAt x)
        (sharpCovector (lam • G.h x) ∘ continuousDualBasis e) v hainj
      rw [Function.comp_assoc] at hvan; rw [hvan, mul_zero]

/-- Canonical `h`-based Galilean Hodge star vanishes at `p = n + 1`. -/
theorem GalileanManifold.hodgeStarH_top {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (G : GalileanManifold I M o)
    (hpq : (n + 1) + 0 = n + 1 := add_zero (n + 1)) (α : SmoothForm I M ℝ (n + 1)) :
    G.hodgeStarH hpq α = 0 := by
  ext x; rw [G.hodgeStarH_apply_at, G.hodgeStarHParam_top (-1) hpq α]

/-- `\eqref{*onalphawithlambdaGalhab}`: full `(1 + n)`-decomposed formula for
`G.hodgeStarHParam lam` on `α = e⁰ ∧ ŝ + r̂` (`(k + 1) + q' = n`, `(k + 1) + (q' + 1) = n + 1`). -/
theorem GalileanManifold.hodgeStarHParam_apply_decomp {n k q' : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (G : GalileanManifold I M o)
    (lam : ℝ) (hk : (k + 1) + q' = n) (hpq : (k + 1) + (q' + 1) = n + 1 := by omega)
    (α : SmoothForm I M ℝ (k + 1)) (x : M) {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsGalileanAdaptedBasisAt G.xi G.h o x e)
    {sHat : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} {rHat : TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hs : IsSpatialForm e sHat) (hr : IsSpatialForm e rHat)
    (hα : α.1 x = ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) sHat + rHat) :
    (G.hodgeStarHParam lam hpq α).1 x = ContinuousAlternatingMap.wedgeCovector
      (continuousDualBasis e 0) ((-lam) ^ (k + 1) • spatialHodgeStarAt e hk rHat) := by
  rw [G.hodgeStarHParam_apply_at, hα, hodgeRaiseAt_add,
    G.hodgeStarHParam_wedge_zero lam hpq he hs, zero_add,
    G.hodgeStarHParam_spatial lam hk he hr, ContinuousAlternatingMap.wedgeCovector_smul_right]

/-- `\eqref{starGalilei1}`, `\eqref{*onalphawithGalhab}`: canonical `h`-based Galilean Hodge star
(`λ = -1`) acts on `α = e⁰ ∧ ŝ + r̂` by `*_G(e⁰ ∧ ŝ + r̂) = e⁰ ∧ *̂ r̂` for `0 < p < n + 1`. -/
theorem GalileanManifold.hodgeStarH_apply_decomp {n k q' : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (G : GalileanManifold I M o)
    (hk : (k + 1) + q' = n) (hpq : (k + 1) + (q' + 1) = n + 1 := by omega)
    (α : SmoothForm I M ℝ (k + 1)) (x : M) {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsGalileanAdaptedBasisAt G.xi G.h o x e)
    {sHat : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} {rHat : TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hs : IsSpatialForm e sHat) (hr : IsSpatialForm e rHat)
    (hα : α.1 x = ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) sHat + rHat) :
    (G.hodgeStarH hpq α).1 x =
      ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0)
        (spatialHodgeStarAt e hk rHat) := by
  rw [G.hodgeStarH_apply_at, G.hodgeStarHParam_apply_decomp (-1) hk hpq α x he hs hr hα,
    neg_neg, one_pow, one_smul]

/-! ### 3. Composite Galilean Hodge Star `G.hodgeStar` Formulae -/

/-- Canonical composite Galilean Hodge star at `p = 0`: `(*_G α)_x = α_x() • ω_x`. -/
theorem GalileanManifold.hodgeStar_zero {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (G : GalileanManifold I M o)
    (hpq : 0 + (n + 1) = n + 1 := zero_add (n + 1)) (α : SmoothForm I M ℝ 0) (x : M) :
    (G.hodgeStar hpq α).1 x = (α.1 x Fin.elim0) • G.volumeFormAt x := by
  rw [G.hodgeStar_eq_hodgeStarH hpq (Nat.zero_ne_add_one n)]; exact G.hodgeStarH_zero hpq α x

/-- `\eqref{starGalilei1}`: canonical composite Galilean Hodge star acts on `α = e⁰ ∧ ŝ + r̂`
by `*_G(e⁰ ∧ ŝ + r̂) = e⁰ ∧ *̂ r̂` for intermediate degrees `0 < p < n + 1`. -/
theorem GalileanManifold.hodgeStar_apply_decomp {n k q' : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (G : GalileanManifold I M o)
    (hk : (k + 1) + q' = n) (hpq : (k + 1) + (q' + 1) = n + 1 := by omega)
    (α : SmoothForm I M ℝ (k + 1)) (x : M) {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsGalileanAdaptedBasisAt G.xi G.h o x e)
    {sHat : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} {rHat : TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hs : IsSpatialForm e sHat) (hr : IsSpatialForm e rHat)
    (hα : α.1 x = ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0) sHat + rHat) :
    (G.hodgeStar hpq α).1 x =
      ContinuousAlternatingMap.wedgeCovector (continuousDualBasis e 0)
        (spatialHodgeStarAt e hk rHat) := by
  rw [G.hodgeStar_eq_hodgeStarH hpq (by omega)]
  exact G.hodgeStarH_apply_decomp hk hpq α x he hs hr hα

private lemma frameDualTopForm_apply_perm {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    [T2Space V] [FiniteDimensional ℝ V] {d : ℕ}
    (e : Basis (Fin d) ℝ V) (τ : Equiv.Perm (Fin d)) :
    frameDualTopForm e (continuousDualBasis e ∘ ⇑τ) = (Equiv.Perm.sign τ : ℝ) := by
  change (frameDualTopForm e).toAlternatingMap (continuousDualBasis e ∘ ⇑τ) = _
  rw [(frameDualTopForm e).toAlternatingMap.map_perm, Units.smul_def, zsmul_eq_mul]
  change (Equiv.Perm.sign τ : ℝ) * frameDualTopForm e (continuousDualBasis e) = _
  rw [frameDualTopForm_apply_self, mul_one]

/-- `\eqref{*Galkabp=n+1_2}`: canonical composite Galilean Hodge star at `p = n + 1` (`q = 0`)
sends `α` to the scalar `α_x(e₀, …, eₙ)` (so `*(e⁰ ∧ ω̂) = 1`). -/
theorem GalileanManifold.hodgeStar_top {n : ℕ}
    {o : Manifold.Orientation I M (Fin (n + 1))} (G : GalileanManifold I M o)
    (hpq : (n + 1) + 0 = n + 1 := add_zero (n + 1)) (α : SmoothForm I M ℝ (n + 1)) (x : M)
    {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsGalileanAdaptedBasisAt G.xi G.h o x e) :
    (G.hodgeStar hpq α).1 x =
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (α.1 x e) := by
  rw [G.hodgeStar_eq_hodgeStarK hpq rfl, G.hodgeStarK_apply_at, G.hodgeStarKParam_apply_at]; ext v
  rw [hodgeLowerAt_eq_of_basis _ _ _ _ e, ContinuousAlternatingMap.constOfIsEmpty_apply]
  let S : Finset (Fin (n + 1) → Fin (n + 1)) :=
    Finset.univ.image (fun σ : Equiv.Perm (Fin (n + 1)) ↦ ⇑σ)
  have hsub :
      (∑ a : Fin (n + 1) → Fin (n + 1), α.1 x (e ∘ a) * (G.dualTopFormAt x)
        (Fin.append (continuousDualBasis e ∘ a) (G.kField ((-1 : ℝ) ^ n) x ∘ v) ∘
          finCongr hpq.symm)) =
      ∑ a ∈ S, α.1 x (e ∘ a) * (G.dualTopFormAt x)
        (Fin.append (continuousDualBasis e ∘ a) (G.kField ((-1 : ℝ) ^ n) x ∘ v) ∘
          finCongr hpq.symm) := by
    symm; refine Finset.sum_subset (Finset.subset_univ S) fun a _ haS ↦ ?_
    have hnotinj : ¬ Function.Injective a := fun hinj ↦ haS (Finset.mem_image.mpr
      ⟨Equiv.ofBijective a ((Fintype.bijective_iff_injective_and_card a).mpr ⟨hinj, rfl⟩),
        Finset.mem_univ _, rfl⟩)
    rw [alternating_append_zero_of_not_inj hpq (G.dualTopFormAt x) (continuousDualBasis e)
      (G.kField ((-1 : ℝ) ^ n) x ∘ v) hnotinj, mul_zero]
  rw [hsub, Finset.sum_image]
  · have hterm (σ : Equiv.Perm (Fin (n + 1))) : α.1 x (e ∘ ⇑σ) * (G.dualTopFormAt x)
        (Fin.append (continuousDualBasis e ∘ ⇑σ) (G.kField ((-1 : ℝ) ^ n) x ∘ v) ∘
          finCongr hpq.symm) = α.1 x e := by
      have h_eq : (Fin.append (continuousDualBasis e ∘ ⇑σ) (G.kField ((-1 : ℝ) ^ n) x ∘ v) ∘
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

end GalileanFormulae

end Papers.arxiv_2206_09788
