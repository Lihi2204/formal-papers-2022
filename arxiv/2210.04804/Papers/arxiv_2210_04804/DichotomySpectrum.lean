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

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Topology.Connected.Basic
public import Papers.arxiv_2210_04804.Defs

/-!
# Weighted Stable Subspaces and One-Sided Exponential Dichotomy Spectrum Structure

Forward-bounded stable subspaces `S_r(n)`, projection range characterization, time-`0` complement
selection, and finite-interval decomposition of `Σ_{ED, B, S}` from Section 2 (`main.tex:502-511`)
and Appendix B (`main.tex:1740-1942`) of Backes, Dragičević, and Zhang (`arXiv:2210.04804v1`).

## Main declarations

* `natStableSubspace`, `map_natStableSubspace_natCocycle`, `range_proj_eq_natStableSubspace`,
  `isClosed_natStableSubspace` (Appendix B, Lemma `\label{l1}`).
* `hasNatStrongExpDichotomy_proj_iff_range_zero_eq`, `propagateNatProj`,
  `hasNatStrongExpDichotomy_of_proj_zero`, `complProjCLM`, `hasNatStrongExpDichotomy_of_isCompl`
  (Lemma `\label{L}`, Corollary `\label{dec}`).
* `eventually_natStableSubspace_eq`, `isCompact_natExpDichotomySpectrum`,
  `natStableSubspace_eq_iff_disjoint_Icc`, `exists_spectral_intervals_natExpDichotomySpectrum`
  (Lemmas `\label{snr}`–`\label{258}`, Proposition 4 `\label{22}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_04804

open Dynamics Filter Set
open scoped Topology

section NormedSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-! ### 1. Weighted stable subspaces `S_r(n)` and projection range characterization -/

/-- Weighted forward-bounded stable subspace `S_r(n)` of `natCocycle B` with respect to `S`. -/
def natStableSubspace (S : ℕ → ModuleNorm ℝ X) (B : ℕ → (X ≃L[ℝ] X)) (r : ℝ) (n : ℕ) :
    Submodule ℝ X where
  carrier := {v : X | ∃ C : ℝ, ∀ m : ℕ, n ≤ m →
    S m (r ^ (-((m : ℤ) - (n : ℤ))) • natCocycle B m n v) ≤ C}
  zero_mem' := ⟨0, fun m _ ↦ by simp [(S m).apply_zero]⟩
  add_mem' {v w} := fun ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ ↦ ⟨C₁ + C₂, fun m hm ↦ by
    rw [map_add, smul_add]; exact ((S m).apply_add_le _ _).trans (add_le_add (h₁ m hm) (h₂ m hm))⟩
  smul_mem' c {v} := fun ⟨C, h⟩ ↦ ⟨‖c‖ * max C 0, fun m hm ↦ by
    rw [(natCocycle B m n).map_smul, smul_comm, (S m).apply_smul]
    exact mul_le_mul_of_nonneg_left ((h m hm).trans (le_max_left _ _)) (norm_nonneg c)⟩

@[simp] lemma mem_natStableSubspace_iff {S : ℕ → ModuleNorm ℝ X} {B : ℕ → (X ≃L[ℝ] X)}
    {r : ℝ} {n : ℕ} {v : X} : v ∈ natStableSubspace S B r n ↔
      ∃ C : ℝ, ∀ m : ℕ, n ≤ m → S m (r ^ (-((m : ℤ) - (n : ℤ))) • natCocycle B m n v) ≤ C := by rfl

/-- Positive-weight scalar characterization of `natStableSubspace S B r n` (`r > 0`). -/
theorem mem_natStableSubspace_pos_iff {S : ℕ → ModuleNorm ℝ X} {B : ℕ → (X ≃L[ℝ] X)}
    {r : ℝ} (hr : 0 < r) {n : ℕ} {v : X} : v ∈ natStableSubspace S B r n ↔
      ∃ C : ℝ, ∀ m : ℕ, n ≤ m → r ^ (-((m : ℤ) - (n : ℤ))) * S m (natCocycle B m n v) ≤ C := by
  rw [mem_natStableSubspace_iff]; exact exists_congr fun _ ↦ forall₂_congr fun m _ ↦ by
    rw [(S m).apply_smul, Real.norm_of_nonneg (zpow_nonneg hr.le _)]

lemma mem_natStableSubspace_one_iff {S : ℕ → ModuleNorm ℝ X} {B : ℕ → (X ≃L[ℝ] X)} {n : ℕ} {v : X} :
    v ∈ natStableSubspace S B 1 n ↔ ∃ C : ℝ, ∀ m : ℕ, n ≤ m → S m (natCocycle B m n v) ≤ C := by
  simp [mem_natStableSubspace_iff]

/-- Equivalence between `natStableSubspace` membership (`r > 0`) and `BddAbove`. -/
theorem mem_natStableSubspace_iff_bddAbove {S : ℕ → ModuleNorm ℝ X} {B : ℕ → (X ≃L[ℝ] X)}
    {r : ℝ} (hr : 0 < r) {n : ℕ} {v : X} : v ∈ natStableSubspace S B r n ↔
      BddAbove {y : ℝ | ∃ m ≥ n, y = r ^ (-((m : ℤ) - (n : ℤ))) * S m (natCocycle B m n v)} := by
  rw [mem_natStableSubspace_pos_iff hr, bddAbove_def]
  exact exists_congr fun _ ↦ ⟨fun h y ⟨m, hm, hy⟩ ↦ hy ▸ h m hm, fun h m hm ↦ h _ ⟨m, hm, rfl⟩⟩

/-- Unit-weight stable subspace of `r⁻¹ • B` coincides with `natStableSubspace S B r n`. -/
theorem natStableSubspace_scaleCLE (S : ℕ → ModuleNorm ℝ X) (B : ℕ → (X ≃L[ℝ] X))
    {r : ℝ} (hr : 0 < r) (n : ℕ) :
    natStableSubspace S (fun k ↦ scaleCLE r⁻¹ (inv_ne_zero hr.ne') (B k)) 1 n =
      natStableSubspace S B r n := by
  ext v; simp only [mem_natStableSubspace_iff, one_zpow, one_smul, natCocycle_scaleCLE, inv_zpow,
    ← zpow_neg]

/-- One-step invariance `B_n (S_r(n)) = S_r(n + 1)` for `r > 0`. -/
theorem map_natStableSubspace (S : ℕ → ModuleNorm ℝ X) (B : ℕ → (X ≃L[ℝ] X))
    {r : ℝ} (hr : 0 < r) (n : ℕ) :
    Submodule.map (B n : X →ₗ[ℝ] X) (natStableSubspace S B r n) =
      natStableSubspace S B r (n + 1) := by
  ext w; rw [Submodule.mem_map, mem_natStableSubspace_pos_iff hr]; constructor
  · rintro ⟨v, hv, rfl⟩; obtain ⟨C, hC⟩ := (mem_natStableSubspace_pos_iff hr).mp hv
    refine ⟨r * C, fun m hm ↦ ?_⟩
    have hcoc : natCocycle B m (n + 1) ((B n : X →ₗ[ℝ] X) v) = natCocycle B m n v := by
      change natCocycle B m (n + 1) (B n v) = _
      rw [← natCocycle_add_one_self B n, natCocycle_comp_apply]
    rw [hcoc, show -((m : ℤ) - ((n + 1 : ℕ) : ℤ)) = 1 + (-((m : ℤ) - (n : ℤ))) by omega,
      zpow_add₀ hr.ne', zpow_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC m (by omega)) hr.le
  · intro ⟨C, hC⟩; refine ⟨(B n).symm w, (mem_natStableSubspace_pos_iff hr).mpr
      ⟨max (S n ((B n).symm w)) (r⁻¹ * C), fun m hm ↦ ?_⟩, by simp⟩
    rcases eq_or_lt_of_le hm with rfl | hlt
    · simp
    · rw [← natCocycle_add_one_right B m n w,
        show -((m : ℤ) - (n : ℤ)) = -1 + (-((m : ℤ) - ((n + 1 : ℕ) : ℤ))) by omega,
        zpow_add₀ hr.ne', zpow_neg_one, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hC m hlt) (inv_nonneg.mpr hr.le)).trans (le_max_right _ _)

/-- Two-parameter cocycle invariance `natCocycle B m n (S_r(n)) = S_r(m)` for `r > 0`. -/
theorem map_natStableSubspace_natCocycle (S : ℕ → ModuleNorm ℝ X) (B : ℕ → (X ≃L[ℝ] X))
    {r : ℝ} (hr : 0 < r) (m n : ℕ) :
    Submodule.map (natCocycle B m n : X →ₗ[ℝ] X) (natStableSubspace S B r n) =
      natStableSubspace S B r m := by
  have h0 : ∀ k : ℕ, Submodule.map (natCocycle B k 0 : X →ₗ[ℝ] X) (natStableSubspace S B r 0) =
      natStableSubspace S B r k := Nat.rec (by rw [natCocycle_self]; exact Submodule.map_id _)
    fun k ih ↦ by rw [show (natCocycle B (k + 1) 0 : X →ₗ[ℝ] X) =
      (B k : X →ₗ[ℝ] X).comp (natCocycle B k 0 : X →ₗ[ℝ] X) by
        ext x; exact natCocycle_add_one_left B k 0 x,
      Submodule.map_comp, ih, map_natStableSubspace S B hr k]
  rw [← h0 n, ← h0 m, ← Submodule.map_comp,
    show (natCocycle B m n : X →ₗ[ℝ] X).comp (natCocycle B n 0 : X →ₗ[ℝ] X) =
      (natCocycle B m 0 : X →ₗ[ℝ] X) by ext x; exact natCocycle_comp_apply B m n 0 x]

/-- Time-independence of `Module.finrank ℝ (natStableSubspace S B r n)` for `r > 0`. -/
theorem finrank_natStableSubspace_eq (S : ℕ → ModuleNorm ℝ X) (B : ℕ → (X ≃L[ℝ] X))
    {r : ℝ} (hr : 0 < r) (n : ℕ) :
    Module.finrank ℝ (natStableSubspace S B r n) = Module.finrank ℝ (natStableSubspace S B r 0) :=
  map_natStableSubspace_natCocycle S B hr n 0 ▸
    ((natStableSubspace S B r 0).equivMapOfInjective (natCocycle B n 0 : X →ₗ[ℝ] X)
      (natCocycle B n 0).injective).symm.finrank_eq

/-- Monotonicity of `natStableSubspace S B r n` in the radial weight `0 < r₁ ≤ r₂`. -/
theorem natStableSubspace_mono (S : ℕ → ModuleNorm ℝ X) (B : ℕ → (X ≃L[ℝ] X))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) (n : ℕ) :
    natStableSubspace S B r₁ n ≤ natStableSubspace S B r₂ n := fun v hv ↦ by
  obtain ⟨C, hC⟩ := (mem_natStableSubspace_pos_iff hr₁).mp hv
  refine (mem_natStableSubspace_pos_iff (hr₁.trans_le hle)).mpr ⟨C, fun m hm ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hzle : r₂ ^ (-(((n + d : ℕ) : ℤ) - (n : ℤ))) ≤ r₁ ^ (-(((n + d : ℕ) : ℤ) - (n : ℤ))) := by
    rw [show -(((n + d : ℕ) : ℤ) - (n : ℤ)) = -(d : ℤ) by omega,
      zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos hr₁ d) (pow_le_pow_left₀ hr₁.le hle d)
  exact (mul_le_mul_of_nonneg_right hzle ((S (n + d)).apply_nonneg _)).trans (hC (n + d) hm)

private lemma idempotent_apply {P₀ : X →L[ℝ] X} (h : IsIdempotentElem P₀) (x : X) :
    P₀ (P₀ x) = P₀ x := DFunLike.congr_fun h x

private lemma hasNatStrongExpDichotomy_of_notMem {S : ℕ → ModuleNorm ℝ X} {B : ℕ → (X ≃L[ℝ] X)}
    {r : ℝ} (hr : 0 < r) (hnot : r ∉ natExpDichotomySpectrum S B) :
    HasNatStrongExpDichotomy S (fun k ↦ scaleCLE r⁻¹ (inv_ne_zero hr.ne') (B k)) := by
  by_contra h; exact hnot (mem_natExpDichotomySpectrum_iff.mpr ⟨hr, h⟩)

/-- Under a strong exponential dichotomy on `ℕ`, `range (P n) = natStableSubspace S B 1 n`. -/
theorem range_proj_eq_natStableSubspace_one {S : ℕ → ModuleNorm ℝ X} {B : ℕ → (X ≃L[ℝ] X)}
    {P : ℕ → (X →L[ℝ] X)} {K a lam : ℝ}
    (hdich : HasNatStrongExpDichotomyWith S B P K a lam) (n : ℕ) :
    LinearMap.range (P n : X →ₗ[ℝ] X) = natStableSubspace S B 1 n := by
  obtain ⟨hK, hlam, _, hIdem, hInter, hDecay, _⟩ := hasNatStrongExpDichotomyWith_iff.mp hdich
  have hsub : ∀ x : X, ∃ C : ℝ, ∀ m : ℕ, n ≤ m → S m (natCocycle B m n (P n x)) ≤ C := fun x ↦
    ⟨K * S n x, fun m hm ↦ ((hDecay m n hm).1 x).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (by linarith) (sub_nonneg.mpr (Nat.cast_le.mpr hm)))) hK.le)
      ((S n).apply_nonneg x)).trans_eq (by ring))⟩
  ext v; rw [LinearMap.mem_range, mem_natStableSubspace_one_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ hsub x, fun ⟨C, hC⟩ ↦ ?_⟩
  obtain ⟨Cp, hCp⟩ := hsub v
  let Q : ℕ → (X →L[ℝ] X) := fun k ↦ ContinuousLinearMap.id ℝ X - P k; let q : X := Q n v
  have hSn_le : ∀ k : ℕ, S n q ≤ (K * (C + Cp)) * (Real.exp (-lam)) ^ k := fun k ↦ by
    have hm : n ≤ n + k := Nat.le_add_right n k
    have hq_bd : S (n + k) (natCocycle B (n + k) n q) ≤ C + Cp := by
      rw [show natCocycle B (n + k) n q =
        natCocycle B (n + k) n v - natCocycle B (n + k) n (P n v) by simp [q, Q, map_sub]]
      exact ((S (n + k)).apply_sub_le _ _).trans (add_le_add (hC _ hm) (hCp _ hm))
    have hbwd := (hDecay (n + k) n hm).2 (natCocycle B (n + k) n q)
    rw [← natCocycle_id_sub_proj_apply hInter (n + k) n q,
      show Q n q = q by simp [q, Q, idempotent_apply (hIdem n) v], natCocycle_comp_apply,
      natCocycle_self, ContinuousLinearEquiv.refl_apply,
      show Real.exp (-lam * (((n + k : ℕ) : ℝ) - (n : ℝ))) = (Real.exp (-lam)) ^ k by
        rw [show ((n + k : ℕ) : ℝ) - (n : ℝ) = (k : ℝ) by push_cast; ring,
          mul_comm, Real.exp_nat_mul]] at hbwd
    exact hbwd.trans ((mul_le_mul_of_nonneg_left hq_bd (by positivity)).trans_eq (by ring))
  have htend : Tendsto (fun k : ℕ ↦ (K * (C + Cp)) * (Real.exp (-lam)) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))).const_mul (K * (C + Cp))
  exact ⟨v, (sub_eq_zero.mp (((S n).apply_eq_zero_iff).mp
    (le_antisymm (ge_of_tendsto htend (Eventually.of_forall hSn_le)) ((S n).apply_nonneg q)))).symm⟩

/-- Rescaled projection range formula `range (P n) = natStableSubspace S B r n` (`r > 0`). -/
theorem range_proj_eq_natStableSubspace {S : ℕ → ModuleNorm ℝ X} {B : ℕ → (X ≃L[ℝ] X)}
    {P : ℕ → (X →L[ℝ] X)} {r K a lam : ℝ} (hr : 0 < r)
    (hdich : HasNatStrongExpDichotomyWith S (fun k ↦ scaleCLE r⁻¹ (inv_ne_zero hr.ne') (B k))
      P K a lam) (n : ℕ) : LinearMap.range (P n : X →ₗ[ℝ] X) = natStableSubspace S B r n :=
  (range_proj_eq_natStableSubspace_one hdich n).trans (natStableSubspace_scaleCLE S B hr n)

private lemma isClosed_range_of_isIdempotentElem {P₀ : X →L[ℝ] X} (hP₀ : IsIdempotentElem P₀) :
    IsClosed (LinearMap.range (P₀ : X →ₗ[ℝ] X) : Set X) := by
  have heq : (LinearMap.range (P₀ : X →ₗ[ℝ] X) : Set X) =
      (ContinuousLinearMap.id ℝ X - P₀) ⁻¹' {0} := Set.ext fun x ↦ by
    simp only [SetLike.mem_coe, LinearMap.mem_range, mem_preimage, mem_singleton_iff,
      sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ (idempotent_apply hP₀ y).symm, fun hx ↦ ⟨x, hx.symm⟩⟩
  exact heq ▸ isClosed_singleton.preimage (ContinuousLinearMap.id ℝ X - P₀).continuous

/-- Outside `natExpDichotomySpectrum S B`, `natStableSubspace S B r n` (`r > 0`) is closed. -/
theorem isClosed_natStableSubspace {S : ℕ → ModuleNorm ℝ X} {B : ℕ → (X ≃L[ℝ] X)}
    {r : ℝ} (hr : 0 < r) (hnot : r ∉ natExpDichotomySpectrum S B) (n : ℕ) :
    IsClosed (natStableSubspace S B r n : Set X) := by
  obtain ⟨P, K, a, lam, hdich⟩ :=
    hasNatStrongExpDichotomy_iff.mp (hasNatStrongExpDichotomy_of_notMem hr hnot)
  exact range_proj_eq_natStableSubspace hr hdich n ▸
    isClosed_range_of_isIdempotentElem ((hasNatStrongExpDichotomyWith_iff.mp hdich).2.2.2.1 n)

/-! ### 2. Projection freedom, resolvent regimes, and spectral-gap invariance -/

private lemma hasNatStrongExpDichotomyWith_of_decay {S : ℕ → ModuleNorm ℝ X}
    {B : ℕ → (X ≃L[ℝ] X)} (hbg : HasNatExpGrowth S B) {P : ℕ → (X →L[ℝ] X)} {K lam : ℝ}
    (hK : 0 < K) (hlam : 0 < lam) (hIdem : ∀ n, IsIdempotentElem (P n))
    (hInter : ∀ n, (B n : X →L[ℝ] X).comp (P n) = (P (n + 1)).comp (B n : X →L[ℝ] X))
    (hDecay : ∀ m n : ℕ, n ≤ m →
      (∀ x : X, S m (natCocycle B m n (P n x)) ≤
        K * Real.exp (-lam * ((m : ℝ) - (n : ℝ))) * S n x) ∧
      (∀ x : X, S n (natCocycle B n m ((ContinuousLinearMap.id ℝ X - P m) x)) ≤
        K * Real.exp (-lam * ((m : ℝ) - (n : ℝ))) * S m x)) :
    HasNatStrongExpDichotomyWith S B P (max K (hasNatExpGrowth_iff.mp hbg).choose)
      (max (hasNatExpGrowth_iff.mp hbg).choose_spec.choose lam) lam := by
  set Kb := (hasNatExpGrowth_iff.mp hbg).choose
  set ab := (hasNatExpGrowth_iff.mp hbg).choose_spec.choose
  obtain ⟨_, _, hEst⟩ :=
    hasNatExpGrowthWith_iff.mp (hasNatExpGrowth_iff.mp hbg).choose_spec.choose_spec
  have hK' : 0 < max K Kb := lt_max_of_lt_left hK
  refine hasNatStrongExpDichotomyWith_iff.mpr ⟨hK', hlam, le_max_right _ _, hIdem, hInter,
    fun m n hnm ↦ ⟨fun x ↦ ((hDecay m n hnm).1 x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le) ((S n).apply_nonneg x)),
      fun x ↦ ((hDecay m n hnm).2 x).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
        ((S m).apply_nonneg x))⟩, fun m n hnm ↦ ?_⟩
  have hexp : Kb * Real.exp (ab * ((m : ℝ) - (n : ℝ))) ≤
      max K Kb * Real.exp (max ab lam * ((m : ℝ) - (n : ℝ))) :=
    mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (sub_nonneg.mpr (Nat.cast_le.mpr hnm)))) (Real.exp_pos _).le hK'.le
  exact ⟨fun x ↦ ((hEst m n hnm).1 x).trans
      (mul_le_mul_of_nonneg_right hexp ((S n).apply_nonneg x)),
    fun x ↦ ((hEst m n hnm).2 x).trans
      (mul_le_mul_of_nonneg_right hexp ((S m).apply_nonneg x))⟩

/-- Under `(S 0).IsEquivToNorm` and `HasNatStrongExpDichotomyWith S B P K a lam`, intertwining
idempotents `P'` yield a strong exponential dichotomy iff `range (P 0) = range (P' 0)`. -/
theorem hasNatStrongExpDichotomy_proj_iff_range_zero_eq {S : ℕ → ModuleNorm ℝ X}
    (hS0 : (S 0).IsEquivToNorm) {B : ℕ → (X ≃L[ℝ] X)} {P P' : ℕ → (X →L[ℝ] X)} {K a lam : ℝ}
    (hdich : HasNatStrongExpDichotomyWith S B P K a lam) (hIdem' : ∀ n, IsIdempotentElem (P' n))
    (hInter' : ∀ n, (B n : X →L[ℝ] X).comp (P' n) = (P' (n + 1)).comp (B n : X →L[ℝ] X)) :
    (∃ K' a' lam' : ℝ, HasNatStrongExpDichotomyWith S B P' K' a' lam') ↔
      LinearMap.range (P 0 : X →ₗ[ℝ] X) = LinearMap.range (P' 0 : X →ₗ[ℝ] X) := by
  refine ⟨fun ⟨_, _, _, hdich'⟩ ↦ by
    rw [range_proj_eq_natStableSubspace_one hdich 0, range_proj_eq_natStableSubspace_one hdich' 0],
    fun hrange ↦ ?_⟩
  have hbg := (hasNatStrongExpDichotomy_iff.mpr ⟨P, K, a, lam, hdich⟩).hasNatExpGrowth
  obtain ⟨hK, hlam, _, hIdem, hInter, hDecay, _⟩ := hasNatStrongExpDichotomyWith_iff.mp hdich
  obtain ⟨c₁, hc₁, c₂, hc₂, hbd₀⟩ := ModuleNorm.isEquivToNorm_iff.mp hS0
  let D₀ : X →L[ℝ] X := P 0 - P' 0; let Q : ℕ → (X →L[ℝ] X) := fun k ↦ .id ℝ X - P k
  have hPP' : ∀ x : X, P 0 (P' 0 x) = P' 0 x := fun x ↦
    let ⟨y, hy⟩ : P' 0 x ∈ LinearMap.range (P 0 : X →ₗ[ℝ] X) := hrange ▸ ⟨x, rfl⟩
    (congrArg (P 0) hy).symm.trans ((idempotent_apply (hIdem 0) y).trans hy)
  have hP'P : ∀ x : X, P' 0 (P 0 x) = P 0 x := fun x ↦
    let ⟨y, hy⟩ : P 0 x ∈ LinearMap.range (P' 0 : X →ₗ[ℝ] X) := hrange ▸ ⟨x, rfl⟩
    (congrArg (P' 0) hy).symm.trans ((idempotent_apply (hIdem' 0) y).trans hy)
  let L : ℝ := c₂ * ‖D₀‖ / c₁; have hL_nn : 0 ≤ L := by positivity
  have hD₀_bd : ∀ u : X, S 0 (D₀ u) ≤ L * S 0 u := fun u ↦
    (((hbd₀ (D₀ u)).2).trans (mul_le_mul_of_nonneg_left (D₀.le_opNorm u) hc₂.le)).trans
      ((by dsimp [L]; field_simp [hc₁.ne'] : c₂ * (‖D₀‖ * ‖u‖) = L * (c₁ * ‖u‖)).trans_le
        (mul_le_mul_of_nonneg_left (hbd₀ u).1 hL_nn))
  have hDiff : ∀ (n m : ℕ) (v : X), S n (natCocycle B n m ((P m - P' m) v)) ≤
      K ^ 2 * L * Real.exp (-lam * ((n : ℝ) + (m : ℝ))) * S m v := fun n m v ↦ by
    let u : X := natCocycle B 0 m v
    have h1 : S n (natCocycle B n 0 (D₀ u)) ≤
        K * Real.exp (-lam * (n : ℝ)) * S 0 (D₀ (Q 0 u)) := by
      rw [show D₀ (Q 0 u) = D₀ u by simp [D₀, Q, map_sub, idempotent_apply (hIdem 0) u, hP'P u]]
      nth_rw 1 [← (by simp [D₀, map_sub, idempotent_apply (hIdem 0) u, hPP' u] : P 0 (D₀ u) = D₀ u)]
      simpa using (hDecay n 0 (Nat.zero_le n)).1 (D₀ u)
    have h2 : S 0 (Q 0 u) ≤ K * Real.exp (-lam * (m : ℝ)) * S m v := by
      rw [show Q 0 u = natCocycle B 0 m (Q m v) by
        rw [← (by simp [u] : natCocycle B m 0 u = v), ← natCocycle_id_sub_proj_apply hInter m 0 u,
          natCocycle_comp_apply, natCocycle_self, ContinuousLinearEquiv.refl_apply]]
      simpa [Q] using (hDecay m 0 (Nat.zero_le m)).2 v
    rw [show natCocycle B n m ((P m - P' m) v) = natCocycle B n 0 (D₀ u) by
      simp only [sub_apply, D₀, map_sub, u, ← natCocycle_proj_apply hInter 0 m v,
        ← natCocycle_proj_apply hInter' 0 m v, natCocycle_comp_apply]]
    exact (h1.trans (mul_le_mul_of_nonneg_left ((hD₀_bd (Q 0 u)).trans
      (mul_le_mul_of_nonneg_left h2 hL_nn)) (by positivity))).trans_eq
      (by rw [show -lam * ((n : ℝ) + (m : ℝ)) = -lam * (n : ℝ) + -lam * (m : ℝ) by ring,
        Real.exp_add]; ring)
  refine ⟨_, _, lam, hasNatStrongExpDichotomyWith_of_decay hbg (K := K + K ^ 2 * L)
    (by positivity) hlam hIdem' hInter' fun m n hnm ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · have hexp : Real.exp (-lam * ((m : ℝ) + (n : ℝ))) ≤ Real.exp (-lam * ((m : ℝ) - (n : ℝ))) :=
      Real.exp_le_exp.mpr (by have := Nat.cast_nonneg (α := ℝ) n; nlinarith)
    rw [show natCocycle B m n (P' n x) =
      natCocycle B m n (P n x) - natCocycle B m n ((P n - P' n) x) by simp [map_sub]]
    exact (((S m).apply_sub_le _ _).trans (add_le_add ((hDecay m n hnm).1 x) (hDiff m n x))).trans
      ((by gcongr : _ ≤ K * Real.exp (-lam * ((m : ℝ) - (n : ℝ))) * S n x +
        K ^ 2 * L * Real.exp (-lam * ((m : ℝ) - (n : ℝ))) * S n x).trans_eq (by ring))
  · have hexp : Real.exp (-lam * ((n : ℝ) + (m : ℝ))) ≤ Real.exp (-lam * ((m : ℝ) - (n : ℝ))) :=
      Real.exp_le_exp.mpr (by have := Nat.cast_nonneg (α := ℝ) n; nlinarith)
    rw [show (ContinuousLinearMap.id ℝ X - P' m) x = Q m x + (P m - P' m) x by simp [Q], map_add]
    exact (((S n).apply_add_le _ _).trans (add_le_add ((hDecay m n hnm).2 x) (hDiff n m x))).trans
      ((by gcongr : _ ≤ K * Real.exp (-lam * ((m : ℝ) - (n : ℝ))) * S m x +
        K ^ 2 * L * Real.exp (-lam * ((m : ℝ) - (n : ℝ))) * S m x).trans_eq (by ring))

/-- Conjugation `propagateNatProj B P₀ n = natCocycle B n 0 ∘ P₀ ∘ natCocycle B 0 n`. -/
def propagateNatProj (B : ℕ → (X ≃L[ℝ] X)) (P₀ : X →L[ℝ] X) (n : ℕ) : X →L[ℝ] X :=
  ((natCocycle B n 0 : X →L[ℝ] X).comp P₀).comp (natCocycle B 0 n : X →L[ℝ] X)

lemma propagateNatProj_def (B : ℕ → (X ≃L[ℝ] X)) (P₀ : X →L[ℝ] X) (n : ℕ) :
    propagateNatProj B P₀ n =
      ((natCocycle B n 0 : X →L[ℝ] X).comp P₀).comp (natCocycle B 0 n : X →L[ℝ] X) := by rfl

@[simp] lemma propagateNatProj_apply (B : ℕ → (X ≃L[ℝ] X)) (P₀ : X →L[ℝ] X) (n : ℕ) (x : X) :
    propagateNatProj B P₀ n x = natCocycle B n 0 (P₀ (natCocycle B 0 n x)) := by rfl

@[simp] lemma propagateNatProj_zero (B : ℕ → (X ≃L[ℝ] X)) (P₀ : X →L[ℝ] X) :
    propagateNatProj B P₀ 0 = P₀ := by ext x; simp

lemma propagateNatProj_scaleCLE (c : ℝ) (hc : c ≠ 0) (B : ℕ → (X ≃L[ℝ] X)) (P₀ : X →L[ℝ] X) :
    propagateNatProj (fun k ↦ scaleCLE c hc (B k)) P₀ = propagateNatProj B P₀ := by
  funext n; ext x; simp only [propagateNatProj_apply, natCocycle_scaleCLE, Nat.cast_zero, sub_zero,
    zero_sub, map_smul, smul_smul, ← zpow_add₀ hc, neg_add_cancel, zpow_zero, one_smul]

lemma isIdempotentElem_propagateNatProj (B : ℕ → (X ≃L[ℝ] X)) {P₀ : X →L[ℝ] X}
    (hP₀ : IsIdempotentElem P₀) (n : ℕ) : IsIdempotentElem (propagateNatProj B P₀ n) := by
  ext x; simp only [mul_apply_eq_comp, propagateNatProj_apply]
  rw [natCocycle_comp_apply, natCocycle_self, ContinuousLinearEquiv.refl_apply,
    idempotent_apply hP₀]

lemma comp_propagateNatProj (B : ℕ → (X ≃L[ℝ] X)) (P₀ : X →L[ℝ] X) (n : ℕ) :
    (B n : X →L[ℝ] X).comp (propagateNatProj B P₀ n) =
      (propagateNatProj B P₀ (n + 1)).comp (B n : X →L[ℝ] X) := by
  ext x; simp [natCocycle_add_one_right]

/-- Propagating a continuous idempotent `P₀'` with `range P₀' = range (P 0)` gives a dichotomy. -/
theorem hasNatStrongExpDichotomy_of_proj_zero {S : ℕ → ModuleNorm ℝ X}
    (hS0 : (S 0).IsEquivToNorm) {B : ℕ → (X ≃L[ℝ] X)} {P : ℕ → (X →L[ℝ] X)} {P₀' : X →L[ℝ] X}
    {K a lam : ℝ} (hdich : HasNatStrongExpDichotomyWith S B P K a lam)
    (hIdem₀ : IsIdempotentElem P₀')
    (hrange : LinearMap.range (P₀' : X →ₗ[ℝ] X) = LinearMap.range (P 0 : X →ₗ[ℝ] X)) :
    ∃ K' a' lam' : ℝ, HasNatStrongExpDichotomyWith S B (propagateNatProj B P₀') K' a' lam' :=
  (hasNatStrongExpDichotomy_proj_iff_range_zero_eq hS0 hdich
    (isIdempotentElem_propagateNatProj B hIdem₀) (comp_propagateNatProj B P₀')).mpr
    (by rw [propagateNatProj_zero, hrange])

/-- Outside `natExpDichotomySpectrum`, propagating `P₀'` (`range P₀' = S_r(0)`) gives dichotomy. -/
theorem hasNatStrongExpDichotomy_propagateNatProj_of_notMem {S : ℕ → ModuleNorm ℝ X}
    (hS0 : (S 0).IsEquivToNorm) {B : ℕ → (X ≃L[ℝ] X)} {r : ℝ} (hr : 0 < r)
    (hnot : r ∉ natExpDichotomySpectrum S B) {P₀' : X →L[ℝ] X} (hIdem₀ : IsIdempotentElem P₀')
    (hrange : LinearMap.range (P₀' : X →ₗ[ℝ] X) = natStableSubspace S B r 0) :
    ∃ K' a' lam' : ℝ, HasNatStrongExpDichotomyWith S
      (fun k ↦ scaleCLE r⁻¹ (inv_ne_zero hr.ne') (B k)) (propagateNatProj B P₀') K' a' lam' := by
  obtain ⟨P, K, a, lam, hdich⟩ :=
    hasNatStrongExpDichotomy_iff.mp (hasNatStrongExpDichotomy_of_notMem hr hnot)
  rw [← propagateNatProj_scaleCLE r⁻¹ (inv_ne_zero hr.ne') B P₀']
  exact hasNatStrongExpDichotomy_of_proj_zero hS0 hdich hIdem₀
    (hrange.trans (range_proj_eq_natStableSubspace hr hdich 0).symm)

/-- Continuous linear projection onto `E` along `Y` (`IsCompl E Y`) in finite dimensions. -/
noncomputable def complProjCLM [FiniteDimensional ℝ X] (E Y : Submodule ℝ X)
    (hEY : IsCompl E Y) : X →L[ℝ] X := (E.projection Y hEY).toContinuousLinearMap

lemma isIdempotentElem_complProjCLM [FiniteDimensional ℝ X] (E Y : Submodule ℝ X)
    (hEY : IsCompl E Y) : IsIdempotentElem (complProjCLM E Y hEY) := by
  ext x; exact E.projection_apply_of_mem_left hEY (E.projection_apply_mem hEY x)

@[simp] lemma range_complProjCLM [FiniteDimensional ℝ X] (E Y : Submodule ℝ X) (hEY : IsCompl E Y) :
    LinearMap.range (complProjCLM E Y hEY : X →ₗ[ℝ] X) = E :=
  Submodule.ext fun x ↦ ⟨fun ⟨y, hy⟩ ↦ hy ▸ E.projection_apply_mem hEY y,
    fun hx ↦ ⟨x, E.projection_apply_of_mem_left hEY hx⟩⟩

@[simp] lemma ker_complProjCLM [FiniteDimensional ℝ X] (E Y : Submodule ℝ X) (hEY : IsCompl E Y) :
    LinearMap.ker (complProjCLM E Y hEY : X →ₗ[ℝ] X) = Y :=
  Submodule.ext fun _ ↦ E.projection_apply_eq_zero_iff hEY

/-- Propagating `complProjCLM` along any complement `Y` of `range (P 0)` yields a dichotomy. -/
theorem hasNatStrongExpDichotomy_of_isCompl [FiniteDimensional ℝ X]
    {S : ℕ → ModuleNorm ℝ X} {B : ℕ → (X ≃L[ℝ] X)} {P : ℕ → (X →L[ℝ] X)} {K a lam : ℝ}
    (hdich : HasNatStrongExpDichotomyWith S B P K a lam) {Y : Submodule ℝ X}
    (hY : IsCompl (LinearMap.range (P 0 : X →ₗ[ℝ] X)) Y) :
    ∃ K' a' lam' : ℝ, HasNatStrongExpDichotomyWith S B
      (propagateNatProj B (complProjCLM (LinearMap.range (P 0 : X →ₗ[ℝ] X)) Y hY)) K' a' lam' :=
  hasNatStrongExpDichotomy_of_proj_zero (S 0).isEquivToNorm_of_finiteDimensional hdich
    (isIdempotentElem_complProjCLM _ Y hY) (range_complProjCLM _ Y hY)

private lemma ratio_zpow_eq_exp {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) {m n : ℕ} (hnm : n ≤ m) :
    (r₁ / r₂) ^ ((m : ℤ) - (n : ℤ)) =
      Real.exp ((Real.log r₁ - Real.log r₂) * ((m : ℝ) - (n : ℝ))) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [show ((n + d : ℕ) : ℤ) - (n : ℤ) = (d : ℤ) by omega,
    show ((n + d : ℕ) : ℝ) - (n : ℝ) = (d : ℝ) by push_cast; ring, zpow_natCast,
    ← Real.exp_log (div_pos hr₁ hr₂), Real.log_div hr₁.ne' hr₂.ne', mul_comm, Real.exp_nat_mul]

private lemma ratio_zpow_rev_eq_exp {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) {m n : ℕ}
    (hnm : n ≤ m) : (r₁ / r₂) ^ ((n : ℤ) - (m : ℤ)) =
      Real.exp ((Real.log r₂ - Real.log r₁) * ((m : ℝ) - (n : ℝ))) := by
  rw [show (n : ℤ) - (m : ℤ) = -((m : ℤ) - (n : ℤ)) by omega, zpow_neg, ← inv_zpow, inv_div]
  exact ratio_zpow_eq_exp hr₂ hr₁ hnm

private lemma exp_mul_le {Y Z K₀ K μ ν₀ ν : ℝ} {m n : ℕ} (hnm : n ≤ m) (hZ : 0 ≤ Z)
    (hK : 0 ≤ K) (hK₀ : K₀ ≤ K) (hμ : μ + ν₀ ≤ ν)
    (h : Y ≤ K₀ * Real.exp (ν₀ * ((m : ℝ) - (n : ℝ))) * Z) :
    Real.exp (μ * ((m : ℝ) - (n : ℝ))) * Y ≤ K * Real.exp (ν * ((m : ℝ) - (n : ℝ))) * Z :=
  ((mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq
    (by rw [add_mul, Real.exp_add]; ring)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hK₀ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hμ
        (sub_nonneg.mpr (Nat.cast_le.mpr hnm)))) (Real.exp_pos _).le hK) hZ)

private lemma apply_natCocycle_scaleCLE_ratio (S : ℕ → ModuleNorm ℝ X) (B : ℕ → (X ≃L[ℝ] X))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (p q : ℕ) (x : X) :
    S p (natCocycle (fun k ↦ scaleCLE r₁⁻¹ (inv_ne_zero hr₁.ne') (B k)) p q x) = (r₂ / r₁) ^
      ((p : ℤ) - (q : ℤ)) * S p (natCocycle (fun k ↦ scaleCLE r₂⁻¹ (inv_ne_zero hr₂.ne') (B k))
        p q x) := by
  rw [show natCocycle (fun k ↦ scaleCLE r₁⁻¹ (inv_ne_zero hr₁.ne') (B k)) p q x =
      (r₂ / r₁) ^ ((p : ℤ) - (q : ℤ)) •
        natCocycle (fun k ↦ scaleCLE r₂⁻¹ (inv_ne_zero hr₂.ne') (B k)) p q x by
    rw [natCocycle_scaleCLE, natCocycle_scaleCLE, smul_smul]; congr 1
    rw [div_eq_mul_inv, mul_zpow, inv_zpow, inv_zpow, mul_comm (r₂ ^ _)]
    exact (mul_inv_cancel_right₀ (zpow_ne_zero _ hr₂.ne') _).symm,
    (S p).apply_smul, Real.norm_of_nonneg (zpow_nonneg (div_pos hr₂ hr₁).le _)]

private lemma intertwine_scaleCLE {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    {B : ℕ → (X ≃L[ℝ] X)} {P : ℕ → (X →L[ℝ] X)}
    (h : ∀ n, (scaleCLE c₁ hc₁ (B n) : X →L[ℝ] X).comp (P n) =
      (P (n + 1)).comp (scaleCLE c₁ hc₁ (B n) : X →L[ℝ] X)) (n : ℕ) :
    (scaleCLE c₂ hc₂ (B n) : X →L[ℝ] X).comp (P n) =
      (P (n + 1)).comp (scaleCLE c₂ hc₂ (B n) : X →L[ℝ] X) := by
  ext x; have hx := DFunLike.congr_fun (h n) x
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, scaleCLE_apply,
    map_smul] at hx ⊢
  simpa [smul_smul, mul_assoc, inv_mul_cancel₀ hc₁] using congrArg ((c₂ * c₁⁻¹) • ·) hx

/-- Scaling `B` by `c ≠ 0` preserves bounded exponential growth `HasNatExpGrowth` on `ℕ`. -/
theorem hasNatExpGrowth_scaleCLE {S : ℕ → ModuleNorm ℝ X} (c : ℝ) (hc : c ≠ 0)
    {B : ℕ → (X ≃L[ℝ] X)} (hbg : HasNatExpGrowth S B) :
    HasNatExpGrowth S (fun k ↦ scaleCLE c hc (B k)) := by
  obtain ⟨K, a, hbg'⟩ := hasNatExpGrowth_iff.mp hbg
  obtain ⟨hK, ha, hEst⟩ := hasNatExpGrowthWith_iff.mp hbg'
  have hc0 : 0 < |c| := abs_pos.mpr hc
  refine hasNatExpGrowth_iff.mpr ⟨K, a + |Real.log (|c|)|, hasNatExpGrowthWith_iff.mpr
    ⟨hK, by positivity, fun m n hnm ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩⟩⟩
  · rw [natCocycle_scaleCLE, (S m).apply_smul, Real.norm_eq_abs, abs_zpow,
      show |c| ^ ((m : ℤ) - (n : ℤ)) = Real.exp (Real.log (|c|) * ((m : ℝ) - (n : ℝ))) by
        simpa using ratio_zpow_eq_exp hc0 zero_lt_one hnm]
    exact exp_mul_le hnm ((S n).apply_nonneg x) hK.le le_rfl
      (by linarith [le_abs_self (Real.log (|c|))]) ((hEst m n hnm).1 x)
  · rw [natCocycle_scaleCLE, (S n).apply_smul, Real.norm_eq_abs, abs_zpow,
      show |c| ^ ((n : ℤ) - (m : ℤ)) = Real.exp (-Real.log (|c|) * ((m : ℝ) - (n : ℝ))) by
        simpa using ratio_zpow_rev_eq_exp hc0 zero_lt_one hnm]
    exact exp_mul_le hnm ((S m).apply_nonneg x) hK.le le_rfl
      (by linarith [neg_le_abs (Real.log (|c|))]) ((hEst m n hnm).2 x)

private lemma hasNatExpGrowth_of_notMem {S : ℕ → ModuleNorm ℝ X} {B : ℕ → (X ≃L[ℝ] X)}
    {r : ℝ} (hr : 0 < r) (hnot : r ∉ natExpDichotomySpectrum S B) : HasNatExpGrowth S B := by
  have hscale := hasNatExpGrowth_scaleCLE r hr.ne'
    (hasNatStrongExpDichotomy_of_notMem hr hnot).hasNatExpGrowth
  rwa [show (fun k ↦ scaleCLE r hr.ne' (scaleCLE r⁻¹ (inv_ne_zero hr.ne') (B k))) = B by
    funext k; ext x; simp [smul_smul, mul_inv_cancel₀ hr.ne']] at hscale

/-- Under `HasNatExpGrowthWith S B K a`, every `r > exp a` is resolvent with `S_r(n) = ⊤`. -/
theorem notMem_natExpDichotomySpectrum_of_exp_lt {S : ℕ → ModuleNorm ℝ X} {B : ℕ → (X ≃L[ℝ] X)}
    {K a r : ℝ} (hbg : HasNatExpGrowthWith S B K a) (hr : Real.exp a < r) :
    r ∉ natExpDichotomySpectrum S B ∧ ∀ n : ℕ, natStableSubspace S B r n = ⊤ := by
  obtain ⟨hK, _, hEst⟩ := hasNatExpGrowthWith_iff.mp hbg
  have hr0 : 0 < r := (Real.exp_pos a).trans hr
  have hdich := hasNatStrongExpDichotomyWith_of_decay
    (hasNatExpGrowth_scaleCLE r⁻¹ (inv_ne_zero hr0.ne') (hasNatExpGrowth_iff.mpr ⟨K, a, hbg⟩)) hK
    (sub_pos.mpr ((Real.lt_log_iff_exp_lt hr0).mpr hr))
    (P := fun _ ↦ ContinuousLinearMap.id ℝ X) (fun _ ↦ by ext x; rfl) (fun _ ↦ by ext x; rfl)
    (lam := Real.log r - a) fun m n hnm ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · exact ⟨fun hmem ↦ (mem_natExpDichotomySpectrum_iff.mp hmem).2
      (hasNatStrongExpDichotomy_iff.mpr ⟨_, _, _, _, hdich⟩),
      fun n ↦ (range_proj_eq_natStableSubspace hr0 hdich n).symm.trans LinearMap.range_id⟩
  · rw [ContinuousLinearMap.id_apply, natCocycle_scaleCLE, (S m).apply_smul,
      Real.norm_of_nonneg (zpow_nonneg (inv_nonneg.mpr hr0.le) _),
      show (r⁻¹) ^ ((m : ℤ) - (n : ℤ)) = Real.exp (-Real.log r * ((m : ℝ) - (n : ℝ))) by
        simpa [one_div] using ratio_zpow_eq_exp zero_lt_one hr0 hnm]
    exact exp_mul_le hnm ((S n).apply_nonneg x) hK.le le_rfl (by linarith) ((hEst m n hnm).1 x)
  · simp only [sub_self, zero_apply, map_zero, (S n).apply_zero]
    exact mul_nonneg (mul_nonneg hK.le (Real.exp_pos _).le) ((S m).apply_nonneg x)

/-- Under `HasNatExpGrowthWith S B K a`, every `0 < r < exp (-a)` is resolvent with `S_r(n) = ⊥`. -/
theorem notMem_natExpDichotomySpectrum_of_lt_exp_neg {S : ℕ → ModuleNorm ℝ X} {B : ℕ → (X ≃L[ℝ] X)}
    {K a r : ℝ} (hbg : HasNatExpGrowthWith S B K a) (hr0 : 0 < r) (hr : r < Real.exp (-a)) :
    r ∉ natExpDichotomySpectrum S B ∧ ∀ n : ℕ, natStableSubspace S B r n = ⊥ := by
  obtain ⟨hK, _, hEst⟩ := hasNatExpGrowthWith_iff.mp hbg
  have hdich := hasNatStrongExpDichotomyWith_of_decay
    (hasNatExpGrowth_scaleCLE r⁻¹ (inv_ne_zero hr0.ne') (hasNatExpGrowth_iff.mpr ⟨K, a, hbg⟩)) hK
    (sub_pos.mpr ((Real.log_lt_iff_lt_exp hr0).mpr hr))
    (P := fun _ ↦ (0 : X →L[ℝ] X)) (fun _ ↦ by ext x; simp) (fun _ ↦ by ext x; simp)
    (lam := -a - Real.log r) fun m n hnm ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · exact ⟨fun hmem ↦ (mem_natExpDichotomySpectrum_iff.mp hmem).2
      (hasNatStrongExpDichotomy_iff.mpr ⟨_, _, _, _, hdich⟩),
      fun n ↦ (range_proj_eq_natStableSubspace hr0 hdich n).symm.trans LinearMap.range_zero⟩
  · simp only [zero_apply, map_zero, (S m).apply_zero]
    exact mul_nonneg (mul_nonneg hK.le (Real.exp_pos _).le) ((S n).apply_nonneg x)
  · rw [sub_zero, ContinuousLinearMap.id_apply, natCocycle_scaleCLE, (S n).apply_smul,
      Real.norm_of_nonneg (zpow_nonneg (inv_nonneg.mpr hr0.le) _),
      show (r⁻¹) ^ ((n : ℤ) - (m : ℤ)) = Real.exp (Real.log r * ((m : ℝ) - (n : ℝ))) by
        simpa [one_div] using ratio_zpow_rev_eq_exp zero_lt_one hr0 hnm]
    exact exp_mul_le hnm ((S m).apply_nonneg x) hK.le le_rfl (by linarith) ((hEst m n hnm).2 x)

/-- Under `HasNatExpGrowthWith S B K a`, `natExpDichotomySpectrum S B ⊆ Icc (exp (-a)) (exp a)`. -/
theorem natExpDichotomySpectrum_subset_Icc {S : ℕ → ModuleNorm ℝ X} {B : ℕ → (X ≃L[ℝ] X)}
    {K a : ℝ} (hbg : HasNatExpGrowthWith S B K a) :
    natExpDichotomySpectrum S B ⊆ Icc (Real.exp (-a)) (Real.exp a) := fun r hr ↦
  ⟨by by_contra h; exact (notMem_natExpDichotomySpectrum_of_lt_exp_neg hbg
      (pos_of_mem_natExpDichotomySpectrum hr) (not_le.mp h)).1 hr,
    by by_contra h; exact (notMem_natExpDichotomySpectrum_of_exp_lt hbg (not_le.mp h)).1 hr⟩

/-- Openness of the positive resolvent set and local constancy of `natStableSubspace S B r n`. -/
theorem eventually_natStableSubspace_eq {S : ℕ → ModuleNorm ℝ X} {B : ℕ → (X ≃L[ℝ] X)}
    {r : ℝ} (hr : 0 < r) (hnot : r ∉ natExpDichotomySpectrum S B) :
    ∃ δ > 0, 0 < r - δ ∧ ∀ r' ∈ Ioo (r - δ) (r + δ), r' ∉ natExpDichotomySpectrum S B ∧
      ∀ n : ℕ, natStableSubspace S B r' n = natStableSubspace S B r n := by
  obtain ⟨P, K, a, lam, hdich⟩ :=
    hasNatStrongExpDichotomy_iff.mp (hasNatStrongExpDichotomy_of_notMem hr hnot)
  obtain ⟨hK, hlam, _, hIdem, hInter, hDecay, _⟩ := hasNatStrongExpDichotomyWith_iff.mp hdich
  obtain ⟨δ₁, hδ₁, hlog_cont⟩ := Metric.continuousAt_iff.mp (Real.continuousAt_log hr.ne') lam hlam
  set δ : ℝ := min (r / 2) δ₁
  refine ⟨δ, lt_min (half_pos hr) hδ₁, by linarith [min_le_left (r / 2) δ₁], fun r' ⟨h1, h2⟩ ↦ ?_⟩
  have hr'0 : 0 < r' := (by linarith [min_le_left (r / 2) δ₁] : 0 < r - δ).trans h1
  let dμ : ℝ := |Real.log r' - Real.log r|
  have hlog_lt : dμ < lam := by
    have : δ ≤ δ₁ := min_le_right (r / 2) δ₁
    simpa [dμ, Real.dist_eq] using
      hlog_cont (by rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩)
  have hdich' := hasNatStrongExpDichotomyWith_of_decay
    (hasNatExpGrowth_scaleCLE r'⁻¹ (inv_ne_zero hr'0.ne') (hasNatExpGrowth_of_notMem hr hnot))
    hK (sub_pos.mpr hlog_lt) hIdem
    (intertwine_scaleCLE (inv_ne_zero hr.ne') (inv_ne_zero hr'0.ne') hInter)
    (lam := lam - dμ) fun m n hnm ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · exact ⟨fun hmem ↦ (mem_natExpDichotomySpectrum_iff.mp hmem).2
      (hasNatStrongExpDichotomy_iff.mpr ⟨P, _, _, _, hdich'⟩), fun n ↦
        (range_proj_eq_natStableSubspace hr'0 hdich' n).symm.trans
          (range_proj_eq_natStableSubspace hr hdich n)⟩
  · rw [apply_natCocycle_scaleCLE_ratio S B hr'0 hr, ratio_zpow_eq_exp hr hr'0 hnm]
    exact exp_mul_le hnm ((S n).apply_nonneg x) hK.le le_rfl
      (by dsimp [dμ]; rw [abs_sub_comm]; linarith [le_abs_self (Real.log r - Real.log r')])
      ((hDecay m n hnm).1 x)
  · rw [apply_natCocycle_scaleCLE_ratio S B hr'0 hr, ratio_zpow_rev_eq_exp hr hr'0 hnm]
    exact exp_mul_le hnm ((S m).apply_nonneg x) hK.le le_rfl
      (by dsimp [dμ]; linarith [le_abs_self (Real.log r' - Real.log r)]) ((hDecay m n hnm).2 x)

private lemma isOpen_notMem_and_subspace {S : ℕ → ModuleNorm ℝ X} {B : ℕ → (X ≃L[ℝ] X)}
    (Q : Submodule ℝ X → Prop) (n : ℕ) :
    IsOpen {r : ℝ | 0 < r ∧ r ∉ natExpDichotomySpectrum S B ∧ Q (natStableSubspace S B r n)} :=
  Metric.isOpen_iff.mpr fun r ⟨hr0, hrnot, hQ⟩ ↦
    let ⟨δ, hδ, hrδ, hb⟩ := eventually_natStableSubspace_eq hr0 hrnot
    ⟨δ, hδ, fun r' hr' ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hr'
      have hm : r' ∈ Ioo (r - δ) (r + δ) := ⟨by linarith [hr'.1], by linarith [hr'.2]⟩
      exact ⟨hrδ.trans hm.1, (hb r' hm).1, ((hb r' hm).2 n).symm ▸ hQ⟩⟩

/-- Under `HasNatExpGrowth S B`, `natExpDichotomySpectrum S B` is closed in `ℝ`. -/
theorem isClosed_natExpDichotomySpectrum {S : ℕ → ModuleNorm ℝ X} {B : ℕ → (X ≃L[ℝ] X)}
    (hbg : HasNatExpGrowth S B) : IsClosed (natExpDichotomySpectrum S B) := by
  obtain ⟨K, a, hbg'⟩ := hasNatExpGrowth_iff.mp hbg; rw [← isOpen_compl_iff]
  have hcov : (natExpDichotomySpectrum S B)ᶜ =
      Iio (Real.exp (-a)) ∪ {r : ℝ | 0 < r ∧ r ∉ natExpDichotomySpectrum S B ∧ True} := by
    ext r; simp only [mem_compl_iff, mem_union, mem_Iio, Set.mem_ofPred_eq, and_true]
    exact ⟨fun hr ↦ (lt_or_ge r (Real.exp (-a))).imp id fun hge ↦
      ⟨(Real.exp_pos (-a)).trans_le hge, hr⟩, fun h ↦ h.elim (fun hlt hmem ↦
        (notMem_natExpDichotomySpectrum_of_lt_exp_neg hbg'
          (pos_of_mem_natExpDichotomySpectrum hmem) hlt).1 hmem) And.right⟩
  exact hcov ▸ isOpen_Iio.union (isOpen_notMem_and_subspace (fun _ ↦ True) 0)

/-- Under `HasNatExpGrowth S B`, `natExpDichotomySpectrum S B` is a compact subset of `ℝ`. -/
theorem isCompact_natExpDichotomySpectrum {S : ℕ → ModuleNorm ℝ X} {B : ℕ → (X ≃L[ℝ] X)}
    (hbg : HasNatExpGrowth S B) : IsCompact (natExpDichotomySpectrum S B) :=
  let ⟨_, _, hbg'⟩ := hasNatExpGrowth_iff.mp hbg
  isCompact_Icc.of_isClosed_subset (isClosed_natExpDichotomySpectrum hbg)
    (natExpDichotomySpectrum_subset_Icc hbg')

/-- Disjointness of `Icc r₁ r₂` from `natExpDichotomySpectrum` implies `S_{r₁}(n) = S_{r₂}(n)`. -/
theorem natStableSubspace_eq_of_disjoint_Icc {S : ℕ → ModuleNorm ℝ X} {B : ℕ → (X ≃L[ℝ] X)}
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂)
    (hdisj : Disjoint (Icc r₁ r₂) (natExpDichotomySpectrum S B)) (n : ℕ) :
    natStableSubspace S B r₁ n = natStableSubspace S B r₂ n := by
  by_contra hne
  obtain ⟨_, -, hrU, hrV⟩ := isPreconnected_Icc _ _
    (isOpen_notMem_and_subspace (· = natStableSubspace S B r₁ n) n)
    (isOpen_notMem_and_subspace (· ≠ natStableSubspace S B r₁ n) n)
    (fun r hr ↦ (em (natStableSubspace S B r n = natStableSubspace S B r₁ n)).imp
      (fun h ↦ ⟨hr₁.trans_le hr.1, disjoint_left.mp hdisj hr, h⟩)
      (fun h ↦ ⟨hr₁.trans_le hr.1, disjoint_left.mp hdisj hr, h⟩))
    ⟨r₁, left_mem_Icc.mpr hle, hr₁, disjoint_left.mp hdisj (left_mem_Icc.mpr hle), rfl⟩
    ⟨r₂, right_mem_Icc.mpr hle, hr₁.trans_le hle,
      disjoint_left.mp hdisj (right_mem_Icc.mpr hle), Ne.symm hne⟩
  exact hrV.2.2 hrU.2.2

/-- Spectral-gap criterion: for `0 < r₁ ≤ r₂` outside `natExpDichotomySpectrum S B` with
`(S 0).IsEquivToNorm`, `(∃ n, S_{r₁}(n) = S_{r₂}(n)) ↔ Disjoint (Icc r₁ r₂) Σ_{ED, B, S}`. -/
theorem natStableSubspace_eq_iff_disjoint_Icc {S : ℕ → ModuleNorm ℝ X} (hS0 : (S 0).IsEquivToNorm)
    {B : ℕ → (X ≃L[ℝ] X)} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂)
    (h₁ : r₁ ∉ natExpDichotomySpectrum S B) (h₂ : r₂ ∉ natExpDichotomySpectrum S B) :
    (∃ n : ℕ, natStableSubspace S B r₁ n = natStableSubspace S B r₂ n) ↔
      Disjoint (Icc r₁ r₂) (natExpDichotomySpectrum S B) := by
  have hr₂ : 0 < r₂ := hr₁.trans_le hle
  refine ⟨?_, fun hdisj ↦ ⟨0, natStableSubspace_eq_of_disjoint_Icc hr₁ hle hdisj 0⟩⟩
  rintro ⟨n₀, hn₀⟩
  obtain ⟨P₁, K₁, a₁, lam₁, hdich₁⟩ :=
    hasNatStrongExpDichotomy_iff.mp (hasNatStrongExpDichotomy_of_notMem hr₁ h₁)
  obtain ⟨P₂, K₂, a₂, lam₂, hdich₂⟩ :=
    hasNatStrongExpDichotomy_iff.mp (hasNatStrongExpDichotomy_of_notMem hr₂ h₂)
  obtain ⟨hK₁, hlam₁, _, hIdem₁, hInter₁, hDecay₁, _⟩ := hasNatStrongExpDichotomyWith_iff.mp hdich₁
  obtain ⟨K₂', a₂', lam₂', hdich₂'⟩ := (hasNatStrongExpDichotomy_proj_iff_range_zero_eq hS0 hdich₂
    hIdem₁ (intertwine_scaleCLE (inv_ne_zero hr₁.ne') (inv_ne_zero hr₂.ne') hInter₁)).mpr (by
      rw [range_proj_eq_natStableSubspace hr₂ hdich₂ 0,
        range_proj_eq_natStableSubspace hr₁ hdich₁ 0,
        ← map_natStableSubspace_natCocycle S B hr₂ 0 n₀,
        ← map_natStableSubspace_natCocycle S B hr₁ 0 n₀, hn₀])
  obtain ⟨hK₂', hlam₂', _, _, _, hDecay₂', _⟩ := hasNatStrongExpDichotomyWith_iff.mp hdich₂'
  refine disjoint_left.mpr fun r ⟨hr_lo, hr_hi⟩ hr_mem ↦ ?_
  have hr0 : 0 < r := hr₁.trans_le hr_lo
  have hK' : 0 < max K₁ K₂' := lt_max_of_lt_left hK₁
  have hdich_r := hasNatStrongExpDichotomyWith_of_decay
    (hasNatExpGrowth_scaleCLE r⁻¹ (inv_ne_zero hr0.ne') (hasNatExpGrowth_of_notMem hr₁ h₁))
    hK' (lt_min hlam₁ hlam₂') hIdem₁
    (intertwine_scaleCLE (inv_ne_zero hr₁.ne') (inv_ne_zero hr0.ne') hInter₁)
    (lam := min lam₁ lam₂') fun m n hnm ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · exact (mem_natExpDichotomySpectrum_iff.mp hr_mem).2
      (hasNatStrongExpDichotomy_iff.mpr ⟨P₁, _, _, _, hdich_r⟩)
  · rw [apply_natCocycle_scaleCLE_ratio S B hr0 hr₁, ratio_zpow_eq_exp hr₁ hr0 hnm]
    exact exp_mul_le hnm ((S n).apply_nonneg x) hK'.le (le_max_left _ _)
      (by linarith [Real.log_le_log hr₁ hr_lo, min_le_left lam₁ lam₂']) ((hDecay₁ m n hnm).1 x)
  · rw [apply_natCocycle_scaleCLE_ratio S B hr0 hr₂, ratio_zpow_rev_eq_exp hr₂ hr0 hnm]
    exact exp_mul_le hnm ((S m).apply_nonneg x) hK'.le (le_max_right _ _)
      (by linarith [Real.log_le_log hr0 hr_hi, min_le_right lam₁ lam₂']) ((hDecay₂' m n hnm).2 x)

/-- Uniform-in-time formulation of `natStableSubspace_eq_iff_disjoint_Icc`. -/
theorem forall_natStableSubspace_eq_iff_disjoint_Icc {S : ℕ → ModuleNorm ℝ X}
    (hS0 : (S 0).IsEquivToNorm) {B : ℕ → (X ≃L[ℝ] X)} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂)
    (h₁ : r₁ ∉ natExpDichotomySpectrum S B) (h₂ : r₂ ∉ natExpDichotomySpectrum S B) :
    (∀ n : ℕ, natStableSubspace S B r₁ n = natStableSubspace S B r₂ n) ↔
      Disjoint (Icc r₁ r₂) (natExpDichotomySpectrum S B) :=
  ⟨fun h ↦ (natStableSubspace_eq_iff_disjoint_Icc hS0 hr₁ hle h₁ h₂).mp ⟨0, h 0⟩,
    natStableSubspace_eq_of_disjoint_Icc hr₁ hle⟩

end NormedSpace

/-! ### 3. Finite-interval decomposition of `Σ_{ED, B, S}` in finite dimensions -/

private lemma exists_shift_mem_of_isOpen {U : Set ℝ} (hU : IsOpen U) {x : ℝ} (hx : x ∈ U) :
    ∃ δ > 0, x - δ ∈ U ∧ x + δ ∈ U :=
  let ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hU x hx
  ⟨ε / 2, half_pos hε,
    hb (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε] using half_lt_self hε),
    hb (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε] using half_lt_self hε)⟩

private lemma compl_iUnion_open_ordConnected {d : ℕ} (hd : 0 < d) {R : ℝ}
    {f : ℝ → ℕ} (hf_mono : Monotone f) (hf_le : ∀ x, f x ≤ d) {ρ : Set ℝ}
    (hopen : ∀ k, IsOpen {x ∈ ρ | f x = k}) (hconv : ∀ k, OrdConnected {x ∈ ρ | f x = k})
    (hIio : Iio (-R) ⊆ {x ∈ ρ | f x = 0}) (hIoi : Ioi R ⊆ {x ∈ ρ | f x = d}) :
    ∃ (n : ℕ) (a_end b_end : Fin n → ℝ), 1 ≤ n ∧ n ≤ d ∧ (∀ i, a_end i ≤ b_end i) ∧
      (∀ i j, i < j → b_end i < a_end j) ∧ ρᶜ = ⋃ i : Fin n, Icc (a_end i) (b_end i) := by
  classical
  set U : ℕ → Set ℝ := fun k ↦ {x ∈ ρ | f x = k}
  have hU_lt : ∀ {k₁ k₂}, k₁ < k₂ → ∀ x ∈ U k₁, ∀ y ∈ U k₂, x < y := fun _ x hx y hy ↦ by
    by_contra hnot; have := hf_mono (not_lt.mp hnot); rw [hx.2, hy.2] at this; omega
  set S_lvl : Finset ℕ := (Finset.range (d + 1)).filter (fun k ↦ (U k).Nonempty)
  have h0S : 0 ∈ S_lvl := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos d), ⟨-R - 1, hIio (mem_Iio.mpr (by linarith))⟩⟩
  have hdS : d ∈ S_lvl := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self d), ⟨R + 1, hIoi (mem_Ioi.mpr (by linarith))⟩⟩
  have hSbds : 2 ≤ S_lvl.card ∧ S_lvl.card ≤ d + 1 :=
    ⟨by simpa [Finset.card_pair hd.ne] using Finset.card_le_card
          (Finset.insert_subset_iff.mpr ⟨h0S, Finset.singleton_subset_iff.mpr hdS⟩),
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range (d + 1))⟩
  set n := S_lvl.card - 1; have hScard : S_lvl.card = n + 1 := by omega
  let ks : Fin (n + 1) ↪o ℕ := S_lvl.orderEmbOfFin hScard
  have hks_mem : ∀ j, ks j ∈ S_lvl := Finset.orderEmbOfFin_mem S_lvl hScard
  have hks_ne : ∀ j, (U (ks j)).Nonempty := fun j ↦ (Finset.mem_filter.mp (hks_mem j)).2
  have hks_surj : ∀ k ∈ S_lvl, ∃ j : Fin (n + 1), ks j = k := fun k hk ↦ by
    change k ∈ Set.range ks; rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr hk
  have hks_zero : ks 0 = 0 :=
    let ⟨j, _⟩ := hks_surj 0 h0S; have := ks.monotone (Fin.zero_le j); by omega
  have hks_last : ks (Fin.last n) = d :=
    let ⟨j, _⟩ := hks_surj d hdS; have := ks.monotone (Fin.le_last j)
    have := Finset.mem_range.mp (Finset.mem_filter.mp (hks_mem (Fin.last n))).1; by omega
  have hbddA : ∀ i : Fin n, BddAbove (U (ks i.castSucc)) := fun i ↦ let ⟨y, hy⟩ := hks_ne i.succ
    ⟨y, fun x hx ↦ (hU_lt (ks.strictMono i.castSucc_lt_succ) x hx y hy).le⟩
  have hbddB : ∀ i : Fin n, BddBelow (U (ks i.succ)) := fun i ↦ let ⟨x, hx⟩ := hks_ne i.castSucc
    ⟨x, fun y hy ↦ (hU_lt (ks.strictMono i.castSucc_lt_succ) x hx y hy).le⟩
  set a_end : Fin n → ℝ := fun i ↦ sSup (U (ks i.castSucc))
  set b_end : Fin n → ℝ := fun i ↦ sInf (U (ks i.succ))
  have hle_a : ∀ {j : Fin (n + 1)} {i : Fin n}, j ≤ i.castSucc → ∀ x ∈ U (ks j), x ≤ a_end i :=
    fun hj x hx ↦ hj.eq_or_lt.elim (fun h ↦ le_csSup (hbddA _) (h ▸ hx)) fun hlt ↦
      let ⟨y, hy⟩ := hks_ne _
      (hU_lt (ks.strictMono hlt) x hx y hy).le.trans (le_csSup (hbddA _) hy)
  have hge_b : ∀ {i : Fin n} {j : Fin (n + 1)}, i.succ ≤ j → ∀ x ∈ U (ks j), b_end i ≤ x :=
    fun hij x hx ↦ hij.eq_or_lt.elim (fun h ↦ csInf_le (hbddB _) (h ▸ hx)) fun hlt ↦
      let ⟨y, hy⟩ := hks_ne _
      (csInf_le (hbddB _) hy).trans (hU_lt (ks.strictMono hlt) y hy x hx).le
  refine ⟨n, a_end, b_end, by omega, by omega,
    fun i ↦ le_csInf (hks_ne i.succ) fun y hy ↦ csSup_le (hks_ne i.castSucc) fun x hx ↦
      (hU_lt (ks.strictMono i.castSucc_lt_succ) x hx y hy).le,
    fun i j hij ↦ let ⟨x₀, hx₀⟩ := hks_ne i.succ
      let ⟨_, _, hm, hp⟩ := exists_shift_mem_of_isOpen (hopen (ks i.succ)) hx₀
      by linarith [csInf_le (hbddB i) hm, hle_a (show i.succ ≤ j.castSucc from hij) _ hp],
    Set.ext fun lam ↦ ⟨fun hlam ↦ ?_, fun hmem hρ ↦ ?_⟩⟩
  · by_contra hnot; simp only [mem_iUnion, mem_Icc, not_exists, not_and_or, not_le] at hnot
    have hall : ∀ j : Fin (n + 1), ∃ x ∈ U (ks j), x ≤ lam := Fin.induction
      ⟨min (-R - 1) (lam - 1), hks_zero.symm ▸ hIio (lt_of_le_of_lt (min_le_left _ _)
        (by linarith)), (min_le_right _ _).trans (by linarith)⟩
      fun i ⟨x, hx, hxl⟩ ↦ (hnot i).elim (fun hlt ↦
        let ⟨y, hy, hly⟩ := (lt_csSup_iff (hbddA i) (hks_ne i.castSucc)).mp hlt
        False.elim (hlam ((hconv (ks i.castSucc)).out hx hy ⟨hxl, hly.le⟩).1))
        fun hgt ↦ let ⟨z, hz, hzl⟩ := (csInf_lt_iff (hbddB i) (hks_ne i.succ)).mp hgt
          ⟨z, hz, hzl.le⟩
    obtain ⟨x, hx, hxl⟩ := hall (Fin.last n)
    exact hlam ((hconv _).out hx (hks_last.symm ▸ hIoi (lt_of_lt_of_le (by linarith)
      (le_max_left (R + 1) (lam + 1)))) ⟨hxl, (by linarith : lam ≤ lam + 1).trans
        (le_max_right _ _)⟩).1
  · obtain ⟨i, ha_le, hb_le⟩ := mem_iUnion.mp hmem
    obtain ⟨j, hj⟩ := hks_surj (f lam) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hf_le lam)), ⟨lam, hρ, rfl⟩⟩)
    obtain ⟨_, _, hm, hp⟩ := exists_shift_mem_of_isOpen (hopen (ks j)) ⟨hρ, hj.symm⟩
    by_cases hji : j ≤ i.castSucc
    · linarith [hle_a hji _ hp]
    · have hij : i.succ ≤ j := by have : i.1 < j.1 := not_le.mp hji; change i.1 + 1 ≤ j.1; omega
      linarith [hge_b hij _ hm]

/-- On nontrivial finite-dimensional `X`, under `HasNatExpGrowth S B`, `natExpDichotomySpectrum S B`
is the union of `1 ≤ r ≤ Module.finrank ℝ X` disjoint positive intervals `Icc (a i) (b i)`. -/
theorem exists_spectral_intervals_natExpDichotomySpectrum
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Nontrivial X]
    (S : ℕ → ModuleNorm ℝ X) (B : ℕ → (X ≃L[ℝ] X)) (hbg : HasNatExpGrowth S B) :
    ∃ r ∈ Icc 1 (Module.finrank ℝ X), ∃ a b : Fin r → ℝ,
      (∀ i : Fin r, 0 < a i ∧ a i ≤ b i) ∧ (∀ i j : Fin r, i < j → b i < a j) ∧
      natExpDichotomySpectrum S B = ⋃ i : Fin r, Icc (a i) (b i) := by
  classical
  obtain ⟨K₀, a₀, hbg₀⟩ := hasNatExpGrowth_iff.mp hbg
  have hS0 : (S 0).IsEquivToNorm := (S 0).isEquivToNorm_of_finiteDimensional
  let ρ : Set ℝ := {μ : ℝ | Real.exp μ ∉ natExpDichotomySpectrum S B}
  let f : ℝ → ℕ := fun μ ↦ Module.finrank ℝ (natStableSubspace S B (Real.exp μ) 0)
  have hf_mono : Monotone f := fun _ _ hxy ↦
    Submodule.finrank_mono (natStableSubspace_mono S B (Real.exp_pos _) (Real.exp_le_exp.mpr hxy) 0)
  have hopen : ∀ k : ℕ, IsOpen {μ ∈ ρ | f μ = k} := fun k ↦
    (Set.ext fun μ ↦ ⟨fun ⟨hρ, hf⟩ ↦ ⟨Real.exp_pos μ, hρ, hf⟩, fun ⟨_, hρ, hf⟩ ↦ ⟨hρ, hf⟩⟩ :
      {μ ∈ ρ | f μ = k} = Real.exp ⁻¹' {r : ℝ | 0 < r ∧ r ∉ natExpDichotomySpectrum S B ∧
        Module.finrank ℝ (natStableSubspace S B r 0) = k}) ▸
      (isOpen_notMem_and_subspace (Module.finrank ℝ · = k) 0).preimage Real.continuous_exp
  have hconv : ∀ k : ℕ, OrdConnected {μ ∈ ρ | f μ = k} := fun k ↦
    ⟨fun x ⟨hxρ, hfx⟩ y ⟨hyρ, hfy⟩ z hz ↦ by
      have hdisj := (natStableSubspace_eq_iff_disjoint_Icc hS0 (Real.exp_pos x)
        (Real.exp_le_exp.mpr (hz.1.trans hz.2)) hxρ hyρ).mp ⟨0, Submodule.eq_of_le_of_finrank_eq
          (natStableSubspace_mono S B (Real.exp_pos x) (Real.exp_le_exp.mpr (hz.1.trans hz.2)) 0)
          (hfx.trans hfy.symm)⟩
      exact ⟨disjoint_left.mp hdisj ⟨Real.exp_le_exp.mpr hz.1, Real.exp_le_exp.mpr hz.2⟩,
        le_antisymm ((hf_mono hz.2).trans_eq hfy) (hfx.symm.trans_le (hf_mono hz.1))⟩⟩
  have hIio : Iio (-a₀) ⊆ {μ ∈ ρ | f μ = 0} := fun μ hμ ↦
    let ⟨hnot, hbot⟩ := notMem_natExpDichotomySpectrum_of_lt_exp_neg hbg₀ (Real.exp_pos μ)
      (Real.exp_lt_exp.mpr hμ)
    ⟨hnot, by dsimp [f]; rw [hbot 0, finrank_bot]⟩
  have hIoi : Ioi a₀ ⊆ {μ ∈ ρ | f μ = Module.finrank ℝ X} := fun μ hμ ↦
    let ⟨hnot, htop⟩ := notMem_natExpDichotomySpectrum_of_exp_lt hbg₀ (Real.exp_lt_exp.mpr hμ)
    ⟨hnot, by dsimp [f]; rw [htop 0, finrank_top]⟩
  obtain ⟨r, α, β, hr1, hrd, hαβ, hsep, hspec⟩ := compl_iUnion_open_ordConnected
    Module.finrank_pos hf_mono (fun _ ↦ Submodule.finrank_le _) hopen hconv hIio hIoi
  refine ⟨r, ⟨hr1, hrd⟩, fun i ↦ Real.exp (α i), fun i ↦ Real.exp (β i),
    fun i ↦ ⟨Real.exp_pos _, Real.exp_le_exp.mpr (hαβ i)⟩,
    fun i j hij ↦ Real.exp_lt_exp.mpr (hsep i j hij), Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · have hx0 : 0 < x := pos_of_mem_natExpDichotomySpectrum hx
    have hlog : Real.log x ∈ ρᶜ := fun hρ ↦ by
      change Real.exp (Real.log x) ∉ _ at hρ; rw [Real.exp_log hx0] at hρ; exact hρ hx
    rw [hspec, mem_iUnion] at hlog; obtain ⟨i, h1, h2⟩ := hlog
    exact mem_iUnion.mpr ⟨i, (Real.le_log_iff_exp_le hx0).mp h1,
      (Real.log_le_iff_le_exp hx0).mp h2⟩
  · rw [mem_iUnion] at hx; obtain ⟨i, h1, h2⟩ := hx
    have hx0 : 0 < x := (Real.exp_pos _).trans_le h1
    have hlog : Real.log x ∈ ρᶜ := hspec ▸ mem_iUnion.mpr ⟨i,
      (Real.le_log_iff_exp_le hx0).mpr h1, (Real.log_le_iff_le_exp hx0).mpr h2⟩
    by_contra hnot; exact hlog (by change Real.exp (Real.log x) ∉ _; rwa [Real.exp_log hx0])

/-- Euclidean-space (`ℝ^d`, `1 ≤ d`) form of `exists_spectral_intervals_natExpDichotomySpectrum`. -/
theorem exists_spectral_intervals_natExpDichotomySpectrum_euclidean {d : ℕ} (hd : 1 ≤ d)
    (S : ℕ → ModuleNorm ℝ (EuclideanSpace ℝ (Fin d)))
    (B : ℕ → (EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)))
    (hbg : HasNatExpGrowth S B) : ∃ r ∈ Icc 1 d, ∃ a b : Fin r → ℝ,
      (∀ i, 0 < a i ∧ a i ≤ b i) ∧ (∀ i j, i < j → b i < a j) ∧
      natExpDichotomySpectrum S B = ⋃ i, Icc (a i) (b i) := by
  have hne : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  simpa [finrank_euclideanSpace_fin] using exists_spectral_intervals_natExpDichotomySpectrum S B hbg

end Papers.arxiv_2210_04804
