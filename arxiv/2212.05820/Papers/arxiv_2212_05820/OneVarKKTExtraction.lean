module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomohiro Nishiyama, "Lower Bounds for the
   Total Variation Distance Given Means and Variances of Distributions", arXiv:2212.05820 (v2),
   https://arxiv.org/abs/2212.05820. Original paper copyright (c) 2022 Tomohiro Nishiyama,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Papers.arxiv_2212_05820.ActiveSupportReduction
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Single-Variance KKT Multiplier Extraction (Lemma 3, `σ_Q = 0`)

This module proves `extract_oneVar_kkt_of_activeSupport_isLocalMinOn` (Lemma 3, lines 444–452 of
`arXiv:2212.05820v2`): when `σP > 0` and `σQ = 0`, formulating the smooth
`Optimization.NonlinearProgram` on `EuclideanSpace ℝ (Fin (2 * m))` and applying
`Optimization.NonlinearProgram.exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ` yields the
single-distribution multiplier polynomial and proves `(P*, Q*) ∈ discretePairSet 2` with
`probTvDist P* Q* = a² / (σP² + a²)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_05820

open MeasureTheory Filter Finset Set Real ProbabilityTheory Optimization
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

private lemma contDiffAt_finset_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (z : E) (hf : ∀ i ∈ s, ContDiffAt ℝ 1 (f i) z) :
    ContDiffAt ℝ 1 (fun w ↦ ∑ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiffAt_const
  | insert a s ha ih =>
    have heq : (fun w ↦ ∑ i ∈ insert a s, f i w) = fun w ↦ f a w + ∑ i ∈ s, f i w := by
      ext w; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasFDerivAt_finset_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (df : ι → StrongDual ℝ E) (z : E)
    (hf : ∀ i ∈ s, HasFDerivAt (f i) (df i) z) :
    HasFDerivAt (fun w ↦ ∑ i ∈ s, f i w) (∑ i ∈ s, df i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (0 : ℝ) z
  | insert a s ha ih =>
    have heq : (fun w ↦ ∑ i ∈ insert a s, f i w) = fun w ↦ f a w + ∑ i ∈ s, f i w := by
      ext w; exact Finset.sum_insert ha
    have hdf : ∑ i ∈ insert a s, df i = df a + ∑ i ∈ s, df i := Finset.sum_insert ha
    rw [heq, hdf]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))


private def yCoord2 (m : ℕ) (z : EuclideanSpace ℝ (Fin (2 * m))) (j : Fin m) : ℝ :=
  z ⟨j.1, by omega⟩

private def uCoord2 (m : ℕ) (z : EuclideanSpace ℝ (Fin (2 * m))) (j : Fin m) : ℝ :=
  z ⟨m + j.1, by omega⟩

private def packCoords2 (m : ℕ) (y u : Fin m → ℝ) : EuclideanSpace ℝ (Fin (2 * m)) :=
  WithLp.toLp 2 fun k ↦
    if h1 : k.1 < m then y ⟨k.1, h1⟩ else u ⟨k.1 - m, by omega⟩

private lemma yCoord2_packCoords2 (m : ℕ) (y u : Fin m → ℝ) (j : Fin m) :
    yCoord2 m (packCoords2 m y u) j = y j := by
  simp [yCoord2, packCoords2, j.2]

private lemma uCoord2_packCoords2 (m : ℕ) (y u : Fin m → ℝ) (j : Fin m) :
    uCoord2 m (packCoords2 m y u) j = u j := by
  have h1 : ¬ m + j.1 < m := by omega
  simp [uCoord2, packCoords2, h1]

private lemma contDiffAt_coord {d : ℕ} (k : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    ContDiffAt ℝ 1 (fun w : EuclideanSpace ℝ (Fin d) ↦ w k) z :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt

private lemma hasFDerivAt_coord {d : ℕ} (k : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ w k) (EuclideanSpace.proj (𝕜 := ℝ) k) z :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt

private lemma hasFDerivAt_weight_mul_y {d : ℕ} (kw ky : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ w kw * w ky)
      (z kw • EuclideanSpace.proj (𝕜 := ℝ) ky + z ky • EuclideanSpace.proj (𝕜 := ℝ) kw) z :=
  (hasFDerivAt_coord kw z).mul (hasFDerivAt_coord ky z)

private lemma hasFDerivAt_weight_mul_y_sq {d : ℕ} (kw ky : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ w kw * w ky ^ 2)
      (z kw • ((2 * z ky ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) ky) +
        (z ky ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) kw) z := by
  convert (hasFDerivAt_coord kw z).mul ((hasFDerivAt_coord ky z).pow 2) using 2
  simp [nsmul_eq_mul]

private lemma proj_single_one {d : ℕ} (k l : Fin d) :
    (EuclideanSpace.proj (𝕜 := ℝ) k) (EuclideanSpace.single l (1 : ℝ)) =
      if l = k then 1 else 0 := by
  by_cases h : l = k <;> simp [h]



/-- **KKT multiplier extraction when `σP > 0` and `σQ = 0` (Lemma 3, lines 444–452)**:
extracts the single-distribution multiplier polynomial on `EuclideanSpace ℝ (Fin (2 * m))`
and deduces `(P*, Q*) ∈ discretePairSet 2` and `probTvDist P* Q* = a² / (σP² + a²)`. -/
theorem extract_oneVar_kkt_of_activeSupport_isLocalMinOn {m : ℕ} {mP σP mQ : ℝ}
    {x' p' q' : Fin m → ℝ}
    (hσP : 0 < σP) (hm_ne : mP ≠ mQ)
    (hx'_inj : Function.Injective x')
    (hact : ∀ i, 0 < p' i + q' i)
    (hfeas : (x', p', q') ∈ activeMomentSimplex m mP σP mQ 0)
    (hloc : IsLocalMinOn
      (fun w : (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) ↦
        1 / 2 * ∑ j, |w.2.1 j - w.2.2 j|)
      (activeMomentSimplex m mP σP mQ 0) (x', p', q')) :
    probTvDist (finiteAtomicMeasure p' x') (finiteAtomicMeasure q' x') =
      (mP - mQ) ^ 2 / ((σP + 0) ^ 2 + (mP - mQ) ^ 2) ∧
    (finiteAtomicMeasure p' x', finiteAtomicMeasure q' x') ∈ discretePairSet 2 := by
  classical
  rw [mem_activeMomentSimplex_iff] at hfeas
  rcases hfeas with ⟨hp_nn, hp_sum, hq_nn, hq_sum, hmP, hsP, hmQ, hsQ⟩
  dsimp only at hp_nn hp_sum hq_nn hq_sum hmP hsP hmQ hsQ
  have hq_var0 : ∑ i, q' i * (x' i - mQ) ^ 2 = 0 := by
    have hid : ∀ i, q' i * (x' i - mQ) ^ 2 =
        q' i * x' i ^ 2 - 2 * mQ * (q' i * x' i) + mQ ^ 2 * q' i := fun i ↦ by ring
    simp_rw [hid, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsQ, hmQ, hq_sum]; ring
  have hq_supp : ∀ i, q' i = 0 ∨ x' i = mQ := by
    intro i
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
      mul_nonneg (hq_nn j) (sq_nonneg _))).mp hq_var0 i (Finset.mem_univ i)
    rcases mul_eq_zero.mp h0 with hqz | hsq
    · exact Or.inl hqz
    · exact Or.inr (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have hex_i0 : ∃ i0, q' i0 = 1 ∧ x' i0 = mQ := by
    have hex_pos : ∃ i0, 0 < q' i0 := by
      by_contra hno; push Not at hno
      have h0 : ∑ i, q' i = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (hno i) (hq_nn i)
      linarith
    rcases hex_pos with ⟨i0, hq0_pos⟩
    have hx0 : x' i0 = mQ := (hq_supp i0).resolve_left hq0_pos.ne'
    have hq_other : ∀ j ≠ i0, q' j = 0 := fun j hj ↦
      (hq_supp j).resolve_right fun hxj ↦ hj (hx'_inj (hxj.trans hx0.symm))
    have hq0_one : q' i0 = 1 := by
      rw [← hq_sum, Finset.sum_eq_single i0]
      · intro j _ hj; exact hq_other j hj
      · simp
    exact ⟨i0, hq0_one, hx0⟩
  rcases hex_i0 with ⟨i0, hqi0_one, hxi0_eq⟩
  have hq_other : ∀ j ≠ i0, q' j = 0 := fun j hj ↦
    (hq_supp j).resolve_right fun hxj ↦ hj (hx'_inj (hxj.trans hxi0_eq.symm))
  have hQ_dirac : finiteAtomicMeasure q' x' = Measure.dirac mQ := by
    rw [finiteAtomicMeasure_def, Finset.sum_eq_single i0]
    · simp [hqi0_one, hxi0_eq]
    · intro j _ hj; simp [hq_other j hj]
    · simp
  have hvarP_pos : 0 < ∑ i, p' i * x' i ^ 2 - (∑ i, p' i * x' i) ^ 2 := by
    rw [hmP, hsP]; linarith [sq_pos_of_pos hσP]
  let Np0Sub := {j : Fin m // p' j = 0}
  let E := EuclideanSpace ℝ (Fin (2 * m))
  let objFn : E → ℝ := fun z ↦ 1 - uCoord2 m z i0
  let eqFn : Fin 4 → E → ℝ
    | 0 => fun z ↦ (∑ i : Fin m, uCoord2 m z i) - 1
    | 1 => fun z ↦ (∑ i : Fin m, uCoord2 m z i * yCoord2 m z i) - mP
    | 2 => fun z ↦ (∑ i : Fin m, uCoord2 m z i * yCoord2 m z i ^ 2) - (mP ^ 2 + σP ^ 2)
    | 3 => fun z ↦ yCoord2 m z i0 - mQ
  let ineqFn : Np0Sub → E → ℝ := fun j z ↦ uCoord2 m z j.1
  let P : NonlinearProgram E (Fin 4) Np0Sub := { obj := objFn, eqCon := eqFn, ineqCon := ineqFn }
  let z0 : E := packCoords2 m x' p'
  have hz0_feas : P.IsFeasible z0 := by
    refine ⟨fun k ↦ ?_, fun j ↦ ?_⟩
    · fin_cases k <;>
        simp [P, eqFn, z0, yCoord2_packCoords2, uCoord2_packCoords2, hp_sum, hmP, hsP, hxi0_eq]
    · simp [P, ineqFn, z0, uCoord2_packCoords2, j.2]
  have hobj_fderiv : ∀ z : E, HasFDerivAt P.obj
      (-EuclideanSpace.proj (𝕜 := ℝ) ⟨m + i0.1, by omega⟩) z := fun z ↦ by
    have h1 : HasFDerivAt (fun w : E ↦ (1 : ℝ) - w ⟨m + i0.1, by omega⟩)
        ((0 : StrongDual ℝ E) - EuclideanSpace.proj (𝕜 := ℝ) ⟨m + i0.1, by omega⟩) z :=
      (hasFDerivAt_const (1 : ℝ) z).sub (hasFDerivAt_coord ⟨m + i0.1, by omega⟩ z)
    rwa [zero_sub] at h1
  have heq_fderiv : ∀ (k : Fin 4) (z : E),
      HasFDerivAt (P.eqCon k) (match k with
        | 0 => ∑ i : Fin m, EuclideanSpace.proj (𝕜 := ℝ) ⟨m + i.1, by omega⟩
        | 1 => ∑ i : Fin m,
            (z ⟨m + i.1, by omega⟩ • EuclideanSpace.proj (𝕜 := ℝ) ⟨i.1, by omega⟩ +
             z ⟨i.1, by omega⟩ • EuclideanSpace.proj (𝕜 := ℝ) ⟨m + i.1, by omega⟩)
        | 2 => ∑ i : Fin m,
            (z ⟨m + i.1, by omega⟩ • ((2 * z ⟨i.1, by omega⟩ ^ (2 - 1)) •
               EuclideanSpace.proj (𝕜 := ℝ) ⟨i.1, by omega⟩) +
             (z ⟨i.1, by omega⟩ ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) ⟨m + i.1, by omega⟩)
        | 3 => EuclideanSpace.proj (𝕜 := ℝ) ⟨i0.1, by omega⟩) z := by
    intro k z; fin_cases k
    · exact (hasFDerivAt_finset_sum Finset.univ (fun i (w : E) ↦ uCoord2 m w i) _ z
        fun i _ ↦ hasFDerivAt_coord _ z).sub_const 1
    · exact (hasFDerivAt_finset_sum Finset.univ (fun i (w : E) ↦ uCoord2 m w i * yCoord2 m w i) _ z
        fun i _ ↦ hasFDerivAt_weight_mul_y _ _ z).sub_const mP
    · exact (hasFDerivAt_finset_sum Finset.univ
        (fun i (w : E) ↦ uCoord2 m w i * yCoord2 m w i ^ 2) _ z
        fun i _ ↦ hasFDerivAt_weight_mul_y_sq _ _ z).sub_const (mP ^ 2 + σP ^ 2)
    · exact (hasFDerivAt_coord ⟨i0.1, by omega⟩ z).sub_const mQ
  have hineq_fderiv : ∀ (j : Np0Sub) (z : E),
      HasFDerivAt (P.ineqCon j) (EuclideanSpace.proj (𝕜 := ℝ) ⟨m + j.1.1, by omega⟩) z :=
    fun j z ↦ hasFDerivAt_coord _ z
  have heq_c1 : ∀ k : Fin 4, ContDiffAt ℝ 1 (P.eqCon k) z0 := by
    intro k; fin_cases k
    · exact (contDiffAt_finset_sum Finset.univ (fun i (w : E) ↦ uCoord2 m w i) z0
        fun i _ ↦ contDiffAt_coord _ z0).sub contDiffAt_const
    · exact (contDiffAt_finset_sum Finset.univ
        (fun i (w : E) ↦ uCoord2 m w i * yCoord2 m w i) z0
        fun i _ ↦ (contDiffAt_coord _ z0).mul (contDiffAt_coord _ z0)).sub contDiffAt_const
    · exact (contDiffAt_finset_sum Finset.univ
        (fun i (w : E) ↦ uCoord2 m w i * yCoord2 m w i ^ 2) z0
        fun i _ ↦ (contDiffAt_coord _ z0).mul ((contDiffAt_coord _ z0).pow 2)).sub contDiffAt_const
    · exact (contDiffAt_coord ⟨i0.1, by omega⟩ z0).sub contDiffAt_const
  have hineq_c1 : ∀ j : Np0Sub, ContDiffAt ℝ 1 (P.ineqCon j) z0 :=
    fun _ ↦ contDiffAt_coord _ z0
  have hz0_min : IsLocalMinOn P.obj P.feasibleSet z0 := by
    let lift : E → (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) := fun z ↦
      (yCoord2 m z, uCoord2 m z, q')
    have hlift_cont : Continuous lift :=
      (continuous_pi fun i : Fin m ↦
          (EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1, by omega⟩ : Fin (2 * m))).continuous).prodMk
        ((continuous_pi fun i : Fin m ↦
            (EuclideanSpace.proj (𝕜 := ℝ) (⟨m + i.1, by omega⟩ : Fin (2 * m))).continuous).prodMk
          continuous_const)
    have hlift_z0 : lift z0 = (x', p', q') := by
      ext i <;> simp [lift, z0, yCoord2_packCoords2, uCoord2_packCoords2]
    have hpull := hlift_cont.tendsto z0
    rw [hlift_z0] at hpull
    have hloc_ev : ∀ᶠ z in 𝓝 z0, lift z ∈ activeMomentSimplex m mP σP mQ 0 →
        1 / 2 * ∑ i, |p' i - q' i| ≤ 1 / 2 * ∑ i, |uCoord2 m z i - q' i| :=
      hpull.eventually (eventually_nhdsWithin_iff.mp hloc)
    have hpos_u : ∀ᶠ z in 𝓝 z0, ∀ i : Fin m, 0 < p' i → 0 < uCoord2 m z i :=
      eventually_all.mpr fun i ↦ by
        by_cases hp : 0 < p' i
        · have h0 : 0 < (EuclideanSpace.proj (𝕜 := ℝ)
              (⟨m + i.1, by omega⟩ : Fin (2 * m))) z0 := by
            change 0 < uCoord2 m z0 i; rw [uCoord2_packCoords2]; exact hp
          exact (((EuclideanSpace.proj (𝕜 := ℝ)
            (⟨m + i.1, by omega⟩ : Fin (2 * m))).continuous.tendsto z0).eventually
            (lt_mem_nhds h0)).mono fun z hz _ ↦ hz
        · exact Eventually.of_forall fun _ h ↦ False.elim (hp h)
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    filter_upwards [hloc_ev, hpos_u] with z hloc_z hpu hz_feas
    rcases hz_feas with ⟨heq_z, hineq_z⟩
    have hu_nn_z : ∀ i, 0 ≤ uCoord2 m z i := fun i ↦ by
      rcases eq_or_lt_of_le (hp_nn i) with hpz | hp_pos
      · exact hineq_z ⟨i, hpz.symm⟩
      · exact (hpu i hp_pos).le
    have hu_sum_z : ∑ i, uCoord2 m z i = 1 := by
      have h := heq_z 0; dsimp [P, eqFn] at h; linarith
    have hyi0_z : yCoord2 m z i0 = mQ := by
      have h := heq_z 3; dsimp [P, eqFn] at h; linarith
    have hlift_feas : lift z ∈ activeMomentSimplex m mP σP mQ 0 := by
      rw [mem_activeMomentSimplex_iff]
      refine ⟨hu_nn_z, hu_sum_z, hq_nn, hq_sum, ?_, ?_, ?_, ?_⟩
      · have h := heq_z 1; dsimp [P, eqFn, lift] at h ⊢; linarith
      · have h := heq_z 2; dsimp [P, eqFn, lift] at h ⊢; linarith
      · dsimp [lift]
        rw [Finset.sum_eq_single i0]
        · simp [hqi0_one, hyi0_z]
        · intro j _ hj; simp [hq_other j hj]
        · simp
      · dsimp [lift]
        rw [Finset.sum_eq_single i0]
        · simp [hqi0_one, hyi0_z]
        · intro j _ hj; simp [hq_other j hj]
        · simp
    have htv_eq (u : Fin m → ℝ) (hu_nn : ∀ i, 0 ≤ u i) (hu_sum : ∑ i, u i = 1) :
        1 / 2 * ∑ i, |u i - q' i| = 1 - u i0 := by
      have hs : ∑ i, |u i - q' i| = |u i0 - q' i0| + ∑ i ∈ Finset.univ.erase i0, |u i - q' i| :=
        (Finset.add_sum_erase Finset.univ (fun i ↦ |u i - q' i|) (Finset.mem_univ i0)).symm
      have hers : ∑ i ∈ Finset.univ.erase i0, |u i - q' i| = 1 - u i0 := by
        have h1 : ∑ i ∈ Finset.univ.erase i0, |u i - q' i| =
            ∑ i ∈ Finset.univ.erase i0, u i :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [hq_other i (Finset.ne_of_mem_erase hi), sub_zero, abs_of_nonneg (hu_nn i)]
        have h2 := Finset.add_sum_erase Finset.univ u (Finset.mem_univ i0)
        linarith
      have hle1 : u i0 ≤ 1 := hu_sum ▸ Finset.single_le_sum (fun j _ ↦ hu_nn j) (Finset.mem_univ i0)
      rw [hs, hers, hqi0_one, abs_of_nonpos (sub_nonpos.mpr hle1)]
      ring
    have hle_tv := hloc_z hlift_feas
    dsimp [P, objFn, z0] at hle_tv ⊢
    rw [uCoord2_packCoords2]
    rw [htv_eq p' hp_nn hp_sum, htv_eq (uCoord2 m z) hu_nn_z hu_sum_z] at hle_tv
    exact hle_tv
  have heq_p : ∀ j : Fin m, z0 ⟨m + j.1, by omega⟩ = p' j :=
    fun j ↦ uCoord2_packCoords2 m x' p' j
  have heq_x : ∀ j : Fin m, z0 ⟨j.1, by omega⟩ = x' j :=
    fun j ↦ yCoord2_packCoords2 m x' p' j
  have hlicq : P.HasLICQ z0 := by
    rw [P.hasLICQ_iff_forall_sum_eq_zero]
    intro α lamIneq _ hsum
    have hrew : ∀ idx : Fin (2 * m),
        ((∑ k, α k • fderiv ℝ (P.eqCon k) z0) + (∑ j, lamIneq j • fderiv ℝ (P.ineqCon j) z0))
          (EuclideanSpace.single idx (1 : ℝ)) = 0 := fun idx ↦ by
      rw [hsum]; rfl
    have hproj : ∀ k l : Fin (2 * m),
        (EuclideanSpace.proj (𝕜 := ℝ) k) (EuclideanSpace.single l (1 : ℝ)) =
          if l = k then 1 else 0 := fun k l ↦ proj_single_one k l
    have hy_eq (i : Fin m) :
        p' i * (α 1 + 2 * α 2 * x' i) + (if i = i0 then α 3 else 0) = 0 := by
      have h := hrew ⟨i.1, by omega⟩
      simp only [Fin.sum_univ_four, Fin.isValue, (heq_fderiv 0 z0).fderiv,
        (heq_fderiv 1 z0).fderiv, (heq_fderiv 2 z0).fderiv, Nat.add_one_sub_one, pow_one,
        (heq_fderiv 3 z0).fderiv, (hineq_fderiv _ z0).fderiv, add_apply, smul_apply,
        sum_apply, smul_eq_mul] at h
      simp only [hproj, Fin.mk.injEq] at h
      have hne1 : ∀ j : Fin m, ¬ i.1 = m + j.1 := fun j ↦ by omega
      have heq0 : ∀ j : Fin m, (i.1 = j.1) ↔ j = i := fun j ↦ by
        rw [Fin.ext_iff, eq_comm]
      simp only [hne1, heq0, ↓reduceIte, mul_zero, add_zero, zero_add,
        Finset.sum_const_zero] at h
      have hdiag : ∀ (f : Fin m → ℝ),
          (∑ j : Fin m, f j * if j = i then (1 : ℝ) else 0) = f i := fun f ↦ by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj]
        · simp
      rw [show (∑ j : Fin m, z0 ⟨m + j.1, by omega⟩ * if j = i then (1 : ℝ) else 0) = p' i by
        simp only [heq_p]; exact hdiag p'] at h
      rw [show (∑ j : Fin m, z0 ⟨m + j.1, by omega⟩ * (2 * z0 ⟨j.1, by omega⟩ *
          if j = i then (1 : ℝ) else 0)) = p' i * (2 * x' i) by
        simp only [heq_p, heq_x]
        simp] at h
      split_ifs at h with hii0
      · simp only [hii0, ↓reduceIte]; linear_combination h
      · simp only [Ne.symm hii0, ↓reduceIte]; linear_combination h
    have hu_eq (i : Fin m) :
        (α 0 + α 1 * x' i + α 2 * x' i ^ 2) +
        (if h : p' i = 0 then lamIneq ⟨i, h⟩ else 0) = 0 := by
      have h := hrew ⟨m + i.1, by omega⟩
      simp only [Fin.sum_univ_four, Fin.isValue, (heq_fderiv 0 z0).fderiv,
        (heq_fderiv 1 z0).fderiv, (heq_fderiv 2 z0).fderiv, Nat.add_one_sub_one, pow_one,
        (heq_fderiv 3 z0).fderiv, (hineq_fderiv _ z0).fderiv, add_apply, smul_apply,
        sum_apply, smul_eq_mul] at h
      simp only [hproj, Fin.mk.injEq] at h
      have hne0 : ∀ j : Fin m, ¬ m + i.1 = j.1 := fun j ↦ by omega
      have heq1 : ∀ j : Fin m, (m + i.1 = m + j.1) ↔ j = i := fun j ↦ by
        rw [Fin.ext_iff, eq_comm]; omega
      simp only [hne0, heq1, ↓reduceIte, mul_zero, zero_add, add_zero] at h
      have hdiag : ∀ (f : Fin m → ℝ),
          (∑ j : Fin m, f j * if j = i then (1 : ℝ) else 0) = f i := fun f ↦ by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj]
        · simp
      rw [show (∑ j : Fin m, if j = i then (1 : ℝ) else 0) = 1 by
        simp] at h
      rw [show (∑ j : Fin m, z0 ⟨j.1, by omega⟩ * if j = i then (1 : ℝ) else 0) = x' i by
        simp only [heq_x]; exact hdiag x'] at h
      rw [show (∑ j : Fin m, z0 ⟨j.1, by omega⟩ ^ 2 * if j = i then (1 : ℝ) else 0) = x' i ^ 2 by
        simp only [heq_x]; exact hdiag (fun j ↦ x' j ^ 2)] at h
      rw [show (∑ j : Np0Sub, lamIneq j * if j.1 = i then (1 : ℝ) else 0) =
          if h : p' i = 0 then lamIneq ⟨i, h⟩ else 0 by
        by_cases hcond : p' i = 0
        · rw [dite_eq_left_of_eq_true (eq_true hcond), Finset.sum_eq_single ⟨i, hcond⟩]
          · simp
          · intro j _ hj; simp [show j.1 ≠ i from fun heq ↦ hj (Subtype.ext heq)]
          · simp
        · rw [dite_eq_right_of_eq_false (eq_false hcond)]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp [show j.1 ≠ i from fun heq ↦ hcond (heq ▸ j.2)]] at h
      linarith
    have hex_p1 : ∃ i1 : Fin m, 0 < p' i1 := by
      by_contra hno; push Not at hno
      have h0 : ∑ i, p' i = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (hno i) (hp_nn i)
      linarith
    rcases hex_p1 with ⟨i1, hp1_pos⟩
    have hex_p2 : ∃ i2 : Fin m, i2 ≠ i1 ∧ 0 < p' i2 := by
      by_contra hno; push Not at hno
      have hp_other : ∀ j ≠ i1, p' j = 0 := fun j hj ↦ le_antisymm (hno j hj) (hp_nn j)
      have hp1_one : p' i1 = 1 := by
        rw [← hp_sum, Finset.sum_eq_single i1]
        · intro j _ hj; exact hp_other j hj
        · simp
      have hs1 : ∑ i, p' i * x' i = x' i1 := by
        rw [Finset.sum_eq_single i1]
        · simp [hp1_one]
        · intro j _ hj; simp [hp_other j hj]
        · simp
      have hs2 : ∑ i, p' i * x' i ^ 2 = x' i1 ^ 2 := by
        rw [Finset.sum_eq_single i1]
        · simp [hp1_one]
        · intro j _ hj; simp [hp_other j hj]
        · simp
      rw [hs1, hs2] at hvarP_pos
      linarith
    rcases hex_p2 with ⟨i2, hi21, hp2_pos⟩
    have hq_pts (j : Fin m) (hpj : 0 < p' j) : α 0 + α 1 * x' j + α 2 * x' j ^ 2 = 0 := by
      have h := hu_eq j
      rw [dite_eq_right_of_eq_false (eq_false hpj.ne')] at h
      linarith
    have hd_pts (j : Fin m) (hpj : 0 < p' j) (hji0 : j ≠ i0) : α 1 + 2 * α 2 * x' j = 0 := by
      have h := hy_eq j
      simp only [hji0, ↓reduceIte, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hpj.ne'
    have ha012 : α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 0 := by
      by_cases hi1_i0 : i1 = i0
      · have hi2_ne : i2 ≠ i0 := hi1_i0 ▸ hi21
        have hq1 := hq_pts i1 hp1_pos
        have hq2 := hq_pts i2 hp2_pos
        have hd2 := hd_pts i2 hp2_pos hi2_ne
        have hm : α 2 * (x' i1 - x' i2) ^ 2 = 0 := by
          linear_combination hq1 - hq2 - (x' i1 - x' i2) * hd2
        have ha2 : α 2 = 0 := (mul_eq_zero.mp hm).resolve_right
          (pow_ne_zero 2 (sub_ne_zero.mpr (hx'_inj.ne hi21.symm)))
        have ha1 : α 1 = 0 := by rw [ha2] at hd2; linarith
        have ha0 : α 0 = 0 := by rw [ha2, ha1] at hq1; linarith
        exact ⟨ha0, ha1, ha2⟩
      · have hq1 := hq_pts i1 hp1_pos
        have hd1 := hd_pts i1 hp1_pos hi1_i0
        have hq2 := hq_pts i2 hp2_pos
        have hm : α 2 * (x' i2 - x' i1) ^ 2 = 0 := by
          linear_combination hq2 - hq1 - (x' i2 - x' i1) * hd1
        have ha2 : α 2 = 0 := (mul_eq_zero.mp hm).resolve_right
          (pow_ne_zero 2 (sub_ne_zero.mpr (hx'_inj.ne hi21)))
        have ha1 : α 1 = 0 := by rw [ha2] at hd1; linarith
        have ha0 : α 0 = 0 := by rw [ha2, ha1] at hq1; linarith
        exact ⟨ha0, ha1, ha2⟩
    rcases ha012 with ⟨ha0, ha1, ha2⟩
    have ha3 : α 3 = 0 := by
      have h := hy_eq i0
      simp only [ha1, ha2, mul_zero, zero_mul, add_zero, ↓reduceIte] at h
      linarith
    have hα_zero : ∀ k : Fin 4, α k = 0 := fun k ↦ by
      fin_cases k <;> assumption
    refine ⟨funext hα_zero, funext fun j ↦ ?_⟩
    have h := hu_eq j.1
    rw [hα_zero 0, hα_zero 1, hα_zero 2, dite_eq_left_of_eq_true (eq_true j.2)] at h
    simp only [zero_mul, zero_add] at h
    exact h
  obtain ⟨α, lamIneq, hkkt_pt⟩ :=
    P.exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ hz0_feas hz0_min
      (hobj_fderiv z0).differentiableAt heq_c1 hineq_c1 hlicq
  have hstat := hkkt_pt.stationarity
  have hstat_eval : ∀ idx : Fin (2 * m),
      (fderiv ℝ P.obj z0 - (∑ k, α k • fderiv ℝ (P.eqCon k) z0) -
        (∑ j, lamIneq j • fderiv ℝ (P.ineqCon j) z0))
        (EuclideanSpace.single idx (1 : ℝ)) = 0 := fun idx ↦ by
    rw [hstat]; rfl
  let lam : Fin 3 → ℝ := ![2 * α 0 + 1, 2 * α 1, 2 * α 2]
  have hproj : ∀ k l : Fin (2 * m),
      (EuclideanSpace.proj (𝕜 := ℝ) k) (EuclideanSpace.single l (1 : ℝ)) =
        if l = k then 1 else 0 := fun k l ↦ proj_single_one k l
  have hy_stat (i : Fin m) (hii0 : i ≠ i0) : p' i * qPolyDeriv lam (x' i) = 0 := by
    have h := hstat_eval ⟨i.1, by omega⟩
    simp only [(hobj_fderiv z0).fderiv, Fin.sum_univ_four, Fin.isValue,
      (heq_fderiv 0 z0).fderiv, (heq_fderiv 1 z0).fderiv, (heq_fderiv 2 z0).fderiv,
      Nat.add_one_sub_one, pow_one, (heq_fderiv 3 z0).fderiv, (hineq_fderiv _ z0).fderiv,
      sub_apply, neg_apply, add_apply, smul_apply, sum_apply, smul_eq_mul] at h
    simp only [hproj, Fin.mk.injEq] at h
    have hne1 : ∀ j : Fin m, ¬ i.1 = m + j.1 := fun j ↦ by omega
    have hnei0 : ¬ i.1 = i0.1 := fun heq ↦ hii0 (Fin.ext heq)
    have heq0 : ∀ j : Fin m, (i.1 = j.1) ↔ j = i := fun j ↦ by
      rw [Fin.ext_iff, eq_comm]
    simp only [hne1, hnei0, heq0, ↓reduceIte, mul_zero, add_zero, zero_add, neg_zero,
      Finset.sum_const_zero, sub_zero] at h
    have hdiag : ∀ (f : Fin m → ℝ),
        (∑ j : Fin m, f j * if j = i then (1 : ℝ) else 0) = f i := fun f ↦ by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    rw [show (∑ j : Fin m, z0 ⟨m + j.1, by omega⟩ * if j = i then (1 : ℝ) else 0) = p' i by
      simp only [heq_p]; exact hdiag p'] at h
    rw [show (∑ j : Fin m, z0 ⟨m + j.1, by omega⟩ * (2 * z0 ⟨j.1, by omega⟩ *
        if j = i then (1 : ℝ) else 0)) = p' i * (2 * x' i) by
      simp only [heq_p, heq_x]
      simp] at h
    simp only [qPolyDeriv_apply]; dsimp [lam]; linear_combination -2 * h
  have hu_stat (i : Fin m) :
      -(if i = i0 then (1 : ℝ) else 0) - (α 0 + α 1 * x' i + α 2 * x' i ^ 2) -
      (if h : p' i = 0 then lamIneq ⟨i, h⟩ else 0) = 0 := by
    have h := hstat_eval ⟨m + i.1, by omega⟩
    simp only [(hobj_fderiv z0).fderiv, Fin.sum_univ_four, Fin.isValue,
      (heq_fderiv 0 z0).fderiv, (heq_fderiv 1 z0).fderiv, (heq_fderiv 2 z0).fderiv,
      Nat.add_one_sub_one, pow_one, (heq_fderiv 3 z0).fderiv, (hineq_fderiv _ z0).fderiv,
      sub_apply, neg_apply, add_apply, smul_apply, sum_apply, smul_eq_mul] at h
    simp only [hproj, Fin.mk.injEq] at h
    have hne0 : ∀ j : Fin m, ¬ m + i.1 = j.1 := fun j ↦ by omega
    have heq1 : ∀ j : Fin m, (m + i.1 = m + j.1) ↔ j = i := fun j ↦ by
      rw [Fin.ext_iff, eq_comm]; omega
    simp only [hne0, heq1, ↓reduceIte, mul_zero, zero_add, add_zero] at h
    have hdiag : ∀ (f : Fin m → ℝ),
        (∑ j : Fin m, f j * if j = i then (1 : ℝ) else 0) = f i := fun f ↦ by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    rw [show (∑ j : Fin m, if j = i then (1 : ℝ) else 0) = 1 by
      simp] at h
    rw [show (∑ j : Fin m, z0 ⟨j.1, by omega⟩ * if j = i then (1 : ℝ) else 0) = x' i by
      simp only [heq_x]; exact hdiag x'] at h
    rw [show (∑ j : Fin m, z0 ⟨j.1, by omega⟩ ^ 2 * if j = i then (1 : ℝ) else 0) = x' i ^ 2 by
      simp only [heq_x]; exact hdiag (fun j ↦ x' j ^ 2)] at h
    rw [show (∑ j : Np0Sub, lamIneq j * if j.1 = i then (1 : ℝ) else 0) =
        if h : p' i = 0 then lamIneq ⟨i, h⟩ else 0 by
      by_cases hcond : p' i = 0
      · rw [dite_eq_left_of_eq_true (eq_true hcond), Finset.sum_eq_single ⟨i, hcond⟩]
        · simp
        · intro j _ hj; simp [show j.1 ≠ i from fun heq ↦ hj (Subtype.ext heq)]
        · simp
      · rw [dite_eq_right_of_eq_false (eq_false hcond)]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [show j.1 ≠ i from fun heq ↦ hcond (heq ▸ j.2)]] at h
    have hite_symm : (if i0 = i then (1 : ℝ) else 0) = if i = i0 then 1 else 0 := by
      by_cases h' : i = i0 <;> simp [h', Ne.symm]
    rw [hite_symm] at h
    linarith
  have hmem_dirac : (finiteAtomicMeasure p' x', Measure.dirac mQ) ∈ momentPairSet mP σP mQ 0 := by
    rw [← hQ_dirac, mem_momentPairSet_iff]
    refine ⟨isProbabilityMeasure_finiteAtomicMeasure x' hp_nn hp_sum,
      isProbabilityMeasure_finiteAtomicMeasure x' hq_nn hq_sum,
      memLp_finiteAtomicMeasure _ x' id 2,
      memLp_finiteAtomicMeasure _ x' id 2, ?_, ?_, hσP.le, le_rfl, ?_, ?_⟩
    · rw [integral_finiteAtomicMeasure_real x' hp_nn]; exact hmP
    · rw [integral_finiteAtomicMeasure_real x' hq_nn]; exact hmQ
    · rw [variance_finiteAtomicMeasure x' hp_nn hp_sum, hmP, hsP]; ring
    · rw [variance_finiteAtomicMeasure x' hq_nn hq_sum, hmQ, hsQ]; ring
  rw [hQ_dirac]
  refine kkt_oneVar_classification_bound (lam := lam) hσP hm_ne hx'_inj ⟨i0, hxi0_eq⟩ hp_nn hp_sum
    hmem_dirac (fun i hxi ↦ ?_) (fun i hxi ↦ ?_)
  · obtain rfl : i = i0 := hx'_inj (hxi.trans hxi0_eq.symm)
    have h := hu_stat i
    simp only [↓reduceIte] at h
    simp only [qPoly_apply]; dsimp [lam]
    by_cases hpz : p' i = 0
    · rw [dite_eq_left_of_eq_true (eq_true hpz)] at h
      have hnn := hkkt_pt.2.1 ⟨i, hpz⟩
      linarith
    · rw [dite_eq_right_of_eq_false (eq_false hpz)] at h
      linarith
  · have hii0 : i ≠ i0 := fun heq ↦ hxi (heq ▸ hxi0_eq)
    have hp_pos : 0 < p' i := by
      by_contra hle; have hpz := le_antisymm (not_lt.mp hle) (hp_nn i)
      have hqi := hq_other i hii0
      linarith [hact i]
    have h := hu_stat i
    simp only [hii0, ↓reduceIte] at h
    rw [dite_eq_right_of_eq_false (eq_false hp_pos.ne')] at h
    have hd := (mul_eq_zero.mp (hy_stat i hii0)).resolve_left hp_pos.ne'
    refine ⟨?_, hd⟩
    simp only [qPoly_apply]; dsimp [lam]; linarith


end Papers.arxiv_2212_05820
