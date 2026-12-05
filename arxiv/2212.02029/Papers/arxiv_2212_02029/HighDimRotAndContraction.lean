module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Livschitz, Weiqing Gu, "The LG
   Fibration", arXiv:2212.02029, https://arxiv.org/abs/2212.02029. Original paper copyright (c)
   2022 Daniel Livschitz, Weiqing Gu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02029.LGDefs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Section 4.1–4.2: High-Dimensional Multicomplex Rotations and Contraction

Formalization of Sections 4.1–4.2 (`main.tex`, lines 510–712) of Livschitz and Gu, *The LG
Fibration* (`arXiv:2212.02029`), verified under standard Lean axioms:

- **Section 4.1**: `multicomplex_basis_laws`, `simpleRotGroup_mem_sphere`,
  `simpleRotGroup_fundamentalDomain_bijOn`, `simpleRot_partialFactor_one`,
  `simpleRot_partialFactor_step`, `simpleRot_partialFactor`, `mem_simpleRotGroup_iff_partialFactor`.
- **Section 4.2**: `spPlusVec_image_spPlusBox`, `spPlusSphere_image_spPlusBox`,
  `spPlusVec_hemi_dichotomy`, `spFullVec_image_spFullBox`, `spFullSphere_image_spFullBox`,
  worked `S^7 → S^7_{G_3}` example, `thetaSet1Based` partition laws,
  `contractionGen_eq_explicit_prod`, and `contractionGen_image_spFullBox_eq_univ`.
-/

public section

namespace Papers.arxiv_2212_02029

/-! ### Section 4.1: Rotations in Multicomplex Space and Proof of Equality -/

section MulticomplexRotations

/-- Fundamental algebraic properties of `Multicomplex ℝ n` (`main.tex`, lines 523–535). -/
theorem multicomplex_basis_laws (n : ℕ) :
    (∀ k : Fin n, Multicomplex.unit ℝ n k ^ 2 = -1) ∧
      (∀ m k : Fin n,
        Multicomplex.unit ℝ n m * Multicomplex.unit ℝ n k =
          Multicomplex.unit ℝ n k * Multicomplex.unit ℝ n m) ∧
      Function.Injective (Multicomplex.unit ℝ n) ∧
      Module.finrank ℝ (Multicomplex ℝ n) = 2 ^ n ∧
      ∀ x : Multicomplex ℝ n,
        x = ∑ s : Finset (Fin n), Multicomplex.coord x s • Multicomplex.prodUnit ℝ n s :=
  ⟨fun k ↦ Multicomplex.unit_sq n k, fun m k ↦ Multicomplex.unit_comm n m k,
   Multicomplex.unit_injective n, Multicomplex.finrank_eq_two_pow n,
   fun x ↦ Multicomplex.repr_eq_sum x⟩

/-- Every point of `simpleRotGroup n` lies on the unit Euclidean sphere in `ℝ^(2^n)`. -/
theorem simpleRotGroup_mem_sphere {n : ℕ} {w : Multicomplex ℝ n} (hw : w ∈ simpleRotGroup n) :
    Multicomplex.toEuclidean n w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Finset (Fin n))) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]; exact norm_toEuclidean_eq_one_of_mem_simpleRotGroup hw

/-- `Multicomplex.rotProd n` restricts to a bijection from `Multicomplex.fundamentalDomain n`
onto `simpleRotGroup n` (`main.tex`, lines 541–550). -/
theorem simpleRotGroup_fundamentalDomain_bijOn (n : ℕ) :
    Set.BijOn (Multicomplex.rotProd n) (Multicomplex.fundamentalDomain n) (simpleRotGroup n) :=
  ⟨fun _ hθ ↦ (mem_simpleRotGroup_iff n _).mpr ⟨_, hθ, rfl⟩, Multicomplex.rotProd_injOn n,
   fun _ hw ↦ (mem_simpleRotGroup_iff n _).mp hw⟩

private lemma finset_Iio_last_eq (n : ℕ) :
    Finset.Iio (Fin.last n) = Finset.univ.map Fin.castSuccEmb := by
  ext k; exact Fin.lastCases (by simp) (fun _ ↦ by simp) k

private lemma finset_Iio_castSucc_eq (n : ℕ) (j : Fin n) :
    Finset.Iio j.castSucc = (Finset.Iio j).map Fin.castSuccEmb := by
  ext k; exact Fin.lastCases (by simp) (fun _ ↦ by simp [Fin.castSucc_lt_castSucc_iff]) k

private lemma finset_Ioi_castSucc_eq (n : ℕ) (j : Fin n) :
    Finset.Ioi j.castSucc = insert (Fin.last n) ((Finset.Ioi j).map Fin.castSuccEmb) := by
  ext k; exact Fin.lastCases (by simp [Fin.castSucc_lt_last])
    (fun _ ↦ by simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, Fin.le_last]) k

/-- Base case `n = 1` of the inductive partial-factorization equality (`main.tex`,
lines 564–576). -/
theorem simpleRot_partialFactor_one (θ : Fin 1 → ℝ) :
    Multicomplex.rotProd 1 θ =
      algebraMap ℝ (Multicomplex ℝ 1) (Real.cos (θ 0)) +
        Real.sin (θ 0) • Multicomplex.unit ℝ 1 0 ∧
      algebraMap ℝ (Multicomplex ℝ 1) (∏ k : Fin 1, Real.cos (θ k)) +
        ∑ k : Fin 1, Multicomplex.unit ℝ 1 k *
          ((Real.sin (θ k) * ∏ ℓ ∈ Finset.Ioi k, Real.cos (θ ℓ)) •
            ∏ m ∈ Finset.Iio k, Multicomplex.expUnit 1 m (θ m)) =
        algebraMap ℝ (Multicomplex ℝ 1) (Real.cos (θ 0)) +
          Real.sin (θ 0) • Multicomplex.unit ℝ 1 0 ∧
      Multicomplex.rotProd 1 θ =
        algebraMap ℝ (Multicomplex ℝ 1) (∏ k : Fin 1, Real.cos (θ k)) +
          ∑ k : Fin 1, Multicomplex.unit ℝ 1 k *
            ((Real.sin (θ k) * ∏ ℓ ∈ Finset.Ioi k, Real.cos (θ ℓ)) •
              ∏ m ∈ Finset.Iio k, Multicomplex.expUnit 1 m (θ m)) := by
  refine ⟨by rw [Multicomplex.rotProd_def, Fin.prod_univ_one, Multicomplex.expUnit_def],
    ?_, Multicomplex.rotProd_eq_cos_add_sum 1 θ⟩
  simp only [Fin.prod_univ_one, Fin.sum_univ_one, show Finset.Ioi (0 : Fin 1) = ∅ by decide,
    show Finset.Iio (0 : Fin 1) = ∅ by decide, Finset.prod_empty, mul_one, one_mul,
    Algebra.smul_def, Algebra.commutes]

/-- Inductive step `n → n + 1` of the partial-factorization equality (`main.tex`,
lines 595–608). -/
theorem simpleRot_partialFactor_step (n : ℕ) (θ : Fin (n + 1) → ℝ) :
    (algebraMap ℝ (Multicomplex ℝ (n + 1)) (∏ k : Fin n, Real.cos (θ k.castSucc)) +
      ∑ k : Fin n, Multicomplex.unit ℝ (n + 1) k.castSucc *
        ((Real.sin (θ k.castSucc) * ∏ ℓ ∈ Finset.Ioi k, Real.cos (θ ℓ.castSucc)) •
          ∏ m ∈ Finset.Iio k, Multicomplex.expUnit (n + 1) m.castSucc (θ m.castSucc))) *
      (algebraMap ℝ (Multicomplex ℝ (n + 1)) (Real.cos (θ (Fin.last n))) +
        Real.sin (θ (Fin.last n)) • Multicomplex.unit ℝ (n + 1) (Fin.last n)) =
    algebraMap ℝ (Multicomplex ℝ (n + 1)) (∏ k : Fin (n + 1), Real.cos (θ k)) +
      ∑ k : Fin (n + 1), Multicomplex.unit ℝ (n + 1) k *
        ((Real.sin (θ k) * ∏ ℓ ∈ Finset.Ioi k, Real.cos (θ ℓ)) •
          ∏ m ∈ Finset.Iio k, Multicomplex.expUnit (n + 1) m (θ m)) := by
  let θ' : Fin n → ℝ := fun j ↦ θ j.castSucc
  have hstep : Multicomplex.stepHom ℝ n (Multicomplex.rotProd n θ') =
      algebraMap ℝ (Multicomplex ℝ (n + 1)) (∏ k : Fin n, Real.cos (θ k.castSucc)) +
        ∑ k : Fin n, Multicomplex.unit ℝ (n + 1) k.castSucc *
          ((Real.sin (θ k.castSucc) * ∏ ℓ ∈ Finset.Ioi k, Real.cos (θ ℓ.castSucc)) •
            ∏ m ∈ Finset.Iio k, Multicomplex.expUnit (n + 1) m.castSucc (θ m.castSucc)) := by
    rw [Multicomplex.rotProd_eq_cos_add_sum]
    simp only [map_add, AlgHom.commutes, map_sum, map_mul, map_smul, map_prod,
      Multicomplex.unit_castSucc, Multicomplex.expUnit_castSucc, θ']
  have hS_prod : Multicomplex.stepHom ℝ n (Multicomplex.rotProd n θ') =
      ∏ m ∈ Finset.Iio (Fin.last n), Multicomplex.expUnit (n + 1) m (θ m) := by
    rw [Multicomplex.rotProd_def, map_prod, finset_Iio_last_eq, Finset.prod_map]
    exact Finset.prod_congr rfl fun j _ ↦ (Multicomplex.expUnit_castSucc n j (θ' j)).symm
  rw [← hstep, mul_add]
  have hfirst : Multicomplex.stepHom ℝ n (Multicomplex.rotProd n θ') *
      algebraMap ℝ (Multicomplex ℝ (n + 1)) (Real.cos (θ (Fin.last n))) =
      algebraMap ℝ (Multicomplex ℝ (n + 1)) (∏ k : Fin (n + 1), Real.cos (θ k)) +
        ∑ j : Fin n, Multicomplex.unit ℝ (n + 1) j.castSucc *
          ((Real.sin (θ j.castSucc) * ∏ ℓ ∈ Finset.Ioi j.castSucc, Real.cos (θ ℓ)) •
            ∏ m ∈ Finset.Iio j.castSucc, Multicomplex.expUnit (n + 1) m (θ m)) := by
    rw [hstep, add_mul, ← map_mul, Fin.prod_univ_castSucc, Finset.sum_mul]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [finset_Ioi_castSucc_eq, Finset.prod_insert (by simp), Finset.prod_map,
      finset_Iio_castSucc_eq, Finset.prod_map]
    simp only [Fin.castSuccEmb_apply, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
      smul_smul]; congr 1; ring
  have hsecond : Multicomplex.stepHom ℝ n (Multicomplex.rotProd n θ') *
      (Real.sin (θ (Fin.last n)) • Multicomplex.unit ℝ (n + 1) (Fin.last n)) =
      Multicomplex.unit ℝ (n + 1) (Fin.last n) *
        ((Real.sin (θ (Fin.last n)) * ∏ ℓ ∈ Finset.Ioi (Fin.last n), Real.cos (θ ℓ)) •
          ∏ m ∈ Finset.Iio (Fin.last n), Multicomplex.expUnit (n + 1) m (θ m)) := by
    rw [hS_prod, show Finset.Ioi (Fin.last n) = ∅ by ext k; simp [Fin.not_lt.mpr (Fin.le_last k)],
      Finset.prod_empty, mul_one, Algebra.mul_smul_comm,
      mul_comm _ (Multicomplex.unit ℝ (n + 1) (Fin.last n)), ← Algebra.mul_smul_comm]
  rw [hfirst, hsecond, Fin.sum_univ_castSucc, add_assoc]

/-- Full partial-factorization theorem (`main.tex`, line 610). -/
theorem simpleRot_partialFactor (n : ℕ) (θ : Fin n → ℝ) :
    Multicomplex.rotProd n θ =
      algebraMap ℝ (Multicomplex ℝ n) (∏ k : Fin n, Real.cos (θ k)) +
        ∑ k : Fin n, Multicomplex.unit ℝ n k *
          ((Real.sin (θ k) * ∏ ℓ ∈ Finset.Ioi k, Real.cos (θ ℓ)) •
            ∏ m ∈ Finset.Iio k, Multicomplex.expUnit n m (θ m)) :=
  Multicomplex.rotProd_eq_cos_add_sum n θ

/-- Membership in `simpleRotGroup n` via partial factorization (`main.tex`, line 549). -/
theorem mem_simpleRotGroup_iff_partialFactor (n : ℕ) (w : Multicomplex ℝ n) :
    w ∈ simpleRotGroup n ↔
      ∃ θ ∈ Multicomplex.fundamentalDomain n,
        algebraMap ℝ (Multicomplex ℝ n) (∏ k : Fin n, Real.cos (θ k)) +
          ∑ k : Fin n, Multicomplex.unit ℝ n k *
            ((Real.sin (θ k) * ∏ ℓ ∈ Finset.Ioi k, Real.cos (θ ℓ)) •
              ∏ m ∈ Finset.Iio k, Multicomplex.expUnit n m (θ m)) = w := by
  simp_rw [mem_simpleRotGroup_iff, ← simpleRot_partialFactor]

end MulticomplexRotations

/-! ### Section 4.2: Positive Hemisphere, Full Particular Orientation, and Contraction -/

section ParticularSpheres

private noncomputable def spSplitLeft {n : ℕ} (x : EuclideanSpace ℝ (Fin (2 ^ (n + 1)))) :
    EuclideanSpace ℝ (Fin (2 ^ n)) :=
  (EuclideanSpace.equiv (Fin (2 ^ n)) ℝ).symm fun i ↦
    x ⟨i.val, by have := Nat.pow_succ 2 n; have := i.isLt; omega⟩

private noncomputable def spSplitRight {n : ℕ} (x : EuclideanSpace ℝ (Fin (2 ^ (n + 1)))) :
    EuclideanSpace ℝ (Fin (2 ^ n)) :=
  (EuclideanSpace.equiv (Fin (2 ^ n)) ℝ).symm fun i ↦
    x ⟨2 ^ n + i.val, by have := Nat.pow_succ 2 n; have := i.isLt; omega⟩

private lemma norm_sq_spSplit (n : ℕ) (x : EuclideanSpace ℝ (Fin (2 ^ (n + 1)))) :
    ‖spSplitLeft x‖ ^ 2 + ‖spSplitRight x‖ ^ 2 = ‖x‖ ^ 2 := by
  have he : 2 ^ n + 2 ^ n = 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Fintype.sum_equiv (Fin.castOrderIso he).toEquiv (fun i ↦ ‖x (Fin.cast he i)‖ ^ 2)
      (fun j ↦ ‖x j‖ ^ 2) (fun _ ↦ rfl), Fin.sum_univ_add]; rfl

private def spJoinAngles {n : ℕ} (θL θR : Fin (2 ^ n - 1) → ℝ) (α : ℝ) :
    Fin (2 ^ (n + 1) - 1) → ℝ := fun k ↦
  if h1 : k.val < 2 ^ n - 1 then θL ⟨k.val, h1⟩
  else if h2 : k.val < 2 ^ (n + 1) - 2 then θR ⟨k.val - (2 ^ n - 1), by
    have := Nat.one_le_two_pow (n := n); have := Nat.pow_succ 2 n; omega⟩ else α

private lemma spLeftAngles_spJoinAngles {n : ℕ} (θL θR : Fin (2 ^ n - 1) → ℝ) (α : ℝ) :
    spLeftAngles (spJoinAngles θL θR α) = θL := by
  ext i; simp [spLeftAngles_apply, spJoinAngles, i.isLt]

private lemma spRightAngles_spJoinAngles {n : ℕ} (θL θR : Fin (2 ^ n - 1) → ℝ) (α : ℝ) :
    spRightAngles (spJoinAngles θL θR α) = θR := by
  ext i; have := Nat.one_le_two_pow (n := n); have := Nat.pow_succ 2 n; have := i.isLt
  simp [spRightAngles_apply, spJoinAngles, show ¬ ((2 ^ n - 1) + i.val < 2 ^ n - 1) by omega,
    show (2 ^ n - 1) + i.val < 2 ^ (n + 1) - 2 by omega]

private lemma spLastAngle_spJoinAngles {n : ℕ} (θL θR : Fin (2 ^ n - 1) → ℝ) (α : ℝ) :
    spLastAngle (spJoinAngles θL θR α) = α := by
  rw [spLastAngle_def, spJoinAngles]; have := Nat.one_le_two_pow (n := n)
  have := Nat.pow_succ 2 n; simp [show ¬ (2 ^ (n + 1) - 2 < 2 ^ n - 1) by omega]

private lemma spJoinAngles_mem_spPlusBox {n : ℕ} {θL θR : Fin (2 ^ n - 1) → ℝ} {α : ℝ}
    (hL : θL ∈ spPlusBox n) (hR : θR ∈ spPlusBox n) (hα : α ∈ Set.Ico (0 : ℝ) Real.pi) :
    spJoinAngles θL θR α ∈ spPlusBox (n + 1) :=
  mem_spPlusBox_succ_iff.mpr ⟨by rwa [spLeftAngles_spJoinAngles],
    by rwa [spRightAngles_spJoinAngles], by rwa [spLastAngle_spJoinAngles]⟩

private lemma spJoinAngles_mem_spFullBox {n : ℕ} {θL θR : Fin (2 ^ (n + 1) - 1) → ℝ} {α : ℝ}
    (hL : θL ∈ spPlusBox (n + 1)) (hR : θR ∈ spFullBox (n + 1))
    (hα : α ∈ Set.Icc (0 : ℝ) Real.pi) : spJoinAngles θL θR α ∈ spFullBox (n + 2) :=
  (mem_spFullBox_succ_succ_iff _).mpr ⟨by rwa [spLeftAngles_spJoinAngles],
    by rwa [spRightAngles_spJoinAngles], by rwa [spLastAngle_spJoinAngles]⟩

private lemma eq_of_join_blocks {n : ℕ} {x y : EuclideanSpace ℝ (Fin (2 ^ (n + 1)))}
    (hL : ∀ i : Fin (2 ^ n), y ⟨i.val, by have := Nat.pow_succ 2 n; have := i.isLt; omega⟩ =
      spSplitLeft x i)
    (hR : ∀ i : Fin (2 ^ n), y ⟨2 ^ n + i.val, by
      have := Nat.pow_succ 2 n; have := i.isLt; omega⟩ = spSplitRight x i) : y = x := by
  ext i; have := Nat.pow_succ 2 n; by_cases hi : i.val < 2 ^ n
  · simpa [spSplitLeft] using hL ⟨i.val, hi⟩
  · simpa [spSplitRight, show (⟨2 ^ n + (i.val - 2 ^ n), by omega⟩ : Fin (2 ^ (n + 1))) = i
      from Fin.ext (by dsimp only; omega)] using hR ⟨i.val - 2 ^ n, by omega⟩

private lemma spPlusVec_joinAngles_eq {n : ℕ} {θL θR : Fin (2 ^ n - 1) → ℝ} {α : ℝ}
    {x : EuclideanSpace ℝ (Fin (2 ^ (n + 1)))} (hL : Real.cos α • spPlusVec n θL = spSplitLeft x)
    (hR : Real.sin α • spPlusVec n θR = spSplitRight x) :
    spPlusVec (n + 1) (spJoinAngles θL θR α) = x :=
  eq_of_join_blocks
    (fun i ↦ by rw [spPlusVec_succ_left, spLeftAngles_spJoinAngles, spLastAngle_spJoinAngles]
                simpa [smul_eq_mul] using congrArg (fun q : EuclideanSpace ℝ _ ↦ q i) hL)
    (fun i ↦ by rw [spPlusVec_succ_right, spRightAngles_spJoinAngles, spLastAngle_spJoinAngles]
                simpa [smul_eq_mul] using congrArg (fun q : EuclideanSpace ℝ _ ↦ q i) hR)

private lemma spFullVec_joinAngles_eq {n : ℕ} {θL θR : Fin (2 ^ n - 1) → ℝ} {α : ℝ}
    {x : EuclideanSpace ℝ (Fin (2 ^ (n + 1)))} (hL : Real.cos α • spPlusVec n θL = spSplitLeft x)
    (hR : Real.sin α • spFullVec n θR = spSplitRight x) :
    spFullVec (n + 1) (spJoinAngles θL θR α) = x :=
  eq_of_join_blocks
    (fun i ↦ by rw [spFullVec_succ_left, spLeftAngles_spJoinAngles, spLastAngle_spJoinAngles]
                simpa [smul_eq_mul] using congrArg (fun q : EuclideanSpace ℝ _ ↦ q i) hL)
    (fun i ↦ by rw [spFullVec_succ_right, spRightAngles_spJoinAngles, spLastAngle_spJoinAngles]
                simpa [smul_eq_mul] using congrArg (fun q : EuclideanSpace ℝ _ ↦ q i) hR)

private lemma zero_mem_spPlusBox (n : ℕ) : (0 : Fin (2 ^ n - 1) → ℝ) ∈ spPlusBox n :=
  mem_spPlusBox_iff.mpr fun _ ↦ ⟨le_rfl, Real.pi_pos⟩

private lemma unitVec_spec {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    (‖v‖⁻¹ • v) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ∧ ‖v‖ • (‖v‖⁻¹ • v) = v :=
  have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  ⟨by simp [norm_smul, inv_mul_cancel₀ hv0], by rw [smul_smul, mul_inv_cancel₀ hv0, one_smul]⟩

private lemma sphere_lastNonzeroPos_dichotomy (n : ℕ) {y : EuclideanSpace ℝ (Fin (2 ^ n))}
    (hy : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 ^ n))) 1) :
    (y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 ^ n))) 1 ∧
      ∃ k : Fin (2 ^ n), 0 < y k ∧ ∀ j : Fin (2 ^ n), k < j → y j = 0) ∨
    (-y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 ^ n))) 1 ∧
      ∃ k : Fin (2 ^ n), 0 < (-y) k ∧ ∀ j : Fin (2 ^ n), k < j → (-y) j = 0) := by
  let S : Finset (Fin (2 ^ n)) := Finset.univ.filter fun j ↦ y j ≠ 0
  have hS : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ by
    simp [Finset.eq_empty_iff_forall_notMem, S] at h
    have := mem_sphere_zero_iff_norm.mp hy; simp [show y = 0 from by ext j; exact h j] at this
  let k := S.max' hS
  have hzero : ∀ j : Fin (2 ^ n), k < j → y j = 0 := fun j hj ↦ by
    by_contra hne
    exact not_lt_of_ge (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)) hj
  rcases lt_or_gt_of_ne (Finset.mem_filter.mp (Finset.max'_mem S hS)).2 with hk_neg | hk_pos
  · exact Or.inr ⟨by simpa [Metric.mem_sphere, dist_zero_right, norm_neg] using hy,
      k, by simpa using neg_pos.mpr hk_neg, fun j hj ↦ by simp [hzero j hj]⟩
  · exact Or.inl ⟨hy, k, hk_pos, hzero⟩

private lemma sp_glue_nonzero_right {n : ℕ}
    (ihPlus : ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 ^ n))) 1,
      y ∈ spPlusVec n '' spPlusBox n ∨ -y ∈ spPlusVec n '' spPlusBox n)
    {u v wR : EuclideanSpace ℝ (Fin (2 ^ n))}
    (hsum : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1) (hv : v ≠ 0) (hwR : ‖v‖ • wR = v) :
    ∃ θL ∈ spPlusBox n, ∃ α ∈ Set.Ico (0 : ℝ) Real.pi,
      Real.cos α • spPlusVec n θL = u ∧ Real.sin α • wR = v := by
  by_cases hu : u = 0
  · have hv1 : ‖v‖ = 1 := by rw [hu, norm_zero] at hsum; nlinarith [norm_nonneg v]
    exact ⟨0, zero_mem_spPlusBox n, Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩,
      by simp [hu], by simpa [hv1] using hwR⟩
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu; have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hu_lt : ‖u‖ < 1 := by nlinarith
    have hsin : Real.sin (Real.arccos ‖u‖) = ‖v‖ := by
      rw [Real.sin_arccos, show 1 - ‖u‖ ^ 2 = ‖v‖ ^ 2 by linarith, Real.sqrt_sq hv_pos.le]
    have hcos := Real.cos_arccos (by linarith [norm_nonneg u] : -1 ≤ ‖u‖) hu_lt.le
    obtain ⟨huhat_mem, huhat_eq⟩ := unitVec_spec hu
    rcases ihPlus (‖u‖⁻¹ • u) huhat_mem with ⟨θL, hθL, hθL_eq⟩ | ⟨θL, hθL, hθL_eq⟩
    · exact ⟨θL, hθL, Real.arccos ‖u‖, ⟨Real.arccos_nonneg _,
        (Real.arccos_lt_pi_div_two.mpr hu_pos).trans (by linarith [Real.pi_pos])⟩,
        by rw [hcos, hθL_eq, huhat_eq], by rw [hsin]; exact hwR⟩
    · exact ⟨θL, hθL, Real.pi - Real.arccos ‖u‖,
        ⟨by linarith [Real.arccos_le_pi ‖u‖], by linarith [Real.arccos_pos.mpr hu_lt]⟩,
        by rw [Real.cos_pi_sub, hcos, hθL_eq, smul_neg, neg_smul, neg_neg, huhat_eq],
        by rw [Real.sin_pi_sub, hsin]; exact hwR⟩

/-- Exact characterization of the positive hemisphere `S^(2^n - 1)_{p+}` (`main.tex`,
line 633): unit vectors in `ℝ^(2^n)` whose last nonzero coordinate is strictly positive. -/
theorem spPlusVec_image_spPlusBox (n : ℕ) :
    spPlusVec n '' spPlusBox n =
      {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 ^ n))) 1 |
        ∃ k : Fin (2 ^ n), 0 < x k ∧ ∀ j : Fin (2 ^ n), k < j → x j = 0} := by
  induction n with
  | zero =>
    ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, spPlusVec_zero_dim, Metric.mem_sphere,
      dist_zero_right]
    refine ⟨fun ⟨_, _, h⟩ ↦ ⟨h ▸ by simp, 0, h ▸ by simp, fun j hj ↦
        absurd hj (by simp [Fin.fin_one_eq_zero j])⟩, fun ⟨hx1, k, hk_pos, _⟩ ↦ ?_⟩
    obtain rfl : k = 0 := Fin.fin_one_eq_zero k
    have hx0 : x 0 = 1 := (sq_eq_one_iff.mp (by
      simpa [hx1] using (EuclideanSpace.norm_sq_eq x).symm)).resolve_right (by linarith)
    exact ⟨0, zero_mem_spPlusBox 0, by ext i; rw [Fin.fin_one_eq_zero i]; simp [hx0]⟩
  | succ n ih =>
    ext x; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
    · rintro ⟨θ, hθ, rfl⟩; refine ⟨spPlusVec_mem_sphere (n + 1) θ, ?_⟩
      rw [mem_spPlusBox_succ_iff] at hθ
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
      by_cases hα : spLastAngle θ = 0
      · obtain ⟨_, k, hk_pos, hk_zero⟩ : spPlusVec n (spLeftAngles θ) ∈
            {y ∈ Metric.sphere 0 1 | ∃ k, 0 < y k ∧ ∀ j, k < j → y j = 0} := ih ▸ ⟨_, hθ.1, rfl⟩
        refine ⟨⟨k.val, by omega⟩, by simpa [spPlusVec_succ_left, hα] using hk_pos, fun j hj ↦ ?_⟩
        by_cases hjL : j.val < 2 ^ n
        · rw [show j = ⟨(⟨j.val, hjL⟩ : Fin (2 ^ n)).val, by omega⟩ from rfl,
            spPlusVec_succ_left, hk_zero ⟨j.val, hjL⟩ hj, mul_zero]
        · rw [show j = ⟨2 ^ n + (⟨j.val - 2 ^ n, by omega⟩ : Fin (2 ^ n)).val, by omega⟩ from
              Fin.ext (by dsimp only; omega), spPlusVec_succ_right, hα, Real.sin_zero, zero_mul]
      · have hsin : 0 < Real.sin (spLastAngle θ) :=
          Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hθ.2.2.1 (Ne.symm hα)) hθ.2.2.2
        obtain ⟨_, k, hk_pos, hk_zero⟩ : spPlusVec n (spRightAngles θ) ∈
            {y ∈ Metric.sphere 0 1 | ∃ k, 0 < y k ∧ ∀ j, k < j → y j = 0} := ih ▸ ⟨_, hθ.2.1, rfl⟩
        refine ⟨⟨2 ^ n + k.val, by omega⟩,
          by rw [spPlusVec_succ_right]; exact mul_pos hsin hk_pos, fun j hj ↦ ?_⟩
        have hlt : k.val < j.val - 2 ^ n := by have : 2 ^ n + k.val < j.val := hj; omega
        rw [show j = ⟨2 ^ n + (⟨j.val - 2 ^ n, by omega⟩ : Fin (2 ^ n)).val, by omega⟩ from
            Fin.ext (by dsimp only; omega), spPlusVec_succ_right,
          hk_zero ⟨j.val - 2 ^ n, by omega⟩ (Fin.mk_lt_mk.mpr hlt), mul_zero]
    · rintro ⟨hx, k, hk_pos, hk_zero⟩; rw [Metric.mem_sphere, dist_zero_right] at hx
      let u := spSplitLeft x; let v := spSplitRight x
      have hsum : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1 := by simpa [u, v, hx] using norm_sq_spSplit n x
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
      by_cases hv : v = 0
      · have hkL : k.val < 2 ^ n := by
          by_contra hge
          have hvz : v ⟨k.val - 2 ^ n, by omega⟩ = 0 := by simp [hv]
          have hidx : (⟨2 ^ n + (k.val - 2 ^ n), by omega⟩ : Fin (2 ^ (n + 1))) = k :=
            Fin.ext (by dsimp only; omega)
          exact hk_pos.ne' (hidx ▸ (hvz : x ⟨2 ^ n + (k.val - 2 ^ n), _⟩ = 0))
        have hu1 : u ∈ Metric.sphere 0 1 :=
          mem_sphere_zero_iff_norm.mpr (by rw [hv, norm_zero] at hsum; nlinarith [norm_nonneg u])
        obtain ⟨θL, hθL, hθL_eq⟩ : u ∈ spPlusVec n '' spPlusBox n :=
          ih ▸ ⟨hu1, ⟨k.val, hkL⟩, hk_pos, fun j hj ↦ hk_zero ⟨j.val, by omega⟩ hj⟩
        exact ⟨spJoinAngles θL 0 0, spJoinAngles_mem_spPlusBox hθL (zero_mem_spPlusBox n)
          ⟨le_rfl, Real.pi_pos⟩, spPlusVec_joinAngles_eq (by rw [Real.cos_zero, one_smul, hθL_eq])
            (by rw [Real.sin_zero, zero_smul]; exact hv.symm)⟩
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have hkR : 2 ^ n ≤ k.val := by
          by_contra hk_lt; apply hv; ext j
          exact hk_zero ⟨2 ^ n + j.val, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        obtain ⟨hvhat_mem, hvhat_eq⟩ := unitVec_spec hv
        obtain ⟨θR, hθR, hθR_eq⟩ : (‖v‖⁻¹ • v) ∈ spPlusVec n '' spPlusBox n := by
          rw [ih]; refine ⟨hvhat_mem, ⟨k.val - 2 ^ n, by omega⟩, ?_, fun j hj ↦ ?_⟩
          · simpa [v, spSplitRight, show (⟨2 ^ n + (k.val - 2 ^ n), by omega⟩ : Fin (2 ^ (n + 1)))
              = k from Fin.ext (by dsimp only; omega)] using mul_pos (inv_pos.mpr hv_pos) hk_pos
          · simp [v, spSplitRight, hk_zero ⟨2 ^ n + j.val, by omega⟩
              (Fin.mk_lt_mk.mpr (by have : k.val - 2 ^ n < j.val := hj; omega))]
        obtain ⟨θL, hθL, α, hα, hL_eq, hR_eq⟩ := sp_glue_nonzero_right
          (fun y hy ↦ ih ▸ sphere_lastNonzeroPos_dichotomy n hy) hsum hv (hθR_eq ▸ hvhat_eq)
        exact ⟨spJoinAngles θL θR α, spJoinAngles_mem_spPlusBox hθL hθR hα,
          spPlusVec_joinAngles_eq hL_eq hR_eq⟩

/-- Sphere-valued version of `spPlusVec_image_spPlusBox`. -/
theorem spPlusSphere_image_spPlusBox (n : ℕ) :
    spPlusSphere n '' spPlusBox n =
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 ^ n))) 1 |
        ∃ k : Fin (2 ^ n), 0 < (x : EuclideanSpace ℝ (Fin (2 ^ n))) k ∧
          ∀ j : Fin (2 ^ n), k < j → (x : EuclideanSpace ℝ (Fin (2 ^ n))) j = 0} := by
  ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.ext_iff, coe_spPlusSphere]
  simpa [Set.mem_image, Set.mem_ofPred_eq, Metric.mem_sphere, dist_zero_right,
    mem_sphere_zero_iff_norm.mp x.2] using congrArg
    ((x : EuclideanSpace ℝ (Fin (2 ^ n))) ∈ ·) (spPlusVec_image_spPlusBox n)

/-- Antipodal dichotomy for `S^(2^n - 1)_{p+}`: every `x ∈ S^(2^n - 1)` satisfies either
`x ∈ spPlusVec n '' spPlusBox n` or `-x ∈ spPlusVec n '' spPlusBox n`. -/
theorem spPlusVec_hemi_dichotomy (n : ℕ) {x : EuclideanSpace ℝ (Fin (2 ^ n))}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 ^ n))) 1) :
    x ∈ spPlusVec n '' spPlusBox n ∨ -x ∈ spPlusVec n '' spPlusBox n := by
  rw [spPlusVec_image_spPlusBox]; exact sphere_lastNonzeroPos_dichotomy n hx

/-- Full-sphere surjectivity of the recursive particular orientation (`main.tex`, line 639):
for every `1 ≤ n`, `spFullVec n '' spFullBox n = S^(2^n - 1)`. -/
theorem spFullVec_image_spFullBox {n : ℕ} (hn : 1 ≤ n) :
    spFullVec n '' spFullBox n = Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 ^ n))) 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      ext x; simp only [Set.mem_image, Metric.mem_sphere, dist_zero_right]
      refine ⟨fun ⟨θ, _, hθ_eq⟩ ↦ hθ_eq ▸ norm_spFullVec 1 θ, fun hx1 ↦ ?_⟩
      have hsq : x 0 ^ 2 + x 1 ^ 2 = 1 := by
        simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hx1] using
          (EuclideanSpace.norm_sq_eq x).symm
      have hx0_le : -1 ≤ x 0 ∧ x 0 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
      let α : ℝ := if 0 ≤ x 1 then Real.arccos (x 0) else 2 * Real.pi - Real.arccos (x 0)
      refine ⟨fun _ ↦ α, (mem_spFullBox_one_iff _).mpr ?_, ?_⟩
      · dsimp only [α]; split_ifs
        · exact ⟨Real.arccos_nonneg _, (Real.arccos_le_pi _).trans_lt (by linarith [Real.pi_pos])⟩
        · exact ⟨by linarith [Real.arccos_le_pi (x 0), Real.pi_pos],
            by linarith [Real.arccos_pos.mpr (by nlinarith : x 0 < 1)]⟩
      · ext i; fin_cases i
        · change spFullVec 1 _ ⟨(0 : Fin 1).val, by decide⟩ = x 0
          rw [spFullVec_succ_left, spPlusVec_zero_dim, spLastAngle_def]; dsimp only [α]
          split_ifs <;> simp [Real.cos_arccos hx0_le.1 hx0_le.2]
        · change spFullVec 1 _ ⟨2 ^ 0 + (0 : Fin 1).val, by decide⟩ = x 1
          rw [spFullVec_succ_right, spFullVec_zero_dim, spLastAngle_def]; dsimp only [α]
          split_ifs with hx1_nn
          · simp [Real.sin_arccos, show 1 - x 0 ^ 2 = x 1 ^ 2 by linarith, Real.sqrt_sq hx1_nn]
          · simp [Real.sin_two_pi_sub, Real.sin_arccos, show 1 - x 0 ^ 2 = x 1 ^ 2 by linarith,
              Real.sqrt_sq_eq_abs, abs_of_neg (lt_of_not_ge hx1_nn)]
    | succ k =>
      let n := k + 1
      ext x; refine ⟨fun ⟨θ, _, hθ_eq⟩ ↦ hθ_eq ▸ spFullVec_mem_sphere (n + 1) θ, fun hx ↦ ?_⟩
      let u := spSplitLeft x; let v := spSplitRight x
      have hsum : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1 := by
        simpa [u, v, mem_sphere_zero_iff_norm.mp hx] using norm_sq_spSplit n x
      by_cases hv : v = 0
      · have hu1 : u ∈ Metric.sphere 0 1 :=
          mem_sphere_zero_iff_norm.mpr (by rw [hv, norm_zero] at hsum; nlinarith [norm_nonneg u])
        have h0R : (0 : Fin (2 ^ n - 1) → ℝ) ∈ spFullBox n :=
          spPlusBox_subset_spFullBox n (zero_mem_spPlusBox n)
        rcases spPlusVec_hemi_dichotomy n hu1 with ⟨θL, hθL, hθL_eq⟩ | ⟨θL, hθL, hθL_eq⟩
        · exact ⟨spJoinAngles θL 0 0, spJoinAngles_mem_spFullBox hθL h0R ⟨le_rfl, Real.pi_pos.le⟩,
            spFullVec_joinAngles_eq (by rw [Real.cos_zero, one_smul, hθL_eq])
              (by rw [Real.sin_zero, zero_smul]; exact hv.symm)⟩
        · exact ⟨spJoinAngles θL 0 Real.pi,
            spJoinAngles_mem_spFullBox hθL h0R ⟨Real.pi_pos.le, le_rfl⟩,
            spFullVec_joinAngles_eq (by rw [Real.cos_pi, hθL_eq, neg_one_smul, neg_neg])
              (by rw [Real.sin_pi, zero_smul]; exact hv.symm)⟩
      · obtain ⟨hvhat_mem, hvhat_eq⟩ := unitVec_spec hv
        obtain ⟨θR, hθR, hθR_eq⟩ : (‖v‖⁻¹ • v) ∈ spFullVec n '' spFullBox n :=
          (ih (by omega : 1 ≤ n)) ▸ hvhat_mem
        obtain ⟨θL, hθL, α, hα, hL_eq, hR_eq⟩ := sp_glue_nonzero_right
          (fun y hy ↦ spPlusVec_hemi_dichotomy n hy) hsum hv (hθR_eq ▸ hvhat_eq)
        exact ⟨spJoinAngles θL θR α, spJoinAngles_mem_spFullBox hθL hθR ⟨hα.1, hα.2.le⟩,
          spFullVec_joinAngles_eq hL_eq hR_eq⟩

/-- Sphere-valued surjectivity of `spFullSphere n` on `spFullBox n` for `1 ≤ n`. -/
theorem spFullSphere_image_spFullBox {n : ℕ} (hn : 1 ≤ n) :
    spFullSphere n '' spFullBox n = Set.univ := by
  ext x; simp only [Set.mem_image, Set.mem_univ, iff_true, Subtype.ext_iff, coe_spFullSphere]
  exact (Set.mem_image _ _ _).mp <| (spFullVec_image_spFullBox hn).symm ▸ x.2

end ParticularSpheres

/-! ### Section 4.2: Worked Example `S^7 → S^7_{G_3}` -/

section WorkedExampleS7

/-- Explicit 8-coordinate formula for `spFullVec 3 θ` (`main.tex`, lines 649–657). -/
theorem spFullVec_three_apply (θ : Fin 7 → ℝ) :
    spFullVec 3 θ = (EuclideanSpace.equiv (Fin 8) ℝ).symm
      ![Real.cos (θ 0) * Real.cos (θ 2) * Real.cos (θ 6),
        Real.sin (θ 0) * Real.cos (θ 2) * Real.cos (θ 6),
        Real.cos (θ 1) * Real.sin (θ 2) * Real.cos (θ 6),
        Real.sin (θ 1) * Real.sin (θ 2) * Real.cos (θ 6),
        Real.cos (θ 3) * Real.cos (θ 5) * Real.sin (θ 6),
        Real.sin (θ 3) * Real.cos (θ 5) * Real.sin (θ 6),
        Real.cos (θ 4) * Real.sin (θ 5) * Real.sin (θ 6),
        Real.sin (θ 4) * Real.sin (θ 5) * Real.sin (θ 6)] := by
  ext i; fin_cases i <;>
    simp [Fin.addCases, spFullVec_succ, spPlusVec_succ, Geometry.Sphere.polysphericalJoinVec_apply,
      spLastAngle_def, spLeftAngles_apply, spRightAngles_apply] <;> ring

private lemma contractionAngles_three_lt_pi {θ : Fin 7 → ℝ} (h6 : θ 6 ≠ Real.pi) :
    contractionAngles 3 (by decide) θ = ![θ 4, θ 2, θ 6] := by
  ext k; fin_cases k
  · simpa [h6] using contractionAngles_apply_zero (by decide : 2 ≤ 3) θ
  · simpa [h6] using contractionAngles_apply_pos (n := 3) (by decide) θ (k := 1) (by decide)
  · simpa [h6] using contractionAngles_apply_pos (n := 3) (by decide) θ (k := 2) (by decide)

/-- On `S^7`, when `θ 6 ≠ π`, `contractionGen 3 _ θ` equals
`e^{i₁ θ₅} · e^{i₂ θ₃} · e^{i₃ θ₇}` (`main.tex`, line 673). -/
theorem contractionGen_three_lt_pi {θ : Fin 7 → ℝ} (h6 : θ 6 ≠ Real.pi) :
    (contractionGen 3 (by decide) θ : Multicomplex ℝ 3) =
      Multicomplex.rotProd 3 ![θ 4, θ 2, θ 6] := by
  rw [contractionGen_coe, contractionAngles_three_lt_pi h6]

/-- All 8 standard multicomplex basis coordinates of `contractionGen 3 _ θ` when `θ 6 ≠ π`
(`main.tex`, line 670). -/
theorem contractionGen_three_coord {θ : Fin 7 → ℝ} (h6 : θ 6 ≠ Real.pi) :
    let w : Multicomplex ℝ 3 := contractionGen 3 (by decide) θ
    Multicomplex.coord w ∅ = Real.cos (θ 4) * Real.cos (θ 2) * Real.cos (θ 6) ∧
      Multicomplex.coord w {0} = Real.sin (θ 4) * Real.cos (θ 2) * Real.cos (θ 6) ∧
      Multicomplex.coord w {1} = Real.cos (θ 4) * Real.sin (θ 2) * Real.cos (θ 6) ∧
      Multicomplex.coord w {0, 1} = Real.sin (θ 4) * Real.sin (θ 2) * Real.cos (θ 6) ∧
      Multicomplex.coord w {2} = Real.cos (θ 4) * Real.cos (θ 2) * Real.sin (θ 6) ∧
      Multicomplex.coord w {0, 2} = Real.sin (θ 4) * Real.cos (θ 2) * Real.sin (θ 6) ∧
      Multicomplex.coord w {1, 2} = Real.cos (θ 4) * Real.sin (θ 2) * Real.sin (θ 6) ∧
      Multicomplex.coord w {0, 1, 2} = Real.sin (θ 4) * Real.sin (θ 2) * Real.sin (θ 6) := by
  intro w; dsimp [w]; rw [contractionGen_three_lt_pi h6]; simp only [Multicomplex.coord_rotProd]
  have hp3 : ∀ f : Fin 3 → ℝ, (∏ k ∈ ({0, 1, 2} : Finset (Fin 3)), f k) = f 0 * f 1 * f 2 :=
    fun f ↦ by rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide), mul_assoc]
  rw [show (∅ : Finset (Fin 3))ᶜ = {0, 1, 2} by decide, show ({0} : Finset (Fin 3))ᶜ = {1, 2} by
    decide, show ({1} : Finset (Fin 3))ᶜ = {0, 2} by decide, show ({0, 1} : Finset (Fin 3))ᶜ = {2}
    by decide, show ({2} : Finset (Fin 3))ᶜ = {0, 1} by decide, show ({0, 2} : Finset (Fin 3))ᶜ =
    {1} by decide, show ({1, 2} : Finset (Fin 3))ᶜ = {0} by decide,
    show ({0, 1, 2} : Finset (Fin 3))ᶜ = ∅ by decide]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hp3, Finset.prod_pair (by decide :
    (0 : Fin 3) ≠ 1), Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2), Finset.prod_pair
    (by decide : (1 : Fin 3) ≠ 2), mul_comm, mul_left_comm, mul_assoc]

/-- Fundamental-domain membership of `![θ 4, θ 2, θ 6]` (`main.tex`, line 676). -/
theorem contractionAngles_three_mem_fundamentalDomain {θ : Fin 7 → ℝ}
    (hθ : θ ∈ spFullBox 3) (h6 : θ 6 ≠ Real.pi) :
    ![θ 4, θ 2, θ 6] ∈ Multicomplex.fundamentalDomain 3 ∧
      θ 4 ∈ Set.Ico 0 (2 * Real.pi) ∧ θ 2 ∈ Set.Ico 0 Real.pi ∧ θ 6 ∈ Set.Ico 0 Real.pi := by
  have hmem := contractionAngles_mem_fundamentalDomain (by decide : 1 ≤ 3) hθ
  rw [contractionAngles_three_lt_pi h6, Multicomplex.mem_fundamentalDomain_iff] at hmem
  exact ⟨(Multicomplex.mem_fundamentalDomain_iff 3 _).mpr hmem, by simpa using hmem.1 (by decide),
    by simpa using hmem.2 1 (by decide), by simpa using hmem.2 2 (by decide)⟩

end WorkedExampleS7

/-! ### Section 4.2: Dyadic Index Partition and General Contraction Surjectivity -/

section DyadicPartitionAndContraction

/-- Sharp bounds on elements of `thetaSet1Based m ℓ` for `1 ≤ m` (`main.tex`, lines 683–686). -/
theorem thetaSet1Based_bounds {m ℓ k : ℕ} (hm : 1 ≤ m) (hk : k ∈ thetaSet1Based m ℓ) :
    2 ^ m - 1 ≤ k ∧ k ≤ 2 ^ (m + ℓ) - 1 - ℓ ∧ 1 ≤ k ∧ k ≤ 2 ^ (m + ℓ) - 1 := by
  induction ℓ generalizing k with
  | zero =>
    rw [thetaSet1Based_zero, Finset.mem_singleton] at hk; subst hk
    have hpow : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2; simp; omega
  | succ ℓ ih =>
    rw [thetaSet1Based_succ, Finset.mem_union, Finset.mem_image] at hk
    have h1 : ℓ + 1 < 2 ^ (ℓ + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (ℓ + 1) ≤ 2 ^ (m + ℓ) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpow_succ : 2 ^ (m + (ℓ + 1)) = 2 * 2 ^ (m + ℓ) := Nat.add_assoc m ℓ 1 ▸ Nat.pow_succ'
    have hpow_m : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
    rcases hk with ⟨k₀, hk₀, rfl⟩ | hk₀ <;> obtain ⟨_, _, _, _⟩ := ih hk₀ <;> omega

private lemma thetaShift_disjoint {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hbn : b ≤ n) :
    Disjoint ((thetaSet1Based a (n - a)).image (· + 2 ^ n - 1)) (thetaSet1Based b (n - b)) :=
  Finset.disjoint_left.mpr fun y hy1 hy2 ↦ by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy1
    have := (thetaSet1Based_bounds ha hx).2.2.1
    have hhi := (thetaSet1Based_bounds hb hy2).2.2.2
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [show b + (n - b) = n by omega] at hhi; omega

/-- Cardinality of `thetaSet1Based m ℓ` equals `2 ^ ℓ` for `1 ≤ m`. -/
theorem thetaSet1Based_card {m : ℕ} (hm : 1 ≤ m) (ℓ : ℕ) :
    (thetaSet1Based m ℓ).card = 2 ^ ℓ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have hinj : Function.Injective (· + 2 ^ (m + ℓ) - 1) := fun a b hab ↦ by
      dsimp only at hab; have : 1 ≤ 2 ^ (m + ℓ) := Nat.one_le_two_pow; omega
    have hdisj := thetaShift_disjoint hm hm (by omega : m ≤ m + ℓ)
    rw [show m + ℓ - m = ℓ by omega] at hdisj
    rw [thetaSet1Based_succ, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hinj, ih, pow_succ]; ring

/-- Pairwise disjointness of `thetaSet1Based m (n - m)` for `1 ≤ m₁ < m₂ ≤ n` (`main.tex`,
lines 680–686). -/
theorem thetaSet1Based_disjoint {n m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm : m₁ < m₂) (hm₂ : m₂ ≤ n) :
    Disjoint (thetaSet1Based m₁ (n - m₁)) (thetaSet1Based m₂ (n - m₂)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hm2_top : m₂ = n + 1
    · subst hm2_top; rw [Nat.sub_self, thetaSet1Based_zero, Finset.disjoint_singleton_right]
      intro hmem; have hhi := (thetaSet1Based_bounds hm₁ hmem).2.1
      rw [Nat.add_sub_cancel' (by omega)] at hhi
      have hpow : 2 ≤ 2 ^ (n + 1) := Nat.le_self_pow (Nat.succ_ne_zero n) 2; omega
    · have hm2_le : m₂ ≤ n := by omega
      have hinj : Function.Injective (· + 2 ^ n - 1) := fun a b hab ↦ by
        dsimp only at hab; have : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega
      rw [show n + 1 - m₁ = (n - m₁) + 1 by omega, show n + 1 - m₂ = (n - m₂) + 1 by omega,
        thetaSet1Based_succ, thetaSet1Based_succ, show m₁ + (n - m₁) = n by omega,
        show m₂ + (n - m₂) = n by omega]
      refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
        ⟨(Finset.disjoint_image hinj).mpr (ih hm2_le),
          thetaShift_disjoint hm₁ (by omega) hm2_le⟩,
        Finset.disjoint_union_right.mpr
          ⟨(thetaShift_disjoint (by omega) hm₁ (by omega)).symm, ih hm2_le⟩⟩

/-- The dyadic sets `thetaSet1Based m (n - m)` (`1 ≤ m ≤ n`) cover all of
`Finset.Icc 1 (2 ^ n - 1)` (`main.tex`, lines 680–686). -/
theorem thetaSet1Based_biUnion_eq_Icc {n : ℕ} (hn : 1 ≤ n) :
    (Finset.Icc 1 n).biUnion (fun m ↦ thetaSet1Based m (n - m)) = Finset.Icc 1 (2 ^ n - 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => ext k; simp
    | succ m =>
      have ih' := ih (by omega : 1 ≤ m + 1)
      have hIcc : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hIcc, Finset.biUnion_insert, Nat.sub_self, thetaSet1Based_zero]
      ext k; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_Icc]
      have hpow_n : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (Nat.succ_ne_zero m) 2
      have hpow_succ : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := Nat.pow_succ'
      refine ⟨?_, ?_⟩
      · rintro (rfl | ⟨j, hj, hk⟩)
        · omega
        · have hjb := (thetaSet1Based_bounds hj.1 hk).2.2
          rw [Nat.add_sub_cancel' (by omega : j ≤ m + 2)] at hjb; exact hjb
      · rintro ⟨hk1, hk2⟩
        by_cases htop : k = 2 ^ (m + 2) - 1
        · exact Or.inl htop
        · right; by_cases hleft : k ≤ 2 ^ (m + 1) - 1
          · obtain ⟨j, hj, hkj⟩ := Finset.mem_biUnion.mp (ih' ▸ Finset.mem_Icc.mpr ⟨hk1, hleft⟩)
            have hj' := Finset.mem_Icc.mp hj
            exact ⟨j, ⟨hj'.1, by omega⟩, by rw [show m + 2 - j = (m + 1 - j) + 1 by omega,
              thetaSet1Based_succ, Finset.mem_union]; exact Or.inr hkj⟩
          · let a := k - (2 ^ (m + 1) - 1)
            have ha_mem : a ∈ Finset.Icc 1 (2 ^ (m + 1) - 1) :=
              Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            rw [← ih'] at ha_mem; obtain ⟨j, hj, haj⟩ := Finset.mem_biUnion.mp ha_mem
            have hj' := Finset.mem_Icc.mp hj
            exact ⟨j, ⟨hj'.1, by omega⟩, by rw [show m + 2 - j = (m + 1 - j) + 1 by omega,
              thetaSet1Based_succ, Finset.mem_union, Finset.mem_image]; exact Or.inl ⟨a, haj,
              by rw [show j + (m + 1 - j) = m + 1 by omega]; dsimp [a]; omega⟩⟩

/-- Explicit multicomplex product formula for `contractionGen n hn θ` when `2 ≤ n` and
`θ ⟨2 ^ n - 2, _⟩ ≠ π` (`main.tex`, line 708). -/
theorem contractionGen_eq_explicit_prod {n : ℕ} (hn : 2 ≤ n) (θ : Fin (2 ^ n - 1) → ℝ)
    (hpi : θ ⟨2 ^ n - 2, by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hn; omega⟩ ≠ Real.pi) :
    (contractionGen n (by omega) θ : Multicomplex ℝ n) =
      Multicomplex.expUnit n ⟨0, by omega⟩
        (θ ⟨2 ^ n - n - 1, Nat.lt_sub_of_add_lt (by
          have := Nat.lt_two_pow_self (n := n); omega)⟩) *
        ∏ k : {k : Fin n // 0 < k.val},
          Multicomplex.expUnit n k.1
            (θ ⟨2 ^ (k.1.val + 1) - 2, by
              have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) k.1.isLt
              have := Nat.le_self_pow (Nat.succ_ne_zero k.1.val) 2; omega⟩) := by
  rw [contractionGen_coe, Multicomplex.rotProd_def, ← Finset.mul_prod_erase Finset.univ
    (fun k : Fin n ↦ Multicomplex.expUnit n k (contractionAngles n (by omega) θ k))
    (Finset.mem_univ ⟨0, by omega⟩),
    show contractionAngles n (by omega) θ ⟨0, by omega⟩ = θ ⟨2 ^ n - n - 1,
      Nat.lt_sub_of_add_lt (by have := Nat.lt_two_pow_self (n := n); omega)⟩ by
        rw [contractionAngles_apply_zero hn θ]; simp [hpi],
    show Finset.univ.erase (⟨0, by omega⟩ : Fin n) = Finset.univ.filter (0 < Fin.val ·) by
      ext k; simp [Fin.ext_iff, Nat.pos_iff_ne_zero]]
  congr 1; rw [← Finset.prod_coe_sort (Finset.univ.filter (0 < Fin.val ·))]
  refine (Fintype.prod_equiv (Equiv.subtypeEquivRight (by simp)) _ _ fun k ↦ ?_).symm
  simp [contractionAngles_apply_pos (by omega) θ k.2, hpi]

private lemma mem_spFullBox_of_pivot {n : ℕ} (hn : 1 ≤ n) {θ : Fin (2 ^ n - 1) → ℝ}
    (hpiv : θ ⟨2 ^ n - n - 1, Nat.lt_sub_of_add_lt (by
      have := Nat.lt_two_pow_self (n := n); omega)⟩ ∈ Set.Ico 0 (2 * Real.pi))
    (hother : ∀ j : Fin (2 ^ n - 1), j.val ≠ 2 ^ n - n - 1 → θ j ∈ Set.Ico 0 Real.pi) :
    θ ∈ spFullBox n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => rw [mem_spFullBox_one_iff]; simpa using hpiv
    | succ p =>
      rw [mem_spFullBox_succ_succ_iff]
      have hpow1 := Nat.lt_two_pow_self (n := p + 1)
      have hpow2 : 2 ^ (p + 2) = 2 * 2 ^ (p + 1) := Nat.pow_succ'
      refine ⟨mem_spPlusBox_iff.mpr fun i ↦ ?_, ih (by omega) ?_ (fun j _ ↦ ?_), ?_⟩
      · rw [spLeftAngles_apply]; exact hother _ (by have := i.isLt; dsimp only; omega)
      · simpa [spRightAngles_apply, show (2 ^ (p + 1) - 1) + (2 ^ (p + 1) - (p + 1) - 1) =
          2 ^ (p + 2) - (p + 2) - 1 by omega] using hpiv
      · rw [spRightAngles_apply]; exact hother _ (by dsimp only; omega)
      · rw [spLastAngle_def]; have hmem := hother ⟨2 ^ (p + 2) - 2, by omega⟩ (by dsimp only; omega)
        exact ⟨hmem.1, hmem.2.le⟩

/-- Surjectivity of `contractionGen n hn` from `spFullBox n` onto `simpleRotGroup n`
(`main.tex`, line 701): `f(S_p^{2^n - 1}) = S^{2^n - 1}_{G_n}`. -/
theorem contractionGen_image_spFullBox_eq_univ {n : ℕ} (hn : 1 ≤ n) :
    contractionGen n hn '' spFullBox n = Set.univ := by
  classical
  ext w; simp only [Set.mem_image, Set.mem_univ, iff_true]
  let α := rotAngleOf w
  have hα := (Multicomplex.mem_fundamentalDomain_iff n α).mp (rotAngleOf_mem w)
  let pivot : ℕ := 2 ^ n - n - 1
  let θ : Fin (2 ^ n - 1) → ℝ := fun j ↦
    if j.val = pivot then α ⟨0, hn⟩
    else if h : ∃ k : Fin n, 0 < k.val ∧ j.val = 2 ^ (k.val + 1) - 2 then α h.choose else 0
  have hθ_mem : θ ∈ spFullBox n := mem_spFullBox_of_pivot hn
    (by simpa [θ, pivot] using hα.1 hn) fun j hj ↦ by
      dsimp only [θ]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
      split_ifs with h; exacts [hα.2 h.choose h.choose_spec.1, ⟨le_rfl, Real.pi_pos⟩]
  have hpiv_ne : ∀ k : Fin n, 0 < k.val → 2 ^ (k.val + 1) - 2 ≠ pivot := fun k hk_pos h_eq ↦ by
    by_cases hkn : k.val + 1 = n
    · have : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ n)
      dsimp [pivot] at h_eq; rw [hkn] at h_eq; omega
    · have : 2 ^ (k.val + 1) ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega]; exact Nat.pow_succ'
      have : n - 1 < 2 ^ (n - 1) := Nat.lt_two_pow_self
      have : 2 ≤ 2 ^ (k.val + 1) := Nat.le_self_pow (Nat.succ_ne_zero k.val) 2
      dsimp [pivot] at h_eq; omega
  have hpow_inj : ∀ {a b : ℕ}, 2 ^ (a + 1) - 2 = 2 ^ (b + 1) - 2 → a = b := fun {a b} hab ↦ by
    have ha : 2 ≤ 2 ^ (a + 1) := Nat.le_self_pow (Nat.succ_ne_zero a) 2
    have hb : 2 ≤ 2 ^ (b + 1) := Nat.le_self_pow (Nat.succ_ne_zero b) 2
    have := Nat.pow_right_injective (by decide : 1 < 2) (by omega : 2 ^ (a + 1) = 2 ^ (b + 1))
    omega
  have hθ_at_pow : ∀ (k : Fin n) (hk : 0 < k.val) (hlt : 2 ^ (k.val + 1) - 2 < 2 ^ n - 1),
      θ ⟨2 ^ (k.val + 1) - 2, hlt⟩ = α k := fun k hk hlt ↦ by
    have hex : ∃ k' : Fin n, 0 < k'.val ∧ 2 ^ (k.val + 1) - 2 = 2 ^ (k'.val + 1) - 2 := ⟨k, hk, rfl⟩
    dsimp only [θ]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (hpiv_ne k hk)), dite_eq_left hex]
    congr 1; exact Fin.ext (hpow_inj hex.choose_spec.2.symm)
  have hne_pi (hn2 : 2 ≤ n) : θ ⟨2 ^ n - 2, by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hn; omega⟩ ≠ Real.pi := by
    let lastFin : Fin n := ⟨n - 1, by omega⟩
    have hlast_pos : 0 < lastFin.val := by dsimp [lastFin]; omega
    have hlast_succ : lastFin.val + 1 = n := by dsimp [lastFin]; omega
    have hpow : 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    have hlast_eq : θ ⟨2 ^ n - 2, by omega⟩ = α lastFin := by
      simpa [hlast_succ] using hθ_at_pow lastFin hlast_pos (by rw [hlast_succ]; omega)
    exact hlast_eq ▸ ne_of_lt (hα.2 lastFin hlast_pos).2
  have hθ_angles : contractionAngles n hn θ = α := by
    ext k; by_cases hk0 : k.val = 0
    · obtain rfl : k = ⟨0, hn⟩ := Fin.ext hk0
      by_cases hn2 : 2 ≤ n
      · rw [contractionAngles_apply_zero hn2 θ]; simp [hne_pi hn2, θ, pivot]
      · obtain rfl : n = 1 := by omega
        rw [show (⟨0, hn⟩ : Fin 1) = 0 from rfl, contractionAngles_one]; simp [θ, pivot]
    · rw [contractionAngles_apply_pos hn θ (Nat.pos_of_ne_zero hk0)]
      simp only [hne_pi (by omega : 2 ≤ n), and_false, ↓reduceIte]
      exact hθ_at_pow k (Nat.pos_of_ne_zero hk0) _
  exact ⟨θ, hθ_mem, Subtype.ext <| by
    rw [contractionGen_coe, hθ_angles]; exact rotProd_rotAngleOf w⟩

end DyadicPartitionAndContraction

end Papers.arxiv_2212_02029
