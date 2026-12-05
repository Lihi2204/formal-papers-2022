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
public import Papers.arxiv_2212_02029.HighDimRotAndContraction
public import Papers.arxiv_2212_02029.GeneralLGAndBijectivity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Generalized Partial Torus, Erratum 4, Sharp Inverse, and Commutative Diagram

Formalization of the generalized partial torus construction, non-uniqueness erratum, sharp
radii repair, limit map, and full LG commutative diagram (`main.tex` Section 4.5, lines
899–1023) of Livschitz and Gu, *The LG Fibration* (`arXiv:2212.02029`), verified under
standard Lean axioms:

1. **Partial Torus Recursive Construction**: `partialTorus_one_eq_sphere` (`T¹ = S¹`),
   `partialTorusParam_succ_recursive_eq` (inductive scaling and last coordinate), and
   `torusMap_image_eq_partialTorus`.
2. **Erratum 4 (Non-Uniqueness and Non-Injectivity for `n ≥ 3`)**: explicit witness
   `partialTorus_three_not_injOn_witness` at `a = ![1, 2, 2]` and general theorem
   `torusMap_not_injective_of_three_le` for any `a₁ > 1`, `a₂ ≥ 1`.
3. **Sharp Repair (`TorusRadiiValid`) and Explicit Inverse**: `TorusRadiiValid`,
   `torusInvRadius`, `torusMapInvAngles`, `torusMapInv`, round-trips
   `torusMapInv_torusMap` and `torusMap_torusMapInv`, `torusMap_injective_of_valid`, and
   `torusMap_bijOn_partialTorus`.
4. **Limit Map `μ` and General Commutative Diagram**: `tendsto_partialTorusParam_zero`,
   `muGen`, `muGen_comp_torusMap`, `muGen_image_partialTorus`, and
   `lgGen_commutative_diagram`.
-/

public section

namespace Papers.arxiv_2212_02029

open scoped Topology

/-! ### Private Trigonometric and Angle-Recovery Helpers -/

private noncomputable def circleAngle (x y : ℝ) : ℝ :=
  if 0 ≤ y then Real.arccos x else 2 * Real.pi - Real.arccos x

private lemma circle_angle_recover {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) :
    circleAngle (Real.cos θ) (Real.sin θ) = θ := by
  dsimp [circleAngle]
  by_cases hpi : θ ≤ Real.pi
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Real.sin_nonneg_of_mem_Icc ⟨hθ.1, hpi⟩) h,
      Real.arccos_cos hθ.1 hpi]
  · have hsin_neg : Real.sin θ < 0 := by
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hθ.2]) (by linarith [not_le.mp hpi])
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hsin_neg), ← Real.cos_two_pi_sub,
      Real.arccos_cos (by linarith [hθ.2]) (by linarith [not_le.mp hpi])]
    ring

private lemma cos_gt_neg_one_of_mem_Ico {θ : ℝ} (hθ : θ ∈ Set.Ico 0 Real.pi) :
    -1 < Real.cos θ := by
  refine lt_of_le_of_ne (Real.neg_one_le_cos θ) fun h ↦ ?_
  have heq : θ = Real.pi :=
    Real.injOn_cos ⟨hθ.1, hθ.2.le⟩ ⟨Real.pi_nonneg, le_rfl⟩ (h.symm.trans Real.cos_pi.symm)
  exact hθ.2.ne heq

private lemma arccos_mem_Ico_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    Real.arccos x ∈ Set.Ico 0 Real.pi :=
  ⟨(Real.arccos_pos.mpr hx.2).le, Real.arccos_lt_pi.mpr hx.1⟩

private lemma prod_Ioi_castSucc {m : ℕ} (f : Fin (m + 1) → ℝ) (k : Fin m) :
    (∏ ℓ ∈ Finset.Ioi k.castSucc, f ℓ) =
      f (Fin.last m) * ∏ ℓ ∈ Finset.Ioi k, f ℓ.castSucc := by
  have hIoi : Finset.Ioi k.castSucc =
      insert (Fin.last m) ((Finset.Ioi k).map Fin.castSuccEmb) := by
    ext j
    exact Fin.lastCases (by simp [Fin.castSucc_lt_last])
      (fun r ↦ by simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, Fin.le_last]) j
  rw [hIoi, Finset.prod_insert (by simp), Finset.prod_map]
  rfl

/-! ### Section 1: Partial Torus Recursive Construction -/

section PartialTorusConstruction

/-- In dimension `1`, `partialTorusParam 1 a θ` agrees with `projAngles 1 θ`. -/
theorem partialTorusParam_one_eq_projAngles (a θ : Fin 1 → ℝ) :
    partialTorusParam 1 a θ = projAngles 1 θ := by
  ext i; fin_cases i
  · change partialTorusParam 1 a θ 0 = projAngles 1 θ 0
    rw [partialTorusParam_succ_zero, projAngles_zero]; simp
  · change partialTorusParam 1 a θ (Fin.succ 0) = projAngles 1 θ (Fin.succ 0)
    rw [partialTorusParam_succ_one, projAngles_succ_index]
    simp [show Finset.Iio (0 : Fin 1) = ∅ by decide]

/-- In dimension `1`, the generalized partial torus `partialTorus 1 a` equals `S¹ ⊆ ℝ²`. -/
theorem partialTorus_one_eq_sphere (a : Fin 1 → ℝ) :
    partialTorus 1 a = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  ext y; rw [mem_partialTorus_iff]
  constructor
  · rintro ⟨θ, _, rfl⟩
    rw [partialTorusParam_one_eq_projAngles]; exact projAngles_mem_sphere 1 θ
  · intro hy
    obtain ⟨θ, hθ, hproj⟩ := surjective_projGen_fundamentalDomain le_rfl ⟨y, hy⟩
    refine ⟨θ, hθ, ?_⟩
    rw [partialTorusParam_one_eq_projAngles]
    simpa [projGen_rotProd_sphere] using congrArg Subtype.val hproj

/-- Inductive scaling and final-coordinate recurrence for `partialTorusParam (m + 1)`
when `1 ≤ m`. -/
theorem partialTorusParam_succ_recursive_eq {m : ℕ} (hm : 1 ≤ m) (a θ : Fin (m + 1) → ℝ) :
    (∀ i : Fin (m + 1),
      partialTorusParam (m + 1) a θ i.castSucc =
        (a (Fin.last m) + Real.cos (θ (Fin.last m))) *
          partialTorusParam m (Fin.init a) (Fin.init θ) i) ∧
    partialTorusParam (m + 1) a θ (Fin.last (m + 1)) =
      s1Sign (θ 0) * Real.sin (θ (Fin.last m)) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hcast0 : ((0 : Fin (p + 1)).castSucc : Fin (p + 2)) = 0 := by ext; rfl
  constructor
  · intro i; refine Fin.cases ?_ (fun j ↦ ?_) i
    · change partialTorusParam (p + 2) a θ 0 = _
      rw [partialTorusParam_succ_zero, partialTorusParam_succ_zero, ← hcast0,
        prod_Ioi_castSucc (fun ℓ ↦ a ℓ + Real.cos (θ ℓ)) (0 : Fin (p + 1))]
      simp only [hcast0, Fin.init]; ring
    · by_cases hj : j = 0
      · subst hj; change partialTorusParam (p + 2) a θ (Fin.succ 0) = _
        rw [partialTorusParam_succ_one, partialTorusParam_succ_one, ← hcast0,
          prod_Ioi_castSucc (fun ℓ ↦ a ℓ + Real.cos (θ ℓ)) (0 : Fin (p + 1))]
        simp only [hcast0, Fin.init]; ring
      · change partialTorusParam (p + 2) a θ j.castSucc.succ = _
        have hjc : j.castSucc ≠ 0 := fun h ↦ hj (Fin.ext (by simpa using congrArg Fin.val h))
        rw [partialTorusParam_succ_of_ne_zero a θ hjc,
          partialTorusParam_succ_of_ne_zero (Fin.init a) (Fin.init θ) hj,
          prod_Ioi_castSucc (fun ℓ ↦ a ℓ + Real.cos (θ ℓ)) j]
        simp only [Fin.init, show Fin.castSucc (0 : Fin (p + 1)) = 0 from hcast0]; ring
  · have hlast_ne : (Fin.last (p + 1) : Fin (p + 2)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp at this
    change partialTorusParam (p + 2) a θ (Fin.last (p + 1)).succ = _
    rw [partialTorusParam_succ_of_ne_zero a θ hlast_ne,
      show Finset.Ioi (Fin.last (p + 1) : Fin (p + 2)) = ∅ by
        ext ℓ; simp [(Fin.le_last ℓ).not_gt], Finset.prod_empty, mul_one]

/-- Every value `torusMap n a w` lies in `partialTorus n a`. -/
theorem torusMap_mem_partialTorus (n : ℕ) (a : Fin n → ℝ) (w : simpleRotGroup n) :
    torusMap n a w ∈ partialTorus n a := by
  rw [torusMap_def, mem_partialTorus_iff]; exact ⟨rotAngleOf w, rotAngleOf_mem w, rfl⟩

/-- The image of `simpleRotGroup n` under `torusMap n a` equals `partialTorus n a`. -/
theorem torusMap_image_eq_partialTorus (n : ℕ) (a : Fin n → ℝ) :
    torusMap n a '' Set.univ = partialTorus n a := by
  ext y; simp only [Set.mem_image, Set.mem_univ, true_and, mem_partialTorus_iff]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨rotAngleOf w, rotAngleOf_mem w, by rw [← torusMap_def]; exact hw⟩, ?_⟩
  rintro ⟨θ, hθ, rfl⟩
  exact ⟨⟨Multicomplex.rotProd n θ, rotProd_mem_simpleRotGroup θ⟩, torusMap_rotProd n a hθ⟩

end PartialTorusConstruction

/-! ### Section 2: Non-Uniqueness of `T^n_{2^(1-n)}` and Non-Injectivity of `torusMap` -/

section NonInjectivityWitness

/-- Explicit numerical counterexample showing non-uniqueness on `partialTorus 3 ![1, 2, 2]` and
non-injectivity of `torusMap 3 ![1, 2, 2]`. -/
theorem partialTorus_three_not_injOn_witness :
    let a : Fin 3 → ℝ := ![1, 2, 2]
    let θ : Fin 3 → ℝ := ![0, Real.arccos (-7 / 8), Real.arccos (2 / 3)]
    let φ : Fin 3 → ℝ := ![0, Real.arccos (1 / 4), Real.arccos (-2 / 3)]
    θ ∈ Multicomplex.fundamentalDomain 3 ∧
      φ ∈ Multicomplex.fundamentalDomain 3 ∧
      Multicomplex.rotProd 3 θ ≠ Multicomplex.rotProd 3 φ ∧
      partialTorusParam 3 a θ = !₂[3, 0, Real.sqrt 15 / 3, Real.sqrt 5 / 3] ∧
      partialTorusParam 3 a φ = !₂[3, 0, Real.sqrt 15 / 3, Real.sqrt 5 / 3] ∧
      ¬ Function.Injective (torusMap 3 a) := by
  intro a θ φ
  have ha1 : a 1 = 2 := rfl; have ha2 : a 2 = 2 := rfl
  have hθ0 : θ 0 = 0 := rfl; have hθ1 : θ 1 = Real.arccos (-7 / 8) := rfl
  have hθ2 : θ 2 = Real.arccos (2 / 3) := rfl
  have hφ0 : φ 0 = 0 := rfl; have hφ1 : φ 1 = Real.arccos (1 / 4) := rfl
  have hφ2 : φ 2 = Real.arccos (-2 / 3) := rfl
  have hθ_dom : θ ∈ Multicomplex.fundamentalDomain 3 :=
    (Multicomplex.mem_fundamentalDomain_iff 3 θ).mpr ⟨fun _ ↦ ⟨le_rfl, Real.two_pi_pos⟩,
      fun k hk ↦ by fin_cases k <;> [simp at hk;
        exact arccos_mem_Ico_of_mem_Ioo (by norm_num);
        exact arccos_mem_Ico_of_mem_Ioo (by norm_num)]⟩
  have hφ_dom : φ ∈ Multicomplex.fundamentalDomain 3 :=
    (Multicomplex.mem_fundamentalDomain_iff 3 φ).mpr ⟨fun _ ↦ ⟨le_rfl, Real.two_pi_pos⟩,
      fun k hk ↦ by fin_cases k <;> [simp at hk;
        exact arccos_mem_Ico_of_mem_Ioo (by norm_num);
        exact arccos_mem_Ico_of_mem_Ioo (by norm_num)]⟩
  have hcos_θ1 := Real.cos_arccos (x := (-7 / 8 : ℝ)) (by norm_num) (by norm_num)
  have hcos_θ2 := Real.cos_arccos (x := (2 / 3 : ℝ)) (by norm_num) (by norm_num)
  have hcos_φ1 := Real.cos_arccos (x := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  have hcos_φ2 := Real.cos_arccos (x := (-2 / 3 : ℝ)) (by norm_num) (by norm_num)
  have hne : Multicomplex.rotProd 3 θ ≠ Multicomplex.rotProd 3 φ := fun heq ↦ by
    have h2 := congrArg (fun g : Fin 3 → ℝ ↦ Real.cos (g 2))
      (Multicomplex.rotProd_injOn 3 hθ_dom hφ_dom heq)
    change Real.cos (Real.arccos (2 / 3 : ℝ)) = Real.cos (Real.arccos (-2 / 3 : ℝ)) at h2
    rw [hcos_θ2, hcos_φ2] at h2; norm_num at h2
  have hsin_arc (c s : ℝ) (hs : 0 ≤ s) (h : 1 - c ^ 2 = s ^ 2) :
      Real.sin (Real.arccos c) = s := by rw [Real.sin_arccos, h, Real.sqrt_sq hs]
  have hsq15 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsin_θ1 := hsin_arc (-7 / 8) (Real.sqrt 15 / 8) (by positivity) (by nlinarith [hsq15])
  have hsin_φ1 := hsin_arc (1 / 4) (Real.sqrt 15 / 4) (by positivity) (by nlinarith [hsq15])
  have hsin_θ2 := hsin_arc (2 / 3) (Real.sqrt 5 / 3) (by positivity) (by nlinarith [hsq5])
  have hsin_φ2 := hsin_arc (-2 / 3) (Real.sqrt 5 / 3) (by positivity) (by nlinarith [hsq5])
  have hI0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
  have hI1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
  have hI2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
  have hpθ : partialTorusParam 3 a θ = !₂[3, 0, Real.sqrt 15 / 3, Real.sqrt 5 / 3] := by
    ext i; fin_cases i
    · change partialTorusParam 3 a θ 0 = 3
      rw [partialTorusParam_succ_zero, hI0, Finset.prod_pair (by decide), hθ0, Real.cos_zero,
        ha1, ha2, hθ1, hθ2, hcos_θ1, hcos_θ2]; norm_num
    · change partialTorusParam 3 a θ (Fin.succ 0) = 0
      rw [partialTorusParam_succ_one, hθ0, Real.sin_zero, zero_mul]
    · change partialTorusParam 3 a θ (Fin.succ 1) = Real.sqrt 15 / 3
      rw [partialTorusParam_succ_of_ne_zero a θ (by decide : (1 : Fin 3) ≠ 0), hI1,
        Finset.prod_singleton, hθ0, s1Sign_zero, one_mul, hθ1, hsin_θ1, ha2, hθ2, hcos_θ2]; ring
    · change partialTorusParam 3 a θ (Fin.succ 2) = Real.sqrt 5 / 3
      rw [partialTorusParam_succ_of_ne_zero a θ (by decide : (2 : Fin 3) ≠ 0), hI2,
        Finset.prod_empty, mul_one, hθ0, s1Sign_zero, one_mul, hθ2, hsin_θ2]
  have hpφ : partialTorusParam 3 a φ = !₂[3, 0, Real.sqrt 15 / 3, Real.sqrt 5 / 3] := by
    ext i; fin_cases i
    · change partialTorusParam 3 a φ 0 = 3
      rw [partialTorusParam_succ_zero, hI0, Finset.prod_pair (by decide), hφ0, Real.cos_zero,
        ha1, ha2, hφ1, hφ2, hcos_φ1, hcos_φ2]; norm_num
    · change partialTorusParam 3 a φ (Fin.succ 0) = 0
      rw [partialTorusParam_succ_one, hφ0, Real.sin_zero, zero_mul]
    · change partialTorusParam 3 a φ (Fin.succ 1) = Real.sqrt 15 / 3
      rw [partialTorusParam_succ_of_ne_zero a φ (by decide : (1 : Fin 3) ≠ 0), hI1,
        Finset.prod_singleton, hφ0, s1Sign_zero, one_mul, hφ1, hsin_φ1, ha2, hφ2, hcos_φ2]; ring
    · change partialTorusParam 3 a φ (Fin.succ 2) = Real.sqrt 5 / 3
      rw [partialTorusParam_succ_of_ne_zero a φ (by decide : (2 : Fin 3) ≠ 0), hI2,
        Finset.prod_empty, mul_one, hφ0, s1Sign_zero, one_mul, hφ2, hsin_φ2]
  refine ⟨hθ_dom, hφ_dom, hne, hpθ, hpφ, fun hinj ↦ hne ?_⟩
  have hw := hinj (a₁ := ⟨Multicomplex.rotProd 3 θ, rotProd_mem_simpleRotGroup θ⟩)
    (a₂ := ⟨Multicomplex.rotProd 3 φ, rotProd_mem_simpleRotGroup φ⟩)
    (by rw [torusMap_rotProd 3 a hθ_dom, torusMap_rotProd 3 a hφ_dom, hpθ, hpφ])
  exact congrArg Subtype.val hw

/-- Whenever `3 ≤ n`, `1 < a 1`, and `1 ≤ a 2`, the map `torusMap n a` fails to be
injective. -/
theorem torusMap_not_injective_of_three_le {n : ℕ} (hn : 3 ≤ n) {a : Fin n → ℝ}
    (ha1 : 1 < a ⟨1, by omega⟩) (ha2 : 1 ≤ a ⟨2, by omega⟩) :
    ¬ Function.Injective (torusMap n a) := by
  let k1 : Fin n := ⟨1, by omega⟩; let k2 : Fin n := ⟨2, by omega⟩
  let a₁ : ℝ := a k1; let a₂ : ℝ := a k2
  let t : ℝ := min ((a₁ - 1) / (2 * a₁ ^ 2)) (1 / (2 * a₂))
  let y : ℝ := t * a₂
  let x₁ : ℝ := -(a₁ ^ 2 * t + 1) / (a₁ * (1 + t))
  let x₂ : ℝ := (a₁ ^ 2 * t - 1) / (a₁ * (1 - t))
  have ha1_pos : 0 < a₁ := lt_trans zero_lt_one ha1
  have ha2_pos : 0 < a₂ := lt_of_lt_of_le zero_lt_one ha2
  have ht_pos : 0 < t :=
    lt_min (div_pos (by linarith) (by positivity)) (div_pos one_pos (by positivity))
  have ht_le_1 : t ≤ (a₁ - 1) / (2 * a₁ ^ 2) := min_le_left _ _
  have ht_le_2 : t ≤ 1 / (2 * a₂) := min_le_right _ _
  have ht_lt_one : t < 1 := lt_of_le_of_lt ht_le_2 (by rw [div_lt_one (by positivity)]; linarith)
  have ha1_t_lt : a₁ * t < 1 := lt_of_le_of_lt (by
    calc a₁ * t ≤ a₁ * ((a₁ - 1) / (2 * a₁ ^ 2)) := mul_le_mul_of_nonneg_left ht_le_1 ha1_pos.le
      _ = (a₁ - 1) / (2 * a₁) := by field_simp [ha1_pos.ne'])
    (by rw [div_lt_one (by positivity)]; linarith)
  have hy_pos : 0 < y := mul_pos ht_pos ha2_pos
  have hy_lt_one : y < 1 := by
    have hle : y ≤ 1 / 2 := (mul_le_mul_of_nonneg_right ht_le_2 ha2_pos.le).trans_eq
      (by field_simp [ha2_pos.ne'])
    linarith
  have hx1_mem : x₁ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by
    rw [lt_div_iff₀ (by positivity)]
    have : 0 < (a₁ - 1) * (1 - a₁ * t) := mul_pos (by linarith) (by linarith)
    linarith, by rw [div_lt_one (by positivity)]; nlinarith [sq_nonneg a₁]⟩
  have hx2_mem : x₂ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by
    rw [lt_div_iff₀ (mul_pos ha1_pos (by linarith))]
    have : 0 < (a₁ - 1) * (1 + a₁ * t) := mul_pos (by linarith) (by positivity)
    linarith, by
    rw [div_lt_one (mul_pos ha1_pos (by linarith))]
    have : 0 < (a₁ + 1) * (1 - a₁ * t) := mul_pos (by linarith) (by linarith)
    linarith⟩
  let θ : Fin n → ℝ := fun k ↦
    if k.val = 1 then Real.arccos x₁ else if k.val = 2 then Real.arccos y else 0
  let φ : Fin n → ℝ := fun k ↦
    if k.val = 1 then Real.arccos x₂ else if k.val = 2 then Real.arccos (-y) else 0
  have mk_dom {u v : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) (hv : v ∈ Set.Ioo (-1 : ℝ) 1) :
      (fun k : Fin n ↦ if k.val = 1 then Real.arccos u
        else if k.val = 2 then Real.arccos v else 0) ∈ Multicomplex.fundamentalDomain n :=
    (Multicomplex.mem_fundamentalDomain_iff n _).mpr
      ⟨fun _ ↦ by simpa using Real.two_pi_pos, fun k _ ↦ by
        split_ifs <;> [exact arccos_mem_Ico_of_mem_Ioo hu;
          exact arccos_mem_Ico_of_mem_Ioo hv; exact ⟨le_rfl, Real.pi_pos⟩]⟩
  have hθ_dom : θ ∈ Multicomplex.fundamentalDomain n := mk_dom hx1_mem ⟨by linarith, hy_lt_one⟩
  have hφ_dom : φ ∈ Multicomplex.fundamentalDomain n := mk_dom hx2_mem ⟨by linarith, by linarith⟩
  have hrot_ne : Multicomplex.rotProd n θ ≠ Multicomplex.rotProd n φ := fun heq ↦ by
    have h2 := congrArg (fun g : Fin n → ℝ ↦ Real.cos (g k2))
      (Multicomplex.rotProd_injOn n hθ_dom hφ_dom heq)
    simp only [θ, φ, k2, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
      Real.cos_arccos (by linarith : -1 ≤ y) hy_lt_one.le,
      Real.cos_arccos (by linarith : -1 ≤ -y) (by linarith : -y ≤ 1)] at h2
    linarith
  have hprod_eq : (a k1 + Real.cos (θ k1)) * (a k2 + Real.cos (θ k2)) =
      (a k1 + Real.cos (φ k1)) * (a k2 + Real.cos (φ k2)) := by
    simp only [θ, φ, k1, k2, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
      Real.cos_arccos hx1_mem.1.le hx1_mem.2.le, Real.cos_arccos hx2_mem.1.le hx2_mem.2.le,
      Real.cos_arccos (by linarith : -1 ≤ y) hy_lt_one.le,
      Real.cos_arccos (by linarith : -1 ≤ -y) (by linarith : -y ≤ 1)]
    change (a₁ + x₁) * (a₂ + y) = (a₁ + x₂) * (a₂ + -y)
    dsimp [x₁, x₂, y]
    field_simp [ha1_pos.ne', (by linarith : (1 + t) ≠ 0), (by linarith : (1 - t) ≠ 0)]; ring
  have hsin_eq : Real.sin (θ k1) * (a k2 + Real.cos (θ k2)) =
      Real.sin (φ k1) * (a k2 + Real.cos (φ k2)) := by
    simp only [θ, φ, k1, k2, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Real.sin_arccos,
      Real.cos_arccos (by linarith : -1 ≤ y) hy_lt_one.le,
      Real.cos_arccos (by linarith : -1 ≤ -y) (by linarith : -y ≤ 1)]
    change Real.sqrt (1 - x₁ ^ 2) * (a₂ + y) = Real.sqrt (1 - x₂ ^ 2) * (a₂ + -y)
    have hsq : (Real.sqrt (1 - x₁ ^ 2) * (a₂ + y)) ^ 2 =
        (Real.sqrt (1 - x₂ ^ 2) * (a₂ + -y)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith [hx1_mem.1, hx1_mem.2]),
        Real.sq_sqrt (by nlinarith [hx2_mem.1, hx2_mem.2])]
      dsimp [x₁, x₂, y]
      field_simp [ha1_pos.ne', (by linarith : (1 + t) ≠ 0), (by linarith : (1 - t) ≠ 0)]; ring
    nlinarith [mul_nonneg (Real.sqrt_nonneg (1 - x₁ ^ 2)) (by linarith : 0 ≤ a₂ + y),
      mul_nonneg (Real.sqrt_nonneg (1 - x₂ ^ 2)) (by linarith : 0 ≤ a₂ + -y)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hparam_eq : partialTorusParam (m + 1) a θ = partialTorusParam (m + 1) a φ := by
    have hk1_mem : k1 ∈ Finset.Ioi (0 : Fin (m + 1)) := by
      rw [Finset.mem_Ioi, Fin.lt_def]; simp [k1]
    have hk2_mem : k2 ∈ (Finset.Ioi (0 : Fin (m + 1))).erase k1 := by
      rw [Finset.mem_erase, Finset.mem_Ioi, Fin.lt_def]; exact ⟨by simp [k1, k2], by simp [k2]⟩
    have hprod_rest : ∀ S : Finset (Fin (m + 1)), k1 ∉ S → k2 ∉ S →
        (∏ ℓ ∈ S, (a ℓ + Real.cos (θ ℓ))) = ∏ ℓ ∈ S, (a ℓ + Real.cos (φ ℓ)) := by
      intro S hk1S hk2S; refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
      have hne1 : ℓ.val ≠ 1 := fun h ↦ hk1S ((Fin.ext h : ℓ = k1) ▸ hℓ)
      have hne2 : ℓ.val ≠ 2 := fun h ↦ hk2S ((Fin.ext h : ℓ = k2) ▸ hℓ)
      simp [θ, φ, hne1, hne2]
    have hIoi0 : (∏ ℓ ∈ Finset.Ioi (0 : Fin (m + 1)), (a ℓ + Real.cos (θ ℓ))) =
        ∏ ℓ ∈ Finset.Ioi (0 : Fin (m + 1)), (a ℓ + Real.cos (φ ℓ)) := by
      rw [← Finset.mul_prod_erase _ _ hk1_mem, ← Finset.mul_prod_erase _ _ hk2_mem,
        ← Finset.mul_prod_erase (Finset.Ioi 0) _ hk1_mem,
        ← Finset.mul_prod_erase _ _ hk2_mem, ← mul_assoc, ← mul_assoc, hprod_eq,
        hprod_rest _ (by simp) (by simp)]
    ext i; refine Fin.cases ?_ (fun k ↦ ?_) i
    · change partialTorusParam (m + 1) a θ 0 = partialTorusParam (m + 1) a φ 0
      rw [partialTorusParam_succ_zero, partialTorusParam_succ_zero,
        show θ 0 = 0 by simp [θ], show φ 0 = 0 by simp [φ], hIoi0]
    · by_cases hk0 : k = 0
      · subst hk0
        change partialTorusParam (m + 1) a θ (Fin.succ 0) =
          partialTorusParam (m + 1) a φ (Fin.succ 0)
        rw [partialTorusParam_succ_one, partialTorusParam_succ_one,
          show θ 0 = 0 by simp [θ], show φ 0 = 0 by simp [φ], Real.sin_zero, zero_mul, zero_mul]
      · rw [partialTorusParam_succ_of_ne_zero a θ hk0, partialTorusParam_succ_of_ne_zero a φ hk0,
          show θ 0 = 0 by simp [θ], show φ 0 = 0 by simp [φ], s1Sign_zero, one_mul, one_mul]
        by_cases hk1 : k.val = 1
        · obtain rfl : k = k1 := Fin.ext hk1
          have hk2_1 : k2 ∈ Finset.Ioi k1 := by rw [Finset.mem_Ioi, Fin.lt_def]; simp [k1, k2]
          rw [← Finset.mul_prod_erase (Finset.Ioi k1) _ hk2_1,
            ← Finset.mul_prod_erase (Finset.Ioi k1) _ hk2_1, ← mul_assoc, ← mul_assoc,
            hsin_eq, hprod_rest _ (by simp) (by simp)]
        · by_cases hk2 : k.val = 2
          · obtain rfl : k = k2 := Fin.ext hk2
            have hsin2 : Real.sin (θ k2) = Real.sin (φ k2) := by simp [θ, φ, k2, Real.sin_arccos]
            rw [hsin2, hprod_rest _ (by simp [Fin.lt_def, k1, k2]) (by simp)]
          · simp [θ, φ, hk1, hk2]
  intro hinj
  have hw := hinj (a₁ := ⟨Multicomplex.rotProd (m + 1) θ, rotProd_mem_simpleRotGroup θ⟩)
    (a₂ := ⟨Multicomplex.rotProd (m + 1) φ, rotProd_mem_simpleRotGroup φ⟩)
    (by rw [torusMap_rotProd (m + 1) a hθ_dom, torusMap_rotProd (m + 1) a hφ_dom, hparam_eq])
  exact hrot_ne (congrArg Subtype.val hw)

end NonInjectivityWitness

/-! ### Section 3: Sharp Radii Condition, Explicit Inverse, and Bijectivity -/

section TorusInverseAndBijection

/-- Sharp radii condition making `torusMap n a` injective and bijective onto `partialTorus n a`:
middle radii `a_k` (`1 ≤ k < n - 1` in 0-based indexing) equal `1`, and `a_{n - 1} ≥ 1`. -/
def TorusRadiiValid (n : ℕ) (a : Fin n → ℝ) : Prop :=
  (∀ k : Fin n, 0 < k.val → k.val + 1 < n → a k = 1) ∧
    ∀ k : Fin n, k.val + 1 = n → 1 ≤ a k

/-- Definitional unfolding of `TorusRadiiValid`. -/
theorem TorusRadiiValid_def (n : ℕ) (a : Fin n → ℝ) :
    TorusRadiiValid n a ↔
      (∀ k : Fin n, 0 < k.val → k.val + 1 < n → a k = 1) ∧
        ∀ k : Fin n, k.val + 1 = n → 1 ≤ a k := by rfl

/-- The constant radius tuple `a = 1` satisfies `TorusRadiiValid n` in every dimension. -/
theorem torusRadiiValid_one (n : ℕ) : TorusRadiiValid n (fun _ ↦ 1) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ le_rfl⟩

/-- In dimension `n = 2`, `TorusRadiiValid 2 a` reduces to `1 ≤ a 1`. -/
theorem torusRadiiValid_two_iff (a : Fin 2 → ℝ) :
    TorusRadiiValid 2 a ↔ 1 ≤ a 1 := by
  rw [TorusRadiiValid_def]
  refine ⟨fun h ↦ h.2 1 rfl, fun h ↦ ⟨fun k hk1 hk2 ↦ by omega, fun k hk ↦ ?_⟩⟩
  obtain rfl : k = 1 := Fin.ext (by omega); exact h

/-- Recursive partial-product radius `P_k` recovered from `y : EuclideanSpace ℝ (Fin (n + 1))`. -/
noncomputable def torusInvRadius {n : ℕ} (hn : 1 ≤ n)
    (y : EuclideanSpace ℝ (Fin (n + 1))) : ℕ → ℝ
  | 0 => Real.sqrt (y ⟨0, Nat.zero_lt_succ n⟩ ^ 2 + y ⟨1, Nat.succ_lt_succ hn⟩ ^ 2)
  | k + 1 =>
    let p := torusInvRadius hn y k
    if h : k + 2 < n + 1 then (p ^ 2 + (y ⟨k + 2, h⟩) ^ 2) / (2 * p) else 0

@[simp]
theorem torusInvRadius_zero {n : ℕ} (hn : 1 ≤ n) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    torusInvRadius hn y 0 =
      Real.sqrt (y ⟨0, Nat.zero_lt_succ n⟩ ^ 2 + y ⟨1, Nat.succ_lt_succ hn⟩ ^ 2) := by rfl

/-- Recursive step evaluation of `torusInvRadius`. -/
theorem torusInvRadius_succ {n : ℕ} (hn : 1 ≤ n) (y : EuclideanSpace ℝ (Fin (n + 1))) (k : ℕ) :
    torusInvRadius hn y (k + 1) =
      let p := torusInvRadius hn y k
      if h : k + 2 < n + 1 then (p ^ 2 + (y ⟨k + 2, h⟩) ^ 2) / (2 * p) else 0 := by rfl

/-- Angle tuple `Fin n → ℝ` recovered from `y` by the explicit inverse of `torusMap n a`. -/
noncomputable def torusMapInvAngles (n : ℕ) (hn : 1 ≤ n) (a : Fin n → ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) : Fin n → ℝ :=
  fun k ↦
    if k.val = 0 then
      let p0 := torusInvRadius hn y 0
      if 0 ≤ y ⟨1, Nat.succ_lt_succ hn⟩ / p0 then
        Real.arccos (y ⟨0, Nat.zero_lt_succ n⟩ / p0)
      else 2 * Real.pi - Real.arccos (y ⟨0, Nat.zero_lt_succ n⟩ / p0)
    else if k.val + 1 < n then
      Real.arccos (torusInvRadius hn y (k.val - 1) / torusInvRadius hn y k.val - 1)
    else
      Real.arccos (torusInvRadius hn y (k.val - 1) - a k)

/-- Definitional unfolding of `torusMapInvAngles`. -/
theorem torusMapInvAngles_def (n : ℕ) (hn : 1 ≤ n) (a : Fin n → ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    torusMapInvAngles n hn a y = fun k ↦
      if k.val = 0 then
        let p0 := torusInvRadius hn y 0
        if 0 ≤ y ⟨1, Nat.succ_lt_succ hn⟩ / p0 then
          Real.arccos (y ⟨0, Nat.zero_lt_succ n⟩ / p0)
        else 2 * Real.pi - Real.arccos (y ⟨0, Nat.zero_lt_succ n⟩ / p0)
      else if k.val + 1 < n then
        Real.arccos (torusInvRadius hn y (k.val - 1) / torusInvRadius hn y k.val - 1)
      else
        Real.arccos (torusInvRadius hn y (k.val - 1) - a k) := by rfl

/-- Explicit inverse map `h⁻¹ : T^n_{2^(1-n)} → S^{2^n - 1}_{G_n}` under `TorusRadiiValid`. -/
noncomputable def torusMapInv (n : ℕ) (hn : 1 ≤ n) (a : Fin n → ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) : simpleRotGroup n :=
  ⟨Multicomplex.rotProd n (torusMapInvAngles n hn a y), rotProd_mem_simpleRotGroup _⟩

/-- Definitional unfolding of `torusMapInv`. -/
theorem torusMapInv_def (n : ℕ) (hn : 1 ≤ n) (a : Fin n → ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    torusMapInv n hn a y =
      ⟨Multicomplex.rotProd n (torusMapInvAngles n hn a y), rotProd_mem_simpleRotGroup _⟩ := by
  rfl

private noncomputable def torusTailProd {n : ℕ} (a φ : Fin n → ℝ) (k : Fin n) : ℝ :=
  ∏ ℓ ∈ Finset.Ioi k, (a ℓ + Real.cos (φ ℓ))

private lemma torus_factor_pos {n : ℕ} {a : Fin n → ℝ} (ha : TorusRadiiValid n a)
    {φ : Fin n → ℝ} (hφ : φ ∈ Multicomplex.fundamentalDomain n) {ℓ : Fin n} (hℓ : 0 < ℓ.val) :
    0 < a ℓ + Real.cos (φ ℓ) := by
  have hcos :=
    cos_gt_neg_one_of_mem_Ico (((Multicomplex.mem_fundamentalDomain_iff n φ).mp hφ).2 ℓ hℓ)
  have ha_ge : 1 ≤ a ℓ := by
    by_cases hlt : ℓ.val + 1 < n
    · exact (ha.1 ℓ hℓ hlt).ge
    · exact ha.2 ℓ (by have := ℓ.isLt; omega)
  linarith

private lemma torusTailProd_pos {n : ℕ} {a : Fin n → ℝ} (ha : TorusRadiiValid n a)
    {φ : Fin n → ℝ} (hφ : φ ∈ Multicomplex.fundamentalDomain n) (k : Fin n) :
    0 < torusTailProd a φ k :=
  Finset.prod_pos fun _ hℓ ↦
    torus_factor_pos ha hφ
      (lt_of_le_of_lt (Nat.zero_le k.val) (Fin.lt_def.mp (Finset.mem_Ioi.mp hℓ)))

private lemma torusTailProd_step {n : ℕ} (a φ : Fin n → ℝ) {k : Fin n} (hk : k.val + 1 < n) :
    torusTailProd a φ k =
      (a ⟨k.val + 1, hk⟩ + Real.cos (φ ⟨k.val + 1, hk⟩)) *
        torusTailProd a φ ⟨k.val + 1, hk⟩ := by
  let k' : Fin n := ⟨k.val + 1, hk⟩
  have hIoi : Finset.Ioi k = insert k' (Finset.Ioi k') := by
    ext ℓ; simp only [Finset.mem_Ioi, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, k']; omega
  rw [torusTailProd, hIoi, Finset.prod_insert (by simp)]; rfl

private lemma partialTorusParam_coord_zero {n : ℕ} (hn : 1 ≤ n) (a φ : Fin n → ℝ) :
    partialTorusParam n a φ ⟨0, Nat.zero_lt_succ n⟩ =
      Real.cos (φ ⟨0, hn⟩) * torusTailProd a φ ⟨0, hn⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact partialTorusParam_succ_zero a φ

private lemma partialTorusParam_coord_one {n : ℕ} (hn : 1 ≤ n) (a φ : Fin n → ℝ) :
    partialTorusParam n a φ ⟨1, Nat.succ_lt_succ hn⟩ =
      Real.sin (φ ⟨0, hn⟩) * torusTailProd a φ ⟨0, hn⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  change partialTorusParam (m + 1) a φ (Fin.succ 0) = _; exact partialTorusParam_succ_one a φ

private lemma partialTorusParam_coord_succ_pos {n : ℕ} (hn : 1 ≤ n) (a φ : Fin n → ℝ)
    {k : Fin n} (hk : 0 < k.val) :
    partialTorusParam n a φ ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ =
      s1Sign (φ ⟨0, hn⟩) * Real.sin (φ k) * torusTailProd a φ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  change partialTorusParam (m + 1) a φ k.succ = _
  exact partialTorusParam_succ_of_ne_zero a φ (Fin.ne_of_val_ne hk.ne')

private lemma torusInvRadius_partialTorusParam {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ}
    (ha : TorusRadiiValid n a) {φ : Fin n → ℝ} (hφ : φ ∈ Multicomplex.fundamentalDomain n) :
    ∀ k : ℕ, (hk : k = 0 ∨ k + 1 < n) →
      torusInvRadius hn (partialTorusParam n a φ) k = torusTailProd a φ ⟨k, by omega⟩ := by
  intro k hk; induction k with
  | zero =>
    let q := torusTailProd a φ ⟨0, hn⟩
    have hq : 0 < q := torusTailProd_pos ha hφ ⟨0, hn⟩
    rw [torusInvRadius_zero, partialTorusParam_coord_zero hn, partialTorusParam_coord_one hn,
      show (Real.cos (φ ⟨0, hn⟩) * q) ^ 2 + (Real.sin (φ ⟨0, hn⟩) * q) ^ 2 =
        (Real.cos (φ ⟨0, hn⟩) ^ 2 + Real.sin (φ ⟨0, hn⟩) ^ 2) * q ^ 2 by ring,
      Real.cos_sq_add_sin_sq, one_mul, Real.sqrt_sq hq.le]
  | succ k ih =>
    have hk2 : k + 2 < n := by omega
    let kFin : Fin n := ⟨k, by omega⟩; let kNext : Fin n := ⟨k + 1, by omega⟩
    have ih_k := ih (Or.inr (by omega))
    have ha_eq : a kNext = 1 := ha.1 kNext (by simp [kNext]) (by simp [kNext, hk2])
    let q := torusTailProd a φ kNext
    have hp_eq : torusTailProd a φ kFin = (1 + Real.cos (φ kNext)) * q := by
      simpa [kFin, kNext, ha_eq] using torusTailProd_step a φ (k := kFin) (by dsimp [kFin]; omega)
    have hy_eq : partialTorusParam n a φ ⟨k + 2, by omega⟩ =
        s1Sign (φ ⟨0, hn⟩) * Real.sin (φ kNext) * q := by
      simpa [kNext] using partialTorusParam_coord_succ_pos hn a φ (k := kNext) (by simp [kNext])
    rw [torusInvRadius_succ, dite_eq_left (by omega : k + 2 < n + 1)]
    dsimp only; rw [ih_k, hy_eq, hp_eq]
    have hsc : (1 + Real.cos (φ kNext)) ^ 2 +
        s1Sign (φ ⟨0, hn⟩) ^ 2 * Real.sin (φ kNext) ^ 2 = 2 * (1 + Real.cos (φ kNext)) := by
      rw [s1Sign_sq, one_mul]; nlinarith [Real.cos_sq_add_sin_sq (φ kNext)]
    have hnum : ((1 + Real.cos (φ kNext)) * q) ^ 2 +
        (s1Sign (φ ⟨0, hn⟩) * Real.sin (φ kNext) * q) ^ 2 =
        2 * ((1 + Real.cos (φ kNext)) * q) * q := by
      rw [show ((1 + Real.cos (φ kNext)) * q) ^ 2 +
            (s1Sign (φ ⟨0, hn⟩) * Real.sin (φ kNext) * q) ^ 2 =
          ((1 + Real.cos (φ kNext)) ^ 2 + s1Sign (φ ⟨0, hn⟩) ^ 2 *
            Real.sin (φ kNext) ^ 2) * q ^ 2 by ring, hsc]; ring
    have hden_ne : 2 * ((1 + Real.cos (φ kNext)) * q) ≠ 0 :=
      mul_ne_zero two_ne_zero (by rw [← hp_eq]; exact (torusTailProd_pos ha hφ kFin).ne')
    rw [hnum, mul_div_cancel_left₀ q hden_ne]

private lemma torusMapInvAngles_partialTorusParam {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ}
    (ha : TorusRadiiValid n a) {φ : Fin n → ℝ} (hφ : φ ∈ Multicomplex.fundamentalDomain n) :
    torusMapInvAngles n hn a (partialTorusParam n a φ) = φ := by
  have hdom := (Multicomplex.mem_fundamentalDomain_iff n φ).mp hφ
  ext k; rw [torusMapInvAngles_def]; dsimp only
  by_cases hk0 : k.val = 0
  · obtain rfl : k = ⟨0, hn⟩ := Fin.ext hk0
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hp0 := torusInvRadius_partialTorusParam hn ha hφ 0 (Or.inl rfl)
    have hq_pos : 0 < torusTailProd a φ ⟨0, hn⟩ := torusTailProd_pos ha hφ ⟨0, hn⟩
    have hdiv0 : partialTorusParam n a φ ⟨0, Nat.zero_lt_succ n⟩ /
        torusInvRadius hn (partialTorusParam n a φ) 0 = Real.cos (φ ⟨0, hn⟩) := by
      rw [hp0, partialTorusParam_coord_zero hn, mul_div_cancel_right₀ _ hq_pos.ne']
    have hdiv1 : partialTorusParam n a φ ⟨1, Nat.succ_lt_succ hn⟩ /
        torusInvRadius hn (partialTorusParam n a φ) 0 = Real.sin (φ ⟨0, hn⟩) := by
      rw [hp0, partialTorusParam_coord_one hn, mul_div_cancel_right₀ _ hq_pos.ne']
    simpa only [circleAngle, hdiv0, hdiv1] using circle_angle_recover (hdom.1 hn)
  · have hk_pos : 0 < k.val := Nat.pos_of_ne_zero hk0
    have hφk := hdom.2 k hk_pos
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
    by_cases hlt : k.val + 1 < n
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      have hp_prev := torusInvRadius_partialTorusParam hn ha hφ (k.val - 1) (Or.inr (by omega))
      have hp_curr := torusInvRadius_partialTorusParam hn ha hφ k.val (Or.inr hlt)
      have ha_k : a k = 1 := ha.1 k hk_pos hlt
      have hstep : torusTailProd a φ ⟨k.val - 1, by omega⟩ =
          (1 + Real.cos (φ k)) * torusTailProd a φ k := by
        simpa [Nat.sub_add_cancel hk_pos, ha_k] using
          torusTailProd_step a φ (k := (⟨k.val - 1, by omega⟩ : Fin n)) (by dsimp; omega)
      have hq_pos : 0 < torusTailProd a φ k := torusTailProd_pos ha hφ k
      rw [hp_prev, hp_curr, show (⟨k.val, Nat.lt_of_succ_lt hlt⟩ : Fin n) = k from rfl,
        hstep, mul_div_cancel_right₀ _ hq_pos.ne', add_sub_cancel_left]
      exact Real.arccos_cos hφk.1 hφk.2.le
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
      have hp_prev := torusInvRadius_partialTorusParam hn ha hφ (k.val - 1) (Or.inr (by omega))
      have htail_k : torusTailProd a φ k = 1 := by
        rw [torusTailProd, show Finset.Ioi k = ∅ by
          ext ℓ; simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, Fin.not_lt]
          exact Fin.le_def.mpr (by have := ℓ.isLt; omega), Finset.prod_empty]
      have hstep : torusTailProd a φ ⟨k.val - 1, by omega⟩ = a k + Real.cos (φ k) := by
        simpa [Nat.sub_add_cancel hk_pos, show (⟨k.val - 1 + 1, _⟩ : Fin n) = k from
          Fin.ext (Nat.sub_add_cancel hk_pos), htail_k, mul_one] using
          torusTailProd_step a φ (k := (⟨k.val - 1, by omega⟩ : Fin n)) (by dsimp; omega)
      rw [hp_prev, hstep, add_sub_cancel_left]; exact Real.arccos_cos hφk.1 hφk.2.le

/-- Left inverse identity `torusMapInv n hn a (torusMap n a w) = w` under `TorusRadiiValid`. -/
theorem torusMapInv_torusMap {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ} (ha : TorusRadiiValid n a)
    (w : simpleRotGroup n) :
    torusMapInv n hn a (torusMap n a w) = w := by
  apply Subtype.ext
  rw [torusMapInv_def, torusMap_def,
    torusMapInvAngles_partialTorusParam hn ha (rotAngleOf_mem w)]
  exact rotProd_rotAngleOf w

/-- Right inverse identity `torusMap n a (torusMapInv n hn a y) = y` on `partialTorus n a`
under `TorusRadiiValid`. -/
theorem torusMap_torusMapInv {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ} (ha : TorusRadiiValid n a)
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ∈ partialTorus n a) :
    torusMap n a (torusMapInv n hn a y) = y := by
  obtain ⟨φ, hφ, rfl⟩ := (mem_partialTorus_iff n a y).mp hy
  rw [torusMapInv_def, torusMapInvAngles_partialTorusParam hn ha hφ]
  exact torusMap_rotProd n a hφ

/-- Under `TorusRadiiValid n a`, `torusMap n a` is injective on `simpleRotGroup n`. -/
theorem torusMap_injective_of_valid {n : ℕ} {a : Fin n → ℝ} (ha : TorusRadiiValid n a) :
    Function.Injective (torusMap n a) := by
  by_cases hn : 1 ≤ n
  · intro w₁ w₂ heq
    have h := congrArg (torusMapInv n hn a) heq
    rwa [torusMapInv_torusMap hn ha w₁, torusMapInv_torusMap hn ha w₂] at h
  · obtain rfl : n = 0 := by omega
    intro w₁ w₂ _; apply Subtype.ext
    rw [← rotProd_rotAngleOf w₁, ← rotProd_rotAngleOf w₂,
      Multicomplex.rotProd_zero_dim, Multicomplex.rotProd_zero_dim]

/-- Under `TorusRadiiValid n a`, `torusMap n a` restricts to a bijection from `Set.univ`
onto `partialTorus n a`. -/
theorem torusMap_bijOn_partialTorus {n : ℕ} {a : Fin n → ℝ} (ha : TorusRadiiValid n a) :
    Set.BijOn (torusMap n a) Set.univ (partialTorus n a) :=
  ⟨fun w _ ↦ torusMap_mem_partialTorus n a w,
    (torusMap_injective_of_valid ha).injOn,
    by rw [Set.SurjOn, torusMap_image_eq_partialTorus]⟩

end TorusInverseAndBijection

/-! ### Section 4: Limit Map `μ` and General Commutative Diagram -/

section LimitAndDiagram

/-- At `a = 0`, `partialTorusParam n 0 θ` coincides with `projAngles n θ` for every
`θ ∈ Multicomplex.fundamentalDomain n`. -/
theorem partialTorusParam_zero_eq_projAngles (n : ℕ) {θ : Fin n → ℝ}
    (hθ : θ ∈ Multicomplex.fundamentalDomain n) :
    partialTorusParam n 0 θ = projAngles n θ := by
  cases n with
  | zero => ext i; obtain rfl : i = 0 := Fin.eq_zero i; simp [partialTorusParam_zero_dim]
  | succ m =>
    ext i; refine Fin.cases ?_ (fun k ↦ ?_) i
    · change partialTorusParam (m + 1) 0 θ 0 = projAngles (m + 1) θ 0
      rw [partialTorusParam_succ_zero, projAngles_zero,
        ← Finset.mul_prod_erase Finset.univ (fun k ↦ Real.cos (θ k)) (Finset.mem_univ 0),
        show Finset.univ.erase (0 : Fin (m + 1)) = Finset.Ioi 0 by
          ext ℓ; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Ioi,
            Fin.lt_def, Fin.val_zero, Nat.pos_iff_ne_zero, ne_eq, Fin.ext_iff]]
      simp
    · by_cases hk0 : k = 0
      · subst hk0
        change partialTorusParam (m + 1) 0 θ (Fin.succ 0) = projAngles (m + 1) θ (Fin.succ 0)
        rw [partialTorusParam_succ_one, projAngles_succ_index,
          show Finset.Iio (0 : Fin (m + 1)) = ∅ by
            ext ℓ; simp only [Finset.mem_Iio, Finset.notMem_empty, iff_false]
            exact Fin.not_lt_zero ℓ]
        simp
      · have hk_pos : 0 < k.val := Fin.pos_iff_ne_zero.mpr hk0
        rw [partialTorusParam_succ_of_ne_zero 0 θ hk0,
          projAngles_fundamental_succ_pos (Nat.succ_pos m) hθ hk_pos]; simp

/-- As `a → 0`, `partialTorusParam n a θ` converges to `projAngles n θ` for every
`θ ∈ Multicomplex.fundamentalDomain n`. -/
theorem tendsto_partialTorusParam_zero (n : ℕ) {θ : Fin n → ℝ}
    (hθ : θ ∈ Multicomplex.fundamentalDomain n) :
    Filter.Tendsto (fun a : Fin n → ℝ ↦ partialTorusParam n a θ) (𝓝 0) (𝓝 (projAngles n θ)) := by
  have hcont : Continuous fun a : Fin n → ℝ ↦ partialTorusParam n a θ := by
    cases n with
    | zero => simp only [partialTorusParam_zero_dim]; exact continuous_const
    | succ m =>
      rw [show (fun a : Fin (m + 1) → ℝ ↦ partialTorusParam (m + 1) a θ) =
          fun a ↦ WithLp.toLp 2 (fun i ↦ partialTorusParam (m + 1) a θ i) from by
        funext a; ext i; rfl]
      refine (PiLp.continuous_toLp 2 (fun _ : Fin (m + 2) ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
      refine Fin.cases ?_ (fun k ↦ ?_) i
      · simp only [partialTorusParam_succ_zero]; fun_prop
      · by_cases hk0 : k = 0
        · subst hk0; simp only [partialTorusParam_succ_one]; fun_prop
        · simp only [partialTorusParam_succ_of_ne_zero _ θ hk0]; fun_prop
  exact hcont.tendsto' 0 (projAngles n θ) (partialTorusParam_zero_eq_projAngles n hθ)

/-- As `a → 0`, `torusMap n a w` converges to `projGen n w`. -/
theorem tendsto_torusMap_zero (n : ℕ) (w : simpleRotGroup n) :
    Filter.Tendsto (fun a : Fin n → ℝ ↦ torusMap n a w) (𝓝 0)
      (𝓝 (projGen n w : EuclideanSpace ℝ (Fin (n + 1)))) := by
  simpa [torusMap_def, coe_projGen] using tendsto_partialTorusParam_zero n (rotAngleOf_mem w)

/-- Limit map `μ : T^n_{2^(1-n)} → S^n` defined as `projGen n ∘ torusMapInv n hn a`. -/
noncomputable def muGen (n : ℕ) (hn : 1 ≤ n) (a : Fin n → ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  projGen n (torusMapInv n hn a y)

/-- Definitional unfolding of `muGen`. -/
theorem muGen_def (n : ℕ) (hn : 1 ≤ n) (a : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    muGen n hn a y = projGen n (torusMapInv n hn a y) := by rfl

/-- Commutative triangle `μ ∘ h = P` on `simpleRotGroup n` under `TorusRadiiValid n a`. -/
theorem muGen_comp_torusMap {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ} (ha : TorusRadiiValid n a)
    (w : simpleRotGroup n) :
    muGen n hn a (torusMap n a w) = projGen n w := by
  rw [muGen_def, torusMapInv_torusMap hn ha w]

/-- Surjectivity of `muGen n hn a` from `partialTorus n a` onto `S^n` under `TorusRadiiValid`. -/
theorem muGen_image_partialTorus {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ}
    (ha : TorusRadiiValid n a) :
    muGen n hn a '' partialTorus n a = Set.univ := by
  ext y; simp only [Set.mem_image, Set.mem_univ, iff_true]
  obtain ⟨w, rfl⟩ := surjective_projGen hn y
  exact ⟨torusMap n a w, torusMap_mem_partialTorus n a w, muGen_comp_torusMap hn ha w⟩

/-- Factorization `LG = P ∘ f`. -/
theorem lgGen_eq_projGen_comp_contractionGen {n : ℕ} (hn : 1 ≤ n) (θ : Fin (2 ^ n - 1) → ℝ) :
    lgGen n hn θ = projGen n (contractionGen n hn θ) := lgGen_def n hn θ

/-- Commutative diagram factorization `LG = μ ∘ h ∘ f` under `TorusRadiiValid n a`. -/
theorem lgGen_eq_muGen_comp_torusMap {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ}
    (ha : TorusRadiiValid n a) (θ : Fin (2 ^ n - 1) → ℝ) :
    lgGen n hn θ = muGen n hn a (torusMap n a (contractionGen n hn θ)) := by
  rw [lgGen_def, muGen_comp_torusMap hn ha]

/-- Surjectivity of the general LG fibration from `spFullBox n` onto `S^n`. -/
theorem lgGen_image_spFullBox_eq_univ {n : ℕ} (hn : 1 ≤ n) :
    lgGen n hn '' spFullBox n = Set.univ := by
  rw [show lgGen n hn = projGen n ∘ contractionGen n hn from funext (lgGen_def n hn),
    Set.image_comp, contractionGen_image_spFullBox_eq_univ hn, Set.image_univ,
    (surjective_projGen hn).range_eq]

/-- Full commutative diagram `LG = P ∘ f = μ ∘ h ∘ f` and surjectivity onto `S^n` under `1 ≤ n`
and `TorusRadiiValid n a`. -/
theorem lgGen_commutative_diagram {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ}
    (ha : TorusRadiiValid n a) :
    (∀ θ : Fin (2 ^ n - 1) → ℝ,
      lgGen n hn θ = projGen n (contractionGen n hn θ) ∧
      lgGen n hn θ = muGen n hn a (torusMap n a (contractionGen n hn θ))) ∧
    lgGen n hn '' spFullBox n = Set.univ :=
  ⟨fun θ ↦ ⟨lgGen_eq_projGen_comp_contractionGen hn θ, lgGen_eq_muGen_comp_torusMap hn ha θ⟩,
    lgGen_image_spFullBox_eq_univ hn⟩

end LimitAndDiagram

end Papers.arxiv_2212_02029
