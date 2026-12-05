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
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Sections 4.3–4.4: General LG Projection, Almost Bijectivity, Explicit Inverse, and Erratum 3

Formalization of Sections 4.3–4.4 (`main.tex` lines 714–898) of Livschitz and Gu,
*The LG Fibration* (`arXiv:2212.02029`), under standard Lean axioms:

1. **Section 4.3 — General LG Projection**: `projGen_rotProd_basis_sum`, `projGen_fundamental_eq`,
   `projAngles_snoc`, `projAngles_update_zero_add_pi`, and `surjective_projGen` (`1 ≤ n`).
2. **Section 4.4 — Examples & Singular Locus**: `projGen_two_pi_div_two`,
   `projGen_three_pi_div_two`, `volume_fundamentalDomain_singularLocus_eq_zero`, and
   `measure_singularLocus_eq_zero`.
3. **Section 4.4 — Regular Image, Inverse & Bijectivity**: `projGen_image_compl_singularLocus`
   onto `regularImage n`, `not_mem_projGen_compl_singularLocus_last` (`e_n` missed for `2 ≤ n`),
   explicit inverse `projGenInv`, round-trips (`projGenInv_projGen`, `projGen_projGenInv`),
   `projGen_bijOn_regularImage`, and `bijective_projGen_one`.
4. **Section 4.4 — Erratum 3 (Fiber Grouping in `B_n`)**: `projGroupingPaperRHS`,
   `projGroupingPaper_ne_witness`, `projGroupingPaper_neg_of_pi_le`, and sharp repair
   `projGen_singular_grouping_repaired`.
-/

public section

namespace Papers.arxiv_2212_02029

open scoped InnerProductSpace

private lemma pi_div_two_mem_Ico : Real.pi / 2 ∈ Set.Ico 0 Real.pi :=
  ⟨Real.pi_div_two_pos.le, div_lt_self Real.pi_pos one_lt_two⟩

/-! ### Section 4.3: General LG Fibration Projection and Surjectivity -/

section GeneralProjection
private lemma cos_ne_zero_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico 0 Real.pi)
    (hxpi : x ≠ Real.pi / 2) : Real.cos x ≠ 0 := fun h0 ↦ hxpi <| Real.injOn_cos ⟨hx.1, hx.2.le⟩
  ⟨pi_div_two_mem_Ico.1, pi_div_two_mem_Ico.2.le⟩ (h0.trans Real.cos_pi_div_two.symm)
private lemma prod_s1Sign_eq_first {n : ℕ} (hn : 1 ≤ n) {θ : Fin n → ℝ}
    (hθ : θ ∈ Multicomplex.fundamentalDomain n) {s : Finset (Fin n)} (hs : (⟨0, hn⟩ : Fin n) ∈ s) :
    (∏ m ∈ s, s1Sign (θ m)) = s1Sign (θ ⟨0, hn⟩) := by
  rw [← Finset.mul_prod_erase s _ hs, Finset.prod_eq_one fun m hm ↦ s1Sign_eq_one_of_mem_Ico <|
    ((Multicomplex.mem_fundamentalDomain_iff n θ).1 hθ).2 m (Nat.pos_of_ne_zero fun h ↦
      (Finset.mem_erase.1 hm).1 (Fin.ext h)), mul_one]
private lemma Iio_zero_eq_empty {n : ℕ} (hn : 1 ≤ n) : Finset.Iio (⟨0, hn⟩ : Fin n) = ∅ := by
  ext m; simp [Fin.lt_def]
private lemma erase_zero_eq_Ioi {n : ℕ} (hn : 1 ≤ n) : Finset.univ.erase (⟨0, hn⟩ : Fin n) =
    Finset.Ioi ⟨0, hn⟩ := by ext m; simp [Fin.lt_def, Fin.ext_iff]
private lemma succ_zero_eq_one {n : ℕ} (hn : 1 ≤ n) : (⟨0, hn⟩ : Fin n).succ = (1 : Fin (n + 1)) :=
  Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < n + 1)])
private noncomputable def circleAngle (a b : ℝ) : ℝ :=
  if 0 ≤ b then Real.arccos a else 2 * Real.pi - Real.arccos a
private lemma circleAngle_spec {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    circleAngle a b ∈ Set.Ico 0 (2 * Real.pi) ∧ Real.cos (circleAngle a b) = a ∧
      Real.sin (circleAngle a b) = b ∧ s1Sign (circleAngle a b) =
      if b ≠ 0 then (if 0 < b then 1 else -1) else (if 0 < a then 1 else -1) := by
  have ha : -1 ≤ a ∧ a ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hsin : Real.sin (Real.arccos a) = |b| := by
    rw [Real.sin_arccos, show 1 - a ^ 2 = b ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  dsimp [circleAngle]; by_cases hb : 0 ≤ b
  · simp only [hb, ↓reduceIte]; refine ⟨⟨Real.arccos_nonneg _, by linarith [Real.arccos_le_pi a,
      Real.pi_pos]⟩, Real.cos_arccos ha.1 ha.2, by rw [hsin, abs_of_nonneg hb], ?_⟩
    rcases eq_or_lt_of_le hb with rfl | hbp
    · rcases sq_eq_one_iff.1 (by linarith : a ^ 2 = 1) with rfl | rfl <;>
        simp [s1Sign_eq_neg_one_of_mem_Ico ⟨le_rfl, by linarith [Real.pi_pos]⟩]
    · simpa [hbp.ne', hbp] using s1Sign_eq_one_of_mem_Ico ⟨Real.arccos_nonneg _,
        Real.arccos_lt_pi.2 (by nlinarith [sq_pos_iff.2 hbp.ne', sq_nonneg (a + 1)])⟩
  · have hbn := not_le.1 hb
    have hpos : 0 < Real.arccos a := Real.arccos_pos.2 (by nlinarith [sq_pos_iff.2 hbn.ne])
    have hpi : Real.pi ≤ 2 * Real.pi - Real.arccos a := by linarith [Real.arccos_le_pi a]
    simp [hb, hbn.ne, hbn.not_gt, Real.cos_arccos ha.1 ha.2, hsin, abs_of_neg hbn, hpos,
      Real.pi_nonneg.trans hpi, s1Sign_eq_neg_one_of_mem_Ico ⟨hpi, by linarith⟩]
/-- Rewriting `e^{i_m (θ - (θ mod π))}` as `s1Sign θ` (`main.tex`, line 745). -/
theorem expUnit_sub_realModPi (n : ℕ) (k : Fin n) (θ : ℝ) :
    Multicomplex.expUnit n k (θ - realModPi θ) =
      algebraMap ℝ (Multicomplex ℝ n) (s1Sign θ) := by
  rw [show θ - realModPi θ = ((⌊θ / Real.pi⌋ : ℤ) : ℝ) * Real.pi by rw [realModPi_def]; ring,
    Multicomplex.expUnit_def, Real.cos_int_mul_pi, Real.sin_int_mul_pi, zero_smul, add_zero,
    s1Sign_def]
/-- Basis-sum expansion of `projAngles n θ` in `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem projAngles_eq_basis_sum (n : ℕ) (θ : Fin n → ℝ) :
    projAngles n θ =
      (∏ k : Fin n, Real.cos (θ k)) • EuclideanSpace.single (0 : Fin (n + 1)) 1 +
        ∑ k : Fin n, (Real.sin (θ k) * (∏ ℓ ∈ Finset.Ioi k, Real.cos (θ ℓ)) *
          (∏ m ∈ Finset.Iio k, s1Sign (θ m))) • EuclideanSpace.single k.succ (1 : ℝ) := by
  ext i; refine Fin.cases (by simp [Fin.succ_ne_zero]) (fun j ↦ ?_) i
  simp only [projAngles_succ_index, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.single, PiLp.single_apply, Fin.succ_ne_zero, ↓reduceIte, mul_zero, zero_add,
    WithLp.ofLp_sum, Finset.sum_apply, Fin.succ_inj]
  rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj.symm]) (by simp)]; simp
/-- Boxed basis-sum formula for `projGen` on `rotProd n θ` (`main.tex`, line 751). -/
theorem projGen_rotProd_basis_sum (n : ℕ) (θ : Fin n → ℝ) :
    (projGen n ⟨Multicomplex.rotProd n θ, rotProd_mem_simpleRotGroup θ⟩ :
      EuclideanSpace ℝ (Fin (n + 1))) =
      (∏ k : Fin n, Real.cos (θ k)) • EuclideanSpace.single (0 : Fin (n + 1)) 1 +
        ∑ k : Fin n, (Real.sin (θ k) * (∏ ℓ ∈ Finset.Ioi k, Real.cos (θ ℓ)) *
          (∏ m ∈ Finset.Iio k, s1Sign (θ m))) • EuclideanSpace.single k.succ (1 : ℝ) := by
  rw [projGen_rotProd, projAngles_eq_basis_sum]
/-- Coordinate evaluation of `projAngles` on `fundamentalDomain n` for `0 < k.val`. -/
theorem projAngles_fundamental_succ_pos {n : ℕ} (hn : 1 ≤ n) {θ : Fin n → ℝ}
    (hθ : θ ∈ Multicomplex.fundamentalDomain n) {k : Fin n} (hk : 0 < k.val) :
    projAngles n θ k.succ =
      s1Sign (θ ⟨0, hn⟩) * Real.sin (θ k) * ∏ ℓ ∈ Finset.Ioi k, Real.cos (θ ℓ) := by
  rw [projAngles_succ_index, prod_s1Sign_eq_first hn hθ (Finset.mem_Iio.2 (Fin.lt_def.2 hk))]; ring
/-- Simplified projection formula on `fundamentalDomain n` (`main.tex`, line 775). -/
theorem projGen_fundamental_eq {n : ℕ} (hn : 1 ≤ n) {θ : Fin n → ℝ}
    (hθ : θ ∈ Multicomplex.fundamentalDomain n) :
    (projGen n ⟨Multicomplex.rotProd n θ, rotProd_mem_simpleRotGroup θ⟩ :
      EuclideanSpace ℝ (Fin (n + 1))) =
      (∏ k : Fin n, Real.cos (θ k)) • EuclideanSpace.single (0 : Fin (n + 1)) 1 +
        (Real.sin (θ ⟨0, hn⟩) * ∏ k ∈ Finset.Ioi (⟨0, hn⟩ : Fin n), Real.cos (θ k)) •
          EuclideanSpace.single (Fin.succ ⟨0, hn⟩) (1 : ℝ) +
        s1Sign (θ ⟨0, hn⟩) • ∑ k ∈ Finset.Ioi (⟨0, hn⟩ : Fin n),
          (Real.sin (θ k) * ∏ ℓ ∈ Finset.Ioi k, Real.cos (θ ℓ)) •
            EuclideanSpace.single k.succ (1 : ℝ) := by
  rw [projGen_rotProd_basis_sum, add_assoc, ← Finset.add_sum_erase Finset.univ _
    (Finset.mem_univ (⟨0, hn⟩ : Fin n)), Iio_zero_eq_empty hn, Finset.prod_empty, mul_one,
    erase_zero_eq_Ioi hn, Finset.smul_sum]; congr 2
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [prod_s1Sign_eq_first hn hθ (Finset.mem_Iio.2 (Finset.mem_Ioi.1 hk)), smul_smul, mul_comm]
/-- Appending `α` to `φ` scales `projAngles n φ` by `cos α` and sets the `Fin.last` entry. -/
theorem projAngles_snoc (n : ℕ) (φ : Fin n → ℝ) (α : ℝ) :
    (∀ i : Fin (n + 1), projAngles (n + 1) (Fin.snoc φ α) i.castSucc =
        Real.cos α * projAngles n φ i) ∧ projAngles (n + 1) (Fin.snoc φ α) (Fin.last (n + 1)) =
        Real.sin α * ∏ m : Fin n, s1Sign (φ m) := by
  have himg (s : Finset (Fin n)) (g : ℝ → ℝ) : (∏ ℓ ∈ s.image Fin.castSucc,
      g ((Fin.snoc φ α : Fin (n + 1) → ℝ) ℓ)) = ∏ ℓ ∈ s, g (φ ℓ) := by
    rw [Finset.prod_image fun _ _ _ _ ↦ Fin.castSucc_inj.1]; simp
  refine ⟨fun i ↦ Fin.cases (by simp [Fin.prod_univ_castSucc]; ring) (fun j ↦ ?_) i, by
    rw [show (Fin.last (n + 1) : Fin (n + 2)) = (Fin.last n).succ from rfl, projAngles_succ_index,
      show Finset.Ioi (Fin.last n) = ∅ by ext x; simp [(Fin.le_last x).not_gt],
      Finset.prod_empty, mul_one, show Finset.Iio (Fin.last n) = Finset.univ.image Fin.castSucc by
        ext ℓ; cases ℓ using Fin.lastCases <;> simp, himg, Fin.snoc_last]⟩
  rw [show Fin.castSucc j.succ = j.castSucc.succ from rfl, projAngles_succ_index,
    projAngles_succ_index, show Finset.Ioi j.castSucc = insert (Fin.last n) ((Finset.Ioi j).image
      Fin.castSucc) by ext ℓ; cases ℓ using Fin.lastCases <;> simp [Fin.castSucc_lt_last,
      Fin.le_last], Finset.prod_insert (by simp), show Finset.Iio j.castSucc = (Finset.Iio j).image
      Fin.castSucc by ext ℓ; cases ℓ using Fin.lastCases <;> simp [(Fin.castSucc_lt_last _).not_gt],
    himg, himg, Fin.snoc_castSucc, Fin.snoc_last]; ring
/-- Shifting the first angle `θ 0` by `+π` negates `projAngles n θ` for `1 ≤ n`. -/
theorem projAngles_update_zero_add_pi {n : ℕ} (hn : 1 ≤ n) (θ : Fin n → ℝ) :
    projAngles n (Function.update θ ⟨0, hn⟩ (θ ⟨0, hn⟩ + Real.pi)) = -projAngles n θ := by
  let i0 : Fin n := ⟨0, hn⟩; let θ' := Function.update θ i0 (θ i0 + Real.pi)
  have hr (f : ℝ → ℝ) s (hs : i0 ∉ s) : (∏ k ∈ s, f (θ' k)) = ∏ k ∈ s, f (θ k) :=
    Finset.prod_congr rfl fun k hk ↦ by simp [θ', ne_of_mem_of_not_mem hk hs]
  ext j; refine Fin.cases ?_ (fun k ↦ ?_) j
  · rw [PiLp.neg_apply, projAngles_zero, projAngles_zero, ← Finset.mul_prod_erase Finset.univ
      (fun k ↦ Real.cos (θ' k)) (Finset.mem_univ i0), ← Finset.mul_prod_erase Finset.univ
      (fun k ↦ Real.cos (θ k)) (Finset.mem_univ i0), hr _ _ (Finset.notMem_erase _ _)]; simp [θ']
  · simp only [PiLp.neg_apply, projAngles_succ_index]; rcases eq_or_ne k i0 with rfl | hk0
    · rw [Iio_zero_eq_empty hn, Finset.prod_empty, mul_one, hr _ _ Finset.notMem_Ioi_self]
      dsimp [i0]; simp [mul_comm]
    · have hkpos : i0 < k := Fin.lt_def.2 (Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h))
      rw [hr _ _ fun h ↦ absurd (lt_trans hkpos (Finset.mem_Ioi.1 h)) (lt_irrefl _),
        ← Finset.mul_prod_erase (Finset.Iio k) _ (Finset.mem_Iio.2 hkpos),
        ← Finset.mul_prod_erase (Finset.Iio k) (fun m ↦ s1Sign (θ m)) (Finset.mem_Iio.2 hkpos),
        hr _ _ (Finset.notMem_erase _ _)]; dsimp [i0] at hk0 ⊢; simp [hk0]
/-- Shifting the first angle `θ 0` by `-π` negates `projAngles n θ` for `1 ≤ n`. -/
theorem projAngles_update_zero_sub_pi {n : ℕ} (hn : 1 ≤ n) (θ : Fin n → ℝ) :
    projAngles n (Function.update θ ⟨0, hn⟩ (θ ⟨0, hn⟩ - Real.pi)) = -projAngles n θ := by
  let i0 : Fin n := ⟨0, hn⟩; let θ₁ := Function.update θ i0 (θ i0 - Real.pi)
  have h := congrArg (-·) (projAngles_update_zero_add_pi hn θ₁)
  rwa [show Function.update θ₁ i0 (θ₁ i0 + Real.pi) = θ by ext k; by_cases hk : k = i0 <;>
    simp [θ₁, hk, Function.update_of_ne], neg_neg, eq_comm] at h
private noncomputable def flipFirst {n : ℕ} (hn : 1 ≤ n) (θ : Fin n → ℝ) : Fin n → ℝ :=
  Function.update θ ⟨0, hn⟩
    (if θ ⟨0, hn⟩ < Real.pi then θ ⟨0, hn⟩ + Real.pi else θ ⟨0, hn⟩ - Real.pi)
private lemma flipFirst_props {n : ℕ} (hn : 1 ≤ n) {θ : Fin n → ℝ}
    (hθ : θ ∈ Multicomplex.fundamentalDomain n) :
    flipFirst hn θ ∈ Multicomplex.fundamentalDomain n ∧
      projAngles n (flipFirst hn θ) = -projAngles n θ ∧
      s1Sign (flipFirst hn θ ⟨0, hn⟩) = -s1Sign (θ ⟨0, hn⟩) ∧
      ∀ k : Fin n, 0 < k.val → flipFirst hn θ k = θ k := by
  have hdom := (Multicomplex.mem_fundamentalDomain_iff n θ).1 hθ
  have hpos (k : Fin n) (hk : 0 < k.val) : flipFirst hn θ k = θ k :=
    Function.update_of_ne (Fin.ne_of_val_ne hk.ne') _ _
  refine ⟨(Multicomplex.mem_fundamentalDomain_iff n _).2 ⟨fun _ ↦ by
    have h0 := hdom.1 hn; dsimp [flipFirst]; rw [Function.update_self]; split_ifs <;>
    exact ⟨by linarith [h0.1, Real.pi_pos], by linarith [h0.2, Real.pi_pos]⟩,
    fun k hk ↦ (hpos k hk).symm ▸ hdom.2 k hk⟩, by
      dsimp [flipFirst]; split_ifs
      exacts [projAngles_update_zero_add_pi hn θ, projAngles_update_zero_sub_pi hn θ],
    by simp [flipFirst]; split_ifs <;> simp, hpos⟩
/-- Every point on `S^n` (`1 ≤ n`) is hit by `projGen n` from `fundamentalDomain n`. -/
theorem surjective_projGen_fundamentalDomain {n : ℕ} (hn : 1 ≤ n)
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ∃ θ ∈ Multicomplex.fundamentalDomain n,
      projGen n ⟨Multicomplex.rotProd n θ, rotProd_mem_simpleRotGroup θ⟩ = y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0); clear hn
  induction m with
  | zero =>
    obtain ⟨hm, hc, hs, _⟩ := circleAngle_spec (by simpa [mem_sphere_zero_iff_norm.1 y.2,
      Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq y.1).symm)
    exact ⟨fun _ ↦ circleAngle (y.1 0) (y.1 1), (Multicomplex.mem_fundamentalDomain_iff 1 _).2
      ⟨fun _ ↦ hm, fun k hk ↦ by fin_cases k; simp at hk⟩, by
      rw [projGen_rotProd_sphere]; ext1; ext i; fin_cases i <;> simp [hc, hs]; rfl⟩
  | succ m ih =>
    let d := m + 1; let s := y.1 (Fin.last (d + 1)); let i0 : Fin d := ⟨0, Nat.succ_pos m⟩
    let u : EuclideanSpace ℝ (Fin (d + 1)) :=
      (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm fun i ↦ y.1 i.castSucc
    have hnorm : ‖u‖ ^ 2 + s ^ 2 = 1 := by
      have hy := (EuclideanSpace.norm_sq_eq y.1).symm
      rw [mem_sphere_zero_iff_norm.1 y.2, one_pow, Fin.sum_univ_castSucc] at hy
      simpa [EuclideanSpace.norm_sq_eq, u, s, Real.norm_eq_abs, sq_abs] using hy
    obtain ⟨φ, hφ, hφu⟩ : ∃ φ ∈ Multicomplex.fundamentalDomain d, ‖u‖ • projAngles d φ = u := by
      by_cases hu0 : u = 0
      · exact ⟨0, (Multicomplex.mem_fundamentalDomain_iff d _).2 ⟨fun _ ↦ ⟨le_rfl,
          Real.two_pi_pos⟩, fun _ _ ↦ ⟨le_rfl, Real.pi_pos⟩⟩, by simp [hu0]⟩
      · have hup := norm_pos_iff.2 hu0
        obtain ⟨φ, hφ, h⟩ := ih ⟨‖u‖⁻¹ • u, by simp [norm_smul, hup.ne']⟩
        refine ⟨φ, hφ, ?_⟩
        simpa [projGen_rotProd_sphere, smul_smul, hup.ne'] using congrArg (fun z ↦ ‖u‖ • z.1) h
    have hcos : Real.cos (Real.arccos ‖u‖) = ‖u‖ := Real.cos_arccos
      (by linarith [norm_nonneg u]) (by nlinarith [sq_nonneg (‖u‖ - 1), sq_nonneg s])
    have hsin : Real.sin (Real.arccos ‖u‖) = |s| := by
      rw [Real.sin_arccos, show 1 - ‖u‖ ^ 2 = s ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    have hsab (x : ℝ) (hx : 0 ≤ s1Sign x * s) : |s| * s1Sign x = s := by
      rcases s1Sign_eq_one_or_neg_one x with h | h <;> rw [h] at hx ⊢ <;>
        [rw [mul_one, abs_of_nonneg]; (rw [mul_neg_one, abs_of_nonpos, neg_neg])] <;> linarith
    obtain ⟨α, hα, φ', hφ', hi, hl⟩ : ∃ α ∈ Set.Ico 0 Real.pi,
        ∃ φ' ∈ Multicomplex.fundamentalDomain d,
          Real.cos α • projAngles d φ' = u ∧ Real.sin α * s1Sign (φ' i0) = s := by
      by_cases hsame : 0 ≤ s1Sign (φ i0) * s
      · exact ⟨Real.arccos ‖u‖, ⟨Real.arccos_nonneg _, Real.arccos_lt_pi.2
          (neg_one_lt_zero.trans_le (norm_nonneg u))⟩, φ, hφ, by rw [hcos, hφu],
          by rw [hsin]; exact hsab _ hsame⟩
      · obtain ⟨hφ', hproj', hsgn', _⟩ := flipFirst_props (Nat.succ_pos m) hφ
        exact ⟨Real.pi - Real.arccos ‖u‖, ⟨by linarith [Real.arccos_le_pi ‖u‖], by
          linarith [Real.arccos_pos.2 (by nlinarith [sq_pos_iff.2 (show s ≠ 0 from fun hs ↦
            hsame (by simp [hs])), sq_nonneg (‖u‖ - 1)] : ‖u‖ < 1)]⟩, _, hφ',
          by rw [Real.cos_pi_sub, hcos, neg_smul, hproj', smul_neg, neg_neg, hφu],
          by rw [Real.sin_pi_sub, hsin]; exact hsab _ (by
            rw [show i0 = ⟨0, Nat.succ_pos m⟩ from rfl, hsgn']; linarith)⟩
    have hfd := (Multicomplex.mem_fundamentalDomain_iff d φ').1 hφ'
    refine ⟨Fin.snoc φ' α, (Multicomplex.mem_fundamentalDomain_iff (d + 1) _).2 ⟨fun _ ↦ by
      simpa using hfd.1 (Nat.succ_pos m), Fin.lastCases (fun _ ↦ by simpa [d] using hα)
      (fun j hj ↦ by simpa [d] using hfd.2 j hj)⟩, by
      rw [projGen_rotProd_sphere]; ext1; ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [coe_projAnglesSphere, (projAngles_snoc d φ' α).2,
          prod_s1Sign_eq_first (Nat.succ_pos m) hφ' (Finset.mem_univ i0), hl]
      · rw [coe_projAnglesSphere, (projAngles_snoc d φ' α).1 j]; exact congrArg (· j) hi⟩
/-- For `1 ≤ n`, `projGen n : simpleRotGroup n → S^n` is surjective (`main.tex`, line 757). -/
theorem surjective_projGen {n : ℕ} (hn : 1 ≤ n) : Function.Surjective (projGen n) := fun y ↦
  let ⟨θ, _, hθ⟩ := surjective_projGen_fundamentalDomain hn y
  ⟨⟨Multicomplex.rotProd n θ, rotProd_mem_simpleRotGroup θ⟩, hθ⟩
end GeneralProjection

/-! ### Section 4.4: Worked Examples and Singular Locus Measure Zero -/

section ExamplesAndMeasureZero
/-- Explicit `S^3_{G_2} → S^2` coordinate expansion (`main.tex`, lines 781–786). -/
theorem projGen_two_eq (θ₁ θ₂ : ℝ) :
    (projGen 2 ⟨Multicomplex.rotProd 2 ![θ₁, θ₂], rotProd_mem_simpleRotGroup _⟩ :
      EuclideanSpace ℝ (Fin 3)) =
      (Real.cos θ₁ * Real.cos θ₂) • EuclideanSpace.single 0 (1 : ℝ) +
        (Real.sin θ₁ * Real.cos θ₂) • EuclideanSpace.single 1 (1 : ℝ) +
        (s1Sign θ₁ * Real.sin θ₂) • EuclideanSpace.single 2 (1 : ℝ) := by
  rw [projGen_rotProd_basis_sum, Fin.prod_univ_two, Fin.sum_univ_two]
  simp [show Finset.Iio (0 : Fin 2) = ∅ by decide, show Finset.Ioi (0 : Fin 2) = {1} by decide,
    show Finset.Ioi (1 : Fin 2) = ∅ by decide, show Finset.Iio (1 : Fin 2) = {0} by decide,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, mul_comm (Real.sin θ₂)]; abel
/-- Evaluation of `projGen 2` at `θ₂ = π / 2` (`main.tex`, lines 792–808). -/
theorem projGen_two_pi_div_two (θ₁ : ℝ) :
    (projGen 2 ⟨Multicomplex.rotProd 2 ![θ₁, Real.pi / 2], rotProd_mem_simpleRotGroup _⟩ :
      EuclideanSpace ℝ (Fin 3)) = s1Sign θ₁ • EuclideanSpace.single 2 (1 : ℝ) ∧
    (θ₁ ∈ Set.Ico 0 Real.pi →
      (projGen 2 ⟨Multicomplex.rotProd 2 ![θ₁, Real.pi / 2], rotProd_mem_simpleRotGroup _⟩ :
        EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 2 (1 : ℝ)) ∧
    (θ₁ ∈ Set.Ico Real.pi (2 * Real.pi) →
      (projGen 2 ⟨Multicomplex.rotProd 2 ![θ₁, Real.pi / 2], rotProd_mem_simpleRotGroup _⟩ :
        EuclideanSpace ℝ (Fin 3)) = -EuclideanSpace.single 2 (1 : ℝ)) := by
  have h := projGen_two_eq θ₁ (Real.pi / 2)
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_smul, zero_add, mul_one] at h
  exact ⟨h, fun h0 ↦ by rw [h, s1Sign_eq_one_of_mem_Ico h0, one_smul],
    fun h0 ↦ by rw [h, s1Sign_eq_neg_one_of_mem_Ico h0, neg_one_smul]⟩
/-- Explicit `S^7_{G_3} → S^3` expansion for `θ₂ ∈ [0, π)` (`main.tex`, lines 814–834). -/
theorem projGen_three_eq {θ₁ θ₂ θ₃ : ℝ} (hθ₂ : θ₂ ∈ Set.Ico 0 Real.pi) :
    (projGen 3 ⟨Multicomplex.rotProd 3 ![θ₁, θ₂, θ₃], rotProd_mem_simpleRotGroup _⟩ :
      EuclideanSpace ℝ (Fin 4)) =
      (Real.cos θ₁ * Real.cos θ₂ * Real.cos θ₃) • EuclideanSpace.single 0 (1 : ℝ) +
        (Real.sin θ₁ * Real.cos θ₂ * Real.cos θ₃) • EuclideanSpace.single 1 (1 : ℝ) +
        (s1Sign θ₁ * Real.sin θ₂ * Real.cos θ₃) • EuclideanSpace.single 2 (1 : ℝ) +
        (s1Sign θ₁ * Real.sin θ₃) • EuclideanSpace.single 3 (1 : ℝ) := by
  rw [projGen_rotProd_basis_sum, Fin.prod_univ_three, Fin.sum_univ_three]
  simp [show Finset.Ioi (0 : Fin 3) = {1, 2} by decide, show Finset.Ioi (1 : Fin 3) = {2} by decide,
    show Finset.Ioi (2 : Fin 3) = ∅ by decide, show Finset.Iio (0 : Fin 3) = ∅ by decide,
    show Finset.Iio (1 : Fin 3) = {0} by decide, show Finset.Iio (2 : Fin 3) = {0, 1} by decide,
    Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2), Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, s1Sign_eq_one_of_mem_Ico hθ₂,
    show (2 : Fin 3).succ = (3 : Fin 4) from rfl, mul_assoc, mul_comm _ (s1Sign θ₁)]; abel
/-- Evaluation of `projGen 3` at `θ₃ = π / 2` for `θ₂ ∈ [0, π)` (`main.tex`, lines 840–866). -/
theorem projGen_three_pi_div_two {θ₁ θ₂ : ℝ} (hθ₂ : θ₂ ∈ Set.Ico 0 Real.pi) :
    (projGen 3 ⟨Multicomplex.rotProd 3 ![θ₁, θ₂, Real.pi / 2], rotProd_mem_simpleRotGroup _⟩ :
      EuclideanSpace ℝ (Fin 4)) = s1Sign θ₁ • EuclideanSpace.single 3 (1 : ℝ) ∧
    (θ₁ ∈ Set.Ico 0 Real.pi →
      (projGen 3 ⟨Multicomplex.rotProd 3 ![θ₁, θ₂, Real.pi / 2], rotProd_mem_simpleRotGroup _⟩ :
        EuclideanSpace ℝ (Fin 4)) = EuclideanSpace.single 3 (1 : ℝ)) ∧
    (θ₁ ∈ Set.Ico Real.pi (2 * Real.pi) →
      (projGen 3 ⟨Multicomplex.rotProd 3 ![θ₁, θ₂, Real.pi / 2], rotProd_mem_simpleRotGroup _⟩ :
        EuclideanSpace ℝ (Fin 4)) = -EuclideanSpace.single 3 (1 : ℝ)) := by
  have h := projGen_three_eq (θ₁ := θ₁) (θ₃ := Real.pi / 2) hθ₂
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_smul, zero_add, mul_one] at h
  exact ⟨h, fun h0 ↦ by rw [h, s1Sign_eq_one_of_mem_Ico h0, one_smul],
    fun h0 ↦ by rw [h, s1Sign_eq_neg_one_of_mem_Ico h0, neg_one_smul]⟩
/-- The singular angle subset of `fundamentalDomain n` has Lebesgue measure zero. -/
theorem volume_fundamentalDomain_singularLocus_eq_zero (n : ℕ) :
    MeasureTheory.volume {θ ∈ Multicomplex.fundamentalDomain n |
      ∃ k : Fin n, 0 < k.val ∧ θ k = Real.pi / 2} = 0 := by
  let H (k : Fin n) : AffineSubspace ℝ (Fin n → ℝ) :=
    AffineSubspace.mk' (fun _ ↦ Real.pi / 2) (LinearMap.ker (LinearMap.proj k))
  exact MeasureTheory.measure_mono_null (fun θ ⟨_, k, _, hk⟩ ↦ Set.mem_iUnion.2 ⟨k, by
    simp [H, AffineSubspace.mem_mk', vsub_eq_sub, hk]⟩) <| MeasureTheory.measure_iUnion_null
    fun k ↦ MeasureTheory.Measure.addHaar_affineSubspace _ (H k) fun ht ↦ by
      simpa [H, AffineSubspace.mem_mk', vsub_eq_sub, Real.pi_ne_zero] using
        (by rw [ht]; trivial : Function.update (fun _ : Fin n ↦ Real.pi / 2) k 0 ∈ H k)
private lemma mem_singularLocus_iff_toEuclidean {n : ℕ} (w : simpleRotGroup n) :
    w ∈ singularLocus n ↔ ∃ k : Fin n, 0 < k.val ∧ ∀ s : Finset (Fin n), k ∉ s →
      Multicomplex.toEuclidean n w.1 s = 0 := by
  rw [mem_singularLocus_iff]; refine exists_congr fun k ↦ and_congr_right fun hk ↦ ?_
  have hm := ((Multicomplex.mem_fundamentalDomain_iff n _).1 (rotAngleOf_mem w)).2 k hk
  simp_rw [← rotProd_rotAngleOf w, Multicomplex.toEuclidean_apply, Multicomplex.coord_rotProd]
  refine ⟨fun h0 s hks ↦ by rw [Finset.prod_eq_zero (Finset.mem_compl.2 hks) (by simp [h0]),
    mul_zero], fun hall ↦ by_contra fun hn ↦ ?_⟩
  rcases mul_eq_zero.1 (hall (Finset.univ.filter fun j ↦ Real.cos (rotAngleOf w j) = 0)
    (by simp [cos_ne_zero_of_mem_Ico hm hn])) with h | h <;>
    obtain ⟨j, hj, h0⟩ := Finset.prod_eq_zero_iff.1 h <;>
    [simpa [(Finset.mem_filter.1 hj).2, h0] using Real.cos_sq_add_sin_sq (rotAngleOf w j);
     simp_all]
/-- `singularLocus n` has measure zero under pushforward from `fundamentalDomain n`. -/
theorem measure_singularLocus_eq_zero (n : ℕ) :
    let _ : MeasurableSpace (simpleRotGroup n) :=
      MeasurableSpace.comap (fun w : simpleRotGroup n ↦ Multicomplex.toEuclidean n w.1)
        inferInstance
    MeasureTheory.Measure.map
      (fun θ : Fin n → ℝ ↦
        (⟨Multicomplex.rotProd n θ, rotProd_mem_simpleRotGroup θ⟩ : simpleRotGroup n))
      (MeasureTheory.volume.restrict (Multicomplex.fundamentalDomain n))
      (singularLocus n) = 0 := by
  dsimp only; let inst := MeasurableSpace.comap
    (fun w : simpleRotGroup n ↦ Multicomplex.toEuclidean n w.1) inferInstance
  let f (θ : Fin n → ℝ) : simpleRotGroup n :=
    ⟨Multicomplex.rotProd n θ, rotProd_mem_simpleRotGroup θ⟩
  have hf : @Measurable _ _ _ inst f := fun _ ⟨_, ht, hts⟩ ↦ hts ▸ (by
    convert (PiLp.continuous_toLp 2 _).comp (continuous_pi fun s ↦ (by
      simp_rw [Multicomplex.coord_rotProd]; fun_prop : Continuous fun θ : Fin n → ℝ ↦
        Multicomplex.coord (Multicomplex.rotProd n θ) s)) using 1
    ext θ s; exact Multicomplex.toEuclidean_apply n _ s :
      Continuous fun θ : Fin n → ℝ ↦ Multicomplex.toEuclidean n (f θ).1).measurable ht
  have hs : @MeasurableSet (simpleRotGroup n) inst (singularLocus n) :=
    ⟨⋃ k : {k : Fin n // 0 < k.val}, ⋂ s : {s : Finset (Fin n) // k.1 ∉ s},
        {v : EuclideanSpace ℝ (Finset (Fin n)) | v s.1 = 0},
      MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun s ↦ (isClosed_eq
        ((continuous_apply s.1).comp (PiLp.continuous_ofLp 2 _)) continuous_const).measurableSet,
      by ext w; rw [mem_singularLocus_iff_toEuclidean]; simp⟩
  rw [@MeasureTheory.Measure.map_apply _ _ _ inst _ f hf _ hs,
    MeasureTheory.Measure.restrict_apply (hf hs)]
  convert volume_fundamentalDomain_singularLocus_eq_zero n using 2
  ext θ; exact ⟨fun ⟨h, hd⟩ ↦ ⟨hd, by simpa [f, rotAngleOf_rotProd hd] using h⟩,
    fun ⟨hd, h⟩ ↦ ⟨by simpa [f, rotAngleOf_rotProd hd] using h, hd⟩⟩
end ExamplesAndMeasureZero

/-! ### Section 4.4: Regular Image, Explicit Inverse, and Bijectivity off `B_n` -/

section RegularInverseAndBijection
/-- Regular target image in `S^n`: points with at least one of the first two coords nonzero. -/
def regularImage (n : ℕ) : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  {y | (y : EuclideanSpace ℝ (Fin (n + 1))) 0 ≠ 0 ∨ (y : EuclideanSpace ℝ (Fin (n + 1))) 1 ≠ 0}
/-- Definitional unfolding of `regularImage`. -/
theorem regularImage_def (n : ℕ) : regularImage n =
    {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 |
      (y : EuclideanSpace ℝ (Fin (n + 1))) 0 ≠ 0 ∨
        (y : EuclideanSpace ℝ (Fin (n + 1))) 1 ≠ 0} := by rfl
@[simp, grind =] theorem mem_regularImage_iff {n : ℕ}
    {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} : y ∈ regularImage n ↔
    (y : EuclideanSpace ℝ (Fin (n + 1))) 0 ≠ 0 ∨
      (y : EuclideanSpace ℝ (Fin (n + 1))) 1 ≠ 0 := by rw [regularImage_def]; rfl
/-- When `n = 1`, `regularImage 1` is all of `S^1`. -/
@[simp] theorem regularImage_one_eq_univ : regularImage 1 = Set.univ := by
  ext y; simp only [mem_regularImage_iff, Set.mem_univ, iff_true]; by_contra h; push Not at h
  have hsq := EuclideanSpace.norm_sq_eq y.1
  rw [mem_sphere_zero_iff_norm.1 y.2, one_pow, Fin.sum_univ_two] at hsq; simp [h.1, h.2] at hsq
/-- When `n = 1`, `singularLocus 1` is empty. -/
@[simp] theorem singularLocus_one_eq_empty : singularLocus 1 = ∅ := by
  ext w; simp [mem_singularLocus_iff]
/-- Every element outside `singularLocus n` maps into `regularImage n`. -/
theorem projGen_mem_regularImage_of_not_mem_singularLocus {n : ℕ} (hn : 1 ≤ n)
    {w : simpleRotGroup n} (hw : w ∉ singularLocus n) : projGen n w ∈ regularImage n := by
  let θ := rotAngleOf w; let i0 : Fin n := ⟨0, hn⟩; rw [mem_regularImage_iff]; by_contra hz
  push Not at hz; obtain ⟨h0, h1⟩ := hz
  rw [coe_projGen, projAngles_zero, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
    erase_zero_eq_Ioi hn] at h0
  rw [coe_projGen, ← succ_zero_eq_one hn, projAngles_succ_index, Iio_zero_eq_empty hn,
    Finset.prod_empty, mul_one] at h1
  exact (Finset.prod_ne_zero_iff.2 fun k hk ↦ let hki : i0 < k := Finset.mem_Ioi.1 hk
    cos_ne_zero_of_mem_Ico (((Multicomplex.mem_fundamentalDomain_iff n θ).1 (rotAngleOf_mem w)).2
      k hki) fun h ↦ hw (mem_singularLocus_iff.2 ⟨k, hki, h⟩))
    (sq_eq_zero_iff.1 <| by nlinarith [Real.cos_sq_add_sin_sq (θ i0)])
/-- Prefix sum of squared coordinates `∑_{i ≤ m} (y i)^2`. -/
noncomputable def normPrefixSq {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) (m : ℕ) : ℝ :=
  ∑ i : Fin (n + 1), if i.val ≤ m then (y i) ^ 2 else 0
/-- Definitional unfolding of `normPrefixSq`. -/
theorem normPrefixSq_def {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) (m : ℕ) :
    normPrefixSq y m = ∑ i : Fin (n + 1), if i.val ≤ m then (y i) ^ 2 else 0 := by rfl
private lemma normPrefixSq_succ {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) (k : Fin n) :
    normPrefixSq y (k.val + 1) = normPrefixSq y k.val + y k.succ ^ 2 := by
  simp only [normPrefixSq_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k.succ),
    Fin.val_succ, le_refl, ↓reduceIte, Nat.not_succ_le_self, zero_add, add_comm (y k.succ ^ 2)]
  congr 1; exact Finset.sum_congr rfl fun i hi ↦ by
    have : i.val ≠ k.val + 1 := by simpa using Fin.val_ne_of_ne (Finset.mem_erase.1 hi).1
    split_ifs <;> first | rfl | omega
private lemma normPrefixSq_one {n : ℕ} (hn : 1 ≤ n) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    normPrefixSq y 1 = y 0 ^ 2 + y 1 ^ 2 := by
  have h := normPrefixSq_succ y ⟨0, hn⟩; rw [succ_zero_eq_one hn] at h
  rw [h, normPrefixSq_def, Finset.sum_eq_single 0 (fun _ _ hi ↦ ite_eq_right_iff.2 fun h0 ↦
    absurd (Fin.ext (Nat.le_zero.1 h0)) hi) (by simp)]; simp
private lemma normPrefixSq_pos_of_mem {n : ℕ} (hn : 1 ≤ n)
    {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} (hy : y ∈ regularImage n)
    {m : ℕ} (hm : 1 ≤ m) : 0 < normPrefixSq y.1 m := by
  have h1 : 0 < normPrefixSq y.1 1 := by
    rw [normPrefixSq_one hn]; rcases mem_regularImage_iff.1 hy with h | h <;> positivity
  exact h1.trans_le <| Finset.sum_le_sum fun _ _ ↦ by
    split_ifs <;> first | exact le_rfl | omega | positivity
/-- Recursive sign array `Q k ∈ {1, -1}` recovering the signs of cumulative cosine products. -/
noncomputable def projGenInvSign {n : ℕ} (hn : 1 ≤ n)
    (y : EuclideanSpace ℝ (Fin (n + 1))) : ℕ → ℝ
  | 0 => if y 1 ≠ 0 then (if 0 < y 1 then 1 else -1) else (if 0 < y 0 then 1 else -1)
  | k + 1 => if h : k + 2 < n + 1 then
      if y ⟨k + 2, h⟩ ≠ 0 then (if 0 < y ⟨k + 2, h⟩ then 1 else -1) else projGenInvSign hn y k
    else projGenInvSign hn y k
private lemma projGenInvSign_eq_one_or_neg_one {n : ℕ} (hn : 1 ≤ n)
    (y : EuclideanSpace ℝ (Fin (n + 1))) (k : ℕ) :
    projGenInvSign hn y k = 1 ∨ projGenInvSign hn y k = -1 := by
  induction k <;> dsimp [projGenInvSign] <;> split_ifs <;> simp [*]
private lemma projGenInvSign_mul_self {n : ℕ} (hn : 1 ≤ n) (y : EuclideanSpace ℝ (Fin (n + 1)))
    (k : ℕ) : projGenInvSign hn y k * projGenInvSign hn y k = 1 := by
  rcases projGenInvSign_eq_one_or_neg_one hn y k with h | h <;> simp [h]
private lemma projGenInvSign_succ_fin {n : ℕ} (hn : 1 ≤ n) (y : EuclideanSpace ℝ (Fin (n + 1)))
    {k : Fin n} (hk : 0 < k.val) : projGenInvSign hn y k.val =
      if y k.succ ≠ 0 then (if 0 < y k.succ then 1 else -1)
      else projGenInvSign hn y (k.val - 1) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'; have := k.isLt
  simp [hm, projGenInvSign, show m + 2 < n + 1 by omega,
    show (⟨m + 2, by omega⟩ : Fin (n + 1)) = k.succ from Fin.ext (by simp [hm])]
/-- Angle tuple recovered by the explicit inverse map `projGenInv`. -/
noncomputable def projGenInvAngles (n : ℕ) (hn : 1 ≤ n)
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : Fin n → ℝ := fun k ↦
  if k.val = 0 then
    let P₁ := (projGenInvSign hn y.1 0 * projGenInvSign hn y.1 (n - 1)) *
      Real.sqrt (normPrefixSq y.1 1)
    if 0 ≤ y.1 1 / P₁ then Real.arccos (y.1 0 / P₁) else 2 * Real.pi - Real.arccos (y.1 0 / P₁)
  else Real.arccos ((projGenInvSign hn y.1 (k.val - 1) * projGenInvSign hn y.1 k.val) *
    Real.sqrt (normPrefixSq y.1 k.val / normPrefixSq y.1 (k.val + 1)))
private lemma projGenInvAngles_zero {n : ℕ} (hn : 1 ≤ n)
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    let P₁ := (projGenInvSign hn y.1 0 * projGenInvSign hn y.1 (n - 1)) * √(normPrefixSq y.1 1)
    projGenInvAngles n hn y ⟨0, hn⟩ = circleAngle (y.1 0 / P₁) (y.1 1 / P₁) := by
  simp [projGenInvAngles, circleAngle]
private lemma projGenInvAngles_pos {n : ℕ} (hn : 1 ≤ n)
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) {k : Fin n} (hk : 0 < k.val) :
    projGenInvAngles n hn y k = Real.arccos ((projGenInvSign hn y.1 (k.val - 1) *
      projGenInvSign hn y.1 k.val) * √(normPrefixSq y.1 k.val / normPrefixSq y.1 (k.val + 1))) := by
  simp [projGenInvAngles, hk.ne']
/-- Explicit inverse of `projGen n` on `regularImage n` (`main.tex`, line 883). -/
noncomputable def projGenInv (n : ℕ) (hn : 1 ≤ n)
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : simpleRotGroup n :=
  ⟨Multicomplex.rotProd n (projGenInvAngles n hn y), rotProd_mem_simpleRotGroup _⟩
/-- Definitional unfolding of `projGenInv`. -/
theorem projGenInv_def (n : ℕ) (hn : 1 ≤ n)
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : projGenInv n hn y =
    ⟨Multicomplex.rotProd n (projGenInvAngles n hn y), rotProd_mem_simpleRotGroup _⟩ := by rfl
private lemma invP1_props {n : ℕ} (hn : 1 ≤ n)
    {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} (hy : y ∈ regularImage n) :
    let P₁ := (projGenInvSign hn y.1 0 * projGenInvSign hn y.1 (n - 1)) * √(normPrefixSq y.1 1)
    0 < normPrefixSq y.1 1 ∧ P₁ ≠ 0 ∧ (y.1 0 / P₁) ^ 2 + (y.1 1 / P₁) ^ 2 = 1 := by
  intro P₁; have hp := normPrefixSq_pos_of_mem hn hy le_rfl
  have hsq : P₁ ^ 2 = normPrefixSq y.1 1 := by simp [P₁, mul_pow, Real.sq_sqrt hp.le,
    show ∀ x, projGenInvSign hn y.1 x ^ 2 = 1 from fun x ↦ by rw [sq, projGenInvSign_mul_self]]
  have hne : P₁ ≠ 0 := fun h ↦ by simp [h] at hsq; linarith
  exact ⟨hp, hne, by rw [div_pow, div_pow, ← add_div, ← normPrefixSq_one hn, ← hsq,
    div_self (pow_ne_zero 2 hne)]⟩
private lemma inv_cos_bounds {n : ℕ} (hn : 1 ≤ n)
    {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} (hy : y ∈ regularImage n)
    {k : Fin n} (hk : 0 < k.val) :
    let c := (projGenInvSign hn y.1 (k.val - 1) * projGenInvSign hn y.1 k.val) *
      √(normPrefixSq y.1 k.val / normPrefixSq y.1 (k.val + 1)); -1 < c ∧ c ≤ 1 ∧ c ≠ 0 := by
  have hpks := normPrefixSq_pos_of_mem hn hy (by omega : 1 ≤ k.val + 1)
  have hr := Real.sqrt_pos.2 (div_pos (normPrefixSq_pos_of_mem hn hy hk) hpks); dsimp only
  rcases eq_or_ne (projGenInvSign hn y.1 (k.val - 1)) (projGenInvSign hn y.1 k.val) with hs | hs
  · rw [← hs, projGenInvSign_mul_self, one_mul]
    exact ⟨by linarith, Real.sqrt_le_one.2 ((div_le_one hpks).2
      (by rw [normPrefixSq_succ]; linarith [sq_nonneg (y.1 k.succ)])), hr.ne'⟩
  · have hlt : √(normPrefixSq y.1 k.val / normPrefixSq y.1 (k.val + 1)) < 1 :=
      (Real.sqrt_lt' one_pos).2 <| by
        rw [one_pow, div_lt_one hpks, normPrefixSq_succ]
        exact lt_add_of_pos_right _ (sq_pos_iff.2 fun hz ↦ hs ((projGenInvSign_succ_fin hn y.1
          hk).trans (ite_eq_right_iff.2 fun h ↦ absurd hz h)).symm)
    rw [show projGenInvSign hn y.1 (k.val - 1) * projGenInvSign hn y.1 k.val = -1 by
      rcases projGenInvSign_eq_one_or_neg_one hn y.1 (k.val - 1) with h1 | h1 <;>
        rcases projGenInvSign_eq_one_or_neg_one hn y.1 k.val with h2 | h2 <;> simp_all,
      neg_one_mul]; exact ⟨by linarith, by linarith, neg_ne_zero.2 hr.ne'⟩
private lemma projGenInvAngles_mem_and_reg {n : ℕ} (hn : 1 ≤ n)
    {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} (hy : y ∈ regularImage n) :
    projGenInvAngles n hn y ∈ Multicomplex.fundamentalDomain n ∧
      ∀ k : Fin n, 0 < k.val → projGenInvAngles n hn y k ≠ Real.pi / 2 :=
  ⟨(Multicomplex.mem_fundamentalDomain_iff n _).2 ⟨fun _ ↦ by
      simpa [projGenInvAngles_zero] using (circleAngle_spec (invP1_props hn hy).2.2).1,
    fun k hk ↦ by rw [projGenInvAngles_pos hn y hk]; exact ⟨Real.arccos_nonneg _,
      Real.arccos_lt_pi.2 (inv_cos_bounds hn hy hk).1⟩⟩, fun k hk ↦ by
    simpa [projGenInvAngles_pos hn y hk, Real.arccos_eq_pi_div_two] using
      (inv_cos_bounds hn hy hk).2.2⟩
/-- For `y ∈ regularImage n`, `projGenInv n hn y` lies outside `singularLocus n`. -/
theorem projGenInv_not_mem_singularLocus {n : ℕ} (hn : 1 ≤ n)
    {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} (hy : y ∈ regularImage n) :
    projGenInv n hn y ∉ singularLocus n := fun h ↦ by
  obtain ⟨k, hk, heq⟩ := mem_singularLocus_iff.1 h; have hmem := projGenInvAngles_mem_and_reg hn hy
  rw [projGenInv_def, rotAngleOf_rotProd hmem.1] at heq; exact hmem.2 k hk heq
private lemma prod_Ioi_projGenInv_cos {n : ℕ} (hn : 1 ≤ n)
    {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} (hy : y ∈ regularImage n)
    (k : Fin n) : (∏ ℓ ∈ Finset.Ioi k, Real.cos (projGenInvAngles n hn y ℓ)) =
      (projGenInvSign hn y.1 k.val * projGenInvSign hn y.1 (n - 1)) *
        √(normPrefixSq y.1 (k.val + 1)) := by
  obtain ⟨d, hd⟩ : ∃ d, n - 1 - k.val = d := ⟨_, rfl⟩; induction d generalizing k with
  | zero =>
    have hle : ∀ i : Fin (n + 1), i.val ≤ n := fun i ↦ Nat.le_of_lt_succ i.isLt
    have hn1 : normPrefixSq y.1 n = 1 := by
      simpa [normPrefixSq_def, mem_sphere_zero_iff_norm.1 y.2, hle] using
        (EuclideanSpace.norm_sq_eq y.1).symm
    rw [show Finset.Ioi k = ∅ from Finset.eq_empty_of_forall_notMem fun ℓ hℓ ↦
        (by have := ℓ.isLt; have := Finset.mem_Ioi.1 hℓ; omega), Finset.prod_empty,
      show k.val = n - 1 by have := k.isLt; omega, projGenInvSign_mul_self, one_mul,
      Nat.sub_add_cancel hn, hn1, Real.sqrt_one]
  | succ d ih =>
    let k' : Fin n := ⟨k.val + 1, by omega⟩
    have hb := inv_cos_bounds hn hy (k := k') (Nat.succ_pos _)
    rw [show Finset.Ioi k = insert k' (Finset.Ioi k') by ext ℓ; simp only [Finset.mem_Ioi,
        Finset.mem_insert, Fin.lt_def, Fin.ext_iff, k']; omega, Finset.prod_insert (by simp),
      ih k' (by simp [k']; omega), projGenInvAngles_pos hn y (k := k') (Nat.succ_pos _)]
    simp only [k', Nat.add_sub_cancel] at hb ⊢
    rw [Real.cos_arccos hb.1.le hb.2.1, Real.sqrt_div
      (normPrefixSq_pos_of_mem hn hy (Nat.succ_pos k.val)).le]
    field_simp [(Real.sqrt_pos.2 (normPrefixSq_pos_of_mem hn hy (Nat.succ_pos (k.val + 1)))).ne']
    rw [sq, projGenInvSign_mul_self, mul_one]
private lemma s1Sign_invAngleZero {n : ℕ} (hn : 1 ≤ n)
    {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} (hy : y ∈ regularImage n) :
    s1Sign (projGenInvAngles n hn y ⟨0, hn⟩) = projGenInvSign hn y.1 (n - 1) := by
  obtain ⟨hp, hne, hu0⟩ := invP1_props hn hy; have hr := Real.sqrt_pos.2 hp
  let q0 := projGenInvSign hn y.1 0; let qn := projGenInvSign hn y.1 (n - 1)
  let r := √(normPrefixSq y.1 1); let P₁ := (q0 * qn) * r
  have hs (x : ℝ) (hx : x ≠ 0) (hq : q0 = if 0 < x then 1 else -1) :
      (if 0 < x / P₁ then (1 : ℝ) else -1) = qn := by
    have hxp : 0 < q0 * x / r := div_pos (by
      rw [hq]; split_ifs with h <;> [nlinarith; nlinarith [lt_of_le_of_ne (not_lt.1 h) hx]]) hr
    have hxP : x / P₁ = qn * (q0 * x / r) := (div_eq_iff hne).2 <| by
      change x = qn * (q0 * x / r) * (q0 * qn * r); field_simp [hr.ne']
      rw [sq, sq, projGenInvSign_mul_self, projGenInvSign_mul_self, mul_one, one_mul,
        div_self hr.ne']
    simp only [hxP, mul_pos_iff_of_pos_right hxp]
    rcases projGenInvSign_eq_one_or_neg_one hn y.1 (n - 1) with h | h <;> simp [qn, h]
  rw [projGenInvAngles_zero, (circleAngle_spec hu0).2.2.2]
  by_cases hy1 : y.1 1 = 0
  · simpa [hy1, div_eq_zero_iff, hne] using hs (y.1 0) ((mem_regularImage_iff.1 hy).resolve_right
      (not_not.2 hy1)) (by simp [q0, projGenInvSign, hy1])
  · simpa [hy1, div_eq_zero_iff, hne] using hs (y.1 1) hy1 (by simp [q0, projGenInvSign, hy1])
/-- For `y ∈ regularImage n`, `projGen n (projGenInv n hn y) = y`. -/
theorem projGen_projGenInv {n : ℕ} (hn : 1 ≤ n)
    {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} (hy : y ∈ regularImage n) :
    projGen n (projGenInv n hn y) = y := by
  have hmem := projGenInvAngles_mem_and_reg hn hy; obtain ⟨_, hne, hu0⟩ := invP1_props hn hy
  obtain ⟨_, hca0, hca1, _⟩ := circleAngle_spec hu0; let θ := projGenInvAngles n hn y
  let i0 : Fin n := ⟨0, hn⟩; let P₁ := (projGenInvSign hn y.1 0 *
    projGenInvSign hn y.1 (n - 1)) * √(normPrefixSq y.1 1)
  have hIoi0 : ∏ ℓ ∈ Finset.Ioi i0, Real.cos (θ ℓ) = P₁ := by
    simpa [P₁, i0] using prod_Ioi_projGenInv_cos hn hy i0
  ext1; rw [projGenInv_def, coe_projGen, rotAngleOf_rotProd hmem.1]; ext i
  refine Fin.cases (by rw [projAngles_zero, ← Finset.mul_prod_erase Finset.univ _
    (Finset.mem_univ i0), erase_zero_eq_Ioi hn, hIoi0, show Real.cos (θ i0) = y.1 0 / P₁ by
      simpa [θ, i0, projGenInvAngles_zero] using hca0, div_mul_cancel₀ _ hne]) (fun k ↦ ?_) i
  by_cases hk0 : k.val = 0
  · rw [show k = i0 from Fin.ext hk0, projAngles_succ_index, Iio_zero_eq_empty hn,
      Finset.prod_empty, mul_one, hIoi0, succ_zero_eq_one hn, show Real.sin (θ i0) = y.1 1 / P₁
        by simpa [θ, i0, projGenInvAngles_zero] using hca1, div_mul_cancel₀ _ hne]
  · have hkpos := Nat.pos_of_ne_zero hk0
    have hpk1 := normPrefixSq_pos_of_mem hn hy (Nat.succ_pos k.val)
    rw [projAngles_fundamental_succ_pos hn hmem.1 hkpos, prod_Ioi_projGenInv_cos hn hy k,
      s1Sign_invAngleZero hn hy, projGenInvAngles_pos hn y hkpos, Real.sin_arccos, mul_pow,
      mul_pow, sq, sq, projGenInvSign_mul_self, projGenInvSign_mul_self, one_mul, one_mul,
      Real.sq_sqrt (div_pos (normPrefixSq_pos_of_mem hn hy hkpos) hpk1).le, one_sub_div hpk1.ne',
      normPrefixSq_succ, add_sub_cancel_left, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]
    field_simp [(Real.sqrt_pos.2 hpk1).ne']; rw [sq, projGenInvSign_mul_self, one_mul, mul_comm]
    by_cases hzk : y.1 k.succ = 0; · simp [hzk]
    rcases lt_or_gt_of_ne hzk with h | h <;> simp [projGenInvSign_succ_fin hn y.1 hkpos,
      hzk, h, h.not_gt, abs_of_neg, abs_of_pos,
      (Real.sqrt_pos.2 (normPrefixSq_succ y.1 k ▸ hpk1)).ne']
private lemma projAngles_injOn_regular {m : ℕ} {α β : Fin (m + 1) → ℝ}
    (hα : α ∈ Multicomplex.fundamentalDomain (m + 1))
    (hβ : β ∈ Multicomplex.fundamentalDomain (m + 1))
    (hα_reg : ∀ k : Fin (m + 1), 0 < k.val → α k ≠ Real.pi / 2)
    (hβ_reg : ∀ k : Fin (m + 1), 0 < k.val → β k ≠ Real.pi / 2)
    (heq : projAngles (m + 1) α = projAngles (m + 1) β) : α = β := by
  induction m with
  | zero =>
    refine Multicomplex.rotProd_injOn 1 hα hβ (Multicomplex.ext_coord fun s ↦ ?_)
    have h0 : Real.cos (α 0) = Real.cos (β 0) := by simpa using congrArg (· (0 : Fin 2)) heq
    have h1 : Real.sin (α 0) = Real.sin (β 0) := by
      have h := congrArg (· ((0 : Fin 1).succ)) heq
      rw [projAngles_succ_index, projAngles_succ_index] at h
      simpa [show Finset.Iio (0 : Fin 1) = ∅ by decide,
        show Finset.Ioi (0 : Fin 1) = ∅ by decide] using h
    rcases (by revert s; decide : s = ∅ ∨ s = {0}) with rfl | rfl <;> [simp [
      Multicomplex.coord_rotProd, h0]; simp [Multicomplex.coord_rotProd, h1,
      show ({0} : Finset (Fin 1))ᶜ = ∅ by decide]]
  | succ m ih =>
    let d := m + 1; let α' := Fin.init α; let β' := Fin.init β
    let aL := α (Fin.last d); let bL := β (Fin.last d)
    have hsplit {γ : Fin (d + 1) → ℝ} (hγ : γ ∈ Multicomplex.fundamentalDomain (d + 1)) :
        Fin.init γ ∈ Multicomplex.fundamentalDomain d ∧ γ (Fin.last d) ∈ Set.Ico 0 Real.pi :=
      let h := (Multicomplex.mem_fundamentalDomain_iff (d + 1) _).1 hγ
      ⟨(Multicomplex.mem_fundamentalDomain_iff d _).2
        ⟨fun _ ↦ h.1 (Nat.succ_pos d), fun k hk ↦ h.2 k.castSucc hk⟩,
       h.2 (Fin.last d) (Nat.succ_pos m)⟩
    obtain ⟨hda, haL⟩ := hsplit hα; obtain ⟨hdb, hbL⟩ := hsplit hβ
    rw [← Fin.snoc_init_self α, ← Fin.snoc_init_self β] at heq
    have hlast := congrArg (· (Fin.last (d + 1))) heq
    rw [(projAngles_snoc d α' _).2, (projAngles_snoc d β' _).2,
      prod_s1Sign_eq_first (Nat.succ_pos m) hda (Finset.mem_univ _),
      prod_s1Sign_eq_first (Nat.succ_pos m) hdb (Finset.mem_univ _)] at hlast
    have hsq := congrArg (· ^ 2) hlast; simp only [mul_pow, s1Sign_sq, mul_one] at hsq
    have hvec : Real.cos aL • projAngles d α' = Real.cos bL • projAngles d β' := by
      ext i; have h := congrArg (· i.castSucc) heq
      rwa [(projAngles_snoc d α' _).1 i, (projAngles_snoc d β' _).1 i] at h
    have hih {γ : Fin d → ℝ} (hγ : γ ∈ Multicomplex.fundamentalDomain d)
        (hr : ∀ k : Fin d, 0 < k.val → γ k ≠ Real.pi / 2)
        (hv : Real.cos aL • projAngles d α' = Real.cos aL • projAngles d γ) : α' = γ :=
      ih hda hγ (fun k hk ↦ hα_reg k.castSucc hk) hr (smul_right_injective _
        (cos_ne_zero_of_mem_Ico haL (hα_reg (Fin.last d) (Nat.succ_pos m))) hv)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show Real.cos aL ^ 2 = Real.cos bL ^ 2 by
        linarith [Real.cos_sq_add_sin_sq aL, Real.cos_sq_add_sin_sq bL, hsq]) with hc | hc
    · rw [← Fin.snoc_init_self α, ← Fin.snoc_init_self β]
      exact congrArg₂ Fin.snoc (hih hdb (fun k hk ↦ hβ_reg k.castSucc hk) (hc ▸ hvec))
        (Real.injOn_cos ⟨haL.1, haL.2.le⟩ ⟨hbL.1, hbL.2.le⟩ hc)
    · exfalso; have ha0 : 0 < aL := lt_of_le_of_ne haL.1 fun h ↦ absurd (Real.injOn_cos
        ⟨hbL.1, hbL.2.le⟩ ⟨Real.pi_nonneg, le_rfl⟩ (by linarith [hc, h ▸ Real.cos_zero,
          Real.cos_pi] : Real.cos bL = Real.cos Real.pi)) hbL.2.ne
      have hsgn : s1Sign (α' ⟨0, Nat.succ_pos m⟩) = s1Sign (β' ⟨0, Nat.succ_pos m⟩) :=
        mul_left_cancel₀ (Real.sin_pos_of_pos_of_lt_pi ha0 haL.2).ne' ((by
          nlinarith [hsq, Real.sin_nonneg_of_mem_Icc ⟨haL.1, haL.2.le⟩,
            Real.sin_nonneg_of_mem_Icc ⟨hbL.1, hbL.2.le⟩] : Real.sin aL = Real.sin bL) ▸ hlast)
      obtain ⟨hβd, hβp, hβs, hβk⟩ := flipFirst_props (Nat.succ_pos m) hdb
      rw [show Real.cos bL = -Real.cos aL by linarith, neg_smul, ← smul_neg, ← hβp] at hvec
      have h0eq := congrFun (hih hβd (fun k hk ↦ (hβk k hk).symm ▸ hβ_reg k.castSucc hk) hvec)
        ⟨0, Nat.succ_pos m⟩
      rw [h0eq, hβs] at hsgn; exact s1Sign_ne_zero _ (by linarith)
/-- For `w ∉ singularLocus n`, `projGenInv n hn (projGen n w) = w`. -/
theorem projGenInv_projGen {n : ℕ} (hn : 1 ≤ n) {w : simpleRotGroup n}
    (hw : w ∉ singularLocus n) : projGenInv n hn (projGen n w) = w := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hy := projGen_mem_regularImage_of_not_mem_singularLocus hn hw
  have hmem := projGenInvAngles_mem_and_reg hn hy
  have h1 := congrArg Subtype.val (projGen_projGenInv hn hy)
  rw [projGenInv_def, coe_projGen, rotAngleOf_rotProd hmem.1, coe_projGen] at h1
  exact Subtype.ext (by rw [projGenInv_def]; dsimp only; rw [projAngles_injOn_regular hmem.1
    (rotAngleOf_mem w) hmem.2 (fun k hk h ↦ hw (mem_singularLocus_iff.2 ⟨k, hk, h⟩)) h1,
    rotProd_rotAngleOf])
/-- Exact regular image characterization: `projGen n '' (singularLocus n)ᶜ = regularImage n`. -/
theorem projGen_image_compl_singularLocus {n : ℕ} (hn : 1 ≤ n) :
    projGen n '' (singularLocus n)ᶜ = regularImage n := by
  ext y; exact ⟨fun ⟨_, hw, h⟩ ↦ h ▸ projGen_mem_regularImage_of_not_mem_singularLocus hn hw,
    fun hy ↦ ⟨projGenInv n hn y, projGenInv_not_mem_singularLocus hn hy, projGen_projGenInv hn hy⟩⟩
/-- For `2 ≤ n`, `e_n ∈ S^n` does not lie in `projGen n '' (singularLocus n)ᶜ`. -/
theorem not_mem_projGen_compl_singularLocus_last {n : ℕ} (hn : 2 ≤ n) :
    (⟨EuclideanSpace.single (Fin.last n) (1 : ℝ), by simp⟩ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∉
      projGen n '' (singularLocus n)ᶜ := by
  rw [projGen_image_compl_singularLocus (by omega : 1 ≤ n), mem_regularImage_iff]
  simp [EuclideanSpace.single, Fin.ext_iff, Nat.mod_eq_of_lt (by omega : 1 < n + 1)]
  constructor <;> omega
/-- `projGen n` restricts to a bijection from `(singularLocus n)ᶜ` onto `regularImage n`. -/
theorem projGen_bijOn_regularImage {n : ℕ} (hn : 1 ≤ n) :
    Set.BijOn (projGen n) (singularLocus n)ᶜ (regularImage n) :=
  ⟨fun _ hw ↦ projGen_mem_regularImage_of_not_mem_singularLocus hn hw,
    fun _ hw₁ _ hw₂ heq ↦ by rw [← projGenInv_projGen hn hw₁, heq, projGenInv_projGen hn hw₂],
    by rw [← projGen_image_compl_singularLocus hn]; exact Set.surjOn_image _ _⟩
/-- For `n = 1`, `projGen 1` is globally bijective onto `S^1`. -/
theorem bijective_projGen_one : Function.Bijective (projGen 1) :=
  Set.bijOn_univ.1 <| by simpa only [singularLocus_one_eq_empty, Set.compl_empty,
    regularImage_one_eq_univ] using projGen_bijOn_regularImage (n := 1) le_rfl
end RegularInverseAndBijection

/-! ### Section 4.4 (Erratum 3): Fiber Grouping in `B_n` -/

section SingularFiberGrouping
/-- Literal paper RHS for fiber grouping in `B_n` (`main.tex`, line 892). -/
noncomputable def projGroupingPaperRHS {n : ℕ} (m : Fin n) (θ : Fin n → ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  projGen n ⟨Multicomplex.rotProd n
    (fun k ↦ if k < m then 0 else if k = m then Real.pi / 2 else θ k),
    rotProd_mem_simpleRotGroup _⟩
/-- Definitional unfolding of `projGroupingPaperRHS`. -/
theorem projGroupingPaperRHS_def {n : ℕ} (m : Fin n) (θ : Fin n → ℝ) :
    projGroupingPaperRHS m θ = projGen n ⟨Multicomplex.rotProd n
      (fun k ↦ if k < m then 0 else if k = m then Real.pi / 2 else θ k),
      rotProd_mem_simpleRotGroup _⟩ := by rfl
/-- Product factorization of the angle tuple used in `projGroupingPaperRHS`. -/
theorem rotProd_groupingPaper_eq {n : ℕ} (m : Fin n) (θ : Fin n → ℝ) :
    Multicomplex.rotProd n (fun k ↦ if k < m then 0 else if k = m then Real.pi / 2 else θ k) =
      Multicomplex.expUnit n m (Real.pi / 2) *
        ∏ ℓ ∈ Finset.Ioi m, Multicomplex.expUnit n ℓ (θ ℓ) := by
  rw [Multicomplex.rotProd_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
  simp only [lt_irrefl, ↓reduceIte]; congr 1
  exact (Finset.prod_subset_one_on_sdiff (fun _ hk ↦ Finset.mem_erase.2
    ⟨(Finset.mem_Ioi.1 hk).ne', Finset.mem_univ _⟩) (fun k hk ↦ by
    rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_Ioi, not_lt] at hk
    simp [lt_of_le_of_ne hk.2 hk.1.1, Multicomplex.expUnit_zero]) fun _ hk ↦ by
    simp [not_lt.2 (Finset.mem_Ioi.1 hk).le, (Finset.mem_Ioi.1 hk).ne']).symm
/-- Equivalent product form `e^{i_m π/2} ∏_{ℓ > m} e^{i_ℓ θ_ℓ}` of `projGroupingPaperRHS`. -/
theorem projGroupingPaperRHS_eq_expUnit_mul {n : ℕ} (m : Fin n) (θ : Fin n → ℝ) :
    projGroupingPaperRHS m θ = projGen n ⟨Multicomplex.expUnit n m (Real.pi / 2) *
        ∏ ℓ ∈ Finset.Ioi m, Multicomplex.expUnit n ℓ (θ ℓ),
      (rotProd_groupingPaper_eq m θ) ▸ rotProd_mem_simpleRotGroup _⟩ := by
  rw [projGroupingPaperRHS_def]; exact congrArg _ (Subtype.ext (rotProd_groupingPaper_eq m θ))
/-- Counterexample to the paper's fiber-grouping identity (`main.tex`, line 892) at `n = 2`. -/
theorem projGroupingPaper_ne_witness :
    let θ : Fin 2 → ℝ := ![3 * Real.pi / 2, Real.pi / 2]
    θ ∈ Multicomplex.fundamentalDomain 2 ∧
      (projGen 2 ⟨Multicomplex.rotProd 2 θ, rotProd_mem_simpleRotGroup θ⟩ :
        EuclideanSpace ℝ (Fin 3)) = -EuclideanSpace.single 2 (1 : ℝ) ∧
      (projGroupingPaperRHS (1 : Fin 2) θ : EuclideanSpace ℝ (Fin 3)) =
        EuclideanSpace.single 2 (1 : ℝ) ∧
      projGen 2 ⟨Multicomplex.rotProd 2 θ, rotProd_mem_simpleRotGroup θ⟩ ≠
        projGroupingPaperRHS (1 : Fin 2) θ := by
  intro θ
  have hl := (projGen_two_pi_div_two (3 * Real.pi / 2)).2.2
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hr := (projGen_two_pi_div_two 0).2.1 ⟨le_rfl, Real.pi_pos⟩
  rw [show ![0, Real.pi / 2] = fun k : Fin 2 ↦ if k < 1 then 0 else if k = 1 then Real.pi / 2
    else θ k by ext k; fin_cases k <;> simp, ← projGroupingPaperRHS_def] at hr
  refine ⟨(Multicomplex.mem_fundamentalDomain_iff 2 θ).2 ⟨fun _ ↦ by
    simp [θ]; constructor <;> linarith [Real.pi_pos], fun k hk ↦ by
    fin_cases k <;> [simp at hk; simpa [θ] using pi_div_two_mem_Ico]⟩, hl, hr, fun h ↦ by
    have h2 := congrArg (·.1 2) h; rw [hl, hr] at h2; simp at h2; linarith⟩
private lemma singular_dom {n : ℕ} {θ : Fin n → ℝ} (hθ : θ ∈ Multicomplex.fundamentalDomain n)
    {m : Fin n} (hm : 0 < m.val) (p : Fin n → Prop) [DecidablePred p] :
    (fun k ↦ if p k then 0 else if k = m then Real.pi / 2 else θ k) ∈
      Multicomplex.fundamentalDomain n :=
  let h := (Multicomplex.mem_fundamentalDomain_iff n θ).1 hθ
  (Multicomplex.mem_fundamentalDomain_iff n _).2 ⟨fun h0 ↦ by
    split_ifs with hp heq <;> first | exact ⟨le_rfl, Real.two_pi_pos⟩ |
      exact absurd (congrArg Fin.val heq) hm.ne | exact h.1 h0,
    fun k hk ↦ by split_ifs; exacts [⟨le_rfl, Real.pi_pos⟩, pi_div_two_mem_Ico, h.2 k hk]⟩
private lemma projAngles_singular_eq {n : ℕ} (hn : 1 ≤ n) {m : Fin n} (hm : 0 < m.val)
    {θ θ' : Fin n → ℝ} (hθ : θ ∈ Multicomplex.fundamentalDomain n)
    (hθ' : θ' ∈ Multicomplex.fundamentalDomain n) (hθm : θ m = Real.pi / 2)
    (hθ'm : θ' m = Real.pi / 2) (hrest : ∀ ℓ, m < ℓ → θ' ℓ = θ ℓ) (c : ℝ)
    (hc : s1Sign (θ ⟨0, hn⟩) = c * s1Sign (θ' ⟨0, hn⟩)) : projAngles n θ = c • projAngles n θ' := by
  have hcz {γ : Fin n → ℝ} (hγ : γ m = Real.pi / 2) {s} (hms : m ∈ s) :
      ∏ ℓ ∈ s, Real.cos (γ ℓ) = 0 := Finset.prod_eq_zero hms (by rw [hγ, Real.cos_pi_div_two])
  ext i; refine Fin.cases (by simp [hcz hθm (Finset.mem_univ m),
    hcz hθ'm (Finset.mem_univ m)]) (fun k ↦ ?_) i
  rw [PiLp.smul_apply, smul_eq_mul]; rcases lt_or_ge k m with hkm | hmk
  · simp [hcz hθm (Finset.mem_Ioi.2 hkm), hcz hθ'm (Finset.mem_Ioi.2 hkm)]
  · rw [projAngles_fundamental_succ_pos hn hθ (lt_of_lt_of_le hm hmk),
      projAngles_fundamental_succ_pos hn hθ' (lt_of_lt_of_le hm hmk), hc, Finset.prod_congr rfl
        fun ℓ hℓ ↦ congrArg Real.cos (hrest ℓ (lt_of_le_of_lt hmk (Finset.mem_Ioi.1 hℓ))).symm]
    rcases eq_or_lt_of_le hmk with rfl | hgt <;> [rw [hθm, hθ'm]; rw [hrest k hgt]] <;> ring
/-- General discrepancy for Erratum 3 (`2 ≤ n`, `0 < m.val`, `θ m = π / 2`, `θ 0 ∈ [π, 2π)`). -/
theorem projGroupingPaper_neg_of_pi_le {n : ℕ} (hn : 2 ≤ n) {m : Fin n} (hm : 0 < m.val)
    {θ : Fin n → ℝ} (hθ : θ ∈ Multicomplex.fundamentalDomain n) (hθm : θ m = Real.pi / 2)
    (hθ0 : θ ⟨0, by omega⟩ ∈ Set.Ico Real.pi (2 * Real.pi)) :
    projGen n ⟨Multicomplex.rotProd n θ, rotProd_mem_simpleRotGroup θ⟩ =
      -(projGroupingPaperRHS m θ) := by
  ext1; rw [projGroupingPaperRHS_def, coe_neg_sphere, projGen_rotProd, projGen_rotProd]
  simpa using projAngles_singular_eq (by omega) hm hθ (singular_dom hθ hm (· < m)) hθm (by simp)
    (fun ℓ hℓ ↦ by simp [not_lt.2 hℓ.le, hℓ.ne']) (-1)
    (by simp [(Fin.lt_def.2 hm : (⟨0, by omega⟩ : Fin n) < m), s1Sign_eq_neg_one_of_mem_Ico hθ0])
/-- Sharp repair for Erratum 3: keeping `e^{i₁ θ₁}` and zeroing `θ k` for `0 < k < m`. -/
theorem projGen_singular_grouping_repaired {n : ℕ} {m : Fin n} (hm : 0 < m.val)
    {θ : Fin n → ℝ} (hθ : θ ∈ Multicomplex.fundamentalDomain n) (hθm : θ m = Real.pi / 2) :
    let θ' : Fin n → ℝ :=
      fun k ↦ if 0 < k.val ∧ k.val < m.val then 0 else if k = m then Real.pi / 2 else θ k
    projGen n ⟨Multicomplex.rotProd n θ, rotProd_mem_simpleRotGroup θ⟩ =
      projGen n ⟨Multicomplex.rotProd n θ', rotProd_mem_simpleRotGroup θ'⟩ := by
  intro θ'; ext1; rw [projGen_rotProd, projGen_rotProd, ← one_smul ℝ (projAngles n θ')]
  exact projAngles_singular_eq (by have := m.isLt; omega) hm hθ
    (singular_dom hθ hm fun k ↦ 0 < k.val ∧ k.val < m.val) hθm (by simp)
    (fun ℓ hℓ ↦ by simp [(by exact hℓ : m.val < ℓ.val).not_gt, hℓ.ne'])
    1 (by simp [(Fin.ne_of_val_ne hm.ne : (⟨0, by have := m.isLt; omega⟩ : Fin n) ≠ m)])
end SingularFiberGrouping

end Papers.arxiv_2212_02029
