module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorin G. Gal and Constantin P. Niculescu,
   "Korovkin type theorems for weakly nonlinear and monotone operators", arXiv:2206.14102 (v1),
   https://arxiv.org/abs/2206.14102. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2206_14102.SzaszMirakjanKantorovich

/-!
# Szász–Mirakjan–Kantorovich–Choquet Operators `S_{n, √ℒ}` on `[0, ∞)`

Formalization of the Choquet companion `S_{n, √ℒ}` to the Szász–Mirakjan–Kantorovich operators
from Section 6 of Sorin G. Gal and Constantin P. Niculescu, *Korovkin type theorems for weakly
nonlinear and monotone operators* (`arXiv:2206.14102v1`), including weak nonlinearity,
monotonicity, and unitality on `ℛ_{loc,2}([0, ∞))`, exact closed-form evaluations and quadratic
sandwich bounds on `{1, id, -id, id^2}`, and pointwise/a.e. convergence at continuity points of
`f ∈ ℛ_{loc,b}([0, ∞))` (Section 6 Remark, lines 1128–1145).

## Main declarations

- `szaszMirakjanKantorovichChoquet`: the operator `S_{n, √ℒ}`.
- `szaszMirakjanKantorovichChoquet_mem_quad`, `szaszMirakjanKantorovichChoquet_mem_bounded`,
  `szaszMirakjanKantorovichChoquet_props`: closure, weak nonlinearity, monotonicity, and
  unitality of `S_{n, √ℒ}` on `ℛ_{loc,2}([0, ∞))` and `ℛ_{loc,b}([0, ∞))`.
- `szaszMirakjanKantorovichChoquet_sqrtVolume_test_bounds`,
  `tendsto_szaszMirakjanKantorovichChoquet_test`: exact formulas on `{1, id, -id}`, quadratic
  sandwich on `id^2`, and pointwise convergence on `{1, ±id, id^2}`.
- `tendsto_szaszMirakjanKantorovichChoquet_of_continuousAt`,
  `tendsto_ae_szaszMirakjanKantorovichChoquet`: convergence of `S_{n, √ℒ}(f)(x) → f(x)` at
  every point `x ∈ [0, ∞)` of continuity of `f ∈ ℛ_{loc,b}([0, ∞))` (Section 6 Remark).

## Source correspondence

- `main.tex` (`arXiv:2206.14102v1`), Section 6 (lines 1128–1145):
  Szász–Mirakjan–Kantorovich–Choquet operators `S_{n, \sqrt{\mathcal{L}}}` and closing remark.
-/

@[expose] public section

open BanachLattice
open Filter MeasureTheory Set Topology
open scoped unitInterval ENNReal NNReal BoxIntegral

namespace Papers.arxiv_2206_14102

/-- The **Szász–Mirakjan–Kantorovich–Choquet operator** `S_{n, √ℒ}`. -/
noncomputable def szaszMirakjanKantorovichChoquet (n : ℕ) (f : Set.Ici (0 : ℝ) → ℝ)
    (x : Set.Ici (0 : ℝ)) : ℝ :=
  ∑' k : ℕ, szaszWeight n k x *
    (choquetSetIntegral (sqrtMeasureCapacity volume) (szaszSubIcc n k)
      (extendIci f) / sqrtMeasureCapacity volume (szaszSubIcc n k))

/-- Definitional unfolding of `szaszMirakjanKantorovichChoquet`. -/
theorem szaszMirakjanKantorovichChoquet_def (n : ℕ) (f : Set.Ici (0 : ℝ) → ℝ)
    (x : Set.Ici (0 : ℝ)) :
    szaszMirakjanKantorovichChoquet n f x =
      ∑' k : ℕ, szaszWeight n k x *
        (choquetSetIntegral (sqrtMeasureCapacity volume) (szaszSubIcc n k)
          (extendIci f) / sqrtMeasureCapacity volume (szaszSubIcc n k)) := rfl

private lemma szasz_choquet_ops {n : ℕ} (hn : 0 < n) :
    (∀ f : riemannLocQuadSublattice, (fun x : Set.Ici (0 : ℝ) ↦
        1 * szaszMirakjanKantorovichChoquet n f.1 x) ∈ riemannLocQuadSublattice) ∧
      (∀ (f : Set.Ici (0 : ℝ) → ℝ), f ∈ riemannLocBoundedSublattice →
        (fun x : Set.Ici (0 : ℝ) ↦
          1 * szaszMirakjanKantorovichChoquet n f x) ∈ riemannLocBoundedSublattice) ∧
      IsWeaklyNonlinear oneLocQuad (fun (f : riemannLocQuadSublattice) (x : Set.Ici (0 : ℝ)) ↦
        1 * szaszMirakjanKantorovichChoquet n f.1 x) ∧
      Monotone (fun (f : riemannLocQuadSublattice) (x : Set.Ici (0 : ℝ)) ↦
        1 * szaszMirakjanKantorovichChoquet n f.1 x) ∧
      (∀ f : riemannLocQuadSublattice, ∀ x : Set.Ici (0 : ℝ), Summable fun k : ℕ ↦
        szaszWeight n k x * (choquetSetIntegral (sqrtMeasureCapacity volume) (szaszSubIcc n k)
          (extendIci f.1) / sqrtMeasureCapacity volume (szaszSubIcc n k))) := by
  have hs_pos := sqrtVolume_szaszSubIcc_pos hn
  refine szaszSeries_ops hn 1 zero_le_one oneLocQuad
    (fun k f ↦ choquetSetIntegral (sqrtMeasureCapacity volume)
      (szaszSubIcc n k) (extendIci f.1) / sqrtMeasureCapacity volume (szaszSubIcc n k))
    (fun f ↦ by
      obtain ⟨⟨C, hC⟩, _⟩ := f.2; let C' := max C 0; have hC' : 0 ≤ C' := le_max_right _ _
      have hfC' : ∀ t : Set.Ici (0 : ℝ), |f.1 t| ≤ C' * (1 + (t : ℝ) ^ 2) := fun t ↦
        (hC t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      refine ⟨C', hC', fun k ↦ ?_⟩
      let B := C' * (1 + (((k : ℝ) + 1) / (n : ℝ)) ^ 2)
      have hB : ∀ t ∈ szaszSubIcc n k, |extendIci f.1 t| ≤ B :=
        szasz_quad_growth_bound (n := n) C' hC' hfC' k
      have hs := szaszSubIcc_sandwich n k ⟨B, hB⟩
        (fun t ht ↦ (abs_le.mp (hB t ht)).1) (fun t ht ↦ (abs_le.mp (hB t ht)).2)
      rw [abs_le]
      exact ⟨(le_div_iff₀ (hs_pos k)).mpr (by linarith [hs.1]), (div_le_iff₀ (hs_pos k)).mpr hs.2⟩)
    (fun {f} hf ↦ by
      obtain ⟨⟨M, hM⟩, _⟩ := hf; let M' := max M 0; have hM' : 0 ≤ M' := le_max_right _ _
      refine ⟨M', hM', fun k ↦ ?_⟩
      have hB : ∀ t ∈ szaszSubIcc n k, |extendIci f t| ≤ M' := fun t ht ↦ by
        have ht0 := szaszSubIcc_nonneg ht
        rw [extendIci_of_nonneg ht0]; exact (hM ⟨t, ht0⟩).trans (le_max_left _ _)
      have hs := szaszSubIcc_sandwich n k ⟨M', hB⟩
        (fun t ht ↦ (abs_le.mp (hB t ht)).1) (fun t ht ↦ (abs_le.mp (hB t ht)).2)
      rw [abs_le]
      exact ⟨(le_div_iff₀ (hs_pos k)).mpr (by linarith [hs.1]), (div_le_iff₀ (hs_pos k)).mpr hs.2⟩)
    (fun f g k ↦ by
      obtain ⟨⟨Cf, hCf⟩, _⟩ := f.2; obtain ⟨⟨Cg, hCg⟩, _⟩ := g.2
      rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (hs_pos k).le
      rw [show extendIci (f + g).1 = extendIci f.1 + extendIci g.1 from rfl]
      exact choquetSetIntegral_sqrtVolume_add_le_of_ae_continuousWithinAt measurableSet_Icc
        (volume_szaszSubIcc_ne_top n k)
        (szasz_quad_growth_bound (n := n) (max Cf 0) (le_max_right _ _) (fun t ↦
          (hCf t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) k)
        (szasz_quad_growth_bound (n := n) (max Cg 0) (le_max_right _ _) (fun t ↦
          (hCg t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) k)
        (riemannLocQuad_subinterval_props f.2 hn k).2
        (riemannLocQuad_subinterval_props g.2 hn k).2)
    (fun a ha f k ↦ by
      obtain ⟨⟨C, hC⟩, _⟩ := f.2
      rw [show extendIci (a • f).1 = fun t ↦ a * extendIci f.1 t from rfl,
        choquetSetIntegral_sqrtVolume_smul_of_nonneg_on (volume_szaszSubIcc_ne_top n k)
          ⟨_, szasz_quad_growth_bound (n := n) (max C 0) (le_max_right _ _) (fun t ↦
            (hC t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) k⟩ ha,
        mul_div_assoc])
    (fun f α _ k ↦ by
      obtain ⟨⟨Cf, hCf⟩, _⟩ := f.2
      have hfu := szasz_quad_growth_bound (n := n) (max Cf 0) (le_max_right _ _) (fun t ↦
        (hCf t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) k
      rw [show extendIci (f + α • oneLocQuad).1 = fun t ↦ extendIci f.1 t + α from
          funext fun t ↦ by simp [oneLocQuad_coe, extendIci_def],
        show extendIci oneLocQuad.1 = fun _ ↦ (1 : ℝ) from rfl,
        choquetSetIntegral_sqrtVolume_add_const_on (volume_szaszSubIcc_ne_top n k) ⟨_, hfu⟩ α,
        szaszSubIcc_const_sqrt n k 1, one_mul]
      field_simp [(hs_pos k).ne'])
    (fun f g hfg k ↦ by
      obtain ⟨⟨Cf, hCf⟩, _⟩ := f.2; obtain ⟨⟨Cg, hCg⟩, _⟩ := g.2
      refine div_le_div_of_nonneg_right (choquetSetIntegral_sqrtVolume_mono_on
        (volume_szaszSubIcc_ne_top n k)
        ⟨_, szasz_quad_growth_bound (n := n) (max Cf 0) (le_max_right _ _) (fun t ↦
          (hCf t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) k⟩
        ⟨_, szasz_quad_growth_bound (n := n) (max Cg 0) (le_max_right _ _) (fun t ↦
          (hCg t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) k⟩
        fun t ht ↦ by
          have ht0 := szaszSubIcc_nonneg ht
          rw [extendIci_of_nonneg ht0, extendIci_of_nonneg ht0]; exact hfg ⟨t, ht0⟩) (hs_pos k).le)

/-- Closure of `szaszMirakjanKantorovichChoquet n` on `riemannLocQuadSublattice`. -/
theorem szaszMirakjanKantorovichChoquet_mem_quad {n : ℕ} (hn : 0 < n) {f : Set.Ici (0 : ℝ) → ℝ}
    (hf : f ∈ riemannLocQuadSublattice) :
    szaszMirakjanKantorovichChoquet n f ∈ riemannLocQuadSublattice := by
  have h := (szasz_choquet_ops hn).1 ⟨f, hf⟩
  simpa only [one_mul] using h

/-- Closure of `szaszMirakjanKantorovichChoquet n` on `riemannLocBoundedSublattice`. -/
theorem szaszMirakjanKantorovichChoquet_mem_bounded {n : ℕ} (hn : 0 < n) {f : Set.Ici (0 : ℝ) → ℝ}
    (hf : f ∈ riemannLocBoundedSublattice) :
    szaszMirakjanKantorovichChoquet n f ∈ riemannLocBoundedSublattice := by
  have h := (szasz_choquet_ops hn).2.1 f hf
  simpa only [one_mul] using h

/-- Weak nonlinearity, monotonicity, and unitality of `szaszMirakjanKantorovichChoquet n`
(`S_{n, √ℒ}`) on `riemannLocQuadSublattice` (`ℛ_{loc,2}([0, ∞))`). -/
theorem szaszMirakjanKantorovichChoquet_props {n : ℕ} (hn : 0 < n) :
    IsWeaklyNonlinear
        (⟨1, continuous_mem_riemannLocQuad continuous_const ⟨1, fun t ↦ by
          change |(1 : ℝ)| ≤ 1 * (1 + (t : ℝ) ^ 2); rw [abs_one, one_mul]
          linarith [sq_nonneg (t : ℝ)]⟩⟩ : riemannLocQuadSublattice)
        (fun f : riemannLocQuadSublattice ↦
          (⟨szaszMirakjanKantorovichChoquet n f,
            szaszMirakjanKantorovichChoquet_mem_quad hn f.2⟩ : riemannLocQuadSublattice)) ∧
      Monotone (fun f : riemannLocQuadSublattice ↦
        (⟨szaszMirakjanKantorovichChoquet n f,
          szaszMirakjanKantorovichChoquet_mem_quad hn f.2⟩ : riemannLocQuadSublattice)) ∧
      szaszMirakjanKantorovichChoquet n 1 = 1 := by
  have hops := szasz_choquet_ops hn
  have h1 : szaszMirakjanKantorovichChoquet n 1 = 1 := by
    ext x; rw [szaszMirakjanKantorovichChoquet_def, Pi.one_apply]
    simp_rw [show (fun t ↦ extendIci (1 : Set.Ici (0 : ℝ) → ℝ) t) = fun _ ↦ (1 : ℝ) from rfl,
      szaszSubIcc_const_sqrt n _ 1, one_mul,
      div_self (sqrtVolume_szaszSubIcc_pos hn _).ne', mul_one, (szaszWeight_moments n x).1.2]
  refine ⟨⟨⟨fun f g x ↦ ?_, fun c hc f ↦ Subtype.ext (funext fun x ↦ ?_)⟩,
      fun f α hα ↦ Subtype.ext (funext fun x ↦ ?_)⟩, fun f g hfg x ↦ ?_, h1⟩
  · change szaszMirakjanKantorovichChoquet n (f + g).1 x ≤
      szaszMirakjanKantorovichChoquet n f.1 x + szaszMirakjanKantorovichChoquet n g.1 x
    have hfg := hops.2.2.1.1.1 f g x
    simpa only [one_mul, Pi.add_apply] using hfg
  · change szaszMirakjanKantorovichChoquet n (c • f).1 x =
      c * szaszMirakjanKantorovichChoquet n f.1 x
    have hcf := congrFun (hops.2.2.1.1.2 c hc f) x
    simpa only [one_mul, Pi.smul_apply, smul_eq_mul] using hcf
  · change szaszMirakjanKantorovichChoquet n (f + α • oneLocQuad).1 x =
      szaszMirakjanKantorovichChoquet n f.1 x + α * szaszMirakjanKantorovichChoquet n oneLocQuad.1 x
    have hfa := congrFun (hops.2.2.1.2 f α hα) x
    simpa only [one_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hfa
  · have hm := hops.2.2.2.1 hfg x
    simpa only [one_mul] using hm

/-- Exact evaluations and quadratic sandwich bounds for `szaszMirakjanKantorovichChoquet n` on
`{1, id, -id, id^2}` for `n ≥ 1`. -/
theorem szaszMirakjanKantorovichChoquet_sqrtVolume_test_bounds {n : ℕ} (hn : 0 < n)
    (x : Set.Ici (0 : ℝ)) :
    szaszMirakjanKantorovichChoquet n 1 x = 1 ∧
      szaszMirakjanKantorovichChoquet n (fun t ↦ (t : ℝ)) x = (x : ℝ) + 2 / (3 * (n : ℝ)) ∧
      szaszMirakjanKantorovichChoquet n (fun t ↦ -(t : ℝ)) x = -(x : ℝ) - 1 / (3 * (n : ℝ)) ∧
      (x : ℝ) ^ 2 + (x : ℝ) / (n : ℝ) ≤
        szaszMirakjanKantorovichChoquet n (fun t ↦ (t : ℝ) ^ 2) x ∧
      szaszMirakjanKantorovichChoquet n (fun t ↦ (t : ℝ) ^ 2) x ≤
        (x : ℝ) ^ 2 + 3 * (x : ℝ) / (n : ℝ) + 1 / (n : ℝ) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hs : 0 < Real.sqrt (1 / (n : ℝ)) := by positivity
  have h1 : szaszMirakjanKantorovichChoquet n 1 x = 1 :=
    congrFun (szaszMirakjanKantorovichChoquet_props hn).2.2 x
  have hid : szaszMirakjanKantorovichChoquet n (fun t ↦ (t : ℝ)) x =
      (x : ℝ) + 2 / (3 * (n : ℝ)) := by
    rw [szaszMirakjanKantorovichChoquet_def]
    have hterm : ∀ k : ℕ, szaszWeight n k x *
        (choquetSetIntegral (sqrtMeasureCapacity volume) (szaszSubIcc n k)
          (extendIci (fun t : Set.Ici (0 : ℝ) ↦ (t : ℝ))) /
          sqrtMeasureCapacity volume (szaszSubIcc n k)) =
        szaszWeight n k x * (0 * (k : ℝ) ^ 2 + (1 / (n : ℝ)) * (k : ℝ) + 2 / (3 * (n : ℝ))) :=
      fun k ↦ by
        rw [choquetSetIntegral_congr (g := id) (fun _ ht ↦
            extendIci_of_nonneg (szaszSubIcc_nonneg ht)),
          szaszSubIcc_def, choquetSetIntegral_sqrtVolume_id (szaszSubIcc_le n k),
          szaszSubIcc_sub hn, ← szaszSubIcc_def, sqrtVolume_szaszSubIcc_eq hn, add_div,
          mul_div_cancel_right₀ _ hs.ne',
          mul_div_assoc, rpow_three_halves_div_sqrt (by positivity)]
        congr 1; ring
    simp_rw [hterm, tsum_quad_mul_szaszWeight]; field_simp [hn0]; ring
  have hneg : szaszMirakjanKantorovichChoquet n (fun t ↦ -(t : ℝ)) x =
      -(x : ℝ) - 1 / (3 * (n : ℝ)) := by
    rw [szaszMirakjanKantorovichChoquet_def]
    have hterm : ∀ k : ℕ, szaszWeight n k x *
        (choquetSetIntegral (sqrtMeasureCapacity volume) (szaszSubIcc n k)
          (extendIci (fun t : Set.Ici (0 : ℝ) ↦ -(t : ℝ))) /
          sqrtMeasureCapacity volume (szaszSubIcc n k)) =
        szaszWeight n k x *
          (0 * (k : ℝ) ^ 2 + (-(1 / (n : ℝ))) * (k : ℝ) + (-(1 / (3 * (n : ℝ))))) := fun k ↦ by
      rw [choquetSetIntegral_congr (g := fun t ↦ -t) (fun _ ht ↦
          extendIci_of_nonneg (szaszSubIcc_nonneg ht)),
        szaszSubIcc_def, choquetSetIntegral_sqrtVolume_neg_id (szaszSubIcc_le n k),
        szaszSubIcc_sub hn, ← szaszSubIcc_def, sqrtVolume_szaszSubIcc_eq hn, add_div,
        mul_div_cancel_right₀ _ hs.ne',
        mul_div_assoc, rpow_three_halves_div_sqrt (by positivity)]
      congr 1; ring
    simp_rw [hterm, tsum_quad_mul_szaszWeight]; field_simp [hn0]; ring
  have hsq_mem : (fun t : Set.Ici (0 : ℝ) ↦ (t : ℝ) ^ 2) ∈ riemannLocQuadSublattice :=
    continuous_mem_riemannLocQuad (continuous_subtype_val.pow 2) ⟨1, fun t ↦ by
      rw [abs_of_nonneg (sq_nonneg _), one_mul]; linarith⟩
  have hsumm_sq := (szasz_choquet_ops hn).2.2.2.2 ⟨_, hsq_mem⟩ x
  have hbd : ∀ k : ℕ, ((k : ℝ) / (n : ℝ)) ^ 2 ≤
      choquetSetIntegral (sqrtMeasureCapacity volume) (szaszSubIcc n k)
        (extendIci (fun t : Set.Ici (0 : ℝ) ↦ (t : ℝ) ^ 2)) /
        sqrtMeasureCapacity volume (szaszSubIcc n k) ∧
      choquetSetIntegral (sqrtMeasureCapacity volume) (szaszSubIcc n k)
        (extendIci (fun t : Set.Ici (0 : ℝ) ↦ (t : ℝ) ^ 2)) /
        sqrtMeasureCapacity volume (szaszSubIcc n k) ≤ (((k : ℝ) + 1) / (n : ℝ)) ^ 2 := fun k ↦ by
    have hsq := choquetSetIntegral_sqrtVolume_sq_bounds
      (a := (k : ℝ) / (n : ℝ)) (b := ((k : ℝ) + 1) / (n : ℝ)) (by positivity) (szaszSubIcc_le n k)
    rw [szaszSubIcc_sub hn] at hsq
    rw [choquetSetIntegral_congr (f := extendIci (fun t : Set.Ici (0 : ℝ) ↦ (t : ℝ) ^ 2))
        (g := (· ^ 2)) (fun _ ht ↦ extendIci_of_nonneg (szaszSubIcc_nonneg ht)),
      sqrtVolume_szaszSubIcc_eq hn, szaszSubIcc_def]
    exact ⟨(le_div_iff₀ hs).mpr hsq.1, (div_le_iff₀ hs).mpr hsq.2⟩
  obtain ⟨⟨hs0, _⟩, ⟨hs1, _⟩, ⟨hs2, _⟩⟩ := szaszWeight_moments n x
  have hsumm_lo : Summable (fun k : ℕ ↦ szaszWeight n k x * ((k : ℝ) / (n : ℝ)) ^ 2) := by
    simp_rw [show ∀ k : ℕ, szaszWeight n k x * ((k : ℝ) / (n : ℝ)) ^ 2 =
      (1 / (n : ℝ) ^ 2) * ((k : ℝ) ^ 2 * szaszWeight n k x) from fun _ ↦ by ring]
    exact hs2.mul_left _
  have hsumm_hi : Summable (fun k : ℕ ↦ szaszWeight n k x * (((k : ℝ) + 1) / (n : ℝ)) ^ 2) := by
    simp_rw [show ∀ k : ℕ, szaszWeight n k x * (((k : ℝ) + 1) / (n : ℝ)) ^ 2 =
      (1 / (n : ℝ) ^ 2) * ((k : ℝ) ^ 2 * szaszWeight n k x) +
        (2 / (n : ℝ) ^ 2) * ((k : ℝ) * szaszWeight n k x) +
        (1 / (n : ℝ) ^ 2) * szaszWeight n k x from fun _ ↦ by ring]
    exact ((hs2.mul_left _).add (hs1.mul_left _)).add (hs0.mul_left _)
  have hlo : (x : ℝ) ^ 2 + (x : ℝ) / (n : ℝ) ≤
      szaszMirakjanKantorovichChoquet n (fun t ↦ (t : ℝ) ^ 2) x := by
    have hle := hsumm_lo.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left (hbd k).1
      (szaszWeight_nonneg x.2)) hsumm_sq
    rw [show (fun k : ℕ ↦ szaszWeight n k x * ((k : ℝ) / (n : ℝ)) ^ 2) =
        fun k : ℕ ↦ szaszWeight n k x * ((1 / (n : ℝ) ^ 2) * (k : ℝ) ^ 2 + 0 * (k : ℝ) + 0) from
        funext fun _ ↦ by ring,
      tsum_quad_mul_szaszWeight] at hle
    rw [szaszMirakjanKantorovichChoquet_def]; refine le_trans ?_ hle; field_simp [hn0]; ring_nf; rfl
  have hhi : szaszMirakjanKantorovichChoquet n (fun t ↦ (t : ℝ) ^ 2) x ≤
      (x : ℝ) ^ 2 + 3 * (x : ℝ) / (n : ℝ) + 1 / (n : ℝ) ^ 2 := by
    have hle := hsumm_sq.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left (hbd k).2
      (szaszWeight_nonneg x.2)) hsumm_hi
    rw [show (fun k : ℕ ↦ szaszWeight n k x * (((k : ℝ) + 1) / (n : ℝ)) ^ 2) =
        fun k : ℕ ↦ szaszWeight n k x *
          ((1 / (n : ℝ) ^ 2) * (k : ℝ) ^ 2 + (2 / (n : ℝ) ^ 2) * (k : ℝ) + 1 / (n : ℝ) ^ 2) from
        funext fun _ ↦ by ring,
      tsum_quad_mul_szaszWeight] at hle
    rw [szaszMirakjanKantorovichChoquet_def]; refine hle.trans ?_; field_simp [hn0]; ring_nf; rfl
  exact ⟨h1, hid, hneg, hlo, hhi⟩

/-- Pointwise convergence of `szaszMirakjanKantorovichChoquet n` (`S_{n, √ℒ}`) on
`{1, id, -id, id^2}`. -/
theorem tendsto_szaszMirakjanKantorovichChoquet_test (x : Set.Ici (0 : ℝ)) :
    Tendsto (fun n ↦ szaszMirakjanKantorovichChoquet n 1 x) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ szaszMirakjanKantorovichChoquet n (fun t ↦ (t : ℝ)) x) atTop (𝓝 (x : ℝ)) ∧
      Tendsto (fun n ↦ szaszMirakjanKantorovichChoquet n (fun t ↦ -(t : ℝ)) x) atTop
        (𝓝 (-(x : ℝ))) ∧
      Tendsto (fun n ↦ szaszMirakjanKantorovichChoquet n (fun t ↦ (t : ℝ) ^ 2) x) atTop
        (𝓝 ((x : ℝ) ^ 2)) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hx1 : Tendsto (fun n : ℕ ↦ (x : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa using (hinv.const_mul (x : ℝ)).congr fun _ ↦ (div_eq_mul_inv _ _).symm
  have h3x : Tendsto (fun n : ℕ ↦ 3 * (x : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa using (hinv.const_mul (3 * (x : ℝ))).congr fun _ ↦ (div_eq_mul_inv _ _).symm
  have h23 : Tendsto (fun n : ℕ ↦ 2 / (3 * (n : ℝ))) atTop (𝓝 0) := by
    simpa using (hinv.const_mul (2 / 3 : ℝ)).congr fun _ ↦ by field_simp
  have h13 : Tendsto (fun n : ℕ ↦ 1 / (3 * (n : ℝ))) atTop (𝓝 0) := by
    simpa using (hinv.const_mul (3 : ℝ)⁻¹).congr fun _ ↦ by field_simp
  have h1n2 : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    simpa using (hinv.pow 2).congr fun _ ↦ by field_simp
  have hid_lim : Tendsto (fun n : ℕ ↦ (x : ℝ) + 2 / (3 * (n : ℝ))) atTop (𝓝 (x : ℝ)) := by
    simpa using tendsto_const_nhds.add h23
  have hneg_lim : Tendsto (fun n : ℕ ↦ -(x : ℝ) - 1 / (3 * (n : ℝ))) atTop (𝓝 (-(x : ℝ))) := by
    simpa using tendsto_const_nhds.sub h13
  exact ⟨tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦
      (szaszMirakjanKantorovichChoquet_sqrtVolume_test_bounds hn x).1.symm⟩),
    hid_lim.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦
      (szaszMirakjanKantorovichChoquet_sqrtVolume_test_bounds hn x).2.1.symm⟩),
    hneg_lim.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦
      (szaszMirakjanKantorovichChoquet_sqrtVolume_test_bounds hn x).2.2.1.symm⟩),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.add hx1)
      (by simpa using (tendsto_const_nhds.add h3x).add h1n2)
      (eventually_atTop.mpr ⟨1, fun n hn ↦
        (szaszMirakjanKantorovichChoquet_sqrtVolume_test_bounds hn x).2.2.2.1⟩)
      (eventually_atTop.mpr ⟨1, fun n hn ↦
        (szaszMirakjanKantorovichChoquet_sqrtVolume_test_bounds hn x).2.2.2.2⟩)⟩

/-- **Section 6 Remark (lines 1128–1145)**: for every `f ∈ ℛ_{loc,b}([0, ∞))`,
`S_{n, √ℒ}(f)(x) → f(x)` at each point `x ∈ [0, ∞)` of continuity of `f`. -/
theorem tendsto_szaszMirakjanKantorovichChoquet_of_continuousAt
    {f : Set.Ici (0 : ℝ) → ℝ} (hf : f ∈ riemannLocBoundedSublattice)
    {x : Set.Ici (0 : ℝ)} (hcont : ContinuousAt f x) :
    Tendsto (fun n ↦ szaszMirakjanKantorovichChoquet n f x) atTop (𝓝 (f x)) := by
  have hprops := @szaszMirakjanKantorovichChoquet_props
  have htest := tendsto_szaszMirakjanKantorovichChoquet_test
  exact tendsto_ici_of_isWeaklyNonlinear_of_monotone_of_continuousAt
    (T := szaszMirakjanKantorovichChoquet)
    (fun hn ↦ szaszMirakjanKantorovichChoquet_mem_quad hn)
    (fun hn ↦ (hprops hn).1)
    (fun hn ↦ (hprops hn).2.1)
    (fun y ↦ (htest y).1)
    (fun y ↦ (htest y).2.2.1)
    (fun y ↦ (htest y).2.2.2)
    hf hcont

/-- Almost-everywhere convergence of `S_{n, √ℒ}(f)` on `[0, ∞)` for `f ∈ ℛ_{loc,b}([0, ∞))`
(Section 6 Remark, lines 1128–1145). -/
theorem tendsto_ae_szaszMirakjanKantorovichChoquet
    {f : Set.Ici (0 : ℝ) → ℝ} (hf : f ∈ riemannLocBoundedSublattice) :
    ∀ᵐ x ∂(volume.comap (Subtype.val : Set.Ici (0 : ℝ) → ℝ)),
      Tendsto (fun n ↦ szaszMirakjanKantorovichChoquet n f x) atTop (𝓝 (f x)) := by
  filter_upwards [ae_continuousAt_of_isLocallyRiemannIci hf.2] with x hx
  exact tendsto_szaszMirakjanKantorovichChoquet_of_continuousAt hf hx

end arxiv_2206_14102

end Papers
