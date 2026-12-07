module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Man Shun Ma, Yuan Shyong Ooi, Juncheol
   Pyo, "Rigidity results for mean curvature flow graphical translators moving in non-graphical
   direction", arXiv:2210.03707v1, https://arxiv.org/abs/2210.03707v1, DOI:
   https://doi.org/10.1090/proc/16546. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.TranslatingSoliton.VerticalClassification

import Papers.arxiv_2210_03707.Preliminaries

/-!
# Section 6: Higher-Dimensional Counterexamples (`n ≥ 3` and `n = 9`, `arXiv:2210.03707v1`)

Complete formalization of Section 6 (`main.tex:360-382`) and the
higher-dimensional Bombieri–De Giorgi–Giusti minimal horizontal translator example from Section 1
(`main.tex:82`), all inside `namespace Papers.arxiv_2210_03707`:

1. **Section 1 BDGG horizontal translator (`n = 9`, standard Lean axioms)**:
   - `section_1_bdgg_horizontal_translator_fin_nine`: non-affine entire minimal horizontal
     graphical translator in `ℝ¹⁰` (`main.tex:82`).
2. **Section 6 rotated bowl cylinder `M = R(𝓑 × ℝ^{n-2})` (`n ≥ 3`)**:
   - `section6Rotation`: explicit `SO(n + 1)` linear isometry rotating the `(z_{n-2}, w)` plane by
     `π / 4` (`main.tex:365-367`).
   - `rotatedBowlVelocity`, `rotatedBowlTranslatorFun`: velocity `T = (-e_n + e_{n+1}) / √2` and
     height function `u_M(q) = q_{n-1} + √2 b(q₀, q₁)` (`main.tex:370-373`).
   - `section_6_rotated_bowl_counterexample`: for every `n ≥ 3`, `M = R(𝓑 × ℝ^{n-2})` is a
     non-affine, convex, strictly mean-convex (`H > 0`), entire graphical translating hypersurface
     in `ℝ^{n+1}` moving in the non-vertical direction `T = R e_{n+1}` with Colding–Minicozzi
     entropy `λ(M) = √(2π/e) < 2`, demonstrating that Theorems 1.1 and 1.2 fail for all `n ≥ 3`
     (`main.tex:369-374`).
3. **Section 6 rescaled horizontal bowl cylinder `M̄ = √2 M` (`n ≥ 3`)**:
   - `horizontalNegVelocity`, `rescaledHorizontalBowlTranslatorFun`: horizontal unit velocity
     `-e_n` (`⊥ e_{n+1}`) and height function `ū(p) = p_{n-1} + 2 b(p₀ / √2, p₁ / √2)`
     (`main.tex:375-381`).
   - `section_6_rescaled_horizontal_bowl_counterexample`: for every `n ≥ 3`, `M̄ = √2 M` is a
     non-affine, convex, strictly mean-convex, entire graphical translating hypersurface in
     `ℝ^{n+1}` with entropy `λ(M̄) = √(2π/e) < 2` moving in the purely horizontal direction `-e_n`
     (`⊥ e_{n+1}`), demonstrating that the growth hypothesis in Theorem 1.3 cannot be omitted for
     `n ≥ 3` (`main.tex:380-381`).

## Source correspondence
- `main.tex` (`arXiv:2210.03707v1`):
  - Section 1 BDGG horizontal example (`main.tex:82`):
    `section_1_bdgg_horizontal_translator_fin_nine`.
  - Section 6 Eq. (6.1)–(6.2) & rotated bowl cylinder `M` (`main.tex:361-374`):
    `section6Rotation`, `rotatedBowlVelocity`, `rotatedBowlTranslatorFun`,
    `section_6_rotated_bowl_counterexample`.
  - Section 6 rescaled horizontal translator `M̄ = √2 M` (`main.tex:375-381`):
    `horizontalNegVelocity`, `rescaledHorizontalBowlTranslatorFun`,
    `section_6_rescaled_horizontal_bowl_counterexample`.

## Formalization Notes
None.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric Set TauCeti TopologicalSpace Topology
  TranslatingSoliton
open scoped ContDiff ENNReal Gradient RealInnerProductSpace

namespace Papers.arxiv_2210_03707

/-! ### Part 1: Section 1 Bombieri–De Giorgi–Giusti horizontal translator in `ℝ¹⁰` -/

section BDGGExample

/-- Section 1 higher-dimensional static horizontal translator (`main.tex:82`, under standard Lean
axioms): taking the Cartesian product of the Bombieri–De Giorgi–Giusti non-planar entire minimal
graph `Σ⁸ ⊆ ℝ⁹` with `ℝ` yields a smooth, non-affine entire graphical translating hypersurface in
`ℝ¹⁰` with horizontal velocity `± e₉` and identically vanishing mean curvature. -/
theorem section_1_bdgg_horizontal_translator_fin_nine :
    ∃ u : EuclideanSpace ℝ (Fin 9) → ℝ,
      IsEntireGraphicalTranslator (-EuclideanSpace.single (8 : Fin 10) (1 : ℝ)) u ∧
      IsEntireGraphicalTranslator (EuclideanSpace.single (8 : Fin 10) (1 : ℝ)) u ∧
      ⟪EuclideanSpace.single (8 : Fin 10) (1 : ℝ),
        EuclideanSpace.single (Fin.last 9) (1 : ℝ)⟫_ℝ = 0 ∧
      (∀ x : EuclideanSpace ℝ (Fin 9), graphMeanCurvature u x = 0) ∧
      ¬ IsAffineGraphFun u := by
  obtain ⟨u, hneg, hpos, hmin, hnotAff⟩ := exists_nonAffine_entire_horizontal_translator_fin_nine
  refine ⟨u, hneg, hpos, ?_, hmin, hnotAff⟩
  simp [EuclideanSpace.inner_single_right]

end BDGGExample

/-! ### Part 2: Section 6 rotation `R ∈ SO(n + 1)` and rotated bowl cylinder `M` (`n ≥ 3`) -/

section Section6Counterexamples

/-- Ambient `π / 4` rotation `R` in the `(z_{n-2}, w)` plane of `ℝ^{n+1}` (`n ≥ 3`,
`main.tex:365-367`): maps `(..., z_{n-2}, w)` to `(..., (z_{n-2} - w)/√2, (z_{n-2} + w)/√2)`. -/
noncomputable def section6Rotation {n : ℕ} (hn : 3 ≤ n) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := by
  let ip : Fin (n + 1) := ⟨n - 1, by omega⟩
  let il : Fin (n + 1) := Fin.last n
  have hne : ip ≠ il := by
    intro h; have hv := congrArg Fin.val h; simp [ip, il] at hv; omega
  let invRt2 : ℝ := (Real.sqrt 2)⁻¹
  have hs2 : 2 * invRt2 ^ 2 = 1 := by
    dsimp [invRt2]; rw [inv_pow, Real.sq_sqrt zero_le_two]; norm_num
  let f : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    { toFun := fun p ↦ WithLp.toLp 2 fun k ↦
        if k = ip then invRt2 * (p ip - p il)
        else if k = il then invRt2 * (p ip + p il)
        else p k
      map_add' := fun p q ↦ by
        ext k; simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun r p ↦ by
        ext k; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  let g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun q ↦ WithLp.toLp 2 fun k ↦
      if k = ip then invRt2 * (q ip + q il)
      else if k = il then invRt2 * (q il - q ip)
      else q k
  have hf_ip (p) : f p ip = invRt2 * (p ip - p il) := by simp [f]
  have hf_il (p) : f p il = invRt2 * (p ip + p il) := by simp [f, hne.symm]
  have hf_other (p) {k} (h1 : k ≠ ip) (h2 : k ≠ il) : f p k = p k := by simp [f, h1, h2]
  have hg_ip (q) : g q ip = invRt2 * (q ip + q il) := by simp [g]
  have hg_il (q) : g q il = invRt2 * (q il - q ip) := by simp [g, hne.symm]
  have hg_other (q) {k} (h1 : k ≠ ip) (h2 : k ≠ il) : g q k = q k := by simp [g, h1, h2]
  have hgf : ∀ p, g (f p) = p := fun p ↦ by
    ext k
    by_cases h1 : k = ip
    · subst h1
      rw [hg_ip, hf_ip, hf_il]
      calc invRt2 * (invRt2 * (p ip - p il) + invRt2 * (p ip + p il))
          = (2 * invRt2 ^ 2) * p ip := by ring
        _ = p ip := by rw [hs2, one_mul]
    · by_cases h2 : k = il
      · subst h2
        rw [hg_il, hf_ip, hf_il]
        calc invRt2 * (invRt2 * (p ip + p il) - invRt2 * (p ip - p il))
            = (2 * invRt2 ^ 2) * p il := by ring
          _ = p il := by rw [hs2, one_mul]
      · rw [hg_other _ h1 h2, hf_other _ h1 h2]
  have hfg : ∀ q, f (g q) = q := fun q ↦ by
    ext k
    by_cases h1 : k = ip
    · subst h1
      rw [hf_ip, hg_ip, hg_il]
      calc invRt2 * (invRt2 * (q ip + q il) - invRt2 * (q il - q ip))
          = (2 * invRt2 ^ 2) * q ip := by ring
        _ = q ip := by rw [hs2, one_mul]
    · by_cases h2 : k = il
      · subst h2
        rw [hf_il, hg_ip, hg_il]
        calc invRt2 * (invRt2 * (q ip + q il) + invRt2 * (q il - q ip))
            = (2 * invRt2 ^ 2) * q il := by ring
          _ = q il := by rw [hs2, one_mul]
      · rw [hf_other _ h1 h2, hg_other _ h1 h2]
  have hnorm : ∀ p, ‖f p‖ = ‖p‖ := fun p ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ ip),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ il⟩),
      ← Finset.add_sum_erase (a := ip) _ _ (Finset.mem_univ ip),
      ← Finset.add_sum_erase (a := il) _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ il⟩)]
    let tail : ℝ := ∑ k ∈ (Finset.univ.erase ip).erase il, (p k) ^ 2
    have hrest : (∑ k ∈ (Finset.univ.erase ip).erase il, (f p k) ^ 2) = tail := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rcases Finset.mem_erase.mp hk with ⟨hk_il, hk'⟩
      have hk_ip : k ≠ ip := (Finset.mem_erase.mp hk').1
      rw [hf_other p hk_ip hk_il]
    rw [hrest, hf_ip, hf_il]
    change (invRt2 * (p ip - p il)) ^ 2 + ((invRt2 * (p ip + p il)) ^ 2 + tail) =
      (p ip) ^ 2 + ((p il) ^ 2 + tail)
    calc (invRt2 * (p ip - p il)) ^ 2 + ((invRt2 * (p ip + p il)) ^ 2 + tail)
        = (2 * invRt2 ^ 2) * ((p ip) ^ 2 + (p il) ^ 2) + tail := by ring
      _ = (p ip) ^ 2 + ((p il) ^ 2 + tail) := by rw [hs2]; ring
  exact
    { toLinearEquiv := ⟨f, g, hgf, hfg⟩
      norm_map' := hnorm }

/-- Pointwise evaluation formula for `section6Rotation`. -/
theorem section6Rotation_apply {n : ℕ} (hn : 3 ≤ n)
    (p : EuclideanSpace ℝ (Fin (n + 1))) (k : Fin (n + 1)) :
    section6Rotation hn p k =
      if k = ⟨n - 1, by omega⟩ then (Real.sqrt 2)⁻¹ * (p ⟨n - 1, by omega⟩ - p (Fin.last n))
      else if k = Fin.last n then (Real.sqrt 2)⁻¹ * (p ⟨n - 1, by omega⟩ + p (Fin.last n))
      else p k := by
  rfl

/-- Non-vertical unit velocity `T = (-e_n + e_{n+1}) / √2 ∈ ℝ^{n+1}` (`n ≥ 3`, `main.tex:373`). -/
noncomputable def rotatedBowlVelocity {n : ℕ} (hn : 3 ≤ n) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (Real.sqrt 2)⁻¹ •
    (-EuclideanSpace.single (⟨n - 1, by omega⟩ : Fin (n + 1)) (1 : ℝ) +
      EuclideanSpace.single (Fin.last n) (1 : ℝ))

/-- Unfolding identity for `rotatedBowlVelocity`. -/
theorem rotatedBowlVelocity_def {n : ℕ} (hn : 3 ≤ n) :
    rotatedBowlVelocity hn =
      (Real.sqrt 2)⁻¹ •
        (-EuclideanSpace.single (⟨n - 1, by omega⟩ : Fin (n + 1)) (1 : ℝ) +
          EuclideanSpace.single (Fin.last n) (1 : ℝ)) := by
  rfl

/-- `section6Rotation hn` maps `e_{n+1}` to `rotatedBowlVelocity hn` (`main.tex:373`). -/
theorem section6Rotation_single_last {n : ℕ} (hn : 3 ≤ n) :
    section6Rotation hn (EuclideanSpace.single (Fin.last n) (1 : ℝ)) =
      rotatedBowlVelocity hn := by
  let ip : Fin (n + 1) := ⟨n - 1, by omega⟩
  let il : Fin (n + 1) := Fin.last n
  have hne : ip ≠ il := by
    intro h; have hv := congrArg Fin.val h; simp [ip, il] at hv; omega
  have he_ip : (EuclideanSpace.single il (1 : ℝ)) ip = 0 := by
    rw [PiLp.single_apply]; simp [hne]
  have he_il : (EuclideanSpace.single il (1 : ℝ)) il = 1 := by
    rw [PiLp.single_apply]; simp
  ext k
  rw [section6Rotation_apply, rotatedBowlVelocity_def, PiLp.smul_apply, PiLp.add_apply,
    PiLp.neg_apply, smul_eq_mul]
  change (if k = ip then (Real.sqrt 2)⁻¹ *
      ((EuclideanSpace.single il (1 : ℝ)) ip - (EuclideanSpace.single il (1 : ℝ)) il)
    else if k = il then (Real.sqrt 2)⁻¹ *
      ((EuclideanSpace.single il (1 : ℝ)) ip + (EuclideanSpace.single il (1 : ℝ)) il)
    else (EuclideanSpace.single il (1 : ℝ)) k) =
    (Real.sqrt 2)⁻¹ * (-((EuclideanSpace.single ip (1 : ℝ)) k) +
      (EuclideanSpace.single il (1 : ℝ)) k)
  rw [he_ip, he_il]
  by_cases h1 : k = ip
  · subst h1
    simp only [↓reduceIte, PiLp.single_apply, hne]
    ring
  · by_cases h2 : k = il
    · subst h2
      simp only [h1, ↓reduceIte, PiLp.single_apply]
      ring
    · simp only [h1, h2, ↓reduceIte, PiLp.single_apply]
      ring

/-- Height function `u_M(q) = q_{n-1} + √2 b(q₀, q₁)` of the rotated bowl cylinder
`M = R(𝓑 × ℝ^{n-2})` (`n ≥ 3`, `main.tex:371`). -/
noncomputable def rotatedBowlTranslatorFun {n : ℕ} (hn : 3 ≤ n)
    (b : EuclideanSpace ℝ (Fin 2) → ℝ) (q : EuclideanSpace ℝ (Fin n)) : ℝ :=
  q ⟨n - 1, by omega⟩ + Real.sqrt 2 * b (cylindricalCoordProj (by omega : 2 ≤ n) q)

/-- Pointwise evaluation formula for `rotatedBowlTranslatorFun`. -/
@[simp, grind =]
theorem rotatedBowlTranslatorFun_apply {n : ℕ} (hn : 3 ≤ n)
    (b : EuclideanSpace ℝ (Fin 2) → ℝ) (q : EuclideanSpace ℝ (Fin n)) :
    rotatedBowlTranslatorFun hn b q =
      q ⟨n - 1, by omega⟩ + Real.sqrt 2 * b (cylindricalCoordProj (by omega : 2 ≤ n) q) := by
  rfl

/-- Eq. (6.2) (`main.tex:371`): rotating the bowl cylinder `𝓑 × ℝ^{n-2}` by `section6Rotation hn`
produces the entire graph of `rotatedBowlTranslatorFun hn b`. -/
theorem image_section6Rotation_bowlCylinder {n : ℕ} (hn : 3 ≤ n)
    (b : EuclideanSpace ℝ (Fin 2) → ℝ) :
    section6Rotation hn ''
        Set.range (graphImmersion (cylindricalGraphLift (by omega : 2 ≤ n) b)) =
      Set.range (graphImmersion (rotatedBowlTranslatorFun hn b)) := by
  let h2n : 2 ≤ n := by omega
  let ip : Fin (n + 1) := ⟨n - 1, by omega⟩
  let il : Fin (n + 1) := Fin.last n
  have hne : ip ≠ il := by
    intro h; have hv := congrArg Fin.val h; simp [ip, il] at hv; omega
  have hne_fin : Fin.last n ≠ (⟨n - 1, by omega⟩ : Fin (n + 1)) := hne.symm
  have hrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  ext p
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    let q : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦
      if j = (⟨n - 1, by omega⟩ : Fin n) then
        (Real.sqrt 2)⁻¹ * (x ⟨n - 1, by omega⟩ - b (cylindricalCoordProj h2n x))
      else x j
    have hproj_eq : cylindricalCoordProj h2n q = cylindricalCoordProj h2n x := by
      ext m
      have hm_ne : Fin.castLE h2n m ≠ (⟨n - 1, by omega⟩ : Fin n) := by
        intro h; have hv := congrArg Fin.val h; simp at hv; omega
      simp [q, hm_ne]
    refine ⟨q, ?_⟩
    ext k
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · rw [graphImmersion_last, rotatedBowlTranslatorFun_apply, hproj_eq,
        section6Rotation_apply, ite_eq_right hne_fin, ite_eq_left rfl,
        graphImmersion_last, cylindricalGraphLift_apply]
      have hip : (graphImmersion (cylindricalGraphLift h2n b) x) ⟨n - 1, by omega⟩ =
          x ⟨n - 1, by omega⟩ := by
        have hip_cs : (⟨n - 1, by omega⟩ : Fin (n + 1)) =
            (⟨n - 1, by omega⟩ : Fin n).castSucc := by ext; simp
        rw [hip_cs, graphImmersion_castSucc]
      rw [hip]
      simp only [q, ↓reduceIte]
      field_simp [hrt2]
      rw [Real.sq_sqrt zero_le_two]
      ring
    · rw [graphImmersion_castSucc, section6Rotation_apply]
      have hj_ne_last : j.castSucc ≠ Fin.last n := Fin.castSucc_ne_last j
      by_cases hj : j = ⟨n - 1, by omega⟩
      · have hcs : j.castSucc = ⟨n - 1, by omega⟩ := by ext; simp [hj]
        rw [ite_eq_left hcs]
        have hip : (graphImmersion (cylindricalGraphLift h2n b) x) ⟨n - 1, by omega⟩ =
            x ⟨n - 1, by omega⟩ := by
          have hip_cs : (⟨n - 1, by omega⟩ : Fin (n + 1)) =
              (⟨n - 1, by omega⟩ : Fin n).castSucc := by ext; simp
          rw [hip_cs, graphImmersion_castSucc]
        rw [hip, graphImmersion_last, cylindricalGraphLift_apply]
        simp [q, hj]
      · have hcs : j.castSucc ≠ ⟨n - 1, by omega⟩ := by
          intro h; apply hj; ext; simpa using congrArg Fin.val h
        rw [ite_eq_right hcs, ite_eq_right hj_ne_last, graphImmersion_castSucc]
        simp [q, hj]
  · rintro ⟨q, rfl⟩
    let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦
      if j = (⟨n - 1, by omega⟩ : Fin n) then
        Real.sqrt 2 * q ⟨n - 1, by omega⟩ + b (cylindricalCoordProj h2n q)
      else q j
    have hproj_eq : cylindricalCoordProj h2n x = cylindricalCoordProj h2n q := by
      ext m
      have hm_ne : Fin.castLE h2n m ≠ (⟨n - 1, by omega⟩ : Fin n) := by
        intro h; have hv := congrArg Fin.val h; simp at hv; omega
      simp [x, hm_ne]
    refine ⟨graphImmersion (cylindricalGraphLift h2n b) x, ⟨x, rfl⟩, ?_⟩
    ext k
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · rw [graphImmersion_last, rotatedBowlTranslatorFun_apply, section6Rotation_apply,
        ite_eq_right hne_fin, ite_eq_left rfl, graphImmersion_last, cylindricalGraphLift_apply,
        hproj_eq]
      have hip : (graphImmersion (cylindricalGraphLift h2n b) x) ⟨n - 1, by omega⟩ =
          Real.sqrt 2 * q ⟨n - 1, by omega⟩ + b (cylindricalCoordProj h2n q) := by
        have hip_cs : (⟨n - 1, by omega⟩ : Fin (n + 1)) =
            (⟨n - 1, by omega⟩ : Fin n).castSucc := by ext; simp
        rw [hip_cs, graphImmersion_castSucc]
        simp [x]
      rw [hip]
      field_simp [hrt2]
      calc Real.sqrt 2 * q ⟨n - 1, by omega⟩ + b (cylindricalCoordProj h2n q) +
            b (cylindricalCoordProj h2n q)
          = Real.sqrt 2 * q ⟨n - 1, by omega⟩ + 2 * b (cylindricalCoordProj h2n q) := by ring
        _ = Real.sqrt 2 * q ⟨n - 1, by omega⟩ +
            (Real.sqrt 2 * Real.sqrt 2) * b (cylindricalCoordProj h2n q) := by rw [hsq2]
        _ = Real.sqrt 2 * (q ⟨n - 1, by omega⟩ +
            Real.sqrt 2 * b (cylindricalCoordProj h2n q)) := by ring
    · rw [graphImmersion_castSucc, section6Rotation_apply]
      have hj_ne_last : j.castSucc ≠ Fin.last n := Fin.castSucc_ne_last j
      by_cases hj : j = ⟨n - 1, by omega⟩
      · have hcs : j.castSucc = ⟨n - 1, by omega⟩ := by ext; simp [hj]
        rw [ite_eq_left hcs]
        have hip : (graphImmersion (cylindricalGraphLift h2n b) x) ⟨n - 1, by omega⟩ =
            Real.sqrt 2 * q ⟨n - 1, by omega⟩ + b (cylindricalCoordProj h2n q) := by
          have hip_cs : (⟨n - 1, by omega⟩ : Fin (n + 1)) =
              (⟨n - 1, by omega⟩ : Fin n).castSucc := by ext; simp
          rw [hip_cs, graphImmersion_castSucc]
          simp [x]
        rw [hip, graphImmersion_last, cylindricalGraphLift_apply, hproj_eq, hj]
        field_simp [hrt2]; ring
      · have hcs : j.castSucc ≠ ⟨n - 1, by omega⟩ := by
          intro h; apply hj; ext; simpa using congrArg Fin.val h
        rw [ite_eq_right hcs, ite_eq_right hj_ne_last, graphImmersion_castSucc]
        simp [x, hj]

/-- Purely horizontal unit velocity `-e_n ∈ ℝ^{n+1}` (`n ≥ 3`, `main.tex:380`). -/
noncomputable def horizontalNegVelocity {n : ℕ} (hn : 3 ≤ n) : EuclideanSpace ℝ (Fin (n + 1)) :=
  -EuclideanSpace.single (⟨n - 1, by omega⟩ : Fin (n + 1)) (1 : ℝ)

/-- Unfolding identity for `horizontalNegVelocity`. -/
theorem horizontalNegVelocity_def {n : ℕ} (hn : 3 ≤ n) :
    horizontalNegVelocity hn =
      -EuclideanSpace.single (⟨n - 1, by omega⟩ : Fin (n + 1)) (1 : ℝ) := by
  rfl

/-- Height function `ū(p) = p_{n-1} + 2 b(p₀ / √2, p₁ / √2)` of the rescaled horizontal bowl
cylinder `M̄ = √2 M` (`n ≥ 3`, `main.tex:380`). -/
noncomputable def rescaledHorizontalBowlTranslatorFun {n : ℕ} (hn : 3 ≤ n)
    (b : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  p ⟨n - 1, by omega⟩ +
    2 * b ((Real.sqrt 2)⁻¹ • cylindricalCoordProj (by omega : 2 ≤ n) p)

/-- Pointwise evaluation formula for `rescaledHorizontalBowlTranslatorFun`. -/
@[simp, grind =]
theorem rescaledHorizontalBowlTranslatorFun_apply {n : ℕ} (hn : 3 ≤ n)
    (b : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    rescaledHorizontalBowlTranslatorFun hn b p =
      p ⟨n - 1, by omega⟩ +
        2 * b ((Real.sqrt 2)⁻¹ • cylindricalCoordProj (by omega : 2 ≤ n) p) := by
  rfl

/-- `M̄ = √2 M` (`main.tex:380`): dilating the rotated bowl cylinder `M` by `√2` produces the
entire graph of `rescaledHorizontalBowlTranslatorFun hn b`. -/
theorem smul_sqrt_two_rotatedBowlTranslatorFun {n : ℕ} (hn : 3 ≤ n)
    (b : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ Real.sqrt 2 • z) ''
        Set.range (graphImmersion (rotatedBowlTranslatorFun hn b)) =
      Set.range (graphImmersion (rescaledHorizontalBowlTranslatorFun hn b)) := by
  have hrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  ext z
  constructor
  · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
    refine ⟨Real.sqrt 2 • q, ?_⟩
    ext k
    refine Fin.lastCases ?_ (fun j ↦ by simp) k
    rw [PiLp.smul_apply, smul_eq_mul, graphImmersion_last, graphImmersion_last,
      rotatedBowlTranslatorFun_apply, rescaledHorizontalBowlTranslatorFun_apply, map_smul,
      smul_smul, inv_mul_cancel₀ hrt2, one_smul, PiLp.smul_apply, smul_eq_mul]
    symm
    calc Real.sqrt 2 * (q ⟨n - 1, by omega⟩ +
          Real.sqrt 2 * b (cylindricalCoordProj (by omega : 2 ≤ n) q))
        = Real.sqrt 2 * q ⟨n - 1, by omega⟩ +
          (Real.sqrt 2) ^ 2 * b (cylindricalCoordProj (by omega : 2 ≤ n) q) := by ring
      _ = Real.sqrt 2 * q ⟨n - 1, by omega⟩ +
          2 * b (cylindricalCoordProj (by omega : 2 ≤ n) q) := by
          rw [Real.sq_sqrt zero_le_two]
  · rintro ⟨p, rfl⟩
    refine ⟨graphImmersion (rotatedBowlTranslatorFun hn b) ((Real.sqrt 2)⁻¹ • p),
      ⟨(Real.sqrt 2)⁻¹ • p, rfl⟩, ?_⟩
    ext k
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · rw [PiLp.smul_apply, smul_eq_mul, graphImmersion_last, graphImmersion_last,
        rotatedBowlTranslatorFun_apply, rescaledHorizontalBowlTranslatorFun_apply, map_smul,
        PiLp.smul_apply, smul_eq_mul]
      field_simp [hrt2]
      rw [Real.sq_sqrt zero_le_two]
      ring
    · rw [PiLp.smul_apply, graphImmersion_castSucc, PiLp.smul_apply, graphImmersion_castSucc,
        smul_eq_mul, smul_eq_mul]
      field_simp [hrt2]

private lemma rotatedBowl_gradient_area_and_meanCurvature {n : ℕ} (hn : 3 ≤ n)
    {b : EuclideanSpace ℝ (Fin 2) → ℝ} (hb : IsStandardBowlSoliton2D b)
    (q : EuclideanSpace ℝ (Fin n)) :
    let uM := rotatedBowlTranslatorFun hn b
    let x₂ := cylindricalCoordProj (by omega : 2 ≤ n) q
    graphAreaElement uM q = Real.sqrt 2 * graphAreaElement b x₂ ∧
      graphMeanCurvature uM q = (graphAreaElement b x₂)⁻¹ ∧
      (∇ uM q) ⟨n - 1, by omega⟩ = 1 := by
  intro uM x₂
  let h2n : 2 ≤ n := by omega
  let jn : Fin n := ⟨n - 1, by omega⟩
  rcases isStandardBowlSoliton2D_iff.mp hb with ⟨hb_tr, -, -, -, -⟩
  have hb_on : IsGraphicalTranslatorOn Set.univ
      (EuclideanSpace.single (Fin.last 2) (1 : ℝ)) b :=
    isEntireGraphicalTranslator_iff_on_univ.mp hb_tr
  rcases isGraphicalTranslatorOn_iff_divergencePDE.mp hb_on with ⟨-, -, -, hb_cd_on, hb_div⟩
  have hb_cd : ContDiff ℝ (∞ : ℕ∞ω) b := contDiffOn_univ.mp hb_cd_on
  have huM_cd : ContDiff ℝ (∞ : ℕ∞ω) uM :=
    (EuclideanSpace.proj (𝕜 := ℝ) jn).contDiff.add
      (contDiff_const.mul (hb_cd.comp (cylindricalCoordProj h2n).contDiff))
  have hgrad_coord (y : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
      (∇ uM y) j =
        if hj : j.val < 2 then Real.sqrt 2 * (∇ b (cylindricalCoordProj h2n y)) ⟨j.val, hj⟩
        else if j = jn then 1 else 0 := by
    have hfd_b : HasFDerivAt (b ∘ cylindricalCoordProj h2n)
        ((fderiv ℝ b (cylindricalCoordProj h2n y)).comp (cylindricalCoordProj h2n)) y :=
      (hb_cd.differentiable (by simp) _).hasFDerivAt.comp y (cylindricalCoordProj h2n).hasFDerivAt
    have hfd_uM : HasFDerivAt uM
        (EuclideanSpace.proj (𝕜 := ℝ) jn +
          Real.sqrt 2 • ((fderiv ℝ b (cylindricalCoordProj h2n y)).comp
            (cylindricalCoordProj h2n))) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) jn).hasFDerivAt.add (hfd_b.const_smul (Real.sqrt 2))
    rw [gradient_euclidean_apply, hfd_uM.fderiv]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    by_cases hj2 : j.val < 2
    · have hj_ne_jn : j ≠ jn := by intro h; have hv := congrArg Fin.val h; simp [jn] at hv; omega
      have hproj_j : cylindricalCoordProj h2n (EuclideanSpace.single j 1) =
          EuclideanSpace.single ⟨j.val, hj2⟩ 1 := by
        ext m; simp [PiLp.single_apply, Fin.ext_iff]
      have hp_jn : (EuclideanSpace.proj (𝕜 := ℝ) jn) (EuclideanSpace.single j 1) = 0 := by
        change (EuclideanSpace.single j 1) jn = 0
        rw [PiLp.single_apply, ite_eq_right hj_ne_jn.symm]
      rw [dite_eq_left hj2, hp_jn, zero_add, hproj_j, ← gradient_euclidean_apply]
    · rw [dite_eq_right hj2]
      have hproj_j : cylindricalCoordProj h2n (EuclideanSpace.single j 1) = 0 := by
        ext m
        have hm_ne : Fin.castLE h2n m ≠ j := by
          intro h; apply hj2; have hv := congrArg Fin.val h; simp at hv; omega
        rw [cylindricalCoordProj_apply, PiLp.single_apply, PiLp.zero_apply, ite_eq_right hm_ne]
      rw [hproj_j, map_zero, mul_zero, add_zero]
      change (EuclideanSpace.single j 1) jn = if j = jn then 1 else 0
      rw [PiLp.single_apply]
      by_cases hjjn : j = jn
      · subst hjjn; simp
      · simp [Ne.symm hjjn, hjjn]
  have harea : ∀ y : EuclideanSpace ℝ (Fin n),
      graphAreaElement uM y = Real.sqrt 2 * graphAreaElement b (cylindricalCoordProj h2n y) := by
    intro y
    let z₂ := cylindricalCoordProj h2n y
    let j0 : Fin n := ⟨0, by omega⟩
    let j1 : Fin n := ⟨1, by omega⟩
    have hj01 : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; simp [j0, j1] at this
    have hj0n : j0 ≠ jn := by intro h; have := congrArg Fin.val h; simp [j0, jn] at this; omega
    have hj1n : j1 ≠ jn := by intro h; have := congrArg Fin.val h; simp [j1, jn] at this; omega
    have hnorm_sq : ‖∇ uM y‖ ^ 2 = 2 * ‖∇ b z₂‖ ^ 2 + 1 := by
      rw [EuclideanSpace.real_norm_sq_eq,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j1⟩),
        ← Finset.add_sum_erase _ _
          (Finset.mem_erase.mpr ⟨hj1n.symm, Finset.mem_erase.mpr ⟨hj0n.symm, Finset.mem_univ jn⟩⟩)]
      have hrest : ∑ j ∈ ((Finset.univ.erase j0).erase j1).erase jn, ((∇ uM y) j) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rcases Finset.mem_erase.mp hj with ⟨h_jn, hj'⟩
        rcases Finset.mem_erase.mp hj' with ⟨h_j1, hj''⟩
        have h_j0 : j ≠ j0 := (Finset.mem_erase.mp hj'').1
        have hj_not2 : ¬ j.val < 2 := by
          intro hlt
          have hle : j.val ≤ 1 := by omega
          interval_cases hv : j.val
          · exact h_j0 (Fin.ext hv)
          · exact h_j1 (Fin.ext hv)
        rw [hgrad_coord y j]
        simp [hj_not2, h_jn]
      rw [hrest, add_zero, hgrad_coord y j0, hgrad_coord y j1, hgrad_coord y jn]
      have hj0_lt : j0.val < 2 := by simp [j0]
      have hj1_lt : j1.val < 2 := by simp [j1]
      have hjn_not2 : ¬ jn.val < 2 := by simp [jn]; omega
      simp only [hj0_lt, hj1_lt, hjn_not2, ↓reduceDIte, ↓reduceIte]
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
      change (Real.sqrt 2 * (∇ b z₂) 0) ^ 2 + ((Real.sqrt 2 * (∇ b z₂) 1) ^ 2 + 1 ^ 2) =
        2 * ((∇ b z₂) 0 ^ 2 + (∇ b z₂) 1 ^ 2) + 1
      nlinarith [hsq2]
    have h1_add : 1 + ‖∇ uM y‖ ^ 2 = 2 * (1 + ‖∇ b z₂‖ ^ 2) := by linarith
    rw [graphAreaElement_apply, graphAreaElement_apply, h1_add, Real.sqrt_mul zero_le_two]
  have hmc : graphMeanCurvature uM q = (graphAreaElement b x₂)⁻¹ := by
    have hcd2 : ContDiffAt ℝ 2 uM q := huM_cd.contDiffAt.of_le (by simp)
    rw [graphMeanCurvature_eq_sum_fderiv_div_graphAreaElement hcd2]
    let j0 : Fin n := ⟨0, by omega⟩
    let j1 : Fin n := ⟨1, by omega⟩
    have hj01 : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; simp [j0, j1] at this
    have hterm (j : Fin n) :
        fderiv ℝ (fun y ↦ (∇ uM y) j / graphAreaElement uM y) q (EuclideanSpace.single j 1) =
          if hj : j.val < 2 then
            fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
              fderiv ℝ b z (EuclideanSpace.single ⟨j.val, hj⟩ 1) / graphAreaElement b z) x₂
              (EuclideanSpace.single ⟨j.val, hj⟩ 1)
          else 0 := by
      by_cases hj2 : j.val < 2
      · rw [dite_eq_left hj2]
        let Fb : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
          fderiv ℝ b z (EuclideanSpace.single ⟨j.val, hj2⟩ 1) / graphAreaElement b z
        have heq_fun (y : EuclideanSpace ℝ (Fin n)) :
            (∇ uM y) j / graphAreaElement uM y = Fb (cylindricalCoordProj h2n y) := by
          rw [hgrad_coord y j, dite_eq_left hj2, harea y, gradient_euclidean_apply]
          dsimp [Fb]
          field_simp [(Real.sqrt_ne_zero'.mpr two_pos), graphAreaElement_ne_zero b _]
        have hFb_cd : ContDiff ℝ 1 Fb := by
          have hnum : ContDiff ℝ 1
              (fun z : EuclideanSpace ℝ (Fin 2) ↦
                fderiv ℝ b z (EuclideanSpace.single ⟨j.val, hj2⟩ 1)) :=
            ((hb_cd.of_le (by simp) : ContDiff ℝ 2 b).fderiv_right (m := 1)
              (by norm_num)).clm_apply contDiff_const
          have hden : ContDiff ℝ 1 (graphAreaElement b) := by
            refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
            exact contDiffAt_graphAreaElement (k := 1)
              (by simpa using (hb_cd.of_le (by simp) : ContDiff ℝ 2 b).contDiffAt)
          exact hnum.div hden fun z ↦ graphAreaElement_ne_zero b z
        have hcomp := (((hFb_cd.differentiable one_ne_zero x₂).hasFDerivAt.comp q
          (cylindricalCoordProj h2n).hasFDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall heq_fun)).fderiv
        rw [hcomp, ContinuousLinearMap.comp_apply]
        have hproj_j : cylindricalCoordProj h2n (EuclideanSpace.single j 1) =
            EuclideanSpace.single ⟨j.val, hj2⟩ 1 := by
          ext m; simp [PiLp.single_apply, Fin.ext_iff]
        rw [hproj_j]
      · rw [dite_eq_right hj2]
        by_cases hjjn : j = jn
        · subst hjjn
          let G : EuclideanSpace ℝ (Fin 2) → ℝ :=
            fun z ↦ 1 / (Real.sqrt 2 * graphAreaElement b z)
          have heq_fun (y : EuclideanSpace ℝ (Fin n)) :
              (∇ uM y) jn / graphAreaElement uM y = G (cylindricalCoordProj h2n y) := by
            rw [hgrad_coord y jn, harea y]
            simp [hj2, G]
          have hG_cd : ContDiff ℝ 1 G := by
            have hden : ContDiff ℝ 1 (fun z ↦ Real.sqrt 2 * graphAreaElement b z) := by
              refine contDiff_const.mul (contDiff_iff_contDiffAt.mpr fun z ↦ ?_)
              exact contDiffAt_graphAreaElement (k := 1)
                (by simpa using (hb_cd.of_le (by simp) : ContDiff ℝ 2 b).contDiffAt)
            exact contDiff_const.div hden fun z ↦
              mul_ne_zero (Real.sqrt_ne_zero'.mpr two_pos) (graphAreaElement_ne_zero b z)
          have hcomp := (((hG_cd.differentiable one_ne_zero x₂).hasFDerivAt.comp q
            (cylindricalCoordProj h2n).hasFDerivAt).congr_of_eventuallyEq
            (Eventually.of_forall heq_fun)).fderiv
          have hproj_jn : cylindricalCoordProj h2n (EuclideanSpace.single jn 1) = 0 := by
            ext m
            have hm_ne : Fin.castLE h2n m ≠ jn := by
              intro h; apply hj2; have hv := congrArg Fin.val h; simp at hv; omega
            rw [cylindricalCoordProj_apply, PiLp.single_apply, PiLp.zero_apply, ite_eq_right hm_ne]
          rw [hcomp, ContinuousLinearMap.comp_apply, hproj_jn, map_zero]
        · have heq_zero : (fun y ↦ (∇ uM y) j / graphAreaElement uM y) = fun _ ↦ 0 := by
            ext y
            rw [hgrad_coord y j]
            simp [hj2, hjjn]
          rw [heq_zero]; simp
    simp_rw [hterm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hj01.symm, Finset.mem_univ j1⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase j0).erase j1,
        (if hj : j.val < 2 then
          fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
            fderiv ℝ b z (EuclideanSpace.single ⟨j.val, hj⟩ 1) / graphAreaElement b z) x₂
            (EuclideanSpace.single ⟨j.val, hj⟩ 1)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rcases Finset.mem_erase.mp hj with ⟨h_j1, hj'⟩
      have h_j0 : j ≠ j0 := (Finset.mem_erase.mp hj').1
      have hj_not2 : ¬ j.val < 2 := by
        intro hlt
        have hle : j.val ≤ 1 := by omega
        interval_cases hv : j.val
        · exact h_j0 (Fin.ext hv)
        · exact h_j1 (Fin.ext hv)
      simp [hj_not2]
    rw [hrest, add_zero]
    have hj0_lt : j0.val < 2 := by simp [j0]
    have hj1_lt : j1.val < 2 := by simp [j1]
    simp only [hj0_lt, hj1_lt, ↓reduceDIte]
    have hb_eq := hb_div x₂ (Set.mem_univ x₂)
    rw [Fin.sum_univ_two, horizontalProj_single_last, inner_zero_right, neg_zero, zero_add] at hb_eq
    have hlast1 : (EuclideanSpace.single (Fin.last 2) (1 : ℝ) :
        EuclideanSpace ℝ (Fin 3)) (Fin.last 2) = 1 := by simp
    rw [hlast1, one_div] at hb_eq
    exact hb_eq
  have hgrad_jn : (∇ uM q) jn = 1 := by
    have hnot2 : ¬ jn.val < 2 := by simp [jn]; omega
    rw [hgrad_coord q jn]
    simp [hnot2]
  exact ⟨harea q, hmc, hgrad_jn⟩

/-- **Section 6 Counterexample 1: Rotated bowl cylinder `M = R(𝓑 × ℝ^{n-2})` (`n ≥ 3`,
`main.tex:361-374`)**: for every `n ≥ 3`, there exists a smooth, globally convex, strictly
mean-convex (`H > 0`), non-affine entire graphical translating hypersurface `u_M : ℝⁿ → ℝ` in
`ℝ^{n+1}` moving in the non-vertical unit direction `T = (-e_n + e_{n+1}) / √2` with
Colding–Minicozzi entropy `λ(M) = √(2π / e) < 2`, demonstrating that Theorems 1.1 and 1.2 do not
extend to `n ≥ 3`. -/
theorem section_6_rotated_bowl_counterexample {n : ℕ} (hn : 3 ≤ n) :
    ∃ b : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsStandardBowlSoliton2D b ∧
      let uM := rotatedBowlTranslatorFun hn b
      let T := rotatedBowlVelocity hn
      section6Rotation hn ''
          Set.range (graphImmersion (cylindricalGraphLift (by omega : 2 ≤ n) b)) =
        Set.range (graphImmersion uM) ∧
      IsNonVerticalDirection T ∧
      IsEntireGraphicalTranslator T uM ∧
      ConvexOn ℝ Set.univ uM ∧
      (∀ q : EuclideanSpace ℝ (Fin n), 0 < graphMeanCurvature uM q) ∧
      hypersurfaceEntropy (Set.range (graphImmersion uM)) =
        ENNReal.ofReal (MeasureTheory.sphereEntropy 1) ∧
      hypersurfaceEntropy (Set.range (graphImmersion uM)) < 2 ∧
      ¬ IsAffineGraphFun uM := by
  obtain ⟨b, hb, -⟩ := existsUnique_isStandardBowlSoliton2D
  refine ⟨b, hb, ?_⟩
  intro uM T
  let h2n : 2 ≤ n := by omega
  rcases isStandardBowlSoliton2D_iff.mp hb with ⟨hb_tr, hb0, -, hb_sconv, _⟩
  have hb_cd : ContDiff ℝ (∞ : ℕ∞ω) b := (isEntireGraphicalTranslator_iff.mp hb_tr).2.1
  have himg := image_section6Rotation_bowlCylinder hn b
  have hT_eq : T = section6Rotation hn (EuclideanSpace.single (Fin.last n) (1 : ℝ)) :=
    (section6Rotation_single_last hn).symm
  have hT_norm : ‖T‖ = 1 := by
    rw [hT_eq, LinearIsometryEquiv.norm_map]; simp
  have hT_nv : IsNonVerticalDirection T := by
    rw [isNonVerticalDirection_iff_horizontalProj_ne_zero]
    intro h0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨n - 1, by omega⟩) h0
    have hne_last : (⟨n - 1, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := by
      intro h; have hv := congrArg Fin.val h; simp at hv; omega
    simp only [T, rotatedBowlVelocity_def, horizontalProj_apply_coord, PiLp.smul_apply,
      PiLp.add_apply, PiLp.neg_apply, smul_eq_mul, PiLp.zero_apply] at hcoord
    have hcast : (⟨n - 1, by omega⟩ : Fin n).castSucc = (⟨n - 1, by omega⟩ : Fin (n + 1)) := rfl
    rw [hcast] at hcoord
    simp only [PiLp.single_apply, ↓reduceIte, hne_last, add_zero] at hcoord
    have hrt2 : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr two_pos)
    exact hrt2 (by linarith)
  have huM_cd : ContDiff ℝ (∞ : ℕ∞ω) uM :=
    (EuclideanSpace.proj (𝕜 := ℝ) (⟨n - 1, by omega⟩ : Fin n)).contDiff.add
      (contDiff_const.mul (hb_cd.comp (cylindricalCoordProj h2n).contDiff))
  have huM_tr : IsEntireGraphicalTranslator T uM := by
    rw [isEntireGraphicalTranslator_iff]
    refine ⟨hT_norm, huM_cd, fun q ↦ ?_⟩
    obtain ⟨harea, hmc, hgrad_jn⟩ := rotatedBowl_gradient_area_and_meanCurvature hn hb q
    rw [hmc, inner_graphUpwardNormal_eq_div_graphAreaElement, harea]
    have hhp_T : horizontalProj T =
        -((Real.sqrt 2)⁻¹ • EuclideanSpace.single (⟨n - 1, by omega⟩ : Fin n) (1 : ℝ)) := by
      ext j
      simp only [T, rotatedBowlVelocity_def, horizontalProj_apply_coord, PiLp.smul_apply,
        PiLp.add_apply, PiLp.neg_apply, smul_eq_mul]
      have hj_ne_last : j.castSucc ≠ Fin.last n := Fin.castSucc_ne_last j
      have hj_iff : j.castSucc = (⟨n - 1, by omega⟩ : Fin (n + 1)) ↔
          j = (⟨n - 1, by omega⟩ : Fin n) := by
        simp [Fin.ext_iff]
      simp [PiLp.single_apply, hj_ne_last, hj_iff]
    have hlast_T : T (Fin.last n) = (Real.sqrt 2)⁻¹ := by
      have hne_last : Fin.last n ≠ (⟨n - 1, by omega⟩ : Fin (n + 1)) := by
        intro h; have hv := congrArg Fin.val h; simp at hv; omega
      dsimp [T]
      rw [rotatedBowlVelocity_def, PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply, smul_eq_mul,
        PiLp.single_apply, PiLp.single_apply]
      simp [hne_last]
    rw [hhp_T, hlast_T, inner_neg_right, real_inner_smul_right, EuclideanSpace.inner_single_right,
      conj_trivial, one_mul, hgrad_jn]
    have hrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
    field_simp [hrt2, graphAreaElement_ne_zero b _]
    rw [Real.sq_sqrt zero_le_two]
    ring
  have huM_conv : ConvexOn ℝ Set.univ uM := by
    have hlin : ConvexOn ℝ Set.univ
        (fun q : EuclideanSpace ℝ (Fin n) ↦ q ⟨n - 1, by omega⟩) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (⟨n - 1, by omega⟩ : Fin n)).toLinearMap.convexOn convex_univ
    have hb_conv_lift : ConvexOn ℝ Set.univ
        (fun q : EuclideanSpace ℝ (Fin n) ↦ b (cylindricalCoordProj h2n q)) := by
      refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩
      change b (cylindricalCoordProj h2n (a • x + c • y)) ≤ _
      rw [map_add, map_smul, map_smul]
      exact hb_sconv.convexOn.2 trivial trivial ha hc hac
    exact hlin.add (hb_conv_lift.smul (Real.sqrt_nonneg 2))
  have hH_pos : ∀ q : EuclideanSpace ℝ (Fin n), 0 < graphMeanCurvature uM q := fun q ↦ by
    rw [(rotatedBowl_gradient_area_and_meanCurvature hn hb q).2.1]
    exact inv_pos.mpr (graphAreaElement_pos b _)
  have hent_eq : hypersurfaceEntropy (Set.range (graphImmersion uM)) =
      ENNReal.ofReal (MeasureTheory.sphereEntropy 1) := by
    rw [← himg, hypersurfaceEntropy_image_linearIsometryEquiv,
      hypersurfaceEntropy_cylindricalGraphLift h2n (hb_cd.differentiable (by simp)),
      hypersurfaceEntropy_isStandardBowlSoliton2D hb]
  have hent_lt : hypersurfaceEntropy (Set.range (graphImmersion uM)) < 2 := by
    rw [← himg, hypersurfaceEntropy_image_linearIsometryEquiv,
      hypersurfaceEntropy_cylindricalGraphLift h2n (hb_cd.differentiable (by simp))]
    exact hypersurfaceEntropy_isStandardBowlSoliton2D_lt_two hb
  have hnot_aff : ¬ IsAffineGraphFun uM := by
    rw [isAffineGraphFun_iff]
    rintro ⟨a, c, haff⟩
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    have he₀_jn : e₀ ⟨n - 1, by omega⟩ = 0 := by
      have hne : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; simp at hv; omega
      change (EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ))
        (⟨n - 1, by omega⟩ : Fin n) = 0
      rw [PiLp.single_apply, ite_eq_right hne]
    have h0 := haff 0
    have h1 := haff e₀
    have h2 := haff (-e₀)
    simp only [uM, rotatedBowlTranslatorFun_apply, PiLp.zero_apply, map_zero, hb0, mul_zero,
      add_zero, inner_zero_right] at h0
    subst a
    have hpe₀ : cylindricalCoordProj h2n e₀ = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      ext m; fin_cases m <;> simp [e₀, PiLp.single_apply, Fin.ext_iff]
    have hsym : b (cylindricalCoordProj h2n (-e₀)) = b (cylindricalCoordProj h2n e₀) := by
      rw [map_neg]
      exact (isStandardBowlSoliton2D_iff.mp hb).2.2.1 _ _ (norm_neg _)
    have hb_pos : 0 < b (cylindricalCoordProj h2n e₀) := by
      have hne_e₀ : -cylindricalCoordProj h2n e₀ ≠ cylindricalCoordProj h2n e₀ := by
        rw [hpe₀]
        intro h
        have hv := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
        simp at hv
        norm_num at hv
      have hmid := hb_sconv.2 (Set.mem_univ (-cylindricalCoordProj h2n e₀))
        (Set.mem_univ (cylindricalCoordProj h2n e₀)) hne_e₀
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      have hmid_zero : (1 / 2 : ℝ) • (-cylindricalCoordProj h2n e₀) +
          (1 / 2 : ℝ) • cylindricalCoordProj h2n e₀ = 0 := by
        ext m; simp
      rw [hmid_zero, hb0] at hmid
      simp only [smul_eq_mul] at hmid
      have hrad : b (-cylindricalCoordProj h2n e₀) = b (cylindricalCoordProj h2n e₀) :=
        (isStandardBowlSoliton2D_iff.mp hb).2.2.1 _ _ (norm_neg _)
      linarith
    simp only [uM, rotatedBowlTranslatorFun_apply, he₀_jn, PiLp.neg_apply, neg_zero, zero_add,
      hsym, inner_neg_right] at h1 h2
    have hrt2_pos : 0 < Real.sqrt 2 * b (cylindricalCoordProj h2n e₀) :=
      mul_pos (Real.sqrt_pos.mpr two_pos) hb_pos
    linarith
  exact ⟨himg, hT_nv, huM_tr, huM_conv, hH_pos, hent_eq, hent_lt, hnot_aff⟩

/-- **Section 6 Counterexample 2: Rescaled horizontal bowl cylinder `M̄ = √2 M` (`n ≥ 3`,
`main.tex:375-381`)**: for every `n ≥ 3`, dilating `M` by `√2` yields a smooth, globally convex,
strictly mean-convex (`H > 0`), non-affine entire graphical translating hypersurface
`ū : ℝⁿ → ℝ` in `ℝ^{n+1}` with entropy `λ(M̄) = √(2π / e) < 2` moving in the purely horizontal
direction `-e_n` (`⊥ e_{n+1}`), showing that Theorem 1.3 fails without its sub-square-root growth
hypothesis for all `n ≥ 3`. -/
theorem section_6_rescaled_horizontal_bowl_counterexample {n : ℕ} (hn : 3 ≤ n) :
    ∃ b : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsStandardBowlSoliton2D b ∧
      let uBar := rescaledHorizontalBowlTranslatorFun hn b
      let TBar := horizontalNegVelocity hn
      (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ Real.sqrt 2 • z) ''
          Set.range (graphImmersion (rotatedBowlTranslatorFun hn b)) =
        Set.range (graphImmersion uBar) ∧
      ⟪TBar, EuclideanSpace.single (Fin.last n) (1 : ℝ)⟫_ℝ = 0 ∧
      IsEntireGraphicalTranslator TBar uBar ∧
      ConvexOn ℝ Set.univ uBar ∧
      (∀ p : EuclideanSpace ℝ (Fin n), 0 < graphMeanCurvature uBar p) ∧
      hypersurfaceEntropy (Set.range (graphImmersion uBar)) =
        ENNReal.ofReal (MeasureTheory.sphereEntropy 1) ∧
      hypersurfaceEntropy (Set.range (graphImmersion uBar)) < 2 ∧
      ¬ IsAffineGraphFun uBar ∧
      ¬ (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
        ∀ q : EuclideanSpace ℝ (Fin n),
          |uBar q| ≤ C₁ + C₂ * Real.sqrt |⟪q, horizontalProj TBar⟫_ℝ|) := by
  obtain ⟨b, hb, -, -, huM_tr, huM_conv, hHM_pos, hentM_eq, hentM_lt, hnot_affM⟩ :=
    section_6_rotated_bowl_counterexample hn
  refine ⟨b, hb, ?_⟩
  intro uBar TBar
  let uM := rotatedBowlTranslatorFun hn b
  have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hrt2_ne : Real.sqrt 2 ≠ 0 := hrt2_pos.ne'
  have hsmul_img := smul_sqrt_two_rotatedBowlTranslatorFun hn b
  have hperp : ⟪TBar, EuclideanSpace.single (Fin.last n) (1 : ℝ)⟫_ℝ = 0 := by
    have hne : Fin.last n ≠ (⟨n - 1, by omega⟩ : Fin (n + 1)) := by
      intro h; have hv := congrArg Fin.val h; simp at hv; omega
    dsimp [TBar]
    rw [horizontalNegVelocity_def, inner_neg_left, EuclideanSpace.inner_single_right,
      conj_trivial, one_mul, PiLp.single_apply]
    simp [hne]
  have hTBar_norm : ‖TBar‖ = 1 := by simp [TBar, horizontalNegVelocity_def]
  have huBar_eq_scale : ∀ p : EuclideanSpace ℝ (Fin n),
      uBar p = Real.sqrt 2 * uM ((Real.sqrt 2)⁻¹ • p) := fun p ↦ by
    dsimp [uBar, uM]
    simp only [rescaledHorizontalBowlTranslatorFun_apply, rotatedBowlTranslatorFun_apply,
      PiLp.smul_apply, smul_eq_mul, map_smul]
    field_simp [hrt2_ne]
    rw [Real.sq_sqrt zero_le_two]
  have huM_cd : ContDiff ℝ (∞ : ℕ∞ω) uM := (isEntireGraphicalTranslator_iff.mp huM_tr).2.1
  have huBar_cd : ContDiff ℝ (∞ : ℕ∞ω) uBar := by
    have hfun : uBar = fun p ↦ Real.sqrt 2 * uM ((Real.sqrt 2)⁻¹ • p) := funext huBar_eq_scale
    rw [hfun]
    exact contDiff_const.mul (huM_cd.comp (contDiff_id.const_smul (Real.sqrt 2)⁻¹))
  have hf1_uBar : ∀ p : EuclideanSpace ℝ (Fin n),
      fderiv ℝ uBar p = fderiv ℝ uM ((Real.sqrt 2)⁻¹ • p) := fun p ↦ by
    have hsm : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (Real.sqrt 2)⁻¹ • z)
        ((Real.sqrt 2)⁻¹ • ContinuousLinearMap.id ℝ _) p :=
      (hasFDerivAt_id p).const_smul (Real.sqrt 2)⁻¹
    have hcomp := (((huM_cd.differentiable (by simp) _).hasFDerivAt.comp p hsm).const_mul
      (Real.sqrt 2)).congr_of_eventuallyEq (Eventually.of_forall huBar_eq_scale)
    rw [hcomp.fderiv]
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
    field_simp [hrt2_ne]
  have hgrad_uBar : ∀ p : EuclideanSpace ℝ (Fin n),
      ∇ uBar p = ∇ uM ((Real.sqrt 2)⁻¹ • p) := fun p ↦ by
    ext j; rw [gradient_euclidean_apply, gradient_euclidean_apply, hf1_uBar p]
  have harea_uBar : ∀ p : EuclideanSpace ℝ (Fin n),
      graphAreaElement uBar p = graphAreaElement uM ((Real.sqrt 2)⁻¹ • p) := fun p ↦ by
    simp [graphAreaElement_apply, hgrad_uBar p]
  have hmc_uBar : ∀ p : EuclideanSpace ℝ (Fin n),
      graphMeanCurvature uBar p =
        (Real.sqrt 2)⁻¹ * graphMeanCurvature uM ((Real.sqrt 2)⁻¹ • p) := fun p ↦ by
    have hsm : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (Real.sqrt 2)⁻¹ • z)
        ((Real.sqrt 2)⁻¹ • ContinuousLinearMap.id ℝ _) p :=
      (hasFDerivAt_id p).const_smul (Real.sqrt 2)⁻¹
    have hfd2_uM : DifferentiableAt ℝ (fderiv ℝ uM) ((Real.sqrt 2)⁻¹ • p) :=
      (((huM_cd.of_le (by simp) : ContDiff ℝ 2 uM).fderiv_right (m := 1)
        (by decide)).differentiable (by simp)) _
    have hf2 : fderiv ℝ (fderiv ℝ uBar) p =
        (Real.sqrt 2)⁻¹ • fderiv ℝ (fderiv ℝ uM) ((Real.sqrt 2)⁻¹ • p) := by
      have hcomp2 := (hfd2_uM.hasFDerivAt.comp p hsm).congr_of_eventuallyEq
        (Eventually.of_forall hf1_uBar)
      rw [hcomp2.fderiv]
      ext v w; simp [smul_eq_mul]
    rw [graphMeanCurvature_eq_sum (huBar_cd.contDiffAt.of_le (by simp)),
      graphMeanCurvature_eq_sum (huM_cd.contDiffAt.of_le (by simp)),
      harea_uBar p, hgrad_uBar p, hf2]
    have hsum : (∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix (∇ uM ((Real.sqrt 2)⁻¹ • p)) i j *
          (((Real.sqrt 2)⁻¹ • fderiv ℝ (fderiv ℝ uM) ((Real.sqrt 2)⁻¹ • p))
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) =
        (Real.sqrt 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
          invGraphMetricMatrix (∇ uM ((Real.sqrt 2)⁻¹ • p)) i j *
            fderiv ℝ (fderiv ℝ uM) ((Real.sqrt 2)⁻¹ • p)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [smul_eq_mul]; ring
    rw [hsum]; ring
  have huBar_tr : IsEntireGraphicalTranslator TBar uBar := by
    rw [isEntireGraphicalTranslator_iff]
    refine ⟨hTBar_norm, huBar_cd, fun p ↦ ?_⟩
    let q := (Real.sqrt 2)⁻¹ • p
    obtain ⟨harea_q, hmc_q, hgrad_jn_q⟩ := rotatedBowl_gradient_area_and_meanCurvature hn hb q
    rw [hmc_uBar p, hmc_q, inner_graphUpwardNormal_eq_div_graphAreaElement, harea_uBar p, harea_q,
      hgrad_uBar p]
    have hhp_TBar : horizontalProj TBar =
        -EuclideanSpace.single (⟨n - 1, by omega⟩ : Fin n) (1 : ℝ) := by
      ext j
      simp [TBar, horizontalNegVelocity_def, horizontalProj_apply_coord, PiLp.single_apply,
        Fin.ext_iff]
    have hlast_TBar : TBar (Fin.last n) = 0 := by
      have hne : Fin.last n ≠ (⟨n - 1, by omega⟩ : Fin (n + 1)) := by
        intro h; have hv := congrArg Fin.val h; simp at hv; omega
      dsimp [TBar]
      rw [horizontalNegVelocity_def, PiLp.neg_apply, PiLp.single_apply]
      simp [hne]
    rw [hhp_TBar, hlast_TBar, add_zero, inner_neg_right, neg_neg,
      EuclideanSpace.inner_single_right, conj_trivial, one_mul, hgrad_jn_q]
    field_simp [hrt2_ne, graphAreaElement_ne_zero b _]
  have huBar_conv : ConvexOn ℝ Set.univ uBar := by
    refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩
    rw [huBar_eq_scale, huBar_eq_scale, huBar_eq_scale]
    have hlin : (Real.sqrt 2)⁻¹ • (a • x + c • y) =
        a • ((Real.sqrt 2)⁻¹ • x) + c • ((Real.sqrt 2)⁻¹ • y) := by
      rw [smul_add, smul_comm, smul_comm (Real.sqrt 2)⁻¹ c]
    rw [hlin]
    have h1 := huM_conv.2 (Set.mem_univ ((Real.sqrt 2)⁻¹ • x))
      (Set.mem_univ ((Real.sqrt 2)⁻¹ • y)) ha hc hac
    simp only [smul_eq_mul] at h1 ⊢
    nlinarith [hrt2_pos]
  have hHBar_pos : ∀ p : EuclideanSpace ℝ (Fin n), 0 < graphMeanCurvature uBar p := fun p ↦ by
    rw [hmc_uBar p]
    exact mul_pos (inv_pos.mpr hrt2_pos) (hHM_pos _)
  have hentBar_eq : hypersurfaceEntropy (Set.range (graphImmersion uBar)) =
      ENNReal.ofReal (MeasureTheory.sphereEntropy 1) := by
    rw [← hsmul_img, hypersurfaceEntropy_smul hrt2_pos, hentM_eq]
  have hentBar_lt : hypersurfaceEntropy (Set.range (graphImmersion uBar)) < 2 := by
    rw [← hsmul_img, hypersurfaceEntropy_smul hrt2_pos]
    exact hentM_lt
  have hnot_affBar : ¬ IsAffineGraphFun uBar := by
    rw [isAffineGraphFun_iff]
    rintro ⟨a, c, haff⟩
    apply hnot_affM
    rw [isAffineGraphFun_iff]
    refine ⟨(Real.sqrt 2)⁻¹ * a, c, fun q ↦ ?_⟩
    have hq : uBar (Real.sqrt 2 • q) = Real.sqrt 2 * uM q := by
      rw [huBar_eq_scale, smul_smul, inv_mul_cancel₀ hrt2_ne, one_smul]
    have haff_q := haff (Real.sqrt 2 • q)
    rw [hq, real_inner_smul_right] at haff_q
    have hmul := congrArg (fun z ↦ (Real.sqrt 2)⁻¹ * z) haff_q
    field_simp [hrt2_ne] at hmul ⊢
    linarith
  have hnot_growth : ¬ (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ q : EuclideanSpace ℝ (Fin n),
        |uBar q| ≤ C₁ + C₂ * Real.sqrt |⟪q, horizontalProj TBar⟫_ℝ|) := by
    rintro ⟨C₁, _, _, _, hgr⟩
    let jn : Fin n := ⟨n - 1, by omega⟩
    have hhp_TBar : horizontalProj TBar = -EuclideanSpace.single jn (1 : ℝ) := by
      ext j
      simp [TBar, horizontalNegVelocity_def, horizontalProj_apply_coord, PiLp.single_apply,
        Fin.ext_iff, jn]
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    rcases (isStandardBowlSoliton2D_iff.mp hb).2.2.2.2 with ⟨cb, hcb_pos, Cb, hb_lb⟩
    let S : ℝ := Real.sqrt (2 * (|Cb| + C₁ + 1) / cb) + 1
    have hpe₀ : cylindricalCoordProj (by omega : 2 ≤ n) (S • e₀) =
        S • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      ext m; fin_cases m <;> simp [e₀, PiLp.single_apply, Fin.ext_iff]
    have hin_zero : ⟪S • e₀, horizontalProj TBar⟫_ℝ = 0 := by
      have hne : jn ≠ ⟨0, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; simp [jn] at hv; omega
      rw [hhp_TBar, inner_neg_right, real_inner_smul_left, EuclideanSpace.inner_single_right,
        conj_trivial, one_mul]
      change -(S * (EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)) jn) = 0
      rw [PiLp.single_apply, ite_eq_right hne, mul_zero, neg_zero]
    have hjn_zero : (S • e₀) jn = 0 := by
      have hne : jn ≠ ⟨0, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; simp [jn] at hv; omega
      rw [PiLp.smul_apply, smul_eq_mul]
      change S * (EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)) jn = 0
      rw [PiLp.single_apply, ite_eq_right hne, mul_zero]
    have hgr_S := hgr (S • e₀)
    rw [hin_zero, abs_zero, Real.sqrt_zero, mul_zero, add_zero] at hgr_S
    have huBar_S : uBar (S • e₀) =
        2 * b (((Real.sqrt 2)⁻¹ * S) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
      dsimp [uBar]
      rw [rescaledHorizontalBowlTranslatorFun_apply, hjn_zero, zero_add, hpe₀, smul_smul]
    have hlb_S := hb_lb (((Real.sqrt 2)⁻¹ * S) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have hnorm_S : ‖((Real.sqrt 2)⁻¹ * S) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ^ 2 =
        S ^ 2 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity),
        show ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 by simp, mul_one, mul_pow, inv_pow,
        Real.sq_sqrt zero_le_two, div_eq_inv_mul]
    rw [hnorm_S] at hlb_S
    have hS_sq : 2 * (|Cb| + C₁ + 1) / cb < S ^ 2 := by
      have hlt : Real.sqrt (2 * (|Cb| + C₁ + 1) / cb) < S := by dsimp [S]; linarith
      have hsq := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have hcbS : 2 * (|Cb| + C₁ + 1) < cb * S ^ 2 := by
      have h := (div_lt_iff₀ hcb_pos).mp hS_sq
      linarith
    have hmul_div : cb * (S ^ 2 / 2) = cb * S ^ 2 / 2 :=
      (mul_div_assoc cb (S ^ 2) 2).symm
    rw [hmul_div] at hlb_S
    have huBar_gt : C₁ + 2 < uBar (S • e₀) := by
      linarith [huBar_S, hlb_S, hcbS, le_abs_self Cb]
    have habs_le : uBar (S • e₀) ≤ |uBar (S • e₀)| := le_abs_self _
    linarith
  exact ⟨hsmul_img, hperp, huBar_tr, huBar_conv, hHBar_pos, hentBar_eq, hentBar_lt,
    hnot_affBar, hnot_growth⟩

end Section6Counterexamples

end Papers.arxiv_2210_03707

end
