module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Tang, Yue Zhou, "Equivalence and
   automorphism groups of two families of maximum scattered linear sets", arXiv:2212.13037,
   https://arxiv.org/abs/2212.13037, DOI: https://doi.org/10.1360/SSM-2022-0073. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_13037.CMMZFamily

/-!
# Section 3 Automorphism Group of the CMMZ Linear Set (`th:Aut`)

Formalization of Theorem `th:Aut` (`main.tex` lines 392--660) of Wei Tang and Yue Zhou,
*Equivalence and automorphism groups of two families of maximum scattered linear sets*
(`arXiv:2212.13037`), determining both the full stabilizer `linearSetAutGroup E (cmmzMap F hn θ)`
inside $\mathrm{P\Gamma L}(2, q^6)$ and the relative stabilizer
`galLinearSetAutGroup F E (cmmzMap F hn θ)` inside
$\mathrm{PGL}(2, q^6) \rtimes \mathrm{Gal}(\mathbb{F}_{q^6}/\mathbb{F}_q)$.

## Main declarations

* `Papers.arxiv_2212_13037.cmmz_autGroup_eq_union` and
  `Papers.arxiv_2212_13037.cmmz_galAutGroup_eq_union`: universal characterization
  $\mathrm{Aut}(L_f) = \mathcal{D} \cup \mathcal{C}$ for all odd prime powers $q$.
* `Papers.arxiv_2212_13037.cmmz_galAutGroup_eq_diag_of_mod_five`,
  `Papers.arxiv_2212_13037.cmmz_galAutGroup_eq_union_of_mod_five`: relative split on
  `Nat.card F % 5` (`∈ {1, 4}` vs `∈ {0, 2, 3}`).
* `Papers.arxiv_2212_13037.cmmz_autGroup_eq_diag_of_char_mod_five`,
  `Papers.arxiv_2212_13037.cmmz_autGroup_eq_union_of_char_mod_five`, and
  `Papers.arxiv_2212_13037.cmmz_antiDiag_nonempty_of_char_mod_five_two_three`: full
  $\mathrm{P\Gamma L}$ split on `ringChar F % 5` (`∈ {1, 4}` vs `∈ {0, 2, 3}`).

## Formalization Notes

* `th:Aut` (`main.tex` lines 392--660): the statement defines $\mathcal{D}, \mathcal{C}$ using
  full field automorphisms $\tau \in \mathrm{Aut}(\mathbb{F}_{q^6})$ while the proof (line 420)
  assumes $\tau \in \mathrm{Gal}(\mathbb{F}_{q^6}/\mathbb{F}_q)$, and splits on $q \bmod 5$.
  When `ringChar F % 5 ∈ {2, 3}` and `Nat.card F % 5 ∈ {1, 4}` (e.g. $q = 9$), the prime
  Frobenius $\tau(x) = x^p \notin \mathrm{Gal}(\mathbb{F}_{q^6}/\mathbb{F}_q)$ makes $\mathcal{C}$
  nonempty in $\mathrm{P\Gamma L}(2, q^6)$. Additionally, Case 2 line 561 writes
  $\theta^\tau = a^{q - q^3}$ instead of $(\theta^\tau)^q = a^{q - q^3}$ (which still yields
  $(\theta^{\tau q})^3 = 1$, a contradiction). Both the relative split on `Nat.card F % 5` and
  the full split on `ringChar F % 5` are proved faithfully here.

## Source correspondence

* `main.tex` lines 392--660: Theorem `th:Aut`.
-/

public section

namespace Papers.arxiv_2212_13037

open scoped BigOperators LinearAlgebra.Projectivization

/-! ### 1. Case 1 (`b = 0`): Diagonal Automorphisms $\mathcal{D}$ -/

section CaseOne

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]

private lemma sum_fin_six' {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : n = 6) (f : Fin n → α) :
    ∑ i : Fin n, f i =
      f ⟨0, by omega⟩ + (f ⟨1, by omega⟩ + (f ⟨2, by omega⟩ +
        (f ⟨3, by omega⟩ + (f ⟨4, by omega⟩ + f ⟨5, by omega⟩)))) := by
  subst hn
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_one]
  rfl

private lemma cmmz_case1_necessity (hn : Module.finrank F E = 6) (hodd : Odd (Nat.card F))
    {θ : E} (hθ : θ ^ 2 + θ = 1) {M : GL (Fin 2) E} (ha : M.val 0 0 = 1) (hb : M.val 0 1 = 0)
    (τ : RingAut E)
    (hact : pglAct (Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ⟩) ''
      qLinearSet E (cmmzMap F hn θ) = qLinearSet E (cmmzMap F hn θ)) :
    Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ⟩ ∈ cmmzDiagAutSet F θ := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  set q := Nat.card F
  set c := M.val 1 0
  set d := M.val 1 1
  set f := cmmzMap F hn θ
  set fbar := cmmzMap F hn (τ θ)
  have hconj : conjRingAut F τ f = fbar := conjRingAut_cmmzMap hn θ τ
  rw [pglAct_qLinearSet_eq_iff] at hact
  have hL : qLinearSet E f = qLinearSet E (c • (LinearMap.id : E →ₗ[F] E) + d • fbar) := by
    rw [qLinearSet_eq_iff_slopeSet_eq, ← hact.2]
    ext z
    simp only [Set.mem_ofPred_eq, mem_slopeSet_iff, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, smul_eq_mul, ha, hb, one_mul, zero_mul, add_zero, hconj]
    rfl
  have hc0 : c = 0 := by
    have h0 := coeff_zero_eq_of_qLinearSet_eq hL
    rw [qCoeffs_cmmzMap, qCoeffs_add_smul_id, qCoeffs_cmmzMap] at h0
    simpa using h0.symm
  have hk1 : θ ^ q = d ^ (q + 1) * (τ θ) ^ q := by
    have h1 := coeff_mul_frobenius_eq_of_qLinearSet_eq hL one_pos
      (by omega : 1 < Module.finrank F E)
    dsimp only [f, fbar] at h1
    simp only [qCoeffs_cmmzMap, qCoeffs_add_smul_id, hn] at h1
    norm_num at h1
    rw [h1]
    ring
  have hk3 : d ^ (q ^ 3 + 1) = 1 := by
    have h3 := coeff_mul_frobenius_eq_of_qLinearSet_eq hL (by omega : 0 < 3)
      (by omega : 3 < Module.finrank F E)
    dsimp only [f, fbar] at h3
    simp only [qCoeffs_cmmzMap, qCoeffs_add_smul_id, hn] at h3
    norm_num at h3
    rw [pow_succ']
    exact h3.symm
  have hτθ : (τ θ) ^ 2 + τ θ = 1 := by
    calc (τ θ) ^ 2 + τ θ = τ (θ ^ 2 + θ) := by simp
      _ = 1 := by rw [hθ, map_one]
  obtain ⟨hθ_eq, hd_pow⟩ := cmmz_eq_of_pow_mul_eq hodd hk3 hθ hτθ hk1
  refine ⟨d, τ, hd_pow, hθ_eq.symm, ?_⟩
  congr 1
  refine SemidirectProduct.ext (Units.ext ?_) rfl
  ext i j
  fin_cases i <;> fin_cases j
  · simp [ha]
  · simp [hb]
  · exact hc0
  · simp [d]

private lemma cmmz_case1_sufficiency (hn : Module.finrank F E = 6)
    {θ d : E} (hd : d ^ (Nat.card F + 1) = 1) (τ : RingAut E) (hτ : τ θ = θ) :
    pglAct (Matrix.mkProjectiveGammaLinear 2 E ⟨gl2Of 1 0 0 d (by
      rw [one_mul, zero_mul, sub_zero]
      intro h0
      rw [h0, zero_pow (Nat.succ_ne_zero _)] at hd
      exact zero_ne_one hd), τ⟩) ''
      qLinearSet E (cmmzMap F hn θ) = qLinearSet E (cmmzMap F hn θ) := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  set q := Nat.card F
  have hq1 : 1 ≤ q := Finite.card_pos
  have hd_q2 : d ^ (q ^ 2) = d := by
    have hdq : d ^ q = d⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [pow_succ] using hd)
    rw [sq, pow_mul, hdq, inv_pow, hdq, inv_inv]
  let K₂ := IntermediateField.frobeniusPow F E 2
  have hfinK₂ : Module.finrank F K₂ = 2 * 1 := by
    rw [mul_one]
    exact IntermediateField.finrank_frobeniusPow_of_dvd (by rw [hn]; decide)
  let d₀ : K₂ := ⟨d, IntermediateField.mem_frobeniusPow.mpr hd_q2⟩
  have hd₀ : d₀ ^ (q ^ 1 + 1) = 1 := Subtype.ext (by simpa [d₀, pow_one] using hd)
  obtain ⟨α₀, hα₀⟩ := (pow_add_one_eq_one_iff_exists_units_pow_sub_one (F := F) (E := K₂)
    one_pos hfinK₂ d₀).mp hd₀
  let α : E := ((α₀ : K₂) : E)
  have hα0 : α ≠ 0 := fun h ↦ α₀.ne_zero (Subtype.ext h)
  have hα_q2 : α ^ (q ^ 2) = α := IntermediateField.mem_frobeniusPow.mp (α₀ : K₂).2
  have hα_q3 : α ^ (q ^ 3) = α ^ q := by rw [pow_succ, pow_mul, hα_q2]
  have hα_q5 : α ^ (q ^ 5) = α ^ q := by
    rw [show (5 : ℕ) = 2 + 3 by norm_num, pow_add, pow_mul, hα_q2, hα_q3]
  have hα_sub : α ^ (q - 1) = d := by
    have h1 := congrArg (fun z : K₂ ↦ (z : E)) hα₀
    simpa [α, d₀, pow_one] using h1
  have hα_q : α ^ q = d * α := by
    calc α ^ q = α ^ (q - 1 + 1) := by rw [Nat.sub_add_cancel hq1]
      _ = α ^ (q - 1) * α := by rw [pow_succ]
      _ = d * α := by rw [hα_sub]
  have hf_mul : ∀ x : E, cmmzMap F hn θ (α * x) = d * α * cmmzMap F hn θ x := fun x ↦ by
    rw [cmmzMap_apply, cmmzMap_apply]
    change (α * x) ^ q + (α * x) ^ (q ^ 3) + θ * (α * x) ^ (q ^ 5) =
      d * α * (x ^ q + x ^ (q ^ 3) + θ * x ^ (q ^ 5))
    simp only [mul_pow, hα_q3, hα_q5, hα_q]
    ring
  have hconj : conjRingAut F τ (cmmzMap F hn θ) = cmmzMap F hn θ := by
    rw [conjRingAut_cmmzMap, hτ]
  rw [pglAct_qLinearSet_eq_iff]
  refine ⟨fun y hy0 ↦ ?_, ?_⟩
  · simpa [gl2Of_val_zero_zero, gl2Of_val_zero_one] using hy0
  · ext z
    simp only [Set.mem_ofPred_eq, gl2Of_val_zero_zero, gl2Of_val_zero_one,
      gl2Of_val_one_zero, gl2Of_val_one_one, one_mul, zero_mul, add_zero, zero_add, hconj,
      mem_slopeSet_iff]
    constructor
    · rintro ⟨y, hy0, rfl⟩
      refine ⟨α * y, mul_ne_zero hα0 hy0, ?_⟩
      rw [hf_mul y]
      field_simp [hα0, hy0]
    · rintro ⟨x, hx0, rfl⟩
      refine ⟨α⁻¹ * x, mul_ne_zero (inv_ne_zero hα0) hx0, ?_⟩
      have hmul : α * (α⁻¹ * x) = x := by rw [← mul_assoc, mul_inv_cancel₀ hα0, one_mul]
      have hfx := hf_mul (α⁻¹ * x)
      rw [hmul] at hfx
      rw [hfx]
      field_simp [hα0, hx0]

end CaseOne

/-! ### 2. Case 2 (`b ≠ 0`): Claims `a = 0`, `d = 0`, Necessity, and Sufficiency -/

section CaseTwo

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]

private lemma cmmz_case2_a_eq_zero (hn : Module.finrank F E = 6) (hodd : Odd (Nat.card F))
    {θ : E} (hθ : θ ^ 2 + θ = 1) {M : GL (Fin 2) E} (hb : M.val 0 1 = 1) (τ : RingAut E)
    (hact : pglAct (Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ⟩) ''
      qLinearSet E (cmmzMap F hn θ) = qLinearSet E (cmmzMap F hn θ)) :
    M.val 0 0 = 0 := by
  by_contra ha0
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  set q := Nat.card F
  set a := M.val 0 0
  set c := M.val 1 0
  set d := M.val 1 1
  set f := cmmzMap F hn θ
  set θ' := τ θ
  set fbar := cmmzMap F hn θ'
  have hconj : conjRingAut F τ f = fbar := conjRingAut_cmmzMap hn θ τ
  have hθ' : θ' ^ 2 + θ' = 1 := by
    calc θ' ^ 2 + θ' = τ (θ ^ 2 + θ) := by simp [θ']
      _ = 1 := by rw [hθ, map_one]
  have hθ'_q2 : θ' ^ (q ^ 2) = θ' :=
    IntermediateField.mem_frobeniusPow.mp (mem_frobeniusPow_two_of_sq_add_eq_one hodd hθ')
  have hθ'_q4 : θ' ^ (q ^ 4) = θ' := by
    calc θ' ^ (q ^ 4) = (θ' ^ (q ^ 2)) ^ (q ^ 2) := by rw [← pow_mul, ← pow_add]
      _ = θ' := by rw [hθ'_q2, hθ'_q2]
  have hdet : c - a * d ≠ 0 := by
    have h0 := gl2_det_ne_zero M
    rw [hb, one_mul] at h0
    intro hc; apply h0; linear_combination -hc
  rw [pglAct_qLinearSet_eq_iff] at hact
  have hdenom : ∀ y : E, y ≠ 0 → a * y + fbar y ≠ 0 := fun y hy0 ↦ by
    simpa [hb, hconj] using hact.1 y hy0
  let L_sc : E →ₗ[F] E := (c - a * d)⁻¹ • (a • (LinearMap.id : E →ₗ[F] E) + fbar)
  have hL_inj : Function.Injective L_sc := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    simp only [L_sc, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, smul_eq_mul,
      mul_eq_zero, inv_eq_zero] at hx
    exact hdenom x hx0 (hx.resolve_left hdet)
  let L_eq : E ≃ₗ[F] E :=
    LinearEquiv.ofBijective L_sc ((Finite.injective_iff_bijective).mp hL_inj)
  let h : E →ₗ[F] E := L_eq.symm.toLinearMap
  have h_eq : ∀ y : E, a * h y + fbar (h y) = (c - a * d) * y := fun y ↦ by
    have hLy : L_sc (h y) = y := L_eq.apply_symm_apply y
    simp only [L_sc, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
      smul_eq_mul] at hLy
    calc a * h y + fbar (h y) = (c - a * d) * ((c - a * d)⁻¹ * (a * h y + fbar (h y))) := by
          rw [← mul_assoc, mul_inv_cancel₀ hdet, one_mul]
      _ = (c - a * d) * y := by rw [hLy]
  have hslope_eq : qLinearSet E f = qLinearSet E (d • (LinearMap.id : E →ₗ[F] E) + h) := by
    have ha_eq : M.val 0 0 = a := rfl
    have hc_eq : M.val 1 0 = c := rfl
    have hd_eq : M.val 1 1 = d := rfl
    rw [qLinearSet_eq_iff_slopeSet_eq, ← hact.2]
    ext z
    simp only [Set.mem_ofPred_eq, hb, one_mul, hconj, ha_eq, hc_eq, hd_eq, mem_slopeSet_iff,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    constructor
    · rintro ⟨x, hx0, rfl⟩
      have hy0 : L_sc x ≠ 0 := fun hz ↦ hx0 (hL_inj (hz.trans (map_zero L_sc).symm))
      refine ⟨L_sc x, hy0, ?_⟩
      have hhx : h (L_sc x) = x := L_eq.symm_apply_apply x
      have hden0 : a * x + fbar x ≠ 0 := hdenom x hx0
      have hsc : L_sc x = (c - a * d)⁻¹ * (a * x + fbar x) := rfl
      rw [hhx, div_eq_div_iff hy0 hden0, hsc]
      calc (d * ((c - a * d)⁻¹ * (a * x + fbar x)) + x) * (a * x + fbar x)
          = (d * (c - a * d)⁻¹ * (a * x + fbar x) +
              (c - a * d) * (c - a * d)⁻¹ * x) * (a * x + fbar x) := by
                rw [mul_inv_cancel₀ hdet]; ring
        _ = (c * x + d * fbar x) * ((c - a * d)⁻¹ * (a * x + fbar x)) := by ring
    · rintro ⟨y, hy0, rfl⟩
      have hx0 : h y ≠ 0 := fun hz ↦ hy0 (L_eq.symm.injective (hz.trans (map_zero L_eq.symm).symm))
      refine ⟨h y, hx0, ?_⟩
      have hden0 : a * h y + fbar (h y) ≠ 0 := hdenom (h y) hx0
      have hy_val : (c - a * d) * y = a * h y + fbar (h y) := (h_eq y).symm
      rw [div_eq_div_iff hden0 hy0]
      linear_combination h y * hy_val
  let r : Fin (Module.finrank F E) → E := qCoeffs F h
  have hr_eq : ∀ i : Fin (Module.finrank F E),
      qCoeffs F (d • (LinearMap.id : E →ₗ[F] E) + h) i = (if i.1 = 0 then d else 0) + r i := by
    intro i
    have hsm := congrFun (qCoeffs_add_smul_id d 1 h) i
    simpa [r] using hsm
  have hr15 : r ⟨1, by omega⟩ * r ⟨5, by omega⟩ ^ q = θ ^ q := by
    have h1 := coeff_mul_frobenius_eq_of_qLinearSet_eq hslope_eq one_pos
      (by omega : 1 < Module.finrank F E)
    dsimp only [f] at h1
    simp only [qCoeffs_cmmzMap, hr_eq, hn] at h1
    norm_num at h1
    exact h1.symm
  have hr1_ne0 : r ⟨1, by omega⟩ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hr15
    exact pow_ne_zero q (ne_zero_of_sq_add_eq_one hθ) hr15.symm
  have hr5_ne0 : r ⟨5, by omega⟩ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (Finite.card_pos (α := F)).ne', mul_zero] at hr15
    exact pow_ne_zero q (ne_zero_of_sq_add_eq_one hθ) hr15.symm
  have hr24_mul : r ⟨2, by omega⟩ * r ⟨4, by omega⟩ ^ (q ^ 2) = 0 := by
    have h2 := coeff_mul_frobenius_eq_of_qLinearSet_eq hslope_eq (by omega : 0 < 2)
      (by omega : 2 < Module.finrank F E)
    dsimp only [f] at h2
    simp only [qCoeffs_cmmzMap, hr_eq, hn] at h2
    norm_num at h2
    rcases h2 with hr2 | ⟨hr4, _⟩
    · rw [hr2, zero_mul]
    · rw [hr4, zero_pow (pow_ne_zero 2 Finite.card_pos.ne'), mul_zero]
  have htrip : r ⟨1, by omega⟩ ^ (q + 1) * r ⟨4, by omega⟩ ^ (q ^ 2) +
      r ⟨2, by omega⟩ * r ⟨5, by omega⟩ ^ (q ^ 2 + q) = 0 := by
    have h3 := coeff_triple_eq_of_qLinearSet_eq hslope_eq (le_refl 2)
      (by omega : 2 < Module.finrank F E)
    dsimp only [f] at h3
    simp only [qCoeffs_cmmzMap, hr_eq, hn] at h3
    norm_num at h3
    rw [zero_pow (pow_ne_zero 2 Finite.card_pos.ne')] at h3
    change 0 = r ⟨1, by omega⟩ * r ⟨1, by omega⟩ ^ q * r ⟨4, by omega⟩ ^ (q ^ 2) +
      r ⟨2, by omega⟩ * r ⟨5, by omega⟩ ^ q * r ⟨5, by omega⟩ ^ (q ^ 2) at h3
    have hpow_1q : r ⟨1, by omega⟩ * r ⟨1, by omega⟩ ^ q = r ⟨1, by omega⟩ ^ (q + 1) := by
      rw [mul_comm, ← pow_succ]
    have hpow_5q : r ⟨5, by omega⟩ ^ q * r ⟨5, by omega⟩ ^ (q ^ 2) =
        r ⟨5, by omega⟩ ^ (q ^ 2 + q) := by
      rw [mul_comm, ← pow_add]
    rw [← hpow_1q, ← hpow_5q]
    linear_combination -h3
  have hr24 : r ⟨2, by omega⟩ = 0 ∧ r ⟨4, by omega⟩ = 0 := by
    have hq2nz : q ^ 2 ≠ 0 := pow_ne_zero 2 (Finite.card_pos (α := F)).ne'
    rcases mul_eq_zero.mp hr24_mul with hr2 | hr4p
    · refine ⟨hr2, ?_⟩
      rw [hr2, zero_mul, add_zero] at htrip
      exact (pow_eq_zero_iff hq2nz).mp
        ((mul_eq_zero.mp htrip).resolve_left (pow_ne_zero _ hr1_ne0))
    · have hr4 : r ⟨4, by omega⟩ = 0 := (pow_eq_zero_iff hq2nz).mp hr4p
      refine ⟨?_, hr4⟩
      rw [hr4, zero_pow hq2nz, mul_zero, zero_add] at htrip
      exact (mul_eq_zero.mp htrip).resolve_right (pow_ne_zero _ hr5_ne0)
  have hqpow_add : ∀ (t : ℕ) (u v : E), (u + v) ^ (q ^ t) = u ^ (q ^ t) + v ^ (q ^ t) :=
    fun t u v ↦ by
      rw [← Projectivization.qFrob_pow_apply F E t, map_add,
        Projectivization.qFrob_pow_apply, Projectivization.qFrob_pow_apply]
  have hy_frob : ∀ (z : E) (i j : ℕ), (z ^ (q ^ i)) ^ (q ^ j) = z ^ (q ^ ((i + j) % 6)) :=
    fun z i j ↦ by
      rw [← pow_mul, ← pow_add, ← hn]; exact pow_natCard_pow_mod (F := F) (i + j) z
  have hy_frob1_l : ∀ (z : E) (j : ℕ), (z ^ q) ^ (q ^ j) = z ^ (q ^ ((1 + j) % 6)) := by
    intro z j; rw [← pow_mul, ← pow_succ', ← hn, Nat.add_comm j 1]
    exact pow_natCard_pow_mod (F := F) (1 + j) z
  set r₀ := r ⟨0, by omega⟩
  set r₁ := r ⟨1, by omega⟩
  set r₃ := r ⟨3, by omega⟩
  set r₅ := r ⟨5, by omega⟩
  let cP : Fin (Module.finrank F E) → E := fun i ↦
    if i.1 = 0 then a * r₀ + r₅ ^ q + r₃ ^ (q ^ 3) + θ' * r₁ ^ (q ^ 5)
    else if i.1 = 1 then a * r₁ + r₀ ^ q
    else if i.1 = 2 then r₁ ^ q + r₅ ^ (q ^ 3) + θ' * r₃ ^ (q ^ 5)
    else if i.1 = 3 then a * r₃ + r₀ ^ (q ^ 3)
    else if i.1 = 4 then r₃ ^ q + r₁ ^ (q ^ 3) + θ' * r₅ ^ (q ^ 5)
    else if i.1 = 5 then a * r₅ + θ' * r₀ ^ (q ^ 5) else 0
  let cQ : Fin (Module.finrank F E) → E := fun i ↦ if i.1 = 0 then c - a * d else 0
  have hcPQ : cP = cQ := by
    apply qPolyEval_injective F
    ext y
    have hy_frob1_r : ∀ (z : E) (i : ℕ), (z ^ (q ^ i)) ^ q = z ^ (q ^ ((i + 1) % 6)) := by
      intro z i; rw [← pow_mul, ← pow_succ, ← hn]; exact pow_natCard_pow_mod (F := F) (i + 1) z
    have hy_frob1_1 : ∀ z : E, (z ^ q) ^ q = z ^ (q ^ 2) := fun z ↦ by rw [← pow_mul, ← sq]
    have hq_add : ∀ u v : E, (u + v) ^ q = u ^ q + v ^ q := fun u v ↦ by
      simpa only [pow_one] using hqpow_add 1 u v
    have hhy : h y = r₀ * y + r₁ * y ^ q + r₃ * y ^ (q ^ 3) + r₅ * y ^ (q ^ 5) := by
      have hq := DFunLike.congr_fun (qPolyEval_qCoeffs F h) y
      rw [← hq, qPolyEval_apply, sum_fin_six' hn]
      change r₀ * y ^ (q ^ 0) + (r₁ * y ^ (q ^ 1) + (r ⟨2, by omega⟩ * y ^ (q ^ 2) +
        (r₃ * y ^ (q ^ 3) + (r ⟨4, by omega⟩ * y ^ (q ^ 4) + r₅ * y ^ (q ^ 5))))) = _
      rw [hr24.1, hr24.2]
      simp [pow_zero, pow_one]
      ring
    have hP_lhs : qPolyEval F cP y =
        (a * r₀ + r₅ ^ q + r₃ ^ (q ^ 3) + θ' * r₁ ^ (q ^ 5)) * y +
          ((a * r₁ + r₀ ^ q) * y ^ q +
            ((r₁ ^ q + r₅ ^ (q ^ 3) + θ' * r₃ ^ (q ^ 5)) * y ^ (q ^ 2) +
              ((a * r₃ + r₀ ^ (q ^ 3)) * y ^ (q ^ 3) +
                ((r₃ ^ q + r₁ ^ (q ^ 3) + θ' * r₅ ^ (q ^ 5)) * y ^ (q ^ 4) +
                  (a * r₅ + θ' * r₀ ^ (q ^ 5)) * y ^ (q ^ 5))))) := by
      rw [qPolyEval_apply, sum_fin_six' hn]
      dsimp only [cP]
      norm_num
      rfl
    have hP : qPolyEval F cP y = a * h y + fbar (h y) := by
      have hfbar : fbar (h y) = (h y) ^ q + (h y) ^ (q ^ 3) + θ' * (h y) ^ (q ^ 5) :=
        cmmzMap_apply hn θ' (h y)
      rw [hP_lhs, hfbar, hhy]
      simp only [hq_add, hqpow_add 3, hqpow_add 5, mul_pow, hy_frob1_1, hy_frob1_r _ 3,
        hy_frob1_r _ 5, hy_frob1_l _ 3, hy_frob _ 3 3, hy_frob _ 5 3, hy_frob1_l _ 5,
        hy_frob _ 3 5, hy_frob _ 5 5]
      norm_num
      ring
    have hQ : qPolyEval F cQ y = (c - a * d) * y := by
      rw [qPolyEval_apply, sum_fin_six' hn]
      dsimp only [cQ]
      norm_num
    rw [hP, hQ, h_eq y]
  have e1 := congrFun hcPQ ⟨1, by omega⟩
  have e2 := congrFun hcPQ ⟨2, by omega⟩
  have e3 := congrFun hcPQ ⟨3, by omega⟩
  have e4 := congrFun hcPQ ⟨4, by omega⟩
  have e5 := congrFun hcPQ ⟨5, by omega⟩
  dsimp only [cP, cQ] at e1 e2 e3 e4 e5
  norm_num at e1 e2 e3 e4 e5
  have hr0_ne0 : r₀ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow Finite.card_pos.ne', add_zero] at e1
    exact hr1_ne0 ((mul_eq_zero.mp e1).resolve_left ha0)
  have e2' : r₁ ^ (q ^ 5) + r₅ ^ q + θ' * r₃ ^ (q ^ 3) = 0 := by
    have hp := congrArg (· ^ (q ^ 4)) e2
    rw [zero_pow (pow_ne_zero 4 Finite.card_pos.ne'), hqpow_add 4, hqpow_add 4, mul_pow,
      hy_frob1_l r₁ 4, hy_frob r₅ 3 4, hy_frob r₃ 5 4, hθ'_q4] at hp
    simpa using hp
  have e4' : r₃ ^ (q ^ 3) + r₁ ^ (q ^ 5) + θ' * r₅ ^ q = 0 := by
    have hp := congrArg (· ^ (q ^ 2)) e4
    rw [zero_pow (pow_ne_zero 2 Finite.card_pos.ne'), hqpow_add 2, hqpow_add 2, mul_pow,
      hy_frob1_l r₃ 2, hy_frob r₁ 3 2, hy_frob r₅ 5 2, hθ'_q2] at hp
    simpa using hp
  have hr35 : r₃ ^ (q ^ 3) = r₅ ^ q := by
    have hfac : (r₃ ^ (q ^ 3) - r₅ ^ q) * (1 - θ') = 0 := by linear_combination e4' - e2'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right
      (sub_ne_zero.mpr (ne_one_of_sq_add_eq_one hθ').symm))
  have hr0_6 : r₀ ^ (q ^ 6) = r₀ := by simpa [hn] using pow_natCard_pow_finrank (F := F) r₀
  have hneg_q3 : (-r₀ ^ (q ^ 3)) ^ (q ^ 3) = -r₀ := by
    rw [Odd.neg_pow (hodd.pow), ← pow_mul, ← pow_add, show 3 + 3 = 6 by norm_num, hr0_6]
  have hneg_q1 : (-(θ' * r₀ ^ (q ^ 5))) ^ q = -(θ' ^ q * r₀) := by
    rw [Odd.neg_pow hodd, mul_pow, ← pow_mul, ← pow_succ, hr0_6]
  have ha3 : a ^ (q ^ 3) * r₃ ^ (q ^ 3) = -r₀ := by
    rw [← mul_pow, show a * r₃ = -(r₀ ^ (q ^ 3)) by linear_combination e3, hneg_q3]
  have ha5 : a ^ q * r₅ ^ q = -(θ' ^ q * r₀) := by
    rw [← mul_pow, show a * r₅ = -(θ' * r₀ ^ (q ^ 5)) by linear_combination e5, hneg_q1]
  have hθa : θ' ^ q * a ^ (q ^ 3) = a ^ q := by
    have hmul : θ' ^ q * r₀ * a ^ (q ^ 3) = r₀ * a ^ q := by
      calc θ' ^ q * r₀ * a ^ (q ^ 3)
          = (-(a ^ q * r₅ ^ q)) * a ^ (q ^ 3) := by linear_combination a ^ (q ^ 3) * ha5
        _ = -a ^ q * (a ^ (q ^ 3) * r₃ ^ (q ^ 3)) := by rw [hr35]; ring
        _ = r₀ * a ^ q := by rw [ha3]; ring
    apply mul_left_cancel₀ hr0_ne0
    linear_combination hmul
  have ha_norm : (a ^ (q ^ 3)) ^ (1 + q ^ 2 + q ^ 4) = (a ^ q) ^ (1 + q ^ 2 + q ^ 4) := by
    have ha_mod7 : a ^ (q ^ 7) = a ^ q := by simpa [hn] using pow_natCard_pow_mod (F := F) 7 a
    rw [← pow_mul, ← pow_mul,
      show q ^ 3 * (1 + q ^ 2 + q ^ 4) = q ^ 3 + q ^ 5 + q ^ 7 by ring,
      show q * (1 + q ^ 2 + q ^ 4) = q + q ^ 3 + q ^ 5 by ring,
      pow_add, pow_add, pow_add, pow_add, ha_mod7]
    ring
  have hθ'_q_q2 : (θ' ^ q) ^ (q ^ 2) = θ' ^ q := by
    rw [← pow_mul, mul_comm q (q ^ 2), pow_mul, hθ'_q2]
  have hθ'_q_q4 : (θ' ^ q) ^ (q ^ 4) = θ' ^ q := by
    rw [← pow_mul, mul_comm q (q ^ 4), pow_mul, hθ'_q4]
  have hθ_cube : (θ' ^ q) ^ 3 = 1 := by
    have hp := congrArg (· ^ (1 + q ^ 2 + q ^ 4)) hθa
    rw [mul_pow, ha_norm] at hp
    have hcanc : (θ' ^ q) ^ (1 + q ^ 2 + q ^ 4) = 1 :=
      mul_right_cancel₀ (pow_ne_zero _ (pow_ne_zero q ha0)) (hp.trans (one_mul _).symm)
    have hpow3 : (θ' ^ q) ^ (1 + q ^ 2 + q ^ 4) = (θ' ^ q) ^ 3 := by
      rw [pow_add, pow_add, pow_one, hθ'_q_q2, hθ'_q_q4]
      ring
    exact hpow3.symm.trans hcanc
  have hθ'_q_sq : (θ' ^ q) ^ 2 + θ' ^ q = 1 := by
    rw [← pow_mul, mul_comm q 2, pow_mul, ← Projectivization.qFrob_apply F E (θ' ^ 2),
      ← Projectivization.qFrob_apply F E θ', ← map_add, hθ', map_one]
  have h2E : (2 : E) ≠ 0 := fun h2 ↦
    odd_natCard_iff_two_ne_zero.mp hodd ((algebraMap F E).injective (by rw [map_ofNat, map_zero,
      h2]))
  have h1 : θ' ^ q = 1 := by
    apply mul_left_cancel₀ h2E
    linear_combination hθ_cube - (θ' ^ q - 1) * hθ'_q_sq
  exact ne_one_of_sq_add_eq_one hθ'_q_sq h1

private lemma cmmz_case2_d_eq_zero (hn : Module.finrank F E = 6) (hodd : Odd (Nat.card F))
    {θ : E} (hθ : θ ^ 2 + θ = 1) {M : GL (Fin 2) E} (hb : M.val 0 1 = 1) (τ : RingAut E)
    (hact : pglAct (Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ⟩) ''
      qLinearSet E (cmmzMap F hn θ) = qLinearSet E (cmmzMap F hn θ)) :
    M.val 1 1 = 0 := by
  have ha0 : M.val 0 0 = 0 := cmmz_case2_a_eq_zero hn hodd hθ hb τ hact
  set c := M.val 1 0
  set d := M.val 1 1
  have hc0 : c ≠ 0 := by
    have hdet := gl2_det_ne_zero M
    rw [ha0, hb, zero_mul, one_mul, zero_sub, neg_ne_zero] at hdet
    exact hdet
  let M₁ : GL (Fin 2) E := gl2Of (-τ.symm d) 1 (τ.symm c) 0 (by
    rw [mul_zero, one_mul, zero_sub, neg_ne_zero]
    exact fun h0 ↦ hc0 (by simpa using congrArg τ h0))
  let g := Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ⟩
  let g₁ := Matrix.mkProjectiveGammaLinear 2 E ⟨M₁, τ.symm⟩
  have hcomp : ∀ P : ℙ E (Fin 2 → E), pglAct g (pglAct g₁ P) = P := by
    intro P
    induction P using Projectivization.ind with | h v hv =>
    rw [pglAct_mk_pt, pglAct_mk_pt, Projectivization.mk_eq_mk_iff']
    refine ⟨Units.mk0 c hc0, ?_⟩
    have hv' : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv', gammaLinear_smul_vec2, gammaLinear_smul_vec2]
    ext i
    fin_cases i <;> simp [M₁, ha0, hb, c, d, map_neg, τ.apply_symm_apply]
    ring
  have hact₁ : pglAct g₁ '' qLinearSet E (cmmzMap F hn θ) = qLinearSet E (cmmzMap F hn θ) := by
    ext P
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      have hQ' : pglAct g (pglAct g₁ Q) ∈ qLinearSet E (cmmzMap F hn θ) := by rwa [hcomp Q]
      rw [← hact] at hQ'
      obtain ⟨R, hR, hRg⟩ := hQ'
      exact (pglAct g).injective hRg ▸ hR
    · intro hP
      have hPg : pglAct g P ∈ qLinearSet E (cmmzMap F hn θ) :=
        hact ▸ Set.mem_image_of_mem _ hP
      refine ⟨pglAct g P, hPg, ?_⟩
      apply (pglAct g).injective
      rw [hcomp (pglAct g P)]
  have h00 := cmmz_case2_a_eq_zero hn hodd hθ (by simp [M₁]) τ.symm hact₁
  simp only [M₁, gl2Of_val_zero_zero, neg_eq_zero] at h00
  exact τ.symm.injective (h00.trans (map_zero τ.symm).symm)

private lemma cmmz_case2_pglAct_eq_smul_inv (hn : Module.finrank F E = 6) (hodd : Odd (Nat.card F))
    {θ : E} (hθ : θ ^ 2 + θ = 1) (c : E) (hc : c ≠ 0) (τ : RingAut E) :
    pglAct (Matrix.mkProjectiveGammaLinear 2 E ⟨gl2Of 0 1 c 0 (by simpa using hc), τ⟩) ''
        qLinearSet E (cmmzMap F hn θ) =
      qLinearSet E (c • cmmzInvMap F hn (τ θ)) := by
  have hθ' : (τ θ) ^ 2 + τ θ = 1 := by
    calc (τ θ) ^ 2 + τ θ = τ (θ ^ 2 + θ) := by simp
      _ = 1 := by rw [hθ, map_one]
  let fbar := cmmzMap F hn (τ θ)
  let h := cmmzInvMap F hn (τ θ)
  rw [pglAct_qLinearSet_eq_iff]
  refine ⟨fun y hy0 ↦ ?_, ?_⟩
  · simp only [gl2Of_val_zero_zero, gl2Of_val_zero_one, zero_mul, one_mul, zero_add,
      conjRingAut_cmmzMap]
    exact cmmzMap_ne_zero_of_ne_zero hn hodd hθ' hy0
  · ext z
    simp only [Set.mem_ofPred_eq, gl2Of_val_zero_zero, gl2Of_val_zero_one, gl2Of_val_one_zero,
      gl2Of_val_one_one, zero_mul, one_mul, add_zero, zero_add, conjRingAut_cmmzMap,
      mem_slopeSet_iff, LinearMap.smul_apply, smul_eq_mul]
    constructor
    · rintro ⟨y, hy0, rfl⟩
      refine ⟨fbar y, cmmzMap_ne_zero_of_ne_zero hn hodd hθ' hy0, ?_⟩
      change (c * h (fbar y)) / fbar y = (c * y) / fbar y
      rw [cmmzInvMap_comp_cmmzMap hn hodd hθ']
    · rintro ⟨w, hw0, rfl⟩
      refine ⟨h w, fun hz ↦ hw0 ?_, ?_⟩
      · have := congrArg fbar hz
        rwa [cmmzMap_comp_cmmzInvMap hn hodd hθ', map_zero] at this
      · change (c * h w) / fbar (h w) = (c * h w) / w
        rw [cmmzMap_comp_cmmzInvMap hn hodd hθ']

private lemma cmmz_case2_necessity (hn : Module.finrank F E = 6) (hodd : Odd (Nat.card F))
    {θ : E} (hθ : θ ^ 2 + θ = 1) {M : GL (Fin 2) E} (hb : M.val 0 1 = 1) (τ : RingAut E)
    (hact : pglAct (Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ⟩) ''
      qLinearSet E (cmmzMap F hn θ) = qLinearSet E (cmmzMap F hn θ)) :
    Matrix.mkProjectiveGammaLinear 2 E ⟨M, τ⟩ ∈ cmmzAntiDiagAutSet F θ := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have ha0 : M.val 0 0 = 0 := cmmz_case2_a_eq_zero hn hodd hθ hb τ hact
  have hd0 : M.val 1 1 = 0 := cmmz_case2_d_eq_zero hn hodd hθ hb τ hact
  set c := M.val 1 0
  have hc0 : c ≠ 0 := by
    have hdet := gl2_det_ne_zero M
    rw [ha0, hb, zero_mul, one_mul, zero_sub, neg_ne_zero] at hdet
    exact hdet
  have hM : M = gl2Of 0 1 c 0 (by simpa using hc0) :=
    Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [ha0, hb, hd0, c])
  rw [hM, cmmz_case2_pglAct_eq_smul_inv hn hodd hθ c hc0 τ] at hact
  have hL : qLinearSet E (cmmzMap F hn θ) = qLinearSet E (c • cmmzInvMap F hn (τ θ)) := hact.symm
  set q := Nat.card F
  have hk1 : θ ^ q = c ^ (q + 1) * (-1 - τ θ) ^ q := by
    have h1 := coeff_mul_frobenius_eq_of_qLinearSet_eq hL one_pos
      (by omega : 1 < Module.finrank F E)
    dsimp only at h1
    simp only [qCoeffs_cmmzMap, qCoeffs_smul_eq, qCoeffs_cmmzInvMap, hn] at h1
    norm_num at h1
    have hpow_neg : (-1 - τ θ) ^ q = -((τ θ) ^ q + 1) := by
      rw [← Projectivization.qFrob_apply F E (-1 - τ θ), map_sub, map_neg, map_one,
        Projectivization.qFrob_apply]
      ring
    rw [hpow_neg, h1]
    ring
  have hk3 : c ^ (q ^ 3 + 1) = 1 := by
    have h3 := coeff_mul_frobenius_eq_of_qLinearSet_eq hL (by omega : 0 < 3)
      (by omega : 3 < Module.finrank F E)
    dsimp only at h3
    simp only [qCoeffs_cmmzMap, qCoeffs_smul_eq, qCoeffs_cmmzInvMap, hn] at h3
    norm_num at h3
    rw [pow_succ']
    exact h3.symm
  have hη : (-1 - τ θ) ^ 2 + (-1 - τ θ) = 1 := by
    have hτθ : (τ θ) ^ 2 + τ θ = 1 := by
      calc (τ θ) ^ 2 + τ θ = τ (θ ^ 2 + θ) := by simp
        _ = 1 := by rw [hθ, map_one]
    linear_combination hτθ
  obtain ⟨hθ_eq, hc_pow⟩ := cmmz_eq_of_pow_mul_eq hodd hk3 hθ hη hk1
  have hmul : τ θ * θ = -1 := by
    rw [mul_comm (τ θ) θ, mul_eq_neg_one_iff_of_sq_add_eq_one hθ]
    linear_combination hθ_eq
  refine ⟨c, τ, hc_pow, hmul, ?_⟩
  rw [hM]

private lemma cmmz_case2_sufficiency (hn : Module.finrank F E = 6) (hodd : Odd (Nat.card F))
    {θ c : E} (hθ : θ ^ 2 + θ = 1) (hc : c ^ (Nat.card F + 1) = 1) (τ : RingAut E)
    (hτ : τ θ * θ = -1) :
    pglAct (Matrix.mkProjectiveGammaLinear 2 E ⟨gl2Of 0 1 c 0 (by
      rw [zero_mul, one_mul, zero_sub, neg_ne_zero]
      intro h0
      rw [h0, zero_pow (Nat.succ_ne_zero _)] at hc
      exact zero_ne_one hc), τ⟩) ''
      qLinearSet E (cmmzMap F hn θ) = qLinearSet E (cmmzMap F hn θ) := by
  have hθ_opp : -1 - τ θ = θ := by
    have hmul : θ * τ θ = -1 := by rw [mul_comm]; exact hτ
    have hτ_eq := (mul_eq_neg_one_iff_of_sq_add_eq_one hθ).mp hmul
    linear_combination -hτ_eq
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.succ_ne_zero _)] at hc
    exact zero_ne_one hc
  have hact := cmmz_case2_pglAct_eq_smul_inv hn hodd hθ c hc0 τ
  have hadj : qLinearSet E (cmmzInvMap F hn (τ θ)) = qLinearSet E (cmmzMap F hn θ) := by
    have hq : qLinearSet E (cmmzInvMap F hn (τ θ)) =
        qLinearSet E (qPolyEval F (qAdjointCoeffs F (qCoeffs F (cmmzInvMap F hn (τ θ))))) := by
      have := qLinearSet_qPolyEval_adjoint (F := F) (E := E) (qCoeffs F (cmmzInvMap F hn (τ θ)))
      rw [qPolyEval_qCoeffs] at this
      exact this.symm
    rw [hq, qAdjointCoeffs_cmmzInvMap hn (τ θ), qPolyEval_qCoeffs, hθ_opp]
  have hscale : qLinearSet E (c • cmmzMap F hn θ) = qLinearSet E (cmmzMap F hn θ) := by
    have h1 := cmmz_case1_sufficiency hn (θ := θ) hc (1 : RingAut E) rfl
    rw [pglAct_qLinearSet_eq_iff] at h1
    have hconj : conjRingAut F (1 : RingAut E) (cmmzMap F hn θ) = cmmzMap F hn θ := by
      ext x; rfl
    rw [qLinearSet_eq_iff_slopeSet_eq, ← h1.2]
    ext z
    simp only [Set.mem_ofPred_eq, gl2Of_val_zero_zero, gl2Of_val_zero_one,
      gl2Of_val_one_zero, gl2Of_val_one_one, one_mul, zero_mul, add_zero, zero_add, hconj,
      mem_slopeSet_iff, LinearMap.smul_apply, smul_eq_mul, mul_div_assoc]
  rw [hact, qLinearSet_smul_of_qLinearSet_eq hadj c, hscale]

end CaseTwo

/-! ### 3. Complete Characterization of $\mathrm{Aut}(L_{f_\theta})$ (`th:Aut`) -/

section MainAutGroup

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]

/-- Universal full automorphism group of a CMMZ linear set in $\mathrm{P\Gamma L}(2, q^6)$:
`(linearSetAutGroup E (cmmzMap F hn θ) : Set _) = cmmzDiagAutSet F θ ∪ cmmzAntiDiagAutSet F θ`. -/
theorem cmmz_autGroup_eq_union (hn : Module.finrank F E = 6) (hodd : Odd (Nat.card F))
    {θ : E} (hθ : θ ^ 2 + θ = 1) :
    (linearSetAutGroup E (cmmzMap F hn θ) : Set (Matrix.ProjectiveGammaLinearGroup 2 E)) =
      cmmzDiagAutSet F θ ∪ cmmzAntiDiagAutSet F θ := by
  ext g
  simp only [SetLike.mem_coe, mem_linearSetAutGroup_iff, Set.mem_union]
  constructor
  · intro hg
    obtain ⟨M, τ, rfl, ⟨ha, hb⟩ | hb⟩ := exists_normalized_pgl_rep g
    · exact Or.inl (cmmz_case1_necessity hn hodd hθ ha hb τ hg)
    · exact Or.inr (cmmz_case2_necessity hn hodd hθ hb τ hg)
  · rintro (⟨d, τ, hd, hτ, rfl⟩ | ⟨c, τ, hc, hτ, rfl⟩)
    · exact cmmz_case1_sufficiency hn hd τ hτ
    · exact cmmz_case2_sufficiency hn hodd hθ hc τ hτ

/-- Universal relative automorphism group of a CMMZ linear set in
$\mathrm{PGL}(2, q^6) \rtimes \mathrm{Gal}(\mathbb{F}_{q^6}/\mathbb{F}_q)$. -/
theorem cmmz_galAutGroup_eq_union (hn : Module.finrank F E = 6) (hodd : Odd (Nat.card F))
    {θ : E} (hθ : θ ^ 2 + θ = 1) :
    galLinearSetAutGroup F E (cmmzMap F hn θ) =
      cmmzRelDiagAutSet F θ ∪ cmmzRelAntiDiagAutSet F θ := by
  ext g
  rw [mem_galLinearSetAutGroup_iff, ← mem_linearSetAutGroup_iff,
    Set.mem_union, mem_cmmzRelDiagAutSet_iff_and, mem_cmmzRelAntiDiagAutSet_iff_and]
  have hmem : g ∈ linearSetAutGroup E (cmmzMap F hn θ) ↔
      g ∈ cmmzDiagAutSet F θ ∪ cmmzAntiDiagAutSet F θ :=
    eq_iff_iff.mp (congrArg (g ∈ ·) (cmmz_autGroup_eq_union hn hodd hθ))
  rw [hmem, Set.mem_union]
  exact or_and_right

/-- When `Odd (Nat.card F)` and `Nat.card F % 5 ∈ {1, 4}`, `cmmzRelAntiDiagAutSet F θ = ∅`. -/
theorem cmmzRelAntiDiagAutSet_eq_empty_of_mod_five (hodd : Odd (Nat.card F))
    (hmod : Nat.card F % 5 = 1 ∨ Nat.card F % 5 = 4) {θ : E} (hθ : θ ^ 2 + θ = 1) :
    cmmzRelAntiDiagAutSet F θ = ∅ := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  rw [Set.eq_empty_iff_forall_notMem]
  rintro g ⟨c, τ, _, hτ, rfl⟩
  have hmem := mem_bot_of_sq_add_eq_one (F := F) hodd (Or.inr hmod) hθ
  obtain ⟨θ₀, rfl⟩ := IntermediateField.mem_bot.mp hmem
  rw [τ.commutes] at hτ
  have h5F : (5 : F) = 0 := by
    have hθ0 : θ₀ ^ 2 + θ₀ = 1 := (algebraMap F E).injective (by simpa using hθ)
    have hmul0 : θ₀ * θ₀ = -1 := (algebraMap F E).injective (by simpa using hτ)
    have hθ2 : θ₀ = 2 := by linear_combination hθ0 - hmul0
    linear_combination hθ0 - (θ₀ + 3) * hθ2
  have h0 := (natCard_mod_five_eq_zero_iff (F := F)).mpr h5F
  omega

/-- When `Odd (Nat.card F)` and `Nat.card F % 5 ∈ {0, 2, 3}`, `cmmzRelAntiDiagAutSet F θ`
is nonempty. -/
theorem cmmzRelAntiDiagAutSet_nonempty_of_mod_five (hodd : Odd (Nat.card F))
    (hmod : Nat.card F % 5 = 0 ∨ Nat.card F % 5 = 2 ∨ Nat.card F % 5 = 3)
    {θ : E} (hθ : θ ^ 2 + θ = 1) :
    (cmmzRelAntiDiagAutSet F θ).Nonempty := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  rcases hmod with h0 | h23
  · have h5E : (5 : E) = 0 := by
      have h5F := (natCard_mod_five_eq_zero_iff (F := F)).mp h0
      rw [← map_ofNat (algebraMap F E) 5, h5F, map_zero]
    have hθ2 := eq_two_of_natCard_mod_five_zero_of_sq_add_eq_one (F := F) hodd h0 hθ
    refine ⟨_, 1, 1, one_pow _, ?_, rfl⟩
    change θ * θ = -1
    rw [hθ2]
    linear_combination h5E
  · refine ⟨_, 1, Projectivization.qFrob F E, one_pow _, ?_, rfl⟩
    rw [Projectivization.qFrob_apply,
      pow_natCard_eq_neg_sub_one_of_mod_five_two_three hodd h23 hθ]
    linear_combination -hθ

/-- When `Odd (Nat.card F)` and `ringChar F % 5 ∈ {1, 4}`, `cmmzAntiDiagAutSet F θ = ∅`. -/
theorem cmmzAntiDiagAutSet_eq_empty_of_char_mod_five (hodd : Odd (Nat.card F))
    (hchar : ringChar F % 5 = 1 ∨ ringChar F % 5 = 4) {θ : E} (hθ : θ ^ 2 + θ = 1) :
    cmmzAntiDiagAutSet F θ = ∅ := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  rw [Set.eq_empty_iff_forall_notMem]
  rintro g ⟨c, τ, _, hτ, rfl⟩
  rw [ringAut_eq_self_of_char_mod_five hodd (Or.inr hchar) hθ τ] at hτ
  have hθ2 : θ = 2 := by linear_combination hθ - hτ
  have h5E : (5 : E) = 0 := by linear_combination hθ - (θ + 3) * hθ2
  have h5F : (5 : F) = 0 := (algebraMap F E).injective (by rw [map_ofNat, map_zero, h5E])
  have h0 := (ringChar_mod_five_eq_zero_iff (F := F)).mpr h5F
  omega

/-- When `Odd (Nat.card F)` and `ringChar F % 5 ∈ {0, 2, 3}`, `cmmzAntiDiagAutSet F θ` is
nonempty (explaining why full $\mathrm{P\Gamma L}(2, q^6)$ admits anti-diagonal automorphisms
when `ringChar F % 5 ∈ {2, 3}` even if `Nat.card F % 5 ∈ {1, 4}`, e.g. $q = 9$). -/
theorem cmmz_antiDiag_nonempty_of_char_mod_five_two_three (hodd : Odd (Nat.card F))
    (hchar : ringChar F % 5 = 0 ∨ ringChar F % 5 = 2 ∨ ringChar F % 5 = 3)
    {θ : E} (hθ : θ ^ 2 + θ = 1) :
    (cmmzAntiDiagAutSet F θ).Nonempty := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  obtain ⟨τ, hτ⟩ := exists_ringAut_mul_eq_neg_one_of_char_mod_five (F := F) hodd hchar hθ
  exact ⟨_, 1, τ, one_pow _, hτ, rfl⟩

/-- Relative `th:Aut` (`Nat.card F % 5 ∈ {1, 4}`): `galLinearSetAutGroup = cmmzRelDiagAutSet`. -/
theorem cmmz_galAutGroup_eq_diag_of_mod_five (hn : Module.finrank F E = 6)
    (hodd : Odd (Nat.card F)) (hmod : Nat.card F % 5 = 1 ∨ Nat.card F % 5 = 4)
    {θ : E} (hθ : θ ^ 2 + θ = 1) :
    galLinearSetAutGroup F E (cmmzMap F hn θ) = cmmzRelDiagAutSet F θ := by
  rw [cmmz_galAutGroup_eq_union hn hodd hθ,
    cmmzRelAntiDiagAutSet_eq_empty_of_mod_five hodd hmod hθ, Set.union_empty]

/-- Relative `th:Aut` (`Nat.card F % 5 ∈ {0, 2, 3}`): `galLinearSetAutGroup =
cmmzRelDiagAutSet ∪ cmmzRelAntiDiagAutSet` with nonempty anti-diagonal part. -/
theorem cmmz_galAutGroup_eq_union_of_mod_five (hn : Module.finrank F E = 6)
    (hodd : Odd (Nat.card F))
    (hmod : Nat.card F % 5 = 0 ∨ Nat.card F % 5 = 2 ∨ Nat.card F % 5 = 3)
    {θ : E} (hθ : θ ^ 2 + θ = 1) :
    galLinearSetAutGroup F E (cmmzMap F hn θ) =
        cmmzRelDiagAutSet F θ ∪ cmmzRelAntiDiagAutSet F θ ∧
      (cmmzRelAntiDiagAutSet F θ).Nonempty :=
  ⟨cmmz_galAutGroup_eq_union hn hodd hθ,
    cmmzRelAntiDiagAutSet_nonempty_of_mod_five hodd hmod hθ⟩

/-- Full `th:Aut` (`ringChar F % 5 ∈ {1, 4}`): `(linearSetAutGroup : Set _) = cmmzDiagAutSet`. -/
theorem cmmz_autGroup_eq_diag_of_char_mod_five (hn : Module.finrank F E = 6)
    (hodd : Odd (Nat.card F)) (hchar : ringChar F % 5 = 1 ∨ ringChar F % 5 = 4)
    {θ : E} (hθ : θ ^ 2 + θ = 1) :
    (linearSetAutGroup E (cmmzMap F hn θ) : Set (Matrix.ProjectiveGammaLinearGroup 2 E)) =
      cmmzDiagAutSet F θ := by
  rw [cmmz_autGroup_eq_union hn hodd hθ,
    cmmzAntiDiagAutSet_eq_empty_of_char_mod_five hodd hchar hθ, Set.union_empty]

/-- Full `th:Aut` (`ringChar F % 5 ∈ {0, 2, 3}`): `(linearSetAutGroup : Set _) =
cmmzDiagAutSet ∪ cmmzAntiDiagAutSet` with nonempty anti-diagonal part. -/
theorem cmmz_autGroup_eq_union_of_char_mod_five (hn : Module.finrank F E = 6)
    (hodd : Odd (Nat.card F))
    (hchar : ringChar F % 5 = 0 ∨ ringChar F % 5 = 2 ∨ ringChar F % 5 = 3)
    {θ : E} (hθ : θ ^ 2 + θ = 1) :
    (linearSetAutGroup E (cmmzMap F hn θ) : Set (Matrix.ProjectiveGammaLinearGroup 2 E)) =
        cmmzDiagAutSet F θ ∪ cmmzAntiDiagAutSet F θ ∧
      (cmmzAntiDiagAutSet F θ).Nonempty :=
  ⟨cmmz_autGroup_eq_union hn hodd hθ,
    cmmz_antiDiag_nonempty_of_char_mod_five_two_three hodd hchar hθ⟩

end MainAutGroup

end Papers.arxiv_2212_13037
