module

public import Papers.arxiv_2201_07405.Localization
public import Papers.arxiv_2201_07405.MeromorphicPotential

/-!
# Meromorphic, Maryland, and Sarnak Potential Applications (Example 2.8 / Corollary 2.10)

Direct power-law localization for quasi-periodic operators with polynomial long-range hopping and
meromorphic potentials `f ∈ 𝔋_r`, including the Maryland potential `tan(π (i · ω))` and Sarnak's
non-normal complex potential `exp(2πi (i · ω))`.

Because Lemma 2.9 (`\label{BLS}`, `bls_meromorphic_distal_of_const`) loses strip width `r₁` at each
perturbation step, the direct Nash–Moser iteration is applied on the contracting tower of strip
algebras `QuasiPeriodicSeqAlgebra d (StripHolomorphic (r_k)) ω` with
`r_k = r (1/2 + 2^{-(k+1)}) ↓ r/2` via `main_theorem_direct_graded`.

## Main declarations

- **Contracting strip-algebra tower**:
  `Papers.«arxiv-2201.07405».stripQuasiPeriodicRestrict`,
  `Papers.«arxiv-2201.07405».meromorphicStripRadius`.
- **Example 2.8 / Corollary 2.10 (general meromorphic potentials)**:
  `Papers.«arxiv-2201.07405».meromorphic_powerLaw_localization`.
- **Example 2.8 / Corollary 2.10 (Maryland model `tan(π i · ω)`)**:
  `Papers.«arxiv-2201.07405».maryland_powerLaw_localization`.
- **Example 2.8 / Corollary 2.10 (Sarnak's non-normal model `exp(2πi i · ω)`)**:
  `Papers.«arxiv-2201.07405».sarnak_powerLaw_localization`.

## Source correspondence

- `main.tex`, Section 2.6, Example 2.8 and Corollary 2.10
  (lines 557–611):
  - General meromorphic corollary (lines 584–592): `meromorphic_powerLaw_localization`.
  - Maryland potential specialization (lines 593–596): `maryland_powerLaw_localization`.
  - Sarnak's non-normal potential specialization (lines 597–607): `sarnak_powerLaw_localization`.

## Formalization notes

None.
-/

@[expose] public section

open scoped BoundedContinuousFunction Topology
open Filter

namespace Papers.arxiv_2201_07405

local notation "ℓ²(" d ")" => lp (fun _ : Fin d → ℤ ↦ ℂ) 2

/-! ### 1. Contractive restriction maps between strip quasi-periodic algebras -/

section StripTower

/-- Contractive `ℂ`-algebra restriction homomorphism between quasi-periodic sequence algebras
associated to nested holomorphic strips `0 < r₂ ≤ r₁`. -/
noncomputable def stripQuasiPeriodicRestrict {d : ℕ} {r₁ r₂ : ℝ}
    [Fact (0 < r₁)] [Fact (0 < r₂)] (hle : r₂ ≤ r₁) (ω : Fin d → ℝ) :
    QuasiPeriodicSeqAlgebra d (StripHolomorphic r₁) ω →ₐ[ℂ]
      QuasiPeriodicSeqAlgebra d (StripHolomorphic r₂) ω :=
  Ideal.Quotient.liftₐ (quasiPeriodicKernel (StripHolomorphic r₁) ω)
    ((Ideal.Quotient.mkₐ ℂ (quasiPeriodicKernel (StripHolomorphic r₂) ω)).comp
      (StripHolomorphic.restrict hle))
    (fun f hf ↦ by
      change Ideal.Quotient.mk (quasiPeriodicKernel (StripHolomorphic r₂) ω)
        (StripHolomorphic.restrict hle f) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, mem_quasiPeriodicKernel_iff]
      intro i
      rw [StripHolomorphic.toFun_restrict_real]
      exact (mem_quasiPeriodicKernel_iff ω f).mp hf i)

theorem toSeq_stripQuasiPeriodicRestrict {d : ℕ} {r₁ r₂ : ℝ}
    [Fact (0 < r₁)] [Fact (0 < r₂)] (hle : r₂ ≤ r₁) (ω : Fin d → ℝ)
    (q : QuasiPeriodicSeqAlgebra d (StripHolomorphic r₁) ω) (i : Fin d → ℤ) :
    TransInvSeqBanachAlgebra.toSeq (stripQuasiPeriodicRestrict hle ω q) i =
      TransInvSeqBanachAlgebra.toSeq q i := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  change TransInvFunBanachAlgebra.toFun (StripHolomorphic.restrict hle f) (latticeDot i ω) =
    TransInvFunBanachAlgebra.toFun f (latticeDot i ω)
  exact StripHolomorphic.toFun_restrict_real hle f (latticeDot i ω)

theorem norm_stripQuasiPeriodicRestrict_le {d : ℕ} {r₁ r₂ : ℝ}
    [Fact (0 < r₁)] [Fact (0 < r₂)] (hle : r₂ ≤ r₁) (ω : Fin d → ℝ)
    (q : QuasiPeriodicSeqAlgebra d (StripHolomorphic r₁) ω) :
    ‖stripQuasiPeriodicRestrict hle ω q‖ ≤ ‖q‖ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨f, rfl, hfnorm⟩ := Ideal.Quotient.norm_mk_lt q hε
  calc ‖stripQuasiPeriodicRestrict hle ω
          (Ideal.Quotient.mk (quasiPeriodicKernel (StripHolomorphic r₁) ω) f)‖
      = ‖Ideal.Quotient.mk (quasiPeriodicKernel (StripHolomorphic r₂) ω)
          (StripHolomorphic.restrict hle f)‖ := rfl
    _ ≤ ‖StripHolomorphic.restrict hle f‖ := Ideal.Quotient.norm_mk_le _ _
    _ ≤ ‖f‖ := StripHolomorphic.norm_restrict_le hle f
    _ ≤ ‖Ideal.Quotient.mk (quasiPeriodicKernel (StripHolomorphic r₁) ω) f‖ + ε := hfnorm.le

/-- Dyadically shrinking strip width schedule `r_k = r (1/2 + 2^{-(k+1)})` interpolating from
`r_0 = r` down to `r_∞ = r / 2`. -/
noncomputable def meromorphicStripRadius (r : ℝ) (k : ℕ) : ℝ :=
  r * (1 / 2 + (1 / 2 : ℝ) ^ (k + 1))

theorem meromorphicStripRadius_def (r : ℝ) (k : ℕ) :
    meromorphicStripRadius r k = r * (1 / 2 + (1 / 2 : ℝ) ^ (k + 1)) := rfl

theorem meromorphicStripRadius_zero (r : ℝ) : meromorphicStripRadius r 0 = r := by
  simp only [meromorphicStripRadius]; ring

theorem half_lt_meromorphicStripRadius {r : ℝ} (hr : 0 < r) (k : ℕ) :
    r / 2 < meromorphicStripRadius r k := by
  dsimp only [meromorphicStripRadius]
  have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
  nlinarith

theorem meromorphicStripRadius_pos {r : ℝ} (hr : 0 < r) (k : ℕ) :
    0 < meromorphicStripRadius r k :=
  (half_pos hr).trans (half_lt_meromorphicStripRadius hr k)

theorem meromorphicStripRadius_le {r : ℝ} (hr : 0 < r) (k : ℕ) :
    meromorphicStripRadius r k ≤ r := by
  dsimp only [meromorphicStripRadius]
  have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) := pow_succ _ k
      _ ≤ 1 * (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
      _ = 1 / 2 := one_mul _
  nlinarith

theorem meromorphicStripRadius_sub_step (r : ℝ) (k : ℕ) :
    meromorphicStripRadius r k - r / (4 * (2 : ℝ) ^ k) = meromorphicStripRadius r (k + 1) := by
  dsimp only [meromorphicStripRadius]
  have hpow : (1 / 2 : ℝ) ^ k = ((2 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  rw [pow_succ, pow_succ, pow_succ, hpow]
  field_simp [h2k]
  ring

theorem meromorphicStripRadius_succ_le {r : ℝ} (hr : 0 < r) (k : ℕ) :
    meromorphicStripRadius r (k + 1) ≤ meromorphicStripRadius r k := by
  rw [← meromorphicStripRadius_sub_step r k]
  have hstep : 0 < r / (4 * (2 : ℝ) ^ k) := by positivity
  linarith

end StripTower

/-! ### 2. Example 2.8 / Corollary 2.10: General meromorphic potentials `f ∈ 𝔋_r` -/

section MeromorphicApp

/-- Direct power-law localization for meromorphic potentials `f ∈ 𝔋_r`:
for `α₀ > d / 2, τ > 0, γ > 0, δ > 0`, `s > α₀ + τ + d / 2 + 12δ`, a `(τ, γ)`-Diophantine
frequency vector `ω : Fin d → ℝ`, and `f ∈ 𝔋_r` (`IsMeromorphicPotential r f`) analytic at every
orbit point `i · ω`, there exists `ε₀ = ε₀(f, r, s, d, δ, τ, γ, α₀) > 0` such that for every real
hopping profile `φ` with `|φ k| ≤ ‖k‖^{-s}` (`k ≠ 0`) and `‖T_φ‖_{s - d/2 - δ} ≤ ε₀`, the operator
`H = T_φ + f(i · ω) δ_{ii'}` has pure point spectrum with a complete set of polynomially localized
eigenfunctions `{e_k}` obeying `‖e_k(i)‖ ≤ 2 ⟨i - k⟩^{-s + τ + d/2 + 12δ}` for perturbed
eigenvalues `p'`. Moreover:
- if `f(i · ω)` is real-valued for all `i`, then `p'` is real-valued,
  `H.spectrum = closure (range p')`, `H.pointSpectrum = range p'`, and `H` is self-adjoint whenever
  `φ` is even;
- if `f(i · ω)` is bounded on `ℤ^d`, then `H.spectrum = closure (range p')` and
  `H.pointSpectrum = range p'`. -/
theorem meromorphic_powerLaw_localization {d : ℕ} {r α₀ τ γ δ s : ℝ} {ω : Fin d → ℝ}
    {f : ℂ → ℂ} (hα₀ : (d : ℝ) / 2 < α₀) (hδ : 0 < δ)
    (hs : α₀ + τ + (d : ℝ) / 2 + 12 * δ < s)
    (hω : IsDiophantineFreq τ γ ω) (hf : IsMeromorphicPotential r f)
    (hf_ana : ∀ i : Fin d → ℤ, AnalyticAt ℂ f (latticeDot i ω : ℂ)) :
    ∃ ε₀ > 0, ∀ {φ : (Fin d → ℤ) → ℝ},
      (hdecay : ∀ k : Fin d → ℤ, k ≠ 0 → |φ k| ≤ ‖k‖ ^ (-s)) →
      sobolevNorm ((Fin d → ℤ) →ᵇ ℂ) (s - (d : ℝ) / 2 - δ) (hoppingMatrix φ) ≤ ε₀ →
      let hTα₀ : MemSobolev ((Fin d → ℤ) →ᵇ ℂ) α₀ (hoppingMatrix φ) :=
        memSobolev_hoppingMatrix_of_polyDecay hdecay (lt_of_le_of_lt (by positivity) hα₀).le
          (by linarith [hω.1])
      let H := perturbedDiagPMap (toL2CLM hα₀ hTα₀) (fun i ↦ f (latticeDot i ω : ℂ))
      ∃ (e : (Fin d → ℤ) → ℓ²(d)) (p' : (Fin d → ℤ) → ℂ),
        HasCompleteEigenfunctions H e p' ∧
        (∀ k i : Fin d → ℤ,
          ‖e k i‖ ≤ 2 * japaneseBracket (i - k) ^ (-s + τ + (d : ℝ) / 2 + 12 * δ)) ∧
        ((∀ i : Fin d → ℤ, (f (latticeDot i ω : ℂ)).im = 0) →
          (∀ i : Fin d → ℤ, (p' i).im = 0) ∧
          H.spectrum = closure (Set.range p') ∧
          H.pointSpectrum = Set.range p' ∧
          ((∀ k, φ (-k) = φ k) → IsSelfAdjoint H)) ∧
        ((∃ R : ℝ, ∀ i : Fin d → ℤ, ‖f (latticeDot i ω : ℂ)‖ ≤ R) →
          H.spectrum = closure (Set.range p') ∧
          H.pointSpectrum = Set.range p') := by
  obtain ⟨hr, hmer, hper, c, hc, hdist⟩ := hf
  have hτ : 0 < τ := hω.1
  have hγ : 0 < γ := hω.2.1
  have hα₀_pos : 0 < α₀ := lt_of_le_of_lt (by positivity) hα₀
  set α : ℝ := s - (d : ℝ) / 2 - 5 * δ
  have hα : α₀ + τ + 7 * δ < α := by dsimp only [α]; linarith
  have hα_sub : 0 < α - α₀ := by linarith
  have hα4 : α + 4 * δ = s - (d : ℝ) / 2 - δ := by dsimp only [α]; ring
  have hs₀_gt : α₀ < α - τ - 7 * δ := by linarith
  have : ∀ k : ℕ, Fact (0 < meromorphicStripRadius r k) :=
    fun k ↦ ⟨meromorphicStripRadius_pos hr k⟩
  have : Fact (0 < r / 2) := ⟨half_pos hr⟩
  let B : ℕ → Type _ := fun k ↦
    QuasiPeriodicSeqAlgebra d (StripHolomorphic (meromorphicStripRadius r k)) ω
  let B_lim : Type _ := QuasiPeriodicSeqAlgebra d (StripHolomorphic (r / 2)) ω
  let ι : ∀ k, B k →ₐ[ℂ] B (k + 1) :=
    fun k ↦ stripQuasiPeriodicRestrict (meromorphicStripRadius_succ_le hr k) ω
  let ρ : ∀ k, B k →ₐ[ℂ] B_lim :=
    fun k ↦ stripQuasiPeriodicRestrict (half_lt_meromorphicStripRadius hr k).le ω
  have hι_seq : ∀ k (a : B k) (i : Fin d → ℤ),
      TransInvSeqBanachAlgebra.toSeq (ι k a) i = TransInvSeqBanachAlgebra.toSeq a i :=
    fun k a i ↦ toSeq_stripQuasiPeriodicRestrict _ ω a i
  have hι_norm : ∀ k (a : B k), ‖ι k a‖ ≤ ‖a‖ :=
    fun k a ↦ norm_stripQuasiPeriodicRestrict_le _ ω a
  have hρ_seq : ∀ k (a : B k) (i : Fin d → ℤ),
      TransInvSeqBanachAlgebra.toSeq (ρ k a) i = TransInvSeqBanachAlgebra.toSeq a i :=
    fun k a i ↦ toSeq_stripQuasiPeriodicRestrict _ ω a i
  have hρ_norm : ∀ k (a : B k), ‖ρ k a‖ ≤ ‖a‖ :=
    fun k a ↦ norm_stripQuasiPeriodicRestrict_le _ ω a
  obtain ⟨C, hC_pos, hdir⟩ := main_theorem_direct_graded (d := d) (B := B) (B_lim := B_lim)
    ι hι_seq hι_norm ρ hρ_seq hρ_norm hδ hα₀ hτ hα
  set η : ℝ := c / 4
  have hη_pos : 0 < η := by positivity
  set C_dist : ℝ := max 1 ((2 / c) * (1 + 4 / r))
  have hC_dist : 1 ≤ C_dist := le_max_left _ _
  obtain ⟨ε₁, hε₁_pos, hmain⟩ := hdir hγ hη_pos hC_dist
  set ε₀ : ℝ := min ε₁ ((C⁻¹) ^ ((α - α₀) / δ))
  have hε₀_pos : 0 < ε₀ := lt_min hε₁_pos (Real.rpow_pos_of_pos (inv_pos.mpr hC_pos) _)
  let p : (Fin d → ℤ) → ℂ := fun i ↦ f (latticeDot i ω : ℂ)
  have hp_pert : ∀ k : ℕ, ∀ D' : (Fin d → ℤ) → (Fin d → ℤ) → ℂ,
      MemDiagInf (B k) D' → sobolevNorm (B k) 0 D' ≤ η →
      IsDistalSeq (B (k + 1)) τ (γ / (C_dist * (2 : ℝ) ^ k)) (fun i ↦ p i + D' i i) := by
    intro k D' hD' hD'_le
    let q : B k := diagElem (B k) D' 0
    have hq_le : ‖q‖ ≤ η := by
      have h1 : ‖q‖ ≤ sobolevNorm (B k) 0 D' := by
        simpa [q, japaneseBracket_zero] using norm_diagElem_le_sobolevNorm (hD'.1 0 le_rfl) 0
      exact h1.trans hD'_le
    obtain ⟨g, hgk, hgnorm⟩ := exists_lift_norm_le_two_mul ω q
    have hg_le : ‖g‖ ≤ c / 2 := by dsimp only [η] at hq_le; linarith
    have hg_eq : ∀ i : Fin d → ℤ, g.toFun (latticeDot i ω : ℂ) = D' i i := fun i ↦ by
      have h1 : TransInvFunBanachAlgebra.toFun g (latticeDot i ω) =
          TransInvSeqBanachAlgebra.toSeq q i := by
        rw [← hgk, toSeq_mk_quasiPeriodic]
      have h2 := toSeq_diagElem_apply (hD'.1 0 le_rfl).memToeplitz 0 i
      exact h1.trans (by simpa only [q, diagSeq_apply, sub_zero] using h2)
    set r₁ : ℝ := r / (4 * (2 : ℝ) ^ k)
    have hr₁_pos : 0 < r₁ := by positivity
    have hr_sub_eq : meromorphicStripRadius r k - r₁ = meromorphicStripRadius r (k + 1) :=
      meromorphicStripRadius_sub_step r k
    have hr₁_lt : r₁ < meromorphicStripRadius r k := by
      have := meromorphicStripRadius_pos hr (k + 1); linarith
    have : Fact (0 < meromorphicStripRadius r k - r₁) :=
      ⟨hr_sub_eq ▸ meromorphicStripRadius_pos hr (k + 1)⟩
    have hsub_r : stripDomain (meromorphicStripRadius r k) ⊆ stripDomain r :=
      stripDomain_mono (meromorphicStripRadius_le hr k)
    obtain ⟨hpot_next, hbls⟩ := bls_meromorphic_distal_of_const
      (r := meromorphicStripRadius r k) (r₁ := r₁)
      hr₁_pos hr₁_lt hω (hmer.mono_set hsub_r) (fun z hz ↦ hper z (hsub_r hz)) hc
      (fun x z hz h1 h2 ↦ hdist x z (hsub_r hz) h1 h2) g hg_le
    have hγ_step : 0 < γ / (C_dist * (2 : ℝ) ^ k) := by
      have hC_dist_pos : 0 < C_dist := zero_lt_one.trans_le hC_dist
      positivity
    refine ⟨hτ, hγ_step, fun m hm ↦ ?_⟩
    obtain ⟨h_sub, hh_eq, hh_norm⟩ := hbls m hm
    let h_next : StripHolomorphic (meromorphicStripRadius r (k + 1)) :=
      StripHolomorphic.restrict hr_sub_eq.ge h_sub
    have hdiff_ne : ∀ i : Fin d → ℤ, (p i + D' i i) - (p (i - m) + D' (i - m) (i - m)) ≠ 0 := by
      intro i
      obtain ⟨hr_next, _, _, c', hc', hdist'⟩ := hpot_next
      have hzi : (latticeDot i ω : ℂ) ∈ stripDomain (meromorphicStripRadius r k - r₁) :=
        ofReal_mem_stripDomain hr_next _
      have hg_ana := g.differentiableOn.analyticOnNhd
        (isOpen_stripDomain (meromorphicStripRadius r k))
      have hfg_i : AnalyticAt ℂ (fun z ↦ f z + g.toFun z) (latticeDot i ω : ℂ) :=
        (hf_ana i).add (hg_ana _ (stripDomain_mono (by linarith) hzi))
      have hfg_im : AnalyticAt ℂ (fun z ↦ f z + g.toFun z)
          ((latticeDot i ω : ℂ) - (latticeDot m ω : ℂ)) := by
        have hsub_dot : (latticeDot i ω : ℂ) - (latticeDot m ω : ℂ) =
            (latticeDot (i - m) ω : ℂ) := by
          rw [← Complex.ofReal_sub, latticeDot_sub]
        rw [hsub_dot]
        exact (hf_ana (i - m)).add
          (hg_ana _ (ofReal_mem_stripDomain (meromorphicStripRadius_pos hr k) _))
      have hlow := hdist' (latticeDot m ω) (latticeDot i ω : ℂ) hzi hfg_i hfg_im
      have hsub_dot : (latticeDot i ω : ℂ) - (latticeDot m ω : ℂ) =
          (latticeDot (i - m) ω : ℂ) := by
        rw [← Complex.ofReal_sub, latticeDot_sub]
      rw [hsub_dot] at hlow
      dsimp only at hlow
      rw [hg_eq i, hg_eq (i - m)] at hlow
      have hm_pos : 0 < ‖m‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_of_ne_zero hm)
      have hdist_pos : 0 < distToInt (latticeDot m ω) :=
        lt_of_lt_of_le (div_pos hγ (Real.rpow_pos_of_pos hm_pos τ)) (hω.2.2 m hm)
      exact norm_pos_iff.mp (lt_of_lt_of_le (mul_pos hc' hdist_pos) hlow)
    refine ⟨hdiff_ne, Ideal.Quotient.mk _ h_next, fun i ↦ ?_, ?_⟩
    · rw [toSeq_mk_quasiPeriodic]
      have hr_rest := StripHolomorphic.toFun_restrict_real hr_sub_eq.ge h_sub (latticeDot i ω)
      change TransInvFunBanachAlgebra.toFun h_next (latticeDot i ω) = _
      rw [hr_rest]
      change h_sub.toFun (latticeDot i ω : ℂ) = _
      have hzi : (latticeDot i ω : ℂ) ∈ stripDomain (meromorphicStripRadius r k - r₁) :=
        ofReal_mem_stripDomain (hr_sub_eq ▸ meromorphicStripRadius_pos hr (k + 1)) _
      have hsub_dot : (latticeDot i ω : ℂ) - (latticeDot m ω : ℂ) =
          (latticeDot (i - m) ω : ℂ) := by
        rw [← Complex.ofReal_sub, latticeDot_sub]
      have heq_h := hh_eq (latticeDot i ω : ℂ) hzi (hf_ana i) (hsub_dot ▸ hf_ana (i - m))
      rw [hsub_dot, hg_eq i, hg_eq (i - m)] at heq_h
      exact heq_h
    · have hnorm_step : (2 / c) * (1 + 1 / r₁) ≤ C_dist * (2 : ℝ) ^ k := by
        have h1_le_2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have hinv_r1 : 1 / r₁ = (4 / r) * (2 : ℝ) ^ k := by
          dsimp only [r₁]; field_simp [hr.ne']
        have h1_add : 1 + 1 / r₁ ≤ (1 + 4 / r) * (2 : ℝ) ^ k := by
          rw [hinv_r1]; nlinarith
        calc (2 / c) * (1 + 1 / r₁)
            ≤ (2 / c) * ((1 + 4 / r) * (2 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_left h1_add (by positivity)
          _ = ((2 / c) * (1 + 4 / r)) * (2 : ℝ) ^ k := by ring
          _ ≤ C_dist * (2 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      calc ‖Ideal.Quotient.mk
              (quasiPeriodicKernel (StripHolomorphic (meromorphicStripRadius r (k + 1))) ω) h_next‖
          ≤ ‖h_next‖ := Ideal.Quotient.norm_mk_le _ _
        _ ≤ ‖h_sub‖ := StripHolomorphic.norm_restrict_le hr_sub_eq.ge h_sub
        _ ≤ (2 / c) * (1 + 1 / r₁) * γ⁻¹ * ‖m‖ ^ τ := hh_norm
        _ ≤ (C_dist * (2 : ℝ) ^ k) * γ⁻¹ * ‖m‖ ^ τ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hnorm_step (inv_nonneg.mpr hγ.le))
              (Real.rpow_nonneg (norm_nonneg m) τ)
        _ = (γ / (C_dist * (2 : ℝ) ^ k))⁻¹ * ‖m‖ ^ τ := by
            rw [inv_div, div_eq_mul_inv, mul_comm (C_dist * (2 : ℝ) ^ k)]
  refine ⟨ε₀, hε₀_pos, fun {φ} hdecay hT_le ↦ ?_⟩
  have hT_mem0 : MemSobolev (B 0) (α + 4 * δ) (hoppingMatrix φ) :=
    memSobolev_hoppingMatrix_of_polyDecay hdecay (by linarith) (by linarith)
  have hT_le₁ : sobolevNorm (B 0) (α + 4 * δ) (hoppingMatrix φ) ≤ ε₁ := by
    rw [hα4, sobolevNorm_hoppingMatrix_eq (B₁ := B 0) (B₂ := (Fin d → ℤ) →ᵇ ℂ)]
    exact hT_le.trans (min_le_left _ _)
  obtain ⟨Qp, Qpinv, Dp, hQp_s₀, hQpi_s₀, hDp, hQpiQp, hQpQpi, _, hinter, _, _,
    hQp_bd, _, _, _, _, _, hreal⟩ := hmain hp_pert hT_mem0 hT_le₁
  let p' : (Fin d → ℤ) → ℂ := fun i ↦ p i + Dp i i
  have hDp_eq : Dp = diagMatrix fun i ↦ p' i - p i := by
    have h1 := diagMatrix_eq_of_memDiagInf hDp
    have h2 : (fun i ↦ Dp i i) = fun i ↦ p' i - p i := funext fun i ↦ by dsimp only [p']; ring
    rwa [h2] at h1
  have hnegDp_eq : -Dp = diagMatrix fun i ↦ p i - p' i := by
    rw [hDp_eq]; ext i j; by_cases hij : i = j <;> simp [hij]
  have hTα₀_lim : MemSobolev B_lim α₀ (hoppingMatrix φ) :=
    memSobolev_hoppingMatrix_of_polyDecay hdecay hα₀_pos.le (by linarith)
  have hTα₀_bcf : MemSobolev ((Fin d → ℤ) →ᵇ ℂ) α₀ (hoppingMatrix φ) :=
    memSobolev_hoppingMatrix_of_polyDecay hdecay hα₀_pos.le (by linarith)
  have hT_clm_eq : toL2CLM hα₀ hTα₀_lim = toL2CLM hα₀ hTα₀_bcf :=
    toL2CLM_congr_algebra hα₀ hTα₀_lim hTα₀_bcf
  have hQp_α₀ : MemSobolev B_lim α₀ Qp := hQp_s₀.mono hα₀_pos.le hs₀_gt.le
  have hQpi_α₀ : MemSobolev B_lim α₀ Qpinv := hQpi_s₀.mono hα₀_pos.le hs₀_gt.le
  have hdiff_α₀ : MemSobolev B_lim α₀ (diagMatrix fun i ↦ p i - p' i) :=
    hnegDp_eq ▸ (hDp.1 α₀ hα₀_pos.le).neg
  have hinter' : mulMatrix (hoppingMatrix φ + diagMatrix fun i ↦ p i - p' i) Qp =
      -commMatrix (diagMatrix p') Qp := by
    rw [← hnegDp_eq, ← sub_eq_add_neg]; exact hinter
  have hQp_norm_le2 : sobolevNorm B_lim (α - τ - 7 * δ) Qp ≤ 2 := by
    have hQsub_le1 : sobolevNorm B_lim (α - τ - 7 * δ) (Qp - idMatrix d) ≤ 1 := by
      have hT_le2 : sobolevNorm (B 0) (α + 4 * δ) (hoppingMatrix φ) ≤ (C⁻¹) ^ ((α - α₀) / δ) := by
        rw [hα4, sobolevNorm_hoppingMatrix_eq (B₁ := B 0) (B₂ := (Fin d → ℤ) →ᵇ ℂ)]
        exact hT_le.trans (min_le_right _ _)
      have hpow := Real.rpow_le_rpow (sobolevNorm_nonneg _ _) hT_le2 (div_pos hδ hα_sub).le
      rw [← Real.rpow_mul (inv_nonneg.mpr hC_pos.le),
        show ((α - α₀) / δ) * (δ / (α - α₀)) = 1 by field_simp [hδ.ne', hα_sub.ne'],
        Real.rpow_one] at hpow
      calc sobolevNorm B_lim (α - τ - 7 * δ) (Qp - idMatrix d)
          ≤ C * sobolevNorm (B 0) (α + 4 * δ) (hoppingMatrix φ) ^ (δ / (α - α₀)) := hQp_bd
        _ ≤ C * C⁻¹ := mul_le_mul_of_nonneg_left hpow hC_pos.le
        _ = 1 := mul_inv_cancel₀ hC_pos.ne'
    have hI_s₀ : MemSobolev B_lim (α - τ - 7 * δ) (idMatrix d) :=
      memSobolev_idMatrix (hα₀_pos.trans hs₀_gt).le
    have hdecomp : Qp = (Qp - idMatrix d) + idMatrix d := by abel
    calc sobolevNorm B_lim (α - τ - 7 * δ) Qp
        = sobolevNorm B_lim (α - τ - 7 * δ) ((Qp - idMatrix d) + idMatrix d) := by rw [← hdecomp]
      _ ≤ sobolevNorm B_lim (α - τ - 7 * δ) (Qp - idMatrix d) +
            sobolevNorm B_lim (α - τ - 7 * δ) (idMatrix d) :=
          sobolevNorm_add_le (hQp_s₀.sub hI_s₀) hI_s₀
      _ ≤ 1 + 1 := by rw [sobolevNorm_idMatrix]; linarith
      _ = 2 := by norm_num
  refine ⟨fun k ↦ toL2CLM hα₀ hQp_α₀ (lp.single (E := fun _ : Fin d → ℤ ↦ ℂ) 2 k (1 : ℂ)),
    p', ?_, ?_, ?_, ?_⟩
  · rw [← hT_clm_eq]
    exact hasCompleteEigenfunctions_perturbedDiagPMap hα₀ hTα₀_lim hQp_α₀ hQpi_α₀ hQpiQp hQpQpi
      hdiff_α₀ hinter'
  · intro k i
    have h1 := norm_eigenfunction_apply_le hα₀ hQp_α₀ hQp_s₀ hQp_norm_le2 k i
    rwa [show -(α - τ - 7 * δ) = -s + τ + (d : ℝ) / 2 + 12 * δ by dsimp only [α]; ring] at h1
  · intro hpr
    have hDp_real : IsRealMatrix Dp := (hreal hpr (isRealMatrix_hoppingMatrix φ)).1
    have hp'_real : ∀ i, (p' i).im = 0 := fun i ↦ by simp [p', p, hpr i, hDp_real i i]
    refine ⟨hp'_real, ?_, ?_, fun heven ↦ ?_⟩
    · rw [← hT_clm_eq]
      exact spectrum_perturbedDiagPMap_of_real hα₀ hTα₀_lim hQp_α₀ hQpi_α₀ hQpiQp hQpQpi
        hdiff_α₀ hinter' hp'_real
    · rw [← hT_clm_eq]
      exact pointSpectrum_perturbedDiagPMap_of_real hα₀ hTα₀_lim hQp_α₀ hQpi_α₀ hQpiQp hQpQpi
        hdiff_α₀ hinter' hp'_real
    · have hTsym : IsSymmMatrix (hoppingMatrix φ) := (isSymmMatrix_hoppingMatrix_iff φ).mpr heven
      exact isSelfAdjoint_perturbedDiagPMap
        (isSelfAdjoint_toL2CLM_of_real_symm hα₀ hTα₀_bcf (isRealMatrix_hoppingMatrix φ) hTsym) hpr
  · rintro ⟨R, hR⟩
    have hp'_bdd : ∀ i, ‖p' i‖ ≤ R + sobolevNorm B_lim 0 Dp := fun i ↦ by
      have hDi : ‖Dp i i‖ ≤ sobolevNorm B_lim 0 Dp := by
        simpa [japaneseBracket_zero] using norm_entry_le_sobolevNorm (hDp.1 0 le_rfl) i i
      exact (norm_add_le _ _).trans (add_le_add (hR i) hDi)
    constructor
    · rw [← hT_clm_eq]
      exact spectrum_perturbedDiagPMap_of_bdd hα₀ hTα₀_lim hQp_α₀ hQpi_α₀ hQpiQp hQpQpi
        hdiff_α₀ hinter' hp'_bdd
    · rw [← hT_clm_eq]
      exact pointSpectrum_perturbedDiagPMap_of_bdd hα₀ hTα₀_lim hQp_α₀ hQpi_α₀ hQpiQp hQpQpi
        hdiff_α₀ hinter' hp'_bdd

end MeromorphicApp

/-! ### 3. Maryland model `tan(π i · ω)` and Sarnak's non-normal model `exp(2πi i · ω)` -/

section ConcreteModels

/-- Power-law localization for the long-range Maryland model: for Diophantine `ω`, `α₀ > d/2`,
`δ > 0`, and `s > α₀ + τ + d/2 + 12δ`, there exists `ε₀ > 0` such that for
`‖T_φ‖_{s - d/2 - δ} ≤ ε₀`, the long-range Maryland operator `H = T_φ + tan(π (i · ω)) δ_{ii'}` has
pure point spectrum with a complete set of polynomially localized eigenfunctions
`‖e_k(i)‖ ≤ 2 ⟨i - k⟩^{-s + τ + d/2 + 12δ}`, real eigenvalues `p'`,
`H.spectrum = closure (Set.range p')`, `H.pointSpectrum = Set.range p'`, and `IsSelfAdjoint H`
whenever `φ` is even. -/
theorem maryland_powerLaw_localization {d : ℕ} {α₀ τ γ δ s : ℝ} {ω : Fin d → ℝ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hδ : 0 < δ) (hs : α₀ + τ + (d : ℝ) / 2 + 12 * δ < s)
    (hω : IsDiophantineFreq τ γ ω) :
    ∃ ε₀ > 0, ∀ {φ : (Fin d → ℤ) → ℝ},
      (hdecay : ∀ k : Fin d → ℤ, k ≠ 0 → |φ k| ≤ ‖k‖ ^ (-s)) →
      sobolevNorm ((Fin d → ℤ) →ᵇ ℂ) (s - (d : ℝ) / 2 - δ) (hoppingMatrix φ) ≤ ε₀ →
      let hTα₀ : MemSobolev ((Fin d → ℤ) →ᵇ ℂ) α₀ (hoppingMatrix φ) :=
        memSobolev_hoppingMatrix_of_polyDecay hdecay (lt_of_le_of_lt (by positivity) hα₀).le
          (by linarith [hω.1])
      let H := perturbedDiagPMap (toL2CLM hα₀ hTα₀)
        (fun i ↦ Complex.tan (Real.pi * (latticeDot i ω : ℂ)))
      ∃ (e : (Fin d → ℤ) → ℓ²(d)) (p' : (Fin d → ℤ) → ℂ),
        HasCompleteEigenfunctions H e p' ∧
        (∀ k i : Fin d → ℤ,
          ‖e k i‖ ≤ 2 * japaneseBracket (i - k) ^ (-s + τ + (d : ℝ) / 2 + 12 * δ)) ∧
        (∀ i : Fin d → ℤ, (p' i).im = 0) ∧
        H.spectrum = closure (Set.range p') ∧
        H.pointSpectrum = Set.range p' ∧
        ((∀ k, φ (-k) = φ k) → IsSelfAdjoint H) := by
  obtain ⟨ε₀, hε₀_pos, hmain⟩ := meromorphic_powerLaw_localization (r := 1) hα₀ hδ hs hω
    (isMeromorphicPotential_tan_pi zero_lt_one) (analyticAt_tan_pi_latticeDot_of_diophantine hω)
  refine ⟨ε₀, hε₀_pos, fun {φ} hdecay hT_le ↦ ?_⟩
  obtain ⟨e, p', hcomp, hdec, hreal, _⟩ := hmain hdecay hT_le
  have htan_real : ∀ i : Fin d → ℤ, (Complex.tan (Real.pi * (latticeDot i ω : ℂ))).im = 0 := by
    intro i
    rw [show (Real.pi : ℂ) * (latticeDot i ω : ℂ) = ((Real.pi * latticeDot i ω : ℝ) : ℂ) by
        push_cast; rfl,
      ← Complex.ofReal_tan]
    exact Complex.ofReal_im _
  obtain ⟨hp'_real, hspec, hpspec, hsa⟩ := hreal htan_real
  exact ⟨e, p', hcomp, hdec, hp'_real, hspec, hpspec, hsa⟩

/-- Power-law localization for Sarnak's non-normal model: for Diophantine `ω`, `α₀ > d/2`, `δ > 0`,
and `s > α₀ + τ + d/2 + 12δ`, there exists `ε₀ > 0` such that for `‖T_φ‖_{s - d/2 - δ} ≤ ε₀`, the
non-normal long-range Sarnak operator `H = T_φ + exp(2πi (i · ω)) δ_{ii'}` has pure point spectrum
with a complete set of polynomially localized eigenfunctions
`‖e_k(i)‖ ≤ 2 ⟨i - k⟩^{-s + τ + d/2 + 12δ}`, `H.spectrum = closure (Set.range p')`, and
`H.pointSpectrum = Set.range p'`. -/
theorem sarnak_powerLaw_localization {d : ℕ} {α₀ τ γ δ s : ℝ} {ω : Fin d → ℝ}
    (hα₀ : (d : ℝ) / 2 < α₀) (hδ : 0 < δ) (hs : α₀ + τ + (d : ℝ) / 2 + 12 * δ < s)
    (hω : IsDiophantineFreq τ γ ω) :
    ∃ ε₀ > 0, ∀ {φ : (Fin d → ℤ) → ℝ},
      (hdecay : ∀ k : Fin d → ℤ, k ≠ 0 → |φ k| ≤ ‖k‖ ^ (-s)) →
      sobolevNorm ((Fin d → ℤ) →ᵇ ℂ) (s - (d : ℝ) / 2 - δ) (hoppingMatrix φ) ≤ ε₀ →
      let hTα₀ : MemSobolev ((Fin d → ℤ) →ᵇ ℂ) α₀ (hoppingMatrix φ) :=
        memSobolev_hoppingMatrix_of_polyDecay hdecay (lt_of_le_of_lt (by positivity) hα₀).le
          (by linarith [hω.1])
      let H := perturbedDiagPMap (toL2CLM hα₀ hTα₀)
        (fun i ↦ Complex.exp (2 * Real.pi * Complex.I * (latticeDot i ω : ℂ)))
      ∃ (e : (Fin d → ℤ) → ℓ²(d)) (p' : (Fin d → ℤ) → ℂ),
        HasCompleteEigenfunctions H e p' ∧
        (∀ k i : Fin d → ℤ,
          ‖e k i‖ ≤ 2 * japaneseBracket (i - k) ^ (-s + τ + (d : ℝ) / 2 + 12 * δ)) ∧
        H.spectrum = closure (Set.range p') ∧
        H.pointSpectrum = Set.range p' := by
  have hexp_ana : ∀ i : Fin d → ℤ,
      AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * z)) (latticeDot i ω : ℂ) :=
    fun i ↦ ((Complex.differentiable_exp.comp
      ((differentiable_const _).mul differentiable_id)).differentiableOn.analyticOnNhd
        isOpen_univ) _ trivial
  obtain ⟨ε₀, hε₀_pos, hmain⟩ := meromorphic_powerLaw_localization (r := 1) hα₀ hδ hs hω
    (isMeromorphicPotential_exp_two_pi_I zero_lt_one) hexp_ana
  refine ⟨ε₀, hε₀_pos, fun {φ} hdecay hT_le ↦ ?_⟩
  obtain ⟨e, p', hcomp, hdec, _, hbdd⟩ := hmain hdecay hT_le
  have hexp_bdd : ∃ R : ℝ, ∀ i : Fin d → ℤ,
      ‖Complex.exp (2 * Real.pi * Complex.I * (latticeDot i ω : ℂ))‖ ≤ R := by
    refine ⟨1, fun i ↦ ?_⟩
    rw [Complex.norm_exp]
    have hre : (2 * (Real.pi : ℂ) * Complex.I * (latticeDot i ω : ℂ)).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre, Real.exp_zero]
  obtain ⟨hspec, hpspec⟩ := hbdd hexp_bdd
  exact ⟨e, p', hcomp, hdec, hspec, hpspec⟩

end ConcreteModels

end Papers.arxiv_2201_07405
end
