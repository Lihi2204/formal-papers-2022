module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José M. Amigó, Angel Giménez, "A simplified
   algorithm for the topological entropy of multimodal maps", arXiv:2204.05722 (v1),
   https://arxiv.org/abs/2204.05722, DOI: https://doi.org/10.3390/e16020627. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_05722.LapCounting
public import Papers.arxiv_2204_05722.BoundaryExtension

/-!
# Closed Topological Entropy Formula, Counterexample 2, and Remark R2

Formalizes Section 4 (Theorem 4), Remark R2, and Errata Counterexample 2 refuting the literal
unanchored form of Theorem 4 (`SIMPLIFIEDALGOarXiv2022.tex:587`) for Amigó and Giménez, *"A
simplified algorithm for the topological entropy of multimodal maps"*, `arXiv:2204.05722v1`:

- Errata Counterexample 2 (`ce2Map`, `refute_unanchored_theorem4`): a continuous unimodal map on
  `[0, 1]` that is not boundary-anchored and has `s_{2m+1} = 0` and `S_{2m+1} = 0` for all
  `m : ℕ`, refuting the literal unanchored formula `(efficient)` at `L587`.
- Sharp Theorem 4 (`theorem4_sum_formula`, `theorem4_of_isBoundaryAnchored`,
  `theorem4_of_pos_entropy`, `coverEntropy_extMap_eq`, `theorem4_via_extMap`).
- Remark R2 (`remark_R2_lapNumber_upper`, `remark_R2_lapNumber_upper_sum`,
  `remark_R2_lapNumber_upper_of_isBoundaryAnchored`): convergence from above of
  `(1 / ν) * log ℓ_ν` and positivity-guarded upper-bounding of `(1 / ν) * log ((s_ν + S_ν) / l)`.

## Source correspondence

- `SIMPLIFIEDALGOarXiv2022.tex:585-592` (Theorem 4, `(efficient)`): `theorem4_sum_formula`,
  `theorem4_of_isBoundaryAnchored`, `theorem4_of_pos_entropy`, `coverEntropy_extMap_eq`,
  `theorem4_via_extMap`.
- `SIMPLIFIEDALGOarXiv2022.tex:587` (verified erratum): `ce2Map`, `ce2Map_isMultimodal`,
  `ce2Map_not_isBoundaryAnchored`, `ce2Map_coverEntropy`, `refute_unanchored_theorem4`.
- `SIMPLIFIEDALGOarXiv2022.tex:727-733` (Remark R2): `remark_R2_lapNumber_upper`,
  `remark_R2_lapNumber_upper_sum`, `remark_R2_lapNumber_upper_of_isBoundaryAnchored`.

## Formalization Notes

- `SIMPLIFIEDALGOarXiv2022.tex:587` (Theorem 4): Theorem 4 states `(efficient)` for arbitrary
  $f \in \mathcal{M}_l$ without boundary anchoring or positive entropy; `ce2Map` refutes this
  literally at every odd $\nu = 2m + 1$ since $s_{2m+1} + S_{2m+1} = 0$, leaving
  $\log((s_\nu + S_\nu)/l)$ outside $(0, \infty)$ ($-\infty$ in `EReal`) infinitely often.
  Sharp forms hold under boundary anchoring (`theorem4_of_isBoundaryAnchored`), positive entropy
  (`theorem4_of_pos_entropy`), or via the boundary-anchored extension `extMap`
  (`theorem4_via_extMap`).
-/

public section

namespace Papers.arxiv_2204_05722

open Set Filter Topology

/-! ### Errata Counterexample 2 (`SIMPLIFIEDALGOarXiv2022.tex:587`) -/

section Counterexample2

/-- Counterexample 2 unimodal map `f(x) = 3/4 - (1/8) * |2x - 1|` on `[0, 1]`, mapping `[0, 1]`
into `[5/8, 3/4]` strictly above the critical point `c₀ = 1/2`. -/
noncomputable def ce2Map (x : ℝ) : ℝ :=
  3 / 4 - (1 / 8) * |2 * x - 1|

/-- Definitional expansion of `ce2Map`. -/
theorem ce2Map_def : ce2Map = fun x : ℝ ↦ 3 / 4 - (1 / 8) * |2 * x - 1| := by
  unfold ce2Map; rfl

/-- Applied expansion of `ce2Map`. -/
@[simp]
theorem ce2Map_apply (x : ℝ) : ce2Map x = 3 / 4 - (1 / 8) * |2 * x - 1| := by
  unfold ce2Map; rfl

private lemma ce2Map_mem_range_of_mem_Icc {x : ℝ} (hx : x ∈ Icc 0 1) :
    ce2Map x ∈ Icc (5 / 8 : ℝ) (3 / 4) := by
  have habs : |2 * x - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hnn : 0 ≤ |2 * x - 1| := abs_nonneg _
  rw [ce2Map_apply]
  constructor <;> linarith

/-- `ce2Map` is a positive-shape 1-modal map on `[0, 1]` with critical point `1 / 2`. -/
theorem ce2Map_isMultimodal :
    IsMultimodal ce2Map 0 1 1 (fun _ : Fin 1 ↦ 1 / 2) true := by
  let c : Fin 1 → ℝ := fun _ ↦ 1 / 2
  have hbp0 : bp (0 : ℝ) 1 c 0 = 0 := bp_zero 0 1 c
  have hbp1 : bp (0 : ℝ) 1 c 1 = 1 / 2 := bp_succ_eq_c 0 1 c (j := 0) Nat.one_pos
  have hbp2 : bp (0 : ℝ) 1 c 2 = 1 := bp_last 0 1 c
  refine ⟨Nat.one_pos, zero_lt_one, fun i j h ↦ by omega,
    fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_, ?_, fun j ↦ ?_⟩
  · rw [ce2Map_def]
    exact continuousOn_const.sub (continuousOn_const.mul
      ((continuousOn_const.mul continuousOn_id).sub continuousOn_const).abs)
  · intro x hx
    have hmem := ce2Map_mem_range_of_mem_Icc hx
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  · fin_cases j
    · split_ifs with hcond
      · change StrictMonoOn ce2Map (Icc (bp 0 1 c 0) (bp 0 1 c 1))
        rw [hbp0, hbp1]
        intro x hx y hy hxy
        have hx' : |2 * x - 1| = -(2 * x - 1) := abs_of_nonpos (by linarith [hx.2])
        have hy' : |2 * y - 1| = -(2 * y - 1) := abs_of_nonpos (by linarith [hy.2])
        rw [ce2Map_apply, ce2Map_apply, hx', hy']
        linarith
      · exfalso; revert hcond; decide
    · split_ifs with hcond
      · exfalso; revert hcond; decide
      · change StrictAntiOn ce2Map (Icc (bp 0 1 c 1) (bp 0 1 c 2))
        rw [hbp1, hbp2]
        intro x hx y hy hxy
        have hx' : |2 * x - 1| = 2 * x - 1 := abs_of_nonneg (by linarith [hx.1])
        have hy' : |2 * y - 1| = 2 * y - 1 := abs_of_nonneg (by linarith [hy.1])
        rw [ce2Map_apply, ce2Map_apply, hx', hy']
        linarith

/-- `ce2Map` is not boundary-anchored on `[0, 1]` (`ce2Map 0 = 5 / 8`). -/
theorem ce2Map_not_isBoundaryAnchored : ¬ IsBoundaryAnchored ce2Map 0 1 := by
  rw [isBoundaryAnchored_def]
  rintro ⟨h0, -⟩
  rcases h0 with h | h <;> norm_num [ce2Map_apply] at h

private lemma ce2Map_iterate_mem_range {x : ℝ} (hx : x ∈ Icc 0 1) {ν : ℕ} (hν : 1 ≤ ν) :
    ce2Map^[ν] x ∈ Icc (5 / 8 : ℝ) (3 / 4) := by
  obtain ⟨k, rfl⟩ : ∃ k, ν = k + 1 := ⟨ν - 1, by omega⟩
  rw [Function.iterate_succ_apply']
  exact ce2Map_mem_range_of_mem_Icc (ce2Map_isMultimodal.mapsTo_iterate k hx)

private lemma ce2Map_transversalCount_pos {ν : ℕ} (hν : 1 ≤ ν) (i : Fin 1) :
    transversalCount ce2Map 0 1 (fun _ : Fin 1 ↦ 1 / 2) i ν = 0 := by
  have hemp : transversalPts ce2Map 0 1 (fun _ : Fin 1 ↦ 1 / 2) i ν = ∅ := by
    ext x
    simp only [mem_transversalPts_iff, mem_empty_iff_false, iff_false, not_and]
    intro hx hhit _
    have hmem := ce2Map_iterate_mem_range (Ioo_subset_Icc_self hx) hν
    linarith [hmem.1, hhit]
  rw [transversalCount_def, hemp, Set.ncard_empty]

private lemma ce2Map_sumTransversal_pos {ν : ℕ} (hν : 1 ≤ ν) :
    sumTransversal ce2Map 0 1 (fun _ : Fin 1 ↦ 1 / 2) ν = 0 := by
  rw [sumTransversal_def, Fin.sum_univ_one]
  exact ce2Map_transversalCount_pos hν 0

private lemma ce2Map_lapNumber_pos {ν : ℕ} (hν : 1 ≤ ν) :
    Dynamics.lapNumber (ce2Map^[ν]) 0 1 = 2 := by
  induction ν, hν using Nat.le_induction with
  | base => exact lapNumber_iterate_one ce2Map_isMultimodal
  | succ ν hν ih =>
    rw [lapNumber_iterate_succ ce2Map_isMultimodal ν, ih, ce2Map_sumTransversal_pos hν]

/-- `ce2Map` has zero Bowen–Dinaburg topological entropy on `[0, 1]`. -/
theorem ce2Map_coverEntropy : Dynamics.coverEntropy ce2Map (Icc 0 1) = 0 := by
  have hf := ce2Map_isMultimodal
  rw [Dynamics.coverEntropy_Icc_eq_lapGrowthRate hf.hab.le hf.hf_cont hf.hf_maps
    hf.isPiecewiseMonotoneOnIcc]
  have ht1 := Dynamics.tendsto_log_lapNumber_div_atTop hf.isPiecewiseMonotoneOnIcc hf.hf_cont
    hf.hf_maps
  have ht2 : Tendsto (fun ν : ℕ ↦ Real.log 2 / (ν : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := Real.log 2)).mul
      tendsto_one_div_atTop_nhds_zero_nat
  have hev : (fun ν : ℕ ↦ Real.log (Dynamics.lapNumber (ce2Map^[ν]) 0 1 : ℝ) / (ν : ℝ)) =ᶠ[atTop]
      fun ν : ℕ ↦ Real.log 2 / (ν : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with ν hν
    rw [ce2Map_lapNumber_pos hν]
    norm_num
  have hrate : Dynamics.lapGrowthRate ce2Map 0 1 = 0 :=
    tendsto_nhds_unique ht1 (ht2.congr' hev.symm)
  simp [hrate]

private lemma ce2Map_minMaxSeq {κ : ℕ} (hκ : 1 ≤ κ) :
    minMaxSeq ce2Map 0 1 (fun _ : Fin 1 ↦ 1 / 2) 0 κ =
      ⟨if Even κ then .min else .max, .interval 1⟩ := by
  let c : Fin 1 → ℝ := fun _ ↦ 1 / 2
  have hc0 : c 0 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (ce2Map_isMultimodal.hc_mem 0)
  have hexp : ∀ n : ℕ, 1 ≤ n → kneadingSeq ce2Map 0 1 c 0 n = .interval 1 := by
    intro n hn
    rw [kneadingSeq_def, itinerary_eq_interval_iff ce2Map_isMultimodal hc0 n 1]
    have hmem := ce2Map_iterate_mem_range hc0 hn
    change ce2Map^[n] (c 0) ∈ lapInterval 0 1 c (Fin.last 1)
    rw [lapInterval_last 0 1 Nat.one_pos c, bp_castSucc_eq_c 0 1 c (by simp)]
    dsimp only [c] at hmem ⊢
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  induction κ, hκ using Nat.le_induction with
  | base =>
    ext
    · rw [minMaxSeq_one_base ce2Map_isMultimodal 0, minMaxInitBase_true]
      simp
    · rw [minMaxSeq_exp, hexp 1 le_rfl]
  | succ κ hκ ih =>
    ext
    · rw [minMaxSeq_succ_base ce2Map_isMultimodal 0 hκ, ih]
      by_cases hev : Even κ
      · have hodd : ¬ Even (κ + 1) := by simpa [Nat.even_add_one] using hev
        simp only [hev, hodd, ↓reduceIte, minMaxTransitionBase_interval_min]
        decide
      · have hev1 : Even (κ + 1) := by simpa [Nat.even_add_one] using hev
        simp only [hev, hev1, ↓reduceIte, minMaxTransitionBase_interval_max]
        decide
    · rw [minMaxSeq_exp, hexp (κ + 1) (by omega)]

/-- **Errata Counterexample 2** (`SIMPLIFIEDALGOarXiv2022.tex:587`, standard Lean axioms only):
for the non-boundary-anchored unimodal map `ce2Map`, both `s_{2m+1}` and `S_{2m+1}` vanish at
every odd iterate `ν = 2 * m + 1`. Consequently `(s_ν + S_ν) / l = 0` infinitely often, so the
literal unanchored formula `(efficient)` fails because `log((s_ν + S_ν) / l)` lies outside
`(0, ∞)` (`-∞` in `EReal`) at every odd iterate. -/
theorem refute_unanchored_theorem4 :
    ∀ m : ℕ,
      sumTransversal ce2Map 0 1 (fun _ : Fin 1 ↦ 1 / 2) (2 * m + 1) = 0 ∧
        sumBadContribution ce2Map 0 1 (fun _ : Fin 1 ↦ 1 / 2) (2 * m + 1) = 0 := by
  intro m
  let c : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let ν : ℕ := 2 * m + 1
  have hν : 1 ≤ ν := by omega
  refine ⟨ce2Map_sumTransversal_pos hν, ?_⟩
  rw [sumBadContribution_def, Fin.sum_univ_one, badContribution_def]
  have hzero : ∀ p ∈ badIndexSet ce2Map 0 1 c 0 ν,
      transversalCount ce2Map 0 1 c p.1 (ν - p.2) = 0 := by
    rintro ⟨k, κ⟩ hp
    rw [mem_badIndexSet_iff] at hp
    rcases hp with ⟨h1κ, hκν, hbad⟩
    have hk0 : k = 0 := Fin.ext (by omega)
    subst hk0
    have hne : κ ≠ ν := by
      intro hEq
      subst hEq
      have hodd : ¬ Even ν := by
        dsimp [ν]
        exact Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
      rw [ce2Map_minMaxSeq h1κ] at hbad
      simp only [hodd, ↓reduceIte, mem_badSyms_iff, reduceCtorEq, false_and, or_false,
        true_and, exists_false] at hbad
      rcases hbad with ⟨j, hj, hj0⟩
      have hj1 : j = 1 := ItinerarySym.interval.inj hj.symm
      subst hj1
      simp at hj0
    exact ce2Map_transversalCount_pos (by omega) 0
  rw [Finset.sum_eq_zero hzero, mul_zero]

end Counterexample2

/-! ### Sharp Theorem 4 (`SIMPLIFIEDALGOarXiv2022.tex:585-592`) -/

section Theorem4

/-- Algebraic sum expansion in Theorem 4 (`SIMPLIFIEDALGOarXiv2022.tex:589-591`):
$s_\nu + S_\nu = \sum_{i=0}^{l-1} \left(s_\nu^i + 2 \sum_{(k,\kappa) \in K_\nu^i}
s_{\nu-\kappa}^k\right)$. -/
theorem theorem4_sum_formula (f : ℝ → ℝ) (a b : ℝ) {l : ℕ} (c : Fin l → ℝ) (ν : ℕ) :
    sumTransversal f a b c ν + sumBadContribution f a b c ν =
      ∑ i : Fin l, (transversalCount f a b c i ν +
        2 * ∑ p ∈ badIndexSet f a b c i ν, transversalCount f a b c p.1 (ν - p.2)) := by
  rw [sumTransversal_def, sumBadContribution_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [badContribution_def]

/-- **Sharp Theorem 4 (boundary-anchored case)** (`SIMPLIFIEDALGOarXiv2022.tex:585-592`): for any
boundary-anchored $l$-modal map $f$ (positive or negative shape), $s_\nu + S_\nu > 0$ for all
$\nu \ge 1$ and $\frac{1}{\nu} \log \frac{s_\nu + S_\nu}{l} \to h_{\mathrm{top}}(f; [a, b])$. -/
theorem theorem4_of_isBoundaryAnchored {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ}
    {posShape : Bool} (hf : IsMultimodal f a b l c posShape) (hba : IsBoundaryAnchored f a b) :
    (∀ ν ≥ 1, 0 < sumTransversal f a b c ν + sumBadContribution f a b c ν) ∧
      Filter.Tendsto
        (fun ν : ℕ ↦
          Real.log (((sumTransversal f a b c ν + sumBadContribution f a b c ν : ℕ) : ℝ) /
            (l : ℝ)) / (ν : ℝ))
        Filter.atTop (𝓝 (Dynamics.coverEntropy f (Icc a b)).toReal) := by
  refine ⟨fun ν _hν ↦ ?_, ?_⟩
  · rw [sumTransversal_add_sumBadContribution_eq_of_isBoundaryAnchored hf hba ν]
    exact Nat.mul_pos hf.hl_pos (Nat.add_pos_left Nat.one_pos _)
  · have heq : (fun ν : ℕ ↦
        Real.log (((sumTransversal f a b c ν + sumBadContribution f a b c ν : ℕ) : ℝ) /
          (l : ℝ)) / (ν : ℝ)) =
        fun ν : ℕ ↦ Real.log (Dynamics.lapNumber (f^[ν]) a b : ℝ) / (ν : ℝ) := by
      ext ν
      rw [← lapNumber_eq_div_of_isBoundaryAnchored hf hba ν]
    rw [heq]
    exact Dynamics.tendsto_log_lapNumber_div_coverEntropy hf.hab.le hf.hf_cont hf.hf_maps
      hf.isPiecewiseMonotoneOnIcc

/-- **Sharp Theorem 4 (positive-entropy raw case)** (`SIMPLIFIEDALGOarXiv2022.tex:585-592`): for
any $l$-modal map $f$ (without boundary anchoring) having strictly positive topological entropy,
$\frac{1}{\nu} \log \frac{s_\nu + S_\nu}{l} \to h_{\mathrm{top}}(f; [a, b])$. -/
theorem theorem4_of_pos_entropy {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ} {posShape : Bool}
    (hf : IsMultimodal f a b l c posShape) (hpos : 0 < Dynamics.coverEntropy f (Icc a b)) :
    Filter.Tendsto
      (fun ν : ℕ ↦
        Real.log (((sumTransversal f a b c ν + sumBadContribution f a b c ν : ℕ) : ℝ) /
          (l : ℝ)) / (ν : ℝ))
      Filter.atTop (𝓝 (Dynamics.coverEntropy f (Icc a b)).toReal) := by
  let h : ℝ := (Dynamics.coverEntropy f (Icc a b)).toReal
  have htop : Dynamics.coverEntropy f (Icc a b) < ⊤ :=
    Dynamics.coverEntropy_Icc_lt_top_of_isPiecewiseMonotone hf.hab.le hf.hf_cont hf.hf_maps
      hf.isPiecewiseMonotoneOnIcc
  have hcoe : (h : EReal) = Dynamics.coverEntropy f (Icc a b) :=
    EReal.coe_toReal htop.ne (lt_of_lt_of_le EReal.bot_lt_zero hpos.le).ne'
  have hh_pos : 0 < h := EReal.coe_pos.mp (hcoe.symm ▸ hpos)
  have ht_lap : Tendsto (fun ν : ℕ ↦ Real.log (Dynamics.lapNumber (f^[ν]) a b : ℝ) / (ν : ℝ))
      atTop (𝓝 h) :=
    Dynamics.tendsto_log_lapNumber_div_coverEntropy hf.hab.le hf.hf_cont hf.hf_maps
      hf.isPiecewiseMonotoneOnIcc
  have hev_half : ∀ᶠ ν : ℕ in atTop,
      h / 2 < Real.log (Dynamics.lapNumber (f^[ν]) a b : ℝ) / (ν : ℝ) :=
    ht_lap (Ioi_mem_nhds (by linarith))
  have hev_nu : ∀ᶠ ν : ℕ in atTop, Real.log 4 / (h / 2) < (ν : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (Real.log 4 / (h / 2)))
  have hev_L : ∀ᶠ ν : ℕ in atTop, 4 ≤ Dynamics.lapNumber (f^[ν]) a b := by
    filter_upwards [eventually_ge_atTop 1, hev_half, hev_nu] with ν hν1 hhalf hnu
    have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν1
    have h1 : Real.log 4 < (h / 2) * (ν : ℝ) := by
      linarith [(div_lt_iff₀ (by linarith)).mp hnu]
    have h2 : (h / 2) * (ν : ℝ) < Real.log (Dynamics.lapNumber (f^[ν]) a b : ℝ) :=
      (lt_div_iff₀ hν_pos).mp hhalf
    have hL_pos : (0 : ℝ) < (Dynamics.lapNumber (f^[ν]) a b : ℝ) := by
      exact_mod_cast
        (hf.isPiecewiseMonotoneOnIcc.iterate hf.hf_cont hf.hf_maps hν1).one_le_lapNumber
    have hlt : (4 : ℝ) < (Dynamics.lapNumber (f^[ν]) a b : ℝ) :=
      (Real.log_lt_log_iff (by norm_num) hL_pos).mp (h1.trans h2)
    exact_mod_cast hlt.le
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hf.hl_pos
  let loSeq : ℕ → ℝ := fun ν ↦
    (Real.log (Dynamics.lapNumber (f^[ν]) a b : ℝ) - Real.log 2) / (ν : ℝ)
  have ht_lo : Tendsto loSeq atTop (𝓝 h) := by
    have hdiv2 : Tendsto (fun ν : ℕ ↦ Real.log 2 / (ν : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := Real.log 2)).mul
        tendsto_one_div_atTop_nhds_zero_nat
    have heq_lo : loSeq = fun ν : ℕ ↦
        Real.log (Dynamics.lapNumber (f^[ν]) a b : ℝ) / (ν : ℝ) - Real.log 2 / (ν : ℝ) := by
      ext ν; dsimp [loSeq]; ring
    rw [heq_lo]
    simpa using ht_lap.sub hdiv2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_lo ht_lap ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hev_L] with ν _hν1 hL4
    have hbd := (sumTransversal_add_sumBadContribution_bounds hf ν).1
    have hL_real : (4 : ℝ) ≤ (Dynamics.lapNumber (f^[ν]) a b : ℝ) := by exact_mod_cast hL4
    have hL_pos : (0 : ℝ) < (Dynamics.lapNumber (f^[ν]) a b : ℝ) := by linarith
    have hcast : (l : ℝ) * (Dynamics.lapNumber (f^[ν]) a b : ℝ) ≤
        ((sumTransversal f a b c ν + sumBadContribution f a b c ν : ℕ) : ℝ) + 2 * (l : ℝ) := by
      exact_mod_cast hbd
    have hhalf_le : (Dynamics.lapNumber (f^[ν]) a b : ℝ) / 2 ≤
        ((sumTransversal f a b c ν + sumBadContribution f a b c ν : ℕ) : ℝ) / (l : ℝ) := by
      have h1 : (Dynamics.lapNumber (f^[ν]) a b : ℝ) / 2 ≤
          (Dynamics.lapNumber (f^[ν]) a b : ℝ) - 2 := by linarith
      have h2 : (Dynamics.lapNumber (f^[ν]) a b : ℝ) - 2 ≤
          ((sumTransversal f a b c ν + sumBadContribution f a b c ν : ℕ) : ℝ) / (l : ℝ) :=
        (le_div_iff₀ hl_pos).mpr (by linarith)
      exact h1.trans h2
    have hlog : Real.log (Dynamics.lapNumber (f^[ν]) a b : ℝ) - Real.log 2 ≤
        Real.log (((sumTransversal f a b c ν + sumBadContribution f a b c ν : ℕ) : ℝ) /
          (l : ℝ)) := by
      rw [← Real.log_div hL_pos.ne' (by norm_num)]
      exact Real.log_le_log (by positivity) hhalf_le
    exact div_le_div_of_nonneg_right hlog (Nat.cast_nonneg ν)
  · filter_upwards [hev_L] with ν hL4
    let N := sumTransversal f a b c ν + sumBadContribution f a b c ν
    have hbd1 := (sumTransversal_add_sumBadContribution_bounds hf ν).1
    have hbd2 := (sumTransversal_add_sumBadContribution_bounds hf ν).2
    have hN_pos : 0 < N := by
      have hl := hf.hl_pos
      have hmul : 4 * l ≤ l * Dynamics.lapNumber (f^[ν]) a b := by nlinarith
      omega
    have hN_real_pos : (0 : ℝ) < (N : ℝ) / (l : ℝ) := div_pos (Nat.cast_pos.mpr hN_pos) hl_pos
    have hdiv_le : (N : ℝ) / (l : ℝ) ≤ (Dynamics.lapNumber (f^[ν]) a b : ℝ) :=
      (div_le_iff₀ hl_pos).mpr (by exact_mod_cast hbd2.trans_eq (mul_comm l _))
    exact div_le_div_of_nonneg_right (Real.log_le_log hN_real_pos hdiv_le) (Nat.cast_nonneg ν)

/-- Exact Bowen–Dinaburg entropy preservation under the constructive boundary-anchored extension
`extMap`: $h_{\mathrm{top}}(\mathrm{extMap}(f); [a - 1, b + 1]) = h_{\mathrm{top}}(f; [a, b])$. -/
theorem coverEntropy_extMap_eq {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ} {posShape : Bool}
    (hf : IsMultimodal f a b l c posShape) :
    Dynamics.coverEntropy (extMap f a b l posShape) (Icc (a - 1) (b + 1)) =
      Dynamics.coverEntropy f (Icc a b) := by
  let F := extMap f a b l posShape
  have hF := extMap_isMultimodal hf
  rw [Dynamics.coverEntropy_Icc_eq_lapGrowthRate hF.hab.le hF.hf_cont hF.hf_maps
      hF.isPiecewiseMonotoneOnIcc,
    Dynamics.coverEntropy_Icc_eq_lapGrowthRate hf.hab.le hf.hf_cont hf.hf_maps
      hf.isPiecewiseMonotoneOnIcc]
  congr 1
  have ht_f := Dynamics.tendsto_log_lapNumber_div_atTop
    hf.isPiecewiseMonotoneOnIcc hf.hf_cont hf.hf_maps
  have ht_F := Dynamics.tendsto_log_lapNumber_div_atTop
    hF.isPiecewiseMonotoneOnIcc hF.hf_cont hF.hf_maps
  have h_le : Dynamics.lapGrowthRate f a b ≤ Dynamics.lapGrowthRate F (a - 1) (b + 1) := by
    refine le_of_tendsto_of_tendsto ht_f ht_F ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hf_pos : (0 : ℝ) < (Dynamics.lapNumber (f^[n]) a b : ℝ) := by
      exact_mod_cast
        (hf.isPiecewiseMonotoneOnIcc.iterate hf.hf_cont hf.hf_maps hn).one_le_lapNumber
    exact div_le_div_of_nonneg_right
      (Real.log_le_log hf_pos (by exact_mod_cast lapNumber_le_lapNumber_extMap hf n))
      (Nat.cast_nonneg n)
  let C : ℝ := 2 * (l + 3 : ℝ) + 4
  have hC_pos : 0 < C := by positivity
  have h_sqrt_tend :
      Tendsto (fun n : ℕ ↦ 2 * Real.sqrt C / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
    have h_inf : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro B
      refine ⟨Nat.ceil (max B 0 ^ 2) + 1, fun n hn ↦ ?_⟩
      have h1 : max B 0 ^ 2 ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (max B 0 ^ 2) ≤ n))
      exact (le_max_left B 0).trans (Real.le_sqrt_of_sq_le h1)
    simpa using tendsto_const_nhds.div_atTop h_inf
  have h_err_tend : Tendsto
      (fun n : ℕ ↦ Real.log ((2 * n * (l + 3) + 4 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_sqrt_tend ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n _hn
      refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg n)
      exact_mod_cast (by omega : 1 ≤ 2 * n * (l + 3) + 4)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hpoly_pos : (0 : ℝ) < ((2 * n * (l + 3) + 4 : ℕ) : ℝ) := by positivity
      have hpoly_le : ((2 * n * (l + 3) + 4 : ℕ) : ℝ) ≤ C * (n : ℝ) := by
        push_cast
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        dsimp only [C]; nlinarith
      have hCn_pos : 0 < C * (n : ℝ) := mul_pos hC_pos hn_pos
      have hsqrt_pos : 0 < Real.sqrt (C * (n : ℝ)) := Real.sqrt_pos.mpr hCn_pos
      have hlog1 : Real.log ((2 * n * (l + 3) + 4 : ℕ) : ℝ) ≤ Real.log (C * (n : ℝ)) :=
        Real.log_le_log hpoly_pos hpoly_le
      have hlog2 : Real.log (C * (n : ℝ)) ≤ 2 * Real.sqrt (C * (n : ℝ)) := by
        calc Real.log (C * (n : ℝ))
            = Real.log (Real.sqrt (C * (n : ℝ)) * Real.sqrt (C * (n : ℝ))) := by
              rw [Real.mul_self_sqrt hCn_pos.le]
          _ = 2 * Real.log (Real.sqrt (C * (n : ℝ))) := by
              rw [Real.log_mul hsqrt_pos.ne' hsqrt_pos.ne']; ring
          _ ≤ 2 * (Real.sqrt (C * (n : ℝ)) - 1) := by
              gcongr; exact Real.log_le_sub_one_of_pos hsqrt_pos
          _ ≤ 2 * Real.sqrt (C * (n : ℝ)) := by linarith
      have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hdiv : 2 * Real.sqrt (C * (n : ℝ)) / (n : ℝ) =
          2 * Real.sqrt C / Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_mul hC_pos.le]
        calc 2 * (Real.sqrt C * Real.sqrt (n : ℝ)) / (n : ℝ)
            = 2 * (Real.sqrt C * Real.sqrt (n : ℝ)) /
                (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
              rw [Real.mul_self_sqrt hn_pos.le]
          _ = 2 * Real.sqrt C / Real.sqrt (n : ℝ) := by field_simp [hsqrt_n_pos.ne']
      exact (div_le_div_of_nonneg_right (hlog1.trans hlog2) hn_pos.le).trans_eq hdiv
  have ht_rhs := h_err_tend.add ht_f
  have h_ge : Dynamics.lapGrowthRate F (a - 1) (b + 1) ≤ Dynamics.lapGrowthRate f a b := by
    have h_le' := le_of_tendsto_of_tendsto ht_F ht_rhs ?_
    · simpa using h_le'
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hf_pos : (0 : ℝ) < (Dynamics.lapNumber (f^[n]) a b : ℝ) := by
        exact_mod_cast
          (hf.isPiecewiseMonotoneOnIcc.iterate hf.hf_cont hf.hf_maps hn).one_le_lapNumber
      have hF_pos : (0 : ℝ) < (Dynamics.lapNumber (F^[n]) (a - 1) (b + 1) : ℝ) := by
        exact_mod_cast
          (hF.isPiecewiseMonotoneOnIcc.iterate hF.hf_cont hF.hf_maps hn).one_le_lapNumber
      have hpoly_pos : (0 : ℝ) < ((2 * n * (l + 3) + 4 : ℕ) : ℝ) := by positivity
      have h_real : (Dynamics.lapNumber (F^[n]) (a - 1) (b + 1) : ℝ) ≤
          ((2 * n * (l + 3) + 4 : ℕ) : ℝ) * (Dynamics.lapNumber (f^[n]) a b : ℝ) := by
        exact_mod_cast lapNumber_extMap_le hf hn
      calc Real.log (Dynamics.lapNumber (F^[n]) (a - 1) (b + 1) : ℝ) / (n : ℝ)
          ≤ Real.log (((2 * n * (l + 3) + 4 : ℕ) : ℝ) *
              (Dynamics.lapNumber (f^[n]) a b : ℝ)) / (n : ℝ) :=
            div_le_div_of_nonneg_right (Real.log_le_log hF_pos h_real) (Nat.cast_nonneg n)
        _ = Real.log ((2 * n * (l + 3) + 4 : ℕ) : ℝ) / (n : ℝ) +
              Real.log (Dynamics.lapNumber (f^[n]) a b : ℝ) / (n : ℝ) := by
            rw [Real.log_mul hpoly_pos.ne' hf_pos.ne', add_div]
  exact le_antisymm h_ge h_le

/-- **Sharp Theorem 4 (general case via `extMap`)** (`SIMPLIFIEDALGOarXiv2022.tex:585-592`):
for any $l$-modal map $f$ (positive or negative shape, without assuming boundary anchoring or
positive entropy), applying the formula to its boundary-anchored extension
$F = \mathrm{extMap}(f)$ yields convergence to $h_{\mathrm{top}}(f; [a, b])$. -/
theorem theorem4_via_extMap {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ} {posShape : Bool}
    (hf : IsMultimodal f a b l c posShape) :
    let F := extMap f a b l posShape
    Filter.Tendsto
      (fun ν : ℕ ↦
        Real.log (((sumTransversal F (a - 1) (b + 1) c ν +
          sumBadContribution F (a - 1) (b + 1) c ν : ℕ) : ℝ) / (l : ℝ)) / (ν : ℝ))
      Filter.atTop (𝓝 (Dynamics.coverEntropy f (Icc a b)).toReal) := by
  intro F
  have h := (theorem4_of_isBoundaryAnchored (extMap_isMultimodal hf)
    (extMap_isBoundaryAnchored hf)).2
  simpa only [coverEntropy_extMap_eq hf] using h

end Theorem4

/-! ### Remark R2 (`SIMPLIFIEDALGOarXiv2022.tex:727-733`) -/

section RemarkR2

/-- **Remark R2** (`SIMPLIFIEDALGOarXiv2022.tex:727-733`): for every $l$-modal map $f$ and every
$\nu \ge 1$, the true topological entropy is bounded above by $\frac{1}{\nu}\log \ell_\nu$. -/
theorem remark_R2_lapNumber_upper {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ} {posShape : Bool}
    (hf : IsMultimodal f a b l c posShape) {ν : ℕ} (hν : 1 ≤ ν) :
    (Dynamics.coverEntropy f (Icc a b)).toReal ≤
        Real.log (Dynamics.lapNumber (f^[ν]) a b : ℝ) / (ν : ℝ) := by
  rw [← Dynamics.lapGrowthRate_eq_toReal_coverEntropy hf.hab.le hf.hf_cont hf.hf_maps
    hf.isPiecewiseMonotoneOnIcc, Dynamics.lapGrowthRate_def]
  refine csInf_le ?_ ⟨ν, mem_Ici.mpr hν, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  have hn_ge := (hf.isPiecewiseMonotoneOnIcc.iterate hf.hf_cont hf.hf_maps hn).one_le_lapNumber
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn_ge)) (Nat.cast_nonneg n)

/-- **Remark R2** (`SIMPLIFIEDALGOarXiv2022.tex:727-733`, lap-sum estimate): whenever
$s_\nu + S_\nu > 0$ ($\nu \ge 1$), $\frac{1}{\nu}\log\frac{s_\nu + S_\nu}{l} \le
\frac{1}{\nu}\log \ell_\nu$. -/
theorem remark_R2_lapNumber_upper_sum {f : ℝ → ℝ} {a b : ℝ} {l : ℕ} {c : Fin l → ℝ}
    {posShape : Bool} (hf : IsMultimodal f a b l c posShape) {ν : ℕ} (hν : 1 ≤ ν)
    (hN_pos : 0 < sumTransversal f a b c ν + sumBadContribution f a b c ν) :
    Real.log (((sumTransversal f a b c ν + sumBadContribution f a b c ν : ℕ) : ℝ) /
        (l : ℝ)) / (ν : ℝ) ≤
      Real.log (Dynamics.lapNumber (f^[ν]) a b : ℝ) / (ν : ℝ) := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hf.hl_pos
  have hν_nonneg : (0 : ℝ) ≤ (ν : ℝ) := (Nat.cast_pos.mpr hν).le
  have hN_real_pos :
      (0 : ℝ) < ((sumTransversal f a b c ν + sumBadContribution f a b c ν : ℕ) : ℝ) / (l : ℝ) :=
    div_pos (Nat.cast_pos.mpr hN_pos) hl_pos
  have hbd := (sumTransversal_add_sumBadContribution_bounds hf ν).2
  have hdiv_le :
      ((sumTransversal f a b c ν + sumBadContribution f a b c ν : ℕ) : ℝ) / (l : ℝ) ≤
        (Dynamics.lapNumber (f^[ν]) a b : ℝ) :=
    (div_le_iff₀ hl_pos).mpr (by exact_mod_cast hbd.trans_eq (mul_comm l _))
  exact div_le_div_of_nonneg_right (Real.log_le_log hN_real_pos hdiv_le) hν_nonneg

/-- **Remark R2** (`SIMPLIFIEDALGOarXiv2022.tex:727-733`) for boundary-anchored multimodal maps:
both $h(f)$ and $\frac{1}{\nu}\log\frac{s_\nu + S_\nu}{l}$ are bounded above by
$\frac{1}{\nu}\log \ell_\nu$ with $s_\nu + S_\nu > 0$. -/
theorem remark_R2_lapNumber_upper_of_isBoundaryAnchored {f : ℝ → ℝ} {a b : ℝ} {l : ℕ}
    {c : Fin l → ℝ} {posShape : Bool} (hf : IsMultimodal f a b l c posShape)
    (hba : IsBoundaryAnchored f a b) {ν : ℕ} (hν : 1 ≤ ν) :
    (Dynamics.coverEntropy f (Icc a b)).toReal ≤
        Real.log (Dynamics.lapNumber (f^[ν]) a b : ℝ) / (ν : ℝ) ∧
      Real.log (((sumTransversal f a b c ν + sumBadContribution f a b c ν : ℕ) : ℝ) /
          (l : ℝ)) / (ν : ℝ) ≤
        Real.log (Dynamics.lapNumber (f^[ν]) a b : ℝ) / (ν : ℝ) := by
  have hL_ge : 1 ≤ Dynamics.lapNumber (f^[ν]) a b :=
    (hf.isPiecewiseMonotoneOnIcc.iterate hf.hf_cont hf.hf_maps hν).one_le_lapNumber
  have hN_pos : 0 < sumTransversal f a b c ν + sumBadContribution f a b c ν := by
    rw [← lapNumber_mul_eq_of_isBoundaryAnchored hf hba ν]
    exact Nat.mul_pos hL_ge hf.hl_pos
  exact ⟨remark_R2_lapNumber_upper hf hν, remark_R2_lapNumber_upper_sum hf hν hN_pos⟩

end RemarkR2

end Papers.arxiv_2204_05722
