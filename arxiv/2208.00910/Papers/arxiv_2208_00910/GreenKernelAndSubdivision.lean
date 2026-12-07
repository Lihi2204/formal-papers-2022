module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Casadio Tarabusi, Massimo A.
   Picardello, "Spherical functions and spectrum of the Laplacian on semi-homogeneous trees",
   arXiv:2208.00910, https://arxiv.org/abs/2208.00910, DOI:
   https://doi.org/10.1007/s11118-025-10244-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00910.HaagerupBounds
public import Papers.arxiv_2208_00910.ResolventSeries
public import Papers.arxiv_2208_00910.GeneralizedHittingAsymptotics
public import Papers.arxiv_2208_00910.RadialWalk
public import PaperLib.Combinatorics.SimpleGraph.SemiHomogeneousTree
public import PaperLib.Probability.TreeHeatKernel.SemiHomogeneousBoundary

/-!
# Zero in the Spectrum, Semi-Homogeneous Green Kernel, and Barycentric Subdivision

Formalization of `0` in the `ℓ²`-spectrum (`cor:0_is_in_the_l^2_spectrum`) and `ℓ^p`-spectrum
for `p > p_c`, the semi-homogeneous Green kernel `greenKernel` and its resolvent/nonvanishing
properties (`cor:G_and_F_non-zero`), and the barycentric subdivision bijection
(`rem:barycentric_subdivision`) from Casadio Tarabusi and Picardello (`arXiv:2208.00910v2`) under
standard Lean axioms.

## Source correspondence

`ArxiV-Semihomogeneous_spectra_2022-12-18.tex`:
`cor:0_is_in_the_l^2_spectrum`, `cor:G_and_F_non-zero`, and `rem:barycentric_subdivision`.
-/

public section

namespace Papers.arxiv_2208_00910

open SimpleGraph
open scoped ENNReal NNReal

private lemma adj_even_dist_iff {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V)
    {x y : V} (hadj : G.Adj x y) : Even (G.dist o y) ↔ ¬ Even (G.dist o x) := by
  rcases hG.dist_eq_add_one_or_add_one_eq_of_adj o hadj with h | h <;>
    { simp only [h, Nat.even_iff]; omega }

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (φ : β → ℝ) (hφ : ∀ x, 0 ≤ φ x) :
    (∑ x ∈ s.biUnion t, φ x) ≤ ∑ i ∈ s, ∑ x ∈ t i, φ x := by
  classical
  have h1 : (∑ i ∈ s, ∑ x ∈ t i, φ x) =
      ∑ i ∈ s, ∑ x ∈ s.biUnion t, if x ∈ t i then φ x else 0 :=
    Finset.sum_congr rfl fun i hi ↦ (Finset.sum_congr rfl fun x hx ↦ by simp [hx]).trans
      (Finset.sum_subset (Finset.subset_biUnion_of_mem t hi) fun x _ hx ↦ by simp [hx])
  rw [h1, Finset.sum_comm]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  rcases Finset.mem_biUnion.mp hx with ⟨i₀, hi₀, hxi₀⟩
  calc φ x = ∑ i ∈ ({i₀} : Finset α), if x ∈ t i then φ x else 0 := by simp [hxi₀]
    _ ≤ ∑ i ∈ s, if x ∈ t i then φ x else 0 := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.singleton_subset_iff.mpr hi₀) fun _ _ _ ↦ by split_ifs <;> [exact hφ x; rfl]

/-! ### 1. Zero in the Spectrum (`cor:0_is_in_the_l^2_spectrum`) -/

section ZeroInSpectrum

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ}

local notation "S₊[" G ", " o "]" => evenParitySet G o

private lemma zero_mem_spectrum_of_ker_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (T : E →L[ℂ] E) (f : E) (hf : f ≠ 0) (hTf : T f = 0) :
    (0 : ℂ) ∈ spectrum ℂ T := by
  rw [spectrum.mem_iff]; rintro ⟨u, hu⟩
  have h0 : (u : E →L[ℂ] E) f = 0 := by
    simpa [hTf] using congrArg (fun A : E →L[ℂ] E ↦ A f) hu
  have h1 : f = (u⁻¹ : (E →L[ℂ] E)ˣ).val ((u : E →L[ℂ] E) f) := by
    change f = ((u⁻¹ * u : _) : E →L[ℂ] E) f
    simp
  rw [h0, map_zero] at h1; exact hf h1

private lemma zero_mem_spectrum_laplacianCLM_of_memℓp
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hmem : Memℓp (sphericalFunc h 0) p) :
    (0 : ℂ) ∈ spectrum ℂ (laplacianCLM h p) := by
  let f₀ : lp (fun _ : V ↦ ℂ) p := ⟨sphericalFunc h 0, hmem⟩
  refine zero_mem_spectrum_of_ker_ne_zero (laplacianCLM h p) f₀ ?_ ?_
  · intro hf0
    have ho : sphericalFunc h 0 o = 0 :=
      congrArg (fun g : lp (fun _ : V ↦ ℂ) p ↦ g o) hf0
    exact one_ne_zero ((sphericalFunc_at_root h 0).symm.trans ho)
  · ext v
    rw [laplacianCLM_apply]
    change laplacianAvg G (sphericalFunc h 0) v = 0
    rw [isEigenfunction_sphericalFunc h hqPlus hqMinus 0 v, zero_mul]

/-- For `1 ≤ qPlus, 2 ≤ qMinus` and `pCrit qPlus qMinus < p`, `0` lies in the spectrum of
`laplacianSqPlusCLM h p`. -/
theorem zero_mem_spectrum_laplacianSqPlusCLM_of_gt_pCrit
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hqPlus : 1 ≤ qPlus) (hqMinus : 2 ≤ qMinus)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : ENNReal.ofReal (pCrit qPlus qMinus) < p) :
    (0 : ℂ) ∈ spectrum ℂ (laplacianSqPlusCLM h p) := by
  have hmem := (memℓp_sphericalFunc_zero_iff h hqPlus hqMinus p).mpr hp
  let f : lp (fun _ : ↑S₊[G, o] ↦ ℂ) p := lp.restrictCLM p S₊[G, o] ⟨sphericalFunc h 0, hmem⟩
  refine zero_mem_spectrum_of_ker_ne_zero (laplacianSqPlusCLM h p) f ?_ ?_
  · intro hf0
    have ho : f ⟨o, mem_evenParitySet_iff.mpr (by simp)⟩ = 0 := by rw [hf0]; rfl
    have ho1 : f ⟨o, mem_evenParitySet_iff.mpr (by simp)⟩ = 1 := by
      simp [f, lp.restrictCLM_apply, sphericalFunc_at_root]
    exact one_ne_zero (ho1.symm.trans ho)
  · ext u
    have hex : (lp.extendCLM p S₊[G, o] f : V → ℂ) = sphericalFunc h 0 := by
      ext x; by_cases hx : x ∈ S₊[G, o]
      · simp [f, lp.extendCLM_apply_mem p S₊[G, o] f hx, lp.restrictCLM_apply]
      · rw [lp.extendCLM_apply_notMem p S₊[G, o] f hx,
          sphericalFunc_zero h (by omega : 1 ≤ qMinus) x]
        rw [mem_evenParitySet_iff] at hx
        exact (ite_eq_right_iff.mpr fun he ↦ absurd he hx).symm
    change laplacianSqPlusCLM h p f u = 0; rw [laplacianSqPlusCLM_apply, hex]
    have heig : laplacianAvg G (sphericalFunc h 0) = fun _ ↦ 0 := funext fun w ↦ by
      rw [isEigenfunction_sphericalFunc h hqPlus (by omega) 0 w, zero_mul]
    rw [heig, laplacianAvg_def, Finset.sum_const_zero, mul_zero]

/-- For `1 ≤ qPlus, 1 ≤ qMinus`, `qPlus ≠ qMinus`, and `pCrit (min q_+ q_-) (max q_+ q_-) < p`,
`0` lies in `spectrum ℂ (laplacianCLM h p)`. -/
theorem zero_mem_spectrum_laplacianCLM_of_gt_pCrit
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus)
    (hne : qPlus ≠ qMinus) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : ENNReal.ofReal (pCrit (min qPlus qMinus) (max qPlus qMinus)) < p) :
    (0 : ℂ) ∈ spectrum ℂ (laplacianCLM h p) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hp
    exact zero_mem_spectrum_laplacianCLM_of_memℓp h hqPlus hqMinus
      ((memℓp_sphericalFunc_zero_iff h hqPlus (by omega) p).mpr hp)
  · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hp
    obtain ⟨_v₁, h', _hadj, _, hspec⟩ := exists_reroot_odd_spectrum_eq h p
    rw [hspec]
    exact zero_mem_spectrum_laplacianCLM_of_memℓp h' hqMinus hqPlus
      ((memℓp_sphericalFunc_zero_iff h' hqMinus (by omega) p).mpr hp)

/-- Corollary (`cor:0_is_in_the_l^2_spectrum`): for all `1 ≤ qPlus, 1 ≤ qMinus`, `0` lies in the
`ℓ²`-spectrum of `laplacianCLM`. -/
theorem zero_mem_spectrum_laplacianCLM_two (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) :
    (0 : ℂ) ∈ spectrum ℂ (laplacianCLM h 2) := by
  rcases lt_trichotomy qPlus qMinus with hlt | heq | hgt
  · exact zero_mem_spectrum_laplacianCLM_of_memℓp h hqPlus hqMinus
      ((memℓp_two_sphericalFunc_zero_iff h hqPlus hqMinus).mpr hlt)
  · subst heq
    classical
    rw [spectrum.mem_iff]
    rintro ⟨u, hu⟩
    let R : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2 := u⁻¹.val
    obtain ⟨N, hN⟩ := exists_nat_gt (‖R‖ ^ 2)
    let ψ : V → ℂ := fun v ↦ if G.dist o v ≤ 2 * N then sphericalFunc h 0 v else 0
    have hψ_supp : ∀ v, v ∉ h.isTree.ballFinset o (2 * N) → ψ v = 0 := fun v hv ↦ by
      rw [h.isTree.mem_ballFinset_iff, G.vertexLength_def] at hv
      exact ite_eq_right_iff.mpr fun hle ↦ absurd hle hv
    have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have hmem : Memℓp ψ 2 := (memℓp_gen_iff'' h2pos).mpr ⟨∑ v ∈ h.isTree.ballFinset o (2 * N),
      ‖ψ v‖ ^ 2, Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, fun s ↦ by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      calc ∑ v ∈ s, ‖ψ v‖ ^ 2
          = ∑ v ∈ s ∩ h.isTree.ballFinset o (2 * N), ‖ψ v‖ ^ 2 :=
            (Finset.sum_subset Finset.inter_subset_left fun v hv hn ↦ by
              simp [hψ_supp v fun hb ↦ hn (Finset.mem_inter.mpr ⟨hv, hb⟩)]).symm
        _ ≤ ∑ v ∈ h.isTree.ballFinset o (2 * N), ‖ψ v‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
              fun _ _ _ ↦ sq_nonneg _⟩
    let f : lp (fun _ : V ↦ ℂ) 2 := ⟨ψ, hmem⟩
    have hsumm : Summable fun v : V ↦ ‖ψ v‖ ^ 2 := by
      simpa using (memℓp_gen_iff h2pos).mp hmem
    have hf_sq : (N + 1 : ℝ) ≤ ‖f‖ ^ 2 := by
      have htsum : ‖f‖ ^ 2 = ∑' v : V, ‖ψ v‖ ^ 2 := by
        simpa [f] using lp.norm_rpow_eq_tsum h2pos f
      rw [htsum]
      let S_N : Finset V := (Finset.range (N + 1)).biUnion fun k ↦ h.isTree.levelFinset o (2 * k)
      have hbi : ∑ v ∈ S_N, ‖ψ v‖ ^ 2 =
          ∑ k ∈ Finset.range (N + 1), ∑ v ∈ h.isTree.levelFinset o (2 * k), ‖ψ v‖ ^ 2 :=
        Finset.sum_biUnion fun k₁ _ k₂ _ hne ↦ Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
          rw [h.isTree.mem_levelFinset_iff] at hv₁ hv₂; exact hne (by omega)
      refine le_trans ?_ (hbi ▸ hsumm.sum_le_tsum S_N fun _ _ ↦ sq_nonneg _)
      calc (N + 1 : ℝ) = ∑ _k ∈ Finset.range (N + 1), (1 : ℝ) := by simp
        _ ≤ ∑ k ∈ Finset.range (N + 1), ∑ v ∈ h.isTree.levelFinset o (2 * k), ‖ψ v‖ ^ 2 := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hterm : ∀ v ∈ h.isTree.levelFinset o (2 * k),
              ‖ψ v‖ ^ 2 = ((qPlus : ℝ) ^ (2 * k))⁻¹ := fun v hv ↦ by
            rw [h.isTree.mem_levelFinset_iff] at hv
            have hval : ψ v = sphericalFunc h 0 v :=
              ite_eq_left_iff.mpr fun hn ↦ absurd (by omega) hn
            rw [hval, sphericalFunc_zero h hqMinus v,
              ite_eq_left_iff.mpr fun hn ↦ absurd ⟨k, by omega⟩ hn,
              hv, show 2 * k / 2 = k by omega, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
              one_mul, norm_inv, norm_pow, Complex.norm_natCast, inv_pow, ← pow_mul, mul_comm k 2]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
          cases k with
          | zero => simp
          | succ j =>
            rw [h.card_levelFinset_two_mul_succ j]; push_cast
            have hqp : (0 : ℝ) < qPlus := by exact_mod_cast hqPlus
            have h1 : (((qPlus : ℝ) + 1) * ((qPlus : ℝ) * qPlus) ^ j * qPlus) *
                ((qPlus : ℝ) ^ (2 * (j + 1)))⁻¹ = ((qPlus : ℝ) + 1) / qPlus := by
              rw [← sq, ← pow_mul, show 2 * (j + 1) = 2 * j + 1 + 1 by omega, pow_succ]
              field_simp [hqp.ne']; ring
            rw [h1]; exact (one_le_div hqp).mpr (by linarith)
    have hL_supp : ∀ v : V, G.dist o v ≠ 2 * N + 1 → laplacianCLM h 2 f v = 0 := fun v hv ↦ by
      rw [laplacianCLM_apply]; change laplacianAvg G ψ v = 0; rw [laplacianAvg_def]
      rcases Nat.even_or_odd (G.dist o v) with hev | hodd
      · rw [Finset.sum_eq_zero fun w hw ↦ ?_, mul_zero]
        have hw_odd : ¬ Even (G.dist o w) :=
          (adj_even_dist_iff h.isTree o ((mem_neighborFinset G v w).mp hw).symm).mp hev
        dsimp [ψ]; split_ifs
        · rw [sphericalFunc_zero h hqMinus w]
          exact ite_eq_right_iff.mpr fun he ↦ absurd he hw_odd
        · rfl
      · rcases lt_or_gt_of_ne hv with hlt | hgt
        · have hle : G.dist o v + 1 ≤ 2 * N := by obtain ⟨m, hm⟩ := hodd; omega
          have hsub : ∀ w ∈ G.neighborFinset v, ψ w = sphericalFunc h 0 w := fun w hw ↦ by
            have hadj := (mem_neighborFinset G v w).mp hw
            have hdw : G.dist o w ≤ G.dist o v + 1 :=
              (h.isTree.connected.dist_triangle (v := v)).trans
                (by rw [dist_eq_one_iff_adj.mpr hadj])
            exact ite_eq_left_iff.mpr fun hn ↦ absurd (hdw.trans hle) hn
          rw [Finset.sum_congr rfl hsub, ← laplacianAvg_def,
            isEigenfunction_sphericalFunc h hqPlus hqMinus 0 v, zero_mul]
        · have hge : 2 * N + 3 ≤ G.dist o v := by obtain ⟨m, hm⟩ := hodd; omega
          rw [Finset.sum_eq_zero fun w hw ↦ ?_, mul_zero]
          have hadj := (mem_neighborFinset G v w).mp hw
          have hdw : G.dist o v ≤ G.dist o w + 1 :=
            (h.isTree.connected.dist_triangle (v := w)).trans
              (by rw [dist_eq_one_iff_adj.mpr hadj.symm])
          exact ite_eq_right_iff.mpr fun hle ↦ by omega
    have hL_sq : ‖laplacianCLM h 2 f‖ ^ 2 ≤ 1 := by
      have htsum : ‖laplacianCLM h 2 f‖ ^ 2 = ∑' v : V, ‖laplacianCLM h 2 f v‖ ^ 2 := by
        simpa using lp.norm_rpow_eq_tsum h2pos (laplacianCLM h 2 f)
      rw [htsum, tsum_eq_sum (s := h.isTree.levelFinset o (2 * N + 1)) fun v hv ↦ by
        rw [h.isTree.mem_levelFinset_iff] at hv; simp [hL_supp v hv]]
      have hterm : ∀ v ∈ h.isTree.levelFinset o (2 * N + 1),
          ‖laplacianCLM h 2 f v‖ ^ 2 = ((qPlus : ℝ) + 1)⁻¹ ^ 2 * ((qPlus : ℝ) ^ (2 * N))⁻¹ :=
        fun v hv ↦ by
        rw [h.isTree.mem_levelFinset_iff] at hv
        have hv_ne : v ≠ o := fun hvo ↦ by subst hvo; simp at hv
        let p := h.isTree.treeParent o v
        have hp_mem : p ∈ G.neighborFinset v :=
          (mem_neighborFinset G v p).mpr (h.isTree.adj_treeParent hv_ne).symm
        have hdp : G.dist o p = 2 * N := by
          have hp1 := h.isTree.vertexLength_treeParent_add_one hv_ne
          rw [G.vertexLength_def, G.vertexLength_def] at hp1
          change G.dist o p + 1 = G.dist o v at hp1; omega
        have hsum_nb : ∑ w ∈ G.neighborFinset v, ψ w = ψ p := by
          refine Finset.sum_eq_single p (fun w hw hne ↦ ?_) (fun hn ↦ absurd hp_mem hn)
          have hch : h.isTree.IsChild o v w := by
            rcases h.isTree.adj_iff_isChild_or_isChild.mp ((mem_neighborFinset G v w).mp hw) with
              h1 | h1
            · exact h1
            · exact absurd ((h.isTree.treeParent_eq_iff hv_ne).mpr h1).symm hne
          have hdw : G.dist o w = 2 * N + 2 := by
            have := (h.isTree.isChild_iff_adj_and_dist_eq.mp hch).2; omega
          exact ite_eq_right_iff.mpr fun hle ↦ by omega
        have hψp : ‖ψ p‖ = ((qPlus : ℝ) ^ N)⁻¹ := by
          rw [show ψ p = sphericalFunc h 0 p from
              ite_eq_left_iff.mpr fun hn ↦ absurd (by omega) hn,
            sphericalFunc_zero h hqMinus p, ite_eq_left_iff.mpr fun hn ↦ absurd ⟨N, by omega⟩ hn,
            hdp, show 2 * N / 2 = N by omega, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
            one_mul, norm_inv, norm_pow, Complex.norm_natCast]
        have hdeg : G.degree v = qPlus + 1 := h.degree_odd (by rw [hv]; exact ⟨N, rfl⟩)
        rw [laplacianCLM_apply]; change ‖laplacianAvg G ψ v‖ ^ 2 = _
        rw [laplacianAvg_def, hsum_nb, hdeg, norm_mul, norm_inv, Complex.norm_natCast, hψp,
          mul_pow, ← inv_pow, ← pow_mul, mul_comm N 2]; push_cast; rw [← inv_pow]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        h.card_levelFinset_two_mul_add_one N]; push_cast
      have hqp : (0 : ℝ) < qPlus := by exact_mod_cast hqPlus
      have h1 : (((qPlus : ℝ) + 1) * ((qPlus : ℝ) * qPlus) ^ N) *
          (((qPlus : ℝ) + 1)⁻¹ ^ 2 * ((qPlus : ℝ) ^ (2 * N))⁻¹) = ((qPlus : ℝ) + 1)⁻¹ := by
        rw [← sq, ← pow_mul, mul_comm 2 N]
        field_simp [hqp.ne', show (qPlus : ℝ) + 1 ≠ 0 by linarith]
      rw [h1]; exact inv_le_one_of_one_le₀ (by linarith)
    have hbound : ‖f‖ ≤ ‖R‖ * ‖laplacianCLM h 2 f‖ := by
      have hRf : f = R (-laplacianCLM h 2 f) := by
        have hu' : (u : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2) = -laplacianCLM h 2 := by
          simpa using hu
        have hinv := congrArg (fun A : _ →L[ℂ] _ ↦ A f) u.inv_mul
        change (R ∘L (u : _)) f = f at hinv
        rw [ContinuousLinearMap.comp_apply, hu', neg_apply] at hinv; exact hinv.symm
      conv_lhs => rw [hRf]
      simpa [norm_neg] using R.le_opNorm (-laplacianCLM h 2 f)
    have hsq_le : ‖f‖ ^ 2 ≤ ‖R‖ ^ 2 := by
      simpa [sq] using mul_self_le_mul_self (norm_nonneg _)
        (hbound.trans (mul_le_of_le_one_right (norm_nonneg R)
          (by nlinarith [norm_nonneg (laplacianCLM h 2 f)])))
    linarith
  · obtain ⟨_v₁, h', _hadj, _, hspec⟩ := exists_reroot_odd_spectrum_eq h 2
    rw [hspec]
    exact zero_mem_spectrum_laplacianCLM_of_memℓp h' hqMinus hqPlus
      ((memℓp_two_sphericalFunc_zero_iff h' hqMinus hqPlus).mpr hgt)

end ZeroInSpectrum

/-! ### 2. Semi-Homogeneous Green Kernel and Nonvanishing (`cor:G_and_F_non-zero`) -/

section GreenKernel

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ}

private noncomputable def treeHitWeight (G : SimpleGraph V) (o : V) (qPlus qMinus : ℕ)
    (γ : ℂ) (u v : V) : ℂ :=
  if Even (G.dist o u) then
    genHitPlus qPlus qMinus γ ^ ((G.dist u v + 1) / 2) *
      genHitMinus qPlus qMinus γ ^ (G.dist u v / 2)
  else
    genHitMinus qPlus qMinus γ ^ ((G.dist u v + 1) / 2) *
      genHitPlus qPlus qMinus γ ^ (G.dist u v / 2)

/-- Semi-homogeneous Green kernel `G(u, v | γ)` on `V × V` off the spectrum. -/
noncomputable def greenKernel (_h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (γ : ℂ) (u v : V) : ℂ :=
  treeHitWeight G o qPlus qMinus γ u v *
    (γ - if Even (G.dist o v) then genHitMinus qPlus qMinus γ
      else genHitPlus qPlus qMinus γ)⁻¹

/-- Definitional unfolding of `greenKernel` in terms of `genHitPlus`, `genHitMinus`, and
`G.dist`. -/
theorem greenKernel_def (h : G.IsSemiHomogeneousTree o qPlus qMinus) (γ : ℂ) (u v : V) :
    greenKernel h γ u v =
      (if Even (G.dist o u) then
        genHitPlus qPlus qMinus γ ^ ((G.dist u v + 1) / 2) *
          genHitMinus qPlus qMinus γ ^ (G.dist u v / 2)
      else
        genHitMinus qPlus qMinus γ ^ ((G.dist u v + 1) / 2) *
          genHitPlus qPlus qMinus γ ^ (G.dist u v / 2)) *
        (γ - if Even (G.dist o v) then genHitMinus qPlus qMinus γ
          else genHitPlus qPlus qMinus γ)⁻¹ := by
  rw [greenKernel, treeHitWeight]

/-- Diagonal value `G(v, v | γ) = (γ - F^{\mp}(γ))⁻¹`. -/
@[simp] theorem greenKernel_self (h : G.IsSemiHomogeneousTree o qPlus qMinus) (γ : ℂ) (v : V) :
    greenKernel h γ v v =
      (γ - if Even (G.dist o v) then genHitMinus qPlus qMinus γ
        else genHitPlus qPlus qMinus γ)⁻¹ := by
  rw [greenKernel_def]; simp

private lemma sub_genHitPlus_ne_zero {qPlus qMinus : ℕ} (hp : 1 < qPlus) (hm : 1 < qMinus)
    {γ : ℂ} (hγ : γ ≠ 0) : γ - genHitPlus qPlus qMinus γ ≠ 0 := by
  rw [← genHitMinus_eq_genHitPlus_swap qMinus qPlus γ]
  exact sub_genHitMinus_ne_zero hm hp hγ

/-- Pointwise resolvent identity `(γ I - μ_1) G(·, v | γ)(u) = δ_{u, v}` for `γ ≠ 0`. -/
theorem greenKernel_resolvent_eq [DecidableEq V] (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 < qPlus) (hqMinus : 1 < qMinus) {γ : ℂ} (hγ : γ ≠ 0) (u v : V) :
    γ * greenKernel h γ u v - laplacianAvg G (fun w ↦ greenKernel h γ w v) u =
      if u = v then 1 else 0 := by
  classical
  let den : ℂ := γ - if Even (G.dist o v) then genHitMinus qPlus qMinus γ
    else genHitPlus qPlus qMinus γ
  have hden_ne : den ≠ 0 := by
    dsimp [den]; split_ifs
    · exact sub_genHitMinus_ne_zero hqPlus hqMinus hγ
    · exact sub_genHitPlus_ne_zero hqPlus hqMinus hγ
  have hgk_eq : ∀ w : V,
      greenKernel h γ w v = treeHitWeight G o qPlus qMinus γ w v * den⁻¹ := fun w ↦ rfl
  have hlavg_mul : laplacianAvg G (fun w ↦ treeHitWeight G o qPlus qMinus γ w v * den⁻¹) u =
      laplacianAvg G (fun w ↦ treeHitWeight G o qPlus qMinus γ w v) u * den⁻¹ := by
    simp [laplacianAvg_def, ← Finset.sum_mul]; ring
  simp only [hgk_eq, hlavg_mul]
  rw [show γ * (treeHitWeight G o qPlus qMinus γ u v * den⁻¹) -
      laplacianAvg G (fun w ↦ treeHitWeight G o qPlus qMinus γ w v) u * den⁻¹ =
    (γ * treeHitWeight G o qPlus qMinus γ u v -
      laplacianAvg G (fun w ↦ treeHitWeight G o qPlus qMinus γ w v) u) * den⁻¹ by ring]
  by_cases huv : u = v
  · subst huv; simp only [ite_true]
    have hFu : treeHitWeight G o qPlus qMinus γ u u = 1 := by simp [treeHitWeight]
    have hnb : ∀ w ∈ G.neighborFinset u, treeHitWeight G o qPlus qMinus γ w u =
        if Even (G.dist o u) then genHitMinus qPlus qMinus γ else genHitPlus qPlus qMinus γ :=
      fun w hw ↦ by
      have hadj := (mem_neighborFinset G u w).mp hw
      have hdw : G.dist w u = 1 := dist_eq_one_iff_adj.mpr hadj.symm
      have hev := adj_even_dist_iff h.isTree o hadj
      dsimp [treeHitWeight]; rw [hdw]
      by_cases hu : Even (G.dist o u) <;> simp [hu, hev]
    have hdeg_pos : (G.degree u : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by rw [h.degree_eq_degAt_add_one u]; omega)
    have havg : laplacianAvg G (fun w ↦ treeHitWeight G o qPlus qMinus γ w u) u =
        if Even (G.dist o u) then genHitMinus qPlus qMinus γ else genHitPlus qPlus qMinus γ := by
      rw [laplacianAvg_def, Finset.sum_congr rfl hnb, Finset.sum_const, nsmul_eq_mul,
        G.card_neighborFinset_eq_degree, ← mul_assoc, inv_mul_cancel₀ hdeg_pos, one_mul]
    rw [hFu, mul_one, havg]; exact mul_inv_cancel₀ hden_ne
  · simp only [ite_eq_right_iff.mpr fun he ↦ absurd he huv]
    suffices h0 : laplacianAvg G (fun w ↦ treeHitWeight G o qPlus qMinus γ w v) u =
        γ * treeHitWeight G o qPlus qMinus γ u v by
      rw [h0, sub_self, zero_mul]
    let p := h.isTree.treeParent v u
    have hadj_p : G.Adj p u := h.isTree.adj_treeParent huv
    have hp_not : p ∉ h.isTree.childrenFinset v u := fun hmem ↦ by
      have h1 := h.isTree.mem_childrenFinset_iff.mp hmem
      have h2 := h.isTree.isChild_treeParent huv
      have hd1 := (h.isTree.isChild_iff_adj_and_dist_eq.mp h1).2
      have hd2 := (h.isTree.isChild_iff_adj_and_dist_eq.mp h2).2
      dsimp [p] at hd1; omega
    have hnb_eq : G.neighborFinset u = insert p (h.isTree.childrenFinset v u) := by
      ext w; rw [Finset.mem_insert, mem_neighborFinset, h.isTree.mem_childrenFinset_iff, eq_comm,
        h.isTree.treeParent_eq_iff huv, h.isTree.adj_iff_isChild_or_isChild, or_comm]
    have hcard_ch : (h.isTree.childrenFinset v u).card = h.degAt u := by
      have hdeg := G.card_neighborFinset_eq_degree u
      rw [hnb_eq, Finset.card_insert_of_notMem hp_not, h.degree_eq_degAt_add_one u] at hdeg
      omega
    let d := G.dist u v
    have hd_pos : 1 ≤ d := by
      have := h.isTree.vertexLength_pos_of_ne huv
      rw [G.vertexLength_def, G.dist_comm (u := v) (v := u)] at this; exact this
    have hdp : G.dist p v = d - 1 := by
      have := h.isTree.vertexLength_treeParent_add_one huv
      rw [G.vertexLength_def, G.vertexLength_def,
        G.dist_comm (u := v) (v := p), G.dist_comm (u := v) (v := u)] at this
      change G.dist p v + 1 = d at this; omega
    have hdc : ∀ w ∈ h.isTree.childrenFinset v u, G.dist w v = d + 1 := fun w hw ↦ by
      have hch := h.isTree.mem_childrenFinset_iff.mp hw
      have := (h.isTree.isChild_iff_adj_and_dist_eq.mp hch).2
      rw [G.dist_comm (u := v) (v := w), G.dist_comm (u := v) (v := u)] at this; exact this
    have hduv_add : (G.dist u v + 1) / 2 = (d - 1) / 2 + 1 := by change (d + 1) / 2 = _; omega
    have hduv_div : G.dist u v / 2 = d / 2 := rfl
    have hdp_add : (G.dist p v + 1) / 2 = d / 2 := by rw [hdp]; omega
    have hdp_div : G.dist p v / 2 = (d - 1) / 2 := by rw [hdp]
    have hdc_add : ∀ w ∈ h.isTree.childrenFinset v u, (G.dist w v + 1) / 2 = d / 2 + 1 :=
      fun w hw ↦ by rw [hdc w hw]; omega
    have hdc_div : ∀ w ∈ h.isTree.childrenFinset v u, G.dist w v / 2 = (d - 1) / 2 + 1 :=
      fun w hw ↦ by rw [hdc w hw]; omega
    have hep : Even (G.dist o p) ↔ ¬ Even (G.dist o u) :=
      adj_even_dist_iff h.isTree o hadj_p.symm
    have hec : ∀ w ∈ h.isTree.childrenFinset v u, Even (G.dist o w) ↔ ¬ Even (G.dist o u) :=
      fun w hw ↦ adj_even_dist_iff h.isTree o
        (h.isTree.mem_childrenFinset_iff.mp hw).adj
    rw [laplacianAvg_eq_degAt h, hnb_eq, Finset.sum_insert hp_not]
    have hp0 : 0 < qPlus := by omega
    have hm0 : 0 < qMinus := by omega
    have hqp1 : (qPlus : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero qPlus
    have hqm1 : (qMinus : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero qMinus
    by_cases hu : Even (G.dist o u)
    · have hu_w : treeHitWeight G o qPlus qMinus γ u v =
          genHitPlus qPlus qMinus γ * treeHitWeight G o qPlus qMinus γ p v := by
        dsimp [treeHitWeight]
        rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hu),
          ite_eq_right_iff.mpr fun h ↦ False.elim (hep.mp h hu),
          hduv_add, hduv_div, hdp_add, hdp_div, pow_succ]
        ring
      have hch_w : ∀ w ∈ h.isTree.childrenFinset v u, treeHitWeight G o qPlus qMinus γ w v =
          genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ *
            treeHitWeight G o qPlus qMinus γ p v :=
        fun w hw ↦ by
        dsimp [treeHitWeight]
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim ((hec w hw).mp h hu),
          ite_eq_right_iff.mpr fun h ↦ False.elim (hep.mp h hu),
          hdc_add w hw, hdc_div w hw, hdp_add, hdp_div, pow_succ, pow_succ]
        ring
      rw [Finset.sum_congr rfl hch_w, Finset.sum_const, nsmul_eq_mul, hcard_ch,
        h.degAt_of_even hu, hu_w]
      have hquad := genHitPlus_quadratic_eq hp0 hm0 hγ
      rw [show (treeHitWeight G o qPlus qMinus γ p v + (qPlus : ℂ) *
          (genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ *
            treeHitWeight G o qPlus qMinus γ p v)) =
          (1 + (qPlus : ℂ) * genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ) *
            treeHitWeight G o qPlus qMinus γ p v by ring,
        ← mul_assoc, mul_comm (((qPlus + 1 : ℕ) : ℂ))⁻¹]
      push_cast; rw [← div_eq_mul_inv, ← hquad]; ring
    · have hu_w : treeHitWeight G o qPlus qMinus γ u v =
          genHitMinus qPlus qMinus γ * treeHitWeight G o qPlus qMinus γ p v := by
        dsimp [treeHitWeight]
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hu h),
          ite_eq_left_iff.mpr fun hn ↦ False.elim (hn (hep.mpr hu)),
          hduv_add, hduv_div, hdp_add, hdp_div, pow_succ]
        ring
      have hch_w : ∀ w ∈ h.isTree.childrenFinset v u, treeHitWeight G o qPlus qMinus γ w v =
          genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ *
            treeHitWeight G o qPlus qMinus γ p v :=
        fun w hw ↦ by
        dsimp [treeHitWeight]
        rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn ((hec w hw).mpr hu)),
          ite_eq_left_iff.mpr fun hn ↦ False.elim (hn (hep.mpr hu)),
          hdc_add w hw, hdc_div w hw, hdp_add, hdp_div, pow_succ, pow_succ]
        ring
      rw [Finset.sum_congr rfl hch_w, Finset.sum_const, nsmul_eq_mul, hcard_ch,
        h.degAt_of_odd (Nat.not_even_iff_odd.mp hu), hu_w]
      have hquad := genHitMinus_quadratic_eq hp0 hm0 hγ
      rw [show (treeHitWeight G o qPlus qMinus γ p v + (qMinus : ℂ) *
          (genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ *
            treeHitWeight G o qPlus qMinus γ p v)) =
          (1 + (qMinus : ℂ) * genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ) *
            treeHitWeight G o qPlus qMinus γ p v by ring,
        ← mul_assoc, mul_comm (((qMinus + 1 : ℕ) : ℂ))⁻¹]
      push_cast; rw [← div_eq_mul_inv, ← hquad]; ring

/-- Square-integrability of `u ↦ greenKernel h γ u v` when `γ ≠ 0` and
`γ ^ 2 ∉ sigmaEllipse qPlus qMinus 2`. -/
theorem memℓp_two_greenKernel (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 < qPlus) (hqMinus : 1 < qMinus) {γ : ℂ} (hγ : γ ≠ 0)
    (hspec : γ ^ 2 ∉ sigmaEllipse qPlus qMinus 2) (v : V) :
    Memℓp (fun u ↦ greenKernel h γ u v) 2 := by
  classical
  have hp0 : 0 < qPlus := by omega
  have hm0 : 0 < qMinus := by omega
  have hB_lt : ‖hitProdB qPlus qMinus γ‖ < 1 := by
    have hlt := lt_of_not_ge (mt (sq_mem_sigmaEllipse_iff_norm_hitProdB hp0 hm0).mpr hspec)
    simpa [tauExp_two] using hlt
  let ρ : ℝ := ‖hitProdB qPlus qMinus γ‖ ^ 2
  have hρ_nn : 0 ≤ ρ := sq_nonneg _
  have hρ_lt : ρ < 1 := by nlinarith [norm_nonneg (hitProdB qPlus qMinus γ)]
  let Fp := genHitPlus qPlus qMinus γ
  let Fm := genHitMinus qPlus qMinus γ
  let M : ℝ := max 1 (max ‖Fp‖ ‖Fm‖)
  let D : ℝ := ‖(γ - if Even (G.dist o v) then Fm else Fp)⁻¹‖
  let C₀ : ℝ := (((max qPlus qMinus + 1) * max qPlus qMinus : ℕ) : ℝ)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMFp : ‖Fp‖ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMFm : ‖Fm‖ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hqm_pos : 0 < qmean qPlus qMinus := qmean_pos hp0 hm0
  have hprod_sq : (‖Fp‖ * ‖Fm‖) ^ 2 = ρ / ((qPlus : ℝ) * qMinus) := by
    have hB := hitProdB_eq_qmean_mul_genHit hp0 hm0 hγ
    have hnb : ‖hitProdB qPlus qMinus γ‖ = qmean qPlus qMinus * (‖Fp‖ * ‖Fm‖) := by
      rw [hB, mul_assoc, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hqm_pos.le]
    have hsq : ‖hitProdB qPlus qMinus γ‖ ^ 2 = (qmean qPlus qMinus * (‖Fp‖ * ‖Fm‖)) ^ 2 :=
      congrArg (· ^ 2) hnb
    have hpqm_ne : (qPlus : ℝ) * qMinus ≠ 0 := by positivity
    dsimp [ρ]; rw [hsq, mul_pow, mul_pow, qmean_sq]; field_simp [hpqm_ne]
  have hpt : ∀ u : V, ‖greenKernel h γ u v‖ ^ 2 ≤
      (M * D) ^ 2 * (ρ / ((qPlus : ℝ) * qMinus)) ^ (G.dist v u / 2) := fun u ↦ by
    have htw : ‖treeHitWeight G o qPlus qMinus γ u v‖ ≤ M * (‖Fp‖ * ‖Fm‖) ^ (G.dist v u / 2) := by
      rw [G.dist_comm (u := v) (v := u)]
      set d := G.dist u v
      have hbound : ∀ (a b : ℂ), ‖a‖ ≤ M → ‖b‖ ≤ M → ‖a‖ * ‖b‖ = ‖Fp‖ * ‖Fm‖ →
          ‖a ^ ((d + 1) / 2) * b ^ (d / 2)‖ ≤ M * (‖Fp‖ * ‖Fm‖) ^ (d / 2) := fun a b ha _ hab ↦ by
        rw [norm_mul, norm_pow, norm_pow]
        obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' d
        · rw [hk, show (2 * k + 1) / 2 = k by omega, show 2 * k / 2 = k by omega, ← mul_pow, hab]
          exact le_mul_of_one_le_left (by positivity) hM1
        · rw [hk, show (2 * k + 1 + 1) / 2 = k + 1 by omega, show (2 * k + 1) / 2 = k by omega,
            pow_succ', mul_assoc, ← mul_pow, hab]
          exact mul_le_mul_of_nonneg_right ha (by positivity)
      dsimp [treeHitWeight]; split_ifs
      · exact hbound Fp Fm hMFp hMFm rfl
      · exact hbound Fm Fp hMFm hMFp (mul_comm _ _)
    have hgk_le : ‖greenKernel h γ u v‖ ≤ M * D * (‖Fp‖ * ‖Fm‖) ^ (G.dist v u / 2) := by
      rw [greenKernel, norm_mul]
      calc ‖treeHitWeight G o qPlus qMinus γ u v‖ * D
          ≤ (M * (‖Fp‖ * ‖Fm‖) ^ (G.dist v u / 2)) * D :=
            mul_le_mul_of_nonneg_right htw (norm_nonneg _)
        _ = M * D * (‖Fp‖ * ‖Fm‖) ^ (G.dist v u / 2) := by ring
    calc ‖greenKernel h γ u v‖ ^ 2
        ≤ (M * D * (‖Fp‖ * ‖Fm‖) ^ (G.dist v u / 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hgk_le 2
      _ = (M * D) ^ 2 * ((‖Fp‖ * ‖Fm‖) ^ 2) ^ (G.dist v u / 2) := by
          rw [mul_pow, ← pow_mul, mul_comm (G.dist v u / 2) 2, pow_mul]
      _ = (M * D) ^ 2 * (ρ / ((qPlus : ℝ) * qMinus)) ^ (G.dist v u / 2) := by rw [hprod_sq]
  have h2pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  refine (memℓp_gen_iff'' h2pos).mpr ⟨2 * C₀ * (M * D) ^ 2 * (1 - ρ)⁻¹, by positivity, fun s ↦ ?_⟩
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  let R := s.sup (G.dist v)
  let U := (Finset.range (R + 1)).biUnion
    fun k ↦ h.isTree.levelFinset v (2 * k) ∪ h.isTree.levelFinset v (2 * k + 1)
  have hs_sub : s ⊆ U := fun u hu ↦ by
    have hle : G.dist v u ≤ R := Finset.le_sup (f := G.dist v) hu
    have hdiv : G.dist v u / 2 ≤ G.dist v u := Nat.div_le_self _ _
    refine Finset.mem_biUnion.mpr ⟨G.dist v u / 2, Finset.mem_range.mpr (by omega), ?_⟩
    rcases Nat.even_or_odd' (G.dist v u) with ⟨k, hk | hk⟩
    · rw [Finset.mem_union]; left; rw [h.isTree.mem_levelFinset_iff, hk]
      congr 1; omega
    · rw [Finset.mem_union]; right; rw [h.isTree.mem_levelFinset_iff, hk]
      congr 1; omega
  have hshell_le : ∀ k : ℕ,
      (∑ u ∈ h.isTree.levelFinset v (2 * k) ∪ h.isTree.levelFinset v (2 * k + 1),
        ‖greenKernel h γ u v‖ ^ 2) ≤ 2 * C₀ * (M * D) ^ 2 * ρ ^ k := fun k ↦ by
    have hlev : ∀ {m : ℕ}, m / 2 = k → (h.isTree.levelFinset v m).card ≤
        (max qPlus qMinus + 1) * max qPlus qMinus * (qPlus * qMinus) ^ k →
        ∑ u ∈ h.isTree.levelFinset v m, ‖greenKernel h γ u v‖ ^ 2 ≤
          C₀ * (M * D) ^ 2 * ρ ^ k := fun {m} hm hcard ↦ by
      calc ∑ u ∈ h.isTree.levelFinset v m, ‖greenKernel h γ u v‖ ^ 2
          ≤ ∑ _u ∈ h.isTree.levelFinset v m,
              (M * D) ^ 2 * (ρ / ((qPlus : ℝ) * qMinus)) ^ k := Finset.sum_le_sum fun u hu ↦ by
            rw [h.isTree.mem_levelFinset_iff] at hu; simpa [hu, hm] using hpt u
        _ = ((h.isTree.levelFinset v m).card : ℝ) *
              ((M * D) ^ 2 * (ρ / ((qPlus : ℝ) * qMinus)) ^ k) := by simp
        _ ≤ (C₀ * ((qPlus : ℝ) * qMinus) ^ k) *
              ((M * D) ^ 2 * (ρ / ((qPlus : ℝ) * qMinus)) ^ k) := by
            have hcast : ((h.isTree.levelFinset v m).card : ℝ) ≤
                C₀ * ((qPlus : ℝ) * qMinus) ^ k := by
              dsimp [C₀]; exact_mod_cast hcard
            exact mul_le_mul_of_nonneg_right hcast (by positivity)
        _ = C₀ * (M * D) ^ 2 * ρ ^ k := by
            rw [div_pow]; field_simp [show (qPlus : ℝ) * qMinus ≠ 0 by positivity]
    have h1 := hlev (m := 2 * k) (by omega) (card_levelFinset_even_le h hqPlus.le hqMinus.le v k)
    have h2 := hlev (m := 2 * k + 1) (by omega) (card_levelFinset_odd_le h hqPlus.le v k)
    have hdisj : Disjoint (h.isTree.levelFinset v (2 * k))
        (h.isTree.levelFinset v (2 * k + 1)) :=
      h.isTree.disjoint_levelFinset_of_ne v (by omega)
    calc (∑ u ∈ h.isTree.levelFinset v (2 * k) ∪ h.isTree.levelFinset v (2 * k + 1),
          ‖greenKernel h γ u v‖ ^ 2)
        = (∑ u ∈ h.isTree.levelFinset v (2 * k), ‖greenKernel h γ u v‖ ^ 2) +
            ∑ u ∈ h.isTree.levelFinset v (2 * k + 1), ‖greenKernel h γ u v‖ ^ 2 :=
          Finset.sum_union hdisj
      _ ≤ C₀ * (M * D) ^ 2 * ρ ^ k + C₀ * (M * D) ^ 2 * ρ ^ k := add_le_add h1 h2
      _ = 2 * C₀ * (M * D) ^ 2 * ρ ^ k := by ring
  calc ∑ u ∈ s, ‖greenKernel h γ u v‖ ^ 2
      ≤ ∑ u ∈ U, ‖greenKernel h γ u v‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ ↦ by positivity
    _ ≤ ∑ k ∈ Finset.range (R + 1),
          ∑ u ∈ h.isTree.levelFinset v (2 * k) ∪ h.isTree.levelFinset v (2 * k + 1),
            ‖greenKernel h γ u v‖ ^ 2 :=
        sum_biUnion_le_of_nonneg (Finset.range (R + 1)) _
          (fun u ↦ ‖greenKernel h γ u v‖ ^ 2) fun _ ↦ sq_nonneg _
    _ ≤ ∑ k ∈ Finset.range (R + 1), (2 * C₀ * (M * D) ^ 2) * ρ ^ k :=
        Finset.sum_le_sum fun k _ ↦ (hshell_le k).trans_eq (by ring)
    _ = (2 * C₀ * (M * D) ^ 2) * ∑ k ∈ Finset.range (R + 1), ρ ^ k := by
        rw [Finset.mul_sum]
    _ ≤ (2 * C₀ * (M * D) ^ 2) * (1 - ρ)⁻¹ := by
        gcongr; exact (summable_geometric_of_lt_one hρ_nn hρ_lt).sum_le_tsum _
          (fun _ _ ↦ by positivity) |>.trans_eq (tsum_geometric_of_lt_one hρ_nn hρ_lt)

/-- For `γ ∉ spectrum ℂ (laplacianCLM h 2)` with `γ ^ 2 ∉ sigmaEllipse qPlus qMinus 2`, the
resolvent `(γ I - μ_1)⁻¹` maps `δ_v` to `greenKernel h γ · v`. -/
theorem resolvent_laplacianCLM_two_apply_single [DecidableEq V]
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hqPlus : 1 < qPlus) (hqMinus : 1 < qMinus)
    {γ : ℂ} (hγ : γ ∉ spectrum ℂ (laplacianCLM h 2))
    (hspec : γ ^ 2 ∉ sigmaEllipse qPlus qMinus 2) (u v : V) :
    ((not_not.mp (mt spectrum.mem_iff.mpr hγ)).unit⁻¹ : _).val (lp.single 2 v 1) u =
      greenKernel h γ u v := by
  have hγ0 : γ ≠ 0 := fun h0 ↦ hγ (h0 ▸ zero_mem_spectrum_laplacianCLM_two h hqPlus.le hqMinus.le)
  let g_v : lp (fun _ : V ↦ ℂ) 2 :=
    ⟨fun w ↦ greenKernel h γ w v, memℓp_two_greenKernel h hqPlus hqMinus hγ0 hspec v⟩
  let hUnit : IsUnit _ := not_not.mp (mt spectrum.mem_iff.mpr hγ)
  let U := hUnit.unit
  have hUg : (U : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2) g_v = lp.single 2 v 1 := by
    ext w
    have hUeq : (U : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2) =
        algebraMap ℂ (lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2) γ - laplacianCLM h 2 :=
      hUnit.unit_spec
    rw [hUeq, sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
      lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, laplacianCLM_apply,
      lp.single_apply, Pi.single_apply]
    exact greenKernel_resolvent_eq h hqPlus hqMinus hγ0 w v
  have hinv := congrArg (fun x ↦ (U⁻¹ : _).val x) hUg
  have hcancel : (U⁻¹ : _).val ((U : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2) g_v) =
      g_v := by
    change ((U⁻¹ * U : _) : lp (fun _ : V ↦ ℂ) 2 →L[ℂ] lp (fun _ : V ↦ ℂ) 2) g_v = g_v
    simp
  rw [hcancel] at hinv
  exact congrArg (fun f : lp (fun _ : V ↦ ℂ) 2 ↦ f u) hinv.symm

/-- Corollary (`cor:G_and_F_non-zero`, part 1): for every `γ ∉ spectrum ℂ (laplacianCLM h 2)` and
all vertices `u, v : V`, `greenKernel h γ u v ≠ 0`. -/
theorem greenKernel_ne_zero (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 < qPlus) (hqMinus : 1 < qMinus) {γ : ℂ}
    (hγ : γ ∉ spectrum ℂ (laplacianCLM h 2)) (u v : V) :
    greenKernel h γ u v ≠ 0 := by
  have hγ0 : γ ≠ 0 := fun h0 ↦ hγ (h0 ▸ zero_mem_spectrum_laplacianCLM_two h hqPlus.le hqMinus.le)
  have hfp : genHitPlus qPlus qMinus γ ≠ 0 := genHitPlus_ne_zero (by omega) hγ0
  have hfm : genHitMinus qPlus qMinus γ ≠ 0 := genHitMinus_ne_zero (by omega) hγ0
  rw [greenKernel_def]
  refine mul_ne_zero ?_ (inv_ne_zero ?_)
  · split_ifs <;> exact mul_ne_zero (pow_ne_zero _ ‹_›) (pow_ne_zero _ ‹_›)
  · split_ifs
    · exact sub_genHitMinus_ne_zero hqPlus hqMinus hγ0
    · exact sub_genHitPlus_ne_zero hqPlus hqMinus hγ0

/-- Corollary (`cor:G_and_F_non-zero`, part 2): for every `γ ∉ spectrum ℂ (laplacianCLM h 2)`,
both nearest-neighbor generalized hitting probabilities `genHitPlus` and `genHitMinus` are
nonzero. -/
theorem genHit_ne_zero_of_not_mem_spectrum (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 < qPlus) (hqMinus : 1 < qMinus) {γ : ℂ}
    (hγ : γ ∉ spectrum ℂ (laplacianCLM h 2)) :
    genHitPlus qPlus qMinus γ ≠ 0 ∧ genHitMinus qPlus qMinus γ ≠ 0 := by
  have hγ0 : γ ≠ 0 := fun h0 ↦ hγ (h0 ▸ zero_mem_spectrum_laplacianCLM_two h hqPlus.le hqMinus.le)
  exact ⟨genHitPlus_ne_zero (by omega) hγ0, genHitMinus_ne_zero (by omega) hγ0⟩

end GreenKernel

/-! ### 3. Barycentric Subdivision (`rem:barycentric_subdivision`) -/

section BarycentricSubdivision

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ}

local notation "S₊[" G ", " o "]" => evenParitySet G o
local notation "S₋[" G ", " o "]" => (evenParitySet G o)ᶜ

/-- Each `G`-neighborhood of an odd vertex `m ∈ S₋[G, o]` forms a clique in
`G.halvedGraph S₊[G, o]`. -/
theorem halvedGraph_isClique_oddNeighborSet (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (m : ↑S₋[G, o]) :
    (G.halvedGraph S₊[G, o]).IsClique {u : ↑S₊[G, o] | G.Adj m.1 u.1} := by
  intro u₁ hu₁ u₂ hu₂ hne
  rw [G.halvedGraph_adj_iff_dist h.isTree.connected]
  have ha₁ : G.Adj u₁.1 m.1 := hu₁.symm
  have ha₂ : G.Adj m.1 u₂.1 := hu₂
  have hle : G.dist u₁.1 u₂.1 ≤ 2 := (h.isTree.connected.dist_triangle (v := m.1)).trans
    (by rw [dist_eq_one_iff_adj.mpr ha₁, dist_eq_one_iff_adj.mpr ha₂])
  have hne0 : G.dist u₁.1 u₂.1 ≠ 0 := fun h0 ↦
    hne (Subtype.ext ((h.isTree.connected.dist_eq_zero_iff).mp h0))
  have hne1 : G.dist u₁.1 u₂.1 ≠ 1 := fun h1 ↦ by
    have ha := dist_eq_one_iff_adj.mp h1
    exact (adj_even_dist_iff h.isTree o ha).mp (mem_evenParitySet_iff.mp u₂.2)
      (mem_evenParitySet_iff.mp u₁.2)
  omega

/-- Barycentric subdivision bijection (`rem:barycentric_subdivision`): for `1 ≤ qMinus`, the odd
vertices `S₋[G, o]` biject onto the `(q_- + 1)`-cliques `{u ∈ S₊[G, o] | m ~ u}` of
`G.halvedGraph S₊[G, o]`. -/
noncomputable def barycentricSubdivisionEquiv (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqMinus : 1 ≤ qMinus) :
    ↑S₋[G, o] ≃ {P : Set ↑S₊[G, o] // ∃ m : ↑S₋[G, o], P = {u : ↑S₊[G, o] | G.Adj m.1 u.1}} :=
  Equiv.ofBijective (fun m ↦ ⟨{u : ↑S₊[G, o] | G.Adj m.1 u.1}, m, rfl⟩)
    ⟨fun m₁ m₂ heq ↦ by
      have hP : {u : ↑S₊[G, o] | G.Adj m₁.1 u.1} = {u : ↑S₊[G, o] | G.Adj m₂.1 u.1} :=
        congrArg Subtype.val heq
      have hm1_odd : ¬ Even (G.dist o m₁.1) := fun hev ↦ m₁.2 (mem_evenParitySet_iff.mpr hev)
      have hcard : 2 ≤ (G.neighborFinset m₁.1).card := by
        rw [G.card_neighborFinset_eq_degree, h.degree_odd (Nat.not_even_iff_odd.mp hm1_odd)]
        omega
      obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := Finset.one_lt_card.mp hcard
      have hadj1 : G.Adj m₁.1 v₁ := (mem_neighborFinset G m₁.1 v₁).mp hv₁
      have hadj2 : G.Adj m₁.1 v₂ := (mem_neighborFinset G m₁.1 v₂).mp hv₂
      have hv1_even : v₁ ∈ S₊[G, o] :=
        mem_evenParitySet_iff.mpr ((adj_even_dist_iff h.isTree o hadj1).mpr hm1_odd)
      have hv2_even : v₂ ∈ S₊[G, o] :=
        mem_evenParitySet_iff.mpr ((adj_even_dist_iff h.isTree o hadj2).mpr hm1_odd)
      have hm2_1 : G.Adj m₂.1 v₁ := by
        have hmem : (⟨v₁, hv1_even⟩ : ↑S₊[G, o]) ∈ {u : ↑S₊[G, o] | G.Adj m₁.1 u.1} := hadj1
        rw [hP] at hmem; exact hmem
      have hm2_2 : G.Adj m₂.1 v₂ := by
        have hmem : (⟨v₂, hv2_even⟩ : ↑S₊[G, o]) ∈ {u : ↑S₊[G, o] | G.Adj m₁.1 u.1} := hadj2
        rw [hP] at hmem; exact hmem
      have hd2 : G.dist v₁ v₂ = 2 := by
        have hle : G.dist v₁ v₂ ≤ 2 := (h.isTree.connected.dist_triangle (v := m₁.1)).trans
          (by rw [dist_eq_one_iff_adj.mpr hadj1.symm, dist_eq_one_iff_adj.mpr hadj2])
        have hne1 : G.dist v₁ v₂ ≠ 1 := fun hd1 ↦
          (adj_even_dist_iff h.isTree o (dist_eq_one_iff_adj.mp hd1)).mp
            (mem_evenParitySet_iff.mp hv2_even) (mem_evenParitySet_iff.mp hv1_even)
        have hne0 : G.dist v₁ v₂ ≠ 0 := fun hd0 ↦
          hne ((h.isTree.connected.dist_eq_zero_iff).mp hd0)
        omega
      obtain ⟨_m, _, huniq⟩ := h.isTree.existsUnique_midpoint_of_dist_eq_two hd2
      exact Subtype.ext ((huniq m₁.1 ⟨hadj1.symm, hadj2⟩).trans
        (huniq m₂.1 ⟨hm2_1.symm, hm2_2⟩).symm),
    fun ⟨_P, m, hm⟩ ↦ ⟨m, Subtype.ext hm.symm⟩⟩

/-- Evaluation of `barycentricSubdivisionEquiv`. -/
@[simp] theorem barycentricSubdivisionEquiv_apply (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqMinus : 1 ≤ qMinus) (m : ↑S₋[G, o]) :
    (barycentricSubdivisionEquiv h hqMinus m).1 = {u : ↑S₊[G, o] | G.Adj m.1 u.1} := by
  rw [barycentricSubdivisionEquiv]; rfl

/-- Incidence characterization under the barycentric subdivision correspondence. -/
theorem mem_barycentricSubdivisionEquiv_iff (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqMinus : 1 ≤ qMinus) (m : ↑S₋[G, o]) (u : ↑S₊[G, o]) :
    u ∈ (barycentricSubdivisionEquiv h hqMinus m).1 ↔ G.Adj m.1 u.1 := by
  rw [barycentricSubdivisionEquiv_apply]; rfl

/-- Each odd-neighborhood clique `{u ∈ S₊[G, o] | m ~ u}` has cardinality `qMinus + 1`. -/
theorem ncard_oddNeighborSet (h : G.IsSemiHomogeneousTree o qPlus qMinus) (m : ↑S₋[G, o]) :
    Set.ncard {u : ↑S₊[G, o] | G.Adj m.1 u.1} = qMinus + 1 := by
  have hm_odd : ¬ Even (G.dist o m.1) := fun hev ↦ m.2 (mem_evenParitySet_iff.mpr hev)
  let e : {u : ↑S₊[G, o] | G.Adj m.1 u.1} ≃ G.neighborFinset m.1 :=
    { toFun := fun u ↦ ⟨u.1.1, (mem_neighborFinset G m.1 u.1.1).mpr u.2⟩
      invFun := fun w ↦ ⟨⟨w.1, mem_evenParitySet_iff.mpr
        ((adj_even_dist_iff h.isTree o ((mem_neighborFinset G m.1 w.1).mp w.2)).mpr hm_odd)⟩,
        (mem_neighborFinset G m.1 w.1).mp w.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    G.card_neighborFinset_eq_degree, h.degree_odd (Nat.not_even_iff_odd.mp hm_odd)]

end BarycentricSubdivision

end Papers.arxiv_2208_00910
