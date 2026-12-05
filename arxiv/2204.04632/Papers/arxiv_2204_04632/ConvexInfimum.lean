module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ari-Pekka Perkkiö, Erick Treviño-Aguilar,
   "Michael selections and Castaing representations with cadlag functions", arXiv:2204.04632,
   https://arxiv.org/abs/2204.04632v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.AffineSpace.Basis
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Papers.arxiv_2204_04632.NormalIntegrands

/-!
# Pointwise Infimum Approximation for Convex Normal Integrands

This module establishes the finite-dimensional convex-analytic relative-interior continuity and
radial accessibility lemma (`iInf_countable_dense_le_iInf`) used in Theorem 15
(`\label{thm:ifcadlag}`, Section 7) of Ari-Pekka Perkkiö and Erick Treviño-Aguilar, *Michael
selections and Castaing representations with càdlàg functions* (`arXiv:2204.04632v1`): for a
convex normal integrand $h : [0, T] \times \mathbb{R}^d \to \overline{\mathbb{R}}$ and any
sequence $(w_m)_{m \in \mathbb{N}}$ with $S_t = \overline{\mathrm{dom} h_t} =
\overline{\{w_m(t) \mid m \in \mathbb{N}\}}$,
$$
\inf_{m \in \mathbb{N}} h(t, w_m(t)) \le \inf_{y \in \mathbb{R}^d} h(t, y)
$$
at every $t \in [0, T]$.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2204_04632

section ConvexInfimumApprox

private lemma convex_domAt {d : ℕ} {T : ℝ}
    {h : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) → EReal}
    (hh : IsConvexNormalIntegrand h) (t : Set.Icc (0 : ℝ) T) :
    Convex ℝ (domAt h t) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  rcases EReal.exists_between_coe_real hy₁ with ⟨r₁, hr₁, _⟩
  rcases EReal.exists_between_coe_real hy₂ with ⟨r₂, hr₂, _⟩
  have h1 : (y₁, r₁) ∈ epiMap h t := le_of_lt hr₁
  have h2 : (y₂, r₂) ∈ epiMap h t := le_of_lt hr₂
  have hmem := hh.2 t h1 h2 ha hb hab
  simp only [mem_epiMap_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hmem
  exact lt_of_le_of_lt hmem (EReal.coe_lt_top _)

private lemma eq_bot_on_domainImageClosure_of_exists_eq_bot {d : ℕ} {T : ℝ}
    {h : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) → EReal}
    (hh : IsConvexNormalIntegrand h) (t : Set.Icc (0 : ℝ) T)
    (hbot : ∃ y₀ : EuclideanSpace ℝ (Fin d), h t y₀ = ⊥) :
    ∀ z ∈ domainImageClosure h t, h t z = ⊥ := by
  rcases hbot with ⟨y₀, hy₀⟩
  have hdom_bot : ∀ y ∈ domAt h t, h t y = ⊥ := by
    intro y hy
    rcases EReal.exists_between_coe_real hy with ⟨α, hα, _⟩
    have hy_epi : (y, α) ∈ epiMap h t := le_of_lt hα
    by_contra hne
    have hgt : (⊥ : EReal) < h t y := bot_lt_iff_ne_bot.mpr hne
    have hlsc := hh.1.lowerSemicontinuous t y ⊥ hgt
    have ht : Tendsto (fun n : ℕ ↦
        (1 - (1 / ((n : ℝ) + 2))) • y + (1 / ((n : ℝ) + 2)) • y₀) atTop (𝓝 y) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
        convert ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)) using 2
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        ring
      have h1 : Tendsto (fun n : ℕ ↦ (1 - (1 : ℝ) / ((n : ℝ) + 2)) • y) atTop
          (𝓝 ((1 - (0 : ℝ)) • y)) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).smul_const y
      have h2 : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / ((n : ℝ) + 2)) • y₀) atTop
          (𝓝 ((0 : ℝ) • y₀)) :=
        h0.smul_const y₀
      simpa using h1.add h2
    rcases (ht.eventually hlsc).exists with ⟨n, hn⟩
    set θ : ℝ := 1 / ((n : ℝ) + 2)
    have hθ_pos : 0 < θ := by positivity
    have hθ_lt : θ < 1 := by
      dsimp only [θ]
      rw [div_lt_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h_is_bot : h t ((1 - θ) • y + θ • y₀) = ⊥ := by
      by_contra hne_bot
      have hgt2 : (⊥ : EReal) < h t ((1 - θ) • y + θ • y₀) := bot_lt_iff_ne_bot.mpr hne_bot
      rcases EReal.exists_between_coe_real hgt2 with ⟨r, _, hrc⟩
      let s : ℝ := (r - (1 - θ) * α) / θ
      have hy₀_epi : (y₀, s) ∈ epiMap h t := by simp [hy₀]
      have hconv := hh.2 t hy_epi hy₀_epi (sub_nonneg.mpr (le_of_lt hθ_lt))
        (le_of_lt hθ_pos) (sub_add_cancel 1 θ)
      simp only [mem_epiMap_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul] at hconv
      have hcalc : (1 - θ) * α + θ * s = r := by
        dsimp only [s]
        field_simp [ne_of_gt hθ_pos]
        ring
      rw [hcalc] at hconv
      exact not_lt_of_ge hconv hrc
    exact (lt_self_iff_false (⊥ : EReal)).mp (h_is_bot ▸ hn)
  intro z hz
  by_contra hne
  have hgt : (⊥ : EReal) < h t z := bot_lt_iff_ne_bot.mpr hne
  rcases Metric.nhds_basis_ball.eventually_iff.mp
      (hh.1.lowerSemicontinuous t z ⊥ hgt) with ⟨δ, hδ, hball⟩
  rcases Metric.mem_closure_iff.mp hz δ hδ with ⟨y, hy_dom, hyd⟩
  have hy_ball : y ∈ Metric.ball z δ := by
    rw [Metric.mem_ball, dist_comm]
    exact hyd
  have hbot_lt : (⊥ : EReal) < h t y := hball hy_ball
  rw [hdom_bot y hy_dom] at hbot_lt
  exact lt_irrefl (⊥ : EReal) hbot_lt

/-- Pointwise infimum approximation along a countable dense family in $S_t =
\overline{\mathrm{dom} h_t}$ for a convex normal integrand $h$. -/
theorem iInf_countable_dense_le_iInf {d : ℕ} {T : ℝ}
    {h : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) → EReal}
    (hh : IsConvexNormalIntegrand h)
    {w : ℕ → Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d)}
    (hw_dense : ∀ t : Set.Icc (0 : ℝ) T,
      domainImageClosure h t = closure (Set.range (fun m ↦ w m t)))
    (t : Set.Icc (0 : ℝ) T) :
    (⨅ m : ℕ, h t (w m t)) ≤ ⨅ y : EuclideanSpace ℝ (Fin d), h t y := by
  classical
  have hw0_mem : w 0 t ∈ domainImageClosure h t := by
    rw [hw_dense t]
    exact subset_closure ⟨0, rfl⟩
  by_cases hbot : ∃ y₀ : EuclideanSpace ℝ (Fin d), h t y₀ = ⊥
  · have hw0_bot := eq_bot_on_domainImageClosure_of_exists_eq_bot hh t hbot (w 0 t) hw0_mem
    calc (⨅ m : ℕ, h t (w m t)) ≤ h t (w 0 t) := iInf_le (fun m ↦ h t (w m t)) 0
      _ = ⊥ := hw0_bot
      _ ≤ ⨅ y : EuclideanSpace ℝ (Fin d), h t y := bot_le
  · push Not at hbot
    let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (h t y).toReal
    have hφ_coe : ∀ y ∈ domAt h t, ((φ y : ℝ) : EReal) = h t y :=
      fun y hy ↦ EReal.coe_toReal (ne_of_lt hy) (hbot y)
    have hdom_conv : Convex ℝ (domAt h t) := convex_domAt hh t
    have hφ_conv : ConvexOn ℝ (domAt h t) φ := by
      refine ⟨hdom_conv, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
      have h1 : (y₁, φ y₁) ∈ epiMap h t := by simp [hφ_coe y₁ hy₁]
      have h2 : (y₂, φ y₂) ∈ epiMap h t := by simp [hφ_coe y₂ hy₂]
      have hmem := hh.2 t h1 h2 ha hb hab
      simp only [mem_epiMap_iff, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
        smul_eq_mul] at hmem
      have hy_ab : a • y₁ + b • y₂ ∈ domAt h t := hdom_conv hy₁ hy₂ ha hb hab
      rw [← hφ_coe (a • y₁ + b • y₂) hy_ab, EReal.coe_le_coe_iff] at hmem
      exact hmem
    obtain ⟨B, hB_sub, hB_span, hB_ind⟩ :=
      exists_affineIndependent ℝ (EuclideanSpace ℝ (Fin d)) (domAt h t)
    have hdom_ne : (domAt h t).Nonempty := closure_nonempty_iff.mp ⟨w 0 t, hw0_mem⟩
    have hB_nonempty : B.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      rcases hdom_ne with ⟨x, hx⟩
      have hx' : x ∈ (affineSpan ℝ (∅ : Set (EuclideanSpace ℝ (Fin d))) : Set _) := by
        rw [hB_span]
        exact subset_affineSpan ℝ _ hx
      simp at hx'
    rcases hB_nonempty with ⟨x₀, hx₀B⟩
    have h_img_fin : Finite ↑((fun p ↦ p -ᵥ x₀) '' (B \ {x₀})) :=
      ((affineIndependent_set_iff_linearIndependent_vsub ℝ hx₀B).mp hB_ind).finite
    have hB_set_fin : B.Finite := by
      have hdiff_fin : (B \ {x₀}).Finite :=
        (Set.toFinite _).of_finite_image (vsub_left_injective x₀).injOn
      simpa [Set.insert_sdiff_of_mem _ hx₀B] using hdiff_fin.insert x₀
    have hB_fintype : Fintype B := hB_set_fin.fintype
    let A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) := affineSpan ℝ B
    have hA_eq : A = affineSpan ℝ (domAt h t) := hB_span
    have hA_closed : IsClosed (A : Set (EuclideanSpace ℝ (Fin d))) :=
      A.isClosed_of_finiteDimensional
    have hS_sub_A : domainImageClosure h t ⊆ (A : Set (EuclideanSpace ℝ (Fin d))) := by
      refine hA_closed.closure_subset_iff.mpr ?_
      rw [hA_eq]
      exact subset_affineSpan ℝ (domAt h t)
    have hwA : ∀ m : ℕ, w m t ∈ A := fun m ↦ by
      apply hS_sub_A
      rw [hw_dense t]
      exact subset_closure ⟨m, rfl⟩
    have hA_ne : Nonempty A := ⟨⟨w 0 t, hwA 0⟩⟩
    let pA : B → A := fun x ↦ ⟨x.1, subset_affineSpan ℝ B x.2⟩
    have hpA_ind : AffineIndependent ℝ pA := hB_ind.of_comp A.subtype
    have hpA_tot : affineSpan ℝ (Set.range pA) = ⊤ := by
      ext ⟨x, hx⟩
      simp only [AffineSubspace.mem_top, iff_true]
      have hsub_span : (affineSpan ℝ (Set.range pA)).map A.subtype = affineSpan ℝ B := by
        rw [AffineSubspace.map_span]
        congr 1
        ext y
        simp only [Set.mem_image, Set.mem_range, AffineSubspace.coe_subtype, pA]
        constructor
        · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
          exact z.2
        · intro hyB
          exact ⟨pA ⟨y, hyB⟩, ⟨⟨y, hyB⟩, rfl⟩, rfl⟩
      have hx_mem : x ∈ (affineSpan ℝ (Set.range pA)).map A.subtype := by
        rw [hsub_span]
        exact hx
      rcases AffineSubspace.mem_map.mp hx_mem with ⟨u, hu, hu_eq⟩
      have hu_self : u = ⟨x, hx⟩ := Subtype.ext hu_eq
      rwa [← hu_self]
    let b : AffineBasis B ℝ A := ⟨pA, hpA_ind, hpA_tot⟩
    have hB_ne : Nonempty B := b.nonempty
    have hB_card_pos : 0 < Fintype.card B := Fintype.card_pos
    let cA : A := Finset.univ.centroid ℝ b
    have hc_sum_eq : cA.1 = ∑ i : B, Finset.univ.centroidWeights ℝ i • i.1 := by
      have hc1 : A.subtype cA = Finset.univ.affineCombination ℝ (fun x : B ↦ x.1)
          (Finset.univ.centroidWeights ℝ) := by
        change A.subtype (Finset.univ.centroid ℝ b) = _
        rw [Finset.centroid_def, Finset.map_affineCombination _ _ _
          (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ Finset.univ_nonempty)]
        rfl
      rw [AffineSubspace.coe_subtype] at hc1
      rw [hc1]
      exact Finset.affineCombination_eq_linear_combination Finset.univ (fun x : B ↦ x.1)
        (Finset.univ.centroidWeights ℝ)
        (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ Finset.univ_nonempty)
    have hc_conv : cA.1 ∈ convexHull ℝ B := by
      rw [hc_sum_eq]
      exact (convex_convexHull ℝ B).sum_mem
        (fun i _ ↦ by simp [Finset.centroidWeights])
        (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ Finset.univ_nonempty)
        (fun i _ ↦ subset_convexHull ℝ B i.2)
    have hc_dom : cA.1 ∈ domAt h t := convexHull_min hB_sub hdom_conv hc_conv
    let U_ri : Set A := ⋂ i : B, (b.coord i) ⁻¹' Set.Ioi 0
    have hUri_open : IsOpen U_ri :=
      isOpen_iInter_of_finite fun i ↦
        isOpen_Ioi.preimage (b.coord i).continuous_of_finiteDimensional
    have hc_Uri : cA ∈ U_ri := by
      refine Set.mem_iInter.mpr fun i ↦ ?_
      simp only [Set.mem_preimage, Set.mem_Ioi, cA, b.coord_apply_centroid (Finset.mem_univ i),
        Finset.card_univ]
      exact inv_pos.mpr (Nat.cast_pos.mpr hB_card_pos)
    rcases Metric.isOpen_iff.mp hUri_open cA hc_Uri with ⟨rc, hrc_pos, hrc_ball⟩
    let M_max : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty (fun i : B ↦ φ i.1)
    have hUri_bound : ∀ u ∈ U_ri, u.1 ∈ domAt h t ∧ φ u.1 ≤ M_max := by
      intro u hu
      have hw_pos : ∀ i : B, 0 ≤ b.coord i u := fun i ↦
        le_of_lt (Set.mem_iInter.mp hu i)
      have hw_sum : ∑ i : B, b.coord i u = 1 := b.sum_coord_apply_eq_one u
      have hu_sum_eq : u.1 = ∑ i : B, b.coord i u • i.1 := by
        have h1 :
            A.subtype u = A.subtype (Finset.univ.affineCombination ℝ b (fun i ↦ b.coord i u)) := by
          rw [b.affineCombination_coord_eq_self u]
        rw [Finset.map_affineCombination _ _ _ hw_sum] at h1
        rw [AffineSubspace.coe_subtype] at h1
        rw [h1]
        exact Finset.affineCombination_eq_linear_combination Finset.univ
          (fun i : B ↦ i.1) (fun i ↦ b.coord i u) hw_sum
      have hu_conv : u.1 ∈ convexHull ℝ B := by
        rw [hu_sum_eq]
        exact (convex_convexHull ℝ B).sum_mem (fun i _ ↦ hw_pos i) hw_sum
          (fun i _ ↦ subset_convexHull ℝ B i.2)
      have hu_dom : u.1 ∈ domAt h t := convexHull_min hB_sub hdom_conv hu_conv
      have hφ_le : φ u.1 ≤ M_max := by
        calc φ u.1 = φ (∑ i : B, b.coord i u • i.1) := by rw [hu_sum_eq]
          _ ≤ ∑ i : B, b.coord i u * φ i.1 :=
              hφ_conv.map_sum_le (fun i _ ↦ hw_pos i) hw_sum (fun i _ ↦ hB_sub i.2)
          _ ≤ ∑ i : B, b.coord i u * M_max := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              exact mul_le_mul_of_nonneg_left
                (Finset.le_sup' (fun j : B ↦ φ j.1) (Finset.mem_univ i)) (hw_pos i)
          _ = M_max := by rw [← Finset.sum_mul, hw_sum, one_mul]
      exact ⟨hu_dom, hφ_le⟩
    refine le_iInf fun y ↦ ?_
    rcases eq_top_or_lt_top (h t y) with htop | hy_dom
    · simp [htop]
    · have hy_coe : ((φ y : ℝ) : EReal) = h t y := hφ_coe y hy_dom
      rw [← hy_coe]
      refine EReal.le_of_forall_lt_iff_le.mp fun a ha ↦ ?_
      rcases EReal.exists_between_coe_real ha with ⟨r, har, hr_gt⟩
      rw [EReal.coe_lt_coe_iff] at har
      set ε : ℝ := r - φ y
      have hε : 0 < ε := sub_pos.mpr har
      have hyA : y ∈ A := by
        rw [hA_eq]
        exact subset_affineSpan ℝ (domAt h t) hy_dom
      let yA : A := ⟨y, hyA⟩
      set θ : ℝ := min (1 / 2) ((ε / 4) / (|φ cA.1 - φ y| + 1))
      have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
      have hθ_lt_one : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hθ_err : θ * (φ cA.1 - φ y) < ε / 2 := by
        calc θ * (φ cA.1 - φ y) ≤ θ * |φ cA.1 - φ y| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hθ_pos)
          _ ≤ ((ε / 4) / (|φ cA.1 - φ y| + 1)) * |φ cA.1 - φ y| :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
          _ ≤ ε / 4 := by
              rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
              nlinarith [abs_nonneg (φ cA.1 - φ y)]
          _ < ε / 2 := by linarith
      let u₀ : A := AffineMap.lineMap yA cA θ
      have hu₀_val : u₀.1 = (1 - θ) • y + θ • cA.1 := by
        change AffineMap.lineMap y cA.1 θ = _
        rw [AffineMap.lineMap_apply_module]
      have hu₀_dom : u₀.1 ∈ domAt h t := by
        rw [hu₀_val]
        exact hdom_conv hy_dom hc_dom (sub_nonneg.mpr (le_of_lt hθ_lt_one))
          (le_of_lt hθ_pos) (sub_add_cancel 1 θ)
      have hu₀_φ : φ u₀.1 ≤ (1 - θ) * φ y + θ * φ cA.1 := by
        rw [hu₀_val]
        exact hφ_conv.2 hy_dom hc_dom (sub_nonneg.mpr (le_of_lt hθ_lt_one))
          (le_of_lt hθ_pos) (sub_add_cancel 1 θ)
      let M' : ℝ := max (φ u₀.1 + 1) ((1 - θ) * φ y + θ * M_max)
      have hM'_gt : 0 < M' - φ u₀.1 := by
        have : φ u₀.1 + 1 ≤ M' := le_max_left _ _
        linarith
      set η : ℝ := min (1 / 2) ((ε / 4) / (M' - φ u₀.1))
      have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
      have hη_lt_one : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hη_err : η * (M' - φ u₀.1) < ε / 2 := by
        calc η * (M' - φ u₀.1) ≤ ((ε / 4) / (M' - φ u₀.1)) * (M' - φ u₀.1) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hM'_gt)
          _ = ε / 4 := div_mul_cancel₀ _ (ne_of_gt hM'_gt)
          _ < ε / 2 := by linarith
      have hu₀_cl : u₀.1 ∈ closure (Set.range (fun m ↦ w m t)) := by
        rw [← hw_dense t]
        exact subset_closure hu₀_dom
      rcases Metric.mem_closure_iff.mp hu₀_cl (η * θ * rc) (by positivity) with
        ⟨_, ⟨m, rfl⟩, hwm_dist⟩
      rw [dist_comm] at hwm_dist
      let wA : A := ⟨w m t, hwA m⟩
      let z_pt : EuclideanSpace ℝ (Fin d) := u₀.1 + η⁻¹ • (w m t - u₀.1)
      have hz_mem_A : z_pt ∈ A := by
        have hmem : (AffineMap.lineMap u₀ wA η⁻¹).1 ∈ A := (AffineMap.lineMap u₀ wA η⁻¹).2
        have heq : (AffineMap.lineMap u₀ wA η⁻¹).1 = z_pt := by
          change AffineMap.lineMap u₀.1 wA.1 η⁻¹ = _
          rw [AffineMap.lineMap_apply_module]
          dsimp only [z_pt, wA]
          module
        rwa [← heq]
      let q_pt : EuclideanSpace ℝ (Fin d) := cA.1 + θ⁻¹ • (z_pt - u₀.1)
      have hq_mem_A : q_pt ∈ A := by
        have hdir : z_pt - u₀.1 ∈ A.direction := A.vsub_mem_direction hz_mem_A u₀.2
        have hpt : cA.1 + (z_pt - u₀.1) ∈ A := by
          have hv := A.vadd_mem_of_mem_direction hdir cA.2
          rw [vadd_eq_add, add_comm] at hv
          exact hv
        let pA2 : A := ⟨cA.1 + (z_pt - u₀.1), hpt⟩
        have hmem : (AffineMap.lineMap cA pA2 θ⁻¹).1 ∈ A := (AffineMap.lineMap cA pA2 θ⁻¹).2
        have heq : (AffineMap.lineMap cA pA2 θ⁻¹).1 = q_pt := by
          change AffineMap.lineMap cA.1 pA2.1 θ⁻¹ = _
          rw [AffineMap.lineMap_apply_module]
          dsimp only [pA2, q_pt]
          rw [add_sub_cancel_left]
          module
        rwa [← heq]
      let qA : A := ⟨q_pt, hq_mem_A⟩
      have hq_ball : dist qA cA < rc := by
        change dist q_pt cA.1 < rc
        rw [dist_eq_norm]
        dsimp only [q_pt, z_pt]
        rw [add_sub_cancel_left, add_sub_cancel_left, smul_smul, norm_smul, Real.norm_eq_abs,
          abs_of_pos (mul_pos (inv_pos.mpr hθ_pos) (inv_pos.mpr hη_pos)), ← dist_eq_norm]
        calc θ⁻¹ * η⁻¹ * dist (w m t) u₀.1 < θ⁻¹ * η⁻¹ * (η * θ * rc) :=
              mul_lt_mul_of_pos_left hwm_dist (mul_pos (inv_pos.mpr hθ_pos) (inv_pos.mpr hη_pos))
          _ = rc := by
              field_simp [ne_of_gt hθ_pos, ne_of_gt hη_pos]
      obtain ⟨hq_dom, hq_φ⟩ := hUri_bound qA (hrc_ball hq_ball)
      have hz_eq : z_pt = (1 - θ) • y + θ • q_pt := by
        dsimp only [q_pt]
        rw [smul_add, smul_smul, mul_inv_cancel₀ (ne_of_gt hθ_pos), one_smul, hu₀_val]
        module
      have hz_dom : z_pt ∈ domAt h t := by
        rw [hz_eq]
        exact hdom_conv hy_dom hq_dom (sub_nonneg.mpr (le_of_lt hθ_lt_one))
          (le_of_lt hθ_pos) (sub_add_cancel 1 θ)
      have hz_φ : φ z_pt ≤ M' := by
        calc φ z_pt = φ ((1 - θ) • y + θ • q_pt) := by rw [hz_eq]
          _ ≤ (1 - θ) * φ y + θ * φ q_pt :=
              hφ_conv.2 hy_dom hq_dom (sub_nonneg.mpr (le_of_lt hθ_lt_one))
                (le_of_lt hθ_pos) (sub_add_cancel 1 θ)
          _ ≤ (1 - θ) * φ y + θ * M_max := by
              linarith [mul_le_mul_of_nonneg_left hq_φ (le_of_lt hθ_pos)]
          _ ≤ M' := le_max_right _ _
      have hw_eq : w m t = (1 - η) • u₀.1 + η • z_pt := by
        dsimp only [z_pt]
        rw [smul_add, smul_smul, mul_inv_cancel₀ (ne_of_gt hη_pos), one_smul]
        module
      have hw_dom : w m t ∈ domAt h t := by
        rw [hw_eq]
        exact hdom_conv hu₀_dom hz_dom (sub_nonneg.mpr (le_of_lt hη_lt_one))
          (le_of_lt hη_pos) (sub_add_cancel 1 η)
      have hw_φ_lt : φ (w m t) < r := by
        have hstep1 : φ (w m t) ≤ (1 - η) * φ u₀.1 + η * φ z_pt := by
          rw [hw_eq]
          exact hφ_conv.2 hu₀_dom hz_dom (sub_nonneg.mpr (le_of_lt hη_lt_one))
            (le_of_lt hη_pos) (sub_add_cancel 1 η)
        have hstep2 : η * φ z_pt ≤ η * M' :=
          mul_le_mul_of_nonneg_left hz_φ (le_of_lt hη_pos)
        dsimp only [ε] at hθ_err hη_err
        linarith
      have hle_m : (⨅ k : ℕ, h t (w k t)) ≤ h t (w m t) :=
        iInf_le (fun k ↦ h t (w k t)) m
      rw [← hφ_coe (w m t) hw_dom] at hle_m
      have hw_ereal_lt : ((φ (w m t) : ℝ) : EReal) < (r : EReal) :=
        EReal.coe_lt_coe_iff.mpr hw_φ_lt
      exact le_of_lt (lt_of_le_of_lt (hle_m.trans (le_of_lt hw_ereal_lt)) hr_gt)

end ConvexInfimumApprox

end Papers.arxiv_2204_04632
