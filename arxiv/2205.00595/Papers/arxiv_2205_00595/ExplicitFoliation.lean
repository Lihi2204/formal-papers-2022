module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Richard Evan Schwartz, "Trisecting the 9-vertex complex projective plane", arXiv:2205.00595 (v4),
https://arxiv.org/abs/2205.00595v4. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2205_00595.ExplicitDisks

/-!
# Explicit Bigon Foliation and the Half-Ball $Y_{14} \subseteq B_{14}$

Formalization of Section 6 (part 2) and Section 7 (part 1, `CP2paper.tex` lines 639–659 and
723–754) of Richard Evan Schwartz, *Trisecting the 9-vertex complex projective plane*
(`arXiv:2205.00595v4`): the upper half solid torus $\Upsilon_{14}$, the polygonal bigon foliation
and core of $Y_{14}$, the transferred disk foliation $[0, 1] \times D^2 \simeq_t \Upsilon_{14}$,
and the polar foliation map $[0, 1] \times D^2 \to Y_{14} \subseteq B_{14}$.
-/

@[expose] public section

namespace Papers.arxiv_2205_00595.ExplicitFoliation

open Metric Set Function Topology TauCeti TauCeti.ComplexProjectiveSpace
open Papers.arxiv_2205_00595.ComplexProjectiveTrisection
open Papers.arxiv_2205_00595.CP2Nine
open Papers.arxiv_2205_00595.FlatTorusIsometry

noncomputable section

/-! ### 2. The Upper Half Solid Torus $\Upsilon_{14} \subseteq \beta_{14}$ -/

/-- The upper half solid torus
$\Upsilon_{14} = \{[1 : u : z] : |u| = 1, \mathrm{Im}\, u \ge 0, |z| \le 1\}$
(`CP2paper.tex` lines 641–643). -/
def upsilon14 : Set (ComplexProjectiveSpace 2) :=
  {p | ∃ u z : ℂ, ‖u‖ = 1 ∧ 0 ≤ u.im ∧ ‖z‖ ≤ 1 ∧ p = affineParam 0 ![u, z]}

theorem upsilon14_subset_beta14 : upsilon14 ⊆ beta14 := by
  rintro p ⟨u, z, hu, -, hz, rfl⟩
  exact (mem_beta14_iff_norm_ratio _).2 ⟨by simp, by simpa using hu, by simpa using hz⟩

theorem point_I_zero_mem_upsilon14 : affineParam 0 ![Complex.I, 0] ∈ upsilon14 :=
  ⟨Complex.I, 0, by simp, by simp, by simp, rfl⟩

theorem point_exp4pi7_zero_mem_upsilon14 :
    affineParam 0 ![Complex.exp (4 * Real.pi * Complex.I / 7), 0] ∈ upsilon14 := by
  have heq : (4 * Real.pi * Complex.I / 7 : ℂ) = ((4 * Real.pi / 7 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  refine ⟨Complex.exp (4 * Real.pi * Complex.I / 7), 0, ?_, ?_, by simp, rfl⟩
  · rw [heq]; exact Complex.norm_exp_ofReal_mul_I _
  · rw [heq, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])

theorem point_one_I_mem_delta14DoublePrime :
    affineParam 0 ![1, Complex.I] ∈ delta14DoublePrime :=
  ⟨Complex.I, by simp, rfl⟩

/-- Product parameterization `[0, π] × D² ≃ₜ ϒ₁₄` sending `(t, z) ↦ [1 : e^{it} : z]`. -/
def upsilon14HomeomorphProd :
    (Set.Icc (0 : ℝ) Real.pi × Metric.closedBall (0 : ℂ) 1) ≃ₜ upsilon14 :=
  let toF : Set.Icc (0 : ℝ) Real.pi × Metric.closedBall (0 : ℂ) 1 → upsilon14 := fun q ↦
    ⟨affineParam 0 ![Complex.exp (q.1.1 * Complex.I), q.2.1],
      ⟨Complex.exp (q.1.1 * Complex.I), q.2.1, Complex.norm_exp_ofReal_mul_I _,
        by rw [Complex.exp_ofReal_mul_I_im]
           exact Real.sin_nonneg_of_nonneg_of_le_pi q.1.2.1 q.1.2.2,
        mem_closedBall_zero_iff.1 q.2.2, rfl⟩⟩
  let invF : upsilon14 → Set.Icc (0 : ℝ) Real.pi × Metric.closedBall (0 : ℂ) 1 := fun p ↦
    have hp := (mem_beta14_iff_norm_ratio p.1).1 (upsilon14_subset_beta14 p.2)
    have him : 0 ≤ (ratio 0 1 p.1).im := by
      rcases p.2 with ⟨u, z, _, huim, _, hp_eq⟩; rw [hp_eq]; simpa using huim
    (⟨Complex.arg (ratio 0 1 p.1), Complex.arg_nonneg_iff.2 him, Complex.arg_le_pi _⟩,
     ⟨ratio 0 2 p.1, mem_closedBall_zero_iff.2 hp.2.2⟩)
  let e : (Set.Icc (0 : ℝ) Real.pi × Metric.closedBall (0 : ℂ) 1) ≃ upsilon14 :=
    { toFun := toF
      invFun := invF
      left_inv := fun q ↦ by
        ext
        · change Complex.arg
              (ratio 0 1 (affineParam 0 ![Complex.exp (q.1.1 * Complex.I), q.2.1])) = q.1.1
          have hr1 : ratio 0 1 (affineParam 0 ![Complex.exp (q.1.1 * Complex.I), q.2.1]) =
              Complex.exp (q.1.1 * Complex.I) := by simp
          rw [hr1, Complex.arg_exp_mul_I]
          exact (toIocMod_eq_self Real.two_pi_pos).2
            ⟨by linarith [Real.pi_pos, q.1.2.1], by linarith [Real.pi_pos, q.1.2.2]⟩
        · change ratio 0 2 (affineParam 0 ![Complex.exp (q.1.1 * Complex.I), q.2.1]) = q.2.1
          simp
      right_inv := fun p ↦ Subtype.ext <| by
        rcases p.2 with ⟨u, z, hunorm, _, _, hp_eq⟩
        have harg : Complex.exp ((Complex.arg u : ℂ) * Complex.I) = u := by
          have h := Complex.norm_mul_exp_arg_mul_I u
          rwa [hunorm, Complex.ofReal_one, one_mul] at h
        change affineParam 0 ![Complex.exp ((Complex.arg (ratio 0 1 p.1) : ℂ) * Complex.I),
          ratio 0 2 p.1] = p.1
        rw [hp_eq]; simp [harg] }
  have hcont : Continuous toF := by
    refine Continuous.subtype_mk ((continuous_affineParam 0).comp (continuous_pi fun i ↦ ?_)) _
    fin_cases i
    · exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
          continuous_const)
    · exact continuous_subtype_val.comp continuous_snd
  hcont.homeoOfEquivCompactToT2 (f := e)

theorem upsilon14_union_tauComplex : upsilon14 ∪ tauComplex '' upsilon14 = beta14 := by
  ext p; rw [mem_union, tauComplex.image_eq_preimage_symm]
  have hsym : (tauComplex.symm p : ComplexProjectiveSpace 2) = tauComplex p := by
    apply tauComplex.injective; simp [tauComplex_involutive]
  change p ∈ upsilon14 ∨ tauComplex.symm p ∈ upsilon14 ↔ p ∈ beta14; rw [hsym]
  refine ⟨fun h ↦ h.elim (fun hp ↦ upsilon14_subset_beta14 hp) (fun hp ↦ ?_), fun hp ↦ ?_⟩
  · rcases hp with ⟨u, z, hu, _, hz, hpeq⟩
    have h := congrArg tauComplex hpeq; rw [tauComplex_involutive] at h
    have hc : tauComplex (affineParam 0 ![u, z]) ∈ affineOpen 0 :=
      (conjHomeomorph_mem_affineOpen_iff 0 _).2 (by simp)
    rw [h]; refine (mem_beta14_iff_norm_ratio _).2 ⟨hc, ?_, ?_⟩
    · change ‖ratio 0 1 (conjHomeomorph 2 (affineParam 0 ![u, z]))‖ = 1
      rw [ratio_conjHomeomorph]; simpa using hu
    · change ‖ratio 0 2 (conjHomeomorph 2 (affineParam 0 ![u, z]))‖ ≤ 1
      rw [ratio_conjHomeomorph]; simpa using hz
  · obtain ⟨h0, hu, hz⟩ := (mem_beta14_iff_norm_ratio p).1 hp
    have hp_eq : p = affineParam 0 ![ratio 0 1 p, ratio 0 2 p] := by
      refine (eq_iff_ratio_eq h0 (by simp)).2 fun i ↦ ?_; fin_cases i <;> simp
    by_cases him : 0 ≤ (ratio 0 1 p).im
    · exact Or.inl ⟨ratio 0 1 p, ratio 0 2 p, hu, him, hz, hp_eq⟩
    · push Not at him; right
      have hc : tauComplex p ∈ affineOpen 0 := (conjHomeomorph_mem_affineOpen_iff 0 _).2 h0
      refine ⟨starRingEnd ℂ (ratio 0 1 p), starRingEnd ℂ (ratio 0 2 p),
        by simpa using hu, by simp; linarith, by simpa using hz, ?_⟩
      refine (eq_iff_ratio_eq hc (by simp)).2 fun i ↦ ?_
      change ratio 0 ((0 : Fin 3).succAbove i) (conjHomeomorph 2 p) = _
      rw [ratio_conjHomeomorph]; fin_cases i <;> simp

theorem upsilon14_inter_tauComplex :
    upsilon14 ∩ tauComplex '' upsilon14 = delta14Prime ∪ delta14DoublePrime := by
  ext p; rw [mem_inter_iff, tauComplex.image_eq_preimage_symm, mem_union]
  have hsym : (tauComplex.symm p : ComplexProjectiveSpace 2) = tauComplex p := by
    apply tauComplex.injective; simp [tauComplex_involutive]
  change p ∈ upsilon14 ∧ tauComplex.symm p ∈ upsilon14 ↔
    p ∈ delta14Prime ∨ p ∈ delta14DoublePrime; rw [hsym]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨u, z, hu, huim, hz, rfl⟩, ⟨u', z', _, hu'im, _, hceq⟩⟩
    have hr1 : starRingEnd ℂ u = u' := by
      have h := congrArg (ratio 0 1) hceq
      change ratio 0 1 (conjHomeomorph 2 (affineParam 0 ![u, z])) = _ at h
      rw [ratio_conjHomeomorph] at h; simpa using h
    have huim0 : u.im = 0 := by
      have h1 : (starRingEnd ℂ u).im = -u.im := Complex.conj_im u; rw [hr1] at h1; linarith
    have hre_sq : u.re ^ 2 = 1 := by
      have hns := Complex.normSq_apply u
      rw [← Complex.sq_norm, hu, one_pow, huim0] at hns; nlinarith
    rcases sq_eq_one_iff.1 hre_sq with hre1 | hrem1
    · right; refine ⟨z, hz, ?_⟩
      congr 1; ext i; fin_cases i
      · exact Complex.ext (by simp [hre1]) (by simp [huim0])
      · rfl
    · left; refine ⟨z, hz, ?_⟩
      congr 1; ext i; fin_cases i
      · exact Complex.ext (by simp [hrem1]) (by simp [huim0])
      · rfl
  · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · refine ⟨⟨-1, z, by simp, by simp, hz, rfl⟩, ?_⟩
      rw [tauComplex_affineParam, map_neg, map_one]
      exact ⟨-1, starRingEnd ℂ z, by simp, by simp, by simpa using hz, rfl⟩
    · refine ⟨⟨1, z, by simp, by simp, hz, rfl⟩, ?_⟩
      rw [tauComplex_affineParam, map_one]
      exact ⟨1, starRingEnd ℂ z, by simp, by simp, by simpa using hz, rfl⟩

theorem tauComplex_image_upsilon14_eq_closure :
    tauComplex '' upsilon14 = closure (beta14 \ upsilon14) := by
  have hsub : beta14 \ upsilon14 ⊆ tauComplex '' upsilon14 := by
    intro p ⟨hpb, hpnot⟩; rw [← upsilon14_union_tauComplex] at hpb; exact hpb.resolve_left hpnot
  have hclosed : IsClosed (tauComplex '' upsilon14) := by
    rw [tauComplex.image_eq_preimage_symm]
    refine IsCompact.isClosed ?_ |>.preimage tauComplex.symm.continuous
    have heq : upsilon14 = Set.range (Subtype.val ∘ upsilon14HomeomorphProd) := by
      ext p; simp only [mem_range, comp_apply]
      exact ⟨fun hp ↦ ⟨upsilon14HomeomorphProd.symm ⟨p, hp⟩,
        congrArg Subtype.val (upsilon14HomeomorphProd.apply_symm_apply _)⟩,
        fun ⟨q, hq⟩ ↦ hq ▸ (upsilon14HomeomorphProd q).2⟩
    rw [heq]; exact isCompact_range (continuous_subtype_val.comp upsilon14HomeomorphProd.continuous)
  refine Subset.antisymm ?_ (closure_minimal hsub hclosed)
  rintro _ ⟨p, ⟨u, z, hu, huim, hz, rfl⟩, rfl⟩
  rw [tauComplex_affineParam]
  by_cases him0 : u.im = 0
  · have hre_sq : u.re ^ 2 = 1 := by
      have hns := Complex.normSq_apply u
      rw [← Complex.sq_norm, hu, one_pow, him0] at hns; nlinarith
    have hconj_u : starRingEnd ℂ u = u := Complex.ext (by simp) (by simp [him0])
    have ht : Filter.Tendsto (fun θ : ℝ ↦
        affineParam 0 ![u * Complex.exp ((-u.re * θ : ℝ) * Complex.I), starRingEnd ℂ z])
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (affineParam 0 ![starRingEnd ℂ u, starRingEnd ℂ z])) := by
      refine (continuous_affineParam 0).continuousAt.tendsto.comp (tendsto_pi_nhds.2 fun i ↦ ?_)
      fin_cases i
      · have h0 : Filter.Tendsto (fun θ : ℝ ↦ ((-u.re * θ : ℝ) : ℂ) * Complex.I)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          have h1 : Filter.Tendsto (fun θ : ℝ ↦ -u.re * θ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
            have h2 : Filter.Tendsto (fun θ : ℝ ↦ θ) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) :=
              tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt.tendsto
            simpa using (tendsto_const_nhds (x := -u.re)).mul h2
          simpa using
            (Complex.continuous_ofReal.continuousAt.tendsto.comp h1).mul tendsto_const_nhds
        rw [hconj_u]
        simpa using tendsto_const_nhds.mul (Complex.continuous_exp.continuousAt.tendsto.comp h0)
      · exact tendsto_const_nhds
    refine mem_closure_of_tendsto ht
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT Real.pi_pos) fun θ hθ ↦ ⟨?_, ?_⟩)
    · refine (mem_beta14_iff_norm_ratio _).2 ⟨by simp, ?_, ?_⟩
      · have hrat : ratio 0 1 (affineParam 0
            ![u * Complex.exp ((-u.re * θ : ℝ) * Complex.I), starRingEnd ℂ z]) =
            u * Complex.exp ((-u.re * θ : ℝ) * Complex.I) := by simp
        rw [hrat, Complex.norm_mul, hu, one_mul,
          show (-u.re * θ : ℝ) * Complex.I = ((-u.re * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      · simpa using hz
    · rintro ⟨u', z', _, hu'im, _, hceq⟩
      have hr1 : u * Complex.exp ((-u.re * θ : ℝ) * Complex.I) = u' := by
        simpa using congrArg (ratio 0 1) hceq
      have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      have him_neg : (u * Complex.exp ((-u.re * θ : ℝ) * Complex.I)).im < 0 := by
        rw [Complex.mul_im, him0, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im,
          show -u.re * θ = -θ * u.re by ring]
        rcases sq_eq_one_iff.1 hre_sq with h1 | hm1
        · rw [h1, mul_one, Real.sin_neg]; linarith
        · rw [hm1]; simp only [mul_neg, mul_one, neg_neg]; linarith
      rw [hr1] at him_neg; linarith
  · refine subset_closure ⟨(mem_beta14_iff_norm_ratio _).2 ⟨by simp, by simpa using hu,
        by simpa using hz⟩, ?_⟩
    rintro ⟨u', z', _, hu'im, _, hceq⟩
    have hr1 : starRingEnd ℂ u = u' := by simpa using congrArg (ratio 0 1) hceq
    have h1 : (starRingEnd ℂ u).im = -u.im := Complex.conj_im u
    have huim_pos : 0 < u.im := lt_of_le_of_ne huim (Ne.symm him0)
    rw [hr1] at h1; linarith [huim_pos, hu'im, h1]

/-! ### 3. Polygonal Bigon Foliation, Core Path, and Polar Foliation of $Y_{14}$ -/

/-- Piecewise-linear boundary profile of the grey triangle `{2, 5, 9}` on `[-1/7, 6/7]`. -/
def sHalfReal (r : ℝ) : ℝ :=
  if r ≤ 2 / 7 then (2 + 2 * r) / 3
  else if r ≤ 3 / 7 then 2 - 4 * r
  else (2 / 3) * r

lemma continuous_sHalfReal : Continuous sHalfReal := by
  unfold sHalfReal
  have h1 : Continuous (fun r : ℝ ↦ (2 + 2 * r) / 3) :=
    (continuous_const.add (continuous_const.mul continuous_id)).div_const 3
  have h2 : Continuous (fun r : ℝ ↦ 2 - 4 * r) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have h3 : Continuous (fun r : ℝ ↦ (2 / 3 : ℝ) * r) :=
    continuous_const.mul continuous_id
  refine Continuous.if_le h1 (Continuous.if_le h2 h3 continuous_id continuous_const fun r hr ↦ ?_)
    continuous_id continuous_const fun r hr ↦ ?_
  · linarith
  · rw [ite_eq_left (by linarith)]; linarith

lemma sHalfReal_bounds {r : ℝ} (hr0 : -1 / 7 ≤ r) (hr1 : r ≤ 6 / 7) :
    2 / 7 ≤ sHalfReal r ∧ sHalfReal r ≤ 6 / 7 := by
  unfold sHalfReal
  split_ifs with h1 h2
  · constructor <;> linarith
  · push Not at h1; constructor <;> linarith
  · push Not at h1 h2; constructor <;> linarith

lemma sHalfReal_periodic : sHalfReal (-1 / 7 + 1) = sHalfReal (-1 / 7) := by
  unfold sHalfReal; norm_num

lemma continuous_liftIco_sHalfReal :
    Continuous (AddCircle.liftIco (1 : ℝ) (-1 / 7) sHalfReal) := by
  let f : ℝ → ℝ := fun x ↦ AddCircle.liftIco (1 : ℝ) (-1 / 7) sHalfReal (x : AddCircle (1 : ℝ))
  change Continuous (AddCircle.liftIco (1 : ℝ) (-1 / 7) sHalfReal)
  refine (QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap).continuous_iff.2 ?_
  have h0 : ContinuousOn f (Set.Icc (-8 / 7) (-1 / 7)) := by
    have hcomp : Continuous (fun x : ℝ ↦ sHalfReal (x + 1)) :=
      continuous_sHalfReal.comp (continuous_id.add continuous_const)
    refine hcomp.continuousOn.congr fun x hx ↦ ?_
    by_cases hlt : x < -1 / 7
    · have hcoe : ((x : ℝ) : AddCircle (1 : ℝ)) = ((x + 1 : ℝ) : AddCircle (1 : ℝ)) := by
        rw [QuotientAddGroup.eq_iff_sub_mem]; refine ⟨(-1 : ℤ), ?_⟩; simp
      dsimp only [f]; rw [hcoe]
      exact AddCircle.liftIco_coe_apply ⟨by linarith [hx.1], by linarith⟩
    · have heq : x = -1 / 7 := le_antisymm hx.2 (not_lt.1 hlt)
      subst heq; dsimp only [f]
      rw [AddCircle.liftIco_coe_apply ⟨by norm_num, by norm_num⟩]
      exact sHalfReal_periodic.symm
  have h1 : ContinuousOn f (Set.Icc (-1 / 7) (6 / 7)) := by
    refine continuous_sHalfReal.continuousOn.congr fun x hx ↦ ?_
    by_cases hlt : x < 6 / 7
    · exact AddCircle.liftIco_coe_apply ⟨hx.1, by linarith⟩
    · have heq6 : x = 6 / 7 := le_antisymm hx.2 (not_lt.1 hlt)
      subst heq6
      have hcoe : ((6 / 7 : ℝ) : AddCircle (1 : ℝ)) = ((-1 / 7 : ℝ) : AddCircle (1 : ℝ)) := by
        rw [QuotientAddGroup.eq_iff_sub_mem]; refine ⟨(1 : ℤ), ?_⟩; simp; norm_num
      dsimp only [f]
      rw [hcoe, AddCircle.liftIco_coe_apply ⟨by norm_num, by norm_num⟩]
      simpa [show (-1 / 7 : ℝ) + 1 = 6 / 7 by norm_num] using sHalfReal_periodic.symm
  have h2 : ContinuousOn f (Set.Icc (6 / 7) (13 / 7)) := by
    have hcomp : Continuous (fun x : ℝ ↦ sHalfReal (x - 1)) :=
      continuous_sHalfReal.comp (continuous_id.sub continuous_const)
    refine hcomp.continuousOn.congr fun x hx ↦ ?_
    by_cases hlt : x < 13 / 7
    · have hcoe : ((x : ℝ) : AddCircle (1 : ℝ)) = ((x - 1 : ℝ) : AddCircle (1 : ℝ)) := by
        rw [QuotientAddGroup.eq_iff_sub_mem]; refine ⟨(1 : ℤ), ?_⟩; simp
      dsimp only [f]; rw [hcoe]
      exact AddCircle.liftIco_coe_apply ⟨by linarith [hx.1], by linarith⟩
    · have heq13 : x = 13 / 7 := le_antisymm hx.2 (not_lt.1 hlt)
      subst heq13
      have hcoe : ((13 / 7 : ℝ) : AddCircle (1 : ℝ)) = ((-1 / 7 : ℝ) : AddCircle (1 : ℝ)) := by
        rw [QuotientAddGroup.eq_iff_sub_mem]; refine ⟨(2 : ℤ), ?_⟩; simp; norm_num
      dsimp only [f]
      rw [hcoe, AddCircle.liftIco_coe_apply ⟨by norm_num, by norm_num⟩]
      simpa [show (13 / 7 : ℝ) - 1 = -1 / 7 + 1 by norm_num] using sHalfReal_periodic.symm
  have h12 : ContinuousOn f (Set.Icc (-8 / 7) (13 / 7)) := by
    have h01 : ContinuousOn f (Set.Icc (-8 / 7) (6 / 7)) := by
      rw [show Set.Icc (-8 / 7 : ℝ) (6 / 7) = Set.Icc (-8 / 7) (-1 / 7) ∪ Set.Icc (-1 / 7) (6 / 7)
        from (Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm]
      exact h0.union_of_isClosed h1 isClosed_Icc isClosed_Icc
    rw [show Set.Icc (-8 / 7 : ℝ) (13 / 7) = Set.Icc (-8 / 7) (6 / 7) ∪ Set.Icc (6 / 7) (13 / 7)
      from (Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm]
    exact h01.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  change Continuous f
  rw [continuous_iff_continuousAt]
  intro x
  let q : AddCircle (1 : ℝ) := (x : AddCircle (1 : ℝ))
  let r : ℝ := (AddCircle.equivIco (1 : ℝ) (-1 / 7) q).1
  have hr1 : -1 / 7 ≤ r := (AddCircle.equivIco (1 : ℝ) (-1 / 7) q).2.1
  have hr2 : r < -1 / 7 + 1 := (AddCircle.equivIco (1 : ℝ) (-1 / 7) q).2.2
  have hr_mk : (r : AddCircle (1 : ℝ)) = q :=
    (AddCircle.equivIco (1 : ℝ) (-1 / 7)).symm_apply_apply q
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq_iff_sub_mem.1 hr_mk)
  rw [zsmul_eq_mul, mul_one] at hk
  have hshift : f = fun y : ℝ ↦ f (y - ((-k : ℤ) : ℝ)) := by
    ext y; dsimp only [f]
    congr 1; rw [QuotientAddGroup.eq_iff_sub_mem]; refine ⟨-k, ?_⟩; simp
  rw [hshift]
  have hx_mem : x - ((-k : ℤ) : ℝ) ∈ Set.Ioo (-8 / 7) (13 / 7) := by
    have hxk : x - ((-k : ℤ) : ℝ) = r := by push_cast; linarith
    rw [hxk]; exact ⟨by linarith, by linarith⟩
  have hsub_cont : Continuous (fun y : ℝ ↦ y - ((-k : ℤ) : ℝ)) :=
    continuous_id.sub continuous_const
  exact ContinuousAt.comp (g := f) (h12.continuousAt (Icc_mem_nhds hx_mem.1 hx_mem.2))
    hsub_cont.continuousAt

/-- Continuous periodic profile `s_{1/2}(u) ∈ [2/7, 6/7]` tracing `∂{2, 5, 9}` on `S¹`. -/
def sHalfCircle : C(Circle, ℝ) :=
  ⟨AddCircle.liftIco (1 : ℝ) (-1 / 7) sHalfReal ∘ (AddCircle.homeomorphCircle one_ne_zero).symm,
   continuous_liftIco_sHalfReal.comp (AddCircle.homeomorphCircle one_ne_zero).symm.continuous⟩

theorem sHalfCircle_bounds (u : Circle) : 2 / 7 ≤ sHalfCircle u ∧ sHalfCircle u ≤ 6 / 7 := by
  let q := (AddCircle.homeomorphCircle one_ne_zero).symm u
  let r : ℝ := (AddCircle.equivIco (1 : ℝ) (-1 / 7) q).1
  have hr : r ∈ Set.Ico (-1 / 7) (-1 / 7 + 1) := (AddCircle.equivIco (1 : ℝ) (-1 / 7) q).2
  change sHalfReal r ∈ Set.Icc (2 / 7) (6 / 7)
  exact sHalfReal_bounds hr.1 (by linarith [hr.2])

theorem sHalfCircle_symmAxis :
    sHalfCircle (Circle.exp (-2 * Real.pi / 7)) = 4 / 7 := by
  have hq : (AddCircle.homeomorphCircle one_ne_zero).symm (Circle.exp (-2 * Real.pi / 7)) =
      ((-1 / 7 : ℝ) : AddCircle (1 : ℝ)) := by
    apply (AddCircle.homeomorphCircle one_ne_zero).injective
    simp only [Homeomorph.apply_symm_apply, AddCircle.homeomorphCircle_apply,
      AddCircle.toCircle_apply_mk, div_one]
    ext; simp only [Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_one]
    congr 1; ring
  dsimp only [sHalfCircle, ContinuousMap.coe_mk, comp_apply]
  rw [hq, AddCircle.liftIco_coe_apply ⟨by norm_num, by norm_num⟩]
  unfold sHalfReal; norm_num

/-- Foliation coordinate `s(τ, u) ∈ [0, 1]` interpolating `0 → sHalfCircle u → 1` (`CP2paper.tex`
lines 723–728). -/
def bigonS (τ : Set.Icc (0 : ℝ) 1) (u : Circle) : ℝ :=
  if τ.1 ≤ 1 / 2 then 2 * τ.1 * sHalfCircle u
  else (2 - 2 * τ.1) * sHalfCircle u + (2 * τ.1 - 1)

theorem bigonS_bounds (τ : Set.Icc (0 : ℝ) 1) (u : Circle) :
    0 ≤ bigonS τ u ∧ bigonS τ u ≤ 1 := by
  obtain ⟨hs0, hs1⟩ := sHalfCircle_bounds u
  have hτ0 := τ.2.1; have hτ1 := τ.2.2
  unfold bigonS
  split_ifs with h
  · constructor <;> nlinarith
  · push Not at h; constructor <;> nlinarith

theorem bigonS_zero (u : Circle) : bigonS ⟨0, le_rfl, zero_le_one⟩ u = 0 := by simp [bigonS]

theorem bigonS_half (u : Circle) :
    bigonS ⟨1 / 2, by norm_num, by norm_num⟩ u = sHalfCircle u := by simp [bigonS]

theorem bigonS_one (u : Circle) :
    bigonS ⟨1, zero_le_one, le_rfl⟩ u = 1 := by simp [bigonS]; norm_num

theorem bigonS_strictMono (u : Circle) :
    StrictMono (fun τ : Set.Icc (0 : ℝ) 1 ↦ bigonS τ u) := by
  intro τ₁ τ₂ hlt
  dsimp only
  obtain ⟨hs0, hs1⟩ := sHalfCircle_bounds u
  unfold bigonS
  split_ifs with h1 h2 h2
  · nlinarith [show τ₁.1 < τ₂.1 from hlt]
  · push Not at h2
    have hle : 2 * τ₁.1 * sHalfCircle u ≤ sHalfCircle u := by nlinarith
    have hgt : sHalfCircle u < (2 - 2 * τ₂.1) * sHalfCircle u + (2 * τ₂.1 - 1) := by nlinarith
    linarith
  · push Not at h1; linarith [show τ₁.1 < τ₂.1 from hlt]
  · push Not at h1 h2; nlinarith [show τ₁.1 < τ₂.1 from hlt]

lemma continuous_bigonS :
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × Circle ↦ bigonS p.1 p.2) := by
  have hτ : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Circle ↦ p.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have hs : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Circle ↦ sHalfCircle p.2) :=
    sHalfCircle.continuous.comp continuous_snd
  unfold bigonS
  exact Continuous.if_le ((continuous_const.mul hτ).mul hs)
    (((continuous_const.sub (continuous_const.mul hτ)).mul hs).add
      ((continuous_const.mul hτ).sub continuous_const))
    hτ continuous_const fun p hp ↦ by rw [hp]; ring

/-- Polygonal/geodesic bigon foliation of `∂Y₁₄ \ (D₁₄' ∪ D₁₄'')` in `B₁₄₇`
(`CP2paper.tex` lines 723–728). -/
def bigonLoopY14 (τ : Set.Icc (0 : ℝ) 1) (u : Circle) : B147Set :=
  hexLineLoop (bigonS τ u • basePrimeHex) u

theorem bigonLoopY14_zero (u : Circle) :
    bigonLoopY14 ⟨0, le_rfl, zero_le_one⟩ u = a14Loop u := by
  rw [bigonLoopY14, bigonS_zero, zero_smul, a14Loop_def]

theorem bigonLoopY14_one (u : Circle) :
    bigonLoopY14 ⟨1, zero_le_one, le_rfl⟩ u = a14PrimeLoop u := by
  rw [bigonLoopY14, bigonS_one, one_smul, a14PrimeLoop_def]

private lemma coe_hexPlane_smul_real (c : ℝ) (x : hexPlane) :
    ((c • x : hexPlane) : Fin 3 → ℝ) = c • x.1 := rfl

theorem h147_bigonLoopY14 (τ : Set.Icc (0 : ℝ) 1) (u : Circle) :
    (h147 (bigonLoopY14 τ u) : ComplexProjectiveSpace 2) =
      affineParam 0 ![Complex.exp ((Real.pi * bigonS τ u) * Complex.I), (u : ℂ)] := by
  let r : ℝ := AddCircle.liftIco 1 (-1 / 7) id ((AddCircle.homeomorphCircle one_ne_zero).symm u)
  have hu : (u : ℂ) = Complex.exp ((2 * Real.pi * r : ℝ) * Complex.I) := by
    have hq : ((r : ℝ) : AddCircle (1 : ℝ)) = (AddCircle.homeomorphCircle one_ne_zero).symm u :=
      (AddCircle.equivIco 1 (-1 / 7)).symm_apply_apply _
    have h1 := congrArg (AddCircle.homeomorphCircle one_ne_zero) hq
    simp only [Homeomorph.apply_symm_apply, AddCircle.homeomorphCircle_apply,
      AddCircle.toCircle_apply_mk, div_one] at h1
    exact congrArg Subtype.val h1.symm
  have h1 : (h147 (bigonLoopY14 τ u) : ComplexProjectiveSpace 2) =
      hexMap (bigonS τ u • basePrimeHex + (-r) • diagDirHex) := by
    rw [h147_def, bigonLoopY14, hexLineLoop_apply]
    dsimp only [comp_apply, Homeomorph.trans_apply]
    rw [Homeomorph.apply_symm_apply]
    exact coe_hexTorusHomeomorphBeta147_mk _
  rw [h1, hu, hexMap_eq_affineParam]
  congr 1; ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      coe_hexPlane_add, coe_hexPlane_smul_real, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      basePrimeHex_def, diagDirHex_def]
  · congr 1; push_cast; ring
  · congr 1; push_cast; ring

/-- The piecewise-linear core of `Y₁₄` connecting `[14]`, `[259]`, and `[[23][89]]`
(`CP2paper.tex` lines 729–733). -/
def y14Core (τ : Set.Icc (0 : ℝ) 1) : AbstractSimplicialComplex.Realization cp2NineSubdiv :=
  if h : τ.1 ≤ 1 / 2 then
    (coneMid14 ⟨2 * τ.1, by linarith [τ.2.1], by linarith⟩
      ⟨bary259, bary259_mem_B14DoublePrimeSet⟩).1
  else
    (coneB14Prime ⟨2 - 2 * τ.1, by linarith [τ.2.2], by push Not at h; linarith⟩
      ⟨bary259, bary259_mem_B14PrimeSet⟩).1

theorem y14Core_zero : y14Core ⟨0, le_rfl, zero_le_one⟩ = vertexMid14 := by
  apply Subtype.ext; ext v
  rw [y14Core, dite_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2), coneMid14_val, vertexMid14_def]; simp

theorem y14Core_half : y14Core ⟨1 / 2, by norm_num, by norm_num⟩ = bary259 := by
  apply Subtype.ext; ext v
  rw [y14Core, dite_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2), coneMid14_val]; simp

theorem y14Core_one : y14Core ⟨1, zero_le_one, le_rfl⟩ = bary2389 := by
  dsimp only [y14Core]; rw [dite_eq_right (by norm_num : ¬((1 : ℝ) ≤ 1 / 2))]
  have h0 : (⟨2 - 2 * (1 : ℝ), by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1) =
      ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext (by norm_num)
  rw [h0]; exact congrArg Subtype.val (coneB14Prime_zero _)

/-- Explicit transferred disk foliation `[0, 1] × D² ≃ₜ ϒ₁₄` coning each transferred loop `γ`
to `(t_γ, 0)` on the symmetry axis `s` (`CP2paper.tex` lines 740–754). -/
def upsilon14FoliationHomeomorph :
    (Set.Icc (0 : ℝ) 1 × Metric.closedBall (0 : ℂ) 1) ≃ₜ upsilon14 :=
  let uSym : Circle := Circle.exp (-2 * Real.pi / 7)
  let tMap : C(Set.Icc (0 : ℝ) 1 × Metric.closedBall (0 : ℂ) 1, ℝ) :=
    paramRadialConeMap
      (fun τ r u ↦ (1 - r.1) * (Real.pi * bigonS τ uSym) + r.1 * (Real.pi * bigonS τ u))
      (fun τ ↦ Real.pi * bigonS τ uSym)
      (by
        have hτ : Continuous (fun q : (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) × Circle ↦
            q.1.1) := continuous_fst.comp continuous_fst
        have hr : Continuous (fun q : (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) × Circle ↦
            q.1.2.1) := continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
        exact ((continuous_const.sub hr).mul
          (continuous_const.mul (continuous_bigonS.comp (hτ.prodMk continuous_const)))).add
          (hr.mul (continuous_const.mul (continuous_bigonS.comp (hτ.prodMk continuous_snd)))))
      (fun τ u ↦ by simp)
  have htF_mem (q : Set.Icc (0 : ℝ) 1 × Metric.closedBall (0 : ℂ) 1) :
      tMap q ∈ Set.Icc (0 : ℝ) Real.pi := by
    have hr0 : 0 ≤ ‖q.2.1‖ := norm_nonneg q.2.1
    have hr1 : ‖q.2.1‖ ≤ 1 := mem_closedBall_zero_iff.1 q.2.2
    obtain ⟨h0a, h0b⟩ := bigonS_bounds q.1 uSym
    obtain ⟨h1a, h1b⟩ := bigonS_bounds q.1 (unitCircleOfComplex q.2.1)
    have hp0 := le_of_lt Real.pi_pos
    have ha0 := mul_nonneg hp0 h0a; have hb0 := mul_nonneg hp0 h1a
    have ha1 : Real.pi * bigonS q.1 uSym ≤ Real.pi := mul_le_of_le_one_right hp0 h0b
    have hb1 : Real.pi * bigonS q.1 (unitCircleOfComplex q.2.1) ≤ Real.pi :=
      mul_le_of_le_one_right hp0 h1b
    refine ⟨by dsimp only [tMap]; rw [paramRadialConeMap_apply]; nlinarith,
      by dsimp only [tMap]; rw [paramRadialConeMap_apply]; nlinarith⟩
  let toProd (q : Set.Icc (0 : ℝ) 1 × Metric.closedBall (0 : ℂ) 1) :
      Set.Icc (0 : ℝ) Real.pi × Metric.closedBall (0 : ℂ) 1 :=
    (⟨tMap q, htF_mem q⟩, q.2)
  have hbij : Function.Bijective toProd := by
    refine ⟨fun q₁ q₂ heq ↦ ?_, fun ⟨t, w⟩ ↦ ?_⟩
    · have hw : q₁.2 = q₂.2 := congrArg
        (fun p : Set.Icc (0 : ℝ) Real.pi × Metric.closedBall (0 : ℂ) 1 ↦ p.2) heq
      have ht : tMap (q₁.1, q₂.2) = tMap (q₂.1, q₂.2) := by
        have h1 := congrArg
          (fun p : Set.Icc (0 : ℝ) Real.pi × Metric.closedBall (0 : ℂ) 1 ↦ p.1.1) heq
        have h1' : tMap (q₁.1, q₁.2) = tMap (q₂.1, q₂.2) := h1
        rwa [hw] at h1'
      have hstrict : StrictMono (fun τ : Set.Icc (0 : ℝ) 1 ↦ tMap (τ, q₂.2)) := fun a b hab ↦ by
        have h1 := bigonS_strictMono uSym hab
        have h2 := bigonS_strictMono (unitCircleOfComplex q₂.2.1) hab
        have hr1 : ‖q₂.2.1‖ ≤ 1 := mem_closedBall_zero_iff.1 q₂.2.2
        have hp := Real.pi_pos
        by_cases h0 : q₂.2.1 = 0
        · dsimp only [tMap]; rw [paramRadialConeMap_apply, paramRadialConeMap_apply]
          simp only [h0, norm_zero, sub_zero, one_mul, zero_mul, add_zero]
          exact mul_lt_mul_of_pos_left h1 hp
        · have hpos : 0 < ‖q₂.2.1‖ := norm_pos_iff.2 h0
          dsimp only [tMap]; rw [paramRadialConeMap_apply, paramRadialConeMap_apply]
          have h1' := mul_lt_mul_of_pos_left h1 hp; have h2' := mul_lt_mul_of_pos_left h2 hp
          nlinarith
      exact Prod.ext (hstrict.injective ht) hw
    · have hclamp : Continuous (fun τ : ℝ ↦
          (⟨max 0 (min 1 τ), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ :
            Set.Icc (0 : ℝ) 1)) :=
        Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
      have hcont_line : Continuous (fun τ : ℝ ↦
          tMap (⟨max 0 (min 1 τ), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, w)) :=
        tMap.continuous.comp (hclamp.prodMk continuous_const)
      have h0 : tMap (⟨0, le_rfl, zero_le_one⟩, w) = 0 := by
        dsimp only [tMap]; rw [paramRadialConeMap_apply, bigonS_zero, bigonS_zero]; ring
      have h1 : tMap (⟨1, zero_le_one, le_rfl⟩, w) = Real.pi := by
        dsimp only [tMap]; rw [paramRadialConeMap_apply, bigonS_one, bigonS_one]; ring
      have hc0 : (⟨max 0 (min 1 (0 : ℝ)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ :
          Set.Icc (0 : ℝ) 1) = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext (by norm_num)
      have hc1 : (⟨max 0 (min 1 (1 : ℝ)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ :
          Set.Icc (0 : ℝ) 1) = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext (by norm_num)
      have hmem : t.1 ∈ Set.Icc
          (tMap (⟨max 0 (min 1 0), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, w))
          (tMap (⟨max 0 (min 1 1), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, w)) := by
        rw [hc0, hc1, h0, h1]; exact t.2
      obtain ⟨τ₀, _, hτ₀_eq⟩ := intermediate_value_Icc zero_le_one hcont_line.continuousOn hmem
      let τ : Set.Icc (0 : ℝ) 1 :=
        ⟨max 0 (min 1 τ₀), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      exact ⟨(τ, w), Prod.ext (Subtype.ext hτ₀_eq) rfl⟩
  let hProd : (Set.Icc (0 : ℝ) 1 × Metric.closedBall (0 : ℂ) 1) ≃ₜ
      (Set.Icc (0 : ℝ) Real.pi × Metric.closedBall (0 : ℂ) 1) :=
    ((Continuous.subtype_mk tMap.continuous htF_mem).prodMk
      continuous_snd).homeoOfEquivCompactToT2 (f := Equiv.ofBijective toProd hbij)
  hProd.trans upsilon14HomeomorphProd

lemma sHalfCircle_eq_sHalfReal_of_Ico {u : Circle} {r : ℝ}
    (hr0 : -1 / 7 ≤ r) (hr1 : r < 6 / 7) (hu : u = Circle.exp (2 * Real.pi * r)) :
    sHalfCircle u = sHalfReal r := by
  have hq : (AddCircle.homeomorphCircle one_ne_zero).symm u = (r : AddCircle (1 : ℝ)) := by
    apply (AddCircle.homeomorphCircle one_ne_zero).injective
    simp only [Homeomorph.apply_symm_apply, AddCircle.homeomorphCircle_apply,
      AddCircle.toCircle_apply_mk, div_one, hu]
  dsimp only [sHalfCircle, ContinuousMap.coe_mk, comp_apply]
  rw [hq, AddCircle.liftIco_coe_apply ⟨hr0, by linarith⟩]

private lemma finsupp_mapDomain_apply_inj {α β M : Type*} [AddCommMonoid M]
    {f : α → β} (hf : Function.Injective f) (x : α →₀ M) (a : α) :
    Finsupp.mapDomain f x (f a) = x a := by
  rw [Finsupp.mapDomain_apply, Finsupp.sum_eq_single a
    (fun b _ hb ↦ by simp [hf.ne hb]) (fun _ ↦ by simp), Finsupp.single_eq_same]

private lemma torus7_support_map_subset_finset (y : AbstractSimplicialComplex.Realization torus7)
    {S : Finset (Fin 7)} (hy : y.1.support ⊆ S) :
    (torus7RealizationHomeomorphB147 y :
      AbstractSimplicialComplex.Realization cp2NineSubdiv).1.support ⊆
      S.image b147VertexEmbed := by
  rw [torus7RealizationHomeomorphB147_apply]
  intro v hv; rw [Finsupp.mem_support_iff] at hv
  by_cases hrange : v ∈ Set.range b147VertexEmbed
  · obtain ⟨k, rfl⟩ := hrange
    rw [finsupp_mapDomain_apply_inj b147VertexEmbed.injective] at hv
    exact Finset.mem_image_of_mem _ (hy (Finsupp.mem_support_iff.2 hv))
  · exact absurd (Finsupp.mapDomain_of_notMem_range y.1 v hrange) hv

lemma hexPlaneToTorus7_diag_support {x : hexPlane} {m₁ m₂ : ℤ}
    (h1a : (m₁ : ℝ) ≤ u1Hex x) (h1b : u1Hex x < (m₁ : ℝ) + 1)
    (h2a : (m₂ : ℝ) ≤ u2Hex x) (h2b : u2Hex x < (m₂ : ℝ) + 1)
    (heq : u2Hex x - m₂ = u1Hex x - m₁) :
    (torus7RealizationHomeomorphB147 (hexPlaneToTorus7 x) :
      AbstractSimplicialComplex.Realization cp2NineSubdiv).1.support ⊆
      ({intToFin7 (m₁ + 2 * m₂), intToFin7 (m₁ + 2 * m₂) + 3} : Finset (Fin 7)).image
        b147VertexEmbed := by
  have hf1 : ⌊u1Hex x⌋ = m₁ := Int.floor_eq_iff.2 ⟨h1a, h1b⟩
  have hf2 : ⌊u2Hex x⌋ = m₂ := Int.floor_eq_iff.2 ⟨h2a, h2b⟩
  exact torus7_support_map_subset_finset _ fun v hv ↦ by
    change v ∈ (hexPlaneToTorus7Finsupp x).support at hv
    rw [hexPlaneToTorus7Finsupp_apply] at hv
    simp only [Int.fract, hf1, hf2, heq, le_refl, ↓reduceIte, sub_self, zero_smul, add_zero,
      Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra! h; simp [Ne.symm h.1, Ne.symm h.2] at hv

lemma hexPlaneToTorus7_horz_support {x : hexPlane} {m₁ m₂ : ℤ}
    (h1a : (m₁ : ℝ) ≤ u1Hex x) (h1b : u1Hex x < (m₁ : ℝ) + 1)
    (h2 : u2Hex x = m₂) :
    (torus7RealizationHomeomorphB147 (hexPlaneToTorus7 x) :
      AbstractSimplicialComplex.Realization cp2NineSubdiv).1.support ⊆
      ({intToFin7 (m₁ + 2 * m₂), intToFin7 (m₁ + 2 * m₂) + 1} : Finset (Fin 7)).image
        b147VertexEmbed := by
  have hf1 : ⌊u1Hex x⌋ = m₁ := Int.floor_eq_iff.2 ⟨h1a, h1b⟩
  have hf2 : ⌊u2Hex x⌋ = m₂ := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
  exact torus7_support_map_subset_finset _ fun v hv ↦ by
    change v ∈ (hexPlaneToTorus7Finsupp x).support at hv
    rw [hexPlaneToTorus7Finsupp_apply] at hv
    simp only [Int.fract, hf1, hf2] at hv
    simp only [h2, sub_self, show (0 : ℝ) ≤ u1Hex x - m₁ by linarith,
      ↓reduceIte, zero_smul, add_zero, Finsupp.mem_support_iff, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra! h; simp [Ne.symm h.1, Ne.symm h.2] at hv

private lemma u1Hex_bigonPoint (s r : ℝ) :
    u1Hex (s • basePrimeHex + (-r) • diagDirHex) = s - 3 * r := by
  change (4 * (s * (-1 / 2) + (-r) * 1) + 5 * (s * 1 + (-r) * 1)) / 3 = s - 3 * r; ring

private lemma u2Hex_bigonPoint (s r : ℝ) :
    u2Hex (s • basePrimeHex + (-r) • diagDirHex) = -s / 2 - 2 * r := by
  change (5 * (s * (-1 / 2) + (-r) * 1) + (s * 1 + (-r) * 1)) / 3 = -s / 2 - 2 * r; ring

lemma bigonLoopY14_mem_B14DoublePrimeSet {τ : Set.Icc (0 : ℝ) 1} (hτ : τ.1 ≤ 1 / 2)
    (u : Circle) :
    (bigonLoopY14 τ u :
      AbstractSimplicialComplex.Realization cp2NineSubdiv) ∈ B14DoublePrimeSet := by
  obtain ⟨r, hr0, hr1, hu, hloop⟩ := hexLineLoop_equivIco (-1 / 7) (bigonS τ u • basePrimeHex) u
  dsimp only [bigonLoopY14]; rw [hloop]
  set s := bigonS τ u
  have hs_eq : s = 2 * τ.1 * sHalfReal r := by
    dsimp only [s, bigonS]
    rw [ite_eq_left hτ, sHalfCircle_eq_sHalfReal_of_Ico hr0 (by linarith) hu]
  obtain ⟨hsr0, hsr1⟩ := sHalfReal_bounds hr0 (by linarith)
  have hs0 : 0 ≤ s := by rw [hs_eq]; nlinarith [τ.2.1]
  have hs_le : s ≤ sHalfReal r := by rw [hs_eq]; nlinarith [τ.2.1]
  set x : hexPlane := s • basePrimeHex + (-r) • diagDirHex
  have hu1 : u1Hex x = s - 3 * r := u1Hex_bigonPoint s r
  have hu2 : u2Hex x = -s / 2 - 2 * r := u2Hex_bigonPoint s r
  have dp {m₁ m₂ : ℤ} {b : Bool} (τf : Finset CP2SubdivVertex)
      (h1a : (m₁ : ℝ) ≤ u1Hex x) (h1b : u1Hex x < m₁ + 1)
      (h2a : (m₂ : ℝ) ≤ u2Hex x) (h2b : u2Hex x < m₂ + 1)
      (hb : if b then ¬(u2Hex x - m₂ ≤ u1Hex x - m₁) else u2Hex x - m₂ ≤ u1Hex x - m₁)
      (hτf : τf ∈ B14DoublePrimeFacets := by rw [B14DoublePrimeFacets_def]; simp)
      (hsub : (torus7Facet (intToFin7 (m₁ + 2 * m₂), b)).image b147VertexEmbed ⊆ τf := by decide) :=
    hexPlane_mem_B14DoublePrime_of_bounds h1a h1b h2a h2b hb hτf hsub
  by_cases hr_le0 : r ≤ 0
  · have hsr : sHalfReal r = (2 + 2 * r) / 3 := by unfold sHalfReal; rw [ite_eq_left (by linarith)]
    by_cases hcorner : r = -1 / 7 ∧ s = 4 / 7
    · refine ⟨cp2NineSubdiv.isRelLowerSet_faces.prop_of_mem
        (AbstractSimplicialComplex.support_mem cp2NineSubdiv _),
        {.mid14, .orig 1, .orig 4, .orig 5}, by rw [B14DoublePrimeFacets_def]; simp, ?_⟩
      exact (hexPlaneToTorus7_diag_support (m₁ := 1) (m₂ := 0)
        (by rw [hu1, hcorner.1, hcorner.2]; norm_num) (by rw [hu1, hcorner.1, hcorner.2]; norm_num)
        (by rw [hu2, hcorner.1, hcorner.2]; norm_num) (by rw [hu2, hcorner.1, hcorner.2]; norm_num)
        (by rw [hu1, hu2, hcorner.1, hcorner.2]; norm_num)).trans (by decide)
    · have hu1_lt1 : s - 3 * r < 1 := by
        by_cases hr_eq : r = -1 / 7
        · have hs_lt : s < 4 / 7 := lt_of_le_of_ne (by linarith) (fun h ↦ hcorner ⟨hr_eq, h⟩)
          linarith
        · have hr_gt : -1 / 7 < r := lt_of_le_of_ne hr0 (Ne.symm hr_eq)
          linarith
      by_cases hs_4r : s ≤ -4 * r
      · exact dp (m₁ := 0) (m₂ := 0) (b := false) {.mid14, .center147, .orig 1, .orig 5}
          (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
          (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
          (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hu1, hu2]; push_cast; linarith)
      · by_cases hs_eq : s = (2 + 2 * r) / 3
        · refine ⟨cp2NineSubdiv.isRelLowerSet_faces.prop_of_mem
            (AbstractSimplicialComplex.support_mem cp2NineSubdiv _),
            {.mid14, .center147, .orig 8, .orig 1}, by rw [B14DoublePrimeFacets_def]; simp, ?_⟩
          exact (hexPlaneToTorus7_diag_support (m₁ := 0) (m₂ := -1)
            (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
            (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
            (by rw [hu1, hu2]; push_cast; linarith)).trans (by decide)
        · have hs_lt : s < (2 + 2 * r) / 3 := lt_of_le_of_ne (by linarith) hs_eq
          exact dp (m₁ := 0) (m₂ := -1) (b := true) {.mid14, .center147, .orig 8, .orig 1}
            (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
            (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
            (by simp only [↓reduceIte]; rw [hu1, hu2]; push_cast; intro h; linarith)
  · by_cases hr_27 : r ≤ 2 / 7
    · have hsr : sHalfReal r = (2 + 2 * r) / 3 := by unfold sHalfReal; rw [ite_eq_left hr_27]
      by_cases hs_3r : 3 * r ≤ s
      · by_cases hs_eq : s = (2 + 2 * r) / 3
        · refine ⟨cp2NineSubdiv.isRelLowerSet_faces.prop_of_mem
            (AbstractSimplicialComplex.support_mem cp2NineSubdiv _),
            {.mid14, .center147, .orig 8, .orig 1}, by rw [B14DoublePrimeFacets_def]; simp, ?_⟩
          exact (hexPlaneToTorus7_diag_support (m₁ := 0) (m₂ := -1)
            (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
            (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
            (by rw [hu1, hu2]; push_cast; linarith)).trans (by decide)
        · have hs_lt : s < (2 + 2 * r) / 3 := lt_of_le_of_ne (by linarith) hs_eq
          exact dp (m₁ := 0) (m₂ := -1) (b := true) {.mid14, .center147, .orig 8, .orig 1}
            (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
            (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
            (by simp only [↓reduceIte]; rw [hu1, hu2]; push_cast; intro h; linarith)
      · by_cases hs_23r : (2 / 3) * r ≤ s
        · exact dp (m₁ := -1) (m₂ := -1) (b := false) {.mid14, .center147, .orig 4, .orig 8}
            (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
            (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
            (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hu1, hu2]; push_cast; linarith)
        · push Not at hs_23r
          exact dp (m₁ := -1) (m₂ := -1) (b := true) {.mid14, .center147, .orig 2, .orig 4}
            (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
            (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
            (by simp only [↓reduceIte]; rw [hu1, hu2]; push_cast; intro h; linarith)
    · by_cases hr_37 : r ≤ 3 / 7
      · have hsr : sHalfReal r = 2 - 4 * r := by
          unfold sHalfReal; rw [ite_eq_right (by linarith), ite_eq_left hr_37]
        by_cases hs_23r : (2 / 3) * r ≤ s
        · exact dp (m₁ := -1) (m₂ := -1) (b := false) {.mid14, .center147, .orig 4, .orig 8}
            (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
            (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
            (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hu1, hu2]; push_cast; linarith)
        · push Not at hs_23r
          by_cases hs_3r1 : 3 * r - 1 ≤ s
          · exact dp (m₁ := -1) (m₂ := -1) (b := true) {.mid14, .center147, .orig 2, .orig 4}
              (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
              (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
              (by simp only [↓reduceIte]; rw [hu1, hu2]; push_cast; intro h; linarith)
          · exact dp (m₁ := -2) (m₂ := -1) (b := false) {.mid14, .orig 2, .orig 4, .orig 5}
              (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
              (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
              (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hu1, hu2]; push_cast; linarith)
      · have hsr : sHalfReal r = (2 / 3) * r := by
          unfold sHalfReal; rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
        by_cases hs_eq : s = (2 / 3) * r
        · refine ⟨cp2NineSubdiv.isRelLowerSet_faces.prop_of_mem
            (AbstractSimplicialComplex.support_mem cp2NineSubdiv _),
            {.mid14, .orig 1, .orig 4, .orig 5}, by rw [B14DoublePrimeFacets_def]; simp, ?_⟩
          exact (hexPlaneToTorus7_diag_support (m₁ := -2) (m₂ := -2)
            (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
            (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
            (by rw [hu1, hu2]; push_cast; linarith)).trans (by decide)
        · have hs_lt : s < (2 / 3) * r := lt_of_le_of_ne (by linarith) hs_eq
          by_cases hs_24r : s ≤ 2 - 4 * r
          · exact dp (m₁ := -2) (m₂ := -1) (b := false) {.mid14, .orig 2, .orig 4, .orig 5}
              (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
              (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
              (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hu1, hu2]; push_cast; linarith)
          · by_cases hs_3r2 : 3 * r - 2 ≤ s
            · exact dp (m₁ := -2) (m₂ := -2) (b := true) {.mid14, .orig 1, .orig 4, .orig 5}
                (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
                (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
                (by simp only [↓reduceIte]; rw [hu1, hu2]; push_cast; intro h; linarith)
            · exact dp (m₁ := -3) (m₂ := -2) (b := false) {.mid14, .center147, .orig 1, .orig 5}
                (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
                (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
                (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hu1, hu2]; push_cast; linarith)

lemma bigonLoopY14_mem_B14PrimeSet {τ : Set.Icc (0 : ℝ) 1} (hτ : 1 / 2 ≤ τ.1)
    (u : Circle) :
    (bigonLoopY14 τ u : AbstractSimplicialComplex.Realization cp2NineSubdiv) ∈ B14PrimeSet := by
  obtain ⟨r, hr0, hr1, hu, hloop⟩ := hexLineLoop_equivIco (-1 / 7) (bigonS τ u • basePrimeHex) u
  dsimp only [bigonLoopY14]; rw [hloop]
  set s := bigonS τ u
  obtain ⟨hsr0, hsr1⟩ := sHalfReal_bounds hr0 (by linarith)
  have hs_ge : sHalfReal r ≤ s := by
    rw [← sHalfCircle_eq_sHalfReal_of_Ico hr0 (by linarith) hu, ← bigonS_half u]
    exact (bigonS_strictMono u).monotone hτ
  have hs_le1 : s ≤ 1 := (bigonS_bounds τ u).2
  set x : hexPlane := s • basePrimeHex + (-r) • diagDirHex
  have hu1 : u1Hex x = s - 3 * r := u1Hex_bigonPoint s r
  have hu2 : u2Hex x = -s / 2 - 2 * r := u2Hex_bigonPoint s r
  have pr {m₁ m₂ : ℤ} {b : Bool} (τf : Finset CP2SubdivVertex)
      (h1a : (m₁ : ℝ) ≤ u1Hex x) (h1b : u1Hex x < m₁ + 1)
      (h2a : (m₂ : ℝ) ≤ u2Hex x) (h2b : u2Hex x < m₂ + 1)
      (hb : if b then ¬(u2Hex x - m₂ ≤ u1Hex x - m₁) else u2Hex x - m₂ ≤ u1Hex x - m₁)
      (hτf : τf ∈ B14PrimeFacets := by rw [B14PrimeFacets_def]; simp)
      (hsub : (torus7Facet (intToFin7 (m₁ + 2 * m₂), b)).image b147VertexEmbed ⊆ τf := by decide) :=
    hexPlane_mem_B14Prime_of_bounds h1a h1b h2a h2b hb hτf hsub
  by_cases hr_27 : r ≤ 2 / 7
  · have hsr : sHalfReal r = (2 + 2 * r) / 3 := by unfold sHalfReal; rw [ite_eq_left hr_27]
    by_cases hcorner : r = -1 / 7 ∧ s = 4 / 7
    · exact pr (m₁ := 1) (m₂ := 0) (b := false) {.orig 4, .orig 1, .orig 7, .orig 8}
        (by rw [hu1, hcorner.1, hcorner.2]; norm_num)
        (by rw [hu1, hcorner.1, hcorner.2]; norm_num)
        (by rw [hu2, hcorner.1, hcorner.2]; norm_num)
        (by rw [hu2, hcorner.1, hcorner.2]; norm_num)
        (by simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hu1, hu2, hcorner.1, hcorner.2]; norm_num)
    · have hu2_neg : -s / 2 - 2 * r < 0 := by
        by_cases hr_eq : r = -1 / 7
        · have hs_gt : 4 / 7 < s := lt_of_le_of_ne (by linarith) (fun h ↦ hcorner ⟨hr_eq, h.symm⟩)
          linarith
        · have hr_gt : -1 / 7 < r := lt_of_le_of_ne hr0 (Ne.symm hr_eq)
          linarith
      by_cases hs_24r : s ≤ 2 - 4 * r
      · by_cases hs_13r : s < 1 + 3 * r
        · exact pr (m₁ := 0) (m₂ := -1) (b := false) {.orig 1, .orig 2, .orig 7, .orig 8}
            (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
            (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
            (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hu1, hu2]; push_cast; linarith)
        · exact pr (m₁ := 1) (m₂ := -1) (b := true) {.orig 1, .orig 2, .orig 7, .orig 8}
            (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
            (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
            (by simp only [↓reduceIte]; rw [hu1, hu2]; push_cast; intro h; linarith)
      · exact pr (m₁ := 0) (m₂ := -2) (b := true) {.orig 2, .orig 5, .orig 7, .orig 8}
          (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
          (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
          (by simp only [↓reduceIte]; rw [hu1, hu2]; push_cast; intro h; linarith)
  · by_cases hr_37 : r ≤ 3 / 7
    · have hsr : sHalfReal r = 2 - 4 * r := by
        unfold sHalfReal; rw [ite_eq_right (by linarith), ite_eq_left hr_37]
      by_cases hs_eq24 : s = 2 - 4 * r
      · refine ⟨cp2NineSubdiv.isRelLowerSet_faces.prop_of_mem
          (AbstractSimplicialComplex.support_mem cp2NineSubdiv _),
          {.orig 4, .orig 1, .orig 7, .orig 8}, by rw [B14PrimeFacets_def]; simp, ?_⟩
        exact (hexPlaneToTorus7_horz_support (m₁ := -1) (m₂ := -1)
          (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
          (by rw [hu2]; push_cast; linarith)).trans (by decide)
      · have hs_gt24 : 2 - 4 * r < s := lt_of_le_of_ne (by linarith) (Ne.symm hs_eq24)
        by_cases hs_3r : s < 3 * r
        · by_cases hs_22r : (2 + 2 * r) / 3 ≤ s
          · exact pr (m₁ := -1) (m₂ := -2) (b := false) {.orig 2, .orig 5, .orig 7, .orig 8}
              (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
              (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
              (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hu1, hu2]; push_cast; linarith)
          · exact pr (m₁ := -1) (m₂ := -2) (b := true) {.orig 4, .orig 1, .orig 7, .orig 8}
              (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
              (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
              (by simp only [↓reduceIte]; rw [hu1, hu2]; push_cast; intro h; linarith)
        · exact pr (m₁ := 0) (m₂ := -2) (b := true) {.orig 2, .orig 5, .orig 7, .orig 8}
            (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
            (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
            (by simp only [↓reduceIte]; rw [hu1, hu2]; push_cast; intro h; linarith)
    · have hsr : sHalfReal r = (2 / 3) * r := by
        unfold sHalfReal; rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
      by_cases hs_44r : s ≤ 4 - 4 * r
      · by_cases hs_3r1 : s < 3 * r - 1
        · exact pr (m₁ := -2) (m₂ := -2) (b := false) {.orig 4, .orig 1, .orig 7, .orig 8}
            (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
            (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
            (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hu1, hu2]; push_cast; linarith)
        · by_cases hs_22r : (2 + 2 * r) / 3 ≤ s
          · exact pr (m₁ := -1) (m₂ := -2) (b := false) {.orig 2, .orig 5, .orig 7, .orig 8}
              (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
              (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
              (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hu1, hu2]; push_cast; linarith)
          · exact pr (m₁ := -1) (m₂ := -2) (b := true) {.orig 4, .orig 1, .orig 7, .orig 8}
              (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
              (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
              (by simp only [↓reduceIte]; rw [hu1, hu2]; push_cast; intro h; linarith)
      · exact pr (m₁ := -2) (m₂ := -3) (b := true) {.orig 1, .orig 2, .orig 7, .orig 8}
          (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
          (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
          (by simp only [↓reduceIte]; rw [hu1, hu2]; push_cast; intro h; linarith)

lemma bigonLoopY14_half_mem_greyTriangle259 (u : Circle) :
    (bigonLoopY14 ⟨1 / 2, by norm_num, by norm_num⟩ u :
      AbstractSimplicialComplex.Realization cp2NineSubdiv) ∈ greyTriangle259Set := by
  let halfIcc : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨r, hr0, hr1, hu, hloop⟩ :=
    hexLineLoop_equivIco (-1 / 7) (bigonS halfIcc u • basePrimeHex) u
  change (hexLineLoop (bigonS halfIcc u • basePrimeHex) u :
    AbstractSimplicialComplex.Realization cp2NineSubdiv).1.support ⊆ greyTriangle259
  rw [hloop]
  set s := bigonS halfIcc u
  have hs_eq : s = sHalfReal r := by
    dsimp only [s, halfIcc]
    rw [bigonS_half, sHalfCircle_eq_sHalfReal_of_Ico hr0 (by linarith) hu]
  set x : hexPlane := s • basePrimeHex + (-r) • diagDirHex
  have hu1 : u1Hex x = s - 3 * r := u1Hex_bigonPoint s r
  have hu2 : u2Hex x = -s / 2 - 2 * r := u2Hex_bigonPoint s r
  by_cases hr_27 : r ≤ 2 / 7
  · have hsr : s = (2 + 2 * r) / 3 := by rw [hs_eq]; unfold sHalfReal; rw [ite_eq_left hr_27]
    by_cases hr_eq : r = -1 / 7
    · exact (hexPlaneToTorus7_diag_support (m₁ := 1) (m₂ := 0)
        (by rw [hu1, hsr, hr_eq]; norm_num) (by rw [hu1, hsr, hr_eq]; norm_num)
        (by rw [hu2, hsr, hr_eq]; norm_num) (by rw [hu2, hsr, hr_eq]; norm_num)
        (by rw [hu1, hu2, hsr, hr_eq]; norm_num)).trans (by decide)
    · have hr_gt : -1 / 7 < r := lt_of_le_of_ne hr0 (Ne.symm hr_eq)
      exact (hexPlaneToTorus7_diag_support (m₁ := 0) (m₂ := -1)
        (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
        (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
        (by rw [hu1, hu2]; push_cast; linarith)).trans (by decide)
  · by_cases hr_37 : r ≤ 3 / 7
    · have hsr : s = 2 - 4 * r := by
        rw [hs_eq]; unfold sHalfReal; rw [ite_eq_right (by linarith), ite_eq_left hr_37]
      exact (hexPlaneToTorus7_horz_support (m₁ := -1) (m₂ := -1)
        (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
        (by rw [hu2]; push_cast; linarith)).trans (by decide)
    · have hsr : s = (2 / 3) * r := by
        rw [hs_eq]; unfold sHalfReal; rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
      exact (hexPlaneToTorus7_diag_support (m₁ := -2) (m₂ := -2)
        (by rw [hu1]; push_cast; linarith) (by rw [hu1]; push_cast; linarith)
        (by rw [hu2]; push_cast; linarith) (by rw [hu2]; push_cast; linarith)
        (by rw [hu1, hu2]; push_cast; linarith)).trans (by decide)

lemma continuous_bigonLoopY14 :
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × Circle ↦ bigonLoopY14 p.1 p.2) := by
  let g : Set.Icc (0 : ℝ) 1 × Circle → beta147 := fun p ↦
    ⟨affineParam 0 ![Complex.exp ((Real.pi * bigonS p.1 p.2) * Complex.I), (p.2 : ℂ)],
     (mem_beta147_iff_norm_ratio _).2 ⟨by simp, by
       have heq : (Real.pi * bigonS p.1 p.2) * Complex.I =
           ((Real.pi * bigonS p.1 p.2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
       simp [heq, Complex.norm_exp_ofReal_mul_I], by simp⟩⟩
  have hg : Continuous g := by
    refine Continuous.subtype_mk ((continuous_affineParam 0).comp (continuous_pi fun i ↦ ?_)) _
    fin_cases i
    · exact Complex.continuous_exp.comp
        (((continuous_const (y := (Real.pi : ℂ))).mul
          (Complex.continuous_ofReal.comp continuous_bigonS)).mul continuous_const)
    · exact continuous_subtype_val.comp continuous_snd
  have heq : (fun p : Set.Icc (0 : ℝ) 1 × Circle ↦ bigonLoopY14 p.1 p.2) = h147.symm ∘ g := by
    funext p; apply h147.injective; apply Subtype.ext
    rw [comp_apply, Homeomorph.apply_symm_apply]; exact h147_bigonLoopY14 p.1 p.2
  rw [heq]; exact h147.symm.continuous.comp hg

lemma greyTriangle259_subset_facet1478 :
    greyTriangle259 ⊆ {.orig 4, .orig 1, .orig 7, .orig 8} := by decide

lemma greyTriangle259_subset_facetM148 :
    greyTriangle259 ⊆ {.mid14, .orig 1, .orig 4, .orig 8} := by decide

/-- The midpoint `1 / 2` in the unit interval `Set.Icc (0 : ℝ) 1`. -/
def halfUnitIcc : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Convex interpolation in `{2, 5, 9}` from `[259]` to `bigonLoopY14 (1/2) u`. -/
def greyConvex (r : Set.Icc (0 : ℝ) 1) (u : Circle) :
    AbstractSimplicialComplex.Realization cp2NineSubdiv :=
  let y := (bigonLoopY14 halfUnitIcc u :
    AbstractSimplicialComplex.Realization cp2NineSubdiv)
  let f : CP2SubdivVertex →₀ ℝ := (1 - r.1) • bary259.1 + r.1 • y.1
  have hsupp : f.support ⊆ greyTriangle259 := by
    intro v hv; simp only [f, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul] at hv
    by_contra hvg
    have hb0 : bary259.1 v = 0 :=
      Finsupp.notMem_support_iff.1 fun h ↦ hvg (bary259_support_subset h)
    have hy0 : y.1 v = 0 := Finsupp.notMem_support_iff.1 fun h ↦
      hvg (bigonLoopY14_half_mem_greyTriangle259 u h)
    simp [hb0, hy0] at hv
  have hnonneg : ∀ v, 0 ≤ f v := fun v ↦ add_nonneg
    (mul_nonneg (sub_nonneg.2 r.2.2) (AbstractSimplicialComplex.Realization.nonneg _ _ v))
    (mul_nonneg r.2.1 (AbstractSimplicialComplex.Realization.nonneg _ _ v))
  have hsum : ∑ v ∈ f.support, f v = 1 := by
    have hb1 : ∑ v ∈ bary259.1.support, bary259.1 v = 1 :=
      AbstractSimplicialComplex.Realization.sum_eq_one cp2NineSubdiv bary259
    have hy1 : ∑ v ∈ y.1.support, y.1 v = 1 :=
      AbstractSimplicialComplex.Realization.sum_eq_one cp2NineSubdiv y
    have hy_sub : y.1.support ⊆ greyTriangle259 := bigonLoopY14_half_mem_greyTriangle259 u
    rw [finsupp_sum_eq_of_subset hsupp]
    simp only [f, Finsupp.add_apply, Finsupp.smul_apply, Finset.sum_add_distrib,
      smul_eq_mul, ← Finset.mul_sum]
    rw [← finsupp_sum_eq_of_subset bary259_support_subset,
      ← finsupp_sum_eq_of_subset hy_sub, hb1, hy1]; ring
  ⟨f, realization_mem_of_finsupp hnonneg hsum
    (cp2NineSubdiv.isRelLowerSet_faces.mem_of_le
      (facet_B14Prime_mem_cp2NineSubdiv {.orig 4, .orig 1, .orig 7, .orig 8}
        (by rw [B14PrimeFacets_def]; simp))
      greyTriangle259_subset_facet1478 ⟨.orig 1, by rw [greyTriangle259_def]; simp⟩)
    hsupp⟩

@[simp] theorem greyConvex_apply (r : Set.Icc (0 : ℝ) 1) (u : Circle) (v : CP2SubdivVertex) :
    (greyConvex r u).1 v =
      (1 - r.1) * bary259.1 v +
        r.1 * (bigonLoopY14 halfUnitIcc u).1.1 v := rfl

lemma greyConvex_support_subset (r : Set.Icc (0 : ℝ) 1) (u : Circle) :
    (greyConvex r u).1.support ⊆ greyTriangle259 := by
  intro v hv
  rw [Finsupp.mem_support_iff, greyConvex_apply] at hv
  by_contra hvg
  have hb0 : bary259.1 v = 0 :=
    Finsupp.notMem_support_iff.1 fun h ↦ hvg (bary259_support_subset h)
  have hy0 : (bigonLoopY14 halfUnitIcc u).1.1 v = 0 :=
    Finsupp.notMem_support_iff.1 fun h ↦ hvg (bigonLoopY14_half_mem_greyTriangle259 u h)
  rw [hb0, hy0] at hv; simp at hv

lemma greyConvex_mem_B14DoublePrimeSet (r : Set.Icc (0 : ℝ) 1) (u : Circle) :
    greyConvex r u ∈ B14DoublePrimeSet :=
  ⟨cp2NineSubdiv.isRelLowerSet_faces.prop_of_mem
    (AbstractSimplicialComplex.support_mem cp2NineSubdiv _),
   {.mid14, .orig 1, .orig 4, .orig 8}, by rw [B14DoublePrimeFacets_def]; simp,
   (greyConvex_support_subset r u).trans greyTriangle259_subset_facetM148⟩

lemma greyConvex_mem_B14PrimeSet (r : Set.Icc (0 : ℝ) 1) (u : Circle) :
    greyConvex r u ∈ B14PrimeSet :=
  ⟨cp2NineSubdiv.isRelLowerSet_faces.prop_of_mem
    (AbstractSimplicialComplex.support_mem cp2NineSubdiv _),
   {.orig 4, .orig 1, .orig 7, .orig 8}, by rw [B14PrimeFacets_def]; simp,
   (greyConvex_support_subset r u).trans greyTriangle259_subset_facet1478⟩

private def bigonLoopY14C : C(Set.Icc (0 : ℝ) 1 × Circle, B147Set) :=
  ⟨fun p ↦ bigonLoopY14 p.1 p.2, continuous_bigonLoopY14⟩

private def b147ValC : C(B147Set, AbstractSimplicialComplex.Realization cp2NineSubdiv) :=
  ⟨Subtype.val, continuous_subtype_val⟩

lemma continuous_greyConvex :
    Continuous (fun p : Set.Icc (0 : ℝ) 1 × Circle ↦ greyConvex p.1 p.2) := by
  refine continuous_to_realization_of_subset {.orig 4, .orig 1, .orig 7, .orig 8}
    (facet_B14Prime_mem_cp2NineSubdiv _ (by rw [B14PrimeFacets_def]; simp)) _
    (fun p ↦ (greyConvex_support_subset p.1 p.2).trans greyTriangle259_subset_facet1478)
    (fun v ↦ ?_)
  simp only [greyConvex_apply]
  have hr : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Circle ↦ p.1.1) :=
    continuous_subtype_val.comp continuous_fst
  let halfC : C(Circle, Set.Icc (0 : ℝ) 1 × Circle) :=
    ⟨fun u ↦ (halfUnitIcc, u), continuous_const.prodMk continuous_id⟩
  have hy0 : Continuous (fun u : Circle ↦ (bigonLoopY14 halfUnitIcc u).1.1 v) :=
    (continuous_realization_apply v).comp (b147ValC.comp (bigonLoopY14C.comp halfC)).continuous
  exact ((continuous_const.sub hr).mul continuous_const).add (hr.mul (hy0.comp continuous_snd))

/-- Inner radial reparameterization `r ↦ min (2 * r) 1` on `[0, 1] × S¹` for `diskHalfPlus`. -/
def diskHalfT1 (p : Set.Icc (0 : ℝ) 1 × Circle) : Set.Icc (0 : ℝ) 1 :=
  ⟨2 * max 0 (min (1 / 2) p.1.1), by positivity,
    by have hle : max 0 (min (1 / 2 : ℝ) p.1.1) ≤ 1 / 2 :=
         max_le (by norm_num) (min_le_left _ _); linarith⟩

/-- Outer radial parameter on `[0, 1] × S¹` for `diskHalfPlus` (`1 - r` if `flip`, else `r`). -/
def diskHalfT2 (flip : Bool) (p : Set.Icc (0 : ℝ) 1 × Circle) : Set.Icc (0 : ℝ) 1 :=
  let r := if flip then 1 - max (1 / 2) p.1.1 else max (1 / 2) p.1.1
  have hge : (1 / 2 : ℝ) ≤ max (1 / 2) p.1.1 := le_max_left _ _
  have hle : max (1 / 2) p.1.1 ≤ 1 := max_le (by norm_num) p.1.2.2
  ⟨r, by dsimp [r]; split_ifs <;> linarith, by dsimp [r]; split_ifs <;> linarith⟩

private lemma continuous_diskHalfT1 : Continuous diskHalfT1 :=
  Continuous.subtype_mk (continuous_const.mul (continuous_const.max
    (continuous_const.min (continuous_subtype_val.comp continuous_fst)))) _

private lemma continuous_diskHalfT2 (flip : Bool) : Continuous (diskHalfT2 flip) := by
  have ht : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Circle ↦ max (1 / 2 : ℝ) p.1.1) :=
    continuous_const.max (continuous_subtype_val.comp continuous_fst)
  refine Continuous.subtype_mk ?_ _
  change Continuous (fun p : Set.Icc (0 : ℝ) 1 × Circle ↦
    if flip then 1 - max (1 / 2 : ℝ) p.1.1 else max (1 / 2 : ℝ) p.1.1)
  cases flip <;> [exact ht; exact continuous_const.sub ht]

/-- Piecewise polar disk map `[0, 1] × S¹ → |subdiv(ℂℙ²_9)|` underlying `D_L^+` and `D_U^+`. -/
def diskHalfPlus (flip : Bool) :
    C(Set.Icc (0 : ℝ) 1 × Circle, AbstractSimplicialComplex.Realization cp2NineSubdiv) where
  toFun p :=
    if p.1.1 ≤ 1 / 2 then greyConvex (diskHalfT1 p) p.2
    else (bigonLoopY14 (diskHalfT2 flip p) p.2).1
  continuous_toFun := by
    have hcont_t : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Circle ↦ p.1.1) :=
      continuous_subtype_val.comp continuous_fst
    have hmap1 : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Circle ↦ (diskHalfT1 p, p.2)) :=
      continuous_diskHalfT1.prodMk continuous_snd
    have hf1 : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Circle ↦ greyConvex (diskHalfT1 p) p.2) :=
      continuous_greyConvex.comp hmap1
    let map2C : C(Set.Icc (0 : ℝ) 1 × Circle, Set.Icc (0 : ℝ) 1 × Circle) :=
      ⟨fun p ↦ (diskHalfT2 flip p, p.2), (continuous_diskHalfT2 flip).prodMk continuous_snd⟩
    have hf2 : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Circle ↦
        (bigonLoopY14 (diskHalfT2 flip p) p.2).1) :=
      (b147ValC.comp (bigonLoopY14C.comp map2C)).continuous
    refine Continuous.if_le hf1 hf2 hcont_t continuous_const fun p hp ↦ ?_
    have ht1 : diskHalfT1 p = ⟨1, zero_le_one, le_rfl⟩ := by
      ext; dsimp only [diskHalfT1]; rw [hp]; norm_num
    have ht2 : diskHalfT2 flip p = halfUnitIcc := by
      ext; dsimp only [diskHalfT2, halfUnitIcc]; rw [hp]; split_ifs <;> norm_num
    rw [ht1, ht2]; apply Subtype.ext; ext v; rw [greyConvex_apply]; norm_num

/-- Continuous polar disk `D_L^+ : [0, 1] × S¹ → B₁₄''` bounded by `a₁₄` with center `[259]`. -/
def diskDLPlus : C(Set.Icc (0 : ℝ) 1 × Circle, B14DoublePrimeSet) :=
  let hmem : ∀ p : Set.Icc (0 : ℝ) 1 × Circle, diskHalfPlus true p ∈ B14DoublePrimeSet := by
    intro p; dsimp only [diskHalfPlus, ContinuousMap.coe_mk]
    split_ifs with hr
    · exact greyConvex_mem_B14DoublePrimeSet _ p.2
    · refine bigonLoopY14_mem_B14DoublePrimeSet ?_ p.2
      push Not at hr; dsimp only [diskHalfT2]
      have hm : max (1 / 2 : ℝ) p.1.1 = p.1.1 := max_eq_right (by linarith)
      simp only [↓reduceIte]; linarith
  ⟨fun p ↦ ⟨diskHalfPlus true p, hmem p⟩,
   Continuous.subtype_mk (diskHalfPlus true).continuous hmem⟩

/-- Continuous polar disk `D_U^+ : [0, 1] × S¹ → B₁₄'` bounded by `a₁₄'` with center `[259]`. -/
def diskDUPlus : C(Set.Icc (0 : ℝ) 1 × Circle, B14PrimeSet) :=
  let hmem : ∀ p : Set.Icc (0 : ℝ) 1 × Circle, diskHalfPlus false p ∈ B14PrimeSet := by
    intro p; dsimp only [diskHalfPlus, ContinuousMap.coe_mk]
    split_ifs with hr
    · exact greyConvex_mem_B14PrimeSet _ p.2
    · refine bigonLoopY14_mem_B14PrimeSet ?_ p.2
      push Not at hr; dsimp only [diskHalfT2]
      have hm : max (1 / 2 : ℝ) p.1.1 = p.1.1 := max_eq_right (by linarith)
      simp only [Bool.false_eq_true, ↓reduceIte]; linarith
  ⟨fun p ↦ ⟨diskHalfPlus false p, hmem p⟩,
   Continuous.subtype_mk (diskHalfPlus false).continuous hmem⟩

@[simp] theorem diskHalfPlus_apply (flip : Bool) (p : Set.Icc (0 : ℝ) 1 × Circle) :
    diskHalfPlus flip p =
      if p.1.1 ≤ 1 / 2 then greyConvex (diskHalfT1 p) p.2
      else (bigonLoopY14 (diskHalfT2 flip p) p.2).1 := rfl

@[simp] theorem diskDLPlus_apply (p : Set.Icc (0 : ℝ) 1 × Circle) :
    (diskDLPlus p).1 = diskHalfPlus true p := rfl

@[simp] theorem diskDUPlus_apply (p : Set.Icc (0 : ℝ) 1 × Circle) :
    (diskDUPlus p).1 = diskHalfPlus false p := rfl

/-- Quotient `num / den` in `[0, 1]` for `0 ≤ num ≤ den` (defaulting to `0` when `den = 0`). -/
def safeDivUnit (num den : ℝ) (h0 : 0 ≤ num) (h1 : num ≤ den) : Set.Icc (0 : ℝ) 1 :=
  if hden : den = 0 then ⟨0, le_rfl, zero_le_one⟩
  else
    have hpos : 0 < den := lt_of_le_of_ne (h0.trans h1) (Ne.symm hden)
    ⟨num / den, div_nonneg h0 (le_of_lt hpos), (div_le_one hpos).2 h1⟩

/-- Lower-half polar foliation map `[0, 1/2] × [0, 1] × S¹ → B₁₄` (extended to `[0, 1]`). -/
def y14LowerPolar (τ : Set.Icc (0 : ℝ) 1) (r : Set.Icc (0 : ℝ) 1) (u : Circle) : B14Set :=
  let τ' : ℝ := min (1 / 2) τ.1
  let s : ℝ := (1 - r.1) * (2 * τ') + r.1
  have hτ'0 : 0 ≤ τ' := le_min (by norm_num) τ.2.1
  have hτ'1 : τ' ≤ 1 / 2 := min_le_left _ _
  let rDL := safeDivUnit ((1 - τ') * r.1) s (by nlinarith [r.2.1])
    (by dsimp [s]; nlinarith [r.2.1, r.2.2])
  let y := coneMid14 ⟨s, by dsimp [s]; nlinarith [r.2.1, r.2.2],
    by dsimp [s]; nlinarith [r.2.1, r.2.2]⟩ (diskDLPlus (rDL, u))
  ⟨y.1, b14DoublePrimeSet_subset_B14Set y.2⟩

/-- Upper-half polar foliation map `[1/2, 1] × [0, 1] × S¹ → B₁₄` (extended to `[0, 1]`). -/
def y14UpperPolar (τ : Set.Icc (0 : ℝ) 1) (r : Set.Icc (0 : ℝ) 1) (u : Circle) : B14Set :=
  let τ' : ℝ := max (1 / 2) τ.1
  let s : ℝ := (1 - r.1) * (2 - 2 * τ') + r.1
  have hτ'0 : 1 / 2 ≤ τ' := le_max_left _ _
  have hτ'1 : τ' ≤ 1 := max_le (by norm_num) τ.2.2
  let rDU := safeDivUnit (τ' * r.1) s (by nlinarith [r.2.1])
    (by dsimp [s]; nlinarith [r.2.1, r.2.2])
  let y := coneB14Prime ⟨s, by dsimp [s]; nlinarith [r.2.1, r.2.2],
    by dsimp [s]; nlinarith [r.2.1, r.2.2]⟩ (diskDUPlus (rDU, u))
  ⟨y.1, b14PrimeSet_subset_B14Set y.2⟩

lemma continuous_polarCone
    (g : Set.Icc (0 : ℝ) 1 × (Set.Icc (0 : ℝ) 1 × Circle) → B14Set) (hg : Continuous g)
    (apex : B14Set) (hapex : ∀ p, g (⟨0, le_rfl, zero_le_one⟩, p) = apex)
    (sF numF : (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) × Circle → ℝ)
    (hsF_cont : Continuous sF) (hnumF_cont : Continuous numF)
    (hsF_mem : ∀ q, sF q ∈ Set.Icc (0 : ℝ) 1)
    (hnum_bounds : ∀ q, 0 ≤ numF q ∧ numF q ≤ sF q) :
    Continuous (fun q : (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) × Circle ↦
      g (⟨sF q, hsF_mem q⟩,
        (safeDivUnit (numF q) (sF q) (hnum_bounds q).1 (hnum_bounds q).2, q.2))) := by
  let P := (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) × Circle
  rw [continuous_iff_continuousAt]; intro q₀
  by_cases hs0 : sF q₀ = 0
  · rw [continuousAt_def]; intro V hV
    obtain ⟨W, hWV, hWopen, hx₀W⟩ := mem_nhds_iff.1 hV
    have hval0 : g (⟨sF q₀, hsF_mem q₀⟩,
        (safeDivUnit (numF q₀) (sF q₀) (hnum_bounds q₀).1 (hnum_bounds q₀).2, q₀.2)) = apex := by
      have hsub : (⟨sF q₀, hsF_mem q₀⟩ : Set.Icc (0 : ℝ) 1) = ⟨0, le_rfl, zero_le_one⟩ :=
        Subtype.ext hs0
      rw [hsub, hapex]
    let K0 : Set (Set.Icc (0 : ℝ) 1) := {⟨0, le_rfl, zero_le_one⟩}
    have hsub : K0 ×ˢ (Set.univ : Set (Set.Icc (0 : ℝ) 1 × Circle)) ⊆ g ⁻¹' W := by
      rintro ⟨s, p⟩ ⟨hs, -⟩; rw [mem_singleton_iff] at hs; subst hs
      rw [mem_preimage, hapex]; exact hval0 ▸ hx₀W
    obtain ⟨U, _, hU, -, h0U, hV', hUV⟩ := generalized_tube_lemma
      (isCompact_singleton : IsCompact K0)
      (isCompact_univ : IsCompact (Set.univ : Set (Set.Icc (0 : ℝ) 1 × Circle)))
      (hWopen.preimage hg) hsub
    refine Filter.mem_of_superset ((hU.preimage (Continuous.subtype_mk hsF_cont hsF_mem)).mem_nhds
      (by
        have h0 : (⟨sF q₀, hsF_mem q₀⟩ : Set.Icc (0 : ℝ) 1) = ⟨0, le_rfl, zero_le_one⟩ :=
          Subtype.ext hs0
        rw [mem_preimage, h0]; exact h0U rfl))
      fun q hqU ↦ hWV (hUV (mk_mem_prod hqU (hV' (mem_univ _))))
  · have hne_nhds : ∀ᶠ q in nhds q₀, sF q ≠ 0 := (isOpen_ne.preimage hsF_cont).mem_nhds hs0
    let clamp : ℝ → Set.Icc (0 : ℝ) 1 := fun x ↦
      ⟨max 0 (min 1 x), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hclamp : Continuous clamp :=
      Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
    have hcont_at : ContinuousAt
        (fun q : P ↦ g (⟨sF q, hsF_mem q⟩, (clamp (numF q / sF q), q.2))) q₀ :=
      hg.continuousAt.comp (((Continuous.subtype_mk hsF_cont hsF_mem).continuousAt).prodMk
        ((hclamp.continuousAt.comp (hnumF_cont.continuousAt.div hsF_cont.continuousAt hs0)).prodMk
          continuous_snd.continuousAt))
    refine hcont_at.congr (hne_nhds.mono fun q hq ↦ ?_)
    dsimp only; congr 3; ext
    dsimp only [clamp, safeDivUnit]; rw [dite_eq_right hq]; dsimp only
    have hspos : 0 < sF q := lt_of_le_of_ne (hsF_mem q).1 (Ne.symm hq)
    rw [min_eq_right ((div_le_one hspos).2 (hnum_bounds q).2),
      max_eq_right (div_nonneg (hnum_bounds q).1 (le_of_lt hspos))]

lemma continuous_y14LowerPolar :
    Continuous (fun q : (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) × Circle ↦
      y14LowerPolar q.1.1 q.1.2 q.2) := by
  let P := (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) × Circle
  have hτ : Continuous (fun q : P ↦ q.1.1.1) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hr : Continuous (fun q : P ↦ q.1.2.1) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have hmin : Continuous (fun q : P ↦ min (1 / 2 : ℝ) q.1.1.1) := continuous_const.min hτ
  refine continuous_polarCone
    (fun p ↦ ⟨(coneMid14 p.1 (diskDLPlus p.2)).1,
      b14DoublePrimeSet_subset_B14Set (coneMid14 p.1 (diskDLPlus p.2)).2⟩)
    (Continuous.subtype_mk (continuous_subtype_val.comp
      (continuous_coneMid14.comp
        (continuous_fst.prodMk (diskDLPlus.continuous.comp continuous_snd)))) _)
    ⟨vertexMid14, b14DoublePrimeSet_subset_B14Set vertexMid14_mem_B14DoublePrimeSet⟩
    (fun p ↦ Subtype.ext (by dsimp only; exact congrArg Subtype.val (coneMid14_zero _)))
    (fun q ↦ (1 - q.1.2.1) * (2 * min (1 / 2) q.1.1.1) + q.1.2.1)
    (fun q ↦ (1 - min (1 / 2) q.1.1.1) * q.1.2.1)
    (((continuous_const.sub hr).mul (continuous_const.mul hmin)).add hr)
    ((continuous_const.sub hmin).mul hr)
    (fun q ↦ ⟨by have := le_min (by norm_num : (0 : ℝ) ≤ 1 / 2) q.1.1.2.1
                 nlinarith [q.1.2.2.1, q.1.2.2.2],
      by have := min_le_left (1 / 2 : ℝ) q.1.1.1; nlinarith [q.1.2.2.1, q.1.2.2.2]⟩)
    (fun q ↦ ⟨by have := min_le_left (1 / 2 : ℝ) q.1.1.1; nlinarith [q.1.2.2.1],
      by have := le_min (by norm_num : (0 : ℝ) ≤ 1 / 2) q.1.1.2.1
         have := min_le_left (1 / 2 : ℝ) q.1.1.1; nlinarith [q.1.2.2.1, q.1.2.2.2]⟩)

lemma continuous_y14UpperPolar :
    Continuous (fun q : (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) × Circle ↦
      y14UpperPolar q.1.1 q.1.2 q.2) := by
  let P := (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) × Circle
  have hτ : Continuous (fun q : P ↦ q.1.1.1) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hr : Continuous (fun q : P ↦ q.1.2.1) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have hmax : Continuous (fun q : P ↦ max (1 / 2 : ℝ) q.1.1.1) := continuous_const.max hτ
  refine continuous_polarCone
    (fun p ↦ ⟨(coneB14Prime p.1 (diskDUPlus p.2)).1,
      b14PrimeSet_subset_B14Set (coneB14Prime p.1 (diskDUPlus p.2)).2⟩)
    (Continuous.subtype_mk (continuous_subtype_val.comp
      (continuous_coneB14Prime.comp
        (continuous_fst.prodMk (diskDUPlus.continuous.comp continuous_snd)))) _)
    ⟨bary2389, b14PrimeSet_subset_B14Set bary2389_mem_B14PrimeSet⟩
    (fun p ↦ Subtype.ext (by dsimp only; exact congrArg Subtype.val (coneB14Prime_zero _)))
    (fun q ↦ (1 - q.1.2.1) * (2 - 2 * max (1 / 2) q.1.1.1) + q.1.2.1)
    (fun q ↦ (max (1 / 2) q.1.1.1) * q.1.2.1)
    (((continuous_const.sub hr).mul
      (continuous_const.sub (continuous_const.mul hmax))).add hr)
    (hmax.mul hr)
    (fun q ↦ ⟨by have := max_le (by norm_num : (1 / 2 : ℝ) ≤ 1) q.1.1.2.2
                 nlinarith [q.1.2.2.1, q.1.2.2.2],
      by have := le_max_left (1 / 2 : ℝ) q.1.1.1; nlinarith [q.1.2.2.1, q.1.2.2.2]⟩)
    (fun q ↦ ⟨by have := le_max_left (1 / 2 : ℝ) q.1.1.1; nlinarith [q.1.2.2.1],
      by have := le_max_left (1 / 2 : ℝ) q.1.1.1
         have := max_le (by norm_num : (1 / 2 : ℝ) ≤ 1) q.1.1.2.2
         nlinarith [q.1.2.2.1, q.1.2.2.2]⟩)

lemma y14LowerPolar_eq_y14UpperPolar_of_half {τ r : Set.Icc (0 : ℝ) 1}
    (hτ : τ.1 = 1 / 2) (u : Circle) : y14LowerPolar τ r u = y14UpperPolar τ r u := by
  apply Subtype.ext
  have hs1 : (1 - r.1) * (2 * min (1 / 2) τ.1) + r.1 = 1 := by rw [hτ, min_self]; ring
  have hs2 : (1 - r.1) * (2 - 2 * max (1 / 2) τ.1) + r.1 = 1 := by rw [hτ, max_self]; ring
  have hl : (y14LowerPolar τ r u).1 = greyConvex r u := by
    dsimp only [y14LowerPolar]
    have hsub : (⟨(1 - r.1) * (2 * min (1 / 2) τ.1) + r.1,
        by have := le_min (by norm_num : (0 : ℝ) ≤ 1 / 2) τ.2.1; nlinarith [r.2.1, r.2.2],
        by have := min_le_left (1 / 2 : ℝ) τ.1; nlinarith [r.2.1, r.2.2]⟩ : Set.Icc (0 : ℝ) 1) =
        ⟨1, zero_le_one, le_rfl⟩ := by ext; exact hs1
    rw [hsub]
    have hc1 : (coneMid14 ⟨1, zero_le_one, le_rfl⟩ (diskDLPlus (⟨r.1 / 2, by linarith [r.2.1],
        by linarith [r.2.2]⟩, u))).1 =
        (diskDLPlus (⟨r.1 / 2, by linarith [r.2.1], by linarith [r.2.2]⟩, u)).1 := by
      ext v; rw [coneMid14_val]; simp
    have harg : safeDivUnit ((1 - min (1 / 2) τ.1) * r.1)
        ((1 - r.1) * (2 * min (1 / 2) τ.1) + r.1)
        (mul_nonneg (sub_nonneg.2 (le_trans (min_le_left _ _) (by norm_num))) r.2.1)
        (by rw [hτ, min_self]; nlinarith [r.2.1, r.2.2]) =
        ⟨r.1 / 2, by linarith [r.2.1], by linarith [r.2.2]⟩ := by
      ext; dsimp only [safeDivUnit]
      split_ifs with hden
      · exfalso; linarith
      · dsimp only; rw [hs1, hτ, min_self]; ring
    rw [harg, hc1, diskDLPlus_apply, diskHalfPlus_apply,
      ite_eq_left (by dsimp only; linarith [r.2.1, r.2.2] :
        ((⟨r.1 / 2, by linarith [r.2.1], by linarith [r.2.2]⟩, u) :
          Set.Icc (0 : ℝ) 1 × Circle).1.1 ≤ 1 / 2)]
    refine congrArg (fun x ↦ greyConvex x u) (Subtype.ext ?_)
    dsimp only [diskHalfT1]
    rw [min_eq_right (by linarith [r.2.1, r.2.2]), max_eq_right (by linarith [r.2.1])]; ring
  have hu : (y14UpperPolar τ r u).1 = greyConvex r u := by
    dsimp only [y14UpperPolar]
    have hsub : (⟨(1 - r.1) * (2 - 2 * max (1 / 2) τ.1) + r.1,
        by have := max_le (by norm_num : (1 / 2 : ℝ) ≤ 1) τ.2.2; nlinarith [r.2.1, r.2.2],
        by have := le_max_left (1 / 2 : ℝ) τ.1; nlinarith [r.2.1, r.2.2]⟩ : Set.Icc (0 : ℝ) 1) =
        ⟨1, zero_le_one, le_rfl⟩ := by ext; exact hs2
    rw [hsub]
    have hc1 := congrArg Subtype.val (coneB14Prime_one (diskDUPlus (⟨r.1 / 2, by linarith [r.2.1],
      by linarith [r.2.2]⟩, u)))
    have harg : safeDivUnit (max (1 / 2) τ.1 * r.1)
        ((1 - r.1) * (2 - 2 * max (1 / 2) τ.1) + r.1)
        (mul_nonneg (le_trans (by norm_num) (le_max_left _ _)) r.2.1)
        (by rw [hτ, max_self]; nlinarith [r.2.1, r.2.2]) =
        ⟨r.1 / 2, by linarith [r.2.1], by linarith [r.2.2]⟩ := by
      ext; dsimp only [safeDivUnit]
      split_ifs with hden
      · exfalso; linarith
      · dsimp only; rw [hs2, hτ, max_self]; ring
    rw [harg, hc1, diskDUPlus_apply, diskHalfPlus_apply,
      ite_eq_left (by dsimp only; linarith [r.2.1, r.2.2] :
        ((⟨r.1 / 2, by linarith [r.2.1], by linarith [r.2.2]⟩, u) :
          Set.Icc (0 : ℝ) 1 × Circle).1.1 ≤ 1 / 2)]
    refine congrArg (fun x ↦ greyConvex x u) (Subtype.ext ?_)
    dsimp only [diskHalfT1]
    rw [min_eq_right (by linarith [r.2.1, r.2.2]), max_eq_right (by linarith [r.2.1])]; ring
  rw [hl, hu]

lemma y14LowerPolar_zero {τ : Set.Icc (0 : ℝ) 1} (hτ : τ.1 ≤ 1 / 2) (u : Circle) :
    (y14LowerPolar τ ⟨0, le_rfl, zero_le_one⟩ u).1 = y14Core τ := by
  dsimp only [y14LowerPolar, y14Core]; rw [dite_eq_left hτ]
  have hm : min (1 / 2) τ.1 = τ.1 := min_eq_right hτ
  have hs : (1 - (0 : ℝ)) * (2 * min (1 / 2) τ.1) + 0 = 2 * τ.1 := by rw [hm]; ring
  have hsub : (⟨(1 - (0 : ℝ)) * (2 * min (1 / 2) τ.1) + 0,
      by have := le_min (by norm_num : (0 : ℝ) ≤ 1 / 2) τ.2.1; linarith,
      by have := min_le_left (1 / 2 : ℝ) τ.1; linarith⟩ : Set.Icc (0 : ℝ) 1) =
      ⟨2 * τ.1, by linarith [τ.2.1], by linarith⟩ := by ext; exact hs
  rw [hsub]
  by_cases hτ0 : τ.1 = 0
  · have hz : (⟨2 * τ.1, by linarith [τ.2.1], by linarith⟩ : Set.Icc (0 : ℝ) 1) =
        ⟨0, le_rfl, zero_le_one⟩ := by ext; dsimp only; linarith
    rw [hz, coneMid14_zero, coneMid14_zero]
  · have hsne : (1 - (0 : ℝ)) * (2 * min (1 / 2) τ.1) + 0 ≠ 0 := by
      rw [hs]; exact mul_ne_zero two_ne_zero hτ0
    have hr0 : safeDivUnit ((1 - min (1 / 2) τ.1) * 0)
        ((1 - (0 : ℝ)) * (2 * min (1 / 2) τ.1) + 0) (by simp)
        (by rw [hs]; linarith [τ.2.1]) =
        ⟨0, le_rfl, zero_le_one⟩ := by ext; dsimp only [safeDivUnit]; rw [dite_eq_right hsne]; simp
    have hdisk : diskDLPlus (⟨0, le_rfl, zero_le_one⟩, u) =
        ⟨bary259, bary259_mem_B14DoublePrimeSet⟩ := by
      apply Subtype.ext; rw [diskDLPlus_apply, diskHalfPlus_apply]
      split_ifs with h0
      · apply Subtype.ext; ext v; rw [greyConvex_apply]
        dsimp only [diskHalfT1]; simp
      · exfalso; norm_num at h0
    rw [hr0, hdisk]

lemma y14UpperPolar_zero {τ : Set.Icc (0 : ℝ) 1} (hτ : ¬(τ.1 ≤ 1 / 2)) (u : Circle) :
    (y14UpperPolar τ ⟨0, le_rfl, zero_le_one⟩ u).1 = y14Core τ := by
  dsimp only [y14UpperPolar, y14Core]; rw [dite_eq_right hτ]
  have hm : max (1 / 2) τ.1 = τ.1 := max_eq_right (by push Not at hτ; linarith)
  have hs : (1 - (0 : ℝ)) * (2 - 2 * max (1 / 2) τ.1) + 0 = 2 - 2 * τ.1 := by rw [hm]; ring
  have hsub : (⟨(1 - (0 : ℝ)) * (2 - 2 * max (1 / 2) τ.1) + 0,
      by have := max_le (by norm_num : (1 / 2 : ℝ) ≤ 1) τ.2.2; linarith,
      by have := le_max_left (1 / 2 : ℝ) τ.1; linarith⟩ : Set.Icc (0 : ℝ) 1) =
      ⟨2 - 2 * τ.1, by linarith [τ.2.2], by push Not at hτ; linarith⟩ := by ext; exact hs
  rw [hsub]
  by_cases hτ1 : τ.1 = 1
  · have hz : (⟨2 - 2 * τ.1, by linarith [τ.2.2], by push Not at hτ; linarith⟩ :
        Set.Icc (0 : ℝ) 1) = ⟨0, le_rfl, zero_le_one⟩ := by ext; dsimp only; linarith
    rw [hz, coneB14Prime_zero, coneB14Prime_zero]
  · have hsne : (1 - (0 : ℝ)) * (2 - 2 * max (1 / 2) τ.1) + 0 ≠ 0 := by
      rw [hs]; intro h; apply hτ1; linarith
    have hr0 : safeDivUnit (max (1 / 2) τ.1 * 0)
        ((1 - (0 : ℝ)) * (2 - 2 * max (1 / 2) τ.1) + 0) (by simp)
        (by rw [hs]; linarith [τ.2.2]) =
        ⟨0, le_rfl, zero_le_one⟩ := by ext; dsimp only [safeDivUnit]; rw [dite_eq_right hsne]; simp
    have hdisk : diskDUPlus (⟨0, le_rfl, zero_le_one⟩, u) =
        ⟨bary259, bary259_mem_B14PrimeSet⟩ := by
      apply Subtype.ext; rw [diskDUPlus_apply, diskHalfPlus_apply]
      split_ifs with h0
      · apply Subtype.ext; ext v; rw [greyConvex_apply]
        dsimp only [diskHalfT1]; simp
      · exfalso; norm_num at h0
    rw [hr0, hdisk]

/-- Explicit 3-ball foliation map `[0, 1] × D² → B₁₄` sweeping from `D₁₄''` through `{2,5,9}` to
`D₁₄'`. -/
def y14FoliationMap : C(Set.Icc (0 : ℝ) 1 × Metric.closedBall (0 : ℂ) 1, B14Set) :=
  paramRadialConeMap
    (fun τ r u ↦ if τ.1 ≤ 1 / 2 then y14LowerPolar τ r u else y14UpperPolar τ r u)
    (fun τ ↦ ⟨y14Core τ, by
      dsimp only [y14Core]; split_ifs
      · exact b14DoublePrimeSet_subset_B14Set (coneMid14 _ _).2
      · exact b14PrimeSet_subset_B14Set (coneB14Prime _ _).2⟩)
    (by
      let P := (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) × Circle
      have hτ : Continuous (fun q : P ↦ q.1.1.1) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
      have huniv : (Set.univ : Set P) = {q | q.1.1.1 ≤ 1 / 2} ∪ {q | 1 / 2 ≤ q.1.1.1} := by
        ext q; simp [le_total]
      rw [← continuousOn_univ, huniv]
      refine (continuous_y14LowerPolar.continuousOn.congr fun q hq ↦ ?_).union_of_isClosed
        (continuous_y14UpperPolar.continuousOn.congr fun q hq ↦ ?_)
        (isClosed_le hτ continuous_const) (isClosed_le continuous_const hτ)
      · change q.1.1.1 ≤ 1 / 2 at hq; rw [ite_eq_left hq]
      · change 1 / 2 ≤ q.1.1.1 at hq
        by_cases hlt : q.1.1.1 = 1 / 2
        · rw [ite_eq_left (le_of_eq hlt)]; exact y14LowerPolar_eq_y14UpperPolar_of_half hlt q.2
        · rw [ite_eq_right (fun h ↦ hlt (le_antisymm h hq))])
    (fun τ u ↦ Subtype.ext <| by
      by_cases hτ : τ.1 ≤ 1 / 2
      · rw [ite_eq_left hτ]; exact y14LowerPolar_zero hτ u
      · rw [ite_eq_right hτ]; exact y14UpperPolar_zero hτ u)

/-- The half-ball $Y_{14} \subseteq B_{14}$ (`CP2paper.tex` line 639). -/
def Y14 : Set (AbstractSimplicialComplex.Realization cp2NineSubdiv) :=
  Set.range (Subtype.val ∘ y14FoliationMap)

theorem Y14_subset_B14Set : Y14 ⊆ B14Set := by
  rintro _ ⟨q, rfl⟩; exact (y14FoliationMap q).2

theorem bary259_mem_Y14 : bary259 ∈ Y14 := by
  refine ⟨(halfUnitIcc, 0), ?_⟩
  change (y14FoliationMap (halfUnitIcc, 0)).1 = bary259
  dsimp only [y14FoliationMap]; rw [paramRadialConeMap_apply]
  have hu0 : unitCircleOfComplex (0 : Metric.closedBall (0 : ℂ) 1).1 = 1 :=
    unitCircleOfComplex_zero
  have hr0 : (⟨‖(0 : Metric.closedBall (0 : ℂ) 1).1‖, norm_nonneg _,
      mem_closedBall_zero_iff.1 (0 : Metric.closedBall (0 : ℂ) 1).2⟩ : Set.Icc (0 : ℝ) 1) =
      ⟨0, le_rfl, zero_le_one⟩ := by ext; simp
  rw [hu0, hr0, ite_eq_left (by simp [halfUnitIcc] : halfUnitIcc.1 ≤ 1 / 2),
    y14LowerPolar_zero (by simp [halfUnitIcc])]
  exact y14Core_half

theorem sHalfReal_def (r : ℝ) :
    sHalfReal r =
      if r ≤ 2 / 7 then (2 + 2 * r) / 3 else if r ≤ 3 / 7 then 2 - 4 * r else (2 / 3) * r := rfl
theorem bigonLoopY14_def (τ : Set.Icc (0 : ℝ) 1) (u : Circle) :
    bigonLoopY14 τ u = hexLineLoop (bigonS τ u • basePrimeHex) u := rfl
theorem halfUnitIcc_val : halfUnitIcc.1 = 1 / 2 := rfl
theorem diskHalfT1_val (p : Set.Icc (0 : ℝ) 1 × Circle) :
    (diskHalfT1 p).1 = 2 * max 0 (min (1 / 2) p.1.1) := rfl
theorem diskHalfT2_val (flip : Bool) (p : Set.Icc (0 : ℝ) 1 × Circle) :
    (diskHalfT2 flip p).1 = if flip then 1 - max (1 / 2) p.1.1 else max (1 / 2) p.1.1 := rfl
theorem safeDivUnit_val (num den : ℝ) (h0 : 0 ≤ num) (h1 : num ≤ den) :
    (safeDivUnit num den h0 h1).1 = if den = 0 then 0 else num / den := by
  dsimp only [safeDivUnit]; split_ifs <;> rfl
theorem y14FoliationMap_apply (q : Set.Icc (0 : ℝ) 1 × Metric.closedBall (0 : ℂ) 1) :
    y14FoliationMap q =
      let r : Set.Icc (0 : ℝ) 1 := ⟨‖q.2.1‖, norm_nonneg q.2.1, mem_closedBall_zero_iff.1 q.2.2⟩
      let u : Circle := unitCircleOfComplex q.2.1
      if q.1.1 ≤ 1 / 2 then y14LowerPolar q.1 r u else y14UpperPolar q.1 r u := rfl
theorem y14LowerPolar_val (τ r : Set.Icc (0 : ℝ) 1) (u : Circle) :
    (y14LowerPolar τ r u).1 =
      let τ' : ℝ := min (1 / 2) τ.1
      let s : ℝ := (1 - r.1) * (2 * τ') + r.1
      have hτ'0 : 0 ≤ τ' := le_min (by norm_num) τ.2.1
      have hτ'1 : τ' ≤ 1 / 2 := min_le_left _ _
      let rDL := safeDivUnit ((1 - τ') * r.1) s (by nlinarith [r.2.1])
        (by dsimp [s]; nlinarith [r.2.1, r.2.2])
      (coneMid14 ⟨s, by dsimp [s]; nlinarith [r.2.1, r.2.2],
        by dsimp [s]; nlinarith [r.2.1, r.2.2]⟩ (diskDLPlus (rDL, u))).1 := rfl
theorem y14UpperPolar_val (τ r : Set.Icc (0 : ℝ) 1) (u : Circle) :
    (y14UpperPolar τ r u).1 =
      let τ' : ℝ := max (1 / 2) τ.1
      let s : ℝ := (1 - r.1) * (2 - 2 * τ') + r.1
      have hτ'0 : 1 / 2 ≤ τ' := le_max_left _ _
      have hτ'1 : τ' ≤ 1 := max_le (by norm_num) τ.2.2
      let rDU := safeDivUnit (τ' * r.1) s (by nlinarith [r.2.1])
        (by dsimp [s]; nlinarith [r.2.1, r.2.2])
      (coneB14Prime ⟨s, by dsimp [s]; nlinarith [r.2.1, r.2.2],
        by dsimp [s]; nlinarith [r.2.1, r.2.2]⟩ (diskDUPlus (rDU, u))).1 := rfl

end

end Papers.arxiv_2205_00595.ExplicitFoliation
