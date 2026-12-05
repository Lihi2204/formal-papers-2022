module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel J. Cole, Stuart J. Hall, Rachael
   Pirie, "Riemannian Geometry and Molecular Surfaces I: Spectrum of the Laplacian",
   arXiv:2201.04230 (v1), https://arxiv.org/abs/2201.04230. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_04230.PiecewiseChartAndTree

/-!
# Piecewise Stereographic Projection and Induced Metric (Theorem 2.1)

Section 2.3 (inductive multi-level extension and Theorem 2.1, `eqn:metric_form_gen`) of Daniel J.
Cole, Stuart J. Hall, and Rachael Pirie, *Riemannian Geometry and Molecular Surfaces I: Spectrum of
the Laplacian* (`arXiv:2201.04230v1`), using standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`): seam agreement and global continuity of `piecewiseStereoProj`, domain disjointness
and sphere membership, Theorem 2.1 (`theorem_2_1_piecewise_metric`), and a concrete depth-2
three-atom non-vacuity witness (`threeAtomTree_valid`, `threeAtomTree_nonvacuous`).
-/

public section
namespace Papers.arxiv_2201_04230
open Filter Function Matrix WithLp WeierstrassMinimalSurface ParametricSurface
open scoped ComplexConjugate Matrix RealInnerProductSpace Topology
noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
private lemma ofEucl2_eq_equiv (p : ℝ²) : ofEucl2 p = complexEquivEuclidean2.symm p :=
  Complex.ext (by rw [ofEucl2_re, complexEquivEuclidean2_symm_re])
    (by rw [ofEucl2_im, complexEquivEuclidean2_symm_im])
private lemma continuous_ofEucl2 : Continuous ofEucl2 := by
  rw [show ofEucl2 = complexEquivEuclidean2.symm from funext ofEucl2_eq_equiv]
  exact complexEquivEuclidean2.symm.continuous
private lemma continuous_stereoProj (r : ℝ) : Continuous (stereoProj r) := by
  rw [show stereoProj r = fun z ↦ r • weierstrassNormal z from funext (stereoProj_def r)]
  exact contDiff_weierstrassNormal.continuous.const_smul r

/-! ### 4. Seam agreement, continuity, disjointness, and Theorem 2.1 (`eqn:metric_form_gen`) -/
section Theorem21

private lemma norm_childAxis {pf : NodeFrame} {ch : SphereTree}
    (hd : 0 < dist pf.center ch.center) : ‖childAxis pf ch‖ = 1 := by
  rw [childAxis_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le),
    pf.rot.symm.norm_map, norm_sub_rev, ← dist_eq_norm, inv_mul_cancel₀ hd.ne']

private lemma childFrame_chart_denom_ne {pf : NodeFrame} {ch : SphereTree}
    (hr_p : 0 < pf.radius) (hr_c : 0 < ch.radius)
    (hc₁ : |ch.radius - pf.radius| < dist pf.center ch.center)
    (hc₂ : dist pf.center ch.center < ch.radius + pf.radius)
    (hδ : 0 < childDiscDelta pf ch) {z : ℂ}
    (hz : z ∈ Metric.closedBall (childDiscCenter pf ch) (childDiscRadius pf ch)) :
    (childFrame pf ch).chart.u * z + (childFrame pf ch).chart.v ≠ 0 := by
  have hR₂ := inv_pos.mpr (twoAtomRadius₂_pos hr_c hr_p hc₁ hc₂)
  have hτ := inv_pos.mpr (twoAtomScale_pos hr_c hr_p hc₁ hc₂)
  have hne := LinearFrac.denom_ne_zero_of_mem_closedBall hR₂ hδ hz
  rw [childFrame_def, LinearFrac.scaleOrId_eq hτ]
  simpa [LinearFrac.comp_denom_eq] using hne

/-- Exact seam agreement between a parent sphere parametrization and a child sphere
parametrization along the boundary circle `Metric.sphere a_ch R_ch`. -/
theorem childFrame_seam_eq {pf : NodeFrame} {ch : SphereTree}
    (hr_p : 0 < pf.radius) (hr_c : 0 < ch.radius)
    (hc₁ : |ch.radius - pf.radius| < dist pf.center ch.center)
    (hc₂ : dist pf.center ch.center < ch.radius + pf.radius)
    (hax2 : (childAxis pf ch) 2 ≠ -1) (hδ : 0 < childDiscDelta pf ch) {z : ℂ}
    (hz : z ∈ Metric.sphere (childDiscCenter pf ch) (childDiscRadius pf ch))
    (hpole_p : pf.chart.u * z + pf.chart.v ≠ 0) :
    (childFrame pf ch).rot (stereoProj ch.radius ((childFrame pf ch).chart.eval z)) + ch.center =
      pf.rot (stereoProj pf.radius (pf.chart.eval z)) + pf.center := by
  set d := dist pf.center ch.center
  have hd : 0 < d := lt_of_le_of_lt (abs_nonneg _) hc₁
  have hu : ‖childAxis pf ch‖ = 1 := norm_childAxis hd
  set u := childAxis pf ch
  set R₂ := twoAtomRadius₂ ch.radius pf.radius d; set τ := twoAtomScale ch.radius pf.radius d
  have hR₂_pos : 0 < R₂ := twoAtomRadius₂_pos hr_c hr_p hc₁ hc₂
  have hτ_pos : 0 < τ := twoAtomScale_pos hr_c hr_p hc₁ hc₂
  set mDisc := (LinearFrac.ofRotMobiusInv u hu hax2).comp pf.chart
  have hmInv : childInvDiscChart pf ch = LinearFrac.inv.comp mDisc := by
    rw [childInvDiscChart_def, LinearFrac.ofRotMobiusInvOrId_eq hu hax2]
  have hinv_den : (childInvDiscChart pf ch).u * z + (childInvDiscChart pf ch).v ≠ 0 :=
    LinearFrac.denom_ne_zero_of_mem_closedBall (inv_pos.mpr hR₂_pos) hδ
      (Metric.sphere_subset_closedBall hz)
  have hnorm_inv : ‖(childInvDiscChart pf ch).eval z‖ = R₂⁻¹ := by
    simpa [Metric.mem_sphere, dist_zero_right] using
      (mem_sphere_linearFrac_iff (inv_pos.mpr hR₂_pos) hδ hinv_den).mpr hz
  have heval_inv_ne : (childInvDiscChart pf ch).eval z ≠ 0 :=
    norm_ne_zero_iff.mp (hnorm_inv.symm ▸ (inv_pos.mpr hR₂_pos).ne')
  have hdisc_den : mDisc.u * z + mDisc.v ≠ 0 := fun h0 ↦ heval_inv_ne (by
    rw [hmInv, LinearFrac.eval_apply, LinearFrac.comp_num_eq]; simp [h0])
  have hrot_den : star (rotBeta u) * pf.chart.eval z + (rotAlpha u : ℂ) ≠ 0 := fun h0 ↦ by
    apply hdisc_den
    rw [LinearFrac.comp_denom_eq, LinearFrac.ofRotMobiusInv_u, LinearFrac.ofRotMobiusInv_v]
    have h := congrArg ((pf.chart.u * z + pf.chart.v) * ·) h0
    simp only [mul_zero, mul_add, LinearFrac.eval_apply] at h
    rw [mul_left_comm, mul_div_cancel₀ _ hpole_p] at h; linear_combination h
  have hinv_eq : (childInvDiscChart pf ch).eval z = (rotMobiusInv u (pf.chart.eval z))⁻¹ := by
    rw [hmInv, LinearFrac.eval_comp _ _ hdisc_den, LinearFrac.eval_inv,
      LinearFrac.eval_comp _ _ hpole_p, LinearFrac.eval_ofRotMobiusInv]
  set w := rotMobiusInv u (pf.chart.eval z)
  have hw_ne : w ≠ 0 := fun hw0 ↦ heval_inv_ne (by rw [hinv_eq, hw0, _root_.inv_zero])
  have hnorm_w : ‖w‖ = R₂ := by rw [hinv_eq, norm_inv] at hnorm_inv; exact inv_injective hnorm_inv
  have hchart_ch : (childFrame pf ch).chart.eval z = ((τ : ℂ) * w)⁻¹ := by
    rw [childFrame_def, LinearFrac.scaleOrId_eq (inv_pos.mpr hτ_pos),
      LinearFrac.eval_comp _ _ hinv_den, LinearFrac.eval_scale, hinv_eq,
      Complex.ofReal_inv, mul_inv]
  have hrot_ch : (childFrame pf ch).rot =
      (axisFlipIsometry.trans (rotIsometry u hu hax2)).trans pf.rot := by
    rw [childFrame_def, rotIsometryOrId_eq hu hax2]
  have htrans : pf.rot (rotIsometry u hu hax2 (toLp 2 ![0, 0, d])) + pf.center = ch.center := by
    have he3 : (toLp 2 ![0, 0, d] : ℝ³) = d • e3 := by ext i; fin_cases i <;> simp [e3_apply]
    rw [he3, map_smul, rotIsometry_e3, show d • u = pf.rot.symm (ch.center - pf.center) by
      rw [show u = d⁻¹ • pf.rot.symm (ch.center - pf.center) from rfl, smul_smul,
        mul_inv_cancel₀ hd.ne', one_smul], pf.rot.apply_symm_apply, sub_add_cancel]
  rw [hchart_ch, hrot_ch, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    axisFlipIsometry_stereoProj_inv ch.radius (mul_ne_zero (Complex.ofReal_ne_zero.mpr hτ_pos.ne')
      hw_ne), ← htrans, ← add_assoc, ← map_add pf.rot, ← map_add (rotIsometry u hu hax2),
    Phi2A_seam_eq hr_c hr_p hc₁ hc₂ hnorm_w]
  obtain ⟨hwpole, hrm⟩ := rotMobius_rotMobiusInv hu hax2 hrot_den
  rw [rotIsometry_apply, rotMatrix_mulVec_stereoProj hu hax2 pf.radius hwpole, hrm]

private lemma evalSphereChildren_of_not_mem (pf : NodeFrame) (chs : List SphereTree) (z : ℂ)
    (hz : ∀ ch ∈ chs, z ∉ Metric.ball (childDiscCenter pf ch) (childDiscRadius pf ch)) :
    evalSphereChildren pf chs z = pf.rot (stereoProj pf.radius (pf.chart.eval z)) + pf.center := by
  induction chs with
  | nil => rfl
  | cons ch rest ih =>
    have hnot : ¬dist z (childDiscCenter pf ch) < childDiscRadius pf ch := by
      rw [← Metric.mem_ball]; exact hz ch List.mem_cons_self
    rw [evalSphereChildren_cons, ite_eq_right hnot]
    exact ih fun c hc ↦ hz c (List.mem_cons_of_mem ch hc)

private lemma evalSphereChildren_of_mem (pf : NodeFrame) (chs : List SphereTree)
    (hpw : chs.Pairwise fun c₁ c₂ ↦
      Disjoint (Metric.closedBall (childDiscCenter pf c₁) (childDiscRadius pf c₁))
        (Metric.closedBall (childDiscCenter pf c₂) (childDiscRadius pf c₂)))
    {ch : SphereTree} (hch : ch ∈ chs) {z : ℂ}
    (hz : z ∈ Metric.ball (childDiscCenter pf ch) (childDiscRadius pf ch)) :
    evalSphereChildren pf chs z = evalSphereTree (childFrame pf ch) ch z := by
  induction chs with
  | nil => cases hch
  | cons hd rest ih =>
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp hch with rfl | hmem
    · rw [evalSphereChildren_cons, ite_eq_left (Metric.mem_ball.mp hz)]
    · have hnot : ¬dist z (childDiscCenter pf hd) < childDiscRadius pf hd := fun hhd ↦
        Set.disjoint_left.mp (hpw.1 ch hmem)
          (Metric.ball_subset_closedBall (Metric.mem_ball.mpr hhd))
          (Metric.ball_subset_closedBall hz)
      rw [evalSphereChildren_cons, ite_eq_right hnot]
      exact ih hpw.2 hmem

private lemma patch_subset_child_ball :
    ∀ {pf : NodeFrame} {dom : Set ℂ} {t : SphereTree},
      SphereTree.ValidAt pf dom t → ∀ {k : PatchData}, k ∈ patchesFrom pf t →
      ∃ ch ∈ t.children,
        k.exposedDom ⊆ Metric.ball (childDiscCenter pf ch) (childDiscRadius pf ch)
  | pf, dom, .node c r chs, hv, k, hk => by
    rw [SphereTree.ValidAt_node] at hv
    have hchs := hv.2.2.2.1
    have hrec : ∀ ch ∈ chs, ∀ {k' : PatchData}, k' ∈ patchesFrom (childFrame pf ch) ch →
        ∃ gc ∈ ch.children,
          k'.exposedDom ⊆ Metric.ball (childDiscCenter (childFrame pf ch) gc)
            (childDiscRadius (childFrame pf ch) gc) :=
      fun ch hch _ hk' ↦ patch_subset_child_ball (hchs ch hch).2.2.2.2.2 hk'
    have aux : ∀ l : List SphereTree,
        (∀ ch ∈ l,
          |ch.radius - r| < dist c ch.center ∧ dist c ch.center < ch.radius + r ∧
          (childAxis pf ch) 2 ≠ -1 ∧ 0 < childDiscDelta pf ch ∧
          Metric.closedBall (childDiscCenter pf ch) (childDiscRadius pf ch) ⊆ dom ∧
          SphereTree.ValidAt (childFrame pf ch)
            (Metric.ball (childDiscCenter pf ch) (childDiscRadius pf ch)) ch) →
        (∀ ch ∈ l, ∀ {k' : PatchData}, k' ∈ patchesFrom (childFrame pf ch) ch →
          ∃ gc ∈ ch.children,
            k'.exposedDom ⊆ Metric.ball (childDiscCenter (childFrame pf ch) gc)
              (childDiscRadius (childFrame pf ch) gc)) →
        k ∈ patchesFromChildren pf l →
        ∃ ch ∈ l, k.exposedDom ⊆ Metric.ball (childDiscCenter pf ch) (childDiscRadius pf ch) := by
      intro l
      induction l with
      | nil => intro _ _ hk'; cases hk'
      | cons ch rest ih =>
        intro hchs' hrec' hk'
        rw [patchesFromChildren_cons] at hk'
        simp only [List.mem_cons, List.mem_append] at hk'
        rcases hk' with rfl | hdesc | hrest
        · exact ⟨ch, List.mem_cons_self, Set.sdiff_subset⟩
        · obtain ⟨_, _, _, _, _, hvch⟩ := hchs' ch List.mem_cons_self
          obtain ⟨gc, hgc, hsub⟩ := hrec' ch List.mem_cons_self hdesc
          cases ch with
          | node cc cr gcs =>
            rw [SphereTree.ValidAt_node] at hvch
            have hnest := (hvch.2.2.2.1 gc hgc).2.2.2.2.1
            exact ⟨.node cc cr gcs, List.mem_cons_self,
              hsub.trans (Metric.ball_subset_closedBall.trans hnest)⟩
        · obtain ⟨x, hx, hsub⟩ := ih (fun a ha ↦ hchs' a (List.mem_cons_of_mem ch ha))
            (fun a ha ↦ hrec' a (List.mem_cons_of_mem ch ha)) hrest
          exact ⟨x, List.mem_cons_of_mem ch hx, hsub⟩
    exact aux chs hchs hrec hk

private lemma closedBall_subset_of_valid {pf : NodeFrame} {dom : Set ℂ} {t : SphereTree}
    (hv : SphereTree.ValidAt pf dom t) {k : PatchData} (hk : k ∈ patchesFrom pf t) :
    k.exposedDom ⊆ ⋃ ch ∈ t.children,
      Metric.closedBall (childDiscCenter pf ch) (childDiscRadius pf ch) := by
  obtain ⟨ch, hch, hsub⟩ := patch_subset_child_ball hv hk
  exact fun z hz ↦ Set.mem_iUnion₂.mpr ⟨ch, hch, Metric.ball_subset_closedBall (hsub hz)⟩

private lemma patchesFrom_valid_properties {pf : NodeFrame} {dom : Set ℂ} {t : SphereTree}
    (hv : SphereTree.ValidAt pf dom t) :
    (∀ k ∈ patchesFrom pf t,
      0 < k.radius ∧ 0 < k.discRadius ∧ 0 < k.shiftB ∧ 0 < k.scaleC ∧ IsOpen k.exposedDom ∧
      ∃ (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (m : LinearFrac),
        k.metricA = roundPullbackCenter m ∧ k.shiftB = roundPullbackShift m ∧
        k.scaleC = roundPullbackScale k.radius m ∧
        ∀ z ∈ k.exposedDom, m.u * z + m.v ≠ 0 ∧
          evalSphereTree pf t =ᶠ[𝓝 z] fun w ↦ Q (stereoProj k.radius (m.eval w)) + k.center) ∧
    (patchesFrom pf t).Pairwise fun k₁ k₂ ↦ Disjoint k₁.exposedDom k₂.exposedDom := by
  cases t with
  | node c r chs =>
    rw [SphereTree.ValidAt_node] at hv
    obtain ⟨hr, hpc, hpr, hchs, hpw⟩ := hv
    have hrec := fun ch hch ↦ patchesFrom_valid_properties (hchs ch hch).2.2.2.2.2
    have hmem_ball_eq : ∀ ch ∈ chs, ∀ z ∈ Metric.ball (childDiscCenter pf ch)
        (childDiscRadius pf ch),
        evalSphereTree pf (.node c r chs) =ᶠ[𝓝 z] evalSphereTree (childFrame pf ch) ch :=
      fun ch hch z hz ↦ by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
        exact evalSphereChildren_of_mem pf chs hpw hch hw
    have hsub_ch : ∀ ch ∈ chs, ∀ k ∈ patchesFrom (childFrame pf ch) ch,
        k.exposedDom ⊆ Metric.ball (childDiscCenter pf ch) (childDiscRadius pf ch) :=
      fun ch hch k hk z hz ↦ by
        have hvch := (hchs ch hch).2.2.2.2.2
        obtain ⟨gc, hgc, hsub⟩ := patch_subset_child_ball hvch hk
        cases ch with
        | node cc cr gcs =>
          rw [SphereTree.ValidAt_node] at hvch
          exact (hvch.2.2.2.1 gc hgc).2.2.2.2.1 (Metric.ball_subset_closedBall (hsub hz))
    have hclosed_u : ∀ (f : NodeFrame) (l : List SphereTree),
        IsClosed (⋃ g ∈ l, Metric.closedBall (childDiscCenter f g) (childDiscRadius f g)) :=
      fun _ l ↦ l.finite_toSet.isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall
    refine ⟨?_, ?_⟩
    · intro k hk
      induction chs generalizing k with
      | nil => cases hk
      | cons ch rest ih =>
        rw [patchesFrom_node, patchesFromChildren_cons] at hk
        simp only [List.mem_cons, List.mem_append] at hk
        rcases hk with rfl | hdesc | hrest
        · obtain ⟨hc₁, hc₂, _, hδ, _, hvch⟩ := hchs ch List.mem_cons_self
          have hr_c : 0 < ch.radius := by
            cases ch; rw [SphereTree.ValidAt_node] at hvch; exact hvch.1
          have hR₂ := inv_pos.mpr (twoAtomRadius₂_pos hr_c (hpr ▸ hr) (hpc ▸ hpr ▸ hc₁)
            (hpc ▸ hpr ▸ hc₂))
          refine ⟨hr_c, discRadius_pos hR₂ hδ, roundPullbackShift_pos _,
            roundPullbackScale_pos hr_c _, Metric.isOpen_ball.sdiff (hclosed_u _ _),
            (childFrame pf ch).rot, (childFrame pf ch).chart, rfl, rfl, rfl, fun z hz ↦ ?_⟩
          refine ⟨childFrame_chart_denom_ne (hpr ▸ hr) hr_c (hpc ▸ hpr ▸ hc₁) (hpc ▸ hpr ▸ hc₂)
            hδ (Metric.ball_subset_closedBall hz.1), ?_⟩
          have hopen : IsOpen (Metric.ball (childDiscCenter pf ch) (childDiscRadius pf ch) \
              ⋃ gc ∈ ch.children, Metric.closedBall (childDiscCenter (childFrame pf ch) gc)
                (childDiscRadius (childFrame pf ch) gc)) :=
            Metric.isOpen_ball.sdiff (hclosed_u _ _)
          filter_upwards [hmem_ball_eq ch List.mem_cons_self z hz.1, hopen.mem_nhds hz] with
            w hw1 hw2
          rw [hw1]
          cases ch with
          | node cc cr gcs =>
            exact evalSphereChildren_of_not_mem (childFrame pf (.node cc cr gcs)) gcs w
              fun gc hgc hmem ↦
                hw2.2 (Set.mem_iUnion₂.mpr ⟨gc, hgc, Metric.ball_subset_closedBall hmem⟩)
        · obtain ⟨h1, h2, h3, h4, h5, Q, m, hA, hB, hC, hloc⟩ :=
            (hrec ch List.mem_cons_self).1 k hdesc
          refine ⟨h1, h2, h3, h4, h5, Q, m, hA, hB, hC, fun z hz ↦ ?_⟩
          obtain ⟨hden, hev2⟩ := hloc z hz
          exact ⟨hden, (hmem_ball_eq ch List.mem_cons_self z
            (hsub_ch ch List.mem_cons_self k hdesc hz)).trans hev2⟩
        · have hpw' := (List.pairwise_cons.mp hpw).2
          have hv_rest : SphereTree.ValidAt pf dom (.node c r rest) :=
            (SphereTree.ValidAt_node _ _ _ _ _).mpr
              ⟨hr, hpc, hpr, fun x hx ↦ hchs x (List.mem_cons_of_mem ch hx), hpw'⟩
          obtain ⟨h1, h2, h3, h4, h5, Q, m, hA, hB, hC, hloc⟩ :=
            ih (fun x hx ↦ hchs x (List.mem_cons_of_mem ch hx)) hpw'
              (fun x hx ↦ hrec x (List.mem_cons_of_mem ch hx))
              (fun x hx z hz ↦ by
                filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
                exact evalSphereChildren_of_mem pf rest hpw' hx hw)
              (fun x hx ↦ hsub_ch x (List.mem_cons_of_mem ch hx)) k hrest
          refine ⟨h1, h2, h3, h4, h5, Q, m, hA, hB, hC, fun z hz ↦ ?_⟩
          obtain ⟨hden, hev2⟩ := hloc z hz
          obtain ⟨y, hy, hysub⟩ := patch_subset_child_ball hv_rest hrest
          have hmem_rest : evalSphereTree pf (.node c r (ch :: rest)) =ᶠ[𝓝 z]
              evalSphereTree pf (.node c r rest) := by
            filter_upwards [Metric.isOpen_ball.mem_nhds (hysub hz)] with w hw
            rw [evalSphereTree_node, evalSphereChildren_of_mem pf (ch :: rest) hpw
              (List.mem_cons_of_mem ch hy) hw, evalSphereTree_node,
              evalSphereChildren_of_mem pf rest hpw' hy hw]
          exact ⟨hden, hmem_rest.trans hev2⟩
    · clear hmem_ball_eq hclosed_u
      induction chs with
      | nil => exact List.Pairwise.nil
      | cons ch rest ih =>
        rw [List.pairwise_cons] at hpw
        have hv_rest : SphereTree.ValidAt pf dom (.node c r rest) :=
          (SphereTree.ValidAt_node _ _ _ _ _).mpr
            ⟨hr, hpc, hpr, fun x hx ↦ hchs x (List.mem_cons_of_mem ch hx), hpw.2⟩
        rw [patchesFrom_node, patchesFromChildren_cons]
        refine List.pairwise_cons.mpr ⟨?_, List.pairwise_append.mpr ⟨(hrec ch List.mem_cons_self).2,
          ih (fun x hx ↦ hchs x (List.mem_cons_of_mem ch hx)) hpw.2
            (fun x hx ↦ hrec x (List.mem_cons_of_mem ch hx))
            (fun x hx ↦ hsub_ch x (List.mem_cons_of_mem ch hx)), ?_⟩⟩
        · intro k hk
          rcases List.mem_append.mp hk with hdesc | hrest
          · exact Set.disjoint_left.mpr fun z hz1 hz2 ↦ hz1.2
              (closedBall_subset_of_valid (hchs ch List.mem_cons_self).2.2.2.2.2 hdesc hz2)
          · refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
            rcases Set.mem_iUnion₂.mp (closedBall_subset_of_valid hv_rest hrest hz2) with
              ⟨x, hx, hxz⟩
            exact Set.disjoint_left.mp (hpw.1 x hx) (Metric.ball_subset_closedBall hz1.1) hxz
        · intro k₁ hk₁ k₂ hk₂
          refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
          have h1 := Metric.ball_subset_closedBall (hsub_ch ch List.mem_cons_self k₁ hk₁ hz1)
          rcases Set.mem_iUnion₂.mp (closedBall_subset_of_valid hv_rest hk₂ hz2) with ⟨x, hx, hxz⟩
          exact Set.disjoint_left.mp (hpw.1 x hx) h1 hxz

private lemma continuousOn_evalSphereTree {pf : NodeFrame} {dom : Set ℂ} {t : SphereTree}
    (hv : SphereTree.ValidAt pf dom t)
    (hpole : ∀ z ∈ closure dom, pf.chart.u * z + pf.chart.v ≠ 0) :
    ContinuousOn (evalSphereTree pf t) (closure dom) := by
  cases t with
  | node c r chs =>
    rw [SphereTree.ValidAt_node] at hv
    obtain ⟨hr, hpc, hpr, hchs, hpw⟩ := hv
    have hbase_cont : ContinuousOn (fun z ↦ pf.rot (stereoProj pf.radius (pf.chart.eval z)) +
        pf.center) (closure dom) := fun z hz ↦ by
      have hm : ContinuousAt pf.chart.eval z := by
        rw [LinearFrac.eval_def]
        exact ((continuousAt_const.mul continuousAt_id).add continuousAt_const).div
          ((continuousAt_const.mul continuousAt_id).add continuousAt_const) (hpole z hz)
      exact (((pf.rot.continuous.comp (continuous_stereoProj pf.radius)).continuousAt.comp
        hm).add continuousAt_const).continuousWithinAt
    set C₀ : Set ℂ := closure dom \ ⋃ ch ∈ chs,
      Metric.ball (childDiscCenter pf ch) (childDiscRadius pf ch)
    have hC₀_closed : IsClosed C₀ :=
      isClosed_closure.sdiff (isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball)
    have hC₀_cont : ContinuousOn (evalSphereTree pf (.node c r chs)) C₀ :=
      (hbase_cont.mono Set.sdiff_subset).congr fun z hz ↦
        evalSphereChildren_of_not_mem pf chs z fun ch hch hmem ↦
          hz.2 (Set.mem_iUnion₂.mpr ⟨ch, hch, hmem⟩)
    have hch_cont : ∀ ch ∈ chs, ContinuousOn (evalSphereTree pf (.node c r chs))
        (Metric.closedBall (childDiscCenter pf ch) (childDiscRadius pf ch)) := by
      intro ch hch
      obtain ⟨hc₁, hc₂, hax2, hδ, hnest, hvch⟩ := hchs ch hch
      have hr_c : 0 < ch.radius := by cases ch; rw [SphereTree.ValidAt_node] at hvch; exact hvch.1
      have hR₂ := inv_pos.mpr (twoAtomRadius₂_pos hr_c (hpr ▸ hr) (hpc ▸ hpr ▸ hc₁)
        (hpc ▸ hpr ▸ hc₂))
      have hcl : closure (Metric.ball (childDiscCenter pf ch) (childDiscRadius pf ch)) =
          Metric.closedBall (childDiscCenter pf ch) (childDiscRadius pf ch) :=
        closure_ball _ (discRadius_pos hR₂ hδ).ne'
      have hih := continuousOn_evalSphereTree hvch (fun z hz ↦
        childFrame_chart_denom_ne (hpr ▸ hr) hr_c (hpc ▸ hpr ▸ hc₁) (hpc ▸ hpr ▸ hc₂) hδ
          (hcl ▸ hz))
      rw [hcl] at hih
      refine hih.congr fun z hz ↦ ?_
      rcases (Metric.mem_closedBall.mp hz).lt_or_eq with hlt | heq
      · exact evalSphereChildren_of_mem pf chs hpw hch (Metric.mem_ball.mpr hlt)
      · have hnot : ∀ c' ∈ chs, z ∉ Metric.ball (childDiscCenter pf c') (childDiscRadius pf c') :=
          fun c' hc' hmem ↦ by
            by_cases hsame : Metric.ball (childDiscCenter pf c') (childDiscRadius pf c') =
                Metric.ball (childDiscCenter pf ch) (childDiscRadius pf ch)
            · rw [hsame] at hmem; exact (Metric.mem_ball.mp hmem).ne heq
            · have hdisj : ∀ l : List SphereTree, l.Pairwise (fun c₁ c₂ ↦
                  Disjoint (Metric.closedBall (childDiscCenter pf c₁) (childDiscRadius pf c₁))
                    (Metric.closedBall (childDiscCenter pf c₂) (childDiscRadius pf c₂))) →
                  ch ∈ l → c' ∈ l →
                  Disjoint (Metric.closedBall (childDiscCenter pf c') (childDiscRadius pf c'))
                    (Metric.closedBall (childDiscCenter pf ch) (childDiscRadius pf ch)) := by
                intro l hl h1 h2; induction l with
                | nil => cases h1
                | cons hd tl iht =>
                  rw [List.pairwise_cons] at hl
                  rcases List.mem_cons.mp h1 with rfl | h1' <;>
                    rcases List.mem_cons.mp h2 with rfl | h2'
                  · exact absurd rfl hsame
                  · exact (hl.1 c' h2').symm
                  · exact hl.1 ch h1'
                  · exact iht hl.2 h1' h2'
              exact Set.disjoint_left.mp (hdisj chs hpw hch hc')
                (Metric.ball_subset_closedBall hmem) hz
        rw [evalSphereTree_node, evalSphereChildren_of_not_mem pf chs z hnot]
        have hch_eval : evalSphereTree (childFrame pf ch) ch z =
            (childFrame pf ch).rot (stereoProj ch.radius ((childFrame pf ch).chart.eval z)) +
              ch.center := by
          cases ch with
          | node cc cr gcs =>
            rw [SphereTree.ValidAt_node] at hvch
            exact evalSphereChildren_of_not_mem (childFrame pf (.node cc cr gcs)) gcs z
              fun gc hgc hmem ↦ ((Metric.mem_ball.mp
                ((hvch.2.2.2.1 gc hgc).2.2.2.2.1 (Metric.ball_subset_closedBall hmem))).ne heq)
        rw [hch_eval]
        exact (childFrame_seam_eq (hpr ▸ hr) hr_c (hpc ▸ hpr ▸ hc₁) (hpc ▸ hpr ▸ hc₂) hax2 hδ
          (Metric.mem_sphere.mpr heq) (hpole z (subset_closure (hnest hz)))).symm
    have hunion : closure dom = C₀ ∪ ⋃ ch ∈ chs,
        Metric.closedBall (childDiscCenter pf ch) (childDiscRadius pf ch) := by
      ext z; constructor
      · intro hz
        by_cases h : ∃ ch ∈ chs, z ∈ Metric.ball (childDiscCenter pf ch) (childDiscRadius pf ch)
        · obtain ⟨ch, hch, hmem⟩ := h
          exact Or.inr (Set.mem_iUnion₂.mpr ⟨ch, hch, Metric.ball_subset_closedBall hmem⟩)
        · push Not at h
          exact Or.inl ⟨hz, fun hu ↦ by
            rcases Set.mem_iUnion₂.mp hu with ⟨ch, hch, hmem⟩; exact h ch hch hmem⟩
      · rintro (⟨hz, _⟩ | hu)
        · exact hz
        · rcases Set.mem_iUnion₂.mp hu with ⟨ch, hch, hmem⟩
          exact subset_closure ((hchs ch hch).2.2.2.2.1 hmem)
    rw [hunion]
    have hlist_cont : ∀ l : List SphereTree,
        (∀ ch ∈ l, ContinuousOn (evalSphereTree pf (.node c r chs))
          (Metric.closedBall (childDiscCenter pf ch) (childDiscRadius pf ch))) →
        ContinuousOn (evalSphereTree pf (.node c r chs))
          (C₀ ∪ ⋃ ch ∈ l, Metric.closedBall (childDiscCenter pf ch) (childDiscRadius pf ch)) := by
      intro l hl; induction l with
      | nil => simpa using hC₀_cont
      | cons ch rest ihl =>
        have hcl_rest : IsClosed (C₀ ∪ ⋃ x ∈ rest,
            Metric.closedBall (childDiscCenter pf x) (childDiscRadius pf x)) :=
          hC₀_closed.union (rest.finite_toSet.isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall)
        have hunion_step :
            (C₀ ∪ ⋃ x ∈ ch :: rest,
              Metric.closedBall (childDiscCenter pf x) (childDiscRadius pf x)) =
            (C₀ ∪ ⋃ x ∈ rest, Metric.closedBall (childDiscCenter pf x) (childDiscRadius pf x)) ∪
              Metric.closedBall (childDiscCenter pf ch) (childDiscRadius pf ch) := by
          ext z
          simp only [Set.mem_union, Set.mem_iUnion, List.mem_cons, exists_prop]
          constructor
          · rintro (hz | ⟨x, rfl | hx, hz⟩)
            · exact Or.inl (Or.inl hz)
            · exact Or.inr hz
            · exact Or.inl (Or.inr ⟨x, hx, hz⟩)
          · rintro ((hz | ⟨x, hx, hz⟩) | hz)
            · exact Or.inl hz
            · exact Or.inr ⟨x, Or.inr hx, hz⟩
            · exact Or.inr ⟨ch, Or.inl rfl, hz⟩
        rw [hunion_step]
        exact (ihl fun x hx ↦ hl x (List.mem_cons_of_mem ch hx)).union_of_isClosed
          (hl ch List.mem_cons_self) hcl_rest Metric.isClosed_closedBall
    exact hlist_cont chs hch_cont

/-- Global continuity of `piecewiseStereoProj t : ℂ → ℝ³` for every valid `SphereTree`. -/
theorem continuous_piecewiseStereoProj {t : SphereTree} (ht : t.Valid) :
    Continuous (piecewiseStereoProj t) := by
  rw [← continuousOn_univ, piecewiseStereoProj_def]
  simpa using continuousOn_evalSphereTree ht (fun z _ ↦ by simp)

/-- Openness of the root exposed domain. -/
theorem isOpen_rootExposedDom (t : SphereTree) : IsOpen t.rootExposedDom := by
  rw [SphereTree.rootExposedDom_def]
  exact isOpen_univ.sdiff (t.children.finite_toSet.isClosed_biUnion fun _ _ ↦
    Metric.isClosed_closedBall)

/-- Mutual disjointness of the root exposed domain and all non-root patch exposed domains. -/
theorem disjoint_exposedDom_of_valid {t : SphereTree} (ht : t.Valid) :
    (∀ k ∈ t.patches, Disjoint t.rootExposedDom k.exposedDom) ∧
    t.patches.Pairwise fun k₁ k₂ ↦ Disjoint k₁.exposedDom k₂.exposedDom :=
  ⟨fun _ hk ↦ Set.disjoint_left.mpr fun _ hz1 hz2 ↦
      hz1.2 (closedBall_subset_of_valid ht hk hz2),
    (patchesFrom_valid_properties ht).2⟩

/-- Sphere membership of `piecewiseStereoProj t` on the root exposed domain. -/
theorem piecewiseStereoProj_mem_sphere_root {t : SphereTree} (ht : t.Valid) {z : ℂ}
    (hz : z ∈ t.rootExposedDom) :
    piecewiseStereoProj t z ∈ Metric.sphere t.center t.radius := by
  cases t with
  | node c r chs =>
    rw [SphereTree.Valid_def, SphereTree.ValidAt_node] at ht
    rw [piecewiseStereoProj_apply, evalSphereTree_node,
      evalSphereChildren_of_not_mem (rootFrame (.node c r chs)) chs z (fun ch hch hmem ↦
        hz.2 (Set.mem_iUnion₂.mpr ⟨ch, hch, Metric.ball_subset_closedBall hmem⟩))]
    simp only [rootFrame_rot, LinearIsometryEquiv.coe_refl, id_eq, rootFrame_radius,
      SphereTree.radius_node, rootFrame_chart, LinearFrac.eval_id, rootFrame_center,
      SphereTree.center_node, Metric.mem_sphere, dist_eq_norm, add_sub_cancel_right]
    exact norm_stereoProj ht.1.le z

/-- Sphere membership of `piecewiseStereoProj t` on every non-root patch exposed domain. -/
theorem piecewiseStereoProj_mem_sphere_patch {t : SphereTree} (ht : t.Valid) {k : PatchData}
    (hk : k ∈ t.patches) {z : ℂ} (hz : z ∈ k.exposedDom) :
    piecewiseStereoProj t z ∈ Metric.sphere k.center k.radius := by
  obtain ⟨hr, _, _, _, _, Q, m, _, _, _, hloc⟩ := (patchesFrom_valid_properties ht).1 k hk
  obtain ⟨_, hev⟩ := hloc z hz
  rw [piecewiseStereoProj_apply, hev.self_of_nhds, Metric.mem_sphere, dist_eq_norm,
    add_sub_cancel_right, Q.norm_map]
  exact norm_stereoProj hr.le (m.eval z)

/-- **Theorem 2.1 (`eqn:metric_form_gen`)**: For any valid `SphereTree`, the induced first
fundamental form of `piecewiseStereoProj t` takes the standard round form on the root exposed
domain and the rescaled conformal round form `C / (‖z - A‖² + B)² · I₂` with `R, B, C > 0` on
every non-root patch exposed domain. -/
theorem theorem_2_1_piecewise_metric {t : SphereTree} (ht : t.Valid) :
    (∀ z ∈ t.rootExposedDom,
      firstFundForm (fun p ↦ piecewiseStereoProj t (ofEucl2 p)) (toEucl2 z) =
        (4 * t.radius ^ 2 / (1 + ‖z‖ ^ 2) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    (∀ k ∈ t.patches,
      0 < k.discRadius ∧ 0 < k.shiftB ∧ 0 < k.scaleC ∧ IsOpen k.exposedDom ∧
      ∀ z ∈ k.exposedDom,
        firstFundForm (fun p ↦ piecewiseStereoProj t (ofEucl2 p)) (toEucl2 z) =
          (k.scaleC / (‖z - k.metricA‖ ^ 2 + k.shiftB) ^ 2) •
            (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  refine ⟨?_, ?_⟩
  · intro z hz
    have hev : (fun p ↦ piecewiseStereoProj t (ofEucl2 p)) =ᶠ[𝓝 (toEucl2 z)]
        fun p ↦ (LinearIsometryEquiv.refl ℝ ℝ³)
          (stereoProj t.radius (LinearFrac.id.eval (ofEucl2 p))) + t.center := by
      filter_upwards [((isOpen_rootExposedDom t).preimage continuous_ofEucl2).mem_nhds
        (by simpa [ofEucl2_toEucl2] using hz)] with p hp
      cases t with
      | node c r chs =>
        rw [piecewiseStereoProj_apply, evalSphereTree_node,
          evalSphereChildren_of_not_mem (rootFrame (.node c r chs)) chs (ofEucl2 p)
            fun ch hch hmem ↦
              hp.2 (Set.mem_iUnion₂.mpr ⟨ch, hch, Metric.ball_subset_closedBall hmem⟩)]
        rfl
    rw [firstFundForm_rigid_stereoProj_comp_linearFrac_of_eventuallyEq t.radius
      (LinearIsometryEquiv.refl ℝ ℝ³) t.center LinearFrac.id (by simp) hev]
    congr 1
    simp only [roundPullbackScale_def, roundPullbackShift_def, roundPullbackCenter_def,
      roundPullbackL_def, LinearFrac.id_p, LinearFrac.id_q, LinearFrac.id_u, LinearFrac.id_v,
      norm_zero, norm_one, zero_pow two_ne_zero, one_pow, mul_zero, mul_one,
      star_zero, star_one, add_zero, neg_zero, zero_div, sub_zero]
    ring
  · intro k hk
    obtain ⟨_, hR, hB, hC, hopen, Q, m, hA, hB_eq, hC_eq, hloc⟩ :=
      (patchesFrom_valid_properties ht).1 k hk
    refine ⟨hR, hB, hC, hopen, fun z hz ↦ ?_⟩
    obtain ⟨hden, hev_c⟩ := hloc z hz
    have ht : Tendsto ofEucl2 (𝓝 (toEucl2 z)) (𝓝 z) := by
      simpa [ofEucl2_toEucl2] using continuous_ofEucl2.tendsto (toEucl2 z)
    have hev_p : (fun p ↦ piecewiseStereoProj t (ofEucl2 p)) =ᶠ[𝓝 (toEucl2 z)]
        fun p ↦ Q (stereoProj k.radius (m.eval (ofEucl2 p))) + k.center := by
      rw [piecewiseStereoProj_def]
      exact hev_c.comp_tendsto ht
    rw [firstFundForm_rigid_stereoProj_comp_linearFrac_of_eventuallyEq k.radius Q k.center m
      hden hev_p, hA, hB_eq, hC_eq]

end Theorem21

/-! ### 5. Concrete three-atom (`level 0 → 1 → 2`) non-vacuity witness -/
section ThreeAtomWitness

/-- Explicit depth-2 three-atom sphere tree: root at `(0, 0, 0)` (radius `1`), level-1 child at
`(1, 0, 0)` (radius `1`), and level-2 grandchild at `(8/5, 4/5, 0)` (radius `1/2`). -/
def threeAtomTree : SphereTree :=
  .node (toLp 2 ![0, 0, 0]) 1
    [.node (toLp 2 ![1, 0, 0]) 1 [.node (toLp 2 ![8 / 5, 4 / 5, 0]) (1 / 2) []]]
theorem threeAtomTree_def : threeAtomTree =
    .node (toLp 2 ![0, 0, 0]) 1
      [.node (toLp 2 ![1, 0, 0]) 1 [.node (toLp 2 ![8 / 5, 4 / 5, 0]) (1 / 2) []]] := by rfl

private lemma norm_toLp3_eq_one {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    ‖(toLp 2 ![x, y, z] : ℝ³)‖ = 1 := by
  have hsq : ‖(toLp 2 ![x, y, z] : ℝ³)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    simpa [sq] using h
  nlinarith [norm_nonneg (toLp 2 ![x, y, z] : ℝ³)]

private lemma disc_scale_eq {m : LinearFrac} {s R : ℝ} (hs : 0 < s) {p₀ q₀ u₀ v₀ : ℂ}
    (hp : m.p = (s : ℂ) * p₀) (hq : m.q = (s : ℂ) * q₀)
    (hu : m.u = (s : ℂ) * u₀) (hv : m.v = (s : ℂ) * v₀) :
    discDelta m R = s ^ 2 * (‖p₀‖ ^ 2 - R ^ 2 * ‖u₀‖ ^ 2) ∧
    (‖p₀‖ ^ 2 - R ^ 2 * ‖u₀‖ ^ 2 ≠ 0 →
      discCenter m R =
        (R ^ 2 * star u₀ * v₀ - star p₀ * q₀) / ((‖p₀‖ ^ 2 - R ^ 2 * ‖u₀‖ ^ 2 : ℝ) : ℂ) ∧
      discRadius m R = R * ‖p₀ * v₀ - q₀ * u₀‖ / (‖p₀‖ ^ 2 - R ^ 2 * ‖u₀‖ ^ 2)) := by
  have hs_abs : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs.le]
  have hδ : discDelta m R = s ^ 2 * (‖p₀‖ ^ 2 - R ^ 2 * ‖u₀‖ ^ 2) := by
    rw [discDelta_def, hp, hu, norm_mul, norm_mul, hs_abs, mul_pow, mul_pow]; ring
  refine ⟨hδ, fun _ ↦ ⟨?_, ?_⟩⟩
  · rw [discCenter_def, hδ, hp, hq, hu, hv, star_mul, star_mul,
      show star (s : ℂ) = (s : ℂ) by simp, Complex.ofReal_mul, Complex.ofReal_pow,
      show (R : ℂ) ^ 2 * (star u₀ * (s : ℂ)) * ((s : ℂ) * v₀) -
          star p₀ * (s : ℂ) * ((s : ℂ) * q₀) =
        (s : ℂ) ^ 2 * ((R : ℂ) ^ 2 * star u₀ * v₀ - star p₀ * q₀) by ring,
      mul_div_mul_left _ _ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hs.ne'))]
  · rw [discRadius_def, hδ, hp, hq, hu, hv,
      show (s : ℂ) * p₀ * ((s : ℂ) * v₀) - (s : ℂ) * q₀ * ((s : ℂ) * u₀) =
        ((s ^ 2 : ℝ) : ℂ) * (p₀ * v₀ - q₀ * u₀) by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg s), ← mul_assoc,
      mul_comm R (s ^ 2), mul_assoc, mul_div_mul_left _ _ (sq_pos_of_pos hs).ne']

private lemma threeAtom_level1_params :
    let ch₁ : SphereTree :=
      .node (toLp 2 ![1, 0, 0]) 1 [.node (toLp 2 ![8 / 5, 4 / 5, 0]) (1 / 2) []]
    let pf₀ := rootFrame threeAtomTree
    dist (toLp 2 ![0, 0, 0] : ℝ³) (toLp 2 ![1, 0, 0]) = 1 ∧
    childAxis pf₀ ch₁ = toLp 2 ![1, 0, 0] ∧ childDiscDelta pf₀ ch₁ = 1 / 3 ∧
    childDiscCenter pf₀ ch₁ = 2 ∧ childDiscRadius pf₀ ch₁ = Real.sqrt 3 := by
  intro ch₁ pf₀
  have hd : dist (toLp 2 ![0, 0, 0] : ℝ³) (toLp 2 ![1, 0, 0]) = 1 := by
    rw [dist_eq_norm, show (toLp 2 ![0, 0, 0] : ℝ³) - toLp 2 ![1, 0, 0] = toLp 2 ![-1, 0, 0] by
      ext i; fin_cases i <;> simp]; exact norm_toLp3_eq_one (by norm_num)
  have hax : childAxis pf₀ ch₁ = toLp 2 ![1, 0, 0] := by
    rw [childAxis_def, rootFrame_center, threeAtomTree_def, SphereTree.center_node,
      SphereTree.center_node, hd, inv_one, one_smul, rootFrame_rot]
    change (toLp 2 ![1, 0, 0] : ℝ³) - toLp 2 ![0, 0, 0] = toLp 2 ![1, 0, 0]
    ext i; fin_cases i <;> simp
  have hax_n : ‖childAxis pf₀ ch₁‖ = 1 := by rw [hax]; exact norm_toLp3_eq_one (by norm_num)
  have hax2 : (childAxis pf₀ ch₁) 2 ≠ -1 := by rw [hax]; norm_num
  have hR₂ : twoAtomRadius₂ 1 1 1 = Real.sqrt 3 := by
    rw [twoAtomRadius₂_def, twoAtomHeight_def,
      EuclideanGeometry.ballOverlapSignedDist₁_def]; norm_num
  have hα : rotAlpha (toLp 2 ![1, 0, 0]) = (Real.sqrt 2)⁻¹ := by
    rw [rotAlpha_def, show (1 + (toLp 2 ![1, 0, 0] : ℝ³) 2) / 2 = 2⁻¹ by norm_num, Real.sqrt_inv]
  have hβ : rotBeta (toLp 2 ![1, 0, 0]) = -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [rotBeta_re, Complex.neg_re, Complex.ofReal_re, Matrix.cons_val_zero]
      rw [show (1 : ℝ) / (2 * (1 + (toLp 2 ![1, 0, 0] : ℝ³) 2)) = 2⁻¹ by norm_num,
        Real.sqrt_inv, mul_one]
    · simp [rotBeta_im]
  have hchart : childInvDiscChart pf₀ ch₁ = LinearFrac.inv.comp
      ((LinearFrac.ofRotMobiusInv (childAxis pf₀ ch₁) hax_n hax2).comp LinearFrac.id) := by
    rw [childInvDiscChart_def, LinearFrac.ofRotMobiusInvOrId_eq hax_n hax2, rootFrame_chart]
  have hsc := disc_scale_eq (m := childInvDiscChart pf₀ ch₁) (s := (Real.sqrt 2)⁻¹)
    (R := (Real.sqrt 3)⁻¹) (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))
    (p₀ := -1) (q₀ := 1) (u₀ := 1) (v₀ := 1)
    (by rw [hchart]; simp [hax, hα, hβ]) (by rw [hchart]; simp [hax, hα, hβ])
    (by rw [hchart]; simp [hax, hα, hβ]) (by rw [hchart]; simp [hax, hα, hβ])
  have hR2sq : ((Real.sqrt 3)⁻¹) ^ 2 = 1 / 3 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hδ0 : ‖(-1 : ℂ)‖ ^ 2 - (Real.sqrt 3)⁻¹ ^ 2 * ‖(1 : ℂ)‖ ^ 2 = 2 / 3 := by rw [hR2sq]; norm_num
  have hsc2 := hsc.2 (by rw [hδ0]; norm_num)
  refine ⟨hd, hax, ?_, ?_, ?_⟩
  · rw [childDiscDelta_def, rootFrame_center, rootFrame_radius, threeAtomTree_def,
      SphereTree.center_node, SphereTree.radius_node, SphereTree.center_node,
      SphereTree.radius_node, hd, hR₂, hsc.1, hδ0, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · rw [childDiscCenter_def, rootFrame_center, rootFrame_radius, threeAtomTree_def,
      SphereTree.center_node, SphereTree.radius_node, SphereTree.center_node,
      SphereTree.radius_node, hd, hR₂, hsc2.1, hδ0,
      show (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) ^ 2 = ((1 / 3 : ℝ) : ℂ) by rw [← Complex.ofReal_pow, hR2sq]]
    norm_num
  · rw [childDiscRadius_def, rootFrame_center, rootFrame_radius, threeAtomTree_def,
      SphereTree.center_node, SphereTree.radius_node, SphereTree.center_node,
      SphereTree.radius_node, hd, hR₂, hsc2.2, hδ0,
      show ‖((-1 : ℂ) * 1 - 1 * 1)‖ = 2 by
        rw [show (-1 : ℂ) * 1 - 1 * 1 = ((-2 : ℝ) : ℂ) by norm_num, Complex.norm_real]; norm_num,
      show (Real.sqrt 3)⁻¹ * 2 / (2 / 3) = 3 / Real.sqrt 3 by ring,
      div_eq_iff (Real.sqrt_pos.mpr (by norm_num)).ne', Real.mul_self_sqrt (by norm_num)]

private lemma threeAtom_level2_params :
    let ch₂ : SphereTree := .node (toLp 2 ![8 / 5, 4 / 5, 0]) (1 / 2) []
    let ch₁ : SphereTree := .node (toLp 2 ![1, 0, 0]) 1 [ch₂]
    let pf₁ := childFrame (rootFrame threeAtomTree) ch₁
    dist (toLp 2 ![1, 0, 0] : ℝ³) (toLp 2 ![8 / 5, 4 / 5, 0]) = 1 ∧
    childAxis pf₁ ch₂ = toLp 2 ![0, -4 / 5, -3 / 5] ∧ childDiscDelta pf₁ ch₂ = 271 / 75 ∧
    childDiscCenter pf₁ ch₂ = ((260 : ℂ) + 96 * Complex.I) / 271 ∧
    childDiscRadius pf₁ ch₂ = 15 * Real.sqrt 15 / 271 := by
  intro ch₂ ch₁ pf₁
  obtain ⟨hd₁, hax₁, _, _, _⟩ := threeAtom_level1_params
  change childAxis (rootFrame threeAtomTree) ch₁ = toLp 2 ![1, 0, 0] at hax₁
  have hd₂ : dist (toLp 2 ![1, 0, 0] : ℝ³) (toLp 2 ![8 / 5, 4 / 5, 0]) = 1 := by
    rw [dist_eq_norm, show (toLp 2 ![1, 0, 0] : ℝ³) - toLp 2 ![8 / 5, 4 / 5, 0] =
      toLp 2 ![-3 / 5, -4 / 5, 0] by ext i; fin_cases i <;> norm_num]
    exact norm_toLp3_eq_one (by norm_num)
  have hax₁_n : ‖childAxis (rootFrame threeAtomTree) ch₁‖ = 1 := by
    rw [hax₁]; exact norm_toLp3_eq_one (by norm_num)
  have hax₁2 : (childAxis (rootFrame threeAtomTree) ch₁) 2 ≠ -1 := by rw [hax₁]; norm_num
  have hrot₁ : pf₁.rot =
      axisFlipIsometry.trans (rotIsometry (childAxis (rootFrame threeAtomTree) ch₁)
        hax₁_n hax₁2) := by
    rw [show pf₁ = childFrame (rootFrame threeAtomTree) ch₁ from rfl, childFrame_def,
      rotIsometryOrId_eq hax₁_n hax₁2, rootFrame_rot, LinearIsometryEquiv.trans_refl]
  have hax₂ : childAxis pf₁ ch₂ = toLp 2 ![0, -4 / 5, -3 / 5] := by
    rw [childAxis_def, show pf₁.center = toLp 2 ![1, 0, 0] from rfl,
      show ch₂.center = toLp 2 ![8 / 5, 4 / 5, 0] from rfl, hd₂, inv_one, one_smul, hrot₁]
    ext i; fin_cases i <;>
      simp [rotIsometry_def, hax₁, rotMatrix_def] <;> norm_num
  have hax₂_n : ‖childAxis pf₁ ch₂‖ = 1 := by rw [hax₂]; exact norm_toLp3_eq_one (by norm_num)
  have hax₂2 : (childAxis pf₁ ch₂) 2 ≠ -1 := by rw [hax₂]; norm_num
  have hτ₁ : twoAtomScale 1 1 1 = 1 / 3 := by
    have hR₁ : twoAtomRadius₁ 1 1 1 = Real.sqrt (1 / 3) := by
      rw [twoAtomRadius₁_def, twoAtomHeight_def,
        EuclideanGeometry.ballOverlapSignedDist₁_def]; norm_num
    have hR₂ : twoAtomRadius₂ 1 1 1 = Real.sqrt 3 := by
      rw [twoAtomRadius₂_def, twoAtomHeight_def,
        EuclideanGeometry.ballOverlapSignedDist₁_def]; norm_num
    rw [twoAtomScale_def, hR₁, hR₂, Real.sqrt_div (by norm_num), Real.sqrt_one, div_div,
      Real.mul_self_sqrt (by norm_num)]
  have hR₂₂ : twoAtomRadius₂ (1 / 2) 1 1 = Real.sqrt 15 := by
    rw [twoAtomRadius₂_def, twoAtomHeight_def,
      EuclideanGeometry.ballOverlapSignedDist₁_def]; norm_num
  have hα₁ : rotAlpha (toLp 2 ![1, 0, 0]) = (Real.sqrt 2)⁻¹ := by
    rw [rotAlpha_def, show (1 + (toLp 2 ![1, 0, 0] : ℝ³) 2) / 2 = 2⁻¹ by norm_num, Real.sqrt_inv]
  have hβ₁ : rotBeta (toLp 2 ![1, 0, 0]) = -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [rotBeta_re, Complex.neg_re, Complex.ofReal_re, Matrix.cons_val_zero]
      rw [show (1 : ℝ) / (2 * (1 + (toLp 2 ![1, 0, 0] : ℝ³) 2)) = 2⁻¹ by norm_num,
        Real.sqrt_inv, mul_one]
    · simp [rotBeta_im]
  have hα₂ : rotAlpha (toLp 2 ![0, -4 / 5, -3 / 5]) = (Real.sqrt 5)⁻¹ := by
    rw [rotAlpha_def, show (1 + (toLp 2 ![0, -4 / 5, -3 / 5] : ℝ³) 2) / 2 = 5⁻¹ by norm_num,
      Real.sqrt_inv]
  have hβ₂ : rotBeta (toLp 2 ![0, -4 / 5, -3 / 5]) =
      ((2 * (Real.sqrt 5)⁻¹ : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [rotBeta_re]
    · simp only [rotBeta_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_one, zero_mul, add_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.cons_val]
      rw [show (1 : ℝ) / (2 * (1 + (-3 / 5 : ℝ))) = (5 / 2) ^ 2 * 5⁻¹ by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), Real.sqrt_inv]; ring
  set s : ℝ := (Real.sqrt 5)⁻¹ * (Real.sqrt 2)⁻¹
  have hs : 0 < s := mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))
    (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))
  have hs_sq : s ^ 2 = 1 / 10 := by
    rw [mul_pow, inv_pow, inv_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  have hm₁ : pf₁.chart = (LinearFrac.scale 3 (by norm_num)).comp
      (LinearFrac.inv.comp ((LinearFrac.ofRotMobiusInv (childAxis (rootFrame threeAtomTree) ch₁)
        hax₁_n hax₁2).comp LinearFrac.id)) := by
    have hτ_inv : (twoAtomScale ch₁.radius (rootFrame threeAtomTree).radius
        (dist (rootFrame threeAtomTree).center ch₁.center))⁻¹ = 3 := by
      simp only [ch₁, threeAtomTree_def, rootFrame_center, rootFrame_radius,
        SphereTree.center_node, SphereTree.radius_node, hd₁, hτ₁]; norm_num
    rw [show pf₁ = childFrame (rootFrame threeAtomTree) ch₁ from rfl, childFrame_def, hτ_inv,
      LinearFrac.scaleOrId_eq (by norm_num), childInvDiscChart_def,
      LinearFrac.ofRotMobiusInvOrId_eq hax₁_n hax₁2, rootFrame_chart]
  have hm₂ : childInvDiscChart pf₁ ch₂ = LinearFrac.inv.comp
      ((LinearFrac.ofRotMobiusInv (childAxis pf₁ ch₂) hax₂_n hax₂2).comp pf₁.chart) := by
    rw [childInvDiscChart_def, LinearFrac.ofRotMobiusInvOrId_eq hax₂_n hax₂2]
  have hsc := disc_scale_eq (m := childInvDiscChart pf₁ ch₂) (R := (Real.sqrt 15)⁻¹) hs
    (p₀ := 1 + 6 * Complex.I) (q₀ := 1 - 6 * Complex.I)
    (u₀ := -3 - 2 * Complex.I) (v₀ := 3 - 2 * Complex.I)
    (by rw [hm₂, hm₁]; simp [hax₁, hax₂, hα₁, hβ₁, hα₂, hβ₂, s]; ring)
    (by rw [hm₂, hm₁]; simp [hax₁, hax₂, hα₁, hβ₁, hα₂, hβ₂, s]; ring)
    (by rw [hm₂, hm₁]; simp [hax₁, hax₂, hα₁, hβ₁, hα₂, hβ₂, s]; ring)
    (by rw [hm₂, hm₁]; simp [hax₁, hax₂, hα₁, hβ₁, hα₂, hβ₂, s]; ring)
  have hR2sq : ((Real.sqrt 15)⁻¹) ^ 2 = 1 / 15 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hδ0 : ‖(1 + 6 * Complex.I : ℂ)‖ ^ 2 - (Real.sqrt 15)⁻¹ ^ 2 * ‖(-3 - 2 * Complex.I : ℂ)‖ ^ 2 =
      542 / 15 := by rw [norm_sq_eq, norm_sq_eq, hR2sq]; simp; norm_num
  have hsc2 := hsc.2 (by rw [hδ0]; norm_num)
  refine ⟨hd₂, hax₂, ?_, ?_, ?_⟩
  · rw [childDiscDelta_def, show pf₁.center = toLp 2 ![1, 0, 0] from rfl,
      show pf₁.radius = 1 from rfl, show ch₂.center = toLp 2 ![8 / 5, 4 / 5, 0] from rfl,
      show ch₂.radius = 1 / 2 from rfl, hd₂, hR₂₂, hsc.1, hs_sq, hδ0]; norm_num
  · rw [childDiscCenter_def, show pf₁.center = toLp 2 ![1, 0, 0] from rfl,
      show pf₁.radius = 1 from rfl, show ch₂.center = toLp 2 ![8 / 5, 4 / 5, 0] from rfl,
      show ch₂.radius = 1 / 2 from rfl, hd₂, hR₂₂, hsc2.1, hδ0,
      show (((Real.sqrt 15)⁻¹ : ℝ) : ℂ) ^ 2 = ((1 / 15 : ℝ) : ℂ) by
        rw [← Complex.ofReal_pow, hR2sq]]
    apply Complex.ext <;> simp [Complex.div_re, Complex.div_im] <;> norm_num
  · rw [childDiscRadius_def, show pf₁.center = toLp 2 ![1, 0, 0] from rfl,
      show pf₁.radius = 1 from rfl, show ch₂.center = toLp 2 ![8 / 5, 4 / 5, 0] from rfl,
      show ch₂.radius = 1 / 2 from rfl, hd₂, hR₂₂, hsc2.2, hδ0,
      show ‖(1 + 6 * Complex.I) * (3 - 2 * Complex.I) -
          (1 - 6 * Complex.I) * (-3 - 2 * Complex.I)‖ = 30 by
        rw [show (1 + 6 * Complex.I) * (3 - 2 * Complex.I) -
            (1 - 6 * Complex.I) * (-3 - 2 * Complex.I) = ((30 : ℝ) : ℂ) by
          apply Complex.ext <;> simp; norm_num, Complex.norm_real]; norm_num]
    have h15 : Real.sqrt 15 * Real.sqrt 15 = 15 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 15 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]; nlinarith [h15]

/-- The concrete depth-2 three-atom sphere tree satisfies `SphereTree.Valid`. -/
theorem threeAtomTree_valid : threeAtomTree.Valid := by
  obtain ⟨hd₁, hax₁, hδ₁, ha₁, hR₁⟩ := threeAtom_level1_params
  obtain ⟨hd₂, hax₂, hδ₂, ha₂, hR₂⟩ := threeAtom_level2_params
  change SphereTree.ValidAt (rootFrame threeAtomTree) Set.univ
    (.node (toLp 2 ![0, 0, 0]) 1
      [.node (toLp 2 ![1, 0, 0]) 1 [.node (toLp 2 ![8 / 5, 4 / 5, 0]) (1 / 2) []]])
  rw [SphereTree.ValidAt_node]
  refine ⟨by norm_num, rfl, rfl, ?_, List.pairwise_singleton _ _⟩
  intro ch hch; rw [List.mem_singleton.mp hch]
  refine ⟨by rw [SphereTree.radius_node, SphereTree.center_node, hd₁]; norm_num,
    by rw [SphereTree.radius_node, SphereTree.center_node, hd₁]; norm_num,
    by rw [hax₁]; norm_num, by rw [hδ₁]; norm_num, Set.subset_univ _, ?_⟩
  rw [SphereTree.ValidAt_node]
  refine ⟨by norm_num, rfl, rfl, ?_, List.pairwise_singleton _ _⟩
  intro gc hgc; rw [List.mem_singleton.mp hgc]
  refine ⟨by rw [SphereTree.radius_node, SphereTree.center_node, hd₂]; norm_num,
    by rw [SphereTree.radius_node, SphereTree.center_node, hd₂]; norm_num,
    by rw [hax₂]; norm_num, by rw [hδ₂]; norm_num, ?_, ?_⟩
  · intro z hz
    rw [Metric.mem_closedBall, ha₂, hR₂] at hz; rw [Metric.mem_ball, ha₁, hR₁]
    have hdist_c : dist (((260 : ℂ) + 96 * Complex.I) / 271) 2 < 111 / 100 := by
      rw [dist_eq_norm]
      have hsq : ‖(((260 : ℂ) + 96 * Complex.I) / 271) - 2‖ ^ 2 < (111 / 100 : ℝ) ^ 2 := by
        rw [norm_sq_eq]; simp; norm_num
      nlinarith [norm_nonneg ((((260 : ℂ) + 96 * Complex.I) / 271) - 2)]
    have hrad : 15 * Real.sqrt 15 / 271 < 22 / 100 := by
      have hsq : (15 * Real.sqrt 15 / 271) ^ 2 < (22 / 100 : ℝ) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 15]
    have htri := dist_triangle z (((260 : ℂ) + 96 * Complex.I) / 271) 2
    have hsq3 : (133 / 100 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  · rw [SphereTree.ValidAt_node]
    exact ⟨by norm_num, rfl, rfl, fun _ h ↦ (List.not_mem_nil h).elim, List.Pairwise.nil⟩

/-- Non-vacuity: the depth-2 three-atom tree has 2 non-root patches, all 3 exposed domains
are nonempty, and Theorem 2.1 holds jointly on every exposed domain. -/
theorem threeAtomTree_nonvacuous :
    threeAtomTree.patches.length = 2 ∧
    threeAtomTree.rootExposedDom.Nonempty ∧
    (∀ k ∈ threeAtomTree.patches, k.exposedDom.Nonempty) ∧
    (∀ z ∈ threeAtomTree.rootExposedDom,
      firstFundForm (fun p ↦ piecewiseStereoProj threeAtomTree (ofEucl2 p)) (toEucl2 z) =
        (4 / (1 + ‖z‖ ^ 2) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  obtain ⟨_, _, _, ha₁, hR₁⟩ := threeAtom_level1_params
  obtain ⟨_, _, _, ha₂, hR₂⟩ := threeAtom_level2_params
  refine ⟨by rfl, ⟨0, ?_⟩, ?_, ?_⟩
  · rw [SphereTree.rootExposedDom_def]
    refine ⟨Set.mem_univ _, fun h ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp h with ⟨ch, hch, hz⟩
    have hch' : ch = .node (toLp 2 ![1, 0, 0]) 1
        [.node (toLp 2 ![8 / 5, 4 / 5, 0]) (1 / 2) []] := by
      simpa [threeAtomTree_def] using hch
    subst hch'; rw [ha₁, hR₁, Metric.mem_closedBall, dist_zero_left] at hz
    have hsq : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    norm_num at hz; linarith
  · intro k hk
    have hk' : k ∈ patchesFrom (rootFrame threeAtomTree)
        (.node (toLp 2 ![0, 0, 0]) 1
          [.node (toLp 2 ![1, 0, 0]) 1 [.node (toLp 2 ![8 / 5, 4 / 5, 0]) (1 / 2) []]]) := hk
    simp only [patchesFrom_node, patchesFromChildren_cons, patchesFromChildren_nil,
      List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hk'
    rcases hk' with rfl | rfl
    · refine ⟨2, ?_, ?_⟩
      · rw [ha₁, hR₁, Metric.mem_ball, dist_self]; exact Real.sqrt_pos.mpr (by norm_num)
      · intro h; rcases Set.mem_iUnion₂.mp h with ⟨gc, hgc, hmem⟩
        rw [SphereTree.children_node, List.mem_singleton] at hgc; subst hgc
        rw [ha₂, hR₂, Metric.mem_closedBall, dist_eq_norm] at hmem
        have hsq : (15 * Real.sqrt 15 / 271) ^ 2 <
            ‖(2 : ℂ) - ((260 : ℂ) + 96 * Complex.I) / 271‖ ^ 2 := by
          rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), norm_sq_eq]
          simp; norm_num
        nlinarith [norm_nonneg ((2 : ℂ) - ((260 : ℂ) + 96 * Complex.I) / 271), Real.sqrt_nonneg 15]
    · refine ⟨((260 : ℂ) + 96 * Complex.I) / 271, ?_, by simp⟩
      rw [ha₂, hR₂, Metric.mem_ball, dist_self]
      exact div_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))) (by norm_num)
  · intro z hz
    simpa [threeAtomTree_def] using (theorem_2_1_piecewise_metric threeAtomTree_valid).1 z hz

end ThreeAtomWitness
end
end Papers.arxiv_2201_04230
