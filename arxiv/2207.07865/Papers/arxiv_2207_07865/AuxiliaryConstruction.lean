module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Emily Frost, Dylan Helliwell, and Suki Shergill, "A new perspective on taxicab conic sections",
arXiv:2207.07865, https://arxiv.org/abs/2207.07865. Original paper copyright (c) 2022 Emily
Frost, Dylan Helliwell, and Suki Shergill, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_07865.AuxiliaryPoints
import Mathlib.Tactic.FinCases

/-!
# Section 4.3 (Part 2): Ray-Based Auxiliary Construction and Infinite Auxiliary Points

Formalizes `\label{auxsectionconstructionthm}` (non-horizontal case), infinite auxiliary points
(`taxicab-conic-sections.tex:883`), the general construction, and Section 4 witnesses.
* `auxRayVertices`, `auxRayPiece`: finite vertices on an auxiliary-point ray and the ray piece.
* `auxRayUnion_eq_segment_of_adjacentVertices`,
  `auxRayUnion_eq_complementaryRays_of_antiAdjacentVertices`,
  `auxRayUnion_eq_closedRay_of_adjacentToInfVertex`: identification with
  `\label{sectionconstructionthm}`.
* `infiniteAuxPoint_dichotomy`, `auxsectionconstructionthm_nonhorizontal_general`,
  `auxsectionconstructionthm_nonhorizontal`: auxiliary construction theorems.
* `auxsectionconstruction_fig12_witness`, `auxsectionconstruction_infinite_aux_witness`: witnesses.
-/

public section
namespace Papers.arxiv_2207_07865
open Metric Set
private abbrev V3 := PiLp 1 (fun _ : Fin 3 ↦ ℝ)

/-- Associated finite vertices among `v^{i s₁}` and `v^{j s₂}` lying on `R`. -/
def auxRayVertices (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) (i : Fin 3) (s₁ : Bool)
    (j : Fin 3) (s₂ : Bool) (R : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) :
    Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  {v ∈ R | (IsFiniteVertex a A κ i s₁ ∧ v = nonhorizontalVertex a A κ i s₁) ∨
           (IsFiniteVertex a A κ j s₂ ∧ v = nonhorizontalVertex a A κ j s₂)}

theorem auxRayVertices_def (a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (κ : ℝ) (i : Fin 3) (s₁ : Bool)
    (j : Fin 3) (s₂ : Bool) (R : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) :
    auxRayVertices a A κ i s₁ j s₂ R =
      {v ∈ R | (IsFiniteVertex a A κ i s₁ ∧ v = nonhorizontalVertex a A κ i s₁) ∨
               (IsFiniteVertex a A κ j s₂ ∧ v = nonhorizontalVertex a A κ j s₂)} := by rfl

@[simp] theorem mem_auxRayVertices_iff {a A v : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} {κ : ℝ}
    {i : Fin 3} {s₁ : Bool} {j : Fin 3} {s₂ : Bool} {R : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))} :
    v ∈ auxRayVertices a A κ i s₁ j s₂ R ↔ v ∈ R ∧ ((IsFiniteVertex a A κ i s₁ ∧
      v = nonhorizontalVertex a A κ i s₁) ∨ (IsFiniteVertex a A κ j s₂ ∧
      v = nonhorizontalVertex a A κ j s₂)) := by rfl

private lemma auxRayVertices_symm (a A : V3) (κ : ℝ) (i : Fin 3) (s₁ : Bool) (j : Fin 3)
    (s₂ : Bool) (R : Set V3) :
    auxRayVertices a A κ i s₁ j s₂ R = auxRayVertices a A κ j s₂ i s₁ R := by
  ext v; simp only [mem_auxRayVertices_iff, or_comm]

/-- Ray-based piece for base `ω`, ray `R` based at `ω`, and finite vertices `V ⊆ R`. -/
def auxRayPiece (ω : PiLp 1 (fun _ : Fin 3 ↦ ℝ))
    (R V : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ)) :=
  {x | (∃ v₁ ∈ V, ∃ v₂ ∈ V, v₁ ≠ v₂ ∧ x ∈ segment ℝ v₁ v₂) ∨
       ((∃! v, v ∈ V) ∧ ∀ v ∈ V, x ∈ R ∧ v ∈ segment ℝ ω x)}

theorem auxRayPiece_def (ω : PiLp 1 (fun _ : Fin 3 ↦ ℝ))
    (R V : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))) : auxRayPiece ω R V =
      {x | (∃ v₁ ∈ V, ∃ v₂ ∈ V, v₁ ≠ v₂ ∧ x ∈ segment ℝ v₁ v₂) ∨
           ((∃! v, v ∈ V) ∧ ∀ v ∈ V, x ∈ R ∧ v ∈ segment ℝ ω x)} := by rfl

@[simp] theorem mem_auxRayPiece_iff {ω x : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    {R V : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))} : x ∈ auxRayPiece ω R V ↔
      (∃ v₁ ∈ V, ∃ v₂ ∈ V, v₁ ≠ v₂ ∧ x ∈ segment ℝ v₁ v₂) ∨
        ((∃! v, v ∈ V) ∧ ∀ v ∈ V, x ∈ R ∧ v ∈ segment ℝ ω x) := by rfl

private lemma closedRay_eq_of_mem_ne {ω u v : V3} (hv : v ∈ closedRay ω u) (hne : v ≠ ω) :
    closedRay ω u = closedRay ω (v - ω) := by
  obtain ⟨t, ht, rfl⟩ := hv; rw [show ω + t • u - ω = t • u by module,
    closedRay_smul_pos (lt_of_le_of_ne ht fun h0 ↦ hne (by simp [← h0]))]

private lemma mem_auxRayPiece_self {ω v : V3} {R V : Set V3} (hvR : v ∈ R) (hvV : v ∈ V) :
    v ∈ auxRayPiece ω R V := by
  rw [mem_auxRayPiece_iff]; by_cases hex : ∃ w ∈ V, w ≠ v
  · obtain ⟨w, hwV, hne⟩ := hex; exact Or.inl ⟨v, hvV, w, hwV, hne.symm, left_mem_segment ℝ v w⟩
  · push Not at hex
    exact Or.inr ⟨⟨v, hvV, hex⟩, fun w hw ↦ ⟨hvR, (hex w hw).symm ▸ right_mem_segment ℝ ω v⟩⟩

theorem auxRayPiece_eq_segment_of_two {ω : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    {R V : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))} {v₁ v₂ : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (hv1 : v₁ ∈ V) (hv2 : v₂ ∈ V) (hne : v₁ ≠ v₂) (hsub : V ⊆ {v₁, v₂}) :
    auxRayPiece ω R V = segment ℝ v₁ v₂ := by
  ext x; simp only [mem_auxRayPiece_iff]; constructor
  · rintro (⟨a, ha, b, hb, hab, hx⟩ | ⟨⟨_, _, huniq⟩, _⟩)
    · rcases hsub ha with rfl | rfl <;> rcases hsub hb with rfl | rfl <;>
        first | exact absurd rfl hab | exact hx | (rwa [segment_symm])
    · exact absurd ((huniq v₁ hv1).trans (huniq v₂ hv2).symm) hne
  · exact fun hx ↦ Or.inl ⟨v₁, hv1, v₂, hv2, hne, hx⟩

theorem auxRayPiece_eq_closedRay_of_singleton {ω v u : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    {V : Set (PiLp 1 (fun _ : Fin 3 ↦ ℝ))} (hV : V = {v}) (hvR : v ∈ closedRay ω u)
    (hvw : v ≠ ω) : auxRayPiece ω (closedRay ω u) V = closedRay v (v - ω) := by
  subst hV; obtain ⟨t₀, ht₀, hv_eq⟩ := hvR; ext x
  simp only [mem_auxRayPiece_iff, mem_singleton_iff]; constructor
  · rintro (⟨_, rfl, _, rfl, hab, _⟩ | ⟨_, hforall⟩)
    · exact absurd rfl hab
    · have hseg := (hforall v rfl).2; rw [segment_eq_image] at hseg
      obtain ⟨θ, ⟨hθ0, hθ1⟩, hθ_eq⟩ := hseg; dsimp only at hθ_eq
      have hθ_ne : θ ≠ 0 := fun h0 ↦ hvw (by simpa [h0] using hθ_eq.symm)
      refine ⟨(1 - θ) / θ, div_nonneg (sub_nonneg.mpr hθ1) hθ0, ?_⟩
      calc x = (1 / θ) • ((1 - θ) • ω + θ • x) - ((1 - θ) / θ) • ω := by
            rw [smul_add, smul_smul, smul_smul, one_div, inv_mul_cancel₀ hθ_ne, one_smul,
              show θ⁻¹ * (1 - θ) = (1 - θ) / θ by ring]; module
        _ = v + ((1 - θ) / θ) • (v - ω) := by
            rw [hθ_eq, show (1 / θ : ℝ) = 1 + (1 - θ) / θ by field_simp [hθ_ne]; ring]; module
  · rintro ⟨s, hs, rfl⟩; refine Or.inr ⟨⟨v, rfl, fun _ hw ↦ hw⟩, fun w hw ↦ ?_⟩; rw [hw]
    refine ⟨⟨(1 + s) * t₀, mul_nonneg (by linarith) ht₀,
      by rw [hv_eq, show ω + t₀ • u - ω = t₀ • u by module, smul_smul]; module⟩, ?_⟩
    rw [segment_eq_image]; have h1s : 1 + s ≠ 0 := by linarith
    refine ⟨1 / (1 + s), ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
    dsimp only; rw [show v + s • (v - ω) = (1 + s) • v - s • ω by module, one_sub_div h1s,
      add_sub_cancel_left, smul_sub, smul_smul, smul_smul, div_mul_cancel₀ _ h1s, one_smul,
      show (1 / (1 + s) : ℝ) * s = s / (1 + s) by ring]; module

private lemma coneLinearVal_nonhorizontalVertex_ne_zero {a A : V3} (hA : A ≠ 0) {κ : ℝ}
    (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a) {i : Fin 3} {s₁ : Bool}
    (hfin : IsFiniteVertex a A κ i s₁) : coneLinearVal A (nonhorizontalVertex a A κ i s₁) ≠ 0 := by
  rw [coneLinearVal_nonhorizontalVertex κ i s₁ hfin]
  exact div_ne_zero (mul_ne_zero ((isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdeg)
    (mul_ne_zero (signReal_ne_zero s₁) (div_pos ((planeMaxNorm_pos_iff A).mpr hA) hκ).ne')) hfin

private lemma vertex_ne_auxPoint {a A : V3} (hA : A ∈ planeAltParamSpace) {κ : ℝ} (hκ : 0 < κ)
    (hdeg : IsNondegenerateCone A a) {i j k : Fin 3} (hij : i ≠ j) {s s₁ : Bool}
    (hfin : IsFiniteAuxPoint a A i j s) (hv : IsFiniteVertex a A κ k s₁) :
    nonhorizontalVertex a A κ k s₁ ≠ auxPoint a A i j s := fun heq ↦
  coneLinearVal_nonhorizontalVertex_ne_zero (ne_zero_of_mem_planeAltParamSpace hA) hκ hdeg hv
    (heq ▸ (coneLinearVal_eq_zero_iff_mem_planeSliceLine
      (auxPoint_mem_slicingPlane hij s)).mpr (auxPoint_mem_planeSliceLine hA hij hfin))

private lemma exists_activeRay_of_isFiniteVertex {a A : V3} (ha2 : a 2 = 1)
    (hdeg : IsNondegenerateCone A a) {κ : ℝ} {i : Fin 3} (hact : IsActiveRefLine a i) {s₁ : Bool}
    (hfin : IsFiniteVertex a A κ i s₁) :
    ∃ d₁ : Bool, nonhorizontalVertex a A κ i s₁ ∈ activeRay a i d₁ := by
  let c := coneLinearVal A a / vertexDenom a A κ i s₁
  have hc : c ≠ 0 := div_ne_zero ((isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdeg) hfin
  refine ⟨decide (0 < c), ?_⟩
  rw [nonhorizontalVertex_def, mem_activeRay_iff_param_pos ha2 hact _ hc]
  rcases lt_or_gt_of_ne hc with h | h <;> simp [h, not_lt.mpr h.le]

private lemma coneLinearVal_vertex_pos_mul_sign' {a A : V3} (ha2 : a 2 = 1)
    (hdeg : IsNondegenerateCone A a) (κ : ℝ) {i : Fin 3} (hact : IsActiveRefLine a i)
    {s₁ d₁ : Bool} (hfin : IsFiniteVertex a A κ i s₁)
    (hray : nonhorizontalVertex a A κ i s₁ ∈ activeRay a i d₁) :
    ∃ t₁ : ℝ, 0 < t₁ ∧ coneLinearVal A a / vertexDenom a A κ i s₁ = t₁ * signReal d₁ ∧
      coneLinearVal A (nonhorizontalVertex a A κ i s₁) =
        (planeMaxNorm A / κ) * t₁ * (signReal s₁ * signReal d₁) := by
  have hD := (isNondegenerateCone_iff_coneLinearVal_ne_zero A a).mp hdeg
  refine ⟨(coneLinearVal A a / vertexDenom a A κ i s₁) * signReal d₁,
    (mem_activeRay_iff_param_pos ha2 hact d₁ (div_ne_zero hD hfin)).mp hray,
    by rw [mul_assoc, signReal_mul_self, mul_one], ?_⟩
  rw [coneLinearVal_nonhorizontalVertex κ i s₁ hfin,
    show coneLinearVal A a * (signReal s₁ * (planeMaxNorm A / κ)) / vertexDenom a A κ i s₁ =
      (coneLinearVal A a / vertexDenom a A κ i s₁) * (signReal d₁ * signReal d₁) *
        (signReal s₁ * (planeMaxNorm A / κ)) by rw [signReal_mul_self, mul_one]; ring]; ring

private lemma auxPointDenom_zero_iff_signed_lin_eq' {a A : V3} {i j : Fin 3} (hij : i ≠ j)
    {s s₁ s₂ : Bool} (hs : auxSameParity i j s = (s₁ == s₂)) : auxPointDenom a A i j s = 0 ↔
      signReal s₁ * coneLinearVal A (refDirection a i) =
        signReal s₂ * coneLinearVal A (refDirection a j) := by
  wlog hlt : i < j generalizing i j s₁ s₂
  · have hs' : auxSameParity j i s = (s₂ == s₁) := by rw [auxSameParity_comm, hs, Bool.beq_comm]
    rw [auxPointDenom_comm, this hij.symm hs' (lt_of_le_of_ne (not_lt.mp hlt) hij.symm), eq_comm]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hlt hs ⊢
  all_goals try exact absurd hlt (by decide)
  all_goals
    simp only [auxSameParity_zero_one, auxSameParity_zero_two, auxSameParity_one_two,
      auxPointDenom_zero_one, auxPointDenom_zero_two, auxPointDenom_one_two, auxPoint01Denom_def,
      auxPoint02Denom_def, auxPoint12Denom_def, coneLinearVal_refDirection] at hs ⊢
    cases s₁ <;> cases s₂ <;> cases s <;> first | exact absurd hs (by decide) |
      (simp only [signReal_true, signReal_false]; constructor <;> intro h <;> linarith)

private lemma isInfiniteVertex_iff_signed_lin_eq {a A : V3} {κ : ℝ} {i : Fin 3} {s₁ : Bool} :
    IsInfiniteVertex a A κ i s₁ ↔
      signReal s₁ * coneLinearVal A (refDirection a i) = planeMaxNorm A / κ := by
  rw [isInfiniteVertex_def, vertexDenom_def]; have hs := signReal_mul_self s₁
  constructor <;> intro h <;> have h1 := congrArg (fun t ↦ signReal s₁ * t) h
  · linear_combination -h1 + (planeMaxNorm A / κ) * hs
  · linear_combination -h1 + coneLinearVal A (refDirection a i) * hs

private lemma areAdjacentRays_of_isActiveAuxPoint {a : V3} (ha2 : a 2 = 1) {i j : Fin 3}
    {s d₁ d₂ : Bool} (hact : IsActiveAuxPoint a i j s) (hs : auxSameParity i j s = (d₁ == d₂)) :
    AreAdjacentRays a i d₁ j d₂ := by
  obtain ⟨hij, hi, hj, e₁, e₂, hadj_e, he⟩ := (isActiveAuxPoint_iff a i j s).mp hact
  by_cases hex : ∃ k : Fin 3, HasActiveDistCoord a k
  · obtain ⟨k, hk⟩ := hex; have hik := (isActiveRefLine_of_hasActiveDistCoord ha2 hk i).mp hi
    have hjk := (isActiveRefLine_of_hasActiveDistCoord ha2 hk j).mp hj
    refine ⟨hi, hj, hij.ne, fun i₃ hi₃ _ _ _ _ _ _ _ ↦ ?_⟩
    have h3k := (isActiveRefLine_of_hasActiveDistCoord ha2 hk i₃).mp hi₃
    fin_cases k <;> fin_cases i <;> fin_cases j <;> fin_cases i₃ <;> simp_all
  · push Not at hex
    have hinter := (not_hasActiveDistCoord_iff (fun hz ↦ by simp [hz] at ha2)).mp hex
    have hsb : ∀ x y : Bool, signReal (x == y) = signReal x * signReal y :=
      fun x y ↦ by cases x <;> cases y <;> norm_num
    have hsig : signReal d₁ * signReal d₂ = signReal e₁ * signReal e₂ := by
      rw [← hsb, ← hsb, ← hs, ← he]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij hadj_e ⊢
    all_goals try exact absurd hij (by decide)
    · rw [areAdjacentRays_intermediate_zero_one ha2 hinter] at hadj_e ⊢
      rw [show (signReal d₁ * a 0) * (signReal d₂ * a 1) =
        a 0 * a 1 * (signReal d₁ * signReal d₂) by ring, hsig]
      convert hadj_e using 1; ring
    · rw [areAdjacentRays_intermediate_zero_two ha2 hinter] at hadj_e ⊢
      rw [show (signReal d₁ * a 0) * signReal d₂ =
        a 0 * (signReal d₁ * signReal d₂) by ring, hsig]
      convert hadj_e using 1; ring
    · rw [areAdjacentRays_intermediate_one_two ha2 hinter] at hadj_e ⊢
      rw [show (signReal d₁ * a 1) * signReal d₂ =
        a 1 * (signReal d₁ * signReal d₂) by ring, hsig]
      convert hadj_e using 1; ring

private lemma not_mem_closedRay_of_opp_sign {A ω v₁ v₂ : V3} (hLω : coneLinearVal A ω = 0)
    (hopp : coneLinearVal A v₁ * coneLinearVal A v₂ < 0) : v₂ ∉ closedRay ω (v₁ - ω) := by
  rintro ⟨t, _, h⟩; have hLv2 : coneLinearVal A v₂ = t * coneLinearVal A v₁ := by
    rw [h, coneLinearVal_add, coneLinearVal_smul, show v₁ - ω = v₁ + (-1 : ℝ) • ω by module,
      coneLinearVal_add, coneLinearVal_smul, hLω]; ring
  rw [hLv2] at hopp; nlinarith [sq_nonneg (coneLinearVal A v₁)]

private lemma auxRayVertices_eq_sing {a A : V3} {κ : ℝ} {i j : Fin 3} {s₁ s₂ : Bool} {R : Set V3}
    (hf : IsFiniteVertex a A κ i s₁) (hvR : nonhorizontalVertex a A κ i s₁ ∈ R)
    (hno : ¬ (IsFiniteVertex a A κ j s₂ ∧ nonhorizontalVertex a A κ j s₂ ∈ R)) :
    auxRayVertices a A κ i s₁ j s₂ R = {nonhorizontalVertex a A κ i s₁} := by
  ext w; simp only [mem_auxRayVertices_iff, mem_singleton_iff]; constructor
  · rintro ⟨hw, ⟨_, h⟩ | ⟨hf2, h⟩⟩
    · exact h
    · exact absurd ⟨hf2, h ▸ hw⟩ hno
  · rintro rfl; exact ⟨hvR, Or.inl ⟨hf, rfl⟩⟩

private noncomputable abbrev auxPairRayUnion (a A : V3) (κ : ℝ) (i : Fin 3) (s₁ : Bool)
    (j : Fin 3) (s₂ : Bool) (s : Bool) :=
  ⋃ (u : V3) (_ : u ≠ 0)
    (_ : (auxRayVertices a A κ i s₁ j s₂ (closedRay (auxPoint a A i j s) u)).Nonempty),
    auxRayPiece (auxPoint a A i j s) (closedRay (auxPoint a A i j s) u)
      (auxRayVertices a A κ i s₁ j s₂ (closedRay (auxPoint a A i j s) u))

theorem auxRayUnion_eq_segment_of_adjacentVertices {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hA : A ∈ planeAltParamSpace) {κ : ℝ} (hκ : 0 < κ)
    (hdeg : IsNondegenerateCone A a) {i j : Fin 3} {s : Bool} (hact : IsActiveAuxPoint a i j s)
    {s₁ s₂ : Bool} (hs : auxSameParity i j s = (s₁ == s₂)) (hfin : IsFiniteAuxPoint a A i j s)
    (hadj : AreAdjacentVertices a A κ i s₁ j s₂) :
    (⋃ (u : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (_ : u ≠ 0)
        (_ : (auxRayVertices a A κ i s₁ j s₂ (closedRay (auxPoint a A i j s) u)).Nonempty),
      auxRayPiece (auxPoint a A i j s) (closedRay (auxPoint a A i j s) u)
        (auxRayVertices a A κ i s₁ j s₂ (closedRay (auxPoint a A i j s) u))) =
      segment ℝ (nonhorizontalVertex a A κ i s₁) (nonhorizontalVertex a A κ j s₂) := by
  have hact' := (isActiveAuxPoint_iff a i j s).mp hact; have hij := hact'.1.ne
  let ω := auxPoint a A i j s; let v₁ := nonhorizontalVertex a A κ i s₁
  let v₂ := nonhorizontalVertex a A κ j s₂
  have hv1ω := vertex_ne_auxPoint hA hκ hdeg hij hfin hadj.1
  have hv2ω := vertex_ne_auxPoint hA hκ hdeg hij hfin hadj.2.1
  have hv12 := nonhorizontalVertex_ne_of_isActiveRefLine
    ha2 hdeg hact'.2.1 hact'.2.2.1 hij (s₂ := s₂) hadj.1
  obtain ⟨hray_eq, _, hv2_in⟩ :=
    sameRay_auxPoint_of_adjacentVertices ha2 hA hκ hdeg hij hs hfin hadj
  have hsub : ∀ R, auxRayVertices a A κ i s₁ j s₂ R ⊆ {v₁, v₂} := by
    rintro R w ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> simp [v₁, v₂]
  have hv1R : v₁ ∈ closedRay ω (v₁ - ω) := ⟨1, zero_le_one, by simp⟩
  have hV1 : v₁ ∈ auxRayVertices a A κ i s₁ j s₂ (closedRay ω (v₁ - ω)) :=
    mem_auxRayVertices_iff.mpr ⟨hv1R, Or.inl ⟨hadj.1, rfl⟩⟩
  have hV2 : v₂ ∈ auxRayVertices a A κ i s₁ j s₂ (closedRay ω (v₁ - ω)) :=
    mem_auxRayVertices_iff.mpr ⟨hv2_in, Or.inr ⟨hadj.2.1, rfl⟩⟩
  ext x; simp only [mem_iUnion]; constructor
  · rintro ⟨u, _, ⟨v, hv⟩, hx⟩; rw [mem_auxRayVertices_iff] at hv
    have hR : closedRay ω u = closedRay ω (v₁ - ω) := by
      rcases hv.2 with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact closedRay_eq_of_mem_ne hv.1 hv1ω
      · exact (closedRay_eq_of_mem_ne hv.1 hv2ω).trans hray_eq.symm
    rwa [hR, auxRayPiece_eq_segment_of_two hV1 hV2 hv12 (hsub _)] at hx
  · intro hx; refine ⟨v₁ - ω, sub_ne_zero.mpr hv1ω, ⟨v₁, hV1⟩, ?_⟩
    rwa [auxRayPiece_eq_segment_of_two hV1 hV2 hv12 (hsub _)]

theorem auxRayUnion_eq_complementaryRays_of_antiAdjacentVertices
    {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1) (hA : A ∈ planeAltParamSpace)
    {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a) {i j : Fin 3} {s : Bool}
    (hact : IsActiveAuxPoint a i j s) {s₁ s₂ : Bool} (hs : auxSameParity i j s = (s₁ == s₂))
    (hfin : IsFiniteAuxPoint a A i j s) (hanti : AreAntiAdjacentVertices a A κ i s₁ j s₂) :
    (⋃ (u : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (_ : u ≠ 0)
        (_ : (auxRayVertices a A κ i s₁ j s₂ (closedRay (auxPoint a A i j s) u)).Nonempty),
      auxRayPiece (auxPoint a A i j s) (closedRay (auxPoint a A i j s) u)
        (auxRayVertices a A κ i s₁ j s₂ (closedRay (auxPoint a A i j s) u))) =
      complementaryRays (nonhorizontalVertex a A κ i s₁) (nonhorizontalVertex a A κ j s₂) := by
  have hij := ((isActiveAuxPoint_iff a i j s).mp hact).1.ne; let ω := auxPoint a A i j s
  let v₁ := nonhorizontalVertex a A κ i s₁; let v₂ := nonhorizontalVertex a A κ j s₂
  have hLω := (coneLinearVal_eq_zero_iff_mem_planeSliceLine
    (auxPoint_mem_slicingPlane hij s)).mpr (auxPoint_mem_planeSliceLine hA hij hfin)
  have hv1ω := vertex_ne_auxPoint hA hκ hdeg hij hfin hanti.1
  have hv2ω := vertex_ne_auxPoint hA hκ hdeg hij hfin hanti.2.1
  have hv1R : v₁ ∈ closedRay ω (v₁ - ω) := ⟨1, zero_le_one, by simp⟩
  have hv2R : v₂ ∈ closedRay ω (v₂ - ω) := ⟨1, zero_le_one, by simp⟩
  have hV1 := auxRayVertices_eq_sing hanti.1 hv1R
    (fun h ↦ not_mem_closedRay_of_opp_sign hLω hanti.2.2.1 h.2)
  have hV2 : auxRayVertices a A κ i s₁ j s₂ (closedRay ω (v₂ - ω)) = {v₂} := by
    rw [auxRayVertices_symm]; exact auxRayVertices_eq_sing hanti.2.1 hv2R
      (fun h ↦ not_mem_closedRay_of_opp_sign hLω (by rw [mul_comm]; exact hanti.2.2.1) h.2)
  have hcomp := (complementaryRays_eq_union_auxPoint_rays ha2 hA hdeg hij hs hfin hanti).2
  ext x; simp only [mem_iUnion]; constructor
  · rintro ⟨u, _, ⟨v, hv⟩, hx⟩; rw [mem_auxRayVertices_iff] at hv; rw [← hcomp, mem_union]
    rcases hv.2 with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rw [closedRay_eq_of_mem_ne hv.1 hv1ω, hV1,
        auxRayPiece_eq_closedRay_of_singleton rfl hv1R hv1ω] at hx; exact Or.inl hx
    · rw [closedRay_eq_of_mem_ne hv.1 hv2ω, hV2,
        auxRayPiece_eq_closedRay_of_singleton rfl hv2R hv2ω] at hx; exact Or.inr hx
  · intro hx; rw [← hcomp, mem_union] at hx; rcases hx with hx1 | hx2
    · refine ⟨v₁ - ω, sub_ne_zero.mpr hv1ω,
        ⟨v₁, mem_auxRayVertices_iff.mpr ⟨hv1R, Or.inl ⟨hanti.1, rfl⟩⟩⟩, ?_⟩
      rwa [hV1, auxRayPiece_eq_closedRay_of_singleton rfl hv1R hv1ω]
    · refine ⟨v₂ - ω, sub_ne_zero.mpr hv2ω,
        ⟨v₂, mem_auxRayVertices_iff.mpr ⟨hv2R, Or.inr ⟨hanti.2.1, rfl⟩⟩⟩, ?_⟩
      rwa [hV2, auxRayPiece_eq_closedRay_of_singleton rfl hv2R hv2ω]

theorem auxRayUnion_eq_closedRay_of_adjacentToInfVertex {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hA : A ∈ planeAltParamSpace) {κ : ℝ} (hκ : 0 < κ)
    (hdeg : IsNondegenerateCone A a) {i j : Fin 3} (hij : i ≠ j) {s s₁ s₂ d₁ d₂ : Bool}
    (hs : auxSameParity i j s = (s₁ == s₂)) (hfin : IsFiniteAuxPoint a A i j s)
    (hadj : AreAdjacentToInfVertex a A κ i s₁ d₁ j d₂) (hinf2 : IsInfiniteVertex a A κ j s₂) :
    (⋃ (u : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (_ : u ≠ 0)
        (_ : (auxRayVertices a A κ i s₁ j s₂ (closedRay (auxPoint a A i j s) u)).Nonempty),
      auxRayPiece (auxPoint a A i j s) (closedRay (auxPoint a A i j s) u)
        (auxRayVertices a A κ i s₁ j s₂ (closedRay (auxPoint a A i j s) u))) =
      closedRay (nonhorizontalVertex a A κ i s₁) (signReal d₂ • refDirection a j) := by
  let ω := auxPoint a A i j s; let v₁ := nonhorizontalVertex a A κ i s₁
  have hv1ω := vertex_ne_auxPoint hA hκ hdeg hij hfin hadj.1
  have hv1R : v₁ ∈ closedRay ω (v₁ - ω) := ⟨1, zero_le_one, by simp⟩
  have hV_sing : ∀ R, v₁ ∈ R → auxRayVertices a A κ i s₁ j s₂ R = {v₁} := fun R hvR ↦
    auxRayVertices_eq_sing hadj.1 hvR (fun h ↦ h.1 hinf2)
  have hray_eq := closedRay_auxPoint_eq_of_adjacentToInfVertex ha2 hA hκ hdeg hs hfin hadj hinf2
  ext x; simp only [mem_iUnion]; constructor
  · rintro ⟨u, _, ⟨v, hv⟩, hx⟩; rw [mem_auxRayVertices_iff] at hv
    rcases hv.2 with ⟨_, rfl⟩ | ⟨hf2, _⟩
    · rwa [closedRay_eq_of_mem_ne hv.1 hv1ω, hV_sing _ hv1R,
        auxRayPiece_eq_closedRay_of_singleton rfl hv1R hv1ω, hray_eq] at hx
    · exact absurd hf2 (not_not.mpr hinf2)
  · intro hx; refine ⟨v₁ - ω, sub_ne_zero.mpr hv1ω,
      ⟨v₁, mem_auxRayVertices_iff.mpr ⟨hv1R, Or.inl ⟨hadj.1, rfl⟩⟩⟩, ?_⟩
    rwa [hV_sing _ hv1R, auxRayPiece_eq_closedRay_of_singleton rfl hv1R hv1ω, hray_eq]

private noncomputable abbrev finAuxUnion (a A : V3) (κ : ℝ) :=
  ⋃ (i : Fin 3) (j : Fin 3) (s : Bool) (_ : IsActiveAuxPoint a i j s)
    (_ : IsFiniteAuxPoint a A i j s) (s₁ : Bool) (s₂ : Bool)
    (_ : auxSameParity i j s = (s₁ == s₂)), auxPairRayUnion a A κ i s₁ j s₂ s

private noncomputable abbrev infAuxUnion (a A : V3) (κ : ℝ) :=
  ⋃ (i : Fin 3) (j : Fin 3) (s : Bool) (_ : IsActiveAuxPoint a i j s)
    (_ : IsInfiniteAuxPoint a A i j s) (s₁ : Bool) (s₂ : Bool)
    (_ : auxSameParity i j s = (s₁ == s₂)) (_ : IsFiniteVertex a A κ i s₁)
    (_ : IsFiniteVertex a A κ j s₂),
    segment ℝ (nonhorizontalVertex a A κ i s₁) (nonhorizontalVertex a A κ j s₂)

private lemma coneLinearVal_inf_dir' {a A : V3} {κ : ℝ} {j : Fin 3} {s₂ d₂ : Bool}
    (hinf2 : IsInfiniteVertex a A κ j s₂) : coneLinearVal A (signReal d₂ • refDirection a j) =
      signReal d₂ * signReal s₂ * (planeMaxNorm A / κ) := by
  rw [coneLinearVal_smul]
  have hmul := congrArg (fun z ↦ signReal s₂ * z) (isInfiniteVertex_iff_signed_lin_eq.mp hinf2)
  have hcj : coneLinearVal A (refDirection a j) = signReal s₂ * (planeMaxNorm A / κ) := by
    linear_combination hmul - coneLinearVal A (refDirection a j) * signReal_mul_self s₂
  rw [hcj]; ring

private lemma sign_beq_of_activeRay_prod {a A : V3} (ha2 : a 2 = 1) (hA : A ∈ planeAltParamSpace)
    {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a) {i j : Fin 3} (hi : IsActiveRefLine a i)
    (hj : IsActiveRefLine a j) {s₁ s₂ d₁ d₂ : Bool} (hf1 : IsFiniteVertex a A κ i s₁)
    (hf2 : IsFiniteVertex a A κ j s₂) (hd1 : nonhorizontalVertex a A κ i s₁ ∈ activeRay a i d₁)
    (hd2 : nonhorizontalVertex a A κ j s₂ ∈ activeRay a j d₂) :
    (SameSideOfSlicePlane A (nonhorizontalVertex a A κ i s₁) (nonhorizontalVertex a A κ j s₂) →
        (s₁ == s₂) = (d₁ == d₂)) ∧ (OppositeSidesOfSlicePlane A
      (nonhorizontalVertex a A κ i s₁) (nonhorizontalVertex a A κ j s₂) →
      (s₁ == s₂) = (d₁ == !d₂)) := by
  obtain ⟨t₁, ht1, _, hLv1⟩ := coneLinearVal_vertex_pos_mul_sign' ha2 hdeg κ hi hf1 hd1
  obtain ⟨t₂, ht2, _, hLv2⟩ := coneLinearVal_vertex_pos_mul_sign' ha2 hdeg κ hj hf2 hd2
  have hq : 0 < planeMaxNorm A / κ :=
    div_pos ((planeMaxNorm_pos_iff A).mpr (ne_zero_of_mem_planeAltParamSpace hA)) hκ
  constructor <;> intro h <;>
    [rw [sameSideOfSlicePlane_def, hLv1, hLv2] at h;
     rw [oppositeSidesOfSlicePlane_def, hLv1, hLv2] at h] <;>
    (cases s₁ <;> cases s₂ <;> cases d₁ <;> cases d₂ <;>
      simp only [signReal_true, signReal_false] at h ⊢ <;>
      first | rfl | nlinarith [mul_pos (sq_pos_of_ne_zero hq.ne') (mul_pos ht1 ht2)])

private lemma disjoint_closedRay_planeSliceLine_iff_pos_prod {A v u : V3} (hvS : v ∈ slicingPlane)
    (hu2 : u 2 = 0) (hLv : coneLinearVal A v ≠ 0) (hLu : coneLinearVal A u ≠ 0) :
    Disjoint (closedRay v u) (planeSliceLine A) ↔ 0 < coneLinearVal A v * coneLinearVal A u := by
  have hS : ∀ r : ℝ, v + r • u ∈ slicingPlane := fun r ↦ by
    rw [mem_slicingPlane_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu2, mul_zero,
      add_zero]; exact mem_slicingPlane_iff.mp hvS
  rw [Set.disjoint_left]; constructor
  · intro hdisj; by_contra hle; push Not at hle
    have hneg := lt_of_le_of_ne hle (mul_ne_zero hLv hLu)
    let r0 := -coneLinearVal A v / coneLinearVal A u
    have hr0 : 0 ≤ r0 := div_nonneg_iff.mpr (by
      rcases mul_neg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        [exact Or.inr ⟨neg_nonpos.mpr h1.le, h2.le⟩; exact Or.inl ⟨neg_nonneg.mpr h1.le, h2.le⟩])
    exact hdisj ⟨r0, hr0, rfl⟩ ((coneLinearVal_eq_zero_iff_mem_planeSliceLine (hS r0)).mp
      (by rw [coneLinearVal_add, coneLinearVal_smul]; dsimp [r0]; field_simp [hLu]; ring))
  · rintro hpos x ⟨r, _, rfl⟩ hxP
    have hxL := (coneLinearVal_eq_zero_iff_mem_planeSliceLine (hS r)).mpr hxP
    rw [coneLinearVal_add, coneLinearVal_smul] at hxL
    rcases mul_pos_iff.mp hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith

private lemma prod_vertex_inf_dir {a A : V3} (ha2 : a 2 = 1) (hA : A ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (hdeg : IsNondegenerateCone A a) {i j : Fin 3} (hi : IsActiveRefLine a i) {s₁ s₂ d₁ d₂ : Bool}
    (hf1 : IsFiniteVertex a A κ i s₁) (hd1 : nonhorizontalVertex a A κ i s₁ ∈ activeRay a i d₁)
    (hinf2 : IsInfiniteVertex a A κ j s₂) : Disjoint (closedRay (nonhorizontalVertex a A κ i s₁)
      (signReal d₂ • refDirection a j)) (planeSliceLine A) ↔
      0 < signReal s₁ * signReal d₁ * (signReal d₂ * signReal s₂) := by
  have hq : 0 < planeMaxNorm A / κ := div_pos ((planeMaxNorm_pos_iff A).mpr hA) hκ
  obtain ⟨t₁, ht1, _, hLv1⟩ := coneLinearVal_vertex_pos_mul_sign' ha2 hdeg κ hi hf1 hd1
  have hLu2 := coneLinearVal_inf_dir' (d₂ := d₂) hinf2
  have hLu2_ne : coneLinearVal A (signReal d₂ • refDirection a j) ≠ 0 := by
    rw [hLu2]; exact mul_ne_zero (mul_ne_zero (signReal_ne_zero d₂) (signReal_ne_zero s₂)) hq.ne'
  rw [disjoint_closedRay_planeSliceLine_iff_pos_prod
    (nonhorizontalVertex_mem_slicingPlane ha2 κ i s₁) (by simp [refDirection_apply_two])
    (coneLinearVal_nonhorizontalVertex_ne_zero hA hκ hdeg hf1) hLu2_ne, hLv1, hLu2]
  have hmul : (planeMaxNorm A / κ) * t₁ * (signReal s₁ * signReal d₁) *
      (signReal d₂ * signReal s₂ * (planeMaxNorm A / κ)) =
      (planeMaxNorm A / κ) ^ 2 * t₁ * (signReal s₁ * signReal d₁ * (signReal d₂ * signReal s₂)) :=
    by ring
  rw [hmul, mul_pos_iff_of_pos_left (mul_pos (sq_pos_of_ne_zero hq.ne') ht1)]

private lemma adjacentToInf_of_finite_infinite_pair {a A : V3} (ha2 : a 2 = 1)
    (hA : A ∈ planeAltParamSpace) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a)
    {i j : Fin 3} (hi : IsActiveRefLine a i) {s s₁ s₂ : Bool}
    (hs : auxSameParity i j s = (s₁ == s₂))
    (hadj_fn : ∀ d₁ d₂, auxSameParity i j s = (d₁ == d₂) → AreAdjacentRays a i d₁ j d₂)
    (hf1 : IsFiniteVertex a A κ i s₁) (hinf2 : IsInfiniteVertex a A κ j s₂) :
    ∃ d₁ d₂ : Bool, AreAdjacentToInfVertex a A κ i s₁ d₁ j d₂ := by
  obtain ⟨d₁, hd₁⟩ := exists_activeRay_of_isFiniteVertex ha2 hdeg hi hf1
  let d₂ : Bool := if s₁ == s₂ then d₁ else !d₁
  have hbeq : (s₁ == s₂) = (d₁ == d₂) := by cases s₁ <;> cases s₂ <;> cases d₁ <;> simp [d₂]
  refine ⟨d₁, d₂, hf1, ⟨s₂, hinf2⟩, hadj_fn d₁ d₂ (hs.trans hbeq), hd₁,
    (prod_vertex_inf_dir ha2 (ne_zero_of_mem_planeAltParamSpace hA) hκ hdeg hi hf1 hd₁
      hinf2).mpr (by cases s₁ <;> cases s₂ <;> cases d₁ <;> simp [d₂])⟩

/-- Infinite auxiliary point modification (`taxicab-conic-sections.tex:883`): if an active
auxiliary point `(i, j, s)` lies at infinity, then for every parity-compatible `(s₁, s₂)`,
either both `v^{i s₁}` and `v^{j s₂}` lie at infinity (`vertexLine = ∅`), or both are finite
and adjacent, so the conic-section piece is `segment ℝ v^{i s₁} v^{j s₂}`. -/
theorem infiniteAuxPoint_dichotomy {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)} (ha2 : a 2 = 1)
    (hA : A ∈ planeAltParamSpace) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a)
    {i j : Fin 3} {s : Bool} (hact : IsActiveAuxPoint a i j s)
    (hinf : IsInfiniteAuxPoint a A i j s) {s₁ s₂ : Bool}
    (hs : auxSameParity i j s = (s₁ == s₂)) :
    (IsInfiniteVertex a A κ i s₁ ∧ IsInfiniteVertex a A κ j s₂ ∧
        vertexLine a A κ i s₁ j s₂ = ∅) ∨ (AreAdjacentVertices a A κ i s₁ j s₂ ∧
        segment ℝ (nonhorizontalVertex a A κ i s₁) (nonhorizontalVertex a A κ j s₂) ⊆
          taxicabCone a A κ ∩ slicingPlane) := by
  have hact' := (isActiveAuxPoint_iff a i j s).mp hact; have hij := hact'.1.ne
  have hlin_eq := (auxPointDenom_zero_iff_signed_lin_eq' hij hs).mp
    ((isInfiniteAuxPoint_iff a A i j s).mp hinf)
  have hinf_iff : IsInfiniteVertex a A κ i s₁ ↔ IsInfiniteVertex a A κ j s₂ := by
    rw [isInfiniteVertex_iff_signed_lin_eq, isInfiniteVertex_iff_signed_lin_eq, hlin_eq]
  by_cases hf1 : IsFiniteVertex a A κ i s₁
  · have hf2 : IsFiniteVertex a A κ j s₂ := fun hinf2 ↦ hf1 (hinf_iff.mpr hinf2)
    have hAne := ne_zero_of_mem_planeAltParamSpace hA
    have hdisj := disjoint_vertexLine_planeSliceLine_of_isInfiniteAuxPoint hAne hκ hdeg hij hs hinf
    rw [vertexLine_eq_affineSpan ha2 hdeg κ hf1 hf2] at hdisj
    let v₁ := nonhorizontalVertex a A κ i s₁; let v₂ := nonhorizontalVertex a A κ j s₂
    have hseg_sub : segment ℝ v₁ v₂ ⊆ (affineSpan ℝ {v₁, v₂} : Set _) := by
      rw [segment_eq_image]; rintro z ⟨θ, _, rfl⟩; dsimp only
      rw [SetLike.mem_coe, ← AffineMap.lineMap_apply_module]
      exact AffineMap.lineMap_mem_affineSpan_pair θ v₁ v₂
    have hvP : ∀ {k sk}, IsFiniteVertex a A κ k sk →
        nonhorizontalVertex a A κ k sk ∉ planeSliceLine A := fun hfk hv ↦
      coneLinearVal_nonhorizontalVertex_ne_zero hAne hκ hdeg hfk
        ((coneLinearVal_eq_zero_iff_mem_planeSliceLine hv.2).mpr hv)
    have hsame := (sameSideOfSlicePlane_iff_segment_disjoint
      (nonhorizontalVertex_mem_slicingPlane ha2 κ i s₁)
      (nonhorizontalVertex_mem_slicingPlane ha2 κ j s₂) (hvP hf1) (hvP hf2)).mpr
      (hdisj.mono_left hseg_sub)
    obtain ⟨d₁, hd₁⟩ := exists_activeRay_of_isFiniteVertex ha2 hdeg hact'.2.1 hf1
    obtain ⟨d₂, hd₂⟩ := exists_activeRay_of_isFiniteVertex ha2 hdeg hact'.2.2.1 hf2
    have hsame_b := (sign_beq_of_activeRay_prod ha2 hA hκ hdeg hact'.2.1 hact'.2.2.1
      hf1 hf2 hd₁ hd₂).1 hsame
    have hadj : AreAdjacentVertices a A κ i s₁ j s₂ := ⟨hf1, hf2, hsame, d₁, d₂,
      areAdjacentRays_of_isActiveAuxPoint ha2 hact (hs.trans hsame_b), hd₁, hd₂⟩
    refine Or.inr ⟨hadj, fun x hx ↦ ?_⟩
    rw [taxicabCone_inter_slicingPlane_eq ha2 hAne hκ hdeg]; simp only [mem_union, mem_ofPred_eq,
      mem_iUnion]; exact Or.inl (Or.inl (Or.inr ⟨((i, s₁), (j, s₂)), hadj, hx⟩))
  · have hinf1 : IsInfiniteVertex a A κ i s₁ := not_not.mp hf1
    exact Or.inl ⟨hinf1, hinf_iff.mp hinf1,
      vertexLine_eq_empty_of_both_inf hdeg κ hinf1 (hinf_iff.mp hinf1)⟩

private lemma finiteAuxPoint_rayPiece_mem {a A : V3} (ha2 : a 2 = 1) (hA : A ∈ planeAltParamSpace)
    {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a) {i j : Fin 3} {s : Bool}
    (hact : IsActiveAuxPoint a i j s) {s₁ s₂ : Bool} (hs : auxSameParity i j s = (s₁ == s₂))
    (hfin : IsFiniteAuxPoint a A i j s) {u x : V3} (hu : u ≠ 0)
    (hne : (auxRayVertices a A κ i s₁ j s₂ (closedRay (auxPoint a A i j s) u)).Nonempty)
    (hx : x ∈ auxRayPiece (auxPoint a A i j s) (closedRay (auxPoint a A i j s) u)
      (auxRayVertices a A κ i s₁ j s₂ (closedRay (auxPoint a A i j s) u))) :
    x ∈ taxicabCone a A κ ∩ slicingPlane := by
  have hAne := ne_zero_of_mem_planeAltParamSpace hA
  have hact' := (isActiveAuxPoint_iff a i j s).mp hact; have hij := hact'.1.ne
  have hmem : x ∈ auxPairRayUnion a A κ i s₁ j s₂ s :=
    mem_iUnion.mpr ⟨u, mem_iUnion.mpr ⟨hu, mem_iUnion.mpr ⟨hne, hx⟩⟩⟩
  dsimp only [auxPairRayUnion] at hmem
  rw [taxicabCone_inter_slicingPlane_eq ha2 hAne hκ hdeg]
  simp only [mem_union, mem_ofPred_eq, mem_iUnion]
  by_cases hf1 : IsFiniteVertex a A κ i s₁ <;> by_cases hf2 : IsFiniteVertex a A κ j s₂
  · obtain ⟨d₁, hd₁⟩ := exists_activeRay_of_isFiniteVertex ha2 hdeg hact'.2.1 hf1
    obtain ⟨d₂, hd₂⟩ := exists_activeRay_of_isFiniteVertex ha2 hdeg hact'.2.2.1 hf2
    have hsb := sign_beq_of_activeRay_prod ha2 hA hκ hdeg hact'.2.1 hact'.2.2.1 hf1 hf2 hd₁ hd₂
    by_cases hsame : SameSideOfSlicePlane A (nonhorizontalVertex a A κ i s₁)
        (nonhorizontalVertex a A κ j s₂)
    · have hadj : AreAdjacentVertices a A κ i s₁ j s₂ := ⟨hf1, hf2, hsame, d₁, d₂,
        areAdjacentRays_of_isActiveAuxPoint ha2 hact (hs.trans (hsb.1 hsame)), hd₁, hd₂⟩
      rw [auxRayUnion_eq_segment_of_adjacentVertices ha2 hA hκ hdeg hact hs hfin hadj] at hmem
      exact Or.inl (Or.inl (Or.inr ⟨((i, s₁), (j, s₂)), hadj, hmem⟩))
    · have hopp : OppositeSidesOfSlicePlane A (nonhorizontalVertex a A κ i s₁)
          (nonhorizontalVertex a A κ j s₂) := lt_of_le_of_ne (not_lt.mp hsame)
        (mul_ne_zero (coneLinearVal_nonhorizontalVertex_ne_zero hAne hκ hdeg hf1)
          (coneLinearVal_nonhorizontalVertex_ne_zero hAne hκ hdeg hf2))
      have hanti : AreAntiAdjacentVertices a A κ i s₁ j s₂ := ⟨hf1, hf2, hopp, d₁, d₂,
        areAdjacentRays_of_isActiveAuxPoint ha2 hact (hs.trans (hsb.2 hopp)), hd₁, hd₂⟩
      rw [auxRayUnion_eq_complementaryRays_of_antiAdjacentVertices ha2 hA hκ hdeg hact hs hfin
        hanti] at hmem; exact Or.inl (Or.inr ⟨((i, s₁), (j, s₂)), hanti, hmem⟩)
  · have hinf2 : IsInfiniteVertex a A κ j s₂ := not_not.mp hf2
    obtain ⟨d₁, d₂, hadj_inf⟩ := adjacentToInf_of_finite_infinite_pair ha2 hA hκ hdeg hact'.2.1 hs
      (fun _ _ h ↦ areAdjacentRays_of_isActiveAuxPoint ha2 hact h) hf1 hinf2
    rw [auxRayUnion_eq_closedRay_of_adjacentToInfVertex ha2 hA hκ hdeg hij hs hfin hadj_inf
      hinf2] at hmem; exact Or.inr ⟨((i, s₁, d₁), (j, d₂)), hadj_inf, hmem⟩
  · have hinf1 : IsInfiniteVertex a A κ i s₁ := not_not.mp hf1
    have hs' : auxSameParity j i s = (s₂ == s₁) := by rw [auxSameParity_comm, hs, Bool.beq_comm]
    have hfin' : IsFiniteAuxPoint a A j i s := by
      rw [isFiniteAuxPoint_iff, auxPointDenom_comm]; exact (isFiniteAuxPoint_iff _ _ _ _ _).mp hfin
    obtain ⟨d₁, d₂, hadj_inf⟩ := adjacentToInf_of_finite_infinite_pair ha2 hA hκ hdeg hact'.2.2.1
      hs' (fun _ _ h ↦ areAdjacentRays_symm (areAdjacentRays_of_isActiveAuxPoint ha2 hact
        (by rw [auxSameParity_comm, h, Bool.beq_comm]))) hf2 hinf1
    simp_rw [auxPoint_comm a A i j s, auxRayVertices_symm a A κ i s₁ j s₂] at hmem
    rw [auxRayUnion_eq_closedRay_of_adjacentToInfVertex ha2 hA hκ hdeg hij.symm hs' hfin' hadj_inf
      hinf1] at hmem; exact Or.inr ⟨((j, s₂, d₁), (i, d₂)), hadj_inf, hmem⟩
  · exfalso; exact (isFiniteAuxPoint_iff a A i j s).mp hfin
      ((auxPointDenom_zero_iff_signed_lin_eq' hij hs).mpr
        ((isInfiniteVertex_iff_signed_lin_eq.mp (not_not.mp hf1)).trans
          (isInfiniteVertex_iff_signed_lin_eq.mp (not_not.mp hf2)).symm))

private lemma mem_finAuxUnion {a A : V3} {κ : ℝ} {i j : Fin 3} {s : Bool}
    (hact : IsActiveAuxPoint a i j s) (hfin : IsFiniteAuxPoint a A i j s) {s₁ s₂ : Bool}
    (hs : auxSameParity i j s = (s₁ == s₂)) {x : V3} (hx : x ∈ auxPairRayUnion a A κ i s₁ j s₂ s) :
    x ∈ finAuxUnion a A κ := by
  simp only [finAuxUnion, auxPairRayUnion, mem_iUnion] at hx ⊢
  exact ⟨i, j, s, hact, hfin, s₁, s₂, hs, hx⟩

private lemma finiteVertex_mem_general_union_ordered {a A : V3} (ha2 : a 2 = 1)
    (hA : A ∈ planeAltParamSpace) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a)
    {i j : Fin 3} (hlt : i < j) {s₁ s₂ d₁ d₂ : Bool} (hadj_r : AreAdjacentRays a i d₁ j d₂)
    (hbeq : (s₁ == s₂) = (d₁ == d₂)) {k : Fin 3} {sk : Bool} (hf : IsFiniteVertex a A κ k sk)
    (hmem_v : (k = i ∧ sk = s₁) ∨ (k = j ∧ sk = s₂)) :
    nonhorizontalVertex a A κ k sk ∈ finAuxUnion a A κ ∪ infAuxUnion a A κ := by
  have hAne := ne_zero_of_mem_planeAltParamSpace hA; let s := auxSameParity i j (s₁ == s₂)
  have hs : auxSameParity i j s = (s₁ == s₂) := auxSameParity_involutive i j _
  have hact : IsActiveAuxPoint a i j s :=
    (isActiveAuxPoint_iff a i j s).mpr ⟨hlt, hadj_r.1, hadj_r.2.1, d₁, d₂, hadj_r, hs.trans hbeq⟩
  have hR : nonhorizontalVertex a A κ k sk ∈
      closedRay (auxPoint a A i j s) (nonhorizontalVertex a A κ k sk - auxPoint a A i j s) :=
    ⟨1, zero_le_one, by simp⟩
  have hV : nonhorizontalVertex a A κ k sk ∈ auxRayVertices a A κ i s₁ j s₂
      (closedRay (auxPoint a A i j s) (nonhorizontalVertex a A κ k sk - auxPoint a A i j s)) :=
    mem_auxRayVertices_iff.mpr ⟨hR, by rcases hmem_v with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hf]⟩
  by_cases hfin : IsFiniteAuxPoint a A i j s
  · refine Or.inl (mem_finAuxUnion hact hfin hs ?_)
    have hLω := (coneLinearVal_eq_zero_iff_mem_planeSliceLine
      (auxPoint_mem_slicingPlane hlt.ne s)).mpr (auxPoint_mem_planeSliceLine hA hlt.ne hfin)
    have hne : nonhorizontalVertex a A κ k sk - auxPoint a A i j s ≠ 0 := sub_ne_zero.mpr fun h ↦
      coneLinearVal_nonhorizontalVertex_ne_zero hAne hκ hdeg hf (h ▸ hLω)
    simp only [auxPairRayUnion, mem_iUnion]; exact ⟨_, hne, ⟨_, hV⟩, mem_auxRayPiece_self hR hV⟩
  · have hinf := (isInfiniteAuxPoint_iff a A i j s).mpr
      (not_not.mp fun h0 ↦ hfin ((isFiniteAuxPoint_iff a A i j s).mpr h0))
    rcases infiniteAuxPoint_dichotomy ha2 hA hκ hdeg hact hinf hs with ⟨hi, hj, _⟩ | ⟨hadj_v, _⟩
    · exfalso; rcases hmem_v with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hf hi; exact hf hj]
    · refine Or.inr ?_; simp only [infAuxUnion, mem_iUnion]
      refine ⟨i, j, s, hact, hinf, s₁, s₂, hs, hadj_v.1, hadj_v.2.1, ?_⟩
      rcases hmem_v with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        [exact left_mem_segment ℝ _ _; exact right_mem_segment ℝ _ _]

private lemma isActive_isFinite_aux_of_fin_inf {a A : V3} (ha2 : a 2 = 1)
    (hA : A ∈ planeAltParamSpace) {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a)
    {i j : Fin 3} (hlt : i < j) {s₁ s₂ d₁ d₂ : Bool} (har : AreAdjacentRays a i d₁ j d₂)
    (hbeq : (s₁ == s₂) = (d₁ == d₂))
    (hmix : (IsFiniteVertex a A κ i s₁ ∧ IsInfiniteVertex a A κ j s₂) ∨
      (IsInfiniteVertex a A κ i s₁ ∧ IsFiniteVertex a A κ j s₂)) :
    IsActiveAuxPoint a i j (auxSameParity i j (s₁ == s₂)) ∧
      IsFiniteAuxPoint a A i j (auxSameParity i j (s₁ == s₂)) := by
  let s := auxSameParity i j (s₁ == s₂)
  have hs : auxSameParity i j s = (s₁ == s₂) := auxSameParity_involutive i j _
  have hact : IsActiveAuxPoint a i j s :=
    (isActiveAuxPoint_iff a i j s).mpr ⟨hlt, har.1, har.2.1, d₁, d₂, har, hs.trans hbeq⟩
  refine ⟨hact, (isFiniteAuxPoint_iff a A i j s).mpr fun h0 ↦ ?_⟩
  rcases infiniteAuxPoint_dichotomy ha2 hA hκ hdeg hact ((isInfiniteAuxPoint_iff _ _ _ _ _).mpr h0)
      hs with ⟨hii, hij, _⟩ | ⟨hv, _⟩
  · rcases hmix with ⟨hf, _⟩ | ⟨_, hf⟩ <;> [exact hf hii; exact hf hij]
  · rcases hmix with ⟨_, hi⟩ | ⟨hi, _⟩ <;> [exact hv.2.1 hi; exact hv.1 hi]

private lemma adjToInf_mem_finAuxUnion {a A : V3} (ha2 : a 2 = 1) (hA : A ∈ planeAltParamSpace)
    {κ : ℝ} (hκ : 0 < κ) (hdeg : IsNondegenerateCone A a) {i₁ i₂ : Fin 3} {s₁ d₁ d₂ : Bool}
    (hq_inf : AreAdjacentToInfVertex a A κ i₁ s₁ d₁ i₂ d₂) {x : V3}
    (hx : x ∈ closedRay (nonhorizontalVertex a A κ i₁ s₁) (signReal d₂ • refDirection a i₂)) :
    x ∈ finAuxUnion a A κ := by
  have hAne := ne_zero_of_mem_planeAltParamSpace hA; obtain ⟨s₂, hs₂⟩ := hq_inf.2.1
  have hpos := (prod_vertex_inf_dir ha2 hAne hκ hdeg hq_inf.2.2.1.1 hq_inf.1
    hq_inf.2.2.2.1 hs₂).mp hq_inf.2.2.2.2
  have hbeq : (s₁ == s₂) = (d₁ == d₂) := by
    cases s₁ <;> cases s₂ <;> cases d₁ <;> cases d₂ <;>
      first | rfl | (simp only [signReal_true, signReal_false] at hpos; norm_num at hpos)
  have hij := hq_inf.2.2.1.2.2.1
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · obtain ⟨hact, hfin⟩ := isActive_isFinite_aux_of_fin_inf ha2 hA hκ hdeg hlt hq_inf.2.2.1 hbeq
      (Or.inl ⟨hq_inf.1, hs₂⟩)
    refine mem_finAuxUnion hact hfin (auxSameParity_involutive i₁ i₂ _) ?_
    dsimp only [auxPairRayUnion]; rwa [← auxRayUnion_eq_closedRay_of_adjacentToInfVertex ha2 hA hκ
      hdeg hij (auxSameParity_involutive i₁ i₂ _) hfin hq_inf hs₂] at hx
  · have hbeq' : (s₂ == s₁) = (d₂ == d₁) := by
      rw [Bool.beq_comm (a := s₂), Bool.beq_comm (a := d₂)]; exact hbeq
    obtain ⟨hact, hfin⟩ := isActive_isFinite_aux_of_fin_inf ha2 hA hκ hdeg hlt
      (areAdjacentRays_symm hq_inf.2.2.1) hbeq' (Or.inr ⟨hs₂, hq_inf.1⟩)
    have hs := auxSameParity_involutive i₂ i₁ (s₂ == s₁)
    refine mem_finAuxUnion hact hfin hs ?_; dsimp only [auxPairRayUnion]
    simp_rw [auxPoint_comm a A i₂ i₁ _, auxRayVertices_symm a A κ i₂ s₂ i₁ s₁]
    have hs' : auxSameParity i₁ i₂ (auxSameParity i₂ i₁ (s₂ == s₁)) = (s₁ == s₂) := by
      rw [auxSameParity_comm, hs, Bool.beq_comm]
    have hfin' : IsFiniteAuxPoint a A i₁ i₂ (auxSameParity i₂ i₁ (s₂ == s₁)) := by
      rw [isFiniteAuxPoint_iff, auxPointDenom_comm]; exact (isFiniteAuxPoint_iff _ _ _ _ _).mp hfin
    rwa [← auxRayUnion_eq_closedRay_of_adjacentToInfVertex ha2 hA hκ hdeg hij hs' hfin' hq_inf
      hs₂] at hx

/-- General ray-based construction (`\label{auxsectionconstructionthm}` without assuming all
active auxiliary points are finite, incorporating `taxicab-conic-sections.tex:883`). -/
theorem auxsectionconstructionthm_nonhorizontal_general {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hA : A ∈ planeAltParamSpace) {κ : ℝ} (hκ : 0 < κ)
    (hdeg : IsNondegenerateCone A a) :
    taxicabCone a A κ ∩ slicingPlane =
      (⋃ (i : Fin 3) (j : Fin 3) (s : Bool) (_ : IsActiveAuxPoint a i j s)
        (_ : IsFiniteAuxPoint a A i j s) (s₁ : Bool) (s₂ : Bool)
        (_ : auxSameParity i j s = (s₁ == s₂)) (u : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (_ : u ≠ 0)
        (_ : (auxRayVertices a A κ i s₁ j s₂ (closedRay (auxPoint a A i j s) u)).Nonempty),
        auxRayPiece (auxPoint a A i j s) (closedRay (auxPoint a A i j s) u)
          (auxRayVertices a A κ i s₁ j s₂ (closedRay (auxPoint a A i j s) u))) ∪
      (⋃ (i : Fin 3) (j : Fin 3) (s : Bool) (_ : IsActiveAuxPoint a i j s)
        (_ : IsInfiniteAuxPoint a A i j s) (s₁ : Bool) (s₂ : Bool)
        (_ : auxSameParity i j s = (s₁ == s₂))
        (_ : IsFiniteVertex a A κ i s₁) (_ : IsFiniteVertex a A κ j s₂),
        segment ℝ (nonhorizontalVertex a A κ i s₁) (nonhorizontalVertex a A κ j s₂)) := by
  have hAne := ne_zero_of_mem_planeAltParamSpace hA; ext x; constructor
  · intro hx; rw [taxicabCone_inter_slicingPlane_eq ha2 hAne hκ hdeg] at hx
    simp only [mem_union, mem_ofPred_eq, mem_iUnion] at hx
    rcases hx with ((⟨i, s₁, hi, hf1, rfl⟩ | ⟨p, hadj, hx⟩) | ⟨p, hanti, hx⟩) | ⟨q, hq_inf, hx⟩
    · obtain ⟨d₁, _⟩ := exists_activeRay_of_isFiniteVertex ha2 hdeg hi hf1
      have hex : ∃ (j : Fin 3) (d₂ : Bool), i ≠ j ∧ AreAdjacentRays a i d₁ j d₂ := by
        by_cases hdom : ∃ k : Fin 3, HasActiveDistCoord a k
        · obtain ⟨k, hk⟩ := hdom; have hik := (isActiveRefLine_of_hasActiveDistCoord ha2 hk i).mp hi
          have hlp : ∀ (j : Fin 3), i ≠ j → j ≠ k →
              ∃ (j' : Fin 3) (d₂ : Bool), i ≠ j' ∧ AreAdjacentRays a i d₁ j' d₂ :=
            fun j hij hjk ↦ ⟨j, true, hij, hi,
              (isActiveRefLine_of_hasActiveDistCoord ha2 hk j).mpr hjk, hij,
              fun i₃ hi₃ _ _ _ _ _ _ _ ↦ by
                have h3k := (isActiveRefLine_of_hasActiveDistCoord ha2 hk i₃).mp hi₃
                fin_cases k <;> fin_cases i <;> fin_cases j <;> fin_cases i₃ <;> simp_all⟩
          fin_cases k <;> fin_cases i
          all_goals first | exact absurd rfl hik | exact hlp 2 (by decide) (by decide) |
            exact hlp 1 (by decide) (by decide) | exact hlp 0 (by decide) (by decide)
        · push Not at hdom
          have hinter := (not_hasActiveDistCoord_iff (fun hz ↦ by simp [hz] at ha2)).mp hdom
          have ha_ne : ∀ m, a m ≠ 0 := all_ne_zero_of_no_dom_fin3 hinter.2.1 hinter.2.2
          have hpos : ∀ {r : ℝ}, r ≠ 0 → 0 < r * signReal (decide (0 < r)) := fun hr ↦ by
            rcases lt_or_gt_of_ne hr with h | h <;> simp [h, not_lt.mpr h.le]
          fin_cases i
          · let d₂ := decide (0 < signReal d₁ * a 0)
            refine ⟨2, d₂, by decide,
              (areAdjacentRays_intermediate_zero_two ha2 hinter d₁ d₂).mpr ?_⟩
            simpa [d₂, mul_assoc] using hpos (mul_ne_zero (signReal_ne_zero d₁) (ha_ne 0))
          · let d₂ := decide (0 < signReal d₁ * a 1)
            refine ⟨2, d₂, by decide,
              (areAdjacentRays_intermediate_one_two ha2 hinter d₁ d₂).mpr ?_⟩
            simpa [d₂, mul_assoc] using hpos (mul_ne_zero (signReal_ne_zero d₁) (ha_ne 1))
          · let d₂ := decide (0 < a 0 * signReal d₁)
            refine ⟨0, d₂, by decide, areAdjacentRays_symm
              ((areAdjacentRays_intermediate_zero_two ha2 hinter d₂ d₁).mpr ?_)⟩
            convert hpos (mul_ne_zero (ha_ne 0) (signReal_ne_zero d₁)) using 1; ring
      obtain ⟨j, d₂, hij, hadj_r⟩ := hex; let s₂ : Bool := if d₁ == d₂ then s₁ else !s₁
      have hbeq : (s₁ == s₂) = (d₁ == d₂) := by cases s₁ <;> cases d₁ <;> cases d₂ <;> simp [s₂]
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact finiteVertex_mem_general_union_ordered ha2 hA hκ hdeg hlt hadj_r hbeq hf1
          (Or.inl ⟨rfl, rfl⟩)
      · exact finiteVertex_mem_general_union_ordered ha2 hA hκ hdeg hlt
          (areAdjacentRays_symm hadj_r)
          (by rw [Bool.beq_comm (a := s₂), Bool.beq_comm (a := d₂)]; exact hbeq)
          hf1 (Or.inr ⟨rfl, rfl⟩)
    · rcases p with ⟨⟨i₁, s₁⟩, ⟨i₂, s₂⟩⟩; dsimp only at hadj hx
      wlog hlt : i₁ < i₂ generalizing i₁ s₁ i₂ s₂
      · exact this i₂ s₂ i₁ s₁ ⟨hadj.2.1, hadj.1,
          (by rw [sameSideOfSlicePlane_def, mul_comm]; exact hadj.2.2.1),
          hadj.2.2.2.choose_spec.choose, hadj.2.2.2.choose,
          areAdjacentRays_symm hadj.2.2.2.choose_spec.choose_spec.1,
          hadj.2.2.2.choose_spec.choose_spec.2.2, hadj.2.2.2.choose_spec.choose_spec.2.1⟩
          (by rwa [segment_symm])
          (lt_of_le_of_ne (not_lt.mp hlt) hadj.2.2.2.choose_spec.choose_spec.1.2.2.1.symm)
      obtain ⟨d₁, d₂, hadj_r, hd₁, hd₂⟩ := hadj.2.2.2
      have hsame_b := (sign_beq_of_activeRay_prod ha2 hA hκ hdeg hadj_r.1 hadj_r.2.1
        hadj.1 hadj.2.1 hd₁ hd₂).1 hadj.2.2.1
      let s := auxSameParity i₁ i₂ (s₁ == s₂)
      have hs : auxSameParity i₁ i₂ s = (s₁ == s₂) := auxSameParity_involutive i₁ i₂ _
      have hact : IsActiveAuxPoint a i₁ i₂ s := (isActiveAuxPoint_iff a i₁ i₂ s).mpr
        ⟨hlt, hadj_r.1, hadj_r.2.1, d₁, d₂, hadj_r, hs.trans hsame_b⟩
      by_cases hfin : IsFiniteAuxPoint a A i₁ i₂ s
      · refine Or.inl (mem_finAuxUnion hact hfin hs ?_); dsimp only [auxPairRayUnion]
        rwa [← auxRayUnion_eq_segment_of_adjacentVertices ha2 hA hκ hdeg hact hs hfin hadj] at hx
      · refine Or.inr ?_; simp only [mem_iUnion]
        exact ⟨i₁, i₂, s, hact, (isInfiniteAuxPoint_iff _ _ _ _ _).mpr
          (not_not.mp fun h0 ↦ hfin ((isFiniteAuxPoint_iff _ _ _ _ _).mpr h0)),
          s₁, s₂, hs, hadj.1, hadj.2.1, hx⟩
    · rcases p with ⟨⟨i₁, s₁⟩, ⟨i₂, s₂⟩⟩; dsimp only at hanti hx
      wlog hlt : i₁ < i₂ generalizing i₁ s₁ i₂ s₂
      · refine this i₂ s₂ i₁ s₁ ?_ (by rwa [complementaryRays_comm])
          (lt_of_le_of_ne (not_lt.mp hlt) hanti.2.2.2.choose_spec.choose_spec.1.2.2.1.symm)
        obtain ⟨hf1, hf2, hopp, d₁, d₂, hr, h1, h2⟩ := hanti
        refine ⟨hf2, hf1, (by rw [oppositeSidesOfSlicePlane_def, mul_comm]; exact hopp), d₂, d₁,
          ?_, h2, h1⟩; rw [areAntiAdjacentRays_def]
        simpa only [Bool.not_not] using areAdjacentRays_neg ha2 (areAdjacentRays_symm hr)
      obtain ⟨d₁, d₂, hanti_r, hd₁, hd₂⟩ := hanti.2.2.2
      have hopp_b := (sign_beq_of_activeRay_prod ha2 hA hκ hdeg hanti_r.1 hanti_r.2.1
        hanti.1 hanti.2.1 hd₁ hd₂).2 hanti.2.2.1
      let s := auxSameParity i₁ i₂ (s₁ == s₂)
      have hs : auxSameParity i₁ i₂ s = (s₁ == s₂) := auxSameParity_involutive i₁ i₂ _
      have hact : IsActiveAuxPoint a i₁ i₂ s := (isActiveAuxPoint_iff a i₁ i₂ s).mpr
        ⟨hlt, hanti_r.1, hanti_r.2.1, d₁, !d₂, hanti_r, hs.trans hopp_b⟩
      have hfin : IsFiniteAuxPoint a A i₁ i₂ s := (isFiniteAuxPoint_iff a A i₁ i₂ s).mpr fun h0 ↦
        (infiniteAuxPoint_dichotomy ha2 hA hκ hdeg hact ((isInfiniteAuxPoint_iff _ _ _ _ _).mpr h0)
          hs).elim (fun h ↦ hanti.1 h.1) (fun h ↦ absurd hanti.2.2.1 (not_lt.mpr h.1.2.2.1.le))
      refine Or.inl (mem_finAuxUnion hact hfin hs ?_); dsimp only [auxPairRayUnion]
      rwa [← auxRayUnion_eq_complementaryRays_of_antiAdjacentVertices
        ha2 hA hκ hdeg hact hs hfin hanti] at hx
    · exact Or.inl (adjToInf_mem_finAuxUnion ha2 hA hκ hdeg hq_inf hx)
  · intro hx; simp only [mem_union, mem_iUnion] at hx
    rcases hx with ⟨i, j, s, hact, hfin, s₁, s₂, hs, u, hu, hne, hpiece⟩ |
        ⟨i, j, s, hact, hinf, s₁, s₂, hs, hf1, _, hseg⟩
    · exact finiteAuxPoint_rayPiece_mem ha2 hA hκ hdeg hact hs hfin hu hne hpiece
    · rcases infiniteAuxPoint_dichotomy ha2 hA hκ hdeg hact hinf hs with ⟨hinf1, _, _⟩ | ⟨_, hsub⟩
      · exact absurd hinf1 hf1
      · exact hsub hseg

/-- Theorem `\label{auxsectionconstructionthm}` (non-horizontal case): when all active auxiliary
points are finite, `C(ℓ_a, P_A, κ) ∩ S` equals the union of the ray pieces (`auxRayPiece`) over
all active auxiliary points and all vertex-containing rays based at them. -/
theorem auxsectionconstructionthm_nonhorizontal {a A : PiLp 1 (fun _ : Fin 3 ↦ ℝ)}
    (ha2 : a 2 = 1) (hA : A ∈ planeAltParamSpace) {κ : ℝ} (hκ : 0 < κ)
    (hdeg : IsNondegenerateCone A a)
    (hfin : ∀ (i j : Fin 3) (s : Bool), IsActiveAuxPoint a i j s → IsFiniteAuxPoint a A i j s) :
    taxicabCone a A κ ∩ slicingPlane =
      ⋃ (i : Fin 3) (j : Fin 3) (s : Bool) (_ : IsActiveAuxPoint a i j s)
        (s₁ : Bool) (s₂ : Bool) (_ : auxSameParity i j s = (s₁ == s₂))
        (u : PiLp 1 (fun _ : Fin 3 ↦ ℝ)) (_ : u ≠ 0)
        (_ : (auxRayVertices a A κ i s₁ j s₂ (closedRay (auxPoint a A i j s) u)).Nonempty),
        auxRayPiece (auxPoint a A i j s) (closedRay (auxPoint a A i j s) u)
          (auxRayVertices a A κ i s₁ j s₂ (closedRay (auxPoint a A i j s) u)) := by
  rw [auxsectionconstructionthm_nonhorizontal_general ha2 hA hκ hdeg]
  ext x; simp only [mem_union, mem_iUnion]; constructor
  · rintro (⟨i, j, s, hact, _, s₁, s₂, hs, u, hu, hne, hx⟩ | ⟨i, j, s, hact, hinf, _⟩)
    · exact ⟨i, j, s, hact, s₁, s₂, hs, u, hu, hne, hx⟩
    · exact absurd ((isInfiniteAuxPoint_iff a A i j s).mp hinf)
        ((isFiniteAuxPoint_iff a A i j s).mp (hfin i j s hact))
  · rintro ⟨i, j, s, hact, s₁, s₂, hs, u, hu, hne, hx⟩
    exact Or.inl ⟨i, j, s, hact, hfin i j s hact, s₁, s₂, hs, u, hu, hne, hx⟩

/-- Concrete Figure 12 non-vacuity witness for `auxsectionconstructionthm_nonhorizontal`. -/
theorem auxsectionconstruction_fig12_witness :
    let A := mkVec3 (1 / 2 : ℝ) (1 / 5) 1; let a := mkVec3 (3 / 2 : ℝ) 1 1; let κ : ℝ := 2
    a 2 = 1 ∧ A ∈ planeAltParamSpace ∧ 0 < κ ∧ IsNondegenerateCone A a ∧ IsIntermediateLine a ∧
      (∀ (i j : Fin 3) (s : Bool), IsActiveAuxPoint a i j s → IsFiniteAuxPoint a A i j s) ∧
      Nat.card {p : Fin 3 × Fin 3 × Bool // IsActiveAuxPoint a p.1 p.2.1 p.2.2} = 3 ∧
      IsInfiniteVertex a A κ 0 true ∧ IsFiniteVertex a A κ 0 false := by
  dsimp only; have ha2 : (mkVec3 (3 / 2 : ℝ) 1 1) 2 = 1 := rfl
  have hinter : IsIntermediateLine (mkVec3 (3 / 2 : ℝ) 1 1) := by
    rw [isIntermediateLine_iff_of_z_eq_one ha2]; norm_num
  have hM : planeMaxNorm (mkVec3 (1 / 2 : ℝ) (1 / 5) 1) = 1 := by rw [planeMaxNorm_def]; norm_num
  refine ⟨ha2, Or.inl rfl, zero_lt_two, by rw [isNondegenerateCone_def]; norm_num, hinter,
    fun i j s hact ↦ by
      have hij := ((isActiveAuxPoint_iff _ i j s).mp hact).1; rw [isFiniteAuxPoint_iff]
      fin_cases i <;> fin_cases j <;> cases s; all_goals first | exact absurd hij (by decide) |
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, auxPointDenom_zero_one,
          auxPointDenom_zero_two, auxPointDenom_one_two, auxPoint01Denom_def, auxPoint02Denom_def,
          auxPoint12Denom_def, mkVec3_zero, mkVec3_one, signReal_true, signReal_false]; norm_num),
    activeAuxPoints_card_of_isIntermediateLine ha2 hinter,
    by rw [isInfiniteVertex_def, vertexDenom_zero, hM]; norm_num,
    by rw [isFiniteVertex_def, vertexDenom_zero, hM]; norm_num⟩

/-- Concrete non-vacuity witness for `infiniteAuxPoint_dichotomy` and
`auxsectionconstructionthm_nonhorizontal_general`. -/
theorem auxsectionconstruction_infinite_aux_witness :
    let A := mkVec3 (1 : ℝ) 1 1; let a := mkVec3 (0 : ℝ) 0 1; let κ : ℝ := 1
    a 2 = 1 ∧ A ∈ planeAltParamSpace ∧ 0 < κ ∧ IsNondegenerateCone A a ∧
      IsActiveAuxPoint a 0 1 true ∧ IsInfiniteAuxPoint a A 0 1 true ∧
      IsFiniteAuxPoint a A 0 1 false ∧ IsInfiniteVertex a A κ 0 true ∧
      IsInfiniteVertex a A κ 1 true ∧ AreAdjacentVertices a A κ 0 false 1 false := by
  dsimp only; have ha2 : (mkVec3 (0 : ℝ) 0 1) 2 = 1 := rfl
  have hdom2 : Dominates (mkVec3 (0 : ℝ) 0 1) 2 := by
    have hf2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
    rw [dominates_def, hf2, Finset.sum_pair (by decide)]; norm_num
  have hadj_r := areAdjacentRays_of_nonintermediate ha2
    (hasActiveDistCoord_two_of_steep hdom2) true true
  simp only [otherCoords_two] at hadj_r
  have hact : IsActiveAuxPoint (mkVec3 (0 : ℝ) 0 1) 0 1 true :=
    (isActiveAuxPoint_iff _ 0 1 true).mpr
      ⟨by decide, hadj_r.1, hadj_r.2.1, true, true, hadj_r, by simp⟩
  have hdeg : IsNondegenerateCone (mkVec3 (1 : ℝ) 1 1) (mkVec3 (0 : ℝ) 0 1) := by
    rw [isNondegenerateCone_def]; norm_num
  have hM : planeMaxNorm (mkVec3 (1 : ℝ) 1 1) = 1 := by rw [planeMaxNorm_def]; norm_num
  rcases infiniteAuxPoint_dichotomy ha2 (Or.inl rfl) zero_lt_one hdeg hact
      (by rw [isInfiniteAuxPoint_iff, auxPointDenom_zero_one, auxPoint01Denom_def]; norm_num)
      (by simp : auxSameParity 0 1 true = (false == false)) with ⟨h0f, _, _⟩ | ⟨hadj_v, _⟩
  · exfalso; rw [isInfiniteVertex_def, vertexDenom_zero, hM] at h0f; norm_num at h0f
  · exact ⟨ha2, Or.inl rfl, zero_lt_one, hdeg, hact,
      by rw [isInfiniteAuxPoint_iff, auxPointDenom_zero_one, auxPoint01Denom_def]; norm_num,
      by rw [isFiniteAuxPoint_iff, auxPointDenom_zero_one, auxPoint01Denom_def]; norm_num,
      by rw [isInfiniteVertex_def, vertexDenom_zero, hM]; norm_num,
      by rw [isInfiniteVertex_def, vertexDenom_one, hM]; norm_num, hadj_v⟩

end Papers.arxiv_2207_07865
