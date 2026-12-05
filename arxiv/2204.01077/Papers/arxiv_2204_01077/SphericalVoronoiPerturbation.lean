module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Edelsbrunner, Alexey Garber,
   Mohadese Ghafari, Teresa Heiss, Morteza Saghafian, Mathijs Wintraecken, "Brillouin Zones of
   Integer Lattices and Their Perturbations", arXiv:2204.01077,
   https://arxiv.org/abs/2204.01077, DOI: https://doi.org/10.1137/22m1489071. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.CrescentConfiguration

/-!
# General-Position Perturbation of Finite Planar Point Sets (`arXiv:2204.01077`, §2.4 & §5.1)

Proves that any finite planar point set `A : Finset (EuclideanSpace ℝ (Fin 2))` admits an
arbitrarily small perturbation `π : ℝ² → ℝ²` (`Function.Injective π`, `dist (π a) a < δ` for all
`a ∈ A`) whose image `A.image π` satisfies `EuclideanSpace.InCrescentGeneralPosition`
(`exists_generalPosition_perturbation`).

## Main declarations

- `exists_generalPosition_perturbation`

## Source correspondence

- `Brillouin_20240318.tex`, Sections 2.4 & 5.1
  (lines 443, 843–868).

## Formalization Notes

None.
-/

public section

open scoped Finset RealInnerProductSpace

namespace Papers.arxiv_2204_01077

/-! ### Perturbing Finite Planar Sets into Crescent General Position -/

section Perturbation

private noncomputable def rot90 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-v 1, v 0]

private lemma rot90_ne_zero {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) : rot90 v ≠ 0 := by
  intro h0
  apply hv
  ext i
  rcases (by omega : i.1 = 0 ∨ i.1 = 1) with hi | hi
  · rw [show i = 0 from Fin.ext hi]
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h0
    simpa [rot90] using h1
  · rw [show i = 1 from Fin.ext hi]
    have h0' := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
    simpa [rot90] using neg_eq_zero.1 h0'

private lemma inner_rot90_eq_zero_of_inner_eq {u b c x : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) {r : ℝ} (hb : inner ℝ u b = r) (hc : inner ℝ u c = r)
    (hx : inner ℝ u x = r) :
    inner ℝ (rot90 (c - b)) (x - b) = 0 := by
  have huc : u 0 * (c 0 - b 0) + u 1 * (c 1 - b 1) = 0 := by
    have h1 : inner ℝ u (c - b) = 0 := by rw [inner_sub_right, hc, hb, sub_self]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at h1
    simpa [star_trivial, mul_comm] using h1
  have hux : u 0 * (x 0 - b 0) + u 1 * (x 1 - b 1) = 0 := by
    have h1 : inner ℝ u (x - b) = 0 := by rw [inner_sub_right, hx, hb, sub_self]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at h1
    simpa [star_trivial, mul_comm] using h1
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, rot90, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply]
  have hu01 : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hu
    ext i
    rcases (by omega : i.1 = 0 ∨ i.1 = 1) with hi | hi
    · rw [show i = 0 from Fin.ext hi]; exact h.1
    · rw [show i = 1 from Fin.ext hi]; exact h.2
  rcases hu01 with hu0 | hu1
  · apply mul_left_cancel₀ hu0
    rw [mul_zero]
    linear_combination (x 1 - b 1) * huc - (c 1 - b 1) * hux
  · apply mul_left_cancel₀ hu1
    rw [mul_zero]
    linear_combination -(x 0 - b 0) * huc + (c 0 - b 0) * hux

private lemma exists_unit_notMem_ker_inner (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hS : ∀ v ∈ S, v ≠ 0) :
    ∃ w : EuclideanSpace ℝ (Fin 2), ‖w‖ = 1 ∧ ∀ v ∈ S, inner ℝ w v ≠ 0 := by
  classical
  let bad : Finset ℝ := S.image fun v ↦ -v 0 / v 1
  let cands : Finset ℝ := (Finset.range (bad.card + 1)).image fun n : ℕ ↦ (n : ℝ)
  have hcands_card : bad.card < cands.card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    omega
  obtain ⟨t, ht_cands, ht_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcands_card
  let w₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, t]
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
    simp [w₀] at h
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.2 hw₀_ne
  refine ⟨(‖w₀‖)⁻¹ • w₀, ?_, fun v hv heq ↦ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw₀_pos, inv_mul_cancel₀ hw₀_pos.ne']
  · rw [real_inner_smul_left, mul_eq_zero, inv_eq_zero] at heq
    have hinner : inner ℝ w₀ v = 0 := heq.resolve_left hw₀_pos.ne'
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at hinner
    simp only [star_trivial, w₀, Matrix.cons_val_zero, Matrix.cons_val_one] at hinner
    by_cases hv1 : v 1 = 0
    · rw [hv1, zero_mul, add_zero, mul_one] at hinner
      apply hS v hv
      ext i
      rcases (by omega : i.1 = 0 ∨ i.1 = 1) with hi | hi
      · rw [show i = 0 from Fin.ext hi]; exact hinner
      · rw [show i = 1 from Fin.ext hi]; exact hv1
    · have ht_eq : t = -v 0 / v 1 := eq_div_of_mul_eq hv1 (by linarith)
      exact ht_not (ht_eq ▸ Finset.mem_image_of_mem _ hv)

private lemma circle_center_unique_of_inAffineGeneralPosition
    {T : Finset (EuclideanSpace ℝ (Fin 2))} (hT : T.card = 3)
    (haff : EuclideanSpace.InAffineGeneralPosition (T : Set (EuclideanSpace ℝ (Fin 2))))
    {O₁ O₂ : EuclideanSpace ℝ (Fin 2)} {r₁ r₂ : ℝ}
    (h₁ : ∀ x ∈ T, dist x O₁ = r₁) (h₂ : ∀ x ∈ T, dist x O₂ = r₂) :
    O₁ = O₂ ∧ r₁ = r₂ := by
  have hO_eq : O₁ = O₂ := by
    by_contra hne
    have hv : O₂ - O₁ ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    have hinner : ∀ x ∈ T, inner ℝ (O₂ - O₁) x =
        ((‖O₂‖ ^ 2 - r₂ ^ 2) - (‖O₁‖ ^ 2 - r₁ ^ 2)) / 2 := by
      intro x hx
      have d1 : dist x O₁ ^ 2 = r₁ ^ 2 := by rw [h₁ x hx]
      have d2 : dist x O₂ ^ 2 = r₂ ^ 2 := by rw [h₂ x hx]
      rw [dist_eq_norm, norm_sub_sq_real] at d1 d2
      rw [inner_sub_left]
      linarith [real_inner_comm x O₁, real_inner_comm x O₂]
    have hle := (EuclideanSpace.inAffineGeneralPosition_iff_forall_inner _).1 haff
      (O₂ - O₁) hv _ T Set.Subset.rfl hinner
    omega
  subst hO_eq
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.1 (by omega : 0 < T.card)
  exact ⟨rfl, (h₁ x₀ hx₀).symm.trans (h₂ x₀ hx₀)⟩

private noncomputable def unitMonicQuadRoots (b c : ℝ) : Finset ℝ := by
  classical
  exact {(-b + Real.sqrt (b ^ 2 - 4 * c)) / 2, (-b - Real.sqrt (b ^ 2 - 4 * c)) / 2}

private lemma mem_unitMonicQuadRoots {b c t : ℝ} (ht : t ^ 2 + b * t + c = 0) :
    t ∈ unitMonicQuadRoots b c := by
  classical
  have hsq : (2 * t + b) ^ 2 = b ^ 2 - 4 * c := by linarith
  have habs : |2 * t + b| = Real.sqrt (b ^ 2 - 4 * c) := by
    rw [← Real.sqrt_sq_eq_abs, hsq]
  rcases abs_eq (Real.sqrt_nonneg _) |>.1 habs with h | h <;>
    simp only [unitMonicQuadRoots, Finset.mem_insert, Finset.mem_singleton]
  · left; linarith
  · right; linarith

private lemma exists_perturbed_point_inCrescentGeneralPosition
    {B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hB : EuclideanSpace.InCrescentGeneralPosition (B : Set (EuclideanSpace ℝ (Fin 2))))
    (a : EuclideanSpace ℝ (Fin 2)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a' : EuclideanSpace ℝ (Fin 2), a' ∉ B ∧ dist a' a < δ ∧
      EuclideanSpace.InCrescentGeneralPosition
        ((insert a' B : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  let pairs := (B ×ˢ B).filter fun p ↦ p.1 ≠ p.2
  let dirs := pairs.image fun p ↦ rot90 (p.2 - p.1)
  have hdirs : ∀ v ∈ dirs, v ≠ 0 := by
    intro v hv
    rcases Finset.mem_image.1 hv with ⟨p, hp, rfl⟩
    exact rot90_ne_zero (sub_ne_zero.2 (Finset.mem_filter.1 hp).2.symm)
  obtain ⟨w, hw_norm, hw_orth⟩ := exists_unit_notMem_ker_inner dirs hdirs
  let bad₁ : Finset ℝ := B.image fun b ↦ inner ℝ (b - a) w
  let bad₂ : Finset ℝ := pairs.image fun p ↦
    inner ℝ (p.1 - a) (rot90 (p.2 - p.1)) / inner ℝ w (rot90 (p.2 - p.1))
  let bad₃ : Finset ℝ := (B.powersetCard 3).biUnion fun T ↦
    if h : ∃ OR : EuclideanSpace ℝ (Fin 2) × ℝ, ∀ x ∈ T, dist x OR.1 = OR.2 then
      let OR := Classical.choose h
      unitMonicQuadRoots (2 * inner ℝ (a - OR.1) w) (‖a - OR.1‖ ^ 2 - OR.2 ^ 2)
    else ∅
  let bad : Finset ℝ := bad₁ ∪ bad₂ ∪ bad₃
  let cand : ℕ → ℝ := fun n ↦ δ / ((n : ℝ) + 2)
  have hcand_inj : Function.Injective cand := fun m n hmn ↦ by
    dsimp [cand] at hmn
    have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [div_eq_div_iff hm.ne' hn.ne'] at hmn
    have hmn' : δ * ((n : ℝ) + 2) = δ * ((m : ℝ) + 2) := hmn
    have heq : (n : ℝ) + 2 = (m : ℝ) + 2 := mul_left_cancel₀ hδ.ne' hmn'
    exact (Nat.cast_injective (by linarith : (m : ℝ) = n))
  have hcard_lt : bad.card < ((Finset.range (bad.card + 1)).image cand).card := by
    rw [Finset.card_image_of_injective _ hcand_inj, Finset.card_range]
    omega
  obtain ⟨t, ht_cands, ht_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 ht_cands
  have ht_pos : 0 < cand n := div_pos hδ (by positivity)
  have ht_lt : cand n < δ := by
    dsimp [cand]
    rw [div_lt_iff₀ (by positivity)]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  let t := cand n
  let a' := a + t • w
  have ha'_dist : dist a' a < δ := by
    rw [dist_eq_norm, show a' - a = t • w by simp [a'], norm_smul, Real.norm_of_nonneg ht_pos.le,
      hw_norm, mul_one]
    exact ht_lt
  have ha'_not_B : a' ∉ B := fun ha'B ↦ by
    apply ht_not_bad
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨a', ha'B, ?_⟩))
    have hsub : a' - a = t • w := by simp [a']
    rw [hsub, real_inner_smul_left, real_inner_self_eq_norm_sq, hw_norm]
    ring
  refine ⟨a', ha'_not_B, ha'_dist, ?_, ?_⟩
  · rw [EuclideanSpace.inAffineGeneralPosition_iff_forall_inner]
    intro u hu c T hTS hT
    have hT_sub : T ⊆ insert a' B := Finset.coe_subset.1 hTS
    by_cases ha'T : a' ∈ T
    · have hT₀ : T.erase a' ⊆ B := fun x hx ↦
        (Finset.mem_insert.1 (hT_sub (Finset.erase_subset a' T hx))).resolve_left
          (Finset.mem_erase.1 hx).1
      by_cases hcard2 : (T.erase a').card ≤ 1
      · have := Finset.card_erase_add_one ha'T
        omega
      · obtain ⟨b, hb, c', hc', hbc⟩ := Finset.one_lt_card.1 (by omega : 1 < (T.erase a').card)
        have hbT := Finset.erase_subset a' T hb
        have hc'T := Finset.erase_subset a' T hc'
        have hrot : inner ℝ (rot90 (c' - b)) (a' - b) = 0 :=
          inner_rot90_eq_zero_of_inner_eq hu (hT b hbT) (hT c' hc'T) (hT a' ha'T)
        have hpair : (b, c') ∈ pairs :=
          Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hT₀ hb, hT₀ hc'⟩, hbc⟩
        have hdir : rot90 (c' - b) ∈ dirs := Finset.mem_image_of_mem _ hpair
        have hw_ne := hw_orth (rot90 (c' - b)) hdir
        have ht_eq : t = inner ℝ (b - a) (rot90 (c' - b)) / inner ℝ w (rot90 (c' - b)) := by
          apply eq_div_of_mul_eq hw_ne
          have ha'b : a' - b = t • w - (b - a) := by dsimp [a']; module
          rw [ha'b, inner_sub_right, real_inner_smul_right] at hrot
          have hc1 := real_inner_comm w (rot90 (c' - b))
          have hc2 := real_inner_comm (b - a) (rot90 (c' - b))
          rw [hc1, hc2] at hrot
          linarith
        exfalso
        exact ht_not_bad (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨(b, c'), hpair, ht_eq.symm⟩)))
    · have hTB : T ⊆ B := fun x hx ↦
        (Finset.mem_insert.1 (hT_sub hx)).resolve_left fun h ↦ ha'T (h ▸ hx)
      exact (EuclideanSpace.inAffineGeneralPosition_iff_forall_inner _).1 hB.1 u hu c T hTB hT
  · rw [EuclideanSpace.inSphericalGeneralPosition_iff_not_cospherical_card_eq]
    intro T hTS hTcard hcosph
    have hT_sub : T ⊆ insert a' B := Finset.coe_subset.1 hTS
    by_cases ha'T : a' ∈ T
    · let T₀ := T.erase a'
      have hT₀_sub : T₀ ⊆ B := fun x hx ↦
        (Finset.mem_insert.1 (hT_sub (Finset.erase_subset a' T hx))).resolve_left
          (Finset.mem_erase.1 hx).1
      have hT₀_card : T₀.card = 3 := by rw [Finset.card_erase_of_mem ha'T, hTcard]
      have hT₀_pow : T₀ ∈ B.powersetCard 3 := Finset.mem_powersetCard.2 ⟨hT₀_sub, hT₀_card⟩
      obtain ⟨O₁, R₁, hO₁⟩ := hcosph
      have hOR_ex : ∃ OR : EuclideanSpace ℝ (Fin 2) × ℝ, ∀ x ∈ T₀, dist x OR.1 = OR.2 :=
        ⟨(O₁, R₁), fun x hx ↦ hO₁ x (Finset.erase_subset a' T hx)⟩
      let OR := Classical.choose hOR_ex
      have hOR_spec : ∀ x ∈ T₀, dist x OR.1 = OR.2 := Classical.choose_spec hOR_ex
      have huniq := circle_center_unique_of_inAffineGeneralPosition hT₀_card
        (hB.1.subset (Finset.coe_subset.2 hT₀_sub))
        (fun x hx ↦ hO₁ x (Finset.erase_subset a' T hx)) hOR_spec
      have ha'_dist_OR : dist a' OR.1 = OR.2 := by
        rw [← huniq.1, ← huniq.2]
        exact hO₁ a' ha'T
      have hquad : t ^ 2 + (2 * inner ℝ (a - OR.1) w) * t + (‖a - OR.1‖ ^ 2 - OR.2 ^ 2) = 0 := by
        have hsq : dist a' OR.1 ^ 2 = OR.2 ^ 2 := by rw [ha'_dist_OR]
        have ha'O : a' - OR.1 = (a - OR.1) + t • w := by dsimp [a']; module
        rw [dist_eq_norm, ha'O, norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le,
          hw_norm, mul_one, real_inner_smul_right] at hsq
        linarith
      exact ht_not_bad (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨T₀, hT₀_pow, by
        rw [dite_eq_left hOR_ex]; exact mem_unitMonicQuadRoots hquad⟩))
    · have hTB : T ⊆ B := fun x hx ↦
        (Finset.mem_insert.1 (hT_sub hx)).resolve_left fun h ↦ ha'T (h ▸ hx)
      have hle := hB.2 T hTB hcosph
      omega

private lemma exists_finset_injOn_perturbation
    (A : Finset (EuclideanSpace ℝ (Fin 2))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      Set.InjOn f (A : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ a ∈ A, dist (f a) a < δ) ∧
      EuclideanSpace.InCrescentGeneralPosition
        ((A.image f : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨id, Set.injOn_id _, by simp, ?_⟩
    rw [Finset.image_empty, Finset.coe_empty]
    refine ⟨fun _ _ T hT _ ↦ ?_, fun T hT _ ↦ ?_⟩
    · have hT0 : T = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ hT hx
      subst hT0; simp
    · have hT0 : T = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ hT hx
      subst hT0; simp
  | @insert a S ha ih =>
    obtain ⟨f, hf_inj, hf_dist, hf_gp⟩ := ih
    obtain ⟨a', ha'_not, ha'_dist, ha'_gp⟩ :=
      exists_perturbed_point_inCrescentGeneralPosition hf_gp a hδ
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ if x = a then a' else f x
    have hg_img : (insert a S).image g = insert a' (S.image f) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_insert, g]
      constructor
      · rintro ⟨x, rfl | hxS, rfl⟩
        · left; simp
        · right
          have hxa : x ≠ a := fun h ↦ ha (h ▸ hxS)
          exact ⟨x, hxS, by rw [ite_eq_right hxa]⟩
      · rintro (rfl | ⟨x, hxS, rfl⟩)
        · exact ⟨a, Or.inl rfl, by simp⟩
        · have hxa : x ≠ a := fun h ↦ ha (h ▸ hxS)
          exact ⟨x, Or.inr hxS, by rw [ite_eq_right hxa]⟩
    refine ⟨g, fun x hx y hy hxy ↦ ?_, fun x hx ↦ ?_, hg_img ▸ ha'_gp⟩
    · rw [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with hxa | hxS <;> rcases hy with hya | hyS
      · exact hxa.trans hya.symm
      · exfalso
        have hya : y ≠ a := fun h ↦ ha (h ▸ hyS)
        simp only [g, hxa, ite_true, ite_eq_right hya] at hxy
        exact ha'_not (hxy ▸ Finset.mem_image_of_mem f hyS)
      · exfalso
        have hxa : x ≠ a := fun h ↦ ha (h ▸ hxS)
        simp only [g, hya, ite_true, ite_eq_right hxa] at hxy
        exact ha'_not (hxy.symm ▸ Finset.mem_image_of_mem f hxS)
      · have hxa : x ≠ a := fun h ↦ ha (h ▸ hxS)
        have hya : y ≠ a := fun h ↦ ha (h ▸ hyS)
        simp only [g, ite_eq_right hxa, ite_eq_right hya] at hxy
        exact hf_inj hxS hyS hxy
    · rw [Finset.mem_insert] at hx
      rcases hx with hxa | hxS
      · simp [g, hxa, ha'_dist]
      · have hxa : x ≠ a := fun h ↦ ha (h ▸ hxS)
        simp [g, ite_eq_right hxa, hf_dist x hxS]

/-- Every finite set `A ⊆ ℝ²` admits an arbitrarily small global injection `π : ℝ² → ℝ²` placing
`A.image π` into crescent general position (`EuclideanSpace.InCrescentGeneralPosition`). -/
theorem exists_generalPosition_perturbation
    (A : Finset (EuclideanSpace ℝ (Fin 2))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ π : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      Function.Injective π ∧ (∀ a ∈ A, dist (π a) a < δ) ∧
      EuclideanSpace.InCrescentGeneralPosition
        ((A.image π : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  obtain ⟨f, hf_inj, hf_dist, hf_gp⟩ := exists_finset_injOn_perturbation A hδ
  let U := A ∪ A.image f
  have hcard_eq : (U \ A).card = (U \ A.image f).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_union_left (s₁ := A) (s₂ := A.image f)),
      Finset.card_sdiff_of_subset (Finset.subset_union_right (s₁ := A) (s₂ := A.image f)),
      Finset.card_image_of_injOn hf_inj]
  let e : ↥(U \ A) ≃ ↥(U \ A.image f) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcard_eq)
  let π : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
    if hx : x ∈ A then f x
    else if hxU : x ∈ U then (e ⟨x, Finset.mem_sdiff.2 ⟨hxU, hx⟩⟩).1
    else x
  have hπ_img : A.image π = A.image f := by
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hxA, rfl⟩
      exact ⟨x, hxA, by simp [π, dite_eq_left hxA]⟩
    · rintro ⟨x, hxA, rfl⟩
      exact ⟨x, hxA, by simp [π, dite_eq_left hxA]⟩
  refine ⟨π, fun x y hxy ↦ ?_, fun a ha ↦ ?_, ?_⟩
  · by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
    · simp only [π, dite_eq_left hxA, dite_eq_left hyA] at hxy
      exact hf_inj hxA hyA hxy
    · have hy_not_img : π y ∉ A.image f := by
        dsimp [π]; rw [dite_eq_right hyA]
        split_ifs with hyU
        · exact (Finset.mem_sdiff.1 (e ⟨y, _⟩).2).2
        · exact fun h ↦ hyU (Finset.mem_union_right _ h)
      exfalso
      apply hy_not_img
      rw [← hxy]
      dsimp [π]; rw [dite_eq_left hxA]
      exact Finset.mem_image_of_mem f hxA
    · have hx_not_img : π x ∉ A.image f := by
        dsimp [π]; rw [dite_eq_right hxA]
        split_ifs with hxU
        · exact (Finset.mem_sdiff.1 (e ⟨x, _⟩).2).2
        · exact fun h ↦ hxU (Finset.mem_union_right _ h)
      exfalso
      apply hx_not_img
      rw [hxy]
      dsimp [π]; rw [dite_eq_left hyA]
      exact Finset.mem_image_of_mem f hyA
    · dsimp only [π] at hxy
      rw [dite_eq_right hxA, dite_eq_right hyA] at hxy
      by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U
      · rw [dite_eq_left hxU, dite_eq_left hyU] at hxy
        exact congrArg Subtype.val (e.injective (Subtype.ext hxy))
      · rw [dite_eq_left hxU, dite_eq_right hyU] at hxy
        exfalso
        exact hyU (hxy ▸ (Finset.mem_sdiff.1 (e ⟨x, Finset.mem_sdiff.2 ⟨hxU, hxA⟩⟩).2).1)
      · rw [dite_eq_right hxU, dite_eq_left hyU] at hxy
        exfalso
        exact hxU (hxy.symm ▸ (Finset.mem_sdiff.1 (e ⟨y, Finset.mem_sdiff.2 ⟨hyU, hyA⟩⟩).2).1)
      · rw [dite_eq_right hxU, dite_eq_right hyU] at hxy
        exact hxy
  · dsimp [π]
    rw [dite_eq_left ha]
    exact hf_dist a ha
  · rw [hπ_img]
    exact hf_gp

end Perturbation

end Papers.arxiv_2204_01077

end
