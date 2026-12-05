module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Badriah Al Juaid, Marcel Jackson, James
   Koussas, Tomasz Kowalski, "Qualitative representations of chromatic algebras",
   arXiv:2201.03098, https://arxiv.org/abs/2201.03098. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_03098.Trichromatic

/-!
# Strong Representability for Trichromatic Algebras (`arxiv-2201.03098`, Section 5)

Formalizes the strong-representability prose of Section 5 (`main.tex`
L415–417) for `ChromaticAlg C {3}` (`E_{n+1}^{\{3\}}`):
- `midpointThreeColoring` on `Option (ZMod 3)` (`K_4`) is a strong `{3}`-coloring over `Fin 3`,
  unique up to isomorphism (`isStrongColoring_trichromatic_three_unique`,
  `isStrongSquareRep_trichromatic_three_unique`).
- Non-associativity of `ChromaticAlg C {3}` whenever `|C| ≥ 4`
  (`chromaticAlg_trichromatic_not_assoc`), yielding strong non-representability for `n > 3` and
  infinite `C`.
- Sharp strong representability classifications `isStronglyRepresentable_trichromatic_iff` (`1 ≤ n`,
  `n = 1 ∨ n = 3`) and `isStronglyRepresentable_trichromatic_iff_of_three_le` (`3 ≤ n`, `n = 3`).
-/

namespace Papers.arxiv_2201_03098

public section

universe u

section StrongTrichromatic

open scoped RelationAlgebra SetRel

/-- Canonical `4`-vertex strong `{3}`-coloring over `Fin 3` obtained from `λ₂` of the midpoint
quasigroup `Q_3` on `ZMod 3`. -/
noncomputable def midpointThreeColoring : SimpleGraph.TopEdgeLabeling (Option (ZMod 3)) (Fin 3) :=
  (quasigroupColoring₂ (midpointQuasigroup 3 (by decide))
    ((isCommIdempQuasigroup_iff _).mp
      (isCommIdempQuasigroup_midpointQuasigroup 3 (by decide))).1).compRight
    (ZMod.finEquiv 3).toEquiv.symm

private lemma two_inv_zmod3 : (2 : ZMod 3)⁻¹ = 2 := by
  have h : (2 : ZMod 3) * (2 : ZMod 3)⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one 2 (Nat.coprime_two_left.mpr (by decide))
  rw [← one_mul (2 : ZMod 3)⁻¹, ← show (2 : ZMod 3) * 2 = 1 from by decide,
    mul_assoc, h, mul_one]

private def mid3Val (u v : Option (Fin 3)) : Fin 3 :=
  match u, v with
  | some a, some b => (a + b) * 2
  | none, some b => b
  | some a, none => a
  | none, none => 0

private lemma midpointThreeColoring_get_map {u v : Option (Fin 3)}
    (huv : u ≠ v) (hm : u.map (ZMod.finEquiv 3) ≠ v.map (ZMod.finEquiv 3)) :
    midpointThreeColoring.get (u.map (ZMod.finEquiv 3)) (v.map (ZMod.finEquiv 3)) hm =
      mid3Val u v := by
  change (ZMod.finEquiv 3).toEquiv.symm ((quasigroupColoring₂ (midpointQuasigroup 3 (by decide))
    ((isCommIdempQuasigroup_iff _).mp
      (isCommIdempQuasigroup_midpointQuasigroup 3 (by decide))).1).get _ _ hm) = mid3Val u v
  cases u with
  | none => cases v with
    | none => exact absurd rfl huv
    | some b =>
      dsimp only [Option.map]; rw [quasigroupColoring₂_get_none_some]
      exact (ZMod.finEquiv 3).toEquiv.symm_apply_apply b
  | some a => cases v with
    | none =>
      dsimp only [Option.map]; rw [quasigroupColoring₂_get_some_none]
      exact (ZMod.finEquiv 3).toEquiv.symm_apply_apply a
    | some b =>
      dsimp only [Option.map]; rw [quasigroupColoring₂_get_some_some, midpointQuasigroup_apply]
      have h2 : (ZMod.finEquiv 3) 2 = (2 : ZMod 3) := by decide
      rw [two_inv_zmod3]
      exact (ZMod.finEquiv 3).toEquiv.symm_apply_eq.mpr
        ((map_mul (ZMod.finEquiv 3) (a + b) 2).trans (by rw [map_add, h2])).symm

/-- For `n = 3`, `midpointThreeColoring` on `Option (ZMod 3)` (`K_4`) is a strong `{3}`-coloring
(Section 5 prose). -/
theorem isStrongColoring_midpointThreeColoring :
    IsStrongColoring ({3} : Set ℕ) midpointThreeColoring := by
  have hQ := isCommIdempQuasigroup_midpointQuasigroup 3 (by decide)
  have hfeebleZ := (isFeebleColoring_iff _).mp (isFeebleColoring_quasigroupColoring₂ hQ)
  let e := (ZMod.finEquiv 3).toEquiv
  have hf_get : ∀ {x y : Option (ZMod 3)} (hxy : x ≠ y),
      midpointThreeColoring.get x y hxy =
        e.symm ((quasigroupColoring₂ (midpointQuasigroup 3 (by decide))
          ((isCommIdempQuasigroup_iff _).mp hQ).1).get x y hxy) := fun _ ↦ rfl
  rw [isStrongColoring_iff, isSurjectiveColoring_iff]
  refine ⟨⟨⟨none⟩, fun a ↦ ⟨none, some (e a), by simp, ?_⟩⟩, fun x y z hxz hzy hxy ↦ ?_,
    fun a b d hS x y hxy hd ↦ ?_⟩
  · rw [hf_get, quasigroupColoring₂_get_none_some]; exact e.symm_apply_apply a
  · have htri := hfeebleZ.2 x y z hxz hzy hxy
    rw [Set.mem_singleton_iff, ncard_triple_eq_three] at htri ⊢
    rw [hf_get hxz, hf_get hzy, hf_get hxy]
    exact ⟨e.symm.injective.ne htri.1, e.symm.injective.ne htri.2.1, e.symm.injective.ne htri.2.2⟩
  · rw [Set.mem_singleton_iff, ncard_triple_eq_three] at hS
    have htriF : ∀ p q r : Fin 3, p ≠ q → p ≠ r → q ≠ r →
        ∀ u v : Option (Fin 3), u ≠ v → mid3Val u v = r →
        ∃ w : Option (Fin 3), u ≠ w ∧ w ≠ v ∧ mid3Val u w = p ∧ mid3Val w v = q := by decide
    let u := x.map (ZMod.finEquiv 3).symm; let v := y.map (ZMod.finEquiv 3).symm
    have hux : u.map (ZMod.finEquiv 3) = x := by simp [u, Option.map_map, Function.comp_def]
    have hvy : v.map (ZMod.finEquiv 3) = y := by simp [v, Option.map_map, Function.comp_def]
    have hm_uv : u.map (ZMod.finEquiv 3) ≠ v.map (ZMod.finEquiv 3) := hux ▸ hvy ▸ hxy
    have huv : u ≠ v := fun h ↦ hm_uv (congrArg (Option.map (ZMod.finEquiv 3)) h)
    have hmid : mid3Val u v = d := by
      rw [← midpointThreeColoring_get_map huv hm_uv,
        edgeLabeling_get_congr midpointThreeColoring hm_uv hxy hux hvy, hd]
    obtain ⟨w, huw, hwv, ha', hb'⟩ := htriF a b d hS.1 hS.2.1 hS.2.2 u v huv hmid
    have hmw1 : u.map (ZMod.finEquiv 3) ≠ w.map (ZMod.finEquiv 3) :=
      (Equiv.optionCongr e).injective.ne huw
    have hmw2 : w.map (ZMod.finEquiv 3) ≠ v.map (ZMod.finEquiv 3) :=
      (Equiv.optionCongr e).injective.ne hwv
    have hxw : x ≠ w.map (ZMod.finEquiv 3) := hux ▸ hmw1
    have hwy : w.map (ZMod.finEquiv 3) ≠ y := hvy ▸ hmw2
    exact ⟨w.map (ZMod.finEquiv 3), hxw, hwy,
      (edgeLabeling_get_congr midpointThreeColoring hxw hmw1 hux.symm rfl).trans
        ((midpointThreeColoring_get_map huw hmw1).trans ha'),
      (edgeLabeling_get_congr midpointThreeColoring hwy hmw2 rfl hvy.symm).trans
        ((midpointThreeColoring_get_map hwv hmw2).trans hb')⟩

/-- For `n = 3`, `ChromaticAlg (Fin 3) {3}` is strongly representable (Section 5 prose). -/
theorem isStronglyRepresentable_trichromatic_three :
    RelationAlgebra.IsStronglyRepresentable (ChromaticAlg (Fin 3) {3}) :=
  (isStronglyRepresentable_iff_coloring {3}).mpr
    ⟨Option (ZMod 3), midpointThreeColoring, isStrongColoring_midpointThreeColoring⟩

/-- Section 5 prose (`main.tex` L415): every strong `{3}`-coloring over `Fin 3` has `4` vertices
and is isomorphic to `midpointThreeColoring` on `Option (ZMod 3)`. -/
theorem isStrongColoring_trichromatic_three_unique {V : Type*}
    {c : SimpleGraph.TopEdgeLabeling V (Fin 3)} (hc : IsStrongColoring ({3} : Set ℕ) c) :
    ∃ e : V ≃ Option (ZMod 3), ∀ (x y : V) (hxy : x ≠ y),
      c.get x y hxy = midpointThreeColoring.get (e x) (e y) (e.injective.ne hxy) := by
  classical
  have hc' := (isStrongColoring_iff c).mp hc
  have hsurj := (isSurjectiveColoring_iff c).mp hc'.1
  obtain ⟨v₀⟩ := hsurj.1
  have : Finite V := finite_of_trichromatic_feeble hc'.2.1 v₀
  cases nonempty_fintype V
  have hqual : IsQualColoring {3} c :=
    (coloringRep_isQualRep_iff c).mp ((coloringRep_isStrongSquareRep_iff c).mpr hc).isQualRep
  have hupper : Fintype.card V ≤ 4 := by
    simpa [Fintype.card_fin] using card_sub_one_le_of_qualColoring hqual
  have hlower : 4 ≤ Fintype.card V := by
    obtain ⟨x, y, hxy, hxy0⟩ := hsurj.2 0
    obtain ⟨z₁, hxz₁, hz₁y, hxz₁_c, _⟩ := hc'.2.2 1 2 0
      (by rw [Set.mem_singleton_iff, ncard_triple_eq_three]; decide) x y hxy hxy0
    obtain ⟨z₂, hxz₂, hz₂y, hxz₂_c, _⟩ := hc'.2.2 2 1 0
      (by rw [Set.mem_singleton_iff, ncard_triple_eq_three]; decide) x y hxy hxy0
    have hz₁₂ : z₁ ≠ z₂ := fun h ↦ by subst h; exact absurd (hxz₁_c.symm.trans hxz₂_c) (by decide)
    have hle := Finset.card_le_univ ({x, y, z₁, z₂} : Finset V)
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz₁, hxz₂]),
      Finset.card_insert_of_notMem (by simp [hz₁y.symm, hz₂y.symm]),
      Finset.card_pair hz₁₂] at hle
    exact hle
  have hcardV : Fintype.card V = Fintype.card (Fin 3) + 1 := by simp; omega
  obtain ⟨Q, hQ, e₁, _, _, he₁⟩ := classify_add_one_aux c hqual hcardV v₀
  let eC := (ZMod.finEquiv 3).toEquiv
  have hQ_eq : ∀ a b : Fin 3, eC (Q a b) = midpointQuasigroup 3 (by decide) (eC a) (eC b) := by
    intro a b; by_cases hab : a = b
    · subst hab; rw [((isCommIdempQuasigroup_iff _).mp hQ).2 a,
        ((isCommIdempQuasigroup_iff _).mp (isCommIdempQuasigroup_midpointQuasigroup 3
          (by decide))).2 (eC a)]
    · have hdec : ∀ x y z : Fin 3, x ≠ y → z ≠ x → z ≠ y → z = (x + y) * 2 := by decide
      have hid := ((isCommIdempQuasigroup_iff Q).mp hQ).2
      have hne_a : Q a b ≠ a := fun h ↦ hab (Q.row_injective a (h.trans (hid a).symm)).symm
      have hne_b : Q a b ≠ b := fun h ↦ hab (Q.col_injective b (h.trans (hid b).symm))
      have heq := hdec a b (Q a b) hab hne_a hne_b
      have h2 : (ZMod.finEquiv 3) 2 = (2 : ZMod 3) := by decide
      rw [heq, midpointQuasigroup_apply, two_inv_zmod3]
      change (ZMod.finEquiv 3) ((a + b) * 2) = _
      rw [map_mul, map_add, h2]; rfl
  let e : V ≃ Option (ZMod 3) := e₁.trans (Equiv.optionCongr eC)
  refine ⟨e, fun x y hxy ↦ ?_⟩
  change _ = eC.symm ((quasigroupColoring₂ (midpointQuasigroup 3 (by decide))
    ((isCommIdempQuasigroup_iff _).mp
      (isCommIdempQuasigroup_midpointQuasigroup 3 (by decide))).1).get
    (e x) (e y) (e.injective.ne hxy))
  rw [he₁ x y hxy, ← eC.symm_apply_apply ((quasigroupColoring₂ Q
    ((isCommIdempQuasigroup_iff Q).mp hQ).1).get (e₁ x) (e₁ y) (e₁.injective.ne hxy))]
  apply congrArg eC.symm
  have hneOpt : e₁ x ≠ e₁ y := e₁.injective.ne hxy
  obtain ⟨u, hu⟩ : ∃ u : Option (Fin 3), e₁ x = u := ⟨e₁ x, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Option (Fin 3), e₁ y = v := ⟨e₁ y, rfl⟩
  rcases u with _ | a <;> rcases v with _ | b
  · exact absurd (hu.trans hv.symm) hneOpt
  · rw [edgeLabeling_get_congr (quasigroupColoring₂ Q _) hneOpt (x₂ := none) (y₂ := some b)
        (by simp) hu hv,
      edgeLabeling_get_congr (quasigroupColoring₂ _ _) (e.injective.ne hxy)
        (x₂ := none) (y₂ := some (eC b)) (by simp) (by simp [e, hu]) (by simp [e, hv]),
      quasigroupColoring₂_get_none_some, quasigroupColoring₂_get_none_some]
  · rw [edgeLabeling_get_congr (quasigroupColoring₂ Q _) hneOpt (x₂ := some a) (y₂ := none)
        (by simp) hu hv,
      edgeLabeling_get_congr (quasigroupColoring₂ _ _) (e.injective.ne hxy)
        (x₂ := some (eC a)) (y₂ := none) (by simp) (by simp [e, hu]) (by simp [e, hv]),
      quasigroupColoring₂_get_some_none, quasigroupColoring₂_get_some_none]
  · have hab : a ≠ b := fun h ↦ hneOpt (hu.trans (congrArg some h |>.trans hv.symm))
    rw [edgeLabeling_get_congr (quasigroupColoring₂ Q _) hneOpt (x₂ := some a) (y₂ := some b)
        (fun h ↦ hab (Option.some.inj h)) hu hv,
      edgeLabeling_get_congr (quasigroupColoring₂ _ _) (e.injective.ne hxy)
        (x₂ := some (eC a)) (y₂ := some (eC b)) (fun h ↦ hab (eC.injective (Option.some.inj h)))
        (by simp [e, hu]) (by simp [e, hv]),
      quasigroupColoring₂_get_some_some, quasigroupColoring₂_get_some_some, hQ_eq a b]

/-- Algebraic uniqueness of the strong representation of `ChromaticAlg (Fin 3) {3}` (`E_4^{\{3\}}`,
Section 5 prose). -/
theorem isStrongSquareRep_trichromatic_three_unique {U : Type*}
    {φ : ChromaticAlg (Fin 3) {3} → SetRel U U} (hφ : RelationAlgebra.IsStrongSquareRep φ) :
    ∃ e : U ≃ Option (ZMod 3), ∀ (X : ChromaticAlg (Fin 3) {3}) (x y : U),
      (x, y) ∈ φ X ↔ (e x, e y) ∈ coloringRep midpointThreeColoring X := by
  have _ : Finite (ChromaticAlg (Fin 3) {3}) :=
    Finite.of_injective (fun X : ChromaticAlg (Fin 3) {3} ↦ X.carrier)
      (fun _ _ h ↦ RelationAlgebra.ComplexAlgebra.ext h)
  have hcov := hφ.isHerdMap.isAtomCovering_of_finite
  let c := toEdgeLabeling hφ.isHerdMap hcov
  have hcol : IsStrongColoring ({3} : Set ℕ) c := by
    rw [← coloringRep_isStrongSquareRep_iff (S := {3}) c, coloringRep_toEdgeLabeling]; exact hφ
  obtain ⟨e, he⟩ := isStrongColoring_trichromatic_three_unique hcol
  refine ⟨e, fun X x y ↦ ?_⟩
  rw [← coloringRep_toEdgeLabeling hφ.isHerdMap hcov]
  by_cases hxy : x = y
  · subst hxy; simp [mem_coloringRep]
  · simp only [mem_coloringRep, hxy, e.injective.ne hxy, false_and, false_or]
    exact ⟨fun ⟨h, hx⟩ ↦ ⟨e.injective.ne h, (he x y h) ▸ hx⟩,
      fun ⟨_, hx⟩ ↦ ⟨hxy, (he x y hxy).symm ▸ hx⟩⟩

/-- Whenever `C` has at least four distinct colors, `ChromaticAlg C {3}` fails associativity
(`main.tex` L416, Section 9). -/
theorem chromaticAlg_trichromatic_not_assoc {C : Type u} {c₀ c₁ c₂ c₃ : C}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃) :
    (ChromaticAlg.colorAtom (S := {3}) c₀ ;ᵣ ChromaticAlg.colorAtom c₀) ;ᵣ
        ChromaticAlg.colorAtom c₁ ≠
      ChromaticAlg.colorAtom c₀ ;ᵣ
        (ChromaticAlg.colorAtom c₀ ;ᵣ ChromaticAlg.colorAtom c₁) := by
  let A₀ := ChromaticAlg.colorAtom (S := {3}) c₀
  let A₁ := ChromaticAlg.colorAtom (S := {3}) c₁
  have h00 : A₀ ;ᵣ A₀ = ChromaticAlg.idAtom C {3} := by
    rw [ChromaticAlg.relComp_eq]; ext t
    simp only [RelationAlgebra.ComplexAlgebra.mem_carrier,
      RelationAlgebra.ComplexAlgebra.mem_relComp, A₀, ChromaticAlg.mem_colorAtom,
      ChromaticAlg.mem_idAtom]
    refine ⟨fun ⟨_, rfl, _, rfl, ht⟩ ↦ ?_, fun ht ↦ ht ▸ ⟨.color c₀, rfl, .color c₀, rfl, by
      simp [mem_chromaticAtomStructure_triples_iff]⟩⟩
    cases t with
    | id => rfl
    | color d =>
      rw [mem_chromaticAtomStructure_triples_color, Set.mem_singleton_iff] at ht
      have hle : ({c₀, c₀, d} : Set C).ncard ≤ 2 := by
        simpa [show ({c₀, c₀, d} : Set C) = {c₀, d} by ext x; simp] using
          (Set.ncard_insert_le c₀ {d}).trans (by simp)
      omega
  have h_lhs : (A₀ ;ᵣ A₀) ;ᵣ A₁ = A₁ := by
    rw [h00, ← ChromaticAlg.relId_eq_idAtom, RelationAlgebra.NonAssocRelAlg.relId_comp]
  have hmem_rhs : ChromaticAtom.color c₂ ∈ A₀ ;ᵣ (A₀ ;ᵣ A₁) := by
    rw [ChromaticAlg.relComp_eq, RelationAlgebra.ComplexAlgebra.mem_relComp]
    refine ⟨.color c₀, ChromaticAlg.mem_colorAtom.mpr rfl, .color c₃, ?_, ?_⟩
    · rw [ChromaticAlg.relComp_eq, RelationAlgebra.ComplexAlgebra.mem_relComp]
      exact ⟨.color c₀, ChromaticAlg.mem_colorAtom.mpr rfl, .color c₁,
        ChromaticAlg.mem_colorAtom.mpr rfl, by
          rw [mem_chromaticAtomStructure_triples_color, Set.mem_singleton_iff,
            ncard_triple_eq_three]
          exact ⟨h01, h03, h13⟩⟩
    · rw [mem_chromaticAtomStructure_triples_color, Set.mem_singleton_iff, ncard_triple_eq_three]
      exact ⟨h03, h02, h23.symm⟩
  intro heq
  have hmem_lhs : ChromaticAtom.color c₂ ∈ (A₀ ;ᵣ A₀) ;ᵣ A₁ := heq ▸ hmem_rhs
  rw [h_lhs, ChromaticAlg.mem_colorAtom] at hmem_lhs
  exact h12 (ChromaticAtom.color.inj hmem_lhs).symm

/-- Whenever `C` has at least four distinct colors, `ChromaticAlg C {3}` is not strongly
representable (`main.tex` L416, Section 9). -/
theorem not_isStronglyRepresentable_trichromatic_of_four_colors {C : Type u} {c₀ c₁ c₂ c₃ : C}
    (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h03 : c₀ ≠ c₃)
    (h12 : c₁ ≠ c₂) (h13 : c₁ ≠ c₃) (h23 : c₂ ≠ c₃) :
    ¬ RelationAlgebra.IsStronglyRepresentable (ChromaticAlg C {3}) := fun h ↦
  chromaticAlg_trichromatic_not_assoc h01 h02 h03 h12 h13 h23
    (chromaticAlg_comp_assoc_of_isStronglyRepresentable h _ _ _)

/-- Sharp classification of strong representability for `ChromaticAlg (Fin n) {3}` (`1 ≤ n`,
Section 5 prose and erratum note for `n = 1`): strongly representable iff `n = 1 ∨ n = 3`. -/
theorem isStronglyRepresentable_trichromatic_iff {n : ℕ} (hn : 1 ≤ n) :
    RelationAlgebra.IsStronglyRepresentable (ChromaticAlg (Fin n) {3}) ↔ n = 1 ∨ n = 3 := by
  refine ⟨fun h ↦ ?_, fun h13 ↦ ?_⟩
  · by_cases hn1 : n = 1; · exact Or.inl hn1
    by_cases hn2 : n = 2
    · subst hn2
      exact absurd (isQualitativelyRepresentable_of_isStronglyRepresentable h)
        (by rw [isQualitativelyRepresentable_trichromatic_iff (by omega)]; decide)
    by_cases hn3 : n = 3; · exact Or.inr hn3
    have hn4 : 3 < n := by omega
    exact absurd h (not_isStronglyRepresentable_trichromatic_of_four_colors
      (c₀ := ⟨0, by omega⟩) (c₁ := ⟨1, by omega⟩) (c₂ := ⟨2, by omega⟩) (c₃ := ⟨3, by omega⟩)
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]))
  · rcases h13 with rfl | rfl
    · exact isStronglyRepresentable_trichromatic_one
    · exact isStronglyRepresentable_trichromatic_three

/-- In the `3 ≤ n` regime, `ChromaticAlg (Fin n) {3}` is strongly representable iff `n = 3`. -/
theorem isStronglyRepresentable_trichromatic_iff_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    RelationAlgebra.IsStronglyRepresentable (ChromaticAlg (Fin n) {3}) ↔ n = 3 := by
  rw [isStronglyRepresentable_trichromatic_iff (by omega)]
  exact ⟨fun h ↦ h.resolve_left (by omega), Or.inr⟩

end StrongTrichromatic

end

end Papers.arxiv_2201_03098
