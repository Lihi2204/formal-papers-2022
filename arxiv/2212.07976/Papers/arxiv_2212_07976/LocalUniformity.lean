module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Paquet, "Bi-invariance for Uniform
   Strategies on Event Structures", arXiv:2212.07976 (v4), https://arxiv.org/abs/2212.07976,
   DOI: https://doi.org/10.46298/entics.10498. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07976.Copycat
public import Papers.arxiv_2212_07976.ThinConcurrentGames

/-!
# Local Uniformity, Counterexamples, and Weak Maps of `~`-Strategies

This module completes Section 6 (`§6.2`–`§6.3`) of Hugo Paquet, "Bi-invariance for Uniform
Strategies on Event Structures" (`arXiv:2212.07976v4`), establishing:

1. **Failure of thinness and `~`-receptivity without locality (`§6.2`, Example 3)**:
   `twoMoveBiUniformStrat` on `twoMoveBiGame` generates an isomorphism family
   `uniformIsoFamily twoMoveBiUniformStrat` that is neither thin (`nonlocal_not_thin`) nor
   `~`-receptive (`nonlocal_not_simReceptive`).
2. **Local uniformity implies `~`-strategy axioms (`§6.2`, Proposition 1)**:
   `IsLocalUniform σ` states that whenever `A.negAct α` fixes `σ.proj.mapConfig x` pointwise,
   `σ.phiMap α` fixes `x` pointwise. Under `IsLocalUniform σ`, `uniformIsoFamily σ` is both thin
   (`UniformStrategy.isThin_of_isLocalUniform`) and `~`-receptive
   (`UniformStrategy.isSimReceptive_of_isLocalUniform`), yielding a `~`-strategy
   `UniformStrategy.toSimStrategy` on `A.toThinConcurrentGame` (instantiated in full generality on
   `UniformStrategy.id A` and `uniformCopycat A`).
3. **Properness of the generalization (`§6.2`, prose after Proposition 1)**:
   `exists_uniformStrategy_no_localUniformity` constructs a 6-event game `nonlocalizableGame` and a
   strategy `nonlocalizableStrategy` admitting a `Uniformity` structure (`nonlocalizableUniformity`)
   such that *no* `u : Uniformity nonlocalizableStrategy` satisfies `IsLocalUniform`.
4. **Weak maps of `~`-strategies (`§6.3`, Definition, Lemma, and Corollary)**:
   `SimWeakMap`, uniqueness of the witnessing positive symmetry (`SimWeakMap.posSym_unique`,
   `SimWeakMap.existsUnique_posSym`), category operations on `SimStrategy A`, the induced symmetry
   homomorphism and local positive symmetry of any `UniformWeakMap` (`UniformWeakMap.comm_apply`,
   `UniformWeakMap.toSymHom`, `UniformWeakMap.exists_posSym`), and the functorial passage
   `UniformWeakMap.toSimWeakMap` between locally uniform strategies.

## Source correspondence

References `fscd.tex` (`arXiv:2212.07976v4`):
- `§6.2`, Example `ex:nonlocal` (lines 1161–1186): `nonlocal_not_thin`,
  `nonlocal_not_simReceptive`.
- `§6.2`, Proposition `prop:localequivalence` (lines 1189–1196): `IsLocalUniform`,
  `isLocalUniform_def`, `UniformStrategy.isThin_of_isLocalUniform`,
  `UniformStrategy.isSimReceptive_of_isLocalUniform`, `UniformStrategy.toSimStrategy`,
  `not_isLocalUniform_twoMoveBiUniformStrat`, `isLocalUniform_id`, `isLocalUniform_uniformCopycat`,
  `uniformCopycatSimStrategy`.
- `§6.2`, prose proper-generalization claim (lines 1198–1199): `NonlocalizableEvent`,
  `nonlocalizableGame`, `nonlocalizableStrategy`, `nonlocalizableUniformity`,
  `not_isLocalUniform_nonlocalizable`, `exists_uniformStrategy_no_localUniformity`.
- `§6.3`, Definition, Lemma, and Corollary on weak maps of `~`-strategies (lines 1200–1224):
  `SimWeakMap`, `SimWeakMap.posSym_unique`, `SimWeakMap.existsUnique_posSym`, `SimWeakMap.id`,
  `SimWeakMap.comp`, `instCategorySimStrategy`, `UniformWeakMap.comm_apply`,
  `UniformWeakMap.toSymHom`, `UniformWeakMap.exists_posSym`, `UniformWeakMap.toSimWeakMap`.
-/

@[expose] public section

namespace Papers.arxiv_2212_07976

universe u

/-! ## Example 3 (`§6.2`): Non-thin and non-`~`-receptive uniform strategy -/

/-- Evaluating a configuration isomorphism known to equal `ConfigIso.id x'` fixes every event in
its domain. -/
theorem ConfigIso.eq_id_apply {E : EventStructure.{u}} {θ : ConfigIso E} {x' : Config E}
    (h : θ = ConfigIso.id x') (a : θ.dom.1) : (θ a).1 = a.1 := by
  subst h
  rfl

/-- Congruent pointwise evaluation for equal configuration isomorphisms `θ₁ = θ₂`. -/
theorem ConfigIso.congr_apply {E : EventStructure.{u}} {θ₁ θ₂ : ConfigIso E}
    (h : θ₁ = θ₂) (a : E.Event) (ha₁ : a ∈ θ₁.dom.1) (ha₂ : a ∈ θ₂.dom.1) :
    (θ₁ ⟨a, ha₁⟩).1 = (θ₂ ⟨a, ha₂⟩).1 := by
  subst h
  rfl

/-- Helper building a finite configuration of the discrete 4-event structure `twoMoveBiES` from any
finite subset of `SwapEvent`. -/
def mkTwoMoveBiConfig (s : Set SwapEvent) (hs : s.Finite) : Config twoMoveBiES :=
  ⟨s, hs, fun _ _ ha hba ↦ by change _ = _ at hba; exact hba ▸ ha, fun _ _ _ _ hc ↦ hc⟩

/-- Example 3 (`§6.2`, `ex:nonlocal`, part 1): the isomorphism family generated by
`twoMoveBiUniformStrat` is *not* thin, because restricting `φ_{swap}` to `{(false, +)}` yields the
non-identity bijection `{(false, +)} ≃ {(true, +)}` positively extending `id ∅`. -/
theorem nonlocal_not_thin : ¬ IsThin (uniformIsoFamily twoMoveBiUniformStrat) := by
  intro hthin
  classical
  let e₀ : twoMoveBiES.Event := ⟨false, .pos⟩
  let x₀ : Config twoMoveBiUniformStrat.es := Config.empty twoMoveBiES
  let x₁ : Config twoMoveBiUniformStrat.es :=
    mkTwoMoveBiConfig {e₀} (Set.finite_singleton e₀)
  let α : Equiv.Perm Bool := Equiv.swap false true
  let θ : ConfigIso twoMoveBiUniformStrat.es :=
    ConfigIso.homRestrict (twoMoveBiUniformStrat.phiMap α).toHom x₁
  have hmem : θ ∈ uniformIsoFamily twoMoveBiUniformStrat := ⟨α, rfl, fun _ ↦ rfl⟩
  have hpos : (ConfigIso.id x₀).PosExt θ := by
    refine ⟨⟨fun _ h ↦ False.elim h, fun _ h ↦ False.elim h, fun _ h _ ↦ False.elim h⟩,
      ⟨fun _ h ↦ False.elim h, fun b hb _ ↦ ?_⟩⟩
    have hbe : b = e₀ := hb
    rw [hbe]
    rfl
  rcases hthin x₀ θ hmem hpos with ⟨x', hθ⟩
  have hid : (θ ⟨e₀, Set.mem_singleton e₀⟩).1 = e₀ :=
    ConfigIso.eq_id_apply hθ ⟨e₀, Set.mem_singleton e₀⟩
  have hswap : (θ ⟨e₀, Set.mem_singleton e₀⟩).1 = (⟨true, .pos⟩ : SwapEvent) := by
    change twoMoveBothAut α e₀ = ⟨true, .pos⟩
    rw [twoMoveBothAut_apply]
    exact congrArg (SwapEvent.mk · .pos) (Equiv.swap_apply_left false true)
  have hside := congrArg SwapEvent.side (hid.symm.trans hswap)
  exact Bool.false_ne_true hside

/-- Example 3 (`§6.2`, `ex:nonlocal`, part 2): the isomorphism family generated by
`twoMoveBiUniformStrat` is *not* `~`-receptive over `twoMoveBiUniformStrat.proj`, taking
`x = {(false, +), (true, +)}` and its two one-event negative extensions. -/
theorem nonlocal_not_simReceptive :
    ¬ IsSimReceptive (A := twoMoveBiGame.toThinConcurrentGame)
        (uniformIsoFamily twoMoveBiUniformStrat) twoMoveBiUniformStrat.proj := by
  intro hrec
  classical
  let p₀ : SwapEvent := ⟨false, .pos⟩
  let p₁ : SwapEvent := ⟨true, .pos⟩
  let n₀ : SwapEvent := ⟨false, .neg⟩
  let n₁ : SwapEvent := ⟨true, .neg⟩
  let sx : Set SwapEvent := {p₀, p₁}
  have hsx : sx.Finite := (Set.finite_singleton p₁).insert p₀
  let x : Config twoMoveBiUniformStrat.es := mkTwoMoveBiConfig sx hsx
  let y : Config twoMoveBiUniformStrat.es := mkTwoMoveBiConfig (insert n₀ sx) (hsx.insert n₀)
  let z : Config twoMoveBiUniformStrat.es := mkTwoMoveBiConfig (insert n₁ sx) (hsx.insert n₁)
  have hxy : x ⊆⁻ y := ⟨Set.subset_insert n₀ sx, fun b hb hbx ↦ by
    rcases Set.mem_insert_iff.mp hb with rfl | hmem
    · rfl
    · exact False.elim (hbx hmem)⟩
  have hxz : x ⊆⁻ z := ⟨Set.subset_insert n₁ sx, fun b hb hbx ↦ by
    rcases Set.mem_insert_iff.mp hb with rfl | hmem
    · rfl
    · exact False.elim (hbx hmem)⟩
  let α : Equiv.Perm Bool := Equiv.swap false true
  let θ : ConfigIso twoMoveBiGame.es :=
    ConfigIso.homRestrict (twoMoveBiGame.negAct α).hom y
  have hθ_mem : θ ∈ twoMoveBiGame.toThinConcurrentGame.sym :=
    twoMoveBiGame.toThinConcurrentGame.neg_le ⟨α, rfl, fun _ ↦ rfl⟩
  have hθ_dom : θ.dom = twoMoveBiUniformStrat.proj.mapConfig y :=
    (EventStructure.Hom.mapConfig_id twoMoveBiES y).symm
  have hswap_n₀ : twoMoveBiGame.negAct α n₀ = n₁ :=
    (twoMoveKindAut_apply .neg α (n₀ : twoMoveBiES.Event)).trans
      (congrArg (SwapEvent.mk · .neg) (Equiv.swap_apply_left false true))
  have hfix_p₀ : twoMoveBiGame.negAct α p₀ = p₀ := rfl
  have hfix_p₁ : twoMoveBiGame.negAct α p₁ = p₁ := rfl
  have hneg_y : (twoMoveBiGame.negAct α).hom.mapConfig y = z := by
    refine Config.ext (Set.ext fun ev ↦ ?_)
    constructor
    · rintro ⟨e, he, rfl⟩
      rcases he with rfl | rfl | hp₁
      · exact Or.inl hswap_n₀
      · exact Or.inr (Or.inl hfix_p₀)
      · have hp₁' : e = p₁ := hp₁
        subst hp₁'
        exact Or.inr (Or.inr hfix_p₁)
    · intro hev
      rcases hev with rfl | rfl | hp₁
      · exact ⟨n₀, Or.inl rfl, hswap_n₀⟩
      · exact ⟨p₀, Or.inr (Or.inl rfl), hfix_p₀⟩
      · have hp₁' : ev = p₁ := hp₁
        subst hp₁'
        exact ⟨p₁, Or.inr (Or.inr rfl), hfix_p₁⟩
  have hθ_cod : θ.cod = twoMoveBiUniformStrat.proj.mapConfig z :=
    hneg_y.trans (EventStructure.Hom.mapConfig_id twoMoveBiES z).symm
  have hθ_id : (ConfigIso.id (twoMoveBiUniformStrat.proj.mapConfig x)).RestrictsTo θ := by
    have hpx : twoMoveBiUniformStrat.proj.mapConfig x = x :=
      EventStructure.Hom.mapConfig_id twoMoveBiES x
    refine ⟨hpx.trans_le hxy.le, hpx.trans_le (hxz.le.trans_eq hneg_y.symm), fun a ha _ ↦ ?_⟩
    have hax : a ∈ x.1 := hpx ▸ ha
    rcases hax with rfl | hp₁
    · exact hfix_p₀
    · have hp₁' : a = p₁ := hp₁
      subst hp₁'
      exact hfix_p₁
  rcases hrec x y z hxy hxz θ hθ_mem hθ_dom hθ_cod hθ_id with
    ⟨χ, ⟨γ, _, hχ_app⟩, hχ_dom, _, hχ_id, hχ_im⟩
  let γ' : Equiv.Perm Bool := γ
  have hp₀_x : p₀ ∈ x.1 := Or.inl rfl
  have hp₀_dom : p₀ ∈ χ.dom.1 := hχ_id.dom_le hp₀_x
  have hγ_false_pos : γ' false = false := by
    have h1 : (χ ⟨p₀, hp₀_dom⟩).1 = p₀ := hχ_id.apply hp₀_x
    have h2 : (χ ⟨p₀, hp₀_dom⟩).1 = ⟨γ' false, .pos⟩ :=
      (hχ_app ⟨p₀, hp₀_dom⟩).trans (twoMoveBothAut_apply γ' p₀)
    exact congrArg SwapEvent.side (h2.symm.trans h1)
  have hn₀_y : n₀ ∈ y.1 := Or.inl rfl
  have hn₀_dom : n₀ ∈ χ.dom.1 := hχ_dom.symm ▸ hn₀_y
  have hγ_false_neg : γ' false = true := by
    have him : ((χ.homImage twoMoveBiUniformStrat.proj)
        ⟨twoMoveBiUniformStrat.proj n₀, ⟨n₀, hn₀_dom, rfl⟩⟩).1 = (χ ⟨n₀, hn₀_dom⟩).1 :=
      ConfigIso.homImage_apply χ twoMoveBiUniformStrat.proj ⟨n₀, hn₀_dom⟩
    have heq_θ : ((χ.homImage twoMoveBiUniformStrat.proj)
        ⟨twoMoveBiUniformStrat.proj n₀, ⟨n₀, hn₀_dom, rfl⟩⟩).1 = (θ ⟨n₀, hn₀_y⟩).1 :=
      ConfigIso.congr_apply hχ_im n₀ ⟨n₀, hn₀_dom, rfl⟩ hn₀_y
    have hθ_n₀ : (θ ⟨n₀, hn₀_y⟩).1 = n₁ := hswap_n₀
    have h1 : (χ ⟨n₀, hn₀_dom⟩).1 = n₁ := him.symm.trans (heq_θ.trans hθ_n₀)
    have h2 : (χ ⟨n₀, hn₀_dom⟩).1 = ⟨γ' false, .neg⟩ :=
      (hχ_app ⟨n₀, hn₀_dom⟩).trans (twoMoveBothAut_apply γ' n₀)
    exact congrArg SwapEvent.side (h2.symm.trans h1)
  exact Bool.false_ne_true (hγ_false_pos.symm.trans hγ_false_neg)

/-! ## Proposition 1 (`§6.2`): Local uniformity implies `~`-strategy axioms -/

/-- Uniformity on `σ : UniformStrategy A` is *local* (`§6.2`, Proposition 1) when for every finite
configuration `x` of `σ.es` and every `α : A.Neg`, if `A.negAct α` fixes `σ.proj.mapConfig x`
pointwise, then `σ.phiMap α` fixes `x` pointwise. -/
def IsLocalUniform {A : Game.{u}} (σ : UniformStrategy A) : Prop :=
  ∀ (x : Config σ.es) (α : A.Neg),
    FixesConfig (A.negAct α) (σ.proj.mapConfig x) → ∀ a ∈ x.1, σ.phiMap α a = a

theorem isLocalUniform_def {A : Game.{u}} (σ : UniformStrategy A) :
    IsLocalUniform σ ↔
      ∀ (x : Config σ.es) (α : A.Neg),
        FixesConfig (A.negAct α) (σ.proj.mapConfig x) → ∀ a ∈ x.1, σ.phiMap α a = a :=
  Iff.rfl

/-- Uniformity in Example 3 (`twoMoveBiUniformStrat`) is not local (`fscd.tex`, line 1198). -/
theorem not_isLocalUniform_twoMoveBiUniformStrat : ¬ IsLocalUniform twoMoveBiUniformStrat := by
  intro hloc
  let e₀ : twoMoveBiES.Event := ⟨false, .pos⟩
  let x₁ : Config twoMoveBiUniformStrat.es :=
    mkTwoMoveBiConfig {e₀} (Set.finite_singleton e₀)
  let α : Equiv.Perm Bool := Equiv.swap false true
  have hfix : FixesConfig (twoMoveBiGame.negAct α) (twoMoveBiUniformStrat.proj.mapConfig x₁) := by
    rintro b ⟨a, ha, rfl⟩
    have hae : a = e₀ := ha
    subst hae
    rfl
  have hphi := hloc x₁ α hfix e₀ (Set.mem_singleton e₀)
  have hswap : twoMoveBiUniformStrat.phiMap α e₀ = (⟨true, .pos⟩ : SwapEvent) := by
    change twoMoveBothAut α e₀ = ⟨true, .pos⟩
    rw [twoMoveBothAut_apply]
    exact congrArg (SwapEvent.mk · .pos) (Equiv.swap_apply_left false true)
  exact Bool.false_ne_true (congrArg SwapEvent.side (hphi.symm.trans hswap))

/-- If an endomorphism `f : Hom E E` fixes every event of `x : Config E`, then `f.mapConfig x = x`.
-/
lemma mapConfig_eq_self_of_fixes {E : EventStructure.{u}} {f : EventStructure.Hom E E}
    {x : Config E} (hfix : ∀ a ∈ x.1, f a = a) : f.mapConfig x = x := by
  refine Config.ext (Set.ext fun a ↦ ?_)
  simp only [EventStructure.Hom.mem_mapConfig_iff]
  exact ⟨fun ⟨b, hb, hba⟩ ↦ (hba.symm.trans (hfix b hb)) ▸ hb, fun ha ↦ ⟨a, ha, hfix a ha⟩⟩

/-- Proposition 1, part 1 (`§6.2`, `prop:localequivalence`): if uniformity on `σ` is local, then
`uniformIsoFamily σ` satisfies thinness. -/
theorem UniformStrategy.isThin_of_isLocalUniform {A : Game.{u}} (σ : UniformStrategy A)
    (hloc : IsLocalUniform σ) : IsThin (uniformIsoFamily σ) := by
  rintro x θ ⟨α, hcod, happ⟩ ⟨hres, hx_pos⟩
  let β := (σ.phiMap α).posIndex θ.dom
  have hphi_x : ∀ a ∈ x.1, σ.phiMap α a = a := fun a ha ↦
    (happ ⟨a, hres.dom_le ha⟩).symm.trans (hres.apply ha)
  have heq_px : ∀ b ∈ (σ.proj.mapConfig x).1, A.negAct α b = A.posAct β b := by
    rintro b ⟨a, ha, rfl⟩
    have hc : A.posAct β (σ.proj (σ.phiMap α a)) = A.negAct α (σ.proj a) :=
      σ.unif.diagram_comm α θ.dom (hres.dom_le ha)
    rw [hphi_x a ha] at hc
    exact hc.symm
  have hfix_px : FixesConfig (A.negAct α) (σ.proj.mapConfig x) :=
    (fixesConfig_of_eqOn_of_isNegAut_of_isPosAut (A.isNegAction α) (A.isPosAction β) heq_px).1
  have hfix_pdom : FixesConfig (A.negAct α) (σ.proj.mapConfig θ.dom) :=
    A.isNegAction α hfix_px (σ.proj.map_posExt hx_pos)
  have hphi_dom : ∀ a ∈ θ.dom.1, σ.phiMap α a = a := hloc θ.dom α hfix_pdom
  have hcod_eq : θ.cod = θ.dom :=
    hcod.symm.trans (mapConfig_eq_self_of_fixes hphi_dom)
  refine ⟨θ.dom, ConfigIso.ext_apply rfl hcod_eq fun a ha₁ _ ↦ ?_⟩
  exact (happ ⟨a, ha₁⟩).trans (hphi_dom a ha₁)

/-- Proposition 1, part 2 (`§6.2`, `prop:localequivalence`): if uniformity on `σ` is local, then
`uniformIsoFamily σ` satisfies `~`-receptivity over `σ.proj` into `A.toThinConcurrentGame`. -/
theorem UniformStrategy.isSimReceptive_of_isLocalUniform {A : Game.{u}} (σ : UniformStrategy A)
    (hloc : IsLocalUniform σ) :
    IsSimReceptive (A := A.toThinConcurrentGame) (uniformIsoFamily σ) σ.proj := by
  rintro x y z hxy hxz θ ⟨⟨β', α'⟩, hzcod, hzapp⟩ hdom hcod hid
  classical
  let p := A.distLaw.dual (β', α')
  have hdual : A.zappaHom ⟨β', α'⟩ = A.negAct p.1 * A.posAct p.2 := by
    rw [A.zappaHom_apply]
    exact A.act_dist_dual_aut β' α'
  have heq_px : ∀ b ∈ (σ.proj.mapConfig x).1, A.negAct p.1⁻¹ b = A.posAct p.2 b := by
    intro b hb
    have h1 : A.zappaHom ⟨β', α'⟩ b = b :=
      (hzapp ⟨b, hid.dom_le hb⟩).symm.trans (hid.apply hb)
    rw [hdual, EventStructure.Aut.mul_apply] at h1
    have h2 := congrArg (fun e ↦ A.negAct p.1⁻¹ e) h1
    simpa only [A.negAct_inv_apply] using h2.symm
  have hfix_both := fixesConfig_of_eqOn_of_isNegAut_of_isPosAut
    (A.isNegAction p.1⁻¹) (A.isPosAction p.2) heq_px
  have hfix_neg_px : FixesConfig (A.negAct p.1) (σ.proj.mapConfig x) :=
    fixesConfig_inv_iff.mp ((map_inv A.negAct p.1) ▸ hfix_both.1)
  have hfix_pos_py : FixesConfig (A.posAct p.2) (σ.proj.mapConfig y) :=
    A.isPosAction p.2 hfix_both.2 (σ.proj.map_negExt hxy)
  have hθ_neg : ∀ b : θ.dom.1, (θ b).1 = A.negAct p.1 b.1 := fun b ↦
    (hzapp b).trans (by
      rw [hdual, EventStructure.Aut.mul_apply]
      exact congrArg (fun e ↦ A.negAct p.1 e) (hfix_pos_py b.1 (hdom ▸ b.2)))
  have hpz_eq : σ.proj.mapConfig z = A.negActConfig p.1 (σ.proj.mapConfig y) := by
    have h1 : A.zappaHom ⟨β', α'⟩ • (σ.proj.mapConfig y) = σ.proj.mapConfig z :=
      hdom ▸ hzcod.trans hcod
    rw [← h1, EventStructure.Aut.smul_config_def, hdual, ← EventStructure.Aut.smul_config_def,
      mul_smul, hfix_pos_py.smul_eq]
    rfl
  have hphi_x : ∀ a ∈ x.1, σ.phiMap p.1 a = a := hloc x p.1 hfix_neg_px
  let y' : Config σ.es := (σ.phiMap p.1).toHom.mapConfig y
  let β : A.Pos := (σ.phiMap p.1).posIndex y
  have hxy' : x ⊆⁻ y' := by
    have hmx : (σ.phiMap p.1).toHom.mapConfig x = x := mapConfig_eq_self_of_fixes hphi_x
    exact hmx ▸ (σ.phiMap p.1).toHom.map_negExt hxy
  have hfix_β_px : FixesConfig (A.posAct β) (σ.proj.mapConfig x) := by
    rintro b ⟨a, ha, rfl⟩
    have hc : A.posAct β (σ.proj (σ.phiMap p.1 a)) = A.negAct p.1 (σ.proj a) :=
      σ.unif.diagram_comm p.1 y (hxy.le ha)
    rw [hphi_x a ha, hfix_neg_px (σ.proj a) ⟨a, ha, rfl⟩] at hc
    exact hc
  have hfix_β_py' : FixesConfig (A.posAct β) (σ.proj.mapConfig y') :=
    A.isPosAction β hfix_β_px (σ.proj.map_negExt hxy')
  have hpy'_eq_pz : σ.proj.mapConfig y' = σ.proj.mapConfig z := by
    have hmc := (σ.phiMap p.1).mapConfig_comm y
    have hmc' : A.posActConfig β (σ.proj.mapConfig y') =
        A.negActConfig p.1 (σ.proj.mapConfig y) :=
      hmc.trans (EventStructure.Hom.mapConfig_comp σ.proj (A.negAct p.1).hom y)
    have hsmul : A.posActConfig β (σ.proj.mapConfig y') = σ.proj.mapConfig y' :=
      hfix_β_py'.smul_eq
    exact hsmul.symm.trans (hmc'.trans hpz_eq.symm)
  have hy'_eq_z : y' = z := by
    obtain ⟨w, _, hw_uniq⟩ :=
      σ.toStrategy.isStrategy.receptive x (σ.proj.mapConfig z) (σ.proj.map_negExt hxz)
    exact (hw_uniq y' ⟨hxy'.le, hpy'_eq_pz⟩).trans (hw_uniq z ⟨hxz.le, rfl⟩).symm
  let χ : ConfigIso σ.es := ConfigIso.homRestrict (σ.phiMap p.1).toHom y
  refine ⟨χ, ⟨p.1, rfl, fun _ ↦ rfl⟩, rfl, hy'_eq_z,
    ⟨hxy.le, hxy'.le, fun a ha _ ↦ hphi_x a ha⟩, ?_⟩
  refine ConfigIso.ext_apply hdom.symm (hpy'_eq_pz.trans hcod.symm) fun b hb₁ hb₂ ↦ ?_
  rcases hb₁ with ⟨a, ha, rfl⟩
  have him : ((χ.homImage σ.proj) ⟨σ.proj a, ⟨a, ha, rfl⟩⟩).1 = σ.proj (σ.phiMap p.1 a) :=
    ConfigIso.homImage_apply χ σ.proj ⟨a, ha⟩
  have hmem_py' : σ.proj (σ.phiMap p.1 a) ∈ (σ.proj.mapConfig y').1 :=
    ⟨σ.phiMap p.1 a, ⟨a, ha, rfl⟩, rfl⟩
  have hproj_eq : σ.proj (σ.phiMap p.1 a) = A.negAct p.1 (σ.proj a) :=
    (hfix_β_py' _ hmem_py').symm.trans (σ.unif.diagram_comm p.1 y ha)
  exact him.trans (hproj_eq.trans (hθ_neg ⟨σ.proj a, hb₂⟩).symm)

/-- Proposition 1 (`§6.2`, `prop:localequivalence`): every uniform strategy `σ` whose uniformity is
local induces a `~`-strategy `σ.toSimStrategy hloc` (`⟦σ⟧_φ`) on `A.toThinConcurrentGame`. -/
def UniformStrategy.toSimStrategy {A : Game.{u}} (σ : UniformStrategy A)
    (hloc : IsLocalUniform σ) : SimStrategy A.toThinConcurrentGame where
  es := σ.es
  sym := uniformIsoFamily σ
  proj := σ.proj
  isStrategy := σ.toStrategy.isStrategy
  map_sym hθ := (uniformSymHom σ).map_sym hθ
  thin := σ.isThin_of_isLocalUniform hloc
  simReceptive := σ.isSimReceptive_of_isLocalUniform hloc

/-- The canonical uniform identity strategy `UniformStrategy.id A` is locally uniform on every game
`A`. -/
theorem isLocalUniform_id (A : Game.{u}) : IsLocalUniform (UniformStrategy.id A) := by
  intro x α hfix a ha
  exact hfix a ⟨a, ha, rfl⟩

/-- The uniform copycat strategy `uniformCopycat A` (`§5`) is locally uniform on *every* game `A`.
-/
theorem isLocalUniform_uniformCopycat (A : Game.{u}) : IsLocalUniform (uniformCopycat A) := by
  intro x g hfix
  let β : A.Pos := g.1
  let α : A.Neg := g.2
  have hcfg := (isConfig_copycatES_iff A.es x.1).mp x.2
  rcases hcfg with ⟨hz_par, hpos_link, hneg_link⟩
  let x₀ : Config A.es :=
    ⟨{a | Sum.inl a ∈ x.1},
      ⟨hz_par.1.preimage Sum.inl_injective.injOn,
        fun ⦃_ _⦄ ha hba ↦
          hz_par.2.1 ha ((EventStructure.par_inl_le_inl_iff (A := A.es.dual) (B := A.es)).mpr hba),
        fun ⦃_ _⦄ ha hb hc ↦
          hz_par.2.2 ha hb
            ((EventStructure.par_conflict_inl_inl_iff (A := A.es.dual) (B := A.es)).mpr hc)⟩⟩
  let x₁ : Config A.es :=
    ⟨{a | Sum.inr a ∈ x.1},
      ⟨hz_par.1.preimage Sum.inr_injective.injOn,
        fun ⦃_ _⦄ ha hba ↦
          hz_par.2.1 ha ((EventStructure.par_inr_le_inr_iff (A := A.es.dual) (B := A.es)).mpr hba),
        fun ⦃_ _⦄ ha hb hc ↦
          hz_par.2.2 ha hb
            ((EventStructure.par_conflict_inr_inr_iff (A := A.es.dual) (B := A.es)).mpr hc)⟩⟩
  let w : Config A.es :=
    ⟨x₀.1 ∩ x₁.1,
      ⟨x₀.2.1.subset Set.inter_subset_left,
        fun ⦃_ _⦄ ⟨ha₀, ha₁⟩ hba ↦ ⟨x₀.downClosed ha₀ hba, x₁.downClosed ha₁ hba⟩,
        fun ⦃_ _⦄ ha hb hc ↦ x₀.conflictFree ha.1 hb.1 hc⟩⟩
  have hw_pos : w ⊆⁺ x₀ := ⟨Set.inter_subset_left, fun a ha₀ haw ↦ by
    cases hpol : A.es.pol a with
    | pos => rfl
    | neg => exact False.elim (haw ⟨ha₀, hneg_link a ha₀ hpol⟩)⟩
  have hw_neg : w ⊆⁻ x₁ := ⟨Set.inter_subset_right, fun a ha₁ haw ↦ by
    cases hpol : A.es.pol a with
    | neg => rfl
    | pos => exact False.elim (haw ⟨hpos_link a ha₁ hpol, ha₁⟩)⟩
  have hfix_β_x₀ : FixesConfig (A.posAct β) x₀ := fun a ha₀ ↦ by
    have h := hfix (Sum.inl a) ⟨Sum.inl a, ha₀, rfl⟩
    exact Sum.inl.inj h
  have hfix_α_x₁ : FixesConfig (A.negAct α) x₁ := fun a ha₁ ↦ by
    have h := hfix (Sum.inr a) ⟨Sum.inr a, ha₁, rfl⟩
    exact Sum.inr.inj h
  let p := A.distLaw (α, β⁻¹)
  have heq_w : ∀ a ∈ w.1, A.negAct p.2 a = A.posAct p.1⁻¹ a := fun a ⟨ha₀, ha₁⟩ ↦ by
    have htw := congrArg (fun f : EventStructure.Aut A.es ↦ f a) (copycatTwist_eq_pos_mul_neg A β α)
    change A.negAct p.2 (A.posAct β a) = A.posAct p.1⁻¹ (A.negAct α a) at htw
    rw [hfix_β_x₀ a ha₀, hfix_α_x₁ a ha₁] at htw
    exact htw
  have hfix_w := fixesConfig_of_eqOn_of_isNegAut_of_isPosAut
    (A.isNegAction p.2) (A.isPosAction p.1⁻¹) heq_w
  have hfix_p2_x₀ : FixesConfig (A.negAct p.2) x₀ := A.isNegAction p.2 hfix_w.1 hw_pos
  have hfix_p1_x₁ : FixesConfig (A.posAct p.1⁻¹) x₁ := A.isPosAction p.1⁻¹ hfix_w.2 hw_neg
  intro e he
  cases e with
  | inl a =>
    refine congrArg Sum.inl ?_
    change copycatTwist A β α a = a
    change A.negAct p.2 (A.posAct β a) = a
    rw [hfix_β_x₀ a he, hfix_p2_x₀ a he]
  | inr a =>
    refine congrArg Sum.inr ?_
    change copycatTwist A β α a = a
    rw [copycatTwist_eq_pos_mul_neg A β α, EventStructure.Aut.mul_apply]
    change A.posAct p.1⁻¹ (A.negAct α a) = a
    rw [hfix_α_x₁ a he, hfix_p1_x₁ a he]

/-- The `~`-strategy `⟦cc_A⟧` on `(A.dual.par A).toThinConcurrentGame` induced by `uniformCopycat A`
via Proposition 1. -/
def uniformCopycatSimStrategy (A : Game.{u}) :
    SimStrategy (A.dual.par A).toThinConcurrentGame :=
  (uniformCopycat A).toSimStrategy (isLocalUniform_uniformCopycat A)

/-! ## Non-localizable uniform strategy (`§6.2`, proper generalization) -/

/-- Events of the 6-event game `nonlocalizableGame`: for each side `b : Bool`, an Opponent move
`opp b`, a causally dependent Player move `resp b` (`opp b < resp b`), and an independent minimal
Player move `choice b`. -/
inductive NonlocalizableEvent : Type
  | opp (side : Bool)
  | resp (side : Bool)
  | choice (side : Bool)
  deriving DecidableEq

namespace NonlocalizableEvent

/-- Causal order on `NonlocalizableEvent`: reflexivity plus `opp b ≤ resp b`. -/
def le : NonlocalizableEvent → NonlocalizableEvent → Prop
  | x, y => x = y ∨ ∃ b : Bool, x = opp b ∧ y = resp b

theorem le_refl (x : NonlocalizableEvent) : le x x :=
  Or.inl rfl

theorem le_trans {x y z : NonlocalizableEvent} (hxy : le x y) (hyz : le y z) : le x z := by
  rcases hxy with rfl | ⟨b, rfl, rfl⟩
  · exact hyz
  · rcases hyz with rfl | ⟨b', hb', _⟩
    · exact Or.inr ⟨b, rfl, rfl⟩
    · cases hb'

theorem le_antisymm {x y : NonlocalizableEvent} (hxy : le x y) (hyx : le y x) : x = y := by
  rcases hxy with rfl | ⟨b, rfl, rfl⟩
  · rfl
  · rcases hyx with h | ⟨_, hb, _⟩
    · exact h.symm
    · cases hb

/-- Polarity on `NonlocalizableEvent`: `opp b` is negative; `resp b` and `choice b` are positive.
-/
def pol : NonlocalizableEvent → Polarity
  | opp _ => .neg
  | resp _ => .pos
  | choice _ => .pos

/-- Enumeration showing `NonlocalizableEvent` is finite (`Equiv` to `Bool × Fin 3`). -/
def equivBoolFin3 : NonlocalizableEvent ≃ Bool × Fin 3 where
  toFun
    | opp b => (b, 0)
    | resp b => (b, 1)
    | choice b => (b, 2)
  invFun
    | (b, ⟨0, _⟩) => opp b
    | (b, ⟨1, _⟩) => resp b
    | (b, ⟨2, _⟩) => choice b
  left_inv x := by cases x <;> rfl
  right_inv := by
    rintro ⟨b, ⟨n, hn⟩⟩
    rcases n with _ | _ | _ | n
    · rfl
    · rfl
    · rfl
    · omega

instance instFintype : Fintype NonlocalizableEvent :=
  Fintype.ofEquiv (Bool × Fin 3) equivBoolFin3.symm

end NonlocalizableEvent

/-- Underlying conflict-free 6-event structure of `nonlocalizableGame`. -/
def nonlocalizableGameES : EventStructure.{0} where
  Event := NonlocalizableEvent
  partialOrder :=
    { le := NonlocalizableEvent.le
      lt := fun x y ↦ NonlocalizableEvent.le x y ∧ ¬ NonlocalizableEvent.le y x
      le_refl := NonlocalizableEvent.le_refl
      le_trans := @NonlocalizableEvent.le_trans
      lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl
      le_antisymm := @NonlocalizableEvent.le_antisymm }
  finite_causes _ := Set.toFinite _
  pol := NonlocalizableEvent.pol
  conflict _ _ := False
  conflict_irrefl _ h := h
  conflict_symm h := h
  conflict_hereditary _ h := h

/-- Underlying bijection on `NonlocalizableEvent` for `nonlocalizableNegAut`. -/
def nonlocalizableNegFun (α : Equiv.Perm Bool) : NonlocalizableEvent → NonlocalizableEvent
  | .opp b => .opp (α b)
  | .resp b => .resp (α b)
  | .choice b => .choice b

/-- Negative automorphism action on `nonlocalizableGameES`: `α : Equiv.Perm Bool` permutes
`(opp b, resp b)` and fixes `choice b`. -/
def nonlocalizableNegAut (α : Equiv.Perm Bool) : EventStructure.Aut nonlocalizableGameES :=
  let e : nonlocalizableGameES.Event ≃ nonlocalizableGameES.Event :=
    { toFun := nonlocalizableNegFun α
      invFun := nonlocalizableNegFun α⁻¹
      left_inv := fun ev ↦ by
        cases ev with
        | opp b => exact congrArg NonlocalizableEvent.opp (α.left_inv b)
        | resp b => exact congrArg NonlocalizableEvent.resp (α.left_inv b)
        | choice _ => rfl
      right_inv := fun ev ↦ by
        cases ev with
        | opp b => exact congrArg NonlocalizableEvent.opp (α.right_inv b)
        | resp b => exact congrArg NonlocalizableEvent.resp (α.right_inv b)
        | choice _ => rfl }
  EventStructure.Aut.ofOrderConflictEquiv e
    (fun ev ↦ by cases ev <;> rfl)
    (fun {e₁ e₂} ↦ by
      change NonlocalizableEvent.le (nonlocalizableNegFun α e₁) (nonlocalizableNegFun α e₂) ↔
        NonlocalizableEvent.le e₁ e₂
      cases e₁ <;> cases e₂ <;> simp [nonlocalizableNegFun, NonlocalizableEvent.le])
    (fun {_ _} ↦ Iff.rfl)

/-- Underlying bijection on `NonlocalizableEvent` for `nonlocalizablePosAut`. -/
def nonlocalizablePosFun (β : Equiv.Perm Bool) : NonlocalizableEvent → NonlocalizableEvent
  | .opp b => .opp b
  | .resp b => .resp b
  | .choice b => .choice (β b)

/-- Positive automorphism action on `nonlocalizableGameES`: `β : Equiv.Perm Bool` permutes
`choice b` and fixes `opp b` and `resp b`. -/
def nonlocalizablePosAut (β : Equiv.Perm Bool) : EventStructure.Aut nonlocalizableGameES :=
  let e : nonlocalizableGameES.Event ≃ nonlocalizableGameES.Event :=
    { toFun := nonlocalizablePosFun β
      invFun := nonlocalizablePosFun β⁻¹
      left_inv := fun ev ↦ by
        cases ev with
        | opp _ => rfl
        | resp _ => rfl
        | choice b => exact congrArg NonlocalizableEvent.choice (β.left_inv b)
      right_inv := fun ev ↦ by
        cases ev with
        | opp _ => rfl
        | resp _ => rfl
        | choice b => exact congrArg NonlocalizableEvent.choice (β.right_inv b) }
  EventStructure.Aut.ofOrderConflictEquiv e
    (fun ev ↦ by cases ev <;> rfl)
    (fun {e₁ e₂} ↦ by
      change NonlocalizableEvent.le (nonlocalizablePosFun β e₁) (nonlocalizablePosFun β e₂) ↔
        NonlocalizableEvent.le e₁ e₂
      cases e₁ <;> cases e₂ <;> simp [nonlocalizablePosFun, NonlocalizableEvent.le])
    (fun {_ _} ↦ Iff.rfl)

/-- 6-event game witnessing that not every uniform strategy admits a local uniformity structure. -/
def nonlocalizableGame : Game.{0} where
  es := nonlocalizableGameES
  Neg := Equiv.Perm Bool
  Pos := Equiv.Perm Bool
  negAct :=
    { toFun := nonlocalizableNegAut
      map_one' := EventStructure.Aut.ext fun ev ↦ by
        cases ev <;> rfl
      map_mul' := fun α₁ α₂ ↦ EventStructure.Aut.ext fun ev ↦ by
        cases ev <;> rfl }
  posAct :=
    { toFun := nonlocalizablePosAut
      map_one' := EventStructure.Aut.ext fun ev ↦ by
        cases ev <;> rfl
      map_mul' := fun β₁ β₂ ↦ EventStructure.Aut.ext fun ev ↦ by
        cases ev <;> rfl }
  isNegAction := fun α x y hx hxy ev he ↦ by
    cases ev with
    | opp b =>
      refine hx (.opp b) ?_
      by_contra hnx
      exact Polarity.noConfusion (hxy.2 (.opp b) he hnx)
    | resp b =>
      have hopp_y : NonlocalizableEvent.opp b ∈ y.1 :=
        y.downClosed he (Or.inr ⟨b, rfl, rfl⟩)
      have hopp_x : NonlocalizableEvent.opp b ∈ x.1 := by
        by_contra hnx
        exact Polarity.noConfusion (hxy.2 (.opp b) hopp_y hnx)
      have hfix_opp : NonlocalizableEvent.opp (α b) = .opp b := hx (.opp b) hopp_x
      exact congrArg NonlocalizableEvent.resp (NonlocalizableEvent.opp.inj hfix_opp)
    | choice _ => rfl
  isPosAction := fun β x y hx hxy ev he ↦ by
    cases ev with
    | opp _ => rfl
    | resp _ => rfl
    | choice b =>
      refine hx (.choice b) ?_
      by_contra hnx
      exact Polarity.noConfusion (hxy.2 (.choice b) he hnx)
  distLaw := GroupDistLaw.trivial (Equiv.Perm Bool) (Equiv.Perm Bool)
  act_dist := fun _ _ ev ↦ by cases ev <;> rfl

/-- Cross-conflict relation on `NonlocalizableEvent` used by `nonlocalizableStrategy`: `choice b`
conflicts with `resp (!b)`, coupling Player's initial choice `choice b` with Opponent's branch `b`
without adding positive causal dependencies. -/
def nonlocalizableConflict : NonlocalizableEvent → NonlocalizableEvent → Prop
  | .choice b₁, .resp b₂ => b₁ ≠ b₂
  | .resp b₁, .choice b₂ => b₁ ≠ b₂
  | _, _ => False

/-- Underlying event structure of `nonlocalizableStrategy`: same events, causal order, and polarity
as `nonlocalizableGameES`, with cross-conflict `choice b # resp (!b)`. -/
def nonlocalizableStratES : EventStructure.{0} where
  Event := NonlocalizableEvent
  partialOrder := nonlocalizableGameES.partialOrder
  finite_causes _ := Set.toFinite _
  pol := NonlocalizableEvent.pol
  conflict := nonlocalizableConflict
  conflict_irrefl ev h := by cases ev <;> exact h
  conflict_symm {e₁ e₂} h := by
    cases e₁ <;> cases e₂ <;> first | exact h | exact Ne.symm h
  conflict_hereditary {e₁ e₁' e₂} hle hc := by
    rcases hle with rfl | ⟨b, rfl, rfl⟩
    · exact hc
    · cases e₂ <;> exact False.elim hc

/-- Identity-on-events projection map `nonlocalizableStratES → nonlocalizableGameES`. -/
def nonlocalizableProj : EventStructure.Hom nonlocalizableStratES nonlocalizableGameES where
  toFun := id
  map_pol _ := rfl
  map_config x :=
    ⟨x.2.1.image id,
      fun ⦃c b⦄ ⟨a, ha, h_eq⟩ hba ↦ by
        have hca : a = c := h_eq
        exact ⟨b, x.downClosed ha (hca.symm ▸ hba), rfl⟩,
      fun ⦃_ _⦄ _ _ hc ↦ hc⟩
  injOn_config _ _ _ _ _ h := h

/-- Strategy on `nonlocalizableGame` with projection `nonlocalizableProj`. -/
def nonlocalizableStrategy : Strategy nonlocalizableGame where
  es := nonlocalizableStratES
  proj := nonlocalizableProj
  isStrategy :=
    { receptive := fun x z hz ↦ by
        have hcf : IsConflictFree nonlocalizableStratES z.1 := by
          intro e₁ e₂ he₁ he₂ hc
          have hmem_x : ∀ e, e ∈ z.1 → NonlocalizableEvent.pol e = .pos → e ∈ x.1 := by
            intro e he hpol
            by_contra hnx
            have hneg : nonlocalizableGameES.pol e = .neg := by
              refine hz.2 e he ?_
              rintro ⟨a, ha, h_eq⟩
              exact hnx (h_eq ▸ ha)
            exact Polarity.noConfusion (hpol.symm.trans hneg)
          cases e₁ <;> cases e₂ <;> try exact False.elim hc
          · exact x.conflictFree (hmem_x _ he₁ rfl) (hmem_x _ he₂ rfl) hc
          · exact x.conflictFree (hmem_x _ he₁ rfl) (hmem_x _ he₂ rfl) hc
        let y : Config nonlocalizableStratES := ⟨z.1, ⟨z.2.1, z.2.2.1, hcf⟩⟩
        have hpy : nonlocalizableProj.mapConfig y = z :=
          Config.ext (Set.ext fun e ↦ ⟨fun ⟨a, ha, h_eq⟩ ↦ h_eq ▸ ha, fun he ↦ ⟨e, he, rfl⟩⟩)
        refine ⟨y, ⟨fun a ha ↦ hz.le ⟨a, ha, rfl⟩, hpy⟩, fun y' ⟨_, hy'⟩ ↦ ?_⟩
        refine Config.ext (Set.ext fun e ↦ ?_)
        have h := Set.ext_iff.mp (congrArg Subtype.val hy') e
        exact ⟨fun he ↦ h.mp ⟨e, he, rfl⟩,
          fun he ↦ by rcases h.mpr he with ⟨a, ha, h_eq⟩; exact h_eq ▸ ha⟩
      courteous := fun x z hz ↦ by
        have hsub : z.1 ⊆ x.1 := fun e he ↦ by
          rcases hz.le he with ⟨a, ha, h_eq⟩
          exact h_eq ▸ ha
        let y : Config nonlocalizableStratES :=
          ⟨z.1, ⟨z.2.1, z.2.2.1, fun _ _ ha hb hc ↦ x.conflictFree (hsub ha) (hsub hb) hc⟩⟩
        exact ⟨y, hsub,
          Config.ext (Set.ext fun e ↦ ⟨fun ⟨a, ha, h_eq⟩ ↦ h_eq ▸ ha, fun he ↦ ⟨e, he, rfl⟩⟩)⟩ }

/-- Underlying bijection on `NonlocalizableEvent` permuting all three families by `α`. -/
def nonlocalizableFullFun (α : Equiv.Perm Bool) : NonlocalizableEvent → NonlocalizableEvent
  | .opp b => .opp (α b)
  | .resp b => .resp (α b)
  | .choice b => .choice (α b)

/-- Automorphism of `nonlocalizableStratES` permuting all three event families `(opp, resp, choice)`
simultaneously by `α : Equiv.Perm Bool`. -/
def nonlocalizableFullAut (α : Equiv.Perm Bool) : EventStructure.Aut nonlocalizableStratES :=
  let e : nonlocalizableStratES.Event ≃ nonlocalizableStratES.Event :=
    { toFun := nonlocalizableFullFun α
      invFun := nonlocalizableFullFun α⁻¹
      left_inv := fun ev ↦ by
        cases ev with
        | opp b => exact congrArg NonlocalizableEvent.opp (α.left_inv b)
        | resp b => exact congrArg NonlocalizableEvent.resp (α.left_inv b)
        | choice b => exact congrArg NonlocalizableEvent.choice (α.left_inv b)
      right_inv := fun ev ↦ by
        cases ev with
        | opp b => exact congrArg NonlocalizableEvent.opp (α.right_inv b)
        | resp b => exact congrArg NonlocalizableEvent.resp (α.right_inv b)
        | choice b => exact congrArg NonlocalizableEvent.choice (α.right_inv b) }
  EventStructure.Aut.ofOrderConflictEquiv e
    (fun ev ↦ by cases ev <;> rfl)
    (fun {e₁ e₂} ↦ by
      change NonlocalizableEvent.le (nonlocalizableFullFun α e₁) (nonlocalizableFullFun α e₂) ↔
        NonlocalizableEvent.le e₁ e₂
      cases e₁ <;> cases e₂ <;> simp [nonlocalizableFullFun, NonlocalizableEvent.le])
    (fun {e₁ e₂} ↦ by
      change nonlocalizableConflict (nonlocalizableFullFun α e₁) (nonlocalizableFullFun α e₂) ↔
        nonlocalizableConflict e₁ e₂
      cases e₁ <;> cases e₂ <;> simp [nonlocalizableFullFun, nonlocalizableConflict])

/-- Uniformity structure on `nonlocalizableStrategy` permuting all three event families with
positive response `α⁻¹`. -/
def nonlocalizableUniformity : Uniformity nonlocalizableStrategy where
  map α :=
    { toHom := (nonlocalizableFullAut α).hom
      posIndex := fun _ ↦ (α⁻¹ : Equiv.Perm Bool)
      comm := fun _ ev _ ↦ by
        let α' : Equiv.Perm Bool := α
        cases ev with
        | opp _ => rfl
        | resp _ => rfl
        | choice b => exact congrArg NonlocalizableEvent.choice (α'.left_inv b) }
  unit x := by
    let x' : Config nonlocalizableStratES := x
    change ((1 : Equiv.Perm Bool)⁻¹, (nonlocalizableFullAut 1).hom.mapConfig x') = (1, x')
    refine Prod.ext inv_one (mapConfig_eq_self_of_fixes fun ev _ ↦ ?_)
    cases ev <;> rfl
  assoc α' α x := by
    let α₁ : Equiv.Perm Bool := α'
    let α₀ : Equiv.Perm Bool := α
    let x' : Config nonlocalizableStratES := x
    change ((α₁ * α₀)⁻¹, (nonlocalizableFullAut (α₁ * α₀)).hom.mapConfig x') =
      let r := GroupDistLaw.trivial (Equiv.Perm Bool) (Equiv.Perm Bool) (α₁, α₀⁻¹)
      (r.1 * r.2⁻¹,
        (nonlocalizableFullAut r.2).hom.mapConfig ((nonlocalizableFullAut α₀).hom.mapConfig x'))
    rw [GroupDistLaw.trivial_apply]
    dsimp only
    rw [mul_inv_rev]
    refine Prod.ext rfl ?_
    have hmul : (nonlocalizableFullAut (α₁ * α₀)).hom =
        EventStructure.Hom.comp (nonlocalizableFullAut α₁).hom (nonlocalizableFullAut α₀).hom :=
      EventStructure.Hom.ext fun e ↦ by cases e <;> rfl
    rw [hmul, EventStructure.Hom.mapConfig_comp]

/-- *No* uniformity structure on `nonlocalizableStrategy` is local: any local uniformity must fix
`choice false` on `{choice false}` yet map `resp false ↦ resp true` on
`{choice false, opp false, resp false}`, creating the conflict `choice false # resp true`. -/
theorem not_isLocalUniform_nonlocalizable (u : Uniformity nonlocalizableStrategy) :
    ¬ IsLocalUniform ⟨nonlocalizableStrategy, u⟩ := by
  intro hloc
  let α : Equiv.Perm Bool := Equiv.swap false true
  let x : Config nonlocalizableStratES :=
    ⟨{NonlocalizableEvent.choice false},
      ⟨Set.finite_singleton _,
        (by
          intro a b ha hba
          have ha' : a = NonlocalizableEvent.choice false := ha
          subst ha'
          rcases hba with rfl | ⟨_, _, h⟩
          · exact Set.mem_singleton _
          · cases h),
        (by
          intro a b ha hb hc
          have ha' : a = NonlocalizableEvent.choice false := ha
          have hb' : b = NonlocalizableEvent.choice false := hb
          subst ha' hb'
          exact hc)⟩⟩
  have hfix_px : FixesConfig (nonlocalizableGame.negAct α)
      (nonlocalizableStrategy.proj.mapConfig x) := by
    rintro b ⟨a, ha, rfl⟩
    have ha' : a = NonlocalizableEvent.choice false := ha
    subst ha'
    rfl
  have hf_choice : (u.map α) (.choice false) = .choice false :=
    hloc x α hfix_px (.choice false) (Set.mem_singleton _)
  let sy : Set NonlocalizableEvent := {.choice false, .opp false, .resp false}
  let y : Config nonlocalizableStratES :=
    ⟨sy,
      ⟨((Set.finite_singleton _).insert _).insert _,
        fun ⦃a b⦄ ha hba ↦ by
          rcases hba with rfl | ⟨s, rfl, rfl⟩
          · exact ha
          · rcases ha with h | h | h
            · cases h
            · cases h
            · cases NonlocalizableEvent.resp.inj h
              exact Or.inr (Or.inl rfl),
        fun ⦃a b⦄ ha hb hc ↦ by
          rcases ha with rfl | rfl | ha' <;> rcases hb with rfl | rfl | hb'
          · exact hc
          · exact hc
          · have hb'' : b = NonlocalizableEvent.resp false := hb'
            subst hb''
            exact hc rfl
          · exact hc
          · exact hc
          · exact hc
          · have ha'' : a = NonlocalizableEvent.resp false := ha'
            subst ha''
            exact hc rfl
          · have ha'' : a = NonlocalizableEvent.resp false := ha'
            subst ha''
            exact hc
          · have ha'' : a = NonlocalizableEvent.resp false := ha'
            have hb'' : b = NonlocalizableEvent.resp false := hb'
            subst ha'' hb''
            exact hc⟩⟩
  have hy_resp : NonlocalizableEvent.resp false ∈ y.1 := Or.inr (Or.inr rfl)
  have hy_choice : NonlocalizableEvent.choice false ∈ y.1 := Or.inl rfl
  have hf_resp : (u.map α) (.resp false) = .resp true := by
    have hc := u.diagram_comm α y hy_resp
    let β : Equiv.Perm Bool := (u.map α).posIndex y
    change nonlocalizablePosFun β ((u.map α) (.resp false)) = .resp true at hc
    generalize (u.map α) (.resp false) = w at hc
    cases w with
    | opp _ => cases hc
    | resp s => exact congrArg NonlocalizableEvent.resp (NonlocalizableEvent.resp.inj hc)
    | choice _ => cases hc
  let fy : Config nonlocalizableStratES := (u.map α).toHom.mapConfig y
  have hmem_choice : NonlocalizableEvent.choice false ∈ fy.1 :=
    ⟨.choice false, hy_choice, hf_choice⟩
  have hmem_resp : NonlocalizableEvent.resp true ∈ fy.1 :=
    ⟨.resp false, hy_resp, hf_resp⟩
  exact fy.conflictFree hmem_choice hmem_resp Bool.false_ne_true

/-- Formalization of the proper-generalization claim (`§6.2`, `fscd.tex` lines 1198–1199): there
exists a game `A` and a strategy `σ` on `A` that admits a uniformity structure, yet *no* uniformity
structure on `σ` is local. -/
theorem exists_uniformStrategy_no_localUniformity :
    ∃ (A : Game.{0}) (σ : Strategy A),
      Nonempty (Uniformity σ) ∧ ∀ u : Uniformity σ, ¬ IsLocalUniform ⟨σ, u⟩ :=
  ⟨nonlocalizableGame, nonlocalizableStrategy,
    ⟨nonlocalizableUniformity⟩, not_isLocalUniform_nonlocalizable⟩

/-! ## Section 6.3: Weak maps of `~`-strategies -/

/-- A weak map of `~`-strategies `σ → τ` on a thin concurrent game `A` (`§6.3`, Definition) is a
map of event structures with symmetry `toSymHom : σ → τ` such that for every finite configuration
`x` of `σ.es` there exists a positive symmetry `θ ∈ A.posSym` from `σ.proj.mapConfig x` to
`τ.proj.mapConfig (toSymHom.toHom.mapConfig x)` making diagram `(7)` commute. -/
@[ext]
structure SimWeakMap {A : ThinConcurrentGame.{u}} (σ τ : SimStrategy A) : Type u where
  /-- Underlying map of event structures with symmetry. -/
  toSymHom : SymHom σ.toSymEventStructure τ.toSymEventStructure
  /-- Existence of a positive symmetry witnessing local projection commutation on each `x`. -/
  exists_posSym : ∀ x : Config σ.es,
    ∃ θ : ConfigIso A.es, θ ∈ A.posSym ∧
      θ.dom = σ.proj.mapConfig x ∧
      θ.cod = τ.proj.mapConfig (toSymHom.toHom.mapConfig x) ∧
      ∀ (a : σ.es.Event), a ∈ x.1 → ∀ (hb : σ.proj a ∈ θ.dom.1),
        (θ ⟨σ.proj a, hb⟩).1 = τ.proj (toSymHom.toHom a)

namespace SimWeakMap

/-- Uniqueness of the positive symmetry `θ` in diagram `(7)` (`§6.3`, "there exists a (necessarily
unique) bijection `θ ∈ S⁺(A)`"). -/
theorem posSym_unique {A : ThinConcurrentGame.{u}} {σ τ : SimStrategy A}
    (h : EventStructure.Hom σ.es τ.es) (x : Config σ.es) {θ₁ θ₂ : ConfigIso A.es}
    (hd₁ : θ₁.dom = σ.proj.mapConfig x) (hc₁ : θ₁.cod = τ.proj.mapConfig (h.mapConfig x))
    (ha₁ : ∀ (a : σ.es.Event), a ∈ x.1 → ∀ (hb : σ.proj a ∈ θ₁.dom.1),
      (θ₁ ⟨σ.proj a, hb⟩).1 = τ.proj (h a))
    (hd₂ : θ₂.dom = σ.proj.mapConfig x) (hc₂ : θ₂.cod = τ.proj.mapConfig (h.mapConfig x))
    (ha₂ : ∀ (a : σ.es.Event), a ∈ x.1 → ∀ (hb : σ.proj a ∈ θ₂.dom.1),
      (θ₂ ⟨σ.proj a, hb⟩).1 = τ.proj (h a)) :
    θ₁ = θ₂ := by
  refine ConfigIso.ext_apply (hd₁.trans hd₂.symm) (hc₁.trans hc₂.symm) fun b hb₁ hb₂ ↦ ?_
  have hbx : b ∈ (σ.proj.mapConfig x).1 := hd₁ ▸ hb₁
  rcases hbx with ⟨a, ha, rfl⟩
  exact (ha₁ a ha hb₁).trans (ha₂ a ha hb₂).symm

/-- Unique existence (`∃!`) form of `SimWeakMap.exists_posSym` on every finite configuration `x`.
-/
theorem existsUnique_posSym {A : ThinConcurrentGame.{u}} {σ τ : SimStrategy A}
    (f : SimWeakMap σ τ) (x : Config σ.es) :
    ∃! θ : ConfigIso A.es, θ ∈ A.posSym ∧
      θ.dom = σ.proj.mapConfig x ∧
      θ.cod = τ.proj.mapConfig (f.toSymHom.toHom.mapConfig x) ∧
      ∀ (a : σ.es.Event), a ∈ x.1 → ∀ (hb : σ.proj a ∈ θ.dom.1),
        (θ ⟨σ.proj a, hb⟩).1 = τ.proj (f.toSymHom.toHom a) := by
  rcases f.exists_posSym x with ⟨θ, hmem, hdom, hcod, happ⟩
  exact ⟨θ, ⟨hmem, hdom, hcod, happ⟩, fun θ' ⟨_, hdom', hcod', happ'⟩ ↦
    posSym_unique f.toSymHom.toHom x hdom' hcod' happ' hdom hcod happ⟩

/-- Identity weak map of `~`-strategies on `σ`. -/
protected def id {A : ThinConcurrentGame.{u}} (σ : SimStrategy A) : SimWeakMap σ σ where
  toSymHom := SymHom.id σ.toSymEventStructure
  exists_posSym x :=
    ⟨ConfigIso.id (σ.proj.mapConfig x), A.posSym.id_mem _, rfl,
      congrArg σ.proj.mapConfig (EventStructure.Hom.mapConfig_id σ.es x).symm,
      fun _ _ _ ↦ rfl⟩

/-- Diagrammatic composition of weak maps of `~`-strategies (`f` followed by `g`). -/
protected def comp {A : ThinConcurrentGame.{u}} {σ τ ρ : SimStrategy A}
    (f : SimWeakMap σ τ) (g : SimWeakMap τ ρ) : SimWeakMap σ ρ where
  toSymHom := SymHom.comp g.toSymHom f.toSymHom
  exists_posSym x := by
    rcases f.exists_posSym x with ⟨θ₁, hmem₁, hdom₁, hcod₁, happ₁⟩
    rcases g.exists_posSym (f.toSymHom.toHom.mapConfig x) with
      ⟨θ₂, hmem₂, hdom₂, hcod₂, happ₂⟩
    have h12 : θ₁.cod = θ₂.dom := hcod₁.trans hdom₂.symm
    refine ⟨ConfigIso.comp θ₁ θ₂ h12, A.posSym.comp_mem h12 hmem₁ hmem₂, hdom₁,
      hcod₂.trans (congrArg ρ.proj.mapConfig
        (EventStructure.Hom.mapConfig_comp f.toSymHom.toHom g.toSymHom.toHom x).symm),
      fun a ha hb ↦ ?_⟩
    change (θ₂ ⟨(θ₁ ⟨σ.proj a, hb⟩).1, h12 ▸ (θ₁ ⟨σ.proj a, hb⟩).2⟩).1 =
      ρ.proj (g.toSymHom.toHom (f.toSymHom.toHom a))
    have hfa : f.toSymHom.toHom a ∈ (f.toSymHom.toHom.mapConfig x).1 := ⟨a, ha, rfl⟩
    have hproj_eq : (θ₁ ⟨σ.proj a, hb⟩).1 = τ.proj (f.toSymHom.toHom a) := happ₁ a ha hb
    have hb₂ : τ.proj (f.toSymHom.toHom a) ∈ θ₂.dom.1 :=
      hproj_eq ▸ (h12 ▸ (θ₁ ⟨σ.proj a, hb⟩).2)
    have hsub : (⟨(θ₁ ⟨σ.proj a, hb⟩).1, h12 ▸ (θ₁ ⟨σ.proj a, hb⟩).2⟩ : θ₂.dom.1) =
        ⟨τ.proj (f.toSymHom.toHom a), hb₂⟩ := Subtype.ext hproj_eq
    rw [hsub]
    exact happ₂ (f.toSymHom.toHom a) hfa hb₂

end SimWeakMap

/-- Category structure on `SimStrategy A` with weak maps `SimWeakMap` as morphisms. -/
instance instCategorySimStrategy (A : ThinConcurrentGame.{u}) :
    CategoryTheory.Category.{u} (SimStrategy A) where
  Hom := SimWeakMap
  id := SimWeakMap.id
  comp := SimWeakMap.comp
  id_comp _ := SimWeakMap.ext (SymHom.ext (EventStructure.Hom.ext fun _ ↦ rfl))
  comp_id _ := SimWeakMap.ext (SymHom.ext (EventStructure.Hom.ext fun _ ↦ rfl))
  assoc _ _ _ := SimWeakMap.ext (SymHom.ext (EventStructure.Hom.ext fun _ ↦ rfl))

/-- Pointwise event-level equivariance of a weak map of uniform strategies `f : UniformWeakMap σ τ`
on any finite configuration `x` of `σ.es`: for `α : A.Neg`, setting
`α' = (A.distLaw (α, f.toWeakMap.posIndex x)).2`, we have
`τ.phiMap α' (f a) = f (σ.phiMap α a)` for all `a ∈ x`. -/
theorem UniformWeakMap.comm_apply {A : Game.{u}} {σ τ : UniformStrategy A}
    (f : UniformWeakMap σ τ) (α : A.Neg) (x : Config σ.es) {a : σ.es.Event} (ha : a ∈ x.1) :
    let α' := (A.distLaw (α, f.toWeakMap.posIndex x)).2
    τ.phiMap α' (f a) = f (σ.phiMap α a) := by
  have hcomm := f.comm α x
  set β_f := f.toWeakMap.posIndex x
  set fx : Config τ.es := f.toWeakMap.toHom.mapConfig x
  set r₂ := A.distLaw (α, β_f)
  set β_ψ := (τ.phiMap r₂.2).posIndex fx
  set β_φ := (σ.phiMap α).posIndex x
  set φx : Config σ.es := (σ.phiMap α).toHom.mapConfig x
  set β_f' := f.toWeakMap.posIndex φx
  have hpos : r₂.1 * β_ψ = β_φ * β_f' := (Prod.ext_iff.mp hcomm).1
  have hcfg : (τ.phiMap r₂.2).toHom.mapConfig fx = f.toWeakMap.toHom.mapConfig φx :=
    (Prod.ext_iff.mp hcomm).2
  have hfa : f.toWeakMap.toHom a ∈ fx.1 := ⟨a, ha, rfl⟩
  have hφa : (σ.phiMap α).toHom a ∈ φx.1 := ⟨a, ha, rfl⟩
  let u₁ : τ.es.Event := τ.phiMap r₂.2 (f a)
  let u₂ : τ.es.Event := f (σ.phiMap α a)
  have hu₁ : u₁ ∈ (f.toWeakMap.toHom.mapConfig φx).1 := by
    rw [← hcfg]
    exact ⟨f.toWeakMap.toHom a, hfa, rfl⟩
  have hu₂ : u₂ ∈ (f.toWeakMap.toHom.mapConfig φx).1 := ⟨(σ.phiMap α).toHom a, hφa, rfl⟩
  refine τ.proj.injOn_config (f.toWeakMap.toHom.mapConfig φx) hu₁ hu₂ ?_
  have hlhs : A.posAct (r₂.1 * β_ψ) (τ.proj u₁) = A.negAct α (σ.proj a) := by
    rw [map_mul, EventStructure.Aut.mul_apply]
    have hc_τ : A.posAct β_ψ (τ.proj u₁) = A.negAct r₂.2 (τ.proj (f a)) :=
      τ.unif.diagram_comm r₂.2 fx hfa
    rw [hc_τ]
    have hdist : A.posAct r₂.1 (A.negAct r₂.2 (τ.proj (f a))) =
        A.negAct α (A.posAct β_f (τ.proj (f a))) :=
      (A.act_dist α β_f (τ.proj (f a))).symm
    rw [hdist]
    exact congrArg (fun b ↦ A.negAct α b) (f.toWeakMap.comm x a ha)
  have hrhs : A.posAct (β_φ * β_f') (τ.proj u₂) = A.negAct α (σ.proj a) := by
    rw [map_mul, EventStructure.Aut.mul_apply]
    have hc_f : A.posAct β_f' (τ.proj u₂) = σ.proj (σ.phiMap α a) :=
      f.toWeakMap.comm φx (σ.phiMap α a) hφa
    rw [hc_f]
    exact σ.unif.diagram_comm α x ha
  rw [hpos] at hlhs
  exact (A.posAct (β_φ * β_f')).injective (hlhs.trans hrhs.symm)

/-- Lemma, part 1 (`§6.3`, `fscd.tex` lines 1215–1218): every weak map of uniform strategies
`f : UniformWeakMap σ τ` induces a map of event structures with symmetry
`(σ.es, uniformIsoFamily σ) → (τ.es, uniformIsoFamily τ)`. -/
def UniformWeakMap.toSymHom {A : Game.{u}} {σ τ : UniformStrategy A}
    (f : UniformWeakMap σ τ) :
    SymHom ⟨σ.es, uniformIsoFamily σ⟩ ⟨τ.es, uniformIsoFamily τ⟩ where
  toHom := f.toWeakMap.toHom
  map_sym {θ} := by
    rintro ⟨α, hcod, happ⟩
    let α' := (A.distLaw (α, f.toWeakMap.posIndex θ.dom)).2
    have hcfg : (τ.phiMap α').toHom.mapConfig (f.toWeakMap.toHom.mapConfig θ.dom) =
        f.toWeakMap.toHom.mapConfig ((σ.phiMap α).toHom.mapConfig θ.dom) :=
      (Prod.ext_iff.mp (f.comm α θ.dom)).2
    refine ⟨α', ?_, fun b ↦ ?_⟩
    · dsimp only [ConfigIso.homImage_dom, ConfigIso.homImage_cod]
      rwa [hcod] at hcfg
    · rcases b.2 with ⟨a, ha, hba⟩
      have hb_eq : b = ⟨f.toWeakMap.toHom a, ⟨a, ha, rfl⟩⟩ := Subtype.ext hba.symm
      rw [hb_eq]
      have him : ((θ.homImage f.toWeakMap.toHom) ⟨f.toWeakMap.toHom a, ⟨a, ha, rfl⟩⟩).1 =
          f.toWeakMap.toHom (θ ⟨a, ha⟩).1 :=
        ConfigIso.homImage_apply θ f.toWeakMap.toHom ⟨a, ha⟩
      exact him.trans
        ((congrArg f.toWeakMap.toHom (happ ⟨a, ha⟩)).trans (f.comm_apply α θ.dom ha).symm)

/-- Lemma, part 2 (`§6.3`, `fscd.tex` lines 1219–1221): for every weak map of uniform strategies
`f : UniformWeakMap σ τ` and every finite configuration `x` of `σ.es`, there exists a positive
game symmetry `θ ∈ A.toThinConcurrentGame.posSym` making diagram `(7)` commute. -/
theorem UniformWeakMap.exists_posSym {A : Game.{u}} {σ τ : UniformStrategy A}
    (f : UniformWeakMap σ τ) (x : Config σ.es) :
    ∃ θ : ConfigIso A.es, θ ∈ A.toThinConcurrentGame.posSym ∧
      θ.dom = σ.proj.mapConfig x ∧
      θ.cod = τ.proj.mapConfig (f.toWeakMap.toHom.mapConfig x) ∧
      ∀ (a : σ.es.Event), a ∈ x.1 → ∀ (hb : σ.proj a ∈ θ.dom.1),
        (θ ⟨σ.proj a, hb⟩).1 = τ.proj (f.toWeakMap.toHom a) := by
  classical
  let β : A.Pos := (f.toWeakMap.posIndex x)⁻¹
  let θ : ConfigIso A.es := ConfigIso.homRestrict (A.posAct β).hom (σ.proj.mapConfig x)
  refine ⟨θ, ⟨β, rfl, fun _ ↦ rfl⟩, rfl, ?_, fun a ha _ ↦ ?_⟩
  · have hmc := f.toWeakMap.mapConfig_comm x
    have hinv : A.posActConfig β (σ.proj.mapConfig x) =
        A.posActConfig β
          (A.posActConfig (f.toWeakMap.posIndex x)
            (τ.proj.mapConfig (f.toWeakMap.toHom.mapConfig x))) :=
      congrArg (A.posActConfig β) hmc.symm
    rw [show β = (f.toWeakMap.posIndex x)⁻¹ from rfl, A.posActConfig_inv_cancel] at hinv
    exact hinv
  · change A.posAct β (σ.proj a) = τ.proj (f a)
    have hc := congrArg (fun b ↦ A.posAct β b) (f.toWeakMap.comm x a ha).symm
    rw [show β = (f.toWeakMap.posIndex x)⁻¹ from rfl, A.posAct_inv_apply] at hc
    exact hc

/-- Corollary (`§6.3`, `fscd.tex` lines 1223–1224): if uniformity is local in `σ` and `τ`, then any
weak map of uniform strategies `f : UniformWeakMap σ τ` induces a weak map of `~`-strategies
`σ.toSimStrategy hσ → τ.toSimStrategy hτ` on `A.toThinConcurrentGame`. -/
def UniformWeakMap.toSimWeakMap {A : Game.{u}} {σ τ : UniformStrategy A}
    (hσ : IsLocalUniform σ) (hτ : IsLocalUniform τ) (f : UniformWeakMap σ τ) :
    SimWeakMap (σ.toSimStrategy hσ) (τ.toSimStrategy hτ) where
  toSymHom := f.toSymHom
  exists_posSym := f.exists_posSym

@[simp]
theorem UniformWeakMap.toSimWeakMap_id {A : Game.{u}} (σ : UniformStrategy A)
    (hσ : IsLocalUniform σ) :
    (UniformWeakMap.id σ).toSimWeakMap hσ hσ = SimWeakMap.id (σ.toSimStrategy hσ) :=
  SimWeakMap.ext (SymHom.ext (EventStructure.Hom.ext fun _ ↦ rfl))

@[simp]
theorem UniformWeakMap.toSimWeakMap_comp {A : Game.{u}} {σ τ ρ : UniformStrategy A}
    (hσ : IsLocalUniform σ) (hτ : IsLocalUniform τ) (hρ : IsLocalUniform ρ)
    (f : UniformWeakMap σ τ) (g : UniformWeakMap τ ρ) :
    (UniformWeakMap.comp f g).toSimWeakMap hσ hρ =
      SimWeakMap.comp (f.toSimWeakMap hσ hτ) (g.toSimWeakMap hτ hρ) :=
  SimWeakMap.ext (SymHom.ext (EventStructure.Hom.ext fun _ ↦ rfl))

end Papers.arxiv_2212_07976
