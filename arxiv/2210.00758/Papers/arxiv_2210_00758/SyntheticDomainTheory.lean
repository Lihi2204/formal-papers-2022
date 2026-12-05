module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Sterling, "Reflections on
   existential types", arXiv:2210.00758, https://arxiv.org/abs/2210.00758. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00758.RealizabilityUniverses
public import Papers.arxiv_2210_00758.RosoliniCompleteness

/-!
# Synthetic Domain Theory: Well-Complete PERs, Fact 4.2, and Corollary 4.2 (Section 4.2)

This module completes Section 4.2 (`sec:sdt`, `main.tex:1606-1636`) of Jonathan Sterling's
*"Reflections on existential types"* (`arXiv:2210.00758`) in Kleene's first model `kleeneOne`:

- Closure of complete assemblies (`CompleteData`) under isomorphisms, equalizers into complete
  codomains, binary products, uniformly tracked dependent products, exponentials, and lifting of
  complete `L`-algebras (`CompleteData.liftOfAlgebra`, `isWellComplete_liftAsm`,
  `rosoliniSigma_isWellComplete`).
- The universe `universeOfWellCompletePERs` (`U_wc ⊆ U ⊆ V`, `main.tex:1606-1620`).
- **Fact 4.2 (`main.tex:1608-1613`)**: `universeOfWellCompletePERs_isReflective_in_PERs`
  (`U_wc` is reflective in `U`) and `universeOfWellCompletePERs_closedUnderLift`
  (`U_wc` is closed under `L`).
- **Corollary 4.2 (`main.tex:1615-1620`)**: `universeOfWellCompletePERs_mem_assemblies`
  (`U_wc ∈ V`), `asm_reflection_comp` (composite reflection `V → U → U_wc`), and
  `universeOfWellCompletePERs_isReflective` (`U_wc` is a small reflective subuniverse of `V`).
- **Non-degeneracy witness (`syntheticDomainTheory_nondegenerate`)**: `rosoliniSigma ∈ U_wc` is a
  non-subsingleton well-complete PER, while `initAlg ∈ U \ U_wc` is neither complete nor
  well-complete.
-/

public section

namespace Papers.arxiv_2210_00758

open Cslib Cslib.PartialCombinatoryAlgebra CategoryTheory

/-! ## Closure of Complete and Well-Complete Assemblies -/

/-- Completeness transports along assembly isomorphisms. -/
public noncomputable def CompleteData.ofIso {A B : Assembly.{0, 0} kleeneOne}
    (cA : CompleteData A) (e : AsmIso A B) : CompleteData B where
  ext :=
    { toFun := fun f ↦ AsmHom.comp e.hom (cA.ext (AsmHom.comp e.inv f))
      tracked := by
        obtain ⟨ee, hee⟩ := cA.ext.tracked
        obtain ⟨eh, heh⟩ := e.hom.tracked
        obtain ⟨ei, hei⟩ := e.inv.tracked
        let t : Term ℕ 1 :=
          .app (.app (.const (PCA.compComb kleeneOne)) (.const eh))
            (.app (.const ee)
              (.app (.app (.const (PCA.compComb kleeneOne)) (.const ei)) (.var 0)))
        refine ⟨PCA.lam₁ kleeneOne t, fun f ef hef ↦ ?_⟩
        have hcompInv : Tracks (PCA.compVal kleeneOne ei ef) (AsmHom.comp e.inv f).toFun := by
          intro n r hr
          obtain ⟨b, hb, hfb⟩ := hef hr
          obtain ⟨a, ha, hia⟩ := hei hfb
          refine ⟨a, ?_, ?_⟩
          · rw [PCA.app_compVal]
            exact PCA.mem_ap_of_mem kleeneOne (Part.mem_some ei) hb ha
          · rw [AsmHom.toFun_eq_coe, AsmHom.comp_apply]
            exact hia
        obtain ⟨ex, hex, hexR⟩ := hee hcompInv
        refine ⟨PCA.compVal kleeneOne eh ex, ?_, ?_⟩
        · rw [PCA.app_lam₁]
          simp only [t, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, ap_some_some]
          exact mem_kleeneOne_compComb_left eh ex
            (PCA.mem_ap_of_mem kleeneOne (Part.mem_some ee)
              (mem_kleeneOne_compComb_left ei ef (Part.mem_some ef)) hex)
        · intro x r hr
          obtain ⟨a, ha, hxa⟩ := hexR hr
          obtain ⟨b, hb, hhb⟩ := heh hxa
          refine ⟨b, ?_, ?_⟩
          · rw [PCA.app_compVal]
            exact PCA.mem_ap_of_mem kleeneOne (Part.mem_some eh) ha hb
          · rw [AsmHom.toFun_eq_coe, AsmHom.comp_apply]
            exact hhb }
  precomp_ext f := by
    apply AsmHom.ext
    funext n
    rw [AsmHom.toFun_eq_coe, asmPrecomp_apply, AsmHom.comp_apply, iota_apply]
    change (AsmHom.comp e.hom (cA.ext (AsmHom.comp e.inv f))) (some n) = f n
    rw [AsmHom.comp_apply, cA.ext_some, AsmHom.comp_apply, e.inv_hom_id]
  ext_precomp g := by
    apply AsmHom.ext
    funext x
    change (AsmHom.comp e.hom (cA.ext (AsmHom.comp e.inv (asmPrecomp iota g)))) x = g x
    have hEq : AsmHom.comp e.inv (asmPrecomp iota g) = asmPrecomp iota (AsmHom.comp e.inv g) := by
      apply AsmHom.ext
      funext n
      rw [AsmHom.toFun_eq_coe, AsmHom.toFun_eq_coe, asmPrecomp_apply, asmPrecomp_apply,
        AsmHom.comp_apply, AsmHom.comp_apply, AsmHom.comp_apply, AsmHom.comp_apply]
    rw [hEq, cA.ext_precomp, AsmHom.comp_apply, AsmHom.comp_apply, e.inv_hom_id]

/-- Equalizers of parallel morphisms between complete assemblies are complete. -/
public noncomputable def CompleteData.equalizer {A B : Assembly.{0, 0} kleeneOne}
    (cA : CompleteData A) (cB : CompleteData B) (f g : AsmHom A B) :
    CompleteData (asmEqualizer f g) where
  ext :=
    { toFun := fun h ↦
        let hA : AsmHom initAlg A := AsmHom.comp (asmEqualizerIncl f g) h
        let u : AsmHom finalCoalg A := cA.ext hA
        have hEq : ∀ x : finalCoalg.Carrier, f (u x) = g (u x) := by
          have hPre : asmPrecomp iota (AsmHom.comp f u) = asmPrecomp iota (AsmHom.comp g u) := by
            apply AsmHom.ext
            funext n
            rw [AsmHom.toFun_eq_coe, AsmHom.toFun_eq_coe, asmPrecomp_apply, asmPrecomp_apply,
              AsmHom.comp_apply, AsmHom.comp_apply, AsmHom.comp_apply, AsmHom.comp_apply,
              iota_apply]
            have hu : u (some n) = (h n).1 := by
              have h1 := cA.ext_some hA n
              change u (some n) = (AsmHom.comp (asmEqualizerIncl f g) h) n at h1
              rwa [AsmHom.comp_apply, asmEqualizerIncl_apply] at h1
            rw [hu]
            exact (h n).2
          have hfg : AsmHom.comp f u = AsmHom.comp g u := by
            rw [← cB.ext_precomp (AsmHom.comp f u), hPre, cB.ext_precomp]
          intro x
          have hx := congrArg (fun (k : AsmHom finalCoalg B) ↦ k x) hfg
          rw [AsmHom.comp_apply, AsmHom.comp_apply] at hx
          exact hx
        { toFun := fun x ↦ ⟨u x, hEq x⟩
          tracked := by
            obtain ⟨eu, heu⟩ := u.tracked
            exact ⟨eu, fun x r hr ↦ heu hr⟩ }
      tracked := by
        obtain ⟨eA, heA⟩ := cA.ext.tracked
        refine ⟨eA, fun h eh heh ↦ ?_⟩
        have hehA : Tracks eh (AsmHom.comp (asmEqualizerIncl f g) h).toFun := fun n r hr ↦ by
          obtain ⟨a, ha, hha⟩ := heh hr
          refine ⟨a, ha, ?_⟩
          rw [AsmHom.toFun_eq_coe, AsmHom.comp_apply, asmEqualizerIncl_apply]
          exact hha
        obtain ⟨eu, heu, heuR⟩ := heA hehA
        exact ⟨eu, heu, fun x r hr ↦ heuR hr⟩ }
  precomp_ext h := by
    apply AsmHom.ext
    funext n
    apply Subtype.ext
    rw [AsmHom.toFun_eq_coe, asmPrecomp_apply, AsmHom.comp_apply, iota_apply]
    have h1 := cA.ext_some (AsmHom.comp (asmEqualizerIncl f g) h) n
    rwa [AsmHom.comp_apply, asmEqualizerIncl_apply] at h1
  ext_precomp k := by
    apply AsmHom.ext
    funext x
    apply Subtype.ext
    have hEq : AsmHom.comp (asmEqualizerIncl f g) (asmPrecomp iota k) =
        asmPrecomp iota (AsmHom.comp (asmEqualizerIncl f g) k) := by
      apply AsmHom.ext
      funext n
      rw [AsmHom.toFun_eq_coe, AsmHom.toFun_eq_coe, asmPrecomp_apply, asmPrecomp_apply,
        AsmHom.comp_apply, AsmHom.comp_apply, AsmHom.comp_apply, AsmHom.comp_apply]
    change (cA.ext (AsmHom.comp (asmEqualizerIncl f g) (asmPrecomp iota k))) x = (k x).1
    rw [hEq, cA.ext_precomp, AsmHom.comp_apply, asmEqualizerIncl_apply]

/-- Binary products of complete assemblies are complete. -/
public noncomputable def CompleteData.prod {A B : Assembly.{0, 0} kleeneOne}
    (cA : CompleteData A) (cB : CompleteData B) : CompleteData (asmProd A B) := by
  let proj₁ : AsmHom (asmProd A B) A :=
    { toFun := Prod.fst
      tracked := ⟨PCA.fst kleeneOne, fun p r hr ↦ hr.1⟩ }
  let proj₂ : AsmHom (asmProd A B) B :=
    { toFun := Prod.snd
      tracked := ⟨PCA.snd kleeneOne, fun p r hr ↦ hr.2⟩ }
  let eA := Classical.choose cA.ext.tracked
  have heA : Tracks eA cA.ext.toFun := Classical.choose_spec cA.ext.tracked
  let eB := Classical.choose cB.ext.tracked
  have heB : Tracks eB cB.ext.toFun := Classical.choose_spec cB.ext.tracked
  let tExt : Term ℕ 2 :=
    .app (.app (.const (PCA.pairComb kleeneOne))
      (.app (.app (.const eA) (.app (.app (.const (PCA.compComb kleeneOne))
        (.const (PCA.fst kleeneOne))) (.var 0))) (.var 1)))
      (.app (.app (.const eB) (.app (.app (.const (PCA.compComb kleeneOne))
        (.const (PCA.snd kleeneOne))) (.var 0))) (.var 1))
  have hEval : ∀ (h : AsmHom initAlg (asmProd A B)) (eh : ℕ), Tracks eh h.toFun →
      ∀ (x : Option ℕ) (r : ℕ), FinalRealizes x r →
        ∃ res ∈ kleeneOne.app (PCA.lam₂App kleeneOne tExt eh) r,
          (asmProd A B).realizes
            (cA.ext (AsmHom.comp proj₁ h) x, cB.ext (AsmHom.comp proj₂ h) x) res := by
    intro h eh heh x r hr
    have h1 : Tracks (PCA.compVal kleeneOne (PCA.fst kleeneOne) eh)
        (AsmHom.comp proj₁ h).toFun := by
      intro n rn hrn
      obtain ⟨p, hp, hhp⟩ := heh hrn
      obtain ⟨a, ha, hha⟩ := hhp.1
      refine ⟨a, ?_, ?_⟩
      · rw [PCA.app_compVal]
        exact PCA.mem_ap_of_mem kleeneOne (Part.mem_some _) hp ha
      · rw [AsmHom.toFun_eq_coe, AsmHom.comp_apply]
        exact hha
    have h2 : Tracks (PCA.compVal kleeneOne (PCA.snd kleeneOne) eh)
        (AsmHom.comp proj₂ h).toFun := by
      intro n rn hrn
      obtain ⟨p, hp, hhp⟩ := heh hrn
      obtain ⟨b, hb, hhb⟩ := hhp.2
      refine ⟨b, ?_, ?_⟩
      · rw [PCA.app_compVal]
        exact PCA.mem_ap_of_mem kleeneOne (Part.mem_some _) hp hb
      · rw [AsmHom.toFun_eq_coe, AsmHom.comp_apply]
        exact hhb
    obtain ⟨ea, hea, heaR⟩ := heA h1
    obtain ⟨eb, heb, hebR⟩ := heB h2
    obtain ⟨a, ha, haR⟩ := heaR hr
    obtain ⟨b, hb, hbR⟩ := hebR hr
    refine ⟨PCA.pair kleeneOne a b, ?_,
      ⟨a, mem_kleeneOne_fst_pair _ _, haR⟩, ⟨b, mem_kleeneOne_snd_pair _ _, hbR⟩⟩
    rw [PCA.app_lam₂App]
    simp only [tExt, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, Matrix.cons_val_one,
      ap_some_some]
    exact PCA.mem_ap_pairComb kleeneOne a b
      (PCA.mem_ap_of_mem kleeneOne
        (PCA.mem_ap_of_mem kleeneOne (Part.mem_some eA)
          (mem_kleeneOne_compComb_left (PCA.fst kleeneOne) eh (Part.mem_some eh)) hea)
        (Part.mem_some r) ha)
      (PCA.mem_ap_of_mem kleeneOne
        (PCA.mem_ap_of_mem kleeneOne (Part.mem_some eB)
          (mem_kleeneOne_compComb_left (PCA.snd kleeneOne) eh (Part.mem_some eh)) heb)
        (Part.mem_some r) hb)
  refine
    { ext :=
        { toFun := fun h ↦
            { toFun := fun x ↦ (cA.ext (AsmHom.comp proj₁ h) x, cB.ext (AsmHom.comp proj₂ h) x)
              tracked := by
                obtain ⟨eh, heh⟩ := h.tracked
                exact ⟨PCA.lam₂App kleeneOne tExt eh, fun x r hr ↦ hEval h eh heh x r hr⟩ }
          tracked := ⟨PCA.lam₂ kleeneOne tExt, fun h eh heh ↦
            ⟨PCA.lam₂App kleeneOne tExt eh,
              by rw [PCA.app_lam₂_eq_some]; exact Part.mem_some _,
              fun x r hr ↦ hEval h eh heh x r hr⟩⟩ }
      precomp_ext := fun h ↦ by
        apply AsmHom.ext
        funext n
        rw [AsmHom.toFun_eq_coe, asmPrecomp_apply, AsmHom.comp_apply, iota_apply]
        apply Prod.ext
        · have h1 := cA.ext_some (AsmHom.comp proj₁ h) n
          rwa [AsmHom.comp_apply] at h1
        · have h2 := cB.ext_some (AsmHom.comp proj₂ h) n
          rwa [AsmHom.comp_apply] at h2
      ext_precomp := fun k ↦ by
        apply AsmHom.ext
        funext x
        apply Prod.ext
        · have h1 : AsmHom.comp proj₁ (asmPrecomp iota k) =
              asmPrecomp iota (AsmHom.comp proj₁ k) := by
            apply AsmHom.ext; funext n
            rw [AsmHom.toFun_eq_coe, AsmHom.toFun_eq_coe, asmPrecomp_apply, asmPrecomp_apply,
              AsmHom.comp_apply, AsmHom.comp_apply, AsmHom.comp_apply, AsmHom.comp_apply]
          change cA.ext (AsmHom.comp proj₁ (asmPrecomp iota k)) x = (k x).1
          rw [h1, cA.ext_precomp, AsmHom.comp_apply]
          rfl
        · have h2 : AsmHom.comp proj₂ (asmPrecomp iota k) =
              asmPrecomp iota (AsmHom.comp proj₂ k) := by
            apply AsmHom.ext; funext n
            rw [AsmHom.toFun_eq_coe, AsmHom.toFun_eq_coe, asmPrecomp_apply, asmPrecomp_apply,
              AsmHom.comp_apply, AsmHom.comp_apply, AsmHom.comp_apply, AsmHom.comp_apply]
          change cB.ext (AsmHom.comp proj₂ (asmPrecomp iota k)) x = (k x).2
          rw [h2, cB.ext_precomp, AsmHom.comp_apply]
          rfl }

/-- Uniformly tracked dependent products of complete assemblies are complete. -/
public noncomputable def CompleteData.piUniform
    (X : Assembly.{0, 0} kleeneOne) (B : X.Carrier → Assembly.{0, 0} kleeneOne)
    (cB : ∀ x : X.Carrier, CompleteData (B x))
    (eFam : ℕ)
    (heFam : ∀ ⦃x : X.Carrier⦄ ⦃ax : ℕ⦄, X.realizes x ax →
      ∃ e : ℕ, e ∈ kleeneOne.app eFam ax ∧ Tracks e (cB x).ext.toFun) :
    CompleteData (asmPi X B) := by
  let flipAt (h : AsmHom initAlg (asmPi X B)) (x : X.Carrier) : AsmHom initAlg (B x) :=
    { toFun := fun n ↦ (h n).toFun x
      tracked := by
        obtain ⟨eh, heh⟩ := h.tracked
        obtain ⟨ax, hax⟩ := X.realizes_nonempty x
        refine ⟨PCA.lam₁ kleeneOne (.app (.app (.const eh) (.var 0)) (.const ax)),
          fun n rn hrn ↦ ?_⟩
        obtain ⟨efn, hefn, hfn⟩ := heh hrn
        obtain ⟨b, hb, hbR⟩ := hfn hax
        refine ⟨b, ?_, hbR⟩
        rw [PCA.app_lam₁]
        simp only [PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, ap_some_some]
        exact PCA.mem_ap_of_mem kleeneOne hefn (Part.mem_some ax) hb }
  let tFlip : Term ℕ 3 := .app (.app (.var 0) (.var 2)) (.var 1)
  let tExt : Term ℕ 3 :=
    .app (.app (.app (.const eFam) (.var 2))
      (.app (.app (.const (PCA.lam₃ kleeneOne tFlip)) (.var 0)) (.var 2))) (.var 1)
  let eExt := PCA.lam₃ kleeneOne tExt
  have hEval : ∀ (h : AsmHom initAlg (asmPi X B)) (eh : ℕ), Tracks eh h.toFun →
      ∀ (y : Option ℕ) (ry : ℕ), FinalRealizes y ry →
        ∀ (x : X.Carrier) (ax : ℕ), X.realizes x ax →
          let secCode := (ap kleeneOne.app (kleeneOne.app eExt eh) (Part.some ry)).get
            (PCA.dom_app_lam₃₂ kleeneOne tExt eh ry)
          ∃ b ∈ kleeneOne.app secCode ax, (B x).realizes ((cB x).ext (flipAt h x) y) b := by
    intro h eh heh y ry hry x ax hax secCode
    obtain ⟨ex, hex, hexR⟩ := heFam hax
    have hflDom : (ap kleeneOne.app (kleeneOne.app (PCA.lam₃ kleeneOne tFlip) eh)
        (Part.some ax)).Dom :=
      PCA.dom_app_lam₃₂ kleeneOne tFlip eh ax
    let flCode := (ap kleeneOne.app (kleeneOne.app (PCA.lam₃ kleeneOne tFlip) eh)
        (Part.some ax)).get hflDom
    have hflTracks : Tracks flCode (flipAt h x).toFun := by
      intro n rn hrn
      obtain ⟨efn, hefn, hfn⟩ := heh hrn
      obtain ⟨b, hb, hbR⟩ := hfn hax
      refine ⟨b, ?_, hbR⟩
      dsimp only [flCode]
      rw [app_get_eq_ap kleeneOne.app, PCA.ap_lam₃]
      simp only [tFlip, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, Matrix.cons_val_one,
        ap_some_some]
      exact PCA.mem_ap_of_mem kleeneOne hefn (Part.mem_some ax) hb
    obtain ⟨ey, hey, heyR⟩ := hexR hflTracks
    obtain ⟨b, hb, hbR⟩ := heyR hry
    refine ⟨b, ?_, hbR⟩
    dsimp only [secCode, eExt]
    rw [app_get_eq_ap kleeneOne.app, PCA.ap_lam₃]
    simp only [tExt, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, Matrix.cons_val_one,
      ap_some_some]
    exact PCA.mem_ap_of_mem kleeneOne
      (PCA.mem_ap_of_mem kleeneOne hex (Part.get_mem hflDom) hey)
      (Part.mem_some ry) hb
  refine
    { ext :=
        { toFun := fun h ↦
            { toFun := fun y ↦
                { toFun := fun x ↦ (cB x).ext (flipAt h x) y
                  tracked := by
                    obtain ⟨eh, heh⟩ := h.tracked
                    obtain ⟨ry, hry⟩ := finalCoalg.realizes_nonempty y
                    let secCode := (ap kleeneOne.app (kleeneOne.app eExt eh) (Part.some ry)).get
                      (PCA.dom_app_lam₃₂ kleeneOne tExt eh ry)
                    exact ⟨secCode, fun x ax hax ↦ hEval h eh heh y ry hry x ax hax⟩ }
              tracked := by
                obtain ⟨eh, heh⟩ := h.tracked
                have hdom : (kleeneOne.app eExt eh).Dom := dom_lam₃₁ tExt eh
                refine ⟨(kleeneOne.app eExt eh).get hdom, fun y ry hry ↦ ?_⟩
                let secCode := (ap kleeneOne.app (kleeneOne.app eExt eh) (Part.some ry)).get
                  (PCA.dom_app_lam₃₂ kleeneOne tExt eh ry)
                refine ⟨secCode, ?_, fun x ax hax ↦ hEval h eh heh y ry hry x ax hax⟩
                rw [app_get_eq_ap kleeneOne.app]
                exact Part.get_mem (PCA.dom_app_lam₃₂ kleeneOne tExt eh ry) }
          tracked := by
            refine ⟨eExt, fun h eh heh ↦ ?_⟩
            have hdom : (kleeneOne.app eExt eh).Dom := dom_lam₃₁ tExt eh
            refine ⟨(kleeneOne.app eExt eh).get hdom, Part.get_mem hdom, fun y ry hry ↦ ?_⟩
            let secCode := (ap kleeneOne.app (kleeneOne.app eExt eh) (Part.some ry)).get
              (PCA.dom_app_lam₃₂ kleeneOne tExt eh ry)
            refine ⟨secCode, ?_, fun x ax hax ↦ hEval h eh heh y ry hry x ax hax⟩
            rw [app_get_eq_ap kleeneOne.app]
            exact Part.get_mem (PCA.dom_app_lam₃₂ kleeneOne tExt eh ry) }
      precomp_ext := fun h ↦ by
        apply AsmHom.ext
        funext n
        apply AsmSection.ext
        funext x
        rw [AsmHom.toFun_eq_coe, asmPrecomp_apply, AsmHom.comp_apply, iota_apply]
        exact (cB x).ext_some (flipAt h x) n
      ext_precomp := fun k ↦ by
        apply AsmHom.ext
        funext y
        apply AsmSection.ext
        funext x
        let kx : AsmHom finalCoalg (B x) :=
          { toFun := fun z ↦ (k z).toFun x
            tracked := by
              obtain ⟨ek, hek⟩ := k.tracked
              obtain ⟨ax, hax⟩ := X.realizes_nonempty x
              refine ⟨PCA.lam₁ kleeneOne (.app (.app (.const ek) (.var 0)) (.const ax)),
                fun z rz hrz ↦ ?_⟩
              obtain ⟨ekz, hekz, hkz⟩ := hek hrz
              obtain ⟨b, hb, hbR⟩ := hkz hax
              refine ⟨b, ?_, hbR⟩
              rw [PCA.app_lam₁]
              simp only [PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, ap_some_some]
              exact PCA.mem_ap_of_mem kleeneOne hekz (Part.mem_some ax) hb }
        have hfl : flipAt (asmPrecomp iota k) x = asmPrecomp iota kx := by
          apply AsmHom.ext
          funext n
          change ((asmPrecomp iota k) n).toFun x = (asmPrecomp iota kx) n
          rw [asmPrecomp_apply, asmPrecomp_apply, AsmHom.comp_apply, AsmHom.comp_apply]
          rfl
        change (cB x).ext (flipAt (asmPrecomp iota k) x) y = (k y).toFun x
        rw [hfl, (cB x).ext_precomp]
        rfl }

/-- Exponentials `X → B` into a complete assembly `B` are complete. -/
public noncomputable def CompleteData.arrow
    (X : Assembly.{0, 0} kleeneOne) {B : Assembly.{0, 0} kleeneOne} (cB : CompleteData B) :
    CompleteData (asmArrow X B) := by
  let eIso : AsmIso (asmPi X (fun _ ↦ B)) (asmArrow X B) :=
    { hom :=
        { toFun := fun s ↦ { toFun := s.toFun, tracked := s.tracked }
          tracked := ⟨kleeneOne.i, fun _ e he ↦ ⟨e, mem_kleeneOne_i e, he⟩⟩ }
      inv :=
        { toFun := fun f ↦ { toFun := f.toFun, tracked := f.tracked }
          tracked := ⟨kleeneOne.i, fun _ e he ↦ ⟨e, mem_kleeneOne_i e, he⟩⟩ }
      hom_inv_id := fun _ ↦ rfl
      inv_hom_id := fun _ ↦ rfl }
  let eB := Classical.choose cB.ext.tracked
  have heB : Tracks eB cB.ext.toFun := Classical.choose_spec cB.ext.tracked
  exact (CompleteData.piUniform X (fun _ ↦ B) (fun _ ↦ cB) (PCA.const kleeneOne eB)
    (fun _ _ _ ↦ ⟨eB, by rw [PCA.app_const]; exact Part.mem_some _, heB⟩)).ofIso eIso

/-- **Lifting of a complete `L`-algebra is complete**: if `B` is complete and admits an
`L`-algebra structure `α : L B ⟶ B` satisfying `α s = s.2 ⟨hp⟩` whenever `hp : s.1`, then `L B`
is complete. -/
public noncomputable def CompleteData.liftOfAlgebra {B : Assembly.{0, 0} kleeneOne}
    (cB : CompleteData B) (α : AsmHom (liftAsm B) B)
    (hα : ∀ (s : (liftAsm B).Carrier) (hp : s.1), α s = s.2 ⟨hp⟩) :
    CompleteData (liftAsm B) := by
  let proj₁ : AsmHom (liftAsm B) rosoliniSigma :=
    { toFun := Sigma.fst
      tracked := ⟨PCA.fst kleeneOne, fun s r hr ↦ hr.1⟩ }
  let eSigma := Classical.choose rosoliniSigma_completeData.ext.tracked
  have heSigma : Tracks eSigma rosoliniSigma_completeData.ext.toFun :=
    Classical.choose_spec rosoliniSigma_completeData.ext.tracked
  let eB := Classical.choose cB.ext.tracked
  have heB : Tracks eB cB.ext.toFun := Classical.choose_spec cB.ext.tracked
  let eα := Classical.choose α.tracked
  have heα : Tracks eα α.toFun := Classical.choose_spec α.tracked
  let tVal : Term ℕ 3 :=
    .app (.app (.const eB)
      (.app (.app (.const (PCA.compComb kleeneOne)) (.const eα)) (.var 0))) (.var 1)
  let tExt : Term ℕ 2 :=
    .app (.app (.const (PCA.pairComb kleeneOne))
      (.app (.app (.const eSigma)
        (.app (.app (.const (PCA.compComb kleeneOne)) (.const (PCA.fst kleeneOne))) (.var 0)))
        (.var 1)))
      (.app (.app (.const (PCA.lam₃ kleeneOne tVal)) (.var 0)) (.var 1))
  have hEval : ∀ (h : AsmHom initAlg (liftAsm B)) (eh : ℕ), Tracks eh h.toFun →
      ∀ (y : Option ℕ) (ry : ℕ), FinalRealizes y ry →
        let extVal : (liftAsm B).Carrier :=
          ⟨rosoliniSigma_completeData.ext (AsmHom.comp proj₁ h) y,
            AsmHom.const (asmOfProp _) (cB.ext (AsmHom.comp α h) y)⟩
        ∃ res ∈ kleeneOne.app (PCA.lam₂App kleeneOne tExt eh) ry,
          (liftAsm B).realizes extVal res := by
    intro h eh heh y ry hry extVal
    have h1Tracks : Tracks (PCA.compVal kleeneOne (PCA.fst kleeneOne) eh)
        (AsmHom.comp proj₁ h).toFun := by
      intro n rn hrn
      obtain ⟨r, hr, hrR⟩ := heh hrn
      obtain ⟨e₁, he₁, hp⟩ := hrR.1
      refine ⟨e₁, ?_, ?_⟩
      · rw [PCA.app_compVal]
        exact PCA.mem_ap_of_mem kleeneOne (Part.mem_some _) hr he₁
      · rw [AsmHom.toFun_eq_coe, AsmHom.comp_apply]
        exact hp
    have h2Tracks : Tracks (PCA.compVal kleeneOne eα eh) (AsmHom.comp α h).toFun := by
      intro n rn hrn
      obtain ⟨r, hr, hrR⟩ := heh hrn
      obtain ⟨b, hb, hbR⟩ := heα hrR
      refine ⟨b, ?_, ?_⟩
      · rw [PCA.app_compVal]
        exact PCA.mem_ap_of_mem kleeneOne (Part.mem_some eα) hr hb
      · rw [AsmHom.toFun_eq_coe, AsmHom.comp_apply]
        exact hbR
    obtain ⟨es, hes, hesR⟩ := heSigma h1Tracks
    obtain ⟨eb, heb, hebR⟩ := heB h2Tracks
    obtain ⟨ep, hep, hepR⟩ := hesR hry
    have hvalDom : (ap kleeneOne.app (kleeneOne.app (PCA.lam₃ kleeneOne tVal) eh)
        (Part.some ry)).Dom :=
      PCA.dom_app_lam₃₂ kleeneOne tVal eh ry
    let valCode := (ap kleeneOne.app (kleeneOne.app (PCA.lam₃ kleeneOne tVal) eh)
        (Part.some ry)).get hvalDom
    refine ⟨PCA.pair kleeneOne ep valCode, ?_,
      ⟨ep, mem_kleeneOne_fst_pair _ _, hepR⟩,
      ⟨valCode, mem_kleeneOne_snd_pair _ _, fun _ u _ ↦ ?_⟩⟩
    · rw [PCA.app_lam₂App]
      simp only [tExt, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, Matrix.cons_val_one,
        ap_some_some]
      exact PCA.mem_ap_pairComb kleeneOne ep valCode
        (PCA.mem_ap_of_mem kleeneOne
          (PCA.mem_ap_of_mem kleeneOne (Part.mem_some eSigma)
            (mem_kleeneOne_compComb_left (PCA.fst kleeneOne) eh (Part.mem_some eh)) hes)
          (Part.mem_some ry) hep)
        (Part.get_mem hvalDom)
    · obtain ⟨b, hb, hbR⟩ := hebR hry
      refine ⟨b, ?_, ?_⟩
      · dsimp only [valCode]
        rw [app_get_eq_ap kleeneOne.app, PCA.ap_lam₃]
        simp only [tVal, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, Matrix.cons_val_one,
          ap_some_some]
        exact PCA.mem_ap_of_mem kleeneOne
          (PCA.mem_ap_of_mem kleeneOne (Part.mem_some eB)
            (mem_kleeneOne_compComb_left eα eh (Part.mem_some eh)) heb)
          (Part.mem_some ry) hb
      · rw [AsmHom.toFun_eq_coe, AsmHom.const_apply]
        exact hbR
  refine
    { ext :=
        { toFun := fun h ↦
            { toFun := fun y ↦
                ⟨rosoliniSigma_completeData.ext (AsmHom.comp proj₁ h) y,
                  AsmHom.const (asmOfProp _) (cB.ext (AsmHom.comp α h) y)⟩
              tracked := by
                obtain ⟨eh, heh⟩ := h.tracked
                exact ⟨PCA.lam₂App kleeneOne tExt eh, fun y ry hry ↦ hEval h eh heh y ry hry⟩ }
          tracked := ⟨PCA.lam₂ kleeneOne tExt, fun h eh heh ↦
            ⟨PCA.lam₂App kleeneOne tExt eh,
              by rw [PCA.app_lam₂_eq_some]; exact Part.mem_some _,
              fun y ry hry ↦ hEval h eh heh y ry hry⟩⟩ }
      precomp_ext := fun h ↦ by
        apply AsmHom.ext
        funext n
        rw [AsmHom.toFun_eq_coe, asmPrecomp_apply, AsmHom.comp_apply, iota_apply]
        refine liftAsm_ext ?_ fun _ hy ↦ ?_
        · have h1 := rosoliniSigma_completeData.ext_some (AsmHom.comp proj₁ h) n
          rwa [AsmHom.comp_apply] at h1
        · change AsmHom.const (asmOfProp _) (cB.ext (AsmHom.comp α h) (some n)) _ = (h n).2 ⟨hy⟩
          rw [AsmHom.const_apply, cB.ext_some, AsmHom.comp_apply]
          exact hα (h n) hy
      ext_precomp := fun k ↦ by
        apply AsmHom.ext
        funext y
        have hpEq : AsmHom.comp proj₁ (asmPrecomp iota k) =
            asmPrecomp iota (AsmHom.comp proj₁ k) := by
          apply AsmHom.ext; funext n
          rw [AsmHom.toFun_eq_coe, AsmHom.toFun_eq_coe, asmPrecomp_apply, asmPrecomp_apply,
            AsmHom.comp_apply, AsmHom.comp_apply, AsmHom.comp_apply, AsmHom.comp_apply]
        have hαEq : AsmHom.comp α (asmPrecomp iota k) =
            asmPrecomp iota (AsmHom.comp α k) := by
          apply AsmHom.ext; funext n
          rw [AsmHom.toFun_eq_coe, AsmHom.toFun_eq_coe, asmPrecomp_apply, asmPrecomp_apply,
            AsmHom.comp_apply, AsmHom.comp_apply, AsmHom.comp_apply, AsmHom.comp_apply]
        have hf1 : rosoliniSigma_completeData.ext (AsmHom.comp proj₁ (asmPrecomp iota k)) y =
            (k y).1 := by
          rw [hpEq, rosoliniSigma_completeData.ext_precomp, AsmHom.comp_apply]
          rfl
        refine liftAsm_ext hf1 fun _ hy ↦ ?_
        change AsmHom.const (asmOfProp _) (cB.ext (AsmHom.comp α (asmPrecomp iota k)) y) _ =
          (k y).2 ⟨hy⟩
        rw [AsmHom.const_apply, hαEq, cB.ext_precomp, AsmHom.comp_apply]
        exact hα (k y) hy }

/-- Well-completeness is closed under the lifting monad `L` (`main.tex:1611`):
if `A` is well-complete, then `L A` is well-complete. -/
public theorem isWellComplete_liftAsm {A : Assembly.{0, 0} kleeneOne}
    (hA : IsWellComplete A) : IsWellComplete (liftAsm A) := by
  obtain ⟨cLA⟩ := hA
  exact ⟨cLA.liftOfAlgebra (liftMu A) (liftMu_eq_of_true (A := A))⟩

/-- The Rosolini dominance `Σ` is well-complete (`L Σ` is complete). -/
public theorem rosoliniSigma_isWellComplete : IsWellComplete rosoliniSigma :=
  ⟨rosoliniSigma_completeData.liftOfAlgebra rosoliniExists fun s hp ↦ by
    rw [rosoliniExists_apply]
    exact propext ⟨fun ⟨h1, h2⟩ ↦ h2 h1, fun hq ↦ ⟨hp, fun _ ↦ hq⟩⟩⟩

/-- Canonical equalizer decomposition of `L (Π x : X, B x)`:
`L (asmPi X B)` is isomorphic to the equalizer of `Σ × (Π x : X, L (B x)) ⇉ (X → Σ)`. -/
private noncomputable def liftAsm_asmPi_iso_equalizer
    (X : Assembly.{0, 0} kleeneOne) (B : X.Carrier → Assembly.{0, 0} kleeneOne) :
    let D := asmProd rosoliniSigma (asmPi X (fun x ↦ liftAsm (B x)))
    let C := asmArrow X rosoliniSigma
    let lhs : AsmHom D C :=
      { toFun := fun ⟨p, _⟩ ↦ AsmHom.const X p
        tracked := by
          let t : Term ℕ 2 := .app (.const (PCA.fst kleeneOne)) (.var 0)
          refine ⟨PCA.lam₂ kleeneOne t, fun ⟨p, _⟩ r hr ↦
            ⟨PCA.lam₂App kleeneOne t r,
              by rw [PCA.app_lam₂_eq_some]; exact Part.mem_some _,
              fun x ax _ ↦ ?_⟩⟩
          obtain ⟨ep, hep, hp⟩ := hr.1
          refine ⟨ep, ?_, ?_⟩
          · rw [PCA.app_lam₂App]
            simp only [t, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, ap_some_some]
            exact hep
          · rw [AsmHom.toFun_eq_coe, AsmHom.const_apply]
            exact hp }
    let rhs : AsmHom D C :=
      { toFun := fun ⟨_, g⟩ ↦
          { toFun := fun x ↦ (g x).1
            tracked := by
              obtain ⟨eg, heg⟩ := g.tracked
              refine ⟨PCA.comp kleeneOne (PCA.fst kleeneOne) eg, fun x ax hax ↦ ?_⟩
              obtain ⟨rg, hrg, hgr⟩ := heg hax
              obtain ⟨ep, hep, hp⟩ := hgr.1
              refine ⟨ep, ?_, hp⟩
              rw [PCA.app_comp]
              exact PCA.mem_ap_of_mem kleeneOne (Part.mem_some _) hrg hep }
        tracked := by
          let t : Term ℕ 2 :=
            .app (.const (PCA.fst kleeneOne))
              (.app (.app (.const (PCA.snd kleeneOne)) (.var 0)) (.var 1))
          refine ⟨PCA.lam₂ kleeneOne t, fun ⟨_, g⟩ r hr ↦
            ⟨PCA.lam₂App kleeneOne t r,
              by rw [PCA.app_lam₂_eq_some]; exact Part.mem_some _,
              fun x ax hax ↦ ?_⟩⟩
          obtain ⟨eg, heg, hgR⟩ := hr.2
          obtain ⟨rg, hrg, hgr⟩ := hgR hax
          obtain ⟨ep, hep, hp⟩ := hgr.1
          refine ⟨ep, ?_, hp⟩
          rw [PCA.app_lam₂App]
          simp only [t, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, Matrix.cons_val_one,
            ap_some_some]
          exact PCA.mem_ap_of_mem kleeneOne (Part.mem_some _)
            (PCA.mem_ap_of_mem kleeneOne heg (Part.mem_some ax) hrg) hep }
    AsmIso (liftAsm (asmPi X B)) (asmEqualizer lhs rhs) := by
  intro D C lhs rhs
  have hEqAt : ∀ (q : (asmEqualizer lhs rhs).Carrier) (x : X.Carrier),
      q.1.1 = (q.1.2 x).1 := by
    intro q x
    have hx := congrArg (fun (k : AsmHom X rosoliniSigma) ↦ k x) q.2
    change AsmHom.const X q.1.1 x = (q.1.2 x).1 at hx
    rwa [AsmHom.const_apply] at hx
  let tFwdVal : Term ℕ 3 :=
    .app (.app (.app (.const (PCA.snd kleeneOne)) (.var 0)) (.var 2)) (.var 1)
  let tFwdSec : Term ℕ 2 :=
    .app (.app (.const (PCA.pairComb kleeneOne))
      (.app (.const (PCA.fst kleeneOne)) (.var 0)))
      (.app (.app (.const (PCA.lam₃ kleeneOne tFwdVal)) (.var 0)) (.var 1))
  let tFwd : Term ℕ 1 :=
    .app (.app (.const (PCA.pairComb kleeneOne))
      (.app (.const (PCA.fst kleeneOne)) (.var 0)))
      (.app (.const (PCA.lam₂ kleeneOne tFwdSec)) (.var 0))
  let mkFiber (s : (liftAsm (asmPi X B)).Carrier) (x : X.Carrier) : (liftAsm (B x)).Carrier :=
    ⟨s.1,
      { toFun := fun hp ↦ (s.2 hp).toFun x
        tracked := by
          obtain ⟨r', hr'⟩ := (liftAsm (asmPi X B)).realizes_nonempty s
          obtain ⟨e₂, _, hf⟩ := hr'.2
          obtain ⟨ax, hax⟩ := X.realizes_nonempty x
          exact ⟨PCA.lam₁ kleeneOne (.app (.app (.const e₂) (.var 0)) (.const ax)),
            fun hp u _ ↦ by
              obtain ⟨ef, hef, hfr⟩ := hf (x := hp) (a := u) trivial
              obtain ⟨b, hb, hbR⟩ := hfr hax
              refine ⟨b, ?_, hbR⟩
              rw [PCA.app_lam₁]
              simp only [PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, ap_some_some]
              exact PCA.mem_ap_of_mem kleeneOne hef (Part.mem_some ax) hb⟩ }⟩
  have hFwdSec : ∀ (s : (liftAsm (asmPi X B)).Carrier) (r : ℕ), (liftAsm (asmPi X B)).realizes s r →
      ∀ (x : X.Carrier) (ax : ℕ), X.realizes x ax →
        ∃ res ∈ kleeneOne.app (PCA.lam₂App kleeneOne tFwdSec r) ax,
          (liftAsm (B x)).realizes (mkFiber s x) res := by
    intro s r hr x ax hax
    obtain ⟨e₁, he₁, hp⟩ := hr.1
    obtain ⟨e₂, he₂, hf⟩ := hr.2
    have hvalDom : (ap kleeneOne.app (kleeneOne.app (PCA.lam₃ kleeneOne tFwdVal) r)
        (Part.some ax)).Dom :=
      PCA.dom_app_lam₃₂ kleeneOne tFwdVal r ax
    let valCode := (ap kleeneOne.app (kleeneOne.app (PCA.lam₃ kleeneOne tFwdVal) r)
        (Part.some ax)).get hvalDom
    refine ⟨PCA.pair kleeneOne e₁ valCode, ?_,
      ⟨e₁, mem_kleeneOne_fst_pair _ _, hp⟩,
      ⟨valCode, mem_kleeneOne_snd_pair _ _, fun u w _ ↦ ?_⟩⟩
    · rw [PCA.app_lam₂App]
      simp only [tFwdSec, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, Matrix.cons_val_one,
        ap_some_some]
      exact PCA.mem_ap_pairComb kleeneOne e₁ valCode he₁ (Part.get_mem hvalDom)
    · obtain ⟨ef, hef, hfr⟩ := hf (x := u) (a := w) trivial
      obtain ⟨b, hb, hbR⟩ := hfr hax
      refine ⟨b, ?_, hbR⟩
      dsimp only [valCode]
      rw [app_get_eq_ap kleeneOne.app, PCA.ap_lam₃]
      simp only [tFwdVal, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, Matrix.cons_val_one,
        ap_some_some]
      exact PCA.mem_ap_of_mem kleeneOne
        (PCA.mem_ap_of_mem kleeneOne he₂ (Part.mem_some w) hef) (Part.mem_some ax) hb
  let tBwdSec : Term ℕ 3 :=
    .app (.app (.const (PCA.snd kleeneOne))
      (.app (.app (.const (PCA.snd kleeneOne)) (.var 0)) (.var 2))) (.var 1)
  let tBwd : Term ℕ 1 :=
    .app (.app (.const (PCA.pairComb kleeneOne))
      (.app (.const (PCA.fst kleeneOne)) (.var 0)))
      (.app (.const (PCA.lam₃ kleeneOne tBwdSec)) (.var 0))
  have hBwdEval : ∀ (q : (asmEqualizer lhs rhs).Carrier) (r : ℕ), D.realizes q.1 r →
      ∀ (hp : PLift q.1.1) (u : ℕ),
        let secCode := (ap kleeneOne.app (kleeneOne.app (PCA.lam₃ kleeneOne tBwdSec) r)
          (Part.some u)).get (PCA.dom_app_lam₃₂ kleeneOne tBwdSec r u)
        ∀ (x : X.Carrier) (ax : ℕ), X.realizes x ax →
          ∃ b ∈ kleeneOne.app secCode ax,
            (B x).realizes ((q.1.2 x).2 ⟨Eq.mp (hEqAt q x) hp.down⟩) b := by
    intro q r hr hp u secCode x ax hax
    obtain ⟨eg, heg, hgR⟩ := hr.2
    obtain ⟨rg, hrg, hgr⟩ := hgR hax
    obtain ⟨eVal, heVal, hVal⟩ := hgr.2
    obtain ⟨b, hb, hbR⟩ := hVal (x := ⟨Eq.mp (hEqAt q x) hp.down⟩) (a := u) trivial
    refine ⟨b, ?_, hbR⟩
    dsimp only [secCode]
    rw [app_get_eq_ap kleeneOne.app, PCA.ap_lam₃]
    simp only [tBwdSec, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, Matrix.cons_val_one,
      ap_some_some]
    exact PCA.mem_ap_of_mem kleeneOne
      (PCA.mem_ap_of_mem kleeneOne (Part.mem_some _)
        (PCA.mem_ap_of_mem kleeneOne heg (Part.mem_some ax) hrg) heVal)
      (Part.mem_some u) hb
  refine
    { hom :=
        { toFun := fun s ↦
            ⟨(s.1,
              { toFun := fun x ↦ mkFiber s x
                tracked := by
                  obtain ⟨r, hr⟩ := (liftAsm (asmPi X B)).realizes_nonempty s
                  exact ⟨PCA.lam₂App kleeneOne tFwdSec r,
                    fun x ax hax ↦ hFwdSec s r hr x ax hax⟩ }),
              by
                apply AsmHom.ext
                funext x
                change AsmHom.const X s.1 x = s.1
                rw [AsmHom.const_apply]⟩
          tracked := by
            refine ⟨PCA.lam₁ kleeneOne tFwd, fun s r hr ↦ ?_⟩
            obtain ⟨e₁, he₁, hp⟩ := hr.1
            refine ⟨PCA.pair kleeneOne e₁ (PCA.lam₂App kleeneOne tFwdSec r), ?_,
              ⟨e₁, mem_kleeneOne_fst_pair _ _, hp⟩,
              ⟨PCA.lam₂App kleeneOne tFwdSec r, mem_kleeneOne_snd_pair _ _,
                fun x ax hax ↦ hFwdSec s r hr x ax hax⟩⟩
            rw [PCA.app_lam₁]
            simp only [tFwd, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, ap_some_some]
            exact PCA.mem_ap_pairComb kleeneOne e₁ (PCA.lam₂App kleeneOne tFwdSec r) he₁
              (by rw [PCA.app_lam₂_eq_some]; exact Part.mem_some _) }
      inv :=
        { toFun := fun q ↦
            ⟨q.1.1,
              { toFun := fun hp ↦
                  { toFun := fun x ↦ (q.1.2 x).2 ⟨Eq.mp (hEqAt q x) hp.down⟩
                    tracked := by
                      obtain ⟨r, hr⟩ := D.realizes_nonempty q.1
                      let secCode :=
                        (ap kleeneOne.app (kleeneOne.app (PCA.lam₃ kleeneOne tBwdSec) r)
                          (Part.some 0)).get (PCA.dom_app_lam₃₂ kleeneOne tBwdSec r 0)
                      exact ⟨secCode, fun x ax hax ↦ hBwdEval q r hr hp 0 x ax hax⟩ }
                tracked := by
                  obtain ⟨r, hr⟩ := D.realizes_nonempty q.1
                  have hdom : (kleeneOne.app (PCA.lam₃ kleeneOne tBwdSec) r).Dom :=
                    dom_lam₃₁ tBwdSec r
                  refine ⟨(kleeneOne.app (PCA.lam₃ kleeneOne tBwdSec) r).get hdom,
                    fun hp u _ ↦ ?_⟩
                  let secCode :=
                    (ap kleeneOne.app (kleeneOne.app (PCA.lam₃ kleeneOne tBwdSec) r)
                      (Part.some u)).get (PCA.dom_app_lam₃₂ kleeneOne tBwdSec r u)
                  refine ⟨secCode, ?_, fun x ax hax ↦ hBwdEval q r hr hp u x ax hax⟩
                  rw [app_get_eq_ap kleeneOne.app]
                  exact Part.get_mem (PCA.dom_app_lam₃₂ kleeneOne tBwdSec r u) }⟩
          tracked := by
            refine ⟨PCA.lam₁ kleeneOne tBwd, fun q r hr ↦ ?_⟩
            obtain ⟨e₁, he₁, hp⟩ := hr.1
            have hdom : (kleeneOne.app (PCA.lam₃ kleeneOne tBwdSec) r).Dom :=
              dom_lam₃₁ tBwdSec r
            let fCode := (kleeneOne.app (PCA.lam₃ kleeneOne tBwdSec) r).get hdom
            refine ⟨PCA.pair kleeneOne e₁ fCode, ?_,
              ⟨e₁, mem_kleeneOne_fst_pair _ _, hp⟩,
              ⟨fCode, mem_kleeneOne_snd_pair _ _, fun hp' u _ ↦ ?_⟩⟩
            · rw [PCA.app_lam₁]
              simp only [tBwd, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, ap_some_some]
              exact PCA.mem_ap_pairComb kleeneOne e₁ fCode he₁ (Part.get_mem hdom)
            · let secCode :=
                (ap kleeneOne.app (kleeneOne.app (PCA.lam₃ kleeneOne tBwdSec) r)
                  (Part.some u)).get (PCA.dom_app_lam₃₂ kleeneOne tBwdSec r u)
              refine ⟨secCode, ?_, fun x ax hax ↦ hBwdEval q r hr hp' u x ax hax⟩
              dsimp only [fCode]
              rw [app_get_eq_ap kleeneOne.app]
              exact Part.get_mem (PCA.dom_app_lam₃₂ kleeneOne tBwdSec r u) }
      hom_inv_id := fun s ↦ by
        refine liftAsm_ext rfl fun hx _ ↦ ?_
        apply AsmSection.ext
        funext x
        rfl
      inv_hom_id := fun q ↦ by
        apply Subtype.ext
        change (q.1.1, _) = q.1
        refine Prod.ext rfl ?_
        apply AsmSection.ext
        funext x
        exact liftAsm_ext (hEqAt q x) fun _ _ ↦ rfl }

/-- `L` commutes with equalizers up to isomorphism (both directions tracked by `kleeneOne.i`). -/
private noncomputable def liftAsm_asmEqualizer_iso
    {A B : Assembly.{0, 0} kleeneOne} (f g : AsmHom A B) :
    AsmIso (liftAsm (asmEqualizer f g)) (asmEqualizer (liftMap f) (liftMap g)) where
  hom :=
    { toFun := fun s ↦
        ⟨⟨s.1, AsmHom.comp (asmEqualizerIncl f g) s.2⟩, by
          rw [liftMap_apply, liftMap_apply]
          refine liftAsm_ext rfl fun hx _ ↦ ?_
          change (AsmHom.comp f (AsmHom.comp (asmEqualizerIncl f g) s.2)) ⟨hx⟩ =
            (AsmHom.comp g (AsmHom.comp (asmEqualizerIncl f g) s.2)) ⟨hx⟩
          rw [AsmHom.comp_apply, AsmHom.comp_apply, AsmHom.comp_apply, AsmHom.comp_apply,
            asmEqualizerIncl_apply]
          exact (s.2 ⟨hx⟩).2⟩
      tracked := ⟨kleeneOne.i, fun s r hr ↦ ⟨r, mem_kleeneOne_i r, hr.1, by
        obtain ⟨e₂, he₂, hf⟩ := hr.2
        exact ⟨e₂, he₂, fun u w _ ↦ by
          obtain ⟨b, hb, hfb⟩ := hf (x := u) (a := w) trivial
          refine ⟨b, hb, ?_⟩
          rw [AsmHom.toFun_eq_coe, AsmHom.comp_apply, asmEqualizerIncl_apply]
          exact hfb⟩⟩⟩ }
  inv :=
    { toFun := fun q ↦
        ⟨q.1.1,
          { toFun := fun hp ↦ ⟨q.1.2 hp, by
              classical
              have hq := q.2
              rw [liftMap_apply, liftMap_apply] at hq
              have hval := congrArg (fun (s : (liftAsm B).Carrier) ↦
                if h : s.1 then some (s.2 ⟨h⟩) else none) hq
              dsimp only at hval
              split_ifs at hval
              · have h2 := Option.some.inj hval
                rw [AsmHom.comp_apply, AsmHom.comp_apply] at h2
                exact h2
              · exact (‹¬q.1.1› hp.down).elim⟩
            tracked := by
              obtain ⟨e, he⟩ := q.1.2.tracked
              exact ⟨e, fun hp u _ ↦ he (x := hp) (a := u) trivial⟩ }⟩
      tracked := ⟨kleeneOne.i, fun q r hr ↦ ⟨r, mem_kleeneOne_i r, hr.1, by
        obtain ⟨e₂, he₂, hf⟩ := hr.2
        exact ⟨e₂, he₂, fun u w _ ↦ hf (x := u) (a := w) trivial⟩⟩⟩ }
  hom_inv_id s := by
    refine liftAsm_ext rfl fun hx _ ↦ ?_
    apply Subtype.ext
    change (AsmHom.comp (asmEqualizerIncl f g) s.2) ⟨hx⟩ = (s.2 ⟨hx⟩).1
    rw [AsmHom.comp_apply, asmEqualizerIncl_apply]
  inv_hom_id q := by
    apply Subtype.ext
    refine liftAsm_ext rfl fun _ hy ↦ ?_
    exact (AsmHom.comp_apply (X := asmOfProp q.1.1) (asmEqualizerIncl f g) _ (PLift.up hy)).trans
      (asmEqualizerIncl_apply f g _)

/-! ## Universe `U_wc` of Well-Complete PERs, Fact 4.2, and Corollary 4.2 (`main.tex:1606-1636`) -/

/-- **Universe `U_wc` of well-complete PERs** (`main.tex:1606-1620`) in `Assembly kleeneOne`:
its carrier consists of PERs `R` whose modest set `modestSet R` is well-complete, and a realizer
of `R` in `U_wc.code` is a tracker of the canonical extension operator
`(L (modestSet R))^ι⁻¹ : (I → L (modestSet R)) ⟶ (F → L (modestSet R))`. -/
public noncomputable abbrev universeOfWellCompletePERs : AsmUniverse kleeneOne where
  code :=
    { Carrier := { R : PER kleeneOne // IsWellComplete (modestSet R) }
      realizes := fun R e ↦ ∃ c : CompleteData (liftAsm (modestSet R.1)), Tracks e c.ext.toFun
      realizes_nonempty := fun R ↦ by
        obtain ⟨c⟩ := R.2
        obtain ⟨e, he⟩ := c.ext.tracked
        exact ⟨e, c, he⟩ }
  el R := modestSet R.1

/-- **`U_wc ∈ V`** (`main.tex:1617`): the universe of well-complete PERs is a small assembly in
`V = universeOfAssemblies kleeneOne`. -/
public noncomputable def universeOfWellCompletePERs_mem_assemblies :
    (universeOfAssemblies kleeneOne).Carrier :=
  universeOfWellCompletePERs.code

/-- **`U_wc ⊆ U`** (`main.tex:1610`): the replete subuniverse of `V` spanned by
`universeOfWellCompletePERs` consists precisely of the well-complete modest sets. -/
public theorem universeOfWellCompletePERs_sub_PERs (X : Assembly.{0, 0} kleeneOne) :
    Nonempty (AsmClosedUnder universeOfWellCompletePERs X) ↔ IsModest X ∧ IsWellComplete X := by
  constructor
  · rintro ⟨⟨R, e⟩⟩
    obtain ⟨cR⟩ := R.2
    refine ⟨(isModest_modestSet R.1).of_iso e.symm, ?_⟩
    let liftIso : AsmIso (liftAsm (modestSet R.1)) (liftAsm X) :=
      { hom := liftMap e.hom
        inv := liftMap e.inv
        hom_inv_id := fun s ↦ by
          rw [liftMap_apply, liftMap_apply]
          refine liftAsm_ext rfl fun hx _ ↦ ?_
          change (AsmHom.comp e.inv (AsmHom.comp e.hom s.2)) ⟨hx⟩ = s.2 ⟨hx⟩
          rw [AsmHom.comp_apply, AsmHom.comp_apply, e.hom_inv_id]
        inv_hom_id := fun s ↦ by
          rw [liftMap_apply, liftMap_apply]
          refine liftAsm_ext rfl fun hx _ ↦ ?_
          change (AsmHom.comp e.hom (AsmHom.comp e.inv s.2)) ⟨hx⟩ = s.2 ⟨hx⟩
          rw [AsmHom.comp_apply, AsmHom.comp_apply, e.inv_hom_id] }
    exact ⟨cR.ofIso liftIso⟩
  · rintro ⟨hMod, ⟨cLX⟩⟩
    let R := perOfModest X hMod
    let e := isoModestSetOfModest X hMod
    let liftIso : AsmIso (liftAsm X) (liftAsm (modestSet R)) :=
      { hom := liftMap e.hom
        inv := liftMap e.inv
        hom_inv_id := fun s ↦ by
          rw [liftMap_apply, liftMap_apply]
          refine liftAsm_ext rfl fun hx _ ↦ ?_
          change (AsmHom.comp e.inv (AsmHom.comp e.hom s.2)) ⟨hx⟩ = s.2 ⟨hx⟩
          rw [AsmHom.comp_apply, AsmHom.comp_apply, e.hom_inv_id]
        inv_hom_id := fun s ↦ by
          rw [liftMap_apply, liftMap_apply]
          refine liftAsm_ext rfl fun hx _ ↦ ?_
          change (AsmHom.comp e.hom (AsmHom.comp e.inv s.2)) ⟨hx⟩ = s.2 ⟨hx⟩
          rw [AsmHom.comp_apply, AsmHom.comp_apply, e.inv_hom_id] }
    exact ⟨⟨⟨R, ⟨cLX.ofIso liftIso⟩⟩, e.symm⟩⟩

/-- `U_wc` has universal types over `V = Assembly kleeneOne`. -/
public theorem universeOfWellCompletePERs_hasUniversalTypes :
    AsmHasUniversalTypes universeOfWellCompletePERs := by
  intro X B
  apply (universeOfWellCompletePERs_sub_PERs _).mpr
  refine ⟨isModest_asmPi X (fun x ↦ modestSet (B x).1) fun x ↦ isModest_modestSet (B x).1, ?_⟩
  obtain ⟨eB, heB⟩ := B.tracked
  let cFam : ∀ x : X.Carrier, CompleteData (liftAsm (modestSet (B x).1)) :=
    fun x ↦ Classical.choice (B x).2
  have heFam : ∀ ⦃x : X.Carrier⦄ ⦃ax : ℕ⦄, X.realizes x ax →
      ∃ e ∈ kleeneOne.app eB ax, Tracks e (cFam x).ext.toFun := by
    intro x ax hax
    obtain ⟨e, he, c', hc'⟩ := heB hax
    refine ⟨e, he, ?_⟩
    rw [CompleteData.ext_unique (cFam x) c']
    exact hc'
  have cPi : CompleteData (asmPi X (fun x ↦ liftAsm (modestSet (B x).1))) :=
    CompleteData.piUniform X (fun x ↦ liftAsm (modestSet (B x).1)) cFam eB heFam
  have cDom : CompleteData (asmProd rosoliniSigma
      (asmPi X (fun x ↦ liftAsm (modestSet (B x).1)))) :=
    rosoliniSigma_completeData.prod cPi
  have cCod : CompleteData (asmArrow X rosoliniSigma) :=
    rosoliniSigma_completeData.arrow X
  let iso := liftAsm_asmPi_iso_equalizer X (fun x ↦ modestSet (B x).1)
  exact ⟨(cDom.equalizer cCod _ _).ofIso iso.symm⟩

/-- `U_wc` is closed under equalizers of parallel morphisms between well-complete PERs. -/
public theorem universeOfWellCompletePERs_closedUnderEqualizers :
    AsmClosedUnderEqualizers universeOfWellCompletePERs := by
  intro R₁ R₂ f g
  apply (universeOfWellCompletePERs_sub_PERs _).mpr
  refine ⟨isModest_asmEqualizer (isModest_modestSet R₁.1) f g, ?_⟩
  obtain ⟨c₁⟩ := R₁.2
  obtain ⟨c₂⟩ := R₂.2
  exact ⟨(c₁.equalizer c₂ (liftMap f) (liftMap g)).ofIso (liftAsm_asmEqualizer_iso f g).symm⟩

/-- Full reflectivity of `U_wc` in `V` obtained directly via the internal Awodey–Frey–Speight
reflection theorem `asm_reflects_of_universal_and_equalizer`. -/
private theorem universeOfWellCompletePERs_isReflective_direct :
    AsmIsReflective universeOfWellCompletePERs :=
  asm_reflects_of_universal_and_equalizer universeOfWellCompletePERs
    universeOfWellCompletePERs_hasUniversalTypes
    universeOfWellCompletePERs_closedUnderEqualizers

/-- **Fact 4.2 (Part 1, `main.tex:1608-1613`)**:
the subuniverse `U_wc ⊆ U` of well-complete PERs is reflective in `U = universeOfPERs kleeneOne`.
-/
public theorem universeOfWellCompletePERs_isReflective_in_PERs (R : PER kleeneOne) :
    AsmReflects universeOfWellCompletePERs (modestSet R) :=
  universeOfWellCompletePERs_isReflective_direct (modestSet R)

/-- **Fact 4.2 (Part 2, `main.tex:1608-1613`)**:
the subuniverse `U_wc` of well-complete PERs is closed under the lifting monad `L`. -/
public theorem universeOfWellCompletePERs_closedUnderLift
    (R : universeOfWellCompletePERs.code.Carrier) :
    Nonempty (AsmClosedUnder universeOfWellCompletePERs
      (liftAsm (universeOfWellCompletePERs.el R))) :=
  (universeOfWellCompletePERs_sub_PERs _).mpr
    ⟨isModest_liftAsm (isModest_modestSet R.1), isWellComplete_liftAsm R.2⟩

/-- **Composite reflection (`V → U → U_wc`, `main.tex:1615-1620`, `1631`)**:
composing the reflection of an assembly `X` into `U = universeOfPERs kleeneOne` with the
reflection of `X|_U` into `U_wc = universeOfWellCompletePERs` yields a reflection of `X` into
`U_wc`. -/
public noncomputable def asm_reflection_comp
    (X : Assembly.{0, 0} kleeneOne)
    (rU : AsmReflection (universeOfPERs kleeneOne) X)
    (rWC : AsmReflection universeOfWellCompletePERs (modestSet rU.code)) :
    AsmReflection universeOfWellCompletePERs X :=
  let unitComp : AsmHom X (universeOfWellCompletePERs.el rWC.code) :=
    AsmHom.comp rWC.unit rU.unit
  { code := rWC.code
    unit := unitComp
    recSec :=
      { toFun := fun c ↦ AsmHom.comp (rWC.recSec.toFun c) (rU.recSec.toFun c.1)
        tracked := by
          obtain ⟨eU, heU⟩ := rU.recSec.tracked
          obtain ⟨eWC, heWC⟩ := rWC.recSec.tracked
          let tComp : Term ℕ 1 :=
            .app (.app (.const (PCA.compComb kleeneOne)) (.app (.const eWC) (.var 0)))
              (.app (.const eU) (.var 0))
          refine ⟨PCA.lam₁ kleeneOne tComp, fun c ac hac ↦ ?_⟩
          obtain ⟨eu, heu, heuR⟩ := heU (x := c.1) (a := ac) trivial
          obtain ⟨ewc, hewc, hewcR⟩ := heWC hac
          refine ⟨PCA.compVal kleeneOne ewc eu, ?_, ?_⟩
          · rw [PCA.app_lam₁]
            simp only [tComp, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, ap_some_some]
            exact PCA.mem_ap_compComb kleeneOne ewc eu hewc heu
          · intro f ef hef
            obtain ⟨g, hg, hgr⟩ := heuR hef
            obtain ⟨h, hh, hhr⟩ := hewcR hgr
            refine ⟨h, ?_, ?_⟩
            · rw [PCA.app_compVal]
              exact PCA.mem_ap_of_mem kleeneOne (Part.mem_some ewc) hg hh
            · rw [AsmHom.toFun_eq_coe, AsmHom.comp_apply]
              exact hhr }
    precomp_recHom := fun c f ↦ by
      apply AsmHom.ext
      funext x
      rw [AsmHom.toFun_eq_coe, asmPrecomp_apply, AsmHom.comp_apply]
      change (AsmHom.comp (rWC.recSec.toFun c) (rU.recSec.toFun c.1) f)
        (AsmHom.comp rWC.unit rU.unit x) = f x
      rw [AsmHom.comp_apply, AsmHom.comp_apply]
      have h1 := congrArg (fun (k : AsmHom (modestSet rU.code) (modestSet c.1)) ↦ k (rU.unit x))
        (rWC.precomp_recHom c ((rU.recSec.toFun c.1) f))
      rw [asmPrecomp_apply, AsmHom.comp_apply, AsmHom.toFun_eq_coe] at h1
      rw [h1]
      have h2 := congrArg (fun (k : AsmHom X (modestSet c.1)) ↦ k x)
        (rU.precomp_recHom c.1 f)
      rw [asmPrecomp_apply, AsmHom.comp_apply, AsmHom.toFun_eq_coe] at h2
      exact h2
    recHom_precomp := fun c g ↦ by
      have hAssoc : asmPrecomp unitComp g = asmPrecomp rU.unit (asmPrecomp rWC.unit g) := by
        apply AsmHom.ext
        funext x
        rw [AsmHom.toFun_eq_coe, AsmHom.toFun_eq_coe, asmPrecomp_apply, asmPrecomp_apply,
          asmPrecomp_apply, AsmHom.comp_apply, AsmHom.comp_apply, AsmHom.comp_apply,
          AsmHom.comp_apply]
      change (AsmHom.comp (rWC.recSec.toFun c) (rU.recSec.toFun c.1)) (asmPrecomp unitComp g) = g
      rw [AsmHom.comp_apply, hAssoc, ← AsmHom.toFun_eq_coe, ← AsmHom.toFun_eq_coe,
        rU.recHom_precomp, rWC.recHom_precomp] }

/-- **Corollary 4.2 (`main.tex:1615-1620`)**:
since `U ∈ V` is reflective (`cor:realizability-modules`), `U_wc ⊆ U` is reflective in `U`
(`Fact 4.2`), and `U_wc ∈ V`, the universe `U_wc` of well-complete PERs is a small reflective
subuniverse of `V = Assembly kleeneOne` via the composite reflection `V → U → U_wc`. -/
public theorem universeOfWellCompletePERs_isReflective :
    AsmIsReflective universeOfWellCompletePERs := fun X ↦ by
  obtain ⟨rU⟩ := universeOfPERs_isReflective kleeneOne X
  obtain ⟨rWC⟩ := universeOfWellCompletePERs_isReflective_in_PERs rU.code
  exact ⟨asm_reflection_comp X rU rWC⟩

/-! ## Non-Degeneracy Witness: `Σ ∈ U_wc ⊂neq U` -/

/-- Semidecidable threshold predicate `n ↦ (m < n)` as an assembly morphism `initAlg ⟶ Σ`, paired
with its pointwise specification. -/
private noncomputable def initGtHomSpec :
    ∀ m : ℕ, { f : AsmHom initAlg rosoliniSigma // ∀ n, f n = (m < n) }
  | 0 =>
      ⟨{ toFun := fun n ↦ 0 < n
         tracked := by
           refine ⟨PCA.fst kleeneOne, fun n r hr ↦ ?_⟩
           cases n with
           | zero =>
             obtain ⟨⟨e₁, he₁, hdiv⟩, _⟩ := hr
             exact ⟨e₁, he₁, iff_of_false (Nat.lt_irrefl 0) hdiv⟩
           | succ n =>
             obtain ⟨⟨e₁, he₁, hdom⟩, _⟩ := hr
             exact ⟨e₁, he₁, iff_of_true (Nat.succ_pos n) hdom⟩ },
       fun _ ↦ rfl⟩
  | m + 1 =>
      let prev := initGtHomSpec m
      ⟨{ toFun := fun n ↦ m + 1 < n
         tracked := by
           obtain ⟨ep, hep⟩ := prev.1.tracked
           obtain ⟨eEx, heEx⟩ := rosoliniExists.tracked
           let tGt : Term ℕ 1 :=
             .app (.const eEx)
               (.app (.app (.const (PCA.pairComb kleeneOne))
                 (.app (.const (PCA.fst kleeneOne)) (.var 0)))
                 (.app (.app (.const (PCA.compComb kleeneOne)) (.const ep))
                   (.app (.const (PCA.snd kleeneOne)) (.var 0))))
           refine ⟨PCA.lam₁ kleeneOne tGt, fun n r hr ↦ ?_⟩
           cases n with
           | zero =>
             obtain ⟨⟨e₁, he₁, hdiv⟩, ⟨e₂, he₂⟩⟩ := hr
             let s₀ : (asmSigma rosoliniSigma
                 (fun p ↦ asmArrow (asmOfProp p) rosoliniSigma)).Carrier :=
               ⟨False, { toFun := fun h ↦ h.down.elim,
                         tracked := ⟨kleeneOne.i, fun h ↦ h.down.elim⟩ }⟩
             have hs₀ : (asmSigma rosoliniSigma _).realizes s₀
                 (PCA.pair kleeneOne e₁ (PCA.compVal kleeneOne ep e₂)) :=
               ⟨⟨e₁, mem_kleeneOne_fst_pair _ _, iff_of_false not_false hdiv⟩,
                 ⟨PCA.compVal kleeneOne ep e₂, mem_kleeneOne_snd_pair _ _, fun h ↦ h.down.elim⟩⟩
             obtain ⟨out, hout, houtR⟩ := heEx hs₀
             refine ⟨out, ?_, ?_⟩
             · rw [PCA.app_lam₁]
               simp only [tGt, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, ap_some_some]
               exact PCA.mem_ap_of_mem kleeneOne (Part.mem_some eEx)
                 (PCA.mem_ap_pairComb kleeneOne e₁ (PCA.compVal kleeneOne ep e₂) he₁
                   (mem_kleeneOne_compComb_left ep e₂ he₂)) hout
             · rw [AsmHom.toFun_eq_coe, rosoliniExists_apply] at houtR
               exact (iff_of_false (Nat.not_lt_zero _) (fun h ↦ h.1)).trans houtR
           | succ n =>
             obtain ⟨⟨e₁, he₁, hdom⟩, ⟨e₂, he₂, hpred⟩⟩ := hr
             let s₁ : (asmSigma rosoliniSigma
                 (fun p ↦ asmArrow (asmOfProp p) rosoliniSigma)).Carrier :=
               ⟨True, AsmHom.const (asmOfProp True) (Y := rosoliniSigma) (m < n)⟩
             have hs₁ : (asmSigma rosoliniSigma _).realizes s₁
                 (PCA.pair kleeneOne e₁ (PCA.compVal kleeneOne ep e₂)) := by
               refine ⟨⟨e₁, mem_kleeneOne_fst_pair _ _, iff_of_true trivial hdom⟩,
                 ⟨PCA.compVal kleeneOne ep e₂, mem_kleeneOne_snd_pair _ _, fun _ u _ ↦ ?_⟩⟩
               obtain ⟨b, hb, hbn⟩ := hpred u
               obtain ⟨c, hc, hcr⟩ := hep hbn
               refine ⟨c, ?_, ?_⟩
               · rw [PCA.app_compVal]
                 exact PCA.mem_ap_of_mem kleeneOne (Part.mem_some ep) hb hc
               · rw [AsmHom.toFun_eq_coe, AsmHom.const_apply]
                 rw [AsmHom.toFun_eq_coe, prev.2 n] at hcr
                 exact hcr
             obtain ⟨out, hout, houtR⟩ := heEx hs₁
             refine ⟨out, ?_, ?_⟩
             · rw [PCA.app_lam₁]
               simp only [tGt, PartialCombinatoryAlgebra.eval, Matrix.cons_val_zero, ap_some_some]
               exact PCA.mem_ap_of_mem kleeneOne (Part.mem_some eEx)
                 (PCA.mem_ap_pairComb kleeneOne e₁ (PCA.compVal kleeneOne ep e₂) he₁
                   (mem_kleeneOne_compComb_left ep e₂ he₂)) hout
             · have heq : (m + 1 < n + 1) ↔ rosoliniExists s₁ := by
                 rw [rosoliniExists_apply]
                 change (m + 1 < n + 1) ↔
                   True ∧ ∀ _ : True,
                     AsmHom.const (asmOfProp True) (Y := rosoliniSigma) (m < n) ⟨trivial⟩
                 rw [AsmHom.const_apply]
                 simp
               rw [AsmHom.toFun_eq_coe] at houtR
               exact heq.trans houtR },
       fun _ ↦ rfl⟩

private noncomputable def initGtHom (m : ℕ) : AsmHom initAlg rosoliniSigma :=
  (initGtHomSpec m).1

private theorem initGtHom_apply (m n : ℕ) : initGtHom m n = (m < n) :=
  (initGtHomSpec m).2 n

/-- `initAlg` (`I`) is NOT complete: `id_I : I ⟶ I` cannot extend to `F ⟶ I`. -/
public theorem initAlg_not_isComplete : ¬IsComplete initAlg := by
  rintro ⟨c⟩
  let g : AsmHom finalCoalg initAlg := c.ext (AsmHom.id initAlg)
  let m : ℕ := g none
  have hgt : AsmHom.comp (initGtHom m) g (some (m + 1)) := by
    rw [AsmHom.comp_apply]
    have hg : g (some (m + 1)) = m + 1 := by
      have h1 := c.ext_some (AsmHom.id initAlg) (m + 1)
      rwa [AsmHom.id_apply] at h1
    rw [hg, initGtHom_apply]
    exact Nat.lt_succ_self m
  have hinf := rosoliniSigma_continuous_of_finite (AsmHom.comp (initGtHom m) g) (m + 1) hgt
  rw [AsmHom.comp_apply, initGtHom_apply] at hinf
  exact Nat.lt_irrefl m hinf

/-- `initAlg` (`I`) is NOT well-complete: `liftEta initAlg : I ⟶ L I` cannot extend to
`F ⟶ L I`. -/
public theorem initAlg_not_isWellComplete : ¬IsWellComplete initAlg := by
  rintro ⟨c⟩
  let g : AsmHom finalCoalg (liftAsm initAlg) := c.ext (liftEta initAlg)
  let proj₁ : AsmHom (liftAsm initAlg) rosoliniSigma :=
    { toFun := Sigma.fst
      tracked := ⟨PCA.fst kleeneOne, fun _ _ hr ↦ hr.1⟩ }
  have hg0 : (AsmHom.comp proj₁ g) (some 0) := by
    rw [AsmHom.comp_apply]
    have h0 : g (some 0) = liftEta initAlg 0 := c.ext_some (liftEta initAlg) 0
    rw [h0, liftEta_apply]
    exact trivial
  have hdomInf : (g none).1 := by
    have h1 := rosoliniSigma_continuous_of_finite (AsmHom.comp proj₁ g) 0 hg0
    rw [AsmHom.comp_apply] at h1
    exact h1
  let m : ℕ := (g none).2 ⟨hdomInf⟩
  let testM : AsmHom (liftAsm initAlg) rosoliniSigma :=
    AsmHom.comp rosoliniExists (liftMap (initGtHom m))
  have htestSucc : AsmHom.comp testM g (some (m + 1)) := by
    rw [AsmHom.comp_apply]
    have h1 : g (some (m + 1)) = liftEta initAlg (m + 1) := c.ext_some (liftEta initAlg) (m + 1)
    rw [h1, liftEta_apply]
    change (AsmHom.comp rosoliniExists (liftMap (initGtHom m)))
      ⟨True, AsmHom.const (asmOfProp True) (m + 1)⟩
    rw [AsmHom.comp_apply, liftMap_apply, rosoliniExists_apply]
    refine ⟨trivial, fun _ ↦ ?_⟩
    rw [AsmHom.comp_apply, AsmHom.const_apply, initGtHom_apply]
    exact Nat.lt_succ_self m
  have htestInf := rosoliniSigma_continuous_of_finite (AsmHom.comp testM g) (m + 1) htestSucc
  rw [AsmHom.comp_apply] at htestInf
  change (AsmHom.comp rosoliniExists (liftMap (initGtHom m))) (g none) at htestInf
  rw [AsmHom.comp_apply, liftMap_apply, rosoliniExists_apply] at htestInf
  have hlt : m < m := by
    have h2 := htestInf.2 hdomInf
    rw [AsmHom.comp_apply, initGtHom_apply] at h2
    exact h2
  exact Nat.lt_irrefl m hlt

/-- **Non-degeneracy witness for Section 4.2**: in Kleene's first model `kleeneOne`,
`rosoliniSigma` is a non-subsingleton (`True ≠ False`) well-complete PER lying in `U_wc`, while
`initAlg` is a PER lying in `U \ U_wc`, showing that the reflective subuniverse `U_wc ⊆ U` is
strict and non-trivial. -/
public theorem syntheticDomainTheory_nondegenerate :
    (∃ R : universeOfWellCompletePERs.code.Carrier,
      ∃ x y : (universeOfWellCompletePERs.el R).Carrier, x ≠ y) ∧
    (∃ S : PER kleeneOne, ¬IsWellComplete (modestSet S)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨⟨R, e⟩⟩ := (universeOfWellCompletePERs_sub_PERs rosoliniSigma).mpr
      ⟨rosoliniSigma_isModest, rosoliniSigma_isWellComplete⟩
    refine ⟨R, e.inv True, e.inv False, fun h ↦ ?_⟩
    have h2 : True = False := by
      have h3 := congrArg e.hom h
      rwa [e.inv_hom_id, e.inv_hom_id] at h3
    exact (by rw [← h2]; trivial : False)
  · let S := perOfModest initAlg initAlg_isModest
    refine ⟨S, fun hWC ↦ initAlg_not_isWellComplete ?_⟩
    have hcl : Nonempty (AsmClosedUnder universeOfWellCompletePERs initAlg) :=
      ⟨⟨⟨S, hWC⟩, (isoModestSetOfModest initAlg initAlg_isModest).symm⟩⟩
    exact ((universeOfWellCompletePERs_sub_PERs initAlg).mp hcl).2

end Papers.arxiv_2210_00758
