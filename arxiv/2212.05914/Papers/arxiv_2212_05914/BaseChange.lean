/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Cheng, Nan Liu, Wei Kang, "On the
   Asymptotic Capacity of Information Theoretical Privacy-preserving Epidemiological Data
   Collection", arXiv:2212.05914, https://arxiv.org/abs/2212.05914, DOI:
   https://doi.org/10.3390/e25040625. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05914.Defs


/-!
# Extension-Field Base-Change Lifting for Operational Achievability

This module proves that any operational rate $R$ achievable over a finite extension field $F'$ of
a finite field $F$ is also achievable over $F$ (`isAchievableRate_of_algebra`), by packing each
$F'$-symbol into an $m$-tuple of $F$-symbols ($m = [F' : F]$) and lifting probability spaces across
universes.

## Main declarations

* `Papers.«arxiv-2212.05914».isAchievableRate_of_algebra`: base-change invariance of
  `IsAchievableRate` under finite field extensions $F'/F$.
-/

noncomputable section

namespace Papers.arxiv_2212_05914

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory ProbabilityTheory InformationTheory Finset Filter Topology

section FieldExtensionLift

private theorem linearIndependent_algebraMap_pair {F F' : Type*} [Field F] [Field F'] [Finite F']
    [Algebra F F'] {K : ℕ} {f f' : Fin K → F} (hff' : LinearIndependent F ![f, f']) :
    LinearIndependent F' ![algebraMap F F' ∘ f, algebraMap F F' ∘ f'] := by
  let b := Module.finBasis F F'
  rw [Fintype.linearIndependent_iff] at hff' ⊢
  intro c hc i
  have hcoeff : ∀ r : Fin (Module.finrank F F'),
      b.repr (c 0) r = 0 ∧ b.repr (c 1) r = 0 := fun r ↦ by
    have hsum_r : b.repr (c 0) r • f + b.repr (c 1) r • f' = 0 := by
      ext k
      have hk := congrFun hc k
      simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Function.comp_apply, Pi.zero_apply] at hk ⊢
      have hk' : f k • c 0 + f' k • c 1 = 0 := by
        simpa [Algebra.smul_def, mul_comm] using hk
      have hrepr := congrArg (fun x ↦ b.repr x r) hk'
      rw [map_add, map_smul, map_smul, Finsupp.coe_add, Pi.add_apply,
        Finsupp.coe_smul, Finsupp.coe_smul, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hrepr
      simpa [mul_comm] using hrepr
    have hzero := hff' ![b.repr (c 0) r, b.repr (c 1) r] (by
      simpa [Fin.sum_univ_two] using hsum_r)
    exact ⟨hzero 0, hzero 1⟩
  have hc0 : c 0 = 0 := b.repr.injective (by ext r; simp [(hcoeff r).1])
  have hc1 : c 1 = 0 := b.repr.injective (by ext r; simp [(hcoeff r).2])
  fin_cases i <;> assumption

private structure LiftWrap.{u} (α : Type 0) : Type u where
  down : α

private def LiftWrap.equiv.{u} (α : Type 0) : α ≃ LiftWrap.{u} α where
  toFun a := ⟨a⟩
  invFun x := x.down
  left_inv _ := rfl
  right_inv _ := rfl

local instance instFintypeLiftWrap.{u} (α : Type 0) [Fintype α] :
    Fintype (LiftWrap.{u} α) :=
  Fintype.ofEquiv α (LiftWrap.equiv α)

local instance instMeasurableSpaceLiftWrap.{u} (α : Type 0) :
    MeasurableSpace (LiftWrap.{u} α) := ⊤

local instance instDiscreteMeasurableSpaceLiftWrap.{u} (α : Type 0) :
    DiscreteMeasurableSpace (LiftWrap.{u} α) := ⟨fun _ ↦ trivial⟩

local instance instMeasurableSingletonClassLiftWrap.{u} (α : Type 0) :
    MeasurableSingletonClass (LiftWrap.{u} α) := ⟨fun _ ↦ trivial⟩

private def liftWrapMeasEquiv.{u} (X : Type 0) [MeasurableSpace X] [DiscreteMeasurableSpace X] :
    X ≃ᵐ LiftWrap.{u} X where
  toEquiv := LiftWrap.equiv X
  measurable_toFun := Measurable.of_discrete
  measurable_invFun := fun _ _ ↦ trivial

private theorem map_liftWrap_shannonEntropyRVReal.{u} {Ω' X : Type 0}
    [MeasurableSpace Ω'] [DiscreteMeasurableSpace Ω']
    [Fintype X] [MeasurableSpace X]
    (P' : Measure Ω') (U : Ω' → X) :
    shannonEntropyRVReal (U ∘ LiftWrap.down) (P'.map (LiftWrap.equiv.{u} Ω')) =
      shannonEntropyRVReal U P' := by
  rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  rfl

private theorem map_liftWrap_condEntropyRVReal.{u} {Ω' X Y : Type 0}
    [MeasurableSpace Ω'] [DiscreteMeasurableSpace Ω']
    [Fintype X] [MeasurableSpace X]
    [Fintype Y] [MeasurableSpace Y]
    (P' : Measure Ω') (U : Ω' → X) (V : Ω' → Y) :
    condEntropyRVReal (U ∘ LiftWrap.down) (V ∘ LiftWrap.down)
        (P'.map (LiftWrap.equiv.{u} Ω')) =
      condEntropyRVReal U V P' := by
  rw [condEntropyRVReal_def, condEntropyRVReal_def,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  rfl

private theorem map_liftWrap_toReal_mutualInfoRV.{u} {Ω' X₁ Y₁ X₂ Y₂ : Type 0}
    [MeasurableSpace Ω'] [DiscreteMeasurableSpace Ω']
    [Finite X₁] [MeasurableSpace X₁] [MeasurableSingletonClass X₁]
    [Finite Y₁] [MeasurableSpace Y₁] [MeasurableSingletonClass Y₁]
    [Finite X₂]
    [Finite Y₂]
    (P' : Measure Ω') [IsProbabilityMeasure P']
    (eX : X₁ ≃ᵐ LiftWrap.{u} X₂) (eY : Y₁ ≃ᵐ LiftWrap.{u} Y₂)
    (U : Ω' → X₁) (V : Ω' → Y₁) :
    (mutualInfoRV (eX ∘ U ∘ LiftWrap.down) (eY ∘ V ∘ LiftWrap.down)
        (P'.map (LiftWrap.equiv.{u} Ω'))).toReal =
      (mutualInfoRV U V P').toReal := by
  cases nonempty_fintype X₁; cases nonempty_fintype Y₁
  cases nonempty_fintype X₂; cases nonempty_fintype Y₂
  have : IsProbabilityMeasure (P'.map (LiftWrap.equiv.{u} Ω')) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have h1 := toReal_mutualInfoRV_eq_sub_condEntropyRVReal
    (P := P'.map (LiftWrap.equiv.{u} Ω'))
    (U := eX ∘ U ∘ LiftWrap.down) (V := eY ∘ V ∘ LiftWrap.down)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have h2 := toReal_mutualInfoRV_eq_sub_condEntropyRVReal (P := P') (U := U) (V := V)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have hs := shannonEntropyRVReal_comp_equiv eX
    (U := U ∘ LiftWrap.down) (P := P'.map (LiftWrap.equiv.{u} Ω'))
    Measurable.of_discrete.aemeasurable
  have hc1 := condEntropyRVReal_comp_equiv_left eX
    (U := U ∘ LiftWrap.down) (V := eY ∘ V ∘ LiftWrap.down)
    (P := P'.map (LiftWrap.equiv.{u} Ω'))
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have hc2 := condEntropyRVReal_comp_equiv_right eY
    (U := U ∘ LiftWrap.down) (V := V ∘ LiftWrap.down)
    (P := P'.map (LiftWrap.equiv.{u} Ω'))
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  rw [hs, hc1, hc2, map_liftWrap_shannonEntropyRVReal, map_liftWrap_condEntropyRVReal] at h1
  exact h1.trans h2.symm

public section

/-- **Base-change lifting for `IsAchievableRate`**: any rate achievable over a finite extension
field `F'` of `F` is also achievable over `F` by packing each `F'`-symbol as an `m`-tuple of
`F`-symbols (`m = [F' : F]`). -/
theorem isAchievableRate_of_algebra.{u} {F : Type u} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (F' : Type 0) [Field F'] [Fintype F'] [MeasurableSpace F'] [MeasurableSingletonClass F']
    [Algebra F F'] {K N E : ℕ} {R : ℝ} (hR : IsAchievableRate.{0} F' K N E R) :
    IsAchievableRate.{u} F K N E R := by
  rcases hR with ⟨hR0, L', S', hL'_tend, hPe'_tend, hrate'⟩
  let m : ℕ := Module.finrank F F'
  have hm_pos : 0 < m := Module.finrank_pos
  let b : Module.Basis (Fin m) F F' := Module.finBasis F F'
  let φ : F' ≃ₗ[F] (Fin m → F) := b.equivFun
  have hcard_F' : Fintype.card F' = Fintype.card F ^ m := by
    rw [Fintype.card_congr φ.toEquiv, Fintype.card_fun, Fintype.card_fin]
  have hlog_F' : Real.log (Fintype.card F') = (m : ℝ) * Real.log (Fintype.card F) := by
    rw [hcard_F', Nat.cast_pow, Real.log_pow]
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
  let packExt : ∀ {L₀ : ℕ}, (Fin L₀ → F') ≃ₗ[F] (Fin (L₀ * m) → F) := fun {L₀} ↦
    { toFun := fun y idx ↦ φ (y (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2
      invFun := fun Y l ↦ φ.symm (fun j ↦ Y (finProdFinEquiv (l, j)))
      left_inv := fun y ↦ by
        funext l
        apply φ.injective
        ext j
        simp
      right_inv := fun Y ↦ by
        funext idx
        change φ (φ.symm fun j ↦ Y (finProdFinEquiv ((finProdFinEquiv.symm idx).1, j)))
          (finProdFinEquiv.symm idx).2 = Y idx
        rw [φ.apply_symm_apply]
        exact congrArg Y (finProdFinEquiv.apply_symm_apply idx)
      map_add' := fun y₁ y₂ ↦ by funext idx; simp
      map_smul' := fun c y ↦ by funext idx; simp }
  have hlin_pack : ∀ {L₀ : ℕ} (f : Fin K → F) (w : Fin K → Fin L₀ → F'),
      linearCombMsg f (fun k ↦ packExt (w k)) =
        packExt (linearCombMsg (algebraMap F F' ∘ f) w) := fun {L₀} f w ↦ by
    ext idx
    have hsum : (∑ k : Fin K, f k • packExt (w k)) idx =
        packExt (∑ k : Fin K, f k • w k) idx := by
      have h1 : (∑ k : Fin K, f k • packExt (w k)) =
          packExt (∑ k : Fin K, f k • w k) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ (packExt.map_smul (f k) (w k)).symm
      exact congrFun h1 idx
    have hlhs : linearCombMsg f (fun k ↦ packExt (w k)) idx =
        (∑ k : Fin K, f k • packExt (w k)) idx := by
      rw [linearCombMsg_apply, Finset.sum_apply]
      simp [smul_eq_mul]
    have hrhs : linearCombMsg (algebraMap F F' ∘ f) w = ∑ k : Fin K, f k • w k := by
      ext l
      rw [linearCombMsg_apply, Finset.sum_apply]
      simp [Algebra.smul_def]
    rw [hlhs, hrhs, hsum]
  let liftInst : ∀ j : ℕ, SchemeInstance.{u} F K N E (L' j * m) := fun j ↦
    let inst := S' j
    let _ := inst.instMΩ
    have := inst.instDΩ
    have := inst.instP
    let _ := inst.instFNoise
    let _ := inst.instMNoise
    have := inst.instMSNoise
    let _ := inst.instFShare
    let _ := inst.instMShare
    have := inst.instMSShare
    let _ := inst.instFCollRand
    let _ := inst.instMCollRand
    have := inst.instMSCollRand
    let _ := inst.instFQuery
    let _ := inst.instMQuery
    have := inst.instMSQuery
    let _ := inst.instFAnswer
    let _ := inst.instMAnswer
    have := inst.instMSAnswer
    let P : Measure (LiftWrap.{u} inst.Ω) := inst.P.map (LiftWrap.equiv.{u} inst.Ω)
    have hP : IsProbabilityMeasure P :=
      (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
    { Ω := LiftWrap.{u} inst.Ω
      instMΩ := inferInstance
      instDΩ := inferInstance
      P := P
      instP := hP
      Noise := LiftWrap.{u} inst.Noise
      instFNoise := inferInstance
      instMNoise := inferInstance
      instMSNoise := inferInstance
      Share := LiftWrap.{u} inst.Share
      instFShare := inferInstance
      instMShare := inferInstance
      instMSShare := inferInstance
      CollRand := LiftWrap.{u} inst.CollRand
      instFCollRand := inferInstance
      instMCollRand := inferInstance
      instMSCollRand := inferInstance
      Query := LiftWrap.{u} inst.Query
      instFQuery := inferInstance
      instMQuery := inferInstance
      instMSQuery := inferInstance
      Answer := LiftWrap.{u} inst.Answer
      instFAnswer := inferInstance
      instMAnswer := inferInstance
      instMSAnswer := inferInstance
      scheme :=
        { W := fun ω k ↦ packExt (inst.scheme.W ω.down k)
          Z := fun ω k ↦ ⟨inst.scheme.Z ω.down k⟩
          D := fun k n ω ↦ ⟨inst.scheme.D k n ω.down⟩
          Z' := fun ω ↦ ⟨inst.scheme.Z' ω.down⟩
          Q := fun f n ω ↦ ⟨inst.scheme.Q (algebraMap F F' ∘ f) n ω.down⟩
          answerFn := fun n q d ↦ ⟨inst.scheme.answerFn n q.down (fun k ↦ (d k).down)⟩
          A := fun f n ω ↦ ⟨inst.scheme.A (algebraMap F F' ∘ f) n ω.down⟩
          answer_eq := fun f n ω ↦ congrArg LiftWrap.mk
            (inst.scheme.answer_eq (algebraMap F F' ∘ f) n ω.down)
          reconstruct := fun ans qry f z' ↦
            packExt (inst.scheme.reconstruct (fun n ↦ (ans n).down) (fun n ↦ (qry n).down)
              (algebraMap F F' ∘ f) z'.down)
          msg_uniform := by
            let eW : (Fin K → Fin (L' j) → F') ≃ᵐ (Fin K → Fin (L' j * m) → F) :=
              ⟨Equiv.piCongrRight fun _ ↦ packExt.toEquiv,
                Measurable.of_discrete, Measurable.of_discrete⟩
            have h1 : shannonEntropyRVReal (fun ω k ↦ packExt (inst.scheme.W ω.down k)) P =
                shannonEntropyRVReal (inst.scheme.W ∘ LiftWrap.down) P := by
              change shannonEntropyRVReal (eW ∘ (inst.scheme.W ∘ LiftWrap.down)) P = _
              exact shannonEntropyRVReal_comp_equiv eW Measurable.of_discrete.aemeasurable
            rw [h1, map_liftWrap_shannonEntropyRVReal, inst.scheme.msg_uniform,
              Fintype.card_congr eW.toEquiv]
          user_privacy_servers := fun S hS ↦ by
            let eD : (Fin K × ↥S → inst.Share) ≃ᵐ
                LiftWrap.{u} (Fin K × ↥S → inst.Share) :=
              liftWrapMeasEquiv _
            let eD' : LiftWrap.{u} (Fin K × ↥S → inst.Share) ≃ᵐ
                (Fin K × ↥S → LiftWrap.{u} inst.Share) :=
              ⟨⟨fun p q ↦ ⟨p.down q⟩, fun g ↦ ⟨fun q ↦ (g q).down⟩,
                  fun _ ↦ rfl, fun _ ↦ rfl⟩,
                Measurable.of_discrete, Measurable.of_discrete⟩
            let eW : (Fin K → Fin (L' j) → F') ≃ᵐ LiftWrap.{u} (Fin K → Fin (L' j) → F') :=
              liftWrapMeasEquiv _
            let eW' : LiftWrap.{u} (Fin K → Fin (L' j) → F') ≃ᵐ
                (Fin K → Fin (L' j * m) → F) :=
              ⟨(LiftWrap.equiv _).symm.trans (Equiv.piCongrRight fun _ ↦ packExt.toEquiv),
                Measurable.of_discrete, Measurable.of_discrete⟩
            have hD : (fun ω (p : Fin K × ↥S) ↦ (⟨inst.scheme.D p.1 p.2.1 ω.down⟩ :
                LiftWrap.{u} inst.Share)) =
                eD' ∘ (eD ∘ (fun ω (p : Fin K × ↥S) ↦ inst.scheme.D p.1 p.2.1 ω) ∘
                  LiftWrap.down) := rfl
            have hW : (fun ω k ↦ packExt (inst.scheme.W ω.down k)) =
                eW' ∘ (eW ∘ inst.scheme.W ∘ LiftWrap.down) := rfl
            have h0 := inst.scheme.user_privacy_servers S hS
            rw [qaryMutualInfo_def, div_eq_zero_iff] at h0 ⊢
            have h0' : (mutualInfoRV (fun ω (p : Fin K × ↥S) ↦ inst.scheme.D p.1 p.2.1 ω)
                inst.scheme.W inst.P).toReal = 0 :=
              h0.resolve_right (log_card_ne_zero F')
            have hmi := map_liftWrap_toReal_mutualInfoRV inst.P eD eW
              (fun ω (p : Fin K × ↥S) ↦ inst.scheme.D p.1 p.2.1 ω) inst.scheme.W
            have he1 := toReal_mutualInfoRV_eq_sub_condEntropyRVReal (P := P)
              (U := eD' ∘ (eD ∘ (fun ω (p : Fin K × ↥S) ↦ inst.scheme.D p.1 p.2.1 ω) ∘
                LiftWrap.down))
              (V := eW' ∘ (eW ∘ inst.scheme.W ∘ LiftWrap.down))
              Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
            have he2 := toReal_mutualInfoRV_eq_sub_condEntropyRVReal (P := P)
              (U := eD ∘ (fun ω (p : Fin K × ↥S) ↦ inst.scheme.D p.1 p.2.1 ω) ∘ LiftWrap.down)
              (V := eW ∘ inst.scheme.W ∘ LiftWrap.down)
              Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
            rw [shannonEntropyRVReal_comp_equiv eD' Measurable.of_discrete.aemeasurable,
              condEntropyRVReal_comp_equiv_left eD' Measurable.of_discrete.aemeasurable
                Measurable.of_discrete.aemeasurable,
              condEntropyRVReal_comp_equiv_right eW' Measurable.of_discrete.aemeasurable
                Measurable.of_discrete.aemeasurable] at he1
            left
            rw [hD, hW, he1, ← he2, hmi, h0']
          upload_det := fun k ↦ by
            let eL : (Fin N → inst.Share) ≃ᵐ (Fin N → LiftWrap.{u} inst.Share) :=
              ⟨Equiv.piCongrRight fun _ ↦ LiftWrap.equiv _,
                Measurable.of_discrete, Measurable.of_discrete⟩
            let eR : ((Fin (L' j) → F') × inst.Noise) ≃ᵐ
                ((Fin (L' j * m) → F) × LiftWrap.{u} inst.Noise) :=
              ⟨packExt.toEquiv.prodCongr (LiftWrap.equiv _),
                Measurable.of_discrete, Measurable.of_discrete⟩
            have h0 := inst.scheme.upload_det k
            rw [qaryCondEntropy_def, div_eq_zero_iff] at h0 ⊢
            left
            have h0' : condEntropyRVReal (fun ω (n : Fin N) ↦ inst.scheme.D k n ω)
                (fun ω ↦ (inst.scheme.W ω k, inst.scheme.Z ω k)) inst.P = 0 :=
              h0.resolve_right (log_card_ne_zero F')
            rw [← map_liftWrap_condEntropyRVReal inst.P
                (fun ω (n : Fin N) ↦ inst.scheme.D k n ω)
                (fun ω ↦ (inst.scheme.W ω k, inst.scheme.Z ω k))] at h0'
            have hc1 := condEntropyRVReal_comp_equiv_left eL
              (U := (fun ω (n : Fin N) ↦ inst.scheme.D k n ω) ∘ LiftWrap.down)
              (V := (fun ω ↦ (inst.scheme.W ω k, inst.scheme.Z ω k)) ∘ LiftWrap.down)
              (P := P) Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
            have hc2 := condEntropyRVReal_comp_equiv_right eR
              (U := eL ∘ (fun ω (n : Fin N) ↦ inst.scheme.D k n ω) ∘ LiftWrap.down)
              (V := (fun ω ↦ (inst.scheme.W ω k, inst.scheme.Z ω k)) ∘ LiftWrap.down)
              (P := P) Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
            exact hc2.trans (hc1.trans h0')
          query_det := fun f n ↦ by
            let eL : inst.Query ≃ᵐ LiftWrap.{u} inst.Query := liftWrapMeasEquiv inst.Query
            let eR : inst.CollRand ≃ᵐ LiftWrap.{u} inst.CollRand := liftWrapMeasEquiv inst.CollRand
            have h0 := inst.scheme.query_det (algebraMap F F' ∘ f) n
            rw [qaryCondEntropy_def, div_eq_zero_iff] at h0 ⊢
            left
            have h0' : condEntropyRVReal (inst.scheme.Q (algebraMap F F' ∘ f) n)
                inst.scheme.Z' inst.P = 0 := h0.resolve_right (log_card_ne_zero F')
            rw [← map_liftWrap_condEntropyRVReal inst.P
                (inst.scheme.Q (algebraMap F F' ∘ f) n) inst.scheme.Z'] at h0'
            have hc1 := condEntropyRVReal_comp_equiv_left eL
              (U := inst.scheme.Q (algebraMap F F' ∘ f) n ∘ LiftWrap.down)
              (V := inst.scheme.Z' ∘ LiftWrap.down)
              (P := P) Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
            have hc2 := condEntropyRVReal_comp_equiv_right eR
              (U := eL ∘ inst.scheme.Q (algebraMap F F' ∘ f) n ∘ LiftWrap.down)
              (V := inst.scheme.Z' ∘ LiftWrap.down)
              (P := P) Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
            exact hc2.trans (hc1.trans h0')
          msg_noise_query_indep := fun f ↦ by
            let eL : ((Fin K → Fin (L' j) → F') × (Fin K → inst.Noise)) ≃ᵐ
                LiftWrap.{u} ((Fin K → Fin (L' j) → F') × (Fin K → inst.Noise)) :=
              liftWrapMeasEquiv _
            let eL' : LiftWrap.{u} ((Fin K → Fin (L' j) → F') × (Fin K → inst.Noise)) ≃ᵐ
                ((Fin K → Fin (L' j * m) → F) × (Fin K → LiftWrap.{u} inst.Noise)) :=
              ⟨(LiftWrap.equiv _).symm.trans ((Equiv.piCongrRight fun _ ↦ packExt.toEquiv).prodCongr
                (Equiv.piCongrRight fun _ ↦ LiftWrap.equiv _)),
                Measurable.of_discrete, Measurable.of_discrete⟩
            let eR : ((Fin N → inst.Query) × inst.CollRand) ≃ᵐ
                LiftWrap.{u} ((Fin N → inst.Query) × inst.CollRand) :=
              liftWrapMeasEquiv _
            let eR' : LiftWrap.{u} ((Fin N → inst.Query) × inst.CollRand) ≃ᵐ
                ((Fin N → LiftWrap.{u} inst.Query) × LiftWrap.{u} inst.CollRand) :=
              ⟨(LiftWrap.equiv _).symm.trans ((Equiv.piCongrRight fun _ ↦
                LiftWrap.equiv _).prodCongr (LiftWrap.equiv _)),
                Measurable.of_discrete, Measurable.of_discrete⟩
            have h0 := inst.scheme.msg_noise_query_indep (algebraMap F F' ∘ f)
            rw [qaryMutualInfo_def, div_eq_zero_iff] at h0 ⊢
            have h0' : (mutualInfoRV (fun ω ↦ (inst.scheme.W ω, inst.scheme.Z ω))
                (fun ω ↦ (fun n ↦ inst.scheme.Q (algebraMap F F' ∘ f) n ω, inst.scheme.Z' ω))
                inst.P).toReal = 0 := h0.resolve_right (log_card_ne_zero F')
            have hmi := map_liftWrap_toReal_mutualInfoRV inst.P eL eR
              (fun ω ↦ (inst.scheme.W ω, inst.scheme.Z ω))
              (fun ω ↦ (fun n ↦ inst.scheme.Q (algebraMap F F' ∘ f) n ω, inst.scheme.Z' ω))
            have he1 := toReal_mutualInfoRV_eq_sub_condEntropyRVReal (P := P)
              (U := eL' ∘ (eL ∘ (fun ω ↦ (inst.scheme.W ω, inst.scheme.Z ω)) ∘ LiftWrap.down))
              (V := eR' ∘ (eR ∘ (fun ω ↦ (fun n ↦ inst.scheme.Q (algebraMap F F' ∘ f) n ω,
                inst.scheme.Z' ω)) ∘ LiftWrap.down))
              Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
            have he2 := toReal_mutualInfoRV_eq_sub_condEntropyRVReal (P := P)
              (U := eL ∘ (fun ω ↦ (inst.scheme.W ω, inst.scheme.Z ω)) ∘ LiftWrap.down)
              (V := eR ∘ (fun ω ↦ (fun n ↦ inst.scheme.Q (algebraMap F F' ∘ f) n ω,
                inst.scheme.Z' ω)) ∘ LiftWrap.down)
              Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
            rw [shannonEntropyRVReal_comp_equiv eL' Measurable.of_discrete.aemeasurable,
              condEntropyRVReal_comp_equiv_left eL' Measurable.of_discrete.aemeasurable
                Measurable.of_discrete.aemeasurable,
              condEntropyRVReal_comp_equiv_right eR' Measurable.of_discrete.aemeasurable
                Measurable.of_discrete.aemeasurable] at he1
            left
            change (mutualInfoRV
              (eL' ∘ (eL ∘ (fun ω ↦ (inst.scheme.W ω, inst.scheme.Z ω)) ∘ LiftWrap.down))
              (eR' ∘ (eR ∘ (fun ω ↦ (fun n ↦ inst.scheme.Q (algebraMap F F' ∘ f) n ω,
                inst.scheme.Z' ω)) ∘ LiftWrap.down)) P).toReal = 0
            rw [he1, ← he2, hmi, h0']
          user_privacy_collector := fun f ↦ by
            let f' := algebraMap F F' ∘ f
            let eW : (Fin K → Fin (L' j) → F') ≃ᵐ (Fin K → Fin (L' j * m) → F) :=
              ⟨Equiv.piCongrRight fun _ ↦ packExt.toEquiv,
                Measurable.of_discrete, Measurable.of_discrete⟩
            let eObs : ((Fin N → inst.Answer) × (Fin N → inst.Query) × inst.CollRand) ≃ᵐ
                ((Fin N → LiftWrap.{u} inst.Answer) × (Fin N → LiftWrap.{u} inst.Query) ×
                  LiftWrap.{u} inst.CollRand) :=
              ⟨(Equiv.piCongrRight fun _ ↦ LiftWrap.equiv _).prodCongr
                ((Equiv.piCongrRight fun _ ↦ LiftWrap.equiv _).prodCongr (LiftWrap.equiv _)),
                Measurable.of_discrete, Measurable.of_discrete⟩
            let eWF : (Fin (L' j) → F') ≃ᵐ (Fin (L' j * m) → F) :=
              ⟨packExt.toEquiv, Measurable.of_discrete, Measurable.of_discrete⟩
            have h0 := inst.scheme.user_privacy_collector f'
            rw [qaryCondMutualInfo_def, condMutualInfoRVReal_def, div_eq_zero_iff] at h0 ⊢
            left
            have h0' : condEntropyRVReal inst.scheme.W (linearCombMsgRV f' inst.scheme.W) inst.P +
                condEntropyRVReal
                  (fun ω ↦ (fun n ↦ inst.scheme.A f' n ω, fun n ↦ inst.scheme.Q f' n ω,
                    inst.scheme.Z' ω)) (linearCombMsgRV f' inst.scheme.W) inst.P -
                condEntropyRVReal
                  (fun ω ↦ (inst.scheme.W ω,
                    (fun n ↦ inst.scheme.A f' n ω, fun n ↦ inst.scheme.Q f' n ω,
                      inst.scheme.Z' ω))) (linearCombMsgRV f' inst.scheme.W) inst.P = 0 :=
              h0.resolve_right (log_card_ne_zero F')
            have hW_eq : (fun ω : LiftWrap.{u} inst.Ω ↦
                fun k ↦ packExt (inst.scheme.W ω.down k)) =
                eW ∘ inst.scheme.W ∘ LiftWrap.down := rfl
            have hObs_eq : (fun ω : LiftWrap.{u} inst.Ω ↦
                (fun n ↦ (⟨inst.scheme.A f' n ω.down⟩ : LiftWrap.{u} inst.Answer),
                  fun n ↦ (⟨inst.scheme.Q f' n ω.down⟩ : LiftWrap.{u} inst.Query),
                  (⟨inst.scheme.Z' ω.down⟩ : LiftWrap.{u} inst.CollRand))) =
                eObs ∘ (fun ω ↦ (fun n ↦ inst.scheme.A f' n ω,
                  fun n ↦ inst.scheme.Q f' n ω, inst.scheme.Z' ω)) ∘ LiftWrap.down := rfl
            have hWF_eq : linearCombMsgRV f (fun ω : LiftWrap.{u} inst.Ω ↦
                fun k ↦ packExt (inst.scheme.W ω.down k)) =
                eWF ∘ linearCombMsgRV f' inst.scheme.W ∘ LiftWrap.down := by
              funext ω; exact hlin_pack f (inst.scheme.W ω.down)
            have hJoint_eq : (fun ω : LiftWrap.{u} inst.Ω ↦
                ((fun k ↦ packExt (inst.scheme.W ω.down k)),
                  (fun n ↦ (⟨inst.scheme.A f' n ω.down⟩ : LiftWrap.{u} inst.Answer),
                    fun n ↦ (⟨inst.scheme.Q f' n ω.down⟩ : LiftWrap.{u} inst.Query),
                    (⟨inst.scheme.Z' ω.down⟩ : LiftWrap.{u} inst.CollRand)))) =
                (eW.prodCongr eObs) ∘ (fun ω ↦ (inst.scheme.W ω,
                  (fun n ↦ inst.scheme.A f' n ω, fun n ↦ inst.scheme.Q f' n ω,
                    inst.scheme.Z' ω))) ∘ LiftWrap.down := rfl
            have hT1 : condEntropyRVReal (eW ∘ inst.scheme.W ∘ LiftWrap.down)
                (eWF ∘ linearCombMsgRV f' inst.scheme.W ∘ LiftWrap.down) P =
                condEntropyRVReal inst.scheme.W (linearCombMsgRV f' inst.scheme.W) inst.P := by
              have ha := condEntropyRVReal_comp_equiv_left eW
                (U := inst.scheme.W ∘ LiftWrap.down)
                (V := eWF ∘ linearCombMsgRV f' inst.scheme.W ∘ LiftWrap.down) (P := P)
                Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
              have hb := condEntropyRVReal_comp_equiv_right eWF
                (U := inst.scheme.W ∘ LiftWrap.down)
                (V := linearCombMsgRV f' inst.scheme.W ∘ LiftWrap.down) (P := P)
                Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
              exact ha.trans (hb.trans (map_liftWrap_condEntropyRVReal inst.P _ _))
            have hT2 : condEntropyRVReal
                (eObs ∘ (fun ω ↦ (fun n ↦ inst.scheme.A f' n ω, fun n ↦ inst.scheme.Q f' n ω,
                  inst.scheme.Z' ω)) ∘ LiftWrap.down)
                (eWF ∘ linearCombMsgRV f' inst.scheme.W ∘ LiftWrap.down) P =
                condEntropyRVReal (fun ω ↦ (fun n ↦ inst.scheme.A f' n ω,
                  fun n ↦ inst.scheme.Q f' n ω, inst.scheme.Z' ω))
                  (linearCombMsgRV f' inst.scheme.W) inst.P := by
              have ha := condEntropyRVReal_comp_equiv_left eObs
                (U := (fun ω ↦ (fun n ↦ inst.scheme.A f' n ω, fun n ↦ inst.scheme.Q f' n ω,
                  inst.scheme.Z' ω)) ∘ LiftWrap.down)
                (V := eWF ∘ linearCombMsgRV f' inst.scheme.W ∘ LiftWrap.down) (P := P)
                Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
              have hb := condEntropyRVReal_comp_equiv_right eWF
                (U := (fun ω ↦ (fun n ↦ inst.scheme.A f' n ω, fun n ↦ inst.scheme.Q f' n ω,
                  inst.scheme.Z' ω)) ∘ LiftWrap.down)
                (V := linearCombMsgRV f' inst.scheme.W ∘ LiftWrap.down) (P := P)
                Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
              exact ha.trans (hb.trans (map_liftWrap_condEntropyRVReal inst.P _ _))
            have hT3 : condEntropyRVReal
                ((eW.prodCongr eObs) ∘ (fun ω ↦ (inst.scheme.W ω,
                  (fun n ↦ inst.scheme.A f' n ω, fun n ↦ inst.scheme.Q f' n ω,
                    inst.scheme.Z' ω))) ∘ LiftWrap.down)
                (eWF ∘ linearCombMsgRV f' inst.scheme.W ∘ LiftWrap.down) P =
                condEntropyRVReal (fun ω ↦ (inst.scheme.W ω,
                  (fun n ↦ inst.scheme.A f' n ω, fun n ↦ inst.scheme.Q f' n ω,
                    inst.scheme.Z' ω)))
                  (linearCombMsgRV f' inst.scheme.W) inst.P := by
              have ha := condEntropyRVReal_comp_equiv_left (eW.prodCongr eObs)
                (U := (fun ω ↦ (inst.scheme.W ω,
                  (fun n ↦ inst.scheme.A f' n ω, fun n ↦ inst.scheme.Q f' n ω,
                    inst.scheme.Z' ω))) ∘ LiftWrap.down)
                (V := eWF ∘ linearCombMsgRV f' inst.scheme.W ∘ LiftWrap.down) (P := P)
                Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
              have hb := condEntropyRVReal_comp_equiv_right eWF
                (U := (fun ω ↦ (inst.scheme.W ω,
                  (fun n ↦ inst.scheme.A f' n ω, fun n ↦ inst.scheme.Q f' n ω,
                    inst.scheme.Z' ω))) ∘ LiftWrap.down)
                (V := linearCombMsgRV f' inst.scheme.W ∘ LiftWrap.down) (P := P)
                Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
              exact ha.trans (hb.trans (map_liftWrap_condEntropyRVReal inst.P _ _))
            rw [hWF_eq, hW_eq, hObs_eq, hJoint_eq, hT1, hT2, hT3, h0']
          collector_privacy_server := fun n f₁ f₂ hli ↦ by
            have hli' := linearIndependent_algebraMap_pair (F := F) (F' := F') hli
            let proj : inst.Answer × inst.Query × (Fin K → Fin (L' j) → F') →
                LiftWrap.{u} inst.Answer × LiftWrap.{u} inst.Query ×
                  (Fin K → Fin (L' j * m) → F) :=
              fun p ↦ (⟨p.1⟩, ⟨p.2.1⟩, fun k ↦ packExt (p.2.2 k))
            have hmap : ∀ f0 : Fin K → F,
                P.map (fun ω ↦ (⟨inst.scheme.A (algebraMap F F' ∘ f0) n ω.down⟩,
                  ⟨inst.scheme.Q (algebraMap F F' ∘ f0) n ω.down⟩,
                  fun k ↦ packExt (inst.scheme.W ω.down k))) =
                (inst.P.map (fun ω ↦ (inst.scheme.A (algebraMap F F' ∘ f0) n ω,
                  inst.scheme.Q (algebraMap F F' ∘ f0) n ω, inst.scheme.W ω))).map proj :=
              fun f0 ↦ by
                have h1 : P.map ((proj ∘ fun ω ↦ (inst.scheme.A (algebraMap F F' ∘ f0) n ω,
                    inst.scheme.Q (algebraMap F F' ∘ f0) n ω, inst.scheme.W ω)) ∘
                    LiftWrap.down) =
                    (inst.P.map (fun ω ↦ (inst.scheme.A (algebraMap F F' ∘ f0) n ω,
                      inst.scheme.Q (algebraMap F F' ∘ f0) n ω, inst.scheme.W ω))).map proj := by
                  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
                    Measure.map_map Measurable.of_discrete Measurable.of_discrete]
                  rfl
                exact h1
            rw [hmap f₁, hmap f₂,
              inst.scheme.collector_privacy_server n _ _ hli'] } }
  refine ⟨hR0, fun j ↦ L' j * m, liftInst, ?_, ?_, ?_⟩
  · refine tendsto_atTop_atTop.mpr fun b ↦ ?_
    obtain ⟨j₀, hj₀⟩ := tendsto_atTop_atTop.mp hL'_tend b
    exact ⟨j₀, fun j hj ↦ (hj₀ j hj).trans (Nat.le_mul_of_pos_right _ hm_pos)⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hPe'_tend
      (Eventually.of_forall fun j ↦ (liftInst j).scheme.maxDecodingErrorProb_nonneg)
      (Eventually.of_forall fun j ↦ ?_)
    refine Finset.sup'_le _ _ fun f _ ↦ ?_
    let inst := S' j
    let _ := inst.instMΩ
    have := inst.instDΩ
    have := inst.instP
    let _ := inst.instFNoise
    let _ := inst.instMNoise
    have := inst.instMSNoise
    let _ := inst.instFShare
    let _ := inst.instMShare
    have := inst.instMSShare
    let _ := inst.instFCollRand
    let _ := inst.instMCollRand
    have := inst.instMSCollRand
    let _ := inst.instFQuery
    let _ := inst.instMQuery
    have := inst.instMSQuery
    let _ := inst.instFAnswer
    let _ := inst.instMAnswer
    have := inst.instMSAnswer
    let f' := algebraMap F F' ∘ f
    have hset : {ω : LiftWrap.{u} inst.Ω | (liftInst j).scheme.reconstructedMsg f ω ≠
        linearCombMsgRV f (liftInst j).scheme.W ω} =
        LiftWrap.down ⁻¹' {ω : inst.Ω | inst.scheme.reconstructedMsg f' ω ≠
          linearCombMsgRV f' inst.scheme.W ω} := by
      ext ⟨ω⟩
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, ne_eq]
      change (packExt (inst.scheme.reconstructedMsg f' ω) ≠
          linearCombMsg f (fun k ↦ packExt (inst.scheme.W ω k))) ↔ _
      rw [hlin_pack f (inst.scheme.W ω)]
      exact not_congr packExt.injective.eq_iff
    have herr : (liftInst j).scheme.decodingErrorProb f = inst.scheme.decodingErrorProb f' := by
      rw [EpidemiologicalScheme.decodingErrorProb_def, EpidemiologicalScheme.decodingErrorProb_def,
        hset]
      change (inst.P.map (LiftWrap.equiv.{u} inst.Ω)).real (LiftWrap.down ⁻¹' _) = _
      rw [Measure.real_def, Measure.map_apply Measurable.of_discrete
        (DiscreteMeasurableSpace.forall_measurableSet _)]
      rfl
    rw [herr]
    exact inst.scheme.decodingErrorProb_le_maxDecodingErrorProb f'
  · intro j f hf
    let inst := S' j
    let _ := inst.instMΩ
    have := inst.instDΩ
    have := inst.instP
    let _ := inst.instFNoise
    let _ := inst.instMNoise
    have := inst.instMSNoise
    let _ := inst.instFShare
    let _ := inst.instMShare
    have := inst.instMSShare
    let _ := inst.instFCollRand
    let _ := inst.instMCollRand
    have := inst.instMSCollRand
    let _ := inst.instFQuery
    let _ := inst.instMQuery
    have := inst.instMSQuery
    let _ := inst.instFAnswer
    let _ := inst.instMAnswer
    have := inst.instMSAnswer
    let f' : Fin K → F' := algebraMap F F' ∘ f
    have hf' : f' ≠ 0 := fun h ↦ hf (by
      ext k
      exact (algebraMap F F').injective (by simpa [f'] using congrFun h k))
    have hcomm : (liftInst j).scheme.commRate f = inst.scheme.commRate f' := by
      rw [EpidemiologicalScheme.commRate_def, EpidemiologicalScheme.commRate_def]
      have hsum : ∑ n : Fin N, qaryEntropy F ((liftInst j).scheme.A f n) (liftInst j).P =
          (m : ℝ) * ∑ n : Fin N, qaryEntropy F' (inst.scheme.A f' n) inst.P := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        let eA : inst.Answer ≃ᵐ LiftWrap.{u} inst.Answer := liftWrapMeasEquiv inst.Answer
        change shannonEntropyRVReal (eA ∘ inst.scheme.A f' n ∘ LiftWrap.down)
            (inst.P.map (LiftWrap.equiv.{u} inst.Ω)) / Real.log (Fintype.card F) =
          (m : ℝ) *
            (shannonEntropyRVReal (inst.scheme.A f' n) inst.P / Real.log (Fintype.card F'))
        have hs1 := shannonEntropyRVReal_comp_equiv eA
          (U := inst.scheme.A f' n ∘ LiftWrap.down)
          (P := inst.P.map (LiftWrap.equiv.{u} inst.Ω))
          Measurable.of_discrete.aemeasurable
        rw [hs1, map_liftWrap_shannonEntropyRVReal, hlog_F']
        field_simp
      rw [hsum, Nat.cast_mul, mul_comm (m : ℝ) _, mul_div_mul_right _ _ hm_ne]
    rw [hcomm]
    exact hrate' j f' hf'

end

end FieldExtensionLift

end Papers.arxiv_2212_05914

end
