module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamaludin Dingle, "Optima and Simplicity in
   Nature", arXiv:2210.02564, https://arxiv.org/abs/2210.02564. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.KolmogorovComplexity.PrefixCode
public import PaperLib.Computability.KolmogorovComplexity.PrefixMachine
public import PaperLib.Computability.KolmogorovComplexity.Invariance
public import Mathlib.Computability.PartrecCode

/-!
# Computable Function Complexity and 3-Way Prefix-Free Machines

Formalizes the algorithmic complexity $K(f)$ of computable objective functions and the 3-way
step-bounded prefix-free machine combiner used to prove the main rank-optimization complexity
bound in Section 3 of Kamaludin Dingle's preprint *"Optima and Simplicity
in Nature"* (`arXiv:2210.02564`).

## Main declarations

- `ComputesFun`: predicate stating that a Kleene partial-recursive code `c` computes `f`.
- `funComplexity`: prefix-free Kolmogorov complexity $K(f)$ via minimal Kleene codes.
- `funComplexity_comp_le`: additive upper bound for postcomposition by a fixed computable map.
- `tripleStepCombine`, `tripleStepStage`, `tripleStepPrefixMachine`,
  `isPrefixFreeMachine_tripleStepPrefixMachine`: 3-way step-bounded prefix-free machine
  composition combining independent prefix-free descriptions of the configuration set, objective
  function, and rank index.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_02564

open Computability Encodable Denumerable

section FunctionComplexity

/-- Predicate stating that Kleene code `c : Nat.Partrec.Code` computes `f : α → β`. -/
def ComputesFun {α β : Type*} [Primcodable α] [Primcodable β]
    (c : Nat.Partrec.Code) (f : α → β) : Prop :=
  ∀ x : α, c.eval (Encodable.encode x) = Part.some (Encodable.encode (f x))

/-- Definitional characterization of `ComputesFun`. -/
lemma computesFun_def {α β : Type*} [Primcodable α] [Primcodable β]
    (c : Nat.Partrec.Code) (f : α → β) :
    ComputesFun c f =
      (∀ x : α, c.eval (Encodable.encode x) = Part.some (Encodable.encode (f x))) := by rfl

/-- Characterization of `ComputesFun c f`. -/
@[simp, grind =] lemma computesFun_iff {α β : Type*} [Primcodable α] [Primcodable β]
    {c : Nat.Partrec.Code} {f : α → β} :
    ComputesFun c f ↔
      ∀ x : α, c.eval (Encodable.encode x) = Part.some (Encodable.encode (f x)) := Iff.rfl

/-- Every computable function `f : α → β` is computed by some Kleene code `c`. -/
theorem exists_computesFun {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β} (hf : Computable f) : ∃ c : Nat.Partrec.Code, ComputesFun c f := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hf
  exact ⟨c, fun x ↦ by simpa using congr_fun hc (Encodable.encode x)⟩

/-- Non-vacuity witness for `ComputesFun`: `Nat.Partrec.Code.id` computes `id : ℕ → ℕ`. -/
lemma computesFun_id_nat : ComputesFun Nat.Partrec.Code.id (id : ℕ → ℕ) := fun _ ↦ by simp

/-- Non-tautology witness for `ComputesFun`: not every Kleene code computes `Nat.succ`. -/
lemma exists_not_computesFun : ∃ c : Nat.Partrec.Code, ¬ ComputesFun c Nat.succ :=
  ⟨Nat.Partrec.Code.zero, fun h ↦ by have : (0 : ℕ) = 1 := Part.some_inj.mp (h 0); omega⟩

/-- Prefix-free Kolmogorov complexity $K(f)$ of `f : α → β` via Kleene codes (guarded by
`Computable f` in complexity bounds; totalized to `0` by `sInf ∅` when uncomputable). -/
noncomputable def funComplexity {α β : Type*} [Primcodable α] [Primcodable β] (f : α → β) : ℕ :=
  sInf { k : ℕ | ∃ c : Nat.Partrec.Code,
    ComputesFun c f ∧ prefixComplexityNat (Encodable.encode c) ≤ k }

/-- Definitional characterization of `funComplexity`. -/
lemma funComplexity_def {α β : Type*} [Primcodable α] [Primcodable β] (f : α → β) :
    funComplexity f =
      sInf { k : ℕ | ∃ c : Nat.Partrec.Code,
        ComputesFun c f ∧ prefixComplexityNat (Encodable.encode c) ≤ k } := by rfl

/-- If `c` computes `f`, then `funComplexity f ≤ prefixComplexityNat (Encodable.encode c)`. -/
lemma funComplexity_le_of_computesFun {α β : Type*} [Primcodable α] [Primcodable β]
    {c : Nat.Partrec.Code} {f : α → β} (hc : ComputesFun c f) :
    funComplexity f ≤ prefixComplexityNat (Encodable.encode c) :=
  Nat.sInf_le ⟨c, hc, le_rfl⟩

/-- Attainment of `funComplexity` for any computable `f : α → β`. -/
theorem exists_code_funComplexity {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β} (hf : Computable f) :
    ∃ c : Nat.Partrec.Code,
      ComputesFun c f ∧ prefixComplexityNat (Encodable.encode c) = funComplexity f := by
  obtain ⟨c₀, hc₀⟩ := exists_computesFun hf
  have hne : { k : ℕ | ∃ c : Nat.Partrec.Code,
      ComputesFun c f ∧ prefixComplexityNat (Encodable.encode c) ≤ k }.Nonempty :=
    ⟨prefixComplexityNat (Encodable.encode c₀), c₀, hc₀, le_rfl⟩
  obtain ⟨c, hc, hle⟩ := Nat.sInf_mem hne
  exact ⟨c, hc, le_antisymm hle (funComplexity_le_of_computesFun hc)⟩

/-- Any fixed computable function `f : α → β` has $O(1)$ complexity `funComplexity f`. -/
theorem funComplexity_le_const {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β} (hf : Computable f) :
    ∃ c : ℕ, funComplexity f ≤ c := by
  obtain ⟨code, hcode⟩ := exists_computesFun hf
  exact ⟨prefixComplexityNat (Encodable.encode code), funComplexity_le_of_computesFun hcode⟩

/-- Postcomposing a computable function `f : α → β` by a fixed computable map `g : β → γ`
increases `funComplexity` by at most an additive constant depending only on `g`. -/
theorem funComplexity_comp_le {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {g : β → γ} (hg : Computable g) :
    ∃ c : ℕ, ∀ f : α → β, Computable f →
      funComplexity (fun x ↦ g (f x)) ≤ funComplexity f + c := by
  obtain ⟨cg, hcg⟩ := exists_computesFun hg
  let stepLen : List Bool → List Bool := fun w ↦
    natAsString (Encodable.encode (Nat.Partrec.Code.comp cg
      (Denumerable.ofNat Nat.Partrec.Code w.length)))
  have hstepLen : Computable stepLen :=
    (primrec_natAsString.comp (Primrec.encode.comp
      (Nat.Partrec.Code.primrec₂_comp.comp (Primrec.const cg)
        ((Primrec.ofNat Nat.Partrec.Code).comp Primrec.list_length)))).to_comp
  obtain ⟨c, hc⟩ := prefixComplexity_map_le hstepLen
  refine ⟨c, fun f hf ↦ ?_⟩
  obtain ⟨cf, hcf, hKf⟩ := exists_code_funComplexity hf
  have hcomp : ComputesFun (Nat.Partrec.Code.comp cg cf) (fun x ↦ g (f x)) := fun x ↦ by
    change Part.bind (cf.eval (Encodable.encode x)) (fun y ↦ cg.eval y) =
      Part.some (Encodable.encode (g (f x)))
    rw [hcf x, Part.bind_some, hcg (f x)]
  have hle1 := funComplexity_le_of_computesFun hcomp
  have hle2 := hc (natAsString (Encodable.encode cf))
  have hstep_eq : stepLen (natAsString (Encodable.encode cf)) =
      natAsString (Encodable.encode (Nat.Partrec.Code.comp cg cf)) := by
    simp [stepLen]
  rw [hstep_eq, ← prefixComplexityNat_def, ← prefixComplexityNat_def, hKf] at hle2
  omega

end FunctionComplexity

section TriplePrefixMachine

/-- Pure combiner for 3-way step-bounded prefix-free machine evaluation. -/
def tripleStepCombine
    (step : (List Bool × List Bool × List Bool) → ℕ → Option (List Bool))
    (q₁ q₂ q₃ w : List Bool) (o₁ o₂ o₃ : Option (List Bool)) (k : ℕ) : Option (List Bool) :=
  if q₁ ++ q₂ ++ q₃ = w ∧ o₁.isSome ∧ o₂.isSome ∧ o₃.isSome then
    step (o₁.getD [], o₂.getD [], o₃.getD []) k
  else none

/-- Definitional characterization of `tripleStepCombine`. -/
lemma tripleStepCombine_def
    (step : (List Bool × List Bool × List Bool) → ℕ → Option (List Bool))
    (q₁ q₂ q₃ w : List Bool) (o₁ o₂ o₃ : Option (List Bool)) (k : ℕ) :
    tripleStepCombine step q₁ q₂ q₃ w o₁ o₂ o₃ k =
      if q₁ ++ q₂ ++ q₃ = w ∧ o₁.isSome ∧ o₂.isSome ∧ o₃.isSome then
        step (o₁.getD [], o₂.getD [], o₃.getD []) k
      else none := by rfl

/-- Evaluating `tripleStepCombine` on `q₁ ++ (q₂ ++ q₃)` with `some` outputs returns `step`. -/
@[simp, grind =] lemma tripleStepCombine_eq
    {step : (List Bool × List Bool × List Bool) → ℕ → Option (List Bool)}
    {q₁ q₂ q₃ z₁ z₂ z₃ : List Bool} {k : ℕ} :
    tripleStepCombine step q₁ q₂ q₃ (q₁ ++ (q₂ ++ q₃)) (some z₁) (some z₂) (some z₃) k =
      step (z₁, z₂, z₃) k := by simp [tripleStepCombine_def, List.append_assoc]

private lemma computable_tripleStepCombine
    {step : (List Bool × List Bool × List Bool) → ℕ → Option (List Bool)}
    (hstep : Computable (fun a : (List Bool × List Bool × List Bool) × ℕ ↦ step a.1 a.2)) :
    Computable (fun a : ((List Bool × List Bool × List Bool) × List Bool) ×
        ((Option (List Bool) × Option (List Bool) × Option (List Bool)) × ℕ) ↦
      tripleStepCombine step a.1.1.1 a.1.1.2.1 a.1.1.2.2 a.1.2
        a.2.1.1 a.2.1.2.1 a.2.1.2.2 a.2.2) := by
  let A := ((List Bool × List Bool × List Bool) × List Bool) ×
    ((Option (List Bool) × Option (List Bool) × Option (List Bool)) × ℕ)
  have hf1 : Computable (fun a : A ↦ a.1.1) := Computable.fst.comp Computable.fst
  have hs1 : Computable (fun a : A ↦ a.2.1) := Computable.fst.comp Computable.snd
  have ho₁ : Computable (fun a : A ↦ a.2.1.1) := Computable.fst.comp hs1
  have ho₂ : Computable (fun a : A ↦ a.2.1.2.1) := Computable.fst.comp (Computable.snd.comp hs1)
  have ho₃ : Computable (fun a : A ↦ a.2.1.2.2) := Computable.snd.comp (Computable.snd.comp hs1)
  have heq : Computable (fun a : A ↦ decide (a.1.1.1 ++ a.1.1.2.1 ++ a.1.1.2.2 = a.1.2)) :=
    Primrec.beq.to_comp.comp (Computable.list_append.comp
      (Computable.list_append.comp (Computable.fst.comp hf1)
        (Computable.fst.comp (Computable.snd.comp hf1)))
      (Computable.snd.comp (Computable.snd.comp hf1))) (Computable.snd.comp Computable.fst)
  have hcond : Computable (fun a : A ↦ decide (a.1.1.1 ++ a.1.1.2.1 ++ a.1.1.2.2 = a.1.2) &&
      a.2.1.1.isSome && a.2.1.2.1.isSome && a.2.1.2.2.isSome) :=
    Primrec.and.to_comp.comp (Primrec.and.to_comp.comp
      (Primrec.and.to_comp.comp heq (Primrec.option_isSome.to_comp.comp ho₁))
      (Primrec.option_isSome.to_comp.comp ho₂)) (Primrec.option_isSome.to_comp.comp ho₃)
  have hout := hstep.comp (((Computable.option_getD ho₁ (Computable.const [])).pair
    ((Computable.option_getD ho₂ (Computable.const [])).pair
      (Computable.option_getD ho₃ (Computable.const [])))).pair
    (Computable.snd.comp Computable.snd))
  refine (Computable.cond hcond hout (Computable.const none)).of_eq fun a ↦ ?_
  simp only [tripleStepCombine_def, List.append_assoc]
  cases h : decide (a.1.1.1 ++ (a.1.1.2.1 ++ a.1.1.2.2) = a.1.2) <;>
    cases a.2.1.1 <;> cases a.2.1.2.1 <;> cases a.2.1.2.2 <;> simp_all

/-- Stage function for 3-way step-bounded prefix-free machine evaluation. -/
def tripleStepStage (c₁ c₂ c₃ : Nat.Partrec.Code)
    (step : (List Bool × List Bool × List Bool) → ℕ → Option (List Bool))
    (w y : List Bool) (s : ℕ) : Option (List Bool) :=
  let s₁ := s.unpair.1
  let s₂ := s.unpair.2.unpair.1
  let s₃ := s.unpair.2.unpair.2.unpair.1
  tripleStepCombine step (stageProg s₁) (stageProg s₂) (stageProg s₃) w
    (evalPrefixStage c₁ (stageProg s₁) y s₁) (evalPrefixStage c₂ (stageProg s₂) [] s₂)
    (evalPrefixStage c₃ (stageProg s₃) y s₃) s.unpair.2.unpair.2.unpair.2

/-- Definitional characterization of `tripleStepStage`. -/
lemma tripleStepStage_def (c₁ c₂ c₃ : Nat.Partrec.Code)
    (step : (List Bool × List Bool × List Bool) → ℕ → Option (List Bool))
    (w y : List Bool) (s : ℕ) :
    tripleStepStage c₁ c₂ c₃ step w y s =
      let s₁ := s.unpair.1
      let s₂ := s.unpair.2.unpair.1
      let s₃ := s.unpair.2.unpair.2.unpair.1
      tripleStepCombine step (stageProg s₁) (stageProg s₂) (stageProg s₃) w
        (evalPrefixStage c₁ (stageProg s₁) y s₁) (evalPrefixStage c₂ (stageProg s₂) [] s₂)
        (evalPrefixStage c₃ (stageProg s₃) y s₃) s.unpair.2.unpair.2.unpair.2 := by rfl

private lemma computable_tripleStepStage (c₁ c₂ c₃ : Nat.Partrec.Code)
    {step : (List Bool × List Bool × List Bool) → ℕ → Option (List Bool)}
    (hstep : Computable (fun a : (List Bool × List Bool × List Bool) × ℕ ↦ step a.1 a.2)) :
    Computable (fun wys : (List Bool × List Bool) × ℕ ↦
      tripleStepStage c₁ c₂ c₃ step wys.1.1 wys.1.2 wys.2) := by
  let W := (List Bool × List Bool) × ℕ
  have hs₁ : Computable (fun wys : W ↦ wys.2.unpair.1) :=
    Computable.fst.comp (Computable.unpair.comp Computable.snd)
  have hs₂ : Computable (fun wys : W ↦ wys.2.unpair.2.unpair.1) :=
    Computable.fst.comp (Computable.unpair.comp
      (Computable.snd.comp (Computable.unpair.comp Computable.snd)))
  have hs₃ : Computable (fun wys : W ↦ wys.2.unpair.2.unpair.2.unpair.1) :=
    Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp
      (Computable.unpair.comp (Computable.snd.comp (Computable.unpair.comp Computable.snd)))))
  have hk : Computable (fun wys : W ↦ wys.2.unpair.2.unpair.2.unpair.2) :=
    Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp
      (Computable.unpair.comp (Computable.snd.comp (Computable.unpair.comp Computable.snd)))))
  have hp := primrec_stageProg.to_comp
  have hy : Computable (fun wys : W ↦ wys.1.2) := Computable.snd.comp Computable.fst
  exact (computable_tripleStepCombine hstep).comp <|
    (((hp.comp hs₁).pair ((hp.comp hs₂).pair (hp.comp hs₃))).pair
      (Computable.fst.comp Computable.fst)).pair
      ((((primrec_evalPrefixStage_stageProg c₁).to_comp.comp (hy.pair hs₁)).pair
        (((primrec_evalPrefixStage_stageProg c₂).to_comp.comp
          ((Computable.const []).pair hs₂)).pair
          ((primrec_evalPrefixStage_stageProg c₃).to_comp.comp (hy.pair hs₃)))).pair hk)

/-- 3-way step-bounded prefix-free machine combining prefix-free codes `(c₁, c₂, c₃)` via `step`. -/
def tripleStepPrefixMachine (c₁ c₂ c₃ : Nat.Partrec.Code)
    (step : (List Bool × List Bool × List Bool) → ℕ → Option (List Bool))
    (w y : List Bool) : Part (List Bool) :=
  Nat.rfindOpt (tripleStepStage c₁ c₂ c₃ step w y)

/-- Definitional characterization of `tripleStepPrefixMachine`. -/
lemma tripleStepPrefixMachine_def (c₁ c₂ c₃ : Nat.Partrec.Code)
    (step : (List Bool × List Bool × List Bool) → ℕ → Option (List Bool)) (w y : List Bool) :
    tripleStepPrefixMachine c₁ c₂ c₃ step w y =
      Nat.rfindOpt (tripleStepStage c₁ c₂ c₃ step w y) := by rfl

/-- Decomposition of a halting stage in `tripleStepStage`. -/
lemma mem_tripleStepStage_decomp {c₁ c₂ c₃ : Nat.Partrec.Code}
    {step : (List Bool × List Bool × List Bool) → ℕ → Option (List Bool)}
    {w y x : List Bool} {s : ℕ} (h : x ∈ tripleStepStage c₁ c₂ c₃ step w y s) :
    ∃ q₁ q₂ q₃ z₁ z₂ z₃ : List Bool, ∃ k : ℕ,
      w = q₁ ++ q₂ ++ q₃ ∧ z₁ ∈ evalPrefixCode c₁ q₁ y ∧
      z₂ ∈ evalPrefixCode c₂ q₂ [] ∧ z₃ ∈ evalPrefixCode c₃ q₃ y ∧
      step (z₁, z₂, z₃) k = some x := by
  simp only [tripleStepStage_def, tripleStepCombine_def, Option.mem_def] at h
  split_ifs at h with hcond; rcases hcond with ⟨hw, hs₁, hs₂, hs₃⟩
  rcases Option.isSome_iff_exists.mp hs₁ with ⟨z₁, hz₁⟩
  rcases Option.isSome_iff_exists.mp hs₂ with ⟨z₂, hz₂⟩
  rcases Option.isSome_iff_exists.mp hs₃ with ⟨z₃, hz₃⟩
  simp only [hz₁, hz₂, hz₃, Option.getD_some] at h
  exact ⟨stageProg s.unpair.1, stageProg s.unpair.2.unpair.1,
    stageProg s.unpair.2.unpair.2.unpair.1, z₁, z₂, z₃, s.unpair.2.unpair.2.unpair.2,
    hw.symm, mem_evalPrefixCode_iff.mpr ⟨s.unpair.1, hz₁⟩,
    mem_evalPrefixCode_iff.mpr ⟨s.unpair.2.unpair.1, hz₂⟩,
    mem_evalPrefixCode_iff.mpr ⟨s.unpair.2.unpair.2.unpair.1, hz₃⟩, h⟩

private lemma triple_dom_eq {c₁ c₂ c₃ : Nat.Partrec.Code} {y q₁ q₂ q₃ q₁' q₂' q₃' : List Bool}
    (hq₁ : (evalPrefixCode c₁ q₁ y).Dom) (hq₂ : (evalPrefixCode c₂ q₂ []).Dom)
    (hq₃ : (evalPrefixCode c₃ q₃ y).Dom) (hq₁' : (evalPrefixCode c₁ q₁' y).Dom)
    (hq₂' : (evalPrefixCode c₂ q₂' []).Dom) (hq₃' : (evalPrefixCode c₃ q₃' y).Dom)
    (hpref : q₁ ++ q₂ ++ q₃ <+: q₁' ++ q₂' ++ q₃') : q₁ = q₁' ∧ q₂ = q₂' ∧ q₃ = q₃' := by
  have hpref1 : q₁ ++ (q₂ ++ q₃) <+: q₁' ++ (q₂' ++ q₃') := by simpa [List.append_assoc] using hpref
  obtain rfl := eq_left_of_append_prefix_dom_evalPrefixCode hq₁ hq₁' hpref1
  have hpref2 := (List.prefix_append_right_inj q₁).mp hpref1
  obtain rfl := eq_left_of_append_prefix_dom_evalPrefixCode hq₂ hq₂' hpref2
  exact ⟨rfl, rfl, isPrefixFree_dom_evalPrefixCode c₃ y q₃ hq₃ q₃' hq₃'
    ((List.prefix_append_right_inj q₂).mp hpref2)⟩

/-- Correctness of `tripleStepPrefixMachine` on concatenated programs `q₁ ++ q₂ ++ q₃`. -/
theorem mem_tripleStepPrefixMachine_of_mem {c₁ c₂ c₃ : Nat.Partrec.Code}
    {step : (List Bool × List Bool × List Bool) → ℕ → Option (List Bool)}
    (hmono : ∀ z k₁ k₂ x, k₁ ≤ k₂ → step z k₁ = some x → step z k₂ = some x)
    {q₁ q₂ q₃ z₁ z₂ z₃ y x : List Bool} {k : ℕ}
    (hz₁ : z₁ ∈ evalPrefixCode c₁ q₁ y) (hz₂ : z₂ ∈ evalPrefixCode c₂ q₂ [])
    (hz₃ : z₃ ∈ evalPrefixCode c₃ q₃ y) (hx : step (z₁, z₂, z₃) k = some x) :
    x ∈ tripleStepPrefixMachine c₁ c₂ c₃ step (q₁ ++ q₂ ++ q₃) y := by
  rcases mem_evalPrefixCode_iff.mp hz₁ with ⟨s₁, hs₁⟩
  rcases mem_evalPrefixCode_iff.mp hz₂ with ⟨s₂, hs₂⟩
  rcases mem_evalPrefixCode_iff.mp hz₃ with ⟨s₃, hs₃⟩
  let s := Nat.pair s₁ (Nat.pair s₂ (Nat.pair s₃ k))
  have hs : x ∈ tripleStepStage c₁ c₂ c₃ step (q₁ ++ q₂ ++ q₃) y s := by
    simp only [tripleStepStage_def, s, Nat.unpair_pair,
      stageProg_eq_of_mem_evalPrefixStage hs₁, stageProg_eq_of_mem_evalPrefixStage hs₂,
      stageProg_eq_of_mem_evalPrefixStage hs₃]
    rw [Option.mem_def] at hs₁ hs₂ hs₃
    simp only [hs₁, hs₂, hs₃, List.append_assoc, tripleStepCombine_eq]; exact hx
  have hdom : (tripleStepPrefixMachine c₁ c₂ c₃ step (q₁ ++ q₂ ++ q₃) y).Dom :=
    Nat.rfindOpt_dom.mpr ⟨s, x, hs⟩
  obtain ⟨s', hs'⟩ := Nat.rfindOpt_spec (Part.get_mem hdom)
  obtain ⟨q₁', q₂', q₃', z₁', z₂', z₃', k', hw', hz₁', hz₂', hz₃', hx'⟩ :=
    mem_tripleStepStage_decomp hs'
  obtain ⟨rfl, rfl, rfl⟩ :=
    triple_dom_eq hz₁.fst hz₂.fst hz₃.fst hz₁'.fst hz₂'.fst hz₃'.fst (by rw [← hw'])
  obtain rfl := Part.mem_unique hz₁ hz₁'; obtain rfl := Part.mem_unique hz₂ hz₂'
  obtain rfl := Part.mem_unique hz₃ hz₃'
  have hm₁ := hmono (z₁, z₂, z₃) k (max k k') x (le_max_left k k') hx
  have hm₂ := hmono (z₁, z₂, z₃) k' (max k k') _ (le_max_right k k') hx'
  have heq : x = (tripleStepPrefixMachine c₁ c₂ c₃ step (q₁ ++ q₂ ++ q₃) y).get hdom := by
    simpa [hm₁] using hm₂
  rw [heq]; exact Part.get_mem hdom

/-- For any computable step function `step`, `tripleStepPrefixMachine` is prefix-free. -/
theorem isPrefixFreeMachine_tripleStepPrefixMachine (c₁ c₂ c₃ : Nat.Partrec.Code)
    {step : (List Bool × List Bool × List Bool) → ℕ → Option (List Bool)}
    (hstep : Computable (fun a : (List Bool × List Bool × List Bool) × ℕ ↦ step a.1 a.2)) :
    IsPrefixFreeMachine (tripleStepPrefixMachine c₁ c₂ c₃ step) := by
  refine isPrefixFreeMachine_iff.mpr
    ⟨isPlainMachine_iff.mpr (Partrec.rfindOpt (computable_tripleStepStage c₁ c₂ c₃ hstep).to₂),
      fun y w₁ hw₁ w₂ hw₂ hpref ↦ ?_⟩
  rcases Part.dom_iff_mem.mp hw₁ with ⟨x₁, hx₁⟩; rcases Part.dom_iff_mem.mp hw₂ with ⟨x₂, hx₂⟩
  rcases Nat.rfindOpt_spec hx₁ with ⟨s₁, hs₁⟩; rcases Nat.rfindOpt_spec hx₂ with ⟨s₂, hs₂⟩
  obtain ⟨q₁, q₂, q₃, _, _, _, _, rfl, hz₁, hz₂, hz₃, -⟩ := mem_tripleStepStage_decomp hs₁
  obtain ⟨q₁', q₂', q₃', _, _, _, _, rfl, hz₁', hz₂', hz₃', -⟩ := mem_tripleStepStage_decomp hs₂
  obtain ⟨rfl, rfl, rfl⟩ :=
    triple_dom_eq hz₁.fst hz₂.fst hz₃.fst hz₁'.fst hz₂'.fst hz₃'.fst hpref
  rfl

end TriplePrefixMachine

end Papers.arxiv_2210_02564

end
