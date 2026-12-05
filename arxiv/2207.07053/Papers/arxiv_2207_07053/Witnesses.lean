module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Azevedo de Amorim, "On Pitts'
   Relational Properties of Domains", arXiv:2207.07053, https://arxiv.org/abs/2207.07053.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07053.BanachFixedPoint
public import Papers.arxiv_2207_07053.Karoubi

/-!
# Concrete Domain-Theoretic Models and Joint Non-Vacuity Witnesses

This module constructs concrete, non-degenerate domain-theoretic models witnessing that every
abstract framework hypothesis across Sections 1–4 and the Karoubi envelope is jointly satisfiable
on intended-domain objects:

- `hasEmbChainBilimits_strictPointedCPO`: `StrictPointedCPO.{u}` has bilimits of all chains of
  embeddings, constructed explicitly as the `ω`-CPO `EmbChainLimit X` of compatible threads.
- `LiftedCPO`: lifting `X_⊥` of an `ω`-CPO by a fresh bottom element, together with its `ω`-CPO
  and `OrderBot` structures.
- `liftedHomFunctor` and `liftedHomRelAction`: the mixed-variance lifted strict function-space
  functor `F(X, Y) = (X →_⊥ Y)_⊥` on `StrictPointedCPO` and its canonical logical-relation action
  on `admissibleBinaryRelStructure` (modeling the reflexive domain `D ≅ (D →_⊥ D)_⊥` from the
  introduction, `main.tex:89-134`).
- `reflexiveDomain_minimal_invariant_witness`: proves existence of a non-trivial minimal invariant
  `D ≅ (D →_⊥ D)_⊥` (`Nontrivial D.carrier`) whose unique recursive admissible binary relation
  `R_D` satisfies `R_D ≠ ⊥` and `R_D ≠ ⊤`, jointly witnessing all four proofs of Theorem 1.1
  (Knaster–Tarski, inverse limit, Banach, and Kleene).
- Concrete non-trivial witnesses for Banach's fixed-point theorem on `StepIndexed ℕ` and
  `OFEMetric (StepIndexed ℕ)`, Kleene's fixed-point theorem, and `Karoubi StrictPointedCPO.{0}`.
-/

public section

universe u

open CategoryTheory CategoryTheory.Idempotents OmegaCompletePartialOrder

namespace Papers.arxiv_2207_07053

/-! ### Bilimits of Embedding Chains in `StrictPointedCPO` -/

section StrictPointedCPOBilimits

/-- The inverse limit of a chain of embeddings `X : ℕ ⥤ CEmb StrictPointedCPO.{u}`, consisting of
compatible threads `(x_n)_{n ∈ ℕ}` with `X^p_{m ≤ n}(x_n) = x_m`. -/
@[ext]
structure EmbChainLimit (X : ℕ ⥤ CEmb StrictPointedCPO.{u}) where
  /-- Coordinate at level `n`. -/
  val : ∀ n : ℕ, (X.obj n).obj
  /-- Thread compatibility under projections. -/
  compat : ∀ {m n : ℕ} (h : m ≤ n), (X.map (homOfLE h)).p (val n) = val m

namespace EmbChainLimit

variable {X : ℕ ⥤ CEmb StrictPointedCPO.{u}}

instance instPartialOrder : PartialOrder (EmbChainLimit X) :=
  PartialOrder.lift EmbChainLimit.val (fun _ _ h ↦ EmbChainLimit.ext h)

/-- Coordinate projection `EmbChainLimit X →o (X.obj n).obj`. -/
@[expose]
def coordOrderHom (X : ℕ ⥤ CEmb StrictPointedCPO.{u}) (n : ℕ) :
    EmbChainLimit X →o (X.obj n).obj where
  toFun x := x.val n
  monotone' _ _ h := h n

/-- Auxiliary order homomorphism forgetting thread compatibility. -/
@[expose]
def valOrderHom (X : ℕ ⥤ CEmb StrictPointedCPO.{u}) :
    EmbChainLimit X →o (∀ n : ℕ, (X.obj n).obj) where
  toFun := EmbChainLimit.val
  monotone' _ _ h := h

instance instOmegaCompletePartialOrder : OmegaCompletePartialOrder (EmbChainLimit X) :=
  OmegaCompletePartialOrder.lift (valOrderHom X)
    (fun c ↦
      { val := fun n ↦ ωSup (c.map (coordOrderHom X n))
        compat := fun {m n} h ↦ by
          let p : StrictContinuousHom (X.obj n).obj (X.obj m).obj := (X.map (homOfLE h)).p
          change p (ωSup (c.map (coordOrderHom X n))) = ωSup (c.map (coordOrderHom X m))
          rw [p.map_ωSup]
          congr 1
          ext k
          exact (c k).compat h })
    (fun _ _ h ↦ h)
    (fun _ ↦ by
      funext n
      rfl)

instance instOrderBot : OrderBot (EmbChainLimit X) where
  bot :=
    { val := fun _ ↦ ⊥
      compat := fun h ↦ (X.map (homOfLE h)).p.map_bot }
  bot_le _ _ := bot_le

/-- Coordinate evaluation of `ωSup` in `EmbChainLimit X`. -/
@[simp]
theorem ωSup_val (c : Chain (EmbChainLimit X)) (n : ℕ) :
    (ωSup c).val n = ωSup (c.map (coordOrderHom X n)) :=
  rfl

/-- Coordinate evaluation of `⊥` in `EmbChainLimit X`. -/
@[simp]
theorem bot_val (n : ℕ) : (⊥ : EmbChainLimit X).val n = ⊥ :=
  rfl

end EmbChainLimit

private def strictBridge (X : ℕ ⥤ CEmb StrictPointedCPO.{u}) (i k : ℕ) :
    (X.obj i).obj ⟶ (X.obj k).obj :=
  if h : i ≤ k then (X.map (homOfLE h)).e else (X.map (homOfLE (Nat.le_of_not_ge h))).p

private theorem strictBridge_of_le (X : ℕ ⥤ CEmb StrictPointedCPO.{u}) {i k : ℕ} (h : i ≤ k) :
    strictBridge X i k = (X.map (homOfLE h)).e :=
  dite_eq_left h

private theorem strictBridge_of_ge (X : ℕ ⥤ CEmb StrictPointedCPO.{u}) {i k : ℕ} (h : k ≤ i) :
    strictBridge X i k = (X.map (homOfLE h)).p := by
  by_cases hik : i ≤ k
  · have heq : i = k := le_antisymm hik h
    subst heq
    rw [strictBridge_of_le X le_rfl]
    change (X.map (𝟙 i)).e = (X.map (𝟙 i)).p
    rw [X.map_id]
    rfl
  · exact dite_eq_right hik

private theorem strictBridge_self (X : ℕ ⥤ CEmb StrictPointedCPO.{u}) (k : ℕ) :
    strictBridge X k k = 𝟙 (X.obj k).obj := by
  rw [strictBridge_of_le X le_rfl]
  change (X.map (𝟙 k)).e = 𝟙 _
  rw [X.map_id]
  rfl

private theorem strictBridge_comp_proj (X : ℕ ⥤ CEmb StrictPointedCPO.{u}) (k : ℕ) {i j : ℕ}
    (hij : i ≤ j) :
    strictBridge X k j ≫ (X.map (homOfLE hij)).p = strictBridge X k i := by
  by_cases hkj : k ≤ j
  · rw [strictBridge_of_le X hkj]
    by_cases hki : k ≤ i
    · rw [strictBridge_of_le X hki]
      have hcomp : X.map (homOfLE hkj) = X.map (homOfLE hki) ≫ X.map (homOfLE hij) := by
        rw [← X.map_comp, homOfLE_comp]
      rw [hcomp]
      change ((X.map (homOfLE hki)).e ≫ (X.map (homOfLE hij)).e) ≫ (X.map (homOfLE hij)).p = _
      rw [Category.assoc, (X.map (homOfLE hij)).e_comp_p, Category.comp_id]
    · have hik : i ≤ k := Nat.le_of_not_ge hki
      rw [strictBridge_of_ge X hik]
      have hcomp : X.map (homOfLE hij) = X.map (homOfLE hik) ≫ X.map (homOfLE hkj) := by
        rw [← X.map_comp, homOfLE_comp]
      rw [hcomp]
      change (X.map (homOfLE hkj)).e ≫ ((X.map (homOfLE hkj)).p ≫ (X.map (homOfLE hik)).p) = _
      rw [← Category.assoc, (X.map (homOfLE hkj)).e_comp_p, Category.id_comp]
  · have hjk : j ≤ k := Nat.le_of_not_ge hkj
    rw [strictBridge_of_ge X hjk, strictBridge_of_ge X (hij.trans hjk)]
    change ((X.map (homOfLE hij)) ≫ (X.map (homOfLE hjk))).p = _
    rw [← X.map_comp, homOfLE_comp]

private theorem strictEmb_comp_bridge (X : ℕ ⥤ CEmb StrictPointedCPO.{u}) {i j : ℕ}
    (hij : i ≤ j) (k : ℕ) :
    (X.map (homOfLE hij)).e ≫ strictBridge X j k = strictBridge X i k := by
  by_cases hjk : j ≤ k
  · rw [strictBridge_of_le X hjk, strictBridge_of_le X (hij.trans hjk)]
    change ((X.map (homOfLE hij)) ≫ (X.map (homOfLE hjk))).e = _
    rw [← X.map_comp, homOfLE_comp]
  · have hkj : k ≤ j := Nat.le_of_not_ge hjk
    rw [strictBridge_of_ge X hkj]
    by_cases hik : i ≤ k
    · rw [strictBridge_of_le X hik]
      have hcomp : X.map (homOfLE hij) = X.map (homOfLE hik) ≫ X.map (homOfLE hkj) := by
        rw [← X.map_comp, homOfLE_comp]
      rw [hcomp]
      change ((X.map (homOfLE hik)).e ≫ (X.map (homOfLE hkj)).e) ≫ (X.map (homOfLE hkj)).p = _
      rw [Category.assoc, (X.map (homOfLE hkj)).e_comp_p, Category.comp_id]
    · have hki : k ≤ i := Nat.le_of_not_ge hik
      rw [strictBridge_of_ge X hki]
      have hcomp : X.map (homOfLE hkj) = X.map (homOfLE hki) ≫ X.map (homOfLE hij) := by
        rw [← X.map_comp, homOfLE_comp]
      rw [hcomp]
      change (X.map (homOfLE hij)).e ≫ ((X.map (homOfLE hij)).p ≫ (X.map (homOfLE hki)).p) = _
      rw [← Category.assoc, (X.map (homOfLE hij)).e_comp_p, Category.id_comp]

/-- `StrictPointedCPO.{u}` has bilimits of all chains of embeddings (`main.tex:422`). -/
theorem hasEmbChainBilimits_strictPointedCPO :
    HasEmbChainBilimits StrictPointedCPO.{u} := by
  rw [hasEmbChainBilimits_iff]
  intro X
  let L : StrictPointedCPO.{u} := StrictPointedCPO.of (EmbChainLimit X)
  let epK : ∀ k : ℕ, EPPair (X.obj k).obj L := fun k ↦
    { e :=
        { toContinuousHom :=
            { toFun := fun y ↦
                { val := fun i ↦ strictBridge X k i y
                  compat := fun {m n} h ↦ by
                    have hcomp := strictBridge_comp_proj X k h
                    exact congrArg (fun f : (X.obj k).obj ⟶ (X.obj m).obj ↦ f y) hcomp }
              monotone' := fun _ _ h i ↦ (strictBridge X k i).monotone h
              map_ωSup' := fun c ↦ by
                apply EmbChainLimit.ext
                funext i
                exact (strictBridge X k i).map_ωSup c }
          map_bot' := by
            apply EmbChainLimit.ext
            funext i
            exact (strictBridge X k i).map_bot }
      p :=
        { toContinuousHom :=
            { toFun := fun x ↦ x.val k
              monotone' := fun _ _ h ↦ h k
              map_ωSup' := fun _ ↦ rfl }
          map_bot' := rfl }
      e_comp_p := by
        apply DFunLike.ext (F := StrictContinuousHom _ _)
        intro y
        change strictBridge X k k y = y
        rw [strictBridge_self]
        rfl
      p_comp_e := by
        intro x i
        change strictBridge X k i (x.val k) ≤ x.val i
        by_cases hki : k ≤ i
        · rw [strictBridge_of_le X hki, ← x.compat hki]
          exact (X.map (homOfLE hki)).p_comp_e (x.val i)
        · have hik : i ≤ k := Nat.le_of_not_ge hki
          rw [strictBridge_of_ge X hik, x.compat hik] }
  let b : EmbCocone X L :=
    { ep := epK
      comm := fun {m n} h ↦ by
        apply DFunLike.ext (F := StrictContinuousHom _ _)
        intro y
        apply EmbChainLimit.ext
        funext i
        have hcomp := strictEmb_comp_bridge X h i
        exact congrArg (fun f : (X.obj m).obj ⟶ (X.obj i).obj ↦ f y) hcomp }
  refine ⟨L, b, ?_⟩
  rw [isBilimit_iff]
  apply DFunLike.ext (F := StrictContinuousHom _ _)
  intro x
  apply EmbChainLimit.ext
  funext i
  change ωSup _ = x.val i
  apply ωSup_eq_of_eventually_const _ (x.val i) (N := i)
  intro k hik
  change strictBridge X k i (x.val k) = x.val i
  rw [strictBridge_of_ge X hik, x.compat hik]

end StrictPointedCPOBilimits

/-! ### Lifting `LiftedCPO` and the Mixed-Variance Function-Space Functor `D ↦ (D →_⊥ D)_⊥` -/

section LiftedFunctionSpace

/-- Lifting `α_⊥` of an `ω`-CPO `α` by adjoining a fresh bottom element `LiftedCPO.bot`. -/
inductive LiftedCPO (α : Type u) : Type u where
  /-- The adjoined bottom element `⊥`. -/
  | bot : LiftedCPO α
  /-- A lifted element `⌊a⌋` for `a : α`. -/
  | up (val : α) : LiftedCPO α

namespace LiftedCPO

/-- Ordering on `LiftedCPO α`: `bot` is below everything, and `up a ≤ up b ↔ a ≤ b`. -/
@[expose]
def le {α : Type u} [PartialOrder α] : LiftedCPO α → LiftedCPO α → Prop
  | .bot, _ => True
  | .up _, .bot => False
  | .up a, .up b => a ≤ b

instance instPartialOrder {α : Type u} [PartialOrder α] : PartialOrder (LiftedCPO α) where
  le := le
  le_refl x := by
    cases x with
    | bot => trivial
    | up a => exact le_refl a
  le_trans x y z hxy hyz := by
    cases x with
    | bot => trivial
    | up a =>
      cases y with
      | bot => exact False.elim hxy
      | up b =>
        cases z with
        | bot => exact False.elim hyz
        | up c => exact le_trans hxy hyz
  le_antisymm x y hxy hyx := by
    cases x with
    | bot =>
      cases y with
      | bot => rfl
      | up _ => exact False.elim hyx
    | up a =>
      cases y with
      | bot => exact False.elim hxy
      | up b => exact congrArg up (le_antisymm hxy hyx)

instance instOrderBot {α : Type u} [PartialOrder α] : OrderBot (LiftedCPO α) where
  bot := .bot
  bot_le _ := trivial

/-- `LiftedCPO.up a ≤ LiftedCPO.up b` iff `a ≤ b`. -/
@[simp]
theorem up_le_up {α : Type u} [PartialOrder α] {a b : α} :
    (LiftedCPO.up a ≤ LiftedCPO.up b) ↔ a ≤ b :=
  Iff.rfl

/-- Helper extracting the lifted tail chain from a non-bottom chain in `LiftedCPO α`. -/
@[expose]
noncomputable def shiftedUpChain {α : Type u} [OmegaCompletePartialOrder α]
    (c : Chain (LiftedCPO α)) (h : ∃ n a, c n = .up a) : Chain α :=
  let k := Classical.choose h
  let a₀ := Classical.choose (Classical.choose_spec h)
  have hk : c k = .up a₀ := Classical.choose_spec (Classical.choose_spec h)
  have hup : ∀ n : ℕ, ∃ a : α, c (k + n) = .up a := fun n ↦ by
    have hle : c k ≤ c (k + n) := c.monotone (Nat.le_add_right k n)
    rw [hk] at hle
    cases hcn : c (k + n) with
    | bot =>
      rw [hcn] at hle
      exact False.elim hle
    | up a => exact ⟨a, rfl⟩
  { toFun := fun n ↦ Classical.choose (hup n)
    monotone' := fun m n hmn ↦ by
      have hm := Classical.choose_spec (hup m)
      have hn := Classical.choose_spec (hup n)
      have hle : c (k + m) ≤ c (k + n) := c.monotone (Nat.add_le_add_left hmn k)
      rw [hm, hn] at hle
      exact hle }

private theorem shiftedUpChain_eq {α : Type u} [OmegaCompletePartialOrder α]
    (c : Chain (LiftedCPO α)) (h : ∃ n a, c n = .up a) (n : ℕ) :
    c (Classical.choose h + n) = .up (shiftedUpChain c h n) := by
  have hk : c (Classical.choose h) = .up (Classical.choose (Classical.choose_spec h)) :=
    Classical.choose_spec (Classical.choose_spec h)
  have hup : ∃ a : α, c (Classical.choose h + n) = .up a := by
    have hle : c (Classical.choose h) ≤ c (Classical.choose h + n) :=
      c.monotone (Nat.le_add_right _ n)
    rw [hk] at hle
    cases hcn : c (Classical.choose h + n) with
    | bot =>
      rw [hcn] at hle
      exact False.elim hle
    | up a => exact ⟨a, rfl⟩
  exact Classical.choose_spec hup

/-- `LiftedCPO α` is an `ω`-complete partial order whenever `α` is. -/
noncomputable instance instOmegaCompletePartialOrder {α : Type u} [OmegaCompletePartialOrder α] :
    OmegaCompletePartialOrder (LiftedCPO α) where
  ωSup c :=
    @dite _ (∃ n a, c n = .up a) (Classical.propDecidable _)
      (fun h ↦ .up (ωSup (shiftedUpChain c h)))
      (fun _ ↦ .bot)
  le_ωSup c n := by
    by_cases h : ∃ m a, c m = .up a
    · rw [dite_eq_left h]
      cases hcn : c n with
      | bot => trivial
      | up a =>
        let k := Classical.choose h
        have hle : c n ≤ c (k + n) := c.monotone (Nat.le_add_left n k)
        rw [hcn, shiftedUpChain_eq c h n] at hle
        exact le_trans hle (le_ωSup (shiftedUpChain c h) n)
    · rw [dite_eq_right h]
      cases hcn : c n with
      | bot => trivial
      | up a => exact False.elim (h ⟨n, a, hcn⟩)
  ωSup_le c y hy := by
    by_cases h : ∃ m a, c m = .up a
    · rw [dite_eq_left h]
      let k := Classical.choose h
      have hck : c k ≤ y := hy k
      rw [Classical.choose_spec (Classical.choose_spec h)] at hck
      cases y with
      | bot => exact False.elim hck
      | up b =>
        refine ωSup_le (shiftedUpChain c h) b fun n ↦ ?_
        have hle := hy (k + n)
        rw [shiftedUpChain_eq c h n] at hle
        exact hle
    · rw [dite_eq_right h]
      trivial

/-- If a chain in `LiftedCPO α` is constantly `.bot`, its `ωSup` is `.bot`. -/
theorem ωSup_eq_bot_of_forall {α : Type u} [OmegaCompletePartialOrder α]
    (c : Chain (LiftedCPO α)) (hc : ∀ n, c n = .bot) : ωSup c = .bot :=
  le_antisymm (ωSup_le c .bot fun n ↦ le_of_eq (hc n)) bot_le

/-- If a chain `c` in `LiftedCPO α` eventually equals `.up (d n)` from index `k`, then
`ωSup c = .up (ωSup d)`. -/
theorem ωSup_eq_up_of_shift {α : Type u} [OmegaCompletePartialOrder α]
    (c : Chain (LiftedCPO α)) (k : ℕ) (d : Chain α) (h : ∀ n, c (k + n) = .up (d n)) :
    ωSup c = .up (ωSup d) := by
  apply le_antisymm
  · refine ωSup_le c (.up (ωSup d)) fun m ↦ ?_
    rcases le_total m k with hmk | hkm
    · have h1 : c m ≤ c k := c.monotone hmk
      have h0 : c k = .up (d 0) := by simpa using h 0
      rw [h0] at h1
      exact le_trans h1 (le_ωSup d 0)
    · have heq : k + (m - k) = m := Nat.add_sub_cancel' hkm
      have hm : c m = .up (d (m - k)) := by simpa [heq] using h (m - k)
      rw [hm]
      exact le_ωSup d (m - k)
  · have hck : c k ≤ ωSup c := le_ωSup c k
    have h0 : c k = .up (d 0) := by simpa using h 0
    rw [h0] at hck
    cases hsup : ωSup c with
    | bot =>
      rw [hsup] at hck
      exact False.elim hck
    | up b =>
      refine ωSup_le d b fun n ↦ ?_
      have hle : c (k + n) ≤ ωSup c := le_ωSup c (k + n)
      rw [h n, hsup] at hle
      exact hle

/-- Lifting a continuous map `f : α →𝒄 β` to a strict continuous map
`LiftedCPO α →_⊥ LiftedCPO β`. -/
@[expose]
noncomputable def mapStrict {α β : Type u} [OmegaCompletePartialOrder α]
    [OmegaCompletePartialOrder β] (f : α →𝒄 β) :
    StrictContinuousHom (LiftedCPO α) (LiftedCPO β) where
  toContinuousHom :=
    { toFun := fun x ↦
        match x with
        | .bot => .bot
        | .up a => .up (f a)
      monotone' := fun x y hxy ↦ by
        cases x with
        | bot => trivial
        | up a =>
          cases y with
          | bot => exact False.elim hxy
          | up b => exact f.monotone hxy
      map_ωSup' := fun c ↦ by
        by_cases h : ∃ k a, c k = .up a
        · obtain ⟨k, a₀, hk⟩ := h
          have hup : ∀ n : ℕ, ∃ a : α, c (k + n) = .up a := fun n ↦ by
            have hle : c k ≤ c (k + n) := c.monotone (Nat.le_add_right k n)
            rw [hk] at hle
            cases hcn : c (k + n) with
            | bot =>
              rw [hcn] at hle
              exact False.elim hle
            | up a => exact ⟨a, rfl⟩
          let d : Chain α :=
            { toFun := fun n ↦ Classical.choose (hup n)
              monotone' := fun m n hmn ↦ by
                have hm := Classical.choose_spec (hup m)
                have hn := Classical.choose_spec (hup n)
                have hle : c (k + m) ≤ c (k + n) := c.monotone (Nat.add_le_add_left hmn k)
                rw [hm, hn] at hle
                exact hle }
          have hd : ∀ n : ℕ, c (k + n) = .up (d n) := fun n ↦ Classical.choose_spec (hup n)
          rw [ωSup_eq_up_of_shift c k d hd]
          change LiftedCPO.up (f (ωSup d)) = ωSup _
          rw [f.continuous d]
          symm
          refine ωSup_eq_up_of_shift _ k (d.map f.toOrderHom) fun n ↦ ?_
          change (match c (k + n) with
            | LiftedCPO.bot => LiftedCPO.bot
            | LiftedCPO.up a => LiftedCPO.up (f a)) = LiftedCPO.up (f (d n))
          rw [hd n]
        · have hbot : ∀ n, c n = .bot := fun n ↦ by
            cases hcn : c n with
            | bot => rfl
            | up a => exact False.elim (h ⟨n, a, hcn⟩)
          rw [ωSup_eq_bot_of_forall c hbot]
          symm
          refine ωSup_eq_bot_of_forall _ fun n ↦ ?_
          change (match c n with
            | LiftedCPO.bot => LiftedCPO.bot
            | LiftedCPO.up a => LiftedCPO.up (f a)) = LiftedCPO.bot
          rw [hbot n] }
  map_bot' := rfl

end LiftedCPO

/-- The classic mixed-variance lifted strict function-space functor
`F(X, Y) = (X →_⊥ Y)_⊥` on `StrictPointedCPO.{u}` (`main.tex:89-93`). -/
@[expose]
noncomputable def liftedHomFunctor :
    StrictPointedCPO.{u}ᵒᵖ × StrictPointedCPO.{u} ⥤ StrictPointedCPO.{u} where
  obj p := StrictPointedCPO.of (LiftedCPO (p.1.unop ⟶ p.2))
  map {p q} fg :=
    LiftedCPO.mapStrict
      { toFun := fun h ↦ fg.1.unop ≫ h ≫ fg.2
        monotone' := fun _ _ hle ↦ comp_le_comp le_rfl (comp_le_comp hle le_rfl)
        map_ωSup' := fun c ↦ by rw [ωSup_comp, comp_ωSup]; rfl }
  map_id p := by
    apply DFunLike.ext (F := StrictContinuousHom _ _)
    intro x
    cases x with
    | bot => rfl
    | up h =>
      change LiftedCPO.up (𝟙 p.1.unop ≫ h ≫ 𝟙 p.2) = LiftedCPO.up h
      rw [Category.id_comp, Category.comp_id]
  map_comp {p q r} fg fg' := by
    apply DFunLike.ext (F := StrictContinuousHom _ _)
    intro x
    cases x with
    | bot => rfl
    | up h =>
      change LiftedCPO.up ((fg'.1.unop ≫ fg.1.unop) ≫ h ≫ (fg.2 ≫ fg'.2)) =
        LiftedCPO.up (fg'.1.unop ≫ (fg.1.unop ≫ h ≫ fg.2) ≫ fg'.2)
      simp only [Category.assoc]

/-- `liftedHomFunctor` is a `CPO`-functor on `StrictPointedCPO.{u}`. -/
noncomputable instance instCpoFunctorLiftedHomFunctor :
    CpoFunctor liftedHomFunctor.{u} where
  map_continuous := fun {p q} ↦ by
    refine ωScottContinuous.of_monotone_map_ωSup ⟨?_, ?_⟩
    · intro fg₁ fg₂ hfg x
      have h1 : fg₁.1.unop ≤ fg₂.1.unop := hfg.1
      have h2 : fg₁.2 ≤ fg₂.2 := hfg.2
      cases x with
      | bot => trivial
      | up h =>
        exact comp_le_comp h1 (comp_le_comp le_rfl h2)
    · intro c
      apply DFunLike.ext (F := StrictContinuousHom _ _)
      intro x
      cases x with
      | bot =>
        symm
        exact LiftedCPO.ωSup_eq_bot_of_forall _ fun _ ↦ rfl
      | up h =>
        let d : Chain (q.1.unop ⟶ q.2) :=
          { toFun := fun n ↦ (c n).1.unop ≫ h ≫ (c n).2
            monotone' := fun m n hmn ↦
              comp_le_comp (c.monotone hmn).1 (comp_le_comp le_rfl (c.monotone hmn).2) }
        have hsup_eq : (ωSup c).1.unop ≫ h ≫ (ωSup c).2 = ωSup d := by
          have h1 : (ωSup c).1.unop = ωSup (c.map ⟨fun z ↦ z.1.unop, fun _ _ h ↦ h.1⟩) := rfl
          have h2 : (ωSup c).2 = ωSup (c.map ⟨fun z ↦ z.2, fun _ _ h ↦ h.2⟩) := rfl
          rw [h1, h2, comp_ωSup, ωSup_comp_ωSup]
          rfl
        change LiftedCPO.up ((ωSup c).1.unop ≫ h ≫ (ωSup c).2) = ωSup _
        rw [hsup_eq]
        symm
        exact LiftedCPO.ωSup_eq_up_of_shift _ 0 d fun n ↦ by
          change LiftedCPO.up ((c (0 + n)).1.unop ≫ h ≫ (c (0 + n)).2) = LiftedCPO.up (d n)
          simp only [Nat.zero_add]
          rfl

/-- Logical-relation action of `liftedHomFunctor` on `admissibleBinaryRelStructure`
(`main.tex:125-134`, `301-308`): two lifted functions are related iff both are `⊥`, or both are
lifted functions `⌊f⌋, ⌊g⌋` sending `R`-related inputs to `S`-related outputs. -/
noncomputable def liftedHomRelAction :
    RelationalAction liftedHomFunctor.{u} admissibleBinaryRelStructure.{u} where
  act {X Y} R S :=
    { carrier :=
        { p : LiftedCPO (X ⟶ Y) × LiftedCPO (X ⟶ Y) |
          (p.1 = .bot ∧ p.2 = .bot) ∨
          ∃ f g : X ⟶ Y, p.1 = .up f ∧ p.2 = .up g ∧
            ∀ x y : X, (x, y) ∈ R.carrier → (f x, g y) ∈ S.carrier }
      bot_mem := Or.inl ⟨rfl, rfl⟩
      ωSup_mem := fun c hc ↦ by
        by_cases h : ∃ k f, (c k).1 = .up f
        · obtain ⟨k, f₀, hk⟩ := h
          have hup : ∀ n : ℕ, ∃ f g : X ⟶ Y, (c (k + n)).1 = .up f ∧ (c (k + n)).2 = .up g ∧
              ∀ x y : X, (x, y) ∈ R.carrier → (f x, g y) ∈ S.carrier := fun n ↦ by
            have hle : (c k).1 ≤ (c (k + n)).1 := (c.monotone (Nat.le_add_right k n)).1
            rw [hk] at hle
            rcases hc (k + n) with ⟨hbot, _⟩ | ⟨f, g, hf, hg, hrel⟩
            · rw [hbot] at hle
              exact False.elim hle
            · exact ⟨f, g, hf, hg, hrel⟩
          let df : Chain (X ⟶ Y) :=
            { toFun := fun n ↦ Classical.choose (hup n)
              monotone' := fun m n hmn ↦ by
                have hm := (Classical.choose_spec (Classical.choose_spec (hup m))).1
                have hn := (Classical.choose_spec (Classical.choose_spec (hup n))).1
                have hle : (c (k + m)).1 ≤ (c (k + n)).1 :=
                  (c.monotone (Nat.add_le_add_left hmn k)).1
                rw [hm, hn] at hle
                exact hle }
          let dg : Chain (X ⟶ Y) :=
            { toFun := fun n ↦ Classical.choose (Classical.choose_spec (hup n))
              monotone' := fun m n hmn ↦ by
                have hm := (Classical.choose_spec (Classical.choose_spec (hup m))).2.1
                have hn := (Classical.choose_spec (Classical.choose_spec (hup n))).2.1
                have hle : (c (k + m)).2 ≤ (c (k + n)).2 :=
                  (c.monotone (Nat.add_le_add_left hmn k)).2
                rw [hm, hn] at hle
                exact hle }
          have hsup1 : ωSup (c.map OrderHom.fst) = LiftedCPO.up (ωSup df) :=
            LiftedCPO.ωSup_eq_up_of_shift (c.map OrderHom.fst) k df fun n ↦
              (Classical.choose_spec (Classical.choose_spec (hup n))).1
          have hsup2 : ωSup (c.map OrderHom.snd) = LiftedCPO.up (ωSup dg) :=
            LiftedCPO.ωSup_eq_up_of_shift (c.map OrderHom.snd) k dg fun n ↦
              (Classical.choose_spec (Classical.choose_spec (hup n))).2.1
          refine Or.inr ⟨ωSup df, ωSup dg, hsup1, hsup2, fun x y hxy ↦ ?_⟩
          let chXY : Chain (Y × Y) :=
            { toFun := fun n ↦ (df n x, dg n y)
              monotone' := fun m n hmn ↦ ⟨df.monotone hmn x, dg.monotone hmn y⟩ }
          exact S.ωSup_mem chXY fun n ↦
            (Classical.choose_spec (Classical.choose_spec (hup n))).2.2 x y hxy
        · have hbot1 : ∀ n, (c n).1 = .bot := fun n ↦ by
            cases hcn : (c n).1 with
            | bot => rfl
            | up f => exact False.elim (h ⟨n, f, hcn⟩)
          have hbot2 : ∀ n, (c n).2 = .bot := fun n ↦ by
            rcases hc n with ⟨_, hb2⟩ | ⟨f, _, hf, _, _⟩
            · exact hb2
            · rw [hbot1 n] at hf
              cases hf
          exact Or.inl
            ⟨LiftedCPO.ωSup_eq_bot_of_forall (c.map OrderHom.fst) hbot1,
              LiftedCPO.ωSup_eq_bot_of_forall (c.map OrderHom.snd) hbot2⟩ }
  map_rel {X X' Y Y' R R' S S' f g} hf hg := by
    rw [isRelHom_admissibleBinaryRel_iff] at hf hg
    refine (isRelHom_admissibleBinaryRel_iff _ _ _).2 fun u v huv ↦ ?_
    rcases huv with ⟨rfl, rfl⟩ | ⟨h₁, h₂, rfl, rfl, hrel⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · refine Or.inr ⟨f ≫ h₁ ≫ g, f ≫ h₂ ≫ g, rfl, rfl, fun x' y' hx'y' ↦ ?_⟩
      exact hg _ _ (hrel _ _ (hf _ _ hx'y'))

/-- Joint-hypothesis non-vacuity witness for Theorem `thm:minimal-invariant-relations` and all
four proofs (Knaster–Tarski, inverse limit, Banach, Kleene) on the non-trivial reflexive domain
`D ≅ (D →_⊥ D)_⊥` in `StrictPointedCPO.{0}` with `admissibleBinaryRelStructure`:
- `D` is genuinely non-trivial (`Nontrivial D.carrier`);
- there is a unique admissible binary relation `R_D` solving `R_D = (i⁻¹)* F(R_D, R_D)`;
- `R_D` is non-degenerate (`R_D ≠ ⊥` and `R_D ≠ ⊤`);
- Knaster–Tarski, inverse limit, Banach, and Kleene proofs all apply and yield `R_D`. -/
theorem reflexiveDomain_minimal_invariant_witness :
    ∃ (D : StrictPointedCPO.{0})
      (i : liftedHomFunctor.{0}.obj (Opposite.op D, D) ≅ D),
      IsMinimalInvariant liftedHomFunctor.{0} D i ∧
      Nontrivial D.carrier ∧
      ∃! R_D : admissibleBinaryRelStructure.{0}.obj (Opposite.op D),
        R_D = pullbackHom admissibleBinaryRelStructure.{0} i.inv
          (liftedHomRelAction.{0}.act R_D R_D) ∧
        R_D ≠ ⊥ ∧ R_D ≠ ⊤ := by
  obtain ⟨D, i, hmin⟩ :=
    inverse_limit_construction liftedHomFunctor.{0} hasEmbChainBilimits_strictPointedCPO.{0}
  have hnt : Nontrivial D.carrier := by
    refine ⟨i.hom .bot, i.hom (.up (𝟙 D)), fun heq ↦ ?_⟩
    have hinj := congrArg (fun x ↦ i.inv x) heq
    have h1 : i.inv (i.hom .bot) = .bot :=
      congrArg (fun f : liftedHomFunctor.{0}.obj (Opposite.op D, D) ⟶ _ ↦ f .bot) i.hom_inv_id
    have h2 : i.inv (i.hom (.up (𝟙 D))) = .up (𝟙 D) :=
      congrArg (fun f : liftedHomFunctor.{0}.obj (Opposite.op D, D) ⟶ _ ↦ f (.up (𝟙 D)))
        i.hom_inv_id
    rw [h1, h2] at hinj
    cases hinj
  obtain ⟨R_D, hRD, huniq⟩ :=
    minimal_invariant_relations_via_banach liftedHomFunctor.{0} admissibleBinaryRelStructure.{0}
      D i liftedHomRelAction.{0} hmin
  -- Cross-check that the other three proofs also apply to `(D, i, hmin)`.
  have hKT := minimal_invariant_relations liftedHomFunctor.{0} admissibleBinaryRelStructure.{0}
    liftedHomRelAction.{0} D i hmin
  have hIL := minimal_invariant_relations_via_inverseLimit admissibleBinaryRelStructure.{0}
    liftedHomFunctor.{0} liftedHomRelAction.{0} hasEmbChainBilimits_strictPointedCPO.{0} D i hmin
  have hKL := minimal_invariant_relations_via_kleene admissibleBinaryRelStructure.{0}
    liftedHomFunctor.{0} liftedHomRelAction.{0} D i hmin
  have hmem_iff : ∀ u v : LiftedCPO (D ⟶ D),
      (i.hom u, i.hom v) ∈ R_D.carrier ↔
        (u, v) ∈ (liftedHomRelAction.{0}.act R_D R_D).carrier := fun u v ↦ by
    conv_lhs => rw [hRD]
    rw [admissibleBinaryRelStructure_pullback_mem]
    have hu : i.inv (i.hom u) = u :=
      congrArg (fun f : liftedHomFunctor.{0}.obj (Opposite.op D, D) ⟶ _ ↦ f u) i.hom_inv_id
    have hv : i.inv (i.hom v) = v :=
      congrArg (fun f : liftedHomFunctor.{0}.obj (Opposite.op D, D) ⟶ _ ↦ f v) i.hom_inv_id
    rw [hu, hv]
    exact Iff.rfl
  have hne_bot : R_D ≠ ⊥ := by
    intro hbot
    have hmem : (i.hom (.up (⊥ : D ⟶ D)), i.hom (.up (⊥ : D ⟶ D))) ∈ R_D.carrier := by
      rw [hmem_iff]
      exact Or.inr ⟨⊥, ⊥, rfl, rfl, fun _ _ _ ↦ R_D.bot_mem⟩
    rw [hbot] at hmem
    change (i.hom (.up (⊥ : D ⟶ D)), i.hom (.up (⊥ : D ⟶ D))) ∈
      (⊥ : AdmissibleBinaryRel D).carrier at hmem
    rw [AdmissibleBinaryRel.carrier_bot] at hmem
    have h1 : i.hom (.up (⊥ : D ⟶ D)) = ⊥ := congrArg Prod.fst (Set.mem_singleton_iff.1 hmem)
    have hbot_eq : i.hom .bot = ⊥ := i.hom.map_bot
    have heq : i.inv (i.hom (.up (⊥ : D ⟶ D))) = i.inv (i.hom .bot) := by
      rw [h1, ← hbot_eq]
    have hu : i.inv (i.hom (.up (⊥ : D ⟶ D))) = .up (⊥ : D ⟶ D) :=
      congrArg (fun f : liftedHomFunctor.{0}.obj (Opposite.op D, D) ⟶ _ ↦ f (.up ⊥)) i.hom_inv_id
    have hb : i.inv (i.hom .bot) = .bot :=
      congrArg (fun f : liftedHomFunctor.{0}.obj (Opposite.op D, D) ⟶ _ ↦ f .bot) i.hom_inv_id
    rw [hu, hb] at heq
    cases heq
  have hne_top : R_D ≠ ⊤ := by
    intro htop
    have hmem : (i.hom .bot, i.hom (.up (𝟙 D))) ∈ R_D.carrier := by
      rw [htop]
      change (i.hom .bot, i.hom (.up (𝟙 D))) ∈ (⊤ : AdmissibleBinaryRel D).carrier
      rw [AdmissibleBinaryRel.carrier_top]
      exact Set.mem_univ _
    rw [hmem_iff] at hmem
    rcases hmem with ⟨_, h2⟩ | ⟨_, _, h1, _, _⟩
    · cases h2
    · cases h1
  refine ⟨D, i, hmin, hnt, R_D, ⟨hRD, hne_bot, hne_top⟩, fun S ⟨hS, _, _⟩ ↦ ?_⟩
  obtain ⟨_, _⟩ := hKT
  obtain ⟨_, _⟩ := hIL
  obtain ⟨_, _⟩ := hKL
  exact huniq S hS

end LiftedFunctionSpace

/-! ### Concrete Non-Trivial Witnesses for Banach, Kleene, and Karoubi Results -/

section AuxiliaryWitnesses

/-- Concrete non-trivial witness for `banach_fixedPoint` on `StepIndexed ℕ`: prepending `42`
is contractive and its unique fixed point is the constant stream `⟨fun _ ↦ 42⟩`. -/
theorem stepIndexed_banach_witness :
    let g : StepIndexed ℕ → StepIndexed ℕ := fun s ↦
      ⟨fun n ↦ match n with | 0 => 42 | k + 1 => s.val k⟩
    IsContractive g ∧
      ∃! x : StepIndexed ℕ, g x = x ∧ x = ⟨fun _ ↦ 42⟩ := by
  let g : StepIndexed ℕ → StepIndexed ℕ := fun s ↦
    ⟨fun n ↦ match n with | 0 => 42 | k + 1 => s.val k⟩
  have hcontr : IsContractive g := isContractive_iff.2 fun {n x y} hxy k hk ↦ by
    cases k with
    | zero => rfl
    | succ k => exact hxy k (Nat.lt_of_succ_lt_succ hk)
  refine ⟨hcontr, ?_⟩
  obtain ⟨_, x, _, hfix, huniq⟩ := banach_fixedPoint hcontr ⟨fun _ ↦ 0⟩
  have h42_fix : g ⟨fun _ ↦ 42⟩ = ⟨fun _ ↦ 42⟩ := by
    apply StepIndexed.ext
    funext n
    cases n <;> rfl
  have hx42 : x = ⟨fun _ ↦ 42⟩ := (huniq ⟨fun _ ↦ 42⟩ h42_fix).symm
  exact ⟨⟨fun _ ↦ 42⟩, ⟨h42_fix, rfl⟩, fun y ⟨hy, _⟩ ↦ (huniq y hy).trans hx42⟩

/-- Concrete non-trivial witness for `OFEMetric` completeness and `ContractingWith (1 / 2)` on
`StepIndexed ℕ`. -/
theorem ofeMetric_contracting_witness :
    let g : StepIndexed ℕ → StepIndexed ℕ := fun s ↦
      ⟨fun n ↦ match n with | 0 => 7 | k + 1 => s.val k⟩
    CompleteSpace (OFEMetric (StepIndexed ℕ)) ∧
      ContractingWith (2⁻¹ : NNReal) (fun x : OFEMetric (StepIndexed ℕ) ↦ ⟨g x.val⟩) := by
  let g : StepIndexed ℕ → StepIndexed ℕ := fun s ↦
    ⟨fun n ↦ match n with | 0 => 7 | k + 1 => s.val k⟩
  have hcontr : IsContractive g := isContractive_iff.2 fun {n x y} hxy k hk ↦ by
    cases k with
    | zero => rfl
    | succ k => exact hxy k (Nat.lt_of_succ_lt_succ hk)
  exact ⟨inferInstance, isContractive_contractingWith_half hcontr⟩

/-- Concrete non-trivial witness for `kleene_fixedPoint` on `LiftedCPO (Set PUnit.{1})`: the
constant `LiftedCPO.up Set.univ` continuous map has least fixed point
`LiftedCPO.up Set.univ ≠ ⊥`. -/
theorem kleene_lifted_witness :
    let f : LiftedCPO (Set PUnit.{1}) →𝒄 LiftedCPO (Set PUnit.{1}) :=
      ContinuousHom.const (LiftedCPO.up (Set.univ : Set PUnit.{1}))
    let x := ωSup (fixedPoints.iterateChain f.toOrderHom ⊥ bot_le)
    f x = x ∧ x = LiftedCPO.up (Set.univ : Set PUnit.{1}) ∧ x ≠ ⊥ := by
  let f : LiftedCPO (Set PUnit.{1}) →𝒄 LiftedCPO (Set PUnit.{1}) :=
    ContinuousHom.const (LiftedCPO.up (Set.univ : Set PUnit.{1}))
  have hkl := kleene_fixedPoint f
  have hx : ωSup (fixedPoints.iterateChain f.toOrderHom ⊥ bot_le) =
      LiftedCPO.up (Set.univ : Set PUnit.{1}) := hkl.1.symm
  refine ⟨hkl.1, hx, ?_⟩
  rw [hx]
  intro h
  cases h

/-- Concrete non-trivial witness for `Karoubi` CPO-category, `karoubiRelationalStructure`,
`karoubiRelEquivalence`, and `canonicalRelEmb_preorder_equiv` on `StrictPointedCPO.{0}`. -/
theorem karoubi_strictPointedCPO_witness :
    ∃ (P : Karoubi StrictPointedCPO.{0}),
      Nontrivial P.X.carrier ∧
      IsAdmissible (karoubiRelationalStructure admissibleBinaryRelStructure.{0}) ∧
      Nonempty (RelCat (karoubiRelationalStructure admissibleBinaryRelStructure.{0}) ≌
        Karoubi (RelCat admissibleBinaryRelStructure.{0})) ∧
      (∀ x y : CanonicalRelEmb (karoubiRelationalStructure admissibleBinaryRelStructure.{0}) P,
        x ≤ y ↔ Nonempty (canonicalRelEmbToOver
          (karoubiRelationalStructure admissibleBinaryRelStructure.{0}) x ⟶
          canonicalRelEmbToOver
            (karoubiRelationalStructure admissibleBinaryRelStructure.{0}) y)) := by
  let X : StrictPointedCPO.{0} := StrictPointedCPO.of (LiftedCPO (Set PUnit.{1}))
  have hnt : Nontrivial X.carrier :=
    ⟨LiftedCPO.bot, LiftedCPO.up (Set.univ : Set PUnit.{1}), fun h ↦ by cases h⟩
  refine ⟨(toKaroubi StrictPointedCPO.{0}).obj X, hnt,
    inferInstance, ⟨karoubiRelEquivalence admissibleBinaryRelStructure.{0}⟩,
    (canonicalRelEmb_preorder_equiv (karoubiRelationalStructure
      admissibleBinaryRelStructure.{0}) (D := (toKaroubi StrictPointedCPO.{0}).obj X)).1⟩

end AuxiliaryWitnesses

end Papers.arxiv_2207_07053
