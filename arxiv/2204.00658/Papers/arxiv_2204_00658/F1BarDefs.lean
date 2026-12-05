module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Caruso, Agnès David, Ariane Mézard,
   "Can we dream of a 1-adic Langlands correspondence?", arXiv:2204.00658,
   https://arxiv.org/abs/2204.00658. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_00658.Defs
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.ZMod

import Mathlib.Tactic.TypeStar

/-!
# Definitions for $\overline{\mathbb{F}}_1$-Vector Spaces and Profinite Restrictions

This module establishes the category $\overline{\mathbb{F}}_1\text{-}\mathbf{Vect}$ and
its scalar extension and restriction functors from Appendix A.2 of Xavier Caruso, Agnès David,
and Ariane Mézard, *Can we dream of a 1-adic Langlands correspondence?* (`arXiv:2204.00658`).

## Main declarations

- `VectF1Bar`: the category $\overline{\mathbb{F}}_1\text{-}\mathbf{Vect}$ of sets and
  pointwise periodic sequences of partially defined functions.
- `scalarExtBar` and `scalarExtPowToBar`: scalar extension functors from
  $\mathbb{F}_1\text{-}\mathbf{Vect}$ and $\mathbb{F}_{1^n}\text{-}\mathbf{Vect}$ to
  $\overline{\mathbb{F}}_1\text{-}\mathbf{Vect}$.
- `evalPeriodicAtZHat`: canonical evaluation of a periodic sequence at a profinite integer
  $a \in \hat{\mathbb{Z}}$ (`Additive TauCeti.zHat`).
- `aResBar`, `aResBarFrob`: additive restriction of scalars
  $V \mapsto \hat{\mathbb{Z}} \times V$ and its Frobenius shift.
- `PeriodicSeq`, `mResBar`, `mResBarFrob`: multiplicative restriction of scalars
  $V \mapsto \{\text{periodic sequences in } V\}$ and its Frobenius shift.

## Source correspondence

- `dream-arxiv.tex` (`arXiv:2204.00658`):
  Appendix A.2 (`app:f1-galois`, lines 1308--1341).

## Formalization notes

None in this definitions module; see `Papers/arxiv_2204_00658/README.md` (`## Formalization Notes`)
for technical clarifications and counterexamples proved in the theorem modules.
-/

public section

namespace Papers.arxiv_2204_00658

open CategoryTheory

universe u

/-! ### The category $\overline{\mathbb{F}}_1\text{-}\mathbf{Vect}$ (Definition A.3) -/

/-- Objects of the category $\overline{\mathbb{F}}_1\text{-}\mathbf{Vect}$: sets (types in
universe `u`). -/
@[ext]
structure VectF1Bar : Type (u + 1) where
  /-- The underlying set of an $\overline{\mathbb{F}}_1$-vector space. -/
  carrier : Type u

namespace VectF1Bar

/-- Wrap a type as an object of `VectF1Bar`. -/
abbrev of (X : Type u) : VectF1Bar.{u} := ⟨X⟩

/-- Morphisms in $\overline{\mathbb{F}}_1\text{-}\mathbf{Vect}$: sequences $(f_i)_{i \ge 0}$ of
partially defined functions $V \rightharpoonup W$ such that $(f_i(x))_{i \ge 0}$ is periodic for
every $x \in V$. -/
@[ext]
structure Hom (V W : VectF1Bar.{u}) : Type u where
  /-- The $i$-th partial function for $i \in \mathbb{N}$. -/
  component : ℕ → (V.carrier →. W.carrier)
  /-- Pointwise periodicity of $i \mapsto f_i(x)$. -/
  periodic' : ∀ x : V.carrier, ∃ T : ℕ, 0 < T ∧ Function.Periodic (fun i ↦ component i x) T

/-- Identity morphism in `VectF1Bar`. -/
@[expose]
def Hom.id (V : VectF1Bar.{u}) : Hom V V :=
  ⟨fun _ ↦ PFun.id V.carrier, fun _ ↦ ⟨1, Nat.one_pos, fun _ ↦ rfl⟩⟩

private theorem periodic_of_dvd {α : Type*} {f : ℕ → α} {T₁ T₂ : ℕ}
    (hf : Function.Periodic f T₁) (hdvd : T₁ ∣ T₂) : Function.Periodic f T₂ := by
  rcases hdvd with ⟨k, rfl⟩
  intro i
  simpa [nsmul_eq_mul, mul_comm] using hf.nsmul k i

/-- Composition of morphisms in `VectF1Bar`. -/
@[expose]
def Hom.comp {U V W : VectF1Bar.{u}} (f : Hom U V) (g : Hom V W) : Hom U W :=
  ⟨fun i ↦ (g.component i).comp (f.component i), by
    classical
    intro x
    obtain ⟨T₁, hT₁, hf⟩ := f.periodic' x
    have hper : ∀ j : Fin T₁, ∃ Tj : ℕ, 0 < Tj ∧
        Function.Periodic (fun i ↦ (f.component j.1 x).bind (g.component i)) Tj := by
      intro j
      by_cases hdom : (f.component j.1 x).Dom
      · obtain ⟨Tj, hTj, hg⟩ := g.periodic' ((f.component j.1 x).get hdom)
        refine ⟨Tj, hTj, fun i ↦ Part.ext_iff.mpr fun w ↦ ?_⟩
        refine (Part.mem_bind_iff (f := f.component j.1 x)
          (g := fun y ↦ g.component (i + Tj) y)).trans
          (Iff.trans ?_ (Part.mem_bind_iff (f := f.component j.1 x)
            (g := fun y ↦ g.component i y)).symm)
        constructor
        · rintro ⟨y, hy, hw⟩
          have hy' : y = (f.component j.1 x).get hdom := (Part.get_eq_of_mem hy hdom).symm
          subst hy'
          exact ⟨_, hy, by simpa [hg i] using hw⟩
        · rintro ⟨y, hy, hw⟩
          have hy' : y = (f.component j.1 x).get hdom := (Part.get_eq_of_mem hy hdom).symm
          subst hy'
          exact ⟨_, hy, by simpa [hg i] using hw⟩
      · refine ⟨1, Nat.one_pos, fun i ↦ Part.ext_iff.mpr fun w ↦ ?_⟩
        refine (Part.mem_bind_iff (f := f.component j.1 x)
          (g := fun y ↦ g.component (i + 1) y)).trans
          (Iff.trans ?_ (Part.mem_bind_iff (f := f.component j.1 x)
            (g := fun y ↦ g.component i y)).symm)
        constructor <;> (rintro ⟨y, hy, _⟩; exact absurd (Part.dom_iff_mem.mpr ⟨y, hy⟩) hdom)
    choose Tj hTjpos hTjper using hper
    let T : ℕ := Nat.lcm T₁ (Finset.univ.lcm Tj)
    have hLcmPos : 0 < Finset.univ.lcm Tj := by
      refine Nat.pos_of_ne_zero ?_
      intro h0
      rw [Finset.lcm_eq_zero_iff] at h0
      rcases h0 with ⟨j, _, hj⟩
      exact (hTjpos j).ne' hj
    have hTpos : 0 < T := Nat.lcm_pos hT₁ hLcmPos
    refine ⟨T, hTpos, fun i ↦ ?_⟩
    have hfT : f.component (i + T) x = f.component i x :=
      periodic_of_dvd hf (Nat.dvd_lcm_left T₁ _) i
    let j : Fin T₁ := ⟨i % T₁, Nat.mod_lt i hT₁⟩
    have hfmod : f.component i x = f.component j.1 x := (hf.map_mod_nat i).symm
    have hTjdvd : Tj j ∣ T :=
      dvd_trans (Finset.dvd_lcm (Finset.mem_univ j)) (Nat.dvd_lcm_right T₁ _)
    have hgT : (f.component j.1 x).bind (g.component (i + T)) =
        (f.component j.1 x).bind (g.component i) :=
      periodic_of_dvd (hTjper j) hTjdvd i
    simp only [PFun.comp_apply, hfT, hfmod, hgT]⟩

instance instLargeCategory : LargeCategory VectF1Bar.{u} where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp f := by ext i x y; simp [Hom.id, Hom.comp]
  comp_id f := by ext i x y; simp [Hom.id, Hom.comp]
  assoc f g h := by ext i x y; simp [Hom.comp]

/-- Extensionality for categorical morphisms in `VectF1Bar`. -/
@[ext]
theorem hom_ext {V W : VectF1Bar.{u}} {f g : V ⟶ W} (h : f.component = g.component) : f = g :=
  Hom.ext h

@[simp]
theorem id_component (V : VectF1Bar.{u}) (i : ℕ) :
    (𝟙 V : V ⟶ V).component i = PFun.id V.carrier := rfl

@[simp]
theorem comp_component {U V W : VectF1Bar.{u}} (f : U ⟶ V) (g : V ⟶ W) (i : ℕ) :
    (f ≫ g).component i = (g.component i).comp (f.component i) := rfl

/-- The standard $d$-dimensional $\overline{\mathbb{F}}_1$-vector space
$(\overline{\mathbb{F}}_1)^d$. -/
abbrev stdSpace (d : ℕ) : VectF1Bar.{0} := of (Fin d)

end VectF1Bar

/-! ### Scalar extension and restrictions for $\overline{\mathbb{F}}_1$ -/

/-- Scalar extension functor $\overline{\mathbb{F}}_1 \otimes_{\mathbb{F}_1} - :
\mathbb{F}_1\text{-}\mathbf{Vect} \to \overline{\mathbb{F}}_1\text{-}\mathbf{Vect}$, sending
$f \mapsto (f, f, \dots)$. -/
@[expose]
def scalarExtBar : VectF1.{u} ⥤ VectF1Bar.{u} where
  obj V := VectF1Bar.of V.carrier
  map f := ⟨fun _ ↦ f.toFun, fun _ ↦ ⟨1, Nat.one_pos, fun _ ↦ rfl⟩⟩
  map_id _ := by ext i x y; simp
  map_comp _ _ := by ext i x y; simp

@[simp]
theorem scalarExtBar_obj_carrier (V : VectF1.{u}) :
    (scalarExtBar.obj V).carrier = V.carrier := rfl

@[simp]
theorem scalarExtBar_map_component {V W : VectF1.{u}} (f : V ⟶ W) (i : ℕ) :
    (scalarExtBar.map f).component i = f.toFun := rfl

/-- Scalar extension functor $\mathbb{F}_{1^n}\text{-}\mathbf{Vect} \to
\overline{\mathbb{F}}_1\text{-}\mathbf{Vect}$, mapping $(f_0, \dots, f_{n-1})$ to the
$n$-periodic sequence $(f_{i \bmod n})_{i \ge 0}$. -/
@[expose]
def scalarExtPowToBar (n : ℕ) [NeZero n] : VectF1Pow.{u} n ⥤ VectF1Bar.{u} where
  obj V := VectF1Bar.of V.carrier
  map f :=
    ⟨fun i ↦ f.component (i : ZMod n), fun _ ↦ ⟨n, NeZero.pos n, fun i ↦ by
      simp [Nat.cast_add]⟩⟩
  map_id _ := by ext i x y; simp
  map_comp _ _ := by ext i x y; simp

@[simp]
theorem scalarExtPowToBar_obj_carrier (n : ℕ) [NeZero n] (V : VectF1Pow.{u} n) :
    ((scalarExtPowToBar n).obj V).carrier = V.carrier := rfl

@[simp]
theorem scalarExtPowToBar_map_component (n : ℕ) [NeZero n] {V W : VectF1Pow.{u} n}
    (f : V ⟶ W) (i : ℕ) :
    ((scalarExtPowToBar n).map f).component i = f.component (i : ZMod n) := rfl

/-- Evaluate a periodic sequence $s : \mathbb{N} \to \alpha$ at a profinite integer
$a \in \hat{\mathbb{Z}}$ by reducing modulo any positive period $T$. -/
noncomputable def evalPeriodicAtZHat {α : Type*} (s : ℕ → α)
    (hs : ∃ T : ℕ, 0 < T ∧ Function.Periodic s T) (a : Additive TauCeti.zHat.{u}) : α :=
  let T : ℕ+ := ⟨Classical.choose hs, (Classical.choose_spec hs).1⟩
  s (TauCeti.zHat.toZMod T a).val

private theorem zmod_cast_val_eq_mod {m n : ℕ} [NeZero n]
    (h : m ∣ n) (x : ZMod n) : (ZMod.castHom h (ZMod m) x).val = x.val % m := by
  have h1 : ZMod.castHom h (ZMod m) x = (x.val : ZMod m) := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [h1, ZMod.val_natCast]

/-- Independence of `evalPeriodicAtZHat` from the choice of positive period $T$. -/
theorem evalPeriodicAtZHat_eq {α : Type*} (s : ℕ → α)
    (hs : ∃ T : ℕ, 0 < T ∧ Function.Periodic s T) (a : Additive TauCeti.zHat.{u})
    {T : ℕ+} (hper : Function.Periodic s T) :
    evalPeriodicAtZHat s hs a = s (TauCeti.zHat.toZMod T a).val := by
  let T₀ : ℕ+ := ⟨Classical.choose hs, (Classical.choose_spec hs).1⟩
  have hper₀ : Function.Periodic s T₀ := (Classical.choose_spec hs).2
  change s (TauCeti.zHat.toZMod T₀ a).val = s (TauCeti.zHat.toZMod T a).val
  let M : ℕ+ := T₀ * T
  have h₁ : (T₀ : ℕ) ∣ (M : ℕ) := dvd_mul_right (T₀ : ℕ) (T : ℕ)
  have h₂ : (T : ℕ) ∣ (M : ℕ) := dvd_mul_left (T : ℕ) (T₀ : ℕ)
  have hc₁ : ZMod.castHom h₁ (ZMod T₀) (TauCeti.zHat.toZMod M a) = TauCeti.zHat.toZMod T₀ a := by
    simpa using congrArg (fun f ↦ f a) (TauCeti.zHat.castHom_comp_toZMod h₁)
  have hc₂ : ZMod.castHom h₂ (ZMod T) (TauCeti.zHat.toZMod M a) = TauCeti.zHat.toZMod T a := by
    simpa using congrArg (fun f ↦ f a) (TauCeti.zHat.castHom_comp_toZMod h₂)
  have hv₁ : (TauCeti.zHat.toZMod T₀ a).val = (TauCeti.zHat.toZMod M a).val % T₀ := by
    rw [← hc₁, zmod_cast_val_eq_mod h₁]
  have hv₂ : (TauCeti.zHat.toZMod T a).val = (TauCeti.zHat.toZMod M a).val % T := by
    rw [← hc₂, zmod_cast_val_eq_mod h₂]
  rw [hv₁, hper₀.map_mod_nat, hv₂, hper.map_mod_nat]

/-- Evaluating a periodic sequence at a natural-number element of $\hat{\mathbb{Z}}$ recovers
direct evaluation. -/
@[simp]
theorem evalPeriodicAtZHat_natCast {α : Type*} (s : ℕ → α)
    (hs : ∃ T : ℕ, 0 < T ∧ Function.Periodic s T) (k : ℕ) :
    evalPeriodicAtZHat s hs (k : Additive TauCeti.zHat.{u}) = s k := by
  obtain ⟨T, hT, hper⟩ := hs
  let Tp : ℕ+ := ⟨T, hT⟩
  rw [evalPeriodicAtZHat_eq s ⟨T, hT, hper⟩ _ (T := Tp) hper]
  have hk : TauCeti.zHat.toZMod Tp (k : Additive TauCeti.zHat.{u}) = (k : ZMod Tp) :=
    map_natCast (TauCeti.zHat.toZMod Tp) k
  rw [hk, ZMod.val_natCast]
  exact hper.map_mod_nat k

private theorem periodic_of_dvd_pnat {α : Type*} {f : ℕ → α} {T : ℕ} {M : ℕ+}
    (hf : Function.Periodic f T) (hd : T ∣ (M : ℕ)) : Function.Periodic f (M : ℕ) := by
  rcases hd with ⟨k, hk⟩
  intro i
  simpa [hk, nsmul_eq_mul, mul_comm] using hf.nsmul k i

/-- Additive scalar restriction functor $\mathrm{aRes}_{\overline{\mathbb{F}}_1/\mathbb{F}_1} :
\overline{\mathbb{F}}_1\text{-}\mathbf{Vect} \to \mathbb{F}_1\text{-}\mathbf{Vect}$, sending
$V \mapsto \hat{\mathbb{Z}} \times V$. -/
@[expose]
noncomputable def aResBar : VectF1Bar.{u} ⥤ VectF1.{u} where
  obj V := VectF1.of (Additive TauCeti.zHat.{u} × V.carrier)
  map f := ⟨fun p ↦
    (evalPeriodicAtZHat (fun i ↦ f.component i p.2) (f.periodic' p.2) p.1).map
      (fun y ↦ (p.1, y))⟩
  map_id V := VectF1.hom_ext <| PFun.ext fun ⟨a, x⟩ ⟨b, y⟩ ↦ by
    have hev : evalPeriodicAtZHat (fun _ : ℕ ↦ Part.some x)
        (VectF1Bar.Hom.id V |>.periodic' x) a = Part.some x :=
      evalPeriodicAtZHat_eq (fun _ : ℕ ↦ Part.some x) _ a (T := 1) (fun _ ↦ rfl)
    change (b, y) ∈ (evalPeriodicAtZHat (fun _ : ℕ ↦ Part.some x) _ a).map (fun y ↦ (a, y)) ↔
      (b, y) ∈ Part.some (a, x)
    rw [hev]
    simp
  map_comp f g := VectF1.hom_ext <| PFun.ext fun ⟨a, x⟩ ⟨b, z⟩ ↦ by
    classical
    obtain ⟨T₁, hT₁, hf⟩ := f.periodic' x
    obtain ⟨T₃, hT₃, hfg⟩ := (f ≫ g).periodic' x
    let T₁p : ℕ+ := ⟨T₁, hT₁⟩
    have hev₁ : evalPeriodicAtZHat (fun i ↦ f.component i x) (f.periodic' x) a =
        f.component (TauCeti.zHat.toZMod T₁p a).val x :=
      evalPeriodicAtZHat_eq _ _ a hf
    change (b, z) ∈ (evalPeriodicAtZHat (fun i ↦ (f ≫ g).component i x) _ a).map
        (fun w ↦ (a, w)) ↔
      (b, z) ∈ ((evalPeriodicAtZHat (fun i ↦ f.component i x) (f.periodic' x) a).map
        (fun y ↦ (a, y))).bind
        (fun p ↦ (evalPeriodicAtZHat (fun i ↦ g.component i p.2) (g.periodic' p.2) p.1).map
          (fun w ↦ (p.1, w)))
    by_cases hdom : (f.component (TauCeti.zHat.toZMod T₁p a).val x).Dom
    · set y := (f.component (TauCeti.zHat.toZMod T₁p a).val x).get hdom
      obtain ⟨T₂, hT₂, hg⟩ := g.periodic' y
      let M : ℕ+ := ⟨T₁ * T₂ * T₃, Nat.mul_pos (Nat.mul_pos hT₁ hT₂) hT₃⟩
      have hfM : Function.Periodic (fun i ↦ f.component i x) M :=
        periodic_of_dvd_pnat hf (dvd_trans (dvd_mul_right T₁ T₂) (dvd_mul_right _ T₃))
      have hgM : Function.Periodic (fun i ↦ g.component i y) M :=
        periodic_of_dvd_pnat hg (dvd_trans (dvd_mul_left T₂ T₁) (dvd_mul_right _ T₃))
      have hfgM : Function.Periodic (fun i ↦ (f ≫ g).component i x) M :=
        periodic_of_dvd_pnat hfg (dvd_mul_left T₃ _)
      have hfidx : f.component (TauCeti.zHat.toZMod M a).val x =
          f.component (TauCeti.zHat.toZMod T₁p a).val x := by
        rw [← hev₁]
        exact (evalPeriodicAtZHat_eq _ _ a hfM).symm
      rw [evalPeriodicAtZHat_eq _ _ a hfgM, evalPeriodicAtZHat_eq _ _ a hfM]
      simp only [VectF1Bar.comp_component, PFun.comp_apply, Part.mem_bind_iff, Part.mem_map_iff]
      constructor
      · rintro ⟨w, hfgw, hbw⟩
        obtain ⟨y', hy', hw⟩ := Part.mem_bind_iff.mp hfgw
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbw
        have hy'eq : y' = y := by
          rw [hfidx] at hy'
          exact (Part.get_eq_of_mem hy' hdom).symm
        subst hy'eq
        refine ⟨(a, y), ⟨y, hy', rfl⟩, w, ?_, rfl⟩
        rw [evalPeriodicAtZHat_eq _ _ a hgM]
        exact hw
      · rintro ⟨⟨c, y'⟩, ⟨y'', hy'', hc⟩, w, hw, hcw⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcw
        have hy'eq : y'' = y := by
          rw [hfidx] at hy''
          exact (Part.get_eq_of_mem hy'' hdom).symm
        subst hy'eq
        rw [evalPeriodicAtZHat_eq _ _ a hgM] at hw
        exact ⟨w, Part.mem_bind_iff.mpr ⟨y, hy'', hw⟩, rfl⟩
    · let M : ℕ+ := ⟨T₁ * T₃, Nat.mul_pos hT₁ hT₃⟩
      have hfM : Function.Periodic (fun i ↦ f.component i x) M :=
        periodic_of_dvd_pnat hf (dvd_mul_right T₁ T₃)
      have hfgM : Function.Periodic (fun i ↦ (f ≫ g).component i x) M :=
        periodic_of_dvd_pnat hfg (dvd_mul_left T₃ T₁)
      have hnot : ¬ (f.component (TauCeti.zHat.toZMod M a).val x).Dom := by
        rwa [← evalPeriodicAtZHat_eq _ (f.periodic' x) a hfM, hev₁]
      rw [evalPeriodicAtZHat_eq _ _ a hfgM, evalPeriodicAtZHat_eq _ _ a hfM]
      simp only [VectF1Bar.comp_component, PFun.comp_apply, Part.mem_bind_iff, Part.mem_map_iff]
      constructor
      · rintro ⟨w, hfgw, _⟩
        obtain ⟨y, hy, _⟩ := Part.mem_bind_iff.mp hfgw
        exact absurd (Part.dom_iff_mem.mpr ⟨y, hy⟩) hnot
      · rintro ⟨_, ⟨y, hy, _⟩, _⟩
        exact absurd (Part.dom_iff_mem.mpr ⟨y, hy⟩) hnot

@[simp]
theorem aResBar_obj_carrier (V : VectF1Bar.{u}) :
    (aResBar.obj V).carrier = (Additive TauCeti.zHat.{u} × V.carrier) := rfl

@[simp]
theorem aResBar_map_toFun {V W : VectF1Bar.{u}} (f : V ⟶ W)
    (p : Additive TauCeti.zHat.{u} × V.carrier) :
    (aResBar.map f).toFun p =
      (evalPeriodicAtZHat (fun i ↦ f.component i p.2) (f.periodic' p.2) p.1).map
        (fun y ↦ (p.1, y)) := rfl

/-- Frobenius permutation on $\mathrm{aRes}_{\overline{\mathbb{F}}_1/\mathbb{F}_1}(V) =
\hat{\mathbb{Z}} \times V$, acting by $(a, x) \mapsto (a + 1, x)$. -/
noncomputable def aResBarFrob (V : VectF1Bar.{u}) :
    Equiv.Perm (Additive TauCeti.zHat.{u} × V.carrier) where
  toFun p := (p.1 + 1, p.2)
  invFun p := (p.1 - 1, p.2)
  left_inv := fun ⟨a, x⟩ ↦ by simp
  right_inv := fun ⟨a, x⟩ ↦ by simp

@[simp]
theorem aResBarFrob_apply (V : VectF1Bar.{u}) (p : Additive TauCeti.zHat.{u} × V.carrier) :
    aResBarFrob V p = (p.1 + 1, p.2) := by
  rfl

@[simp]
theorem aResBarFrob_symm_apply (V : VectF1Bar.{u}) (p : Additive TauCeti.zHat.{u} × V.carrier) :
    (aResBarFrob V).symm p = (p.1 - 1, p.2) := by
  rfl

/-- The set of periodic sequences in a type $X$. -/
@[ext]
structure PeriodicSeq (X : Type u) : Type u where
  /-- The underlying sequence $\mathbb{N} \to X$. -/
  toFun : ℕ → X
  /-- Existence of a positive period. -/
  periodic' : ∃ T : ℕ, 0 < T ∧ Function.Periodic toFun T

/-- Pointwise application of a morphism in `VectF1Bar` to a periodic sequence yields a
periodic sequence when defined everywhere. -/
theorem periodicSeq_map_periodic {V W : VectF1Bar.{u}} (f : V ⟶ W)
    (s : PeriodicSeq V.carrier) (h : ∀ i : ℕ, (f.component i (s.toFun i)).Dom) :
    ∃ T : ℕ, 0 < T ∧ Function.Periodic (fun i ↦ (f.component i (s.toFun i)).get (h i)) T := by
  classical
  obtain ⟨T₀, hT₀, hs⟩ := s.periodic'
  have hper : ∀ j : Fin T₀, ∃ Tj : ℕ, 0 < Tj ∧
      Function.Periodic (fun i ↦ f.component i (s.toFun j.1)) Tj :=
    fun j ↦ f.periodic' (s.toFun j.1)
  choose Tj hTjpos hTjper using hper
  let T : ℕ := Nat.lcm T₀ (Finset.univ.lcm Tj)
  have hLcmPos : 0 < Finset.univ.lcm Tj := by
    refine Nat.pos_of_ne_zero ?_
    intro h0
    rw [Finset.lcm_eq_zero_iff] at h0
    rcases h0 with ⟨j, _, hj⟩
    exact (hTjpos j).ne' hj
  refine ⟨T, Nat.lcm_pos hT₀ hLcmPos, fun i ↦ ?_⟩
  have hsT : s.toFun (i + T) = s.toFun i :=
    VectF1Bar.periodic_of_dvd hs (Nat.dvd_lcm_left T₀ _) i
  let j : Fin T₀ := ⟨i % T₀, Nat.mod_lt i hT₀⟩
  have hsmod : s.toFun i = s.toFun j.1 := (hs.map_mod_nat i).symm
  have hfT : f.component (i + T) (s.toFun j.1) = f.component i (s.toFun j.1) :=
    VectF1Bar.periodic_of_dvd (hTjper j)
      (dvd_trans (Finset.dvd_lcm (Finset.mem_univ j)) (Nat.dvd_lcm_right T₀ _)) i
  have heq : f.component (i + T) (s.toFun (i + T)) = f.component i (s.toFun i) := by
    rw [hsT, hsmod, hfT]
  have hmem : (f.component (i + T) (s.toFun (i + T))).get (h (i + T)) ∈
      f.component i (s.toFun i) := by
    rw [← heq]
    exact Part.get_mem (h (i + T))
  exact (Part.get_eq_of_mem hmem (h i)).symm

/-- Multiplicative scalar restriction functor $\mathrm{mRes}_{\overline{\mathbb{F}}_1/\mathbb{F}_1}
: \overline{\mathbb{F}}_1\text{-}\mathbf{Vect} \to \mathbb{F}_1\text{-}\mathbf{Vect}$, sending
$V$ to the set of periodic sequences with values in $V$. -/
@[expose]
def mResBar : VectF1Bar.{u} ⥤ VectF1.{u} where
  obj V := VectF1.of (PeriodicSeq V.carrier)
  map f := ⟨fun s ↦
    ⟨∀ i : ℕ, (f.component i (s.toFun i)).Dom,
      fun h ↦ ⟨fun i ↦ (f.component i (s.toFun i)).get (h i),
        periodicSeq_map_periodic f s h⟩⟩⟩
  map_id V := VectF1.hom_ext <| PFun.ext fun s t ↦ by
    simp only [VectF1Bar.id_component, PFun.id_apply, VectF1.id_toFun, Part.mem_mk_iff,
      Part.mem_some_iff]
    constructor
    · rintro ⟨_, rfl⟩; rfl
    · rintro rfl; exact ⟨fun _ ↦ trivial, rfl⟩
  map_comp f g := VectF1.hom_ext <| PFun.ext fun s u ↦ by
    have hR : u ∈ PFun.comp
        (fun t : PeriodicSeq _ ↦ (⟨∀ i, (g.component i (t.toFun i)).Dom,
          fun h ↦ ⟨fun i ↦ (g.component i (t.toFun i)).get (h i),
            periodicSeq_map_periodic g t h⟩⟩ : Part _))
        (fun s : PeriodicSeq _ ↦ (⟨∀ i, (f.component i (s.toFun i)).Dom,
          fun h ↦ ⟨fun i ↦ (f.component i (s.toFun i)).get (h i),
            periodicSeq_map_periodic f s h⟩⟩ : Part _)) s ↔
        ∃ t : PeriodicSeq _, (∃ ht : ∀ i, (f.component i (s.toFun i)).Dom,
          (⟨fun i ↦ (f.component i (s.toFun i)).get (ht i),
            periodicSeq_map_periodic f s ht⟩ : PeriodicSeq _) = t) ∧
        (∃ hu : ∀ i, (g.component i (t.toFun i)).Dom,
          (⟨fun i ↦ (g.component i (t.toFun i)).get (hu i),
            periodicSeq_map_periodic g t hu⟩ : PeriodicSeq _) = u) :=
      Part.mem_bind_iff
    refine Iff.trans Part.mem_mk_iff (Iff.trans ?_ hR.symm)
    constructor
    · rintro ⟨h, rfl⟩
      have h1 : ∀ i, (f.component i (s.toFun i)).Dom := fun i ↦ (h i).1
      have h2 : ∀ i, (g.component i ((f.component i (s.toFun i)).get (h1 i))).Dom :=
        fun i ↦ (h i).2
      refine ⟨⟨fun i ↦ (f.component i (s.toFun i)).get (h1 i),
        periodicSeq_map_periodic f s h1⟩, ⟨h1, rfl⟩, ⟨h2, rfl⟩⟩
    · rintro ⟨t, ⟨ht1, rfl⟩, ⟨hu1, rfl⟩⟩
      exact ⟨fun i ↦ ⟨ht1 i, hu1 i⟩, rfl⟩

@[simp]
theorem mResBar_obj_carrier (V : VectF1Bar.{u}) :
    (mResBar.obj V).carrier = PeriodicSeq V.carrier := rfl

@[simp]
theorem mem_mResBar_map_toFun {V W : VectF1Bar.{u}} (f : V ⟶ W)
    (s : PeriodicSeq V.carrier) (t : PeriodicSeq W.carrier) :
    t ∈ (mResBar.map f).toFun s ↔ ∀ i : ℕ, t.toFun i ∈ f.component i (s.toFun i) := by
  change (∃ h : ∀ i, (f.component i (s.toFun i)).Dom,
      (⟨fun i ↦ (f.component i (s.toFun i)).get (h i), _⟩ : PeriodicSeq W.carrier) = t) ↔
    ∀ i, t.toFun i ∈ f.component i (s.toFun i)
  constructor
  · rintro ⟨h, rfl⟩ i
    exact Part.get_mem (h i)
  · intro h
    refine ⟨fun i ↦ Part.dom_iff_mem.mpr ⟨t.toFun i, h i⟩, ?_⟩
    ext i
    exact Part.get_eq_of_mem (h i) _

/-- Frobenius shift on $\mathrm{mRes}_{\overline{\mathbb{F}}_1/\mathbb{F}_1}(V)$, shifting a
periodic sequence by $1$: $(s_i)_{i \ge 0} \mapsto (s_{i+1})_{i \ge 0}$. -/
noncomputable def mResBarFrob (V : VectF1Bar.{u}) :
    Equiv.Perm (PeriodicSeq V.carrier) where
  toFun s :=
    ⟨fun i ↦ s.toFun (i + 1), by
      obtain ⟨T, hT, hper⟩ := s.periodic'
      exact ⟨T, hT, fun i ↦ by simpa [Nat.add_right_comm] using hper (i + 1)⟩⟩
  invFun s :=
    ⟨fun i ↦ if i = 0 then
        let T := Classical.choose s.periodic'
        s.toFun (T - 1)
      else
        s.toFun (i - 1), by
      let T₀ := Classical.choose s.periodic'
      have hT₀pos : 0 < T₀ := (Classical.choose_spec s.periodic').1
      have hT₀per : Function.Periodic s.toFun T₀ := (Classical.choose_spec s.periodic').2
      refine ⟨T₀, hT₀pos, fun i ↦ ?_⟩
      by_cases hi : i = 0
      · subst hi
        simp [T₀]
      · have hsub : i + T₀ - 1 = (i - 1) + T₀ := by omega
        simp [hi, hsub, hT₀per (i - 1)]⟩
  left_inv s := by
    apply PeriodicSeq.ext
    funext i
    by_cases hi : i = 0
    · subst hi
      simp only [↓reduceIte]
      have hex : ∃ T, 0 < T ∧ Function.Periodic (fun k ↦ s.toFun (k + 1)) T := by
        obtain ⟨T, hT, hper⟩ := s.periodic'
        exact ⟨T, hT, fun k ↦ by simpa [Nat.add_right_comm] using hper (k + 1)⟩
      set T' := Classical.choose hex
      have hpos : 0 < T' := (Classical.choose_spec hex).1
      have hper : Function.Periodic (fun k ↦ s.toFun (k + 1)) T' := (Classical.choose_spec hex).2
      have h1 : T' - 1 + 1 = T' := Nat.sub_add_cancel hpos
      rw [h1]
      obtain ⟨T, hT, hs⟩ := s.periodic'
      have hshift : ∀ m, 1 ≤ m → s.toFun (m + T') = s.toFun m := by
        intro m hm
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
        simpa [Nat.add_right_comm] using hper r
      have hpos1 : 1 ≤ 0 + T := by omega
      have hstep := hshift (0 + T) hpos1
      rw [Nat.add_right_comm] at hstep
      simpa [hs T', hs.eq] using hstep
    · simp [hi, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)]
  right_inv s := by
    apply PeriodicSeq.ext
    funext i
    simp

@[simp]
theorem mResBarFrob_apply_toFun (V : VectF1Bar.{u}) (s : PeriodicSeq V.carrier) (i : ℕ) :
    (mResBarFrob V s).toFun i = s.toFun (i + 1) := by
  rfl

end Papers.arxiv_2204_00658
