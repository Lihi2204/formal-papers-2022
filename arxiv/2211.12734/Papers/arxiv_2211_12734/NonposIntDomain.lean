module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. Lyu, X. Xie, H. Kou, "A note on the
   category of c-spaces", arXiv:2211.12734, https://arxiv.org/abs/2211.12734, DOI:
   https://doi.org/10.46298/entics.10362. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12734.Preliminaries

/-!
# Section 3 (Part I): $\mathbb{Z}^-$ and the Function Space $[\mathbb{Z}^- \to \mathbb{Z}^-]$

This module formalizes the domain-theoretic and topological properties of the space $\mathbb{Z}^-$
(`NonposInt`) of non-positive integers equipped with the Scott topology and its self-map space
$[\mathbb{Z}^- \to \mathbb{Z}^-] = C(\mathbb{Z}^-, \mathbb{Z}^-)$ from Section 3 of Z. Lyu,
X. Xie, and H. Kou, *A Note on the Category of c-spaces* (`arXiv:2211.12734v2`):

- **`NonposInt` ($\mathbb{Z}^-$ with the Scott topology)**:
  - `NonposInt.exists_isGreatest`: every nonempty subset of $\mathbb{Z}^-$ has a greatest element.
  - `NonposInt.instIsDirectedComplete`, `NonposInt.wayBelow_iff_le`,
    `NonposInt.instIsContinuousPreorder`: $\mathbb{Z}^-$ is a continuous dcpo in which
    $x \ll y \iff x \le y$.
  - `NonposInt.isOpen_iff_isUpperSet`, `NonposInt.instIsCSpace`,
    `NonposInt.instIsLocallyFinitaryCompact`, `NonposInt.continuous_iff_monotone`:
    the Scott topology on $\mathbb{Z}^-$ coincides with its upper-set topology; $\mathbb{Z}^-$ is
    a $c$-space and locally finitary compact; continuous maps $\mathbb{Z}^- \to \mathbb{Z}^-$ are
    precisely monotone maps.
- **`C(NonposInt, NonposInt)` ($[\mathbb{Z}^- \to \mathbb{Z}^-]$ under the pointwise order)**:
  - `instSemilatticeInfContinuousMapNonposInt`,
    `instOrderTopContinuousMapNonposInt`, `instIsDirectedCompleteContinuousMapNonposInt`,
    `instIsMeetContinuousContinuousMapNonposInt`: $[\mathbb{Z}^- \to \mathbb{Z}^-]$ is a
    meet-continuous semilattice dcpo with top element $\top(x) = 0$.
  - `not_wayBelow_top_continuousMap_nonposInt`,
    `not_isContinuousPreorder_continuousMap_nonposInt`,
    `not_isCSpace_scott_continuousMap_nonposInt`: Jung's theorem (`[Jung89]`) proving that
    $[\mathbb{Z}^- \to \mathbb{Z}^-]$ is not a continuous domain (no element is way-below $\top$),
    and equipped with the Scott topology it is not a $c$-space.
  - **Theorem 3.2 (`[Gierz03]`)**
    (`thm3_2_isContinuousPreorder_iff_isQuasicontinuous_of_isMeetContinuous`):
    a meet-continuous dcpo is a continuous dcpo if and only if it is a quasicontinuous dcpo.
  - `not_isQuasicontinuous_continuousMap_nonposInt`,
    `not_isLocallyFinitaryCompact_scott_continuousMap_nonposInt`:
    $[\mathbb{Z}^- \to \mathbb{Z}^-]$ is not a quasicontinuous dcpo, and equipped with the Scott
    topology it is not locally finitary compact.
-/

public section

namespace Papers.arxiv_2211_12734

open Order Set Topology TopologicalSpace

/-! ### The Non-Positive Integers $\mathbb{Z}^-$ with the Scott Topology -/

/-- The space $\mathbb{Z}^-$ of non-positive integers equipped with the Scott topology
(Section 3, Proof of Theorem 3.1: "Let $\mathbb{Z}^-$ be the set of non-positive integers with
Scott topology"). -/
@[expose] def NonposInt : Type :=
  Topology.WithScott {z : ℤ // z ≤ 0}

namespace NonposInt

@[instance_reducible]
instance instLinearOrder : LinearOrder NonposInt :=
  inferInstanceAs (LinearOrder {z : ℤ // z ≤ 0})

@[instance_reducible]
instance instTopologicalSpace : TopologicalSpace NonposInt :=
  inferInstanceAs (TopologicalSpace (Topology.WithScott {z : ℤ // z ≤ 0}))

instance instIsScott : Topology.IsScott NonposInt univ :=
  inferInstanceAs (Topology.IsScott (Topology.WithScott {z : ℤ // z ≤ 0}) univ)

instance instT0Space : T0Space NonposInt :=
  inferInstanceAs (T0Space (Topology.WithScott {z : ℤ // z ≤ 0}))

instance instIsDirectedSpace : IsDirectedSpace NonposInt :=
  IsDirectedSpace.of_isScott NonposInt

/-- Construct an element of `NonposInt` from `z : ℤ` and `hz : z ≤ 0`. -/
@[expose] def mk (z : ℤ) (hz : z ≤ 0) : NonposInt :=
  Topology.WithScott.toScott ⟨z, hz⟩

/-- Underlying integer value of `x : NonposInt`. -/
@[expose] def val (x : NonposInt) : ℤ :=
  (Topology.WithScott.ofScott x).1

/-- Every `x : NonposInt` satisfies `x.val ≤ 0`. -/
theorem val_nonpos (x : NonposInt) : x.val ≤ 0 :=
  (Topology.WithScott.ofScott x).2

@[ext]
theorem ext {x y : NonposInt} (h : x.val = y.val) : x = y :=
  Subtype.ext h

@[simp]
theorem val_mk (z : ℤ) (hz : z ≤ 0) : (mk z hz).val = z := by
  exact rfl

@[simp]
theorem mk_val (x : NonposInt) : mk x.val x.val_nonpos = x := by
  exact rfl

@[simp]
theorem le_iff_val_le {x y : NonposInt} : x ≤ y ↔ x.val ≤ y.val :=
  Iff.rfl

@[simp]
theorem lt_iff_val_lt {x y : NonposInt} : x < y ↔ x.val < y.val :=
  Iff.rfl

/-- Top element `0 ∈ ℤ⁻`. -/
@[expose] def zero : NonposInt :=
  mk 0 le_rfl

@[instance_reducible]
instance instOrderTop : OrderTop NonposInt where
  top := zero
  le_top x := x.val_nonpos

@[simp]
theorem val_top : (⊤ : NonposInt).val = 0 := by
  exact rfl

instance instNontrivial : Nontrivial NonposInt :=
  ⟨mk 0 le_rfl, mk (-1) (by omega), fun h ↦ by
    have hval : (0 : ℤ) = -1 := congrArg val h
    omega⟩

/-- Predecessor `x - 1 ∈ ℤ⁻` of `x ∈ ℤ⁻`. -/
def pred (x : NonposInt) : NonposInt :=
  mk (x.val - 1) (by have := x.val_nonpos; omega)

@[simp]
theorem val_pred (x : NonposInt) : x.pred.val = x.val - 1 := by
  exact rfl

theorem pred_lt_self (x : NonposInt) : x.pred < x := by
  rw [lt_iff_val_lt, val_pred]
  omega

theorem pred_mono : Monotone pred := by
  intro x y hxy
  rw [le_iff_val_le, val_pred, val_pred]
  have : x.val ≤ y.val := hxy
  omega

/-- Every nonempty subset `S ⊆ ℤ⁻` has a greatest element (`IsGreatest S m`), because
`(-x.val).toNat` attains a minimum in `ℕ`. -/
theorem exists_isGreatest {S : Set NonposInt} (hS : S.Nonempty) :
    ∃ m : NonposInt, IsGreatest S m := by
  classical
  have hex : ∃ n : ℕ, ∃ x ∈ S, (-x.val).toNat = n := by
    obtain ⟨x₀, hx₀⟩ := hS
    exact ⟨(-x₀.val).toNat, x₀, hx₀, rfl⟩
  obtain ⟨m, hmS, hmn₀⟩ := Nat.find_spec hex
  refine ⟨m, hmS, fun x hxS ↦ ?_⟩
  have hmin : (-m.val).toNat ≤ (-x.val).toNat := by
    rw [hmn₀]
    exact Nat.find_min' hex ⟨x, hxS, rfl⟩
  rw [le_iff_val_le]
  have hm_nonpos := m.val_nonpos
  have hx_nonpos := x.val_nonpos
  omega

/-- Every nonempty subset `S ⊆ ℤ⁻` has a least upper bound belonging to `S`. -/
theorem exists_mem_isLUB {S : Set NonposInt} (hS : S.Nonempty) :
    ∃ m ∈ S, IsLUB S m := by
  obtain ⟨m, hmS, hmmax⟩ := exists_isGreatest hS
  exact ⟨m, hmS, IsGreatest.isLUB ⟨hmS, hmmax⟩⟩

/-- Every `IsLUB` of a nonempty subset `S ⊆ ℤ⁻` is an element of `S`. -/
theorem mem_of_isLUB {S : Set NonposInt} {u : NonposInt} (hS : S.Nonempty) (hu : IsLUB S u) :
    u ∈ S := by
  obtain ⟨m, hmS, hmLUB⟩ := exists_mem_isLUB hS
  rwa [hu.unique hmLUB]

/-- $\mathbb{Z}^-$ is a dcpo (`Order.IsDirectedComplete NonposInt`). -/
instance instIsDirectedComplete : Order.IsDirectedComplete NonposInt where
  exists_isLUB {_} hDne _ := by
    obtain ⟨m, _, hmLUB⟩ := exists_mem_isLUB hDne
    exact ⟨m, hmLUB⟩

/-- In $\mathbb{Z}^-$, `x ≪ y` holds if and only if `x ≤ y`. -/
@[simp]
theorem wayBelow_iff_le {x y : NonposInt} : Order.WayBelow x y ↔ x ≤ y := by
  refine ⟨Order.WayBelow.le_of_preorder, fun hxy D u hDne _ hDlub hyu ↦ ?_⟩
  exact ⟨u, mem_of_isLUB hDne hDlub, hxy.trans hyu⟩

/-- $\mathbb{Z}^-$ is a continuous dcpo (`Order.IsContinuousPreorder NonposInt`). -/
instance instIsContinuousPreorder : Order.IsContinuousPreorder NonposInt := by
  rw [Order.isContinuousPreorder_iff]
  refine ⟨fun x ↦ ⟨x, wayBelow_iff_le.mpr le_rfl⟩, fun x a ha b hb ↦ ?_, fun x ↦ ?_⟩
  · exact ⟨x, wayBelow_iff_le.mpr le_rfl, wayBelow_iff_le.mp ha, wayBelow_iff_le.mp hb⟩
  · have heq : {z : NonposInt | Order.WayBelow z x} = Iic x := by
      ext z
      exact wayBelow_iff_le
    rw [heq]
    exact isLUB_Iic

/-- Every subset of $\mathbb{Z}^-$ is inaccessible by directed suprema (`DirSupInaccOn univ U`)
because every directed supremum in $\mathbb{Z}^-$ belongs to the directed set. -/
theorem dirSupInaccOn_univ_all (U : Set NonposInt) : DirSupInaccOn univ U := by
  rw [dirSupInaccOn_univ]
  intro D hDne _ u hDlub huU
  exact ⟨u, mem_of_isLUB hDne hDlub, huU⟩

/-- In $\mathbb{Z}^-$ (equipped with the Scott topology), a set is open if and only if it is an
upper set. -/
theorem isOpen_iff_isUpperSet {U : Set NonposInt} : IsOpen U ↔ IsUpperSet U := by
  rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)]
  exact ⟨And.left, fun hU ↦ ⟨hU, dirSupInaccOn_univ_all U⟩⟩

/-- The Scott topology on $\mathbb{Z}^-$ equals its upper-set (Alexandrov) topology. -/
instance instIsUpperSet : Topology.IsUpperSet NonposInt where
  topology_eq_upperSetTopology := by
    ext U
    exact isOpen_iff_isUpperSet

/-- $\mathbb{Z}^-$ with the Scott topology is Alexandrov-discrete. -/
instance instAlexandrovDiscrete : AlexandrovDiscrete NonposInt :=
  Topology.IsUpperSet.toAlexandrovDiscrete

/-- $\mathbb{Z}^-$ with the Scott topology is a $c$-space. -/
instance instIsCSpace : IsCSpace NonposInt :=
  IsCSpace.of_isScott_isContinuousPreorder NonposInt

/-- $\mathbb{Z}^-$ with the Scott topology is locally finitary compact. -/
instance instIsLocallyFinitaryCompact : IsLocallyFinitaryCompact NonposInt :=
  IsLocallyFinitaryCompact.of_isCSpace NonposInt

/-- In $\mathbb{Z}^-$, specialization `y ⤳ x` holds if and only if `x ≤ y`. -/
@[simp]
theorem specializes_iff_le {x y : NonposInt} : y ⤳ x ↔ x ≤ y :=
  Topology.IsUpperSet.specializes_iff_le

/-- For any topological space `Y` and `x, y : Y` with `y ⤳ x`, every continuous map
`g : Y → NonposInt` satisfies `g x ≤ g y`. -/
theorem le_of_specializes_of_continuous {Y : Type*} [TopologicalSpace Y] {g : Y → NonposInt}
    (hg : Continuous g) {x y : Y} (hyx : y ⤳ x) : g x ≤ g y :=
  specializes_iff_le.mp (hyx.map hg)

/-- A map `f : NonposInt → NonposInt` is continuous if and only if it is monotone. -/
theorem continuous_iff_monotone {f : NonposInt → NonposInt} :
    Continuous f ↔ Monotone f := by
  constructor
  · intro hf x y hxy
    exact le_of_specializes_of_continuous hf (specializes_iff_le.mpr hxy)
  · intro hf
    rw [continuous_def]
    intro U hU
    rw [isOpen_iff_isUpperSet] at hU ⊢
    exact fun x y hxy hxU ↦ hU (hf hxy) hxU

/-- Construct a continuous self-map `C(NonposInt, NonposInt)` from a monotone function. -/
@[expose] def ofMonotone (f : NonposInt → NonposInt) (hf : Monotone f) :
    C(NonposInt, NonposInt) :=
  ⟨f, continuous_iff_monotone.mpr hf⟩

@[simp]
theorem ofMonotone_apply (f : NonposInt → NonposInt) (hf : Monotone f) (x : NonposInt) :
    ofMonotone f hf x = f x := by
  exact rfl

/-- Every continuous self-map `g : C(NonposInt, NonposInt)` is monotone. -/
theorem monotone_of_continuousMap (g : C(NonposInt, NonposInt)) : Monotone g :=
  continuous_iff_monotone.mp g.continuous

end NonposInt

/-! ### The Function Space $[\mathbb{Z}^- \to \mathbb{Z}^-] = C(\mathbb{Z}^-, \mathbb{Z}^-)$ -/

/-- Pointwise meet-semilattice and partial-order structure on `C(NonposInt, NonposInt)`. -/
@[instance_reducible]
instance instSemilatticeInfContinuousMapNonposInt : SemilatticeInf C(NonposInt, NonposInt) where
  le f g := ∀ x : NonposInt, f x ≤ g x
  le_refl f x := le_rfl
  le_trans _ _ _ hfg hgh x := (hfg x).trans (hgh x)
  le_antisymm _ _ hfg hgf := ContinuousMap.ext fun x ↦ le_antisymm (hfg x) (hgf x)
  inf f g := NonposInt.ofMonotone (fun x ↦ min (f x) (g x)) fun _ _ hxy ↦
    min_le_min (NonposInt.monotone_of_continuousMap f hxy)
      (NonposInt.monotone_of_continuousMap g hxy)
  inf_le_left f g x := min_le_left (f x) (g x)
  inf_le_right f g x := min_le_right (f x) (g x)
  le_inf f g h hfg hfh x := le_min (hfg x) (hfh x)

@[simp]
theorem continuousMap_nonposInt_le_iff {f g : C(NonposInt, NonposInt)} :
    f ≤ g ↔ ∀ x : NonposInt, f x ≤ g x :=
  Iff.rfl

@[simp]
theorem continuousMap_nonposInt_inf_apply (f g : C(NonposInt, NonposInt)) (x : NonposInt) :
    (f ⊓ g) x = min (f x) (g x) := by
  exact rfl

/-- Top element `⊤` of `C(NonposInt, NonposInt)`: the constant `0` map `x ↦ ⊤`. -/
@[instance_reducible]
instance instOrderTopContinuousMapNonposInt : OrderTop C(NonposInt, NonposInt) where
  top := ContinuousMap.const NonposInt ⊤
  le_top _ _ := le_top

@[simp]
theorem continuousMap_nonposInt_top_apply (x : NonposInt) :
    (⊤ : C(NonposInt, NonposInt)) x = ⊤ := by
  exact rfl

instance instNontrivialContinuousMapNonposInt : Nontrivial C(NonposInt, NonposInt) :=
  ⟨⊤, ContinuousMap.const NonposInt (NonposInt.mk (-1) (by omega)), fun h ↦ by
    have h0 : (0 : ℤ) = -1 :=
      congrArg (fun f : C(NonposInt, NonposInt) ↦ (f ⊤).val) h
    omega⟩

/-- For any nonempty subset `D ⊆ C(NonposInt, NonposInt)` and `x : NonposInt`, the evaluation set
`(fun h : C(NonposInt, NonposInt) ↦ h x) '' D` is nonempty and therefore admits a greatest element
attained by some `h ∈ D`. -/
theorem exists_eval_max_of_nonempty {D : Set C(NonposInt, NonposInt)} (hDne : D.Nonempty)
    (x : NonposInt) :
    ∃ h₀ ∈ D, ∀ h ∈ D, h x ≤ h₀ x := by
  obtain ⟨m, ⟨h₀, hh₀D, rfl⟩, hmmax⟩ :=
    NonposInt.exists_isGreatest (hDne.image fun h : C(NonposInt, NonposInt) ↦ h x)
  exact ⟨h₀, hh₀D, fun h hhD ↦ hmmax (mem_image_of_mem _ hhD)⟩

/-- Pointwise supremum `g ∈ C(NonposInt, NonposInt)` of any nonempty subset
`D ⊆ C(NonposInt, NonposInt)`. -/
noncomputable def continuousMapNonposIntSup {D : Set C(NonposInt, NonposInt)}
    (hDne : D.Nonempty) : C(NonposInt, NonposInt) :=
  NonposInt.ofMonotone
    (fun x ↦ (exists_eval_max_of_nonempty hDne x).choose x)
    (fun x y hxy ↦ by
      let hx := (exists_eval_max_of_nonempty hDne x).choose
      have hhxD : hx ∈ D := (exists_eval_max_of_nonempty hDne x).choose_spec.1
      have hhy : ∀ h ∈ D, h y ≤ (exists_eval_max_of_nonempty hDne y).choose y :=
        (exists_eval_max_of_nonempty hDne y).choose_spec.2
      exact (NonposInt.monotone_of_continuousMap hx hxy).trans (hhy hx hhxD))

/-- For any nonempty `D ⊆ C(NonposInt, NonposInt)`, `continuousMapNonposIntSup hDne` is the least
upper bound of `D`, and at each `x : NonposInt` its value is attained by some `h ∈ D`. -/
theorem isLUB_continuousMapNonposIntSup {D : Set C(NonposInt, NonposInt)} (hDne : D.Nonempty) :
    IsLUB D (continuousMapNonposIntSup hDne) ∧
      ∀ x : NonposInt, ∃ h₀ ∈ D, h₀ x = continuousMapNonposIntSup hDne x := by
  refine ⟨⟨fun h hhD x ↦ (exists_eval_max_of_nonempty hDne x).choose_spec.2 h hhD,
    fun u hu x ↦ ?_⟩, fun x ↦ ⟨(exists_eval_max_of_nonempty hDne x).choose,
      (exists_eval_max_of_nonempty hDne x).choose_spec.1, rfl⟩⟩
  exact hu (exists_eval_max_of_nonempty hDne x).choose_spec.1 x

/-- For any nonempty `D ⊆ C(NonposInt, NonposInt)` with least upper bound `g`, `g` is evaluated
pointwise: for every `x : NonposInt`, `IsLUB ((fun h : C(NonposInt, NonposInt) ↦ h x) '' D) (g x)`
and there exists `h₀ ∈ D` with `h₀ x = g x`. -/
theorem exists_eval_eq_of_isLUB {D : Set C(NonposInt, NonposInt)} {g : C(NonposInt, NonposInt)}
    (hDne : D.Nonempty) (hg : IsLUB D g) (x : NonposInt) :
    (∃ h₀ ∈ D, h₀ x = g x) ∧
      IsLUB ((fun h : C(NonposInt, NonposInt) ↦ h x) '' D) (g x) := by
  obtain ⟨hlub, hatt⟩ := isLUB_continuousMapNonposIntSup hDne
  have hgeq : g = continuousMapNonposIntSup hDne := hg.unique hlub
  subst hgeq
  obtain ⟨h₀, hh₀D, hh₀eq⟩ := hatt x
  refine ⟨⟨h₀, hh₀D, hh₀eq⟩, ⟨?_, ?_⟩⟩
  · rintro _ ⟨h, hhD, rfl⟩
    exact hlub.1 hhD x
  · intro y hy
    rw [← hh₀eq]
    exact hy (mem_image_of_mem _ hh₀D)

/-- $C(\mathbb{Z}^-, \mathbb{Z}^-)$ is a dcpo (`Order.IsDirectedComplete`). -/
instance instIsDirectedCompleteContinuousMapNonposInt :
    Order.IsDirectedComplete C(NonposInt, NonposInt) where
  exists_isLUB {_} hDne _ :=
    ⟨continuousMapNonposIntSup hDne, (isLUB_continuousMapNonposIntSup hDne).1⟩

/-- $C(\mathbb{Z}^-, \mathbb{Z}^-)$ is a meet-continuous semilattice dcpo
(`Order.IsMeetContinuous`). -/
instance instIsMeetContinuousContinuousMapNonposInt :
    Order.IsMeetContinuous C(NonposInt, NonposInt) := by
  rw [Order.isMeetContinuous_iff_isLUB_inf]
  intro f D g hDne _ hg
  refine ⟨?_, ?_⟩
  · rintro _ ⟨h, hhD, rfl⟩
    exact inf_le_inf_left f (hg.1 hhD)
  · intro w hw z
    obtain ⟨⟨h₀, hh₀D, hh₀z⟩, _⟩ := exists_eval_eq_of_isLUB hDne hg z
    have hw₀ : (f ⊓ h₀) z ≤ w z := hw (mem_image_of_mem (f ⊓ ·) hh₀D) z
    simpa [hh₀z] using hw₀

/-! ### Jung's Theorem (`[Jung89]`): $[\mathbb{Z}^- \to \mathbb{Z}^-]$ Is Not Continuous -/

/-- Step function `jungStep f n : C(NonposInt, NonposInt)` used to prove Jung's theorem:
`jungStep f n x = f x - 1` for `x ≤ n`, and `0` (`⊤`) for `n < x`. -/
def jungStep (f : C(NonposInt, NonposInt)) (n : NonposInt) : C(NonposInt, NonposInt) :=
  NonposInt.ofMonotone
    (fun x ↦ if x ≤ n then (f x).pred else ⊤)
    (fun x y hxy ↦ by
      dsimp
      split_ifs with hxn hyn hyn
      · exact NonposInt.pred_mono (NonposInt.monotone_of_continuousMap f hxy)
      · exact le_top
      · exact absurd (hxy.trans hyn) hxn
      · exact le_rfl)

@[simp]
theorem jungStep_apply_of_le (f : C(NonposInt, NonposInt)) {n x : NonposInt} (h : x ≤ n) :
    jungStep f n x = (f x).pred := by
  change (if x ≤ n then (f x).pred else ⊤) = (f x).pred
  exact ite_eq_left_iff.mpr fun hnot ↦ (hnot h).elim

@[simp]
theorem jungStep_apply_of_lt (f : C(NonposInt, NonposInt)) {n x : NonposInt} (h : n < x) :
    jungStep f n x = ⊤ := by
  change (if x ≤ n then (f x).pred else ⊤) = ⊤
  exact ite_eq_right_iff.mpr fun hle ↦ (not_le_of_gt h hle).elim

/-- As `n` decreases in $\mathbb{Z}^-$, `jungStep f n` increases
(`m ≤ n → jungStep f n ≤ jungStep f m`). -/
theorem jungStep_antitone (f : C(NonposInt, NonposInt)) : Antitone (jungStep f) := by
  intro m n hmn x
  change (if x ≤ n then (f x).pred else ⊤) ≤ (if x ≤ m then (f x).pred else ⊤)
  split_ifs with hxn hxm hxm
  · exact le_rfl
  · exact le_top
  · exact absurd (hxm.trans hmn) hxn
  · exact le_rfl

/-- For every `f : C(NonposInt, NonposInt)`, the family `range (jungStep f)` is a nonempty directed
subset of `C(NonposInt, NonposInt)` with least upper bound `⊤`. -/
theorem isDirected_and_isLUB_range_jungStep (f : C(NonposInt, NonposInt)) :
    (range (jungStep f)).Nonempty ∧
      DirectedOn (· ≤ ·) (range (jungStep f)) ∧
      IsLUB (range (jungStep f)) ⊤ := by
  refine ⟨⟨jungStep f ⊤, mem_range_self ⊤⟩, ?_, ⟨fun _ _ ↦ le_top, fun u hu x ↦ ?_⟩⟩
  · rintro _ ⟨n₁, rfl⟩ _ ⟨n₂, rfl⟩
    refine ⟨jungStep f (min n₁ n₂), mem_range_self _,
      jungStep_antitone f (min_le_left n₁ n₂),
      jungStep_antitone f (min_le_right n₁ n₂)⟩
  · have htop : jungStep f x.pred x = ⊤ := jungStep_apply_of_lt f x.pred_lt_self
    have hle : jungStep f x.pred x ≤ u x := hu (mem_range_self x.pred) x
    rwa [htop] at hle

/-- For every `f : C(NonposInt, NonposInt)` and `n : NonposInt`, `¬ (f ≤ jungStep f n)`. -/
theorem not_le_jungStep (f : C(NonposInt, NonposInt)) (n : NonposInt) :
    ¬ (f ≤ jungStep f n) := by
  intro hle
  have hn : f n ≤ jungStep f n n := hle n
  rw [jungStep_apply_of_le f le_rfl] at hn
  exact not_lt_of_ge hn (f n).pred_lt_self

/-- In $C(\mathbb{Z}^-, \mathbb{Z}^-)$, no element `f` is way-below `⊤`. -/
theorem not_wayBelow_top_continuousMap_nonposInt (f : C(NonposInt, NonposInt)) :
    ¬ Order.WayBelow f ⊤ := by
  intro hwb
  obtain ⟨hDne, hDdir, hDlub⟩ := isDirected_and_isLUB_range_jungStep f
  obtain ⟨_, ⟨n, rfl⟩, hfn⟩ := hwb ⊤ hDne hDdir hDlub le_rfl
  exact not_le_jungStep f n hfn

/-- **Jung's Theorem (`[Jung89]`)**:
The dcpo $[\mathbb{Z}^- \to \mathbb{Z}^-] = C(\mathbb{Z}^-, \mathbb{Z}^-)$ is not a continuous
domain (`¬ Order.IsContinuousPreorder C(NonposInt, NonposInt)`). -/
theorem not_isContinuousPreorder_continuousMap_nonposInt :
    ¬ Order.IsContinuousPreorder C(NonposInt, NonposInt) := by
  intro hcont
  obtain ⟨f, hf⟩ := (Order.isContinuousPreorder_iff.mp hcont).1 (⊤ : C(NonposInt, NonposInt))
  exact not_wayBelow_top_continuousMap_nonposInt f hf

/-! ### Theorem 3.2 (`[Gierz03]`) and Non-$c$-Space / Non-LFC Consequences -/

/-- **Theorem 3.2 (`[Gierz03]`)**:
A meet-continuous dcpo is a continuous dcpo if and only if it is a quasicontinuous dcpo. -/
theorem thm3_2_isContinuousPreorder_iff_isQuasicontinuous_of_isMeetContinuous (P : Type*)
    [PartialOrder P] [Order.IsDirectedComplete P] [Order.IsMeetContinuous P] :
    Order.IsContinuousPreorder P ↔ Order.IsQuasicontinuous P :=
  Order.isContinuousPreorder_iff_isQuasicontinuous_of_isMeetContinuous

/-- Since $[\mathbb{Z}^- \to \mathbb{Z}^-]$ is a meet-continuous semilattice dcpo that is not a
continuous dcpo, by Theorem 3.2 it is not a quasicontinuous dcpo
(Section 3, p. 4: "Notice that $[\mathbb{Z}^- \to \mathbb{Z}^-]$ is a meet continuous semilattice
which is not continuous, hence it is not a quasicontinuous dcpo"). -/
theorem not_isQuasicontinuous_continuousMap_nonposInt :
    ¬ Order.IsQuasicontinuous C(NonposInt, NonposInt) := by
  rw [← thm3_2_isContinuousPreorder_iff_isQuasicontinuous_of_isMeetContinuous
    C(NonposInt, NonposInt)]
  exact not_isContinuousPreorder_continuousMap_nonposInt

/-- In a poset `P` equipped with the Scott topology, if `x ∈ interior (nhdsKer {y})`, then
`Order.WayBelow y x`. -/
private lemma wayBelow_of_mem_interior_nhdsKer_scott {P : Type*} [PartialOrder P] {x y : P}
    (hx : x ∈ @interior P (Topology.scott P univ)
      (@nhdsKer P (Topology.scott P univ) ({y} : Set P))) :
    Order.WayBelow y x := by
  let : TopologicalSpace P := Topology.scott P univ
  have : Topology.IsScott P univ := ⟨rfl⟩
  rw [← Order.setWayBelow_singleton_iff]
  apply Order.SetWayBelow.of_mem_interior_scott
  have hker : @nhdsKer P (Topology.scott P univ) ({y} : Set P) =
      (upperClosure ({y} : Set P) : Set P) := by
    ext z
    rw [mem_nhdsKer_singleton, specializes_iff_mem_closure, Topology.IsScott.closure_singleton,
      mem_Iic, upperClosure_singleton, UpperSet.coe_Ici, mem_Ici]
  rwa [← hker]

/-- Equipped with the Scott topology, $[\mathbb{Z}^- \to \mathbb{Z}^-]$ is not a $c$-space
(Section 3, Proof of Theorem 3.1: "from `[Jung89]` we know that $[\mathbb{Z}^- \to \mathbb{Z}^-]$
is not a continuous domain, hence it is not a $c$-space"). -/
theorem not_isCSpace_scott_continuousMap_nonposInt :
    ¬ @IsCSpace C(NonposInt, NonposInt) (Topology.scott C(NonposInt, NonposInt) univ) := by
  let : TopologicalSpace C(NonposInt, NonposInt) := Topology.scott C(NonposInt, NonposInt) univ
  intro hC
  obtain ⟨y, _, htop_int⟩ :=
    IsCSpace.exists_mem_interior_nhdsKer (X := C(NonposInt, NonposInt)) isOpen_univ
      (mem_univ (⊤ : C(NonposInt, NonposInt)))
  exact not_wayBelow_top_continuousMap_nonposInt y
    (wayBelow_of_mem_interior_nhdsKer_scott htop_int)

/-- Equipped with the Scott topology, $[\mathbb{Z}^- \to \mathbb{Z}^-]$ is not locally finitary
compact. -/
theorem not_isLocallyFinitaryCompact_scott_continuousMap_nonposInt :
    ¬ @IsLocallyFinitaryCompact C(NonposInt, NonposInt)
        (Topology.scott C(NonposInt, NonposInt) univ) := by
  let : TopologicalSpace C(NonposInt, NonposInt) := Topology.scott C(NonposInt, NonposInt) univ
  have : Topology.IsScott C(NonposInt, NonposInt) univ := ⟨rfl⟩
  intro hLFC
  obtain ⟨F, _, hFfin, htop_int⟩ :=
    IsLocallyFinitaryCompact.exists_finite_subset_interior_nhdsKer
      (X := C(NonposInt, NonposInt)) isOpen_univ (mem_univ (⊤ : C(NonposInt, NonposInt)))
  have hker : nhdsKer F = (upperClosure F : Set C(NonposInt, NonposInt)) := by
    ext g
    rw [mem_nhdsKer_iff_specializes, SetLike.mem_coe, mem_upperClosure]
    simp_rw [specializes_iff_mem_closure, Topology.IsScott.closure_singleton, mem_Iic]
  rw [hker] at htop_int
  have hwb : Order.SetWayBelow F {(⊤ : C(NonposInt, NonposInt))} :=
    Order.SetWayBelow.of_mem_interior_scott htop_int
  obtain ⟨f₀, hf₀F, _⟩ := mem_upperClosure.mp (hwb.subset_upperClosure (mem_singleton ⊤))
  have hFne : F.Nonempty := ⟨f₀, hf₀F⟩
  let hFfinset : Finset C(NonposInt, NonposInt) := hFfin.toFinset
  have hFne' : hFfinset.Nonempty := by
    obtain ⟨g, hg⟩ := hFne
    exact ⟨g, hFfin.mem_toFinset.mpr hg⟩
  let f : C(NonposInt, NonposInt) := hFfinset.inf' hFne' id
  have hf_le : ∀ g ∈ F, f ≤ g := fun g hg ↦
    Finset.inf'_le id (hFfin.mem_toFinset.mpr hg)
  have hf_wb : Order.WayBelow f ⊤ := by
    rw [← Order.setWayBelow_singleton_iff]
    refine hwb.mono ?_ subset_upperClosure
    intro g hg
    obtain ⟨k, hkF, hkg⟩ := mem_upperClosure.mp hg
    rw [upperClosure_singleton, UpperSet.coe_Ici, mem_Ici]
    exact (hf_le k hkF).trans hkg
  exact not_wayBelow_top_continuousMap_nonposInt f hf_wb

end Papers.arxiv_2211_12734
