module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Barria, Carlos Martinez-Ranero,
   "Autohomeomorphisms of the finite powers of the double arrow", arXiv:2208.00509,
   https://arxiv.org/abs/2208.00509. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Cardinal.SplitInterval
public import PaperLib.Topology.Homeomorph.Homogeneous
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Separation.GDelta

/-!
# Core Definitions for Autohomeomorphisms of Finite Powers of the Double Arrow

This module defines countable dense homogeneity (`IsCountableDenseHomogeneous`), provides the
paratopological homogeneity lemma (`isTopologicallyHomogeneous_of_continuousAdd`) on top of
`TopologicalSpace.IsTopologicallyHomogeneous`, constructs Alexandroff's double arrow space
$\mathbb{A}$ (`DoubleArrow`) as the closed order-convex interval
$[\langle 0, 1\rangle, \langle 1, 0\rangle]$ inside `TopologicalSpace.SplitInterval` together
with its clopen interval basis and homeomorphisms onto nonempty clopen subintervals, and defines
coordinate-good clopen intervals (`IsGoodOn`, `IsGood`).

## Main declarations

- `Papers.arxiv_2208_00509.isTopologicallyHomogeneous_of_continuousAdd`:
  homogeneity of commutative paratopological groups under
  `TopologicalSpace.IsTopologicallyHomogeneous`.
- `Papers.arxiv_2208_00509.IsCountableDenseHomogeneous`:
  countable dense homogeneity predicate.
- `Papers.arxiv_2208_00509.DoubleArrow`,
  `Papers.arxiv_2208_00509.DoubleArrow.mkLeft`,
  `Papers.arxiv_2208_00509.DoubleArrow.mkRight`,
  `Papers.arxiv_2208_00509.DoubleArrow.clopenInterval`,
  `Papers.arxiv_2208_00509.DoubleArrow.homeomorphClopenInterval`:
  Alexandroff's double arrow space $\mathbb{A} = ((0, 1] \times \{0\}) \cup ([0, 1) \times \{1\})$,
  its clopen interval basis, and homeomorphisms onto nonempty clopen subintervals.
- `Papers.arxiv_2208_00509.IsGoodOn`, `Papers.arxiv_2208_00509.IsGood`:
  $j_0$-good and good clopen intervals for maps $\mathbb{A} \to {}^m\mathbb{A}$.

## Source correspondence

- `main.tex` Section 1 (`line 88`): `TopologicalSpace.IsTopologicallyHomogeneous` (imported from
  `PaperLib.Topology.Homeomorph.Homogeneous`).
- `main.tex` Section 2 (`lines 140–164`): `DoubleArrow`, `IsGoodOn`, `IsGood`.
-/

public section

namespace Papers.arxiv_2208_00509

open Filter Set Topology TopologicalSpace

/-! ### Topological Homogeneity and Countable Dense Homogeneity -/

section Homogeneity

/-- Any additive commutative group with jointly continuous addition (a commutative paratopological
group, such as `TopologicalSpace.SorgenfreyLine`) is topologically homogeneous via right
translations. -/
theorem isTopologicallyHomogeneous_of_continuousAdd (X : Type*) [AddCommGroup X]
    [TopologicalSpace X] [ContinuousAdd X] : IsTopologicallyHomogeneous X where
  exists_homeomorph_apply_eq x y := by
    refine ⟨{
      toFun := fun z ↦ z + (y - x)
      invFun := fun z ↦ z + (x - y)
      left_inv := fun z ↦ by simp [sub_eq_add_neg, add_left_comm]
      right_inv := fun z ↦ by simp [sub_eq_add_neg, add_left_comm]
      continuous_toFun := continuous_id.add continuous_const
      continuous_invFun := continuous_id.add continuous_const
    }, ?_⟩
    simp

/-- A separable topological space $X$ is *countable dense homogeneous* if any two countable dense
subsets of $X$ are mapped onto one another by an autohomeomorphism of $X$. -/
@[expose] def IsCountableDenseHomogeneous (X : Type*) [TopologicalSpace X] : Prop :=
  SeparableSpace X ∧ ∀ D₁ D₂ : Set X,
    D₁.Countable → Dense D₁ → D₂.Countable → Dense D₂ → ∃ h : X ≃ₜ X, h '' D₁ = D₂

lemma isCountableDenseHomogeneous_def (X : Type*) [TopologicalSpace X] :
    IsCountableDenseHomogeneous X = (SeparableSpace X ∧ ∀ D₁ D₂ : Set X,
      D₁.Countable → Dense D₁ → D₂.Countable → Dense D₂ → ∃ h : X ≃ₜ X, h '' D₁ = D₂) := rfl

@[simp, grind =]
lemma isCountableDenseHomogeneous_iff {X : Type*} [TopologicalSpace X] :
    IsCountableDenseHomogeneous X ↔ SeparableSpace X ∧ ∀ D₁ D₂ : Set X,
      D₁.Countable → Dense D₁ → D₂.Countable → Dense D₂ → ∃ h : X ≃ₜ X, h '' D₁ = D₂ := Iff.rfl

end Homogeneity

/-! ### Alexandroff's Double Arrow Space $\mathbb{A}$ -/

section DoubleArrowSpace

/-- Lower endpoint $\langle 0, 1\rangle$ of the double arrow space inside `SplitInterval`. -/
@[expose] noncomputable def doubleArrowBottom : SplitInterval :=
  SplitInterval.mk 0 true

/-- Upper endpoint $\langle 1, 0\rangle$ of the double arrow space inside `SplitInterval`. -/
@[expose] noncomputable def doubleArrowTop : SplitInterval :=
  SplitInterval.mk 1 false

lemma doubleArrowBottom_lt_top : doubleArrowBottom < doubleArrowTop :=
  SplitInterval.lt_iff.mpr (.inl zero_lt_one)

/-- Alexandroff's *double arrow space* $\mathbb{A} = ((0, 1] \times \{0\}) \cup
([0, 1) \times \{1\})$, realized as the closed order-convex interval
$[\langle 0, 1\rangle, \langle 1, 0\rangle]$ inside `TopologicalSpace.SplitInterval`. -/
@[ext]
structure DoubleArrow where
  /-- Underlying point in `TopologicalSpace.SplitInterval`. -/
  toSplitInterval : SplitInterval
  /-- Lower bound $\langle 0, 1\rangle \le p$. -/
  bottom_le : doubleArrowBottom ≤ toSplitInterval
  /-- Upper bound $p \le \langle 1, 0\rangle$. -/
  le_top : toSplitInterval ≤ doubleArrowTop

namespace DoubleArrow

lemma toSplitInterval_injective : Function.Injective toSplitInterval :=
  fun _ _ h ↦ DoubleArrow.ext h

noncomputable instance instLinearOrder : LinearOrder DoubleArrow :=
  LinearOrder.lift' toSplitInterval toSplitInterval_injective

lemma toSplitInterval_le_toSplitInterval {p q : DoubleArrow} :
    p.toSplitInterval ≤ q.toSplitInterval ↔ p ≤ q := Iff.rfl

lemma toSplitInterval_lt_toSplitInterval {p q : DoubleArrow} :
    p.toSplitInterval < q.toSplitInterval ↔ p < q := Iff.rfl

noncomputable instance instTopologicalSpace : TopologicalSpace DoubleArrow :=
  TopologicalSpace.induced toSplitInterval inferInstance

theorem isEmbedding_toSplitInterval : Topology.IsEmbedding toSplitInterval :=
  ⟨⟨rfl⟩, toSplitInterval_injective⟩

theorem range_toSplitInterval :
    Set.range toSplitInterval = Set.Icc doubleArrowBottom doubleArrowTop := by
  ext s
  exact ⟨fun ⟨p, hp⟩ ↦ hp ▸ ⟨p.bottom_le, p.le_top⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨s, h1, h2⟩, rfl⟩⟩

theorem isClosedEmbedding_toSplitInterval : Topology.IsClosedEmbedding toSplitInterval :=
  ⟨isEmbedding_toSplitInterval, range_toSplitInterval ▸ isClosed_Icc⟩

instance instCompactSpace : CompactSpace DoubleArrow :=
  isClosedEmbedding_toSplitInterval.compactSpace

instance instT2Space : T2Space DoubleArrow :=
  isEmbedding_toSplitInterval.t2Space

instance instOrderClosedTopology : OrderClosedTopology DoubleArrow where
  isClosed_le' := by
    have hpre : {p : DoubleArrow × DoubleArrow | p.1 ≤ p.2} =
        (fun p : DoubleArrow × DoubleArrow ↦ (p.1.toSplitInterval, p.2.toSplitInterval)) ⁻¹'
          {q : SplitInterval × SplitInterval | q.1 ≤ q.2} := rfl
    rw [hpre]
    exact isClosed_le (isEmbedding_toSplitInterval.continuous.comp continuous_fst)
      (isEmbedding_toSplitInterval.continuous.comp continuous_snd)

instance instOrderTopology : OrderTopology DoubleArrow where
  topology_eq_generate_intervals := by
    change TopologicalSpace.induced toSplitInterval
      (generateFrom {s | ∃ a : SplitInterval, s = Set.Ioi a ∨ s = Set.Iio a}) =
      generateFrom {s | ∃ a : DoubleArrow, s = Set.Ioi a ∨ s = Set.Iio a}
    rw [induced_generateFrom_eq]
    apply le_antisymm
    · apply le_generateFrom
      intro t ht
      rw [Set.mem_ofPred_eq] at ht
      rcases ht with ⟨q, rfl | rfl⟩
      · exact isOpen_generateFrom_of_mem
          ⟨Set.Ioi q.toSplitInterval, ⟨q.toSplitInterval, Or.inl rfl⟩, rfl⟩
      · exact isOpen_generateFrom_of_mem
          ⟨Set.Iio q.toSplitInterval, ⟨q.toSplitInterval, Or.inr rfl⟩, rfl⟩
    · apply le_generateFrom
      intro t ht
      rw [Set.mem_image] at ht
      rcases ht with ⟨_, ⟨a, rfl | rfl⟩, rfl⟩
      · by_cases ha_bot : a < doubleArrowBottom
        · have heq : toSplitInterval ⁻¹' Set.Ioi a = Set.univ := by
            ext p; exact ⟨fun _ ↦ trivial, fun _ ↦ ha_bot.trans_le p.bottom_le⟩
          rw [heq]; exact @isOpen_univ _ (generateFrom _)
        · push Not at ha_bot
          by_cases ha_top : doubleArrowTop ≤ a
          · have heq : toSplitInterval ⁻¹' Set.Ioi a = ∅ := by
              ext p
              exact ⟨fun h ↦ lt_irrefl doubleArrowTop (ha_top.trans_lt (h.trans_le p.le_top)),
                False.elim⟩
            rw [heq]; exact @isOpen_empty _ (generateFrom _)
          · push Not at ha_top
            let q : DoubleArrow := ⟨a, ha_bot, ha_top.le⟩
            have heq : toSplitInterval ⁻¹' Set.Ioi a = Set.Ioi q := rfl
            rw [heq]
            exact isOpen_generateFrom_of_mem ⟨q, Or.inl rfl⟩
      · by_cases ha_top : doubleArrowTop < a
        · have heq : toSplitInterval ⁻¹' Set.Iio a = Set.univ := by
            ext p; exact ⟨fun _ ↦ trivial, fun _ ↦ p.le_top.trans_lt ha_top⟩
          rw [heq]; exact @isOpen_univ _ (generateFrom _)
        · push Not at ha_top
          by_cases ha_bot : a ≤ doubleArrowBottom
          · have heq : toSplitInterval ⁻¹' Set.Iio a = ∅ := by
              ext p
              exact ⟨fun h ↦ lt_irrefl _ ((h.trans_le ha_bot).trans_le p.bottom_le),
                False.elim⟩
            rw [heq]; exact @isOpen_empty _ (generateFrom _)
          · push Not at ha_bot
            let q : DoubleArrow := ⟨a, ha_bot.le, ha_top⟩
            have heq : toSplitInterval ⁻¹' Set.Iio a = Set.Iio q := rfl
            rw [heq]
            exact isOpen_generateFrom_of_mem ⟨q, Or.inr rfl⟩

/-- Construct a point $\langle t, 0\rangle \in \mathbb{A}_0 = (0, 1] \times \{0\}$. -/
@[expose] noncomputable def mkLeft (t : Set.Ioc (0 : ℝ) 1) : DoubleArrow where
  toSplitInterval := SplitInterval.mk ⟨t.1, t.2.1.le, t.2.2⟩ false
  bottom_le := SplitInterval.le_iff.mpr (.inl (show (0 : ℝ) < t.1 from t.2.1))
  le_top := SplitInterval.le_iff.mpr (by
    rcases lt_or_eq_of_le t.2.2 with hlt | heq
    · exact .inl (show t.1 < (1 : ℝ) from hlt)
    · exact .inr ⟨Subtype.ext heq, le_rfl⟩)

/-- Construct a point $\langle t, 1\rangle \in \mathbb{A}_1 = [0, 1) \times \{1\}$. -/
@[expose] noncomputable def mkRight (t : Set.Ico (0 : ℝ) 1) : DoubleArrow where
  toSplitInterval := SplitInterval.mk ⟨t.1, t.2.1, t.2.2.le⟩ true
  bottom_le := SplitInterval.le_iff.mpr (by
    rcases lt_or_eq_of_le t.2.1 with hlt | heq
    · exact .inl (show (0 : ℝ) < t.1 from hlt)
    · exact .inr ⟨Subtype.ext (show (0 : ℝ) = t.1 from heq), le_rfl⟩)
  le_top := SplitInterval.le_iff.mpr (.inl (show t.1 < (1 : ℝ) from t.2.2))

/-- First-coordinate projection $\pi : \mathbb{A} \to [0, 1]$. -/
@[expose] noncomputable def pi (p : DoubleArrow) : Set.Icc (0 : ℝ) 1 :=
  p.toSplitInterval.coord

/-- Sheet projection $\mathbb{A} \to \mathrm{Bool}$ (`false` for $\mathbb{A}_0$, `true` for
$\mathbb{A}_1$). -/
@[expose] def side (p : DoubleArrow) : Bool :=
  p.toSplitInterval.side

@[simp, grind =] lemma pi_mkLeft (t : Set.Ioc (0 : ℝ) 1) :
    (mkLeft t).pi = ⟨t.1, t.2.1.le, t.2.2⟩ := rfl

@[simp, grind =] lemma side_mkLeft (t : Set.Ioc (0 : ℝ) 1) : (mkLeft t).side = false := rfl

@[simp, grind =] lemma pi_mkRight (t : Set.Ico (0 : ℝ) 1) :
    (mkRight t).pi = ⟨t.1, t.2.1, t.2.2.le⟩ := rfl

@[simp, grind =] lemma side_mkRight (t : Set.Ico (0 : ℝ) 1) : (mkRight t).side = true := rfl

theorem ext_pi_side {p q : DoubleArrow} (h₁ : p.pi = q.pi) (h₂ : p.side = q.side) : p = q :=
  DoubleArrow.ext (SplitInterval.ext h₁ h₂)

@[simp, grind =]
theorem le_iff {p q : DoubleArrow} :
    p ≤ q ↔ p.pi < q.pi ∨ p.pi = q.pi ∧ p.side ≤ q.side :=
  SplitInterval.le_iff

@[simp, grind =]
theorem lt_iff {p q : DoubleArrow} :
    p < q ↔ p.pi < q.pi ∨ p.pi = q.pi ∧ p.side < q.side :=
  SplitInterval.lt_iff

/-- Bottom element $\langle 0, 1\rangle$ of $\mathbb{A}$. -/
@[expose] noncomputable def bot : DoubleArrow :=
  mkRight ⟨0, le_rfl, zero_lt_one⟩

/-- Top element $\langle 1, 0\rangle$ of $\mathbb{A}$. -/
@[expose] noncomputable def top : DoubleArrow :=
  mkLeft ⟨1, zero_lt_one, le_rfl⟩

noncomputable instance instBoundedOrder : BoundedOrder DoubleArrow where
  bot := bot
  top := top
  bot_le p := p.bottom_le
  le_top p := p.le_top

lemma bot_eq_mkRight : (⊥ : DoubleArrow) = mkRight ⟨0, le_rfl, zero_lt_one⟩ := rfl

lemma top_eq_mkLeft : (⊤ : DoubleArrow) = mkLeft ⟨1, zero_lt_one, le_rfl⟩ := rfl

instance instNontrivial : Nontrivial DoubleArrow :=
  ⟨⟨⊥, ⊤, fun h ↦ zero_ne_one (congrArg (fun p : DoubleArrow ↦ (p.pi : ℝ)) h)⟩⟩

/-- Every point $p \in \mathbb{A}$ is either `mkLeft` ($p.\mathrm{side} = \mathrm{false}$, so
$0 < \pi(p)$) or `mkRight` ($p.\mathrm{side} = \mathrm{true}$, so $\pi(p) < 1$). -/
theorem eq_mkLeft_or_mkRight (p : DoubleArrow) :
    (∃ t : Set.Ioc (0 : ℝ) 1, p = mkLeft t) ∨ (∃ t : Set.Ico (0 : ℝ) 1, p = mkRight t) := by
  cases hside : p.side
  · refine Or.inl ⟨⟨p.pi.1, ?_, p.pi.2.2⟩, ext_pi_side rfl hside⟩
    by_contra hle
    have h0 : p.pi = 0 := Subtype.ext (le_antisymm (not_lt.mp hle) p.pi.2.1)
    have hbot : doubleArrowBottom ≤ p.toSplitInterval := p.bottom_le
    rcases SplitInterval.lt_iff.mp (lt_of_le_of_ne hbot (fun h ↦ by
      have : p.side = true := congrArg SplitInterval.side h.symm
      rw [hside] at this; cases this)) with hlt | ⟨_, hs⟩
    · have hlt' : (0 : ℝ) < (p.pi : ℝ) := hlt
      have h0' : (p.pi : ℝ) = 0 := congrArg Subtype.val h0
      linarith
    · change true < p.side at hs
      rw [hside] at hs
      cases hs
  · refine Or.inr ⟨⟨p.pi.1, p.pi.2.1, ?_⟩, ext_pi_side rfl hside⟩
    by_contra hle
    have h1 : p.pi = 1 := Subtype.ext (le_antisymm p.pi.2.2 (not_lt.mp hle))
    have htop : p.toSplitInterval ≤ doubleArrowTop := p.le_top
    rcases SplitInterval.lt_iff.mp (lt_of_le_of_ne htop (fun h ↦ by
      have : p.side = false := congrArg SplitInterval.side h
      rw [hside] at this; cases this)) with hlt | ⟨_, hs⟩
    · have hlt' : (p.pi : ℝ) < (1 : ℝ) := hlt
      have h1' : (p.pi : ℝ) = 1 := congrArg Subtype.val h1
      linarith
    · change p.side < false at hs
      rw [hside] at hs
      cases hs

/-- For every $t \in (0, 1]$, the initial segment $(-\infty, \langle t, 0\rangle]$ is clopen in
$\mathbb{A}$. -/
theorem isClopen_Iic_false (t : Set.Ioc (0 : ℝ) 1) : IsClopen (Set.Iic (mkLeft t)) := by
  have hpre : toSplitInterval ⁻¹'
      Set.Iic (SplitInterval.mk ⟨t.1, t.2.1.le, t.2.2⟩ false) = Set.Iic (mkLeft t) := by
    ext p; rfl
  rw [← hpre]
  exact (SplitInterval.isClopen_Iic_false _).preimage isEmbedding_toSplitInterval.continuous

/-- For every $t \in [0, 1)$, the final segment $[\langle t, 1\rangle, +\infty)$ is clopen in
$\mathbb{A}$. -/
theorem isClopen_Ici_true (t : Set.Ico (0 : ℝ) 1) : IsClopen (Set.Ici (mkRight t)) := by
  have hpre : toSplitInterval ⁻¹'
      Set.Ici (SplitInterval.mk ⟨t.1, t.2.1, t.2.2.le⟩ true) = Set.Ici (mkRight t) := by
    ext p; rfl
  rw [← hpre]
  exact (SplitInterval.isClopen_Ici_true _).preimage isEmbedding_toSplitInterval.continuous

/-- $\mathbb{A}$ is first-countable (`FirstCountableTopology DoubleArrow`). -/
instance instFirstCountableTopology : FirstCountableTopology DoubleArrow where
  nhds_generated_countable p := by
    rcases eq_mkLeft_or_mkRight p with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · let a : ℕ → Set.Ioc (0 : ℝ) 1 := fun n ↦
        ⟨max (t.1 / 2) (t.1 - 1 / ((n + 1 : ℕ) : ℝ)),
          lt_max_of_lt_left (half_pos t.2.1),
          max_le (by linarith [t.2.2]) (by
            have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
            linarith [t.2.2])⟩
      refine ⟨Set.range fun n : ℕ ↦ Set.Ioc (mkLeft (a n)) (mkLeft t), Set.countable_range _, ?_⟩
      apply le_antisymm
      · refine Filter.le_generate_iff.mpr ?_
        rintro _ ⟨n, rfl⟩
        have hlt : mkLeft (a n) < mkLeft t := lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp (by
          change max (t.1 / 2) (t.1 - 1 / ((n + 1 : ℕ) : ℝ)) < t.1
          have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
          exact max_lt (half_lt_self t.2.1) (by linarith))))
        have heq_set : Set.Ioc (mkLeft (a n)) (mkLeft t) =
            Set.Ioi (mkLeft (a n)) ∩ Set.Iic (mkLeft t) := by
          ext z; exact Iff.rfl
        dsimp only
        rw [heq_set]
        exact (isOpen_Ioi.inter (isClopen_Iic_false t).2).mem_nhds
          (show mkLeft (a n) < mkLeft t ∧ mkLeft t ≤ mkLeft t from ⟨hlt, le_rfl⟩)
      · intro U hU
        have hbot : mkLeft t ≠ ⊥ := by
          intro h
          have hs : (mkLeft t).side = (⊥ : DoubleArrow).side := congrArg side h
          rw [side_mkLeft, bot_eq_mkRight, side_mkRight] at hs
          cases hs
        obtain ⟨u, hup, huU⟩ :=
          exists_Ioc_subset_of_mem_nhds hU ⟨⊥, bot_lt_iff_ne_bot.mpr hbot⟩
        have hupi : (u.pi : ℝ) < t.1 := by
          rcases lt_iff.mp hup with hlt | ⟨_, hs⟩
          · exact hlt
          · rw [side_mkLeft] at hs
            cases hsu : u.side <;> rw [hsu] at hs <;> cases hs
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hupi)
        refine Filter.mem_generate_iff.mpr ⟨{Set.Ioc (mkLeft (a n)) (mkLeft t)},
          Set.singleton_subset_iff.mpr ⟨n, rfl⟩, Set.finite_singleton _, fun z hz ↦ ?_⟩
        rw [Set.sInter_singleton] at hz
        refine huU ⟨lt_trans (lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp ?_))) hz.1, hz.2⟩
        change (u.pi : ℝ) < max (t.1 / 2) (t.1 - 1 / ((n + 1 : ℕ) : ℝ))
        refine lt_max_of_lt_right ?_
        push_cast at *
        linarith
    · let b : ℕ → Set.Ico (0 : ℝ) 1 := fun n ↦
        ⟨min ((t.1 + 1) / 2) (t.1 + 1 / ((n + 1 : ℕ) : ℝ)),
          le_min (by linarith [show (0 : ℝ) ≤ t.1 from t.2.1]) (by
            have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
            linarith [show (0 : ℝ) ≤ t.1 from t.2.1]),
          min_lt_iff.mpr (.inl (by
            have ht1 : t.1 < (1 : ℝ) := t.2.2
            linarith))⟩
      refine ⟨Set.range fun n : ℕ ↦ Set.Ico (mkRight t) (mkRight (b n)), Set.countable_range _, ?_⟩
      apply le_antisymm
      · refine Filter.le_generate_iff.mpr ?_
        rintro _ ⟨n, rfl⟩
        have hlt : mkRight t < mkRight (b n) := lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp (by
          change t.1 < min ((t.1 + 1) / 2) (t.1 + 1 / ((n + 1 : ℕ) : ℝ))
          have ht1 : t.1 < (1 : ℝ) := t.2.2
          have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
          exact lt_min (by linarith) (by linarith))))
        have heq_set : Set.Ico (mkRight t) (mkRight (b n)) =
            Set.Ici (mkRight t) ∩ Set.Iio (mkRight (b n)) := by
          ext z; exact Iff.rfl
        dsimp only
        rw [heq_set]
        exact ((isClopen_Ici_true t).2.inter isOpen_Iio).mem_nhds
          (show mkRight t ≤ mkRight t ∧ mkRight t < mkRight (b n) from ⟨le_rfl, hlt⟩)
      · intro U hU
        have htop : mkRight t ≠ ⊤ := by
          intro h
          have hs : (mkRight t).side = (⊤ : DoubleArrow).side := congrArg side h
          rw [side_mkRight, top_eq_mkLeft, side_mkLeft] at hs
          cases hs
        obtain ⟨v, hpv, hvU⟩ :=
          exists_Ico_subset_of_mem_nhds hU ⟨⊤, lt_top_iff_ne_top.mpr htop⟩
        have hpvi : t.1 < (v.pi : ℝ) := by
          rcases lt_iff.mp hpv with hlt | ⟨_, hs⟩
          · exact hlt
          · rw [side_mkRight] at hs
            cases hsv : v.side <;> rw [hsv] at hs <;> cases hs
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hpvi)
        refine Filter.mem_generate_iff.mpr ⟨{Set.Ico (mkRight t) (mkRight (b n))},
          Set.singleton_subset_iff.mpr ⟨n, rfl⟩, Set.finite_singleton _, fun z hz ↦ ?_⟩
        rw [Set.sInter_singleton] at hz
        refine hvU ⟨hz.1, lt_trans hz.2 (lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp ?_)))⟩
        change min ((t.1 + 1) / 2) (t.1 + 1 / ((n + 1 : ℕ) : ℝ)) < (v.pi : ℝ)
        refine min_lt_iff.mpr (.inr ?_)
        push_cast at *
        linarith

/-- The projection $\pi : \mathbb{A} \to [0, 1]$ is continuous. -/
theorem continuous_pi : Continuous pi := by
  have h1 : Continuous (fun p : SplitInterval ↦ p.coord) := by
    refine continuous_iff_continuousAt.mpr fun p ↦ ?_
    rw [continuousAt_iff_ultrafilter]
    intro ℱ hℱ
    have hreal : Tendsto (fun q : SplitInterval ↦ (q.coord : ℝ)) ℱ (𝓝 (p.coord : ℝ)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hlo : ∀ᶠ q : SplitInterval in ℱ, (p.coord : ℝ) - ε < (q.coord : ℝ) := by
        by_cases hp0 : (p.coord : ℝ) - ε < 0
        · exact Eventually.of_forall fun q ↦ hp0.trans_le q.coord.2.1
        · push Not at hp0
          have hp01 : (p.coord : ℝ) - ε ≤ 1 := by linarith [p.coord.2.2]
          let u := SplitInterval.mk ⟨(p.coord : ℝ) - ε, hp0, hp01⟩ true
          have hup : u < p := SplitInterval.lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp (by
            change (p.coord : ℝ) - ε < (p.coord : ℝ)
            linarith)))
          filter_upwards [hℱ (isOpen_Ioi.mem_nhds hup)] with q hq
          rcases SplitInterval.lt_iff.mp hq with hlt | ⟨_, hs⟩
          · exact hlt
          · have hu : u.side = true := rfl
            rw [hu] at hs
            cases hqs : q.side <;> rw [hqs] at hs <;> cases hs
      have hhi : ∀ᶠ q : SplitInterval in ℱ, (q.coord : ℝ) < (p.coord : ℝ) + ε := by
        by_cases hp1 : 1 < (p.coord : ℝ) + ε
        · exact Eventually.of_forall fun q ↦ q.coord.2.2.trans_lt hp1
        · push Not at hp1
          have hp10 : 0 ≤ (p.coord : ℝ) + ε := by linarith [p.coord.2.1]
          let v := SplitInterval.mk ⟨(p.coord : ℝ) + ε, hp10, hp1⟩ false
          have hpv : p < v := SplitInterval.lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp (by
            change (p.coord : ℝ) < (p.coord : ℝ) + ε
            linarith)))
          filter_upwards [hℱ (isOpen_Iio.mem_nhds hpv)] with q hq
          rcases SplitInterval.lt_iff.mp hq with hlt | ⟨_, hs⟩
          · exact hlt
          · have hv : v.side = false := rfl
            rw [hv] at hs
            cases hqs : q.side <;> rw [hqs] at hs <;> cases hs
      filter_upwards [hlo, hhi] with q hq1 hq2
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    exact tendsto_subtype_rng.mpr hreal
  exact h1.comp isEmbedding_toSplitInterval.continuous

/-- Canonical clopen interval $[\langle a, 1\rangle, \langle b, 0\rangle]$ in $\mathbb{A}$ for
$0 \le a < b \le 1$. -/
@[expose] noncomputable def clopenInterval (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Set DoubleArrow :=
  Set.Icc (mkRight ⟨a, ha, hab.trans_le hb⟩) (mkLeft ⟨b, ha.trans_lt hab, hb⟩)

lemma clopenInterval_def (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    clopenInterval a b ha hab hb =
      Set.Icc (mkRight ⟨a, ha, hab.trans_le hb⟩) (mkLeft ⟨b, ha.trans_lt hab, hb⟩) := rfl

theorem mkRight_lt_mkLeft {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    mkRight ⟨a, ha, hab.trans_le hb⟩ < mkLeft ⟨b, ha.trans_lt hab, hb⟩ :=
  lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp hab))

theorem isClopen_clopenInterval {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    IsClopen (clopenInterval a b ha hab hb) := by
  rw [clopenInterval, ← Set.Ici_inter_Iic]
  exact (isClopen_Ici_true _).inter (isClopen_Iic_false _)

theorem nonempty_clopenInterval {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    (clopenInterval a b ha hab hb).Nonempty :=
  ⟨mkRight ⟨a, ha, hab.trans_le hb⟩, Set.left_mem_Icc.mpr (mkRight_lt_mkLeft ha hab hb).le⟩

/-- Every nonempty open subset of $\mathbb{A}$ contains a basic clopen interval
$[\langle a, 1\rangle, \langle b, 0\rangle]$ with rational endpoints $a < b$. -/
theorem exists_rat_clopenInterval_subset {U : Set DoubleArrow} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ (q r : ℚ) (hq : (0 : ℝ) ≤ q) (hqr : (q : ℝ) < r) (hr : (r : ℝ) ≤ 1),
      clopenInterval q r hq hqr hr ⊆ U := by
  obtain ⟨p, hpU⟩ := hne
  rcases eq_mkLeft_or_mkRight p with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · by_cases hbot : mkLeft t = ⊥
    · exfalso
      have : (mkLeft t).side = (⊥ : DoubleArrow).side := congrArg side hbot
      rw [side_mkLeft, bot_eq_mkRight, side_mkRight] at this
      cases this
    · obtain ⟨u, hup, huU⟩ :=
        exists_Ioc_subset_of_mem_nhds (hU.mem_nhds hpU) ⟨⊥, bot_lt_iff_ne_bot.mpr hbot⟩
      have hupi : (u.pi : ℝ) < t.1 := by
        rcases lt_iff.mp hup with hlt | ⟨_, hs⟩
        · exact hlt
        · rw [side_mkLeft] at hs
          cases hsu : u.side <;> rw [hsu] at hs <;> cases hs
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hupi
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (max_lt hq2 (show (0 : ℝ) < t.1 from t.2.1))
      have hr0 : (0 : ℝ) ≤ r := (le_max_right (q : ℝ) (0 : ℝ)).trans hr1.le
      obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn hr2
      have hs1' : (s : ℝ) ≤ 1 := hs2.le.trans t.2.2
      refine ⟨r, s, hr0, hs1, hs1', fun z hz ↦ huU ⟨?_, ?_⟩⟩
      · refine lt_of_lt_of_le (lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp ?_))) hz.1
        change (u.pi : ℝ) < (r : ℝ)
        have hqr : (q : ℝ) < (r : ℝ) := (le_max_left (q : ℝ) (0 : ℝ)).trans_lt hr1
        exact hq1.trans hqr
      · exact hz.2.trans (le_iff.mpr (.inl (Subtype.coe_lt_coe.mp hs2)))
  · by_cases htop : mkRight t = ⊤
    · exfalso
      have : (mkRight t).side = (⊤ : DoubleArrow).side := congrArg side htop
      rw [side_mkRight, top_eq_mkLeft, side_mkLeft] at this
      cases this
    · obtain ⟨v, hpv, hvU⟩ :=
        exists_Ico_subset_of_mem_nhds (hU.mem_nhds hpU) ⟨⊤, lt_top_iff_ne_top.mpr htop⟩
      have hpvi : t.1 < (v.pi : ℝ) := by
        rcases lt_iff.mp hpv with hlt | ⟨_, hs⟩
        · exact hlt
        · rw [side_mkRight] at hs
          cases hsv : v.side <;> rw [hsv] at hs <;> cases hs
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min hpvi (show t.1 < (1 : ℝ) from t.2.2))
      have hq1_lt : (q : ℝ) < 1 := hq2.trans_le (min_le_right (v.pi : ℝ) (1 : ℝ))
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hq1
      have hr0 : (0 : ℝ) ≤ r := t.2.1.trans hr1.le
      refine ⟨r, q, hr0, hr2, hq1_lt.le, fun z hz ↦ hvU ⟨?_, ?_⟩⟩
      · exact ((lt_iff.mpr (.inl (show ((mkRight t).pi : ℝ) <
          ((mkRight ⟨r, hr0, hr2.trans hq1_lt⟩).pi : ℝ) from hr1))).trans_le hz.1).le
      · refine lt_of_le_of_lt hz.2 (lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp ?_)))
        change (q : ℝ) < (v.pi : ℝ)
        exact hq2.trans_le (min_le_left (v.pi : ℝ) (1 : ℝ))

/-- $\mathbb{A}$ is separable (`SeparableSpace DoubleArrow`). -/
instance instSeparableSpace : SeparableSpace DoubleArrow := by
  classical
  let f : ℚ → DoubleArrow := fun q ↦
    if h : (0 : ℝ) < q ∧ (q : ℝ) ≤ 1 then mkLeft ⟨q, h.1, h.2⟩ else ⊤
  refine ⟨⟨Set.range f, Set.countable_range f, ?_⟩⟩
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨q, r, hq, hqr, hr, hsub⟩ := exists_rat_clopenInterval_subset hU hne
  have hrpos : (0 : ℝ) < r := hq.trans_lt hqr
  refine ⟨mkLeft ⟨r, hrpos, hr⟩, hsub (Set.right_mem_Icc.mpr (mkRight_lt_mkLeft hq hqr hr).le),
    ⟨r, ?_⟩⟩
  simp only [f, hrpos, hr, and_self, ↓reduceDIte]

/-- Order isomorphism between any nonempty clopen interval
$[\langle a, 1\rangle, \langle b, 0\rangle]$ ($0 \le a < b \le 1$) and $\mathbb{A}$, given by
affine rescaling $t \mapsto (t - a) / (b - a)$. -/
noncomputable def orderIsoClopenInterval {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    clopenInterval a b ha hab hb ≃o DoubleArrow := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hcoord : ∀ z : clopenInterval a b ha hab hb, a ≤ (z.1.pi : ℝ) ∧ (z.1.pi : ℝ) ≤ b := by
    intro z
    refine ⟨?_, ?_⟩
    · rcases le_iff.mp z.2.1 with hlt | ⟨heq, _⟩
      · exact le_of_lt hlt
      · have hval : a = (z.1.pi : ℝ) := congrArg Subtype.val heq
        exact hval.le
    · rcases le_iff.mp z.2.2 with hlt | ⟨heq, _⟩
      · exact le_of_lt hlt
      · have hval : (z.1.pi : ℝ) = b := congrArg Subtype.val heq
        exact hval.le
  let fwdSplit : clopenInterval a b ha hab hb → SplitInterval := fun z ↦
    SplitInterval.mk ⟨((z.1.pi : ℝ) - a) / (b - a),
      div_nonneg (sub_nonneg.mpr (hcoord z).1) hba.le,
      (div_le_one hba).mpr (sub_le_sub_right (hcoord z).2 a)⟩ z.1.side
  have hfwd_bot : ∀ z, doubleArrowBottom ≤ fwdSplit z := by
    intro z
    rw [doubleArrowBottom, SplitInterval.le_iff]
    rcases lt_or_eq_of_le (hcoord z).1 with hlt | heq
    · exact .inl (Subtype.coe_lt_coe.mp (div_pos (sub_pos.mpr hlt) hba))
    · refine .inr ⟨Subtype.ext (by
        change (0 : ℝ) = ((z.1.pi : ℝ) - a) / (b - a)
        rw [← heq]; ring), ?_⟩
      rcases le_iff.mp z.2.1 with h1 | ⟨_, hs⟩
      · exfalso
        have h1' : a < (z.1.pi : ℝ) := h1
        linarith
      · exact hs
  have hfwd_top : ∀ z, fwdSplit z ≤ doubleArrowTop := by
    intro z
    rw [doubleArrowTop, SplitInterval.le_iff]
    rcases lt_or_eq_of_le (hcoord z).2 with hlt | heq
    · exact .inl (Subtype.coe_lt_coe.mp ((div_lt_one hba).mpr (sub_lt_sub_right hlt a)))
    · refine .inr ⟨Subtype.ext (by
        change ((z.1.pi : ℝ) - a) / (b - a) = (1 : ℝ)
        rw [heq, div_self hba.ne']), ?_⟩
      rcases le_iff.mp z.2.2 with h1 | ⟨_, hs⟩
      · exfalso
        have h1' : (z.1.pi : ℝ) < b := h1
        linarith
      · exact hs
  let invDA : DoubleArrow → DoubleArrow := fun w ↦
    { toSplitInterval := SplitInterval.mk ⟨a + (w.pi : ℝ) * (b - a),
        by nlinarith [w.pi.2.1], by nlinarith [w.pi.2.2]⟩ w.side
      bottom_le := SplitInterval.le_iff.mpr (by
        have hnonneg : 0 ≤ a + (w.pi : ℝ) * (b - a) := by nlinarith [w.pi.2.1]
        rcases lt_or_eq_of_le hnonneg with hlt | heq
        · exact .inl (Subtype.coe_lt_coe.mp (show (0 : ℝ) < a + (w.pi : ℝ) * (b - a) from hlt))
        · refine .inr ⟨Subtype.ext heq, ?_⟩
          have hw0 : (w.pi : ℝ) = 0 := by
            have hprod : (w.pi : ℝ) * (b - a) = 0 := by nlinarith [w.pi.2.1]
            exact (mul_eq_zero.mp hprod).resolve_right hba.ne'
          have hbot_si : doubleArrowBottom ≤ w.toSplitInterval := w.bottom_le
          rcases SplitInterval.le_iff.mp hbot_si with h1 | ⟨_, hs⟩
          · exfalso
            have h1' : (0 : ℝ) < (w.pi : ℝ) := h1
            linarith
          · exact hs)
      le_top := SplitInterval.le_iff.mpr (by
        have hle1 : a + (w.pi : ℝ) * (b - a) ≤ 1 := by nlinarith [w.pi.2.2]
        rcases lt_or_eq_of_le hle1 with hlt | heq
        · exact .inl (Subtype.coe_lt_coe.mp (show a + (w.pi : ℝ) * (b - a) < (1 : ℝ) from hlt))
        · refine .inr ⟨Subtype.ext heq, ?_⟩
          have hw1 : (w.pi : ℝ) = 1 := by
            have hprod : (1 - (w.pi : ℝ)) * (b - a) = 0 := by nlinarith [w.pi.2.2]
            linarith [(mul_eq_zero.mp hprod).resolve_right hba.ne']
          have htop_si : w.toSplitInterval ≤ doubleArrowTop := w.le_top
          rcases SplitInterval.le_iff.mp htop_si with h1 | ⟨_, hs⟩
          · exfalso
            have h1' : (w.pi : ℝ) < (1 : ℝ) := h1
            linarith
          · exact hs) }
  have hinv_mem : ∀ w : DoubleArrow, invDA w ∈ clopenInterval a b ha hab hb := by
    intro w
    refine ⟨le_iff.mpr ?_, le_iff.mpr ?_⟩
    · rcases lt_or_eq_of_le w.pi.2.1 with hlt | heq
      · refine .inl (Subtype.coe_lt_coe.mp ?_)
        change a < a + (w.pi : ℝ) * (b - a)
        nlinarith
      · refine .inr ⟨Subtype.ext (by
          change a = a + (w.pi : ℝ) * (b - a)
          rw [← heq]; ring), ?_⟩
        have hbot_si : doubleArrowBottom ≤ w.toSplitInterval := w.bottom_le
        rcases SplitInterval.le_iff.mp hbot_si with h1 | ⟨_, hs⟩
        · exfalso
          have h1' : (0 : ℝ) < (w.pi : ℝ) := h1
          linarith
        · exact hs
    · rcases lt_or_eq_of_le w.pi.2.2 with hlt | heq
      · refine .inl (Subtype.coe_lt_coe.mp ?_)
        change a + (w.pi : ℝ) * (b - a) < b
        nlinarith
      · refine .inr ⟨Subtype.ext (by
          change a + (w.pi : ℝ) * (b - a) = b
          rw [heq]; ring), ?_⟩
        have htop_si : w.toSplitInterval ≤ doubleArrowTop := w.le_top
        rcases SplitInterval.le_iff.mp htop_si with h1 | ⟨_, hs⟩
        · exfalso
          have h1' : (w.pi : ℝ) < (1 : ℝ) := h1
          linarith
        · exact hs
  refine {
    toFun := fun z ↦ ⟨fwdSplit z, hfwd_bot z, hfwd_top z⟩
    invFun := fun w ↦ ⟨invDA w, hinv_mem w⟩
    left_inv := fun z ↦ by
      ext
      · change a + (((z.1.pi : ℝ) - a) / (b - a)) * (b - a) = (z.1.pi : ℝ)
        rw [div_mul_cancel₀ _ hba.ne']
        ring
      · rfl
    right_inv := fun w ↦ by
      ext
      · change (a + (w.pi : ℝ) * (b - a) - a) / (b - a) = (w.pi : ℝ)
        rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hba.ne']
      · rfl
    map_rel_iff' := fun {z₁ z₂} ↦ by
      change (⟨fwdSplit z₁, hfwd_bot z₁, hfwd_top z₁⟩ : DoubleArrow) ≤
        ⟨fwdSplit z₂, hfwd_bot z₂, hfwd_top z₂⟩ ↔ z₁ ≤ z₂
      rw [le_iff, ← Subtype.coe_le_coe, le_iff]
      simp only [pi, fwdSplit, SplitInterval.coord_mk, side, SplitInterval.side_mk,
        Subtype.mk_lt_mk, Subtype.coe_lt_coe, Subtype.ext_iff,
        div_lt_div_iff_of_pos_right hba, sub_lt_sub_iff_right, div_left_inj₀ hba.ne', sub_left_inj]
  }

/-- Homeomorphism between any nonempty clopen interval $[\langle a, 1\rangle, \langle b, 0\rangle]$
($0 \le a < b \le 1$) and $\mathbb{A}$. -/
noncomputable def homeomorphClopenInterval {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    clopenInterval a b ha hab hb ≃ₜ DoubleArrow := by
  let e := orderIsoClopenInterval ha hab hb
  have hcont_inv_val : Continuous (fun w : DoubleArrow ↦ (e.symm w).1) := by
    rw [OrderTopology.continuous_iff]
    intro u
    refine ⟨?_, ?_⟩
    · by_cases hlo : u < mkRight ⟨a, ha, hab.trans_le hb⟩
      · have hpre : (fun w ↦ (e.symm w).1) ⁻¹' Set.Ioi u = Set.univ := by
          ext w; exact ⟨fun _ ↦ trivial, fun _ ↦ hlo.trans_le (e.symm w).2.1⟩
        rw [hpre]; exact isOpen_univ
      · push Not at hlo
        by_cases hhi : mkLeft ⟨b, ha.trans_lt hab, hb⟩ ≤ u
        · have hpre : (fun w ↦ (e.symm w).1) ⁻¹' Set.Ioi u = ∅ := by
            ext w
            refine ⟨fun h ↦ lt_irrefl _ (hhi.trans_lt (lt_of_lt_of_le h ?_)), False.elim⟩
            exact (e.symm w).2.2
          rw [hpre]; exact isOpen_empty
        · push Not at hhi
          let z : clopenInterval a b ha hab hb := ⟨u, hlo, hhi.le⟩
          have hpre : (fun w ↦ (e.symm w).1) ⁻¹' Set.Ioi u = Set.Ioi (e z) := by
            ext w
            simp only [Set.mem_preimage, Set.mem_Ioi]
            exact ⟨fun h ↦ by have h1 := e.lt_iff_lt.mpr (show z < e.symm w from h); simpa using h1,
              fun h ↦ by rw [← e.apply_symm_apply w] at h; exact e.lt_iff_lt.mp h⟩
          rw [hpre]; exact isOpen_Ioi
    · by_cases hhi : mkLeft ⟨b, ha.trans_lt hab, hb⟩ < u
      · have hpre : (fun w ↦ (e.symm w).1) ⁻¹' Set.Iio u = Set.univ := by
          ext w; exact ⟨fun _ ↦ trivial, fun _ ↦ (e.symm w).2.2.trans_lt hhi⟩
        rw [hpre]; exact isOpen_univ
      · push Not at hhi
        by_cases hlo : u ≤ mkRight ⟨a, ha, hab.trans_le hb⟩
        · have hpre : (fun w ↦ (e.symm w).1) ⁻¹' Set.Iio u = ∅ := by
            ext w
            exact ⟨fun h ↦ lt_irrefl u (lt_of_le_of_lt (hlo.trans (e.symm w).2.1) h), False.elim⟩
          rw [hpre]; exact isOpen_empty
        · push Not at hlo
          let z : clopenInterval a b ha hab hb := ⟨u, hlo.le, hhi⟩
          have hpre : (fun w ↦ (e.symm w).1) ⁻¹' Set.Iio u = Set.Iio (e z) := by
            ext w
            simp only [Set.mem_preimage, Set.mem_Iio]
            change (e.symm w).1 < z.1 ↔ w < e z
            exact e.symm_apply_lt
          rw [hpre]; exact isOpen_Iio
  refine {
    toEquiv := e.toEquiv
    continuous_toFun := ?_
    continuous_invFun := hcont_inv_val.subtype_mk _
  }
  rw [OrderTopology.continuous_iff]
  intro w
  refine ⟨?_, ?_⟩
  · have hpre : e.toFun ⁻¹' Set.Ioi w = Subtype.val ⁻¹' Set.Ioi (e.symm w).1 := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Ioi, OrderIso.toFun_eq_coe, ← e.symm_apply_lt]
      rfl
    rw [hpre]
    exact isOpen_Ioi.preimage continuous_subtype_val
  · have hpre : e.toFun ⁻¹' Set.Iio w = Subtype.val ⁻¹' Set.Iio (e.symm w).1 := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Iio, OrderIso.toFun_eq_coe, ← e.lt_symm_apply]
      rfl
    rw [hpre]
    exact isOpen_Iio.preimage continuous_subtype_val

end DoubleArrow

end DoubleArrowSpace

/-! ### Coordinate-Good Clopen Intervals (`Definition 2.3`, `Remark 2.4`) -/

section GoodIntervals

/-- A subset $J \subseteq \mathbb{A}$ is *$j_0$-good* for $h : \mathbb{A} \to {}^m\mathbb{A}$ if
$h_{j_0}|_J$ is strictly monotone (strictly increasing or strictly decreasing) and $h_j|_J$ is
constant for every $j \neq j_0$. -/
def IsGoodOn {m : ℕ} (J : Set DoubleArrow) (h : DoubleArrow → (Fin m → DoubleArrow))
    (j₀ : Fin m) : Prop :=
  (StrictMonoOn (fun x ↦ h x j₀) J ∨ StrictAntiOn (fun x ↦ h x j₀) J) ∧
    ∀ j : Fin m, j ≠ j₀ → ∃ c : DoubleArrow, ∀ x ∈ J, h x j = c

/-- A subset $J \subseteq \mathbb{A}$ is *good* for $h : \mathbb{A} \to {}^m\mathbb{A}$ if it is
$j_0$-good for some $j_0 \in \mathrm{Fin}\,m$. -/
def IsGood {m : ℕ} (J : Set DoubleArrow) (h : DoubleArrow → (Fin m → DoubleArrow)) : Prop :=
  ∃ j₀ : Fin m, IsGoodOn J h j₀

lemma isGoodOn_iff {m : ℕ} {J : Set DoubleArrow} {h : DoubleArrow → (Fin m → DoubleArrow)}
    {j₀ : Fin m} :
    IsGoodOn J h j₀ ↔
      (StrictMonoOn (fun x ↦ h x j₀) J ∨ StrictAntiOn (fun x ↦ h x j₀) J) ∧
        ∀ j : Fin m, j ≠ j₀ → ∃ c : DoubleArrow, ∀ x ∈ J, h x j = c := by rfl

lemma isGood_def {m : ℕ} (J : Set DoubleArrow) (h : DoubleArrow → (Fin m → DoubleArrow)) :
    IsGood J h = ∃ j₀ : Fin m, IsGoodOn J h j₀ := by rfl

@[simp, grind =]
lemma isGood_iff {m : ℕ} {J : Set DoubleArrow} {h : DoubleArrow → (Fin m → DoubleArrow)} :
    IsGood J h ↔ ∃ j₀ : Fin m, IsGoodOn J h j₀ := by rfl

/-- Remark 2.4: $J$ is $j_0$-good for $h$ if and only if $h|_{j_0}$ is strictly monotone on $J$ and
$h$ sends $J$ into a line parallel to the $j_0$-th coordinate axis. -/
theorem isGoodOn_iff_line {m : ℕ} {J : Set DoubleArrow} {h : DoubleArrow → (Fin m → DoubleArrow)}
    {j₀ : Fin m} :
    IsGoodOn J h j₀ ↔
      (StrictMonoOn (fun x ↦ h x j₀) J ∨ StrictAntiOn (fun x ↦ h x j₀) J) ∧
        ∃ a : Fin m → DoubleArrow, h '' J ⊆ {y : Fin m → DoubleArrow | ∀ j ≠ j₀, y j = a j} := by
  constructor
  · rintro ⟨hmono, hconst⟩
    refine ⟨hmono, ?_⟩
    choose c hc using fun j : {j : Fin m // j ≠ j₀} ↦ hconst j.1 j.2
    refine ⟨fun j ↦ if hj : j = j₀ then ⊥ else c ⟨j, hj⟩, ?_⟩
    rintro _ ⟨x, hxJ, rfl⟩ j hj
    simp only [hj, ↓reduceDIte]
    exact hc ⟨j, hj⟩ x hxJ
  · rintro ⟨hmono, a, hline⟩
    refine ⟨hmono, fun j hj ↦ ⟨a j, fun x hxJ ↦ hline (mem_image_of_mem h hxJ) j hj⟩⟩

end GoodIntervals

end Papers.arxiv_2208_00509
