module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sławomir Solecki, "Finite Ramsey Theory
   through Category Theory", arXiv:2205.10446, https://arxiv.org/abs/2205.10446. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.FunLike.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Cover
public import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Minimal

/-!
# Ordered Trees and Height-Preserving Embeddings

Order-theoretic foundations (`arXiv:2205.10446v1`, Section 4.4) for finite ordered trees,
height-preserving embeddings, truncation, and leaf extensions, proved under standard Lean axioms.

## Main declarations
* `IsTreePoset`, `treeMeet`, `treeStep`, `nodeHeight`, `treeHeight`, `treeBranching`.
* `OrderedTree`, `lexLe`, `HeightPreservingEmbedding`, `OrderedTreeIso`.
* `FinOrderedTree`, `FinTreeHom`, `FinOrderedTree.truncate`, `FinOrderedTree.extendTopLayer`.

## Source correspondence
* Section 4.4 (`main.tex:1478–1601`): finite trees, ordered trees, `≤_T`, embeddings, `𝒯`, `∂*`.
-/
@[expose] public section
namespace Papers.arxiv_2205_10446
universe u₁ u₂ u₃
/-! ### Polymorphic Tree Posets -/
/-- Finite non-empty poset with common predecessors and linearly ordered principal ideals. -/
class IsTreePoset (α : Type u₁) [PartialOrder α] : Prop where
  finite : Finite α
  nonempty : Nonempty α
  exists_common_pred : ∀ v w : α, ∃ u : α, u ≤ v ∧ u ≤ w
  pred_total : ∀ {v u₁ u₂ : α}, u₁ ≤ v → u₂ ≤ v → u₁ ≤ u₂ ∨ u₂ ≤ u₁
attribute [local instance] IsTreePoset.finite IsTreePoset.nonempty
section BasicPoset
variable {α : Type u₁} [PartialOrder α]
private theorem exists_greatest_of_chain [Finite α] {P : α → Prop} (hne : ∃ x, P x) (htot : ∀ ⦃x y⦄,
    P x → P y → x ≤ y ∨ y ≤ x) : ∃ m, P m ∧ ∀ z, P z → z ≤ m := by
  obtain ⟨m, hm, hmax⟩ := exists_maximal_of_wellFoundedGT P hne; exact ⟨m, hm, fun z hz => (htot hz
    hm).elim _root_.id (hmax hz)⟩
private theorem exists_least_of_chain [Finite α] {P : α → Prop} (hne : ∃ x, P x) (htot : ∀ ⦃x y⦄, P
  x → P y → x ≤ y ∨ y ≤ x) : ∃ m, P m ∧ ∀ z, P z → m ≤ z := @exists_greatest_of_chain αᵒᵈ _ _ P hne
  fun _ _ hx hy => (htot hx hy).symm
/-- Maximal element (leaf) in a tree partial order. -/
def IsTreeLeaf (v : α) : Prop := IsMax v
theorem isTreeLeaf_def (v : α) : IsTreeLeaf v = IsMax v := rfl
@[simp, grind =] theorem isTreeLeaf_iff {v : α} : IsTreeLeaf v ↔ ∀ ⦃w : α⦄, v ≤ w → w = v := ⟨fun h
  _ hvw => le_antisymm (h hvw) hvw, fun h _ hvw => (h hvw).le⟩
/-- Immediate successors `\mathrm{im}_T(v)` of `v` in a partial order. -/
def immSucc (v : α) : Set α := { w : α | v ⋖ w }
theorem immSucc_def (v : α) : immSucc v = { w : α | v ⋖ w } := rfl
@[simp, grind =] theorem mem_immSucc_iff {v w : α} : w ∈ immSucc v ↔ v ⋖ w := Iff.rfl
/-- Height `\mathrm{ht}_T(v)` of a node `v`, defined as `(Set.Iic v).ncard`. -/
noncomputable def nodeHeight (v : α) : ℕ := (Set.Iic v).ncard
theorem nodeHeight_def (v : α) : nodeHeight v = (Set.Iic v).ncard := rfl
end BasicPoset
theorem exists_bot_of_isTreePoset (α : Type u₁) [PartialOrder α] [IsTreePoset α] : ∃ r : α, ∀ v : α,
    r ≤ v := by obtain ⟨r, -, hmin⟩ := exists_minimal_of_wellFoundedLT (fun _ : α => True)
                  ⟨Classical.arbitrary α, trivial⟩
                exact ⟨r, fun v => let ⟨u, hur, huv⟩ := IsTreePoset.exists_common_pred r v
                  (hmin trivial hur).trans huv⟩
/-- Height `\mathrm{ht}(T)` of a tree poset: maximum node height in `T`. -/
noncomputable def treeHeight (α : Type u₁) [PartialOrder α] : ℕ :=
  sSup (Set.range (nodeHeight (α := α)))
theorem treeHeight_def (α : Type u₁) [PartialOrder α] :
    treeHeight α = sSup (Set.range (nodeHeight (α := α))) := rfl
theorem exists_nodeHeight_eq_treeHeight (α : Type u₁) [PartialOrder α] [IsTreePoset α] : ∃ v : α,
  nodeHeight v = treeHeight α := Set.mem_range.mp <| Nat.sSup_mem (Set.range_nonempty _)
  (Set.toFinite _).bddAbove
/-- Branching `\mathrm{br}(T)` of a tree poset: `\sup_{v} |\mathrm{im}_T(v)|`. -/
noncomputable def treeBranching (α : Type u₁) [PartialOrder α] : ℕ :=
  sSup (Set.range fun v : α => (immSucc v).ncard)
theorem treeBranching_def (α : Type u₁) [PartialOrder α] :
    treeBranching α = sSup (Set.range fun v : α => (immSucc v).ncard) := rfl
theorem exists_ncard_immSucc_eq_treeBranching (α : Type u₁) [PartialOrder α] [IsTreePoset α] : ∃ v :
  α, (immSucc v).ncard = treeBranching α := Set.mem_range.mp <| Nat.sSup_mem (Set.range_nonempty _)
  (Set.toFinite _).bddAbove
section TreePoset
variable {α : Type u₁} [PartialOrder α] [IsTreePoset α] {u v w : α}
theorem exists_max_common_pred (v w : α) : ∃ u : α, (u ≤ v ∧ u ≤ w) ∧ ∀ z : α, z ≤ v ∧ z ≤ w → z ≤ u
  := exists_greatest_of_chain (IsTreePoset.exists_common_pred v w) fun _ _ h₁ h₂ =>
  IsTreePoset.pred_total h₁.1 h₂.1
/-- Binary tree meet `v ∧_T w`: unique largest common predecessor of `v` and `w`. -/
noncomputable def treeMeet (v w : α) : α := Classical.choose (exists_max_common_pred v w)
theorem treeMeet_le_left (v w : α) : treeMeet v w ≤ v := (Classical.choose_spec
  (exists_max_common_pred v w)).1.1
theorem treeMeet_le_right (v w : α) : treeMeet v w ≤ w := (Classical.choose_spec
  (exists_max_common_pred v w)).1.2
@[simp, grind =] theorem le_treeMeet_iff : u ≤ treeMeet v w ↔ u ≤ v ∧ u ≤ w := ⟨fun h => ⟨h.trans
  (treeMeet_le_left v w), h.trans (treeMeet_le_right v w)⟩, (Classical.choose_spec
  (exists_max_common_pred v w)).2 u⟩
theorem treeMeet_comm (v w : α) : treeMeet v w = treeMeet w v := le_antisymm (le_treeMeet_iff.mpr
  ⟨treeMeet_le_right v w, treeMeet_le_left v w⟩) (le_treeMeet_iff.mpr ⟨treeMeet_le_right w v,
  treeMeet_le_left w v⟩)
theorem treeMeet_assoc (u v w : α) : treeMeet (treeMeet u v) w = treeMeet u (treeMeet v w) :=
  le_antisymm (le_treeMeet_iff.mpr ⟨(treeMeet_le_left _ _).trans (treeMeet_le_left u v),
  le_treeMeet_iff.mpr ⟨(treeMeet_le_left _ _).trans (treeMeet_le_right u v), treeMeet_le_right _
  _⟩⟩) (le_treeMeet_iff.mpr ⟨le_treeMeet_iff.mpr ⟨treeMeet_le_left _ _, (treeMeet_le_right _
  _).trans (treeMeet_le_left v w)⟩, (treeMeet_le_right _ _).trans (treeMeet_le_right v w)⟩)
@[simp, grind =] theorem treeMeet_self (v : α) : treeMeet v v = v := le_antisymm (treeMeet_le_left v
  v) (le_treeMeet_iff.mpr ⟨le_rfl, le_rfl⟩)
@[simp] theorem treeMeet_eq_left_iff : treeMeet v w = v ↔ v ≤ w := ⟨fun h => h ▸ treeMeet_le_right v
  w, fun h => le_antisymm (treeMeet_le_left v w) (le_treeMeet_iff.mpr ⟨le_rfl, h⟩)⟩
@[simp] theorem treeMeet_eq_right_iff : treeMeet v w = w ↔ w ≤ v := by
  rw [treeMeet_comm, treeMeet_eq_left_iff]
theorem treeMeet_lt_left_of_not_le (h : ¬ v ≤ w) : treeMeet v w < v := lt_of_le_of_ne
  (treeMeet_le_left v w) (mt treeMeet_eq_left_iff.mp h)
theorem treeMeet_lt_right_of_not_le (h : ¬ w ≤ v) : treeMeet v w < w := lt_of_le_of_ne
  (treeMeet_le_right v w) (mt treeMeet_eq_right_iff.mp h)
private theorem treeMeet_eq_of_lt (h : treeMeet u v < treeMeet v w) : treeMeet u v = treeMeet u w :=
  le_antisymm (le_treeMeet_iff.mpr ⟨treeMeet_le_left u v, h.le.trans (treeMeet_le_right v w)⟩)
  ((IsTreePoset.pred_total (treeMeet_le_right u w) (treeMeet_le_right v w)).elim (fun h₁ =>
  le_treeMeet_iff.mpr ⟨treeMeet_le_left u w, h₁.trans (treeMeet_le_left v w)⟩) fun h₂ => absurd
  (le_treeMeet_iff.mpr ⟨h₂.trans (treeMeet_le_left u w), treeMeet_le_left v w⟩) (not_le_of_gt h))
theorem exists_covBy_le (hvu : v < u) : ∃ w : α, v ⋖ w ∧ w ≤ u := by
  obtain ⟨w, ⟨hvw, hwu⟩, hmin⟩ := exists_least_of_chain (P := fun w => v < w ∧ w ≤ u) ⟨u, hvu,
    le_rfl⟩ fun _ _ h₁ h₂ => IsTreePoset.pred_total h₁.2 h₂.2
  exact ⟨w, ⟨hvw, fun z hvz hzw => not_le_of_gt hzw (hmin z ⟨hvz, hzw.le.trans hwu⟩)⟩, hwu⟩
/-- Unique immediate successor `w` of `v` satisfying `w ≤ u` when `v < u`. -/
noncomputable def treeStep (v u : α) (hvu : v < u) : α := Classical.choose (exists_covBy_le hvu)
theorem treeStep_covBy (v u : α) (hvu : v < u) : v ⋖ treeStep v u hvu := (Classical.choose_spec
  (exists_covBy_le hvu)).1
theorem treeStep_le (v u : α) (hvu : v < u) : treeStep v u hvu ≤ u := (Classical.choose_spec
  (exists_covBy_le hvu)).2
theorem treeStep_congr {v₁ v₂ u₁ u₂ : α} (hv : v₁ = v₂) (hu : u₁ = u₂) (h₁ : v₁ < u₁) (h₂ : v₂ < u₂)
  : treeStep v₁ u₁ h₁ = treeStep v₂ u₂ h₂ := by subst hv; subst hu; rfl
theorem treeStep_unique (hvu : v < u) (hc : v ⋖ w) (hwu : w ≤ u) : w = treeStep v u hvu :=
  let hs := treeStep_covBy v u hvu;
  (IsTreePoset.pred_total hwu (treeStep_le v u hvu)).elim (fun hws => eq_of_le_of_not_lt hws fun hlt
    => hs.2 hc.lt hlt) fun hsw => (eq_of_le_of_not_lt hsw fun hlt => hc.2 hs.lt hlt).symm
theorem existsUnique_covBy_le (hvu : v < u) : ∃! w : α, v ⋖ w ∧ w ≤ u := ⟨treeStep v u hvu,
  ⟨treeStep_covBy v u hvu, treeStep_le v u hvu⟩, fun _ hw => treeStep_unique hvu hw.1 hw.2⟩
@[simp, grind =] theorem treeStep_self_of_covBy (hc : v ⋖ w) : treeStep v w hc.lt = w :=
  (treeStep_unique hc.lt hc le_rfl).symm
theorem treeStep_eq_of_le {u₁ u₂ : α} (h₁ : v < u₁) (h₂ : v < u₂) (hu : u₁ ≤ u₂) : treeStep v u₁ h₁
  = treeStep v u₂ h₂ := treeStep_unique h₂ (treeStep_covBy v u₁ h₁) ((treeStep_le v u₁ h₁).trans hu)
theorem treeStep_treeMeet_ne (hvw : ¬ v ≤ w) (hwv : ¬ w ≤ v) : treeStep (treeMeet v w) v
  (treeMeet_lt_left_of_not_le hvw) ≠ treeStep (treeMeet v w) w (treeMeet_lt_right_of_not_le hwv) :=
  fun heq => not_le_of_gt (treeStep_covBy (treeMeet v w) v (treeMeet_lt_left_of_not_le hvw)).lt <|
  le_treeMeet_iff.mpr ⟨treeStep_le (treeMeet v w) v (treeMeet_lt_left_of_not_le hvw), heq ▸
  treeStep_le (treeMeet v w) w (treeMeet_lt_right_of_not_le hwv)⟩
/-- Bundled immediate-successor version of `treeStep`. -/
noncomputable def treeStepSub (v u : α) (hvu : v < u) : { w : α // v ⋖ w } := ⟨treeStep v u hvu,
  treeStep_covBy v u hvu⟩
theorem covBy_left_unique {p₁ p₂ w : α} (h₁ : p₁ ⋖ w) (h₂ : p₂ ⋖ w) : p₁ = p₂ :=
  (IsTreePoset.pred_total h₁.le h₂.le).elim (fun hle => eq_of_le_of_not_lt hle fun hlt => h₁.2 hlt
  h₂.lt) fun hle => (eq_of_le_of_not_lt hle fun hlt => h₂.2 hlt h₁.lt).symm
theorem le_of_lt_of_covBy {u p w : α} (huw : u < w) (hpw : p ⋖ w) : u ≤ p := (IsTreePoset.pred_total
  huw.le hpw.le).elim _root_.id fun hpu => (eq_or_lt_of_le hpu).elim (fun h => h.ge) fun hlt =>
  absurd huw (hpw.2 hlt)
theorem one_le_nodeHeight (v : α) : 1 ≤ nodeHeight v := (Set.ncard_pos (Set.toFinite _)).mpr ⟨v,
  le_rfl⟩
theorem nodeHeight_mono (huv : u ≤ v) : nodeHeight u ≤ nodeHeight v := Set.ncard_le_ncard
  (Set.Iic_subset_Iic.mpr huv) (Set.toFinite _)
theorem nodeHeight_strictMono (huv : u < v) : nodeHeight u < nodeHeight v := Set.ncard_lt_ncard
  (Set.Iic_ssubset_Iic.mpr huv) (Set.toFinite _)
theorem eq_of_le_of_nodeHeight_eq (huv : u ≤ v) (hht : nodeHeight u = nodeHeight v) : u = v :=
  eq_of_le_of_not_lt huv fun hlt => ne_of_lt (nodeHeight_strictMono hlt) hht
theorem covBy_iff_lt_and_nodeHeight_eq : v ⋖ w ↔ v < w ∧ nodeHeight w = nodeHeight v + 1 := by
  refine ⟨fun hvw => ⟨hvw.lt, ?_⟩, fun ⟨hvw, hht⟩ => ⟨hvw, fun z hvz hzw => by
    have := nodeHeight_strictMono hvz; have := nodeHeight_strictMono hzw; omega⟩⟩
  have hset : Set.Iic w = insert w (Set.Iic v) := Set.ext fun x => ⟨fun hxw => (eq_or_lt_of_le
    hxw).elim Or.inl fun hlt => Or.inr (le_of_lt_of_covBy hlt hvw), fun h => (Set.mem_insert_iff.mp
    h).elim (fun h => h.le) fun hxv => hxv.trans hvw.le⟩
  rw [nodeHeight_def, hset, Set.ncard_insert_of_notMem (not_le_of_gt hvw.lt) (Set.toFinite _), ←
    nodeHeight_def]
theorem covBy_iff_le_and_nodeHeight_eq : v ⋖ w ↔ v ≤ w ∧ nodeHeight w = nodeHeight v + 1 :=
  covBy_iff_lt_and_nodeHeight_eq.trans ⟨fun ⟨h, heq⟩ => ⟨h.le, heq⟩,
    fun ⟨hle, heq⟩ => ⟨lt_of_le_of_ne hle fun h => by subst h; omega, heq⟩⟩
theorem exists_covBy_of_one_lt_nodeHeight (hw : 1 < nodeHeight w) : ∃ p : α, p ⋖ w := by
  obtain ⟨r, hr⟩ := exists_bot_of_isTreePoset α
  have hrw : r < w := lt_of_le_of_ne (hr w) fun h => by
    subst h; have hset : Set.Iic r = {r} := Set.ext fun x => ⟨fun hx => le_antisymm hx (hr x), fun
      hx => (Set.mem_singleton_iff.mp hx).le⟩
    have : nodeHeight r = 1 := by rw [nodeHeight_def, hset, Set.ncard_singleton]
    omega
  obtain ⟨p, ⟨_, hpw⟩, hmax⟩ := exists_greatest_of_chain (P := fun p => r ≤ p ∧ p < w) ⟨r, le_rfl,
    hrw⟩ fun _ _ h₁ h₂ => IsTreePoset.pred_total h₁.2.le h₂.2.le
  exact ⟨p, hpw, fun z hpz hzw => not_le_of_gt hpz (hmax z ⟨hr z, hzw⟩)⟩
theorem nodeHeight_le_treeHeight (v : α) : nodeHeight v ≤ treeHeight α := le_csSup (Set.toFinite
  _).bddAbove (Set.mem_range_self v)
@[simp, grind =] theorem treeHeight_le_iff {n : ℕ} : treeHeight α ≤ n ↔ ∀ v : α, nodeHeight v ≤ n :=
  (csSup_le_iff (Set.toFinite _).bddAbove (Set.range_nonempty _)).trans Set.forall_mem_range
theorem isTreeLeaf_of_nodeHeight_eq_treeHeight (hv : nodeHeight v = treeHeight α) : IsTreeLeaf v :=
  isTreeLeaf_iff.mpr fun w hvw => (eq_of_le_of_nodeHeight_eq hvw (le_antisymm (nodeHeight_mono hvw)
  (hv ▸ nodeHeight_le_treeHeight w))).symm
theorem ncard_immSucc_le_treeBranching (v : α) : (immSucc v).ncard ≤ treeBranching α := le_csSup
  (Set.toFinite _).bddAbove (Set.mem_range_self v)
@[simp, grind =] theorem treeBranching_le_iff {n : ℕ} : treeBranching α ≤ n ↔ ∀ v : α, (immSucc
  v).ncard ≤ n := (csSup_le_iff (Set.toFinite _).bddAbove (Set.range_nonempty _)).trans
  Set.forall_mem_range
end TreePoset
theorem one_le_treeHeight (α : Type u₁) [PartialOrder α] [IsTreePoset α] : 1 ≤ treeHeight α :=
  (one_le_nodeHeight (Classical.arbitrary α)).trans (nodeHeight_le_treeHeight _)
theorem subsingleton_iff_treeHeight_eq_one (α : Type u₁) [PartialOrder α] [IsTreePoset α] :
    Subsingleton α ↔ treeHeight α = 1 := by
  refine ⟨fun _ => le_antisymm (treeHeight_le_iff.mpr fun v => ?_) (one_le_treeHeight α), fun hht =>
    ⟨fun v w => ?_⟩⟩
  · have hset : Set.Iic v = {v} := Set.ext fun x => ⟨fun _ => Subsingleton.elim x v, fun hx =>
      (Set.mem_singleton_iff.mp hx).le⟩
    rw [nodeHeight_def, hset, Set.ncard_singleton]
  · obtain ⟨u, huv, huw⟩ := IsTreePoset.exists_common_pred v w; exact (eq_of_le_of_nodeHeight_eq huv
      (le_antisymm (nodeHeight_mono huv) ((hht ▸ nodeHeight_le_treeHeight v).trans
      (one_le_nodeHeight u)))).symm.trans (eq_of_le_of_nodeHeight_eq huw (le_antisymm
      (nodeHeight_mono huw) ((hht ▸ nodeHeight_le_treeHeight w).trans (one_le_nodeHeight u))))
local prefix:max "mLtL " => treeMeet_lt_left_of_not_le
local prefix:max "mLtR " => treeMeet_lt_right_of_not_le
private theorem covHt {α : Type u₁} [PartialOrder α] [IsTreePoset α] {v w : α} (h : v ⋖ w) :
  nodeHeight w = nodeHeight v + 1 := (covBy_iff_lt_and_nodeHeight_eq.mp h).2
/-! ### Ordered Trees and the Lexicographic Linear Order -/
/-- Wrapper type used to construct `LinearOrder` instances from explicit relations. -/
structure RelWrap (α : Type u₁) : Type u₁ where /-- Wrapped element. -/ val : α
/-- Construct a `LinearOrder` on `α` from a decidable total order relation `r`. -/
@[instance_reducible] def mkLinearOrderOfRel {α : Type u₁} (r : α → α → Prop) [DecidableRel r]
    (hrefl : ∀ a, r a a) (htrans : ∀ a b c, r a b → r b c → r a c) (hanti : ∀ a b, r a b → r b a → a
    = b) (htotal : ∀ a b, r a b ∨ r b a) : LinearOrder α :=
  let inst : LinearOrder (RelWrap α) :=
    { le a b := r a.val b.val, le_refl a := by exact hrefl a.val,
      le_trans a b c := by exact htrans a.val b.val c.val,
      le_antisymm a b h₁ h₂ := by exact congrArg RelWrap.mk (hanti a.val b.val h₁ h₂),
      le_total a b := by exact htotal a.val b.val,
      toDecidableLE a b := inferInstanceAs (Decidable (r a.val b.val)) }
  @LinearOrder.lift' α (RelWrap α) inst RelWrap.mk fun _ _ h => congrArg RelWrap.val h
/-- Bundled finite ordered tree: a tree poset with a linear order on `{ w // v ⋖ w }` at each `v`.
-/
structure OrderedTree : Type (u₁ + 1) where
  /-- Underlying node type. -/ Carrier : Type u₁
  /-- Tree partial order on `Carrier`. -/ [instPartialOrder : PartialOrder Carrier]
  [instIsTreePoset : IsTreePoset Carrier]
  /-- Sibling linear orders. -/ immSuccLinearOrder : ∀ v : Carrier, LinearOrder { w // v ⋖ w }
instance : CoeSort OrderedTree.{u₁} (Type u₁) := ⟨OrderedTree.Carrier⟩
instance (T : OrderedTree.{u₁}) : PartialOrder T := T.instPartialOrder
instance (T : OrderedTree.{u₁}) : IsTreePoset T := T.instIsTreePoset
instance (T : OrderedTree.{u₁}) : Finite T := T.instIsTreePoset.finite
instance (T : OrderedTree.{u₁}) : Nonempty T := T.instIsTreePoset.nonempty
/-- Local sibling order `≤` on `{ w : T // v ⋖ w }` given by `T.immSuccLinearOrder v`. -/
def OrderedTree.sibLe (T : OrderedTree.{u₁}) {v : T} (w₁ w₂ : { w : T // v ⋖ w }) : Prop :=
  (T.immSuccLinearOrder v).le w₁ w₂
section LexOrder
variable {T : OrderedTree.{u₁}}
theorem sibLe_cast {v₁ v₂ : T} (hv : v₁ = v₂) {a₁ b₁ : { w : T // v₁ ⋖ w }} {a₂ b₂ : { w : T // v₂ ⋖
    w }} (ha : a₁.1 = a₂.1) (hb : b₁.1 = b₂.1) (h : T.sibLe a₁ b₁) : T.sibLe a₂ b₂ := by
  subst hv; obtain ⟨a₁, _⟩ := a₁; obtain ⟨a₂, _⟩ := a₂; obtain ⟨b₁, _⟩ := b₁; obtain ⟨b₂, _⟩ := b₂;
    dsimp at ha hb; subst ha hb; exact h
private theorem sibLe_strict_trans {v : T} {a b c : { w : T // v ⋖ w }} (hab : T.sibLe a b) (hne₁ :
    a ≠ b) (hbc : T.sibLe b c) (hne₂ : b ≠ c) : T.sibLe a c ∧ a ≠ c := by
  let lo := T.immSuccLinearOrder v; have hlt := @lt_trans _ lo.toPreorder _ _ _ (@lt_of_le_of_ne _
    lo.toPartialOrder _ _ hab hne₁) (@lt_of_le_of_ne _ lo.toPartialOrder _ _ hbc hne₂); exact
    ⟨@le_of_lt _ lo.toPreorder _ _ hlt, @ne_of_lt _ lo.toPreorder _ _ hlt⟩
/-- Lexicographic linear order `≤_T` on the nodes of an ordered tree `T`. -/
def lexLe (T : OrderedTree.{u₁}) (v w : T) : Prop := v ≤ w ∨ ∃ (hvw : ¬ v ≤ w) (hwv : ¬ w ≤ v),
  T.sibLe (treeStepSub (treeMeet v w) v (mLtL hvw)) (treeStepSub (treeMeet v w) w (mLtR hwv))
theorem lexLe_def (T : OrderedTree.{u₁}) (v w : T) : lexLe T v w = (v ≤ w ∨ ∃ (hvw : ¬ v ≤ w) (hwv :
  ¬ w ≤ v), T.sibLe (treeStepSub (treeMeet v w) v (mLtL hvw)) (treeStepSub (treeMeet v w) w (mLtR
  hwv))) := rfl
theorem lexLe_of_le {v w : T} (h : v ≤ w) : lexLe T v w := Or.inl h
theorem lexLe_refl (T : OrderedTree.{u₁}) (v : T) : lexLe T v v := Or.inl le_rfl
theorem lexLe_antisymm {v w : T} (h₁ : lexLe T v w) (h₂ : lexLe T w v) : v = w := by
  rcases h₁ with hvw | ⟨hnvw, hnwv, hs₁⟩
  · exact h₂.elim (le_antisymm hvw) fun ⟨_, hvw', _⟩ => absurd hvw hvw'
  · refine h₂.elim (fun hwv => absurd hwv hnwv) fun ⟨hnwv', hnvw', hs₂⟩ => ?_
    have hs₂' : T.sibLe (treeStepSub (treeMeet v w) w (mLtR hnwv)) (treeStepSub (treeMeet v w) v
      (mLtL hnvw)) := sibLe_cast (treeMeet_comm w v) (treeStep_congr (treeMeet_comm w v) rfl (mLtL
      hnwv') (mLtR hnwv)) (treeStep_congr (treeMeet_comm w v) rfl (mLtR hnvw') (mLtL hnvw)) hs₂;
      exact absurd (congrArg Subtype.val ((T.immSuccLinearOrder _).le_antisymm _ _ hs₁ hs₂'))
      (treeStep_treeMeet_ne hnvw hnwv)
theorem lexLe_total (T : OrderedTree.{u₁}) (v w : T) : lexLe T v w ∨ lexLe T w v := by
  classical
  exact if hvw : v ≤ w then Or.inl (Or.inl hvw) else if hwv : w ≤ v then Or.inr (Or.inl hwv) else
    ((T.immSuccLinearOrder (treeMeet v w)).le_total (treeStepSub (treeMeet v w) v (mLtL hvw))
    (treeStepSub (treeMeet v w) w (mLtR hwv))).imp (fun hle => Or.inr ⟨hvw, hwv, hle⟩) fun hle =>
    Or.inr ⟨hwv, hvw, sibLe_cast (treeMeet_comm v w) (treeStep_congr (treeMeet_comm v w) rfl (mLtR
    hwv) (mLtL hwv)) (treeStep_congr (treeMeet_comm v w) rfl (mLtL hvw) (mLtR hvw)) hle⟩
private theorem lexLe_of_meet_eq {m u w : T} (hm : m = treeMeet u w) (hmu : m < u) (hmw : m < w) (hs
    : T.sibLe (treeStepSub m u hmu) (treeStepSub m w hmw)) : lexLe T u w :=
  have hnuw : ¬ u ≤ w := fun h => ne_of_lt hmu (hm.trans (treeMeet_eq_left_iff.mpr h))
  have hnwu : ¬ w ≤ u := fun h => ne_of_lt hmw (hm.trans (treeMeet_eq_right_iff.mpr h))
  Or.inr ⟨hnuw, hnwu, sibLe_cast hm (treeStep_congr hm rfl hmu (mLtL hnuw)) (treeStep_congr hm rfl
    hmw (mLtR hnwu)) hs⟩
private theorem lexLe_trans_same_meet {u v w : T} (hnuv : ¬ u ≤ v) (hnvu : ¬ v ≤ u) (hsuv : T.sibLe
    (treeStepSub (treeMeet u v) u (mLtL hnuv)) (treeStepSub (treeMeet u v) v (mLtR hnvu))) (hnvw : ¬
    v ≤ w) (hnwv : ¬ w ≤ v) (hsvw : T.sibLe (treeStepSub (treeMeet v w) v (mLtL hnvw)) (treeStepSub
    (treeMeet v w) w (mLtR hnwv))) (hm_eq : treeMeet u v = treeMeet v w) : lexLe T u w := by
  have hmw : treeMeet u v < w := hm_eq.symm ▸ mLtR hnwv; have hsvw' : T.sibLe (treeStepSub (treeMeet
    u v) v (mLtR hnvu)) (treeStepSub (treeMeet u v) w hmw) := sibLe_cast hm_eq.symm (treeStep_congr
    hm_eq.symm rfl (mLtL hnvw) (mLtR hnvu)) (treeStep_congr hm_eq.symm rfl (mLtR hnwv) hmw) hsvw
  have hne₁ : treeStepSub (treeMeet u v) u (mLtL hnuv) ≠ treeStepSub (treeMeet u v) v (mLtR hnvu) :=
    fun h => treeStep_treeMeet_ne hnuv hnvu (congrArg Subtype.val h)
  have hne₂ : treeStepSub (treeMeet u v) v (mLtR hnvu) ≠ treeStepSub (treeMeet u v) w hmw := fun h
    => treeStep_treeMeet_ne hnvw hnwv <| (treeStep_congr hm_eq rfl (mLtR hnvu) (mLtL
    hnvw)).symm.trans <| (congrArg Subtype.val h).trans (treeStep_congr hm_eq rfl hmw (mLtR hnwv))
  obtain ⟨hsuw, hne₃⟩ := sibLe_strict_trans hsuv hne₁ hsvw' hne₂; exact lexLe_of_meet_eq
    (eq_of_le_of_not_lt (le_treeMeet_iff.mpr ⟨treeMeet_le_left u v, hm_eq.symm ▸ treeMeet_le_right v
    w⟩) fun hlt => hne₃ <| Subtype.ext <| (treeStep_eq_of_le hlt (mLtL hnuv) (treeMeet_le_left u
    w)).symm.trans (treeStep_eq_of_le hlt hmw (treeMeet_le_right u w))) (mLtL hnuv) hmw hsuw
theorem lexLe_trans {u v w : T} (huv : lexLe T u v) (hvw : lexLe T v w) : lexLe T u w := by
  rcases huv with huv_le | ⟨hnuv, hnvu, hsuv⟩
  · exact hvw.elim (fun hvw_le => Or.inl (huv_le.trans hvw_le)) fun ⟨hnvw, hnwv, hsvw⟩ =>
      (IsTreePoset.pred_total huv_le (treeMeet_le_left v w)).elim (fun hum => Or.inl (hum.trans
      (treeMeet_le_right v w))) fun hmu => (eq_or_lt_of_le hmu).elim (fun hm_eq => Or.inl (hm_eq ▸
      treeMeet_le_right v w)) fun hmu_lt => lexLe_of_meet_eq (le_antisymm (le_treeMeet_iff.mpr ⟨hmu,
      treeMeet_le_right v w⟩) (le_treeMeet_iff.mpr ⟨(treeMeet_le_left u w).trans huv_le,
      treeMeet_le_right u w⟩)) hmu_lt (mLtR hnwv) (sibLe_cast rfl (treeStep_eq_of_le hmu_lt (mLtL
      hnvw) huv_le).symm rfl hsvw)
  · rcases hvw with hvw_le | ⟨hnvw, hnwv, hsvw⟩
    · have hmw : treeMeet u v < w := (mLtR hnvu).trans_le hvw_le; exact lexLe_of_meet_eq
        (le_antisymm (le_treeMeet_iff.mpr ⟨treeMeet_le_left u v, (treeMeet_le_right u v).trans
        hvw_le⟩) ((IsTreePoset.pred_total (treeMeet_le_right u w) hvw_le).elim (fun hmv =>
        le_treeMeet_iff.mpr ⟨treeMeet_le_left u w, hmv⟩) fun hvm => absurd (hvm.trans
        (treeMeet_le_left u w)) hnvu)) (mLtL hnuv) hmw (sibLe_cast rfl rfl (treeStep_eq_of_le (mLtR
        hnvu) hmw hvw_le) hsuv)
    · rcases IsTreePoset.pred_total (treeMeet_le_right u v) (treeMeet_le_left v w) with hm₁₂ | hm₂₁
      · exact (eq_or_lt_of_le hm₁₂).elim (lexLe_trans_same_meet hnuv hnvu hsuv hnvw hnwv hsvw) fun
          hm_lt =>
          let hm₁w := hm_lt.trans_le (treeMeet_le_right v w)
          lexLe_of_meet_eq (treeMeet_eq_of_lt hm_lt) (mLtL hnuv) hm₁w (sibLe_cast rfl rfl
            ((treeStep_eq_of_le hm_lt (mLtR hnvu) (treeMeet_le_left v w)).symm.trans
            (treeStep_eq_of_le hm_lt hm₁w (treeMeet_le_right v w))) hsuv)
      · rcases eq_or_lt_of_le hm₂₁ with hm_eq | hm_lt
        · exact lexLe_trans_same_meet hnuv hnvu hsuv hnvw hnwv hsvw hm_eq.symm
        · have hm₂u : treeMeet v w < u := hm_lt.trans_le (treeMeet_le_left u v)
          have hm_uw : treeMeet v w = treeMeet u w := by
            rw [treeMeet_comm v w, treeMeet_comm u w]
            exact treeMeet_eq_of_lt (by rwa [treeMeet_comm w v, treeMeet_comm v u])
          exact lexLe_of_meet_eq hm_uw hm₂u (mLtR hnwv) (sibLe_cast rfl ((treeStep_eq_of_le hm_lt
            (mLtL hnvw) (treeMeet_le_right u v)).symm.trans (treeStep_eq_of_le hm_lt hm₂u
            (treeMeet_le_left u v))) rfl hsvw)
@[simp, grind =] theorem lexLe_immSucc_iff {v : T} (w₁ w₂ : { w : T // v ⋖ w }) : lexLe T w₁.1 w₂.1
    ↔ T.sibLe w₁ w₂ := by
  by_cases heq : w₁ = w₂
  · subst heq; exact ⟨fun _ => (T.immSuccLinearOrder v).le_refl w₁, fun _ => lexLe_refl T w₁.1⟩
  · have hval_ne : w₁.1 ≠ w₂.1 := fun h => heq (Subtype.ext h)
    have hnw₁₂ : ¬ w₁.1 ≤ w₂.1 := fun h => hval_ne (eq_of_le_of_nodeHeight_eq h ((covHt w₁.2).trans
      (covHt w₂.2).symm))
    have hnw₂₁ : ¬ w₂.1 ≤ w₁.1 := fun h => hval_ne.symm (eq_of_le_of_nodeHeight_eq h ((covHt
      w₂.2).trans (covHt w₁.2).symm))
    have hm_eq : treeMeet w₁.1 w₂.1 = v := (eq_of_le_of_not_lt (le_treeMeet_iff.mpr ⟨w₁.2.le,
      w₂.2.le⟩) fun hlt => w₁.2.2 hlt (mLtL hnw₁₂)).symm
    exact ⟨fun h => h.elim (fun hle => absurd hle hnw₁₂) fun ⟨hw₁₂, hw₂₁, hs⟩ => sibLe_cast hm_eq
      ((treeStep_congr hm_eq rfl (mLtL hw₁₂) w₁.2.lt).trans (treeStep_self_of_covBy w₁.2))
      ((treeStep_congr hm_eq rfl (mLtR hw₂₁) w₂.2.lt).trans (treeStep_self_of_covBy w₂.2)) hs, fun
      hs => Or.inr ⟨hnw₁₂, hnw₂₁, sibLe_cast hm_eq.symm ((treeStep_self_of_covBy w₁.2).symm.trans
      (treeStep_congr hm_eq.symm rfl w₁.2.lt (mLtL hnw₁₂))) ((treeStep_self_of_covBy
      w₂.2).symm.trans (treeStep_congr hm_eq.symm rfl w₂.2.lt (mLtR hnw₂₁))) hs⟩⟩
/-- Type synonym of an ordered tree `T` carrying its lexicographic `LinearOrder` instance. -/
structure LexNode (T : OrderedTree.{u₁}) : Type u₁ where /-- Underlying node. -/ ofLex : T
/-- Wrap a node of `T` into `LexNode T`. -/
def toLex (v : T) : LexNode T := ⟨v⟩
noncomputable instance (T : OrderedTree.{u₁}) : LinearOrder (LexNode T) where
  le a b := lexLe T a.ofLex b.ofLex
  le_refl a := by exact lexLe_refl T a.ofLex
  le_trans _ _ _ := by exact lexLe_trans
  le_antisymm _ _ h₁ h₂ := by exact congrArg LexNode.mk (lexLe_antisymm h₁ h₂)
  le_total a b := by exact lexLe_total T a.ofLex b.ofLex
  toDecidableLE := Classical.decRel _
/-- Lexicographic linear order packaged directly as a `LinearOrder` structure on `T`. -/
@[instance_reducible] noncomputable def OrderedTree.lexLinearOrder (T : OrderedTree.{u₁}) :
    LinearOrder T := LinearOrder.lift' (toLex (T := T)) fun _ _ h => congrArg LexNode.ofLex h
@[simp, grind =] theorem toLex_le_toLex {v w : T} : toLex v ≤ toLex w ↔ lexLe T v w := Iff.rfl
end LexOrder
/-! ### Height-Preserving Embeddings and Tree Isomorphisms -/
/-- Height-preserving embedding `S → T`: injective map preserving `lexLe`, meets, and heights. -/
structure HeightPreservingEmbedding (S : OrderedTree.{u₁}) (T : OrderedTree.{u₂}) where
  /-- Underlying function `S → T`. -/ toFun : S → T
  inj' : Function.Injective toFun
  map_lexLe' : ∀ v w : S, lexLe S v w → lexLe T (toFun v) (toFun w)
  map_meet' : ∀ v w : S, toFun (treeMeet v w) = treeMeet (toFun v) (toFun w)
  map_height' : ∀ v : S, nodeHeight (toFun v) = nodeHeight v
instance (S : OrderedTree.{u₁}) (T : OrderedTree.{u₂}) : FunLike (HeightPreservingEmbedding S T) S T
    where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr
section EmbBuilders
variable {S : OrderedTree.{u₁}} {T : OrderedTree.{u₂}}
@[ext] theorem HeightPreservingEmbedding.ext {f g : HeightPreservingEmbedding S T} (h : ∀ x : S, f x
  = g x) : f = g := DFunLike.ext f g h
@[simp, grind =] theorem HeightPreservingEmbedding.coe_mk (toFun : S → T) (inj' map_lexLe' map_meet'
  map_height') : ((HeightPreservingEmbedding.mk toFun inj' map_lexLe' map_meet' map_height' :
  HeightPreservingEmbedding S T) : S → T) = toFun := rfl
private theorem map_le_iff_of_meet {f : S → T} (hinj : Function.Injective f) (hmeet : ∀ v w : S, f
    (treeMeet v w) = treeMeet (f v) (f w)) {v w : S} : f v ≤ f w ↔ v ≤ w := by
  rw [← treeMeet_eq_left_iff, ← treeMeet_eq_left_iff (v := v), ← hmeet, hinj.eq_iff]
private theorem map_covBy_iff_of_meet_height {f : S → T} (hinj : Function.Injective f) (hmeet : ∀ v
    w : S, f (treeMeet v w) = treeMeet (f v) (f w)) (hht : ∀ v : S, nodeHeight (f v) = nodeHeight v)
    {v w : S} : f v ⋖ f w ↔ v ⋖ w := by
  rw [covBy_iff_le_and_nodeHeight_eq, covBy_iff_le_and_nodeHeight_eq, map_le_iff_of_meet hinj hmeet,
    hht, hht]
/-- Global preservation of `lexLe` is equivalent to local preservation on each `immSucc v`. -/
theorem map_lexLe_iff_immSucc {f : S → T} (hinj : Function.Injective f) (hmeet : ∀ v w : S, f
    (treeMeet v w) = treeMeet (f v) (f w)) (hht : ∀ v : S, nodeHeight (f v) = nodeHeight v) : (∀ v w
    : S, lexLe S v w → lexLe T (f v) (f w)) ↔ ∀ (v : S) (w₁ w₂ : { w : S // v ⋖ w }), lexLe S w₁.1
    w₂.1 → lexLe T (f w₁.1) (f w₂.1) := by
  refine ⟨fun h _ w₁ w₂ hw => h w₁.1 w₂.1 hw, fun hloc v w hvw => ?_⟩
  rcases hvw with hle | ⟨hnvw, hnwv, hs⟩; · exact Or.inl ((map_le_iff_of_meet hinj hmeet).mpr hle)
  · have hfnvw : ¬ f v ≤ f w := mt (map_le_iff_of_meet hinj hmeet).mp hnvw; have hfnwv : ¬ f w ≤ f v
      := mt (map_le_iff_of_meet hinj hmeet).mp hnwv; let m := treeMeet v w; let s₁ := treeStepSub m
      v (mLtL hnvw); let s₂ := treeStepSub m w (mLtR hnwv); have c₁ : f m ⋖ f s₁.1 :=
      (map_covBy_iff_of_meet_height hinj hmeet hht).mpr s₁.2; have c₂ : f m ⋖ f s₂.1 :=
      (map_covBy_iff_of_meet_height hinj hmeet hht).mpr s₂.2; have hs_f := (lexLe_immSucc_iff ⟨f
      s₁.1, c₁⟩ ⟨f s₂.1, c₂⟩).mp (hloc m s₁ s₂ ((lexLe_immSucc_iff s₁ s₂).mpr hs)); exact Or.inr
      ⟨hfnvw, hfnwv, sibLe_cast (hmeet v w) (treeStep_unique (mLtL hfnvw) (hmeet v w ▸ c₁)
      ((map_le_iff_of_meet hinj hmeet).mpr (treeStep_le m v (mLtL hnvw)))) (treeStep_unique (mLtR
      hfnwv) (hmeet v w ▸ c₂) ((map_le_iff_of_meet hinj hmeet).mpr (treeStep_le m w (mLtR hnwv))))
      hs_f⟩
/-- Construct a `HeightPreservingEmbedding` from local sibling-order preservation. -/
def HeightPreservingEmbedding.ofImmSucc (toFun : S → T) (inj' : Function.Injective toFun) (map_meet'
    : ∀ v w : S, toFun (treeMeet v w) = treeMeet (toFun v) (toFun w)) (map_height' : ∀ v : S,
    nodeHeight (toFun v) = nodeHeight v) (map_immSucc : ∀ (v : S) (w₁ w₂ : { w : S // v ⋖ w }),
    S.sibLe w₁ w₂ → lexLe T (toFun w₁.1) (toFun w₂.1)) : HeightPreservingEmbedding S T where
  toFun := toFun; inj' := inj'
  map_lexLe' := by exact (map_lexLe_iff_immSucc inj' map_meet' map_height').mpr fun v w₁ w₂ hw =>
                     map_immSucc v w₁ w₂ ((lexLe_immSucc_iff w₁ w₂).mp hw)
  map_meet' := map_meet'; map_height' := map_height'
/-- Construct a `HeightPreservingEmbedding` from an order-embedding with downward-closed image. -/
def HeightPreservingEmbedding.ofDownwardClosed (e : S → T) (hinj : Function.Injective e) (hle : ∀ x
    y : S, e x ≤ e y ↔ x ≤ y) (hdown : ∀ ⦃y : T⦄ ⦃x : S⦄, y ≤ e x → ∃ z : S, e z = y) (hsib : ∀ (v :
    S) (w₁ w₂ : { w : S // v ⋖ w }) (c₁ : e v ⋖ e w₁.1) (c₂ : e v ⋖ e w₂.1), S.sibLe w₁ w₂ → T.sibLe
    ⟨e w₁.1, c₁⟩ ⟨e w₂.1, c₂⟩) : HeightPreservingEmbedding S T :=
  HeightPreservingEmbedding.ofImmSucc e hinj
    (by intro x y; refine le_antisymm (le_treeMeet_iff.mpr ⟨(hle _ _).mpr (treeMeet_le_left x y),
          (hle _ _).mpr (treeMeet_le_right x y)⟩) ?_; obtain ⟨z, hz⟩ := hdown (treeMeet_le_left (e
          x) (e y)); rw [← hz]; exact (hle _ _).mpr (le_treeMeet_iff.mpr ⟨(hle z x).mp (hz ▸
          treeMeet_le_left (e x) (e y)), (hle z y).mp (hz ▸ treeMeet_le_right (e x) (e y))⟩))
    (by intro x; have hset : Set.Iic (e x) = e '' Set.Iic x := Set.ext fun y =>
          ⟨fun hy => let ⟨z, hz⟩ := hdown hy; ⟨z, (hle z x).mp (hz ▸ hy), hz⟩,
            fun ⟨z, hz, hze⟩ => hze ▸ (hle z x).mpr hz⟩
        rw [nodeHeight_def, nodeHeight_def, hset, Set.ncard_image_of_injective _ hinj])
    (by
      intro v w₁ w₂ hw
      have hcov : ∀ w : { u : S // v ⋖ u }, e v ⋖ e w.1 := fun w =>
        ⟨lt_of_le_of_ne ((hle v w.1).mpr w.2.le) fun h => ne_of_lt w.2.lt (hinj h),
          fun z hvz hzw => let ⟨u, hu⟩ := hdown hzw.le
            w.2.2 (lt_of_le_of_ne ((hle v u).mp (hu ▸ hvz.le)) fun h => ne_of_lt hvz (h ▸ hu))
              (lt_of_le_of_ne ((hle u w.1).mp (hu ▸ hzw.le)) fun h => ne_of_lt hzw (hu ▸ h ▸ rfl))⟩
      exact (lexLe_immSucc_iff ⟨e w₁.1, hcov w₁⟩ ⟨e w₂.1, hcov w₂⟩).mpr (hsib v w₁ w₂ (hcov w₁)
        (hcov w₂) hw))
end EmbBuilders
namespace HeightPreservingEmbedding
variable {R : OrderedTree.{u₁}} {S : OrderedTree.{u₂}} {T : OrderedTree.{u₃}}
section
variable (f : HeightPreservingEmbedding S T) {v w : S}
theorem injective : Function.Injective f := f.inj'
theorem map_lexLe (h : lexLe S v w) : lexLe T (f v) (f w) := f.map_lexLe' v w h
@[simp, grind =] theorem map_lexLe_iff : lexLe T (f v) (f w) ↔ lexLe S v w := ⟨fun h => (lexLe_total
  S v w).elim _root_.id fun hwv => f.injective (lexLe_antisymm h (f.map_lexLe hwv)) ▸ lexLe_refl S
  v, f.map_lexLe⟩
@[simp, grind =] theorem map_meet (v w : S) : f (treeMeet v w) = treeMeet (f v) (f w) := f.map_meet'
  v w
@[simp, grind =] theorem map_height (f : HeightPreservingEmbedding S T) (v : S) : nodeHeight (f v) =
  nodeHeight v := f.map_height' v
@[simp, grind =] theorem map_le_iff : f v ≤ f w ↔ v ≤ w := map_le_iff_of_meet f.injective f.map_meet
@[simp, grind =] theorem map_lt_iff : f v < f w ↔ v < w := by
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, f.map_le_iff, ne_eq, f.injective.eq_iff]
@[simp, grind =] theorem map_covBy_iff : f v ⋖ f w ↔ v ⋖ w := map_covBy_iff_of_meet_height
  f.injective f.map_meet f.map_height
theorem treeHeight_le (f : HeightPreservingEmbedding S T) : treeHeight S ≤ treeHeight T :=
  treeHeight_le_iff.mpr fun v => f.map_height v ▸ nodeHeight_le_treeHeight (f v)
end
/-- Identity height-preserving embedding on an ordered tree `T`. -/
def id (T : OrderedTree.{u₁}) : HeightPreservingEmbedding T T :=
  ⟨_root_.id, by exact Function.injective_id, fun _ _ h => h, fun _ _ => rfl, fun _ => rfl⟩
@[simp, grind =] theorem id_apply (T : OrderedTree.{u₁}) (v : T) : HeightPreservingEmbedding.id T v
  = v := rfl
/-- Composition of height-preserving embeddings. -/
def comp (g : HeightPreservingEmbedding S T) (f : HeightPreservingEmbedding R S) :
    HeightPreservingEmbedding R T :=
  ⟨fun x => g (f x), by exact g.injective.comp f.injective,
    by intro _ _ h; exact g.map_lexLe (f.map_lexLe h), by intro _ _; simp, by intro _; simp⟩
@[simp, grind =] theorem comp_apply (g : HeightPreservingEmbedding S T) (f :
  HeightPreservingEmbedding R S) (v : R) : g.comp f v = g (f v) := rfl
@[simp, grind =] theorem id_comp (f : HeightPreservingEmbedding S T) : (HeightPreservingEmbedding.id
  T).comp f = f := by ext; rfl
@[simp, grind =] theorem comp_id (f : HeightPreservingEmbedding S T) : f.comp
  (HeightPreservingEmbedding.id S) = f := by ext; rfl
theorem comp_assoc {Q : OrderedTree} (h : HeightPreservingEmbedding S T) (g :
  HeightPreservingEmbedding R S) (f : HeightPreservingEmbedding Q R) : (h.comp g).comp f = h.comp
  (g.comp f) := by ext; rfl
instance (S : OrderedTree.{u₁}) (T : OrderedTree.{u₂}) : Finite (HeightPreservingEmbedding S T) :=
  Finite.of_injective (fun f : HeightPreservingEmbedding S T => (f : S → T)) DFunLike.coe_injective
end HeightPreservingEmbedding
/-- Isomorphism between ordered trees: mutually inverse height-preserving embeddings. -/
structure OrderedTreeIso (S : OrderedTree.{u₁}) (T : OrderedTree.{u₂}) where
  /-- Forward height-preserving embedding. -/ toHom : HeightPreservingEmbedding S T
  /-- Inverse height-preserving embedding. -/ invHom : HeightPreservingEmbedding T S
  left_inv : ∀ v : S, invHom (toHom v) = v
  right_inv : ∀ w : T, toHom (invHom w) = w
namespace OrderedTreeIso
variable {R : OrderedTree.{u₁}} {S : OrderedTree.{u₂}} {T : OrderedTree.{u₃}}
/-- Identity ordered-tree isomorphism. -/
def refl (T : OrderedTree.{u₁}) : OrderedTreeIso T T := ⟨HeightPreservingEmbedding.id T,
  HeightPreservingEmbedding.id T, fun _ => rfl, fun _ => rfl⟩
/-- Inverse of an ordered-tree isomorphism. -/
def symm (e : OrderedTreeIso S T) : OrderedTreeIso T S := ⟨e.invHom, e.toHom, e.right_inv,
  e.left_inv⟩
/-- Composition of ordered-tree isomorphisms. -/
def trans (e₁ : OrderedTreeIso R S) (e₂ : OrderedTreeIso S T) : OrderedTreeIso R T :=
  ⟨e₂.toHom.comp e₁.toHom, e₁.invHom.comp e₂.invHom,
    by intro x; simp [e₂.left_inv, e₁.left_inv], by intro y; simp [e₁.right_inv, e₂.right_inv]⟩
theorem treeHeight_eq (e : OrderedTreeIso S T) : treeHeight S = treeHeight T := le_antisymm
  e.toHom.treeHeight_le e.invHom.treeHeight_le
/-- Equivalence on height-preserving embeddings induced by ordered-tree isomorphisms. -/
def equivEmb {S' : OrderedTree.{u₂}} {T' : OrderedTree} (eS : OrderedTreeIso R S') (eT :
    OrderedTreeIso T T') : HeightPreservingEmbedding R T ≃ HeightPreservingEmbedding S' T' where
  toFun f := (eT.toHom.comp f).comp eS.invHom; invFun f' := (eT.invHom.comp f').comp eS.toHom
  left_inv f := by ext x; simp [eS.left_inv, eT.left_inv]
  right_inv f' := by ext y; simp [eS.right_inv, eT.right_inv]
/-- Construct a `HeightPreservingEmbedding` from an order equivalence of tree posets. -/
def embOfOrderEquiv (e : S ≃ T) (hle : ∀ x y : S, e x ≤ e y ↔ x ≤ y) (hsib : ∀ (v : S) (w₁ w₂ : { w
  : S // v ⋖ w }), S.sibLe w₁ w₂ → lexLe T (e w₁.1) (e w₂.1)) : HeightPreservingEmbedding S T :=
  HeightPreservingEmbedding.ofDownwardClosed e e.injective hle (fun y _ _ => e.surjective y) fun v
  w₁ w₂ c₁ c₂ hw => (lexLe_immSucc_iff ⟨e w₁.1, c₁⟩ ⟨e w₂.1, c₂⟩).mp (hsib v w₁ w₂ hw)
/-- Build an `OrderedTreeIso` from an order equivalence preserving sibling order. -/
def ofOrderEquiv (e : S ≃ T) (hle : ∀ x y : S, e x ≤ e y ↔ x ≤ y) (hsib : ∀ (v : S) (w₁ w₂ : { w : S
    // v ⋖ w }), S.sibLe w₁ w₂ → lexLe T (e w₁.1) (e w₂.1)) : OrderedTreeIso S T where
  toHom := embOfOrderEquiv e hle hsib
  invHom := embOfOrderEquiv e.symm
    (by intro x y; rw [← hle (e.symm x) (e.symm y), e.apply_symm_apply, e.apply_symm_apply])
    (by intro _ w₁ w₂ hw; apply (embOfOrderEquiv e hle hsib).map_lexLe_iff.mp
        change lexLe T (e (e.symm w₁.1)) (e (e.symm w₂.1))
        simpa using (lexLe_immSucc_iff w₁ w₂).mpr hw)
  left_inv := by exact e.symm_apply_apply
  right_inv := by exact e.apply_symm_apply
end OrderedTreeIso
/-! ### Concrete Finite Ordered Trees on `Finset ℕ` and Truncation `∂*` -/
/-- Covering predicate for a finite ancestor relation `ancPairs` on `ℕ`. -/
def isFinCovBy (ancPairs : Finset (ℕ × ℕ)) (v w : ℕ) : Prop := (v, w) ∈ ancPairs ∧ v ≠ w ∧ ∀ z, (v,
  z) ∈ ancPairs → (z, w) ∈ ancPairs → z = v ∨ z = w
/-- A concrete finite ordered tree in `Type 0` whose node set is a `Finset ℕ`. -/
@[ext] structure FinOrderedTree : Type where
  /-- Finite set of natural-number node labels. -/ nodes : Finset ℕ
  /-- Ancestor pairs `(u, v)` encoding `u ≤ v`. -/ ancPairs : Finset (ℕ × ℕ)
  /-- Sibling order pairs on immediate successors. -/ sibPairs : Finset (ℕ × ℕ)
  nodes_nonempty : nodes.Nonempty
  anc_mem : ∀ ⦃p : ℕ × ℕ⦄, p ∈ ancPairs → p.1 ∈ nodes ∧ p.2 ∈ nodes
  anc_refl : ∀ ⦃v : ℕ⦄, v ∈ nodes → (v, v) ∈ ancPairs
  anc_antisymm : ∀ ⦃u v : ℕ⦄, (u, v) ∈ ancPairs → (v, u) ∈ ancPairs → u = v
  anc_trans : ∀ ⦃u v w : ℕ⦄, (u, v) ∈ ancPairs → (v, w) ∈ ancPairs → (u, w) ∈ ancPairs
  anc_common : ∀ ⦃v w : ℕ⦄, v ∈ nodes → w ∈ nodes → ∃ u ∈ nodes, (u, v) ∈ ancPairs ∧ (u, w) ∈
    ancPairs
  anc_pred_total : ∀ ⦃v u₁ u₂ : ℕ⦄, (u₁, v) ∈ ancPairs → (u₂, v) ∈ ancPairs → (u₁, u₂) ∈ ancPairs ∨
    (u₂, u₁) ∈ ancPairs
  sib_support : ∀ ⦃p : ℕ × ℕ⦄, p ∈ sibPairs → ∃ v ∈ nodes, isFinCovBy ancPairs v p.1 ∧ isFinCovBy
    ancPairs v p.2
  sib_refl : ∀ ⦃v w : ℕ⦄, v ∈ nodes → isFinCovBy ancPairs v w → (w, w) ∈ sibPairs
  sib_antisymm : ∀ ⦃w₁ w₂ : ℕ⦄, (w₁, w₂) ∈ sibPairs → (w₂, w₁) ∈ sibPairs → w₁ = w₂
  sib_trans : ∀ ⦃w₁ w₂ w₃ : ℕ⦄, (w₁, w₂) ∈ sibPairs → (w₂, w₃) ∈ sibPairs → (w₁, w₃) ∈ sibPairs
  sib_total : ∀ ⦃v w₁ w₂ : ℕ⦄, v ∈ nodes → isFinCovBy ancPairs v w₁ → isFinCovBy ancPairs v w₂ →
    (w₁, w₂) ∈ sibPairs ∨ (w₂, w₁) ∈ sibPairs
namespace FinOrderedTree
/-- Node type of a `FinOrderedTree`, carrying the tree partial order from `ancPairs`. -/
@[ext] structure Node (T : FinOrderedTree) : Type where
  /-- Underlying natural-number label. -/ val : ℕ
  mem : val ∈ T.nodes
instance (T : FinOrderedTree) : DecidableEq T.Node := fun a b => decidable_of_iff (a.val = b.val)
  Node.ext_iff.symm
instance (T : FinOrderedTree) : Fintype T.Node :=
  Fintype.ofEquiv { x : ℕ // x ∈ T.nodes }
    ⟨fun x => ⟨x.1, x.2⟩, fun x => ⟨x.val, x.mem⟩, fun _ => rfl, fun _ => rfl⟩
instance (T : FinOrderedTree) : PartialOrder T.Node where
  le a b := (a.val, b.val) ∈ T.ancPairs; le_refl a := T.anc_refl a.mem
  le_trans _ _ _ h₁ h₂ := T.anc_trans h₁ h₂
  le_antisymm _ _ h₁ h₂ := Node.ext (T.anc_antisymm h₁ h₂)
@[simp, grind =] theorem node_le_iff {T : FinOrderedTree} {a b : T.Node} : a ≤ b ↔ (a.val, b.val) ∈
  T.ancPairs := Iff.rfl
theorem node_lt_iff {T : FinOrderedTree} {a b : T.Node} : a < b ↔ (a.val, b.val) ∈ T.ancPairs ∧
    a.val ≠ b.val := by rw [lt_iff_le_and_ne, node_le_iff, ne_eq, Node.ext_iff]
theorem node_covBy_iff {T : FinOrderedTree} {v w : T.Node} : v ⋖ w ↔ isFinCovBy T.ancPairs v.val
    w.val :=
  ⟨fun hvw => let ⟨hanc, hne⟩ := node_lt_iff.mp hvw.lt;
    ⟨hanc, hne, fun z h₁ h₂ => if hzv : z = v.val then Or.inl hzv else if hzw : z = w.val then
      Or.inr hzw else False.elim (@hvw.2 ⟨z, (T.anc_mem h₁).2⟩ (node_lt_iff.mpr ⟨h₁, Ne.symm hzv⟩)
      (node_lt_iff.mpr ⟨h₂, hzw⟩))⟩,
    fun ⟨hanc, hne, hcov⟩ => ⟨node_lt_iff.mpr ⟨hanc, hne⟩, fun z hvz hzw => (hcov z.val
      (node_lt_iff.mp hvz).1 (node_lt_iff.mp hzw).1).elim (node_lt_iff.mp hvz).2.symm
      (node_lt_iff.mp hzw).2⟩⟩
instance (T : FinOrderedTree) : IsTreePoset T.Node where
  finite := inferInstance; nonempty := let ⟨x, hx⟩ := T.nodes_nonempty; ⟨⟨x, hx⟩⟩
  exists_common_pred v w := let ⟨u, hu, huv, huw⟩ := T.anc_common v.mem w.mem; ⟨⟨u, hu⟩, huv, huw⟩
  pred_total h₁ h₂ := T.anc_pred_total h₁ h₂
/-- View a concrete `FinOrderedTree` as a bundled `OrderedTree.{0}` with carrier `T.Node`. -/
def toOrderedTree (T : FinOrderedTree) : OrderedTree.{0} where
  Carrier := T.Node
  immSuccLinearOrder v := mkLinearOrderOfRel (fun a b => (a.1.val, b.1.val) ∈ T.sibPairs) (fun a =>
    T.sib_refl v.mem (node_covBy_iff.mp a.2)) (fun _ _ _ h₁ h₂ => T.sib_trans h₁ h₂) (fun _ _ hab
    hba => Subtype.ext (Node.ext (T.sib_antisymm hab hba))) (fun a b => T.sib_total v.mem
    (node_covBy_iff.mp a.2) (node_covBy_iff.mp b.2))
@[simp, grind =] theorem sibLe_toOrderedTree_iff {T : FinOrderedTree} {v : T.toOrderedTree} (w₁ w₂ :
  { w : T.toOrderedTree // v ⋖ w }) : T.toOrderedTree.sibLe w₁ w₂ ↔ (w₁.1.val, w₂.1.val) ∈
  T.sibPairs := Iff.rfl
section TreeMetrics
variable (T : FinOrderedTree)
/-- Computable node height on natural-number labels of `T`. -/
def nodeHeightNat (v : ℕ) : ℕ := (T.nodes.filter fun u => (u, v) ∈ T.ancPairs).card
theorem nodeHeight_eq_nodeHeightNat (v : T.toOrderedTree) : nodeHeight v = T.nodeHeightNat (Node.val
    v) := by
  let s := T.nodes.filter fun u => (u, Node.val v) ∈ T.ancPairs
  let f : { u : ℕ // u ∈ s } → T.toOrderedTree := fun u => ⟨u.1, (Finset.mem_filter.mp u.2).1⟩
  have hinj : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (Node.val (T := T)) h)
  have hset : Set.Iic v = Set.range f := Set.ext fun x => ⟨fun hxv => ⟨⟨Node.val x,
    Finset.mem_filter.mpr ⟨Node.mem x, hxv⟩⟩, rfl⟩, fun ⟨u, hu⟩ => hu ▸ (Finset.mem_filter.mp
    u.2).2⟩
  rw [nodeHeight_def, hset, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
    Fintype.card_coe]; rfl
/-- Height `\mathrm{ht}(T)` of a concrete finite ordered tree. -/
noncomputable def height : ℕ := treeHeight T.toOrderedTree
theorem height_def : T.height = treeHeight T.toOrderedTree := rfl
theorem one_le_height : 1 ≤ T.height := one_le_treeHeight T.toOrderedTree
/-- Branching `\mathrm{br}(T)` of a concrete finite ordered tree. -/
noncomputable def branching : ℕ := treeBranching T.toOrderedTree
theorem branching_def : T.branching = treeBranching T.toOrderedTree := rfl
/-- Subtype of maximum-height leaves of a concrete finite ordered tree `T`. -/
abbrev TopLeaf : Type := { w : T.toOrderedTree // nodeHeight w = treeHeight T.toOrderedTree }
end TreeMetrics
section OfEquiv
variable {S : OrderedTree.{u₁}}
/-- Ancestor relation on `nodes` transported from `S` along `e`. -/
noncomputable def ofEquivAnc (nodes : Finset ℕ) (e : { x : ℕ // x ∈ nodes } ≃ S) : Finset (ℕ × ℕ) :=
  @Finset.filter (ℕ × ℕ) (fun p => ∃ (hx : p.1 ∈ nodes) (hy : p.2 ∈ nodes), e ⟨p.1, hx⟩ ≤ e ⟨p.2,
  hy⟩) (Classical.decPred _) (nodes ×ˢ nodes)
/-- Sibling relation on `nodes` transported from `S` along `e`. -/
noncomputable def ofEquivSib (nodes : Finset ℕ) (e : { x : ℕ // x ∈ nodes } ≃ S) : Finset (ℕ × ℕ) :=
  @Finset.filter (ℕ × ℕ) (fun p => ∃ (v : S) (hx : p.1 ∈ nodes) (hy : p.2 ∈ nodes) (hc₁ : v ⋖ e
  ⟨p.1, hx⟩) (hc₂ : v ⋖ e ⟨p.2, hy⟩), S.sibLe ⟨e ⟨p.1, hx⟩, hc₁⟩ ⟨e ⟨p.2, hy⟩, hc₂⟩)
  (Classical.decPred _) (nodes ×ˢ nodes)
theorem mem_ofEquivAnc_iff {nodes : Finset ℕ} {e : { x : ℕ // x ∈ nodes } ≃ S} {p : ℕ × ℕ} : p ∈
    ofEquivAnc nodes e ↔ ∃ (hx : p.1 ∈ nodes) (hy : p.2 ∈ nodes), e ⟨p.1, hx⟩ ≤ e ⟨p.2, hy⟩ := by
  classical
  exact (@Finset.mem_filter _ _ (Classical.decPred _) (nodes ×ˢ nodes) p).trans ⟨fun ⟨_, h⟩ => h,
    fun ⟨hx, hy, h⟩ => ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hx, hy, h⟩⟩
theorem mem_ofEquivSib_iff {nodes : Finset ℕ} {e : { x : ℕ // x ∈ nodes } ≃ S} {p : ℕ × ℕ} : p ∈
    ofEquivSib nodes e ↔ ∃ (v : S) (hx : p.1 ∈ nodes) (hy : p.2 ∈ nodes) (hc₁ : v ⋖ e ⟨p.1, hx⟩)
    (hc₂ : v ⋖ e ⟨p.2, hy⟩), S.sibLe ⟨e ⟨p.1, hx⟩, hc₁⟩ ⟨e ⟨p.2, hy⟩, hc₂⟩ := by
  classical
  exact (@Finset.mem_filter _ _ (Classical.decPred _) (nodes ×ˢ nodes) p).trans ⟨fun ⟨_, h⟩ => h,
    fun ⟨v, hx, hy, c₁, c₂, h⟩ => ⟨Finset.mem_product.mpr ⟨hx, hy⟩, v, hx, hy, c₁, c₂, h⟩⟩
theorem isFinCovBy_ofEquivAnc_iff {nodes : Finset ℕ} {e : { x : ℕ // x ∈ nodes } ≃ S} {v w : ℕ} (hv
    : v ∈ nodes) (hw : w ∈ nodes) : isFinCovBy (ofEquivAnc nodes e) v w ↔ e ⟨v, hv⟩ ⋖ e ⟨w, hw⟩ :=
  ⟨fun ⟨ha, hne, hc⟩ => let ⟨_, _, hle⟩ := mem_ofEquivAnc_iff.mp ha;
    ⟨lt_of_le_of_ne hle fun h => hne (congrArg Subtype.val (e.injective h)), fun z hvz hzw =>
      let ⟨zn, hzn⟩ := e.surjective z;
      (hc zn.1 (mem_ofEquivAnc_iff.mpr ⟨hv, zn.2, hzn.symm ▸ hvz.le⟩) (mem_ofEquivAnc_iff.mpr ⟨zn.2,
        hw, hzn.symm ▸ hzw.le⟩)).elim (fun hzv => ne_of_gt hvz (hzn ▸ congrArg e (Subtype.ext hzv)))
        fun hzw' => ne_of_lt hzw (hzn ▸ congrArg e (Subtype.ext hzw'))⟩,
    fun hvw => ⟨mem_ofEquivAnc_iff.mpr ⟨hv, hw, hvw.le⟩, fun h => ne_of_lt hvw.lt (by subst h; rfl),
      fun z h₁ h₂ => if hzv : z = v then Or.inl hzv else
        let ⟨_, _, l₁⟩ := mem_ofEquivAnc_iff.mp h₁; let ⟨_, _, l₂⟩ := mem_ofEquivAnc_iff.mp h₂;
        Classical.byContradiction fun hn => hvw.2 (lt_of_le_of_ne l₁ fun h => hzv (congrArg
          Subtype.val (e.injective h)).symm) (lt_of_le_of_ne l₂ fun h => hn (Or.inr (congrArg
          Subtype.val (e.injective h))))⟩⟩
/-- Build a `FinOrderedTree` on `nodes` by transporting an `OrderedTree` along `e`. -/
noncomputable def ofEquiv (nodes : Finset ℕ) (e : { x : ℕ // x ∈ nodes } ≃ S) : FinOrderedTree where
  nodes := nodes; ancPairs := ofEquivAnc nodes e; sibPairs := ofEquivSib nodes e
  nodes_nonempty := ⟨(e.symm (Classical.arbitrary S)).1, (e.symm (Classical.arbitrary S)).2⟩
  anc_mem _ hp := ⟨(mem_ofEquivAnc_iff.mp hp).1, (mem_ofEquivAnc_iff.mp hp).2.1⟩
  anc_refl _ hv := mem_ofEquivAnc_iff.mpr ⟨hv, hv, le_rfl⟩
  anc_antisymm _ _ h₁ h₂ := congrArg Subtype.val (e.injective (le_antisymm (mem_ofEquivAnc_iff.mp
    h₁).2.2 (mem_ofEquivAnc_iff.mp h₂).2.2))
  anc_trans _ _ _ h₁ h₂ := mem_ofEquivAnc_iff.2 ⟨(mem_ofEquivAnc_iff.1 h₁).1, (mem_ofEquivAnc_iff.1
    h₂).2.1, (mem_ofEquivAnc_iff.1 h₁).2.2.trans (mem_ofEquivAnc_iff.1 h₂).2.2⟩
  anc_common v w hv hw := (IsTreePoset.exists_common_pred (e ⟨v, hv⟩) (e ⟨w, hw⟩)).elim fun u ⟨hu₁,
    hu₂⟩ => ⟨(e.symm u).1, (e.symm u).2, mem_ofEquivAnc_iff.mpr ⟨(e.symm u).2, hv,
    (e.apply_symm_apply u).symm ▸ hu₁⟩, mem_ofEquivAnc_iff.mpr ⟨(e.symm u).2, hw,
    (e.apply_symm_apply u).symm ▸ hu₂⟩⟩
  anc_pred_total _ _ _ h₁ h₂ := ((IsTreePoset.pred_total (mem_ofEquivAnc_iff.mp h₁).2.2
    (mem_ofEquivAnc_iff.mp h₂).2.2)).imp (fun h => mem_ofEquivAnc_iff.mpr ⟨(mem_ofEquivAnc_iff.mp
    h₁).1, (mem_ofEquivAnc_iff.mp h₂).1, h⟩) fun h => mem_ofEquivAnc_iff.mpr ⟨(mem_ofEquivAnc_iff.mp
    h₂).1, (mem_ofEquivAnc_iff.mp h₁).1, h⟩
  sib_support _ hp := (mem_ofEquivSib_iff.mp hp).elim fun v ⟨hx, hy, c₁, c₂, _⟩ => ⟨(e.symm v).1,
    (e.symm v).2, (isFinCovBy_ofEquivAnc_iff (e.symm v).2 hx).mpr ((e.apply_symm_apply v).symm ▸
    c₁), (isFinCovBy_ofEquivAnc_iff (e.symm v).2 hy).mpr ((e.apply_symm_apply v).symm ▸ c₂)⟩
  sib_refl v _ hv hc := (mem_ofEquivAnc_iff.mp hc.1).2.elim fun hw _ => mem_ofEquivSib_iff.mpr ⟨e
    ⟨v, hv⟩, hw, hw, (isFinCovBy_ofEquivAnc_iff hv hw).mp hc, (isFinCovBy_ofEquivAnc_iff hv hw).mp
    hc, (S.immSuccLinearOrder _).le_refl _⟩
  sib_antisymm _ _ h₁ h₂ := (mem_ofEquivSib_iff.mp h₁).elim fun v₁ ⟨_, _, c₁, _, s₁⟩ =>
    (mem_ofEquivSib_iff.mp h₂).elim fun _ ⟨_, _, _, d₁, s₂⟩ => congrArg Subtype.val (e.injective
    (congrArg Subtype.val ((S.immSuccLinearOrder v₁).le_antisymm _ _ s₁ (sibLe_cast
    (covBy_left_unique d₁ c₁) rfl rfl s₂))))
  sib_trans _ _ _ hs₁ hs₂ := (mem_ofEquivSib_iff.mp hs₁).elim fun v₁ ⟨hw₁, _, c₁, c₂, s₁⟩ =>
    (mem_ofEquivSib_iff.mp hs₂).elim fun _ ⟨_, hw₃, g₂, g₃, s₂⟩ => mem_ofEquivSib_iff.mpr ⟨v₁, hw₁,
    hw₃, c₁, covBy_left_unique g₂ c₂ ▸ g₃, (S.immSuccLinearOrder v₁).le_trans _ _ _ s₁ (sibLe_cast
    (covBy_left_unique g₂ c₂) rfl rfl s₂)⟩
  sib_total v _ _ hv hc₁ hc₂ := (mem_ofEquivAnc_iff.mp hc₁.1).2.elim fun hw₁ _ =>
    (mem_ofEquivAnc_iff.mp hc₂.1).2.elim fun hw₂ _ => ((S.immSuccLinearOrder (e ⟨v, hv⟩)).le_total
    ⟨_, (isFinCovBy_ofEquivAnc_iff hv hw₁).mp hc₁⟩ ⟨_, (isFinCovBy_ofEquivAnc_iff hv hw₂).mp
    hc₂⟩).imp (fun h => mem_ofEquivSib_iff.mpr ⟨e ⟨v, hv⟩, hw₁, hw₂, _, _, h⟩) fun h =>
    mem_ofEquivSib_iff.mpr ⟨e ⟨v, hv⟩, hw₂, hw₁, _, _, h⟩
/-- Canonical isomorphism `S ≅ (ofEquiv nodes e).toOrderedTree`. -/
noncomputable def isoOfEquiv (nodes : Finset ℕ) (e : { x : ℕ // x ∈ nodes } ≃ S) : OrderedTreeIso S
    (ofEquiv nodes e).toOrderedTree :=
  let eqv : S ≃ (ofEquiv nodes e).toOrderedTree := ⟨fun s => ⟨(e.symm s).1, (e.symm s).2⟩, fun x =>
    e ⟨Node.val x, Node.mem x⟩, e.apply_symm_apply, fun _ => Node.ext (congrArg Subtype.val
    (e.symm_apply_apply _))⟩
  OrderedTreeIso.ofOrderEquiv eqv
    (fun x y => by
      change ((e.symm x).1, (e.symm y).1) ∈ ofEquivAnc nodes e ↔ x ≤ y; rw [mem_ofEquivAnc_iff]
      exact ⟨fun ⟨_, _, h⟩ => by simpa using h, fun h => ⟨(e.symm x).2, (e.symm y).2, by simpa⟩⟩)
    (by intro v w₁ w₂ hsib
        have hcov : ∀ w : { u : S // v ⋖ u }, eqv v ⋖ eqv w.1 := fun w =>
          node_covBy_iff.mpr ((isFinCovBy_ofEquivAnc_iff (e.symm v).2 (e.symm w.1).2).mpr (by simpa
            using w.2))
        refine (lexLe_immSucc_iff (T := (ofEquiv nodes e).toOrderedTree) ⟨eqv w₁.1, hcov w₁⟩ ⟨eqv
          w₂.1, hcov w₂⟩).mpr ?_; change ((e.symm w₁.1).1, (e.symm w₂.1).1) ∈ ofEquivSib nodes e
        exact mem_ofEquivSib_iff.mpr ⟨v, (e.symm w₁.1).2, (e.symm w₂.1).2,
          by simpa using w₁.2, by simpa using w₂.2,
          sibLe_cast rfl (e.apply_symm_apply w₁.1).symm (e.apply_symm_apply w₂.1).symm hsib⟩)
end OfEquiv
theorem isFinCovBy_filter_keep {T : FinOrderedTree} {keep : Finset ℕ} (hdown : ∀ ⦃u v : ℕ⦄, (u, v) ∈
  T.ancPairs → v ∈ keep → u ∈ keep) {v w : ℕ} (hv : v ∈ keep) (hw : w ∈ keep) : isFinCovBy
  (T.ancPairs.filter fun p => p.1 ∈ keep ∧ p.2 ∈ keep) v w ↔ isFinCovBy T.ancPairs v w := ⟨fun ⟨ha,
  hne', hc⟩ => ⟨(Finset.mem_filter.mp ha).1, hne', fun z h₁ h₂ => hc z (Finset.mem_filter.mpr ⟨h₁,
  hv, hdown h₂ hw⟩) (Finset.mem_filter.mpr ⟨h₂, hdown h₂ hw, hw⟩)⟩, fun ⟨ha, hne', hc⟩ =>
  ⟨Finset.mem_filter.mpr ⟨ha, hv, hw⟩, hne', fun z h₁ h₂ => hc z (Finset.mem_filter.mp h₁).1
  (Finset.mem_filter.mp h₂).1⟩⟩
/-- Induced `FinOrderedTree` on any non-empty downward-closed subset `keep ⊆ T.nodes`. -/
def inducedDownwardClosed (T : FinOrderedTree) (keep : Finset ℕ) (hne : keep.Nonempty) (hsub : keep
    ⊆ T.nodes) (hdown : ∀ ⦃u v : ℕ⦄, (u, v) ∈ T.ancPairs → v ∈ keep → u ∈ keep) : FinOrderedTree
    where
  nodes := keep; nodes_nonempty := hne
  ancPairs := T.ancPairs.filter fun p => p.1 ∈ keep ∧ p.2 ∈ keep
  sibPairs := T.sibPairs.filter fun p => p.1 ∈ keep ∧ p.2 ∈ keep
  anc_mem _ hp := (Finset.mem_filter.mp hp).2
  anc_refl _ hv := Finset.mem_filter.mpr ⟨T.anc_refl (hsub hv), hv, hv⟩
  anc_antisymm _ _ h₁ h₂ := T.anc_antisymm (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1
  anc_trans _ _ _ h₁ h₂ := Finset.mem_filter.mpr ⟨T.anc_trans (Finset.mem_filter.mp h₁).1
    (Finset.mem_filter.mp h₂).1, (Finset.mem_filter.mp h₁).2.1, (Finset.mem_filter.mp h₂).2.2⟩
  anc_common _ _ hv hw := (T.anc_common (hsub hv) (hsub hw)).elim fun u ⟨_, huv, huw⟩ => ⟨u, hdown
    huv hv, Finset.mem_filter.2 ⟨huv, hdown huv hv, hv⟩, Finset.mem_filter.2 ⟨huw, hdown huv hv,
    hw⟩⟩
  anc_pred_total _ _ _ h₁ h₂ := (T.anc_pred_total (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp
    h₂).1).imp (fun h => Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp h₁).2.1,
    (Finset.mem_filter.mp h₂).2.1⟩) fun h => Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp
    h₂).2.1, (Finset.mem_filter.mp h₁).2.1⟩
  sib_support _ hp := (T.sib_support (Finset.mem_filter.mp hp).1).elim fun v ⟨_, c₁, c₂⟩ => ⟨v,
    hdown c₁.1 (Finset.mem_filter.mp hp).2.1, (isFinCovBy_filter_keep hdown (hdown c₁.1
    (Finset.mem_filter.mp hp).2.1) (Finset.mem_filter.mp hp).2.1).mpr c₁, (isFinCovBy_filter_keep
    hdown (hdown c₁.1 (Finset.mem_filter.mp hp).2.1) (Finset.mem_filter.mp hp).2.2).mpr c₂⟩
  sib_refl _ _ hv hc := Finset.mem_filter.mpr ⟨T.sib_refl (hsub hv) ((isFinCovBy_filter_keep hdown
    hv (Finset.mem_filter.mp hc.1).2.2).mp hc), (Finset.mem_filter.mp hc.1).2.2,
    (Finset.mem_filter.mp hc.1).2.2⟩
  sib_antisymm _ _ h₁ h₂ := T.sib_antisymm (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1
  sib_trans _ _ _ s₁ s₂ := Finset.mem_filter.mpr ⟨T.sib_trans (Finset.mem_filter.mp s₁).1
    (Finset.mem_filter.mp s₂).1, (Finset.mem_filter.mp s₁).2.1, (Finset.mem_filter.mp s₂).2.2⟩
  sib_total _ _ _ hv c₁ c₂ := (T.sib_total (hsub hv) ((isFinCovBy_filter_keep hdown hv
    (Finset.mem_filter.mp c₁.1).2.2).mp c₁) ((isFinCovBy_filter_keep hdown hv (Finset.mem_filter.mp
    c₂.1).2.2).mp c₂)).imp (fun h => Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp c₁.1).2.2,
    (Finset.mem_filter.mp c₂.1).2.2⟩) fun h => Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp
    c₂.1).2.2, (Finset.mem_filter.mp c₁.1).2.2⟩
private theorem lt_height_of_anc {T : FinOrderedTree} {u v : ℕ} (huv : (u, v) ∈ T.ancPairs) (hv_m :
    v ∈ T.nodes) (hv_lt : T.nodeHeightNat v < T.height) : T.nodeHeightNat u < T.height := by
  let un : T.toOrderedTree := ⟨u, (T.anc_mem huv).1⟩; let vn : T.toOrderedTree := ⟨v, hv_m⟩; change
    T.nodeHeightNat (Node.val un) < T.height; rw [← T.nodeHeight_eq_nodeHeightNat un]
  exact (nodeHeight_mono (u := un) (v := vn) huv).trans_lt (by
    rw [T.nodeHeight_eq_nodeHeightNat vn]; exact hv_lt)
/-- Truncation `T* = ∂* T`: deletes top-height leaves when `1 < T.height`, else fixes `T`. -/
noncomputable def truncate (T : FinOrderedTree) : FinOrderedTree :=
  if h : 1 < T.height then T.inducedDownwardClosed (T.nodes.filter fun x => T.nodeHeightNat x <
    T.height)
      (by obtain ⟨r, hr⟩ := exists_bot_of_isTreePoset T.toOrderedTree
          have hset : Set.Iic r = {r} := Set.ext fun x => ⟨fun hx => le_antisymm hx (hr x), fun hx
            => (Set.mem_singleton_iff.mp hx).le⟩
          have hr1 : T.nodeHeightNat (Node.val r) = 1 := by
            rw [← T.nodeHeight_eq_nodeHeightNat r, nodeHeight_def, hset, Set.ncard_singleton]
          exact ⟨Node.val r, Finset.mem_filter.mpr ⟨Node.mem r, hr1 ▸ h⟩⟩)
      (Finset.filter_subset _ _)
      (by intro u v huv hv; exact Finset.mem_filter.mpr ⟨(T.anc_mem huv).1,
            lt_height_of_anc huv (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2⟩) else T
variable {T : FinOrderedTree}
theorem truncate_of_height_le_one (h : T.height ≤ 1) : T.truncate = T := by
  unfold truncate; split_ifs; · omega
  · rfl
theorem mem_truncate_nodes_iff (T : FinOrderedTree) (x : ℕ) : x ∈ T.truncate.nodes ↔ x ∈ T.nodes ∧
    (1 < T.height → T.nodeHeightNat x < T.height) := by
  unfold truncate; split_ifs with h <;> simp [inducedDownwardClosed, h]
theorem truncate_nodes_subset (T : FinOrderedTree) : T.truncate.nodes ⊆ T.nodes := fun x hx =>
  ((T.mem_truncate_nodes_iff x).mp hx).1
theorem truncate_downward_closed {u v : ℕ} (huv : (u, v) ∈ T.ancPairs) (hv : v ∈ T.truncate.nodes) :
    u ∈ T.truncate.nodes := by rw [mem_truncate_nodes_iff] at hv ⊢; exact ⟨(T.anc_mem huv).1, fun
                                 hgt => lt_height_of_anc huv hv.1 (hv.2 hgt)⟩
theorem truncate_ancPairs_iff {u v : ℕ} (hu : u ∈ T.truncate.nodes) (hv : v ∈ T.truncate.nodes) :
    (u, v) ∈ T.truncate.ancPairs ↔ (u, v) ∈ T.ancPairs := by
  have hu' := hu; have hv' := hv; unfold truncate at hu' hv' ⊢; split_ifs at hu' hv' ⊢
  · dsimp [inducedDownwardClosed] at hu' hv' ⊢; exact ⟨fun hp => (Finset.mem_filter.mp hp).1, fun hp
      => Finset.mem_filter.mpr ⟨hp, hu', hv'⟩⟩
  · rfl
theorem truncate_sibPairs_iff {w₁ w₂ : ℕ} (hw₁ : w₁ ∈ T.truncate.nodes) (hw₂ : w₂ ∈
    T.truncate.nodes) : (w₁, w₂) ∈ T.truncate.sibPairs ↔ (w₁, w₂) ∈ T.sibPairs := by
  have h₁ := hw₁; have h₂ := hw₂; unfold truncate at h₁ h₂ ⊢; split_ifs at h₁ h₂ ⊢
  · dsimp [inducedDownwardClosed] at h₁ h₂ ⊢; exact ⟨fun hp => (Finset.mem_filter.mp hp).1, fun hp
      => Finset.mem_filter.mpr ⟨hp, h₁, h₂⟩⟩
  · rfl
/-- Canonical height-preserving inclusion of `T.truncate` into `T`. -/
noncomputable def truncateIncl (T : FinOrderedTree) : HeightPreservingEmbedding
  T.truncate.toOrderedTree T.toOrderedTree := HeightPreservingEmbedding.ofDownwardClosed (fun x =>
  ⟨Node.val x, T.truncate_nodes_subset (Node.mem x)⟩) (fun _ _ h => Node.ext (congrArg (Node.val (T
  := T)) h)) (fun x y => (T.truncate_ancPairs_iff (Node.mem x) (Node.mem y)).symm) (fun y x hy =>
  ⟨⟨Node.val y, T.truncate_downward_closed hy (Node.mem x)⟩, Node.ext rfl⟩) (fun _ w₁ w₂ _ _ hs =>
  (T.truncate_sibPairs_iff (Node.mem w₁.1) (Node.mem w₂.1)).mp hs)
@[simp, grind =] theorem truncateIncl_val (T : FinOrderedTree) (x : T.truncate.toOrderedTree) :
  Node.val (T.truncateIncl x) = Node.val x := rfl
theorem height_truncate_of_one_lt (h : 1 < T.height) : T.truncate.height = T.height - 1 := by
  refine le_antisymm (treeHeight_le_iff.mpr fun x => ?_) ?_
  · have hx := ((T.mem_truncate_nodes_iff (Node.val x)).mp (Node.mem x)).2 h; have hht :=
      (T.truncateIncl.map_height x).symm.trans (T.nodeHeight_eq_nodeHeightNat (T.truncateIncl x));
      rw [truncateIncl_val] at hht; omega
  · obtain ⟨w, hw⟩ := exists_nodeHeight_eq_treeHeight T.toOrderedTree; obtain ⟨p, hpw⟩ :=
      exists_covBy_of_one_lt_nodeHeight (w := w) (hw.symm ▸ h); have hp_ht : nodeHeight p + 1 =
      T.height := (covHt hpw).symm.trans hw; have hp_mem : Node.val p ∈ T.truncate.nodes :=
      (T.mem_truncate_nodes_iff _).mpr
      ⟨Node.mem p, fun _ => by rw [← T.nodeHeight_eq_nodeHeightNat p]; omega⟩
    let p₀ : T.truncate.toOrderedTree := ⟨Node.val p, hp_mem⟩
    have hp₀_ht : nodeHeight p₀ = T.height - 1 := by
      have h₁ := T.truncateIncl.map_height p₀; have heq : T.truncateIncl p₀ = p := Node.ext rfl; rw
        [heq] at h₁; omega
    exact hp₀_ht ▸ nodeHeight_le_treeHeight p₀
@[simp, grind =] theorem height_truncate (T : FinOrderedTree) : T.truncate.height = max 1 (T.height
    - 1) := by by_cases h : 1 < T.height; · rw [height_truncate_of_one_lt h]; omega
               · have h1 : T.height = 1 := le_antisymm (not_lt.mp h) T.one_le_height; rw
                   [truncate_of_height_le_one h1.le, h1]; simp
@[simp, grind =] theorem height_iterate_truncate (k : ℕ) (T : FinOrderedTree) : (truncate^[k]
    T).height = max 1 (T.height - k) := by
  induction k generalizing T with
  | zero => have := T.one_le_height; simp; omega
  | succ k ih => rw [Function.iterate_succ_apply, ih, height_truncate]; omega
@[grind =] theorem height_iterate_truncate_pred (T : FinOrderedTree) :
    (truncate^[T.height - 1] T).height = 1 := by rw [height_iterate_truncate]; omega
end FinOrderedTree
/-- Morphisms in `𝒯`: height-preserving embeddings when `S.height = T.height`. -/
@[ext] structure FinTreeHom (S T : FinOrderedTree) : Type where
  height_eq : S.height = T.height
  /-- Underlying height-preserving embedding. -/
  emb : HeightPreservingEmbedding S.toOrderedTree T.toOrderedTree
namespace FinTreeHom
open FinOrderedTree
variable {R S T : FinOrderedTree}
/-- Identity morphism on a concrete finite ordered tree. -/
def id (T : FinOrderedTree) : FinTreeHom T T := ⟨rfl, HeightPreservingEmbedding.id T.toOrderedTree⟩
/-- Composition of morphisms of concrete finite ordered trees. -/
def comp (g : FinTreeHom S T) (f : FinTreeHom R S) : FinTreeHom R T := ⟨f.height_eq.trans
  g.height_eq, g.emb.comp f.emb⟩
@[simp, grind =] theorem id_comp (f : FinTreeHom S T) : (id T).comp f = f := by ext x; rfl
@[simp, grind =] theorem comp_id (f : FinTreeHom S T) : f.comp (id S) = f := by ext x; rfl
theorem comp_assoc {Q : FinOrderedTree} (h : FinTreeHom S T) (g : FinTreeHom R S) (f : FinTreeHom Q
  R) : (h.comp g).comp f = h.comp (g.comp f) := by ext x; rfl
theorem isEmpty_of_height_ne (h : S.height ≠ T.height) : IsEmpty (FinTreeHom S T) := ⟨fun f => h
  f.height_eq⟩
/-- Equivalence with `HeightPreservingEmbedding` when `S.height = T.height`. -/
def equivEmbOfHeightEq (h : S.height = T.height) : FinTreeHom S T ≃ HeightPreservingEmbedding
  S.toOrderedTree T.toOrderedTree := ⟨FinTreeHom.emb, fun e => ⟨h, e⟩, fun _ => rfl, fun _ => rfl⟩
instance (S T : FinOrderedTree) : Finite (FinTreeHom S T) := Finite.of_injective FinTreeHom.emb fun
  _ _ h => FinTreeHom.ext h
/-- Action of the truncation functor `∂*` on morphisms: restricts `f : S → T` to `S* → T*`. -/
noncomputable def truncate (f : FinTreeHom S T) : FinTreeHom S.truncate T.truncate :=
  have hmem : ∀ x : S.truncate.toOrderedTree,
      Node.val (f.emb (S.truncateIncl x)) ∈ T.truncate.nodes := fun x => by
    rw [T.mem_truncate_nodes_iff]; refine ⟨Node.mem _, fun hgt => ?_⟩
    rw [← T.nodeHeight_eq_nodeHeightNat, f.emb.map_height, S.truncateIncl.map_height, ← f.height_eq]
    have hx_ht := (S.truncateIncl.map_height x).symm.trans (S.nodeHeight_eq_nodeHeightNat
      (S.truncateIncl x))
    rw [S.truncateIncl_val] at hx_ht
    exact hx_ht ▸ ((S.mem_truncate_nodes_iff _).mp (Node.mem x)).2 (f.height_eq.symm ▸ hgt)
  let gFun : S.truncate.toOrderedTree → T.truncate.toOrderedTree := fun x => ⟨Node.val (f.emb
    (S.truncateIncl x)), hmem x⟩
  have hc : ∀ x, T.truncateIncl (gFun x) = f.emb (S.truncateIncl x) := fun _ => Node.ext rfl
  ⟨by rw [height_truncate, height_truncate, f.height_eq],
    ⟨gFun, fun x y h => S.truncateIncl.injective (f.emb.injective ((hc x).symm.trans ((congrArg
      T.truncateIncl h).trans (hc y)))),
      by intro x y hl; exact T.truncateIncl.map_lexLe_iff.mp
           ((hc x).symm ▸ (hc y).symm ▸ f.emb.map_lexLe (S.truncateIncl.map_lexLe hl)),
      by intro x y; apply T.truncateIncl.injective
         rw [hc, T.truncateIncl.map_meet, hc, hc, ← f.emb.map_meet, ← S.truncateIncl.map_meet],
      by intro x; rw [← T.truncateIncl.map_height (gFun x), hc, f.emb.map_height,
           S.truncateIncl.map_height]⟩⟩
@[simp, grind =] theorem truncate_incl_apply (f : FinTreeHom S T) (x : S.truncate.toOrderedTree) :
  T.truncateIncl (f.truncate.emb x) = f.emb (S.truncateIncl x) := Node.ext rfl
@[simp, grind =] theorem truncate_id (T : FinOrderedTree) : (id T).truncate = id T.truncate := by
  ext x : 2; apply T.truncateIncl.injective; simp [id]
@[simp, grind =] theorem truncate_comp (g : FinTreeHom S T) (f : FinTreeHom R S) : (g.comp
    f).truncate = g.truncate.comp f.truncate := by
  ext x : 2; apply T.truncateIncl.injective; simp [comp]
/-- Iterated action `(∂*)^[k]` on morphisms of finite ordered trees. -/
noncomputable def iterateTruncate : ∀ (k : ℕ) {S T : FinOrderedTree},
    FinTreeHom S T → FinTreeHom (FinOrderedTree.truncate^[k] S) (FinOrderedTree.truncate^[k] T)
  | 0, _, _, f => f
  | k + 1, _, _, f => iterateTruncate k f.truncate
@[simp, grind =] theorem iterateTruncate_id (k : ℕ) (T : FinOrderedTree) : iterateTruncate k (id T)
    = id (FinOrderedTree.truncate^[k] T) := by
  induction k generalizing T with
  | zero => rfl
  | succ k ih => exact (congrArg (iterateTruncate k) (truncate_id T)).trans (ih T.truncate)
@[simp, grind =] theorem iterateTruncate_comp (k : ℕ) {R S T : FinOrderedTree} (g : FinTreeHom S T)
    (f : FinTreeHom R S) : iterateTruncate k (g.comp f) = (iterateTruncate k g).comp
    (iterateTruncate k f) := by
  induction k generalizing R S T with
  | zero => rfl
  | succ k ih => exact (congrArg (iterateTruncate k) (truncate_comp g f)).trans (ih _ _)
theorem subsingleton_of_height_eq_one {S T : FinOrderedTree} (h : S.height = 1 ∨ T.height = 1) :
    Subsingleton (FinTreeHom S T) := by
  refine ⟨fun f₁ f₂ => ?_⟩
  have _ : Subsingleton T.toOrderedTree := (subsingleton_iff_treeHeight_eq_one _).mpr (h.elim (fun
    hS => f₁.height_eq.symm.trans hS) _root_.id)
  ext x : 2; exact Subsingleton.elim _ _
/-- Iterating `∂*` `(\mathrm{ht}(S) - 1)` times sends `\mathrm{hom}(S, T)` to a subsingleton. -/
theorem subsingleton_image_iterateTruncate (S T : FinOrderedTree) (A : Set (FinTreeHom S T)) :
    (iterateTruncate (S.height - 1) '' A).Subsingleton := by
  rintro _ ⟨f₁, _, rfl⟩ _ ⟨f₂, _, rfl⟩; have _ := subsingleton_of_height_eq_one (T :=
    FinOrderedTree.truncate^[S.height - 1] T) (Or.inl (height_iterate_truncate_pred S)); exact
    Subsingleton.elim _ _
end FinTreeHom
/-! ### Top-Layer Leaf Extensions and Morphism Lifting -/
namespace FinOrderedTree
/-- Extended node carrier attaching `childCount w` new leaves above each top-height leaf `w`. -/
@[ext] structure ExtNode (T' : FinOrderedTree) (childCount : T'.TopLeaf → ℕ) : Type where
  /-- Disjoint union of base nodes and newly attached top-layer children. -/
  sum : T'.toOrderedTree ⊕ Σ w : T'.TopLeaf, Fin (childCount w)
instance (T' : FinOrderedTree) (childCount : T'.TopLeaf → ℕ) : PartialOrder (ExtNode T' childCount)
    where
  le x y := x.sum.elim (fun a => y.sum.elim (a ≤ ·) fun q => a ≤ q.1.1) fun p => y.sum.elim (fun _
    => False) (p = ·)
  le_refl x := by rcases x with ⟨_ | _⟩ <;> first | exact le_rfl | exact rfl
  le_trans := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ ⟨_ | _⟩ h₁ h₂ <;> first | contradiction | exact h₁.trans h₂ | exact h₂ ▸
      h₁
  le_antisymm := by
    rintro ⟨a | p⟩ ⟨b | q⟩ h₁ h₂ <;> first
      | contradiction | exact congrArg ExtNode.mk (congrArg Sum.inl (le_antisymm h₁ h₂))
      | exact congrArg ExtNode.mk (congrArg Sum.inr h₁)
private def extProj {T' : FinOrderedTree} {childCount : T'.TopLeaf → ℕ} (x : ExtNode T' childCount)
  : T'.toOrderedTree := x.sum.elim _root_.id fun q => q.1.1
private theorem ext_inl_le_iff {T' : FinOrderedTree} {childCount : T'.TopLeaf → ℕ} {a :
  T'.toOrderedTree} {x : ExtNode T' childCount} : (⟨Sum.inl a⟩ : ExtNode T' childCount) ≤ x ↔ a ≤
  extProj x := by rcases x with ⟨_ | _⟩ <;> rfl
instance (T' : FinOrderedTree) (childCount : T'.TopLeaf → ℕ) : IsTreePoset (ExtNode T' childCount)
    where
  finite := by
    let _ : Fintype T'.TopLeaf := Fintype.ofFinite _; let _ : Fintype T'.toOrderedTree :=
      Fintype.ofFinite _; exact Finite.of_injective ExtNode.sum fun _ _ h => congrArg ExtNode.mk h
  nonempty := ⟨⟨Sum.inl (Classical.arbitrary T'.toOrderedTree)⟩⟩
  exists_common_pred x y := ⟨⟨Sum.inl (treeMeet (extProj x) (extProj y))⟩, ext_inl_le_iff.mpr
    (treeMeet_le_left _ _), ext_inl_le_iff.mpr (treeMeet_le_right _ _)⟩
  pred_total := by rintro ⟨b | q⟩ ⟨a₁ | p₁⟩ ⟨a₂ | p₂⟩ h₁ h₂ <;> first
                     | contradiction | exact IsTreePoset.pred_total (α := T'.toOrderedTree) h₁ h₂
                     | exact Or.inl (h₂.symm ▸ h₁) | exact Or.inr (h₁.symm ▸ h₂)
section ExtImplicit
variable {T' : FinOrderedTree} {childCount : T'.TopLeaf → ℕ}
private theorem ext_inl_covBy_inl {a b : T'.toOrderedTree} : (⟨Sum.inl a⟩ : ExtNode T' childCount) ⋖
    ⟨Sum.inl b⟩ ↔ a ⋖ b := by
  refine ⟨fun h => ⟨lt_of_le_of_ne h.le fun he => ne_of_lt h.lt (by subst he; rfl),
    fun c hac hcb => @h.2 ⟨Sum.inl c⟩ (lt_of_le_of_ne hac.le fun he => ne_of_lt hac (Sum.inl.inj
      (congrArg ExtNode.sum he))) (lt_of_le_of_ne hcb.le fun he => ne_of_lt hcb (Sum.inl.inj
      (congrArg ExtNode.sum he)))⟩,
    fun h => ⟨lt_of_le_of_ne h.le fun he => ne_of_lt h.lt (Sum.inl.inj (congrArg ExtNode.sum he)),
      ?_⟩⟩
  rintro ⟨c | _⟩ hac hcb
  · exact h.2 (lt_of_le_of_ne hac.le fun he => ne_of_lt hac (by subst he; rfl))
      (lt_of_le_of_ne hcb.le fun he => ne_of_lt hcb (by subst he; rfl))
  · exact hcb.le
theorem ext_inl_covBy_inr {a : T'.toOrderedTree} {w : T'.TopLeaf} {i : Fin (childCount w)} :
    (⟨Sum.inl a⟩ : ExtNode T' childCount) ⋖ ⟨Sum.inr ⟨w, i⟩⟩ ↔ a = w.1 := by
  refine ⟨fun h => eq_of_le_of_not_lt h.le fun hlt => @h.2 ⟨Sum.inl w.1⟩ (lt_of_le_of_ne hlt.le fun
    he => ne_of_lt hlt (Sum.inl.inj (congrArg ExtNode.sum he))) (lt_of_le_of_ne (le_rfl : w.1 ≤ w.1)
    fun he => nomatch congrArg ExtNode.sum he), ?_⟩
  rintro rfl
  refine ⟨lt_of_le_of_ne (le_rfl : w.1 ≤ w.1) (fun he => nomatch congrArg ExtNode.sum he), ?_⟩
  rintro ⟨c | q⟩ h₁ h₂
  · have hwc : w.1 < c := lt_of_le_of_ne h₁.le fun he => ne_of_lt h₁ (ExtNode.ext (congrArg Sum.inl
      he))
    exact ne_of_gt hwc (isTreeLeaf_iff.mp (isTreeLeaf_of_nodeHeight_eq_treeHeight w.2) hwc.le)
  · exact ne_of_lt h₂ (congrArg ExtNode.mk (congrArg Sum.inr h₂.le))
private theorem ext_not_inr_covBy {p : Σ w : T'.TopLeaf, Fin (childCount w)} {y : ExtNode T'
    childCount} : ¬ ((⟨Sum.inr p⟩ : ExtNode T' childCount) ⋖ y) := by
  intro h; rcases y with ⟨b | q⟩; · exact h.le
  · exact ne_of_lt h.lt (congrArg ExtNode.mk (congrArg Sum.inr h.le))
private theorem ext_no_mixed_covBy {x : ExtNode T' childCount} {b : T'.toOrderedTree} {q : Σ w :
    T'.TopLeaf, Fin (childCount w)} (hb : x ⋖ ⟨Sum.inl b⟩) (hq : x ⋖ ⟨Sum.inr q⟩) : False := by
  rcases x with ⟨a | p⟩
  · obtain ⟨w, _⟩ := q; obtain rfl := ext_inl_covBy_inr.mp hq; have hcb := ext_inl_covBy_inl.mp hb;
      exact ne_of_gt hcb.lt (isTreeLeaf_iff.mp (isTreeLeaf_of_nodeHeight_eq_treeHeight w.2) hcb.le)
  · exact ext_not_inr_covBy hb
/-- Sibling relation on immediate successors of `x` in `ExtNode T' childCount`. -/
def extSibRel {x : ExtNode T' childCount} (y₁ y₂ : { y : ExtNode T' childCount // x ⋖ y }) : Prop :=
  y₁.1.sum.elim (fun b₁ => y₂.1.sum.elim (fun b₂ => (Node.val b₁, Node.val b₂) ∈ T'.sibPairs) fun _
  => False) fun p₁ => y₂.1.sum.elim (fun _ => False) fun p₂ => p₁.2.1 ≤ p₂.2.1
instance {x : ExtNode T' childCount} :
    DecidableRel (extSibRel (T' := T') (childCount := childCount) (x := x)) := fun y₁ y₂ => by
  unfold extSibRel; rcases y₁.1.sum with _ | _ <;> rcases y₂.1.sum with _ | _ <;>
    dsimp only [Sum.elim] <;> exact inferInstance
private theorem nodeHeight_ext_inl (a : T'.toOrderedTree) : nodeHeight (⟨Sum.inl a⟩ : ExtNode T'
    childCount) = nodeHeight a := by
  let ι : T'.toOrderedTree → ExtNode T' childCount := fun u => ⟨Sum.inl u⟩
  have hinj : Function.Injective ι := fun _ _ h => Sum.inl.inj (congrArg ExtNode.sum h)
  have hset : Set.Iic (ι a) = ι '' Set.Iic a := Set.ext fun x => by
    rcases x with ⟨b | _⟩; · exact ⟨fun h => ⟨b, h, rfl⟩, fun ⟨_, hu, he⟩ => by cases he; exact hu⟩
    · exact ⟨False.elim, fun ⟨_, _, he⟩ => nomatch congrArg ExtNode.sum he⟩
  rw [nodeHeight_def, nodeHeight_def, hset, Set.ncard_image_of_injective _ hinj]
private theorem nodeHeight_ext_inr (w : T'.TopLeaf) (i : Fin (childCount w)) : nodeHeight (⟨Sum.inr
    ⟨w, i⟩⟩ : ExtNode T' childCount) = T'.height + 1 := by
  have hc : (⟨Sum.inl w.1⟩ : ExtNode T' childCount) ⋖ ⟨Sum.inr ⟨w, i⟩⟩ := ext_inl_covBy_inr.mpr rfl;
    rw [covHt hc, nodeHeight_ext_inl, w.2, height_def]
/-- Stride for distinct natural-number labels of attached top-layer children. -/
noncomputable def extStride (childCount : T'.TopLeaf → ℕ) : ℕ := (@Finset.univ T'.TopLeaf
  (Fintype.ofFinite _)).sup childCount + 1
/-- Injective natural-number label map on `ExtNode T' childCount`. -/
noncomputable def extLabel (childCount : T'.TopLeaf → ℕ) (x : ExtNode T' childCount) : ℕ :=
  x.sum.elim (Node.val (T := T')) fun ⟨w, i⟩ => (T'.nodes.max' T'.nodes_nonempty + 1) + Node.val w.1
  * extStride childCount + i.1
private theorem extLabel_injective : Function.Injective (extLabel childCount) := by
  rintro ⟨a₁ | ⟨w₁, i₁⟩⟩ ⟨a₂ | ⟨w₂, i₂⟩⟩ h <;> dsimp [extLabel, Sum.elim] at h
  · exact congrArg ExtNode.mk (congrArg Sum.inl (Node.ext h))
  · have := Finset.le_max' T'.nodes _ (Node.mem a₁); omega
  · have := Finset.le_max' T'.nodes _ (Node.mem a₂); omega
  · have hb : ∀ (w : T'.TopLeaf) (i : Fin (childCount w)), i.1 < extStride childCount := fun w i =>
      Nat.lt_succ_of_le ((Nat.le_of_lt i.2).trans (@Finset.le_sup _ _ _ _ (@Finset.univ T'.TopLeaf
      (Fintype.ofFinite _)) childCount w (@Finset.mem_univ _ (Fintype.ofFinite _) w)))
    have := hb w₁ i₁; have := hb w₂ i₂
    have hu : Node.val w₁.1 = Node.val w₂.1 := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;>
        (have hm := Nat.mul_le_mul_right (extStride childCount) ‹_›; rw [Nat.succ_mul] at hm; omega)
    have hw : w₁ = w₂ := Subtype.ext (Node.ext hu); subst hw
    exact congrArg ExtNode.mk (congrArg Sum.inr (congrArg (Sigma.mk w₁) (Fin.ext (by omega))))
end ExtImplicit
/-- Bundled `OrderedTree` for the top-layer leaf extension of `T'`. -/
def extOrderedTree (T' : FinOrderedTree) (childCount : T'.TopLeaf → ℕ) : OrderedTree.{0} where
  Carrier := ExtNode T' childCount
  immSuccLinearOrder x := mkLinearOrderOfRel (extSibRel (x := x))
      (by rintro ⟨⟨b | _⟩, hy⟩
          · rcases x with ⟨a | _⟩
            · exact T'.sib_refl (Node.mem a) (node_covBy_iff.mp (ext_inl_covBy_inl.mp hy))
            · exact False.elim (ext_not_inr_covBy hy)
          · exact le_rfl)
      (by rintro ⟨⟨_ | _⟩, _⟩ ⟨⟨_ | _⟩, _⟩ ⟨⟨_ | _⟩, _⟩ r₁₂ r₂₃ <;> first
            | contradiction | exact T'.sib_trans r₁₂ r₂₃ | exact Nat.le_trans r₁₂ r₂₃)
      (by rintro ⟨⟨b₁ | ⟨w₁, i₁⟩⟩, h₁⟩ ⟨⟨b₂ | ⟨w₂, i₂⟩⟩, h₂⟩ r₁₂ r₂₁ <;> try contradiction
          · exact Subtype.ext (ExtNode.ext (congrArg Sum.inl (Node.ext (T'.sib_antisymm r₁₂ r₂₁))))
          · rcases x with ⟨a | _⟩
            · have hw : w₁ = w₂ := Subtype.ext ((ext_inl_covBy_inr.mp h₁).symm.trans
                (ext_inl_covBy_inr.mp h₂)); subst hw; exact Subtype.ext (congrArg ExtNode.mk
                (congrArg Sum.inr (congrArg (Sigma.mk w₁) (Fin.ext (Nat.le_antisymm r₁₂ r₂₁)))))
            · exact False.elim (ext_not_inr_covBy h₁))
      (by rintro ⟨⟨b₁ | p₁⟩, h₁⟩ ⟨⟨b₂ | p₂⟩, h₂⟩ <;> first
            | exact False.elim (ext_no_mixed_covBy h₁ h₂)
            | exact False.elim (ext_no_mixed_covBy h₂ h₁) | exact Nat.le_total _ _
            | (rcases x with ⟨a | _⟩;
               · exact T'.sib_total (Node.mem a) (node_covBy_iff.mp (ext_inl_covBy_inl.mp h₁))
                   (node_covBy_iff.mp (ext_inl_covBy_inl.mp h₂))
               · exact False.elim (ext_not_inr_covBy h₁)))
section ExtExplicit
variable (T' : FinOrderedTree) (childCount : T'.TopLeaf → ℕ)
private theorem treeHeight_extOrderedTree (hpos : ∃ w, 0 < childCount w) : treeHeight
    (extOrderedTree T' childCount) = T'.height + 1 := by
  change treeHeight (ExtNode T' childCount) = T'.height + 1
  refine le_antisymm (treeHeight_le_iff.mpr fun x => ?_) ?_
  · rcases x with ⟨a | ⟨w, i⟩⟩
    · rw [nodeHeight_ext_inl]; exact (nodeHeight_le_treeHeight a).trans (Nat.le_succ _)
    · rw [nodeHeight_ext_inr]
  · obtain ⟨w, hw⟩ := hpos; exact nodeHeight_ext_inr (childCount := childCount) w ⟨0, hw⟩ ▸
      nodeHeight_le_treeHeight (⟨Sum.inr ⟨w, ⟨0, hw⟩⟩⟩ : ExtNode T' childCount)
/-- Node Finset for `extendTopLayer`. -/
noncomputable def extNodes : Finset ℕ := (@Finset.univ (ExtNode T' childCount) (Fintype.ofFinite
  _)).image (extLabel childCount)
/-- Node bijection for `extendTopLayer`. -/
noncomputable def extEquiv : { x : ℕ // x ∈ extNodes T' childCount } ≃ extOrderedTree T' childCount
    where
  toFun x := Classical.choose (Finset.mem_image.mp x.2)
  invFun s := ⟨extLabel childCount s, Finset.mem_image.mpr ⟨s, @Finset.mem_univ _ (Fintype.ofFinite
    _) s, rfl⟩⟩
  left_inv x := by exact Subtype.ext (Classical.choose_spec (Finset.mem_image.mp x.2)).2
  right_inv s := by exact extLabel_injective (Classical.choose_spec (Finset.mem_image.mp
    (Finset.mem_image.mpr ⟨s, @Finset.mem_univ _ (Fintype.ofFinite _) s, rfl⟩))).2
/-- Deterministic top-layer leaf extension attaching `childCount w` ordered children above `w`. -/
noncomputable def extendTopLayer : FinOrderedTree := ofEquiv (extNodes T' childCount) (extEquiv T'
  childCount)
/-- Canonical ordered-tree isomorphism for `extendTopLayer`. -/
noncomputable def isoExtendTopLayer : OrderedTreeIso (extOrderedTree T' childCount)
  (T'.extendTopLayer childCount).toOrderedTree := isoOfEquiv (extNodes T' childCount) (extEquiv T'
  childCount)
@[simp, grind =] theorem height_extendTopLayer (hpos : ∃ w, 0 < childCount w) : (T'.extendTopLayer
  childCount).height = T'.height + 1 := (isoExtendTopLayer T' childCount).treeHeight_eq.symm.trans
  (treeHeight_extOrderedTree T' childCount hpos)
/-- Truncating `T'.extendTopLayer childCount` recovers `T'` literally (`T* = T'`). -/
@[simp, grind =] theorem truncate_extendTopLayer (hpos : ∃ w, 0 < childCount w) : (T'.extendTopLayer
    childCount).truncate = T' := by
  let V := T'.extendTopLayer childCount; let iso := isoExtendTopLayer T' childCount; have hV_ht :
    V.height = T'.height + 1 := height_extendTopLayer T' childCount hpos
  have hgt : 1 < V.height := by have := T'.one_le_height; omega
  have hiso_ht : ∀ s : ExtNode T' childCount, V.nodeHeightNat (extLabel childCount s) = nodeHeight s
    := fun s => (V.nodeHeight_eq_nodeHeightNat (iso.toHom s)).symm.trans (iso.toHom.map_height s)
  have hnodes : V.truncate.nodes = T'.nodes := Finset.ext fun x => by
    rw [V.mem_truncate_nodes_iff]; constructor
    · rintro ⟨hx_mem, hx_lt⟩; obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx_mem; have hs := hx_lt
        hgt; rw [hiso_ht s, hV_ht] at hs
      rcases s with ⟨a | ⟨w, i⟩⟩; · exact Node.mem a
      · rw [nodeHeight_ext_inr] at hs; omega
    · intro hx; let a : T'.toOrderedTree := ⟨x, hx⟩; let s : ExtNode T' childCount := ⟨Sum.inl a⟩
      refine ⟨Finset.mem_image.mpr ⟨s, @Finset.mem_univ _ (Fintype.ofFinite _) s, rfl⟩, fun _ => ?_⟩
      change V.nodeHeightNat (extLabel childCount s) < V.height; rw [hiso_ht s, hV_ht]
      exact (nodeHeight_ext_inl a).symm ▸ Nat.lt_succ_of_le (nodeHeight_le_treeHeight a)
  have heqv : ∀ (u : ℕ) (hu : u ∈ V.nodes) (hu' : u ∈ T'.nodes), extEquiv T' childCount ⟨u, hu⟩ =
    ⟨Sum.inl ⟨u, hu'⟩⟩ := fun u hu _ => extLabel_injective (Classical.choose_spec
    (Finset.mem_image.mp hu)).2
  refine FinOrderedTree.ext hnodes (Finset.ext fun ⟨x, y⟩ => ?_) (Finset.ext fun ⟨w₁, w₂⟩ => ?_)
  · refine ⟨fun hxy => ?_, fun hxy => ?_⟩
    · obtain ⟨hx_t, hy_t⟩ := V.truncate.anc_mem hxy; obtain ⟨hx_V, hy_V, hle⟩ :=
        mem_ofEquivAnc_iff.mp ((V.truncate_ancPairs_iff hx_t hy_t).mp hxy); rwa [heqv x hx_V (hnodes
        ▸ hx_t), heqv y hy_V (hnodes ▸ hy_t)] at hle
    · obtain ⟨hx', hy'⟩ := T'.anc_mem hxy; have hx_t : x ∈ V.truncate.nodes := hnodes.symm ▸ hx';
        have hy_t : y ∈ V.truncate.nodes := hnodes.symm ▸ hy'; refine (V.truncate_ancPairs_iff hx_t
        hy_t).mpr (mem_ofEquivAnc_iff.mpr ⟨V.truncate_nodes_subset hx_t, V.truncate_nodes_subset
        hy_t, ?_⟩); rw [heqv x _ hx', heqv y _ hy']; exact hxy
  · refine ⟨fun hw => ?_, fun hw => ?_⟩
    · obtain ⟨_, _, c₁, c₂⟩ := V.truncate.sib_support hw; have hw₁_t := (V.truncate.anc_mem c₁.1).2;
        have hw₂_t := (V.truncate.anc_mem c₂.1).2; obtain ⟨_, hw₁_V, hw₂_V, hc₁, hc₂, hsib⟩ :=
        mem_ofEquivSib_iff.mp ((V.truncate_sibPairs_iff hw₁_t hw₂_t).mp hw); have e₁ := heqv w₁
        hw₁_V (hnodes ▸ hw₁_t); have e₂ := heqv w₂ hw₂_V (hnodes ▸ hw₂_t); exact (sibLe_cast rfl e₁
        e₂ hsib : (extOrderedTree T' childCount).sibLe ⟨⟨Sum.inl ⟨w₁, hnodes ▸ hw₁_t⟩⟩, e₁ ▸ hc₁⟩
        ⟨⟨Sum.inl ⟨w₂, hnodes ▸ hw₂_t⟩⟩, e₂ ▸ hc₂⟩)
    · obtain ⟨v₀, hv₀, c₁, c₂⟩ := T'.sib_support hw; have hw₁' := (T'.anc_mem c₁.1).2; have hw₂' :=
        (T'.anc_mem c₂.1).2; have hw₁_t : w₁ ∈ V.truncate.nodes := hnodes.symm ▸ hw₁'; have hw₂_t :
        w₂ ∈ V.truncate.nodes := hnodes.symm ▸ hw₂'; have hw₁_V := V.truncate_nodes_subset hw₁_t;
        have hw₂_V := V.truncate_nodes_subset hw₂_t; have e₁ := heqv w₁ hw₁_V hw₁'; have e₂ := heqv
        w₂ hw₂_V hw₂'; have cb₁ : (⟨v₀, hv₀⟩ : T'.toOrderedTree) ⋖ ⟨w₁, hw₁'⟩ := node_covBy_iff.mpr
        c₁; have cb₂ : (⟨v₀, hv₀⟩ : T'.toOrderedTree) ⋖ ⟨w₂, hw₂'⟩ := node_covBy_iff.mpr c₂; refine
        (V.truncate_sibPairs_iff hw₁_t hw₂_t).mpr (mem_ofEquivSib_iff.mpr ⟨⟨Sum.inl ⟨v₀, hv₀⟩⟩,
        hw₁_V, hw₂_V, e₁.symm ▸ ext_inl_covBy_inl.mpr cb₁, e₂.symm ▸ ext_inl_covBy_inl.mpr cb₂,
        ?_⟩); have hsib₀ : (extOrderedTree T' childCount).sibLe ⟨⟨Sum.inl ⟨w₁, hw₁'⟩⟩,
        ext_inl_covBy_inl.mpr cb₁⟩ ⟨⟨Sum.inl ⟨w₂, hw₂'⟩⟩, ext_inl_covBy_inl.mpr cb₂⟩ := hw; exact
        sibLe_cast rfl e₁.symm e₂.symm hsib₀
end ExtExplicit
/-- Top-layer children in `A` lying immediately above a maximum-height leaf `v` of `A.truncate`. -/
abbrev TruncChild (A : FinOrderedTree) (v : A.truncate.TopLeaf) : Type :=
  { x : A.toOrderedTree // A.truncateIncl v.1 ⋖ x }
/-- Transport a `TopLeaf` of `(T'.extendTopLayer childCount).truncate` to `T'.TopLeaf`. -/
noncomputable def extendTopLayerTopLeaf {T' : FinOrderedTree} {childCount : T'.TopLeaf → ℕ} (hpos :
    ∃ w, 0 < childCount w) (v : (T'.extendTopLayer childCount).truncate.TopLeaf) : T'.TopLeaf :=
  let heq := truncate_extendTopLayer T' childCount hpos; let nv := Node.val v.1
  have hv_mem : nv ∈ T'.nodes := congrArg FinOrderedTree.nodes heq ▸ Node.mem v.1
  ⟨⟨nv, hv_mem⟩, (T'.nodeHeight_eq_nodeHeightNat ⟨nv, hv_mem⟩).trans <| (congrArg (fun A =>
    A.nodeHeightNat nv) heq).symm.trans <| ((T'.extendTopLayer
    childCount).truncate.nodeHeight_eq_nodeHeightNat v.1).symm.trans <| v.2.trans (congrArg (fun A
    => treeHeight A.toOrderedTree) heq)⟩
section
variable (T' : FinOrderedTree) (childCount : T'.TopLeaf → ℕ) (hpos : ∃ w, 0 < childCount w)
/-- Order-preserving bijection between `Fin (childCount w)` and top-layer children above `v`. -/
noncomputable def extendTopLayerChildEquiv (v : (T'.extendTopLayer childCount).truncate.TopLeaf) :
    Fin (childCount (extendTopLayerTopLeaf hpos v)) ≃ (T'.extendTopLayer childCount).TruncChild v :=
  let V := T'.extendTopLayer childCount; let iso := isoExtendTopLayer T' childCount
  let w := extendTopLayerTopLeaf hpos v
  have hbase : iso.toHom ⟨Sum.inl w.1⟩ = V.truncateIncl v.1 := Node.ext (rfl : extLabel childCount
    ⟨Sum.inl w.1⟩ = Node.val v.1)
  let f : Fin (childCount w) → V.TruncChild v := fun i => ⟨iso.toHom ⟨Sum.inr ⟨w, i⟩⟩, hbase ▸
    iso.toHom.map_covBy_iff.mpr (ext_inl_covBy_inr.mpr rfl)⟩
  Equiv.ofBijective f ⟨fun i j hij => by
    have h := iso.toHom.injective (congrArg Subtype.val hij)
    exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj (congrArg ExtNode.sum h))).2, fun c => by
    have hc : (⟨Sum.inl w.1⟩ : extOrderedTree T' childCount) ⋖ iso.invHom c.1 := ((congrArg
      iso.invHom hbase.symm).trans (iso.left_inv (⟨Sum.inl w.1⟩ : extOrderedTree T' childCount))) ▸
      iso.invHom.map_covBy_iff.mpr c.2
    rcases hs : (iso.invHom c.1).sum with b | ⟨w', i⟩
    · have hcb := ext_inl_covBy_inl.mp (ExtNode.ext hs ▸ hc); exact False.elim (ne_of_gt hcb.lt
        (isTreeLeaf_iff.mp (isTreeLeaf_of_nodeHeight_eq_treeHeight w.2) hcb.le))
    · have hz : iso.invHom c.1 = ⟨Sum.inr ⟨w', i⟩⟩ := ExtNode.ext hs; have hw' : w' = w :=
        Subtype.ext (ext_inl_covBy_inr.mp (hz ▸ hc)).symm; subst hw'
      exact ⟨i, Subtype.ext (by dsimp [f]; rw [← hz, iso.right_inv])⟩⟩
@[grind =] theorem extendTopLayerChildEquiv_sibLe_iff (v : (T'.extendTopLayer
    childCount).truncate.TopLeaf) (i j : Fin (childCount (extendTopLayerTopLeaf hpos v))) :
    (T'.extendTopLayer childCount).toOrderedTree.sibLe (extendTopLayerChildEquiv T' childCount hpos
    v i) (extendTopLayerChildEquiv T' childCount hpos v j) ↔ i ≤ j := by
  let iso := isoExtendTopLayer T' childCount; let w := extendTopLayerTopLeaf hpos v; rw [←
    lexLe_immSucc_iff]; have hi : (extendTopLayerChildEquiv T' childCount hpos v i).1 = iso.toHom
    ⟨Sum.inr ⟨w, i⟩⟩ := rfl; have hj : (extendTopLayerChildEquiv T' childCount hpos v j).1 =
    iso.toHom ⟨Sum.inr ⟨w, j⟩⟩ := rfl; rw [hi, hj]; exact (iso.toHom.map_lexLe_iff (v := (⟨Sum.inr
    ⟨w, i⟩⟩ : extOrderedTree T' childCount)) (w := ⟨Sum.inr ⟨w, j⟩⟩)).trans (lexLe_immSucc_iff (T :=
    extOrderedTree T' childCount) ⟨_, ext_inl_covBy_inr.mpr rfl⟩ ⟨_, ext_inl_covBy_inr.mpr rfl⟩)
end
variable {A : FinOrderedTree} (hA : 1 < A.height)
/-- Underlying natural-number label of `projTrunc`. -/
noncomputable def projTruncVal (x : A.toOrderedTree) : ℕ := if hx : nodeHeight x < A.height then
  Node.val x else Node.val (Classical.choose (exists_covBy_of_one_lt_nodeHeight (w := x)
  ((le_antisymm (nodeHeight_le_treeHeight x) (not_lt.mp hx)).symm ▸ hA)))
/-- Projection of any node of `A` (`1 < A.height`) onto `A.truncate`. -/
noncomputable def projTrunc (x : A.toOrderedTree) : A.truncate.toOrderedTree :=
  ⟨projTruncVal hA x, by
    unfold projTruncVal; split_ifs with hx
    · exact (A.mem_truncate_nodes_iff _).mpr
        ⟨Node.mem x, fun _ => by rwa [← A.nodeHeight_eq_nodeHeightNat x]⟩
    · let hp_ex := exists_covBy_of_one_lt_nodeHeight (w := x) ((le_antisymm
        (nodeHeight_le_treeHeight x) (not_lt.mp hx)).symm ▸ hA)
      refine (A.mem_truncate_nodes_iff _).mpr ⟨Node.mem (Classical.choose hp_ex), fun _ => ?_⟩
      have h₁ := (A.nodeHeight_eq_nodeHeightNat (Classical.choose hp_ex)).symm; have h₂ := covHt
        (Classical.choose_spec hp_ex)
      have h₃ : nodeHeight x ≤ A.height := nodeHeight_le_treeHeight x; exact h₁.trans_lt (by omega)⟩
theorem projTrunc_of_lt {x : A.toOrderedTree} (hx : nodeHeight x < A.height) : A.truncateIncl
  (projTrunc hA x) = x := Node.ext (dite_eq_left_of_eq_true (eq_true hx))
theorem projTrunc_of_eq {x : A.toOrderedTree} (hx : nodeHeight x = A.height) : A.truncateIncl
    (projTrunc hA x) ⋖ x ∧ nodeHeight (projTrunc hA x) = treeHeight A.truncate.toOrderedTree := by
  have hnot : ¬ nodeHeight x < A.height := hx ▸ lt_irrefl _; let hgt : 1 < nodeHeight x :=
    (le_antisymm (nodeHeight_le_treeHeight x) (not_lt.mp hnot)).symm ▸ hA; have hp :=
    Classical.choose_spec (exists_covBy_of_one_lt_nodeHeight (w := x) hgt); have hinc :
    A.truncateIncl (projTrunc hA x) = Classical.choose (exists_covBy_of_one_lt_nodeHeight (w := x)
    hgt) := Node.ext (dite_eq_right_of_eq_false (eq_false hnot)); refine ⟨hinc ▸ hp, ?_⟩; have h₁ :=
    A.truncateIncl.map_height (projTrunc hA x); rw [hinc] at h₁; have := covHt hp; have h₃ :=
    A.height_truncate_of_one_lt hA; rw [height_def] at h₃; omega
theorem nodeHeight_truncateIncl_lt (hA : 1 < A.height) (u₀ : A.truncate.toOrderedTree) : nodeHeight
    (A.truncateIncl u₀) < A.height := by
  rw [A.truncateIncl.map_height]; have := nodeHeight_le_treeHeight u₀; have h₃ :=
    A.height_truncate_of_one_lt hA; rw [height_def] at h₃; omega
theorem nodeHeight_truncChild_eq (hA : 1 < A.height) (v : A.truncate.TopLeaf) (c : A.TruncChild v) :
    nodeHeight c.1 = A.height := by rw [covHt c.2, A.truncateIncl.map_height, v.2]; have h₃ :=
                                      A.height_truncate_of_one_lt hA; rw [height_def] at h₃; omega
theorem node_cases_of_one_lt (hA : 1 < A.height) (x : A.toOrderedTree) : (∃ u₀ :
    A.truncate.toOrderedTree, x = A.truncateIncl u₀) ∨ ∃ (v : A.truncate.TopLeaf) (c : A.TruncChild
    v), x = c.1 :=
  if hx : nodeHeight x < A.height then Or.inl ⟨projTrunc hA x, (projTrunc_of_lt hA hx).symm⟩ else
    let ⟨hc, hht⟩ := projTrunc_of_eq hA (le_antisymm (nodeHeight_le_treeHeight x) (not_lt.mp hx));
    Or.inr ⟨⟨projTrunc hA x, hht⟩, ⟨x, hc⟩, rfl⟩
theorem truncateIncl_le_iff_projTrunc (u₀ : A.truncate.toOrderedTree) (x : A.toOrderedTree) :
    A.truncateIncl u₀ ≤ x ↔ u₀ ≤ projTrunc hA x :=
  if hx : nodeHeight x < A.height then (congrArg (A.truncateIncl u₀ ≤ ·) (projTrunc_of_lt hA
    hx)).symm.to_iff.trans A.truncateIncl.map_le_iff
  else
    let hx_eq := le_antisymm (nodeHeight_le_treeHeight x) (not_lt.mp hx)
    let ⟨hc, _⟩ := projTrunc_of_eq hA hx_eq
    have hlt_ht : nodeHeight (A.truncateIncl u₀) < nodeHeight x := hx_eq ▸
      nodeHeight_truncateIncl_lt hA u₀
    ⟨fun hle => A.truncateIncl.map_le_iff.mp (le_of_lt_of_covBy (lt_of_le_of_ne hle fun he =>
      ne_of_lt hlt_ht (he ▸ rfl)) hc), fun hle => (A.truncateIncl.map_le_iff.mpr hle).trans hc.le⟩
theorem treeMeet_eq_projTrunc {x y : A.toOrderedTree} (hne : x ≠ y) : treeMeet x y = A.truncateIncl
    (treeMeet (projTrunc hA x) (projTrunc hA y)) := by
  have hm_lt : nodeHeight (treeMeet x y) < A.height := lt_of_le_of_ne (nodeHeight_le_treeHeight _)
    fun hm_eq => hne <|
      let hleaf := isTreeLeaf_of_nodeHeight_eq_treeHeight hm_eq
      (isTreeLeaf_iff.mp hleaf (treeMeet_le_left x y)).trans (isTreeLeaf_iff.mp hleaf
        (treeMeet_le_right x y)).symm
  rw [← projTrunc_of_lt hA hm_lt]; congr 1; refine le_antisymm ?_ ?_
  · rw [le_treeMeet_iff, ← truncateIncl_le_iff_projTrunc hA, ← truncateIncl_le_iff_projTrunc hA,
      projTrunc_of_lt hA hm_lt]; exact ⟨treeMeet_le_left x y, treeMeet_le_right x y⟩
  · rw [← A.truncateIncl.map_le_iff, projTrunc_of_lt hA hm_lt, le_treeMeet_iff,
      truncateIncl_le_iff_projTrunc hA, truncateIncl_le_iff_projTrunc hA]; exact ⟨treeMeet_le_left _
      _, treeMeet_le_right _ _⟩
end FinOrderedTree
namespace FinTreeHom
open FinOrderedTree
/-- Action of a morphism `f₀ : A → B` on maximum-height leaves. -/
def mapTopLeaf {A B : FinOrderedTree} (f₀ : FinTreeHom A B) (v : A.TopLeaf) : B.TopLeaf :=
  ⟨f₀.emb v.1, by rw [f₀.emb.map_height, v.2, ← height_def, f₀.height_eq, height_def]⟩
/-- Family of top-layer child maps above each leaf of `A.truncate` along `f₀`. -/
abbrev ChildLift {A B : FinOrderedTree} (f₀ : FinTreeHom A.truncate B.truncate) : Type := ∀ v :
  A.truncate.TopLeaf, A.TruncChild v → B.TruncChild (f₀.mapTopLeaf v)
variable {A B : FinOrderedTree}
private theorem apply_truncChild_congr {f₀ : FinTreeHom A.truncate B.truncate} (φ : ChildLift f₀)
    {v₁ v₂ : A.truncate.TopLeaf} (hv : v₁ = v₂) {c₁ : A.TruncChild v₁} {c₂ : A.TruncChild v₂} (hc :
    c₁.1 = c₂.1) : (φ v₁ c₁).1 = (φ v₂ c₂).1 := by
  subst hv; obtain ⟨c₁, _⟩ := c₁; obtain ⟨c₂, _⟩ := c₂; dsimp at hc; subst hc; rfl
/-- Node map gluing `f₀ : A* → B*` with local top-layer child maps `φ`. -/
noncomputable def liftFun (hA : 1 < A.height) (f₀ : FinTreeHom A.truncate B.truncate) (φ : ChildLift
    f₀) (x : A.toOrderedTree) : B.toOrderedTree :=
  if hx : nodeHeight x < A.height then B.truncateIncl (f₀.emb (projTrunc hA x)) else
    let hp := projTrunc_of_eq hA (le_antisymm (nodeHeight_le_treeHeight x) (not_lt.mp hx))
    (φ ⟨projTrunc hA x, hp.2⟩ ⟨x, hp.1⟩).1
private theorem liftFun_incl (hA : 1 < A.height) (f₀ : FinTreeHom A.truncate B.truncate) (φ :
    ChildLift f₀) (u₀ : A.truncate.toOrderedTree) : liftFun hA f₀ φ (A.truncateIncl u₀) =
    B.truncateIncl (f₀.emb u₀) := by
  unfold liftFun; split_ifs with hx
  · congr 2; exact A.truncateIncl.injective (projTrunc_of_lt hA hx)
  · exact absurd (nodeHeight_truncateIncl_lt hA u₀) hx
private theorem liftFun_child (hA : 1 < A.height) (f₀ : FinTreeHom A.truncate B.truncate) (φ :
    ChildLift f₀) (v : A.truncate.TopLeaf) (c : A.TruncChild v) : liftFun hA f₀ φ c.1 = (φ v c).1 :=
  by unfold liftFun; split_ifs with hx
     · exact absurd (nodeHeight_truncChild_eq hA v c ▸ hx) (lt_irrefl _)
     · let hp := projTrunc_of_eq hA (le_antisymm (nodeHeight_le_treeHeight c.1) (not_lt.mp hx));
         exact apply_truncChild_congr φ (Subtype.ext (A.truncateIncl.injective (covBy_left_unique
         hp.1 c.2))) rfl
/-- Lift `f₀ : A* → B*` and injective sibling-preserving child maps `φ` to `FinTreeHom A B`. -/
noncomputable def liftFromTruncate (hA : 1 < A.height) (hAB : A.height = B.height) (f₀ : FinTreeHom
    A.truncate B.truncate) (φ : ChildLift f₀) (hφ_inj : ∀ v, Function.Injective (φ v)) (hφ_sib : ∀ v
    (c₁ c₂ : A.TruncChild v), A.toOrderedTree.sibLe c₁ c₂ → B.toOrderedTree.sibLe (φ v c₁) (φ v c₂))
    : FinTreeHom A B :=
  have hB : 1 < B.height := hAB ▸ hA; let F := liftFun hA f₀ φ
  have hht : ∀ x : A.toOrderedTree, nodeHeight (F x) = nodeHeight x := fun x => by
    rcases node_cases_of_one_lt hA x with ⟨u₀, rfl⟩ | ⟨v, c, rfl⟩; · simp [F, liftFun_incl]
    · dsimp [F]; rw [liftFun_child, covHt (φ v c).2, B.truncateIncl.map_height, covHt c.2,
        A.truncateIncl.map_height]; exact congrArg (· + 1) (f₀.emb.map_height v.1)
  have hinj : Function.Injective F := fun x y hxy => by
    have hxy_ht : nodeHeight x = nodeHeight y := by rw [← hht x, hxy, hht y]
    rcases node_cases_of_one_lt hA x with ⟨u₁, rfl⟩ | ⟨v₁, c₁, rfl⟩ <;>
      rcases node_cases_of_one_lt hA y with ⟨u₂, rfl⟩ | ⟨v₂, c₂, rfl⟩
    · dsimp [F] at hxy; rw [liftFun_incl, liftFun_incl] at hxy; exact congrArg A.truncateIncl
        (f₀.emb.injective (B.truncateIncl.injective hxy))
    · exact absurd (hxy_ht.trans (nodeHeight_truncChild_eq hA v₂ c₂)) (ne_of_lt
        (nodeHeight_truncateIncl_lt hA u₁))
    · exact absurd (hxy_ht.symm.trans (nodeHeight_truncChild_eq hA v₁ c₁)) (ne_of_lt
        (nodeHeight_truncateIncl_lt hA u₂))
    · dsimp [F] at hxy; rw [liftFun_child, liftFun_child] at hxy; have hv : v₁ = v₂ := Subtype.ext
        <| f₀.emb.injective <| B.truncateIncl.injective <| covBy_left_unique (φ v₁ c₁).2 (hxy ▸ (φ
        v₂ c₂).2); subst hv; exact congrArg Subtype.val (hφ_inj v₁ (Subtype.ext hxy))
  have hproj : ∀ x, projTrunc hB (F x) = f₀.emb (projTrunc hA x) :=
    fun x => B.truncateIncl.injective <| by
      rcases node_cases_of_one_lt hA x with ⟨u₀, rfl⟩ | ⟨v, c, rfl⟩
      · have hu_lt := nodeHeight_truncateIncl_lt hA u₀; rw [projTrunc_of_lt hB (hAB ▸ (hht _).symm ▸
          hu_lt)]; dsimp [F]; rw [liftFun_incl]; exact congrArg (B.truncateIncl ∘ f₀.emb)
          (A.truncateIncl.injective (projTrunc_of_lt hA hu_lt)).symm
      · have hc_eq := nodeHeight_truncChild_eq hA v c; rw [A.truncateIncl.injective
          (covBy_left_unique (projTrunc_of_eq hA hc_eq).1 c.2)]
        exact covBy_left_unique (projTrunc_of_eq hB (by rw [hht, hc_eq, hAB])).1
          (by dsimp [F]; rw [liftFun_child]; exact (φ v c).2)
  ⟨hAB, HeightPreservingEmbedding.ofImmSucc F hinj
    (by intro x y; by_cases hxy : x = y; · subst hxy; simp
        · rw [treeMeet_eq_projTrunc hA hxy, treeMeet_eq_projTrunc hB (fun h => hxy (hinj h)), hproj
            x, hproj y, ← f₀.emb.map_meet]; exact liftFun_incl hA f₀ φ _) hht
    (by
      intro u w₁ w₂ hsib; rcases node_cases_of_one_lt hA w₁.1 with ⟨a₁, ha₁⟩ | ⟨v₁, c₁, hc₁⟩
      · have ha₂ := (projTrunc_of_lt hA (by
          rw [covHt w₂.2, ← covHt w₁.2, ha₁]; exact nodeHeight_truncateIncl_lt hA a₁)).symm
        dsimp [F]; rw [ha₁, ha₂, liftFun_incl, liftFun_incl]
        exact B.truncateIncl.map_lexLe (f₀.emb.map_lexLe (A.truncateIncl.map_lexLe_iff.mp (ha₁ ▸ ha₂
          ▸ (lexLe_immSucc_iff w₁ w₂).mpr hsib)))
      · rcases node_cases_of_one_lt hA w₂.1 with ⟨a₂, ha₂⟩ | ⟨v₂, c₂, hc₂⟩
        · exfalso; have := covHt w₁.2; have := covHt w₂.2; have := hc₁ ▸ nodeHeight_truncChild_eq hA
            v₁ c₁; have := ha₂ ▸ nodeHeight_truncateIncl_lt hA a₂; omega
        · have hv₁_inc : A.truncateIncl v₁.1 = u := covBy_left_unique c₁.2 (hc₁ ▸ w₁.2); have hv₂ :
            v₂ = v₁ := Subtype.ext <| A.truncateIncl.injective (covBy_left_unique c₂.2 (hv₁_inc.symm
            ▸ hc₂ ▸ w₂.2)); subst v₂; dsimp [F]; rw [hc₁, hc₂, liftFun_child, liftFun_child]; exact
            (lexLe_immSucc_iff _ _).mpr (hφ_sib v₁ c₁ c₂ (sibLe_cast hv₁_inc.symm hc₁ hc₂ hsib)))⟩
@[simp, grind =] theorem liftFromTruncate_apply_incl (hA : 1 < A.height) (hAB : A.height = B.height)
  (f₀ : FinTreeHom A.truncate B.truncate) (φ : ChildLift f₀) (hφ_inj hφ_sib) (x :
  A.truncate.toOrderedTree) : (liftFromTruncate hA hAB f₀ φ hφ_inj hφ_sib).emb (A.truncateIncl x) =
  B.truncateIncl (f₀.emb x) := liftFun_incl hA f₀ φ x
@[simp, grind =] theorem liftFromTruncate_apply_child (hA : 1 < A.height) (hAB : A.height =
  B.height) (f₀ : FinTreeHom A.truncate B.truncate) (φ : ChildLift f₀) (hφ_inj hφ_sib) (v :
  A.truncate.TopLeaf) (c : A.TruncChild v) : (liftFromTruncate hA hAB f₀ φ hφ_inj hφ_sib).emb c.1 =
  (φ v c).1 := liftFun_child hA f₀ φ v c
@[simp, grind =] theorem liftFromTruncate_truncate (hA : 1 < A.height) (hAB : A.height = B.height)
    (f₀ : FinTreeHom A.truncate B.truncate) (φ : ChildLift f₀) (hφ_inj hφ_sib) : (liftFromTruncate
    hA hAB f₀ φ hφ_inj hφ_sib).truncate = f₀ := by ext x : 2; apply B.truncateIncl.injective; simp
/-- Induced map on top-layer children above `v` for any `f : FinTreeHom A B`. -/
noncomputable def truncChildMap (f : FinTreeHom A B) (v : A.truncate.TopLeaf) (c : A.TruncChild v) :
    B.TruncChild (f.truncate.mapTopLeaf v) :=
  ⟨f.emb c.1, by change B.truncateIncl (f.truncate.emb v.1) ⋖ f.emb c.1
                 rw [truncate_incl_apply, f.emb.map_covBy_iff]; exact c.2⟩
theorem truncChildMap_injective (f : FinTreeHom A B) (v : A.truncate.TopLeaf) : Function.Injective
  (f.truncChildMap v) := fun _ _ h => Subtype.ext (f.emb.injective (congrArg Subtype.val h))
theorem truncChildMap_sibLe (f : FinTreeHom A B) (v : A.truncate.TopLeaf) (c₁ c₂ : A.TruncChild v)
  (hs : A.toOrderedTree.sibLe c₁ c₂) : B.toOrderedTree.sibLe (f.truncChildMap v c₁) (f.truncChildMap
  v c₂) := (lexLe_immSucc_iff _ _).mp (f.emb.map_lexLe ((lexLe_immSucc_iff c₁ c₂).mpr hs))
theorem ext_of_truncate_of_truncChildMap (hA : 1 < A.height) {f₁ f₂ : FinTreeHom A B} (ht :
    f₁.truncate = f₂.truncate) (hc : ∀ (v : A.truncate.TopLeaf) (c : A.TruncChild v),
    (f₁.truncChildMap v c).1 = (f₂.truncChildMap v c).1) : f₁ = f₂ := by
  ext x : 2; rcases node_cases_of_one_lt hA x with ⟨u₀, rfl⟩ | ⟨v, c, rfl⟩
  · rw [← truncate_incl_apply, ← truncate_incl_apply, ht]
  · exact hc v c
theorem eq_liftFromTruncate (hA : 1 < A.height) (f : FinTreeHom A B) : f = liftFromTruncate hA
    f.height_eq f.truncate f.truncChildMap f.truncChildMap_injective f.truncChildMap_sibLe := by
  refine ext_of_truncate_of_truncChildMap hA (liftFromTruncate_truncate _ _ _ _ _ _).symm fun v c =>
    ?_
  change f.emb c.1 = (liftFromTruncate hA f.height_eq f.truncate f.truncChildMap
    f.truncChildMap_injective f.truncChildMap_sibLe).emb c.1; rw [liftFromTruncate_apply_child]; rfl
/-- Surjectivity of `truncate` when `V` extends `T'` by `≥ S.branching` children per top leaf. -/
theorem exists_finTreeHom_lift_extendTopLayer {S T' : FinOrderedTree} (hS : 1 < S.height) {m : ℕ}
    (hm_br : S.branching ≤ m) (hm_pos : 0 < m) (f' : FinTreeHom S.truncate (T'.extendTopLayer (fun _
    => m)).truncate) : ∃ f : FinTreeHom S (T'.extendTopLayer (fun _ => m)), f.truncate = f' := by
  have hpos : ∃ _ : T'.TopLeaf, 0 < m :=
    let ⟨w, hw⟩ := exists_nodeHeight_eq_treeHeight T'.toOrderedTree; ⟨⟨w, hw⟩, hm_pos⟩
  let V := T'.extendTopLayer (fun _ => m)
  have hSV : S.height = V.height := by
    have := S.height_truncate_of_one_lt hS; have h₂ := f'.height_eq; rw [truncate_extendTopLayer T'
      _ hpos] at h₂; rw [height_extendTopLayer T' _ hpos]; omega
  have hφ_ex : ∀ v : S.truncate.TopLeaf, ∃ g : S.TruncChild v → V.TruncChild (f'.mapTopLeaf v),
    Function.Injective g ∧ ∀ c₁ c₂, S.toOrderedTree.sibLe c₁ c₂ →
        V.toOrderedTree.sibLe (g c₁) (g c₂) := fun v => by
    let W := RelWrap (S.TruncChild v)
    let lo : LinearOrder W := @LinearOrder.lift' W (S.TruncChild v)
      (S.toOrderedTree.immSuccLinearOrder (S.truncateIncl v.1)) RelWrap.val fun _ _ h => congrArg
      RelWrap.mk h
    have _ : Finite W := Finite.of_injective RelWrap.val fun _ _ h => congrArg RelWrap.mk h
    let finW : Fintype W := Fintype.ofFinite W; let sUniv : Finset W := @Finset.univ W finW
    let oIso := @Finset.orderIsoOfFin W lo sUniv sUniv.card rfl
    have hcard_le : sUniv.card ≤ m := by
      have hnc : (immSucc (S.truncateIncl v.1)).ncard = sUniv.card := by
        rw [show immSucc (S.truncateIncl v.1) = Set.range (fun w : W => w.val.1) from Set.ext fun x
          => ⟨fun hx => ⟨⟨⟨x, hx⟩⟩, rfl⟩, fun ⟨w, hw⟩ => hw ▸ w.val.2⟩, Set.ncard_range_of_injective
          fun _ _ h => congrArg RelWrap.mk (Subtype.ext h), @Nat.card_eq_fintype_card W finW]; exact
          (@Finset.card_univ W finW).symm
      exact hnc ▸ (ncard_immSucc_le_treeBranching (S.truncateIncl v.1)).trans hm_br
    let eV := extendTopLayerChildEquiv T' (fun _ => m) hpos (f'.mapTopLeaf v)
    refine ⟨fun c => eV (Fin.castLE hcard_le (oIso.symm ⟨⟨c⟩, @Finset.mem_univ W finW ⟨c⟩⟩)),
      eV.injective.comp ((Fin.castLE_injective hcard_le).comp fun _ _ hab =>
        congrArg RelWrap.val (congrArg Subtype.val (oIso.symm.injective hab))),
      fun c₁ c₂ hs => (extendTopLayerChildEquiv_sibLe_iff T' (fun _ => m) hpos (f'.mapTopLeaf v) _
        _).mpr ((@OrderIso.le_iff_le _ _ _ _ oIso.symm (x := ⟨⟨c₁⟩, @Finset.mem_univ W finW ⟨c₁⟩⟩)
        (y := ⟨⟨c₂⟩, @Finset.mem_univ W finW ⟨c₂⟩⟩)).mpr hs)⟩
  choose φ hφ_inj hφ_sib using hφ_ex; exact ⟨liftFromTruncate hS hSV f' φ hφ_inj hφ_sib,
    liftFromTruncate_truncate _ _ _ _ _ _⟩
end FinTreeHom
/-! ### Universe-Transfer Bridges (`OrderedTree.{u₁} ↔ FinOrderedTree`) -/
/-- Canonical bijection between `{0, …, |S| - 1}` and the nodes of `S`. -/
noncomputable def OrderedTree.equivRange (S : OrderedTree.{u₁}) : { x : ℕ // x ∈ Finset.range
    (Nat.card S) } ≃ S := by classical
                             let _ : Fintype S := Fintype.ofFinite S; let eFin : S ≃ Fin (Nat.card
                               S) := (Nat.card_eq_fintype_card (α := S)).symm ▸ Fintype.equivFin S
                             exact ⟨fun x => eFin.symm ⟨x.1, Finset.mem_range.mp x.2⟩, fun s =>
                               ⟨(eFin s).1, Finset.mem_range.mpr (eFin s).2⟩,
                               fun _ => Subtype.ext (by simp), fun _ => by simp⟩
/-- Canonical concrete `FinOrderedTree` representative of any universe-polymorphic `OrderedTree`. -/
noncomputable def OrderedTree.toFinOrderedTree (S : OrderedTree.{u₁}) : FinOrderedTree :=
  FinOrderedTree.ofEquiv (Finset.range (Nat.card S)) S.equivRange
/-- Canonical ordered-tree isomorphism `S ≅ S.toFinOrderedTree.toOrderedTree`. -/
noncomputable def OrderedTree.isoToFinOrderedTree (S : OrderedTree.{u₁}) : OrderedTreeIso S
  S.toFinOrderedTree.toOrderedTree := FinOrderedTree.isoOfEquiv (Finset.range (Nat.card S))
  S.equivRange
@[simp, grind =] theorem OrderedTree.height_toFinOrderedTree (S : OrderedTree.{u₁}) :
  S.toFinOrderedTree.height = treeHeight S := S.isoToFinOrderedTree.treeHeight_eq.symm
instance : IsTreePoset PUnit.{u₁ + 1} where
  finite := inferInstance; nonempty := ⟨PUnit.unit⟩
  exists_common_pred _ _ := ⟨PUnit.unit, le_rfl, le_rfl⟩; pred_total _ _ := Or.inl le_rfl
/-- Canonical one-node `OrderedTree` in `Type u₁`. -/
def OrderedTree.punit : OrderedTree.{u₁} :=
  ⟨PUnit.{u₁ + 1}, fun _ => mkLinearOrderOfRel (fun _ _ => True) (fun _ => trivial)
    (fun _ _ _ _ _ => trivial) (fun a _ _ _ => False.elim (ne_of_lt a.2.lt rfl))
    fun _ _ => Or.inl trivial⟩
namespace FinOrderedTree
/-- Universe-lifted node type of a `FinOrderedTree` into `Type u₁`. -/
structure UnivNode (V₀ : FinOrderedTree) : Type u₁ where /-- Base node. -/ down : V₀.toOrderedTree
instance (V₀ : FinOrderedTree) : PartialOrder (UnivNode.{u₁} V₀) where
  le a b := a.down ≤ b.down; le_refl a := by exact le_refl a.down
  le_trans _ _ _ h₁ h₂ := by exact h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := by exact congrArg UnivNode.mk (le_antisymm h₁ h₂)
theorem univNode_covBy_iff {V₀ : FinOrderedTree} {a b : UnivNode.{u₁} V₀} : a ⋖ b ↔ a.down ⋖ b.down
  := ⟨fun h => ⟨lt_of_le_of_ne h.le fun he => ne_of_lt h.lt (congrArg UnivNode.mk he), fun z haz hzb
  => @h.2 ⟨z⟩ (lt_of_le_of_ne haz.le fun he => ne_of_lt haz (congrArg UnivNode.down he))
  (lt_of_le_of_ne hzb.le fun he => ne_of_lt hzb (congrArg UnivNode.down he))⟩, fun h =>
  ⟨lt_of_le_of_ne h.le fun he => ne_of_lt h.lt (congrArg UnivNode.down he), fun _ haz hzb => h.2
  (lt_of_le_of_ne haz.le fun he => ne_of_lt haz (congrArg UnivNode.mk he)) (lt_of_le_of_ne hzb.le
  fun he => ne_of_lt hzb (congrArg UnivNode.mk he))⟩⟩
instance (V₀ : FinOrderedTree) : IsTreePoset (UnivNode.{u₁} V₀) where
  finite := Finite.of_injective UnivNode.down fun _ _ h => congrArg UnivNode.mk h
  nonempty := ⟨⟨Classical.arbitrary V₀.toOrderedTree⟩⟩
  pred_total h₁ h₂ := IsTreePoset.pred_total (α := V₀.toOrderedTree) h₁ h₂
  exists_common_pred a b :=
    let ⟨c, hca, hcb⟩ := IsTreePoset.exists_common_pred a.down b.down; ⟨⟨c⟩, hca, hcb⟩
/-- Lift a concrete `FinOrderedTree` to an `OrderedTree.{u₁}` in any target universe `u`. -/
def toOrderedTreeUniv (V₀ : FinOrderedTree) : OrderedTree.{u₁} where
  Carrier := UnivNode.{u₁} V₀
  immSuccLinearOrder v := mkLinearOrderOfRel (fun a b => (Node.val a.1.down, Node.val b.1.down) ∈
    V₀.sibPairs) (fun a => V₀.sib_refl (Node.mem v.down) (node_covBy_iff.mp (univNode_covBy_iff.mp
    a.2))) (fun _ _ _ h₁ h₂ => V₀.sib_trans h₁ h₂) (fun _ _ h₁ h₂ => Subtype.ext (congrArg
    UnivNode.mk (Node.ext (V₀.sib_antisymm h₁ h₂)))) (fun a b => V₀.sib_total (Node.mem v.down)
    (node_covBy_iff.mp (univNode_covBy_iff.mp a.2)) (node_covBy_iff.mp (univNode_covBy_iff.mp b.2)))
/-- Canonical ordered-tree isomorphism `V₀.toOrderedTree ≅ V₀.toOrderedTreeUniv.{u₁}`. -/
def isoToOrderedTreeUniv (V₀ : FinOrderedTree) : OrderedTreeIso V₀.toOrderedTree
  (V₀.toOrderedTreeUniv.{u₁}) := OrderedTreeIso.ofOrderEquiv ⟨UnivNode.mk, UnivNode.down, fun _ =>
  rfl, fun _ => rfl⟩ (fun _ _ => Iff.rfl) fun _ w₁ w₂ hsib => (lexLe_immSucc_iff (T :=
  V₀.toOrderedTreeUniv.{u₁}) ⟨⟨w₁.1⟩, univNode_covBy_iff.mpr w₁.2⟩ ⟨⟨w₂.1⟩, univNode_covBy_iff.mpr
  w₂.2⟩).mpr hsib
@[simp] theorem treeHeight_toOrderedTreeUniv (V₀ : FinOrderedTree) : treeHeight
  (V₀.toOrderedTreeUniv.{u₁}) = V₀.height := (V₀.isoToOrderedTreeUniv.{u₁}).treeHeight_eq.symm
/-- Equivalence between `{r}` and `OrderedTree.punit`. -/
noncomputable def singletonEquiv (r : ℕ) : { x : ℕ // x ∈ ({r} : Finset ℕ) } ≃ OrderedTree.punit.{0}
  := ⟨fun _ => PUnit.unit, fun _ => ⟨r, Finset.mem_singleton_self r⟩, fun x => Subtype.ext
  (Finset.mem_singleton.mp x.2).symm, fun _ => rfl⟩
/-- Concrete single-node `FinOrderedTree` with root label `r`. -/
noncomputable def singleton (r : ℕ) : FinOrderedTree := ofEquiv {r} (singletonEquiv r)
@[simp, grind =] theorem height_singleton (r : ℕ) : (singleton r).height = 1 := (isoOfEquiv {r}
  (singletonEquiv r)).treeHeight_eq.symm.trans ((subsingleton_iff_treeHeight_eq_one PUnit.{1}).mp
  inferInstance)
/-- Concrete height-2 ordered corolla with root `0` and `k` linearly ordered leaves. -/
noncomputable def corolla (k : ℕ) : FinOrderedTree := (singleton 0).extendTopLayer (fun _ => k)
@[simp] theorem height_corolla {k : ℕ} (hk : 0 < k) : (corolla k).height = 2 :=
  (exists_nodeHeight_eq_treeHeight (singleton 0).toOrderedTree).elim fun w hw =>
  (height_extendTopLayer _ _ ⟨⟨w, hw⟩, hk⟩).trans (congrArg (· + 1) (height_singleton 0))
@[simp] theorem truncate_corolla {k : ℕ} (hk : 0 < k) : (corolla k).truncate = singleton 0 :=
  (exists_nodeHeight_eq_treeHeight (singleton 0).toOrderedTree).elim fun w hw =>
  truncate_extendTopLayer _ _ ⟨⟨w, hw⟩, hk⟩
end FinOrderedTree
end Papers.arxiv_2205_10446
