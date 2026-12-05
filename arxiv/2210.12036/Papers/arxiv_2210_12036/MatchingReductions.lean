module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme D. da Fonseca, Yan Gerard,
   Bastien Rivier, "On the Longest Flip Sequence to Untangle Segments in the Plane",
   arXiv:2210.12036v2, https://arxiv.org/abs/2210.12036v2. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12036.Defs

import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multigraph-to-Matching and Monochromatic-to-Red-Blue Reductions (`arXiv:2210.12036`, §2)

Under standard Lean axioms, this module formalizes the vertex-replication and bichromatic-doubling
simulations of Section 2 (`main.tex:120-121, 131-148`) of Guilherme D. da Fonseca, Yan Gerard, and
Bastien Rivier, *"On the Longest Flip Sequence to Untangle Segments in the Plane"*
(`arXiv:2210.12036`):

* Combinatorial multiset and two-flip sequence simulation helpers (`Flip.IsValidOn.apply_cons_cons`,
  `exists_univ_map_of_card_eq`, `univ_map_decomp_pair`, `vertexDegree_finset_map`,
  `doubleFlipSequence`).
* `D_G_le_D_MM`, `D_MM_eq_D_G`, and `D_TSP_le_D_MM`: equality `D_MM(n) = D_G(n)` and corollary
  `D_TSP(n) ≤ D_MM(n)`.
* `two_mul_D_MM_le_D_RB`: bichromatic point-and-segment doubling bound `2 * D_MM(n) ≤ D_RB(2 * n)`.
-/

public section

open scoped Affine Sym2

namespace Papers.arxiv_2210_12036

open PaperLib PaperLib.EuclideanGeometry

/-! ### Shared multiset and two-step simulation helpers -/

/-- Encapsulation-clean evaluation of `Flip.apply` on `f.s₁ ::ₘ f.s₂ ::ₘ R`. -/
theorem Flip.IsValidOn.apply_cons_cons {P : Finset Plane} {f : Flip}
    (hval : f.IsValidOn P) (R : Multiset (Sym2 Plane)) :
    f.Applicable P (f.s₁ ::ₘ f.s₂ ::ₘ R) ∧
      f.apply (f.s₁ ::ₘ f.s₂ ::ₘ R) = f.s₁' ::ₘ f.s₂' ::ₘ R := by
  have ha : f.Applicable P (f.s₁ ::ₘ f.s₂ ::ₘ R) :=
    flip_applicable_iff.mpr ⟨hval, Multiset.mem_cons_self _ _,
      Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)⟩
  refine ⟨ha, ?_⟩
  obtain ⟨R', hM, happ⟩ := ha.exists_decomp
  have hR : R = R' := by simpa using hM
  rw [happ, ← hR]

/-- Every multiset `M` of cardinality `n` can be indexed by `Fin n`. -/
theorem exists_univ_map_of_card_eq {α : Type*} {M : Multiset α} {n : ℕ}
    (h : M.card = n) :
    ∃ g : Fin n → α, M = (Finset.univ : Finset (Fin n)).val.map g := by
  classical
  induction n generalizing M with
  | zero =>
    rw [Multiset.card_eq_zero.mp h]
    exact ⟨Fin.elim0, by simp⟩
  | succ k ih =>
    obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < M.card)
    let M' := M.erase a
    have hM_cons : M = a ::ₘ M' := (Multiset.cons_erase ha).symm
    have hM'_card : M'.card = k := by
      have := congrArg Multiset.card hM_cons
      rw [Multiset.card_cons] at this
      omega
    obtain ⟨g, hg⟩ := ih hM'_card
    refine ⟨Fin.cons a g, ?_⟩
    have herase : (Finset.univ : Finset (Fin (k + 1))).erase 0 =
        (Finset.univ : Finset (Fin k)).image Fin.succ := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
      cases x using Fin.cases with
      | zero => simp
      | succ j => exact ⟨fun _ ↦ ⟨j, rfl⟩, fun _ ↦ Fin.succ_ne_zero j⟩
    have huniv_val : (Finset.univ : Finset (Fin (k + 1))).val =
        0 ::ₘ ((Finset.univ : Finset (Fin k)).val.map Fin.succ) := by
      have h0 : (0 : Fin (k + 1)) ∈ (Finset.univ : Finset (Fin (k + 1))).val :=
        Finset.mem_val.mpr (Finset.mem_univ (0 : Fin (k + 1)))
      calc (Finset.univ : Finset (Fin (k + 1))).val
          = 0 ::ₘ ((Finset.univ : Finset (Fin (k + 1))).erase 0).val := by
              rw [Finset.erase_val, Multiset.cons_erase h0]
        _ = 0 ::ₘ ((Finset.univ : Finset (Fin k)).image Fin.succ).val := by rw [herase]
        _ = 0 ::ₘ ((Finset.univ : Finset (Fin k)).val.map Fin.succ) := by
              rw [Finset.image_val_of_injOn (Fin.succ_injective k).injOn]
    rw [huniv_val, Multiset.map_cons, Multiset.map_map, Fin.cons_zero]
    have hcomp : (Fin.cons a g ∘ Fin.succ) = g := by ext j; simp
    rw [hcomp, ← hg, hM_cons]

/-- Split `(Finset.univ : Finset ι).val.map g` at two distinct indices `i₁ ≠ i₂`. -/
theorem univ_map_decomp_pair {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → α) {i₁ i₂ : ι} (hne : i₁ ≠ i₂) :
    (Finset.univ : Finset ι).val.map g =
      g i₁ ::ₘ g i₂ ::ₘ (((Finset.univ : Finset ι).erase i₁).erase i₂).val.map g := by
  have hi₁ : i₁ ∈ (Finset.univ : Finset ι).val := Finset.mem_val.mpr (Finset.mem_univ i₁)
  have hi₂ : i₂ ∈ ((Finset.univ : Finset ι).erase i₁).val :=
    Finset.mem_val.mpr (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩)
  have hval : (Finset.univ : Finset ι).val =
      i₁ ::ₘ i₂ ::ₘ (((Finset.univ : Finset ι).erase i₁).erase i₂).val := by
    calc (Finset.univ : Finset ι).val
        = i₁ ::ₘ (Finset.univ : Finset ι).val.erase i₁ := (Multiset.cons_erase hi₁).symm
      _ = i₁ ::ₘ ((Finset.univ : Finset ι).erase i₁).val := by rw [← Finset.erase_val]
      _ = i₁ ::ₘ i₂ ::ₘ ((Finset.univ : Finset ι).erase i₁).val.erase i₂ := by
            rw [Multiset.cons_erase hi₂]
      _ = i₁ ::ₘ i₂ ::ₘ (((Finset.univ : Finset ι).erase i₁).erase i₂).val := by
            rw [← Finset.erase_val]
  conv_lhs => rw [hval, Multiset.map_cons, Multiset.map_cons]

/-- Degree formula on a mapped finset val. -/
theorem vertexDegree_finset_map {ι : Type*}
    (S : Finset ι) (g : ι → Sym2 Plane) (v : Plane)
    [DecidablePred (fun i ↦ v ∈ g i)] :
    vertexDegree (S.val.map g) v = (S.filter fun i ↦ v ∈ g i).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, vertexDegree_cons, ih,
      Finset.filter_insert]
    split_ifs with hv
    · have ha' : a ∉ S.filter (fun i ↦ v ∈ g i) := fun h ↦ ha (Finset.mem_filter.mp h).1
      rw [Finset.card_insert_of_notMem ha', Nat.add_comm]
    · simp

/-- Concatenate `m` two-flip simulations into a single flip sequence of length `2 * m`. -/
def doubleFlipSequence {P' : Finset Plane} {m : ℕ}
    (N : Fin (m + 1) → Multiset (Sym2 Plane))
    (N_mid : Fin m → Multiset (Sym2 Plane))
    (f₁ f₂ : Fin m → Flip)
    (hf₁ : ∀ i : Fin m, (f₁ i).Applicable P' (N i.castSucc) ∧
      (f₁ i).apply (N i.castSucc) = N_mid i)
    (hf₂ : ∀ i : Fin m, (f₂ i).Applicable P' (N_mid i) ∧
      (f₂ i).apply (N_mid i) = N i.succ) :
    FlipSequence P' (2 * m) where
  states := fun t ↦
    if _ : t.1 % 2 = 0 then N ⟨t.1 / 2, by omega⟩
    else N_mid ⟨t.1 / 2, by omega⟩
  flips := fun s ↦
    if s.1 % 2 = 0 then f₁ ⟨s.1 / 2, by omega⟩
    else f₂ ⟨s.1 / 2, by omega⟩
  applicable := fun s ↦ by
    by_cases hs : s.1 % 2 = 0
    · have hcast : s.castSucc.1 % 2 = 0 := hs
      have hidx : (⟨s.castSucc.1 / 2, by omega⟩ : Fin (m + 1)) =
          (⟨s.1 / 2, by omega⟩ : Fin m).castSucc := by ext; rfl
      simp only [hs, hcast, ↓reduceIte, ↓reduceDIte, hidx]
      exact (hf₁ ⟨s.1 / 2, by omega⟩).1
    · simp only [hs, Fin.val_castSucc, ↓reduceIte, ↓reduceDIte]
      exact (hf₂ ⟨s.1 / 2, by omega⟩).1
  step_eq := fun s ↦ by
    by_cases hs : s.1 % 2 = 0
    · have hcast : s.castSucc.1 % 2 = 0 := hs
      have hsucc : ¬ s.succ.1 % 2 = 0 := by change ¬ (s.1 + 1) % 2 = 0; omega
      have hidx : (⟨s.castSucc.1 / 2, by omega⟩ : Fin (m + 1)) =
          (⟨s.1 / 2, by omega⟩ : Fin m).castSucc := by ext; rfl
      have hidx2 : (⟨s.succ.1 / 2, by omega⟩ : Fin m) = ⟨s.1 / 2, by omega⟩ := by
        ext; change (s.1 + 1) / 2 = s.1 / 2; omega
      simp only [hs, hcast, hsucc, ↓reduceIte, ↓reduceDIte, hidx, hidx2]
      exact (hf₁ ⟨s.1 / 2, by omega⟩).2.symm
    · have hsucc : s.succ.1 % 2 = 0 := by change (s.1 + 1) % 2 = 0; omega
      have hidx2 : (⟨s.succ.1 / 2, by omega⟩ : Fin (m + 1)) =
          (⟨s.1 / 2, by omega⟩ : Fin m).succ := by
        ext; change (s.1 + 1) / 2 = s.1 / 2 + 1; omega
      simp only [hs, hsucc, Fin.val_castSucc, ↓reduceIte, ↓reduceDIte, hidx2]
      exact (hf₂ ⟨s.1 / 2, by omega⟩).2.symm

/-- State-property transfer for `doubleFlipSequence`. -/
theorem doubleFlipSequence_states_mem {P' : Finset Plane} {m : ℕ}
    {N : Fin (m + 1) → Multiset (Sym2 Plane)}
    {N_mid : Fin m → Multiset (Sym2 Plane)}
    {f₁ f₂ : Fin m → Flip}
    {hf₁ : ∀ i : Fin m, (f₁ i).Applicable P' (N i.castSucc) ∧
      (f₁ i).apply (N i.castSucc) = N_mid i}
    {hf₂ : ∀ i : Fin m, (f₂ i).Applicable P' (N_mid i) ∧
      (f₂ i).apply (N_mid i) = N i.succ}
    {Q : Multiset (Sym2 Plane) → Prop}
    (hN : ∀ k : Fin (m + 1), Q (N k))
    (hmid : ∀ i : Fin m, Q (N_mid i))
    (t : Fin (2 * m + 1)) :
    Q ((doubleFlipSequence N N_mid f₁ f₂ hf₁ hf₂).states t) := by
  dsimp [doubleFlipSequence]
  split_ifs
  · exact hN _
  · exact hmid _

/-! ### Reduction 1: `D_G(n) ≤ D_MM(n)` and `D_MM(n) = D_G(n)` (`main.tex:120, 131-133`) -/

private def pairedMultiset {n : ℕ} (pt : Fin n × Bool → Plane)
    (σ : Equiv.Perm (Fin n × Bool)) : Multiset (Sym2 Plane) :=
  (Finset.univ : Finset (Fin n)).val.map fun j ↦ s(pt (σ (j, false)), pt (σ (j, true)))

private theorem pairedMultiset_mul_swap_self {n : ℕ} (pt : Fin n × Bool → Plane)
    (σ : Equiv.Perm (Fin n × Bool)) (j₀ : Fin n) :
    pairedMultiset pt (σ * Equiv.swap (j₀, false) (j₀, true)) = pairedMultiset pt σ := by
  dsimp [pairedMultiset]
  refine Multiset.map_congr rfl fun j _ ↦ ?_
  by_cases hj : j = j₀
  · subst hj
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact Sym2.eq_swap
  · have h1 : (j, false) ≠ (j₀, false) := fun h ↦ hj (Prod.mk.inj h).1
    have h2 : (j, false) ≠ (j₀, true) := by simp
    have h3 : (j, true) ≠ (j₀, false) := by simp
    have h4 : (j, true) ≠ (j₀, true) := fun h ↦ hj (Prod.mk.inj h).1
    simp only [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]

private noncomputable def orientPairAt {n : ℕ} (center : Fin n × Bool → Plane)
    (σ : Equiv.Perm (Fin n × Bool)) (j₀ : Fin n) (a : Plane) : Equiv.Perm (Fin n × Bool) := by
  classical
  exact if center (σ (j₀, false)) = a then σ else σ * Equiv.swap (j₀, false) (j₀, true)

private theorem pairedMultiset_orientPairAt {n : ℕ} (pt center : Fin n × Bool → Plane)
    (σ : Equiv.Perm (Fin n × Bool)) (j₀ : Fin n) (a : Plane) :
    pairedMultiset pt (orientPairAt center σ j₀ a) = pairedMultiset pt σ := by
  dsimp [orientPairAt]
  split_ifs
  · rfl
  · exact pairedMultiset_mul_swap_self pt σ j₀

private theorem orientPairAt_apply_of_ne {n : ℕ} (center : Fin n × Bool → Plane)
    (σ : Equiv.Perm (Fin n × Bool)) {j j₀ : Fin n} (hne : j ≠ j₀) (a : Plane) (b : Bool) :
    orientPairAt center σ j₀ a (j, b) = σ (j, b) := by
  dsimp [orientPairAt]
  split_ifs
  · rfl
  · have h1 : (j, b) ≠ (j₀, false) := fun h ↦ hne (Prod.mk.inj h).1
    have h2 : (j, b) ≠ (j₀, true) := fun h ↦ hne (Prod.mk.inj h).1
    dsimp
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

private theorem orientPairAt_spec {n : ℕ} (center : Fin n × Bool → Plane)
    (σ : Equiv.Perm (Fin n × Bool)) (j₀ : Fin n) {a c : Plane}
    (hsym : s(center (σ (j₀, false)), center (σ (j₀, true))) = s(a, c)) :
    center (orientPairAt center σ j₀ a (j₀, false)) = a ∧
      center (orientPairAt center σ j₀ a (j₀, true)) = c := by
  dsimp [orientPairAt]
  split_ifs with hca
  · rcases Sym2.eq_iff.mp hsym with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact ⟨hca, h2⟩
    · exact ⟨hca, h1 ▸ hca ▸ h2⟩
  · rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact absurd h1 hca
    · dsimp
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact ⟨h2, h1⟩

private theorem pairedMultiset_swap_true_decomp {n : ℕ} (pt : Fin n × Bool → Plane)
    (σ : Equiv.Perm (Fin n × Bool)) {j₁ j₂ : Fin n} (hj12 : j₁ ≠ j₂) :
    ∃ R : Multiset (Sym2 Plane),
      pairedMultiset pt σ =
        s(pt (σ (j₁, false)), pt (σ (j₁, true))) ::ₘ
          s(pt (σ (j₂, false)), pt (σ (j₂, true))) ::ₘ R ∧
      pairedMultiset pt (σ * Equiv.swap (j₁, true) (j₂, true)) =
        s(pt (σ (j₁, false)), pt (σ (j₂, true))) ::ₘ
          s(pt (σ (j₂, false)), pt (σ (j₁, true))) ::ₘ R := by
  let S'' := ((Finset.univ : Finset (Fin n)).erase j₁).erase j₂
  let g₀ : Fin n → Sym2 Plane := fun j ↦ s(pt (σ (j, false)), pt (σ (j, true)))
  let σ' := σ * Equiv.swap (j₁, true) (j₂, true)
  let g₁ : Fin n → Sym2 Plane := fun j ↦ s(pt (σ' (j, false)), pt (σ' (j, true)))
  refine ⟨S''.val.map g₀, univ_map_decomp_pair g₀ hj12, ?_⟩
  change (Finset.univ : Finset (Fin n)).val.map g₁ = _
  rw [univ_map_decomp_pair g₁ hj12]
  have hg1_j1 : g₁ j₁ = s(pt (σ (j₁, false)), pt (σ (j₂, true))) := by
    dsimp [g₁, σ']
    have h1 : (j₁, false) ≠ (j₁, true) := by simp
    have h2 : (j₁, false) ≠ (j₂, true) := by simp
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_left]
  have hg1_j2 : g₁ j₂ = s(pt (σ (j₂, false)), pt (σ (j₁, true))) := by
    dsimp [g₁, σ']
    have h1 : (j₂, false) ≠ (j₁, true) := by simp
    have h2 : (j₂, false) ≠ (j₂, true) := by simp
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_right]
  have hrest : S''.val.map g₁ = S''.val.map g₀ := by
    refine Multiset.map_congr rfl fun j hj ↦ ?_
    have hj' : j ∈ S'' := Finset.mem_val.mp hj
    have hj_ne2 : j ≠ j₂ := (Finset.mem_erase.mp hj').1
    have hj_ne1 : j ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj').2).1
    dsimp [g₁, g₀, σ']
    have h1 : (j, false) ≠ (j₁, true) := by simp
    have h2 : (j, false) ≠ (j₂, true) := by simp
    have h3 : (j, true) ≠ (j₁, true) := fun h ↦ hj_ne1 (Prod.mk.inj h).1
    have h4 : (j, true) ≠ (j₂, true) := fun h ↦ hj_ne2 (Prod.mk.inj h).1
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
  rw [hg1_j1, hg1_j2, hrest]

private theorem isMonochromaticMatchingOn_pairedMultiset {n : ℕ}
    {lift : Fin n × Bool → Plane} (hinj : Function.Injective lift)
    (σ : Equiv.Perm (Fin n × Bool)) :
    IsMonochromaticMatchingOn (Finset.univ.image lift) n (pairedMultiset lift σ) := by
  classical
  let P' := Finset.univ.image lift
  have hP'card : P'.card = 2 * n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool]
    ring
  have hmg : IsMultigraphOn P' n (pairedMultiset lift σ) := by
    rw [isMultigraphOn_iff]
    refine ⟨by simp [pairedMultiset], fun s hs ↦ ?_⟩
    rcases Multiset.mem_map.mp hs with ⟨j, _, rfl⟩
    have hne : (j, false) ≠ (j, true) := by simp
    exact validSeg_mk_iff.mpr ⟨(hinj.comp σ.injective).ne hne,
      Finset.mem_image_of_mem lift (Finset.mem_univ _),
      Finset.mem_image_of_mem lift (Finset.mem_univ _)⟩
  refine isMonochromaticMatchingOn_iff.mpr ⟨hmg, hP'card, fun v hv ↦ ?_⟩
  rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
  dsimp [pairedMultiset]
  rw [vertexDegree_finset_map]
  let j₀ : Fin n := (σ.symm x).1
  have hflt : (Finset.univ.filter fun j : Fin n ↦
      lift x ∈ s(lift (σ (j, false)), lift (σ (j, true)))) = {j₀} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff, hinj.eq_iff,
      Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · exact (congrArg Prod.fst (σ.symm_apply_eq.mpr h)).symm
      · exact (congrArg Prod.fst (σ.symm_apply_eq.mpr h)).symm
    · rintro rfl
      cases hb : (σ.symm x).2
      · left
        have hx : σ.symm x = (j₀, false) := Prod.ext rfl hb
        exact (σ.apply_symm_apply x).symm.trans (congrArg σ hx)
      · right
        have hx : σ.symm x = (j₀, true) := Prod.ext rfl hb
        exact (σ.apply_symm_apply x).symm.trans (congrArg σ hx)
  rw [hflt, Finset.card_singleton]

private theorem lift_step_multigraph_to_mm {P : Finset Plane} {n : ℕ}
    {center lift : Fin n × Bool → Plane} {ε : ℝ}
    (hlift_dist : ∀ x, dist (lift x) (center x) < ε)
    (hstab : ∀ p₁ ∈ P, ∀ p₂ ∈ P, ∀ p₃ ∈ P, ∀ p₄ ∈ P,
      SegmentsCross s(p₁, p₃) s(p₂, p₄) →
      ∀ q₁ q₂ q₃ q₄ : Plane,
        dist q₁ p₁ < ε → dist q₂ p₂ < ε → dist q₃ p₃ < ε → dist q₄ p₄ < ε →
        SegmentsCross s(q₁, q₃) s(q₂, q₄))
    (σ : Equiv.Perm (Fin n × Bool))
    {f : Flip} (ha : f.Applicable P (pairedMultiset center σ)) :
    ∃ (σ' : Equiv.Perm (Fin n × Bool)) (f' : Flip),
      f.apply (pairedMultiset center σ) = pairedMultiset center σ' ∧
        f'.Applicable (Finset.univ.image lift) (pairedMultiset lift σ) ∧
        f'.apply (pairedMultiset lift σ) = pairedMultiset lift σ' := by
  classical
  rcases flip_applicable_iff.mp ha with ⟨hval, hm1, hm2⟩
  rcases flip_isValidOn_iff.mp hval with
    ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, p₄, hp₄, hcr, hs1, hs2, hs1', hs2'⟩
  have hm1_pair : s(p₁, p₃) ∈ pairedMultiset center σ := hs1 ▸ hm1
  rcases Multiset.mem_map.mp hm1_pair with ⟨j₁, _, hj₁_eq⟩
  have hrest_mem : f.s₂ ∈ ((Finset.univ : Finset (Fin n)).erase j₁).val.map
      (fun j ↦ s(center (σ (j, false)), center (σ (j, true)))) := by
    have hsplit : pairedMultiset center σ =
        s(center (σ (j₁, false)), center (σ (j₁, true))) ::ₘ
          ((Finset.univ : Finset (Fin n)).erase j₁).val.map
            (fun j ↦ s(center (σ (j, false)), center (σ (j, true)))) := by
      dsimp [pairedMultiset]
      have hj1_mem : j₁ ∈ (Finset.univ : Finset (Fin n)).val :=
        Finset.mem_val.mpr (Finset.mem_univ j₁)
      conv_lhs => rw [← Multiset.cons_erase hj1_mem, Multiset.map_cons]
    rw [hsplit, hj₁_eq, ← hs1] at hm2
    exact (Multiset.mem_cons.mp hm2).resolve_left hval.segmentsCross.ne.symm
  rcases Multiset.mem_map.mp hrest_mem with ⟨j₂, hj₂_er, hj₂_eq⟩
  have hj12 : j₁ ≠ j₂ := (Finset.mem_erase.mp (Finset.mem_val.mp hj₂_er)).1.symm
  rw [hs2] at hj₂_eq
  let σ₁ := orientPairAt center σ j₁ p₁
  have hσ₁_spec := orientPairAt_spec center σ j₁ hj₁_eq
  have hj₂_σ₁ : s(center (σ₁ (j₂, false)), center (σ₁ (j₂, true))) = s(p₂, p₄) := by
    rw [orientPairAt_apply_of_ne center σ hj12.symm p₁ false,
      orientPairAt_apply_of_ne center σ hj12.symm p₁ true, hj₂_eq]
  let σ₂ := orientPairAt center σ₁ j₂ p₂
  have hσ₂_spec := orientPairAt_spec center σ₁ j₂ hj₂_σ₁
  have hc1 : center (σ₂ (j₁, false)) = p₁ := by
    rw [orientPairAt_apply_of_ne center σ₁ hj12 p₂ false]; exact hσ₁_spec.1
  have hc3 : center (σ₂ (j₁, true)) = p₃ := by
    rw [orientPairAt_apply_of_ne center σ₁ hj12 p₂ true]; exact hσ₁_spec.2
  have hc2 : center (σ₂ (j₂, false)) = p₂ := hσ₂_spec.1
  have hc4 : center (σ₂ (j₂, true)) = p₄ := hσ₂_spec.2
  have hbase_eq : pairedMultiset center σ₂ = pairedMultiset center σ := by
    rw [pairedMultiset_orientPairAt, pairedMultiset_orientPairAt]
  have hlift_eq : pairedMultiset lift σ₂ = pairedMultiset lift σ := by
    rw [pairedMultiset_orientPairAt, pairedMultiset_orientPairAt]
  let σ' := σ₂ * Equiv.swap (j₁, true) (j₂, true)
  obtain ⟨R_base, hbase_pre, hbase_post⟩ := pairedMultiset_swap_true_decomp center σ₂ hj12
  rw [hc1, hc3, hc2, hc4, hbase_eq] at hbase_pre
  rw [hc1, hc4, hc2, hc3] at hbase_post
  have hbase_apply : f.apply (pairedMultiset center σ) = pairedMultiset center σ' := by
    have hcons : pairedMultiset center σ = f.s₁ ::ₘ f.s₂ ::ₘ R_base := by
      rw [hbase_pre, hs1, hs2]
    rw [hcons, (hval.apply_cons_cons R_base).2, hbase_post, hs1', hs2']
  let q₁ := lift (σ₂ (j₁, false))
  let q₃ := lift (σ₂ (j₁, true))
  let q₂ := lift (σ₂ (j₂, false))
  let q₄ := lift (σ₂ (j₂, true))
  have hcr' : SegmentsCross s(q₁, q₃) s(q₂, q₄) :=
    hstab p₁ hp₁ p₂ hp₂ p₃ hp₃ p₄ hp₄ hcr q₁ q₂ q₃ q₄
      (hc1 ▸ hlift_dist _) (hc2 ▸ hlift_dist _) (hc3 ▸ hlift_dist _) (hc4 ▸ hlift_dist _)
  let f' : Flip := ⟨s(q₁, q₃), s(q₂, q₄), s(q₁, q₄), s(q₂, q₃)⟩
  have hf'_val : f'.IsValidOn (Finset.univ.image lift) :=
    flip_isValidOn_iff.mpr
      ⟨q₁, Finset.mem_image_of_mem lift (Finset.mem_univ _),
       q₂, Finset.mem_image_of_mem lift (Finset.mem_univ _),
       q₃, Finset.mem_image_of_mem lift (Finset.mem_univ _),
       q₄, Finset.mem_image_of_mem lift (Finset.mem_univ _),
       hcr', rfl, rfl, rfl, rfl⟩
  obtain ⟨R_lift, hlift_pre, hlift_post⟩ := pairedMultiset_swap_true_decomp lift σ₂ hj12
  rw [hlift_eq] at hlift_pre
  have hlift_cons := hf'_val.apply_cons_cons R_lift
  change f'.Applicable (Finset.univ.image lift) (s(q₁, q₃) ::ₘ s(q₂, q₄) ::ₘ R_lift) ∧
    f'.apply (s(q₁, q₃) ::ₘ s(q₂, q₄) ::ₘ R_lift) =
      s(q₁, q₄) ::ₘ s(q₂, q₃) ::ₘ R_lift at hlift_cons
  rw [← hlift_pre, ← hlift_post] at hlift_cons
  exact ⟨σ', f', hbase_apply, hlift_cons.1, hlift_cons.2⟩

/-- **Multigraph-to-Monochromatic-Matching Reduction (`main.tex:131-133`)**: `D_G(n) ≤ D_MM(n)`
for every `n : ℕ`. -/
theorem D_G_le_D_MM (n : ℕ) : D_G n ≤ D_MM n := by
  classical
  refine D_G_le_of_forall fun {P m} seq _ hst ↦ ?_
  rcases isMultigraphOn_iff.mp (hst 0) with ⟨hcard0, hval0⟩
  obtain ⟨e₀, he₀⟩ := exists_univ_map_of_card_eq hcard0
  have he₀_endpoints : ∀ j : Fin n, ∃ u ∈ P, ∃ v ∈ P, u ≠ v ∧ e₀ j = s(u, v) := by
    intro j
    have hmem : e₀ j ∈ seq.states 0 := by
      rw [he₀]; exact Multiset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
    have hv := hval0 (e₀ j) hmem
    rcases Quot.exists_rep (e₀ j) with ⟨⟨u, v⟩, hs_eq⟩
    change s(u, v) = e₀ j at hs_eq
    rw [← hs_eq] at hv
    rcases validSeg_mk_iff.mp hv with ⟨huv, hu, hvP⟩
    exact ⟨u, hu, v, hvP, huv, hs_eq.symm⟩
  choose u₀ _ v₀ _ _ he₀_mk using he₀_endpoints
  let center : Fin n × Bool → Plane := fun jb ↦ if jb.2 then v₀ jb.1 else u₀ jb.1
  obtain ⟨ε, hε, _, hstab⟩ := exists_perturbation_radius_of_finite P
  obtain ⟨lift, hlift_inj, hlift_dist, hlift_gp⟩ := exists_generalPosition_lifts center hε
  let P' : Finset Plane := Finset.univ.image lift
  have hP'_gp : EuclideanSpace.InAffineGeneralPosition (P' : Set Plane) := by
    have hcoe : (P' : Set Plane) = Set.range lift := by simp [P']
    rwa [hcoe]
  have hinit : seq.states 0 = pairedMultiset center (Equiv.refl _) := by
    rw [he₀]
    dsimp [pairedMultiset, center]
    exact Multiset.map_congr rfl fun j _ ↦ he₀_mk j
  have hchain : ∀ k : ℕ, (hk : k ≤ m) →
      ∃ (σseq : Fin (k + 1) → Equiv.Perm (Fin n × Bool))
        (fseq : Fin k → Flip),
        (∀ t : Fin (k + 1),
          seq.states ⟨t.1, by omega⟩ = pairedMultiset center (σseq t)) ∧
        (∀ i : Fin k,
          (fseq i).Applicable P' (pairedMultiset lift (σseq i.castSucc)) ∧
          (fseq i).apply (pairedMultiset lift (σseq i.castSucc)) =
            pairedMultiset lift (σseq i.succ)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ ↦ Equiv.refl _, Fin.elim0, fun t ↦ ?_, fun i ↦ i.elim0⟩
      have ht0 : (⟨t.1, by omega⟩ : Fin (m + 1)) = 0 := by
        ext; have := t.2; simp
      rw [ht0, hinit]
    | succ k ih =>
      intro hk
      obtain ⟨σseq, fseq, hst_eq, hf_eq⟩ := ih (Nat.le_of_succ_le hk)
      let i_m : Fin m := ⟨k, hk⟩
      have hstate_k : seq.states i_m.castSucc = pairedMultiset center (σseq (Fin.last k)) :=
        hst_eq (Fin.last k)
      have ha_k : (seq.flips i_m).Applicable P (pairedMultiset center (σseq (Fin.last k))) :=
        hstate_k ▸ seq.applicable i_m
      obtain ⟨σ_next, f_next, hnext_base, hnext_app, hnext_apply⟩ :=
        lift_step_multigraph_to_mm hlift_dist hstab (σseq (Fin.last k)) ha_k
      refine ⟨Fin.snoc σseq σ_next, Fin.snoc fseq f_next, ?_, ?_⟩
      · intro t
        by_cases ht : t = Fin.last (k + 1)
        · subst ht
          simp only [Fin.val_last, Fin.snoc_last]
          have hsucc_eq : (⟨k + 1, by omega⟩ : Fin (m + 1)) = i_m.succ := rfl
          rw [hsucc_eq, seq.step_eq i_m, hstate_k, hnext_base]
        · obtain ⟨t₀, rfl⟩ := Fin.exists_castSucc_eq.mpr ht
          simp only [Fin.val_castSucc, Fin.snoc_castSucc]
          exact hst_eq t₀
      · intro i
        by_cases hi : i = Fin.last k
        · subst hi
          have hsu : (Fin.last k).succ = Fin.last (k + 1) := rfl
          simp only [Fin.snoc_last, hsu, Fin.snoc_castSucc]
          exact ⟨hnext_app, hnext_apply⟩
        · obtain ⟨i₀, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
          have hsu : i₀.castSucc.succ = (i₀.succ).castSucc := by ext; rfl
          simp only [Fin.snoc_castSucc, hsu]
          exact hf_eq i₀
  obtain ⟨σseq, fseq, _, hf_eq⟩ := hchain m le_rfl
  let seq' : FlipSequence P' m :=
    { states := fun t ↦ pairedMultiset lift (σseq t)
      flips := fseq
      applicable := fun i ↦ (hf_eq i).1
      step_eq := fun i ↦ (hf_eq i).2.symm }
  exact le_D_MM seq' hP'_gp fun t ↦ isMonochromaticMatchingOn_pairedMultiset hlift_inj (σseq t)

/-- **Equality (1) of Theorem 2.1 (`main.tex:120`)**: `D_MM(n) = D_G(n)` for every `n : ℕ`. -/
theorem D_MM_eq_D_G (n : ℕ) : D_MM n = D_G n :=
  le_antisymm (D_MM_le_D_G n) (D_G_le_D_MM n)

/-- Immediate corollary `D_TSP(n) ≤ D_MM(n)` (`main.tex:122, 127`). -/
theorem D_TSP_le_D_MM (n : ℕ) : D_TSP n ≤ D_MM n :=
  (D_TSP_le_D_G n).trans (D_G_le_D_MM n)

/-! ### Reduction 2: `2 * D_MM(n) ≤ D_RB(2 * n)` (`main.tex:121, 144-148`) -/

private def doubleSeg (rMap bMap : Plane → Plane) : Sym2 Plane → Multiset (Sym2 Plane) :=
  Sym2.lift ⟨fun u v ↦ s(rMap u, bMap v) ::ₘ s(rMap v, bMap u) ::ₘ 0,
    fun _ _ ↦ Multiset.cons_swap _ _ 0⟩

@[simp]
private theorem doubleSeg_mk (rMap bMap : Plane → Plane) (u v : Plane) :
    doubleSeg rMap bMap s(u, v) = s(rMap u, bMap v) ::ₘ s(rMap v, bMap u) ::ₘ 0 := rfl

private theorem card_bind_doubleSeg (rMap bMap : Plane → Plane) (M : Multiset (Sym2 Plane)) :
    (M.bind (doubleSeg rMap bMap)).card = 2 * M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons s M ih =>
    induction s using Sym2.ind with
    | _ u v =>
      rw [Multiset.cons_bind, doubleSeg_mk]
      simp only [Multiset.cons_add, Multiset.zero_add, Multiset.card_cons, ih]
      ring

private theorem vertexDegree_bind_doubleSeg {P : Finset Plane} {rMap bMap : Plane → Plane}
    (hr_inj : Set.InjOn rMap P) (hb_inj : Set.InjOn bMap P)
    (hdisj : ∀ x ∈ P, ∀ y ∈ P, rMap x ≠ bMap y)
    {M : Multiset (Sym2 Plane)} (hM : ∀ s ∈ M, ValidSeg P s)
    {p : Plane} (hp : p ∈ P) :
    vertexDegree (M.bind (doubleSeg rMap bMap)) (rMap p) = vertexDegree M p ∧
      vertexDegree (M.bind (doubleSeg rMap bMap)) (bMap p) = vertexDegree M p := by
  classical
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons s M ih =>
    have hs : ValidSeg P s := hM s (Multiset.mem_cons_self s M)
    have hM' : ∀ s' ∈ M, ValidSeg P s' := fun s' hs' ↦ hM s' (Multiset.mem_cons_of_mem hs')
    rcases ih hM' with ⟨ih_r, ih_b⟩
    induction s using Sym2.ind with
    | _ u v =>
      rcases validSeg_mk_iff.mp hs with ⟨huv, hu, hv⟩
      rw [Multiset.cons_bind, doubleSeg_mk]
      simp only [Multiset.cons_add, Multiset.zero_add]
      rw [vertexDegree_cons, vertexDegree_cons, vertexDegree_cons, ih_r,
        vertexDegree_cons, vertexDegree_cons, ih_b]
      have hr1 : rMap p ∈ s(rMap u, bMap v) ↔ p = u := by
        simp only [Sym2.mem_iff, hr_inj.eq_iff hp hu, hdisj p hp v hv, or_false]
      have hr2 : rMap p ∈ s(rMap v, bMap u) ↔ p = v := by
        simp only [Sym2.mem_iff, hr_inj.eq_iff hp hv, hdisj p hp u hu, or_false]
      have hb1 : bMap p ∈ s(rMap u, bMap v) ↔ p = v := by
        simp only [Sym2.mem_iff, (hdisj u hu p hp).symm, hb_inj.eq_iff hp hv, false_or]
      have hb2 : bMap p ∈ s(rMap v, bMap u) ↔ p = u := by
        simp only [Sym2.mem_iff, (hdisj v hv p hp).symm, hb_inj.eq_iff hp hu, false_or]
      simp only [hr1, hr2, hb1, hb2, Sym2.mem_iff]
      by_cases hpu : p = u <;> by_cases hpv : p = v <;> simp_all

private theorem isRedBlueMatchingOn_bind_doubleSeg {P : Finset Plane} {n : ℕ}
    {rMap bMap : Plane → Plane}
    (hr_inj : Set.InjOn rMap P) (hb_inj : Set.InjOn bMap P)
    (hdisj : ∀ x ∈ P, ∀ y ∈ P, rMap x ≠ bMap y)
    {M : Multiset (Sym2 Plane)} (hmm : IsMonochromaticMatchingOn P n M) :
    IsRedBlueMatchingOn (P.image rMap) (P.image bMap) (2 * n)
      (M.bind (doubleSeg rMap bMap)) := by
  classical
  rcases isMonochromaticMatchingOn_iff.mp hmm with ⟨hmg, hPcard, hdeg⟩
  rcases isMultigraphOn_iff.mp hmg with ⟨hMcard, hMval⟩
  let R' := P.image rMap
  let B' := P.image bMap
  have hRB_disj : Disjoint R' B' := by
    rw [Finset.disjoint_left]
    intro z hzr hzb
    rcases Finset.mem_image.mp hzr with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hzb with ⟨y, hy, heq⟩
    exact hdisj x hx y hy heq.symm
  have hRcard : R'.card = 2 * n := (Finset.card_image_of_injOn hr_inj).trans hPcard
  have hBcard : B'.card = 2 * n := (Finset.card_image_of_injOn hb_inj).trans hPcard
  have hrb_edges : ∀ s ∈ M.bind (doubleSeg rMap bMap), ∃ r ∈ R', ∃ b ∈ B', s = s(r, b) := by
    intro s hs
    rcases Multiset.mem_bind.mp hs with ⟨t, htM, hst⟩
    induction t using Sym2.ind with
    | _ u v =>
      rcases validSeg_mk_iff.mp (hMval _ htM) with ⟨_, hu, hv⟩
      simp only [doubleSeg_mk, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hst
      rcases hst with rfl | rfl
      · exact ⟨rMap u, Finset.mem_image_of_mem _ hu, bMap v, Finset.mem_image_of_mem _ hv, rfl⟩
      · exact ⟨rMap v, Finset.mem_image_of_mem _ hv, bMap u, Finset.mem_image_of_mem _ hu, rfl⟩
  have hmg' : IsMultigraphOn (R' ∪ B') (2 * n) (M.bind (doubleSeg rMap bMap)) := by
    rw [isMultigraphOn_iff]
    refine ⟨by rw [card_bind_doubleSeg, hMcard], fun s hs ↦ ?_⟩
    rcases hrb_edges s hs with ⟨r, hr, b, hb, rfl⟩
    have hrb_ne : r ≠ b := fun h ↦ Finset.disjoint_left.mp hRB_disj hr (h ▸ hb)
    exact validSeg_mk_iff.mpr ⟨hrb_ne, Finset.mem_union_left B' hr, Finset.mem_union_right R' hb⟩
  have hdeg' : ∀ w ∈ R' ∪ B', vertexDegree (M.bind (doubleSeg rMap bMap)) w = 1 := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwr | hwb
    · rcases Finset.mem_image.mp hwr with ⟨p, hp, rfl⟩
      rw [(vertexDegree_bind_doubleSeg hr_inj hb_inj hdisj hMval hp).1, hdeg p hp]
    · rcases Finset.mem_image.mp hwb with ⟨p, hp, rfl⟩
      rw [(vertexDegree_bind_doubleSeg hr_inj hb_inj hdisj hMval hp).2, hdeg p hp]
  have hcard_union : (R' ∪ B').card = 2 * (2 * n) := by
    rw [Finset.card_union_of_disjoint hRB_disj, hRcard, hBcard]
    ring
  have hU_eq : R' ∪ B' = P.image rMap ∪ P.image bMap := by ext x; simp [R', B']
  rw [hU_eq] at hmg' hcard_union hdeg'
  exact isRedBlueMatchingOn_iff.mpr
    ⟨hRB_disj, hRcard, hBcard, isMonochromaticMatchingOn_iff.mpr ⟨hmg', hcard_union, hdeg'⟩,
      hrb_edges⟩

/-- **Left Inequality of (2) in Theorem 2.1 (`main.tex:121, 144-148`)**:
`2 * D_MM(n) ≤ D_RB(2 * n)` for every `n : ℕ`. -/
theorem two_mul_D_MM_le_D_RB (n : ℕ) : 2 * D_MM n ≤ D_RB (2 * n) := by
  classical
  suffices hdiv : D_MM n ≤ D_RB (2 * n) / 2 by omega
  refine D_MM_le_of_forall fun {P m} seq _ hst ↦ ?_
  suffices h2m : 2 * m ≤ D_RB (2 * n) by omega
  let ι := {p : Plane // p ∈ P} × Bool
  let center : ι → Plane := fun xb ↦ xb.1.1
  obtain ⟨ε, hε, _, hstab⟩ := exists_perturbation_radius_of_finite P
  obtain ⟨lift, hlift_inj, hlift_dist, hlift_gp⟩ := exists_generalPosition_lifts center hε
  let rMap : Plane → Plane := fun p ↦ if hp : p ∈ P then lift (⟨p, hp⟩, false) else p
  let bMap : Plane → Plane := fun p ↦ if hp : p ∈ P then lift (⟨p, hp⟩, true) else p
  have hr_dist : ∀ p (hp : p ∈ P), dist (rMap p) p < ε := fun p hp ↦ by
    simpa [rMap, hp, center] using hlift_dist (⟨p, hp⟩, false)
  have hb_dist : ∀ p (hp : p ∈ P), dist (bMap p) p < ε := fun p hp ↦ by
    simpa [bMap, hp, center] using hlift_dist (⟨p, hp⟩, true)
  have hr_inj : Set.InjOn rMap P := fun x hx y hy hxy ↦ by
    rw [Finset.mem_coe] at hx hy
    simp only [rMap, hx, hy, ↓reduceDIte] at hxy
    exact congrArg Subtype.val (Prod.mk.inj (hlift_inj hxy)).1
  have hb_inj : Set.InjOn bMap P := fun x hx y hy hxy ↦ by
    rw [Finset.mem_coe] at hx hy
    simp only [bMap, hx, hy, ↓reduceDIte] at hxy
    exact congrArg Subtype.val (Prod.mk.inj (hlift_inj hxy)).1
  have hdisj : ∀ x ∈ P, ∀ y ∈ P, rMap x ≠ bMap y := fun x hx y hy hxy ↦ by
    simp only [rMap, bMap, hx, hy, ↓reduceDIte] at hxy
    have := (Prod.mk.inj (hlift_inj hxy)).2
    simp at this
  let R' := P.image rMap
  let B' := P.image bMap
  have hRB_gp : EuclideanSpace.InAffineGeneralPosition ((R' ∪ B' : Finset Plane) : Set Plane) := by
    have hcoe : ((R' ∪ B' : Finset Plane) : Set Plane) = Set.range lift := by
      ext z
      simp only [R', B', Finset.mem_coe, Finset.mem_union, Finset.mem_image, Set.mem_range]
      constructor
      · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
        · exact ⟨(⟨p, hp⟩, false), by simp [rMap, hp]⟩
        · exact ⟨(⟨p, hp⟩, true), by simp [bMap, hp]⟩
      · rintro ⟨⟨⟨p, hp⟩, (_ | _)⟩, rfl⟩
        · left; exact ⟨p, hp, by simp [rMap, hp]⟩
        · right; exact ⟨p, hp, by simp [bMap, hp]⟩
    rwa [hcoe]
  let N : Fin (m + 1) → Multiset (Sym2 Plane) :=
    fun k ↦ (seq.states k).bind (doubleSeg rMap bMap)
  have hN_rb : ∀ k : Fin (m + 1), IsRedBlueMatchingOn R' B' (2 * n) (N k) :=
    fun k ↦ isRedBlueMatchingOn_bind_doubleSeg hr_inj hb_inj hdisj (hst k)
  have hstep_sim : ∀ i : Fin m,
      ∃ (mid : Multiset (Sym2 Plane)) (f₁ f₂ : Flip),
        IsRedBlueMatchingOn R' B' (2 * n) mid ∧
        (f₁.Applicable (R' ∪ B') (N i.castSucc) ∧ f₁.apply (N i.castSucc) = mid) ∧
        (f₂.Applicable (R' ∪ B') mid ∧ f₂.apply mid = N i.succ) := by
    intro i
    have ha := seq.applicable i
    obtain ⟨R_rem, hM_pre, hM_app⟩ := ha.exists_decomp
    have hM_post : seq.states i.succ = (seq.flips i).apply (seq.states i.castSucc) :=
      seq.step_eq i
    rcases flip_isValidOn_iff.mp (flip_applicable_iff.mp ha).1 with
      ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, p₄, hp₄, hcr, hs1, hs2, hs1', hs2'⟩
    let R'_rem := R_rem.bind (doubleSeg rMap bMap)
    have hN_pre : N i.castSucc =
        s(rMap p₁, bMap p₃) ::ₘ s(rMap p₂, bMap p₄) ::ₘ
          (s(rMap p₃, bMap p₁) ::ₘ s(rMap p₄, bMap p₂) ::ₘ R'_rem) := by
      dsimp [N]
      rw [hM_pre, hs1, hs2, Multiset.cons_bind, Multiset.cons_bind, doubleSeg_mk, doubleSeg_mk]
      simp only [Multiset.cons_add, Multiset.zero_add]
      rw [Multiset.cons_swap (s(rMap p₃, bMap p₁)) (s(rMap p₂, bMap p₄))]
    have hN_post : N i.succ =
        s(rMap p₃, bMap p₂) ::ₘ s(rMap p₄, bMap p₁) ::ₘ
          (s(rMap p₁, bMap p₄) ::ₘ s(rMap p₂, bMap p₃) ::ₘ R'_rem) := by
      dsimp [N]
      rw [hM_post, hM_app, hs1', hs2', Multiset.cons_bind, Multiset.cons_bind,
        doubleSeg_mk, doubleSeg_mk]
      simp only [Multiset.cons_add, Multiset.zero_add]
      calc s(rMap p₁, bMap p₄) ::ₘ s(rMap p₄, bMap p₁) ::ₘ
            s(rMap p₂, bMap p₃) ::ₘ s(rMap p₃, bMap p₂) ::ₘ R'_rem
          = s(rMap p₄, bMap p₁) ::ₘ s(rMap p₁, bMap p₄) ::ₘ
              s(rMap p₃, bMap p₂) ::ₘ s(rMap p₂, bMap p₃) ::ₘ R'_rem := by
              rw [Multiset.cons_swap (s(rMap p₁, bMap p₄)),
                Multiset.cons_swap (s(rMap p₂, bMap p₃))]
        _ = s(rMap p₄, bMap p₁) ::ₘ s(rMap p₃, bMap p₂) ::ₘ
              s(rMap p₁, bMap p₄) ::ₘ s(rMap p₂, bMap p₃) ::ₘ R'_rem := by
              rw [Multiset.cons_swap (s(rMap p₁, bMap p₄)) (s(rMap p₃, bMap p₂))]
        _ = s(rMap p₃, bMap p₂) ::ₘ s(rMap p₄, bMap p₁) ::ₘ
              s(rMap p₁, bMap p₄) ::ₘ s(rMap p₂, bMap p₃) ::ₘ R'_rem := by
              rw [Multiset.cons_swap (s(rMap p₄, bMap p₁)) (s(rMap p₃, bMap p₂))]
    let f₁ : Flip :=
      ⟨s(rMap p₁, bMap p₃), s(rMap p₂, bMap p₄), s(rMap p₁, bMap p₄), s(rMap p₂, bMap p₃)⟩
    let f₂ : Flip :=
      ⟨s(rMap p₃, bMap p₁), s(rMap p₄, bMap p₂), s(rMap p₃, bMap p₂), s(rMap p₄, bMap p₁)⟩
    have hf₁_val : f₁.IsValidOn (R' ∪ B') := by
      have hcr1 : SegmentsCross s(rMap p₁, bMap p₃) s(rMap p₂, bMap p₄) :=
        hstab p₁ hp₁ p₂ hp₂ p₃ hp₃ p₄ hp₄ hcr _ _ _ _
          (hr_dist p₁ hp₁) (hr_dist p₂ hp₂) (hb_dist p₃ hp₃) (hb_dist p₄ hp₄)
      exact flip_isValidOn_iff.mpr
        ⟨rMap p₁, Finset.mem_union_left B' (Finset.mem_image_of_mem _ hp₁),
         rMap p₂, Finset.mem_union_left B' (Finset.mem_image_of_mem _ hp₂),
         bMap p₃, Finset.mem_union_right R' (Finset.mem_image_of_mem _ hp₃),
         bMap p₄, Finset.mem_union_right R' (Finset.mem_image_of_mem _ hp₄),
         hcr1, rfl, rfl, rfl, rfl⟩
    have hf₂_val : f₂.IsValidOn (R' ∪ B') := by
      have hcr_swap : SegmentsCross s(p₃, p₁) s(p₄, p₂) := by
        simpa [Sym2.eq_swap] using hcr
      have hcr2 : SegmentsCross s(rMap p₃, bMap p₁) s(rMap p₄, bMap p₂) :=
        hstab p₃ hp₃ p₄ hp₄ p₁ hp₁ p₂ hp₂ hcr_swap _ _ _ _
          (hr_dist p₃ hp₃) (hr_dist p₄ hp₄) (hb_dist p₁ hp₁) (hb_dist p₂ hp₂)
      exact flip_isValidOn_iff.mpr
        ⟨rMap p₃, Finset.mem_union_left B' (Finset.mem_image_of_mem _ hp₃),
         rMap p₄, Finset.mem_union_left B' (Finset.mem_image_of_mem _ hp₄),
         bMap p₁, Finset.mem_union_right R' (Finset.mem_image_of_mem _ hp₁),
         bMap p₂, Finset.mem_union_right R' (Finset.mem_image_of_mem _ hp₂),
         hcr2, rfl, rfl, rfl, rfl⟩
    let mid := s(rMap p₁, bMap p₄) ::ₘ s(rMap p₂, bMap p₃) ::ₘ
      (s(rMap p₃, bMap p₁) ::ₘ s(rMap p₄, bMap p₂) ::ₘ R'_rem)
    have hcons1 := hf₁_val.apply_cons_cons
      (s(rMap p₃, bMap p₁) ::ₘ s(rMap p₄, bMap p₂) ::ₘ R'_rem)
    change f₁.Applicable (R' ∪ B') _ ∧ f₁.apply _ = mid at hcons1
    rw [← hN_pre] at hcons1
    have hmid_swap : mid =
        s(rMap p₃, bMap p₁) ::ₘ s(rMap p₄, bMap p₂) ::ₘ
          (s(rMap p₁, bMap p₄) ::ₘ s(rMap p₂, bMap p₃) ::ₘ R'_rem) := by
      dsimp [mid]
      calc s(rMap p₁, bMap p₄) ::ₘ s(rMap p₂, bMap p₃) ::ₘ
            s(rMap p₃, bMap p₁) ::ₘ s(rMap p₄, bMap p₂) ::ₘ R'_rem
          = s(rMap p₁, bMap p₄) ::ₘ s(rMap p₃, bMap p₁) ::ₘ
              s(rMap p₂, bMap p₃) ::ₘ s(rMap p₄, bMap p₂) ::ₘ R'_rem := by
              rw [Multiset.cons_swap (s(rMap p₂, bMap p₃)) (s(rMap p₃, bMap p₁))]
        _ = s(rMap p₃, bMap p₁) ::ₘ s(rMap p₁, bMap p₄) ::ₘ
              s(rMap p₄, bMap p₂) ::ₘ s(rMap p₂, bMap p₃) ::ₘ R'_rem := by
              rw [Multiset.cons_swap (s(rMap p₁, bMap p₄)) (s(rMap p₃, bMap p₁)),
                Multiset.cons_swap (s(rMap p₂, bMap p₃)) (s(rMap p₄, bMap p₂))]
        _ = s(rMap p₃, bMap p₁) ::ₘ s(rMap p₄, bMap p₂) ::ₘ
              s(rMap p₁, bMap p₄) ::ₘ s(rMap p₂, bMap p₃) ::ₘ R'_rem := by
              rw [Multiset.cons_swap (s(rMap p₁, bMap p₄)) (s(rMap p₄, bMap p₂))]
    have hcons2 := hf₂_val.apply_cons_cons
      (s(rMap p₁, bMap p₄) ::ₘ s(rMap p₂, bMap p₃) ::ₘ R'_rem)
    change f₂.Applicable (R' ∪ B') _ ∧ f₂.apply _ = _ at hcons2
    rw [← hmid_swap, ← hN_post] at hcons2
    have hmid_rb : IsRedBlueMatchingOn R' B' (2 * n) mid := by
      rcases isRedBlueMatchingOn_iff.mp (hN_rb i.castSucc) with
        ⟨hd, hRc, hBc, hmm_pre, hrb_pre⟩
      rcases isMonochromaticMatchingOn_iff.mp hmm_pre with ⟨hmg_pre, hUcard, hdeg_pre⟩
      rcases isMultigraphOn_iff.mp hmg_pre with ⟨hcard_pre, hval_pre⟩
      have hmg_mid : IsMultigraphOn (R' ∪ B') (2 * n) mid := by
        rw [← hcons1.2, isMultigraphOn_iff]
        exact ⟨(hcons1.1.card_apply).trans hcard_pre, hcons1.1.validSeg_apply hval_pre⟩
      have hdeg_mid : ∀ w ∈ R' ∪ B', vertexDegree mid w = 1 := by
        intro w hw
        rw [← hcons1.2, hcons1.1.vertexDegree_apply w, hdeg_pre w hw]
      refine isRedBlueMatchingOn_iff.mpr
        ⟨hd, hRc, hBc, isMonochromaticMatchingOn_iff.mpr ⟨hmg_mid, hUcard, hdeg_mid⟩, ?_⟩
      intro s hs
      dsimp [mid] at hs
      rcases Multiset.mem_cons.mp hs with rfl | hs
      · exact ⟨rMap p₁, Finset.mem_image_of_mem _ hp₁,
          bMap p₄, Finset.mem_image_of_mem _ hp₄, rfl⟩
      · rcases Multiset.mem_cons.mp hs with rfl | hs_rest
        · exact ⟨rMap p₂, Finset.mem_image_of_mem _ hp₂,
            bMap p₃, Finset.mem_image_of_mem _ hp₃, rfl⟩
        · exact hrb_pre s (by
            rw [hN_pre]
            exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hs_rest))
    exact ⟨mid, f₁, f₂, hmid_rb, hcons1, hcons2⟩
  choose N_mid f₁ f₂ hmid_rb hf₁ hf₂ using hstep_sim
  exact le_D_RB (doubleFlipSequence N N_mid f₁ f₂ hf₁ hf₂) hRB_gp
    (doubleFlipSequence_states_mem hN_rb hmid_rb)

end Papers.arxiv_2210_12036
