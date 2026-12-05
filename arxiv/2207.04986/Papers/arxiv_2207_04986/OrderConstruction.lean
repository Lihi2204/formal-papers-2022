module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grange, "Order-Invariance in the
   Two-Variable Fragment of First-Order Logic", arXiv:2207.04986,
   https://arxiv.org/abs/2207.04986. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04986.SingleOrder
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.WithBot

/-!
# Border Transfer and Paired Linear Order Construction (`arXiv:2207.04986`)

This module transfers the base segment partition and linear order from `A₀` to `A₁` via
`DuplicatorWins (relLang L)` to build `OrderedPairConstruction` (Section 3.3, "Transfer on `A₁`",
`main.tex:827-857`).
-/

public section

namespace Papers.arxiv_2207_04986

open FirstOrder Language Structure
open Cslib.Logic.FO Cslib.Logic.FO.Locality

universe u v w w'

/-- Build `OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁` from `RelFOEquiv` at depth
`orderConstructionDepth L d k μ` when `freqTypes` is nonempty (Section 3.3 of `arXiv:2207.04986`).
-/
theorem exists_orderedPairConstruction {L : Language.{u, v}} [Finite L.Constants]
    [Finite (Σ l, L.Relations l)] {d k μ : ℕ} (hμ : 1 ≤ μ)
    {A₀ : FinStruct.{u, v, w} L} (hA₀ : HasDegreeLe d A₀)
    {A₁ : FinStruct.{u, v, w'} L} (hA₁ : HasDegreeLe d A₁)
    (hfreq : (freqTypes k (pinCount d k μ) (scatterDist k) hA₀).Nonempty)
    (heq : RelFOEquiv (orderConstructionDepth L d k μ) A₀ A₁) :
    Nonempty (OrderedPairConstruction d k μ A₀ hA₀ A₁ hA₁) := by
  classical
  let m := pinCount d k μ
  let δ := scatterDist k
  let T := freqThresholdBound L d k m δ
  let t₀ := minFreqThreshold k m δ hA₀
  let freq := freqTypes k m δ hA₀
  have hnbhd : NbhdCountEqUpTo k T hA₀ hA₁ :=
    nbhdCountEqUpTo_of_relFOEquiv hA₀ hA₁
      (heq.mono (by rw [orderConstructionDepth_eq]; exact le_max_left _ _))
  obtain ⟨B⟩ := exists_baseOrderData (L := L) (d := d) (k := k) hμ hA₀
  let S₀_all : Set A₀.carrier := {a | B.segIdx₀ a ≠ 2 * k + 2}
  let S_cl : Set A₀.carrier :=
    S₀_all ∪ {x | ∃ u ∈ S₀_all, (gaifmanGraph L A₀.carrier).Adj u x}
  let _ := relStruct L A₀.carrier
  let _ := relStruct L A₁.carrier
  let _ : Fintype S_cl := Fintype.ofFinite _
  let q := Fintype.card S_cl
  have hq_le : q ≤ segmentClosureBound L d k μ := by
    have hcard : q = S_cl.ncard := by
      change Fintype.card S_cl = S_cl.ncard
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hcard ▸ B.closure_ncard_le
  let eScl : S_cl ≃ Fin q := Fintype.equivFin S_cl
  let uScl : Fin q → A₀.carrier := fun i => (eScl.symm i).1
  have hdepth_tr : maxRelArity L + q ≤ orderConstructionDepth L d k μ := by
    have h1 : segmentClosureBound L d k μ + maxRelArity L ≤ orderConstructionDepth L d k μ := by
      rw [orderConstructionDepth_eq]
      exact (le_max_right _ _).trans (le_max_right _ _)
    omega
  obtain ⟨vScl, hvScl⟩ := duplicatorWins_forth_tuple uScl ((relFOEquiv_iff.1 heq).mono hdepth_tr)
  have hpiScl := hvScl.partialIso
  obtain ⟨τ₀, hτ₀⟩ := hfreq
  obtain ⟨σ₀, hσ₀⟩ := exists_envType_toNeighType τ₀
  have hσ₀' : σ₀.toNeighType ∈ freq := hσ₀.symm ▸ hτ₀
  let base₀ : A₀.carrier := B.pinL₀ 0 σ₀ hσ₀' ⟨0, hμ⟩
  have hbase₀_Scl : base₀ ∈ S_cl := by
    refine .inl ?_
    have hidx : B.segIdx₀ base₀ = 1 :=
      B.pinL₀_ball_segIdx 0 σ₀ hσ₀' ⟨0, hμ⟩ base₀ (mem_ball_self _ k 0)
    change B.segIdx₀ base₀ ≠ 2 * k + 2
    omega
  let base₁ : A₁.carrier := vScl (eScl ⟨base₀, hbase₀_Scl⟩)
  let phiTilde : A₀.carrier → A₁.carrier := fun a =>
    if ha : a ∈ S_cl then vScl (eScl ⟨a, ha⟩) else base₁
  have hphiTilde_eq : ∀ a (ha : a ∈ S_cl), phiTilde a = vScl (eScl ⟨a, ha⟩) :=
    fun a ha => by simp [phiTilde, ha]
  have hphiTilde_inj : Set.InjOn phiTilde S_cl := by
    intro a ha b hb hab
    rw [hphiTilde_eq a ha, hphiTilde_eq b hb] at hab
    have h1 : Fin.append (default : Fin 0 → A₁.carrier) vScl (Fin.natAdd 0 (eScl ⟨a, ha⟩)) =
        Fin.append (default : Fin 0 → A₁.carrier) vScl (Fin.natAdd 0 (eScl ⟨b, hb⟩)) := by
      rw [Fin.append_right, Fin.append_right]; exact hab
    have h2 := (hpiScl.eq_iff (Fin.natAdd 0 (eScl ⟨a, ha⟩)) (Fin.natAdd 0 (eScl ⟨b, hb⟩))).2 h1
    rw [Fin.append_right, Fin.append_right] at h2
    simpa [uScl] using h2
  have hphiTilde_rel : ∀ {l : ℕ} (R : (relLang L).Relations l) (t : Fin l → A₀.carrier),
      (∀ i, t i ∈ S_cl) →
      (@Structure.RelMap (relLang L) A₁.carrier (relStruct L A₁.carrier) l R (phiTilde ∘ t) ↔
        @Structure.RelMap (relLang L) A₀.carrier (relStruct L A₀.carrier) l R t) := by
    intro l R t ht
    let idx : Fin l → Fin (0 + q) := fun i => Fin.natAdd 0 (eScl ⟨t i, ht i⟩)
    have hA_eq : Fin.append (default : Fin 0 → A₀.carrier) uScl ∘ idx = t := by
      funext i
      change Fin.append (default : Fin 0 → A₀.carrier) uScl (Fin.natAdd 0 (eScl ⟨t i, ht i⟩)) = t i
      rw [Fin.append_right]; simp [uScl]
    have hB_eq : Fin.append (default : Fin 0 → A₁.carrier) vScl ∘ idx = phiTilde ∘ t := by
      funext i
      change Fin.append (default : Fin 0 → A₁.carrier) vScl (Fin.natAdd 0 (eScl ⟨t i, ht i⟩)) =
        phiTilde (t i)
      rw [Fin.append_right, hphiTilde_eq (t i) (ht i)]
    have hrel := hpiScl.relMap_iff R idx
    rw [hA_eq, hB_eq] at hrel
    exact hrel.symm
  have hphiTilde_adj_pullback : ∀ {a : A₀.carrier} (ha : a ∈ S₀_all) {y : A₁.carrier},
      (gaifmanGraph L A₁.carrier).Adj (phiTilde a) y →
      ∃ x ∈ S_cl, phiTilde x = y ∧ (gaifmanGraph L A₀.carrier).Adj a x := by
    intro a ha y hadj
    obtain ⟨hne, l, R, t, hR, ⟨i₁, hi₁⟩, i₂, hi₂⟩ := gaifmanGraph_adj.1 hadj
    have hmono : DuplicatorWins (relLang L) (0 + l)
        (Fin.append (default : Fin 0 → A₀.carrier) uScl)
        (Fin.append (default : Fin 0 → A₁.carrier) vScl) :=
      hvScl.mono (by have := le_maxRelArity R; omega)
    obtain ⟨t', ht'⟩ := duplicatorWins_back_tuple t hmono
    have hpi' := ht'.partialIso
    have ha_Scl : a ∈ S_cl := .inl ha
    have hti₁ : t' i₁ = a := by
      have h1 : Fin.append (Fin.append (default : Fin 0 → A₁.carrier) vScl) t
          (Fin.castAdd l (Fin.natAdd 0 (eScl ⟨a, ha_Scl⟩))) =
          Fin.append (Fin.append (default : Fin 0 → A₁.carrier) vScl) t
          (Fin.natAdd (0 + q) i₁) := by
        rw [Fin.append_left, Fin.append_right, Fin.append_right, hi₁, hphiTilde_eq a ha_Scl]
      have h2 := (hpi'.eq_iff (Fin.castAdd l (Fin.natAdd 0 (eScl ⟨a, ha_Scl⟩)))
        (Fin.natAdd (0 + q) i₁)).2 h1
      rw [Fin.append_left, Fin.append_right, Fin.append_right] at h2
      simpa [uScl] using h2.symm
    have hR' : Structure.RelMap R t' := by
      have hrel := hpi'.relMap_iff (RelLangRel.orig R) (fun j => Fin.natAdd (0 + q) j)
      have hA_eq : Fin.append (Fin.append (default : Fin 0 → A₀.carrier) uScl) t' ∘
          (fun j => Fin.natAdd (0 + q) j) = t' := funext fun j => Fin.append_right _ _ j
      have hB_eq : Fin.append (Fin.append (default : Fin 0 → A₁.carrier) vScl) t ∘
          (fun j => Fin.natAdd (0 + q) j) = t := funext fun j => Fin.append_right _ _ j
      rw [hA_eq, hB_eq] at hrel
      exact (relStruct_relMap_orig R t').1 (hrel.2 ((relStruct_relMap_orig R t).2 hR))
    have hne' : a ≠ t' i₂ := by
      intro heq'
      have h1 : Fin.append (Fin.append (default : Fin 0 → A₀.carrier) uScl) t'
          (Fin.natAdd (0 + q) i₁) =
          Fin.append (Fin.append (default : Fin 0 → A₀.carrier) uScl) t'
          (Fin.natAdd (0 + q) i₂) := by
        rw [Fin.append_right, Fin.append_right, hti₁, heq']
      have h2 := (hpi'.eq_iff (Fin.natAdd (0 + q) i₁) (Fin.natAdd (0 + q) i₂)).1 h1
      rw [Fin.append_right, Fin.append_right, hi₁, hi₂] at h2
      exact hne h2
    have hadj' : (gaifmanGraph L A₀.carrier).Adj a (t' i₂) :=
      gaifmanGraph_adj.2 ⟨hne', l, R, t', hR', ⟨i₁, hti₁⟩, i₂, rfl⟩
    have hx_Scl : t' i₂ ∈ S_cl := .inr ⟨a, ha, hadj'⟩
    refine ⟨t' i₂, hx_Scl, ?_, hadj'⟩
    have h1 : Fin.append (Fin.append (default : Fin 0 → A₀.carrier) uScl) t'
        (Fin.castAdd l (Fin.natAdd 0 (eScl ⟨t' i₂, hx_Scl⟩))) =
        Fin.append (Fin.append (default : Fin 0 → A₀.carrier) uScl) t'
        (Fin.natAdd (0 + q) i₂) := by
      rw [Fin.append_left, Fin.append_right, Fin.append_right]; simp [uScl]
    have h2 := (hpi'.eq_iff (Fin.castAdd l (Fin.natAdd 0 (eScl ⟨t' i₂, hx_Scl⟩)))
      (Fin.natAdd (0 + q) i₂)).1 h1
    rw [Fin.append_left, Fin.append_right, Fin.append_right, hi₂] at h2
    rw [hphiTilde_eq (t' i₂) hx_Scl]
    exact h2
  -- Define S₁_all, phi₁, segIdx₁, and lo₁ on A₁.
  let S₁_all : Set A₁.carrier := phiTilde '' S₀_all
  let phi₁ : A₁.carrier → A₀.carrier := fun b =>
    if hb : b ∈ S₁_all then Classical.choose hb else base₀
  have hphi₁_mem : ∀ {b : A₁.carrier} (hb : b ∈ S₁_all),
      phi₁ b ∈ S₀_all ∧ phiTilde (phi₁ b) = b := fun hb => by
    simp only [phi₁, hb, ↓reduceDIte]
    exact Classical.choose_spec hb
  have hphi₁_phi₀ : ∀ {a : A₀.carrier} (ha : a ∈ S₀_all), phi₁ (phiTilde a) = a := by
    intro a ha
    have hb : phiTilde a ∈ S₁_all := ⟨a, ha, rfl⟩
    obtain ⟨hmem, hmap⟩ := hphi₁_mem hb
    exact hphiTilde_inj (.inl hmem) (.inl ha) hmap
  let segIdx₁ : A₁.carrier → ℕ := fun b =>
    if hb : b ∈ S₁_all then B.segIdx₀ (phi₁ b) else 2 * k + 2
  have hsegIdx₁_ne_mid_iff : ∀ b, segIdx₁ b ≠ 2 * k + 2 ↔ b ∈ S₁_all := by
    intro b
    by_cases hb : b ∈ S₁_all
    · simp only [segIdx₁, hb, ↓reduceDIte, iff_true]
      exact (hphi₁_mem hb).1
    · simp [segIdx₁, hb]
  have hsegIdx₁_le : ∀ b, segIdx₁ b ≤ 4 * k + 3 := by
    intro b
    by_cases hb : b ∈ S₁_all
    · simp only [segIdx₁, hb, ↓reduceDIte]; exact B.segIdx₀_le _
    · simp only [segIdx₁, hb, ↓reduceDIte]; omega
  let loBase₁ : LinearOrder A₁.carrier := (exists_linearOrder_of_finite A₁.carrier).some
  let instLex₁ : LinearOrder (ℕ ×ₗ (WithBot A₀.carrier ×ₗ A₁.carrier)) :=
    let _ : LinearOrder A₀.carrier := B.lo₀
    let _ : LinearOrder A₁.carrier := loBase₁
    inferInstance
  let key₁ : A₁.carrier → ℕ ×ₗ (WithBot A₀.carrier ×ₗ A₁.carrier) := fun b =>
    if hb : b ∈ S₁_all then
      toLex (segIdx₁ b, toLex ((phi₁ b : WithBot A₀.carrier), b))
    else
      toLex (2 * k + 2, toLex ((⊥ : WithBot A₀.carrier), b))
  have hkey₁_inj : Function.Injective key₁ := by
    intro b₁ b₂ h
    have hlast : ∀ y, (ofLex (ofLex (key₁ y)).2).2 = y := fun y => by
      by_cases hy : y ∈ S₁_all <;> simp [key₁, hy]
    rw [← hlast b₁, ← hlast b₂, h]
  let lo₁ : LinearOrder A₁.carrier := @LinearOrder.lift' _ _ instLex₁ key₁ hkey₁_inj
  have hlo₁_lt_iff : ∀ b₁ b₂, lo₁.lt b₁ b₂ ↔ instLex₁.lt (key₁ b₁) (key₁ b₂) := fun _ _ => Iff.rfl
  have hsegIdx₁_lt_imp : ∀ b₁ b₂, segIdx₁ b₁ < segIdx₁ b₂ → lo₁.lt b₁ b₂ := by
    intro b₁ b₂ hlt
    rw [hlo₁_lt_iff]
    let _ : LinearOrder A₀.carrier := B.lo₀
    let _ : LinearOrder A₁.carrier := loBase₁
    have hfst : ∀ y, (ofLex (key₁ y)).1 = segIdx₁ y := fun y => by
      by_cases hy : y ∈ S₁_all <;> simp [key₁, segIdx₁, hy]
    exact Prod.Lex.lt_iff.2 (.inl (by rw [hfst b₁, hfst b₂]; exact hlt))
  have hphi₀_segIdx : ∀ a, B.segIdx₀ a ≠ 2 * k + 2 → segIdx₁ (phiTilde a) = B.segIdx₀ a := by
    intro a ha
    have hb : phiTilde a ∈ S₁_all := ⟨a, ha, rfl⟩
    simp only [segIdx₁, hb, ↓reduceDIte, hphi₁_phi₀ ha]
  have hphi₀_lt_iff : ∀ a b, B.segIdx₀ a ≠ 2 * k + 2 → B.segIdx₀ b ≠ 2 * k + 2 →
      (lo₁.lt (phiTilde a) (phiTilde b) ↔ B.lo₀.lt a b) := by
    intro a b ha hb
    let _ : LinearOrder A₀.carrier := B.lo₀
    let _ : LinearOrder A₁.carrier := loBase₁
    have hba : phiTilde a ∈ S₁_all := ⟨a, ha, rfl⟩
    have hbb : phiTilde b ∈ S₁_all := ⟨b, hb, rfl⟩
    rw [hlo₁_lt_iff]
    change key₁ (phiTilde a) < key₁ (phiTilde b) ↔ B.lo₀.lt a b
    simp only [key₁, hba, hbb, ↓reduceDIte, hphi₁_phi₀ ha, hphi₁_phi₀ hb, hphi₀_segIdx a ha,
      hphi₀_segIdx b hb, Prod.Lex.lt_iff]
    constructor
    · rintro (h | ⟨_, h2 | ⟨heq, hlt⟩⟩)
      · exact B.segIdx₀_lt_imp_lt a b h
      · exact WithBot.coe_lt_coe.1 h2
      · exfalso
        have hab : a = b := WithBot.coe_injective heq
        subst hab
        exact lt_irrefl _ hlt
    · intro hlt
      rcases lt_trichotomy (B.segIdx₀ a) (B.segIdx₀ b) with h1 | h2 | h3
      · exact .inl h1
      · exact .inr ⟨h2, .inl (WithBot.coe_lt_coe.2 hlt)⟩
      · exact absurd (B.segIdx₀_lt_imp_lt b a h3) (not_lt_of_gt hlt)
  -- Neighbor closure on A₁.
  have hadj_seg₁ : ∀ {r : ℕ}, r < 2 * k → ∀ {b y : A₁.carrier},
      (segIdx₁ b ≤ 1 + r ∨ 4 * k + 3 - r ≤ segIdx₁ b) →
      (gaifmanGraph L A₁.carrier).Adj b y →
      (segIdx₁ y ≤ 1 + (r + 1) ∨ 4 * k + 3 - (r + 1) ≤ segIdx₁ y) := by
    intro r hr b y hb hadj
    have hb_ne : segIdx₁ b ≠ 2 * k + 2 := by rcases hb with h1 | h2 <;> omega
    have hb_S1 : b ∈ S₁_all := (hsegIdx₁_ne_mid_iff b).1 hb_ne
    obtain ⟨ha_S0, hmap⟩ := hphi₁_mem hb_S1
    obtain ⟨x, _, hxy, hadj0⟩ := hphiTilde_adj_pullback ha_S0 (hmap.symm ▸ hadj)
    have ha_seg : B.segIdx₀ (phi₁ b) ≤ 1 + r ∨ 4 * k + 3 - r ≤ B.segIdx₀ (phi₁ b) := by
      simpa [segIdx₁, hb_S1] using hb
    have hx_seg := B.adj_seg₀ hr ha_seg hadj0
    have hx_ne : B.segIdx₀ x ≠ 2 * k + 2 := by rcases hx_seg with h1 | h2 <;> omega
    rw [← hxy, hphi₀_segIdx x hx_ne]
    exact hx_seg
  have hadj_rare₁ : ∀ {b y : A₁.carrier}, segIdx₁ b = 0 → (gaifmanGraph L A₁.carrier).Adj b y →
      segIdx₁ y ≤ 1 := by
    intro b y hb hadj
    have hb_S1 : b ∈ S₁_all := (hsegIdx₁_ne_mid_iff b).1 (by omega)
    obtain ⟨ha_S0, hmap⟩ := hphi₁_mem hb_S1
    obtain ⟨x, _, hxy, hadj0⟩ := hphiTilde_adj_pullback ha_S0 (hmap.symm ▸ hadj)
    have ha0 : B.segIdx₀ (phi₁ b) = 0 := by simpa [segIdx₁, hb_S1] using hb
    have hx1 : B.segIdx₀ x ≤ 1 := B.adj_rare₀ ha0 hadj0
    rw [← hxy, hphi₀_segIdx x (by omega)]
    exact hx1
  -- Multi-step ball containment in S₀^{2k} and S₁^{2k}.
  have hball_seg₀ : ∀ {s r : ℕ}, r + s ≤ 2 * k → ∀ {a x : A₀.carrier},
      (B.segIdx₀ a ≤ 1 + r ∨ 4 * k + 3 - r ≤ B.segIdx₀ a) →
      (gaifmanGraph L A₀.carrier).edist a x ≤ s →
      (B.segIdx₀ x ≤ 1 + (r + s) ∨ 4 * k + 3 - (r + s) ≤ B.segIdx₀ x) := by
    intro s
    induction s with
    | zero =>
      intro r _ a x ha hd
      have hax : a = x := SimpleGraph.edist_eq_zero_iff.1
        (nonpos_iff_eq_zero.1 (by exact_mod_cast hd))
      simpa [hax] using ha
    | succ s ih =>
      intro r hrs a x ha hd
      rcases exists_adj_of_edist_le_succ hd with rfl | ⟨z, haz, hzx⟩
      · rcases ha with h1 | h2
        · exact .inl (by omega)
        · exact .inr (by omega)
      · have hz := B.adj_seg₀ (by omega) ha haz
        have hx := ih (r := r + 1) (by omega) hz hzx
        simpa [Nat.add_assoc, Nat.add_comm 1 s] using hx
  have hball_seg₁ : ∀ {s r : ℕ}, r + s ≤ 2 * k → ∀ {b y : A₁.carrier},
      (segIdx₁ b ≤ 1 + r ∨ 4 * k + 3 - r ≤ segIdx₁ b) →
      (gaifmanGraph L A₁.carrier).edist b y ≤ s →
      (segIdx₁ y ≤ 1 + (r + s) ∨ 4 * k + 3 - (r + s) ≤ segIdx₁ y) := by
    intro s
    induction s with
    | zero =>
      intro r _ b y hb hd
      have hby : b = y := SimpleGraph.edist_eq_zero_iff.1
        (nonpos_iff_eq_zero.1 (by exact_mod_cast hd))
      simpa [hby] using hb
    | succ s ih =>
      intro r hrs b y hb hd
      rcases exists_adj_of_edist_le_succ hd with rfl | ⟨z, hbz, hzy⟩
      · rcases hb with h1 | h2
        · exact .inl (by omega)
        · exact .inr (by omega)
      · have hz := hadj_seg₁ (by omega) hb hbz
        have hy := ih (r := r + 1) (by omega) hz hzy
        simpa [Nat.add_assoc, Nat.add_comm 1 s] using hy
  have hphi₀_adj : ∀ {a x : A₀.carrier}, a ∈ S₀_all → x ∈ S₀_all →
      ((gaifmanGraph L A₁.carrier).Adj (phiTilde a) (phiTilde x) ↔
        (gaifmanGraph L A₀.carrier).Adj a x) := by
    intro a x ha hx
    constructor
    · intro hadj
      obtain ⟨x', hx'Scl, hx'eq, hadj'⟩ := hphiTilde_adj_pullback ha hadj
      have hxx : x' = x := hphiTilde_inj hx'Scl (.inl hx) hx'eq
      exact hxx ▸ hadj'
    · intro hadj
      obtain ⟨hne, l, R, t, hR, ⟨i₁, hi₁⟩, i₂, hi₂⟩ := gaifmanGraph_adj.1 hadj
      have ht_Scl : ∀ j, t j ∈ S_cl := fun j => by
        by_cases heq : a = t j
        · exact .inl (heq ▸ ha)
        · exact .inr ⟨a, ha, gaifmanGraph_adj.2 ⟨heq, l, R, t, hR, ⟨i₁, hi₁⟩, j, rfl⟩⟩
      have hR1 : Structure.RelMap R (phiTilde ∘ t) :=
        (relStruct_relMap_orig R (phiTilde ∘ t)).1
          ((hphiTilde_rel (RelLangRel.orig R) t ht_Scl).2 ((relStruct_relMap_orig R t).2 hR))
      have hne1 : phiTilde a ≠ phiTilde x := fun heq => hne (hphiTilde_inj (.inl ha) (.inl hx) heq)
      exact gaifmanGraph_adj.2 ⟨hne1, l, R, phiTilde ∘ t, hR1,
        ⟨i₁, by simp [hi₁]⟩, i₂, by simp [hi₂]⟩
  -- Lemma lem:envpres on A₀ and A₁.
  have henvIso_phi₀ : ∀ a : A₀.carrier,
      (B.segIdx₀ a ≤ 1 + k ∨ 4 * k + 3 - k ≤ B.segIdx₀ a) →
      IsOrderedEnvIso L k B.lo₀ lo₁ a (phiTilde a) phiTilde := by
    intro a ha
    have ha_S0 : a ∈ S₀_all := by
      change B.segIdx₀ a ≠ 2 * k + 2; rcases ha with h1 | h2 <;> omega
    have hsub₀ : ∀ x ∈ ball L (fun _ : Fin 1 => a) k, x ∈ S₀_all := fun x hx => by
      have hseg := hball_seg₀ (s := k) (r := k) (by omega) ha (mem_ball_const.1 hx)
      change B.segIdx₀ x ≠ 2 * k + 2
      rcases hseg with h1 | h2 <;> omega
    have hsub₁ : ∀ y ∈ ball L (fun _ : Fin 1 => phiTilde a) k, y ∈ S₁_all := fun y hy => by
      have ha1 : segIdx₁ (phiTilde a) ≤ 1 + k ∨ 4 * k + 3 - k ≤ segIdx₁ (phiTilde a) := by
        rw [hphi₀_segIdx a ha_S0]; exact ha
      have hseg := hball_seg₁ (s := k) (r := k) (by omega) ha1 (mem_ball_const.1 hy)
      exact (hsegIdx₁_ne_mid_iff y).1 (by rcases hseg with h1 | h2 <;> omega)
    have hball0 : @ball (relLang L) A₀.carrier (relStruct L A₀.carrier) 1 (fun _ => a) k =
        ball L (fun _ : Fin 1 => a) k := ball_relStruct L _ k
    have hball1 : @ball (relLang L) A₁.carrier (relStruct L A₁.carrier) 1
        (fun _ => phiTilde a) k = ball L (fun _ : Fin 1 => phiTilde a) k := ball_relStruct L _ k
    have hmaps : Set.MapsTo phiTilde (ball L (fun _ : Fin 1 => a) k)
        (ball L (fun _ : Fin 1 => phiTilde a) k) := by
      intro x hx
      rw [mem_ball_const] at hx ⊢
      have hne : (gaifmanGraph L A₀.carrier).edist a x ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top _) hx
      obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
      have hplen : p.length ≤ k := by rw [← hp, Nat.cast_le] at hx; exact hx
      have hrev : ∀ {z y : A₀.carrier} (q : (gaifmanGraph L A₀.carrier).Walk z y),
          a = y → q.length ≤ k →
          (gaifmanGraph L A₁.carrier).edist (phiTilde a) (phiTilde z) ≤ q.length := by
        intro z y q
        induction q with
        | nil => intro hy _; subst hy; simp
        | @cons w₁ w₂ w₃ hadj rest ih =>
          intro hw₃ hq
          subst hw₃
          have hrest_le : rest.length ≤ k := by
            simp only [SimpleGraph.Walk.length_cons] at hq; omega
          have hw₂_ed : (gaifmanGraph L A₀.carrier).edist a w₂ ≤ (rest.length : ℕ∞) := by
            simpa only [SimpleGraph.Walk.length_reverse] using SimpleGraph.edist_le rest.reverse
          have hw₁_ed : (gaifmanGraph L A₀.carrier).edist a w₁ ≤
              ((SimpleGraph.Walk.cons hadj rest).length : ℕ∞) := by
            simpa only [SimpleGraph.Walk.length_reverse] using
              SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj rest).reverse
          have hw₂_ball : w₂ ∈ ball L (fun _ : Fin 1 => a) k :=
            mem_ball_const.2 (hw₂_ed.trans (by exact_mod_cast hrest_le))
          have hw₁_ball : w₁ ∈ ball L (fun _ : Fin 1 => a) k :=
            mem_ball_const.2 (hw₁_ed.trans (by exact_mod_cast hq))
          have hadj1 : (gaifmanGraph L A₁.carrier).Adj (phiTilde w₂) (phiTilde w₁) :=
            (hphi₀_adj (hsub₀ w₂ hw₂_ball) (hsub₀ w₁ hw₁_ball)).2 hadj.symm
          calc (gaifmanGraph L A₁.carrier).edist (phiTilde a) (phiTilde w₁)
              ≤ (gaifmanGraph L A₁.carrier).edist (phiTilde a) (phiTilde w₂) +
                  (gaifmanGraph L A₁.carrier).edist (phiTilde w₂) (phiTilde w₁) :=
                SimpleGraph.edist_triangle
            _ ≤ rest.length + 1 :=
                add_le_add (ih rfl hrest_le)
                  (SimpleGraph.edist_le_one_iff_adj_or_eq.2 (.inl hadj1))
            _ = ((SimpleGraph.Walk.cons hadj rest).length : ℕ∞) := by
                simp [SimpleGraph.Walk.length_cons]
      exact (hrev p.reverse rfl (by simpa using hplen)).trans
        (by simpa [SimpleGraph.Walk.length_reverse] using
          (Nat.cast_le.2 hplen : (p.length : ℕ∞) ≤ k))
    have hsurj : Set.SurjOn phiTilde (ball L (fun _ : Fin 1 => a) k)
        (ball L (fun _ : Fin 1 => phiTilde a) k) := by
      intro y hy
      have hy_S1 : y ∈ S₁_all := hsub₁ y hy
      refine ⟨phi₁ y, ?_, (hphi₁_mem hy_S1).2⟩
      rw [mem_ball_const] at hy ⊢
      have hne : (gaifmanGraph L A₁.carrier).edist (phiTilde a) y ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top _) hy
      obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
      have hplen : p.length ≤ k := by rw [← hp, Nat.cast_le] at hy; exact hy
      have hrev : ∀ {z w : A₁.carrier} (q : (gaifmanGraph L A₁.carrier).Walk z w),
          phiTilde a = w → q.length ≤ k →
          (gaifmanGraph L A₀.carrier).edist a (phi₁ z) ≤ q.length := by
        intro z w q
        induction q with
        | nil => intro hw _; subst hw; rw [hphi₁_phi₀ ha_S0]; simp
        | @cons w₁ w₂ w₃ hadj rest ih =>
          intro hw₃ hq
          subst hw₃
          have hrest_le : rest.length ≤ k := by
            simp only [SimpleGraph.Walk.length_cons] at hq; omega
          have hw₂_ed : (gaifmanGraph L A₁.carrier).edist (phiTilde a) w₂ ≤
              (rest.length : ℕ∞) := by
            simpa only [SimpleGraph.Walk.length_reverse] using SimpleGraph.edist_le rest.reverse
          have hw₁_ed : (gaifmanGraph L A₁.carrier).edist (phiTilde a) w₁ ≤
              ((SimpleGraph.Walk.cons hadj rest).length : ℕ∞) := by
            simpa only [SimpleGraph.Walk.length_reverse] using
              SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj rest).reverse
          have hw₂_ball : w₂ ∈ ball L (fun _ : Fin 1 => phiTilde a) k :=
            mem_ball_const.2 (hw₂_ed.trans (by exact_mod_cast hrest_le))
          have hw₁_ball : w₁ ∈ ball L (fun _ : Fin 1 => phiTilde a) k :=
            mem_ball_const.2 (hw₁_ed.trans (by exact_mod_cast hq))
          have hmem2 := hphi₁_mem (hsub₁ w₂ hw₂_ball)
          have hmem1 := hphi₁_mem (hsub₁ w₁ hw₁_ball)
          have hadj0 : (gaifmanGraph L A₀.carrier).Adj (phi₁ w₂) (phi₁ w₁) :=
            (hphi₀_adj hmem2.1 hmem1.1).1 (by rw [hmem2.2, hmem1.2]; exact hadj.symm)
          calc (gaifmanGraph L A₀.carrier).edist a (phi₁ w₁)
              ≤ (gaifmanGraph L A₀.carrier).edist a (phi₁ w₂) +
                  (gaifmanGraph L A₀.carrier).edist (phi₁ w₂) (phi₁ w₁) :=
                SimpleGraph.edist_triangle
            _ ≤ rest.length + 1 :=
                add_le_add (ih rfl hrest_le)
                  (SimpleGraph.edist_le_one_iff_adj_or_eq.2 (.inl hadj0))
            _ = ((SimpleGraph.Walk.cons hadj rest).length : ℕ∞) := by
                simp [SimpleGraph.Walk.length_cons]
      exact (hrev p.reverse rfl (by simpa using hplen)).trans
        (by simpa [SimpleGraph.Walk.length_reverse] using
          (Nat.cast_le.2 hplen : (p.length : ℕ∞) ≤ k))
    refine ⟨⟨?_, fun _ => rfl, fun R t ht => ?_⟩, fun x hx y hy => ?_⟩
    · rw [hball0, hball1]
      exact ⟨hmaps, fun x hx y hy hxy => hphiTilde_inj (.inl (hsub₀ x hx)) (.inl (hsub₀ y hy)) hxy,
        hsurj⟩
    · rw [hball0] at ht
      exact hphiTilde_rel R t (fun i => .inl (hsub₀ (t i) (ht i)))
    · exact (hphi₀_lt_iff x y (hsub₀ x hx) (hsub₀ y hy)).symm
  have henvIso_phi₁ : ∀ b : A₁.carrier,
      (segIdx₁ b ≤ 1 + k ∨ 4 * k + 3 - k ≤ segIdx₁ b) →
      IsOrderedEnvIso L k lo₁ B.lo₀ b (phi₁ b) phi₁ := by
    intro b hb
    have hb_S1 : b ∈ S₁_all := (hsegIdx₁_ne_mid_iff b).1 (by rcases hb with h1 | h2 <;> omega)
    obtain ⟨ha_S0, hmap⟩ := hphi₁_mem hb_S1
    have ha_seg : B.segIdx₀ (phi₁ b) ≤ 1 + k ∨ 4 * k + 3 - k ≤ B.segIdx₀ (phi₁ b) := by
      simpa [segIdx₁, hb_S1] using hb
    have H0 := henvIso_phi₀ (phi₁ b) ha_seg
    rw [hmap] at H0
    have hball0 : @ball (relLang L) A₀.carrier (relStruct L A₀.carrier) 1 (fun _ => phi₁ b) k =
        ball L (fun _ : Fin 1 => phi₁ b) k := ball_relStruct L _ k
    have hball1 : @ball (relLang L) A₁.carrier (relStruct L A₁.carrier) 1 (fun _ => b) k =
        ball L (fun _ : Fin 1 => b) k := ball_relStruct L _ k
    have hbij0 : Set.BijOn phiTilde (ball L (fun _ : Fin 1 => phi₁ b) k)
        (ball L (fun _ : Fin 1 => b) k) := by
      simpa only [hball0, hball1] using H0.nbhdIso.bijOn
    have hsub₀ : ∀ x ∈ ball L (fun _ : Fin 1 => phi₁ b) k, x ∈ S₀_all := fun x hx => by
      have hseg := hball_seg₀ (s := k) (r := k) (by omega) ha_seg (mem_ball_const.1 hx)
      change B.segIdx₀ x ≠ 2 * k + 2
      rcases hseg with h1 | h2 <;> omega
    have hsub₁ : ∀ y ∈ ball L (fun _ : Fin 1 => b) k, y ∈ S₁_all := fun y hy => by
      have hseg := hball_seg₁ (s := k) (r := k) (by omega) hb (mem_ball_const.1 hy)
      exact (hsegIdx₁_ne_mid_iff y).1 (by rcases hseg with h1 | h2 <;> omega)
    have hinv : Set.InvOn phiTilde phi₁ (ball L (fun _ : Fin 1 => b) k)
        (ball L (fun _ : Fin 1 => phi₁ b) k) :=
      ⟨fun y hy => (hphi₁_mem (hsub₁ y hy)).2, fun x hx => hphi₁_phi₀ (hsub₀ x hx)⟩
    have hbij1 : Set.BijOn phi₁ (ball L (fun _ : Fin 1 => b) k)
        (ball L (fun _ : Fin 1 => phi₁ b) k) := hbij0.symm hinv
    refine ⟨⟨by simpa only [hball0, hball1] using hbij1, fun _ => rfl, fun R t ht => ?_⟩,
      fun x hx y hy => ?_⟩
    · rw [hball1] at ht
      have hcomp : phiTilde ∘ (phi₁ ∘ t) = t := funext fun i => (hphi₁_mem (hsub₁ (t i) (ht i))).2
      have hrel := H0.nbhdIso.relMap_iff R (phi₁ ∘ t)
        (fun i => by rw [hball0]; exact hbij1.mapsTo (ht i))
      rw [hcomp] at hrel
      exact hrel.symm
    · have hx0 := hbij1.mapsTo hx
      have hy0 := hbij1.mapsTo hy
      have hlt := H0.lt_iff (phi₁ x) hx0 (phi₁ y) hy0
      rw [(hphi₁_mem (hsub₁ x hx)).2, (hphi₁_mem (hsub₁ y hy)).2] at hlt
      exact hlt.symm
  -- Constants and rare completeness on A₁.
  have hconst₁ : ∀ c : L.Constants, segIdx₁ (Structure.funMap c Fin.elim0) = 0 := by
    intro c
    have hc0 : B.segIdx₀ (Structure.funMap c Fin.elim0) ≠ 2 * k + 2 := by
      rw [B.const_segIdx₀ c]; omega
    have hrel := hphiTilde_rel (RelLangRel.const c) (fun _ : Fin 1 => Structure.funMap c Fin.elim0)
      (fun _ => .inl hc0)
    have hphi_c : phiTilde (Structure.funMap c Fin.elim0) = Structure.funMap c Fin.elim0 :=
      (relStruct_relMap_const c _).1 (hrel.2 ((relStruct_relMap_const c _).2 rfl))
    rw [← hphi_c, hphi₀_segIdx _ hc0, B.const_segIdx₀ c]
  have hnot_rare₀ : ∀ a : A₀.carrier, B.segIdx₀ a ≠ 0 → neighTypeOf k A₀ hA₀ a ∈ freq := by
    intro a ha
    by_contra hnr
    exact ha (B.rare_of_not_freq a hnr)
  have hnot_rare₁ : ∀ b : A₁.carrier, segIdx₁ b ≠ 0 → neighTypeOf k A₁ hA₁ b ∈ freq := by
    intro b hb
    by_contra hnr
    let τ := neighTypeOf k A₁ hA₁ b
    have hτ_nr : τ ∉ freq := hnr
    have hocc_lt : occCount k A₀ hA₀ τ < t₀ := by
      rw [← not_le]
      exact (mt (mem_freqTypes_iff (k := k) (m := m) (δ := δ) (hA := hA₀)).2) hτ_nr
    have hocc_leT : occCount k A₀ hA₀ τ ≤ T :=
      le_trans (le_of_lt hocc_lt) (isValidFreqThreshold_iff.1 (minFreqThreshold_spec k m δ hA₀)).1
    have hocc_eq : occCount k A₀ hA₀ τ = occCount k A₁ hA₁ τ := by
      rcases (nbhdCountEqUpTo_iff.1 hnbhd) τ with h | ⟨h1, _⟩
      · exact h
      · omega
    let Occ₀ : Set A₀.carrier := {a | neighTypeOf k A₀ hA₀ a = τ}
    let Occ₁ : Set A₁.carrier := {y | neighTypeOf k A₁ hA₁ y = τ}
    have hOcc₀_zero : ∀ a ∈ Occ₀, B.segIdx₀ a = 0 := fun a ha =>
      B.rare_of_not_freq a (by change neighTypeOf k A₀ hA₀ a ∉ freq; rw [ha]; exact hτ_nr)
    have himg_sub : phiTilde '' Occ₀ ⊆ Occ₁ := by
      rintro _ ⟨a, ha, rfl⟩
      have ha0 : B.segIdx₀ a = 0 := hOcc₀_zero a ha
      have hiso := henvIso_phi₀ a (.inl (by omega))
      have henv := (envTypeOf_eq_iff k hA₀ B.lo₀ hA₁ lo₁ a (phiTilde a)).2
        (orderedEnvEquiv_iff.2 ⟨phiTilde, hiso⟩)
      have hnt : neighTypeOf k A₁ hA₁ (phiTilde a) = neighTypeOf k A₀ hA₀ a := by
        rw [← envTypeOf_toNeighType k A₁ hA₁ lo₁ (phiTilde a), ← henv,
          envTypeOf_toNeighType k A₀ hA₀ B.lo₀ a]
      exact hnt.trans ha
    have hcard_eq : (phiTilde '' Occ₀).ncard = Occ₁.ncard := by
      have hinj : Set.InjOn phiTilde Occ₀ := hphiTilde_inj.mono fun a ha =>
        Set.mem_union_left _ (by change B.segIdx₀ a ≠ 2 * k + 2; have := hOcc₀_zero a ha; omega)
      rw [hinj.ncard_image]
      simpa only [Occ₀, Occ₁, occCount_eq] using hocc_eq
    have hEq : phiTilde '' Occ₀ = Occ₁ :=
      Set.eq_of_subset_of_ncard_le himg_sub (le_of_eq hcard_eq.symm) (Set.toFinite Occ₁)
    have hb_mem : b ∈ phiTilde '' Occ₀ := hEq.symm ▸ rfl
    obtain ⟨a, ha, hab⟩ := hb_mem
    have ha0 : B.segIdx₀ a = 0 := hOcc₀_zero a ha
    have hb0 : segIdx₁ b = 0 := by rw [← hab, hphi₀_segIdx a (by omega), ha0]
    exact hb hb0
  let pinL₁ : Fin (k + 1) → (σ : EnvType L d k) → σ.toNeighType ∈ freq → Fin μ → A₁.carrier :=
    fun j σ hσ t => phiTilde (B.pinL₀ j σ hσ t)
  let pinR₁ : Fin (k + 1) → (σ : EnvType L d k) → σ.toNeighType ∈ freq → Fin μ → A₁.carrier :=
    fun j σ hσ t => phiTilde (B.pinR₀ j σ hσ t)
  have hpinL₀_idx : ∀ j σ hσ t, B.segIdx₀ (B.pinL₀ j σ hσ t) = 1 + j.val := fun j σ hσ t =>
    B.pinL₀_ball_segIdx j σ hσ t (B.pinL₀ j σ hσ t) (mem_ball_self _ k 0)
  have hpinR₀_idx : ∀ j σ hσ t, B.segIdx₀ (B.pinR₀ j σ hσ t) = 4 * k + 3 - j.val := fun j σ hσ t =>
    B.pinR₀_ball_segIdx j σ hσ t (B.pinR₀ j σ hσ t) (mem_ball_self _ k 0)
  refine ⟨{
    lo₀ := B.lo₀
    lo₁ := lo₁
    freq := freq
    freq_nonempty := ⟨τ₀, hτ₀⟩
    segIdx₀ := B.segIdx₀
    segIdx₁ := segIdx₁
    segIdx₀_le := B.segIdx₀_le
    segIdx₁_le := hsegIdx₁_le
    segIdx₀_lt_imp_lt := B.segIdx₀_lt_imp_lt
    segIdx₁_lt_imp_lt := hsegIdx₁_lt_imp
    phi₀ := phiTilde
    phi₁ := phi₁
    phi₀_segIdx := hphi₀_segIdx
    phi₁_segIdx := fun b hb => by
      have hb_S1 := (hsegIdx₁_ne_mid_iff b).1 hb
      simp [segIdx₁, hb_S1]
    phi₁_phi₀ := fun a ha => hphi₁_phi₀ ha
    phi₀_phi₁ := fun b hb => (hphi₁_mem ((hsegIdx₁_ne_mid_iff b).1 hb)).2
    phi₀_relMap := fun R t ht => hphiTilde_rel R t (fun i => .inl (ht i))
    phi₀_lt_iff := hphi₀_lt_iff
    const_segIdx₀ := B.const_segIdx₀
    const_segIdx₁ := hconst₁
    adj_seg₀ := B.adj_seg₀
    adj_seg₁ := hadj_seg₁
    adj_rare₀ := B.adj_rare₀
    adj_rare₁ := hadj_rare₁
    envIso_phi₀ := henvIso_phi₀
    envIso_phi₁ := henvIso_phi₁
    not_rare_mem_freq₀ := hnot_rare₀
    not_rare_mem_freq₁ := hnot_rare₁
    pinL₀ := B.pinL₀
    pinL₁ := pinL₁
    pinR₀ := B.pinR₀
    pinR₁ := pinR₁
    pinL₀_segIdx := hpinL₀_idx
    pinL₁_segIdx := fun j σ hσ t => by
      have hidx := hpinL₀_idx j σ hσ t; have hj := j.isLt
      rw [hphi₀_segIdx _ (by omega), hidx]
    pinR₀_segIdx := hpinR₀_idx
    pinR₁_segIdx := fun j σ hσ t => by
      have hidx := hpinR₀_idx j σ hσ t; have hj := j.isLt
      rw [hphi₀_segIdx _ (by omega), hidx]
    pinL₀_envType := B.pinL₀_envType
    pinL₁_envType := fun j σ hσ t => by
      have hidx := hpinL₀_idx j σ hσ t; have hj := j.isLt
      have hiso := henvIso_phi₀ (B.pinL₀ j σ hσ t) (.inl (by omega))
      have heqE := (envTypeOf_eq_iff k hA₀ B.lo₀ hA₁ lo₁ _ _).2
        (orderedEnvEquiv_iff.2 ⟨phiTilde, hiso⟩)
      rw [← heqE]
      exact B.pinL₀_envType j σ hσ t
    pinR₀_envType := B.pinR₀_envType
    pinR₁_envType := fun j σ hσ t => by
      have hidx := hpinR₀_idx j σ hσ t; have hj := j.isLt
      have hiso := henvIso_phi₀ (B.pinR₀ j σ hσ t) (.inr (by omega))
      have heqE := (envTypeOf_eq_iff k hA₀ B.lo₀ hA₁ lo₁ _ _).2
        (orderedEnvEquiv_iff.2 ⟨phiTilde, hiso⟩)
      rw [← heqE]
      exact B.pinR₀_envType j σ hσ t
    pinL₀_ball_one := fun hk j σ hσ t x hx => B.pinL₀_ball_segIdx j σ hσ t x (ball_mono hk hx)
    pinL₁_ball_one := fun hk j σ hσ t y hy => by
      have hidx := hpinL₀_idx j σ hσ t; have hj := j.isLt
      have hiso := henvIso_phi₀ (B.pinL₀ j σ hσ t) (.inl (by omega))
      have hyk : y ∈ @ball (relLang L) A₁.carrier (relStruct L A₁.carrier) 1
          (fun _ => pinL₁ j σ hσ t) k := by
        rw [ball_relStruct]; exact ball_mono hk hy
      obtain ⟨x, hx, hxy⟩ := hiso.nbhdIso.bijOn.surjOn hyk
      rw [ball_relStruct] at hx
      have hxidx := B.pinL₀_ball_segIdx j σ hσ t x hx
      rw [← hxy, hphi₀_segIdx x (by omega), hxidx]
    pinR₀_ball_one := fun hk j σ hσ t x hx => B.pinR₀_ball_segIdx j σ hσ t x (ball_mono hk hx)
    pinR₁_ball_one := fun hk j σ hσ t y hy => by
      have hidx := hpinR₀_idx j σ hσ t; have hj := j.isLt
      have hiso := henvIso_phi₀ (B.pinR₀ j σ hσ t) (.inr (by omega))
      have hyk : y ∈ @ball (relLang L) A₁.carrier (relStruct L A₁.carrier) 1
          (fun _ => pinR₁ j σ hσ t) k := by
        rw [ball_relStruct]; exact ball_mono hk hy
      obtain ⟨x, hx, hxy⟩ := hiso.nbhdIso.bijOn.surjOn hyk
      rw [ball_relStruct] at hx
      have hxidx := B.pinR₀_ball_segIdx j σ hσ t x hx
      rw [← hxy, hphi₀_segIdx x (by omega), hxidx]
    pinL₀_inj := B.pinL₀_inj
    pinL₁_inj := fun j σ hσ t₁ t₂ h => by
      have hj := j.isLt
      have h1 : B.pinL₀ j σ hσ t₁ ∈ S_cl := .inl (by
        change B.segIdx₀ _ ≠ 2 * k + 2; have := hpinL₀_idx j σ hσ t₁; omega)
      have h2 : B.pinL₀ j σ hσ t₂ ∈ S_cl := .inl (by
        change B.segIdx₀ _ ≠ 2 * k + 2; have := hpinL₀_idx j σ hσ t₂; omega)
      exact B.pinL₀_inj j σ hσ (hphiTilde_inj h1 h2 h)
    pinR₀_inj := B.pinR₀_inj
    pinR₁_inj := fun j σ hσ t₁ t₂ h => by
      have hj := j.isLt
      have h1 : B.pinR₀ j σ hσ t₁ ∈ S_cl := .inl (by
        change B.segIdx₀ _ ≠ 2 * k + 2; have := hpinR₀_idx j σ hσ t₁; omega)
      have h2 : B.pinR₀ j σ hσ t₂ ∈ S_cl := .inl (by
        change B.segIdx₀ _ ≠ 2 * k + 2; have := hpinR₀_idx j σ hσ t₂; omega)
      exact B.pinR₀_inj j σ hσ (hphiTilde_inj h1 h2 h)
  }⟩

end Papers.arxiv_2207_04986
