module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12543.Defs
public import Papers.arxiv_2208_12543.PLTools
public import Papers.arxiv_2208_12543.FirstOrder
public import Papers.arxiv_2208_12543.SHierarchyCore
public import Papers.arxiv_2208_12543.SHierarchyFO
public import Papers.arxiv_2208_12543.SHierarchyFOSem
public import Papers.arxiv_2208_12543.SHierarchyFPT
public import Papers.arxiv_2208_12543.ModulatorHard
public import Papers.arxiv_2208_12543.VertexCoverW3
import Papers.arxiv_2208_12543.SHierarchyBFS
import Papers.arxiv_2208_12543.SHierarchyFinder
import Papers.arxiv_2208_12543.SHierarchyPoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The `S`-Hierarchy and Proposition `prop:S_inclusions` (`arXiv:2208.12543`, Section 5)

This module completes Section 5 of Bodlaender–Groenland–Pilipczuk (`arXiv:2208.12543`):

* `SClass`: the `S`-hierarchy (`S[2d - 1]` = FPT-closure of `BinCSP / vc_d`).
* `binCSP_dFold_wHard`: `BinCSP` parameterized by `vc_d(G)` is `W[2d - 1]`-hard for `d ≥ 1`.
* `binCSP_dFold_mem_XSLPPlus`: `BinCSP / vc_d ∈ XSLP⁺` for `d ≥ 1`.
* `binCSPToSigmaFO`, `computableInFPTTime_binCSPToSigmaFO`, `binCSP_dFold_mem_AClass`:
  `BinCSP / vc_d ∈ A[2d - 1]` for `d ≥ 1`.
* **`prop_S_inclusions` (Proposition `prop:S_inclusions`)**: For every `d ≥ 1`,
  `W[2d - 1] ⊆ S[2d - 1] ⊆ A[2d - 1]` and `S[2d - 1] ⊆ XSLP⁺`.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing.MultiTapeTM SimpleGraph

/-! ### Part 1: `SClass`, `W[2d - 1] ⊆ S[2d - 1]`, and `S[2d - 1] ⊆ XSLP⁺` -/

/-- Pairing two FPT-time computable functions preserves `ComputableInFPTTime`. -/
private theorem computableInFPTTime_prod {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {κ : α → ℕ} {f : α → β} {g : α → γ}
    (hf : ComputableInFPTTime f encA encB κ) (hg : ComputableInFPTTime g encA encC κ) :
    ComputableInFPTTime (fun a => (f a, g a)) encA (encPair encB encC) κ := by
  obtain ⟨F₁, c₁, h₁⟩ := hf
  obtain ⟨F₂, c₂, h₂⟩ := hg
  have hO₁ : ComputableInO f encA encB
      (fun a => F₁ (κ a) * ((encA a).length + 1) ^ c₁)
      (fun a => F₁ (κ a) * ((encA a).length + 1) ^ c₁) :=
    .of_bounds h₁ 1 (fun _ => by omega) (fun _ => by omega)
      (fun a => (h₁.length_le a).trans (by omega))
  have hO₂ : ComputableInO g encA encC
      (fun a => F₂ (κ a) * ((encA a).length + 1) ^ c₂)
      (fun a => F₂ (κ a) * ((encA a).length + 1) ^ c₂) :=
    .of_bounds h₂ 1 (fun _ => by omega) (fun _ => by omega)
      (fun a => (h₂.length_le a).trans (by omega))
  have hprod := hO₁.prod hO₂
  have hle (a : α) :
      F₁ (κ a) * ((encA a).length + 1) ^ c₁ + F₂ (κ a) * ((encA a).length + 1) ^ c₂ ≤
        (F₁ (κ a) + F₂ (κ a)) * ((encA a).length + 1) ^ (c₁ + c₂) := by
    have h1 := Nat.mul_le_mul_left (F₁ (κ a))
      (Nat.pow_le_pow_right (Nat.succ_pos (encA a).length) (Nat.le_add_right c₁ c₂))
    have h2 := Nat.mul_le_mul_left (F₂ (κ a))
      (Nat.pow_le_pow_right (Nat.succ_pos (encA a).length) (Nat.le_add_left c₂ c₁))
    rw [Nat.add_mul]; exact Nat.add_le_add h1 h2
  exact ComputableInO.computableInFPTTime (F := fun k => F₁ k + F₂ k) (c := c₁ + c₂)
    (hprod.mono_le hle hle)

public section

/-- **The `S`-hierarchy `S[2d - 1]`** (`arXiv:2208.12543` Section 1 & Section 5): for odd level
`t = 2d - 1` (`d ≥ 1`), the FPT-closure of `BinCSP` parameterized by the `d`-fold vertex cover
number `vc_d(G)`. -/
@[expose] def SClass (t : ℕ) {α : Type} (enc : α ↪ List Bool) (κ : α → ℕ) : Set (Set α) :=
  {P | FPTReducible enc encBinCSP κ
    (fun I => graphDFoldVertexCoverNum ((t + 1) / 2) I.graph) P BinCSP}

/-- For every `d ≥ 1`, `BinCSP` parameterized by `vc_d(G)` is `W[2d - 1]`-hard. -/
theorem binCSP_dFold_wHard {d : ℕ} (hd : 1 ≤ d) :
    WHard (2 * d - 1) encBinCSP (fun I => graphDFoldVertexCoverNum d I.graph) BinCSP := by
  cases d with
  | zero => omega
  | succ d' =>
    cases d' with
    | zero => exact binCSP_dFold1_w1Hard
    | succ d'' =>
      cases d'' with
      | zero =>
        refine lemma_w3hard.trans
          (FPTReducible.of_computableInPolyTime ComputableInPolyTime.id'
            (h := fun k => max 1 k) (fun I => ?_) (fun _ => Iff.rfl))
        have h := graphDFoldVertexCoverNum_le_max_one_modToTreedepth (d := 2) (by omega) I.graph
        simpa [graphModToTreedepth_one_eq_vertexCoverNum] using h
      | succ d''' =>
        have hd_eq : 2 * (d''' + 3) - 1 = 2 * (d''' + 2) + 1 := by omega
        rw [hd_eq]
        refine (cor_w2d_plus_1_hard_treedepth (d''' + 2) (by omega)).trans
          (FPTReducible.of_computableInPolyTime ComputableInPolyTime.id'
            (h := fun k => max 1 k) (fun I => ?_) (fun _ => Iff.rfl))
        exact graphDFoldVertexCoverNum_le_max_one_modToTreedepth
          (d := d''' + 3) (by omega) I.graph

/-- FPT-reduction from `BinCSP / vc_d` to `BinCSPTD` using `findOptimalFatElim` and
`FatElimData.toElimForestData`. -/
@[expose] def binCSPToBinCSPTD (d : ℕ) (I : BinCSPInstance) : BinCSPTDInstance :=
  let res := findOptimalFatElim d I.graph
  ⟨I, res.2.toElimForestData d res.1⟩

theorem binCSPToBinCSPTD_mem_iff {d : ℕ} (hd : 1 ≤ d) (I : BinCSPInstance) :
    I ∈ BinCSP ↔ binCSPToBinCSPTD d I ∈ BinCSPTD := by
  obtain ⟨hk, hval⟩ := findOptimalFatElim_spec hd I.graph
  have hF := FatElimData.toElimForestData_isValidFor hval
  change I ∈ BinCSP ↔
    ((findOptimalFatElim d I.graph).2.toElimForestData d
      (findOptimalFatElim d I.graph).1).IsValidFor I.graph ∧ I ∈ BinCSP
  exact ⟨fun h => ⟨hF, h⟩, fun h => h.2⟩

theorem binCSPToBinCSPTD_param {d : ℕ} (hd : 1 ≤ d) (I : BinCSPInstance) :
    (binCSPToBinCSPTD d I).param = d * graphDFoldVertexCoverNum d I.graph := by
  obtain ⟨hk, _⟩ := findOptimalFatElim_spec hd I.graph
  simp only [binCSPToBinCSPTD, BinCSPTDInstance.param_eq, FatElimData.toElimForestData_eq, hk]

theorem computableInFPTTime_binCSPToBinCSPTD {d : ℕ} (hd : 1 ≤ d) :
    ComputableInFPTTime (binCSPToBinCSPTD d) encBinCSP encBinCSPTD
      (fun I => graphDFoldVertexCoverNum d I.graph) := by
  have hf1 : ComputableInFPTTime (fun I : BinCSPInstance => findOptimalFatElim d I.graph)
      encBinCSP (encPair encNat encFatElimData) (fun I => graphDFoldVertexCoverNum d I.graph) :=
    (computableInFPTTime_findOptimalFatElim hd).comp
      ((computableInPolyTime_binCSPGraph ComputableInPolyTime.id').computableInFPTTime _)
      (h := id) (fun _ => le_rfl)
  have hpair : ComputableInFPTTime (fun I : BinCSPInstance => (I, findOptimalFatElim d I.graph))
      encBinCSP (encPair encBinCSP (encPair encNat encFatElimData))
      (fun I => graphDFoldVertexCoverNum d I.graph) :=
    computableInFPTTime_prod (ComputableInPolyTime.id'.computableInFPTTime _) hf1
  let encMid := encPair encBinCSP (encPair encNat encFatElimData)
  have hpost : ComputableInPolyTime
      (fun p : BinCSPInstance × (ℕ × FatElimData) =>
        (⟨p.1, p.2.2.toElimForestData d p.2.1⟩ : BinCSPTDInstance))
      encMid encBinCSPTD := by
    have hI := ComputableInPolyTime.fst encBinCSP (encPair encNat encFatElimData)
    have hres := ComputableInPolyTime.snd encBinCSP (encPair encNat encFatElimData)
    have hk := (ComputableInPolyTime.fst encNat encFatElimData).comp hres
    have hT := (ComputableInPolyTime.snd encNat encFatElimData).comp hres
    have hF : ComputableInPolyTime
        (fun p : BinCSPInstance × (ℕ × FatElimData) => p.2.2.toElimForestData d p.2.1)
        encMid encElimForestData :=
      (computableInPolyTime_toElimForestData.comp
        ((hT.prod (ComputableInPolyTime.const (encIn := encMid) (encOut := encNat) d)).prod hk))
        |>.of_enc_eq fun _ => rfl
    exact computableInPolyTime_binCSPTDMk hI hF
  have hcomp := (hpost.computableInFPTTime (fun _ => 0)).comp hpair (h := fun _ => 0)
    (fun _ => le_rfl)
  have heq : (fun p : BinCSPInstance × (ℕ × FatElimData) =>
        (⟨p.1, p.2.2.toElimForestData d p.2.1⟩ : BinCSPTDInstance)) ∘
      (fun I : BinCSPInstance => (I, findOptimalFatElim d I.graph)) = binCSPToBinCSPTD d :=
    funext fun _ => rfl
  rwa [heq] at hcomp

theorem binCSP_dFold_mem_XSLPPlus {d : ℕ} (hd : 1 ≤ d) :
    BinCSP ∈ XSLPPlus encBinCSP (fun I => graphDFoldVertexCoverNum d I.graph) :=
  ⟨binCSPToBinCSPTD d, ⟨computableInFPTTime_binCSPToBinCSPTD hd,
    ⟨fun k => d * k, fun I => (binCSPToBinCSPTD_param hd I).le⟩⟩, binCSPToBinCSPTD_mem_iff hd⟩

/-- Full FPT-reduction from `BinCSP / vc_d` to `SigmaFOMC sig5 (2 * d - 1)`. -/
@[expose] def binCSPToSigmaFO (d : ℕ) (I : BinCSPInstance) : SigmaFOMCInstance :=
  let res := findOptimalFatElim d I.graph
  buildSigmaFO d I res.1 res.2

end

/-! ### Part 2: Polynomial-time computability of `buildSigmaFO d` -/

private lemma range_sub_eq_filter (k' m : ℕ) :
    List.range (k' - m) = (List.range k').filter (fun p => decide (p + m < k')) := by
  have hsub : ∀ n, ((List.range n).filter (fun p => decide (p + m < k'))) =
      List.range (min n (k' - m)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.filter_append, ih, List.filter_singleton]
      by_cases h : n + m < k'
      · have hmin : min (n + 1) (k' - m) = n + 1 := by omega
        have hmin' : min n (k' - m) = n := by omega
        simp [h, hmin, hmin', List.range_succ]
      · have hmin : min (n + 1) (k' - m) = min n (k' - m) := by omega
        simp [h, hmin]
  rw [hsub k', show min k' (k' - m) = k' - m by omega]

private lemma poly_binary_max {α : Type} {enc : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun x => max (f x) (g x)) enc encNat :=
  (ComputableInPolyTime.ite' (poly_binary_le hf hg) hg hf).of_enc_eq fun x =>
    congrArg encNat (by
      by_cases h : f x ≤ g x
      · simp [h]
      · simp [h, Nat.max_eq_left (Nat.le_of_not_le h)])

private lemma poly_pairList {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f enc encB)
    (hg : ComputableInPolyTime g enc encB) :
    ComputableInPolyTime (fun x => [f x, g x]) enc (encList encB) :=
  ((ComputableInPolyTime.cons encB).comp (hf.prod
    ((ComputableInPolyTime.cons encB).comp
      (hg.prod (ComputableInPolyTime.const (encOut := encList encB) []))))).of_enc_eq fun _ => rfl

private lemma poly_singletonList {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} (hf : ComputableInPolyTime f enc encB) :
    ComputableInPolyTime (fun x => [f x]) enc (encList encB) :=
  ((ComputableInPolyTime.cons encB).comp
    (hf.prod (ComputableInPolyTime.const (encOut := encList encB) []))).of_enc_eq fun _ => rfl

private lemma poly_listAppend {α β : Type} {enc : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → List β} (hf : ComputableInPolyTime f enc (encList encB))
    (hg : ComputableInPolyTime g enc (encList encB)) :
    ComputableInPolyTime (fun x => f x ++ g x) enc (encList encB) :=
  (ComputableInPolyTime.listAppend encB).comp (hf.prod hg)

private lemma poly_domValBound :
    ComputableInPolyTime domValBound encBinCSP encNat := by
  have hdoms := computableInPolyTime_binCSPDomains ComputableInPolyTime.id'
  have hstep : ComputableInPolyTime
      (fun q : (Unit × ℕ) × (ℕ × ℕ) => max q.1.2 q.2.2)
      (encPair (encPair encUnit encNat) (encPair encNat encNat)) encNat :=
    poly_binary_max
      ((ComputableInPolyTime.snd encUnit encNat).comp (ComputableInPolyTime.fst _ _))
      ((ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd _ _))
  have hfold_mem : ∀ (L : List (ℕ × ℕ)), L.foldl (fun acc p => max acc p.2) 0 = 0 ∨
      ∃ p ∈ L, L.foldl (fun acc p => max acc p.2) 0 = p.2 := by
    intro L
    have hgen : ∀ (L : List (ℕ × ℕ)) (init : ℕ), L.foldl (fun acc p => max acc p.2) init = init ∨
        ∃ p ∈ L, L.foldl (fun acc p => max acc p.2) init = p.2 := by
      intro L
      induction L with
      | nil => intro init; exact Or.inl rfl
      | cons a xs ih =>
        intro init
        simp only [List.foldl_cons]
        rcases ih (max init a.2) with h | ⟨p, hp, h⟩
        · rw [h]
          rcases max_choice init a.2 with h1 | h2
          · exact Or.inl h1
          · exact Or.inr ⟨a, List.mem_cons_self .., h2⟩
        · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, h⟩
    exact hgen L 0
  have hbound : PolyBounded (fun I : BinCSPInstance => (encBinCSP I).length)
      (fun I => (encBinCSP I).length) := PolyBounded.self
  have hfold := ComputableInPolyTime.foldlWith (encP := encUnit) (encA := encPair encNat encNat)
    (encB := encNat) (encL := encList (encPair encNat encNat))
    (par := fun _ => ()) (list := fun I : BinCSPInstance => I.domains) (init := fun _ => 0)
    (step := fun _ acc p => max acc p.2)
    (ComputableInPolyTime.const (encOut := encUnit) ()) hdoms
    (ComputableInPolyTime.const (encOut := encNat) 0) hstep hbound (fun I i _ => by
      rcases hfold_mem (I.domains.take i) with h0 | ⟨p, hp, hp_eq⟩
      · rw [h0]; simp
      · rw [hp_eq]
        have hp_in : p ∈ I.domains := List.mem_of_mem_take hp
        have h1 : (encNat p.2).length ≤ (encPair encNat encNat p).length :=
          snd_length_le_encPair encNat encNat p
        have h2 :
            (encPair encNat encNat p).length ≤ (encList (encPair encNat encNat) I.domains).length :=
          mem_encList_length_le (encPair encNat encNat) hp_in
        have h3 : (encList (encPair encNat encNat) I.domains).length ≤ (encBinCSP I).length :=
          (fst_length_le_encPair _ _ (I.domains, I.constraints)).trans
            (snd_length_le_encPair _ _ (I.graph, (I.domains, I.constraints)))
        exact (h1.trans h2).trans h3)
  exact ComputableInPolyTime.binary_add' hfold (ComputableInPolyTime.const (encOut := encNat) 1)

private lemma poly_fatGetD {γ : Type} {enc : γ ↪ List Bool}
    {fT : γ → FatElimData} {fi : γ → ℕ}
    (hT : ComputableInPolyTime fT enc encFatElimData)
    (hi : ComputableInPolyTime fi enc encUnary) :
    ComputableInPolyTime (fun x => (fT x).getD (fi x) (0, [])) enc
      (encPair encNat (encList encNat)) :=
  ComputableInPolyTime.listGetDWithInput (fallback := (0, [])) hT hi

/-- Polynomial-time computability of `buildSigmaStruct d` for fixed `d`. -/
private theorem computableInPolyTime_buildSigmaStruct (d : ℕ) :
    ComputableInPolyTime
      (fun p : BinCSPInstance × (ℕ × FatElimData) => buildSigmaStruct d p.1 p.2.1 p.2.2)
      (encPair encBinCSP (encPair encNat encFatElimData)) encFinRelStruct := by
  let encMid := encPair encBinCSP (encPair encNat encFatElimData)
  let encE := encPair encNat (encList encNat)
  have hb := ComputableInPolyTime.unary_to_binary
  have hI : ComputableInPolyTime (fun p : BinCSPInstance × (ℕ × FatElimData) => p.1)
      encMid encBinCSP := ComputableInPolyTime.fst _ _
  have hG : ComputableInPolyTime (fun p : BinCSPInstance × (ℕ × FatElimData) => p.1.graph)
      encMid encGraph := computableInPolyTime_binCSPGraph hI
  have hV : ComputableInPolyTime (fun p : BinCSPInstance × (ℕ × FatElimData) => p.1.graph.vertices)
      encMid (encList encNat) :=
    (ComputableInPolyTime.fst (encList encNat) (encList (encPair encNat encNat))).comp
      (hG.of_enc_eq fun _ => rfl)
  have hDoms0 := computableInPolyTime_binCSPDomains hI
  have hDoms : ComputableInPolyTime
      (fun p : BinCSPInstance × (ℕ × FatElimData) =>
        p.1.domains.filter fun q => p.1.graph.vertices.any (· == q.1))
      encMid (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.filterWithInput hDoms0 ?_
    let enc1 := encPair encMid (encPair encNat encNat)
    refine ComputableInPolyTime.anyWithInput (hV.comp (ComputableInPolyTime.fst _ _)) ?_
    exact poly_binary_beq (ComputableInPolyTime.snd enc1 encNat)
      ((ComputableInPolyTime.fst encNat encNat).comp
        ((ComputableInPolyTime.snd encMid (encPair encNat encNat)).comp
          (ComputableInPolyTime.fst enc1 encNat)))
  have hk_in : ComputableInPolyTime (fun p : BinCSPInstance × (ℕ × FatElimData) => p.2.1)
      encMid encNat :=
    (ComputableInPolyTime.fst encNat encFatElimData).comp (ComputableInPolyTime.snd _ _)
  have hT_in : ComputableInPolyTime (fun p : BinCSPInstance × (ℕ × FatElimData) => p.2.2)
      encMid encFatElimData :=
    (ComputableInPolyTime.snd encNat encFatElimData).comp (ComputableInPolyTime.snd _ _)
  have hT₀ : ComputableInPolyTime
      (fun p : BinCSPInstance × (ℕ × FatElimData) =>
        (if p.2.2.isEmpty then [(0, [])] else p.2.2 : FatElimData))
      encMid encFatElimData := by
    have hemp : ComputableInPolyTime
        (fun p : BinCSPInstance × (ℕ × FatElimData) => p.2.2.isEmpty) encMid encBool :=
      (poly_binary_beq (hb.comp ((ComputableInPolyTime.length_list encE).comp hT_in))
        (ComputableInPolyTime.const (encOut := encNat) 0)).of_enc_eq fun p =>
        congrArg encBool (Bool.eq_iff_iff.2 (by simp [List.isEmpty_iff]))
    exact ComputableInPolyTime.ite' hemp
      (ComputableInPolyTime.const (encOut := encFatElimData) [(0, [])]) hT_in
  have hVlenU : ComputableInPolyTime
      (fun p : BinCSPInstance × (ℕ × FatElimData) => p.1.graph.vertices.length)
      encMid encUnary := (ComputableInPolyTime.length_list encNat).comp hV
  have hminU : ComputableInPolyTime
      (fun p : BinCSPInstance × (ℕ × FatElimData) => min p.2.1 p.1.graph.vertices.length)
      encMid encUnary :=
    (ComputableInPolyTime.binary_min_unary' hVlenU hk_in).of_enc_eq fun p =>
      congrArg encUnary (Nat.min_comm _ _)
  have hk'U : ComputableInPolyTime
      (fun p : BinCSPInstance × (ℕ × FatElimData) => max (min p.2.1 p.1.graph.vertices.length) 1)
      encMid encUnary := by
    have hlt1 := ComputableInPolyTime.binary_lt' (hb.comp hminU)
      (ComputableInPolyTime.const (encOut := encNat) 1)
    exact (ComputableInPolyTime.ite' hlt1
      (ComputableInPolyTime.const (encOut := encUnary) 1) hminU).of_enc_eq fun p =>
      congrArg encUnary (by
        by_cases h : min p.2.1 p.1.graph.vertices.length < 1
        · simp [h]; omega
        · simp [h]; omega)
  have hk'B : ComputableInPolyTime
      (fun p : BinCSPInstance × (ℕ × FatElimData) => max (min p.2.1 p.1.graph.vertices.length) 1)
      encMid encNat := hb.comp hk'U
  have hM : ComputableInPolyTime
      (fun p : BinCSPInstance × (ℕ × FatElimData) => domValBound p.1) encMid encNat :=
    poly_domValBound.comp hI
  have hrT₀ : ComputableInPolyTime
      (fun p : BinCSPInstance × (ℕ × FatElimData) =>
        List.range (if p.2.2.isEmpty then [(0, [])] else p.2.2).length)
      encMid (encList encUnary) :=
    ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encE).comp hT₀)
  have hrD : ComputableInPolyTime
      (fun _ : BinCSPInstance × (ℕ × FatElimData) => List.range d) encMid (encList encNat) :=
    ComputableInPolyTime.const _
  have hrD1 : ComputableInPolyTime
      (fun _ : BinCSPInstance × (ℕ × FatElimData) => List.range (d - 1)) encMid (encList encNat) :=
    ComputableInPolyTime.const _
  have hrk' : ComputableInPolyTime
      (fun p : BinCSPInstance × (ℕ × FatElimData) =>
        List.range (max (min p.2.1 p.1.graph.vertices.length) 1))
      encMid (encList encUnary) :=
    ComputableInPolyTime.range.comp hk'U
  -- Helper: polytime `codeTree`, `codeOrigVert`, `codeDummyVert`, `codeOrigVal`, `codeDummyVal`
  have hcodeTree {γ : Type} {enc : γ ↪ List Bool} {fi fs : γ → ℕ}
      (hi : ComputableInPolyTime fi enc encNat) (hs : ComputableInPolyTime fs enc encNat) :
      ComputableInPolyTime (fun x => codeTree d (fi x) (fs x)) enc encNat :=
    ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const (encOut := encNat) 5)
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul' hi (ComputableInPolyTime.const (encOut := encNat) d)) hs)
  have hcodeOV {γ : Type} {enc : γ ↪ List Bool} {fu : γ → ℕ}
      (hu : ComputableInPolyTime fu enc encNat) :
      ComputableInPolyTime (fun x => codeOrigVert (fu x)) enc encNat :=
    ComputableInPolyTime.binary_add' (ComputableInPolyTime.const (encOut := encNat) 1)
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const (encOut := encNat) 5) hu)
  have hcodeDV {γ : Type} {enc : γ ↪ List Bool} {fk fi fs fp : γ → ℕ}
      (hk : ComputableInPolyTime fk enc encNat) (hi : ComputableInPolyTime fi enc encNat)
      (hs : ComputableInPolyTime fs enc encNat) (hp : ComputableInPolyTime fp enc encNat) :
      ComputableInPolyTime (fun x => codeDummyVert d (fk x) (fi x) (fs x) (fp x)) enc encNat :=
    ComputableInPolyTime.binary_add' (ComputableInPolyTime.const (encOut := encNat) 2)
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const (encOut := encNat) 5)
        (ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.binary_mul'
            (ComputableInPolyTime.binary_add'
              (ComputableInPolyTime.binary_mul' hi
                (ComputableInPolyTime.const (encOut := encNat) d))
              hs) hk) hp))
  have hcodeOVal {γ : Type} {enc : γ ↪ List Bool} {fm fu fa : γ → ℕ}
      (hm : ComputableInPolyTime fm enc encNat) (hu : ComputableInPolyTime fu enc encNat)
      (ha : ComputableInPolyTime fa enc encNat) :
      ComputableInPolyTime (fun x => codeOrigVal (fm x) (fu x) (fa x)) enc encNat :=
    ComputableInPolyTime.binary_add' (ComputableInPolyTime.const (encOut := encNat) 3)
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const (encOut := encNat) 5)
        (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' hu hm) ha))
  have hcodeDVal {γ : Type} {enc : γ ↪ List Bool} {fk fi fs fp : γ → ℕ}
      (hk : ComputableInPolyTime fk enc encNat) (hi : ComputableInPolyTime fi enc encNat)
      (hs : ComputableInPolyTime fs enc encNat) (hp : ComputableInPolyTime fp enc encNat) :
      ComputableInPolyTime (fun x => codeDummyVal d (fk x) (fi x) (fs x) (fp x)) enc encNat :=
    ComputableInPolyTime.binary_add' (ComputableInPolyTime.const (encOut := encNat) 4)
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const (encOut := encNat) 5)
        (ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.binary_mul'
            (ComputableInPolyTime.binary_add'
              (ComputableInPolyTime.binary_mul' hi
                (ComputableInPolyTime.const (encOut := encNat) d))
              hs) hk) hp))
  -- Helper: polytime `List.range (k' - origBag.length)` for `(p, i, s)`
  let encIS := encPair (encPair encMid encUnary) encNat
  have hrDummy : ComputableInPolyTime
      (fun q : ((BinCSPInstance × (ℕ × FatElimData)) × ℕ) × ℕ =>
        let T₀ : FatElimData := if q.1.1.2.2.isEmpty then [(0, [])] else q.1.1.2.2
        let k' := max (min q.1.1.2.1 q.1.1.1.graph.vertices.length) 1
        let origBag := if q.2 == 0 then (T₀.getD q.1.2 (0, [])).2 else []
        List.range (k' - origBag.length))
      encIS (encList encUnary) := by
    have hp1 := (ComputableInPolyTime.fst encMid encUnary).comp
      (ComputableInPolyTime.fst (encPair encMid encUnary) encNat)
    have hiU := (ComputableInPolyTime.snd encMid encUnary).comp
      (ComputableInPolyTime.fst (encPair encMid encUnary) encNat)
    have hsB := ComputableInPolyTime.snd (encPair encMid encUnary) encNat
    have horig : ComputableInPolyTime
        (fun q : ((BinCSPInstance × (ℕ × FatElimData)) × ℕ) × ℕ =>
          let T₀ : FatElimData := if q.1.1.2.2.isEmpty then [(0, [])] else q.1.1.2.2
          if q.2 == 0 then (T₀.getD q.1.2 (0, [])).2 else [])
        encIS (encList encNat) :=
      ComputableInPolyTime.ite'
        (poly_binary_beq hsB (ComputableInPolyTime.const (encOut := encNat) 0))
        ((ComputableInPolyTime.snd encNat (encList encNat)).comp
          (poly_fatGetD (hT₀.comp hp1) hiU))
        (ComputableInPolyTime.const (encOut := encList encNat) [])
    have horigLenB : ComputableInPolyTime
        (fun q : ((BinCSPInstance × (ℕ × FatElimData)) × ℕ) × ℕ =>
          let T₀ : FatElimData := if q.1.1.2.2.isEmpty then [(0, [])] else q.1.1.2.2
          (if q.2 == 0 then (T₀.getD q.1.2 (0, [])).2 else []).length)
        encIS encNat :=
      hb.comp ((ComputableInPolyTime.length_list encNat).comp horig)
    have hfilt : ComputableInPolyTime
        (fun q : ((BinCSPInstance × (ℕ × FatElimData)) × ℕ) × ℕ =>
          let T₀ : FatElimData := if q.1.1.2.2.isEmpty then [(0, [])] else q.1.1.2.2
          let k' := max (min q.1.1.2.1 q.1.1.1.graph.vertices.length) 1
          let origBag := if q.2 == 0 then (T₀.getD q.1.2 (0, [])).2 else []
          (List.range k').filter fun r => decide (r + origBag.length < k'))
        encIS (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput (hrk'.comp hp1) ?_
      exact ComputableInPolyTime.binary_lt'
        (ComputableInPolyTime.binary_add'
          (hb.comp (ComputableInPolyTime.snd encIS encUnary))
          (horigLenB.comp (ComputableInPolyTime.fst encIS encUnary)))
        ((hk'B.comp hp1).comp (ComputableInPolyTime.fst encIS encUnary))
    exact hfilt.of_enc_eq fun q => congrArg (encList encUnary) (range_sub_eq_filter _ _)
  -- 1. Universe components
  have htreeNodes : ComputableInPolyTime
      (fun p : BinCSPInstance × (ℕ × FatElimData) =>
        let T₀ : FatElimData := if p.2.2.isEmpty then [(0, [])] else p.2.2
        (List.range T₀.length).flatMap fun i => (List.range d).map fun s => codeTree d i s)
      encMid (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput hrT₀ ?_
    refine ComputableInPolyTime.mapWithInput (hrD.comp (ComputableInPolyTime.fst _ _)) ?_
    exact hcodeTree
      (hb.comp ((ComputableInPolyTime.snd encMid encUnary).comp (ComputableInPolyTime.fst _ _)))
      (ComputableInPolyTime.snd _ _)
  have horigVerts : ComputableInPolyTime
      (fun p : BinCSPInstance × (ℕ × FatElimData) => p.1.graph.vertices.map codeOrigVert)
      encMid (encList encNat) :=
    ComputableInPolyTime.mapWithInput hV (hcodeOV (ComputableInPolyTime.snd _ _))
  have hdummyVerts : ComputableInPolyTime
      (fun p : BinCSPInstance × (ℕ × FatElimData) =>
        let T₀ : FatElimData := if p.2.2.isEmpty then [(0, [])] else p.2.2
        let k' := max (min p.2.1 p.1.graph.vertices.length) 1
        (List.range T₀.length).flatMap fun i =>
          (List.range d).flatMap fun s =>
            let origBag := if s == 0 then (T₀.getD i (0, [])).2 else []
            (List.range (k' - origBag.length)).map fun r => codeDummyVert d k' i s r)
      encMid (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput hrT₀ ?_
    refine ComputableInPolyTime.flatMapWithInput (hrD.comp (ComputableInPolyTime.fst _ _)) ?_
    refine ComputableInPolyTime.mapWithInput hrDummy ?_
    have hq := ComputableInPolyTime.fst encIS encUnary
    have hp := (ComputableInPolyTime.fst encMid encUnary).comp
      ((ComputableInPolyTime.fst (encPair encMid encUnary) encNat).comp hq)
    have hi := hb.comp ((ComputableInPolyTime.snd encMid encUnary).comp
      ((ComputableInPolyTime.fst (encPair encMid encUnary) encNat).comp hq))
    have hs := (ComputableInPolyTime.snd (encPair encMid encUnary) encNat).comp hq
    have hr := hb.comp (ComputableInPolyTime.snd encIS encUnary)
    exact hcodeDV (hk'B.comp hp) hi hs hr
  have horigVals : ComputableInPolyTime
      (fun p : BinCSPInstance × (ℕ × FatElimData) =>
        let doms := p.1.domains.filter fun q => p.1.graph.vertices.any (· == q.1)
        doms.map fun q => codeOrigVal (domValBound p.1) q.1 q.2)
      encMid (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput hDoms ?_
    exact hcodeOVal (hM.comp (ComputableInPolyTime.fst _ _))
      ((ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd _ _))
      ((ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd _ _))
  have hdummyVals : ComputableInPolyTime
      (fun p : BinCSPInstance × (ℕ × FatElimData) =>
        let T₀ : FatElimData := if p.2.2.isEmpty then [(0, [])] else p.2.2
        let k' := max (min p.2.1 p.1.graph.vertices.length) 1
        (List.range T₀.length).flatMap fun i =>
          (List.range d).flatMap fun s =>
            let origBag := if s == 0 then (T₀.getD i (0, [])).2 else []
            (List.range (k' - origBag.length)).map fun r => codeDummyVal d k' i s r)
      encMid (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput hrT₀ ?_
    refine ComputableInPolyTime.flatMapWithInput (hrD.comp (ComputableInPolyTime.fst _ _)) ?_
    refine ComputableInPolyTime.mapWithInput hrDummy ?_
    have hq := ComputableInPolyTime.fst encIS encUnary
    have hp := (ComputableInPolyTime.fst encMid encUnary).comp
      ((ComputableInPolyTime.fst (encPair encMid encUnary) encNat).comp hq)
    have hi := hb.comp ((ComputableInPolyTime.snd encMid encUnary).comp
      ((ComputableInPolyTime.fst (encPair encMid encUnary) encNat).comp hq))
    have hs := (ComputableInPolyTime.snd (encPair encMid encUnary) encNat).comp hq
    have hr := hb.comp (ComputableInPolyTime.snd encIS encUnary)
    exact hcodeDVal (hk'B.comp hp) hi hs hr
  have huniv := poly_listAppend (poly_listAppend (poly_listAppend
    (poly_listAppend htreeNodes horigVerts) hdummyVerts) horigVals) hdummyVals
  -- 2. Relations `rt, pr, bag, dm, forb`
  have hrt : ComputableInPolyTime
      (fun _ : BinCSPInstance × (ℕ × FatElimData) => [[codeTree d 0 0]])
      encMid (encList (encList encNat)) := ComputableInPolyTime.const _
  have hprOrig : ComputableInPolyTime
      (fun p : BinCSPInstance × (ℕ × FatElimData) =>
        let T₀ : FatElimData := if p.2.2.isEmpty then [(0, [])] else p.2.2
        ((List.range T₀.length).filter fun j => decide (0 < j)).map fun j =>
          [codeTree d (T₀.parentOf j) 0, codeTree d j 0])
      encMid (encList (encList encNat)) := by
    have hfilt : ComputableInPolyTime
        (fun p : BinCSPInstance × (ℕ × FatElimData) =>
          let T₀ : FatElimData := if p.2.2.isEmpty then [(0, [])] else p.2.2
          (List.range T₀.length).filter fun j => decide (0 < j))
        encMid (encList encUnary) :=
      ComputableInPolyTime.filterWithInput hrT₀
        (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const (encOut := encNat) 0)
          (hb.comp (ComputableInPolyTime.snd _ _)))
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have hpar : ComputableInPolyTime
        (fun q : (BinCSPInstance × (ℕ × FatElimData)) × ℕ =>
          (if q.1.2.2.isEmpty then [(0, [])] else q.1.2.2 : FatElimData).parentOf q.2)
        (encPair encMid encUnary) encNat :=
      (ComputableInPolyTime.fst encNat (encList encNat)).comp
        (poly_fatGetD (hT₀.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _))
    exact poly_pairList
      (hcodeTree hpar (ComputableInPolyTime.const (encOut := encNat) 0))
      (hcodeTree (hb.comp (ComputableInPolyTime.snd _ _))
        (ComputableInPolyTime.const (encOut := encNat) 0))
  have hprTail : ComputableInPolyTime
      (fun p : BinCSPInstance × (ℕ × FatElimData) =>
        let T₀ : FatElimData := if p.2.2.isEmpty then [(0, [])] else p.2.2
        (List.range T₀.length).flatMap fun i =>
          (List.range (d - 1)).map fun s => [codeTree d i s, codeTree d i (s + 1)])
      encMid (encList (encList encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrT₀ ?_
    refine ComputableInPolyTime.mapWithInput
      (hrD1.comp (ComputableInPolyTime.fst encMid encUnary)) ?_
    have hi := hb.comp ((ComputableInPolyTime.snd encMid encUnary).comp
      (ComputableInPolyTime.fst (encPair encMid encUnary) encNat))
    have hs := ComputableInPolyTime.snd (encPair encMid encUnary) encNat
    exact poly_pairList (hcodeTree hi hs)
      (hcodeTree hi (ComputableInPolyTime.binary_add' hs
        (ComputableInPolyTime.const (encOut := encNat) 1)))
  have hpr := poly_listAppend hprOrig hprTail
  have hbagOrig : ComputableInPolyTime
      (fun p : BinCSPInstance × (ℕ × FatElimData) =>
        let T₀ : FatElimData := if p.2.2.isEmpty then [(0, [])] else p.2.2
        (List.range T₀.length).flatMap fun i =>
          (T₀.getD i (0, [])).2.map fun u => [codeTree d i 0, codeOrigVert u])
      encMid (encList (encList encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrT₀ ?_
    have hbag := (ComputableInPolyTime.snd encNat (encList encNat)).comp
      (poly_fatGetD (hT₀.comp (ComputableInPolyTime.fst encMid encUnary))
        (ComputableInPolyTime.snd encMid encUnary))
    refine ComputableInPolyTime.mapWithInput hbag ?_
    have hi := hb.comp ((ComputableInPolyTime.snd encMid encUnary).comp
      (ComputableInPolyTime.fst (encPair encMid encUnary) encNat))
    exact poly_pairList (hcodeTree hi (ComputableInPolyTime.const (encOut := encNat) 0))
      (hcodeOV (ComputableInPolyTime.snd (encPair encMid encUnary) encNat))
  have hbagDummy : ComputableInPolyTime
      (fun p : BinCSPInstance × (ℕ × FatElimData) =>
        let T₀ : FatElimData := if p.2.2.isEmpty then [(0, [])] else p.2.2
        let k' := max (min p.2.1 p.1.graph.vertices.length) 1
        (List.range T₀.length).flatMap fun i =>
          (List.range d).flatMap fun s =>
            let origBag := if s == 0 then (T₀.getD i (0, [])).2 else []
            (List.range (k' - origBag.length)).map fun r =>
              [codeTree d i s, codeDummyVert d k' i s r])
      encMid (encList (encList encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrT₀ ?_
    refine ComputableInPolyTime.flatMapWithInput
      (hrD.comp (ComputableInPolyTime.fst encMid encUnary)) ?_
    refine ComputableInPolyTime.mapWithInput hrDummy ?_
    have hq := ComputableInPolyTime.fst encIS encUnary
    have hp := (ComputableInPolyTime.fst encMid encUnary).comp
      ((ComputableInPolyTime.fst (encPair encMid encUnary) encNat).comp hq)
    have hi := hb.comp ((ComputableInPolyTime.snd encMid encUnary).comp
      ((ComputableInPolyTime.fst (encPair encMid encUnary) encNat).comp hq))
    have hs := (ComputableInPolyTime.snd (encPair encMid encUnary) encNat).comp hq
    have hr := hb.comp (ComputableInPolyTime.snd encIS encUnary)
    exact poly_pairList (hcodeTree hi hs) (hcodeDV (hk'B.comp hp) hi hs hr)
  have hbag := poly_listAppend hbagOrig hbagDummy
  have hdmOrig : ComputableInPolyTime
      (fun p : BinCSPInstance × (ℕ × FatElimData) =>
        let doms := p.1.domains.filter fun q => p.1.graph.vertices.any (· == q.1)
        doms.map fun q => [codeOrigVert q.1, codeOrigVal (domValBound p.1) q.1 q.2])
      encMid (encList (encList encNat)) := by
    refine ComputableInPolyTime.mapWithInput hDoms ?_
    have hq1 := (ComputableInPolyTime.fst encNat encNat).comp
      (ComputableInPolyTime.snd encMid (encPair encNat encNat))
    have hq2 := (ComputableInPolyTime.snd encNat encNat).comp
      (ComputableInPolyTime.snd encMid (encPair encNat encNat))
    exact poly_pairList (hcodeOV hq1)
      (hcodeOVal (hM.comp (ComputableInPolyTime.fst encMid (encPair encNat encNat))) hq1 hq2)
  have hdmDummy : ComputableInPolyTime
      (fun p : BinCSPInstance × (ℕ × FatElimData) =>
        let T₀ : FatElimData := if p.2.2.isEmpty then [(0, [])] else p.2.2
        let k' := max (min p.2.1 p.1.graph.vertices.length) 1
        (List.range T₀.length).flatMap fun i =>
          (List.range d).flatMap fun s =>
            let origBag := if s == 0 then (T₀.getD i (0, [])).2 else []
            (List.range (k' - origBag.length)).map fun r =>
              [codeDummyVert d k' i s r, codeDummyVal d k' i s r])
      encMid (encList (encList encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrT₀ ?_
    refine ComputableInPolyTime.flatMapWithInput (hrD.comp (ComputableInPolyTime.fst _ _)) ?_
    refine ComputableInPolyTime.mapWithInput hrDummy ?_
    have hq := ComputableInPolyTime.fst encIS encUnary
    have hp := (ComputableInPolyTime.fst encMid encUnary).comp
      ((ComputableInPolyTime.fst (encPair encMid encUnary) encNat).comp hq)
    have hi := hb.comp ((ComputableInPolyTime.snd encMid encUnary).comp
      ((ComputableInPolyTime.fst (encPair encMid encUnary) encNat).comp hq))
    have hs := (ComputableInPolyTime.snd (encPair encMid encUnary) encNat).comp hq
    have hr := hb.comp (ComputableInPolyTime.snd encIS encUnary)
    exact poly_pairList (hcodeDV (hk'B.comp hp) hi hs hr) (hcodeDVal (hk'B.comp hp) hi hs hr)
  have hdm := poly_listAppend hdmOrig hdmDummy
  have hforb : ComputableInPolyTime
      (fun p : BinCSPInstance × (ℕ × FatElimData) =>
        let doms := p.1.domains.filter fun q => p.1.graph.vertices.any (· == q.1)
        doms.flatMap fun a =>
          (doms.filter fun b =>
            isAdjB p.1.graph a.1 b.1 && !(allowsB p.1 a.1 b.1 a.2 b.2)).map fun b =>
              [codeOrigVal (domValBound p.1) a.1 a.2, codeOrigVal (domValBound p.1) b.1 b.2])
      encMid (encList (encList encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hDoms ?_
    let encA := encPair encMid (encPair encNat encNat)
    have hfilt : ComputableInPolyTime
        (fun q : (BinCSPInstance × (ℕ × FatElimData)) × (ℕ × ℕ) =>
          let doms := q.1.1.domains.filter fun z => q.1.1.graph.vertices.any (· == z.1)
          doms.filter fun b =>
            isAdjB q.1.1.graph q.2.1 b.1 && !(allowsB q.1.1 q.2.1 b.1 q.2.2 b.2))
        encA (encList (encPair encNat encNat)) := by
      refine ComputableInPolyTime.filterWithInput (hDoms.comp (ComputableInPolyTime.fst _ _)) ?_
      let encAB := encPair encA (encPair encNat encNat)
      have hmid := (ComputableInPolyTime.fst encMid (encPair encNat encNat)).comp
        (ComputableInPolyTime.fst encA (encPair encNat encNat))
      have ha := (ComputableInPolyTime.snd encMid (encPair encNat encNat)).comp
        (ComputableInPolyTime.fst encA (encPair encNat encNat))
      have hb' := ComputableInPolyTime.snd encA (encPair encNat encNat)
      have ha1 := (ComputableInPolyTime.fst encNat encNat).comp ha
      have ha2 := (ComputableInPolyTime.snd encNat encNat).comp ha
      have hb1 := (ComputableInPolyTime.fst encNat encNat).comp hb'
      have hb2 := (ComputableInPolyTime.snd encNat encNat).comp hb'
      have hadj := computableInPolyTime_isAdjB.comp (((hG.comp hmid).prod ha1).prod hb1)
      have hall := computableInPolyTime_allowsB.comp
        ((hI.comp hmid).prod ((ha1.prod hb1).prod (ha2.prod hb2)))
      exact poly_bool_and hadj (poly_bool_not hall)
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have hmid := (ComputableInPolyTime.fst encMid (encPair encNat encNat)).comp
      (ComputableInPolyTime.fst encA (encPair encNat encNat))
    have ha := (ComputableInPolyTime.snd encMid (encPair encNat encNat)).comp
      (ComputableInPolyTime.fst encA (encPair encNat encNat))
    have hb' := ComputableInPolyTime.snd encA (encPair encNat encNat)
    exact poly_pairList
      (hcodeOVal (hM.comp hmid) ((ComputableInPolyTime.fst encNat encNat).comp ha)
        ((ComputableInPolyTime.snd encNat encNat).comp ha))
      (hcodeOVal (hM.comp hmid) ((ComputableInPolyTime.fst encNat encNat).comp hb')
        ((ComputableInPolyTime.snd encNat encNat).comp hb'))
  let encR := encList (encList encNat)
  have hrels : ComputableInPolyTime
      (fun p : BinCSPInstance × (ℕ × FatElimData) => (buildSigmaStruct d p.1 p.2.1 p.2.2).rels)
      encMid (encList encR) :=
    ((ComputableInPolyTime.cons encR).comp (hrt.prod
      ((ComputableInPolyTime.cons encR).comp (hpr.prod
        ((ComputableInPolyTime.cons encR).comp (hbag.prod
          ((ComputableInPolyTime.cons encR).comp (hdm.prod
            (poly_singletonList hforb))))))))).of_enc_eq fun _ => rfl
  exact (huniv.prod hrels).of_enc_eq fun _ => rfl

/-- Polynomial-time computability of `mkSigmaFormula d` when `k'` is given in unary! -/
private theorem computableInPolyTime_mkSigmaFormula (d : ℕ) :
    ComputableInPolyTime (fun k' : ℕ => mkSigmaFormula d k') encUnary encSigmaFormula := by
  have hb := ComputableInPolyTime.unary_to_binary
  have hrk' : ComputableInPolyTime (fun k' : ℕ => List.range k') encUnary (encList encUnary) :=
    ComputableInPolyTime.range
  have hrD : ComputableInPolyTime (fun _ : ℕ => List.range d) encUnary (encList encNat) :=
    ComputableInPolyTime.const _
  have hrD1 : ComputableInPolyTime (fun _ : ℕ => List.range (d - 1)) encUnary (encList encNat) :=
    ComputableInPolyTime.const _
  have hsVarY {γ : Type} {enc : γ ↪ List Bool} {fk fj fi : γ → ℕ}
      (hk : ComputableInPolyTime fk enc encNat) (hj : ComputableInPolyTime fj enc encNat)
      (hi : ComputableInPolyTime fi enc encNat) :
      ComputableInPolyTime (fun x => sVarY d (fk x) (fj x) (fi x)) enc encNat :=
    ComputableInPolyTime.binary_add' (ComputableInPolyTime.const (encOut := encNat) d)
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const (encOut := encNat) 2)
        (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' hj hk) hi))
  have hsVarZ {γ : Type} {enc : γ ↪ List Bool} {fk fj fi : γ → ℕ}
      (hk : ComputableInPolyTime fk enc encNat) (hj : ComputableInPolyTime fj enc encNat)
      (hi : ComputableInPolyTime fi enc encNat) :
      ComputableInPolyTime (fun x => sVarZ d (fk x) (fj x) (fi x)) enc encNat :=
    ComputableInPolyTime.binary_add' (hsVarY hk hj hi)
      (ComputableInPolyTime.const (encOut := encNat) 1)
  -- Helper: `[sVarY d k' j i, sVarZ d k' j i]` flatMapped over `i ∈ List.range k'`
  have hblkJ : ComputableInPolyTime
      (fun q : ℕ × ℕ => (List.range q.1).flatMap fun i => [sVarY d q.1 q.2 i, sVarZ d q.1 q.2 i])
      (encPair encUnary encNat) (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput
      (hrk'.comp (ComputableInPolyTime.fst encUnary encNat)) ?_
    let encQ := encPair encUnary encNat
    have hk := hb.comp ((ComputableInPolyTime.fst encUnary encNat).comp
      (ComputableInPolyTime.fst encQ encUnary))
    have hj := (ComputableInPolyTime.snd encUnary encNat).comp
      (ComputableInPolyTime.fst encQ encUnary)
    have hi := hb.comp (ComputableInPolyTime.snd encQ encUnary)
    exact poly_pairList (hsVarY hk hj hi) (hsVarZ hk hj hi)
  -- 1. `mkSigmaBlocks d k'`
  have hblocks : ComputableInPolyTime (fun k' : ℕ => mkSigmaBlocks d k')
      encUnary (encList (encList encNat)) := by
    have hblk0 : ComputableInPolyTime
        (fun k' : ℕ =>
          sVarX 0 :: ((List.range k').flatMap fun i => [sVarY d k' 0 i, sVarZ d k' 0 i]))
        encUnary (encList encNat) :=
      (ComputableInPolyTime.cons encNat).comp
        ((ComputableInPolyTime.const (encOut := encNat) 0).prod
          (hblkJ.comp (ComputableInPolyTime.id'.prod
            (ComputableInPolyTime.const (encOut := encNat) 0))))
    have hrest : ComputableInPolyTime
        (fun k' : ℕ =>
          (List.range (d - 1)).flatMap fun r =>
            [[sVarX (r + 1)],
             (List.range k').flatMap fun i => [sVarY d k' (r + 1) i, sVarZ d k' (r + 1) i]])
        encUnary (encList (encList encNat)) := by
      refine ComputableInPolyTime.flatMapWithInput hrD1 ?_
      have hr1 := ComputableInPolyTime.binary_add' (ComputableInPolyTime.snd encUnary encNat)
        (ComputableInPolyTime.const (encOut := encNat) 1)
      exact poly_pairList (poly_singletonList hr1)
        (hblkJ.comp ((ComputableInPolyTime.fst encUnary encNat).prod hr1))
    exact (ComputableInPolyTime.cons (encList encNat)).comp (hblk0.prod hrest)
  -- 2. `(mkSigmaFormula d k').matrix.toTokens`
  have htokRel {γ : Type} {enc : γ ↪ List Bool} {fr : γ → ℕ} {fxs : γ → List ℕ}
      (hr : ComputableInPolyTime fr enc encNat)
      (hxs : ComputableInPolyTime fxs enc (encList encNat)) :
      ComputableInPolyTime (fun x => (Sum.inr (Sum.inr (fr x, fxs x)) : QFToken))
        enc encQFToken :=
    (ComputableInPolyTime.sumInr encNat _).comp
      ((ComputableInPolyTime.sumInr (encPair encNat encNat) _).comp (hr.prod hxs))
  have htokEq {γ : Type} {enc : γ ↪ List Bool} {fx fy : γ → ℕ}
      (hx : ComputableInPolyTime fx enc encNat) (hy : ComputableInPolyTime fy enc encNat) :
      ComputableInPolyTime (fun x => (Sum.inr (Sum.inl (fx x, fy x)) : QFToken))
        enc encQFToken :=
    (ComputableInPolyTime.sumInr encNat _).comp
      ((ComputableInPolyTime.sumInl (encPair encNat encNat) _).comp (hx.prod hy))
  -- Token lists for the four atom families of `mkSigmaPsi d k'`
  have hbagTok : ComputableInPolyTime
      (fun k' : ℕ =>
        ((List.range d).flatMap fun j =>
          (List.range k').map fun i => QFFormula.rel 2 [sVarX j, sVarY d k' j i]).flatMap
            fun φ => Sum.inl 3 :: φ.toTokens)
      encUnary (encList encQFToken) := by
    have heq : ∀ k', ((List.range d).flatMap fun j =>
          (List.range k').map fun i => QFFormula.rel 2 [sVarX j, sVarY d k' j i]).flatMap
            (fun φ => Sum.inl 3 :: φ.toTokens) =
        (List.range d).flatMap fun j =>
          (List.range k').flatMap fun i =>
            [Sum.inl 3, Sum.inr (Sum.inr (2, [sVarX j, sVarY d k' j i]))] := fun k' => by
      simp [List.flatMap_assoc, List.flatMap_map, QFFormula.toTokens_rel]
    refine (?_ : ComputableInPolyTime
      (fun k' : ℕ => (List.range d).flatMap fun j =>
        (List.range k').flatMap fun i =>
          [Sum.inl 3, Sum.inr (Sum.inr (2, [sVarX j, sVarY d k' j i]))])
      encUnary (encList encQFToken)).of_enc_eq fun k' => congrArg (encList encQFToken) (heq k')
    refine ComputableInPolyTime.flatMapWithInput hrD ?_
    refine ComputableInPolyTime.flatMapWithInput
      (hrk'.comp (ComputableInPolyTime.fst encUnary encNat)) ?_
    let encKJ := encPair encUnary encNat
    have hk := hb.comp ((ComputableInPolyTime.fst encUnary encNat).comp
      (ComputableInPolyTime.fst encKJ encUnary))
    have hj := (ComputableInPolyTime.snd encUnary encNat).comp
      (ComputableInPolyTime.fst encKJ encUnary)
    have hi := hb.comp (ComputableInPolyTime.snd encKJ encUnary)
    exact poly_pairList (ComputableInPolyTime.const (encOut := encQFToken) (Sum.inl 3))
      (htokRel (ComputableInPolyTime.const (encOut := encNat) 2)
        (poly_pairList hj (hsVarY hk hj hi)))
  have hneqTok : ComputableInPolyTime
      (fun k' : ℕ =>
        ((List.range d).flatMap fun j =>
          (List.range k').flatMap fun i =>
            ((List.range k').filter fun i' => decide (i < i')).map fun i' =>
              QFFormula.neg (.eq (sVarY d k' j i) (sVarY d k' j i'))).flatMap
            fun φ => Sum.inl 3 :: φ.toTokens)
      encUnary (encList encQFToken) := by
    have heq : ∀ k', ((List.range d).flatMap fun j =>
          (List.range k').flatMap fun i =>
            ((List.range k').filter fun i' => decide (i < i')).map fun i' =>
              QFFormula.neg (.eq (sVarY d k' j i) (sVarY d k' j i'))).flatMap
            (fun φ => Sum.inl 3 :: φ.toTokens) =
        (List.range d).flatMap fun j =>
          (List.range k').flatMap fun i =>
            ((List.range k').filter fun i' => decide (i < i')).flatMap fun i' =>
              [Sum.inl 3, Sum.inl 2, Sum.inr (Sum.inl (sVarY d k' j i, sVarY d k' j i'))] :=
      fun k' => by simp [List.flatMap_assoc, List.flatMap_map, QFFormula.toTokens_eq,
        QFFormula.toTokens_neg]
    refine (?_ : ComputableInPolyTime
      (fun k' : ℕ => (List.range d).flatMap fun j =>
        (List.range k').flatMap fun i =>
          ((List.range k').filter fun i' => decide (i < i')).flatMap fun i' =>
            [Sum.inl 3, Sum.inl 2, Sum.inr (Sum.inl (sVarY d k' j i, sVarY d k' j i'))])
      encUnary (encList encQFToken)).of_enc_eq fun k' => congrArg (encList encQFToken) (heq k')
    refine ComputableInPolyTime.flatMapWithInput hrD ?_
    refine ComputableInPolyTime.flatMapWithInput
      (hrk'.comp (ComputableInPolyTime.fst encUnary encNat)) ?_
    let encKJ := encPair encUnary encNat
    let encKJI := encPair encKJ encUnary
    have hfilt : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ => (List.range q.1.1).filter fun i' => decide (q.2 < i'))
        encKJI (encList encUnary) :=
      ComputableInPolyTime.filterWithInput
        (hrk'.comp ((ComputableInPolyTime.fst encUnary encNat).comp
          (ComputableInPolyTime.fst encKJ encUnary)))
        (ComputableInPolyTime.binary_lt'
          (hb.comp ((ComputableInPolyTime.snd encKJ encUnary).comp
            (ComputableInPolyTime.fst encKJI encUnary)))
          (hb.comp (ComputableInPolyTime.snd encKJI encUnary)))
    refine ComputableInPolyTime.flatMapWithInput hfilt ?_
    have hkji := ComputableInPolyTime.fst encKJI encUnary
    have hk := hb.comp ((ComputableInPolyTime.fst encUnary encNat).comp
      ((ComputableInPolyTime.fst encKJ encUnary).comp hkji))
    have hj := (ComputableInPolyTime.snd encUnary encNat).comp
      ((ComputableInPolyTime.fst encKJ encUnary).comp hkji)
    have hi := hb.comp ((ComputableInPolyTime.snd encKJ encUnary).comp hkji)
    have hi' := hb.comp (ComputableInPolyTime.snd encKJI encUnary)
    exact (ComputableInPolyTime.cons encQFToken).comp
      ((ComputableInPolyTime.const (encOut := encQFToken) (Sum.inl 3)).prod
        (poly_pairList (ComputableInPolyTime.const (encOut := encQFToken) (Sum.inl 2))
          (htokEq (hsVarY hk hj hi) (hsVarY hk hj hi'))))
  have hdmTok : ComputableInPolyTime
      (fun k' : ℕ =>
        ((List.range d).flatMap fun j =>
          (List.range k').map fun i => QFFormula.rel 3 [sVarY d k' j i, sVarZ d k' j i]).flatMap
            fun φ => Sum.inl 3 :: φ.toTokens)
      encUnary (encList encQFToken) := by
    have heq : ∀ k', ((List.range d).flatMap fun j =>
          (List.range k').map fun i => QFFormula.rel 3 [sVarY d k' j i, sVarZ d k' j i]).flatMap
            (fun φ => Sum.inl 3 :: φ.toTokens) =
        (List.range d).flatMap fun j =>
          (List.range k').flatMap fun i =>
            [Sum.inl 3, Sum.inr (Sum.inr (3, [sVarY d k' j i, sVarZ d k' j i]))] := fun k' => by
      simp [List.flatMap_assoc, List.flatMap_map, QFFormula.toTokens_rel]
    refine (?_ : ComputableInPolyTime
      (fun k' : ℕ => (List.range d).flatMap fun j =>
        (List.range k').flatMap fun i =>
          [Sum.inl 3, Sum.inr (Sum.inr (3, [sVarY d k' j i, sVarZ d k' j i]))])
      encUnary (encList encQFToken)).of_enc_eq fun k' => congrArg (encList encQFToken) (heq k')
    refine ComputableInPolyTime.flatMapWithInput hrD ?_
    refine ComputableInPolyTime.flatMapWithInput
      (hrk'.comp (ComputableInPolyTime.fst encUnary encNat)) ?_
    let encKJ := encPair encUnary encNat
    have hk := hb.comp ((ComputableInPolyTime.fst encUnary encNat).comp
      (ComputableInPolyTime.fst encKJ encUnary))
    have hj := (ComputableInPolyTime.snd encUnary encNat).comp
      (ComputableInPolyTime.fst encKJ encUnary)
    have hi := hb.comp (ComputableInPolyTime.snd encKJ encUnary)
    exact poly_pairList (ComputableInPolyTime.const (encOut := encQFToken) (Sum.inl 3))
      (htokRel (ComputableInPolyTime.const (encOut := encNat) 3)
        (poly_pairList (hsVarY hk hj hi) (hsVarZ hk hj hi)))
  have hforbTok : ComputableInPolyTime
      (fun k' : ℕ =>
        ((List.range d).flatMap fun j =>
          (List.range k').flatMap fun i =>
            (List.range d).flatMap fun j' =>
              (List.range k').map fun i' =>
                QFFormula.neg (.rel 4 [sVarZ d k' j i, sVarZ d k' j' i'])).flatMap
            fun φ => Sum.inl 3 :: φ.toTokens)
      encUnary (encList encQFToken) := by
    have heq : ∀ k', ((List.range d).flatMap fun j =>
          (List.range k').flatMap fun i =>
            (List.range d).flatMap fun j' =>
              (List.range k').map fun i' =>
                QFFormula.neg (.rel 4 [sVarZ d k' j i, sVarZ d k' j' i'])).flatMap
            (fun φ => Sum.inl 3 :: φ.toTokens) =
        (List.range d).flatMap fun j =>
          (List.range k').flatMap fun i =>
            (List.range d).flatMap fun j' =>
              (List.range k').flatMap fun i' =>
                [Sum.inl 3, Sum.inl 2, Sum.inr (Sum.inr (4, [sVarZ d k' j i, sVarZ d k' j' i']))] :=
      fun k' => by simp [List.flatMap_assoc, List.flatMap_map, QFFormula.toTokens_rel,
        QFFormula.toTokens_neg]
    refine (?_ : ComputableInPolyTime
      (fun k' : ℕ => (List.range d).flatMap fun j =>
        (List.range k').flatMap fun i =>
          (List.range d).flatMap fun j' =>
            (List.range k').flatMap fun i' =>
              [Sum.inl 3, Sum.inl 2, Sum.inr (Sum.inr (4, [sVarZ d k' j i, sVarZ d k' j' i']))])
      encUnary (encList encQFToken)).of_enc_eq fun k' => congrArg (encList encQFToken) (heq k')
    let encKJ := encPair encUnary encNat
    let encKJI := encPair encKJ encUnary
    let encKJIJ := encPair encKJI encNat
    refine ComputableInPolyTime.flatMapWithInput hrD ?_
    refine ComputableInPolyTime.flatMapWithInput
      (hrk'.comp (ComputableInPolyTime.fst encUnary encNat)) ?_
    refine ComputableInPolyTime.flatMapWithInput
      (hrD.comp ((ComputableInPolyTime.fst encUnary encNat).comp
        (ComputableInPolyTime.fst encKJ encUnary))) ?_
    refine ComputableInPolyTime.flatMapWithInput
      (hrk'.comp ((ComputableInPolyTime.fst encUnary encNat).comp
        ((ComputableInPolyTime.fst encKJ encUnary).comp
          (ComputableInPolyTime.fst encKJI encNat)))) ?_
    have h4 := ComputableInPolyTime.fst encKJIJ encUnary
    have h3 := (ComputableInPolyTime.fst encKJI encNat).comp h4
    have h2 := (ComputableInPolyTime.fst encKJ encUnary).comp h3
    have hk := hb.comp ((ComputableInPolyTime.fst encUnary encNat).comp h2)
    have hj := (ComputableInPolyTime.snd encUnary encNat).comp h2
    have hi := hb.comp ((ComputableInPolyTime.snd encKJ encUnary).comp h3)
    have hj' := (ComputableInPolyTime.snd encKJI encNat).comp h4
    have hi' := hb.comp (ComputableInPolyTime.snd encKJIJ encUnary)
    exact (ComputableInPolyTime.cons encQFToken).comp
      ((ComputableInPolyTime.const (encOut := encQFToken) (Sum.inl 3)).prod
        (poly_pairList (ComputableInPolyTime.const (encOut := encQFToken) (Sum.inl 2))
          (htokRel (ComputableInPolyTime.const (encOut := encNat) 4)
            (poly_pairList (hsVarZ hk hj hi) (hsVarZ hk hj' hi')))))
  have hpsiTok : ComputableInPolyTime (fun k' : ℕ => (mkSigmaPsi d k').toTokens)
      encUnary (encList encQFToken) := by
    have hcomb := poly_listAppend
      (poly_listAppend (poly_listAppend (poly_listAppend hbagTok hneqTok) hdmTok) hforbTok)
      (ComputableInPolyTime.const (encOut := encList encQFToken) [Sum.inl 0])
    refine hcomb.of_enc_eq fun k' => congrArg (encList encQFToken) ?_
    rw [mkSigmaPsi_eq, QFFormula.toTokens_bigAnd]
    simp [List.flatMap_append]
  have hmatTok : ComputableInPolyTime (fun k' : ℕ => (mkSigmaFormula d k').matrix.toTokens)
      encUnary (encList encQFToken) := by
    let prToks : List QFToken :=
      ((List.range (d - 1)).map fun r => QFFormula.neg (.rel 1 [sVarX r, sVarX (r + 1)])).flatMap
        fun φ => Sum.inl 4 :: φ.toTokens
    have hcomb : ComputableInPolyTime
        (fun k' : ℕ =>
          [Sum.inl 3, Sum.inr (Sum.inr (0, [sVarX 0]))] ++
            prToks ++ (Sum.inl 4 :: (mkSigmaPsi d k').toTokens) ++ [Sum.inl 1])
        encUnary (encList encQFToken) :=
      poly_listAppend
        (poly_listAppend
          (ComputableInPolyTime.const (encOut := encList encQFToken)
            ([Sum.inl 3, Sum.inr (Sum.inr (0, [sVarX 0]))] ++ prToks))
          ((ComputableInPolyTime.cons encQFToken).comp
            ((ComputableInPolyTime.const (encOut := encQFToken) (Sum.inl 4)).prod hpsiTok)))
        (ComputableInPolyTime.const (encOut := encList encQFToken) [Sum.inl 1])
    refine hcomb.of_enc_eq fun k' => congrArg (encList encQFToken) ?_
    dsimp only [mkSigmaFormula_blocks, mkSigmaFormula_matrix, QFFormula.toTokens_top,
      QFFormula.toTokens_bot, QFFormula.toTokens_eq, QFFormula.toTokens_rel,
      QFFormula.toTokens_neg, QFFormula.toTokens_and, QFFormula.toTokens_or, prToks]
    rw [QFFormula.toTokens_bigOr]
    simp [List.flatMap_append, List.append_assoc]
  have hmat : ComputableInPolyTime (fun k' : ℕ => (mkSigmaFormula d k').matrix)
      encUnary encQFFormula := hmatTok.of_enc_eq fun _ => rfl
  exact (hblocks.prod hmat).of_enc_eq fun _ => rfl

/-- Polynomial-time computability of `buildSigmaFO d`. -/
private theorem computableInPolyTime_buildSigmaFO (d : ℕ) :
    ComputableInPolyTime
      (fun p : BinCSPInstance × (ℕ × FatElimData) => buildSigmaFO d p.1 p.2.1 p.2.2)
      (encPair encBinCSP (encPair encNat encFatElimData)) encSigmaFOMC := by
  let encMid := encPair encBinCSP (encPair encNat encFatElimData)
  have hI := ComputableInPolyTime.fst encBinCSP (encPair encNat encFatElimData)
  have hG := computableInPolyTime_binCSPGraph hI
  have hV := (ComputableInPolyTime.fst (encList encNat) (encList (encPair encNat encNat))).comp
    (hG.of_enc_eq fun _ => rfl)
  have hVlenU := (ComputableInPolyTime.length_list encNat).comp hV
  have hk_in := (ComputableInPolyTime.fst encNat encFatElimData).comp
    (ComputableInPolyTime.snd encBinCSP (encPair encNat encFatElimData))
  have hminU : ComputableInPolyTime
      (fun p : BinCSPInstance × (ℕ × FatElimData) => min p.2.1 p.1.graph.vertices.length)
      encMid encUnary :=
    (ComputableInPolyTime.binary_min_unary' hVlenU hk_in).of_enc_eq fun p =>
      congrArg encUnary (Nat.min_comm _ _)
  have hk'U : ComputableInPolyTime
      (fun p : BinCSPInstance × (ℕ × FatElimData) => max (min p.2.1 p.1.graph.vertices.length) 1)
      encMid encUnary := by
    have hlt1 := ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.unary_to_binary.comp hminU)
      (ComputableInPolyTime.const (encOut := encNat) 1)
    exact (ComputableInPolyTime.ite' hlt1
      (ComputableInPolyTime.const (encOut := encUnary) 1) hminU).of_enc_eq fun p =>
      congrArg encUnary (by
        by_cases h : min p.2.1 p.1.graph.vertices.length < 1
        · simp [h]; omega
        · simp [h]; omega)
  have hstruct := computableInPolyTime_buildSigmaStruct d
  have hform := (computableInPolyTime_mkSigmaFormula d).comp hk'U
  exact (hstruct.prod hform).of_enc_eq fun _ => rfl

/-! ### Part 3: `S[2d - 1] ⊆ A[2d - 1]` and Proposition `prop:S_inclusions` -/

public section

theorem computableInFPTTime_binCSPToSigmaFO {d : ℕ} (hd : 1 ≤ d) :
    ComputableInFPTTime (binCSPToSigmaFO d) encBinCSP encSigmaFOMC
      (fun I => graphDFoldVertexCoverNum d I.graph) := by
  have hf1 : ComputableInFPTTime (fun I : BinCSPInstance => findOptimalFatElim d I.graph)
      encBinCSP (encPair encNat encFatElimData) (fun I => graphDFoldVertexCoverNum d I.graph) :=
    (computableInFPTTime_findOptimalFatElim hd).comp
      ((computableInPolyTime_binCSPGraph ComputableInPolyTime.id').computableInFPTTime _)
      (h := id) (fun _ => le_rfl)
  have hpair := computableInFPTTime_prod (ComputableInPolyTime.id'.computableInFPTTime _) hf1
  have hcomp := ((computableInPolyTime_buildSigmaFO d).computableInFPTTime (fun _ => 0)).comp hpair
    (h := fun _ => 0) (fun _ => le_rfl)
  have heq : (fun p : BinCSPInstance × (ℕ × FatElimData) => buildSigmaFO d p.1 p.2.1 p.2.2) ∘
      (fun I : BinCSPInstance => (I, findOptimalFatElim d I.graph)) = binCSPToSigmaFO d :=
    funext fun _ => rfl
  rwa [heq] at hcomp

theorem binCSP_dFold_mem_AClass {d : ℕ} (hd : 1 ≤ d) :
    BinCSP ∈ AClass (2 * d - 1) encBinCSP (fun I => graphDFoldVertexCoverNum d I.graph) := by
  refine ⟨sig5, binCSPToSigmaFO d, ⟨computableInFPTTime_binCSPToSigmaFO hd,
    ⟨fun k => (encSigmaFormula (mkSigmaFormula d (max k 1))).length, fun I => ?_⟩⟩, fun I => ?_⟩
  · obtain ⟨hk, _⟩ := findOptimalFatElim_spec hd I.graph
    have hvc_le : graphDFoldVertexCoverNum d I.graph ≤ I.graph.vertices.length := by
      have hcard : Nat.card {v : ℕ // v ∈ I.graph.vertices} ≤ I.graph.vertices.length := by
        rw [Nat.card_eq_fintype_card]
        have hfin : Fintype.card {v : ℕ // v ∈ I.graph.vertices} =
            I.graph.vertices.toFinset.card := by
          rw [← Fintype.card_coe]
          exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => List.mem_toFinset.symm)
        rw [hfin]; exact List.toFinset_card_le _
      exact ((graphDFoldVertexCoverNum_le_iff hd).mpr
        (hasDFoldVertexCoverLe_card hd I.graph.induced)).trans hcard
    simp only [binCSPToSigmaFO, buildSigmaFO_eq, SigmaFOMCInstance.param_eq, hk,
      Nat.min_eq_left hvc_le, le_rfl]
  · obtain ⟨hk, hval⟩ := findOptimalFatElim_spec hd I.graph
    have hvc_le : graphDFoldVertexCoverNum d I.graph ≤ I.graph.vertices.length := by
      have hcard : Nat.card {v : ℕ // v ∈ I.graph.vertices} ≤ I.graph.vertices.length := by
        rw [Nat.card_eq_fintype_card]
        have hfin : Fintype.card {v : ℕ // v ∈ I.graph.vertices} =
            I.graph.vertices.toFinset.card := by
          rw [← Fintype.card_coe]
          exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => List.mem_toFinset.symm)
        rw [hfin]; exact List.toFinset_card_le _
      exact ((graphDFoldVertexCoverNum_le_iff hd).mpr
        (hasDFoldVertexCoverLe_card hd I.graph.induced)).trans hcard
    exact buildSigmaFO_mem_iff hd (hk ▸ hvc_le) hval

/-- **Proposition `prop:S_inclusions` (Bodlaender–Groenland–Pilipczuk, `arXiv:2208.12543`)**:
For every integer `d ≥ 1`, `W[2d - 1] ⊆ S[2d - 1] ⊆ A[2d - 1]` and `S[2d - 1] ⊆ XSLP⁺`. -/
theorem prop_S_inclusions {d : ℕ} (hd : 1 ≤ d) {α : Type}
    (enc : α ↪ List Bool) (κ : α → ℕ) :
    W (2 * d - 1) enc κ ⊆ SClass (2 * d - 1) enc κ ∧
    SClass (2 * d - 1) enc κ ⊆ AClass (2 * d - 1) enc κ ∧
    SClass (2 * d - 1) enc κ ⊆ XSLPPlus enc κ := by
  have hdiv : (2 * d - 1 + 1) / 2 = d := by omega
  refine ⟨fun P hP => ?_, fun P hP => ?_, fun P hP => ?_⟩
  · -- `W[2d - 1] ⊆ S[2d - 1]`
    change FPTReducible enc encBinCSP κ
      (fun I => graphDFoldVertexCoverNum ((2 * d - 1 + 1) / 2) I.graph) P BinCSP
    rw [hdiv]
    exact binCSP_dFold_wHard hd enc κ P hP
  · -- `S[2d - 1] ⊆ A[2d - 1]`
    change FPTReducible enc encBinCSP κ
      (fun I => graphDFoldVertexCoverNum ((2 * d - 1 + 1) / 2) I.graph) P BinCSP at hP
    rw [hdiv] at hP
    obtain ⟨sig, hred⟩ := binCSP_dFold_mem_AClass hd
    exact ⟨sig, hP.trans hred⟩
  · -- `S[2d - 1] ⊆ XSLP⁺`
    change FPTReducible enc encBinCSP κ
      (fun I => graphDFoldVertexCoverNum ((2 * d - 1 + 1) / 2) I.graph) P BinCSP at hP
    rw [hdiv] at hP
    exact hP.trans (binCSP_dFold_mem_XSLPPlus hd)

end

end Papers.arxiv_2208_12543
