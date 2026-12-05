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

public import Papers.arxiv_2208_12543.WSATAntiMonoCore
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# `W[SAT]`-Completeness of Weighted Anti-Monotone Formula Satisfiability

Completes the Abrahamson–Downey–Fellows normalization reduction showing that
`WeightedAntiMonotoneSAT` is `W[SAT]`-hard (and hence `W[SAT]`-complete), combining Step 1
(`WSATNNF`) and Step 2 (`WSATAntiMonoCore`) with polynomial-time computability proofs.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### Complete reduction `formulaToAntiMono` and correctness -/

/-- Complete reduction from `FormulaSATInstance` to anti-monotone `FormulaSATInstance`. -/
@[expose] def formulaToAntiMono (I : FormulaSATInstance) : FormulaSATInstance :=
  if !checkFormulaTree I.nodes || decide (I.numVars < I.weight) then
    ⟨0, [(1, [])], 1⟩
  else if I.weight == 0 then
    if evalFormulaTree I.nodes (fun _ => false) then ⟨0, [], 0⟩ else ⟨0, [(1, [])], 1⟩
  else if I.nodes.isEmpty then
    ⟨I.numVars, [], I.weight⟩
  else
    let kk := min I.numVars I.weight
    ⟨kk * I.numVars, nnfToAntiMono I.numVars kk (toNNF I.nodes), kk⟩

theorem formulaToAntiMono_mem_iff (I : FormulaSATInstance) :
    I ∈ WeightedFormulaSAT ↔ formulaToAntiMono I ∈ WeightedAntiMonotoneSAT := by
  dsimp only [formulaToAntiMono]
  have hbad_not : (⟨0, [(1, [])], 1⟩ : FormulaSATInstance) ∉ WeightedAntiMonotoneSAT := by
    rintro ⟨_, _, x, hw, _⟩
    dsimp only at hw
    have h0 : Cslib.BitString.weight x ≤ 0 := by simpa using Cslib.BitString.weight_le x
    omega
  by_cases hvalid : checkFormulaTree I.nodes = true ∧ I.weight ≤ I.numVars
  · have hcond : (!checkFormulaTree I.nodes || decide (I.numVars < I.weight)) = false := by
      simp [hvalid.1, Nat.not_lt.2 hvalid.2]
    rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
    have ht : IsFormulaTree I.nodes := (checkFormulaTree_eq_true_iff I.nodes).1 hvalid.1
    by_cases hk0 : I.weight = 0
    · simp only [hk0, beq_self_eq_true, ↓reduceIte]
      have hiff0 : I ∈ WeightedFormulaSAT ↔ evalFormulaTree I.nodes (fun _ => false) = true := by
        simp only [WeightedFormulaSAT_eq, Set.mem_ofPred_eq, ht, true_and, hk0]
        constructor
        · rintro ⟨x, hwx, hev⟩
          have hx0 : bitAssign x = fun _ => false := by
            funext v; simp only [bitAssign_eq]; split_ifs with hv
            · by_contra hne
              have ht1 : x ⟨v, hv⟩ = true := Bool.eq_true_of_not_eq_false hne
              have hpos : 0 < Cslib.BitString.weight x := by
                rw [Cslib.BitString.weight, Finset.card_pos]
                exact ⟨⟨v, hv⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht1⟩⟩
              omega
            · rfl
          rwa [hx0] at hev
        · intro hev
          refine ⟨fun _ => false, by simp [Cslib.BitString.weight], ?_⟩
          have hx0 : bitAssign (fun _ : Fin I.numVars => false) = fun _ => false := by
            funext v; simp [bitAssign_eq]
          rwa [hx0]
      rw [hiff0]
      cases evalFormulaTree I.nodes (fun _ => false)
      · simp only [Bool.false_eq_true, ↓reduceIte, false_iff]; exact hbad_not
      · simp only [↓reduceIte, true_iff, WeightedAntiMonotoneSAT_eq, Set.mem_ofPred_eq]
        refine ⟨⟨by simp, by simp, by simp⟩, by intro nd h; simp at h,
          ⟨fun i => i.elim0, by simp [Cslib.BitString.weight], rfl⟩⟩
    · have hk0b : (I.weight == 0) = false := beq_false_of_ne hk0
      simp only [hk0b, Bool.false_eq_true, ↓reduceIte]
      by_cases hemp : I.nodes.isEmpty = true
      · simp only [hemp, ↓reduceIte]
        have hnil : I.nodes = [] := List.isEmpty_iff.1 hemp
        have hex : ∃ x : Cslib.BitString I.numVars, Cslib.BitString.weight x = I.weight := by
          refine ⟨fun i => decide (i.val < I.weight), ?_⟩
          rw [Cslib.BitString.weight]
          let emb : Fin I.weight ↪ Fin I.numVars :=
            ⟨fun j => ⟨j.val, by omega⟩,
             fun _ _ h => Fin.ext (congrArg (Fin.val : Fin I.numVars → ℕ) h)⟩
          have hbi : (Finset.univ.filter fun i : Fin I.numVars =>
                decide (i.val < I.weight) = true) =
              (Finset.univ : Finset (Fin I.weight)).map emb := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
              Finset.mem_map, emb]
            constructor
            · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
            · rintro ⟨j, rfl⟩; exact j.isLt
          rw [hbi, Finset.card_map, Finset.card_fin]
        simp only [WeightedFormulaSAT_eq, WeightedAntiMonotoneSAT_eq, Set.mem_ofPred_eq, hnil,
          evalFormulaTree_eq, List.isEmpty_nil, ↓reduceIte, and_true]
        exact ⟨fun _ => ⟨⟨by simp, by simp, by simp⟩, by intro nd h; simp at h, hex⟩,
          fun _ => ⟨⟨by simp, by simp, by simp⟩, hex⟩⟩
      · have hempf : I.nodes.isEmpty = false := Bool.eq_false_iff.2 hemp
        simp only [hempf, Bool.false_eq_true, ↓reduceIte]
        have hkk : min I.numVars I.weight = I.weight := Nat.min_eq_right hvalid.2
        simp only [hkk]
        have hne : I.nodes ≠ [] := by intro h; simp [h] at hempf
        have hneNNF : toNNF I.nodes ≠ [] := by
          intro h; have hlen := congrArg List.length h
          simp only [List.length_nil] at hlen
          rw [toNNF_length] at hlen
          have hpos := List.length_pos_of_ne_nil hne; omega
        have hk1 : 1 ≤ I.weight := by omega
        have htNNF := toNNF_isFormulaTree ht
        have hnnf := toNNF_isNNF I.nodes
        have htAM := nnfToAntiMono_isFormulaTree hk1 hvalid.2 hneNNF htNNF
        have hAM := nnfToAntiMono_antiMono I.numVars I.weight (toNNF I.nodes)
        simp only [WeightedFormulaSAT_eq, WeightedAntiMonotoneSAT_eq, Set.mem_ofPred_eq, ht, htAM,
          hAM,
          true_and]
        constructor
        · rintro ⟨x, hwx, hev⟩
          let S : Finset ℕ := (Finset.univ.filter fun i : Fin I.numVars => x i = true).map
            ⟨Fin.val, Fin.val_injective⟩
          have hScard : S.card = I.weight := by
            rw [Finset.card_map]; simpa [Cslib.BitString.weight] using hwx
          let L := S.sort (· ≤ ·)
          have hLlen : L.length = I.weight := by rw [Finset.length_sort, hScard]
          have hLsort : L.Pairwise (· < ·) :=
            ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup (· ≤ ·))).imp fun h =>
              lt_of_le_of_ne h.1 h.2
          let u : ℕ → ℕ := fun p => L.getD p 0
          have hu_lt : ∀ p < I.weight, u p < I.numVars := by
            intro p hp
            have hpL : p < L.length := by rw [hLlen]; exact hp
            have hmem : L[p]'hpL ∈ S := (Finset.mem_sort _).1 (List.getElem_mem hpL)
            obtain ⟨i, _, hi⟩ := Finset.mem_map.1 hmem
            simp only [u, List.getD_eq_getElem _ _ hpL]
            rw [← hi]; exact i.isLt
          have hu_mono : StrictMonoOn u (Set.Iio I.weight) := by
            intro a ha b hb hab
            simp only [Set.mem_Iio] at ha hb
            have haL : a < L.length := by rw [hLlen]; exact ha
            have hbL : b < L.length := by rw [hLlen]; exact hb
            simp only [u, List.getD_eq_getElem _ _ haL, List.getD_eq_getElem _ _ hbL]
            exact (List.pairwise_iff_getElem.1 hLsort) a b haL hbL hab
          have hα_eq : (fun v => decide (∃ p < I.weight, u p = v)) = bitAssign x := by
            funext v
            rw [Bool.eq_iff_iff, decide_eq_true_eq]
            by_cases hv : v < I.numVars
            · simp only [bitAssign_eq, hv, ↓reduceDIte]
              constructor
              · rintro ⟨p, hp, rfl⟩
                have hpL : p < L.length := by rw [hLlen]; exact hp
                have hmem : L[p]'hpL ∈ S := (Finset.mem_sort _).1 (List.getElem_mem hpL)
                obtain ⟨i, hiT, hi⟩ := Finset.mem_map.1 hmem
                have hval : u p = i.val := by
                  simp only [u, List.getD_eq_getElem _ _ hpL]; exact hi.symm
                have hfin : (⟨u p, hv⟩ : Fin I.numVars) = i := Fin.ext hval
                rw [hfin]; exact (Finset.mem_filter.1 hiT).2
              · intro hxv
                have hmem : v ∈ S := Finset.mem_map.2
                  ⟨⟨v, hv⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxv⟩, rfl⟩
                obtain ⟨p, hp, hget⟩ := List.mem_iff_getElem.1 ((Finset.mem_sort (· ≤ ·)).2 hmem)
                have hpW : p < I.weight := by rw [← hLlen]; exact hp
                exact ⟨p, hpW, by rw [show u p = L.getD p 0 from rfl, List.getD_eq_getElem _ _ hp,
                  hget]⟩
            · simp only [bitAssign_eq, hv, ↓reduceDIte, Bool.false_eq_true, iff_false, not_exists,
                not_and]
              intro p hp heq; exact hv (heq ▸ hu_lt p hp)
          let y : Cslib.BitString (I.weight * I.numVars) := fun idx =>
            decide (idx.val % I.numVars = u (idx.val / I.numVars))
          have hn0 : 0 < I.numVars := by omega
          have hy_eq : ∀ p < I.weight, ∀ w < I.numVars,
              bitAssign y (p * I.numVars + w) = decide (w = u p) := by
            intro p hp w hw
            have hlt : p * I.numVars + w < I.weight * I.numVars := by
              have : (p + 1) * I.numVars ≤ I.weight * I.numVars :=
                Nat.mul_le_mul_right _ (by omega)
              nlinarith
            have hdiv : (p * I.numVars + w) / I.numVars = p := by
              rw [Nat.mul_comm, Nat.mul_add_div hn0, Nat.div_eq_of_lt hw, Nat.add_zero]
            have hmod : (p * I.numVars + w) % I.numVars = w := by
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hw]
            simp [bitAssign_eq, hlt, y, hdiv, hmod]
          have hwy : Cslib.BitString.weight y = I.weight := by
            rw [Cslib.BitString.weight]
            let fY : Fin I.weight → Fin (I.weight * I.numVars) := fun p =>
              ⟨p.val * I.numVars + u p.val, by
                have h1 := hu_lt p.val p.isLt
                have h2 : (p.val + 1) * I.numVars ≤ I.weight * I.numVars :=
                  Nat.mul_le_mul_right _ (by omega)
                nlinarith⟩
            have hfY_inj : Function.Injective fY := fun a b h => by
              have hv : a.val * I.numVars + u a.val = b.val * I.numVars + u b.val :=
                congrArg Fin.val h
              have ha := hu_lt a.val a.isLt
              have hb := hu_lt b.val b.isLt
              have hda : (a.val * I.numVars + u a.val) / I.numVars = a.val := by
                rw [Nat.mul_comm, Nat.mul_add_div hn0, Nat.div_eq_of_lt ha, Nat.add_zero]
              have hdb : (b.val * I.numVars + u b.val) / I.numVars = b.val := by
                rw [Nat.mul_comm, Nat.mul_add_div hn0, Nat.div_eq_of_lt hb, Nat.add_zero]
              exact Fin.ext (by rw [← hda, ← hdb, congrArg (· / I.numVars) hv])
            let embY : Fin I.weight ↪ Fin (I.weight * I.numVars) := ⟨fY, hfY_inj⟩
            have hbi : (Finset.univ.filter fun idx : Fin (I.weight * I.numVars) => y idx = true) =
                (Finset.univ : Finset (Fin I.weight)).map embY := by
              ext idx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                embY, fY, y, decide_eq_true_eq]
              constructor
              · intro hmod
                have hp : idx.val / I.numVars < I.weight :=
                  Nat.div_lt_of_lt_mul (Nat.mul_comm I.weight I.numVars ▸ idx.isLt)
                refine ⟨⟨idx.val / I.numVars, hp⟩, Fin.ext ?_⟩
                change (idx.val / I.numVars) * I.numVars + u (idx.val / I.numVars) = idx.val
                rw [← hmod]
                have := Nat.div_add_mod idx.val I.numVars; nlinarith
              · rintro ⟨p, rfl⟩
                change (p.val * I.numVars + u p.val) % I.numVars =
                  u ((p.val * I.numVars + u p.val) / I.numVars)
                rw [Nat.mul_comm p.val I.numVars, Nat.mul_add_mod, Nat.mul_add_div hn0,
                  Nat.mod_eq_of_lt (hu_lt p.val p.isLt), Nat.div_eq_of_lt (hu_lt p.val p.isLt),
                  Nat.add_zero]
            rw [hbi, Finset.card_map, Finset.card_fin]
          have hsel : ∀ pr ∈ selPairs I.weight I.numVars,
              !(bitAssign y (pr.1.1 * I.numVars + pr.1.2)) ||
              !(bitAssign y (pr.2.1 * I.numVars + pr.2.2)) = true := by
            intro pr hpr
            obtain ⟨hp1, hu1, hp2, hu2, hcond⟩ := mem_selPairs.1 hpr
            rw [hy_eq pr.1.1 hp1 pr.1.2 hu1, hy_eq pr.2.1 hp2 pr.2.2 hu2]
            rcases hcond with ⟨hp_eq, hlt⟩ | ⟨hlt, hle⟩
            · rw [hp_eq]
              by_cases h1 : pr.1.2 = u pr.2.1
              · have h2 : pr.2.2 ≠ u pr.2.1 := fun h => Nat.ne_of_gt hlt (h.trans h1.symm)
                simp [h2]
              · simp [h1]
            · by_cases h1 : pr.1.2 = u pr.1.1
              · have hmono : u pr.1.1 < u pr.2.1 := hu_mono hp1 hp2 hlt
                have h2 : pr.2.2 ≠ u pr.2.1 := fun h =>
                  absurd (h1 ▸ h ▸ hmono : pr.1.2 < pr.2.2) (Nat.not_lt.2 hle)
                simp [h2]
              · simp [h1]
          refine ⟨y, hwy, ?_⟩
          rw [evalFormulaTree_nnfToAntiMono hk1 hvalid.2 hneNNF htNNF hnnf y u hu_lt hy_eq hsel,
            hα_eq, evalFormulaTree_toNNF ht, hev]
        · rintro ⟨y, hwy, hev⟩
          have hsel := selPairs_of_evalFormulaTree_nnfToAntiMono hk1 hvalid.2 hneNNF htNNF y hev
          obtain ⟨u, hu_mono, hu_lt, hy_eq⟩ := decode_selPairs hk1 hvalid.2 y hwy hsel
          rw [evalFormulaTree_nnfToAntiMono hk1 hvalid.2 hneNNF htNNF hnnf y u hu_lt hy_eq hsel,
            evalFormulaTree_toNNF ht] at hev
          let x : Cslib.BitString I.numVars := fun i => decide (∃ p < I.weight, u p = i.val)
          have hα_eq : bitAssign x = (fun v => decide (∃ p < I.weight, u p = v)) := by
            funext v
            by_cases hv : v < I.numVars
            · simp [bitAssign_eq, hv, x]
            · simp only [bitAssign_eq, hv, ↓reduceDIte]
              symm; rw [decide_eq_false_iff_not]
              rintro ⟨p, hp, rfl⟩; exact hv (hu_lt p hp)
          have hwx : Cslib.BitString.weight x = I.weight := by
            rw [Cslib.BitString.weight]
            have hbi : (Finset.univ.filter fun i : Fin I.numVars => x i = true) =
                (Finset.univ : Finset (Fin I.weight)).map
                  ⟨fun p => ⟨u p.val, hu_lt p.val p.isLt⟩,
                   fun a b h => Fin.ext (hu_mono.injOn a.isLt b.isLt
                     (by simpa using congrArg Fin.val h))⟩ := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                x, decide_eq_true_eq]
              constructor
              · rintro ⟨p, hp, hup⟩; exact ⟨⟨p, hp⟩, Fin.ext hup⟩
              · rintro ⟨p, rfl⟩; exact ⟨p.val, p.isLt, rfl⟩
            rw [hbi, Finset.card_map, Finset.card_fin]
          exact ⟨x, hwx, by rwa [hα_eq]⟩
  · have hcond : (!checkFormulaTree I.nodes || decide (I.numVars < I.weight)) = true := by
      by_cases hc : checkFormulaTree I.nodes = true
      · have hgt : I.numVars < I.weight := by
          have : ¬ I.weight ≤ I.numVars := fun h => hvalid ⟨hc, h⟩; omega
        simp [hgt]
      · simp [Bool.eq_false_iff.2 hc]
    rw [hcond]; simp only [↓reduceIte]
    refine iff_of_false ?_ hbad_not
    rintro ⟨ht, x, hwx, _⟩
    have hle : Cslib.BitString.weight x ≤ I.numVars := by
      simpa [Fintype.card_fin] using Cslib.BitString.weight_le x
    exact hvalid ⟨(checkFormulaTree_eq_true_iff I.nodes).2 ht, by omega⟩

/-! ### Polynomial-time computability of `formulaToAntiMono` and `W[SAT]`-hardness -/

section PolyWSAT

private theorem poly_bool_not {α : Type} {encIn : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInPolyTime f encIn encBool) :
    ComputableInPolyTime (fun x => !f x) encIn encBool :=
  (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBool) (!·)).comp hf

private theorem poly_bool_and {α : Type} {encIn : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f encIn encBool) (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun x => f x && g x) encIn encBool :=
  (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool)
    (fun p : Bool × Bool => p.1 && p.2)).comp (hf.prod hg)

private theorem poly_bool_or {α : Type} {encIn : α ↪ List Bool} {f g : α → Bool}
    (hf : ComputableInPolyTime f encIn encBool) (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun x => f x || g x) encIn encBool :=
  (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool) (encOut := encBool)
    (fun p : Bool × Bool => p.1 || p.2)).comp (hf.prod hg)

private theorem computableInPolyTime_selPairs :
    ComputableInPolyTime (fun p : ℕ × ℕ => selPairs p.1 p.2)
      (encPair encUnary encUnary)
      (encList (encPair (encPair encNat encNat) (encPair encNat encNat))) := by
  simp only [selPairs_eq]
  have hk : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.fst _ _
  have hn : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hrk := ComputableInPolyTime.range.comp hk
  have hrn := ComputableInPolyTime.range.comp hn
  refine ComputableInPolyTime.flatMapWithInput hrk ?_
  refine ComputableInPolyTime.flatMapWithInput (hrn.comp (ComputableInPolyTime.fst _ _)) ?_
  refine ComputableInPolyTime.flatMapWithInput
    (hrk.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) ?_
  let enc4 := encPair (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary
  let enc5 := encPair enc4 encUnary
  have hfilt : ComputableInPolyTime
      (fun x : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
        (List.range x.1.1.1.2).filter fun u₂ =>
          (x.1.1.2 == x.2 && decide (x.1.2 < u₂)) ||
            (decide (x.1.1.2 < x.2) && decide (u₂ ≤ x.1.2)))
      enc4 (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput
      (hrn.comp (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).comp
        (ComputableInPolyTime.fst _ _))) ?_
    have hp1 : ComputableInPolyTime (fun y : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => y.1.1.1.2)
        enc5 encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
    have hu1 : ComputableInPolyTime (fun y : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => y.1.1.2)
        enc5 encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hp2 : ComputableInPolyTime (fun y : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => y.1.2)
        enc5 encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have hu2 : ComputableInPolyTime (fun y : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => y.2)
        enc5 encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
    exact poly_bool_or
      (poly_bool_and (poly_binary_beq hp1 hp2) (ComputableInPolyTime.binary_lt' hu1 hu2))
      (poly_bool_and (ComputableInPolyTime.binary_lt' hp1 hp2) (poly_binary_le hu2 hu1))
  refine ComputableInPolyTime.mapWithInput hfilt ?_
  have hp1 : ComputableInPolyTime (fun y : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => y.1.1.1.2)
      enc5 encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
  have hu1 : ComputableInPolyTime (fun y : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => y.1.1.2)
      enc5 encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  have hp2 : ComputableInPolyTime (fun y : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => y.1.2)
      enc5 encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hu2 : ComputableInPolyTime (fun y : ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => y.2)
      enc5 encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
  exact (hp1.prod hu1).prod (hp2.prod hu2)

private theorem computableInPolyTime_amNodeBlock :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × FormulaNode => amNodeBlock p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encFormulaNode)
      (encList encFormulaNode) := by
  simp only [amNodeBlock_eq, amBlockSize_eq]
  let γ := ((ℕ × ℕ) × ℕ) × FormulaNode
  let encIn : γ ↪ List Bool :=
    encPair (encPair (encPair encUnary encUnary) encUnary) encFormulaNode
  have hn : ComputableInPolyTime (fun p : γ => p.1.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hk : ComputableInPolyTime (fun p : γ => p.1.1.2) encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hi : ComputableInPolyTime (fun p : γ => p.1.2) encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hnd : ComputableInPolyTime (fun p : γ => p.2) encIn encFormulaNode :=
    ComputableInPolyTime.snd _ _
  have hnb : ComputableInPolyTime (fun p : γ => p.1.1.1) encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp hn
  have hkb : ComputableInPolyTime (fun p : γ => p.1.1.2) encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp hk
  have hib : ComputableInPolyTime (fun p : γ => p.1.2) encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp hi
  have hnd1 : ComputableInPolyTime (fun p : γ => p.2.1) encIn encNat :=
    (ComputableInPolyTime.fst _ _).comp hnd
  have hnd2 : ComputableInPolyTime (fun p : γ => p.2.2) encIn (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp hnd
  have hrk := ComputableInPolyTime.range.comp hk
  have hrn := ComputableInPolyTime.range.comp hn
  have hc1 : ComputableInPolyTime (fun _ : γ => (1 : ℕ)) encIn encNat :=
    ComputableInPolyTime.const 1
  have hc2 : ComputableInPolyTime (fun _ : γ => (2 : ℕ)) encIn encNat :=
    ComputableInPolyTime.const 2
  have hc3 : ComputableInPolyTime (fun _ : γ => (3 : ℕ)) encIn encNat :=
    ComputableInPolyTime.const 3
  have hc0 : ComputableInPolyTime (fun _ : γ => (0 : ℕ)) encIn encNat :=
    ComputableInPolyTime.const 0
  have hB : ComputableInPolyTime (fun p : γ => p.1.1.2 * (p.1.1.1 + 1) + 1) encIn encNat :=
    ComputableInPolyTime.binary_add'
      (poly_binary_mul hkb (ComputableInPolyTime.binary_add' hnb hc1)) hc1
  have hbase : ComputableInPolyTime
      (fun p : γ => p.1.2 * (p.1.1.2 * (p.1.1.1 + 1) + 1)) encIn encNat :=
    poly_binary_mul hib hB
  have hsub3 : ComputableInPolyTime (fun p : γ => p.2.1 - 3) encIn encNat :=
    ComputableInPolyTime.binary_sub' hnd1 hc3
  have hv : ComputableInPolyTime (fun p : γ => (p.2.1 - 3) / 2) encIn encNat :=
    ComputableInPolyTime.binary_div' hsub3 hc2
  have hmod2 : ComputableInPolyTime (fun p : γ => (p.2.1 - 3) % 2 == 0) encIn encBool :=
    poly_binary_beq (ComputableInPolyTime.binary_mod' hsub3 hc2) hc0
  have hge3 : ComputableInPolyTime (fun p : γ => !decide (p.2.1 < 3)) encIn encBool :=
    poly_bool_not (ComputableInPolyTime.binary_lt' hnd1 hc3)
  have hvn : ComputableInPolyTime (fun p : γ => decide ((p.2.1 - 3) / 2 < p.1.1.1))
      encIn encBool := ComputableInPolyTime.binary_lt' hv hnb
  have hisNeg : ComputableInPolyTime
      (fun p : γ => !decide (p.2.1 < 3) && ((p.2.1 - 3) % 2 == 0) &&
        decide ((p.2.1 - 3) / 2 < p.1.1.1)) encIn encBool :=
    poly_bool_and (poly_bool_and hge3 hmod2) hvn
  have hisPos : ComputableInPolyTime
      (fun p : γ => !decide (p.2.1 < 3) && !((p.2.1 - 3) % 2 == 0) &&
        decide ((p.2.1 - 3) / 2 < p.1.1.1)) encIn encBool :=
    poly_bool_and (poly_bool_and hge3 (poly_bool_not hmod2)) hvn
  have hsub : ComputableInPolyTime
      (fun p : γ =>
        let B := p.1.1.2 * (p.1.1.1 + 1) + 1
        let base := p.1.2 * B
        let v := (p.2.1 - 3) / 2
        let isNegLit := !decide (p.2.1 < 3) && ((p.2.1 - 3) % 2 == 0) && decide (v < p.1.1.1)
        let isPosLit := !decide (p.2.1 < 3) && !((p.2.1 - 3) % 2 == 0) && decide (v < p.1.1.1)
        (List.range p.1.1.2).flatMap fun q =>
          let sbase := base + q * (p.1.1.1 + 1)
          let leaves : List FormulaNode :=
            (List.range p.1.1.1).map fun w =>
              if isNegLit then (if w == 0 then (3 + 2 * (q * p.1.1.1 + v), []) else (0, []))
              else if isPosLit then (3 + 2 * (q * p.1.1.1 + w), [])
              else (0, [])
          let agg : FormulaNode :=
            if isNegLit then (0, [sbase])
            else if isPosLit then (0, ((List.range p.1.1.1).filter (· != v)).map (sbase + ·))
            else (0, [])
          leaves ++ [agg])
      encIn (encList encFormulaNode) := by
    refine ComputableInPolyTime.flatMapWithInput hrk ?_
    let encQ := encPair encIn encUnary
    have hf1 : ComputableInPolyTime (fun x : γ × ℕ => x.1) encQ encIn :=
      ComputableInPolyTime.fst _ _
    have hq : ComputableInPolyTime (fun x : γ × ℕ => x.2) encQ encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
    have hsbase : ComputableInPolyTime
        (fun x : γ × ℕ =>
          x.1.1.2 * (x.1.1.1.2 * (x.1.1.1.1 + 1) + 1) + x.2 * (x.1.1.1.1 + 1)) encQ encNat :=
      ComputableInPolyTime.binary_add' (hbase.comp hf1)
        (poly_binary_mul hq (ComputableInPolyTime.binary_add' (hnb.comp hf1)
          (ComputableInPolyTime.const 1)))
    have hleaves : ComputableInPolyTime
        (fun x : γ × ℕ =>
          let v := (x.1.2.1 - 3) / 2
          let isNegLit := !decide (x.1.2.1 < 3) && ((x.1.2.1 - 3) % 2 == 0) &&
            decide (v < x.1.1.1.1)
          let isPosLit := !decide (x.1.2.1 < 3) && !((x.1.2.1 - 3) % 2 == 0) &&
            decide (v < x.1.1.1.1)
          (List.range x.1.1.1.1).map fun w =>
            if isNegLit then (if w == 0 then (3 + 2 * (x.2 * x.1.1.1.1 + v), []) else (0, []))
            else if isPosLit then (3 + 2 * (x.2 * x.1.1.1.1 + w), [])
            else (0, []))
        encQ (encList encFormulaNode) := by
      refine ComputableInPolyTime.mapWithInput (hrn.comp hf1) ?_
      let encW := encPair encQ encUnary
      have hfstQ : ComputableInPolyTime (fun y : (γ × ℕ) × ℕ => y.1) encW encQ :=
        ComputableInPolyTime.fst _ _
      have hfstG : ComputableInPolyTime (fun y : (γ × ℕ) × ℕ => y.1.1) encW encIn :=
        hf1.comp hfstQ
      have hw : ComputableInPolyTime (fun y : (γ × ℕ) × ℕ => y.2) encW encNat :=
        ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
      have hqn := poly_binary_mul (hq.comp hfstQ) (hnb.comp hfstG)
      have hnegLit : ComputableInPolyTime
          (fun y : (γ × ℕ) × ℕ => (3 + 2 * (y.1.2 * y.1.1.1.1.1 + (y.1.1.2.1 - 3) / 2),
            ([] : List ℕ))) encW encFormulaNode :=
        (ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 3)
          (poly_binary_mul (ComputableInPolyTime.const 2)
            (ComputableInPolyTime.binary_add' hqn (hv.comp hfstG)))).prod
          (ComputableInPolyTime.const (encOut := encList encNat) [])
      have hposLit : ComputableInPolyTime
          (fun y : (γ × ℕ) × ℕ => (3 + 2 * (y.1.2 * y.1.1.1.1.1 + y.2), ([] : List ℕ)))
          encW encFormulaNode :=
        (ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 3)
          (poly_binary_mul (ComputableInPolyTime.const 2)
            (ComputableInPolyTime.binary_add' hqn hw))).prod
          (ComputableInPolyTime.const (encOut := encList encNat) [])
      have hzero : ComputableInPolyTime (fun _ : (γ × ℕ) × ℕ => ((0, []) : FormulaNode))
          encW encFormulaNode := ComputableInPolyTime.const (0, [])
      have hw0 := poly_binary_beq hw (ComputableInPolyTime.const 0)
      exact ComputableInPolyTime.ite' (hisNeg.comp hfstG)
        (ComputableInPolyTime.ite' hw0 hnegLit hzero)
        (ComputableInPolyTime.ite' (hisPos.comp hfstG) hposLit hzero)
    have hagg : ComputableInPolyTime
        (fun x : γ × ℕ =>
          let B := x.1.1.1.2 * (x.1.1.1.1 + 1) + 1
          let sbase := x.1.1.2 * B + x.2 * (x.1.1.1.1 + 1)
          let v := (x.1.2.1 - 3) / 2
          let isNegLit := !decide (x.1.2.1 < 3) && ((x.1.2.1 - 3) % 2 == 0) &&
            decide (v < x.1.1.1.1)
          let isPosLit := !decide (x.1.2.1 < 3) && !((x.1.2.1 - 3) % 2 == 0) &&
            decide (v < x.1.1.1.1)
          if isNegLit then (0, [sbase])
          else if isPosLit then (0, ((List.range x.1.1.1.1).filter (· != v)).map (sbase + ·))
          else (0, []))
        encQ encFormulaNode := by
      have hfilt : ComputableInPolyTime
          (fun x : γ × ℕ => (List.range x.1.1.1.1).filter (· != (x.1.2.1 - 3) / 2))
          encQ (encList encUnary) := by
        refine ComputableInPolyTime.filterWithInput (hrn.comp hf1) ?_
        have hw : ComputableInPolyTime (fun y : (γ × ℕ) × ℕ => y.2)
            (encPair encQ encUnary) encNat :=
          ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
        have hv' : ComputableInPolyTime (fun y : (γ × ℕ) × ℕ => (y.1.1.2.1 - 3) / 2)
            (encPair encQ encUnary) encNat :=
          hv.comp (hf1.comp (ComputableInPolyTime.fst _ _))
        exact (poly_bool_not (poly_binary_beq hw hv')).of_enc_eq fun y => congrArg encBool <| by
          simp [bne]
      have hmap : ComputableInPolyTime
          (fun x : γ × ℕ =>
            let sbase := x.1.1.2 * (x.1.1.1.2 * (x.1.1.1.1 + 1) + 1) + x.2 * (x.1.1.1.1 + 1)
            ((List.range x.1.1.1.1).filter (· != (x.1.2.1 - 3) / 2)).map (sbase + ·))
          encQ (encList encNat) := by
        refine ComputableInPolyTime.mapWithInput hfilt ?_
        exact ComputableInPolyTime.binary_add'
          (hsbase.comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
      have hnegAgg : ComputableInPolyTime
          (fun x : γ × ℕ =>
            (0, [x.1.1.2 * (x.1.1.1.2 * (x.1.1.1.1 + 1) + 1) + x.2 * (x.1.1.1.1 + 1)]))
          encQ encFormulaNode :=
        (ComputableInPolyTime.const (encOut := encNat) 0).prod
          (ComputableInPolyTime.cons' hsbase
            (ComputableInPolyTime.const (encOut := encList encNat) []))
      have hposAgg : ComputableInPolyTime
          (fun x : γ × ℕ =>
            (0, ((List.range x.1.1.1.1).filter (· != (x.1.2.1 - 3) / 2)).map
              (x.1.1.2 * (x.1.1.1.2 * (x.1.1.1.1 + 1) + 1) + x.2 * (x.1.1.1.1 + 1) + ·)))
          encQ encFormulaNode :=
        (ComputableInPolyTime.const (encOut := encNat) 0).prod hmap
      exact ComputableInPolyTime.ite' (hisNeg.comp hf1) hnegAgg
        (ComputableInPolyTime.ite' (hisPos.comp hf1) hposAgg
          (ComputableInPolyTime.const (encOut := encFormulaNode) (0, [])))
    exact hleaves.listAppend'
      (ComputableInPolyTime.cons' hagg
        (ComputableInPolyTime.const (encOut := encList encFormulaNode) []))
  have hout : ComputableInPolyTime
      (fun p : γ =>
        let B := p.1.1.2 * (p.1.1.1 + 1) + 1
        let base := p.1.2 * B
        let v := (p.2.1 - 3) / 2
        if p.2.1 == 0 then (0, p.2.2.map fun c => c * B + p.1.1.2 * (p.1.1.1 + 1))
        else if p.2.1 == 1 then (1, p.2.2.map fun c => c * B + p.1.1.2 * (p.1.1.1 + 1))
        else if (p.2.1 - 3) % 2 == 0 then
          if decide (v < p.1.1.1) then
            (0, (List.range p.1.1.2).map fun q => base + q * (p.1.1.1 + 1) + p.1.1.1)
          else (0, [])
        else
          if decide (v < p.1.1.1) then
            (1, (List.range p.1.1.2).map fun q => base + q * (p.1.1.1 + 1) + p.1.1.1)
          else (1, []))
      encIn encFormulaNode := by
    have hmapOut : ComputableInPolyTime
        (fun p : γ =>
          p.2.2.map fun c => c * (p.1.1.2 * (p.1.1.1 + 1) + 1) + p.1.1.2 * (p.1.1.1 + 1))
        encIn (encList encNat) := by
      refine ComputableInPolyTime.mapWithInput hnd2 ?_
      have hf1 : ComputableInPolyTime (fun y : γ × ℕ => y.1) (encPair encIn encNat) encIn :=
        ComputableInPolyTime.fst _ _
      have hc : ComputableInPolyTime (fun y : γ × ℕ => y.2) (encPair encIn encNat) encNat :=
        ComputableInPolyTime.snd _ _
      exact ComputableInPolyTime.binary_add'
        (poly_binary_mul hc (hB.comp hf1))
        (poly_binary_mul (hkb.comp hf1)
          (ComputableInPolyTime.binary_add' (hnb.comp hf1) (ComputableInPolyTime.const 1)))
    have hmapK : ComputableInPolyTime
        (fun p : γ =>
          (List.range p.1.1.2).map fun q =>
            p.1.2 * (p.1.1.2 * (p.1.1.1 + 1) + 1) + q * (p.1.1.1 + 1) + p.1.1.1)
        encIn (encList encNat) := by
      refine ComputableInPolyTime.mapWithInput hrk ?_
      have hf1 : ComputableInPolyTime (fun y : γ × ℕ => y.1) (encPair encIn encUnary) encIn :=
        ComputableInPolyTime.fst _ _
      have hq : ComputableInPolyTime (fun y : γ × ℕ => y.2) (encPair encIn encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
      exact ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_add' (hbase.comp hf1)
          (poly_binary_mul hq
            (ComputableInPolyTime.binary_add' (hnb.comp hf1) (ComputableInPolyTime.const 1))))
        (hnb.comp hf1)
    exact ComputableInPolyTime.ite' (poly_binary_beq hnd1 hc0)
      (hc0.prod hmapOut)
      (ComputableInPolyTime.ite' (poly_binary_beq hnd1 hc1)
        (hc1.prod hmapOut)
        (ComputableInPolyTime.ite' hmod2
          (ComputableInPolyTime.ite' hvn (hc0.prod hmapK)
            (ComputableInPolyTime.const (encOut := encFormulaNode) (0, [])))
          (ComputableInPolyTime.ite' hvn (hc1.prod hmapK)
            (ComputableInPolyTime.const (encOut := encFormulaNode) (1, [])))))
  exact hsub.listAppend'
    (ComputableInPolyTime.cons' hout
      (ComputableInPolyTime.const (encOut := encList encFormulaNode) []))

private theorem computableInPolyTime_nnfToAntiMono :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List FormulaNode => nnfToAntiMono p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList encFormulaNode))
      (encList encFormulaNode) := by
  simp only [nnfToAntiMono_eq, amBlockSize_eq, amOutIdx_eq]
  let γ := (ℕ × ℕ) × List FormulaNode
  let encIn : γ ↪ List Bool := encPair (encPair encUnary encUnary) (encList encFormulaNode)
  have hn : ComputableInPolyTime (fun p : γ => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hk : ComputableInPolyTime (fun p : γ => p.1.2) encIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hnnf : ComputableInPolyTime (fun p : γ => p.2) encIn (encList encFormulaNode) :=
    ComputableInPolyTime.snd _ _
  have hnb : ComputableInPolyTime (fun p : γ => p.1.1) encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp hn
  have hkb : ComputableInPolyTime (fun p : γ => p.1.2) encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp hk
  have hlenU : ComputableInPolyTime (fun p : γ => p.2.length) encIn encUnary :=
    (ComputableInPolyTime.length_list encFormulaNode).comp hnnf
  have hlenB : ComputableInPolyTime (fun p : γ => p.2.length) encIn encNat :=
    ComputableInPolyTime.unary_to_binary.comp hlenU
  have hrL := ComputableInPolyTime.range.comp hlenU
  have hB : ComputableInPolyTime (fun p : γ => p.1.2 * (p.1.1 + 1) + 1) encIn encNat :=
    ComputableInPolyTime.binary_add'
      (poly_binary_mul hkb (ComputableInPolyTime.binary_add' hnb (ComputableInPolyTime.const 1)))
      (ComputableInPolyTime.const 1)
  have hoff : ComputableInPolyTime (fun p : γ => p.2.length * (p.1.2 * (p.1.1 + 1) + 1))
      encIn encNat := poly_binary_mul hlenB hB
  have hbody : ComputableInPolyTime
      (fun p : γ =>
        (List.range p.2.length).flatMap fun i => amNodeBlock p.1.1 p.1.2 i (p.2.getD i (0, [])))
      encIn (encList encFormulaNode) := by
    refine ComputableInPolyTime.flatMapWithInput hrL ?_
    let encB := encPair encIn encUnary
    have hnk : ComputableInPolyTime (fun y : γ × ℕ => y.1.1) encB (encPair encUnary encUnary) :=
      (ComputableInPolyTime.fst (encPair encUnary encUnary) (encList encFormulaNode)).comp
        (ComputableInPolyTime.fst encIn encUnary)
    have hi : ComputableInPolyTime (fun y : γ × ℕ => y.2) encB encUnary :=
      ComputableInPolyTime.snd encIn encUnary
    have hnd : ComputableInPolyTime (fun y : γ × ℕ => y.1.2.getD y.2 (0, [])) encB encFormulaNode :=
      ComputableInPolyTime.listGetDWithInput (fallback := (0, []))
        (hnnf.comp (ComputableInPolyTime.fst encIn encUnary)) hi
    exact (computableInPolyTime_amNodeBlock.comp ((hnk.prod hi).prod hnd)).of_enc_eq fun _ => rfl
  have hpairs : ComputableInPolyTime (fun p : γ => selPairs p.1.2 p.1.1)
      encIn (encList (encPair (encPair encNat encNat) (encPair encNat encNat))) :=
    computableInPolyTime_selPairs.comp (hk.prod hn)
  have hrP := ComputableInPolyTime.range.comp
    ((ComputableInPolyTime.length_list _).comp hpairs)
  have hsel : ComputableInPolyTime
      (fun p : γ =>
        let off := p.2.length * (p.1.2 * (p.1.1 + 1) + 1)
        let pairs := selPairs p.1.2 p.1.1
        (List.range pairs.length).flatMap fun j =>
          let pr := pairs.getD j ((0, 0), (0, 0))
          let qbase := off + 3 * j
          [(3 + 2 * (pr.1.1 * p.1.1 + pr.1.2), []),
           (3 + 2 * (pr.2.1 * p.1.1 + pr.2.2), []),
           (1, [qbase, qbase + 1])])
      encIn (encList encFormulaNode) := by
    refine ComputableInPolyTime.flatMapWithInput hrP ?_
    let encJ := encPair encIn encUnary
    have hf1 : ComputableInPolyTime (fun y : γ × ℕ => y.1) encJ encIn :=
      ComputableInPolyTime.fst _ _
    have hj : ComputableInPolyTime (fun y : γ × ℕ => y.2) encJ encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
    have hpr : ComputableInPolyTime
        (fun y : γ × ℕ => (selPairs y.1.1.2 y.1.1.1).getD y.2 ((0, 0), (0, 0)))
        encJ (encPair (encPair encNat encNat) (encPair encNat encNat)) :=
      ComputableInPolyTime.listGetDWithInput (fallback := ((0, 0), (0, 0)))
        (hpairs.comp hf1) (ComputableInPolyTime.snd _ _)
    have hp1 : ComputableInPolyTime (fun y : γ × ℕ => ((selPairs y.1.1.2 y.1.1.1).getD y.2
        ((0, 0), (0, 0))).1.1) encJ encNat :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hpr)
    have hu1 : ComputableInPolyTime (fun y : γ × ℕ => ((selPairs y.1.1.2 y.1.1.1).getD y.2
        ((0, 0), (0, 0))).1.2) encJ encNat :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hpr)
    have hp2 : ComputableInPolyTime (fun y : γ × ℕ => ((selPairs y.1.1.2 y.1.1.1).getD y.2
        ((0, 0), (0, 0))).2.1) encJ encNat :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hpr)
    have hu2 : ComputableInPolyTime (fun y : γ × ℕ => ((selPairs y.1.1.2 y.1.1.1).getD y.2
        ((0, 0), (0, 0))).2.2) encJ encNat :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hpr)
    have hqbase : ComputableInPolyTime
        (fun y : γ × ℕ => y.1.2.length * (y.1.1.2 * (y.1.1.1 + 1) + 1) + 3 * y.2)
        encJ encNat :=
      ComputableInPolyTime.binary_add' (hoff.comp hf1)
        (poly_binary_mul (ComputableInPolyTime.const 3) hj)
    have hnd1 : ComputableInPolyTime
        (fun y : γ × ℕ =>
          let pr := (selPairs y.1.1.2 y.1.1.1).getD y.2 ((0, 0), (0, 0))
          (3 + 2 * (pr.1.1 * y.1.1.1 + pr.1.2), ([] : List ℕ))) encJ encFormulaNode :=
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 3)
        (poly_binary_mul (ComputableInPolyTime.const 2)
          (ComputableInPolyTime.binary_add' (poly_binary_mul hp1 (hnb.comp hf1)) hu1))).prod
        (ComputableInPolyTime.const (encOut := encList encNat) [])
    have hnd2 : ComputableInPolyTime
        (fun y : γ × ℕ =>
          let pr := (selPairs y.1.1.2 y.1.1.1).getD y.2 ((0, 0), (0, 0))
          (3 + 2 * (pr.2.1 * y.1.1.1 + pr.2.2), ([] : List ℕ))) encJ encFormulaNode :=
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.const 3)
        (poly_binary_mul (ComputableInPolyTime.const 2)
          (ComputableInPolyTime.binary_add' (poly_binary_mul hp2 (hnb.comp hf1)) hu2))).prod
        (ComputableInPolyTime.const (encOut := encList encNat) [])
    have hnd3 : ComputableInPolyTime
        (fun y : γ × ℕ =>
          let qbase := y.1.2.length * (y.1.1.2 * (y.1.1.1 + 1) + 1) + 3 * y.2
          (1, [qbase, qbase + 1])) encJ encFormulaNode :=
      (ComputableInPolyTime.const (encOut := encNat) 1).prod
        (ComputableInPolyTime.cons' hqbase
          (ComputableInPolyTime.cons'
            (ComputableInPolyTime.binary_add' hqbase (ComputableInPolyTime.const 1))
            (ComputableInPolyTime.const (encOut := encList encNat) [])))
    exact ComputableInPolyTime.cons' hnd1
      (ComputableInPolyTime.cons' hnd2
        (ComputableInPolyTime.cons' hnd3
          (ComputableInPolyTime.const (encOut := encList encFormulaNode) [])))
  have hroot : ComputableInPolyTime
      (fun p : γ =>
        let B := p.1.2 * (p.1.1 + 1) + 1
        let off := p.2.length * B
        let pairs := selPairs p.1.2 p.1.1
        (0, ((p.2.length - 1) * B + p.1.2 * (p.1.1 + 1)) ::
          (List.range pairs.length).map fun j => off + 3 * j + 2))
      encIn encFormulaNode := by
    have hmapR : ComputableInPolyTime
        (fun p : γ =>
          (List.range (selPairs p.1.2 p.1.1).length).map fun j =>
            p.2.length * (p.1.2 * (p.1.1 + 1) + 1) + 3 * j + 2)
        encIn (encList encNat) := by
      refine ComputableInPolyTime.mapWithInput hrP ?_
      have hf1 : ComputableInPolyTime (fun y : γ × ℕ => y.1) (encPair encIn encUnary) encIn :=
        ComputableInPolyTime.fst _ _
      have hj : ComputableInPolyTime (fun y : γ × ℕ => y.2) (encPair encIn encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
      exact ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_add' (hoff.comp hf1)
          (poly_binary_mul (ComputableInPolyTime.const 3) hj))
        (ComputableInPolyTime.const 2)
    have hfirst : ComputableInPolyTime
        (fun p : γ => (p.2.length - 1) * (p.1.2 * (p.1.1 + 1) + 1) + p.1.2 * (p.1.1 + 1))
        encIn encNat :=
      ComputableInPolyTime.binary_add'
        (poly_binary_mul (ComputableInPolyTime.binary_sub' hlenB (ComputableInPolyTime.const 1))
          hB)
        (poly_binary_mul hkb (ComputableInPolyTime.binary_add' hnb (ComputableInPolyTime.const 1)))
    exact (ComputableInPolyTime.const (encOut := encNat) 0).prod
      (ComputableInPolyTime.cons' hfirst hmapR)
  exact (hbody.listAppend' hsel).listAppend'
    (ComputableInPolyTime.cons' hroot
      (ComputableInPolyTime.const (encOut := encList encFormulaNode) []))

theorem computableInPolyTime_formulaToAntiMono :
    ComputableInPolyTime formulaToAntiMono encFormulaSAT encFormulaSAT := by
  have hn : ComputableInPolyTime FormulaSATInstance.numVars encFormulaSAT encUnary :=
    (ComputableInDegree.fst' (ComputableInDegree.of_eq
      (f := fun I : FormulaSATInstance => (I.numVars, (I.nodes, I.weight)))
      (fun _ => rfl))).computableInPolyTime
  have hnodes : ComputableInPolyTime FormulaSATInstance.nodes encFormulaSAT
      (encList encFormulaNode) :=
    (ComputableInDegree.fst' (ComputableInDegree.snd' (ComputableInDegree.of_eq
      (f := fun I : FormulaSATInstance => (I.numVars, (I.nodes, I.weight)))
      (fun _ => rfl)))).computableInPolyTime
  have hwt : ComputableInPolyTime FormulaSATInstance.weight encFormulaSAT encNat :=
    (ComputableInDegree.snd' (ComputableInDegree.snd' (ComputableInDegree.of_eq
      (f := fun I : FormulaSATInstance => (I.numVars, (I.nodes, I.weight)))
      (fun _ => rfl)))).computableInPolyTime
  have hmk : ∀ {f1 : FormulaSATInstance → ℕ} {f2 : FormulaSATInstance → List FormulaNode}
      {f3 : FormulaSATInstance → ℕ},
      ComputableInPolyTime f1 encFormulaSAT encUnary →
      ComputableInPolyTime f2 encFormulaSAT (encList encFormulaNode) →
      ComputableInPolyTime f3 encFormulaSAT encNat →
      ComputableInPolyTime (fun I => (⟨f1 I, f2 I, f3 I⟩ : FormulaSATInstance))
        encFormulaSAT encFormulaSAT := fun hf1 hf2 hf3 =>
    (hf1.prod (hf2.prod hf3)).of_enc_eq fun _ => rfl
  have hkk : ComputableInPolyTime (fun I : FormulaSATInstance => min I.numVars I.weight)
      encFormulaSAT encUnary := ComputableInPolyTime.binary_min_unary' hn hwt
  have hchk := computableInPolyTime_checkFormulaTree.comp hnodes
  have heval0 := computableInPolyTime_evalFormulaTreeFalse.comp hnodes
  have hnnf := computableInPolyTime_toNNF.comp hnodes
  have ham := computableInPolyTime_nnfToAntiMono.comp ((hn.prod hkk).prod hnnf)
  have hmain := hmk (ComputableInPolyTime.unary_mul' hkk hn) ham
    (ComputableInPolyTime.unary_to_binary.comp hkk)
  have hempInst := hmk hn (ComputableInPolyTime.const (encOut := encList encFormulaNode) []) hwt
  have hbadInst : ComputableInPolyTime
      (fun _ : FormulaSATInstance => (⟨0, [(1, [])], 1⟩ : FormulaSATInstance))
      encFormulaSAT encFormulaSAT := ComputableInPolyTime.const _
  have hokInst : ComputableInPolyTime
      (fun _ : FormulaSATInstance => (⟨0, [], 0⟩ : FormulaSATInstance))
      encFormulaSAT encFormulaSAT := ComputableInPolyTime.const _
  have hbadCond : ComputableInPolyTime
      (fun I : FormulaSATInstance => !checkFormulaTree I.nodes || decide (I.numVars < I.weight))
      encFormulaSAT encBool :=
    poly_bool_or (poly_bool_not hchk)
      (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.unary_to_binary.comp hn) hwt)
  have hk0 : ComputableInPolyTime (fun I : FormulaSATInstance => I.weight == 0)
      encFormulaSAT encBool :=
    poly_binary_beq hwt (ComputableInPolyTime.const (encOut := encNat) 0)
  have hemp := (ComputableInPolyTime.listIsEmpty' encFormulaNode).comp hnodes
  exact (ComputableInPolyTime.ite' hbadCond hbadInst
    (ComputableInPolyTime.ite' hk0
      (ComputableInPolyTime.ite' heval0 hokInst hbadInst)
      (ComputableInPolyTime.ite' hemp hempInst hmain))).of_enc_eq fun I =>
    congrArg encFormulaSAT <| by dsimp only [formulaToAntiMono]; rfl

end PolyWSAT

/-- **Abrahamson–Downey–Fellows Theorem**: `WeightedAntiMonotoneSAT` is `W[SAT]`-hard. -/
theorem WeightedAntiMonotoneSAT_wSATHard :
    WSATHard encFormulaSAT FormulaSATInstance.weight WeightedAntiMonotoneSAT := by
  refine wSATHard_iff.2 (FPTReducible.of_computableInPolyTime computableInPolyTime_formulaToAntiMono
    (h := fun k => k + 1) (fun I => ?_) formulaToAntiMono_mem_iff)
  dsimp only [formulaToAntiMono]
  split_ifs <;> dsimp only <;> first | exact Nat.zero_le _ | omega

/-- `WeightedAntiMonotoneSAT` is `W[SAT]`-complete. -/
theorem WeightedAntiMonotoneSAT_wSATComplete :
    WeightedAntiMonotoneSAT ∈ WSAT encFormulaSAT FormulaSATInstance.weight ∧
    WSATHard encFormulaSAT FormulaSATInstance.weight WeightedAntiMonotoneSAT :=
  ⟨WeightedAntiMonotoneSAT_mem_WSAT, WeightedAntiMonotoneSAT_wSATHard⟩

end

end Papers.arxiv_2208_12543
