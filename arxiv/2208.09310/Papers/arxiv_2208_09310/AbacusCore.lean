module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eve Vidalis, "A Combinatorial Proof of
   Buryak-Feigin-Nakajima", arXiv:2208.09310v2, https://arxiv.org/abs/2208.09310, DOI:
   https://doi.org/10.37236/11489. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Papers.arxiv_2208_09310.BoundaryGraph

import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# $c$-Abacus Multigraphs, Runner Charges, $c$-Cores, and $c$-Quotients

Formalizes §2.2 of Eve Vidalis, *A Combinatorial Proof of Buryak-Feigin-Nakajima*
(`arXiv:2208.09310v2`): iterative rim-hook $c$-cores, the $c$-abacus SE multigraph $M_c(\mu)$ and
quotient homomorphism $q_c : b(\mu) \to M_c(\mu)$, runner arrival words and charges, charge
invariance under rim-hook removal, the charge-lattice bijection for $c$-cores, and the
$c$-quotient bijection $\phi : \mathrm{Par}^c_\mu \xrightarrow{\sim} \mathrm{Par}^c$.

## Main declarations

- `IsCCoreOf`, `not_exists_isRimHook_iff_forall_hookLength_ne`, `not_exists_isRimHook_iff_isCore`:
  iterative rim-hook $c$-core relation and equivalence with `YoungDiagram.IsCore`.
- `abacusGraph`, `abacusHom`, `abacusRunnerSeq`, `card_cells_dvd_hookLength_eq_sum_zmod`,
  `card_cells_dvd_hookLength_eq_sum_fin`: $c$-abacus multigraph $M_c(\mu)$, quotient map $q_c$,
  runner words, and $c$-divisible hook count as sum of runner inversions.
- `SameAbacusCharge`, `sameAbacusCharge_of_isRimHook`, `cCore`, `isCCoreOf_iff_eq_cCore`,
  `sameAbacusCharge_iff_cCore_eq`, `cCore_eq_of_perm_le_of_eq_gt`,
  `cCore_eq_of_card_east_le_eq_of_eq_gt`: runner-charge invariance and uniqueness of the $c$-core.
- `coreChargeSubmodule`, `coreEquivChargeSubmodule`, `coreChargeSubmoduleLinearEquiv`,
  `finrank_coreChargeSubmodule`, `parCoreSet`, `parCoreFinset`, `cQuotient`, `cQuotientEquiv`,
  `card_eq_card_core_add_mul_sum_cQuotient`: rank-$(c - 1)$ charge lattice of $c$-cores and
  $c$-quotient decomposition.

## Source correspondence (`A_Combinatorial_Proof_of_Buryak-Feigin-Nakajima.tex`, §2.2)

- Def (549) & Cor (554): `IsCCoreOf`, `not_exists_isRimHook_iff_forall_hookLength_ne`,
  `not_exists_isRimHook_iff_isCore`.
- Defs (696, 702) & Prop `c-hook count` (709): `abacusGraph`, `abacusHom`, `abacusRunnerSeq`,
  `card_cells_dvd_hookLength_eq_sum_zmod`, `card_cells_dvd_hookLength_eq_sum_fin`.
- Def (759), Prop `removing rimhooks` (790), Cor (834), & Cor `keypreservecore` (842):
  `SameAbacusCharge`, `sameAbacusCharge_of_isRimHook`, `cCore`, `isCCoreOf_iff_eq_cCore`,
  `sameAbacusCharge_iff_cCore_eq`, `cCore_eq_of_perm_le_of_eq_gt`,
  `cCore_eq_of_card_east_le_eq_of_eq_gt`.
- Prop `corelattice` (882), Defs (890, 893), & Prop `coresandquotients` (896):
  `coreChargeSubmodule`, `coreEquivChargeSubmodule`, `coreChargeSubmoduleLinearEquiv`,
  `finrank_coreChargeSubmodule`, `parCoreSet`, `parCoreFinset`, `cQuotient`, `cQuotientEquiv`,
  `card_eq_card_core_add_mul_sum_cQuotient`.

-/

@[expose] public section
open scoped BigOperators

namespace Papers.arxiv_2208_09310
open YoungDiagram

/-- Iterative rim-hook $c$-core relation: `ν` is obtained from `μ` by iteratively removing rim
hooks of length `c` until none remain. -/
def IsCCoreOf (c : ℕ) (μ ν : YoungDiagram) : Prop :=
  Relation.ReflTransGen (fun a b ↦ a.IsRimHook b ∧ a.card - b.card = c) μ ν ∧
    ¬ ∃ ξ, ν.IsRimHook ξ ∧ ν.card - ξ.card = c
theorem isCCoreOf_def (c : ℕ) (μ ν : YoungDiagram) :
    IsCCoreOf c μ ν ↔
      Relation.ReflTransGen (fun a b ↦ a.IsRimHook b ∧ a.card - b.card = c) μ ν ∧
        ¬ ∃ ξ, ν.IsRimHook ξ ∧ ν.card - ξ.card = c := Iff.rfl
@[simp, grind =] theorem isCCoreOf_iff {c : ℕ} {μ ν : YoungDiagram} :
    IsCCoreOf c μ ν ↔
      Relation.ReflTransGen (fun a b ↦ a.IsRimHook b ∧ a.card - b.card = c) μ ν ∧
        ¬ ∃ ξ, ν.IsRimHook ξ ∧ ν.card - ξ.card = c := Iff.rfl
/-- `μ` has no rim hooks of length `c` iff `μ` has no boxes of hook length `c`. -/
theorem not_exists_isRimHook_iff_forall_hookLength_ne (μ : YoungDiagram) (c : ℕ) :
    (¬ ∃ ν, μ.IsRimHook ν ∧ μ.card - ν.card = c) ↔ ∀ x ∈ μ, μ.hookLength x ≠ c := by
  have heq := cellsHookLengthEquivIsRimHookSub μ c
  exact ⟨fun hno x hx hlen ↦ hno ⟨(heq ⟨x, hx, hlen⟩).1, (heq ⟨x, hx, hlen⟩).2⟩,
    fun hno ⟨ν, hrim, hsub⟩ ↦ let x := heq.symm ⟨ν, hrim, hsub⟩; hno x.1 x.2.1 x.2.2⟩
/-- `μ` has no rim hooks of length `c` iff `μ.IsCore c` holds. -/
theorem not_exists_isRimHook_iff_isCore (μ : YoungDiagram) (c : ℕ) :
    (¬ ∃ ν, μ.IsRimHook ν ∧ μ.card - ν.card = c) ↔ μ.IsCore c := by
  rw [not_exists_isRimHook_iff_forall_hookLength_ne μ c]
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · exact ⟨fun _ ↦ μ.isCore_zero, fun _ _ _ ↦ (μ.hookLength_pos _).ne'⟩
  · rw [μ.isCore_iff_intBetaNumber_sub_mem hc]
    refine ⟨fun hno i ↦ ?_, fun hstep ⟨i, j⟩ hij hlen ↦
      (μ.exists_mem_and_hookLength_eq_iff i hc).mp ⟨j, hij, hlen⟩ (hstep i)⟩
    by_contra hnot
    obtain ⟨j, hij, hlen⟩ := (μ.exists_mem_and_hookLength_eq_iff i hc).mpr hnot
    exact hno (i, j) hij hlen

/-! ### $c$-abacus multigraph, runner arrival words, charge invariance, cores, and quotients -/

/-- The **$c$-abacus SE multigraph** $M_c(\mu)$ on vertex set `ZMod c` and edge set
`BoundaryEdge μ`. -/
def abacusGraph (c : ℕ) (μ : YoungDiagram) : SEMultigraph (ZMod c) (BoundaryEdge μ) :=
  ⟨⟨fun e ↦ (((e.srcPt.1 : ℤ) - (e.srcPt.2 : ℤ) : ℤ) : ZMod c),
    fun e ↦ (((e.tgtPt.1 : ℤ) - (e.tgtPt.2 : ℤ) : ℤ) : ZMod c)⟩, BoundaryEdge.dir⟩
@[simp, grind =] theorem abacusGraph_src (c : ℕ) {μ : YoungDiagram} (e : BoundaryEdge μ) :
    (abacusGraph c μ).src e = (((e.srcPt.1 : ℤ) - (e.srcPt.2 : ℤ) : ℤ) : ZMod c) := rfl
@[simp, grind =] theorem abacusGraph_tgt (c : ℕ) {μ : YoungDiagram} (e : BoundaryEdge μ) :
    (abacusGraph c μ).tgt e = (boundaryEdgeIndex e : ZMod c) := rfl
@[simp, grind =] theorem abacusGraph_dir (c : ℕ) {μ : YoungDiagram} (e : BoundaryEdge μ) :
    (abacusGraph c μ).dir e = e.dir := rfl
/-- Canonical quotient homomorphism $q_c : b(\mu) \to M_c(\mu)$ of SE directed multigraphs. -/
def abacusHom (c : ℕ) (μ : YoungDiagram) : (boundaryGraph μ).Hom (abacusGraph c μ) :=
  ⟨fun v ↦ (((v.1.1 : ℤ) - (v.1.2 : ℤ) : ℤ) : ZMod c), id, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp, grind =] theorem abacusHom_toVert (c : ℕ) (μ : YoungDiagram) (v : BoundaryVert μ) :
    (abacusHom c μ).toVert v = (((v.1.1 : ℤ) - (v.1.2 : ℤ) : ℤ) : ZMod c) := rfl
@[simp, grind =] theorem abacusHom_toEdge (c : ℕ) (μ : YoungDiagram) :
    (abacusHom c μ).toEdge = id := rfl
theorem bijective_abacusHom_toEdge (c : ℕ) (μ : YoungDiagram) :
    Function.Bijective (abacusHom c μ).toEdge := Function.bijective_id
/-- Canonical $\mathbb{Z}$-indexed arrival word on runner `r : ZMod c` of the $c$-abacus of `μ`. -/
noncomputable def abacusRunnerSeq (c : ℕ) (μ : YoungDiagram) (r : ZMod c) : ℤ → SEDir :=
  fun q ↦ boundarySeq μ ((c : ℤ) * q - ((-r).val : ℤ))
theorem abacusRunnerSeq_def (c : ℕ) (μ : YoungDiagram) (r : ZMod c) :
    abacusRunnerSeq c μ r = fun q ↦ boundarySeq μ ((c : ℤ) * q - ((-r).val : ℤ)) := rfl
@[simp, grind =] theorem abacusRunnerSeq_apply (c : ℕ) (μ : YoungDiagram) (r : ZMod c) (q : ℤ) :
    abacusRunnerSeq c μ r q = boundarySeq μ ((c : ℤ) * q - ((-r).val : ℤ)) := rfl
/-- For `0 < c`, `q ↦ c * q - (-r).val` is an order isomorphism onto the arrival index set at `r`
in the $c$-abacus tour of `μ`. -/
noncomputable def abacusRunnerOrderIso {c : ℕ} (hc : 0 < c) (μ : YoungDiagram) (r : ZMod c) :
    ℤ ≃o (abacusGraph c μ).arrivalIndexSet ((abacusHom c μ).toEdge ∘ (boundaryTour μ)) r where
  toFun q := ⟨(c : ℤ) * q - ((-r).val : ℤ), by
    have : NeZero c := ⟨hc.ne'⟩
    simp only [Function.comp_apply, abacusHom_toEdge, id_eq, abacusGraph_tgt,
      boundaryEdgeIndex_boundaryTour]
    push_cast; rw [ZMod.natCast_self, zero_mul, zero_sub, ZMod.natCast_zmod_val, neg_neg]⟩
  invFun j := (j.1 + ((-r).val : ℤ)) / (c : ℤ)
  left_inv q := by dsimp only; rw [sub_add_cancel, Int.mul_ediv_cancel_left _ (by omega)]
  right_inv j := by
    have : NeZero c := ⟨hc.ne'⟩
    have hj : (j.1 : ZMod c) = r := by simpa [abacusHom_toEdge, abacusGraph_tgt] using j.2
    have h0 : (((j.1 + ((-r).val : ℤ)) : ℤ) : ZMod c) = 0 := by
      push_cast; rw [hj, ZMod.natCast_zmod_val, add_neg_cancel]
    have := Int.ediv_mul_cancel ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0)
    ext; dsimp only; linarith
  map_rel_iff' {q₁ q₂} := by
    change (c : ℤ) * q₁ - ((-r).val : ℤ) ≤ (c : ℤ) * q₂ - ((-r).val : ℤ) ↔ q₁ ≤ q₂
    exact ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩
theorem abacusRunnerOrderIso_nonpos_iff {c : ℕ} (hc : 0 < c) (μ : YoungDiagram) (r : ZMod c)
    (q : ℤ) : (abacusRunnerOrderIso hc μ r q).1 ≤ 0 ↔ q ≤ 0 := by
  have : NeZero c := ⟨hc.ne'⟩; have : ((-r).val : ℤ) < (c : ℤ) := Nat.cast_lt.mpr (-r).val_lt
  change (c : ℤ) * q - ((-r).val : ℤ) ≤ 0 ↔ q ≤ 0
  exact ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩
@[grind =] theorem arrivalWordSeq_comp_abacusRunnerOrderIso {c : ℕ} (hc : 0 < c)
    (μ : YoungDiagram) (r : ZMod c) :
    (abacusGraph c μ).arrivalWordSeq ((abacusHom c μ).toEdge ∘ (boundaryTour μ)) r ∘
      abacusRunnerOrderIso hc μ r = abacusRunnerSeq c μ r := rfl
theorem invCount_abacusRunnerSeq {c : ℕ} (hc : 0 < c) (μ : YoungDiagram) (r : ZMod c) :
    SEDir.invCount (abacusRunnerSeq c μ r) =
      SEDir.invCount
        ((abacusGraph c μ).arrivalWordSeq ((abacusHom c μ).toEdge ∘ (boundaryTour μ)) r) := by
  rw [← arrivalWordSeq_comp_abacusRunnerOrderIso hc μ r, SEDir.invCount_comp_orderIso]
private theorem isEventuallySE_runner {c : ℕ} (hc : 0 < c) {D : ℤ → SEDir}
    (hD : SEDir.IsEventuallySE D) (r : ZMod c) :
    SEDir.IsEventuallySE (fun q ↦ D ((c : ℤ) * q - ((-r).val : ℤ))) := by
  have : NeZero c := ⟨hc.ne'⟩; have : ((-r).val : ℤ) < (c : ℤ) := Nat.cast_lt.mpr (-r).val_lt
  obtain ⟨M, hM⟩ := hD; refine ⟨M + 1, fun m hm ↦ ⟨?_, ?_⟩⟩ <;> dsimp only
  · have hneg : (c : ℤ) * (-(m : ℤ)) - ((-r).val : ℤ) ≤ -(M : ℤ) := by nlinarith
    rw [← show -((-((c : ℤ) * (-(m : ℤ)) - ((-r).val : ℤ))).toNat : ℤ) =
      (c : ℤ) * (-(m : ℤ)) - ((-r).val : ℤ) by omega]; exact (hM _ (by omega)).1
  · have hpos : (M : ℤ) ≤ (c : ℤ) * (m : ℤ) - ((-r).val : ℤ) := by nlinarith
    rw [← show (((c : ℤ) * (m : ℤ) - ((-r).val : ℤ)).toNat : ℤ) =
      (c : ℤ) * (m : ℤ) - ((-r).val : ℤ) by omega]; exact (hM _ (by omega)).2
/-- For `0 < c`, every runner arrival sequence `μ.abacusRunnerSeq c r` is eventually south-east. -/
theorem isEventuallySE_abacusRunnerSeq {c : ℕ} (hc : 0 < c) (μ : YoungDiagram) (r : ZMod c) :
    SEDir.IsEventuallySE (abacusRunnerSeq c μ r) :=
  isEventuallySE_runner hc (isEventuallySE_boundarySeq μ) r
private def finEquivZMod {c : ℕ} (hc : 0 < c) : Fin c ≃ ZMod c :=
  ⟨fun i ↦ (i.1 : ZMod c), fun r ↦ ⟨r.val, by have : NeZero c := ⟨hc.ne'⟩; exact r.val_lt⟩,
    fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.2),
    fun r ↦ by have : NeZero c := ⟨hc.ne'⟩; exact ZMod.natCast_zmod_val r⟩
@[simp] private theorem finEquivZMod_apply {c : ℕ} (hc : 0 < c) (i : Fin c) :
    finEquivZMod hc i = (i.1 : ZMod c) := rfl
private def sigmaSubtypeProdEquiv {α β : Type*} (P : α → β → Prop) :
    ((a : α) × {b : β // P a b}) ≃ {p : α × β // P p.1 p.2} :=
  ⟨fun x ↦ ⟨(x.1, x.2.1), x.2.2⟩, fun p ↦ ⟨p.1.1, p.1.2, p.2⟩,
    fun ⟨_, _, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
private def zmodSigmaRunnerEquiv {c : ℕ} (hc : 0 < c) : (ZMod c × ℤ) ≃ ℤ where
  toFun rq := (c : ℤ) * rq.2 - ((-rq.1).val : ℤ)
  invFun j := ((j : ZMod c), (j + ((-(j : ZMod c)).val : ℤ)) / (c : ℤ))
  left_inv := fun ⟨r, q⟩ ↦ by
    have : NeZero c := ⟨hc.ne'⟩
    have hres : ((((c : ℤ) * q - ((-r).val : ℤ)) : ℤ) : ZMod c) = r := by
      push_cast; rw [ZMod.natCast_self, zero_mul, zero_sub, ZMod.natCast_zmod_val, neg_neg]
    refine Prod.ext hres ?_; dsimp only
    rw [hres, sub_add_cancel, Int.mul_ediv_cancel_left _ (by omega)]
  right_inv j := by
    have : NeZero c := ⟨hc.ne'⟩; dsimp only
    have h0 : (((j + ((-(j : ZMod c)).val : ℤ)) : ℤ) : ZMod c) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val, add_neg_cancel]
    have := Int.ediv_mul_cancel ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0); linarith
/-- For `[NeZero c]`, the number of boxes in `μ` with hook length divisible by `c` equals the sum
over `r : ZMod c` of the inversion counts of the arrival words in `μ.abacusGraph c`. -/
theorem card_cells_dvd_hookLength_eq_sum_zmod {c : ℕ} [NeZero c] (μ : YoungDiagram) :
    ({x ∈ μ.cells | c ∣ μ.hookLength x}).card =
      ∑ r : ZMod c, SEDir.invCount
        ((abacusGraph c μ).arrivalWordSeq ((abacusHom c μ).toEdge ∘ (boundaryTour μ)) r) := by
  classical
  have hc : 0 < c := NeZero.pos c; simp_rw [← invCount_abacusRunnerSeq hc μ]
  have := fun r : ZMod c ↦ (isEventuallySE_abacusRunnerSeq hc μ r).finite_inversions
  let _ : ∀ r : ZMod c, Fintype (SEDir.InversionSet (abacusRunnerSeq c μ r)) :=
    fun _ ↦ Fintype.ofFinite _
  rw [show ∑ r : ZMod c, SEDir.invCount (abacusRunnerSeq c μ r) =
      Fintype.card ((r : ZMod c) × SEDir.InversionSet (abacusRunnerSeq c μ r)) by
    rw [Fintype.card_sigma]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [SEDir.invCount_def, Nat.card_eq_fintype_card],
    ← Fintype.card_coe]
  let e := zmodSigmaRunnerEquiv hc
  have hdvd_iff : ∀ x : μ.cells, c ∣ μ.hookLength x.1 ↔
      (footIndex μ x.1.1 x.1.2 : ZMod c) = (handIndex μ x.1.1 x.1.2 : ZMod c) := fun x ↦ by
    rw [← Int.ofNat_dvd, ← handIndex_sub_footIndex ((mem_cells _).mp x.2),
      ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero, eq_comm]
  have hlt_iff : ∀ (r : ZMod c) (q₁ q₂ : ℤ), q₁ < q₂ ↔ e (r, q₁) < e (r, q₂) := fun r _ _ ↦
    (abacusRunnerOrderIso hc μ r).lt_iff_lt.symm
  let e1 : {x ∈ μ.cells | c ∣ μ.hookLength x} ≃
      {p : SEDir.InversionSet (boundarySeq μ) // (p.1.1 : ZMod c) = (p.1.2 : ZMod c)} :=
    (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_filter).trans <|
      ({ toFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩, invFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩,
         left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :
        _ ≃ {x : μ.cells // c ∣ μ.hookLength x.1}).trans <|
        (cellsEquivBoundaryInversions μ).subtypeEquiv hdvd_iff
  let e2 : ((r : ZMod c) × SEDir.InversionSet (abacusRunnerSeq c μ r)) ≃
      {p : SEDir.InversionSet (boundarySeq μ) // (p.1.1 : ZMod c) = (p.1.2 : ZMod c)} :=
    (sigmaSubtypeProdEquiv _).trans
      { toFun := fun ⟨⟨r, q₁, q₂⟩, hlt, hE, hS⟩ ↦
          ⟨⟨(e (r, q₁), e (r, q₂)), (hlt_iff r q₁ q₂).mp hlt, hE, hS⟩,
            (congrArg Prod.fst (e.symm_apply_apply (r, q₁))).trans
              (congrArg Prod.fst (e.symm_apply_apply (r, q₂))).symm⟩
        invFun := fun ⟨⟨⟨i, j⟩, hij, hiE, hjS⟩, hres⟩ ↦
          ⟨((i : ZMod c), (e.symm i).2, (e.symm j).2), by
            have hi : e ((i : ZMod c), (e.symm i).2) = i := e.apply_symm_apply i
            have hj : e ((i : ZMod c), (e.symm j).2) = j := hres ▸ e.apply_symm_apply j
            refine ⟨(hlt_iff _ _ _).mpr (by rw [hi, hj]; exact hij), ?_, ?_⟩
            · change boundarySeq μ (e ((i : ZMod c), (e.symm i).2)) = .east; rwa [hi]
            · change boundarySeq μ (e ((i : ZMod c), (e.symm j).2)) = .south; rwa [hj]⟩
        left_inv := fun ⟨⟨r, q₁, q₂⟩, _⟩ ↦ by
          dsimp only; have s1 := e.symm_apply_apply (r, q₁); have s2 := e.symm_apply_apply (r, q₂)
          have hr : ((e (r, q₁) : ℤ) : ZMod c) = r := congrArg Prod.fst s1
          have hq1 : (e.symm (e (r, q₁))).2 = q₁ := congrArg Prod.snd s1
          have hq2 : (e.symm (e (r, q₂))).2 = q₂ := congrArg Prod.snd s2
          exact Subtype.ext (Prod.ext hr (Prod.ext hq1 hq2))
        right_inv := fun ⟨⟨⟨i, j⟩, _⟩, hres⟩ ↦ Subtype.ext <| Subtype.ext <| Prod.ext
          (e.apply_symm_apply i) <| by
            dsimp only
            have hj : e ((j : ZMod c), (e.symm j).2) = j := e.apply_symm_apply j
            rwa [← hres] at hj }
  exact Fintype.card_congr (e1.trans e2.symm)
/-- For `0 < c`, the number of boxes in `μ` with hook length divisible by `c` equals the `Fin c`
sum of arrival-word inversion counts in `μ.abacusGraph c`. -/
theorem card_cells_dvd_hookLength_eq_sum_fin {c : ℕ} (hc : 0 < c) (μ : YoungDiagram) :
    ({x ∈ μ.cells | c ∣ μ.hookLength x}).card =
      ∑ r : Fin c, SEDir.invCount
        ((abacusGraph c μ).arrivalWordSeq
          ((abacusHom c μ).toEdge ∘ (boundaryTour μ)) (r.1 : ZMod c)) := by
  have : NeZero c := ⟨hc.ne'⟩; rw [card_cells_dvd_hookLength_eq_sum_zmod μ]
  exact (Equiv.sum_comp (finEquivZMod hc) _).symm
/-- Relation $\mu \sim_c \nu$ stating that `μ` and `ν` have equal runner charges on `ZMod c`. -/
def SameAbacusCharge (c : ℕ) (μ ν : YoungDiagram) : Prop :=
  ∀ r : ZMod c, SEDir.charge (abacusRunnerSeq c μ r) = SEDir.charge (abacusRunnerSeq c ν r)
theorem sameAbacusCharge_def (c : ℕ) (μ ν : YoungDiagram) : SameAbacusCharge c μ ν ↔
    ∀ r : ZMod c, SEDir.charge (abacusRunnerSeq c μ r) = SEDir.charge (abacusRunnerSeq c ν r) :=
  Iff.rfl
@[simp, grind =] theorem sameAbacusCharge_iff {c : ℕ} {μ ν : YoungDiagram} :
    SameAbacusCharge c μ ν ↔
      ∀ r : ZMod c, SEDir.charge (abacusRunnerSeq c μ r) = SEDir.charge (abacusRunnerSeq c ν r) :=
  Iff.rfl
@[refl] theorem SameAbacusCharge.refl (c : ℕ) (μ : YoungDiagram) :
    SameAbacusCharge c μ μ := fun _ ↦ rfl
theorem SameAbacusCharge.symm {c : ℕ} {μ ν : YoungDiagram} (h : SameAbacusCharge c μ ν) :
    SameAbacusCharge c ν μ := fun r ↦ (h r).symm
theorem SameAbacusCharge.trans {c : ℕ} {μ ν ξ : YoungDiagram} (h₁ : SameAbacusCharge c μ ν)
    (h₂ : SameAbacusCharge c ν ξ) : SameAbacusCharge c μ ξ := fun r ↦ (h₁ r).trans (h₂ r)
private theorem abacusRunnerSeq_eq_boundarySeq_pCoreQuotientEquiv {c : ℕ} (hc : 1 ≤ c)
    (μ : YoungDiagram) (r : Fin c) :
    abacusRunnerSeq c μ (r.1 : ZMod c) =
      fun q ↦ boundarySeq ((pCoreQuotientEquiv c hc μ).2 r)
        (q - (μ.pAbacusCharge c hc r + if r.1 = 0 then 0 else 1)) := by
  have : NeZero c := ⟨by omega⟩; funext q; apply SEDir.eq_iff_eq_south.mpr
  have hval : ((-(r.1 : ZMod c)).val : ℤ) = if r.1 = 0 then 0 else (c : ℤ) - (r.1 : ℤ) := by
    rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
    · simp [hr0]
    · rw [ite_eq_right hrpos.ne', show (-(r.1 : ZMod c)) = ((c - r.1 : ℕ) : ZMod c) by
        rw [Nat.cast_sub r.2.le, ZMod.natCast_self, zero_sub],
        ZMod.val_natCast_of_lt (by omega), Nat.cast_sub r.2.le]
  rw [abacusRunnerSeq_apply, boundarySeq_eq_south_iff, boundarySeq_eq_south_iff,
    show (c : ℤ) * q - ((-(r.1 : ZMod c)).val : ℤ) =
      (c : ℤ) * (q - if r.1 = 0 then 0 else 1) + (r.1 : ℤ) by
      rw [hval]; split_ifs with hr0
      · simp [hr0]
      · ring,
    Set.mem_range, ← mem_abacusRunner_iff,
    abacusRunner_eq_shiftedBetaSet_pCoreQuotientEquiv c hc μ r, mem_shiftedBetaSet_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, by omega⟩, fun ⟨i, hi⟩ ↦ ⟨i, by omega⟩⟩
private theorem charge_abacusRunnerSeq_eq_neg_pAbacusCharge {c : ℕ} (hc : 1 ≤ c)
    (μ : YoungDiagram) (r : Fin c) :
    SEDir.charge (abacusRunnerSeq c μ (r.1 : ZMod c)) =
      -(μ.pAbacusCharge c hc r + if r.1 = 0 then 0 else 1) := by
  rw [abacusRunnerSeq_eq_boundarySeq_pCoreQuotientEquiv hc μ r,
    (isEventuallySE_boundarySeq ((pCoreQuotientEquiv c hc μ).2 r)).charge_sub_shift,
    charge_boundarySeq, zero_sub]
/-- Total **$c$-core** of `μ`, equal to `(pCoreQuotientEquiv c hc μ).1.1` for `1 ≤ c` and `μ`
when `c = 0`. -/
noncomputable def cCore (c : ℕ) (μ : YoungDiagram) : YoungDiagram :=
  if hc : 1 ≤ c then (pCoreQuotientEquiv c hc μ).1.1 else μ
theorem cCore_def (c : ℕ) (μ : YoungDiagram) :
    cCore c μ = if hc : 1 ≤ c then (pCoreQuotientEquiv c hc μ).1.1 else μ := rfl
theorem cCore_of_one_le {c : ℕ} (hc : 1 ≤ c) (μ : YoungDiagram) :
    cCore c μ = (pCoreQuotientEquiv c hc μ).1.1 := dite_eq_left hc
@[simp, grind =] theorem cCore_zero (μ : YoungDiagram) : cCore 0 μ = μ := dite_eq_right (by decide)
theorem isCore_cCore (c : ℕ) (μ : YoungDiagram) : (cCore c μ).IsCore c := by
  by_cases hc : 1 ≤ c
  · rw [cCore_of_one_le hc]; exact (pCoreQuotientEquiv c hc μ).1.2
  · obtain rfl : c = 0 := by omega
    rw [cCore_zero]; exact μ.isCore_zero
/-- If `μ` is already a $c$-core, then `μ.cCore c = μ`. -/
theorem cCore_eq_self_of_isCore {c : ℕ} {μ : YoungDiagram} (hμ : μ.IsCore c) :
    cCore c μ = μ := by
  by_cases hc : 1 ≤ c
  · rw [cCore_of_one_le hc]
    exact (shiftedBetaSet_inj.mp <| by
      rw [← Abacus.interleaveRunners_abacusRunner hc, ← Abacus.interleaveRunners_abacusRunner hc]
      exact congrArg (Abacus.interleaveRunners c) <| funext fun r ↦
        (abacusRunner_pCoreQuotientEquiv_fst_eq_shiftedBetaSet_bot c hc μ r).trans
          (abacusRunner_eq_shiftedBetaSet_bot_of_isCore c hc hμ r).symm).2
  · obtain rfl : c = 0 := by omega
    exact cCore_zero μ
@[simp, grind =] theorem cCore_cCore (c : ℕ) (μ : YoungDiagram) :
    cCore c (cCore c μ) = cCore c μ := cCore_eq_self_of_isCore (isCore_cCore c μ)
private theorem sameAbacusCharge_cCore {c : ℕ} (hc : 0 < c) (μ : YoungDiagram) :
    SameAbacusCharge c μ (cCore c μ) := fun r ↦ by
  obtain ⟨i, rfl⟩ := (finEquivZMod hc).surjective r
  rw [finEquivZMod_apply, charge_abacusRunnerSeq_eq_neg_pAbacusCharge hc,
    charge_abacusRunnerSeq_eq_neg_pAbacusCharge hc, cCore_of_one_le hc,
    (shiftedBetaSet_inj.mp
      ((abacusRunner_pCoreQuotientEquiv_fst_eq_shiftedBetaSet_bot c hc μ i).symm.trans
        (abacusRunner_eq_shiftedBetaSet_bot_of_isCore c hc (pCoreQuotientEquiv c hc μ).1.2 i))).1]
private theorem eq_of_isCore_of_sameAbacusCharge {c : ℕ} (hc : 0 < c) {μ₁ μ₂ : YoungDiagram}
    (h₁ : μ₁.IsCore c) (h₂ : μ₂.IsCore c) (hch : SameAbacusCharge c μ₁ μ₂) : μ₁ = μ₂ :=
  (shiftedBetaSet_inj.mp <| by
    rw [← Abacus.interleaveRunners_abacusRunner hc, ← Abacus.interleaveRunners_abacusRunner hc]
    exact congrArg (Abacus.interleaveRunners c) <| funext fun r ↦ by
      have hr := hch (r.1 : ZMod c)
      rw [charge_abacusRunnerSeq_eq_neg_pAbacusCharge hc,
        charge_abacusRunnerSeq_eq_neg_pAbacusCharge hc] at hr
      rw [abacusRunner_eq_shiftedBetaSet_bot_of_isCore c hc h₁ r,
        abacusRunner_eq_shiftedBetaSet_bot_of_isCore c hc h₂ r,
        show μ₁.pAbacusCharge c hc r = μ₂.pAbacusCharge c hc r by omega]).2
/-- For `0 < c`, $\mu \sim_c \nu$ (`SameAbacusCharge`) holds iff `μ.cCore c = ν.cCore c`. -/
theorem sameAbacusCharge_iff_cCore_eq {c : ℕ} (hc : 0 < c) {μ ν : YoungDiagram} :
    SameAbacusCharge c μ ν ↔ cCore c μ = cCore c ν :=
  ⟨fun h ↦ eq_of_isCore_of_sameAbacusCharge hc (isCore_cCore c μ) (isCore_cCore c ν)
      ((sameAbacusCharge_cCore hc μ).symm.trans (h.trans (sameAbacusCharge_cCore hc ν))),
    fun heq ↦ (sameAbacusCharge_cCore hc μ).trans (heq ▸ (sameAbacusCharge_cCore hc ν).symm)⟩
/-- East-count core-preservation criterion: for `0 < c` and `(c : ℤ) ∣ m`, if on each residue
class `r : ZMod c` the boundary sequences of `lam` and `μ` agree above `m` and have equal counts of
east entries at or below `m`, then `lam.cCore c = μ.cCore c`. -/
theorem cCore_eq_of_card_east_le_eq_of_eq_gt {c : ℕ} (hc : 0 < c) {lam μ : YoungDiagram}
    {m : ℤ} (hm : (c : ℤ) ∣ m)
    (hgt : ∀ r : ZMod c, ∀ j : ℤ, m < j → (j : ZMod c) = r → boundarySeq lam j = boundarySeq μ j)
    (heast : ∀ r : ZMod c,
      Nat.card {j : ℤ // boundarySeq lam j = .east ∧ j ≤ m ∧ (j : ZMod c) = r} =
        Nat.card {j : ℤ // boundarySeq μ j = .east ∧ j ≤ m ∧ (j : ZMod c) = r}) :
    cCore c lam = cCore c μ := by
  have : NeZero c := ⟨hc.ne'⟩; obtain ⟨k, rfl⟩ := hm
  rw [← sameAbacusCharge_iff_cCore_eq hc]; intro r
  have hlt_val : ((-r).val : ℤ) < (c : ℤ) := Nat.cast_lt.mpr (-r).val_lt
  have hle_iff : ∀ q : ℤ, (c : ℤ) * q - ((-r).val : ℤ) ≤ (c : ℤ) * k ↔ q ≤ k :=
    fun _ ↦ ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩
  rw [(isEventuallySE_abacusRunnerSeq hc lam r).charge_eq_kCharge k,
    (isEventuallySE_abacusRunnerSeq hc μ r).charge_eq_kCharge k,
    SEDir.kCharge_def, SEDir.kCharge_def]
  let e := zmodSigmaRunnerEquiv hc
  have he_eq : ∀ ν : YoungDiagram,
      Nat.card {q : ℤ // abacusRunnerSeq c ν r q = .east ∧ q ≤ k} =
        Nat.card {j : ℤ // boundarySeq ν j = .east ∧ j ≤ (c : ℤ) * k ∧ (j : ZMod c) = r} :=
    fun ν ↦ Nat.card_congr
      { toFun := fun ⟨q, hE, hq⟩ ↦ ⟨e (r, q), hE, (hle_iff q).mpr hq,
          congrArg Prod.fst (e.symm_apply_apply (r, q))⟩
        invFun := fun ⟨j, hE, hj, hr⟩ ↦ ⟨(e.symm j).2, by
            have hinv : e (r, (e.symm j).2) = j := by rw [← hr]; exact e.apply_symm_apply j
            change boundarySeq ν (e (r, (e.symm j).2)) = .east; rwa [hinv],
          (hle_iff _).mp <| by
            have hinv : e (r, (e.symm j).2) = j := by rw [← hr]; exact e.apply_symm_apply j
            change e (r, (e.symm j).2) ≤ (c : ℤ) * k; rwa [hinv]⟩
        left_inv := fun ⟨q, _, _⟩ ↦ Subtype.ext (congrArg Prod.snd (e.symm_apply_apply (r, q)))
        right_inv := fun ⟨j, _, _, hr⟩ ↦ Subtype.ext <| by
          dsimp only; rw [← hr]; exact e.apply_symm_apply j }
  rw [he_eq lam, he_eq μ, heast r,
    Nat.card_congr (Equiv.subtypeEquivRight
      (p := fun q ↦ abacusRunnerSeq c lam r q = .south ∧ k < q)
      (q := fun q ↦ abacusRunnerSeq c μ r q = .south ∧ k < q) fun q ↦ and_congr_left fun _ ↦ by
      have hm_lt : (c : ℤ) * k < (c : ℤ) * q - ((-r).val : ℤ) := by nlinarith
      have hjr : (((c : ℤ) * q - ((-r).val : ℤ) : ℤ) : ZMod c) = r := by
        push_cast; rw [ZMod.natCast_self, zero_mul, zero_sub, ZMod.natCast_zmod_val, neg_neg]
      rw [abacusRunnerSeq_apply, abacusRunnerSeq_apply, hgt r _ hm_lt hjr])]
/-- Permutation core-preservation criterion: for `0 < c` and `(c : ℤ) ∣ m`, if on each residue
class `r : ZMod c` the arrival words of `lam` and `μ` agree strictly above `m` and are permutations
of one another at or below `m`, then `lam.cCore c = μ.cCore c`. -/
theorem cCore_eq_of_perm_le_of_eq_gt {c : ℕ} (hc : 0 < c) {lam μ : YoungDiagram}
    {m : ℤ} (hm : (c : ℤ) ∣ m)
    (hgt : ∀ r : ZMod c, ∀ j : ℤ, m < j → (j : ZMod c) = r → boundarySeq lam j = boundarySeq μ j)
    (hperm : ∀ r : ZMod c,
      ∃ σ : {j : ℤ // j ≤ m ∧ (j : ZMod c) = r} ≃ {j : ℤ // j ≤ m ∧ (j : ZMod c) = r},
        ∀ x, boundarySeq lam (σ x).1 = boundarySeq μ x.1) :
    cCore c lam = cCore c μ := by
  refine cCore_eq_of_card_east_le_eq_of_eq_gt hc hm hgt fun r ↦ ?_
  obtain ⟨σ, hσ⟩ := hperm r; symm
  let pack : ∀ ν : YoungDiagram, {j : ℤ // boundarySeq ν j = .east ∧ j ≤ m ∧ (j : ZMod c) = r} ≃
      {x : {j : ℤ // j ≤ m ∧ (j : ZMod c) = r} // boundarySeq ν x.1 = .east} := fun _ ↦
    ⟨fun ⟨j, hE, hm', hr'⟩ ↦ ⟨⟨j, hm', hr'⟩, hE⟩, fun ⟨⟨j, hm', hr'⟩, hE⟩ ↦ ⟨j, hE, hm', hr'⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact Nat.card_congr <|
    (pack μ).trans <| (σ.subtypeEquiv fun x ↦ by rw [hσ x]).trans (pack lam).symm
private theorem range_intBetaNumber_removeRimHook {μ : YoungDiagram} {row col : ℕ}
    (hx : (row, col) ∈ μ) :
    Set.range (μ.removeRimHook (row, col)).intBetaNumber =
      insert (footIndex μ row col) (Set.range μ.intBetaNumber \ {handIndex μ row col}) := by
  rw [handIndex_eq_intBetaNumber]; have hx_col : row < μ.colLen col := mem_iff_lt_colLen.mp hx
  set b := μ.colLen col - 1
  have hval : ∀ k : ℕ, (μ.removeRimHook (row, col)).intBetaNumber k =
      if k < row then μ.intBetaNumber k else if k < b then μ.intBetaNumber (k + 1)
      else if k = b then footIndex μ row col else μ.intBetaNumber k := fun k ↦ by
    rw [intBetaNumber_apply, rowLen_removeRimHook hx, removeRimHookRowLen_def]; dsimp only
    rcases lt_or_ge k row with hkr | hrk
    · rw [ite_eq_left hkr, ite_eq_left hkr, intBetaNumber_apply]
    · rw [ite_eq_right (not_lt.mpr hrk), ite_eq_right (not_lt.mpr hrk)]
      rcases lt_trichotomy k b with hkb | rfl | hbk
      · rw [ite_eq_left (by omega : k + 1 < μ.colLen col), ite_eq_left hkb, intBetaNumber_apply]
        have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : k + 1 < μ.colLen col))
        omega
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (lt_irrefl _),
          ite_eq_left rfl, footIndex_apply]; omega
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (not_lt.mpr hbk.le),
          ite_eq_right hbk.ne', intBetaNumber_apply]
  ext z; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, ?_⟩
  · subst hk; rw [hval k]; split_ifs
    · exact Or.inr ⟨⟨k, rfl⟩, fun h ↦ (by omega : k ≠ row) (μ.strictAnti_intBetaNumber.injective h)⟩
    · exact Or.inr ⟨⟨k + 1, rfl⟩,
        fun h ↦ (by omega : k + 1 ≠ row) (μ.strictAnti_intBetaNumber.injective h)⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨k, rfl⟩, fun h ↦ (by omega : k ≠ row) (μ.strictAnti_intBetaNumber.injective h)⟩
  · rintro (rfl | ⟨⟨m, rfl⟩, hne⟩)
    · exact ⟨b, by
        rw [hval b, ite_eq_right (by omega), ite_eq_right (lt_irrefl _), ite_eq_left rfl]⟩
    · rcases lt_or_gt_of_ne (fun h : m = row ↦ hne (congrArg μ.intBetaNumber h)) with hlt | hgt
      · exact ⟨m, by rw [hval m, ite_eq_left hlt]⟩
      · rcases le_or_gt m b with hmb | hbm
        · exact ⟨m - 1, by rw [hval (m - 1), ite_eq_right (by omega), ite_eq_left (by omega),
            Nat.sub_add_cancel (by omega)]⟩
        · exact ⟨m, by rw [hval m, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega)]⟩
private theorem boundarySeq_removeRimHook {μ : YoungDiagram} {row col : ℕ}
    (hx : (row, col) ∈ μ) (i : ℤ) :
    boundarySeq (μ.removeRimHook (row, col)) i =
      if i = footIndex μ row col then .south
      else if i = handIndex μ row col then .east else boundarySeq μ i := by
  split_ifs with hf hh
  · subst hf; rw [boundarySeq_eq_south_iff, range_intBetaNumber_removeRimHook hx]
    exact Set.mem_insert _ _
  · subst hh; rw [boundarySeq_eq_east_iff, range_intBetaNumber_removeRimHook hx]
    rintro (hfh | ⟨_, hne⟩)
    · exact hf hfh
    · exact hne rfl
  · apply SEDir.eq_iff_eq_south.mpr
    rw [boundarySeq_eq_south_iff, boundarySeq_eq_south_iff, range_intBetaNumber_removeRimHook hx]
    exact ⟨fun h ↦ h.elim (fun h ↦ absurd h hf) And.left, fun h ↦ Or.inr ⟨h, hh⟩⟩
/-- Removing a rim hook of length `c` from `μ` preserves all $c$-abacus runner charges. -/
theorem sameAbacusCharge_of_isRimHook {c : ℕ} {μ μ' : YoungDiagram}
    (h : μ.IsRimHook μ') (hlen : μ.card - μ'.card = c) : SameAbacusCharge c μ μ' := by
  have hc : 0 < c := by have := h.card_lt; omega
  rw [sameAbacusCharge_iff_cCore_eq hc]
  set cell := rimHookTopLeftCell h; let row := cell.1.1; let col := cell.1.2
  have hx : (row, col) ∈ μ := (mem_cells _).mp cell.2
  have hrem : μ' = μ.removeRimHook (row, col) := (removeRimHook_rimHookTopLeftCell h).symm
  have hhook : μ.hookLength (row, col) = c := by
    have := card_removeRimHook_add_hookLength hx; rw [← hrem] at this; omega
  set f := footIndex μ row col
  have hhand : handIndex μ row col = f + (c : ℤ) := by
    have := handIndex_sub_footIndex hx; rw [hhook] at this; omega
  let m : ℤ := (c : ℤ) * (f.natAbs + 2)
  have hfm : f + (c : ℤ) ≤ m := by nlinarith [Int.le_natAbs (a := f)]
  have hres_h : (((f + (c : ℤ)) : ℤ) : ZMod c) = (f : ZMod c) := by
    push_cast; rw [ZMod.natCast_self, add_zero]
  refine cCore_eq_of_perm_le_of_eq_gt hc ⟨f.natAbs + 2, rfl⟩ (fun _ j hj _ ↦ ?_) (fun r ↦ ?_)
  · rw [hrem, boundarySeq_removeRimHook hx, ite_eq_right (by omega),
      ite_eq_right (by rw [hhand]; omega)]
  · by_cases hr : r = (f : ZMod c)
    · subst hr
      refine ⟨(Equiv.swap f (f + (c : ℤ))).subtypeEquiv fun j ↦ ?_, fun x ↦ ?_⟩
      · rcases eq_or_ne j f with rfl | h1
        · rw [Equiv.swap_apply_left]; exact ⟨fun _ ↦ ⟨hfm, hres_h⟩, fun _ ↦ ⟨by omega, rfl⟩⟩
        · rcases eq_or_ne j (f + (c : ℤ)) with rfl | h2
          · rw [Equiv.swap_apply_right]; exact ⟨fun _ ↦ ⟨by omega, rfl⟩, fun _ ↦ ⟨hfm, hres_h⟩⟩
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      · rw [congrFun (congrArg boundarySeq hrem) x.1, boundarySeq_removeRimHook hx]
        change boundarySeq μ (Equiv.swap f (f + (c : ℤ)) x.1) = _
        rcases eq_or_ne x.1 f with h1 | h1
        · rw [h1, Equiv.swap_apply_left, ite_eq_left rfl, ← hhand]
          exact boundarySeq_handIndex μ _ _
        · rcases eq_or_ne x.1 (f + (c : ℤ)) with h2 | h2
          · rw [h2, Equiv.swap_apply_right, ← hhand, ite_eq_right (by rw [hhand]; omega),
              ite_eq_left rfl]; exact boundarySeq_footIndex μ _ _
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, ite_eq_right h1,
              ite_eq_right (by rwa [hhand])]
    · refine ⟨Equiv.refl _, fun x ↦ ?_⟩
      rw [congrFun (congrArg boundarySeq hrem) x.1, boundarySeq_removeRimHook hx,
        ite_eq_right (fun hf ↦ hr (by rw [← x.2.2, hf])),
        ite_eq_right (fun hh ↦ hr (by rw [← x.2.2, hh, hhand, hres_h]))]; rfl
private theorem exists_isCCoreOf (c : ℕ) (μ : YoungDiagram) : ∃ ν, IsCCoreOf c μ ν := by
  classical
  suffices ∀ n : ℕ, ∀ ξ : YoungDiagram, ξ.card = n → ∃ ν, IsCCoreOf c ξ ν from this μ.card μ rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ξ hcard; by_cases hex : ∃ η, ξ.IsRimHook η ∧ ξ.card - η.card = c
    · obtain ⟨η, hrim, hsub⟩ := hex; obtain ⟨ν, hpath, hstop⟩ := ih η.card (hcard ▸ hrim.card_lt)
        η rfl; exact ⟨ν, Relation.ReflTransGen.head ⟨hrim, hsub⟩ hpath, hstop⟩
    · exact ⟨ξ, Relation.ReflTransGen.refl, hex⟩
private theorem sameAbacusCharge_of_isCCoreOf {c : ℕ} {μ ν : YoungDiagram}
    (h : IsCCoreOf c μ ν) : SameAbacusCharge c μ ν := by
  rcases h with ⟨hpath, -⟩; induction hpath with
  | refl => exact SameAbacusCharge.refl c μ
  | @tail _ _ _ hab ih => exact ih.trans (sameAbacusCharge_of_isRimHook hab.1 hab.2)
/-- Uniqueness and existence of the $c$-core: `μ.IsCCoreOf c ν ↔ ν = μ.cCore c`. -/
theorem isCCoreOf_iff_eq_cCore (c : ℕ) (μ ν : YoungDiagram) : IsCCoreOf c μ ν ↔ ν = cCore c μ := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [cCore_zero, isCCoreOf_iff]; refine ⟨fun ⟨hpath, _⟩ ↦ ?_, ?_⟩
    · induction hpath with | refl => rfl | @tail _ _ _ hab _ => have := hab.1.card_lt; omega
    · rintro rfl; exact ⟨Relation.ReflTransGen.refl, fun ⟨_, hr, _⟩ ↦ by have := hr.card_lt; omega⟩
  · refine ⟨fun h ↦ eq_of_isCore_of_sameAbacusCharge hc ((not_exists_isRimHook_iff_isCore ν c).mp
        h.2) (isCore_cCore c μ) ((sameAbacusCharge_of_isCCoreOf h).symm.trans
        (sameAbacusCharge_cCore hc μ)), ?_⟩
    rintro rfl; obtain ⟨ν₀, hν₀⟩ := exists_isCCoreOf c μ
    rwa [← eq_of_isCore_of_sameAbacusCharge hc ((not_exists_isRimHook_iff_isCore ν₀ c).mp hν₀.2)
      (isCore_cCore c μ) ((sameAbacusCharge_of_isCCoreOf hν₀).symm.trans
      (sameAbacusCharge_cCore hc μ))]
/-- Every Young diagram `μ` has `μ.cCore c` as its unique iterative rim-hook $c$-core. -/
theorem isCCoreOf_cCore (c : ℕ) (μ : YoungDiagram) : IsCCoreOf c μ (cCore c μ) :=
  (isCCoreOf_iff_eq_cCore c μ _).mpr rfl
/-- The set $\mathrm{Par}^c_\mu$ of all Young diagrams having $c$-core `μ`. -/
def parCoreSet (c : ℕ) (μ : YoungDiagram) : Set YoungDiagram := {lam | IsCCoreOf c lam μ}
theorem parCoreSet_def (c : ℕ) (μ : YoungDiagram) :
    parCoreSet c μ = {lam | IsCCoreOf c lam μ} := rfl
@[simp, grind =] theorem mem_parCoreSet_iff {c : ℕ} {μ lam : YoungDiagram} :
    lam ∈ parCoreSet c μ ↔ IsCCoreOf c lam μ := Iff.rfl
/-- The finite set $\mathrm{Par}^c_\mu(n)$ of all Young diagrams of size `n` having $c$-core `μ`. -/
noncomputable def parCoreFinset (c : ℕ) (μ : YoungDiagram) (n : ℕ) : Finset YoungDiagram :=
  let _ := Classical.propDecidable
  ((Finset.univ : Finset n.Partition).filter fun π ↦ IsCCoreOf c (ofPartition π) μ).map
    ⟨ofPartition, ofPartition_injective⟩
@[simp, grind =] theorem mem_parCoreFinset_iff {c : ℕ} {μ : YoungDiagram} {n : ℕ}
    {lam : YoungDiagram} : lam ∈ parCoreFinset c μ n ↔ lam.card = n ∧ IsCCoreOf c lam μ := by
  classical
  simp only [parCoreFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  refine ⟨fun ⟨π, hcore, hπ⟩ ↦ ⟨hπ ▸ card_ofPartition π, hπ ▸ hcore⟩,
    fun ⟨hcard, hcore⟩ ↦ ⟨lam.toPartition hcard, ?_, ofPartition_toPartition hcard⟩⟩
  rwa [ofPartition_toPartition hcard]
private theorem charge_eq_sum_runner_charge {c : ℕ} [NeZero c] {D : ℤ → SEDir}
    (hD : SEDir.IsEventuallySE D) :
    SEDir.charge D = ∑ r : ZMod c, SEDir.charge (fun q ↦ D ((c : ℤ) * q - ((-r).val : ℤ))) := by
  classical
  have hc : 0 < c := NeZero.pos c
  have hlt : ∀ r : ZMod c, ((-r).val : ℤ) < (c : ℤ) := fun r ↦ Nat.cast_lt.mpr (-r).val_lt
  have hle_iff : ∀ (r : ZMod c) (q : ℤ), (c : ℤ) * q - ((-r).val : ℤ) ≤ 0 ↔ q ≤ 0 :=
    fun r _ ↦ ⟨fun _ ↦ by have := hlt r; nlinarith, fun _ ↦ by have := hlt r; nlinarith⟩
  have hgt_iff : ∀ (r : ZMod c) (q : ℤ), 0 < (c : ℤ) * q - ((-r).val : ℤ) ↔ 0 < q :=
    fun r q ↦ by rw [← not_le, ← not_le, hle_iff]
  have := fun r : ZMod c ↦ (isEventuallySE_runner hc hD r).finite_east_le 0
  have := fun r : ZMod c ↦ (isEventuallySE_runner hc hD r).finite_south_gt 0
  have := hD.finite_east_le 0; have := hD.finite_south_gt 0
  let _ : ∀ r : ZMod c, Fintype {q : ℤ // D ((c : ℤ) * q - ((-r).val : ℤ)) = .east ∧ q ≤ 0} :=
    fun _ ↦ Fintype.ofFinite _
  let _ : ∀ r : ZMod c, Fintype {q : ℤ // D ((c : ℤ) * q - ((-r).val : ℤ)) = .south ∧ 0 < q} :=
    fun _ ↦ Fintype.ofFinite _
  let _ : Fintype {j : ℤ // D j = .east ∧ j ≤ 0} := Fintype.ofFinite _
  let _ : Fintype {j : ℤ // D j = .south ∧ 0 < j} := Fintype.ofFinite _
  simp only [SEDir.charge_def, SEDir.kCharge_def, sub_zero, Nat.card_eq_fintype_card,
    Finset.sum_sub_distrib, ← Nat.cast_sum]
  rw [← Fintype.card_sigma, ← Fintype.card_sigma]
  let e := zmodSigmaRunnerEquiv hc
  rw [Fintype.card_congr <| (sigmaSubtypeProdEquiv _).trans <|
      e.subtypeEquiv (q := fun j : ℤ ↦ D j = .east ∧ j ≤ 0) fun ⟨r, q⟩ ↦
        and_congr_right fun _ ↦ (hle_iff r q).symm,
    Fintype.card_congr <| (sigmaSubtypeProdEquiv _).trans <|
      e.subtypeEquiv (q := fun j : ℤ ↦ D j = .south ∧ 0 < j) fun ⟨r, q⟩ ↦
        and_congr_right fun _ ↦ (hgt_iff r q).symm]
theorem sum_charge_abacusRunnerSeq_zmod {c : ℕ} [NeZero c] (μ : YoungDiagram) :
    ∑ r : ZMod c, SEDir.charge (abacusRunnerSeq c μ r) = 0 := by
  have h := charge_eq_sum_runner_charge (c := c) (isEventuallySE_boundarySeq μ)
  rw [charge_boundarySeq μ] at h; exact h.symm
theorem sum_charge_abacusRunnerSeq {c : ℕ} (hc : 0 < c) (μ : YoungDiagram) :
    ∑ i : Fin c, SEDir.charge (abacusRunnerSeq c μ (i.1 : ZMod c)) = 0 := by
  have : NeZero c := ⟨hc.ne'⟩; rw [← sum_charge_abacusRunnerSeq_zmod (c := c) μ]
  exact Equiv.sum_comp (finEquivZMod hc) (fun r ↦ SEDir.charge (abacusRunnerSeq c μ r))
/-- Zero-sum $\mathbb{Z}$-submodule $\{a : \mathrm{Fin}\, c \to \mathbb{Z} \mid \sum_i a_i = 0\}$
parameterizing $c$-core runner charges. -/
def coreChargeSubmodule (c : ℕ) : Submodule ℤ (Fin c → ℤ) where
  carrier := {a : Fin c → ℤ | ∑ i : Fin c, a i = 0}
  add_mem' {a b} ha hb := by
    change ∑ i : Fin c, (a i + b i) = 0; rw [Finset.sum_add_distrib, ha, hb, add_zero]
  zero_mem' := by change ∑ _ : Fin c, (0 : ℤ) = 0; simp
  smul_mem' r a ha := by change ∑ i : Fin c, r * a i = 0; rw [← Finset.mul_sum, ha, mul_zero]
@[simp, grind =] theorem mem_coreChargeSubmodule_iff {c : ℕ} {a : Fin c → ℤ} :
    a ∈ coreChargeSubmodule c ↔ ∑ i : Fin c, a i = 0 := Iff.rfl
private theorem bijective_coreChargeMap {c : ℕ} (hc : 0 < c) :
    Function.Bijective (fun μ : {μ : YoungDiagram // μ.IsCore c} ↦
      (⟨fun i : Fin c ↦ SEDir.charge (abacusRunnerSeq c μ.1 (i.1 : ZMod c)),
        sum_charge_abacusRunnerSeq hc μ.1⟩ : coreChargeSubmodule c)) := by
  have : NeZero c := ⟨hc.ne'⟩
  refine ⟨fun μ₁ μ₂ h ↦ Subtype.ext <| eq_of_isCore_of_sameAbacusCharge hc μ₁.2 μ₂.2 fun r ↦ ?_,
    fun a ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := (finEquivZMod hc).surjective r; exact congrFun (congrArg Subtype.val h) i
  · let e := zmodSigmaRunnerEquiv hc
    let D : ℤ → SEDir := fun j ↦
      boundarySeq (⊥ : YoungDiagram) ((e.symm j).2 + a.1 ((finEquivZMod hc).symm (e.symm j).1))
    have hD_run : ∀ (r : ZMod c) (q : ℤ), D ((c : ℤ) * q - ((-r).val : ℤ)) =
        boundarySeq (⊥ : YoungDiagram) (q + a.1 ((finEquivZMod hc).symm r)) := fun r q ↦ by
      change D (e (r, q)) = _; simp only [D, e.symm_apply_apply]
    let B : ℕ := Finset.univ.sup fun i : Fin c ↦ (a.1 i).natAbs
    have habs : ∀ r : ZMod c, -(B : ℤ) ≤ a.1 ((finEquivZMod hc).symm r) ∧
        a.1 ((finEquivZMod hc).symm r) ≤ (B : ℤ) := fun r ↦ by
      have := Finset.le_sup (f := fun i : Fin c ↦ (a.1 i).natAbs)
        (Finset.mem_univ ((finEquivZMod hc).symm r))
      exact ⟨by omega, by omega⟩
    have hD_ev : SEDir.IsEventuallySE D := by
      refine ⟨c * (B + 2), fun m hm ↦ ⟨?_, ?_⟩⟩ <;> dsimp only [D] <;> rw [boundarySeq_bot]
      · refine ite_eq_left ?_; set rq := e.symm (-(m : ℤ))
        have hj : (c : ℤ) * rq.2 - ((-rq.1).val : ℤ) = -(m : ℤ) := e.apply_symm_apply _
        have : ((-rq.1).val : ℤ) < (c : ℤ) := Nat.cast_lt.mpr (-rq.1).val_lt
        have := (habs rq.1).2; nlinarith
      · refine ite_eq_right ?_; set rq := e.symm (m : ℤ)
        have hj : (c : ℤ) * rq.2 - ((-rq.1).val : ℤ) = (m : ℤ) := e.apply_symm_apply _
        have := (habs rq.1).1; nlinarith
    have hD_ch : SEDir.charge D = 0 := by
      rw [charge_eq_sum_runner_charge (c := c) hD_ev]
      simp_rw [show ∀ r : ZMod c, SEDir.charge (fun q ↦ D ((c : ℤ) * q - ((-r).val : ℤ))) =
          a.1 ((finEquivZMod hc).symm r) from fun r ↦ by
        simp_rw [hD_run r]
        rw [(isEventuallySE_boundarySeq (⊥ : YoungDiagram)).charge_shift, charge_boundarySeq,
          zero_add]]
      rw [← Equiv.sum_comp (finEquivZMod hc)]; simp_rw [(finEquivZMod hc).symm_apply_apply]
      exact a.2
    let μ := boundarySeqEquiv.symm ⟨D, hD_ev, hD_ch⟩
    have hμ_seq : boundarySeq μ = D := boundarySeq_boundarySeqEquiv_symm _
    have hμ_core : μ.IsCore c := by
      rw [μ.isCore_iff_intBetaNumber_sub_mem hc]; intro k
      rw [← boundarySeq_eq_south_iff, hμ_seq]
      have hkS : D (μ.intBetaNumber k) = .south := hμ_seq ▸ boundarySeq_intBetaNumber μ k
      set rq := e.symm (μ.intBetaNumber k)
      have hj : (c : ℤ) * rq.2 - ((-rq.1).val : ℤ) = μ.intBetaNumber k := e.apply_symm_apply _
      rw [← hj, hD_run, boundarySeq_bot] at hkS
      rw [show μ.intBetaNumber k - (c : ℤ) = (c : ℤ) * (rq.2 - 1) - ((-rq.1).val : ℤ) by linarith,
        hD_run, boundarySeq_bot]
      split_ifs at hkS ⊢ <;> omega
    refine ⟨⟨μ, hμ_core⟩, ?_⟩; ext i; dsimp only
    rw [show abacusRunnerSeq c μ (i.1 : ZMod c) =
        fun q ↦ boundarySeq (⊥ : YoungDiagram) (q + a.1 i) from funext fun q ↦ by
          rw [abacusRunnerSeq_apply, hμ_seq, hD_run]
          exact congrArg (fun k ↦ boundarySeq (⊥ : YoungDiagram) (q + a.1 k))
            ((finEquivZMod hc).symm_apply_apply i),
      (isEventuallySE_boundarySeq (⊥ : YoungDiagram)).charge_shift, charge_boundarySeq, zero_add]
/-- Explicit bijection between $c$-core Young diagrams and `coreChargeSubmodule c` sending each
$c$-core `μ` to `i ↦ SEDir.charge (μ.abacusRunnerSeq c i.1)`. -/
noncomputable def coreEquivChargeSubmodule {c : ℕ} (hc : 0 < c) :
    {μ : YoungDiagram // μ.IsCore c} ≃ coreChargeSubmodule c :=
  Equiv.ofBijective
    (fun μ ↦ ⟨fun i : Fin c ↦ SEDir.charge (abacusRunnerSeq c μ.1 (i.1 : ZMod c)),
      sum_charge_abacusRunnerSeq hc μ.1⟩) (by exact bijective_coreChargeMap hc)
@[simp, grind =] theorem coreEquivChargeSubmodule_apply_coe {c : ℕ} (hc : 0 < c)
    (μ : {μ : YoungDiagram // μ.IsCore c}) (i : Fin c) :
    (coreEquivChargeSubmodule hc μ : Fin c → ℤ) i =
      SEDir.charge (abacusRunnerSeq c μ.1 (i.1 : ZMod c)) := rfl
/-- $\mathbb{Z}$-linear equivalence between `coreChargeSubmodule c` and `Fin (c - 1) → ℤ`. -/
def coreChargeSubmoduleLinearEquiv : (c : ℕ) → coreChargeSubmodule c ≃ₗ[ℤ] (Fin (c - 1) → ℤ)
  | 0 =>
    { toFun := fun _ j ↦ Fin.elim0 j, map_add' := fun _ _ ↦ funext fun x ↦ Fin.elim0 x
      map_smul' := fun _ _ ↦ funext fun x ↦ Fin.elim0 x
      invFun := fun _ ↦ ⟨fun i ↦ Fin.elim0 i, by simp⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun x ↦ Fin.elim0 x)
      right_inv := fun _ ↦ funext fun x ↦ Fin.elim0 x }
  | n + 1 =>
    { toFun := fun a j ↦ a.1 j.castSucc, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun v ↦
        ⟨fun i ↦ if h : i.1 < n then v ⟨i.1, h⟩ else -∑ j : Fin n, v j, by
          rw [mem_coreChargeSubmodule_iff, Fin.sum_univ_castSucc]
          simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]
          rw [show (∑ j : Fin n, if h : (j.castSucc).1 < n then v ⟨(j.castSucc).1, h⟩
              else -∑ k : Fin n, v k) = ∑ j : Fin n, v j from
            Finset.sum_congr rfl fun j _ ↦ by
              have hj : (j.castSucc).1 < n := by simp
              rw [dite_eq_left hj]; rfl, add_neg_cancel]⟩
      left_inv := fun a ↦ by
        ext i; dsimp only; split_ifs with hi
        · rfl
        · have hsum0 : ∑ k : Fin (n + 1), a.1 k = 0 := a.2
          rw [Fin.sum_univ_castSucc, show Fin.last n = i from Fin.ext (by simp; omega)] at hsum0
          linarith
      right_inv := fun v ↦ funext fun j ↦ by dsimp only; exact dite_eq_left j.2 }
/-- Explicit $\mathbb{Z}$-basis of `coreChargeSubmodule c` indexed by `Fin (c - 1)`. -/
noncomputable def coreChargeSubmoduleBasis (c : ℕ) :
    Module.Basis (Fin (c - 1)) ℤ (coreChargeSubmodule c) :=
  (Pi.basisFun ℤ (Fin (c - 1))).map (coreChargeSubmoduleLinearEquiv c).symm
instance instModuleFreeCoreChargeSubmodule (c : ℕ) : Module.Free ℤ (coreChargeSubmodule c) :=
  Module.Free.of_basis (coreChargeSubmoduleBasis c)
instance instModuleFiniteCoreChargeSubmodule (c : ℕ) : Module.Finite ℤ (coreChargeSubmodule c) :=
  Module.Finite.of_basis (coreChargeSubmoduleBasis c)
theorem finrank_coreChargeSubmodule (c : ℕ) : Module.finrank ℤ (coreChargeSubmodule c) = c - 1 := by
  rw [Module.finrank_eq_card_basis (coreChargeSubmoduleBasis c), Fintype.card_fin]
/-- The **$c$-quotient** $(q_0(\mu), \dots, q_{c - 1}(\mu))$ of `μ` for `0 < c`, obtained by
shifting each runner sequence `μ.abacusRunnerSeq c i.1` to charge `0`. -/
noncomputable def cQuotient (c : ℕ) (hc : 0 < c) (μ : YoungDiagram) : Fin c → YoungDiagram :=
  fun i ↦ boundarySeqEquiv.symm ⟨fun j ↦ abacusRunnerSeq c μ (i.1 : ZMod c)
      (j - SEDir.charge (abacusRunnerSeq c μ (i.1 : ZMod c))),
    (isEventuallySE_abacusRunnerSeq hc μ (i.1 : ZMod c)).sub_shift _,
    (isEventuallySE_abacusRunnerSeq hc μ (i.1 : ZMod c)).charge_sub_charge⟩
theorem cQuotient_def (c : ℕ) (hc : 0 < c) (μ : YoungDiagram) (i : Fin c) :
    cQuotient c hc μ i = boundarySeqEquiv.symm ⟨fun j ↦ abacusRunnerSeq c μ (i.1 : ZMod c)
      (j - SEDir.charge (abacusRunnerSeq c μ (i.1 : ZMod c))), (isEventuallySE_abacusRunnerSeq hc μ
      (i.1 : ZMod c)).sub_shift _, (isEventuallySE_abacusRunnerSeq hc μ
      (i.1 : ZMod c)).charge_sub_charge⟩ := rfl
@[simp, grind =] theorem boundarySeq_cQuotient (c : ℕ) (hc : 0 < c) (μ : YoungDiagram) (i : Fin c)
    (j : ℤ) : boundarySeq (cQuotient c hc μ i) j = abacusRunnerSeq c μ (i.1 : ZMod c)
      (j - SEDir.charge (abacusRunnerSeq c μ (i.1 : ZMod c))) :=
  congrFun (boundarySeq_boundarySeqEquiv_symm _) j
/-- Bridge to `YoungDiagram.pCoreQuotientEquiv`: `μ.cQuotient c hc` equals
`(pCoreQuotientEquiv c hc μ).2`. -/
theorem cQuotient_eq_pCoreQuotientEquiv_snd (c : ℕ) (hc : 0 < c) (μ : YoungDiagram) (i : Fin c) :
    cQuotient c hc μ i = (pCoreQuotientEquiv c hc μ).2 i :=
  boundarySeq_injective <| funext fun j ↦ by
    rw [boundarySeq_cQuotient, charge_abacusRunnerSeq_eq_neg_pAbacusCharge hc μ i,
      abacusRunnerSeq_eq_boundarySeq_pCoreQuotientEquiv hc μ i]; dsimp only; congr 1; ring
/-- Bijection $\phi : \mathrm{Par}^c_\mu \xrightarrow{\sim} \mathrm{Par}^c$ between Young diagrams
with fixed $c$-core `μ` (`hμ : μ.IsCore c`) and `c`-tuples of Young diagrams via `cQuotient`. -/
noncomputable def cQuotientEquiv {c : ℕ} (hc : 0 < c) (μ : YoungDiagram) (hμ : μ.IsCore c) :
    {lam : YoungDiagram // IsCCoreOf c lam μ} ≃ (Fin c → YoungDiagram) :=
  ⟨fun lam ↦ cQuotient c hc lam.1, fun ν ↦ ⟨(pCoreQuotientEquiv c hc).symm (⟨μ, hμ⟩, ν), by
      rw [isCCoreOf_iff_eq_cCore, cCore_of_one_le hc, Equiv.apply_symm_apply]⟩,
   fun lam ↦ Subtype.ext <| by
     dsimp only; have hcore : (pCoreQuotientEquiv c hc lam.1).1 = ⟨μ, hμ⟩ := Subtype.ext <| by
       have := (isCCoreOf_iff_eq_cCore c lam.1 μ).mp lam.2; rw [cCore_of_one_le hc] at this
       exact this.symm
     rw [funext (cQuotient_eq_pCoreQuotientEquiv_snd c hc lam.1), ← hcore, Prod.mk.eta,
       Equiv.symm_apply_apply],
   fun ν ↦ funext fun i ↦ by
     dsimp only; rw [cQuotient_eq_pCoreQuotientEquiv_snd, Equiv.apply_symm_apply]⟩
@[simp, grind =] theorem cQuotientEquiv_apply {c : ℕ} (hc : 0 < c) (μ : YoungDiagram)
    (hμ : μ.IsCore c) (lam : {lam : YoungDiagram // IsCCoreOf c lam μ}) :
    cQuotientEquiv hc μ hμ lam = cQuotient c hc lam.1 := rfl
/-- Size decomposition $|\lambda| = |\mu| + c \sum_{i = 0}^{c - 1} |q_i(\lambda)|$ for any Young
diagram `lam` with $c$-core `μ` (`0 < c`). -/
theorem card_eq_card_core_add_mul_sum_cQuotient {c : ℕ} (hc : 0 < c) {lam μ : YoungDiagram}
    (hlam : IsCCoreOf c lam μ) :
    lam.card = μ.card + c * ∑ i : Fin c, (cQuotient c hc lam i).card := by
  have hμ_eq : μ = (pCoreQuotientEquiv c hc lam).1.1 := by
    have := (isCCoreOf_iff_eq_cCore c lam μ).mp hlam; rwa [cCore_of_one_le hc] at this
  rw [hμ_eq]; simp_rw [cQuotient_eq_pCoreQuotientEquiv_snd c hc lam]
  exact card_eq_card_pCore_add_mul_sum_pQuotient c hc lam

end Papers.arxiv_2208_09310
end
