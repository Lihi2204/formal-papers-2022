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

public import PaperLib.Combinatorics.MatrixTree.Directed
public import PaperLib.Combinatorics.Young.Abacus
public import PaperLib.Combinatorics.Young.RimHookRemoval

/-!
# SE Directed Multigraphs, Complete Circuits, Boundary Graphs, and Hook Inversions

Formalizes §2.1 and the boundary-sequence bijection of §2.2 of Eve Vidalis, *A Combinatorial Proof
of Buryak-Feigin-Nakajima* (`arXiv:2208.09310v2`): south/east directed multigraphs, homomorphisms
and complete circuits, eventually-SE sequences and charges, boundary multigraphs and boundary
sequences of Young diagrams, and the bijections between boxes of hook length $c$, boundary
inversions, and rim-hook subdiagrams.

## Main declarations

- `SEDir`, `SEDir.invCount`, `SEDir.listInvCount`, `SEDir.IsEventuallySE`, `SEDir.kCharge`,
  `SEDir.charge`: cardinal directions, inversions, eventually-SE sequences, and charges.
- `SEMultigraph`, `SEMultigraph.Hom`, `SEMultigraph.IsCompleteCircuit`,
  `SEMultigraph.Hom.isCompleteCircuit_comp`, `SEMultigraph.arrivalWordSeq`,
  `SEMultigraph.departureWordSeq`: SE multigraphs, homomorphisms, circuits, and vertex words.
- `IsBoundarySouthStep`, `IsBoundaryEastStep`, `BoundaryEdge`, `BoundaryVert`, `boundaryGraph`,
  `boundaryEdgeIndex`, `boundaryEdgeEquivInt`, `boundaryTour`, `boundarySeq`, `boundarySeqEquiv`:
  boundary multigraph $b(\mu)$ and boundary-sequence bijection (paper lattice point `(x, y)` ↔
  `(y, x) ∈ μ`).
- `footIndex`, `handIndex`, `cellsEquivBoundaryInversions`,
  `cellsHookLengthEquivBoundaryInversions`, `cellsHookLengthEquivBoundaryStepInversions`,
  `cellsHookLengthEquivIsRimHookSub`: hand/foot indices, hook-length inversions, and rim-hook
  subdiagrams.

## Source correspondence (`A_Combinatorial_Proof_of_Buryak-Feigin-Nakajima.tex`, §§2.1–2.2)

- Unlabelled Defs (343, 348, 451, 455): `SEDir`, `SEMultigraph`, `boundaryGraph`,
  `SEMultigraph.IsCompleteCircuit`, `boundaryTour`, `boundarySeq`.
- Def (469) & Prop `c-hooks are c-inversions` (524): `footIndex`, `handIndex`,
  `cellsEquivBoundaryInversions`, `cellsHookLengthEquivBoundaryInversions`,
  `cellsHookLengthEquivBoundaryStepInversions`.
- Cor `rimhookishook` (537): `cellsHookLengthEquivIsRimHookSub`.
- Def (559), Prop (683), & Notation (706): `SEMultigraph.Hom`,
  `SEMultigraph.Hom.isCompleteCircuit_comp`, `SEMultigraph.arrivalWordSeq`,
  `SEMultigraph.departureWordSeq`.
- Def `kcharge` (723) & Props (734, 750): `SEDir.IsEventuallySE`, `SEDir.kCharge`,
  `SEDir.IsEventuallySE.kCharge_eq`, `SEDir.charge`, `exists_boundarySeq_eq_iff`,
  `boundarySeqEquiv`.

-/

@[expose] public section
open scoped BigOperators

namespace Papers.arxiv_2208_09310
open YoungDiagram

/-! ### Cardinal directions, inversion counts, and bi-infinite sequence charge -/
/-- Cardinal step direction (`south` or `east`) of an edge in an SE directed multigraph. -/
inductive SEDir : Type | south | east deriving DecidableEq, Repr
namespace SEDir
/-- `SEDir` has the two elements `south` and `east`. -/
instance instFintype : Fintype SEDir := ⟨{.south, .east}, fun d ↦ by cases d <;> simp⟩
theorem ne_south_iff {d : SEDir} : d ≠ .south ↔ d = .east := by cases d <;> simp
theorem ne_east_iff {d : SEDir} : d ≠ .east ↔ d = .south := by cases d <;> simp
theorem eq_iff_eq_south {a b : SEDir} : a = b ↔ (a = .south ↔ b = .south) := by
  cases a <;> cases b <;> simp
theorem eq_south_or_eq_east (d : SEDir) : d = .south ∨ d = .east := by cases d <;> simp
/-- Subtype of inversions $(i, j)$ ($i < j$, $w_i = E$, $w_j = S$) of `w : I → SEDir`. -/
abbrev InversionSet {I : Type*} [LinearOrder I] (w : I → SEDir) : Type _ :=
  {p : I × I // p.1 < p.2 ∧ w p.1 = .east ∧ w p.2 = .south}
/-- Number of inversions $\mathrm{inv}(w)$ of a linearly ordered sequence `w : I → SEDir`. -/
noncomputable def invCount {I : Type*} [LinearOrder I] (w : I → SEDir) : ℕ :=
  Nat.card (InversionSet w)
theorem invCount_def {I : Type*} [LinearOrder I] (w : I → SEDir) : invCount w =
    Nat.card {p : I × I // p.1 < p.2 ∧ w p.1 = .east ∧ w p.2 = .south} := rfl
/-- An order isomorphism `e : I₁ ≃o I₂` induces an equivalence of inversion sets. -/
def inversionSetEquivOfOrderIso {I₁ I₂ : Type*} [LinearOrder I₁] [LinearOrder I₂]
    (e : I₁ ≃o I₂) (w : I₂ → SEDir) : InversionSet (w ∘ e) ≃ InversionSet w :=
  (Equiv.prodCongr e.toEquiv e.toEquiv).subtypeEquiv fun _ ↦ by
    simp [Function.comp_apply, e.lt_iff_lt]
theorem invCount_comp_orderIso {I₁ I₂ : Type*} [LinearOrder I₁] [LinearOrder I₂] (e : I₁ ≃o I₂)
    (w : I₂ → SEDir) : invCount (w ∘ e) = invCount w :=
  Nat.card_congr (inversionSetEquivOfOrderIso e w)
/-- Computable inversion count on a finite word `l : List SEDir`. -/
def listInvCount : List SEDir → ℕ
  | [] => 0 | .south :: tl => listInvCount tl | .east :: tl => tl.count .south + listInvCount tl
@[simp, grind =] theorem listInvCount_nil : listInvCount [] = 0 := rfl
@[simp, grind =] theorem listInvCount_cons_south (tl : List SEDir) :
    listInvCount (.south :: tl) = listInvCount tl := rfl
@[simp, grind =] theorem listInvCount_cons_east (tl : List SEDir) :
    listInvCount (.east :: tl) = tl.count .south + listInvCount tl := rfl
/-- Inversion count of `l₁ ++ l₂` splits into `listInvCount l₁ + listInvCount l₂` plus
cross-inversions. -/
theorem listInvCount_append (l₁ l₂ : List SEDir) : listInvCount (l₁ ++ l₂) =
    listInvCount l₁ + listInvCount l₂ + l₁.count .east * l₂.count .south := by
  induction l₁ with
  | nil => simp
  | cons d tl ih =>
    cases d
    · simp [ih]
    · simp [ih, List.count_append, Nat.add_mul]; omega
private theorem sum_fin_south_eq_count (l : List SEDir) :
    (∑ j : Fin l.length, if l[j.1] = .south then 1 else 0) = l.count .south := by
  induction l with
  | nil => simp
  | cons d tl ih =>
    dsimp only [List.length_cons]; rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, ih]
    cases d
    · simp [List.count_cons_self]; omega
    · simp [List.count_cons_of_ne]
/-- Bridge between `SEDir.invCount` on `Fin l.length` and `SEDir.listInvCount` on `l`. -/
@[simp] theorem invCount_getElem_fin (l : List SEDir) :
    invCount (fun i : Fin l.length ↦ l[i.1]) = listInvCount l := by
  rw [invCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    Fintype.sum_prod_type]
  induction l with
  | nil => simp
  | cons d tl ih =>
    dsimp only [List.length_cons]; rw [Fin.sum_univ_succ]
    simp only [Fin.sum_univ_succ, Fin.lt_def, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ, Nat.succ_pos, true_and, Nat.not_lt_zero, false_and, ↓reduceIte,
      zero_add, Nat.succ_lt_succ_iff]
    rw [show (∑ x : Fin tl.length, ∑ y : Fin tl.length,
        if x.1 < y.1 ∧ tl[x.1] = .east ∧ tl[y.1] = .south then 1 else 0) = listInvCount tl by
      simpa only [Fin.lt_def] using ih]
    cases d
    · simp
    · simp only [true_and, listInvCount_cons_east]; rw [sum_fin_south_eq_count]
/-- A bi-infinite sequence `D : ℤ → SEDir` is **eventually south-east** if $D_{-m} = \mathrm{south}$
and $D_m = \mathrm{east}$ for all sufficiently large $m \in \mathbb{N}$. -/
def IsEventuallySE (D : ℤ → SEDir) : Prop :=
  ∃ M : ℕ, ∀ m ≥ M, D (-(m : ℤ)) = .south ∧ D (m : ℤ) = .east
theorem isEventuallySE_def (D : ℤ → SEDir) :
    IsEventuallySE D ↔ ∃ M : ℕ, ∀ m ≥ M, D (-(m : ℤ)) = .south ∧ D (m : ℤ) = .east := Iff.rfl
@[simp, grind =] theorem isEventuallySE_iff {D : ℤ → SEDir} :
    IsEventuallySE D ↔ ∃ M : ℕ, ∀ m ≥ M, D (-(m : ℤ)) = .south ∧ D (m : ℤ) = .east := Iff.rfl
private theorem finite_subtype_int_of_bdd {P : ℤ → Prop} (A B : ℤ)
    (hb : ∀ j, P j → A ≤ j ∧ j ≤ B) : Finite {j : ℤ // P j} :=
  Finite.of_injective
    (fun x : {j : ℤ // P j} ↦ (⟨(x.1 - A).toNat, by have := hb x.1 x.2; omega⟩ :
      Fin (B - A + 1).toNat))
    fun x y h ↦ by have := hb x.1 x.2; have := hb y.1 y.2; have := Fin.mk.inj h; ext; omega
/-- Under `SEDir.IsEventuallySE`, $\{j \le k \mid D_j = \mathrm{east}\}$ is finite. -/
theorem IsEventuallySE.finite_east_le {D : ℤ → SEDir} (hD : IsEventuallySE D) (k : ℤ) :
    Finite {j : ℤ // D j = .east ∧ j ≤ k} := by
  obtain ⟨M, hM⟩ := hD; refine finite_subtype_int_of_bdd (-(M : ℤ)) k fun j ⟨hjE, hjk⟩ ↦ ⟨?_, hjk⟩
  by_contra hlt; have hS := (hM (-j).toNat (by omega)).1
  rw [Int.toNat_of_nonneg (by omega), neg_neg] at hS; exact absurd (hjE.symm.trans hS) (by decide)
/-- Under `SEDir.IsEventuallySE`, $\{j > k \mid D_j = \mathrm{south}\}$ is finite. -/
theorem IsEventuallySE.finite_south_gt {D : ℤ → SEDir} (hD : IsEventuallySE D) (k : ℤ) :
    Finite {j : ℤ // D j = .south ∧ k < j} := by
  obtain ⟨M, hM⟩ := hD; refine finite_subtype_int_of_bdd k (M : ℤ) fun j ⟨hjS, hkj⟩ ↦ ⟨hkj.le, ?_⟩
  by_contra hgt; have hE := (hM j.toNat (by omega)).2
  rw [Int.toNat_of_nonneg (by omega)] at hE; exact absurd (hjS.symm.trans hE) (by decide)
/-- Under `SEDir.IsEventuallySE`, the inversion set of `D` is finite. -/
theorem IsEventuallySE.finite_inversions {D : ℤ → SEDir} (hD : IsEventuallySE D) :
    Finite (InversionSet D) := by
  obtain ⟨M, hM⟩ := id hD
  have := hD.finite_east_le (M : ℤ); have := hD.finite_south_gt (-(M : ℤ))
  have hup : ∀ j : ℤ, D j = .south → j ≤ (M : ℤ) := fun j hjS ↦ by
    by_contra hgt; have hE := (hM j.toNat (by omega)).2
    rw [Int.toNat_of_nonneg (by omega)] at hE; exact absurd (hjS.symm.trans hE) (by decide)
  have hlow : ∀ i : ℤ, D i = .east → -(M : ℤ) < i := fun i hiE ↦ by
    by_contra hle; have hS := (hM (-i).toNat (by omega)).1
    rw [Int.toNat_of_nonneg (by omega), neg_neg] at hS; exact absurd (hiE.symm.trans hS) (by decide)
  exact Finite.of_injective (fun p : InversionSet D ↦
      ((⟨p.1.1, p.2.2.1, p.2.1.le.trans (hup p.1.2 p.2.2.2)⟩ :
          {j : ℤ // D j = .east ∧ j ≤ (M : ℤ)}),
       (⟨p.1.2, p.2.2.2, (hlow p.1.1 p.2.2.1).trans p.2.1⟩ :
          {j : ℤ // D j = .south ∧ -(M : ℤ) < j})))
    fun p q h ↦ Subtype.ext (Prod.ext (congrArg (fun x ↦ x.1.1) h) (congrArg (fun x ↦ x.2.1) h))
/-- Translating an eventually-SE sequence by `s : ℤ` preserves `SEDir.IsEventuallySE`. -/
theorem IsEventuallySE.shift {D : ℤ → SEDir} (hD : IsEventuallySE D) (s : ℤ) :
    IsEventuallySE (fun j ↦ D (j + s)) := by
  obtain ⟨M, hM⟩ := hD; refine ⟨M + s.natAbs, fun m hm ↦ ⟨?_, ?_⟩⟩ <;> dsimp only
  · rw [← show -((-(-((m : ℤ)) + s)).toNat : ℤ) = -(m : ℤ) + s by omega]; exact (hM _ (by omega)).1
  · rw [← show (((m : ℤ) + s).toNat : ℤ) = (m : ℤ) + s by omega]; exact (hM _ (by omega)).2
theorem IsEventuallySE.sub_shift {D : ℤ → SEDir} (hD : IsEventuallySE D) (s : ℤ) :
    IsEventuallySE (fun j ↦ D (j - s)) := by simpa [sub_eq_add_neg] using hD.shift (-s)
/-- `SEDir.IsEventuallySE D` holds iff $\{j \in \mathbb{Z} \mid D_j = \mathrm{south}\}$ is Maya. -/
theorem isEventuallySE_iff_isMayaSet {D : ℤ → SEDir} :
    IsEventuallySE D ↔ Abacus.IsMayaSet {j : ℤ | D j = .south} := by
  rw [isEventuallySE_iff, Abacus.isMayaSet_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨M, hM⟩; refine ⟨⟨-(M : ℤ), fun q hq ↦ ?_⟩, ⟨(M : ℤ), fun q hq ↦ ?_⟩⟩
    · simpa [Int.toNat_of_nonneg (by omega : 0 ≤ -q)] using (hM (-q).toNat (by omega)).1
    · by_contra hgt; have hE := (hM q.toNat (by omega)).2
      rw [Int.toNat_of_nonneg (by omega)] at hE; exact absurd (hq.symm.trans hE) (by decide)
  · rintro ⟨⟨A, hA⟩, ⟨B, hB⟩⟩
    refine ⟨max (-A).toNat (B + 1).toNat, fun m hm ↦ ⟨hA (-(m : ℤ)) (by omega), ?_⟩⟩
    rw [← ne_south_iff]; intro hS; have := hB (m : ℤ) hS; omega
/-- The **$k$-charge** $\mathrm{ch}_k(D) = e_k - s_k - k$ of `D : ℤ → SEDir`. -/
noncomputable def kCharge (k : ℤ) (D : ℤ → SEDir) : ℤ :=
  (Nat.card {j : ℤ // D j = .east ∧ j ≤ k} : ℤ) - (Nat.card {j : ℤ // D j = .south ∧ k < j} : ℤ) - k
theorem kCharge_def (k : ℤ) (D : ℤ → SEDir) :
    kCharge k D = (Nat.card {j : ℤ // D j = .east ∧ j ≤ k} : ℤ) -
      (Nat.card {j : ℤ // D j = .south ∧ k < j} : ℤ) - k := rfl
private theorem natCard_pred_insert {P : ℤ → Prop} [Finite {j : ℤ // P j}] (x : ℤ) (hx : ¬ P x) :
    Nat.card {j : ℤ // P j ∨ j = x} = Nat.card {j : ℤ // P j} + 1 := by
  classical
  let _ : Fintype {j : ℤ // P j} := Fintype.ofFinite _
  rw [show Nat.card {j : ℤ // P j ∨ j = x} = Nat.card (Option {j : ℤ // P j}) from Nat.card_congr
    { toFun := fun ⟨j, hj⟩ ↦ if h : j = x then none else some ⟨j, hj.resolve_right h⟩
      invFun := fun | none => ⟨x, Or.inr rfl⟩ | some ⟨j, hj⟩ => ⟨j, Or.inl hj⟩
      left_inv := fun ⟨j, hj⟩ ↦ by dsimp only; split_ifs with h <;> simp [h]
      right_inv := fun
        | none => by simp
        | some ⟨j, hj⟩ => by have hne : j ≠ x := fun h ↦ hx (h ▸ hj); simp [hne] },
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]
private theorem kCharge_add_one {D : ℤ → SEDir} (hD : IsEventuallySE D) (k : ℤ) :
    kCharge (k + 1) D = kCharge k D := by
  have := hD.finite_east_le k; have := hD.finite_south_gt (k + 1); rw [kCharge_def, kCharge_def]
  cases hnext : D (k + 1) with
  | east =>
    rw [Nat.card_congr (Equiv.subtypeEquivRight (p := fun j ↦ D j = .east ∧ j ≤ k + 1)
          (q := fun j ↦ (D j = .east ∧ j ≤ k) ∨ j = k + 1) fun j ↦
          ⟨fun ⟨hE, hle⟩ ↦ (eq_or_lt_of_le hle).elim (Or.inr ·) fun _ ↦ Or.inl ⟨hE, by omega⟩,
           fun h ↦ h.elim (fun ⟨hE, _⟩ ↦ ⟨hE, by omega⟩) fun hj ↦ ⟨hj ▸ hnext, by omega⟩⟩),
      natCard_pred_insert (k + 1) (by omega),
      Nat.card_congr (Equiv.subtypeEquivRight (p := fun j ↦ D j = .south ∧ k + 1 < j)
          (q := fun j ↦ D j = .south ∧ k < j) fun j ↦ ⟨fun ⟨hS, _⟩ ↦ ⟨hS, by omega⟩,
          fun ⟨hS, _⟩ ↦ ⟨hS, by
            have : j ≠ k + 1 := fun h ↦ by rw [h, hnext] at hS; cases hS
            omega⟩⟩)]
    push_cast; ring
  | south =>
    rw [Nat.card_congr (Equiv.subtypeEquivRight (p := fun j ↦ D j = .east ∧ j ≤ k + 1)
          (q := fun j ↦ D j = .east ∧ j ≤ k) fun j ↦ ⟨fun ⟨hE, _⟩ ↦ ⟨hE, by
            have : j ≠ k + 1 := fun h ↦ by rw [h, hnext] at hE; cases hE
            omega⟩, fun ⟨hE, _⟩ ↦ ⟨hE, by omega⟩⟩),
      Nat.card_congr (Equiv.subtypeEquivRight (p := fun j ↦ D j = .south ∧ k < j)
          (q := fun j ↦ (D j = .south ∧ k + 1 < j) ∨ j = k + 1) fun j ↦
          ⟨fun ⟨hS, _⟩ ↦ (eq_or_lt_of_le (by omega : k + 1 ≤ j)).elim (Or.inr ·.symm)
            fun hlt' ↦ Or.inl ⟨hS, hlt'⟩,
           fun h ↦ h.elim (fun ⟨hS, _⟩ ↦ ⟨hS, by omega⟩) fun hj ↦ ⟨hj ▸ hnext, by omega⟩⟩),
      natCard_pred_insert (k + 1) (by omega)]
    push_cast; ring
private theorem kCharge_add_nat {D : ℤ → SEDir} (hD : IsEventuallySE D) (k : ℤ) :
    ∀ n : ℕ, kCharge (k + (n : ℤ)) D = kCharge k D
  | 0 => by simp
  | n + 1 => by
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, kCharge_add_one hD, kCharge_add_nat hD k n]
/-- For an eventually south-east sequence `D`, $\mathrm{ch}_k(D)$ is independent of `k`. -/
theorem IsEventuallySE.kCharge_eq {D : ℤ → SEDir} (hD : IsEventuallySE D) (k l : ℤ) :
    kCharge k D = kCharge l D := by
  rcases le_or_gt k l with hkl | hlk
  · have h := kCharge_add_nat hD k (l - k).toNat
    rw [Int.toNat_of_nonneg (by omega), add_sub_cancel] at h; exact h.symm
  · have h := kCharge_add_nat hD l (k - l).toNat
    rw [Int.toNat_of_nonneg (by omega), add_sub_cancel] at h; exact h
/-- The **charge** $\mathrm{ch}(D) = \mathrm{ch}_0(D)$ of `D : ℤ → SEDir`. -/
noncomputable def charge (D : ℤ → SEDir) : ℤ := kCharge 0 D
theorem charge_def (D : ℤ → SEDir) : charge D = kCharge 0 D := rfl
theorem IsEventuallySE.charge_eq_kCharge {D : ℤ → SEDir} (hD : IsEventuallySE D) (k : ℤ) :
    charge D = kCharge k D := hD.kCharge_eq 0 k
/-- Shifting an eventually south-east sequence by `+ s` adds `s` to its charge. -/
theorem IsEventuallySE.charge_shift {D : ℤ → SEDir} (hD : IsEventuallySE D) (s : ℤ) :
    charge (fun j ↦ D (j + s)) = charge D + s := by
  rw [(hD.shift s).charge_eq_kCharge (-s), kCharge_def, charge_def, kCharge_def,
    Nat.card_congr ((OrderIso.addRight s).toEquiv.subtypeEquiv
      (p := fun j ↦ D (j + s) = .east ∧ j ≤ -s) (q := fun m ↦ D m = .east ∧ m ≤ 0)
      fun j ↦ and_congr_right fun _ ↦ by change j ≤ -s ↔ j + s ≤ 0; omega),
    Nat.card_congr ((OrderIso.addRight s).toEquiv.subtypeEquiv
      (p := fun j ↦ D (j + s) = .south ∧ -s < j) (q := fun m ↦ D m = .south ∧ 0 < m)
      fun j ↦ and_congr_right fun _ ↦ by change -s < j ↔ 0 < j + s; omega)]; ring
theorem IsEventuallySE.charge_sub_shift {D : ℤ → SEDir} (hD : IsEventuallySE D) (s : ℤ) :
    charge (fun j ↦ D (j - s)) = charge D - s := by
  simpa [sub_eq_add_neg] using hD.charge_shift (-s)
theorem IsEventuallySE.charge_sub_charge {D : ℤ → SEDir} (hD : IsEventuallySE D) :
    charge (fun j ↦ D (j - charge D)) = 0 := by rw [hD.charge_sub_shift, sub_self]
end SEDir
/-! ### SE directed multigraphs, homomorphisms, complete circuits, and arrival/departure words -/
/-- An **SE directed multigraph** $M = (V, E, s, t, d)$ extends `DirectedMultigraph V E`. -/
@[ext] structure SEMultigraph (V E : Type*) extends DirectedMultigraph V E where
  /-- Cardinal direction (`SEDir.south` or `SEDir.east`) of each edge. -/
  dir : E → SEDir
namespace SEMultigraph
/-- Homomorphism $\varphi : M_1 \to M_2$ of SE multigraphs preserving `src`, `tgt`, and `dir`. -/
@[ext] structure Hom {V₁ E₁ V₂ E₂ : Type*} (M₁ : SEMultigraph V₁ E₁) (M₂ : SEMultigraph V₂ E₂) where
  /-- Vertex map $\varphi_V : V_1 \to V_2$. -/
  toVert : V₁ → V₂
  /-- Edge map $\varphi_E : E_1 \to E_2$. -/
  toEdge : E₁ → E₂
  /-- Source compatibility. -/
  map_src : ∀ e : E₁, M₂.src (toEdge e) = toVert (M₁.src e)
  /-- Target compatibility. -/
  map_tgt : ∀ e : E₁, M₂.tgt (toEdge e) = toVert (M₁.tgt e)
  /-- Direction preservation. -/
  map_dir : ∀ e : E₁, M₂.dir (toEdge e) = M₁.dir e
namespace Hom
section Basic
variable {V₁ E₁ V₂ E₂ V₃ E₃ : Type*}
  {M₁ : SEMultigraph V₁ E₁} {M₂ : SEMultigraph V₂ E₂} {M₃ : SEMultigraph V₃ E₃}
@[simp, grind =] theorem map_src_apply (φ : M₁.Hom M₂) (e : E₁) :
    M₂.src (φ.toEdge e) = φ.toVert (M₁.src e) := φ.map_src e
@[simp, grind =] theorem map_tgt_apply (φ : M₁.Hom M₂) (e : E₁) :
    M₂.tgt (φ.toEdge e) = φ.toVert (M₁.tgt e) := φ.map_tgt e
@[simp, grind =] theorem map_dir_apply (φ : M₁.Hom M₂) (e : E₁) :
    M₂.dir (φ.toEdge e) = M₁.dir e := φ.map_dir e
/-- Identity homomorphism of an SE directed multigraph `M`. -/
def id (M : SEMultigraph V₁ E₁) : M.Hom M :=
  ⟨_root_.id, _root_.id, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp, grind =] theorem id_toVert (M : SEMultigraph V₁ E₁) : (Hom.id M).toVert = _root_.id := rfl
@[simp, grind =] theorem id_toEdge (M : SEMultigraph V₁ E₁) : (Hom.id M).toEdge = _root_.id := rfl
/-- Composition of SE directed multigraph homomorphisms. -/
def comp (ψ : M₂.Hom M₃) (φ : M₁.Hom M₂) : M₁.Hom M₃ :=
  ⟨ψ.toVert ∘ φ.toVert, ψ.toEdge ∘ φ.toEdge, fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩
@[simp, grind =] theorem comp_toVert (ψ : M₂.Hom M₃) (φ : M₁.Hom M₂) :
    (ψ.comp φ).toVert = ψ.toVert ∘ φ.toVert := rfl
@[simp, grind =] theorem comp_toEdge (ψ : M₂.Hom M₃) (φ : M₁.Hom M₂) :
    (ψ.comp φ).toEdge = ψ.toEdge ∘ φ.toEdge := rfl
@[simp, grind =] theorem comp_id (φ : M₁.Hom M₂) : φ.comp (Hom.id M₁) = φ := by ext <;> rfl
@[simp, grind =] theorem id_comp (φ : M₁.Hom M₂) : (Hom.id M₂).comp φ = φ := by ext <;> rfl
theorem comp_assoc {V₄ E₄ : Type*} {M₄ : SEMultigraph V₄ E₄}
    (χ : M₃.Hom M₄) (ψ : M₂.Hom M₃) (φ : M₁.Hom M₂) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := by ext <;> rfl
end Basic
end Hom
/-- A $\mathbb{Z}$-indexed sequence `tour : ℤ → E` is a **complete circuit** of `M` if `tour` is
bijective and `M.tgt (tour i) = M.src (tour (i + 1))` for all `i : ℤ`. -/
def IsCompleteCircuit {V E : Type*} (M : SEMultigraph V E) (tour : ℤ → E) : Prop :=
  Function.Bijective tour ∧ ∀ i : ℤ, M.tgt (tour i) = M.src (tour (i + 1))
theorem isCompleteCircuit_def {V E : Type*} (M : SEMultigraph V E) (tour : ℤ → E) :
    M.IsCompleteCircuit tour ↔
      Function.Bijective tour ∧ ∀ i : ℤ, M.tgt (tour i) = M.src (tour (i + 1)) := Iff.rfl
@[simp, grind =] theorem isCompleteCircuit_iff {V E : Type*} {M : SEMultigraph V E} {tour : ℤ → E} :
    M.IsCompleteCircuit tour ↔
      Function.Bijective tour ∧ ∀ i : ℤ, M.tgt (tour i) = M.src (tour (i + 1)) := Iff.rfl
/-- Pushing a complete circuit forward along an edge-bijective homomorphism yields a complete
circuit. -/
theorem Hom.isCompleteCircuit_comp {V₁ E₁ V₂ E₂ : Type*}
    {M₁ : SEMultigraph V₁ E₁} {M₂ : SEMultigraph V₂ E₂} (φ : M₁.Hom M₂)
    (hφ : Function.Bijective φ.toEdge) {tour : ℤ → E₁} (htour : M₁.IsCompleteCircuit tour) :
    M₂.IsCompleteCircuit (φ.toEdge ∘ tour) :=
  ⟨hφ.comp htour.1, fun i ↦ by simp [htour.2 i]⟩
/-- Ordered index set $I_v = \{i \in \mathbb{Z} \mid t(e_i) = v\}$ of edges arriving at `v`. -/
abbrev arrivalIndexSet {V E : Type*} (M : SEMultigraph V E) (tour : ℤ → E) (v : V) : Type :=
  {i : ℤ // M.tgt (tour i) = v}
/-- The **arrival word** $v_a = (d(e_i))_{i \in I_v}$ at vertex `v` along `tour`. -/
def arrivalWordSeq {V E : Type*} (M : SEMultigraph V E) (tour : ℤ → E) (v : V) :
    M.arrivalIndexSet tour v → SEDir := fun i ↦ M.dir (tour i.1)
theorem arrivalWordSeq_def {V E : Type*} (M : SEMultigraph V E) (tour : ℤ → E) (v : V) :
    M.arrivalWordSeq tour v = fun i ↦ M.dir (tour i.1) := rfl
@[simp, grind =] theorem arrivalWordSeq_apply {V E : Type*} (M : SEMultigraph V E)
    (tour : ℤ → E) (v : V) (i : M.arrivalIndexSet tour v) :
    M.arrivalWordSeq tour v i = M.dir (tour i.1) := rfl
/-- Ordered index set $\{i \in \mathbb{Z} \mid s(e_i) = v\}$ of edges departing from `v`. -/
abbrev departureIndexSet {V E : Type*} (M : SEMultigraph V E) (tour : ℤ → E) (v : V) : Type :=
  {i : ℤ // M.src (tour i) = v}
/-- The **departure word** $v_d = (d(e_i))_{s(e_i) = v}$ at vertex `v` along `tour`. -/
def departureWordSeq {V E : Type*} (M : SEMultigraph V E) (tour : ℤ → E) (v : V) :
    M.departureIndexSet tour v → SEDir := fun i ↦ M.dir (tour i.1)
theorem departureWordSeq_def {V E : Type*} (M : SEMultigraph V E) (tour : ℤ → E) (v : V) :
    M.departureWordSeq tour v = fun i ↦ M.dir (tour i.1) := rfl
@[simp, grind =] theorem departureWordSeq_apply {V E : Type*} (M : SEMultigraph V E)
    (tour : ℤ → E) (v : V) (i : M.departureIndexSet tour v) :
    M.departureWordSeq tour v i = M.dir (tour i.1) := rfl
end SEMultigraph

/-! ### Boundary graph, boundary tour, and boundary sequence of a Young diagram -/

/-- Condition for a south boundary edge $(x, y + 1) \to (x, y)$ in $b(\mu)$ (paper column `x`,
$0$-indexed row `y`, corresponding to Mathlib cell `(y, x) ∈ μ`). -/
def IsBoundarySouthStep (μ : YoungDiagram) (x y : ℕ) : Prop :=
  (x = 0 ∧ μ.colLen 0 ≤ y) ∨ (0 < x ∧ μ.rowLen y = x)
theorem isBoundarySouthStep_def (μ : YoungDiagram) (x y : ℕ) :
    IsBoundarySouthStep μ x y ↔ (x = 0 ∧ μ.colLen 0 ≤ y) ∨ (0 < x ∧ μ.rowLen y = x) := Iff.rfl
@[simp, grind =] theorem isBoundarySouthStep_iff {μ : YoungDiagram} {x y : ℕ} :
    IsBoundarySouthStep μ x y ↔ x = μ.rowLen y := by
  rw [isBoundarySouthStep_def]; refine ⟨?_, fun hx ↦ ?_⟩
  · rintro (⟨rfl, hy⟩ | ⟨_, hrow⟩)
    · exact (rowLen_eq_zero_of_colLen_le hy).symm
    · exact hrow.symm
  · rcases Nat.eq_zero_or_pos x with rfl | hxpos
    · refine Or.inl ⟨rfl, not_lt.mp fun hy ↦ ?_⟩
      have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hy); omega
    · exact Or.inr ⟨hxpos, hx.symm⟩
/-- Condition for an east boundary edge $(x, y) \to (x + 1, y)$ in $b(\mu)$ (paper column `x`,
$0$-indexed row `y`). -/
def IsBoundaryEastStep (μ : YoungDiagram) (x y : ℕ) : Prop :=
  (y = 0 ∧ μ.rowLen 0 ≤ x) ∨ (0 < y ∧ μ.rowLen y ≤ x ∧ x < μ.rowLen (y - 1))
theorem isBoundaryEastStep_def (μ : YoungDiagram) (x y : ℕ) :
    IsBoundaryEastStep μ x y ↔
      (y = 0 ∧ μ.rowLen 0 ≤ x) ∨ (0 < y ∧ μ.rowLen y ≤ x ∧ x < μ.rowLen (y - 1)) := Iff.rfl
@[simp, grind =] theorem isBoundaryEastStep_iff {μ : YoungDiagram} {x y : ℕ} :
    IsBoundaryEastStep μ x y ↔ y = μ.colLen x := by
  rw [isBoundaryEastStep_def]; rcases y with _ | k
  · simp only [Nat.lt_irrefl, false_and, or_false, true_and]
    refine ⟨fun hx ↦ (Nat.eq_zero_of_not_pos fun hc ↦ ?_).symm, fun hc ↦ not_lt.mp fun hr ↦ ?_⟩
    · have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hc); omega
    · have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hr); omega
  · simp only [Nat.succ_ne_zero, false_and, Nat.succ_pos, true_and, false_or, Nat.add_sub_cancel]
    refine ⟨fun ⟨hge, hlt⟩ ↦ ?_, fun hcol ↦ ?_⟩
    · have h1 : k + 1 ≤ μ.colLen x := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hlt)
      have h2 : μ.colLen x ≤ k + 1 :=
        not_lt.mp fun hc ↦ (not_lt.mpr hge) (mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hc))
      omega
    · exact ⟨not_lt.mp fun hr ↦ by have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hr); omega,
        mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega))⟩
/-- Edge carrier of the boundary graph $b(\mu)$ of a Young diagram `μ`. -/
inductive BoundaryEdge (μ : YoungDiagram) : Type
  | south (x y : ℕ) (h : IsBoundarySouthStep μ x y)
  | east (x y : ℕ) (h : IsBoundaryEastStep μ x y) deriving DecidableEq
/-- Source lattice point $(x, y) \in \mathbb{N}^2$ of a boundary edge. -/
def BoundaryEdge.srcPt {μ : YoungDiagram} : BoundaryEdge μ → ℕ × ℕ
  | .south x y _ => (x, y + 1) | .east x y _ => (x, y)
/-- Target lattice point $(x, y) \in \mathbb{N}^2$ of a boundary edge. -/
def BoundaryEdge.tgtPt {μ : YoungDiagram} : BoundaryEdge μ → ℕ × ℕ
  | .south x y _ => (x, y) | .east x y _ => (x + 1, y)
/-- Direction (`SEDir.south` or `SEDir.east`) of a boundary edge. -/
def BoundaryEdge.dir {μ : YoungDiagram} : BoundaryEdge μ → SEDir
  | .south _ _ _ => .south | .east _ _ _ => .east
@[simp, grind =] theorem BoundaryEdge.srcPt_south {μ : YoungDiagram} (x y : ℕ)
    (h : IsBoundarySouthStep μ x y) : (BoundaryEdge.south x y h).srcPt = (x, y + 1) := rfl
@[simp, grind =] theorem BoundaryEdge.srcPt_east {μ : YoungDiagram} (x y : ℕ)
    (h : IsBoundaryEastStep μ x y) : (BoundaryEdge.east x y h).srcPt = (x, y) := rfl
@[simp, grind =] theorem BoundaryEdge.tgtPt_south {μ : YoungDiagram} (x y : ℕ)
    (h : IsBoundarySouthStep μ x y) : (BoundaryEdge.south x y h).tgtPt = (x, y) := rfl
@[simp, grind =] theorem BoundaryEdge.tgtPt_east {μ : YoungDiagram} (x y : ℕ)
    (h : IsBoundaryEastStep μ x y) : (BoundaryEdge.east x y h).tgtPt = (x + 1, y) := rfl
@[simp, grind =] theorem BoundaryEdge.dir_south {μ : YoungDiagram} (x y : ℕ)
    (h : IsBoundarySouthStep μ x y) : (BoundaryEdge.south x y h).dir = .south := rfl
@[simp, grind =] theorem BoundaryEdge.dir_east {μ : YoungDiagram} (x y : ℕ)
    (h : IsBoundaryEastStep μ x y) : (BoundaryEdge.east x y h).dir = .east := rfl
theorem BoundaryEdge.tgtPt_sub_eq_srcPt_sub_add_one {μ : YoungDiagram} (e : BoundaryEdge μ) :
    (e.tgtPt.1 : ℤ) - (e.tgtPt.2 : ℤ) = (e.srcPt.1 : ℤ) - (e.srcPt.2 : ℤ) + 1 := by
  cases e <;> (simp; omega)
/-- Predicate for $p \in \mathbb{N}^2$ to lie in the vertex set $V(b(\mu))$. -/
def IsBoundaryVert (μ : YoungDiagram) (p : ℕ × ℕ) : Prop :=
  (∃ e : BoundaryEdge μ, e.srcPt = p) ∨ (∃ e : BoundaryEdge μ, e.tgtPt = p)
theorem isBoundaryVert_def (μ : YoungDiagram) (p : ℕ × ℕ) :
    IsBoundaryVert μ p ↔
      (∃ e : BoundaryEdge μ, e.srcPt = p) ∨ (∃ e : BoundaryEdge μ, e.tgtPt = p) := Iff.rfl
private theorem exists_boundaryEdge_srcPt_eq_tgtPt {μ : YoungDiagram} (e : BoundaryEdge μ) :
    ∃ e' : BoundaryEdge μ, e'.srcPt = e.tgtPt := by
  cases e with
  | south x y h =>
    have hx := isBoundarySouthStep_iff.mp h; rcases y with _ | y'
    · have hc0 : μ.colLen x = 0 := Nat.eq_zero_of_not_pos fun hc ↦ by
        have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hc); omega
      exact ⟨.east x 0 (isBoundaryEastStep_iff.mpr hc0.symm), rfl⟩
    · rcases eq_or_lt_of_le (hx ▸ μ.rowLen_anti y' (y' + 1) (Nat.le_succ y')) with heq | hlt
      · exact ⟨.south x y' (isBoundarySouthStep_iff.mpr heq), rfl⟩
      · exact ⟨.east x (y' + 1)
          (isBoundaryEastStep_def _ _ _ |>.mpr (Or.inr ⟨Nat.succ_pos _, hx.symm.le, hlt⟩)), rfl⟩
  | east x y h =>
    have hy := isBoundaryEastStep_iff.mp h; rcases y with _ | y'
    · have hcol := Nat.eq_zero_of_le_zero (hy ▸ μ.colLen_anti x (x + 1) (Nat.le_succ x))
      exact ⟨.east (x + 1) 0 (isBoundaryEastStep_iff.mpr hcol.symm), rfl⟩
    · have hlt : x < μ.rowLen y' := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega))
      have hge : μ.rowLen (y' + 1) ≤ x :=
        not_lt.mp fun hr ↦ by have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hr); omega
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt'
      · exact ⟨.south (x + 1) y' (isBoundarySouthStep_iff.mpr heq), rfl⟩
      · exact ⟨.east (x + 1) (y' + 1) (isBoundaryEastStep_def _ _ _ |>.mpr
          (Or.inr ⟨Nat.succ_pos _, hge.trans (Nat.le_succ x), hlt'⟩)), rfl⟩
/-- Vertex carrier $V(b(\mu))$ of the boundary graph $b(\mu)$ of a Young diagram `μ`. -/
abbrev BoundaryVert (μ : YoungDiagram) : Type := {p : ℕ × ℕ // IsBoundaryVert μ p}
/-- The **boundary graph** $b(\mu)$ of `μ` as an `SEMultigraph` on `BoundaryVert μ` and
`BoundaryEdge μ`. -/
def boundaryGraph (μ : YoungDiagram) : SEMultigraph (BoundaryVert μ) (BoundaryEdge μ) :=
  ⟨⟨fun e ↦ ⟨e.srcPt, Or.inl ⟨e, rfl⟩⟩, fun e ↦ ⟨e.tgtPt, Or.inr ⟨e, rfl⟩⟩⟩, BoundaryEdge.dir⟩
theorem boundaryGraph_def (μ : YoungDiagram) :
    boundaryGraph μ = ⟨⟨fun e ↦ ⟨e.srcPt, Or.inl ⟨e, rfl⟩⟩,
      fun e ↦ ⟨e.tgtPt, Or.inr ⟨e, rfl⟩⟩⟩, BoundaryEdge.dir⟩ := rfl
@[simp, grind =] theorem boundaryGraph_src_coe (μ : YoungDiagram) (e : BoundaryEdge μ) :
    ((boundaryGraph μ).src e : ℕ × ℕ) = e.srcPt := rfl
@[simp, grind =] theorem boundaryGraph_tgt_coe (μ : YoungDiagram) (e : BoundaryEdge μ) :
    ((boundaryGraph μ).tgt e : ℕ × ℕ) = e.tgtPt := rfl
@[simp, grind =] theorem boundaryGraph_dir (μ : YoungDiagram) (e : BoundaryEdge μ) :
    (boundaryGraph μ).dir e = e.dir := rfl
/-- The **index** $i(e) = x - y \in \mathbb{Z}$ of an edge $e \in E(b(\mu))$ at target $(x, y)$. -/
def boundaryEdgeIndex {μ : YoungDiagram} (e : BoundaryEdge μ) : ℤ :=
  (e.tgtPt.1 : ℤ) - (e.tgtPt.2 : ℤ)
theorem boundaryEdgeIndex_def {μ : YoungDiagram} (e : BoundaryEdge μ) :
    boundaryEdgeIndex e = (e.tgtPt.1 : ℤ) - (e.tgtPt.2 : ℤ) := rfl
@[simp, grind =] theorem boundaryEdgeIndex_south {μ : YoungDiagram} (x y : ℕ)
    (h : IsBoundarySouthStep μ x y) : boundaryEdgeIndex (.south x y h) = (x : ℤ) - (y : ℤ) := rfl
@[simp, grind =] theorem boundaryEdgeIndex_east {μ : YoungDiagram} (x y : ℕ)
    (h : IsBoundaryEastStep μ x y) : boundaryEdgeIndex (.east x y h) = (x : ℤ) + 1 - (y : ℤ) := by
  simp only [boundaryEdgeIndex, BoundaryEdge.tgtPt_east, Nat.cast_add, Nat.cast_one]
private theorem colGap_injective (μ : YoungDiagram) :
    Function.Injective (fun col : ℕ ↦ (col : ℤ) + 1 - (μ.colLen col : ℤ)) := fun c₁ c₂ h ↦ by
  dsimp only at h; rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
  · have := μ.colLen_anti c₁ c₂ hlt.le; omega
  · rfl
  · have := μ.colLen_anti c₂ c₁ hgt.le; omega
/-- `boundaryEdgeIndex` is a bijection from `BoundaryEdge μ` onto `ℤ`. -/
theorem bijective_boundaryEdgeIndex (μ : YoungDiagram) :
    Function.Bijective (boundaryEdgeIndex (μ := μ)) := by
  refine ⟨fun e₁ e₂ h ↦ ?_, fun z ↦ ?_⟩
  · cases e₁ with
    | south x₁ y₁ h₁ =>
      have hx₁ := isBoundarySouthStep_iff.mp h₁
      cases e₂ with
      | south x₂ y₂ h₂ =>
        have hx₂ := isBoundarySouthStep_iff.mp h₂
        simp only [boundaryEdgeIndex_south, hx₁, hx₂, ← intBetaNumber_apply] at h
        obtain rfl := μ.strictAnti_intBetaNumber.injective h; subst hx₁ hx₂; rfl
      | east x₂ y₂ h₂ =>
        simp only [boundaryEdgeIndex_south, boundaryEdgeIndex_east, hx₁,
          isBoundaryEastStep_iff.mp h₂] at h
        have := μ.rowLen_add_colLen_ne_add_add_one y₁ x₂; omega
    | east x₁ y₁ h₁ =>
      have hy₁ := isBoundaryEastStep_iff.mp h₁
      cases e₂ with
      | south x₂ y₂ h₂ =>
        simp only [boundaryEdgeIndex_east, boundaryEdgeIndex_south, hy₁,
          isBoundarySouthStep_iff.mp h₂] at h
        have := μ.rowLen_add_colLen_ne_add_add_one y₂ x₁; omega
      | east x₂ y₂ h₂ =>
        have hy₂ := isBoundaryEastStep_iff.mp h₂
        simp only [boundaryEdgeIndex_east, hy₁, hy₂] at h
        obtain rfl := colGap_injective μ h; subst hy₁ hy₂; rfl
  · classical
    have hex : ∃ k : ℕ, μ.intBetaNumber k ≤ z := ⟨μ.colLen 0 + (-z).toNat, by
      rw [μ.intBetaNumber_eq_neg_of_colLen_le (Nat.le_add_right _ _)]; omega⟩
    let k₀ := Nat.find hex; have hk₀ : μ.intBetaNumber k₀ ≤ z := Nat.find_spec hex
    rcases eq_or_lt_of_le hk₀ with heq | hlt
    · exact ⟨.south (μ.rowLen k₀) k₀ (isBoundarySouthStep_iff.mpr rfl),
        by simpa [intBetaNumber_apply] using heq⟩
    · rw [intBetaNumber_apply] at hlt; let j₀ := (z + (k₀ : ℤ) - 1).toNat
      have hj₀ : (j₀ : ℤ) = z + (k₀ : ℤ) - 1 := Int.toNat_of_nonneg (by omega)
      have hcol_le : μ.colLen j₀ ≤ k₀ :=
        not_lt.mp (mt mem_iff_lt_colLen.mpr (by rw [mem_iff_lt_rowLen]; omega))
      have hk₀_le : k₀ ≤ μ.colLen j₀ := by
        rcases eq_or_ne k₀ 0 with hk0 | hkpos
        · omega
        · have hprev := Nat.find_min hex (by omega : k₀ - 1 < k₀); rw [intBetaNumber_apply] at hprev
          have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega : j₀ < μ.rowLen (k₀ - 1)))
          omega
      exact ⟨.east j₀ k₀ (isBoundaryEastStep_iff.mpr (le_antisymm hk₀_le hcol_le)),
        by simp only [boundaryEdgeIndex_east]; omega⟩
/-- Canonical equivalence `BoundaryEdge μ ≃ ℤ` induced by `boundaryEdgeIndex`. -/
noncomputable def boundaryEdgeEquivInt (μ : YoungDiagram) : BoundaryEdge μ ≃ ℤ :=
  Equiv.ofBijective boundaryEdgeIndex (bijective_boundaryEdgeIndex μ)
@[simp, grind =] theorem boundaryEdgeEquivInt_apply (μ : YoungDiagram) (e : BoundaryEdge μ) :
    boundaryEdgeEquivInt μ e = boundaryEdgeIndex e := rfl
/-- The **boundary tour** $(e_i)_{i \in \mathbb{Z}}$ of $b(\mu)$ ordered by `boundaryEdgeIndex`. -/
noncomputable def boundaryTour (μ : YoungDiagram) : ℤ → BoundaryEdge μ :=
  (boundaryEdgeEquivInt μ).symm
theorem boundaryTour_def (μ : YoungDiagram) : boundaryTour μ = (boundaryEdgeEquivInt μ).symm := rfl
@[simp, grind =] theorem boundaryEdgeIndex_boundaryTour (μ : YoungDiagram) (i : ℤ) :
    boundaryEdgeIndex (boundaryTour μ i) = i := (boundaryEdgeEquivInt μ).apply_symm_apply i
@[simp, grind =] theorem boundaryTour_boundaryEdgeIndex {μ : YoungDiagram} (e : BoundaryEdge μ) :
    boundaryTour μ (boundaryEdgeIndex e) = e := (boundaryEdgeEquivInt μ).symm_apply_apply e
/-- The boundary tour `μ.boundaryTour` is a complete circuit of `μ.boundaryGraph`. -/
theorem isCompleteCircuit_boundaryTour (μ : YoungDiagram) :
    (boundaryGraph μ).IsCompleteCircuit (boundaryTour μ) := by
  refine ⟨(boundaryEdgeEquivInt μ).symm.bijective, fun i ↦ Subtype.ext ?_⟩
  obtain ⟨e', he'⟩ := exists_boundaryEdge_srcPt_eq_tgtPt (boundaryTour μ i)
  have hidx : boundaryEdgeIndex e' = i + 1 := by
    rw [boundaryEdgeIndex_def, e'.tgtPt_sub_eq_srcPt_sub_add_one, he',
      ← boundaryEdgeIndex_def, boundaryEdgeIndex_boundaryTour]
  simp [show boundaryTour μ (i + 1) = e' by rw [← hidx, boundaryTour_boundaryEdgeIndex], he']
/-- The **boundary sequence** $(d_i)_{i \in \mathbb{Z}}$ of `μ` along `μ.boundaryTour`. -/
noncomputable def boundarySeq (μ : YoungDiagram) : ℤ → SEDir :=
  fun i ↦ (boundaryGraph μ).dir (boundaryTour μ i)
theorem boundarySeq_def (μ : YoungDiagram) :
    boundarySeq μ = fun i ↦ (boundaryGraph μ).dir (boundaryTour μ i) := rfl
@[grind =] theorem boundarySeq_apply (μ : YoungDiagram) (i : ℤ) :
    boundarySeq μ i = (boundaryTour μ i).dir := rfl
/-- Bridge to `YoungDiagram.intBetaNumber`: `μ.boundarySeq i = .south` iff
`i ∈ Set.range μ.intBetaNumber`. -/
theorem boundarySeq_eq_south_iff (μ : YoungDiagram) (i : ℤ) :
    boundarySeq μ i = .south ↔ i ∈ Set.range μ.intBetaNumber := by
  rw [boundarySeq_apply]; refine ⟨fun hdir ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · obtain ⟨e, rfl⟩ : ∃ e, boundaryEdgeIndex e = i := ⟨boundaryTour μ i, by simp⟩
    rw [boundaryTour_boundaryEdgeIndex] at hdir; cases e with
    | south x y h => exact ⟨y, by simp [isBoundarySouthStep_iff.mp h, intBetaNumber_apply]⟩
    | east _ _ _ => cases hdir
  · rw [← hy, ← show boundaryEdgeIndex (.south (μ.rowLen y) y (isBoundarySouthStep_iff.mpr rfl)) =
      μ.intBetaNumber y by simp [intBetaNumber_apply], boundaryTour_boundaryEdgeIndex]; rfl
theorem boundarySeq_eq_east_iff (μ : YoungDiagram) (i : ℤ) :
    boundarySeq μ i = .east ↔ i ∉ Set.range μ.intBetaNumber := by
  rw [← SEDir.ne_south_iff, not_iff_not, boundarySeq_eq_south_iff]
theorem boundarySeq_eq_east_iff_exists_colLen (μ : YoungDiagram) (i : ℤ) :
    boundarySeq μ i = .east ↔ ∃ x : ℕ, i = (x : ℤ) + 1 - (μ.colLen x : ℤ) := by
  rw [boundarySeq_apply]; refine ⟨fun hdir ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · obtain ⟨e, rfl⟩ : ∃ e, boundaryEdgeIndex e = i := ⟨boundaryTour μ i, by simp⟩
    rw [boundaryTour_boundaryEdgeIndex] at hdir; cases e with
    | south _ _ _ => cases hdir
    | east x y h => exact ⟨x, by simp [isBoundaryEastStep_iff.mp h]⟩
  · rw [hx, ← show boundaryEdgeIndex (.east x (μ.colLen x) (isBoundaryEastStep_iff.mpr rfl)) =
      (x : ℤ) + 1 - (μ.colLen x : ℤ) by simp, boundaryTour_boundaryEdgeIndex]; rfl
@[grind =] theorem boundarySeq_intBetaNumber (μ : YoungDiagram) (y : ℕ) :
    boundarySeq μ (μ.intBetaNumber y) = .south := (boundarySeq_eq_south_iff μ _).mpr ⟨y, rfl⟩
@[simp, grind =] theorem boundarySeq_colGap (μ : YoungDiagram) (x : ℕ) :
    boundarySeq μ ((x : ℤ) + 1 - (μ.colLen x : ℤ)) = .east :=
  (boundarySeq_eq_east_iff_exists_colLen μ _).mpr ⟨x, rfl⟩
@[simp, grind =] theorem boundarySeq_bot (i : ℤ) :
    boundarySeq (⊥ : YoungDiagram) i = if i ≤ 0 then .south else .east := by
  split_ifs with hi
  · rw [boundarySeq_eq_south_iff, ← shiftedBetaSet_zero, shiftedBetaSet_bot]; exact hi
  · rw [boundarySeq_eq_east_iff, ← shiftedBetaSet_zero, shiftedBetaSet_bot]; exact hi
theorem boundarySeq_injective : Function.Injective boundarySeq := fun _ _ h ↦
  (shiftedBetaSet_inj.mp <| by
    rw [shiftedBetaSet_zero, shiftedBetaSet_zero]
    ext i; rw [← boundarySeq_eq_south_iff, ← boundarySeq_eq_south_iff, h]).2
theorem isEventuallySE_boundarySeq (μ : YoungDiagram) : SEDir.IsEventuallySE (boundarySeq μ) := by
  rw [SEDir.isEventuallySE_iff_isMayaSet, show {j : ℤ | boundarySeq μ j = .south} =
    μ.shiftedBetaSet 0 by rw [shiftedBetaSet_zero]; ext j; exact boundarySeq_eq_south_iff μ j]
  exact Abacus.isMayaSet_shiftedBetaSet 0 μ
/-- Every Young diagram's boundary sequence has charge `0`. -/
@[simp, grind =] theorem charge_boundarySeq (μ : YoungDiagram) :
    SEDir.charge (boundarySeq μ) = 0 := by
  set N := μ.colLen 0
  rw [(isEventuallySE_boundarySeq μ).charge_eq_kCharge (-(N : ℤ)), SEDir.kCharge_def]
  have heast : Nat.card {j : ℤ // boundarySeq μ j = .east ∧ j ≤ -(N : ℤ)} = 0 := by
    refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨j, hjE, hjN⟩ ↦ ?_⟩)
    have hβ := μ.intBetaNumber_eq_neg_of_colLen_le (by omega : N ≤ (-j).toNat)
    rw [Int.toNat_of_nonneg (by omega), neg_neg] at hβ
    exact absurd (hjE.symm.trans (hβ ▸ boundarySeq_intBetaNumber μ (-j).toNat)) (by decide)
  have hsouth : Nat.card {j : ℤ // boundarySeq μ j = .south ∧ -(N : ℤ) < j} = N :=
    (Nat.card_congr
      { toFun := fun x ↦
          let hex := (boundarySeq_eq_south_iff μ x.1).mp x.2.1
          ⟨hex.choose, not_le.mp fun hge ↦ by
            have hneg := μ.intBetaNumber_eq_neg_of_colLen_le hge
            have := x.2.2; rw [hex.choose_spec] at hneg; omega⟩
        invFun := fun i : Fin N ↦ ⟨μ.intBetaNumber i.1, boundarySeq_intBetaNumber μ i.1, by
          have := i.2; rw [intBetaNumber_apply]; omega⟩
        left_inv := fun x ↦ Subtype.ext ((boundarySeq_eq_south_iff μ x.1).mp x.2.1).choose_spec
        right_inv := fun i ↦ Fin.ext <| μ.strictAnti_intBetaNumber.injective
          (show ∃ k, μ.intBetaNumber k = μ.intBetaNumber i.1 from ⟨i.1, rfl⟩).choose_spec }).trans
      (Nat.card_fin N)
  rw [heast, hsouth]; omega
/-- `D : ℤ → SEDir` is `μ.boundarySeq` for some `μ` iff `D` is eventually SE with charge `0`. -/
theorem exists_boundarySeq_eq_iff (D : ℤ → SEDir) :
    (∃ μ : YoungDiagram, boundarySeq μ = D) ↔ SEDir.IsEventuallySE D ∧ SEDir.charge D = 0 := by
  refine ⟨fun ⟨μ, hμ⟩ ↦ hμ ▸ ⟨isEventuallySE_boundarySeq μ, charge_boundarySeq μ⟩,
    fun ⟨hD, hch⟩ ↦ ?_⟩
  obtain ⟨⟨b, μ⟩, hbμ, -⟩ :=
    (SEDir.isEventuallySE_iff_isMayaSet.mp hD).existsUnique_shiftedBetaSet
  have hD_eq : ∀ j : ℤ, D j = boundarySeq μ (j - b) := fun j ↦ SEDir.eq_iff_eq_south.mpr <| by
    rw [boundarySeq_eq_south_iff μ]
    have hmem := Set.ext_iff.mp hbμ j
    simp only [mem_shiftedBetaSet_iff, Set.mem_ofPred_eq] at hmem
    exact ⟨fun hDj ↦ let ⟨i, hi⟩ := hmem.mpr hDj; ⟨i, by omega⟩,
      fun ⟨i, hi⟩ ↦ hmem.mp ⟨i, by omega⟩⟩
  have hb0 : b = 0 := by
    have hch' := congrArg SEDir.charge (funext hD_eq)
    rw [hch, (isEventuallySE_boundarySeq μ).charge_sub_shift, charge_boundarySeq μ] at hch'; omega
  subst hb0; exact ⟨μ, funext fun j ↦ by simpa using (hD_eq j).symm⟩
/-- Canonical equivalence between `YoungDiagram` and charge-zero eventually SE sequences. -/
noncomputable def boundarySeqEquiv :
    YoungDiagram ≃ {D : ℤ → SEDir // SEDir.IsEventuallySE D ∧ SEDir.charge D = 0} :=
  Equiv.ofBijective
    (fun μ ↦ ⟨boundarySeq μ, isEventuallySE_boundarySeq μ, charge_boundarySeq μ⟩)
    ⟨fun _ _ h ↦ boundarySeq_injective (congrArg Subtype.val h),
      fun ⟨D, hD⟩ ↦ let ⟨μ, hμ⟩ := (exists_boundarySeq_eq_iff D).mpr hD; ⟨μ, Subtype.ext hμ⟩⟩
@[simp, grind =] theorem boundarySeqEquiv_apply_coe (μ : YoungDiagram) :
    (boundarySeqEquiv μ : ℤ → SEDir) = boundarySeq μ := rfl
@[simp, grind =] theorem boundarySeq_boundarySeqEquiv_symm
    (D : {D : ℤ → SEDir // SEDir.IsEventuallySE D ∧ SEDir.charge D = 0}) :
    boundarySeq (boundarySeqEquiv.symm D) = D.1 :=
  congrArg Subtype.val (boundarySeqEquiv.apply_symm_apply D)

/-! ### Anatomy of a Young diagram: hand, foot, hook length, rim hooks, and $c$-cores -/

/-- The **foot index** $(col + 1) - \mu'_{col} \in \mathbb{Z}$ of the cell `(row, col)` in `μ`. -/
def footIndex (μ : YoungDiagram) : ℕ → ℕ → ℤ := fun _ col ↦ (col : ℤ) + 1 - (μ.colLen col : ℤ)
/-- The **hand index** $\mu_{row} - row \in \mathbb{Z}$ of the cell `(row, col)` in `μ`. -/
def handIndex (μ : YoungDiagram) : ℕ → ℕ → ℤ := fun row _ ↦ (μ.rowLen row : ℤ) - (row : ℤ)
theorem footIndex_def (μ : YoungDiagram) (row col : ℕ) :
    footIndex μ row col = (col : ℤ) + 1 - (μ.colLen col : ℤ) := rfl
theorem handIndex_def (μ : YoungDiagram) (row col : ℕ) :
    handIndex μ row col = (μ.rowLen row : ℤ) - (row : ℤ) := rfl
@[simp, grind =] theorem footIndex_apply (μ : YoungDiagram) (row col : ℕ) :
    footIndex μ row col = (col : ℤ) + 1 - (μ.colLen col : ℤ) := rfl
@[simp, grind =] theorem handIndex_apply (μ : YoungDiagram) (row col : ℕ) :
    handIndex μ row col = (μ.rowLen row : ℤ) - (row : ℤ) := rfl
theorem handIndex_eq_intBetaNumber (μ : YoungDiagram) (row col : ℕ) :
    handIndex μ row col = μ.intBetaNumber row := by rw [handIndex_apply, intBetaNumber_apply]
/-- For `(row, col) ∈ μ`, its foot index is strictly less than its hand index. -/
theorem footIndex_lt_handIndex {μ : YoungDiagram} {row col : ℕ} (h : (row, col) ∈ μ) :
    footIndex μ row col < handIndex μ row col := by
  have := mem_iff_lt_rowLen.mp h; have := mem_iff_lt_colLen.mp h
  simp only [footIndex_apply, handIndex_apply]; omega
theorem boundarySeq_footIndex (μ : YoungDiagram) (row col : ℕ) :
    boundarySeq μ (footIndex μ row col) = .east := boundarySeq_colGap μ col
theorem boundarySeq_handIndex (μ : YoungDiagram) (row col : ℕ) :
    boundarySeq μ (handIndex μ row col) = .south := by
  rw [handIndex_eq_intBetaNumber]; exact boundarySeq_intBetaNumber μ row
/-- For `(row, col) ∈ μ`, `handIndex - footIndex` equals `μ.hookLength (row, col)`. -/
theorem handIndex_sub_footIndex {μ : YoungDiagram} {row col : ℕ} (h : (row, col) ∈ μ) :
    handIndex μ row col - footIndex μ row col = (μ.hookLength (row, col) : ℤ) := by
  rw [handIndex_eq_intBetaNumber, footIndex_apply]; exact μ.hookLength_int_eq_intBetaNumber_sub h
/-- Explicit bijection between `μ.cells` and inversions of `μ.boundarySeq` via
`(footIndex, handIndex)`. -/
noncomputable def cellsEquivBoundaryInversions (μ : YoungDiagram) :
    μ.cells ≃
      {p : ℤ × ℤ // p.1 < p.2 ∧ boundarySeq μ p.1 = .east ∧ boundarySeq μ p.2 = .south} :=
  ⟨fun x ↦ ⟨(footIndex μ x.1.1 x.1.2, handIndex μ x.1.1 x.1.2),
      footIndex_lt_handIndex ((mem_cells _).mp x.2),
      boundarySeq_footIndex μ x.1.1 x.1.2, boundarySeq_handIndex μ x.1.1 x.1.2⟩,
   fun p ↦
    let hcol := (boundarySeq_eq_east_iff_exists_colLen μ p.1.1).mp p.2.2.1
    let hrow := (boundarySeq_eq_south_iff μ p.1.2).mp p.2.2.2
    ⟨(hrow.choose, hcol.choose), (mem_cells _).mpr <| by
      by_contra hnot
      have := not_lt.mp (mt mem_iff_lt_rowLen.mpr hnot)
      have := not_lt.mp (mt mem_iff_lt_colLen.mpr hnot)
      have hp1 := hcol.choose_spec; have hp2 := hrow.choose_spec
      rw [intBetaNumber_apply] at hp2; have := p.2.1; omega⟩,
   fun x ↦ by
    ext <;> dsimp only
    · have hrow : ∃ r : ℕ, μ.intBetaNumber r = handIndex μ x.1.1 x.1.2 :=
        ⟨x.1.1, (handIndex_eq_intBetaNumber μ x.1.1 x.1.2).symm⟩
      exact μ.strictAnti_intBetaNumber.injective
        (hrow.choose_spec.trans (handIndex_eq_intBetaNumber μ x.1.1 x.1.2))
    · exact colGap_injective μ
        (show ∃ c : ℕ, footIndex μ x.1.1 x.1.2 = (c : ℤ) + 1 - (μ.colLen c : ℤ) from
          ⟨x.1.2, rfl⟩).choose_spec.symm,
   fun p ↦ Subtype.ext <| Prod.ext
      (((boundarySeq_eq_east_iff_exists_colLen μ p.1.1).mp p.2.2.1).choose_spec.symm)
      (by dsimp only; rw [handIndex_eq_intBetaNumber]
          exact ((boundarySeq_eq_south_iff μ p.1.2).mp p.2.2.2).choose_spec)⟩
@[simp, grind =] theorem cellsEquivBoundaryInversions_apply_coe (μ : YoungDiagram) (x : μ.cells) :
    (cellsEquivBoundaryInversions μ x : ℤ × ℤ) =
      (footIndex μ x.1.1 x.1.2, handIndex μ x.1.1 x.1.2) := rfl
@[simp, grind =] theorem invCount_boundarySeq (μ : YoungDiagram) :
    SEDir.invCount (boundarySeq μ) = μ.card := by
  rw [SEDir.invCount_def, ← Nat.card_congr (cellsEquivBoundaryInversions μ),
    Nat.card_eq_fintype_card, Fintype.card_coe]
/-- Equivalence between cells of `μ` of hook length `c` and boundary inversions `(i, j)` with
`j = i + c`. -/
noncomputable def cellsHookLengthEquivBoundaryInversions (μ : YoungDiagram) (c : ℕ) :
    {x : ℕ × ℕ // x ∈ μ ∧ μ.hookLength x = c} ≃
      {p : ℤ × ℤ //
        p.1 < p.2 ∧ boundarySeq μ p.1 = .east ∧ boundarySeq μ p.2 = .south ∧
          p.2 = p.1 + (c : ℤ)} :=
  ({ toFun := fun x ↦ ⟨⟨x.1, (mem_cells _).mpr x.2.1⟩, x.2.2⟩
     invFun := fun x ↦ ⟨x.1.1, ⟨(mem_cells _).mp x.1.2, x.2⟩⟩
     left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :
    {x : ℕ × ℕ // x ∈ μ ∧ μ.hookLength x = c} ≃ {x : μ.cells // μ.hookLength x.1 = c}).trans <|
    ((cellsEquivBoundaryInversions μ).subtypeEquiv
      (q := fun p : SEDir.InversionSet (boundarySeq μ) ↦ p.1.2 = p.1.1 + (c : ℤ))
      fun ⟨⟨r, col⟩, hx⟩ ↦ by
        have := handIndex_sub_footIndex ((mem_cells _).mp hx)
        change μ.hookLength (r, col) = c ↔ handIndex μ r col = footIndex μ r col + (c : ℤ)
        omega).trans
    ⟨fun q ↦ ⟨q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2, q.2⟩,
      fun p ↦ ⟨⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1⟩, p.2.2.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- For `0 < c`, cells of `μ` of hook length `c` correspond bijectively to indices `i : ℤ` with
`μ.boundarySeq i = .east` and `μ.boundarySeq (i + c) = .south`. -/
noncomputable def cellsHookLengthEquivBoundaryStepInversions (μ : YoungDiagram) {c : ℕ}
    (hc : 0 < c) :
    {x : ℕ × ℕ // x ∈ μ ∧ μ.hookLength x = c} ≃
      {i : ℤ // boundarySeq μ i = .east ∧ boundarySeq μ (i + (c : ℤ)) = .south} :=
  (cellsHookLengthEquivBoundaryInversions μ c).trans
    ⟨fun p ↦ ⟨p.1.1, p.2.2.1, p.2.2.2.2 ▸ p.2.2.2.1⟩,
      fun i ↦ ⟨(i.1, i.1 + (c : ℤ)), by omega, i.2.1, i.2.2, rfl⟩,
      fun p ↦ Subtype.ext (Prod.ext rfl p.2.2.2.2.symm), fun _ ↦ rfl⟩
/-- Bijection between boxes of hook length `c` in `μ` and rim-hook subdiagrams `ν` of `μ` with
`μ.card - ν.card = c`. -/
def cellsHookLengthEquivIsRimHookSub (μ : YoungDiagram) (c : ℕ) :
    {x : ℕ × ℕ // x ∈ μ ∧ μ.hookLength x = c} ≃
      {ν : YoungDiagram // μ.IsRimHook ν ∧ μ.card - ν.card = c} :=
  (Equiv.subtypeEquivRight fun _ ↦ by simp only [Finset.mem_filter, mem_cells]).symm.trans
    ((μ.cellsHookLengthEquivRimHook c).trans (Equiv.subtypeEquivRight fun ν ↦ by
      simp only [Finset.mem_filter, mem_rimHookSubdiagrams]
      exact ⟨fun ⟨hr, _⟩ ↦ ⟨hr, by omega⟩, fun ⟨hr, _⟩ ↦ ⟨hr, by have := hr.card_lt; omega⟩⟩))

end Papers.arxiv_2208_09310
end
