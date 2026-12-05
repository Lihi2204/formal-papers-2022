module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgio Carugno, Pierpaolo Vivo, Francesco
   Coghi, "Graph-combinatorial approach for large deviations of Markov chains", arXiv:2201.00582
   (v1), https://arxiv.org/abs/2201.00582, DOI: https://doi.org/10.1088/1751-8121/ac79e6.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_00582.CombinatorialWalks

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate

/-!
# BEST and Matrix-Tree Enumeration of Cycle and Path Walk Counts

Proves the edge-permutation bijections between Eulerian tours on `countMultigraph T` (or
`closingMultigraph T F v₀`) and ordered edge sequences realizing walks with jump count matrix `T`,
yielding the exact BEST + Matrix-Tree counting identities for `cycleWalkCount` and `pathWalkCount`
when every vertex has positive degree.

## Main declarations

* `Papers.arxiv_2201_00582.cycleWalkCount_mul_prod_factorial_eq_det`: BEST + Matrix-Tree
  counting identity for closed walks `Θ_T^{cycle} · ∏_{i,j} T_{ij}!`.
* `Papers.arxiv_2201_00582.pathWalkCount_mul_prod_factorial_eq_det`: BEST + Matrix-Tree
  counting identity for open walks `Θ_T^{path} · ∏_{i,j} T_{ij}!`.

## Source correspondence

* `arXiv:2201.00582v1` (`Main_Combinatorial.tex`), Section 3.2: `eq:Best`, `eq:matrixtreetheorem`,
  `eq:connectionGTMT`, and `eq:ThetaFin` (lines 287–324).
-/

namespace Papers.arxiv_2201_00582

open Finset Matrix

public section

section BESTWalkEnumeration

variable {V : Type*}

private theorem finRotate_pow_zero {m : ℕ} (k : Fin (m + 1)) :
    (finRotate (m + 1) ^ k.1) 0 = k := by
  rcases k with ⟨k, hk⟩; induction k with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.lt_of_succ_lt hk),
      finRotate_of_lt (Nat.lt_of_succ_lt_succ hk)]

private abbrev EdgeSeq (T : Matrix V V ℕ) (v₀ F : V) (m : ℕ) : Type _ :=
  {φ : Fin (m + 1) ≃ (Σ p : V × V, Fin (T p.1 p.2)) //
    (∀ k : Fin m, (φ k.castSucc).1.2 = (φ k.succ).1.1) ∧
      (φ 0).1.1 = v₀ ∧ (φ (Fin.last m)).1.2 = F}

private theorem finCongr_symm_finRotate {a b : ℕ} (h : a = b) (j : Fin b) :
    finCongr h.symm (finRotate b j) = finRotate a (finCongr h.symm j) := by subst h; rfl

private theorem tourEdgeEquiv_finCongr_step {V E : Type*} [Fintype E]
    {G : DirectedMultigraph V E} {σ : Equiv.Perm E} (hσ : G.IsEulerianCycle σ) (e₀ : E)
    {N : ℕ} (hcard : Fintype.card E = N + 1) (j : Fin (N + 1)) :
    ((finCongr hcard.symm).trans (DirectedMultigraph.tourEdgeEquiv hσ e₀))
      (finRotate (N + 1) j) =
      σ (((finCongr hcard.symm).trans (DirectedMultigraph.tourEdgeEquiv hσ e₀)) j) := by
  dsimp only [Equiv.trans_apply]; rw [finCongr_symm_finRotate hcard j]
  have happ := DFunLike.congr_fun (DirectedMultigraph.tourEdgeEquiv_permCongr_finRotate hσ e₀)
    (DirectedMultigraph.tourEdgeEquiv hσ e₀ (finCongr hcard.symm j))
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply] at happ; exact happ

private theorem tourEdgeEquiv_finCongr_permCongr_finRotate {V E : Type*} [Fintype E]
    {G : DirectedMultigraph V E} {N : ℕ} (hcard : Fintype.card E = N + 1)
    (φ : Fin (N + 1) ≃ E) (hcyc : G.IsEulerianCycle (φ.permCongr (finRotate (N + 1)))) :
    (finCongr hcard.symm).trans (DirectedMultigraph.tourEdgeEquiv hcyc (φ 0)) = φ := by
  have hpow : ∀ r : ℕ, ((φ.permCongr (finRotate (N + 1))) ^ r) (φ 0) =
      φ ((finRotate (N + 1) ^ r) 0) := by
    intro r; induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply,
        Equiv.permCongr_apply, Equiv.symm_apply_apply]
  ext j; dsimp only [Equiv.trans_apply, DirectedMultigraph.tourEdgeEquiv_apply]
  rw [hpow]; exact congrArg φ (finRotate_pow_zero j)

private noncomputable def tourAtEquivEdgeSeq [Fintype V]
    (T : Matrix V V ℕ) (v₀ : V) (m : ℕ)
    (hcard : Fintype.card (Σ p : V × V, Fin (T p.1 p.2)) = m + 1) :
    {t : (countMultigraph T).RootedEulerianTour // (countMultigraph T).src t.start = v₀} ≃
      EdgeSeq T v₀ v₀ m where
  toFun t :=
    let φ := (finCongr hcard.symm).trans
      (DirectedMultigraph.tourEdgeEquiv t.1.isEulerianCycle t.1.start)
    have h0 : φ 0 = t.1.start :=
      DirectedMultigraph.tourEdgeEquiv_zero t.1.isEulerianCycle t.1.start
        (hcard ▸ Nat.zero_lt_succ m)
    ⟨φ,
      ⟨fun k ↦ by
        have hinc := t.1.isEulerianCycle.2 (φ k.castSucc)
        have hstep := tourEdgeEquiv_finCongr_step t.1.isEulerianCycle t.1.start hcard k.castSucc
        have hrot : finRotate (m + 1) k.castSucc = k.succ := by
          apply Fin.ext; change (finRotate (m + 1) ⟨k.1, Nat.lt_succ_of_lt k.2⟩).1 = k.1 + 1
          rw [finRotate_of_lt k.2]
        rw [hrot] at hstep; exact hstep ▸ hinc,
       h0 ▸ t.2,
       by
        have hinc := t.1.isEulerianCycle.2 (φ (Fin.last m))
        have hstep := tourEdgeEquiv_finCongr_step t.1.isEulerianCycle t.1.start hcard (Fin.last m)
        rw [finRotate_last, h0] at hstep; exact (hstep ▸ hinc).trans t.2⟩⟩
  invFun φ :=
    ⟨⟨φ.1 0, φ.1.permCongr (finRotate (m + 1)),
      ⟨by rw [Equiv.orbitCount_permCongr, TauCeti.orbitCount_finRotate]; simp,
       fun e ↦ by
        obtain ⟨k, rfl⟩ := φ.1.surjective e
        simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, countMultigraph_tgt,
          countMultigraph_src]
        by_cases hk : k.1 < m
        · rw [finRotate_of_lt hk]; exact φ.2.1 ⟨k.1, hk⟩
        · have hlast : k = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
          subst hlast; rw [finRotate_last]; exact φ.2.2.2.trans φ.2.2.1.symm⟩⟩,
     φ.2.2.1⟩
  left_inv t := by
    apply Subtype.ext; ext1
    · exact DirectedMultigraph.tourEdgeEquiv_zero t.1.isEulerianCycle t.1.start
        (hcard ▸ Nat.zero_lt_succ m)
    · apply Equiv.ext; intro e
      let φ := (finCongr hcard.symm).trans
        (DirectedMultigraph.tourEdgeEquiv t.1.isEulerianCycle t.1.start)
      obtain ⟨k, rfl⟩ := φ.surjective e
      have hstep := tourEdgeEquiv_finCongr_step t.1.isEulerianCycle t.1.start hcard k
      have lhs : ((φ.permCongr (finRotate (m + 1))) (φ k)) = φ (finRotate (m + 1) k) := by
        rw [Equiv.permCongr_apply, φ.symm_apply_apply]
      exact lhs.trans hstep
  right_inv φ := Subtype.ext (tourEdgeEquiv_finCongr_permCongr_finRotate hcard φ.1 _)

private def liftEdgeEquiv {α : Type*} {m : ℕ} (φ : Fin (m + 1) ≃ α) :
    Fin (m + 1 + 1) ≃ Option α where
  toFun := Fin.cases none (fun k ↦ some (φ k))
  invFun := fun o ↦ Option.elim o (0 : Fin (m + 1 + 1)) (fun e ↦ (φ.symm e).succ)
  left_inv := Fin.cases rfl (fun k ↦ by simp)
  right_inv := Option.rec rfl (fun e ↦ by simp)

private def unliftEdgeEquiv {α : Type*} {m : ℕ}
    (φ_opt : Fin (m + 1 + 1) ≃ Option α) (h0 : φ_opt 0 = none) :
    Fin (m + 1) ≃ α where
  toFun k := (φ_opt k.succ).get (Option.isSome_iff_ne_none.mpr fun h ↦
    Fin.succ_ne_zero k (φ_opt.injective (h.trans h0.symm)))
  invFun e := (φ_opt.symm (some e)).pred fun h ↦ by
    have h1 := congrArg φ_opt h; rw [φ_opt.apply_symm_apply, h0] at h1
    exact absurd h1 (Option.some_ne_none e)
  left_inv k := by
    apply Fin.ext; simp only [Fin.val_pred]
    have hsome : φ_opt k.succ = some ((φ_opt k.succ).get (Option.isSome_iff_ne_none.mpr fun h ↦
        Fin.succ_ne_zero k (φ_opt.injective (h.trans h0.symm)))) := (Option.some_get _).symm
    have h2 : φ_opt.symm (some _) = k.succ :=
      φ_opt.injective ((φ_opt.apply_symm_apply _).trans hsome.symm)
    rw [h2, Fin.val_succ, Nat.add_sub_cancel]
  right_inv e := by
    apply Option.some.inj; dsimp only; rw [Option.some_get, Fin.succ_pred, φ_opt.apply_symm_apply]

private theorem liftEdgeEquiv_unliftEdgeEquiv {α : Type*} {m : ℕ}
    (φ_opt : Fin (m + 1 + 1) ≃ Option α) (h0 : φ_opt 0 = none) :
    liftEdgeEquiv (unliftEdgeEquiv φ_opt h0) = φ_opt := by
  apply Equiv.ext; intro j; cases j using Fin.cases with
  | zero => exact h0.symm
  | succ k => simp [liftEdgeEquiv, unliftEdgeEquiv]

private theorem unliftEdgeEquiv_liftEdgeEquiv {α : Type*} {m : ℕ} (φ : Fin (m + 1) ≃ α) :
    unliftEdgeEquiv (liftEdgeEquiv φ) (rfl : liftEdgeEquiv φ 0 = none) = φ := by
  apply Equiv.ext; intro k; simp [liftEdgeEquiv, unliftEdgeEquiv]

private theorem unliftEdgeEquiv_congr {α : Type*} {m : ℕ}
    {φ₁ φ₂ : Fin (m + 1 + 1) ≃ Option α} (h : φ₁ = φ₂)
    (h1 : φ₁ 0 = none) (h2 : φ₂ 0 = none) :
    unliftEdgeEquiv φ₁ h1 = unliftEdgeEquiv φ₂ h2 := by subst h; rfl

private theorem finRotate_zero_succ (m : ℕ) :
    finRotate (m + 1 + 1) 0 = (0 : Fin (m + 1)).succ := by
  apply Fin.ext; change (finRotate (m + 1 + 1) ⟨0, _⟩).1 = 1
  rw [finRotate_of_lt (Nat.zero_lt_succ _)]

private theorem finRotate_castSucc_succ {m : ℕ} (k : Fin m) :
    finRotate (m + 1 + 1) k.castSucc.succ = k.succ.succ := by
  apply Fin.ext; change (finRotate (m + 1 + 1) ⟨k.1 + 1, _⟩).1 = k.1 + 1 + 1
  rw [finRotate_of_lt (Nat.succ_lt_succ k.2)]

private theorem finRotate_last_succ (m : ℕ) :
    finRotate (m + 1 + 1) (Fin.last m).succ = 0 := finRotate_last (n := m + 1)

private theorem isEulerianCycle_liftEdgeEquiv
    {T : Matrix V V ℕ} {v₀ F : V} {m : ℕ} (φ : EdgeSeq T v₀ F m) :
    (closingMultigraph T F v₀).IsEulerianCycle
      ((liftEdgeEquiv φ.1).permCongr (finRotate (m + 1 + 1))) :=
  ⟨by rw [Equiv.orbitCount_permCongr, TauCeti.orbitCount_finRotate]; simp,
   fun e ↦ by
    obtain ⟨j, rfl⟩ := (liftEdgeEquiv φ.1).surjective e
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    cases j using Fin.cases with
    | zero => rw [finRotate_zero_succ]; exact φ.2.2.1.symm
    | succ k =>
      by_cases hk : k.1 < m
      · have hkeq : k = (⟨k.1, hk⟩ : Fin m).castSucc := Fin.ext rfl
        rw [hkeq, finRotate_castSucc_succ]; exact φ.2.1 ⟨k.1, hk⟩
      · have hlast : k = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
        subst hlast; rw [finRotate_last_succ]; exact φ.2.2.2⟩

private noncomputable def closingCycleEquivEdgeSeq [Fintype V]
    (T : Matrix V V ℕ) (v₀ F : V) (m : ℕ)
    (hcard : Fintype.card (Σ p : V × V, Fin (T p.1 p.2)) = m + 1) :
    {σ : Equiv.Perm (Option (Σ p : V × V, Fin (T p.1 p.2))) //
      (closingMultigraph T F v₀).IsEulerianCycle σ} ≃ EdgeSeq T v₀ F m where
  toFun σ :=
    have hcard' : Fintype.card (Option (Σ p : V × V, Fin (T p.1 p.2))) = m + 1 + 1 := by
      simp [hcard]
    let φ_opt : Fin (m + 1 + 1) ≃ Option (Σ p : V × V, Fin (T p.1 p.2)) :=
      (finCongr hcard'.symm).trans (DirectedMultigraph.tourEdgeEquiv σ.2 none)
    have h0 : φ_opt 0 = none :=
      DirectedMultigraph.tourEdgeEquiv_zero σ.2 none (hcard' ▸ Nat.zero_lt_succ (m + 1))
    let φ := unliftEdgeEquiv φ_opt h0
    have hφ_some : ∀ k : Fin (m + 1), φ_opt k.succ = some (φ k) := fun k ↦
      (Option.some_get _).symm
    ⟨φ,
      ⟨fun k ↦ by
        have hinc := σ.2.2 (φ_opt k.castSucc.succ)
        have hstep := tourEdgeEquiv_finCongr_step σ.2 none hcard' k.castSucc.succ
        change φ_opt (finRotate (m + 1 + 1) k.castSucc.succ) = σ.1 (φ_opt k.castSucc.succ) at hstep
        rw [finRotate_castSucc_succ, hφ_some k.succ, hφ_some k.castSucc] at hstep
        rw [hφ_some k.castSucc, ← hstep] at hinc; exact hinc,
       by
        have hinc := σ.2.2 (φ_opt 0)
        have hstep := tourEdgeEquiv_finCongr_step σ.2 none hcard' 0
        change φ_opt (finRotate (m + 1 + 1) 0) = σ.1 (φ_opt 0) at hstep
        rw [finRotate_zero_succ, hφ_some 0, h0] at hstep; rw [h0, ← hstep] at hinc; exact hinc.symm,
       by
        have hinc := σ.2.2 (φ_opt (Fin.last m).succ)
        have hstep := tourEdgeEquiv_finCongr_step σ.2 none hcard' (Fin.last m).succ
        change φ_opt (finRotate (m + 1 + 1) (Fin.last m).succ) =
          σ.1 (φ_opt (Fin.last m).succ) at hstep
        rw [finRotate_last_succ, h0, hφ_some (Fin.last m)] at hstep
        rw [hφ_some (Fin.last m), ← hstep] at hinc; exact hinc⟩⟩
  invFun φ := ⟨(liftEdgeEquiv φ.1).permCongr (finRotate (m + 1 + 1)),
    isEulerianCycle_liftEdgeEquiv φ⟩
  left_inv σ := by
    apply Subtype.ext; apply Equiv.ext; intro e
    have hcard' : Fintype.card (Option (Σ p : V × V, Fin (T p.1 p.2))) = m + 1 + 1 := by
      simp [hcard]
    let φ_opt := (finCongr hcard'.symm).trans (DirectedMultigraph.tourEdgeEquiv σ.2 none)
    have h0 : φ_opt 0 = none :=
      DirectedMultigraph.tourEdgeEquiv_zero σ.2 none (hcard' ▸ Nat.zero_lt_succ (m + 1))
    dsimp only; rw [liftEdgeEquiv_unliftEdgeEquiv φ_opt h0]
    obtain ⟨j, rfl⟩ := φ_opt.surjective e
    have hstep := tourEdgeEquiv_finCongr_step σ.2 none hcard' j
    have lhs : ((φ_opt.permCongr (finRotate (m + 1 + 1))) (φ_opt j)) =
        φ_opt (finRotate (m + 1 + 1) j) := by rw [Equiv.permCongr_apply, φ_opt.symm_apply_apply]
    exact lhs.trans hstep
  right_inv φ := by
    apply Subtype.ext
    have hcard' : Fintype.card (Option (Σ p : V × V, Fin (T p.1 p.2))) = m + 1 + 1 := by
      simp [hcard]
    have hcyc := isEulerianCycle_liftEdgeEquiv φ
    have htour := tourEdgeEquiv_finCongr_permCongr_finRotate hcard' (liftEdgeEquiv φ.1) hcyc
    exact (unliftEdgeEquiv_congr htour
      (DirectedMultigraph.tourEdgeEquiv_zero hcyc ((liftEdgeEquiv φ.1) 0)
        (hcard' ▸ Nat.zero_lt_succ (m + 1))) rfl).trans (unliftEdgeEquiv_liftEdgeEquiv φ.1)

private theorem card_sub_filter_eq {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    Fintype.card {a : α // P a} = (Finset.univ.filter P).card := by
  have heqv : {a : α // P a} ≃ ↥(Finset.univ.filter P) :=
    { toFun := fun ⟨a, ha⟩ ↦ ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
      invFun := fun ⟨a, ha⟩ ↦ ⟨a, (Finset.mem_filter.mp ha).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heqv, Fintype.card_coe]

private def castEdgeIdx (T : Matrix V V ℕ) {p q : V × V}
    (hp : p = q) (idx : Fin (T p.1 p.2)) : Fin (T q.1 q.2) := by subst hp; exact idx

private theorem castEdgeIdx_heq (T : Matrix V V ℕ) {p q : V × V}
    (hp : p = q) (idx : Fin (T p.1 p.2)) : HEq (castEdgeIdx T hp idx) idx := by subst hp; rfl

private theorem sigma_castEdgeIdx (T : Matrix V V ℕ) (e : Σ p : V × V, Fin (T p.1 p.2))
    {q : V × V} (hp : e.1 = q) :
    (⟨q, castEdgeIdx T hp e.2⟩ : Σ p : V × V, Fin (T p.1 p.2)) = e := by
  rcases e with ⟨p, idx⟩; subst hp; rfl

private theorem walkEquiv_congr {m : ℕ} {X' X : Fin (m + 2) → V} (h : X' = X) (T : Matrix V V ℕ)
    (ψ' : ∀ i j : V, {k : Fin (m + 1) // X' k.castSucc = i ∧ X' k.succ = j} ≃ Fin (T i j))
    (ψ : ∀ i j : V, {k : Fin (m + 1) // X k.castSucc = i ∧ X k.succ = j} ≃ Fin (T i j))
    (hpt : ∀ i j : V, ∀ k : Fin (m + 1), ∀ hk' : X' k.castSucc = i ∧ X' k.succ = j,
      ∀ hk : X k.castSucc = i ∧ X k.succ = j, ψ' i j ⟨k, hk'.1, hk'.2⟩ = ψ i j ⟨k, hk.1, hk.2⟩) :
    HEq ψ' ψ := by
  subst h; refine heq_of_eq ?_
  funext i j; apply Equiv.ext; rintro ⟨k, hk1, hk2⟩; exact hpt i j k ⟨hk1, hk2⟩ ⟨hk1, hk2⟩

private def edgeSeqWalk {T : Matrix V V ℕ} (F : V) {m : ℕ}
    (φ : Fin (m + 1) ≃ (Σ p : V × V, Fin (T p.1 p.2))) (r : Fin (m + 2)) : V :=
  if hr : r.1 < m + 1 then (φ ⟨r.1, hr⟩).1.1 else F

private theorem edgeSeqWalk_step
    {T : Matrix V V ℕ} {v₀ F : V} {m : ℕ} (φ : EdgeSeq T v₀ F m) (k : Fin (m + 1)) :
    (edgeSeqWalk F φ.1 k.castSucc, edgeSeqWalk F φ.1 k.succ) = (φ.1 k).1 := by
  refine Prod.ext (by simp [edgeSeqWalk, k.2]) ?_
  by_cases hk : k.1 < m
  · have hlt : (k.succ : Fin (m + 2)).1 < m + 1 := Nat.succ_lt_succ hk
    simp only [edgeSeqWalk, hlt, ↓reduceDIte]; exact (φ.2.1 ⟨k.1, hk⟩).symm
  · have hlast : k = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
    subst hlast
    have hnlt : ¬ ((Fin.last m).succ : Fin (m + 2)).1 < m + 1 := by simp [Fin.last]
    simp only [edgeSeqWalk, hnlt, ↓reduceDIte, φ.2.2.2]

private def walksToEdgePerm {T : Matrix V V ℕ} {m : ℕ} (X : Fin (m + 2) → V)
    (ψ : ∀ i j : V, {k : Fin (m + 1) // X k.castSucc = i ∧ X k.succ = j} ≃ Fin (T i j)) :
    Fin (m + 1) ≃ (Σ q : V × V, Fin (T q.1 q.2)) where
  toFun k := ⟨(X k.castSucc, X k.succ), ψ (X k.castSucc) (X k.succ) ⟨k, rfl, rfl⟩⟩
  invFun e := ((ψ e.1.1 e.1.2).symm e.2).1
  left_inv k :=
    congrArg Subtype.val ((ψ (X k.castSucc) (X k.succ)).symm_apply_apply ⟨k, rfl, rfl⟩)
  right_inv := fun ⟨⟨i, j⟩, idx⟩ ↦ by
    dsimp only; generalize hs : (ψ i j).symm idx = s
    have happ : ψ i j s = idx := hs ▸ (ψ i j).apply_symm_apply idx
    rcases s with ⟨k, hk1, hk2⟩; subst hk1 hk2 happ; rfl

private def edgeSeqEquivWalks [DecidableEq V]
    (T : Matrix V V ℕ) (v₀ F : V) (m : ℕ) :
    EdgeSeq T v₀ F m ≃
      Σ p : {X : Fin (m + 2) → V // X 0 = v₀ ∧ X (Fin.last (m + 1)) = F ∧ jumpCount X = T},
        ∀ i j : V, {k : Fin (m + 1) // p.1 k.castSucc = i ∧ p.1 k.succ = j} ≃ Fin (T i j) where
  toFun φ :=
    let X := edgeSeqWalk F φ.1
    let ψ : ∀ i j : V,
        {k : Fin (m + 1) // X k.castSucc = i ∧ X k.succ = j} ≃ Fin (T i j) := fun i j ↦
      { toFun := fun ⟨k, hk1, hk2⟩ ↦
          have hp : (edgeSeqWalk F φ.1 k.castSucc, edgeSeqWalk F φ.1 k.succ) = (i, j) :=
            Prod.ext hk1 hk2
          castEdgeIdx T (q := (i, j)) ((edgeSeqWalk_step φ k).symm.trans hp) (φ.1 k).2
        invFun := fun idx ↦
          let k := φ.1.symm ⟨(i, j), idx⟩
          have hp : (X k.castSucc, X k.succ) = (i, j) :=
            (edgeSeqWalk_step φ k).trans (congrArg Sigma.fst (φ.1.apply_symm_apply ⟨(i, j), idx⟩))
          ⟨k, congrArg Prod.fst hp, congrArg Prod.snd hp⟩
        left_inv := fun ⟨k, hk1, hk2⟩ ↦ Subtype.ext <| by
          dsimp only
          have hp : (edgeSeqWalk F φ.1 k.castSucc, edgeSeqWalk F φ.1 k.succ) = (i, j) :=
            Prod.ext hk1 hk2
          have hsq := sigma_castEdgeIdx T (φ.1 k) ((edgeSeqWalk_step φ k).symm.trans hp)
          exact (congrArg φ.1.symm hsq).trans (φ.1.symm_apply_apply k)
        right_inv := fun idx ↦ by
          dsimp only; have happ := φ.1.apply_symm_apply ⟨(i, j), idx⟩
          have hp : (X (φ.1.symm ⟨(i, j), idx⟩).castSucc,
              X (φ.1.symm ⟨(i, j), idx⟩).succ) = (i, j) :=
            (edgeSeqWalk_step φ _).trans (congrArg Sigma.fst happ)
          have hq : (φ.1 (φ.1.symm ⟨(i, j), idx⟩)).1 =
              (X (φ.1.symm ⟨(i, j), idx⟩).castSucc, X (φ.1.symm ⟨(i, j), idx⟩).succ) :=
            (edgeSeqWalk_step φ _).symm
          have heq1 := castEdgeIdx_heq T (hq.trans (Prod.ext (congrArg Prod.fst hp)
            (congrArg Prod.snd hp))) (φ.1 (φ.1.symm ⟨(i, j), idx⟩)).2
          exact eq_of_heq (heq1.trans (Sigma.mk.inj_iff.mp happ).2) }
    have hXT : jumpCount X = T := by
      ext i j; rw [jumpCount_apply, ← card_sub_filter_eq, Fintype.card_congr (ψ i j),
        Fintype.card_fin]
    ⟨⟨X, by simp [X, edgeSeqWalk, φ.2.2.1], by simp [X, edgeSeqWalk, Fin.last], hXT⟩, ψ⟩
  invFun p := ⟨walksToEdgePerm p.1.1 p.2, ⟨fun _ ↦ rfl, p.1.2.1, p.1.2.2.1⟩⟩
  left_inv φ := by
    apply Subtype.ext; apply Equiv.ext; intro k; dsimp only [Equiv.coe_fn_mk, walksToEdgePerm]
    exact sigma_castEdgeIdx T (φ.1 k) (edgeSeqWalk_step φ k).symm
  right_inv p := by
    rcases p with ⟨⟨X, hX0, hXlast, hXT⟩, ψ⟩
    have hXeq_fun : edgeSeqWalk F (walksToEdgePerm X ψ) = X := by
      ext r; by_cases hr : r.1 < m + 1
      · simp [edgeSeqWalk, hr, walksToEdgePerm]
      · have hlast : r = Fin.last (m + 1) := Fin.ext (by have := r.2; simp [Fin.last]; omega)
        subst hlast; simp [edgeSeqWalk, hXlast]
    refine Sigma.ext (Subtype.ext hXeq_fun) (walkEquiv_congr hXeq_fun T _ ψ fun i j k _ hk ↦ ?_)
    dsimp only; apply eq_of_heq
    refine (castEdgeIdx_heq T _ _).trans ?_; rcases hk with ⟨rfl, rfl⟩; rfl

private theorem card_edgeSeq_eq [Fintype V] [DecidableEq V]
    (T : Matrix V V ℕ) (v₀ F : V) (m : ℕ) [Fintype (EdgeSeq T v₀ F m)] :
    Fintype.card (EdgeSeq T v₀ F m) =
      (Finset.univ.filter fun X : Fin (m + 2) → V ↦
        X 0 = v₀ ∧ X (Fin.last (m + 1)) = F ∧ jumpCount X = T).card *
        ∏ i : V, ∏ j : V, (T i j).factorial := by
  classical
  have hprod :
      (Σ p : {X : Fin (m + 2) → V // X 0 = v₀ ∧ X (Fin.last (m + 1)) = F ∧ jumpCount X = T},
        ∀ i j : V, {k : Fin (m + 1) // p.1 k.castSucc = i ∧ p.1 k.succ = j} ≃ Fin (T i j)) ≃
      {X : Fin (m + 2) → V // X 0 = v₀ ∧ X (Fin.last (m + 1)) = F ∧ jumpCount X = T} ×
        (∀ q : V × V, Equiv.Perm (Fin (T q.1 q.2))) :=
    Equiv.sigmaEquivProdOfEquiv fun p ↦
      have hcard_q : ∀ q : V × V,
          Fintype.card {k : Fin (m + 1) // p.1 k.castSucc = q.1 ∧ p.1 k.succ = q.2} =
            Fintype.card (Fin (T q.1 q.2)) := fun q ↦ by
        rw [card_sub_filter_eq, ← jumpCount_apply, p.2.2.2, Fintype.card_fin]
      { toFun := fun f q ↦ (Fintype.equivOfCardEq (hcard_q q)).symm.trans (f q.1 q.2)
        invFun := fun g i j ↦ (Fintype.equivOfCardEq (hcard_q (i, j))).trans (g (i, j))
        left_inv := fun f ↦ by funext i j; ext ⟨k, hk1, hk2⟩; simp
        right_inv := fun g ↦ by funext q; ext x; simp }
  rw [Fintype.card_congr ((edgeSeqEquivWalks T v₀ F m).trans hprod), Fintype.card_prod,
    card_sub_filter_eq, Fintype.card_pi, Fintype.prod_prod_type]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Fintype.card_perm, Fintype.card_fin]

/-- BEST and Matrix-Tree formula for closed walks:
when `T` is balanced (`∑_j T_{ij} = ∑_j T_{ji}`), `∑_{i,j} T_{ij} = n`, and every vertex has
positive out-degree `0 < ∑_j T_{uj}`,
`Θ_T^{cycle} · ∏_{i,j} T_{ij}! = det(L_{v₀}) · (∑_j T_{j, v₀})! · ∏_{i ≠ v₀} (∑_j T_{ji} - 1)!`. -/
theorem cycleWalkCount_mul_prod_factorial_eq_det [Fintype V] [DecidableEq V]
    (v₀ : V) (n : ℕ) (T : Matrix V V ℕ)
    (hn : ∑ i : V, ∑ j : V, T i j = n)
    (hbal : ∀ i : V, ∑ j : V, T i j = ∑ j : V, T j i)
    (hpos : ∀ u : V, 0 < ∑ j : V, T u j) :
    (cycleWalkCount v₀ n T : ℤ) * ∏ i : V, ∏ j : V, ((T i j).factorial : ℤ) =
      ((countMultigraph T).inLaplacianMatrix (fun _ ↦ (1 : ℤ)) |>.submatrix
          (fun x : {v : V // v ≠ v₀} ↦ x.1) (fun x : {v : V // v ≠ v₀} ↦ x.1)).det *
        ((∑ j : V, T j v₀).factorial : ℤ) *
        ∏ i ∈ Finset.univ.erase v₀, ((∑ j : V, T j i - 1).factorial : ℤ) := by
  classical
  have hcardE : Fintype.card (Σ p : V × V, Fin (T p.1 p.2)) = n := by
    rw [Fintype.card_sigma, Fintype.sum_prod_type]; simpa using hn
  have hnpos : 0 < n := by
    have hv₀ := hpos v₀
    have hle : ∑ j : V, T v₀ j ≤ ∑ i : V, ∑ j : V, T i j :=
      Finset.single_le_sum (f := fun i ↦ ∑ j : V, T i j) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ v₀)
    omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hnpos.ne'
  have hGbal : (countMultigraph T).IsBalanced := fun u ↦ by
    rw [countMultigraph_indeg, countMultigraph_outdeg, hbal u]
  have hGpos : ∀ u : V, 0 < (countMultigraph T).outdeg u := fun u ↦ by
    rw [countMultigraph_outdeg]; exact hpos u
  let TourAt := {t : (countMultigraph T).RootedEulerianTour // (countMultigraph T).src t.start = v₀}
  have htour1 : Fintype.card TourAt = (countMultigraph T).outdeg v₀ *
      ((@Finset.filter _ ((countMultigraph T).IsInArborescence v₀)
          (Classical.decPred _) Finset.univ).card *
        ∏ u : V, ((countMultigraph T).outdeg u - 1).factorial) := by
    let eqv : TourAt ≃ (countMultigraph T).outEdges v₀ ×
        {σ : Equiv.Perm (Σ p : V × V, Fin (T p.1 p.2)) // (countMultigraph T).IsEulerianCycle σ} :=
      { toFun := fun ⟨t, ht⟩ ↦
          (⟨t.start, ((countMultigraph T).mem_outEdges v₀ _).mpr ht⟩, ⟨t.perm, t.isEulerianCycle⟩)
        invFun := fun ⟨e, σ⟩ ↦ ⟨⟨e.1, σ.1, σ.2⟩, ((countMultigraph T).mem_outEdges v₀ _).mp e.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr eqv, Fintype.card_prod, Fintype.card_coe,
      ← DirectedMultigraph.outdeg_def, (countMultigraph T).card_eulerianCycle hGbal hGpos v₀]
  have htour2 : Fintype.card TourAt =
      cycleWalkCount v₀ (m + 1) T * ∏ i : V, ∏ j : V, (T i j).factorial := by
    rw [Fintype.card_congr (tourAtEquivEdgeSeq T v₀ m hcardE), card_edgeSeq_eq, cycleWalkCount_def]
  have hv₀_in : 0 < ∑ j : V, T j v₀ := by rw [← hbal v₀]; exact hpos v₀
  have hfac : (∑ j : V, T j v₀) * (∑ j : V, T j v₀ - 1).factorial =
      (∑ j : V, T j v₀).factorial := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hv₀_in.ne'
    rw [hk, Nat.factorial_succ, Nat.succ_sub_one]
  have hnat : cycleWalkCount v₀ (m + 1) T * ∏ i : V, ∏ j : V, (T i j).factorial =
      (@Finset.filter _ ((countMultigraph T).IsInArborescence v₀)
        (Classical.decPred _) Finset.univ).card * (∑ j : V, T j v₀).factorial *
        ∏ i ∈ Finset.univ.erase v₀, (∑ j : V, T j i - 1).factorial := by
    rw [← htour2, htour1, countMultigraph_outdeg, hbal v₀]
    simp_rw [countMultigraph_outdeg, hbal]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀), ← hfac]; ring
  have hint := congrArg (Nat.cast : ℕ → ℤ) hnat; push_cast at hint
  rw [hint, card_inArborescence_eq_det_submatrix_inLaplacianMatrix
    (countMultigraph T) hGbal hGpos v₀]

/-- BEST and Matrix-Tree formula for open paths:
for `F ≠ v₀` satisfying path Kirchhoff balance (`∑_j T_{v₀, j} = 1 + ∑_j T_{j, v₀}`,
`1 + ∑_j T_{F, j} = ∑_j T_{j, F}`, and `∑_j T_{ij} = ∑_j T_{ji}` for `i ≠ v₀, F`) with
`∑_{i,j} T_{ij} = n` and every vertex incident to at least one edge (`0 < ∑_j T_{uj} + ∑_j T_{ju}`),
`Θ_T^{path} · ∏_{i,j} T_{ij}! = det(L_{v₀}) · (∑_j T_{j, v₀})! · ∏_{i ≠ v₀} (∑_j T_{ji} - 1)!`. -/
theorem pathWalkCount_mul_prod_factorial_eq_det [Fintype V] [DecidableEq V]
    (v₀ F : V) (n : ℕ) (T : Matrix V V ℕ)
    (hn : ∑ i : V, ∑ j : V, T i j = n)
    (hFv₀ : F ≠ v₀)
    (hbv₀ : ∑ j : V, T v₀ j = 1 + ∑ j : V, T j v₀)
    (hbF : 1 + ∑ j : V, T F j = ∑ j : V, T j F)
    (hbi : ∀ i : V, i ≠ v₀ → i ≠ F → ∑ j : V, T i j = ∑ j : V, T j i)
    (hinc : ∀ u : V, 0 < ∑ j : V, T u j + ∑ j : V, T j u) :
    (pathWalkCount v₀ F n T : ℤ) * ∏ i : V, ∏ j : V, ((T i j).factorial : ℤ) =
      ((countMultigraph T).inLaplacianMatrix (fun _ ↦ (1 : ℤ)) |>.submatrix
          (fun x : {v : V // v ≠ v₀} ↦ x.1) (fun x : {v : V // v ≠ v₀} ↦ x.1)).det *
        ((∑ j : V, T j v₀).factorial : ℤ) *
        ∏ i ∈ Finset.univ.erase v₀, ((∑ j : V, T j i - 1).factorial : ℤ) := by
  classical
  have hcardE : Fintype.card (Σ p : V × V, Fin (T p.1 p.2)) = n := by
    rw [Fintype.card_sigma, Fintype.sum_prod_type]; simpa using hn
  have hnpos : 0 < n := by
    have hle : ∑ j : V, T v₀ j ≤ ∑ i : V, ∑ j : V, T i j :=
      Finset.single_le_sum (f := fun i ↦ ∑ j : V, T i j) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ v₀)
    omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hnpos.ne'
  have hGbal : (closingMultigraph T F v₀).IsBalanced := fun u ↦ by
    rw [closingMultigraph_indeg, closingMultigraph_outdeg]
    by_cases huv₀ : u = v₀
    · subst huv₀; simp [Ne.symm hFv₀, hbv₀, Nat.add_comm]
    · by_cases huF : u = F
      · subst huF; simp only [hFv₀, ↓reduceIte, add_zero]; omega
      · simp [huv₀, huF, hbi u huv₀ huF]
  have hGpos : ∀ u : V, 0 < (closingMultigraph T F v₀).outdeg u := fun u ↦ by
    rw [closingMultigraph_outdeg]; have hu := hinc u
    by_cases huv₀ : u = v₀
    · subst huv₀; simp [Ne.symm hFv₀]; omega
    · by_cases huF : u = F
      · subst huF; simp
      · have hbalu := hbi u huv₀ huF; simp only [huF, ↓reduceIte, add_zero]; omega
  have hcyc1 : Fintype.card {σ : Equiv.Perm (Option (Σ p : V × V, Fin (T p.1 p.2))) //
        (closingMultigraph T F v₀).IsEulerianCycle σ} =
      (@Finset.filter _ ((closingMultigraph T F v₀).IsInArborescence v₀)
          (Classical.decPred _) Finset.univ).card *
        ∏ u : V, ((closingMultigraph T F v₀).outdeg u - 1).factorial :=
    (closingMultigraph T F v₀).card_eulerianCycle hGbal hGpos v₀
  have hcyc2 : Fintype.card {σ : Equiv.Perm (Option (Σ p : V × V, Fin (T p.1 p.2))) //
        (closingMultigraph T F v₀).IsEulerianCycle σ} =
      pathWalkCount v₀ F (m + 1) T * ∏ i : V, ∏ j : V, (T i j).factorial := by
    rw [Fintype.card_congr (closingCycleEquivEdgeSeq T v₀ F m hcardE), card_edgeSeq_eq,
      pathWalkCount_def]
  have hprod_out : (∏ u : V, ((closingMultigraph T F v₀).outdeg u - 1).factorial) =
      (∑ j : V, T j v₀).factorial *
        ∏ i ∈ Finset.univ.erase v₀, (∑ j : V, T j i - 1).factorial := by
    have hout_eq : ∀ u : V, (closingMultigraph T F v₀).outdeg u =
        (∑ j : V, T j u) + (if u = v₀ then 1 else 0) := fun u ↦ by
      rw [← hGbal u, closingMultigraph_indeg]
    simp_rw [hout_eq]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀)]
    simp only [↓reduceIte, Nat.add_sub_cancel]; congr 1
    exact Finset.prod_congr rfl fun u hu ↦ by simp [(Finset.mem_erase.mp hu).1]
  have hnat : pathWalkCount v₀ F (m + 1) T * ∏ i : V, ∏ j : V, (T i j).factorial =
      (@Finset.filter _ ((closingMultigraph T F v₀).IsInArborescence v₀)
        (Classical.decPred _) Finset.univ).card * (∑ j : V, T j v₀).factorial *
        ∏ i ∈ Finset.univ.erase v₀, (∑ j : V, T j i - 1).factorial := by
    rw [← hcyc2, hcyc1, hprod_out, mul_assoc]
  have hint := congrArg (Nat.cast : ℕ → ℤ) hnat; push_cast at hint
  rw [hint, card_inArborescence_closingMultigraph T F v₀ hGbal hGpos]

end BESTWalkEnumeration

end

end Papers.arxiv_2201_00582
