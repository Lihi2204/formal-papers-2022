module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Cros, Pierre-Olivier Amblard,
   Christophe Prieur, Jean-François Da Rocha, "Conic Frameworks Infinitesimal Rigidity",
   arXiv:2207.03310 (arXiv:2207.03310v1), https://arxiv.org/abs/2207.03310. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2207_03310.Theorem42

import PaperLib.Combinatorics.FrameworkGlobalRigidity.Hendrickson
import PaperLib.Combinatorics.FrameworkGlobalRigidity.Henneberg

/-!
# Concrete Planar Decompositions (Section 4.1) and Lemma 4.13 Proof Counterexample

Formalizes the concrete 5-vertex conic decompositions $(G_1, H_1)$, $(G_2, H_2)$, and
$(G_3, H_3)$ from Section 4.1 and Section 4.3 (L371, L434, L698) of Cros, Amblard, Prieur, and
Da Rocha, *Conic Frameworks Infinitesimal Rigidity* (`arXiv:2207.03310v1`), together with an
explicit 7-vertex planar counterexample refuting the backward pre-selected swap procedure in the
paper's proof of Lemma 4.13 (`article.tex` L794–798), all under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2207.03310».exampleFiveConicGraph`,
  `Papers.«arxiv-2207.03310».exampleFiveG₁`, `Papers.«arxiv-2207.03310».exampleFiveH₁`,
  `Papers.«arxiv-2207.03310».exampleFiveG₂`, `Papers.«arxiv-2207.03310».exampleFiveH₂`,
  `Papers.«arxiv-2207.03310».exampleFiveG₃`, `Papers.«arxiv-2207.03310».exampleFiveH₃`:
  the 5-vertex conic graph and its three decompositions from Section 4.1 (Figures 3 and 4).
* `Papers.«arxiv-2207.03310».erratumSevenG`, `Papers.«arxiv-2207.03310».erratumSevenH`,
  `Papers.«arxiv-2207.03310».erratumSevenGBad`: 7-vertex counterexample refuting the backward
  pre-selected swap construction of `article.tex` L794–798 (`README.md#formalization-notes`).

## Source correspondence

* `article.tex` (`arXiv:2207.03310v1`):
  - Section 4.1 (L371, L434) & Section 4.3 (L698): 5-vertex decompositions and swap example.
  - Proof of Lemma 4.13 (`\label{lem: Induction decomposition}`, L794–798): 7-vertex
    counterexample to re-using preselected swaps backward (see `README.md#formalization-notes`).
-/

public section

open scoped EuclideanGeometry

namespace Papers.arxiv_2207_03310

section FiniteGraphAndHennebergHelpers

private lemma natCard_edgeSet_of_adj_iff {n : ℕ} (G : SimpleGraph (Fin n))
    (E : Finset (Sym2 (Fin n))) (hadj : ∀ u w : Fin n, G.Adj u w ↔ u ≠ w ∧ s(u, w) ∈ E)
    (hnd : ∀ e ∈ E, ¬ e.IsDiag) :
    Nat.card G.edgeSet = E.card := by
  have hset : ∀ e : Sym2 (Fin n), e ∈ G.edgeSet ↔ e ∈ E := fun e ↦ by
    induction e using Sym2.inductionOn with | _ u w =>
    simp only [SimpleGraph.mem_edgeSet, hadj]
    exact ⟨fun ⟨_, hm⟩ ↦ hm, fun hm ↦ ⟨fun heq ↦ hnd s(u, w) hm (Sym2.mk_isDiag_iff.mpr heq), hm⟩⟩
  let heqv : G.edgeSet ≃ E :=
    ⟨fun e ↦ ⟨e.1, (hset e.1).mp e.2⟩, fun e ↦ ⟨e.1, (hset e.1).mpr e.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_coe]

private noncomputable def momentConfig (n : ℕ) : Fin n → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ !₂[(i : ℝ), (i : ℝ) ^ 2]

private lemma vandermonde_two {a b c k₀ k₁ : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h0 : k₀ * (c - a) + k₁ * (c - b) = 0)
    (h1 : k₀ * (c ^ 2 - a ^ 2) + k₁ * (c ^ 2 - b ^ 2) = 0) :
    k₀ = 0 ∧ k₁ = 0 := by
  have hca : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
  have hcb : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hk₀ : k₀ * ((c - a) * (c - b) * (a - b)) = 0 := by
    linear_combination (c - b) * h1 - (c ^ 2 - b ^ 2) * h0
  have hk₁ : k₁ * ((c - a) * (c - b) * (b - a)) = 0 := by
    linear_combination (c - a) * h1 - (c ^ 2 - a ^ 2) * h0
  have hdet₀ : (c - a) * (c - b) * (a - b) ≠ 0 := mul_ne_zero (mul_ne_zero hca hcb) hab'
  have hdet₁ : (c - a) * (c - b) * (b - a) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hca hcb) (sub_ne_zero.mpr hab.symm)
  exact ⟨(mul_eq_zero.mp hk₀).resolve_right hdet₀, (mul_eq_zero.mp hk₁).resolve_right hdet₁⟩

private lemma moment_linearIndependent_sub {n : ℕ} {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    LinearIndependent ℝ ![momentConfig n c - momentConfig n a,
      momentConfig n c - momentConfig n b] := by
  rw [Fintype.linearIndependent_iff]
  intro f hf i
  have h0 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v : Fin 2 → ℝ)) hf) 0
  have h1 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v : Fin 2 → ℝ)) hf) 1
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul,
    momentConfig] at h0 h1
  have hab' : (a : ℝ) ≠ (b : ℝ) := Nat.cast_injective.ne (Fin.val_ne_of_ne hab)
  have hac' : (a : ℝ) ≠ (c : ℝ) := Nat.cast_injective.ne (Fin.val_ne_of_ne hac)
  have hbc' : (b : ℝ) ≠ (c : ℝ) := Nat.cast_injective.ne (Fin.val_ne_of_ne hbc)
  obtain ⟨hf0, hf1⟩ := vandermonde_two hab' hac' hbc' h0 h1
  fin_cases i <;> assumption

private lemma moment_affineIndependent_fin3 {n : ℕ} {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    AffineIndependent ℝ (fun i : Fin 3 ↦ momentConfig n (![c, a, b] i)) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3), Fintype.linearIndependent_iff]
  intro g hg i
  let v : Fin 3 → Fin n := ![c, a, b]
  have hv0 : v 0 = c := rfl
  have hv1 : v 1 = a := rfl
  have hv2 : v 2 = b := rfl
  have hsum : ∀ x : ({j : Fin 3 // j ≠ 0} → EuclideanSpace ℝ (Fin 2)),
      (∑ j : {j : Fin 3 // j ≠ 0}, g j • x j) =
        g ⟨1, by decide⟩ • x ⟨1, by decide⟩ + g ⟨2, by decide⟩ • x ⟨2, by decide⟩ := by
    intro x
    have huniv : (Finset.univ : Finset {j : Fin 3 // j ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
  change (∑ j : {j : Fin 3 // j ≠ 0}, g j • (momentConfig n (v j.1) -ᵥ momentConfig n (v 0))) = 0
    at hg
  rw [hsum, hv0, hv1, hv2] at hg
  have h0 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v : Fin 2 → ℝ)) hg) 0
  have h1 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v : Fin 2 → ℝ)) hg) 1
  simp only [vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, momentConfig] at h0 h1
  have h0' : (-g ⟨1, by decide⟩) * ((c : ℝ) - a) +
      (-g ⟨2, by decide⟩) * ((c : ℝ) - b) = 0 := by linarith
  have h1' : (-g ⟨1, by decide⟩) * ((c : ℝ) ^ 2 - a ^ 2) +
      (-g ⟨2, by decide⟩) * ((c : ℝ) ^ 2 - b ^ 2) = 0 := by linarith
  have hab' : (a : ℝ) ≠ (b : ℝ) := Nat.cast_injective.ne (Fin.val_ne_of_ne hab)
  have hac' : (a : ℝ) ≠ (c : ℝ) := Nat.cast_injective.ne (Fin.val_ne_of_ne hac)
  have hbc' : (b : ℝ) ≠ (c : ℝ) := Nat.cast_injective.ne (Fin.val_ne_of_ne hbc)
  obtain ⟨hg1, hg2⟩ := vandermonde_two hab' hac' hbc' h0' h1'
  rcases i with ⟨j, hj⟩
  fin_cases j
  · exact (hj rfl).elim
  · exact neg_eq_zero.mp hg1
  · exact neg_eq_zero.mp hg2

private lemma isInfinitesimallyRigid_induce_triangle {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (a b c : Fin n) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hall : ∀ x ∈ S, x = a ∨ x = b ∨ x = c)
    (hadj_ab : G.Adj a b) (hadj_ac : G.Adj a c) (hadj_bc : G.Adj b c) :
    EuclideanGeometry.IsInfinitesimallyRigid (G.induce (S : Set (Fin n)))
      (fun x ↦ momentConfig n x.1) := by
  let f : Fin 3 → S := ![⟨c, hc⟩, ⟨a, ha⟩, ⟨b, hb⟩]
  let inv : S → Fin 3 := fun x ↦ if x.1 = c then 0 else if x.1 = a then 1 else 2
  have hleft : Function.LeftInverse inv f := by
    intro i
    fin_cases i
    · simp [f, inv]
    · simp [f, inv, hac]
    · simp [f, inv, hbc, hab.symm]
  have hright : Function.RightInverse inv f := by
    rintro ⟨x, hx⟩
    rcases hall x hx with rfl | rfl | rfl
    · simp [f, inv, hac]
    · simp [f, inv, hbc, hab.symm]
    · simp [f, inv]
  let σ : (⊤ : SimpleGraph (Fin 3)) ≃g (G.induce (S : Set (Fin n))) :=
    { toEquiv := ⟨f, inv, hleft, hright⟩
      map_rel_iff' := by
        intro i j
        change G.Adj (f i).1 (f j).1 ↔ i ≠ j
        fin_cases i <;> fin_cases j
        · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ (h rfl).elim⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦ hadj_ac.symm⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦ hadj_bc.symm⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦ hadj_ac⟩
        · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ (h rfl).elim⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦ hadj_ab⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦ hadj_bc⟩
        · exact ⟨fun _ ↦ by decide, fun _ ↦ hadj_ab.symm⟩
        · exact ⟨fun h ↦ (G.loopless.irrefl _ h).elim, fun h ↦ (h rfl).elim⟩ }
  have hcomp : ((fun x : S ↦ momentConfig n x.1) ∘ σ) =
      fun i : Fin 3 ↦ momentConfig n (![c, a, b] i) := by
    ext i; fin_cases i <;> rfl
  have htop : EuclideanGeometry.IsInfinitesimallyRigid (⊤ : SimpleGraph (Fin 3))
      ((fun x : S ↦ momentConfig n x.1) ∘ σ) := by
    rw [hcomp]
    exact EuclideanGeometry.isInfinitesimallyRigid_top_of_affineIndependent
      (moment_affineIndependent_fin3 hab hac hbc)
  exact (EuclideanGeometry.isInfinitesimallyRigid_comp_iso_iff σ
    (fun x : S ↦ momentConfig n x.1)).mp htop

private def degTwoIso {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (v₀ a b : Fin n) (hv₀ : v₀ ∉ S) (ha : a ∈ S) (hb : b ∈ S)
    (hdeg : ∀ x ∈ insert v₀ S, G.Adj v₀ x ↔ x = a ∨ x = b) :
    (G.induce (S : Set (Fin n))).hennebergZeroExt ⟨a, ha⟩ ⟨b, hb⟩ ≃g
      G.induce ((insert v₀ S : Finset (Fin n)) : Set (Fin n)) where
  toFun
    | none => ⟨v₀, Finset.mem_insert_self v₀ S⟩
    | some x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩
  invFun x :=
    if h : x.1 = v₀ then none
    else some ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩
  left_inv x := by
    cases x with
    | none => simp
    | some x =>
      have hxne : x.1 ≠ v₀ := fun h ↦ hv₀ (h ▸ x.2)
      simp [hxne]
  right_inv x := by
    rcases x with ⟨x, hx⟩
    by_cases h : x = v₀
    · subst h; simp
    · simp [h]
  map_rel_iff' := by
    intro x y
    cases x with
    | none =>
      cases y with
      | none => simp
      | some y =>
        change G.Adj v₀ y.1 ↔ (SimpleGraph.induce _ G |>.hennebergZeroExt ⟨a, ha⟩ ⟨b, hb⟩).Adj
          none (some y)
        rw [SimpleGraph.hennebergZeroExt_adj_none_some]
        simp only [Subtype.ext_iff]
        exact hdeg y.1 (Finset.mem_insert_of_mem y.2)
    | some x =>
      cases y with
      | none =>
        change G.Adj x.1 v₀ ↔ (SimpleGraph.induce _ G |>.hennebergZeroExt ⟨a, ha⟩ ⟨b, hb⟩).Adj
          (some x) none
        rw [SimpleGraph.hennebergZeroExt_adj_some_none]
        simp only [Subtype.ext_iff]
        rw [SimpleGraph.adj_comm]
        exact hdeg x.1 (Finset.mem_insert_of_mem x.2)
      | some y =>
        change G.Adj x.1 y.1 ↔ (SimpleGraph.induce _ G |>.hennebergZeroExt ⟨a, ha⟩ ⟨b, hb⟩).Adj
          (some x) (some y)
        rw [SimpleGraph.hennebergZeroExt_adj_some_some, SimpleGraph.induce_adj]

private lemma degTwoIso_none {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (v₀ a b : Fin n) (hv₀ : v₀ ∉ S) (ha : a ∈ S) (hb : b ∈ S)
    (hdeg : ∀ x ∈ insert v₀ S, G.Adj v₀ x ↔ x = a ∨ x = b) :
    (degTwoIso G S v₀ a b hv₀ ha hb hdeg none).1 = v₀ := rfl

private lemma degTwoIso_some {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (v₀ a b : Fin n) (hv₀ : v₀ ∉ S) (ha : a ∈ S) (hb : b ∈ S)
    (hdeg : ∀ x ∈ insert v₀ S, G.Adj v₀ x ↔ x = a ∨ x = b) (x : (S : Set (Fin n))) :
    (degTwoIso G S v₀ a b hv₀ ha hb hdeg (some x)).1 = x.1 := rfl

private lemma isInfinitesimallyRigid_induce_insert_of_degTwo {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (v₀ a b : Fin n) (hv₀ : v₀ ∉ S) (ha : a ∈ S) (hb : b ∈ S)
    (hab : a ≠ b) (hdeg : ∀ x ∈ insert v₀ S, G.Adj v₀ x ↔ x = a ∨ x = b)
    (hrig : EuclideanGeometry.IsInfinitesimallyRigid (G.induce (S : Set (Fin n)))
      (fun x ↦ momentConfig n x.1)) :
    EuclideanGeometry.IsInfinitesimallyRigid
      (G.induce ((insert v₀ S : Finset (Fin n)) : Set (Fin n)))
      (fun x ↦ momentConfig n x.1) := by
  let σ := degTwoIso G S v₀ a b hv₀ ha hb hdeg
  have hhav : a ≠ v₀ := fun h ↦ hv₀ (h ▸ ha)
  have hhbv : b ≠ v₀ := fun h ↦ hv₀ (h ▸ hb)
  have hli : LinearIndependent ℝ ![momentConfig n v₀ - momentConfig n a,
      momentConfig n v₀ - momentConfig n b] :=
    moment_linearIndependent_sub hab hhav hhbv
  have hext : EuclideanGeometry.IsInfinitesimallyRigid
      ((G.induce (S : Set (Fin n))).hennebergZeroExt ⟨a, ha⟩ ⟨b, hb⟩)
      (EuclideanGeometry.extendConfig (fun x : (S : Set (Fin n)) ↦ momentConfig n x.1)
        (momentConfig n v₀)) :=
    (EuclideanGeometry.isInfinitesimallyRigid_hennebergZeroExt_iff
      (G.induce (S : Set (Fin n))) (fun x : (S : Set (Fin n)) ↦ momentConfig n x.1)
      (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (xStar := momentConfig n v₀) hli).mpr hrig
  have hcomp : (fun x : ((insert v₀ S : Finset (Fin n)) : Set (Fin n)) ↦ momentConfig n x.1) ∘
      σ = EuclideanGeometry.extendConfig (fun x : (S : Set (Fin n)) ↦ momentConfig n x.1)
        (momentConfig n v₀) := by
    ext x
    cases x with
    | none =>
      simp only [Function.comp_apply, EuclideanGeometry.extendConfig_none, σ,
        degTwoIso_none]
    | some x =>
      simp only [Function.comp_apply, EuclideanGeometry.extendConfig_some, σ,
        degTwoIso_some]
  have hiso : EuclideanGeometry.IsInfinitesimallyRigid
      ((G.induce (S : Set (Fin n))).hennebergZeroExt ⟨a, ha⟩ ⟨b, hb⟩)
      ((fun x : ((insert v₀ S : Finset (Fin n)) : Set (Fin n)) ↦ momentConfig n x.1) ∘ σ) := by
    rw [hcomp]
    exact hext
  exact (EuclideanGeometry.isInfinitesimallyRigid_comp_iso_iff σ
    (fun x : ((insert v₀ S : Finset (Fin n)) : Set (Fin n)) ↦ momentConfig n x.1)).mp hiso

private lemma isRigidGraph_two_of_induce_univ {n : ℕ} (G : SimpleGraph (Fin n))
    (hrig : EuclideanGeometry.IsInfinitesimallyRigid
      (G.induce ((Finset.univ : Finset (Fin n)) : Set (Fin n))) (fun x ↦ momentConfig n x.1)) :
    G.IsRigidGraph 2 := by
  let σ : G ≃g (G.induce ((Finset.univ : Finset (Fin n)) : Set (Fin n))) :=
    { toFun := fun x ↦ ⟨x, Finset.mem_univ x⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  refine SimpleGraph.isRigidGraph_iff.mpr ⟨momentConfig n, ?_⟩
  exact (EuclideanGeometry.isInfinitesimallyRigid_comp_iso_iff σ
    (fun x ↦ momentConfig n x.1)).mpr hrig

private lemma not_isRigidGraph_two_of_induce_k4 {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (hcard : Nat.card G.edgeSet = 2 * n - 3) (S : Finset (Fin n)) (hS : S.card = 4)
    (hk4 : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b) :
    ¬ G.IsRigidGraph 2 := by
  classical
  let _ : DecidableRel G.Adj := Classical.decRel _
  intro hrig
  have hcard_eq : Nat.card G.edgeSet + (2 + 1).choose 2 = 2 * Fintype.card (Fin n) := by
    rw [Fintype.card_fin, hcard]; norm_num; omega
  have hmin : G.IsMinimallyRigidGraph 2 :=
    (SimpleGraph.isMinimallyRigidGraph_iff_isRigidGraph_and_card_edgeSet (G := G) (d := 2)
      (by simpa using hn)).mpr ⟨hrig, hcard_eq⟩
  have hsp : G.IsRigiditySparse 2 :=
    (hmin.isRigidityTight (by simpa using hn)).1
  have hle : Nat.card (G.induce (S : Set (Fin n))).edgeSet + 3 ≤ 2 * S.card := by
    have hsp' := (SimpleGraph.isRigiditySparse_iff (G := G) (d := 2)).mp hsp S (by omega)
    simpa using hsp'
  let pairs := S.offDiag.image fun p : Fin n × Fin n ↦ s(p.1, p.2)
  have h6 : 6 ≤ pairs.card := by
    have h2 : 2 * pairs.card = S.offDiag.card := by
      have hsum : ∑ e ∈ pairs, (S.offDiag.filter fun p ↦ s(p.1, p.2) = e).card =
          S.offDiag.card := by
        rw [← Finset.card_biUnion]
        · refine congrArg Finset.card (Finset.ext fun ⟨a, b⟩ ↦ ?_)
          simp only [pairs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_offDiag,
            Finset.mem_image, Prod.exists]
          exact ⟨fun ⟨_, _, ⟨ha, hb, hne⟩, _⟩ ↦ ⟨ha, hb, hne⟩,
            fun ⟨ha, hb, hne⟩ ↦ ⟨s(a, b), ⟨a, b, ⟨ha, hb, hne⟩, rfl⟩, ⟨ha, hb, hne⟩, rfl⟩⟩
        · intro e₁ _ e₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          rintro ⟨a, b⟩ h₁ h₂
          exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
      have h2each : ∀ e ∈ pairs, (S.offDiag.filter fun p ↦ s(p.1, p.2) = e).card = 2 := by
        intro e he
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
        have hne : a ≠ b := (Finset.mem_offDiag.mp hab).2.2
        have hha := (Finset.mem_offDiag.mp hab).1
        have hhb := (Finset.mem_offDiag.mp hab).2.1
        have hpair : (S.offDiag.filter fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert,
            Finset.mem_singleton, Sym2.eq_iff, Prod.mk.injEq]
          exact ⟨fun ⟨_, heq⟩ ↦ heq, fun heq ↦ by
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨⟨hha, hhb, hne⟩, .inl ⟨rfl, rfl⟩⟩
            · exact ⟨⟨hhb, hha, hne.symm⟩, .inr ⟨rfl, rfl⟩⟩⟩
        rw [hpair, Finset.card_pair (fun h ↦ hne (Prod.mk.inj h).1)]
      rw [← hsum, Finset.sum_congr rfl h2each, Finset.sum_const, smul_eq_mul, mul_comm]
    have hoff : S.offDiag.card = 12 := by rw [Finset.offDiag_card, hS]
    omega
  have hle2 : pairs.card ≤ Nat.card (G.induce (S : Set (Fin n))).edgeSet := by
    have : ∀ e : pairs, ∃ e' : (G.induce (S : Set (Fin n))).edgeSet,
        Sym2.map Subtype.val e'.1 = e.1 := by
      rintro ⟨e, he⟩
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
      have ha := (Finset.mem_offDiag.mp hab).1
      have hb := (Finset.mem_offDiag.mp hab).2.1
      have hne := (Finset.mem_offDiag.mp hab).2.2
      exact ⟨⟨s(⟨a, ha⟩, ⟨b, hb⟩), hk4 a ha b hb hne⟩, rfl⟩
    choose f hf using this
    rw [← Fintype.card_coe pairs, Nat.card_eq_fintype_card]
    refine Fintype.card_le_of_injective f fun e₁ e₂ heq ↦ Subtype.ext ?_
    exact (hf e₁).symm.trans ((congrArg (fun x : _ ↦ Sym2.map Subtype.val x.1) heq).trans (hf e₂))
  omega

end FiniteGraphAndHennebergHelpers

section Section41Examples

/-- First rigid Euclidean factor $G_1$ in the 5-vertex decomposition example (Figure 4). -/
def exampleFiveG₁ : SimpleGraph (Fin 5) where
  Adj u w := u ≠ w ∧
    s(u, w) ∈ ({s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(0, 4), s(3, 4)} :
      Finset (Sym2 (Fin 5)))
  symm := ⟨fun u w h ↦ ⟨h.1.symm, (congrArg (· ∈ _) (Sym2.eq_swap (a := u) (b := w))).mp h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `exampleFiveG₁`. -/
@[simp]
theorem exampleFiveG₁_adj (u w : Fin 5) :
    exampleFiveG₁.Adj u w ↔ u ≠ w ∧
      s(u, w) ∈ ({s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(0, 4), s(3, 4)} :
        Finset (Sym2 (Fin 5))) := by rfl

/-- First connected Euclidean factor $H_1$ (a spanning tree) in the 5-vertex example (Figure 4). -/
def exampleFiveH₁ : SimpleGraph (Fin 5) where
  Adj u w := u ≠ w ∧ s(u, w) ∈ ({s(0, 3), s(1, 3), s(2, 3), s(2, 4)} : Finset (Sym2 (Fin 5)))
  symm := ⟨fun u w h ↦ ⟨h.1.symm, (congrArg (· ∈ _) (Sym2.eq_swap (a := u) (b := w))).mp h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `exampleFiveH₁`. -/
@[simp]
theorem exampleFiveH₁_adj (u w : Fin 5) :
    exampleFiveH₁.Adj u w ↔
      u ≠ w ∧ s(u, w) ∈ ({s(0, 3), s(1, 3), s(2, 3), s(2, 4)} : Finset (Sym2 (Fin 5))) := by
  rfl

/-- Second minimally rigid Euclidean factor $G_2$ in the 5-vertex example (Figure 4, L698). -/
def exampleFiveG₂ : SimpleGraph (Fin 5) where
  Adj u w := u ≠ w ∧
    s(u, w) ∈ ({s(0, 1), s(0, 2), s(0, 3), s(1, 3), s(0, 4), s(2, 4), s(3, 4)} :
      Finset (Sym2 (Fin 5)))
  symm := ⟨fun u w h ↦ ⟨h.1.symm, (congrArg (· ∈ _) (Sym2.eq_swap (a := u) (b := w))).mp h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `exampleFiveG₂`. -/
@[simp]
theorem exampleFiveG₂_adj (u w : Fin 5) :
    exampleFiveG₂.Adj u w ↔ u ≠ w ∧
      s(u, w) ∈ ({s(0, 1), s(0, 2), s(0, 3), s(1, 3), s(0, 4), s(2, 4), s(3, 4)} :
        Finset (Sym2 (Fin 5))) := by rfl

/-- Second disconnected factor $H_2$ (with cycle `{1, 2, 3}` on `Fin 5`) in Figure 4 and L698. -/
def exampleFiveH₂ : SimpleGraph (Fin 5) where
  Adj u w := u ≠ w ∧ s(u, w) ∈ ({s(0, 3), s(1, 2), s(1, 3), s(2, 3)} : Finset (Sym2 (Fin 5)))
  symm := ⟨fun u w h ↦ ⟨h.1.symm, (congrArg (· ∈ _) (Sym2.eq_swap (a := u) (b := w))).mp h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `exampleFiveH₂`. -/
@[simp]
theorem exampleFiveH₂_adj (u w : Fin 5) :
    exampleFiveH₂.Adj u w ↔
      u ≠ w ∧ s(u, w) ∈ ({s(0, 3), s(1, 2), s(1, 3), s(2, 3)} : Finset (Sym2 (Fin 5))) := by
  rfl

/-- Third non-rigid Euclidean factor $G_3$ (containing $K_4$ on `{0, 1, 2, 3}`) in Figure 4. -/
def exampleFiveG₃ : SimpleGraph (Fin 5) where
  Adj u w := u ≠ w ∧
    s(u, w) ∈ ({s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3), s(0, 4)} :
      Finset (Sym2 (Fin 5)))
  symm := ⟨fun u w h ↦ ⟨h.1.symm, (congrArg (· ∈ _) (Sym2.eq_swap (a := u) (b := w))).mp h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `exampleFiveG₃`. -/
@[simp]
theorem exampleFiveG₃_adj (u w : Fin 5) :
    exampleFiveG₃.Adj u w ↔ u ≠ w ∧
      s(u, w) ∈ ({s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3), s(0, 4)} :
        Finset (Sym2 (Fin 5))) := by rfl

/-- Third spanning-tree factor $H_3$ in the 5-vertex example (Figure 4). -/
def exampleFiveH₃ : SimpleGraph (Fin 5) where
  Adj u w := u ≠ w ∧ s(u, w) ∈ ({s(0, 3), s(1, 3), s(2, 4), s(3, 4)} : Finset (Sym2 (Fin 5)))
  symm := ⟨fun u w h ↦ ⟨h.1.symm, (congrArg (· ∈ _) (Sym2.eq_swap (a := u) (b := w))).mp h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `exampleFiveH₃`. -/
@[simp]
theorem exampleFiveH₃_adj (u w : Fin 5) :
    exampleFiveH₃.Adj u w ↔
      u ≠ w ∧ s(u, w) ∈ ({s(0, 3), s(1, 3), s(2, 4), s(3, 4)} : Finset (Sym2 (Fin 5))) := by
  rfl

/-- The 5-vertex conic graph $\tilde{\Gamma}$ of Section 4.1 (Figures 3 and 4). -/
def exampleFiveConicGraph : ConicGraph (Fin 5) :=
  ConicGraph.ofUnion exampleFiveG₁ exampleFiveH₁

/-- Definitional equation for `exampleFiveConicGraph`. -/
theorem exampleFiveConicGraph_def :
    exampleFiveConicGraph = ConicGraph.ofUnion exampleFiveG₁ exampleFiveH₁ := by rfl

/-- $(G_1, H_1)$ is a decomposition of `exampleFiveConicGraph`. -/
theorem isConicDecomposition_exampleFive_one :
    IsConicDecomposition exampleFiveConicGraph exampleFiveG₁ exampleFiveH₁ :=
  isConicDecomposition_iff.mpr exampleFiveConicGraph_def.symm

/-- $(G_2, H_2)$ is a decomposition of `exampleFiveConicGraph` (`article.tex` L434). -/
theorem isConicDecomposition_exampleFive_two :
    IsConicDecomposition exampleFiveConicGraph exampleFiveG₂ exampleFiveH₂ := by
  rw [isConicDecomposition_iff, exampleFiveConicGraph_def]
  ext u w
  · simp only [ConicGraph.ofUnion_simpleGraph, SimpleGraph.sup_adj, SimpleGraph.sdiff_adj,
      exampleFiveG₁_adj, exampleFiveH₁_adj, exampleFiveG₂_adj, exampleFiveH₂_adj]
    fin_cases u <;> fin_cases w <;> decide
  · simp only [ConicGraph.ofUnion_doubleGraph, SimpleGraph.inf_adj,
      exampleFiveG₁_adj, exampleFiveH₁_adj, exampleFiveG₂_adj, exampleFiveH₂_adj]
    fin_cases u <;> fin_cases w <;> decide

/-- $(G_3, H_3)$ is a decomposition of `exampleFiveConicGraph` (`article.tex` L434). -/
theorem isConicDecomposition_exampleFive_three :
    IsConicDecomposition exampleFiveConicGraph exampleFiveG₃ exampleFiveH₃ := by
  rw [isConicDecomposition_iff, exampleFiveConicGraph_def]
  ext u w
  · simp only [ConicGraph.ofUnion_simpleGraph, SimpleGraph.sup_adj, SimpleGraph.sdiff_adj,
      exampleFiveG₁_adj, exampleFiveH₁_adj, exampleFiveG₃_adj, exampleFiveH₃_adj]
    fin_cases u <;> fin_cases w <;> decide
  · simp only [ConicGraph.ofUnion_doubleGraph, SimpleGraph.inf_adj,
      exampleFiveG₁_adj, exampleFiveH₁_adj, exampleFiveG₃_adj, exampleFiveH₃_adj]
    fin_cases u <;> fin_cases w <;> decide

/-- $G_1$ is minimally rigid in $\mathbb{R}^2$ (`article.tex` L434 & L698). -/
theorem isMinimallyRigidGraph_exampleFiveG₁ : exampleFiveG₁.IsMinimallyRigidGraph 2 := by
  let _ : DecidableRel exampleFiveG₁.Adj := fun u w ↦
    decidable_of_iff _ (exampleFiveG₁_adj u w).symm
  have h3 := isInfinitesimallyRigid_induce_triangle exampleFiveG₁ {0, 1, 3} 0 1 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have h4 := isInfinitesimallyRigid_induce_insert_of_degTwo exampleFiveG₁ {0, 1, 3} 4 0 3
    (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have h5 := isInfinitesimallyRigid_induce_insert_of_degTwo exampleFiveG₁
    (insert (4 : Fin 5) {0, 1, 3}) 2 0 1 (by decide) (by decide) (by decide) (by decide)
    (by decide) h4
  have huniv : insert (2 : Fin 5) (insert (4 : Fin 5) ({0, 1, 3} : Finset (Fin 5))) =
      Finset.univ := by decide
  rw [huniv] at h5
  refine (SimpleGraph.isMinimallyRigidGraph_iff_isRigidGraph_and_card_edgeSet (d := 2)
    (by decide)).mpr ⟨isRigidGraph_two_of_induce_univ exampleFiveG₁ h5, ?_⟩
  rw [natCard_edgeSet_of_adj_iff exampleFiveG₁ _ exampleFiveG₁_adj (by decide), Fintype.card_fin]
  decide

/-- $H_1$ is a spanning tree on `Fin 5` (`article.tex` L434). -/
theorem isTree_exampleFiveH₁ : exampleFiveH₁.IsTree := by
  let _ : DecidableRel exampleFiveH₁.Adj := fun u w ↦
    decidable_of_iff _ (exampleFiveH₁_adj u w).symm
  have hr : ∀ v : Fin 5, exampleFiveH₁.Reachable 3 v := by
    intro v
    have h03 : exampleFiveH₁.Adj 3 0 := by decide
    have h13 : exampleFiveH₁.Adj 3 1 := by decide
    have h23 : exampleFiveH₁.Adj 3 2 := by decide
    have h24 : exampleFiveH₁.Adj 2 4 := by decide
    fin_cases v
    · exact h03.reachable
    · exact h13.reachable
    · exact h23.reachable
    · exact .refl _
    · exact h23.reachable.trans h24.reachable
  refine SimpleGraph.isTree_iff_connected_and_card.mpr
    ⟨{ preconnected := fun u w ↦ (hr u).symm.trans (hr w), nonempty := ⟨3⟩ }, ?_⟩
  rw [natCard_edgeSet_of_adj_iff exampleFiveH₁ _ exampleFiveH₁_adj (by decide),
    Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

/-- $G_2$ is minimally rigid in $\mathbb{R}^2$ (`article.tex` L434 & L698). -/
theorem isMinimallyRigidGraph_exampleFiveG₂ : exampleFiveG₂.IsMinimallyRigidGraph 2 := by
  let _ : DecidableRel exampleFiveG₂.Adj := fun u w ↦
    decidable_of_iff _ (exampleFiveG₂_adj u w).symm
  have h3 := isInfinitesimallyRigid_induce_triangle exampleFiveG₂ {0, 1, 3} 0 1 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have h4 := isInfinitesimallyRigid_induce_insert_of_degTwo exampleFiveG₂ {0, 1, 3} 4 0 3
    (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have h5 := isInfinitesimallyRigid_induce_insert_of_degTwo exampleFiveG₂
    (insert (4 : Fin 5) {0, 1, 3}) 2 0 4 (by decide) (by decide) (by decide) (by decide)
    (by decide) h4
  have huniv : insert (2 : Fin 5) (insert (4 : Fin 5) ({0, 1, 3} : Finset (Fin 5))) =
      Finset.univ := by decide
  rw [huniv] at h5
  refine (SimpleGraph.isMinimallyRigidGraph_iff_isRigidGraph_and_card_edgeSet (d := 2)
    (by decide)).mpr ⟨isRigidGraph_two_of_induce_univ exampleFiveG₂ h5, ?_⟩
  rw [natCard_edgeSet_of_adj_iff exampleFiveG₂ _ exampleFiveG₂_adj (by decide), Fintype.card_fin]
  decide

/-- $H_2$ is disconnected (vertex `4` is isolated; `article.tex` L434). -/
theorem not_connected_exampleFiveH₂ : ¬ exampleFiveH₂.Connected := by
  intro hconn
  obtain ⟨w⟩ := hconn 4 0
  cases w with
  | @cons _ b _ hadj _ =>
    rw [exampleFiveH₂_adj] at hadj
    fin_cases b <;> revert hadj <;> decide

/-- The restriction of $H_2$ to $U = \{0, 1, 2, 3\}$ is connected and contains the cycle
$\{1, 2, 3\}$ (`article.tex` L698). -/
theorem connected_and_not_isAcyclic_induce_exampleFiveH₂ :
    (exampleFiveH₂.induce ({0, 1, 2, 3} : Set (Fin 5))).Connected ∧
      ¬ (exampleFiveH₂.induce ({0, 1, 2, 3} : Set (Fin 5))).IsAcyclic := by
  let U : Set (Fin 5) := {0, 1, 2, 3}
  have h0 : (0 : Fin 5) ∈ U := by simp [U]
  have h1 : (1 : Fin 5) ∈ U := by simp [U]
  have h2 : (2 : Fin 5) ∈ U := by simp [U]
  have h3 : (3 : Fin 5) ∈ U := by simp [U]
  have hconn : (exampleFiveH₂.induce U).Connected := by
    have hr : ∀ x : U, (exampleFiveH₂.induce U).Reachable ⟨3, h3⟩ x := by
      rintro ⟨x, hx⟩
      have h30 : (exampleFiveH₂.induce U).Adj ⟨3, h3⟩ ⟨0, h0⟩ :=
        (exampleFiveH₂_adj 3 0).mpr (by decide)
      have h31 : (exampleFiveH₂.induce U).Adj ⟨3, h3⟩ ⟨1, h1⟩ :=
        (exampleFiveH₂_adj 3 1).mpr (by decide)
      have h32 : (exampleFiveH₂.induce U).Adj ⟨3, h3⟩ ⟨2, h2⟩ :=
        (exampleFiveH₂_adj 3 2).mpr (by decide)
      fin_cases x
      · exact h30.reachable
      · exact h31.reachable
      · exact h32.reachable
      · exact .refl _
      · exact absurd hx (by simp [U])
    exact { preconnected := fun a b ↦ (hr a).symm.trans (hr b), nonempty := ⟨⟨3, h3⟩⟩ }
  have hnacyc : ¬ (exampleFiveH₂.induce U).IsAcyclic := by
    intro hacyc
    have h12 : (exampleFiveH₂.induce U).Adj ⟨1, h1⟩ ⟨2, h2⟩ :=
      (exampleFiveH₂_adj 1 2).mpr (by decide)
    have h13 : (exampleFiveH₂.induce U).Adj ⟨1, h1⟩ ⟨3, h3⟩ :=
      (exampleFiveH₂_adj 1 3).mpr (by decide)
    have h32 : (exampleFiveH₂.induce U).Adj ⟨3, h3⟩ ⟨2, h2⟩ :=
      (exampleFiveH₂_adj 3 2).mpr (by decide)
    have hbr := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hacyc h12
    rw [SimpleGraph.isBridge_iff, SimpleGraph.reachable_deleteEdges_iff_exists_walk] at hbr
    let w : (exampleFiveH₂.induce U).Walk ⟨1, h1⟩ ⟨2, h2⟩ :=
      SimpleGraph.Walk.cons h13 (SimpleGraph.Walk.cons h32 .nil)
    exact hbr ⟨w, by simp [w]⟩
  exact ⟨hconn, hnacyc⟩

/-- `exampleFiveConicGraph` is minimally rigid and rigid in $\mathbb{R}^2$ (`article.tex` L434). -/
theorem isRigidIn_exampleFiveConicGraph : exampleFiveConicGraph.IsRigidIn 2 := by
  have hmin : exampleFiveConicGraph.IsMinimallyRigidIn 2 := by
    rw [exampleFiveConicGraph_def]
    exact isMinimallyRigidIn_ofUnion_of_isMinimallyRigidGraph_of_isTree (by decide)
      isMinimallyRigidGraph_exampleFiveG₁ isTree_exampleFiveH₁
  exact hmin.isRigidIn

/-- $H_3$ is a spanning tree on `Fin 5` (`article.tex` L434). -/
theorem isTree_exampleFiveH₃ : exampleFiveH₃.IsTree := by
  let _ : DecidableRel exampleFiveH₃.Adj := fun u w ↦
    decidable_of_iff _ (exampleFiveH₃_adj u w).symm
  have hr : ∀ v : Fin 5, exampleFiveH₃.Reachable 3 v := by
    intro v
    have h30 : exampleFiveH₃.Adj 3 0 := by decide
    have h31 : exampleFiveH₃.Adj 3 1 := by decide
    have h34 : exampleFiveH₃.Adj 3 4 := by decide
    have h42 : exampleFiveH₃.Adj 4 2 := by decide
    fin_cases v
    · exact h30.reachable
    · exact h31.reachable
    · exact h34.reachable.trans h42.reachable
    · exact .refl _
    · exact h34.reachable
  refine SimpleGraph.isTree_iff_connected_and_card.mpr
    ⟨{ preconnected := fun u w ↦ (hr u).symm.trans (hr w), nonempty := ⟨3⟩ }, ?_⟩
  rw [natCard_edgeSet_of_adj_iff exampleFiveH₃ _ exampleFiveH₃_adj (by decide),
    Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

/-- $G_3$ is not rigid in $\mathbb{R}^2$ since it contains $K_4$ on `{0, 1, 2, 3}`
(`article.tex` L434). -/
theorem not_isRigidGraph_exampleFiveG₃ : ¬ exampleFiveG₃.IsRigidGraph 2 := by
  let _ : DecidableRel exampleFiveG₃.Adj := fun u w ↦
    decidable_of_iff _ (exampleFiveG₃_adj u w).symm
  refine not_isRigidGraph_two_of_induce_k4 (by decide) exampleFiveG₃ ?_ {0, 1, 2, 3}
    (by decide) (by decide)
  rw [natCard_edgeSet_of_adj_iff exampleFiveG₃ _ exampleFiveG₃_adj (by decide)]
  decide

/-- Lemma 4.12 edge swap in `article.tex` L698: replacing $s(2, 4)$ by $s(1, 2)$ in $G_2$ yields
$G_1$. -/
theorem swapEdge_exampleFiveG₂_eq_exampleFiveG₁ (hdiag : ¬ s((1 : Fin 5), 2).IsDiag) :
    swapEdge exampleFiveG₂ s(2, 4) s(1, 2) hdiag = exampleFiveG₁ := by
  ext u w
  simp only [swapEdge_adj, exampleFiveG₂_adj, exampleFiveG₁_adj]
  fin_cases u <;> fin_cases w <;> decide

end Section41Examples

section Lemma413Counterexample

/-- Initial 7-vertex minimally rigid Euclidean graph $G$ in the counterexample to `article.tex`
L794–798 (`README.md#formalization-notes`). -/
def erratumSevenG : SimpleGraph (Fin 7) where
  Adj u w := u ≠ w ∧
    s(u, w) ∈ ({s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(0, 4), s(0, 5), s(0, 6), s(1, 5),
      s(1, 6), s(4, 5), s(4, 6)} : Finset (Sym2 (Fin 7)))
  symm := ⟨fun u w h ↦ ⟨h.1.symm, (congrArg (· ∈ _) (Sym2.eq_swap (a := u) (b := w))).mp h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `erratumSevenG`. -/
@[simp]
theorem erratumSevenG_adj (u w : Fin 7) :
    erratumSevenG.Adj u w ↔ u ≠ w ∧
      s(u, w) ∈ ({s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(0, 4), s(0, 5), s(0, 6), s(1, 5),
        s(1, 6), s(4, 5), s(4, 6)} : Finset (Sym2 (Fin 7))) := by rfl

/-- Initial 7-vertex 2-component graph $H$ (components `{0, 1, 2, 3, 4}` and `{5, 6}`) in the
counterexample to `article.tex` L794–798. -/
def erratumSevenH : SimpleGraph (Fin 7) where
  Adj u w := u ≠ w ∧
    s(u, w) ∈ ({s(0, 1), s(1, 2), s(0, 2), s(2, 3), s(3, 4), s(5, 6)} :
      Finset (Sym2 (Fin 7)))
  symm := ⟨fun u w h ↦ ⟨h.1.symm, (congrArg (· ∈ _) (Sym2.eq_swap (a := u) (b := w))).mp h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `erratumSevenH`. -/
@[simp]
theorem erratumSevenH_adj (u w : Fin 7) :
    erratumSevenH.Adj u w ↔ u ≠ w ∧
      s(u, w) ∈ ({s(0, 1), s(1, 2), s(0, 2), s(2, 3), s(3, 4), s(5, 6)} :
        Finset (Sym2 (Fin 7))) := by rfl

/-- Minimally rigid graph $G_1$ obtained by swapping $s(0, 5) \in E_G$ for $s(2, 3) \in E_H$ at
level $U_0 = \{0, 1, 2, 3, 4\}$. -/
def erratumSevenG₁ : SimpleGraph (Fin 7) where
  Adj u w := u ≠ w ∧
    s(u, w) ∈ ({s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3), s(0, 4), s(0, 6), s(1, 5),
      s(1, 6), s(4, 5), s(4, 6)} : Finset (Sym2 (Fin 7)))
  symm := ⟨fun u w h ↦ ⟨h.1.symm, (congrArg (· ∈ _) (Sym2.eq_swap (a := u) (b := w))).mp h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `erratumSevenG₁`. -/
@[simp]
theorem erratumSevenG₁_adj (u w : Fin 7) :
    erratumSevenG₁.Adj u w ↔ u ≠ w ∧
      s(u, w) ∈ ({s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3), s(0, 4), s(0, 6), s(1, 5),
        s(1, 6), s(4, 5), s(4, 6)} : Finset (Sym2 (Fin 7))) := by rfl

/-- Minimally rigid graph $G_2$ obtained by swapping $s(0, 4) \in E_G$ for $s(0, 1) \in E_H$ at
level $U_1 = \{0, 1, 2\}$. -/
def erratumSevenG₂ : SimpleGraph (Fin 7) where
  Adj u w := u ≠ w ∧
    s(u, w) ∈ ({s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(0, 5), s(0, 6), s(1, 5),
      s(1, 6), s(4, 5), s(4, 6)} : Finset (Sym2 (Fin 7)))
  symm := ⟨fun u w h ↦ ⟨h.1.symm, (congrArg (· ∈ _) (Sym2.eq_swap (a := u) (b := w))).mp h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `erratumSevenG₂`. -/
@[simp]
theorem erratumSevenG₂_adj (u w : Fin 7) :
    erratumSevenG₂.Adj u w ↔ u ≠ w ∧
      s(u, w) ∈ ({s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(0, 5), s(0, 6), s(1, 5),
        s(1, 6), s(4, 5), s(4, 6)} : Finset (Sym2 (Fin 7))) := by rfl

/-- Valid minimally rigid Euclidean factor $G^{**}$ in a valid decomposition $(G^{**}, H^{**})$ of
$G \cup H$. -/
def erratumSevenGStar : SimpleGraph (Fin 7) where
  Adj u w := u ≠ w ∧
    s(u, w) ∈ ({s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(3, 4), s(0, 5), s(0, 6),
      s(1, 5), s(1, 6), s(4, 6)} : Finset (Sym2 (Fin 7)))
  symm := ⟨fun u w h ↦ ⟨h.1.symm, (congrArg (· ∈ _) (Sym2.eq_swap (a := u) (b := w))).mp h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `erratumSevenGStar`. -/
@[simp]
theorem erratumSevenGStar_adj (u w : Fin 7) :
    erratumSevenGStar.Adj u w ↔ u ≠ w ∧
      s(u, w) ∈ ({s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(3, 4), s(0, 5), s(0, 6),
        s(1, 5), s(1, 6), s(4, 6)} : Finset (Sym2 (Fin 7))) := by rfl

/-- Valid spanning-tree factor $H^{**}$ in a valid decomposition $(G^{**}, H^{**})$ of
$G \cup H$. -/
def erratumSevenHStar : SimpleGraph (Fin 7) where
  Adj u w := u ≠ w ∧
    s(u, w) ∈ ({s(1, 2), s(0, 2), s(2, 3), s(0, 4), s(4, 5), s(5, 6)} :
      Finset (Sym2 (Fin 7)))
  symm := ⟨fun u w h ↦ ⟨h.1.symm, (congrArg (· ∈ _) (Sym2.eq_swap (a := u) (b := w))).mp h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `erratumSevenHStar`. -/
@[simp]
theorem erratumSevenHStar_adj (u w : Fin 7) :
    erratumSevenHStar.Adj u w ↔ u ≠ w ∧
      s(u, w) ∈ ({s(1, 2), s(0, 2), s(2, 3), s(0, 4), s(4, 5), s(5, 6)} :
        Finset (Sym2 (Fin 7))) := by rfl

/-- Output graph $G'' = (G \setminus \{04, 05\}) \cup \{01, 23\}$ produced by `article.tex`
L794–798's backward sequential swap procedure. -/
def erratumSevenGBad : SimpleGraph (Fin 7) where
  Adj u w := u ≠ w ∧
    s(u, w) ∈ ({s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3), s(0, 6), s(1, 5),
      s(1, 6), s(4, 5), s(4, 6)} : Finset (Sym2 (Fin 7)))
  symm := ⟨fun u w h ↦ ⟨h.1.symm, (congrArg (· ∈ _) (Sym2.eq_swap (a := u) (b := w))).mp h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `erratumSevenGBad`. -/
@[simp]
theorem erratumSevenGBad_adj (u w : Fin 7) :
    erratumSevenGBad.Adj u w ↔ u ≠ w ∧
      s(u, w) ∈ ({s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3), s(0, 6), s(1, 5),
        s(1, 6), s(4, 5), s(4, 6)} : Finset (Sym2 (Fin 7))) := by rfl

/-- $G$ is minimally rigid in $\mathbb{R}^2$. -/
theorem isMinimallyRigidGraph_erratumSevenG : erratumSevenG.IsMinimallyRigidGraph 2 := by
  let _ : DecidableRel erratumSevenG.Adj := fun u w ↦
    decidable_of_iff _ (erratumSevenG_adj u w).symm
  have h3 := isInfinitesimallyRigid_induce_triangle erratumSevenG {0, 4, 5} 0 4 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have h4 := isInfinitesimallyRigid_induce_insert_of_degTwo erratumSevenG {0, 4, 5} 6 0 4
    (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have h5 := isInfinitesimallyRigid_induce_insert_of_degTwo erratumSevenG
    (insert (6 : Fin 7) {0, 4, 5}) 1 5 6 (by decide) (by decide) (by decide) (by decide)
    (by decide) h4
  have h6 := isInfinitesimallyRigid_induce_insert_of_degTwo erratumSevenG
    (insert (1 : Fin 7) (insert 6 {0, 4, 5})) 2 0 1 (by decide) (by decide) (by decide)
    (by decide) (by decide) h5
  have h7 := isInfinitesimallyRigid_induce_insert_of_degTwo erratumSevenG
    (insert (2 : Fin 7) (insert 1 (insert 6 {0, 4, 5}))) 3 0 1 (by decide) (by decide)
    (by decide) (by decide) (by decide) h6
  have huniv :
      insert (3 : Fin 7) (insert (2 : Fin 7) (insert (1 : Fin 7)
        (insert (6 : Fin 7) ({0, 4, 5} : Finset (Fin 7))))) = Finset.univ := by decide
  rw [huniv] at h7
  refine (SimpleGraph.isMinimallyRigidGraph_iff_isRigidGraph_and_card_edgeSet (d := 2)
    (by decide)).mpr ⟨isRigidGraph_two_of_induce_univ erratumSevenG h7, ?_⟩
  rw [natCard_edgeSet_of_adj_iff erratumSevenG _ erratumSevenG_adj (by decide), Fintype.card_fin]
  decide

/-- $G_1 = \mathrm{swapEdge}(G, 05, 23)$ is minimally rigid in $\mathbb{R}^2$. -/
theorem isMinimallyRigidGraph_erratumSevenG₁ : erratumSevenG₁.IsMinimallyRigidGraph 2 := by
  let _ : DecidableRel erratumSevenG₁.Adj := fun u w ↦
    decidable_of_iff _ (erratumSevenG₁_adj u w).symm
  have h3 := isInfinitesimallyRigid_induce_triangle erratumSevenG₁ {0, 2, 3} 0 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have h4 := isInfinitesimallyRigid_induce_insert_of_degTwo erratumSevenG₁ {0, 2, 3} 1 2 3
    (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have h5 := isInfinitesimallyRigid_induce_insert_of_degTwo erratumSevenG₁
    (insert (1 : Fin 7) {0, 2, 3}) 6 0 1 (by decide) (by decide) (by decide) (by decide)
    (by decide) h4
  have h6 := isInfinitesimallyRigid_induce_insert_of_degTwo erratumSevenG₁
    (insert (6 : Fin 7) (insert 1 {0, 2, 3})) 4 0 6 (by decide) (by decide) (by decide)
    (by decide) (by decide) h5
  have h7 := isInfinitesimallyRigid_induce_insert_of_degTwo erratumSevenG₁
    (insert (4 : Fin 7) (insert 6 (insert 1 {0, 2, 3}))) 5 1 4 (by decide) (by decide)
    (by decide) (by decide) (by decide) h6
  have huniv :
      insert (5 : Fin 7) (insert (4 : Fin 7) (insert (6 : Fin 7)
        (insert (1 : Fin 7) ({0, 2, 3} : Finset (Fin 7))))) = Finset.univ := by decide
  rw [huniv] at h7
  refine (SimpleGraph.isMinimallyRigidGraph_iff_isRigidGraph_and_card_edgeSet (d := 2)
    (by decide)).mpr ⟨isRigidGraph_two_of_induce_univ erratumSevenG₁ h7, ?_⟩
  rw [natCard_edgeSet_of_adj_iff erratumSevenG₁ _ erratumSevenG₁_adj (by decide), Fintype.card_fin]
  decide

/-- $G_2 = \mathrm{swapEdge}(G, 04, 01)$ is minimally rigid in $\mathbb{R}^2$. -/
theorem isMinimallyRigidGraph_erratumSevenG₂ : erratumSevenG₂.IsMinimallyRigidGraph 2 := by
  let _ : DecidableRel erratumSevenG₂.Adj := fun u w ↦
    decidable_of_iff _ (erratumSevenG₂_adj u w).symm
  have h3 := isInfinitesimallyRigid_induce_triangle erratumSevenG₂ {0, 1, 2} 0 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have h4 := isInfinitesimallyRigid_induce_insert_of_degTwo erratumSevenG₂ {0, 1, 2} 3 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have h5 := isInfinitesimallyRigid_induce_insert_of_degTwo erratumSevenG₂
    (insert (3 : Fin 7) {0, 1, 2}) 5 0 1 (by decide) (by decide) (by decide) (by decide)
    (by decide) h4
  have h6 := isInfinitesimallyRigid_induce_insert_of_degTwo erratumSevenG₂
    (insert (5 : Fin 7) (insert 3 {0, 1, 2})) 6 0 1 (by decide) (by decide) (by decide)
    (by decide) (by decide) h5
  have h7 := isInfinitesimallyRigid_induce_insert_of_degTwo erratumSevenG₂
    (insert (6 : Fin 7) (insert 5 (insert 3 {0, 1, 2}))) 4 5 6 (by decide) (by decide)
    (by decide) (by decide) (by decide) h6
  have huniv :
      insert (4 : Fin 7) (insert (6 : Fin 7) (insert (5 : Fin 7)
        (insert (3 : Fin 7) ({0, 1, 2} : Finset (Fin 7))))) = Finset.univ := by decide
  rw [huniv] at h7
  refine (SimpleGraph.isMinimallyRigidGraph_iff_isRigidGraph_and_card_edgeSet (d := 2)
    (by decide)).mpr ⟨isRigidGraph_two_of_induce_univ erratumSevenG₂ h7, ?_⟩
  rw [natCard_edgeSet_of_adj_iff erratumSevenG₂ _ erratumSevenG₂_adj (by decide), Fintype.card_fin]
  decide

/-- $G^{**}$ is minimally rigid in $\mathbb{R}^2$. -/
theorem isMinimallyRigidGraph_erratumSevenGStar : erratumSevenGStar.IsMinimallyRigidGraph 2 := by
  let _ : DecidableRel erratumSevenGStar.Adj := fun u w ↦
    decidable_of_iff _ (erratumSevenGStar_adj u w).symm
  have h3 := isInfinitesimallyRigid_induce_triangle erratumSevenGStar {0, 1, 2} 0 1 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have h4 := isInfinitesimallyRigid_induce_insert_of_degTwo erratumSevenGStar {0, 1, 2} 3 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) h3
  have h5 := isInfinitesimallyRigid_induce_insert_of_degTwo erratumSevenGStar
    (insert (3 : Fin 7) {0, 1, 2}) 5 0 1 (by decide) (by decide) (by decide) (by decide)
    (by decide) h4
  have h6 := isInfinitesimallyRigid_induce_insert_of_degTwo erratumSevenGStar
    (insert (5 : Fin 7) (insert 3 {0, 1, 2})) 6 0 1 (by decide) (by decide) (by decide)
    (by decide) (by decide) h5
  have h7 := isInfinitesimallyRigid_induce_insert_of_degTwo erratumSevenGStar
    (insert (6 : Fin 7) (insert 5 (insert 3 {0, 1, 2}))) 4 3 6 (by decide) (by decide)
    (by decide) (by decide) (by decide) h6
  have huniv :
      insert (4 : Fin 7) (insert (6 : Fin 7) (insert (5 : Fin 7)
        (insert (3 : Fin 7) ({0, 1, 2} : Finset (Fin 7))))) = Finset.univ := by decide
  rw [huniv] at h7
  refine (SimpleGraph.isMinimallyRigidGraph_iff_isRigidGraph_and_card_edgeSet (d := 2)
    (by decide)).mpr ⟨isRigidGraph_two_of_induce_univ erratumSevenGStar h7, ?_⟩
  rw [natCard_edgeSet_of_adj_iff erratumSevenGStar _ erratumSevenGStar_adj (by decide),
    Fintype.card_fin]
  decide

/-- $H^{**}$ is a spanning tree on `Fin 7`. -/
theorem isTree_erratumSevenHStar : erratumSevenHStar.IsTree := by
  let _ : DecidableRel erratumSevenHStar.Adj := fun u w ↦
    decidable_of_iff _ (erratumSevenHStar_adj u w).symm
  have hr : ∀ v : Fin 7, erratumSevenHStar.Reachable 2 v := by
    intro v
    have h21 : erratumSevenHStar.Adj 2 1 := by decide
    have h23 : erratumSevenHStar.Adj 2 3 := by decide
    have h20 : erratumSevenHStar.Adj 2 0 := by decide
    have h04 : erratumSevenHStar.Adj 0 4 := by decide
    have h45 : erratumSevenHStar.Adj 4 5 := by decide
    have h56 : erratumSevenHStar.Adj 5 6 := by decide
    fin_cases v
    · exact h20.reachable
    · exact h21.reachable
    · exact .refl _
    · exact h23.reachable
    · exact h20.reachable.trans h04.reachable
    · exact h20.reachable.trans (h04.reachable.trans h45.reachable)
    · exact h20.reachable.trans (h04.reachable.trans (h45.reachable.trans h56.reachable))
  refine SimpleGraph.isTree_iff_connected_and_card.mpr
    ⟨{ preconnected := fun u w ↦ (hr u).symm.trans (hr w), nonempty := ⟨2⟩ }, ?_⟩
  rw [natCard_edgeSet_of_adj_iff erratumSevenHStar _ erratumSevenHStar_adj (by decide),
    Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

/-- $G^{**} \cup H^{**} = G \cup H$ as conic graphs. -/
theorem ofUnion_erratumSevenStar_eq :
    ConicGraph.ofUnion erratumSevenGStar erratumSevenHStar =
      ConicGraph.ofUnion erratumSevenG erratumSevenH := by
  ext u w
  · simp only [ConicGraph.ofUnion_simpleGraph, SimpleGraph.sup_adj, SimpleGraph.sdiff_adj,
      erratumSevenGStar_adj, erratumSevenHStar_adj, erratumSevenG_adj, erratumSevenH_adj]
    fin_cases u <;> fin_cases w <;> decide
  · simp only [ConicGraph.ofUnion_doubleGraph, SimpleGraph.inf_adj,
      erratumSevenGStar_adj, erratumSevenHStar_adj, erratumSevenG_adj, erratumSevenH_adj]
    fin_cases u <;> fin_cases w <;> decide

/-- $G \cup H$ is minimally rigid in $\mathbb{R}^2$. -/
theorem isMinimallyRigidIn_erratumSeven :
    (ConicGraph.ofUnion erratumSevenG erratumSevenH).IsMinimallyRigidIn 2 := by
  rw [← ofUnion_erratumSevenStar_eq]
  exact isMinimallyRigidIn_ofUnion_of_isMinimallyRigidGraph_of_isTree (by decide)
    isMinimallyRigidGraph_erratumSevenGStar isTree_erratumSevenHStar

/-- $H$ has two connected components (`{0, 1, 2, 3, 4}` and `{5, 6}`). -/
theorem natCard_connectedComponent_erratumSevenH :
    Nat.card erratumSevenH.ConnectedComponent = 2 := by
  let _ : DecidableRel erratumSevenH.Adj := fun u w ↦
    decidable_of_iff _ (erratumSevenH_adj u w).symm
  have hcomp : ∀ x y : Fin 7, erratumSevenH.Reachable x y ↔
      ((x.1 ≤ 4 ∧ y.1 ≤ 4) ∨ (5 ≤ x.1 ∧ 5 ≤ y.1)) := by
    have h01 : erratumSevenH.Adj 0 1 := by decide
    have h02 : erratumSevenH.Adj 0 2 := by decide
    have h23 : erratumSevenH.Adj 2 3 := by decide
    have h34 : erratumSevenH.Adj 3 4 := by decide
    have h56 : erratumSevenH.Adj 5 6 := by decide
    have hr0 : ∀ z : Fin 7, z.1 ≤ 4 → erratumSevenH.Reachable 0 z := fun z hz ↦ by
      fin_cases z
      · exact .refl _
      · exact h01.reachable
      · exact h02.reachable
      · exact h02.reachable.trans h23.reachable
      · exact h02.reachable.trans (h23.reachable.trans h34.reachable)
      · exact absurd hz (by decide)
      · exact absurd hz (by decide)
    have hstay : ∀ {a b : Fin 7} (p : erratumSevenH.Walk a b),
        (a.1 ≤ 4 → b.1 ≤ 4) ∧ (5 ≤ a.1 → 5 ≤ b.1) := by
      intro a b p
      induction p with
      | nil => exact ⟨id, id⟩
      | @cons u v _ huv _ ih =>
        have huv' : (u.1 ≤ 4 ↔ v.1 ≤ 4) := by
          rw [erratumSevenH_adj] at huv
          simp only [Finset.mem_insert, Finset.mem_singleton] at huv
          rcases huv.2 with h | h | h | h | h | h <;>
            rcases Sym2.eq_iff.mp h with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rw [hu, hv] <;> decide
        exact ⟨fun ha ↦ ih.1 (huv'.mp ha), fun ha ↦
          Nat.not_lt.mp fun hlt ↦ (by omega : ¬ u.1 ≤ 4) (huv'.mpr (by omega))⟩
    intro x y
    constructor
    · rintro ⟨p⟩
      rcases le_or_gt x.1 4 with hx | hx
      · exact .inl ⟨hx, (hstay p).1 hx⟩
      · exact .inr ⟨by omega, (hstay p).2 (by omega)⟩
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact (hr0 x hx).symm.trans (hr0 y hy)
      · have hx' : x = 5 ∨ x = 6 := by
          rw [Fin.ext_iff, Fin.ext_iff]; change x.1 = 5 ∨ x.1 = 6; omega
        have hy' : y = 5 ∨ y = 6 := by
          rw [Fin.ext_iff, Fin.ext_iff]; change y.1 = 5 ∨ y.1 = 6; omega
        rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
        · exact .refl _
        · exact h56.reachable
        · exact h56.symm.reachable
        · exact .refl _
  let f : erratumSevenH.ConnectedComponent → Bool :=
    Quot.lift (fun x ↦ decide (x.1 ≤ 4)) fun a b hab ↦ by
      rcases (hcomp a b).mp hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · simp [ha, hb]
      · simp [show ¬ a.1 ≤ 4 by omega, show ¬ b.1 ≤ 4 by omega]
  let g : Bool → erratumSevenH.ConnectedComponent
    | true => erratumSevenH.connectedComponentMk 0
    | false => erratumSevenH.connectedComponentMk 5
  have heqv : Equiv erratumSevenH.ConnectedComponent Bool :=
    { toFun := f
      invFun := g
      left_inv := by
        intro c
        induction c using Quot.ind with | _ x =>
        change g (decide (x.1 ≤ 4)) = erratumSevenH.connectedComponentMk x
        by_cases hx : x.1 ≤ 4
        · rw [decide_eq_true hx]
          exact Quot.sound ((hcomp 0 x).mpr (.inl ⟨by decide, hx⟩))
        · rw [decide_eq_false hx]
          exact Quot.sound ((hcomp 5 x).mpr (.inr ⟨by decide, by omega⟩))
      right_inv := by intro b; cases b <;> rfl }
  rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- At the first selection step $U_0 = \{0, 1, 2, 3, 4\}$, $s(2, 3)$ is a bridge in
$H|_{U_0}$. -/
theorem isBridge_induce_erratumSevenH_U₀
    (h2 : (2 : Fin 7) ∈ ({0, 1, 2, 3, 4} : Set (Fin 7)))
    (h3 : (3 : Fin 7) ∈ ({0, 1, 2, 3, 4} : Set (Fin 7))) :
    (erratumSevenH.induce ({0, 1, 2, 3, 4} : Set (Fin 7))).IsBridge
      s(⟨2, h2⟩, ⟨3, h3⟩) := by
  let U₀ : Set (Fin 7) := {0, 1, 2, 3, 4}
  let HU := erratumSevenH.induce U₀
  rw [SimpleGraph.isBridge_iff, SimpleGraph.reachable_deleteEdges_iff_exists_walk]
  rintro ⟨p, hp⟩
  let S : Set U₀ := {y | y.1 = 0 ∨ y.1 = 1 ∨ y.1 = 2}
  have hstay : ∀ {x y : U₀} (q : HU.Walk x y),
      s(⟨2, h2⟩, ⟨3, h3⟩) ∉ q.edges → x ∈ S → y ∈ S := by
    intro x y q hqe hx
    induction q with
    | nil => exact hx
    | @cons a b c hab q' ih =>
      have hne : s(a, b) ≠ s(⟨2, h2⟩, ⟨3, h3⟩) :=
        fun heq ↦ hqe (heq ▸ List.Mem.head _)
      have hbS : b ∈ S := by
        rcases a with ⟨av, ha⟩; rcases b with ⟨bv, hb⟩
        have hadj := (erratumSevenH_adj av bv).mp hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at hadj
        change av = 0 ∨ av = 1 ∨ av = 2 at hx
        change bv = 0 ∨ bv = 1 ∨ bv = 2
        rcases hadj.2 with h | h | h | h | h | h <;>
          rcases Sym2.eq_iff.mp h with ⟨hav, hbv⟩ | ⟨hav, hbv⟩
        · exact .inr (.inl hbv)
        · exact .inl hbv
        · exact .inr (.inr hbv)
        · exact .inr (.inl hbv)
        · exact .inr (.inr hbv)
        · exact .inl hbv
        · exact False.elim (hne (Sym2.eq_iff.mpr (.inl ⟨Subtype.ext hav, Subtype.ext hbv⟩)))
        · rcases hx with h0 | h0 | h0 <;> simp [hav] at h0
        · rcases hx with h0 | h0 | h0 <;> simp [hav] at h0
        · rcases hx with h0 | h0 | h0 <;> simp [hav] at h0
        · rcases hx with h0 | h0 | h0 <;> simp [hav] at h0
        · rcases hx with h0 | h0 | h0 <;> simp [hav] at h0
      exact ih (fun hm ↦ hqe (List.Mem.tail _ hm)) hbS
  have h3S := hstay p hp (show (⟨2, h2⟩ : U₀) ∈ S from .inr (.inr rfl))
  rcases h3S with h | h | h <;> simp at h

/-- At the second selection step $U_1 = \{0, 1, 2\}$, $s(0, 1)$ lies on the cycle `{0, 1, 2}` of
$H$ (it is not a bridge of $H$). -/
theorem not_isBridge_erratumSevenH_01 : ¬ erratumSevenH.IsBridge s(0, 1) := by
  let _ : DecidableRel erratumSevenH.Adj := fun u w ↦
    decidable_of_iff _ (erratumSevenH_adj u w).symm
  rw [SimpleGraph.isBridge_iff, not_not, SimpleGraph.reachable_deleteEdges_iff_exists_walk]
  have h02 : erratumSevenH.Adj 0 2 := by decide
  have h21 : erratumSevenH.Adj 2 1 := by decide
  exact ⟨SimpleGraph.Walk.cons h02 (SimpleGraph.Walk.cons h21 .nil), by simp⟩

/-- The single swaps give $G_1$ and $G_2$, and L794–798's backward sequential swap yields
$G''$. -/
theorem erratumSeven_swap_identities
    (h1 : ¬ s((2 : Fin 7), 3).IsDiag) (h2 : ¬ s((0 : Fin 7), 1).IsDiag) :
    swapEdge erratumSevenG s(0, 5) s(2, 3) h1 = erratumSevenG₁ ∧
    swapEdge erratumSevenG s(0, 4) s(0, 1) h2 = erratumSevenG₂ ∧
    swapEdge (swapEdge erratumSevenG s(0, 4) s(0, 1) h2) s(0, 5) s(2, 3) h1 =
      erratumSevenGBad := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext u w; simp only [swapEdge_adj, erratumSevenG_adj,
    erratumSevenG₁_adj, erratumSevenG₂_adj, erratumSevenGBad_adj]; fin_cases u <;> fin_cases w <;>
    decide)

/-- The graph $G'' = (G \setminus \{04, 05\}) \cup \{01, 23\}$ produced by `article.tex` L794–798's
backward procedure contains $K_4$ on `{0, 1, 2, 3}` and is not rigid (nor minimally rigid) in
$\mathbb{R}^2$. -/
theorem not_isRigidGraph_erratumSevenGBad : ¬ erratumSevenGBad.IsRigidGraph 2 := by
  let _ : DecidableRel erratumSevenGBad.Adj := fun u w ↦
    decidable_of_iff _ (erratumSevenGBad_adj u w).symm
  refine not_isRigidGraph_two_of_induce_k4 (by decide) erratumSevenGBad ?_ {0, 1, 2, 3}
    (by decide) (by decide)
  rw [natCard_edgeSet_of_adj_iff erratumSevenGBad _ erratumSevenGBad_adj (by decide)]
  decide

/-- Consequently $G''$ is not minimally rigid in $\mathbb{R}^2$
(`README.md#formalization-notes`). -/
theorem not_isMinimallyRigidGraph_erratumSevenGBad :
    ¬ erratumSevenGBad.IsMinimallyRigidGraph 2 :=
  fun h ↦ not_isRigidGraph_erratumSevenGBad h.isRigidGraph

end Lemma413Counterexample

end Papers.arxiv_2207_03310
