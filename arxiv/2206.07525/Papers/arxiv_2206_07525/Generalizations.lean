module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya Sankar, "Homotopy and the Homomorphism
   Threshold of Odd Cycles", arXiv:2206.07525v1, https://arxiv.org/abs/2206.07525.
   Copyright © 2022 Maya Sankar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Papers.arxiv_2206_07525.BorsukGraph
public import Papers.arxiv_2206_07525.ClosureBound
public import Papers.arxiv_2206_07525.DegenerateRadius
public import Papers.arxiv_2206_07525.FundamentalGroup
public import Papers.arxiv_2206_07525.OddCycleEars

import Mathlib.Tactic.Abel

/-!
# Generalizations, Cyclic Fundamental Group Thresholds, and Concluding Results

Under standard Lean axioms, this module formalizes Section 7 ("Concluding Remarks") of Maya
Sankar, *Homotopy and the Homomorphism Threshold of Odd Cycles* (`arXiv:2206.07525v1`):

1. Strong chromatic-number conjecture (`StrongMainConjecture`), `K_{2r}` sharpness
   (`isSimplyConnected_top_of_four_le`,
   `exists_simplyConnected_chromaticNumber_eq_two_mul_witness`), `(m + 2)`-coloring of
   `borsukGraph m ε` (`borsukGraph_colorable_succ_succ`), and `δ`-approximations
   (`exists_isBorsukApproxSet`).
2. Cyclic discrete fundamental groups (`HasCyclicFundamentalGroup`), invariance of mod-2
   intersection invariants on odd closed walks (`HasCyclicFundamentalGroup.walkInv_eq_of_odd`),
   and the generalized main theorem (`mainthm_gen`, `mainthm_gen_colorable`).
3. Cyclic-fundamental-group minimum-degree threshold (`IsCycAdmissible`, `cycThreshold`), the
   balanced blowup of `C₅` (`balancedBlowupC5 m`), and the proof that `balancedBlowupC5 m` (`m ≥ 1`)
   is triangle-free with minimum degree `2m = (2/5)|V|`, discrete fundamental group isomorphic to
   `ℤ` (`discreteFundamentalGroup_balancedBlowupC5_mulEquiv`), cyclic `π₁`, and is not simply
   connected.

## Source correspondence

* `main.tex`, Section 7 (lines 1008–1050):
  `\label{conj:mainthm-strong}`, `\label{mainthm-gen}`, `IsCycAdmissible`, `cycThreshold`, and
  `balancedBlowupC5`.
-/

public section

namespace Papers.arxiv_2206_07525

open SimpleGraph

/-! ### 1. Strong Main Conjecture, $K_{2r}$ Sharpness, and Borsuk Colorings -/

section StrongConjecture

universe u v

/-- Strong chromatic bound conjecture: if `G` is simply connected, `r ≥ 2`, `φ : G →g H` maps into
a `C_{2r+1}`-free graph `H`, and some odd cycle `C` of `G` has `|φ(V(C))| ≤ 2r + 2`, then
`G.chromaticNumber ≤ 2r`. -/
@[expose] def StrongMainConjecture : Prop :=
  ∀ {V : Type u} {W : Type v} (G : SimpleGraph V) (H : SimpleGraph W) {r : ℕ}, 2 ≤ r →
    IsSimplyConnected G → ∀ (φ : G →g H), (cycleGraph (2 * r + 1)).Free H →
      (∃ (v₀ : V) (C : G.Walk v₀ v₀), C.IsCycle ∧ Odd C.length ∧
        Set.ncard (φ '' {v | v ∈ C.support}) ≤ 2 * r + 2) →
      G.chromaticNumber ≤ ((2 * r : ℕ) : ℕ∞)

lemma strongMainConjecture_def :
    StrongMainConjecture.{u, v} ↔
      ∀ {V : Type u} {W : Type v} (G : SimpleGraph V) (H : SimpleGraph W) {r : ℕ}, 2 ≤ r →
        IsSimplyConnected G → ∀ (φ : G →g H), (cycleGraph (2 * r + 1)).Free H →
          (∃ (v₀ : V) (C : G.Walk v₀ v₀), C.IsCycle ∧ Odd C.length ∧
            Set.ncard (φ '' {v | v ∈ C.support}) ≤ 2 * r + 2) →
          G.chromaticNumber ≤ ((2 * r : ℕ) : ℕ∞) := Iff.rfl

private lemma top_exists_mem_not_three {V : Type*} (hV : 4 ≤ ENat.card V) (a b c : V) :
    ∃ w : V, w ≠ a ∧ w ≠ b ∧ w ≠ c := by
  classical
  obtain ⟨s, hs⟩ := Cardinal.exists_finset_eq_card <| Cardinal.ofNat_le_toENat.mp hV
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card
    ((Finset.card_le_three.trans_lt (by omega : 3 < 4)).trans_eq hs)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw; exact ⟨w, hw.1, hw.2.1, hw.2.2⟩
private lemma homotopic_top_len3 {V : Type*} {a b c d : V}
    (h₁ : (⊤ : SimpleGraph V).Adj a b) (h₂ : (⊤ : SimpleGraph V).Adj b c)
    (h₃ : (⊤ : SimpleGraph V).Adj c d) (had : a ≠ d) :
    Homotopic (Walk.cons h₁ (Walk.cons h₂ (Walk.cons h₃ .nil)))
      (Walk.cons (show (⊤ : SimpleGraph V).Adj a d from had) .nil) :=
  (HomotopicStep.sub (.nil : (⊤ : SimpleGraph V).Walk a a) (Walk.cons h₃ .nil) h₁ h₂ had
    h₃.symm).to_homotopic.trans (HomotopicStep.del
    (Walk.cons (show (⊤ : SimpleGraph V).Adj a d from had) .nil)
    (.nil : (⊤ : SimpleGraph V).Walk d d) h₃.symm).to_homotopic
private lemma homotopic_top_even_closed_nil {V : Type*} (hV : 4 ≤ ENat.card V) :
    ∀ (n : ℕ) {u : V} (P : (⊤ : SimpleGraph V).Walk u u), P.length = 2 * n → Homotopic P .nil := by
  intro n; induction n with
  | zero => intro u P hlen; cases P with | nil => exact .refl _ | cons _ _ => simp at hlen
  | succ n ih =>
    intro u P hlen; cases n with
    | zero =>
      rcases P with _ | @⟨_, w, _, h₁, _ | @⟨_, _, _, h₂, _ | _⟩⟩ <;> simp at hlen
      exact (HomotopicStep.del .nil .nil h₁).to_homotopic
    | succ n =>
      cases P with | nil => simp at hlen | @cons _ v₁ _ h₀ P₁ =>
      cases P₁ with | nil => simp at hlen; omega | @cons _ v₂ _ h₁ P₂ =>
      cases P₂ with | nil => simp at hlen | @cons _ v₃ _ h₂ P₃ =>
      cases P₃ with | nil => simp at hlen; omega | @cons _ v₄ _ h₃ R =>
      simp at hlen; by_cases h03 : u ≠ v₃
      · exact ((homotopic_top_len3 h₀ h₁ h₂ h03).append_right (Walk.cons h₃ R)).trans
          (ih (Walk.cons (show (⊤ : SimpleGraph V).Adj u v₃ from h03) (Walk.cons h₃ R))
            (by simp; omega))
      · rw [not_ne_iff] at h03; subst h03; by_cases h14 : v₁ ≠ v₄
        · exact (((homotopic_top_len3 h₁ h₂ h₃ h14).append_right R).append_left
            (Walk.cons h₀ .nil)).trans (ih (Walk.cons h₀ (Walk.cons
            (show (⊤ : SimpleGraph V).Adj v₁ v₄ from h14) R)) (by simp; omega))
        · rw [not_ne_iff] at h14; subst h14
          obtain ⟨w, hwu, hwv₁, hwv₂⟩ := top_exists_mem_not_three hV u v₁ v₂
          exact ((HomotopicStep.sub (Walk.cons h₀ (Walk.cons h₁ .nil)) R h₂ h₃
            (show (⊤ : SimpleGraph V).Adj v₂ w from hwv₂.symm)
            (show (⊤ : SimpleGraph V).Adj w v₁ from hwv₁)).to_homotopic.trans
            ((homotopic_top_len3 h₀ h₁ (show (⊤ : SimpleGraph V).Adj v₂ w from hwv₂.symm)
              hwu.symm).append_right (Walk.cons (show (⊤ : SimpleGraph V).Adj w v₁ from hwv₁)
              R))).trans (ih (Walk.cons (show (⊤ : SimpleGraph V).Adj u w from hwu.symm)
            (Walk.cons (show (⊤ : SimpleGraph V).Adj w v₁ from hwv₁) R)) (by simp; omega))

/-- Any complete graph on at least four vertices is discretely simply connected. -/
theorem isSimplyConnected_top_of_four_le {V : Type*} (hV : 4 ≤ ENat.card V) :
    IsSimplyConnected (⊤ : SimpleGraph V) := by
  obtain ⟨v₀⟩ : Nonempty V := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    let _ := hemp; let : Fintype V := Fintype.ofIsEmpty; simp [ENat.card_eq_coe_fintype_card] at hV
  have hconn : (⊤ : SimpleGraph V).Connected := @SimpleGraph.Connected.mk V ⊤
    (fun u v ↦ by by_cases huv : u = v <;> simp [huv, Adj.reachable]) ⟨v₀⟩
  rw [isSimplyConnected_iff_subsingleton_evenDiscreteFundamentalGroup_at hconn v₀]
  refine ⟨fun x y ↦ ?_⟩
  suffices hnil : ∀ z : evenDiscreteFundamentalGroup (⊤ : SimpleGraph V) v₀, z = 1 from
    (hnil x).trans (hnil y).symm
  rintro ⟨x, hx⟩; induction x using DiscreteFundamentalGroup.ind with | _ P =>
  obtain ⟨k, hk⟩ := (mem_evenDiscreteFundamentalGroup_mk P).mp hx
  apply Subtype.ext; change DiscreteFundamentalGroup.mk P = DiscreteFundamentalGroup.mk .nil
  rw [DiscreteFundamentalGroup.mk_eq_mk_iff]; exact homotopic_top_even_closed_nil hV k P (by omega)

/-- For `2 ≤ r`, the complete graph `K_{2r}` is simply connected. -/
theorem isSimplyConnected_top_fin_two_mul {r : ℕ} (hr : 2 ≤ r) :
    IsSimplyConnected (⊤ : SimpleGraph (Fin (2 * r))) :=
  isSimplyConnected_top_of_four_le <| by
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact (Nat.cast_le (α := ℕ∞)).mpr (show 4 ≤ 2 * r by omega)

/-- Sharpness witness for `StrongMainConjecture`: for every `r ≥ 2`, `G = K_{2r}` (with `H = G`
and `φ = Hom.id`) is simply connected, `C_{2r+1}`-free, contains a triangle `C` with
`|φ(V(C))| = 3 ≤ 2r + 2`, and has chromatic number `2r`. -/
theorem exists_simplyConnected_chromaticNumber_eq_two_mul_witness {r : ℕ} (hr : 2 ≤ r) :
    IsSimplyConnected (⊤ : SimpleGraph (Fin (2 * r))) ∧
      (cycleGraph (2 * r + 1)).Free (⊤ : SimpleGraph (Fin (2 * r))) ∧
      (∃ (v₀ : Fin (2 * r)) (C : (⊤ : SimpleGraph (Fin (2 * r))).Walk v₀ v₀),
        C.IsCycle ∧ Odd C.length ∧
        Set.ncard ((Hom.id (G := (⊤ : SimpleGraph (Fin (2 * r))))) '' {v | v ∈ C.support}) ≤
          2 * r + 2) ∧
      (⊤ : SimpleGraph (Fin (2 * r))).chromaticNumber = ((2 * r : ℕ) : ℕ∞) := by
  let v₀ : Fin (2 * r) := ⟨0, by omega⟩; let v₁ : Fin (2 * r) := ⟨1, by omega⟩
  let v₂ : Fin (2 * r) := ⟨2, by omega⟩
  have h01 : v₀ ≠ v₁ := by simp [v₀, v₁, Fin.ext_iff]
  have h12 : v₁ ≠ v₂ := by simp [v₁, v₂, Fin.ext_iff]
  have h20 : v₂ ≠ v₀ := by simp [v₂, v₀, Fin.ext_iff]
  let C : (⊤ : SimpleGraph (Fin (2 * r))).Walk v₀ v₀ :=
    Walk.cons h01 (Walk.cons h12 (Walk.cons h20 .nil))
  have hC : C.IsCycle := (Walk.cons_isCycle_iff _ h01).mpr
    ⟨by rw [Walk.isPath_def]; simp [h12, h20, h01.symm], by simp [h01, h12, h20.symm]⟩
  refine ⟨isSimplyConnected_top_fin_two_mul hr, fun ⟨e⟩ ↦ ?_, ⟨v₀, C, hC, ⟨1, rfl⟩, ?_⟩, by simp⟩
  · have hle := Fintype.card_le_of_injective e e.injective; simp only [Fintype.card_fin] at hle
    omega
  · change Set.ncard (id '' {v | v ∈ C.support}) ≤ 2 * r + 2
    rw [Set.image_id, ncard_support_of_isCycle hC]; simp [C]; omega

/-- For `ε ≤ 1 / (2 * √(m + 1))`, the Borsuk graph `borsukGraph m ε` is `(m + 2)`-colorable. -/
theorem borsukGraph_colorable_succ_succ (m : ℕ) {ε : ℝ}
    (hε : ε ≤ 1 / (2 * Real.sqrt ((m : ℝ) + 1))) : (borsukGraph m ε).Colorable (m + 2) := by
  classical
  let vec : Sphere m → EuclideanSpace ℝ (Fin (m + 1)) := Subtype.val
  let c : ℝ := 1 / (2 * Real.sqrt ((m : ℝ) + 1))
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hc_pos : 0 < c := by positivity
  have hsq_eq : (2 * c) ^ 2 = 1 / ((m : ℝ) + 1) := by
    simp only [c, div_pow, mul_pow, Real.sq_sqrt hm1_pos.le]; field_simp
  let colorFn : Sphere m → Fin (m + 2) := fun x ↦
    if h : ∃ j : ℕ, ∃ hj : j < m + 1, c ≤ vec x ⟨j, hj⟩ then
      ⟨Nat.find h, Nat.lt_succ_of_lt (Nat.find_spec h).1⟩
    else Fin.last (m + 1)
  refine ⟨SimpleGraph.Coloring.mk colorFn fun {x y} hxy hcol ↦ ?_⟩
  have hnorm_lt : ‖vec x + vec y‖ < c := by
    have h1 := norm_sub_le_sphereAngle x (-y); rw [coe_neg_sphere, sub_neg_eq_add] at h1
    exact h1.trans_lt ((borsukGraph_adj m ε x y).mp hxy).2 |>.trans_le hε
  dsimp only [colorFn] at hcol; split_ifs at hcol with hx hy hy'
  · obtain ⟨hjx, hcx⟩ := Nat.find_spec hx; obtain ⟨_, hcy⟩ := Nat.find_spec hy
    have hcy' : c ≤ vec y ⟨Nat.find hx, hjx⟩ := by
      convert hcy using 2; exact Fin.ext (Fin.mk.inj hcol)
    have hle := (PiLp.norm_apply_le (vec x + vec y) ⟨Nat.find hx, hjx⟩).trans_lt hnorm_lt
    simp only [PiLp.add_apply, Real.norm_eq_abs] at hle; linarith [(abs_le.mp hle.le).2]
  · have h1 := congrArg Fin.val hcol; simp only [Fin.val_last] at h1
    have h2 := (Nat.find_spec hx).1; omega
  · have h1 := congrArg Fin.val hcol; simp only [Fin.val_last] at h1
    have h2 := (Nat.find_spec hy').1; omega
  · push Not at hx hy'
    have hsum : ∑ j : Fin (m + 1), (vec x j) ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, norm_eq_of_mem_sphere x, one_pow]
    obtain ⟨k, hk⟩ : ∃ k : Fin (m + 1), (2 * c) ^ 2 ≤ (vec x k) ^ 2 := by
      by_contra hlt; push Not at hlt
      have hsum_lt := Finset.sum_lt_sum_of_nonempty
        (Finset.univ_nonempty (α := Fin (m + 1))) (fun k _ ↦ hlt k)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsq_eq, hsum,
        Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ hm1_pos.ne'] at hsum_lt
      exact lt_irrefl 1 hsum_lt
    have hneg : vec x k ≤ -(2 * c) := by
      rcases le_total 0 (vec x k) with h0 | h0
      · exfalso; have := hx k.1 k.2; nlinarith
      · nlinarith
    have hle := (PiLp.norm_apply_le (vec x + vec y) k).trans_lt hnorm_lt
    simp only [PiLp.add_apply, Real.norm_eq_abs] at hle
    linarith [(abs_le.mp hle.le).1, hy' k.1 k.2]

/-- Existence of finite `δ`-approximations `V ⊆ Sⁿ` to `borsukGraph n ε` for all `n ≥ 1` and
`0 < δ < ε`. -/
theorem exists_isBorsukApproxSet {n : ℕ} (hn : 1 ≤ n) {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε) :
    ∃ V : Set (Sphere n), IsBorsukApproxSet n δ ε V := by
  obtain ⟨C, _, hcov, _⟩ := Metric.exists_finset_closedBall_sphere_cover
    (Set.univ : Set (Sphere n)) (div_pos hδ Real.pi_pos)
  refine ⟨(C : Set (Sphere n)) ∪ Neg.neg '' (C : Set (Sphere n)), ?_⟩
  rw [isBorsukApproxSet_def]
  refine ⟨hn, hδ, hδε, C.finite_toSet.union (C.finite_toSet.image Neg.neg), ?_, ?_⟩
  · rintro v (hv | ⟨w, hw, rfl⟩)
    · exact Or.inr ⟨v, hv, rfl⟩
    · exact Or.inl (by simpa using hw)
  · intro x; obtain ⟨ω, hωC, hxω⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ x))
    rw [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm, norm_sub_rev] at hxω
    have hang : sphereAngle ω x ≤ δ / 2 := (sphereAngle_le_pi_div_two_mul_norm_sub ω x).trans
      ((mul_le_mul_of_nonneg_left hxω (by positivity)).trans_eq (by field_simp))
    exact ⟨ω, Or.inl hωC, hang.trans_lt (by linarith)⟩
end StrongConjecture

/-! ### 2. Cyclic Discrete Fundamental Group and `mainthm-gen` -/

section CyclicFundamentalGroup

variable {V W : Type*}

/-- A graph `G` has cyclic discrete fundamental group if `G` is connected and
`DiscreteFundamentalGroup G v₀` is cyclic at every basepoint `v₀`. -/
@[expose] def HasCyclicFundamentalGroup (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ v₀ : V, IsCyclic (DiscreteFundamentalGroup G v₀)

lemma hasCyclicFundamentalGroup_def (G : SimpleGraph V) :
    HasCyclicFundamentalGroup G ↔
      G.Connected ∧ ∀ v₀ : V, IsCyclic (DiscreteFundamentalGroup G v₀) := Iff.rfl

lemma HasCyclicFundamentalGroup.connected {G : SimpleGraph V}
    (hG : HasCyclicFundamentalGroup G) : G.Connected := hG.1

lemma HasCyclicFundamentalGroup.isCyclic {G : SimpleGraph V}
    (hG : HasCyclicFundamentalGroup G) (v₀ : V) : IsCyclic (DiscreteFundamentalGroup G v₀) :=
  hG.2 v₀

/-- Basepoint-independent characterization: a connected graph has cyclic discrete fundamental
group iff `DiscreteFundamentalGroup G v₀` is cyclic at some basepoint `v₀`. -/
theorem hasCyclicFundamentalGroup_iff_exists {G : SimpleGraph V} :
    HasCyclicFundamentalGroup G ↔
      G.Connected ∧ ∃ v₀ : V, IsCyclic (DiscreteFundamentalGroup G v₀) := by
  refine ⟨fun h ↦ ⟨h.connected, h.connected.nonempty.elim fun v₀ ↦ ⟨v₀, h.isCyclic v₀⟩⟩,
    fun ⟨hconn, v₀, hv₀⟩ ↦ ⟨hconn, fun v ↦ ?_⟩⟩
  obtain ⟨e, _⟩ := discreteFundamentalGroup_equiv_of_connected hconn v₀ v; exact e.isCyclic.mp hv₀

/-- Every simply connected graph has cyclic discrete fundamental group. -/
theorem IsSimplyConnected.hasCyclicFundamentalGroup {G : SimpleGraph V}
    (hG : IsSimplyConnected G) : HasCyclicFundamentalGroup G := by
  obtain ⟨v₀⟩ := hG.connected.nonempty
  refine hasCyclicFundamentalGroup_iff_exists.mpr ⟨hG.connected, v₀, ?_⟩
  by_cases hex : ∃ P : G.Walk v₀ v₀, Odd P.length
  · obtain ⟨P, hPodd⟩ := hex; refine ⟨DiscreteFundamentalGroup.mk P, fun x ↦ ?_⟩
    induction x using DiscreteFundamentalGroup.ind with | _ Q =>
    by_cases hQ : Even Q.length
    · refine ⟨0, ?_⟩; dsimp only
      rw [zpow_zero, DiscreteFundamentalGroup.one_def, DiscreteFundamentalGroup.mk_eq_mk_iff]
      exact (hG.homotopic_of_length_mod_two_eq (by simp [Nat.even_iff.mp hQ])).symm
    · refine ⟨1, ?_⟩; dsimp only; rw [zpow_one, DiscreteFundamentalGroup.mk_eq_mk_iff]
      exact (hG.homotopic_of_length_mod_two_eq
        (by rw [Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hQ), Nat.odd_iff.mp hPodd])).symm
  · have : Subsingleton (DiscreteFundamentalGroup G v₀) := ⟨fun x y ↦ by
      induction x using DiscreteFundamentalGroup.ind with | _ P =>
      induction y using DiscreteFundamentalGroup.ind with | _ Q =>
      exact DiscreteFundamentalGroup.mk_eq_mk_iff.mpr <| hG.homotopic_of_length_mod_two_eq
        (by rw [Nat.even_iff.mp (Nat.not_odd_iff_even.mp fun h ↦ hex ⟨P, h⟩),
          Nat.even_iff.mp (Nat.not_odd_iff_even.mp fun h ↦ hex ⟨Q, h⟩)])⟩
    exact isCyclic_of_subsingleton

private def lengthMod2Hom (G : SimpleGraph V) (v₀ : V) :
    DiscreteFundamentalGroup G v₀ →* Multiplicative (ZMod 2) where
  toFun := Quotient.lift (fun P : G.Walk v₀ v₀ ↦ Multiplicative.ofAdd (P.length : ZMod 2))
    fun _ _ (h : Homotopic _ _) ↦ congrArg Multiplicative.ofAdd <| by
      simpa only [ZMod.natCast_eq_natCast_iff'] using h.length_mod_two_eq
  map_one' := rfl
  map_mul' x y := by
    induction x using DiscreteFundamentalGroup.ind with | _ P =>
    induction y using DiscreteFundamentalGroup.ind with | _ Q =>
    change Multiplicative.ofAdd ((P.append Q).length : ZMod 2) =
      Multiplicative.ofAdd (P.length : ZMod 2) * Multiplicative.ofAdd (Q.length : ZMod 2)
    rw [Walk.length_append, Nat.cast_add, ofAdd_add]
private def walkInvHom {G : SimpleGraph V} {H : SimpleGraph W} {φ : G →g H}
    {A : Set (Sym2 V)} {I : Multiset (Sym2 V) → ZMod 2}
    (hI : IsIntersectionInvariant φ A I) (v₀ : V) :
    DiscreteFundamentalGroup G v₀ →* Multiplicative (ZMod 2) where
  toFun := Quotient.lift (fun P : G.Walk v₀ v₀ ↦ Multiplicative.ofAdd (walkInv I P))
    fun _ _ (h : Homotopic _ _) ↦ congrArg Multiplicative.ofAdd (hI.walkInv_eq_of_homotopic h)
  map_one' := congrArg Multiplicative.ofAdd (hI.walkInv_nil v₀)
  map_mul' x y := by
    induction x using DiscreteFundamentalGroup.ind with | _ P =>
    induction y using DiscreteFundamentalGroup.ind with | _ Q =>
    change Multiplicative.ofAdd (walkInv I (P.append Q)) =
      Multiplicative.ofAdd (walkInv I P) * Multiplicative.ofAdd (walkInv I Q)
    rw [hI.walkInv_append, ofAdd_add]

/-- If `G` has cyclic discrete fundamental group, every intersection invariant `I` takes the same
value on all odd closed walks in `G`, regardless of basepoint. -/
theorem HasCyclicFundamentalGroup.walkInv_eq_of_odd {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : HasCyclicFundamentalGroup G) {φ : G →g H} {A : Set (Sym2 V)}
    {I : Multiset (Sym2 V) → ZMod 2} (hI : IsIntersectionInvariant φ A I)
    {v₀ w₀ : V} {C : G.Walk v₀ v₀} {C' : G.Walk w₀ w₀}
    (hC : Odd C.length) (hC' : Odd C'.length) : walkInv I C = walkInv I C' := by
  obtain ⟨Q⟩ := hG.connected.preconnected v₀ w₀
  let C'' : G.Walk v₀ v₀ := Q.append (C'.append Q.reverse)
  have hC''odd : Odd C''.length := by
    obtain ⟨k, hk⟩ := hC'
    exact ⟨Q.length + k, by simp only [C'', Walk.length_append, Walk.length_reverse, hk]; omega⟩
  have hC''eq : walkInv I C'' = walkInv I C' := by
    calc walkInv I C'' = walkInv I Q + (walkInv I C' + walkInv I Q.reverse) := by
          simp [C'', hI.walkInv_append]
      _ = (walkInv I Q + walkInv I Q) + walkInv I C' := by rw [walkInv_reverse]; abel
      _ = walkInv I C' := by rw [CharTwo.add_self_eq_zero, zero_add]
  have := hG.isCyclic v₀
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := DiscreteFundamentalGroup G v₀)
  obtain ⟨P, rfl⟩ := Quotient.exists_rep g
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp (hg (DiscreteFundamentalGroup.mk C))
  obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.mp (hg (DiscreteFundamentalGroup.mk C''))
  have odd_exp : ∀ {X : G.Walk v₀ v₀} {k : ℤ}, Odd X.length →
      (DiscreteFundamentalGroup.mk P) ^ k = DiscreteFundamentalGroup.mk X → (k : ZMod 2) = 1 := by
    intro X k hXodd hk; have hm := congrArg (lengthMod2Hom G v₀) hk; rw [map_zpow] at hm
    have hX1 : lengthMod2Hom G v₀ (DiscreteFundamentalGroup.mk X) =
        Multiplicative.ofAdd (1 : ZMod 2) := congrArg Multiplicative.ofAdd <| by
      obtain ⟨m, hlen⟩ := hXodd; simp [hlen, CharTwo.two_eq_zero]
    rw [hX1] at hm; have hto : k • (P.length : ZMod 2) = 1 := congrArg Multiplicative.toAdd hm
    rw [zsmul_eq_mul] at hto; match hk2 : (k : ZMod 2) with
    | 0 =>
      rw [hk2] at hto
      exact False.elim (zero_ne_one ((zero_mul (P.length : ZMod 2)).symm.trans hto))
    | 1 => rfl
  have eval_eq : ∀ {X : G.Walk v₀ v₀} {k : ℤ}, (k : ZMod 2) = 1 →
      (DiscreteFundamentalGroup.mk P) ^ k = DiscreteFundamentalGroup.mk X →
      walkInv I X = walkInv I P := by
    intro X k hk1 hk; have hm := congrArg (walkInvHom hI v₀) hk; rw [map_zpow] at hm
    have hto : k • walkInv I P = walkInv I X := congrArg Multiplicative.toAdd hm
    rw [zsmul_eq_mul, hk1, one_mul] at hto; exact hto.symm
  exact (eval_eq (odd_exp hC ha) ha).trans ((eval_eq (odd_exp hC''odd hb) hb).symm.trans hC''eq)

/-- If `G` has cyclic discrete fundamental group and `walkInv I C = 1` on some odd closed walk `C`
for an `A`-intersection invariant `I`, then `G.deleteEdges A` is bipartite. -/
theorem HasCyclicFundamentalGroup.isBipartite_deleteEdges_of_odd {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : HasCyclicFundamentalGroup G) {φ : G →g H} {A : Set (Sym2 V)}
    {I : Multiset (Sym2 V) → ZMod 2} (hI : IsIntersectionInvariant φ A I)
    {v₀ : V} {C : G.Walk v₀ v₀} (hCodd : Odd C.length) (hIC : walkInv I C = 1) :
    (G.deleteEdges A).IsBipartite := by
  rw [SimpleGraph.isBipartite_iff_not_exists_odd_isCycle]; rintro ⟨w₀, C₀, _, hC₀odd⟩
  let C' : G.Walk w₀ w₀ := C₀.map (Hom.ofLE (G.deleteEdges_le A))
  have hval : walkInv I C' = 1 :=
    (hG.walkInv_eq_of_odd hI hCodd (by simpa [C'] using hC₀odd)).symm.trans hIC
  obtain ⟨A', hA'sub, rfl⟩ := hI.exists_set
  have hdisj : ∀ e ∈ edgeMultiset C', e ∉ A' := by
    intro e he heA'
    obtain ⟨e₀, he₀, heq⟩ := List.mem_map.mp (Walk.edges_map _ _ ▸ mem_edgeMultiset.mp he)
    exact (G.edgeSet_deleteEdges A ▸ Walk.edges_subset_edgeSet C₀ he₀).2
      (hA'sub ((by simpa using heq : e₀ = e) ▸ heA'))
  have hzero : walkInv (intersectionInv A') C' = 0 := by
    rw [walkInv_def, intersectionInv_def, multisetInter_eq_zero hdisj]; simp
  exact zero_ne_one (hzero.symm.trans hval)

private lemma walkInv_edgeInduced_eq_zero {G : SimpleGraph V} {H : SimpleGraph W} {φ : G →g H}
    {A B : Set (Sym2 V)} {I : Multiset (Sym2 V) → ZMod 2} (hI : IsIntersectionInvariant φ B I)
    (hdisj : Disjoint A B) {x y : EdgeVertices G A} (Q : (edgeInducedSubgraph G A).Walk x y) :
    walkInv I (Q.map (edgeInducedSubgraphHom G A)) = 0 := by
  obtain ⟨B', hB'sub, rfl⟩ := hI.exists_set
  have hnot : ∀ e ∈ edgeMultiset (Q.map (edgeInducedSubgraphHom G A)), e ∉ B' := by
    intro e he heB'
    obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp (edgeMultiset_map _ _ ▸ he)
    have hadj := Walk.edges_subset_edgeSet Q (mem_edgeMultiset.mp he₀)
    induction e₀ using Sym2.ind with | _ a b =>
    exact Set.disjoint_left.mp hdisj (edgeInducedSubgraph_adj.mp hadj).2 (hB'sub heB')
  rw [walkInv_def, intersectionInv_def, multisetInter_eq_zero hnot]; simp
private lemma walkInv_intersectionInvAt_of_edges_subset {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G →g H) {B : Set (Sym2 V)} (u : W) {v v' : V} (P : G.Walk v v')
    (hPB : ∀ e ∈ P.edges, e ∈ B) :
    walkInv (intersectionInvAt φ B u) P =
      by classical exact (if φ v = u then (1 : ZMod 2) else 0) + (if φ v' = u then 1 else 0) := by
  classical
  induction P with
  | nil => rw [walkInv_def, intersectionInvAt_def]; simp [CharTwo.add_self_eq_zero]
  | @cons a b c hadj Q ih =>
    have habB : s(a, b) ∈ B := hPB s(a, b) (by simp)
    have hstep : walkInv (intersectionInvAt φ B u) (Walk.cons hadj Q) =
        intersectionInvAt φ B u {s(a, b)} + walkInv (intersectionInvAt φ B u) Q := by
      rw [walkInv_def, walkInv_def, edgeMultiset_cons]
      change intersectionInvAt φ B u ({s(a, b)} + edgeMultiset Q) = _; rw [intersectionInvAt_add]
    rw [hstep, ih (fun e he ↦ hPB e (by simp [he])), intersectionInvAt_singleton,
      mem_phiIncidentSet_mk]
    by_cases ha : φ a = u <;> by_cases hb : φ b = u
    · exact False.elim ((φ.map_adj hadj).ne (ha.trans hb.symm))
    · simp [habB, ha, hb]
    · simp [habB, ha, hb, ← add_assoc, CharTwo.add_self_eq_zero]
    · simp [habB, ha, hb]
private lemma even_length_and_map_eq_of_cyclic {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G →g H) (hG : HasCyclicFundamentalGroup G) {A B : Set (Sym2 V)}
    (hdisj : Disjoint A B) (hB : IsPhiStable φ B)
    (hAconn : (edgeInducedSubgraph G A).Connected)
    (hAnbip : ¬ (edgeInducedSubgraph G A).IsBipartite)
    {v v' : V} (hv : v ∈ EdgeVertices G A) (hv' : v' ∈ EdgeVertices G A)
    (P : G.Walk v v') (hPB : ∀ e ∈ P.edges, e ∈ B) : Even P.length ∧ φ v = φ v' := by
  obtain ⟨x₀, C₀, _, hC₀odd⟩ : ∃ (x₀ : EdgeVertices G A)
      (C₀ : (edgeInducedSubgraph G A).Walk x₀ x₀), C₀.IsCycle ∧ Odd C₀.length := by
    by_contra hno; exact hAnbip (SimpleGraph.isBipartite_iff_not_exists_odd_isCycle.mpr hno)
  have hCG_odd : Odd (C₀.map (edgeInducedSubgraphHom G A)).length := by
    rw [Walk.length_map]; exact hC₀odd
  obtain ⟨Q₁⟩ := hAconn.preconnected ⟨v', hv'⟩ x₀; obtain ⟨Q₂⟩ := hAconn.preconnected x₀ ⟨v, hv⟩
  obtain ⟨R, hPR_odd⟩ : ∃ R : (edgeInducedSubgraph G A).Walk ⟨v', hv'⟩ ⟨v, hv⟩,
      Odd (P.length + R.length) := by
    by_cases hpar : Odd (P.length + (Q₁.append Q₂).length)
    · exact ⟨Q₁.append Q₂, hpar⟩
    · refine ⟨Q₁.append (C₀.append Q₂), ?_⟩
      obtain ⟨k₁, hk₁⟩ := Nat.not_odd_iff_even.mp hpar; obtain ⟨k₂, hk₂⟩ := hC₀odd
      exact ⟨k₁ + k₂, by simp only [Walk.length_append] at hk₁ ⊢; omega⟩
  have hC'_odd : Odd (P.append (R.map (edgeInducedSubgraphHom G A))).length := by
    erw [Walk.length_append, Walk.length_map]; exact hPR_odd
  have hI_vanish : ∀ (I : Multiset (Sym2 V) → ZMod 2),
      IsIntersectionInvariant φ B I → walkInv I P = 0 := fun I hI ↦ by
    have hIC' : walkInv I (P.append (R.map (edgeInducedSubgraphHom G A))) = 0 :=
      (hG.walkInv_eq_of_odd hI hC'_odd hCG_odd).trans (walkInv_edgeInduced_eq_zero hI hdisj C₀)
    erw [hI.walkInv_append, walkInv_edgeInduced_eq_zero hI hdisj R, add_zero] at hIC'; exact hIC'
  refine ⟨?_, ?_⟩
  · have h0 := hI_vanish _ (hB.isIntersectionInvariant φ)
    rwa [walkInv_def, intersectionInv_eq_card_of_subset
      (fun _ he ↦ hPB _ (mem_edgeMultiset.mp he)), card_edgeMultiset,
      ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd] at h0
  · classical
    have h0 := hI_vanish _ (hB.isIntersectionInvariantAt φ (φ v))
    rw [walkInv_intersectionInvAt_of_edges_subset φ (φ v) P hPB] at h0
    by_contra hne; simp [Ne.symm hne] at h0
private lemma exists_walk_edges_mem_compl_aux' {G : SimpleGraph V} {A B : Set (Sym2 V)}
    (hcov : G.edgeSet ⊆ A ∪ B) {v a₀ : V} (Q : G.Walk v a₀) (ha₀ : a₀ ∈ EdgeVertices G A) :
    ∃ (x : EdgeVertices G A) (P : G.Walk v x.1), ∀ e ∈ P.edges, e ∈ B := by
  induction Q with
  | nil => exact ⟨⟨_, ha₀⟩, .nil, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | @cons u w _ hadj R ih =>
    by_cases huA : u ∈ EdgeVertices G A
    · exact ⟨⟨u, huA⟩, .nil, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
    · have heB : s(u, w) ∈ B :=
        (@hcov s(u, w) hadj).resolve_left fun heA ↦ huA (mem_edgeVertices_left hadj heA)
      obtain ⟨x, P', hP'B⟩ := ih ha₀
      exact ⟨x, Walk.cons hadj P', fun e he ↦
        (List.mem_cons.mp (by simpa using he)).elim (fun h ↦ by rw [h]; exact heB) (hP'B e)⟩
private theorem hasCyclic_chromaticNumber_le_fromEdgeSet {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G →g H) (hG : HasCyclicFundamentalGroup G) {A B : Set (Sym2 V)}
    (hA : IsPhiStable φ A) (hB : IsPhiStable φ B) (hdisj : Disjoint A B)
    (hcov : G.edgeSet ⊆ A ∪ B) (hAconn : (edgeInducedSubgraph G A).Connected)
    (hAnbip : ¬ (edgeInducedSubgraph G A).IsBipartite) :
    G.chromaticNumber ≤ (SimpleGraph.fromEdgeSet (Sym2.map φ '' A)).chromaticNumber := by
  have hinterA : A ∩ G.edgeSet = A := Set.inter_eq_left.mpr hA.subset_edgeSet
  have hle_ind : G.chromaticNumber ≤
      (edgeInducedSubgraph H (Sym2.map φ '' A)).chromaticNumber := by
    refine chromaticNumber_le_of_forall_imp fun r ⟨cH⟩ ↦ ?_
    let fMap : edgeInducedSubgraph G A →g edgeInducedSubgraph H (Sym2.map φ '' A) :=
      { toFun := fun x ↦ ⟨φ x.1, by have hmem := map_mem_edgeVertices φ x.2; rwa [hinterA] at hmem⟩
        map_rel' := fun {x y} hadj ↦ by
          rw [edgeInducedSubgraph_adj] at hadj ⊢
          exact ⟨φ.map_adj hadj.1, ⟨s(x.1, y.1), hadj.2, rfl⟩⟩ }
    let γ₀ : (edgeInducedSubgraph G A).Coloring (Fin r) := cH.comp fMap
    have hγ₀ : ∀ x y : EdgeVertices G A, φ x.1 = φ y.1 → γ₀ x = γ₀ y :=
      fun x y hφ ↦ congrArg cH (Subtype.ext hφ)
    have hr_gt_two : 2 < r := by
      by_contra hle; push Not at hle; exact hAnbip (Colorable.mono hle ⟨γ₀⟩)
    have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr (by omega)
    let altColor : Fin r → Fin r := fun c ↦ Classical.choose (exists_ne c)
    have halt_ne : ∀ c : Fin r, altColor c ≠ c := fun c ↦ Classical.choose_spec (exists_ne c)
    obtain ⟨x₀⟩ := hAconn.nonempty
    have hex : ∀ v : V, ∃ (x : EdgeVertices G A) (P : G.Walk v x.1), ∀ e ∈ P.edges, e ∈ B :=
      fun v ↦ exists_walk_edges_mem_compl_aux' hcov (hG.connected.preconnected v x₀.1).some x₀.2
    let chosenX : V → EdgeVertices G A := fun v ↦ Classical.choose (hex v)
    let chosenP : ∀ v : V, G.Walk v (chosenX v).1 :=
      fun v ↦ Classical.choose (Classical.choose_spec (hex v))
    have hchosenP : ∀ (v : V) (e : Sym2 V), e ∈ (chosenP v).edges → e ∈ B :=
      fun v ↦ Classical.choose_spec (Classical.choose_spec (hex v))
    let colorFn : V → Fin r :=
      fun v ↦ if (chosenP v).length % 2 = 0 then γ₀ (chosenX v) else altColor (γ₀ (chosenX v))
    have hcolor_indep : ∀ (v : V) (x : EdgeVertices G A) (P : G.Walk v x.1),
        (∀ e ∈ P.edges, e ∈ B) →
        colorFn v = if P.length % 2 = 0 then γ₀ x else altColor (γ₀ x) := by
      intro v x P hPB; let W₀ : G.Walk (chosenX v).1 x.1 := (chosenP v).reverse.append P
      have hW₀B : ∀ e ∈ W₀.edges, e ∈ B := fun e he ↦ by
        simp only [W₀, Walk.edges_append, Walk.edges_reverse, List.mem_append,
          List.mem_reverse] at he; exact he.elim (hchosenP v e) (hPB e)
      obtain ⟨heven, hφ⟩ := even_length_and_map_eq_of_cyclic φ hG hdisj hB hAconn hAnbip
        (chosenX v).2 x.2 W₀ hW₀B
      have hlen_mod : (chosenP v).length % 2 = P.length % 2 := by
        simp only [W₀, Walk.length_append, Walk.length_reverse] at heven; obtain ⟨k, hk⟩ := heven
        omega
      dsimp only [colorFn]; rw [hlen_mod, hγ₀ (chosenX v) x hφ]
    have hext : ∀ x : EdgeVertices G A, colorFn x.1 = γ₀ x := fun x ↦ by
      simpa using hcolor_indep x.1 x .nil (fun _ h ↦ False.elim (List.not_mem_nil h))
    refine ⟨Coloring.mk colorFn fun {u v} hadj ↦ ?_⟩
    rcases @hcov s(u, v) hadj with heA | heB
    · rw [hext ⟨u, mem_edgeVertices_left hadj heA⟩, hext ⟨v, mem_edgeVertices_right hadj heA⟩]
      exact γ₀.valid ⟨hadj, heA⟩
    · obtain ⟨x, P, hPB⟩ := hex v
      have hP'B : ∀ e ∈ (Walk.cons hadj P).edges, e ∈ B := fun e he ↦
        (List.mem_cons.mp (by simpa using he)).elim (fun h ↦ by rw [h]; exact heB) (hPB e)
      rw [hcolor_indep u x (Walk.cons hadj P) hP'B, hcolor_indep v x P hPB, Walk.length_cons]
      by_cases hpar : P.length % 2 = 0
      · have hpar' : (P.length + 1) % 2 ≠ 0 := by omega
        simp only [hpar, hpar', ↓reduceIte]; exact halt_ne (γ₀ x)
      · have hpar' : (P.length + 1) % 2 = 0 := by omega
        simp only [hpar, hpar', ↓reduceIte]; exact (halt_ne (γ₀ x)).symm
  have hmap_inter : (Sym2.map φ '' A) ∩ H.edgeSet = Sym2.map φ '' A :=
    Set.inter_eq_left.mpr fun _ ⟨e, heA, heq⟩ ↦ heq ▸ φ.map_mem_edgeSet (hA.subset_edgeSet heA)
  exact hle_ind.trans ((chromaticNumber_edgeInducedSubgraph_le H (Sym2.map φ '' A)).trans
    (by rw [hmap_inter]))

/-- Extension of the `C_4`-closure chromatic reduction to any graph `G` with cyclic discrete
fundamental group. -/
theorem HasCyclicFundamentalGroup.chromaticNumber_le_max_c4Closure_of_odd {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : HasCyclicFundamentalGroup G) (φ : G →g H) {v₀ : V}
    {C : G.Walk v₀ v₀} (hCodd : Odd C.length) :
    ∃ (f : Sym2 W) (w₀ : W) (D : H.Walk w₀ w₀),
      f ∈ H.edgeSet ∧ D.IsCycle ∧ Odd D.length ∧ f ∈ D.edges ∧
      D.length ≤ Set.ncard (φ '' {v | v ∈ C.support}) ∧
      G.chromaticNumber ≤ max 4 (edgeInducedSubgraph H (c4Closure H f)).chromaticNumber := by
  obtain ⟨e, heC, ⟨w₀, D, hDcyc, hDodd, hfD, hDedges⟩, ⟨I, hI, hIC⟩⟩ :=
    exists_edge_odd_cycle_and_phiClosure_inv_of_odd_walk φ hCodd
  have heG : e ∈ G.edgeSet := Walk.edges_subset_edgeSet C heC
  let f : Sym2 W := Sym2.map φ e; have hfH : f ∈ H.edgeSet := φ.map_mem_edgeSet heG
  have hlen_le : D.length ≤ Set.ncard (φ '' {v | v ∈ C.support}) := by
    rw [← ncard_support_of_isCycle hDcyc]
    exact Set.ncard_le_ncard
      (support_subset_image_of_edges_subset_map φ C (Odd.pos hDodd) hDedges)
      ((List.finite_toSet C.support).image φ)
  let A : Set (Sym2 V) := phiClosure φ e
  have hB_bip : (G.deleteEdges A).IsBipartite := hG.isBipartite_deleteEdges_of_odd hI hCodd hIC
  have hchi : G.chromaticNumber ≤
      max 4 (edgeInducedSubgraph H (c4Closure H f)).chromaticNumber := by
    by_cases hA_bip : (edgeInducedSubgraph G A).IsBipartite
    · exact (colorable_four_of_isBipartite_edgeInduced_and_deleteEdges hA_bip hB_bip).2.trans
        (le_max_left _ _)
    · have hA_stab : IsPhiStable φ A := isPhiStable_phiClosure φ e
      have hle_im := hasCyclic_chromaticNumber_le_fromEdgeSet φ hG hA_stab hA_stab.sdiff_edgeSet
        disjoint_sdiff_self_right (Set.union_sdiff_cancel hA_stab.subset_edgeSet).ge
        (connected_edgeInducedSubgraph_phiClosure φ heG) hA_bip
      have hle_cl : G.chromaticNumber ≤
          (edgeInducedSubgraph H (c4Closure H f)).chromaticNumber := by
        rw [chromaticNumber_edgeInducedSubgraph_c4Closure_eq hfH]
        exact hle_im.trans (chromaticNumber_mono _ (fromEdgeSet_mono
          (image_phiClosure_subset_c4Closure φ e)))
      exact hle_cl.trans (le_max_right _ _)
  exact ⟨f, w₀, D, hfH, hDcyc, hDodd, hfD, hlen_le, hchi⟩

private lemma cycle_edges_at_vertex {H : SimpleGraph W} {w₀ w : W} {C : H.Walk w₀ w₀}
    (hC : C.IsCycle) (hw : w ∈ C.support) :
    ∃ e₁ e₂ : Sym2 W, e₁ ≠ e₂ ∧ e₁ ∈ C.edges ∧ e₂ ∈ C.edges ∧ w ∈ e₁ ∧ w ∈ e₂ ∧
      ∀ e ∈ C.edges, w ∈ e → e = e₁ ∨ e = e₂ := by
  classical
  let C' : H.Walk w w := C.rotate w hw; have hC' : C'.IsCycle := hC.rotate hw
  have hperm : ∀ e, e ∈ C.edges ↔ e ∈ C'.edges := fun e ↦ (C.rotate_edges w hw).perm.mem_iff.symm
  cases hC'_eq : C' with
  | nil => exact False.elim (hC'.ne_nil hC'_eq)
  | @cons _ x₁ _ h₁ q =>
    rw [hC'_eq] at hC'; obtain ⟨hq_path, hnot_q⟩ := (Walk.cons_isCycle_iff q h₁).mp hC'
    have hpen_mem : s(w, q.penultimate) ∈ q.edges :=
      hq_path.mk_end_mem_edges_iff.mpr ⟨rfl, Walk.not_nil_of_isCycle_cons hC'⟩
    refine ⟨s(w, x₁), s(w, q.penultimate), fun heq ↦ hnot_q (heq ▸ hpen_mem),
      (hperm _).mpr (by simp [hC'_eq]), (hperm _).mpr (by simp [hC'_eq, hpen_mem]),
      Sym2.mem_mk_left w x₁, Sym2.mem_mk_left w q.penultimate, fun e he hwe ↦ ?_⟩
    rw [hperm, hC'_eq, Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hmem
    · exact Or.inl rfl
    · induction e using Sym2.ind with | _ a b =>
      rcases Sym2.mem_iff.mp hwe with rfl | rfl
      · exact Or.inr (congrArg (fun z ↦ s(w, z)) (hq_path.mk_end_mem_edges_iff.mp hmem).1)
      · rw [Sym2.eq_swap] at hmem ⊢
        exact Or.inr (congrArg (fun z ↦ s(w, z)) (hq_path.mk_end_mem_edges_iff.mp hmem).1)
private lemma walk_edges_subset_of_step {H : SimpleGraph W} {u : W} {E₁ E₂ : Set (Sym2 W)}
    (hstep : ∀ {w : W}, (∃ e ∈ E₁, w ∈ e) → ∀ e ∈ E₂, w ∈ e → e ∈ E₁) :
    ∀ {w : W} (R : H.Walk w u), (∀ e ∈ R.edges, e ∈ E₂) →
      (∃ e ∈ E₁, w ∈ e) → ∀ e ∈ R.edges, e ∈ E₁ := by
  intro w R; induction R with
  | nil => intro _ _ _ he; exact False.elim (List.not_mem_nil he)
  | @cons a b _ _ Q ih =>
    intro hRE₂ ha e he
    have hab : s(a, b) ∈ E₁ := hstep ha _ (hRE₂ _ (by simp)) (Sym2.mem_mk_left a b)
    rcases List.mem_cons.mp (Walk.edges_cons .. ▸ he) with rfl | heQ
    · exact hab
    · exact ih (fun f hf ↦ hRE₂ f (by simp [hf])) ⟨s(a, b), hab, Sym2.mem_mk_right a b⟩ e heQ
private lemma cycle_edges_eq_of_subset {H : SimpleGraph W} {u v : W} {Z : H.Walk u u}
    {C : H.Walk v v} (hZ : Z.IsCycle) (hC : C.IsCycle)
    (hsub : ∀ e ∈ Z.edges, e ∈ C.edges) : ∀ e ∈ C.edges, e ∈ Z.edges := by
  classical
  obtain ⟨eᵤ, heᵤZ, hueᵤ⟩ : ∃ e ∈ Z.edges, u ∈ e := by
    rcases Z with _ | @⟨_, w₁, _, _, _⟩
    · exact False.elim (hZ.ne_nil rfl)
    · exact ⟨s(u, w₁), List.mem_cons_self .., Sym2.mem_mk_left u w₁⟩
  have mem_supp : ∀ {x : W} {e : Sym2 W} {Q : H.Walk x x},
      e ∈ Q.edges → ∀ w ∈ e, w ∈ Q.support := by
    intro x e Q heQ w hwe; induction e using Sym2.ind with | _ a b =>
    rcases Sym2.mem_iff.mp hwe with rfl | rfl
    · exact Q.fst_mem_support_of_mem_edges heQ
    · exact Q.snd_mem_support_of_mem_edges heQ
  have hstep : ∀ {w : W}, (∃ e ∈ ({e | e ∈ Z.edges} : Set (Sym2 W)), w ∈ e) →
      ∀ e ∈ ({e | e ∈ C.edges} : Set (Sym2 W)), w ∈ e →
      e ∈ ({e | e ∈ Z.edges} : Set (Sym2 W)) := by
    rintro w ⟨ez, hezZ, hwez⟩ e heC hwe
    obtain ⟨z₁, z₂, hzne, hz₁Z, hz₂Z, hwz₁, hwz₂, _⟩ :=
      cycle_edges_at_vertex hZ (mem_supp hezZ w hwez)
    obtain ⟨c₁, c₂, _, _, _, _, _, hConly⟩ :=
      cycle_edges_at_vertex hC (mem_supp (hsub _ hz₁Z) w hwz₁)
    rcases hConly z₁ (hsub z₁ hz₁Z) hwz₁ with h₁ | h₁ <;>
      rcases hConly z₂ (hsub z₂ hz₂Z) hwz₂ with h₂ | h₂
    · exact False.elim (hzne (h₁.trans h₂.symm))
    · rcases hConly e heC hwe with rfl | rfl <;> [exact h₁ ▸ hz₁Z; exact h₂ ▸ hz₂Z]
    · rcases hConly e heC hwe with rfl | rfl <;> [exact h₂ ▸ hz₂Z; exact h₁ ▸ hz₁Z]
    · exact False.elim (hzne (h₁.trans h₂.symm))
  let C' : H.Walk u u := C.rotate u (mem_supp (hsub _ heᵤZ) u hueᵤ)
  have hperm : ∀ e, e ∈ C.edges ↔ e ∈ C'.edges :=
    fun e ↦ (C.rotate_edges u _).perm.mem_iff.symm
  intro e heC; exact walk_edges_subset_of_step hstep C'
    (fun f hf ↦ (hperm f).mpr hf) ⟨eᵤ, heᵤZ, hueᵤ⟩ e ((hperm e).mp heC)

/-- Colorability form of the cyclic-fundamental-group chromatic bound: if `G` has cyclic discrete
fundamental group, `2 ≤ r`, `φ : G →g H` maps into a `C_{2r+1}`-free graph `H`, and some odd
cycle `C` of `G` satisfies `|φ(V(C))| ≤ 2r + 2`, then `G` is `(8r² - 1)`-colorable. -/
theorem mainthm_gen_colorable {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : HasCyclicFundamentalGroup G) {r : ℕ} (hr : 2 ≤ r) (φ : G →g H)
    (hfree : (cycleGraph (2 * r + 1)).Free H)
    (hcyc : ∃ (v₀ : V) (C : G.Walk v₀ v₀), C.IsCycle ∧ Odd C.length ∧
      Set.ncard (φ '' {v | v ∈ C.support}) ≤ 2 * r + 2) :
    G.Colorable (8 * r ^ 2 - 1) := by
  classical
  obtain ⟨v₀, C₀, hC₀cyc, hC₀odd, hC₀card⟩ := hcyc
  obtain ⟨f, w₀, D₀, hfH, hD₀cyc, hD₀odd, hfD₀, hD₀len, hchi⟩ :=
    hG.chromaticNumber_le_max_c4Closure_of_odd φ hC₀odd
  have hD₀_lt : D₀.length < 2 * r + 1 := by
    have hle := hD₀len.trans hC₀card
    have hne1 : D₀.length ≠ 2 * r + 1 := fun heq ↦
      hfree ((cycleGraph_isContained_iff (by omega)).mpr ⟨w₀, D₀, hD₀cyc, heq⟩)
    obtain ⟨k, hk⟩ := hD₀odd; omega
  let S : Set ℕ := {n : ℕ | ∃ (w : W) (D : H.Walk w w), D.IsCycle ∧ Odd D.length ∧
    D.length = n ∧ ∃ e ∈ D.edges, e ∈ c4Closure H f}
  have hSne : S.Nonempty :=
    ⟨D₀.length, w₀, D₀, hD₀cyc, hD₀odd, rfl, f, hfD₀, self_mem_c4Closure hfH⟩
  obtain ⟨w_m, C_min, hCm_cyc, hCm_odd, hCm_len, f', hf'C, hf'cl⟩ := Nat.sInf_mem hSne
  have hCm_lt : C_min.length < 2 * r + 1 :=
    hCm_len.symm ▸ (Nat.sInf_le (⟨w₀, D₀, hD₀cyc, hD₀odd, rfl, f, hfD₀,
      self_mem_c4Closure hfH⟩ : D₀.length ∈ S)).trans_lt hD₀_lt
  let H₁ : SimpleGraph W := SimpleGraph.fromEdgeSet ({e : Sym2 W | e ∈ C_min.edges} ∪ c4Closure H f)
  have hH₁_le : H₁ ≤ H := fun u v hadj ↦ by
    rw [fromEdgeSet_adj] at hadj
    exact hadj.1.elim (C_min.edges_subset_edgeSet ·) (c4Closure_subset_edgeSet H f ·)
  have hfree₁ : (cycleGraph (2 * r + 1)).Free H₁ :=
    fun hcont ↦ hfree (hcont.trans ⟨⟨Hom.ofLE hH₁_le, Function.injective_id⟩⟩)
  have hC_sub₁ : ∀ e ∈ C_min.edges, e ∈ H₁.edgeSet := fun e he ↦ by
    rw [edgeSet_fromEdgeSet]
    induction e using Sym2.ind with | _ a b => exact ⟨Or.inl he, (C_min.adj_of_mem_edges he).ne⟩
  have hne₁ : C_min.transfer H₁ hC_sub₁ ≠ .nil := by
    cases C_min with | nil => exact False.elim (hCm_cyc.ne_nil rfl) | cons _ _ => intro h; cases h
  let C₁ : H₁.Walk w_m w_m := C_min.transfer H₁ hC_sub₁
  have hC₁_cyc : C₁.IsCycle := (Walk.isCycle_def _).mpr
    ⟨⟨by simpa [C₁] using hCm_cyc.isTrail.edges_nodup⟩, hne₁,
     Walk.support_transfer C_min hC_sub₁ ▸ hCm_cyc.support_nodup⟩
  have hC₁_odd : Odd C₁.length := by simpa [C₁] using hCm_odd
  have hC₁_short : IsShortestOddCycle C₁ := by
    refine ⟨hC₁_cyc, hC₁_odd, fun u Z hZcyc hZodd ↦ ?_⟩
    let ZH : H.Walk u u := Z.map (Hom.ofLE hH₁_le)
    have hZH_cyc : ZH.IsCycle := hZcyc.map Function.injective_id
    have hex_cl : ∃ e ∈ ZH.edges, e ∈ c4Closure H f := by
      by_contra hno; push Not at hno
      have hsub : ∀ e ∈ ZH.edges, e ∈ C_min.edges := fun e he ↦ by
        have he₁ : e ∈ H₁.edgeSet := by
          obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp (Walk.edges_map _ _ ▸ he)
          simpa using Walk.edges_subset_edgeSet Z he₀
        exact ((edgeSet_fromEdgeSet _ ▸ he₁).1).resolve_right (hno e he)
      exact hno f' (cycle_edges_eq_of_subset hZH_cyc hCm_cyc hsub f' hf'C) hf'cl
    obtain ⟨e, heZH, hecl⟩ := hex_cl
    have hmin_le : C_min.length ≤ Z.length := by
      rw [hCm_len]; exact Nat.sInf_le (⟨u, ZH, hZH_cyc, by rw [Walk.length_map]; exact hZodd,
        Walk.length_map _ Z, e, heZH, hecl⟩ : Z.length ∈ S)
    rwa [Walk.length_transfer]
  have hcl_sub : c4Closure H f ⊆ c4Closure H₁ f' := by
    intro e he; have he' : e ∈ c4Closure H f' := (c4Closure_eq_of_mem hf'cl).symm ▸ he
    refine mem_c4Closure_induct
      (fun _ ↦ self_mem_c4Closure (hC_sub₁ f' hf'C)) (fun ⦃g₁ g₂⦄ _ hs ih ↦ ?_) he'
    obtain ⟨u₀, u₁, u₂, u₃, h₀₁, h₁₂, h₂₃, h₃₀, h02, h13, hg₁, hg₂⟩ :=
      inSameC4_iff_exists_four_vertices.mp hs
    have hmem₁ : ∀ {a b : W}, H.Adj a b →
        s(a, b) ∈ ({s(u₀, u₁), s(u₁, u₂), s(u₂, u₃), s(u₃, u₀)} : Set (Sym2 W)) →
        H₁.Adj a b := fun {a b} hab hs' ↦ by
      have hg₁_cl : g₁ ∈ c4Closure H f :=
        (c4Closure_eq_of_mem hf'cl) ▸ c4Closure_mono hH₁_le f' ih
      have hin : s(a, b) ∈ c4Closure H f := mem_c4Closure_iff.mpr
        ((mem_c4Closure_iff.mp hg₁_cl).trans (C4Equiv.of_inSameC4
          (inSameC4_iff_exists_four_vertices.mpr
            ⟨u₀, u₁, u₂, u₃, h₀₁, h₁₂, h₂₃, h₃₀, h02, h13, hg₁, hs'⟩)))
      rw [fromEdgeSet_adj]; exact ⟨Or.inr hin, hab.ne⟩
    have hs₁ : InSameC4 H₁ g₁ g₂ := inSameC4_iff_exists_four_vertices.mpr
      ⟨u₀, u₁, u₂, u₃, hmem₁ h₀₁ (by simp), hmem₁ h₁₂ (by simp),
        hmem₁ h₂₃ (by simp), hmem₁ h₃₀ (by simp), h02, h13, hg₁, hg₂⟩
    exact mem_c4Closure_iff.mpr ((mem_c4Closure_iff.mp ih).trans (C4Equiv.of_inSameC4 hs₁))
  have hcover_ball : ∀ x ∈ EdgeVertices H (c4Closure H f),
      ∃ u ∈ C_min.support, x ∈ distBall H₁ u r := by
    intro x hx; obtain ⟨e, ⟨he_cl, _⟩, hxe⟩ := mem_edgeVertices_iff.mp hx
    obtain ⟨z, X, hXcyc, hXodd, hXlt, heX, u, huC₁, huX⟩ :=
      exists_short_odd_cycle_of_mem_c4Closure hr hfree₁ hC₁_short
        (by simpa [C₁] using hCm_lt) (by simpa [C₁] using hf'C) (hcl_sub he_cl)
    have hxX : x ∈ X.support := by
      induction e using Sym2.ind with | _ a b =>
      rcases Sym2.mem_iff.mp hxe with rfl | rfl
      · exact X.fst_mem_support_of_mem_edges heX
      · exact X.snd_mem_support_of_mem_edges heX
    let X' : H₁.Walk u u := X.rotate u huX
    have hx' : x ∈ X'.support := (X.mem_support_rotate_iff u huX).mpr hxX
    have hsum := congrArg Walk.length (X'.take_spec hx')
    rw [Walk.length_append, Walk.length_rotate] at hsum
    have hle_r : H₁.edist u x ≤ (r : ℕ∞) := by
      rcases le_or_gt (X'.takeUntil x hx').length (r - 1) with h1 | h1
      · exact (SimpleGraph.edist_le (X'.takeUntil x hx')).trans
          (ENat.natCast_le_natCast.mpr (by omega))
      · have h2 : (X'.dropUntil x hx').length ≤ r := by omega
        exact (SimpleGraph.edist_le (X'.dropUntil x hx').reverse).trans
          (by simpa [Walk.length_reverse] using ENat.natCast_le_natCast.mpr h2)
    exact ⟨u, by simpa [C₁] using huC₁, hle_r⟩
  let colU : ∀ u : W, (H₁.induce (distBall H₁ u r)).Coloring (Fin (4 * r)) :=
    fun u ↦ (colorable_induce_distBall (by omega : 1 ≤ r) hfree₁ u).some
  let C_supp : Finset W := C_min.support.toFinset
  have hC_card : C_supp.card = C_min.length := by
    have := ncard_support_of_isCycle hCm_cyc
    rwa [← List.coe_toFinset, Set.ncard_coe_finset] at this
  let pickU : EdgeVertices H (c4Closure H f) → W := fun x ↦ Classical.choose (hcover_ball x.1 x.2)
  have hpickU : ∀ x, pickU x ∈ C_min.support ∧ x.1 ∈ distBall H₁ (pickU x) r :=
    fun x ↦ Classical.choose_spec (hcover_ball x.1 x.2)
  let colH : (edgeInducedSubgraph H (c4Closure H f)).Coloring (C_supp × Fin (4 * r)) :=
    Coloring.mk (fun x ↦ (⟨pickU x, List.mem_toFinset.mpr (hpickU x).1⟩,
      colU (pickU x) ⟨x.1, (hpickU x).2⟩))
      fun {x y} hadj heq ↦ by
        have hxy₁ : H₁.Adj x.1 y.1 := by rw [fromEdgeSet_adj]; exact ⟨Or.inr hadj.2, hadj.1.ne⟩
        have hvalid : ∀ (ux uy : W) (hx : x.1 ∈ distBall H₁ ux r) (hy : y.1 ∈ distBall H₁ uy r),
            ux = uy → colU ux ⟨x.1, hx⟩ ≍ colU uy ⟨y.1, hy⟩ → False := by
          rintro ux _ hx hy rfl hc
          exact (colU ux).valid (v := ⟨x.1, hx⟩) (w := ⟨y.1, hy⟩) hxy₁ (eq_of_heq hc)
        exact hvalid (pickU x) (pickU y) (hpickU x).2 (hpickU y).2
          (congrArg (fun p ↦ p.1.1) heq) (heq_of_eq (congrArg Prod.snd heq))
  have hcol_cl : (edgeInducedSubgraph H (c4Closure H f)).Colorable (C_min.length * (4 * r)) := by
    simpa [hC_card, Fintype.card_prod] using colH.colorable
  have hr4 : 4 ≤ r ^ 2 := by nlinarith
  have h4_le : 4 ≤ 8 * r ^ 2 - 1 := by omega
  have hmul_lt : C_min.length * (4 * r) ≤ 8 * r ^ 2 - 1 := by
    have hcm : C_min.length ≤ 2 * r - 1 := by obtain ⟨k, hk⟩ := hCm_odd; omega
    nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ 2 * r),
      Nat.sub_add_cancel (by omega : 1 ≤ 8 * r ^ 2)]
  exact chromaticNumber_le_iff_colorable.mp <| hchi.trans (max_le
    (ENat.natCast_le_natCast.mpr h4_le)
    (hcol_cl.chromaticNumber_le.trans (ENat.natCast_le_natCast.mpr hmul_lt)))

/-- Cyclic-fundamental-group chromatic bound: if `G` has cyclic discrete fundamental group,
`2 ≤ r`, `φ : G →g H` maps into a `C_{2r+1}`-free graph `H`, and some odd cycle `C` of `G` has
`|φ(V(C))| ≤ 2r + 2`, then `G.chromaticNumber < 8r²`. -/
theorem mainthm_gen {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : HasCyclicFundamentalGroup G) {r : ℕ} (hr : 2 ≤ r) (φ : G →g H)
    (hfree : (cycleGraph (2 * r + 1)).Free H)
    (hcyc : ∃ (v₀ : V) (C : G.Walk v₀ v₀), C.IsCycle ∧ Odd C.length ∧
      Set.ncard (φ '' {v | v ∈ C.support}) ≤ 2 * r + 2) :
    G.chromaticNumber < ((8 * r ^ 2 : ℕ) : ℕ∞) := by
  have hr4 : 4 ≤ r ^ 2 := by nlinarith
  exact (mainthm_gen_colorable hG hr φ hfree hcyc).chromaticNumber_le.trans_lt
    (ENat.natCast_lt_natCast.mpr (by omega))
end CyclicFundamentalGroup

/-! ### 3. Cyclic Fundamental Group Threshold and Balanced $C_5$ Blowup -/

section CycThresholdAndBlowup

/-- An edge-density ratio `α` is `H`-cyclic-admissible if every finite `H`-free graph `G` with
`α * |G| < δ(G)` has cyclic discrete fundamental group. -/
@[expose] def IsCycAdmissible {W : Type*} (H : SimpleGraph W) (α : ℝ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    H.Free G → α * (n : ℝ) < (G.minDegree : ℝ) → HasCyclicFundamentalGroup G

lemma isCycAdmissible_def {W : Type*} (H : SimpleGraph W) (α : ℝ) :
    IsCycAdmissible H α ↔ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      H.Free G → α * (n : ℝ) < (G.minDegree : ℝ) → HasCyclicFundamentalGroup G := Iff.rfl

/-- The cyclic fundamental group threshold `δ_cyc(H)`: the infimum of `α ≥ 0` that are
`H`-cyclic-admissible. -/
@[expose] noncomputable def cycThreshold {W : Type*} (H : SimpleGraph W) : ℝ :=
  sInf {α : ℝ | 0 ≤ α ∧ IsCycAdmissible H α}

lemma cycThreshold_def {W : Type*} (H : SimpleGraph W) :
    cycThreshold H = sInf {α : ℝ | 0 ≤ α ∧ IsCycAdmissible H α} := rfl

lemma cycThreshold_nonneg {W : Type*} (H : SimpleGraph W) : 0 ≤ cycThreshold H :=
  Real.sInf_nonneg fun _ h ↦ h.1

lemma cycThreshold_le_one {W : Type*} (H : SimpleGraph W) : cycThreshold H ≤ 1 := by
  refine csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨zero_le_one, fun n G _ _ hdeg ↦ False.elim ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hdeg
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have hlt : G.minDegree < n := by simpa using G.minDegree_lt_card
    linarith [show (G.minDegree : ℝ) < (n : ℝ) from Nat.cast_lt.mpr hlt]

/-- Balanced `m`-blowup of `C₅` on `Fin 5 × Fin m`: `(i, a)` and `(j, b)` are adjacent iff `i`
and `j` are adjacent in `cycleGraph 5`. -/
@[expose] def balancedBlowupC5 (m : ℕ) : SimpleGraph (Fin 5 × Fin m) where
  Adj x y := (cycleGraph 5).Adj x.1 y.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ (cycleGraph 5).loopless.irrefl x.1 h⟩

lemma balancedBlowupC5_def (m : ℕ) :
    (balancedBlowupC5 m).Adj = fun x y ↦ (cycleGraph 5).Adj x.1 y.1 := rfl

@[simp, grind =]
lemma balancedBlowupC5_adj (m : ℕ) (x y : Fin 5 × Fin m) :
    (balancedBlowupC5 m).Adj x y ↔ (cycleGraph 5).Adj x.1 y.1 := Iff.rfl

/-- Every vertex in `balancedBlowupC5 m` has degree `2 * m`. -/
theorem degree_balancedBlowupC5 (m : ℕ) [DecidableRel (balancedBlowupC5 m).Adj]
    (v : Fin 5 × Fin m) : (balancedBlowupC5 m).degree v = 2 * m := by
  classical
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  have heq : Finset.univ.filter (fun w : Fin 5 × Fin m ↦ (balancedBlowupC5 m).Adj v w) =
      (cycleGraph 5).neighborFinset v.1 ×ˢ Finset.univ := by
    ext w; simp [SimpleGraph.mem_neighborFinset, balancedBlowupC5_adj]
  rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    ← SimpleGraph.degree, cycleGraph_degree_three_le]

/-- For `1 ≤ m`, `balancedBlowupC5 m` has minimum degree `2 * m`. -/
theorem minDegree_balancedBlowupC5 {m : ℕ} (hm : 1 ≤ m)
    [DecidableRel (balancedBlowupC5 m).Adj] : (balancedBlowupC5 m).minDegree = 2 * m := by
  have : Nonempty (Fin 5 × Fin m) := ⟨(0, ⟨0, hm⟩)⟩
  exact le_antisymm
    (((balancedBlowupC5 m).minDegree_le_degree (0, ⟨0, hm⟩)).trans_eq (degree_balancedBlowupC5 m _))
    ((balancedBlowupC5 m).le_minDegree_of_forall_le_degree (2 * m)
      fun v ↦ (degree_balancedBlowupC5 m v).ge)

/-- Real-valued degree density identity for `balancedBlowupC5 m` (`1 ≤ m`):
`δ(G) = (2 / 5) * |V(G)|`. -/
theorem minDegree_balancedBlowupC5_real {m : ℕ} (hm : 1 ≤ m)
    [DecidableRel (balancedBlowupC5 m).Adj] :
    ((balancedBlowupC5 m).minDegree : ℝ) =
      (2 / 5 : ℝ) * (Fintype.card (Fin 5 × Fin m) : ℝ) := by
  rw [minDegree_balancedBlowupC5 hm, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  push_cast; ring

/-- For every `m`, `balancedBlowupC5 m` is triangle-free (`C₃`-free). -/
theorem cycleFree_three_balancedBlowupC5 (m : ℕ) :
    (cycleGraph 3).Free (balancedBlowupC5 m) := by
  rintro ⟨e⟩
  have h01 : (cycleGraph 5).Adj (e 0).1 (e 1).1 := e.toHom.map_rel (by decide)
  have h12 : (cycleGraph 5).Adj (e 1).1 (e 2).1 := e.toHom.map_rel (by decide)
  have h20 : (cycleGraph 5).Adj (e 2).1 (e 0).1 := e.toHom.map_rel (by decide)
  revert h01 h12 h20; generalize (e 0).1 = a; generalize (e 1).1 = b; generalize (e 2).1 = c
  decide +revert

private def c5StepSign (i j : Fin 5) : ℤ :=
  if j = i + 1 then 1 else if i = j + 1 then -1 else 0
private lemma c5StepSign_sub (a b b' c : Fin 5) (h₁ : (cycleGraph 5).Adj a b)
    (h₂ : (cycleGraph 5).Adj b c) (h₁' : (cycleGraph 5).Adj a b')
    (h₂' : (cycleGraph 5).Adj b' c) :
    c5StepSign a b + c5StepSign b c = c5StepSign a b' + c5StepSign b' c := by
  revert a b b' c h₁ h₂ h₁' h₂'; decide
private lemma c5StepSign_symm (a b : Fin 5) : c5StepSign a b + c5StepSign b a = 0 := by
  revert a b; decide
private lemma c5StepSign_mod5 (i j : Fin 5) (h : (cycleGraph 5).Adj i j) :
    (c5StepSign i j - ((j.val : ℤ) - (i.val : ℤ))) % 5 = 0 := by revert i j h; decide
private def c5WalkWinding : ∀ {a b : Fin 5}, (cycleGraph 5).Walk a b → ℤ
  | _, _, .nil => 0 | a, _, .cons (v := w) _ Q => c5StepSign a w + c5WalkWinding Q
private def c5Winding {m : ℕ} : ∀ {u v : Fin 5 × Fin m}, (balancedBlowupC5 m).Walk u v → ℤ
  | _, _, .nil => 0 | u, _, .cons (v := w) _ P => c5StepSign u.1 w.1 + c5Winding P
private lemma c5Winding_append {m : ℕ} {u v w : Fin 5 × Fin m}
    (P : (balancedBlowupC5 m).Walk u v) (Q : (balancedBlowupC5 m).Walk v w) :
    c5Winding (P.append Q) = c5Winding P + c5Winding Q := by
  induction P with | nil => simp [c5Winding] | cons _ _ ih => simp [c5Winding, ih, add_assoc]
private lemma c5Winding_homotopic {m : ℕ} {u v : Fin 5 × Fin m}
    {P P' : (balancedBlowupC5 m).Walk u v} (h : Homotopic P P') : c5Winding P = c5Winding P' := by
  induction h with
  | refl => rfl
  | tail _ hs ih => refine ih.trans ?_; cases hs with
    | sub P₁ P₂ h₁ h₂ h₁' h₂' =>
      simp only [c5Winding_append, c5Winding, add_zero]
      have hs := c5StepSign_sub _ _ _ _ h₁ h₂ h₁' h₂'; omega
    | @ins x w P₁ P₂ hw =>
      simp only [c5Winding_append, c5Winding, add_zero]; have hs := c5StepSign_symm x.1 w.1; omega
    | @del x w P₁ P₂ hw =>
      simp only [c5Winding_append, c5Winding, add_zero]; have hs := c5StepSign_symm x.1 w.1; omega
private lemma c5Winding_dvd_five {m : ℕ} {u : Fin 5 × Fin m}
    (C : (balancedBlowupC5 m).Walk u u) : (5 : ℤ) ∣ c5Winding C := by
  have hmod : ∀ {x y : Fin 5 × Fin m} (P : (balancedBlowupC5 m).Walk x y),
      (c5Winding P - ((y.1.val : ℤ) - (x.1.val : ℤ))) % 5 = 0 := by
    intro x y P; induction P with | nil => simp [c5Winding] | @cons a b _ h _ ih =>
      have hs := c5StepSign_mod5 a.1 b.1 h; simp only [c5Winding]; omega
  have h0 := hmod C; simp only [sub_self, sub_zero] at h0; exact Int.dvd_of_emod_eq_zero h0
private def c5Step5 : (cycleGraph 5).Walk 0 0 :=
  Walk.cons (u := 0) (v := 1) (by decide) (Walk.cons (u := 1) (v := 2) (by decide)
    (Walk.cons (u := 2) (v := 3) (by decide) (Walk.cons (u := 3) (v := 4) (by decide)
      (Walk.cons (u := 4) (v := 0) (by decide) .nil))))
private def c5Pow : ℕ → (cycleGraph 5).Walk 0 0
  | 0 => .nil | n + 1 => c5Step5.append (c5Pow n)
private def c5NegPow : ℕ → (cycleGraph 5).Walk 0 0
  | 0 => .nil | n + 1 => c5Step5.reverse.append (c5NegPow n)
private def c5ZPow (k : ℤ) : (cycleGraph 5).Walk 0 0 :=
  if 0 ≤ k then c5Pow k.toNat else c5NegPow (-k).toNat
private lemma c5WalkWinding_c5ZPow (k : ℤ) : c5WalkWinding (c5ZPow k) = 5 * k := by
  have hw_app : ∀ {a b c : Fin 5} (P : (cycleGraph 5).Walk a b) (Q : (cycleGraph 5).Walk b c),
      c5WalkWinding (P.append Q) = c5WalkWinding P + c5WalkWinding Q := by
    intro a b c P Q; induction P with
    | nil => simp [c5WalkWinding] | cons _ _ ih => simp [c5WalkWinding, ih, add_assoc]
  have hs5 : c5WalkWinding c5Step5 = 5 := by simp [c5Step5, c5WalkWinding, c5StepSign]
  have hs5r : c5WalkWinding c5Step5.reverse = -5 := by simp [c5Step5, c5WalkWinding, c5StepSign]
  have hw_pow : ∀ n : ℕ, c5WalkWinding (c5Pow n) = 5 * (n : ℤ) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [c5Pow, hw_app, hs5, ih]; push_cast; ring
  have hw_npow : ∀ n : ℕ, c5WalkWinding (c5NegPow n) = -5 * (n : ℤ) := by
    intro n; induction n with
    | zero => rfl | succ n ih => rw [c5NegPow, hw_app, hs5r, ih]; push_cast; ring
  dsimp only [c5ZPow]; split_ifs with hk
  · rw [hw_pow, Int.toNat_of_nonneg hk]
  · rw [hw_npow, Int.toNat_of_nonneg (by omega)]; omega
private lemma c5Step5_prepend_zpow (k : ℤ) :
    Homotopic (c5Step5.append (c5ZPow k)) (c5ZPow (k + 1)) := by
  dsimp only [c5ZPow]; split_ifs with h1 h2 h3
  · rw [show (k + 1).toNat = k.toNat + 1 by omega]; exact .refl _
  · omega
  · have hk : k = -1 := by omega
    subst hk; exact Homotopic.append_reverse c5Step5
  · rw [show (-k).toNat = (-(k + 1)).toNat + 1 by omega, c5NegPow, Walk.append_assoc]
    simpa only [Walk.nil_append] using
      (Homotopic.append_reverse c5Step5).append_right (c5NegPow (-(k + 1)).toNat)
private lemma c5Step5_rev_prepend_zpow (k : ℤ) :
    Homotopic (c5Step5.reverse.append (c5ZPow k)) (c5ZPow (k - 1)) := by
  dsimp only [c5ZPow]; split_ifs with h1 h2 h3
  · rw [show k.toNat = (k - 1).toNat + 1 by omega, c5Pow, Walk.append_assoc]
    simpa only [Walk.nil_append] using
      (Homotopic.reverse_append c5Step5).append_right (c5Pow (k - 1).toNat)
  · have h0 : k = 0 := by omega
    subst h0; simp [c5Pow, c5NegPow, Homotopic.refl]
  · omega
  · rw [show (-(k - 1)).toNat = (-k).toNat + 1 by omega]; exact .refl _
private lemma c5_no_len1 (h₁ : (cycleGraph 5).Adj 0 0) : False := by revert h₁; decide
private lemma c5_no_len3 (v₁ v₂ : Fin 5) (h₁ : (cycleGraph 5).Adj 0 v₁)
    (h₂ : (cycleGraph 5).Adj v₁ v₂) (h₃ : (cycleGraph 5).Adj v₂ 0) : False := by
  revert v₁ v₂ h₁ h₂ h₃; decide
private lemma c5_no_len4_nb (v₁ v₂ v₃ : Fin 5) (h₁ : (cycleGraph 5).Adj 0 v₁)
    (h₂ : (cycleGraph 5).Adj v₁ v₂) (h₃ : (cycleGraph 5).Adj v₂ v₃)
    (h₄ : (cycleGraph 5).Adj v₃ 0) (hb1 : (0 : Fin 5) ≠ v₂) (hb2 : v₁ ≠ v₃) : False := by
  revert v₁ v₂ v₃ h₁ h₂ h₃ h₄ hb1 hb2; decide
private lemma c5_len5_nb (v₁ v₂ v₃ v₄ v₅ : Fin 5) (h₁ : (cycleGraph 5).Adj 0 v₁)
    (h₂ : (cycleGraph 5).Adj v₁ v₂) (h₃ : (cycleGraph 5).Adj v₂ v₃)
    (h₄ : (cycleGraph 5).Adj v₃ v₄) (h₅ : (cycleGraph 5).Adj v₄ v₅)
    (hb1 : (0 : Fin 5) ≠ v₂) (hb2 : v₁ ≠ v₃) (hb3 : v₂ ≠ v₄) (hb4 : v₃ ≠ v₅) :
    v₅ = 0 ∧ ((v₁ = 1 ∧ v₂ = 2 ∧ v₃ = 3 ∧ v₄ = 4) ∨ (v₁ = 4 ∧ v₂ = 3 ∧ v₃ = 2 ∧ v₄ = 1)) := by
  revert v₁ v₂ v₃ v₄ v₅ h₁ h₂ h₃ h₄ h₅ hb1 hb2 hb3 hb4; decide
private lemma c5_closed_walk_homotopic_zpow :
    ∀ (n : ℕ) (Q : (cycleGraph 5).Walk 0 0), Q.length = n → ∃ k : ℤ, Homotopic Q (c5ZPow k) := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro Q hlen
    have hdel : ∀ {u w : Fin 5} (P₁ : (cycleGraph 5).Walk 0 u) (P₂ : (cycleGraph 5).Walk u 0)
        (h₁ : (cycleGraph 5).Adj u w) (h₂ : (cycleGraph 5).Adj w u), (P₁.append P₂).length < n →
        ∃ k : ℤ, Homotopic (P₁.append (Walk.cons h₁ (Walk.cons h₂ P₂))) (c5ZPow k) := by
      intro u w P₁ P₂ h₁ _ hlt
      obtain ⟨k, hk⟩ := ih (P₁.append P₂).length hlt (P₁.append P₂) rfl
      exact ⟨k, (HomotopicStep.del P₁ P₂ h₁).to_homotopic.trans hk⟩
    rcases Q with _ | @⟨_, v₁, _, h₁, _ | @⟨_, v₂, _, h₂, _ | @⟨_, v₃, _, h₃,
        _ | @⟨_, v₄, _, h₄, _ | @⟨_, v₅, _, h₅, R⟩⟩⟩⟩⟩
    · exact ⟨0, .refl _⟩
    · exact False.elim (c5_no_len1 h₁)
    · exact ⟨0, (HomotopicStep.del .nil .nil h₁).to_homotopic⟩
    · exact False.elim (c5_no_len3 v₁ v₂ h₁ h₂ h₃)
    · by_cases hb02 : (0 : Fin 5) = v₂
      · subst hb02; exact hdel .nil (Walk.cons h₃ (Walk.cons h₄ .nil)) h₁ h₂ (by subst hlen; simp)
      · by_cases hb13 : v₁ = v₃
        · subst hb13; exact hdel (Walk.cons h₁ .nil) (Walk.cons h₄ .nil) h₂ h₃ (by subst hlen; simp)
        · exact False.elim (c5_no_len4_nb v₁ v₂ v₃ h₁ h₂ h₃ h₄ hb02 hb13)
    · by_cases hb02 : (0 : Fin 5) = v₂
      · subst hb02
        exact hdel .nil (Walk.cons h₃ (Walk.cons h₄ (Walk.cons h₅ R))) h₁ h₂ (by subst hlen; simp)
      · by_cases hb13 : v₁ = v₃
        · subst hb13; exact hdel (Walk.cons h₁ .nil) (Walk.cons h₄ (Walk.cons h₅ R)) h₂ h₃
            (by subst hlen; simp)
        · by_cases hb24 : v₂ = v₄
          · subst hb24; exact hdel (Walk.cons h₁ (Walk.cons h₂ .nil)) (Walk.cons h₅ R) h₃ h₄
              (by subst hlen; simp)
          · by_cases hb35 : v₃ = v₅
            · subst hb35; exact hdel (Walk.cons h₁ (Walk.cons h₂ (Walk.cons h₃ .nil))) R h₄ h₅
                (by subst hlen; simp)
            · obtain ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩ :=
                c5_len5_nb v₁ v₂ v₃ v₄ v₅ h₁ h₂ h₃ h₄ h₅ hb02 hb13 hb24 hb35
              · obtain ⟨k, hk⟩ := ih R.length (by subst hlen; simp; omega) R rfl
                refine ⟨k + 1, ?_⟩
                have hpref : Walk.cons h₁ (Walk.cons h₂ (Walk.cons h₃
                    (Walk.cons h₄ (Walk.cons h₅ R)))) = c5Step5.append R := by
                  simp only [c5Step5, Walk.cons_append, Walk.nil_append]
                rw [hpref]; exact (hk.append_left c5Step5).trans (c5Step5_prepend_zpow k)
              · obtain ⟨k, hk⟩ := ih R.length (by subst hlen; simp; omega) R rfl
                refine ⟨k - 1, ?_⟩
                have hpref : Walk.cons h₁ (Walk.cons h₂ (Walk.cons h₃
                    (Walk.cons h₄ (Walk.cons h₅ R)))) = c5Step5.reverse.append R := by
                  simp only [c5Step5, Walk.reverse_cons, Walk.reverse_nil, Walk.cons_append,
                    Walk.nil_append]
                rw [hpref]
                exact (hk.append_left c5Step5.reverse).trans (c5Step5_rev_prepend_zpow k)
private def c5Proj0 (m : ℕ) (hm : 0 < m) : balancedBlowupC5 m →g balancedBlowupC5 m where
  toFun x := (x.1, ⟨0, hm⟩); map_rel' h := h
private def c5Lift0 (m : ℕ) (hm : 0 < m) : cycleGraph 5 →g balancedBlowupC5 m where
  toFun i := (i, ⟨0, hm⟩); map_rel' h := h
private def c5FstHom (m : ℕ) : balancedBlowupC5 m →g cycleGraph 5 where
  toFun x := x.1; map_rel' h := h
private abbrev c5Lift0Walk {m : ℕ} (hm : 0 < m) {a b : Fin 5} (Q : (cycleGraph 5).Walk a b) :
    (balancedBlowupC5 m).Walk (a, ⟨0, hm⟩) (b, ⟨0, hm⟩) := Q.map (c5Lift0 m hm)
private lemma c5Proj0_eq_lift0_fst {m : ℕ} (hm : 0 < m) {x y : Fin 5 × Fin m}
    (P : (balancedBlowupC5 m).Walk x y) :
    P.map (c5Proj0 m hm) = c5Lift0Walk hm (P.map (c5FstHom m)) :=
  (Walk.map_map (c5FstHom m) (c5Lift0 m hm) P).symm
private lemma homotopic_c5Proj0 {m : ℕ} (hm : 0 < m) :
    ∀ (n : ℕ) {x y : Fin 5 × Fin m} (P : (balancedBlowupC5 m).Walk x y)
      (hx : x.2 = ⟨0, hm⟩) (hy : y.2 = ⟨0, hm⟩), P.length = n →
      Homotopic P ((Prod.ext rfl hx.symm : (x.1, ⟨0, hm⟩) = x) ▸
        (Prod.ext rfl hy.symm : (y.1, ⟨0, hm⟩) = y) ▸ P.map (c5Proj0 m hm)) := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x y P hx hy hlen; obtain ⟨u, a⟩ := x; obtain ⟨v, b⟩ := y; dsimp only at hx hy; subst hx hy
    cases P with
    | nil => exact .refl _
    | @cons _ w _ h₁ P' =>
      cases P' with
      | nil => exact .refl _
      | @cons _ z _ h₂ Q =>
        let h₁' : (balancedBlowupC5 m).Adj (u, ⟨0, hm⟩) (w.1, ⟨0, hm⟩) := h₁
        let h₂' : (balancedBlowupC5 m).Adj (w.1, ⟨0, hm⟩) z := h₂
        exact (HomotopicStep.sub (.nil : (balancedBlowupC5 m).Walk (u, ⟨0, hm⟩) (u, ⟨0, hm⟩))
          Q h₁ h₂ h₁' h₂').to_homotopic.trans
          ((ih (Q.length + 1) (by subst hlen; simp) (Walk.cons h₂' Q) rfl rfl rfl).cons h₁')

/-- For `m ≥ 1`, the discrete fundamental group of `balancedBlowupC5 m` is isomorphic to `ℤ`
(`Multiplicative ℤ`). -/
noncomputable def discreteFundamentalGroup_balancedBlowupC5_mulEquiv (m : ℕ) (hm : 0 < m) :
    DiscreteFundamentalGroup (balancedBlowupC5 m) (0, ⟨0, hm⟩) ≃* Multiplicative ℤ := by
  let gen : DiscreteFundamentalGroup (balancedBlowupC5 m) (0, ⟨0, hm⟩) :=
    DiscreteFundamentalGroup.mk (c5Lift0Walk hm c5Step5)
  have hw_lift : ∀ {a b : Fin 5} (Q : (cycleGraph 5).Walk a b),
      c5Winding (c5Lift0Walk hm Q) = c5WalkWinding Q := by
    intro a b Q; induction Q with
    | nil => rfl
    | cons _ _ ih => change c5StepSign _ _ + c5Winding (c5Lift0Walk hm _) = _; rw [ih]; rfl
  have hpow : ∀ n : ℕ, gen ^ n = DiscreteFundamentalGroup.mk (c5Lift0Walk hm (c5Pow n)) := by
    intro n; induction n with | zero => rfl | succ n ih =>
      rw [pow_succ', ih, c5Pow]; exact (DiscreteFundamentalGroup.mul_mk _ _).symm
  have hnpow : ∀ n : ℕ, gen⁻¹ ^ n = DiscreteFundamentalGroup.mk (c5Lift0Walk hm (c5NegPow n)) := by
    intro n; induction n with | zero => rfl | succ n ih =>
      rw [pow_succ', ih, c5NegPow, DiscreteFundamentalGroup.inv_mk]
      have hrev : (c5Lift0Walk hm c5Step5).reverse = c5Lift0Walk hm c5Step5.reverse :=
        (Walk.reverse_map (c5Lift0 m hm) c5Step5).symm
      rw [hrev]; exact (DiscreteFundamentalGroup.mul_mk _ _).symm
  have hgen_pow : ∀ k : ℤ, gen ^ k = DiscreteFundamentalGroup.mk (c5Lift0Walk hm (c5ZPow k)) := by
    intro k; dsimp only [c5ZPow]; split_ifs with hk
    · conv_lhs => rw [← Int.toNat_of_nonneg hk, zpow_natCast, hpow]
    · have hneg : k = -(((-k).toNat : ℕ) : ℤ) := by omega
      conv_lhs => rw [hneg, zpow_neg, zpow_natCast, ← inv_pow, hnpow]
  refine
    { toFun := Quotient.lift
        (fun C : (balancedBlowupC5 m).Walk (0, ⟨0, hm⟩) (0, ⟨0, hm⟩) ↦
          Multiplicative.ofAdd (c5Winding C / 5))
        fun _ _ (h : Homotopic _ _) ↦
          congrArg Multiplicative.ofAdd (congrArg (· / 5) (c5Winding_homotopic h))
      invFun := fun z ↦ gen ^ Multiplicative.toAdd z
      left_inv := fun x ↦ by
        induction x using DiscreteFundamentalGroup.ind with | _ C =>
        change gen ^ (c5Winding C / 5) = DiscreteFundamentalGroup.mk C
        rw [hgen_pow, DiscreteFundamentalGroup.mk_eq_mk_iff]
        have hproj : Homotopic C (c5Lift0Walk hm (C.map (c5FstHom m))) :=
          c5Proj0_eq_lift0_fst hm C ▸ homotopic_c5Proj0 hm C.length C rfl rfl rfl
        obtain ⟨k, hk⟩ := c5_closed_walk_homotopic_zpow _ (C.map (c5FstHom m)) rfl
        have hk_eq : k = c5Winding C / 5 := by
          have hw := c5Winding_homotopic (hproj.trans (hk.map (c5Lift0 m hm)))
          rw [hw_lift, c5WalkWinding_c5ZPow] at hw; omega
        rw [← hk_eq]; exact (hk.map (c5Lift0 m hm)).symm.trans hproj.symm
      right_inv := fun z ↦ by
        obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective z
        change Quotient.lift _ _ (gen ^ k) = Multiplicative.ofAdd k; rw [hgen_pow]
        change Multiplicative.ofAdd (c5Winding (c5Lift0Walk hm (c5ZPow k)) / 5) =
          Multiplicative.ofAdd k
        rw [hw_lift, c5WalkWinding_c5ZPow]
        exact congrArg Multiplicative.ofAdd (Int.mul_ediv_cancel_left k (by decide))
      map_mul' := fun x y ↦ by
        induction x using DiscreteFundamentalGroup.ind with | _ C₁ =>
        induction y using DiscreteFundamentalGroup.ind with | _ C₂ =>
        change Multiplicative.ofAdd (c5Winding (C₁.append C₂) / 5) =
          Multiplicative.ofAdd (c5Winding C₁ / 5) * Multiplicative.ofAdd (c5Winding C₂ / 5)
        obtain ⟨q₁, hq₁⟩ := c5Winding_dvd_five C₁; obtain ⟨q₂, hq₂⟩ := c5Winding_dvd_five C₂
        rw [c5Winding_append, hq₁, hq₂, ← mul_add, Int.mul_ediv_cancel_left _ (by decide),
          Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide),
          ofAdd_add] }

/-- For `m ≥ 1`, `balancedBlowupC5 m` has cyclic discrete fundamental group. -/
theorem hasCyclicFundamentalGroup_balancedBlowupC5 {m : ℕ} (hm : 1 ≤ m) :
    HasCyclicFundamentalGroup (balancedBlowupC5 m) := by
  have hwalk : ∀ {a b : Fin 5} (Q : (cycleGraph 5).Walk a b) (s : Fin m),
      (balancedBlowupC5 m).Reachable (a, s) (b, s) := by
    intro a b Q s; induction Q with
    | nil => exact Reachable.refl _
    | @cons u v _ h _ ih =>
      exact (Adj.reachable (show (balancedBlowupC5 m).Adj (u, s) (v, s) from h)).trans ih
  have hconn : (balancedBlowupC5 m).Connected := by
    refine @SimpleGraph.Connected.mk _ (balancedBlowupC5 m) (fun x y ↦ ?_) ⟨(0, ⟨0, hm⟩)⟩
    obtain ⟨Q⟩ := (SimpleGraph.connected_cycleGraph_add_one (n := 4)).preconnected x.1 y.1
    have h1 : (cycleGraph 5).Adj y.1 (y.1 + 1) := by generalize y.1 = a; revert a; decide
    exact (hwalk Q x.2).trans <|
      (Adj.reachable (show (balancedBlowupC5 m).Adj (y.1, x.2) (y.1 + 1, x.2) from h1)).trans
        (Adj.reachable (show (balancedBlowupC5 m).Adj (y.1 + 1, x.2) y from h1.symm))
  exact hasCyclicFundamentalGroup_iff_exists.mpr ⟨hconn, (0, ⟨0, hm⟩),
    (discreteFundamentalGroup_balancedBlowupC5_mulEquiv m hm).isCyclic.mpr inferInstance⟩

/-- For `m ≥ 1`, `balancedBlowupC5 m` is not simply connected (its `5`-cycle generator has
nontrivial winding `10` when traversed twice). -/
theorem not_isSimplyConnected_balancedBlowupC5 {m : ℕ} (hm : 1 ≤ m) :
    ¬ IsSimplyConnected (balancedBlowupC5 m) := by
  intro hsc
  let C : (balancedBlowupC5 m).Walk (0, ⟨0, hm⟩) (0, ⟨0, hm⟩) :=
    (c5Lift0Walk hm c5Step5).append (c5Lift0Walk hm c5Step5)
  have hlen : C.length % 2 =
      (Walk.nil : (balancedBlowupC5 m).Walk (0, ⟨0, hm⟩) (0, ⟨0, hm⟩)).length % 2 := by
    dsimp only [C]; rw [Walk.length_append, Walk.length_nil]; omega
  have hw := c5Winding_homotopic (hsc.homotopic_of_length_mod_two_eq hlen)
  have hwC : c5Winding C = 10 := by dsimp [C, c5Lift0Walk, c5Step5, c5Lift0]; rfl
  rw [hwC, c5Winding] at hw; omega
end CycThresholdAndBlowup

end Papers.arxiv_2206_07525
