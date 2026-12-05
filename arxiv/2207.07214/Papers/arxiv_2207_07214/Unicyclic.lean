module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Xiong, Gui-Xian Tian, Shu-Yu Cui, "More
   on minors of Hermitian (quasi-)Laplacian matrix of the second kind for mixed graphs",
   arXiv:2207.07214, https://arxiv.org/abs/2207.07214. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07214.Cycles
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Determinants of Incidence Matrices for Unicyclic Mixed Graphs

Formalizes pendant-vertex row expansion, cycle-class uniqueness on finite unicyclic graphs, and
the determinant modulus formulas for incidence and quasi-incidence matrices of unicyclic mixed
graphs used in Lemmas 2.5 and 2.6 of `arXiv:2207.07214`.

## Main declarations

- `norm_det_of_unique_nonzero_in_row`
- `unicyclic_cycle_class_unique`
- `norm_det_isIncidenceS_unicyclic`, `norm_det_isIncidenceT_unicyclic`

## Source correspondence

- `Hermitian__quasi-_Laplacian_matrix_of_the_second_kind.tex`:
  - Unicyclic extension of Lemmas 2.3 and 2.4 (lines 300, 359–371):
    `unicyclic_cycle_class_unique`, `norm_det_isIncidenceS_unicyclic`,
    `norm_det_isIncidenceT_unicyclic`.

## Formalization Notes

None for the results in this module.
-/

public section

open Finset SimpleGraph
open scoped BigOperators Matrix

namespace Papers.arxiv_2207_07214

section Unicyclic

variable {V : Type*}

/-- One-row determinant expansion when row `r₀` has at most one nonzero entry at column `c₀`. -/
theorem norm_det_of_unique_nonzero_in_row {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) (r₀ c₀ : α) (hzero : ∀ c : α, c ≠ c₀ → M r₀ c = 0)
    (e : {a : α // a ≠ r₀} ≃ {a : α // a ≠ c₀}) :
    ‖M.det‖ = ‖M r₀ c₀‖ * ‖(Matrix.of fun i j : {a : α // a ≠ r₀} ↦ M i.1 (e j).1).det‖ := by
  let τ : Equiv.Perm α :=
    { toFun := fun a ↦ if h : a = r₀ then c₀ else (e ⟨a, h⟩).1
      invFun := fun b ↦ if h : b = c₀ then r₀ else (e.symm ⟨b, h⟩).1
      left_inv := fun a ↦ by
        by_cases h : a = r₀
        · simp [h]
        · simp [h, (e ⟨a, h⟩).2]
      right_inv := fun b ↦ by
        by_cases h : b = c₀
        · simp [h]
        · simp [h, (e.symm ⟨b, h⟩).2] }
  let N : Matrix α α ℂ := M.submatrix id τ
  have hN_det : ‖N.det‖ = ‖M.det‖ := by
    have h1 := Matrix.det_permute' τ M
    have hsign : ‖(Equiv.Perm.sign τ : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> simp [hs]
    change ‖(M.submatrix id τ).det‖ = ‖M.det‖
    rw [h1, norm_mul, hsign, one_mul]
  have hN_diag : N r₀ r₀ = M r₀ c₀ := by simp [N, τ]
  have hN_zero : ∀ j : α, j ≠ r₀ → N r₀ j = 0 := fun j hj ↦ by
    change M r₀ (if h : j = r₀ then c₀ else (e ⟨j, h⟩).1) = 0
    simp only [hj, ↓reduceDIte]
    exact hzero (e ⟨j, hj⟩).1 (e ⟨j, hj⟩).2
  have hN_sub : N.submatrix (Subtype.val : {a : α // a ≠ r₀} → α) Subtype.val =
      Matrix.of fun i j : {a : α // a ≠ r₀} ↦ M i.1 (e j).1 := by
    ext i j
    simp [N, τ, j.2]
  rw [← hN_det, ← hN_diag, ← hN_sub, ← norm_mul]
  congr 1
  rw [← Matrix.det_transpose, Matrix.det_apply]
  have hfix : ∀ σ : Equiv.Perm α, σ r₀ ≠ r₀ →
      Equiv.Perm.sign σ • ∏ i : α, Nᵀ (σ i) i = 0 := fun σ hσ ↦ by
    have h0 : ∏ i : α, Nᵀ (σ i) i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r₀) (by
        simp only [Matrix.transpose_apply]
        exact hN_zero (σ r₀) hσ)
    rw [h0, smul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun σ : Equiv.Perm α ↦ σ r₀ = r₀))
    (fun σ _ hnot ↦ hfix σ (by simpa using hnot))]
  rw [← Matrix.det_transpose, Matrix.det_apply, Finset.mul_sum]
  refine Finset.sum_bij (fun (ρ : Equiv.Perm {a : α // a ≠ r₀}) _ ↦ Equiv.Perm.ofSubtype ρ)
    ?_ ?_ ?_ ?_ |>.symm
  · intro ρ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Equiv.Perm.ofSubtype_apply_of_not_mem ρ (by simp)
  · intro ρ₁ _ ρ₂ _ heq
    ext x
    have := congrArg (fun σ : Equiv.Perm α ↦ σ x.1) heq
    simpa [Equiv.Perm.ofSubtype_apply_coe] using this
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hmem : ∀ a : α, σ a ≠ r₀ ↔ a ≠ r₀ := fun a ↦
      ⟨fun h ha ↦ h (ha ▸ hσ), fun ha h ↦ ha (σ.injective (h.trans hσ.symm))⟩
    refine ⟨σ.subtypePerm hmem, Finset.mem_univ _, ?_⟩
    ext a
    by_cases ha : a = r₀
    · subst ha; rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp), hσ]
    · exact Equiv.Perm.ofSubtype_apply_coe (σ.subtypePerm hmem) ⟨a, ha⟩
  · intro ρ _
    rw [Equiv.Perm.sign_ofSubtype, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
    have hprod : ∏ i : α, Nᵀ (Equiv.Perm.ofSubtype ρ i) i =
        N r₀ r₀ * ∏ i : {a : α // a ≠ r₀},
          (N.submatrix (Subtype.val : {a : α // a ≠ r₀} → α) Subtype.val)ᵀ (ρ i) i := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
      congr 1
      · rw [Matrix.transpose_apply, Equiv.Perm.ofSubtype_apply_of_not_mem ρ (by simp)]
      · refine Finset.prod_bij (fun i _ ↦ i.1) (fun i _ ↦ by simp [i.2])
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun a ha ↦ ⟨⟨a, by simpa using ha⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ ↦ ?_) |>.symm
        simp [Matrix.transpose_apply, Equiv.Perm.ofSubtype_apply_coe]
    rw [hprod]; ring

private lemma walk_getVert_one {W : Type*} {H : SimpleGraph W} {u v : W} (q : H.Walk u v) :
    q.getVert 1 = q.snd := by
  cases q <;> rfl

private lemma walk_snd_mem_support {W : Type*} {H : SimpleGraph W} {u v : W} (q : H.Walk u v) :
    q.snd ∈ q.support := by
  rw [← walk_getVert_one]
  exact Walk.getVert_mem_support q 1

private lemma walk_snd_mem_support_tail {W : Type*} {H : SimpleGraph W} {u v : W}
    (q : H.Walk u v) (hq : ¬ q.Nil) : q.snd ∈ q.support.tail := by
  cases q with
  | nil => exact absurd Walk.Nil.nil hq
  | cons _ r => simp [Walk.snd, Walk.support_cons]

private lemma walk_penultimate_mem_support {W : Type*} {H : SimpleGraph W} {u v : W}
    (q : H.Walk u v) (hq : ¬ q.Nil) : q.penultimate ∈ q.support :=
  List.mem_of_mem_dropLast (q.penultimate_mem_dropLast_support hq)

private lemma walk_map_reverse {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (ι : H →g G) {u v : W} (p : H.Walk u v) :
    p.reverse.map ι = (p.map ι).reverse := by
  apply Walk.ext_support
  simp [Walk.support_map, Walk.support_reverse]

private lemma walk_induce_edges_map {W : Type*} {H : SimpleGraph W} (S : Set W)
    {u v : W} (p : H.Walk u v) (hmem : ∀ z ∈ p.support, z ∈ S) :
    (p.induce S hmem).edges.map (Sym2.map Subtype.val) = p.edges := by
  induction p with
  | nil => rfl
  | cons _ _ ih =>
    simp only [Walk.induce_cons, Walk.edges_cons, List.map_cons]
    congr 1
    exact ih _

private lemma isCycle_induce {W : Type*} {H : SimpleGraph W} (S : Set W)
    {u : W} (p : H.Walk u u) (hp : p.IsCycle) (hmem : ∀ z ∈ p.support, z ∈ S) :
    (p.induce S hmem).IsCycle := by
  have hmap_edges := walk_induce_edges_map S p hmem
  have hmap_supp : (p.induce S hmem).support.map Subtype.val = p.support := by
    simp [Walk.support_induce]
  refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
  · exact List.Nodup.of_map (Sym2.map Subtype.val) (hmap_edges ▸ hp.edges_nodup)
  · intro hnil
    have hlen : (p.induce S hmem).length = 0 := by rw [hnil]; rfl
    have hsup_len : (p.induce S hmem).support.length = p.support.length := by
      rw [← hmap_supp, List.length_map]
    rw [Walk.length_support, Walk.length_support] at hsup_len
    have hplen : p.length = 0 := by omega
    exact hp.not_nil (Walk.length_eq_zero_iff.mp hplen)
  · refine List.Nodup.of_map Subtype.val ?_
    rw [List.map_tail, hmap_supp]
    exact hp.support_nodup

private lemma card_subtype_ne_add_one {α : Type*} [Fintype α] [DecidableEq α] (x : α) :
    Fintype.card {a : α // a ≠ x} + 1 = Fintype.card α := by
  have h1 : Fintype.card {a : α // a ≠ x} = Fintype.card α - Fintype.card {a : α // a = x} :=
    Fintype.card_subtype_compl (fun a : α ↦ a = x)
  have h2 : Fintype.card {a : α // a = x} = 1 := Fintype.card_unique
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨x⟩
  omega

private lemma two_le_degree_of_mem_cycle {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {v₀ w : W}
    {p : H.Walk v₀ v₀} (hp : p.IsCycle) (hw : w ∈ p.support) :
    2 ≤ H.degree w := by
  classical
  let q := p.rotate w hw
  have hq : q.IsCycle := hp.rotate hw
  have h1 : q.snd ∈ H.neighborFinset w :=
    (SimpleGraph.mem_neighborFinset H w q.snd).mpr (q.adj_snd hq.not_nil)
  have h2 : q.penultimate ∈ H.neighborFinset w :=
    (SimpleGraph.mem_neighborFinset H w q.penultimate).mpr (q.adj_penultimate hq.not_nil).symm
  have hne : q.snd ≠ q.penultimate := hq.snd_ne_penultimate
  have hsub : ({q.snd, q.penultimate} : Finset W) ⊆ H.neighborFinset w := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair hne, SimpleGraph.card_neighborFinset_eq_degree] at hcard
  exact hcard

private lemma degree_two_cycle_support_eq_univ {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hconn : H.Connected)
    (hdeg : ∀ w : W, H.degree w = 2) {v₀ : W} {p : H.Walk v₀ v₀} (hp : p.IsCycle) (w : W) :
    w ∈ p.support := by
  classical
  have hclosed : ∀ u x : W, u ∈ p.support → H.Adj u x → x ∈ p.support := by
    intro u x hu hux
    let q := p.rotate u hu
    have hq : q.IsCycle := hp.rotate hu
    have h1 : q.snd ∈ H.neighborFinset u :=
      (SimpleGraph.mem_neighborFinset H u q.snd).mpr (q.adj_snd hq.not_nil)
    have h2 : q.penultimate ∈ H.neighborFinset u :=
      (SimpleGraph.mem_neighborFinset H u q.penultimate).mpr (q.adj_penultimate hq.not_nil).symm
    have hsub : ({q.snd, q.penultimate} : Finset W) ⊆ H.neighborFinset u := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have heq : ({q.snd, q.penultimate} : Finset W) = H.neighborFinset u :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_pair hq.snd_ne_penultimate, SimpleGraph.card_neighborFinset_eq_degree,
          hdeg u])
    have hxmem : x ∈ ({q.snd, q.penultimate} : Finset W) := by
      rw [heq]; exact (SimpleGraph.mem_neighborFinset H u x).mpr hux
    have hrot_mem : ∀ z ∈ q.support, z ∈ p.support := fun z hz ↦ by
      rw [Walk.mem_support_rotate_iff] at hz; exact hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem
    rcases hxmem with rfl | rfl
    · exact hrot_mem _ (walk_snd_mem_support q)
    · exact hrot_mem _ (walk_penultimate_mem_support q hq.not_nil)
  obtain ⟨r⟩ := hconn v₀ w
  have hstep : ∀ {a b : W} (r : H.Walk a b), a ∈ p.support → b ∈ p.support := by
    intro a b r
    induction r with
    | nil => exact id
    | cons hadj _ ih => intro ha; exact ih (hclosed _ _ ha hadj)
  exact hstep r (Walk.start_mem_support p)

private lemma degree_two_cycle_eq_of_snd_eq {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hdeg : ∀ w : W, H.degree w = 2)
    {u : W} {q₁ q₂ : H.Walk u u} (h1 : q₁.IsCycle) (h2 : q₂.IsCycle)
    (hsnd : q₁.snd = q₂.snd) : q₁ = q₂ := by
  classical
  have hget : ∀ k : ℕ, k ≤ min q₁.length q₂.length → q₁.getVert k = q₂.getVert k := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      match k with
      | 0 => simp
      | 1 =>
        rw [walk_getVert_one, walk_getVert_one]
        exact hsnd
      | m + 2 =>
        have hm1 : m + 1 ≤ min q₁.length q₂.length := by omega
        have hm0 : m ≤ min q₁.length q₂.length := by omega
        have hprev0 : q₁.getVert m = q₂.getVert m := ih m (by omega) hm0
        have hprev1 : q₁.getVert (m + 1) = q₂.getVert (m + 1) := ih (m + 1) (by omega) hm1
        set b := q₁.getVert (m + 1)
        set a := q₁.getVert m
        have hadj_a : H.Adj b a := (q₁.adj_getVert_succ (by omega)).symm
        have hadj_1 : H.Adj b (q₁.getVert (m + 2)) := q₁.adj_getVert_succ (by omega)
        have hadj_2 : H.Adj b (q₂.getVert (m + 2)) := by
          rw [hprev1]; exact q₂.adj_getVert_succ (by omega)
        have hne_1 : q₁.getVert (m + 2) ≠ a := by
          intro heq
          have hinj := cycle_getVert_injective h1
          by_cases hlt : m + 2 < q₁.length
          · have heq' := hinj (a₁ := ⟨m + 2, hlt⟩) (a₂ := ⟨m, by omega⟩) heq
            have hval : m + 2 = m := congrArg Fin.val heq'
            omega
          · have hlen1 : m + 2 = q₁.length := by omega
            have h0 : q₁.getVert (m + 2) = q₁.getVert 0 := by
              rw [hlen1, Walk.getVert_length, Walk.getVert_zero]
            have heq' := hinj (a₁ := ⟨0, by have := h1.three_le_length; omega⟩)
              (a₂ := ⟨m, by omega⟩) (h0.symm.trans heq)
            have hm0' : 0 = m := congrArg Fin.val heq'
            have := h1.three_le_length; omega
        have hne_2 : q₂.getVert (m + 2) ≠ a := by
          intro heq
          rw [hprev0] at heq
          have hinj := cycle_getVert_injective h2
          by_cases hlt : m + 2 < q₂.length
          · have heq' := hinj (a₁ := ⟨m + 2, hlt⟩) (a₂ := ⟨m, by omega⟩) heq
            have hval : m + 2 = m := congrArg Fin.val heq'
            omega
          · have hlen2 : m + 2 = q₂.length := by omega
            have h0 : q₂.getVert (m + 2) = q₂.getVert 0 := by
              rw [hlen2, Walk.getVert_length, Walk.getVert_zero]
            have heq' := hinj (a₁ := ⟨0, by have := h2.three_le_length; omega⟩)
              (a₂ := ⟨m, by omega⟩) (h0.symm.trans heq)
            have hm0' : 0 = m := congrArg Fin.val heq'
            have := h2.three_le_length; omega
        have hcard : (H.neighborFinset b).card = 2 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg b]
        have hmem_a : a ∈ H.neighborFinset b := (SimpleGraph.mem_neighborFinset H b a).mpr hadj_a
        have hmem_1 : q₁.getVert (m + 2) ∈ H.neighborFinset b :=
          (SimpleGraph.mem_neighborFinset H b _).mpr hadj_1
        have hmem_2 : q₂.getVert (m + 2) ∈ H.neighborFinset b :=
          (SimpleGraph.mem_neighborFinset H b _).mpr hadj_2
        have hsub : ({a, q₁.getVert (m + 2)} : Finset W) ⊆ H.neighborFinset b := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have heq_set : ({a, q₁.getVert (m + 2)} : Finset W) = H.neighborFinset b :=
          Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne_1.symm, hcard])
        rw [← heq_set, Finset.mem_insert, Finset.mem_singleton] at hmem_2
        rcases hmem_2 with h2a | h21
        · exact absurd h2a hne_2
        · exact h21.symm
  have hlen_eq : q₁.length = q₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0 := hget q₁.length (by omega)
      rw [Walk.getVert_length] at h0
      have hinj := cycle_getVert_injective h2
      have heq' := hinj (a₁ := ⟨q₁.length, hlt⟩)
        (a₂ := ⟨0, by have := h2.three_le_length; omega⟩) (by simpa using h0.symm)
      have hval : q₁.length = 0 := congrArg Fin.val heq'
      have := h1.three_le_length; omega
    · have h0 := hget q₂.length (by omega)
      rw [Walk.getVert_length] at h0
      have hinj := cycle_getVert_injective h1
      have heq' := hinj (a₁ := ⟨q₂.length, hgt⟩)
        (a₂ := ⟨0, by have := h1.three_le_length; omega⟩) (by simpa using h0)
      have hval : q₂.length = 0 := congrArg Fin.val heq'
      have := h2.three_le_length; omega
  exact Walk.ext_support <|
    List.ext_getElem (by simp [Walk.length_support, hlen_eq]) fun i hi1 hi2 ↦ by
    rw [← Walk.getVert_eq_support_getElem q₁ (by rw [Walk.length_support] at hi1; omega),
      ← Walk.getVert_eq_support_getElem q₂ (by rw [Walk.length_support] at hi2; omega)]
    exact hget i (by rw [Walk.length_support] at hi1; omega)

private lemma unicyclic_pendant_sub {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH : H.IsUnicyclic)
    {x : W} (hx : H.IsPendant x) :
    (H.induce {w : W | w ≠ x}).IsUnicyclic := by
  let S : Set W := {w : W | w ≠ x}
  let H' : SimpleGraph S := H.induce S
  obtain ⟨y, hxy, hyuniq⟩ := hx.existsUnique_adj
  have hy_ne : y ≠ x := (H.ne_of_adj hxy).symm
  have hconn' : H'.Connected := by
    have _ : Nonempty S := ⟨⟨y, hy_ne⟩⟩
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨w⟩ := hH.1 u.1 v.1
    let p := w.toPath
    have hxnot : x ∉ p.1.support := by
      intro hxmem
      have hpos : x ≠ u.1 ∧ x ≠ v.1 := ⟨u.2.symm, v.2.symm⟩
      have hsplit := p.1.take_spec hxmem
      let p1 := p.1.takeUntil x hxmem
      let p2 := p.1.dropUntil x hxmem
      have hp1_not : ¬ p1.Nil := fun hn ↦ hpos.1 (Walk.Nil.eq hn).symm
      have hp2_not : ¬ p2.Nil := fun hn ↦ hpos.2 (Walk.Nil.eq hn)
      have ha1 : H.Adj x p1.penultimate := (Walk.adj_penultimate hp1_not).symm
      have ha2 : H.Adj x p2.snd := Walk.adj_snd hp2_not
      have heq_y : p1.penultimate = p2.snd := (hyuniq _ ha1).trans (hyuniq _ ha2).symm
      have hnodup : p.1.support.Nodup := p.2.support_nodup
      rw [← hsplit, Walk.support_append] at hnodup
      have hmem1 : p1.penultimate ∈ p1.support := walk_penultimate_mem_support p1 hp1_not
      have hmem2 : p2.snd ∈ p2.support.tail := walk_snd_mem_support_tail p2 hp2_not
      have hdisj := List.nodup_append.mp hnodup
      exact hdisj.2.2 _ hmem1 _ (heq_y ▸ hmem2) rfl
    exact ⟨p.1.induce S (fun z hz hzx ↦ hxnot (hzx ▸ hz))⟩
  refine ⟨hconn', ?_⟩
  have hcardW : Fintype.card S + 1 = Fintype.card W := card_subtype_ne_add_one x
  have hedge : H'.edgeFinset.card + 1 = H.edgeFinset.card := by
    let ex : Sym2 W := s(x, y)
    have hex_mem : ex ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hxy
    rw [← Finset.card_erase_add_one hex_mem]
    congr 1
    refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        change s(u.1, v.1) ∈ H.edgeFinset.erase ex
        simp only [Finset.mem_erase, SimpleGraph.mem_edgeFinset]
        refine ⟨fun heq ↦ ?_, he⟩
        have hxmem : x ∈ s(u.1, v.1) := heq ▸ Sym2.mem_mk_left x y
        rw [Sym2.mem_iff] at hxmem
        rcases hxmem with h1 | h2
        · exact u.2 h1.symm
        · exact v.2 h2.symm
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective Subtype.val_injective heq
    · intro e he
      rw [Finset.mem_erase, SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        have hax : a ≠ x := fun hax ↦ by
          subst hax
          have hby : b = y := hyuniq b he.2
          exact he.1 (by simp [ex, hby])
        have hbx : b ≠ x := fun hbx ↦ by
          subst hbx
          have hay : a = y := hyuniq a he.2.symm
          exact he.1 (by simp [ex, hay, Sym2.eq_swap])
        exact ⟨s(⟨a, hax⟩, ⟨b, hbx⟩), SimpleGraph.mem_edgeFinset.mpr he.2, rfl⟩
  have hHcard := hH.2
  change H'.edgeFinset.card = Fintype.card S
  omega

private lemma unicyclic_inductive_core [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {S : Matrix V X.underlyingGraph.edgeFinset ℂ} (hS : IsIncidenceS X S)
    {Tmat : Matrix V X.underlyingGraph.edgeFinset ℂ} (hTmat : IsIncidenceT X Tmat) :
    ∀ n : ℕ, ∀ {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n → H.IsUnicyclic →
      ∀ (ι : H →g X.underlyingGraph), Function.Injective ι →
        (∀ ⦃u₁ u₂ : W⦄ (p₁ : H.Walk u₁ u₁) (p₂ : H.Walk u₂ u₂),
          p₁.IsCycle → p₂.IsCycle →
            walkPhiClass X (p₁.map ι) = walkPhiClass X (p₂.map ι) ∧
            walkPsiClass X (p₁.map ι) = walkPsiClass X (p₂.map ι)) ∧
        (∀ {u : W} (p : H.Walk u u), p.IsCycle →
          ∀ (eV : Fin n ≃ W) (eE : Fin n ≃ H.edgeFinset),
            ‖(Matrix.of fun i j : Fin n ↦ S (ι (eV i)) (mapEdgeFinset X ι (eE j))).det‖ =
              phiWeight (walkPhiClass X (p.map ι)) ∧
            ‖(Matrix.of fun i j : Fin n ↦ Tmat (ι (eV i)) (mapEdgeFinset X ι (eE j))).det‖ =
              psiWeight (walkPsiClass X (p.map ι))) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ H _ hcardW hH ι hι
    classical
    have h3 : 3 ≤ Fintype.card W := SimpleGraph.three_le_card_of_not_isAcyclic hH.not_isAcyclic
    by_cases hpend : ∃ x : W, H.IsPendant x
    · obtain ⟨x, hx⟩ := hpend
      let Sset : Set W := {w : W | w ≠ x}
      let H' : SimpleGraph Sset := H.induce Sset
      have hH' : H'.IsUnicyclic := unicyclic_pendant_sub hH hx
      have hcard' : Fintype.card Sset + 1 = n := by
        rw [← hcardW]
        exact card_subtype_ne_add_one x
      let ι' : H' →g X.underlyingGraph :=
        ⟨fun w ↦ ι w.1, fun h ↦ ι.map_rel h⟩
      have hι' : Function.Injective ι' := hι.comp Subtype.val_injective
      obtain ⟨huniq', hdet'⟩ := ih (Fintype.card Sset) (by omega) H' rfl hH' ι' hι'
      have liftCycle : ∀ {u : W} (p : H.Walk u u), p.IsCycle →
          ∃ (hu : u ≠ x) (p' : H'.Walk ⟨u, hu⟩ ⟨u, hu⟩),
            p'.IsCycle ∧ p'.map ι' = p.map ι := by
        intro u p hp
        have hxnot : x ∉ p.support := fun hxmem ↦ by
          have h2 := two_le_degree_of_mem_cycle hp hxmem
          have h1 : H.degree x = 1 := hx
          omega
        have hu : u ≠ x := fun hux ↦ hxnot (hux ▸ Walk.start_mem_support p)
        refine ⟨hu, p.induce Sset (fun z hz hzx ↦ hxnot (hzx ▸ hz)), ?_, ?_⟩
        · exact isCycle_induce Sset p hp _
        · apply Walk.ext_support
          simp [ι', Walk.support_map, Walk.support_induce]
      refine ⟨fun u₁ u₂ p₁ p₂ hp₁ hp₂ ↦ ?_, fun {u} p hp eV eE ↦ ?_⟩
      · obtain ⟨_, p₁', hp₁', hmap₁⟩ := liftCycle p₁ hp₁
        obtain ⟨_, p₂', hp₂', hmap₂⟩ := liftCycle p₂ hp₂
        rw [← hmap₁, ← hmap₂]
        exact huniq' p₁' p₂' hp₁' hp₂'
      · obtain ⟨y, hxy, hyuniq⟩ := hx.existsUnique_adj
        let ex : H.edgeFinset := ⟨s(x, y), SimpleGraph.mem_edgeFinset.mpr hxy⟩
        let r₀ : Fin n := eV.symm x
        let c₀ : Fin n := eE.symm ex
        have hmap_ex : ∀ c : Fin n, c ≠ c₀ → ι (eV r₀) ∉ (mapEdgeFinset X ι (eE c)).1 := by
          intro c hc hmem
          rw [mapEdgeFinset_val, Sym2.mem_map] at hmem
          simp only [r₀, Equiv.apply_symm_apply] at hmem
          obtain ⟨z, hz, hzx⟩ := hmem
          have hzx' : z = x := hι hzx
          rw [hzx'] at hz
          rcases eE_eq : eE c with ⟨eVal, heMem⟩
          rw [eE_eq] at hz
          induction eVal using Sym2.ind with
          | _ a b =>
            have hadj : H.Adj a b := SimpleGraph.mem_edgeFinset.mp heMem
            rw [Sym2.mem_iff] at hz
            have he_eq : s(a, b) = s(x, y) := by
              rcases hz with rfl | rfl
              · rw [hyuniq b hadj]
              · rw [hyuniq a hadj.symm, Sym2.eq_swap]
            exact hc (eE.injective (by simp [c₀, eE_eq, ex, he_eq]))
        let eV_sub : {a : Fin n // a ≠ r₀} ≃ Sset :=
          { toFun := fun a ↦ ⟨eV a.1, fun h ↦ a.2 (eV.injective (by simpa [r₀] using h))⟩
            invFun := fun w ↦ ⟨eV.symm w.1, fun h ↦ w.2 (by simpa [r₀] using congrArg eV h)⟩
            left_inv := fun a ↦ Subtype.ext (eV.symm_apply_apply a.1)
            right_inv := fun w ↦ Subtype.ext (eV.apply_symm_apply w.1) }
        let embE : H'.edgeFinset ↪ {e : H.edgeFinset // e ≠ ex} :=
          { toFun := fun e ↦ ⟨⟨Sym2.map Subtype.val e.1, SimpleGraph.mem_edgeFinset.mpr <| by
              rcases e with ⟨eVal, heMem⟩
              induction eVal using Sym2.ind with
              | _ a b =>
                have hadj : H'.Adj a b := SimpleGraph.mem_edgeFinset.mp heMem
                exact hadj⟩, by
              intro heq
              rcases e with ⟨eVal, heMem⟩
              induction eVal using Sym2.ind with
              | _ a b =>
                have hval : s(a.1, b.1) = s(x, y) := congrArg Subtype.val heq
                have hxmem : x ∈ s(a.1, b.1) := hval ▸ Sym2.mem_mk_left x y
                rw [Sym2.mem_iff] at hxmem
                rcases hxmem with h1 | h2
                · exact a.2 h1.symm
                · exact b.2 h2.symm⟩
            inj' := fun e₁ e₂ heq ↦ Subtype.ext <| Sym2.map.injective Subtype.val_injective
              (congrArg (fun z : {e : H.edgeFinset // e ≠ ex} ↦ z.1.1) heq) }
        have hbijE : Function.Bijective embE :=
          (Fintype.bijective_iff_injective_and_card embE).mpr ⟨embE.injective, by
            have h1 := hH.2
            have h2 := hH'.2
            have h3' := card_subtype_ne_add_one ex
            rw [Fintype.card_coe] at h3' ⊢
            omega⟩
        let eE_sub : {a : Fin n // a ≠ c₀} ≃ H'.edgeFinset :=
          ({ toFun := fun a ↦ ⟨eE a.1, fun h ↦ a.2 (eE.injective (by simpa [c₀] using h))⟩
             invFun := fun e ↦ ⟨eE.symm e.1, fun h ↦ e.2 (by simpa [c₀] using congrArg eE h)⟩
             left_inv := fun a ↦ Subtype.ext (eE.symm_apply_apply a.1)
             right_inv := fun e ↦ Subtype.ext (eE.apply_symm_apply e.1) } :
            {a : Fin n // a ≠ c₀} ≃ {e : H.edgeFinset // e ≠ ex}).trans
            (Equiv.ofBijective embE hbijE).symm
        let eRC : {a : Fin n // a ≠ r₀} ≃ {a : Fin n // a ≠ c₀} :=
          Fintype.equivOfCardEq (by
            have h1 := card_subtype_ne_add_one r₀
            have h2 := card_subtype_ne_add_one c₀
            omega)
        let eFin : Fin (Fintype.card Sset) ≃ {a : Fin n // a ≠ r₀} :=
          (Fintype.equivFin Sset).symm.trans eV_sub.symm
        let eV' : Fin (Fintype.card Sset) ≃ Sset := eFin.trans eV_sub
        let eE' : Fin (Fintype.card Sset) ≃ H'.edgeFinset := (eFin.trans eRC).trans eE_sub
        have hmap_eE' : ∀ j : Fin (Fintype.card Sset),
            mapEdgeFinset X ι (eE (eRC (eFin j)).1) = mapEdgeFinset X ι' (eE' j) := fun j ↦ by
          apply Subtype.ext
          rw [mapEdgeFinset_val, mapEdgeFinset_val]
          have h1 : embE (eE' j) =
              ⟨eE (eRC (eFin j)).1,
                fun h ↦ (eRC (eFin j)).2 (eE.injective (by simpa [c₀] using h))⟩ :=
            (Equiv.ofBijective embE hbijE).apply_symm_apply _
          have h2 : (eE (eRC (eFin j)).1).1 = Sym2.map Subtype.val (eE' j).1 :=
            (congrArg (fun z : {e : H.edgeFinset // e ≠ ex} ↦ z.1.1) h1).symm
          rw [h2, Sym2.map_map]; rfl
        obtain ⟨_, p', hp', hmap_p⟩ := liftCycle p hp
        obtain ⟨hS', hT'⟩ := hdet' p' hp' eV' eE'
        rw [hmap_p] at hS' hT'
        constructor
        · rw [norm_det_of_unique_nonzero_in_row _ r₀ c₀
            (fun c hc ↦ hS.eq_zero_of_notMem (hmap_ex c hc)) eRC]
          have h1 : ‖S (ι (eV r₀)) (mapEdgeFinset X ι (eE c₀))‖ = 1 := by
            apply hS.norm_eq_one
            rw [mapEdgeFinset_val]
            simp only [r₀, c₀, Equiv.apply_symm_apply, ex]
            exact Sym2.mem_map.mpr ⟨x, Sym2.mem_mk_left x y, rfl⟩
          rw [Matrix.of_apply, h1, one_mul, ← hS']
          congr 1
          rw [← Matrix.det_submatrix_equiv_self eFin]
          congr 1
          ext i j
          simp [eV', eV_sub, ι', hmap_eE']
        · rw [norm_det_of_unique_nonzero_in_row _ r₀ c₀
            (fun c hc ↦ hTmat.eq_zero_of_notMem (hmap_ex c hc)) eRC]
          have h1 : ‖Tmat (ι (eV r₀)) (mapEdgeFinset X ι (eE c₀))‖ = 1 := by
            apply hTmat.norm_eq_one
            rw [mapEdgeFinset_val]
            simp only [r₀, c₀, Equiv.apply_symm_apply, ex]
            exact Sym2.mem_map.mpr ⟨x, Sym2.mem_mk_left x y, rfl⟩
          rw [Matrix.of_apply, h1, one_mul, ← hT']
          congr 1
          rw [← Matrix.det_submatrix_equiv_self eFin]
          congr 1
          ext i j
          simp [eV', eV_sub, ι', hmap_eE']
    · push Not at hpend
      have hdeg_ge : ∀ w : W, 2 ≤ H.degree w := fun w ↦ by
        have hpos : 0 < H.degree w := by
          obtain ⟨w', hw'⟩ : ∃ w' : W, w' ≠ w :=
            Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card W) w
          obtain ⟨r⟩ := hH.1 w w'
          cases r with
          | nil => exact absurd rfl hw'
          | cons hadj _ =>
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨_, (SimpleGraph.mem_neighborFinset H w _).mpr hadj⟩
        have hne1 : H.degree w ≠ 1 := hpend w
        omega
      have hdeg2 : ∀ w : W, H.degree w = 2 := by
        have hsum : ∑ w : W, H.degree w = ∑ _w : W, 2 := by
          rw [SimpleGraph.sum_degrees_eq_twice_card_edges, hH.2, Finset.sum_const,
            Finset.card_univ, smul_eq_mul, mul_comm]
        have hall := (Finset.sum_eq_sum_iff_of_le (fun w _ ↦ hdeg_ge w)).mp hsum.symm
        exact fun w ↦ (hall w (Finset.mem_univ w)).symm
      refine ⟨fun u₁ u₂ p₁ p₂ hp₁ hp₂ ↦ ?_, fun {u} p hp eV eE ↦ ?_⟩
      · have hu₂ : u₂ ∈ p₁.support := degree_two_cycle_support_eq_univ hH.1 hdeg2 hp₁ u₂
        let p₁' := p₁.rotate u₂ hu₂
        have hp₁' : p₁'.IsCycle := hp₁.rotate hu₂
        have hrot_counts :
            walkForwardCount X (p₁'.map ι) = walkForwardCount X (p₁.map ι) ∧
            walkBackwardCount X (p₁'.map ι) = walkBackwardCount X (p₁.map ι) ∧
            walkDigonCount X (p₁'.map ι) = walkDigonCount X (p₁.map ι) := by
          have hspec := p₁.take_spec hu₂
          have hmap_spec : p₁.map ι =
              ((p₁.takeUntil u₂ hu₂).map ι).append ((p₁.dropUntil u₂ hu₂).map ι) := by
            rw [← Walk.map_append, hspec]
          have hmap_rot : p₁'.map ι =
              ((p₁.dropUntil u₂ hu₂).map ι).append ((p₁.takeUntil u₂ hu₂).map ι) := by
            unfold p₁' Walk.rotate
            rw [Walk.map_append]
          refine ⟨?_, ?_, ?_⟩
          · rw [hmap_rot, hmap_spec, walkForwardCount_append, walkForwardCount_append,
              Nat.add_comm]
          · rw [hmap_rot, hmap_spec, walkBackwardCount_append, walkBackwardCount_append,
              Nat.add_comm]
          · rw [hmap_rot, hmap_spec, walkDigonCount_append, walkDigonCount_append, Nat.add_comm]
        have hrot_phi : walkPhiClass X (p₁'.map ι) = walkPhiClass X (p₁.map ι) := by
          rw [walkPhiClass_def, walkPhiClass_def, hrot_counts.1, hrot_counts.2.1]
        have hrot_psi : walkPsiClass X (p₁'.map ι) = walkPsiClass X (p₁.map ι) := by
          rw [walkPsiClass_def, walkPsiClass_def, hrot_counts.1, hrot_counts.2.1, hrot_counts.2.2]
        have hsub : ({p₁'.snd, p₁'.penultimate} : Finset W) ⊆ H.neighborFinset u₂ := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (SimpleGraph.mem_neighborFinset H u₂ _).mpr (p₁'.adj_snd hp₁'.not_nil)
          · exact (SimpleGraph.mem_neighborFinset H u₂ _).mpr
              (p₁'.adj_penultimate hp₁'.not_nil).symm
        have hnbr : ({p₁'.snd, p₁'.penultimate} : Finset W) = H.neighborFinset u₂ :=
          Finset.eq_of_subset_of_card_le hsub (by
            rw [Finset.card_pair hp₁'.snd_ne_penultimate, SimpleGraph.card_neighborFinset_eq_degree,
              hdeg2 u₂])
        have hp₂_snd : p₂.snd ∈ ({p₁'.snd, p₁'.penultimate} : Finset W) := by
          rw [hnbr]
          exact (SimpleGraph.mem_neighborFinset H u₂ _).mpr (p₂.adj_snd hp₂.not_nil)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp₂_snd
        rcases hp₂_snd with hsnd | hpen
        · have heq : p₁' = p₂ := degree_two_cycle_eq_of_snd_eq hdeg2 hp₁' hp₂ hsnd.symm
          rw [← hrot_phi, ← hrot_psi, heq]
          exact ⟨rfl, rfl⟩
        · have hrev_snd : p₁'.reverse.snd = p₂.snd := by
            rw [Walk.snd_reverse, hpen]
          have heq : p₁'.reverse = p₂ :=
            degree_two_cycle_eq_of_snd_eq hdeg2 hp₁'.reverse hp₂ hrev_snd
          rw [← hrot_phi, ← hrot_psi, ← heq, walk_map_reverse, walkPhiClass_reverse,
            walkPsiClass_reverse]
          exact ⟨rfl, rfl⟩
      · have h3p : 3 ≤ p.length := hp.three_le_length
        have hbijV : Function.Bijective (fun i : Fin p.length ↦ p.getVert i.1) := by
          refine ⟨cycle_getVert_injective hp, fun w ↦ ?_⟩
          have hw : w ∈ p.support := degree_two_cycle_support_eq_univ hH.1 hdeg2 hp w
          obtain ⟨k, hk_lt, hkw⟩ := List.mem_iff_getElem.mp hw
          rw [Walk.length_support] at hk_lt
          have hgw : p.getVert k = w := by
            rw [Walk.getVert_eq_support_getElem p (by omega)]; exact hkw
          by_cases hlt : k < p.length
          · exact ⟨⟨k, hlt⟩, hgw⟩
          · have hk_eq : k = p.length := by omega
            refine ⟨⟨0, by omega⟩, ?_⟩
            dsimp only
            rw [Walk.getVert_zero, ← Walk.getVert_length p, ← hk_eq, hgw]
        let eV_cyc : Fin p.length ≃ W := Equiv.ofBijective _ hbijV
        have hcard_len : p.length = Fintype.card W := by
          simpa using Fintype.card_congr eV_cyc
        let edgeMap : Fin p.length → H.edgeFinset := fun j ↦
          ⟨s(p.getVert j.1, p.getVert (finRotate p.length j).1),
            SimpleGraph.mem_edgeFinset.mpr <| by
              rw [cycle_getVert_finRotate]; exact p.adj_getVert_succ j.2⟩
        have hedge_inj : Function.Injective edgeMap := by
          intro j₁ j₂ heq
          have hval : s(p.getVert j₁.1, p.getVert (finRotate p.length j₁).1) =
              s(p.getVert j₂.1, p.getVert (finRotate p.length j₂).1) := congrArg Subtype.val heq
          rw [Sym2.eq_iff] at hval
          have hinj := cycle_getVert_injective hp
          rcases hval with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact hinj h1
          · exfalso
            have hj1 : j₁ = finRotate p.length j₂ := hinj h1
            have hj2 : finRotate p.length j₁ = j₂ := hinj h2
            have hrot2 : (finRotate p.length)^[2] j₂ = j₂ := by
              change finRotate p.length (finRotate p.length j₂) = j₂
              rw [← hj1, hj2]
            have hval2 := congrArg Fin.val hrot2
            rw [finRotate_iterate_val] at hval2
            have hj2_lt := j₂.2
            by_cases hlt2 : j₂.1 + 2 < p.length
            · rw [Nat.mod_eq_of_lt hlt2] at hval2; omega
            · have hmod : (j₂.1 + 2) % p.length = j₂.1 + 2 - p.length := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hmod] at hval2; omega
        let eE_cyc : Fin p.length ≃ H.edgeFinset :=
          Equiv.ofBijective edgeMap <|
            (Fintype.bijective_iff_injective_and_card _).mpr ⟨hedge_inj, by
              rw [Fintype.card_fin, Fintype.card_coe, hH.2, hcard_len]⟩
        let eRow : Fin p.length ≃ Fin n := eV_cyc.trans eV.symm
        let eCol : Fin p.length ≃ Fin n := eE_cyc.trans eE.symm
        let σ : Equiv.Perm (Fin p.length) := eCol.trans eRow.symm
        have hmap_cyc : (p.map ι).IsCycle := hp.map hι
        have hlen_map : (p.map ι).length = p.length := Walk.length_map ι p
        have hnorm_reindex : ∀ (A : Matrix (Fin n) (Fin n) ℂ),
            ‖A.det‖ = ‖(A.submatrix eRow eCol).det‖ := fun A ↦ by
          have h1 : A.submatrix eRow eCol = (A.submatrix eRow eRow).submatrix id σ := by
            ext i j; simp [σ]
          rw [h1, Matrix.det_permute', Matrix.det_submatrix_equiv_self]
          have hsign : ‖(Equiv.Perm.sign σ : ℂ)‖ = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
          rw [norm_mul, hsign, one_mul]
        have hget_map : ∀ i : Fin p.length,
            ι (eV (eRow i)) = (p.map ι).getVert (Fin.cast hlen_map.symm i).1 := fun i ↦ by
          simp [eRow, eV_cyc, Walk.getVert_map]
        have hedge_map : ∀ j : Fin p.length,
            mapEdgeFinset X ι (eE (eCol j)) = cycleEdge X (p.map ι) (Fin.cast hlen_map.symm j) :=
          fun j ↦ by
            apply Subtype.ext
            rw [mapEdgeFinset_val, cycleEdge_val]
            have hcol : eE (eCol j) = edgeMap j := by
              simp [eCol, eE_cyc]
            rw [hcol]
            change s(ι (p.getVert j.1), ι (p.getVert (finRotate p.length j).1)) =
              s((p.map ι).getVert (Fin.cast hlen_map.symm j).1,
                (p.map ι).getVert (finRotate (p.map ι).length (Fin.cast hlen_map.symm j)).1)
            congr 1
            · rw [Walk.getVert_map]; rfl
            · rw [Walk.getVert_map]
              congr 1
              rw [finRotate_val, finRotate_val]
              simp [hlen_map]
        let fcast : Fin p.length ≃ Fin (p.map ι).length := finCongr hlen_map.symm
        constructor
        · rw [hnorm_reindex]
          have hsub :
              (Matrix.of fun i j : Fin n ↦
                S (ι (eV i)) (mapEdgeFinset X ι (eE j))).submatrix eRow eCol =
              (Matrix.of fun i j : Fin (p.map ι).length ↦
                S ((p.map ι).getVert i.1) (cycleEdge X (p.map ι) j)).submatrix fcast fcast := by
            ext i j
            simp [fcast, hget_map, hedge_map]
          rw [hsub, Matrix.det_submatrix_equiv_self]
          exact norm_det_isIncidenceS_cycle X hS (p.map ι) hmap_cyc
        · rw [hnorm_reindex]
          have hsub :
              (Matrix.of fun i j : Fin n ↦
                Tmat (ι (eV i)) (mapEdgeFinset X ι (eE j))).submatrix eRow eCol =
              (Matrix.of fun i j : Fin (p.map ι).length ↦
                Tmat ((p.map ι).getVert i.1) (cycleEdge X (p.map ι) j)).submatrix fcast fcast := by
            ext i j
            simp [fcast, hget_map, hedge_map]
          rw [hsub, Matrix.det_submatrix_equiv_self]
          exact norm_det_isIncidenceT_cycle X hTmat (p.map ι) hmap_cyc

/-- **Cycle-class uniqueness on finite unicyclic graphs**: every two cycles in a finite unicyclic
graph embedded injectively in `X` share the same `Φ`-class and `Ψ`-class. -/
theorem unicyclic_cycle_class_unique [Finite V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hH : H.IsUnicyclic) (ι : H →g X.underlyingGraph) (hι : Function.Injective ι)
    {u₁ u₂ : W} (p₁ : H.Walk u₁ u₁) (p₂ : H.Walk u₂ u₂) (hp₁ : p₁.IsCycle) (hp₂ : p₂.IsCycle) :
    walkPhiClass X (p₁.map ι) = walkPhiClass X (p₂.map ι) ∧
    walkPsiClass X (p₁.map ι) = walkPsiClass X (p₂.map ι) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨o⟩ := DigonOrientation.nonempty X
  exact (unicyclic_inductive_core X (isIncidenceS_incidenceS X o) (isIncidenceT_incidenceT X)
    (Fintype.card W) H rfl hH ι hι).1 p₁ p₂ hp₁ hp₂

/-- **Unicyclic incidence determinant for `S(M_G)`** (used in Lemma 2.5): for any finite unicyclic
graph `H` embedded injectively in `X` via `ι`, any `S` satisfying `IsIncidenceS X S`, any cycle
`p` of `H`, and any row/column index bijections `eV`, `eE`,
`‖det S(H)‖ = phiWeight (walkPhiClass X (p.map ι))`. -/
theorem norm_det_isIncidenceS_unicyclic [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {S : Matrix V X.underlyingGraph.edgeFinset ℂ} (hS : IsIncidenceS X S)
    {W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hH : H.IsUnicyclic) (ι : H →g X.underlyingGraph) (hι : Function.Injective ι)
    {u : W} (p : H.Walk u u) (hp : p.IsCycle)
    {α : Type*} [Fintype α] [DecidableEq α] (eV : α ≃ W) (eE : α ≃ H.edgeFinset) :
    ‖(Matrix.of fun i j : α ↦ S (ι (eV i)) (mapEdgeFinset X ι (eE j))).det‖ =
      phiWeight (walkPhiClass X (p.map ι)) := by
  classical
  let eFin : Fin (Fintype.card W) ≃ α := (Fintype.equivFin W).symm.trans eV.symm
  have h1 := ((unicyclic_inductive_core X hS (isIncidenceT_incidenceT X)
    (Fintype.card W) H rfl hH ι hι).2 p hp (eFin.trans eV) (eFin.trans eE)).1
  rw [← h1]
  congr 1
  rw [← Matrix.det_submatrix_equiv_self eFin]
  congr 1

/-- **Unicyclic quasi-incidence determinant for `T(M_G)`** (used in Lemma 2.6): for any finite
unicyclic graph `H` embedded injectively in `X` via `ι`, any `Tmat` satisfying
`IsIncidenceT X Tmat`, any cycle `p` of `H`, and any row/column index bijections `eV`, `eE`,
`‖det T(H)‖ = psiWeight (walkPsiClass X (p.map ι))`. -/
theorem norm_det_isIncidenceT_unicyclic [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {Tmat : Matrix V X.underlyingGraph.edgeFinset ℂ} (hTmat : IsIncidenceT X Tmat)
    {W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hH : H.IsUnicyclic) (ι : H →g X.underlyingGraph) (hι : Function.Injective ι)
    {u : W} (p : H.Walk u u) (hp : p.IsCycle)
    {α : Type*} [Fintype α] [DecidableEq α] (eV : α ≃ W) (eE : α ≃ H.edgeFinset) :
    ‖(Matrix.of fun i j : α ↦ Tmat (ι (eV i)) (mapEdgeFinset X ι (eE j))).det‖ =
      psiWeight (walkPsiClass X (p.map ι)) := by
  classical
  obtain ⟨o⟩ := DigonOrientation.nonempty X
  let eFin : Fin (Fintype.card W) ≃ α := (Fintype.equivFin W).symm.trans eV.symm
  have h1 := ((unicyclic_inductive_core X (isIncidenceS_incidenceS X o) hTmat
    (Fintype.card W) H rfl hH ι hι).2 p hp (eFin.trans eV) (eFin.trans eE)).2
  rw [← h1]
  congr 1
  rw [← Matrix.det_submatrix_equiv_self eFin]
  congr 1

end Unicyclic

end Papers.arxiv_2207_07214
