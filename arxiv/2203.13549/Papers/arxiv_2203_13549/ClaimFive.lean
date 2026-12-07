module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikolai Karol, "An existence criterion for a cycle such that the vertex set beyond this cycle is
independent", arXiv:2203.13549 (v3), https://arxiv.org/abs/2203.13549. Original paper copyright (c)
2020 Nikolai Karol, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2203_13549.Defs
import Papers.arxiv_2203_13549.CaseTwoClaims
import Papers.arxiv_2203_13549.WalkSurgery

/-!
# Hamiltonian Paths Between Cross-Cycle Endpoints on the Complementing Cycle

This module formalizes the Hamiltonian-path construction on the complementing cycle `H` in Case 2
of Nikolai Karol's proof of the degree criterion for a cycle with independent complement
(`arXiv:2203.13549v3`, `publicationeng21.11.tex`, lines 506–595).
Given a maximum-length cycle–path decomposition `(c, h)` in which `G.induce {v | v ∈ h.support}`
has a spanning cycle `ch`, choosing distinct vertices `p, q` on `ch` at minimum forward cyclic
distance among pairs having distinct neighbors on `c` yields a Hamiltonian path `H₀` of
`h.support` from `p` to `q`.

## Main declarations

- `Papers.arxiv_2203_13549.claimFive`: for an ordered pair `(fH i, fH j)` of distinct vertices on a
  cyclic parametrization `fH` of `ch` minimizing forward cyclic distance among pairs with distinct
  neighbors on `c`, there exists a path `H₀ : G.Walk (fH i) (fH j)` whose vertex support equals
  `h.support`.
- `Papers.arxiv_2203_13549.exists_cross_hamiltonian_path_of_caseTwo`: in a 2-vertex-connected graph
  under the same cycle–path hypotheses, extracts distinct vertices `p, q` in `h.support`, distinct
  neighbors `p₀, q₀` in `c.support`, and a path `H₀ : G.Walk p q` covering `h.support`.

## Source correspondence

- Cross-edge pair selection and distance-minimality setup (`publicationeng21.11.tex`,
  lines 506–520): `Papers.arxiv_2203_13549.exists_cross_hamiltonian_path_of_caseTwo`
- Claim 5 (`publicationeng21.11.tex`, lines 521–595): `Papers.arxiv_2203_13549.claimFive`
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2203_13549

/-! ### Modular arithmetic, walk, and induced-degree helpers -/

private lemma mod_eq_or_add_eq {r x : ℕ} (hx : x < 2 * r) : x % r = x ∨ x % r + r = x := by
  by_cases h : x < r
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · right
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private lemma add_mod_eq_iff {r a b c : ℕ} (hb : b < r) (hc : c < r) :
    (a + b) % r = (a + c) % r ↔ b = c := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h' : (a % r + b) % r = (a % r + c) % r := by simpa [Nat.add_mod] using h
  have ha : a % r < r := Nat.mod_lt a (by omega)
  rcases mod_eq_or_add_eq (r := r) (x := a % r + b) (by omega) with h1 | h1 <;>
    rcases mod_eq_or_add_eq (r := r) (x := a % r + c) (by omega) with h2 | h2 <;> omega

private lemma cycDist_props {r : ℕ} {i j : Fin r} (hij : i ≠ j) :
    let d := (j.val + r - i.val) % r
    1 ≤ d ∧ d < r ∧ (i.val + d) % r = j.val ∧ (j.val + (r - d)) % r = i.val := by
  have hi := i.isLt
  have hj := j.isLt
  have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
  dsimp only
  by_cases hlt : i.val < j.val
  · have hd : (j.val + r - i.val) % r = j.val - i.val := by
      rw [show j.val + r - i.val = (j.val - i.val) + r by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hd]
    exact ⟨by omega, by omega,
      by rw [show i.val + (j.val - i.val) = j.val by omega, Nat.mod_eq_of_lt hj],
      by rw [show j.val + (r - (j.val - i.val)) = i.val + r by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi]⟩
  · have hd : (j.val + r - i.val) % r = j.val + r - i.val := Nat.mod_eq_of_lt (by omega)
    rw [hd]
    exact ⟨by omega, by omega,
      by rw [show i.val + (j.val + r - i.val) = j.val + r by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj],
      by rw [show j.val + (r - (j.val + r - i.val)) = i.val by omega, Nat.mod_eq_of_lt hi]⟩

private lemma mem_support_of_length_eq_one {V : Type*} {G : SimpleGraph V} {x y v : V}
    (p : G.Walk x y) (hlen : p.length = 1) (hv : v ∈ p.support) : v = x ∨ v = y := by
  cases p with
  | nil => simp at hlen
  | cons _ q =>
    cases q with
    | nil => simpa using hv
    | cons _ _ => simp at hlen

private lemma ncard_range_neighbors_eq_filter_card {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {f : Fin k → V} (hf : Function.Injective f)
    {P : V → Prop} (hsupp : ∀ v, P v ↔ v ∈ Set.range f) (x : V) :
    {t : V | P t ∧ G.Adj x t}.ncard =
      (Finset.univ.filter fun i : Fin k ↦ G.Adj x (f i)).card := by
  classical
  have hset : ({t : V | P t ∧ G.Adj x t} : Set V) =
      f '' ↑(Finset.univ.filter fun i : Fin k ↦ G.Adj x (f i)) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, hsupp t, Set.mem_range]
    exact ⟨fun ⟨⟨i, hi⟩, hadj⟩ ↦ ⟨i, hi ▸ hadj, hi⟩, fun ⟨i, hadj, hi⟩ ↦ ⟨⟨i, hi⟩, hi ▸ hadj⟩⟩
  rw [hset, Set.ncard_image_of_injective _ hf, Set.ncard_coe_finset]

private lemma induce_degree_eq_ncard {V : Type*} {G : SimpleGraph V}
    (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj] (x : S) :
    (G.induce S).degree x = {y : V | y ∈ S ∧ G.Adj x.val y}.ncard := by
  classical
  rw [← card_neighborFinset_eq_degree]
  have hset : ({y : V | y ∈ S ∧ G.Adj x.val y} : Set V) =
      Subtype.val '' (((G.induce S).neighborFinset x : Finset S) : Set S) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, mem_neighborFinset, induce_adj]
    exact ⟨fun ⟨hy, hadj⟩ ↦ ⟨⟨y, hy⟩, hadj, rfl⟩,
      fun ⟨⟨z, hz⟩, hadj, hzy⟩ ↦ hzy ▸ ⟨hz, hadj⟩⟩
  rw [hset, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]

private lemma cycle_length_eq_compl_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u a b w : V} {c : G.Walk u u} {h : G.Walk a b} {ch : G.Walk w w}
    (hc : c.IsCycle) (hh : h.IsPath)
    (hdisj : ∀ v, v ∈ c.support → v ∉ h.support)
    (hcov : ∀ v, v ∈ c.support ∨ v ∈ h.support)
    (hch : ch.IsCycle) (hch_supp : ∀ v, v ∈ ch.support ↔ v ∈ h.support) :
    ch.length = h.length + 1 ∧ c.length + ch.length = Fintype.card V := by
  have hcard_eq := HasCyclePathDecomp.card_eq hc hh hdisj hcov
  have hset : ({v : V | v ∈ ch.support} : Set V) = {v : V | v ∈ h.support} := Set.ext hch_supp
  have hlen : ch.length = h.length + 1 := by
    rw [← Walk.IsCycle.ncard_support hch, hset, Walk.IsPath.ncard_support hh]
  exact ⟨hlen, by omega⟩

/-! ### `Fin`-path splicing and midpoint-bypass helpers -/

section SpliceHelpers

variable {V : Type*} {G : SimpleGraph V} {η a : ℕ} (ha : 1 ≤ a)
  (f₂ : Fin η → V) (hf₂ : Function.Injective f₂)
  (hf₂_adj : ∀ k : ℕ, (hk : k + 1 < η) → G.Adj (f₂ ⟨k, by omega⟩) (f₂ ⟨k + 1, hk⟩))
  (g₁ : Fin a → V) (hg₁ : Function.Injective g₁)
  (hg₁_adj : ∀ k : ℕ, (hk : k + 1 < a) → G.Adj (g₁ ⟨k, by omega⟩) (g₁ ⟨k + 1, hk⟩))
  (hdisj : ∀ x y, f₂ x ≠ g₁ y)
include ha hf₂ hf₂_adj hg₁ hg₁_adj hdisj

private lemma fin_path_splice_fin {u v : ℕ} (huv : u < v) (hv : v < η)
    (h1 : G.Adj (f₂ ⟨u, by omega⟩) (g₁ ⟨0, by omega⟩))
    (h2 : G.Adj (g₁ ⟨a - 1, by omega⟩) (f₂ ⟨v, hv⟩)) :
    let K := u + 1 + a + (η - v)
    ∃ g : Fin K → V,
      Function.Injective g ∧
      g ⟨0, by omega⟩ = f₂ ⟨0, by omega⟩ ∧
      g ⟨K - 1, by omega⟩ = f₂ ⟨η - 1, by omega⟩ ∧
      (∀ k : ℕ, (hk : k + 1 < K) → G.Adj (g ⟨k, by omega⟩) (g ⟨k + 1, hk⟩)) ∧
      (∀ m : ℕ, (hm : m ≤ u) → g ⟨m, by omega⟩ = f₂ ⟨m, by omega⟩) ∧
      (∀ m : ℕ, (hm1 : v ≤ m) → (hm2 : m < η) →
        g ⟨u + a + 1 + (m - v), by omega⟩ = f₂ ⟨m, hm2⟩) ∧
      (∀ x, x ∈ Set.range g ↔
        (∃ m : Fin η, (m.val ≤ u ∨ v ≤ m.val) ∧ f₂ m = x) ∨ x ∈ Set.range g₁) := by
  intro K
  let g : Fin K → V := fun idx ↦
    if hle1 : idx.val ≤ u then f₂ ⟨idx.val, by omega⟩
    else if hle2 : idx.val ≤ u + a then g₁ ⟨idx.val - (u + 1), by omega⟩
    else f₂ ⟨v + (idx.val - (u + a + 1)), by omega⟩
  have hg_inj : Function.Injective g := by
    intro x y hxy
    dsimp only [g] at hxy
    split_ifs at hxy <;> first
      | exact Fin.ext (by have := congrArg Fin.val (hf₂ hxy); simp only at this; omega)
      | exact Fin.ext (by have := congrArg Fin.val (hg₁ hxy); simp only at this; omega)
      | exact absurd hxy (hdisj _ _)
      | exact absurd hxy.symm (hdisj _ _)
  have hg_adj : ∀ k : ℕ, (hk : k + 1 < K) → G.Adj (g ⟨k, by omega⟩) (g ⟨k + 1, hk⟩) := by
    intro k hk
    dsimp only [g]
    by_cases hk1 : k < u
    · rw [dite_eq_left (by omega), dite_eq_left (by omega)]
      exact hf₂_adj k (by omega)
    · by_cases hk2 : k = u
      · subst hk2
        rw [dite_eq_left (le_refl _), dite_eq_right (by omega), dite_eq_left (by omega)]
        simpa using h1
      · by_cases hk3 : k < u + a
        · rw [dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_right (by omega),
            dite_eq_left (by omega)]
          simpa [show k + 1 - (u + 1) = k - (u + 1) + 1 by omega] using
            hg₁_adj (k - (u + 1)) (by omega)
        · by_cases hk4 : k = u + a
          · subst hk4
            rw [dite_eq_right (by omega), dite_eq_left (le_refl _), dite_eq_right (by omega),
              dite_eq_right (by omega)]
            simpa [show u + a - (u + 1) = a - 1 by omega,
              show v + (u + a + 1 - (u + a + 1)) = v by omega] using h2
          · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_right (by omega)]
            have hidx : (⟨v + (k + 1 - (u + a + 1)), by omega⟩ : Fin η) =
                ⟨v + (k - (u + a + 1)) + 1, by omega⟩ := Fin.ext (by simp only []; omega)
            rw [hidx]
            exact hf₂_adj (v + (k - (u + a + 1))) (by omega)
  have hg_right : ∀ m : ℕ, (hm1 : v ≤ m) → (hm2 : m < η) →
      g ⟨u + a + 1 + (m - v), by omega⟩ = f₂ ⟨m, hm2⟩ := by
    intro m hm1 hm2
    dsimp only [g]
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    exact congrArg f₂ (Fin.ext (by simp only []; omega))
  refine ⟨g, hg_inj, by simp [g], ?_, hg_adj, fun m hm ↦ by simp [g, hm], hg_right, fun x ↦ ?_⟩
  · simpa [show u + a + 1 + (η - 1 - v) = K - 1 by omega] using
      hg_right (η - 1) (by omega) (by omega)
  · refine ⟨?_, ?_⟩
    · rintro ⟨idx, rfl⟩
      dsimp only [g]
      split_ifs with hle1 hle2
      · exact Or.inl ⟨⟨idx.val, by omega⟩, Or.inl hle1, rfl⟩
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inl ⟨⟨v + (idx.val - (u + a + 1)), by omega⟩,
          Or.inr (by simp only []; omega), rfl⟩
    · rintro (⟨m, hmv, rfl⟩ | ⟨m, rfl⟩)
      · rcases hmv with hm | hm
        · exact ⟨⟨m.val, by omega⟩, by simp [g, hm]⟩
        · exact ⟨⟨u + a + 1 + (m.val - v), by omega⟩, hg_right m.val hm m.isLt⟩
      · refine ⟨⟨u + 1 + m.val, by omega⟩, ?_⟩
        dsimp only [g]
        rw [dite_eq_right (by omega), dite_eq_left (by omega)]
        simp

private lemma fin_path_splice_between {u : ℕ} (hu : u + 1 < η)
    (h1 : G.Adj (f₂ ⟨u, by omega⟩) (g₁ ⟨0, by omega⟩))
    (h2 : G.Adj (g₁ ⟨a - 1, by omega⟩) (f₂ ⟨u + 1, hu⟩)) :
    ∃ p : G.Walk (f₂ ⟨0, by omega⟩) (f₂ ⟨η - 1, by omega⟩),
      p.IsPath ∧ p.length = η + a - 1 ∧
        ∀ v, v ∈ p.support ↔ v ∈ Set.range f₂ ∨ v ∈ Set.range g₁ := by
  obtain ⟨g, hg_inj, hg0, hgend, hg_adj, -, -, hg_supp⟩ :=
    fin_path_splice_fin ha f₂ hf₂ hf₂_adj g₁ hg₁ hg₁_adj hdisj (Nat.lt_succ_self u) hu h1 h2
  obtain ⟨p, hp, hplen, hpsupp⟩ :=
    exists_isPath_of_fin (by omega : 1 ≤ u + 1 + a + (η - (u + 1))) g hg_inj hg_adj
  refine ⟨p.copy hg0 hgend, (Walk.isPath_copy _ _ _).mpr hp,
    by rw [Walk.length_copy, hplen]; omega, fun v ↦ ?_⟩
  rw [Walk.support_copy, hpsupp, hg_supp]
  exact ⟨fun h ↦ h.imp_left fun ⟨m, _, hm⟩ ↦ ⟨m, hm⟩,
    fun h ↦ h.imp_left fun ⟨m, hm⟩ ↦ ⟨m, by omega, hm⟩⟩

private lemma bypass_mid_neighbor_card_le [DecidableRel G.Adj] {s : ℕ} (hs : s + 2 < η)
    (h1 : G.Adj (f₂ ⟨s, by omega⟩) (g₁ ⟨0, by omega⟩))
    (h2 : G.Adj (g₁ ⟨a - 1, by omega⟩) (f₂ ⟨s + 2, hs⟩))
    (hno_full : ¬ ∃ p : G.Walk (f₂ ⟨0, by omega⟩) (f₂ ⟨η - 1, by omega⟩),
      p.IsPath ∧ ∀ v, v ∈ p.support ↔ v ∈ Set.range f₂ ∨ v ∈ Set.range g₁) :
    2 * (Finset.univ.filter fun u : Fin η ↦ G.Adj (f₂ ⟨s + 1, by omega⟩) (f₂ u)).card ≤
      η + 1 := by
  classical
  let z := f₂ ⟨s + 1, by omega⟩
  let K := s + 1 + a + (η - (s + 2))
  obtain ⟨gM, hgM_inj, hgM0, hgMend, hgM_adj, hgM_left, hgM_right, hgM_supp⟩ :=
    fin_path_splice_fin ha f₂ hf₂ hf₂_adj g₁ hg₁ hg₁_adj hdisj (by omega : s < s + 2) hs h1 h2
  have hz_not_gM : z ∉ Set.range gM := fun hz ↦ by
    rcases (hgM_supp z).mp hz with ⟨m, hms, hm⟩ | ⟨y, hy⟩
    · have := congrArg Fin.val (hf₂ hm)
      simp only at this
      omega
    · exact hdisj ⟨s + 1, by omega⟩ y hy.symm
  have hinsert_contra : ∀ idx : ℕ, (hidx : idx + 1 < K) →
      G.Adj (gM ⟨idx, by omega⟩) z → ¬ G.Adj z (gM ⟨idx + 1, hidx⟩) := by
    intro idx hidx ha1 ha2
    obtain ⟨p, hp, -, hpsupp⟩ :=
      fin_path_insert (by omega : 2 ≤ K) gM hgM_inj hgM_adj hz_not_gM hidx ha1 ha2
    refine hno_full ⟨p.copy hgM0 hgMend, (Walk.isPath_copy _ _ _).mpr hp, fun v ↦ ?_⟩
    rw [Walk.support_copy, hpsupp, hgM_supp]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨m, -, rfl⟩ | hv)
      · exact Or.inl ⟨⟨s + 1, by omega⟩, rfl⟩
      · exact Or.inl ⟨m, rfl⟩
      · exact Or.inr hv
    · rintro (⟨m, rfl⟩ | hv)
      · by_cases hms : m.val = s + 1
        · exact Or.inl (congrArg f₂ (Fin.ext hms))
        · exact Or.inr (Or.inl ⟨m, by omega, rfl⟩)
      · exact Or.inr (Or.inr hv)
  let S₁ : Finset (Fin (s + 1)) := Finset.univ.filter fun u ↦ G.Adj z (f₂ ⟨u.val, by omega⟩)
  let S₂ : Finset (Fin (η - (s + 2))) :=
    Finset.univ.filter fun u ↦ G.Adj z (f₂ ⟨s + 2 + u.val, by omega⟩)
  have hS₁ : 2 * S₁.card ≤ s + 2 :=
    two_mul_card_le_of_no_adj_fin S₁ fun u hu hu0 hu1 ↦ by
      rw [Finset.mem_filter] at hu0 hu1
      exact hinsert_contra u (by omega)
        (hgM_left u (by omega) ▸ hu0.2.symm) (hgM_left (u + 1) (by omega) ▸ hu1.2)
  have hS₂ : 2 * S₂.card ≤ η - (s + 2) + 1 :=
    two_mul_card_le_of_no_adj_fin S₂ fun u hu hu0 hu1 ↦ by
      rw [Finset.mem_filter] at hu0 hu1
      have hr0 := hgM_right (s + 2 + u) (by omega) (by omega)
      have hr1 := hgM_right (s + 2 + (u + 1)) (by omega) (by omega)
      have hidx_eq : (⟨s + a + 1 + (s + 2 + u - (s + 2)) + 1, by omega⟩ : Fin K) =
          ⟨s + a + 1 + (s + 2 + (u + 1) - (s + 2)), by omega⟩ :=
        Fin.ext (by simp only []; omega)
      exact hinsert_contra (s + a + 1 + (s + 2 + u - (s + 2))) (by omega) (hr0 ▸ hu0.2.symm)
        (by rw [hidx_eq]; exact hr1 ▸ hu1.2)
  let Nz : Finset (Fin η) := Finset.univ.filter fun u ↦ G.Adj z (f₂ u)
  have hNz_le : Nz.card ≤ S₁.card + S₂.card := by
    have hsub : Nz ⊆ S₁.image (fun u ↦ ⟨u.val, by omega⟩) ∪
        S₂.image (fun u ↦ ⟨s + 2 + u.val, by omega⟩) := by
      intro x hx
      have hadj := (Finset.mem_filter.mp hx).2
      have hne : x.val ≠ s + 1 := fun hEq ↦
        G.irrefl (by convert hadj using 2; exact Fin.ext hEq.symm)
      by_cases hle : x.val ≤ s
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨⟨x.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, Fin.ext rfl⟩)
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨⟨x.val - (s + 2), by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            Fin.ext (by simp only []; omega)⟩)
        convert hadj using 2
        exact Fin.ext (by simp only []; omega)
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
  change 2 * Nz.card ≤ η + 1
  omega

end SpliceHelpers

/-! ### Initial arc split and extremal path selection -/

section InitAndMax

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (hdeg : Fintype.card V + 2 ≤ 3 * G.minDegree)
  {u a b : V} {c : G.Walk u u} {h : G.Walk a b}
  (hcov : ∀ v, v ∈ c.support ∨ v ∈ h.support)
  {w : V} {ch : G.Walk w w} (hch : ch.IsCycle)
  (hch_supp : ∀ v, v ∈ ch.support ↔ v ∈ h.support)
  {fH : Fin ch.length → V} (hfH : Function.Injective fH)
  (hadjH : ∀ k : Fin ch.length,
    G.Adj (fH k)
      (fH ⟨(k.val + 1) % ch.length, Nat.mod_lt _ (by have := hch.three_le_length; omega)⟩))
  (hsuppH : ∀ v, v ∈ ch.support ↔ v ∈ Set.range fH)
  {i j : Fin ch.length} (hij : i ≠ j)
  {p₀ q₀ : V} (hp₀ : p₀ ∈ c.support) (hq₀ : q₀ ∈ c.support) (hpq₀ : p₀ ≠ q₀)
  (hp_adj : G.Adj (fH i) p₀) (hq_adj : G.Adj (fH j) q₀)
  (hmin_dist : ∀ (i' j' : Fin ch.length), i' ≠ j' →
    (∃ t₁ t₂ : V, t₁ ∈ c.support ∧ t₂ ∈ c.support ∧ t₁ ≠ t₂ ∧
      G.Adj (fH i') t₁ ∧ G.Adj (fH j') t₂) →
    (j.val + ch.length - i.val) % ch.length ≤ (j'.val + ch.length - i'.val) % ch.length)
include hdeg hcov hch hch_supp hfH hadjH hsuppH hij hp₀ hq₀ hpq₀ hp_adj hq_adj hmin_dist

private lemma exists_init_path_or_ham :
    (∃ H₀ : G.Walk (fH i) (fH j), H₀.IsPath ∧ ∀ v, v ∈ H₀.support ↔ v ∈ h.support) ∨
      ∃ L₂ : G.Walk (fH i) (fH j),
        L₂.IsPath ∧ ch.length + 2 ≤ 2 * (L₂.length + 1) ∧
        (∀ v ∈ L₂.support, v ∈ h.support) ∧
        (∀ x ∈ h.support, x ∉ L₂.support →
          Fintype.card V ≤ 3 * {y : V | y ∈ h.support ∧ G.Adj x y}.ncard) ∧
        ∃ (p₁ q₁ : V) (L₁ : G.Walk p₁ q₁),
          L₁.IsPath ∧ ∀ v, v ∈ L₁.support ↔ v ∈ h.support ∧ v ∉ L₂.support := by
  let m := ch.length
  have hm3 : 3 ≤ m := hch.three_le_length
  have hrange_eq : ∀ v, v ∈ Set.range fH ↔ v ∈ h.support := fun v ↦
    (hsuppH v).symm.trans (hch_supp v)
  obtain ⟨hd1, hdm, hsum_ij, hsum_ji⟩ := cycDist_props hij
  set d := (j.val + m - i.val) % m
  have hd_rev : (i.val + m - j.val) % m = m - d := by
    obtain ⟨-, hd'lt, hsum_ji', -⟩ := cycDist_props hij.symm
    exact (add_mod_eq_iff hd'lt (by omega)).mp (hsum_ji'.trans hsum_ji.symm)
  have h2d_le : 2 * d ≤ m := by
    have hle := hmin_dist j i hij.symm ⟨q₀, p₀, hq₀, hp₀, hpq₀.symm, hq_adj, hp_adj⟩
    change d ≤ (i.val + m - j.val) % m at hle
    omega
  obtain ⟨-, -, p₁, p₂, -, hp₁_len, hp₂, hp₂_len, hp₁_supp, -, -, hcov_arcs, hint⟩ :=
    fin_cycle_two_arcs hm3 fH hfH hadjH hij
  by_cases hd_eq1 : d = 1
  · refine Or.inl ⟨p₂.reverse, hp₂.reverse, fun v ↦ ?_⟩
    rw [Walk.support_reverse, List.mem_reverse, ← hrange_eq v, hcov_arcs v]
    refine ⟨Or.inr, ?_⟩
    rintro (hv₁ | hv₂)
    · rcases mem_support_of_length_eq_one p₁ (hp₁_len.trans hd_eq1) hv₁ with rfl | rfl
      · exact p₂.end_mem_support
      · exact p₂.start_mem_support
    · exact hv₂
  · obtain ⟨q, hq, -, hq_supp⟩ := hint (by omega : 2 ≤ d)
    refine Or.inr ⟨p₂.reverse, hp₂.reverse, by rw [Walk.length_reverse, hp₂_len]; omega,
      fun v hv ↦ ?_, fun x hx hx_not ↦ ?_, _, _, q, hq, fun v ↦ ?_⟩
    · rw [Walk.support_reverse, List.mem_reverse] at hv
      exact (hrange_eq v).mp ((hcov_arcs v).mpr (Or.inr hv))
    · rw [Walk.support_reverse, List.mem_reverse] at hx_not
      have hxq : x ∈ q.support := (hq_supp x).mpr ⟨(hrange_eq x).mpr hx, hx_not⟩
      have hxp₁ : x ∈ p₁.support := (hcov_arcs x).mp ((hq_supp x).mp hxq).1 |>.resolve_right hx_not
      obtain ⟨t, htd, rfl⟩ := (hp₁_supp x).mp hxp₁
      let k : Fin m := ⟨(i.val + t) % m, Nat.mod_lt _ (by omega)⟩
      have ht0 : t ≠ 0 := by
        rintro rfl
        have hf0 : fH ⟨(i.val + 0) % m, Nat.mod_lt _ (by omega)⟩ = fH i :=
          congrArg fH (Fin.ext (by rw [Nat.add_zero]; exact Nat.mod_eq_of_lt i.isLt))
        rw [hf0] at hx_not
        exact hx_not p₂.end_mem_support
      have htd_ne : t ≠ d := by
        rintro rfl
        have hfd : fH ⟨(i.val + d) % m, Nat.mod_lt _ (by omega)⟩ = fH j :=
          congrArg fH (Fin.ext hsum_ij)
        rw [hfd] at hx_not
        exact hx_not p₂.start_mem_support
      have hik : i ≠ k := fun hEq ↦ by
        have hval : (i.val + 0) % m = (i.val + t) % m := by
          rw [Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
          exact congrArg Fin.val hEq
        exact ht0 ((add_mod_eq_iff (by omega) (by omega)).mp hval).symm
      have hkj : k ≠ j := fun hEq ↦ by
        have hval : (i.val + t) % m = (i.val + d) % m :=
          (congrArg Fin.val hEq).trans hsum_ij.symm
        exact htd_ne ((add_mod_eq_iff (by omega) (by omega)).mp hval)
      have hno_c : ∀ t₀ ∈ c.support, ¬ G.Adj (fH k) t₀ := by
        intro t₀ ht₀ hadj_kt
        by_cases htp : t₀ = p₀
        · subst htp
          obtain ⟨-, hdkj_lt, hsum_kj, -⟩ := cycDist_props hkj
          have hkj_eq : (j.val + m - k.val) % m = d - t := by
            have hstep : (k.val + (d - t)) % m = j.val := by
              dsimp only [k]
              rw [Nat.mod_add_mod, show i.val + t + (d - t) = i.val + d by omega, hsum_ij]
            exact (add_mod_eq_iff hdkj_lt (by omega)).mp (hsum_kj.trans hstep.symm)
          have hle := hmin_dist k j hkj ⟨t₀, q₀, ht₀, hq₀, hpq₀, hadj_kt, hq_adj⟩
          change d ≤ (j.val + m - k.val) % m at hle
          omega
        · obtain ⟨-, hdik_lt, hsum_ik, -⟩ := cycDist_props hik
          have hik_eq : (k.val + m - i.val) % m = t :=
            (add_mod_eq_iff hdik_lt (by omega)).mp hsum_ik
          have hle := hmin_dist i k hik ⟨p₀, t₀, hp₀, ht₀, Ne.symm htp, hp_adj, hadj_kt⟩
          change d ≤ (k.val + m - i.val) % m at hle
          omega
      have hset_eq : ({y : V | y ∈ h.support ∧ G.Adj (fH k) y} : Set V) =
          ↑(G.neighborFinset (fH k)) := by
        ext y
        simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_neighborFinset]
        exact ⟨fun hy ↦ hy.2,
          fun hadj ↦ ⟨(hcov y).resolve_left fun hyc ↦ hno_c y hyc hadj, hadj⟩⟩
      rw [hset_eq, Set.ncard_coe_finset, card_neighborFinset_eq_degree]
      have := G.minDegree_le_degree (fH k)
      omega
    · rw [hq_supp, hrange_eq, Walk.support_reverse, List.mem_reverse]

private lemma exists_max_valid_path
    (hc : c.IsCycle) (hh : h.IsPath) (hdisj : ∀ v, v ∈ c.support → v ∉ h.support)
    (hno_ham : ¬ ∃ H₀ : G.Walk (fH i) (fH j), H₀.IsPath ∧ ∀ v, v ∈ H₀.support ↔ v ∈ h.support) :
    ∃ L₂ : G.Walk (fH i) (fH j),
      L₂.IsPath ∧ ch.length + 2 ≤ 2 * (L₂.length + 1) ∧
      (∀ v ∈ L₂.support, v ∈ h.support) ∧
      (∀ x ∈ h.support, x ∉ L₂.support →
        Fintype.card V ≤ 3 * {y : V | y ∈ h.support ∧ G.Adj x y}.ncard) ∧
      (∃ (p₁ q₁ : V) (L₁ : G.Walk p₁ q₁),
        L₁.IsPath ∧ ∀ v, v ∈ L₁.support ↔ v ∈ h.support ∧ v ∉ L₂.support) ∧
      (∀ L₂' : G.Walk (fH i) (fH j),
        L₂'.IsPath → L₂.length < L₂'.length →
        (∀ v ∈ L₂'.support, v ∈ h.support) → (∀ v ∈ L₂.support, v ∈ L₂'.support) →
        (∃ (p₁' q₁' : V) (L₁' : G.Walk p₁' q₁'),
          L₁'.IsPath ∧ ∀ v, v ∈ L₁'.support ↔ v ∈ h.support ∧ v ∉ L₂'.support) → False) := by
  classical
  obtain ⟨hch_eq, -⟩ := cycle_length_eq_compl_card hc hh hdisj hcov hch hch_supp
  rcases exists_init_path_or_ham hdeg hcov hch hch_supp hfH hadjH hsuppH hij
      hp₀ hq₀ hpq₀ hp_adj hq_adj hmin_dist with hham | ⟨L_init, hLi_path, hLi_half, hLi_sub,
        hLi_deg, hLi_compl⟩
  · exact (hno_ham hham).elim
  let Achievable (ℓ : ℕ) : Prop :=
    ∃ L : G.Walk (fH i) (fH j),
      L.IsPath ∧ L.length = ℓ ∧ (∀ v ∈ L.support, v ∈ h.support) ∧
      (∀ x ∈ h.support, x ∉ L.support →
        Fintype.card V ≤ 3 * {y : V | y ∈ h.support ∧ G.Adj x y}.ncard) ∧
      ∃ (p₁ q₁ : V) (L₁ : G.Walk p₁ q₁),
        L₁.IsPath ∧ ∀ v, v ∈ L₁.support ↔ v ∈ h.support ∧ v ∉ L.support
  have hlt_of_ach : ∀ {ℓ : ℕ}, Achievable ℓ → ℓ < ch.length := by
    rintro ℓ ⟨L, hLp, rfl, hLsub, -, p₁, _, L₁, -, hL₁supp⟩
    have hp₁ : p₁ ∈ h.support ∧ p₁ ∉ L.support := (hL₁supp p₁).mp L₁.start_mem_support
    have hss : ({v : V | v ∈ L.support} : Set V) ⊂ {v : V | v ∈ h.support} :=
      Set.ssubset_iff_subset_ne.mpr ⟨hLsub, fun hEq ↦ hp₁.2 ((Set.ext_iff.mp hEq p₁).mpr hp₁.1)⟩
    have hnc := Set.ncard_lt_ncard hss (Set.toFinite _)
    rw [Walk.IsPath.ncard_support hLp, Walk.IsPath.ncard_support hh] at hnc
    omega
  let S_len : Finset ℕ := (Finset.range ch.length).filter Achievable
  have hinit_ach : Achievable L_init.length :=
    ⟨L_init, hLi_path, rfl, hLi_sub, hLi_deg, hLi_compl⟩
  have hS_ne : S_len.Nonempty :=
    ⟨L_init.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlt_of_ach hinit_ach), hinit_ach⟩⟩
  obtain ⟨ℓ_max, hℓ_mem, hℓ_max⟩ := Finset.exists_max_image S_len id hS_ne
  obtain ⟨L₂, hL₂_path, rfl, hL₂_sub, hL₂_deg, hL₂_compl⟩ := (Finset.mem_filter.mp hℓ_mem).2
  have hle_init : L_init.length ≤ L₂.length :=
    hℓ_max L_init.length
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlt_of_ach hinit_ach), hinit_ach⟩)
  refine ⟨L₂, hL₂_path, by omega, hL₂_sub, hL₂_deg, hL₂_compl, ?_⟩
  intro L₂' hL₂'_path hlt hL₂'_sub hL₂_le hL₂'_compl
  have hach' : Achievable L₂'.length :=
    ⟨L₂', hL₂'_path, rfl, hL₂'_sub,
      fun x hx hx' ↦ hL₂_deg x hx fun hxL₂ ↦ hx' (hL₂_le x hxL₂), hL₂'_compl⟩
  have hle' : L₂'.length ≤ L₂.length :=
    hℓ_max L₂'.length
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlt_of_ach hach'), hach'⟩)
  omega

end InitAndMax

/-! ### Complementing path endpoint bounds, spanning cycle on `L₁`, and midpoint exclusion -/

section MaxPathBase

variable {V : Type*} {G : SimpleGraph V} {a b x₀ y₀ : V} {h : G.Walk a b} {L₂ : G.Walk x₀ y₀}
  (hL₂_sub : ∀ v ∈ L₂.support, v ∈ h.support)
  (hno_ham : ¬ ∃ H₀ : G.Walk x₀ y₀, H₀.IsPath ∧ ∀ v, v ∈ H₀.support ↔ v ∈ h.support)
  (hnot_longer : ∀ L₂' : G.Walk x₀ y₀,
    L₂'.IsPath → L₂.length < L₂'.length →
    (∀ v ∈ L₂'.support, v ∈ h.support) → (∀ v ∈ L₂.support, v ∈ L₂'.support) →
    (∃ (p₁' q₁' : V) (L₁' : G.Walk p₁' q₁'),
      L₁'.IsPath ∧ ∀ v, v ∈ L₁'.support ↔ v ∈ h.support ∧ v ∉ L₂'.support) → False)
  {f₂ : Fin (L₂.length + 1) → V} (hf₂ : Function.Injective f₂)
  (hf₂0 : f₂ ⟨0, by omega⟩ = x₀) (hf₂end : f₂ ⟨L₂.length, by omega⟩ = y₀)
  (hf₂_adj : ∀ k : ℕ, (hk : k + 1 < L₂.length + 1) →
    G.Adj (f₂ ⟨k, by omega⟩) (f₂ ⟨k + 1, hk⟩))
  (hf₂_supp : ∀ v, v ∈ L₂.support ↔ v ∈ Set.range f₂)
include hL₂_sub hno_ham hnot_longer hf₂ hf₂0 hf₂end hf₂_adj hf₂_supp

private lemma mid_vert_no_adj_compl_cycle
    {k₁ : ℕ} (hk₁ : 3 ≤ k₁) {f₁ : Fin k₁ → V} (hf₁ : Function.Injective f₁)
    (hadj₁ : ∀ u : Fin k₁, G.Adj (f₁ u) (f₁ ⟨(u.val + 1) % k₁, Nat.mod_lt _ (by omega)⟩))
    (hf₁_supp : ∀ v, v ∈ Set.range f₁ ↔ v ∈ h.support ∧ v ∉ L₂.support)
    (hq₁_no_consec : ∀ u : ℕ, (hu : u + 1 < L₂.length + 1) →
      G.Adj (f₁ ⟨k₁ - 1, by omega⟩) (f₂ ⟨u, by omega⟩) →
      ¬ G.Adj (f₁ ⟨k₁ - 1, by omega⟩) (f₂ ⟨u + 1, hu⟩))
    {s : ℕ} (hs : s + 2 < L₂.length + 1)
    (ht_adj : G.Adj (f₁ ⟨k₁ - 1, by omega⟩) (f₂ ⟨s + 2, hs⟩)) :
    ∀ v ∈ Set.range f₁, ¬ G.Adj (f₂ ⟨s + 1, by omega⟩) v := by
  rintro _ ⟨i_w, rfl⟩ hadj_zw
  let j_q : Fin k₁ := ⟨k₁ - 1, by omega⟩
  have hi_ne_jq : i_w ≠ j_q := fun hEq ↦ by
    have hfw : f₁ i_w = f₁ ⟨k₁ - 1, by omega⟩ := congrArg f₁ hEq
    exact hq₁_no_consec (s + 1) hs (hfw ▸ hadj_zw.symm) ht_adj
  obtain ⟨hd1, hdk, arc₁, arc₂, -, harc₁_len, harc₂, harc₂_len, -, -, -, hcov₁, hint₁⟩ :=
    fin_cycle_two_arcs hk₁ f₁ hf₁ hadj₁ hi_ne_jq
  set d₁ := (j_q.val + k₁ - i_w.val) % k₁
  obtain ⟨g_arc, hg_arc, hg_arc0, hg_arc_end, hg_arc_adj, hg_arc_supp⟩ :=
    Walk.IsPath.exists_fin_param harc₂.reverse
  have hlen_rev : arc₂.reverse.length = k₁ - d₁ := by rw [Walk.length_reverse, harc₂_len]
  have hdisj_arc : ∀ x y, f₂ x ≠ g_arc y := by
    intro x y hEq
    have hy_mem : g_arc y ∈ arc₂.reverse.support := (hg_arc_supp _).mpr ⟨y, rfl⟩
    rw [Walk.support_reverse, List.mem_reverse] at hy_mem
    exact ((hf₁_supp _).mp ((hcov₁ _).mpr (Or.inr hy_mem))).2 ((hf₂_supp _).mpr ⟨x, hEq⟩)
  have hge : g_arc ⟨arc₂.reverse.length + 1 - 1, by omega⟩ = f₁ ⟨k₁ - 1, by omega⟩ := hg_arc_end
  obtain ⟨L₂'₀, hL₂'₀, hL₂'₀_len, hL₂'₀_supp⟩ :=
    fin_path_splice_between (by omega : 1 ≤ arc₂.reverse.length + 1) f₂ hf₂ hf₂_adj g_arc hg_arc
      hg_arc_adj hdisj_arc hs (hg_arc0.symm ▸ hadj_zw) (hge.symm ▸ ht_adj)
  let L₂' : G.Walk x₀ y₀ := L₂'₀.copy hf₂0 (by simpa using hf₂end)
  have hL₂'_path : L₂'.IsPath := (Walk.isPath_copy _ _ _).mpr hL₂'₀
  have hL₂'_supp : ∀ v, v ∈ L₂'.support ↔ v ∈ L₂.support ∨ v ∈ arc₂.support := fun v ↦ by
    rw [Walk.support_copy, hL₂'₀_supp, ← hf₂_supp, ← hg_arc_supp, Walk.support_reverse,
      List.mem_reverse]
  have hL₂'_sub : ∀ v ∈ L₂'.support, v ∈ h.support := fun v hv ↦
    ((hL₂'_supp v).mp hv).elim (hL₂_sub v) fun hvarc ↦
      ((hf₁_supp v).mp ((hcov₁ v).mpr (Or.inr hvarc))).1
  by_cases hd₁_eq1 : d₁ = 1
  · refine hno_ham ⟨L₂', hL₂'_path, fun v ↦ ⟨hL₂'_sub v, fun hv ↦ ?_⟩⟩
    rw [hL₂'_supp]
    by_cases hv2 : v ∈ L₂.support
    · exact Or.inl hv2
    · refine Or.inr ?_
      rcases (hcov₁ v).mp ((hf₁_supp v).mpr ⟨hv, hv2⟩) with hv_a1 | hv_a2
      · rcases mem_support_of_length_eq_one arc₁ (harc₁_len.trans hd₁_eq1) hv_a1 with rfl | rfl
        · exact arc₂.end_mem_support
        · exact arc₂.start_mem_support
      · exact hv_a2
  · obtain ⟨q_rem, hq_rem, -, hq_rem_supp⟩ := hint₁ (by omega : 2 ≤ d₁)
    refine hnot_longer L₂' hL₂'_path (by rw [Walk.length_copy, hL₂'₀_len]; omega) hL₂'_sub
      (fun v hv ↦ (hL₂'_supp v).mpr (Or.inl hv)) ⟨_, _, q_rem, hq_rem, fun v ↦ ?_⟩
    rw [hq_rem_supp, hf₁_supp, hL₂'_supp]
    tauto

section MaxPathProps

variable [Fintype V] {u : V} {c : G.Walk u u}
  (hc : c.IsCycle) (hh : h.IsPath)
  (hdisj : ∀ v, v ∈ c.support → v ∉ h.support)
  (hcov : ∀ v, v ∈ c.support ∨ v ∈ h.support)
  (hx₀_ne : x₀ ≠ y₀) (hL₂ : L₂.IsPath)
  (hL₂_deg : ∀ x ∈ h.support, x ∉ L₂.support →
    Fintype.card V ≤ 3 * {y : V | y ∈ h.support ∧ G.Adj x y}.ncard)
include hc hh hdisj hcov hx₀_ne hL₂ hL₂_deg

private lemma compl_path_start_properties [DecidableRel G.Adj]
    {p₁ q₁ : V} {L₁ : G.Walk p₁ q₁} (hL₁ : L₁.IsPath)
    (hL₁_supp : ∀ v, v ∈ L₁.support ↔ v ∈ h.support ∧ v ∉ L₂.support) :
    let η := L₂.length + 1
    let P : Finset (Fin η) := Finset.univ.filter fun s ↦ G.Adj p₁ (f₂ s)
    (L₁.length + 1) + η = h.length + 1 ∧
    (∀ s : ℕ, (hs : s + 1 < η) → ⟨s, by omega⟩ ∈ P → ⟨s + 1, hs⟩ ∉ P) ∧
    {y : V | y ∈ h.support ∧ G.Adj p₁ y}.ncard =
      {y : V | y ∈ L₁.support ∧ G.Adj p₁ y}.ncard + P.card ∧
    3 * c.length + 3 * η + 3 ≤ 2 * Fintype.card V + 3 * P.card ∧
    3 * η + 6 * c.length + 3 ≤ 4 * Fintype.card V := by
  classical
  intro η P
  have hη2 : 2 ≤ η := by
    cases L₂ with
    | nil => exact (hx₀_ne rfl).elim
    | cons _ _ => simp [η]
  have hp₁_mem : p₁ ∈ h.support ∧ p₁ ∉ L₂.support := (hL₁_supp p₁).mp L₁.start_mem_support
  have hno_consec : ∀ s : ℕ, (hs : s + 1 < η) → ⟨s, by omega⟩ ∈ P → ⟨s + 1, hs⟩ ∉ P := by
    intro s hs hs0 hs1
    rw [Finset.mem_filter] at hs0 hs1
    have hp₁_not_range : p₁ ∉ Set.range f₂ := fun hr ↦ hp₁_mem.2 ((hf₂_supp p₁).mpr hr)
    obtain ⟨L₂'₀, hL₂'₀, hL₂'₀_len, hL₂'₀_supp⟩ :=
      fin_path_insert hη2 f₂ hf₂ hf₂_adj hp₁_not_range hs hs0.2.symm hs1.2
    let L₂' : G.Walk x₀ y₀ := L₂'₀.copy hf₂0 hf₂end
    have hL₂'_path : L₂'.IsPath := (Walk.isPath_copy _ _ _).mpr hL₂'₀
    have hL₂'_supp : ∀ v, v ∈ L₂'.support ↔ v = p₁ ∨ v ∈ L₂.support := fun v ↦ by
      rw [Walk.support_copy, hL₂'₀_supp, ← hf₂_supp]
    have hL₂'_sub : ∀ v ∈ L₂'.support, v ∈ h.support := fun v hv ↦
      ((hL₂'_supp v).mp hv).elim (fun hEq ↦ hEq ▸ hp₁_mem.1) (hL₂_sub v)
    by_cases hlen0 : L₁.length = 0
    · refine hno_ham ⟨L₂', hL₂'_path, fun v ↦ ⟨hL₂'_sub v, fun hv ↦ ?_⟩⟩
      rw [hL₂'_supp]
      by_cases hvL₂ : v ∈ L₂.support
      · exact Or.inr hvL₂
      · have hvL₁ : v ∈ L₁.support := (hL₁_supp v).mpr ⟨hv, hvL₂⟩
        cases L₁ with
        | nil => exact Or.inl (by simpa using hvL₁)
        | cons _ _ => simp at hlen0
    · have hnotnil : ¬ L₁.Nil := fun hnil ↦ hlen0 hnil.length_eq_zero
      refine hnot_longer L₂' hL₂'_path (by rw [Walk.length_copy, hL₂'₀_len]; omega) hL₂'_sub
        (fun v hv ↦ (hL₂'_supp v).mpr (Or.inr hv)) ⟨L₁.snd, q₁, L₁.tail, hL₁.tail, fun v ↦ ?_⟩
      have hcons := Walk.cons_support_tail hnotnil
      have hnd := hL₁.support_nodup
      rw [← hcons, List.nodup_cons] at hnd
      have hmem : v ∈ L₁.support ↔ v = p₁ ∨ v ∈ L₁.tail.support := by rw [← hcons, List.mem_cons]
      rw [hL₂'_supp]
      refine ⟨fun hv ↦ ?_, fun ⟨hvh, hnot⟩ ↦ ?_⟩
      · have hv1 := (hL₁_supp v).mp (hmem.mpr (Or.inr hv))
        exact ⟨hv1.1, fun hor ↦ hor.elim (fun hvp ↦ hnd.1 (hvp ▸ hv)) hv1.2⟩
      · push Not at hnot
        exact (hmem.mp ((hL₁_supp v).mpr ⟨hvh, hnot.2⟩)).resolve_left hnot.1
  have hcard_eq := HasCyclePathDecomp.card_eq hc hh hdisj hcov
  have hpart_h : ({v : V | v ∈ L₁.support} : Set V) ∪ {v : V | v ∈ L₂.support} =
      {v : V | v ∈ h.support} := by
    ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq, hL₁_supp]
    exact ⟨fun hor ↦ hor.elim And.left (hL₂_sub v),
      fun hv ↦ if hv2 : v ∈ L₂.support then Or.inr hv2 else Or.inl ⟨hv, hv2⟩⟩
  have hdisj_L : Disjoint ({v : V | v ∈ L₁.support} : Set V) {v : V | v ∈ L₂.support} :=
    Set.disjoint_left.mpr fun v hv1 hv2 ↦ ((hL₁_supp v).mp hv1).2 hv2
  have hk₁_sum : (L₁.length + 1) + η = h.length + 1 := by
    have hnc := Set.ncard_union_eq hdisj_L (Set.toFinite _) (Set.toFinite _)
    rw [hpart_h, Walk.IsPath.ncard_support hL₁, Walk.IsPath.ncard_support hL₂,
      Walk.IsPath.ncard_support hh] at hnc
    exact hnc.symm
  have hdeg_split : {y : V | y ∈ h.support ∧ G.Adj p₁ y}.ncard =
      {y : V | y ∈ L₁.support ∧ G.Adj p₁ y}.ncard + P.card := by
    have hunion : ({y : V | y ∈ h.support ∧ G.Adj p₁ y} : Set V) =
        {y : V | y ∈ L₁.support ∧ G.Adj p₁ y} ∪ {y : V | y ∈ L₂.support ∧ G.Adj p₁ y} := by
      ext y
      simp only [Set.mem_union, Set.mem_ofPred_eq, hL₁_supp]
      exact ⟨fun ⟨hy, hadj⟩ ↦ if hy2 : y ∈ L₂.support then Or.inr ⟨hy2, hadj⟩
        else Or.inl ⟨⟨hy, hy2⟩, hadj⟩,
        fun hor ↦ hor.elim (fun ⟨⟨hy, _⟩, hadj⟩ ↦ ⟨hy, hadj⟩)
          (fun ⟨hy2, hadj⟩ ↦ ⟨hL₂_sub y hy2, hadj⟩)⟩
    have hdisj_y : Disjoint ({y : V | y ∈ L₁.support ∧ G.Adj p₁ y} : Set V)
        {y : V | y ∈ L₂.support ∧ G.Adj p₁ y} :=
      Set.disjoint_left.mpr fun y hy1 hy2 ↦ ((hL₁_supp y).mp hy1.1).2 hy2.1
    rw [hunion, Set.ncard_union_eq hdisj_y (Set.toFinite _) (Set.toFinite _),
      ncard_range_neighbors_eq_filter_card hf₂ hf₂_supp p₁]
  have hind_lt : {y : V | y ∈ L₁.support ∧ G.Adj p₁ y}.ncard < L₁.length + 1 := by
    have hss : ({y : V | y ∈ L₁.support ∧ G.Adj p₁ y} : Set V) ⊂ {y : V | y ∈ L₁.support} :=
      Set.ssubset_iff_subset_ne.mpr ⟨fun _ hy ↦ hy.1, fun hEq ↦
        G.irrefl ((Set.ext_iff.mp hEq p₁).mpr L₁.start_mem_support).2⟩
    simpa [Walk.IsPath.ncard_support hL₁] using Set.ncard_lt_ncard hss (Set.toFinite _)
  have hp₁_deg := hL₂_deg p₁ hp₁_mem.1 hp₁_mem.2
  have hP_upper := two_mul_card_le_of_no_adj_fin P hno_consec
  exact ⟨hk₁_sum, hno_consec, hdeg_split, by omega, by omega⟩

private lemma exists_compl_cycle_of_max_path
    (hcard : 6 ≤ Fintype.card V) (hr_half : Fintype.card V ≤ 2 * c.length)
    {p₁ q₁ : V} {L₁ : G.Walk p₁ q₁} (hL₁ : L₁.IsPath)
    (hL₁_supp : ∀ v, v ∈ L₁.support ↔ v ∈ h.support ∧ v ∉ L₂.support) :
    3 * (L₂.length + 1) + 6 * c.length + 3 ≤ 4 * Fintype.card V ∧
      ∃ (w₁ : V) (c₁ : G.Walk w₁ w₁),
        c₁.IsCycle ∧ c₁.length = L₁.length + 1 ∧
          ∀ v, v ∈ c₁.support ↔ v ∈ h.support ∧ v ∉ L₂.support := by
  classical
  let η := L₂.length + 1
  have hr3 : 3 ≤ c.length := by omega
  have hη2 : 2 ≤ η := by
    cases L₂ with
    | nil => exact (hx₀_ne rfl).elim
    | cons _ _ => simp [η]
  have hcard_eq := HasCyclePathDecomp.card_eq hc hh hdisj hcov
  obtain ⟨hk₁_sum, hP_nc, hdeg_p₁, -, hη_upper⟩ :=
    compl_path_start_properties hL₂_sub hno_ham hnot_longer hf₂ hf₂0 hf₂end hf₂_adj hf₂_supp
      hc hh hdisj hcov hx₀_ne hL₂ hL₂_deg hL₁ hL₁_supp
  have hL₁_rev_supp : ∀ v, v ∈ L₁.reverse.support ↔ v ∈ h.support ∧ v ∉ L₂.support := fun v ↦ by
    rw [Walk.support_reverse, List.mem_reverse, hL₁_supp]
  obtain ⟨-, hQ_nc, hdeg_q₁, -, -⟩ :=
    compl_path_start_properties hL₂_sub hno_ham hnot_longer hf₂ hf₂0 hf₂end hf₂_adj hf₂_supp
      hc hh hdisj hcov hx₀_ne hL₂ hL₂_deg hL₁.reverse hL₁_rev_supp
  have hk₁_ge3 : 3 ≤ L₁.length + 1 := by omega
  let S₁ : Set V := {v : V | v ∈ L₁.support}
  let H₁ : SimpleGraph S₁ := G.induce S₁
  let sp₁ : S₁ := ⟨p₁, L₁.start_mem_support⟩
  let sq₁ : S₁ := ⟨q₁, L₁.end_mem_support⟩
  let hp₁ : H₁.Walk sp₁ sq₁ := L₁.induce S₁ fun _ hx ↦ hx
  have hhp₁ : hp₁.IsPath := by
    rw [Walk.isPath_def, Walk.support_induce]
    exact List.Nodup.of_map Subtype.val (by simpa using hL₁.support_nodup)
  have hspan₁ : ∀ x : S₁, x ∈ hp₁.support := fun x ↦ by
    rw [Walk.support_induce, List.mem_attachWith]
    exact x.property
  have hS₁_card : Fintype.card S₁ = L₁.length + 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Walk.IsPath.ncard_support hL₁]
  have hsum_deg₁ : Fintype.card S₁ ≤ H₁.degree sp₁ + H₁.degree sq₁ := by
    by_contra hlt
    push Not at hlt
    have hP_up := two_mul_card_le_of_no_adj_fin _ hP_nc
    have hQ_up := two_mul_card_le_of_no_adj_fin _ hQ_nc
    have hp₁_deg := hL₂_deg p₁ ((hL₁_supp p₁).mp L₁.start_mem_support).1
      ((hL₁_supp p₁).mp L₁.start_mem_support).2
    have hq₁_deg := hL₂_deg q₁ ((hL₁_supp q₁).mp L₁.end_mem_support).1
      ((hL₁_supp q₁).mp L₁.end_mem_support).2
    have hd_sp₁ : H₁.degree sp₁ = {y : V | y ∈ L₁.support ∧ G.Adj p₁ y}.ncard :=
      induce_degree_eq_ncard S₁ sp₁
    have hd_sq₁ : H₁.degree sq₁ = {y : V | y ∈ L₁.reverse.support ∧ G.Adj q₁ y}.ncard := by
      rw [induce_degree_eq_ncard S₁ sq₁]
      congr 1; ext y; simp [S₁, sq₁]
    omega
  obtain ⟨c₁₀, hc₁₀, hc₁₀_len, hc₁₀_span⟩ :=
    isHamiltonian_of_hamiltonian_path_deg_sum (by omega : 3 ≤ Fintype.card S₁) hhp₁ hspan₁
      hsum_deg₁
  refine ⟨hη_upper, (Embedding.induce S₁).toHom sp₁, c₁₀.map (Embedding.induce S₁).toHom,
    hc₁₀.map Subtype.val_injective, by rw [Walk.length_map, hc₁₀_len, hS₁_card], fun v ↦ ?_⟩
  rw [Walk.support_map, List.mem_map, ← hL₁_supp]
  exact ⟨fun ⟨x, _, hx⟩ ↦ hx ▸ x.property, fun hv ↦ ⟨⟨v, hv⟩, hc₁₀_span ⟨v, hv⟩, rfl⟩⟩

end MaxPathProps

end MaxPathBase

/-! ### Main theorems -/

/-- Given a finite simple graph `G` on at least `6` vertices satisfying
`Fintype.card V + 2 ≤ 3 * G.minDegree` and having no cycle whose complement is independent, let
`(c, h)` be a maximum-cycle-length vertex-disjoint cycle–path partition of `V` with
`Fintype.card V ≤ 2 * c.length` and `3 * c.length ≤ 2 * Fintype.card V`, and let `ch` be a cycle
whose vertex support equals `h.support`, parametrized cyclically by `fH : Fin ch.length → V`. If
`i ≠ j` minimize the forward cyclic distance `(j.val + ch.length - i.val) % ch.length` among all
ordered pairs of distinct indices on `fH` having distinct neighbors in `c.support`, then `G`
contains a path from `fH i` to `fH j` whose vertex support equals `h.support`. -/
theorem claimFive {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcard : 6 ≤ Fintype.card V) (hdeg : Fintype.card V + 2 ≤ 3 * G.minDegree)
    (hno : ¬ HasIndepComplementCycle G) {u a b : V} {c : G.Walk u u} {h : G.Walk a b}
    (hc : c.IsCycle) (hh : h.IsPath) (hdisj : ∀ v, v ∈ c.support → v ∉ h.support)
    (hcov : ∀ v, v ∈ c.support ∨ v ∈ h.support)
    (hrmax : ∀ r', HasCyclePathDecomp G r' → r' ≤ c.length)
    (hr_half : Fintype.card V ≤ 2 * c.length) (hr_upper : 3 * c.length ≤ 2 * Fintype.card V)
    {w : V} {ch : G.Walk w w} (hch : ch.IsCycle)
    (hch_supp : ∀ v, v ∈ ch.support ↔ v ∈ h.support)
    {fH : Fin ch.length → V} (hfH : Function.Injective fH)
    (hadjH : ∀ k : Fin ch.length,
      G.Adj (fH k)
        (fH ⟨(k.val + 1) % ch.length, Nat.mod_lt _ (by have := hch.three_le_length; omega)⟩))
    (hsuppH : ∀ v, v ∈ ch.support ↔ v ∈ Set.range fH)
    {i j : Fin ch.length} (hij : i ≠ j)
    {p₀ q₀ : V} (hp₀ : p₀ ∈ c.support) (hq₀ : q₀ ∈ c.support) (hpq₀ : p₀ ≠ q₀)
    (hp_adj : G.Adj (fH i) p₀) (hq_adj : G.Adj (fH j) q₀)
    (hmin_dist : ∀ (i' j' : Fin ch.length), i' ≠ j' →
      (∃ t₁ t₂ : V, t₁ ∈ c.support ∧ t₂ ∈ c.support ∧ t₁ ≠ t₂ ∧
        G.Adj (fH i') t₁ ∧ G.Adj (fH j') t₂) →
      (j.val + ch.length - i.val) % ch.length ≤ (j'.val + ch.length - i'.val) % ch.length) :
    ∃ H₀ : G.Walk (fH i) (fH j), H₀.IsPath ∧ ∀ v, v ∈ H₀.support ↔ v ∈ h.support := by
  classical
  by_contra hno_ham
  obtain ⟨hch_eq, hcard_sum⟩ := cycle_length_eq_compl_card hc hh hdisj hcov hch hch_supp
  obtain ⟨L₂, hL₂, hL₂_half, hL₂_sub, hL₂_deg, ⟨p₁, q₁, L₁, hL₁, hL₁_supp⟩, hnot_longer⟩ :=
    exists_max_valid_path hdeg hcov hch hch_supp hfH hadjH hsuppH hij
      hp₀ hq₀ hpq₀ hp_adj hq_adj hmin_dist hc hh hdisj hno_ham
  have hfij_ne : fH i ≠ fH j := fun hEq ↦ hij (hfH hEq)
  obtain ⟨f₂, hf₂, hf₂0, hf₂end, hf₂_adj, hf₂_supp⟩ := Walk.IsPath.exists_fin_param hL₂
  obtain ⟨hη_upper, w₁, c₁, hc₁, hc₁_len, hc₁_supp⟩ :=
    exists_compl_cycle_of_max_path hL₂_sub hno_ham hnot_longer hf₂ hf₂0 hf₂end hf₂_adj hf₂_supp
      hc hh hdisj hcov hfij_ne hL₂ hL₂_deg hcard hr_half hL₁ hL₁_supp
  let η := L₂.length + 1
  have hη2 : 2 ≤ η := by have := hch.three_le_length; omega
  have hk₁_ge3 : 3 ≤ c₁.length := hc₁.three_le_length
  obtain ⟨f₁, hf₁, -, hadj₁, hf₁_supp_c₁⟩ := Walk.IsCycle.exists_fin_param hc₁
  have hf₁_supp : ∀ v, v ∈ Set.range f₁ ↔ v ∈ h.support ∧ v ∉ L₂.support := fun v ↦
    (hf₁_supp_c₁ v).symm.trans (hc₁_supp v)
  have hf₁_adj_path : ∀ k : ℕ, (hk : k + 1 < c₁.length) →
      G.Adj (f₁ ⟨k, by omega⟩) (f₁ ⟨k + 1, hk⟩) := fun k hk ↦ by
    simpa [Nat.mod_eq_of_lt hk] using hadj₁ ⟨k, by omega⟩
  obtain ⟨L₁', hL₁', -, hL₁'_supp₀⟩ :=
    exists_isPath_of_fin (by omega : 1 ≤ c₁.length) f₁ hf₁ hf₁_adj_path
  have hL₁'_supp : ∀ v, v ∈ L₁'.support ↔ v ∈ h.support ∧ v ∉ L₂.support := fun v ↦
    (hL₁'_supp₀ v).trans (hf₁_supp v)
  let p₁' := f₁ ⟨0, by omega⟩
  let q₁' := f₁ ⟨c₁.length - 1, by omega⟩
  obtain ⟨-, hP'_nc, -, hP'_low, -⟩ :=
    compl_path_start_properties hL₂_sub hno_ham hnot_longer hf₂ hf₂0 hf₂end hf₂_adj hf₂_supp
      hc hh hdisj hcov hfij_ne hL₂ hL₂_deg hL₁' hL₁'_supp
  have hL₁'_rev_supp : ∀ v, v ∈ L₁'.reverse.support ↔ v ∈ h.support ∧ v ∉ L₂.support := fun v ↦ by
    rw [Walk.support_reverse, List.mem_reverse, hL₁'_supp]
  obtain ⟨-, hQ'_nc, -, hQ'_low, -⟩ :=
    compl_path_start_properties hL₂_sub hno_ham hnot_longer hf₂ hf₂0 hf₂end hf₂_adj hf₂_supp
      hc hh hdisj hcov hfij_ne hL₂ hL₂_deg hL₁'.reverse hL₁'_rev_supp
  let P' : Finset (Fin η) := Finset.univ.filter fun u ↦ G.Adj p₁' (f₂ u)
  let Q' : Finset (Fin η) := Finset.univ.filter fun u ↦ G.Adj q₁' (f₂ u)
  obtain ⟨s, hsP, t, htQ, hst⟩ : ∃ s ∈ P', ∃ t ∈ Q', t.val = s.val + 1 ∨ t.val = s.val + 2 := by
    by_contra hnone
    push Not at hnone
    have hmark := path_two_step_mark_bound P' Q' hP'_nc hnone
    change 3 * c.length + 3 * η + 3 ≤ 2 * Fintype.card V + 3 * P'.card at hP'_low
    change 3 * c.length + 3 * η + 3 ≤ 2 * Fintype.card V + 3 * Q'.card at hQ'_low
    omega
  rw [Finset.mem_filter] at hsP htQ
  have hdisj_f : ∀ x y, f₂ x ≠ f₁ y := fun x y hEq ↦
    ((hf₁_supp (f₁ y)).mp ⟨y, rfl⟩).2 ((hf₂_supp _).mpr ⟨x, hEq⟩)
  have hunion_f : ∀ v, v ∈ Set.range f₂ ∨ v ∈ Set.range f₁ ↔ v ∈ h.support := fun v ↦ by
    rw [← hf₂_supp, hf₁_supp]
    exact ⟨fun hor ↦ hor.elim (hL₂_sub v) And.left,
      fun hv ↦ if hv2 : v ∈ L₂.support then Or.inl hv2 else Or.inr ⟨hv, hv2⟩⟩
  have hf₂end' : f₂ ⟨η - 1, by omega⟩ = fH j := by simpa [η] using hf₂end
  rcases hst with ht1 | ht2
  · have hs_lt : s.val + 1 < η := ht1 ▸ t.isLt
    have hft : f₂ ⟨s.val + 1, hs_lt⟩ = f₂ t := congrArg f₂ (Fin.ext ht1.symm)
    obtain ⟨H₀, hH₀, -, hH₀_supp⟩ :=
      fin_path_splice_between (by omega : 1 ≤ c₁.length) f₂ hf₂ hf₂_adj f₁ hf₁ hf₁_adj_path
        hdisj_f hs_lt hsP.2.symm (hft ▸ htQ.2)
    refine hno_ham ⟨H₀.copy hf₂0 hf₂end', (Walk.isPath_copy _ _ _).mpr hH₀, fun v ↦ ?_⟩
    rw [Walk.support_copy, hH₀_supp, hunion_f]
  · have hs_lt2 : s.val + 2 < η := ht2 ▸ t.isLt
    have hft2 : f₂ ⟨s.val + 2, hs_lt2⟩ = f₂ t := congrArg f₂ (Fin.ext ht2.symm)
    have hq₁'_no_consec : ∀ u : ℕ, (hu : u + 1 < η) →
        G.Adj q₁' (f₂ ⟨u, by omega⟩) → ¬ G.Adj q₁' (f₂ ⟨u + 1, hu⟩) := fun u hu hu0 hu1 ↦
      hQ'_nc u hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1⟩)
    have hz_no_c₁ : ∀ v ∈ Set.range f₁, ¬ G.Adj (f₂ ⟨s.val + 1, by omega⟩) v :=
      mid_vert_no_adj_compl_cycle hL₂_sub hno_ham hnot_longer hf₂ hf₂0 hf₂end hf₂_adj
        hf₂_supp hk₁_ge3 hf₁ hadj₁ hf₁_supp hq₁'_no_consec hs_lt2 (hft2 ▸ htQ.2)
    have hno_full : ¬ ∃ p : G.Walk (f₂ ⟨0, by omega⟩) (f₂ ⟨η - 1, by omega⟩),
        p.IsPath ∧ ∀ v, v ∈ p.support ↔ v ∈ Set.range f₂ ∨ v ∈ Set.range f₁ :=
      fun ⟨p, hp, hpsupp⟩ ↦ hno_ham ⟨p.copy hf₂0 hf₂end', (Walk.isPath_copy _ _ _).mpr hp,
        fun v ↦ by rw [Walk.support_copy, hpsupp, hunion_f]⟩
    let z := f₂ ⟨s.val + 1, by omega⟩
    have hz_L₂_bound :=
      bypass_mid_neighbor_card_le (by omega : 1 ≤ c₁.length) f₂ hf₂ hf₂_adj f₁ hf₁ hf₁_adj_path
        hdisj_f hs_lt2 hsP.2.symm (hft2 ▸ htQ.2) hno_full
    change 2 * (Finset.univ.filter fun u : Fin η ↦ G.Adj z (f₂ u)).card ≤ η + 1 at hz_L₂_bound
    have hz_h : z ∈ h.support := hL₂_sub z ((hf₂_supp z).mpr ⟨_, rfl⟩)
    have hz_c_bound := claimThree_b hdeg hno hc hdisj hcov hrmax hr_upper hch hch_supp hz_h
    have hz_deg_eq : G.degree z =
        {t₀ : V | t₀ ∈ c.support ∧ G.Adj z t₀}.ncard +
          (Finset.univ.filter fun u : Fin η ↦ G.Adj z (f₂ u)).card := by
      have hunion_z : (↑(G.neighborFinset z) : Set V) =
          {t₀ : V | t₀ ∈ c.support ∧ G.Adj z t₀} ∪ {t₀ : V | t₀ ∈ L₂.support ∧ G.Adj z t₀} := by
        ext v
        simp only [Finset.mem_coe, mem_neighborFinset, Set.mem_union, Set.mem_ofPred_eq]
        refine ⟨fun hadj ↦ ?_, fun hor ↦ hor.elim And.right And.right⟩
        rcases hcov v with hvc | hvh
        · exact Or.inl ⟨hvc, hadj⟩
        · exact if hvL₂ : v ∈ L₂.support then Or.inr ⟨hvL₂, hadj⟩
            else (hz_no_c₁ v ((hf₁_supp v).mpr ⟨hvh, hvL₂⟩) hadj).elim
      have hdisj_z : Disjoint ({t₀ : V | t₀ ∈ c.support ∧ G.Adj z t₀} : Set V)
          {t₀ : V | t₀ ∈ L₂.support ∧ G.Adj z t₀} :=
        Set.disjoint_left.mpr fun v hvc hvL₂ ↦ hdisj v hvc.1 (hL₂_sub v hvL₂.1)
      rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, hunion_z,
        Set.ncard_union_eq hdisj_z (Set.toFinite _) (Set.toFinite _),
        ncard_range_neighbors_eq_filter_card hf₂ hf₂_supp z]
    have hmin_z := G.minDegree_le_degree z
    omega

/-! ### Cross-edge matching and Hamiltonian path extraction -/

private lemma exists_cross_edge_of_walk {V : Type*} {G : SimpleGraph V} {C s : Set V}
    {x y : V} (p : G.Walk x y) (hx : x ∈ C) (hy : y ∉ C) (hp : ∀ v ∈ p.support, v ∉ s) :
    ∃ a ∈ C, ∃ b, b ∉ C ∧ a ∉ s ∧ b ∉ s ∧ G.Adj a b := by
  induction p with
  | nil => exact (hy hx).elim
  | @cons a b _ hab q ih =>
    by_cases hb : b ∈ C
    · exact ih hb hy fun v hv ↦ hp v (List.mem_cons_of_mem _ hv)
    · exact ⟨a, hx, b, hb, hp a List.mem_cons_self,
        hp b (List.mem_cons_of_mem _ q.start_mem_support), hab⟩

private lemma exists_mem_cycle_ne {V : Type*} [Finite V] {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (z : V) : ∃ x ∈ c.support, x ≠ z := by
  have hnc : 1 < ({v : V | v ∈ c.support} : Set V).ncard := by
    rw [Walk.IsCycle.ncard_support hc]
    have := hc.three_le_length
    omega
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp hnc
  by_cases h1 : x₁ = z
  · exact ⟨x₂, hx₂, h1 ▸ hne.symm⟩
  · exact ⟨x₁, hx₁, h1⟩

private lemma exists_two_disjoint_cross_edges {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.IsVertexConnected 2)
    {u a b w : V} {c : G.Walk u u} {h : G.Walk a b} {ch : G.Walk w w}
    (hc : c.IsCycle) (hdisj : ∀ v, v ∈ c.support → v ∉ h.support)
    (hcov : ∀ v, v ∈ c.support ∨ v ∈ h.support)
    (hch : ch.IsCycle) (hch_supp : ∀ v, v ∈ ch.support ↔ v ∈ h.support) :
    ∃ p q p₀ q₀ : V,
      p ∈ h.support ∧ q ∈ h.support ∧ p ≠ q ∧
      p₀ ∈ c.support ∧ q₀ ∈ c.support ∧ p₀ ≠ q₀ ∧
      G.Adj p p₀ ∧ G.Adj q q₀ := by
  have hex_cross : ∀ (s : Set V), s.encard < 2 →
      ∀ x ∈ h.support, x ∉ s → ∀ y ∈ c.support, y ∉ s →
        ∃ p' ∈ h.support, ∃ t' ∈ c.support, p' ∉ s ∧ t' ∉ s ∧ G.Adj p' t' := by
    intro s hs x hx hxs y hy hys
    obtain ⟨walk, hwalk⟩ := isVertexReachable_iff_exists_walk.mp
      (hconn.isVertexReachable x y) hs hxs hys
    obtain ⟨p', hp', t', ht', hp's, ht's, hadj⟩ :=
      exists_cross_edge_of_walk (C := {v : V | v ∈ h.support}) walk hx (hdisj y hy) hwalk
    exact ⟨p', hp', t', (hcov t').resolve_right ht', hp's, ht's, hadj⟩
  have hw_h : w ∈ h.support := (hch_supp w).mp ch.start_mem_support
  have hu_c : u ∈ c.support := c.start_mem_support
  obtain ⟨p₁, hp₁, t₁, ht₁, -, -, hadj₁⟩ :=
    hex_cross ∅ (by simp) w hw_h (by simp) u hu_c (by simp)
  obtain ⟨x₀, hx₀_ch, hx₀_ne⟩ := exists_mem_cycle_ne hch p₁
  obtain ⟨p₂, hp₂, t₂, ht₂, hp₂_ne, -, hadj₂⟩ :=
    hex_cross {p₁} (by simp) x₀ ((hch_supp x₀).mp hx₀_ch) hx₀_ne u hu_c
      (fun hEq ↦ hdisj u hu_c (hEq ▸ hp₁))
  have hp₁₂ : p₁ ≠ p₂ := Ne.symm hp₂_ne
  by_cases ht₁₂ : t₁ ≠ t₂
  · exact ⟨p₁, p₂, t₁, t₂, hp₁, hp₂, hp₁₂, ht₁, ht₂, ht₁₂, hadj₁, hadj₂⟩
  · push Not at ht₁₂
    subst ht₁₂
    obtain ⟨y₀, hy₀, hy₀_ne⟩ := exists_mem_cycle_ne hc t₁
    obtain ⟨p₃, hp₃, t₃, ht₃, -, ht₃_ne, hadj₃⟩ :=
      hex_cross {t₁} (by simp) p₁ hp₁ (fun hEq ↦ hdisj t₁ ht₁ (hEq ▸ hp₁)) y₀ hy₀ hy₀_ne
    by_cases hp₃₁ : p₃ = p₁
    · subst hp₃₁
      exact ⟨p₂, p₃, t₁, t₃, hp₂, hp₁, hp₁₂.symm, ht₁, ht₃, Ne.symm ht₃_ne, hadj₂, hadj₃⟩
    · exact ⟨p₁, p₃, t₁, t₃, hp₁, hp₃, Ne.symm hp₃₁, ht₁, ht₃, Ne.symm ht₃_ne, hadj₁, hadj₃⟩

/-- Given a 2-vertex-connected finite graph `G` on at least `6` vertices satisfying
`Fintype.card V + 2 ≤ 3 * G.minDegree` and having no cycle whose complement is independent, let
`(c, h)` be a maximum-cycle-length vertex-disjoint cycle–path partition of `V` with
`Fintype.card V ≤ 2 * c.length` and `3 * c.length ≤ 2 * Fintype.card V`, and suppose `G` admits a
cycle `ch` whose vertex support equals `h.support`. Then there exist distinct vertices `p, q` in
`h.support`, distinct vertices `p₀, q₀` in `c.support` with `G.Adj p p₀` and `G.Adj q q₀`, and a
path `H₀ : G.Walk p q` whose vertex support equals `h.support`. -/
theorem exists_cross_hamiltonian_path_of_caseTwo {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.IsVertexConnected 2)
    (hcard : 6 ≤ Fintype.card V) (hdeg : Fintype.card V + 2 ≤ 3 * G.minDegree)
    (hno : ¬ HasIndepComplementCycle G) {u a b : V} {c : G.Walk u u} {h : G.Walk a b}
    (hc : c.IsCycle) (hh : h.IsPath) (hdisj : ∀ v, v ∈ c.support → v ∉ h.support)
    (hcov : ∀ v, v ∈ c.support ∨ v ∈ h.support)
    (hrmax : ∀ r', HasCyclePathDecomp G r' → r' ≤ c.length)
    (hr_half : Fintype.card V ≤ 2 * c.length) (hr_upper : 3 * c.length ≤ 2 * Fintype.card V)
    {w : V} {ch : G.Walk w w} (hch : ch.IsCycle)
    (hch_supp : ∀ v, v ∈ ch.support ↔ v ∈ h.support) :
    ∃ (p q p₀ q₀ : V) (H₀ : G.Walk p q),
      p ≠ q ∧ p₀ ∈ c.support ∧ q₀ ∈ c.support ∧ p₀ ≠ q₀ ∧
      G.Adj p p₀ ∧ G.Adj q q₀ ∧
      H₀.IsPath ∧ (∀ v, v ∈ H₀.support ↔ v ∈ h.support) := by
  classical
  obtain ⟨p_init, q_init, p₀_init, q₀_init, hp_i, hq_i, hpq_i, hp₀_i, hq₀_i, hpq₀_i,
      hadj_p, hadj_q⟩ :=
    exists_two_disjoint_cross_edges hconn hc hdisj hcov hch hch_supp
  obtain ⟨fH, hfH, -, hadjH, hsuppH⟩ := Walk.IsCycle.exists_fin_param hch
  obtain ⟨i₀, rfl⟩ := (hsuppH p_init).mp ((hch_supp p_init).mpr hp_i)
  obtain ⟨j₀, rfl⟩ := (hsuppH q_init).mp ((hch_supp q_init).mpr hq_i)
  have hij₀ : i₀ ≠ j₀ := fun hEq ↦ hpq_i (congrArg fH hEq)
  let ValidPair (pair : Fin ch.length × Fin ch.length) : Prop :=
    pair.1 ≠ pair.2 ∧ ∃ t₁ t₂ : V, t₁ ∈ c.support ∧ t₂ ∈ c.support ∧ t₁ ≠ t₂ ∧
      G.Adj (fH pair.1) t₁ ∧ G.Adj (fH pair.2) t₂
  let pairs : Finset (Fin ch.length × Fin ch.length) := Finset.univ.filter ValidPair
  have hpairs_ne : pairs.Nonempty :=
    ⟨(i₀, j₀), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hij₀, p₀_init, q₀_init, hp₀_i, hq₀_i, hpq₀_i, hadj_p, hadj_q⟩⟩
  obtain ⟨⟨i, j⟩, hij_mem, hmin⟩ :=
    Finset.exists_min_image pairs
      (fun pair ↦ (pair.2.val + ch.length - pair.1.val) % ch.length) hpairs_ne
  obtain ⟨hij, p₀, q₀, hp₀, hq₀, hpq₀, hp_adj, hq_adj⟩ := (Finset.mem_filter.mp hij_mem).2
  obtain ⟨H₀, hH₀_path, hH₀_supp⟩ :=
    claimFive hcard hdeg hno hc hh hdisj hcov hrmax hr_half hr_upper hch hch_supp
      hfH hadjH hsuppH hij hp₀ hq₀ hpq₀ hp_adj hq_adj fun i' j' hij' hex' ↦
        hmin (i', j') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij', hex'⟩)
  exact ⟨fH i, fH j, p₀, q₀, H₀, fun hEq ↦ hij (hfH hEq), hp₀, hq₀, hpq₀, hp_adj, hq_adj,
    hH₀_path, hH₀_supp⟩

end Papers.arxiv_2203_13549
